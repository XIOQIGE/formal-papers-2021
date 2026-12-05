module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Long, "MatchKAT: An Algebraic
   Foundation For Match-Action", arXiv:2102.07374, https://arxiv.org/abs/2102.07374. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07374.ComplexityNFA
public import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Algorithms.Reachability.Savitch
import CslibFrontier.Foundations.Relation.RelatesWithinSteps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.Reachability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# PSPACE Membership for `dup`-Free NetKAT and MatchKAT Equivalence

This module proves that equivalence of `dup`-free binary NetKAT expressions
(`DupFreeNetKATEquivProblem`) and MatchKAT expressions (`MatchKATEquivProblem`) belong to
`PSPACE` (`main.tex:808-829` of Xiang Long, *MatchKAT: An Algebraic Foundation For Match-Action*,
`arXiv:2102.07374`), combining the Thompson NFA compiler from `ComplexityNFA.lean` with
Savitch's algorithm (`Cslib.Reachability.exists_polyBounded_space_savitch`) and `PSPACE` closure
under symmetric difference, bounded existential quantification, complement, and intersection.

## Main results

* `Papers.«arxiv-2102.07374».dupFreeNetKATEquiv_mem_PSPACE`:
  `DupFreeNetKATEquivProblem ∈ PSPACE encDupFreeNetKATInst`.
* `Papers.«arxiv-2102.07374».matchKATEquiv_mem_PSPACE`:
  `MatchKATEquivProblem ∈ PSPACE encMatchKATInst`.
-/

public section

namespace Papers.arxiv_2102_07374

open _root_.Turing.MultiTapeTM Cslib.Complexity
open scoped symmDiff

/-! ### Configuration Encoding and Savitch Reachability -/

private def nodeWord (M q : ℕ) : List Bool :=
  List.replicate q true ++ List.replicate (M - q) false

private theorem length_nodeWord {M q : ℕ} (hq : q ≤ M) : (nodeWord M q).length = M := by
  simp only [nodeWord, List.length_append, List.length_replicate]
  omega

private theorem nodeWord_inj {M q₁ q₂ : ℕ} (heq : nodeWord M q₁ = nodeWord M q₂) : q₁ = q₂ := by
  simpa [nodeWord, List.count_replicate] using congrArg (List.count true) heq

private def encCfg (M q : ℕ) (pkt : List Bool) : List Bool :=
  nodeWord M q ++ pkt

private theorem length_encCfg {M q : ℕ} (hq : q ≤ M) (pkt : List Bool) :
    (encCfg M q pkt).length = M + pkt.length := by
  simp [encCfg, length_nodeWord hq]

private theorem take_encCfg {M q : ℕ} (hq : q ≤ M) (pkt : List Bool) :
    (encCfg M q pkt).take M = nodeWord M q := by
  simp [encCfg, List.take_append_of_le_length (le_of_eq (length_nodeWord hq).symm),
    List.take_of_length_le (le_of_eq (length_nodeWord hq))]

private theorem drop_encCfg {M q : ℕ} (hq : q ≤ M) (pkt : List Bool) :
    (encCfg M q pkt).drop M = pkt := by
  simp [encCfg, length_nodeWord hq]

private def fitBits (n : ℕ) (t : List Bool) : List Bool :=
  t.take n ++ List.replicate (n - t.length) false

private theorem length_fitBits (n : ℕ) (t : List Bool) : (fitBits n t).length = n := by
  simp only [fitBits, List.length_append, List.length_take, List.length_replicate]
  omega

private theorem fitBits_eq {n : ℕ} {t : List Bool} (ht : t.length = n) : fitBits n t = t := by
  simp [fitBits, ← ht]

private def edgeMatches (M : ℕ) (u v : List Bool) (e : NFAEdge) : Bool :=
  let src := e.1.1
  let dst := e.1.2
  let kind := e.2.1
  let pay := e.2.2.1
  let toks := e.2.2.2
  let pu := u.drop M
  let pv := v.drop M
  decide (src < M) && decide (dst < M) &&
    (u.take M == nodeWord M src) && (v.take M == nodeWord M dst) &&
    (if kind == 0 then pv == pu
     else if kind == 1 then evalTestToks pu toks && (pv == pu)
     else if kind == 2 then pv == setBit pu pay false
     else if kind == 3 then pv == setBit pu pay true
     else false)

private def nfaEdge (param : ℕ × ℕ × List NFAEdge) (u v : List Bool) : Bool :=
  let M := param.1
  let n := param.2.1
  let edges := param.2.2
  decide (u.length = M + n) && decide (v.length = M + n) &&
    edges.any (edgeMatches M u v)

private theorem computableInPolyTime_nodeWord :
    ComputableInPolyTime (fun p : ℕ × ℕ => nodeWord p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  have h1 := ComputableInPolyTime.fst encUnary encUnary
  have h2 := ComputableInPolyTime.snd encUnary encUnary
  have htr := (ComputableInPolyTime.bitsReplicate true).comp h2
  have hfl := (ComputableInPolyTime.bitsReplicate false).comp
    (ComputableInPolyTime.unary_sub' h1 h2)
  exact ComputableInPolyTime.bitsAppend htr hfl

private theorem computableInPolyTime_nfaEdge :
    ComputableInPolyTime (fun q : (ℕ × ℕ × List NFAEdge) × List Bool × List Bool =>
      nfaEdge q.1 q.2.1 q.2.2)
      (Cslib.Reachability.encEdgeArgs (encPair encUnary (encPair encUnary (encList encNFAEdge))))
      encBool := by
  let encP := encPair encUnary (encPair encUnary (encList encNFAEdge))
  let encIn := encPair encP (encPair encBits encBits)
  let Q := (ℕ × ℕ × List NFAEdge) × List Bool × List Bool
  have hp : ComputableInPolyTime (fun q : Q => q.1) encIn encP := ComputableInPolyTime.fst _ _
  have huv : ComputableInPolyTime (fun q : Q => q.2) encIn (encPair encBits encBits) :=
    ComputableInPolyTime.snd _ _
  have hM : ComputableInPolyTime (fun q : Q => q.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hp
  have hp2 := (ComputableInPolyTime.snd _ _).comp hp
  have hn : ComputableInPolyTime (fun q : Q => q.1.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hp2
  have hedges : ComputableInPolyTime (fun q : Q => q.1.2.2) encIn (encList encNFAEdge) :=
    (ComputableInPolyTime.snd _ _).comp hp2
  have hu : ComputableInPolyTime (fun q : Q => q.2.1) encIn encBits :=
    (ComputableInPolyTime.fst _ _).comp huv
  have hv : ComputableInPolyTime (fun q : Q => q.2.2) encIn encBits :=
    (ComputableInPolyTime.snd _ _).comp huv
  have hW := ComputableInPolyTime.unary_add' hM hn
  have hlu := ((ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp hu).decide_eq'
    hW
  have hlv := ((ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp hv).decide_eq'
    hW
  have hctx : ComputableInPolyTime (fun q : Q => (q.1.1, q.2.1, q.2.2))
      encIn (encPair encUnary (encPair encBits encBits)) := hM.prod (hu.prod hv)
  have hmatch : ComputableInPolyTime
      (fun r : (ℕ × List Bool × List Bool) × NFAEdge => edgeMatches r.1.1 r.1.2.1 r.1.2.2 r.2)
      (encPair (encPair encUnary (encPair encBits encBits)) encNFAEdge) encBool := by
    let encR := encPair (encPair encUnary (encPair encBits encBits)) encNFAEdge
    let R := (ℕ × List Bool × List Bool) × NFAEdge
    have r1 := ComputableInPolyTime.fst (encPair encUnary (encPair encBits encBits)) encNFAEdge
    have r2 := ComputableInPolyTime.snd (encPair encUnary (encPair encBits encBits)) encNFAEdge
    have rM : ComputableInPolyTime (fun r : R => r.1.1) encR encUnary :=
      (ComputableInPolyTime.fst _ _).comp r1
    have ruv := (ComputableInPolyTime.snd _ _).comp r1
    have ru : ComputableInPolyTime (fun r : R => r.1.2.1) encR encBits :=
      (ComputableInPolyTime.fst _ _).comp ruv
    have rv : ComputableInPolyTime (fun r : R => r.1.2.2) encR encBits :=
      (ComputableInPolyTime.snd _ _).comp ruv
    have re1 := (ComputableInPolyTime.fst _ _).comp r2
    have re2 := (ComputableInPolyTime.snd _ _).comp r2
    have rsrc : ComputableInPolyTime (fun r : R => r.2.1.1) encR encUnary :=
      (ComputableInPolyTime.fst _ _).comp re1
    have rdst : ComputableInPolyTime (fun r : R => r.2.1.2) encR encUnary :=
      (ComputableInPolyTime.snd _ _).comp re1
    have rkind : ComputableInPolyTime (fun r : R => r.2.2.1) encR encUnary :=
      (ComputableInPolyTime.fst _ _).comp re2
    have re22 := (ComputableInPolyTime.snd _ _).comp re2
    have rpay : ComputableInPolyTime (fun r : R => r.2.2.2.1) encR encNat :=
      (ComputableInPolyTime.fst _ _).comp re22
    have rtoks : ComputableInPolyTime (fun r : R => r.2.2.2.2) encR (encList encSyntaxTok) :=
      (ComputableInPolyTime.snd _ _).comp re22
    have rpu := ComputableInPolyTime.bitsDropWithInput ru rM
    have rpv := ComputableInPolyTime.bitsDropWithInput rv rM
    have rtu := ComputableInPolyTime.bitsTakeWithInput ru rM
    have rtv := ComputableInPolyTime.bitsTakeWithInput rv rM
    have hlt1 := ComputableInPolyTime.unary_lt' rsrc rM
    have hlt2 := ComputableInPolyTime.unary_lt' rdst rM
    have hnw1 := ComputableInPolyTime.beq rtu (computableInPolyTime_nodeWord.comp (rM.prod rsrc))
    have hnw2 := ComputableInPolyTime.beq rtv (computableInPolyTime_nodeWord.comp (rM.prod rdst))
    have hpveq := ComputableInPolyTime.beq rpv rpu
    have htest := computableInPolyTime_evalTestToks.comp (rpu.prod rtoks)
    have hsetF := ComputableInPolyTime.beq rpv ((computableInPolyTime_setBit false).comp
      (rpu.prod rpay))
    have hsetT := ComputableInPolyTime.beq rpv ((computableInPolyTime_setBit true).comp
      (rpu.prod rpay))
    have keq : ∀ k : ℕ, ComputableInPolyTime (fun r : R => r.2.2.1 == k) encR encBool :=
      fun k => ComputableInPolyTime.unary_beq rkind (ComputableInPolyTime.const k)
    have hk3 := ComputableInPolyTime.ite (keq 3) hsetT (ComputableInPolyTime.const false)
    have hk2 := ComputableInPolyTime.ite (keq 2) hsetF hk3
    have hk1 := ComputableInPolyTime.ite (keq 1) (ComputableInPolyTime.bool_and' htest hpveq) hk2
    have hk0 := ComputableInPolyTime.ite (keq 0) hpveq hk1
    have hall := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlt1 hlt2) hnw1) hnw2) hk0
    exact hall.of_enc_eq fun _ => rfl
  have hany := ComputableInPolyTime.anyWithEncoding hmatch hctx hedges
  exact (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlu hlv) hany).of_enc_eq
    fun _ => rfl

private theorem nfaEdge_encCfg_iff {M n : ℕ} {edges : List NFAEdge}
    (hbound : ∀ e ∈ edges, e.1.1 < M ∧ e.1.2 < M)
    {q₁ q₂ : ℕ} (hq₁ : q₁ < M) (hq₂ : q₂ < M) (π₁ π₂ : Packet n) :
    nfaEdge (M, n, edges) (encCfg M q₁ (List.ofFn π₁)) (encCfg M q₂ (List.ofFn π₂)) = true ↔
      NFAStep edges n (q₁, π₁) (q₂, π₂) := by
  have hl1 : (encCfg M q₁ (List.ofFn π₁)).length = M + n := by
    rw [length_encCfg (Nat.le_of_lt hq₁), List.length_ofFn]
  have hl2 : (encCfg M q₂ (List.ofFn π₂)).length = M + n := by
    rw [length_encCfg (Nat.le_of_lt hq₂), List.length_ofFn]
  simp only [nfaEdge, hl1, hl2, decide_true, Bool.true_and, List.any_eq_true, nfaStep_iff]
  refine exists_congr fun e => and_congr_right fun he => ?_
  have hb := hbound e he
  simp only [edgeMatches, hb.1, hb.2, decide_true, Bool.true_and,
    take_encCfg (Nat.le_of_lt hq₁), take_encCfg (Nat.le_of_lt hq₂),
    drop_encCfg (Nat.le_of_lt hq₁), drop_encCfg (Nat.le_of_lt hq₂),
    Bool.and_eq_true, beq_iff_eq]
  have hnw1 : nodeWord M q₁ = nodeWord M e.1.1 ↔ e.1.1 = q₁ :=
    ⟨fun h => (nodeWord_inj h).symm, fun h => by rw [h]⟩
  have hnw2 : nodeWord M q₂ = nodeWord M e.1.2 ↔ e.1.2 = q₂ :=
    ⟨fun h => (nodeWord_inj h).symm, fun h => by rw [h]⟩
  rw [hnw1, hnw2, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have hofFn_inj : ∀ a b : Packet n, List.ofFn a = List.ofFn b ↔ a = b :=
    fun a b => ⟨fun h => List.ofFn_injective h, fun h => by rw [h]⟩
  by_cases k0 : e.2.1 = 0
  · simp [k0, hofFn_inj]
  by_cases k1 : e.2.1 = 1
  · simp [k1, hofFn_inj]
  by_cases k2 : e.2.1 = 2
  · simp [k2, setBit_ofFn, hofFn_inj]
  by_cases k3 : e.2.1 = 3
  · simp [k3, setBit_ofFn, hofFn_inj]
  simp [k0, k1, k2, k3]

private theorem savitch_nfaEdge_iff {M n : ℕ} {edges : List NFAEdge}
    (hbound : ∀ e ∈ edges, e.1.1 < M ∧ e.1.2 < M)
    {s t : ℕ} (hs : s < M) (ht : t < M) (π₁ π₂ : Packet n) :
    Cslib.Reachability.savitch (nfaEdge (M, n, edges)) (M + n) (M + n)
        (encCfg M s (List.ofFn π₁)) (encCfg M t (List.ofFn π₂)) = true ↔
      Relation.ReflTransGen (NFAStep edges n) (s, π₁) (t, π₂) := by
  have hl1 : (encCfg M s (List.ofFn π₁)).length = M + n := by
    rw [length_encCfg (Nat.le_of_lt hs), List.length_ofFn]
  have hl2 : (encCfg M t (List.ofFn π₂)).length = M + n := by
    rw [length_encCfg (Nat.le_of_lt ht), List.length_ofFn]
  rw [Cslib.Reachability.savitch_iff hl1 hl2]
  constructor
  · intro h
    have hrt := h.reflTransGen
    have hdecode : ∀ u v : List Bool,
        Relation.ReflTransGen
          (fun a b => a.length = M + n ∧ b.length = M + n ∧ nfaEdge (M, n, edges) a b = true) u v →
        ∀ q₁ : ℕ, q₁ < M → ∀ p₁ : Packet n, u = encCfg M q₁ (List.ofFn p₁) →
        ∀ q₂ : ℕ, q₂ < M → ∀ p₂ : Packet n, v = encCfg M q₂ (List.ofFn p₂) →
        Relation.ReflTransGen (NFAStep edges n) (q₁, p₁) (q₂, p₂) := by
      intro u v huv
      induction huv using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro q₁ hq₁ p₁ hu q₂ hq₂ p₂ hv
        have heq := hu.symm.trans hv
        have hq : q₁ = q₂ := nodeWord_inj
          (by rw [← take_encCfg (Nat.le_of_lt hq₁), ← take_encCfg (Nat.le_of_lt hq₂), heq])
        have hp : p₁ = p₂ := List.ofFn_injective
          (by rw [← drop_encCfg (Nat.le_of_lt hq₁) (List.ofFn p₁),
            ← drop_encCfg (Nat.le_of_lt hq₂) (List.ofFn p₂), heq])
        subst hq hp; exact .refl
      | @head a b hst _ ih =>
        intro q₁ hq₁ p₁ hu q₂ hq₂ p₂ hv
        rcases hst with ⟨ha_len, hb_len, hedge⟩
        have hb_drop_len : (b.drop M).length = n := by simp [hb_len]
        have he_any : ∃ e ∈ edges, edgeMatches M a b e = true := by
          simpa [nfaEdge, ha_len, hb_len] using hedge
        rcases he_any with ⟨e, he, hmatch⟩
        simp only [edgeMatches, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmatch
        have hdst_lt : e.1.2 < M := hmatch.1.1.1.2
        have hbtake : b.take M = nodeWord M e.1.2 := hmatch.1.2
        let pb : Packet n := fun i => (b.drop M)[i.1]'(hb_drop_len.symm ▸ i.2)
        have hbofFn : List.ofFn pb = b.drop M := by
          apply List.ext_getElem (by simp [hb_drop_len])
          intro j hj _; simp [pb]
        have hb_eq : b = encCfg M e.1.2 (List.ofFn pb) := by
          rw [encCfg, ← hbtake, hbofFn, List.take_append_drop]
        have hstep_nfa : NFAStep edges n (q₁, p₁) (e.1.2, pb) :=
          (nfaEdge_encCfg_iff hbound hq₁ hdst_lt p₁ pb).mp (hu ▸ hb_eq ▸ hedge)
        exact .head hstep_nfa (ih e.1.2 hdst_lt pb hb_eq q₂ hq₂ p₂ hv)
    exact hdecode _ _ hrt s hs π₁ rfl t ht π₂ rfl
  · intro h
    let rFin : (Fin M × Packet n) → (Fin M × Packet n) → Prop :=
      fun a b => NFAStep edges n (a.1.1, a.2) (b.1.1, b.2)
    have hfin : Relation.ReflTransGen rFin (⟨s, hs⟩, π₁) (⟨t, ht⟩, π₂) := by
      have haux : ∀ x y, Relation.ReflTransGen (NFAStep edges n) x y →
          ∀ hx : x.1 < M, ∀ hy : y.1 < M,
          Relation.ReflTransGen rFin (⟨x.1, hx⟩, x.2) (⟨y.1, hy⟩, y.2) := by
        intro x y hxy
        induction hxy using Relation.ReflTransGen.head_induction_on with
        | refl => intro hx hy; exact .refl
        | head hstep _ ih =>
          intro hx hy
          rcases hstep with ⟨e, he, hsrc, hdst, hact⟩
          have hz : _ < M := hdst ▸ (hbound e he).2
          exact .head ⟨e, he, hsrc, hdst, hact⟩ (ih hz hy)
      exact haux (s, π₁) (t, π₂) h hs ht
    have hcard : Nat.card (Fin M × Packet n) ≤ 2 ^ (M + n) + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Nat.pow_add]
      have hMle : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
      exact (Nat.mul_le_mul_right (2 ^ n) hMle).trans (Nat.le_succ _)
    have hw := (Relation.reflTransGen_iff_relatesWithinSteps hcard).mp hfin
    exact hw.map (fun x : Fin M × Packet n => encCfg M x.1.1 (List.ofFn x.2)) fun a b hab => by
      refine ⟨by rw [length_encCfg (Nat.le_of_lt a.1.2), List.length_ofFn],
        by rw [length_encCfg (Nat.le_of_lt b.1.2), List.length_ofFn],
        (nfaEdge_encCfg_iff hbound a.1.2 b.1.2 a.2 b.2).mpr hab⟩

/-! ### PSPACE Membership Proofs -/

private def nfaAccepts (q : (ℕ × RawDupFreeNetKAT) × List Bool) : Bool :=
  let n := q.1.1
  let p := q.1.2
  let uv := q.2
  let nfa := compileNFA p
  let M := nfa.1
  let s := min M nfa.2.1
  let t := min M nfa.2.2.1
  let edges := nfa.2.2.2
  Cslib.Reachability.savitch (nfaEdge (M, n, edges)) (M + n) (M + n)
    (encCfg M s (fitBits n (uv.take n))) (encCfg M t (fitBits n (uv.drop n)))

private theorem computableInPolySpace_nfaAccepts :
    ComputableInPolySpace nfaAccepts
      (encPair (encPair encUnary encRawDupFreeNetKAT) encBits) encBool := by
  let encParam := encPair encUnary (encPair encUnary (encList encNFAEdge))
  let encIn := encPair (encPair encUnary encRawDupFreeNetKAT) encBits
  let Q := (ℕ × RawDupFreeNetKAT) × List Bool
  have h1 := ComputableInPolyTime.fst (encPair encUnary encRawDupFreeNetKAT) encBits
  have huv : ComputableInPolyTime (fun q : Q => q.2) encIn encBits :=
    ComputableInPolyTime.snd (encPair encUnary encRawDupFreeNetKAT) encBits
  have hn : ComputableInPolyTime (fun q : Q => q.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encRawDupFreeNetKAT).comp h1
  have hp : ComputableInPolyTime (fun q : Q => q.1.2) encIn encRawDupFreeNetKAT :=
    (ComputableInPolyTime.snd encUnary encRawDupFreeNetKAT).comp h1
  have hnfa := computableInPolyTime_compileNFA.comp hp
  have hM : ComputableInPolyTime (fun q : Q => (compileNFA q.1.2).1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hnfa
  have hnfa2 := (ComputableInPolyTime.snd _ _).comp hnfa
  have hs0 : ComputableInPolyTime (fun q : Q => (compileNFA q.1.2).2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hnfa2
  have hnfa22 := (ComputableInPolyTime.snd _ _).comp hnfa2
  have ht0 : ComputableInPolyTime (fun q : Q => (compileNFA q.1.2).2.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp hnfa22
  have hedges : ComputableInPolyTime (fun q : Q => (compileNFA q.1.2).2.2.2)
      encIn (encList encNFAEdge) := (ComputableInPolyTime.snd _ _).comp hnfa22
  have hs := ComputableInPolyTime.unary_min.comp (hM.prod hs0)
  have ht := ComputableInPolyTime.unary_min.comp (hM.prod ht0)
  have hW := ComputableInPolyTime.unary_add' hM hn
  have hfit : ∀ {w : Q → List Bool}, ComputableInPolyTime w encIn encBits →
      ComputableInPolyTime (fun q : Q => fitBits q.1.1 (w q)) encIn encBits := fun hw => by
    have htake := ComputableInPolyTime.bitsTakeWithInput hw hn
    have hlen := (ComputableInPolyTime.length (enc := encBool) (encL := encBits)).comp hw
    have hpad := (ComputableInPolyTime.bitsReplicate false).comp
      (ComputableInPolyTime.unary_sub' hn hlen)
    exact ComputableInPolyTime.bitsAppend htake hpad
  have hu := hfit (ComputableInPolyTime.bitsTakeWithInput huv hn)
  have hv := hfit (ComputableInPolyTime.bitsDropWithInput huv hn)
  have hsrc := ComputableInPolyTime.bitsAppend (computableInPolyTime_nodeWord.comp (hM.prod hs)) hu
  have hdst := ComputableInPolyTime.bitsAppend (computableInPolyTime_nodeWord.comp (hM.prod ht)) hv
  have hargs : ComputableInPolyTime
      (fun q : Q =>
        (((compileNFA q.1.2).1, q.1.1, (compileNFA q.1.2).2.2.2),
         (compileNFA q.1.2).1 + q.1.1, (compileNFA q.1.2).1 + q.1.1,
         encCfg (compileNFA q.1.2).1 (min (compileNFA q.1.2).1 (compileNFA q.1.2).2.1)
           (fitBits q.1.1 (q.2.take q.1.1)),
         encCfg (compileNFA q.1.2).1 (min (compileNFA q.1.2).1 (compileNFA q.1.2).2.2.1)
           (fitBits q.1.1 (q.2.drop q.1.1))))
      encIn (Cslib.Reachability.encArgs encParam) :=
    (hM.prod (hn.prod hedges)).prod (hW.prod (hW.prod (hsrc.prod hdst)))
  obtain ⟨time, space, hspace, hc⟩ := Cslib.Reachability.exists_polyBounded_space_savitch
    computableInPolyTime_nfaEdge hargs
    (fun q => by
      rw [length_encCfg (Nat.min_le_left _ _), length_fitBits])
    (fun q => by
      rw [length_encCfg (Nat.min_le_left _ _), length_fitBits])
  apply ComputableInPolySpace.of_inSpace hspace
  refine ⟨time, 1, hc.mono (fun _ => le_rfl) (fun _ => by omega), fun _ => by
    simp only [encBool_apply, List.length_singleton]; omega⟩

private theorem nfaAccepts_iff {n : ℕ} {p : RawDupFreeNetKAT} (hp : p.WellFormed n)
    (π₁ π₂ : Packet n) :
    nfaAccepts ((n, p), List.ofFn π₁ ++ List.ofFn π₂) = true ↔
      MatchKAT.rel n (p.toMatchKAT n) π₁ π₂ := by
  obtain ⟨hs_lt, ht_lt, hE, hsem⟩ := compileNFA_spec p
  have htake : (List.ofFn π₁ ++ List.ofFn π₂).take n = List.ofFn π₁ := by
    simp
  have hdrop : (List.ofFn π₁ ++ List.ofFn π₂).drop n = List.ofFn π₂ := by
    simp
  unfold nfaAccepts
  dsimp only
  rw [Nat.min_eq_right (Nat.le_of_lt hs_lt), Nat.min_eq_right (Nat.le_of_lt ht_lt),
    htake, hdrop, fitBits_eq List.length_ofFn, fitBits_eq List.length_ofFn,
    savitch_nfaEdge_iff hE hs_lt ht_lt, hsem n hp π₁ π₂]

/-- Equivalence of `dup`-free binary NetKAT expressions belongs to `PSPACE` (`main.tex:827-829`). -/
theorem dupFreeNetKATEquiv_mem_PSPACE :
    DupFreeNetKATEquivProblem ∈ PSPACE encDupFreeNetKATInst := by
  let L_eval : Set ((ℕ × RawDupFreeNetKAT) × List Bool) := { q | nfaAccepts q = true }
  have hL_eval : L_eval ∈ PSPACE (encPair (encPair encUnary encRawDupFreeNetKAT) encBits) :=
    ⟨nfaAccepts, computableInPolySpace_nfaAccepts, fun _ => Iff.rfl⟩
  let encPairInst := encPair encDupFreeNetKATInst encBits
  have hw := computableInPolyTime_dupFreeNetKATInst_width
  have hlhs := computableInPolyTime_dupFreeNetKATInst_lhs
  have hrhs := computableInPolyTime_dupFreeNetKATInst_rhs
  have hproj1 : ComputableInPolyTime
      (fun q : DupFreeNetKATInst × List Bool => ((q.1.width, q.1.lhs), q.2))
      encPairInst (encPair (encPair encUnary encRawDupFreeNetKAT) encBits) :=
    ((hw.comp (ComputableInPolyTime.fst _ _)).prod (hlhs.comp (ComputableInPolyTime.fst _ _))).prod
      (ComputableInPolyTime.snd _ _)
  have hproj2 : ComputableInPolyTime
      (fun q : DupFreeNetKATInst × List Bool => ((q.1.width, q.1.rhs), q.2))
      encPairInst (encPair (encPair encUnary encRawDupFreeNetKAT) encBits) :=
    ((hw.comp (ComputableInPolyTime.fst _ _)).prod (hrhs.comp (ComputableInPolyTime.fst _ _))).prod
      (ComputableInPolyTime.snd _ _)
  let L_lhs : Set (DupFreeNetKATInst × List Bool) :=
    { q | nfaAccepts ((q.1.width, q.1.lhs), q.2) = true }
  let L_rhs : Set (DupFreeNetKATInst × List Bool) :=
    { q | nfaAccepts ((q.1.width, q.1.rhs), q.2) = true }
  have hL_lhs : L_lhs ∈ PSPACE encPairInst :=
    PolyTimeReducible.mem_PSPACE ⟨_, hproj1, fun _ => Iff.rfl⟩ hL_eval
  have hL_rhs : L_rhs ∈ PSPACE encPairInst :=
    PolyTimeReducible.mem_PSPACE ⟨_, hproj2, fun _ => Iff.rfl⟩ hL_eval
  have hdiff : L_lhs ∆ L_rhs ∈ PSPACE encPairInst := symmDiff_mem_PSPACE hL_lhs hL_rhs
  have hlen2 : ComputableInPolyTime (fun x : DupFreeNetKATInst => 2 * x.width)
      encDupFreeNetKATInst encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hw
  have hneq : { x : DupFreeNetKATInst |
      ∃ uv : List Bool, uv.length = 2 * x.width ∧ (x, uv) ∈ L_lhs ∆ L_rhs } ∈
      PSPACE encDupFreeNetKATInst := setOf_exists_mem_PSPACE hdiff hlen2
  have heq_pspace := compl_mem_PSPACE hneq
  let L_wf : Set DupFreeNetKATInst := { x | x.lhs.WellFormed x.width ∧ x.rhs.WellFormed x.width }
  have hL_wf : L_wf ∈ PSPACE encDupFreeNetKATInst := by
    have hchk : ComputableInPolyTime
        (fun x : DupFreeNetKATInst =>
          x.lhs.checkWellFormed x.width && x.rhs.checkWellFormed x.width)
        encDupFreeNetKATInst encBool :=
      ComputableInPolyTime.bool_and'
        (computableInPolyTime_rawDupFreeNetKAT_checkWellFormed.comp (hw.prod hlhs))
        (computableInPolyTime_rawDupFreeNetKAT_checkWellFormed.comp (hw.prod hrhs))
    exact ⟨_, ComputableInPolySpace.of_polyTime hchk, fun x => by
      simp [L_wf, RawDupFreeNetKAT.checkWellFormed_eq_true_iff]⟩
  have hset_eq : DupFreeNetKATEquivProblem =
      L_wf ∩ { x : DupFreeNetKATInst |
        ∃ uv : List Bool, uv.length = 2 * x.width ∧ (x, uv) ∈ L_lhs ∆ L_rhs }ᶜ := by
    ext x
    simp only [mem_dupFreeNetKATEquivProblem_iff, L_wf, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, not_exists, not_and]
    rw [← and_assoc]
    refine and_congr_right fun ⟨hwf_l, hwf_r⟩ => ?_
    have hmk_l := x.lhs.toMatchKAT_eq_binary hwf_l
    have hmk_r := x.rhs.toMatchKAT_eq_binary hwf_r
    have hrel_equiv : NetKATEquiv (x.lhs.toNetKAT x.width) (x.rhs.toNetKAT x.width) ↔
        ∀ π₁ π₂ : Packet x.width,
          MatchKAT.rel x.width (x.lhs.toMatchKAT x.width) π₁ π₂ ↔
          MatchKAT.rel x.width (x.rhs.toMatchKAT x.width) π₁ π₂ := by
      rw [dupFreeNetKAT_sound_and_complete (x.lhs.toNetKAT_isDupFree x.width)
          (x.rhs.toNetKAT_isDupFree x.width),
        evalNetKAT_dupFree_eq_iff_hdSet (x.lhs.toNetKAT_isDupFree x.width)
          (x.rhs.toNetKAT_isDupFree x.width)]
      constructor
      · intro hhd π₁ π₂
        have heq := hhd (PacketHistory.singleton π₁)
        rw [thm_netkat_to_matchkat_binary, thm_netkat_to_matchkat_binary, ← hmk_l, ← hmk_r] at heq
        exact (Set.ext_iff.mp heq π₂)
      · intro hrel h
        rw [thm_netkat_to_matchkat_binary, thm_netkat_to_matchkat_binary, ← hmk_l, ← hmk_r]
        ext π₂
        exact hrel h.head π₂
    rw [hrel_equiv]
    constructor
    · intro hrel uv huv hmem
      have hlen1 : (uv.take x.width).length = x.width := by simp [huv]; omega
      have hlen2' : (uv.drop x.width).length = x.width := by simp [huv]; omega
      let π₁ : Packet x.width := fun i => (uv.take x.width)[i.1]'(hlen1.symm ▸ i.2)
      let π₂ : Packet x.width := fun i => (uv.drop x.width)[i.1]'(hlen2'.symm ▸ i.2)
      have huv_eq : uv = List.ofFn π₁ ++ List.ofFn π₂ := by
        have h1 : List.ofFn π₁ = uv.take x.width := by
          apply List.ext_getElem (by simp [hlen1]); intro j hj _; simp [π₁]
        have h2 : List.ofFn π₂ = uv.drop x.width := by
          apply List.ext_getElem (by simp [hlen2']); intro j hj _; simp [π₂]
        rw [h1, h2, List.take_append_drop]
      rw [huv_eq] at hmem
      have hiff : ((x, List.ofFn π₁ ++ List.ofFn π₂) ∈ L_lhs) ↔
          ((x, List.ofFn π₁ ++ List.ofFn π₂) ∈ L_rhs) := by
        simp only [L_lhs, L_rhs, Set.mem_ofPred_eq, nfaAccepts_iff hwf_l, nfaAccepts_iff hwf_r]
        exact hrel π₁ π₂
      rcases hmem with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · exact hr (hiff.mp hl)
      · exact hl (hiff.mpr hr)
    · intro hall π₁ π₂
      have hnot := hall (List.ofFn π₁ ++ List.ofFn π₂) (by simp; omega)
      have hiff : ((x, List.ofFn π₁ ++ List.ofFn π₂) ∈ L_lhs) ↔
          ((x, List.ofFn π₁ ++ List.ofFn π₂) ∈ L_rhs) := by
        constructor
        · intro hl; by_contra hr; exact hnot (.inl ⟨hl, hr⟩)
        · intro hr; by_contra hl; exact hnot (.inr ⟨hr, hl⟩)
      simpa only [L_lhs, L_rhs, Set.mem_ofPred_eq, nfaAccepts_iff hwf_l,
        nfaAccepts_iff hwf_r] using hiff
  rw [hset_eq]
  exact inter_mem_PSPACE hL_wf heq_pspace

/-- Equivalence of MatchKAT expressions belongs to `PSPACE` (`main.tex:808-815`). -/
theorem matchKATEquiv_mem_PSPACE : MatchKATEquivProblem ∈ PSPACE encMatchKATInst :=
  polyTimeReducible_matchKAT_dupFreeNetKAT.mem_PSPACE dupFreeNetKATEquiv_mem_PSPACE

end Papers.arxiv_2102_07374
