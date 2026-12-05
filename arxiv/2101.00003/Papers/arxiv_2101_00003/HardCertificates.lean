module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Hermann Haeusler, "Yet another
   argument in favour of NP=CoNP", arXiv:2101.00003, https://arxiv.org/abs/2101.00003. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives

/-!
# Trace-Certificate Verification (`Obs:WLOG` and `Lemma:HardCertificates`)

Formalizes **Observation 1** (`\label{Obs:WLOG}`, `Dez14-MainNPcoNP.tex:351-352`) and
**Lemma 1** (`\label{Lemma:HardCertificates}`, `Dez14-MainNPcoNP.tex:354-361`) of
Edward Hermann Haeusler, *Yet another argument in favour of NP=CoNP* (`arXiv:2101.00003`)
on genuine `CslibFrontier` multi-tape Turing machines and the universal simulator
`Turing.MultiTapeTM.Universal.universal`.

Given a deterministic multi-tape Turing machine `tm` verifying polynomial-sized certificates
`c` (of length `≤ p(|enc a|)`) for elements of `L` outside a finite exceptional set `F`,
encoding the unary execution clock `t` alongside `c` (representing the execution trace
`Tr(tm(a, c))`) yields a single polynomial-time algorithm `traceVerifier` that verifies the
padded certificates `(c, t)` in polynomial time in the certificate length, while preserving
both non-polynomial-boundedness and eventual super-polynomiality of certificate sizes.

## Main definitions

* `Papers.«arxiv-2101.00003».HaltsAccepting`: `tm` halts within `t` steps with output `[true]`.
* `Papers.«arxiv-2101.00003».traceVerifier`: universal-machine trace checker running in
  polynomial time in `|a| + |c| + t`.

## Main results

* `Papers.«arxiv-2101.00003».computableInPolyTime_traceVerifier`: polynomial-time checkability.
* `Papers.«arxiv-2101.00003».lemma_hardCertificates_positive`: **Lemma 1** (positive
  certificates), including soundness, completeness, and size-lower-bound transfer.
* `Papers.«arxiv-2101.00003».lemma_hardCertificates_negative`: **Lemma 1** (negative
  certificates, dual for `Lᶜ`).
* `Papers.«arxiv-2101.00003».lemma_hardCertificates_nonvacuous`: non-degenerate witness on a
  concrete multi-tape Turing machine deciding `{a : List Bool | a ≠ []}`.
-/

public section

namespace Papers.arxiv_2101_00003

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Turing.MultiTapeTM.ComputableInPolyTime

/-- A multi-tape Turing machine `tm` halts and accepts input `x` within `t` steps when its
configuration after `t` steps has halted (`state = none`) with output `[true]`. -/
def HaltsAccepting {k : ℕ} {S : Type} (tm : MultiTapeTM k Bool S) (x : List Bool) (t : ℕ) :
    Prop :=
  (tm.runFrom (tm.initCfg x) t).state.isNone = true ∧
    (tm.runFrom (tm.initCfg x) t).output = [true]

/-- The encoding of trace-padded certificates `(c, t)`, pairing a bit-string certificate `c` with
a unary step count `t` (representing the length of the execution trace `Tr(O(c))`). -/
abbrev encTraceCert : List Bool × ℕ ↪ List Bool :=
  encPair encBits encUnary

/-- Universal trace-certificate verifier (`Dez14-MainNPcoNP.tex:360`): given a polynomial bound
`p` on base certificate length and a machine description `d`, verifies that `c.length ≤ p(|a|)`
and that the machine described by `d` halts with output `[true]` on `(a, c)` in `t` steps. -/
def traceVerifier {α : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ) (d : Desc)
    (x : α × (List Bool × ℕ)) : Bool :=
  let a := x.1
  let c := x.2.1
  let t := x.2.2
  let out := universal (d, (encPair enc encBits (a, c)).map eBit, t)
  decide (c.length ≤ p.eval (enc a).length) &&
    (decide (out.1.map (· != 0) = [true]) && out.2)

/-- **Polynomial-time verification of execution traces**: `traceVerifier` runs in polynomial time
in the encoded length of `(a, (c, t))` (which is linear in `|a| + |c| + t`). -/
theorem computableInPolyTime_traceVerifier {α : Type} (enc : α ↪ List Bool)
    (p : Polynomial ℕ) (d : Desc) :
    ComputableInPolyTime (traceVerifier enc p d) (encPair enc encTraceCert) encBool := by
  have ha : ComputableInPolyTime (fun x : α × (List Bool × ℕ) => x.1)
      (encPair enc encTraceCert) enc :=
    fst enc encTraceCert
  have hc : ComputableInPolyTime (fun x : α × (List Bool × ℕ) => x.2.1)
      (encPair enc encTraceCert) encBits :=
    (fst encBits encUnary).comp (snd enc encTraceCert)
  have ht : ComputableInPolyTime (fun x : α × (List Bool × ℕ) => x.2.2)
      (encPair enc encTraceCert) encUnary :=
    (snd encBits encUnary).comp (snd enc encTraceCert)
  have hlenC : ComputableInPolyTime (fun x : α × (List Bool × ℕ) => x.2.1.length)
      (encPair enc encTraceCert) encUnary :=
    length_bits.comp hc
  have hbound : ComputableInPolyTime (fun x : α × (List Bool × ℕ) => p.eval (enc x.1).length)
      (encPair enc encTraceCert) encUnary :=
    (unary_eval p).comp ((encoding_length enc).comp ha)
  have hle : ComputableInPolyTime
      (fun x : α × (List Bool × ℕ) => decide (x.2.1.length ≤ p.eval (enc x.1).length))
      (encPair enc encTraceCert) encBool :=
    unary_le' hlenC hbound
  have hpair : ComputableInPolyTime (fun x : α × (List Bool × ℕ) => (x.1, x.2.1))
      (encPair enc encTraceCert) (encPair enc encBits) :=
    ha.prod hc
  have hbits : ComputableInPolyTime
      (fun x : α × (List Bool × ℕ) => encPair enc encBits (x.1, x.2.1))
      (encPair enc encTraceCert) encBits :=
    encoding_comp hpair
  have hsym : ComputableInPolyTime
      (fun x : α × (List Bool × ℕ) => (encPair enc encBits (x.1, x.2.1)).map eBit)
      (encPair enc encTraceCert) (encList encUnary) :=
    computableInPolyTime_map_eBit.comp hbits
  have huIn : ComputableInPolyTime
      (fun x : α × (List Bool × ℕ) => (d, (encPair enc encBits (x.1, x.2.1)).map eBit, x.2.2))
      (encPair enc encTraceCert) eInUnary :=
    (const d).prod (hsym.prod ht)
  have hout : ComputableInPolyTime
      (fun x : α × (List Bool × ℕ) =>
        universal (d, (encPair enc encBits (x.1, x.2.1)).map eBit, x.2.2))
      (encPair enc encTraceCert) eOut :=
    computableInPolyTime_universal.comp huIn
  have hout1 : ComputableInPolyTime
      (fun x : α × (List Bool × ℕ) =>
        (universal (d, (encPair enc encBits (x.1, x.2.1)).map eBit, x.2.2)).1.map (· != 0))
      (encPair enc encTraceCert) encBits :=
    computableInPolyTime_map_ne_zero.comp ((fst (encList encUnary) encBool).comp hout)
  have hout2 : ComputableInPolyTime
      (fun x : α × (List Bool × ℕ) =>
        (universal (d, (encPair enc encBits (x.1, x.2.1)).map eBit, x.2.2)).2)
      (encPair enc encTraceCert) encBool :=
    (snd (encList encUnary) encBool).comp hout
  have heq : ComputableInPolyTime
      (fun x : α × (List Bool × ℕ) =>
        decide ((universal (d, (encPair enc encBits (x.1, x.2.1)).map eBit, x.2.2)).1.map
          (· != 0) = [true]))
      (encPair enc encTraceCert) encBool :=
    decide_eq' hout1 (const [true])
  exact bool_and' hle (bool_and' heq hout2)

/-- Helper: mapping `eBit` (`Bool.toNat`) followed by `(· != 0)` is the identity on `List Bool`. -/
private theorem map_ne_zero_map_eBit (l : List Bool) :
    (l.map eBit).map (· != 0) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.map_cons, ih]
    cases b <;> rfl

/-- Exact characterization of `traceVerifier` on the description of a concrete machine `tm`. -/
theorem traceVerifier_desc_eq_true_iff {α : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ)
    {k : ℕ} {S : Type} [Fintype S] (eS : S ↪ ℕ) (tm : MultiTapeTM k Bool S)
    (a : α) (c : List Bool) (t : ℕ) :
    traceVerifier enc p (desc eS eBit tm) (a, (c, t)) = true ↔
      c.length ≤ p.eval (enc a).length ∧ HaltsAccepting tm (encPair enc encBits (a, c)) t := by
  simp only [traceVerifier, universal_desc, map_ne_zero_map_eBit, Bool.and_eq_true,
    decide_eq_true_eq, HaltsAccepting, and_comm]

/-- Encoded trace-certificate length is at least the step count `t`. -/
theorem step_le_length_encTraceCert (c : List Bool) (t : ℕ) :
    t ≤ (encTraceCert (c, t)).length := by
  simp only [encTraceCert, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
  omega

/-- **Lemma 1 (`\label{Lemma:HardCertificates}`, `Dez14-MainNPcoNP.tex:354-361`, positive
certificates)**: given a language `L` whose elements outside a finite exceptional set `F` have
polynomial-sized certificates verified by a multi-tape Turing machine `tm`, the universal trace
verifier `traceVerifier enc p (desc eS eBit tm)` runs in polynomial time, verifies `L` cofinitely,
and transfers both non-polynomial-boundedness and eventual super-polynomiality of verification
time to trace-certificate sizes. -/
theorem lemma_hardCertificates_positive {α : Type} {enc : α ↪ List Bool} {L F : Set α}
    {p : Polynomial ℕ} {k : ℕ} {S : Type} [Fintype S] (eS : S ↪ ℕ)
    (tm : MultiTapeTM k Bool S)
    (hsound : ∀ a c t, a ∉ F → c.length ≤ p.eval (enc a).length →
      HaltsAccepting tm (encPair enc encBits (a, c)) t → a ∈ L)
    (hcomp : ∀ a ∈ L \ F, ∃ (c : List Bool) (t : ℕ),
      c.length ≤ p.eval (enc a).length ∧ HaltsAccepting tm (encPair enc encBits (a, c)) t) :
    ComputableInPolyTime (traceVerifier enc p (desc eS eBit tm))
      (encPair enc encTraceCert) encBool ∧
    (∀ a, a ∉ F → (a ∈ L ↔ ∃ w, traceVerifier enc p (desc eS eBit tm) (a, w) = true)) ∧
    ((∀ q : Polynomial ℕ, ∃ a ∈ L \ F, ∀ c t, c.length ≤ p.eval (enc a).length →
        HaltsAccepting tm (encPair enc encBits (a, c)) t → q.eval (enc a).length < t) →
      ∀ q : Polynomial ℕ, ∃ a ∈ L \ F, ∀ w,
        traceVerifier enc p (desc eS eBit tm) (a, w) = true →
        q.eval (enc a).length < (encTraceCert w).length) ∧
    ((∀ q : Polynomial ℕ, ∃ n₀ : ℕ, ∀ a ∈ L \ F, n₀ < (enc a).length →
        ∀ c t, c.length ≤ p.eval (enc a).length →
          HaltsAccepting tm (encPair enc encBits (a, c)) t → q.eval (enc a).length < t) →
      ∀ q : Polynomial ℕ, ∃ n₀ : ℕ, ∀ a ∈ L \ F, n₀ < (enc a).length →
        ∀ w, traceVerifier enc p (desc eS eBit tm) (a, w) = true →
          q.eval (enc a).length < (encTraceCert w).length) := by
  refine ⟨computableInPolyTime_traceVerifier enc p _, ?_, ?_, ?_⟩
  · intro a haF
    constructor
    · intro haL
      obtain ⟨c, t, hc, ht⟩ := hcomp a ⟨haL, haF⟩
      exact ⟨(c, t), (traceVerifier_desc_eq_true_iff enc p eS tm a c t).mpr ⟨hc, ht⟩⟩
    · rintro ⟨⟨c, t⟩, hA⟩
      obtain ⟨hc, ht⟩ := (traceVerifier_desc_eq_true_iff enc p eS tm a c t).mp hA
      exact hsound a c t haF hc ht
  · intro hnotpoly q
    obtain ⟨a, ha, hhard⟩ := hnotpoly q
    refine ⟨a, ha, fun ⟨c, t⟩ hA => ?_⟩
    obtain ⟨hc, ht⟩ := (traceVerifier_desc_eq_true_iff enc p eS tm a c t).mp hA
    exact lt_of_lt_of_le (hhard c t hc ht) (step_le_length_encTraceCert c t)
  · intro hev q
    obtain ⟨n₀, hn₀⟩ := hev q
    refine ⟨n₀, fun a ha hlen ⟨c, t⟩ hA => ?_⟩
    obtain ⟨hc, ht⟩ := (traceVerifier_desc_eq_true_iff enc p eS tm a c t).mp hA
    exact lt_of_lt_of_le (hn₀ a ha hlen c t hc ht) (step_le_length_encTraceCert c t)

/-- **Lemma 1 (`\label{Lemma:HardCertificates}`, negative certificates)**: dual statement for
negative certificates of `L` (i.e. positive certificates for `Lᶜ`). -/
theorem lemma_hardCertificates_negative {α : Type} {enc : α ↪ List Bool} {L F : Set α}
    {p : Polynomial ℕ} {k : ℕ} {S : Type} [Fintype S] (eS : S ↪ ℕ)
    (tm : MultiTapeTM k Bool S)
    (hsound : ∀ a c t, a ∉ F → c.length ≤ p.eval (enc a).length →
      HaltsAccepting tm (encPair enc encBits (a, c)) t → a ∉ L)
    (hcomp : ∀ a ∈ Lᶜ \ F, ∃ (c : List Bool) (t : ℕ),
      c.length ≤ p.eval (enc a).length ∧ HaltsAccepting tm (encPair enc encBits (a, c)) t) :
    ComputableInPolyTime (traceVerifier enc p (desc eS eBit tm))
      (encPair enc encTraceCert) encBool ∧
    (∀ a, a ∉ F → (a ∉ L ↔ ∃ w, traceVerifier enc p (desc eS eBit tm) (a, w) = true)) := by
  have h := lemma_hardCertificates_positive (L := Lᶜ) (F := F) (p := p) eS tm hsound hcomp
  exact ⟨h.1, h.2.1⟩

/-! ### Non-Vacuity Witness on a Genuine Multi-Tape Turing Machine -/

/-- **Non-vacuity of Lemma 1's hypotheses**: there exists a genuine multi-tape Turing machine
verifying the non-trivial, infinite, non-universal language `{a : List Bool | a ≠ []}` with empty
exceptional set `F = ∅` and polynomial bound `0`, instantiated through
`lemma_hardCertificates_positive`. -/
theorem lemma_hardCertificates_nonvacuous :
    ∃ (k : ℕ) (S : Type) (_ : Fintype S) (eS : S ↪ ℕ) (tm : MultiTapeTM k Bool S),
      ({a : List Bool | a ≠ []}).Nonempty ∧ ({a : List Bool | a ≠ []}ᶜ).Nonempty ∧
      ComputableInPolyTime (traceVerifier encBits 0 (desc eS eBit tm))
        (encPair encBits encTraceCert) encBool ∧
      (∀ a : List Bool, a ≠ [] ↔
        ∃ w, traceVerifier encBits 0 (desc eS eBit tm) (a, w) = true) := by
  classical
  have hpt : ComputableInPolyTime (fun p : List Bool × List Bool => !p.1.isEmpty)
      (encPair encBits encBits) encBool :=
    bool_not.comp (bitsIsEmpty.comp (fst encBits encBits))
  obtain ⟨T, Sbound, _, _, ⟨k, State, hfin, tm, htm⟩⟩ := hpt
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨k, State, inferInstance, eS, tm, ?_⟩
  let L : Set (List Bool) := {a | a ≠ []}
  have hpos := lemma_hardCertificates_positive (enc := encBits) (L := L) (F := ∅) (p := 0)
    eS tm
    (fun a c t _ _ h => by
      obtain ⟨⟨u, hu, hout⟩, _, _⟩ := htm (a, c)
      have hsame : tm.runFrom (tm.initCfg (encPair encBits encBits (a, c))) u =
          tm.runFrom (tm.initCfg (encPair encBits encBits (a, c))) t := by
        have htH : (tm.runFrom (tm.initCfg (encPair encBits encBits (a, c))) t).Halted :=
          Option.isNone_iff_eq_none.mp h.1
        grind only [runFrom_eq_of_halt]
      have heq : encBool (!a.isEmpty) = [true] := by
        rw [← hout, hsame, h.2]
      have hne : !a.isEmpty = true := encBool.injective heq
      simpa [L, List.isEmpty_iff] using hne)
    (fun a ha => by
      obtain ⟨⟨u, hu, hout⟩, _, _⟩ := htm (a, [])
      refine ⟨[], u, by simp, ?_, ?_⟩
      · exact Option.isNone_iff_eq_none.mpr hu
      · rw [hout]
        have hne : a.isEmpty = false := by simpa [L, List.isEmpty_iff] using ha.1
        change encBool (!a.isEmpty) = [true]
        rw [hne]
        rfl)
  exact ⟨⟨[true], by simp⟩, ⟨[], by simp⟩, hpos.1,
    fun a => hpos.2.1 a (Set.notMem_empty a)⟩

end Papers.arxiv_2101_00003
