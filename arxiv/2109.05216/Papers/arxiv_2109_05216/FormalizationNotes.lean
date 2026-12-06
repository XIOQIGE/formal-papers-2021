module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanru Chen, Jinguang Han, Jiguo Li, Liquan
   Chen, Song Li, "A Privacy-Preserving Logistics Information System with Traceability",
   arXiv:2109.05216, https://arxiv.org/abs/2109.05216. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05216.Traceability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.Forking
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Non-Vacuity Witness and Source Formalization Notes

This module provides:
1. A concrete prime-order pairing group family `zmodPairingFamily` (prime order `q = 7`, with
   polynomial-time encoded group and pairing operations verified against `Turing.MultiTapeTM`)
   together with an unconditional non-degenerate joint-hypothesis witness `pplist_joint_nonvacuity`
   inhabiting all PPLIST algorithms, query-bounded adversaries, and concrete Theorem 1 & Theorem 2
   bounds simultaneously.
2. Machine-checked counterexamples and attacks under standard Lean axioms documenting six
   discrepancies in the compiled LaTeX source (`main.tex`, L1–447)
   that motivate the repaired statements in `Defs.lean`, `Unforgeability.lean`, and
   `Traceability.lean`:
   * `nondegeneracy_identity_counterexample` (`main.tex:172`): unqualified non-degeneracy fails on
     identity elements.
   * `negligibility_typo_counterexample` (`main.tex:176`): literal `1 / x^z` exponent typo accepts
     non-negligible `1 / (x + 1)`.
   * `unbound_unforgeability_trivial_attack` (`main.tex:226`): unbound `YA'` admits a 0-query
     probability-1 forgery (`YA' = 0, σ' = 0`).
   * `forking_linear_bound_counterexample` (`main.tex:302, 347`): a 1-query oracle program with
     acceptance `1 / q > 0` has forking probability `0`, refuting the paper's linear forking
     advantage inequality.
   * `literal_traceability_framing_attack` (`main.tex:246-247, 255`): without
     `User-Ownership-Verify` in `Sign`, any adversary knowing only `Y_{u*}` can frame `U*` (or
     fabricate arbitrary `Y' ∉ GPU`), and any honest corrupted user `U ≠ U*` trivially satisfies
     `PK_{U*}' ≠ PK_{U*}`.
   * `theorem2_inverted_bound_counterexample` (`main.tex:352, 400`): a concrete 1-`Sign`-query
     `TraceAdversary` on `zmodPairingFamily` achieves `traceabilityAdvantage = 1 > 1/2`, refuting
     the paper's stated equality `ε = max { (1/2) (1/q) (1/ϱ) ε₁, (1/2) ε₂ }` (and proof variant
     with `1 / (q - 1)`).

## Main definitions

* `Papers.arxiv_2109_05216.zmod7GroupFamily`,
  `Papers.arxiv_2109_05216.zmodPairingFamily`: concrete prime-order (`q = 7`) pairing group
  family inhabiting `Cslib.Crypto.PairingGroupFamily`.

## Main results

* `Papers.arxiv_2109_05216.pplist_joint_nonvacuity`: unconditional non-degenerate joint witness
  for all eight PPLIST algorithms, query-bounded adversaries, and Theorems 1–2.
* `Papers.arxiv_2109_05216.nondegeneracy_identity_counterexample` (`main.tex:172`).
* `Papers.arxiv_2109_05216.negligibility_typo_counterexample` (`main.tex:176`).
* `Papers.arxiv_2109_05216.unbound_unforgeability_trivial_attack` (`main.tex:226`).
* `Papers.arxiv_2109_05216.forking_linear_bound_counterexample` (`main.tex:302, 347`).
* `Papers.arxiv_2109_05216.literal_traceability_framing_attack` (`main.tex:246-247, 255`).
* `Papers.arxiv_2109_05216.theorem2_inverted_bound_counterexample` (`main.tex:352, 400`).
-/

public section

namespace Papers.arxiv_2109_05216

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.OracleComp Cslib.Probability
  Cslib.RandomOracle Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete Prime-Order Pairing Group Family (`q = 7`) -/

/-- Canonical embedding of `Unit` as the empty bit string. -/
@[expose]
def encUnit : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

/-- Encoded addition on `ZMod 7` using unary length representation `List.replicate x.val true`. -/
@[expose]
def zmod7Add (p : Unit × List Bool × List Bool) : List Bool :=
  List.replicate ((p.2.1.length + p.2.2.length) % 7) true

/-- Encoded scalar multiplication on `ZMod 7` taking binary `a : ℕ` and unary bit-string input. -/
@[expose]
def zmod7Smul (p : Unit × ℕ × List Bool) : List Bool :=
  List.replicate (((p.2.1 % 7) * p.2.2.length) % 7) true

/-- Encoded symmetric bilinear pairing `(u, v) ↦ u * v` on `ZMod 7`. -/
@[expose]
def zmod7PairEncoded (p : Unit × List Bool × List Bool) : List Bool :=
  List.replicate ((p.2.1.length * p.2.2.length) % 7) true

/-- Constant order `7` is computable in polynomial time. -/
theorem computableInPolyTime_zmod7Order :
    ComputableInPolyTime (fun _ : Unit => (7 : ℕ)) encUnit encNat :=
  ComputableInPolyTime.const 7

/-- Encoded generator `1 : ZMod 7` is computable in polynomial time. -/
theorem computableInPolyTime_zmod7Gen :
    ComputableInPolyTime (fun _ : Unit => List.replicate (1 : ZMod 7).val true) encUnit encBits :=
  ComputableInPolyTime.const (List.replicate (1 : ZMod 7).val true)

/-- Encoded addition `zmod7Add` is computable in polynomial time. -/
theorem computableInPolyTime_zmod7Add :
    ComputableInPolyTime zmod7Add (encDescBitsPair encUnit) encBits := by
  have h2 : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => p.2)
      (encDescBitsPair encUnit) (encPair encBits encBits) :=
    ComputableInPolyTime.snd encUnit (encPair encBits encBits)
  have hbx : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => p.2.1)
      (encDescBitsPair encUnit) encBits :=
    ComputableInPolyTime.fst' h2
  have hby : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => p.2.2)
      (encDescBitsPair encUnit) encBits :=
    ComputableInPolyTime.snd' h2
  have hlx : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => p.2.1.length)
      (encDescBitsPair encUnit) encUnary :=
    ComputableInPolyTime.length_bits_comp hbx
  have hly : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => p.2.2.length)
      (encDescBitsPair encUnit) encUnary :=
    ComputableInPolyTime.length_bits_comp hby
  have hmod : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool => (p.2.1.length + p.2.2.length) % 7)
      (encDescBitsPair encUnit) encUnary :=
    ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_add' hlx hly)
      (ComputableInPolyTime.const 7)
  have hfun : (fun p : Unit × List Bool × List Bool =>
      encUnary ((p.2.1.length + p.2.2.length) % 7)) = zmod7Add :=
    funext fun _ => encUnary_apply _
  have hc := ComputableInPolyTime.encoding_comp hmod
  rwa [hfun] at hc

/-- Encoded scalar multiplication `zmod7Smul` is computable in polynomial time. -/
theorem computableInPolyTime_zmod7Smul :
    ComputableInPolyTime zmod7Smul (encPair encUnit (encPair encNat encBits)) encBits := by
  have h2 : ComputableInPolyTime (fun p : Unit × ℕ × List Bool => p.2)
      (encPair encUnit (encPair encNat encBits)) (encPair encNat encBits) :=
    ComputableInPolyTime.snd encUnit (encPair encNat encBits)
  have ha : ComputableInPolyTime (fun p : Unit × ℕ × List Bool => p.2.1)
      (encPair encUnit (encPair encNat encBits)) encNat :=
    ComputableInPolyTime.fst' h2
  have hbx : ComputableInPolyTime (fun p : Unit × ℕ × List Bool => p.2.2)
      (encPair encUnit (encPair encNat encBits)) encBits :=
    ComputableInPolyTime.snd' h2
  have hamod_bin : ComputableInPolyTime (fun p : Unit × ℕ × List Bool => p.2.1 % 7)
      (encPair encUnit (encPair encNat encBits)) encNat :=
    ComputableInPolyTime.binary_mod' ha (ComputableInPolyTime.const 7)
  have hamod_un : ComputableInPolyTime (fun p : Unit × ℕ × List Bool => p.2.1 % 7)
      (encPair encUnit (encPair encNat encBits)) encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hamod_bin (ComputableInPolyTime.const 6)
      (fun p => Nat.lt_succ_iff.mp (Nat.mod_lt p.2.1 (by omega)))
  have hlx : ComputableInPolyTime (fun p : Unit × ℕ × List Bool => p.2.2.length)
      (encPair encUnit (encPair encNat encBits)) encUnary :=
    ComputableInPolyTime.length_bits_comp hbx
  have hres : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool => ((p.2.1 % 7) * p.2.2.length) % 7)
      (encPair encUnit (encPair encNat encBits)) encUnary :=
    ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_mul' hamod_un hlx)
      (ComputableInPolyTime.const 7)
  have hfun : (fun p : Unit × ℕ × List Bool =>
      encUnary (((p.2.1 % 7) * p.2.2.length) % 7)) = zmod7Smul :=
    funext fun _ => encUnary_apply _
  have hc := ComputableInPolyTime.encoding_comp hres
  rwa [hfun] at hc

/-- Encoded pairing `zmod7PairEncoded` is computable in polynomial time. -/
theorem computableInPolyTime_zmod7PairEncoded :
    ComputableInPolyTime zmod7PairEncoded (encDescBitsPair encUnit) encBits := by
  have h2 : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => p.2)
      (encDescBitsPair encUnit) (encPair encBits encBits) :=
    ComputableInPolyTime.snd encUnit (encPair encBits encBits)
  have hbx : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => p.2.1)
      (encDescBitsPair encUnit) encBits :=
    ComputableInPolyTime.fst' h2
  have hby : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => p.2.2)
      (encDescBitsPair encUnit) encBits :=
    ComputableInPolyTime.snd' h2
  have hlx : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => p.2.1.length)
      (encDescBitsPair encUnit) encUnary :=
    ComputableInPolyTime.length_bits_comp hbx
  have hly : ComputableInPolyTime (fun p : Unit × List Bool × List Bool => p.2.2.length)
      (encDescBitsPair encUnit) encUnary :=
    ComputableInPolyTime.length_bits_comp hby
  have hmod : ComputableInPolyTime
      (fun p : Unit × List Bool × List Bool => (p.2.1.length * p.2.2.length) % 7)
      (encDescBitsPair encUnit) encUnary :=
    ComputableInPolyTime.unary_mod' (ComputableInPolyTime.unary_mul' hlx hly)
      (ComputableInPolyTime.const 7)
  have hfun : (fun p : Unit × List Bool × List Bool =>
      encUnary ((p.2.1.length * p.2.2.length) % 7)) = zmod7PairEncoded :=
    funext fun _ => encUnary_apply _
  have hc := ComputableInPolyTime.encoding_comp hmod
  rwa [hfun] at hc

/-- Concrete prime-order group family over `ZMod 7` with generator `1` and unary element encodings,
certifying polynomial-time computability of all group operations. -/
abbrev zmod7GroupFamily : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := encUnit
  order _ := 7
  prime_order _ := by decide
  Carrier _ := ZMod 7
  addCommGroup _ := inferInstance
  module _ := inferInstance
  generator _ := (1 : ZMod 7)
  card_carrier _ := by simp [Nat.card_eq_fintype_card, ZMod.card]
  generator_ne_zero _ := by decide
  encode _ x := List.replicate x.val true
  encode_injective _ x y h := by
    have hlen : x.val = y.val := by
      simpa only [List.length_replicate] using congrArg List.length h
    exact ZMod.val_injective 7 hlen
  add := zmod7Add
  add_encode _ x y := by
    simp only [zmod7Add, List.length_replicate, ZMod.val_add]
  smul := zmod7Smul
  smul_encode _ a x := by
    simp only [zmod7Smul, List.length_replicate, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast]
  computableInPolyTime_order := computableInPolyTime_zmod7Order
  computableInPolyTime_generator := computableInPolyTime_zmod7Gen
  computableInPolyTime_add := computableInPolyTime_zmod7Add
  computableInPolyTime_smul := computableInPolyTime_zmod7Smul

/-- Concrete symmetric prime-order pairing group family (`q = 7`, `e(u, v) = u * v` on `ZMod 7`)
inhabiting `Cslib.Crypto.PairingGroupFamily`. -/
abbrev zmodPairingFamily : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator
    zmod7GroupFamily
    zmod7GroupFamily.self
    zmod7GroupFamily.self
    (fun _ (u v : ZMod 7) => u * v)
    (fun _ (α β : ZMod 7) => by
      change (α * (1 : ZMod 7)) * (β * (1 : ZMod 7)) = (α * β) * (1 : ZMod 7)
      ring)
    zmod7PairEncoded
    (fun _ (u v : ZMod 7) => by
      change zmod7PairEncoded ((), List.replicate u.val true, List.replicate v.val true) =
        List.replicate (u * v).val true
      simp only [zmod7PairEncoded, List.length_replicate, ZMod.val_mul])
    computableInPolyTime_zmod7PairEncoded

/-! ### Unconditional Non-Degenerate Joint Witness -/

/-- Non-trivial concrete forger on `zmodPairingFamily` (`n = 2`, `M = ℕ`) making 1 `H₁` query,
1 `H₂` query, and 1 `Sign` query, certifying non-vacuity of `UnforgeForger.CallBounded`. -/
private noncomputable def sampleUnforgeForger : UnforgeForger zmodPairingFamily () ℕ 2 where
  Coins := Unit
  coins := PMF.pure ()
  forge pks _ := do
    let ps : Pseudonym zmodPairingFamily () := ⟨(2 : ZMod 7), (5 : ZMod 7)⟩
    let agY : Finset (zmodPairingFamily.G₁.Carrier ()) := {pks 0, pks 1}
    let _ ← OracleComp.query (UnforgeQuery.h₁ ps 42)
    let _ ← OracleComp.query (UnforgeQuery.h₂ (pks 0) agY)
    let sig ← OracleComp.query (UnforgeQuery.sign 0 agY ps 42)
    return { sig := sig, pseudonym := ps, msg := 42, agY := agY }

private theorem sampleUnforgeForger_callBounded :
    sampleUnforgeForger.CallBounded 2 2 1 where
  h₁_bounded pks _ := by
    let ps : Pseudonym zmodPairingFamily () := ⟨(2 : ZMod 7), (5 : ZMod 7)⟩
    let agY : Finset (zmodPairingFamily.G₁.Carrier ()) := {pks 0, pks 1}
    have hq1 : (OracleComp.query (spec := UnforgeSpec zmodPairingFamily () ℕ 2)
        (UnforgeQuery.h₁ ps 42)).IsCostBounded (h₁Cost zmodPairingFamily () ℕ 2) 1 := by
      simpa using IsCostBounded.query (cost := h₁Cost zmodPairingFamily () ℕ 2)
        (UnforgeQuery.h₁ ps 42)
    have hq2 : (OracleComp.query (spec := UnforgeSpec zmodPairingFamily () ℕ 2)
        (UnforgeQuery.h₂ (pks 0) agY)).IsCostBounded (h₁Cost zmodPairingFamily () ℕ 2) 0 := by
      simpa using IsCostBounded.query (cost := h₁Cost zmodPairingFamily () ℕ 2)
        (UnforgeQuery.h₂ (pks 0) agY)
    have hq3 : (OracleComp.query (spec := UnforgeSpec zmodPairingFamily () ℕ 2)
        (UnforgeQuery.sign 0 agY ps 42)).IsCostBounded (h₁Cost zmodPairingFamily () ℕ 2) 0 := by
      simpa using IsCostBounded.query (cost := h₁Cost zmodPairingFamily () ℕ 2)
        (UnforgeQuery.sign 0 agY ps 42)
    exact (hq1.bind fun _ => hq2.bind fun _ => hq3.bind fun _ =>
      IsCostBounded.pure _ 0).mono (by omega)
  h₂_bounded pks _ := by
    let ps : Pseudonym zmodPairingFamily () := ⟨(2 : ZMod 7), (5 : ZMod 7)⟩
    let agY : Finset (zmodPairingFamily.G₁.Carrier ()) := {pks 0, pks 1}
    have hq1 : (OracleComp.query (spec := UnforgeSpec zmodPairingFamily () ℕ 2)
        (UnforgeQuery.h₁ ps 42)).IsCostBounded (h₂Cost zmodPairingFamily () ℕ 2) 0 := by
      simpa using IsCostBounded.query (cost := h₂Cost zmodPairingFamily () ℕ 2)
        (UnforgeQuery.h₁ ps 42)
    have hq2 : (OracleComp.query (spec := UnforgeSpec zmodPairingFamily () ℕ 2)
        (UnforgeQuery.h₂ (pks 0) agY)).IsCostBounded (h₂Cost zmodPairingFamily () ℕ 2) 1 := by
      simpa using IsCostBounded.query (cost := h₂Cost zmodPairingFamily () ℕ 2)
        (UnforgeQuery.h₂ (pks 0) agY)
    have hq3 : (OracleComp.query (spec := UnforgeSpec zmodPairingFamily () ℕ 2)
        (UnforgeQuery.sign 0 agY ps 42)).IsCostBounded (h₂Cost zmodPairingFamily () ℕ 2) 0 := by
      simpa using IsCostBounded.query (cost := h₂Cost zmodPairingFamily () ℕ 2)
        (UnforgeQuery.sign 0 agY ps 42)
    exact (hq1.bind fun _ => hq2.bind fun _ => hq3.bind fun _ =>
      IsCostBounded.pure _ 0).mono (by omega)
  sign_bounded pks _ := by
    let ps : Pseudonym zmodPairingFamily () := ⟨(2 : ZMod 7), (5 : ZMod 7)⟩
    let agY : Finset (zmodPairingFamily.G₁.Carrier ()) := {pks 0, pks 1}
    have hq1 : (OracleComp.query (spec := UnforgeSpec zmodPairingFamily () ℕ 2)
        (UnforgeQuery.h₁ ps 42)).IsCostBounded (signCost zmodPairingFamily () ℕ 2) 0 := by
      simpa using IsCostBounded.query (cost := signCost zmodPairingFamily () ℕ 2)
        (UnforgeQuery.h₁ ps 42)
    have hq2 : (OracleComp.query (spec := UnforgeSpec zmodPairingFamily () ℕ 2)
        (UnforgeQuery.h₂ (pks 0) agY)).IsCostBounded (signCost zmodPairingFamily () ℕ 2) 0 := by
      simpa using IsCostBounded.query (cost := signCost zmodPairingFamily () ℕ 2)
        (UnforgeQuery.h₂ (pks 0) agY)
    have hq3 : (OracleComp.query (spec := UnforgeSpec zmodPairingFamily () ℕ 2)
        (UnforgeQuery.sign 0 agY ps 42)).IsCostBounded (signCost zmodPairingFamily () ℕ 2) 1 := by
      simpa using IsCostBounded.query (cost := signCost zmodPairingFamily () ℕ 2)
        (UnforgeQuery.sign 0 agY ps 42)
    exact (hq1.bind fun _ => hq2.bind fun _ => hq3.bind fun _ =>
      IsCostBounded.pure _ 0).mono (by omega)

/-- Non-trivial concrete two-stage traceability adversary on `zmodPairingFamily` (`n = 2`,
`M = ℕ`), querying `H₁`, `H₂`, and `Sign` in Stage 1 and responding in Stage 2. -/
private noncomputable def sampleTraceAdversary : TraceAdversary zmodPairingFamily () ℕ 2 where
  Coins := Unit
  State := Unit
  coins := PMF.pure ()
  stage1 pks _ _ _ := do
    let out ← sampleUnforgeForger.forge pks ()
    return (⟨out, ((1 : ZMod 7), (3 : ZMod 7))⟩, ())
  stage2 _ c := PMF.pure (c, 0)

private theorem sampleTraceAdversary_callBounded :
    sampleTraceAdversary.CallBounded 2 2 1 where
  h₁_bounded pks _ _ _ :=
    (sampleUnforgeForger_callBounded.h₁_bounded pks ()).bind (m := 0) fun _ =>
      IsCostBounded.pure _ 0
  h₂_bounded pks _ _ _ :=
    (sampleUnforgeForger_callBounded.h₂_bounded pks ()).bind (m := 0) fun _ =>
      IsCostBounded.pure _ 0
  sign_bounded pks _ _ _ :=
    (sampleUnforgeForger_callBounded.sign_bounded pks ()).bind (m := 0) fun _ =>
      IsCostBounded.pure _ 0

/-- **Unconditional non-degenerate joint-hypothesis witness** inhabiting `PairingGroupFamily`
(`q = 7`), two distinct logistics stations (`n = 2`), an honest user (`xᵤ = 4`) and trace party
(`xₜ = 3`), all eight PPLIST algorithms (`keyGen`, `userPseudonym`, `publicKeyAggregation`,
`singleStationSign`, `signAggregation`, `userOwnershipSigma`, `verify`, `trace`), and both
query-bounded adversary interfaces (`UnforgeForger.CallBounded`, `TraceAdversary.CallBounded`)
with the concrete Theorem 1 and Theorem 2 security bounds instantiated simultaneously. -/
theorem pplist_joint_nonvacuity :
    ∃ (P : PairingGroupFamily) (d : P.G₀.Desc) (F : UnforgeForger P d ℕ 2)
      (A : TraceAdversary P d ℕ 2),
      P.G₀.order d = 7 ∧
      P.pair d (P.G₀.generator d) (P.G₁.generator d) ≠ 0 ∧
      F.CallBounded 2 2 1 ∧
      A.CallBounded 2 2 1 ∧
      (∃ (x : Fin 2 → ZMod (P.G₀.order d)) (xₜ xᵤ : ZMod (P.G₀.order d))
          (H₁ : Pseudonym P d × ℕ → P.G₀.Carrier d)
          (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
          (H₃ : ZMod (P.G₀.order d) × ℕ → ZMod (P.G₀.order d)),
        x 0 ≠ x 1 ∧ xᵤ ≠ 0 ∧ xₜ ≠ 0 ∧
        let ps := userPseudonym P d H₃ xᵤ (xₜ • P.G₁.generator d) 42
        let agY := Finset.univ.image (fun i : Fin 2 => x i • P.G₁.generator d)
        let ya := publicKeyAggregation P d H₂ agY
        let σ := signAggregation P d Finset.univ
          (fun i => singleStationSign P d H₁ H₂ (x i) agY ps 42)
        verify P d σ (H₁ (ps, 42)) ya = true ∧
        trace P d σ xₜ ps (H₁ (ps, 42)) ya = some (xᵤ • P.G₁.generator d) ∧
        OwnershipRelation P d (H₃ (xᵤ, 42), xᵤ)
          (xₜ • P.G₁.generator d, (ps.c₁, ps.c₂))) ∧
      (unforgeAdvantage P d 2 F : ℝ) ≤
        (2 : ℝ) * ((2 + 1 + 1 : ℕ) : ℝ) *
          (((2 + 1 + 1 : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
            √(((2 + 1 + 1 : ℕ) : ℝ) *
              (coCdhPMFAdvantage P d (unforgeCoCdhReduction P d F 2 2 1) : ℝ))) ∧
      (traceabilityAdvantage P d 2 A : ℝ) ≤
        (2 : ℝ) * ((2 + 1 + 1 : ℕ) : ℝ) *
          (((2 + 1 + 1 : ℕ) : ℝ) / (P.G₀.order d : ℝ) +
            √(((2 + 1 + 1 : ℕ) : ℝ) *
              (coCdhPMFAdvantage P d (traceCoCdhReduction P d A 2 2 1) : ℝ))) +
        (1 / (P.G₀.order d : ℝ) +
          √(dlPMFAdvantage P d (traceDlogReduction P d 2 A) : ℝ)) := by
  refine ⟨zmodPairingFamily, (), sampleUnforgeForger, sampleTraceAdversary, rfl,
    zmodPairingFamily.pair_generator_ne_zero (d := ()), sampleUnforgeForger_callBounded,
    sampleTraceAdversary_callBounded, ?_,
    pplist_unforgeability_concrete zmodPairingFamily () sampleUnforgeForger
      sampleUnforgeForger_callBounded,
    pplist_traceability_concrete zmodPairingFamily () sampleTraceAdversary
      sampleTraceAdversary_callBounded⟩
  let x : Fin 2 → ZMod 7 := ![2, 5]
  let xₜ : ZMod 7 := 3
  let xᵤ : ZMod 7 := 4
  let H₁ : Pseudonym zmodPairingFamily () × ℕ → ZMod 7 := fun _ => (6 : ZMod 7)
  let H₂ : ZMod 7 × Finset (ZMod 7) → ZMod 7 := fun p => p.1 + 1
  let H₃ : ZMod 7 × ℕ → ZMod 7 := fun _ => (5 : ZMod 7)
  refine ⟨x, xₜ, xᵤ, H₁, H₂, H₃, by decide, by decide, by decide, ?_⟩
  have hinj : Set.InjOn (fun i : Fin 2 => x i • zmodPairingFamily.G₁.generator ())
      ↑(Finset.univ : Finset (Fin 2)) := by
    intro a _ b _ hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; exact (by decide : (2 : ZMod 7) ≠ 5) (by simpa [x, zmodPairingFamily] using hab)
    · exfalso; exact (by decide : (5 : ZMod 7) ≠ 2) (by simpa [x, zmodPairingFamily] using hab)
    · rfl
  have hver := verify_honest_sign zmodPairingFamily () H₁ H₂ Finset.univ x hinj
    (userPseudonym zmodPairingFamily () H₃ xᵤ (xₜ • zmodPairingFamily.G₁.generator ()) 42) 42
  have htr := trace_honest zmodPairingFamily () H₃ xᵤ xₜ 42 _ _ _ hver
  exact ⟨hver, htr, ⟨rfl, rfl⟩⟩

/-! ### Counterexamples to Source-Paper Discrepancies (`main.tex`, L1–447) -/

/-- **Formalization Note 1 (`main.tex:172`, Bilinear-map non-degeneracy)**: the source states
`∀ g ∈ G₁, h ∈ G₂, e(g, h) ≠ 1_ι` without excluding the group identities. In every bilinear pairing
group, pairing with either identity yields the target identity `0`. The intended condition is
non-degeneracy on non-identity elements (or `e(g₁, g₂) ≠ 0`, formalized in `pair_eq_zero_iff`). -/
theorem nondegeneracy_identity_counterexample (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u : P.G₀.Carrier d) (v : P.G₁.Carrier d) :
    P.pair d 0 v = 0 ∧ P.pair d u 0 = 0 :=
  ⟨by simp, map_zero (P.pair d u)⟩

/-- **Formalization Note 2 (`main.tex:176`, Negligibility typo)**: the source writes
`"for any k ∈ ℕ, there exists z ∈ ℕ such that ε(x) < 1 / x^z when x > z"`, using `z` rather than
`k` in the exponent. The inverse-linear function `ε(x) = 1 / (x + 1)` satisfies that literal
formula (taking `z = 0`), even though it is not negligible (`¬ Negligible ε`). -/
theorem negligibility_typo_counterexample :
    let ε : ℕ → ℝ≥0 := fun x => ((x + 1 : ℕ) : ℝ≥0)⁻¹
    (∀ _k : ℕ, ∃ z : ℕ, ∀ x > z, (ε x : ℝ) < 1 / (x : ℝ) ^ z) ∧ ¬ Negligible ε := by
  intro ε
  refine ⟨fun _ => ⟨0, fun x hx => ?_⟩, ?_⟩
  · simp only [pow_zero, div_one, ε, NNReal.coe_inv, NNReal.coe_natCast]
    have hx1 : (1 : ℝ) < ((x + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
      push_cast
      linarith
    exact inv_lt_one_iff₀.mpr (Or.inr hx1)
  · intro hneg
    have hev : ∀ᶠ (x : ℕ) in Filter.atTop, ((x : ℝ≥0) ^ 2 * ε x) < 1 :=
      (hneg 2).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    set x := max N 2
    have hlt := hN x (le_max_left N 2)
    have hltR : (x : ℝ) ^ 2 * ((x : ℝ) + 1)⁻¹ < 1 := by
      have := NNReal.coe_lt_coe.mpr hlt
      simpa only [ε, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast,
        NNReal.coe_one, NNReal.coe_add, Nat.cast_add, Nat.cast_one] using this
    have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_max_right N 2
    have hpos : (0 : ℝ) < (x : ℝ) + 1 := by linarith
    have hmul : (x : ℝ) ^ 2 < (x : ℝ) + 1 := by
      have := (mul_lt_mul_iff_left₀ hpos).mpr hltR
      rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one, one_mul] at this
    nlinarith

/-- **Formalization Note 3 (`main.tex:226`, Unbound `YA'` in §2.4.1 Unforgeability Output)**: the
literal unforgeability output lets the adversary supply both `AgY` and `YA'` without requiring
`YA' = publicKeyAggregation H₂ AgY`. Setting `YA' = 0` and `σ' = 0` makes `verify` accept for
*every* random oracle `H₁`, pseudonym `ps`, and message `m` with zero oracle queries (probability
`1`). -/
theorem unbound_unforgeability_trivial_attack {M : Type*} (P : PairingGroupFamily)
    (d : P.G₀.Desc) (H₁ : Pseudonym P d × M → P.G₀.Carrier d) (ps : Pseudonym P d) (m : M) :
    verify P d 0 (H₁ (ps, m)) 0 = true := by
  rw [verify_eq_true_iff]
  simp

/-- **Formalization Note 4 (`main.tex:302, 347`, Literal Theorem 1 linear forking bound)**: on any
prime-order group of order `q`, the 1-query oracle program `A` that accepts index `0` iff its
random-oracle reply equals `0` has acceptance probability `acc = 1 / q > 0`, yet forking
probability `frk = 0` (since two accepting runs necessarily agree on `0`). Hence for every
`ϱ ≥ 1`, `frk = 0 < (1 / q) * (1 / (q - 1)) * (1 / ϱ) * acc`, refuting the paper's linear
advantage inequality `main.tex:347` and showing that the quadratic Bellare–Neven loss
`acc² / Q₂ - acc / q` in `pplist_unforgeability_cocdh_lower` is unavoidable. -/
theorem forking_linear_bound_counterexample (q ϱ : ℕ) [Fact q.Prime] (hϱ : 1 ≤ ϱ) :
    let A : Unit → (Fin 1 → ZMod q) → Option (Fin 1) × Unit :=
      fun _ h => if h 0 = 0 then (some 0, ()) else (none, ())
    let acc := (Forking.accept (PMF.pure ()) A true).toReal
    let frk := ((Forking.fork (PMF.pure ()) A).map Option.isSome true).toReal
    acc = (q : ℝ)⁻¹ ∧ frk = 0 ∧
      frk < (1 / (q : ℝ)) * (1 / ((q : ℝ) - 1)) * (1 / (ϱ : ℝ)) * acc := by
  intro A acc frk
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith
  have hϱ_pos : (0 : ℝ) < (ϱ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hacc : acc = (q : ℝ)⁻¹ := by
    have hpmf : Forking.accept (PMF.pure ()) A true = ((q : ℝ≥0∞))⁻¹ := by
      unfold Forking.accept
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.bind_apply,
        PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_pi, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, pow_one, ZMod.card, A]
      rw [tsum_eq_single (fun _ : Fin 1 => (0 : ZMod q))]
      · simp
      · intro h hne
        have h0 : h 0 ≠ 0 := by
          intro hz
          apply hne
          funext i
          fin_cases i
          exact hz
        simp [h0]
    simp only [acc, hpmf, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hfrk : frk = 0 := by
    have hnone : ∀ r ∈ (Forking.fork (PMF.pure ()) A).support, r = none := by
      intro r hr
      cases r with
      | none => rfl
      | some p =>
        rcases p with ⟨j, out, out'⟩
        obtain ⟨_, _, h, h', -, hne, h1, h2⟩ := Forking.mem_support_fork hr
        dsimp only [A] at h1 h2
        split_ifs at h1 with hz1
        · split_ifs at h2 with hz2
          · fin_cases j
            exact (hne (hz1.trans hz2.symm)).elim
          · cases h2
        · cases h1
    have hzero : (Forking.fork (PMF.pure ()) A).map Option.isSome true = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun r => ?_
      by_cases hr : r ∈ (Forking.fork (PMF.pure ()) A).support
      · rw [hnone r hr]; simp
      · rw [PMF.mem_support_iff, not_not] at hr
        simp [hr]
    simp only [frk, hzero, ENNReal.toReal_zero]
  refine ⟨hacc, hfrk, ?_⟩
  rw [hfrk, hacc]
  positivity

/-- **Formalization Note 5 (`main.tex:246-247, 255`, Literal §2.4.2 Traceability Game Attacks)**:
In the literal §2.4.2 game, `Sign` does not enforce `User-Ownership-Verify` and the winning
predicate accepts any `PK_{U*}' ∉ GPU` or `PK_{U*}' ≠ PK_{U*} ∈ GPU`:
1. Knowing only `Y_{u*} = x_{u*} • g₂` and `Yₜ = xₜ • g₂` (without `x_{u*}`), the adversary forms
   `ps = ⟨k • g₂, k • Yₜ + Y_{u*}⟩`; querying honest stations yields a valid signature tracing to
   `some (x_{u*} • g₂)` (probability-1 framing of `U*`).
2. Replacing `Y_{u*}` with any arbitrary `y' ∈ G₂` (including unregistered `y' ∉ GPU`) yields a
   valid signature tracing to `some y'` with probability 1.
3. Any corrupted user `x_c ≠ x_{u*}` honestly generates a pseudonym and signature tracing to
   `some (x_c • g₂)` with `x_c • g₂ ≠ x_{u*} • g₂`, trivially winning the literal
   `PK_{U*}' ≠ PK_{U*} ∈ GPU` condition with probability 1. -/
theorem literal_traceability_framing_attack {ι M : Type*} (P : PairingGroupFamily)
    (d : P.G₀.Desc) (H₁ : Pseudonym P d × M → P.G₀.Carrier d)
    (H₂ : P.G₁.Carrier d × Finset (P.G₁.Carrier d) → ZMod (P.G₀.order d))
    (H₃ : ZMod (P.G₀.order d) × M → ZMod (P.G₀.order d))
    (s : Finset ι) (x : ι → ZMod (P.G₀.order d))
    (hinj : Set.InjOn (fun i => x i • P.G₁.generator d) s)
    (xₜ xStar xCorrupt k : ZMod (P.G₀.order d)) (hne : xCorrupt ≠ xStar)
    (yUnreg : P.G₁.Carrier d) (m : M) :
    let agY := s.image (fun i => x i • P.G₁.generator d)
    let ya := publicKeyAggregation P d H₂ agY
    let yₜ := xₜ • P.G₁.generator d
    let psFrame : Pseudonym P d := ⟨k • P.G₁.generator d, k • yₜ + xStar • P.G₁.generator d⟩
    let σFrame := signAggregation P d s (fun i => singleStationSign P d H₁ H₂ (x i) agY psFrame m)
    let psUnreg : Pseudonym P d := ⟨k • P.G₁.generator d, k • yₜ + yUnreg⟩
    let σUnreg := signAggregation P d s (fun i => singleStationSign P d H₁ H₂ (x i) agY psUnreg m)
    let psCorrupt := userPseudonym P d H₃ xCorrupt yₜ m
    let σCorrupt := signAggregation P d s
      (fun i => singleStationSign P d H₁ H₂ (x i) agY psCorrupt m)
    trace P d σFrame xₜ psFrame (H₁ (psFrame, m)) ya = some (xStar • P.G₁.generator d) ∧
      trace P d σUnreg xₜ psUnreg (H₁ (psUnreg, m)) ya = some yUnreg ∧
      trace P d σCorrupt xₜ psCorrupt (H₁ (psCorrupt, m)) ya = some (xCorrupt • P.G₁.generator d) ∧
      xCorrupt • P.G₁.generator d ≠ xStar • P.G₁.generator d := by
  intro agY ya yₜ psFrame σFrame psUnreg σUnreg psCorrupt σCorrupt
  have hvFrame : verify P d σFrame (H₁ (psFrame, m)) ya = true :=
    verify_honest_sign P d H₁ H₂ s x hinj psFrame m
  have hvUnreg : verify P d σUnreg (H₁ (psUnreg, m)) ya = true :=
    verify_honest_sign P d H₁ H₂ s x hinj psUnreg m
  have hvCorrupt : verify P d σCorrupt (H₁ (psCorrupt, m)) ya = true :=
    verify_honest_sign P d H₁ H₂ s x hinj psCorrupt m
  refine ⟨?_, ?_, trace_honest P d H₃ xCorrupt xₜ m σCorrupt (H₁ (psCorrupt, m)) ya hvCorrupt, ?_⟩
  · rw [trace_eq_some_iff]
    refine ⟨hvFrame, ?_⟩
    simp only [psFrame, yₜ, smul_smul, mul_comm xₜ k, add_sub_cancel_left]
  · rw [trace_eq_some_iff]
    refine ⟨hvUnreg, ?_⟩
    simp only [psUnreg, yₜ, smul_smul, mul_comm xₜ k, add_sub_cancel_left]
  · intro heq
    exact hne (P.G₁.toFamily.smul_generator_injective d heq)

/-- Concrete 1-`Sign`-query traceability adversary on `zmodPairingFamily` (`q = 7, n = 1`) that
recovers `xStar` from `yStar : ZMod 7` directly (`yStar = xStar • 1`), queries the station once on
`ps = ⟨0, yStar⟩`, and executes the honest `User-Ownership-Verify` prover with witness
`(0, xStar)`. -/
private noncomputable def dlBreakTraceAdversary : TraceAdversary zmodPairingFamily () ℕ 1 where
  Coins := Unit
  State := ZMod 7
  coins := PMF.pure ()
  stage1 pks _ yStar _ := do
    let ps : Pseudonym zmodPairingFamily () := ⟨(0 : ZMod 7), yStar⟩
    let agY : Finset (zmodPairingFamily.G₁.Carrier ()) := {pks 0}
    let sig ← OracleComp.query (UnforgeQuery.sign 0 agY ps 0)
    return (⟨{ sig := sig, pseudonym := ps, msg := 0, agY := agY },
      ((0 : ZMod 7), (0 : ZMod 7))⟩, yStar)
  stage2 yStar c := PMF.pure (0, -(c * yStar))

private theorem dlBreakTraceAdversary_callBounded :
    dlBreakTraceAdversary.CallBounded 0 0 1 where
  h₁_bounded pks _ yStar _ := by
    let ps : Pseudonym zmodPairingFamily () := ⟨(0 : ZMod 7), yStar⟩
    let agY : Finset (zmodPairingFamily.G₁.Carrier ()) := {pks 0}
    have hq : (OracleComp.query (spec := UnforgeSpec zmodPairingFamily () ℕ 1)
        (UnforgeQuery.sign 0 agY ps 0)).IsCostBounded
        (h₁Cost zmodPairingFamily () ℕ 1) 0 := by
      simpa using IsCostBounded.query (cost := h₁Cost zmodPairingFamily () ℕ 1)
        (UnforgeQuery.sign 0 agY ps 0)
    exact (hq.bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
  h₂_bounded pks _ yStar _ := by
    let ps : Pseudonym zmodPairingFamily () := ⟨(0 : ZMod 7), yStar⟩
    let agY : Finset (zmodPairingFamily.G₁.Carrier ()) := {pks 0}
    have hq : (OracleComp.query (spec := UnforgeSpec zmodPairingFamily () ℕ 1)
        (UnforgeQuery.sign 0 agY ps 0)).IsCostBounded
        (h₂Cost zmodPairingFamily () ℕ 1) 0 := by
      simpa using IsCostBounded.query (cost := h₂Cost zmodPairingFamily () ℕ 1)
        (UnforgeQuery.sign 0 agY ps 0)
    exact (hq.bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
  sign_bounded pks _ yStar _ := by
    let ps : Pseudonym zmodPairingFamily () := ⟨(0 : ZMod 7), yStar⟩
    let agY : Finset (zmodPairingFamily.G₁.Carrier ()) := {pks 0}
    have hq : (OracleComp.query (spec := UnforgeSpec zmodPairingFamily () ℕ 1)
        (UnforgeQuery.sign 0 agY ps 0)).IsCostBounded
        (signCost zmodPairingFamily () ℕ 1) 1 := by
      simpa using IsCostBounded.query (cost := signCost zmodPairingFamily () ℕ 1)
        (UnforgeQuery.sign 0 agY ps 0)
    exact (hq.bind fun _ => IsCostBounded.pure _ 0).mono (by omega)

private theorem dlBreakTraceAdversary_type2_eq_one :
    traceType2Advantage zmodPairingFamily () 1 dlBreakTraceAdversary = 1 := by
  have hgame : traceType2Game zmodPairingFamily () 1 dlBreakTraceAdversary = PMF.pure true := by
    let _ : Fintype (zmodPairingFamily.G₀.Carrier ()) := zmodPairingFamily.fintypeG₀ ()
    let _ : Fintype (zmodPairingFamily.G₁.Carrier ()) := fintypeG₁ zmodPairingFamily ()
    rw [traceType2Game_eq_bind]
    dsimp only [dlBreakTraceAdversary]
    have hconst : ∀ (α : Type) (p : PMF α), p.bind (fun _ => PMF.pure true) = PMF.pure true := by
      intro α p
      ext b
      rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    simp only [PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun x _ =>
      (PMF.bind_congr_on_support _ _ _ fun xₜ _ =>
      (PMF.bind_congr_on_support _ _ _ fun xStar _ =>
      (PMF.bind_congr_on_support _ _ _ fun H₂ _ => ?_).trans (hconst _ _)).trans
        (hconst _ _)).trans (hconst _ _)).trans (hconst _ _)
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure]
    rw [realUnforgeHandler_sign, memoize_of_none _ _ [] rfl]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map_bind,
      PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
    refine (PMF.bind_congr_on_support _ _ _ fun u _ => ?_).trans (hconst _ _)
    rw [memoize_of_some _ _ _ u (by simp)]
    simp only [PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun c _ => ?_).trans (hconst _ _)
    have hwin :
        traceType2Win zmodPairingFamily ()
          ⟨x, xₜ, xStar, H₂,
            ⟨{ sig := (H₂ (x 0 • zmodPairingFamily.G₁.generator (),
                  {x 0 • zmodPairingFamily.G₁.generator ()}) * x 0) • u,
               pseudonym := ⟨0, xStar • zmodPairingFamily.G₁.generator ()⟩,
               msg := 0,
               agY := {x 0 • zmodPairingFamily.G₁.generator ()} }, (0, 0)⟩,
            u, [(0, ⟨0, xStar • zmodPairingFamily.G₁.generator ()⟩, 0)],
            c, (0, -(c * (xStar • zmodPairingFamily.G₁.generator ())))⟩ = true := by
      rw [traceType2Win_eq_true_iff]
      refine ⟨?_, ?_⟩
      · rw [trace_eq_some_iff]
        refine ⟨?_, by simp⟩
        have hya :
            publicKeyAggregation zmodPairingFamily () H₂
                {x 0 • zmodPairingFamily.G₁.generator ()} =
              (H₂ (x 0 • zmodPairingFamily.G₁.generator (),
                {x 0 • zmodPairingFamily.G₁.generator ()}) * x 0) •
                zmodPairingFamily.G₁.generator () := by
          rw [publicKeyAggregation_singleton, mul_smul]
        rw [hya, verify_eq_smul_iff]
      · rw [userOwnershipSigma_accepts_iff]
        refine ⟨by simp, ?_⟩
        change (0 : ZMod 7) =
          (0 : ZMod 7) * (xₜ * 1) + -(c * (xStar * 1)) * 1 + c * (xStar * 1)
        ring
    simp only [hwin]
  exact traceType2Advantage_eq_one_of_game_eq zmodPairingFamily () 1 dlBreakTraceAdversary hgame

/-- **Formalization Note 6 (`main.tex:352, 400`, Literal Theorem 2 inverted equality bound)**:
the source asserts `ε = max { (1/2) (1/q) (1/ϱ) ε₁, (1/2) ε₂ }` (`main.tex:352`) and
`ε = max { (1/2) (1/q) (1/(q-1)) (1/ϱ) ε₁, (1/2) ε₂ }` (`main.tex:400`), inverting the
direction of the reduction factors and bounding `ε` above by `1/2` whenever `ε₁, ε₂ ≤ 1`.
On `zmodPairingFamily` (`q = 7`), the concrete 1-`Sign`-query adversary `dlBreakTraceAdversary`
achieves `traceabilityAdvantage = 1`, strictly exceeding both literal formulas for all
`ε₁, ε₂ ∈ [0, 1]`. -/
theorem theorem2_inverted_bound_counterexample :
    ∃ (A : TraceAdversary zmodPairingFamily () ℕ 1),
      A.CallBounded 0 0 1 ∧
      traceabilityAdvantage zmodPairingFamily () 1 A = 1 ∧
      ∀ (ε₁ ε₂ : ℝ), ε₁ ≤ 1 → ε₂ ≤ 1 →
        max ((1 / 2 : ℝ) * (1 / 7) * (1 / 1) * ε₁) ((1 / 2 : ℝ) * ε₂) <
          (traceabilityAdvantage zmodPairingFamily () 1 A : ℝ) ∧
        max ((1 / 2 : ℝ) * (1 / 7) * (1 / (7 - 1 : ℝ)) * ε₁) ((1 / 2 : ℝ) * ε₂) <
          (traceabilityAdvantage zmodPairingFamily () 1 A : ℝ) := by
  have h1 : traceabilityAdvantage zmodPairingFamily () 1 dlBreakTraceAdversary = 1 :=
    le_antisymm (traceabilityAdvantage_le_one zmodPairingFamily () 1 dlBreakTraceAdversary)
      (dlBreakTraceAdversary_type2_eq_one ▸
        traceType2Advantage_le_traceabilityAdvantage zmodPairingFamily () 1 dlBreakTraceAdversary)
  refine ⟨dlBreakTraceAdversary, dlBreakTraceAdversary_callBounded, h1, ?_⟩
  intro ε₁ ε₂ hε₁ hε₂
  rw [h1, NNReal.coe_one]
  constructor <;> exact max_lt (by linarith) (by linarith)

end Papers.arxiv_2109_05216
