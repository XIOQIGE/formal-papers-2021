module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keerthana Gurushankar, Pulkit Grover,
"A Minimal Intervention Definition of Reverse Engineering a Neural Circuit",
arXiv:2110.00889 (v1), https://arxiv.org/abs/2110.00889. Original paper copyright (c) 2021
Keerthana Gurushankar, Pulkit Grover, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2110_00889.Defs

/-!
# Encoded Summarization Machines and $(\mathcal{H}, L, M, Q)$-Reverse Engineering

This file formalizes `Nat.Partrec.Code`-backed bounded-description oracle summarization machines
and $(\mathcal{H}, L, M, Q)$-reverse engineering (Definitions 4 and 5 of Gurushankar and Grover,
`arXiv:2110.00889v1`) under standard Lean axioms.

Each `SummarizationMachine` consists of a partial-recursive step program `prog : Nat.Partrec.Code`
and a finite binary parameter tape `advice : List Bool`, injectively serialized to a bit-string
`toBitString : SummarizationMachine → List Bool` of length `bitLength` (`1 ≤ bitLength`, ensuring
finitely many $M$-bit machines and ruling out `M = 0`). Execution with at most `Q` oracle queries
is defined operationally by recursion on `Q` (`evalWithOracle`), guaranteeing that `Q = 0` cannot
invoke the oracle and each step at `q + 1` issues at most one query before decrementing the budget.

## Main declarations

* `Papers.arxiv_2110_00889.natToBits`, `Papers.arxiv_2110_00889.bitsToNat`,
  `Papers.arxiv_2110_00889.encodeNatPairAdvice`,
  `Papers.arxiv_2110_00889.decodeNatPairAdvice`: Little-endian binary encoding of `ℕ` (of exact
  length `Nat.clog 2 (n + 1)`) and primitive-recursive self-delimiting pair advice encoding.
* `Papers.arxiv_2110_00889.EncodedSingleIntervention`,
  `Papers.arxiv_2110_00889.EncodedPlan`,
  `Papers.arxiv_2110_00889.EncodedPlan.toInterventionPlan`: Syntactic `Primcodable`
  representation of finite graph-local interventions via `Nat.Partrec.Code` rules and their
  realization as `InterventionPlan G S`.
* `Papers.arxiv_2110_00889.SummarizationMachine`,
  `Papers.arxiv_2110_00889.SummarizationMachine.toBitString`,
  `Papers.arxiv_2110_00889.SummarizationMachine.bitLength`,
  `Papers.arxiv_2110_00889.SummarizationMachine.finite_setOf_bitLength_le`,
  `Papers.arxiv_2110_00889.SummarizationMachine.evalWithOracle`: Encoded $M$-bit $Q$-query
  summarization Turing machine (Definition 4), injective binary description, bounded-rationality
  finiteness, and operational `Q`-step oracle execution.
* `Papers.arxiv_2110_00889.IsEncodedInterventionPlan`,
  `Papers.arxiv_2110_00889.IsMinimalEncodedInterventionFor`,
  `Papers.arxiv_2110_00889.IsMinimalReverseEngineered`,
  `Papers.arxiv_2110_00889.IsReverseEngineered`,
  `Papers.arxiv_2110_00889.not_isReverseEngineered_zero_bits`,
  `Papers.arxiv_2110_00889.evalWithOracle_eq_some_card_zero_iff_empty_mem`: Definition 5
  $(\mathcal{H}, L, M, Q)$-reverse engineering over encoded-realizable intervention plans,
  impossibility of `0`-bit summarization, and zero-cardinality characterization for Rice reductions.

## Source correspondence

* `ITCS_Submission.tex` (`arXiv:2110.00889v1`):
  * Section 3.2, Definition 4 (lines 378–382): `EncodedSingleIntervention`, `EncodedPlan`,
    `SummarizationMachine`, `SummarizationMachine.bitLength`,
    `SummarizationMachine.finite_setOf_bitLength_le`, `SummarizationMachine.evalWithOracle`.
  * Section 3.2, Definition 5 (lines 386–390):
    `IsEncodedInterventionPlan`, `IsMinimalEncodedInterventionFor`,
    `IsMinimalReverseEngineered`, `IsReverseEngineered`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_00889

/-!
### Binary Prefix Serialization and Advice Encodings
-/

/-- Little-endian binary digits of `n` (`[]` for `0`, least-significant bit first for `n > 0`). -/
def natToBits : ℕ → List Bool
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: natToBits ((n + 1) / 2)

/-- Decodes a little-endian `List Bool` binary representation back into `ℕ`. -/
def bitsToNat (bs : List Bool) : ℕ :=
  bs.foldr (fun b acc ↦ (if b then 1 else 0) + 2 * acc) 0

@[simp, grind =]
theorem bitsToNat_nil : bitsToNat [] = 0 := by rfl

@[simp, grind =]
theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := by rfl

/-- `bitsToNat` is a left inverse to `natToBits`. -/
@[simp, grind =]
theorem bitsToNat_natToBits (n : ℕ) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [natToBits, bitsToNat]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [natToBits, bitsToNat_cons, ih _ hlt]
      by_cases hodd : (m + 1) % 2 = 1 <;> simp [hodd] <;> omega

/-- `natToBits` is injective on `ℕ`. -/
theorem natToBits_injective : Function.Injective natToBits :=
  Function.LeftInverse.injective bitsToNat_natToBits

/-- The binary representation `natToBits n` has length exactly `Nat.clog 2 (n + 1)`. -/
@[simp, grind =]
theorem length_natToBits (n : ℕ) : (natToBits n).length = Nat.clog 2 (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [natToBits]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [natToBits, List.length_cons, ih _ hlt]
      have h1 : 1 < m + 2 := by omega
      rw [Nat.clog_of_one_lt (by decide : 1 < 2) h1]
      have hdiv : (m + 2 + 2 - 1) / 2 = (m + 1) / 2 + 1 := by omega
      rw [hdiv]

/-- Counts the number of leading `true` bits before the first `false` (or end of list). -/
def countLeadingOnes (bs : List Bool) : ℕ :=
  bs.foldr (fun b acc ↦ if b then acc + 1 else 0) 0

@[simp, grind =]
theorem countLeadingOnes_false_cons (bs : List Bool) :
    countLeadingOnes (false :: bs) = 0 := by rfl

@[simp, grind =]
theorem countLeadingOnes_true_cons (bs : List Bool) :
    countLeadingOnes (true :: bs) = countLeadingOnes bs + 1 := by rfl

@[simp, grind =]
theorem countLeadingOnes_replicate_true_append_false (k : ℕ) (tail : List Bool) :
    countLeadingOnes (List.replicate k true ++ false :: tail) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private lemma drop_replicate_append_cons {α : Type*} (k : ℕ) (y x : α) (xs : List α) :
    (List.replicate k y ++ x :: xs).drop (k + 1) = xs := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ] using ih

/-- `bitsToNat` is primitive recursive. -/
theorem primrec_bitsToNat : Primrec bitsToNat := by
  refine Primrec.list_foldr (f := fun bs : List Bool ↦ bs) (g := fun _ ↦ (0 : ℕ))
    (h := fun (_ : List Bool) (q : Bool × ℕ) ↦ (if q.1 then 1 else 0) + 2 * q.2)
    Primrec.id (Primrec.const 0) ?_
  have hbit : Primrec fun p : List Bool × (Bool × ℕ) ↦ if p.2.1 then (1 : ℕ) else 0 :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0)).of_eq
      fun p ↦ by cases p.2.1 <;> rfl
  have htwice : Primrec fun p : List Bool × (Bool × ℕ) ↦ 2 * p.2.2 :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp hbit htwice

/-- `countLeadingOnes` is primitive recursive. -/
theorem primrec_countLeadingOnes : Primrec countLeadingOnes := by
  refine Primrec.list_foldr (f := fun bs : List Bool ↦ bs) (g := fun _ ↦ (0 : ℕ))
    (h := fun (_ : List Bool) (q : Bool × ℕ) ↦ if q.1 then q.2 + 1 else 0)
    Primrec.id (Primrec.const 0) ?_
  have hsucc : Primrec fun p : List Bool × (Bool × ℕ) ↦ p.2.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.cond (Primrec.fst.comp Primrec.snd) hsucc (Primrec.const 0)).of_eq
    fun ⟨_, ⟨b, _⟩⟩ ↦ by cases b <;> rfl

/-- Self-delimiting binary encoding of a pair `(a, b) : ℕ × ℕ` as a `List Bool`. -/
def encodeNatPairAdvice (a b : ℕ) : List Bool :=
  let aBits := natToBits a
  List.replicate aBits.length true ++ false :: (aBits ++ natToBits b)

/-- Primitive-recursive decoder inverse to `encodeNatPairAdvice`. -/
def decodeNatPairAdvice (bs : List Bool) : ℕ × ℕ :=
  let n := countLeadingOnes bs
  let rest := bs.drop (n + 1)
  (bitsToNat (rest.take n), bitsToNat (rest.drop n))

/-- `decodeNatPairAdvice` recovers `(a, b)` from `encodeNatPairAdvice a b`. -/
@[simp, grind =]
theorem decodeNatPairAdvice_encodeNatPairAdvice (a b : ℕ) :
    decodeNatPairAdvice (encodeNatPairAdvice a b) = (a, b) := by
  simp only [decodeNatPairAdvice, encodeNatPairAdvice,
    countLeadingOnes_replicate_true_append_false, drop_replicate_append_cons,
    List.take_left, List.drop_left, bitsToNat_natToBits]

/-- Exact bit-length of `encodeNatPairAdvice a b`. -/
@[simp, grind =]
theorem length_encodeNatPairAdvice (a b : ℕ) :
    (encodeNatPairAdvice a b).length = 2 * Nat.clog 2 (a + 1) + 1 + Nat.clog 2 (b + 1) := by
  simp only [encodeNatPairAdvice, List.length_append, List.length_replicate, List.length_cons,
    length_natToBits]
  omega

/-- `decodeNatPairAdvice` is primitive recursive. -/
theorem primrec_decodeNatPairAdvice : Primrec decodeNatPairAdvice := by
  have hn : Primrec countLeadingOnes := primrec_countLeadingOnes
  have hrest : Primrec fun bs : List Bool ↦ bs.drop (countLeadingOnes bs + 1) :=
    Primrec.list_drop.comp (Primrec.succ.comp hn) Primrec.id
  have hfst : Primrec fun bs : List Bool ↦
      bitsToNat ((bs.drop (countLeadingOnes bs + 1)).take (countLeadingOnes bs)) :=
    primrec_bitsToNat.comp (Primrec.list_take.comp hn hrest)
  have hsnd : Primrec fun bs : List Bool ↦
      bitsToNat ((bs.drop (countLeadingOnes bs + 1)).drop (countLeadingOnes bs)) :=
    primrec_bitsToNat.comp (Primrec.list_drop.comp hn hrest)
  exact Primrec.pair hfst hsnd

/-!
### Encoded Graph-Local Interventions
-/

/-- Canonical list of `(Encodable.encode u, Encodable.encode (st u))` pairs over all nodes `u` in
the closed incoming neighborhood `{u | G.Adj u v ∨ u = v}` of `v`. -/
noncomputable def encodedInNeighborStates {V S : Type*} [Fintype V] [Encodable V] [Encodable S]
    (G : Digraph V) (v : V) (st : V → S) : List (ℕ × ℕ) := by
  classical
  let bound := (Finset.univ : Finset V).sup Encodable.encode + 1
  exact (List.range bound).filterMap fun k ↦
    match Encodable.decode (α := V) k with
    | some u =>
      if G.Adj u v ∨ u = v then some (k, Encodable.encode (st u)) else none
    | none => none

/-- `encodedInNeighborStates G v` depends only on states of nodes in `{u | G.Adj u v ∨ u = v}`. -/
theorem encodedInNeighborStates_congr {V S : Type*} [Fintype V] [Encodable V] [Encodable S]
    (G : Digraph V) (v : V) {s₁ s₂ : V → S}
    (h : ∀ u, G.Adj u v ∨ u = v → s₁ u = s₂ u) :
    encodedInNeighborStates G v s₁ = encodedInNeighborStates G v s₂ := by
  classical
  simp only [encodedInNeighborStates]
  refine List.filterMap_congr fun k _ ↦ ?_
  cases Encodable.decode (α := V) k with
  | none => rfl
  | some u =>
    by_cases hadj : G.Adj u v ∨ u = v
    · simp [hadj, h u hadj]
    · simp [hadj]

/-- Looking up `Encodable.encode u` in `encodedInNeighborStates G v st` for any `u` with
`G.Adj u v ∨ u = v` returns `some (Encodable.encode u, Encodable.encode (st u))`. -/
theorem find?_encodedInNeighborStates_of_adj {V S : Type*} [Fintype V] [Encodable V] [Encodable S]
    (G : Digraph V) {u v : V} (hadj : G.Adj u v ∨ u = v) (st : V → S) :
    (encodedInNeighborStates G v st).find? (fun p ↦ p.1 == Encodable.encode u) =
      some (Encodable.encode u, Encodable.encode (st u)) := by
  classical
  let bound := (Finset.univ : Finset V).sup Encodable.encode + 1
  let f : ℕ → Option (ℕ × ℕ) := fun k ↦
    match Encodable.decode (α := V) k with
    | some w => if G.Adj w v ∨ w = v then some (k, Encodable.encode (st w)) else none
    | none => none
  let pred : ℕ × ℕ → Bool := fun p ↦ p.1 == Encodable.encode u
  change ((List.range bound).filterMap f).find? pred =
    some (Encodable.encode u, Encodable.encode (st u))
  have hlt : Encodable.encode u < bound :=
    Nat.lt_succ_of_le (Finset.le_sup (f := Encodable.encode) (Finset.mem_univ u))
  have hmem : (Encodable.encode u, Encodable.encode (st u)) ∈ (List.range bound).filterMap f := by
    rw [List.mem_filterMap]
    refine ⟨Encodable.encode u, List.mem_range.mpr hlt, ?_⟩
    simp [f, Encodable.encodek, hadj]
  have hpred : pred (Encodable.encode u, Encodable.encode (st u)) = true := by simp [pred]
  have hisSome : (((List.range bound).filterMap f).find? pred).isSome :=
    List.find?_isSome.mpr ⟨(Encodable.encode u, Encodable.encode (st u)), hmem, hpred⟩
  obtain ⟨p, hp_find⟩ := Option.isSome_iff_exists.mp hisSome
  rw [hp_find]
  have hp_mem : p ∈ (List.range bound).filterMap f := List.mem_of_find?_eq_some hp_find
  have hp_eq : p.1 = Encodable.encode u := by
    simpa [pred] using List.find?_some hp_find
  rcases List.mem_filterMap.mp hp_mem with ⟨k, _, hfk⟩
  cases hdec : Encodable.decode (α := V) k with
  | none => simp [f, hdec] at hfk
  | some w =>
    by_cases hw : G.Adj w v ∨ w = v
    · simp only [f, hdec, hw, ↓reduceIte, Option.some.injEq] at hfk
      have hk : k = Encodable.encode u := (congrArg Prod.fst hfk).trans hp_eq
      subst hk
      rw [Encodable.encodek] at hdec
      injection hdec with hwu
      subst hwu
      exact congrArg some hfk.symm
    · simp [f, hdec, hw] at hfk

/-- Syntactic representation of a single node intervention: an encoded node index `nodeCode`, a
time instant `time`, and a partial-recursive `rule` mapping `(encodedInNeighborStates, encode d)`
to the encoded replacement state symbol. -/
@[ext]
structure EncodedSingleIntervention where
  /-- Encoded vertex index `Encodable.encode v` of the intervened node. -/
  nodeCode : ℕ
  /-- Discrete time step at which the intervention applies. -/
  time : ℕ
  /-- Partial-recursive code computing the encoded replacement symbol. -/
  rule : Nat.Partrec.Code

/-- Equivalence between `EncodedSingleIntervention` and `ℕ × ℕ × Nat.Partrec.Code`. -/
def encodedSingleInterventionEquiv :
    EncodedSingleIntervention ≃ ℕ × ℕ × Nat.Partrec.Code where
  toFun e := (e.nodeCode, e.time, e.rule)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem encodedSingleInterventionEquiv_apply (e : EncodedSingleIntervention) :
    encodedSingleInterventionEquiv e = (e.nodeCode, e.time, e.rule) := by rfl

@[simp, grind =]
theorem encodedSingleInterventionEquiv_symm_apply (t : ℕ × ℕ × Nat.Partrec.Code) :
    encodedSingleInterventionEquiv.symm t = ⟨t.1, t.2.1, t.2.2⟩ := by rfl

instance instPrimcodableEncodedSingleIntervention : Primcodable EncodedSingleIntervention :=
  Primcodable.ofEquiv (ℕ × ℕ × Nat.Partrec.Code) encodedSingleInterventionEquiv

/-- `encodedSingleInterventionEquiv` is primitive recursive. -/
theorem primrec_encodedSingleInterventionEquiv : Primrec encodedSingleInterventionEquiv :=
  Primrec.encode_iff.mp Primrec.encode

/-- `encodedSingleInterventionEquiv.symm` is primitive recursive. -/
theorem primrec_encodedSingleInterventionEquiv_symm :
    Primrec encodedSingleInterventionEquiv.symm :=
  Primrec.encode_iff.mp Primrec.encode

/-- Syntactic representation of a finite multi-intervention plan as a list of encoded single
interventions. -/
abbrev EncodedPlan := List EncodedSingleIntervention

namespace EncodedPlan

/-- Evaluates an encoded replacement `rule` on the incoming-neighbor states of `v` in `G` and
external input `d`, falling back to `st v` if `rule` diverges or produces an out-of-range code. -/
noncomputable def evalRule {V S : Type*} [Fintype V] [Encodable V] [Encodable S]
    (G : Digraph V) (rule : Nat.Partrec.Code) (v : V) (st : V → S) (d : S) : S := by
  classical
  let inp := Encodable.encode (encodedInNeighborStates G v st, Encodable.encode d)
  exact if h : (rule.eval inp).Dom then
    match Encodable.decode (α := S) ((rule.eval inp).get h) with
    | some out => out
    | none => st v
  else
    st v

/-- Explicit unfolding equation for `evalRule`. -/
theorem evalRule_def {V S : Type*} [Fintype V] [Encodable V] [Encodable S]
    (G : Digraph V) (rule : Nat.Partrec.Code) (v : V) (st : V → S) (d : S) :
    evalRule G rule v st d =
      let inp := Encodable.encode (encodedInNeighborStates G v st, Encodable.encode d)
      let _ := Classical.propDecidable (rule.eval inp).Dom
      if h : (rule.eval inp).Dom then
        match Encodable.decode (α := S) ((rule.eval inp).get h) with
        | some out => out
        | none => st v
      else
        st v := by rfl

/-- When `rule.eval` on the encoded `(encodedInNeighborStates G v st, encode d)` halts with
`Part.some (Encodable.encode out)`, `evalRule` returns `out`. -/
theorem evalRule_of_eval_eq_some {V S : Type*} [Fintype V] [Encodable V] [Encodable S]
    (G : Digraph V) (rule : Nat.Partrec.Code) (v : V) (st : V → S) (d out : S)
    (heval :
      rule.eval (Encodable.encode (encodedInNeighborStates G v st, Encodable.encode d)) =
        Part.some (Encodable.encode out)) :
    evalRule G rule v st d = out := by
  classical
  unfold evalRule
  dsimp only
  rw [heval]
  simp [Encodable.encodek]

private lemma evalRule_congr {V S : Type*} [Fintype V] [Encodable V] [Encodable S]
    (G : Digraph V) (rule : Nat.Partrec.Code) (v : V) {s₁ s₂ : V → S} (d : S)
    (h : ∀ u, G.Adj u v ∨ u = v → s₁ u = s₂ u) :
    evalRule G rule v s₁ d = evalRule G rule v s₂ d := by
  classical
  have hnbr : encodedInNeighborStates G v s₁ = encodedInNeighborStates G v s₂ :=
    encodedInNeighborStates_congr G v h
  have hv : s₁ v = s₂ v := h v (Or.inr rfl)
  simp only [evalRule, hnbr, hv]

/-- Realizes a syntactic `EncodedPlan` as a graph-local `InterventionPlan G S`. -/
noncomputable def toInterventionPlan {V : Type*} (G : Digraph V) (S : Type*)
    [Fintype V] [DecidableEq V] [Encodable V] [Encodable S]
    (ep : EncodedPlan) : InterventionPlan G S where
  sites := (ep.filterMap fun e ↦ (Encodable.decode (α := V) e.nodeCode).map (·, e.time)).toFinset
  replaceFun := fun p st d ↦
    match ep.find? (fun e ↦ e.nodeCode == Encodable.encode p.1 && e.time == p.2) with
    | some e => evalRule G e.rule p.1 st d
    | none => st p.1
  locality := by
    intro ⟨v, t⟩ s₁ s₂ d _ h
    cases ep.find? (fun e ↦ e.nodeCode == Encodable.encode v && e.time == t) with
    | none => exact h v (Or.inr rfl)
    | some e => exact evalRule_congr G e.rule v d h

/-- Explicit `sites` formula for `toInterventionPlan G S ep`. -/
theorem sites_toInterventionPlan {V : Type*} (G : Digraph V) (S : Type*)
    [Fintype V] [DecidableEq V] [Encodable V] [Encodable S] (ep : EncodedPlan) :
    (toInterventionPlan G S ep).sites =
      (ep.filterMap fun e ↦ (Encodable.decode (α := V) e.nodeCode).map (·, e.time)).toFinset :=
  by rfl

/-- Explicit `replaceFun` formula for `toInterventionPlan G S ep`. -/
theorem replaceFun_toInterventionPlan {V : Type*} (G : Digraph V) (S : Type*)
    [Fintype V] [DecidableEq V] [Encodable V] [Encodable S]
    (ep : EncodedPlan) (p : V × ℕ) (st : V → S) (d : S) :
    (toInterventionPlan G S ep).replaceFun p st d =
      match ep.find? (fun e ↦ e.nodeCode == Encodable.encode p.1 && e.time == p.2) with
      | some e => evalRule G e.rule p.1 st d
      | none => st p.1 := by rfl

@[simp, grind =]
theorem sites_toInterventionPlan_nil {V : Type*} (G : Digraph V) (S : Type*)
    [Fintype V] [DecidableEq V] [Encodable V] [Encodable S] :
    (toInterventionPlan G S []).sites = ∅ := by
  simp [toInterventionPlan]

@[simp, grind =]
theorem card_toInterventionPlan_nil {V : Type*} (G : Digraph V) (S : Type*)
    [Fintype V] [DecidableEq V] [Encodable V] [Encodable S] :
    (toInterventionPlan G S []).card = 0 := by
  simp [InterventionPlan.card_def]

/-- Encoded single constant-clamping intervention setting node `v` at time `t` to `val`. -/
@[expose]
def singleConst {V S : Type*} [Encodable V] [Encodable S] (v : V) (t : ℕ) (val : S) :
    EncodedPlan :=
  [⟨Encodable.encode v, t, Nat.Partrec.Code.const (Encodable.encode val)⟩]

theorem singleConst_def {V S : Type*} [Encodable V] [Encodable S] (v : V) (t : ℕ) (val : S) :
    singleConst v t val =
      [⟨Encodable.encode v, t, Nat.Partrec.Code.const (Encodable.encode val)⟩] := by rfl

@[simp, grind =]
theorem sites_toInterventionPlan_singleConst {V S : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] (G : Digraph V) (v : V) (t : ℕ) (val : S) :
    (toInterventionPlan G S (singleConst v t val)).sites = {(v, t)} := by
  simp [toInterventionPlan, singleConst, Encodable.encodek]

@[simp, grind =]
theorem card_toInterventionPlan_singleConst {V S : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] (G : Digraph V) (v : V) (t : ℕ) (val : S) :
    (toInterventionPlan G S (singleConst v t val)).card = 1 := by
  rw [InterventionPlan.card_def, sites_toInterventionPlan_singleConst, Finset.card_singleton]

@[simp, grind =]
theorem replaceFun_toInterventionPlan_singleConst {V S : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] (G : Digraph V) (v : V) (t : ℕ) (val : S)
    (st : V → S) (d : S) :
    (toInterventionPlan G S (singleConst v t val)).replaceFun (v, t) st d = val := by
  classical
  have heval :
      ∀ n, (Nat.Partrec.Code.const (Encodable.encode val)).eval n =
        Part.some (Encodable.encode val) :=
    Nat.Partrec.Code.eval_const (Encodable.encode val)
  simp [toInterventionPlan, singleConst, evalRule, heval, Encodable.encodek]

/-- Realizing `EncodedPlan.singleConst v t val` induces the exact same `runIntervened` behavior as
`InterventionPlan.singleConst G v t val`. -/
theorem runIntervened_toInterventionPlan_singleConst {V S : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] (C : CompCircuit V S) (v : V) (t : ℕ) (val : S)
    (w : List (V → S)) :
    C.runIntervened (toInterventionPlan C.graph S (singleConst v t val)) w =
      C.runIntervened (InterventionPlan.singleConst C.graph v t val) w := by
  refine C.runIntervened_congr ?_ ?_ w
  · simp
  · intro p hp
    rw [sites_toInterventionPlan_singleConst, Finset.mem_singleton] at hp
    subst hp
    ext st d
    simp

/-- Realizing `EncodedPlan.singleConst v t val` induces the exact same `stateAtIntervened`
trajectory as `InterventionPlan.singleConst G v t val`. -/
theorem stateAtIntervened_toInterventionPlan_singleConst {V S : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] (C : CompCircuit V S) (v : V) (t : ℕ) (val : S)
    (inp : ℕ → V → S) (s : ℕ) :
    C.stateAtIntervened (toInterventionPlan C.graph S (singleConst v t val)) inp s =
      C.stateAtIntervened (InterventionPlan.singleConst C.graph v t val) inp s := by
  refine C.stateAtIntervened_congr ?_ ?_ inp s
  · simp
  · intro p hp
    rw [sites_toInterventionPlan_singleConst, Finset.mem_singleton] at hp
    subst hp
    ext st d
    simp

end EncodedPlan

/-!
### `Nat.Partrec.Code`-Backed Summarization Machines and $(\mathcal{H}, L, M, Q)$-RE
-/

/-- Single-step output of a summarization Turing machine: either `.inl res` (halting with final
answer `res : Option EncodedPlan`, where `none` means "no solution") or `.inr (qPlan, pCode)`
(issuing one oracle query on `qPlan` and target index code `pCode`). -/
abbrev SummarizationStep := Option EncodedPlan ⊕ (EncodedPlan × ℕ)

/-- An encoded summarization Turing machine $TM_{\mathcal{C}, M, \mathcal{H}, Q}$ (Definition 4),
consisting of a partial-recursive step program `prog : Nat.Partrec.Code` and a finite binary
parameter tape `advice : List Bool` stored in the machine description. -/
@[ext]
structure SummarizationMachine where
  /-- Partial-recursive step program of the summarization Turing machine. -/
  prog : Nat.Partrec.Code
  /-- Finite binary parameter tape stored inside the machine description. -/
  advice : List Bool

/-- Equivalence between `SummarizationMachine` and `Nat.Partrec.Code × List Bool`. -/
def summarizationMachineEquiv : SummarizationMachine ≃ Nat.Partrec.Code × List Bool where
  toFun tm := (tm.prog, tm.advice)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem summarizationMachineEquiv_apply (tm : SummarizationMachine) :
    summarizationMachineEquiv tm = (tm.prog, tm.advice) := by rfl

@[simp, grind =]
theorem summarizationMachineEquiv_symm_apply (x : Nat.Partrec.Code × List Bool) :
    summarizationMachineEquiv.symm x = ⟨x.1, x.2⟩ := by rfl

instance instPrimcodableSummarizationMachine : Primcodable SummarizationMachine :=
  Primcodable.ofEquiv (Nat.Partrec.Code × List Bool) summarizationMachineEquiv

/-- `summarizationMachineEquiv` is primitive recursive. -/
theorem primrec_summarizationMachineEquiv : Primrec summarizationMachineEquiv :=
  Primrec.encode_iff.mp Primrec.encode

/-- `summarizationMachineEquiv.symm` is primitive recursive. -/
theorem primrec_summarizationMachineEquiv_symm : Primrec summarizationMachineEquiv.symm :=
  Primrec.encode_iff.mp Primrec.encode

namespace SummarizationMachine

/-- Self-delimiting binary serialization of `tm`, prefix-encoding `Encodable.encode tm.prog`
followed by `tm.advice`. -/
def toBitString (tm : SummarizationMachine) : List Bool :=
  let kBits := natToBits (Encodable.encode tm.prog)
  List.replicate kBits.length true ++ false :: (kBits ++ tm.advice)

/-- `toBitString` is an injective binary representation of `SummarizationMachine`. -/
theorem toBitString_injective : Function.Injective toBitString := by
  intro tm₁ tm₂ h
  have hlen :
      (natToBits (Encodable.encode tm₁.prog)).length =
        (natToBits (Encodable.encode tm₂.prog)).length := by
    simpa [toBitString] using congrArg countLeadingOnes h
  have hdrop :
      natToBits (Encodable.encode tm₁.prog) ++ tm₁.advice =
        natToBits (Encodable.encode tm₂.prog) ++ tm₂.advice := by
    have hd := congrArg (List.drop ((natToBits (Encodable.encode tm₁.prog)).length + 1)) h
    dsimp only [toBitString] at hd
    rw [drop_replicate_append_cons, hlen, drop_replicate_append_cons] at hd
    exact hd
  have htake :
      natToBits (Encodable.encode tm₁.prog) = natToBits (Encodable.encode tm₂.prog) := by
    have ht := congrArg (List.take (natToBits (Encodable.encode tm₁.prog)).length) hdrop
    rw [List.take_left, hlen, List.take_left] at ht
    exact ht
  have hadv : tm₁.advice = tm₂.advice := by
    have hd := congrArg (List.drop (natToBits (Encodable.encode tm₁.prog)).length) hdrop
    rw [List.drop_left, hlen, List.drop_left] at hd
    exact hd
  have hprog : tm₁.prog = tm₂.prog :=
    Encodable.encode_injective (natToBits_injective htake)
  exact SummarizationMachine.ext hprog hadv

/-- Binary description length of `tm`, defined directly as `tm.toBitString.length`. -/
def bitLength (tm : SummarizationMachine) : ℕ :=
  tm.toBitString.length

/-- Closed-form expression for `tm.bitLength` in terms of `tm.prog` and `tm.advice.length`. -/
theorem bitLength_eq (tm : SummarizationMachine) :
    tm.bitLength =
      2 * Nat.clog 2 (Encodable.encode tm.prog + 1) + 1 + tm.advice.length := by
  change tm.toBitString.length = _
  simp only [toBitString, List.length_append, List.length_replicate, List.length_cons,
    length_natToBits]
  omega

/-- Every `SummarizationMachine` has description length at least `1` bit (`M = 0` is impossible). -/
theorem one_le_bitLength (tm : SummarizationMachine) : 1 ≤ tm.bitLength := by
  rw [tm.bitLength_eq]
  omega

private lemma finite_list_bool_length_eq : ∀ n : ℕ, {bs : List Bool | bs.length = n}.Finite
  | 0 => by
    have h0 : {bs : List Bool | bs.length = 0} = {[]} := by
      ext bs
      simp
    rw [h0]
    exact Set.finite_singleton []
  | n + 1 => by
    have ih := finite_list_bool_length_eq n
    have heq :
        {bs : List Bool | bs.length = n + 1} =
          (fun bs ↦ true :: bs) '' {bs | bs.length = n} ∪
            (fun bs ↦ false :: bs) '' {bs | bs.length = n} := by
      ext bs
      cases bs with
      | nil => simp
      | cons b tail =>
        cases b <;> simp
    rw [heq]
    exact (ih.image _).union (ih.image _)

private lemma finite_list_bool_length_le : ∀ M : ℕ, {bs : List Bool | bs.length ≤ M}.Finite
  | 0 => by
    have h0 : {bs : List Bool | bs.length ≤ 0} = {bs : List Bool | bs.length = 0} := by
      ext bs
      simp
    rw [h0]
    exact finite_list_bool_length_eq 0
  | M + 1 => by
    have heq :
        {bs : List Bool | bs.length ≤ M + 1} =
          {bs : List Bool | bs.length ≤ M} ∪ {bs : List Bool | bs.length = M + 1} := by
      ext bs
      simp only [Set.mem_ofPred, Set.mem_union]
      omega
    rw [heq]
    exact (finite_list_bool_length_le M).union (finite_list_bool_length_eq (M + 1))

/-- Bounded-rationality finiteness: for any bit budget `M : ℕ`, only finitely many distinct
summarization machines have description length at most `M`. -/
theorem finite_setOf_bitLength_le (M : ℕ) :
    {tm : SummarizationMachine | tm.bitLength ≤ M}.Finite :=
  (finite_list_bool_length_le M).preimage toBitString_injective.injOn

/-- Operational `q`-query bounded execution of `tm` from query `transcript` on target index `p`:
when `q = 0`, `tm.prog` must halt immediately with `.inl res` without issuing an oracle query;
when `q = q' + 1`, `tm.prog` may either halt with `.inl res` or issue one valid oracle query
`.inr (qPlan, pCode)`, append `oracle (EncodedPlan.toInterventionPlan G S qPlan) p'` to
`transcript`, and continue with remaining query budget `q'`. -/
noncomputable def evalLoop {V S P : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] [Encodable P] (G : Digraph V) (oracle : InterventionOracle G S P)
    (tm : SummarizationMachine) :
    ℕ → P → List Bool → Part (Option (InterventionPlan G S))
  | 0, p, transcript =>
    (tm.prog.eval (Encodable.encode (tm.advice, Encodable.encode p, transcript))).bind fun out ↦
      match Encodable.decode (α := SummarizationStep) out with
      | some (.inl res) => Part.some (res.map (EncodedPlan.toInterventionPlan G S))
      | _ => Part.none
  | q + 1, p, transcript =>
    (tm.prog.eval (Encodable.encode (tm.advice, Encodable.encode p, transcript))).bind fun out ↦
      match Encodable.decode (α := SummarizationStep) out with
      | some (.inl res) => Part.some (res.map (EncodedPlan.toInterventionPlan G S))
      | some (.inr (qPlan, pCode)) =>
        match Encodable.decode (α := P) pCode with
        | some p' =>
          evalLoop G oracle tm q p
            (transcript ++ [oracle (EncodedPlan.toInterventionPlan G S qPlan) p'])
        | none => Part.none
      | none => Part.none

@[simp, grind =]
theorem evalLoop_zero {V S P : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] [Encodable P] (G : Digraph V) (oracle : InterventionOracle G S P)
    (tm : SummarizationMachine) (p : P) (transcript : List Bool) :
    tm.evalLoop G oracle 0 p transcript =
      ((tm.prog.eval (Encodable.encode (tm.advice, Encodable.encode p, transcript))).bind
        fun out ↦
          match Encodable.decode (α := SummarizationStep) out with
          | some (.inl res) => Part.some (res.map (EncodedPlan.toInterventionPlan G S))
          | _ => Part.none) := by
  exact (rfl : tm.evalLoop G oracle 0 p transcript = _)

@[simp, grind =]
theorem evalLoop_succ {V S P : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] [Encodable P] (G : Digraph V) (oracle : InterventionOracle G S P)
    (tm : SummarizationMachine) (q : ℕ) (p : P) (transcript : List Bool) :
    tm.evalLoop G oracle (q + 1) p transcript =
      ((tm.prog.eval (Encodable.encode (tm.advice, Encodable.encode p, transcript))).bind
        fun out ↦
          match Encodable.decode (α := SummarizationStep) out with
          | some (.inl res) => Part.some (res.map (EncodedPlan.toInterventionPlan G S))
          | some (.inr (qPlan, pCode)) =>
            match Encodable.decode (α := P) pCode with
            | some p' =>
              evalLoop G oracle tm q p
                (transcript ++ [oracle (EncodedPlan.toInterventionPlan G S qPlan) p'])
            | none => Part.none
          | none => Part.none) := by rfl

/-- Operational `Q`-query bounded execution of `tm` on graph `G`, `oracle`, and target index `p`,
starting from the empty query transcript `[]`. -/
noncomputable def evalWithOracle {V S P : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] [Encodable P] (G : Digraph V) (oracle : InterventionOracle G S P)
    (tm : SummarizationMachine) (Q : ℕ) (p : P) : Part (Option (InterventionPlan G S)) :=
  tm.evalLoop G oracle Q p []

theorem evalWithOracle_def {V S P : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] [Encodable P] (G : Digraph V) (oracle : InterventionOracle G S P)
    (tm : SummarizationMachine) (Q : ℕ) (p : P) :
    tm.evalWithOracle G oracle Q p = tm.evalLoop G oracle Q p [] := by rfl

theorem evalWithOracle_zero {V S P : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] [Encodable P] (G : Digraph V) (oracle : InterventionOracle G S P)
    (tm : SummarizationMachine) (p : P) :
    tm.evalWithOracle G oracle 0 p =
      ((tm.prog.eval (Encodable.encode (tm.advice, Encodable.encode p, ([] : List Bool)))).bind
        fun out ↦
          match Encodable.decode (α := SummarizationStep) out with
          | some (.inl res) => Part.some (res.map (EncodedPlan.toInterventionPlan G S))
          | _ => Part.none) := by
  exact (rfl : tm.evalWithOracle G oracle 0 p = _)

/-- At query budget `Q = 0`, `evalWithOracle` is completely independent of `oracle`. -/
theorem evalWithOracle_zero_congr_oracle {V S P : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] [Encodable P] (G : Digraph V)
    (oracle₁ oracle₂ : InterventionOracle G S P) (tm : SummarizationMachine) (p : P) :
    tm.evalWithOracle G oracle₁ 0 p = tm.evalWithOracle G oracle₂ 0 p := by rfl

private def encodeStepFun (step : List Bool × ℕ × List Bool → SummarizationStep) (n : ℕ) : ℕ :=
  ((Encodable.decode (α := List Bool × ℕ × List Bool) n).map fun x ↦
    Encodable.encode (step x)).getD 0

private lemma nat_partrec_encode_step {step : List Bool × ℕ × List Bool → SummarizationStep}
    (hstep : Computable step) :
    Nat.Partrec fun n : ℕ ↦ Part.some (encodeStepFun step n) := by
  have htot : Computable (encodeStepFun step) :=
    Computable.option_getD
      (Computable.option_map Primrec.decode.to_comp
        (Computable.encode.comp (hstep.comp Primrec.snd.to_comp)))
      (Computable.const 0)
  exact Partrec.nat_iff.mp htot.partrec

/-- Compiles a computable step transition `step : List Bool × ℕ × List Bool → SummarizationStep`
into a partial-recursive `Nat.Partrec.Code`. -/
noncomputable def codeOfComputableStep {step : List Bool × ℕ × List Bool → SummarizationStep}
    (hstep : Computable step) : Nat.Partrec.Code :=
  Classical.choose (Nat.Partrec.Code.exists_code.mp (nat_partrec_encode_step hstep))

/-- Evaluating `codeOfComputableStep hstep` on an encoded `(advice, pCode, transcript)` tuple
halts and returns `Encodable.encode (step (advice, pCode, transcript))`. -/
@[simp, grind =]
theorem eval_codeOfComputableStep {step : List Bool × ℕ × List Bool → SummarizationStep}
    (hstep : Computable step) (x : List Bool × ℕ × List Bool) :
    (codeOfComputableStep hstep).eval (Encodable.encode x) =
      Part.some (Encodable.encode (step x)) := by
  have hspec :=
    Classical.choose_spec (Nat.Partrec.Code.exists_code.mp (nat_partrec_encode_step hstep))
  have hx := congrFun hspec (Encodable.encode x)
  rw [codeOfComputableStep, hx]
  simp [encodeStepFun, Encodable.encodek]

/-- Zero-query evaluation of `⟨codeOfComputableStep hstep, adv⟩` when `step` halts immediately
with `.inl res`. -/
theorem evalWithOracle_zero_of_computableStep {V S P : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] [Encodable P] (G : Digraph V)
    (oracle : InterventionOracle G S P)
    {step : List Bool × ℕ × List Bool → SummarizationStep} (hstep : Computable step)
    (adv : List Bool) (p : P) (res : Option EncodedPlan)
    (hres : step (adv, Encodable.encode p, []) = .inl res) :
    (⟨codeOfComputableStep hstep, adv⟩ : SummarizationMachine).evalWithOracle G oracle 0 p =
      Part.some (res.map (EncodedPlan.toInterventionPlan G S)) := by
  unfold evalWithOracle evalLoop
  rw [eval_codeOfComputableStep hstep (adv, Encodable.encode p, []), hres,
    Part.bind_some, Encodable.encodek]

/-- One-query evaluation of `⟨codeOfComputableStep hstep, adv⟩` when `step` halts immediately on
step 1 with `.inl res` without needing an oracle query. -/
theorem evalWithOracle_one_halt_of_computableStep {V S P : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] [Encodable P] (G : Digraph V)
    (oracle : InterventionOracle G S P)
    {step : List Bool × ℕ × List Bool → SummarizationStep} (hstep : Computable step)
    (adv : List Bool) (p : P) (res : Option EncodedPlan)
    (hres : step (adv, Encodable.encode p, []) = .inl res) :
    (⟨codeOfComputableStep hstep, adv⟩ : SummarizationMachine).evalWithOracle G oracle 1 p =
      Part.some (res.map (EncodedPlan.toInterventionPlan G S)) := by
  unfold evalWithOracle evalLoop
  rw [eval_codeOfComputableStep hstep (adv, Encodable.encode p, []), hres,
    Part.bind_some, Encodable.encodek]

/-- One-query evaluation of `⟨codeOfComputableStep hstep, adv⟩` when `step` issues one oracle
query `(qPlan, Encodable.encode p')` on `[]` and then halts with `.inl res` on `[ans]`. -/
theorem evalWithOracle_one_query_of_computableStep {V S P : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] [Encodable P] (G : Digraph V)
    (oracle : InterventionOracle G S P)
    {step : List Bool × ℕ × List Bool → SummarizationStep} (hstep : Computable step)
    (adv : List Bool) (p p' : P) (qPlan : EncodedPlan) (res : Option EncodedPlan)
    (hq : step (adv, Encodable.encode p, []) = .inr (qPlan, Encodable.encode p'))
    (hres :
      step (adv, Encodable.encode p, [oracle (EncodedPlan.toInterventionPlan G S qPlan) p']) =
        .inl res) :
    (⟨codeOfComputableStep hstep, adv⟩ : SummarizationMachine).evalWithOracle G oracle 1 p =
      Part.some (res.map (EncodedPlan.toInterventionPlan G S)) := by
  unfold evalWithOracle evalLoop
  rw [eval_codeOfComputableStep hstep (adv, Encodable.encode p, []), hq,
    Part.bind_some, Encodable.encodek]
  dsimp only
  rw [Encodable.encodek]
  dsimp only
  unfold evalLoop
  rw [List.nil_append, eval_codeOfComputableStep hstep
    (adv, Encodable.encode p, [oracle (EncodedPlan.toInterventionPlan G S qPlan) p']),
    hres, Part.bind_some, Encodable.encodek]

end SummarizationMachine

/-- An intervention plan `Z : InterventionPlan G S` is *encoded-realizable* if it arises as
`EncodedPlan.toInterventionPlan G S ep` for some syntactic `ep : EncodedPlan`. -/
def IsEncodedInterventionPlan {V S : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] {G : Digraph V} (Z : InterventionPlan G S) : Prop :=
  ∃ ep : EncodedPlan, EncodedPlan.toInterventionPlan G S ep = Z

theorem isEncodedInterventionPlan_def {V S : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] {G : Digraph V} (Z : InterventionPlan G S) :
    IsEncodedInterventionPlan Z =
      ∃ ep : EncodedPlan, EncodedPlan.toInterventionPlan G S ep = Z := by rfl

@[grind =]
theorem isEncodedInterventionPlan_iff {V S : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] {G : Digraph V} (Z : InterventionPlan G S) :
    IsEncodedInterventionPlan Z ↔
      ∃ ep : EncodedPlan, EncodedPlan.toInterventionPlan G S ep = Z := by rfl

theorem isEncodedInterventionPlan_toInterventionPlan {V S : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] (G : Digraph V) (ep : EncodedPlan) :
    IsEncodedInterventionPlan (EncodedPlan.toInterventionPlan G S ep) :=
  ⟨ep, rfl⟩

private lemma isEncodedInterventionPlan_of_evalLoop_eq_some {V S P : Type*} [Fintype V]
    [DecidableEq V] [Encodable V] [Encodable S] [Encodable P] {G : Digraph V}
    {oracle : InterventionOracle G S P} {tm : SummarizationMachine} {p : P}
    {Z : InterventionPlan G S} :
    ∀ (q : ℕ) (transcript : List Bool),
      tm.evalLoop G oracle q p transcript = Part.some (some Z) →
      IsEncodedInterventionPlan Z
  | 0, transcript, h => by
    rw [SummarizationMachine.evalLoop_zero] at h
    have hmem : some Z ∈ _ := h ▸ Part.mem_some (some Z)
    rw [Part.mem_bind_iff] at hmem
    obtain ⟨out, _, hdec_mem⟩ := hmem
    cases hdec : Encodable.decode (α := SummarizationStep) out with
    | none =>
      rw [hdec] at hdec_mem
      exact (Part.notMem_none (some Z) hdec_mem).elim
    | some step =>
      cases step with
      | inr _ =>
        rw [hdec] at hdec_mem
        exact (Part.notMem_none (some Z) hdec_mem).elim
      | inl res =>
        rw [hdec] at hdec_mem
        dsimp only at hdec_mem
        rw [Part.mem_some_iff] at hdec_mem
        cases res with
        | none => cases hdec_mem
        | some ep =>
          simp only [Option.map_some, Option.some.injEq] at hdec_mem
          exact ⟨ep, hdec_mem.symm⟩
  | q + 1, transcript, h => by
    rw [SummarizationMachine.evalLoop_succ] at h
    have hmem : some Z ∈ _ := h ▸ Part.mem_some (some Z)
    rw [Part.mem_bind_iff] at hmem
    obtain ⟨out, _, hdec_mem⟩ := hmem
    cases hdec : Encodable.decode (α := SummarizationStep) out with
    | none =>
      rw [hdec] at hdec_mem
      exact (Part.notMem_none (some Z) hdec_mem).elim
    | some step =>
      cases step with
      | inl res =>
        rw [hdec] at hdec_mem
        dsimp only at hdec_mem
        rw [Part.mem_some_iff] at hdec_mem
        cases res with
        | none => cases hdec_mem
        | some ep =>
          simp only [Option.map_some, Option.some.injEq] at hdec_mem
          exact ⟨ep, hdec_mem.symm⟩
      | inr qp =>
        rw [hdec] at hdec_mem
        dsimp only at hdec_mem
        cases hdecP : Encodable.decode (α := P) qp.2 with
        | none =>
          rw [hdecP] at hdec_mem
          exact (Part.notMem_none (some Z) hdec_mem).elim
        | some p' =>
          rw [hdecP] at hdec_mem
          dsimp only at hdec_mem
          exact isEncodedInterventionPlan_of_evalLoop_eq_some q _ (Part.eq_some_iff.mpr hdec_mem)

/-- Any intervention plan emitted by `tm.evalWithOracle G oracle Q p` is encoded-realizable
(`IsEncodedInterventionPlan`). -/
theorem isEncodedInterventionPlan_of_evalWithOracle_eq_some {V S P : Type*} [Fintype V]
    [DecidableEq V] [Encodable V] [Encodable S] [Encodable P] {G : Digraph V}
    {oracle : InterventionOracle G S P} {tm : SummarizationMachine} {Q : ℕ} {p : P}
    {Z : InterventionPlan G S}
    (h : tm.evalWithOracle G oracle Q p = Part.some (some Z)) :
    IsEncodedInterventionPlan Z :=
  isEncodedInterventionPlan_of_evalLoop_eq_some Q [] h

/-- An intervention plan `Z` is a minimal-cardinality encoded-realizable intervention achieving
target class `Fp` under `ioOf` if `IsEncodedInterventionPlan Z`, `ioOf Z ∈ Fp`, and every
encoded-realizable `Z'` with `ioOf Z' ∈ Fp` satisfies `Z.card ≤ Z'.card`. -/
def IsMinimalEncodedInterventionFor {V S IO : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (Fp : Set IO) (Z : InterventionPlan G S) : Prop :=
  IsEncodedInterventionPlan Z ∧ ioOf Z ∈ Fp ∧
    ∀ Z' : InterventionPlan G S, IsEncodedInterventionPlan Z' → ioOf Z' ∈ Fp →
      Z.card ≤ Z'.card

theorem isMinimalEncodedInterventionFor_def {V S IO : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (Fp : Set IO) (Z : InterventionPlan G S) :
    IsMinimalEncodedInterventionFor ioOf Fp Z =
      (IsEncodedInterventionPlan Z ∧ ioOf Z ∈ Fp ∧
        ∀ Z' : InterventionPlan G S, IsEncodedInterventionPlan Z' → ioOf Z' ∈ Fp →
          Z.card ≤ Z'.card) := by rfl

@[grind =]
theorem isMinimalEncodedInterventionFor_iff {V S IO : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (Fp : Set IO) (Z : InterventionPlan G S) :
    IsMinimalEncodedInterventionFor ioOf Fp Z ↔
      IsEncodedInterventionPlan Z ∧ ioOf Z ∈ Fp ∧
        ∀ Z' : InterventionPlan G S, IsEncodedInterventionPlan Z' → ioOf Z' ∈ Fp →
          Z.card ≤ Z'.card := by rfl

/-- Any encoded-realizable plan `Z` that is globally minimal (`IsMinimalInterventionFor`) is also
minimal among encoded-realizable plans (`IsMinimalEncodedInterventionFor`). -/
theorem IsMinimalInterventionFor.to_isMinimalEncodedInterventionFor {V S IO : Type*} [Fintype V]
    [DecidableEq V] [Encodable V] [Encodable S] {G : Digraph V}
    {ioOf : InterventionPlan G S → IO} {Fp : Set IO} {Z : InterventionPlan G S}
    (hZ : IsEncodedInterventionPlan Z) (hmin : IsMinimalInterventionFor ioOf Fp Z) :
    IsMinimalEncodedInterventionFor ioOf Fp Z :=
  have hmin' := (isMinimalInterventionFor_iff _ _ _).mp hmin
  ⟨hZ, hmin'.1, fun Z' _ hZ' ↦ hmin'.2 Z' hZ'⟩

/-- Minimal-intervention correctness property of $(\mathcal{H}, L, M, Q)$-reverse engineering
(Definition 5) for a summarization machine `tm` executing with at most `Q` queries to `oracle` up
to intervention budget `L` over encoded-realizable (`EncodedPlan`) interventions: for every
$p \in P$, if an encoded-realizable intervention plan of cardinality at most $L$ achieves $H(p)$,
`tm.evalWithOracle G oracle Q p` halts with `some Z` for a smallest-cardinality such
encoded-realizable plan `Z`; otherwise it halts with `none` ("no solution"). -/
def IsMinimalReverseEngineered {V S P IO : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] [Encodable P] {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (H : TargetFamily P IO) (L Q : ℕ)
    (oracle : InterventionOracle G S P) (tm : SummarizationMachine) : Prop :=
  ∀ p : P,
    ((∃ Z : InterventionPlan G S,
        IsEncodedInterventionPlan Z ∧ Z.card ≤ L ∧ ioOf Z ∈ H p) →
      ∃ Z : InterventionPlan G S,
        tm.evalWithOracle G oracle Q p = Part.some (some Z) ∧
          Z.card ≤ L ∧ IsMinimalEncodedInterventionFor ioOf (H p) Z) ∧
    ((¬ ∃ Z : InterventionPlan G S,
        IsEncodedInterventionPlan Z ∧ Z.card ≤ L ∧ ioOf Z ∈ H p) →
      tm.evalWithOracle G oracle Q p = Part.some none)

theorem isMinimalReverseEngineered_def {V S P IO : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] [Encodable P] {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (H : TargetFamily P IO) (L Q : ℕ)
    (oracle : InterventionOracle G S P) (tm : SummarizationMachine) :
    IsMinimalReverseEngineered ioOf H L Q oracle tm =
      ∀ p : P,
        ((∃ Z : InterventionPlan G S,
            IsEncodedInterventionPlan Z ∧ Z.card ≤ L ∧ ioOf Z ∈ H p) →
          ∃ Z : InterventionPlan G S,
            tm.evalWithOracle G oracle Q p = Part.some (some Z) ∧
              Z.card ≤ L ∧ IsMinimalEncodedInterventionFor ioOf (H p) Z) ∧
        ((¬ ∃ Z : InterventionPlan G S,
            IsEncodedInterventionPlan Z ∧ Z.card ≤ L ∧ ioOf Z ∈ H p) →
          tm.evalWithOracle G oracle Q p = Part.some none) := by rfl

@[grind =]
theorem isMinimalReverseEngineered_iff {V S P IO : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] [Encodable P] {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (H : TargetFamily P IO) (L Q : ℕ)
    (oracle : InterventionOracle G S P) (tm : SummarizationMachine) :
    IsMinimalReverseEngineered ioOf H L Q oracle tm ↔
      ∀ p : P,
        ((∃ Z : InterventionPlan G S,
            IsEncodedInterventionPlan Z ∧ Z.card ≤ L ∧ ioOf Z ∈ H p) →
          ∃ Z : InterventionPlan G S,
            tm.evalWithOracle G oracle Q p = Part.some (some Z) ∧
              Z.card ≤ L ∧ IsMinimalEncodedInterventionFor ioOf (H p) Z) ∧
        ((¬ ∃ Z : InterventionPlan G S,
            IsEncodedInterventionPlan Z ∧ Z.card ≤ L ∧ ioOf Z ∈ H p) →
          tm.evalWithOracle G oracle Q p = Part.some none) :=
  by rfl

/-- A computational system (with intervened I/O map `ioOf` on `G`) is $(\mathcal{H}, L, M, Q)$-
reverse engineered by encoded summarization machine `tm` with `oracle` (Definitions 4 and 5) if
`tm` has binary description length `tm.bitLength ≤ M` and satisfies
`IsMinimalReverseEngineered ioOf H L Q oracle tm` using at most `Q` operational oracle queries. -/
def IsReverseEngineered {V S P IO : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] [Encodable P] {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (H : TargetFamily P IO) (L M Q : ℕ)
    (oracle : InterventionOracle G S P) (tm : SummarizationMachine) : Prop :=
  tm.bitLength ≤ M ∧ IsMinimalReverseEngineered ioOf H L Q oracle tm

theorem isReverseEngineered_def {V S P IO : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] [Encodable P] {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (H : TargetFamily P IO) (L M Q : ℕ)
    (oracle : InterventionOracle G S P) (tm : SummarizationMachine) :
    IsReverseEngineered ioOf H L M Q oracle tm =
      (tm.bitLength ≤ M ∧ IsMinimalReverseEngineered ioOf H L Q oracle tm) := by rfl

@[grind =]
theorem isReverseEngineered_iff {V S P IO : Type*} [Fintype V] [DecidableEq V] [Encodable V]
    [Encodable S] [Encodable P] {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (H : TargetFamily P IO) (L M Q : ℕ)
    (oracle : InterventionOracle G S P) (tm : SummarizationMachine) :
    IsReverseEngineered ioOf H L M Q oracle tm ↔
      tm.bitLength ≤ M ∧ IsMinimalReverseEngineered ioOf H L Q oracle tm :=
  by rfl

/-- Zero-bit reverse engineering (`M = 0`) is impossible for every circuit, target family,
intervention budget `L`, query budget `Q`, oracle, and summarization machine `tm`. -/
theorem not_isReverseEngineered_zero_bits {V S P IO : Type*} [Fintype V] [DecidableEq V]
    [Encodable V] [Encodable S] [Encodable P] {G : Digraph V}
    (ioOf : InterventionPlan G S → IO) (H : TargetFamily P IO) (L Q : ℕ)
    (oracle : InterventionOracle G S P) (tm : SummarizationMachine) :
    ¬ IsReverseEngineered ioOf H L 0 Q oracle tm := by
  intro h
  have hmin : IsMinimalReverseEngineered ioOf H L Q oracle tm := h.2
  have h1 := tm.one_le_bitLength
  have h0 := h.1
  omega

/-- For any summarization machine `tm` satisfying `IsMinimalReverseEngineered` and any I/O map
`ioOf` invariant on zero-cardinality intervention plans, `tm.evalWithOracle G oracle Q p` halts
with a zero-cardinality intervention plan if and only if `ioOf ∅ ∈ H p`. -/
theorem evalWithOracle_eq_some_card_zero_iff_empty_mem {V S P IO : Type*} [Fintype V]
    [DecidableEq V] [Encodable V] [Encodable S] [Encodable P] {G : Digraph V}
    {ioOf : InterventionPlan G S → IO} {H : TargetFamily P IO} {L Q : ℕ}
    {oracle : InterventionOracle G S P} {tm : SummarizationMachine}
    (hRE : IsMinimalReverseEngineered ioOf H L Q oracle tm)
    (hzero : ∀ Z : InterventionPlan G S, Z.card = 0 → ioOf Z = ioOf ∅) (p : P) :
    (∃ Z : InterventionPlan G S,
      tm.evalWithOracle G oracle Q p = Part.some (some Z) ∧ Z.card = 0) ↔ ioOf ∅ ∈ H p := by
  constructor
  · rintro ⟨Z, hrun, hcard⟩
    by_cases hex : ∃ Z' : InterventionPlan G S,
        IsEncodedInterventionPlan Z' ∧ Z'.card ≤ L ∧ ioOf Z' ∈ H p
    · obtain ⟨Z₁, hrun₁, -, hmin₁⟩ := (hRE p).1 hex
      rw [hrun] at hrun₁
      have hEq : some Z = some Z₁ := Part.some_injective hrun₁
      injection hEq with hZ
      subst hZ
      rw [← hzero Z hcard]
      exact ((isMinimalEncodedInterventionFor_iff _ _ _).mp hmin₁).2.1
    · have hnone := (hRE p).2 hex
      rw [hrun] at hnone
      have hEq : some Z = none := Part.some_injective hnone
      cases hEq
  · intro hmem
    let Z₀ := EncodedPlan.toInterventionPlan G S []
    have hZ₀_enc : IsEncodedInterventionPlan Z₀ := ⟨[], rfl⟩
    have hZ₀_card : Z₀.card = 0 := EncodedPlan.card_toInterventionPlan_nil G S
    have hZ₀_mem : ioOf Z₀ ∈ H p := by
      rw [hzero Z₀ hZ₀_card]
      exact hmem
    have hex : ∃ Z' : InterventionPlan G S,
        IsEncodedInterventionPlan Z' ∧ Z'.card ≤ L ∧ ioOf Z' ∈ H p :=
      ⟨Z₀, hZ₀_enc, hZ₀_card ▸ Nat.zero_le L, hZ₀_mem⟩
    obtain ⟨Z, hrun, -, hmin⟩ := (hRE p).1 hex
    refine ⟨Z, hrun, Nat.eq_zero_of_le_zero ?_⟩
    exact hZ₀_card ▸ ((isMinimalEncodedInterventionFor_iff _ _ _).mp hmin).2.2 Z₀ hZ₀_enc hZ₀_mem

end Papers.arxiv_2110_00889
