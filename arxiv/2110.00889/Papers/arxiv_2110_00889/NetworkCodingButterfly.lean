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

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2110_00889.Defs
public import Papers.arxiv_2110_00889.Summarization

/-!
# Reverse Engineering the Ahlswede et al. Network-Coding Butterfly Network

This file formalizes the 1-bit network-coding butterfly network example (Figure 1b and Section 5
Example 2) of Gurushankar and Grover (`arXiv:2110.00889v1`) over the 1-bit link alphabet `Bool` on
the six-node bottleneck butterfly topology, proving under standard Lean axioms that single-node
interventions achieve minimal-intervention $(\mathcal{H}, 1, M, 0)$-reverse engineering via a
genuine `Nat.Partrec.Code`-backed `SummarizationMachine`.

## Main declarations

* `Papers.arxiv_2110_00889.ButterflyNode`, `Papers.arxiv_2110_00889.butterflyGraph`,
  `Papers.arxiv_2110_00889.butterflyCompCircuit`: The six-node Ahlswede et al. network-coding
  butterfly computational circuit over the 1-bit link alphabet `Bool` with seven directed links
  (including the 1-bit central XOR bottleneck `.midLeft → .midRight`).
* `Papers.arxiv_2110_00889.butterflyInputWord`,
  `Papers.arxiv_2110_00889.butterfly_midRight_step3`,
  `Papers.arxiv_2110_00889.butterfly_topOut_readout`,
  `Papers.arxiv_2110_00889.butterfly_botOut_readout`,
  `Papers.arxiv_2110_00889.butterflyIO`,
  `Papers.arxiv_2110_00889.butterflyIO_empty`: Single-bit XOR transmission `bne a b` across the
  middle bottleneck link at $t = 3$ and recovery of `(a, b)` at both output receivers across
  consecutive readout steps $t = 3$ and $t = 4$.
* `Papers.arxiv_2110_00889.ButterflyTarget`, `Papers.arxiv_2110_00889.butterflyTargetFamily`,
  `Papers.arxiv_2110_00889.butterflyEncodedPlanFor`,
  `Papers.arxiv_2110_00889.butterflyPlanFor`: The three changed-I/O target classes ($p = 1, 2, 3$)
  and their encoded single-site constant-clamping interventions.
* `Papers.arxiv_2110_00889.isMinimalInterventionFor_butterflyPlanFor`,
  `Papers.arxiv_2110_00889.butterflySummarization`,
  `Papers.arxiv_2110_00889.butterflyMinBits`,
  `Papers.arxiv_2110_00889.one_le_butterflyMinBits`,
  `Papers.arxiv_2110_00889.isReverseEngineered_butterfly`: Minimal-cardinality optimality and
  $(\mathcal{H}, 1, M, 0)$-reverse engineering for every bit budget `M ≥ butterflyMinBits`.

## Source correspondence

* `ITCS_Submission.tex` (`arXiv:2110.00889v1`):
  * Section 5, Example 2 (lines 502–506) and Figure 1b
    (lines 481–489): `ButterflyNode`, `butterflyGraph`, `butterflyCompCircuit`,
    `butterflyInputWord`, `butterfly_midRight_step3`, `butterfly_topOut_readout`,
    `butterfly_botOut_readout`, `butterflyIO`, `ButterflyTarget`, `butterflyTargetFamily`,
    `butterflyEncodedPlanFor`, `butterflyPlanFor`, `isMinimalInterventionFor_butterflyPlanFor`,
    `butterflySummarization`, `butterflyMinBits`, `one_le_butterflyMinBits`,
    `isReverseEngineered_butterfly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_00889

/-- Nodes of the six-node Ahlswede et al. network-coding butterfly topology (Figure 1b): left input
latches `topLeft` and `botLeft`, central bottleneck endpoints `midLeft` and `midRight`, and output
receivers `topOut` and `botOut`. -/
inductive ButterflyNode
  /-- Upper-left input node receiving bit `a` and routing to `topOut` and `midLeft`. -/
  | topLeft
  /-- Lower-left input node receiving bit `b` and routing to `botOut` and `midLeft`. -/
  | botLeft
  /-- Entrance node of the central bottleneck computing the 1-bit XOR `bne a b`. -/
  | midLeft
  /-- Exit node of the 1-bit central bottleneck forwarding `bne a b` to `topOut` and `botOut`. -/
  | midRight
  /-- Upper output receiver recovering `(a, b)` across consecutive steps $t = 3, 4$. -/
  | topOut
  /-- Lower output receiver recovering `(b, a)` across consecutive steps $t = 3, 4$. -/
  | botOut
  deriving DecidableEq, Repr

/-- Finite enumeration of the six nodes of `ButterflyNode`. -/
instance instFintypeButterflyNode : Fintype ButterflyNode where
  elems := {.topLeft, .botLeft, .midLeft, .midRight, .topOut, .botOut}
  complete v := by cases v <;> simp

/-- Canonical equivalence between `ButterflyNode` and `Fin 6`. -/
def butterflyNodeEquiv : ButterflyNode ≃ Fin 6 where
  toFun
    | .topLeft => ⟨0, by decide⟩
    | .botLeft => ⟨1, by decide⟩
    | .midLeft => ⟨2, by decide⟩
    | .midRight => ⟨3, by decide⟩
    | .topOut => ⟨4, by decide⟩
    | .botOut => ⟨5, by decide⟩
  invFun
    | ⟨0, _⟩ => .topLeft
    | ⟨1, _⟩ => .botLeft
    | ⟨2, _⟩ => .midLeft
    | ⟨3, _⟩ => .midRight
    | ⟨4, _⟩ => .topOut
    | ⟨5, _⟩ => .botOut
    | ⟨_ + 6, h⟩ => absurd h (by omega)
  left_inv v := by cases v <;> rfl
  right_inv i := by
    rcases i with ⟨_ | _ | _ | _ | _ | _ | n, h⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · omega

instance instPrimcodableButterflyNode : Primcodable ButterflyNode :=
  Primcodable.ofEquiv (Fin 6) butterflyNodeEquiv

/-- Directed graph of the six-node network-coding butterfly network (Figure 1b), containing the
seven directed 1-bit links `.topLeft → .topOut`, `.topLeft → .midLeft`, `.botLeft → .botOut`,
`.botLeft → .midLeft`, `.midLeft → .midRight` (the central bottleneck link), `.midRight → .topOut`,
and `.midRight → .botOut`. -/
@[expose]
def butterflyGraph : Digraph ButterflyNode where
  Adj u v :=
    match u, v with
    | .topLeft, .topOut => True
    | .topLeft, .midLeft => True
    | .botLeft, .botOut => True
    | .botLeft, .midLeft => True
    | .midLeft, .midRight => True
    | .midRight, .topOut => True
    | .midRight, .botOut => True
    | _, _ => False

/-- Single-bit node transition rules of the network-coding butterfly circuit over `Bool`:
`topLeft` and `botLeft` latch incoming bits via XOR with external input `d`, `midLeft` computes the
1-bit XOR `bne (st .topLeft) (st .botLeft)`, `midRight` forwards `st .midLeft` across the central
bottleneck link, and `topOut` and `botOut` XOR their direct outer link with `st .midRight`. -/
def butterflyNodeFun (v : ButterflyNode) (st : ButterflyNode → Bool) (d : Bool) : Bool :=
  match v with
  | .topLeft => bne (st .topLeft) d
  | .botLeft => bne (st .botLeft) d
  | .midLeft => bne (st .topLeft) (st .botLeft)
  | .midRight => st .midLeft
  | .topOut => bne (st .topLeft) (st .midRight)
  | .botOut => bne (st .botLeft) (st .midRight)

/-- The six-node 1-bit network-coding butterfly computational circuit over `Bool`. -/
abbrev butterflyCompCircuit : CompCircuit ButterflyNode Bool where
  graph := butterflyGraph
  init := fun _ ↦ false
  nodeFun := butterflyNodeFun
  locality := by
    intro v s₁ s₂ d h
    cases v
    · simp [butterflyNodeFun, h .topLeft (Or.inr rfl)]
    · simp [butterflyNodeFun, h .botLeft (Or.inr rfl)]
    · simp [butterflyNodeFun, h .topLeft (Or.inl trivial), h .botLeft (Or.inl trivial)]
    · simp [butterflyNodeFun, h .midLeft (Or.inl trivial)]
    · simp [butterflyNodeFun, h .topLeft (Or.inl trivial), h .midRight (Or.inl trivial)]
    · simp [butterflyNodeFun, h .botLeft (Or.inl trivial), h .midRight (Or.inl trivial)]
  outputNodes := {.topOut, .botOut}

@[simp, grind =]
theorem butterflyCompCircuit_graph :
    butterflyCompCircuit.graph = butterflyGraph := by rfl

/-- Initial per-node input vector at $t = 0$ injecting bit `a` at `.topLeft`, bit `b` at `.botLeft`,
and `false` at all internal and output nodes. -/
def butterflyStep0Input (a b : Bool) : ButterflyNode → Bool
  | .topLeft => a
  | .botLeft => b
  | _ => false

/-- Silent per-node input vector feeding `false` at all nodes for steps $t \ge 1$. -/
def butterflyZeroInput : ButterflyNode → Bool :=
  fun _ ↦ false

/-- Finite per-node input schedule of length `steps` feeding `a` into `.topLeft` and `b` into
`.botLeft` at $t = 0$ and `false` thereafter. -/
def butterflyInputWord (a b : Bool) : ℕ → List (ButterflyNode → Bool)
  | 0 => []
  | steps + 1 => butterflyStep0Input a b :: List.replicate steps butterflyZeroInput

/-- At time step $t = 3$, the central bottleneck exit node `.midRight` carries the single XOR bit
`bne a b`. -/
@[simp, grind =]
theorem butterfly_midRight_step3 (a b : Bool) :
    butterflyCompCircuit.runPerNode (butterflyInputWord a b 3) .midRight = bne a b := by
  cases a <;> cases b <;>
    simp [CompCircuit.runPerNode_def, butterflyInputWord, List.replicate_succ,
      butterflyCompCircuit, butterflyNodeFun, butterflyStep0Input]

/-- Across consecutive readout steps $t = 3$ and $t = 4$, `.topOut` emits `(a, b)`, recovering both
source bits despite the 1-bit link rate limitation. -/
@[simp, grind =]
theorem butterfly_topOut_readout (a b : Bool) :
    (butterflyCompCircuit.runPerNode (butterflyInputWord a b 3) .topOut,
     butterflyCompCircuit.runPerNode (butterflyInputWord a b 4) .topOut) = (a, b) := by
  cases a <;> cases b <;>
    simp [CompCircuit.runPerNode_def, butterflyInputWord, List.replicate_succ,
      butterflyCompCircuit, butterflyNodeFun, butterflyStep0Input, butterflyZeroInput]

/-- Across consecutive readout steps $t = 3$ and $t = 4$, `.botOut` emits `b` at $t = 3$ and `a` at
$t = 4$, recovering `(a, b)` as `(st 4 .botOut, st 3 .botOut)`. -/
@[simp, grind =]
theorem butterfly_botOut_readout (a b : Bool) :
    (butterflyCompCircuit.runPerNode (butterflyInputWord a b 4) .botOut,
     butterflyCompCircuit.runPerNode (butterflyInputWord a b 3) .botOut) = (a, b) := by
  cases a <;> cases b <;>
    simp [CompCircuit.runPerNode_def, butterflyInputWord, List.replicate_succ,
      butterflyCompCircuit, butterflyNodeFun, butterflyStep0Input, butterflyZeroInput]

/-- Intervened two-receiver input-output map of the 1-bit network-coding butterfly circuit: maps
each input bit pair `ab = (a, b)` to the decoded bit pairs `((st_Z 3 .topOut, st_Z 4 .topOut),
(st_Z 4 .botOut, st_Z 3 .botOut))` at the two receivers across steps $t = 3$ and $t = 4$. -/
def butterflyIO (Z : InterventionPlan butterflyGraph Bool)
    (ab : Bool × Bool) : (Bool × Bool) × (Bool × Bool) :=
  let st3 := butterflyCompCircuit.runIntervened Z (butterflyInputWord ab.1 ab.2 3)
  let st4 := butterflyCompCircuit.runIntervened Z (butterflyInputWord ab.1 ab.2 4)
  ((st3 .topOut, st4 .topOut), (st4 .botOut, st3 .botOut))

theorem butterflyIO_def (Z : InterventionPlan butterflyGraph Bool) (ab : Bool × Bool) :
    butterflyIO Z ab =
      let st3 := butterflyCompCircuit.runIntervened Z (butterflyInputWord ab.1 ab.2 3)
      let st4 := butterflyCompCircuit.runIntervened Z (butterflyInputWord ab.1 ab.2 4)
      ((st3 .topOut, st4 .topOut), (st4 .botOut, st3 .botOut)) := by rfl

/-- Under the empty intervention plan, both receivers recover the source bit pair `ab`. -/
@[simp, grind =]
theorem butterflyIO_empty (ab : Bool × Bool) :
    butterflyIO ∅ ab = (ab, ab) := by
  rcases ab with ⟨a, b⟩
  dsimp only [butterflyIO]
  rw [butterflyCompCircuit.runIntervened_empty, butterflyCompCircuit.runIntervened_empty]
  exact Prod.ext (butterfly_topOut_readout a b) (butterfly_botOut_readout a b)

/-- Under any zero-cardinality intervention plan on `butterflyGraph`, both receivers recover the
source bit pair `ab`. -/
theorem butterflyIO_of_card_eq_zero {Z : InterventionPlan butterflyGraph Bool}
    (hZ : Z.card = 0) (ab : Bool × Bool) :
    butterflyIO Z ab = (ab, ab) := by
  rcases ab with ⟨a, b⟩
  dsimp only [butterflyIO]
  rw [butterflyCompCircuit.runIntervened_of_card_eq_zero hZ,
    butterflyCompCircuit.runIntervened_of_card_eq_zero hZ]
  exact Prod.ext (butterfly_topOut_readout a b) (butterfly_botOut_readout a b)

/-- Index type for the three target behavior classes ($p = 1, 2, 3$ in Section 5 Example 2) of the
network-coding butterfly network: affecting only the upper receiver (`topOnly`), only the lower
receiver (`bottomOnly`), or both receivers (`both`). -/
inductive ButterflyTarget
  /-- Changed input-output behaviors modifying `topOut` while preserving `botOut` ($p = 1$). -/
  | topOnly
  /-- Changed input-output behaviors preserving `topOut` while modifying `botOut` ($p = 2$). -/
  | bottomOnly
  /-- Changed input-output behaviors modifying both `topOut` and `botOut` ($p = 3$). -/
  | both
  deriving DecidableEq, Repr

/-- Finite enumeration of the three indices of `ButterflyTarget`. -/
instance instFintypeButterflyTarget : Fintype ButterflyTarget where
  elems := {.topOnly, .bottomOnly, .both}
  complete p := by cases p <;> simp

/-- Canonical equivalence between `ButterflyTarget` and `Fin 3`. -/
def butterflyTargetEquiv : ButterflyTarget ≃ Fin 3 where
  toFun
    | .topOnly => ⟨0, by decide⟩
    | .bottomOnly => ⟨1, by decide⟩
    | .both => ⟨2, by decide⟩
  invFun
    | ⟨0, _⟩ => .topOnly
    | ⟨1, _⟩ => .bottomOnly
    | ⟨2, _⟩ => .both
    | ⟨_ + 3, h⟩ => absurd h (by omega)
  left_inv p := by cases p <;> rfl
  right_inv i := by
    rcases i with ⟨_ | _ | _ | n, h⟩
    · rfl
    · rfl
    · rfl
    · omega

instance instPrimcodableButterflyTarget : Primcodable ButterflyTarget :=
  Primcodable.ofEquiv (Fin 3) butterflyTargetEquiv

/-- Target family $\mathcal{H} = \{\mathcal{F}_p\}_{p \in \{1, 2, 3\}}$ indexing changed
two-receiver I/O maps of the network-coding butterfly network according to which output receivers
differ from the unmodified identity transmission `ab ↦ ab`. -/
def butterflyTargetFamily :
    TargetFamily ButterflyTarget (Bool × Bool → (Bool × Bool) × (Bool × Bool))
  | .topOnly =>
    {io | (∃ ab, (io ab).1 ≠ ab) ∧ ∀ ab, (io ab).2 = ab}
  | .bottomOnly =>
    {io | (∀ ab, (io ab).1 = ab) ∧ ∃ ab, (io ab).2 ≠ ab}
  | .both =>
    {io | (∃ ab, (io ab).1 ≠ ab) ∧ ∃ ab, (io ab).2 ≠ ab}

theorem butterflyTargetFamily_def (p : ButterflyTarget) :
    butterflyTargetFamily p =
      match p with
      | .topOnly => {io | (∃ ab, (io ab).1 ≠ ab) ∧ ∀ ab, (io ab).2 = ab}
      | .bottomOnly => {io | (∀ ab, (io ab).1 = ab) ∧ ∃ ab, (io ab).2 ≠ ab}
      | .both => {io | (∃ ab, (io ab).1 ≠ ab) ∧ ∃ ab, (io ab).2 ≠ ab} := by
  cases p <;> rfl

/-- No zero-cardinality intervention plan achieves any target class in `butterflyTargetFamily`. -/
theorem not_mem_butterflyTargetFamily_of_card_eq_zero
    {Z : InterventionPlan butterflyGraph Bool} (hZ : Z.card = 0) (p : ButterflyTarget) :
    butterflyIO Z ∉ butterflyTargetFamily p := by
  have hio : butterflyIO Z = fun ab ↦ (ab, ab) := by
    ext ab <;> simp [butterflyIO_of_card_eq_zero hZ ab]
  rw [hio]
  cases p <;> simp [butterflyTargetFamily]

/-- Syntactic `EncodedPlan` for each target class `p : ButterflyTarget`: clamping `.topOut` at
$t = 3$ to `true` for `.topOnly`, clamping `.botOut` at $t = 3$ to `true` for `.bottomOnly`, and
clamping the central bottleneck `.midRight` at $t = 2$ to `true` for `.both`. -/
def butterflyEncodedPlanFor : ButterflyTarget → EncodedPlan
  | .topOnly => EncodedPlan.singleConst ButterflyNode.topOut 3 true
  | .bottomOnly => EncodedPlan.singleConst ButterflyNode.botOut 3 true
  | .both => EncodedPlan.singleConst ButterflyNode.midRight 2 true

/-- Realized single-site `InterventionPlan` on `butterflyGraph` for each `p : ButterflyTarget`. -/
noncomputable def butterflyPlanFor (p : ButterflyTarget) :
    InterventionPlan butterflyGraph Bool :=
  EncodedPlan.toInterventionPlan butterflyGraph Bool (butterflyEncodedPlanFor p)

@[simp, grind =]
theorem card_butterflyPlanFor (p : ButterflyTarget) :
    (butterflyPlanFor p).card = 1 := by
  cases p <;> simp [butterflyPlanFor, butterflyEncodedPlanFor]

private lemma butterflyIO_singleConst_eq (v : ButterflyNode) (t : ℕ) (val : Bool)
    (ab : Bool × Bool) :
    butterflyIO (EncodedPlan.toInterventionPlan butterflyGraph Bool
      (EncodedPlan.singleConst v t val)) ab =
      butterflyIO (InterventionPlan.singleConst butterflyGraph v t val) ab := by
  dsimp only [butterflyIO]
  rw [EncodedPlan.runIntervened_toInterventionPlan_singleConst butterflyCompCircuit v t val
      (butterflyInputWord ab.1 ab.2 3),
    EncodedPlan.runIntervened_toInterventionPlan_singleConst butterflyCompCircuit v t val
      (butterflyInputWord ab.1 ab.2 4)]

/-- For every target index `p : ButterflyTarget`, `butterflyPlanFor p` achieves a changed two-output
behavior in `butterflyTargetFamily p`. -/
theorem butterflyIO_butterflyPlanFor_mem (p : ButterflyTarget) :
    butterflyIO (butterflyPlanFor p) ∈ butterflyTargetFamily p := by
  cases p with
  | topOnly =>
    refine ⟨⟨(false, false), ?_⟩, fun ⟨a, b⟩ ↦ ?_⟩
    · rw [butterflyPlanFor, butterflyEncodedPlanFor, butterflyIO_singleConst_eq]
      simp [butterflyIO, CompCircuit.runIntervened_def, CompCircuit.effectiveNodeFun_def,
        butterflyInputWord, List.replicate_succ, butterflyCompCircuit, butterflyNodeFun,
        butterflyStep0Input, butterflyZeroInput]
    · rw [butterflyPlanFor, butterflyEncodedPlanFor, butterflyIO_singleConst_eq]
      cases a <;> cases b <;>
        simp [butterflyIO, CompCircuit.runIntervened_def, CompCircuit.effectiveNodeFun_def,
          butterflyInputWord, List.replicate_succ, butterflyCompCircuit, butterflyNodeFun,
          butterflyStep0Input, butterflyZeroInput]
  | bottomOnly =>
    refine ⟨fun ⟨a, b⟩ ↦ ?_, ⟨(false, false), ?_⟩⟩
    · rw [butterflyPlanFor, butterflyEncodedPlanFor, butterflyIO_singleConst_eq]
      cases a <;> cases b <;>
        simp [butterflyIO, CompCircuit.runIntervened_def, CompCircuit.effectiveNodeFun_def,
          butterflyInputWord, List.replicate_succ, butterflyCompCircuit, butterflyNodeFun,
          butterflyStep0Input, butterflyZeroInput]
    · rw [butterflyPlanFor, butterflyEncodedPlanFor, butterflyIO_singleConst_eq]
      simp [butterflyIO, CompCircuit.runIntervened_def, CompCircuit.effectiveNodeFun_def,
        butterflyInputWord, List.replicate_succ, butterflyCompCircuit, butterflyNodeFun,
        butterflyStep0Input, butterflyZeroInput]
  | both =>
    refine ⟨⟨(false, false), ?_⟩, ⟨(false, false), ?_⟩⟩
    · rw [butterflyPlanFor, butterflyEncodedPlanFor, butterflyIO_singleConst_eq]
      simp [butterflyIO, CompCircuit.runIntervened_def, CompCircuit.effectiveNodeFun_def,
        butterflyInputWord, List.replicate_succ, butterflyCompCircuit, butterflyNodeFun,
        butterflyStep0Input, butterflyZeroInput]
    · rw [butterflyPlanFor, butterflyEncodedPlanFor, butterflyIO_singleConst_eq]
      simp [butterflyIO, CompCircuit.runIntervened_def, CompCircuit.effectiveNodeFun_def,
        butterflyInputWord, List.replicate_succ, butterflyCompCircuit, butterflyNodeFun,
        butterflyStep0Input, butterflyZeroInput]

/-- For every target index `p : ButterflyTarget`, `butterflyPlanFor p` is a minimal-cardinality
intervention (`card = 1`) achieving `butterflyTargetFamily p`. -/
theorem isMinimalInterventionFor_butterflyPlanFor (p : ButterflyTarget) :
    IsMinimalInterventionFor butterflyIO (butterflyTargetFamily p) (butterflyPlanFor p) := by
  rw [isMinimalInterventionFor_iff]
  refine ⟨butterflyIO_butterflyPlanFor_mem p, fun Z' hZ' ↦ ?_⟩
  rw [card_butterflyPlanFor]
  have hne : Z'.card ≠ 0 := fun h0 ↦ not_mem_butterflyTargetFamily_of_card_eq_zero h0 p hZ'
  omega

private def butterflyStep (x : List Bool × ℕ × List Bool) : SummarizationStep :=
  if x.2.1 = 0 then
    Sum.inl (some (butterflyEncodedPlanFor .topOnly))
  else if x.2.1 = 1 then
    Sum.inl (some (butterflyEncodedPlanFor .bottomOnly))
  else
    Sum.inl (some (butterflyEncodedPlanFor .both))

private lemma computable_butterflyStep : Computable butterflyStep := by
  have hp : Primrec fun x : List Bool × ℕ × List Bool ↦ x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hprim : Primrec butterflyStep :=
    Primrec.ite (Primrec.eq.comp hp (Primrec.const 0))
      (Primrec.const (Sum.inl (some (butterflyEncodedPlanFor .topOnly))))
      (Primrec.ite (Primrec.eq.comp hp (Primrec.const 1))
        (Primrec.const (Sum.inl (some (butterflyEncodedPlanFor .bottomOnly))))
        (Primrec.const (Sum.inl (some (butterflyEncodedPlanFor .both)))))
  exact hprim.to_comp

private lemma butterflyStep_encode (p : ButterflyTarget) :
    butterflyStep ([], Encodable.encode p, []) =
      Sum.inl (some (butterflyEncodedPlanFor p)) := by
  cases p <;> rfl

/-- Zero-query `Nat.Partrec.Code`-backed summarization machine for the 1-bit network-coding
butterfly network (`advice := []`). -/
noncomputable def butterflySummarization : SummarizationMachine :=
  ⟨SummarizationMachine.codeOfComputableStep computable_butterflyStep, []⟩

/-- Exact binary description length of `butterflySummarization`. -/
noncomputable def butterflyMinBits : ℕ :=
  butterflySummarization.bitLength

/-- `butterflyMinBits` is strictly positive (`1 ≤ butterflyMinBits`). -/
theorem one_le_butterflyMinBits : 1 ≤ butterflyMinBits :=
  butterflySummarization.one_le_bitLength

/-- Operational zero-query evaluation of `butterflySummarization` on target `p` halts with
`some (butterflyPlanFor p)`. -/
theorem evalWithOracle_butterflySummarization
    (oracle : InterventionOracle butterflyGraph Bool ButterflyTarget) (p : ButterflyTarget) :
    butterflySummarization.evalWithOracle butterflyGraph oracle 0 p =
      Part.some (some (butterflyPlanFor p)) := by
  simpa [butterflySummarization, butterflyPlanFor] using
    SummarizationMachine.evalWithOracle_zero_of_computableStep butterflyGraph oracle
      computable_butterflyStep [] p (some (butterflyEncodedPlanFor p))
      (butterflyStep_encode p)

/-- For every bit budget `M` with `butterflyMinBits ≤ M` and every intervention oracle,
`butterflySummarization` $(\mathcal{H}, 1, M, 0)$-reverse engineers the 1-bit network-coding
butterfly circuit with `0` oracle queries. -/
theorem isReverseEngineered_butterfly {M : ℕ} (hM : butterflyMinBits ≤ M)
    (oracle : InterventionOracle butterflyGraph Bool ButterflyTarget) :
    IsReverseEngineered butterflyIO butterflyTargetFamily 1 M 0 oracle
      butterflySummarization := by
  rw [isReverseEngineered_iff, isMinimalReverseEngineered_iff]
  refine ⟨hM, fun p ↦ ⟨?_, ?_⟩⟩
  · intro _
    exact ⟨butterflyPlanFor p, evalWithOracle_butterflySummarization oracle p,
      by simp, (isMinimalInterventionFor_butterflyPlanFor p).to_isMinimalEncodedInterventionFor
        (isEncodedInterventionPlan_toInterventionPlan _ _)⟩
  · intro hno
    exact False.elim
      (hno ⟨butterflyPlanFor p, isEncodedInterventionPlan_toInterventionPlan _ _,
        by simp, butterflyIO_butterflyPlanFor_mem p⟩)

end Papers.arxiv_2110_00889
