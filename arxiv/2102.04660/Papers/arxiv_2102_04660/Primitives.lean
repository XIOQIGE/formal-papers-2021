module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Drew Stone, "Trustless, privacy-preserving
   blockchain bridges", arXiv:2102.04660, https://arxiv.org/abs/2102.04660. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Game
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Cryptographic Primitives and zkSNARK Definitions (`arXiv:2102.04660`, Sections 2.1–2.2)

This module formalizes the cryptographic preliminaries of Drew Stone, *Trustless,
privacy-preserving blockchain bridges* (`arXiv:2102.04660`, `main.tex:101-135`), reusing
canonical `Cslib` and `CslibFrontier` definitions wherever available:

- **Section 2.1 (Hash functions, `main.tex:106-111`)**: collision-resistant families of
  cryptographic hash functions `H : {0, 1}^* → 𝔽_p` via `Cslib.Crypto.CollisionResistantFor`
  and `Cslib.Crypto.Negligible`.
- **Section 2.2 (zkSNARKs, `main.tex:113-135`)**: arithmetic circuits over prime finite fields
  `ZMod p` via `Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature (ZMod p))`, the
  corresponding arithmetic-circuit NP relation, the zkSNARK algorithm trio
  `(Setup, Prove, Verify)`, and the properties of completeness, soundness, zero-knowledge,
  succinctness, witness-extractability, and simulation-extractability.

## Main definitions

- `Papers.arxiv_2102_04660.FieldHashCollisionResistant`: Definition 1 (`main.tex:109-111`),
  collision resistance of a prime-field-valued hash family `H : {0, 1}^* → ZMod (p d)`.
- `Papers.arxiv_2102_04660.ArithCircuit`: arithmetic circuit over `ZMod p`.
- `Papers.arxiv_2102_04660.circuitSatisfies`: arithmetic-circuit satisfiability relation.
- `Papers.arxiv_2102_04660.SnarkProtocol`: Definition 2 (`main.tex:126-133`), the
  `(Setup, Prove, Verify)` algorithm trio.
- `Papers.arxiv_2102_04660.SnarkCompleteness`, `SnarkSoundness`, `SnarkZeroKnowledge`,
  `SnarkSuccinctness`, `SnarkWitnessExtractability`, `SnarkSimulationExtractability`,
  `IsZkSnark`: the five zkSNARK properties (`main.tex:115-120, 134`).

## Main results

- `Papers.arxiv_2102_04660.fieldHashCollisionResistant_iff_negligible`: equivalence of
  Definition 1 with negligible collision probability against every uniform strict PPT adversary.
- `Papers.arxiv_2102_04660.SnarkWitnessExtractability.soundness`: witness-extractability
  implies soundness.
- `Papers.arxiv_2102_04660.SnarkSimulationExtractability.witnessExtractability`:
  simulation-extractability implies witness-extractability.
- `Papers.arxiv_2102_04660.isZkSnark_pullback`: transferring all five zkSNARK properties
  (and simulation-extractability) across a sound-and-complete relation reduction.
-/

public section

namespace Papers.arxiv_2102_04660

open scoped NNReal

/-! ### Section 2.1: Negligible Functions and Collision-Resistant Hash Families -/

/-- Canonical negligible functions `negl(λ)` from `Cslib.Crypto.Negligible` (`main.tex:102`). -/
public abbrev Negligible : (ℕ → ℝ≥0) → Prop := Cslib.Crypto.Negligible

/-- Canonical polynomial growth bound from `Cslib.PolynomiallyBounded`. -/
public abbrev PolynomiallyBounded : (ℕ → ℕ) → Prop := Cslib.PolynomiallyBounded

/-- Canonical bit-string collision-resistant hash family from `CslibFrontier`. -/
public abbrev BitHashFamily : (List Bool → List Bool → List Bool) → Prop :=
  Cslib.Crypto.HashFamily

/-- **Definition 1 (`main.tex:109-111`)**: A family of cryptographic hash functions
`H : {0, 1}^* → 𝔽_p` (parameterized by `d ←$ setup λ` with prime modulus `p d`) is
**collision-resistant** if every uniform strict PPT adversary finds colliding inputs
`x ≠ y` with `H d x = H d y` with probability `negl(λ)`. -/
public abbrev FieldHashCollisionResistant {Param : Type} (p : Param → ℕ)
    (encParam : Param ↪ List Bool) (setup : ℕ → PMF Param)
    (H : (d : Param) → List Bool → ZMod (p d)) : Prop :=
  Cslib.Crypto.CollisionResistantFor (Digest := fun d ↦ ZMod (p d)) encParam setup H

/-- A prime-field hash family is collision-resistant (Definition 1, `main.tex:109-111`) if and
only if every uniform strict PPT collision finder succeeds with negligible probability. -/
public theorem fieldHashCollisionResistant_iff_negligible {Param : Type} (p : Param → ℕ)
    {encParam : Param ↪ List Bool} {setup : ℕ → PMF Param}
    {H : (d : Param) → List Bool → ZMod (p d)} :
    FieldHashCollisionResistant p encParam setup H ↔
      ∀ adversary : Cslib.Crypto.CollisionFinderFor Param,
        Cslib.Probability.IsPPTOn (Turing.MultiTapeTM.encPair
            Turing.MultiTapeTM.encUnary encParam)
          (Turing.MultiTapeTM.encPair
            Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
          (fun q ↦ adversary q.1 q.2) →
        Negligible (fun lam ↦
          Cslib.Crypto.Game.succProbability
            (Cslib.Crypto.collisionGameFor setup H (fun _ _ _ ↦ true) adversary lam)) :=
  ⟨fun h ↦ h.negligible, Cslib.Crypto.CollisionResistantForOn.of_negligible⟩

/-! ### Section 2.2: Arithmetic Circuits and zkSNARK Protocols -/

/-- An arithmetic circuit over the prime finite field `ZMod p` with `nIn` inputs and `nOut`
outputs (`main.tex:104, 122`), using `Cslib.Circuits.Circuit` and
`Cslib.Circuits.arithSignature`. -/
public abbrev ArithCircuit (p nIn nOut : ℕ) : Type :=
  Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature (ZMod p)) nIn nOut

/-- Evaluation of an arithmetic circuit over `ZMod p`. -/
@[expose] public def evalArithCircuit {p nIn nOut : ℕ} (C : ArithCircuit p nIn nOut)
    (inputs : Fin nIn → ZMod p) : Fin nOut → ZMod p :=
  C.eval (Cslib.Circuits.arithInterpretation (ZMod p)) inputs

/-- Evaluating a sequential composition of arithmetic circuits composes their evaluations. -/
@[simp]
public theorem evalArithCircuit_comp {p n m k : ℕ} (d : ArithCircuit p m k)
    (c : ArithCircuit p n m) (x : Fin n → ZMod p) :
    evalArithCircuit (d.comp c) x = evalArithCircuit d (evalArithCircuit c x) :=
  Cslib.Circuits.Circuit.eval_comp d c x

/-- Evaluating a parallel composition of arithmetic circuits appends their output vectors. -/
@[simp]
public theorem evalArithCircuit_append {p n m k : ℕ} (c : ArithCircuit p n m)
    (d : ArithCircuit p n k) (x : Fin n → ZMod p) :
    evalArithCircuit (c.append d) x =
      Fin.append (evalArithCircuit c x) (evalArithCircuit d x) :=
  Cslib.Circuits.Circuit.eval_append c d x

/-- Evaluating an input-remapped arithmetic circuit precomposes the input vector. -/
@[simp]
public theorem evalArithCircuit_mapInputs {p n n' m : ℕ} (c : ArithCircuit p n m)
    (f : Fin n → Fin n') (x : Fin n' → ZMod p) :
    evalArithCircuit (c.mapInputs f) x = evalArithCircuit c (x ∘ f) :=
  Cslib.Circuits.Circuit.eval_mapInputs c f (Cslib.Circuits.arithInterpretation (ZMod p)) x

/-- Evaluating a wiring arithmetic circuit selects the designated input coordinates. -/
@[simp]
public theorem evalArithCircuit_wiring {p n m : ℕ} (select : Fin m → Fin n)
    (x : Fin n → ZMod p) :
    evalArithCircuit (Cslib.Circuits.Circuit.wiring (Cslib.Circuits.arithSignature (ZMod p)) select)
      x = x ∘ select :=
  rfl

/-- Evaluating an explicitly constructed arithmetic circuit reads its designated output wire from
the program trace. -/
public theorem evalArithCircuit_mk {p n m size : ℕ}
    (prog : Cslib.Circuits.Program (Cslib.Circuits.arithSignature (ZMod p)) n size)
    (outs : Fin m → Cslib.Circuits.Wire n size) (x : Fin n → ZMod p) (j : Fin m) :
    evalArithCircuit ({ size := size, program := prog, outputs := outs } : ArithCircuit p n m)
      x j =
      prog.trace (Cslib.Circuits.arithInterpretation (ZMod p)) x (outs j) :=
  rfl

/-- The NP satisfiability relation encoded by an arithmetic circuit `C` over `ZMod p` with
`nPub` public inputs `x` and `nWit` private witness inputs `w` (`main.tex:122-124`):
`(x, w) ∈ ℛ_C` iff all `nOut` constraint output wires evaluate to `0`. -/
@[expose] public def circuitSatisfies {p nPub nWit nOut : ℕ}
    (C : ArithCircuit p (nPub + nWit) nOut)
    (x : Fin nPub → ZMod p) (w : Fin nWit → ZMod p) : Prop :=
  ∀ j : Fin nOut, evalArithCircuit C (Fin.append x w) j = 0

/-- Decidability of arithmetic-circuit satisfaction. -/
public instance instDecidableCircuitSatisfies {p nPub nWit nOut : ℕ}
    (C : ArithCircuit p (nPub + nWit) nOut)
    (x : Fin nPub → ZMod p) (w : Fin nWit → ZMod p) :
    Decidable (circuitSatisfies C x w) := by
  unfold circuitSatisfies
  infer_instance

/-- **Definition 2 (`main.tex:126-133`)**: A zkSNARK protocol consists of a trio of algorithms
`(Setup, Prove, Verify)`:
- `setup λ` generates public parameters `pp` for security parameter `1^λ`;
- `prove pp x w` generates a proof `π` from public parameters `pp`, statement `x`, and
  witness `w`;
- `verify pp x π` outputs a Boolean `b ∈ {false, true}` indicating whether `π` is accepted
  for statement `x`. -/
@[ext]
public structure SnarkProtocol (PP Stmt Wit Proof : Type*) where
  /-- `Setup(1^λ, C)` generating public parameters `pp`. -/
  setup : ℕ → PMF PP
  /-- `Prove(pp, x, w)` generating a proof `π` for statement `x` and witness `w`. -/
  prove : PP → Stmt → Wit → PMF Proof
  /-- `Verify(pp, x, π)` checking validity of proof `π` for statement `x`. -/
  verify : PP → Stmt → Proof → Bool

/-- Specialization of Definition 2 (`main.tex:126-133`) to an arithmetic circuit over `ZMod p`
whose public parameters lie in `𝔽_p^k` (`Fin ppDim → ZMod p`). -/
public abbrev ArithSnarkProtocol (p ppDim nPub nWit : ℕ) (Proof : Type*) : Type _ :=
  SnarkProtocol (Fin ppDim → ZMod p) (Fin nPub → ZMod p) (Fin nWit → ZMod p) Proof

section SecurityProperties

variable {PP Stmt Wit Proof : Type*}

/-- Completeness game (`main.tex:119`): run `pp ← Setup(1^λ)` and `π ← Prove(pp, x, w)`,
returning `Verify(pp, x, π)`. -/
public noncomputable def completenessGame (P : SnarkProtocol PP Stmt Wit Proof)
    (x : Stmt) (w : Wit) (lam : ℕ) : Cslib.Crypto.Game :=
  (P.setup lam).bind fun pp ↦
    (P.prove pp x w).bind fun pi ↦ PMF.pure (P.verify pp x pi)

/-- Congruence for `completenessGame`: replacing `P.verify` by an agreeing Boolean test `f`
over the support of `setup` and `prove` leaves the distribution unchanged. -/
public theorem completenessGame_eq_bind_of_verify_eq (P : SnarkProtocol PP Stmt Wit Proof)
    (x : Stmt) (w : Wit) (f : PP → Proof → Bool)
    (hAgree : ∀ pp pi, f pp pi = P.verify pp x pi) (lam : ℕ) :
    ((P.setup lam).bind fun pp ↦ (P.prove pp x w).bind fun pi ↦ PMF.pure (f pp pi)) =
      completenessGame P x w lam := by
  unfold completenessGame
  congr 1; funext pp; congr 1; funext pi
  rw [hAgree pp pi]

/-- **Completeness (`main.tex:119`)**: For every valid `(x, w) ∈ R`, the verifier rejects an
honestly generated proof with negligible probability `negl(λ)` (equivalently accepts with
probability `1 - negl(λ)`). -/
public def SnarkCompleteness (P : SnarkProtocol PP Stmt Wit Proof)
    (R : Stmt → Wit → Prop) : Prop :=
  ∀ x w, R x w →
    Negligible (fun lam ↦ Cslib.Crypto.Game.failProbability (completenessGame P x w lam))

/-- Extract negligible rejection probability from `SnarkCompleteness`. -/
public theorem SnarkCompleteness.negligible_fail
    {P : SnarkProtocol PP Stmt Wit Proof} {R : Stmt → Wit → Prop}
    (hComp : SnarkCompleteness P R) {x : Stmt} {w : Wit} (hR : R x w) :
    Negligible (fun lam ↦ Cslib.Crypto.Game.failProbability (completenessGame P x w lam)) :=
  hComp x w hR

/-- Equivalently, under `SnarkCompleteness`, the verifier's acceptance probability is
`1 - ε(λ)` for a negligible function `ε`. -/
public theorem SnarkCompleteness.succProbability_eq_one_sub
    {P : SnarkProtocol PP Stmt Wit Proof} {R : Stmt → Wit → Prop}
    (hComp : SnarkCompleteness P R) {x : Stmt} {w : Wit} (hR : R x w) :
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ lam, (Cslib.Crypto.Game.succProbability (completenessGame P x w lam) : ℝ) =
        1 - (ε lam : ℝ) := by
  refine ⟨fun lam ↦ Cslib.Crypto.Game.failProbability (completenessGame P x w lam),
    hComp x w hR, fun lam ↦ ?_⟩
  have hsum := Cslib.Crypto.Game.succProbability_add_failProbability (completenessGame P x w lam)
  have hsumR : (Cslib.Crypto.Game.succProbability (completenessGame P x w lam) : ℝ) +
      (Cslib.Crypto.Game.failProbability (completenessGame P x w lam) : ℝ) = 1 := by
    exact_mod_cast hsum
  linarith

/-- Soundness adversary producing a candidate statement-proof pair `(x, π)` given `(λ, pp)`. -/
public abbrev SnarkProverAdv (PP Stmt Proof : Type*) : Type _ :=
  ℕ → PP → PMF (Stmt × Proof)

/-- Soundness game (`main.tex:118`): `A` wins iff `Verify(pp, x, π) = true` while `x` has no
valid witness in `R`. -/
public noncomputable def soundnessGame (P : SnarkProtocol PP Stmt Wit Proof)
    (R : Stmt → Wit → Prop) (A : SnarkProverAdv PP Stmt Proof)
    (lam : ℕ) : Cslib.Crypto.Game := by
  classical
  exact (P.setup lam).bind fun pp ↦
    (A lam pp).bind fun pair ↦
      PMF.pure (P.verify pp pair.1 pair.2 && decide (¬ ∃ w, R pair.1 w))

/-- **Soundness (`main.tex:118`)**: Every admissible prover adversary produces an accepting
proof for a false statement (`¬ ∃ w, R x w`) with probability `negl(λ)`. -/
public def SnarkSoundness (P : SnarkProtocol PP Stmt Wit Proof)
    (R : Stmt → Wit → Prop) (Admissible : SnarkProverAdv PP Stmt Proof → Prop) : Prop :=
  ∀ A, Admissible A →
    Negligible (fun lam ↦ Cslib.Crypto.Game.succProbability (soundnessGame P R A lam))

/-- Distinguisher for zero-knowledge receiving `(λ, x, pp, π)` and outputting a bit. -/
public abbrev SnarkDistinguisher (PP Stmt Proof : Type*) : Type _ :=
  ℕ → Stmt → PP → Proof → PMF Bool

/-- Real zero-knowledge view game (`main.tex:116`): sample `pp ← Setup(1^λ)` and
`π ← Prove(pp, x, w)`, then run distinguisher `D`. -/
public noncomputable def zkRealGame (P : SnarkProtocol PP Stmt Wit Proof)
    (D : SnarkDistinguisher PP Stmt Proof) (x : Stmt) (w : Wit)
    (lam : ℕ) : Cslib.Crypto.Game :=
  (P.setup lam).bind fun pp ↦
    (P.prove pp x w).bind fun pi ↦ D lam x pp pi

/-- Simulated zero-knowledge view game (`main.tex:116`): sample `(pp, π) ← Sim(λ, x)` without
the witness `w`, then run distinguisher `D`. -/
public noncomputable def zkSimGame (sim : ℕ → Stmt → PMF (PP × Proof))
    (D : SnarkDistinguisher PP Stmt Proof) (x : Stmt)
    (lam : ℕ) : Cslib.Crypto.Game :=
  (sim lam x).bind fun pair ↦ D lam x pair.1 pair.2

/-- **Zero-knowledge (`main.tex:116`)**: There exists a witness-free simulator `sim` whose
output `(pp, π)` is computationally indistinguishable from real proofs for every `(x, w) ∈ R`
against all admissible distinguishers. -/
public def SnarkZeroKnowledge (P : SnarkProtocol PP Stmt Wit Proof)
    (R : Stmt → Wit → Prop) (Admissible : SnarkDistinguisher PP Stmt Proof → Prop) : Prop :=
  ∃ sim : ℕ → Stmt → PMF (PP × Proof),
    ∀ D, Admissible D → ∀ x w, R x w →
      Negligible (fun lam ↦
        Cslib.Crypto.Game.advantage (zkRealGame P D x w lam) (zkSimGame sim D x lam))

/-- **Succinctness (`main.tex:117`)**: Every honestly generated proof has size bounded by a
polynomially bounded function `bound(λ)` of the security parameter alone (independent of witness
or circuit complexity). -/
public def SnarkSuccinctness (P : SnarkProtocol PP Stmt Wit Proof)
    (proofSize : Proof → ℕ) : Prop :=
  ∃ bound : ℕ → ℕ, PolynomiallyBounded bound ∧
    ∀ lam pp, pp ∈ (P.setup lam).support →
      ∀ x w pi, pi ∈ (P.prove pp x w).support → proofSize pi ≤ bound lam

/-- Witness-extraction failure game (`main.tex:118, 160`): `A` outputs `(x, π)` and extractor
`ext` outputs `mw : Option Wit`; the game returns `true` iff `Verify(pp, x, π) = true` while
`ext` fails to output a witness `w` satisfying `R x w`. -/
public noncomputable def extractFailureGame (P : SnarkProtocol PP Stmt Wit Proof)
    (R : Stmt → Wit → Prop) (A : SnarkProverAdv PP Stmt Proof)
    (ext : ℕ → PP → Stmt → Proof → PMF (Option Wit)) (lam : ℕ) : Cslib.Crypto.Game := by
  classical
  exact (P.setup lam).bind fun pp ↦
    (A lam pp).bind fun pair ↦
      (ext lam pp pair.1 pair.2).bind fun mw ↦
        PMF.pure (P.verify pp pair.1 pair.2 &&
          match mw with
          | none => true
          | some w => decide (¬ R pair.1 w))

/-- **Witness-extractability (`main.tex:118, 160`)**: For every admissible prover `A`, there
exists an extractor `ext` that recovers a valid witness `w` with `R x w` whenever `A` outputs
an accepting `(x, π)`, except with negligible probability. -/
public def SnarkWitnessExtractability (P : SnarkProtocol PP Stmt Wit Proof)
    (R : Stmt → Wit → Prop) (Admissible : SnarkProverAdv PP Stmt Proof → Prop) : Prop :=
  ∀ A, Admissible A →
    ∃ ext : ℕ → PP → Stmt → Proof → PMF (Option Wit),
      Negligible (fun lam ↦
        Cslib.Crypto.Game.succProbability (extractFailureGame P R A ext lam))

/-- Adversary for simulation-extractability (`main.tex:134, 163`), given simulated proofs
`queried` and outputting a target statement-proof pair `(x, π)`. -/
public abbrev SnarkSimProverAdv (PP Stmt Proof : Type*) : Type _ :=
  ℕ → PP → List (Stmt × Proof) → PMF (Stmt × Proof)

/-- Simulation-extraction failure game (`main.tex:134, 163`): given a list of simulated
statement-proof pairs `queried`, `A` wins iff it produces a fresh accepting pair
`(x, π) ∉ queried` for which the extractor fails to return a valid witness `w` with `R x w`. -/
public noncomputable def simExtractFailureGame (P : SnarkProtocol PP Stmt Wit Proof)
    (R : Stmt → Wit → Prop) (simTranscript : ℕ → PP → PMF (List (Stmt × Proof)))
    (A : SnarkSimProverAdv PP Stmt Proof)
    (ext : ℕ → PP → List (Stmt × Proof) → Stmt → Proof → PMF (Option Wit))
    (lam : ℕ) : Cslib.Crypto.Game := by
  classical
  exact (P.setup lam).bind fun pp ↦
    (simTranscript lam pp).bind fun queried ↦
      (A lam pp queried).bind fun pair ↦
        (ext lam pp queried pair.1 pair.2).bind fun mw ↦
          PMF.pure (P.verify pp pair.1 pair.2 && decide (pair ∉ queried) &&
            match mw with
            | none => true
            | some w => decide (¬ R pair.1 w))

/-- **Simulation-extractability (`main.tex:134, 163`)**: Even given a simulated transcript of
proofs, for every admissible prover adversary `A` there is an extractor recovering a valid
witness for any fresh accepting `(x, π) ∉ queried`, except with negligible probability. -/
public def SnarkSimulationExtractability (P : SnarkProtocol PP Stmt Wit Proof)
    (R : Stmt → Wit → Prop)
    (simTranscript : ℕ → PP → PMF (List (Stmt × Proof)))
    (AdmissibleSim : SnarkSimProverAdv PP Stmt Proof → Prop) : Prop :=
  ∀ A, AdmissibleSim A →
    ∃ ext : ℕ → PP → List (Stmt × Proof) → Stmt → Proof → PMF (Option Wit),
      Negligible (fun lam ↦
        Cslib.Crypto.Game.succProbability
          (simExtractFailureGame P R simTranscript A ext lam))

/-- Witness-extractability implies soundness: if an extractor succeeds on every accepting proof
except with negligible probability, then accepting proofs for unsatisfiable statements occur
only with negligible probability. -/
public theorem SnarkWitnessExtractability.soundness
    {P : SnarkProtocol PP Stmt Wit Proof} {R : Stmt → Wit → Prop}
    {Admissible : SnarkProverAdv PP Stmt Proof → Prop}
    (hExt : SnarkWitnessExtractability P R Admissible) :
    SnarkSoundness P R Admissible := by
  classical
  intro A hA
  obtain ⟨ext, hNeg⟩ := hExt A hA
  refine Cslib.Crypto.negligible_of_le hNeg fun lam ↦ ?_
  apply Cslib.Crypto.Game.succProbability_mono
  unfold soundnessGame extractFailureGame
  apply Cslib.Probability.PMF.bind_apply_mono_on_support
  intro pp _
  apply Cslib.Probability.PMF.bind_apply_mono_on_support
  intro pair _
  have hconst : (PMF.pure (P.verify pp pair.1 pair.2 && decide (¬ ∃ w, R pair.1 w))) true =
      ((ext lam pp pair.1 pair.2).bind fun _ ↦
        PMF.pure (P.verify pp pair.1 pair.2 && decide (¬ ∃ w, R pair.1 w))) true := by
    simp only [PMF.bind_const]
  rw [hconst]
  apply Cslib.Probability.PMF.bind_apply_mono_on_support
  intro mw _
  cases hV : P.verify pp pair.1 pair.2 with
  | false => simp
  | true =>
    by_cases hEx : ∃ w, R pair.1 w
    · simp [hEx]
    · cases mw with
      | none => simp [hEx]
      | some w =>
        have hnot : ¬ R pair.1 w := fun hw ↦ hEx ⟨w, hw⟩
        simp [hEx, hnot]

/-- Simulation-extractability with the empty simulated transcript implies standard
witness-extractability. -/
public theorem SnarkSimulationExtractability.witnessExtractability
    {P : SnarkProtocol PP Stmt Wit Proof} {R : Stmt → Wit → Prop}
    {Admissible : SnarkProverAdv PP Stmt Proof → Prop}
    {AdmissibleSim : SnarkSimProverAdv PP Stmt Proof → Prop}
    (hEmbed : ∀ A, Admissible A → AdmissibleSim (fun lam pp _ ↦ A lam pp))
    (hSimExt : SnarkSimulationExtractability P R (fun _ _ ↦ PMF.pure []) AdmissibleSim) :
    SnarkWitnessExtractability P R Admissible := by
  classical
  intro A hA
  obtain ⟨ext, hNeg⟩ := hSimExt (fun lam pp _ ↦ A lam pp) (hEmbed A hA)
  refine ⟨fun lam pp x pi ↦ ext lam pp [] x pi, ?_⟩
  refine Cslib.Crypto.negligible_of_le hNeg fun lam ↦ ?_
  apply Cslib.Crypto.Game.succProbability_mono
  unfold extractFailureGame simExtractFailureGame
  apply Cslib.Probability.PMF.bind_apply_mono_on_support
  intro pp _
  simp only [PMF.pure_bind, List.not_mem_nil, not_false_eq_true, decide_true, Bool.and_true]
  exact le_rfl

/-- Combined zkSNARK security bundle (`main.tex:115-120, 134, 160`): completeness, soundness,
zero-knowledge, succinctness, and witness-extractability. -/
public structure IsZkSnark (P : SnarkProtocol PP Stmt Wit Proof)
    (R : Stmt → Wit → Prop) (proofSize : Proof → ℕ)
    (AdmissibleProver : SnarkProverAdv PP Stmt Proof → Prop)
    (AdmissibleDist : SnarkDistinguisher PP Stmt Proof → Prop) : Prop where
  /-- Completeness (`main.tex:119`). -/
  completeness : SnarkCompleteness P R
  /-- Soundness (`main.tex:118`). -/
  soundness : SnarkSoundness P R AdmissibleProver
  /-- Zero-knowledge (`main.tex:116`). -/
  zero_knowledge : SnarkZeroKnowledge P R AdmissibleDist
  /-- Succinctness (`main.tex:117`). -/
  succinctness : SnarkSuccinctness P proofSize
  /-- Witness-extractability (`main.tex:118, 160`). -/
  witness_extractability : SnarkWitnessExtractability P R AdmissibleProver

/-! ### Pullback of a zkSNARK Protocol Across a Relation Reduction -/

/-- Pull back a zkSNARK protocol `P` along statement/witness encoders `(encStmt, encWit)` so
that `(Setup, Prove, Verify)` operates directly on target statements and witnesses
(`main.tex:140-164`). -/
public def SnarkProtocol.pullback {PP Stmt₁ Wit₁ Stmt₂ Wit₂ Proof : Type*}
    (P : SnarkProtocol PP Stmt₂ Wit₂ Proof)
    (encStmt : Stmt₁ → Stmt₂) (encWit : Wit₁ → Wit₂) :
    SnarkProtocol PP Stmt₁ Wit₁ Proof where
  setup := P.setup
  prove pp x w := P.prove pp (encStmt x) (encWit w)
  verify pp x pi := P.verify pp (encStmt x) pi

@[simp]
public theorem SnarkProtocol.pullback_setup {PP Stmt₁ Wit₁ Stmt₂ Wit₂ Proof : Type*}
    (P : SnarkProtocol PP Stmt₂ Wit₂ Proof)
    (encStmt : Stmt₁ → Stmt₂) (encWit : Wit₁ → Wit₂) (lam : ℕ) :
    (P.pullback encStmt encWit).setup lam = P.setup lam := by rfl

@[simp]
public theorem SnarkProtocol.pullback_prove {PP Stmt₁ Wit₁ Stmt₂ Wit₂ Proof : Type*}
    (P : SnarkProtocol PP Stmt₂ Wit₂ Proof)
    (encStmt : Stmt₁ → Stmt₂) (encWit : Wit₁ → Wit₂) (pp : PP) (x : Stmt₁) (w : Wit₁) :
    (P.pullback encStmt encWit).prove pp x w = P.prove pp (encStmt x) (encWit w) := by rfl

@[simp]
public theorem SnarkProtocol.pullback_verify {PP Stmt₁ Wit₁ Stmt₂ Wit₂ Proof : Type*}
    (P : SnarkProtocol PP Stmt₂ Wit₂ Proof)
    (encStmt : Stmt₁ → Stmt₂) (encWit : Wit₁ → Wit₂) (pp : PP) (x : Stmt₁) (pi : Proof) :
    (P.pullback encStmt encWit).verify pp x pi = P.verify pp (encStmt x) pi := by rfl

/-- Lift a prover adversary on `Stmt₁` to `Stmt₂` by encoding its output statement. -/
public noncomputable def mapProverAdv {PP Stmt₁ Stmt₂ Proof : Type*}
    (encStmt : Stmt₁ → Stmt₂) (A : SnarkProverAdv PP Stmt₁ Proof) :
    SnarkProverAdv PP Stmt₂ Proof :=
  fun lam pp ↦ (A lam pp).map fun pair ↦ (encStmt pair.1, pair.2)

/-- Pull back a distinguisher from `Stmt₁` to `Stmt₂` at a fixed target statement `x : Stmt₁`. -/
public def constDistinguisher {PP Stmt₁ Stmt₂ Proof : Type*}
    (D : SnarkDistinguisher PP Stmt₁ Proof) (x : Stmt₁) :
    SnarkDistinguisher PP Stmt₂ Proof :=
  fun lam _ pp pi ↦ D lam x pp pi

/-- **General zkSNARK Reduction Theorem**: Pulling back a zkSNARK protocol `P` for `R₂` along
a sound-and-complete reduction `(encStmt, encWit, decWit)` preserves all five properties:
completeness, soundness, zero-knowledge, succinctness, and witness-extractability. -/
public theorem isZkSnark_pullback {PP Stmt₁ Wit₁ Stmt₂ Wit₂ Proof : Type*}
    {P : SnarkProtocol PP Stmt₂ Wit₂ Proof}
    {R₁ : Stmt₁ → Wit₁ → Prop} {R₂ : Stmt₂ → Wit₂ → Prop}
    {proofSize : Proof → ℕ}
    {AdmP₁ : SnarkProverAdv PP Stmt₁ Proof → Prop}
    {AdmP₂ : SnarkProverAdv PP Stmt₂ Proof → Prop}
    {AdmD₁ : SnarkDistinguisher PP Stmt₁ Proof → Prop}
    {AdmD₂ : SnarkDistinguisher PP Stmt₂ Proof → Prop}
    (encStmt : Stmt₁ → Stmt₂) (encWit : Wit₁ → Wit₂) (decWit : Wit₂ → Option Wit₁)
    (hEnc : ∀ x w, R₁ x w → R₂ (encStmt x) (encWit w))
    (hDec : ∀ x wc, R₂ (encStmt x) wc → ∃ w, decWit wc = some w ∧ R₁ x w)
    (hAdmP : ∀ A, AdmP₁ A → AdmP₂ (mapProverAdv encStmt A))
    (hAdmD : ∀ D, AdmD₁ D → ∀ x, AdmD₂ (constDistinguisher D x))
    (hZK : IsZkSnark P R₂ proofSize AdmP₂ AdmD₂) :
    IsZkSnark (P.pullback encStmt encWit) R₁ proofSize AdmP₁ AdmD₁ := by
  classical
  have hComp : SnarkCompleteness (P.pullback encStmt encWit) R₁ := by
    intro x w hR
    exact hZK.completeness (encStmt x) (encWit w) (hEnc x w hR)
  have hZK' : SnarkZeroKnowledge (P.pullback encStmt encWit) R₁ AdmD₁ := by
    obtain ⟨sim, hSim⟩ := hZK.zero_knowledge
    refine ⟨fun lam x ↦ sim lam (encStmt x), fun D hD x w hR ↦ ?_⟩
    exact hSim (constDistinguisher D x) (hAdmD D hD x) (encStmt x) (encWit w) (hEnc x w hR)
  have hSucc : SnarkSuccinctness (P.pullback encStmt encWit) proofSize := by
    obtain ⟨bound, hPoly, hB⟩ := hZK.succinctness
    exact ⟨bound, hPoly, fun lam pp hpp x w pi hpi ↦ hB lam pp hpp (encStmt x) (encWit w) pi hpi⟩
  have hExt : SnarkWitnessExtractability (P.pullback encStmt encWit) R₁ AdmP₁ := by
    intro A hA
    obtain ⟨ext₂, hNeg⟩ := hZK.witness_extractability (mapProverAdv encStmt A) (hAdmP A hA)
    refine ⟨fun lam pp x pi ↦ (ext₂ lam pp (encStmt x) pi).map (fun mw ↦ mw.bind decWit), ?_⟩
    refine Cslib.Crypto.negligible_of_le hNeg fun lam ↦ ?_
    apply Cslib.Crypto.Game.succProbability_mono
    unfold extractFailureGame mapProverAdv
    apply Cslib.Probability.PMF.bind_apply_mono_on_support
    intro pp _
    rw [PMF.bind_map]
    apply Cslib.Probability.PMF.bind_apply_mono_on_support
    intro pair _
    dsimp only
    rw [PMF.bind_map]
    apply Cslib.Probability.PMF.bind_apply_mono_on_support
    intro mw _
    cases hV : P.verify pp (encStmt pair.1) pair.2 with
    | false => simp [SnarkProtocol.pullback, hV]
    | true =>
      cases mw with
      | none => simp [SnarkProtocol.pullback, hV]
      | some wc =>
        by_cases hR₂ : R₂ (encStmt pair.1) wc
        · obtain ⟨w, hw, hR₁⟩ := hDec pair.1 wc hR₂
          simp [SnarkProtocol.pullback, hw, hR₁, hV]
        · simp only [SnarkProtocol.pullback_verify, hV, hR₂, Bool.true_and,
            decide_true, not_false_eq_true, PMF.pure_apply_self]
          exact PMF.coe_le_one _ true
  exact ⟨hComp, hExt.soundness, hZK', hSucc, hExt⟩

/-- Pulling back simulation-extractability across an injective statement encoding `encStmt`
and a sound witness decoder `decWit` preserves simulation-extractability (`main.tex:134, 163`). -/
public theorem snarkSimulationExtractability_pullback
    {PP Stmt₁ Wit₁ Stmt₂ Wit₂ Proof : Type*}
    {P : SnarkProtocol PP Stmt₂ Wit₂ Proof}
    {R₁ : Stmt₁ → Wit₁ → Prop} {R₂ : Stmt₂ → Wit₂ → Prop}
    {simTranscript : ℕ → PP → PMF (List (Stmt₁ × Proof))}
    {AdmS₁ : SnarkSimProverAdv PP Stmt₁ Proof → Prop}
    {AdmS₂ : SnarkSimProverAdv PP Stmt₂ Proof → Prop}
    (encStmt : Stmt₁ → Stmt₂) (encWit : Wit₁ → Wit₂) (decWit : Wit₂ → Option Wit₁)
    (hInj : Function.Injective encStmt)
    (hDec : ∀ x wc, R₂ (encStmt x) wc → ∃ w, decWit wc = some w ∧ R₁ x w)
    (hAdmS : ∀ A, AdmS₁ A →
      ∃ A₂ : SnarkSimProverAdv PP Stmt₂ Proof, AdmS₂ A₂ ∧
        ∀ lam pp q, A₂ lam pp (q.map fun p ↦ (encStmt p.1, p.2)) =
          (A lam pp q).map fun p ↦ (encStmt p.1, p.2))
    (hSimExt : SnarkSimulationExtractability P R₂
      (fun lam pp ↦ (simTranscript lam pp).map (List.map fun p ↦ (encStmt p.1, p.2)))
      AdmS₂) :
    SnarkSimulationExtractability (P.pullback encStmt encWit) R₁ simTranscript AdmS₁ := by
  classical
  intro A hA
  obtain ⟨A₂, hA₂, hEq⟩ := hAdmS A hA
  obtain ⟨ext₂, hNeg⟩ := hSimExt A₂ hA₂
  refine ⟨fun lam pp q x pi ↦
    (ext₂ lam pp (q.map fun p ↦ (encStmt p.1, p.2)) (encStmt x) pi).map (fun mw ↦ mw.bind decWit),
    ?_⟩
  refine Cslib.Crypto.negligible_of_le hNeg fun lam ↦ ?_
  apply Cslib.Crypto.Game.succProbability_mono
  unfold simExtractFailureGame
  apply Cslib.Probability.PMF.bind_apply_mono_on_support
  intro pp _
  dsimp only
  rw [PMF.bind_map]
  apply Cslib.Probability.PMF.bind_apply_mono_on_support
  intro q _
  dsimp only [Function.comp_apply]
  rw [hEq lam pp q, PMF.bind_map]
  apply Cslib.Probability.PMF.bind_apply_mono_on_support
  intro pair _
  dsimp only [Function.comp_apply]
  rw [PMF.bind_map]
  apply Cslib.Probability.PMF.bind_apply_mono_on_support
  intro mw _
  have hmem : (encStmt pair.1, pair.2) ∈ q.map (fun p ↦ (encStmt p.1, p.2)) ↔ pair ∈ q := by
    constructor
    · intro h
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp h
      have h1 : p.1 = pair.1 := hInj (Prod.mk.inj hpeq).1
      have h2 : p.2 = pair.2 := (Prod.mk.inj hpeq).2
      have hpeq' : p = pair := Prod.ext h1 h2
      rwa [← hpeq']
    · intro h
      exact List.mem_map.mpr ⟨pair, h, rfl⟩
  cases hV : P.verify pp (encStmt pair.1) pair.2 with
  | false => simp [SnarkProtocol.pullback, hV]
  | true =>
    by_cases hQ : pair ∈ q
    · simp [SnarkProtocol.pullback, hQ, hV]
    · have hQ2 : (encStmt pair.1, pair.2) ∉ q.map (fun p ↦ (encStmt p.1, p.2)) :=
        fun h ↦ hQ (hmem.mp h)
      cases mw with
      | none => simp [SnarkProtocol.pullback, hQ, hQ2, hV]
      | some wc =>
        by_cases hR₂ : R₂ (encStmt pair.1) wc
        · obtain ⟨w, hw, hR₁⟩ := hDec pair.1 wc hR₂
          simp [SnarkProtocol.pullback, hw, hR₁, hV, hQ, hQ2]
        · simp only [SnarkProtocol.pullback_verify, hV, hQ, hQ2, hR₂, Bool.true_and,
            decide_true, not_false_eq_true, PMF.pure_apply_self]
          exact PMF.coe_le_one _ true

/-- Reference ideal zkSNARK protocol for any arithmetic-circuit relation `R` with constant-size
unit proofs, witnessing joint satisfiability of `IsZkSnark` under standard Lean axioms. -/
public noncomputable def idealReferenceSnark (p ppDim nPub nWit : ℕ)
    (R : (Fin nPub → ZMod p) → (Fin nWit → ZMod p) → Prop) :
    ArithSnarkProtocol p ppDim nPub nWit Unit where
  setup _ := PMF.pure (fun _ ↦ 0)
  prove _ _ _ := PMF.pure ()
  verify _ x _ := by
    classical
    exact decide (∃ w, R x w)

/-- `idealReferenceSnark` satisfies all five zkSNARK properties (`IsZkSnark`) with zero error
and proof size `1` against arbitrary provers and distinguishers. -/
public theorem isZkSnark_idealReferenceSnark (p ppDim nPub nWit : ℕ)
    (R : (Fin nPub → ZMod p) → (Fin nWit → ZMod p) → Prop) :
    IsZkSnark (idealReferenceSnark p ppDim nPub nWit R) R (fun _ ↦ 1)
      (fun _ ↦ True) (fun _ ↦ True) := by
  classical
  have hComp : SnarkCompleteness (idealReferenceSnark p ppDim nPub nWit R) R := by
    intro x w hR
    have hZero : (fun lam ↦ Cslib.Crypto.Game.failProbability
        (completenessGame (idealReferenceSnark p ppDim nPub nWit R) x w lam)) = fun _ ↦ 0 := by
      funext lam
      have hEx : ∃ w', R x w' := ⟨w, hR⟩
      simp [completenessGame, idealReferenceSnark, Cslib.Crypto.Game.failProbability, hEx]
    rw [hZero]
    exact Cslib.Crypto.negligible_zero
  have hExt : SnarkWitnessExtractability (idealReferenceSnark p ppDim nPub nWit R) R
      (fun _ ↦ True) := by
    intro A _
    refine ⟨fun _ _ x _ ↦ PMF.pure (if h : ∃ w, R x w then some h.choose else none), ?_⟩
    have hZero : (fun lam ↦ Cslib.Crypto.Game.succProbability
        (extractFailureGame (idealReferenceSnark p ppDim nPub nWit R) R A
          (fun _ _ x _ ↦ PMF.pure (if h : ∃ w, R x w then some h.choose else none)) lam)) =
        fun _ ↦ 0 := by
      funext lam
      have hBind : extractFailureGame (idealReferenceSnark p ppDim nPub nWit R) R A
          (fun _ _ x _ ↦ PMF.pure (if h : ∃ w, R x w then some h.choose else none)) lam =
          PMF.pure false := by
        unfold extractFailureGame
        simp only [idealReferenceSnark, PMF.pure_bind]
        trans ((A lam fun _ ↦ 0).bind fun _ ↦ PMF.pure false)
        · congr 1
          funext pair
          by_cases hEx : ∃ w, R pair.1 w
          · simp [hEx, hEx.choose_spec]
          · simp [hEx]
        · exact PMF.bind_const _ _
      rw [hBind]
      simp [Cslib.Crypto.Game.succProbability]
    rw [hZero]
    exact Cslib.Crypto.negligible_zero
  have hZK : SnarkZeroKnowledge (idealReferenceSnark p ppDim nPub nWit R) R (fun _ ↦ True) := by
    refine ⟨fun _ _ ↦ PMF.pure (fun _ ↦ 0, ()), fun D _ x w _ ↦ ?_⟩
    have hZero : (fun lam ↦ Cslib.Crypto.Game.advantage
        (zkRealGame (idealReferenceSnark p ppDim nPub nWit R) D x w lam)
        (zkSimGame (fun _ _ ↦ PMF.pure (fun _ ↦ 0, ())) D x lam)) = fun _ ↦ 0 := by
      funext lam
      simp [zkRealGame, zkSimGame, idealReferenceSnark]
    rw [hZero]
    exact Cslib.Crypto.negligible_zero
  have hSucc : SnarkSuccinctness (idealReferenceSnark p ppDim nPub nWit R) (fun _ ↦ 1) := by
    refine ⟨fun _ ↦ 1, ?_, fun _ _ _ _ _ _ _ ↦ le_rfl⟩
    refine ⟨0, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  exact ⟨hComp, hExt.soundness, hZK, hSucc, hExt⟩

end SecurityProperties

end Papers.arxiv_2102_04660
