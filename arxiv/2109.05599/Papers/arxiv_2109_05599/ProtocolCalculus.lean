module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioana Leustean, Bogdan Macovei, "DELP:
   Dynamic Epistemic Logic for Security Protocols", arXiv:2109.05599,
   https://arxiv.org/abs/2109.05599. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Basic

/-!
# Section 4 Lean Implementation of DELP (Language and Deductive System)

This module formalizes the Lean language and deductive system presented in Section 4.1 and
Section 4.2 (`main.tex:613-707`) of `arXiv:2109.05599`, ported faithfully to Lean 4 (`v4.36.0`)
with zero raw axioms, together with a 1-world semantic soundness theorem establishing consistency
and non-triviality of `ProtoProof`.

## Main definitions

- `Papers.arxiv_2109_05599.ProtoMessage`: inductive message syntax (`main.tex:623-629`).
- `Papers.arxiv_2109_05599.ProtoProgram`: inductive program syntax (`main.tex:633-638`).
- `Papers.arxiv_2109_05599.ProtoForm`: inductive formula syntax (`main.tex:642-650`).
- `Papers.arxiv_2109_05599.ProtoCtx`: formula contexts (`main.tex:686`).
- `Papers.arxiv_2109_05599.ProtoProof`: inductive proof system (`main.tex:691-706`, repairing
  the `progrdistr` typo `[α]ψ → [α]ψ` to `[α]φ → [α]ψ` and supplying the conjunction rules
  `andIntro`, `andLeft`, `andRight` used in Sections 4.3 and 5.2).
- `Papers.arxiv_2109_05599.honestyHypothesisForm` and
  `Papers.arxiv_2109_05599.symmetricKeyHypothesisForm`: the two symmetric-key deduction
  hypotheses of Observations 1 and 2 (`main.tex:673-682`).
- `Papers.arxiv_2109_05599.ProtoEval`: 1-world truth valuation for consistency and
  non-triviality proofs.

## Main results

- `Papers.arxiv_2109_05599.ProtoProof.mono`: weakening of `ProtoProof` contexts.
- `Papers.arxiv_2109_05599.protoProof_sound_eval`: soundness of `ProtoProof` with respect to
  decryption-closed 1-world valuations.
- `Papers.arxiv_2109_05599.protoProof_empty_consistent`: consistency of the empty context
  (`¬ ProtoProof σ ∅ .botm`).
-/

public section

namespace Papers.arxiv_2109_05599

/-- Protocol messages from Section 4.1 (`main.tex:623-629`). -/
inductive ProtoMessage (σ : ℕ) : Type where
  /-- Base message / agent / key / nonce symbol indexed by `Fin σ`. -/
  | null : Fin σ → ProtoMessage σ
  /-- Freshness nonce constructor `nonc`. -/
  | nonc : ProtoMessage σ → ProtoMessage σ
  /-- Shared key constructor `k.keys i j` (`key_k(i, j)`). -/
  | keys : ProtoMessage σ → ProtoMessage σ → ProtoMessage σ → ProtoMessage σ
  /-- Symmetric encryption constructor `{m}_k`. -/
  | encr : ProtoMessage σ → ProtoMessage σ → ProtoMessage σ
  /-- Symmetric decryption constructor. -/
  | decr : ProtoMessage σ → ProtoMessage σ → ProtoMessage σ
  /-- Message pairing / concatenation `m || n`. -/
  | tupl : ProtoMessage σ → ProtoMessage σ → ProtoMessage σ

/-- Protocol programs from Section 4.1 (`main.tex:633-638`). -/
inductive ProtoProgram (σ : ℕ) : Type where
  /-- Empty action `skip`. -/
  | skip : ProtoProgram σ
  /-- Sequential composition `secv`. -/
  | secv : ProtoProgram σ → ProtoProgram σ → ProtoProgram σ
  /-- Nondeterministic choice `reun`. -/
  | reun : ProtoProgram σ → ProtoProgram σ → ProtoProgram σ
  /-- Agent `i` sends (`send i`). -/
  | send : ProtoMessage σ → ProtoProgram σ
  /-- Agent `i` receives (`recv i`). -/
  | recv : ProtoMessage σ → ProtoProgram σ

/-- DELP formulas from Section 4.1 (`main.tex:642-650`). -/
inductive ProtoForm (σ : ℕ) : Type where
  /-- Atomic proposition `atom`. -/
  | atom : Fin σ → ProtoForm σ
  /-- Falsum `botm`. -/
  | botm : ProtoForm σ
  /-- Implication `impl`. -/
  | impl : ProtoForm σ → ProtoForm σ → ProtoForm σ
  /-- Epistemic knowledge `K i, φ`. -/
  | know : ProtoMessage σ → ProtoForm σ → ProtoForm σ
  /-- Dynamic box `[α]φ`. -/
  | prog : ProtoProgram σ → ProtoForm σ → ProtoForm σ
  /-- Message formula `@μ` (`ι μ`). -/
  | mesg : ProtoMessage σ → ProtoForm σ
  /-- Conjunction `p ∧ q`. -/
  | and : ProtoForm σ → ProtoForm σ → ProtoForm σ
  /-- Disjunction `p ∨ q`. -/
  | or : ProtoForm σ → ProtoForm σ → ProtoForm σ

/-- Formula context (theory) `Γ : Set (ProtoForm σ)` (`main.tex:686`). -/
abbrev ProtoCtx (σ : ℕ) : Type := Set (ProtoForm σ)

/-- **Observation 1 (`main.tex:673, 677-679`)**: Honesty hypothesis formula
`@\{m\}_k ∧ @key_k(i, j) → [send_i]@m ∨ [send_j]@m` for symmetric key protocols. -/
def honestyHypothesisForm {σ : ℕ} (m k i j : ProtoMessage σ) : ProtoForm σ :=
  .impl (.and (.mesg (.encr m k)) (.mesg (.keys k i j)))
    (.or (.prog (.send i) (.mesg m)) (.prog (.send j) (.mesg m)))

/-- **Observation 2 (`main.tex:674, 680-682`)**: Symmetric key hypothesis formula
`@key_k(i, j) → K_i @k ∨ K_j @k`. -/
def symmetricKeyHypothesisForm {σ : ℕ} (k i j : ProtoMessage σ) : ProtoForm σ :=
  .impl (.mesg (.keys k i j)) (.or (.know i (.mesg k)) (.know j (.mesg k)))

/-- Deductive system `ProtoProof σ Γ φ` from Section 4.2 (`main.tex:691-706`), including the
exact 14 constructors listed in the paper (with `progrdistr` corrected from the typographical
slip `[α]ψ → [α]ψ` to `[α]φ → [α]ψ`, matching `main.tex:487`) plus the standard conjunction rules
`andIntro`, `andLeft`, `andRight` used in Sections 4.3 and 5.2 (`main.tex:736-738, 755-756, 869`).
-/
inductive ProtoProof (σ : ℕ) : ProtoCtx σ → ProtoForm σ → Prop where
  /-- Context assumption rule (`main.tex:692`). -/
  | ax {Γ : ProtoCtx σ} {p : ProtoForm σ} (h : p ∈ Γ) : ProtoProof σ Γ p
  /-- Epistemic conjunction aggregation (`main.tex:693`). -/
  | kand {Γ : ProtoCtx σ} {i : ProtoMessage σ} {p q : ProtoForm σ} :
      ProtoProof σ Γ (.impl (.and (.know i p) (.know i q)) (.know i (.and p q)))
  /-- Epistemic truth axiom `K_i φ → φ` (`main.tex:694`). -/
  | ktruth {Γ : ProtoCtx σ} {i : ProtoMessage σ} {φ : ProtoForm σ} :
      ProtoProof σ Γ (.impl (.know i φ) φ)
  /-- Epistemic distribution axiom (`main.tex:695`). -/
  | kdist {Γ : ProtoCtx σ} {i : ProtoMessage σ} {φ ψ : ProtoForm σ} :
      ProtoProof σ Γ (.impl (.know i (.impl φ ψ)) (.impl (.know i φ) (.know i ψ)))
  /-- Dynamic distribution axiom (`main.tex:696`, correcting `[α]ψ → [α]ψ` to `[α]φ → [α]ψ`). -/
  | progrdistr {Γ : ProtoCtx σ} {α : ProtoProgram σ} {φ ψ : ProtoForm σ} :
      ProtoProof σ Γ (.impl (.prog α (.impl φ ψ)) (.impl (.prog α φ) (.prog α ψ)))
  /-- Dynamic truth axiom `[α]φ → φ` (`main.tex:697`). -/
  | pdtruth {Γ : ProtoCtx σ} {α : ProtoProgram σ} {φ : ProtoForm σ} :
      ProtoProof σ Γ (.impl (.prog α φ) φ)
  /-- Honesty rule for shared keys (`main.tex:698`). -/
  | honestyright {Γ : ProtoCtx σ} {m k i j : ProtoMessage σ} :
      ProtoProof σ Γ (.impl (.and (.mesg (k.keys i j)) (.mesg (m.encr k)))
        (.prog (.send j) (.mesg m)))
  /-- Receiving a message implies knowing it (`main.tex:699`). -/
  | knowreceive {Γ : ProtoCtx σ} {m i : ProtoMessage σ} :
      ProtoProof σ Γ (.impl (.prog (.recv i) (.mesg m)) (.know i (.mesg m)))
  /-- Sending a message implies knowing it (`main.tex:700`). -/
  | knowsend {Γ : ProtoCtx σ} {m i : ProtoMessage σ} :
      ProtoProof σ Γ (.impl (.prog (.send i) (.mesg m)) (.know i (.mesg m)))
  /-- Receiving a formula implies knowing it (`main.tex:701`). -/
  | knowreceivef {Γ : ProtoCtx σ} {i : ProtoMessage σ} {φ : ProtoForm σ} :
      ProtoProof σ Γ (.impl (.prog (.recv i) φ) (.know i φ))
  /-- Sending a formula implies knowing it (`main.tex:702`). -/
  | knowsendf {Γ : ProtoCtx σ} {i : ProtoMessage σ} {φ : ProtoForm σ} :
      ProtoProof σ Γ (.impl (.prog (.send i) φ) (.know i φ))
  /-- Modus Ponens (`main.tex:703`). -/
  | mp {Γ : ProtoCtx σ} {p q : ProtoForm σ}
      (hpq : ProtoProof σ Γ (.impl p q)) (hp : ProtoProof σ Γ p) : ProtoProof σ Γ q
  /-- Epistemic necessitation (`main.tex:704`). -/
  | kgen {Γ : ProtoCtx σ} {φ : ProtoForm σ} {i : ProtoMessage σ}
      (h : ProtoProof σ Γ φ) : ProtoProof σ Γ (.know i φ)
  /-- Dynamic generalization (`main.tex:705`). -/
  | pdgen {Γ : ProtoCtx σ} {φ : ProtoForm σ} {α : ProtoProgram σ}
      (h : ProtoProof σ Γ φ) : ProtoProof σ Γ (.prog α φ)
  /-- Conjunction introduction (invoked at `main.tex:736, 869, 886`). -/
  | andIntro {Γ : ProtoCtx σ} {p q : ProtoForm σ}
      (hp : ProtoProof σ Γ p) (hq : ProtoProof σ Γ q) : ProtoProof σ Γ (.and p q)
  /-- Left conjunction elimination (invoked at `main.tex:737, 755`). -/
  | andLeft {Γ : ProtoCtx σ} {p q : ProtoForm σ}
      (h : ProtoProof σ Γ (.and p q)) : ProtoProof σ Γ p
  /-- Right conjunction elimination (invoked at `main.tex:738, 756`). -/
  | andRight {Γ : ProtoCtx σ} {p q : ProtoForm σ}
      (h : ProtoProof σ Γ (.and p q)) : ProtoProof σ Γ q

/-- Monotonicity (weakening) of `ProtoProof` with respect to context inclusion. -/
theorem ProtoProof.mono {σ : ℕ} {Γ Δ : ProtoCtx σ} {φ : ProtoForm σ}
    (hsub : Γ ⊆ Δ) (h : ProtoProof σ Γ φ) : ProtoProof σ Δ φ := by
  induction h with
  | ax hm => exact .ax (hsub hm)
  | kand => exact .kand
  | ktruth => exact .ktruth
  | kdist => exact .kdist
  | progrdistr => exact .progrdistr
  | pdtruth => exact .pdtruth
  | honestyright => exact .honestyright
  | knowreceive => exact .knowreceive
  | knowsend => exact .knowsend
  | knowreceivef => exact .knowreceivef
  | knowsendf => exact .knowsendf
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | kgen _ ih => exact .kgen ih
  | pdgen _ ih => exact .pdgen ih
  | andIntro _ _ ih₁ ih₂ => exact .andIntro ih₁ ih₂
  | andLeft _ ih => exact .andLeft ih
  | andRight _ ih => exact .andRight ih

/-! ### 1-World Semantic Soundness and Consistency of `ProtoProof` -/

/-- A 1-world truth valuation for `ProtoForm σ`, assigning truth values to atomic propositions
and messages while interpreting `K_i` and `[α]` identically (`φ ↦ φ`). -/
@[ext]
structure ProtoEval (σ : ℕ) where
  /-- Truth predicate on atomic propositions `Fin σ`. -/
  atomVal : Fin σ → Prop
  /-- Set of messages holding in the 1-world model. -/
  msgVal : Set (ProtoMessage σ)
  /-- Decryption closure matching `honestyright`: if `key_k(i, j)` and `{m}_k` hold, then `m`
  holds. -/
  honesty_closed : ∀ m k i j, k.keys i j ∈ msgVal → m.encr k ∈ msgVal → m ∈ msgVal

/-- Evaluation of a `ProtoForm σ` under a 1-world valuation `ProtoEval σ`. -/
def ProtoEval.eval {σ : ℕ} (E : ProtoEval σ) : ProtoForm σ → Prop
  | .atom a => E.atomVal a
  | .botm => False
  | .impl p q => E.eval p → E.eval q
  | .know _ φ => E.eval φ
  | .prog _ φ => E.eval φ
  | .mesg m => m ∈ E.msgVal
  | .and p q => E.eval p ∧ E.eval q
  | .or p q => E.eval p ∨ E.eval q

/-- Evaluation of `atom` under `ProtoEval`. -/
@[simp]
theorem ProtoEval.eval_atom {σ : ℕ} (E : ProtoEval σ) (a : Fin σ) :
    E.eval (.atom a) ↔ E.atomVal a := by
  rfl

/-- Evaluation of `botm` under `ProtoEval`. -/
@[simp]
theorem ProtoEval.eval_botm {σ : ℕ} (E : ProtoEval σ) :
    E.eval .botm ↔ False := by
  rfl

/-- Evaluation of `impl` under `ProtoEval`. -/
theorem ProtoEval.eval_impl {σ : ℕ} (E : ProtoEval σ) (p q : ProtoForm σ) :
    E.eval (.impl p q) ↔ (E.eval p → E.eval q) := by
  rfl

/-- Evaluation of `know` under `ProtoEval`. -/
@[simp]
theorem ProtoEval.eval_know {σ : ℕ} (E : ProtoEval σ) (i : ProtoMessage σ) (φ : ProtoForm σ) :
    E.eval (.know i φ) ↔ E.eval φ := by
  rfl

/-- Evaluation of `prog` under `ProtoEval`. -/
@[simp]
theorem ProtoEval.eval_prog {σ : ℕ} (E : ProtoEval σ) (α : ProtoProgram σ) (φ : ProtoForm σ) :
    E.eval (.prog α φ) ↔ E.eval φ := by
  rfl

/-- Evaluation of `mesg` under `ProtoEval`. -/
@[simp]
theorem ProtoEval.eval_mesg {σ : ℕ} (E : ProtoEval σ) (m : ProtoMessage σ) :
    E.eval (.mesg m) ↔ m ∈ E.msgVal := by
  rfl

/-- Evaluation of `and` under `ProtoEval`. -/
theorem ProtoEval.eval_and {σ : ℕ} (E : ProtoEval σ) (p q : ProtoForm σ) :
    E.eval (.and p q) ↔ E.eval p ∧ E.eval q := by
  rfl

/-- Evaluation of `or` under `ProtoEval`. -/
theorem ProtoEval.eval_or {σ : ℕ} (E : ProtoEval σ) (p q : ProtoForm σ) :
    E.eval (.or p q) ↔ E.eval p ∨ E.eval q := by
  rfl

/-- Soundness of `ProtoProof` with respect to any decryption-closed 1-world valuation `E`
satisfying all premises in `Γ`. -/
theorem protoProof_sound_eval {σ : ℕ} (E : ProtoEval σ) {Γ : ProtoCtx σ}
    (hΓ : ∀ ψ ∈ Γ, E.eval ψ) {φ : ProtoForm σ} (h : ProtoProof σ Γ φ) : E.eval φ := by
  induction h with
  | ax hm => exact hΓ _ hm
  | kand => exact id
  | ktruth => exact id
  | kdist => exact id
  | progrdistr => exact id
  | pdtruth => exact id
  | @honestyright m k i j =>
    intro hpair
    exact E.honesty_closed m k i j hpair.1 hpair.2
  | knowreceive => exact id
  | knowsend => exact id
  | knowreceivef => exact id
  | knowsendf => exact id
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂
  | kgen _ ih => exact ih
  | pdgen _ ih => exact ih
  | andIntro _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | andLeft _ ih => exact ih.1
  | andRight _ ih => exact ih.2

/-- **Consistency (non-vacuity) of `ProtoProof`**: the falsum `botm` is not derivable from the
empty context. -/
theorem protoProof_empty_consistent (σ : ℕ) : ¬ ProtoProof σ ∅ .botm := by
  intro h
  let E : ProtoEval σ :=
    { atomVal := fun _ ↦ False
      msgVal := ∅
      honesty_closed := fun _ _ _ _ hk _ ↦ False.elim hk }
  exact protoProof_sound_eval E (fun _ hm ↦ False.elim hm) h

end Papers.arxiv_2109_05599
