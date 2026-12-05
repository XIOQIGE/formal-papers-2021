module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Salin, Dennis Fokin, "Mission
   Impossible: Securing Master Keys", arXiv:2107.00580, https://arxiv.org/abs/2107.00580.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Homomorphic.Basic
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Languages.Probabilistic.Vector

/-!
# Secure Multi-Party Computation and Homomorphic Encryption (`arXiv:2107.00580`, Section 4)

This module formalizes the mathematical definitions and results presented in Section 4
(`main.tex:385-412`) of Salin and Fokin (`arXiv:2107.00580`):

1. **SMPC via a Trusted Third Party `𝒯` (`main.tex:386-401`)**: Using `CslibFrontier`'s canonical
   `Cslib.Crypto.Protocols.MPC` framework, we model the `n`-party trusted-third-party protocol
   that collects private inputs `x₁, ..., xₙ`, announces `y = f(x₁, ..., xₙ)` to all parties,
   and discards all intermediate state, proving both *Correctness* and *Privacy*
   (`PerfectSemiHonestPrivate`), together with Yao's two-party millionaires' problem as a concrete
   witness.
2. **Homomorphic Encryption (`main.tex:403-412`)**: We formalize the homomorphism condition
   `∀ m₁ m₂ ∈ ℳ, E(m₁ ⊙_ℳ m₂) = E(m₁) ⊙_𝒞 E(m₂)` (`main.tex:409`), bridge it to Mathlib's
   `MulHom`/`AddHom`, prove encrypted evaluation followed by decryption for binary and `n`-party
   operations, recall arbitrary-circuit evaluation for fully homomorphic bit-encryption schemes
   via `Cslib.Crypto.Homomorphic.Scheme.Correct`, and give a nontrivial concrete multiplicative
   witness on `ZMod 7`.

## Main definitions

- `Papers.arxiv_2107_00580.ttpOracleSpec`, `Papers.arxiv_2107_00580.ttpSchedule`,
  `Papers.arxiv_2107_00580.ttpWorld`, `Papers.arxiv_2107_00580.ttpProtocol`,
  `Papers.arxiv_2107_00580.ttpSimulator`: canonical `CslibFrontier` MPC realization of the
  trusted third party `𝒯` (`main.tex:401`).
- `Papers.arxiv_2107_00580.IsHomomorphicEncryption`: exact homomorphism property
  `∀ m₁ m₂, E (opM m₁ m₂) = opC (E m₁) (E m₂)` (`main.tex:409`).
- `Papers.arxiv_2107_00580.IsFullyHomomorphic`: arbitrary-circuit correctness predicate on
  `Cslib.Crypto.Homomorphic.Scheme` (`main.tex:412`).

## Main results

- `Papers.arxiv_2107_00580.ttpProtocol_correct`: deterministic correctness (`y = f(x₁, ..., xₙ)`).
- `Papers.arxiv_2107_00580.ttpProtocol_perfectSemiHonestPrivate`: joint correctness and privacy
  for all static coalitions (`main.tex:394-401`).
- `Papers.arxiv_2107_00580.millionaires_ttp_secure`: concrete witness for Yao's millionaires'
  problem (`main.tex:386`).
- `Papers.arxiv_2107_00580.IsHomomorphicEncryption.decrypt_opC` and
  `Papers.arxiv_2107_00580.IsHomomorphicEncryption.decrypt_finset_prod`: decrypting homomorphic
  ciphertext evaluations recovers the plaintext computation (`main.tex:404, 409`).
- `Papers.arxiv_2107_00580.IsFullyHomomorphic.decrypt_evaluate_any_circuit`: arbitrary Boolean
  circuit evaluation under FHE (`main.tex:412`).
- `Papers.arxiv_2107_00580.rsaModSeven_homomorphic_witness`: concrete nontrivial multiplicative
  power-map witness on `ZMod 7` (prime modulus `7`, rather than a composite RSA semiprime).
-/

public section

namespace Papers.arxiv_2107_00580

open Cslib Cslib.Crypto.Protocols.MPC

section TrustedThirdPartyMPC

/-- Multi-party oracle specification representing a trusted third party `𝒯` that collects one
input `In i` from each party `i : Fin n` and returns a common output `Y` (`main.tex:391, 401`). -/
abbrev ttpOracleSpec (n : ℕ) (In : Fin n → Type) (Y : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := n
  Query _ i := In i
  Answer _ _ := Y

/-- Single-round communication schedule where all `n` parties simultaneously invoke `𝒯`
(`main.tex:401`). -/
abbrev ttpSchedule (n : ℕ) (In : Fin n → Type) (Y : Type) :
    Schedule n (ttpOracleSpec n In Y) :=
  [Round.oracle () (Function.Embedding.refl (Fin n))]

/-- The memoryless trusted-third-party world computing `y = f(x₁, ..., xₙ)` and announcing `y`
to every party (`main.tex:391, 401`). -/
def ttpWorld {n : ℕ} {In : Fin n → Type} {Y : Type}
    (f : ((i : Fin n) → In i) → Y) : MultiOracleWorld (ttpOracleSpec n In Y) :=
  fun _ q ↦ pure (fun _ ↦ f q)

/-- The `n`-party SMPC protocol mediated by the trusted third party `𝒯`: each party `P_i` sends
its private input `x_i` to `𝒯` and outputs the announced result `y` (`main.tex:401`). -/
def ttpProtocol (n : ℕ) (In : Fin n → Type) (Y : Type) :
    Protocol n (ttpOracleSpec n In Y) (ttpSchedule n In Y) In (fun _ ↦ Unit) (fun _ ↦ Y) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (fun _ st ↦ st.1)
      (Steps.done (fun i st ↦ st.2 i rfl))

/-- Ideal-world coalition simulator for `ttpProtocol`: for any coalition `I`, simulates every
corrupted party's view solely from its own input `xI i` and the announced output `yI i`
(`main.tex:395`). -/
def ttpSimulator (n : ℕ) (In : Fin n → Type) (Y : Type) (I : Finset (Fin n)) :
    CoalitionSimulator (ttpSchedule n In Y) In (fun _ ↦ Unit) (fun _ ↦ Y) I :=
  fun xI yI ↦ pure (fun i ↦ ⟨xI i, (), (fun _ _ ↦ yI i, ())⟩)

/-- Exact execution distribution of `ttpProtocol` in `ttpWorld f`: deterministic point mass at
the real views and the common output `fun _ ↦ f x`. -/
theorem ttpProtocol_evalWith {n : ℕ} {In : Fin n → Type} {Y : Type}
    (f : ((i : Fin n) → In i) → Y) (x : (i : Fin n) → In i) :
    (ttpProtocol n In Y).evalWith (ttpWorld f) x =
      PMF.pure
        (fun i : Fin n ↦ (⟨x i, (), (fun _ _ ↦ f x, ())⟩ :
          PartyView In (fun _ ↦ Unit) (ttpSchedule n In Y) i),
         fun _ : Fin n ↦ f x) := by
  rw [Protocol.evalWith_eq]
  have hcoins :
      ProbComp.eval (OracleComp.pi (ttpProtocol n In Y).sampleCoins) =
        PMF.pure (fun _ : Fin n ↦ ()) :=
    ProbComp.eval_pi_pure (fun _ : Fin n ↦ ())
  rw [hcoins, PMF.pure_bind]
  have hsteps :
      (ttpProtocol n In Y).steps.evalWith (ttpWorld f) (fun i ↦ (x i, ())) =
        PMF.pure
          (fun i : Fin n ↦
            ((Round.deliverOracle (spec := ttpOracleSpec n In Y) (op := ())
              (Function.Embedding.refl (Fin n)) (fun _ ↦ f x) i, ()) :
              (ttpSchedule n In Y).Received i)) := by
    have h₁ := Steps.evalWith_oracle (spec := ttpOracleSpec n In Y) (op := ())
      (parties := Function.Embedding.refl (Fin n))
      (query := fun s (st : In ((Function.Embedding.refl (Fin n)) s) × Unit) ↦ st.1)
      (next := Steps.done (fun i st ↦ st.2 i rfl))
      (ttpWorld f) (fun i ↦ (x i, ()))
    simp only [ttpWorld, ProbComp.eval_pure, PMF.pure_bind, Steps.evalWith_done,
      PMF.pure_map] at h₁
    exact h₁
  rw [hsteps, PMF.pure_map]
  rfl

/-- Condition 1 (*Correctness*, `main.tex:394`): every supported execution of `ttpProtocol` in
`ttpWorld f` produces the exact function value `y = f(x₁, ..., xₙ)` for every party. -/
theorem ttpProtocol_correct {n : ℕ} {In : Fin n → Type} {Y : Type}
    (f : ((i : Fin n) → In i) → Y) (x : (i : Fin n) → In i)
    {res : ((i : Fin n) → PartyView In (fun _ ↦ Unit) (ttpSchedule n In Y) i) ×
      ((i : Fin n) → Y)}
    (hres : res ∈ ((ttpProtocol n In Y).evalWith (ttpWorld f) x).support) :
    res.2 = fun _ ↦ f x := by
  rw [ttpProtocol_evalWith, PMF.support_pure, Set.mem_singleton_iff] at hres
  rw [hres]

/-- Conditions 1 & 2 (*Correctness* and *Privacy*, `main.tex:394-401`): `ttpProtocol` securely
computes `f` in `ttpWorld f` with perfect semi-honest privacy against every static coalition
`I : Finset (Fin n)` (`y` is the only new information released). -/
theorem ttpProtocol_perfectSemiHonestPrivate {n : ℕ} {In : Fin n → Type} {Y : Type}
    (f : ((i : Fin n) → In i) → Y) :
    PerfectSemiHonestPrivate (ttpProtocol n In Y) (ttpWorld f)
      (Functionality.ofDeterministic (fun x _ ↦ f x)) (ttpSimulator n In Y) := by
  refine perfectSemiHonestPrivate_of_deterministic (ttpProtocol n In Y) (ttpWorld f)
    (fun x _ ↦ f x) (ttpSimulator n In Y) ?_ ?_
  · intro I x
    rw [ttpProtocol_evalWith, PMF.pure_map]
    simp only [ttpSimulator, ProbComp.eval_pure]
    rfl
  · intro x r hr
    exact ttpProtocol_correct f x hr

/-- Concrete non-degenerate witness for Yao's two-party millionaires' problem (`main.tex:386`):
two parties hold private wealth inputs `x₀, x₁ : ℕ` and compute `decide (x₀ < x₁)` securely via
`ttpProtocol`, evaluating to `true` on `(100, 250)` and `false` on `(250, 100)`. -/
theorem millionaires_ttp_secure :
    let f : ((i : Fin 2) → ℕ) → Bool := fun x ↦ decide (x 0 < x 1)
    PerfectSemiHonestPrivate (ttpProtocol 2 (fun _ ↦ ℕ) Bool) (ttpWorld f)
      (Functionality.ofDeterministic (fun x _ ↦ f x))
      (ttpSimulator 2 (fun _ ↦ ℕ) Bool) ∧
      f (fun i ↦ if i = 0 then 100 else 250) = true ∧
      f (fun i ↦ if i = 0 then 250 else 100) = false := by
  refine ⟨ttpProtocol_perfectSemiHonestPrivate _, ?_, ?_⟩
  · decide
  · decide

end TrustedThirdPartyMPC

section HomomorphicEncryption

/-- Algebraic homomorphic encryption property (`main.tex:409`): an encryption map `E : M → C`
between plaintext space `M` (with operation `opM`) and ciphertext space `C` (with operation
`opC`) is homomorphic when `∀ m₁ m₂ ∈ M, E (opM m₁ m₂) = opC (E m₁) (E m₂)`. -/
def IsHomomorphicEncryption {M C : Type*}
    (opM : M → M → M) (opC : C → C → C) (E : M → C) : Prop :=
  ∀ m₁ m₂ : M, E (opM m₁ m₂) = opC (E m₁) (E m₂)

/-- A multiplicative homomorphic encryption map packages canonically as a Mathlib `MulHom`. -/
def IsHomomorphicEncryption.toMulHom {M C : Type*} [Mul M] [Mul C] {E : M → C}
    (hE : IsHomomorphicEncryption (· * ·) (· * ·) E) : M →ₙ* C where
  toFun := E
  map_mul' := hE

/-- Every Mathlib `MulHom` satisfies `IsHomomorphicEncryption` for multiplication. -/
theorem mulHom_isHomomorphicEncryption {M C : Type*} [Mul M] [Mul C] (E : M →ₙ* C) :
    IsHomomorphicEncryption (· * ·) (· * ·) E :=
  E.map_mul'

/-- An additive homomorphic encryption map packages canonically as a Mathlib `AddHom`. -/
def IsHomomorphicEncryption.toAddHom {M C : Type*} [Add M] [Add C] {E : M → C}
    (hE : IsHomomorphicEncryption (· + ·) (· + ·) E) : AddHom M C where
  toFun := E
  map_add' := hE

/-- Computing `opC` on ciphertexts without decryption and then applying a left-inverse decryption
map `D` recovers `opM` on the plaintexts (`main.tex:404, 409`). -/
theorem IsHomomorphicEncryption.decrypt_opC {M C : Type*}
    {opM : M → M → M} {opC : C → C → C} {E : M → C} {D : C → M}
    (hE : IsHomomorphicEncryption opM opC E) (hDE : ∀ m : M, D (E m) = m)
    (m₁ m₂ : M) :
    D (opC (E m₁) (E m₂)) = opM m₁ m₂ := by
  rw [← hE m₁ m₂, hDE]

/-- Homomorphic encryption commutes with arbitrary finite products over a commutative monoid
when `E 1 = 1` (`main.tex:404, 409`). -/
theorem IsHomomorphicEncryption.map_finset_prod {ι M C : Type*}
    [CommMonoid M] [CommMonoid C] {E : M → C}
    (hE : IsHomomorphicEncryption (· * ·) (· * ·) E) (h1 : E 1 = 1)
    (s : Finset ι) (m : ι → M) :
    E (∏ i ∈ s, m i) = ∏ i ∈ s, E (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h1
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hE, ih]

/-- Multi-party homomorphic evaluation followed by decryption: evaluating the product of
encrypted party inputs `E (m i)` and decrypting recovers `∏ i ∈ s, m i` (`main.tex:404`). -/
theorem IsHomomorphicEncryption.decrypt_finset_prod {ι M C : Type*}
    [CommMonoid M] [CommMonoid C] {E : M → C} {D : C → M}
    (hE : IsHomomorphicEncryption (· * ·) (· * ·) E) (h1 : E 1 = 1)
    (hDE : ∀ m : M, D (E m) = m) (s : Finset ι) (m : ι → M) :
    D (∏ i ∈ s, E (m i)) = ∏ i ∈ s, m i := by
  rw [← hE.map_finset_prod h1 s m, hDE]

/-- Fully homomorphic bit-encryption predicate on upstream `Cslib.Crypto.Homomorphic.Scheme`:
the scheme is correct and permits arbitrary Boolean circuits at every security parameter
(`main.tex:412`). -/
def IsFullyHomomorphic (E : Cslib.Crypto.Homomorphic.Scheme) : Prop :=
  E.Correct ∧ ∀ n C, E.permitted n C

/-- In any fully homomorphic `Cslib.Crypto.Homomorphic.Scheme`, homomorphic evaluation of any
Boolean circuit `C` on fresh encryptions decrypts to the plaintext circuit output
(`main.tex:412`). -/
theorem IsFullyHomomorphic.decrypt_evaluate_any_circuit
    {E : Cslib.Crypto.Homomorphic.Scheme} (hFHE : IsFullyHomomorphic E)
    (n : ℕ) (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (E.keyGen n)).support)
    (C : Σ m, Circuits.Circuit Circuits.Boolean.signature m 1)
    (bits : List Bool) (inputs : List (List Bool))
    (hlen : bits.length = C.1)
    (hfresh : E.FreshInputs n keys.1 bits inputs)
    (c : List Bool) (hc : c ∈ (ProbComp.eval (E.evaluate n keys.1 C inputs)).support) :
    E.decrypt n keys.2 c =
      C.2.eval Circuits.Boolean.interpretation (BitString.ofList C.1 bits) 0 :=
  hFHE.1.decrypt_evaluate n keys hkeys C (hFHE.2 n C) bits inputs hlen hfresh c hc

/-- Explicit bit-inversion `Cslib.Crypto.Homomorphic.Scheme` witnessing non-vacuity of the
correctness-only predicate `IsFullyHomomorphic` (semantic security / IND-CPA is an independent
obligation, as in `CslibFrontier.Crypto.Computational.Homomorphic.Basic`). -/
def bitFlipHomomorphicScheme : Cslib.Crypto.Homomorphic.Scheme where
  keyGen _ := pure ([true], [true])
  encrypt _ _ b := pure [!b]
  decrypt _ _ c := !(c.headD false)
  evaluate _ _ C inputs :=
    pure [!(C.2.eval Circuits.Boolean.interpretation
      (BitString.ofList C.1 (inputs.map (fun c ↦ !(c.headD false)))) 0)]
  permitted _ _ := True

private theorem map_not_headD_of_forall₂ {bits : List Bool} {inputs : List (List Bool)}
    (h : List.Forall₂ (fun b c ↦ c ∈ (ProbComp.eval (pure [!b] : ProbComp (List Bool))).support)
      bits inputs) :
    inputs.map (fun c ↦ !(c.headD false)) = bits := by
  induction h with
  | nil => rfl
  | @cons b c bs cs hbc _ ih =>
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hbc
    subst hbc
    simp only [List.map_cons, List.headD_cons, Bool.not_not, ih]

/-- Non-vacuity witness: `bitFlipHomomorphicScheme` satisfies `IsFullyHomomorphic`. -/
theorem bitFlipHomomorphicScheme_isFullyHomomorphic :
    IsFullyHomomorphic bitFlipHomomorphicScheme := by
  refine ⟨⟨?_, ?_⟩, fun _ _ ↦ trivial⟩
  · intro n keys _ b c hc
    simp only [bitFlipHomomorphicScheme, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hc ⊢
    subst hc
    simp
  · intro n keys _ C _ bits inputs _ hfresh c hc
    have hmap : inputs.map (fun c ↦ !(c.headD false)) = bits :=
      map_not_headD_of_forall₂ hfresh
    simp only [bitFlipHomomorphicScheme, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hc ⊢
    subst hc
    rw [hmap]
    simp only [List.headD_cons, Bool.not_not]

/-- Non-degenerate concrete multiplicative homomorphic encryption witness on `ℤ_7` (`E(m) = m⁵`,
`D(c) = c⁵`, using the prime modulus `7` as an RSA-style power map rather than a composite RSA
semiprime): `E` is nontrivial (`E(2) = 4 ≠ 2`), multiplicatively homomorphic, inverted by `D`
on every element of `ℤ_7`, and satisfies `D(E(2) · E(3)) = 2 · 3`. -/
theorem rsaModSeven_homomorphic_witness :
    let E : ZMod 7 → ZMod 7 := fun m ↦ m ^ 5
    let D : ZMod 7 → ZMod 7 := fun c ↦ c ^ 5
    IsHomomorphicEncryption (· * ·) (· * ·) E ∧
      (∀ m : ZMod 7, D (E m) = m) ∧
      E 2 ≠ 2 ∧
      D (E 2 * E 3) = 2 * 3 := by
  have hhom : IsHomomorphicEncryption (· * ·) (· * ·) (fun m : ZMod 7 ↦ m ^ 5) := by
    intro m₁ m₂
    exact mul_pow m₁ m₂ 5
  have hinv : ∀ m : ZMod 7, (m ^ 5) ^ 5 = m := by decide
  refine ⟨hhom, hinv, by decide, ?_⟩
  exact hhom.decrypt_opC (D := fun c : ZMod 7 ↦ c ^ 5) hinv 2 3

end HomomorphicEncryption

end Papers.arxiv_2107_00580
