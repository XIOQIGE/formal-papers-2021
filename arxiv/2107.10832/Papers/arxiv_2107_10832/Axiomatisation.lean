module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Singleton, "A Logic of Expertise",
   arXiv:2107.10832, https://arxiv.org/abs/2107.10832. Original paper copyright (c) 2021 Joseph
   Singleton, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10832.S5Connection

import Mathlib.Data.List.Nodup
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Tauto

/-!
# Axiomatisation, Soundness, and Derived Modal Principles

Formalizes the first half of Section 4 (`sec:axiomatisation`) of Joseph Singleton, *"A Logic of
Expertise"* (`arXiv:2107.10832`):
- the proof system `L` (Table 1, `tab:axiomatisation`) over `ℒ`,
- the `E`-free fragment `ℒ_{SA}` and its proof system `L_{SA}`,
- Kalmár completeness for propositional tautologies in both `L` and `L_{SA}`,
- Lemma 2 (validity of axioms `(K_S)` and `(5_S)` in all expertise frames),
- soundness of `L` and `L_{SA}` with respect to expertise frames (soundness half of Theorem 2),
- derived KT5 axioms and necessitation for the dual soundness operator `Ŝ = ¬S¬` in `L_{SA}`,
- the embedding `g : ℒ → ℒ_{SA}` and its semantic and syntactic equivalence with the identity.

## Main definitions

- `FormulaSA`: the `E`-free fragment `ℒ_{SA}` of `ℒ`.
- `ProvableL` and `ProvableLSA`: Hilbert-style derivability in `L` and `L_{SA}`.
- `includeSA` and `embedSA`: natural inclusion `ℒ_{SA} → ℒ` and embedding `g : ℒ → ℒ_{SA}`.

## Main results

- `lemma_valid_KS` and `lemma_valid_5S`: Lemma 2 (validity of `(K_S)` and `(5_S)`).
- `soundness_L` and `soundness_LSA`: soundness of `L` and `L_{SA}` over expertise frames.
- `provableLSA_K_dualSound`, `provableLSA_T_dualSound`, `provableLSA_5_dualSound`, and
  `provableLSA_nec_dualSound`: KT5 axioms and necessitation for `Ŝ` in `L_{SA}`.
- `semEquiv_embedSA` and `provableL_iff_embedSA`: `φ ≡ g(φ)` and `⊢_L φ ↔ g(φ)`.
-/

public section

namespace Papers.arxiv_2107_10832

universe u v w

/-! ### The `E`-Free Fragment `ℒ_{SA}` -/

/-- Formulas of the `E`-free fragment `ℒ_{SA}` of `ℒ`. -/
inductive FormulaSA (Atom : Type u) : Type u
  /-- Propositional variable `p`. -/
  | atom (p : Atom)
  /-- Negation `¬φ`. -/
  | neg (φ : FormulaSA Atom)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : FormulaSA Atom)
  /-- Soundness modality `S φ`. -/
  | sound (φ : FormulaSA Atom)
  /-- Universal modality `A φ`. -/
  | univ (φ : FormulaSA Atom)
  deriving DecidableEq

namespace FormulaSA

variable {Atom : Type u}

/-- Disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)` in `ℒ_{SA}`. -/
@[expose] def or (φ ψ : FormulaSA Atom) : FormulaSA Atom :=
  neg (and (neg φ) (neg ψ))

/-- Material implication `φ → ψ := ¬(φ ∧ ¬ψ)` in `ℒ_{SA}`. -/
@[expose] def imp (φ ψ : FormulaSA Atom) : FormulaSA Atom :=
  neg (and φ (neg ψ))

/-- Biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)` in `ℒ_{SA}`. -/
@[expose] def iff (φ ψ : FormulaSA Atom) : FormulaSA Atom :=
  and (imp φ ψ) (imp ψ φ)

/-- Dual soundness modality `Ŝ φ := ¬S¬φ` in `ℒ_{SA}`. -/
@[expose] def dualSound (φ : FormulaSA Atom) : FormulaSA Atom :=
  neg (sound (neg φ))

/-- Dual universal modality `Â φ := ¬A¬φ` in `ℒ_{SA}`. -/
@[expose] def dualUniv (φ : FormulaSA Atom) : FormulaSA Atom :=
  neg (univ (neg φ))

end FormulaSA

/-- Natural inclusion `ℒ_{SA} ↪ ℒ`. -/
def includeSA {Atom : Type u} : FormulaSA Atom → Formula Atom
  | .atom p => .atom p
  | .neg φ => .neg (includeSA φ)
  | .and φ ψ => .and (includeSA φ) (includeSA ψ)
  | .sound φ => .sound (includeSA φ)
  | .univ φ => .univ (includeSA φ)

/-- `includeSA` preserves `atom`. -/
@[simp]
theorem includeSA_atom {Atom : Type u} (p : Atom) :
    includeSA (FormulaSA.atom p) = .atom p := by
  rfl

/-- `includeSA` preserves `neg`. -/
@[simp]
theorem includeSA_neg {Atom : Type u} (φ : FormulaSA Atom) :
    includeSA (.neg φ) = .neg (includeSA φ) := by
  rfl

/-- `includeSA` preserves `and`. -/
@[simp]
theorem includeSA_and {Atom : Type u} (φ ψ : FormulaSA Atom) :
    includeSA (.and φ ψ) = .and (includeSA φ) (includeSA ψ) := by
  rfl

/-- `includeSA` preserves `sound`. -/
@[simp]
theorem includeSA_sound {Atom : Type u} (φ : FormulaSA Atom) :
    includeSA (.sound φ) = .sound (includeSA φ) := by
  rfl

/-- `includeSA` preserves `univ`. -/
@[simp]
theorem includeSA_univ {Atom : Type u} (φ : FormulaSA Atom) :
    includeSA (.univ φ) = .univ (includeSA φ) := by
  rfl

/-- `includeSA` preserves `imp`. -/
@[simp]
theorem includeSA_imp {Atom : Type u} (φ ψ : FormulaSA Atom) :
    includeSA (φ.imp ψ) = (includeSA φ).imp (includeSA ψ) := by
  rfl

/-- `includeSA` preserves `iff`. -/
@[simp]
theorem includeSA_iff {Atom : Type u} (φ ψ : FormulaSA Atom) :
    includeSA (φ.iff ψ) = (includeSA φ).iff (includeSA ψ) := by
  rfl

/-- Embedding `g : ℒ → ℒ_{SA}` eliminating `E` via `g(E φ) = A(S g(φ) → g(φ))` (Section 4). -/
def embedSA {Atom : Type u} : Formula Atom → FormulaSA Atom
  | .atom p => .atom p
  | .neg φ => .neg (embedSA φ)
  | .and φ ψ => .and (embedSA φ) (embedSA ψ)
  | .expert φ => .univ (FormulaSA.imp (.sound (embedSA φ)) (embedSA φ))
  | .sound φ => .sound (embedSA φ)
  | .univ φ => .univ (embedSA φ)

/-- `embedSA` on an atom. -/
@[simp]
theorem embedSA_atom {Atom : Type u} (p : Atom) :
    embedSA (Formula.atom p) = .atom p := by
  rfl

/-- `embedSA` on negation. -/
@[simp]
theorem embedSA_neg {Atom : Type u} (φ : Formula Atom) :
    embedSA (.neg φ) = .neg (embedSA φ) := by
  rfl

/-- `embedSA` on conjunction. -/
@[simp]
theorem embedSA_and {Atom : Type u} (φ ψ : Formula Atom) :
    embedSA (.and φ ψ) = .and (embedSA φ) (embedSA ψ) := by
  rfl

/-- `embedSA` on `E φ`. -/
@[simp]
theorem embedSA_expert {Atom : Type u} (φ : Formula Atom) :
    embedSA (.expert φ) = .univ (FormulaSA.imp (.sound (embedSA φ)) (embedSA φ)) := by
  rfl

/-- `embedSA` on `S φ`. -/
@[simp]
theorem embedSA_sound {Atom : Type u} (φ : Formula Atom) :
    embedSA (.sound φ) = .sound (embedSA φ) := by
  rfl

/-- `embedSA` on `A φ`. -/
@[simp]
theorem embedSA_univ {Atom : Type u} (φ : Formula Atom) :
    embedSA (.univ φ) = .univ (embedSA φ) := by
  rfl

namespace ExpertiseModel

variable {X : Type u} {Atom : Type v}

/-- Satisfaction of an `ℒ_{SA}` formula in an expertise model `M`. -/
def SatisfiesSA (M : ExpertiseModel X Atom) : X → FormulaSA Atom → Prop
  | x, .atom p => x ∈ M.val p
  | x, .neg φ => ¬ M.SatisfiesSA x φ
  | x, .and φ ψ => M.SatisfiesSA x φ ∧ M.SatisfiesSA x ψ
  | x, .sound φ => ∀ A ∈ M.frame, {y | M.SatisfiesSA y φ} ⊆ A → x ∈ A
  | _, .univ φ => ∀ y : X, M.SatisfiesSA y φ

/-- Truth set of an `ℒ_{SA}` formula in an expertise model `M`. -/
def truthSetSA (M : ExpertiseModel X Atom) (φ : FormulaSA Atom) : Set X :=
  {x | M.SatisfiesSA x φ}

/-- Membership in `truthSetSA`. -/
@[simp]
theorem mem_truthSetSA (M : ExpertiseModel X Atom) (x : X) (φ : FormulaSA Atom) :
    x ∈ M.truthSetSA φ ↔ M.SatisfiesSA x φ :=
  Iff.rfl

/-- Satisfaction of `atom` in `ℒ_{SA}`. -/
@[simp]
theorem satisfiesSA_atom (M : ExpertiseModel X Atom) (x : X) (p : Atom) :
    M.SatisfiesSA x (.atom p) ↔ x ∈ M.val p :=
  Iff.rfl

/-- Satisfaction of `neg` in `ℒ_{SA}`. -/
@[simp]
theorem satisfiesSA_neg (M : ExpertiseModel X Atom) (x : X) (φ : FormulaSA Atom) :
    M.SatisfiesSA x (.neg φ) ↔ ¬ M.SatisfiesSA x φ :=
  Iff.rfl

/-- Satisfaction of `and` in `ℒ_{SA}`. -/
@[simp]
theorem satisfiesSA_and (M : ExpertiseModel X Atom) (x : X) (φ ψ : FormulaSA Atom) :
    M.SatisfiesSA x (.and φ ψ) ↔ M.SatisfiesSA x φ ∧ M.SatisfiesSA x ψ :=
  Iff.rfl

/-- Satisfaction of `sound` in `ℒ_{SA}`. -/
@[simp]
theorem satisfiesSA_sound (M : ExpertiseModel X Atom) (x : X) (φ : FormulaSA Atom) :
    M.SatisfiesSA x (.sound φ) ↔ ∀ A ∈ M.frame, M.truthSetSA φ ⊆ A → x ∈ A :=
  Iff.rfl

/-- Satisfaction of `univ` in `ℒ_{SA}`. -/
@[simp]
theorem satisfiesSA_univ (M : ExpertiseModel X Atom) (x : X) (φ : FormulaSA Atom) :
    M.SatisfiesSA x (.univ φ) ↔ ∀ y : X, M.SatisfiesSA y φ :=
  Iff.rfl

/-- Satisfaction of `imp` in `ℒ_{SA}`. -/
@[simp]
theorem satisfiesSA_imp (M : ExpertiseModel X Atom) (x : X) (φ ψ : FormulaSA Atom) :
    M.SatisfiesSA x (φ.imp ψ) ↔ (M.SatisfiesSA x φ → M.SatisfiesSA x ψ) := by
  change ¬ (M.SatisfiesSA x φ ∧ ¬ M.SatisfiesSA x ψ) ↔ _
  tauto

/-- Satisfaction of `iff` in `ℒ_{SA}`. -/
@[simp]
theorem satisfiesSA_iff (M : ExpertiseModel X Atom) (x : X) (φ ψ : FormulaSA Atom) :
    M.SatisfiesSA x (φ.iff ψ) ↔ (M.SatisfiesSA x φ ↔ M.SatisfiesSA x ψ) := by
  simp only [FormulaSA.iff, satisfiesSA_and, satisfiesSA_imp]
  tauto

/-- Satisfaction in `ℒ_{SA}` agrees with satisfaction of the included formula in `ℒ`. -/
theorem satisfiesSA_iff_includeSA (M : ExpertiseModel X Atom) (x : X) (φ : FormulaSA Atom) :
    M.SatisfiesSA x φ ↔ M.Satisfies x (includeSA φ) := by
  induction φ generalizing x with
  | atom p => simp
  | neg φ ih => simp [ih x]
  | and φ ψ ihφ ihψ => simp [ihφ x, ihψ x]
  | sound φ ih =>
    simp only [satisfiesSA_sound, includeSA_sound, satisfies_sound]
    have hEq : M.truthSetSA φ = M.truthSet (includeSA φ) := by
      ext y
      simp only [mem_truthSetSA, mem_truthSet]
      exact ih y
    rw [hEq]
  | univ φ ih =>
    simp only [satisfiesSA_univ, includeSA_univ, satisfies_univ]
    exact forall_congr' (fun y ↦ ih y)

/-- Model validity for `ℒ_{SA}`. -/
def ValidSA (M : ExpertiseModel X Atom) (φ : FormulaSA Atom) : Prop :=
  ∀ x : X, M.SatisfiesSA x φ

/-- Characterization of `ExpertiseModel.ValidSA`. -/
theorem validSA_iff (M : ExpertiseModel X Atom) (φ : FormulaSA Atom) :
    M.ValidSA φ ↔ ∀ x : X, M.SatisfiesSA x φ :=
  Iff.rfl

end ExpertiseModel

/-- Global validity for `ℒ_{SA}` with respect to expertise frames. -/
def ValidSA {Atom : Type u} (φ : FormulaSA Atom) : Prop :=
  ∀ (X : Type u) (M : ExpertiseModel X Atom), M.ValidSA φ

/-- Characterization of `ValidSA`. -/
theorem validSA_iff {Atom : Type u} (φ : FormulaSA Atom) :
    ValidSA φ ↔ ∀ (X : Type u) (M : ExpertiseModel X Atom) (x : X), M.SatisfiesSA x φ :=
  Iff.rfl

/-- `M, x ⊨ φ ↔ M, x ⊨_{SA} g(φ)` for every expertise model `M` and `φ ∈ ℒ`. -/
theorem satisfies_iff_embedSA {X : Type u} {Atom : Type v} (M : ExpertiseModel X Atom)
    (x : X) (φ : Formula Atom) :
    M.Satisfies x φ ↔ M.SatisfiesSA x (embedSA φ) := by
  induction φ generalizing x with
  | atom p => simp
  | neg φ ih => simp [ih x]
  | and φ ψ ihφ ihψ => simp [ihφ x, ihψ x]
  | expert φ ih =>
    rw [satisfies_expert_iff_univ_sound_imp, embedSA_expert]
    simp only [ExpertiseModel.satisfies_univ, ExpertiseModel.satisfies_imp,
      ExpertiseModel.satisfies_sound, ExpertiseModel.satisfiesSA_univ,
      ExpertiseModel.satisfiesSA_imp, ExpertiseModel.satisfiesSA_sound]
    have hEq : M.truthSet φ = M.truthSetSA (embedSA φ) := by
      ext y
      simp only [ExpertiseModel.mem_truthSet, ExpertiseModel.mem_truthSetSA]
      exact ih y
    rw [hEq]
    exact forall_congr' (fun y ↦ imp_congr_right (fun _ ↦ ih y))
  | sound φ ih =>
    simp only [ExpertiseModel.satisfies_sound, embedSA_sound, ExpertiseModel.satisfiesSA_sound]
    have hEq : M.truthSet φ = M.truthSetSA (embedSA φ) := by
      ext y
      simp only [ExpertiseModel.mem_truthSet, ExpertiseModel.mem_truthSetSA]
      exact ih y
    rw [hEq]
  | univ φ ih =>
    simp only [ExpertiseModel.satisfies_univ, embedSA_univ, ExpertiseModel.satisfiesSA_univ]
    exact forall_congr' (fun y ↦ ih y)

/-- Semantic equivalence `φ ≡ g(φ)` (Section 4). -/
theorem semEquiv_embedSA {Atom : Type u} (φ : Formula Atom) :
    SemEquiv φ (includeSA (embedSA φ)) := by
  rw [semEquiv_iff]
  intro X M x
  exact (satisfies_iff_embedSA M x φ).trans (M.satisfiesSA_iff_includeSA x (embedSA φ))

/-! ### Proof Systems `L` (Table 1) and `L_{SA}` -/

/-- Hilbert-style derivability `⊢_L φ` in the logic `L` of expertise (Table 1,
`tab:axiomatisation`). -/
inductive ProvableL {Atom : Type u} : Formula Atom → Prop
  /-- Propositional axiom `K`: `φ → (ψ → φ)`. -/
  | propK (φ ψ : Formula Atom) : ProvableL (φ.imp (ψ.imp φ))
  /-- Propositional axiom `S`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | propS (φ ψ χ : Formula Atom) :
      ProvableL ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Propositional contraposition: `(¬φ → ¬ψ) → (ψ → φ)`. -/
  | propContra (φ ψ : Formula Atom) :
      ProvableL (((Formula.neg φ).imp (.neg ψ)).imp (ψ.imp φ))
  /-- Conjunction elimination (left): `(φ ∧ ψ) → φ`. -/
  | propAndL (φ ψ : Formula Atom) : ProvableL ((φ.and ψ).imp φ)
  /-- Conjunction elimination (right): `(φ ∧ ψ) → ψ`. -/
  | propAndR (φ ψ : Formula Atom) : ProvableL ((φ.and ψ).imp ψ)
  /-- Conjunction introduction: `φ → (ψ → (φ ∧ ψ))`. -/
  | propAndI (φ ψ : Formula Atom) : ProvableL (φ.imp (ψ.imp (φ.and ψ)))
  /-- Axiom `(K_S)`: `(S φ ∧ ¬S ψ) → S(φ ∧ ¬ψ)`. -/
  | axKS (φ ψ : Formula Atom) :
      ProvableL (((Formula.sound φ).and (.neg (.sound ψ))).imp (.sound (φ.and (.neg ψ))))
  /-- Axiom `(T_S)`: `φ → S φ`. -/
  | axTS (φ : Formula Atom) : ProvableL (φ.imp (.sound φ))
  /-- Axiom `(5_S)`: `S¬S φ → ¬S φ`. -/
  | ax5S (φ : Formula Atom) :
      ProvableL ((Formula.sound (.neg (.sound φ))).imp (.neg (.sound φ)))
  /-- Axiom `(K_A)`: `A(φ → ψ) → (A φ → A ψ)`. -/
  | axKA (φ ψ : Formula Atom) :
      ProvableL ((Formula.univ (φ.imp ψ)).imp ((Formula.univ φ).imp (.univ ψ)))
  /-- Axiom `(T_A)`: `A φ → φ`. -/
  | axTA (φ : Formula Atom) : ProvableL ((Formula.univ φ).imp φ)
  /-- Axiom `(5_A)`: `¬A φ → A¬A φ`. -/
  | ax5A (φ : Formula Atom) :
      ProvableL ((Formula.neg (.univ φ)).imp (.univ (.neg (.univ φ))))
  /-- Axiom `(ES)`: `E φ ↔ A(S φ → φ)`. -/
  | axES (φ : Formula Atom) :
      ProvableL ((Formula.expert φ).iff (.univ ((Formula.sound φ).imp φ)))
  /-- Axiom `(Inc)`: `A φ → ¬S¬φ`. -/
  | axInc (φ : Formula Atom) :
      ProvableL ((Formula.univ φ).imp (.neg (.sound (.neg φ))))
  /-- Modus Ponens `(MP)`: from `φ → ψ` and `φ` infer `ψ`. -/
  | mp {φ ψ : Formula Atom} : ProvableL (φ.imp ψ) → ProvableL φ → ProvableL ψ
  /-- Necessitation `(Nec_A)`: from `φ` infer `A φ`. -/
  | necA {φ : Formula Atom} : ProvableL φ → ProvableL (.univ φ)
  /-- Congruence `(R_S)`: from `φ ↔ ψ` infer `S φ ↔ S ψ`. -/
  | regS {φ ψ : Formula Atom} :
      ProvableL (φ.iff ψ) → ProvableL ((Formula.sound φ).iff (.sound ψ))

/-- Hilbert-style derivability `⊢_{L_{SA}} φ` in the `E`-free fragment logic `L_{SA}`
(Table 1 omitting the `(ES)` schema). -/
inductive ProvableLSA {Atom : Type u} : FormulaSA Atom → Prop
  /-- Propositional axiom `K`: `φ → (ψ → φ)`. -/
  | propK (φ ψ : FormulaSA Atom) : ProvableLSA (φ.imp (ψ.imp φ))
  /-- Propositional axiom `S`: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | propS (φ ψ χ : FormulaSA Atom) :
      ProvableLSA ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Propositional contraposition: `(¬φ → ¬ψ) → (ψ → φ)`. -/
  | propContra (φ ψ : FormulaSA Atom) :
      ProvableLSA (((FormulaSA.neg φ).imp (.neg ψ)).imp (ψ.imp φ))
  /-- Conjunction elimination (left): `(φ ∧ ψ) → φ`. -/
  | propAndL (φ ψ : FormulaSA Atom) : ProvableLSA ((φ.and ψ).imp φ)
  /-- Conjunction elimination (right): `(φ ∧ ψ) → ψ`. -/
  | propAndR (φ ψ : FormulaSA Atom) : ProvableLSA ((φ.and ψ).imp ψ)
  /-- Conjunction introduction: `φ → (ψ → (φ ∧ ψ))`. -/
  | propAndI (φ ψ : FormulaSA Atom) : ProvableLSA (φ.imp (ψ.imp (φ.and ψ)))
  /-- Axiom `(K_S)`: `(S φ ∧ ¬S ψ) → S(φ ∧ ¬ψ)`. -/
  | axKS (φ ψ : FormulaSA Atom) :
      ProvableLSA (((FormulaSA.sound φ).and (.neg (.sound ψ))).imp (.sound (φ.and (.neg ψ))))
  /-- Axiom `(T_S)`: `φ → S φ`. -/
  | axTS (φ : FormulaSA Atom) : ProvableLSA (φ.imp (.sound φ))
  /-- Axiom `(5_S)`: `S¬S φ → ¬S φ`. -/
  | ax5S (φ : FormulaSA Atom) :
      ProvableLSA ((FormulaSA.sound (.neg (.sound φ))).imp (.neg (.sound φ)))
  /-- Axiom `(K_A)`: `A(φ → ψ) → (A φ → A ψ)`. -/
  | axKA (φ ψ : FormulaSA Atom) :
      ProvableLSA ((FormulaSA.univ (φ.imp ψ)).imp ((FormulaSA.univ φ).imp (.univ ψ)))
  /-- Axiom `(T_A)`: `A φ → φ`. -/
  | axTA (φ : FormulaSA Atom) : ProvableLSA ((FormulaSA.univ φ).imp φ)
  /-- Axiom `(5_A)`: `¬A φ → A¬A φ`. -/
  | ax5A (φ : FormulaSA Atom) :
      ProvableLSA ((FormulaSA.neg (.univ φ)).imp (.univ (.neg (.univ φ))))
  /-- Axiom `(Inc)`: `A φ → ¬S¬φ`. -/
  | axInc (φ : FormulaSA Atom) :
      ProvableLSA ((FormulaSA.univ φ).imp (.neg (.sound (.neg φ))))
  /-- Modus Ponens `(MP)`: from `φ → ψ` and `φ` infer `ψ`. -/
  | mp {φ ψ : FormulaSA Atom} : ProvableLSA (φ.imp ψ) → ProvableLSA φ → ProvableLSA ψ
  /-- Necessitation `(Nec_A)`: from `φ` infer `A φ`. -/
  | necA {φ : FormulaSA Atom} : ProvableLSA φ → ProvableLSA (.univ φ)
  /-- Congruence `(R_S)`: from `φ ↔ ψ` infer `S φ ↔ S ψ`. -/
  | regS {φ ψ : FormulaSA Atom} :
      ProvableLSA (φ.iff ψ) → ProvableLSA ((FormulaSA.sound φ).iff (.sound ψ))

/-- `L` conservatively extends `L_{SA}`: every `L_{SA}`-theorem is an `L`-theorem under
`includeSA`. -/
theorem provableL_of_provableLSA {Atom : Type u} {φ : FormulaSA Atom} (h : ProvableLSA φ) :
    ProvableL (includeSA φ) := by
  induction h with
  | propK φ ψ => exact ProvableL.propK (includeSA φ) (includeSA ψ)
  | propS φ ψ χ => exact ProvableL.propS (includeSA φ) (includeSA ψ) (includeSA χ)
  | propContra φ ψ => exact ProvableL.propContra (includeSA φ) (includeSA ψ)
  | propAndL φ ψ => exact ProvableL.propAndL (includeSA φ) (includeSA ψ)
  | propAndR φ ψ => exact ProvableL.propAndR (includeSA φ) (includeSA ψ)
  | propAndI φ ψ => exact ProvableL.propAndI (includeSA φ) (includeSA ψ)
  | axKS φ ψ => exact ProvableL.axKS (includeSA φ) (includeSA ψ)
  | axTS φ => exact ProvableL.axTS (includeSA φ)
  | ax5S φ => exact ProvableL.ax5S (includeSA φ)
  | axKA φ ψ => exact ProvableL.axKA (includeSA φ) (includeSA ψ)
  | axTA φ => exact ProvableL.axTA (includeSA φ)
  | ax5A φ => exact ProvableL.ax5A (includeSA φ)
  | axInc φ => exact ProvableL.axInc (includeSA φ)
  | mp _ _ ih₁ ih₂ => exact ProvableL.mp ih₁ ih₂
  | necA _ ih => exact ProvableL.necA ih
  | regS _ ih => exact ProvableL.regS ih

/-! ### Shared Propositional Calculus & Kalmár Completeness -/

private structure PropHilbert (F : Type u) where
  neg : F → F
  and : F → F → F
  imp : F → F → F
  imp_eq : ∀ φ ψ, imp φ ψ = neg (and φ (neg ψ))
  prov : Set F
  propK : ∀ φ ψ, imp φ (imp ψ φ) ∈ prov
  propS : ∀ φ ψ χ, imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)) ∈ prov
  propContra : ∀ φ ψ, imp (imp (neg φ) (neg ψ)) (imp ψ φ) ∈ prov
  propAndL : ∀ φ ψ, imp (and φ ψ) φ ∈ prov
  propAndR : ∀ φ ψ, imp (and φ ψ) ψ ∈ prov
  propAndI : ∀ φ ψ, imp φ (imp ψ (and φ ψ)) ∈ prov
  mp : ∀ {φ ψ}, imp φ ψ ∈ prov → φ ∈ prov → ψ ∈ prov

namespace PropHilbert

private theorem imp_refl {F : Type u} (H : PropHilbert F) (φ : F) : H.imp φ φ ∈ H.prov :=
  H.mp (H.mp (H.propS φ (H.imp φ φ) φ) (H.propK φ (H.imp φ φ))) (H.propK φ φ)

private theorem imp_trans {F : Type u} (H : PropHilbert F) {φ ψ χ : F}
    (h₁ : H.imp φ ψ ∈ H.prov) (h₂ : H.imp ψ χ ∈ H.prov) :
    H.imp φ χ ∈ H.prov :=
  H.mp (H.mp (H.propS φ ψ χ) (H.mp (H.propK (H.imp ψ χ) φ) h₂)) h₁

private theorem imp_contract {F : Type u} (H : PropHilbert F) {φ ψ : F}
    (h : H.imp φ (H.imp φ ψ) ∈ H.prov) :
    H.imp φ ψ ∈ H.prov :=
  H.mp (H.mp (H.propS φ φ ψ) h) (H.imp_refl φ)

private theorem imp_swap {F : Type u} (H : PropHilbert F) {φ ψ χ : F}
    (h : H.imp φ (H.imp ψ χ) ∈ H.prov) :
    H.imp ψ (H.imp φ χ) ∈ H.prov :=
  H.mp (H.mp (H.propS ψ (H.imp φ ψ) (H.imp φ χ))
    (H.mp (H.propK (H.imp (H.imp φ ψ) (H.imp φ χ)) ψ)
      (H.mp (H.propS φ ψ χ) h))) (H.propK ψ φ)

private theorem efq {F : Type u} (H : PropHilbert F) (φ ψ : F) :
    H.imp (H.neg φ) (H.imp φ ψ) ∈ H.prov :=
  H.imp_trans (H.propK (H.neg φ) (H.neg ψ)) (H.propContra ψ φ)

private theorem dne {F : Type u} (H : PropHilbert F) (φ : F) :
    H.imp (H.neg (H.neg φ)) φ ∈ H.prov :=
  H.imp_contract (H.imp_trans (H.efq (H.neg φ) (H.neg (H.neg (H.neg φ))))
    (H.propContra φ (H.neg (H.neg φ))))

private theorem dni {F : Type u} (H : PropHilbert F) (φ : F) :
    H.imp φ (H.neg (H.neg φ)) ∈ H.prov :=
  H.mp (H.propContra (H.neg (H.neg φ)) φ) (H.dne (H.neg φ))

private theorem contra_pos {F : Type u} (H : PropHilbert F) {φ ψ : F}
    (h : H.imp φ ψ ∈ H.prov) :
    H.imp (H.neg ψ) (H.neg φ) ∈ H.prov :=
  H.mp (H.propContra (H.neg φ) (H.neg ψ)) (H.imp_trans (H.dne φ) (H.imp_trans h (H.dni ψ)))

private theorem neg_imp_self {F : Type u} (H : PropHilbert F) (φ : F) :
    H.imp (H.imp (H.neg φ) φ) φ ∈ H.prov := by
  have h1 : H.imp (H.imp (H.neg φ) φ) (H.imp (H.neg φ) (H.neg (H.imp (H.neg φ) φ))) ∈ H.prov :=
    H.mp (H.propS (H.neg φ) φ (H.neg (H.imp (H.neg φ) φ)))
      (H.efq φ (H.neg (H.imp (H.neg φ) φ)))
  have h2 := H.imp_trans h1 (H.propContra φ (H.imp (H.neg φ) φ))
  exact H.imp_contract h2

private theorem by_cases_imp {F : Type u} (H : PropHilbert F) {α φ : F}
    (h₁ : H.imp α φ ∈ H.prov) (h₂ : H.imp (H.neg α) φ ∈ H.prov) : φ ∈ H.prov :=
  H.mp (H.neg_imp_self φ) (H.imp_trans (H.contra_pos h₁) h₂)

private def impList {F : Type u} (H : PropHilbert F) (Γ : List F) (φ : F) : F :=
  Γ.foldr H.imp φ

private theorem impList_weaken {F : Type u} (H : PropHilbert F) (Γ : List F) {φ : F}
    (h : φ ∈ H.prov) : H.impList Γ φ ∈ H.prov := by
  induction Γ with
  | nil => exact h
  | cons a Γ ih => exact H.mp (H.propK _ a) ih

private theorem impList_mp {F : Type u} (H : PropHilbert F) (Γ : List F) {φ ψ : F}
    (h₁ : H.impList Γ (H.imp φ ψ) ∈ H.prov) (h₂ : H.impList Γ φ ∈ H.prov) :
    H.impList Γ ψ ∈ H.prov := by
  induction Γ with
  | nil => exact H.mp h₁ h₂
  | cons a Γ ih =>
    have hS : H.imp (H.impList Γ (H.imp φ ψ))
        (H.imp (H.impList Γ φ) (H.impList Γ ψ)) ∈ H.prov := by
      clear h₁ h₂ ih
      induction Γ with
      | nil => exact H.imp_refl _
      | cons b Γ' ih' =>
        have hstep := H.mp (H.propK _ b) ih'
        have hdist : H.imp (H.imp b (H.impList Γ' (H.imp φ ψ)))
            (H.imp b (H.imp (H.impList Γ' φ) (H.impList Γ' ψ))) ∈ H.prov :=
          H.mp (H.propS b _ _) hstep
        exact H.imp_trans hdist (H.propS b _ _)
    exact H.mp (H.mp (H.propS a _ _) (H.imp_trans h₁ hS)) h₂

private theorem impList_mem {F : Type u} (H : PropHilbert F) {Γ : List F} {a : F}
    (ha : a ∈ Γ) : H.impList Γ a ∈ H.prov := by
  induction Γ with
  | nil => cases ha
  | cons b Γ ih =>
    rcases List.mem_cons.mp ha with rfl | hmem
    · change H.imp a (H.impList Γ a) ∈ H.prov
      clear ih ha
      induction Γ with
      | nil => exact H.imp_refl a
      | cons c Γ' ih' => exact H.imp_swap (H.mp (H.propK _ c) ih')
    · exact H.mp (H.propK _ b) (ih hmem)

private def signed {F : Type u} (H : PropHilbert F) (v : F → Bool) (a : F) : F :=
  if v a then a else H.neg a

private theorem kalmar_elim {F : Type u} (H : PropHilbert F) (L : List F) (hnd : L.Nodup)
    (φ : F) (h : ∀ v : F → Bool, H.impList (L.map (H.signed v)) φ ∈ H.prov) :
    φ ∈ H.prov := by
  classical
  induction L with
  | nil => exact h (fun _ ↦ true)
  | cons a L ih =>
    rcases List.nodup_cons.mp hnd with ⟨haNotMem, hndL⟩
    apply ih hndL
    intro v
    have hMapT : L.map (H.signed (Function.update v a true)) = L.map (H.signed v) := by
      apply List.map_congr_left
      intro b hb
      have hba : b ≠ a := fun hEq ↦ haNotMem (hEq ▸ hb)
      simp [signed, Function.update, hba]
    have hMapF : L.map (H.signed (Function.update v a false)) = L.map (H.signed v) := by
      apply List.map_congr_left
      intro b hb
      have hba : b ≠ a := fun hEq ↦ haNotMem (hEq ▸ hb)
      simp [signed, Function.update, hba]
    have hT : H.imp a (H.impList (L.map (H.signed v)) φ) ∈ H.prov := by
      have ht := h (Function.update v a true)
      simp only [List.map_cons, signed, Function.update_self, ↓reduceIte, hMapT] at ht
      exact ht
    have hF : H.imp (H.neg a) (H.impList (L.map (H.signed v)) φ) ∈ H.prov := by
      have hf := h (Function.update v a false)
      simp only [List.map_cons, signed, Function.update_self, Bool.false_eq_true, ↓reduceIte,
        hMapF] at hf
      exact hf
    exact H.by_cases_imp hT hF

end PropHilbert

/-! ### Propositional Tautologies and Kalmár Completeness for `ℒ` and `ℒ_{SA}` -/

/-- Boolean propositional evaluation of a formula in `ℒ`, treating modal subformulas as
propositional atoms. -/
def Formula.evalProp {Atom : Type u} (v : Formula Atom → Bool) : Formula Atom → Bool
  | .atom p => v (.atom p)
  | .neg φ => !(Formula.evalProp v φ)
  | .and φ ψ => Formula.evalProp v φ && Formula.evalProp v ψ
  | .expert φ => v (.expert φ)
  | .sound φ => v (.sound φ)
  | .univ φ => v (.univ φ)

/-- A formula in `ℒ` is a classical propositional tautology if it evaluates to `true` under
every Boolean valuation treating modal subformulas as propositional atoms. -/
def Formula.IsPropTaut {Atom : Type u} (φ : Formula Atom) : Prop :=
  ∀ v : Formula Atom → Bool, φ.evalProp v = true

/-- Characterization of `Formula.IsPropTaut`. -/
theorem Formula.isPropTaut_iff {Atom : Type u} (φ : Formula Atom) :
    φ.IsPropTaut ↔ ∀ v : Formula Atom → Bool, φ.evalProp v = true :=
  Iff.rfl

private def Formula.propAtoms {Atom : Type u} : Formula Atom → List (Formula Atom)
  | .neg φ => φ.propAtoms
  | .and φ ψ => φ.propAtoms ++ ψ.propAtoms
  | φ => [φ]

private def propHilbertL (Atom : Type u) : PropHilbert (Formula Atom) where
  neg := Formula.neg
  and := Formula.and
  imp := Formula.imp
  imp_eq _ _ := rfl
  prov := {φ | ProvableL φ}
  propK := ProvableL.propK
  propS := ProvableL.propS
  propContra := ProvableL.propContra
  propAndL := ProvableL.propAndL
  propAndR := ProvableL.propAndR
  propAndI := ProvableL.propAndI
  mp := ProvableL.mp

private theorem kalmar_eval_L {Atom : Type u} (v : Formula Atom → Bool) (L : List (Formula Atom))
    (φ : Formula Atom) (hL : ∀ a ∈ φ.propAtoms, a ∈ L) :
    (propHilbertL Atom).impList (L.map ((propHilbertL Atom).signed v))
        (if φ.evalProp v then φ else .neg φ) ∈ (propHilbertL Atom).prov := by
  set H := propHilbertL Atom
  induction φ with
  | atom p =>
    have hmem : Formula.atom p ∈ L := hL _ (by simp [Formula.propAtoms])
    have hsm : H.signed v (.atom p) ∈ L.map (H.signed v) := List.mem_map_of_mem hmem
    exact H.impList_mem hsm
  | expert φ =>
    have hmem : Formula.expert φ ∈ L := hL _ (by simp [Formula.propAtoms])
    have hsm : H.signed v (.expert φ) ∈ L.map (H.signed v) := List.mem_map_of_mem hmem
    exact H.impList_mem hsm
  | sound φ =>
    have hmem : Formula.sound φ ∈ L := hL _ (by simp [Formula.propAtoms])
    have hsm : H.signed v (.sound φ) ∈ L.map (H.signed v) := List.mem_map_of_mem hmem
    exact H.impList_mem hsm
  | univ φ =>
    have hmem : Formula.univ φ ∈ L := hL _ (by simp [Formula.propAtoms])
    have hsm : H.signed v (.univ φ) ∈ L.map (H.signed v) := List.mem_map_of_mem hmem
    exact H.impList_mem hsm
  | neg φ ih =>
    have hih := ih hL
    cases hb : φ.evalProp v
    · simp only [Formula.evalProp, hb, Bool.not_false, ↓reduceIte]
      simpa [hb] using hih
    · simp only [Formula.evalProp, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [hb, ↓reduceIte] at hih
      exact H.impList_mp _ (H.impList_weaken _ (H.dni φ)) hih
  | and φ ψ ihφ ihψ =>
    have hφ := ihφ (fun a ha ↦ hL a (List.mem_append_left _ ha))
    have hψ := ihψ (fun a ha ↦ hL a (List.mem_append_right _ ha))
    cases hbφ : φ.evalProp v <;> cases hbψ : ψ.evalProp v
    · simp only [Formula.evalProp, hbφ, hbψ, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      simp only [hbφ, Bool.false_eq_true, ↓reduceIte] at hφ
      exact H.impList_mp _ (H.impList_weaken _ (H.contra_pos (H.propAndL φ ψ))) hφ
    · simp only [Formula.evalProp, hbφ, hbψ, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simp only [hbφ, Bool.false_eq_true, ↓reduceIte] at hφ
      exact H.impList_mp _ (H.impList_weaken _ (H.contra_pos (H.propAndL φ ψ))) hφ
    · simp only [Formula.evalProp, hbφ, hbψ, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      simp only [hbψ, Bool.false_eq_true, ↓reduceIte] at hψ
      exact H.impList_mp _ (H.impList_weaken _ (H.contra_pos (H.propAndR φ ψ))) hψ
    · simp only [Formula.evalProp, hbφ, hbψ, Bool.and_self, ↓reduceIte]
      simp only [hbφ, ↓reduceIte] at hφ
      simp only [hbψ, ↓reduceIte] at hψ
      exact H.impList_mp _ (H.impList_mp _ (H.impList_weaken _ (H.propAndI φ ψ)) hφ) hψ

/-- Every classical propositional tautology in `ℒ` is provable in `L` (Kalmár completeness). -/
theorem provableL_of_isPropTaut {Atom : Type u} {φ : Formula Atom} (h : φ.IsPropTaut) :
    ProvableL φ := by
  classical
  refine (propHilbertL Atom).kalmar_elim φ.propAtoms.dedup (List.nodup_dedup _) φ ?_
  intro v
  have hv := kalmar_eval_L v φ.propAtoms.dedup φ (fun a ha ↦ List.mem_dedup.mpr ha)
  simpa [h v] using hv

/-- Boolean propositional evaluation of a formula in `ℒ_{SA}`, treating modal subformulas as
propositional atoms. -/
def FormulaSA.evalProp {Atom : Type u} (v : FormulaSA Atom → Bool) : FormulaSA Atom → Bool
  | .atom p => v (.atom p)
  | .neg φ => !(FormulaSA.evalProp v φ)
  | .and φ ψ => FormulaSA.evalProp v φ && FormulaSA.evalProp v ψ
  | .sound φ => v (.sound φ)
  | .univ φ => v (.univ φ)

/-- A formula in `ℒ_{SA}` is a classical propositional tautology if it evaluates to `true` under
every Boolean valuation treating modal subformulas as propositional atoms. -/
def FormulaSA.IsPropTaut {Atom : Type u} (φ : FormulaSA Atom) : Prop :=
  ∀ v : FormulaSA Atom → Bool, φ.evalProp v = true

/-- Characterization of `FormulaSA.IsPropTaut`. -/
theorem FormulaSA.isPropTaut_iff {Atom : Type u} (φ : FormulaSA Atom) :
    φ.IsPropTaut ↔ ∀ v : FormulaSA Atom → Bool, φ.evalProp v = true :=
  Iff.rfl

private def FormulaSA.propAtoms {Atom : Type u} : FormulaSA Atom → List (FormulaSA Atom)
  | .neg φ => φ.propAtoms
  | .and φ ψ => φ.propAtoms ++ ψ.propAtoms
  | φ => [φ]

private def propHilbertLSA (Atom : Type u) : PropHilbert (FormulaSA Atom) where
  neg := FormulaSA.neg
  and := FormulaSA.and
  imp := FormulaSA.imp
  imp_eq _ _ := rfl
  prov := {φ | ProvableLSA φ}
  propK := ProvableLSA.propK
  propS := ProvableLSA.propS
  propContra := ProvableLSA.propContra
  propAndL := ProvableLSA.propAndL
  propAndR := ProvableLSA.propAndR
  propAndI := ProvableLSA.propAndI
  mp := ProvableLSA.mp

private theorem kalmar_eval_LSA {Atom : Type u} (v : FormulaSA Atom → Bool)
    (L : List (FormulaSA Atom)) (φ : FormulaSA Atom) (hL : ∀ a ∈ φ.propAtoms, a ∈ L) :
    (propHilbertLSA Atom).impList (L.map ((propHilbertLSA Atom).signed v))
        (if φ.evalProp v then φ else .neg φ) ∈ (propHilbertLSA Atom).prov := by
  set H := propHilbertLSA Atom
  induction φ with
  | atom p =>
    have hmem : FormulaSA.atom p ∈ L := hL _ (by simp [FormulaSA.propAtoms])
    have hsm : H.signed v (.atom p) ∈ L.map (H.signed v) := List.mem_map_of_mem hmem
    exact H.impList_mem hsm
  | sound φ =>
    have hmem : FormulaSA.sound φ ∈ L := hL _ (by simp [FormulaSA.propAtoms])
    have hsm : H.signed v (.sound φ) ∈ L.map (H.signed v) := List.mem_map_of_mem hmem
    exact H.impList_mem hsm
  | univ φ =>
    have hmem : FormulaSA.univ φ ∈ L := hL _ (by simp [FormulaSA.propAtoms])
    have hsm : H.signed v (.univ φ) ∈ L.map (H.signed v) := List.mem_map_of_mem hmem
    exact H.impList_mem hsm
  | neg φ ih =>
    have hih := ih hL
    cases hb : φ.evalProp v
    · simp only [FormulaSA.evalProp, hb, Bool.not_false, ↓reduceIte]
      simpa [hb] using hih
    · simp only [FormulaSA.evalProp, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [hb, ↓reduceIte] at hih
      exact H.impList_mp _ (H.impList_weaken _ (H.dni φ)) hih
  | and φ ψ ihφ ihψ =>
    have hφ := ihφ (fun a ha ↦ hL a (List.mem_append_left _ ha))
    have hψ := ihψ (fun a ha ↦ hL a (List.mem_append_right _ ha))
    cases hbφ : φ.evalProp v <;> cases hbψ : ψ.evalProp v
    · simp only [FormulaSA.evalProp, hbφ, hbψ, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      simp only [hbφ, Bool.false_eq_true, ↓reduceIte] at hφ
      exact H.impList_mp _ (H.impList_weaken _ (H.contra_pos (H.propAndL φ ψ))) hφ
    · simp only [FormulaSA.evalProp, hbφ, hbψ, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simp only [hbφ, Bool.false_eq_true, ↓reduceIte] at hφ
      exact H.impList_mp _ (H.impList_weaken _ (H.contra_pos (H.propAndL φ ψ))) hφ
    · simp only [FormulaSA.evalProp, hbφ, hbψ, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      simp only [hbψ, Bool.false_eq_true, ↓reduceIte] at hψ
      exact H.impList_mp _ (H.impList_weaken _ (H.contra_pos (H.propAndR φ ψ))) hψ
    · simp only [FormulaSA.evalProp, hbφ, hbψ, Bool.and_self, ↓reduceIte]
      simp only [hbφ, ↓reduceIte] at hφ
      simp only [hbψ, ↓reduceIte] at hψ
      exact H.impList_mp _ (H.impList_mp _ (H.impList_weaken _ (H.propAndI φ ψ)) hφ) hψ

/-- Every classical propositional tautology in `ℒ_{SA}` is provable in `L_{SA}` (Kalmár
completeness). -/
theorem provableLSA_of_isPropTaut {Atom : Type u} {φ : FormulaSA Atom} (h : φ.IsPropTaut) :
    ProvableLSA φ := by
  classical
  refine (propHilbertLSA Atom).kalmar_elim φ.propAtoms.dedup (List.nodup_dedup _) φ ?_
  intro v
  have hv := kalmar_eval_LSA v φ.propAtoms.dedup φ (fun a ha ↦ List.mem_dedup.mpr ha)
  simpa [h v] using hv

/-- Convenience wrapper for proving `ProvableLSA φ` directly from propositional evaluation. -/
theorem provableLSA_of_evalProp {Atom : Type u} {φ : FormulaSA Atom}
    (h : ∀ v : FormulaSA Atom → Bool, φ.evalProp v = true) : ProvableLSA φ :=
  provableLSA_of_isPropTaut h

/-- `Formula.evalProp` on `neg`. -/
@[simp]
theorem Formula.evalProp_neg {Atom : Type u} (v : Formula Atom → Bool) (φ : Formula Atom) :
    (Formula.neg φ).evalProp v = !(φ.evalProp v) := by
  rfl

/-- `Formula.evalProp` on `and`. -/
@[simp]
theorem Formula.evalProp_and {Atom : Type u} (v : Formula Atom → Bool) (φ ψ : Formula Atom) :
    (φ.and ψ).evalProp v = (φ.evalProp v && ψ.evalProp v) := by
  rfl

/-- `Formula.evalProp` on `imp`. -/
@[simp]
theorem Formula.evalProp_imp {Atom : Type u} (v : Formula Atom → Bool) (φ ψ : Formula Atom) :
    (φ.imp ψ).evalProp v = (!(φ.evalProp v) || ψ.evalProp v) := by
  change (!(φ.evalProp v && !(ψ.evalProp v))) = _
  cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl

/-- `Formula.evalProp` on `iff`. -/
@[simp]
theorem Formula.evalProp_iff {Atom : Type u} (v : Formula Atom → Bool) (φ ψ : Formula Atom) :
    (φ.iff ψ).evalProp v = (φ.evalProp v == ψ.evalProp v) := by
  change ((!(φ.evalProp v && !(ψ.evalProp v))) && (!(ψ.evalProp v && !(φ.evalProp v)))) = _
  cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl

/-- `FormulaSA.evalProp` on `neg`. -/
@[simp]
theorem FormulaSA.evalProp_neg {Atom : Type u} (v : FormulaSA Atom → Bool) (φ : FormulaSA Atom) :
    (FormulaSA.neg φ).evalProp v = !(φ.evalProp v) := by
  rfl

/-- `FormulaSA.evalProp` on `and`. -/
@[simp]
theorem FormulaSA.evalProp_and {Atom : Type u} (v : FormulaSA Atom → Bool)
    (φ ψ : FormulaSA Atom) :
    (φ.and ψ).evalProp v = (φ.evalProp v && ψ.evalProp v) := by
  rfl

/-- `FormulaSA.evalProp` on `imp`. -/
@[simp]
theorem FormulaSA.evalProp_imp {Atom : Type u} (v : FormulaSA Atom → Bool)
    (φ ψ : FormulaSA Atom) :
    (φ.imp ψ).evalProp v = (!(φ.evalProp v) || ψ.evalProp v) := by
  change (!(φ.evalProp v && !(ψ.evalProp v))) = _
  cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl

/-- `FormulaSA.evalProp` on `iff`. -/
@[simp]
theorem FormulaSA.evalProp_iff {Atom : Type u} (v : FormulaSA Atom → Bool)
    (φ ψ : FormulaSA Atom) :
    (φ.iff ψ).evalProp v = (φ.evalProp v == ψ.evalProp v) := by
  change ((!(φ.evalProp v && !(ψ.evalProp v))) && (!(ψ.evalProp v && !(φ.evalProp v)))) = _
  cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl

/-! ### Lemma 2 & Soundness of `L` and `L_{SA}` -/

/-- Lemma 2 (part 1): Axiom `(K_S)` (`(S φ ∧ ¬S ψ) → S(φ ∧ ¬ψ)`) is valid in every expertise
model (following the direct proof in Section 4). -/
theorem model_valid_KS {X : Type u} {Atom : Type v} (M : ExpertiseModel X Atom)
    (φ ψ : Formula Atom) :
    M.Valid (((Formula.sound φ).and (.neg (.sound ψ))).imp (.sound (φ.and (.neg ψ)))) := by
  rw [ExpertiseModel.valid_iff]
  intro x
  simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_and,
    ExpertiseModel.satisfies_neg, ExpertiseModel.satisfies_sound, ExpertiseModel.truthSet_and,
    ExpertiseModel.truthSet_neg]
  rintro ⟨hSφ, hNotSψ⟩ A hAP hsub
  push Not at hNotSψ
  rcases hNotSψ with ⟨B, hBP, hψB, hxNotB⟩
  have hφAB : M.truthSet φ ⊆ A ∪ B := by
    intro y hy
    classical
    by_cases hyψ : y ∈ M.truthSet ψ
    · exact Or.inr (hψB hyψ)
    · exact Or.inl (hsub ⟨hy, hyψ⟩)
  have hxAB : x ∈ A ∪ B := hSφ (A ∪ B) (M.frame.union_mem hAP hBP) hφAB
  exact hxAB.resolve_right hxNotB

/-- Lemma 2 (part 1, global form): Axiom `(K_S)` is valid in all expertise frames. -/
theorem lemma_valid_KS {Atom : Type u} (φ ψ : Formula Atom) :
    Valid (((Formula.sound φ).and (.neg (.sound ψ))).imp (.sound (φ.and (.neg ψ)))) := by
  rw [valid_iff]
  intro _ M x
  exact (ExpertiseModel.valid_iff M _).mp (model_valid_KS M φ ψ) x

/-- Lemma 2 (part 2): Axiom `(5_S)` (`S¬S φ → ¬S φ`) is valid in every expertise model
(following the direct proof in Section 4). -/
theorem model_valid_5S {X : Type u} {Atom : Type v} (M : ExpertiseModel X Atom)
    (φ : Formula Atom) :
    M.Valid ((Formula.sound (.neg (.sound φ))).imp (.neg (.sound φ))) := by
  rw [ExpertiseModel.valid_iff]
  intro x
  simp only [ExpertiseModel.satisfies_imp]
  intro hS
  have hEq : M.truthSet (.neg (.sound φ)) =
      ⋃₀ {C : Set X | ∃ B ∈ M.frame, M.truthSet φ ⊆ B ∧ C = Bᶜ} := by
    ext y
    simp only [ExpertiseModel.mem_truthSet, ExpertiseModel.satisfies_neg,
      ExpertiseModel.satisfies_sound, Set.mem_sUnion, Set.mem_ofPred_eq, not_forall]
    constructor
    · rintro ⟨B, hBP, hsub, hyB⟩
      exact ⟨Bᶜ, ⟨B, hBP, hsub, rfl⟩, hyB⟩
    · rintro ⟨_, ⟨B, hBP, hsub, rfl⟩, hyB⟩
      exact ⟨B, hBP, hsub, hyB⟩
  have hMem : M.truthSet (.neg (.sound φ)) ∈ M.frame := by
    rw [hEq]
    apply M.frame.sUnion_mem
    rintro _ ⟨B, hBP, _, rfl⟩
    exact M.frame.compl_mem hBP
  rw [ExpertiseModel.satisfies_sound] at hS
  exact (M.mem_truthSet x _).mp (hS _ hMem Set.Subset.rfl)

/-- Lemma 2 (part 2, global form): Axiom `(5_S)` is valid in all expertise frames. -/
theorem lemma_valid_5S {Atom : Type u} (φ : Formula Atom) :
    Valid ((Formula.sound (.neg (.sound φ))).imp (.neg (.sound φ))) := by
  rw [valid_iff]
  intro _ M x
  exact (ExpertiseModel.valid_iff M _).mp (model_valid_5S M φ) x

/-- Soundness of `L` with respect to every expertise model (in any state-space universe `w`). -/
theorem soundness_L_model {Atom : Type u} {φ : Formula Atom} (h : ProvableL φ)
    {X : Type w} (M : ExpertiseModel X Atom) : M.Valid φ := by
  induction h with
  | propK φ ψ =>
    rw [ExpertiseModel.valid_iff]
    intro x
    simp only [ExpertiseModel.satisfies_imp]
    intro hφ _
    exact hφ
  | propS φ ψ χ =>
    rw [ExpertiseModel.valid_iff]
    intro x
    simp only [ExpertiseModel.satisfies_imp]
    tauto
  | propContra φ ψ =>
    rw [ExpertiseModel.valid_iff]
    intro x
    simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_neg]
    tauto
  | propAndL φ ψ =>
    rw [ExpertiseModel.valid_iff]
    intro x
    simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_and]
    tauto
  | propAndR φ ψ =>
    rw [ExpertiseModel.valid_iff]
    intro x
    simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_and]
    tauto
  | propAndI φ ψ =>
    rw [ExpertiseModel.valid_iff]
    intro x
    simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_and]
    tauto
  | axKS φ ψ => exact model_valid_KS M φ ψ
  | axTS φ =>
    rw [ExpertiseModel.valid_iff]
    intro x
    simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_sound]
    intro hx A _ hsub
    exact hsub ((M.mem_truthSet x φ).mpr hx)
  | ax5S φ => exact model_valid_5S M φ
  | axKA φ ψ =>
    rw [ExpertiseModel.valid_iff]
    intro x
    simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_univ]
    intro h1 h2 y
    exact h1 y (h2 y)
  | axTA φ =>
    rw [ExpertiseModel.valid_iff]
    intro x
    simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_univ]
    intro h
    exact h x
  | ax5A φ =>
    rw [ExpertiseModel.valid_iff]
    intro x
    simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_neg,
      ExpertiseModel.satisfies_univ]
    intro h _
    exact h
  | axES φ =>
    rw [ExpertiseModel.valid_iff]
    intro x
    rw [ExpertiseModel.satisfies_iff]
    exact satisfies_expert_iff_univ_sound_imp M x φ
  | axInc φ =>
    rw [ExpertiseModel.valid_iff]
    intro x
    simp only [ExpertiseModel.satisfies_imp, ExpertiseModel.satisfies_univ,
      ExpertiseModel.satisfies_neg, ExpertiseModel.satisfies_sound]
    intro hA hS
    have hSub : M.truthSet (.neg φ) ⊆ ∅ := by
      intro y hy
      exact (ExpertiseModel.satisfies_neg M y φ).mp ((M.mem_truthSet y (.neg φ)).mp hy) (hA y)
    exact hS ∅ M.frame.empty_mem hSub
  | mp _ _ ih₁ ih₂ =>
    rw [ExpertiseModel.valid_iff] at ih₁ ih₂ ⊢
    intro x
    have h1 := ih₁ x
    rw [ExpertiseModel.satisfies_imp] at h1
    exact h1 (ih₂ x)
  | necA _ ih =>
    rw [ExpertiseModel.valid_iff] at ih ⊢
    intro _
    rw [ExpertiseModel.satisfies_univ]
    exact ih
  | regS _ ih =>
    have hEq : M.truthSet _ = M.truthSet _ := (M.valid_iff_iff_truthSet_eq _ _).mp ih
    rw [ExpertiseModel.valid_iff]
    intro x
    simp [hEq]

/-- Soundness half of Theorem 2 (`thm:axiomatisation`): every `L`-theorem is valid in all
expertise frames. -/
theorem soundness_L {Atom : Type u} {φ : Formula Atom} (h : ProvableL φ) : Valid φ := by
  rw [valid_iff]
  intro _ M x
  exact (ExpertiseModel.valid_iff M φ).mp (soundness_L_model h M) x

/-- Soundness of `L_{SA}` with respect to all expertise models. -/
theorem soundness_LSA_model {Atom : Type u} {φ : FormulaSA Atom} (h : ProvableLSA φ)
    {X : Type w} (M : ExpertiseModel X Atom) : M.ValidSA φ := by
  intro x
  rw [M.satisfiesSA_iff_includeSA]
  exact (ExpertiseModel.valid_iff M _).mp (soundness_L_model (provableL_of_provableLSA h) M) x

/-- Soundness of `L_{SA}` with respect to all expertise frames. -/
theorem soundness_LSA {Atom : Type u} {φ : FormulaSA Atom} (h : ProvableLSA φ) : ValidSA φ :=
  fun _ M ↦ soundness_LSA_model h M

/-! ### Derived KT5 Axioms and Necessitation for `Ŝ = ¬S¬` in `L_{SA}` -/

/-- Necessitation rule for `Ŝ` in `L_{SA}` (from `(Nec_A)` and `(Inc)`). -/
theorem provableLSA_nec_dualSound {Atom : Type u} {φ : FormulaSA Atom} (h : ProvableLSA φ) :
    ProvableLSA (.dualSound φ) :=
  ProvableLSA.mp (ProvableLSA.axInc φ) (ProvableLSA.necA h)

/-- Axiom `T` for `Ŝ` in `L_{SA}`: `⊢_{L_{SA}} Ŝ φ → φ`. -/
theorem provableLSA_T_dualSound {Atom : Type u} (φ : FormulaSA Atom) :
    ProvableLSA (FormulaSA.imp (.dualSound φ) φ) := by
  have h1 : ProvableLSA ((FormulaSA.neg φ).imp (.sound (.neg φ))) := ProvableLSA.axTS (.neg φ)
  have h2 : ProvableLSA
      ((((FormulaSA.neg φ).imp (.sound (.neg φ))).imp ((FormulaSA.dualSound φ).imp φ))) := by
    apply provableLSA_of_isPropTaut
    intro v
    simp only [FormulaSA.evalProp_imp, FormulaSA.dualSound, FormulaSA.evalProp]
    cases FormulaSA.evalProp v φ <;> cases v (.sound (.neg φ)) <;> rfl
  exact ProvableLSA.mp h2 h1

/-- Axiom `K` for `Ŝ` in `L_{SA}`: `⊢_{L_{SA}} Ŝ(φ → ψ) → (Ŝ φ → Ŝ ψ)`. -/
theorem provableLSA_K_dualSound {Atom : Type u} (φ ψ : FormulaSA Atom) :
    ProvableLSA (FormulaSA.imp (.dualSound (φ.imp ψ))
      (FormulaSA.imp (.dualSound φ) (.dualSound ψ))) := by
  have hKS : ProvableLSA (((FormulaSA.sound (.neg ψ)).and (.neg (.sound (.neg φ)))).imp
      (.sound ((FormulaSA.neg ψ).and (.neg (.neg φ))))) :=
    ProvableLSA.axKS (.neg ψ) (.neg φ)
  have hEqBody : ProvableLSA
      (((FormulaSA.neg ψ).and (.neg (.neg φ))).iff (.neg (φ.imp ψ))) := by
    apply provableLSA_of_isPropTaut
    intro v
    simp only [FormulaSA.evalProp_iff, FormulaSA.evalProp, FormulaSA.evalProp_imp]
    cases FormulaSA.evalProp v φ <;> cases FormulaSA.evalProp v ψ <;> rfl
  have hReg : ProvableLSA
      ((FormulaSA.sound ((FormulaSA.neg ψ).and (.neg (.neg φ)))).iff
        (.sound (.neg (φ.imp ψ)))) :=
    ProvableLSA.regS hEqBody
  have hComb : ProvableLSA
      (((((FormulaSA.sound (.neg ψ)).and (.neg (.sound (.neg φ)))).imp
        (.sound ((FormulaSA.neg ψ).and (.neg (.neg φ)))))).imp
      ((((FormulaSA.sound ((FormulaSA.neg ψ).and (.neg (.neg φ)))).iff
        (.sound (.neg (φ.imp ψ))))).imp
      ((FormulaSA.dualSound (φ.imp ψ)).imp
        ((FormulaSA.dualSound φ).imp (.dualSound ψ))))) := by
    apply provableLSA_of_isPropTaut
    intro v
    simp only [FormulaSA.dualSound, FormulaSA.evalProp_imp, FormulaSA.evalProp_iff,
      FormulaSA.evalProp]
    cases v (.sound (.neg ψ)) <;> cases v (.sound (.neg φ)) <;>
      cases v (.sound ((FormulaSA.neg ψ).and (.neg (.neg φ)))) <;>
      cases v (.sound (.neg (φ.imp ψ))) <;> rfl
  exact ProvableLSA.mp (ProvableLSA.mp hComb hKS) hReg

/-- Axiom `5` for `Ŝ` in `L_{SA}`: `⊢_{L_{SA}} ¬Ŝ φ → Ŝ¬Ŝ φ`. -/
theorem provableLSA_5_dualSound {Atom : Type u} (φ : FormulaSA Atom) :
    ProvableLSA (FormulaSA.imp (.neg (.dualSound φ)) (.dualSound (.neg (.dualSound φ)))) := by
  have h5S : ProvableLSA ((FormulaSA.sound (.neg (.sound (.neg φ)))).imp
      (.neg (.sound (.neg φ)))) :=
    ProvableLSA.ax5S (.neg φ)
  have hEq : ProvableLSA
      ((FormulaSA.neg (.sound (.neg φ))).iff (.neg (.neg (.dualSound φ)))) := by
    apply provableLSA_of_isPropTaut
    intro v
    simp only [FormulaSA.dualSound, FormulaSA.evalProp_iff, FormulaSA.evalProp]
    cases v (.sound (.neg φ)) <;> rfl
  have hReg : ProvableLSA
      ((FormulaSA.sound (.neg (.sound (.neg φ)))).iff
        (.sound (.neg (.neg (.dualSound φ))))) :=
    ProvableLSA.regS hEq
  have hComb : ProvableLSA
      ((((FormulaSA.sound (.neg (.sound (.neg φ)))).imp (.neg (.sound (.neg φ))))).imp
      ((((FormulaSA.sound (.neg (.sound (.neg φ)))).iff
        (.sound (.neg (.neg (.dualSound φ)))))).imp
      ((FormulaSA.neg (.dualSound φ)).imp (.dualSound (.neg (.dualSound φ)))))) := by
    apply provableLSA_of_isPropTaut
    intro v
    simp only [FormulaSA.dualSound, FormulaSA.evalProp_imp, FormulaSA.evalProp_iff,
      FormulaSA.evalProp]
    cases v (.sound (.neg φ)) <;>
      cases v (.sound (.neg (.sound (.neg φ)))) <;>
      cases v (.sound (.neg (.neg (.neg (.sound (.neg φ)))))) <;> rfl
  exact ProvableLSA.mp (ProvableLSA.mp hComb h5S) hReg

/-! ### Syntactic Equivalence `⊢_L φ ↔ g(φ)` -/

/-- Congruence for `A` in `L`: from `⊢_L φ ↔ ψ` infer `⊢_L A φ ↔ A ψ`. -/
theorem provableL_cong_univ {Atom : Type u} {φ ψ : Formula Atom}
    (h : ProvableL (φ.iff ψ)) : ProvableL ((Formula.univ φ).iff (.univ ψ)) := by
  have h1 : ProvableL (φ.imp ψ) := ProvableL.mp (ProvableL.propAndL _ _) h
  have h2 : ProvableL (ψ.imp φ) := ProvableL.mp (ProvableL.propAndR _ _) h
  have hA1 : ProvableL ((Formula.univ φ).imp (.univ ψ)) :=
    ProvableL.mp (ProvableL.axKA φ ψ) (ProvableL.necA h1)
  have hA2 : ProvableL ((Formula.univ ψ).imp (.univ φ)) :=
    ProvableL.mp (ProvableL.axKA ψ φ) (ProvableL.necA h2)
  exact ProvableL.mp (ProvableL.mp (ProvableL.propAndI _ _) hA1) hA2

/-- Syntactic equivalence `⊢_L φ ↔ g(φ)` for every formula `φ ∈ ℒ` (Section 4). -/
theorem provableL_iff_embedSA {Atom : Type u} (φ : Formula Atom) :
    ProvableL (φ.iff (includeSA (embedSA φ))) := by
  induction φ with
  | atom p =>
    apply provableL_of_isPropTaut
    intro v
    simp
  | neg φ ih =>
    have hLift : ProvableL ((φ.iff (includeSA (embedSA φ))).imp
        ((Formula.neg φ).iff (.neg (includeSA (embedSA φ))))) := by
      apply provableL_of_isPropTaut
      intro v
      simp only [Formula.evalProp_imp, Formula.evalProp_iff, Formula.evalProp]
      cases Formula.evalProp v φ <;> cases Formula.evalProp v (includeSA (embedSA φ)) <;> rfl
    exact ProvableL.mp hLift ih
  | and φ ψ ihφ ihψ =>
    have hLift : ProvableL ((φ.iff (includeSA (embedSA φ))).imp
        ((ψ.iff (includeSA (embedSA ψ))).imp
          ((φ.and ψ).iff ((includeSA (embedSA φ)).and (includeSA (embedSA ψ)))))) := by
      apply provableL_of_isPropTaut
      intro v
      simp only [Formula.evalProp_imp, Formula.evalProp_iff, Formula.evalProp]
      cases Formula.evalProp v φ <;> cases Formula.evalProp v ψ <;>
        cases Formula.evalProp v (includeSA (embedSA φ)) <;>
        cases Formula.evalProp v (includeSA (embedSA ψ)) <;> rfl
    exact ProvableL.mp (ProvableL.mp hLift ihφ) ihψ
  | sound φ ih =>
    exact ProvableL.regS ih
  | univ φ ih =>
    exact provableL_cong_univ ih
  | expert φ ih =>
    have hS : ProvableL ((Formula.sound φ).iff (.sound (includeSA (embedSA φ)))) :=
      ProvableL.regS ih
    have hImp : ProvableL (((Formula.sound φ).imp φ).iff
        ((Formula.sound (includeSA (embedSA φ))).imp (includeSA (embedSA φ)))) := by
      have hLift : ProvableL
          (((Formula.sound φ).iff (.sound (includeSA (embedSA φ)))).imp
          ((φ.iff (includeSA (embedSA φ))).imp
          (((Formula.sound φ).imp φ).iff
            ((Formula.sound (includeSA (embedSA φ))).imp (includeSA (embedSA φ)))))) := by
        apply provableL_of_isPropTaut
        intro v
        simp only [Formula.evalProp_imp, Formula.evalProp_iff]
        cases Formula.evalProp v (.sound φ) <;>
          cases Formula.evalProp v (.sound (includeSA (embedSA φ))) <;>
          cases Formula.evalProp v φ <;>
          cases Formula.evalProp v (includeSA (embedSA φ)) <;> rfl
      exact ProvableL.mp (ProvableL.mp hLift hS) ih
    have hU : ProvableL
        ((Formula.univ ((Formula.sound φ).imp φ)).iff
          (.univ ((Formula.sound (includeSA (embedSA φ))).imp (includeSA (embedSA φ))))) :=
      provableL_cong_univ hImp
    have hES : ProvableL ((Formula.expert φ).iff (.univ ((Formula.sound φ).imp φ))) :=
      ProvableL.axES φ
    have hTrans : ProvableL
        (((Formula.expert φ).iff (.univ ((Formula.sound φ).imp φ))).imp
        ((((Formula.univ ((Formula.sound φ).imp φ)).iff
          (.univ ((Formula.sound (includeSA (embedSA φ))).imp (includeSA (embedSA φ)))))).imp
        ((Formula.expert φ).iff
          (.univ ((Formula.sound (includeSA (embedSA φ))).imp (includeSA (embedSA φ))))))) := by
      apply provableL_of_isPropTaut
      intro v
      simp only [Formula.evalProp_imp, Formula.evalProp_iff]
      cases Formula.evalProp v (.expert φ) <;>
        cases Formula.evalProp v (.univ ((Formula.sound φ).imp φ)) <;>
        cases Formula.evalProp v
          (.univ ((Formula.sound (includeSA (embedSA φ))).imp (includeSA (embedSA φ)))) <;> rfl
    simpa [embedSA, includeSA] using ProvableL.mp (ProvableL.mp hTrans hES) hU

end Papers.arxiv_2107_10832

end
