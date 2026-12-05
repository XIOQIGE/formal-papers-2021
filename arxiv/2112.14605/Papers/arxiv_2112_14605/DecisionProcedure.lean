/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhang, "On the Relational Translation
   Method for Propositional Modal Logics", arXiv:2112.14605, https://arxiv.org/abs/2112.14605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14605.Defs
public import Papers.arxiv_2112_14605.FiniteModelProperty
public import Papers.arxiv_2112_14605.ProofCertificate
public import CslibFrontier.Logics.FirstOrder.Raw.Basic
public import CslibFrontier.Logics.FirstOrder.Raw.FinSat
public import Mathlib.Computability.RE
import CslibFrontier.Foundations.Computability.ComputablePred
import CslibFrontier.Logics.FirstOrder.Raw.Primrec
import Mathlib.Computability.Primrec.List

/-!
# Concurrent Decision Procedure (`CDP`) and Decidability of the Modal Cube

This module formalizes Section 2.3 (Algorithm 1, `CDP`) of Jian Zhang, "On the Relational
Translation Method for Propositional Modal Logics" (`arXiv:2112.14605`):

1. Computable Gödel coding `unimodalPropDenumerable` / `unimodalPropPrimcodable` for countable
   unimodal formulas `Unimodal.Proposition ℕ`.
2. Equality-free primitive recursive relational translation `rawModalSentence S φ : RawFormula`
   matching the semantics of `ModalSystem.cslibLogic` on both all frames and finite frames.
3. Algorithm 1 (`CDP`): concurrent interleaving `cdpRunUpTo Φ sched T` of process `P₁`
   (linear cut-free proof search via `ValidProofOf`) and process `P₂` (finite countermodel search
   via `RawFormula.checkSatOnFin`), parameterized over an arbitrary schedule `sched : ℕ → Bool`.
4. Soundness (`cdp_sound`), termination and completeness under every fair schedule
   (`cdp_terminates_and_correct_of_eqFree_fmp`), divergence counterexamples for unfair schedules
   (`cdp_unfair_diverges`), specialization to all 15 Modal Cube logics (`ModalSystem.cdp_decides`),
   and formal `ComputablePred` decidability of all 15 logics via Post's theorem
   (`ModalSystem.computablePred_valid`).

## Main definitions

* `Papers.arxiv_2112_14605.propToNat`, `propOfNat`, `unimodalPropPrimcodable`: Gödel coding of
  `Unimodal.Proposition ℕ`.
* `Papers.arxiv_2112_14605.rawModalTr`, `rawModalSentence`: computable relational translation
  into equality-free `Cslib.Logic.FO.RawFormula`.
* `Papers.arxiv_2112_14605.cdpCheckProof`, `cdpCheckCountermodel`, `cdpRunUpTo`, `IsFair`:
  formalization of Algorithm 1 (`CDP`).

## Main results

* `Papers.arxiv_2112_14605.cdp_terminates_and_correct_of_eqFree_fmp`: Algorithm 1 terminates and
  decides validity for any equality-free formula with the finite model property under any fair
  schedule.
* `Papers.arxiv_2112_14605.cdp_unfair_diverges`: concrete unfair schedules diverge.
* `Papers.arxiv_2112_14605.ModalSystem.cdp_decides`: Algorithm 1 decides all 15 modal systems.
* `Papers.arxiv_2112_14605.ModalSystem.computablePred_valid`: validity in every Modal Cube system
  is a `ComputablePred`.
-/

public section

namespace Papers.arxiv_2112_14605

open Cslib Cslib.Logic Cslib.Logic.Modal Cslib.Logic.FO
open scoped InferenceSystem Proposition Satisfies

/-! ### Gödel Coding of `Unimodal.Proposition ℕ` -/

/-- Gödel numbering of `Unimodal.Proposition ℕ`. -/
def propToNat : Unimodal.Proposition ℕ → ℕ
  | .false => 0
  | .atom p => 4 * p + 1
  | .not φ => 4 * propToNat φ + 2
  | .or φ₁ φ₂ => 4 * Nat.pair (propToNat φ₁) (propToNat φ₂) + 3
  | .triangle _ φs => 4 * propToNat (φs PUnit.unit) + 4

private theorem div_four_lt_succ (m : ℕ) : m / 4 < m + 1 :=
  Nat.lt_succ_of_le (Nat.div_le_self m 4)

/-- Inverse decoding from `ℕ` to `Unimodal.Proposition ℕ`. -/
def propOfNat : ℕ → Unimodal.Proposition ℕ
  | 0 => .false
  | m + 1 =>
    have := div_four_lt_succ m
    have := RawFormula.unpair_fst_div_four_lt m
    have := RawFormula.unpair_snd_div_four_lt m
    if m % 4 = 0 then .atom (m / 4)
    else if m % 4 = 1 then .not (propOfNat (m / 4))
    else if m % 4 = 2 then .or (propOfNat (m / 4).unpair.1) (propOfNat (m / 4).unpair.2)
    else .triangle PUnit.unit (fun _ => propOfNat (m / 4))

/-- Equation lemma for `propOfNat 0`. -/
theorem propOfNat_zero : propOfNat 0 = .false := by rw [propOfNat]

/-- Equation lemma for `propOfNat (m + 1)`. -/
theorem propOfNat_succ (m : ℕ) : propOfNat (m + 1) =
    if m % 4 = 0 then .atom (m / 4)
    else if m % 4 = 1 then .not (propOfNat (m / 4))
    else if m % 4 = 2 then .or (propOfNat (m / 4).unpair.1) (propOfNat (m / 4).unpair.2)
    else .triangle PUnit.unit (fun _ => propOfNat (m / 4)) := by
  rw [propOfNat]

private theorem propOfNat_four_mul_add (q j : ℕ) (hj : j < 4) :
    propOfNat (4 * q + j + 1) =
    if j = 0 then .atom q
    else if j = 1 then .not (propOfNat q)
    else if j = 2 then .or (propOfNat q.unpair.1) (propOfNat q.unpair.2)
    else .triangle PUnit.unit (fun _ => propOfNat q) := by
  rw [propOfNat_succ, show (4 * q + j) % 4 = j by omega, show (4 * q + j) / 4 = q by omega]

/-- `propOfNat` is a left inverse of `propToNat`. -/
theorem propOfNat_propToNat : ∀ φ : Unimodal.Proposition ℕ, propOfNat (propToNat φ) = φ
  | .false => propOfNat_zero
  | .atom p => by simpa [propToNat] using propOfNat_four_mul_add p 0 (by omega)
  | .not φ => by
    simpa [propToNat, propOfNat_propToNat φ] using
      propOfNat_four_mul_add (propToNat φ) 1 (by omega)
  | .or φ₁ φ₂ => by
    simpa [propToNat, propOfNat_propToNat φ₁, propOfNat_propToNat φ₂] using
      propOfNat_four_mul_add (Nat.pair (propToNat φ₁) (propToNat φ₂)) 2 (by omega)
  | .triangle op φs => by
    have h := propOfNat_four_mul_add (propToNat (φs PUnit.unit)) 3 (by omega)
    simp only [propToNat, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, propOfNat_propToNat (φs PUnit.unit)] at h ⊢
    rw [h]
    cases op
    congr 1

/-- `propOfNat` is a right inverse of `propToNat`. -/
theorem propToNat_propOfNat : ∀ n : ℕ, propToNat (propOfNat n) = n
  | 0 => by rw [propOfNat_zero, propToNat]
  | m + 1 => by
    have := div_four_lt_succ m
    have := RawFormula.unpair_fst_div_four_lt m
    have := RawFormula.unpair_snd_div_four_lt m
    have h0 := propToNat_propOfNat (m / 4)
    have h1 := propToNat_propOfNat (m / 4).unpair.1
    have h2 := propToNat_propOfNat (m / 4).unpair.2
    rw [propOfNat_succ]
    split_ifs with hm0 hm1 hm2
    · simp only [propToNat]; omega
    · simp only [propToNat, h0]; omega
    · simp only [propToNat, h1, h2, Nat.pair_unpair]; omega
    · simp only [propToNat, h0]; omega

/-- Explicit `Denumerable` structure for `Unimodal.Proposition ℕ` (avoiding orphan instances). -/
@[instance_reducible]
def unimodalPropDenumerable : Denumerable (Unimodal.Proposition ℕ) :=
  Denumerable.mk' ⟨propToNat, propOfNat, propOfNat_propToNat, propToNat_propOfNat⟩

/-- Explicit `Primcodable` structure for `Unimodal.Proposition ℕ`. -/
@[instance_reducible]
def unimodalPropPrimcodable : Primcodable (Unimodal.Proposition ℕ) :=
  Primcodable.ofEquiv ℕ ⟨propToNat, propOfNat, propOfNat_propToNat, propToNat_propOfNat⟩

/-! ### Equality-Free Primitive Recursive Relational Translation into `RawFormula` -/

/-- Shifts every variable index in a `RawFormula` upward by `k`. -/
def shiftRawVars (k : ℕ) : RawFormula → RawFormula
  | .falsum => .falsum
  | .equal a b => .equal (a + k) (b + k)
  | .rel r args => .rel r (args.map (· + k))
  | .imp φ ψ => .imp (shiftRawVars k φ) (shiftRawVars k ψ)
  | .all z φ => .all (z + k) (shiftRawVars k φ)

private theorem shiftRawVars_neg (k : ℕ) (φ : RawFormula) :
    shiftRawVars k (.neg φ) = .neg (shiftRawVars k φ) := rfl

private theorem shiftRawVars_disj (k : ℕ) (φ ψ : RawFormula) :
    shiftRawVars k (.disj φ ψ) = .disj (shiftRawVars k φ) (shiftRawVars k ψ) := rfl

private theorem shiftRawVars_conj (k : ℕ) (φ ψ : RawFormula) :
    shiftRawVars k (.conj φ ψ) = .conj (shiftRawVars k φ) (shiftRawVars k ψ) := rfl

private theorem shiftRawVars_ex (k z : ℕ) (φ : RawFormula) :
    shiftRawVars k (.ex z φ) = .ex (z + k) (shiftRawVars k φ) := rfl

/-- Standard relational translation of `Unimodal.Proposition ℕ` into equality-free `RawFormula`
at world variable `x` (relation `0` encodes binary accessibility `R`, relation `p + 1` encodes
unary predicate `P_p`). -/
def rawModalTr : Unimodal.Proposition ℕ → ℕ → RawFormula
  | .atom p, x => .rel (p + 1) [x]
  | .false, _ => .falsum
  | .not φ, x => .neg (rawModalTr φ x)
  | .or φ₁ φ₂, x => .disj (rawModalTr φ₁ x) (rawModalTr φ₂ x)
  | .triangle _ φs, x =>
    .ex (x + 1) (.conj (.rel 0 [x, x + 1]) (rawModalTr (φs PUnit.unit) (x + 1)))

/-- Zero-rooted relational translation `rawModalTr0 φ = rawModalTr φ 0`, defined purely by
structural recursion using `shiftRawVars 1` so primitive recursiveness is immediate. -/
def rawModalTr0 : Unimodal.Proposition ℕ → RawFormula
  | .atom p => .rel (p + 1) [0]
  | .false => .falsum
  | .not φ => .neg (rawModalTr0 φ)
  | .or φ₁ φ₂ => .disj (rawModalTr0 φ₁) (rawModalTr0 φ₂)
  | .triangle _ φs =>
    .ex 1 (.conj (.rel 0 [0, 1]) (shiftRawVars 1 (rawModalTr0 (φs PUnit.unit))))

private theorem shiftRawVars_rawModalTr (k : ℕ) :
    ∀ (φ : Unimodal.Proposition ℕ) (x : ℕ),
      shiftRawVars k (rawModalTr φ x) = rawModalTr φ (x + k)
  | .atom p, x => by simp [rawModalTr, shiftRawVars]
  | .false, _ => rfl
  | .not φ, x => by
    simp only [rawModalTr, shiftRawVars_neg, shiftRawVars_rawModalTr k φ x]
  | .or φ₁ φ₂, x => by
    simp only [rawModalTr, shiftRawVars_disj,
      shiftRawVars_rawModalTr k φ₁ x, shiftRawVars_rawModalTr k φ₂ x]
  | .triangle op φs, x => by
    simp only [rawModalTr, shiftRawVars_ex, shiftRawVars_conj, shiftRawVars,
      List.map_cons, List.map_nil, shiftRawVars_rawModalTr k (φs PUnit.unit) (x + 1),
      Nat.add_right_comm x 1 k]

/-- `rawModalTr0 φ` coincides identically with `rawModalTr φ 0`. -/
theorem rawModalTr0_eq (φ : Unimodal.Proposition ℕ) : rawModalTr0 φ = rawModalTr φ 0 := by
  induction φ with
  | atom p => rfl
  | false => rfl
  | not φ ih => simp only [rawModalTr0, rawModalTr, ih]
  | or φ₁ φ₂ ih1 ih2 => simp only [rawModalTr0, rawModalTr, ih1, ih2]
  | triangle op φs ih =>
    simp only [rawModalTr0, rawModalTr, ih PUnit.unit, shiftRawVars_rawModalTr 1 (φs PUnit.unit) 0]

/-- Equality-free first-order frame axiom `D` (seriality) in `RawFormula`. -/
def rawAxD : RawFormula := .all 0 (.ex 1 (.rel 0 [0, 1]))

/-- Equality-free first-order frame axiom `T` (reflexivity) in `RawFormula`. -/
def rawAxT : RawFormula := .all 0 (.rel 0 [0, 0])

/-- Equality-free first-order frame axiom `B` (symmetry) in `RawFormula`. -/
def rawAxB : RawFormula := .all 0 (.all 1 (.imp (.rel 0 [0, 1]) (.rel 0 [1, 0])))

/-- Equality-free first-order frame axiom `4` (transitivity) in `RawFormula`. -/
def rawAx4 : RawFormula :=
  .all 0 (.all 1 (.all 2 (.imp (.conj (.rel 0 [0, 1]) (.rel 0 [1, 2])) (.rel 0 [0, 2]))))

/-- Equality-free first-order frame axiom `5` (right-Euclidean) in `RawFormula`. -/
def rawAx5 : RawFormula :=
  .all 0 (.all 1 (.all 2 (.imp (.conj (.rel 0 [0, 1]) (.rel 0 [0, 2])) (.rel 0 [1, 2]))))

/-- Conjunction of the first-order frame axioms for modal system `S` in `RawFormula`. -/
def rawSystemAxioms : ModalSystem → RawFormula
  | .K => .verum
  | .D => rawAxD
  | .T => rawAxT
  | .B => rawAxB
  | .Four => rawAx4
  | .Five => rawAx5
  | .DB => .conj rawAxD rawAxB
  | .D4 => .conj rawAxD rawAx4
  | .D5 => .conj rawAxD rawAx5
  | .TB => .conj rawAxT rawAxB
  | .S4 => .conj rawAxT rawAx4
  | .K45 => .conj rawAx4 rawAx5
  | .D45 => .conj rawAxD (.conj rawAx4 rawAx5)
  | .KB5 => .conj rawAxB rawAx5
  | .S5 => .conj rawAxT (.conj rawAx4 rawAx5)

/-- Complete equality-free first-order sentence `Ax(S) → ∀ x, Tr(φ, x)` in `RawFormula`. -/
def rawModalSentence (S : ModalSystem) (φ : Unimodal.Proposition ℕ) : RawFormula :=
  .imp (rawSystemAxioms S) (.all 0 (rawModalTr0 φ))

private theorem eqFree_neg {φ : RawFormula} (h : EqFree φ) : EqFree (.neg φ) :=
  eqFree_imp h eqFree_falsum

private theorem eqFree_disj {φ ψ : RawFormula} (h₁ : EqFree φ) (h₂ : EqFree ψ) :
    EqFree (.disj φ ψ) :=
  eqFree_imp (eqFree_neg h₁) h₂

private theorem eqFree_conj {φ ψ : RawFormula} (h₁ : EqFree φ) (h₂ : EqFree ψ) :
    EqFree (.conj φ ψ) :=
  eqFree_neg (eqFree_imp h₁ (eqFree_neg h₂))

private theorem eqFree_ex {x : ℕ} {φ : RawFormula} (h : EqFree φ) : EqFree (.ex x φ) :=
  eqFree_neg (eqFree_all x (eqFree_neg h))

private theorem eqFree_rawModalTr : ∀ (φ : Unimodal.Proposition ℕ) (x : ℕ), EqFree (rawModalTr φ x)
  | .atom _, _ => eqFree_rel _ _
  | .false, _ => eqFree_falsum
  | .not φ, x => eqFree_neg (eqFree_rawModalTr φ x)
  | .or φ₁ φ₂, x => eqFree_disj (eqFree_rawModalTr φ₁ x) (eqFree_rawModalTr φ₂ x)
  | .triangle _ φs, x =>
    eqFree_ex (eqFree_conj (eqFree_rel _ _) (eqFree_rawModalTr (φs PUnit.unit) (x + 1)))

private theorem eqFree_rawSystemAxioms (S : ModalSystem) : EqFree (rawSystemAxioms S) := by
  have hD : EqFree rawAxD := eqFree_all 0 (eqFree_ex (eqFree_rel _ _))
  have hT : EqFree rawAxT := eqFree_all 0 (eqFree_rel _ _)
  have hB : EqFree rawAxB :=
    eqFree_all 0 (eqFree_all 1 (eqFree_imp (eqFree_rel _ _) (eqFree_rel _ _)))
  have h4 : EqFree rawAx4 :=
    eqFree_all 0 (eqFree_all 1 (eqFree_all 2
      (eqFree_imp (eqFree_conj (eqFree_rel _ _) (eqFree_rel _ _)) (eqFree_rel _ _))))
  have h5 : EqFree rawAx5 :=
    eqFree_all 0 (eqFree_all 1 (eqFree_all 2
      (eqFree_imp (eqFree_conj (eqFree_rel _ _) (eqFree_rel _ _)) (eqFree_rel _ _))))
  cases S with
  | K => exact eqFree_neg eqFree_falsum
  | D => exact hD
  | T => exact hT
  | B => exact hB
  | Four => exact h4
  | Five => exact h5
  | DB => exact eqFree_conj hD hB
  | D4 => exact eqFree_conj hD h4
  | D5 => exact eqFree_conj hD h5
  | TB => exact eqFree_conj hT hB
  | S4 => exact eqFree_conj hT h4
  | K45 => exact eqFree_conj h4 h5
  | D45 => exact eqFree_conj hD (eqFree_conj h4 h5)
  | KB5 => exact eqFree_conj hB h5
  | S5 => exact eqFree_conj hT (eqFree_conj h4 h5)

/-- Every translated modal sentence `rawModalSentence S φ` is equality-free. -/
theorem eqFree_rawModalSentence (S : ModalSystem) (φ : Unimodal.Proposition ℕ) :
    EqFree (rawModalSentence S φ) :=
  eqFree_imp (eqFree_rawSystemAxioms S)
    (eqFree_all 0 (rawModalTr0_eq φ ▸ eqFree_rawModalTr φ 0))

/-! ### Semantic Correspondence for `rawModalSentence` -/

/-- Builds a unimodal Kripke model from a `RawFormula` relation interpretation `I`. -/
def rawToModalModel {M : Type*} (I : ℕ → List M → Prop) : Unimodal.Model M ℕ where
  toFrame := Frame.ofRelation (fun w u => I 0 [w, u])
  v := fun w p => I (p + 1) [w]

/-- Builds a `RawFormula` relation interpretation from a unimodal Kripke model `m`. -/
def modalToRawInterp {M : Type*} (m : Unimodal.Model M ℕ) : ℕ → List M → Prop
  | 0, [w, u] => m.rel w u
  | p + 1, [w] => m.v w p
  | _, _ => False

private theorem rawToModalModel_modalToRawInterp {M : Type*} (m : Unimodal.Model M ℕ) :
    rawToModalModel (modalToRawInterp m) = m := by
  cases m with
  | mk f v =>
    dsimp only [rawToModalModel, modalToRawInterp]
    cases f with
    | mk r =>
      congr 1

/-- Semantic correspondence between `rawModalTr φ x` and Kripke satisfaction `Satisfies`. -/
theorem realize_rawModalTr {M : Type*} (I : ℕ → List M → Prop) (φ : Unimodal.Proposition ℕ) :
    ∀ (x : ℕ) (v : ℕ → M),
      (rawModalTr φ x).Realize I v ↔ Satisfies (rawToModalModel I) (v x) φ := by
  induction φ with
  | atom p =>
    intro x v
    simp [rawModalTr, RawFormula.realize_rel, rawToModalModel, derivation_def, Satisfies.atom_iff]
  | false =>
    intro _ _
    exact Iff.rfl
  | not φ ih =>
    intro x v
    simp only [rawModalTr, RawFormula.realize_neg, ih x v]
    exact Iff.rfl
  | or φ₁ φ₂ ih1 ih2 =>
    intro x v
    simp only [rawModalTr, RawFormula.realize_disj, ih1 x v, ih2 x v]
    exact Iff.rfl
  | triangle op φs ih =>
    intro x v
    cases op
    have htr : (Proposition.triangle PUnit.unit φs : Unimodal.Proposition ℕ) =
        (◇ (φs PUnit.unit)) := by
      change Proposition.triangle PUnit.unit φs =
        Proposition.triangle PUnit.unit (fun _ => φs PUnit.unit)
      congr 1
    conv_rhs => rw [htr, derivation_def, Satisfies.diamond_iff_exists]
    simp only [rawModalTr, RawFormula.realize_ex, RawFormula.realize_conj, RawFormula.realize_rel,
      List.map_cons, List.map_nil, Function.update_of_ne (show x ≠ x + 1 by omega),
      Function.update_self]
    refine exists_congr fun y => and_congr Iff.rfl ?_
    rw [ih PUnit.unit (x + 1) (Function.update v (x + 1) y), Function.update_self, derivation_def]

private theorem realize_rawSystemAxioms {M : Type*} (I : ℕ → List M → Prop) (v : ℕ → M)
    (S : ModalSystem) :
    (rawSystemAxioms S).Realize I v ↔ S.ModelCond (rawToModalModel I) := by
  have hD : rawAxD.Realize I v ↔ Relation.Serial (rawToModalModel I).rel := by
    simp only [rawAxD, RawFormula.realize_all, RawFormula.realize_ex, RawFormula.realize_rel,
      List.map_cons, List.map_nil, Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide),
      Function.update_self]
    exact ⟨fun h => ⟨h⟩, fun h => h.serial⟩
  have hT : rawAxT.Realize I v ↔ Std.Refl (rawToModalModel I).rel := by
    simp only [rawAxT, RawFormula.realize_all, RawFormula.realize_rel, List.map_cons,
      List.map_nil, Function.update_self]
    exact ⟨fun h => ⟨h⟩, fun h => h.refl⟩
  have hB : rawAxB.Realize I v ↔ Std.Symm (rawToModalModel I).rel := by
    simp only [rawAxB, RawFormula.realize_all, RawFormula.realize_imp, RawFormula.realize_rel,
      List.map_cons, List.map_nil, Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide),
      Function.update_self]
    exact ⟨fun h => ⟨fun _ _ => h _ _⟩, fun h _ _ => h.symm _ _⟩
  have h4 : rawAx4.Realize I v ↔ IsTrans M (rawToModalModel I).rel := by
    simp only [rawAx4, RawFormula.realize_all, RawFormula.realize_imp, RawFormula.realize_conj,
      RawFormula.realize_rel, List.map_cons, List.map_nil,
      Function.update_of_ne (show (0 : ℕ) ≠ 2 by decide),
      Function.update_of_ne (show (1 : ℕ) ≠ 2 by decide),
      Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide),
      Function.update_self]
    exact ⟨fun h => ⟨fun x y z h1 h2 => h x y z ⟨h1, h2⟩⟩,
      fun h x y z ⟨h1, h2⟩ => h.trans x y z h1 h2⟩
  have h5 : rawAx5.Realize I v ↔ Relation.RightEuclidean (rawToModalModel I).rel := by
    simp only [rawAx5, RawFormula.realize_all, RawFormula.realize_imp, RawFormula.realize_conj,
      RawFormula.realize_rel, List.map_cons, List.map_nil,
      Function.update_of_ne (show (0 : ℕ) ≠ 2 by decide),
      Function.update_of_ne (show (1 : ℕ) ≠ 2 by decide),
      Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide),
      Function.update_self]
    exact ⟨fun h => ⟨fun {x y z} h1 h2 => h x y z ⟨h1, h2⟩⟩,
      fun h x y z ⟨h1, h2⟩ => h.rightEuclidean h1 h2⟩
  cases S <;>
    simp only [rawSystemAxioms, RawFormula.realize_verum, RawFormula.realize_conj,
      ModalSystem.modelCond_K, ModalSystem.modelCond_D, ModalSystem.modelCond_T,
      ModalSystem.modelCond_B, ModalSystem.modelCond_Four, ModalSystem.modelCond_Five,
      ModalSystem.modelCond_K45, ModalSystem.modelCond_D4, ModalSystem.modelCond_D5,
      ModalSystem.modelCond_D45, ModalSystem.modelCond_DB, ModalSystem.modelCond_TB,
      ModalSystem.modelCond_KB5, ModalSystem.modelCond_S4, ModalSystem.modelCond_S5,
      hD, hT, hB, h4, h5]

/-- Modal validity in `S` over all `Type` worlds is equivalent to first-order validity of
`rawModalSentence S φ`. -/
theorem ModalSystem.valid_iff_rawFOValid (S : ModalSystem) (φ : Unimodal.Proposition ℕ) :
    (∀ (World : Type), φ ∈ S.cslibLogic World ℕ) ↔
      ∀ (M : Type) (I : ℕ → List M → Prop) (v : ℕ → M), (rawModalSentence S φ).Realize I v := by
  constructor
  · intro hval M I v
    simp only [rawModalSentence, RawFormula.realize_imp, RawFormula.realize_all,
      realize_rawSystemAxioms, rawModalTr0_eq, realize_rawModalTr, Function.update_self]
    intro hcond w
    exact (S.mem_cslibLogic_iff φ).mp (hval M) (rawToModalModel I) hcond w
  · intro hfo World
    rw [S.mem_cslibLogic_iff]
    intro m hm w
    have h := hfo World (modalToRawInterp m) (fun _ => w)
    simp only [rawModalSentence, RawFormula.realize_imp, RawFormula.realize_all,
      realize_rawSystemAxioms, rawModalTr0_eq, realize_rawModalTr, Function.update_self,
      rawToModalModel_modalToRawInterp] at h
    exact h hm w

/-- Modal validity in `S` over all finite `Type` worlds is equivalent to finite validity
`RawFormula.FinValid (rawModalSentence S φ)`. -/
theorem ModalSystem.finValid_iff_rawFinValid (S : ModalSystem) (φ : Unimodal.Proposition ℕ) :
    (∀ (World : Type) [Finite World], φ ∈ S.cslibLogic World ℕ) ↔
      (rawModalSentence S φ).FinValid := by
  constructor
  · intro hval M _ _ I v
    simp only [rawModalSentence, RawFormula.realize_imp, RawFormula.realize_all,
      realize_rawSystemAxioms, rawModalTr0_eq, realize_rawModalTr, Function.update_self]
    intro hcond w
    exact (S.mem_cslibLogic_iff φ).mp (hval M) (rawToModalModel I) hcond w
  · intro hfin World _
    rw [S.mem_cslibLogic_iff]
    intro m hm w
    have : Nonempty World := ⟨w⟩
    have h := hfin World (modalToRawInterp m) (fun _ => w)
    simp only [rawModalSentence, RawFormula.realize_imp, RawFormula.realize_all,
      realize_rawSystemAxioms, rawModalTr0_eq, realize_rawModalTr, Function.update_self,
      rawToModalModel_modalToRawInterp] at h
    exact h hm w

/-- Finite model property transferred to `rawModalSentence S φ`: first-order validity coincides
with finite validity for every Modal Cube system `S` and every modal formula `φ`. -/
theorem ModalSystem.rawFOValid_iff_rawFinValid (S : ModalSystem) (φ : Unimodal.Proposition ℕ) :
    (∀ (M : Type) (I : ℕ → List M → Prop) (v : ℕ → M), (rawModalSentence S φ).Realize I v) ↔
      (rawModalSentence S φ).FinValid := by
  rw [← S.valid_iff_rawFOValid, ← S.finValid_iff_rawFinValid]
  constructor
  · intro h World _
    exact h World
  · intro h
    refine (S.valid_iff_all_fin_valid φ).mpr fun n _ mf hmf wf => ?_
    exact (S.mem_cslibLogic_iff φ).mp (h (Fin n)) mf hmf wf

/-! ### Primitive Recursiveness of `rawModalSentence` -/

section Primrec

open Primrec

private theorem primrec₂_shiftRawVars : Primrec₂ shiftRawVars :=
  RawFormula.primrec₂_of_rec shiftRawVars (const .falsum)
    (RawFormula.primrec_equal (nat_add.comp (fst.comp snd) fst)
      (nat_add.comp (snd.comp snd) fst)).to₂
    (RawFormula.primrec_rel (fst.comp snd)
      (list_map (snd.comp snd) (nat_add.comp snd (fst.comp fst)).to₂)).to₂
    (RawFormula.primrec_imp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).to₂
    (RawFormula.primrec_all (nat_add.comp (fst.comp (fst.comp snd)) fst)
      (snd.comp snd)).to₂
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

private theorem primrec_rawModalTr0_nat : Primrec fun n : ℕ => rawModalTr0 (propOfNat n) := by
  let step : Unit × List RawFormula → Option RawFormula := fun (_, IH) =>
    Nat.casesOn IH.length (some .falsum) fun m =>
      let q := m / 4
      if m % 4 = 0 then some (.rel (q + 1) [0])
      else if m % 4 = 1 then IH[q]?.map RawFormula.neg
      else if m % 4 = 2 then
        IH[q.unpair.1]?.bind fun s₁ => IH[q.unpair.2]?.map fun s₂ => .disj s₁ s₂
      else IH[q]?.map fun s => .ex 1 (.conj (.rel 0 [0, 1]) (shiftRawVars 1 s))
  have hstep_inner : Primrec fun p : List RawFormula × ℕ =>
      let q := p.2 / 4
      if p.2 % 4 = 0 then some (RawFormula.rel (q + 1) [0])
      else if p.2 % 4 = 1 then p.1[q]?.map RawFormula.neg
      else if p.2 % 4 = 2 then
        p.1[q.unpair.1]?.bind fun s₁ => p.1[q.unpair.2]?.map fun s₂ => .disj s₁ s₂
      else p.1[q]?.map fun s => .ex 1 (.conj (.rel 0 [0, 1]) (shiftRawVars 1 s)) := by
    have hq : Primrec fun p : List RawFormula × ℕ => p.2 / 4 := nat_div.comp snd (const 4)
    have hq1 : Primrec fun p : List RawFormula × ℕ => (p.2 / 4).unpair.1 :=
      fst.comp (Primrec.unpair.comp hq)
    have hq2 : Primrec fun p : List RawFormula × ℕ => (p.2 / 4).unpair.2 :=
      snd.comp (Primrec.unpair.comp hq)
    have hmod : Primrec fun p : List RawFormula × ℕ => p.2 % 4 := nat_mod.comp snd (const 4)
    have hdisj : Primrec fun q : ((List RawFormula × ℕ) × RawFormula) × RawFormula =>
        RawFormula.disj q.1.2 q.2 :=
      RawFormula.primrec_imp (RawFormula.primrec_neg (snd.comp fst)) snd
    have hdia : Primrec fun q : (List RawFormula × ℕ) × RawFormula =>
        RawFormula.ex 1 (.conj (.rel 0 [0, 1]) (shiftRawVars 1 q.2)) :=
      RawFormula.primrec_ex (const 1)
        (RawFormula.primrec_conj (const (RawFormula.rel 0 [0, 1]))
          (primrec₂_shiftRawVars.comp (const 1) snd))
    exact Primrec.ite (Primrec.eq.comp hmod (const 0))
      (option_some.comp (RawFormula.primrec_rel (succ.comp hq) (const [0]))) <|
      Primrec.ite (Primrec.eq.comp hmod (const 1))
        (option_map (list_getElem?.comp fst hq) (RawFormula.primrec_neg snd).to₂) <|
      Primrec.ite (Primrec.eq.comp hmod (const 2))
        (option_bind (list_getElem?.comp fst hq1)
          (option_map (list_getElem?.comp (fst.comp fst) (hq2.comp fst)) hdisj.to₂))
        (option_map (list_getElem?.comp fst hq) hdia.to₂)
  have hstep : Primrec₂ (fun (u : Unit) (IH : List RawFormula) => step (u, IH)) :=
    (nat_casesOn (list_length.comp snd) (const (some RawFormula.falsum))
      (hstep_inner.comp (Primrec.pair (snd.comp fst) snd)).to₂).to₂
  have hrec := nat_strong_rec (fun (_ : Unit) n => rawModalTr0 (propOfNat n)) hstep fun _ n => by
    rcases n with _ | m
    · simp [step, propOfNat_zero, rawModalTr0]
    · simp only [step, List.length_map, List.length_range]
      have h0 := div_four_lt_succ m
      have h1 := RawFormula.unpair_fst_div_four_lt m
      have h2 := RawFormula.unpair_snd_div_four_lt m
      rw [propOfNat_succ]
      split_ifs <;> simp [rawModalTr0, h0, h1, h2]
  exact (hrec.comp (const ()) Primrec.id).of_eq fun _ => rfl

/-- `rawModalSentence S ∘ propOfNat` is primitive recursive over `ℕ`. -/
theorem primrec_rawModalSentence_nat (S : ModalSystem) :
    Primrec fun n : ℕ => rawModalSentence S (propOfNat n) :=
  RawFormula.primrec_imp (const (rawSystemAxioms S))
    (RawFormula.primrec_all (const 0) primrec_rawModalTr0_nat)

end Primrec

/-! ### Algorithm 1 (`CDP`): Concurrent Proof Search and Finite Countermodel Finding -/

/-- Boolean decision checker for `ValidProofOf φ pf`. -/
def checkValidProofOf (φ : RawFormula) (pf : List ProofLine) : Bool :=
  (List.range pf.length).all (checkStep pf) &&
    match pf.getLast? with
    | none => false
    | some l => decide (7 ≤ l.rule) && decide (l.rule ≤ 12) &&
        (l.lhs == []) && (l.rhs == [φ])

/-- Correctness of `checkValidProofOf`. -/
theorem checkValidProofOf_eq_true_iff (φ : RawFormula) (pf : List ProofLine) :
    checkValidProofOf φ pf = true ↔ ValidProofOf φ pf := by
  rw [validProofOf_iff]
  dsimp only [checkValidProofOf]
  rw [Bool.and_eq_true, List.all_eq_true]
  refine and_congr ?_ ?_
  · simp only [List.mem_range]
  · cases pf.getLast? with
    | none => simp
    | some l =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

/-- Process `P₁` step `k` of Algorithm 1: decode `k` to a proof certificate and check validity. -/
def cdpCheckProof (Φ : RawFormula) (k : ℕ) : Bool :=
  match Encodable.decode (α := List ProofLine) k with
  | none => false
  | some pf => checkValidProofOf Φ pf

/-- Process `P₁` succeeds at some step `k` iff `Φ` has a valid linear proof certificate. -/
theorem exists_cdpCheckProof_iff (Φ : RawFormula) :
    (∃ k : ℕ, cdpCheckProof Φ k = true) ↔ ∃ pf : List ProofLine, ValidProofOf Φ pf := by
  constructor
  · rintro ⟨k, hk⟩
    dsimp only [cdpCheckProof] at hk
    cases h : Encodable.decode (α := List ProofLine) k with
    | none => rw [h] at hk; cases hk
    | some pf =>
      rw [h] at hk
      exact ⟨pf, (checkValidProofOf_eq_true_iff Φ pf).mp hk⟩
  · rintro ⟨pf, hpf⟩
    refine ⟨Encodable.encode pf, ?_⟩
    dsimp only [cdpCheckProof]
    rw [Encodable.encodek]
    exact (checkValidProofOf_eq_true_iff Φ pf).mpr hpf

/-- Process `P₂` step `n` of Algorithm 1: test whether `¬Φ` has a model of size `n + 1`. -/
def cdpCheckCountermodel (Φ : RawFormula) (n : ℕ) : Bool :=
  RawFormula.checkSatOnFin n Φ.neg

/-- Process `P₂` succeeds at some step `n` iff `Φ` is not finitely valid. -/
theorem exists_cdpCheckCountermodel_iff (Φ : RawFormula) :
    (∃ n : ℕ, cdpCheckCountermodel Φ n = true) ↔ ¬ Φ.FinValid := by
  simp only [cdpCheckCountermodel, RawFormula.checkSatOnFin_eq_true_iff,
    ← RawFormula.finSat_iff_exists_satOnFin, RawFormula.finValid_iff_not_finSat_neg, not_not]

/-- Concurrent scheduling state `(k₁, k₂)` before time `t`: number of steps already taken by
process `P₁` (`true`) and process `P₂` (`false`). -/
def cdpState (sched : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 =>
    let s := cdpState sched t
    if sched t then (s.1 + 1, s.2) else (s.1, s.2 + 1)

/-- Single atomic step `t` of Algorithm 1 (`CDP`) under scheduler `sched`:
returns `some true` if `P₁` finds a proof ("valid"), `some false` if `P₂` finds a finite
countermodel ("not valid"), and `none` otherwise. -/
def cdpStep (Φ : RawFormula) (sched : ℕ → Bool) (t : ℕ) : Option Bool :=
  let s := cdpState sched t
  if sched t then
    if cdpCheckProof Φ s.1 then some true else none
  else
    if cdpCheckCountermodel Φ s.2 then some false else none

/-- Bounded execution of Algorithm 1 (`CDP`) for `T` steps under scheduler `sched`: returns the
first halting output (`some true` for valid, `some false` for not valid), or `none` if still
running after `T` steps. -/
def cdpRunUpTo (Φ : RawFormula) (sched : ℕ → Bool) : ℕ → Option Bool
  | 0 => none
  | T + 1 =>
    match cdpRunUpTo Φ sched T with
    | some b => some b
    | none => cdpStep Φ sched T

/-- A concurrent schedule `sched : ℕ → Bool` is **fair** if both `P₁` (`true`) and `P₂` (`false`)
are scheduled infinitely often (`main.tex:112`). -/
def IsFair (sched : ℕ → Bool) : Prop :=
  (∀ N : ℕ, ∃ t ≥ N, sched t = true) ∧ (∀ N : ℕ, ∃ t ≥ N, sched t = false)

/-- Canonical alternating round-robin schedule `0 ↦ P₁, 1 ↦ P₂, 2 ↦ P₁, ...`. -/
def fairRoundRobin (t : ℕ) : Bool := t % 2 == 0

/-- `fairRoundRobin` is a fair schedule. -/
theorem isFair_fairRoundRobin : IsFair fairRoundRobin := by
  constructor
  · intro N
    refine ⟨2 * N, by omega, ?_⟩
    simp [fairRoundRobin]
  · intro N
    refine ⟨2 * N + 1, by omega, ?_⟩
    simp [fairRoundRobin]

private theorem cdpRunUpTo_mono {Φ : RawFormula} {sched : ℕ → Bool} {T T' : ℕ} {b : Bool}
    (h : cdpRunUpTo Φ sched T = some b) (hle : T ≤ T') :
    cdpRunUpTo Φ sched T' = some b := by
  induction hle with
  | refl => exact h
  | step _ ih => simp only [cdpRunUpTo, ih]

private theorem cdpRunUpTo_eq_some_implies_exists_step {Φ : RawFormula} {sched : ℕ → Bool}
    {T : ℕ} {b : Bool} (h : cdpRunUpTo Φ sched T = some b) :
    ∃ t < T, cdpStep Φ sched t = some b := by
  induction T with
  | zero => cases h
  | succ T ih =>
    dsimp only [cdpRunUpTo] at h
    cases hprev : cdpRunUpTo Φ sched T with
    | some b' =>
      rw [hprev] at h
      cases h
      obtain ⟨t, ht, hst⟩ := ih hprev
      exact ⟨t, Nat.lt_succ_of_lt ht, hst⟩
    | none =>
      rw [hprev] at h
      exact ⟨T, Nat.lt_succ_self T, h⟩

private theorem cdpRunUpTo_halts_of_step {Φ : RawFormula} {sched : ℕ → Bool} {t : ℕ} {b : Bool}
    (h : cdpStep Φ sched t = some b) :
    ∃ b' : Bool, cdpRunUpTo Φ sched (t + 1) = some b' := by
  dsimp only [cdpRunUpTo]
  cases hprev : cdpRunUpTo Φ sched t with
  | some b' => exact ⟨b', rfl⟩
  | none => exact ⟨b, h⟩

/-- **Soundness of Algorithm 1 (`CDP`)**: under any schedule, output `some true` certifies
first-order validity over all structures, and output `some false` certifies failure of finite
validity (hence failure of validity). -/
theorem cdp_sound {Φ : RawFormula} {sched : ℕ → Bool} {T : ℕ} :
    (cdpRunUpTo Φ sched T = some true →
      ∀ (M : Type) (I : ℕ → List M → Prop) (v : ℕ → M), Φ.Realize I v) ∧
    (cdpRunUpTo Φ sched T = some false → ¬ Φ.FinValid) := by
  constructor
  · intro h M I v
    obtain ⟨t, _, hst⟩ := cdpRunUpTo_eq_some_implies_exists_step h
    dsimp only [cdpStep] at hst
    by_cases hs : sched t = true
    · simp only [hs, ↓reduceIte] at hst
      by_cases hp : cdpCheckProof Φ (cdpState sched t).1 = true
      · obtain ⟨pf, hpf⟩ := (exists_cdpCheckProof_iff Φ).mp ⟨(cdpState sched t).1, hp⟩
        exact validProofOf_sound hpf I v
      · simp only [hp] at hst
        cases hst
    · simp only [hs] at hst
      by_cases hc : cdpCheckCountermodel Φ (cdpState sched t).2 = true
      · simp only [hc, ↓reduceIte] at hst
        cases hst
      · simp only [hc] at hst
        cases hst
  · intro h
    obtain ⟨t, _, hst⟩ := cdpRunUpTo_eq_some_implies_exists_step h
    dsimp only [cdpStep] at hst
    by_cases hs : sched t = true
    · simp only [hs, ↓reduceIte] at hst
      by_cases hp : cdpCheckProof Φ (cdpState sched t).1 = true
      · simp only [hp, ↓reduceIte] at hst
        cases hst
      · simp only [hp] at hst
        cases hst
    · simp only [hs] at hst
      by_cases hc : cdpCheckCountermodel Φ (cdpState sched t).2 = true
      · exact (exists_cdpCheckCountermodel_iff Φ).mp ⟨(cdpState sched t).2, hc⟩
      · simp only [hc] at hst
        cases hst

private theorem cdpState_fst_mono (sched : ℕ → Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (cdpState sched t₁).1 ≤ (cdpState sched t₂).1 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    dsimp only [cdpState]
    split_ifs <;> omega

private theorem cdpState_snd_mono (sched : ℕ → Bool) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (cdpState sched t₁).2 ≤ (cdpState sched t₂).2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    dsimp only [cdpState]
    split_ifs <;> omega

private theorem cdpState_fst_le_step (sched : ℕ → Bool) (t : ℕ) :
    (cdpState sched (t + 1)).1 ≤ (cdpState sched t).1 + 1 := by
  dsimp only [cdpState]; split_ifs <;> omega

private theorem cdpState_snd_le_step (sched : ℕ → Bool) (t : ℕ) :
    (cdpState sched (t + 1)).2 ≤ (cdpState sched t).2 + 1 := by
  dsimp only [cdpState]; split_ifs <;> omega

private theorem fair_reaches_P1 {sched : ℕ → Bool} (hfair : IsFair sched) :
    ∀ k : ℕ, ∃ t : ℕ, sched t = true ∧ (cdpState sched t).1 = k := by
  intro k
  induction k with
  | zero =>
    obtain ⟨t, _, ht⟩ := hfair.1 0
    have hex : ∃ s, sched s = true := ⟨t, ht⟩
    let s₀ := Nat.find hex
    have hs₀ : sched s₀ = true := Nat.find_spec hex
    have hcnt : (cdpState sched s₀).1 = 0 := by
      have haux : ∀ m ≤ s₀, (cdpState sched m).1 = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          have hlt : m < s₀ := by omega
          have hfalse : sched m = false := by
            cases hsm : sched m
            · rfl
            · exact absurd hsm (Nat.find_min hex hlt)
          dsimp only [cdpState]
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          exact ihm (by omega)
      exact haux s₀ le_rfl
    exact ⟨s₀, hs₀, hcnt⟩
  | succ k ih =>
    obtain ⟨t, ht, htk⟩ := ih
    obtain ⟨u, hu_ge, hu⟩ := hfair.1 (t + 1)
    have hex : ∃ d, sched (t + 1 + d) = true := ⟨u - (t + 1), by
      have : t + 1 + (u - (t + 1)) = u := by omega
      rwa [this]⟩
    let d₀ := Nat.find hex
    have hd₀ : sched (t + 1 + d₀) = true := Nat.find_spec hex
    have hcnt : (cdpState sched (t + 1 + d₀)).1 = k + 1 := by
      have hbase : (cdpState sched (t + 1)).1 = k + 1 := by
        dsimp only [cdpState]; simp only [ht, ↓reduceIte, htk]
      have haux : ∀ d ≤ d₀, (cdpState sched (t + 1 + d)).1 = k + 1 := by
        intro d hd
        induction d with
        | zero => exact hbase
        | succ d ihd =>
          have hlt : d < d₀ := by omega
          have hfalse : sched (t + 1 + d) = false := by
            cases hsm : sched (t + 1 + d)
            · rfl
            · exact absurd hsm (Nat.find_min hex hlt)
          rw [show t + 1 + (d + 1) = (t + 1 + d) + 1 by omega]
          dsimp only [cdpState]
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
          exact ihd (by omega)
      exact haux d₀ le_rfl
    exact ⟨t + 1 + d₀, hd₀, hcnt⟩

private theorem fair_reaches_P2 {sched : ℕ → Bool} (hfair : IsFair sched) :
    ∀ n : ℕ, ∃ t : ℕ, sched t = false ∧ (cdpState sched t).2 = n := by
  intro n
  induction n with
  | zero =>
    obtain ⟨t, _, ht⟩ := hfair.2 0
    have hex : ∃ s, sched s = false := ⟨t, ht⟩
    let s₀ := Nat.find hex
    have hs₀ : sched s₀ = false := Nat.find_spec hex
    have hcnt : (cdpState sched s₀).2 = 0 := by
      have haux : ∀ m ≤ s₀, (cdpState sched m).2 = 0 := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          have hlt : m < s₀ := by omega
          have htrue : sched m = true := by
            cases hsm : sched m
            · exact absurd hsm (Nat.find_min hex hlt)
            · rfl
          dsimp only [cdpState]
          simp only [htrue, ↓reduceIte]
          exact ihm (by omega)
      exact haux s₀ le_rfl
    exact ⟨s₀, hs₀, hcnt⟩
  | succ n ih =>
    obtain ⟨t, ht, htn⟩ := ih
    obtain ⟨u, hu_ge, hu⟩ := hfair.2 (t + 1)
    have hex : ∃ d, sched (t + 1 + d) = false := ⟨u - (t + 1), by
      have : t + 1 + (u - (t + 1)) = u := by omega
      rwa [this]⟩
    let d₀ := Nat.find hex
    have hd₀ : sched (t + 1 + d₀) = false := Nat.find_spec hex
    have hcnt : (cdpState sched (t + 1 + d₀)).2 = n + 1 := by
      have hbase : (cdpState sched (t + 1)).2 = n + 1 := by
        dsimp only [cdpState]; simp only [ht, Bool.false_eq_true, ↓reduceIte, htn]
      have haux : ∀ d ≤ d₀, (cdpState sched (t + 1 + d)).2 = n + 1 := by
        intro d hd
        induction d with
        | zero => exact hbase
        | succ d ihd =>
          have hlt : d < d₀ := by omega
          have htrue : sched (t + 1 + d) = true := by
            cases hsm : sched (t + 1 + d)
            · exact absurd hsm (Nat.find_min hex hlt)
            · rfl
          rw [show t + 1 + (d + 1) = (t + 1 + d) + 1 by omega]
          dsimp only [cdpState]
          simp only [htrue, ↓reduceIte]
          exact ihd (by omega)
      exact haux d₀ le_rfl
    exact ⟨t + 1 + d₀, hd₀, hcnt⟩

/-- **Algorithm 1 (`CDP`) Termination and Correctness (`main.tex:93-127`)**:
for any equality-free first-order formula `Φ` with the finite model property and any fair schedule
`sched`, Algorithm 1 halts in finitely many steps and outputs `some true` iff `Φ` is valid. -/
theorem cdp_terminates_and_correct_of_eqFree_fmp {Φ : RawFormula} (hEq : EqFree Φ)
    (hFMP : (∀ (M : Type) (I : ℕ → List M → Prop) (v : ℕ → M), Φ.Realize I v) ↔ Φ.FinValid)
    {sched : ℕ → Bool} (hfair : IsFair sched) :
    (∃ (T : ℕ) (b : Bool), cdpRunUpTo Φ sched T = some b) ∧
    (∀ (T : ℕ) (b : Bool), cdpRunUpTo Φ sched T = some b →
      (b = true ↔ ∀ (M : Type) (I : ℕ → List M → Prop) (v : ℕ → M), Φ.Realize I v)) := by
  constructor
  · by_cases hval : ∀ (M : Type) (I : ℕ → List M → Prop) (v : ℕ → M), Φ.Realize I v
    · obtain ⟨k, hk⟩ := (exists_cdpCheckProof_iff Φ).mpr
        ((validProofOf_iff_foValid_of_eqFree hEq).mpr hval)
      obtain ⟨t, ht, htk⟩ := fair_reaches_P1 hfair k
      have hst : cdpStep Φ sched t = some true := by
        dsimp only [cdpStep]
        simp only [ht, htk, hk, ↓reduceIte]
      obtain ⟨b', hb'⟩ := cdpRunUpTo_halts_of_step hst
      exact ⟨t + 1, b', hb'⟩
    · have hnfin : ¬ Φ.FinValid := fun hf => hval (hFMP.mpr hf)
      obtain ⟨n, hn⟩ := (exists_cdpCheckCountermodel_iff Φ).mpr hnfin
      obtain ⟨t, ht, htn⟩ := fair_reaches_P2 hfair n
      have hst : cdpStep Φ sched t = some false := by
        dsimp only [cdpStep]
        simp only [ht, Bool.false_eq_true, htn, hn, ↓reduceIte]
      obtain ⟨b', hb'⟩ := cdpRunUpTo_halts_of_step hst
      exact ⟨t + 1, b', hb'⟩
  · intro T b hb
    cases b with
    | true =>
      exact iff_of_true rfl (cdp_sound.1 hb)
    | false =>
      refine iff_of_false (by decide) fun hval => ?_
      exact cdp_sound.2 hb (hFMP.mp hval)

/-- **Necessity of Fair Scheduling (`main.tex:112`)**: unfair schedules can diverge indefinitely,
both on valid formulas when `P₁` is starved and on invalid formulas when `P₂` is starved. -/
theorem cdp_unfair_diverges :
    (∀ T : ℕ, cdpRunUpTo RawFormula.verum (fun _ => false) T = none) ∧
    (∀ T : ℕ, cdpRunUpTo RawFormula.falsum (fun _ => true) T = none) := by
  constructor
  · intro T
    induction T with
    | zero => rfl
    | succ T ih =>
      simp only [cdpRunUpTo, ih, cdpStep, Bool.false_eq_true, ↓reduceIte]
      have hfc : cdpCheckCountermodel RawFormula.verum (cdpState (fun _ => false) T).2 = false := by
        cases hc : cdpCheckCountermodel RawFormula.verum (cdpState (fun _ => false) T).2
        · rfl
        · have hnfin := (exists_cdpCheckCountermodel_iff RawFormula.verum).mp ⟨_, hc⟩
          exact False.elim (hnfin fun _ _ _ _ _ => by simp)
      simp only [hfc, Bool.false_eq_true, ↓reduceIte]
  · intro T
    induction T with
    | zero => rfl
    | succ T ih =>
      simp only [cdpRunUpTo, ih, cdpStep, ↓reduceIte]
      have hfp : cdpCheckProof RawFormula.falsum (cdpState (fun _ => true) T).1 = false := by
        cases hp : cdpCheckProof RawFormula.falsum (cdpState (fun _ => true) T).1
        · rfl
        · obtain ⟨pf, hpf⟩ := (exists_cdpCheckProof_iff RawFormula.falsum).mp ⟨_, hp⟩
          exact False.elim (validProofOf_sound hpf (M := Unit) (fun _ _ => False) (fun _ => ()))
      simp only [hfp, Bool.false_eq_true, ↓reduceIte]

/-- **Main Decision Procedure Theorem (`main.tex:93-127`, Theorem for all 15 Modal Cube Logics)**:
for every modal system `S` among the 15 Modal Cube logics, every `φ : Unimodal.Proposition ℕ`,
and every fair schedule `sched`, Algorithm 1 (`CDP`) applied to `rawModalSentence S φ` terminates
and returns `some true` iff `φ` is valid in `S`. -/
theorem ModalSystem.cdp_decides (S : ModalSystem) (φ : Unimodal.Proposition ℕ)
    {sched : ℕ → Bool} (hfair : IsFair sched) :
    (∃ (T : ℕ) (b : Bool), cdpRunUpTo (rawModalSentence S φ) sched T = some b) ∧
    (∀ (T : ℕ) (b : Bool), cdpRunUpTo (rawModalSentence S φ) sched T = some b →
      (b = true ↔ ∀ (World : Type), φ ∈ S.cslibLogic World ℕ)) := by
  have h := cdp_terminates_and_correct_of_eqFree_fmp
    (eqFree_rawModalSentence S φ) (S.rawFOValid_iff_rawFinValid φ) hfair
  refine ⟨h.1, fun T b hb => (h.2 T b hb).trans (S.valid_iff_rawFOValid φ).symm⟩

/-! ### Formal Computable Decidability of All 15 Modal Cube Logics (Post's Theorem) -/

/-- Validity of Gödel-coded modal formulas in `S` is recursively enumerable (`P₁`). -/
theorem ModalSystem.rePred_valid_code (S : ModalSystem) :
    REPred fun n : ℕ => ∀ (World : Type), propOfNat n ∈ S.cslibLogic World ℕ :=
  (rePred_validProofOf.comp (primrec_rawModalSentence_nat S).to_comp).of_eq fun n => by
    rw [validProofOf_iff_foValid_of_eqFree (eqFree_rawModalSentence S (propOfNat n)),
      ← S.valid_iff_rawFOValid]

/-- Non-validity of Gödel-coded modal formulas in `S` is recursively enumerable (`P₂` + FMP). -/
theorem ModalSystem.rePred_not_valid_code (S : ModalSystem) :
    REPred fun n : ℕ => ¬ ∀ (World : Type), propOfNat n ∈ S.cslibLogic World ℕ :=
  (RawFormula.rePred_not_finValid.comp (primrec_rawModalSentence_nat S).to_comp).of_eq fun n => by
    rw [← S.rawFOValid_iff_rawFinValid, ← S.valid_iff_rawFOValid]

/-- **Decidability of All 15 Normal Modal Logics (over `ℕ` Gödel codes)**:
combining r.e. proof search (`rePred_valid_code`) and r.e. finite countermodel search
(`rePred_not_valid_code`) via Post's theorem (`ComputablePred.computable_iff_re_compl_re'`). -/
theorem ModalSystem.computablePred_valid_code (S : ModalSystem) :
    ComputablePred fun n : ℕ => ∀ (World : Type), propOfNat n ∈ S.cslibLogic World ℕ :=
  ComputablePred.computable_iff_re_compl_re'.mpr
    ⟨S.rePred_valid_code, S.rePred_not_valid_code⟩

/-- **Decidability of All 15 Normal Modal Logics (on `Unimodal.Proposition ℕ`)**:
validity in every system `S : ModalSystem` is a `ComputablePred` under `unimodalPropPrimcodable`. -/
theorem ModalSystem.computablePred_valid (S : ModalSystem) :
    @ComputablePred (Unimodal.Proposition ℕ) unimodalPropPrimcodable
      fun φ => ∀ (World : Type), φ ∈ S.cslibLogic World ℕ := by
  let _ : Primcodable (Unimodal.Proposition ℕ) := unimodalPropPrimcodable
  have henc : Computable propToNat := by
    have h : Computable (Encodable.encode : Unimodal.Proposition ℕ → ℕ) := Computable.encode
    refine h.of_eq fun φ => ?_
    change Encodable.encode (propToNat φ) = propToNat φ
    simp [Encodable.encode_nat]
  exact (S.computablePred_valid_code.comp henc).of_eq fun φ => by
    simp only [propOfNat_propToNat]

end Papers.arxiv_2112_14605
