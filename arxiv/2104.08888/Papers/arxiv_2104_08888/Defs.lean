module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surdive Atamewoue Tsafack, Ogadoa
   Amassayoga, Babatunde Onasanya, Yuming Feng, "Existence theorem of finite Krasner
   hyperfields", arXiv:2104.08888 (v1), https://arxiv.org/abs/2104.08888. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Definitions for Finite Krasner Hyperfields (`arXiv:2104.08888v1`)

Core paper-faithful algebraic predicates on canonical `PaperLib.Algebra.Hyperstructure`
carriers (`HyperAdd`, `Hyperop`, `Mul`) for Section 2 (`Definitions 2.1–2.8`) together with the
explicit 5-element carrier `FiveElt` of `Example 2.10` (`lines 150–175`).
-/

public section

namespace Papers.arxiv_2104_08888

/-! ### Section 2.1: Hypergroupoids, Semihypergroups, Quasihypergroups, and Hypergroups -/

/-- A hypergroupoid `(H, ⊕)` is a nonempty carrier equipped with a total binary hyperoperation
`⊕ : H × H → 𝒫*(H)` (`Section 2`, `line 101`). -/
@[expose] def IsHypergroupoid (H : Type*) [HyperAdd H] : Prop :=
  Nonempty H ∧ Hyperop.IsTotal (HyperAdd.hadd (H := H))

/-- Definitional unfolding of `IsHypergroupoid`. -/
lemma isHypergroupoid_def (H : Type*) [HyperAdd H] :
    IsHypergroupoid H = (Nonempty H ∧ Hyperop.IsTotal (HyperAdd.hadd (H := H))) := rfl

/-- A hypergroupoid `(H, ⊕)` is a semihypergroup when `(a ⊕ b) ⊕ c = a ⊕ (b ⊕ c)` for all
`a, b, c ∈ H` (`Definition 2.1`, `lines 102–104`). -/
@[expose] def IsSemihypergroup (H : Type*) [HyperAdd H] : Prop :=
  IsHypergroupoid H ∧ Hyperop.IsAssoc (HyperAdd.hadd (H := H))

/-- Definitional unfolding of `IsSemihypergroup`. -/
lemma isSemihypergroup_def (H : Type*) [HyperAdd H] :
    IsSemihypergroup H = (IsHypergroupoid H ∧ Hyperop.IsAssoc (HyperAdd.hadd (H := H))) := rfl

/-- A hypergroupoid `(H, ⊕)` is a quasihypergroup when `a ⊕ H = H ⊕ a = H` for all `a ∈ H`
(`Definition 2.2`, `lines 106–108`). -/
@[expose] def IsQuasihypergroup (H : Type*) [HyperAdd H] : Prop :=
  IsHypergroupoid H ∧ Hyperop.IsReproductive (HyperAdd.hadd (H := H))

/-- Definitional unfolding of `IsQuasihypergroup`. -/
lemma isQuasihypergroup_def (H : Type*) [HyperAdd H] :
    IsQuasihypergroup H =
      (IsHypergroupoid H ∧ Hyperop.IsReproductive (HyperAdd.hadd (H := H))) := rfl

/-- A hypergroupoid `(H, ⊕)` is a hypergroup when it is both a semihypergroup and a
quasihypergroup (`Definition 2.3`, `lines 109–111`). -/
@[expose] def IsHypergroup (H : Type*) [HyperAdd H] : Prop :=
  IsSemihypergroup H ∧ IsQuasihypergroup H

/-- Definitional unfolding of `IsHypergroup`. -/
lemma isHypergroup_def (H : Type*) [HyperAdd H] :
    IsHypergroup H = (IsSemihypergroup H ∧ IsQuasihypergroup H) := rfl

/-! ### Section 2.2: Canonical Hypergroups (`Definition 2.4`) -/

/-- `(R, ⊕)` is a canonical hypergroup in the sense of `Definition 2.4`
(``, `lines 112–119`) when `⊕` is total, associative, commutative,
admits a scalar identity `z₀` (`z₀ ⊕ x = {x}`), unique additive opposites `x'` (`z₀ ∈ x ⊕ x'`),
and satisfies reversibility (`z ∈ x ⊕ y → y ∈ x' ⊕ z ∧ x ∈ z ⊕ y'`). -/
@[expose] def IsCanonicalHypergroup (R : Type*) [HyperAdd R] : Prop :=
  Hyperop.IsTotal (HyperAdd.hadd (H := R)) ∧ Hyperop.IsAssoc (HyperAdd.hadd (H := R)) ∧
    Hyperop.IsComm (HyperAdd.hadd (H := R)) ∧ ∃ z₀ : R,
      (∀ x : R, HyperAdd.hadd z₀ x = {x}) ∧
        (∀ x : R, ∃! x' : R, z₀ ∈ HyperAdd.hadd x x') ∧
          (∀ x y z x' y' : R, z₀ ∈ HyperAdd.hadd x x' → z₀ ∈ HyperAdd.hadd y y' →
            z ∈ HyperAdd.hadd x y → y ∈ HyperAdd.hadd x' z ∧ x ∈ HyperAdd.hadd z y')

/-- Definitional unfolding of `IsCanonicalHypergroup`. -/
lemma isCanonicalHypergroup_def (R : Type*) [HyperAdd R] :
    IsCanonicalHypergroup R =
      (Hyperop.IsTotal (HyperAdd.hadd (H := R)) ∧ Hyperop.IsAssoc (HyperAdd.hadd (H := R)) ∧
        Hyperop.IsComm (HyperAdd.hadd (H := R)) ∧ ∃ z₀ : R,
          (∀ x : R, HyperAdd.hadd z₀ x = {x}) ∧
            (∀ x : R, ∃! x' : R, z₀ ∈ HyperAdd.hadd x x') ∧
              (∀ x y z x' y' : R, z₀ ∈ HyperAdd.hadd x x' → z₀ ∈ HyperAdd.hadd y y' →
                z ∈ HyperAdd.hadd x y → y ∈ HyperAdd.hadd x' z ∧ x ∈ HyperAdd.hadd z y')) := rfl

/-! ### Section 2.3: Absorbing Zero, Krasner Hyperrings, and Krasner Hyperfields -/

/-- An element `z₀` is bilaterally absorbing for multiplication when `x * z₀ = z₀ * x = z₀` for
all `x` (`Definition 2.6`, `lines 125–127`). -/
@[expose] def IsBilaterallyAbsorbing {R : Type*} (mul : R → R → R) (z₀ : R) : Prop :=
  ∀ x : R, mul x z₀ = z₀ ∧ mul z₀ x = z₀

/-- Definitional unfolding of `IsBilaterallyAbsorbing`. -/
lemma isBilaterallyAbsorbing_def {R : Type*} (mul : R → R → R) (z₀ : R) :
    IsBilaterallyAbsorbing mul z₀ = ∀ x : R, mul x z₀ = z₀ ∧ mul z₀ x = z₀ := rfl

/-- `(R, ⊕, ·)` is a Krasner hyperring (`Definition 2.7`, `lines 129–134`) when `(R, ⊕)` is a
canonical hypergroup with additive identity `z₀`, `(R, ·)` is a semigroup with `z₀` bilaterally
absorbing, and `·` distributes bilaterally over `⊕`. -/
@[expose] def IsKrasnerHyperring (R : Type*) [HyperAdd R] [Mul R] : Prop :=
  Hyperop.IsTotal (HyperAdd.hadd (H := R)) ∧ Hyperop.IsAssoc (HyperAdd.hadd (H := R)) ∧
    Hyperop.IsComm (HyperAdd.hadd (H := R)) ∧ ∃ z₀ : R,
      (∀ x : R, HyperAdd.hadd z₀ x = {x}) ∧
        (∀ x : R, ∃! x' : R, z₀ ∈ HyperAdd.hadd x x') ∧
          (∀ x y z x' y' : R, z₀ ∈ HyperAdd.hadd x x' → z₀ ∈ HyperAdd.hadd y y' →
            z ∈ HyperAdd.hadd x y → y ∈ HyperAdd.hadd x' z ∧ x ∈ HyperAdd.hadd z y') ∧
            (∀ a b c : R, (a * b) * c = a * (b * c)) ∧
              IsBilaterallyAbsorbing (R := R) (· * ·) z₀ ∧
                Hyperop.IsDistributive (HyperAdd.hadd (H := R)) (· * ·)

/-- Definitional unfolding of `IsKrasnerHyperring`. -/
lemma isKrasnerHyperring_def (R : Type*) [HyperAdd R] [Mul R] :
    IsKrasnerHyperring R =
      (Hyperop.IsTotal (HyperAdd.hadd (H := R)) ∧ Hyperop.IsAssoc (HyperAdd.hadd (H := R)) ∧
        Hyperop.IsComm (HyperAdd.hadd (H := R)) ∧ ∃ z₀ : R,
          (∀ x : R, HyperAdd.hadd z₀ x = {x}) ∧
            (∀ x : R, ∃! x' : R, z₀ ∈ HyperAdd.hadd x x') ∧
              (∀ x y z x' y' : R, z₀ ∈ HyperAdd.hadd x x' → z₀ ∈ HyperAdd.hadd y y' →
                z ∈ HyperAdd.hadd x y → y ∈ HyperAdd.hadd x' z ∧ x ∈ HyperAdd.hadd z y') ∧
                (∀ a b c : R, (a * b) * c = a * (b * c)) ∧
                  IsBilaterallyAbsorbing (R := R) (· * ·) z₀ ∧
                    Hyperop.IsDistributive (HyperAdd.hadd (H := R)) (· * ·)) := rfl

/-- `(R, ⊕, ·, 0, 1)` is a commutative Krasner hyperring with unit element (`lines 136–137`). -/
@[expose] def IsCommKrasnerHyperring (R : Type*) [HyperAdd R] [Mul R] : Prop :=
  IsKrasnerHyperring R ∧ (∀ a b : R, a * b = b * a) ∧
    ∃ u₁ : R, ∀ a : R, u₁ * a = a ∧ a * u₁ = a

/-- Definitional unfolding of `IsCommKrasnerHyperring`. -/
lemma isCommKrasnerHyperring_def (R : Type*) [HyperAdd R] [Mul R] :
    IsCommKrasnerHyperring R =
      (IsKrasnerHyperring R ∧ (∀ a b : R, a * b = b * a) ∧
        ∃ u₁ : R, ∀ a : R, u₁ * a = a ∧ a * u₁ = a) := rfl

/-- `(R, ⊕, ·, 0, 1)` is a Krasner hyperfield (`Definition 2.8`, `lines 137–139`) when it is a
commutative Krasner hyperring with unit `u₁` such that `(R \ {z₀}, ·, u₁)` is a group. -/
@[expose] def IsKrasnerHyperfield (R : Type*) [HyperAdd R] [Mul R] : Prop :=
  Hyperop.IsTotal (HyperAdd.hadd (H := R)) ∧ Hyperop.IsAssoc (HyperAdd.hadd (H := R)) ∧
    Hyperop.IsComm (HyperAdd.hadd (H := R)) ∧ ∃ z₀ u₁ : R,
      (∀ x : R, HyperAdd.hadd z₀ x = {x}) ∧
        (∀ x : R, ∃! x' : R, z₀ ∈ HyperAdd.hadd x x') ∧
          (∀ x y z x' y' : R, z₀ ∈ HyperAdd.hadd x x' → z₀ ∈ HyperAdd.hadd y y' →
            z ∈ HyperAdd.hadd x y → y ∈ HyperAdd.hadd x' z ∧ x ∈ HyperAdd.hadd z y') ∧
            (∀ a b c : R, (a * b) * c = a * (b * c)) ∧
              IsBilaterallyAbsorbing (R := R) (· * ·) z₀ ∧
                Hyperop.IsDistributive (HyperAdd.hadd (H := R)) (· * ·) ∧
                  (∀ a b : R, a * b = b * a) ∧ (∀ a : R, u₁ * a = a ∧ a * u₁ = a) ∧
                    u₁ ≠ z₀ ∧ (∀ x y : R, x ≠ z₀ → y ≠ z₀ → x * y ≠ z₀) ∧
                      (∀ x : R, x ≠ z₀ → ∃ y : R, y ≠ z₀ ∧ x * y = u₁ ∧ y * x = u₁)

/-- Definitional unfolding of `IsKrasnerHyperfield`. -/
lemma isKrasnerHyperfield_def (R : Type*) [HyperAdd R] [Mul R] :
    IsKrasnerHyperfield R =
      (Hyperop.IsTotal (HyperAdd.hadd (H := R)) ∧ Hyperop.IsAssoc (HyperAdd.hadd (H := R)) ∧
        Hyperop.IsComm (HyperAdd.hadd (H := R)) ∧ ∃ z₀ u₁ : R,
          (∀ x : R, HyperAdd.hadd z₀ x = {x}) ∧
            (∀ x : R, ∃! x' : R, z₀ ∈ HyperAdd.hadd x x') ∧
              (∀ x y z x' y' : R, z₀ ∈ HyperAdd.hadd x x' → z₀ ∈ HyperAdd.hadd y y' →
                z ∈ HyperAdd.hadd x y → y ∈ HyperAdd.hadd x' z ∧ x ∈ HyperAdd.hadd z y') ∧
                (∀ a b c : R, (a * b) * c = a * (b * c)) ∧
                  IsBilaterallyAbsorbing (R := R) (· * ·) z₀ ∧
                    Hyperop.IsDistributive (HyperAdd.hadd (H := R)) (· * ·) ∧
                      (∀ a b : R, a * b = b * a) ∧ (∀ a : R, u₁ * a = a ∧ a * u₁ = a) ∧
                        u₁ ≠ z₀ ∧ (∀ x y : R, x ≠ z₀ → y ≠ z₀ → x * y ≠ z₀) ∧
                          (∀ x : R, x ≠ z₀ →
                            ∃ y : R, y ≠ z₀ ∧ x * y = u₁ ∧ y * x = u₁)) := rfl

/-! ### Section 2.4: Explicit 5-Element Carrier of `Example 2.10` (`lines 150–175`) -/

/-- Explicit 5-element carrier `F = {0, 1, a, b, c}` of `Example 2.10` (`lines 150–175`). -/
inductive FiveElt : Type
  | zero : FiveElt
  | one : FiveElt
  | a : FiveElt
  | b : FiveElt
  | c : FiveElt
  deriving DecidableEq

namespace FiveElt

/-- Canonical embedding `FiveElt → Fin 5`. -/
@[expose] def toFin : FiveElt → Fin 5
  | .zero => 0 | .one => 1 | .a => 2 | .b => 3 | .c => 4

/-- Canonical inverse `Fin 5 → FiveElt`. -/
@[expose] def ofFin : Fin 5 → FiveElt
  | 0 => .zero | 1 => .one | 2 => .a | 3 => .b | _ => .c

/-- Explicit hyperaddition table of `Example 2.10` (`lines 153–160`) as a `Finset FiveElt`. -/
@[expose] def haddFinset : FiveElt → FiveElt → Finset FiveElt
  | .zero, x | x, .zero => {x}
  | .one, .one => {.one}
  | .one, .a | .a, .one => {.one, .a}
  | .one, .b | .b, .one => {.zero, .one, .a, .b, .c}
  | .one, .c | .c, .one => {.one, .c}
  | .a, .a => {.a}
  | .a, .b | .b, .a => {.a, .b}
  | .a, .c | .c, .a => {.zero, .one, .a, .b, .c}
  | .b, .b => {.b}
  | .b, .c | .c, .b => {.b, .c}
  | .c, .c => {.c}

/-- Explicit multiplication table of `Example 2.10` (`lines 164–171`). -/
@[expose] def mulTable : FiveElt → FiveElt → FiveElt
  | .zero, _ | _, .zero => .zero
  | .one, x | x, .one => x
  | .a, .a => .b
  | .a, .b | .b, .a => .c
  | .a, .c | .c, .a => .one
  | .b, .b => .one
  | .b, .c | .c, .b => .a
  | .c, .c => .b

/-- Additive opposite map in `Example 2.10` (`1' = b`, `a' = c`, `0' = 0`). -/
@[expose] def negTable : FiveElt → FiveElt
  | .zero => .zero | .one => .b | .a => .c | .b => .one | .c => .a

/-- Multiplicative inverse in `Example 2.10` (`a⁻¹ = c`, `b⁻¹ = b`, `1⁻¹ = 1`, `0⁻¹ = 0`). -/
@[expose] def invTable : FiveElt → FiveElt
  | .zero => .zero | .one => .one | .a => .c | .b => .b | .c => .a

instance instZero : Zero FiveElt := ⟨.zero⟩
instance instOne : One FiveElt := ⟨.one⟩
instance instNeg : Neg FiveElt := ⟨negTable⟩
instance instInv : Inv FiveElt := ⟨invTable⟩
instance instMul : Mul FiveElt := ⟨mulTable⟩
instance instHyperAdd : HyperAdd FiveElt := ⟨fun x y ↦ (haddFinset x y : Set FiveElt)⟩

/-- Definitional characterization of hyperaddition membership in `FiveElt`. -/
@[simp, grind =] theorem mem_hadd_iff (x y z : FiveElt) :
    z ∈ HyperAdd.hadd x y ↔ z ∈ haddFinset x y := Iff.rfl

/-- Constructor form of `0 : FiveElt`. -/
@[grind =] theorem zero_eq : FiveElt.zero = (0 : FiveElt) := rfl

/-- Constructor form of `1 : FiveElt`. -/
@[grind =] theorem one_eq : FiveElt.one = (1 : FiveElt) := rfl

end FiveElt

end Papers.arxiv_2104_08888
