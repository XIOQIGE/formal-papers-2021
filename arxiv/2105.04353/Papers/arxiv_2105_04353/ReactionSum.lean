/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linard Hoessly, Carsten Wiuf, Panqiu Xia,
   "On the sum of chemical reactions", arXiv:2105.04353, https://arxiv.org/abs/2105.04353, DOI:
   https://doi.org/10.1017/S0956792522000146. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Binary Reaction Sums, Stoichiometric Quotients, and Strict Cancellation

Lean 4 formalization under standard Lean axioms of the binary reaction sum, monoid
structure, special loci and order bounds, net stoichiometric gain and uniqueness
characterizations, stoichiometric quotient group, and strict-order cancellation laws from the
first half of Section 2 (`Algebra on $\N_0^n \times \N_0^n$`, ``, lines 174–276)
of Linard Hoessly, Carsten Wiuf, and Panqiu Xia, *"On the sum of chemical reactions"*
(`sum_arxiv.tex`).

All constructions are modeled directly on the canonical Mathlib carriers `Fin n → ℕ`,
`Fin n → ℤ`, and `(Fin n → ℕ) × (Fin n → ℕ)` with their standard `Pi` and `Prod` instances.

## Main declarations

* **Integer embedding & strict coordinatewise order**: `ReactionNetwork.toIntVec`,
  `ReactionNetwork.CoordStrictLt` (`≪`).
* **Reaction sum & monoid**: `ReactionNetwork.rsum` (`⊕ᵣ`), `ReactionNetwork.toIntVec_rsum_fst`,
  `ReactionNetwork.toIntVec_rsum_snd`, `ReactionNetwork.rsum_assoc`, `ReactionNetwork.zero_rsum`,
  `ReactionNetwork.rsum_zero`, `ReactionNetwork.ReactionSumMonoid`,
  `ReactionNetwork.exists_rsum_ne_comm`, `ReactionNetwork.not_commutative_rsum`,
  `ReactionNetwork.ReactionSumMonoid.not_commutative_add`.
* **Special loci & bounds**: `ReactionNetwork.rsum_of_fst_eq_zero`,
  `ReactionNetwork.rsum_of_snd_eq_zero`, `ReactionNetwork.rsum_of_diag`,
  `ReactionNetwork.fst_snd_le_rsum`, `ReactionNetwork.rsum_le_add`,
  `ReactionNetwork.rsum_eq_fst_snd_iff`, `ReactionNetwork.rsum_eq_add_iff`.
* **Net gain & uniqueness**: `ReactionNetwork.netGain`, `ReactionNetwork.netGain_rsum`,
  `ReactionNetwork.rsum_fst_le_iff`, `ReactionNetwork.rsum_snd_le_iff`,
  `ReactionNetwork.eq_rsum_of_netGain_and_fst_le`,
  `ReactionNetwork.eq_rsum_of_netGain_and_snd_le`.
* **Equivalence & quotient group**: `ReactionNetwork.ReactionEquiv` (`≈ᵣ`),
  `ReactionNetwork.reactionEquiv_iff_add_eq`, `ReactionNetwork.reactionEquiv_zero_iff`,
  `ReactionNetwork.reactionSetoid`, `ReactionNetwork.ReactionQuotient`,
  `ReactionNetwork.ReactionEquiv.rsum`, `ReactionNetwork.reactionQuotientAddEquiv`.
* **Strict-order cancellation**: `ReactionNetwork.rsum_right_cancel_of_coordStrictLt`,
  `ReactionNetwork.rsum_left_cancel_of_coordStrictLt`,
  `ReactionNetwork.erratum_exists_rsum_left_not_cancel_of_coordStrictLt`,
  `ReactionNetwork.exists_rsum_right_not_cancel_of_le`,
  `ReactionNetwork.exists_rsum_left_not_cancel_of_le`.

## Source correspondence

`sum_arxiv.tex`, Section 2 (``, lines 174–276):
* Lines 176–178: `toIntVec`, `CoordStrictLt` (`≪`).
* `` (lines 179–183): `rsum`, `toIntVec_rsum_fst`, `toIntVec_rsum_snd`.
* `` (lines 185–202): `rsum_assoc`, `zero_rsum`, `rsum_zero`, `ReactionSumMonoid`,
  `exists_rsum_ne_comm`, `not_commutative_rsum`, `ReactionSumMonoid.not_commutative_add`.
* ``, `` (lines 205–215): `rsum_of_fst_eq_zero`,
  `rsum_of_snd_eq_zero`, `rsum_of_diag`, `fst_snd_le_rsum`, `rsum_le_add`,
  `rsum_eq_fst_snd_iff`, `rsum_eq_add_iff`.
* ``, ``–`` (lines 219–236):
  `netGain`, `netGain_rsum`, `rsum_fst_le_iff`, `rsum_snd_le_iff`,
  `eq_rsum_of_netGain_and_fst_le`, `eq_rsum_of_netGain_and_snd_le`.
* `` (lines 240–250): `ReactionEquiv`, `reactionSetoid`, `ReactionQuotient`,
  `ReactionEquiv.rsum`, `instAddCommGroupReactionQuotient`, `reactionQuotientAddEquiv`.
* ``, ``, `` (lines 255–276):
  `rsum_right_cancel_of_coordStrictLt`, `rsum_left_cancel_of_coordStrictLt`,
  `exists_rsum_right_not_cancel_of_le`, `exists_rsum_left_not_cancel_of_le`,
  `erratum_exists_rsum_left_not_cancel_of_coordStrictLt`.

## Formalization Notes

1. **Line 261 (``, ``)**: Property (ii) writes $y_1 \ll y_2'$ for
   left cancellation $r_2 \oplus r_1 = r_2 \oplus \widetilde{r}_1 \implies r_1 = \widetilde{r}_1$,
   inverting the inequality direction from swap-duality with (i). For $n \ge 1$, taking
   $r_2 = (0, 2 \cdot \mathbf{1})$, $r_1 = (0, \mathbf{1})$, and
   $\widetilde{r}_1 = (\mathbf{1}, 2 \cdot \mathbf{1})$ gives genuine reactions satisfying
   $r_2 \oplus r_1 = (0, 3 \cdot \mathbf{1}) = r_2 \oplus \widetilde{r}_1$ and both
   $y_1 \ll y_2'$ and $\widetilde{y}_1 \ll y_2'$, while $r_1 \neq \widetilde{r}_1$
   (`erratum_exists_rsum_left_not_cancel_of_coordStrictLt`). The sharp dual condition is
   $y_2' \ll y_1$ (`r₂.2 ≪ r₁.1`), proved in `rsum_left_cancel_of_coordStrictLt`.
-/

@[expose] public section

namespace Papers.arxiv_2105_04353
namespace ReactionNetwork

/-! ### Coordinatewise integer embedding and strict coordinatewise order -/

section Orders

variable {n : ℕ}

/-- Coordinatewise cast of a stoichiometric vector in `Fin n → ℕ` into `Fin n → ℤ`. -/
def toIntVec (x : Fin n → ℕ) : Fin n → ℤ := fun i ↦ (x i : ℤ)

lemma toIntVec_def (x : Fin n → ℕ) : toIntVec x = fun i ↦ (x i : ℤ) := rfl
@[simp, grind =] lemma toIntVec_apply (x : Fin n → ℕ) (i : Fin n) : toIntVec x i = (x i : ℤ) := rfl
@[simp, grind =] lemma toIntVec_zero : toIntVec (0 : Fin n → ℕ) = 0 := by ext i; simp

@[simp, grind =] lemma toIntVec_add (x y : Fin n → ℕ) :
    toIntVec (x + y) = toIntVec x + toIntVec y := by ext i; simp [Nat.cast_add]

@[simp, grind =] lemma toIntVec_mul (x y : Fin n → ℕ) :
    toIntVec (x * y) = toIntVec x * toIntVec y := by ext i; simp [Nat.cast_mul]

@[simp, grind =] lemma toIntVec_natCast (k : ℕ) :
    toIntVec (k : Fin n → ℕ) = (k : Fin n → ℤ) := by ext i; simp

@[grind =] lemma toIntVec_nsmul (k : ℕ) (x : Fin n → ℕ) :
    toIntVec (k • x) = k • toIntVec x := by
  ext i; simp only [toIntVec_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

@[simp, grind =] lemma toIntVec_le_iff {x y : Fin n → ℕ} :
    toIntVec x ≤ toIntVec y ↔ x ≤ y := by simp [Pi.le_def]

/-- `toIntVec` is injective on `Fin n → ℕ`. -/
lemma toIntVec_injective (n : ℕ) : Function.Injective (@toIntVec n) := fun _ _ h ↦
  funext fun i ↦ Int.ofNat.inj (congr_fun h i)

@[simp, grind =] lemma toIntVec_inj {x y : Fin n → ℕ} : toIntVec x = toIntVec y ↔ x = y :=
  (toIntVec_injective n).eq_iff

@[simp, grind =] lemma toIntVec_sup (x y : Fin n → ℕ) :
    toIntVec (x ⊔ y) = toIntVec x ⊔ toIntVec y := by
  ext i; simp only [toIntVec_apply, Pi.sup_apply]; omega

@[simp, grind =] lemma toIntVec_inf (x y : Fin n → ℕ) :
    toIntVec (x ⊓ y) = toIntVec x ⊓ toIntVec y := by
  ext i; simp only [toIntVec_apply, Pi.inf_apply]; omega

@[simp] lemma toIntVec_nonneg (x : Fin n → ℕ) : 0 ≤ toIntVec x := fun i ↦ Int.natCast_nonneg (x i)

/-- Truncated natural-number vector subtraction casts to `0 ⊔ (toIntVec x - toIntVec y)`. -/
lemma toIntVec_sub (x y : Fin n → ℕ) : toIntVec (x - y) = 0 ⊔ (toIntVec x - toIntVec y) := by
  ext i; simp only [toIntVec_apply, Pi.sub_apply, Pi.sup_apply, Pi.zero_apply]
  change (↑(x i - y i) : ℤ) = max 0 ((x i : ℤ) - (y i : ℤ)); omega

end Orders

/-- Strict coordinatewise order `x ≪ y` on indexed tuples `ι → α`, requiring `x i < y i` for all
`i`. -/
def CoordStrictLt {ι α : Type*} [LT α] (x y : ι → α) : Prop := ∀ i, x i < y i

/-- Scoped notation `x ≪ y` for `CoordStrictLt x y`. -/
scoped infix:50 " ≪ " => CoordStrictLt

lemma coordStrictLt_def {ι α : Type*} [LT α] (x y : ι → α) :
    CoordStrictLt x y = ∀ i, x i < y i := rfl

@[simp, grind =]
lemma coordStrictLt_iff {ι α : Type*} [LT α] {x y : ι → α} : x ≪ y ↔ ∀ i, x i < y i := Iff.rfl

/-- Strict coordinatewise inequality implies coordinatewise non-strict inequality. -/
lemma CoordStrictLt.le {ι α : Type*} [Preorder α] {x y : ι → α} (h : x ≪ y) : x ≤ y :=
  fun i ↦ (h i).le

/-- Transitivity of strict coordinatewise inequality. -/
lemma CoordStrictLt.trans {ι α : Type*} [Preorder α] {x y z : ι → α}
    (hxy : x ≪ y) (hyz : y ≪ z) : x ≪ z :=
  fun i ↦ lt_trans (hxy i) (hyz i)

/-! ### Reaction sum operation and monoid structure -/

section RsumMonoid

variable {n : ℕ}

/-- Binary sum `r₁ ⊕ᵣ r₂` of two reactions `r₁, r₂ : (Fin n → ℕ) × (Fin n → ℕ)`, modeling the
overall reactant and product of executing `r₁` followed immediately by `r₂`. -/
def rsum (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) : (Fin n → ℕ) × (Fin n → ℕ) :=
  (fun i ↦ r₁.1 i + (r₂.1 i - r₁.2 i), fun i ↦ r₂.2 i + (r₁.2 i - r₂.1 i))

/-- Scoped left-associative notation `r₁ ⊕ᵣ r₂` for `rsum r₁ r₂`. -/
scoped infixl:65 " ⊕ᵣ " => rsum

lemma rsum_def (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) :
    rsum r₁ r₂ = (fun i ↦ r₁.1 i + (r₂.1 i - r₁.2 i), fun i ↦ r₂.2 i + (r₁.2 i - r₂.1 i)) := rfl

@[simp, grind =] lemma rsum_fst_apply (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n) :
    (r₁ ⊕ᵣ r₂).1 i = r₁.1 i + (r₂.1 i - r₁.2 i) := rfl

@[simp, grind =] lemma rsum_snd_apply (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n) :
    (r₁ ⊕ᵣ r₂).2 i = r₂.2 i + (r₁.2 i - r₂.1 i) := rfl

/-- Explicit pair formula for `(y₁, y₁') ⊕ᵣ (y₂, y₂')`. -/
@[grind =] lemma rsum_mk (y₁ y₁' y₂ y₂' : Fin n → ℕ) :
    (y₁, y₁') ⊕ᵣ (y₂, y₂') = (y₁ + (y₂ - y₁'), y₂' + (y₁' - y₂)) := rfl

/-- Exact `ℤ`-vector formula `y = y₁ + 0 ⊔ (y₂ - y₁')` for the reactant of `r₁ ⊕ᵣ r₂`. -/
theorem toIntVec_rsum_fst (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) :
    toIntVec (r₁ ⊕ᵣ r₂).1 = toIntVec r₁.1 + 0 ⊔ (toIntVec r₂.1 - toIntVec r₁.2) := by
  rw [← toIntVec_sub, ← toIntVec_add]; rfl

/-- Exact `ℤ`-vector formula `y' = y₂' + 0 ⊔ (y₁' - y₂)` for the product of `r₁ ⊕ᵣ r₂`. -/
theorem toIntVec_rsum_snd (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) :
    toIntVec (r₁ ⊕ᵣ r₂).2 = toIntVec r₂.2 + 0 ⊔ (toIntVec r₁.2 - toIntVec r₂.1) := by
  rw [← toIntVec_sub, ← toIntVec_add]; rfl

/-- Associativity of the reaction sum `⊕ᵣ` on `(Fin n → ℕ) × (Fin n → ℕ)`. -/
theorem rsum_assoc (r₁ r₂ r₃ : (Fin n → ℕ) × (Fin n → ℕ)) :
    (r₁ ⊕ᵣ r₂) ⊕ᵣ r₃ = r₁ ⊕ᵣ (r₂ ⊕ᵣ r₃) := by
  ext i <;> simp only [rsum_fst_apply, rsum_snd_apply] <;> omega

@[simp, grind =] theorem zero_rsum_zero (r : (Fin n → ℕ) × (Fin n → ℕ)) : 0 ⊕ᵣ r = r := by
  ext i <;> simp
@[simp, grind =] theorem rsum_zero_zero (r : (Fin n → ℕ) × (Fin n → ℕ)) : r ⊕ᵣ 0 = r := by
  ext i <;> simp

/-- Left identity `(0, 0) ⊕ᵣ r = r` for the reaction sum. -/
@[simp, grind =] theorem zero_rsum (r : (Fin n → ℕ) × (Fin n → ℕ)) : (0, 0) ⊕ᵣ r = r := by
  ext i <;> simp

/-- Right identity `r ⊕ᵣ (0, 0) = r` for the reaction sum. -/
@[simp, grind =] theorem rsum_zero (r : (Fin n → ℕ) × (Fin n → ℕ)) : r ⊕ᵣ (0, 0) = r := by
  ext i <;> simp

end RsumMonoid

/-- Type wrapper equipping `(Fin n → ℕ) × (Fin n → ℕ)` with its `AddMonoid` structure under `⊕ᵣ`
and identity `(0, 0)`, preserving standard componentwise addition on `Prod`. -/
@[ext]
structure ReactionSumMonoid (n : ℕ) where
  /-- Underlying reactant-product pair in `(Fin n → ℕ) × (Fin n → ℕ)`. -/
  toPair : (Fin n → ℕ) × (Fin n → ℕ)

/-- Canonical equivalence between `(Fin n → ℕ) × (Fin n → ℕ)` and `ReactionSumMonoid n`. -/
def ReactionSumMonoid.ofPair (n : ℕ) :
    ((Fin n → ℕ) × (Fin n → ℕ)) ≃ ReactionSumMonoid n where
  toFun r := ⟨r⟩
  invFun a := a.toPair
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma ReactionSumMonoid.toPair_ofPair {n : ℕ} (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    (ReactionSumMonoid.ofPair n r).toPair = r := rfl

@[simp]
lemma ReactionSumMonoid.ofPair_toPair {n : ℕ} (a : ReactionSumMonoid n) :
    ReactionSumMonoid.ofPair n a.toPair = a := rfl

/-- Zero element `⟨(0, 0)⟩` of `ReactionSumMonoid n`. -/
instance instZeroReactionSumMonoid (n : ℕ) : Zero (ReactionSumMonoid n) := ⟨⟨(0, 0)⟩⟩

/-- Addition `⟨a.toPair ⊕ᵣ b.toPair⟩` on `ReactionSumMonoid n`. -/
instance instAddReactionSumMonoid (n : ℕ) : Add (ReactionSumMonoid n) :=
  ⟨fun a b ↦ ⟨a.toPair ⊕ᵣ b.toPair⟩⟩

@[simp]
lemma ReactionSumMonoid.toPair_zero {n : ℕ} : (0 : ReactionSumMonoid n).toPair = (0, 0) := rfl

@[simp]
lemma ReactionSumMonoid.toPair_add {n : ℕ} (a b : ReactionSumMonoid n) :
    (a + b).toPair = a.toPair ⊕ᵣ b.toPair := rfl

/-- Additive monoid structure on `ReactionSumMonoid n` under the reaction sum `⊕ᵣ`. -/
instance instAddMonoidReactionSumMonoid (n : ℕ) : AddMonoid (ReactionSumMonoid n) where
  add_assoc a b c := ReactionSumMonoid.ext (rsum_assoc a.toPair b.toPair c.toPair)
  zero_add a := ReactionSumMonoid.ext (zero_rsum a.toPair)
  add_zero a := ReactionSumMonoid.ext (rsum_zero a.toPair)
  nsmul := nsmulRec

/-- When `n ≥ 1`, there exist reactions `r₁, r₂` with `r₁ ⊕ᵣ r₂ ≠ r₂ ⊕ᵣ r₁`. -/
theorem exists_rsum_ne_comm {n : ℕ} [NeZero n] :
    ∃ r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ), r₁ ⊕ᵣ r₂ ≠ r₂ ⊕ᵣ r₁ := by
  refine ⟨(0, 1), (1, 0), fun h ↦ ?_⟩
  have h0 := congr_fun (congr_arg Prod.fst h) (0 : Fin n)
  simp at h0

/-- When `n ≥ 1`, `rsum` on `(Fin n → ℕ) × (Fin n → ℕ)` is non-commutative. -/
theorem not_commutative_rsum {n : ℕ} [NeZero n] :
    ¬ Std.Commutative (α := (Fin n → ℕ) × (Fin n → ℕ)) rsum := by
  intro hcomm
  obtain ⟨r₁, r₂, hne⟩ := exists_rsum_ne_comm (n := n)
  exact hne (hcomm.comm r₁ r₂)

/-- When `n ≥ 1`, addition on `ReactionSumMonoid n` is non-commutative. -/
theorem ReactionSumMonoid.not_commutative_add {n : ℕ} [NeZero n] :
    ¬ Std.Commutative (α := ReactionSumMonoid n) (· + ·) := by
  intro hcomm
  obtain ⟨r₁, r₂, hne⟩ := exists_rsum_ne_comm (n := n)
  have heq : (⟨r₁⟩ + ⟨r₂⟩ : ReactionSumMonoid n) = ⟨r₂⟩ + ⟨r₁⟩ := hcomm.comm ⟨r₁⟩ ⟨r₂⟩
  exact hne (congr_arg ReactionSumMonoid.toPair heq)

/-! ### Special loci and order bounds for the reaction sum -/

section PropertiesSum

variable {n : ℕ}

/-- On reactions with zero reactants, `⊕ᵣ` reduces to standard addition on products. -/
theorem rsum_of_fst_eq_zero {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)}
    (h₁ : r₁.1 = 0) (h₂ : r₂.1 = 0) : r₁ ⊕ᵣ r₂ = (0, r₁.2 + r₂.2) := by
  ext i <;> simp [h₁, h₂, Nat.add_comm]

/-- On reactions with zero products, `⊕ᵣ` reduces to standard addition on reactants. -/
theorem rsum_of_snd_eq_zero {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)}
    (h₁ : r₁.2 = 0) (h₂ : r₂.2 = 0) : r₁ ⊕ᵣ r₂ = (r₁.1 + r₂.1, 0) := by
  ext i <;> simp [h₁, h₂]

/-- On the diagonal (`r₁.1 = r₁.2` and `r₂.1 = r₂.2`), `⊕ᵣ` reduces to componentwise `⊔`. -/
theorem rsum_of_diag {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)}
    (h₁ : r₁.1 = r₁.2) (h₂ : r₂.1 = r₂.2) : r₁ ⊕ᵣ r₂ = (r₁.1 ⊔ r₂.1, r₁.2 ⊔ r₂.2) := by
  ext i
  · simp only [rsum_fst_apply, Pi.sup_apply, ← h₁]; omega
  · simp only [rsum_snd_apply, Pi.sup_apply, h₂]; omega

/-- The reactant of `r₁ ⊕ᵣ r₂` dominates `r₁.1`. -/
theorem fst_le_rsum_fst (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) : r₁.1 ≤ (r₁ ⊕ᵣ r₂).1 :=
  fun i ↦ Nat.le_add_right (r₁.1 i) _

/-- The product of `r₁ ⊕ᵣ r₂` dominates `r₂.2`. -/
theorem snd_le_rsum_snd (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) : r₂.2 ≤ (r₁ ⊕ᵣ r₂).2 :=
  fun i ↦ Nat.le_add_right (r₂.2 i) _

/-- Lower bound `(r₁.1, r₂.2) ≤ r₁ ⊕ᵣ r₂` in `(Fin n → ℕ) × (Fin n → ℕ)`. -/
theorem fst_snd_le_rsum (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) : (r₁.1, r₂.2) ≤ r₁ ⊕ᵣ r₂ :=
  ⟨fst_le_rsum_fst r₁ r₂, snd_le_rsum_snd r₁ r₂⟩

/-- The reactant of `r₁ ⊕ᵣ r₂` is at most `r₁.1 + r₂.1`. -/
theorem rsum_fst_le_add (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) : (r₁ ⊕ᵣ r₂).1 ≤ r₁.1 + r₂.1 :=
  fun i ↦ Nat.add_le_add_left (Nat.sub_le (r₂.1 i) (r₁.2 i)) (r₁.1 i)

/-- The product of `r₁ ⊕ᵣ r₂` is at most `r₁.2 + r₂.2`. -/
theorem rsum_snd_le_add (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) : (r₁ ⊕ᵣ r₂).2 ≤ r₁.2 + r₂.2 := by
  intro i; simp only [rsum_snd_apply, Pi.add_apply]; omega

/-- Upper bound `r₁ ⊕ᵣ r₂ ≤ r₁ + r₂` in `(Fin n → ℕ) × (Fin n → ℕ)`. -/
theorem rsum_le_add (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) : r₁ ⊕ᵣ r₂ ≤ r₁ + r₂ :=
  ⟨rsum_fst_le_add r₁ r₂, rsum_snd_le_add r₁ r₂⟩

/-- Equality `r₁ ⊕ᵣ r₂ = (r₁.1, r₂.2)` holds if and only if `r₁.2 = r₂.1`. -/
theorem rsum_eq_fst_snd_iff (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) :
    r₁ ⊕ᵣ r₂ = (r₁.1, r₂.2) ↔ r₁.2 = r₂.1 := by
  simp only [Prod.ext_iff, funext_iff, rsum_fst_apply, rsum_snd_apply]
  refine ⟨fun ⟨h₁, h₂⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hi₁ := h₁ i; have hi₂ := h₂ i; omega
  · specialize h i; omega
  · specialize h i; omega

/-- Equality `r₁ ⊕ᵣ r₂ = r₁ + r₂` holds if and only if `r₁.2 ⊓ r₂.1 = 0`. -/
theorem rsum_eq_add_iff (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) :
    r₁ ⊕ᵣ r₂ = r₁ + r₂ ↔ r₁.2 ⊓ r₂.1 = 0 := by
  simp only [Prod.ext_iff, funext_iff, rsum_fst_apply, rsum_snd_apply, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, Pi.inf_apply, Pi.zero_apply]
  refine ⟨fun ⟨h₁, h₂⟩ i ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hi₁ := h₁ i
    have hi₂ := h₂ i
    change min (r₁.2 i) (r₂.1 i) = 0
    omega
  · have hi : min (r₁.2 i) (r₂.1 i) = 0 := h i
    omega
  · have hi : min (r₁.2 i) (r₂.1 i) = 0 := h i
    omega

end PropertiesSum

/-! ### Net gain and uniqueness characterizations of the reaction sum -/

section NetGain

variable {n : ℕ}

/-- Net stoichiometric gain `y' - y ∈ (Fin n → ℤ)` of a reaction `r = (y, y')`. -/
def netGain (r : (Fin n → ℕ) × (Fin n → ℕ)) : Fin n → ℤ := toIntVec r.2 - toIntVec r.1

lemma netGain_def (r : (Fin n → ℕ) × (Fin n → ℕ)) : netGain r = toIntVec r.2 - toIntVec r.1 := rfl

@[simp, grind =]
lemma netGain_apply (r : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n) :
    netGain r i = (r.2 i : ℤ) - (r.1 i : ℤ) := rfl

@[simp, grind =] lemma netGain_zero : netGain (0 : (Fin n → ℕ) × (Fin n → ℕ)) = 0 := by ext i; simp
@[simp, grind =] lemma netGain_zero_pair :
    netGain ((0, 0) : (Fin n → ℕ) × (Fin n → ℕ)) = 0 := by ext i; simp
@[grind =] lemma netGain_mk (y y' : Fin n → ℕ) : netGain (y, y') = toIntVec y' - toIntVec y := rfl

@[simp]
lemma netGain_add (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) :
    netGain (r₁ + r₂) = netGain r₁ + netGain r₂ := by
  ext i
  simp only [netGain_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, Nat.cast_add]
  omega

/-- Net gain is additive under the reaction sum: `netGain (r₁ ⊕ᵣ r₂) = netGain r₁ + netGain r₂`. -/
@[simp, grind =]
theorem netGain_rsum (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) :
    netGain (r₁ ⊕ᵣ r₂) = netGain r₁ + netGain r₂ := by
  ext i
  simp only [netGain_apply, rsum_fst_apply, rsum_snd_apply, Pi.add_apply]
  omega

/-- State-activity characterization of `(r₁ ⊕ᵣ r₂).1`: `x` dominates `(r₁ ⊕ᵣ r₂).1` iff `x`
dominates `r₁.1` and `x + netGain r₁` dominates `r₂.1`. -/
theorem rsum_fst_le_iff (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) (x : Fin n → ℕ) :
    (r₁ ⊕ᵣ r₂).1 ≤ x ↔ r₁.1 ≤ x ∧ toIntVec r₂.1 ≤ toIntVec x + netGain r₁ := by
  simp only [Pi.le_def, rsum_fst_apply, toIntVec_apply, Pi.add_apply, netGain_apply]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h₁, h₂⟩ i ↦ ?_⟩
  · specialize h i; omega
  · specialize h i; omega
  · have hi₁ := h₁ i; have hi₂ := h₂ i; omega

/-- Dual order characterization of `(r₁ ⊕ᵣ r₂).2`: `x` dominates `(r₁ ⊕ᵣ r₂).2` iff `x` dominates
`r₂.2` and `x + (r₂.1 - r₂.2)` dominates `r₁.2` in `Fin n → ℤ`. -/
theorem rsum_snd_le_iff (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) (x : Fin n → ℕ) :
    (r₁ ⊕ᵣ r₂).2 ≤ x ↔
      r₂.2 ≤ x ∧ toIntVec r₁.2 ≤ toIntVec x + (toIntVec r₂.1 - toIntVec r₂.2) := by
  simp only [Pi.le_def, rsum_snd_apply, toIntVec_apply, Pi.add_apply, Pi.sub_apply]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h₁, h₂⟩ i ↦ ?_⟩
  · specialize h i; omega
  · specialize h i; omega
  · have hi₁ := h₁ i; have hi₂ := h₂ i; omega

/-- Any binary operation on `(Fin n → ℕ) × (Fin n → ℕ)` satisfying net-gain additivity and the
reactant order characterization coincides with `rsum`. -/
theorem eq_rsum_of_netGain_and_fst_le
    {op : ((Fin n → ℕ) × (Fin n → ℕ)) → ((Fin n → ℕ) × (Fin n → ℕ)) →
      ((Fin n → ℕ) × (Fin n → ℕ))}
    (hgain : ∀ r₁ r₂, netGain (op r₁ r₂) = netGain r₁ + netGain r₂)
    (hfst : ∀ r₁ r₂ (x : Fin n → ℕ),
      (op r₁ r₂).1 ≤ x ↔ r₁.1 ≤ x ∧ toIntVec r₂.1 ≤ toIntVec x + netGain r₁) :
    op = rsum := by
  funext r₁ r₂
  have hfst_eq : (op r₁ r₂).1 = (r₁ ⊕ᵣ r₂).1 :=
    le_antisymm
      ((hfst r₁ r₂ (r₁ ⊕ᵣ r₂).1).2 ((rsum_fst_le_iff r₁ r₂ (r₁ ⊕ᵣ r₂).1).1 le_rfl))
      ((rsum_fst_le_iff r₁ r₂ (op r₁ r₂).1).2 ((hfst r₁ r₂ (op r₁ r₂).1).1 le_rfl))
  have hnet : netGain (op r₁ r₂) = netGain (r₁ ⊕ᵣ r₂) := by rw [hgain, netGain_rsum]
  refine Prod.ext hfst_eq (funext fun i ↦ ?_)
  have hi := congr_fun hnet i
  have hfi := congr_fun hfst_eq i
  simp only [netGain_apply, hfi] at hi
  omega

/-- Any binary operation on `(Fin n → ℕ) × (Fin n → ℕ)` satisfying net-gain additivity and the
product order characterization coincides with `rsum`. -/
theorem eq_rsum_of_netGain_and_snd_le
    {op : ((Fin n → ℕ) × (Fin n → ℕ)) → ((Fin n → ℕ) × (Fin n → ℕ)) →
      ((Fin n → ℕ) × (Fin n → ℕ))}
    (hgain : ∀ r₁ r₂, netGain (op r₁ r₂) = netGain r₁ + netGain r₂)
    (hsnd : ∀ r₁ r₂ (x : Fin n → ℕ),
      (op r₁ r₂).2 ≤ x ↔
        r₂.2 ≤ x ∧ toIntVec r₁.2 ≤ toIntVec x + (toIntVec r₂.1 - toIntVec r₂.2)) :
    op = rsum := by
  funext r₁ r₂
  have hsnd_eq : (op r₁ r₂).2 = (r₁ ⊕ᵣ r₂).2 :=
    le_antisymm
      ((hsnd r₁ r₂ (r₁ ⊕ᵣ r₂).2).2 ((rsum_snd_le_iff r₁ r₂ (r₁ ⊕ᵣ r₂).2).1 le_rfl))
      ((rsum_snd_le_iff r₁ r₂ (op r₁ r₂).2).2 ((hsnd r₁ r₂ (op r₁ r₂).2).1 le_rfl))
  have hnet : netGain (op r₁ r₂) = netGain (r₁ ⊕ᵣ r₂) := by rw [hgain, netGain_rsum]
  refine Prod.ext (funext fun i ↦ ?_) hsnd_eq
  have hi := congr_fun hnet i
  have hsi := congr_fun hsnd_eq i
  simp only [netGain_apply, hsi] at hi
  omega

end NetGain

/-! ### Stoichiometric equivalence and commutative quotient group -/

section QuotientGroup

variable {n : ℕ}

/-- Stoichiometric equivalence `r₁ ≈ᵣ r₂`, defined by `netGain r₁ = netGain r₂`. -/
def ReactionEquiv (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) : Prop := netGain r₁ = netGain r₂

/-- Scoped notation `r₁ ≈ᵣ r₂` for `ReactionEquiv r₁ r₂`. -/
scoped infix:50 " ≈ᵣ " => ReactionEquiv

lemma reactionEquiv_def (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) :
    ReactionEquiv r₁ r₂ = (netGain r₁ = netGain r₂) := rfl

@[simp, grind =]
lemma reactionEquiv_iff {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)} :
    r₁ ≈ᵣ r₂ ↔ netGain r₁ = netGain r₂ := Iff.rfl

/-- Purely `ℕ`-valued criterion `r₁ ≈ᵣ r₂ ↔ r₁.2 + r₂.1 = r₂.2 + r₁.1`. -/
theorem reactionEquiv_iff_add_eq {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)} :
    r₁ ≈ᵣ r₂ ↔ r₁.2 + r₂.1 = r₂.2 + r₁.1 := by
  simp only [reactionEquiv_iff, funext_iff, netGain_apply, Pi.add_apply]
  exact forall_congr' fun _ ↦ by omega

@[refl]
theorem ReactionEquiv.refl (r : (Fin n → ℕ) × (Fin n → ℕ)) : r ≈ᵣ r := rfl

@[symm]
theorem ReactionEquiv.symm {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)} (h : r₁ ≈ᵣ r₂) : r₂ ≈ᵣ r₁ :=
  Eq.symm h

@[trans]
theorem ReactionEquiv.trans {r₁ r₂ r₃ : (Fin n → ℕ) × (Fin n → ℕ)}
    (h₁₂ : r₁ ≈ᵣ r₂) (h₂₃ : r₂ ≈ᵣ r₃) : r₁ ≈ᵣ r₃ := Eq.trans h₁₂ h₂₃

/-- A reaction is equivalent to `(0, 0)` if and only if `r.1 = r.2`. -/
theorem reactionEquiv_zero_iff {r : (Fin n → ℕ) × (Fin n → ℕ)} :
    r ≈ᵣ (0, 0) ↔ r.1 = r.2 := by
  rw [reactionEquiv_iff_add_eq]; simp [eq_comm]

/-- Congruence of `ReactionEquiv` under `⊕ᵣ`. -/
theorem ReactionEquiv.rsum {r₁ r₁' r₂ r₂' : (Fin n → ℕ) × (Fin n → ℕ)}
    (h₁ : r₁ ≈ᵣ r₁') (h₂ : r₂ ≈ᵣ r₂') : r₁ ⊕ᵣ r₂ ≈ᵣ r₁' ⊕ᵣ r₂' := by
  simp only [reactionEquiv_iff, netGain_rsum] at h₁ h₂ ⊢; rw [h₁, h₂]

end QuotientGroup

/-- `Setoid` on `(Fin n → ℕ) × (Fin n → ℕ)` induced by `ReactionEquiv`. -/
def reactionSetoid (n : ℕ) : Setoid ((Fin n → ℕ) × (Fin n → ℕ)) where
  r := ReactionEquiv
  iseqv := ⟨ReactionEquiv.refl, ReactionEquiv.symm, ReactionEquiv.trans⟩

@[simp]
lemma reactionSetoid_r_iff {n : ℕ} {r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)} :
    (reactionSetoid n).r r₁ r₂ ↔ r₁ ≈ᵣ r₂ := Iff.rfl

/-- Quotient `(ℕ₀ⁿ × ℕ₀ⁿ) / ≈ᵣ` of reactions modulo equal net stoichiometric gain. -/
abbrev ReactionQuotient (n : ℕ) : Type := Quotient (reactionSetoid n)

/-- Zero element `⟦(0, 0)⟧` of `ReactionQuotient n`. -/
instance instZeroReactionQuotient (n : ℕ) : Zero (ReactionQuotient n) :=
  ⟨Quotient.mk (reactionSetoid n) (0, 0)⟩

/-- Addition on `ReactionQuotient n` induced by `⊕ᵣ`. -/
instance instAddReactionQuotient (n : ℕ) : Add (ReactionQuotient n) :=
  ⟨Quotient.lift₂ (fun r₁ r₂ ↦ Quotient.mk (reactionSetoid n) (r₁ ⊕ᵣ r₂))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (ReactionEquiv.rsum h₁ h₂)⟩

/-- Negation on `ReactionQuotient n` induced by `Prod.swap`. -/
instance instNegReactionQuotient (n : ℕ) : Neg (ReactionQuotient n) :=
  ⟨Quotient.lift (fun r ↦ Quotient.mk (reactionSetoid n) r.swap) fun r₁ r₂ h ↦
    Quotient.sound <| funext fun i ↦ by
      have hi : netGain r₁ i = netGain r₂ i := congr_fun h i
      simp only [netGain_apply, Prod.fst_swap, Prod.snd_swap] at hi ⊢
      omega⟩

@[simp]
lemma ReactionQuotient.mk_add_mk {n : ℕ} (r₁ r₂ : (Fin n → ℕ) × (Fin n → ℕ)) :
    Quotient.mk (reactionSetoid n) r₁ + Quotient.mk (reactionSetoid n) r₂ =
      Quotient.mk (reactionSetoid n) (r₁ ⊕ᵣ r₂) := rfl

@[simp]
lemma ReactionQuotient.neg_mk {n : ℕ} (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    -Quotient.mk (reactionSetoid n) r = Quotient.mk (reactionSetoid n) r.swap := rfl

/-- Commutative group structure on `ReactionQuotient n` under `⊕ᵣ`. -/
instance instAddCommGroupReactionQuotient (n : ℕ) : AddCommGroup (ReactionQuotient n) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun r₁ r₂ r₃ ↦
    Quotient.sound (by rw [rsum_assoc])
  zero_add a := Quotient.inductionOn a fun r ↦ Quotient.sound (by rw [zero_rsum])
  add_zero a := Quotient.inductionOn a fun r ↦ Quotient.sound (by rw [rsum_zero])
  add_comm a b := Quotient.inductionOn₂ a b fun r₁ r₂ ↦
    Quotient.sound (by change netGain (r₁ ⊕ᵣ r₂) = netGain (r₂ ⊕ᵣ r₁); simp [add_comm])
  neg_add_cancel a := Quotient.inductionOn a fun r ↦
    Quotient.sound (funext fun i ↦ by simp)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Canonical additive group isomorphism `ReactionQuotient n ≃+ (Fin n → ℤ)` induced by
`netGain`. -/
def reactionQuotientAddEquiv (n : ℕ) : ReactionQuotient n ≃+ (Fin n → ℤ) where
  toFun := Quotient.lift netGain fun _ _ h ↦ h
  invFun z := Quotient.mk (reactionSetoid n) (fun i ↦ (-z i).toNat, fun i ↦ (z i).toNat)
  left_inv q := Quotient.inductionOn q fun r ↦
    Quotient.sound <| funext fun i ↦ by
      change ((((r.2 i : ℤ) - (r.1 i : ℤ)).toNat : ℤ) -
        ((-((r.2 i : ℤ) - (r.1 i : ℤ))).toNat : ℤ)) = (r.2 i : ℤ) - (r.1 i : ℤ)
      omega
  right_inv z := funext fun i ↦ by
    change netGain (fun j ↦ (-z j).toNat, fun j ↦ (z j).toNat) i = z i
    simp only [netGain_apply]
    omega
  map_add' a b := Quotient.inductionOn₂ a b fun r₁ r₂ ↦ netGain_rsum r₁ r₂

@[simp]
lemma reactionQuotientAddEquiv_mk {n : ℕ} (r : (Fin n → ℕ) × (Fin n → ℕ)) :
    reactionQuotientAddEquiv n (Quotient.mk (reactionSetoid n) r) = netGain r := rfl

@[simp]
lemma reactionQuotientAddEquiv_symm_apply {n : ℕ} (z : Fin n → ℤ) :
    (reactionQuotientAddEquiv n).symm z =
      Quotient.mk (reactionSetoid n) (fun i ↦ (-z i).toNat, fun i ↦ (z i).toNat) := rfl

/-! ### Strict-order cancellation laws and sharpness witnesses -/

/-- Right cancellation for `⊕ᵣ` under the strict coordinatewise condition `r₂.1 ≪ r₁.2`. -/
theorem rsum_right_cancel_of_coordStrictLt {n : ℕ} {r₁ r₁' r₂ : (Fin n → ℕ) × (Fin n → ℕ)}
    (hsum : r₁ ⊕ᵣ r₂ = r₁' ⊕ᵣ r₂) (hlt : r₂.1 ≪ r₁.2) : r₁ = r₁' := by
  have hsnd_eq : r₁.2 = r₁'.2 := funext fun i ↦ by
    have hsi := congr_fun (congr_arg Prod.snd hsum) i
    have hlti : r₂.1 i < r₁.2 i := hlt i
    simp only [rsum_snd_apply] at hsi; omega
  refine Prod.ext (funext fun i ↦ ?_) hsnd_eq
  have hfi := congr_fun (congr_arg Prod.fst hsum) i
  have hlti : r₂.1 i < r₁.2 i := hlt i
  have hsndi := congr_fun hsnd_eq i
  simp only [rsum_fst_apply, ← hsndi] at hfi; omega

/-- Left cancellation for `⊕ᵣ` under the sharp dual strict condition `r₂.2 ≪ r₁.1`. -/
theorem rsum_left_cancel_of_coordStrictLt {n : ℕ} {r₁ r₁' r₂ : (Fin n → ℕ) × (Fin n → ℕ)}
    (hsum : r₂ ⊕ᵣ r₁ = r₂ ⊕ᵣ r₁') (hlt : r₂.2 ≪ r₁.1) : r₁ = r₁' := by
  have hfst_eq : r₁.1 = r₁'.1 := funext fun i ↦ by
    have hfi := congr_fun (congr_arg Prod.fst hsum) i
    have hlti : r₂.2 i < r₁.1 i := hlt i
    simp only [rsum_fst_apply] at hfi; omega
  refine Prod.ext hfst_eq (funext fun i ↦ ?_)
  have hsi := congr_fun (congr_arg Prod.snd hsum) i
  have hlti : r₂.2 i < r₁.1 i := hlt i
  have hfsti := congr_fun hfst_eq i
  simp only [rsum_snd_apply, ← hfsti] at hsi; omega

/-- Erratum counterexample to the inverted inequality `r₁.1 ≪ r₂.2` for left cancellation of `⊕ᵣ`:
for `n ≥ 1`, `r₂ = (0, 2 • 1)`, `r₁ = (0, 1)`, and `r₁' = (1, 2 • 1)` are non-diagonal reactions
with `r₂ ⊕ᵣ r₁ = r₂ ⊕ᵣ r₁'`, `r₁.1 ≪ r₂.2`, and `r₁'.1 ≪ r₂.2`, yet `r₁ ≠ r₁'`. -/
theorem erratum_exists_rsum_left_not_cancel_of_coordStrictLt {n : ℕ} [NeZero n] :
    ∃ r₁ r₁' r₂ : (Fin n → ℕ) × (Fin n → ℕ),
      ¬ (r₁ ≈ᵣ (0, 0)) ∧ ¬ (r₁' ≈ᵣ (0, 0)) ∧ ¬ (r₂ ≈ᵣ (0, 0)) ∧
        r₂ ⊕ᵣ r₁ = r₂ ⊕ᵣ r₁' ∧ r₁.1 ≪ r₂.2 ∧ r₁'.1 ≪ r₂.2 ∧ r₁ ≠ r₁' := by
  let e : Fin n → ℕ := 1
  refine ⟨(0, e), (e, 2 • e), (0, 2 • e), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reactionEquiv_zero_iff]; intro h; have h0 := congr_fun h (0 : Fin n); simp [e] at h0
  · rw [reactionEquiv_zero_iff]; intro h; have h0 := congr_fun h (0 : Fin n); simp [e] at h0
  · rw [reactionEquiv_zero_iff]; intro h; have h0 := congr_fun h (0 : Fin n); simp [e] at h0
  · ext i <;> simp only [rsum_fst_apply, rsum_snd_apply, Pi.zero_apply, Pi.smul_apply, e,
      Pi.one_apply, smul_eq_mul] <;> omega
  · intro i; simp [e]
  · intro i; simp [e]
  · intro h; have h0 := congr_fun (congr_arg Prod.fst h) (0 : Fin n); simp [e] at h0

/-- Sharpness of `r₂.1 ≪ r₁.2` in right cancellation when weakened to `r₂.1 ≤ r₁.2` (`n ≥ 1`). -/
theorem exists_rsum_right_not_cancel_of_le {n : ℕ} [NeZero n] :
    ∃ r₁ r₁' r₂ : (Fin n → ℕ) × (Fin n → ℕ),
      r₁ ⊕ᵣ r₂ = r₁' ⊕ᵣ r₂ ∧ r₂.1 ≤ r₁.2 ∧ r₁ ≠ r₁' := by
  refine ⟨(1, 1), (0, 0), (1, 0), by ext i <;> simp, le_rfl, fun h ↦ ?_⟩
  have h0 := congr_fun (congr_arg Prod.fst h) (0 : Fin n)
  simp at h0

/-- Sharpness of `r₂.2 ≪ r₁.1` in left cancellation when weakened to `r₂.2 ≤ r₁.1` (`n ≥ 1`). -/
theorem exists_rsum_left_not_cancel_of_le {n : ℕ} [NeZero n] :
    ∃ r₁ r₁' r₂ : (Fin n → ℕ) × (Fin n → ℕ),
      r₂ ⊕ᵣ r₁ = r₂ ⊕ᵣ r₁' ∧ r₂.2 ≤ r₁.1 ∧ r₁ ≠ r₁' := by
  refine ⟨(1, 1), (0, 0), (0, 1), by ext i <;> simp, le_rfl, fun h ↦ ?_⟩
  have h0 := congr_fun (congr_arg Prod.fst h) (0 : Fin n)
  simp at h0

end ReactionNetwork
end Papers.arxiv_2105_04353
