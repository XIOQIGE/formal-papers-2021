module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "A Machine-Assisted
   Proof of G\"odel's Incompleteness Theorems for the Theory of Hereditarily Finite Sets",
   arXiv:2104.14260, https://arxiv.org/abs/2104.14260, DOI:
   https://doi.org/10.1017/S1755020314000112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.CumulativeHierarchy.Ackermann

import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily
import Mathlib.Data.Nat.Bitwise

/-!
# Hereditarily Finite Sets and Świerczkowski's Set Theory

This module constructs the canonical ZFC model `Papers.arxiv_2104_14260.HFSet` of hereditarily
finite sets as stage $V_\omega$ of the von Neumann cumulative hierarchy in universe $0$, transfers
Wilhelm Ackermann's binary coding isomorphism
$(\mathbb{N}, \mathrm{bit}) \simeq_r (\mathrm{HFSet}, \in)$,
and develops Stanisław Świerczkowski's augmentation operation $x \lhd y = x \cup \{y\}$, axioms
$\mathrm{(HF1)}$--$\mathrm{(HF3)}$, foundation laws, finite von Neumann ordinals, and explicit
multi-presentation witnesses.

## Main declarations

* `Papers.arxiv_2104_14260.HFSet`, `HFSet.equivVonNeumannOmega0`, `HFSet.ackermannEquiv`,
  `HFSet.ackermannCode`, `HFSet.ofAckermann`, `HFSet.ackermannRelIso`: carrier and Ackermann
  isomorphism $(\mathbb{N}, \mathrm{bit}) \simeq_r (\mathrm{HFSet}, \in)$.
* `HFSet.eats` (`x ◁ y`), `HFSet.succ`, `HFSet.singleton`, `HFSet.upair`, `HFSet.pair`,
  `HFSet.tuple3`, `HFSet.ofNat`, `HFSet.ackermannCode_zero`, `HFSet.ackermannCode_eats`,
  `HFSet.pair_inj`, `HFSet.tuple3_inj`, `HFSet.ofNat_injective`: Świerczkowski's operations,
  bitwise coding, and injectivity.
* `HFSet.hf1` (`HFSet.eq_zero_iff_forall_notMem`), `HFSet.hf2` (`HFSet.eq_eats_iff_forall_mem`),
  `HFSet.hf3` (`HFSet.induction_on_eats`): axioms $\mathrm{(HF1)}$--$\mathrm{(HF3)}$.
* `HFSet.zero_subset`, `HFSet.eats_subset_iff`, `HFSet.eq_iff_subset_and_subset`,
  `HFSet.notMem_self`, `HFSet.mem_asymm`, `HFSet.eats_ne_right`, `HFSet.eats_eq_left_iff`,
  `HFSet.IsTrans`, `HFSet.IsOrd`, `HFSet.not_isOrd_pair`, `HFSet.isOrd_iff_exists_ofNat`,
  `HFSet.eats_zero_eats_succ_zero_eq`, `HFSet.zero_ne_succ_zero`: subset equivalences, foundation,
  ordinals, and non-unique `eats` presentations.

## Source correspondence

* `logic-paper.tex`:
  - Section 1 (lines 79--84, 141): `HFSet.singleton`, `HFSet.upair`, `HFSet.pair`, `HFSet.tuple3`,
    `HFSet.pair_inj`, `HFSet.tuple3_inj`, `HFSet.pair_ne_zero`.
  - Section 3 (lines 238--251, tags `HF1`, `HF2`, `HF3`): `Papers.arxiv_2104_14260.HFSet`,
    `HFSet.eats`, `HFSet.hf1`, `HFSet.eq_zero_iff_forall_notMem`, `HFSet.hf2`,
    `HFSet.eq_eats_iff_forall_mem`, `HFSet.hf3`, `HFSet.induction_on_eats`, `HFSet.IsTrans`,
    `HFSet.IsOrd`, `HFSet.isOrd_iff_exists_ofNat`.
  - Section 6 (lines 579--580): `HFSet.succ`, `HFSet.ofNat`, `HFSet.ofNat_injective`.
  - Section 7 (lines 680--716): `HFSet.ackermannEquiv`, `HFSet.ackermannCode`,
    `HFSet.ackermannRelIso`, `HFSet.ackermannCode_eats`, `HFSet.eats_zero_eats_succ_zero_eq`,
    `HFSet.zero_ne_succ_zero`, `HFSet.notMem_zero`, `HFSet.mem_eats_iff`, `HFSet.zero_subset`,
    `HFSet.eats_subset_iff`, `HFSet.eq_iff_subset_and_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-- A hereditarily finite set, modeled canonically as a ZFC set in universe `0` belonging to stage
`V_ ω` of the von Neumann cumulative hierarchy. -/
@[ext]
structure HFSet : Type 1 where
  /-- Underlying ZFC set in universe `0`. -/
  val : ZFSet.{0}
  /-- Proof that `val` belongs to stage `V_ ω` of the cumulative hierarchy. -/
  mem_vonNeumann_omega0 : val ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0})

namespace HFSet

/-- The underlying ZFC set projection `HFSet.val` is injective. -/
theorem val_injective : Function.Injective HFSet.val := fun _ _ ↦ HFSet.ext
@[simp] theorem val_inj {x y : HFSet} : x.val = y.val ↔ x = y := val_injective.eq_iff

/-- Canonical equivalence between `HFSet` and `ZFSet.vonNeumann Ordinal.omega0`. -/
def equivVonNeumannOmega0 : HFSet ≃ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0}) where
  toFun x := ⟨x.val, x.mem_vonNeumann_omega0⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem equivVonNeumannOmega0_def :
    equivVonNeumannOmega0 = ⟨fun x ↦ ⟨x.val, x.2⟩, fun x ↦ ⟨x.1, x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl
@[simp] theorem equivVonNeumannOmega0_apply_coe (x : HFSet) :
    (equivVonNeumannOmega0 x : ZFSet.{0}) = x.val := by rfl
@[simp] theorem val_equivVonNeumannOmega0_symm
    (x : ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0})) :
    (equivVonNeumannOmega0.symm x).val = x.1 := by rfl

/-- Ackermann's canonical bijection `ℕ ≃ HFSet`, transported from `ZFSet.ackermannEquiv`. -/
noncomputable def ackermannEquiv : ℕ ≃ HFSet :=
  ZFSet.ackermannEquiv.{0}.trans equivVonNeumannOmega0.symm

theorem ackermannEquiv_def :
    ackermannEquiv = ZFSet.ackermannEquiv.{0}.trans equivVonNeumannOmega0.symm := by rfl
@[simp] theorem val_ackermannEquiv (n : ℕ) : (ackermannEquiv n).val = ZFSet.ackermann.{0} n := by
  rw [ackermannEquiv_def, Equiv.trans_apply, val_equivVonNeumannOmega0_symm,
    ZFSet.ackermannEquiv_apply_coe]

/-- Ackermann natural-number code $f(x) = \sum_{y \in x} 2^{f(y)}$ of a hereditarily finite set. -/
noncomputable def ackermannCode (x : HFSet) : ℕ := ackermannEquiv.symm x
theorem ackermannCode_def (x : HFSet) : ackermannCode x = ackermannEquiv.symm x := by rfl

/-- Hereditarily finite set decoded from a natural number via Ackermann's binary coding. -/
noncomputable def ofAckermann (n : ℕ) : HFSet := ackermannEquiv n
theorem ofAckermann_def (n : ℕ) : ofAckermann n = ackermannEquiv n := by rfl
@[simp] theorem val_ofAckermann (n : ℕ) : (ofAckermann n).val = ZFSet.ackermann.{0} n := by
  rw [ofAckermann_def, val_ackermannEquiv]
@[simp, grind =] theorem ofAckermann_ackermannCode (x : HFSet) :
    ofAckermann (ackermannCode x) = x := ackermannEquiv.apply_symm_apply x
@[simp, grind =] theorem ackermannCode_ofAckermann (n : ℕ) : ackermannCode (ofAckermann n) = n :=
  ackermannEquiv.symm_apply_apply n
@[simp] theorem ackermann_ackermannCode (x : HFSet) :
    ZFSet.ackermann.{0} (ackermannCode x) = x.val :=
  ZFSet.ackermann_ackermannEquiv_symm (equivVonNeumannOmega0 x)

/-- `ackermannCode` is injective. -/
theorem ackermannCode_injective : Function.Injective ackermannCode := ackermannEquiv.symm.injective
@[simp] theorem ackermannCode_inj {x y : HFSet} : ackermannCode x = ackermannCode y ↔ x = y :=
  ackermannCode_injective.eq_iff

/-- `ofAckermann` is injective. -/
theorem ofAckermann_injective : Function.Injective ofAckermann := ackermannEquiv.injective
@[simp] theorem ofAckermann_inj {m n : ℕ} : ofAckermann m = ofAckermann n ↔ m = n :=
  ofAckermann_injective.eq_iff

/-- The empty ZFC set belongs to stage `V_ ω`. -/
theorem empty_mem_vonNeumann_omega0 :
    (∅ : ZFSet.{0}) ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0}) :=
  ZFSet.hereditarilyLt_aleph0.{0} ▸ ZFSet.empty_mem_hereditarilyLt le_rfl

/-- Stage `V_ ω` is closed under ZFC element insertion `insert y x`. -/
theorem insert_mem_vonNeumann_omega0 {x y : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0}))
    (hy : y ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0})) :
    insert y x ∈ ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{0}) :=
  ZFSet.hereditarilyLt_aleph0.{0} ▸ ZFSet.insert_mem_hereditarilyLt le_rfl
    (ZFSet.hereditarilyLt_aleph0.{0} ▸ hy) (ZFSet.hereditarilyLt_aleph0.{0} ▸ hx)

/-- The empty hereditarily finite set `0`, wrapping `∅ : ZFSet.{0}`. -/
instance instZero : Zero HFSet where zero := ⟨∅, empty_mem_vonNeumann_omega0⟩
@[simp] theorem val_zero : (0 : HFSet).val = ∅ := by rfl

/-- Empty-collection notation `∅` on `HFSet`, defined to coincide with `0`. -/
instance instEmptyCollection : EmptyCollection HFSet where emptyCollection := 0

/-- The empty collection `∅` on `HFSet` equals `0`. -/
@[simp] theorem empty_eq_zero : (∅ : HFSet) = 0 := by rfl

/-- Default inhabitant `0` of `HFSet`. -/
instance instInhabited : Inhabited HFSet where default := 0

/-- Membership `x ∈ y` on `HFSet`, inherited from `x.val ∈ y.val` in `ZFSet.{0}`. -/
instance instMembership : Membership HFSet HFSet where mem y x := x.val ∈ y.val
theorem mem_def {x y : HFSet} : x ∈ y ↔ x.val ∈ y.val := Iff.rfl
@[simp] theorem val_mem_val {x y : HFSet} : x.val ∈ y.val ↔ x ∈ y := Iff.rfl

/-- Subset inclusion `x ⊆ y` on `HFSet`. -/
instance instHasSubset : HasSubset HFSet where Subset x y := ∀ z : HFSet, z ∈ x → z ∈ y
theorem subset_def {x y : HFSet} : x ⊆ y ↔ ∀ z : HFSet, z ∈ x → z ∈ y := Iff.rfl
@[simp] theorem val_subset_val {x y : HFSet} : x.val ⊆ y.val ↔ x ⊆ y :=
  ⟨fun h _ hz ↦ h hz, fun h w hw ↦
    h ⟨w, (ZFSet.isTransitive_vonNeumann Ordinal.omega0) x.val x.2 hw⟩ hw⟩

/-- Set-theoretic extensionality on `HFSet`: two hereditarily finite sets are equal when they have
the same hereditarily finite elements. -/
theorem ext_mem {x y : HFSet} (h : ∀ z : HFSet, z ∈ x ↔ z ∈ y) : x = y := by
  ext w
  exact ⟨fun hw ↦ (h ⟨w, (ZFSet.isTransitive_vonNeumann Ordinal.omega0) x.val x.2 hw⟩).1 hw,
    fun hw ↦ (h ⟨w, (ZFSet.isTransitive_vonNeumann Ordinal.omega0) y.val y.2 hw⟩).2 hw⟩

/-- Ackermann's relational isomorphism between `(ℕ, bit)` and `(HFSet, ∈)`. -/
noncomputable def ackermannRelIso :
    (fun n m : ℕ ↦ m.testBit n = true) ≃r (· ∈ · : HFSet → HFSet → Prop) :=
  ZFSet.ackermannRelIso.{0}.trans
    { toEquiv := equivVonNeumannOmega0.symm
      map_rel_iff' := by simp [mem_def] }

theorem ackermannRelIso_def :
    ackermannRelIso =
      ZFSet.ackermannRelIso.{0}.trans
        { toEquiv := equivVonNeumannOmega0.symm
          map_rel_iff' := by simp [mem_def] } := by rfl
@[simp] theorem ackermannRelIso_toEquiv : ackermannRelIso.toEquiv = ackermannEquiv := by
  ext n; simp [ackermannRelIso_def, ackermannEquiv_def]
@[simp] theorem ackermannRelIso_apply (n : ℕ) : ackermannRelIso n = ofAckermann n := by
  rw [← RelIso.coe_fn_toEquiv, ackermannRelIso_toEquiv, ofAckermann_def]
@[simp] theorem ackermannRelIso_symm_apply (x : HFSet) : ackermannRelIso.symm x = ackermannCode x :=
  ackermannRelIso.symm_apply_eq.2 (by rw [ackermannRelIso_apply, ofAckermann_ackermannCode])
@[simp, grind =] theorem ofAckermann_mem_ofAckermann_iff {n m : ℕ} :
    ofAckermann n ∈ ofAckermann m ↔ m.testBit n = true := by
  rw [← ackermannRelIso_apply, ← ackermannRelIso_apply]; exact ackermannRelIso.map_rel_iff

/-- Binary bit testing between Ackermann codes characterizes membership in `HFSet`. -/
theorem testBit_ackermannCode_iff {x y : HFSet} :
    (ackermannCode y).testBit (ackermannCode x) = true ↔ x ∈ y := by
  rw [← ackermannRelIso_symm_apply, ← ackermannRelIso_symm_apply]
  exact ackermannRelIso.symm.map_rel_iff

/-- Decidable equality on `HFSet`, transported from `ℕ` along `ackermannEquiv`. -/
noncomputable instance instDecidableEq : DecidableEq HFSet := ackermannEquiv.symm.decidableEq

/-- Decidable membership on `HFSet`, transported from binary bit testing via `ackermannRelIso`. -/
noncomputable instance instDecidableMem : DecidableRel (· ∈ · : HFSet → HFSet → Prop) :=
  fun x y ↦ decidable_of_iff ((ackermannCode y).testBit (ackermannCode x) = true)
    testBit_ackermannCode_iff

/-- Explicit encodability of `HFSet` via `ackermannEquiv`. -/
noncomputable instance instEncodable : Encodable HFSet := Encodable.ofEquiv ℕ ackermannEquiv.symm

/-- Countability of `HFSet`. -/
instance instCountable : Countable HFSet := ackermannCode_injective.countable

/-! ### Świerczkowski's augmentation (`eats`) and derived set constructors -/

/-- Świerczkowski's augmentation ("eats") operation `x ◁ y = x ∪ {y}`, adjoining `y` as an element
to `x`. -/
def eats (x y : HFSet) : HFSet := ⟨insert y.val x.val, insert_mem_vonNeumann_omega0 x.2 y.2⟩

end HFSet

/-- Scoped left-associative infix notation `x ◁ y` for `HFSet.eats x y`. -/
scoped infixl:70 " ◁ " => HFSet.eats

namespace HFSet

theorem eats_def (x y : HFSet) : (x ◁ y).val = insert y.val x.val := by rfl
@[simp] theorem val_eats (x y : HFSet) : (x ◁ y).val = insert y.val x.val := by rfl

/-- No hereditarily finite set belongs to `0`. -/
@[simp, grind .] theorem notMem_zero (x : HFSet) : x ∉ (0 : HFSet) := ZFSet.notMem_empty x.val

/-- Membership in `x ◁ y`: `u ∈ x ◁ y` if and only if `u ∈ x` or `u = y`. -/
@[simp, grind =] theorem mem_eats_iff {u x y : HFSet} : u ∈ x ◁ y ↔ u ∈ x ∨ u = y := by
  rw [← val_mem_val, val_eats, ZFSet.mem_insert_iff, val_inj, val_mem_val, or_comm]

/-- `y` always belongs to `x ◁ y`. -/
theorem mem_eats_self (x y : HFSet) : y ∈ x ◁ y := mem_eats_iff.2 (Or.inr rfl)

/-- Every element of `x` belongs to `x ◁ y`. -/
theorem mem_eats_of_mem {u x : HFSet} (y : HFSet) (hu : u ∈ x) : u ∈ x ◁ y :=
  mem_eats_iff.2 (Or.inl hu)

@[simp] theorem eats_ne_zero (x y : HFSet) : x ◁ y ≠ 0 :=
  fun h ↦ notMem_zero y (h ▸ mem_eats_self x y)
@[simp] theorem ofAckermann_zero : ofAckermann 0 = 0 := by ext; simp

/-- The Ackermann code of `0 : HFSet` is `0`. -/
@[simp] theorem ackermannCode_zero : ackermannCode 0 = 0 := by
  rw [← ofAckermann_zero, ackermannCode_ofAckermann]

/-- Bitwise Ackermann formula for augmentation: $f(x \lhd y) = f(x) \mathbin{|} 2^{f(y)}$. -/
@[simp] theorem ackermannCode_eats (x y : HFSet) :
    ackermannCode (x ◁ y) = ackermannCode x ||| 2 ^ ackermannCode y := by
  apply ofAckermann_injective
  apply HFSet.ext
  rw [ofAckermann_ackermannCode, val_ofAckermann, ZFSet.ackermann_lor, ZFSet.ackermann_two_pow,
    ackermann_ackermannCode, ackermann_ackermannCode, val_eats]
  ext z; simp [or_comm]

/-- Decoding `m ||| 2 ^ n` produces `(ofAckermann m) ◁ (ofAckermann n)`. -/
theorem ofAckermann_lor_two_pow (m n : ℕ) :
    ofAckermann (m ||| 2 ^ n) = ofAckermann m ◁ ofAckermann n := by
  apply ackermannCode_injective
  rw [ackermannCode_ofAckermann, ackermannCode_eats, ackermannCode_ofAckermann,
    ackermannCode_ofAckermann]

/-- Von Neumann successor `succ x = x ◁ x` (`SUCC(x) = x ◁ x`). -/
def succ (x : HFSet) : HFSet := x ◁ x
theorem succ_def (x : HFSet) : succ x = x ◁ x := by rfl
@[simp, grind =] theorem mem_succ_iff {u x : HFSet} : u ∈ succ x ↔ u ∈ x ∨ u = x := by
  rw [succ_def, mem_eats_iff]
@[simp] theorem succ_ne_zero (x : HFSet) : succ x ≠ 0 := by rw [succ_def]; exact eats_ne_zero x x

/-- Singleton hereditarily finite set `{x} = 0 ◁ x`. -/
def singleton (x : HFSet) : HFSet := 0 ◁ x
theorem singleton_def (x : HFSet) : singleton x = 0 ◁ x := by rfl
@[simp, grind =] theorem mem_singleton_iff {u x : HFSet} : u ∈ singleton x ↔ u = x := by
  simp [singleton_def]
@[simp] theorem singleton_ne_zero (x : HFSet) : singleton x ≠ 0 := by
  rw [singleton_def]; exact eats_ne_zero 0 x

/-- `singleton` is injective. -/
@[simp] theorem singleton_inj {x y : HFSet} : singleton x = singleton y ↔ x = y :=
  ⟨fun h ↦ mem_singleton_iff.1 (h ▸ mem_singleton_iff.2 rfl), fun h ↦ h ▸ rfl⟩

/-- Unordered pair `{x, y} = (0 ◁ x) ◁ y` in `HFSet`. -/
def upair (x y : HFSet) : HFSet := (0 ◁ x) ◁ y
theorem upair_def (x y : HFSet) : upair x y = (0 ◁ x) ◁ y := by rfl
@[simp, grind =] theorem mem_upair_iff {u x y : HFSet} : u ∈ upair x y ↔ u = x ∨ u = y := by
  simp [upair_def]
@[simp] theorem upair_self (x : HFSet) : upair x x = singleton x := ext_mem fun _ ↦ by simp

/-- Symmetry of unordered pairs. -/
theorem upair_comm (x y : HFSet) : upair x y = upair y x := ext_mem fun _ ↦ by simp [or_comm]

@[simp] theorem upair_eq_singleton_iff {x y z : HFSet} :
    upair x y = singleton z ↔ x = z ∧ y = z := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy, upair_self]⟩
  exact ⟨mem_singleton_iff.1 (h ▸ mem_upair_iff.2 (Or.inl rfl)),
    mem_singleton_iff.1 (h ▸ mem_upair_iff.2 (Or.inr rfl))⟩
@[simp] theorem singleton_eq_upair_iff {x y z : HFSet} :
    singleton x = upair y z ↔ x = y ∧ x = z := by
  rw [eq_comm, upair_eq_singleton_iff]; simp [eq_comm]

/-- Extensional equality criterion for unordered pairs. -/
@[simp] theorem upair_eq_upair_iff {x₁ y₁ x₂ y₂ : HFSet} :
    upair x₁ y₁ = upair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∨ x₁ = y₂ ∧ y₁ = x₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ by rw [hx, hy])
    (fun ⟨hx, hy⟩ ↦ by rw [hx, hy, upair_comm])⟩
  have hx₁ : x₁ = x₂ ∨ x₁ = y₂ := mem_upair_iff.1 (h ▸ mem_upair_iff.2 (Or.inl rfl))
  have hy₁ : y₁ = x₂ ∨ y₁ = y₂ := mem_upair_iff.1 (h ▸ mem_upair_iff.2 (Or.inr rfl))
  have hx₂ : x₂ = x₁ ∨ x₂ = y₁ := mem_upair_iff.1 (h.symm ▸ mem_upair_iff.2 (Or.inl rfl))
  have hy₂ : y₂ = x₁ ∨ y₂ = y₁ := mem_upair_iff.1 (h.symm ▸ mem_upair_iff.2 (Or.inr rfl))
  rcases hx₁ with rfl | rfl <;> rcases hy₁ with rfl | rfl
  · rcases hy₂ with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · rcases hx₂ with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Kuratowski ordered pair `⟨x, y⟩ = {{x}, {x, y}}` on `HFSet`. -/
def pair (x y : HFSet) : HFSet := upair (singleton x) (upair x y)
theorem pair_def (x y : HFSet) : pair x y = upair (singleton x) (upair x y) := by rfl
@[simp, grind =] theorem mem_pair_iff {u x y : HFSet} :
    u ∈ pair x y ↔ u = singleton x ∨ u = upair x y := by simp [pair_def]

/-- A Kuratowski ordered pair is never `0`. -/
@[simp] theorem pair_ne_zero (x y : HFSet) : pair x y ≠ 0 := by
  rw [pair_def, upair_def]; exact eats_ne_zero _ _

/-- Injectivity characterization of Kuratowski ordered pairs. -/
@[simp] theorem pair_inj {x₁ y₁ x₂ y₂ : HFSet} : pair x₁ y₁ = pair x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  rw [pair_def, pair_def, upair_eq_upair_iff]
  refine ⟨?_, fun ⟨hx, hy⟩ ↦ Or.inl (by rw [hx, hy]; exact ⟨rfl, rfl⟩)⟩
  rintro (⟨hs, hu⟩ | ⟨hsu, hus⟩)
  · obtain rfl := singleton_inj.1 hs
    rcases upair_eq_upair_iff.1 hu with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := singleton_eq_upair_iff.1 hsu
    obtain ⟨_, rfl⟩ := upair_eq_singleton_iff.1 hus
    exact ⟨rfl, rfl⟩

/-- Ordered triple `⟨x, y, z⟩ = pair x (pair y z)` on `HFSet`. -/
def tuple3 (x y z : HFSet) : HFSet := pair x (pair y z)
theorem tuple3_def (x y z : HFSet) : tuple3 x y z = pair x (pair y z) := by rfl

/-- Injectivity characterization of ordered triples. -/
@[simp] theorem tuple3_inj {x₁ y₁ z₁ x₂ y₂ z₂ : HFSet} :
    tuple3 x₁ y₁ z₁ = tuple3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  rw [tuple3_def, tuple3_def, pair_inj, pair_inj]

/-! ### Foundation, finite von Neumann numerals `ofNat`, and axioms `(HF1)`--`(HF3)` -/

/-- Well-foundedness of membership `(· ∈ ·)` on `HFSet`. -/
theorem mem_wf : WellFounded (· ∈ · : HFSet → HFSet → Prop) := InvImage.wf HFSet.val ZFSet.mem_wf

/-- Foundation (`∈`-induction) on `HFSet`. -/
theorem mem_induction {P : HFSet → Prop} (h : ∀ x : HFSet, (∀ y ∈ x, P y) → P x) (x : HFSet) :
    P x := mem_wf.induction x h

/-- Irreflexivity of membership on `HFSet`: no hereditarily finite set belongs to itself. -/
@[simp] theorem notMem_self (x : HFSet) : x ∉ x := ZFSet.mem_irrefl x.val

/-- Asymmetry of membership on `HFSet`: if `x ∈ y` then `y ∉ x`. -/
theorem mem_asymm {x y : HFSet} (h : x ∈ y) : y ∉ x := ZFSet.mem_asymm h

/-- `x ◁ y` is never equal to its adjoined element `y`. -/
@[simp] theorem eats_ne_right (x y : HFSet) : x ◁ y ≠ y := fun h ↦ by
  have hy : y ∈ x ◁ y := mem_eats_self x y
  rw [h] at hy; exact notMem_self y hy

/-- `x ◁ y = x` if and only if `y ∈ x`. -/
@[simp] theorem eats_eq_left_iff {x y : HFSet} : x ◁ y = x ↔ y ∈ x := by
  refine ⟨fun h ↦ h ▸ mem_eats_self x y, fun hy ↦ ext_mem fun u ↦ ?_⟩
  rw [mem_eats_iff]; exact ⟨fun h ↦ h.elim id fun huy ↦ huy ▸ hy, Or.inl⟩

/-- The von Neumann successor `succ` is injective on `HFSet`. -/
theorem succ_injective : Function.Injective succ := fun x y h ↦ by
  by_contra hne
  have hxy : x ∈ y := (mem_succ_iff.1 (h ▸ mem_succ_iff.2 (Or.inr rfl))).resolve_right hne
  have hyx : y ∈ x :=
    (mem_succ_iff.1 (h.symm ▸ mem_succ_iff.2 (Or.inr rfl))).resolve_right (Ne.symm hne)
  exact mem_asymm hxy hyx
@[simp] theorem succ_inj {x y : HFSet} : succ x = succ y ↔ x = y := succ_injective.eq_iff

/-- Canonical embedding of natural numbers as finite von Neumann ordinals in `HFSet`:
`ofNat 0 = 0` and `ofNat (n + 1) = succ (ofNat n)`. -/
def ofNat : ℕ → HFSet
  | 0 => 0
  | n + 1 => succ (ofNat n)

theorem ofNat_def (n : ℕ) :
    ofNat n = match n with | 0 => 0 | n + 1 => succ (ofNat n) := ofNat.eq_def n
@[simp, grind =] theorem ofNat_zero : ofNat 0 = 0 := by rfl
@[simp, grind =] theorem ofNat_succ (n : ℕ) : ofNat (n + 1) = succ (ofNat n) := by rfl

/-- `ofNat : ℕ → HFSet` is injective. -/
theorem ofNat_injective : Function.Injective ofNat
  | 0, 0, _ => rfl
  | 0, n + 1, h => False.elim (succ_ne_zero (ofNat n) h.symm)
  | m + 1, 0, h => False.elim (succ_ne_zero (ofNat m) h)
  | _ + 1, _ + 1, h => congrArg Nat.succ (ofNat_injective (succ_injective h))
@[simp] theorem ofNat_inj {m n : ℕ} : ofNat m = ofNat n ↔ m = n := ofNat_injective.eq_iff

/-- Membership in `ofNat n`: `x ∈ ofNat n` if and only if `x = ofNat m` for some `m < n`. -/
theorem mem_ofNat_iff {x : HFSet} {n : ℕ} : x ∈ ofNat n ↔ ∃ m < n, x = ofNat m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ofNat_succ, mem_succ_iff, ih]
    refine ⟨?_, fun ⟨m, hm, hx⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.1 hm).elim
      (fun hlt ↦ Or.inl ⟨m, hlt, hx⟩) (fun hmn ↦ Or.inr (hx.trans (congrArg ofNat hmn)))⟩
    rintro (⟨m, hm, rfl⟩ | rfl)
    · exact ⟨m, Nat.lt_succ_of_lt hm, rfl⟩
    · exact ⟨n, Nat.lt_succ_self n, rfl⟩
@[simp] theorem ofNat_mem_ofNat_iff {m n : ℕ} : ofNat m ∈ ofNat n ↔ m < n := by
  rw [mem_ofNat_iff]; exact ⟨fun ⟨k, hk, heq⟩ ↦ ofNat_injective heq ▸ hk, fun h ↦ ⟨m, h, rfl⟩⟩

/-- Świerczkowski's first axiom `(HF1)`: `z = 0` if and only if no element belongs to `z`. -/
theorem eq_zero_iff_forall_notMem {z : HFSet} : z = 0 ↔ ∀ x : HFSet, x ∉ z :=
  ⟨fun h x ↦ h ▸ notMem_zero x, fun h ↦ ext_mem fun x ↦ ⟨fun hx ↦ False.elim (h x hx),
    fun hx ↦ False.elim (notMem_zero x hx)⟩⟩

/-- Świerczkowski's first axiom `(HF1)` with explicit set binder. -/
theorem hf1 (z : HFSet) : z = 0 ↔ ∀ x : HFSet, x ∉ z := eq_zero_iff_forall_notMem

/-- Świerczkowski's second axiom `(HF2)`: `z = x ◁ y` if and only if the elements of `z` are
precisely the elements of `x` together with `y`. -/
theorem eq_eats_iff_forall_mem {x y z : HFSet} :
    z = x ◁ y ↔ ∀ u : HFSet, u ∈ z ↔ u ∈ x ∨ u = y :=
  ⟨fun h _ ↦ h ▸ mem_eats_iff, fun h ↦ ext_mem fun u ↦ (h u).trans mem_eats_iff.symm⟩

/-- Świerczkowski's second axiom `(HF2)` with explicit set binders. -/
theorem hf2 (x y z : HFSet) : z = x ◁ y ↔ ∀ u : HFSet, u ∈ z ↔ u ∈ x ∨ u = y :=
  eq_eats_iff_forall_mem

/-- Świerczkowski's induction principle `(HF3)` on `HFSet`: every predicate holding for `0` and
closed under augmentation `x ◁ y` holds for all hereditarily finite sets. -/
theorem induction_on_eats {P : HFSet → Prop} (h0 : P 0)
    (heats : ∀ x y : HFSet, P x → P y → P (x ◁ y)) (x : HFSet) : P x := by
  suffices ∀ n : ℕ, P (ofAckermann n) by
    simpa only [ofAckermann_ackermannCode] using this (ackermannCode x)
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simpa only [ofAckermann_zero] using h0
    · obtain ⟨k, hk, _⟩ := Nat.exists_most_significant_bit hn
      let m : ℕ := n ^^^ (2 ^ k)
      have hmk : m.testBit k = false := by simp [m, hk]
      have hmj : ∀ j : ℕ, j ≠ k → m.testBit j = n.testBit j := fun j hj ↦ by simp [m, hj.symm]
      have hm_lt : m < n := Nat.lt_of_testBit k hmk hk fun j hj ↦ hmj j (Nat.ne_of_gt hj)
      have hk_lt : k < n := Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit hk)
      have hdecomp : n = m ||| 2 ^ k := Nat.eq_of_testBit_eq fun j ↦ by
        rcases eq_or_ne j k with rfl | hj
        · simp [hk]
        · simp [hmj j hj, hj.symm]
      rw [hdecomp, ofAckermann_lor_two_pow]
      exact heats (ofAckermann m) (ofAckermann k) (ih m hm_lt) (ih k hk_lt)

/-- Świerczkowski's third axiom `(HF3)`: induction over `0` and `x ◁ y`. -/
theorem hf3 {P : HFSet → Prop} (h0 : P 0)
    (heats : ∀ x y : HFSet, P x → P y → P (x ◁ y)) (x : HFSet) : P x :=
  induction_on_eats h0 heats x

/-! ### Elementary subset equivalences, transitive sets, and von Neumann ordinals -/

/-- The empty set `0` is a subset of every hereditarily finite set. -/
@[simp] theorem zero_subset (z : HFSet) : 0 ⊆ z := fun x hx ↦ False.elim (notMem_zero x hx)
@[simp] theorem subset_refl (x : HFSet) : x ⊆ x := fun _ hx ↦ hx

/-- Augmentation inclusion law: `x ◁ y ⊆ z` if and only if `x ⊆ z` and `y ∈ z`. -/
@[simp, grind =] theorem eats_subset_iff {x y z : HFSet} : x ◁ y ⊆ z ↔ x ⊆ z ∧ y ∈ z := by
  simp only [subset_def, mem_eats_iff, or_imp, forall_and, forall_eq]

/-- Antisymmetry characterization of equality on `HFSet` via mutual inclusion. -/
theorem eq_iff_subset_and_subset {x y : HFSet} : x = y ↔ x ⊆ y ∧ y ⊆ x :=
  ⟨fun h ↦ h ▸ ⟨subset_refl x, subset_refl x⟩,
    fun ⟨hxy, hyx⟩ ↦ ext_mem fun z ↦ ⟨hxy z, hyx z⟩⟩

@[simp] theorem ofNat_subset_ofNat_iff {m n : ℕ} : ofNat m ⊆ ofNat n ↔ m ≤ n := by
  refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
  · by_contra! hlt
    exact notMem_self (ofNat n) (h (ofNat n) (ofNat_mem_ofNat_iff.2 hlt))
  · obtain ⟨k, hk, rfl⟩ := mem_ofNat_iff.1 hu
    exact ofNat_mem_ofNat_iff.2 (hk.trans_le h)

/-- A hereditarily finite set `x` is transitive when every element of `x` is a subset of `x`. -/
def IsTrans (x : HFSet) : Prop := ∀ u ∈ x, u ⊆ x
theorem isTrans_def {x : HFSet} : x.IsTrans ↔ ∀ u ∈ x, u ⊆ x := Iff.rfl

/-- A hereditarily finite set `k` is a von Neumann ordinal when `k` is transitive and every element
of `k` is transitive. -/
def IsOrd (k : HFSet) : Prop := k.IsTrans ∧ ∀ u ∈ k, u.IsTrans
theorem isOrd_def {k : HFSet} : k.IsOrd ↔ k.IsTrans ∧ ∀ u ∈ k, u.IsTrans := Iff.rfl
@[simp] theorem isTrans_zero : (0 : HFSet).IsTrans := fun u hu ↦ False.elim (notMem_zero u hu)

/-- `0 : HFSet` is a von Neumann ordinal. -/
@[simp] theorem isOrd_zero : (0 : HFSet).IsOrd :=
  ⟨isTrans_zero, fun u hu ↦ False.elim (notMem_zero u hu)⟩

/-- If `x` is transitive, then `succ x` is transitive. -/
theorem IsTrans.succ {x : HFSet} (hx : x.IsTrans) : (HFSet.succ x).IsTrans := fun u hu v hv ↦
  (mem_succ_iff.1 hu).elim (fun hux ↦ mem_succ_iff.2 (Or.inl (hx u hux v hv)))
    (fun hux ↦ mem_succ_iff.2 (Or.inl (hux ▸ hv)))

/-- If `k` is a von Neumann ordinal, then `succ k` is a von Neumann ordinal. -/
theorem IsOrd.succ {k : HFSet} (hk : k.IsOrd) : (HFSet.succ k).IsOrd :=
  ⟨hk.1.succ, fun u hu ↦ (mem_succ_iff.1 hu).elim (hk.2 u) fun huk ↦ huk ▸ hk.1⟩

/-- Every numeral `ofNat n` is a von Neumann ordinal in `HFSet`. -/
@[simp] theorem isOrd_ofNat : ∀ n : ℕ, (ofNat n).IsOrd
  | 0 => isOrd_zero
  | n + 1 => (isOrd_ofNat n).succ

/-- Every element of a von Neumann ordinal in `HFSet` is itself a von Neumann ordinal. -/
theorem IsOrd.of_mem {k x : HFSet} (hk : k.IsOrd) (hx : x ∈ k) : x.IsOrd :=
  ⟨hk.2 x hx, fun u hu ↦ hk.2 u (hk.1 x hx u hu)⟩

/-- No Kuratowski ordered pair `pair x y` is a von Neumann ordinal. -/
@[simp] theorem not_isOrd_pair (x y : HFSet) : ¬ (pair x y).IsOrd := fun h ↦ by
  have hx_mem : x ∈ pair x y :=
    h.1 (singleton x) (mem_pair_iff.2 (Or.inl rfl)) x (mem_singleton_iff.2 rfl)
  rcases mem_pair_iff.1 hx_mem with hsing | hupair
  · have hx : x ∈ singleton x := mem_singleton_iff.2 rfl
    rw [← hsing] at hx; exact notMem_self x hx
  · have hx : x ∈ upair x y := mem_upair_iff.2 (Or.inl rfl)
    rw [← hupair] at hx; exact notMem_self x hx

private lemma exists_bdd_of_forall_mem_exists_ofNat {z : HFSet}
    (hz : ∀ u ∈ z, ∃ m : ℕ, u = ofNat m) : ∃ B : ℕ, ∀ u ∈ z, ∃ m < B, u = ofNat m := by
  induction z using induction_on_eats with
  | h0 => exact ⟨0, fun u hu ↦ False.elim (notMem_zero u hu)⟩
  | heats x y ihx _ =>
    obtain ⟨Bx, hBx⟩ := ihx fun u hu ↦ hz u (mem_eats_of_mem y hu)
    obtain ⟨my, rfl⟩ := hz y (mem_eats_self x y)
    refine ⟨max Bx (my + 1), fun u hu ↦ ?_⟩
    rcases mem_eats_iff.1 hu with hux | rfl
    · obtain ⟨m, hm, rfl⟩ := hBx u hux
      exact ⟨m, hm.trans_le (le_max_left _ _), rfl⟩
    · exact ⟨my, (Nat.lt_succ_self my).trans_le (le_max_right _ _), rfl⟩

private lemma exists_eq_ofNat_of_isTrans_of_bdd {k : HFSet} (hk : k.IsTrans) :
    ∀ B : ℕ, (∀ u ∈ k, ∃ m < B, u = ofNat m) → ∃ n : ℕ, k = ofNat n
  | 0, hB =>
    ⟨0, eq_zero_iff_forall_notMem.2 fun u hu ↦ by
      obtain ⟨m, hm, _⟩ := hB u hu; exact Nat.not_lt_zero m hm⟩
  | B + 1, hB => by
    by_cases hmem : ofNat B ∈ k
    · refine ⟨B + 1, eq_iff_subset_and_subset.2 ⟨fun u hu ↦ mem_ofNat_iff.2 (hB u hu), ?_⟩⟩
      rw [ofNat_succ, succ_def, eats_subset_iff]
      exact ⟨hk (ofNat B) hmem, hmem⟩
    · refine exists_eq_ofNat_of_isTrans_of_bdd hk B fun u hu ↦ ?_
      obtain ⟨m, hm, rfl⟩ := hB u hu
      exact ⟨m, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 hm) (fun h ↦ hmem (h ▸ hu)), rfl⟩

/-- Exact classification of von Neumann ordinals in `HFSet`: `k.IsOrd` holds if and only if
`k = ofNat n` for some natural number `n`. -/
theorem isOrd_iff_exists_ofNat {k : HFSet} : k.IsOrd ↔ ∃ n : ℕ, k = ofNat n :=
  ⟨mem_induction (P := fun k ↦ k.IsOrd → ∃ n : ℕ, k = ofNat n) (fun _ ih hk ↦
    let ⟨B, hB⟩ := exists_bdd_of_forall_mem_exists_ofNat fun u hu ↦ ih u hu (hk.of_mem hu)
    exists_eq_ofNat_of_isTrans_of_bdd hk.1 B hB) k, fun ⟨n, hn⟩ ↦ hn ▸ isOrd_ofNat n⟩

/-! ### Multi-presentation witnesses for `eats` -/

/-- Augmentation commutes in its adjoined elements: `(x ◁ y) ◁ z = (x ◁ z) ◁ y`. -/
theorem eats_comm (x y z : HFSet) : (x ◁ y) ◁ z = (x ◁ z) ◁ y :=
  ext_mem fun _ ↦ by rw [mem_eats_iff, mem_eats_iff, mem_eats_iff, mem_eats_iff, or_right_comm]

/-- `0` is distinct from `succ 0`. -/
theorem zero_ne_succ_zero : (0 : HFSet) ≠ succ 0 := (succ_ne_zero 0).symm

/-- Explicit multi-presentation witness `{0, 1} = (0 ◁ 0) ◁ succ 0 = (0 ◁ succ 0) ◁ 0`,
showing that `eats` decompositions of multi-element hereditarily finite sets are not unique. -/
theorem eats_zero_eats_succ_zero_eq : (0 ◁ (0 : HFSet)) ◁ succ 0 = (0 ◁ succ 0) ◁ 0 :=
  eats_comm 0 0 (succ 0)

/-- There exist hereditarily finite sets with `x₁ ◁ y₁ = x₂ ◁ y₂` while both `x₁ ≠ x₂` and
`y₁ ≠ y₂`. -/
theorem exists_eats_eq_eats_and_ne :
    ∃ x₁ y₁ x₂ y₂ : HFSet, x₁ ◁ y₁ = x₂ ◁ y₂ ∧ x₁ ≠ x₂ ∧ y₁ ≠ y₂ :=
  ⟨0 ◁ 0, succ 0, 0 ◁ succ 0, 0, eats_zero_eats_succ_zero_eq,
    fun h ↦ zero_ne_succ_zero (singleton_inj.1 h), succ_ne_zero 0⟩

end HFSet

end Papers.arxiv_2104_14260
