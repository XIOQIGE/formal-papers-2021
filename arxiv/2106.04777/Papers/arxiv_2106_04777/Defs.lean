module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Everton R. Lira, Heverton B. de Macêdo,
   Danielli A. Lima, Leonardo Alt, Gina M. B. Oliveira, "A reversible system based on hybrid
   toggle radius-4 cellular automata and its application as a block cipher", arXiv:2106.04777,
   https://arxiv.org/abs/2106.04777, DOI: https://doi.org/10.1007/s11047-023-09941-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# HCA Cellular Automaton Definitions, Rules, and Evolution Operations

Core definitions for the Hybrid Cellular Automata (HCA) reversible dynamical system and block
cipher of Lira, de Macêdo, Lima, Alt, and Oliveira (`arXiv:2106.04777`, Section 3).

## Main definitions

* `Papers.arxiv_2106_04777.ToggleDirection`: left- or right-toggle direction (`K[256]`).
* `Papers.arxiv_2106_04777.CARule`: radius-`r` binary CA transition rule on `2 * r + 1` bits.
* `Papers.arxiv_2106_04777.IsLeftToggle`, `IsRightToggle`, `IsToggle`: toggle sensitivity
  (Section 3.3.1, `main.tex:233`).
* `Papers.arxiv_2106_04777.IsBorderRule`: extremal copy/complement border rules
  (Section 3.3.1, `main.tex:260-275`).
* `Papers.arxiv_2106_04777.createRuleMain`, `createRuleBorder`: rule derivation from keys
  (Equations (2) and (3)).
* `Papers.arxiv_2106_04777.shiftLeft`, `shiftRight`, `shiftDir`: circular lattice shifts
  (Equation (10)).
* `Papers.arxiv_2106_04777.forwardStepAt`, `forwardStep`: hybrid periodic forward evolution `Φ`
  (Equations (8) and (9)).
* `Papers.arxiv_2106_04777.backwardStep`, `backwardStepAt`: deterministic pre-image calculus `λ`
  (Equations (4)–(7), `\label{bitPreImageBorderLeft}`–`\label{bitPreImageMainRight}`).

## Main results

* `Papers.arxiv_2106_04777.createRuleMain_isToggle` and `createRuleBorder_isBorderRule`.
* `Papers.arxiv_2106_04777.isBorderRule_iff_four_rules`: uniqueness of the 4 border rules.
* `Papers.arxiv_2106_04777.card_leftToggleRules`, `card_rightToggleRules`, `card_hcaKey`:
  keyspace cardinalities (Section 3.2, Table 1).
* `Papers.arxiv_2106_04777.IsLeftToggle.involutive` and `IsRightToggle.involutive`:
  self-inverse property of toggle rules (Section 5, `main.tex:538`).
* `Papers.arxiv_2106_04777.forwardStepAt_eq_shift`: toroidal shift equivariance
  (Theorem 1 proof, `main.tex:474-476`).
-/

public section

namespace Papers.arxiv_2106_04777

open Cslib

/-! ### Toggle Direction -/

/-- The sensitivity direction of a toggle CA rule (`K[256] = 0` for left, `1` for right;
Section 3.3.1, `main.tex:247`). -/
inductive ToggleDirection : Type
  /-- Sensitive to the leftmost bit of the neighborhood (`K[256] = 0`). -/
  | left
  /-- Sensitive to the rightmost bit of the neighborhood (`K[256] = 1`). -/
  | right
  deriving DecidableEq, Repr

namespace ToggleDirection

/-- Opposite direction (`opposite(toggle_direction(K[256]))` in Eq. (10), `main.tex:388`). -/
@[expose] def opposite : ToggleDirection → ToggleDirection
  | left => right
  | right => left

/-- Decode the toggle direction from the final key bit (`false ↦ left`, `true ↦ right`). -/
@[expose] def ofBool : Bool → ToggleDirection
  | false => left
  | true => right

/-- Encode a toggle direction as a bit (`left ↦ false`, `right ↦ true`). -/
@[expose] def toBool : ToggleDirection → Bool
  | left => false
  | right => true

@[simp] theorem opposite_left : opposite left = right := rfl

@[simp] theorem opposite_right : opposite right = left := rfl

@[simp] theorem opposite_opposite (d : ToggleDirection) : d.opposite.opposite = d := by
  cases d <;> rfl

theorem opposite_ne (d : ToggleDirection) : d.opposite ≠ d := by
  cases d <;> decide

@[simp] theorem ofBool_false : ofBool false = left := rfl

@[simp] theorem ofBool_true : ofBool true = right := rfl

@[simp] theorem toBool_ofBool (b : Bool) : (ofBool b).toBool = b := by
  cases b <;> rfl

@[simp] theorem ofBool_toBool (d : ToggleDirection) : ofBool d.toBool = d := by
  cases d <;> rfl

/-- Equivalence between `ToggleDirection` and `Bool`. -/
@[expose] def equivBool : ToggleDirection ≃ Bool where
  toFun := toBool
  invFun := ofBool
  left_inv := ofBool_toBool
  right_inv := toBool_ofBool

instance : Fintype ToggleDirection := Fintype.ofEquiv Bool equivBool.symm

@[simp] theorem card : Fintype.card ToggleDirection = 2 := by
  rw [Fintype.card_congr equivBool, Fintype.card_bool]

end ToggleDirection

/-! ### MSB-First Binary Indexing of Bit Strings -/

/-- MSB-first binary equivalence `BitString n ≃ Fin (2 ^ n)`, mapping `(x₀, …, xₙ₋₁)` to
`∑ i, xᵢ · 2^(n - 1 - i)`. Matches the rule-table indexing of Equations (2)–(3). -/
@[expose] def msbEquivFin (n : ℕ) : BitString n ≃ Fin (2 ^ n) :=
  (Equiv.arrowCongr (Fin.revPerm (n := n)) (Equiv.refl Bool)).trans (BitString.equivFin n)

theorem val_msbEquivFin_succ_head {n : ℕ} (x : BitString (n + 1)) :
    (msbEquivFin (n + 1) x : ℕ) =
      (msbEquivFin n (Fin.tail x) : ℕ) + (x 0).toNat * 2 ^ n := by
  change (BitString.equivFin (n + 1) (fun i => x i.rev) : ℕ) = _
  rw [BitString.val_equivFin_succ]
  have hinit : Fin.init (fun i : Fin (n + 1) => x i.rev) = fun i : Fin n => (Fin.tail x) i.rev := by
    funext i
    simp only [Fin.init, Fin.tail, Fin.rev_castSucc]
  rw [hinit, Fin.rev_last]
  rfl

theorem val_msbEquivFin_succ_last {n : ℕ} (x : BitString (n + 1)) :
    (msbEquivFin (n + 1) x : ℕ) =
      (x (Fin.last n)).toNat + 2 * (msbEquivFin n (Fin.init x) : ℕ) := by
  change (BitString.equivFin (n + 1) (fun i => x i.rev) : ℕ) = _
  have hcons : (fun i : Fin (n + 1) => x i.rev) =
      Fin.cons (x (Fin.last n)) (fun i : Fin n => (Fin.init x) i.rev) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero, Fin.rev_zero]
    · intro j
      simp only [Fin.cons_succ, Fin.init, Fin.rev_succ]
  rw [hcons, BitString.val_equivFin_cons]
  rfl

theorem val_msbEquivFin_cons {n : ℕ} (b : Bool) (rest : BitString n) :
    (msbEquivFin (n + 1) (Fin.cons b rest) : ℕ) =
      (msbEquivFin n rest : ℕ) + b.toNat * 2 ^ n := by
  rw [val_msbEquivFin_succ_head, Fin.tail_cons, Fin.cons_zero]

theorem val_msbEquivFin_snoc {n : ℕ} (init : BitString n) (b : Bool) :
    (msbEquivFin (n + 1) (Fin.snoc init b) : ℕ) =
      b.toNat + 2 * (msbEquivFin n init : ℕ) := by
  rw [val_msbEquivFin_succ_last, Fin.init_snoc, Fin.snoc_last]

theorem val_msbEquivFin_false (n : ℕ) :
    (msbEquivFin n (fun _ => false) : ℕ) = 0 := by
  change (BitString.equivFin n (fun _ => false) : ℕ) = 0
  exact BitString.val_equivFin_false n

theorem msbEquivFin_false (n : ℕ) :
    msbEquivFin n (fun _ => false) = ⟨0, Nat.two_pow_pos n⟩ := by
  ext
  exact val_msbEquivFin_false n

/-! ### Cellular Automaton Rules and Toggle Properties -/

/-- A one-dimensional binary cellular automaton transition rule of radius `r` maps a
`(2 * r + 1)`-bit neighborhood to a single output bit (Section 3.3.1, `main.tex:233`). -/
abbrev CARule (r : ℕ) : Type := BooleanFunction (2 * r + 1)

/-- Equivalence between radius-`r` transition rules and their `2^(2r+1)`-bit lookup tables
indexed MSB-first. -/
@[expose] def ruleTableEquiv (r : ℕ) : CARule r ≃ BitString (2 ^ (2 * r + 1)) :=
  Equiv.arrowCongr (msbEquivFin (2 * r + 1)) (Equiv.refl Bool)

theorem ruleTableEquiv_symm_apply {r : ℕ} (tab : BitString (2 ^ (2 * r + 1)))
    (x : BitString (2 * r + 1)) :
    (ruleTableEquiv r).symm tab x = tab (msbEquivFin (2 * r + 1) x) := rfl

theorem ruleTableEquiv_apply {r : ℕ} (φ : CARule r) (i : Fin (2 ^ (2 * r + 1))) :
    ruleTableEquiv r φ i = φ ((msbEquivFin (2 * r + 1)).symm i) := rfl

/-- Update bit `0` (the leftmost cell) of a `(2 * r + 1)`-bit neighborhood. -/
@[expose] def withLeftBit {r : ℕ} (x : BitString (2 * r + 1)) (b : Bool) :
    BitString (2 * r + 1) :=
  Fin.cons b (Fin.tail x)

/-- Update bit `2 * r` (the rightmost cell) of a `(2 * r + 1)`-bit neighborhood. -/
@[expose] def withRightBit {r : ℕ} (x : BitString (2 * r + 1)) (b : Bool) :
    BitString (2 * r + 1) :=
  Fin.snoc (Fin.init x) b

@[simp] theorem withLeftBit_zero {r : ℕ} (x : BitString (2 * r + 1)) (b : Bool) :
    withLeftBit x b 0 = b := by
  simp only [withLeftBit, Fin.cons_zero]

@[simp] theorem withLeftBit_succ {r : ℕ} (x : BitString (2 * r + 1)) (b : Bool)
    (i : Fin (2 * r)) :
    withLeftBit x b i.succ = x i.succ := by
  simp only [withLeftBit, Fin.cons_succ, Fin.tail]

@[simp] theorem withLeftBit_self {r : ℕ} (x : BitString (2 * r + 1)) :
    withLeftBit x (x 0) = x :=
  Fin.cons_self_tail x

@[simp] theorem withLeftBit_withLeftBit {r : ℕ} (x : BitString (2 * r + 1)) (a b : Bool) :
    withLeftBit (withLeftBit x a) b = withLeftBit x b := by
  simp only [withLeftBit, Fin.tail_cons]

@[simp] theorem withRightBit_last {r : ℕ} (x : BitString (2 * r + 1)) (b : Bool) :
    withRightBit x b (Fin.last (2 * r)) = b := by
  simp only [withRightBit, Fin.snoc_last]

@[simp] theorem withRightBit_castSucc {r : ℕ} (x : BitString (2 * r + 1)) (b : Bool)
    (i : Fin (2 * r)) :
    withRightBit x b i.castSucc = x i.castSucc := by
  simp only [withRightBit, Fin.snoc_castSucc, Fin.init]

@[simp] theorem withRightBit_self {r : ℕ} (x : BitString (2 * r + 1)) :
    withRightBit x (x (Fin.last (2 * r))) = x :=
  Fin.snoc_init_self x

@[simp] theorem withRightBit_withRightBit {r : ℕ} (x : BitString (2 * r + 1)) (a b : Bool) :
    withRightBit (withRightBit x a) b = withRightBit x b := by
  simp only [withRightBit, Fin.init_snoc]

/-- A radius-`r` rule is left-toggle if flipping the leftmost neighborhood bit always complements
the output bit (Section 3.3.1, `main.tex:233`). -/
def IsLeftToggle {r : ℕ} (φ : CARule r) : Prop :=
  ∀ x : BitString (2 * r + 1), φ (withLeftBit x (!x 0)) = !φ x

/-- A radius-`r` rule is right-toggle if flipping the rightmost neighborhood bit always complements
the output bit (Section 3.3.1, `main.tex:233`). -/
def IsRightToggle {r : ℕ} (φ : CARule r) : Prop :=
  ∀ x : BitString (2 * r + 1),
    φ (withRightBit x (!x (Fin.last (2 * r)))) = !φ x

/-- A radius-`r` rule is `d`-toggle in direction `d`. -/
def IsToggle {r : ℕ} (d : ToggleDirection) (φ : CARule r) : Prop :=
  match d with
  | .left => IsLeftToggle φ
  | .right => IsRightToggle φ

instance {r : ℕ} (φ : CARule r) : Decidable (IsLeftToggle φ) :=
  inferInstanceAs (Decidable (∀ x : BitString (2 * r + 1), φ (withLeftBit x (!x 0)) = !φ x))

instance {r : ℕ} (φ : CARule r) : Decidable (IsRightToggle φ) :=
  inferInstanceAs (Decidable (∀ x : BitString (2 * r + 1),
    φ (withRightBit x (!x (Fin.last (2 * r)))) = !φ x))

instance {r : ℕ} (d : ToggleDirection) (φ : CARule r) : Decidable (IsToggle d φ) :=
  match d with
  | .left => inferInstanceAs (Decidable (IsLeftToggle φ))
  | .right => inferInstanceAs (Decidable (IsRightToggle φ))

theorem isToggle_left_iff {r : ℕ} {φ : CARule r} :
    IsToggle .left φ ↔ IsLeftToggle φ := Iff.rfl

theorem isToggle_right_iff {r : ℕ} {φ : CARule r} :
    IsToggle .right φ ↔ IsRightToggle φ := Iff.rfl

theorem isLeftToggle_iff {r : ℕ} {φ : CARule r} :
    IsLeftToggle φ ↔ ∀ (b : Bool) (rest : BitString (2 * r)),
      φ (Fin.cons (!b) rest) = !φ (Fin.cons b rest) := by
  constructor
  · intro h b rest
    simpa only [withLeftBit, Fin.cons_zero, Fin.tail_cons] using h (Fin.cons b rest)
  · intro h x
    simpa only [withLeftBit, Fin.cons_self_tail] using h (x 0) (Fin.tail x)

theorem isRightToggle_iff {r : ℕ} {φ : CARule r} :
    IsRightToggle φ ↔ ∀ (init : BitString (2 * r)) (b : Bool),
      φ (Fin.snoc init (!b)) = !φ (Fin.snoc init b) := by
  constructor
  · intro h init b
    simpa only [withRightBit, Fin.snoc_last, Fin.init_snoc] using h (Fin.snoc init b)
  · intro h x
    simpa only [withRightBit, Fin.snoc_init_self] using h (Fin.init x) (x (Fin.last (2 * r)))

theorem IsLeftToggle.xor_eq {r : ℕ} {φ : CARule r} (h : IsLeftToggle φ)
    (b : Bool) (rest : BitString (2 * r)) :
    φ (Fin.cons b rest) = xor b (φ (Fin.cons false rest)) := by
  cases b
  · simp
  · simpa using isLeftToggle_iff.mp h false rest

theorem IsRightToggle.xor_eq {r : ℕ} {φ : CARule r} (h : IsRightToggle φ)
    (init : BitString (2 * r)) (b : Bool) :
    φ (Fin.snoc init b) = xor b (φ (Fin.snoc init false)) := by
  cases b
  · simp
  · simpa using isRightToggle_iff.mp h init false

/-- Self-inverse property of left-toggle rules (Section 5, `main.tex:538`): placing the output bit
into the leftmost slot recovers the original leftmost input bit. -/
theorem IsLeftToggle.involutive {r : ℕ} {φ : CARule r} (h : IsLeftToggle φ)
    (b : Bool) (rest : BitString (2 * r)) :
    φ (Fin.cons (φ (Fin.cons b rest)) rest) = b := by
  rw [h.xor_eq, h.xor_eq]
  cases b <;> cases φ (Fin.cons false rest) <;> rfl

/-- Unique solution characterization for left-toggle rules. -/
theorem IsLeftToggle.apply_eq_iff {r : ℕ} {φ : CARule r} (h : IsLeftToggle φ)
    (b w : Bool) (rest : BitString (2 * r)) :
    φ (Fin.cons b rest) = w ↔ b = φ (Fin.cons w rest) := by
  constructor
  · rintro rfl
    exact (h.involutive b rest).symm
  · rintro rfl
    exact h.involutive w rest

/-- Self-inverse property of right-toggle rules: placing the output bit into the rightmost slot
recovers the original rightmost input bit. -/
theorem IsRightToggle.involutive {r : ℕ} {φ : CARule r} (h : IsRightToggle φ)
    (init : BitString (2 * r)) (b : Bool) :
    φ (Fin.snoc init (φ (Fin.snoc init b))) = b := by
  rw [h.xor_eq, h.xor_eq]
  cases b <;> cases φ (Fin.snoc init false) <;> rfl

/-- Unique solution characterization for right-toggle rules. -/
theorem IsRightToggle.apply_eq_iff {r : ℕ} {φ : CARule r} (h : IsRightToggle φ)
    (init : BitString (2 * r)) (b w : Bool) :
    φ (Fin.snoc init b) = w ↔ b = φ (Fin.snoc init w) := by
  constructor
  · rintro rfl
    exact (h.involutive init b).symm
  · rintro rfl
    exact h.involutive init w

/-- A radius-`r` rule is a `d`-border rule if it outputs either the extreme bit in direction `d`
or its complement, regardless of all other neighborhood bits (Section 3.3.1, `main.tex:260-275`). -/
def IsBorderRule {r : ℕ} (d : ToggleDirection) (φ : CARule r) : Prop :=
  ∃ inv : Bool, ∀ x : BitString (2 * r + 1),
    φ x = match d with
      | .left => xor (x 0) inv
      | .right => xor (x (Fin.last (2 * r))) inv

theorem IsBorderRule.isToggle {r : ℕ} {d : ToggleDirection} {φ : CARule r}
    (h : IsBorderRule d φ) : IsToggle d φ := by
  rcases h with ⟨inv, hφ⟩
  cases d with
  | left =>
    intro x
    rw [hφ, hφ, withLeftBit_zero]
    cases x 0 <;> cases inv <;> rfl
  | right =>
    intro x
    rw [hφ, hφ, withRightBit_last]
    cases x (Fin.last (2 * r)) <;> cases inv <;> rfl

theorem IsBorderRule.eval_left_const {r : ℕ} {φ : CARule r} (h : IsBorderRule .left φ)
    (x : BitString (2 * r + 1)) :
    φ x = φ (fun _ => x 0) := by
  rcases h with ⟨inv, hφ⟩
  rw [hφ x, hφ (fun _ => x 0)]

theorem IsBorderRule.eval_right_const {r : ℕ} {φ : CARule r} (h : IsBorderRule .right φ)
    (x : BitString (2 * r + 1)) :
    φ x = φ (fun _ => x (Fin.last (2 * r))) := by
  rcases h with ⟨inv, hφ⟩
  rw [hφ x, hφ (fun _ => x (Fin.last (2 * r)))]

theorem IsBorderRule.involutive_const {r : ℕ} {d : ToggleDirection} {φ : CARule r}
    (h : IsBorderRule d φ) (b : Bool) :
    φ (fun _ => φ (fun _ => b)) = b := by
  rcases h with ⟨inv, hφ⟩
  cases d <;> rw [hφ, hφ] <;> cases b <;> cases inv <;> rfl

theorem IsBorderRule.apply_left_eq_iff {r : ℕ} {φ : CARule r} (h : IsBorderRule .left φ)
    (x : BitString (2 * r + 1)) (w : Bool) :
    φ x = w ↔ x 0 = φ (fun _ => w) := by
  rw [h.eval_left_const x]
  constructor
  · rintro rfl
    exact (h.involutive_const (x 0)).symm
  · intro hx
    rw [hx]
    exact h.involutive_const w

theorem IsBorderRule.apply_right_eq_iff {r : ℕ} {φ : CARule r} (h : IsBorderRule .right φ)
    (x : BitString (2 * r + 1)) (w : Bool) :
    φ x = w ↔ x (Fin.last (2 * r)) = φ (fun _ => w) := by
  rw [h.eval_right_const x]
  constructor
  · rintro rfl
    exact (h.involutive_const (x (Fin.last (2 * r)))).symm
  · intro hx
    rw [hx]
    exact h.involutive_const w

/-- The 4 canonical border rules of radius `r` (Section 3.3.1, Eq. (3), `main.tex:260-275`). -/
@[expose] def borderRuleLeftCopy (r : ℕ) : CARule r := fun x => x 0

/-- Left-toggle border rule inverting the leftmost bit (`11⋯1 + 00⋯0`). -/
@[expose] def borderRuleLeftInv (r : ℕ) : CARule r := fun x => !x 0

/-- Right-toggle border rule copying the rightmost bit (`0101⋯01`). -/
@[expose] def borderRuleRightCopy (r : ℕ) : CARule r := fun x => x (Fin.last (2 * r))

/-- Right-toggle border rule inverting the rightmost bit (`1010⋯10`). -/
@[expose] def borderRuleRightInv (r : ℕ) : CARule r := fun x => !x (Fin.last (2 * r))

theorem isBorderRule_leftCopy (r : ℕ) : IsBorderRule .left (borderRuleLeftCopy r) :=
  ⟨false, fun x => by simp [borderRuleLeftCopy]⟩

theorem isBorderRule_leftInv (r : ℕ) : IsBorderRule .left (borderRuleLeftInv r) :=
  ⟨true, fun x => by simp [borderRuleLeftInv]⟩

theorem isBorderRule_rightCopy (r : ℕ) : IsBorderRule .right (borderRuleRightCopy r) :=
  ⟨false, fun x => by simp [borderRuleRightCopy]⟩

theorem isBorderRule_rightInv (r : ℕ) : IsBorderRule .right (borderRuleRightInv r) :=
  ⟨true, fun x => by simp [borderRuleRightInv]⟩

theorem borderRuleLeftCopy_apply {r : ℕ} (x : BitString (2 * r + 1)) :
    borderRuleLeftCopy r x = x 0 := rfl

theorem borderRuleLeftInv_apply {r : ℕ} (x : BitString (2 * r + 1)) :
    borderRuleLeftInv r x = !x 0 := rfl

theorem borderRuleRightCopy_apply {r : ℕ} (x : BitString (2 * r + 1)) :
    borderRuleRightCopy r x = x (Fin.last (2 * r)) := rfl

theorem borderRuleRightInv_apply {r : ℕ} (x : BitString (2 * r + 1)) :
    borderRuleRightInv r x = !x (Fin.last (2 * r)) := rfl

/-- Characterization of the 4 border rules (Section 3.3.1, `main.tex:260, 275`): a rule is a
toggle rule depending solely on the extreme bit in its toggle direction iff it is one of the
four canonical border rules. -/
theorem isBorderRule_iff_four_rules {r : ℕ} (φ : CARule r) :
    (IsBorderRule .left φ ∨ IsBorderRule .right φ) ↔
      φ = borderRuleLeftCopy r ∨ φ = borderRuleLeftInv r ∨
      φ = borderRuleRightCopy r ∨ φ = borderRuleRightInv r := by
  constructor
  · rintro (⟨inv, hφ⟩ | ⟨inv, hφ⟩)
    · cases inv
      · left; funext x; simpa [borderRuleLeftCopy] using hφ x
      · right; left; funext x; simpa [borderRuleLeftInv] using hφ x
    · cases inv
      · right; right; left; funext x; simpa [borderRuleRightCopy] using hφ x
      · right; right; right; funext x; simpa [borderRuleRightInv] using hφ x
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨false, fun x => by simp [borderRuleLeftCopy]⟩
    · exact Or.inl ⟨true, fun x => by simp [borderRuleLeftInv]⟩
    · exact Or.inr ⟨false, fun x => by simp [borderRuleRightCopy]⟩
    · exact Or.inr ⟨true, fun x => by simp [borderRuleRightInv]⟩

/-- Any rule that is left-toggle and depends only on the leftmost bit is a left border rule. -/
theorem isBorderRule_left_of_depends_only_left {r : ℕ} {φ : CARule r}
    (htog : IsLeftToggle φ)
    (hdep : ∀ x y : BitString (2 * r + 1), x 0 = y 0 → φ x = φ y) :
    IsBorderRule .left φ := by
  refine ⟨φ (fun _ => false), fun x => ?_⟩
  have hx : φ x = φ (Fin.cons (x 0) (fun _ => false)) :=
    hdep x (Fin.cons (x 0) (fun _ => false)) (by simp)
  rw [hx, htog.xor_eq]
  congr 1
  exact hdep (Fin.cons false (fun _ => false)) (fun _ => false) (by simp)

/-- Any rule that is right-toggle and depends only on the rightmost bit is a right border rule. -/
theorem isBorderRule_right_of_depends_only_right {r : ℕ} {φ : CARule r}
    (htog : IsRightToggle φ)
    (hdep : ∀ x y : BitString (2 * r + 1),
      x (Fin.last (2 * r)) = y (Fin.last (2 * r)) → φ x = φ y) :
    IsBorderRule .right φ := by
  refine ⟨φ (fun _ => false), fun x => ?_⟩
  have hx : φ x = φ (Fin.snoc (fun _ => false) (x (Fin.last (2 * r)))) :=
    hdep x (Fin.snoc (fun _ => false) (x (Fin.last (2 * r)))) (by simp)
  rw [hx, htog.xor_eq]
  congr 1
  exact hdep (Fin.snoc (fun _ => false) false) (fun _ => false) (by simp)

/-! ### Elementary (`r = 1`) Rules Mentioned in the Paper -/

/-- Wolfram elementary cellular automaton rule (`r = 1`) from its 8-bit rule number `n`:
output on neighborhood `x` is bit `(msbEquivFin 3 x)` of `n`. -/
@[expose] def wolframRule (n : ℕ) : CARule 1 :=
  fun x => n.testBit (msbEquivFin 3 x : ℕ)

/-- Elementary Rule 15 (`{11110000}`, contour rule in Section 5, `main.tex:526, 539`). -/
abbrev rule15 : CARule 1 := wolframRule 15

/-- Elementary Rule 30 (`{01111000}`, left-toggle rule in Section 5, `main.tex:526, 539`). -/
abbrev rule30 : CARule 1 := wolframRule 30

/-- Elementary Rule 135 (left-toggle example in Section 3.3.1, Figure 1, `main.tex:243`). -/
abbrev rule135 : CARule 1 := wolframRule 135

/-- Elementary Rule 169 (right-toggle example in Section 3.3.1, Figure 1, `main.tex:243`). -/
abbrev rule169 : CARule 1 := wolframRule 169

private theorem val_msbEquivFin_three (x : BitString 3) :
    (msbEquivFin 3 x : ℕ) = 4 * (x 0).toNat + 2 * (x 1).toNat + (x 2).toNat := by
  rw [val_msbEquivFin_succ_head, val_msbEquivFin_succ_head, val_msbEquivFin_succ_head]
  have h0 : (msbEquivFin 0 (Fin.tail (Fin.tail (Fin.tail x))) : ℕ) = 0 :=
    Nat.lt_one_iff.mp (msbEquivFin 0 _).isLt
  rw [h0]
  have h1 : Fin.tail x 0 = x 1 := rfl
  have h2 : Fin.tail (Fin.tail x) 0 = x 2 := rfl
  rw [h1, h2]
  omega

/-- Algebraic formula for Wolfram Rule 30: `x₀ ⊕ (x₁ ∨ x₂)`. -/
theorem rule30_apply (x : BitString 3) :
    rule30 x = xor (x 0) (x 1 || x 2) := by
  simp only [rule30, wolframRule, val_msbEquivFin_three]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- Algebraic formula for Wolfram Rule 15: `!x₀`. -/
theorem rule15_apply (x : BitString 3) :
    rule15 x = !x 0 := by
  simp only [rule15, wolframRule, val_msbEquivFin_three]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- Elementary Rule 135 is a left-toggle rule (Section 3.3.1, `main.tex:243`). -/
theorem isLeftToggle_rule135 : IsLeftToggle rule135 := by
  intro x
  simp only [rule135, wolframRule, val_msbEquivFin_three, withLeftBit_zero]
  have h1 : withLeftBit x (!x 0) 1 = x 1 := withLeftBit_succ x (!x 0) 0
  have h2 : withLeftBit x (!x 0) 2 = x 2 := withLeftBit_succ x (!x 0) 1
  rw [h1, h2]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- Elementary Rule 169 is a right-toggle rule (Section 3.3.1, `main.tex:243`). -/
theorem isRightToggle_rule169 : IsRightToggle rule169 := by
  intro x
  simp only [rule169, wolframRule, val_msbEquivFin_three]
  have h0 : withRightBit x (!x (Fin.last 2)) 0 = x 0 := withRightBit_castSucc x _ 0
  have h1 : withRightBit x (!x (Fin.last 2)) 1 = x 1 := withRightBit_castSucc x _ 1
  have h2 : withRightBit x (!x (Fin.last 2)) 2 = !x 2 := withRightBit_last x _
  rw [h0, h1, h2]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- Elementary Rule 30 is a left-toggle rule (Section 5, `main.tex:526`). -/
theorem isLeftToggle_rule30 : IsLeftToggle rule30 := by
  intro x
  rw [rule30_apply, rule30_apply, withLeftBit_zero]
  have h1 : withLeftBit x (!x 0) 1 = x 1 := withLeftBit_succ x (!x 0) 0
  have h2 : withLeftBit x (!x 0) 2 = x 2 := withLeftBit_succ x (!x 0) 1
  rw [h1, h2]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- Elementary Rule 15 is the inverting left-toggle border rule (Section 5, `main.tex:526`). -/
theorem isBorderRule_left_rule15 : IsBorderRule .left rule15 :=
  ⟨true, fun x => by rw [rule15_apply]; cases x 0 <;> rfl⟩

/-! ### Cryptographic Keys and Rule Derivation (Equations 2 and 3) -/

/-- A cryptographic key for radius-`r` HCA consists of `2^(2r)` rule-generating bits followed
by 1 toggle-direction bit (for `r = 4`, `BitString 257`; Section 3.2, `main.tex:194`). -/
abbrev HCAKey (r : ℕ) : Type := BitString (2 ^ (2 * r) + 1)

/-- The initial `2^(2r)` bits of a radius-`r` HCA key (`K[0..255]` for `r = 4`). -/
@[expose] def keyRuleBits {r : ℕ} (K : HCAKey r) : BitString (2 ^ (2 * r)) :=
  Fin.init K

/-- The toggle direction selected by the final bit `K[2^(2r)]` (`K[256]` for `r = 4`). -/
@[expose] def keyDirection {r : ℕ} (K : HCAKey r) : ToggleDirection :=
  ToggleDirection.ofBool (K (Fin.last (2 ^ (2 * r))))

@[simp] theorem keyRuleBits_apply {r : ℕ} (K : HCAKey r) (i : Fin (2 ^ (2 * r))) :
    keyRuleBits K i = K i.castSucc := rfl

theorem keyRuleBits_snoc {r : ℕ} (k : BitString (2 ^ (2 * r))) (b : Bool) :
    keyRuleBits (r := r) (Fin.snoc (α := fun _ => Bool) k b) = k := by
  funext i
  simp [keyRuleBits]

theorem keyDirection_snoc {r : ℕ} (k : BitString (2 ^ (2 * r))) (b : Bool) :
    keyDirection (r := r) (Fin.snoc (α := fun _ => Bool) k b) = ToggleDirection.ofBool b := by
  simp [keyDirection]

/-- Lookup-table form of `createK_m(K)` (Equation (2), `main.tex:249-258`):
concatenates `K[0..2^(2r)-1]` with its complement when `K[2^(2r)] = 0`, and interleaves
`K[j], !K[j]` when `K[2^(2r)] = 1`. -/
@[expose] def createRuleMainTable {r : ℕ} (K : HCAKey r) : BitString (2 ^ (2 * r + 1)) :=
  fun i =>
    match keyDirection K with
    | .left =>
      if h : i.val < 2 ^ (2 * r) then
        keyRuleBits K ⟨i.val, h⟩
      else
        !(keyRuleBits K ⟨i.val - 2 ^ (2 * r), by
          have hi := i.isLt
          have hpow : 2 ^ (2 * r + 1) = 2 ^ (2 * r) + 2 ^ (2 * r) := by
            rw [pow_succ, mul_two]
          omega⟩)
    | .right =>
      let j : Fin (2 ^ (2 * r)) := ⟨i.val / 2, by
        have hi := i.isLt
        have hpow : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by
          rw [pow_succ, mul_comm]
        omega⟩
      if i.val % 2 = 0 then keyRuleBits K j else !(keyRuleBits K j)

/-- Main radius-`r` CA transition rule `φ_m = createK_m(K)` derived from key `K`
(Equation (2)). -/
@[expose] def createRuleMain {r : ℕ} (K : HCAKey r) : CARule r :=
  (ruleTableEquiv r).symm (createRuleMainTable K)

/-- Lookup-table form of `createK_b(K)` (Equation (3), `main.tex:262-273`):
selects one of the 4 border rules whose first bit complements `φ_m[0]` and whose toggle direction
matches `K[2^(2r)]`. -/
@[expose] def createRuleBorderTable {r : ℕ} (K : HCAKey r) : BitString (2 ^ (2 * r + 1)) :=
  let m0 := createRuleMainTable K ⟨0, Nat.two_pow_pos _⟩
  fun i =>
    match m0, keyDirection K with
    | false, .left => decide (i.val < 2 ^ (2 * r))
    | false, .right => decide (i.val % 2 = 0)
    | true, .left => decide (2 ^ (2 * r) ≤ i.val)
    | true, .right => decide (i.val % 2 = 1)

/-- Border radius-`r` CA transition rule `φ_b = createK_b(K)` derived from key `K`
(Equation (3)). -/
@[expose] def createRuleBorder {r : ℕ} (K : HCAKey r) : CARule r :=
  (ruleTableEquiv r).symm (createRuleBorderTable K)

theorem createRuleMainTable_zero {r : ℕ} (K : HCAKey r) :
    createRuleMainTable K ⟨0, Nat.two_pow_pos _⟩ =
      keyRuleBits K ⟨0, Nat.two_pow_pos _⟩ := by
  have hpos : 0 < 2 ^ (2 * r) := Nat.two_pow_pos _
  simp only [createRuleMainTable]
  cases keyDirection K <;> simp [hpos]

/-- Criterion (1) of Section 3.3.1 (`main.tex:260`): the first bit of `φ_b` is the complement of
the first bit of `φ_m`. -/
theorem createRuleBorderTable_zero_eq_not_main {r : ℕ} (K : HCAKey r) :
    createRuleBorderTable K ⟨0, Nat.two_pow_pos _⟩ =
      !(createRuleMainTable K ⟨0, Nat.two_pow_pos _⟩) := by
  have hpos : 0 < 2 ^ (2 * r) := Nat.two_pow_pos _
  simp only [createRuleBorderTable]
  cases createRuleMainTable K ⟨0, Nat.two_pow_pos _⟩ <;> cases keyDirection K <;> simp [hpos]

theorem createRuleMain_eval_left {r : ℕ} (K : HCAKey r) (hdir : keyDirection K = .left)
    (x : BitString (2 * r + 1)) :
    createRuleMain K x = xor (x 0) (keyRuleBits K (msbEquivFin (2 * r) (Fin.tail x))) := by
  simp only [createRuleMain, ruleTableEquiv_symm_apply, createRuleMainTable, hdir]
  have hval := val_msbEquivFin_succ_head x
  have htail : (msbEquivFin (2 * r) (Fin.tail x) : ℕ) < 2 ^ (2 * r) := (msbEquivFin _ _).isLt
  cases hx0 : x 0
  · have hlt : (msbEquivFin (2 * r + 1) x : ℕ) < 2 ^ (2 * r) := by
      simp only [hx0, Bool.toNat_false, zero_mul, add_zero] at hval; omega
    simp only [hlt, ↓reduceDIte, Bool.false_xor]
    congr 1; ext; simp only [hx0, Bool.toNat_false, zero_mul, add_zero] at hval; exact hval
  · have hnotlt : ¬ (msbEquivFin (2 * r + 1) x : ℕ) < 2 ^ (2 * r) := by
      simp only [hx0, Bool.toNat_true, one_mul] at hval; omega
    simp only [hnotlt, ↓reduceDIte, Bool.true_xor]
    congr 2; ext; simp only [hx0, Bool.toNat_true, one_mul] at hval; dsimp only; omega

theorem createRuleMain_eval_right {r : ℕ} (K : HCAKey r) (hdir : keyDirection K = .right)
    (x : BitString (2 * r + 1)) :
    createRuleMain K x =
      xor (x (Fin.last (2 * r))) (keyRuleBits K (msbEquivFin (2 * r) (Fin.init x))) := by
  simp only [createRuleMain, ruleTableEquiv_symm_apply, createRuleMainTable, hdir]
  have hval := val_msbEquivFin_succ_last x
  cases hxl : x (Fin.last (2 * r))
  · have hmod : (msbEquivFin (2 * r + 1) x : ℕ) % 2 = 0 := by
      simp only [hxl, Bool.toNat_false, zero_add] at hval; omega
    simp only [hmod, ↓reduceIte, Bool.false_xor]
    congr 1; ext; simp only [hxl, Bool.toNat_false, zero_add] at hval
    dsimp only; omega
  · have hmod : (msbEquivFin (2 * r + 1) x : ℕ) % 2 ≠ 0 := by
      simp only [hxl, Bool.toNat_true] at hval; omega
    simp only [hmod, ↓reduceIte, Bool.true_xor]
    congr 2; ext; simp only [hxl, Bool.toNat_true] at hval
    dsimp only; omega

/-- Every derived main rule `createRuleMain K` is a toggle rule in direction `keyDirection K`
(Section 3.3.1, `main.tex:245-258`). -/
theorem createRuleMain_isToggle {r : ℕ} (K : HCAKey r) :
    IsToggle (keyDirection K) (createRuleMain K) := by
  cases hdir : keyDirection K with
  | left =>
    rw [IsToggle, isLeftToggle_iff]
    intro b rest
    rw [createRuleMain_eval_left K hdir, createRuleMain_eval_left K hdir]
    simp only [Fin.cons_zero, Fin.tail_cons]
    cases b <;> cases keyRuleBits K (msbEquivFin (2 * r) rest) <;> rfl
  | right =>
    rw [IsToggle, isRightToggle_iff]
    intro init b
    rw [createRuleMain_eval_right K hdir, createRuleMain_eval_right K hdir]
    simp only [Fin.snoc_last, Fin.init_snoc]
    cases b <;> cases keyRuleBits K (msbEquivFin (2 * r) init) <;> rfl

/-- Evaluation formula for `createRuleBorder K` (Section 3.3.1, `main.tex:275`): the output is
either a copy or complement of the extreme bit in direction `keyDirection K`. -/
theorem createRuleBorder_eval {r : ℕ} (K : HCAKey r) (x : BitString (2 * r + 1)) :
    createRuleBorder K x =
      match keyDirection K with
      | .left => xor (x 0) (!(keyRuleBits K ⟨0, Nat.two_pow_pos _⟩))
      | .right => xor (x (Fin.last (2 * r))) (!(keyRuleBits K ⟨0, Nat.two_pow_pos _⟩)) := by
  simp only [createRuleBorder, ruleTableEquiv_symm_apply, createRuleBorderTable,
    createRuleMainTable_zero]
  cases hdir : keyDirection K with
  | left =>
    have hval := val_msbEquivFin_succ_head x
    have htail : (msbEquivFin (2 * r) (Fin.tail x) : ℕ) < 2 ^ (2 * r) := (msbEquivFin _ _).isLt
    cases hk0 : keyRuleBits K ⟨0, Nat.two_pow_pos _⟩ <;> cases hx0 : x 0
    · simp only [hx0, Bool.toNat_false, zero_mul, add_zero] at hval; simp; omega
    · simp only [hx0, Bool.toNat_true, one_mul] at hval; simp; omega
    · simp only [hx0, Bool.toNat_false, zero_mul, add_zero] at hval; simp; omega
    · simp only [hx0, Bool.toNat_true, one_mul] at hval; simp; omega
  | right =>
    have hval := val_msbEquivFin_succ_last x
    cases hk0 : keyRuleBits K ⟨0, Nat.two_pow_pos _⟩ <;> cases hxl : x (Fin.last (2 * r))
    · simp only [hxl, Bool.toNat_false, zero_add] at hval; simp; omega
    · simp only [hxl, Bool.toNat_true] at hval; simp; omega
    · simp only [hxl, Bool.toNat_false, zero_add] at hval; simp; omega
    · simp only [hxl, Bool.toNat_true] at hval; simp; omega

/-- Every derived border rule `createRuleBorder K` is a border rule in direction `keyDirection K`
(Section 3.3.1, Eq. (3)). -/
theorem createRuleBorder_isBorderRule {r : ℕ} (K : HCAKey r) :
    IsBorderRule (keyDirection K) (createRuleBorder K) :=
  ⟨!(keyRuleBits K ⟨0, Nat.two_pow_pos _⟩), createRuleBorder_eval K⟩

/-! ### Keyspace Cardinalities (Section 3.2, Table 1) -/

/-- Bijection between `2^(2r)`-bit seeds and left-toggle radius-`r` CA rules. -/
@[expose] def leftToggleEquiv (r : ℕ) :
    BitString (2 ^ (2 * r)) ≃ { φ : CARule r // IsLeftToggle φ } where
  toFun k :=
    ⟨createRuleMain (Fin.snoc k false), by
      have h := createRuleMain_isToggle (Fin.snoc k false)
      have hdir : keyDirection (Fin.snoc k false) = .left := by
        simp [keyDirection]
      rw [hdir] at h
      exact h⟩
  invFun φ := fun j => φ.1 (Fin.cons false ((msbEquivFin (2 * r)).symm j))
  left_inv k := by
    funext j
    dsimp only
    have hdir : keyDirection (Fin.snoc k false) = .left := by simp [keyDirection]
    rw [createRuleMain_eval_left _ hdir]
    simp [keyRuleBits, Fin.tail_cons]
  right_inv φ := by
    ext x
    dsimp only
    have hdir : keyDirection
        (Fin.snoc (fun j => φ.1 (Fin.cons false ((msbEquivFin (2 * r)).symm j))) false) =
        .left := by simp [keyDirection]
    rw [createRuleMain_eval_left _ hdir]
    simp only [keyRuleBits, Fin.init_snoc, Equiv.symm_apply_apply]
    have hx := φ.2.xor_eq (x 0) (Fin.tail x)
    rw [Fin.cons_self_tail] at hx
    exact hx.symm

/-- Bijection between `2^(2r)`-bit seeds and right-toggle radius-`r` CA rules. -/
@[expose] def rightToggleEquiv (r : ℕ) :
    BitString (2 ^ (2 * r)) ≃ { φ : CARule r // IsRightToggle φ } where
  toFun k :=
    ⟨createRuleMain (Fin.snoc k true), by
      have h := createRuleMain_isToggle (Fin.snoc k true)
      have hdir : keyDirection (Fin.snoc k true) = .right := by
        simp [keyDirection]
      rw [hdir] at h
      exact h⟩
  invFun φ := fun j => φ.1 (Fin.snoc ((msbEquivFin (2 * r)).symm j) false)
  left_inv k := by
    funext j
    dsimp only
    have hdir : keyDirection (Fin.snoc k true) = .right := by simp [keyDirection]
    rw [createRuleMain_eval_right _ hdir]
    simp [keyRuleBits, Fin.init_snoc]
  right_inv φ := by
    ext x
    dsimp only
    have hdir : keyDirection
        (Fin.snoc (fun j => φ.1 (Fin.snoc ((msbEquivFin (2 * r)).symm j) false)) true) =
        .right := by simp [keyDirection]
    rw [createRuleMain_eval_right _ hdir]
    simp only [keyRuleBits, Fin.init_snoc, Equiv.symm_apply_apply]
    have hx := φ.2.xor_eq (Fin.init x) (x (Fin.last (2 * r)))
    rw [Fin.snoc_init_self] at hx
    exact hx.symm

/-- There are exactly `2^(2^(2r))` left-toggle rules of radius `r` (`2^256` for `r = 4`;
Section 3.2, `main.tex:197`). -/
theorem card_leftToggleRules (r : ℕ) :
    Fintype.card { φ : CARule r // IsLeftToggle φ } = 2 ^ (2 ^ (2 * r)) := by
  rw [← Fintype.card_congr (leftToggleEquiv r), BitString.card]

/-- There are exactly `2^(2^(2r))` right-toggle rules of radius `r` (`2^256` for `r = 4`;
Section 3.2, `main.tex:197`). -/
theorem card_rightToggleRules (r : ℕ) :
    Fintype.card { φ : CARule r // IsRightToggle φ } = 2 ^ (2 ^ (2 * r)) := by
  rw [← Fintype.card_congr (rightToggleEquiv r), BitString.card]

/-- Total keyspace size for radius `r` is `2 * 2^(2^(2r))` (Section 3.2, Table 1,
`main.tex:206-220`). -/
theorem card_hcaKey (r : ℕ) :
    Fintype.card (HCAKey r) = 2 * 2 ^ (2 ^ (2 * r)) := by
  rw [BitString.card, pow_succ, mul_comm]

/-- Keyspace values in Table 1: `32` for `r = 1`,
`131072` for `r = 2`, `2 * 2^64` for `r = 3`, `2 * 2^256` for `r = 4`. -/
theorem card_hcaKey_table1 :
    Fintype.card (HCAKey 1) = 32 ∧
    Fintype.card (HCAKey 2) = 131072 ∧
    Fintype.card (HCAKey 3) = 2 * 2 ^ 64 ∧
    Fintype.card (HCAKey 4) = 2 * 2 ^ 256 := by
  simp only [card_hcaKey]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;> norm_num

/-! ### Periodic Indexing and Circular Shifts -/

/-- Reduce an integer index modulo `N` into `Fin N` (periodic boundary condition). -/
@[expose] def modIdx {N : ℕ} [NeZero N] (i : ℤ) : Fin N :=
  ⟨(i % (N : ℤ)).toNat, by
    have hN : (0 : ℤ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have h1 : 0 ≤ i % (N : ℤ) := Int.emod_nonneg i hN.ne'
    have h2 : i % (N : ℤ) < N := Int.emod_lt_of_pos i hN
    omega⟩

@[simp] theorem modIdx_coe {N : ℕ} [NeZero N] (i : Fin N) :
    modIdx (N := N) (i : ℤ) = i := by
  ext
  simp only [modIdx]
  have h1 : (0 : ℤ) ≤ i.val := Nat.cast_nonneg _
  have h2 : (i.val : ℤ) < N := Nat.cast_lt.mpr i.isLt
  rw [Int.emod_eq_of_lt h1 h2]
  exact Int.toNat_natCast i.val

theorem modIdx_val {N : ℕ} [NeZero N] (i : ℤ) :
    ((modIdx (N := N) i : Fin N) : ℤ) = i % (N : ℤ) := by
  have hN : (0 : ℤ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h1 : 0 ≤ i % (N : ℤ) := Int.emod_nonneg i hN.ne'
  simp only [modIdx]
  exact Int.toNat_of_nonneg h1

theorem modIdx_eq_iff {N : ℕ} [NeZero N] (a b : ℤ) :
    modIdx (N := N) a = modIdx (N := N) b ↔ a % (N : ℤ) = b % (N : ℤ) := by
  constructor
  · intro h
    have := congrArg (fun x : Fin N => (x : ℤ)) h
    simpa only [modIdx_val] using this
  · intro h
    ext
    simp only [modIdx, h]

@[simp] theorem modIdx_add_left {N : ℕ} [NeZero N] (a b : ℤ) :
    modIdx (N := N) (((modIdx (N := N) a : Fin N) : ℤ) + b) = modIdx (N := N) (a + b) := by
  rw [modIdx_eq_iff, modIdx_val, Int.add_emod, Int.emod_emod, ← Int.add_emod]

@[simp] theorem modIdx_add_right {N : ℕ} [NeZero N] (a b : ℤ) :
    modIdx (N := N) (a + ((modIdx (N := N) b : Fin N) : ℤ)) = modIdx (N := N) (a + b) := by
  rw [modIdx_eq_iff, modIdx_val, Int.add_emod, Int.emod_emod, ← Int.add_emod]

@[simp] theorem modIdx_sub_left {N : ℕ} [NeZero N] (a b : ℤ) :
    modIdx (N := N) (((modIdx (N := N) a : Fin N) : ℤ) - b) = modIdx (N := N) (a - b) := by
  rw [modIdx_eq_iff, modIdx_val, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

@[simp] theorem modIdx_sub_right {N : ℕ} [NeZero N] (a b : ℤ) :
    modIdx (N := N) (a - ((modIdx (N := N) b : Fin N) : ℤ)) = modIdx (N := N) (a - b) := by
  rw [modIdx_eq_iff, modIdx_val, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

theorem modIdx_natCast {N : ℕ} [NeZero N] (n : ℕ) :
    (modIdx (N := N) (n : ℤ) : ℕ) = n % N := by
  have h := modIdx_val (N := N) (n : ℤ)
  have hcast : ((n : ℤ) % (N : ℤ)) = ((n % N : ℕ) : ℤ) := by norm_cast
  omega

theorem modIdx_nat_lt {N : ℕ} [NeZero N] {n : ℕ} (hn : n < N) :
    modIdx (N := N) (n : ℤ) = ⟨n, hn⟩ := by
  ext
  rw [modIdx_natCast, Nat.mod_eq_of_lt hn]

/-- Circular left shift of an `N`-bit string by `k` positions:
`(shiftLeft k s)[i] = s[(i + k) mod N]`. -/
@[expose] def shiftLeft {N : ℕ} [NeZero N] (k : ℕ) (s : BitString N) : BitString N :=
  fun i => s (modIdx ((i : ℤ) + (k : ℤ)))

/-- Circular right shift of an `N`-bit string by `k` positions:
`(shiftRight k s)[i] = s[(i - k) mod N]`. -/
@[expose] def shiftRight {N : ℕ} [NeZero N] (k : ℕ) (s : BitString N) : BitString N :=
  fun i => s (modIdx ((i : ℤ) - (k : ℤ)))

/-- Directional circular shift `Shift_k(s, d)` (Equation (10),
`main.tex:386-389`). -/
@[expose] def shiftDir {N : ℕ} [NeZero N] (k : ℕ) (d : ToggleDirection) (s : BitString N) :
    BitString N :=
  match d with
  | .left => shiftLeft k s
  | .right => shiftRight k s

@[simp] theorem shiftLeft_zero {N : ℕ} [NeZero N] (s : BitString N) :
    shiftLeft 0 s = s := by
  funext i; simp [shiftLeft]

@[simp] theorem shiftRight_zero {N : ℕ} [NeZero N] (s : BitString N) :
    shiftRight 0 s = s := by
  funext i; simp [shiftRight]

theorem shiftLeft_shiftLeft {N : ℕ} [NeZero N] (a b : ℕ) (s : BitString N) :
    shiftLeft a (shiftLeft b s) = shiftLeft (a + b) s := by
  funext i
  simp only [shiftLeft, modIdx_add_left, Nat.cast_add]
  congr 1; rw [modIdx_eq_iff]; ring_nf

theorem shiftRight_shiftRight {N : ℕ} [NeZero N] (a b : ℕ) (s : BitString N) :
    shiftRight a (shiftRight b s) = shiftRight (a + b) s := by
  funext i
  simp only [shiftRight, modIdx_sub_left, Nat.cast_add]
  congr 1; rw [modIdx_eq_iff]; ring_nf

@[simp] theorem shiftRight_shiftLeft {N : ℕ} [NeZero N] (k : ℕ) (s : BitString N) :
    shiftRight k (shiftLeft k s) = s := by
  funext i
  simp only [shiftLeft, shiftRight, modIdx_add_left, sub_add_cancel, modIdx_coe]

@[simp] theorem shiftLeft_shiftRight {N : ℕ} [NeZero N] (k : ℕ) (s : BitString N) :
    shiftLeft k (shiftRight k s) = s := by
  funext i
  simp only [shiftLeft, shiftRight, modIdx_sub_left, add_sub_cancel_right, modIdx_coe]

theorem shiftRight_one_shiftLeft_succ {N : ℕ} [NeZero N] (k : ℕ) (s : BitString N) :
    shiftRight 1 (shiftLeft (k + 1) s) = shiftLeft k s := by
  rw [show k + 1 = 1 + k by omega, ← shiftLeft_shiftLeft, shiftRight_shiftLeft]

theorem shiftRight_shiftLeft_sub {N : ℕ} [NeZero N] {a b : ℕ} (h : a ≤ b) (s : BitString N) :
    shiftRight a (shiftLeft b s) = shiftLeft (b - a) s := by
  conv_lhs => rw [show b = a + (b - a) by omega, ← shiftLeft_shiftLeft]
  exact shiftRight_shiftLeft a _

@[simp] theorem shiftDir_opposite {N : ℕ} [NeZero N] (k : ℕ) (d : ToggleDirection)
    (s : BitString N) :
    shiftDir k d (shiftDir k d.opposite s) = s := by
  cases d <;> simp [shiftDir]

@[simp] theorem shiftDir_opposite_right {N : ℕ} [NeZero N] (k : ℕ) (d : ToggleDirection)
    (s : BitString N) :
    shiftDir k d.opposite (shiftDir k d s) = s := by
  cases d <;> simp [shiftDir]

/-! ### Periodic Neighborhood, Forward Evolution `Φ`, and Backward Evolution `λ` -/

/-- The `(2 * r + 1)`-bit periodic neighborhood centered at cell `i` of lattice `s`:
`s[(i - r) mod N], …, s[i], …, s[(i + r) mod N]`. -/
@[expose] def neighborhood (r : ℕ) {N : ℕ} [NeZero N] (s : BitString N) (i : Fin N) :
    BitString (2 * r + 1) :=
  fun k => s (modIdx ((i : ℤ) + (k : ℤ) - (r : ℤ)))

theorem neighborhood_apply (r : ℕ) {N : ℕ} [NeZero N] (s : BitString N) (i : Fin N)
    (k : Fin (2 * r + 1)) :
    neighborhood r s i k = s (modIdx ((i : ℤ) + (k : ℤ) - (r : ℤ))) := rfl

theorem neighborhood_zero (r : ℕ) {N : ℕ} [NeZero N] (s : BitString N) (i : Fin N) :
    neighborhood r s i 0 = s (modIdx ((i : ℤ) - (r : ℤ))) := by
  simp [neighborhood]

theorem neighborhood_last (r : ℕ) {N : ℕ} [NeZero N] (s : BitString N) (i : Fin N) :
    neighborhood r s i (Fin.last (2 * r)) = s (modIdx ((i : ℤ) + (r : ℤ))) := by
  simp only [neighborhood, Fin.val_last, Nat.cast_mul, Nat.cast_ofNat]
  congr 1; rw [modIdx_eq_iff]; ring_nf

theorem neighborhood_shiftLeft (r : ℕ) {N : ℕ} [NeZero N] (k : ℕ) (s : BitString N) (i : Fin N) :
    neighborhood r (shiftLeft k s) i = neighborhood r s (modIdx ((i : ℤ) + (k : ℤ))) := by
  funext j
  simp only [neighborhood, shiftLeft, modIdx_add_left]
  congr 1
  rw [show ((modIdx (N := N) ((i : ℤ) + (k : ℤ)) : Fin N) : ℤ) + (j : ℤ) - (r : ℤ) =
      ((modIdx (N := N) ((i : ℤ) + (k : ℤ)) : Fin N) : ℤ) + ((j : ℤ) - (r : ℤ)) by ring,
    modIdx_add_left, modIdx_eq_iff]
  ring_nf

/-- Forward evolution `Φ(s, φ_m, φ_b)` with border region starting at arbitrary cell `b₀`
(border cells `{b₀, b₀ + 1, …, b₀ + 2r - 1} mod N` evolve under `φ_b`, remaining cells under
`φ_m`; captures the toroidal shift generality in Theorem 1's proof, `main.tex:472-476`). -/
@[expose] def forwardStepAt (r : ℕ) {N : ℕ} [NeZero N] (b₀ : Fin N)
    (φm φb : CARule r) (s : BitString N) : BitString N :=
  fun i =>
    if (modIdx (N := N) ((i : ℤ) - (b₀ : ℤ)) : ℕ) < 2 * r then
      φb (neighborhood r s i)
    else
      φm (neighborhood r s i)

/-- Standard HCA forward evolution `Φ(s, φ_m, φ_b)` with border cells `0, …, 2r - 1` under `φ_b`
and main cells `2r, …, N - 1` under `φ_m` (Equations (8)–(9),
`main.tex:360-383`). -/
@[expose] def forwardStep (r : ℕ) {N : ℕ} [NeZero N] (φm φb : CARule r)
    (s : BitString N) : BitString N :=
  forwardStepAt r ⟨0, NeZero.pos N⟩ φm φb s

theorem forwardStep_apply (r : ℕ) {N : ℕ} [NeZero N] (φm φb : CARule r)
    (s : BitString N) (i : Fin N) :
    forwardStep r φm φb s i =
      if i.val < 2 * r then φb (neighborhood r s i) else φm (neighborhood r s i) := by
  simp only [forwardStep, forwardStepAt, Nat.cast_zero, sub_zero, modIdx_coe]

/-- Toroidal shift equivariance of `forwardStepAt` (Theorem 1 proof, `main.tex:474-476`):
an arbitrary border placement `b₀` conjugates to the standard border `{0, …, 2r - 1}`. -/
theorem forwardStepAt_eq_shift (r : ℕ) {N : ℕ} [NeZero N] (b₀ : Fin N)
    (φm φb : CARule r) (s : BitString N) :
    forwardStepAt r b₀ φm φb s =
      shiftRight b₀.val (forwardStep r φm φb (shiftLeft b₀.val s)) := by
  funext i
  simp only [forwardStepAt, shiftRight, forwardStep_apply, neighborhood_shiftLeft, modIdx_add_left]
  have hidx : modIdx (N := N) ((i : ℤ) - (b₀ : ℤ) + (b₀ : ℤ)) = i := by
    rw [sub_add_cancel, modIdx_coe]
  rw [hidx]

/-- Left-toggle pre-image bits computed in sequential evaluation order `t = 0, …, N - 1`,
where `t` corresponds to lattice cell `(r - 1 - t) mod N` (Equations (4) and (6)). -/
@[expose] def backwardLeftOrder (r N : ℕ) [NeZero N] (φm φb : CARule r)
    (s : BitString N) : ℕ → Bool
  | t =>
    let target := s (modIdx ((2 * (r : ℤ) - 1) - (t : ℤ)))
    if _h : t < 2 * r then
      φb (fun _ => target)
    else
      φm (fun k =>
        if _hk : k.val = 0 then target
        else backwardLeftOrder r N φm φb s (t - k.val))
termination_by t => t
decreasing_by
  have hkpos : 0 < k.val := Nat.pos_of_ne_zero ‹_›
  omega

/-- Right-toggle pre-image bits computed in sequential evaluation order `t = 0, …, N - 1`,
where `t` corresponds to lattice cell `(r + t) mod N` (Equations (5) and (7)). -/
@[expose] def backwardRightOrder (r N : ℕ) [NeZero N] (φm φb : CARule r)
    (s : BitString N) : ℕ → Bool
  | t =>
    let target := s (modIdx (t : ℤ))
    if _h : t < 2 * r then
      φb (fun _ => target)
    else
      φm (fun k =>
        if _hk : k.val = 2 * r then target
        else backwardRightOrder r N φm φb s (t - (2 * r - k.val)))
termination_by t => t
decreasing_by
  have hklt : k.val < 2 * r := by omega
  omega

/-- Backward evolution (pre-image calculus) `λ(s, φ_m, φ_b)` for standard border `{0, …, 2r - 1}`
(Section 3.3.2, Equations (4)–(7), `main.tex:277-353`). -/
@[expose] def backwardStep (d : ToggleDirection) (r : ℕ) {N : ℕ} [NeZero N]
    (φm φb : CARule r) (s : BitString N) : BitString N :=
  match d with
  | .left => fun i => backwardLeftOrder r N φm φb s (modIdx (N := N) ((r : ℤ) - 1 - (i : ℤ))).val
  | .right => fun i => backwardRightOrder r N φm φb s (modIdx (N := N) ((i : ℤ) - (r : ℤ))).val

/-- Backward evolution `λ` for arbitrary border placement starting at `b₀`. -/
@[expose] def backwardStepAt (d : ToggleDirection) (r : ℕ) {N : ℕ} [NeZero N] (b₀ : Fin N)
    (φm φb : CARule r) (s : BitString N) : BitString N :=
  shiftRight b₀.val (backwardStep d r φm φb (shiftLeft b₀.val s))

theorem backwardLeftOrder_lt {r N : ℕ} [NeZero N] (φm φb : CARule r) (s : BitString N)
    {t : ℕ} (ht : t < 2 * r) :
    backwardLeftOrder r N φm φb s t =
      φb (fun _ => s (modIdx ((2 * (r : ℤ) - 1) - (t : ℤ)))) := by
  rw [backwardLeftOrder.eq_1]
  simp only [ht, ↓reduceDIte]

theorem backwardLeftOrder_ge {r N : ℕ} [NeZero N] (φm φb : CARule r) (s : BitString N)
    {t : ℕ} (ht : ¬ t < 2 * r) :
    backwardLeftOrder r N φm φb s t =
      φm (fun k =>
        if k.val = 0 then s (modIdx ((2 * (r : ℤ) - 1) - (t : ℤ)))
        else backwardLeftOrder r N φm φb s (t - k.val)) := by
  rw [backwardLeftOrder.eq_1]
  simp only [ht, ↓reduceDIte, dite_eq_ite]

theorem backwardRightOrder_lt {r N : ℕ} [NeZero N] (φm φb : CARule r) (s : BitString N)
    {t : ℕ} (ht : t < 2 * r) :
    backwardRightOrder r N φm φb s t = φb (fun _ => s (modIdx (t : ℤ))) := by
  rw [backwardRightOrder.eq_1]
  simp only [ht, ↓reduceDIte]

theorem backwardRightOrder_ge {r N : ℕ} [NeZero N] (φm φb : CARule r) (s : BitString N)
    {t : ℕ} (ht : ¬ t < 2 * r) :
    backwardRightOrder r N φm φb s t =
      φm (fun k =>
        if k.val = 2 * r then s (modIdx (t : ℤ))
        else backwardRightOrder r N φm φb s (t - (2 * r - k.val))) := by
  rw [backwardRightOrder.eq_1]
  simp only [ht, ↓reduceDIte, dite_eq_ite]

theorem backwardStep_left_apply {r N : ℕ} [NeZero N] (φm φb : CARule r) (s : BitString N)
    (i : Fin N) :
    backwardStep .left r φm φb s i =
      backwardLeftOrder r N φm φb s (modIdx (N := N) ((r : ℤ) - 1 - (i : ℤ))).val := rfl

theorem backwardStep_right_apply {r N : ℕ} [NeZero N] (φm φb : CARule r) (s : BitString N)
    (i : Fin N) :
    backwardStep .right r φm φb s i =
      backwardRightOrder r N φm φb s (modIdx (N := N) ((i : ℤ) - (r : ℤ))).val := rfl

theorem backwardStepAt_eq_shift (d : ToggleDirection) (r : ℕ) {N : ℕ} [NeZero N] (b₀ : Fin N)
    (φm φb : CARule r) (s : BitString N) :
    backwardStepAt d r b₀ φm φb s =
      shiftRight b₀.val (backwardStep d r φm φb (shiftLeft b₀.val s)) := rfl

theorem backwardStep_left_border_eq {r N : ℕ} [NeZero N] (hN : 2 * r ≤ N)
    (φm φb : CARule r) (s : BitString N) (i : Fin N)
    (hb : (modIdx (N := N) ((i : ℤ) + (r : ℤ)) : ℕ) < 2 * r) :
    backwardStep .left r φm φb s i =
      φb (fun _ => s (modIdx ((i : ℤ) + (r : ℤ)))) := by
  simp only [backwardStep]
  set t : Fin N := modIdx ((r : ℤ) - 1 - (i : ℤ))
  have ht_val : (t : ℤ) = ((r : ℤ) - 1 - (i : ℤ)) % (N : ℤ) := modIdx_val _
  set j : Fin N := modIdx ((i : ℤ) + (r : ℤ))
  have hj_val : (j : ℤ) = ((i : ℤ) + (r : ℤ)) % (N : ℤ) := modIdx_val _
  have hsum : modIdx (N := N) ((2 * (r : ℤ) - 1) - (t : ℤ)) = j := by
    rw [show (t : ℤ) = (modIdx (N := N) ((r : ℤ) - 1 - (i : ℤ)) : ℤ) from rfl,
      modIdx_sub_right]
    rw [modIdx_eq_iff]; ring_nf
  have ht_lt : t.val < 2 * r := by
    have hlt_j : (j.val : ℤ) < 2 * (r : ℤ) := by exact_mod_cast hb
    have hmod_eq : ((2 * (r : ℤ) - 1 - (j.val : ℤ)) % (N : ℤ)) = (t : ℤ) := by
      rw [ht_val, hj_val, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
      congr 1; ring
    have hbounds : 0 ≤ 2 * (r : ℤ) - 1 - (j.val : ℤ) ∧
        2 * (r : ℤ) - 1 - (j.val : ℤ) < N := by omega
    rw [Int.emod_eq_of_lt hbounds.1 hbounds.2] at hmod_eq
    omega
  rw [backwardLeftOrder.eq_1]
  simp only [ht_lt, ↓reduceDIte, hsum]

theorem backwardStep_right_border_eq {r N : ℕ} [NeZero N]
    (φm φb : CARule r) (s : BitString N) (i : Fin N)
    (hb : (modIdx (N := N) ((i : ℤ) - (r : ℤ)) : ℕ) < 2 * r) :
    backwardStep .right r φm φb s i =
      φb (fun _ => s (modIdx ((i : ℤ) - (r : ℤ)))) := by
  simp only [backwardStep]
  rw [backwardRightOrder.eq_1]
  simp only [hb, ↓reduceDIte, modIdx_coe]

/-! ### Standard HCA Parameters (`r = 4`, `N = 128`) -/

/-- Radius parameter `r = 4` of the HCA block cipher (Section 3.2, `main.tex:195`). -/
abbrev hcaRadius : ℕ := 4

/-- Block length `N = 128` bits of the HCA block cipher (Section 3.1, `main.tex:187`). -/
abbrev hcaBlockSize : ℕ := 128

/-- Number of evolution rounds `T = 128` of the HCA block cipher (Section 3.3, `main.tex:228`). -/
abbrev hcaRounds : ℕ := 128

/-- Single forward evolution step of HCA (`r = 4`, `N = 128`) derived from a 257-bit key `K`. -/
@[expose] def hcaForwardStep (K : BitString 257) (s : BitString 128) : BitString 128 :=
  forwardStep hcaRadius (createRuleMain (r := hcaRadius) K)
    (createRuleBorder (r := hcaRadius) K) s

theorem hcaForwardStep_eq (K : BitString 257) (s : BitString 128) :
    hcaForwardStep K s =
      forwardStep hcaRadius (createRuleMain (r := hcaRadius) K)
        (createRuleBorder (r := hcaRadius) K) s := rfl

/-- Single backward evolution step of HCA (`r = 4`, `N = 128`) derived from a 257-bit key `K`. -/
@[expose] def hcaBackwardStep (K : BitString 257) (s : BitString 128) : BitString 128 :=
  backwardStep (keyDirection (r := hcaRadius) K) hcaRadius
    (createRuleMain (r := hcaRadius) K) (createRuleBorder (r := hcaRadius) K) s

end Papers.arxiv_2106_04777
