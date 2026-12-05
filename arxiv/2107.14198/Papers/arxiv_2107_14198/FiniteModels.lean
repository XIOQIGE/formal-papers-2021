module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuela Busaniche, Nikolaos Galatos, and
   Miguel Andrés Marcos, "Twist structures and Nelson conuclei", arXiv:2107.14198 (v1),
   https://arxiv.org/abs/2107.14198. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Order.Lattice.ResiduatedTwist.Twist
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Canonical Two- and Three-Element Residuated Lattices

This module constructs the four canonical finite two- and three-element commutative residuated
lattices studied in `arXiv:2107.14198v1` as concrete carriers for twist products, natural Nelson
conuclei, Rasiowa quotients, non-term-definable conuclei, Nelson-type algebras, and
involutive-image Nelson conucleus algebras:

1. **`Papers.arxiv_2107_14198.TwoRL` ($\mathbf{2} = \{0, 1\}$)**: the two-element Boolean
   residuated lattice with $0 < 1$, meet as monoidal multiplication, and Boolean implication as
   residual.
2. **`Papers.arxiv_2107_14198.WajsbergThree` ($\mathbf{\L}_3 = \{0, a, 1\}$)**: the three-element
   Wajsberg (Łukasiewicz) chain with $0 < a < 1$, nilpotent middle square $a^2 = 0$, and
   involutive negation $(x \Rightarrow \bot) \Rightarrow \bot = x$.
3. **`Papers.arxiv_2107_14198.GodelThree` ($\mathbf{G}_3 = \{0, a, 1\}$)**: the three-element
   Gödel hoop (Heyting chain) with $0 < a < 1$, idempotent multiplication $x \cdot y = x \sqcap y$
   ($a^2 = a$), and non-involutive pseudo-complement $(a \Rightarrow \bot) \Rightarrow \bot = 1
   \ne a$.
4. **`Papers.arxiv_2107_14198.SugiharaThree` ($\mathbf{S}_3 = \{0, e, \top\}$)**: the
   three-element Sugihara monoid with $0 < e < \top$, non-top monoidal unit $1 = e$ (hence
   non-integral), idempotent multiplication, and odd involution
   $(x \Rightarrow e) \Rightarrow e = x$.

## Main declarations

- `Papers.arxiv_2107_14198.TwoRL`, `Papers.arxiv_2107_14198.TwoRL.instBooleanAlgebra`,
  `Papers.arxiv_2107_14198.TwoRL.instCommResiduatedLattice`,
  `Papers.arxiv_2107_14198.TwoRL.card_eq`,
  `Papers.arxiv_2107_14198.TwoRL.isIntegral`, `Papers.arxiv_2107_14198.TwoRL.isComm`,
  `Papers.arxiv_2107_14198.TwoRL.himp_bot_himp_bot`.
- `Papers.arxiv_2107_14198.WajsbergThree`,
  `Papers.arxiv_2107_14198.WajsbergThree.instCommResiduatedLattice`,
  `Papers.arxiv_2107_14198.WajsbergThree.card_eq`,
  `Papers.arxiv_2107_14198.WajsbergThree.isIntegral`,
  `Papers.arxiv_2107_14198.WajsbergThree.isComm`,
  `Papers.arxiv_2107_14198.WajsbergThree.himp_bot_himp_bot`,
  `Papers.arxiv_2107_14198.WajsbergThree.mid_mul_mid`,
  `Papers.arxiv_2107_14198.WajsbergThree.mid_sq_ne_mid`.
- `Papers.arxiv_2107_14198.GodelThree`,
  `Papers.arxiv_2107_14198.GodelThree.instHeytingAlgebra`,
  `Papers.arxiv_2107_14198.GodelThree.instCommResiduatedLattice`,
  `Papers.arxiv_2107_14198.GodelThree.card_eq`,
  `Papers.arxiv_2107_14198.GodelThree.isIntegral`,
  `Papers.arxiv_2107_14198.GodelThree.isComm`,
  `Papers.arxiv_2107_14198.GodelThree.mid_mul_mid`,
  `Papers.arxiv_2107_14198.GodelThree.mid_himp_bot_himp_bot_ne_mid`.
- `Papers.arxiv_2107_14198.SugiharaThree`,
  `Papers.arxiv_2107_14198.SugiharaThree.instCommResiduatedLattice`,
  `Papers.arxiv_2107_14198.SugiharaThree.card_eq`,
  `Papers.arxiv_2107_14198.SugiharaThree.isComm`,
  `Papers.arxiv_2107_14198.SugiharaThree.not_isIntegral`,
  `Papers.arxiv_2107_14198.SugiharaThree.himp_unit_himp_unit`,
  `Papers.arxiv_2107_14198.SugiharaThree.unit_himp_bot_himp_bot_ne_unit`.

## Source correspondence

From `main.tex` (`arXiv:2107.14198v1`):

- Section 2.1, Figure 1: `Papers.arxiv_2107_14198.TwoRL` and its Boolean and commutative
  residuated-lattice structure.
- Section 2.1, Figure 2: `Papers.arxiv_2107_14198.WajsbergThree`,
  `Papers.arxiv_2107_14198.GodelThree`, and `Papers.arxiv_2107_14198.SugiharaThree`.
- Section 3.1, Figure 3, Section 3.2 (non-surjectivity remark on $\mathbf{G}_3$), Section 4,
  Figure 4 (on $\mathbf{\L}_3$ and $\mathbf{G}_3$ in $\mathcal{NT}$), and Section 5.2
  (involutive-image algebras): operation tables and structural identities for `TwoRL`,
  `WajsbergThree`, `GodelThree`, and `SugiharaThree`.
-/

@[expose] public section

namespace Papers.arxiv_2107_14198

open Order ResiduatedLattice

/-! ### 1. The Two-Element Boolean Residuated Lattice $\mathbf{2} = \{0, 1\}$ -/

/-- The two-element Boolean residuated lattice $\mathbf{2} = \{0, 1\}$ with $0 < 1$, meet as
monoidal multiplication, $1$ as monoidal unit, and Boolean implication as residual. -/
inductive TwoRL : Type
  /-- Bottom and absorbing element $0 \in \mathbf{2}$. -/
  | zero : TwoRL
  /-- Top and monoidal identity element $1 \in \mathbf{2}$. -/
  | one : TwoRL
  deriving DecidableEq

namespace TwoRL

/-- Order-embedding of `TwoRL` into `ℕ` sending `zero` to $0$ and `one` to $1$. -/
def toNat : TwoRL → ℕ
  | .zero => 0
  | .one => 1

/-- `toNat` maps `zero` to `0`. -/
@[simp, grind =] theorem toNat_zero : toNat .zero = 0 := rfl

/-- `toNat` maps `one` to `1`. -/
@[simp, grind =] theorem toNat_one : toNat .one = 1 := rfl

/-- The numerical encoding `TwoRL.toNat` is injective. -/
theorem toNat_injective : Function.Injective toNat := by
  intro x y; cases x <;> cases y <;> decide

/-- Linear order on `TwoRL` with `zero < one`. -/
instance instLinearOrder : LinearOrder TwoRL where
  le x y := toNat x ≤ toNat y
  lt x y := toNat x < toNat y
  le_refl x := Nat.le_refl (toNat x)
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> decide
  le_antisymm _ _ h₁ h₂ := toNat_injective (Nat.le_antisymm h₁ h₂)
  le_total x y := Nat.le_total (toNat x) (toNat y)
  toDecidableLE x y := Nat.decLe (toNat x) (toNat y)
  toDecidableEq := inferInstance
  toDecidableLT x y := Nat.decLt (toNat x) (toNat y)
  max x y := match x, y with
    | .zero, y => y
    | x, .zero => x
    | .one, .one => .one
  min x y := match x, y with
    | .one, y => y
    | x, .one => x
    | .zero, .zero => .zero
  max_def x y := by cases x <;> cases y <;> rfl
  min_def x y := by cases x <;> cases y <;> rfl

/-- Bounded order on `TwoRL` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder TwoRL where
  bot := .zero
  top := .one
  bot_le x := by cases x <;> decide
  le_top x := by cases x <;> decide

/-- Default inhabitant `zero` of `TwoRL`. -/
instance instInhabited : Inhabited TwoRL := ⟨.zero⟩

/-- `TwoRL` is nontrivial, witnessed by `zero ≠ one`. -/
instance instNontrivial : Nontrivial TwoRL := ⟨⟨.zero, .one, by decide⟩⟩

/-- Finite enumeration `{zero, one}` of `TwoRL`. -/
instance instFintype : Fintype TwoRL where
  elems := {.zero, .one}
  complete x := by cases x <;> simp

/-- `TwoRL` has cardinality $2$. -/
@[simp, grind =] theorem card_eq : Fintype.card TwoRL = 2 := rfl

/-- Boolean algebra structure on `TwoRL` with `zeroᶜ = one` and `oneᶜ = zero`; this also provides
`HeytingAlgebra TwoRL` via Mathlib's `BooleanAlgebra` hierarchy. -/
instance instBooleanAlgebra : BooleanAlgebra TwoRL where
  __ := (inferInstance : DistribLattice TwoRL)
  __ := instBoundedOrder
  compl
    | .zero => .one
    | .one => .zero
  himp x y := match x, y with
    | .zero, _ => .one
    | .one, y => y
  sdiff x y := match x, y with
    | x, .zero => x
    | _, .one => .zero
  inf_compl_le_bot x := by cases x <;> decide
  top_le_sup_compl x := by cases x <;> decide
  sdiff_eq x y := by cases x <;> cases y <;> rfl
  himp_eq x y := by cases x <;> cases y <;> rfl

/-- Commutative residuated lattice structure on `TwoRL` induced by its Heyting/Boolean structure,
with `x * y = x ⊓ y`, `1 = one`, and `x ⇨ y` as residual. -/
instance instCommResiduatedLattice : CommResiduatedLattice TwoRL :=
  GeneralizedHeytingAlgebra.toCommResiduatedLattice

/-- Bottom element of `TwoRL` is `zero`. -/
@[simp, grind =] theorem bot_eq : (⊥ : TwoRL) = .zero := rfl

/-- Top element of `TwoRL` is `one`. -/
@[simp, grind =] theorem top_eq : (⊤ : TwoRL) = .one := rfl

/-- Monoidal identity of `TwoRL` is `one`. -/
@[simp, grind =] theorem one_eq : (1 : TwoRL) = .one := rfl

/-- Order characterization on `TwoRL` via `toNat`. -/
theorem le_iff_toNat_le {x y : TwoRL} : x ≤ y ↔ toNat x ≤ toNat y := Iff.rfl

/-- Strict order characterization on `TwoRL` via `toNat`. -/
theorem lt_iff_toNat_lt {x y : TwoRL} : x < y ↔ toNat x < toNat y := Iff.rfl
@[simp] theorem zero_le (x : TwoRL) : .zero ≤ x := by cases x <;> decide
@[simp] theorem le_one (x : TwoRL) : x ≤ .one := by cases x <;> decide
@[simp] theorem not_one_le_zero : ¬ ((.one : TwoRL) ≤ .zero) := by decide
@[simp] theorem zero_lt_one : (.zero : TwoRL) < .one := by decide
@[simp] theorem not_lt_zero (x : TwoRL) : ¬ (x < .zero) := by cases x <;> decide
@[simp] theorem not_one_lt (x : TwoRL) : ¬ ((.one : TwoRL) < x) := by cases x <;> decide
@[grind =] theorem zero_inf (x : TwoRL) : .zero ⊓ x = .zero := by cases x <;> rfl
@[grind =] theorem inf_zero (x : TwoRL) : x ⊓ .zero = .zero := by cases x <;> rfl
@[grind =] theorem one_inf (x : TwoRL) : .one ⊓ x = x := rfl
@[grind =] theorem inf_one (x : TwoRL) : x ⊓ .one = x := by cases x <;> rfl
@[grind =] theorem zero_sup (x : TwoRL) : .zero ⊔ x = x := rfl
@[grind =] theorem sup_zero (x : TwoRL) : x ⊔ .zero = x := by cases x <;> rfl
@[grind =] theorem one_sup (x : TwoRL) : .one ⊔ x = .one := by cases x <;> rfl
@[grind =] theorem sup_one (x : TwoRL) : x ⊔ .one = .one := by cases x <;> rfl
@[simp, grind =] theorem compl_zero : (.zero : TwoRL)ᶜ = .one := rfl
@[simp, grind =] theorem compl_one : (.one : TwoRL)ᶜ = .zero := rfl

/-- Monoidal multiplication on `TwoRL` coincides with lattice meet `⊓`. -/
theorem mul_eq_inf (x y : TwoRL) : x * y = x ⊓ y := rfl
@[simp, grind =] theorem zero_mul (x : TwoRL) : .zero * x = .zero := by cases x <;> rfl
@[simp, grind =] theorem mul_zero (x : TwoRL) : x * .zero = .zero := by cases x <;> rfl
@[simp, grind =] theorem one_mul_eq (x : TwoRL) : .one * x = x := rfl
@[simp, grind =] theorem mul_one_eq (x : TwoRL) : x * .one = x := by cases x <;> rfl

/-- Multiplication on `TwoRL` is idempotent. -/
@[grind =] theorem mul_idem (x : TwoRL) : x * x = x := by cases x <;> rfl
@[simp, grind =] theorem zero_himp (x : TwoRL) : .zero ⇨ x = .one := rfl
@[simp, grind =] theorem one_himp_eq (x : TwoRL) : .one ⇨ x = x := rfl
@[simp, grind =] theorem himp_one (x : TwoRL) : x ⇨ .one = .one := by cases x <;> rfl
@[simp, grind =] theorem himp_zero_himp_zero (x : TwoRL) : (x ⇨ .zero) ⇨ .zero = x := by
  cases x <;> rfl

/-- Double-negation law `(x ⇨ ⊥) ⇨ ⊥ = x` on `TwoRL`. -/
theorem himp_bot_himp_bot (x : TwoRL) : (x ⇨ ⊥) ⇨ ⊥ = x := by cases x <;> rfl

/-- The two-element Boolean residuated lattice `TwoRL` is integral (`∀ x, x ≤ 1`). -/
theorem isIntegral : IsIntegral TwoRL := fun x ↦ le_one x

/-- The two-element Boolean residuated lattice `TwoRL` is commutative (`∀ x y, x * y = y * x`). -/
theorem isComm : IsComm TwoRL := mul_comm

end TwoRL

/-! ### 2. The Three-Element Wajsberg Chain $\mathbf{\L}_3 = \{0, a, 1\}$ -/

/-- The three-element Wajsberg (Łukasiewicz) chain $\mathbf{\L}_3 = \{0, a, 1\}$ with
$0 < a < 1$, monoidal unit $1$, nilpotent middle product $a \cdot a = 0$, and Łukasiewicz
implication ($a \Rightarrow 0 = a$). -/
inductive WajsbergThree : Type
  /-- Bottom element $0 \in \mathbf{\L}_3$. -/
  | zero : WajsbergThree
  /-- Intermediate nilpotent element $a \in \mathbf{\L}_3$ satisfying $a^2 = 0$. -/
  | mid : WajsbergThree
  /-- Top and monoidal identity element $1 \in \mathbf{\L}_3$. -/
  | one : WajsbergThree
  deriving DecidableEq

namespace WajsbergThree

/-- Order-embedding of `WajsbergThree` into `ℕ` sending `zero`, `mid`, `one` to $0, 1, 2$. -/
def toNat : WajsbergThree → ℕ
  | .zero => 0
  | .mid => 1
  | .one => 2

/-- `toNat` maps `zero` to `0`. -/
@[simp, grind =] theorem toNat_zero : toNat .zero = 0 := rfl

/-- `toNat` maps `mid` to `1`. -/
@[simp, grind =] theorem toNat_mid : toNat .mid = 1 := rfl

/-- `toNat` maps `one` to `2`. -/
@[simp, grind =] theorem toNat_one : toNat .one = 2 := rfl

/-- The numerical encoding `WajsbergThree.toNat` is injective. -/
theorem toNat_injective : Function.Injective toNat := by
  intro x y; cases x <;> cases y <;> decide

/-- Linear order on `WajsbergThree` with `zero < mid < one`. -/
instance instLinearOrder : LinearOrder WajsbergThree where
  le x y := toNat x ≤ toNat y
  lt x y := toNat x < toNat y
  le_refl x := Nat.le_refl (toNat x)
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> decide
  le_antisymm _ _ h₁ h₂ := toNat_injective (Nat.le_antisymm h₁ h₂)
  le_total x y := Nat.le_total (toNat x) (toNat y)
  toDecidableLE x y := Nat.decLe (toNat x) (toNat y)
  toDecidableEq := inferInstance
  toDecidableLT x y := Nat.decLt (toNat x) (toNat y)
  max x y := match x, y with
    | .zero, y => y
    | x, .zero => x
    | .one, _ => .one
    | _, .one => .one
    | .mid, .mid => .mid
  min x y := match x, y with
    | .one, y => y
    | x, .one => x
    | .zero, _ => .zero
    | _, .zero => .zero
    | .mid, .mid => .mid
  max_def x y := by cases x <;> cases y <;> rfl
  min_def x y := by cases x <;> cases y <;> rfl

/-- Bounded order on `WajsbergThree` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder WajsbergThree where
  bot := .zero
  top := .one
  bot_le x := by cases x <;> decide
  le_top x := by cases x <;> decide

/-- Default inhabitant `zero` of `WajsbergThree`. -/
instance instInhabited : Inhabited WajsbergThree := ⟨.zero⟩

/-- `WajsbergThree` is nontrivial, witnessed by `zero ≠ one`. -/
instance instNontrivial : Nontrivial WajsbergThree := ⟨⟨.zero, .one, by decide⟩⟩

/-- Finite enumeration `{zero, mid, one}` of `WajsbergThree`. -/
instance instFintype : Fintype WajsbergThree where
  elems := {.zero, .mid, .one}
  complete x := by cases x <;> simp

/-- `WajsbergThree` has cardinality $3$. -/
@[simp, grind =] theorem card_eq : Fintype.card WajsbergThree = 3 := rfl

/-- Commutative residuated lattice structure on `WajsbergThree` ($\mathbf{\L}_3$) with Łukasiewicz
multiplication (`mid * mid = zero`, `1 = one`) and Łukasiewicz implication (`mid ⇨ zero = mid`). -/
instance instCommResiduatedLattice : CommResiduatedLattice WajsbergThree where
  mul x y := match x, y with
    | .zero, _ => .zero
    | _, .zero => .zero
    | .one, y => y
    | x, .one => x
    | .mid, .mid => .zero
  one := .one
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl
  himp x y := match x, y with
    | .zero, _ => .one
    | .one, y => y
    | .mid, .zero => .mid
    | .mid, .mid => .one
    | .mid, .one => .one
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide

/-- Bottom element of `WajsbergThree` is `zero`. -/
@[simp, grind =] theorem bot_eq : (⊥ : WajsbergThree) = .zero := rfl

/-- Top element of `WajsbergThree` is `one`. -/
@[simp, grind =] theorem top_eq : (⊤ : WajsbergThree) = .one := rfl

/-- Monoidal identity of `WajsbergThree` is `one`. -/
@[simp, grind =] theorem one_eq : (1 : WajsbergThree) = .one := rfl

/-- Order characterization on `WajsbergThree` via `toNat`. -/
theorem le_iff_toNat_le {x y : WajsbergThree} : x ≤ y ↔ toNat x ≤ toNat y := Iff.rfl

/-- Strict order characterization on `WajsbergThree` via `toNat`. -/
theorem lt_iff_toNat_lt {x y : WajsbergThree} : x < y ↔ toNat x < toNat y := Iff.rfl
@[simp] theorem zero_le (x : WajsbergThree) : .zero ≤ x := by cases x <;> decide
@[simp] theorem le_one (x : WajsbergThree) : x ≤ .one := by cases x <;> decide
@[simp] theorem not_mid_le_zero : ¬ ((.mid : WajsbergThree) ≤ .zero) := by decide
@[simp] theorem not_one_le_zero : ¬ ((.one : WajsbergThree) ≤ .zero) := by decide
@[simp] theorem not_one_le_mid : ¬ ((.one : WajsbergThree) ≤ .mid) := by decide
@[simp] theorem zero_lt_mid : (.zero : WajsbergThree) < .mid := by decide
@[simp] theorem zero_lt_one : (.zero : WajsbergThree) < .one := by decide
@[simp] theorem mid_lt_one : (.mid : WajsbergThree) < .one := by decide
@[simp] theorem not_lt_zero (x : WajsbergThree) : ¬ (x < .zero) := by cases x <;> decide
@[simp] theorem not_one_lt (x : WajsbergThree) : ¬ ((.one : WajsbergThree) < x) := by
  cases x <;> decide
@[grind =] theorem zero_inf (x : WajsbergThree) : .zero ⊓ x = .zero := by cases x <;> rfl
@[grind =] theorem inf_zero (x : WajsbergThree) : x ⊓ .zero = .zero := by cases x <;> rfl
@[grind =] theorem one_inf (x : WajsbergThree) : .one ⊓ x = x := rfl
@[grind =] theorem inf_one (x : WajsbergThree) : x ⊓ .one = x := by cases x <;> rfl
@[grind =] theorem mid_inf_mid : (.mid : WajsbergThree) ⊓ .mid = .mid := rfl
@[grind =] theorem zero_sup (x : WajsbergThree) : .zero ⊔ x = x := rfl
@[grind =] theorem sup_zero (x : WajsbergThree) : x ⊔ .zero = x := by cases x <;> rfl
@[grind =] theorem one_sup (x : WajsbergThree) : .one ⊔ x = .one := by cases x <;> rfl
@[grind =] theorem sup_one (x : WajsbergThree) : x ⊔ .one = .one := by cases x <;> rfl
@[grind =] theorem mid_sup_mid : (.mid : WajsbergThree) ⊔ .mid = .mid := rfl
@[simp, grind =] theorem zero_mul (x : WajsbergThree) : .zero * x = .zero := rfl
@[simp, grind =] theorem mul_zero (x : WajsbergThree) : x * .zero = .zero := by cases x <;> rfl
@[simp, grind =] theorem one_mul_eq (x : WajsbergThree) : .one * x = x := by cases x <;> rfl
@[simp, grind =] theorem mul_one_eq (x : WajsbergThree) : x * .one = x := by cases x <;> rfl

/-- Nilpotent square of the middle element $a \cdot a = 0$ in $\mathbf{\L}_3$. -/
@[simp, grind =] theorem mid_mul_mid : (.mid : WajsbergThree) * .mid = .zero := rfl

/-- In $\mathbf{\L}_3$, the square $a^2$ equals $0$. -/
@[simp, grind =] theorem mid_sq_eq_zero : (.mid : WajsbergThree) ^ 2 = .zero := rfl

/-- Non-idempotence of the middle element in $\mathbf{\L}_3$: $a^2 \ne a$. -/
theorem mid_sq_ne_mid : (.mid : WajsbergThree) ^ 2 ≠ .mid := by decide
@[simp, grind =] theorem zero_himp (x : WajsbergThree) : .zero ⇨ x = .one := rfl
@[simp, grind =] theorem one_himp_eq (x : WajsbergThree) : .one ⇨ x = x := rfl
@[simp, grind =] theorem mid_himp_zero : (.mid : WajsbergThree) ⇨ .zero = .mid := rfl
@[simp, grind =] theorem mid_himp_mid : (.mid : WajsbergThree) ⇨ .mid = .one := rfl
@[simp, grind =] theorem mid_himp_one : (.mid : WajsbergThree) ⇨ .one = .one := rfl
@[grind =] theorem himp_one (x : WajsbergThree) : x ⇨ .one = .one := by cases x <;> rfl
@[grind =] theorem himp_self_eq_one (x : WajsbergThree) : x ⇨ x = .one := by cases x <;> rfl
@[simp, grind =] theorem himp_zero_himp_zero (x : WajsbergThree) : (x ⇨ .zero) ⇨ .zero = x := by
  cases x <;> rfl

/-- Double-negation law `(x ⇨ ⊥) ⇨ ⊥ = x` on the three-element Wajsberg chain $\mathbf{\L}_3$. -/
theorem himp_bot_himp_bot (x : WajsbergThree) : (x ⇨ ⊥) ⇨ ⊥ = x := by cases x <;> rfl

/-- The three-element Wajsberg chain `WajsbergThree` is integral (`∀ x, x ≤ 1`). -/
theorem isIntegral : IsIntegral WajsbergThree := fun x ↦ le_one x

/-- The three-element Wajsberg chain `WajsbergThree` is commutative (`∀ x y, x * y = y * x`). -/
theorem isComm : IsComm WajsbergThree := mul_comm

/-- Multiplication on `WajsbergThree` is not idempotent, separating $\mathbf{\L}_3$ from Heyting
algebras. -/
theorem not_forall_mul_self : ¬ ∀ x : WajsbergThree, x * x = x := by
  intro h; have hmid := h .mid; exact absurd hmid (by decide)

end WajsbergThree

/-! ### 3. The Three-Element Gödel Hoop $\mathbf{G}_3 = \{0, a, 1\}$ -/

/-- The three-element Gödel hoop (Heyting chain) $\mathbf{G}_3 = \{0, a, 1\}$ with $0 < a < 1$,
idempotent multiplication $x \cdot y = x \sqcap y$ ($a^2 = a$), monoidal unit $1$, and Gödel
implication $x \Rightarrow y = 1$ if $x \le y$ and $y$ otherwise ($a \Rightarrow 0 = 0$). -/
inductive GodelThree : Type
  /-- Bottom element $0 \in \mathbf{G}_3$. -/
  | zero : GodelThree
  /-- Intermediate idempotent element $a \in \mathbf{G}_3$ satisfying $a^2 = a$. -/
  | mid : GodelThree
  /-- Top and monoidal identity element $1 \in \mathbf{G}_3$. -/
  | one : GodelThree
  deriving DecidableEq

namespace GodelThree

/-- Order-embedding of `GodelThree` into `ℕ` sending `zero`, `mid`, `one` to $0, 1, 2$. -/
def toNat : GodelThree → ℕ
  | .zero => 0
  | .mid => 1
  | .one => 2

/-- `toNat` maps `zero` to `0`. -/
@[simp, grind =] theorem toNat_zero : toNat .zero = 0 := rfl

/-- `toNat` maps `mid` to `1`. -/
@[simp, grind =] theorem toNat_mid : toNat .mid = 1 := rfl

/-- `toNat` maps `one` to `2`. -/
@[simp, grind =] theorem toNat_one : toNat .one = 2 := rfl

/-- The numerical encoding `GodelThree.toNat` is injective. -/
theorem toNat_injective : Function.Injective toNat := by
  intro x y; cases x <;> cases y <;> decide

/-- Linear order on `GodelThree` with `zero < mid < one`. -/
instance instLinearOrder : LinearOrder GodelThree where
  le x y := toNat x ≤ toNat y
  lt x y := toNat x < toNat y
  le_refl x := Nat.le_refl (toNat x)
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> decide
  le_antisymm _ _ h₁ h₂ := toNat_injective (Nat.le_antisymm h₁ h₂)
  le_total x y := Nat.le_total (toNat x) (toNat y)
  toDecidableLE x y := Nat.decLe (toNat x) (toNat y)
  toDecidableEq := inferInstance
  toDecidableLT x y := Nat.decLt (toNat x) (toNat y)
  max x y := match x, y with
    | .zero, y => y
    | x, .zero => x
    | .one, _ => .one
    | _, .one => .one
    | .mid, .mid => .mid
  min x y := match x, y with
    | .one, y => y
    | x, .one => x
    | .zero, _ => .zero
    | _, .zero => .zero
    | .mid, .mid => .mid
  max_def x y := by cases x <;> cases y <;> rfl
  min_def x y := by cases x <;> cases y <;> rfl

/-- Bounded order on `GodelThree` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder GodelThree where
  bot := .zero
  top := .one
  bot_le x := by cases x <;> decide
  le_top x := by cases x <;> decide

/-- Default inhabitant `zero` of `GodelThree`. -/
instance instInhabited : Inhabited GodelThree := ⟨.zero⟩

/-- `GodelThree` is nontrivial, witnessed by `zero ≠ one`. -/
instance instNontrivial : Nontrivial GodelThree := ⟨⟨.zero, .one, by decide⟩⟩

/-- Finite enumeration `{zero, mid, one}` of `GodelThree`. -/
instance instFintype : Fintype GodelThree where
  elems := {.zero, .mid, .one}
  complete x := by cases x <;> simp

/-- `GodelThree` has cardinality $3$. -/
@[simp, grind =] theorem card_eq : Fintype.card GodelThree = 3 := rfl

/-- Heyting algebra structure on `GodelThree` induced by its bounded linear order, with
`x ⇨ y = if x ≤ y then one else y`. -/
instance instHeytingAlgebra : HeytingAlgebra GodelThree :=
  (LinearOrder.toBiheytingAlgebra GodelThree).toHeytingAlgebra

/-- Commutative residuated lattice structure on `GodelThree` ($\mathbf{G}_3$) with `x * y = x ⊓ y`,
`1 = one`, and Heyting implication `x ⇨ y` as residual. -/
instance instCommResiduatedLattice : CommResiduatedLattice GodelThree :=
  GeneralizedHeytingAlgebra.toCommResiduatedLattice

/-- Bottom element of `GodelThree` is `zero`. -/
@[simp, grind =] theorem bot_eq : (⊥ : GodelThree) = .zero := rfl

/-- Top element of `GodelThree` is `one`. -/
@[simp, grind =] theorem top_eq : (⊤ : GodelThree) = .one := rfl

/-- Monoidal identity of `GodelThree` is `one`. -/
@[simp, grind =] theorem one_eq : (1 : GodelThree) = .one := rfl

/-- Monoidal multiplication on `GodelThree` coincides with lattice meet `⊓`. -/
theorem mul_eq_inf (x y : GodelThree) : x * y = x ⊓ y := rfl

/-- Gödel implication formula `x ⇨ y = if x ≤ y then one else y` on `GodelThree`. -/
theorem himp_def (x y : GodelThree) : x ⇨ y = if x ≤ y then .one else y := rfl

/-- Order characterization on `GodelThree` via `toNat`. -/
theorem le_iff_toNat_le {x y : GodelThree} : x ≤ y ↔ toNat x ≤ toNat y := Iff.rfl

/-- Strict order characterization on `GodelThree` via `toNat`. -/
theorem lt_iff_toNat_lt {x y : GodelThree} : x < y ↔ toNat x < toNat y := Iff.rfl
@[simp] theorem zero_le (x : GodelThree) : .zero ≤ x := by cases x <;> decide
@[simp] theorem le_one (x : GodelThree) : x ≤ .one := by cases x <;> decide
@[simp] theorem not_mid_le_zero : ¬ ((.mid : GodelThree) ≤ .zero) := by decide
@[simp] theorem not_one_le_zero : ¬ ((.one : GodelThree) ≤ .zero) := by decide
@[simp] theorem not_one_le_mid : ¬ ((.one : GodelThree) ≤ .mid) := by decide
@[simp] theorem zero_lt_mid : (.zero : GodelThree) < .mid := by decide
@[simp] theorem zero_lt_one : (.zero : GodelThree) < .one := by decide
@[simp] theorem mid_lt_one : (.mid : GodelThree) < .one := by decide
@[simp] theorem not_lt_zero (x : GodelThree) : ¬ (x < .zero) := by cases x <;> decide
@[simp] theorem not_one_lt (x : GodelThree) : ¬ ((.one : GodelThree) < x) := by
  cases x <;> decide
@[grind =] theorem zero_inf (x : GodelThree) : .zero ⊓ x = .zero := by cases x <;> rfl
@[grind =] theorem inf_zero (x : GodelThree) : x ⊓ .zero = .zero := by cases x <;> rfl
@[grind =] theorem one_inf (x : GodelThree) : .one ⊓ x = x := rfl
@[grind =] theorem inf_one (x : GodelThree) : x ⊓ .one = x := by cases x <;> rfl
@[grind =] theorem mid_inf_mid : (.mid : GodelThree) ⊓ .mid = .mid := rfl
@[grind =] theorem zero_sup (x : GodelThree) : .zero ⊔ x = x := rfl
@[grind =] theorem sup_zero (x : GodelThree) : x ⊔ .zero = x := by cases x <;> rfl
@[grind =] theorem one_sup (x : GodelThree) : .one ⊔ x = .one := by cases x <;> rfl
@[grind =] theorem sup_one (x : GodelThree) : x ⊔ .one = .one := by cases x <;> rfl
@[grind =] theorem mid_sup_mid : (.mid : GodelThree) ⊔ .mid = .mid := rfl
@[simp, grind =] theorem zero_mul (x : GodelThree) : .zero * x = .zero := by cases x <;> rfl
@[simp, grind =] theorem mul_zero (x : GodelThree) : x * .zero = .zero := by cases x <;> rfl
@[simp, grind =] theorem one_mul_eq (x : GodelThree) : .one * x = x := rfl
@[simp, grind =] theorem mul_one_eq (x : GodelThree) : x * .one = x := by cases x <;> rfl

/-- Idempotent square of the middle element $a \cdot a = a$ in $\mathbf{G}_3$. -/
@[simp, grind =] theorem mid_mul_mid : (.mid : GodelThree) * .mid = .mid := rfl

/-- In $\mathbf{G}_3$, the square $a^2$ equals $a$. -/
@[simp, grind =] theorem mid_sq_eq_mid : (.mid : GodelThree) ^ 2 = .mid := rfl

/-- Every element of `GodelThree` is multiplicatively idempotent. -/
@[grind =] theorem mul_idem (x : GodelThree) : x * x = x := by cases x <;> rfl
@[simp, grind =] theorem zero_himp (x : GodelThree) : .zero ⇨ x = .one := by cases x <;> rfl
@[simp, grind =] theorem one_himp_eq (x : GodelThree) : .one ⇨ x = x := by cases x <;> rfl
@[simp, grind =] theorem himp_one (x : GodelThree) : x ⇨ .one = .one := by cases x <;> rfl

/-- In $\mathbf{G}_3$, $a \Rightarrow 0 = 0$. -/
@[simp, grind =] theorem mid_himp_zero : (.mid : GodelThree) ⇨ .zero = .zero := rfl
@[grind =] theorem mid_himp_mid : (.mid : GodelThree) ⇨ .mid = .one := rfl
@[simp, grind =] theorem compl_zero : (.zero : GodelThree)ᶜ = .one := rfl
@[simp, grind =] theorem compl_mid : (.mid : GodelThree)ᶜ = .zero := rfl
@[simp, grind =] theorem compl_one : (.one : GodelThree)ᶜ = .zero := rfl

/-- The three-element Gödel hoop `GodelThree` is integral (`∀ x, x ≤ 1`). -/
theorem isIntegral : IsIntegral GodelThree := fun x ↦ le_one x

/-- The three-element Gödel hoop `GodelThree` is commutative (`∀ x y, x * y = y * x`). -/
theorem isComm : IsComm GodelThree := mul_comm

/-- In $\mathbf{G}_3$, the double pseudo-complement of `mid` evaluates to `one`. -/
theorem mid_himp_bot_himp_bot : ((.mid : GodelThree) ⇨ ⊥) ⇨ ⊥ = .one := rfl

/-- Non-involutivity of pseudo-complementation on $\mathbf{G}_3$: `(mid ⇨ ⊥) ⇨ ⊥ ≠ mid`. -/
theorem mid_himp_bot_himp_bot_ne_mid : ((.mid : GodelThree) ⇨ ⊥) ⇨ ⊥ ≠ .mid := by decide

/-- Pseudo-complementation `x ↦ x ⇨ ⊥` is not involutive on `GodelThree`. -/
theorem not_forall_himp_bot_himp_bot : ¬ ∀ x : GodelThree, (x ⇨ ⊥) ⇨ ⊥ = x :=
  fun h ↦ mid_himp_bot_himp_bot_ne_mid (h .mid)

end GodelThree

/-! ### 4. The Three-Element Sugihara Monoid $\mathbf{S}_3 = \{0, e, \top\}$ -/

/-- The three-element Sugihara monoid $\mathbf{S}_3 = \{0, e, \top\}$ with $0 < e < \top$,
non-top monoidal unit $1 = e$, idempotent multiplication ($\top \cdot \top = \top$,
$0 \cdot x = 0$), and odd involutive residual ($x \mapsto x \Rightarrow e$). -/
inductive SugiharaThree : Type
  /-- Bottom and absorbing element $0 \in \mathbf{S}_3$. -/
  | zero : SugiharaThree
  /-- Intermediate monoidal identity element $e \in \mathbf{S}_3$. -/
  | unit : SugiharaThree
  /-- Top idempotent element $\top \in \mathbf{S}_3$ strictly above the unit $e$. -/
  | top : SugiharaThree
  deriving DecidableEq

namespace SugiharaThree

/-- Order-embedding of `SugiharaThree` into `ℕ` sending `zero`, `unit`, `top` to $0, 1, 2$. -/
def toNat : SugiharaThree → ℕ
  | .zero => 0
  | .unit => 1
  | .top => 2

/-- `toNat` maps `zero` to `0`. -/
@[simp, grind =] theorem toNat_zero : toNat .zero = 0 := rfl

/-- `toNat` maps `unit` to `1`. -/
@[simp, grind =] theorem toNat_unit : toNat .unit = 1 := rfl

/-- `toNat` maps `top` to `2`. -/
@[simp, grind =] theorem toNat_top : toNat .top = 2 := rfl

/-- The numerical encoding `SugiharaThree.toNat` is injective. -/
theorem toNat_injective : Function.Injective toNat := by
  intro x y; cases x <;> cases y <;> decide

/-- Linear order on `SugiharaThree` with `zero < unit < top`. -/
instance instLinearOrder : LinearOrder SugiharaThree where
  le x y := toNat x ≤ toNat y
  lt x y := toNat x < toNat y
  le_refl x := Nat.le_refl (toNat x)
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> decide
  le_antisymm _ _ h₁ h₂ := toNat_injective (Nat.le_antisymm h₁ h₂)
  le_total x y := Nat.le_total (toNat x) (toNat y)
  toDecidableLE x y := Nat.decLe (toNat x) (toNat y)
  toDecidableEq := inferInstance
  toDecidableLT x y := Nat.decLt (toNat x) (toNat y)
  max x y := match x, y with
    | .zero, y => y
    | x, .zero => x
    | .top, _ => .top
    | _, .top => .top
    | .unit, .unit => .unit
  min x y := match x, y with
    | .top, y => y
    | x, .top => x
    | .zero, _ => .zero
    | _, .zero => .zero
    | .unit, .unit => .unit
  max_def x y := by cases x <;> cases y <;> rfl
  min_def x y := by cases x <;> cases y <;> rfl

/-- Bounded order on `SugiharaThree` with `⊥ = zero` and `⊤ = top`. -/
instance instBoundedOrder : BoundedOrder SugiharaThree where
  bot := .zero
  top := .top
  bot_le x := by cases x <;> decide
  le_top x := by cases x <;> decide

/-- Default inhabitant `zero` of `SugiharaThree`. -/
instance instInhabited : Inhabited SugiharaThree := ⟨.zero⟩

/-- `SugiharaThree` is nontrivial, witnessed by `zero ≠ top`. -/
instance instNontrivial : Nontrivial SugiharaThree := ⟨⟨.zero, .top, by decide⟩⟩

/-- Finite enumeration `{zero, unit, top}` of `SugiharaThree`. -/
instance instFintype : Fintype SugiharaThree where
  elems := {.zero, .unit, .top}
  complete x := by cases x <;> simp

/-- `SugiharaThree` has cardinality $3$. -/
@[simp, grind =] theorem card_eq : Fintype.card SugiharaThree = 3 := rfl

/-- Commutative residuated lattice structure on `SugiharaThree` ($\mathbf{S}_3$) with monoidal
identity `1 = unit`, Sugihara multiplication (`top * top = top`, `zero * _ = zero`), and Sugihara
implication (`top ⇨ unit = zero`, `top ⇨ zero = zero`, `zero ⇨ _ = top`). -/
instance instCommResiduatedLattice : CommResiduatedLattice SugiharaThree where
  mul x y := match x, y with
    | .zero, _ => .zero
    | _, .zero => .zero
    | .unit, y => y
    | x, .unit => x
    | .top, .top => .top
  one := .unit
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_comm x y := by cases x <;> cases y <;> rfl
  himp x y := match x, y with
    | .zero, _ => .top
    | .unit, y => y
    | .top, .zero => .zero
    | .top, .unit => .zero
    | .top, .top => .top
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide

/-- Bottom element of `SugiharaThree` is `zero`. -/
@[simp, grind =] theorem bot_eq : (⊥ : SugiharaThree) = .zero := rfl

/-- Top element of `SugiharaThree` is `top`. -/
@[simp, grind =] theorem top_eq : (⊤ : SugiharaThree) = .top := rfl

/-- Monoidal identity of `SugiharaThree` is `unit` ($e$). -/
@[simp, grind =] theorem one_eq : (1 : SugiharaThree) = .unit := rfl

/-- Order characterization on `SugiharaThree` via `toNat`. -/
theorem le_iff_toNat_le {x y : SugiharaThree} : x ≤ y ↔ toNat x ≤ toNat y := Iff.rfl

/-- Strict order characterization on `SugiharaThree` via `toNat`. -/
theorem lt_iff_toNat_lt {x y : SugiharaThree} : x < y ↔ toNat x < toNat y := Iff.rfl
@[simp] theorem zero_le (x : SugiharaThree) : .zero ≤ x := by cases x <;> decide
@[simp] theorem le_top_eq (x : SugiharaThree) : x ≤ .top := by cases x <;> decide
@[simp] theorem not_unit_le_zero : ¬ ((.unit : SugiharaThree) ≤ .zero) := by decide
@[simp] theorem not_top_le_zero : ¬ ((.top : SugiharaThree) ≤ .zero) := by decide

/-- In $\mathbf{S}_3$, the top element does not lie below the monoidal unit: $\top \not\le e$. -/
@[simp] theorem not_top_le_unit : ¬ ((.top : SugiharaThree) ≤ .unit) := by decide
@[simp] theorem zero_lt_unit : (.zero : SugiharaThree) < .unit := by decide
@[simp] theorem zero_lt_top : (.zero : SugiharaThree) < .top := by decide
@[simp] theorem unit_lt_top : (.unit : SugiharaThree) < .top := by decide
@[simp] theorem not_lt_zero (x : SugiharaThree) : ¬ (x < .zero) := by cases x <;> decide
@[simp] theorem not_top_lt (x : SugiharaThree) : ¬ ((.top : SugiharaThree) < x) := by
  cases x <;> decide
@[grind =] theorem zero_inf (x : SugiharaThree) : .zero ⊓ x = .zero := by cases x <;> rfl
@[grind =] theorem inf_zero (x : SugiharaThree) : x ⊓ .zero = .zero := by cases x <;> rfl
@[grind =] theorem top_inf (x : SugiharaThree) : .top ⊓ x = x := rfl
@[grind =] theorem inf_top (x : SugiharaThree) : x ⊓ .top = x := by cases x <;> rfl
@[grind =] theorem unit_inf_unit : (.unit : SugiharaThree) ⊓ .unit = .unit := rfl
@[grind =] theorem zero_sup (x : SugiharaThree) : .zero ⊔ x = x := rfl
@[grind =] theorem sup_zero (x : SugiharaThree) : x ⊔ .zero = x := by cases x <;> rfl
@[grind =] theorem top_sup (x : SugiharaThree) : .top ⊔ x = .top := by cases x <;> rfl
@[grind =] theorem sup_top (x : SugiharaThree) : x ⊔ .top = .top := by cases x <;> rfl
@[grind =] theorem unit_sup_unit : (.unit : SugiharaThree) ⊔ .unit = .unit := rfl
@[simp, grind =] theorem zero_mul (x : SugiharaThree) : .zero * x = .zero := rfl
@[simp, grind =] theorem mul_zero (x : SugiharaThree) : x * .zero = .zero := by cases x <;> rfl
@[simp, grind =] theorem unit_mul (x : SugiharaThree) : .unit * x = x := by cases x <;> rfl
@[simp, grind =] theorem mul_unit (x : SugiharaThree) : x * .unit = x := by cases x <;> rfl

/-- Idempotent product of the top element $\top \cdot \top = \top$ in $\mathbf{S}_3$. -/
@[simp, grind =] theorem top_mul_top : (.top : SugiharaThree) * .top = .top := rfl

/-- Every element of `SugiharaThree` is multiplicatively idempotent. -/
@[grind =] theorem mul_idem (x : SugiharaThree) : x * x = x := by cases x <;> rfl
@[simp, grind =] theorem zero_himp (y : SugiharaThree) : .zero ⇨ y = .top := rfl
@[simp, grind =] theorem unit_himp (y : SugiharaThree) : .unit ⇨ y = y := rfl
@[simp, grind =] theorem top_himp_zero : (.top : SugiharaThree) ⇨ .zero = .zero := rfl
@[simp, grind =] theorem top_himp_unit : (.top : SugiharaThree) ⇨ .unit = .zero := rfl
@[simp, grind =] theorem top_himp_top : (.top : SugiharaThree) ⇨ .top = .top := rfl
@[grind =] theorem zero_himp_unit : (.zero : SugiharaThree) ⇨ .unit = .top := rfl
@[grind =] theorem unit_himp_unit : (.unit : SugiharaThree) ⇨ .unit = .unit := rfl
@[grind =] theorem himp_top (x : SugiharaThree) : x ⇨ .top = .top := by cases x <;> rfl

/-- Odd involution law `(x ⇨ unit) ⇨ unit = x` on the three-element Sugihara monoid
$\mathbf{S}_3$. -/
@[simp, grind =] theorem himp_unit_himp_unit (x : SugiharaThree) : (x ⇨ .unit) ⇨ .unit = x := by
  cases x <;> rfl

/-- Odd involution law `(x ⇨ 1) ⇨ 1 = x` stated with the monoidal identity `1` on
`SugiharaThree`. -/
theorem himp_one_himp_one (x : SugiharaThree) : (x ⇨ 1) ⇨ 1 = x := himp_unit_himp_unit x

/-- The three-element Sugihara monoid `SugiharaThree` is commutative (`∀ x y, x * y = y * x`). -/
theorem isComm : IsComm SugiharaThree := mul_comm

/-- The three-element Sugihara monoid `SugiharaThree` is not integral, since $\top \not\le e$. -/
theorem not_isIntegral : ¬ IsIntegral SugiharaThree :=
  fun h ↦ not_top_le_unit (h .top)

/-- In $\mathbf{S}_3$, `(unit ⇨ ⊥) ⇨ ⊥` evaluates to `top`. -/
theorem unit_himp_bot_himp_bot : ((.unit : SugiharaThree) ⇨ ⊥) ⇨ ⊥ = .top := rfl

/-- Non-involutivity of `x ↦ x ⇨ ⊥` on $\mathbf{S}_3$: `(unit ⇨ ⊥) ⇨ ⊥ ≠ unit`. -/
theorem unit_himp_bot_himp_bot_ne_unit : ((.unit : SugiharaThree) ⇨ ⊥) ⇨ ⊥ ≠ .unit := by decide

/-- Bottom-negation `x ↦ x ⇨ ⊥` is not involutive on `SugiharaThree`. -/
theorem not_forall_himp_bot_himp_bot : ¬ ∀ x : SugiharaThree, (x ⇨ ⊥) ⇨ ⊥ = x :=
  fun h ↦ unit_himp_bot_himp_bot_ne_unit (h .unit)

end SugiharaThree

end Papers.arxiv_2107_14198
