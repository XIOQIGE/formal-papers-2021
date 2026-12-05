module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Dylan Tailor, Siamak F. Shahandashti, "On the efficiency of a general attack against the MOBS
   cryptosystem", arXiv:2111.05806, https://arxiv.org/abs/2111.05806. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.PNat.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Semidirect Product Key Exchange and the Telescoping Equality

This module formalizes the general semigroup/monoid semidirect product, holomorph, non-commutative
shift key exchange protocol, telescoping equality, left principal semigroup ideal, regularity,
and exponent-stabilization properties from Sections 1–3 and 5 of Battarbee, Kahrobaei, Tailor,
and Shahandashti (`arXiv:2111.05806`).

## Main definitions

- `SemidirectSemigroup`: the semidirect product `S ⋊_θ H` of semigroups `S` and `H` for a
  right-acting homomorphism `θ : H →ₙ* (MulAut S)ᵐᵒᵖ`, with multiplication
  `(g, h) * (g', h') = (θ(h')(g) * g', h * h')` (`main.tex:39-40`).
- `Holomorph`: the holomorph `S ⋊ Aut(S)` with diagrammatic automorphism composition
  `(g, φ) * (g', φ') = (φ'(g) * g', φ.trans φ')` (`main.tex:41-42`).
- `revProdPos` and `revProd`: reverse iterated products `h^{x-1}(M) * ... * h(M) * M`
  (`main.tex:49, 60`).
- `leftEqSolutions`, `telescopingSolutions`, `leftPrincipalIdeal`, `IsRegular`: solution sets
  for `Y * A = B`, the telescoping equation `Y * A = h(A) * M`, the left principal semigroup
  ideal `{Y * A | Y ∈ S}`, and regularity (`main.tex:85, 265`).

## Main results

- `Holomorph.equivSemidirect`: isomorphism between `Holomorph S` and
  `SemidirectSemigroup S (MulAut S)ᵐᵒᵖ (MulHom.id _)` (`main.tex:41`).
- `revProdPos_key_agreement` and `revProd_key_agreement`: shared-key agreement
  `h^x(B) * A = h^y(A) * B` (`main.tex:60-67`).
- `telescoping_equality_semigroup` and `telescoping_equality`: the telescoping equality
  `h(A) * M = h^x(M) * A` (`main.tex:77`).
- `card_telescopingSolutions_mono` and `exists_card_telescopingSolutions_eventually_const`:
  monotonicity and eventual exponent-independence of telescoping solution counts on finite
  monoids (`main.tex:206, 212-230`).
- `card_leftPrincipalIdeal_revProd_antitone` and `exists_card_leftPrincipalIdeal_eventually_const`:
  antitonicity and eventual exponent-independence of left principal ideal sizes (`main.tex:262`).
- `sum_card_leftEqSolutions_leftPrincipalIdeal`: fiber-sum identity explaining the inverse
  relation between ideal size and average solution count (`main.tex:208, 262`).
-/

public section

namespace Papers.arxiv_2111_05806

universe u v

/-! ### Semigroup semidirect product and holomorph (Section 1, `main.tex:39-42`) -/

/-- The semidirect product `S ⋊_θ H` of semigroups `S` and `H` with respect to a homomorphism
`θ : H →ₙ* (MulAut S)ᵐᵒᵖ` (equivalently, a right action of `H` on `S` by automorphisms under
diagrammatic composition), equipped with multiplication
`(g, h) * (g', h') = (θ(h')(g) * g', h * h')` (`main.tex:39-40`). -/
@[ext]
structure SemidirectSemigroup (S : Type u) (H : Type v) [Semigroup S] [Semigroup H]
    (θ : H →ₙ* (MulAut S)ᵐᵒᵖ) where
  /-- The `S`-component of the pair. -/
  left : S
  /-- The `H`-component of the pair. -/
  right : H
  deriving DecidableEq

namespace SemidirectSemigroup

variable {S : Type u} {H : Type v} [Semigroup S] [Semigroup H] {θ : H →ₙ* (MulAut S)ᵐᵒᵖ}

instance : Mul (SemidirectSemigroup S H θ) where
  mul a b := ⟨(MulOpposite.unop (θ b.right)) a.left * b.left, a.right * b.right⟩

/-- First component of a product in `SemidirectSemigroup`. -/
@[simp]
theorem mul_left (a b : SemidirectSemigroup S H θ) :
    (a * b).left = (MulOpposite.unop (θ b.right)) a.left * b.left := by
  rfl

/-- Second component of a product in `SemidirectSemigroup`. -/
@[simp]
theorem mul_right (a b : SemidirectSemigroup S H θ) :
    (a * b).right = a.right * b.right := by
  rfl

instance : Semigroup (SemidirectSemigroup S H θ) where
  mul_assoc a b c := by
    apply SemidirectSemigroup.ext
    · simp only [mul_left, mul_right, map_mul, MulOpposite.unop_mul, MulAut.mul_apply, mul_assoc]
    · simp only [mul_right, mul_assoc]

end SemidirectSemigroup

/-- The holomorph `S ⋊ Aut(S)` of a multiplicative magma/semigroup/monoid `S`, with multiplication
`(g, φ) * (g', φ') = (φ'(g) * g', φ.trans φ')`, where `φ.trans φ'` is diagrammatic composition
`x ↦ φ'(φ(x))` (`main.tex:41-42`). -/
@[ext]
structure Holomorph (S : Type u) [Mul S] where
  /-- The underlying element of `S`. -/
  val : S
  /-- The automorphism component in `MulAut S`. -/
  aut : MulAut S

namespace Holomorph

section Mul

variable {S : Type u} [Mul S]

instance : Mul (Holomorph S) where
  mul a b := ⟨b.aut a.val * b.val, a.aut.trans b.aut⟩

/-- Value component of a product in `Holomorph S`. -/
@[simp]
theorem mul_val (a b : Holomorph S) : (a * b).val = b.aut a.val * b.val := by
  rfl

/-- Automorphism component of a product in `Holomorph S`. -/
@[simp]
theorem mul_aut (a b : Holomorph S) : (a * b).aut = a.aut.trans b.aut := by
  rfl

end Mul

section Semigroup

variable {S : Type u} [Semigroup S]

instance : Semigroup (Holomorph S) where
  mul_assoc a b c := by
    apply Holomorph.ext
    · simp only [mul_val, mul_aut, map_mul, MulEquiv.trans_apply, mul_assoc]
    · rfl

end Semigroup

section SemigroupEquiv

variable (S : Type u) [Semigroup S]

/-- The holomorph `Holomorph S` is isomorphic to the semidirect product
`SemidirectSemigroup S (MulAut S)ᵐᵒᵖ (MulHom.id _)` (`main.tex:41`). -/
def equivSemidirect :
    Holomorph S ≃* SemidirectSemigroup S (MulAut S)ᵐᵒᵖ (MulHom.id _) where
  toFun x := ⟨x.val, MulOpposite.op x.aut⟩
  invFun y := ⟨y.left, MulOpposite.unop y.right⟩
  left_inv x := by cases x; rfl
  right_inv y := by cases y; rfl
  map_mul' a b := by
    apply SemidirectSemigroup.ext
    · rfl
    · simp only [mul_aut, SemidirectSemigroup.mul_right]
      rfl

end SemigroupEquiv

section SemigroupEquivLemmas

variable {S : Type u} [Semigroup S]

/-- Applying `equivSemidirect` preserves the `S`-component. -/
@[simp]
theorem equivSemidirect_left (x : Holomorph S) :
    (equivSemidirect S x).left = x.val := by
  rfl

/-- Applying `equivSemidirect` sends the automorphism component to its `MulOpposite`. -/
@[simp]
theorem equivSemidirect_right (x : Holomorph S) :
    (equivSemidirect S x).right = MulOpposite.op x.aut := by
  rfl

end SemigroupEquivLemmas

section Monoid

variable {S : Type u} [Monoid S]

instance : One (Holomorph S) where
  one := ⟨1, 1⟩

/-- Value component of `1` in `Holomorph S`. -/
@[simp]
theorem one_val : (1 : Holomorph S).val = 1 := by
  rfl

/-- Automorphism component of `1` in `Holomorph S`. -/
@[simp]
theorem one_aut : (1 : Holomorph S).aut = 1 := by
  rfl

instance : Monoid (Holomorph S) where
  one_mul a := by
    apply Holomorph.ext
    · simp only [mul_val, one_val, map_one, one_mul]
    · ext x
      simp only [mul_aut, one_aut, MulEquiv.trans_apply, MulAut.one_apply]
  mul_one a := by
    apply Holomorph.ext
    · simp only [mul_val, one_val, one_aut, MulAut.one_apply, mul_one]
    · ext x
      simp only [mul_aut, one_aut, MulEquiv.trans_apply, MulAut.one_apply]

/-- Automorphism component of a natural power in `Holomorph S`. -/
@[simp]
theorem pow_aut (x : Holomorph S) (n : ℕ) : (x ^ n).aut = x.aut ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, mul_aut, ih]
    ext s
    simp only [MulEquiv.trans_apply, pow_succ', MulAut.mul_apply]

end Monoid

end Holomorph

/-! ### Reverse iterated products, protocol correctness, and telescoping equality (Sections 2–3) -/

/-- Helper recursion for positive-step reverse iterated products in a semigroup:
`revProdStep M h n = h^n(M) * h^{n-1}(M) * ... * h(M) * M`. -/
def revProdStep {S : Type u} [Semigroup S] (M : S) (h : MulAut S) : ℕ → S
  | 0 => M
  | n + 1 => h (revProdStep M h n) * M

/-- Base case `n = 0` of `revProdStep`. -/
@[simp]
theorem revProdStep_zero {S : Type u} [Semigroup S] (M : S) (h : MulAut S) :
    revProdStep M h 0 = M := by
  rfl

/-- Step equation of `revProdStep`. -/
@[simp]
theorem revProdStep_succ {S : Type u} [Semigroup S] (M : S) (h : MulAut S) (n : ℕ) :
    revProdStep M h (n + 1) = h (revProdStep M h n) * M := by
  rfl

/-- Left-factorization of `revProdStep`:
`revProdStep M h (n + 1) = h^{n + 1}(M) * revProdStep M h n`. -/
theorem revProdStep_succ_left {S : Type u} [Semigroup S] (M : S) (h : MulAut S) (n : ℕ) :
    revProdStep M h (n + 1) = (h ^ (n + 1)) M * revProdStep M h n := by
  induction n with
  | zero =>
    simp only [revProdStep_succ, revProdStep_zero, zero_add, pow_one]
  | succ n ih =>
    rw [revProdStep_succ, ih, map_mul, mul_assoc, ← revProdStep_succ]
    congr 1
    rw [pow_succ' h (n + 1), MulAut.mul_apply]

/-- Splitting identity for `revProdStep`:
`revProdStep M h (a + b + 1) = h^{a + 1}(revProdStep M h b) * revProdStep M h a`. -/
theorem revProdStep_add_succ {S : Type u} [Semigroup S] (M : S) (h : MulAut S) (a b : ℕ) :
    revProdStep M h (a + b + 1) = (h ^ (a + 1)) (revProdStep M h b) * revProdStep M h a := by
  induction b with
  | zero =>
    simp only [add_zero, revProdStep_zero]
    exact revProdStep_succ_left M h a
  | succ b ih =>
    have hidx : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
    rw [hidx, revProdStep_succ_left, ih, ← mul_assoc, revProdStep_succ_left, map_mul]
    have hpow : (h ^ (a + b + 1 + 1)) M = (h ^ (a + 1)) ((h ^ (b + 1)) M) := by
      have hexp : a + b + 1 + 1 = (a + 1) + (b + 1) := by omega
      rw [hexp, pow_add, MulAut.mul_apply]
    rw [hpow]

/-- Positive-exponent reverse iterated product `∏_{i=0}^{x-1} h^i(M) = h^{x-1}(M) * ... * M`
in an arbitrary semigroup `S` (`main.tex:49, 60`). -/
def revProdPos {S : Type u} [Semigroup S] (M : S) (h : MulAut S) (x : ℕ+) : S :=
  revProdStep M h (x.val - 1)

/-- `revProdPos` at exponent `1` equals `M`. -/
@[simp]
theorem revProdPos_one {S : Type u} [Semigroup S] (M : S) (h : MulAut S) :
    revProdPos M h 1 = M := by
  rfl

/-- Right-recursive equation for `revProdPos`:
`revProdPos M h (x + 1) = h (revProdPos M h x) * M`. -/
theorem revProdPos_succ {S : Type u} [Semigroup S] (M : S) (h : MulAut S) (x : ℕ+) :
    revProdPos M h (x + 1) = h (revProdPos M h x) * M := by
  unfold revProdPos
  have hx : 1 ≤ x.val := x.pos
  have hsub : (x + 1).val - 1 = (x.val - 1) + 1 := by
    change x.val + 1 - 1 = x.val - 1 + 1
    omega
  rw [hsub, revProdStep_succ]

/-- Left-recursive equation for `revProdPos`:
`revProdPos M h (x + 1) = h^x(M) * revProdPos M h x`. -/
theorem revProdPos_succ_left {S : Type u} [Semigroup S] (M : S) (h : MulAut S) (x : ℕ+) :
    revProdPos M h (x + 1) = (h ^ (x : ℕ)) M * revProdPos M h x := by
  unfold revProdPos
  have hx : 1 ≤ x.val := x.pos
  have hsub : (x + 1).val - 1 = (x.val - 1) + 1 := by
    change x.val + 1 - 1 = x.val - 1 + 1
    omega
  have hval : (x.val - 1) + 1 = x.val := by omega
  rw [hsub, revProdStep_succ_left, hval]

/-- Product-splitting identity for positive exponents in a semigroup (`main.tex:61-65`):
`revProdPos M h (x + y) = h^x(revProdPos M h y) * revProdPos M h x`. -/
theorem revProdPos_add {S : Type u} [Semigroup S] (M : S) (h : MulAut S) (x y : ℕ+) :
    revProdPos M h (x + y) = (h ^ (x : ℕ)) (revProdPos M h y) * revProdPos M h x := by
  unfold revProdPos
  have hx : 1 ≤ x.val := x.pos
  have hy : 1 ≤ y.val := y.pos
  have hsub : (x + y).val - 1 = (x.val - 1) + (y.val - 1) + 1 := by
    change x.val + y.val - 1 = (x.val - 1) + (y.val - 1) + 1
    omega
  have hx' : (x.val - 1) + 1 = x.val := by omega
  rw [hsub, revProdStep_add_succ, hx']

/-- Semidirect key-exchange agreement in any semigroup (`main.tex:60-67`):
for `A = revProdPos M h x` and `B = revProdPos M h y`, `h^x(B) * A = h^y(A) * B`. -/
theorem revProdPos_key_agreement {S : Type u} [Semigroup S] (M : S) (h : MulAut S) (x y : ℕ+) :
    (h ^ (x : ℕ)) (revProdPos M h y) * revProdPos M h x =
      (h ^ (y : ℕ)) (revProdPos M h x) * revProdPos M h y := by
  rw [← revProdPos_add, ← revProdPos_add, add_comm]

/-- The telescoping equality in an arbitrary semigroup (`main.tex:77`):
for `A = revProdPos M h x`, `h(A) * M = h^x(M) * A`. -/
theorem telescoping_equality_semigroup {S : Type u} [Semigroup S] (M : S) (h : MulAut S) (x : ℕ+) :
    h (revProdPos M h x) * M = (h ^ (x : ℕ)) M * revProdPos M h x := by
  rw [← revProdPos_succ, revProdPos_succ_left]

/-- Reverse iterated product `∏_{i=0}^{x-1} h^i(M) = h^{x-1}(M) * ... * h(M) * M` in a monoid `S`
(with empty product `1` at `x = 0`) (`main.tex:49, 60`). -/
def revProd {S : Type u} [Monoid S] (M : S) (h : MulAut S) : ℕ → S
  | 0 => 1
  | n + 1 => h (revProd M h n) * M

/-- Base case `revProd M h 0 = 1`. -/
@[simp]
theorem revProd_zero {S : Type u} [Monoid S] (M : S) (h : MulAut S) :
    revProd M h 0 = 1 := by
  rfl

/-- Right-recursive equation `revProd M h (n + 1) = h (revProd M h n) * M`. -/
@[simp]
theorem revProd_succ {S : Type u} [Monoid S] (M : S) (h : MulAut S) (n : ℕ) :
    revProd M h (n + 1) = h (revProd M h n) * M := by
  rfl

/-- `revProd M h 1 = M`. -/
theorem revProd_one {S : Type u} [Monoid S] (M : S) (h : MulAut S) :
    revProd M h 1 = M := by
  simp only [revProd_succ, revProd_zero, map_one, one_mul]

/-- Agreement of `revProd` with `revProdPos` on positive exponents. -/
theorem revProd_eq_revProdPos {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ+) :
    revProd M h x = revProdPos M h x := by
  obtain ⟨n, hn⟩ := x
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    induction k with
    | zero =>
      simp only [PNat.mk_coe, revProd_succ, revProd_zero, map_one, one_mul]
      exact (revProdPos_one M h).symm
    | succ k ih =>
      have hpos : 0 < k + 1 := Nat.succ_pos k
      have h1 : revProdPos M h ⟨k + 1 + 1, hn⟩ = h (revProdPos M h ⟨k + 1, hpos⟩) * M :=
        revProdPos_succ M h ⟨k + 1, hpos⟩
      rw [h1, ← ih hpos]
      rfl

/-- Value component of a power `(M, h)^x` in `Holomorph S` equals `revProd M h x`
(`main.tex:54, 60`). -/
@[simp]
theorem holomorph_pow_val {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ) :
    ((⟨M, h⟩ : Holomorph S) ^ x).val = revProd M h x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    rw [pow_succ, Holomorph.mul_val, ih, revProd_succ]

/-- Exact holomorph power identity `(M, h)^x = (revProd M h x, h^x)` (`main.tex:54, 60`). -/
theorem holomorph_pow {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ) :
    (⟨M, h⟩ : Holomorph S) ^ x = ⟨revProd M h x, h ^ x⟩ := by
  apply Holomorph.ext
  · exact holomorph_pow_val M h x
  · exact Holomorph.pow_aut ⟨M, h⟩ x

/-- Explicit reverse-list product formula `revProd M h x = h^{x-1}(M) * ... * h^0(M)`
(`main.tex:49, 60`). -/
theorem revProd_eq_list_prod {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ) :
    revProd M h x = ((List.range x).reverse.map fun i ↦ (h ^ i) M).prod := by
  induction x with
  | zero => simp only [revProd_zero, List.range_zero, List.reverse_nil, List.map_nil, List.prod_nil]
  | succ x ih =>
    have hcons : ((List.range (x + 1)).reverse.map fun i ↦ (h ^ i) M) =
        (h ^ x) M :: ((List.range x).reverse.map fun i ↦ (h ^ i) M) := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons]
    rw [hcons, List.prod_cons, ← ih]
    have hpow : (⟨M, h⟩ : Holomorph S) ^ (x + 1) = ⟨M, h⟩ * (⟨M, h⟩ : Holomorph S) ^ x :=
      pow_succ' _ x
    have hval := congrArg Holomorph.val hpow
    simp only [holomorph_pow_val, Holomorph.mul_val, Holomorph.pow_aut] at hval
    exact hval

/-- Left-recursive equation `revProd M h (x + 1) = h^x(M) * revProd M h x`. -/
theorem revProd_succ_left {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ) :
    revProd M h (x + 1) = (h ^ x) M * revProd M h x := by
  have hpow : (⟨M, h⟩ : Holomorph S) ^ (x + 1) = ⟨M, h⟩ * (⟨M, h⟩ : Holomorph S) ^ x :=
    pow_succ' _ x
  have hval := congrArg Holomorph.val hpow
  simp only [holomorph_pow_val, Holomorph.mul_val, Holomorph.pow_aut] at hval
  exact hval

/-- Splitting identity for `revProd` (`main.tex:61-65`):
`revProd M h (x + y) = h^x(revProd M h y) * revProd M h x`. -/
theorem revProd_add {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x y : ℕ) :
    revProd M h (x + y) = (h ^ x) (revProd M h y) * revProd M h x := by
  have hpow : (⟨M, h⟩ : Holomorph S) ^ (x + y) =
      (⟨M, h⟩ : Holomorph S) ^ y * (⟨M, h⟩ : Holomorph S) ^ x := by
    rw [add_comm, pow_add]
  have hval := congrArg Holomorph.val hpow
  simp only [holomorph_pow_val, Holomorph.mul_val, Holomorph.pow_aut] at hval
  exact hval

/-- First-component key computation `(B, ψ) * (M, h)^x = (h^x(B) * A, ...)` does not depend on
the unknown automorphism `ψ` (`main.tex:56`). -/
theorem holomorph_key_step_val {S : Type u} [Monoid S] (M B : S) (h ψ : MulAut S) (x : ℕ) :
    ((⟨B, ψ⟩ : Holomorph S) * (⟨M, h⟩ : Holomorph S) ^ x).val = (h ^ x) B * revProd M h x := by
  simp only [Holomorph.mul_val, Holomorph.pow_aut, holomorph_pow_val]

/-- Semidirect key-exchange agreement in any monoid (`main.tex:60-67`):
Alice's key `K_A = h^x(B) * A` equals Bob's key `K_B = h^y(A) * B`. -/
theorem revProd_key_agreement {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x y : ℕ) :
    (h ^ x) (revProd M h y) * revProd M h x = (h ^ y) (revProd M h x) * revProd M h y := by
  rw [← revProd_add, ← revProd_add, add_comm]

/-- The telescoping equality in any monoid (`main.tex:77`):
for `A = revProd M h x`, `h(A) * M = h^x(M) * A`. -/
theorem telescoping_equality {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ) :
    h (revProd M h x) * M = (h ^ x) M * revProd M h x := by
  rw [← revProd_succ, revProd_succ_left]

/-! ### Solution sets, left principal ideals, regularity, and stabilization (Sections 3, 5) -/

/-- The solution set `{Y ∈ S | Y * A = B}` to a left-multiplication equation `Y * A = B`. -/
def leftEqSolutions {S : Type u} [Mul S] (A B : S) : Set S :=
  {Y : S | Y * A = B}

/-- Membership characterization for `leftEqSolutions`. -/
@[simp]
theorem mem_leftEqSolutions {S : Type u} [Mul S] {A B Y : S} :
    Y ∈ leftEqSolutions A B ↔ Y * A = B := by
  rfl

/-- The set of admissible solutions `{Y ∈ S | Y * A = h(A) * M}` to the telescoping equality
for public parameters `(M, h)` and private exponent `x` (`main.tex:85`). -/
def telescopingSolutions {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ) : Set S :=
  leftEqSolutions (revProd M h x) (h (revProd M h x) * M)

/-- Membership characterization for `telescopingSolutions`. -/
@[simp]
theorem mem_telescopingSolutions {S : Type u} [Monoid S] {M : S} {h : MulAut S} {x : ℕ} {Y : S} :
    Y ∈ telescopingSolutions M h x ↔ Y * revProd M h x = h (revProd M h x) * M := by
  rfl

/-- The true secret value `Y = h^x(M)` is always an admissible solution to the telescoping
equality (`main.tex:85`). -/
theorem pow_mem_telescopingSolutions {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ) :
    (h ^ x) M ∈ telescopingSolutions M h x :=
  (telescoping_equality M h x).symm

/-- The telescoping solution set is always nonempty (`main.tex:85`). -/
theorem telescopingSolutions_nonempty {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ) :
    (telescopingSolutions M h x).Nonempty :=
  ⟨(h ^ x) M, pow_mem_telescopingSolutions M h x⟩

/-- The left principal semigroup ideal `{Y * A | Y ∈ S}` generated by `A` (`main.tex:85, 170`). -/
def leftPrincipalIdeal {S : Type u} [Mul S] (A : S) : Set S :=
  Set.range (fun Y : S ↦ Y * A)

/-- Membership characterization for `leftPrincipalIdeal`. -/
theorem mem_leftPrincipalIdeal_iff {S : Type u} [Mul S] {A B : S} :
    B ∈ leftPrincipalIdeal A ↔ ∃ Y : S, Y * A = B := by
  rfl

/-- `h(A) * M` always lies in the left principal ideal generated by `A`. -/
theorem telescoping_rhs_mem_leftPrincipalIdeal {S : Type u} [Monoid S] (M : S) (h : MulAut S)
    (x : ℕ) :
    h (revProd M h x) * M ∈ leftPrincipalIdeal (revProd M h x) :=
  ⟨(h ^ x) M, pow_mem_telescopingSolutions M h x⟩

/-- Regularity of `(M, h, x)` (`main.tex:265`): the number of `Y` satisfying `Y * A = h(A) * M`
equals the number of `Y` satisfying `Y * (h(A) * M) = A`. -/
def IsRegular {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ) : Prop :=
  Nat.card (telescopingSolutions M h x) =
    Nat.card (leftEqSolutions (h (revProd M h x) * M) (revProd M h x))

/-- Characterization of `IsRegular`. -/
theorem isRegular_iff {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ) :
    IsRegular M h x ↔
      Nat.card (telescopingSolutions M h x) =
        Nat.card (leftEqSolutions (h (revProd M h x) * M) (revProd M h x)) := by
  rfl

/-- Applying `h` maps every solution at exponent `x` to a solution at exponent `x + 1`:
if `Y * A_x = h(A_x) * M`, then `h(Y) * A_{x+1} = h(A_{x+1}) * M`. -/
theorem map_mem_telescopingSolutions_succ {S : Type u} [Monoid S] {M : S} {h : MulAut S} {x : ℕ}
    {Y : S} (hY : Y ∈ telescopingSolutions M h x) :
    h Y ∈ telescopingSolutions M h (x + 1) := by
  rw [mem_telescopingSolutions] at hY ⊢
  rw [revProd_succ, ← mul_assoc, ← map_mul, hY]

/-- The image of `telescopingSolutions M h x` under `h` is contained in
`telescopingSolutions M h (x + 1)`. -/
theorem image_telescopingSolutions_subset_succ {S : Type u} [Monoid S] (M : S) (h : MulAut S)
    (x : ℕ) :
    h '' telescopingSolutions M h x ⊆ telescopingSolutions M h (x + 1) := by
  rintro _ ⟨Y, hY, rfl⟩
  exact map_mem_telescopingSolutions_succ hY

/-- On any finite monoid, the number of telescoping solutions is positive. -/
theorem card_telescopingSolutions_pos {S : Type u} [Monoid S] [Finite S] (M : S) (h : MulAut S)
    (x : ℕ) :
    0 < Nat.card (telescopingSolutions M h x) := by
  have hne : Nonempty (telescopingSolutions M h x) :=
    (telescopingSolutions_nonempty M h x).to_subtype
  exact Nat.card_pos

/-- On any finite monoid, the number of telescoping solutions is non-decreasing in the exponent
`x` (`main.tex:206, 212-230`). -/
theorem card_telescopingSolutions_le_succ {S : Type u} [Monoid S] [Finite S] (M : S) (h : MulAut S)
    (x : ℕ) :
    Nat.card (telescopingSolutions M h x) ≤ Nat.card (telescopingSolutions M h (x + 1)) := by
  have himg : Nat.card (telescopingSolutions M h x) =
      Nat.card (h '' telescopingSolutions M h x : Set S) :=
    (Nat.card_image_of_injective h.injective (telescopingSolutions M h x)).symm
  rw [himg, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  exact Set.ncard_le_ncard (image_telescopingSolutions_subset_succ M h x) (Set.toFinite _)

/-- Monotonicity of telescoping solution counts in the exponent `x` on any finite monoid. -/
theorem card_telescopingSolutions_mono {S : Type u} [Monoid S] [Finite S] (M : S) (h : MulAut S) :
    Monotone (fun x : ℕ ↦ Nat.card (telescopingSolutions M h x)) :=
  monotone_nat_of_le_succ (card_telescopingSolutions_le_succ M h)

/-- On any finite monoid, the number of telescoping solutions is bounded above by `Nat.card S`. -/
theorem card_telescopingSolutions_le_card {S : Type u} [Monoid S] [Finite S] (M : S) (h : MulAut S)
    (x : ℕ) :
    Nat.card (telescopingSolutions M h x) ≤ Nat.card S := by
  rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- Helper: any bounded monotone `ℕ → ℕ` sequence is eventually constant. -/
private theorem exists_eventually_const_of_monotone_bdd {f : ℕ → ℕ} (hmono : Monotone f)
    {B : ℕ} (hbdd : ∀ n, f n ≤ B) :
    ∃ n₀, ∀ n ≥ n₀, f n = f n₀ := by
  classical
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  have hfin : (Set.range f).Finite := by
    refine Set.Finite.subset (Set.finite_le_nat B) ?_
    rintro _ ⟨n, rfl⟩
    exact hbdd n
  obtain ⟨m, hm_mem, hm_max⟩ := Set.Finite.exists_maximal hfin hne
  obtain ⟨n₀, rfl⟩ := hm_mem
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hle : f n₀ ≤ f n := hmono hn
  have hge : f n ≤ f n₀ := by
    by_contra hlt
    have hstrict : f n₀ < f n := Nat.lt_of_not_ge hlt
    exact (hm_max ⟨n, rfl⟩ hle).not_gt hstrict
  exact le_antisymm hge hle

/-- Helper: any antitone `ℕ → ℕ` sequence is eventually constant. -/
private theorem exists_eventually_const_of_antitone {f : ℕ → ℕ} (hanti : Antitone f) :
    ∃ n₀, ∀ n ≥ n₀, f n = f n₀ := by
  classical
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  let m := WellFounded.min Nat.lt_wfRel.wf (Set.range f) hne
  have hm_mem : m ∈ Set.range f := WellFounded.min_mem Nat.lt_wfRel.wf (Set.range f) hne
  obtain ⟨n₀, hn₀⟩ := hm_mem
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hle : f n ≤ f n₀ := hanti hn
  have hnotlt : ¬ f n < m :=
    WellFounded.not_lt_min Nat.lt_wfRel.wf (Set.range f) ⟨n, rfl⟩
  have hge : f n₀ ≤ f n := by
    rw [hn₀]
    exact Nat.le_of_not_lt hnotlt
  exact le_antisymm hle hge

/-- Eventual exponent-independence of telescoping solution counts (`main.tex:206, 212-230`):
on any finite monoid `S`, for fixed `(M, h)` there exists a threshold `x₀` such that the number
of solutions to `Y * A_x = h(A_x) * M` is constant for all `x ≥ x₀`. -/
theorem exists_card_telescopingSolutions_eventually_const {S : Type u} [Monoid S] [Finite S]
    (M : S) (h : MulAut S) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀,
      Nat.card (telescopingSolutions M h x) = Nat.card (telescopingSolutions M h x₀) :=
  exists_eventually_const_of_monotone_bdd
    (card_telescopingSolutions_mono M h)
    (card_telescopingSolutions_le_card M h)

/-- Once the solution count stabilizes between `x` and `x + 1`, the automorphism `h` maps
`telescopingSolutions M h x` bijectively onto `telescopingSolutions M h (x + 1)`. -/
theorem image_telescopingSolutions_eq_succ_of_card_eq {S : Type u} [Monoid S] [Finite S]
    {M : S} {h : MulAut S} {x : ℕ}
    (hcard : Nat.card (telescopingSolutions M h (x + 1)) =
      Nat.card (telescopingSolutions M h x)) :
    h '' telescopingSolutions M h x = telescopingSolutions M h (x + 1) := by
  have hsub := image_telescopingSolutions_subset_succ M h x
  have hfin : (telescopingSolutions M h (x + 1)).Finite := Set.toFinite _
  have hncard : (h '' telescopingSolutions M h x).ncard =
      (telescopingSolutions M h (x + 1)).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_image_of_injective h.injective, hcard]
  exact Set.eq_of_subset_of_ncard_le hsub hncard.ge hfin

/-- The left principal ideal at step `x + 1` is the image of `h '' leftPrincipalIdeal A_x`
under right multiplication by `M`. -/
theorem leftPrincipalIdeal_revProd_succ {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ) :
    leftPrincipalIdeal (revProd M h (x + 1)) =
      (fun Z ↦ Z * M) '' (h '' leftPrincipalIdeal (revProd M h x)) := by
  ext B
  constructor
  · rintro ⟨Y, rfl⟩
    refine ⟨h (h.symm Y * revProd M h x), ⟨h.symm Y * revProd M h x, ⟨h.symm Y, rfl⟩, rfl⟩, ?_⟩
    simp only [map_mul, MulEquiv.apply_symm_apply, revProd_succ, mul_assoc]
  · rintro ⟨_, ⟨_, ⟨Y, rfl⟩, rfl⟩, rfl⟩
    exact ⟨h Y, by simp only [revProd_succ, map_mul, mul_assoc]⟩

/-- On any finite monoid, the size of the left principal ideal `S * A_x` is non-increasing in
`x` (`main.tex:262`). -/
theorem card_leftPrincipalIdeal_revProd_succ_le {S : Type u} [Monoid S] [Finite S] (M : S)
    (h : MulAut S) (x : ℕ) :
    Nat.card (leftPrincipalIdeal (revProd M h (x + 1))) ≤
      Nat.card (leftPrincipalIdeal (revProd M h x)) := by
  rw [leftPrincipalIdeal_revProd_succ]
  calc
    Nat.card ((fun Z ↦ Z * M) '' (h '' leftPrincipalIdeal (revProd M h x)) : Set S)
        ≤ Nat.card (h '' leftPrincipalIdeal (revProd M h x) : Set S) :=
      Nat.card_image_le (Set.toFinite _)
    _ = Nat.card (leftPrincipalIdeal (revProd M h x)) :=
      Nat.card_image_of_injective h.injective _

/-- Antitonicity of left principal ideal sizes `|S * A_x|` in the exponent `x` (`main.tex:262`). -/
theorem card_leftPrincipalIdeal_revProd_antitone {S : Type u} [Monoid S] [Finite S] (M : S)
    (h : MulAut S) :
    Antitone (fun x : ℕ ↦ Nat.card (leftPrincipalIdeal (revProd M h x))) :=
  antitone_nat_of_succ_le (card_leftPrincipalIdeal_revProd_succ_le M h)

/-- Eventual exponent-independence of left principal ideal sizes (`main.tex:262`):
on any finite monoid, `|S * A_x|` stabilizes for all sufficiently large `x`. -/
theorem exists_card_leftPrincipalIdeal_eventually_const {S : Type u} [Monoid S] [Finite S]
    (M : S) (h : MulAut S) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀,
      Nat.card (leftPrincipalIdeal (revProd M h x)) =
        Nat.card (leftPrincipalIdeal (revProd M h x₀)) :=
  exists_eventually_const_of_antitone (card_leftPrincipalIdeal_revProd_antitone M h)

/-- Fiber-sum identity for left multiplication (`main.tex:208, 262`):
the sum of solution counts `|{Y ∈ S | Y * A = B}|` over all `B` in the left principal ideal
`S * A` equals `|S|`. Hence the average solution count over `S * A` is `|S| / |S * A|`. -/
theorem sum_card_leftEqSolutions_leftPrincipalIdeal {S : Type u} [Mul S] [Fintype S]
    [DecidableEq S] (A : S) :
    ∑ B ∈ Finset.univ.image (fun Y : S ↦ Y * A),
        (Finset.univ.filter (fun Y : S ↦ Y * A = B)).card =
      Fintype.card S := by
  simpa only [Finset.card_univ] using
    (Finset.card_eq_sum_card_image (fun Y : S ↦ Y * A) (Finset.univ : Finset S)).symm

end Papers.arxiv_2111_05806

end
