module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda and Helmut Länger,
"Integration in semirings", arXiv:2110.00245 (v1), https://arxiv.org/abs/2110.00245.
Original paper copyright (c) 2021 Ivan Chajda and Helmut Länger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Algebra.BigOperators.Fin

/-!
# Semiring Derivations, Integrals, and Elementary Properties

This module defines derivations on (not necessarily commutative or cancellative) unital semirings
and the associated notions of `d`-integrals, `d`-integrable elements, and `d`-constants from
Ivan Chajda and Helmut Länger, *Integration in semirings* (arXiv:2110.00245v1).

Unlike derivations on rings, a derivation `d` on a general semiring `S` need not map `1` to `0`
(it need only satisfy `d 1 + d 1 = d 1`, which can be nonzero in idempotent semirings such as
`Ideal ℚ`), whereas `d 0 = 0` always follows from `0 * 0 = 0` and the Leibniz rule.

## Main declarations

- `SemiringDerivation`: bundled derivations `S →+ S` on a semiring `S` satisfying the Leibniz rule
  `d (x * y) = d x * y + x * d y`, equipped with `FunLike`, `AddMonoidHomClass`, coercion to
  `S →+ S`, constructor `SemiringDerivation.ofMapAdd`, and `AddCommMonoid` structure.
- `SemiringDerivation.idealIdDeriv`, `SemiringDerivation.idealIdDeriv_one_ne_zero`: the identity
  map on `Ideal R` as a semiring derivation satisfying `d 1 ≠ 0` when `R` is nontrivial.
- `SemiringDerivation.map_list_ofFn_prod`, `SemiringDerivation.map_pow`,
  `SemiringDerivation.map_pow_eq_natCast_mul`: finite product and commutative power rules for a
  positive number of factors, together with sharpness at `n = 0`
  (`SemiringDerivation.map_list_ofFn_prod_zero_counterexample`).
- `SemiringDerivation.IsIntegral`, `SemiringDerivation.integralSet`,
  `SemiringDerivation.IsIntegrable`, `SemiringDerivation.constSet`,
  `SemiringDerivation.integrableSet`: `d`-integrals, sets of `d`-integrals $I_d(b)$,
  `d`-integrable elements, `d`-constants $\mathrm{Const}_d(S)$, and $\mathrm{Int}_d(S)$.
- `SemiringDerivation.isAddUnit_map`, `SemiringDerivation.map_neg_addUnit`: preservation of
  additive invertibility and additive inverses under a semiring derivation.
- `SemiringDerivation.integralSet_add_subset`, `SemiringDerivation.mul_mem_integralSet`,
  `SemiringDerivation.zero_mem_constSet`, `SemiringDerivation.add_self_of_one_mem_integralSet`,
  `SemiringDerivation.apply_mem_integrableSet`, `SemiringDerivation.mem_integralSet_apply`,
  `SemiringDerivation.image_integralSet_of_mem_integrableSet`,
  `SemiringDerivation.inv_mem_constSet`: basic operational properties of `d`-integral sets and
  `d`-constants, zero-derivation identities, and injectivity/surjectivity characterizations.

## Source correspondence

- Derivation definition and additive monoid structure on $\mathrm{Der}\,\mathbf{S}$
  (`main.tex`, lines 78–81, 214–225): `SemiringDerivation`, `SemiringDerivation.ofMapAdd`,
  `SemiringDerivation.instAddCommMonoid`.
- Lemma 1 (`main.tex`, lines 85–102): `SemiringDerivation.map_list_ofFn_prod`,
  `SemiringDerivation.map_pow`, `SemiringDerivation.map_pow_eq_natCast_mul`.
- `d`-integrals, `d`-constants, `d`-integrable elements, and additive inverses (`main.tex`,
  Definition 2 and remarks, lines 106–110): `SemiringDerivation.IsIntegral`,
  `SemiringDerivation.integralSet`, `SemiringDerivation.IsIntegrable`,
  `SemiringDerivation.constSet`, `SemiringDerivation.integrableSet`,
  `SemiringDerivation.mem_constSet_iff`, `SemiringDerivation.isAddUnit_map`,
  `SemiringDerivation.map_neg_addUnit`.
- Proposition 5 (`main.tex`, lines 228–259):
  `SemiringDerivation.integralSet_add_subset`, `SemiringDerivation.mul_mem_integralSet`,
  `SemiringDerivation.zero_mem_constSet`, `SemiringDerivation.add_self_of_one_mem_integralSet`,
  `SemiringDerivation.apply_mem_integrableSet`, `SemiringDerivation.mem_integralSet_apply`,
  `SemiringDerivation.image_integralSet_of_mem_integrableSet`,
  `SemiringDerivation.inv_mem_constSet`.
- Zero derivation and injectivity/surjectivity remarks (`main.tex`, lines 261–265):
  `SemiringDerivation.zero_integralSet_zero`, `SemiringDerivation.zero_integralSet_of_ne_zero`,
  `SemiringDerivation.zero_constSet`,
  `SemiringDerivation.surjective_iff_forall_integralSet_nonempty`,
  `SemiringDerivation.surjective_iff_forall_isIntegrable`,
  `SemiringDerivation.injective_iff_forall_encard_integralSet_le_one`,
  `SemiringDerivation.injective_iff_forall_integrable_existsUnique`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2110_00245

/-- A derivation on a semiring `S` is an additive monoid homomorphism `d : S →+ S` satisfying the
Leibniz product rule `d (x * y) = d x * y + x * d y`. Note that `d 1 = 0` is not required, since
in a non-cancellative semiring `d 1` need only be additively idempotent. -/
structure SemiringDerivation (S : Type*) [Semiring S] extends S →+ S where
  /-- The Leibniz product rule `d (x * y) = d x * y + x * d y`. -/
  protected leibniz' (x y : S) : toFun (x * y) = toFun x * y + x * toFun y

/-- The underlying additive monoid homomorphism `S →+ S` of a semiring derivation. -/
add_decl_doc SemiringDerivation.toAddMonoidHom

namespace SemiringDerivation

section Basic

variable {S : Type*} [Semiring S]

/-- Coercion of a semiring derivation to a function `S → S`. -/
instance instFunLike : FunLike (SemiringDerivation S) S S where
  coe d := d.toAddMonoidHom
  coe_injective d₁ d₂ h := by
    cases d₁
    cases d₂
    congr
    exact DFunLike.coe_injective h

/-- Every semiring derivation belongs to `AddMonoidHomClass`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (SemiringDerivation S) S S where
  map_add d := d.map_add'
  map_zero d := d.map_zero'

/-- Coercion of a semiring derivation `d` to its underlying additive monoid homomorphism
`S →+ S`. -/
instance instCoeToAddMonoidHom : Coe (SemiringDerivation S) (S →+ S) :=
  ⟨AddMonoidHom.ofClass⟩

/-- Coercing `d : SemiringDerivation S` to `S →+ S` and then to `S → S` agrees with `⇑d`. -/
@[simp]
theorem coe_toAddMonoidHom (d : SemiringDerivation S) : ⇑(d : S →+ S) = d :=
  rfl

/-- Applying `d.toAddMonoidHom` agrees with applying `d`. -/
@[simp]
theorem toAddMonoidHom_apply (d : SemiringDerivation S) (x : S) : d.toAddMonoidHom x = d x :=
  rfl

/-- Evaluation of a `SemiringDerivation` constructed from an `AddMonoidHom` and Leibniz proof. -/
@[simp, grind =]
theorem mk_apply (f : S →+ S) (h : ∀ x y : S, f (x * y) = f x * y + x * f y) (x : S) :
    ({ toAddMonoidHom := f, leibniz' := h } : SemiringDerivation S) x = f x :=
  rfl

/-- Two semiring derivations are equal if they agree on every element of `S`. -/
@[ext]
theorem ext {d₁ d₂ : SemiringDerivation S} (h : ∀ x, d₁ x = d₂ x) : d₁ = d₂ :=
  DFunLike.ext d₁ d₂ h

/-- Every semiring derivation satisfies the Leibniz product rule `d (x * y) = d x * y + x * d y`. -/
@[simp, grind =]
theorem leibniz (d : SemiringDerivation S) (x y : S) : d (x * y) = d x * y + x * d y :=
  d.leibniz' x y

/-- Construct a `SemiringDerivation` from an addition-preserving map `f : S → S` satisfying the
Leibniz product rule; preservation of `0` follows automatically from `0 * 0 = 0`. -/
def ofMapAdd (f : S → S) (h_add : ∀ x y : S, f (x + y) = f x + f y)
    (h_mul : ∀ x y : S, f (x * y) = f x * y + x * f y) : SemiringDerivation S where
  toFun := f
  map_zero' := by
    calc
      f 0 = f (0 * 0) := by rw [mul_zero]
      _ = f 0 * 0 + 0 * f 0 := h_mul 0 0
      _ = 0 := by rw [mul_zero, zero_mul, add_zero]
  map_add' := h_add
  leibniz' := h_mul

/-- Explicit formula for `SemiringDerivation.ofMapAdd`. -/
theorem ofMapAdd_def (f : S → S) (h_add : ∀ x y : S, f (x + y) = f x + f y)
    (h_mul : ∀ x y : S, f (x * y) = f x * y + x * f y) :
    ofMapAdd f h_add h_mul =
      { toFun := f
        map_zero' := by
          calc
            f 0 = f (0 * 0) := by rw [mul_zero]
            _ = f 0 * 0 + 0 * f 0 := h_mul 0 0
            _ = 0 := by rw [mul_zero, zero_mul, add_zero]
        map_add' := h_add
        leibniz' := h_mul } :=
  rfl

/-- Evaluation of `SemiringDerivation.ofMapAdd` on an element `x : S`. -/
@[simp, grind =]
theorem ofMapAdd_apply (f : S → S) (h_add : ∀ x y : S, f (x + y) = f x + f y)
    (h_mul : ∀ x y : S, f (x * y) = f x * y + x * f y) (x : S) :
    ofMapAdd f h_add h_mul x = f x :=
  rfl

/-- The zero derivation `d₀(x) = 0` on a semiring `S`. -/
instance instZero : Zero (SemiringDerivation S) where
  zero :=
    { toAddMonoidHom := 0
      leibniz' _ _ := by simp }

/-- `SemiringDerivation S` is inhabited by the zero derivation. -/
instance instInhabited : Inhabited (SemiringDerivation S) :=
  ⟨0⟩

/-- The zero derivation maps every element of `S` to `0`. -/
@[simp, grind =]
theorem zero_apply (x : S) : (0 : SemiringDerivation S) x = 0 :=
  rfl

/-- Pointwise addition `(d₁ + d₂)(x) = d₁(x) + d₂(x)` of semiring derivations. -/
instance instAdd : Add (SemiringDerivation S) where
  add d₁ d₂ :=
    { toAddMonoidHom := d₁.toAddMonoidHom + d₂.toAddMonoidHom
      leibniz' x y := by
        change d₁ (x * y) + d₂ (x * y) = (d₁ x + d₂ x) * y + x * (d₁ y + d₂ y)
        simp only [leibniz, add_mul, mul_add, add_add_add_comm] }

/-- Addition of semiring derivations is evaluated pointwise. -/
@[simp, grind =]
theorem add_apply (d₁ d₂ : SemiringDerivation S) (x : S) : (d₁ + d₂) x = d₁ x + d₂ x :=
  rfl

/-- Derivations on a semiring `S` form an additive commutative monoid under pointwise addition
and the zero derivation. -/
instance instAddCommMonoid : AddCommMonoid (SemiringDerivation S) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  add_comm _ _ := ext fun _ ↦ add_comm _ _

/-- Natural-number scalar multiplication of semiring derivations is evaluated pointwise. -/
@[simp, grind =]
theorem nsmul_apply (n : ℕ) (d : SemiringDerivation S) (x : S) : (n • d) x = n • d x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, add_apply, ih, succ_nsmul]

end Basic

section IdealBenchmark

/-- The identity map `I ↦ I` on the semiring `Ideal R` of ideals of a commutative semiring `R` is
a semiring derivation because ideal addition is idempotent (`I * J + I * J = I * J`). -/
def idealIdDeriv (R : Type*) [CommSemiring R] : SemiringDerivation (Ideal R) where
  toAddMonoidHom := AddMonoidHom.id (Ideal R)
  leibniz' I J := (add_idem (I * J)).symm

/-- Explicit definition of `SemiringDerivation.idealIdDeriv`. -/
theorem idealIdDeriv_def (R : Type*) [CommSemiring R] :
    idealIdDeriv R =
      { toAddMonoidHom := AddMonoidHom.id (Ideal R)
        leibniz' := fun I J ↦ (add_idem (I * J)).symm } :=
  rfl

/-- `SemiringDerivation.idealIdDeriv R` acts as the identity on every ideal `I : Ideal R`. -/
@[simp, grind =]
theorem idealIdDeriv_apply {R : Type*} [CommSemiring R] (I : Ideal R) : idealIdDeriv R I = I :=
  rfl

/-- On a nontrivial commutative semiring `R`, the identity derivation on `Ideal R` satisfies
`d 1 ≠ 0`, showing that semiring derivations need not map `1` to `0`. -/
theorem idealIdDeriv_one_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] :
    idealIdDeriv R 1 ≠ 0 := by
  rw [idealIdDeriv_apply]
  exact one_ne_zero

end IdealBenchmark

section ProductAndPow

/-- Finite Leibniz product rule on a semiring `S`: for a positive integer `n` and `a : Fin n → S`,
`d (a₀ * ⋯ * a_{n-1}) = ∑ i, (a₀ * ⋯ * a_{i-1}) * d(a_i) * (a_{i+1} * ⋯ * a_{n-1})`. -/
theorem map_list_ofFn_prod {S : Type*} [Semiring S] (d : SemiringDerivation S) {n : ℕ}
    (hn : 0 < n) (a : Fin n → S) :
    d (List.ofFn a).prod =
      ∑ i : Fin n, ((List.ofFn a).take i).prod * d (a i) * ((List.ofFn a).drop (i + 1)).prod := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, d.leibniz, ih (Nat.succ_pos m) (fun i ↦ a i.succ),
      Finset.mul_sum]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, List.prod_nil, one_mul, zero_add, List.drop_succ_cons,
      List.drop_zero, Fin.val_succ, List.take_succ_cons, List.prod_cons, mul_assoc]

/-- Sharpness of `0 < n` in `SemiringDerivation.map_list_ofFn_prod`: for `n = 0` and
`idealIdDeriv ℚ` on `Ideal ℚ`, the empty product maps to `1` whereas the empty sum is `0`. -/
theorem map_list_ofFn_prod_zero_counterexample :
    idealIdDeriv ℚ (List.ofFn (Fin.elim0 : Fin 0 → Ideal ℚ)).prod ≠
      ∑ i : Fin 0,
        ((List.ofFn (Fin.elim0 : Fin 0 → Ideal ℚ)).take i).prod *
          idealIdDeriv ℚ (Fin.elim0 i) *
          ((List.ofFn (Fin.elim0 : Fin 0 → Ideal ℚ)).drop (i + 1)).prod := by
  simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty]
  exact idealIdDeriv_one_ne_zero ℚ

/-- Power rule for a derivation on a commutative semiring `S` and positive exponent `n`:
`d (a ^ n) = n • (a ^ (n - 1) * d a)`. -/
theorem map_pow {S : Type*} [CommSemiring S] (d : SemiringDerivation S) (a : S) {n : ℕ}
    (hn : 0 < n) : d (a ^ n) = n • (a ^ (n - 1) * d a) := by
  have hprod := d.map_list_ofFn_prod hn (fun _ : Fin n ↦ a)
  rw [List.ofFn_const, List.prod_replicate] at hprod
  rw [hprod]
  have hterm : ∀ i : Fin n,
      ((List.replicate n a).take i).prod * d a *
          ((List.replicate n a).drop (i + 1)).prod =
        a ^ (n - 1) * d a := by
    intro i
    rw [List.take_replicate, min_eq_left i.isLt.le, List.prod_replicate,
      List.drop_replicate, List.prod_replicate, mul_right_comm, ← pow_add]
    have hexp : (i : ℕ) + (n - (i + 1)) = n - 1 := by omega
    rw [hexp]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Power rule for a derivation on a commutative semiring `S` and positive exponent `n`, written
via natural-number cast multiplication: `d (a ^ n) = (n : S) * a ^ (n - 1) * d a`. -/
theorem map_pow_eq_natCast_mul {S : Type*} [CommSemiring S] (d : SemiringDerivation S) (a : S)
    {n : ℕ} (hn : 0 < n) : d (a ^ n) = (n : S) * a ^ (n - 1) * d a := by
  rw [d.map_pow a hn, nsmul_eq_mul, mul_assoc]

end ProductAndPow

section Integrals

variable {S : Type*} [Semiring S]

/-- An element `a : S` is a `d`-integral of `b : S` if `d a = b`. -/
def IsIntegral (d : SemiringDerivation S) (a b : S) : Prop :=
  d a = b

/-- Explicit definition of `SemiringDerivation.IsIntegral`. -/
theorem isIntegral_def (d : SemiringDerivation S) (a b : S) :
    d.IsIntegral a b = (d a = b) :=
  rfl

/-- Characterization of `d`-integrals: `d.IsIntegral a b` holds if and only if `d a = b`. -/
@[simp, grind =]
theorem isIntegral_iff {d : SemiringDerivation S} {a b : S} :
    d.IsIntegral a b ↔ d a = b :=
  Iff.rfl

/-- The set $I_d(b) = \{a \in S \mid d(a) = b\}$ of all `d`-integrals of `b` in `S`. -/
def integralSet (d : SemiringDerivation S) (b : S) : Set S :=
  {a : S | d a = b}

/-- Explicit definition of `SemiringDerivation.integralSet`. -/
theorem integralSet_def (d : SemiringDerivation S) (b : S) :
    d.integralSet b = {a : S | d a = b} :=
  rfl

/-- Membership in $I_d(b)$: `a ∈ d.integralSet b` holds if and only if `d a = b`. -/
@[simp, grind =]
theorem mem_integralSet_iff {d : SemiringDerivation S} {a b : S} :
    a ∈ d.integralSet b ↔ d a = b :=
  Iff.rfl

/-- An element `b : S` is `d`-integrable if its set of `d`-integrals $I_d(b)$ is nonempty. -/
def IsIntegrable (d : SemiringDerivation S) (b : S) : Prop :=
  (d.integralSet b).Nonempty

/-- Explicit definition of `SemiringDerivation.IsIntegrable`. -/
theorem isIntegrable_def (d : SemiringDerivation S) (b : S) :
    d.IsIntegrable b = (d.integralSet b).Nonempty :=
  rfl

/-- An element `b : S` is `d`-integrable if and only if there exists `a : S` with `d a = b`. -/
theorem isIntegrable_iff {d : SemiringDerivation S} {b : S} :
    d.IsIntegrable b ↔ ∃ a, d a = b :=
  Iff.rfl

/-- The set $\mathrm{Const}_d(S) = I_d(0)$ of all `d`-constants of `S`. -/
def constSet (d : SemiringDerivation S) : Set S :=
  d.integralSet 0

/-- Explicit definition of `SemiringDerivation.constSet`. -/
theorem constSet_def (d : SemiringDerivation S) :
    d.constSet = d.integralSet 0 :=
  rfl

/-- An element `a : S` is a `d`-constant if and only if `d a = 0`. -/
@[simp, grind =]
theorem mem_constSet_iff {d : SemiringDerivation S} {a : S} :
    a ∈ d.constSet ↔ d a = 0 :=
  Iff.rfl

/-- The set $\mathrm{Int}_d(S)$ of all `d`-integrable elements of `S`. -/
def integrableSet (d : SemiringDerivation S) : Set S :=
  {b : S | d.IsIntegrable b}

/-- Explicit definition of `SemiringDerivation.integrableSet`. -/
theorem integrableSet_def (d : SemiringDerivation S) :
    d.integrableSet = {b : S | d.IsIntegrable b} :=
  rfl

/-- Membership in $\mathrm{Int}_d(S)$: `b ∈ d.integrableSet` holds if and only if $I_d(b)$ is
nonempty. -/
@[simp, grind =]
theorem mem_integrableSet_iff {d : SemiringDerivation S} {b : S} :
    b ∈ d.integrableSet ↔ (d.integralSet b).Nonempty :=
  Iff.rfl

/-- An element `b : S` belongs to $\mathrm{Int}_d(S)$ if and only if `∃ a, d a = b`. -/
theorem mem_integrableSet_iff_exists {d : SemiringDerivation S} {b : S} :
    b ∈ d.integrableSet ↔ ∃ a, d a = b :=
  Iff.rfl

/-- The set $\mathrm{Int}_d(S)$ of `d`-integrable elements coincides with `Set.range d`. -/
theorem integrableSet_eq_range (d : SemiringDerivation S) :
    d.integrableSet = Set.range d := by
  ext b
  exact mem_integrableSet_iff_exists

/-- If `a : S` is additively invertible, then `d a` is also additively invertible. -/
theorem isAddUnit_map (d : SemiringDerivation S) {a : S} (ha : IsAddUnit a) : IsAddUnit (d a) :=
  ha.map d

/-- Right cancellation identity `d a + d (-a) = 0` for an additively invertible element `a : S`. -/
theorem add_map_neg_addUnit (d : SemiringDerivation S) {a : S} (ha : IsAddUnit a) :
    d a + d (↑(-ha.addUnit) : S) = 0 := by
  have h : a + (↑(-ha.addUnit) : S) = 0 := ha.addUnit.add_neg
  rw [← map_add, h, map_zero]

/-- Left cancellation identity `d (-a) + d a = 0` for an additively invertible element `a : S`. -/
theorem map_neg_addUnit_add (d : SemiringDerivation S) {a : S} (ha : IsAddUnit a) :
    d (↑(-ha.addUnit) : S) + d a = 0 := by
  have h : (↑(-ha.addUnit) : S) + a = 0 := ha.addUnit.neg_add
  rw [← map_add, h, map_zero]

/-- A semiring derivation commutes with additive inversion on additively invertible elements:
`d (-a) = -d(a)`. -/
theorem map_neg_addUnit (d : SemiringDerivation S) {a : S} (ha : IsAddUnit a) :
    d (↑(-ha.addUnit) : S) = ↑(-(d.isAddUnit_map ha).addUnit) := by
  have hneg : (↑(-(d.isAddUnit_map ha).addUnit) : S) + d a = 0 :=
    (d.isAddUnit_map ha).addUnit.neg_add
  calc
    d (↑(-ha.addUnit) : S) = 0 + d (↑(-ha.addUnit) : S) := (zero_add _).symm
    _ = (↑(-(d.isAddUnit_map ha).addUnit) + d a) + d (↑(-ha.addUnit) : S) := by rw [hneg]
    _ = ↑(-(d.isAddUnit_map ha).addUnit) + (d a + d (↑(-ha.addUnit) : S)) := by rw [add_assoc]
    _ = ↑(-(d.isAddUnit_map ha).addUnit) := by rw [d.add_map_neg_addUnit ha, add_zero]

/-- Pointwise sum inclusion $I_d(a) + I_d(b) \subseteq I_d(a + b)$ for any `a, b : S`. -/
theorem integralSet_add_subset (d : SemiringDerivation S) (a b : S) :
    d.integralSet a + d.integralSet b ⊆ d.integralSet (a + b) := by
  rintro _ ⟨e, he, f, hf, rfl⟩
  rw [mem_integralSet_iff] at he hf ⊢
  rw [map_add, he, hf]

/-- If `e ∈ I_d(a)` and `f ∈ I_d(b)`, then `e * f ∈ I_d(a * f + e * b)`. -/
theorem mul_mem_integralSet (d : SemiringDerivation S) {a b e f : S}
    (he : e ∈ d.integralSet a) (hf : f ∈ d.integralSet b) :
    e * f ∈ d.integralSet (a * f + e * b) := by
  rw [mem_integralSet_iff] at he hf ⊢
  rw [d.leibniz, he, hf]

/-- Zero is a `d`-constant for every semiring derivation `d`. -/
theorem zero_mem_constSet (d : SemiringDerivation S) : (0 : S) ∈ d.constSet := by
  rw [mem_constSet_iff, map_zero]

/-- If `1 ∈ I_d(a)`, then `a` is additively idempotent (`a + a = a`). -/
theorem add_self_of_one_mem_integralSet (d : SemiringDerivation S) {a : S}
    (h : (1 : S) ∈ d.integralSet a) : a + a = a := by
  rw [mem_integralSet_iff] at h
  calc
    a + a = d 1 * 1 + 1 * d 1 := by rw [h, mul_one, one_mul]
    _ = d (1 * 1) := (d.leibniz 1 1).symm
    _ = a := by rw [mul_one, h]

/-- For every `a : S`, `d a` is `d`-integrable. -/
theorem apply_mem_integrableSet (d : SemiringDerivation S) (a : S) : d a ∈ d.integrableSet :=
  mem_integrableSet_iff_exists.mpr ⟨a, rfl⟩

/-- Every element `a : S` belongs to $I_d(d(a))$. -/
theorem mem_integralSet_apply (d : SemiringDerivation S) (a : S) : a ∈ d.integralSet (d a) :=
  mem_integralSet_iff.mpr rfl

/-- If `a` is `d`-integrable, then the image of $I_d(a)$ under `d` is the singleton `{a}`. -/
theorem image_integralSet_of_mem_integrableSet (d : SemiringDerivation S) {a : S}
    (ha : a ∈ d.integrableSet) : d '' d.integralSet a = {a} := by
  obtain ⟨x, hx⟩ := mem_integrableSet_iff.mp ha
  ext y
  simp only [Set.mem_image, mem_integralSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy.symm.trans hz,
    fun hy ↦ ⟨x, mem_integralSet_iff.mp hx, (mem_integralSet_iff.mp hx).trans hy.symm⟩⟩

/-- If `c` and `1` are `d`-constants and `c` is multiplicatively invertible, then `c⁻¹` is also a
`d`-constant. -/
theorem inv_mem_constSet (d : SemiringDerivation S) {c : S}
    (hc_const : c ∈ d.constSet) (h1 : (1 : S) ∈ d.constSet) (hc : IsUnit c) :
    (↑hc.unit⁻¹ : S) ∈ d.constSet := by
  rw [mem_constSet_iff] at hc_const h1 ⊢
  calc
    d (↑hc.unit⁻¹ : S) = 1 * d (↑hc.unit⁻¹ : S) := (one_mul _).symm
    _ = (↑hc.unit⁻¹ * c) * d (↑hc.unit⁻¹ : S) := by rw [hc.val_inv_mul]
    _ = ↑hc.unit⁻¹ * (c * d (↑hc.unit⁻¹ : S)) := by rw [mul_assoc]
    _ = ↑hc.unit⁻¹ * (d c * ↑hc.unit⁻¹ + c * d (↑hc.unit⁻¹ : S)) := by
      rw [hc_const, zero_mul, zero_add]
    _ = ↑hc.unit⁻¹ * d (c * ↑hc.unit⁻¹) := by rw [d.leibniz]
    _ = ↑hc.unit⁻¹ * d 1 := by rw [hc.mul_val_inv]
    _ = 0 := by rw [h1, mul_zero]

end Integrals

section ZeroDerivation

/-- Under the zero derivation `0`, the `0`-integral set $I_{d_0}(0)$ is the whole semiring `S`. -/
@[simp]
theorem zero_integralSet_zero (S : Type*) [Semiring S] :
    (0 : SemiringDerivation S).integralSet 0 = Set.univ := by
  ext a
  simp

/-- Under the zero derivation `0`, $I_{d_0}(x) = \emptyset$ for every nonzero `x : S`. -/
theorem zero_integralSet_of_ne_zero {S : Type*} [Semiring S] {x : S} (hx : x ≠ 0) :
    (0 : SemiringDerivation S).integralSet x = ∅ := by
  ext a
  simp [hx.symm]

/-- Under the zero derivation `0`, the set of constants $\mathrm{Const}_{d_0}(S)$ is the whole
semiring `S`. -/
@[simp]
theorem zero_constSet (S : Type*) [Semiring S] :
    (0 : SemiringDerivation S).constSet = Set.univ :=
  zero_integralSet_zero S

end ZeroDerivation

section MappingProperties

variable {S : Type*} [Semiring S]

/-- A semiring derivation `d` is surjective if and only if $I_d(x)$ is nonempty for every
`x : S`. -/
theorem surjective_iff_forall_integralSet_nonempty (d : SemiringDerivation S) :
    Function.Surjective d ↔ ∀ x : S, (d.integralSet x).Nonempty :=
  Iff.rfl

/-- A semiring derivation `d` is surjective if and only if every element of `S` is
`d`-integrable. -/
theorem surjective_iff_forall_isIntegrable (d : SemiringDerivation S) :
    Function.Surjective d ↔ ∀ x : S, d.IsIntegrable x :=
  Iff.rfl

/-- A semiring derivation `d` is injective if and only if every integral set $I_d(x)$ has extended
cardinality at most `1`. -/
theorem injective_iff_forall_encard_integralSet_le_one (d : SemiringDerivation S) :
    Function.Injective d ↔ ∀ x : S, (d.integralSet x).encard ≤ 1 := by
  simp only [Set.encard_le_one_iff, mem_integralSet_iff]
  exact ⟨fun hd _ _ _ ha hb ↦ hd (ha.trans hb.symm), fun h _ _ hab ↦ h _ _ _ hab rfl⟩

/-- A semiring derivation `d` is injective if and only if every `d`-integrable element of `S` has
a unique `d`-integral. -/
theorem injective_iff_forall_integrable_existsUnique (d : SemiringDerivation S) :
    Function.Injective d ↔ ∀ x ∈ d.integrableSet, ∃! y, y ∈ d.integralSet x := by
  constructor
  · intro hd x hx
    obtain ⟨y, hy⟩ := mem_integrableSet_iff.mp hx
    refine ⟨y, hy, fun z hz ↦ ?_⟩
    exact hd ((mem_integralSet_iff.mp hz).trans (mem_integralSet_iff.mp hy).symm)
  · intro h y₁ y₂ h_eq
    obtain ⟨y, _, hy_uniq⟩ := h (d y₂) (d.apply_mem_integrableSet y₂)
    exact (hy_uniq y₁ (mem_integralSet_iff.mpr h_eq)).trans
      (hy_uniq y₂ (d.mem_integralSet_apply y₂)).symm

end MappingProperties

end SemiringDerivation

end Papers.arxiv_2110_00245
