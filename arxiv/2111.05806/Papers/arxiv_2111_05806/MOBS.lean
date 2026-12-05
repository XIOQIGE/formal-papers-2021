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

public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Papers.arxiv_2111_05806.Semidirect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Perm.Support

/-!
# The MOBS Cryptosystem Platform: Bitstring Matrices, Pull Isomorphism, and Prime Cycles

This module formalizes the MOBS (Matrices Over Bitstrings) algebraic platform, bit-permutation
automorphisms, direct-product (`pull`) decomposition into single-bit Boolean matrices, high-order
prime-cycle permutations, protocol correctness, and key recovery from `h^x(M)` from Sections 2–4
of Battarbee, Kahrobaei, Tailor, and Shahandashti (`arXiv:2111.05806`).

## Main definitions

- `BoolSemiring`: the two-element Boolean semiring `({false, true}, ||, &&)` (`main.tex:51`).
- `BitStringSemiring`: the commutative semiring of `k`-bit strings under componentwise Boolean
  OR and AND, explicitly equivalent to `Cslib.BitString k` (`main.tex:51`).
- `BoolMatrix`, `MOBSMatrix`: `n × n` matrices over `BoolSemiring` and `BitStringSemiring k`
  (`main.tex:51, 88`).
- `pull`, `pullEquiv`: the direct-product semiring isomorphism
  `MOBSMatrix n k ≃+* (Fin k → BoolMatrix n)` (`main.tex:88, 148`).
- `bitPermRingAut`, `mobsPermRingAut`, `mobsPermMulAut`, `mobsPermHom`: entrywise bit-permutation
  automorphisms of `MOBSMatrix n k` (`main.tex:51`).
- `blockShift`, `sigmaBlockPerm`, `blockCyclePerm`, `mobsPrimes`, `mobsSuggestedPerm`: disjoint
  prime-cycle permutations and the suggested MOBS parameter choice `n = 3, k = 381`
  (`main.tex:69-70, 240-255`).
- `MOBSTranscript`, `mobsRound`: public transcript and party key outputs for one round of the
  MOBS key-exchange protocol (`main.tex:53-67`).

## Main results

- `card_boolMatrix`, `card_mobsMatrix`: exact cardinalities `2^(n^2)` and `2^(k * n^2)`
  (`main.tex:88, 294`).
- `orderOf_mobsPermMulAut`: `orderOf (mobsPermMulAut n σ) = orderOf σ` for `n > 0`.
- `orderOf_blockCyclePerm`: a product of disjoint cycles of pairwise coprime lengths has order
  equal to the product of the lengths (`main.tex:70`).
- `sum_mobsPrimes_eq_381`, `sum_first_three_and_twelve_primes`, `orderOf_mobsSuggestedPerm`:
  the first 3, 12, and 16 primes sum to `10`, `197`, and `381` respectively, and yield a
  permutation in `Equiv.Perm (Fin 381)` of order equal to the product of the first 16 primes
  (`main.tex:70, 204, 240-255`).
- `mobs_key_agreement`, `mobs_telescoping_equality`: MOBS protocol correctness and telescoping
  equality (`main.tex:60-67, 77`).
- `mobs_recover_perm_of_distinct_slices`, `mobs_recover_key_of_distinct_slices`: recovering
  `σ^x` and the shared key `K` from `h^x(M)` when the `k` single-bit slices of `M` are pairwise
  distinct (`main.tex:83`).
-/

public section

namespace Papers.arxiv_2111_05806

/-! ### Boolean semiring and `k`-bit string semiring (Section 2, `main.tex:51`) -/

/-- The Boolean semiring `({false, true}, ||, &&)` with additive identity `false` and
multiplicative identity `true` (`main.tex:51`). -/
@[ext]
structure BoolSemiring where
  /-- The underlying Boolean truth value. -/
  val : Bool
  deriving DecidableEq

namespace BoolSemiring

/-- Underlying equivalence between `BoolSemiring` and `Bool`. -/
def equivBool : BoolSemiring ≃ Bool where
  toFun b := b.val
  invFun b := ⟨b⟩
  left_inv b := by cases b; rfl
  right_inv _ := rfl

/-- Evaluation of `equivBool`. -/
@[simp]
theorem equivBool_apply (b : BoolSemiring) : equivBool b = b.val := by
  rfl

/-- Inverse evaluation of `equivBool`. -/
@[simp]
theorem equivBool_symm_apply (b : Bool) : equivBool.symm b = ⟨b⟩ := by
  rfl

instance : Fintype BoolSemiring :=
  Fintype.ofEquiv Bool equivBool.symm

instance : Zero BoolSemiring :=
  ⟨⟨false⟩⟩

instance : One BoolSemiring :=
  ⟨⟨true⟩⟩

instance : Add BoolSemiring :=
  ⟨fun a b ↦ ⟨a.val || b.val⟩⟩

instance : Mul BoolSemiring :=
  ⟨fun a b ↦ ⟨a.val && b.val⟩⟩

/-- Underlying Boolean value of `0`. -/
@[simp]
theorem zero_val : (0 : BoolSemiring).val = false := by
  rfl

/-- Underlying Boolean value of `1`. -/
@[simp]
theorem one_val : (1 : BoolSemiring).val = true := by
  rfl

/-- Underlying Boolean value of `a + b` (Boolean OR). -/
@[simp]
theorem add_val (a b : BoolSemiring) : (a + b).val = (a.val || b.val) := by
  rfl

/-- Underlying Boolean value of `a * b` (Boolean AND). -/
@[simp]
theorem mul_val (a b : BoolSemiring) : (a * b).val = (a.val && b.val) := by
  rfl

instance : CommSemiring BoolSemiring where
  add_assoc a b c := by
    cases a; cases b; cases c; apply BoolSemiring.ext; simp only [add_val, Bool.or_assoc]
  zero_add a := by
    cases a; apply BoolSemiring.ext; simp only [add_val, zero_val, Bool.false_or]
  add_zero a := by
    cases a; apply BoolSemiring.ext; simp only [add_val, zero_val, Bool.or_false]
  nsmul := nsmulRec
  add_comm a b := by
    cases a; cases b; apply BoolSemiring.ext; simp only [add_val, Bool.or_comm]
  left_distrib a b c := by
    cases a; cases b; cases c
    apply BoolSemiring.ext
    simp only [mul_val, add_val, Bool.and_or_distrib_left]
  right_distrib a b c := by
    cases a; cases b; cases c
    apply BoolSemiring.ext
    simp only [mul_val, add_val, Bool.and_or_distrib_right]
  zero_mul a := by
    cases a; apply BoolSemiring.ext; simp only [mul_val, zero_val, Bool.false_and]
  mul_zero a := by
    cases a; apply BoolSemiring.ext; simp only [mul_val, zero_val, Bool.and_false]
  mul_assoc a b c := by
    cases a; cases b; cases c; apply BoolSemiring.ext; simp only [mul_val, Bool.and_assoc]
  one_mul a := by
    cases a; apply BoolSemiring.ext; simp only [mul_val, one_val, Bool.true_and]
  mul_one a := by
    cases a; apply BoolSemiring.ext; simp only [mul_val, one_val, Bool.and_true]
  npow := npowRec
  mul_comm a b := by
    cases a; cases b; apply BoolSemiring.ext; simp only [mul_val, Bool.and_comm]

instance : Nontrivial BoolSemiring :=
  ⟨⟨0, 1, by intro h; exact Bool.false_ne_true (congrArg BoolSemiring.val h)⟩⟩

/-- The Boolean semiring has cardinality `2`. -/
@[simp]
theorem card_boolSemiring : Fintype.card BoolSemiring = 2 := by
  rw [Fintype.card_congr equivBool, Fintype.card_bool]

end BoolSemiring

/-- The commutative semiring of `k`-bit strings under componentwise Boolean OR and AND
(`main.tex:51`). -/
abbrev BitStringSemiring (k : ℕ) : Type :=
  Fin k → BoolSemiring

/-- Bijection identifying `BitStringSemiring k` with `Cslib.BitString k`. -/
def bitStringSemiringEquiv (k : ℕ) : BitStringSemiring k ≃ Cslib.BitString k :=
  Equiv.piCongrRight fun _ ↦ BoolSemiring.equivBool

/-- `bitStringSemiringEquiv` maps semiring addition to bitwise Boolean OR (`main.tex:51`). -/
theorem bitStringSemiringEquiv_add {k : ℕ} (a b : BitStringSemiring k) (i : Fin k) :
    bitStringSemiringEquiv k (a + b) i =
      (bitStringSemiringEquiv k a i || bitStringSemiringEquiv k b i) := by
  rfl

/-- `bitStringSemiringEquiv` maps semiring multiplication to bitwise Boolean AND
(`main.tex:51`). -/
theorem bitStringSemiringEquiv_mul {k : ℕ} (a b : BitStringSemiring k) (i : Fin k) :
    bitStringSemiringEquiv k (a * b) i =
      (bitStringSemiringEquiv k a i && bitStringSemiringEquiv k b i) := by
  rfl

/-! ### MOBS matrices and single-bit Boolean matrices (Sections 2 & 4, `main.tex:51, 88`) -/

/-- The semiring (and multiplicative monoid/semigroup) of `n × n` single-bit Boolean matrices
(`main.tex:88`). -/
abbrev BoolMatrix (n : ℕ) : Type :=
  Matrix (Fin n) (Fin n) BoolSemiring

/-- The MOBS platform semiring (and multiplicative monoid/semigroup) `S` of `n × n` matrices over
`k`-bit strings (`main.tex:51`). -/
abbrev MOBSMatrix (n k : ℕ) : Type :=
  Matrix (Fin n) (Fin n) (BitStringSemiring k)

/-- There are `2^(n^2)` single-bit `n × n` Boolean matrices (`main.tex:88`). -/
theorem card_boolMatrix (n : ℕ) : Fintype.card (BoolMatrix n) = 2 ^ (n ^ 2) := by
  change Fintype.card (Fin n → Fin n → BoolSemiring) = 2 ^ (n ^ 2)
  simp only [Fintype.card_fun, BoolSemiring.card_boolSemiring, Fintype.card_fin, ← pow_mul, sq]

/-- There are `2^(k * n^2)` MOBS `n × n` matrices over `k`-bit strings (`main.tex:294`). -/
theorem card_mobsMatrix (n k : ℕ) : Fintype.card (MOBSMatrix n k) = 2 ^ (k * n ^ 2) := by
  change Fintype.card (Fin n → Fin n → Fin k → BoolSemiring) = 2 ^ (k * n ^ 2)
  simp only [Fintype.card_fun, BoolSemiring.card_boolSemiring, Fintype.card_fin, ← pow_mul, sq,
    mul_assoc]

/-! ### Direct-product decomposition `pull` (Section 4, `main.tex:88, 148`) -/

/-- Extract the `i`-th single-bit Boolean matrix component from a MOBS matrix (`main.tex:148`). -/
def pull {n k : ℕ} (i : Fin k) (M : MOBSMatrix n k) : BoolMatrix n :=
  Matrix.of fun r c ↦ M r c i

/-- Entry evaluation of `pull`. -/
@[simp]
theorem pull_apply {n k : ℕ} (i : Fin k) (M : MOBSMatrix n k) (r c : Fin n) :
    pull i M r c = M r c i := by
  rfl

/-- Reassemble a `k`-tuple of single-bit Boolean matrices into a MOBS matrix (`main.tex:88`). -/
def reassemble {n k : ℕ} (f : Fin k → BoolMatrix n) : MOBSMatrix n k :=
  Matrix.of fun r c i ↦ f i r c

/-- Entry evaluation of `reassemble`. -/
@[simp]
theorem reassemble_apply {n k : ℕ} (f : Fin k → BoolMatrix n) (r c : Fin n) (i : Fin k) :
    reassemble f r c i = f i r c := by
  rfl

/-- `pull` after `reassemble` recovers the `i`-th single-bit component. -/
@[simp]
theorem pull_reassemble {n k : ℕ} (f : Fin k → BoolMatrix n) (i : Fin k) :
    pull i (reassemble f) = f i := by
  ext r c
  rfl

/-- `reassemble` after `pull` recovers the original MOBS matrix. -/
@[simp]
theorem reassemble_pull {n k : ℕ} (M : MOBSMatrix n k) :
    reassemble (fun i ↦ pull i M) = M := by
  ext r c i
  rfl

/-- Two MOBS matrices are equal iff all of their single-bit slices coincide. -/
theorem mobsMatrix_ext_pull {n k : ℕ} {A B : MOBSMatrix n k}
    (h : ∀ i : Fin k, pull i A = pull i B) : A = B := by
  ext r c i
  exact congrArg BoolSemiring.val (congrFun (congrFun (h i) r) c)

/-- `pull` preserves zero. -/
@[simp]
theorem pull_zero {n k : ℕ} (i : Fin k) : pull i (0 : MOBSMatrix n k) = 0 := by
  ext r c
  rfl

/-- `pull` preserves identity matrices. -/
@[simp]
theorem pull_one {n k : ℕ} (i : Fin k) : pull i (1 : MOBSMatrix n k) = 1 := by
  ext r c
  by_cases hrc : r = c <;> simp [pull_apply, Matrix.one_apply, hrc]

/-- `pull` preserves matrix addition. -/
@[simp]
theorem pull_add {n k : ℕ} (i : Fin k) (A B : MOBSMatrix n k) :
    pull i (A + B) = pull i A + pull i B := by
  ext r c
  rfl

/-- `pull` preserves matrix multiplication (`main.tex:88`). -/
@[simp]
theorem pull_mul {n k : ℕ} (i : Fin k) (A B : MOBSMatrix n k) :
    pull i (A * B) = pull i A * pull i B := by
  ext r c
  simp only [pull_apply, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply]

/-- The MOBS matrix semiring is isomorphic to the direct product of `k` single-bit Boolean matrix
semirings (`main.tex:88`). -/
def pullEquiv (n k : ℕ) : MOBSMatrix n k ≃+* (Fin k → BoolMatrix n) where
  toFun M i := pull i M
  invFun f := reassemble f
  left_inv := reassemble_pull
  right_inv f := funext (pull_reassemble f)
  map_mul' A B := funext fun i ↦ pull_mul i A B
  map_add' A B := funext fun i ↦ pull_add i A B

/-- Application of `pullEquiv`. -/
@[simp]
theorem pullEquiv_apply {n k : ℕ} (M : MOBSMatrix n k) (i : Fin k) :
    pullEquiv n k M i = pull i M := by
  rfl

/-- Inverse application of `pullEquiv`. -/
@[simp]
theorem pullEquiv_symm_apply {n k : ℕ} (f : Fin k → BoolMatrix n) :
    (pullEquiv n k).symm f = reassemble f := by
  rfl

/-! ### Bit-permutation automorphisms of MOBS matrices (Section 2, `main.tex:51`) -/

/-- A permutation `σ` of `k` bit positions induces a semiring automorphism of
`BitStringSemiring k` (`main.tex:51`). -/
def bitPermRingAut {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    BitStringSemiring k ≃+* BitStringSemiring k where
  toFun s i := s (σ⁻¹ i)
  invFun s i := s (σ i)
  left_inv s := funext fun i ↦ by
    change s (σ.symm (σ i)) = s i
    rw [σ.symm_apply_apply]
  right_inv s := funext fun i ↦ by
    change s (σ (σ.symm i)) = s i
    rw [σ.apply_symm_apply]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Evaluation of `bitPermRingAut`. -/
@[simp]
theorem bitPermRingAut_apply {k : ℕ} (σ : Equiv.Perm (Fin k)) (s : BitStringSemiring k)
    (i : Fin k) :
    bitPermRingAut σ s i = s (σ⁻¹ i) := by
  rfl

/-- Extending a bit-position permutation `σ` entrywise to `MOBSMatrix n k` yields a semiring
automorphism (`main.tex:51`). -/
def mobsPermRingAut (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    MOBSMatrix n k ≃+* MOBSMatrix n k where
  toFun M := Matrix.of fun r c ↦ bitPermRingAut σ (M r c)
  invFun M := Matrix.of fun r c ↦ (bitPermRingAut σ).symm (M r c)
  left_inv M := by
    ext r c i
    simp only [Matrix.of_apply, RingEquiv.symm_apply_apply]
  right_inv M := by
    ext r c i
    simp only [Matrix.of_apply, RingEquiv.apply_symm_apply]
  map_mul' A B := by
    ext r c i
    simp only [Matrix.of_apply, bitPermRingAut_apply, Matrix.mul_apply, Finset.sum_apply,
      Pi.mul_apply]
  map_add' A B := by
    ext r c i
    rfl

/-- Extending a bit-position permutation `σ` entrywise yields a multiplicative automorphism of
the MOBS semigroup `MOBSMatrix n k` (`main.tex:51`). -/
def mobsPermMulAut (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) : MulAut (MOBSMatrix n k) :=
  (mobsPermRingAut n σ).toMulEquiv

/-- Entry evaluation of `mobsPermMulAut`. -/
@[simp]
theorem mobsPermMulAut_apply {n k : ℕ} (σ : Equiv.Perm (Fin k)) (M : MOBSMatrix n k)
    (r c : Fin n) (i : Fin k) :
    mobsPermMulAut n σ M r c i = M r c (σ⁻¹ i) := by
  rfl

/-- Action of `mobsPermMulAut` on single-bit slices: `pull i (h_σ M) = pull (σ⁻¹ i) M`. -/
@[simp]
theorem pull_mobsPermMulAut {n k : ℕ} (σ : Equiv.Perm (Fin k)) (M : MOBSMatrix n k) (i : Fin k) :
    pull i (mobsPermMulAut n σ M) = pull (σ⁻¹ i) M := by
  ext r c
  rfl

/-- Group homomorphism `Equiv.Perm (Fin k) →* MulAut (MOBSMatrix n k)` sending a bit permutation
to its induced MOBS matrix automorphism (`main.tex:51`). -/
def mobsPermHom (n k : ℕ) : Equiv.Perm (Fin k) →* MulAut (MOBSMatrix n k) where
  toFun := mobsPermMulAut n
  map_one' := by
    ext M r c i
    simp only [mobsPermMulAut_apply, inv_one, Equiv.Perm.one_apply, MulAut.one_apply]
  map_mul' σ τ := by
    ext M r c i
    simp only [mobsPermMulAut_apply, mul_inv_rev, Equiv.Perm.mul_apply, MulAut.mul_apply]

/-- Evaluation of `mobsPermHom`. -/
@[simp]
theorem mobsPermHom_apply (n k : ℕ) (σ : Equiv.Perm (Fin k)) :
    mobsPermHom n k σ = mobsPermMulAut n σ := by
  rfl

/-- Natural powers of `mobsPermMulAut n σ` match powers of `σ`. -/
@[simp]
theorem mobsPermMulAut_pow (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : ℕ) :
    mobsPermMulAut n σ ^ x = mobsPermMulAut n (σ ^ x) := by
  rw [← mobsPermHom_apply, ← map_pow, mobsPermHom_apply]

/-- Integer powers of `mobsPermMulAut n σ` match integer powers of `σ`. -/
@[simp]
theorem mobsPermMulAut_zpow (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) (z : ℤ) :
    mobsPermMulAut n σ ^ z = mobsPermMulAut n (σ ^ z) := by
  rw [← mobsPermHom_apply, ← map_zpow, mobsPermHom_apply]

/-- Action of a power `(h_σ)^x` on single-bit slices. -/
theorem pull_mobsPermMulAut_pow {n k : ℕ} (σ : Equiv.Perm (Fin k)) (M : MOBSMatrix n k)
    (x : ℕ) (i : Fin k) :
    pull i ((mobsPermMulAut n σ ^ x) M) = pull ((σ⁻¹ ^ x) i) M := by
  rw [mobsPermMulAut_pow, pull_mobsPermMulAut, inv_pow]

/-- Action of an integer power `(h_σ)^z` on single-bit slices. -/
theorem pull_mobsPermMulAut_zpow {n k : ℕ} (σ : Equiv.Perm (Fin k)) (M : MOBSMatrix n k)
    (z : ℤ) (i : Fin k) :
    pull i ((mobsPermMulAut n σ ^ z) M) = pull ((σ⁻¹ ^ z) i) M := by
  rw [mobsPermMulAut_zpow, pull_mobsPermMulAut, inv_zpow]

/-- For `n > 0`, the map `σ ↦ mobsPermMulAut n σ` is injective. -/
theorem mobsPermHom_injective {n k : ℕ} (hn : 0 < n) :
    Function.Injective (mobsPermHom n k) := by
  intro σ τ hστ
  ext j
  let z0 : Fin n := ⟨0, hn⟩
  let E : MOBSMatrix n k :=
    Matrix.of fun _ _ i ↦ if i = j then (1 : BoolSemiring) else 0
  have hE : mobsPermMulAut n σ E = mobsPermMulAut n τ E :=
    congrArg (fun f : MulAut (MOBSMatrix n k) ↦ f E) hστ
  have hval := congrFun (congrFun (congrFun hE z0) z0) (σ j)
  have hσinv : σ⁻¹ (σ j) = j := σ.symm_apply_apply j
  simp only [mobsPermMulAut_apply, E, Matrix.of_apply, hσinv, ite_true] at hval
  by_contra hne
  have hne' : τ⁻¹ (σ j) ≠ j := by
    intro heq
    apply hne
    have hτ : τ (τ.symm (σ j)) = τ j := congrArg τ heq
    rw [τ.apply_symm_apply] at hτ
    exact congrArg Fin.val hτ
  simp only [hne', ite_false] at hval
  exact Bool.noConfusion (congrArg BoolSemiring.val hval)

/-- For `n > 0`, the induced matrix automorphism `h_σ` has the exact same order as the bit
permutation `σ` (`main.tex:70`). -/
theorem orderOf_mobsPermMulAut {n k : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin k)) :
    orderOf (mobsPermMulAut n σ) = orderOf σ := by
  rw [← mobsPermHom_apply]
  exact orderOf_injective (mobsPermHom n k) (mobsPermHom_injective hn) σ

/-! ### Prime-cycle permutations and suggested MOBS parameters (Section 2.1, `main.tex:69-70`) -/

/-- Helper: conjugating a permutation by an equivalence preserves its order. -/
private theorem orderOf_permCongr {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α) :
    orderOf (Equiv.permCongr e p) = orderOf p := by
  let φ : Equiv.Perm α ≃* Equiv.Perm β :=
    { toEquiv := Equiv.permCongr e
      map_mul' := fun a b ↦ by
        ext x
        change e ((a * b) (e.symm x)) = e (a (e.symm (e (b (e.symm x)))))
        simp only [Equiv.Perm.mul_apply, Equiv.symm_apply_apply] }
  exact orderOf_injective φ.toMonoidHom φ.injective p

/-- Cyclic shift `i ↦ i + 1 (mod m)` on `Fin m` for `m > 0`. -/
def blockShift (m : ℕ) (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
  invFun i := ⟨(i.val + (m - 1)) % m, Nat.mod_lt _ hm⟩
  left_inv i := by
    apply Fin.ext
    change ((i.val + 1) % m + (m - 1)) % m = i.val
    rw [Nat.mod_add_mod]
    have hsum : i.val + 1 + (m - 1) = i.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    apply Fin.ext
    change ((i.val + (m - 1)) % m + 1) % m = i.val
    rw [Nat.mod_add_mod]
    have hsum : i.val + (m - 1) + 1 = i.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Natural power formula for `blockShift`. -/
theorem blockShift_pow_apply (m : ℕ) (hm : 0 < m) (a : ℕ) (i : Fin m) :
    ((blockShift m hm ^ a) i).val = (i.val + a) % m := by
  induction a with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, add_zero, Nat.mod_eq_of_lt i.isLt]
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((blockShift m hm ^ a) i).val + 1) % m = (i.val + (a + 1)) % m
    rw [ih, Nat.mod_add_mod, add_assoc]

/-- Inverse power formula for `blockShift`: `(blockShift m hm)⁻¹ ^ a` depends only on `a % m`. -/
theorem blockShift_inv_pow_eq_of_modEq (m : ℕ) (hm : 0 < m) {a b : ℕ} (hab : a ≡ b [MOD m]) :
    (blockShift m hm)⁻¹ ^ a = (blockShift m hm)⁻¹ ^ b := by
  have hpow : blockShift m hm ^ a = blockShift m hm ^ b := by
    ext i
    rw [blockShift_pow_apply, blockShift_pow_apply, Nat.add_mod, Nat.add_mod i.val b]
    rw [show a % m = b % m from hab]
  rw [inv_pow, inv_pow, hpow]

/-- `blockShift m hm` has order `m`. -/
theorem orderOf_blockShift (m : ℕ) (hm : 0 < m) : orderOf (blockShift m hm) = m := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    ext i
    change ((blockShift m hm ^ m) i).val = i.val
    rw [blockShift_pow_apply, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hpow := pow_orderOf_eq_one (blockShift m hm)
    have h0 := congrArg (fun p : Equiv.Perm (Fin m) ↦ (p ⟨0, hm⟩).val) hpow
    rw [blockShift_pow_apply] at h0
    simp only [zero_add, Equiv.Perm.one_apply] at h0
    exact Nat.dvd_of_mod_eq_zero h0

/-- Product of disjoint cyclic shifts acting on `Σ j : Fin r, Fin (len j)`. -/
def sigmaBlockPerm {r : ℕ} (len : Fin r → ℕ) (hlen : ∀ j, 0 < len j) :
    Equiv.Perm (Σ j : Fin r, Fin (len j)) :=
  Equiv.Perm.sigmaCongrRightHom (fun j ↦ Fin (len j)) (fun j ↦ blockShift (len j) (hlen j))

/-- Action of `sigmaBlockPerm` on a sigma pair. -/
@[simp]
theorem sigmaBlockPerm_apply {r : ℕ} (len : Fin r → ℕ) (hlen : ∀ j, 0 < len j) (j : Fin r)
    (t : Fin (len j)) :
    sigmaBlockPerm len hlen ⟨j, t⟩ = ⟨j, blockShift (len j) (hlen j) t⟩ := by
  rfl

/-- Power action of `sigmaBlockPerm`. -/
theorem sigmaBlockPerm_pow_apply {r : ℕ} (len : Fin r → ℕ) (hlen : ∀ j, 0 < len j) (a : ℕ)
    (j : Fin r) (t : Fin (len j)) :
    (sigmaBlockPerm len hlen ^ a) ⟨j, t⟩ = ⟨j, (blockShift (len j) (hlen j) ^ a) t⟩ := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, sigmaBlockPerm_apply, pow_succ', Equiv.Perm.mul_apply]

/-- Inverse power action of `sigmaBlockPerm`. -/
theorem sigmaBlockPerm_inv_pow_apply {r : ℕ} (len : Fin r → ℕ) (hlen : ∀ j, 0 < len j) (a : ℕ)
    (j : Fin r) (t : Fin (len j)) :
    ((sigmaBlockPerm len hlen)⁻¹ ^ a) ⟨j, t⟩ =
      ⟨j, ((blockShift (len j) (hlen j))⁻¹ ^ a) t⟩ := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    have hinv : (sigmaBlockPerm len hlen)⁻¹ ⟨j, ((blockShift (len j) (hlen j))⁻¹ ^ a) t⟩ =
        ⟨j, (blockShift (len j) (hlen j))⁻¹ (((blockShift (len j) (hlen j))⁻¹ ^ a) t)⟩ := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      simp only [sigmaBlockPerm_apply]
      congr 1
      exact ((blockShift (len j) (hlen j)).apply_symm_apply _).symm
    rw [hinv, pow_succ', Equiv.Perm.mul_apply]

/-- Helper: a product of pairwise coprime divisors divides `k`. -/
private theorem prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    (f : ι → ℕ) (k : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ k) :
    ∏ i ∈ s, f i ∣ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha : f a ∣ k := hdvd a (Finset.mem_insert_self a t)
    have ht : ∏ i ∈ t, f i ∣ k :=
      ih (fun i hi j hj hij ↦ hcop i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)
        (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have hcop_at : Nat.Coprime (f a) (∏ i ∈ t, f i) :=
      Nat.Coprime.prod_right fun i hi ↦
        hcop a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi) (fun h ↦ hat (h ▸ hi))
    exact hcop_at.mul_dvd_of_dvd_of_dvd ha ht

/-- When the cycle lengths are pairwise coprime, `sigmaBlockPerm` has order equal to the product
of the cycle lengths (`main.tex:70`). -/
theorem orderOf_sigmaBlockPerm {r : ℕ} (len : Fin r → ℕ) (hlen : ∀ j, 0 < len j)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (len i) (len j)) :
    orderOf (sigmaBlockPerm len hlen) = ∏ j : Fin r, len j := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    refine Equiv.ext fun ⟨j, t⟩ ↦ ?_
    rw [sigmaBlockPerm_pow_apply, Equiv.Perm.one_apply]
    congr 1
    have hdvd : orderOf (blockShift (len j) (hlen j)) ∣ ∏ i : Fin r, len i := by
      rw [orderOf_blockShift]
      exact Finset.dvd_prod_of_mem len (Finset.mem_univ j)
    rw [orderOf_dvd_iff_pow_eq_one.mp hdvd, Equiv.Perm.one_apply]
  · have hdiv : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        len j ∣ orderOf (sigmaBlockPerm len hlen) := by
      intro j _
      rw [← orderOf_blockShift (len j) (hlen j), orderOf_dvd_iff_pow_eq_one]
      ext t
      have hpow := pow_orderOf_eq_one (sigmaBlockPerm len hlen)
      have hjt := congrArg (fun p : Equiv.Perm (Σ i : Fin r, Fin (len i)) ↦ p ⟨j, t⟩) hpow
      rw [sigmaBlockPerm_pow_apply, Equiv.Perm.one_apply] at hjt
      have hval := Sigma.mk.inj_iff.mp hjt
      exact congrArg Fin.val (eq_of_heq hval.2)
    exact prod_dvd_of_pairwise_coprime Finset.univ len _ (fun i _ j _ hij ↦ hcop i j hij) hdiv

/-- Canonical equivalence between the disjoint union of blocks `Σ j, Fin (len j)` and
`Fin (∑ j, len j)`. -/
noncomputable def blockIndexEquiv {r : ℕ} (len : Fin r → ℕ) :
    (Σ j : Fin r, Fin (len j)) ≃ Fin (∑ j : Fin r, len j) :=
  (Fintype.equivFin (Σ j : Fin r, Fin (len j))).trans
    (finCongr (by simp only [Fintype.card_sigma, Fintype.card_fin]))

/-- Permutation on `Fin (∑ j, len j)` formed from disjoint cycles of lengths `len j`
(`main.tex:70`). -/
noncomputable def blockCyclePerm {r : ℕ} (len : Fin r → ℕ) (hlen : ∀ j, 0 < len j) :
    Equiv.Perm (Fin (∑ j : Fin r, len j)) :=
  Equiv.permCongr (blockIndexEquiv len) (sigmaBlockPerm len hlen)

/-- Helper: conjugating a permutation by an equivalence commutes with taking inverse powers. -/
private theorem permCongr_inv_pow_apply {α β : Type*} (e : α ≃ β) (p : Equiv.Perm α) (a : ℕ)
    (x : α) :
    ((Equiv.permCongr e p)⁻¹ ^ a) (e x) = e ((p⁻¹ ^ a) x) := by
  have hinv : (Equiv.permCongr e p)⁻¹ = Equiv.permCongr e p⁻¹ := by
    ext y
    change (Equiv.permCongr e p).symm y = e (p.symm (e.symm y))
    rfl
  rw [hinv]
  induction a with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply]
  | succ a ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change e (p⁻¹ (e.symm (e ((p⁻¹ ^ a) x)))) = e ((p⁻¹ ^ (a + 1)) x)
    rw [e.symm_apply_apply, pow_succ', Equiv.Perm.mul_apply]

/-- On block `j` of a disjoint-cycle permutation `blockCyclePerm len hlen`, the action of
`σ⁻¹ ^ a` depends only on `a mod len j` (`main.tex:299`). -/
theorem blockCyclePerm_inv_pow_eq_of_modEq {r : ℕ} (len : Fin r → ℕ) (hlen : ∀ j, 0 < len j)
    (j : Fin r) (t : Fin (len j)) {a b : ℕ} (hab : a ≡ b [MOD len j]) :
    ((blockCyclePerm len hlen)⁻¹ ^ a) (blockIndexEquiv len ⟨j, t⟩) =
      ((blockCyclePerm len hlen)⁻¹ ^ b) (blockIndexEquiv len ⟨j, t⟩) := by
  unfold blockCyclePerm
  rw [permCongr_inv_pow_apply, permCongr_inv_pow_apply,
    sigmaBlockPerm_inv_pow_apply, sigmaBlockPerm_inv_pow_apply,
    blockShift_inv_pow_eq_of_modEq (len j) (hlen j) hab]

/-- A product of disjoint cycles of pairwise coprime lengths (in particular, distinct primes) has
order equal to the product of the lengths (`main.tex:70`). -/
theorem orderOf_blockCyclePerm {r : ℕ} (len : Fin r → ℕ) (hlen : ∀ j, 0 < len j)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (len i) (len j)) :
    orderOf (blockCyclePerm len hlen) = ∏ j : Fin r, len j := by
  unfold blockCyclePerm
  rw [orderOf_permCongr]
  exact orderOf_sigmaBlockPerm len hlen hcop

/-- The first 16 prime numbers used for the suggested MOBS parameter `k = 381` (`main.tex:70`). -/
def mobsPrimes : Fin 16 → ℕ :=
  ![2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

/-- Every entry of `mobsPrimes` is prime (`main.tex:70`). -/
theorem mobsPrimes_prime (j : Fin 16) : (mobsPrimes j).Prime := by
  fin_cases j <;> decide

/-- The entries of `mobsPrimes` are strictly increasing. -/
theorem mobsPrimes_strictMono : StrictMono mobsPrimes := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i <;> decide

/-- The first 16 primes are pairwise coprime. -/
theorem mobsPrimes_pairwise_coprime :
    ∀ i j : Fin 16, i ≠ j → Nat.Coprime (mobsPrimes i) (mobsPrimes j) := by
  intro i j hij
  have hne : mobsPrimes i ≠ mobsPrimes j := fun h ↦ hij (mobsPrimes_strictMono.injective h)
  exact (Nat.coprime_primes (mobsPrimes_prime i) (mobsPrimes_prime j)).mpr hne

/-- The sum of the first 16 primes is `381` (`main.tex:70`). -/
theorem sum_mobsPrimes_eq_381 : ∑ j : Fin 16, mobsPrimes j = 381 := by
  decide

/-- The experimental bitstring lengths `10` (first 3 primes) and `197` (first 12 primes)
from Section 5 (`main.tex:204, 240-255`). -/
theorem sum_first_three_and_twelve_primes :
    (∑ j : Fin 3, mobsPrimes ⟨j.val, by omega⟩ = 10) ∧
      (∑ j : Fin 12, mobsPrimes ⟨j.val, by omega⟩ = 197) := by
  decide

/-- A concrete high-order MOBS bit permutation in `Equiv.Perm (Fin 381)` formed as a product of
disjoint prime cycles of lengths the first 16 primes (`main.tex:70`). -/
noncomputable def mobsSuggestedPerm : Equiv.Perm (Fin 381) :=
  Equiv.permCongr (finCongr sum_mobsPrimes_eq_381)
    (blockCyclePerm mobsPrimes fun j ↦ (mobsPrimes_prime j).pos)

/-- The suggested MOBS permutation in `Equiv.Perm (Fin 381)` has order equal to the product of
the first 16 primes (`main.tex:70`). -/
theorem orderOf_mobsSuggestedPerm :
    orderOf mobsSuggestedPerm = ∏ j : Fin 16, mobsPrimes j := by
  unfold mobsSuggestedPerm
  rw [orderOf_permCongr]
  exact orderOf_blockCyclePerm mobsPrimes
    (fun j ↦ (mobsPrimes_prime j).pos) mobsPrimes_pairwise_coprime

/-- The induced MOBS automorphism on `3 × 3` matrices over `381`-bit strings has order equal to
the product of the first 16 primes (`main.tex:70`). -/
theorem orderOf_mobsSuggestedAut :
    orderOf (mobsPermMulAut 3 mobsSuggestedPerm) = ∏ j : Fin 16, mobsPrimes j := by
  rw [orderOf_mobsPermMulAut (by omega), orderOf_mobsSuggestedPerm]

/-! ### MOBS key exchange, telescoping equality, and key recovery -/

/-- Shared-key agreement in MOBS (`main.tex:60-67`): for any public matrix `M`, bit permutation
`σ`, and private exponents `x, y : ℕ`, Alice's key `h^x(B) * A` equals Bob's key `h^y(A) * B`. -/
theorem mobs_key_agreement {n k : ℕ} (M : MOBSMatrix n k) (σ : Equiv.Perm (Fin k)) (x y : ℕ) :
    (mobsPermMulAut n σ ^ x) (revProd M (mobsPermMulAut n σ) y) *
        revProd M (mobsPermMulAut n σ) x =
      (mobsPermMulAut n σ ^ y) (revProd M (mobsPermMulAut n σ) x) *
        revProd M (mobsPermMulAut n σ) y :=
  revProd_key_agreement M (mobsPermMulAut n σ) x y

/-- The telescoping equality for MOBS (`main.tex:77`): for `A = revProd M h_σ x`,
`h_σ(A) * M = h_σ^x(M) * A`. -/
theorem mobs_telescoping_equality {n k : ℕ} (M : MOBSMatrix n k) (σ : Equiv.Perm (Fin k))
    (x : ℕ) :
    mobsPermMulAut n σ (revProd M (mobsPermMulAut n σ) x) * M =
      (mobsPermMulAut n σ ^ x) M * revProd M (mobsPermMulAut n σ) x :=
  telescoping_equality M (mobsPermMulAut n σ) x

/-- Transcript of a single round of the MOBS key-exchange protocol: the public matrix `M`,
public bit permutation `σ`, Alice's public value `A`, and Bob's public value `B`
(`main.tex:53-58`). -/
@[ext]
structure MOBSTranscript (n k : ℕ) where
  /-- The public matrix `M`. -/
  publicMatrix : MOBSMatrix n k
  /-- The public bit permutation `σ`. -/
  publicPerm : Equiv.Perm (Fin k)
  /-- Alice's transmitted value `A = revProd M h_σ x`. -/
  aliceShare : MOBSMatrix n k
  /-- Bob's transmitted value `B = revProd M h_σ y`. -/
  bobShare : MOBSMatrix n k

/-- Outcome of one deterministic round of MOBS for public `(M, σ)` and private exponents
`(x, y)` (`main.tex:53-58`). -/
@[ext]
structure MOBSRound (n k : ℕ) where
  /-- Public transcript observed by an eavesdropper. -/
  transcript : MOBSTranscript n k
  /-- Alice's derived key `K_A = h^x(B) * A`. -/
  aliceKey : MOBSMatrix n k
  /-- Bob's derived key `K_B = h^y(A) * B`. -/
  bobKey : MOBSMatrix n k

/-- Execute one round of MOBS on public parameters `(M, σ)` and private exponents `(x, y)`
(`main.tex:53-58`). -/
def mobsRound {n k : ℕ} (M : MOBSMatrix n k) (σ : Equiv.Perm (Fin k)) (x y : ℕ) :
    MOBSRound n k :=
  let h := mobsPermMulAut n σ
  let A := revProd M h x
  let B := revProd M h y
  { transcript := ⟨M, σ, A, B⟩
    aliceKey := (h ^ x) B * A
    bobKey := (h ^ y) A * B }

/-- Alice's and Bob's derived keys in `mobsRound` are always equal (`main.tex:60-67`). -/
theorem mobsRound_aliceKey_eq_bobKey {n k : ℕ} (M : MOBSMatrix n k) (σ : Equiv.Perm (Fin k))
    (x y : ℕ) :
    (mobsRound M σ x y).aliceKey = (mobsRound M σ x y).bobKey :=
  mobs_key_agreement M σ x y

/-- Recovering the permutation `σ^x` from `h_σ^x(M)` and `M` (`main.tex:83`):
if the `k` single-bit slices of `M` are pairwise distinct, then `h_σ^x(M)` uniquely determines
the permutation `σ^x`. -/
theorem mobs_recover_perm_of_distinct_slices {n k : ℕ} {M : MOBSMatrix n k}
    (hdist : Function.Injective (fun i : Fin k ↦ pull i M))
    {σ τ : Equiv.Perm (Fin k)} {x : ℕ}
    (heq : mobsPermMulAut n τ M = (mobsPermMulAut n σ ^ x) M) :
    τ = σ ^ x := by
  have hinv : τ⁻¹ = (σ ^ x)⁻¹ := by
    ext i
    have hi : pull i (mobsPermMulAut n τ M) = pull i ((mobsPermMulAut n σ ^ x) M) :=
      congrArg (pull i) heq
    rw [pull_mobsPermMulAut, mobsPermMulAut_pow, pull_mobsPermMulAut] at hi
    exact congrArg Fin.val (hdist hi)
  exact inv_injective hinv

/-- Recovering the full shared secret key `K` from `h_σ^x(M)` when the slices of `M` are pairwise
distinct (`main.tex:83`). -/
theorem mobs_recover_key_of_distinct_slices {n k : ℕ} {M : MOBSMatrix n k}
    (hdist : Function.Injective (fun i : Fin k ↦ pull i M))
    {σ τ : Equiv.Perm (Fin k)} {x y : ℕ}
    (heq : mobsPermMulAut n τ M = (mobsPermMulAut n σ ^ x) M) :
    mobsPermMulAut n τ (revProd M (mobsPermMulAut n σ) y) *
        revProd M (mobsPermMulAut n σ) x =
      (mobsPermMulAut n σ ^ y) (revProd M (mobsPermMulAut n σ) x) *
        revProd M (mobsPermMulAut n σ) y := by
  have hτ : τ = σ ^ x := mobs_recover_perm_of_distinct_slices hdist heq
  rw [hτ, ← mobsPermMulAut_pow]
  exact mobs_key_agreement M σ x y

end Papers.arxiv_2111_05806

end
