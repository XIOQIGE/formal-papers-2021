module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Chase, Petr Lisonek, "Construction
   of APN permutations via Walsh zero spaces", arXiv:2110.15582 (v1),
   https://arxiv.org/abs/2110.15582. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.DifferentialUniformity
public import PaperLib.FieldTheory.Finite.GoldFunction
public import PaperLib.FieldTheory.Finite.SubfieldLattice

import PaperLib.FieldTheory.Finite.PowerGcd
import PaperLib.NumberTheory.GaussSum.TraceExponentialSum
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for Walsh Zero Spaces and Gold Functions

This module establishes the shared definitions and basic API for Benjamin Chase and Petr Lisoněk,
*Construction of APN permutations via Walsh zero spaces* (`arXiv:2110.15582v1`), working over any
finite field `F` of characteristic `2` equipped with `[Algebra (ZMod 2) F]`:

* `walshChar`, `walshTransform`, `IsWalshZero`: the additive trace character
  $\chi(y) = (-1)^{\mathrm{Tr}(y)}$, the Walsh transform
  $\mathcal{W}_f(a, b) = \sum_{x \in F} \chi(ax + bf(x))$, and Walsh zeros.
* `IsWZSpace`, `IntersectTrivially`: Walsh zero (WZ) spaces (Definition 2.1) and trivial
  intersection $S \cap T = \{(0, 0)\}$.
* `trivialWZSpaceLeft`, `trivialWZSpaceRight`: the trivial WZ spaces $Z_{a0}$ and $Z_{0b}$.
* `frobEquiv`, `frobPow`: the Frobenius automorphism $x \mapsto x^2$ and its integer powers
  $x \mapsto x^{2^k}$ ($k \in \mathbb{Z}$).
* `goldInvPow`, `goldFracPow`, `IsICompatible`: the inverse Gold power $x \mapsto x^{-1/(2^i+1)}$
  (extended by $0 \mapsto 0$), $x \mapsto x^{2^i/(2^i+1)}$, and $i$-compatible subspaces
  (Definition 3.2).
-/

public section

namespace Papers.arxiv_2110_15582

section BasicFieldHelpers

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma algebra_zmod_two_eq {F : Type*} [Field F] (a₁ a₂ : Algebra (ZMod 2) F) :
    a₁ = a₂ := by
  refine Algebra.algebra_ext a₁ a₂ fun x ↦ ?_
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> simp

/-- Any field carrying a `ZMod 2`-algebra structure has characteristic `2`. -/
theorem charP_two_of_algebra (F : Type*) [Field F] [Algebra (ZMod 2) F] : CharP F 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2

/-- The cardinality of a finite field `F` over `ZMod 2` equals `2 ^ Module.finrank (ZMod 2) F`. -/
theorem natCard_eq_two_pow_finrank (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    Nat.card F = 2 ^ Module.finrank (ZMod 2) F := by
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

/-- The `ZMod 2`-dimension of a finite field `F` over `ZMod 2` is positive. -/
theorem finrank_pos_of_algebra (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    0 < Module.finrank (ZMod 2) F := by
  have : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  exact Module.finrank_pos (R := ZMod 2) (M := F)

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- In any field with `[Algebra (ZMod 2) F]`, `x + x = 0`. -/
@[scoped simp]
theorem add_self_eq_zero_of_algebra (x : F) : x + x = 0 := by
  have : CharP F 2 := charP_two_of_algebra F
  exact CharTwo.add_self_eq_zero x

/-- In any field with `[Algebra (ZMod 2) F]`, `-x = x`. -/
@[scoped simp]
theorem neg_eq_self_of_algebra (x : F) : -x = x := by
  have : CharP F 2 := charP_two_of_algebra F
  exact CharTwo.neg_eq x

/-- In any field with `[Algebra (ZMod 2) F]`, `x - y = x + y`. -/
theorem sub_eq_add_of_algebra (x y : F) : x - y = x + y := by
  have : CharP F 2 := charP_two_of_algebra F
  exact CharTwo.sub_eq_add x y

/-- In any field with `[Algebra (ZMod 2) F]`, `(x + y) ^ 2 ^ k = x ^ 2 ^ k + y ^ 2 ^ k`. -/
theorem add_pow_two_pow_of_algebra (x y : F) (k : ℕ) :
    (x + y) ^ 2 ^ k = x ^ 2 ^ k + y ^ 2 ^ k := by
  have : CharP F 2 := charP_two_of_algebra F
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul]

/-- For every `x : F`, `x ^ (2 ^ Module.finrank (ZMod 2) F) = x`. -/
theorem pow_two_pow_finrank [Finite F] (x : F) :
    x ^ (2 ^ Module.finrank (ZMod 2) F) = x := by
  let _ := Fintype.ofFinite F
  rw [← natCard_eq_two_pow_finrank F, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

end BasicFieldHelpers

/-! ### 1. Walsh Character, Walsh Transform, and Walsh Zero Spaces -/

section WalshDefs

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- The additive trace character $\chi(y) = (-1)^{\mathrm{Tr}(y)} \in \mathbb{Z}$. -/
noncomputable def walshChar (y : F) : ℤ :=
  (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F y).val

/-- Definitional unfolding of `walshChar`. -/
theorem walshChar_def (y : F) :
    walshChar y = (-1 : ℤ) ^ (Algebra.trace (ZMod 2) F y).val := by rfl

/-- Evaluation of `walshChar` in terms of whether `Algebra.trace (ZMod 2) F y = 0`. -/
theorem walshChar_eq_ite (y : F) :
    walshChar y = if Algebra.trace (ZMod 2) F y = 0 then 1 else -1 := by
  rw [walshChar_def]
  generalize Algebra.trace (ZMod 2) F y = t
  fin_cases t <;> decide

/-- `walshChar 0 = 1`. -/
@[simp]
theorem walshChar_zero : walshChar (0 : F) = 1 := by
  simp [walshChar_eq_ite]

/-- `walshChar` is an additive character: $\chi(x + y) = \chi(x)\chi(y)$. -/
theorem walshChar_add (x y : F) : walshChar (x + y) = walshChar x * walshChar y := by
  simp only [walshChar_eq_ite, map_add]
  generalize Algebra.trace (ZMod 2) F x = tx
  generalize Algebra.trace (ZMod 2) F y = ty
  fin_cases tx <;> fin_cases ty <;> decide

/-- `walshChar x * walshChar x = 1`. -/
@[simp]
theorem walshChar_mul_self (x : F) : walshChar x * walshChar x = 1 := by
  rw [← walshChar_add, add_self_eq_zero_of_algebra, walshChar_zero]

/-- `walshChar x ≠ 0`. -/
theorem walshChar_ne_zero (x : F) : walshChar x ≠ 0 := by
  rw [walshChar_eq_ite]
  split_ifs <;> decide

/-- `Algebra.trace (ZMod 2) F` is invariant under squaring:
$\mathrm{Tr}(x^2) = \mathrm{Tr}(x)$. -/
theorem trace_sq [Finite F] (x : F) :
    Algebra.trace (ZMod 2) F (x ^ 2) = Algebra.trace (ZMod 2) F x := by
  have : CharP F 2 := charP_two_of_algebra F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htrace : ∀ (a : Algebra (ZMod 2) F) (y : F),
      @algebraMap (ZMod 2) F _ _ a (@Algebra.trace (ZMod 2) F _ _ a y) =
        ∑ k ∈ Finset.range (@Module.finrank (ZMod 2) F _ _ (@Algebra.toModule _ _ _ _ a)),
          y ^ 2 ^ k := by
    intro a y
    have ha : a = ZMod.algebra F 2 := algebra_zmod_two_eq a (ZMod.algebra F 2)
    subst ha
    exact FiniteField.algebraMap_trace_zmod_eq_sum_pow 2 y
  have h1 := htrace ‹Algebra (ZMod 2) F› (x ^ 2)
  have h2 := htrace ‹Algebra (ZMod 2) F› x
  apply (algebraMap (ZMod 2) F).injective
  rw [h1, h2]
  set n := Module.finrank (ZMod 2) F
  have hsq : (∑ k ∈ Finset.range n, x ^ 2 ^ k) ^ 2 = ∑ k ∈ Finset.range n, (x ^ 2) ^ 2 ^ k := by
    rw [CharTwo.sum_sq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul, ← pow_mul, mul_comm 2]
  rw [← hsq, ← h2, ← map_pow]
  congr 1
  rcases zmod_two_eq_zero_or_one (Algebra.trace (ZMod 2) F x) with ht | ht <;> simp [ht]

/-- `walshChar (x ^ 2) = walshChar x`. -/
@[simp]
theorem walshChar_sq [Finite F] (x : F) : walshChar (x ^ 2) = walshChar x := by
  rw [walshChar_def, walshChar_def, trace_sq]

/-- `Algebra.trace (ZMod 2) F (x ^ 2 ^ k) = Algebra.trace (ZMod 2) F x`. -/
@[scoped simp]
theorem trace_pow_two_pow [Finite F] (k : ℕ) (x : F) :
    Algebra.trace (ZMod 2) F (x ^ 2 ^ k) = Algebra.trace (ZMod 2) F x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, trace_sq, ih]

/-- Nondegeneracy of the absolute trace on `F` over `ZMod 2`. -/
theorem exists_trace_mul_ne_zero [Finite F] {a : F} (ha : a ≠ 0) :
    ∃ b : F, Algebra.trace (ZMod 2) F (a * b) ≠ 0 := by
  have : CharP F 2 := charP_two_of_algebra F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : ∀ (alg : Algebra (ZMod 2) F),
      ∃ b : F, @Algebra.trace (ZMod 2) F _ _ alg (a * b) ≠ 0 := by
    intro alg
    have halg : alg = ZMod.algebra F 2 := algebra_zmod_two_eq alg (ZMod.algebra F 2)
    subst halg
    exact FiniteField.exists_trace_mul_ne_zero 2 ha
  exact h ‹Algebra (ZMod 2) F›

/-- Character orthogonality for the trace character over `F`:
$\sum_{x \in F} \chi(ax)$ equals $|F|$ if $a = 0$ and $0$ if $a \ne 0$. -/
theorem sum_walshChar_mul [Fintype F] [DecidableEq F] (a : F) :
    ∑ x : F, walshChar (a * x) = if a = 0 then (Fintype.card F : ℤ) else 0 := by
  split_ifs with ha
  · simp [ha]
  · obtain ⟨b, hb'⟩ := exists_trace_mul_ne_zero ha
    have hcb : walshChar (a * b) = -1 := by
      rw [walshChar_eq_ite]
      exact ite_eq_right fun h ↦ absurd h hb'
    have hshift :
        ∑ x : F, walshChar (a * x) = ∑ x : F, walshChar (a * (x + b)) :=
      (Fintype.sum_equiv (Equiv.addRight b) (fun x ↦ walshChar (a * (x + b)))
        (fun x ↦ walshChar (a * x)) (fun _ ↦ rfl)).symm
    have hmul :
        ∑ x : F, walshChar (a * (x + b)) = walshChar (a * b) * ∑ x : F, walshChar (a * x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_add, walshChar_add, mul_comm]
    rw [hmul, hcb] at hshift
    omega

/-- The Walsh transform of `f : F → F` at `(a, b) ∈ F × F`:
$\mathcal{W}_f(a, b) = \sum_{x \in F} (-1)^{\mathrm{Tr}(ax + bf(x))}$. -/
noncomputable def walshTransform [Finite F] (f : F → F) (a b : F) : ℤ :=
  let _ := Fintype.ofFinite F
  ∑ x : F, walshChar (a * x + b * f x)

/-- Definitional unfolding of `walshTransform`. -/
theorem walshTransform_def [Finite F] (f : F → F) (a b : F) :
    walshTransform f a b =
      let _ := Fintype.ofFinite F
      ∑ x : F, walshChar (a * x + b * f x) := by rfl

/-- Evaluation of `walshTransform` with an explicit `[Fintype F]` instance. -/
theorem walshTransform_eq_sum [Fintype F] (f : F → F) (a b : F) :
    walshTransform f a b = ∑ x : F, walshChar (a * x + b * f x) := by
  rw [walshTransform_def]
  have heq : Fintype.ofFinite F = ‹Fintype F› := Subsingleton.elim _ _
  rw [heq]

/-- At `(0, 0)`, the Walsh transform equals `Nat.card F`. -/
@[simp]
theorem walshTransform_zero_zero [Finite F] (f : F → F) :
    walshTransform f 0 0 = (Nat.card F : ℤ) := by
  let _ := Fintype.ofFinite F
  rw [walshTransform_eq_sum, Nat.card_eq_fintype_card]
  simp

/-- At `(a, 0)`, the Walsh transform is `0` when `a ≠ 0`. -/
theorem walshTransform_zero_right [Finite F] (f : F → F) {a : F} (ha : a ≠ 0) :
    walshTransform f a 0 = 0 := by
  classical
  let _ := Fintype.ofFinite F
  rw [walshTransform_eq_sum]
  simpa [ha] using sum_walshChar_mul a

/-- At `(0, b)`, the Walsh transform of a bijection `f` is `0` when `b ≠ 0`. -/
theorem walshTransform_zero_left_of_bijective [Finite F] {f : F → F} (hf : Function.Bijective f)
    {b : F} (hb : b ≠ 0) : walshTransform f 0 b = 0 := by
  classical
  let _ := Fintype.ofFinite F
  rw [walshTransform_eq_sum]
  have h1 : (∑ x : F, walshChar (0 * x + b * f x)) = ∑ y : F, walshChar (b * y) := by
    simp only [zero_mul, zero_add]
    exact Fintype.sum_equiv (Equiv.ofBijective f hf) (fun x ↦ walshChar (b * f x))
      (fun y ↦ walshChar (b * y)) (fun _ ↦ rfl)
  rw [h1, sum_walshChar_mul b]
  exact ite_eq_right fun h ↦ absurd h hb

/-- `(a, b)` is a Walsh zero of `f` if `walshTransform f a b = 0`. -/
def IsWalshZero [Finite F] (f : F → F) (a b : F) : Prop :=
  walshTransform f a b = 0

/-- Definitional unfolding of `IsWalshZero`. -/
theorem isWalshZero_def [Finite F] (f : F → F) (a b : F) :
    IsWalshZero f a b = (walshTransform f a b = 0) := by rfl

/-- `IsWalshZero` iff `walshTransform f a b = 0`. -/
@[simp]
theorem isWalshZero_iff [Finite F] {f : F → F} {a b : F} :
    IsWalshZero f a b ↔ walshTransform f a b = 0 := by exact Iff.rfl

/-- `(0, 0)` is never a Walsh zero. -/
theorem not_isWalshZero_zero_zero [Finite F] (f : F → F) : ¬ IsWalshZero f 0 0 := by
  rw [isWalshZero_iff, walshTransform_zero_zero]
  exact Nat.cast_ne_zero.mpr (Nat.card_pos.ne')

/-- Adding a constant to `f` preserves Walsh zeros. -/
theorem isWalshZero_add_const [Finite F] (f : F → F) (c a b : F) :
    IsWalshZero (fun x ↦ f x + c) a b ↔ IsWalshZero f a b := by
  let _ := Fintype.ofFinite F
  rw [isWalshZero_iff, isWalshZero_iff, walshTransform_eq_sum, walshTransform_eq_sum]
  have h :
      ∑ x : F, walshChar (a * x + b * (f x + c)) =
        walshChar (b * c) * ∑ x : F, walshChar (a * x + b * f x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_add, ← add_assoc, walshChar_add, mul_comm]
  rw [h, mul_eq_zero]
  simp [walshChar_ne_zero]

/-- **Definition 2.1**: an `𝔽₂`-linear subspace `S ≤ F × F` is a *Walsh zero space* (WZ space)
of `f : F → F` if `dim_{𝔽₂} S = dim_{𝔽₂} F` and every nonzero element of `S` is a Walsh zero
of `f`. -/
def IsWZSpace [Finite F] (f : F → F) (S : Submodule (ZMod 2) (F × F)) : Prop :=
  Module.finrank (ZMod 2) S = Module.finrank (ZMod 2) F ∧
    ∀ p ∈ S, p ≠ (0, 0) → IsWalshZero f p.1 p.2

/-- Definitional unfolding of `IsWZSpace`. -/
theorem isWZSpace_def [Finite F] (f : F → F) (S : Submodule (ZMod 2) (F × F)) :
    IsWZSpace f S =
      (Module.finrank (ZMod 2) S = Module.finrank (ZMod 2) F ∧
        ∀ p ∈ S, p ≠ (0, 0) → IsWalshZero f p.1 p.2) := by rfl

/-- Characterization of `IsWZSpace`. -/
@[simp]
theorem isWZSpace_iff [Finite F] {f : F → F} {S : Submodule (ZMod 2) (F × F)} :
    IsWZSpace f S ↔
      Module.finrank (ZMod 2) S = Module.finrank (ZMod 2) F ∧
        ∀ p ∈ S, p ≠ (0, 0) → IsWalshZero f p.1 p.2 := by exact Iff.rfl

/-- Adding a constant to `f` preserves WZ spaces. -/
theorem isWZSpace_add_const [Finite F] (f : F → F) (c : F)
    (S : Submodule (ZMod 2) (F × F)) :
    IsWZSpace (fun x ↦ f x + c) S ↔ IsWZSpace f S := by
  simp only [isWZSpace_iff, isWalshZero_add_const]

/-- Two subspaces `S, T ≤ F × F` *intersect trivially* if `S ∩ T = {(0, 0)}`, i.e., `S ⊓ T = ⊥`. -/
def IntersectTrivially (S T : Submodule (ZMod 2) (F × F)) : Prop :=
  S ⊓ T = ⊥

/-- Definitional unfolding of `IntersectTrivially`. -/
theorem intersectTrivially_def (S T : Submodule (ZMod 2) (F × F)) :
    IntersectTrivially S T = (S ⊓ T = ⊥) := by rfl

/-- Characterization of `IntersectTrivially`. -/
@[simp]
theorem intersectTrivially_iff {S T : Submodule (ZMod 2) (F × F)} :
    IntersectTrivially S T ↔ S ⊓ T = ⊥ := by exact Iff.rfl

/-- Elementwise characterization of `IntersectTrivially`. -/
theorem intersectTrivially_iff_forall {S T : Submodule (ZMod 2) (F × F)} :
    IntersectTrivially S T ↔ ∀ p : F × F, p ∈ S → p ∈ T → p = 0 := by
  rw [intersectTrivially_iff, Submodule.eq_bot_iff]
  constructor
  · intro h p hpS hpT
    exact h p ⟨hpS, hpT⟩
  · intro h p hp
    exact h p hp.1 hp.2

end WalshDefs

section TrivialWZSpaces

/-- The trivial WZ space $Z_{a0} = \{(a, 0) : a \in F\}$. -/
def trivialWZSpaceLeft (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    Submodule (ZMod 2) (F × F) :=
  LinearMap.range (LinearMap.inl (ZMod 2) F F)

/-- Definitional unfolding of `trivialWZSpaceLeft`. -/
theorem trivialWZSpaceLeft_def (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    trivialWZSpaceLeft F = LinearMap.range (LinearMap.inl (ZMod 2) F F) := by rfl

/-- Membership in `trivialWZSpaceLeft`. -/
@[simp]
theorem mem_trivialWZSpaceLeft {F : Type*} [Field F] [Algebra (ZMod 2) F] {p : F × F} :
    p ∈ trivialWZSpaceLeft F ↔ p.2 = 0 := by
  rw [trivialWZSpaceLeft_def, LinearMap.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    rfl
  · intro hp
    exact ⟨p.1, Prod.ext rfl hp.symm⟩

/-- The trivial WZ space $Z_{0b} = \{(0, b) : b \in F\}$. -/
def trivialWZSpaceRight (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    Submodule (ZMod 2) (F × F) :=
  LinearMap.range (LinearMap.inr (ZMod 2) F F)

/-- Definitional unfolding of `trivialWZSpaceRight`. -/
theorem trivialWZSpaceRight_def (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    trivialWZSpaceRight F = LinearMap.range (LinearMap.inr (ZMod 2) F F) := by rfl

/-- Membership in `trivialWZSpaceRight`. -/
@[simp]
theorem mem_trivialWZSpaceRight {F : Type*} [Field F] [Algebra (ZMod 2) F] {p : F × F} :
    p ∈ trivialWZSpaceRight F ↔ p.1 = 0 := by
  rw [trivialWZSpaceRight_def, LinearMap.mem_range]
  constructor
  · rintro ⟨b, rfl⟩
    rfl
  · intro hp
    exact ⟨p.2, Prod.ext hp.symm rfl⟩

/-- `Z_{a0}` is a WZ space for every function `f : F → F`. -/
theorem isWZSpace_trivialWZSpaceLeft {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    (f : F → F) : IsWZSpace f (trivialWZSpaceLeft F) := by
  rw [isWZSpace_iff]
  refine ⟨?_, fun p hp hp0 ↦ ?_⟩
  · rw [trivialWZSpaceLeft_def]
    exact LinearMap.finrank_range_of_inj (fun _ _ h ↦ congrArg Prod.fst h)
  · rw [mem_trivialWZSpaceLeft] at hp
    have ha : p.1 ≠ 0 := fun h ↦ hp0 (Prod.ext h hp)
    rw [isWalshZero_iff, hp]
    exact walshTransform_zero_right f ha

/-- `Z_{0b}` is a WZ space for every bijection `f : F → F`. -/
theorem isWZSpace_trivialWZSpaceRight {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {f : F → F} (hf : Function.Bijective f) : IsWZSpace f (trivialWZSpaceRight F) := by
  rw [isWZSpace_iff]
  refine ⟨?_, fun p hp hp0 ↦ ?_⟩
  · rw [trivialWZSpaceRight_def]
    exact LinearMap.finrank_range_of_inj (fun _ _ h ↦ congrArg Prod.snd h)
  · rw [mem_trivialWZSpaceRight] at hp
    have hb : p.2 ≠ 0 := fun h ↦ hp0 (Prod.ext hp h)
    rw [isWalshZero_iff, hp]
    exact walshTransform_zero_left_of_bijective hf hb

/-- The two trivial WZ spaces `Z_{a0}` and `Z_{0b}` intersect trivially. -/
theorem intersectTrivially_trivialWZSpaces (F : Type*) [Field F] [Algebra (ZMod 2) F] :
    IntersectTrivially (trivialWZSpaceLeft F) (trivialWZSpaceRight F) := by
  rw [intersectTrivially_iff_forall]
  intro p hpL hpR
  exact Prod.ext (mem_trivialWZSpaceRight.mp hpR) (mem_trivialWZSpaceLeft.mp hpL)

end TrivialWZSpaces

/-! ### 2. Frobenius Integer Powers -/

section Frobenius

/-- The Frobenius `ZMod 2`-algebra automorphism $x \mapsto x^2$ on a finite field `F` of
characteristic `2`. -/
noncomputable def frobEquiv (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] :
    F ≃ₐ[ZMod 2] F := by
  have : CharP F 2 := charP_two_of_algebra F
  let φ : F →ₐ[ZMod 2] F :=
    { toFun := fun x ↦ x ^ 2
      map_one' := one_pow 2
      map_mul' := fun x y ↦ mul_pow x y 2
      map_zero' := zero_pow two_ne_zero
      map_add' := fun x y ↦ CharTwo.add_sq x y
      commutes' := fun r ↦ by
        rw [← map_pow]
        congr 1
        rcases zmod_two_eq_zero_or_one r with rfl | rfl <;> simp }
  exact AlgEquiv.ofBijective φ (Finite.injective_iff_bijective.mp φ.toRingHom.injective)

/-- Integer powers of the Frobenius automorphism: `frobPow F k` acts as $x \mapsto x^{2^k}$ for
every $k \in \mathbb{Z}$. -/
noncomputable def frobPow (F : Type*) [Field F] [Finite F] [Algebra (ZMod 2) F] (k : ℤ) :
    F ≃ₐ[ZMod 2] F :=
  (frobEquiv F) ^ k

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

/-- Application of `frobEquiv`. -/
@[simp]
theorem frobEquiv_apply (x : F) : frobEquiv F x = x ^ 2 := by rfl

/-- Definitional unfolding of `frobPow`. -/
theorem frobPow_def (k : ℤ) : frobPow F k = (frobEquiv F) ^ k := by rfl

/-- `frobPow F 0 = 1`. -/
@[simp]
theorem frobPow_zero (x : F) : frobPow F 0 x = x := by
  simp [frobPow_def]

/-- `frobPow F 1 x = x ^ 2`. -/
@[simp]
theorem frobPow_one (x : F) : frobPow F 1 x = x ^ 2 := by
  simp [frobPow_def]

/-- Composition of `frobPow` adds exponents. -/
theorem frobPow_add (k l : ℤ) (x : F) :
    frobPow F (k + l) x = frobPow F k (frobPow F l x) := by
  rw [frobPow_def, frobPow_def, frobPow_def, zpow_add]
  rfl

/-- Inverse of `frobPow F k` is `frobPow F (-k)`. -/
@[simp]
theorem frobPow_neg_apply (k : ℤ) (x : F) :
    frobPow F (-k) (frobPow F k x) = x := by
  rw [← frobPow_add, neg_add_cancel, frobPow_zero]

/-- `frobPow F k (frobPow F (-k) x) = x`. -/
@[simp]
theorem frobPow_apply_neg (k : ℤ) (x : F) :
    frobPow F k (frobPow F (-k) x) = x := by
  rw [← frobPow_add, add_neg_cancel, frobPow_zero]

/-- On nonnegative integer exponents, `frobPow F (k : ℤ) x = x ^ 2 ^ k`. -/
@[simp]
theorem frobPow_natCast (k : ℕ) (x : F) : frobPow F (k : ℤ) x = x ^ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_comm, frobPow_add, frobPow_one, ih, ← pow_mul, ← pow_succ]

/-- The Frobenius automorphism has order dividing `[F : 𝔽₂]`. -/
theorem frobPow_finrank (x : F) :
    frobPow F (Module.finrank (ZMod 2) F : ℤ) x = x := by
  rw [frobPow_natCast, pow_two_pow_finrank]

/-- `Algebra.trace (ZMod 2) F` is invariant under every integer Frobenius power `frobPow F k`. -/
@[simp]
theorem trace_frobPow (k : ℤ) (x : F) :
    Algebra.trace (ZMod 2) F (frobPow F k x) = Algebra.trace (ZMod 2) F x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, frobPow_add, frobPow_one, trace_sq, ih]
  | pred k ih =>
    have h := trace_sq (frobPow F (-↑k - 1) x)
    rw [← frobPow_one, ← frobPow_add, show (1 : ℤ) + (-↑k - 1) = -↑k by ring] at h
    exact h.symm.trans ih

/-- `frobPow F k` preserves every Frobenius-power subfield `IntermediateField.frobeniusPow`. -/
theorem frobPow_mem_frobeniusPow {m : ℕ} {x : F}
    (hx : x ∈ IntermediateField.frobeniusPow (ZMod 2) F m) (k : ℤ) :
    frobPow F k x ∈ IntermediateField.frobeniusPow (ZMod 2) F m := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod] at hx ⊢
  rw [← map_pow, hx]

end Frobenius

/-! ### 3. Inverse Gold Powers and `i`-Compatible Subspaces -/

section GoldPowerDefs

variable {F : Type*} [Field F]

/-- The inverse-Gold power map $x \mapsto x^{-\frac{1}{2^i+1}}$ on `F`, sending $0 \mapsto 0$
(matching `main.tex:376-380`). When `[F : 𝔽₂]` is odd, this is the exact bijection satisfying
`(goldInvPow i x) ^ (2 ^ i + 1) = x⁻¹`. -/
noncomputable def goldInvPow (i : ℕ) (x : F) : F :=
  Function.invFun (FiniteField.goldFunction (F := F) i) x⁻¹

/-- Definitional unfolding of `goldInvPow`. -/
theorem goldInvPow_def (i : ℕ) (x : F) :
    goldInvPow i x = Function.invFun (FiniteField.goldFunction (F := F) i) x⁻¹ := by rfl

/-- The fractional Gold power $x^{\frac{2^i}{2^i+1}} = x \cdot x^{-\frac{1}{2^i+1}}$ on `F`
(used in Proposition 5.3). -/
noncomputable def goldFracPow (i : ℕ) (x : F) : F :=
  x * goldInvPow i x

/-- Definitional unfolding of `goldFracPow`. -/
theorem goldFracPow_def (i : ℕ) (x : F) :
    goldFracPow i x = x * goldInvPow i x := by rfl

/-- **Definition 3.2**: an additive (`𝔽₂`-linear) subspace `S ≤ F` is *$i$-compatible* if the
image `S ^ (-1/(2^i + 1))` is also an `𝔽₂`-linear subspace of `F`. -/
def IsICompatible [Algebra (ZMod 2) F] (i : ℕ) (S : Submodule (ZMod 2) F) : Prop :=
  ∃ T : Submodule (ZMod 2) F, (T : Set F) = goldInvPow i '' (S : Set F)

/-- Definitional unfolding of `IsICompatible`. -/
theorem isICompatible_def [Algebra (ZMod 2) F] (i : ℕ) (S : Submodule (ZMod 2) F) :
    IsICompatible i S =
      (∃ T : Submodule (ZMod 2) F, (T : Set F) = goldInvPow i '' (S : Set F)) := by rfl

/-- Characterization of `IsICompatible`. -/
theorem isICompatible_iff [Algebra (ZMod 2) F] {i : ℕ} {S : Submodule (ZMod 2) F} :
    IsICompatible i S ↔
      ∃ T : Submodule (ZMod 2) F, (T : Set F) = goldInvPow i '' (S : Set F) := by exact Iff.rfl

end GoldPowerDefs

section GoldPowerProps

variable {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]

/-- For odd `[F : 𝔽₂]`, the Gold monomial $x \mapsto x^{2^i + 1}$ is bijective on `F` for every
`i : ℕ`. -/
theorem bijective_goldFunction_of_odd (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) :
    Function.Bijective (FiniteField.goldFunction (F := F) i) := by
  have hd : 0 < 2 ^ i + 1 := Nat.succ_pos _
  change Function.Bijective (fun x : F ↦ x ^ (2 ^ i + 1))
  rw [FiniteField.bijective_pow_iff_isCoprime hd, natCard_eq_two_pow_finrank F]
  set n := Module.finrank (ZMod 2) F
  have hn_pos : 0 < n := finrank_pos_of_algebra F
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [pow_zero]
    change Nat.Coprime 2 (2 ^ n - 1)
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have heven : 2 ∣ 2 ^ n := dvd_pow_self 2 hn_pos.ne'
    have hndvd : ¬ 2 ∣ (2 ^ n - 1) := by
      rcases heven with ⟨t, ht⟩
      omega
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hndvd
  · rw [Nat.Coprime, Nat.gcd_two_pow_add_one_two_pow_sub_one_eq_div (Nat.pos_of_ne_zero hi0) hn_pos]
    have hcop2 : Nat.Coprime 2 n := by
      rcases hn with ⟨m, hm⟩
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    have hgcd : Nat.gcd (2 * i) n = Nat.gcd i n :=
      hcop2.gcd_mul_left_cancel i
    rw [hgcd]
    have hgpos : 0 < Nat.gcd i n := Nat.gcd_pos_of_pos_right i hn_pos
    have hpow : 1 < 2 ^ Nat.gcd i n := Nat.one_lt_pow hgpos.ne' (by decide)
    exact Nat.div_self (by omega)

/-- When `[F : 𝔽₂]` is odd, `(goldInvPow i x) ^ (2 ^ i + 1) = x⁻¹` for all `x : F`. -/
@[simp]
theorem goldInvPow_pow_gold (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) (x : F) :
    (goldInvPow i x) ^ (2 ^ i + 1) = x⁻¹ :=
  Function.rightInverse_invFun (bijective_goldFunction_of_odd hn i).surjective x⁻¹

/-- When `[F : 𝔽₂]` is odd, `goldInvPow i (x ^ (2 ^ i + 1)) = x⁻¹` for all `x : F`. -/
@[simp]
theorem goldInvPow_gold (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) (x : F) :
    goldInvPow i (x ^ (2 ^ i + 1)) = x⁻¹ := by
  have hbij := bijective_goldFunction_of_odd (F := F) hn i
  apply hbij.injective
  simp only [FiniteField.goldFunction_apply, goldInvPow_pow_gold hn, inv_pow]

/-- `goldInvPow i 0 = 0` when `[F : 𝔽₂]` is odd. -/
@[simp]
theorem goldInvPow_zero (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) :
    goldInvPow i (0 : F) = 0 := by
  have h := goldInvPow_gold (F := F) hn i 0
  rwa [zero_pow (Nat.succ_ne_zero _), inv_zero] at h

/-- `goldInvPow i 1 = 1` when `[F : 𝔽₂]` is odd. -/
@[simp]
theorem goldInvPow_one (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) :
    goldInvPow i (1 : F) = 1 := by
  have h := goldInvPow_gold (F := F) hn i 1
  rwa [one_pow, inv_one] at h

/-- `goldInvPow i` is multiplicative when `[F : 𝔽₂]` is odd. -/
theorem goldInvPow_mul (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) (x y : F) :
    goldInvPow i (x * y) = goldInvPow i x * goldInvPow i y := by
  apply (bijective_goldFunction_of_odd (F := F) hn i).injective
  simp only [FiniteField.goldFunction_apply, mul_pow, goldInvPow_pow_gold hn, mul_inv]

/-- `goldInvPow i` commutes with inversion when `[F : 𝔽₂]` is odd. -/
theorem goldInvPow_inv (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) (x : F) :
    goldInvPow i x⁻¹ = (goldInvPow i x)⁻¹ := by
  apply (bijective_goldFunction_of_odd (F := F) hn i).injective
  simp only [FiniteField.goldFunction_apply, inv_pow, goldInvPow_pow_gold hn, inv_inv]

/-- `goldInvPow i` commutes with integer Frobenius powers when `[F : 𝔽₂]` is odd. -/
theorem goldInvPow_frobPow (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) (k : ℤ) (x : F) :
    goldInvPow i (frobPow F k x) = frobPow F k (goldInvPow i x) := by
  apply (bijective_goldFunction_of_odd (F := F) hn i).injective
  simp only [FiniteField.goldFunction_apply, goldInvPow_pow_gold hn, ← map_pow, ← map_inv₀]

/-- `goldInvPow i` is bijective on `F` when `[F : 𝔽₂]` is odd. -/
theorem bijective_goldInvPow (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) :
    Function.Bijective (goldInvPow (F := F) i) := by
  let e := Equiv.ofBijective _ (bijective_goldFunction_of_odd (F := F) hn i)
  have h1 : Function.Bijective e.symm := e.symm.bijective
  have h2 : Function.Bijective (Inv.inv : F → F) := (Equiv.inv F).bijective
  have heq : (goldInvPow (F := F) i) = e.symm ∘ Inv.inv := by
    funext x
    apply (bijective_goldFunction_of_odd (F := F) hn i).injective
    change (goldInvPow i x) ^ (2 ^ i + 1) = e (e.symm x⁻¹)
    rw [goldInvPow_pow_gold hn, e.apply_symm_apply]
  rw [heq]
  exact h1.comp h2

/-- `goldInvPow i x = 0 ↔ x = 0` when `[F : 𝔽₂]` is odd. -/
@[simp]
theorem goldInvPow_eq_zero_iff (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) {x : F} :
    goldInvPow i x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have h := congrArg (fun y : F ↦ y ^ (2 ^ i + 1)) hx
    rw [goldInvPow_pow_gold hn, zero_pow (Nat.succ_ne_zero _)] at h
    exact inv_eq_zero.mp h
  · rintro rfl
    exact goldInvPow_zero hn i

/-- When `[F : 𝔽₂]` is odd, `(goldFracPow i x) ^ (2 ^ i + 1) = x ^ 2 ^ i`. -/
theorem goldFracPow_pow_gold (hn : Odd (Module.finrank (ZMod 2) F)) (i : ℕ) (x : F) :
    (goldFracPow i x) ^ (2 ^ i + 1) = x ^ 2 ^ i := by
  rw [goldFracPow_def, mul_pow, goldInvPow_pow_gold hn]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zero_pow (Nat.succ_ne_zero _), zero_pow (pow_ne_zero i two_ne_zero)]
  · rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx, mul_one]

/-- An additive subspace `S` is `i`-compatible (for odd `[F : 𝔽₂]`) iff its image under
`goldInvPow i` is closed under addition. -/
theorem isICompatible_iff_add_mem (hn : Odd (Module.finrank (ZMod 2) F))
    {i : ℕ} {S : Submodule (ZMod 2) F} :
    IsICompatible i S ↔
      ∀ x ∈ S, ∀ y ∈ S, goldInvPow i x + goldInvPow i y ∈ goldInvPow i '' (S : Set F) := by
  constructor
  · rintro ⟨T, hT⟩ x hx y hy
    have hx' : goldInvPow i x ∈ T := by rw [← SetLike.mem_coe, hT]; exact ⟨x, hx, rfl⟩
    have hy' : goldInvPow i y ∈ T := by rw [← SetLike.mem_coe, hT]; exact ⟨y, hy, rfl⟩
    have hxy := T.add_mem hx' hy'
    rwa [← SetLike.mem_coe, hT] at hxy
  · intro hadd
    refine ⟨{
      carrier := goldInvPow i '' (S : Set F)
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact hadd x hx y hy
      zero_mem' := ⟨0, S.zero_mem, goldInvPow_zero hn i⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        rcases zmod_two_eq_zero_or_one c with rfl | rfl
        · rw [zero_smul]
          exact ⟨0, S.zero_mem, goldInvPow_zero hn i⟩
        · rw [one_smul]
          exact ⟨x, hx, rfl⟩
    }, rfl⟩

end GoldPowerProps

end Papers.arxiv_2110_15582
