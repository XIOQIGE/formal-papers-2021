module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Siamak F. Shahandashti, "Cryptanalysis of Semidirect Product Key Exchange Using Matrices Over
   Non-Commutative Rings", arXiv:2105.07692, https://arxiv.org/abs/2105.07692. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Submonoid.Operations

/-!
# Matrix Action Key Exchange (MAKE)

This module formalizes Section 2 (*Matrix Action Key Exchange (MAKE)*) and the telescoping
identity of Section 3 of Christopher Battarbee, Delaram Kahrobaei, and Siamak F. Shahandashti,
*Cryptanalysis of Semidirect Product Key Exchange Using Matrices Over Non-Commutative Rings*
(`arXiv:2105.07692`, `main.tex`).

## Main definitions

* `Papers.arxiv_2105_07692.makeSum`: the MAKE partial sum
  $\sum_{i=0}^{x-1} H_1^i M H_2^i$ over an arbitrary semiring $R$.
* `Papers.arxiv_2105_07692.MakeSemidirect`: the semidirect product of the additive group
  $(M_n(R), +)$ by the commutative cyclic submonoid $S = \{(H_1^i, H_2^i) : i \in \mathbb{N}\}$
  acting via $(H_1^i, H_2^i) \cdot M = H_1^i M H_2^i$.
* `Papers.arxiv_2105_07692.makeAction`: the monoid action of $S$ on $(M_n(R), +)$ by additive
  endomorphisms.
* `Papers.arxiv_2105_07692.makeKeyAlice` and `Papers.arxiv_2105_07692.makeKeyBob`: Alice's
  and Bob's derived keys $K_A = H_1^x B H_2^x + A$ and $K_B = H_1^y A H_2^y + B$.

## Main results

* `Papers.arxiv_2105_07692.makeGen_pow`: exponentiation in the MAKE semidirect product,
  $(M, (H_1, H_2))^x = \bigl(\sum_{i=0}^{x-1} H_1^i M H_2^i, (H_1^x, H_2^x)\bigr)$
  (`main.tex:51`).
* `Papers.arxiv_2105_07692.make_key_agreement`: Alice and Bob derive the same shared key
  $K_A = K_B$ (`main.tex:61-68`).
* `Papers.arxiv_2105_07692.make_telescoping`: the telescoping identity
  $H_1 A H_2 + M - A = H_1^x M H_2^x$ (`main.tex:76`).
-/

public section

namespace Papers.arxiv_2105_07692

section MakeSum

variable {R : Type*} [Semiring R] {n : ℕ}

/-- The MAKE transmitted value $\sum_{i=0}^{x-1} H_1^i M H_2^i$ corresponding to public matrices
`H₁`, `H₂`, `M` and secret exponent `x : ℕ` (`main.tex:51`, `main.tex:61`). -/
def makeSum (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x : ℕ) : Matrix (Fin n) (Fin n) R :=
  ∑ i ∈ Finset.range x, H₁ ^ i * M * H₂ ^ i

@[simp]
theorem makeSum_zero (H₁ H₂ M : Matrix (Fin n) (Fin n) R) : makeSum H₁ H₂ M 0 = 0 := by
  simp [makeSum]

@[simp]
theorem makeSum_one (H₁ H₂ M : Matrix (Fin n) (Fin n) R) : makeSum H₁ H₂ M 1 = M := by
  simp [makeSum]

theorem makeSum_succ (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    makeSum H₁ H₂ M (x + 1) = makeSum H₁ H₂ M x + H₁ ^ x * M * H₂ ^ x := by
  simp [makeSum, Finset.sum_range_succ]

theorem makeSum_succ' (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    makeSum H₁ H₂ M (x + 1) = H₁ * makeSum H₁ H₂ M x * H₂ + M := by
  unfold makeSum
  rw [Finset.sum_range_succ', pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ', pow_succ]
  simp only [Matrix.mul_assoc]

theorem mul_makeSum_mul (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x y : ℕ) :
    H₁ ^ x * makeSum H₁ H₂ M y * H₂ ^ x =
      ∑ i ∈ Finset.range y, H₁ ^ (x + i) * M * H₂ ^ (x + i) := by
  unfold makeSum
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_add, add_comm x i, pow_add]
  simp only [Matrix.mul_assoc]

theorem makeSum_add (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x y : ℕ) :
    makeSum H₁ H₂ M (x + y) = makeSum H₁ H₂ M x + H₁ ^ x * makeSum H₁ H₂ M y * H₂ ^ x := by
  unfold makeSum
  rw [Finset.sum_range_add]
  congr 1
  exact (mul_makeSum_mul H₁ H₂ M x y).symm

/-- Any ring homomorphism between matrix rings commutes with `makeSum`. -/
theorem map_makeSum {S : Type*} [Semiring S] {k : ℕ}
    (ψ : Matrix (Fin n) (Fin n) R →+* Matrix (Fin k) (Fin k) S)
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    ψ (makeSum H₁ H₂ M x) = makeSum (ψ H₁) (ψ H₂) (ψ M) x := by
  unfold makeSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow]

end MakeSum

section SemidirectProduct

variable {R : Type*} [Semiring R] {n : ℕ}

/-- The cyclic submonoid $S = \{(H_1^i, H_2^i) : i \in \mathbb{N}\}$ inside
$M_n(R) \times M_n(R)$ generated by `(H₁, H₂)` (`main.tex:48`). -/
abbrev MakeCyclicSubmonoid (H₁ H₂ : Matrix (Fin n) (Fin n) R) :
    Submonoid (Matrix (Fin n) (Fin n) R × Matrix (Fin n) (Fin n) R) :=
  Submonoid.powers (H₁, H₂)

/-- The generator `(H₁, H₂)` viewed as an element of `MakeCyclicSubmonoid H₁ H₂`. -/
def makeCyclicGen (H₁ H₂ : Matrix (Fin n) (Fin n) R) : MakeCyclicSubmonoid H₁ H₂ :=
  ⟨(H₁, H₂), Submonoid.mem_powers (H₁, H₂)⟩

@[simp]
theorem makeCyclicGen_val (H₁ H₂ : Matrix (Fin n) (Fin n) R) :
    (makeCyclicGen H₁ H₂).val = (H₁, H₂) := by
  rfl

/-- The `x`-th power of the generator `(H₁, H₂)` in `MakeCyclicSubmonoid H₁ H₂` has underlying
value `(H₁ ^ x, H₂ ^ x)` (`main.tex:48-51`). -/
theorem makeCyclicGen_pow_val (H₁ H₂ : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    ((makeCyclicGen H₁ H₂) ^ x).val = (H₁ ^ x, H₂ ^ x) := by
  simp [SubmonoidClass.coe_pow, makeCyclicGen_val, Prod.pow_mk]

/-- The additive endomorphism action $(H_1^i, H_2^i) \cdot M = H_1^i M H_2^i$ of the cyclic
submonoid `MakeCyclicSubmonoid H₁ H₂` on the additive group $M_n(R)$ (`main.tex:48`). -/
def makeAction (H₁ H₂ : Matrix (Fin n) (Fin n) R) (s : MakeCyclicSubmonoid H₁ H₂) :
    Matrix (Fin n) (Fin n) R →+ Matrix (Fin n) (Fin n) R where
  toFun M := s.val.1 * M * s.val.2
  map_zero' := by simp
  map_add' M₁ M₂ := by simp [Matrix.mul_add, Matrix.add_mul]

theorem makeAction_apply (H₁ H₂ : Matrix (Fin n) (Fin n) R)
    (s : MakeCyclicSubmonoid H₁ H₂) (M : Matrix (Fin n) (Fin n) R) :
    makeAction H₁ H₂ s M = s.val.1 * M * s.val.2 := by
  rfl

/-- The identity `(1, 1)` of `MakeCyclicSubmonoid H₁ H₂` acts trivially (`main.tex:39, 48`). -/
@[simp]
theorem makeAction_one (H₁ H₂ : Matrix (Fin n) (Fin n) R) (M : Matrix (Fin n) (Fin n) R) :
    makeAction H₁ H₂ 1 M = M := by
  rw [makeAction_apply]
  simp

/-- Because `MakeCyclicSubmonoid H₁ H₂` is commutative (cyclic), `makeAction` satisfies the
multiplicative action law `s • (t • M) = (s * t) • M` (`main.tex:48` and Footnote 1). -/
theorem makeAction_mul (H₁ H₂ : Matrix (Fin n) (Fin n) R)
    (s t : MakeCyclicSubmonoid H₁ H₂) (M : Matrix (Fin n) (Fin n) R) :
    makeAction H₁ H₂ s (makeAction H₁ H₂ t M) = makeAction H₁ H₂ (s * t) M := by
  rcases s with ⟨⟨s₁, s₂⟩, i, hi⟩
  rcases t with ⟨⟨t₁, t₂⟩, j, hj⟩
  have hs₁ : s₁ = H₁ ^ i := (congrArg Prod.fst hi).symm
  have hs₂ : s₂ = H₂ ^ i := (congrArg Prod.snd hi).symm
  have ht₁ : t₁ = H₁ ^ j := (congrArg Prod.fst hj).symm
  have ht₂ : t₂ = H₂ ^ j := (congrArg Prod.snd hj).symm
  subst hs₁ hs₂ ht₁ ht₂
  simp only [makeAction_apply, Submonoid.coe_mul, Prod.fst_mul, Prod.snd_mul,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (H₁ ^ i), ← pow_add, ← pow_add, add_comm j i, pow_add, pow_add,
    Matrix.mul_assoc]

/-- The MAKE semidirect product of the additive group $(M_n(R), +)$ by the cyclic submonoid
`MakeCyclicSubmonoid H₁ H₂`, with multiplication
`(M, s) * (M', t) = (t.1 * M * t.2 + M', s * t)` (`main.tex:48-49`). -/
@[ext]
structure MakeSemidirect (H₁ H₂ : Matrix (Fin n) (Fin n) R) where
  /-- The additive matrix component in $M_n(R)$. -/
  mat : Matrix (Fin n) (Fin n) R
  /-- The cyclic semigroup component in $S = \{(H_1^i, H_2^i) : i \in \mathbb{N}\}$. -/
  op : MakeCyclicSubmonoid H₁ H₂

private theorem makeCyclicSubmonoid_mul_comm (H₁ H₂ : Matrix (Fin n) (Fin n) R)
    (s t : MakeCyclicSubmonoid H₁ H₂) : s * t = t * s := by
  rcases s with ⟨_, i, rfl⟩
  rcases t with ⟨_, j, rfl⟩
  ext1
  change (H₁, H₂) ^ i * (H₁, H₂) ^ j = (H₁, H₂) ^ j * (H₁, H₂) ^ i
  rw [← pow_add, ← pow_add, add_comm]

instance (H₁ H₂ : Matrix (Fin n) (Fin n) R) : Monoid (MakeSemidirect H₁ H₂) where
  mul a b := ⟨makeAction H₁ H₂ b.op a.mat + b.mat, a.op * b.op⟩
  one := ⟨0, 1⟩
  mul_assoc a b c := by
    ext : 1
    · change makeAction H₁ H₂ c.op (makeAction H₁ H₂ b.op a.mat + b.mat) + c.mat =
        makeAction H₁ H₂ (b.op * c.op) a.mat + (makeAction H₁ H₂ c.op b.mat + c.mat)
      rw [map_add, makeAction_mul, add_assoc, makeCyclicSubmonoid_mul_comm H₁ H₂ c.op b.op]
    · exact mul_assoc a.op b.op c.op
  one_mul a := by
    ext : 1
    · change makeAction H₁ H₂ a.op 0 + a.mat = a.mat
      rw [map_zero, zero_add]
    · exact one_mul a.op
  mul_one a := by
    ext : 1
    · change makeAction H₁ H₂ 1 a.mat + 0 = a.mat
      rw [makeAction_one, add_zero]
    · exact mul_one a.op

@[simp]
theorem makeSemidirect_mul_mat (H₁ H₂ : Matrix (Fin n) (Fin n) R)
    (a b : MakeSemidirect H₁ H₂) :
    (a * b).mat = b.op.val.1 * a.mat * b.op.val.2 + b.mat := by
  rfl

@[simp]
theorem makeSemidirect_mul_op (H₁ H₂ : Matrix (Fin n) (Fin n) R)
    (a b : MakeSemidirect H₁ H₂) :
    (a * b).op = a.op * b.op := by
  rfl

@[simp]
theorem makeSemidirect_one_mat (H₁ H₂ : Matrix (Fin n) (Fin n) R) :
    (1 : MakeSemidirect H₁ H₂).mat = 0 := by
  rfl

@[simp]
theorem makeSemidirect_one_op (H₁ H₂ : Matrix (Fin n) (Fin n) R) :
    (1 : MakeSemidirect H₁ H₂).op = 1 := by
  rfl

/-- The public generator `(M, (H₁, H₂))` in `MakeSemidirect H₁ H₂` (`main.tex:51`). -/
def makeGen (H₁ H₂ M : Matrix (Fin n) (Fin n) R) : MakeSemidirect H₁ H₂ :=
  ⟨M, makeCyclicGen H₁ H₂⟩

/-- Exponentiation formula in the MAKE semidirect product (`main.tex:51`):
$(M, (H_1, H_2))^x = \bigl(\sum_{i=0}^{x-1} H_1^i M H_2^i, (H_1^x, H_2^x)\bigr)$. -/
theorem makeGen_pow (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    (makeGen H₁ H₂ M) ^ x = ⟨makeSum H₁ H₂ M x, (makeCyclicGen H₁ H₂) ^ x⟩ := by
  induction x with
  | zero =>
    ext : 1 <;> simp [makeSum]
  | succ x ih =>
    rw [pow_succ, ih]
    ext : 1
    · simp only [makeSemidirect_mul_mat, makeGen, makeCyclicGen_val]
      exact (makeSum_succ' H₁ H₂ M x).symm
    · simp only [makeSemidirect_mul_op, makeGen, pow_succ]

end SemidirectProduct

section KeyAgreement

variable {R : Type*} [Semiring R] {n : ℕ}

/-- Alice's derived MAKE key $K_A = H_1^x B H_2^x + A$ where
$A = \sum_{i=0}^{x-1} H_1^i M H_2^i$ and $B = \sum_{i=0}^{y-1} H_1^i M H_2^i$
(`main.tex:57`). -/
def makeKeyAlice (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x y : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  H₁ ^ x * makeSum H₁ H₂ M y * H₂ ^ x + makeSum H₁ H₂ M x

/-- Bob's derived MAKE key $K_B = H_1^y A H_2^y + B$ where
$A = \sum_{i=0}^{x-1} H_1^i M H_2^i$ and $B = \sum_{i=0}^{y-1} H_1^i M H_2^i$
(`main.tex:58`). -/
def makeKeyBob (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x y : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  H₁ ^ y * makeSum H₁ H₂ M x * H₂ ^ y + makeSum H₁ H₂ M y

/-- Alice's key equals the first component of the semidirect product `(B, *) * (A, (H₁^x, H₂^x))`
for any semigroup element `*` (`main.tex:57`). -/
theorem makeKeyAlice_eq_semidirect_mul_mat (H₁ H₂ M : Matrix (Fin n) (Fin n) R)
    (x y : ℕ) (s : MakeCyclicSubmonoid H₁ H₂) :
    (⟨makeSum H₁ H₂ M y, s⟩ * (makeGen H₁ H₂ M) ^ x).mat = makeKeyAlice H₁ H₂ M x y := by
  rw [makeGen_pow, makeSemidirect_mul_mat, makeCyclicGen_pow_val]
  rfl

/-- Bob's key equals the first component of the semidirect product `(A, *) * (B, (H₁^y, H₂^y))`
for any semigroup element `*` (`main.tex:58`). -/
theorem makeKeyBob_eq_semidirect_mul_mat (H₁ H₂ M : Matrix (Fin n) (Fin n) R)
    (x y : ℕ) (s : MakeCyclicSubmonoid H₁ H₂) :
    (⟨makeSum H₁ H₂ M x, s⟩ * (makeGen H₁ H₂ M) ^ y).mat = makeKeyBob H₁ H₂ M x y := by
  rw [makeGen_pow, makeSemidirect_mul_mat, makeCyclicGen_pow_val]
  rfl

/-- Alice's key equals `makeSum H₁ H₂ M (x + y)` (`main.tex:63-64`). -/
theorem makeKeyAlice_eq_makeSum_add (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x y : ℕ) :
    makeKeyAlice H₁ H₂ M x y = makeSum H₁ H₂ M (x + y) := by
  rw [makeKeyAlice, add_comm, ← makeSum_add]

/-- Bob's key equals `makeSum H₁ H₂ M (x + y)` (`main.tex:65-66`). -/
theorem makeKeyBob_eq_makeSum_add (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x y : ℕ) :
    makeKeyBob H₁ H₂ M x y = makeSum H₁ H₂ M (x + y) := by
  rw [makeKeyBob, add_comm, ← makeSum_add, add_comm y x]

/-- MAKE key agreement (`main.tex:61-68`): Alice and Bob arrive at the same shared key
$K_A = K_B$. Holds over any semiring `R` (in particular over $\mathbb{Z}_p$ or any
non-commutative ring $R$). -/
theorem make_key_agreement (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x y : ℕ) :
    makeKeyAlice H₁ H₂ M x y = makeKeyBob H₁ H₂ M x y := by
  rw [makeKeyAlice_eq_makeSum_add, makeKeyBob_eq_makeSum_add]

/-- MAKE key agreement specialized to $M_n(\mathbb{Z}_p)$ (`main.tex:48-68`). -/
theorem make_key_agreement_zmod (p : ℕ) (H₁ H₂ M : Matrix (Fin n) (Fin n) (ZMod p))
    (x y : ℕ) :
    makeKeyAlice H₁ H₂ M x y = makeKeyBob H₁ H₂ M x y :=
  make_key_agreement H₁ H₂ M x y

end KeyAgreement

section Telescoping

variable {R : Type*} [Ring R] {n : ℕ}

/-- The telescoping equality (`main.tex:76`): for $A = \sum_{i=0}^{x-1} H_1^i M H_2^i$,
$H_1 A H_2 + M - A = H_1^x M H_2^x$. Holds over any ring `R` (commutative or non-commutative)
and for all $x \in \mathbb{N}$. -/
theorem make_telescoping (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    H₁ * makeSum H₁ H₂ M x * H₂ + M - makeSum H₁ H₂ M x = H₁ ^ x * M * H₂ ^ x := by
  rw [← makeSum_succ', makeSum_succ, add_sub_cancel_left]

/-- Equivalent form of the telescoping equality matching `main.tex:156`:
$M + H_1 A H_2 - A = H_1^x M H_2^x$. -/
theorem make_telescoping' (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    M + H₁ * makeSum H₁ H₂ M x * H₂ - makeSum H₁ H₂ M x = H₁ ^ x * M * H₂ ^ x := by
  rw [add_comm M, make_telescoping]

end Telescoping

end Papers.arxiv_2105_07692
