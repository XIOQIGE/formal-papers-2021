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

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2105_07692.MAKE

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Cayley–Hamilton Attack on Commutative-Ring MAKE

This module formalizes Section 3 (*Attack by Cayley-Hamilton*) of Christopher Battarbee,
Delaram Kahrobaei, and Siamak F. Shahandashti, *Cryptanalysis of Semidirect Product Key Exchange
Using Matrices Over Non-Commutative Rings* (`arXiv:2105.07692`,
`main.tex`).

We develop the Cayley–Hamilton power reduction, column-stacking vectorization `vec`, the linear
operator `L`, and both parts of Lemma 1 (``) over an arbitrary
commutative ring `S` (and specialized to `ZMod p` as in Section 3), followed by the full
key-recovery theorem of Section 3 (`main.tex:92-97`).

## Main definitions

* `Papers.arxiv_2105_07692.vecFin` and `Papers.arxiv_2105_07692.unvecFin`: column-stacking
  vectorization $\mathrm{vec}(A)_{jn+i} = A_{i,j}$ and its inverse (`main.tex:87-88`).
* `Papers.arxiv_2105_07692.vecFinLinearEquiv`: `vecFin` bundled as an `S`-linear equivalence
  $M_n(S) \simeq_S S^{n^2}$.
* `Papers.arxiv_2105_07692.attackMatrix`: the operator $L : M_n(S) \to M_{n^2}(S)$ given by
  $(L(Y))_{jn+i, hn+g} = (H_1^g Y H_2^h)_{i,j}$ (`main.tex:85-86`).

## Main results

* `Papers.arxiv_2105_07692.exists_pow_eq_sum_of_commRing`: Cayley–Hamilton power expansion
  $A^x = \sum_{i=0}^{n-1} p_i A^i$ (`main.tex:79-80`).
* `Papers.arxiv_2105_07692.lemma_attack_exists_vec` and
  `Papers.arxiv_2105_07692.lemma_attack_kernel_invariant`: both parts of Lemma 1 over any
  commutative ring `S`.
* `Papers.arxiv_2105_07692.lemma_attack_lemmas`: exact statement of Lemma 1
  (``, `main.tex:84-90`) over $\mathbb{Z}_p$.
* `Papers.arxiv_2105_07692.commutative_attack_key_recovery` and
  `Papers.arxiv_2105_07692.zmod_attack_key_recovery`: complete key recovery of Section 3
  (`main.tex:92-97`).
-/

public section

namespace Papers.arxiv_2105_07692

open scoped Matrix

section CayleyHamilton

/-- Cayley–Hamilton power reduction (`main.tex:79-80`): for any square matrix
$A \in M_n(S)$ over a commutative ring $S$ and any exponent $x \in \mathbb{N}$, there exist
coefficients $p_0, \dots, p_{n-1} \in S$ such that $A^x = \sum_{i=0}^{n-1} p_i A^i$. -/
theorem exists_pow_eq_sum_of_commRing {S : Type*} [CommRing S] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) S) (x : ℕ) :
    ∃ p : Fin n → S, A ^ x = ∑ i : Fin n, p i • A ^ (i : ℕ) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact ⟨0, Subsingleton.elim _ _⟩
  · let r : Polynomial S := Polynomial.X ^ x %ₘ A.charpoly
    refine ⟨fun i ↦ r.coeff i.val, ?_⟩
    have hdeg : r.degree < (n : WithBot ℕ) := by
      have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ x) A.charpoly_monic
      simpa [Matrix.charpoly_degree_eq_dim] using hlt
    have hr : r = ∑ i ∈ Finset.range n, Polynomial.C (r.coeff i) * Polynomial.X ^ i := by
      ext k
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hk
      · rfl
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hdeg (by exact_mod_cast Nat.le_of_not_lt hk))
    calc A ^ x
        = Polynomial.aeval A r := Matrix.pow_eq_aeval_mod_charpoly A x
      _ = Polynomial.aeval A
            (∑ i ∈ Finset.range n, Polynomial.C (r.coeff i) * Polynomial.X ^ i) := by
          rw [← hr]
      _ = ∑ i ∈ Finset.range n, r.coeff i • A ^ i := by
          simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      _ = ∑ i : Fin n, r.coeff i.val • A ^ (i : ℕ) := by
          rw [← Fin.sum_univ_eq_sum_range]

/-- Specialization of Cayley–Hamilton power reduction to $M_n(\mathbb{Z}_p)$
(`main.tex:79-80`). -/
theorem exists_pow_eq_sum_zmod {p n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod p)) (x : ℕ) :
    ∃ c : Fin n → ZMod p, A ^ x = ∑ i : Fin n, c i • A ^ (i : ℕ) :=
  exists_pow_eq_sum_of_commRing A x

end CayleyHamilton

section Vectorization

variable {S : Type*} {n : ℕ}

private lemma finProdFinEquiv_val_eq (j i : Fin n) :
    (finProdFinEquiv (j, i)).val = j.val * n + i.val := by
  simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- Column-stacking vectorization $\mathrm{vec} : M_n(S) \to S^{n^2}$ defined by
$\mathrm{vec}(A)_{jn+i} = A_{i,j}$ (`main.tex:87-88`), built on Mathlib's `Matrix.vec` and
`finProdFinEquiv`. -/
def vecFin (A : Matrix (Fin n) (Fin n) S) : Fin (n * n) → S :=
  Matrix.vec A ∘ finProdFinEquiv.symm

/-- Inverse vectorization $\mathrm{vec}^{-1} : S^{n^2} \to M_n(S)$ (`main.tex:96, 266`). -/
def unvecFin (v : Fin (n * n) → S) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j ↦ v (finProdFinEquiv (j, i))

@[simp]
theorem vecFin_apply_finProdFinEquiv (A : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    vecFin A (finProdFinEquiv (j, i)) = A i j := by
  simp [vecFin]

/-- Exact coordinate formula matching `main.tex:88`: $\mathrm{vec}(A)_{jn+i} = A_{i,j}$
for $0 \le i, j \le n - 1$. -/
theorem vecFin_apply_mul_add (A : Matrix (Fin n) (Fin n) S) (i j : Fin n)
    (hij : j.val * n + i.val < n * n) :
    vecFin A ⟨j.val * n + i.val, hij⟩ = A i j := by
  have heq : (⟨j.val * n + i.val, hij⟩ : Fin (n * n)) = finProdFinEquiv (j, i) :=
    Fin.ext (finProdFinEquiv_val_eq j i).symm
  rw [heq, vecFin_apply_finProdFinEquiv]

theorem unvecFin_apply (v : Fin (n * n) → S) (i j : Fin n) :
    unvecFin v i j = v (finProdFinEquiv (j, i)) := by
  rfl

@[simp]
theorem unvecFin_vecFin (A : Matrix (Fin n) (Fin n) S) : unvecFin (vecFin A) = A := by
  ext i j
  simp [unvecFin, vecFin]

@[simp]
theorem vecFin_unvecFin (v : Fin (n * n) → S) : vecFin (unvecFin v) = v := by
  funext idx
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [vecFin_apply_finProdFinEquiv, unvecFin_apply]

/-- `vecFin` is a bijection $M_n(S) \to S^{n^2}$ (`main.tex:96, 275`). -/
theorem vecFin_bijective : Function.Bijective (vecFin (S := S) (n := n)) :=
  Function.bijective_iff_has_inverse.mpr ⟨unvecFin, unvecFin_vecFin, vecFin_unvecFin⟩

/-- `vecFin` is injective. -/
theorem vecFin_injective : Function.Injective (vecFin (S := S) (n := n)) :=
  vecFin_bijective.injective

@[simp]
theorem vecFin_zero [Zero S] : vecFin (0 : Matrix (Fin n) (Fin n) S) = 0 := by
  funext idx
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp

@[simp]
theorem unvecFin_zero [Zero S] : unvecFin (0 : Fin (n * n) → S) = 0 := by
  ext i j
  simp [unvecFin_apply]

@[simp]
theorem vecFin_add [Add S] (A B : Matrix (Fin n) (Fin n) S) :
    vecFin (A + B) = vecFin A + vecFin B := by
  funext idx
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp

@[simp]
theorem vecFin_sub [Sub S] (A B : Matrix (Fin n) (Fin n) S) :
    vecFin (A - B) = vecFin A - vecFin B := by
  funext idx
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp

@[simp]
theorem vecFin_smul [SMul S S] (c : S) (A : Matrix (Fin n) (Fin n) S) :
    vecFin (c • A) = c • vecFin A := by
  funext idx
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp

theorem vecFin_sum [AddCommMonoid S] {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin n) (Fin n) S) :
    vecFin (∑ k ∈ s, A k) = ∑ k ∈ s, vecFin (A k) := by
  funext idx
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  simp [Matrix.sum_apply]

/-- `vecFin` bundled as an `S`-linear equivalence $M_n(S) \simeq_S S^{n^2}$. -/
def vecFinLinearEquiv (S : Type*) [Semiring S] (n : ℕ) :
    Matrix (Fin n) (Fin n) S ≃ₗ[S] (Fin (n * n) → S) where
  toFun := vecFin
  invFun := unvecFin
  map_add' := vecFin_add
  map_smul' := vecFin_smul
  left_inv := unvecFin_vecFin
  right_inv := vecFin_unvecFin

end Vectorization

section AttackOperator

variable {S : Type*} {n : ℕ}

/-- The linear attack operator $L : M_n(S) \to M_{n^2}(S)$ associated with public matrices
`H₁, H₂ ∈ M_n(S)`, defined component-wise by
$(L(Y))_{jn+i, hn+g} = (H_1^g Y H_2^h)_{i,j}$ (`main.tex:85-86`, `main.tex:138-140`). -/
def attackMatrix [Semiring S] (H₁ H₂ Y : Matrix (Fin n) (Fin n) S) :
    Matrix (Fin (n * n)) (Fin (n * n)) S :=
  Matrix.of fun r c ↦
    let ji := finProdFinEquiv.symm r
    let hg := finProdFinEquiv.symm c
    (H₁ ^ hg.2.val * Y * H₂ ^ hg.1.val) ji.2 ji.1

@[simp]
theorem attackMatrix_apply_finProdFinEquiv [Semiring S]
    (H₁ H₂ Y : Matrix (Fin n) (Fin n) S) (i j g h : Fin n) :
    attackMatrix H₁ H₂ Y (finProdFinEquiv (j, i)) (finProdFinEquiv (h, g)) =
      (H₁ ^ g.val * Y * H₂ ^ h.val) i j := by
  simp only [attackMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Exact coordinate formula matching `main.tex:86`:
$(L(Y))_{jn+i, hn+g} = (H_1^g Y H_2^h)_{i, j}$ for $0 \le i, j, g, h \le n - 1$. -/
theorem attackMatrix_apply_mul_add [Semiring S] (H₁ H₂ Y : Matrix (Fin n) (Fin n) S)
    (i j g h : Fin n) (hij : j.val * n + i.val < n * n) (hgh : h.val * n + g.val < n * n) :
    attackMatrix H₁ H₂ Y ⟨j.val * n + i.val, hij⟩ ⟨h.val * n + g.val, hgh⟩ =
      (H₁ ^ g.val * Y * H₂ ^ h.val) i j := by
  have hr : (⟨j.val * n + i.val, hij⟩ : Fin (n * n)) = finProdFinEquiv (j, i) :=
    Fin.ext (finProdFinEquiv_val_eq j i).symm
  have hc : (⟨h.val * n + g.val, hgh⟩ : Fin (n * n)) = finProdFinEquiv (h, g) :=
    Fin.ext (finProdFinEquiv_val_eq h g).symm
  rw [hr, hc, attackMatrix_apply_finProdFinEquiv]

@[simp]
theorem attackMatrix_zero [Semiring S] (H₁ H₂ : Matrix (Fin n) (Fin n) S) :
    attackMatrix H₁ H₂ 0 = 0 := by
  ext r c
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨h, g⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp

theorem attackMatrix_add [Semiring S] (H₁ H₂ Y₁ Y₂ : Matrix (Fin n) (Fin n) S) :
    attackMatrix H₁ H₂ (Y₁ + Y₂) = attackMatrix H₁ H₂ Y₁ + attackMatrix H₁ H₂ Y₂ := by
  ext r c
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  obtain ⟨⟨h, g⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp [Matrix.mul_add, Matrix.add_mul]

theorem attackMatrix_sum [Semiring S] {ι : Type*} (s : Finset ι)
    (H₁ H₂ : Matrix (Fin n) (Fin n) S) (Y : ι → Matrix (Fin n) (Fin n) S) :
    attackMatrix H₁ H₂ (∑ k ∈ s, Y k) = ∑ k ∈ s, attackMatrix H₁ H₂ (Y k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, attackMatrix_add, ih]

/-- Core vectorization formula (`main.tex:264-266`): for any matrix $Y \in M_n(S)$ and vector
$u \in S^{n^2}$ over a commutative semiring $S$,
$L(Y) u = \mathrm{vec}\bigl(\sum_{g, h = 0}^{n-1} u_{hn+g} (H_1^g Y H_2^h)\bigr)$. -/
theorem attackMatrix_mulVec_eq_vecFin [CommSemiring S]
    (H₁ H₂ Y : Matrix (Fin n) (Fin n) S) (u : Fin (n * n) → S) :
    attackMatrix H₁ H₂ Y *ᵥ u =
      vecFin (∑ g : Fin n, ∑ h : Fin n,
        u (finProdFinEquiv (h, g)) • (H₁ ^ g.val * Y * H₂ ^ h.val)) := by
  funext r
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective r
  rw [vecFin_apply_finProdFinEquiv, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [attackMatrix_apply_finProdFinEquiv, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, mul_comm]

/-- Inverted form of `attackMatrix_mulVec_eq_vecFin` (`main.tex:266`):
$\sum_{g,h=0}^{n-1} u_{hn+g} (H_1^g Y H_2^h) = \mathrm{vec}^{-1}(L(Y) u)$. -/
theorem sum_smul_pow_mul_eq_unvecFin [CommSemiring S]
    (H₁ H₂ Y : Matrix (Fin n) (Fin n) S) (u : Fin (n * n) → S) :
    (∑ g : Fin n, ∑ h : Fin n,
        u (finProdFinEquiv (h, g)) • (H₁ ^ g.val * Y * H₂ ^ h.val)) =
      unvecFin (attackMatrix H₁ H₂ Y *ᵥ u) := by
  rw [attackMatrix_mulVec_eq_vecFin, unvecFin_vecFin]

/-- General commutative-ring version of Lemma 1, part 1 (``,
`main.tex:89`, `main.tex:248-260`): there exists $s \in S^{n^2}$ such that for all
$Y \in M_n(S)$, $L(Y) s = \mathrm{vec}(H_1^x Y H_2^x)$. -/
theorem lemma_attack_exists_vec [CommRing S] (H₁ H₂ : Matrix (Fin n) (Fin n) S) (x : ℕ) :
    ∃ s : Fin (n * n) → S, ∀ Y : Matrix (Fin n) (Fin n) S,
      attackMatrix H₁ H₂ Y *ᵥ s = vecFin (H₁ ^ x * Y * H₂ ^ x) := by
  obtain ⟨p, hp⟩ := exists_pow_eq_sum_of_commRing H₁ x
  obtain ⟨q, hq⟩ := exists_pow_eq_sum_of_commRing H₂ x
  refine ⟨vecFin (Matrix.of fun g h ↦ p g * q h), fun Y ↦ ?_⟩
  rw [attackMatrix_mulVec_eq_vecFin]
  congr 1
  calc ∑ g : Fin n, ∑ h : Fin n,
        (vecFin (Matrix.of fun g' h' ↦ p g' * q h') (finProdFinEquiv (h, g))) •
          (H₁ ^ g.val * Y * H₂ ^ h.val)
      = ∑ g : Fin n, ∑ h : Fin n, (p g • H₁ ^ g.val) * Y * (q h • H₂ ^ h.val) := by
        refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
        simp only [vecFin_apply_finProdFinEquiv, Matrix.of_apply, Matrix.smul_mul,
          Matrix.mul_smul, mul_smul]
        exact smul_comm (p g) (q h) _
    _ = (∑ g : Fin n, p g • H₁ ^ g.val) * Y * (∑ h : Fin n, q h • H₂ ^ h.val) := by
        simp only [Matrix.sum_mul, Matrix.mul_sum]
        exact Finset.sum_comm
    _ = H₁ ^ x * Y * H₂ ^ x := by rw [← hp, ← hq]

/-- General commutative-ring version of Lemma 1, part 2 (``,
`main.tex:89`, `main.tex:262-276`): if $L(Y) u = 0$, then $L(H_1^l Y H_2^l) u = 0$ for all
$l \in \mathbb{N}$. -/
theorem lemma_attack_kernel_invariant [CommSemiring S]
    (H₁ H₂ Y : Matrix (Fin n) (Fin n) S) (u : Fin (n * n) → S)
    (hu : attackMatrix H₁ H₂ Y *ᵥ u = 0) (l : ℕ) :
    attackMatrix H₁ H₂ (H₁ ^ l * Y * H₂ ^ l) *ᵥ u = 0 := by
  have hsum :
      (∑ g : Fin n, ∑ h : Fin n,
        u (finProdFinEquiv (h, g)) • (H₁ ^ g.val * Y * H₂ ^ h.val)) = 0 := by
    rw [sum_smul_pow_mul_eq_unvecFin, hu, unvecFin_zero]
  rw [attackMatrix_mulVec_eq_vecFin]
  have hl :
      (∑ g : Fin n, ∑ h : Fin n,
        u (finProdFinEquiv (h, g)) •
          (H₁ ^ g.val * (H₁ ^ l * Y * H₂ ^ l) * H₂ ^ h.val)) =
        H₁ ^ l *
          (∑ g : Fin n, ∑ h : Fin n,
            u (finProdFinEquiv (h, g)) • (H₁ ^ g.val * Y * H₂ ^ h.val)) *
          H₂ ^ l := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (H₁ ^ g.val), ← pow_add, add_comm g.val l, pow_add,
      Matrix.mul_assoc, ← pow_add, add_comm l h.val, pow_add]
  rw [hl, hsum, Matrix.mul_zero, Matrix.zero_mul, vecFin_zero]

/-- **Lemma 1** (``, `main.tex:84-90`): over $\mathbb{Z}_p$ for any
$n \in \mathbb{N}$, public matrices $H_1, H_2 \in M_n(\mathbb{Z}_p)$, and exponent
$x \in \mathbb{N}$:
1. There exists $s \in \mathbb{Z}_p^{n^2}$ such that $L(Y) s = \mathrm{vec}(H_1^x Y H_2^x)$
   for all $Y \in M_n(\mathbb{Z}_p)$;
2. For any $Y \in M_n(\mathbb{Z}_p)$ and $u \in \mathbb{Z}_p^{n^2}$ with $L(Y) u = 0$, we have
   $L(H_1^l Y H_2^l) u = 0$ for every $l \in \mathbb{N}$. -/
theorem lemma_attack_lemmas {p n : ℕ} (H₁ H₂ : Matrix (Fin n) (Fin n) (ZMod p)) (x : ℕ) :
    (∃ s : Fin (n * n) → ZMod p, ∀ Y : Matrix (Fin n) (Fin n) (ZMod p),
      attackMatrix H₁ H₂ Y *ᵥ s = vecFin (H₁ ^ x * Y * H₂ ^ x)) ∧
    (∀ (Y : Matrix (Fin n) (Fin n) (ZMod p)) (u : Fin (n * n) → ZMod p),
      attackMatrix H₁ H₂ Y *ᵥ u = 0 →
      ∀ l : ℕ, attackMatrix H₁ H₂ (H₁ ^ l * Y * H₂ ^ l) *ᵥ u = 0) :=
  ⟨lemma_attack_exists_vec H₁ H₂ x, fun Y u hu l ↦ lemma_attack_kernel_invariant H₁ H₂ Y u hu l⟩

end AttackOperator

section CommutativeAttack

variable {S : Type*} [CommRing S] {n : ℕ}

/-- Step 2 existence (`main.tex:94-95`): the linear system
$L(M) t = \mathrm{vec}(H_1 A H_2 + M - A)$ has at least one solution $t \in S^{n^2}$. -/
theorem commutative_attack_exists_solution (H₁ H₂ M : Matrix (Fin n) (Fin n) S) (x : ℕ) :
    ∃ t : Fin (n * n) → S,
      attackMatrix H₁ H₂ M *ᵥ t =
        vecFin (H₁ * makeSum H₁ H₂ M x * H₂ + M - makeSum H₁ H₂ M x) := by
  obtain ⟨s, hs⟩ := lemma_attack_exists_vec H₁ H₂ x
  refine ⟨s, ?_⟩
  rw [make_telescoping, hs M]

/-- Steps 2–3 of the Cayley–Hamilton attack over any commutative ring `S` (`main.tex:92-97`):
any solution $t \in S^{n^2}$ of the public linear system
$L(M) t = \mathrm{vec}(H_1 A H_2 + M - A)$ satisfies
$L(B) t = \mathrm{vec}(H_1^x B H_2^x)$ and recovers the exact shared key
$\mathrm{vec}^{-1}(L(B) t) + A = K_A = K_B$. -/
theorem commutative_attack_key_recovery (H₁ H₂ M : Matrix (Fin n) (Fin n) S) (x y : ℕ)
    (t : Fin (n * n) → S)
    (ht : attackMatrix H₁ H₂ M *ᵥ t =
      vecFin (H₁ * makeSum H₁ H₂ M x * H₂ + M - makeSum H₁ H₂ M x)) :
    attackMatrix H₁ H₂ (makeSum H₁ H₂ M y) *ᵥ t =
      vecFin (H₁ ^ x * makeSum H₁ H₂ M y * H₂ ^ x) ∧
    unvecFin (attackMatrix H₁ H₂ (makeSum H₁ H₂ M y) *ᵥ t) + makeSum H₁ H₂ M x =
      makeKeyAlice H₁ H₂ M x y := by
  obtain ⟨s, hs⟩ := lemma_attack_exists_vec H₁ H₂ x
  have hts : attackMatrix H₁ H₂ M *ᵥ (t - s) = 0 := by
    rw [Matrix.mulVec_sub, ht, make_telescoping, hs M, sub_self]
  have hBu : attackMatrix H₁ H₂ (makeSum H₁ H₂ M y) *ᵥ (t - s) = 0 := by
    induction y with
    | zero => simp
    | succ y ih =>
      rw [makeSum_succ, attackMatrix_add, Matrix.add_mulVec, ih, zero_add]
      exact lemma_attack_kernel_invariant H₁ H₂ M (t - s) hts y
  have hBt : attackMatrix H₁ H₂ (makeSum H₁ H₂ M y) *ᵥ t =
      vecFin (H₁ ^ x * makeSum H₁ H₂ M y * H₂ ^ x) := by
    have hsub : attackMatrix H₁ H₂ (makeSum H₁ H₂ M y) *ᵥ t -
        attackMatrix H₁ H₂ (makeSum H₁ H₂ M y) *ᵥ s = 0 := by
      rwa [← Matrix.mulVec_sub]
    rw [sub_eq_zero.mp hsub, hs]
  refine ⟨hBt, ?_⟩
  rw [hBt, unvecFin_vecFin, add_comm, ← makeSum_add, makeKeyAlice_eq_makeSum_add]

/-- Specialization of the Cayley–Hamilton attack to $M_n(\mathbb{Z}_p)$ (`main.tex:92-97`). -/
theorem zmod_attack_key_recovery {p : ℕ} (H₁ H₂ M : Matrix (Fin n) (Fin n) (ZMod p)) (x y : ℕ)
    (t : Fin (n * n) → ZMod p)
    (ht : attackMatrix H₁ H₂ M *ᵥ t =
      vecFin (H₁ * makeSum H₁ H₂ M x * H₂ + M - makeSum H₁ H₂ M x)) :
    attackMatrix H₁ H₂ (makeSum H₁ H₂ M y) *ᵥ t =
      vecFin (H₁ ^ x * makeSum H₁ H₂ M y * H₂ ^ x) ∧
    unvecFin (attackMatrix H₁ H₂ (makeSum H₁ H₂ M y) *ᵥ t) + makeSum H₁ H₂ M x =
      makeKeyAlice H₁ H₂ M x y :=
  commutative_attack_key_recovery H₁ H₂ M x y t ht

end CommutativeAttack

end Papers.arxiv_2105_07692
