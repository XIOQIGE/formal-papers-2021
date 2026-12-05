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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2105_07692.CayleyHamiltonAttack
public import Papers.arxiv_2105_07692.MAKE

import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Extending the MAKE Attack to Non-Commutative Rings

This module formalizes Section 4 (*Attacking Non-Commutative Rings*) and Subsection 4.1
(*Extending the Attack*), together with the Appendix proofs, of Christopher Battarbee, Delaram
Kahrobaei, and Siamak F. Shahandashti, *Cryptanalysis of Semidirect Product Key Exchange Using
Matrices Over Non-Commutative Rings* (`arXiv:2105.07692`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2105_07692.blockIndexEquiv`: the canonical block-matrix index equivalence
  $\mathrm{Fin}\,n \times \mathrm{Fin}\,m \simeq \mathrm{Fin}\,(mn)$ mapping
  $(i, g) \mapsto im + g$ (`main.tex:108-110`).
* `Papers.arxiv_2105_07692.blockMatrixRingHom`: the induced ring homomorphism
  $\psi : M_n(R) \to M_{mn}(S)$ given by
  $(\psi(A))_{im+g, jm+h} = (\phi(A_{i,j}))_{g,h}$ (`main.tex:106-110`).
* `Papers.arxiv_2105_07692.extractBlock`: extracts the $(i, j)$-th $m \times m$ block of a
  matrix in $M_{mn}(S)$ (`main.tex:179`).

## Main results

* `Papers.arxiv_2105_07692.thm_inj_ring_hom`: **Theorem 1** (``,
  `main.tex:104-111`), showing that if $\phi : R \to M_m(S)$ is an injective ring homomorphism,
  then $\psi : M_n(R) \to M_{mn}(S)$ is an injective ring homomorphism (proved over arbitrary
  rings $R, S$, generalizing commutative $S$).
* `Papers.arxiv_2105_07692.prop_s_exists`: **Proposition 1** (``,
  `main.tex:144-147`, Appendix `main.tex:248-260`).
* `Papers.arxiv_2105_07692.prop_zero`: **Proposition 2** (``,
  `main.tex:149-151`, Appendix `main.tex:262-276`).
* `Papers.arxiv_2105_07692.noncomm_attack_exists_solution`,
  `Papers.arxiv_2105_07692.noncomm_attack_recover_psi_key`,
  `Papers.arxiv_2105_07692.noncomm_attack_eq_key_of_psi_eq`, and
  `Papers.arxiv_2105_07692.noncomm_attack_unique_key`: full non-commutative key recovery of
  Subsection 4.1 (`main.tex:155-180`).
-/

public section

namespace Papers.arxiv_2105_07692

open scoped Matrix

section BlockEmbedding

/-- The index bijection $\mathrm{Fin}\,n \times \mathrm{Fin}\,m \simeq \mathrm{Fin}\,(m \cdot n)$
corresponding to the block indexing $(i, g) \mapsto im + g$ (`main.tex:108-110`). -/
def blockIndexEquiv (n m : ℕ) : Fin n × Fin m ≃ Fin (m * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n m))

/-- Value formula for `blockIndexEquiv`: `(blockIndexEquiv n m (i, g)).val = i.val * m + g.val`
(`main.tex:108`). -/
theorem blockIndexEquiv_val (n m : ℕ) (i : Fin n) (g : Fin m) :
    (blockIndexEquiv n m (i, g)).val = i.val * m + g.val := by
  simp [blockIndexEquiv, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

/-- Given a ring homomorphism $\phi : R \to M_m(S)$ and $n \in \mathbb{N}$, the induced ring
homomorphism $\psi : M_n(R) \to M_{mn}(S)$ defined block-wise by
$(\psi(A))_{im+g, jm+h} = (\phi(A_{i,j}))_{g,h}$ (`main.tex:106-110`). -/
def blockMatrixRingHom {R S : Type*} [Semiring R] [Semiring S] {m : ℕ} (n : ℕ)
    (φ : R →+* Matrix (Fin m) (Fin m) S) :
    Matrix (Fin n) (Fin n) R →+* Matrix (Fin (m * n)) (Fin (m * n)) S where
  toFun A :=
    Matrix.reindex (blockIndexEquiv n m) (blockIndexEquiv n m)
      (Matrix.comp (Fin n) (Fin n) (Fin m) (Fin m) S (A.map φ))
  map_one' := by
    have h1 : (1 : Matrix (Fin n) (Fin n) R).map φ = 1 :=
      Matrix.map_one φ (map_zero φ) (map_one φ)
    rw [h1, Matrix.comp_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  map_mul' A B := by
    rw [← Matrix.compRingEquiv_apply, ← Matrix.coe_reindexRingEquiv]
    change Matrix.reindexRingEquiv S (blockIndexEquiv n m)
      (Matrix.compRingEquiv (Fin n) (Fin m) S ((A * B).map φ)) = _
    rw [Matrix.map_mul, map_mul, map_mul]
    rfl
  map_zero' := by
    ext r c
    simp [Matrix.reindex_apply, Matrix.comp_apply]
  map_add' A B := by
    ext r c
    simp [Matrix.reindex_apply, Matrix.comp_apply]

/-- Component-wise formula for `blockMatrixRingHom` (`main.tex:108`):
$(\psi(A))_{im+g, jm+h} = (\phi(A_{i,j}))_{g,h}$. -/
@[simp]
theorem blockMatrixRingHom_apply_blockIndex {R S : Type*} [Semiring R] [Semiring S] {m : ℕ}
    (n : ℕ) (φ : R →+* Matrix (Fin m) (Fin m) S) (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) (g h : Fin m) :
    blockMatrixRingHom n φ A (blockIndexEquiv n m (i, g)) (blockIndexEquiv n m (j, h)) =
      φ (A i j) g h := by
  simp [blockMatrixRingHom, Matrix.reindex_apply, Matrix.comp_apply]

/-- Exact coordinate formula matching `main.tex:108`:
$(\psi(A))_{im+g, jm+h} = (\phi(A_{i,j}))_{g,h}$ for $0 \le i, j \le n - 1$,
$0 \le g, h \le m - 1$. -/
theorem blockMatrixRingHom_apply_mul_add {R S : Type*} [Semiring R] [Semiring S] {m : ℕ}
    (n : ℕ) (φ : R →+* Matrix (Fin m) (Fin m) S) (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) (g h : Fin m)
    (hig : i.val * m + g.val < m * n) (hjh : j.val * m + h.val < m * n) :
    blockMatrixRingHom n φ A ⟨i.val * m + g.val, hig⟩ ⟨j.val * m + h.val, hjh⟩ =
      φ (A i j) g h := by
  have hr : (⟨i.val * m + g.val, hig⟩ : Fin (m * n)) = blockIndexEquiv n m (i, g) :=
    Fin.ext (blockIndexEquiv_val n m i g).symm
  have hc : (⟨j.val * m + h.val, hjh⟩ : Fin (m * n)) = blockIndexEquiv n m (j, h) :=
    Fin.ext (blockIndexEquiv_val n m j h).symm
  rw [hr, hc, blockMatrixRingHom_apply_blockIndex]

/-- Extract the $(i, j)$-th $m \times m$ block of a matrix $B \in M_{mn}(S)$ (`main.tex:179`). -/
def extractBlock {S : Type*} (n m : ℕ) (B : Matrix (Fin (m * n)) (Fin (m * n)) S)
    (i j : Fin n) : Matrix (Fin m) (Fin m) S :=
  Matrix.of fun g h ↦ B (blockIndexEquiv n m (i, g)) (blockIndexEquiv n m (j, h))

theorem extractBlock_apply {S : Type*} (n m : ℕ) (B : Matrix (Fin (m * n)) (Fin (m * n)) S)
    (i j : Fin n) (g h : Fin m) :
    extractBlock n m B i j g h = B (blockIndexEquiv n m (i, g)) (blockIndexEquiv n m (j, h)) := by
  rfl

/-- Extracting the $(i, j)$-th $m \times m$ block of $\psi(A)$ yields $\phi(A_{i,j})$
(`main.tex:179, 222`). -/
@[simp]
theorem extractBlock_blockMatrixRingHom {R S : Type*} [Semiring R] [Semiring S] {m : ℕ} (n : ℕ)
    (φ : R →+* Matrix (Fin m) (Fin m) S) (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    extractBlock n m (blockMatrixRingHom n φ A) i j = φ (A i j) := by
  ext g h
  rw [extractBlock_apply, blockMatrixRingHom_apply_blockIndex]

/-- **Theorem 1** (``, `main.tex:104-111`): if $\phi : R \to M_m(S)$ is
an injective ring homomorphism, then the block-matrix homomorphism
$\psi = \mathrm{blockMatrixRingHom}\,n\,\phi : M_n(R) \to M_{mn}(S)$ is an injective ring
homomorphism. (Holds for any rings $R, S$, generalizing commutative $S$.) -/
theorem thm_inj_ring_hom {R S : Type*} [Ring R] [Ring S] {m : ℕ} (n : ℕ)
    (φ : R →+* Matrix (Fin m) (Fin m) S) (hφ : Function.Injective φ) :
    Function.Injective (blockMatrixRingHom n φ) := by
  intro A B hAB
  ext i j
  apply hφ
  rw [← extractBlock_blockMatrixRingHom n φ A i j, ← extractBlock_blockMatrixRingHom n φ B i j,
    hAB]

end BlockEmbedding

section ExtendedAttack

variable {R S : Type*} [Ring R] [CommRing S] {m n : ℕ}

/-- Entrywise characterization of the composite operator $L \circ \psi$ (`main.tex:138-140`):
$(L(\psi(Y)))_{jk+i, hk+g} = (\psi(H_1^g Y H_2^h))_{i,j}$ where $k = mn$. -/
theorem attackMatrix_blockMatrixRingHom_apply
    (φ : R →+* Matrix (Fin m) (Fin m) S) (H₁ H₂ Y : Matrix (Fin n) (Fin n) R)
    (i j g h : Fin (m * n)) :
    attackMatrix (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂)
        (blockMatrixRingHom n φ Y) (finProdFinEquiv (j, i)) (finProdFinEquiv (h, g)) =
      (blockMatrixRingHom n φ (H₁ ^ g.val * Y * H₂ ^ h.val)) i j := by
  simp only [attackMatrix_apply_finProdFinEquiv, map_mul, map_pow]

/-- **Proposition 1** (``, `main.tex:144-147`, Appendix `main.tex:248-260`):
with $k = mn$ and $\psi = \mathrm{blockMatrixRingHom}\,n\,\phi$, for any $x \in \mathbb{N}$
there exists $s \in S^{k^2}$ such that for all $Y \in M_n(R)$,
$L(\psi(Y)) s = \mathrm{vec}(\psi(H_1^x Y H_2^x))$. -/
theorem prop_s_exists (φ : R →+* Matrix (Fin m) (Fin m) S)
    (H₁ H₂ : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    ∃ s : Fin ((m * n) * (m * n)) → S, ∀ Y : Matrix (Fin n) (Fin n) R,
      attackMatrix (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂)
        (blockMatrixRingHom n φ Y) *ᵥ s =
      vecFin (blockMatrixRingHom n φ (H₁ ^ x * Y * H₂ ^ x)) := by
  obtain ⟨s, hs⟩ :=
    lemma_attack_exists_vec (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂) x
  refine ⟨s, fun Y ↦ ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow]
  exact hs (blockMatrixRingHom n φ Y)

/-- **Proposition 2** (``, `main.tex:149-151`, Appendix `main.tex:262-276`):
with $k = mn$ and $\psi = \mathrm{blockMatrixRingHom}\,n\,\phi$, if $u \in S^{k^2}$ satisfies
$L(\psi(Y)) u = 0$ for some $Y \in M_n(R)$, then $L(\psi(H_1^l Y H_2^l)) u = 0$ for all
$l \in \mathbb{N}$. -/
theorem prop_zero (φ : R →+* Matrix (Fin m) (Fin m) S)
    (H₁ H₂ Y : Matrix (Fin n) (Fin n) R) (u : Fin ((m * n) * (m * n)) → S)
    (hu : attackMatrix (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂)
      (blockMatrixRingHom n φ Y) *ᵥ u = 0)
    (l : ℕ) :
    attackMatrix (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂)
      (blockMatrixRingHom n φ (H₁ ^ l * Y * H₂ ^ l)) *ᵥ u = 0 := by
  rw [map_mul, map_mul, map_pow, map_pow]
  exact lemma_attack_kernel_invariant
    (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂) (blockMatrixRingHom n φ Y) u hu l

/-- Telescoping under $\psi$ (`main.tex:156`):
$\psi(M + H_1 A H_2 - A) = \psi(H_1^x M H_2^x)$. -/
theorem noncomm_telescoping (φ : R →+* Matrix (Fin m) (Fin m) S)
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    blockMatrixRingHom n φ (M + H₁ * makeSum H₁ H₂ M x * H₂ - makeSum H₁ H₂ M x) =
      blockMatrixRingHom n φ (H₁ ^ x * M * H₂ ^ x) := by
  rw [make_telescoping']

/-- Existence of a solution to the public linear system over $S$ (`main.tex:158-160`):
$L(\psi(M)) t = \mathrm{vec}(\psi(M + H_1 A H_2 - A))$ has at least one solution
$t \in S^{(mn)^2}$. -/
theorem noncomm_attack_exists_solution (φ : R →+* Matrix (Fin m) (Fin m) S)
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x : ℕ) :
    ∃ t : Fin ((m * n) * (m * n)) → S,
      attackMatrix (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂)
        (blockMatrixRingHom n φ M) *ᵥ t =
      vecFin (blockMatrixRingHom n φ (M + H₁ * makeSum H₁ H₂ M x * H₂ - makeSum H₁ H₂ M x)) := by
  obtain ⟨s, hs⟩ := prop_s_exists φ H₁ H₂ x
  refine ⟨s, ?_⟩
  rw [make_telescoping', hs M]

/-- Recovery of $\psi(K)$ in the extended non-commutative attack (`main.tex:160-175`):
for any solution $t \in S^{(mn)^2}$ of the public linear system
$L(\psi(M)) t = \mathrm{vec}(\psi(M + H_1 A H_2 - A))$, we have
$L(\psi(B)) t = \mathrm{vec}(\psi(H_1^x B H_2^x))$ and
$\psi(A) + \mathrm{vec}^{-1}(L(\psi(B)) t) = \psi(K)$ where $K = K_A = K_B$. -/
theorem noncomm_attack_recover_psi_key (φ : R →+* Matrix (Fin m) (Fin m) S)
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x y : ℕ)
    (t : Fin ((m * n) * (m * n)) → S)
    (ht : attackMatrix (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂)
        (blockMatrixRingHom n φ M) *ᵥ t =
      vecFin (blockMatrixRingHom n φ (M + H₁ * makeSum H₁ H₂ M x * H₂ - makeSum H₁ H₂ M x))) :
    attackMatrix (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂)
        (blockMatrixRingHom n φ (makeSum H₁ H₂ M y)) *ᵥ t =
      vecFin (blockMatrixRingHom n φ (H₁ ^ x * makeSum H₁ H₂ M y * H₂ ^ x)) ∧
    blockMatrixRingHom n φ (makeSum H₁ H₂ M x) +
        unvecFin (attackMatrix (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂)
          (blockMatrixRingHom n φ (makeSum H₁ H₂ M y)) *ᵥ t) =
      blockMatrixRingHom n φ (makeKeyAlice H₁ H₂ M x y) := by
  let ψ := blockMatrixRingHom n φ
  obtain ⟨s, hs⟩ := prop_s_exists φ H₁ H₂ x
  have hts : attackMatrix (ψ H₁) (ψ H₂) (ψ M) *ᵥ (t - s) = 0 := by
    rw [Matrix.mulVec_sub, ht, make_telescoping', hs M, sub_self]
  have hBu : attackMatrix (ψ H₁) (ψ H₂) (ψ (makeSum H₁ H₂ M y)) *ᵥ (t - s) = 0 := by
    induction y with
    | zero => simp
    | succ y ih =>
      rw [makeSum_succ, map_add, attackMatrix_add, Matrix.add_mulVec, ih, zero_add]
      exact prop_zero φ H₁ H₂ M (t - s) hts y
  have hBt : attackMatrix (ψ H₁) (ψ H₂) (ψ (makeSum H₁ H₂ M y)) *ᵥ t =
      vecFin (ψ (H₁ ^ x * makeSum H₁ H₂ M y * H₂ ^ x)) := by
    have hsub : attackMatrix (ψ H₁) (ψ H₂) (ψ (makeSum H₁ H₂ M y)) *ᵥ t -
        attackMatrix (ψ H₁) (ψ H₂) (ψ (makeSum H₁ H₂ M y)) *ᵥ s = 0 := by
      rwa [← Matrix.mulVec_sub]
    rw [sub_eq_zero.mp hsub, hs]
  refine ⟨hBt, ?_⟩
  rw [hBt, unvecFin_vecFin, ← map_add, ← makeSum_add, makeKeyAlice_eq_makeSum_add]

/-- Unique key determination over a non-commutative ring (`main.tex:179`): whenever
$\phi : R \to M_m(S)$ is injective, any matrix $K \in M_n(R)$ whose image under $\psi$ matches
the attacker's computed value $\psi(A) + \mathrm{vec}^{-1}(L(\psi(B)) t)$ must equal the
shared MAKE key $K_A = K_B$. -/
theorem noncomm_attack_eq_key_of_psi_eq (φ : R →+* Matrix (Fin m) (Fin m) S)
    (hφ : Function.Injective φ) (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x y : ℕ)
    (t : Fin ((m * n) * (m * n)) → S)
    (ht : attackMatrix (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂)
        (blockMatrixRingHom n φ M) *ᵥ t =
      vecFin (blockMatrixRingHom n φ (M + H₁ * makeSum H₁ H₂ M x * H₂ - makeSum H₁ H₂ M x)))
    (K : Matrix (Fin n) (Fin n) R)
    (hK : blockMatrixRingHom n φ K =
      blockMatrixRingHom n φ (makeSum H₁ H₂ M x) +
        unvecFin (attackMatrix (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂)
          (blockMatrixRingHom n φ (makeSum H₁ H₂ M y)) *ᵥ t)) :
    K = makeKeyAlice H₁ H₂ M x y := by
  have hrec := (noncomm_attack_recover_psi_key φ H₁ H₂ M x y t ht).2
  exact thm_inj_ring_hom n φ hφ (hK.trans hrec)

/-- Existence and uniqueness of the preimage under $\psi$ (`main.tex:179`): when $\phi$ is
injective, the attacker's recovered matrix $\psi(A) + \mathrm{vec}^{-1}(L(\psi(B)) t)$ has a
unique $\psi$-preimage in $M_n(R)$ (namely the shared key $K_A = K_B$). -/
theorem noncomm_attack_unique_key (φ : R →+* Matrix (Fin m) (Fin m) S)
    (hφ : Function.Injective φ) (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x y : ℕ)
    (t : Fin ((m * n) * (m * n)) → S)
    (ht : attackMatrix (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂)
        (blockMatrixRingHom n φ M) *ᵥ t =
      vecFin (blockMatrixRingHom n φ (M + H₁ * makeSum H₁ H₂ M x * H₂ - makeSum H₁ H₂ M x))) :
    ∃! K : Matrix (Fin n) (Fin n) R,
      blockMatrixRingHom n φ K =
        blockMatrixRingHom n φ (makeSum H₁ H₂ M x) +
          unvecFin (attackMatrix (blockMatrixRingHom n φ H₁) (blockMatrixRingHom n φ H₂)
            (blockMatrixRingHom n φ (makeSum H₁ H₂ M y)) *ᵥ t) := by
  refine ⟨makeKeyAlice H₁ H₂ M x y,
    (noncomm_attack_recover_psi_key φ H₁ H₂ M x y t ht).2.symm,
    fun K hK ↦ noncomm_attack_eq_key_of_psi_eq φ hφ H₁ H₂ M x y t ht K hK⟩

end ExtendedAttack

end Papers.arxiv_2105_07692
