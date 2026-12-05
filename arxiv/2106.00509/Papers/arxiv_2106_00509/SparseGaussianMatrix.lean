module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Sun, Liantao Wu, Zhi Wang, "Towards
   Efficient Compressive Data Collection in the Internet of Things", arXiv:2106.00509 (v1),
   https://arxiv.org/abs/2106.00509. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2106_00509.SystemModel

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Sparse Gaussian Matrix Constructions and Canonical Gaussian Matrix Space

This module formalizes the unstructured and Toeplitz-like sparse Gaussian matrix constructions from
Section 3.1 of Peng Sun, Liantao Wu, and Zhi Wang (*Towards Efficient Compressive Data Collection
in the Internet of Things*, `arXiv:2106.00509v1`), connects both constructions to column-masked
sparse Gaussian matrices, and establishes the canonical product Gaussian matrix probability space.

## Main declarations

- Unstructured sparse placement: `sparsePlacementMatrix`, `sparsePlacementMatrix_def`,
  `sparsePlacementMatrix_apply`, `sparsePlacementMatrix_apply_eq`,
  `sparsePlacementMatrix_apply_eq_zero`, `card_support_sparsePlacementMatrix_le`,
  `sparsePlacementColumnSupport`, `sparsePlacementColumnSupport_def`,
  `mem_sparsePlacementColumnSupport_iff`, `sparsePlacementMatrix_eq_sparseGaussianMatrix`.
- Structured Toeplitz-like sparse placement: `toeplitzSparsePlacement`,
  `toeplitzSparsePlacement_def`, `toeplitzSparsePlacement_apply`,
  `toeplitzSparsePlacement_shift`, `toeplitzSparseMatrix`, `toeplitzSparseMatrix_def`,
  `toeplitzSparseMatrix_apply`, `card_col_support_toeplitzSparseMatrix_le`,
  `toeplitzColumnSupport`, `toeplitzColumnSupport_def`, `mem_toeplitzColumnSupport_iff`,
  `toeplitzSparseMatrix_eq_sparseGaussianMatrix`, `card_toeplitzColumnSupport_eq`.
- Column-masked sparse Gaussian matrix and Gram identities: `sparseGaussianMatrix`,
  `sparseGaussianMatrix_def`, `sparseGaussianMatrix_apply`, `sparseGaussianMatrix_gram_diag`,
  `sparseGaussianMatrix_gram_offDiag`, `lossySelectionMatrix_mul_sparseGaussianMatrix`.
- Canonical Gaussian matrix probability space: `gaussianMatrixMeasure`,
  `gaussianMatrixMeasure_def`, `isProbabilityMeasure_gaussianMatrixMeasure`,
  `hasLaw_coord_gaussianMatrixMeasure`, `iIndepFun_coord_gaussianMatrixMeasure`,
  `measurePreserving_submatrix_gaussianMatrixMeasure`, `gaussianMatrixMeasure_map_const_mul`.

## Source correspondence

- `globecom21.tex` (`arXiv:2106.00509v1`, Sections 2.2 & 3.1):
  - Section 3.1 unstructured sparse placement (Eq. 7): `sparsePlacementMatrix`,
    `sparsePlacementColumnSupport`, `sparsePlacementMatrix_eq_sparseGaussianMatrix`.
  - Section 3.1 Toeplitz-like sparse placement (Eq. 8): `toeplitzSparsePlacement`,
    `toeplitzSparseMatrix`, `toeplitzColumnSupport`,
    `toeplitzSparseMatrix_eq_sparseGaussianMatrix`, `card_toeplitzColumnSupport_eq`.
  - Section 3.2 sparse Gaussian Gram entries & row selection: `sparseGaussianMatrix`,
    `sparseGaussianMatrix_gram_diag`, `sparseGaussianMatrix_gram_offDiag`,
    `lossySelectionMatrix_mul_sparseGaussianMatrix`, `gaussianMatrixMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_00509

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal

/-! ### 1. Column-masked sparse matrices and Gram formulas -/

section ColumnMaskedSparseMatrix

/-- Sparse $m \times n$ matrix masked by column support sets $S : \mathrm{Fin}\,n \to
\mathrm{Finset}(\mathrm{Fin}\,m)$ applied to a dense matrix $G : \mathrm{Fin}\,m \to
\mathrm{Fin}\,n \to \mathbb{R}$. -/
def sparseGaussianMatrix {m n : ℕ} (S : Fin n → Finset (Fin m)) (G : Fin m → Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ∈ S j then G i j else 0

/-- Definitional unfolding of `sparseGaussianMatrix`. -/
lemma sparseGaussianMatrix_def {m n : ℕ} (S : Fin n → Finset (Fin m))
    (G : Fin m → Fin n → ℝ) :
    sparseGaussianMatrix S G = Matrix.of fun i j ↦ if i ∈ S j then G i j else 0 := by rfl

@[simp, grind =]
lemma sparseGaussianMatrix_apply {m n : ℕ} (S : Fin n → Finset (Fin m))
    (G : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) :
    sparseGaussianMatrix S G i j = if i ∈ S j then G i j else 0 := by rfl

/-- Diagonal Gram entry of `sparseGaussianMatrix S G`:
$((\mathbf{\Phi}^\top \mathbf{\Phi})_{jj}) = \sum_{i \in S(j)} G_{ij}^2$. -/
theorem sparseGaussianMatrix_gram_diag {m n : ℕ} (S : Fin n → Finset (Fin m))
    (G : Fin m → Fin n → ℝ) (j : Fin n) :
    ((sparseGaussianMatrix S G)ᵀ * sparseGaussianMatrix S G) j j =
      ∑ i ∈ S j, (G i j) ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sparseGaussianMatrix_apply]
  have hterm : (fun i : Fin m ↦ (if i ∈ S j then G i j else 0) *
      (if i ∈ S j then G i j else 0)) = fun i : Fin m ↦ if i ∈ S j then (G i j) ^ 2 else 0 := by
    ext i
    split_ifs <;> ring
  rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Off-diagonal Gram entry of `sparseGaussianMatrix S G`:
$((\mathbf{\Phi}^\top \mathbf{\Phi})_{j_1 j_2}) =
\sum_{i \in S(j_1) \cap S(j_2)} G_{i j_1} G_{i j_2}$. -/
theorem sparseGaussianMatrix_gram_offDiag {m n : ℕ} (S : Fin n → Finset (Fin m))
    (G : Fin m → Fin n → ℝ) (j₁ j₂ : Fin n) :
    ((sparseGaussianMatrix S G)ᵀ * sparseGaussianMatrix S G) j₁ j₂ =
      ∑ i ∈ S j₁ ∩ S j₂, G i j₁ * G i j₂ := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sparseGaussianMatrix_apply]
  have hterm : (fun i : Fin m ↦ (if i ∈ S j₁ then G i j₁ else 0) *
      (if i ∈ S j₂ then G i j₂ else 0)) =
      fun i : Fin m ↦ if i ∈ S j₁ ∩ S j₂ then G i j₁ * G i j₂ else 0 := by
    ext i
    by_cases h1 : i ∈ S j₁ <;> by_cases h2 : i ∈ S j₂ <;> simp [h1, h2]
  rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Left-multiplication of `sparseGaussianMatrix S G` by a binary lossy-channel selection matrix
`lossySelectionMatrix J` yields a sparse Gaussian matrix of size $m' \times n$ with preimage
column supports. -/
theorem lossySelectionMatrix_mul_sparseGaussianMatrix {m' m n : ℕ} (J : Fin m' → Fin m)
    (S : Fin n → Finset (Fin m)) (G : Fin m → Fin n → ℝ) :
    lossySelectionMatrix J * sparseGaussianMatrix S G =
      sparseGaussianMatrix (fun j ↦ Finset.univ.filter fun i' ↦ J i' ∈ S j)
        (fun i' j ↦ G (J i') j) := by
  rw [lossySelectionMatrix_mul_eq_submatrix]
  ext i' j
  simp

end ColumnMaskedSparseMatrix

/-! ### 2. Unstructured and Toeplitz-like sparse matrix constructions -/

section SparseConstructions

/-- Sparse $m \times n$ matrix obtained by placing $L$ real values $x_1, \dots, x_L$ at distinct
locations specified by an embedding $\pi : \mathrm{Fin}\,L \hookrightarrow \mathrm{Fin}\,m \times
\mathrm{Fin}\,n$ and setting all remaining entries to `0`. -/
def sparsePlacementMatrix {L m n : ℕ} (π : Fin L ↪ Fin m × Fin n) (x : Fin L → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∑ l : Fin L, if π l = (i, j) then x l else 0

/-- Definitional unfolding of `sparsePlacementMatrix`. -/
lemma sparsePlacementMatrix_def {L m n : ℕ} (π : Fin L ↪ Fin m × Fin n) (x : Fin L → ℝ) :
    sparsePlacementMatrix π x =
      Matrix.of fun i j ↦ ∑ l : Fin L, if π l = (i, j) then x l else 0 := by rfl

@[simp, grind =]
lemma sparsePlacementMatrix_apply {L m n : ℕ} (π : Fin L ↪ Fin m × Fin n) (x : Fin L → ℝ)
    (i : Fin m) (j : Fin n) :
    sparsePlacementMatrix π x i j = ∑ l : Fin L, if π l = (i, j) then x l else 0 := by rfl

/-- Evaluation of `sparsePlacementMatrix` at a placed coordinate $\pi(l)$ recovers $x_l$. -/
lemma sparsePlacementMatrix_apply_eq {L m n : ℕ} (π : Fin L ↪ Fin m × Fin n) (x : Fin L → ℝ)
    (l : Fin L) :
    sparsePlacementMatrix π x (π l).1 (π l).2 = x l := by
  rw [sparsePlacementMatrix_apply]
  have hrew : (fun l' : Fin L ↦ if π l' = ((π l).1, (π l).2) then x l' else 0) =
      fun l' : Fin L ↦ if l' = l then x l' else 0 := by
    ext l'
    by_cases hl : l' = l
    · subst hl; simp
    · have hne : π l' ≠ ((π l).1, (π l).2) := fun h ↦ hl (π.injective (h.trans Prod.mk.eta))
      simp [hl, hne]
  rw [hrew, Finset.sum_ite_eq']
  simp

/-- Outside the range of the placement embedding $\pi$, every entry of `sparsePlacementMatrix`
vanishes. -/
lemma sparsePlacementMatrix_apply_eq_zero {L m n : ℕ} (π : Fin L ↪ Fin m × Fin n)
    (x : Fin L → ℝ) {i : Fin m} {j : Fin n} (hij : (i, j) ∉ Set.range π) :
    sparsePlacementMatrix π x i j = 0 := by
  rw [sparsePlacementMatrix_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hne : π l ≠ (i, j) := fun h ↦ hij ⟨l, h⟩
  simp [hne]

/-- The number of nonzero entries of `sparsePlacementMatrix π x` is at most $L$. -/
theorem card_support_sparsePlacementMatrix_le {L m n : ℕ} (π : Fin L ↪ Fin m × Fin n)
    (x : Fin L → ℝ) :
    (Finset.univ.filter fun p : Fin m × Fin n ↦
      sparsePlacementMatrix π x p.1 p.2 ≠ 0).card ≤ L := by
  classical
  have hsub : (Finset.univ.filter fun p : Fin m × Fin n ↦
      sparsePlacementMatrix π x p.1 p.2 ≠ 0) ⊆ Finset.univ.image π := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Finset.mem_image] at hp ⊢
    by_contra hnot
    exact hp (sparsePlacementMatrix_apply_eq_zero π x fun ⟨l, hl⟩ ↦ hnot ⟨l, hl⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_image_le).trans_eq (Fintype.card_fin L))

/-- Column support set $\{i \in \mathrm{Fin}\,m \mid (i, j) \in \mathrm{range}\,\pi\}$ induced by a
placement embedding $\pi : \mathrm{Fin}\,L \hookrightarrow \mathrm{Fin}\,m \times \mathrm{Fin}\,n$.
-/
noncomputable def sparsePlacementColumnSupport {L m n : ℕ} (π : Fin L ↪ Fin m × Fin n)
    (j : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦ (i, j) ∈ Set.range π

/-- Definitional unfolding of `sparsePlacementColumnSupport`. -/
lemma sparsePlacementColumnSupport_def {L m n : ℕ} (π : Fin L ↪ Fin m × Fin n) (j : Fin n) :
    sparsePlacementColumnSupport π j =
      (by classical exact Finset.univ.filter fun i : Fin m ↦ (i, j) ∈ Set.range π) := by rfl

@[simp, grind =]
lemma mem_sparsePlacementColumnSupport_iff {L m n : ℕ} {π : Fin L ↪ Fin m × Fin n}
    {j : Fin n} {i : Fin m} :
    i ∈ sparsePlacementColumnSupport π j ↔ (i, j) ∈ Set.range π := by
  rw [sparsePlacementColumnSupport_def]
  classical
  simp

/-- Placing the coordinate entries $G_{\pi(l)}$ of $G : \mathrm{Fin}\,m \to \mathrm{Fin}\,n \to
\mathbb{R}$ via `sparsePlacementMatrix π` coincides with `sparseGaussianMatrix` over
`sparsePlacementColumnSupport π`. -/
theorem sparsePlacementMatrix_eq_sparseGaussianMatrix {L m n : ℕ}
    (π : Fin L ↪ Fin m × Fin n) (G : Fin m → Fin n → ℝ) :
    sparsePlacementMatrix π (fun l ↦ G (π l).1 (π l).2) =
      sparseGaussianMatrix (sparsePlacementColumnSupport π) G := by
  ext i j
  rw [sparseGaussianMatrix_apply]
  split_ifs with hij
  · obtain ⟨l, hl⟩ := mem_sparsePlacementColumnSupport_iff.mp hij
    have hi : (π l).1 = i := congrArg Prod.fst hl
    have hj : (π l).2 = j := congrArg Prod.snd hl
    simpa only [hi, hj] using sparsePlacementMatrix_apply_eq π (fun l' ↦ G (π l').1 (π l').2) l
  · rw [mem_sparsePlacementColumnSupport_iff] at hij
    exact sparsePlacementMatrix_apply_eq_zero π _ hij

/-- Structured Toeplitz-like placement embedding sending $(q, i) \in \mathrm{Fin}\,r \times
\mathrm{Fin}\,m$ to $(i, (c_q + i) \bmod n)$ whenever $m \le n$ and $c : \mathrm{Fin}\,r
\hookrightarrow \mathrm{Fin}\,n$ is an injective starting-column schedule. -/
def toeplitzSparsePlacement {m n r : ℕ} [NeZero n] (c : Fin r ↪ Fin n) (_hm : m ≤ n) :
    Fin r × Fin m ↪ Fin m × Fin n where
  toFun p := (p.2, ⟨((c p.1).1 + p.2.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩)
  inj' p₁ p₂ h := by
    obtain ⟨q₁, i₁⟩ := p₁
    obtain ⟨q₂, i₂⟩ := p₂
    have hi : i₁ = i₂ := Prod.ext_iff.mp h |>.1
    subst hi
    have hmod : ((c q₁).1 + i₁.1) % n = ((c q₂).1 + i₁.1) % n :=
      Fin.mk.inj (Prod.ext_iff.mp h |>.2)
    have hq₁ : (c q₁).1 < n := (c q₁).2
    have hq₂ : (c q₂).1 < n := (c q₂).2
    have hmod_c : (c q₁).1 ≡ (c q₂).1 [MOD n] := Nat.ModEq.add_right_cancel' i₁.1 hmod
    have hval : (c q₁).1 = (c q₂).1 := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] using hmod_c
    exact Prod.ext (c.injective (Fin.ext hval)) rfl

/-- Definitional unfolding of `toeplitzSparsePlacement`. -/
lemma toeplitzSparsePlacement_def {m n r : ℕ} [NeZero n] (c : Fin r ↪ Fin n) (hm : m ≤ n) :
    (toeplitzSparsePlacement c hm : Fin r × Fin m → Fin m × Fin n) =
      fun p ↦ (p.2, ⟨((c p.1).1 + p.2.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩) := by rfl

@[simp, grind =]
lemma toeplitzSparsePlacement_apply {m n r : ℕ} [NeZero n] (c : Fin r ↪ Fin n) (hm : m ≤ n)
    (q : Fin r) (i : Fin m) :
    toeplitzSparsePlacement c hm (q, i) =
      (i, ⟨((c q).1 + i.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩) := by rfl

/-- Diagonal shift property of `toeplitzSparsePlacement`: advancing the row index by `1` advances
the cyclic column index by `1` modulo $n$. -/
theorem toeplitzSparsePlacement_shift {m n r : ℕ} [NeZero n] (c : Fin r ↪ Fin n) (hm : m ≤ n)
    (q : Fin r) (i : Fin m) (hi : i.1 + 1 < m) :
    toeplitzSparsePlacement c hm (q, ⟨i.1 + 1, hi⟩) =
      (⟨i.1 + 1, hi⟩, ⟨((toeplitzSparsePlacement c hm (q, i)).2.1 + 1) % n,
        Nat.mod_lt _ (NeZero.pos n)⟩) := by
  ext
  · rfl
  · simp only [toeplitzSparsePlacement_apply]
    rw [← Nat.add_assoc, Nat.mod_add_mod]

/-- Structured Toeplitz-like sparse $m \times n$ matrix constructed from $r$ shifted diagonals
starting at columns $c_1, \dots, c_r$. -/
def toeplitzSparseMatrix {m n r : ℕ} [NeZero n] (c : Fin r ↪ Fin n) (hm : m ≤ n)
    (x : Fin r × Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∑ p : Fin r × Fin m, if toeplitzSparsePlacement c hm p = (i, j) then x p else 0

/-- Definitional unfolding of `toeplitzSparseMatrix`. -/
lemma toeplitzSparseMatrix_def {m n r : ℕ} [NeZero n] (c : Fin r ↪ Fin n) (hm : m ≤ n)
    (x : Fin r × Fin m → ℝ) :
    toeplitzSparseMatrix c hm x =
      Matrix.of fun i j ↦
        ∑ p : Fin r × Fin m, if toeplitzSparsePlacement c hm p = (i, j) then x p else 0 := by rfl

@[simp, grind =]
lemma toeplitzSparseMatrix_apply {m n r : ℕ} [NeZero n] (c : Fin r ↪ Fin n) (hm : m ≤ n)
    (x : Fin r × Fin m → ℝ) (i : Fin m) (j : Fin n) :
    toeplitzSparseMatrix c hm x i j =
      ∑ p : Fin r × Fin m, if toeplitzSparsePlacement c hm p = (i, j) then x p else 0 := by rfl

/-- Each column of `toeplitzSparseMatrix` contains at most $r$ nonzero entries when $m \le n$. -/
theorem card_col_support_toeplitzSparseMatrix_le {m n r : ℕ} [NeZero n] (c : Fin r ↪ Fin n)
    (hm : m ≤ n) (x : Fin r × Fin m → ℝ) (j : Fin n) :
    (Finset.univ.filter fun i : Fin m ↦ toeplitzSparseMatrix c hm x i j ≠ 0).card ≤ r := by
  classical
  let h : Fin m → Fin n := fun i ↦ ⟨(j.1 + n - i.1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  have hinj : Function.Injective h := by
    intro i₁ i₂ heq
    have hmod : (j.1 + n - i₁.1) % n = (j.1 + n - i₂.1) % n := Fin.mk.inj heq
    have hi₁ : i₁.1 < n := lt_of_lt_of_le i₁.2 hm
    have hi₂ : i₂.1 < n := lt_of_lt_of_le i₂.2 hm
    have h1 : (j.1 + n - i₁.1) + i₁.1 = j.1 + n := Nat.sub_add_cancel (by omega)
    have h2 : (j.1 + n - i₂.1) + i₂.1 = j.1 + n := Nat.sub_add_cancel (by omega)
    have hmeq : (j.1 + n - i₂.1) + i₂.1 ≡ (j.1 + n - i₂.1) + i₁.1 [MOD n] := by
      calc (j.1 + n - i₂.1) + i₂.1
        _ = j.1 + n := h2
        _ = (j.1 + n - i₁.1) + i₁.1 := h1.symm
        _ ≡ (j.1 + n - i₂.1) + i₁.1 [MOD n] := Nat.ModEq.add_right i₁.1 hmod
    have hieq : i₂.1 ≡ i₁.1 [MOD n] := Nat.ModEq.add_left_cancel' (j.1 + n - i₂.1) hmeq
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] using hieq.symm)
  let S_j := Finset.univ.filter fun i : Fin m ↦ toeplitzSparseMatrix c hm x i j ≠ 0
  have hsub : S_j.image h ⊆ Finset.univ.image c := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    dsimp only [S_j] at hi
    rw [Finset.mem_filter, toeplitzSparseMatrix_apply] at hi
    by_contra hnot
    apply hi.2
    refine Finset.sum_eq_zero fun ⟨q, i'⟩ _ ↦ ?_
    rw [ite_eq_right]
    intro heq
    have hii' : i' = i := Prod.ext_iff.mp heq |>.1
    subst hii'
    have hmod : ((c q).1 + i'.1) % n = j.1 := Fin.mk.inj (Prod.ext_iff.mp heq |>.2)
    have hcq : (c q).1 < n := (c q).2
    have hi'n : i'.1 < n := lt_of_lt_of_le i'.2 hm
    have h1 : (j.1 + n - i'.1) + i'.1 = j.1 + n := Nat.sub_add_cancel (by omega)
    have hmeq : (c q).1 + i'.1 ≡ (j.1 + n - i'.1) + i'.1 [MOD n] := by
      rw [Nat.ModEq, hmod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    have hceq : (c q).1 ≡ j.1 + n - i'.1 [MOD n] := Nat.ModEq.add_right_cancel' i'.1 hmeq
    have hval : c q = h i' := Fin.ext (by
      simpa [h, Nat.ModEq, Nat.mod_eq_of_lt hcq] using hceq)
    exact hnot (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, hval⟩)
  calc S_j.card
    _ = (S_j.image h).card := (Finset.card_image_of_injective S_j hinj).symm
    _ ≤ (Finset.univ.image c).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
    _ = r := Fintype.card_fin r

/-- Column support set $\{i \in \mathrm{Fin}\,m \mid (i, j) \in \mathrm{range}\,
\mathrm{toeplitzSparsePlacement}\}$ of the structured Toeplitz-like sparse construction. -/
noncomputable def toeplitzColumnSupport {m n r : ℕ} [NeZero n] (c : Fin r ↪ Fin n)
    (hm : m ≤ n) (j : Fin n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i : Fin m ↦ (i, j) ∈ Set.range (toeplitzSparsePlacement c hm)

/-- Definitional unfolding of `toeplitzColumnSupport`. -/
lemma toeplitzColumnSupport_def {m n r : ℕ} [NeZero n] (c : Fin r ↪ Fin n)
    (hm : m ≤ n) (j : Fin n) :
    toeplitzColumnSupport c hm j =
      (by classical exact Finset.univ.filter fun i : Fin m ↦
        (i, j) ∈ Set.range (toeplitzSparsePlacement c hm)) := by rfl

@[simp, grind =]
lemma mem_toeplitzColumnSupport_iff {m n r : ℕ} [NeZero n] {c : Fin r ↪ Fin n}
    {hm : m ≤ n} {j : Fin n} {i : Fin m} :
    i ∈ toeplitzColumnSupport c hm j ↔ (i, j) ∈ Set.range (toeplitzSparsePlacement c hm) := by
  rw [toeplitzColumnSupport_def]
  classical
  simp

/-- Populating `toeplitzSparseMatrix c hm` with the corresponding coordinates of a dense matrix
$G : \mathrm{Fin}\,m \to \mathrm{Fin}\,n \to \mathbb{R}$ coincides with `sparseGaussianMatrix`
over `toeplitzColumnSupport c hm`. -/
theorem toeplitzSparseMatrix_eq_sparseGaussianMatrix {m n r : ℕ} [NeZero n]
    (c : Fin r ↪ Fin n) (hm : m ≤ n) (G : Fin m → Fin n → ℝ) :
    toeplitzSparseMatrix c hm (fun p ↦
      G (toeplitzSparsePlacement c hm p).1 (toeplitzSparsePlacement c hm p).2) =
      sparseGaussianMatrix (toeplitzColumnSupport c hm) G := by
  ext i j
  rw [toeplitzSparseMatrix_apply, sparseGaussianMatrix_apply]
  split_ifs with hij
  · obtain ⟨p₀, hp₀⟩ := mem_toeplitzColumnSupport_iff.mp hij
    have hrew : (fun p : Fin r × Fin m ↦ if toeplitzSparsePlacement c hm p = (i, j) then
        G (toeplitzSparsePlacement c hm p).1 (toeplitzSparsePlacement c hm p).2 else 0) =
        fun p : Fin r × Fin m ↦ if p = p₀ then G i j else 0 := by
      ext p
      by_cases hp : p = p₀
      · subst hp; simp [hp₀]
      · have hne : toeplitzSparsePlacement c hm p ≠ (i, j) := fun h ↦
          hp ((toeplitzSparsePlacement c hm).injective (h.trans hp₀.symm))
        simp [hp, hne]
    rw [hrew, Finset.sum_ite_eq']
    simp
  · rw [mem_toeplitzColumnSupport_iff] at hij
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : toeplitzSparsePlacement c hm p ≠ (i, j) := fun h ↦ hij ⟨p, h⟩
    simp [hne]

/-- For a square $n \times n$ structured Toeplitz-like placement with $r$ distinct cyclic diagonals,
every column support `toeplitzColumnSupport c le_rfl j` has exact cardinality $r$. -/
theorem card_toeplitzColumnSupport_eq {n r : ℕ} [NeZero n] (c : Fin r ↪ Fin n) (j : Fin n) :
    (toeplitzColumnSupport c (le_refl n) j).card = r := by
  let φFun : Fin r → Fin n := fun q ↦ ⟨(j.1 + n - (c q).1) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  have hφ_inj : Function.Injective φFun := by
    intro q₁ q₂ heq
    have hmod : j.1 + n - (c q₁).1 ≡ j.1 + n - (c q₂).1 [MOD n] := Fin.mk.inj heq
    have hq₁ : (c q₁).1 < n := (c q₁).2
    have hq₂ : (c q₂).1 < n := (c q₂).2
    have h1 : (j.1 + n - (c q₁).1) + (c q₁).1 = j.1 + n := Nat.sub_add_cancel (by omega)
    have h2 : (j.1 + n - (c q₂).1) + (c q₂).1 = j.1 + n := Nat.sub_add_cancel (by omega)
    have hmeq : (j.1 + n - (c q₂).1) + (c q₂).1 ≡
        (j.1 + n - (c q₂).1) + (c q₁).1 [MOD n] := by
      calc (j.1 + n - (c q₂).1) + (c q₂).1
        _ = j.1 + n := h2
        _ = (j.1 + n - (c q₁).1) + (c q₁).1 := h1.symm
        _ ≡ (j.1 + n - (c q₂).1) + (c q₁).1 [MOD n] := hmod.add_right (c q₁).1
    have hceq : (c q₂).1 ≡ (c q₁).1 [MOD n] :=
      Nat.ModEq.add_left_cancel' (j.1 + n - (c q₂).1) hmeq
    exact c.injective (Fin.ext (by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] using hceq.symm))
  have heq : toeplitzColumnSupport c (le_refl n) j =
      (Finset.univ : Finset (Fin r)).map ⟨φFun, hφ_inj⟩ := by
    ext i
    rw [mem_toeplitzColumnSupport_iff, Finset.mem_map]
    constructor
    · rintro ⟨⟨q, i'⟩, hp⟩
      have hii' : i' = i := Prod.ext_iff.mp hp |>.1
      subst hii'
      have hmod : ((c q).1 + i'.1) % n = j.1 := Fin.mk.inj (Prod.ext_iff.mp hp |>.2)
      have hcq : (c q).1 < n := (c q).2
      have h1 : (c q).1 + (j.1 + n - (c q).1) = j.1 + n := by omega
      have hmeq : (c q).1 + i'.1 ≡ (c q).1 + (j.1 + n - (c q).1) [MOD n] := by
        rw [Nat.ModEq, hmod, h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      have hieq : i'.1 ≡ j.1 + n - (c q).1 [MOD n] := Nat.ModEq.add_left_cancel' (c q).1 hmeq
      refine ⟨q, Finset.mem_univ q, ?_⟩
      simp only [Function.Embedding.coeFn_mk, φFun]
      exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i'.2] using hieq.symm)
    · rintro ⟨q, _, rfl⟩
      refine ⟨(q, φFun q), ?_⟩
      ext
      · rfl
      · simp only [toeplitzSparsePlacement_apply, φFun]
        have hcq : (c q).1 < n := (c q).2
        rw [Nat.add_mod_mod, show (c q).1 + (j.1 + n - (c q).1) = j.1 + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  rw [heq, Finset.card_map, Finset.card_fin]

end SparseConstructions

/-! ### 3. Canonical Gaussian matrix probability space -/

section GaussianMatrixSpace

/-- Canonical i.i.d. centered Gaussian probability measure
$\mathcal{N}(0, v)^{\otimes (m \times n)}$ on `Fin m → Fin n → ℝ`. -/
noncomputable def gaussianMatrixMeasure (m n : ℕ) (v : ℝ≥0) :
    Measure (Fin m → Fin n → ℝ) :=
  Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) v

/-- Definitional unfolding of `gaussianMatrixMeasure`. -/
lemma gaussianMatrixMeasure_def (m n : ℕ) (v : ℝ≥0) :
    gaussianMatrixMeasure m n v =
      Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) v := by rfl

/-- `gaussianMatrixMeasure m n v` is a probability measure for all dimensions $m, n : \mathbb{N}$
and variance parameter $v : \mathbb{R}_{\ge 0}$. -/
instance isProbabilityMeasure_gaussianMatrixMeasure (m n : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianMatrixMeasure m n v) := by
  rw [gaussianMatrixMeasure_def]
  infer_instance

/-- Every coordinate entry `(i, j) ↦ G i j` under `gaussianMatrixMeasure m n v` has marginal
distribution `gaussianReal 0 v`. -/
theorem hasLaw_coord_gaussianMatrixMeasure (m n : ℕ) (v : ℝ≥0) (i : Fin m) (j : Fin n) :
    HasLaw (fun G : Fin m → Fin n → ℝ ↦ G i j) (gaussianReal 0 v)
      (gaussianMatrixMeasure m n v) := by
  rw [gaussianMatrixMeasure_def]
  have hrow : HasLaw (fun G : Fin m → Fin n → ℝ ↦ G i)
      (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) v)
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) v) :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hcol : HasLaw (fun r : Fin n → ℝ ↦ r j) (gaussianReal 0 v)
      (Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) v) :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  exact hcol.comp hrow

/-- All coordinate entries `(p : Fin m × Fin n) ↦ G p.1 p.2` are mutually independent under
`gaussianMatrixMeasure m n v`. -/
theorem iIndepFun_coord_gaussianMatrixMeasure (m n : ℕ) (v : ℝ≥0) :
    iIndepFun (fun (p : Fin m × Fin n) (G : Fin m → Fin n → ℝ) ↦ G p.1 p.2)
      (gaussianMatrixMeasure m n v) := by
  let μSigma : Measure ((i : Fin m) × Fin n → ℝ) :=
    Measure.pi fun _ : (i : Fin m) × Fin n ↦ gaussianReal (0 : ℝ) v
  let curryEquiv : ((i : Fin m) × Fin n → ℝ) ≃ᵐ (Fin m → Fin n → ℝ) :=
    MeasurableEquiv.piCurry (fun (_ : Fin m) (_ : Fin n) ↦ ℝ)
  have hmp : MeasurePreserving curryEquiv.symm (gaussianMatrixMeasure m n v) μSigma := by
    rw [gaussianMatrixMeasure_def]
    exact (TauCeti.measurePreserving_piCurry
      (fun (_ : Fin m) (_ : Fin n) ↦ gaussianReal (0 : ℝ) v)).symm
  have hindSigma : iIndepFun (fun (q : (i : Fin m) × Fin n) (x : (i : Fin m) × Fin n → ℝ) ↦ x q)
      μSigma :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hindProd : iIndepFun (fun (p : Fin m × Fin n) (x : (i : Fin m) × Fin n → ℝ) ↦
      x ⟨p.1, p.2⟩) μSigma :=
    hindSigma.precomp (Equiv.sigmaEquivProd (Fin m) (Fin n)).symm.injective
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S B hB
  have hpre_eq : curryEquiv.symm ⁻¹'
      (⋂ p ∈ S, (fun x : (i : Fin m) × Fin n → ℝ ↦ x ⟨p.1, p.2⟩) ⁻¹' B p) =
      ⋂ p ∈ S, (fun G : Fin m → Fin n → ℝ ↦ G p.1 p.2) ⁻¹' B p := by
    ext G
    simp only [mem_preimage, mem_iInter]
    rfl
  have hmeas_int : MeasurableSet
      (⋂ p ∈ S, (fun x : (i : Fin m) × Fin n → ℝ ↦ x ⟨p.1, p.2⟩) ⁻¹' B p) :=
    MeasurableSet.biInter S.countable_toSet fun p hp ↦
      (measurable_pi_apply (⟨p.1, p.2⟩ : (i : Fin m) × Fin n)) (hB p hp)
  rw [← hpre_eq, hmp.measure_preimage hmeas_int.nullMeasurableSet]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindProd S hB]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hsingle : curryEquiv.symm ⁻¹' ((fun x : (i : Fin m) × Fin n → ℝ ↦ x ⟨p.1, p.2⟩) ⁻¹' B p) =
      (fun G : Fin m → Fin n → ℝ ↦ G p.1 p.2) ⁻¹' B p := by
    ext G
    simp only [mem_preimage]
    rfl
  rw [← hsingle, hmp.measure_preimage
    ((measurable_pi_apply (⟨p.1, p.2⟩ : (i : Fin m) × Fin n)) (hB p hp)).nullMeasurableSet]

/-- Restricting a Gaussian matrix under `gaussianMatrixMeasure m n v` along an injective row index
embedding $J : \mathrm{Fin}\,m' \hookrightarrow \mathrm{Fin}\,m$ is measure-preserving onto
`gaussianMatrixMeasure m' n v`. -/
theorem measurePreserving_submatrix_gaussianMatrixMeasure {m' m n : ℕ}
    (J : Fin m' ↪ Fin m) (v : ℝ≥0) :
    MeasurePreserving (fun (G : Fin m → Fin n → ℝ) (i' : Fin m') (j : Fin n) ↦ G (J i') j)
      (gaussianMatrixMeasure m n v) (gaussianMatrixMeasure m' n v) := by
  rw [gaussianMatrixMeasure_def, gaussianMatrixMeasure_def]
  exact TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ gaussianReal (0 : ℝ) v) J

/-- Scaling every entry of a matrix drawn from `gaussianMatrixMeasure m n v` by a real constant `a`
pushes `gaussianMatrixMeasure m n v` forward to
`gaussianMatrixMeasure m n (NNReal.mk (a ^ 2) (sq_nonneg _) * v)`. -/
theorem gaussianMatrixMeasure_map_const_mul (m n : ℕ) (v : ℝ≥0) (a : ℝ) :
    (gaussianMatrixMeasure m n v).map (fun (G : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) ↦
        a * G i j) =
      gaussianMatrixMeasure m n (NNReal.mk (a ^ 2) (sq_nonneg _) * v) := by
  let v' : ℝ≥0 := NNReal.mk (a ^ 2) (sq_nonneg _) * v
  have hmp : MeasurePreserving
      (fun (G : Fin m → Fin n → ℝ) (i : Fin m) (j : Fin n) ↦ a * G i j)
      (gaussianMatrixMeasure m n v) (gaussianMatrixMeasure m n v') := by
    rw [gaussianMatrixMeasure_def, gaussianMatrixMeasure_def]
    refine measurePreserving_pi _ _ fun _ ↦ measurePreserving_pi _ _ fun _ ↦ ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul a, mul_zero]
  exact hmp.map_eq

end GaussianMatrixSpace

end Papers.arxiv_2106_00509
