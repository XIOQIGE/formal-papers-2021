module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Mickelin, Sertac Karaman, "Recovering
   orthogonal tensors under arbitrarily strong, but locally correlated, noise",
   arXiv:2102.09661, https://arxiv.org/abs/2102.09661. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09661.Defs
public import Papers.arxiv_2102_09661.Genericity

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Step 1 Coupled Sylvester System and Generic Injectivity (`lemma:lemma_proof` and `lemma:count`)

This module formalizes the first step of the tensor-recovery algorithm of `arXiv:2102.09661`:

1. Quadratic-support elimination (`draft.tex`, lines 383–404):
   `sylvesterQuad_eq_zero_of_not_mem_quadSuppSet`, `sylvesterMatrix_add_unknownMatSubmodule`,
   and consistency `sylvesterEqsHold_of_corrupted`.
2. Auxiliary matrix-equation kernel (`\ref{lemma:lemma_proof}`, `draft.tex`, lines 591–608):
   `IsLemmaProofKernel` and `isGenericOnSpace_lemma_proof`.
3. Generic full column rank of the Step 1 coupled Sylvester system (`\ref{lemma:count}` Part 1,
   `draft.tex`, lines 412–425, 610–645): `isGenericOnStiefel_sylvesterMatrix_injective` and
   `sylvesterEqsHold_unique_outerRows`.

## Source correspondence

* `draft.tex` (`arXiv:2102.09661`):
  - Section `\ref{sec:details1}` (lines 383–425): unlabelled quadratic-support lemma,
    `\eqref{eq:sylvester}`, `\eqref{eq:cond_lemma}`, Lemma `\ref{lemma:count}` Part 1.
  - Appendix `\ref{sec:proof_lemma_count}` (lines 588–645): Lemma `\ref{lemma:lemma_proof}` and
    full-column-rank witness proof of Lemma `\ref{lemma:count}` Part 1.

## Formalization Notes

None for the declarations in this module (Part 2 of `\ref{lemma:count}` is treated separately).
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators Matrix

/-! ### 1. Quadratic-support elimination and Step 1 system consistency -/

section QuadSupportAndConsistency

private lemma not_mem_unknownSliceSupport_of_not_mem_quadSuppSet {n b i j : ℕ}
    (hd : Disjoint (intervalSet n i b) (intervalSet n j b))
    {p q c : Fin n} (hpq : (p, q) ∉ quadSuppSet n b i j)
    (hpc : (p, c) ∈ unknownSliceSupport n b i) :
    (q, c) ∉ unknownSliceSupport n b j := by
  intro hqc
  rw [mem_unknownSliceSupport_iff] at hpc hqc
  rw [mem_quadSuppSet_iff] at hpq
  dsimp only at hpc hqc hpq
  push Not at hpq
  rcases hpq with ⟨hpqd, hpi, _, _, hqj⟩
  have hci : natDist p.1 c.1 ≤ b ∨ natDist c.1 i ≤ b := by
    rcases hpc with h | h | h
    · exact Or.inl h
    · exact absurd (le_trans h (by omega)) (not_le_of_gt hpi)
    · exact Or.inr h
  have hcj : natDist q.1 c.1 ≤ b ∨ natDist c.1 j ≤ b := by
    rcases hqc with h | h | h
    · exact Or.inl h
    · exact absurd (le_trans h (by omega)) (not_le_of_gt hqj)
    · exact Or.inr h
  rcases hci with hpc' | hci' <;> rcases hcj with hqc' | hcj'
  · have htri := natDist_triangle p.1 c.1 q.1
    rw [natDist_comm c.1 q.1] at htri
    omega
  · have htri := natDist_triangle p.1 c.1 j
    omega
  · have htri := natDist_triangle q.1 c.1 i
    omega
  · exact Finset.disjoint_left.mp hd (mem_intervalSet_iff.mpr hci')
      (mem_intervalSet_iff.mpr hcj')

private lemma not_mem_quadSuppSet_swap_pts {n b i j : ℕ} {p q : Fin n}
    (hpq : (p, q) ∉ quadSuppSet n b i j) : (q, p) ∉ quadSuppSet n b i j := by
  intro h
  apply hpq
  simp only [mem_quadSuppSet_iff, natDist_comm] at h ⊢
  tauto

private lemma not_mem_quadSuppSet_swap_idx {n b i j : ℕ} {p q : Fin n}
    (hpq : (p, q) ∉ quadSuppSet n b i j) : (p, q) ∉ quadSuppSet n b j i := by
  intro h
  apply hpq
  simp only [mem_quadSuppSet_iff] at h ⊢
  tauto

/-- Unlabelled Lemma (`draft.tex`, lines 383–404): if `\mathcal{I}_i(b)` and `\mathcal{I}_j(b)`
are disjoint and `N₁ ∈ \mathcal{U}(i)`, `N₂ ∈ \mathcal{U}(j)`, then `N₂ * N₁ᵀ - N₁ * N₂ᵀ`
vanishes outside `quadSuppSet n b i j`. -/
theorem sylvesterQuad_eq_zero_of_not_mem_quadSuppSet {n b i j : ℕ}
    (hd : Disjoint (intervalSet n i b) (intervalSet n j b))
    {N₁ N₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : N₁ ∈ unknownMatSubmodule n b i) (h₂ : N₂ ∈ unknownMatSubmodule n b j)
    {p q : Fin n} (hpq : (p, q) ∉ quadSuppSet n b i j) :
    sylvesterQuad N₁ N₂ p q = 0 := by
  rw [sylvesterQuad_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hleft : N₂ p c * N₁ q c = 0 := by
    by_cases hp : (p, c) ∈ unknownSliceSupport n b j
    · have hq : (q, c) ∉ unknownSliceSupport n b i :=
        not_mem_unknownSliceSupport_of_not_mem_quadSuppSet hd.symm
          (not_mem_quadSuppSet_swap_idx hpq) hp
      rw [mem_unknownMatSubmodule_iff.mp h₁ q c hq, mul_zero]
    · rw [mem_unknownMatSubmodule_iff.mp h₂ p c hp, zero_mul]
  have hright : N₁ p c * N₂ q c = 0 := by
    by_cases hp : (p, c) ∈ unknownSliceSupport n b i
    · have hq : (q, c) ∉ unknownSliceSupport n b j :=
        not_mem_unknownSliceSupport_of_not_mem_quadSuppSet hd hpq hp
      rw [mem_unknownMatSubmodule_iff.mp h₂ q c hq, mul_zero]
    · rw [mem_unknownMatSubmodule_iff.mp h₁ p c hp, zero_mul]
  rw [hleft, hright, sub_zero]

/-- Adding noise matrices `X i ∈ \mathcal{U}(k_i)` to slices `T i` does not alter
`sylvesterMatrix b`. -/
theorem sylvesterMatrix_add_unknownMatSubmodule {n b m : ℕ}
    {T X M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ i : Fin m, X i ∈ unknownMatSubmodule n b (sliceIndex b i))
    (hM : ∀ i : Fin m, M i = T i + X i) :
    sylvesterMatrix b M = sylvesterMatrix b T := by
  ext e v
  rcases e with ⟨⟨i, j, p, q⟩, hij, hpq, hsupp⟩
  rcases v with ⟨⟨iv, r, c⟩, _, hrc⟩
  have hdisj : Disjoint (intervalSet n (sliceIndex b i) b)
      (intervalSet n (sliceIndex b j) b) :=
    disjoint_intervalSet_sliceIndex (Fin.val_injective.ne hij.ne)
  have hsupp_qp : (q, p) ∉ quadSuppSet n b (sliceIndex b i) (sliceIndex b j) :=
    not_mem_quadSuppSet_swap_pts hsupp
  have hsupp_ji : (p, q) ∉ quadSuppSet n b (sliceIndex b j) (sliceIndex b i) :=
    not_mem_quadSuppSet_swap_idx hsupp
  have hsupp_ji_qp : (q, p) ∉ quadSuppSet n b (sliceIndex b j) (sliceIndex b i) :=
    not_mem_quadSuppSet_swap_pts hsupp_ji
  simp only [sylvesterMatrix_apply]
  congr 1
  · by_cases hvi : iv = i
    · subst hvi
      simp only [↓reduceIte]
      by_cases hrp : r = p
      · subst hrp
        have hnot : (q, c) ∉ unknownSliceSupport n b (sliceIndex b j) :=
          not_mem_unknownSliceSupport_of_not_mem_quadSuppSet hdisj hsupp hrc
        have h1 : M j q c = T j q c := by
          rw [hM j, Matrix.add_apply, mem_unknownMatSubmodule_iff.mp (hX j) q c hnot, add_zero]
        simp [hpq.ne, h1]
      · by_cases hrq : r = q
        · subst hrq
          have hnot : (p, c) ∉ unknownSliceSupport n b (sliceIndex b j) :=
            not_mem_unknownSliceSupport_of_not_mem_quadSuppSet hdisj hsupp_qp hrc
          have h2 : M j p c = T j p c := by
            rw [hM j, Matrix.add_apply, mem_unknownMatSubmodule_iff.mp (hX j) p c hnot, add_zero]
          simp [hrp, h2]
        · simp [hrp, hrq]
    · simp [hvi]
  · by_cases hvj : iv = j
    · subst hvj
      simp only [↓reduceIte]
      by_cases hrq : r = q
      · subst hrq
        have hnot : (p, c) ∉ unknownSliceSupport n b (sliceIndex b i) :=
          not_mem_unknownSliceSupport_of_not_mem_quadSuppSet hdisj.symm hsupp_ji_qp hrc
        have h1 : M i p c = T i p c := by
          rw [hM i, Matrix.add_apply, mem_unknownMatSubmodule_iff.mp (hX i) p c hnot, add_zero]
        simp [hpq.ne', h1]
      · by_cases hrp : r = p
        · subst hrp
          have hnot : (q, c) ∉ unknownSliceSupport n b (sliceIndex b i) :=
            not_mem_unknownSliceSupport_of_not_mem_quadSuppSet hdisj.symm hsupp_ji hrc
          have h2 : M i q c = T i q c := by
            rw [hM i, Matrix.add_apply, mem_unknownMatSubmodule_iff.mp (hX i) q c hnot, add_zero]
          simp [hrq, h2]
        · simp [hrp, hrq]
    · simp [hvj]

/-- Consistency of the Step 1 linear Sylvester system `\eqref{eq:sylvester}` on corrupted slices
`M i = cpSliceMatrix A B C k_i + X i` with `B.IsOrthonormalCols` and `X i ∈ \mathcal{U}(k_i)`. -/
theorem sylvesterEqsHold_of_corrupted {n r b m : ℕ}
    {A B C : Matrix (Fin n) (Fin r) ℝ} (hB : B.IsOrthonormalCols)
    (hi_lt : ∀ i : Fin m, sliceIndex b i < n)
    {X M : Fin m → Matrix (Fin n) (Fin n) ℝ}
    (hX : ∀ i : Fin m, X i ∈ unknownMatSubmodule n b (sliceIndex b i))
    (hM : ∀ i : Fin m, M i = cpSliceMatrix A B C ⟨sliceIndex b i, hi_lt i⟩ + X i) :
    sylvesterEqsHold b M (fun i ↦ outerRowsPart n (sliceIndex b i) b (X i)) ∧
      sylvesterMatrix b M *ᵥ
        matricesToVarVec b (fun i ↦ outerRowsPart n (sliceIndex b i) b (X i)) =
        sylvesterRhsVec b M := by
  let X' : Fin m → Matrix (Fin n) (Fin n) ℝ :=
    fun i ↦ outerRowsPart n (sliceIndex b i) b (X i)
  have heqs : sylvesterEqsHold b M X' := by
    rw [sylvesterEqsHold_iff]
    intro i j p q hpq
    by_cases hij : i = j
    · subst hij
      have hL : sylvesterPair (M i) (M i) (X' i) (X' i) p q = 0 := by
        have hs := congrFun (congrFun (sylvesterPair_swap (M i) (M i) (X' i) (X' i)) p) q
        simp only [Matrix.neg_apply] at hs
        linarith
      have hR : sylvesterRhs (M i) (M i) p q = 0 := by
        have hs := congrFun (congrFun (sylvesterRhs_swap (M i) (M i)) p) q
        simp only [Matrix.neg_apply] at hs
        linarith
      rw [hL, hR]
    · have hpq' := hpq
      rw [mem_quadSuppSet_iff] at hpq'
      dsimp only at hpq'
      push Not at hpq'
      rcases hpq' with ⟨_, hpi, hqi, hpj, hqj⟩
      have hpi_not : p ∉ intervalSet n (sliceIndex b i) (2 * b) := by
        rw [mem_intervalSet_iff]; omega
      have hqi_not : q ∉ intervalSet n (sliceIndex b i) (2 * b) := by
        rw [mem_intervalSet_iff]; omega
      have hpj_not : p ∉ intervalSet n (sliceIndex b j) (2 * b) := by
        rw [mem_intervalSet_iff]; omega
      have hqj_not : q ∉ intervalSet n (sliceIndex b j) (2 * b) := by
        rw [mem_intervalSet_iff]; omega
      have hpair : sylvesterPair (M i) (M j) (X' i) (X' j) p q =
          sylvesterPair (M i) (M j) (X i) (X j) p q := by
        simp only [sylvesterPair_apply, X', outerRowsPart_apply, hpi_not, hqi_not,
          hpj_not, hqj_not, ↓reduceIte]
      have hid := congrFun (congrFun (sylvesterPair_add_quad_eq_rhs (A := A) (C := C) hB
        ⟨sliceIndex b i, hi_lt i⟩ ⟨sliceIndex b j, hi_lt j⟩ (X i) (X j)) p) q
      simp only [Matrix.add_apply, ← hM i, ← hM j] at hid
      have hquad : sylvesterQuad (X i) (X j) p q = 0 :=
        sylvesterQuad_eq_zero_of_not_mem_quadSuppSet
          (disjoint_intervalSet_sliceIndex (Fin.val_injective.ne hij)) (hX i) (hX j) hpq
      rw [hpair, ← hid, hquad, add_zero]
  refine ⟨heqs, ?_⟩
  rw [← sylvesterEqsHold_iff_matrix_mulVec]
  rwa [varVecToMatrices_matricesToVarVec fun i ↦
    outerRowsPart_mem_unknownOuterRowsSubmodule (hX i)]

end QuadSupportAndConsistency

/-! ### 2. Generic kernel property `lemma:lemma_proof` (`p = m`) -/

section LemmaProof

/-- Kernel property of Lemma `\ref{lemma:lemma_proof}` (with `p = m`): any `Y₁, Y₂, Y₃`
supported on pairwise disjoint row sets `I₁, I₂, I₃` with at most `m` nonzeros per column and
satisfying `A₂ * Y₁ = -(A₁ * Y₂)ᵀ`, `A₃ * Y₁ = -(A₁ * Y₃)ᵀ`, `A₃ * Y₂ = -(A₂ * Y₃)ᵀ` must
vanish. -/
def IsLemmaProofKernel (m n : ℕ) (A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ I₁ I₂ I₃ : Finset (Fin n),
    Disjoint I₁ I₂ → Disjoint I₁ I₃ → Disjoint I₂ I₃ →
    ∀ Y₁ Y₂ Y₃ : Matrix (Fin n) (Fin m) ℝ,
      (∀ r c, r ∉ I₁ → Y₁ r c = 0) →
      (∀ r c, r ∉ I₂ → Y₂ r c = 0) →
      (∀ r c, r ∉ I₃ → Y₃ r c = 0) →
      Y₁ ∈ Matrix.l0SparseColSet m (Fin n) (Fin m) →
      Y₂ ∈ Matrix.l0SparseColSet m (Fin n) (Fin m) →
      Y₃ ∈ Matrix.l0SparseColSet m (Fin n) (Fin m) →
      A₂ * Y₁ = -(A₁ * Y₂)ᵀ →
      A₃ * Y₁ = -(A₁ * Y₃)ᵀ →
      A₃ * Y₂ = -(A₂ * Y₃)ᵀ →
      Y₁ = 0 ∧ Y₂ = 0 ∧ Y₃ = 0

private lemma eq_zero_of_vandermonde_mulVec_eq_zero {m n : ℕ}
    {S : Finset (Fin n)} (hS : S.card ≤ m) {v : Fin n → ℝ}
    (hv_supp : ∀ r, r ∉ S → v r = 0)
    (hv_eq : ∀ i : Fin m, (∑ r : Fin n, (r.1 : ℝ) ^ i.1 * v r) = 0) :
    v = 0 := by
  let e : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
  have hfv : ∀ i : Fin S.card, (∑ t : Fin S.card, v (e t).1 * ((e t).1.1 : ℝ) ^ i.1) = 0 := by
    intro i
    have hi := hv_eq ⟨i.1, i.2.trans_le hS⟩
    have hsum : (∑ r : Fin n, (r.1 : ℝ) ^ i.1 * v r) =
        ∑ t : Fin S.card, v (e t).1 * ((e t).1.1 : ℝ) ^ i.1 := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun r _ hr ↦ by simp [hv_supp r hr])]
      rw [← Finset.sum_coe_sort S]
      rw [← Equiv.sum_comp e (fun x : S ↦ (x.1.1 : ℝ) ^ i.1 * v x.1)]
      exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    rw [← hsum]
    exact hi
  have hinj : Function.Injective (fun t : Fin S.card ↦ ((e t).1.1 : ℝ)) := by
    intro t₁ t₂ h
    exact e.injective (Subtype.ext (Fin.ext (Nat.cast_injective h)))
  have hz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj hfv
  ext r
  by_cases hr : r ∈ S
  · have h := congrFun hz (e.symm ⟨r, hr⟩)
    simpa using h
  · exact hv_supp r hr

private abbrev LemmaSuppSpec (m n : ℕ) : Type :=
  { t : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) ×
      (Fin m → Finset (Fin n)) × (Fin m → Finset (Fin n)) × (Fin m → Finset (Fin n)) //
    Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2.1 ∧ Disjoint t.2.1 t.2.2.1 ∧
    (∀ c, t.2.2.2.1 c ⊆ t.1 ∧ (t.2.2.2.1 c).card ≤ m) ∧
    (∀ c, t.2.2.2.2.1 c ⊆ t.2.1 ∧ (t.2.2.2.2.1 c).card ≤ m) ∧
    (∀ c, t.2.2.2.2.2 c ⊆ t.2.2.1 ∧ (t.2.2.2.2.2 c).card ≤ m) }

private abbrev LemmaSuppVar {m n : ℕ} (S₁ S₂ S₃ : Fin m → Finset (Fin n)) : Type :=
  ((c : Fin m) × {r : Fin n // r ∈ S₁ c}) ⊕
  ((c : Fin m) × {r : Fin n // r ∈ S₂ c}) ⊕
  ((c : Fin m) × {r : Fin n // r ∈ S₃ c})

private noncomputable def lemmaProofPolyMat {m n : ℕ} (S₁ S₂ S₃ : Fin m → Finset (Fin n)) :
    Matrix (Fin 3 × Fin m × Fin m) (LemmaSuppVar S₁ S₂ S₃)
      (MvPolynomial (Fin 3 × Fin m × Fin n) ℝ) :=
  Matrix.of fun eqIdx varIdx ↦
    match eqIdx, varIdx with
    | (0, a, c), Sum.inl ⟨cv, r⟩ =>
        if cv = c then MvPolynomial.X (1, a, r.1) else 0
    | (0, a, c), Sum.inr (Sum.inl ⟨cv, r⟩) =>
        if cv = a then MvPolynomial.X (0, c, r.1) else 0
    | (0, _, _), Sum.inr (Sum.inr _) => 0
    | (1, a, c), Sum.inl ⟨cv, r⟩ =>
        if cv = c then MvPolynomial.X (2, a, r.1) else 0
    | (1, _, _), Sum.inr (Sum.inl _) => 0
    | (1, a, c), Sum.inr (Sum.inr ⟨cv, r⟩) =>
        if cv = a then MvPolynomial.X (0, c, r.1) else 0
    | (2, _, _), Sum.inl _ => 0
    | (2, a, c), Sum.inr (Sum.inl ⟨cv, r⟩) =>
        if cv = c then MvPolynomial.X (2, a, r.1) else 0
    | (2, a, c), Sum.inr (Sum.inr ⟨cv, r⟩) =>
        if cv = a then MvPolynomial.X (1, c, r.1) else 0

private def lemmaTripleCoords {m n : ℕ}
    (x : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) :
    Fin 3 × Fin m × Fin n → ℝ
  | (0, i, j) => x.1 i j
  | (1, i, j) => x.2.1 i j
  | (2, i, j) => x.2.2 i j

private lemma continuous_lemmaTripleCoords {m n : ℕ} :
    Continuous (lemmaTripleCoords (m := m) (n := n)) := by
  refine continuous_pi fun v ↦ ?_
  rcases v with ⟨k, i, j⟩
  fin_cases k
  · exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  · exact (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_fst.comp continuous_snd))
  · exact (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_snd.comp continuous_snd))

private def coordsToLemmaTriple {m n : ℕ} (y : Fin 3 × Fin m × Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ :=
  (Matrix.of fun i j ↦ y (0, i, j),
   Matrix.of fun i j ↦ y (1, i, j),
   Matrix.of fun i j ↦ y (2, i, j))

private lemma continuous_coordsToLemmaTriple {m n : ℕ} :
    Continuous (coordsToLemmaTriple (m := m) (n := n)) :=
  (continuous_matrix fun i j ↦ continuous_apply (0, i, j)).prodMk
    ((continuous_matrix fun i j ↦ continuous_apply (1, i, j)).prodMk
      (continuous_matrix fun i j ↦ continuous_apply (2, i, j)))

private def lemmaTripleHomeo {m n : ℕ} :
    (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ) ≃ₜ
      (Fin 3 × Fin m × Fin n → ℝ) where
  toFun := lemmaTripleCoords
  invFun := coordsToLemmaTriple
  left_inv x := by
    rcases x with ⟨A₁, A₂, A₃⟩
    ext i j <;> rfl
  right_inv y := by
    ext ⟨k, i, j⟩
    fin_cases k <;> rfl
  continuous_toFun := continuous_lemmaTripleCoords
  continuous_invFun := continuous_coordsToLemmaTriple

private lemma lemmaProofPolyMat_mulVec_eq {m n : ℕ}
    {S₁ S₂ S₃ : Fin m → Finset (Fin n)}
    (A₁ A₂ A₃ : Matrix (Fin m) (Fin n) ℝ)
    (v : LemmaSuppVar S₁ S₂ S₃ → ℝ) :
    let Y₁ : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.of fun r c ↦ if hr : r ∈ S₁ c then v (Sum.inl ⟨c, ⟨r, hr⟩⟩) else 0
    let Y₂ : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.of fun r c ↦ if hr : r ∈ S₂ c then v (Sum.inr (Sum.inl ⟨c, ⟨r, hr⟩⟩)) else 0
    let Y₃ : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.of fun r c ↦ if hr : r ∈ S₃ c then v (Sum.inr (Sum.inr ⟨c, ⟨r, hr⟩⟩)) else 0
    let L := (lemmaProofPolyMat S₁ S₂ S₃).map (MvPolynomial.eval (lemmaTripleCoords (A₁, A₂, A₃)))
    (∀ a c, (L *ᵥ v) (0, a, c) = (A₂ * Y₁ + (A₁ * Y₂)ᵀ) a c) ∧
    (∀ a c, (L *ᵥ v) (1, a, c) = (A₃ * Y₁ + (A₁ * Y₃)ᵀ) a c) ∧
    (∀ a c, (L *ᵥ v) (2, a, c) = (A₃ * Y₂ + (A₂ * Y₃)ᵀ) a c) := by
  classical
  intro Y₁ Y₂ Y₃ L
  have hsum1 : ∀ (B : Matrix (Fin m) (Fin n) ℝ) (a c : Fin m),
      (∑ x : (c : Fin m) × {r : Fin n // r ∈ S₁ c},
        (if x.1 = c then B a x.2.1 else 0) * v (Sum.inl x)) = (B * Y₁) a c := by
    intro B a c
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single c (fun c' _ hc' ↦ Finset.sum_eq_zero fun r _ ↦ by simp [hc'])
      (fun hc ↦ (hc (Finset.mem_univ c)).elim)]
    simp only [↓reduceIte, Y₁, Matrix.of_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (S₁ c))
      (fun r _ hr ↦ by simp [hr])]
    rw [← Finset.sum_coe_sort (S₁ c)]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
  have hsum2 : ∀ (B : Matrix (Fin m) (Fin n) ℝ) (a c : Fin m),
      (∑ x : (c : Fin m) × {r : Fin n // r ∈ S₂ c},
        (if x.1 = c then B a x.2.1 else 0) * v (Sum.inr (Sum.inl x))) = (B * Y₂) a c := by
    intro B a c
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single c (fun c' _ hc' ↦ Finset.sum_eq_zero fun r _ ↦ by simp [hc'])
      (fun hc ↦ (hc (Finset.mem_univ c)).elim)]
    simp only [↓reduceIte, Y₂, Matrix.of_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (S₂ c))
      (fun r _ hr ↦ by simp [hr])]
    rw [← Finset.sum_coe_sort (S₂ c)]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
  have hsum3 : ∀ (B : Matrix (Fin m) (Fin n) ℝ) (a c : Fin m),
      (∑ x : (c : Fin m) × {r : Fin n // r ∈ S₃ c},
        (if x.1 = c then B a x.2.1 else 0) * v (Sum.inr (Sum.inr x))) = (B * Y₃) a c := by
    intro B a c
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single c (fun c' _ hc' ↦ Finset.sum_eq_zero fun r _ ↦ by simp [hc'])
      (fun hc ↦ (hc (Finset.mem_univ c)).elim)]
    simp only [↓reduceIte, Y₃, Matrix.of_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (S₃ c))
      (fun r _ hr ↦ by simp [hr])]
    rw [← Finset.sum_coe_sort (S₃ c)]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
  refine ⟨fun a c ↦ ?_, fun a c ↦ ?_, fun a c ↦ ?_⟩
  · change (∑ u : LemmaSuppVar S₁ S₂ S₃, L (0, a, c) u * v u) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ x, L (0, a, c) (Sum.inl x) * v (Sum.inl x)) = (A₂ * Y₁) a c := by
      rw [← hsum1 A₂ a c]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x.1 = c <;> simp [L, lemmaProofPolyMat, lemmaTripleCoords, hx]
    have h2 : (∑ x, L (0, a, c) (Sum.inr (Sum.inl x)) * v (Sum.inr (Sum.inl x))) =
        (A₁ * Y₂) c a := by
      rw [← hsum2 A₁ c a]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x.1 = a <;> simp [L, lemmaProofPolyMat, lemmaTripleCoords, hx]
    have h3 : (∑ x, L (0, a, c) (Sum.inr (Sum.inr x)) * v (Sum.inr (Sum.inr x))) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [L, lemmaProofPolyMat]
    rw [h1, h2, h3, add_zero, Matrix.add_apply, Matrix.transpose_apply]
  · change (∑ u : LemmaSuppVar S₁ S₂ S₃, L (1, a, c) u * v u) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ x, L (1, a, c) (Sum.inl x) * v (Sum.inl x)) = (A₃ * Y₁) a c := by
      rw [← hsum1 A₃ a c]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x.1 = c <;> simp [L, lemmaProofPolyMat, lemmaTripleCoords, hx]
    have h2 : (∑ x, L (1, a, c) (Sum.inr (Sum.inl x)) * v (Sum.inr (Sum.inl x))) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [L, lemmaProofPolyMat]
    have h3 : (∑ x, L (1, a, c) (Sum.inr (Sum.inr x)) * v (Sum.inr (Sum.inr x))) =
        (A₁ * Y₃) c a := by
      rw [← hsum3 A₁ c a]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x.1 = a <;> simp [L, lemmaProofPolyMat, lemmaTripleCoords, hx]
    rw [h1, h2, h3, zero_add, Matrix.add_apply, Matrix.transpose_apply]
  · change (∑ u : LemmaSuppVar S₁ S₂ S₃, L (2, a, c) u * v u) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ x, L (2, a, c) (Sum.inl x) * v (Sum.inl x)) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [L, lemmaProofPolyMat]
    have h2 : (∑ x, L (2, a, c) (Sum.inr (Sum.inl x)) * v (Sum.inr (Sum.inl x))) =
        (A₃ * Y₂) a c := by
      rw [← hsum2 A₃ a c]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x.1 = c <;> simp [L, lemmaProofPolyMat, lemmaTripleCoords, hx]
    have h3 : (∑ x, L (2, a, c) (Sum.inr (Sum.inr x)) * v (Sum.inr (Sum.inr x))) =
        (A₂ * Y₃) c a := by
      rw [← hsum3 A₂ c a]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x.1 = a <;> simp [L, lemmaProofPolyMat, lemmaTripleCoords, hx]
    rw [h1, zero_add, h2, h3, Matrix.add_apply, Matrix.transpose_apply]

private lemma isGenericOnSpace_lemma_spec {m n : ℕ} (s : LemmaSuppSpec m n) :
    IsGenericOnSpace (fun x :
        Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
      Function.Injective ((lemmaProofPolyMat s.1.2.2.2.1 s.1.2.2.2.2.1 s.1.2.2.2.2.2).map
        (MvPolynomial.eval (lemmaTripleCoords x))).mulVec) := by
  classical
  rcases s with ⟨⟨I₁, I₂, I₃, S₁, S₂, S₃⟩, hd12, hd13, hd23, hS1, hS2, hS3⟩
  dsimp only
  let V₁ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if j ∈ I₂ then 0 else (j.1 : ℝ) ^ i.1
  let V₂ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ (j.1 : ℝ) ^ i.1
  let V₃ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ (j.1 : ℝ) ^ i.1
  let L0 := (lemmaProofPolyMat S₁ S₂ S₃).map (MvPolynomial.eval (lemmaTripleCoords (V₁, V₂, V₃)))
  have hL0_inj : Function.Injective L0.mulVec := by
    rw [show L0.mulVec = L0.mulVecLin from rfl, injective_iff_map_eq_zero]
    intro v hv
    have heq := lemmaProofPolyMat_mulVec_eq (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) V₁ V₂ V₃ v
    let Y₁ : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.of fun r c ↦ if hr : r ∈ S₁ c then v (Sum.inl ⟨c, ⟨r, hr⟩⟩) else 0
    let Y₂ : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.of fun r c ↦ if hr : r ∈ S₂ c then v (Sum.inr (Sum.inl ⟨c, ⟨r, hr⟩⟩)) else 0
    let Y₃ : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.of fun r c ↦ if hr : r ∈ S₃ c then v (Sum.inr (Sum.inr ⟨c, ⟨r, hr⟩⟩)) else 0
    have hV1Y2 : V₁ * Y₂ = 0 := by
      ext a c
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr : r ∈ S₂ c
      · have hrI2 : r ∈ I₂ := (hS2 c).1 hr
        simp [V₁, hrI2]
      · simp [Y₂, hr]
    have hV2Y1 : V₂ * Y₁ = 0 := by
      ext a c
      rw [Matrix.zero_apply]
      have ha := heq.1 a c
      have hz0 : (L0 *ᵥ v) (0, a, c) = 0 := congrFun hv (0, a, c)
      dsimp only [L0] at hz0
      rw [hz0] at ha
      have h0 : (V₁ * Y₂) c a = 0 := by rw [hV1Y2, Matrix.zero_apply]
      change 0 = (V₂ * Y₁) a c + (V₁ * Y₂) c a at ha
      rw [h0, add_zero] at ha
      exact ha.symm
    have hY1_zero : Y₁ = 0 := by
      ext r c
      have hcol : (fun r' : Fin n ↦ Y₁ r' c) = 0 := by
        refine eq_zero_of_vandermonde_mulVec_eq_zero (hS1 c).2 (fun r' hr' ↦ by simp [Y₁, hr']) ?_
        intro i
        have hi := congrFun (congrFun hV2Y1 i) c
        simpa [Matrix.mul_apply, V₂] using hi
      exact congrFun hcol r
    have hV1Y3 : V₁ * Y₃ = 0 := by
      ext a c
      rw [Matrix.zero_apply]
      have ha := heq.2.1 c a
      have hz0 : (L0 *ᵥ v) (1, c, a) = 0 := congrFun hv (1, c, a)
      dsimp only [L0] at hz0
      rw [hz0] at ha
      have h0 : (V₃ * Y₁) c a = 0 := by rw [hY1_zero, Matrix.mul_zero, Matrix.zero_apply]
      change 0 = (V₃ * Y₁) c a + (V₁ * Y₃) a c at ha
      rw [h0, zero_add] at ha
      exact ha.symm
    have hY3_zero : Y₃ = 0 := by
      ext r c
      have hcol : (fun r' : Fin n ↦ Y₃ r' c) = 0 := by
        refine eq_zero_of_vandermonde_mulVec_eq_zero (hS3 c).2 (fun r' hr' ↦ by simp [Y₃, hr']) ?_
        intro i
        have hi := congrFun (congrFun hV1Y3 i) c
        rw [Matrix.mul_apply] at hi
        have hcongr : (∑ r' : Fin n, V₁ i r' * Y₃ r' c) =
            ∑ r' : Fin n, (r'.1 : ℝ) ^ i.1 * Y₃ r' c := by
          refine Finset.sum_congr rfl fun r' _ ↦ ?_
          by_cases hr' : r' ∈ S₃ c
          · have hr'I2 : r' ∉ I₂ := Finset.disjoint_right.mp hd23 ((hS3 c).1 hr')
            simp [V₁, hr'I2]
          · simp [Y₃, hr']
        rwa [hcongr] at hi
      exact congrFun hcol r
    have hV3Y2 : V₃ * Y₂ = 0 := by
      ext a c
      rw [Matrix.zero_apply]
      have ha := heq.2.2 a c
      have hz0 : (L0 *ᵥ v) (2, a, c) = 0 := congrFun hv (2, a, c)
      dsimp only [L0] at hz0
      rw [hz0] at ha
      have h0 : (V₂ * Y₃) c a = 0 := by rw [hY3_zero, Matrix.mul_zero, Matrix.zero_apply]
      change 0 = (V₃ * Y₂) a c + (V₂ * Y₃) c a at ha
      rw [h0, add_zero] at ha
      exact ha.symm
    have hY2_zero : Y₂ = 0 := by
      ext r c
      have hcol : (fun r' : Fin n ↦ Y₂ r' c) = 0 := by
        refine eq_zero_of_vandermonde_mulVec_eq_zero (hS2 c).2 (fun r' hr' ↦ by simp [Y₂, hr']) ?_
        intro i
        have hi := congrFun (congrFun hV3Y2 i) c
        simpa [Matrix.mul_apply, V₃] using hi
      exact congrFun hcol r
    ext u
    rcases u with ⟨c, r, hr⟩ | ⟨c, r, hr⟩ | ⟨c, r, hr⟩
    · have := congrFun (congrFun hY1_zero r) c; simpa [Y₁, hr] using this
    · have := congrFun (congrFun hY2_zero r) c; simpa [Y₂, hr] using this
    · have := congrFun (congrFun hY3_zero r) c; simpa [Y₃, hr] using this
  obtain ⟨e, he_inj, he_det⟩ := (mulVec_injective_iff_exists_submatrix_det_ne_zero L0).mp hL0_inj
  let detPoly : MvPolynomial (Fin 3 × Fin m × Fin n) ℝ :=
    ((lemmaProofPolyMat S₁ S₂ S₃).submatrix e id).det
  have hdet_ne : MvPolynomial.eval (lemmaTripleCoords (V₁, V₂, V₃)) detPoly ≠ 0 := by
    dsimp only [detPoly]
    rw [RingHom.map_det]
    simpa [L0, Matrix.submatrix_map] using he_det
  obtain ⟨hUo, hUd⟩ := isOpen_dense_mvPolynomial_eval_ne_zero ⟨_, hdet_ne⟩
  refine (isGenericOnSpace_of_open_dense (hUo.preimage lemmaTripleHomeo.continuous)
    (hUd.preimage lemmaTripleHomeo.isOpenMap)).mono fun x hx ↦ ?_
  have hx' : MvPolynomial.eval (lemmaTripleCoords x) detPoly ≠ 0 := hx
  have hsub_det : (((lemmaProofPolyMat S₁ S₂ S₃).map
      (MvPolynomial.eval (lemmaTripleCoords x))).submatrix e id).det ≠ 0 := by
    dsimp only [detPoly] at hx'
    rw [RingHom.map_det] at hx'
    simpa [Matrix.submatrix_map] using hx'
  exact (mulVec_injective_iff_exists_submatrix_det_ne_zero _).mpr ⟨e, he_inj, hsub_det⟩

/-- Lemma `\ref{lemma:lemma_proof}` (`draft.tex`, lines 591–608, with `p = m`):
`IsLemmaProofKernel m n A₁ A₂ A₃` holds generically on `(Matrix (Fin m) (Fin n) ℝ)³`. -/
theorem isGenericOnSpace_lemma_proof (m n : ℕ) :
    IsGenericOnSpace (fun x :
        Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
      IsLemmaProofKernel m n x.1 x.2.1 x.2.2) := by
  classical
  have hall := IsGenericOnSpace.iInter_finset (Finset.univ : Finset (LemmaSuppSpec m n))
    fun s _ ↦ isGenericOnSpace_lemma_spec s
  refine hall.mono fun ⟨A₁, A₂, A₃⟩ hspec I₁ I₂ I₃ hd12 hd13 hd23 Y₁ Y₂ Y₃
      hY1I hY2I hY3I hY1sp hY2sp hY3sp heq1 heq2 heq3 ↦ ?_
  rw [Matrix.mem_l0SparseColSet_iff_exists_finset] at hY1sp hY2sp hY3sp
  choose T₁ hT1_card hT1_supp using hY1sp
  choose T₂ hT2_card hT2_supp using hY2sp
  choose T₃ hT3_card hT3_supp using hY3sp
  let S₁ : Fin m → Finset (Fin n) := fun c ↦ T₁ c ∩ I₁
  let S₂ : Fin m → Finset (Fin n) := fun c ↦ T₂ c ∩ I₂
  let S₃ : Fin m → Finset (Fin n) := fun c ↦ T₃ c ∩ I₃
  have hS1 : ∀ c, S₁ c ⊆ I₁ ∧ (S₁ c).card ≤ m := fun c ↦
    ⟨Finset.inter_subset_right, (Finset.card_le_card Finset.inter_subset_left).trans (hT1_card c)⟩
  have hS2 : ∀ c, S₂ c ⊆ I₂ ∧ (S₂ c).card ≤ m := fun c ↦
    ⟨Finset.inter_subset_right, (Finset.card_le_card Finset.inter_subset_left).trans (hT2_card c)⟩
  have hS3 : ∀ c, S₃ c ⊆ I₃ ∧ (S₃ c).card ≤ m := fun c ↦
    ⟨Finset.inter_subset_right, (Finset.card_le_card Finset.inter_subset_left).trans (hT3_card c)⟩
  let spec : LemmaSuppSpec m n :=
    ⟨(I₁, I₂, I₃, S₁, S₂, S₃), hd12, hd13, hd23, hS1, hS2, hS3⟩
  have hinj := hspec spec (Finset.mem_univ spec)
  let v : LemmaSuppVar S₁ S₂ S₃ → ℝ
    | Sum.inl ⟨c, r⟩ => Y₁ r.1 c
    | Sum.inr (Sum.inl ⟨c, r⟩) => Y₂ r.1 c
    | Sum.inr (Sum.inr ⟨c, r⟩) => Y₃ r.1 c
  have hY1_eq : Y₁ = Matrix.of fun r c ↦
      if hr : r ∈ S₁ c then v (Sum.inl ⟨c, ⟨r, hr⟩⟩) else 0 := by
    ext r c
    by_cases hr : r ∈ S₁ c
    · simp [hr, v]
    · simp only [Matrix.of_apply, hr, ↓reduceDIte]
      by_cases hI : r ∈ I₁
      · exact hT1_supp c r fun hT ↦ hr (Finset.mem_inter.mpr ⟨hT, hI⟩)
      · exact hY1I r c hI
  have hY2_eq : Y₂ = Matrix.of fun r c ↦
      if hr : r ∈ S₂ c then v (Sum.inr (Sum.inl ⟨c, ⟨r, hr⟩⟩)) else 0 := by
    ext r c
    by_cases hr : r ∈ S₂ c
    · simp [hr, v]
    · simp only [Matrix.of_apply, hr, ↓reduceDIte]
      by_cases hI : r ∈ I₂
      · exact hT2_supp c r fun hT ↦ hr (Finset.mem_inter.mpr ⟨hT, hI⟩)
      · exact hY2I r c hI
  have hY3_eq : Y₃ = Matrix.of fun r c ↦
      if hr : r ∈ S₃ c then v (Sum.inr (Sum.inr ⟨c, ⟨r, hr⟩⟩)) else 0 := by
    ext r c
    by_cases hr : r ∈ S₃ c
    · simp [hr, v]
    · simp only [Matrix.of_apply, hr, ↓reduceDIte]
      by_cases hI : r ∈ I₃
      · exact hT3_supp c r fun hT ↦ hr (Finset.mem_inter.mpr ⟨hT, hI⟩)
      · exact hY3I r c hI
  have hmul : ((lemmaProofPolyMat S₁ S₂ S₃).map
      (MvPolynomial.eval (lemmaTripleCoords (A₁, A₂, A₃)))) *ᵥ v = 0 := by
    have hev := lemmaProofPolyMat_mulVec_eq (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) A₁ A₂ A₃ v
    ext ⟨k, a, c⟩
    fin_cases k
    · change ((lemmaProofPolyMat S₁ S₂ S₃).map
          (MvPolynomial.eval (lemmaTripleCoords (A₁, A₂, A₃))) *ᵥ v) (0, a, c) = 0
      rw [hev.1 a c, ← hY1_eq, ← hY2_eq, heq1]; simp
    · change ((lemmaProofPolyMat S₁ S₂ S₃).map
          (MvPolynomial.eval (lemmaTripleCoords (A₁, A₂, A₃))) *ᵥ v) (1, a, c) = 0
      rw [hev.2.1 a c, ← hY1_eq, ← hY3_eq, heq2]; simp
    · change ((lemmaProofPolyMat S₁ S₂ S₃).map
          (MvPolynomial.eval (lemmaTripleCoords (A₁, A₂, A₃))) *ᵥ v) (2, a, c) = 0
      rw [hev.2.2 a c, ← hY2_eq, ← hY3_eq, heq3]; simp
  have hv0 : v = 0 := hinj (hmul.trans (Matrix.mulVec_zero _).symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [hY1_eq]; ext r c; by_cases hr : r ∈ S₁ c <;> simp [hv0]
  · rw [hY2_eq]; ext r c; by_cases hr : r ∈ S₂ c <;> simp [hv0]
  · rw [hY3_eq]; ext r c; by_cases hr : r ∈ S₃ c <;> simp [hv0]

end LemmaProof

end Papers.arxiv_2102_09661
