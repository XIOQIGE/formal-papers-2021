module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, "Tight quasi-symmetric
   designs", arXiv:2101.01946v1, https://arxiv.org/abs/2101.01946v1. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01946.BlockGraph

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangular Graph Eigenspaces, Cameron's Proof of Part (b), and Proposition 2

This module completes the proof of Proposition 2 of Peter J. Cameron's
*Tight quasi-symmetric designs* (`arXiv:2101.01946v1`, `main.tex:55-58, 116-140`):

- Spectral decomposition of the triangular graph `T(v) = triangularGraph V`
  (`SimpleGraph.johnsonGraph V 2`) into the three orthogonal eigenspaces
  `pairV0 V = span {1}` (eigenvalue `2(v - 2)`), `pairV1 V = span {f_x} ∩ 1⊥`
  (eigenvalue `v - 4`), and `pairV2 V = (span {f_x})⊥` (eigenvalue `-2`), via the
  point-pair incidence identities `K * Kᵀ = (v - 2) I + J` and `Kᵀ * K = 2 I + A_{T(v)}`.
- **Proof of Part (b)** (`main.tex:116-140`): when `#B = v.choose 2`, the pair-block
  incidence matrix `M` is an isomorphism sending `blockV0 B`, `blockV1 B`, `blockV2 B`
  onto `pairV0 V`, `pairV1 V`, `pairV2 V` (using `Mᵀ *ᵥ f_x = (k - 1) • g_x` and
  orthogonality/duality). Consequently `M * Mᵀ` lies in `span {I, A_{T(v)}, J}`, so the
  `(P, Q)` entry of `M * Mᵀ` is constant over all disjoint pairs `P, Q`, i.e., every
  `4`-subset of `V` lies in a constant number of blocks (strictly positive when `4 ≤ k`).
- **Reverse direction**: any quasi-symmetric design that is also a `4`-design has
  `M * Mᵀ` positive definite on `pairV0 ⊕ pairV1 ⊕ pairV2`, forcing `#B ≥ v.choose 2`
  and hence `#B = v.choose 2`.
- **Proposition 2** (`proposition_two`): under `4 ≤ k` (see `README.md` `## Formalization Notes`
  for counterexamples at `k ∈ {2, 3}`), `#B ≤ v.choose 2` with equality iff `B` is a `4`-design.
-/

public section

namespace Papers.arxiv_2101_01946

open Finset Matrix

section TriangularSubspaces

/-- The `1`-dimensional subspace `U₀ = span {1}` of `{P : Finset V // #P = 2} → ℝ`. -/
def pairV0 (V : Type*) : Submodule ℝ ({P : Finset V // #P = 2} → ℝ) :=
  Submodule.span ℝ {allOnesVec {P : Finset V // #P = 2}}

/-- Membership characterization for `pairV0`. -/
@[simp]
lemma mem_pairV0 {V : Type*} {u : {P : Finset V // #P = 2} → ℝ} :
    u ∈ pairV0 V ↔ ∃ c : ℝ, c • allOnesVec {P : Finset V // #P = 2} = u := by
  rw [pairV0, Submodule.mem_span_singleton]

/-- The subspace `U₀₁ = span {f_x : x ∈ V}` spanned by point indicators on `2`-subsets. -/
def pairV01 (V : Type*) [DecidableEq V] : Submodule ℝ ({P : Finset V // #P = 2} → ℝ) :=
  Submodule.span ℝ (Set.range (pairPointIndicator (V := V)))

/-- The subspace `U₁ = U₀₁ ∩ U₀⊥` of `{P : Finset V // #P = 2} → ℝ`. -/
def pairV1 (V : Type*) [Fintype V] [DecidableEq V] :
    Submodule ℝ ({P : Finset V // #P = 2} → ℝ) where
  carrier := {u | u ∈ pairV01 V ∧ dotProduct (allOnesVec {P : Finset V // #P = 2}) u = 0}
  add_mem' {u w} hu hw := ⟨Submodule.add_mem _ hu.1 hw.1, by simp [dotProduct_add, hu.2, hw.2]⟩
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  smul_mem' c {u} hu := ⟨Submodule.smul_mem _ c hu.1, by simp [dotProduct_smul, hu.2]⟩

/-- Membership characterization for `pairV1`. -/
@[simp]
lemma mem_pairV1 {V : Type*} [Fintype V] [DecidableEq V] {u : {P : Finset V // #P = 2} → ℝ} :
    u ∈ pairV1 V ↔ u ∈ pairV01 V ∧ dotProduct (allOnesVec {P : Finset V // #P = 2}) u = 0 := by
  rfl

/-- The subspace `U₂ = U₀₁⊥ = ker(K)` orthogonal to every point indicator `f_x`. -/
def pairV2 (V : Type*) [Fintype V] [DecidableEq V] :
    Submodule ℝ ({P : Finset V // #P = 2} → ℝ) where
  carrier := {u | ∀ x : V, dotProduct (pairPointIndicator x) u = 0}
  add_mem' {u w} hu hw x := by simp [dotProduct_add, hu x, hw x]
  zero_mem' x := by simp
  smul_mem' c {u} hu x := by simp [dotProduct_smul, hu x]

/-- Membership characterization for `pairV2`. -/
@[simp]
lemma mem_pairV2 {V : Type*} [Fintype V] [DecidableEq V] {u : {P : Finset V // #P = 2} → ℝ} :
    u ∈ pairV2 V ↔ ∀ x : V, dotProduct (pairPointIndicator x) u = 0 := by
  rfl

end TriangularSubspaces

section TriangularSpectral

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma dotProduct_transpose_mulVec' {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    dotProduct (Aᵀ *ᵥ u) v = dotProduct u (A *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma card_pairs_containing (p : V) :
    #(Finset.univ.filter fun P : {P : Finset V // #P = 2} ↦ p ∈ P.1) = Fintype.card V - 1 := by
  have hcard : #((Finset.univ : Finset V).erase p) =
      #(Finset.univ.filter fun P : {P : Finset V // #P = 2} ↦ p ∈ P.1) := by
    refine Finset.card_bij
      (fun y hy ↦ ⟨{p, y}, card_pair (mem_erase.mp hy).1.symm⟩) ?_ ?_ ?_
    · intro y _
      simp
    · intro y₁ hy₁ y₂ hy₂ heq
      rw [mem_erase] at hy₁ hy₂
      have hset : ({p, y₁} : Finset V) = {p, y₂} := congr_arg Subtype.val heq
      have hmem : y₁ ∈ ({p, y₂} : Finset V) := by rw [← hset]; simp
      simp only [mem_insert, mem_singleton] at hmem
      exact hmem.resolve_left hy₁.1
    · intro P hP
      simp only [mem_filter, mem_univ, true_and] at hP
      have hce : #(P.1.erase p) = 1 := by rw [card_erase_of_mem hP, P.2]
      obtain ⟨y, hy⟩ := card_eq_one.mp hce
      have hy_mem : y ∈ P.1.erase p := by rw [hy]; exact mem_singleton_self y
      rw [mem_erase] at hy_mem
      refine ⟨y, mem_erase.mpr ⟨hy_mem.1, mem_univ _⟩, Subtype.ext ?_⟩
      change ({p, y} : Finset V) = P.1
      rw [← insert_erase hP, hy]
  rw [← hcard, card_erase_of_mem (mem_univ p), card_univ]

private lemma card_pairs_containing_both {p q : V} (hpq : p ≠ q) :
    #(Finset.univ.filter fun P : {P : Finset V // #P = 2} ↦ p ∈ P.1 ∧ q ∈ P.1) = 1 := by
  have hfilt : (Finset.univ.filter fun P : {P : Finset V // #P = 2} ↦ p ∈ P.1 ∧ q ∈ P.1) =
      {⟨{p, q}, card_pair hpq⟩} := by
    ext P
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hp, hq⟩
      apply Subtype.ext
      have hsub : {p, q} ⊆ P.1 := by simp [insert_subset_iff, hp, hq]
      exact (eq_of_subset_of_card_le hsub (by rw [P.2, card_pair hpq])).symm
    · rintro rfl
      simp
  rw [hfilt, card_singleton]

/-- `K * Kᵀ = (v - 2) I + J` for the point-pair incidence matrix `K` when `1 ≤ v`. -/
theorem pointPairIncidence_mul_transpose {v : ℕ} (hV : Fintype.card V = v) (hv : 1 ≤ v) :
    pointPairIncidence V * (pointPairIncidence V)ᵀ =
      ((v : ℝ) - 2) • (1 : Matrix V V ℝ) + allOnesMatrix V := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pointPairIncidence_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, allOnesMatrix_apply, smul_eq_mul]
  trans ∑ P : {P : Finset V // #P = 2}, if p ∈ P.1 ∧ q ∈ P.1 then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases hp : p ∈ P.1 <;> by_cases hq : q ∈ P.1 <;> simp [hp, hq]
  · rw [Finset.sum_boole]
    by_cases hpq : p = q
    · subst hpq
      simp only [and_self, ite_true, mul_one, card_pairs_containing, hV]
      have hsub : ((v - 1 : ℕ) : ℝ) = (v : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hv
      rw [hsub]
      ring
    · simp only [hpq, ite_false, mul_zero, zero_add, card_pairs_containing_both hpq, Nat.cast_one]

/-- `Kᵀ * K = 2 I + A_{T(v)}` for the point-pair incidence matrix `K` and triangular graph
`T(v) = triangularGraph V`. -/
theorem pointPairIncidence_transpose_mul :
    (pointPairIncidence V)ᵀ * pointPairIncidence V =
      (2 : ℝ) • (1 : Matrix {P : Finset V // #P = 2} {P : Finset V // #P = 2} ℝ) +
        (triangularGraph V).adjMatrix ℝ := by
  ext P Q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pointPairIncidence_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
    SimpleGraph.johnsonGraph_adj, smul_eq_mul]
  trans ∑ p : V, if p ∈ P.1 ∩ Q.1 then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : p ∈ P.1 <;> by_cases h2 : p ∈ Q.1 <;> simp [h1, h2]
  · rw [Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun p : V ↦ p ∈ P.1 ∩ Q.1) = P.1 ∩ Q.1 := by ext p; simp
    rw [hfilt]
    by_cases hPQ : P = Q
    · subst hPQ
      simp [P.2]
    · simp only [hPQ, ite_false, mul_zero, zero_add]
      have hlt : #(P.1 ∩ Q.1) < 2 := by
        by_contra hge
        push Not at hge
        have heq : P.1 ∩ Q.1 = P.1 :=
          eq_of_subset_of_card_le inter_subset_left (by rw [P.2]; omega)
        have hsub : P.1 ⊆ Q.1 := heq ▸ inter_subset_right
        exact hPQ (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [P.2, Q.2])))
      interval_cases h : #(P.1 ∩ Q.1) <;> simp

/-- `K *ᵥ 1 = (v - 1) • 1`. -/
lemma pointPairIncidence_mulVec_ones {v : ℕ} (hV : Fintype.card V = v) (hv : 1 ≤ v) :
    pointPairIncidence V *ᵥ allOnesVec {P : Finset V // #P = 2} =
      ((v : ℝ) - 1) • allOnesVec V := by
  ext p
  simp only [Matrix.mulVec, dotProduct, pointPairIncidence_apply, allOnesVec_apply, mul_one,
    Pi.smul_apply, smul_eq_mul, Finset.sum_boole, card_pairs_containing, hV]
  simpa using Nat.cast_sub (R := ℝ) hv

/-- `Kᵀ *ᵥ 1 = 2 • 1`. -/
lemma pointPairIncidence_transpose_mulVec_ones :
    (pointPairIncidence V)ᵀ *ᵥ allOnesVec V =
      (2 : ℝ) • allOnesVec {P : Finset V // #P = 2} := by
  ext P
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pointPairIncidence_apply,
    allOnesVec_apply, mul_one, Pi.smul_apply, smul_eq_mul, Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun p : V ↦ p ∈ P.1) = P.1 := by ext p; simp
  rw [hfilt, P.2]
  norm_num

/-- `Kᵀ *ᵥ u = ∑ x, u x • pairPointIndicator x`. -/
lemma pointPairIncidence_transpose_mulVec_eq_sum (u : V → ℝ) :
    (pointPairIncidence V)ᵀ *ᵥ u = ∑ x : V, u x • pairPointIndicator x := by
  ext P
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pointPairIncidence_apply,
    Finset.sum_apply, Pi.smul_apply, pairPointIndicator_apply, smul_eq_mul, mul_comm]

/-- `pairV01 V` is the range of `(pointPairIncidence V)ᵀ.mulVec`. -/
lemma mem_pairV01_iff_exists_mulVec (u : {P : Finset V // #P = 2} → ℝ) :
    u ∈ pairV01 V ↔ ∃ y : V → ℝ, (pointPairIncidence V)ᵀ *ᵥ y = u := by
  constructor
  · intro hu
    rw [pairV01, Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨y, rfl⟩ := hu
    exact ⟨y, pointPairIncidence_transpose_mulVec_eq_sum y⟩
  · rintro ⟨y, rfl⟩
    rw [pointPairIncidence_transpose_mulVec_eq_sum]
    exact Submodule.sum_mem _ fun x _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

/-- `u ∈ pairV2 V` iff `K *ᵥ u = 0`. -/
lemma mem_pairV2_iff_mulVec_eq_zero (u : {P : Finset V // #P = 2} → ℝ) :
    u ∈ pairV2 V ↔ pointPairIncidence V *ᵥ u = 0 := by
  rw [mem_pairV2, funext_iff]
  simp only [Matrix.mulVec, dotProduct, pointPairIncidence_apply, pairPointIndicator_apply,
    Pi.zero_apply]

/-- For `u ∈ pairV2 V`, `1 ⬝ᵥ u = 0`. -/
lemma dotProduct_allOnes_eq_zero_of_mem_pairV2 {u : {P : Finset V // #P = 2} → ℝ}
    (hu : u ∈ pairV2 V) :
    dotProduct (allOnesVec {P : Finset V // #P = 2}) u = 0 := by
  have h1 : (2 : ℝ) * dotProduct (allOnesVec {P : Finset V // #P = 2}) u = 0 := by
    calc
      (2 : ℝ) * dotProduct (allOnesVec {P : Finset V // #P = 2}) u
          = dotProduct ((2 : ℝ) • allOnesVec {P : Finset V // #P = 2}) u := by
              rw [smul_dotProduct, smul_eq_mul]
      _ = dotProduct ((pointPairIncidence V)ᵀ *ᵥ allOnesVec V) u := by
            rw [pointPairIncidence_transpose_mulVec_ones]
      _ = dotProduct (allOnesVec V) (pointPairIncidence V *ᵥ u) :=
            dotProduct_transpose_mulVec' _ _ _
      _ = 0 := by rw [(mem_pairV2_iff_mulVec_eq_zero u).mp hu, dotProduct_zero]
  linarith

/-- Every vector in `pairV01 V` is orthogonal to every vector in `pairV2 V`. -/
lemma dotProduct_eq_zero_of_mem_pairV01_of_mem_pairV2 {u₁ u₂ : {P : Finset V // #P = 2} → ℝ}
    (hu₁ : u₁ ∈ pairV01 V) (hu₂ : u₂ ∈ pairV2 V) :
    dotProduct u₁ u₂ = 0 := by
  obtain ⟨y, rfl⟩ := (mem_pairV01_iff_exists_mulVec u₁).mp hu₁
  rw [dotProduct_transpose_mulVec', (mem_pairV2_iff_mulVec_eq_zero u₂).mp hu₂, dotProduct_zero]

/-- Eigenvalue of the triangular graph `T(v)` on `pairV0 V`: `2 * (v - 2)`. -/
theorem triangularGraph_adjMatrix_on_pairV0 {v : ℕ} (hV : Fintype.card V = v) (hv : 1 ≤ v)
    {u : {P : Finset V // #P = 2} → ℝ} (hu : u ∈ pairV0 V) :
    (triangularGraph V).adjMatrix ℝ *ᵥ u = (2 * ((v : ℝ) - 2)) • u := by
  obtain ⟨c, rfl⟩ := mem_pairV0.mp hu
  have h1 : ((pointPairIncidence V)ᵀ * pointPairIncidence V) *ᵥ
      allOnesVec {P : Finset V // #P = 2} =
      (2 * ((v : ℝ) - 1)) • allOnesVec {P : Finset V // #P = 2} := by
    rw [← Matrix.mulVec_mulVec, pointPairIncidence_mulVec_ones hV hv, Matrix.mulVec_smul,
      pointPairIncidence_transpose_mulVec_ones, smul_smul]
    congr 1
    ring
  rw [pointPairIncidence_transpose_mul, add_mulVec, smul_mulVec, one_mulVec] at h1
  rw [Matrix.mulVec_smul]
  ext P
  have hP := congr_fun h1 P
  simp only [Pi.add_apply, Pi.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one] at hP ⊢
  have hval : ((triangularGraph V).adjMatrix ℝ *ᵥ allOnesVec {P : Finset V // #P = 2}) P =
      2 * ((v : ℝ) - 2) := by linarith
  rw [hval]
  ring

/-- Eigenvalue of the triangular graph `T(v)` on `pairV1 V`: `v - 4`. -/
theorem triangularGraph_adjMatrix_on_pairV1 {v : ℕ} (hV : Fintype.card V = v) (hv : 2 ≤ v)
    {u : {P : Finset V // #P = 2} → ℝ} (hu : u ∈ pairV1 V) :
    (triangularGraph V).adjMatrix ℝ *ᵥ u = ((v : ℝ) - 4) • u := by
  obtain ⟨y, rfl⟩ := (mem_pairV01_iff_exists_mulVec u).mp hu.1
  have horth : dotProduct (allOnesVec {P : Finset V // #P = 2}) ((pointPairIncidence V)ᵀ *ᵥ y) =
      0 := hu.2
  have hsum : dotProduct (allOnesVec V) y = 0 := by
    have hv1 : (v : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      linarith
    have h1 : ((v : ℝ) - 1) * dotProduct (allOnesVec V) y = 0 := by
      calc
        ((v : ℝ) - 1) * dotProduct (allOnesVec V) y
            = dotProduct (((v : ℝ) - 1) • allOnesVec V) y := by rw [smul_dotProduct, smul_eq_mul]
        _ = dotProduct (pointPairIncidence V *ᵥ allOnesVec {P : Finset V // #P = 2}) y := by
              rw [pointPairIncidence_mulVec_ones hV (by omega)]
        _ = dotProduct y (pointPairIncidence V *ᵥ allOnesVec {P : Finset V // #P = 2}) :=
              dotProduct_comm _ _
        _ = dotProduct ((pointPairIncidence V)ᵀ *ᵥ y) (allOnesVec {P : Finset V // #P = 2}) :=
              (dotProduct_transpose_mulVec' _ _ _).symm
        _ = dotProduct (allOnesVec {P : Finset V // #P = 2}) ((pointPairIncidence V)ᵀ *ᵥ y) :=
              dotProduct_comm _ _
        _ = 0 := horth
    exact (mul_eq_zero.mp h1).resolve_left hv1
  have hKKt : (pointPairIncidence V * (pointPairIncidence V)ᵀ) *ᵥ y = ((v : ℝ) - 2) • y := by
    rw [pointPairIncidence_mul_transpose hV (by omega), add_mulVec, smul_mulVec, one_mulVec,
      allOnesMatrix_mulVec, hsum, zero_smul, add_zero]
  have hKtK : ((pointPairIncidence V)ᵀ * pointPairIncidence V) *ᵥ ((pointPairIncidence V)ᵀ *ᵥ y) =
      ((v : ℝ) - 2) • ((pointPairIncidence V)ᵀ *ᵥ y) := by
    have hassoc : pointPairIncidence V *ᵥ (pointPairIncidence V)ᵀ *ᵥ y =
        (pointPairIncidence V * (pointPairIncidence V)ᵀ) *ᵥ y :=
      Matrix.mulVec_mulVec y (pointPairIncidence V) (pointPairIncidence V)ᵀ
    rw [← Matrix.mulVec_mulVec, hassoc, hKKt, Matrix.mulVec_smul]
  rw [pointPairIncidence_transpose_mul, add_mulVec, smul_mulVec, one_mulVec] at hKtK
  ext P
  have hP := congr_fun hKtK P
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hP ⊢
  linarith

/-- Eigenvalue of the triangular graph `T(v)` on `pairV2 V`: `-2`. -/
theorem triangularGraph_adjMatrix_on_pairV2 {u : {P : Finset V // #P = 2} → ℝ}
    (hu : u ∈ pairV2 V) :
    (triangularGraph V).adjMatrix ℝ *ᵥ u = (-2 : ℝ) • u := by
  have hKtK : ((pointPairIncidence V)ᵀ * pointPairIncidence V) *ᵥ u = 0 := by
    rw [← Matrix.mulVec_mulVec, (mem_pairV2_iff_mulVec_eq_zero u).mp hu, Matrix.mulVec_zero]
  rw [pointPairIncidence_transpose_mul, add_mulVec, smul_mulVec, one_mulVec] at hKtK
  ext P
  have hP := congr_fun hKtK P
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hP ⊢
  linarith

/-- Explicit orthogonal decomposition of `{P : Finset V // #P = 2} → ℝ` into
`pairV0 V + pairV1 V + pairV2 V` for `3 ≤ v`. -/
theorem pairSpace_decomp {v : ℕ} (hV : Fintype.card V = v) (hv : 3 ≤ v)
    (u : {P : Finset V // #P = 2} → ℝ) :
    ∃ u₀ ∈ pairV0 V, ∃ u₁ ∈ pairV1 V, ∃ u₂ ∈ pairV2 V, u = u₀ + u₁ + u₂ := by
  have hch_ne : (v.choose 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hv2_ne : (v : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    linarith
  let c : ℝ := dotProduct (allOnesVec {P : Finset V // #P = 2}) u / (v.choose 2 : ℝ)
  let u₀ : {P : Finset V // #P = 2} → ℝ := c • allOnesVec {P : Finset V // #P = 2}
  let u' : {P : Finset V // #P = 2} → ℝ := u - u₀
  have hu₀ : u₀ ∈ pairV0 V := mem_pairV0.mpr ⟨c, rfl⟩
  have horth' : dotProduct (allOnesVec {P : Finset V // #P = 2}) u' = 0 := by
    have hdot1 : dotProduct (allOnesVec {P : Finset V // #P = 2})
        (allOnesVec {P : Finset V // #P = 2}) = (v.choose 2 : ℝ) := by
      simp [dotProduct, hV]
    simp only [u', u₀, dotProduct_sub, dotProduct_smul, hdot1, smul_eq_mul, c]
    field_simp [hch_ne]
    ring
  have hKu'_sum : dotProduct (allOnesVec V) (pointPairIncidence V *ᵥ u') = 0 := by
    calc
      dotProduct (allOnesVec V) (pointPairIncidence V *ᵥ u')
          = dotProduct ((pointPairIncidence V)ᵀ *ᵥ allOnesVec V) u' :=
              (dotProduct_transpose_mulVec' _ _ _).symm
      _ = (2 : ℝ) * dotProduct (allOnesVec {P : Finset V // #P = 2}) u' := by
            rw [pointPairIncidence_transpose_mulVec_ones, smul_dotProduct, smul_eq_mul]
      _ = 0 := by rw [horth', mul_zero]
  let u₁ : {P : Finset V // #P = 2} → ℝ :=
    ((v : ℝ) - 2)⁻¹ • ((pointPairIncidence V)ᵀ *ᵥ (pointPairIncidence V *ᵥ u'))
  let u₂ : {P : Finset V // #P = 2} → ℝ := u' - u₁
  have hu₁ : u₁ ∈ pairV1 V := by
    refine ⟨?_, ?_⟩
    · rw [mem_pairV01_iff_exists_mulVec]
      exact ⟨((v : ℝ) - 2)⁻¹ • (pointPairIncidence V *ᵥ u'),
        by simp [u₁, Matrix.mulVec_smul]⟩
    · simp only [u₁, dotProduct_smul, smul_eq_mul]
      have hdot : dotProduct (allOnesVec {P : Finset V // #P = 2})
          ((pointPairIncidence V)ᵀ *ᵥ (pointPairIncidence V *ᵥ u')) = 0 := by
        calc
          dotProduct (allOnesVec {P : Finset V // #P = 2})
              ((pointPairIncidence V)ᵀ *ᵥ (pointPairIncidence V *ᵥ u'))
              = dotProduct ((pointPairIncidence V)ᵀ *ᵥ (pointPairIncidence V *ᵥ u'))
                  (allOnesVec {P : Finset V // #P = 2}) := dotProduct_comm _ _
          _ = dotProduct (pointPairIncidence V *ᵥ u')
                (pointPairIncidence V *ᵥ allOnesVec {P : Finset V // #P = 2}) :=
                dotProduct_transpose_mulVec' _ _ _
          _ = dotProduct (pointPairIncidence V *ᵥ allOnesVec {P : Finset V // #P = 2})
                (pointPairIncidence V *ᵥ u') := dotProduct_comm _ _
          _ = ((v : ℝ) - 1) * dotProduct (allOnesVec V) (pointPairIncidence V *ᵥ u') := by
                rw [pointPairIncidence_mulVec_ones hV (by omega), smul_dotProduct, smul_eq_mul]
          _ = 0 := by rw [hKu'_sum, mul_zero]
      rw [hdot, mul_zero]
  have hu₂ : u₂ ∈ pairV2 V := by
    rw [mem_pairV2_iff_mulVec_eq_zero]
    have hKu₁ : pointPairIncidence V *ᵥ u₁ = pointPairIncidence V *ᵥ u' := by
      simp only [u₁, Matrix.mulVec_smul]
      have hassoc : pointPairIncidence V *ᵥ (pointPairIncidence V)ᵀ *ᵥ
          (pointPairIncidence V *ᵥ u') =
          (pointPairIncidence V * (pointPairIncidence V)ᵀ) *ᵥ
            (pointPairIncidence V *ᵥ u') :=
        Matrix.mulVec_mulVec (pointPairIncidence V *ᵥ u')
          (pointPairIncidence V) (pointPairIncidence V)ᵀ
      rw [hassoc, pointPairIncidence_mul_transpose hV (by omega), add_mulVec, smul_mulVec,
        one_mulVec, allOnesMatrix_mulVec, hKu'_sum, zero_smul, add_zero, smul_smul,
        inv_mul_cancel₀ hv2_ne, one_smul]
    simp only [u₂, Matrix.mulVec_sub, hKu₁, sub_self]
  refine ⟨u₀, hu₀, u₁, hu₁, u₂, hu₂, ?_⟩
  simp only [u₂, u']
  abel

end TriangularSpectral

section PartBAndPropositionTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eq_zero_of_dotProduct_self_eq_zero {ι : Type*} [Fintype ι] {u : ι → ℝ}
    (hu : dotProduct u u = 0) : u = 0 := by
  ext i
  have hi : u i * u i = 0 := by
    have hle : u i * u i ≤ ∑ j : ι, u j * u j :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (mem_univ i)
    have hge : 0 ≤ u i * u i := mul_self_nonneg (u i)
    dsimp only [dotProduct] at hu
    linarith
  exact mul_self_eq_zero.mp hi

omit [Fintype V] in
private lemma pairBlockIncidence_mul_transpose_apply (B : Finset (Finset V))
    (P Q : {P : Finset V // #P = 2}) :
    (pairBlockIncidence B * (pairBlockIncidence B)ᵀ) P Q =
      (#(B.filter fun b ↦ P.1 ∪ Q.1 ⊆ b) : ℝ) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pairBlockIncidence_apply]
  trans ∑ b : B, if P.1 ∪ Q.1 ⊆ b.1 then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h1 : P.1 ⊆ b.1 <;> by_cases h2 : Q.1 ⊆ b.1 <;>
      simp [h1, h2, union_subset_iff]
  · rw [Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun (b : B) _ ↦ b.1) ?_ ?_ ?_
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      exact ⟨b.2, hb⟩
    · intro b₁ _ b₂ _ h
      exact Subtype.ext h
    · intro b hb
      simp only [mem_filter] at hb
      exact ⟨⟨b, hb.1⟩, mem_filter.mpr ⟨mem_univ _, hb.2⟩, rfl⟩

/-- **Cameron's Proof of Part (b)** (`main.tex:85-92, 116-140`):
When a quasi-symmetric design achieves `#B = v.choose 2`, `M * Mᵀ` is a linear combination
of `I`, `A_{T(v)}`, and `J`. -/
theorem pairBlockIncidence_mul_transpose_eq_linear_comb {B : Finset (Finset V)} {v k l : ℕ}
    (hQS : IsQuasiSymmetricDesign B v k l) (heq : #B = v.choose 2) :
    ∃ a b c : ℝ, pairBlockIncidence B * (pairBlockIncidence B)ᵀ =
      a • (1 : Matrix {P : Finset V // #P = 2} {P : Finset V // #P = 2} ℝ) +
        b • (triangularGraph V).adjMatrix ℝ +
        c • allOnesMatrix {P : Finset V // #P = 2} := by
  have hB : B.IsBIBD v k l := (isQuasiSymmetricDesign_iff.mp hQS).1
  have ⟨hk2, hkv2, hv4⟩ := hQS.param_bounds
  have hBne : B.Nonempty := hB.nonempty (by omega)
  obtain ⟨r, hlr, _, _, hr⟩ := bibd_exists_replication hB hk2 (by omega)
  obtain ⟨x, y, hxy, hyk, _, hinter⟩ := hQS.exists_inter_sizes
  set M := pairBlockIncidence B
  have hM_bij : Function.Bijective M.mulVec := by
    have hinj : Function.Injective (Matrix.toLin' M) :=
      fun u₁ u₂ hu ↦ pairBlockIncidence_mulVec_injective hQS hu
    have hcard : Module.finrank ℝ (B → ℝ) =
        Module.finrank ℝ ({P : Finset V // #P = 2} → ℝ) := by
      rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe,
        SimpleGraph.card_finset_card_eq 2, hB.card_ground, heq]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).mp hinj⟩
  set μ₀ : ℝ := (l : ℝ) * (k.choose 2 : ℝ)
  set μ₁ : ℝ := (((k : ℝ) - (x : ℝ)) * ((k : ℝ) - (y : ℝ)) +
    ((y : ℝ) + (x : ℝ) - 1) * ((r : ℝ) - (l : ℝ))) / 2
  set μ₂ : ℝ := ((k : ℝ) - (x : ℝ)) * ((k : ℝ) - (y : ℝ)) / 2
  have hM_V0 : ∀ w ∈ blockV0 B, M *ᵥ w ∈ pairV0 V := by
    intro w hw
    obtain ⟨t, rfl⟩ := mem_blockV0.mp hw
    rw [Matrix.mulVec_smul, pairBlockIncidence_mulVec_ones hB, smul_smul]
    exact mem_pairV0.mpr ⟨t * (l : ℝ), rfl⟩
  have hM_V2 : ∀ w ∈ blockV2 B, M *ᵥ w ∈ pairV2 V := by
    intro w hw
    rw [mem_pairV2]
    intro p
    have hdot : dotProduct (pairPointIndicator p) (M *ᵥ w) =
        dotProduct (Mᵀ *ᵥ pairPointIndicator p) w :=
      (dotProduct_transpose_mulVec' M (pairPointIndicator p) w).symm
    rw [hdot, pairBlockIncidence_transpose_mulVec_pairPointIndicator (fun _ h ↦ hB.card_block h) p,
      smul_dotProduct, (mem_blockV2.mp hw) p, smul_zero]
  have hM_V1 : ∀ w ∈ blockV1 B, M *ᵥ w ∈ pairV1 V := by
    intro w hw
    obtain ⟨hwV01, hw_orth⟩ := mem_blockV1.mp hw
    obtain ⟨u₀, hu₀, u₁, hu₁, u₂, hu₂, hdec⟩ :=
      pairSpace_decomp hB.card_ground (by omega) (M *ᵥ w)
    have h1_Mw : dotProduct (allOnesVec {P : Finset V // #P = 2}) (M *ᵥ w) = 0 := by
      calc
        dotProduct (allOnesVec {P : Finset V // #P = 2}) (M *ᵥ w)
            = dotProduct (Mᵀ *ᵥ allOnesVec {P : Finset V // #P = 2}) w :=
                (dotProduct_transpose_mulVec' M _ _).symm
        _ = (k.choose 2 : ℝ) * dotProduct (allOnesVec B) w := by
              rw [pairBlockIncidence_transpose_mulVec_ones (fun _ h ↦ hB.card_block h),
                smul_dotProduct, smul_eq_mul]
        _ = 0 := by rw [hw_orth, mul_zero]
    have hu₀_zero : u₀ = 0 := by
      obtain ⟨t, rfl⟩ := mem_pairV0.mp hu₀
      have hdot_u2 := dotProduct_allOnes_eq_zero_of_mem_pairV2 hu₂
      have hdot1 : dotProduct (allOnesVec {P : Finset V // #P = 2})
          (allOnesVec {P : Finset V // #P = 2}) = (v.choose 2 : ℝ) := by
        simp [dotProduct, hB.card_ground]
      have h0 : t * (v.choose 2 : ℝ) = 0 := by
        rw [hdec, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul,
          hdot1, hu₁.2, hdot_u2, add_zero, add_zero] at h1_Mw
        exact h1_Mw
      have hch_ne : (v.choose 2 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      rw [(mul_eq_zero.mp h0).resolve_right hch_ne, zero_smul]
    have hu₂_zero : u₂ = 0 := by
      obtain ⟨z, hz⟩ := hM_bij.2 u₂
      have hzV2 : z ∈ blockV2 B := by
        rw [mem_blockV2]
        intro p
        have hk1 : (((k - 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1 : (((k - 1 : ℕ) : ℝ)) * dotProduct (blockPointIndicator B p) z = 0 := by
          calc
            (((k - 1 : ℕ) : ℝ)) * dotProduct (blockPointIndicator B p) z
                = dotProduct (Mᵀ *ᵥ pairPointIndicator p) z := by
                    rw [pairBlockIncidence_transpose_mulVec_pairPointIndicator
                      (fun _ h ↦ hB.card_block h) p, smul_dotProduct, smul_eq_mul]
            _ = dotProduct (pairPointIndicator p) (M *ᵥ z) :=
                  dotProduct_transpose_mulVec' M _ _
            _ = dotProduct (pairPointIndicator p) u₂ := by rw [hz]
            _ = 0 := (mem_pairV2.mp hu₂) p
        exact (mul_eq_zero.mp h1).resolve_left hk1
      have hdot_u2 : dotProduct u₂ u₂ = 0 := by
        have h0_u2 : dotProduct u₀ u₂ = 0 := by rw [hu₀_zero, zero_dotProduct]
        have h1_u2 : dotProduct u₁ u₂ = 0 :=
          dotProduct_eq_zero_of_mem_pairV01_of_mem_pairV2 hu₁.1 hu₂
        calc
          dotProduct u₂ u₂ = dotProduct (u₀ + u₁ + u₂) u₂ := by
            simp only [add_dotProduct, h0_u2, h1_u2, zero_add]
          _ = dotProduct (M *ᵥ w) (M *ᵥ z) := by rw [← hdec, hz]
          _ = dotProduct (Mᵀ *ᵥ (M *ᵥ w)) z := (dotProduct_transpose_mulVec' M (M *ᵥ w) z).symm
          _ = dotProduct ((Mᵀ * M) *ᵥ w) z := by rw [Matrix.mulVec_mulVec]
          _ = μ₁ * dotProduct w z := by
                rw [pairBlockIncidence_transpose_mul_on_blockV1 hB (by omega) hr hinter hw,
                  smul_dotProduct, smul_eq_mul]
          _ = 0 := by
                rw [dotProduct_eq_zero_of_mem_blockV01_of_mem_blockV2 hwV01 hzV2, mul_zero]
      exact eq_zero_of_dotProduct_self_eq_zero hdot_u2
    rw [hdec, hu₀_zero, hu₂_zero, zero_add, add_zero]
    exact hu₁
  have hpre : ∀ u : {P : Finset V // #P = 2} → ℝ,
      (u ∈ pairV0 V → (M * Mᵀ) *ᵥ u = μ₀ • u) ∧
      (u ∈ pairV1 V → (M * Mᵀ) *ᵥ u = μ₁ • u) ∧
      (u ∈ pairV2 V → (M * Mᵀ) *ᵥ u = μ₂ • u) := by
    intro u
    obtain ⟨w, hw⟩ := hM_bij.2 u
    obtain ⟨w₀, hw₀, w₁, hw₁, w₂, hw₂, hdec⟩ := blockSpace_decomp hB hlr hr hBne w
    have hMMt_w : (M * Mᵀ) *ᵥ u = μ₀ • (M *ᵥ w₀) + μ₁ • (M *ᵥ w₁) + μ₂ • (M *ᵥ w₂) := by
      have h1 : (M * Mᵀ) *ᵥ (M *ᵥ w) = M *ᵥ ((Mᵀ * M) *ᵥ w) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have h2 : (Mᵀ * M) *ᵥ w = μ₀ • w₀ + μ₁ • w₁ + μ₂ • w₂ := by
        rw [hdec, Matrix.mulVec_add, Matrix.mulVec_add,
          pairBlockIncidence_transpose_mul_on_blockV0 hB hw₀,
          pairBlockIncidence_transpose_mul_on_blockV1 hB (by omega) hr hinter hw₁,
          pairBlockIncidence_transpose_mul_on_blockV2 hB (by omega) hinter hw₂]
      rw [← hw, h1, h2, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul]
    have hu_dec : u = M *ᵥ w₀ + M *ᵥ w₁ + M *ᵥ w₂ := by
      rw [← hw, hdec, Matrix.mulVec_add, Matrix.mulVec_add]
    have hm0 := hM_V0 w₀ hw₀
    have hm1 := hM_V1 w₁ hw₁
    have hm2 := hM_V2 w₂ hw₂
    have horth01 : ∀ x ∈ pairV0 V, ∀ y ∈ pairV1 V, dotProduct x y = 0 := by
      intro x hx y hy
      obtain ⟨t, rfl⟩ := mem_pairV0.mp hx
      rw [smul_dotProduct, hy.2, smul_zero]
    have horth02 : ∀ x ∈ pairV0 V, ∀ y ∈ pairV2 V, dotProduct x y = 0 := by
      intro x hx y hy
      obtain ⟨t, rfl⟩ := mem_pairV0.mp hx
      rw [smul_dotProduct, dotProduct_allOnes_eq_zero_of_mem_pairV2 hy, smul_zero]
    have horth12 : ∀ x ∈ pairV1 V, ∀ y ∈ pairV2 V, dotProduct x y = 0 :=
      fun x hx y hy ↦ dotProduct_eq_zero_of_mem_pairV01_of_mem_pairV2 hx.1 hy
    refine ⟨?_, ?_, ?_⟩
    · intro hu0
      have h1z : M *ᵥ w₁ = 0 := eq_zero_of_dotProduct_self_eq_zero <| by
        have h := horth01 u hu0 (M *ᵥ w₁) hm1
        rw [hu_dec, add_dotProduct, add_dotProduct, horth01 _ hm0 _ hm1,
          dotProduct_comm (M *ᵥ w₂), horth12 _ hm1 _ hm2, zero_add, add_zero] at h
        exact h
      have h2z : M *ᵥ w₂ = 0 := eq_zero_of_dotProduct_self_eq_zero <| by
        have h := horth02 u hu0 (M *ᵥ w₂) hm2
        rw [hu_dec, add_dotProduct, add_dotProduct, horth02 _ hm0 _ hm2,
          horth12 _ hm1 _ hm2, zero_add, zero_add] at h
        exact h
      rw [hMMt_w, h1z, h2z, smul_zero, smul_zero, add_zero, add_zero, hu_dec, h1z, h2z,
        add_zero, add_zero]
    · intro hu1
      have h0z : M *ᵥ w₀ = 0 := eq_zero_of_dotProduct_self_eq_zero <| by
        have h := horth01 (M *ᵥ w₀) hm0 u hu1
        rw [hu_dec, dotProduct_add, dotProduct_add, horth01 _ hm0 _ hm1,
          horth02 _ hm0 _ hm2, add_zero, add_zero] at h
        exact h
      have h2z : M *ᵥ w₂ = 0 := eq_zero_of_dotProduct_self_eq_zero <| by
        have h := horth12 u hu1 (M *ᵥ w₂) hm2
        rw [hu_dec, add_dotProduct, add_dotProduct, horth02 _ hm0 _ hm2,
          horth12 _ hm1 _ hm2, zero_add, zero_add] at h
        exact h
      rw [hMMt_w, h0z, h2z, smul_zero, smul_zero, zero_add, add_zero, hu_dec, h0z, h2z,
        zero_add, add_zero]
    · intro hu2
      have h0z : M *ᵥ w₀ = 0 := eq_zero_of_dotProduct_self_eq_zero <| by
        have h := horth02 (M *ᵥ w₀) hm0 u hu2
        rw [hu_dec, dotProduct_add, dotProduct_add, horth01 _ hm0 _ hm1,
          horth02 _ hm0 _ hm2, add_zero, add_zero] at h
        exact h
      have h1z : M *ᵥ w₁ = 0 := eq_zero_of_dotProduct_self_eq_zero <| by
        have h := horth12 (M *ᵥ w₁) hm1 u hu2
        rw [hu_dec, dotProduct_add, dotProduct_add, dotProduct_comm (M *ᵥ w₁) (M *ᵥ w₀),
          horth01 _ hm0 _ hm1, horth12 _ hm1 _ hm2, zero_add, add_zero] at h
        exact h
      rw [hMMt_w, h0z, h1z, smul_zero, smul_zero, zero_add, zero_add, hu_dec, h0z, h1z,
        zero_add, zero_add]
  have hv2_ne : (v : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv4
    linarith
  have hch_ne : (v.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  let bC : ℝ := (μ₁ - μ₂) / ((v : ℝ) - 2)
  let aC : ℝ := μ₂ + 2 * bC
  let cC : ℝ := (μ₀ - aC - 2 * ((v : ℝ) - 2) * bC) / (v.choose 2 : ℝ)
  refine ⟨aC, bC, cC, ?_⟩
  set L : Matrix {P : Finset V // #P = 2} {P : Finset V // #P = 2} ℝ :=
    aC • 1 + bC • (triangularGraph V).adjMatrix ℝ + cC • allOnesMatrix _
  apply Matrix.ext_of_mulVec_single
  intro P
  obtain ⟨u₀, hu₀, u₁, hu₁, u₂, hu₂, hdec⟩ :=
    pairSpace_decomp hB.card_ground (by omega) (Pi.single P (1 : ℝ))
  have hadd : ∀ x y : {P : Finset V // #P = 2} → ℝ,
      (M * Mᵀ) *ᵥ x = L *ᵥ x → (M * Mᵀ) *ᵥ y = L *ᵥ y →
      (M * Mᵀ) *ᵥ (x + y) = L *ᵥ (x + y) := by
    intro x y hx hy
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hx, hy]
  rw [hdec]
  apply hadd
  · apply hadd
    · rw [(hpre u₀).1 hu₀]
      have hAu₀ := triangularGraph_adjMatrix_on_pairV0 hB.card_ground (by omega) hu₀
      obtain ⟨t, rfl⟩ := mem_pairV0.mp hu₀
      have hdot1 : dotProduct (allOnesVec {P : Finset V // #P = 2})
          (allOnesVec {P : Finset V // #P = 2}) = (v.choose 2 : ℝ) := by
        simp [dotProduct, hB.card_ground]
      have hJu₀ : allOnesMatrix {P : Finset V // #P = 2} *ᵥ (t • allOnesVec _) =
          (v.choose 2 : ℝ) • (t • allOnesVec _) := by
        rw [Matrix.mulVec_smul, allOnesMatrix_mulVec, hdot1, smul_comm]
      dsimp only [L]
      rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
        hAu₀, hJu₀, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
        ← add_smul, ← add_smul]
      congr 1
      dsimp only [cC]
      field_simp [hch_ne]
      ring
    · rw [(hpre u₁).2.1 hu₁]
      have hAu₁ := triangularGraph_adjMatrix_on_pairV1 hB.card_ground (by omega) hu₁
      dsimp only [L]
      rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
        hAu₁, allOnesMatrix_mulVec, hu₁.2, zero_smul, smul_zero, add_zero, smul_smul, ← add_smul]
      congr 1
      dsimp only [aC, bC]
      field_simp [hv2_ne]
      ring
  · rw [(hpre u₂).2.2 hu₂]
    have hAu₂ := triangularGraph_adjMatrix_on_pairV2 hu₂
    have hdot2 := dotProduct_allOnes_eq_zero_of_mem_pairV2 hu₂
    dsimp only [L]
    rw [add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
      hAu₂, allOnesMatrix_mulVec, hdot2, zero_smul, smul_zero, add_zero, smul_smul, ← add_smul]
    congr 1
    dsimp only [aC]
    ring

/-- Unconditional consequence of Cameron's Proof of Part (b) (`main.tex:88-91`):
if a quasi-symmetric design has `#B = v.choose 2` blocks, then every `4`-subset of `V` is
contained in the same constant number `c` of blocks (with `c = 0` possible when `k < 4`). -/
theorem proposition_two_const_four_subsets {B : Finset (Finset V)} {v k l : ℕ}
    (hQS : IsQuasiSymmetricDesign B v k l) (heq : #B = v.choose 2) :
    ∃ c : ℕ, ∀ T : Finset V, #T = 4 → #(B.filter (T ⊆ ·)) = c := by
  have hB : B.IsBIBD v k l := (isQuasiSymmetricDesign_iff.mp hQS).1
  have ⟨_, _, hv4⟩ := hQS.param_bounds
  obtain ⟨a, b, cR, hMMt⟩ := pairBlockIncidence_mul_transpose_eq_linear_comb hQS heq
  have hT_eq : ∀ T : Finset V, #T = 4 → (#(B.filter (T ⊆ ·)) : ℝ) = cR := by
    intro T hT
    obtain ⟨P, hPT, hPcard⟩ := exists_subset_card_eq (s := T) (by omega : 2 ≤ #T)
    let Q : Finset V := T \ P
    have hQcard : #Q = 2 := by rw [card_sdiff_of_subset hPT, hT, hPcard]
    have hdisj : P ∩ Q = ∅ := inter_sdiff_self P T
    have hunion : P ∪ Q = T := union_sdiff_of_subset hPT
    have hPQ_ne : (⟨P, hPcard⟩ : {S : Finset V // #S = 2}) ≠ ⟨Q, hQcard⟩ := by
      intro h
      have hPQ : P = Q := congr_arg Subtype.val h
      have : #P = 0 := by
        have := congr_arg Finset.card hdisj
        rw [← hPQ, inter_self, card_empty] at this
        exact this
      omega
    have hnotadj : ¬ (triangularGraph V).Adj ⟨P, hPcard⟩ ⟨Q, hQcard⟩ := by
      rw [SimpleGraph.johnsonGraph_adj, hdisj, card_empty]
      omega
    have hent := congr_fun (congr_fun hMMt ⟨P, hPcard⟩) ⟨Q, hQcard⟩
    rw [pairBlockIncidence_mul_transpose_apply, hunion] at hent
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hPQ_ne, ite_false,
      SimpleGraph.adjMatrix_apply, hnotadj, allOnesMatrix_apply, smul_eq_mul, mul_zero,
      zero_add, mul_one] at hent
    exact hent
  have hcard_univ : #(Finset.univ : Finset V) = v := by simp [hB.card_ground]
  obtain ⟨T₀, -, hT₀⟩ := exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by omega : 4 ≤ #(Finset.univ : Finset V))
  refine ⟨#(B.filter (T₀ ⊆ ·)), fun T hT ↦ ?_⟩
  exact Nat.cast_injective ((hT_eq T hT).trans (hT_eq T₀ hT₀).symm)

/-- Forward direction of Proposition 2 under `4 ≤ k`: a quasi-symmetric design with
`#B = v.choose 2` blocks and `4 ≤ k` is a `4`-design. -/
theorem proposition_two_isFourDesign {B : Finset (Finset V)} {v k l : ℕ}
    (hQS : IsQuasiSymmetricDesign B v k l) (hk4 : 4 ≤ k) (heq : #B = v.choose 2) :
    ∃ l₄ : ℕ, B.IsTDesign 4 v k l₄ := by
  have hB : B.IsBIBD v k l := (isQuasiSymmetricDesign_iff.mp hQS).1
  have ⟨_, _, hv4⟩ := hQS.param_bounds
  obtain ⟨c, hc⟩ := proposition_two_const_four_subsets hQS heq
  have hcpos : 0 < c := by
    obtain ⟨β, hβ⟩ := hB.nonempty (by omega)
    have hβcard : #β = k := hB.card_block hβ
    obtain ⟨T₀, hT₀sub, hT₀card⟩ := exists_subset_card_eq (s := β) (by omega : 4 ≤ #β)
    rw [← hc T₀ hT₀card]
    exact card_pos.mpr ⟨β, mem_filter.mpr ⟨hβ, hT₀sub⟩⟩
  refine ⟨c, ?_⟩
  rw [Finset.isTDesign_iff]
  exact ⟨hB.card_ground, hcpos, fun β hβ ↦ hB.card_block hβ, hc⟩

omit [DecidableEq V] in
/-- Reverse direction of Proposition 2: any `4`-design with `4 ≤ v` and `k + 2 ≤ v` has at least
`v.choose 2` blocks (proved directly on the triangular graph eigenspaces). -/
theorem card_ge_choose_two_of_isFourDesign {B : Finset (Finset V)} {v k l₄ : ℕ}
    (h4 : B.IsTDesign 4 v k l₄) (hv4 : 4 ≤ v) (hkv2 : k + 2 ≤ v) :
    v.choose 2 ≤ #B := by
  classical
  have ⟨hk4, hkv⟩ := h4.le_of_isTDesign hv4
  have h3 : B.IsTDesign 3 v k (l₄ * (v - 3).choose 1 / (k - 3).choose 1) :=
    h4.of_le (by omega) hk4 hkv
  have h2 : B.IsTDesign 2 v k (l₄ * (v - 2).choose 2 / (k - 2).choose 2) :=
    h4.of_le (by omega) hk4 hkv
  set l₃ : ℕ := l₄ * (v - 3).choose 1 / (k - 3).choose 1
  set l₂ : ℕ := l₄ * (v - 2).choose 2 / (k - 2).choose 2
  have hl₃_eq : (l₃ : ℝ) * ((k : ℝ) - 3) = (l₄ : ℝ) * ((v : ℝ) - 3) := by
    have hcard_univ : #(Finset.univ : Finset V) = v := by simp [h4.card_ground]
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (Finset.univ : Finset V))
      (by omega : 3 ≤ #(Finset.univ : Finset V))
    have hmul := h4.card_filter_subset_mul_choose_card_eq (S := S) (by omega)
    rw [hS, h3.card_filter_subset_eq hS] at hmul
    norm_num at hmul
    have hcast : ((l₃ * (k - 3) : ℕ) : ℝ) = ((l₄ * (v - 3) : ℕ) : ℝ) :=
      congr_arg Nat.cast hmul
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ k),
      Nat.cast_sub (by omega : 3 ≤ v)] at hcast
    simpa using hcast
  have hl₂_eq : (l₂ : ℝ) * ((k : ℝ) - 2) = (l₃ : ℝ) * ((v : ℝ) - 2) := by
    have hcard_univ : #(Finset.univ : Finset V) = v := by simp [h4.card_ground]
    obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (Finset.univ : Finset V))
      (by omega : 2 ≤ #(Finset.univ : Finset V))
    have hmul := h3.card_filter_subset_mul_choose_card_eq (S := S) (by omega)
    rw [hS, h2.card_filter_subset_eq hS] at hmul
    norm_num at hmul
    have hcast : ((l₂ * (k - 2) : ℕ) : ℝ) = ((l₃ * (v - 2) : ℕ) : ℝ) :=
      congr_arg Nat.cast hmul
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k),
      Nat.cast_sub (by omega : 2 ≤ v)] at hcast
    simpa using hcast
  set M := pairBlockIncidence B
  have hMMt : M * Mᵀ =
      ((l₂ : ℝ) - (l₄ : ℝ)) •
          (1 : Matrix {P : Finset V // #P = 2} {P : Finset V // #P = 2} ℝ) +
        ((l₃ : ℝ) - (l₄ : ℝ)) • (triangularGraph V).adjMatrix ℝ +
        (l₄ : ℝ) • allOnesMatrix {P : Finset V // #P = 2} := by
    ext P Q
    rw [pairBlockIncidence_mul_transpose_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.johnsonGraph_adj, allOnesMatrix_apply, smul_eq_mul, mul_one]
    by_cases hPQ : P = Q
    · subst hPQ
      have hcard_inter : #(P.1 ∩ P.1) = 2 := by rw [inter_self, P.2]
      have hne32 : ¬ (2 + 1 = 2) := by omega
      simp only [ite_true, mul_one, union_idempotent, h2.card_filter_subset_eq P.2, hcard_inter,
        hne32, ite_false, mul_zero, add_zero]
      ring
    · simp only [hPQ, ite_false, mul_zero, zero_add]
      have hlt : #(P.1 ∩ Q.1) < 2 := by
        by_contra hge
        push Not at hge
        have heq : P.1 ∩ Q.1 = P.1 :=
          eq_of_subset_of_card_le inter_subset_left (by rw [P.2]; omega)
        have hsub : P.1 ⊆ Q.1 := heq ▸ inter_subset_right
        exact hPQ (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [P.2, Q.2])))
      have hci := card_union_add_card_inter P.1 Q.1
      rw [P.2, Q.2] at hci
      interval_cases hinter : #(P.1 ∩ Q.1)
      · have hu4 : #(P.1 ∪ Q.1) = 4 := by omega
        have hne12 : ¬ (0 + 1 = 2) := by omega
        rw [h4.card_filter_subset_eq hu4]
        simp only [hne12, ite_false, mul_zero, zero_add]
      · have hu3 : #(P.1 ∪ Q.1) = 3 := by omega
        have heq22 : 1 + 1 = 2 := rfl
        rw [h3.card_filter_subset_eq hu3]
        simp only [heq22, ite_true, mul_one]
        ring
  have hl₄_pos : (0 : ℝ) < (l₄ : ℝ) := Nat.cast_pos.mpr h4.pos
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    linarith
  have hk3_pos : (0 : ℝ) < (k : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    linarith
  have hvk2 : (2 : ℝ) ≤ (v : ℝ) - (k : ℝ) := by
    have : (k : ℝ) + 2 ≤ (v : ℝ) := by exact_mod_cast hkv2
    linarith
  have hl₃_gt_l₄ : (l₄ : ℝ) < (l₃ : ℝ) := by
    have hdiff : ((l₃ : ℝ) - (l₄ : ℝ)) * ((k : ℝ) - 3) = (l₄ : ℝ) * ((v : ℝ) - (k : ℝ)) := by
      linarith
    have hpos : 0 < ((l₃ : ℝ) - (l₄ : ℝ)) * ((k : ℝ) - 3) := by
      rw [hdiff]; exact mul_pos hl₄_pos (by linarith)
    nlinarith
  have hl₂_gt_l₃ : (l₃ : ℝ) < (l₂ : ℝ) := by
    have hdiff : ((l₂ : ℝ) - (l₃ : ℝ)) * ((k : ℝ) - 2) = (l₃ : ℝ) * ((v : ℝ) - (k : ℝ)) := by
      linarith
    have hpos : 0 < ((l₂ : ℝ) - (l₃ : ℝ)) * ((k : ℝ) - 2) := by
      rw [hdiff]; exact mul_pos (by linarith) (by linarith)
    nlinarith
  set ν₀ : ℝ := ((l₂ : ℝ) - (l₄ : ℝ)) + 2 * ((v : ℝ) - 2) * ((l₃ : ℝ) - (l₄ : ℝ)) +
    (l₄ : ℝ) * (v.choose 2 : ℝ)
  set ν₁ : ℝ := ((l₂ : ℝ) - (l₄ : ℝ)) + ((v : ℝ) - 4) * ((l₃ : ℝ) - (l₄ : ℝ))
  set ν₂ : ℝ := (l₂ : ℝ) - 2 * (l₃ : ℝ) + (l₄ : ℝ)
  have hν₀_pos : 0 < ν₀ := by
    have hv2 : (0 : ℝ) < (v : ℝ) - 2 := by
      have : (4 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv4
      linarith
    have hch : (0 : ℝ) < (v.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have ht1 : 0 < 2 * ((v : ℝ) - 2) * ((l₃ : ℝ) - (l₄ : ℝ)) :=
      mul_pos (mul_pos (by norm_num) hv2) (by linarith)
    have ht2 : 0 < (l₄ : ℝ) * (v.choose 2 : ℝ) := mul_pos hl₄_pos hch
    dsimp only [ν₀]
    linarith
  have hν₁_pos : 0 < ν₁ := by
    have hv4R : (4 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv4
    have ht : 0 ≤ ((v : ℝ) - 4) * ((l₃ : ℝ) - (l₄ : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    dsimp only [ν₁]
    linarith
  have hν₂_pos : 0 < ν₂ := by
    have hid : ν₂ * (((k : ℝ) - 2) * ((k : ℝ) - 3)) =
        (l₄ : ℝ) * (((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1)) := by
      dsimp only [ν₂]
      have h1 : (l₂ : ℝ) * (((k : ℝ) - 2) * ((k : ℝ) - 3)) =
          (l₄ : ℝ) * (((v : ℝ) - 2) * ((v : ℝ) - 3)) := by
        calc
          (l₂ : ℝ) * (((k : ℝ) - 2) * ((k : ℝ) - 3))
              = ((l₂ : ℝ) * ((k : ℝ) - 2)) * ((k : ℝ) - 3) := by ring
          _ = ((l₃ : ℝ) * ((v : ℝ) - 2)) * ((k : ℝ) - 3) := by rw [hl₂_eq]
          _ = ((l₃ : ℝ) * ((k : ℝ) - 3)) * ((v : ℝ) - 2) := by ring
          _ = ((l₄ : ℝ) * ((v : ℝ) - 3)) * ((v : ℝ) - 2) := by rw [hl₃_eq]
          _ = (l₄ : ℝ) * (((v : ℝ) - 2) * ((v : ℝ) - 3)) := by ring
      have h2 : (l₃ : ℝ) * (((k : ℝ) - 2) * ((k : ℝ) - 3)) =
          (l₄ : ℝ) * (((k : ℝ) - 2) * ((v : ℝ) - 3)) := by
        calc
          (l₃ : ℝ) * (((k : ℝ) - 2) * ((k : ℝ) - 3))
              = ((l₃ : ℝ) * ((k : ℝ) - 3)) * ((k : ℝ) - 2) := by ring
          _ = ((l₄ : ℝ) * ((v : ℝ) - 3)) * ((k : ℝ) - 2) := by rw [hl₃_eq]
          _ = (l₄ : ℝ) * (((k : ℝ) - 2) * ((v : ℝ) - 3)) := by ring
      calc
        ((l₂ : ℝ) - 2 * (l₃ : ℝ) + (l₄ : ℝ)) * (((k : ℝ) - 2) * ((k : ℝ) - 3))
            = (l₂ : ℝ) * (((k : ℝ) - 2) * ((k : ℝ) - 3)) -
              2 * ((l₃ : ℝ) * (((k : ℝ) - 2) * ((k : ℝ) - 3))) +
              (l₄ : ℝ) * (((k : ℝ) - 2) * ((k : ℝ) - 3)) := by ring
        _ = (l₄ : ℝ) * (((v : ℝ) - 2) * ((v : ℝ) - 3)) -
            2 * ((l₄ : ℝ) * (((k : ℝ) - 2) * ((v : ℝ) - 3))) +
            (l₄ : ℝ) * (((k : ℝ) - 2) * ((k : ℝ) - 3)) := by rw [h1, h2]
        _ = (l₄ : ℝ) * (((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1)) := by ring
    have hdenom : 0 < ((k : ℝ) - 2) * ((k : ℝ) - 3) := mul_pos hk2_pos hk3_pos
    have hnum : 0 < (l₄ : ℝ) * (((v : ℝ) - (k : ℝ)) * ((v : ℝ) - (k : ℝ) - 1)) :=
      mul_pos hl₄_pos (mul_pos (by linarith) (by linarith))
    have hprod : 0 < ν₂ * (((k : ℝ) - 2) * ((k : ℝ) - 3)) := hid ▸ hnum
    exact (mul_pos_iff_of_pos_right hdenom).mp hprod
  have hMt_inj : Function.Injective Mᵀ.mulVec := by
    intro u₁ u₂ hu
    suffices hzero : ∀ u : {P : Finset V // #P = 2} → ℝ, Mᵀ *ᵥ u = 0 → u = 0 by
      exact sub_eq_zero.mp (hzero (u₁ - u₂) (by rw [Matrix.mulVec_sub, hu, sub_self]))
    intro u hu
    have hMMt_u : (M * Mᵀ) *ᵥ u = 0 := by rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
    obtain ⟨u₀, hu₀, u₁, hu₁, u₂, hu₂, hdec⟩ := pairSpace_decomp h4.card_ground (by omega) u
    have hdot : dotProduct u ((M * Mᵀ) *ᵥ u) = 0 := by rw [hMMt_u, dotProduct_zero]
    have h0 : (M * Mᵀ) *ᵥ u₀ = ν₀ • u₀ := by
      have hAu₀ := triangularGraph_adjMatrix_on_pairV0 h4.card_ground (by omega) hu₀
      obtain ⟨t, rfl⟩ := mem_pairV0.mp hu₀
      have hdot1 : dotProduct (allOnesVec {P : Finset V // #P = 2})
          (allOnesVec {P : Finset V // #P = 2}) = (v.choose 2 : ℝ) := by
        simp [dotProduct, h4.card_ground]
      have hJu₀ : allOnesMatrix {P : Finset V // #P = 2} *ᵥ (t • allOnesVec _) =
          (v.choose 2 : ℝ) • (t • allOnesVec _) := by
        rw [Matrix.mulVec_smul, allOnesMatrix_mulVec, hdot1, smul_comm]
      rw [hMMt, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
        hAu₀, hJu₀, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
        ← add_smul, ← add_smul]
      congr 1
      dsimp only [ν₀]
      ring
    have h1 : (M * Mᵀ) *ᵥ u₁ = ν₁ • u₁ := by
      rw [hMMt, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
        triangularGraph_adjMatrix_on_pairV1 h4.card_ground (by omega) hu₁,
        allOnesMatrix_mulVec, hu₁.2, zero_smul, smul_zero, add_zero, smul_smul, ← add_smul]
      congr 1
      dsimp only [ν₁]
      ring
    have h2' : (M * Mᵀ) *ᵥ u₂ = ν₂ • u₂ := by
      rw [hMMt, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, one_mulVec,
        triangularGraph_adjMatrix_on_pairV2 hu₂, allOnesMatrix_mulVec,
        dotProduct_allOnes_eq_zero_of_mem_pairV2 hu₂, zero_smul, smul_zero, add_zero,
        smul_smul, ← add_smul]
      congr 1
      dsimp only [ν₂]
      ring
    have h01 : dotProduct u₀ u₁ = 0 := by
      obtain ⟨t, rfl⟩ := mem_pairV0.mp hu₀
      rw [smul_dotProduct, hu₁.2, smul_zero]
    have h02 : dotProduct u₀ u₂ = 0 := by
      obtain ⟨t, rfl⟩ := mem_pairV0.mp hu₀
      rw [smul_dotProduct, dotProduct_allOnes_eq_zero_of_mem_pairV2 hu₂, smul_zero]
    have h12 : dotProduct u₁ u₂ = 0 :=
      dotProduct_eq_zero_of_mem_pairV01_of_mem_pairV2 hu₁.1 hu₂
    have hsum_eig : (M * Mᵀ) *ᵥ u = ν₀ • u₀ + ν₁ • u₁ + ν₂ • u₂ := by
      rw [hdec, Matrix.mulVec_add, Matrix.mulVec_add, h0, h1, h2']
    have hquad : ν₀ * dotProduct u₀ u₀ + ν₁ * dotProduct u₁ u₁ + ν₂ * dotProduct u₂ u₂ = 0 := by
      rw [hsum_eig, hdec] at hdot
      have h10 : dotProduct u₁ u₀ = 0 := by rw [dotProduct_comm, h01]
      have h20 : dotProduct u₂ u₀ = 0 := by rw [dotProduct_comm, h02]
      have h21 : dotProduct u₂ u₁ = 0 := by rw [dotProduct_comm, h12]
      simp only [add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul,
        h01, h02, h12, h10, h20, h21, add_zero, zero_add] at hdot
      exact hdot
    have hp0 : 0 ≤ ν₀ * dotProduct u₀ u₀ :=
      mul_nonneg hν₀_pos.le (Finset.sum_nonneg fun P _ ↦ mul_self_nonneg (u₀ P))
    have hp1 : 0 ≤ ν₁ * dotProduct u₁ u₁ :=
      mul_nonneg hν₁_pos.le (Finset.sum_nonneg fun P _ ↦ mul_self_nonneg (u₁ P))
    have hp2 : 0 ≤ ν₂ * dotProduct u₂ u₂ :=
      mul_nonneg hν₂_pos.le (Finset.sum_nonneg fun P _ ↦ mul_self_nonneg (u₂ P))
    have hz0 : dotProduct u₀ u₀ = 0 :=
      (mul_eq_zero.mp (by linarith : ν₀ * dotProduct u₀ u₀ = 0)).resolve_left hν₀_pos.ne'
    have hz1 : dotProduct u₁ u₁ = 0 :=
      (mul_eq_zero.mp (by linarith : ν₁ * dotProduct u₁ u₁ = 0)).resolve_left hν₁_pos.ne'
    have hz2 : dotProduct u₂ u₂ = 0 :=
      (mul_eq_zero.mp (by linarith : ν₂ * dotProduct u₂ u₂ = 0)).resolve_left hν₂_pos.ne'
    rw [hdec, eq_zero_of_dotProduct_self_eq_zero hz0, eq_zero_of_dotProduct_self_eq_zero hz1,
      eq_zero_of_dotProduct_self_eq_zero hz2, add_zero, add_zero]
  have hrank : Module.finrank ℝ ({P : Finset V // #P = 2} → ℝ) ≤ Module.finrank ℝ (B → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective (f := Matrix.toLin' Mᵀ) (fun u₁ u₂ hu ↦ hMt_inj hu)
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe,
    SimpleGraph.card_finset_card_eq 2, h4.card_ground] at hrank
  exact hrank

/-- Reverse direction of Proposition 2 (`main.tex:55-58`): any quasi-symmetric design that is
also a `4`-design achieves equality `#B = v.choose 2`. -/
theorem proposition_two_of_isFourDesign {B : Finset (Finset V)} {v k l : ℕ}
    (hQS : IsQuasiSymmetricDesign B v k l) (h4 : ∃ l₄ : ℕ, B.IsTDesign 4 v k l₄) :
    #B = v.choose 2 := by
  have ⟨_, hkv2, hv4⟩ := hQS.param_bounds
  obtain ⟨l₄, hl₄⟩ := h4
  exact le_antisymm (quasiSymmetric_card_le_choose_two hQS)
    (card_ge_choose_two_of_isFourDesign hl₄ hv4 hkv2)

/-- **Proposition 2** of Cameron (`arXiv:2101.01946v1`, `main.tex:55-58`, with sharp repair
`4 ≤ k`; see `README.md` `## Formalization Notes` for counterexamples at `k ∈ {2, 3}`):
a quasi-symmetric design on `v` points with block size `4 ≤ k` has at most `v.choose 2` blocks,
with equality if and only if it is a `4`-design. -/
theorem proposition_two {B : Finset (Finset V)} {v k l : ℕ}
    (hQS : IsQuasiSymmetricDesign B v k l) (hk4 : 4 ≤ k) :
    #B ≤ v.choose 2 ∧ (#B = v.choose 2 ↔ ∃ l₄ : ℕ, B.IsTDesign 4 v k l₄) :=
  ⟨quasiSymmetric_card_le_choose_two hQS,
    ⟨proposition_two_isFourDesign hQS hk4, proposition_two_of_isFourDesign hQS⟩⟩

end PartBAndPropositionTwo

end Papers.arxiv_2101_01946
