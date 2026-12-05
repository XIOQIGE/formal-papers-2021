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
public import Papers.arxiv_2102_09661.Step1Sylvester
public import Papers.arxiv_2102_09661.Step1CountWitness

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Step 1 Coupled Sylvester System: Generic Full Column Rank (`lemma:count` Part 1)

This module proves Part 1 of Lemma `\ref{lemma:count}` (`draft.tex`, lines 409–425 and Appendix
lines 610–645): for `m ≥ 5`, slice bounds `∀ i : Fin m, sliceIndex b i.1 < n`,
`n ≥ 8 * (4 * b + 2)`, and `3 * (4 * b + 2) ≤ r ≤ n`, the Step 1 linear operator
`sylvesterMatrix b M` generically has trivial kernel on `StiefelFactorSet n r`, and consequently
every solution `Y` in `unknownOuterRowsSubmodule` to `\eqref{eq:sylvester}` recovers the true
outer rows `outerRowsPart n (sliceIndex b i) b (X i)` uniquely.

Because the paper's sketch at `draft.tex:645` (repeating `{1, 3, i}`) can fail when `k_i` is close
to `J₁` or `J₃`, our single witness `(A₀, B_star, C₀)` separates `J₀, J₂, J₄` by `≥ 4b + 2` so that
every remaining slice interval `\mathcal{I}_{k_i}(2b)` hits at most one of `J₀, J₂, J₄` and
therefore misses at least two of them, closing all remaining slices uniformly.

## Source correspondence

* `draft.tex` (`arXiv:2102.09661`):
  - Section `\ref{sec:details1}` (lines 409–425): Lemma `\ref{lemma:count}` Part 1,
    `\eqref{eq:sylvester}`, `\eqref{eq:cond_lemma}`.
  - Appendix `\ref{sec:proof_lemma_count}` (lines 610–645): block witness proof.

## Formalization Notes

None in the statement of `\ref{lemma:count}` Part 1; the witness proof repairs the informal
slice-overlap omission at `draft.tex:645`.
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators Matrix

section Step1CountProof

private def flipCol0CS1 {n r : ℕ} (fA fB : Bool) (C : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  let s : ℝ := (if fA then -1 else 1) * (if fB then -1 else 1)
  Matrix.of fun l k ↦ if k.1 = 0 then s * C l k else C l k

private lemma cpSliceMatrix_flipCol0S1 {n r : ℕ} (fA fB : Bool)
    (A B C : Matrix (Fin n) (Fin r) ℝ) (l : Fin n) :
    cpSliceMatrix (if fA then colFlip0 A else A) (if fB then colFlip0 B else B)
      (flipCol0CS1 fA fB C) l = cpSliceMatrix A B C l := by
  ext a b
  simp only [cpSliceMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.1 = 0 <;> by_cases hA : fA <;> by_cases hB : fB <;>
    simp [colFlip0_apply, flipCol0CS1, hk, hA, hB]

private noncomputable def cpSlicePolyS1 {n r : ℕ} (l p q : Fin n) :
    MvPolynomial (FactorVar n r) ℝ :=
  ∑ k : Fin r, varA p k * varC l k * varB q k

private lemma evalFactorPoly_cpSlicePolyS1 {n r : ℕ} (l p q : Fin n) (x : FactorTriple n r) :
    evalFactorPoly (cpSlicePolyS1 l p q) x = cpSliceMatrix x.1 x.2.1 x.2.2 l p q := by
  simp only [cpSlicePolyS1, evalFactorPoly_sum, evalFactorPoly_mul, evalFactorPoly_varA,
    evalFactorPoly_varC, evalFactorPoly_varB, cpSliceMatrix_apply]

private lemma kill_row_from_block {n r b m K : ℕ} {M₀ X : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {B_star : Matrix (Fin n) (Fin r) ℝ}
    (hX_mem : ∀ i : Fin m, X i ∈ unknownOuterRowsSubmodule n b (sliceIndex b i.1))
    (hX_sylv : ∀ (i j : Fin m) (p q : Fin n),
      (p, q) ∉ quadSuppSet n b (sliceIndex b i.1) (sliceIndex b j.1) →
      sylvesterPair (M₀ i) (M₀ j) (X i) (X j) p q = 0)
    (hK_eq : K = 4 * b + 2) (hKn : K ≤ n) {u i : Fin m} {Ju : Finset (Fin n)} {ju : Fin K → Fin n}
    (hju : ∀ t, ju t ∈ Ju) (bu : ℕ) (hbu : bu + K ≤ r)
    (hB_det : ∀ (S : Finset (Fin n)) (hS : S.card = K),
      ((Matrix.of fun (i : Fin K) (c : Fin n) ↦ B_star c ⟨bu + i.1, by omega⟩).submatrix
        id (fun j ↦ ((S.orderIsoOfFin hS).toEquiv j).1)).det ≠ 0)
    (hMu_val : ∀ t c, M₀ u (ju t) c = B_star c ⟨bu + t.1, by omega⟩)
    (hMu_supp : ∀ p ∉ Ju, ∀ c, M₀ u p c = 0)
    (hJu_Ik_u : ∀ p ∈ Ju, p ∉ intervalSet n (sliceIndex b u) (2 * b))
    (hJu_Ik_i : ∀ p ∈ Ju, p ∉ intervalSet n (sliceIndex b i) (2 * b))
    {q : Fin n} (hqi : q ∉ intervalSet n (sliceIndex b i) (2 * b))
    (hqu : q ∉ intervalSet n (sliceIndex b u) (2 * b))
    (hq_nbr : ¬ ∃ p ∈ Ju, natDist q.1 p.1 ≤ 2 * b)
    (hMi_Ju : ∀ p ∈ Ju, ∀ c, M₀ i p c = 0) (hMi_q : ∀ c, M₀ i q c = 0) :
    ∀ c, X i q c = 0 := by
  have heq : ∀ t : Fin K, (∑ c : Fin n, B_star c ⟨bu + t.1, by omega⟩ * X i q c) = 0 := by
    intro t
    have hpt : ju t ∈ Ju := hju t
    have hp_quad : (ju t, q) ∉ quadSuppSet n b (sliceIndex b i) (sliceIndex b u) := fun hm ↦ by
      rw [mem_quadSuppSet_iff] at hm
      rcases hm with h1 | h1 | h1 | h1 | h1
      · exact hq_nbr ⟨ju t, hpt, by rwa [natDist_comm]⟩
      · exact hJu_Ik_i (ju t) hpt (mem_intervalSet_iff.mpr h1)
      · exact hqi (mem_intervalSet_iff.mpr h1)
      · exact hJu_Ik_u (ju t) hpt (mem_intervalSet_iff.mpr h1)
      · exact hqu (mem_intervalSet_iff.mpr h1)
    have hqnJu : q ∉ Ju := fun h ↦ hq_nbr ⟨q, h, by simp⟩
    have hs := hX_sylv i u (ju t) q hp_quad
    simp only [sylvesterPair_apply] at hs
    have hsimp : (∑ c', (X i (ju t) c' * M₀ u q c' - M₀ u (ju t) c' * X i q c' +
        M₀ i (ju t) c' * X u q c' - X u (ju t) c' * M₀ i q c')) =
        -∑ c', B_star c' ⟨bu + t.1, by omega⟩ * X i q c' := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [hMu_supp q hqnJu c', hMi_Ju (ju t) hpt c', hMi_q c', hMu_val t c']
      ring
    rwa [hsimp, neg_eq_zero] at hs
  let S₀ : Finset (Fin n) := intervalSet n q.1 b ∪ intervalSet n (sliceIndex b i) b
  have hS₀_card : S₀.card ≤ K := (Finset.card_union_le _ _).trans (by
    have := card_intervalSet_le n q.1 b; have := card_intervalSet_le n (sliceIndex b i) b
    rw [hK_eq]; omega)
  have hsupp : ∀ c', c' ∉ S₀ → X i q c' = 0 := fun c' hc' ↦
    mem_unknownMatSubmodule_iff.mp (mem_unknownOuterRowsSubmodule_iff.mp (hX_mem i)).1 q c'
      fun hm ↦ hc' (by
        rw [mem_unknownSliceSupport_iff] at hm
        rw [Finset.mem_union, mem_intervalSet_iff, mem_intervalSet_iff]
        rcases hm with h1 | h2 | h3
        · exact Or.inl (by rwa [natDist_comm])
        · dsimp only at h2; rw [natDist_le_iff] at h2
          exact False.elim (hqi (mem_intervalSet_iff.mpr (by rw [natDist_le_iff]; omega)))
        · exact Or.inr h3)
  exact congrFun (mul_transpose_col_eq_zero_of_submatrix_det_ne_zero B_star bu hbu
    hB_det hKn hS₀_card hsupp heq)

private lemma sylvesterPair_eq_zero_of_mulVec_eq_zero {n b m : ℕ}
    (M : Fin m → Matrix (Fin n) (Fin n) ℝ) {v : SylvesterVarIdx n b m → ℝ}
    (hv : sylvesterMatrix b M *ᵥ v = 0) (i j : Fin m) (p q : Fin n)
    (hpq : (p, q) ∉ quadSuppSet n b (sliceIndex b i.1) (sliceIndex b j.1)) :
    sylvesterPair (M i) (M j) (varVecToMatrices v i) (varVecToMatrices v j) p q = 0 := by
  have hv' : sylvesterMatrix b M *ᵥ matricesToVarVec b (varVecToMatrices v) = 0 := by
    rwa [matricesToVarVec_varVecToMatrices]
  have hlt : ∀ {a c : Fin m} (hac : a < c) {u w : Fin n} (huw : u < w)
      (hsupp : (u, w) ∉ quadSuppSet n b (sliceIndex b a.1) (sliceIndex b c.1)),
      sylvesterPair (M a) (M c) (varVecToMatrices v a) (varVecToMatrices v c) u w = 0 := by
    intro a c hac u w huw hsupp
    have h0 := congrFun hv' ⟨(a, c, u, w), hac, huw, hsupp⟩
    rwa [sylvesterMatrix_mulVec_apply, matricesToVarVec_varVecToMatrices] at h0
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases lt_trichotomy p q with hpq_lt | rfl | hqp
    · exact hlt hij hpq_lt hpq
    · exact sylvesterPair_diag (M i) (M j) (varVecToMatrices v i) (varVecToMatrices v j) p
    · have hpq' : (q, p) ∉ quadSuppSet n b (sliceIndex b i.1) (sliceIndex b j.1) := fun h ↦
          hpq (by simp only [mem_quadSuppSet_iff, natDist_comm] at h ⊢; tauto)
      rw [sylvesterPair_skew (M i) (M j) _ _ q p, hlt hij hqp hpq', neg_zero]
  · have hs := congrFun (congrFun (sylvesterPair_swap (M i) (M i)
        (varVecToMatrices v i) (varVecToMatrices v i)) p) q
    simp only [Matrix.neg_apply] at hs
    linarith only [hs]
  · have hpq' : (p, q) ∉ quadSuppSet n b (sliceIndex b j.1) (sliceIndex b i.1) := fun h ↦
        hpq (by simp only [mem_quadSuppSet_iff] at h ⊢; tauto)
    rw [sylvesterPair_swap]; simp only [Matrix.neg_apply, neg_eq_zero]
    rcases lt_trichotomy p q with hpq_lt | rfl | hqp
    · exact hlt hji hpq_lt hpq'
    · exact sylvesterPair_diag (M j) (M i) (varVecToMatrices v j) (varVecToMatrices v i) p
    · have hpq'' : (q, p) ∉ quadSuppSet n b (sliceIndex b j.1) (sliceIndex b i.1) := fun h ↦
          hpq' (by simp only [mem_quadSuppSet_iff, natDist_comm] at h ⊢; tauto)
      rw [sylvesterPair_skew (M j) (M i) _ _ q p, hlt hji hqp hpq'', neg_zero]

private lemma exists_witness_step1 {n r b m : ℕ} (hm : 5 ≤ m)
    (hi_lt : ∀ i : Fin m, sliceIndex b i.1 < n)
    (hn : 8 * (4 * b + 2) ≤ n) (hr1 : 3 * (4 * b + 2) ≤ r) (hr2 : r ≤ n) :
    ∃ A₀ B₀ C₀ : Matrix (Fin n) (Fin r) ℝ, AssumpON A₀ B₀ ∧
      Function.Injective (sylvesterMatrix b
        (fun i : Fin m ↦ cpSliceMatrix A₀ B₀ C₀ ⟨sliceIndex b i.1, hi_lt i⟩)).mulVec := by
  classical
  let K : ℕ := 4 * b + 2
  have hK_pos : 0 < K := by dsimp [K]; omega
  let j0 : Fin K ↪ Fin n := ⟨fun t ↦ ⟨12 * b + 6 + t.1, by omega⟩,
    fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let j2 : Fin K ↪ Fin n := ⟨fun t ↦ ⟨20 * b + 9 + t.1, by omega⟩,
    fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let j4 : Fin K ↪ Fin n := ⟨fun t ↦ ⟨28 * b + 12 + t.1, by omega⟩,
    fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let J0 : Finset (Fin n) := Finset.univ.map j0
  let J2 : Finset (Fin n) := Finset.univ.map j2
  let J4 : Finset (Fin n) := Finset.univ.map j4
  have hJ0_b : ∀ p ∈ J0, 12 * b + 6 ≤ p.1 ∧ p.1 ≤ 16 * b + 7 := fun p hp ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hp
    have hval : (j0 t).1 = 12 * b + 6 + t.1 := rfl
    have ht : t.1 < 4 * b + 2 := t.2
    omega
  have hJ2_b : ∀ p ∈ J2, 20 * b + 9 ≤ p.1 ∧ p.1 ≤ 24 * b + 10 := fun p hp ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hp
    have hval : (j2 t).1 = 20 * b + 9 + t.1 := rfl
    have ht : t.1 < 4 * b + 2 := t.2
    omega
  have hJ4_b : ∀ p ∈ J4, 28 * b + 12 ≤ p.1 ∧ p.1 ≤ 32 * b + 13 := fun p hp ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hp
    have hval : (j4 t).1 = 28 * b + 12 + t.1 := rfl
    have ht : t.1 < 4 * b + 2 := t.2
    omega
  let nbr1 (J : Finset (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter fun p : Fin n ↦ ∃ q ∈ J, natDist p.1 q.1 ≤ b
  let nbr2 (J : Finset (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter fun p : Fin n ↦ ∃ q ∈ J, natDist p.1 q.1 ≤ 2 * b
  let s0 : Fin m := ⟨0, by omega⟩
  let s2 : Fin m := ⟨2, by omega⟩
  let s4 : Fin m := ⟨4, by omega⟩
  have hs02 : s0 ≠ s2 := by simp [s0, s2, Fin.ext_iff]
  have hs04 : s0 ≠ s4 := by simp [s0, s4, Fin.ext_iff]
  have hs24 : s2 ≠ s4 := by simp [s2, s4, Fin.ext_iff]
  let Bad0 : Finset (Fin n) := nbr1 J0 ∪ intervalSet n (sliceIndex b 0) b
  let Bad2 : Finset (Fin n) := nbr1 J2 ∪ intervalSet n (sliceIndex b 2) b
  let Bad4 : Finset (Fin n) := nbr1 J4 ∪ intervalSet n (sliceIndex b 4) b
  have hIk0_b : ∀ p ∈ intervalSet n (sliceIndex b 0) (2 * b), p.1 ≤ 2 * b := fun p hp ↦ by
    rw [mem_intervalSet_iff, natDist_le_iff, sliceIndex_def] at hp; omega
  have hIk2_b : ∀ p ∈ intervalSet n (sliceIndex b 2) (2 * b),
      2 * b + 2 ≤ p.1 ∧ p.1 ≤ 6 * b + 2 := fun p hp ↦ by
    rw [mem_intervalSet_iff, natDist_le_iff, sliceIndex_def] at hp; omega
  have hIk4_b : ∀ p ∈ intervalSet n (sliceIndex b 4) (2 * b),
      6 * b + 4 ≤ p.1 ∧ p.1 ≤ 10 * b + 4 := fun p hp ↦ by
    rw [mem_intervalSet_iff, natDist_le_iff, sliceIndex_def] at hp; omega
  have hBad0_b : ∀ p ∈ Bad0, p.1 ≤ b ∨ (11 * b + 6 ≤ p.1 ∧ p.1 ≤ 17 * b + 7) := fun p hp ↦ by
    rw [Finset.mem_union, Finset.mem_filter, mem_intervalSet_iff, natDist_le_iff,
      sliceIndex_def] at hp
    rcases hp with ⟨_, h1⟩ | h2
    · obtain ⟨_, _⟩ := mem_nbr_bounds hJ0_b h1; exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (by omega)
  have hBad2_b : ∀ p ∈ Bad2,
      (3 * b + 2 ≤ p.1 ∧ p.1 ≤ 5 * b + 2) ∨ (19 * b + 9 ≤ p.1 ∧ p.1 ≤ 25 * b + 10) :=
    fun p hp ↦ by
      rw [Finset.mem_union, Finset.mem_filter, mem_intervalSet_iff, natDist_le_iff,
        sliceIndex_def] at hp
      rcases hp with ⟨_, h1⟩ | h2
      · obtain ⟨_, _⟩ := mem_nbr_bounds hJ2_b h1; exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
  have hBad4_b : ∀ p ∈ Bad4,
      (7 * b + 4 ≤ p.1 ∧ p.1 ≤ 9 * b + 4) ∨ (27 * b + 12 ≤ p.1 ∧ p.1 ≤ 33 * b + 13) :=
    fun p hp ↦ by
      rw [Finset.mem_union, Finset.mem_filter, mem_intervalSet_iff, natDist_le_iff,
        sliceIndex_def] at hp
      rcases hp with ⟨_, h1⟩ | h2
      · obtain ⟨_, _⟩ := mem_nbr_bounds hJ4_b h1; exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
  have hd_Bad02 : Disjoint Bad0 Bad2 := Finset.disjoint_left.mpr fun p h0 h2 ↦ by
    have := hBad0_b p h0; have := hBad2_b p h2; omega
  have hd_Bad04 : Disjoint Bad0 Bad4 := Finset.disjoint_left.mpr fun p h0 h4 ↦ by
    have := hBad0_b p h0; have := hBad4_b p h4; omega
  have hd_Bad24 : Disjoint Bad2 Bad4 := Finset.disjoint_left.mpr fun p h2 h4 ↦ by
    have := hBad2_b p h2; have := hBad4_b p h4; omega
  have hN20_b : ∀ p ∈ nbr2 J0, 10 * b + 6 ≤ p.1 ∧ p.1 ≤ 18 * b + 7 := fun p hp ↦ by
    obtain ⟨_, h1⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _⟩ := mem_nbr_bounds hJ0_b h1; exact ⟨by omega, by omega⟩
  have hN22_b : ∀ p ∈ nbr2 J2, 18 * b + 9 ≤ p.1 ∧ p.1 ≤ 26 * b + 10 := fun p hp ↦ by
    obtain ⟨_, h1⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _⟩ := mem_nbr_bounds hJ2_b h1; exact ⟨by omega, by omega⟩
  have hN24_b : ∀ p ∈ nbr2 J4, 26 * b + 12 ≤ p.1 ∧ p.1 ≤ 34 * b + 13 := fun p hp ↦ by
    obtain ⟨_, h1⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _⟩ := mem_nbr_bounds hJ4_b h1; exact ⟨by omega, by omega⟩
  let k0n : Fin n := ⟨sliceIndex b s0.1, hi_lt s0⟩
  let k2n : Fin n := ⟨sliceIndex b s2.1, hi_lt s2⟩
  let k4n : Fin n := ⟨sliceIndex b s4.1, hi_lt s4⟩
  have hK_lt_Bad0 : K < Bad0.card := by
    rw [show K = J0.card by simp [J0]]
    refine Nat.lt_of_lt_of_le (Nat.lt_add_one _) ?_
    rw [← Finset.card_insert_of_notMem (a := k0n) (fun h ↦ by
      have := hJ0_b k0n h; simp only [k0n, s0, sliceIndex_def] at this; omega)]
    exact Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (mem_intervalSet_iff.mpr (by simp [k0n, s0])),
       fun p hp ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr
         ⟨Finset.mem_univ _, ⟨p, hp, by simp⟩⟩)⟩)
  have hK_lt_Bad2 : K < Bad2.card := by
    rw [show K = J2.card by simp [J2]]
    refine Nat.lt_of_lt_of_le (Nat.lt_add_one _) ?_
    rw [← Finset.card_insert_of_notMem (a := k2n) (fun h ↦ by
      have := hJ2_b k2n h; simp only [k2n, s2, sliceIndex_def] at this; omega)]
    exact Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (mem_intervalSet_iff.mpr (by simp [k2n, s2])),
       fun p hp ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr
         ⟨Finset.mem_univ _, ⟨p, hp, by simp⟩⟩)⟩)
  have hK_lt_Bad4 : K < Bad4.card := by
    rw [show K = J4.card by simp [J4]]
    refine Nat.lt_of_lt_of_le (Nat.lt_add_one _) ?_
    rw [← Finset.card_insert_of_notMem (a := k4n) (fun h ↦ by
      have := hJ4_b k4n h; simp only [k4n, s4, sliceIndex_def] at this; omega)]
    exact Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ (mem_intervalSet_iff.mpr (by simp [k4n, s4])),
       fun p hp ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr
         ⟨Finset.mem_univ _, ⟨p, hp, by simp⟩⟩)⟩)
  have h3Kn : 3 * K < n := by dsimp [K]; omega
  obtain ⟨B_star, hB_star_orth, hCondA, hCondB⟩ := exists_B_star_generic h3Kn hr1 hr2
    hd_Bad02 hd_Bad04 hd_Bad24 hK_lt_Bad0 hK_lt_Bad2 hK_lt_Bad4
  let uA : Fin (3 * K) ↪ Fin n := ⟨fun t ↦
    if h1 : t.1 < K then j0 ⟨t.1, h1⟩
    else if h2 : t.1 < 2 * K then j2 ⟨t.1 - K, by omega⟩
    else j4 ⟨t.1 - 2 * K, by omega⟩, fun a c h ↦ by
      have ha0 : ∀ t : Fin K, 12 * b + 6 ≤ (j0 t).1 ∧ (j0 t).1 ≤ 16 * b + 7 := fun t ↦
        hJ0_b (j0 t) (Finset.mem_map_of_mem _ (Finset.mem_univ _))
      have ha2 : ∀ t : Fin K, 20 * b + 9 ≤ (j2 t).1 ∧ (j2 t).1 ≤ 24 * b + 10 := fun t ↦
        hJ2_b (j2 t) (Finset.mem_map_of_mem _ (Finset.mem_univ _))
      have ha4 : ∀ t : Fin K, 28 * b + 12 ≤ (j4 t).1 ∧ (j4 t).1 ≤ 32 * b + 13 := fun t ↦
        hJ4_b (j4 t) (Finset.mem_map_of_mem _ (Finset.mem_univ _))
      dsimp only at h
      by_cases a1 : a.1 < K <;> by_cases a2 : a.1 < 2 * K <;>
        by_cases c1 : c.1 < K <;> by_cases c2 : c.1 < 2 * K <;> try omega
      · simp only [a1, c1, ↓reduceDIte] at h
        exact Fin.ext (by have := congrArg Fin.val (j0.injective h); omega)
      · simp only [a1, c1, c2, ↓reduceDIte] at h
        have := ha0 ⟨a.1, a1⟩; have := ha2 ⟨c.1 - K, by omega⟩
        have := congrArg Fin.val h; omega
      · simp only [a1, c1, c2, ↓reduceDIte] at h
        have := ha0 ⟨a.1, a1⟩; have := ha4 ⟨c.1 - 2 * K, by omega⟩
        have := congrArg Fin.val h; omega
      · simp only [a1, a2, c1, ↓reduceDIte] at h
        have := ha2 ⟨a.1 - K, by omega⟩; have := ha0 ⟨c.1, c1⟩
        have := congrArg Fin.val h; omega
      · simp only [a1, a2, c1, c2, ↓reduceDIte] at h
        have hij : a.1 - K = c.1 - K := congrArg Fin.val (j2.injective h)
        exact Fin.ext (by omega)
      · simp only [a1, a2, c1, c2, ↓reduceDIte] at h
        have := ha2 ⟨a.1 - K, by omega⟩; have := ha4 ⟨c.1 - 2 * K, by omega⟩
        have := congrArg Fin.val h; omega
      · simp only [a1, a2, c1, ↓reduceDIte] at h
        have := ha4 ⟨a.1 - 2 * K, by omega⟩; have := ha0 ⟨c.1, c1⟩
        have := congrArg Fin.val h; omega
      · simp only [a1, a2, c1, c2, ↓reduceDIte] at h
        have := ha4 ⟨a.1 - 2 * K, by omega⟩; have := ha2 ⟨c.1 - K, by omega⟩
        have := congrArg Fin.val h; omega
      · simp only [a1, a2, c1, c2, ↓reduceDIte] at h
        have hij : a.1 - 2 * K = c.1 - 2 * K := congrArg Fin.val (j4.injective h)
        exact Fin.ext (by omega)⟩
  have huA0 : ∀ (s : ℕ) (hs : s < K), uA ⟨s, by omega⟩ = j0 ⟨s, hs⟩ := fun s hs ↦ by
    change (if h1 : s < K then j0 ⟨s, h1⟩ else _) = _; exact dite_eq_left hs
  have huA2 : ∀ (s : ℕ) (hs1 : K ≤ s) (hs2 : s < 2 * K),
      uA ⟨s, by omega⟩ = j2 ⟨s - K, by omega⟩ := fun s hs1 hs2 ↦ by
    change (if h1 : s < K then _ else if h2 : s < 2 * K then j2 ⟨s - K, _⟩ else _) = _
    rw [dite_eq_right (Nat.not_lt.mpr hs1), dite_eq_left hs2]
  have huA4 : ∀ (s : ℕ) (hs1 : 2 * K ≤ s) (hs2 : s < 3 * K),
      uA ⟨s, by omega⟩ = j4 ⟨s - 2 * K, by omega⟩ := fun s hs1 hs2 ↦ by
    change (if h1 : s < K then _ else if h2 : s < 2 * K then _ else j4 ⟨s - 2 * K, _⟩) = _
    rw [dite_eq_right (by omega), dite_eq_right (Nat.not_lt.mpr hs1)]
  let αA : Fin (3 * K) ↪ Fin r := ⟨fun t ↦ ⟨t.1, t.2.trans_le hr1⟩,
    fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  obtain ⟨φA, hφA⟩ := exists_permCol_ext hr2 αA uA
  let A₀ : Matrix (Fin n) (Fin r) ℝ := permColMatS1 φA
  let C₀ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun l c ↦
    if l = k0n then (if c.1 < K then 1 else 0)
    else if l = k2n then (if K ≤ c.1 ∧ c.1 < 2 * K then 1 else 0)
    else if l = k4n then (if 2 * K ≤ c.1 ∧ c.1 < 3 * K then 1 else 0)
    else 0
  refine ⟨A₀, B_star, C₀,
    assumpON_iff.mpr ⟨isOrthonormalCols_permColMatS1 φA, hB_star_orth⟩, ?_⟩
  let M₀ : Fin m → Matrix (Fin n) (Fin n) ℝ :=
    fun i ↦ cpSliceMatrix A₀ B_star C₀ ⟨sliceIndex b i.1, hi_lt i⟩
  have hk02 : k0n ≠ k2n := fun h ↦ hs02 (Fin.ext (by
    have := (strictMono_sliceIndex b).injective (congrArg Fin.val h); simp [s0, s2] at this))
  have hk04 : k0n ≠ k4n := fun h ↦ hs04 (Fin.ext (by
    have := (strictMono_sliceIndex b).injective (congrArg Fin.val h); simp [s0, s4] at this))
  have hk24 : k2n ≠ k4n := fun h ↦ hs24 (Fin.ext (by
    have := (strictMono_sliceIndex b).injective (congrArg Fin.val h); simp [s2, s4] at this))
  have hA₀_col : ∀ (p : Fin n) (t : Fin (3 * K)),
      A₀ p (αA t) = if p = uA t then 1 else 0 := fun p t ↦ by
    simp [A₀, permColMatS1_apply, hφA t]
  have hM0_supp : ∀ p ∉ J0, ∀ c, M₀ s0 p c = 0 := fun p hp c ↦ by
    simp only [M₀, cpSliceMatrix_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 < K
    · have hA0 : A₀ p k = 0 := by
        rw [show k = αA ⟨k.1, by omega⟩ from Fin.ext rfl, hA₀_col]
        have hu : uA ⟨k.1, by omega⟩ = j0 ⟨k.1, hk⟩ := huA0 k.1 hk
        have hne : p ≠ uA ⟨k.1, by omega⟩ := fun heq ↦ by
          apply hp; rw [heq, hu]; exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
        simp [hne]
      simp [hA0]
    · simp [C₀, k0n, s0, hk]
  have hM2_supp : ∀ p ∉ J2, ∀ c, M₀ s2 p c = 0 := fun p hp c ↦ by
    simp only [M₀, cpSliceMatrix_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : K ≤ k.1 ∧ k.1 < 2 * K
    · have hA0 : A₀ p k = 0 := by
        rw [show k = αA ⟨k.1, by omega⟩ from Fin.ext rfl, hA₀_col]
        have hu : uA ⟨k.1, by omega⟩ = j2 ⟨k.1 - K, by omega⟩ := huA2 k.1 hk.1 hk.2
        have hne : p ≠ uA ⟨k.1, by omega⟩ := fun heq ↦ by
          apply hp; rw [heq, hu]; exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
        simp [hne]
      simp [hA0]
    · simp [C₀, k2n, s2, hk02.symm, hk]
  have hM4_supp : ∀ p ∉ J4, ∀ c, M₀ s4 p c = 0 := fun p hp c ↦ by
    simp only [M₀, cpSliceMatrix_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : 2 * K ≤ k.1 ∧ k.1 < 3 * K
    · have hA0 : A₀ p k = 0 := by
        rw [show k = αA ⟨k.1, by omega⟩ from Fin.ext rfl, hA₀_col]
        have hu : uA ⟨k.1, by omega⟩ = j4 ⟨k.1 - 2 * K, by omega⟩ := huA4 k.1 hk.1 hk.2
        have hne : p ≠ uA ⟨k.1, by omega⟩ := fun heq ↦ by
          apply hp; rw [heq, hu]; exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
        simp [hne]
      simp [hA0]
    · simp [C₀, k4n, s4, hk04.symm, hk24.symm, hk]
  have hM_other : ∀ i : Fin m, i ≠ s0 → i ≠ s2 → i ≠ s4 → M₀ i = 0 := fun i hi0 hi2 hi4 ↦ by
    ext p c; simp only [M₀, cpSliceMatrix_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne0 : (⟨sliceIndex b i.1, hi_lt i⟩ : Fin n) ≠ k0n := fun h ↦ hi0 (Fin.ext (by
      have := (strictMono_sliceIndex b).injective (congrArg Fin.val h); simpa [k0n, s0] using this))
    have hne2 : (⟨sliceIndex b i.1, hi_lt i⟩ : Fin n) ≠ k2n := fun h ↦ hi2 (Fin.ext (by
      have := (strictMono_sliceIndex b).injective (congrArg Fin.val h); simpa [k2n, s2] using this))
    have hne4 : (⟨sliceIndex b i.1, hi_lt i⟩ : Fin n) ≠ k4n := fun h ↦ hi4 (Fin.ext (by
      have := (strictMono_sliceIndex b).injective (congrArg Fin.val h); simpa [k4n, s4] using this))
    simp [C₀, hne0, hne2, hne4]
  have hM0_val : ∀ (t : Fin K) (c : Fin n),
      M₀ s0 (j0 t) c = B_star c ⟨t.1, by omega⟩ := fun t c ↦ by
    simp only [M₀, cpSliceMatrix_apply]
    rw [Finset.sum_eq_single (αA ⟨t.1, by omega⟩)]
    · have hu : uA ⟨t.1, by omega⟩ = j0 t := huA0 t.1 t.2
      have hA1 : A₀ (j0 t) (αA ⟨t.1, by omega⟩) = 1 := by
        rw [hA₀_col, hu, ite_eq_left rfl]
      have hC1 : C₀ k0n (αA ⟨t.1, by omega⟩) = 1 := by
        have hlt : (αA ⟨t.1, by omega⟩).1 < K := t.2
        simp only [C₀, Matrix.of_apply, ↓reduceIte, hlt]
      rw [hA1, hC1, one_mul, one_mul]; rfl
    · intro k _ hk
      by_cases hkK : k.1 < K
      · have hne : j0 t ≠ uA ⟨k.1, by omega⟩ := fun h ↦ by
          rw [huA0 k.1 hkK] at h
          have hj : t.1 = k.1 := congrArg Fin.val (j0.injective h)
          exact hk (Fin.ext (show k.1 = t.1 from hj.symm))
        rw [show k = αA ⟨k.1, by omega⟩ from Fin.ext rfl, hA₀_col, ite_eq_right hne,
          zero_mul, zero_mul]
      · simp [C₀, k0n, s0, hkK]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hM2_val : ∀ (t : Fin K) (c : Fin n), M₀ s2 (j2 t) c = B_star c ⟨K + t.1, by omega⟩ :=
    fun t c ↦ by
      simp only [M₀, cpSliceMatrix_apply]
      rw [Finset.sum_eq_single (αA ⟨K + t.1, by omega⟩)]
      · have h2 : K + t.1 < 2 * K := by have := t.2; omega
        have hu : uA ⟨K + t.1, by omega⟩ = j2 t :=
          (huA2 (K + t.1) (Nat.le_add_right _ _) h2).trans
            (congrArg j2 (Fin.ext (by simp)))
        have hA1 : A₀ (j2 t) (αA ⟨K + t.1, by omega⟩) = 1 := by
          rw [hA₀_col, hu, ite_eq_left rfl]
        have hC1 : C₀ k2n (αA ⟨K + t.1, by omega⟩) = 1 := by
          have hcond : K ≤ (αA ⟨K + t.1, by omega⟩).1 ∧ (αA ⟨K + t.1, by omega⟩).1 < 2 * K :=
            ⟨Nat.le_add_right _ _, h2⟩
          simp only [C₀, Matrix.of_apply, hk02.symm, ↓reduceIte, hcond, and_self]
        rw [hA1, hC1, one_mul, one_mul]; rfl
      · intro k _ hk
        by_cases hkK : K ≤ k.1 ∧ k.1 < 2 * K
        · have hne : j2 t ≠ uA ⟨k.1, by omega⟩ := fun h ↦ by
            rw [huA2 k.1 hkK.1 hkK.2] at h
            have hj : t.1 = k.1 - K := congrArg Fin.val (j2.injective h)
            exact hk (Fin.ext (show k.1 = K + t.1 by omega))
          rw [show k = αA ⟨k.1, by omega⟩ from Fin.ext rfl, hA₀_col, ite_eq_right hne,
            zero_mul, zero_mul]
        · simp [C₀, k2n, s2, hk02.symm, hkK]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hM4_val : ∀ (t : Fin K) (c : Fin n), M₀ s4 (j4 t) c = B_star c ⟨2 * K + t.1, by omega⟩ :=
    fun t c ↦ by
      simp only [M₀, cpSliceMatrix_apply]
      rw [Finset.sum_eq_single (αA ⟨2 * K + t.1, by omega⟩)]
      · have h3 : 2 * K + t.1 < 3 * K := by have := t.2; omega
        have hu : uA ⟨2 * K + t.1, by omega⟩ = j4 t :=
          (huA4 (2 * K + t.1) (Nat.le_add_right _ _) h3).trans
            (congrArg j4 (Fin.ext (by simp)))
        have hA1 : A₀ (j4 t) (αA ⟨2 * K + t.1, by omega⟩) = 1 := by
          rw [hA₀_col, hu, ite_eq_left rfl]
        have hC1 : C₀ k4n (αA ⟨2 * K + t.1, by omega⟩) = 1 := by
          have hcond : 2 * K ≤ (αA ⟨2 * K + t.1, by omega⟩).1 ∧
              (αA ⟨2 * K + t.1, by omega⟩).1 < 3 * K := ⟨Nat.le_add_right _ _, h3⟩
          simp only [C₀, Matrix.of_apply, hk04.symm, hk24.symm, ↓reduceIte, hcond, and_self]
        rw [hA1, hC1, one_mul, one_mul]; rfl
      · intro k _ hk
        by_cases hkK : 2 * K ≤ k.1 ∧ k.1 < 3 * K
        · have hne : j4 t ≠ uA ⟨k.1, by omega⟩ := fun h ↦ by
            rw [huA4 k.1 hkK.1 hkK.2] at h
            have hj : t.1 = k.1 - 2 * K := congrArg Fin.val (j4.injective h)
            exact hk (Fin.ext (show k.1 = 2 * K + t.1 by omega))
          rw [show k = αA ⟨k.1, by omega⟩ from Fin.ext rfl, hA₀_col, ite_eq_right hne,
            zero_mul, zero_mul]
        · simp [C₀, k4n, s4, hk04.symm, hk24.symm, hkK]
      · intro h; exact (h (Finset.mem_univ _)).elim
  intro x y hxy
  have hdiff : sylvesterMatrix b M₀ *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  let X := varVecToMatrices (x - y)
  have hX_mem : ∀ i : Fin m, X i ∈ unknownOuterRowsSubmodule n b (sliceIndex b i.1) :=
    fun i ↦ varVecToMatrices_mem (x - y) i
  have hX_sylv : ∀ (i j : Fin m) (p q : Fin n),
      (p, q) ∉ quadSuppSet n b (sliceIndex b i.1) (sliceIndex b j.1) →
      sylvesterPair (M₀ i) (M₀ j) (X i) (X j) p q = 0 :=
    sylvesterPair_eq_zero_of_mulVec_eq_zero M₀ hdiff
  have hj0_mem : ∀ t, j0 t ∈ J0 := fun t ↦ Finset.mem_map_of_mem _ (Finset.mem_univ t)
  have hj2_mem : ∀ t, j2 t ∈ J2 := fun t ↦ Finset.mem_map_of_mem _ (Finset.mem_univ t)
  have hj4_mem : ∀ t, j4 t ∈ J4 := fun t ↦ Finset.mem_map_of_mem _ (Finset.mem_univ t)
  have hKill_u : ∀ (u : Fin 3) {i : Fin m} {q : Fin n}
      (hqi : q ∉ intervalSet n (sliceIndex b i.1) (2 * b))
      (hdisj : Disjoint (match u with | 0 => J0 | 1 => J2 | 2 => J4)
        (intervalSet n (sliceIndex b i.1) (2 * b)))
      (hq_out : q ∉ nbr2 (match u with | 0 => J0 | 1 => J2 | 2 => J4) ∪
        intervalSet n (sliceIndex b (match u with | 0 => s0 | 1 => s2 | 2 => s4).1) (2 * b))
      (hMi_J : ∀ p ∈ (match u with | 0 => J0 | 1 => J2 | 2 => J4), ∀ c, M₀ i p c = 0)
      (hMi_q : ∀ c, M₀ i q c = 0), ∀ c, X i q c = 0 := by
    intro u i q hqi hdisj hq_out hMi_J hMi_q
    fin_cases u
    · exact kill_row_from_block (r := r) (K := K) hX_mem hX_sylv rfl (by dsimp [K]; omega)
        hj0_mem 0 (by dsimp [K]; omega) (fun S hS ↦ by simpa using hCondA 0 S hS)
        (fun t c' ↦ by simpa using hM0_val t c') hM0_supp
        (fun p hp hm ↦ by have := hJ0_b p hp; have := hIk0_b p hm; omega)
        (fun p hp ↦ Finset.disjoint_left.mp hdisj hp) hqi
        (fun hm ↦ hq_out (Finset.mem_union_right _ hm))
        (fun ⟨p, hp, hd⟩ ↦ hq_out (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hp, hd⟩⟩))) hMi_J hMi_q
    · exact kill_row_from_block (r := r) (K := K) hX_mem hX_sylv rfl (by dsimp [K]; omega)
        hj2_mem K (by dsimp [K]; omega) (fun S hS ↦ by simpa using hCondA 1 S hS)
        (fun t c' ↦ by simpa using hM2_val t c') hM2_supp
        (fun p hp hm ↦ by have := hJ2_b p hp; have := hIk2_b p hm; omega)
        (fun p hp ↦ Finset.disjoint_left.mp hdisj hp) hqi
        (fun hm ↦ hq_out (Finset.mem_union_right _ hm))
        (fun ⟨p, hp, hd⟩ ↦ hq_out (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hp, hd⟩⟩))) hMi_J hMi_q
    · exact kill_row_from_block (r := r) (K := K) hX_mem hX_sylv rfl (by dsimp [K]; omega)
        hj4_mem (2 * K) (by dsimp [K]; omega) (fun S hS ↦ by simpa using hCondA 2 S hS)
        (fun t c' ↦ by simpa using hM4_val t c') hM4_supp
        (fun p hp hm ↦ by have := hJ4_b p hp; have := hIk4_b p hm; omega)
        (fun p hp ↦ Finset.disjoint_left.mp hdisj hp) hqi
        (fun hm ↦ hq_out (Finset.mem_union_right _ hm))
        (fun ⟨p, hp, hd⟩ ↦ hq_out (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hp, hd⟩⟩))) hMi_J hMi_q
  have hN02_disj : ∀ q : Fin n,
      q ∉ nbr2 J0 ∪ intervalSet n (sliceIndex b s0.1) (2 * b) ∨
      q ∉ nbr2 J2 ∪ intervalSet n (sliceIndex b s2.1) (2 * b) := fun q ↦ by
    by_contra h; rw [not_or, not_not, not_not] at h
    rcases Finset.mem_union.mp h.1 with h1 | h1 <;> rcases Finset.mem_union.mp h.2 with h2 | h2
    · have := hN20_b q h1; have := hN22_b q h2; omega
    · have := hN20_b q h1; have := hIk2_b q h2; omega
    · have := hIk0_b q h1; have := hN22_b q h2; omega
    · have := hIk0_b q h1; have := hIk2_b q h2; omega
  have hN04_disj : ∀ q : Fin n,
      q ∉ nbr2 J0 ∪ intervalSet n (sliceIndex b s0.1) (2 * b) ∨
      q ∉ nbr2 J4 ∪ intervalSet n (sliceIndex b s4.1) (2 * b) := fun q ↦ by
    by_contra h; rw [not_or, not_not, not_not] at h
    rcases Finset.mem_union.mp h.1 with h1 | h1 <;> rcases Finset.mem_union.mp h.2 with h2 | h2
    · have := hN20_b q h1; have := hN24_b q h2; omega
    · have := hN20_b q h1; have := hIk4_b q h2; omega
    · have := hIk0_b q h1; have := hN24_b q h2; omega
    · have := hIk0_b q h1; have := hIk4_b q h2; omega
  have hN24_disj : ∀ q : Fin n,
      q ∉ nbr2 J2 ∪ intervalSet n (sliceIndex b s2.1) (2 * b) ∨
      q ∉ nbr2 J4 ∪ intervalSet n (sliceIndex b s4.1) (2 * b) := fun q ↦ by
    by_contra h; rw [not_or, not_not, not_not] at h
    rcases Finset.mem_union.mp h.1 with h1 | h1 <;> rcases Finset.mem_union.mp h.2 with h2 | h2
    · have := hN22_b q h1; have := hN24_b q h2; omega
    · have := hN22_b q h1; have := hIk4_b q h2; omega
    · have := hIk2_b q h1; have := hN24_b q h2; omega
    · have := hIk2_b q h1; have := hIk4_b q h2; omega
  have hJ0_Ik2_d : Disjoint J0 (intervalSet n (sliceIndex b s2.1) (2 * b)) :=
    Finset.disjoint_left.mpr fun p hp hm ↦ by
      have := hJ0_b p hp; have := hIk2_b p hm; omega
  have hJ0_Ik4_d : Disjoint J0 (intervalSet n (sliceIndex b s4.1) (2 * b)) :=
    Finset.disjoint_left.mpr fun p hp hm ↦ by
      have := hJ0_b p hp; have := hIk4_b p hm; omega
  have hJ2_Ik0_d : Disjoint J2 (intervalSet n (sliceIndex b s0.1) (2 * b)) :=
    Finset.disjoint_left.mpr fun p hp hm ↦ by
      have := hJ2_b p hp; have := hIk0_b p hm; omega
  have hJ2_Ik4_d : Disjoint J2 (intervalSet n (sliceIndex b s4.1) (2 * b)) :=
    Finset.disjoint_left.mpr fun p hp hm ↦ by
      have := hJ2_b p hp; have := hIk4_b p hm; omega
  have hJ4_Ik0_d : Disjoint J4 (intervalSet n (sliceIndex b s0.1) (2 * b)) :=
    Finset.disjoint_left.mpr fun p hp hm ↦ by
      have := hJ4_b p hp; have := hIk0_b p hm; omega
  have hJ4_Ik2_d : Disjoint J4 (intervalSet n (sliceIndex b s2.1) (2 * b)) :=
    Finset.disjoint_left.mpr fun p hp hm ↦ by
      have := hJ4_b p hp; have := hIk2_b p hm; omega
  have hM0_J2 : ∀ p ∈ J2, ∀ c, M₀ s0 p c = 0 := fun p hp ↦
    hM0_supp p fun h0 ↦ by have := hJ2_b p hp; have := hJ0_b p h0; omega
  have hM0_J4 : ∀ p ∈ J4, ∀ c, M₀ s0 p c = 0 := fun p hp ↦
    hM0_supp p fun h0 ↦ by have := hJ4_b p hp; have := hJ0_b p h0; omega
  have hM2_J0 : ∀ p ∈ J0, ∀ c, M₀ s2 p c = 0 := fun p hp ↦
    hM2_supp p fun h2 ↦ by have := hJ0_b p hp; have := hJ2_b p h2; omega
  have hM2_J4 : ∀ p ∈ J4, ∀ c, M₀ s2 p c = 0 := fun p hp ↦
    hM2_supp p fun h2 ↦ by have := hJ4_b p hp; have := hJ2_b p h2; omega
  have hM4_J0 : ∀ p ∈ J0, ∀ c, M₀ s4 p c = 0 := fun p hp ↦
    hM4_supp p fun h4 ↦ by have := hJ0_b p hp; have := hJ4_b p h4; omega
  have hM4_J2 : ∀ p ∈ J2, ∀ c, M₀ s4 p c = 0 := fun p hp ↦
    hM4_supp p fun h4 ↦ by have := hJ2_b p hp; have := hJ4_b p h4; omega
  have hX0_out : ∀ q ∉ J0, ∀ c, X s0 q c = 0 := fun q hq c ↦ by
    by_cases hqi : q ∈ intervalSet n (sliceIndex b s0.1) (2 * b)
    · exact (mem_unknownOuterRowsSubmodule_iff.mp (hX_mem s0)).2 q hqi c
    · rcases hN24_disj q with hq2 | hq4
      · exact hKill_u 1 hqi hJ2_Ik0_d hq2 hM0_J2 (hM0_supp q hq) c
      · exact hKill_u 2 hqi hJ4_Ik0_d hq4 hM0_J4 (hM0_supp q hq) c
  have hX2_out : ∀ q ∉ J2, ∀ c, X s2 q c = 0 := fun q hq c ↦ by
    by_cases hqi : q ∈ intervalSet n (sliceIndex b s2.1) (2 * b)
    · exact (mem_unknownOuterRowsSubmodule_iff.mp (hX_mem s2)).2 q hqi c
    · rcases hN04_disj q with hq0 | hq4
      · exact hKill_u 0 hqi hJ0_Ik2_d hq0 hM2_J0 (hM2_supp q hq) c
      · exact hKill_u 2 hqi hJ4_Ik2_d hq4 hM2_J4 (hM2_supp q hq) c
  have hX4_out : ∀ q ∉ J4, ∀ c, X s4 q c = 0 := fun q hq c ↦ by
    by_cases hqi : q ∈ intervalSet n (sliceIndex b s4.1) (2 * b)
    · exact (mem_unknownOuterRowsSubmodule_iff.mp (hX_mem s4)).2 q hqi c
    · rcases hN02_disj q with hq0 | hq2
      · exact hKill_u 0 hqi hJ0_Ik4_d hq0 hM4_J0 (hM4_supp q hq) c
      · exact hKill_u 1 hqi hJ2_Ik4_d hq2 hM4_J2 (hM4_supp q hq) c
  let S1 : Fin K → Finset (Fin n) := fun q ↦
    intervalSet n (j0 q).1 b ∪ intervalSet n (sliceIndex b s0.1) b
  let S2 : Fin K → Finset (Fin n) := fun q ↦
    intervalSet n (j2 q).1 b ∪ intervalSet n (sliceIndex b s2.1) b
  let S3 : Fin K → Finset (Fin n) := fun q ↦
    intervalSet n (j4 q).1 b ∪ intervalSet n (sliceIndex b s4.1) b
  have hS1_sub : ∀ q, S1 q ⊆ Bad0 ∧ (S1 q).card ≤ K := fun q ↦ ⟨fun c hc ↦ by
    rcases Finset.mem_union.mp hc with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨j0 q, hj0_mem q, mem_intervalSet_iff.mp h⟩⟩)
    · exact Finset.mem_union_right _ h,
    (Finset.card_union_le _ _).trans (by
      have := card_intervalSet_le n (j0 q).1 b; have := card_intervalSet_le n (sliceIndex b s0.1) b
      dsimp [K]; omega)⟩
  have hS2_sub : ∀ q, S2 q ⊆ Bad2 ∧ (S2 q).card ≤ K := fun q ↦ ⟨fun c hc ↦ by
    rcases Finset.mem_union.mp hc with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨j2 q, hj2_mem q, mem_intervalSet_iff.mp h⟩⟩)
    · exact Finset.mem_union_right _ h,
    (Finset.card_union_le _ _).trans (by
      have := card_intervalSet_le n (j2 q).1 b; have := card_intervalSet_le n (sliceIndex b s2.1) b
      dsimp [K]; omega)⟩
  have hS3_sub : ∀ q, S3 q ⊆ Bad4 ∧ (S3 q).card ≤ K := fun q ↦ ⟨fun c hc ↦ by
    rcases Finset.mem_union.mp hc with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨j4 q, hj4_mem q, mem_intervalSet_iff.mp h⟩⟩)
    · exact Finset.mem_union_right _ h,
    (Finset.card_union_le _ _).trans (by
      have := card_intervalSet_le n (j4 q).1 b; have := card_intervalSet_le n (sliceIndex b s4.1) b
      dsimp [K]; omega)⟩
  have hX0_supp : ∀ q c, c ∉ S1 q → X s0 (j0 q) c = 0 := fun q c hc ↦
    mem_unknownMatSubmodule_iff.mp (mem_unknownOuterRowsSubmodule_iff.mp (hX_mem s0)).1
      (j0 q) c fun hm ↦ hc (by
        rw [mem_unknownSliceSupport_iff] at hm
        rw [Finset.mem_union, mem_intervalSet_iff, mem_intervalSet_iff]
        rcases hm with h1 | h2 | h3
        · exact Or.inl (by rwa [natDist_comm])
        · exact False.elim (by
            dsimp only [s0] at h2
            have := hJ0_b (j0 q) (hj0_mem q)
            have := hIk0_b (j0 q) (mem_intervalSet_iff.mpr (by rw [natDist_le_iff] at h2 ⊢; omega))
            omega)
        · exact Or.inr h3)
  have hX2_supp : ∀ q c, c ∉ S2 q → X s2 (j2 q) c = 0 := fun q c hc ↦
    mem_unknownMatSubmodule_iff.mp (mem_unknownOuterRowsSubmodule_iff.mp (hX_mem s2)).1
      (j2 q) c fun hm ↦ hc (by
        rw [mem_unknownSliceSupport_iff] at hm
        rw [Finset.mem_union, mem_intervalSet_iff, mem_intervalSet_iff]
        rcases hm with h1 | h2 | h3
        · exact Or.inl (by rwa [natDist_comm])
        · exact False.elim (by
            dsimp only [s2] at h2
            have := hJ2_b (j2 q) (hj2_mem q)
            have := hIk2_b (j2 q) (mem_intervalSet_iff.mpr (by rw [natDist_le_iff] at h2 ⊢; omega))
            omega)
        · exact Or.inr h3)
  have hX4_supp : ∀ q c, c ∉ S3 q → X s4 (j4 q) c = 0 := fun q c hc ↦
    mem_unknownMatSubmodule_iff.mp (mem_unknownOuterRowsSubmodule_iff.mp (hX_mem s4)).1
      (j4 q) c fun hm ↦ hc (by
        rw [mem_unknownSliceSupport_iff] at hm
        rw [Finset.mem_union, mem_intervalSet_iff, mem_intervalSet_iff]
        rcases hm with h1 | h2 | h3
        · exact Or.inl (by rwa [natDist_comm])
        · exact False.elim (by
            dsimp only [s4] at h2
            have := hJ4_b (j4 q) (hj4_mem q)
            have := hIk4_b (j4 q) (mem_intervalSet_iff.mpr (by rw [natDist_le_iff] at h2 ⊢; omega))
            omega)
        · exact Or.inr h3)
  have heq01 : ∀ a q : Fin K,
      (∑ c : Fin n, B_star c ⟨K + a.1, by omega⟩ * X s0 (j0 q) c) +
      (∑ c : Fin n, B_star c ⟨q.1, by omega⟩ * X s2 (j2 a) c) = 0 := fun a q ↦ by
    have hquad : (j2 a, j0 q) ∉ quadSuppSet n b (sliceIndex b s0) (sliceIndex b s2) := fun hm ↦ by
      rw [mem_quadSuppSet_iff] at hm
      dsimp only [s0, s2] at hm
      have := hJ2_b (j2 a) (hj2_mem a); have := hJ0_b (j0 q) (hj0_mem q)
      rcases hm with h | h | h | h | h
      · rw [natDist_le_iff] at h; omega
      · have := hIk0_b _ (mem_intervalSet_iff.mpr h); omega
      · have := hIk0_b _ (mem_intervalSet_iff.mpr h); omega
      · have := hIk2_b _ (mem_intervalSet_iff.mpr h); omega
      · have := hIk2_b _ (mem_intervalSet_iff.mpr h); omega
    have hj2n0 : j2 a ∉ J0 := fun h ↦ by
      have := hJ2_b (j2 a) (hj2_mem a); have := hJ0_b (j2 a) h; omega
    have hj0n2 : j0 q ∉ J2 := fun h ↦ by
      have := hJ0_b (j0 q) (hj0_mem q); have := hJ2_b (j0 q) h; omega
    have hs := hX_sylv s0 s2 (j2 a) (j0 q) hquad
    simp only [sylvesterPair_apply] at hs
    have hsum : (∑ c : Fin n, (X s0 (j2 a) c * M₀ s2 (j0 q) c - M₀ s2 (j2 a) c * X s0 (j0 q) c +
        M₀ s0 (j2 a) c * X s2 (j0 q) c - X s2 (j2 a) c * M₀ s0 (j0 q) c)) =
        -((∑ c : Fin n, B_star c ⟨K + a.1, by omega⟩ * X s0 (j0 q) c) +
          (∑ c : Fin n, B_star c ⟨q.1, by omega⟩ * X s2 (j2 a) c)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hX0_out (j2 a) hj2n0 c, hX2_out (j0 q) hj0n2 c, hM0_supp (j2 a) hj2n0 c,
        hM2_supp (j0 q) hj0n2 c, hM2_val a c, hM0_val q c]; ring
    rwa [hsum, neg_eq_zero] at hs
  have heq02 : ∀ a q : Fin K,
      (∑ c : Fin n, B_star c ⟨2 * K + a.1, by omega⟩ * X s0 (j0 q) c) +
      (∑ c : Fin n, B_star c ⟨q.1, by omega⟩ * X s4 (j4 a) c) = 0 := fun a q ↦ by
    have hquad : (j4 a, j0 q) ∉ quadSuppSet n b (sliceIndex b s0) (sliceIndex b s4) := fun hm ↦ by
      rw [mem_quadSuppSet_iff] at hm
      dsimp only [s0, s4] at hm
      have := hJ4_b (j4 a) (hj4_mem a); have := hJ0_b (j0 q) (hj0_mem q)
      rcases hm with h | h | h | h | h
      · rw [natDist_le_iff] at h; omega
      · have := hIk0_b _ (mem_intervalSet_iff.mpr h); omega
      · have := hIk0_b _ (mem_intervalSet_iff.mpr h); omega
      · have := hIk4_b _ (mem_intervalSet_iff.mpr h); omega
      · have := hIk4_b _ (mem_intervalSet_iff.mpr h); omega
    have hj4n0 : j4 a ∉ J0 := fun h ↦ by
      have := hJ4_b (j4 a) (hj4_mem a); have := hJ0_b (j4 a) h; omega
    have hj0n4 : j0 q ∉ J4 := fun h ↦ by
      have := hJ0_b (j0 q) (hj0_mem q); have := hJ4_b (j0 q) h; omega
    have hs := hX_sylv s0 s4 (j4 a) (j0 q) hquad
    simp only [sylvesterPair_apply] at hs
    have hsum : (∑ c : Fin n, (X s0 (j4 a) c * M₀ s4 (j0 q) c - M₀ s4 (j4 a) c * X s0 (j0 q) c +
        M₀ s0 (j4 a) c * X s4 (j0 q) c - X s4 (j4 a) c * M₀ s0 (j0 q) c)) =
        -((∑ c : Fin n, B_star c ⟨2 * K + a.1, by omega⟩ * X s0 (j0 q) c) +
          (∑ c : Fin n, B_star c ⟨q.1, by omega⟩ * X s4 (j4 a) c)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hX0_out (j4 a) hj4n0 c, hX4_out (j0 q) hj0n4 c, hM0_supp (j4 a) hj4n0 c,
        hM4_supp (j0 q) hj0n4 c, hM4_val a c, hM0_val q c]; ring
    rwa [hsum, neg_eq_zero] at hs
  have heq12 : ∀ a q : Fin K,
      (∑ c : Fin n, B_star c ⟨2 * K + a.1, by omega⟩ * X s2 (j2 q) c) +
      (∑ c : Fin n, B_star c ⟨K + q.1, by omega⟩ * X s4 (j4 a) c) = 0 := fun a q ↦ by
    have hquad : (j4 a, j2 q) ∉ quadSuppSet n b (sliceIndex b s2) (sliceIndex b s4) := fun hm ↦ by
      rw [mem_quadSuppSet_iff] at hm
      dsimp only [s2, s4] at hm
      have := hJ4_b (j4 a) (hj4_mem a); have := hJ2_b (j2 q) (hj2_mem q)
      rcases hm with h | h | h | h | h
      · rw [natDist_le_iff] at h; omega
      · have := hIk2_b _ (mem_intervalSet_iff.mpr h); omega
      · have := hIk2_b _ (mem_intervalSet_iff.mpr h); omega
      · have := hIk4_b _ (mem_intervalSet_iff.mpr h); omega
      · have := hIk4_b _ (mem_intervalSet_iff.mpr h); omega
    have hj4n2 : j4 a ∉ J2 := fun h ↦ by
      have := hJ4_b (j4 a) (hj4_mem a); have := hJ2_b (j4 a) h; omega
    have hj2n4 : j2 q ∉ J4 := fun h ↦ by
      have := hJ2_b (j2 q) (hj2_mem q); have := hJ4_b (j2 q) h; omega
    have hs := hX_sylv s2 s4 (j4 a) (j2 q) hquad
    simp only [sylvesterPair_apply] at hs
    have hsum : (∑ c : Fin n, (X s2 (j4 a) c * M₀ s4 (j2 q) c - M₀ s4 (j4 a) c * X s2 (j2 q) c +
        M₀ s2 (j4 a) c * X s4 (j2 q) c - X s4 (j4 a) c * M₀ s2 (j2 q) c)) =
        -((∑ c : Fin n, B_star c ⟨2 * K + a.1, by omega⟩ * X s2 (j2 q) c) +
          (∑ c : Fin n, B_star c ⟨K + q.1, by omega⟩ * X s4 (j4 a) c)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hX2_out (j4 a) hj4n2 c, hX4_out (j2 q) hj2n4 c, hM2_supp (j4 a) hj4n2 c,
        hM4_supp (j2 q) hj2n4 c, hM4_val a c, hM2_val q c]; ring
    rwa [hsum, neg_eq_zero] at hs
  obtain ⟨hx0_z, hx2_z, hx4_z⟩ := hCondB S1 S2 S3 hS1_sub hS2_sub hS3_sub
    (fun q c ↦ X s0 (j0 q) c) (fun q c ↦ X s2 (j2 q) c) (fun q c ↦ X s4 (j4 q) c)
    hX0_supp hX2_supp hX4_supp heq01 heq02 heq12
  have hX0_zero : X s0 = 0 := by
    ext q c
    by_cases hq : q ∈ J0
    · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hq; exact congrFun (congrFun hx0_z t) c
    · exact hX0_out q hq c
  have hX2_zero : X s2 = 0 := by
    ext q c
    by_cases hq : q ∈ J2
    · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hq; exact congrFun (congrFun hx2_z t) c
    · exact hX2_out q hq c
  have hX4_zero : X s4 = 0 := by
    ext q c
    by_cases hq : q ∈ J4
    · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hq; exact congrFun (congrFun hx4_z t) c
    · exact hX4_out q hq c
  have hX_all_zero : X = 0 := by
    ext i q c
    by_cases hi0 : i = s0
    · subst hi0; simp [hX0_zero]
    · by_cases hi2 : i = s2
      · subst hi2; simp [hX2_zero]
      · by_cases hi4 : i = s4
        · subst hi4; simp [hX4_zero]
        · have hMi0 : M₀ i = 0 := hM_other i hi0 hi2 hi4
          by_cases hqi : q ∈ intervalSet n (sliceIndex b i.1) (2 * b)
          · exact (mem_unknownOuterRowsSubmodule_iff.mp (hX_mem i)).2 q hqi c
          · by_cases hJ0i : Disjoint J0 (intervalSet n (sliceIndex b i.1) (2 * b))
            · by_cases hJ2i : Disjoint J2 (intervalSet n (sliceIndex b i.1) (2 * b))
              · rcases hN02_disj q with hq0 | hq2
                · exact hKill_u 0 hqi hJ0i hq0 (fun _ _ _ ↦ by simp [hMi0])
                    (fun _ ↦ by simp [hMi0]) c
                · exact hKill_u 1 hqi hJ2i hq2 (fun _ _ _ ↦ by simp [hMi0])
                    (fun _ ↦ by simp [hMi0]) c
              · rw [Finset.not_disjoint_iff] at hJ2i
                obtain ⟨p₂, hp₂J, hp₂I⟩ := hJ2i
                have hp₂_b := hJ2_b p₂ hp₂J
                rw [mem_intervalSet_iff, natDist_le_iff] at hp₂I
                have hJ4i : Disjoint J4 (intervalSet n (sliceIndex b i.1) (2 * b)) :=
                  Finset.disjoint_left.mpr fun p hp hm ↦ by
                    have := hJ4_b p hp; rw [mem_intervalSet_iff, natDist_le_iff] at hm; omega
                rcases hN04_disj q with hq0 | hq4
                · exact hKill_u 0 hqi hJ0i hq0 (fun _ _ _ ↦ by simp [hMi0])
                    (fun _ ↦ by simp [hMi0]) c
                · exact hKill_u 2 hqi hJ4i hq4 (fun _ _ _ ↦ by simp [hMi0])
                    (fun _ ↦ by simp [hMi0]) c
            · rw [Finset.not_disjoint_iff] at hJ0i
              obtain ⟨p₀, hp₀J, hp₀I⟩ := hJ0i
              have hp₀_b := hJ0_b p₀ hp₀J
              rw [mem_intervalSet_iff, natDist_le_iff] at hp₀I
              have hJ2i : Disjoint J2 (intervalSet n (sliceIndex b i.1) (2 * b)) :=
                Finset.disjoint_left.mpr fun p hp hm ↦ by
                  have := hJ2_b p hp; rw [mem_intervalSet_iff, natDist_le_iff] at hm; omega
              have hJ4i : Disjoint J4 (intervalSet n (sliceIndex b i.1) (2 * b)) :=
                Finset.disjoint_left.mpr fun p hp hm ↦ by
                  have := hJ4_b p hp; rw [mem_intervalSet_iff, natDist_le_iff] at hm; omega
              rcases hN24_disj q with hq2 | hq4
              · exact hKill_u 1 hqi hJ2i hq2 (fun _ _ _ ↦ by simp [hMi0])
                  (fun _ ↦ by simp [hMi0]) c
              · exact hKill_u 2 hqi hJ4i hq4 (fun _ _ _ ↦ by simp [hMi0])
                  (fun _ ↦ by simp [hMi0]) c
  rw [← sub_eq_zero, ← matricesToVarVec_varVecToMatrices (x - y)]
  ext v; simp [X, hX_all_zero]

private noncomputable def sylvesterPolyMat {n r b m : ℕ}
    (hi_lt : ∀ i : Fin m, sliceIndex b i.1 < n) :
    Matrix (SylvesterEqIdx n b m) (SylvesterVarIdx n b m) (MvPolynomial (FactorVar n r) ℝ) :=
  Matrix.of fun e v ↦
    let i := e.1.1
    let j := e.1.2.1
    let p := e.1.2.2.1
    let q := e.1.2.2.2
    let iv := v.1.1
    let rv := v.1.2.1
    let c := v.1.2.2
    let kj : Fin n := ⟨sliceIndex b j.1, hi_lt j⟩
    let ki : Fin n := ⟨sliceIndex b i.1, hi_lt i⟩
    (if iv = i then
      (if rv = p then cpSlicePolyS1 kj q c else 0) -
      (if rv = q then cpSlicePolyS1 kj p c else 0) else 0) +
    (if iv = j then
      (if rv = q then cpSlicePolyS1 ki p c else 0) -
      (if rv = p then cpSlicePolyS1 ki q c else 0) else 0)

private lemma sylvesterPolyMat_map_eval {n r b m : ℕ}
    (hi_lt : ∀ i : Fin m, sliceIndex b i.1 < n) (x : FactorTriple n r) :
    (sylvesterPolyMat hi_lt).map (fun q ↦ evalFactorPoly q x) =
      sylvesterMatrix b (fun i ↦ cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b i.1, hi_lt i⟩) := by
  ext e v
  simp only [Matrix.map_apply, sylvesterPolyMat, Matrix.of_apply, sylvesterMatrix_apply]
  rw [evalFactorPoly_def, map_add]
  simp only [apply_ite (MvPolynomial.eval _), map_sub, map_zero]
  simp only [← evalFactorPoly_def, evalFactorPoly_cpSlicePolyS1]

/-- Lemma `\ref{lemma:count}` Part 1 (`draft.tex`, lines 409–425): for `m ≥ 5`, slice bounds
`∀ i : Fin m, sliceIndex b i.1 < n`, `n ≥ 8 * (4 * b + 2)`, and `3 * (4 * b + 2) ≤ r ≤ n`, the
Step 1 coupled Sylvester matrix `sylvesterMatrix b M` generically has full column rank
(injective `mulVec`) on `StiefelFactorSet n r`. -/
theorem isGenericOnStiefel_sylvesterMatrix_injective {n r b m : ℕ} (hm : 5 ≤ m)
    (hi_lt : ∀ i : Fin m, sliceIndex b i.1 < n)
    (hn : 8 * (4 * b + 2) ≤ n) (hr1 : 3 * (4 * b + 2) ≤ r) (hr2 : r ≤ n) :
    IsGenericOnStiefel n r fun x ↦
      Function.Injective
        (sylvesterMatrix b fun i : Fin m ↦
          cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b i.1, hi_lt i⟩).mulVec := by
  classical
  obtain ⟨A₀, B₀, C₀, hON₀, hinj₀⟩ := exists_witness_step1 hm hi_lt hn hr1 hr2
  obtain ⟨e, he_inj, he_det⟩ := (mulVec_injective_iff_exists_submatrix_det_ne_zero _).mp hinj₀
  let eV := Fintype.equivFin (SylvesterVarIdx n b m)
  let detPoly : MvPolynomial (FactorVar n r) ℝ :=
    (Matrix.reindex eV eV ((sylvesterPolyMat hi_lt).submatrix e id)).det
  have hP_eval : ∀ x : FactorTriple n r,
      evalFactorPoly detPoly x =
        ((sylvesterMatrix b fun i : Fin m ↦
          cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b i.1, hi_lt i⟩).submatrix e id).det := by
    intro x
    dsimp only [detPoly]
    rw [← evalFactorPoly_matrix_det]
    have hmap : (Matrix.reindex eV eV ((sylvesterPolyMat hi_lt).submatrix e id)).map
          (fun q ↦ evalFactorPoly q x) =
        Matrix.reindex eV eV ((sylvesterMatrix b fun i : Fin m ↦
          cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b i.1, hi_lt i⟩).submatrix e id) := by
      ext a b'
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, id_eq]
      exact congrArg (fun M : Matrix (SylvesterEqIdx n b m) (SylvesterVarIdx n b m) ℝ ↦
        M (e (eV.symm a)) (eV.symm b')) (sylvesterPolyMat_map_eval hi_lt x)
    rw [hmap, Matrix.det_reindex_self]
  have hflip : ∀ fA fB : Bool, ∃ C₁ : Matrix (Fin n) (Fin r) ℝ,
      evalFactorPoly detPoly
        (if fA then colFlip0 A₀ else A₀, if fB then colFlip0 B₀ else B₀, C₁) ≠ 0 := by
    intro fA fB
    refine ⟨flipCol0CS1 fA fB C₀, ?_⟩
    rw [hP_eval]
    have hM_eq : (fun i : Fin m ↦ cpSliceMatrix (if fA then colFlip0 A₀ else A₀)
          (if fB then colFlip0 B₀ else B₀) (flipCol0CS1 fA fB C₀) ⟨sliceIndex b i.1, hi_lt i⟩) =
        fun i : Fin m ↦ cpSliceMatrix A₀ B₀ C₀ ⟨sliceIndex b i.1, hi_lt i⟩ := by
      funext i; exact cpSliceMatrix_flipCol0S1 fA fB A₀ B₀ C₀ _
    rwa [hM_eq]
  refine (isGenericOnStiefel_evalFactorPoly_ne_zero_of_flip hr2 hON₀ hflip).mono fun x _ hx ↦ ?_
  rw [hP_eval] at hx
  exact (mulVec_injective_iff_exists_submatrix_det_ne_zero _).mpr ⟨e, he_inj, hx⟩

/-- Uniqueness consequence of Lemma `\ref{lemma:count}` Part 1: on corrupted slices
`M i = cpSliceMatrix A B C k_i + X i` with `X i ∈ unknownMatSubmodule n b k_i`, generically on
`StiefelFactorSet n r` any `Y` in `unknownOuterRowsSubmodule` satisfying `\eqref{eq:sylvester}`
coincides with `fun i ↦ outerRowsPart n (sliceIndex b i) b (X i)`. -/
theorem sylvesterEqsHold_unique_outerRows {n r b m : ℕ} (hm : 5 ≤ m)
    (hi_lt : ∀ i : Fin m, sliceIndex b i.1 < n)
    (hn : 8 * (4 * b + 2) ≤ n) (hr1 : 3 * (4 * b + 2) ≤ r) (hr2 : r ≤ n) :
    IsGenericOnStiefel n r fun x ↦
      ∀ X Y M : Fin m → Matrix (Fin n) (Fin n) ℝ,
        (∀ i : Fin m, X i ∈ unknownMatSubmodule n b (sliceIndex b i.1)) →
        (∀ i : Fin m, Y i ∈ unknownOuterRowsSubmodule n b (sliceIndex b i.1)) →
        (∀ i : Fin m, M i = cpSliceMatrix x.1 x.2.1 x.2.2 ⟨sliceIndex b i.1, hi_lt i⟩ + X i) →
        sylvesterEqsHold b M Y →
        Y = fun i ↦ outerRowsPart n (sliceIndex b i.1) b (X i) := by
  refine (isGenericOnStiefel_sylvesterMatrix_injective hm hi_lt hn hr1 hr2).mono ?_
  rintro ⟨A, B, C⟩ hON hinj X Y M hX hY hM hEqs
  have hM_eq : sylvesterMatrix b M =
      sylvesterMatrix b (fun i : Fin m ↦ cpSliceMatrix A B C ⟨sliceIndex b i.1, hi_lt i⟩) :=
    sylvesterMatrix_add_unknownMatSubmodule hX hM
  have hinjM : Function.Injective (sylvesterMatrix b M).mulVec := by rwa [hM_eq]
  have hcons := (sylvesterEqsHold_of_corrupted hON.right hi_lt hX hM).2
  have hY_eq := varVecToMatrices_matricesToVarVec hY
  have hY_mul : sylvesterMatrix b M *ᵥ matricesToVarVec b Y = sylvesterRhsVec b M := by
    rw [← sylvesterEqsHold_iff_matrix_mulVec, hY_eq]; exact hEqs
  have hvec := hinjM (hY_mul.trans hcons.symm)
  rw [← hY_eq, hvec, varVecToMatrices_matricesToVarVec]
  exact fun i ↦ outerRowsPart_mem_unknownOuterRowsSubmodule (hX i)

end Step1CountProof

end Papers.arxiv_2102_09661
