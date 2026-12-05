module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl,
   "Sign-restricted matrices of 0's, 1's, and −1's", arXiv:2101.04150 (arXiv:2101.04150v1),
   https://arxiv.org/abs/2101.04150, DOI: https://doi.org/10.1016/j.laa.2021.01.001. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04150.Defs

/-!
# Subset Multichains, Corner-Sum Isomorphism, and Bundled Bruhat Posets

Combinatorial and order-theoretic foundations for Section 4 (``) of Brualdi and
Dahl (2021, `arXiv:2101.04150v1`):

1. **Subset multichains and `{0, 1}`-SRM bijection**: multichains
   $\emptyset = X_0 \subseteq X_1 \subseteq \cdots \subseteq X_m$ of length $m$ in the subset
   lattice of `Fin n` (`SetMultichain m n`), their explicit bijection with $m \times n$
   nonnegative sign-restricted matrices (`nonnegSignRestrictedEquivMultichain`), line-sum,
   subpermutation, and saturated-chain (permutation) characterizations, extreme cases ($O_{m,n}$ and
   $\Upsilon_{m,n}$), and the concrete $4 \times 6$ multichain benchmark example.
2. **Corner-sum linear isomorphism and Bruhat partial order**: the corner-sum matrix
   $\Sigma(A)_{i,j} = \sum_{p \le i} \sum_{q \le j} A_{p,q}$ (`cornerSum`), its explicit
   inclusion-exclusion inverse (`cornerSumInv`), the bundled $R$-linear automorphism
   `cornerSumLinearEquiv`, adjacent-difference and four-block recurrence identities, the
   entrywise reverse corner-sum Bruhat partial order (`BruhatLE`), and corner-sum bounds and
   monotonicity for sign-restricted matrices.
3. **Bundled Bruhat posets and subposet embeddings**: the finite bounded Bruhat posets
   `SignRestrictedMatrix m n` ($\mathcal{S}_{m,n}$) and
   `NonnegSignRestrictedMatrix m n` ($\mathcal{S}^+_{m,n}$) with top $O_{m,n}$ and bottom
   $\Upsilon_{m,n}$ (`upsilonSRM`, `sum_cornerSum_upsilonSRM`), together with the
   bundled Bruhat subposets `SubpermutationMatrix m n` ($\mathcal{P}^*_{m,n}$) and
   `IntPermutationMatrix n` ($\mathcal{P}_n$) and their canonical `OrderEmbedding`s.

## Main declarations

* Subset multichains and bijection: `SetMultichain`,
  `nonnegSignRestrictedEquivMultichain`,
  `colSum_eq_one_iff_mem_multichain_last`,
  `forall_colSum_eq_one_iff_multichain_last_eq_univ`,
  `rowSum_nonnegSignRestrictedEquivMultichain_symm`,
  `isSubpermutationMatrix_iff_multichain_card_sdiff_le_one`,
  `isPermutationMatrix_int_iff`,
  `isPermutationMatrix_iff_multichain_card_eq`,
  `nonnegSignRestrictedEquivMultichain_zero`,
  `nonnegSignRestrictedEquivMultichain_upsilonMatrix`,
  `exMultichainMatrix46`, `exMultichain46`,
  `nonnegSignRestrictedEquivMultichain_exMultichainMatrix46`.
* Corner-sum linear isomorphism and Bruhat order: `cornerSum`, `cornerSumInv`,
  `cornerSumInv_cornerSum`, `cornerSum_cornerSumInv`, `cornerSumLinearEquiv`,
  `partialRowSum_eq_cornerSum_sub`, `partialColSum_eq_cornerSum_sub`,
  `partialRowSum_cornerSumInv`, `partialColSum_cornerSumInv`,
  `cornerSum_succ_row`, `cornerSum_succ_col`, `cornerSum_succ_succ`,
  `BruhatLE`, `BruhatLE.refl`, `BruhatLE.trans`, `BruhatLE.antisymm`,
  `IsSignRestricted.cornerSum_nonneg`, `IsSignRestricted.cornerSum_le`,
  `IsSignRestricted.monotone_cornerSum_col`,
  `IsSignRestricted.monotone_cornerSum_row`,
  `isSignRestricted_cornerSumInv_iff`, `cornerSum_upsilonMatrix_of_pos`.
* Bundled Bruhat posets and subposet embeddings: `SignRestrictedMatrix`,
  `NonnegSignRestrictedMatrix`,
  `NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding`,
  `SubpermutationMatrix`,
  `SubpermutationMatrix.toNonnegSignRestrictedOrderEmbedding`,
  `SubpermutationMatrix.toSignRestrictedOrderEmbedding`,
  `IntPermutationMatrix`,
  `IntPermutationMatrix.toSubpermutationOrderEmbedding`,
  `IntPermutationMatrix.toNonnegSignRestrictedOrderEmbedding`,
  `IntPermutationMatrix.toSignRestrictedOrderEmbedding`,
  `upsilonSRM`, `sum_cornerSum_upsilonSRM`,
  `not_isPermutationMatrix_zero`, `not_isSubpermutationMatrix_upsilonMatrix`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04150v1`), Section 4
(``):
* Lines 605--640 (multichains $\mathcal{C}_{m,n}$ in $(\mathcal{Q}_n, \subseteq)$, bijection with
  $\mathcal{S}^+_{m,n}$, extreme cases, subpermutation/permutation specializations, and the
  $4 \times 6$ multichain example): `SetMultichain`,
  `nonnegSignRestrictedEquivMultichain`,
  `colSum_eq_one_iff_mem_multichain_last`,
  `isSubpermutationMatrix_iff_multichain_card_sdiff_le_one`,
  `isPermutationMatrix_iff_multichain_card_eq`,
  `nonnegSignRestrictedEquivMultichain_zero`,
  `nonnegSignRestrictedEquivMultichain_upsilonMatrix`,
  `exMultichainMatrix46`, `exMultichain46`,
  `nonnegSignRestrictedEquivMultichain_exMultichainMatrix46`.
* Lines 644--659 (sum-matrix $\Sigma(A)$, linear isomorphism $A \mapsto \Sigma(A)$, Bruhat partial
  order $\le_B$, and extension to $\mathcal{S}^+_{m,n}$ and $\mathcal{S}_{m,n}$):
  `cornerSum`, `cornerSumInv`, `cornerSumLinearEquiv`, `BruhatLE`,
  `SignRestrictedMatrix`, `NonnegSignRestrictedMatrix`,
  `NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding`.
* Lines 754--760 (Bruhat subposet embeddings of $\mathcal{P}_n$ and $\mathcal{P}^*_{m,n}$, top
  element $O_{m,n}$ and bottom element $\Upsilon_{m,n}$ of $(\mathcal{S}^+_{m,n}, \le_B)$ and
  $(\mathcal{S}_{m,n}, \le_B)$, and sum of entries of $\Sigma(\Upsilon_{m,n})$):
  `SubpermutationMatrix`, `IntPermutationMatrix`,
  `SubpermutationMatrix.toNonnegSignRestrictedOrderEmbedding`,
  `SubpermutationMatrix.toSignRestrictedOrderEmbedding`,
  `IntPermutationMatrix.toSignRestrictedOrderEmbedding`,
  `SignRestrictedMatrix.instBoundedOrder`,
  `NonnegSignRestrictedMatrix.instBoundedOrder`,
  `upsilonSRM`, `sum_cornerSum_upsilonSRM`.

## Formalization Notes

* Line 756 of `main.tex` states that "the maximal element of both $(\mathcal{P}_n, \le_B)$ and
  $(\mathcal{P}^*_{m,n}, \le_B)$ is $O_{m,n}$, and the minimal element is the $m \times n$ matrix
  $\Upsilon_{m,n}$ with all $1$'s in row $1$ and $0$'s elsewhere." This is a prose slip for
  $(\mathcal{S}^+_{m,n}, \le_B)$ and $(\mathcal{S}_{m,n}, \le_B)$: for $n \ge 1$ one has
  $O_{n,n} \notin \mathcal{P}_n$ (`not_isPermutationMatrix_zero`), while for $m \ge 1$ and
  $n \ge 2$ one has $\Upsilon_{m,n} \notin \mathcal{P}^*_{m,n}$
  (`not_isSubpermutationMatrix_upsilonMatrix`, since row $0$ has sum $n \ge 2$). Note that
  $O_{m,n} \in \mathcal{P}^*_{m,n}$ is indeed the top element of $(\mathcal{P}^*_{m,n}, \le_B)$
  (`SubpermutationMatrix.instOrderTop`), whereas $O_{m,n}$ and $\Upsilon_{m,n}$ form the top
  and bottom elements of both $(\mathcal{S}^+_{m,n}, \le_B)$ and $(\mathcal{S}_{m,n}, \le_B)$.
-/

@[expose] public section

namespace Papers.arxiv_2101_04150

open Finset Matrix

/-! ### 1. Subset multichains and bijection with nonnegative sign-restricted matrices -/

section Multichains

private lemma sum_eq_one_iff_existsUnique_eq_one {γ : Type*} [Fintype γ] {v : γ → ℤ}
    (hv : ∀ x, v x = 0 ∨ v x = 1) : ∑ x, v x = 1 ↔ ∃! x, v x = 1 := by
  classical
  have hnn : ∀ x, 0 ≤ v x := fun x ↦ by rcases hv x with h | h <;> omega
  refine ⟨fun hsum ↦ ?_, fun ⟨x₀, hx₀, huniq⟩ ↦ ?_⟩
  · have hex : ∃ x, v x = 1 := by
      by_contra! hall
      have hall0 : ∀ x, v x = 0 := fun x ↦ (hv x).resolve_right (hall x)
      simp only [hall0, sum_const_zero] at hsum; omega
    obtain ⟨x₀, hx₀⟩ := hex
    refine ⟨x₀, hx₀, fun y hy ↦ ?_⟩
    by_contra hne
    have h2 : (2 : ℤ) ≤ ∑ x, v x :=
      calc (2 : ℤ) = ∑ x ∈ ({y, x₀} : Finset γ), v x := by rw [sum_pair hne, hy, hx₀]; norm_num
        _ ≤ ∑ x, v x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ hnn x
    omega
  · rw [sum_eq_single x₀]
    · exact hx₀
    · exact fun x _ hne ↦ (hv x).resolve_right fun hx1 ↦ hne (huniq x hx1)
    · simp

/-- Over `ℤ` on finite index types, a square matrix is a permutation matrix if and only if it is
`{0, 1}`-valued and every row sum and column sum equals `1`. -/
theorem isPermutationMatrix_int_iff {α : Type*} [Fintype α] [DecidableEq α] {A : Matrix α α ℤ} :
    A.IsPermutationMatrix ↔
      A.IsZeroOneValued ∧ (∀ i, A.rowSum i = 1) ∧ ∀ j, A.colSum j = 1 := by
  rw [isPermutationMatrix_iff_isZeroOneValued_and_existsUnique]
  refine and_congr_right fun h01 ↦ ?_
  have h01' := isZeroOneValued_iff.mp h01
  simp only [rowSum_apply, colSum_apply]
  exact and_congr
    (forall_congr' fun i ↦ (sum_eq_one_iff_existsUnique_eq_one (h01' i)).symm)
    (forall_congr' fun j ↦ (sum_eq_one_iff_existsUnique_eq_one (fun i ↦ h01' i j)).symm)

/-- Computable decidability of `IsSubpermutationMatrix` on `Fin m × Fin n` integer matrices.
-/
instance instDecidableIsSubpermutationMatrixInt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    Decidable (IsSubpermutationMatrix A) :=
  have : ∀ i : Fin m, Decidable (∀ j : Fin n, A i j = 0 ∨ A i j = 1) := fun _ ↦ inferInstance
  have : Decidable A.IsZeroOneValued :=
    decidable_of_iff (∀ i j, A i j = 0 ∨ A i j = 1) isZeroOneValued_iff.symm
  decidable_of_iff (A.IsZeroOneValued ∧ (∀ i, A.rowSum i ≤ 1) ∧ ∀ j, A.colSum j ≤ 1)
    isSubpermutationMatrix_int_iff.symm

/-- Computable decidability of `Matrix.IsPermutationMatrix` on `Fin n × Fin n` integer matrices. -/
scoped instance instDecidableIsPermutationMatrixInt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Decidable A.IsPermutationMatrix :=
  have : ∀ i : Fin n, Decidable (∀ j : Fin n, A i j = 0 ∨ A i j = 1) := fun _ ↦ inferInstance
  have : Decidable A.IsZeroOneValued :=
    decidable_of_iff (∀ i j, A i j = 0 ∨ A i j = 1) isZeroOneValued_iff.symm
  decidable_of_iff (A.IsZeroOneValued ∧ (∀ i, A.rowSum i = 1) ∧ ∀ j, A.colSum j = 1)
    isPermutationMatrix_int_iff.symm

/-- The carrier `𝒞_{m,n}` of multichains `∅ = X_0 ⊆ X_1 ⊆ ⋯ ⊆ X_m` of length `m` in the subset
lattice of `Fin n`. -/
abbrev SetMultichain (m n : ℕ) : Type :=
  {X : Fin (m + 1) → Finset (Fin n) // X 0 = ∅ ∧ Monotone X}

private lemma sum_indicator_multichain {m n : ℕ} (X : SetMultichain m n) (j : Fin n) :
    ∀ t (ht : t ≤ m),
      (∑ i : Fin m with i.1 < t,
        if j ∈ X.1 i.succ \ X.1 i.castSucc then (1 : ℤ) else 0) =
        if j ∈ X.1 ⟨t, Nat.lt_succ_of_le ht⟩ then 1 else 0
  | 0, _ => by
    have hemp : univ.filter (fun i : Fin m ↦ i.1 < 0) = ∅ := by ext i; simp
    have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
    rw [hemp, sum_empty, h0, X.2.1]; simp
  | t + 1, ht => by
    have htm : t < m := Nat.lt_of_succ_le ht
    let i₀ : Fin m := ⟨t, htm⟩
    have hset : univ.filter (fun i : Fin m ↦ i.1 < t + 1) =
        insert i₀ (univ.filter (fun i : Fin m ↦ i.1 < t)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, i₀]; omega
    rw [hset, sum_insert (by simp [i₀]), sum_indicator_multichain X j t (le_of_lt htm)]
    have hsub : X.1 i₀.castSucc ⊆ X.1 i₀.succ := X.2.2 (Fin.castSucc_le_succ i₀)
    have hcast : i₀.castSucc = ⟨t, Nat.lt_succ_of_le (le_of_lt htm)⟩ := rfl
    have hsucc : i₀.succ = ⟨t + 1, Nat.lt_succ_of_le ht⟩ := rfl
    rw [← hcast, ← hsucc]
    by_cases hj1 : j ∈ X.1 i₀.castSucc
    · simp [hj1, hsub hj1]
    · by_cases hj2 : j ∈ X.1 i₀.succ <;> simp [hj1, hj2]

/-- Canonical bijection between `m × n` nonnegative sign-restricted matrices and subset multichains
`∅ = X_0 ⊆ X_1 ⊆ ⋯ ⊆ X_m` in `Fin n`, sending `A` to `X k = {j | ∑_{i < k} A i j = 1}` and
recovering row `i` as the indicator of `X_{i+1} \ X_i`. -/
def nonnegSignRestrictedEquivMultichain (m n : ℕ) :
    {A : Matrix (Fin m) (Fin n) ℤ // (IsNonnegSignRestricted A)} ≃ SetMultichain m n where
  toFun A :=
    ⟨fun k ↦ univ.filter fun j ↦ (∑ i : Fin m with i.1 < k.1, A.1 i j) = 1, by
      refine ⟨by ext j; simp, fun k₁ k₂ hk j hj ↦ ?_⟩
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have h01 := isZeroOneValued_iff.mp A.2.isZeroOneValued
      have hnn : ∀ i : Fin m, 0 ≤ A.1 i j := fun i ↦ by rcases h01 i j with h | h <;> omega
      have hle1 : (1 : ℤ) ≤ ∑ i : Fin m with i.1 < k₂.1, A.1 i j := by
        rw [← hj]
        exact sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ by
            simp only [mem_filter, mem_univ, true_and] at hi ⊢
            exact lt_of_lt_of_le hi hk)
          (fun i _ _ ↦ hnn i)
      have hle2 : (∑ i : Fin m with i.1 < k₂.1, A.1 i j) ≤ A.1.colSum j :=
        sum_le_univ_sum_of_nonneg hnn
      have hcs := A.2.isSignRestricted.colSum_le_one j; omega⟩
  invFun X :=
    ⟨Matrix.of fun i j ↦ if j ∈ X.1 i.succ \ X.1 i.castSucc then 1 else 0, by
      rw [isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one]
      refine ⟨isZeroOneValued_iff.mpr fun i j ↦ by simp only [of_apply]; split_ifs <;> simp,
        fun j ↦ ?_⟩
      rw [colSum_apply]
      have hall : (univ : Finset (Fin m)) = univ.filter (fun i : Fin m ↦ i.1 < m) := by ext i; simp
      rw [hall]
      simpa only [of_apply] using
        (sum_indicator_multichain X j m le_rfl).trans_le (by split_ifs <;> omega)⟩
  left_inv A := by
    ext i j
    simp only [of_apply, mem_sdiff, mem_filter, mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
    have h01 := isZeroOneValued_iff.mp A.2.isZeroOneValued
    have hnn : ∀ p : Fin m, 0 ≤ A.1 p j := fun p ↦ by rcases h01 p j with h | h <;> omega
    have hset : univ.filter (fun p : Fin m ↦ p.1 < i.1 + 1) =
        insert i (univ.filter (fun p : Fin m ↦ p.1 < i.1)) := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [hset, sum_insert (by simp)]
    set s := ∑ p : Fin m with p.1 < i.1, A.1 p j with hs_def
    have hs_nn : 0 ≤ s := sum_nonneg fun p _ ↦ hnn p
    have htot_le : A.1 i j + s ≤ 1 := by
      have h1 : A.1 i j + s = ∑ p : Fin m with p.1 < i.1 + 1, A.1 p j := by
        rw [hset, sum_insert (by simp)]
      have h2 := sum_le_univ_sum_of_nonneg hnn (s := univ.filter fun p : Fin m ↦ p.1 < i.1 + 1)
      have h3 := A.2.isSignRestricted.colSum_le_one j; rw [colSum_apply] at h3; omega
    rcases h01 i j with hi0 | hi1
    · rw [hi0, zero_add]; split_ifs <;> omega
    · have hs0 : s = 0 := by omega
      rw [hi1, hs0]; simp
  right_inv X := by
    ext k j; rw [mem_filter]
    have hsum : (∑ i : Fin m with i.1 < k.1,
        (if j ∈ X.1 i.succ \ X.1 i.castSucc then (1 : ℤ) else 0)) =
        if j ∈ X.1 k then 1 else 0 := sum_indicator_multichain X j k.1 (Nat.le_of_lt_succ k.2)
    dsimp only; simp only [mem_univ, true_and, of_apply]
    rw [hsum]; by_cases hj : j ∈ X.1 k <;> simp [hj]

@[simp, grind =] theorem nonnegSignRestrictedEquivMultichain_apply_coe {m n : ℕ}
    (A : {A : Matrix (Fin m) (Fin n) ℤ // (IsNonnegSignRestricted A)}) (k : Fin (m + 1)) :
    (nonnegSignRestrictedEquivMultichain m n A).1 k =
      univ.filter fun j ↦ (∑ i : Fin m with i.1 < k.1, A.1 i j) = 1 := rfl
@[simp, grind =] theorem nonnegSignRestrictedEquivMultichain_symm_apply_coe {m n : ℕ}
    (X : SetMultichain m n) (i : Fin m) (j : Fin n) :
    ((nonnegSignRestrictedEquivMultichain m n).symm X).1 i j =
      if j ∈ X.1 i.succ \ X.1 i.castSucc then 1 else 0 := rfl

/-- Column `j` of a nonnegative sign-restricted matrix `A` has sum `1` if and only if `j` belongs
to the terminal set `X_m` of its associated multichain. -/
theorem colSum_eq_one_iff_mem_multichain_last {m n : ℕ}
    (A : {A : Matrix (Fin m) (Fin n) ℤ // (IsNonnegSignRestricted A)}) (j : Fin n) :
    A.1.colSum j = 1 ↔ j ∈ (nonnegSignRestrictedEquivMultichain m n A).1 (Fin.last m) := by
  simp [colSum_apply]

/-- Every column sum of a nonnegative sign-restricted matrix `A` equals `1` if and only if its
associated multichain ends at `Finset.univ`. -/
theorem forall_colSum_eq_one_iff_multichain_last_eq_univ {m n : ℕ}
    (A : {A : Matrix (Fin m) (Fin n) ℤ // (IsNonnegSignRestricted A)}) :
    (∀ j, A.1.colSum j = 1) ↔
      (nonnegSignRestrictedEquivMultichain m n A).1 (Fin.last m) = univ := by
  rw [eq_univ_iff_forall]
  exact forall_congr' fun j ↦ colSum_eq_one_iff_mem_multichain_last A j

/-- Row `i` of the matrix associated with a multichain `X` has sum equal to `#(X_{i+1} \ X_i)`. -/
theorem rowSum_nonnegSignRestrictedEquivMultichain_symm {m n : ℕ}
    (X : SetMultichain m n) (i : Fin m) :
    ((nonnegSignRestrictedEquivMultichain m n).symm X).1.rowSum i =
      ((X.1 i.succ \ X.1 i.castSucc).card : ℤ) := by
  rw [rowSum_apply]
  simp only [nonnegSignRestrictedEquivMultichain_symm_apply_coe, sum_boole]
  have hfilt : univ.filter (fun j : Fin n ↦ j ∈ X.1 i.succ \ X.1 i.castSucc) =
      X.1 i.succ \ X.1 i.castSucc := by ext j; simp
  rw [hfilt]

/-- A nonnegative sign-restricted matrix `A` is a subpermutation matrix if and only if every step
`X_{i+1} \ X_i` in its multichain has cardinality at most `1`. -/
theorem isSubpermutationMatrix_iff_multichain_card_sdiff_le_one {m n : ℕ}
    (A : {A : Matrix (Fin m) (Fin n) ℤ // (IsNonnegSignRestricted A)}) :
    (IsSubpermutationMatrix A.1) ↔
      ∀ i : Fin m, (((nonnegSignRestrictedEquivMultichain m n A).1 i.succ \
        (nonnegSignRestrictedEquivMultichain m n A).1 i.castSucc).card) ≤ 1 := by
  set X := nonnegSignRestrictedEquivMultichain m n A
  have hAX : A = (nonnegSignRestrictedEquivMultichain m n).symm X :=
    ((nonnegSignRestrictedEquivMultichain m n).symm_apply_apply A).symm
  rw [isSubpermutationMatrix_int_iff]
  refine ⟨fun ⟨_, hrow, _⟩ i ↦ ?_, fun hcard ↦ ⟨A.2.isZeroOneValued, fun i ↦ ?_,
    A.2.isSignRestricted.colSum_le_one⟩⟩
  · have hi := hrow i
    rw [hAX, rowSum_nonnegSignRestrictedEquivMultichain_symm] at hi; exact_mod_cast hi
  · rw [hAX, rowSum_nonnegSignRestrictedEquivMultichain_symm]; exact_mod_cast hcard i

/-- A square nonnegative sign-restricted matrix `A` is a permutation matrix if and only if its
multichain `X_0 ⊆ X_1 ⊆ ⋯ ⊆ X_n` is a saturated chain from `∅` to `univ`, i.e., `#(X_k) = k` for
all `0 ≤ k ≤ n`. -/
theorem isPermutationMatrix_iff_multichain_card_eq {n : ℕ}
    (A : {A : Matrix (Fin n) (Fin n) ℤ // (IsNonnegSignRestricted A)}) :
    A.1.IsPermutationMatrix ↔
      ∀ k : Fin (n + 1), ((nonnegSignRestrictedEquivMultichain n n A).1 k).card = k.1 := by
  set X := nonnegSignRestrictedEquivMultichain n n A
  have hAX : A = (nonnegSignRestrictedEquivMultichain n n).symm X :=
    ((nonnegSignRestrictedEquivMultichain n n).symm_apply_apply A).symm
  rw [isPermutationMatrix_int_iff]
  refine ⟨fun ⟨_, hrow, _⟩ k ↦ ?_, fun hcard ↦ ⟨A.2.isZeroOneValued, fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · refine Fin.induction ?_ (fun i ih ↦ ?_) k
    · simp [X.2.1]
    · have hi := hrow i
      rw [hAX, rowSum_nonnegSignRestrictedEquivMultichain_symm] at hi
      have h1 : (X.1 i.succ \ X.1 i.castSucc).card = 1 := by exact_mod_cast hi
      have hadd := card_sdiff_add_card_eq_card (X.2.2 (Fin.castSucc_le_succ i))
      rw [Fin.val_castSucc] at ih; rw [Fin.val_succ]; omega
  · rw [hAX, rowSum_nonnegSignRestrictedEquivMultichain_symm]
    have hadd := card_sdiff_add_card_eq_card (X.2.2 (Fin.castSucc_le_succ i))
    have hs := hcard i.succ; have hc := hcard i.castSucc
    rw [Fin.val_succ] at hs; rw [Fin.val_castSucc] at hc
    have h1 : (X.1 i.succ \ X.1 i.castSucc).card = 1 := by omega
    exact_mod_cast h1
  · rw [colSum_eq_one_iff_mem_multichain_last]
    have hlast : (X.1 (Fin.last n)).card = n := hcard (Fin.last n)
    have huniv : X.1 (Fin.last n) = univ := eq_univ_of_card _ (by simpa using hlast)
    simp [X, huniv]

/-- Under `nonnegSignRestrictedEquivMultichain`, the zero matrix `O_{m,n}` corresponds to the
constant empty multichain `(∅, ∅, ..., ∅)`. -/
@[grind =] theorem nonnegSignRestrictedEquivMultichain_zero {m n : ℕ} (k : Fin (m + 1)) :
    (nonnegSignRestrictedEquivMultichain m n ⟨0, isNonnegSignRestricted_zero⟩).1 k = ∅ := by
  ext j; simp

/-- Under `nonnegSignRestrictedEquivMultichain`, `upsilonMatrix m n` corresponds to the multichain
that equals `∅` at index `0` and `Finset.univ` at every positive index `k`. -/
theorem nonnegSignRestrictedEquivMultichain_upsilonMatrix {m n : ℕ} (k : Fin (m + 1)) :
    (nonnegSignRestrictedEquivMultichain m n
        ⟨upsilonMatrix m n, isNonnegSignRestricted_upsilonMatrix m n⟩).1 k =
      if k = 0 then ∅ else univ := by
  split_ifs with hk
  · subst hk
    exact (nonnegSignRestrictedEquivMultichain m n
      ⟨upsilonMatrix m n, isNonnegSignRestricted_upsilonMatrix m n⟩).2.1
  · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
    have hm : 0 < m := by omega
    ext j
    rw [nonnegSignRestrictedEquivMultichain_apply_coe]
    simp only [mem_filter, mem_univ, true_and, iff_true]
    change (∑ i : Fin m with i.1 < k.1, upsilonMatrix m n i j) = 1
    rw [sum_eq_single ⟨0, hm⟩]
    · simp
    · intro i _ hne; have hi : i.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0); simp [hi]
    · simp [hkpos]

/-- Concrete `4 × 6` nonnegative sign-restricted matrix corresponding to the multichain
`∅ ⊆ {1, 4} ⊆ {1, 2, 4} ⊆ {1, 2, 4} ⊆ univ` in `Fin 6` (`0`-indexed). -/
def exMultichainMatrix46 : Matrix (Fin 4) (Fin 6) ℤ :=
  Matrix.of ![![0, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 1]]

/-- `exMultichainMatrix46` is a nonnegative sign-restricted matrix. -/
theorem isNonnegSignRestricted_exMultichainMatrix46 :
    (IsNonnegSignRestricted exMultichainMatrix46) := by
  rw [isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one, isZeroOneValued_iff]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [exMultichainMatrix46], fun j ↦ ?_⟩
  rw [colSum_apply, Fin.sum_univ_four]
  fin_cases j <;> simp [exMultichainMatrix46]

/-- Underlying subset tuple `![∅, {1, 4}, {1, 2, 4}, {1, 2, 4}, univ]` of the `4 × 6` benchmark
multichain (`0`-indexed version of `∅ ⊆ {2, 5} ⊆ {2, 3, 5} ⊆ {2, 3, 5} ⊆ {1, 2, 3, 4, 5, 6}`). -/
def exMultichainTuple46 : Fin 5 → Finset (Fin 6) :=
  ![∅, {1, 4}, {1, 2, 4}, {1, 2, 4}, univ]

/-- Concrete multichain `∅ ⊆ {1, 4} ⊆ {1, 2, 4} ⊆ {1, 2, 4} ⊆ univ` in `SetMultichain 4 6`. -/
def exMultichain46 : SetMultichain 4 6 :=
  ⟨exMultichainTuple46, rfl, by
    have h01 : exMultichainTuple46 0 ⊆ exMultichainTuple46 1 := empty_subset _
    have h12 : exMultichainTuple46 1 ⊆ exMultichainTuple46 2 := fun j hj ↦ by
      change j ∈ ({1, 4} : Finset (Fin 6)) at hj
      change j ∈ ({1, 2, 4} : Finset (Fin 6))
      rcases mem_insert.mp hj with rfl | hj4
      · simp
      · rw [mem_singleton.mp hj4]; simp
    have h34 : exMultichainTuple46 3 ⊆ exMultichainTuple46 4 := subset_univ _
    intro k₁ k₂ hk
    fin_cases k₁ <;> fin_cases k₂ <;> first
      | exact Subset.rfl | exact h01 | exact h12 | exact h34 | exact Subset.trans h01 h12
      | exact empty_subset _ | exact subset_univ _ | exact absurd hk (by decide)⟩

/-- Under `nonnegSignRestrictedEquivMultichain 4 6`, `exMultichainMatrix46` corresponds bijectively
to `exMultichain46`. -/
theorem nonnegSignRestrictedEquivMultichain_exMultichainMatrix46 :
    nonnegSignRestrictedEquivMultichain 4 6
        ⟨exMultichainMatrix46, isNonnegSignRestricted_exMultichainMatrix46⟩ =
      exMultichain46 ∧
    (nonnegSignRestrictedEquivMultichain 4 6).symm exMultichain46 =
      ⟨exMultichainMatrix46, isNonnegSignRestricted_exMultichainMatrix46⟩ := by
  have hbwd : (nonnegSignRestrictedEquivMultichain 4 6).symm exMultichain46 =
      ⟨exMultichainMatrix46, isNonnegSignRestricted_exMultichainMatrix46⟩ := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    rw [nonnegSignRestrictedEquivMultichain_symm_apply_coe]
    fin_cases i <;> fin_cases j <;>
      simp [exMultichain46, exMultichainTuple46, exMultichainMatrix46]
  exact ⟨(nonnegSignRestrictedEquivMultichain 4 6).eq_symm_apply.mp hbwd.symm, hbwd⟩

end Multichains

/-! ### 2. Corner-sum linear isomorphism and Bruhat partial order -/

section CornerSumAndBruhat

/-- The **sum-matrix** (or **corner-sum matrix**) `Σ(A)` of an `m × n` matrix `A`, with `(i, j)`
entry equal to `∑_{p ≤ i} ∑_{q ≤ j} A p q`. -/
def cornerSum {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦ ∑ p : Fin m with p ≤ i, ∑ q : Fin n with q ≤ j, A p q
theorem cornerSum_def {m n : ℕ} {R : Type*} [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R) :
    (cornerSum A) = Matrix.of fun i j ↦ ∑ p : Fin m with p ≤ i, ∑ q : Fin n with q ≤ j, A p q := rfl
theorem cornerSum_apply {m n : ℕ} {R : Type*} [AddCommMonoid R] (A : Matrix (Fin m) (Fin n) R)
    (i : Fin m) (j : Fin n) :
    (cornerSum A) i j = ∑ p : Fin m with p ≤ i, ∑ q : Fin n with q ≤ j, A p q := rfl

/-- `A.cornerSum i j` equals `∑_{p ≤ i} A.partialRowSum p j`. -/
theorem cornerSum_eq_sum_partialRowSum {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (cornerSum A) i j = ∑ p : Fin m with p ≤ i, (partialRowSum A) p j := rfl

/-- `A.cornerSum i j` equals `∑_{q ≤ j} A.partialColSum i q`. -/
theorem cornerSum_eq_sum_partialColSum {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (cornerSum A) i j = ∑ q : Fin n with q ≤ j, (partialColSum A) i q := by
  simp only [cornerSum_apply, partialColSum_apply]; exact sum_comm

@[simp, grind =] theorem cornerSum_zero {m n : ℕ} {R : Type*} [AddCommMonoid R] :
    (cornerSum (0 : Matrix (Fin m) (Fin n) R)) = 0 := by ext i j; simp [cornerSum_apply]
@[simp, grind =] theorem cornerSum_add {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A B : Matrix (Fin m) (Fin n) R) : (cornerSum (A + B)) = (cornerSum A) + (cornerSum B) := by
  ext i j; simp [cornerSum_apply, sum_add_distrib]
@[simp, grind =] theorem cornerSum_neg {m n : ℕ} {R : Type*} [AddCommGroup R]
    (A : Matrix (Fin m) (Fin n) R) : (cornerSum (-A)) = -(cornerSum A) := by
  ext i j; simp [cornerSum_apply, sum_neg_distrib]
@[simp, grind =] theorem cornerSum_sub {m n : ℕ} {R : Type*} [AddCommGroup R]
    (A B : Matrix (Fin m) (Fin n) R) : (cornerSum (A - B)) = (cornerSum A) - (cornerSum B) := by
  ext i j; simp [cornerSum_apply, sum_sub_distrib]
@[simp, grind =] theorem cornerSum_smul {m n : ℕ} {S R : Type*} [AddCommMonoid R]
    [DistribSMul S R] (c : S) (A : Matrix (Fin m) (Fin n) R) :
    (cornerSum (c • A)) = c • (cornerSum A) := by ext i j; simp [cornerSum_apply, smul_sum]
@[simp, grind =] theorem transpose_cornerSum {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin n) R) : (cornerSum A)ᵀ = (cornerSum Aᵀ) := by
  ext j i; simp only [transpose_apply, cornerSum_apply]; exact sum_comm

/-- Restricting to a leading `r × s` submatrix via `Fin.castLE` commutes with `cornerSum`. -/
@[simp, grind =] theorem cornerSum_submatrix_castLE {m n r s : ℕ} {R : Type*} [AddCommMonoid R]
    (hr : r ≤ m) (hs : s ≤ n) (A : Matrix (Fin m) (Fin n) R) :
    (cornerSum (A.submatrix (Fin.castLE hr) (Fin.castLE hs))) =
      (cornerSum A).submatrix (Fin.castLE hr) (Fin.castLE hs) := by
  ext i j
  rw [cornerSum_eq_sum_partialRowSum, submatrix_apply, cornerSum_eq_sum_partialRowSum]
  simp_rw [partialRowSum_submatrix_castLE]
  refine sum_bij (fun p _ ↦ Fin.castLE hr p) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ (Fin.castLEEmb hr).injective h) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact hp
  · simp only [mem_filter, mem_univ, true_and, Fin.le_def, Fin.val_castLE] at hp
    exact ⟨⟨p.1, lt_of_le_of_lt hp i.2⟩,
      by simp only [mem_filter, mem_univ, true_and]; exact Fin.le_def.mpr hp, rfl⟩

/-- Explicit inclusion-exclusion inverse `Σ⁻¹(S)` of `cornerSum`, sending `S` to
`s_{i,j} - s_{i-1,j} - s_{i,j-1} + s_{i-1,j-1}` with zero boundary values at index `0`. -/
def cornerSumInv {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S : Matrix (Fin m) (Fin n) R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j ↦
    S i j -
      (if hi : 0 < i.1 then S ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ j else 0) -
      (if hj : 0 < j.1 then S i ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩ else 0) +
      (if h : 0 < i.1 ∧ 0 < j.1 then
        S ⟨i.1 - 1, lt_trans (Nat.sub_lt h.1 zero_lt_one) i.2⟩
          ⟨j.1 - 1, lt_trans (Nat.sub_lt h.2 zero_lt_one) j.2⟩ else 0)
theorem cornerSumInv_def {m n : ℕ} {R : Type*} [AddCommGroup R] (S : Matrix (Fin m) (Fin n) R) :
    (cornerSumInv S) = Matrix.of fun i j ↦
      S i j -
        (if hi : 0 < i.1 then S ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ j else 0) -
        (if hj : 0 < j.1 then S i ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩ else 0) +
        (if h : 0 < i.1 ∧ 0 < j.1 then
          S ⟨i.1 - 1, lt_trans (Nat.sub_lt h.1 zero_lt_one) i.2⟩
            ⟨j.1 - 1, lt_trans (Nat.sub_lt h.2 zero_lt_one) j.2⟩ else 0) := rfl
theorem cornerSumInv_apply {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (cornerSumInv S) i j =
      S i j -
        (if hi : 0 < i.1 then S ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ j else 0) -
        (if hj : 0 < j.1 then S i ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩ else 0) +
        (if h : 0 < i.1 ∧ 0 < j.1 then
          S ⟨i.1 - 1, lt_trans (Nat.sub_lt h.1 zero_lt_one) i.2⟩
            ⟨j.1 - 1, lt_trans (Nat.sub_lt h.2 zero_lt_one) j.2⟩ else 0) := rfl

@[simp, grind =] theorem cornerSumInv_zero_zero {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S : Matrix (Fin (m + 1)) (Fin (n + 1)) R) : (cornerSumInv S) 0 0 = S 0 0 := by
  simp [cornerSumInv_apply]
@[simp, grind =] theorem cornerSumInv_zero_succ {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S : Matrix (Fin (m + 1)) (Fin (n + 1)) R) (j : Fin n) :
    (cornerSumInv S) 0 j.succ = S 0 j.succ - S 0 j.castSucc := by
  simp only [cornerSumInv_apply, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, sub_zero,
    Fin.val_succ, Nat.add_pos_right, zero_lt_one, Nat.add_sub_cancel, false_and, add_zero]
  rfl
@[simp, grind =] theorem cornerSumInv_succ_zero {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S : Matrix (Fin (m + 1)) (Fin (n + 1)) R) (i : Fin m) :
    (cornerSumInv S) i.succ 0 = S i.succ 0 - S i.castSucc 0 := by
  simp only [cornerSumInv_apply, Fin.val_succ, Nat.add_pos_right, zero_lt_one, ↓reduceDIte,
    Nat.add_sub_cancel, Fin.val_zero, lt_self_iff_false, sub_zero, and_false, add_zero]
  rfl
@[simp, grind =] theorem cornerSumInv_succ_succ {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S : Matrix (Fin (m + 1)) (Fin (n + 1)) R) (i : Fin m) (j : Fin n) :
    (cornerSumInv S) i.succ j.succ =
      S i.succ j.succ - S i.castSucc j.succ - S i.succ j.castSucc + S i.castSucc j.castSucc := by
  simp only [cornerSumInv_apply, Fin.val_succ, Nat.add_pos_right, zero_lt_one, ↓reduceDIte,
    Nat.add_sub_cancel, and_self]
  rfl

private def vecPref {k : ℕ} {R : Type*} [AddCommMonoid R] (v : Fin k → R) (i : Fin k) : R :=
  ∑ p : Fin k with p ≤ i, v p
private def vecPrefInv {k : ℕ} {R : Type*} [AddCommGroup R] (w : Fin k → R) (i : Fin k) : R :=
  w i - if hi : 0 < i.1 then w ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ else 0

private lemma vecPrefInv_vecPref {k : ℕ} {R : Type*} [AddCommGroup R] (v : Fin k → R) (i : Fin k) :
    vecPrefInv (vecPref v) i = v i := by
  dsimp only [vecPrefInv, vecPref]; split_ifs with hi
  · let iprev : Fin k := ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩
    have hset : univ.filter (fun p : Fin k ↦ p ≤ i) =
        insert i (univ.filter (fun p : Fin k ↦ p ≤ iprev)) := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff, iprev]
      omega
    have hnot : i ∉ univ.filter (fun p : Fin k ↦ p ≤ iprev) := by
      simp only [mem_filter, mem_univ, true_and, Fin.le_def, iprev]; omega
    rw [hset, sum_insert hnot, add_sub_cancel_right]
  · have hset : univ.filter (fun p : Fin k ↦ p ≤ i) = {i} := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_def, Fin.ext_iff]
      omega
    rw [hset, sum_singleton, sub_zero]

private lemma vecPref_vecPrefInv_aux {k : ℕ} {R : Type*} [AddCommGroup R] (w : Fin k → R) :
    ∀ t (ht : t < k), vecPref (vecPrefInv w) ⟨t, ht⟩ = w ⟨t, ht⟩
  | 0, ht => by
    dsimp only [vecPref, vecPrefInv]
    have hset : univ.filter (fun p : Fin k ↦ p ≤ ⟨0, ht⟩) = {⟨0, ht⟩} := by
      ext p; simp [Fin.le_def, Fin.ext_iff]
    rw [hset, sum_singleton]; simp
  | t + 1, ht => by
    have htk : t < k := lt_trans (Nat.lt_succ_self t) ht
    have hset : univ.filter (fun p : Fin k ↦ p ≤ ⟨t + 1, ht⟩) =
        insert ⟨t + 1, ht⟩ (univ.filter (fun p : Fin k ↦ p ≤ ⟨t, htk⟩)) := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff]; omega
    dsimp only [vecPref]
    rw [hset, sum_insert (by simp [Fin.le_def])]
    change vecPrefInv w ⟨t + 1, ht⟩ + vecPref (vecPrefInv w) ⟨t, htk⟩ = w ⟨t + 1, ht⟩
    rw [vecPref_vecPrefInv_aux w t htk]; dsimp only [vecPrefInv]; simp [sub_add_cancel]

private lemma vecPref_vecPrefInv {k : ℕ} {R : Type*} [AddCommGroup R] (w : Fin k → R) (i : Fin k) :
    vecPref (vecPrefInv w) i = w i := vecPref_vecPrefInv_aux w i.1 i.2

private lemma cornerSumInv_eq_iterated {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (cornerSumInv S) i j = vecPrefInv (fun p ↦ vecPrefInv (S p) j) i := by
  rw [cornerSumInv_apply]; dsimp only [vecPrefInv]
  by_cases hi : 0 < i.1 <;> by_cases hj : 0 < j.1 <;>
    simp only [hi, hj, and_self, and_false, false_and, ↓reduceDIte] <;> abel

/-- `cornerSumInv` is a left inverse to `cornerSum`. -/
@[simp, grind =] theorem cornerSumInv_cornerSum {m n : ℕ} {R : Type*} [AddCommGroup R]
    (A : Matrix (Fin m) (Fin n) R) : (cornerSumInv (cornerSum A)) = A := by
  ext i j; rw [cornerSumInv_eq_iterated]
  have h1 : (fun p ↦ vecPrefInv ((cornerSum A) p) j) = fun p ↦ vecPref (fun r ↦ A r j) p := by
    ext p
    have hcs : (cornerSum A) p = vecPref fun q ↦ vecPref (fun r ↦ A r q) p := by
      ext q; exact cornerSum_eq_sum_partialColSum A p q
    rw [hcs, vecPrefInv_vecPref]
  rw [h1, vecPrefInv_vecPref]

/-- `cornerSumInv` is a right inverse to `cornerSum`. -/
@[simp, grind =] theorem cornerSum_cornerSumInv {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S : Matrix (Fin m) (Fin n) R) : (cornerSum (cornerSumInv S)) = S := by
  ext i j; rw [cornerSum_apply]
  let rowDiff : Fin m → Fin n → R := fun r ↦ vecPrefInv (S r)
  have hstep : ∀ p q, (cornerSumInv S) p q = rowDiff p q -
      if hp : 0 < p.1 then rowDiff ⟨p.1 - 1, lt_trans (Nat.sub_lt hp zero_lt_one) p.2⟩ q
      else 0 := fun p q ↦ cornerSumInv_eq_iterated S p q
  have hinner : ∀ p : Fin m, (∑ q : Fin n with q ≤ j, (cornerSumInv S) p q) =
      vecPrefInv (fun r ↦ S r j) p := by
    intro p; simp_rw [hstep p]; dsimp only [vecPrefInv]; split_ifs with hp
    · rw [sum_sub_distrib]
      exact congrArg₂ Sub.sub (vecPref_vecPrefInv (S p) j) (vecPref_vecPrefInv _ j)
    · simp only [sub_zero]; exact vecPref_vecPrefInv (S p) j
  simp_rw [hinner]; exact vecPref_vecPrefInv (fun r ↦ S r j) i

@[simp, grind =] theorem cornerSumInv_zero {m n : ℕ} {R : Type*} [AddCommGroup R] :
    (cornerSumInv (0 : Matrix (Fin m) (Fin n) R)) = 0 := by
  rw [← cornerSum_zero (m := m) (n := n) (R := R), cornerSumInv_cornerSum, cornerSum_zero]
@[simp, grind =] theorem cornerSumInv_add {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S T : Matrix (Fin m) (Fin n) R) : cornerSumInv (S + T) = cornerSumInv S + cornerSumInv T := by
  rw [← cornerSumInv_cornerSum (cornerSumInv S + cornerSumInv T), cornerSum_add,
    cornerSum_cornerSumInv, cornerSum_cornerSumInv]
@[simp, grind =] theorem cornerSumInv_neg {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S : Matrix (Fin m) (Fin n) R) : cornerSumInv (-S) = -cornerSumInv S := by
  rw [← cornerSumInv_cornerSum (-cornerSumInv S), cornerSum_neg, cornerSum_cornerSumInv]
@[simp, grind =] theorem cornerSumInv_sub {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S T : Matrix (Fin m) (Fin n) R) : cornerSumInv (S - T) = cornerSumInv S - cornerSumInv T := by
  rw [sub_eq_add_neg, cornerSumInv_add, cornerSumInv_neg, sub_eq_add_neg]
@[simp, grind =] theorem transpose_cornerSumInv {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S : Matrix (Fin m) (Fin n) R) : (cornerSumInv S)ᵀ = (cornerSumInv Sᵀ) := by
  rw [← cornerSumInv_cornerSum (cornerSumInv S)ᵀ, ← transpose_cornerSum, cornerSum_cornerSumInv]

/-- Bundled `R`-linear automorphism `A ↦ A.cornerSum` on `Matrix (Fin m) (Fin n) R` with inverse
`cornerSumInv`. -/
def cornerSumLinearEquiv (R : Type*) [Ring R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] Matrix (Fin m) (Fin n) R where
  toFun := cornerSum
  map_add' := cornerSum_add
  map_smul' := cornerSum_smul
  invFun := cornerSumInv
  left_inv := cornerSumInv_cornerSum
  right_inv := cornerSum_cornerSumInv
@[simp, grind =] theorem cornerSumLinearEquiv_apply (R : Type*) [Ring R] (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) R) : cornerSumLinearEquiv R m n A = (cornerSum A) := rfl
@[simp, grind =] theorem cornerSumLinearEquiv_symm_apply (R : Type*) [Ring R] (m n : ℕ)
    (S : Matrix (Fin m) (Fin n) R) : (cornerSumLinearEquiv R m n).symm S = (cornerSumInv S) := rfl

/-- Compatibility of `cornerSum` with any `AddMonoidHomClass` map via `Matrix.map`. -/
theorem map_cornerSum {m n : ℕ} {R S F : Type*} [AddCommMonoid R] [AddCommMonoid S]
    [FunLike F R S] [AddMonoidHomClass F R S] (f : F) (A : Matrix (Fin m) (Fin n) R) :
    (cornerSum (A.map f)) = (cornerSum A).map f := by ext i j; simp [cornerSum_apply, map_sum]

/-- Compatibility of `cornerSumInv` with any `AddMonoidHomClass` map on additive groups. -/
theorem map_cornerSumInv {m n : ℕ} {R S F : Type*} [AddCommGroup R] [AddCommGroup S]
    [FunLike F R S] [AddMonoidHomClass F R S] (f : F) (M : Matrix (Fin m) (Fin n) R) :
    (cornerSumInv (M.map f)) = (cornerSumInv M).map f := by
  rw [← cornerSumInv_cornerSum ((cornerSumInv M).map f), map_cornerSum f (cornerSumInv M),
    cornerSum_cornerSumInv]

/-- Compatibility of `cornerSum` with `AddMonoidHom.mapMatrix`. -/
@[grind =] theorem mapMatrix_cornerSum {m n : ℕ} {R S : Type*}
    [AddCommMonoid R] [AddCommMonoid S] (f : R →+ S) (A : Matrix (Fin m) (Fin n) R) :
    f.mapMatrix (cornerSum A) = (cornerSum (f.mapMatrix A)) := (map_cornerSum f A).symm
/-- Compatibility of `cornerSum` with `RingHom.mapMatrix` on square matrices. -/
@[grind =] theorem ringHom_mapMatrix_cornerSum {n : ℕ} {R S : Type*}
    [Semiring R] [Semiring S] (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    f.mapMatrix (cornerSum A) = (cornerSum (f.mapMatrix A)) := (map_cornerSum f A).symm
@[simp, grind =] theorem cornerSum_map_intCast {m n : ℕ} {R : Type*} [AddCommGroupWithOne R]
    (A : Matrix (Fin m) (Fin n) ℤ) :
    (cornerSum (A.map (Int.cast : ℤ → R))) = (cornerSum A).map (Int.cast : ℤ → R) :=
  map_cornerSum (Int.castAddHom R) A
@[simp, grind =] theorem cornerSumInv_map_intCast {m n : ℕ} {R : Type*} [AddCommGroupWithOne R]
    (S : Matrix (Fin m) (Fin n) ℤ) :
    (cornerSumInv (S.map (Int.cast : ℤ → R))) = (cornerSumInv S).map (Int.cast : ℤ → R) :=
  map_cornerSumInv (Int.castAddHom R) S

/-- Every partial row sum equals the vertical adjacent difference of `cornerSum`. -/
theorem partialRowSum_eq_cornerSum_sub {m n : ℕ} {R : Type*} [AddCommGroup R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (partialRowSum A) i j = (cornerSum A) i j -
      if hi : 0 < i.1 then (cornerSum A) ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ j
      else 0 :=
  (vecPrefInv_vecPref (fun p ↦ (partialRowSum A) p j) i).symm

/-- Every partial column sum equals the horizontal adjacent difference of `cornerSum`. -/
theorem partialColSum_eq_cornerSum_sub {m n : ℕ} {R : Type*} [AddCommGroup R]
    (A : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (partialColSum A) i j = (cornerSum A) i j -
      if hj : 0 < j.1 then (cornerSum A) i ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩
      else 0 := by
  have h := vecPrefInv_vecPref (fun q ↦ (partialColSum A) i q) j
  dsimp only [vecPrefInv] at h
  have hcs : ∀ q : Fin n, vecPref (fun q' ↦ (partialColSum A) i q') q = (cornerSum A) i q :=
    fun q ↦ (cornerSum_eq_sum_partialColSum A i q).symm
  simpa only [hcs] using h.symm

/-- Partial row sums of `S.cornerSumInv` equal vertical adjacent differences of `S`. -/
theorem partialRowSum_cornerSumInv {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (partialRowSum (cornerSumInv S)) i j = S i j -
      if hi : 0 < i.1 then S ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ j else 0 := by
  simpa only [cornerSum_cornerSumInv] using partialRowSum_eq_cornerSum_sub (cornerSumInv S) i j

/-- Partial column sums of `S.cornerSumInv` equal horizontal adjacent differences of `S`. -/
theorem partialColSum_cornerSumInv {m n : ℕ} {R : Type*} [AddCommGroup R]
    (S : Matrix (Fin m) (Fin n) R) (i : Fin m) (j : Fin n) :
    (partialColSum (cornerSumInv S)) i j = S i j -
      if hj : 0 < j.1 then S i ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩ else 0 := by
  simpa only [cornerSum_cornerSumInv] using partialColSum_eq_cornerSum_sub (cornerSumInv S) i j

@[simp, grind =] theorem cornerSum_zero_row {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin (m + 1)) (Fin n) R) (j : Fin n) : cornerSum A 0 j = partialRowSum A 0 j := by
  rw [cornerSum_eq_sum_partialRowSum]
  have hset : univ.filter (fun p : Fin (m + 1) ↦ p ≤ 0) = {0} := by ext; simp
  rw [hset, sum_singleton]
@[simp, grind =] theorem cornerSum_zero_col {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin (n + 1)) R) (i : Fin m) : cornerSum A i 0 = partialColSum A i 0 := by
  simpa only [← transpose_cornerSum, transpose_apply, partialRowSum_transpose] using
    cornerSum_zero_row Aᵀ i

private lemma filter_le_succ_eq {k : ℕ} (i : Fin k) :
    univ.filter (fun p : Fin (k + 1) ↦ p ≤ i.succ) =
      insert i.succ (univ.filter (fun p : Fin (k + 1) ↦ p ≤ i.castSucc)) := by
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.val_succ,
    Fin.val_castSucc, Fin.ext_iff]
  omega

/-- Row step identity for `cornerSum`: `Σ(A) (i + 1) j = Σ(A) i j + partialRowSum A (i + 1) j`. -/
theorem cornerSum_succ_row {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin (m + 1)) (Fin n) R) (i : Fin m) (j : Fin n) :
    (cornerSum A) i.succ j = (cornerSum A) i.castSucc j + (partialRowSum A) i.succ j := by
  rw [cornerSum_eq_sum_partialRowSum, cornerSum_eq_sum_partialRowSum, filter_le_succ_eq i,
    sum_insert, add_comm]
  simp [Fin.le_def, Fin.val_castSucc]

/-- Column step identity for `cornerSum`:
`Σ(A) i (j + 1) = Σ(A) i j + partialColSum A i (j + 1)`. -/
theorem cornerSum_succ_col {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin (n + 1)) R) (i : Fin m) (j : Fin n) :
    (cornerSum A) i j.succ = (cornerSum A) i j.castSucc + (partialColSum A) i j.succ := by
  simpa only [← transpose_cornerSum, transpose_apply, partialRowSum_transpose] using
    cornerSum_succ_row Aᵀ j i

/-- Four-block decomposition of `Σ(A) (i + 1) (j + 1)`. -/
theorem cornerSum_succ_succ {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R) (i : Fin m) (j : Fin n) :
    (cornerSum A) i.succ j.succ =
      (cornerSum A) i.castSucc j.castSucc + (partialColSum A) i.castSucc j.succ +
        (partialRowSum A) i.succ j.castSucc + A i.succ j.succ := by
  rw [cornerSum_succ_row, cornerSum_succ_col, partialRowSum_succ]; abel

/-- Along the bottom row `Fin.last m`, `cornerSum` equals the prefix sum of `colSum`. -/
theorem cornerSum_last_row {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin (m + 1)) (Fin n) R) (j : Fin n) :
    (cornerSum A) (Fin.last m) j = ∑ q : Fin n with q ≤ j, A.colSum q := by
  rw [cornerSum_eq_sum_partialColSum]; simp

/-- Along the rightmost column `Fin.last n`, `cornerSum` equals the prefix sum of `rowSum`. -/
theorem cornerSum_last_col {m n : ℕ} {R : Type*} [AddCommMonoid R]
    (A : Matrix (Fin m) (Fin (n + 1)) R) (i : Fin m) :
    (cornerSum A) i (Fin.last n) = ∑ p : Fin m with p ≤ i, A.rowSum p := by
  rw [cornerSum_eq_sum_partialRowSum]; simp

/-- The **Bruhat order** `A₁ ≤_B A₂` on `m × n` matrices, defined by `Σ(A₂) ≤ Σ(A₁)` entrywise. -/
def BruhatLE {m n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]
    (A₁ A₂ : Matrix (Fin m) (Fin n) R) : Prop := ∀ i j, (cornerSum A₂) i j ≤ (cornerSum A₁) i j
theorem bruhatLE_def {m n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]
    (A₁ A₂ : Matrix (Fin m) (Fin n) R) :
    BruhatLE A₁ A₂ ↔ ∀ i j, (cornerSum A₂) i j ≤ (cornerSum A₁) i j := Iff.rfl
@[simp, grind =] theorem bruhatLE_iff {m n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]
    {A₁ A₂ : Matrix (Fin m) (Fin n) R} :
    BruhatLE A₁ A₂ ↔ ∀ i j, (cornerSum A₂) i j ≤ (cornerSum A₁) i j := Iff.rfl

/-- Computable decidability of `BruhatLE` via `Fin.decidableForallFin` when the scalar
order is decidable. -/
instance instDecidableBruhatLE {m n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]
    [DecidableLE R] (A₁ A₂ : Matrix (Fin m) (Fin n) R) : Decidable (BruhatLE A₁ A₂) :=
  have : ∀ i : Fin m, Decidable (∀ j : Fin n, (cornerSum A₂) i j ≤ (cornerSum A₁) i j) :=
    fun _ ↦ inferInstance
  decidable_of_iff (∀ i j, (cornerSum A₂) i j ≤ (cornerSum A₁) i j) bruhatLE_iff.symm

/-- Reflexivity of `BruhatLE`. -/
@[refl] theorem BruhatLE.refl {m n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]
    (A : Matrix (Fin m) (Fin n) R) : BruhatLE A A := fun _ _ ↦ le_rfl

/-- Transitivity of `BruhatLE`. -/
theorem BruhatLE.trans {m n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]
    {A₁ A₂ A₃ : Matrix (Fin m) (Fin n) R} (h₁₂ : BruhatLE A₁ A₂) (h₂₃ : BruhatLE A₂ A₃) :
    BruhatLE A₁ A₃ := fun i j ↦ le_trans (h₂₃ i j) (h₁₂ i j)

/-- Antisymmetry of `BruhatLE` over a partially ordered additive commutative group. -/
theorem BruhatLE.antisymm {m n : ℕ} {R : Type*} [AddCommGroup R] [PartialOrder R]
    {A₁ A₂ : Matrix (Fin m) (Fin n) R} (h₁₂ : BruhatLE A₁ A₂) (h₂₁ : BruhatLE A₂ A₁) :
    A₁ = A₂ := by
  have hcs : (cornerSum A₁) = (cornerSum A₂) := Matrix.ext fun i j ↦ le_antisymm (h₂₁ i j) (h₁₂ i j)
  rw [← cornerSumInv_cornerSum A₁, ← cornerSumInv_cornerSum A₂, hcs]

/-- Transposing both matrices preserves `BruhatLE`. -/
@[grind =] theorem bruhatLE_transpose_iff {m n : ℕ} {R : Type*} [AddCommMonoid R] [Preorder R]
    {A₁ A₂ : Matrix (Fin m) (Fin n) R} : BruhatLE A₁ᵀ A₂ᵀ ↔ BruhatLE A₁ A₂ := by
  simp only [bruhatLE_iff, ← transpose_cornerSum, transpose_apply]
  exact ⟨fun h i j ↦ h j i, fun h j i ↦ h i j⟩

private lemma card_filter_le_fin {n : ℕ} (j : Fin n) :
    (univ.filter fun q : Fin n ↦ q ≤ j).card = j.1 + 1 := by
  have hbij : (univ.filter fun q : Fin n ↦ q ≤ j) =
      univ.map (Fin.castLEEmb (Nat.succ_le_of_lt j.2)) := by
    ext q; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply, Fin.le_def]
    exact ⟨fun hq ↦ ⟨⟨q.1, Nat.lt_succ_of_le hq⟩, rfl⟩,
      fun ⟨r, hr⟩ ↦ hr ▸ Nat.le_of_lt_succ r.2⟩
  rw [hbij, card_map, card_fin]

/-- Every entry of `A.cornerSum` for a sign-restricted matrix `A` is nonnegative, so `A ≤_B 0`. -/
theorem IsSignRestricted.cornerSum_nonneg {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (i : Fin m) (j : Fin n) : 0 ≤ (cornerSum A) i j := by
  rw [cornerSum_eq_sum_partialRowSum]; exact sum_nonneg fun p _ ↦ hA.partialRowSum_nonneg p j

/-- Every entry `(i, j)` of `A.cornerSum` for a sign-restricted matrix `A` is at most `j + 1`. -/
theorem IsSignRestricted.cornerSum_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (i : Fin m) (j : Fin n) : (cornerSum A) i j ≤ (j.1 : ℤ) + 1 := by
  rw [cornerSum_eq_sum_partialColSum]
  calc ∑ q : Fin n with q ≤ j, (partialColSum A) i q
      ≤ ∑ _q : Fin n with _q ≤ j, (1 : ℤ) := sum_le_sum fun q _ ↦ hA.partialColSum_le_one i q
    _ = ((univ.filter fun q : Fin n ↦ q ≤ j).card : ℤ) := by simp
    _ = (j.1 : ℤ) + 1 := by exact_mod_cast card_filter_le_fin j

/-- Every column of `A.cornerSum` for a sign-restricted matrix `A` is monotone. -/
theorem IsSignRestricted.monotone_cornerSum_col {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (j : Fin n) : Monotone (fun i ↦ (cornerSum A) i j) := by
  intro i₁ i₂ hi; dsimp only
  rw [cornerSum_eq_sum_partialRowSum, cornerSum_eq_sum_partialRowSum]
  exact sum_le_sum_of_subset_of_nonneg
    (fun p hp ↦ by simp only [mem_filter, mem_univ, true_and] at hp ⊢; exact le_trans hp hi)
    (fun p _ _ ↦ hA.partialRowSum_nonneg p j)

/-- Every row of `A.cornerSum` for a sign-restricted matrix `A` is monotone. -/
theorem IsSignRestricted.monotone_cornerSum_row {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (i : Fin m) : Monotone ((cornerSum A) i) := by
  intro j₁ j₂ hj
  rw [cornerSum_eq_sum_partialColSum, cornerSum_eq_sum_partialColSum]
  exact sum_le_sum_of_subset_of_nonneg
    (fun q hq ↦ by simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact le_trans hq hj)
    (fun q _ _ ↦ hA.partialColSum_nonneg i q)

/-- Characterization of when `S.cornerSumInv` is sign-restricted in terms of horizontal `{0, 1}`
differences and nonnegative vertical differences of `S`. -/
theorem isSignRestricted_cornerSumInv_iff {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℤ) :
    (IsSignRestricted (cornerSumInv S)) ↔
      (∀ i j,
        0 ≤ S i j -
            (if hj : 0 < j.1 then S i ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩
              else 0) ∧
          S i j -
            (if hj : 0 < j.1 then S i ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩
              else 0) ≤ 1) ∧
      ∀ i j,
        0 ≤ S i j -
          if hi : 0 < i.1 then S ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ j else 0 := by
  rw [isSignRestricted_iff_partialSums]
  simp only [partialColSum_cornerSumInv, partialRowSum_cornerSumInv]

/-- When `0 < m`, every row of `(upsilonMatrix m n).cornerSum` equals `(1, 2, ..., n)`. -/
@[simp, grind =] theorem cornerSum_upsilonMatrix_of_pos {m n : ℕ} (hm : 0 < m)
    (i : Fin m) (j : Fin n) : (cornerSum (upsilonMatrix m n)) i j = (j.1 : ℤ) + 1 := by
  have hpcs : ∀ q : Fin n, (partialColSum (upsilonMatrix m n)) i q = 1 := fun q ↦ by
    rw [partialColSum_apply, sum_eq_single ⟨0, hm⟩]
    · simp
    · intro p _ hne; have hp : p.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0); simp [hp]
    · intro hnot
      have hmem : (⟨0, hm⟩ : Fin m) ∈ univ.filter (fun p : Fin m ↦ p ≤ i) :=
        mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr (Nat.zero_le i.1)⟩
      exact absurd hmem hnot
  rw [cornerSum_eq_sum_partialColSum]; simp_rw [hpcs]
  calc ∑ _q : Fin n with _q ≤ j, (1 : ℤ)
      = ((univ.filter fun q : Fin n ↦ q ≤ j).card : ℤ) := by simp
    _ = (j.1 : ℤ) + 1 := by exact_mod_cast card_filter_le_fin j

end CornerSumAndBruhat

/-! ### 3. Bundled Bruhat posets and subposet order embeddings -/

/-- Bundled `m × n` **sign-restricted matrix** (`𝒮_{m,n}`), equipped with the Bruhat partial order
`A ≤ B ↔ BruhatLE A.toMatrix B.toMatrix`. -/
@[ext]
structure SignRestrictedMatrix (m n : ℕ) where
  /-- The underlying `m × n` integer matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) ℤ
  /-- Proof that the underlying matrix satisfies `IsSignRestricted`. -/
  isSignRestricted' : (IsSignRestricted toMatrix)

namespace SignRestrictedMatrix
variable {m n : ℕ}

/-- Coercion from `SignRestrictedMatrix m n` to `Matrix (Fin m) (Fin n) ℤ`. -/
instance instCoeOutMatrix : CoeOut (SignRestrictedMatrix m n) (Matrix (Fin m) (Fin n) ℤ) :=
  ⟨toMatrix⟩
/-- Entry evaluation coercion `(A : SignRestrictedMatrix m n) i j`. -/
instance instCoeFun : CoeFun (SignRestrictedMatrix m n) (fun _ ↦ Fin m → Fin n → ℤ) :=
  ⟨fun A ↦ A.toMatrix⟩
/-- The underlying matrix of `A : SignRestrictedMatrix m n` satisfies `IsSignRestricted`. -/
theorem isSignRestricted (A : SignRestrictedMatrix m n) : (IsSignRestricted A.toMatrix) :=
  A.isSignRestricted'
/-- Entrywise extensionality for `SignRestrictedMatrix m n`. -/
theorem ext_apply {A B : SignRestrictedMatrix m n} (h : ∀ i j, A i j = B i j) : A = B :=
  SignRestrictedMatrix.ext (Matrix.ext h)
/-- Decidable equality on `SignRestrictedMatrix m n`. -/
instance instDecidableEq : DecidableEq (SignRestrictedMatrix m n) :=
  fun A B ↦ decidable_of_iff (A.toMatrix = B.toMatrix) SignRestrictedMatrix.ext_iff.symm

/-- Canonical equivalence with bounded grids `Fin m × Fin n → Finset.Icc (-1 : ℤ) 1` satisfying
`IsSignRestricted`. -/
def equivBoundedGrid (m n : ℕ) :
    SignRestrictedMatrix m n ≃
      {f : Fin m × Fin n → Finset.Icc (-1 : ℤ) 1 //
        (IsSignRestricted (Matrix.of fun i j ↦ (f (i, j) : ℤ)))} where
  toFun A := ⟨fun p ↦ ⟨A p.1 p.2, mem_Icc.mpr ⟨A.isSignRestricted.entry_ge_neg_one p.1 p.2,
    A.isSignRestricted.entry_le_one p.1 p.2⟩⟩, A.isSignRestricted⟩
  invFun f := ⟨Matrix.of fun i j ↦ (f.1 (i, j) : ℤ), f.2⟩
  left_inv A := by ext i j; rfl
  right_inv f := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
/-- Finite enumeration of `SignRestrictedMatrix m n`. -/
instance instFintype : Fintype (SignRestrictedMatrix m n) :=
  Fintype.ofEquiv _ (equivBoundedGrid m n).symm
/-- The zero sign-restricted matrix `O_{m,n}`. -/
instance instZero : Zero (SignRestrictedMatrix m n) := ⟨⟨0, isSignRestricted_zero⟩⟩
@[simp, grind =] theorem zero_toMatrix : (0 : SignRestrictedMatrix m n).toMatrix = 0 := rfl
/-- Default inhabitant (`0`) of `SignRestrictedMatrix m n`. -/
instance instInhabited : Inhabited (SignRestrictedMatrix m n) := ⟨0⟩

/-- Bruhat partial order on `SignRestrictedMatrix m n`, given by
`A ≤ B ↔ BruhatLE A.toMatrix B.toMatrix`. -/
instance instPartialOrder : PartialOrder (SignRestrictedMatrix m n) where
  le A B := BruhatLE A.toMatrix B.toMatrix
  le_refl A := BruhatLE.refl A.toMatrix
  le_trans _ _ _ := BruhatLE.trans
  le_antisymm _ _ h₁ h₂ := SignRestrictedMatrix.ext (BruhatLE.antisymm h₁ h₂)
theorem le_def (A B : SignRestrictedMatrix m n) : A ≤ B ↔ BruhatLE A.1 B.1 := Iff.rfl
/-- Computable decidability of the Bruhat partial order on `SignRestrictedMatrix m n`. -/
instance instDecidableLE : DecidableLE (SignRestrictedMatrix m n) :=
  fun A B ↦ instDecidableBruhatLE A.toMatrix B.toMatrix

/-- The zero matrix `O_{m,n}` is the top element of `(SignRestrictedMatrix m n, ≤_B)`. -/
instance instOrderTop : OrderTop (SignRestrictedMatrix m n) where
  top := 0
  le_top A i j := by
    change (cornerSum (0 : Matrix (Fin m) (Fin n) ℤ)) i j ≤ (cornerSum A.toMatrix) i j
    rw [cornerSum_zero]; exact A.isSignRestricted.cornerSum_nonneg i j
@[simp, grind =] theorem top_eq_zero : (⊤ : SignRestrictedMatrix m n) = 0 := rfl

/-- `upsilonMatrix m n` is the bottom element of `(SignRestrictedMatrix m n, ≤_B)`. -/
instance instOrderBot : OrderBot (SignRestrictedMatrix m n) where
  bot := ⟨upsilonMatrix m n, isSignRestricted_upsilonMatrix m n⟩
  bot_le A i j := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact i.elim0
    · change (cornerSum A.toMatrix) i j ≤ (cornerSum (upsilonMatrix m n)) i j
      rw [cornerSum_upsilonMatrix_of_pos hm]; exact A.isSignRestricted.cornerSum_le i j
/-- Bounded order structure on `(SignRestrictedMatrix m n, ≤_B)`. -/
instance instBoundedOrder : BoundedOrder (SignRestrictedMatrix m n) :=
  { instOrderTop, instOrderBot with }
@[simp, grind =] theorem bot_toMatrix :
    (⊥ : SignRestrictedMatrix m n).toMatrix = upsilonMatrix m n := rfl

end SignRestrictedMatrix

/-- Bundled `m × n` **nonnegative sign-restricted matrix** (`𝒮⁺_{m,n}`), equipped with the Bruhat
partial order `A ≤ B ↔ BruhatLE A.toMatrix B.toMatrix`. -/
@[ext]
structure NonnegSignRestrictedMatrix (m n : ℕ) where
  /-- The underlying `m × n` integer matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) ℤ
  /-- Proof that the underlying matrix satisfies `IsNonnegSignRestricted`. -/
  isNonnegSignRestricted' : (IsNonnegSignRestricted toMatrix)

namespace NonnegSignRestrictedMatrix
variable {m n : ℕ}

/-- Coercion from `NonnegSignRestrictedMatrix m n` to `Matrix (Fin m) (Fin n) ℤ`. -/
instance instCoeOutMatrix :
    CoeOut (NonnegSignRestrictedMatrix m n) (Matrix (Fin m) (Fin n) ℤ) := ⟨toMatrix⟩
/-- Entry evaluation coercion `(A : NonnegSignRestrictedMatrix m n) i j`. -/
instance instCoeFun : CoeFun (NonnegSignRestrictedMatrix m n) (fun _ ↦ Fin m → Fin n → ℤ) :=
  ⟨fun A ↦ A.toMatrix⟩
/-- The underlying matrix of `A : NonnegSignRestrictedMatrix m n` satisfies
`IsNonnegSignRestricted`. -/
theorem isNonnegSignRestricted (A : NonnegSignRestrictedMatrix m n) :
    (IsNonnegSignRestricted A.toMatrix) := A.isNonnegSignRestricted'
/-- Entrywise extensionality for `NonnegSignRestrictedMatrix m n`. -/
theorem ext_apply {A B : NonnegSignRestrictedMatrix m n} (h : ∀ i j, A i j = B i j) : A = B :=
  NonnegSignRestrictedMatrix.ext (Matrix.ext h)
/-- Decidable equality on `NonnegSignRestrictedMatrix m n`. -/
instance instDecidableEq : DecidableEq (NonnegSignRestrictedMatrix m n) :=
  fun A B ↦ decidable_of_iff (A.toMatrix = B.toMatrix) NonnegSignRestrictedMatrix.ext_iff.symm

/-- Canonical equivalence with `{0, 1}` grids `Fin m × Fin n → Finset.Icc (0 : ℤ) 1` satisfying
`IsNonnegSignRestricted`. -/
def equivBoundedGrid (m n : ℕ) :
    NonnegSignRestrictedMatrix m n ≃
      {f : Fin m × Fin n → Finset.Icc (0 : ℤ) 1 //
        (IsNonnegSignRestricted (Matrix.of fun i j ↦ (f (i, j) : ℤ)))} where
  toFun A :=
    ⟨fun p ↦ ⟨A p.1 p.2, mem_Icc.mpr <| by
      rcases isZeroOneValued_iff.mp A.isNonnegSignRestricted.isZeroOneValued p.1 p.2 with h | h <;>
        exact ⟨by change 0 ≤ A.toMatrix p.1 p.2; omega,
          by change A.toMatrix p.1 p.2 ≤ 1; omega⟩⟩,
      A.isNonnegSignRestricted⟩
  invFun f := ⟨Matrix.of fun i j ↦ (f.1 (i, j) : ℤ), f.2⟩
  left_inv A := by ext i j; rfl
  right_inv f := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
/-- Finite enumeration of `NonnegSignRestrictedMatrix m n`. -/
instance instFintype : Fintype (NonnegSignRestrictedMatrix m n) :=
  Fintype.ofEquiv _ (equivBoundedGrid m n).symm

/-- Canonical bijection between bundled `NonnegSignRestrictedMatrix m n` and `SetMultichain m n`.
-/
def equivMultichain (m n : ℕ) : NonnegSignRestrictedMatrix m n ≃ SetMultichain m n :=
  { toFun := fun A ↦ nonnegSignRestrictedEquivMultichain m n ⟨A.toMatrix, A.isNonnegSignRestricted⟩
    invFun := fun X ↦
      ⟨((nonnegSignRestrictedEquivMultichain m n).symm X).1,
        ((nonnegSignRestrictedEquivMultichain m n).symm X).2⟩
    left_inv := fun A ↦ NonnegSignRestrictedMatrix.ext <| congrArg Subtype.val <|
      (nonnegSignRestrictedEquivMultichain m n).left_inv ⟨A.toMatrix, A.isNonnegSignRestricted⟩
    right_inv := fun X ↦ (nonnegSignRestrictedEquivMultichain m n).right_inv X }

/-- The zero nonnegative sign-restricted matrix `O_{m,n}`. -/
instance instZero : Zero (NonnegSignRestrictedMatrix m n) := ⟨⟨0, isNonnegSignRestricted_zero⟩⟩
@[simp, grind =] theorem zero_toMatrix : (0 : NonnegSignRestrictedMatrix m n).toMatrix = 0 := rfl
/-- Default inhabitant (`0`) of `NonnegSignRestrictedMatrix m n`. -/
instance instInhabited : Inhabited (NonnegSignRestrictedMatrix m n) := ⟨0⟩
/-- Inclusion of `NonnegSignRestrictedMatrix m n` into `SignRestrictedMatrix m n`. -/
def toSignRestricted (A : NonnegSignRestrictedMatrix m n) : SignRestrictedMatrix m n :=
  ⟨A.toMatrix, A.isNonnegSignRestricted.isSignRestricted⟩
@[simp, grind =] theorem toSignRestricted_toMatrix (A : NonnegSignRestrictedMatrix m n) :
    A.toSignRestricted.toMatrix = A.toMatrix := rfl
@[simp, grind =] theorem toSignRestricted_zero :
    (0 : NonnegSignRestrictedMatrix m n).toSignRestricted = 0 := rfl

/-- Bruhat partial order on `NonnegSignRestrictedMatrix m n`, given by
`A ≤ B ↔ BruhatLE A.toMatrix B.toMatrix`. -/
instance instPartialOrder : PartialOrder (NonnegSignRestrictedMatrix m n) where
  le A B := BruhatLE A.toMatrix B.toMatrix
  le_refl A := BruhatLE.refl A.toMatrix
  le_trans _ _ _ := BruhatLE.trans
  le_antisymm _ _ h₁ h₂ := NonnegSignRestrictedMatrix.ext (BruhatLE.antisymm h₁ h₂)
theorem le_def (A B : NonnegSignRestrictedMatrix m n) : A ≤ B ↔ BruhatLE A.1 B.1 := Iff.rfl
/-- Computable decidability of the Bruhat partial order on `NonnegSignRestrictedMatrix m n`. -/
instance instDecidableLE : DecidableLE (NonnegSignRestrictedMatrix m n) :=
  fun A B ↦ instDecidableBruhatLE A.toMatrix B.toMatrix

/-- Order embedding `(𝒮⁺_{m,n}, ≤_B) ↪o (𝒮_{m,n}, ≤_B)` induced by matrix inclusion. -/
def toSignRestrictedOrderEmbedding :
    NonnegSignRestrictedMatrix m n ↪o SignRestrictedMatrix m n where
  toFun := toSignRestricted
  inj' _ _ h := NonnegSignRestrictedMatrix.ext (congrArg SignRestrictedMatrix.toMatrix h)
  map_rel_iff' := Iff.rfl
@[simp, grind =] theorem toSignRestrictedOrderEmbedding_apply
    (A : NonnegSignRestrictedMatrix m n) :
    toSignRestrictedOrderEmbedding A = A.toSignRestricted := rfl

/-- The zero matrix `O_{m,n}` is the top element of `(NonnegSignRestrictedMatrix m n, ≤_B)`. -/
instance instOrderTop : OrderTop (NonnegSignRestrictedMatrix m n) where
  top := 0
  le_top A := toSignRestrictedOrderEmbedding.map_rel_iff.mp (le_top (a := A.toSignRestricted))
@[simp, grind =] theorem top_eq_zero : (⊤ : NonnegSignRestrictedMatrix m n) = 0 := rfl

/-- `upsilonMatrix m n` is the bottom element of `(NonnegSignRestrictedMatrix m n, ≤_B)`. -/
instance instOrderBot : OrderBot (NonnegSignRestrictedMatrix m n) where
  bot := ⟨upsilonMatrix m n, isNonnegSignRestricted_upsilonMatrix m n⟩
  bot_le A := toSignRestrictedOrderEmbedding.map_rel_iff.mp (bot_le (a := A.toSignRestricted))
/-- Bounded order structure on `(NonnegSignRestrictedMatrix m n, ≤_B)`. -/
instance instBoundedOrder : BoundedOrder (NonnegSignRestrictedMatrix m n) :=
  { instOrderTop, instOrderBot with }
@[simp, grind =] theorem bot_toMatrix :
    (⊥ : NonnegSignRestrictedMatrix m n).toMatrix = upsilonMatrix m n := rfl
@[simp, grind =] theorem toSignRestricted_bot :
    (⊥ : NonnegSignRestrictedMatrix m n).toSignRestricted = ⊥ := rfl

end NonnegSignRestrictedMatrix

/-- Bundled `m × n` integer **subpermutation matrix** (`𝒫*_{m,n}`), equipped with the Bruhat
partial order `A ≤ B ↔ BruhatLE A.toMatrix B.toMatrix`. -/
@[ext]
structure SubpermutationMatrix (m n : ℕ) where
  /-- The underlying `m × n` integer matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) ℤ
  /-- Proof that the underlying matrix satisfies `IsSubpermutationMatrix`. -/
  isSubpermutationMatrix' : (IsSubpermutationMatrix toMatrix)

namespace SubpermutationMatrix
variable {m n : ℕ}

/-- Coercion from `SubpermutationMatrix m n` to `Matrix (Fin m) (Fin n) ℤ`. -/
instance instCoeOutMatrix : CoeOut (SubpermutationMatrix m n) (Matrix (Fin m) (Fin n) ℤ) :=
  ⟨toMatrix⟩
/-- Entry evaluation coercion `(A : SubpermutationMatrix m n) i j`. -/
instance instCoeFun : CoeFun (SubpermutationMatrix m n) (fun _ ↦ Fin m → Fin n → ℤ) :=
  ⟨fun A ↦ A.toMatrix⟩
/-- The underlying matrix of `A : SubpermutationMatrix m n` satisfies
`IsSubpermutationMatrix`. -/
theorem isSubpermutationMatrix (A : SubpermutationMatrix m n) :
    (IsSubpermutationMatrix A.toMatrix) := A.isSubpermutationMatrix'
/-- Entrywise extensionality for `SubpermutationMatrix m n`. -/
theorem ext_apply {A B : SubpermutationMatrix m n} (h : ∀ i j, A i j = B i j) : A = B :=
  SubpermutationMatrix.ext (Matrix.ext h)
/-- Decidable equality on `SubpermutationMatrix m n`. -/
instance instDecidableEq : DecidableEq (SubpermutationMatrix m n) :=
  fun A B ↦ decidable_of_iff (A.toMatrix = B.toMatrix) SubpermutationMatrix.ext_iff.symm

/-- Bundled subpermutation matrix associated with a partial bijection `f : Fin m ≃. Fin n`. -/
def ofPEquiv (f : Fin m ≃. Fin n) : SubpermutationMatrix m n := ⟨f.toMatrix, ⟨f, rfl⟩⟩
@[simp, grind =] theorem ofPEquiv_toMatrix (f : Fin m ≃. Fin n) :
    (ofPEquiv f).toMatrix = f.toMatrix := rfl

/-- Canonical equivalence with `{0, 1}` grids `Fin m × Fin n → Finset.Icc (0 : ℤ) 1` satisfying
`IsSubpermutationMatrix`. -/
def equivBoundedGrid (m n : ℕ) :
    SubpermutationMatrix m n ≃
      {f : Fin m × Fin n → Finset.Icc (0 : ℤ) 1 //
        (IsSubpermutationMatrix (Matrix.of fun i j ↦ (f (i, j) : ℤ)))} where
  toFun A :=
    ⟨fun p ↦ ⟨A p.1 p.2, mem_Icc.mpr <| by
      have h01 := isZeroOneValued_iff.mp A.isSubpermutationMatrix.isNonnegSignRestricted.2
      rcases h01 p.1 p.2 with h | h <;>
        exact ⟨by change 0 ≤ A.toMatrix p.1 p.2; omega,
          by change A.toMatrix p.1 p.2 ≤ 1; omega⟩⟩,
      A.isSubpermutationMatrix⟩
  invFun f := ⟨Matrix.of fun i j ↦ (f.1 (i, j) : ℤ), f.2⟩
  left_inv A := by ext i j; rfl
  right_inv f := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
/-- Finite enumeration of `SubpermutationMatrix m n`. -/
instance instFintype : Fintype (SubpermutationMatrix m n) :=
  Fintype.ofEquiv _ (equivBoundedGrid m n).symm
/-- The zero subpermutation matrix `O_{m,n}`. -/
instance instZero : Zero (SubpermutationMatrix m n) := ⟨⟨0, isSubpermutationMatrix_zero⟩⟩
@[simp, grind =] theorem zero_toMatrix : (0 : SubpermutationMatrix m n).toMatrix = 0 := rfl
/-- Default inhabitant (`0`) of `SubpermutationMatrix m n`. -/
instance instInhabited : Inhabited (SubpermutationMatrix m n) := ⟨0⟩

/-- Inclusion of `SubpermutationMatrix m n` into `NonnegSignRestrictedMatrix m n`. -/
def toNonnegSignRestricted (A : SubpermutationMatrix m n) : NonnegSignRestrictedMatrix m n :=
  ⟨A.toMatrix, A.isSubpermutationMatrix.isNonnegSignRestricted⟩
@[simp, grind =] theorem toNonnegSignRestricted_toMatrix (A : SubpermutationMatrix m n) :
    A.toNonnegSignRestricted.toMatrix = A.toMatrix := rfl
/-- Inclusion of `SubpermutationMatrix m n` into `SignRestrictedMatrix m n`. -/
def toSignRestricted (A : SubpermutationMatrix m n) : SignRestrictedMatrix m n :=
  ⟨A.toMatrix, A.isSubpermutationMatrix.isSignRestricted⟩
@[simp, grind =] theorem toSignRestricted_toMatrix (A : SubpermutationMatrix m n) :
    A.toSignRestricted.toMatrix = A.toMatrix := rfl

/-- Bruhat partial order on `SubpermutationMatrix m n`, given by
`A ≤ B ↔ BruhatLE A.toMatrix B.toMatrix`. -/
instance instPartialOrder : PartialOrder (SubpermutationMatrix m n) where
  le A B := BruhatLE A.toMatrix B.toMatrix
  le_refl A := BruhatLE.refl A.toMatrix
  le_trans _ _ _ := BruhatLE.trans
  le_antisymm _ _ h₁ h₂ := SubpermutationMatrix.ext (BruhatLE.antisymm h₁ h₂)
theorem le_def (A B : SubpermutationMatrix m n) : A ≤ B ↔ BruhatLE A.1 B.1 := Iff.rfl
/-- Computable decidability of the Bruhat partial order on `SubpermutationMatrix m n`. -/
instance instDecidableLE : DecidableLE (SubpermutationMatrix m n) :=
  fun A B ↦ instDecidableBruhatLE A.toMatrix B.toMatrix

/-- Order embedding `(𝒫*_{m,n}, ≤_B) ↪o (𝒮⁺_{m,n}, ≤_B)` induced by matrix inclusion. -/
def toNonnegSignRestrictedOrderEmbedding :
    SubpermutationMatrix m n ↪o NonnegSignRestrictedMatrix m n where
  toFun := toNonnegSignRestricted
  inj' _ _ h := SubpermutationMatrix.ext (congrArg NonnegSignRestrictedMatrix.toMatrix h)
  map_rel_iff' := Iff.rfl
@[simp, grind =] theorem toNonnegSignRestrictedOrderEmbedding_apply
    (A : SubpermutationMatrix m n) :
    toNonnegSignRestrictedOrderEmbedding A = A.toNonnegSignRestricted := rfl

/-- Order embedding `(𝒫*_{m,n}, ≤_B) ↪o (𝒮_{m,n}, ≤_B)` induced by matrix inclusion. -/
def toSignRestrictedOrderEmbedding :
    SubpermutationMatrix m n ↪o SignRestrictedMatrix m n where
  toFun := toSignRestricted
  inj' _ _ h := SubpermutationMatrix.ext (congrArg SignRestrictedMatrix.toMatrix h)
  map_rel_iff' := Iff.rfl
@[simp, grind =] theorem toSignRestrictedOrderEmbedding_apply (A : SubpermutationMatrix m n) :
    toSignRestrictedOrderEmbedding A = A.toSignRestricted := rfl

/-- The zero matrix `O_{m,n}` is the top element of `(SubpermutationMatrix m n, ≤_B)`. -/
instance instOrderTop : OrderTop (SubpermutationMatrix m n) where
  top := 0
  le_top A := toSignRestrictedOrderEmbedding.map_rel_iff.mp (le_top (a := A.toSignRestricted))
@[simp, grind =] theorem top_eq_zero : (⊤ : SubpermutationMatrix m n) = 0 := rfl

end SubpermutationMatrix

/-- Bundled `n × n` integer **permutation matrix** (`𝒫_n`), equipped with the Bruhat partial order
`A ≤ B ↔ BruhatLE A.toMatrix B.toMatrix`. -/
@[ext]
structure IntPermutationMatrix (n : ℕ) where
  /-- The underlying `n × n` integer matrix. -/
  toMatrix : Matrix (Fin n) (Fin n) ℤ
  /-- Proof that the underlying matrix satisfies `Matrix.IsPermutationMatrix`. -/
  isPermutationMatrix' : toMatrix.IsPermutationMatrix

namespace IntPermutationMatrix
variable {n : ℕ}

/-- Coercion from `IntPermutationMatrix n` to `Matrix (Fin n) (Fin n) ℤ`. -/
instance instCoeOutMatrix : CoeOut (IntPermutationMatrix n) (Matrix (Fin n) (Fin n) ℤ) :=
  ⟨toMatrix⟩
/-- Entry evaluation coercion `(A : IntPermutationMatrix n) i j`. -/
instance instCoeFun : CoeFun (IntPermutationMatrix n) (fun _ ↦ Fin n → Fin n → ℤ) :=
  ⟨fun A ↦ A.toMatrix⟩
/-- The underlying matrix of `A : IntPermutationMatrix n` satisfies `Matrix.IsPermutationMatrix`.
-/
theorem isPermutationMatrix (A : IntPermutationMatrix n) : A.toMatrix.IsPermutationMatrix :=
  A.isPermutationMatrix'
/-- Entrywise extensionality for `IntPermutationMatrix n`. -/
theorem ext_apply {A B : IntPermutationMatrix n} (h : ∀ i j, A i j = B i j) : A = B :=
  IntPermutationMatrix.ext (Matrix.ext h)
/-- Decidable equality on `IntPermutationMatrix n`. -/
instance instDecidableEq : DecidableEq (IntPermutationMatrix n) :=
  fun A B ↦ decidable_of_iff (A.toMatrix = B.toMatrix) IntPermutationMatrix.ext_iff.symm

/-- Bundled `n × n` integer permutation matrix associated with `σ : Equiv.Perm (Fin n)`. -/
def ofPerm (σ : Equiv.Perm (Fin n)) : IntPermutationMatrix n := ⟨σ.permMatrix ℤ, ⟨σ, rfl⟩⟩
@[simp, grind =] theorem ofPerm_toMatrix (σ : Equiv.Perm (Fin n)) :
    (ofPerm σ).toMatrix = σ.permMatrix ℤ := rfl

/-- Canonical equivalence with `{0, 1}` grids `Fin n × Fin n → Finset.Icc (0 : ℤ) 1` satisfying
`IsPermutationMatrix`. -/
def equivBoundedGrid (n : ℕ) :
    IntPermutationMatrix n ≃
      {f : Fin n × Fin n → Finset.Icc (0 : ℤ) 1 //
        (Matrix.of fun i j ↦ (f (i, j) : ℤ)).IsPermutationMatrix} where
  toFun A :=
    ⟨fun p ↦ ⟨A p.1 p.2, mem_Icc.mpr <| by
      have h01 := isZeroOneValued_iff.mp
        (isNonnegSignRestricted_of_isPermutationMatrix A.isPermutationMatrix).2
      rcases h01 p.1 p.2 with h | h <;>
        exact ⟨by change 0 ≤ A.toMatrix p.1 p.2; omega,
          by change A.toMatrix p.1 p.2 ≤ 1; omega⟩⟩,
      A.isPermutationMatrix⟩
  invFun f := ⟨Matrix.of fun i j ↦ (f.1 (i, j) : ℤ), f.2⟩
  left_inv A := by ext i j; rfl
  right_inv f := Subtype.ext (funext fun ⟨_, _⟩ ↦ rfl)
/-- Finite enumeration of `IntPermutationMatrix n`. -/
instance instFintype : Fintype (IntPermutationMatrix n) :=
  Fintype.ofEquiv _ (equivBoundedGrid n).symm
/-- The identity permutation matrix `I_n`. -/
instance instOne : One (IntPermutationMatrix n) := ⟨⟨1, isPermutationMatrix_one⟩⟩
@[simp, grind =] theorem one_toMatrix : (1 : IntPermutationMatrix n).toMatrix = 1 := rfl
/-- Default inhabitant (`1`) of `IntPermutationMatrix n`. -/
instance instInhabited : Inhabited (IntPermutationMatrix n) := ⟨1⟩

/-- Inclusion of `IntPermutationMatrix n` into `SubpermutationMatrix n n`. -/
def toSubpermutation (A : IntPermutationMatrix n) : SubpermutationMatrix n n :=
  ⟨A.toMatrix, (isSubpermutationMatrix_of_isPermutationMatrix A.isPermutationMatrix)⟩
@[simp, grind =] theorem toSubpermutation_toMatrix (A : IntPermutationMatrix n) :
    A.toSubpermutation.toMatrix = A.toMatrix := rfl
/-- Inclusion of `IntPermutationMatrix n` into `NonnegSignRestrictedMatrix n n`. -/
def toNonnegSignRestricted (A : IntPermutationMatrix n) : NonnegSignRestrictedMatrix n n :=
  ⟨A.toMatrix, (isNonnegSignRestricted_of_isPermutationMatrix A.isPermutationMatrix)⟩
@[simp, grind =] theorem toNonnegSignRestricted_toMatrix (A : IntPermutationMatrix n) :
    A.toNonnegSignRestricted.toMatrix = A.toMatrix := rfl
/-- Inclusion of `IntPermutationMatrix n` into `SignRestrictedMatrix n n`. -/
def toSignRestricted (A : IntPermutationMatrix n) : SignRestrictedMatrix n n :=
  ⟨A.toMatrix, (isSignRestricted_of_isPermutationMatrix A.isPermutationMatrix)⟩
@[simp, grind =] theorem toSignRestricted_toMatrix (A : IntPermutationMatrix n) :
    A.toSignRestricted.toMatrix = A.toMatrix := rfl

/-- Bruhat partial order on `IntPermutationMatrix n`, given by
`A ≤ B ↔ BruhatLE A.toMatrix B.toMatrix`. -/
instance instPartialOrder : PartialOrder (IntPermutationMatrix n) where
  le A B := BruhatLE A.toMatrix B.toMatrix
  le_refl A := BruhatLE.refl A.toMatrix
  le_trans _ _ _ := BruhatLE.trans
  le_antisymm _ _ h₁ h₂ := IntPermutationMatrix.ext (BruhatLE.antisymm h₁ h₂)
theorem le_def (A B : IntPermutationMatrix n) : A ≤ B ↔ BruhatLE A.1 B.1 := Iff.rfl
/-- Computable decidability of the Bruhat partial order on `IntPermutationMatrix n`. -/
instance instDecidableLE : DecidableLE (IntPermutationMatrix n) :=
  fun A B ↦ instDecidableBruhatLE A.toMatrix B.toMatrix

/-- Order embedding `(𝒫_n, ≤_B) ↪o (𝒫*_{n,n}, ≤_B)` induced by matrix inclusion. -/
def toSubpermutationOrderEmbedding : IntPermutationMatrix n ↪o SubpermutationMatrix n n where
  toFun := toSubpermutation
  inj' _ _ h := IntPermutationMatrix.ext (congrArg SubpermutationMatrix.toMatrix h)
  map_rel_iff' := Iff.rfl
@[simp, grind =] theorem toSubpermutationOrderEmbedding_apply (A : IntPermutationMatrix n) :
    toSubpermutationOrderEmbedding A = A.toSubpermutation := rfl

/-- Order embedding `(𝒫_n, ≤_B) ↪o (𝒮⁺_{n,n}, ≤_B)` induced by matrix inclusion. -/
def toNonnegSignRestrictedOrderEmbedding :
    IntPermutationMatrix n ↪o NonnegSignRestrictedMatrix n n where
  toFun := toNonnegSignRestricted
  inj' _ _ h := IntPermutationMatrix.ext (congrArg NonnegSignRestrictedMatrix.toMatrix h)
  map_rel_iff' := Iff.rfl
@[simp, grind =] theorem toNonnegSignRestrictedOrderEmbedding_apply (A : IntPermutationMatrix n) :
    toNonnegSignRestrictedOrderEmbedding A = A.toNonnegSignRestricted := rfl

/-- Order embedding `(𝒫_n, ≤_B) ↪o (𝒮_{n,n}, ≤_B)` induced by matrix inclusion. -/
def toSignRestrictedOrderEmbedding : IntPermutationMatrix n ↪o SignRestrictedMatrix n n where
  toFun := toSignRestricted
  inj' _ _ h := IntPermutationMatrix.ext (congrArg SignRestrictedMatrix.toMatrix h)
  map_rel_iff' := Iff.rfl
@[simp, grind =] theorem toSignRestrictedOrderEmbedding_apply (A : IntPermutationMatrix n) :
    toSignRestrictedOrderEmbedding A = A.toSignRestricted := rfl

end IntPermutationMatrix

/-- When `0 < m`, the bundled bottom sign-restricted matrix `Υ_{m,n}` (`upsilonSRM m n hm`) with all
`1`s in row `⟨0, hm⟩` and `0`s elsewhere. -/
def upsilonSRM (m n : ℕ) (hm : 0 < m) : SignRestrictedMatrix m n :=
  ⟨Matrix.of fun i _ ↦ if i = ⟨0, hm⟩ then 1 else 0, by
    have heq : (Matrix.of fun (i : Fin m) (_ : Fin n) ↦ if i = ⟨0, hm⟩ then (1 : ℤ) else 0) =
        upsilonMatrix m n := by ext i j; simp [Fin.ext_iff]
    rw [heq]; exact isSignRestricted_upsilonMatrix m n⟩

/-- Underlying matrix of `upsilonSRM m n hm` equals `upsilonMatrix m n`. -/
@[grind =] theorem upsilonSRM_toMatrix (m n : ℕ) (hm : 0 < m) :
    (upsilonSRM m n hm).toMatrix = upsilonMatrix m n := by
  ext i j; simp [upsilonSRM, Fin.ext_iff]
@[simp, grind =] theorem upsilonSRM_eq_bot (m n : ℕ) (hm : 0 < m) :
    upsilonSRM m n hm = ⊥ := SignRestrictedMatrix.ext (upsilonSRM_toMatrix m n hm)

/-- `upsilonSRM m n hm` is the minimum element of `(SignRestrictedMatrix m n, ≤_B)`. -/
theorem upsilonSRM_le {m n : ℕ} (hm : 0 < m) (A : SignRestrictedMatrix m n) :
    upsilonSRM m n hm ≤ A := by rw [upsilonSRM_eq_bot]; exact bot_le

private lemma sum_fin_add_one_eq_choose (n : ℕ) :
    ∑ j : Fin n, (j.1 + 1) = Nat.choose (n + 1) 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
    rw [ih, Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]

/-- For `0 < m`, the sum of all entries of `Σ(Υ_{m,n})` equals `m * C(n + 1, 2)`. -/
theorem sum_cornerSum_upsilonSRM (m n : ℕ) (hm : 0 < m) :
    ∑ i, ∑ j, (cornerSum (upsilonSRM m n hm).1) i j = m * Nat.choose (n + 1) 2 := by
  have h1 : (upsilonSRM m n hm).1 = upsilonMatrix m n := upsilonSRM_toMatrix m n hm
  rw [h1]; simp_rw [cornerSum_upsilonMatrix_of_pos hm]
  have hrow : (∑ j : Fin n, ((j.1 : ℤ) + 1)) = (Nat.choose (n + 1) 2 : ℤ) := by
    exact_mod_cast sum_fin_add_one_eq_choose n
  simp [hrow]

/-- For `0 < n`, the zero matrix `O_{n,n}` is not a permutation matrix. -/
theorem not_isPermutationMatrix_zero {n : ℕ} (hn : 0 < n) :
    ¬ (0 : Matrix (Fin n) (Fin n) ℤ).IsPermutationMatrix := by
  rw [isPermutationMatrix_int_iff]
  rintro ⟨_, hrow, _⟩
  have h0 := hrow ⟨0, hn⟩; simp at h0

/-- For `0 < m` and `2 ≤ n`, `upsilonMatrix m n` is not a subpermutation matrix, since row `0` has
row sum `n ≥ 2`. -/
theorem not_isSubpermutationMatrix_upsilonMatrix {m n : ℕ} (hm : 0 < m) (hn : 2 ≤ n) :
    ¬ (IsSubpermutationMatrix (upsilonMatrix m n)) := by
  rw [isSubpermutationMatrix_int_iff]
  rintro ⟨_, hrow, _⟩
  have h0 := hrow ⟨0, hm⟩
  rw [rowSum_apply] at h0
  simp only [upsilonMatrix_apply, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h0
  omega

end Papers.arxiv_2101_04150
