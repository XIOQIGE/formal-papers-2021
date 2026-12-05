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

public import Papers.arxiv_2101_04150.BruhatInterchange

/-!
# Four-Operation Bruhat Poset Paths and Cover Relations in $\mathcal{S}^+_{m,n}$

Column-code characterization, four-operation Bruhat paths, and cover relations for the Bruhat
partial order $\le_B$ on nonnegative sign-restricted matrices $\mathcal{S}^+_{m,n}$,
formalizing lines 1077--1151 of Section 4 of Brualdi and Dahl (2021):

1. **Column-code bijection and four-operation Bruhat decomposition on $\mathcal{S}^+_{m,n}$
   (`NonnegSignRestrictedMatrix.colCode`, `NonnegSRMBruhatStep`,
   `le_iff_reflTransGen_nonnegSRMBruhatStep`,
   `exists_monotone_nonnegSRMBruhatStep_chain`)**: encoding each column $j$ of
   $M \in \mathcal{S}^+_{m,n}$ by its unique row index $i \in \mathrm{Fin}(m + 1)$ of $1$
   (or $m$ when column $j$ is zero), proving $A \le_B C$ in $\mathcal{S}^+_{m,n}$ if and
   only if $A$ is obtained from $C$ by operations `(i)`--`(iv)`, and constructing an explicit
   strictly monotone chain $A = K_p <_B K_{p-1} <_B \cdots <_B K_0 = C$.
2. **Cover relations in $(\mathcal{S}^+_{m,n}, \le_B)$, errata disproof, and sharp repair
   (`IsPaperBruhatCoverOp`, `IsPaperBruhatCoverOp.covBy`,
   `covBy_bruhatCoverCounterexample`, `NonnegSignRestrictedMatrix.covBy_iff`)**:
   proving that the paper's operations `(i)`--`(iii)` characterize steps increasing
   $\sum_{i,j} \Sigma_{i,j}$ by $+1$ and hence are sufficient for $A$ to cover $C$,
   disproving necessity on $2 \times 2$ via
   $A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ covering
   $C = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$ ($\Delta \sum \Sigma = 2$), and
   proving the exact sharp `iff` characterization of `CovBy C A` in terms of `colCode`.

## Main declarations

* Column codes and four-operation Bruhat paths on $\mathcal{S}^+_{m,n}$:
  `NonnegSignRestrictedMatrix.colCode`, `NonnegSignRestrictedMatrix.colCode_def`,
  `NonnegSignRestrictedMatrix.colCode_eq_castSucc_iff`,
  `NonnegSignRestrictedMatrix.colCode_eq_last_iff`,
  `NonnegSignRestrictedMatrix.apply_eq_ite_colCode`,
  `NonnegSignRestrictedMatrix.forall_apply_eq_ite_iff_colCode`,
  `NonnegSignRestrictedMatrix.ofColCode`, `NonnegSignRestrictedMatrix.ofColCode_def`,
  `NonnegSignRestrictedMatrix.colCodeEquiv`,
  `NonnegSignRestrictedMatrix.cornerSum_eq_sum_colCode`, `NonnegSRMBruhatStep`,
  `nonnegSRMBruhatStep_def`, `nonnegSRMBruhatStep_iff`,
  `nonnegSRMBruhatStep_iff_colCode`, `NonnegSRMBruhatStep.le`,
  `NonnegSRMBruhatStep.sum_cornerSum_lt`, `NonnegSRMBruhatStep.lt`,
  `le_iff_reflTransGen_nonnegSRMBruhatStep`,
  `exists_monotone_nonnegSRMBruhatStep_chain`.
* Cover relations in $(\mathcal{S}^+_{m,n}, \le_B)$: `IsPaperBruhatCoverOp`,
  `isPaperBruhatCoverOp_def`, `isPaperBruhatCoverOp_iff`,
  `isPaperBruhatCoverOp_iff_nonnegSRMBruhatStep_and_sum_cornerSum_eq`,
  `IsPaperBruhatCoverOp.sum_cornerSum_eq`, `IsPaperBruhatCoverOp.covBy`,
  `bruhatCoverCounterexampleTop`, `bruhatCoverCounterexampleBot`,
  `covBy_bruhatCoverCounterexample`, `not_forall_covBy_iff_isPaperBruhatCoverOp`,
  `NonnegSignRestrictedMatrix.covBy_iff`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04150v1`), Section 4
(``,
lines 1077--1151):
* Theorem 4.7 (``, lines 1077--1120) and algorithmic chain remark
  (lines 1124--1130): `NonnegSRMBruhatStep`,
  `le_iff_reflTransGen_nonnegSRMBruhatStep`,
  `exists_monotone_nonnegSRMBruhatStep_chain`.
* Corollary 4.8 (``, lines 1136--1150): `IsPaperBruhatCoverOp`,
  `isPaperBruhatCoverOp_iff_nonnegSRMBruhatStep_and_sum_cornerSum_eq`,
  `IsPaperBruhatCoverOp.covBy`, `covBy_bruhatCoverCounterexample`,
  `not_forall_covBy_iff_isPaperBruhatCoverOp`,
  `NonnegSignRestrictedMatrix.covBy_iff`.

## Formalization Notes

* **Corollary 4.8 (``, lines 1136--1150)**: Corollary 4.8 claims that $A$
  covers $C$ in $(\mathcal{S}^+_{m,n}, \le_B)$ if and only if $C$ is obtained from $A$ by one of
  operations `(i)`--`(iii)` (`IsPaperBruhatCoverOp`). As proved in
  `isPaperBruhatCoverOp_iff_nonnegSRMBruhatStep_and_sum_cornerSum_eq`, `(i)`--`(iii)` are
  precisely the Theorem 4.7 steps satisfying $\sum \Sigma(C) = \sum \Sigma(A) + 1$, so
  sufficiency `(⇐)` holds (`IsPaperBruhatCoverOp.covBy`). However,
  $(\mathcal{S}^+_{m,n}, \le_B)$ is not graded by $\sum \Sigma$: on $2 \times 2$,
  $A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$ covers
  $C = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$ with
  $\sum \Sigma(C) - \sum \Sigma(A) = 4 - 2 = 2 \ne 1$ (their unique intermediate matrix in
  $\mathcal{S}_{2,2}$ is $\begin{bmatrix} 0 & 1 \\ 1 & -1 \end{bmatrix} \notin
  \mathcal{S}^+_{2,2}$), refuting necessity `(⇒)` (`covBy_bruhatCoverCounterexample`,
  `not_forall_covBy_iff_isPaperBruhatCoverOp`). The exact sharp `iff` characterization of
  all covers in $(\mathcal{S}^+_{m,n}, \le_B)$ is proved in
  `NonnegSignRestrictedMatrix.covBy_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2101_04150

open Finset Relation Matrix

private lemma sum_ite_val_Ico_fin {k a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    (∑ x : Fin k, if a ≤ x.1 ∧ x.1 < b then (1 : ℤ) else 0) = (b : ℤ) - (a : ℤ) := by
  have hlt_sum (c : ℕ) (hck : c ≤ k) :
      (∑ x : Fin k, if x.1 < c then (1 : ℤ) else 0) = (c : ℤ) := by
    rw [sum_boole]
    have hbij : univ.filter (fun x : Fin k ↦ x.1 < c) = univ.map (Fin.castLEEmb hck) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
    rw [hbij, card_map, card_fin]
  have hpt : ∀ x : Fin k, (if a ≤ x.1 ∧ x.1 < b then (1 : ℤ) else 0) =
      (if x.1 < b then 1 else 0) - (if x.1 < a then 1 else 0) := fun x ↦ by
    by_cases h1 : a ≤ x.1 <;> by_cases h2 : x.1 < b <;> by_cases h3 : x.1 < a <;>
      simp only [h1, h2, h3, and_self, and_false, false_and, ↓reduceIte] <;> omega
  simp_rw [hpt, sum_sub_distrib, hlt_sum b hbk, hlt_sum a (le_trans hab hbk)]

private lemma sum_rect_indicator {m n a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (ham : a₂ ≤ m) (hb : b₁ ≤ b₂) (hbn : b₂ ≤ n) (f : Fin m → Fin n → ℤ)
    (hf : ∀ i j, f i j = if (a₁ ≤ i.1 ∧ i.1 < a₂) ∧ (b₁ ≤ j.1 ∧ j.1 < b₂) then 1 else 0) :
    ∑ i : Fin m, ∑ j : Fin n, f i j = ((a₂ : ℤ) - (a₁ : ℤ)) * ((b₂ : ℤ) - (b₁ : ℤ)) := by
  have hrow (i : Fin m) : (∑ j : Fin n, f i j) =
      (if a₁ ≤ i.1 ∧ i.1 < a₂ then (1 : ℤ) else 0) * ((b₂ : ℤ) - (b₁ : ℤ)) := by
    by_cases hi : a₁ ≤ i.1 ∧ i.1 < a₂
    · have hpt : ∀ j : Fin n, f i j = if b₁ ≤ j.1 ∧ j.1 < b₂ then 1 else 0 := fun j ↦ by
        rw [hf i j]; simp only [hi, true_and]
      simp_rw [hpt, ite_eq_left_iff.mpr (fun h ↦ absurd hi h), one_mul]
      exact sum_ite_val_Ico_fin hb hbn
    · have hpt : ∀ j : Fin n, f i j = 0 := fun j ↦ by rw [hf i j]; simp [hi]
      simp [hpt, hi]
  simp_rw [hrow, ← sum_mul]
  exact congrArg (· * ((b₂ : ℤ) - (b₁ : ℤ))) (sum_ite_val_Ico_fin ha ham)

/-! ### 1. Column-code bijection and four-operation Bruhat paths on `𝒮⁺_{m,n}` -/

section NonnegSRMBruhatOperations

namespace NonnegSignRestrictedMatrix

variable {m n : ℕ}

private lemma eq_of_apply_eq_one (M : NonnegSignRestrictedMatrix m n) {i₁ i₂ : Fin m} {j : Fin n}
    (h₁ : M i₁ j = 1) (h₂ : M i₂ j = 1) : i₁ = i₂ := by
  by_contra hne
  have h01 := isZeroOneValued_iff.mp M.isNonnegSignRestricted.isZeroOneValued
  have hnn : ∀ p : Fin m, 0 ≤ M p j := fun p ↦ by rcases h01 p j with h | h <;> omega
  have h2 : (2 : ℤ) ≤ M.toMatrix.colSum j := by
    rw [colSum_apply]
    calc (2 : ℤ) = ∑ p ∈ ({i₁, i₂} : Finset (Fin m)), M p j := by
          rw [sum_pair hne, h₁, h₂]; norm_num
      _ ≤ ∑ p : Fin m, M p j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ ↦ hnn p
  have hle1 := M.isNonnegSignRestricted.isSignRestricted.colSum_le_one j; omega

/-- Augmented row-index code `colCode M j : Fin (m + 1)` of column `j` in
`M : NonnegSignRestrictedMatrix m n`: equal to `i.castSucc` when `M i j = 1`, and `Fin.last m` when
column `j` is a zero column. -/
def colCode (M : NonnegSignRestrictedMatrix m n) (j : Fin n) : Fin (m + 1) :=
  if h : ∃ i : Fin m, M i j = 1 then
    ((univ.filter fun i : Fin m ↦ M i j = 1).min'
      (let ⟨i, hi⟩ := h; ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩)).castSucc
  else
    Fin.last m

theorem colCode_def (M : NonnegSignRestrictedMatrix m n) (j : Fin n) :
    M.colCode j =
      if h : ∃ i : Fin m, M i j = 1 then
        ((univ.filter fun i : Fin m ↦ M i j = 1).min'
          (let ⟨i, hi⟩ := h; ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩)).castSucc
      else
        Fin.last m := rfl

@[simp, grind =]
theorem colCode_eq_castSucc_iff (M : NonnegSignRestrictedMatrix m n) (j : Fin n) (i : Fin m) :
    M.colCode j = i.castSucc ↔ M i j = 1 := by
  rw [colCode_def]
  split_ifs with h
  · let S := univ.filter fun p : Fin m ↦ M p j = 1
    have hne : S.Nonempty := let ⟨p, hp⟩ := h; ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩⟩
    have hmin_eq : M (S.min' hne) j = 1 := (mem_filter.mp (min'_mem S hne)).2
    rw [Fin.castSucc_inj]
    exact ⟨fun heq ↦ heq ▸ hmin_eq, fun hi1 ↦ M.eq_of_apply_eq_one hmin_eq hi1⟩
  · exact ⟨fun heq ↦ absurd heq (Fin.castSucc_ne_last i).symm, fun hi1 ↦ False.elim (h ⟨i, hi1⟩)⟩

@[simp, grind =]
theorem colCode_eq_last_iff (M : NonnegSignRestrictedMatrix m n) (j : Fin n) :
    M.colCode j = Fin.last m ↔ ∀ i : Fin m, M i j = 0 := by
  have h01 := isZeroOneValued_iff.mp M.isNonnegSignRestricted.isZeroOneValued
  rw [colCode_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact ⟨fun heq ↦ absurd heq (Fin.castSucc_ne_last _), fun hall ↦ by rw [hall i] at hi; omega⟩
  · push Not at h; exact ⟨fun _ i ↦ (h01 i j).resolve_right (h i), fun _ ↦ rfl⟩

/-- Entry recovery of `M : NonnegSignRestrictedMatrix m n` from `M.colCode`. -/
theorem apply_eq_ite_colCode (M : NonnegSignRestrictedMatrix m n) (i : Fin m) (j : Fin n) :
    M i j = if M.colCode j = i.castSucc then 1 else 0 := by
  by_cases h : M.colCode j = i.castSucc
  · simp only [h, ↓reduceIte]; exact (M.colCode_eq_castSucc_iff j i).mp h
  · simp only [h, ↓reduceIte]
    have hne1 : M i j ≠ 1 := fun h1 ↦ h ((M.colCode_eq_castSucc_iff j i).mpr h1)
    exact (isZeroOneValued_iff.mp M.isNonnegSignRestricted.isZeroOneValued i j).resolve_right hne1

/-- Column `j` of `M` equals the standard basis vector `e_i` if and only if
`M.colCode j = i.castSucc`. -/
theorem forall_apply_eq_ite_iff_colCode (M : NonnegSignRestrictedMatrix m n) (j : Fin n)
    (i : Fin m) : (∀ p : Fin m, M p j = if p = i then 1 else 0) ↔ M.colCode j = i.castSucc := by
  refine ⟨fun h ↦ (M.colCode_eq_castSucc_iff j i).mpr (by simpa using h i), fun h p ↦ ?_⟩
  rw [M.apply_eq_ite_colCode p j]; simp only [h, Fin.castSucc_inj, eq_comm]

/-- Construct a bundled `NonnegSignRestrictedMatrix m n` from its column-code function
`c : Fin n → Fin (m + 1)`. -/
def ofColCode (c : Fin n → Fin (m + 1)) : NonnegSignRestrictedMatrix m n :=
  ⟨Matrix.of fun i j ↦ if c j = i.castSucc then 1 else 0, by
    rw [isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one]
    refine ⟨isZeroOneValued_iff.mpr fun i j ↦ by simp only [of_apply]; split_ifs <;> simp,
      fun j ↦ ?_⟩
    rw [colSum_apply]; simp only [of_apply]
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) (c j)
    · rw [sum_eq_zero]
      · omega
      · intro i _; simp [Fin.castSucc_ne_last i |>.symm]
    · rw [sum_eq_single i₀]
      · omega
      · intro i _ hne; simp [Fin.castSucc_inj, hne.symm]
      · simp⟩

theorem ofColCode_def (c : Fin n → Fin (m + 1)) :
    (ofColCode c).toMatrix = Matrix.of fun i j ↦ if c j = i.castSucc then 1 else 0 := rfl

@[simp, grind =]
theorem ofColCode_apply (c : Fin n → Fin (m + 1)) (i : Fin m) (j : Fin n) :
    ofColCode c i j = if c j = i.castSucc then 1 else 0 := rfl

@[simp, grind =]
theorem colCode_ofColCode (c : Fin n → Fin (m + 1)) : (ofColCode c).colCode = c := by
  ext j; generalize hr : c j = r; revert hr
  refine Fin.lastCases (fun hr ↦ ?_) (fun i₀ hr ↦ ?_) r
  · have h := (colCode_eq_last_iff (ofColCode c) j).mpr fun i ↦ by
      rw [ofColCode_apply, hr, ite_eq_right_iff]; intro heq
      exact absurd heq.symm (Fin.castSucc_ne_last i)
    exact congrArg Fin.val h
  · have h := (colCode_eq_castSucc_iff (ofColCode c) j i₀).mpr (by
      rw [ofColCode_apply, hr, ite_eq_left_iff]; intro hne; exact absurd rfl hne)
    exact congrArg Fin.val h

@[simp, grind =]
theorem ofColCode_colCode (M : NonnegSignRestrictedMatrix m n) : ofColCode M.colCode = M :=
  ext_apply fun i j ↦ (M.apply_eq_ite_colCode i j).symm

/-- Canonical computable bijection between `NonnegSignRestrictedMatrix m n` and column-code vectors
`Fin n → Fin (m + 1)`. -/
def colCodeEquiv (m n : ℕ) : NonnegSignRestrictedMatrix m n ≃ (Fin n → Fin (m + 1)) where
  toFun := colCode
  invFun := ofColCode
  left_inv := ofColCode_colCode
  right_inv := colCode_ofColCode

@[simp, grind =]
theorem colCodeEquiv_apply (M : NonnegSignRestrictedMatrix m n) :
    colCodeEquiv m n M = M.colCode := rfl

@[simp, grind =]
theorem colCodeEquiv_symm_apply (c : Fin n → Fin (m + 1)) :
    (colCodeEquiv m n).symm c = ofColCode c := rfl

/-- Corner-sum formula for `M : NonnegSignRestrictedMatrix m n` in terms of `M.colCode`. -/
theorem cornerSum_eq_sum_colCode (M : NonnegSignRestrictedMatrix m n) (i : Fin m) (j : Fin n) :
    (cornerSum M.toMatrix) i j =
      ∑ q : Fin n with q ≤ j, if M.colCode q ≤ i.castSucc then 1 else 0 := by
  rw [cornerSum_eq_sum_partialColSum]; refine sum_congr rfl fun q _ ↦ ?_; rw [partialColSum_apply]
  have hcol : ∀ p : Fin m, M p q = if M.colCode q = p.castSucc then 1 else 0 :=
    fun p ↦ M.apply_eq_ite_colCode p q
  simp_rw [hcol]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) (M.colCode q)
  · simp [(Fin.castSucc_ne_last _).symm, not_le.mpr (Fin.castSucc_lt_last i)]
  · simp only [Fin.castSucc_le_castSucc_iff, Fin.castSucc_inj]
    by_cases hi₀ : i₀ ≤ i
    · rw [sum_eq_single i₀] <;> simp [hi₀, eq_comm]
    · rw [sum_eq_zero]
      · simp [hi₀]
      · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp
        have hne : i₀ ≠ p := fun heq ↦ hi₀ (heq ▸ hp); simp [hne]

end NonnegSignRestrictedMatrix

private def augMatrix {m n : ℕ} (M : NonnegSignRestrictedMatrix m n) :
    Matrix (Fin (m + 1)) (Fin n) ℤ :=
  Matrix.of fun r j ↦ if M.colCode j = r then 1 else 0

private lemma augMatrix_isZeroOneValued {m n : ℕ} (M : NonnegSignRestrictedMatrix m n) :
    (augMatrix M).IsZeroOneValued :=
  isZeroOneValued_iff.mpr fun r j ↦ by dsimp [augMatrix]; split_ifs <;> simp

private lemma augMatrix_colSum {m n : ℕ} (M : NonnegSignRestrictedMatrix m n) (j : Fin n) :
    (augMatrix M).colSum j = 1 := by
  rw [colSum_apply]; simp [augMatrix]

private lemma augMatrix_partialColSum {m n : ℕ} (M : NonnegSignRestrictedMatrix m n)
    (r : Fin (m + 1)) (j : Fin n) :
    (partialColSum (augMatrix M)) r j = if M.colCode j ≤ r then 1 else 0 := by
  rw [partialColSum_apply]
  by_cases hjr : M.colCode j ≤ r
  · rw [sum_eq_single (M.colCode j)]
    · simp [augMatrix, hjr]
    · intro p _ hne; simp [augMatrix, hne.symm]
    · simp [hjr]
  · rw [sum_eq_zero]
    · simp [hjr]
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp
      have hne : M.colCode j ≠ p := fun heq ↦ hjr (heq ▸ hp); simp [augMatrix, hne]

private lemma augMatrix_cornerSum {m n : ℕ} (M : NonnegSignRestrictedMatrix m n)
    (r : Fin (m + 1)) (j : Fin n) :
    (cornerSum (augMatrix M)) r j = ∑ q : Fin n with q ≤ j, if M.colCode q ≤ r then 1 else 0 := by
  rw [cornerSum_eq_sum_partialColSum]
  exact sum_congr rfl fun q _ ↦ augMatrix_partialColSum M r q

private lemma augMatrix_cornerSum_castSucc {m n : ℕ} (M : NonnegSignRestrictedMatrix m n)
    (i : Fin m) (j : Fin n) :
    (cornerSum (augMatrix M)) i.castSucc j = (cornerSum M.toMatrix) i j := by
  rw [augMatrix_cornerSum, M.cornerSum_eq_sum_colCode]

private lemma le_iff_bruhatLE_augMatrix {m n : ℕ} {A C : NonnegSignRestrictedMatrix m n} :
    A ≤ C ↔ BruhatLE (augMatrix A) (augMatrix C) := by
  rw [NonnegSignRestrictedMatrix.le_def, bruhatLE_iff, bruhatLE_iff]
  refine ⟨fun h r j ↦ ?_, fun h i j ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · simp [augMatrix_cornerSum, Fin.le_last]
    · simpa only [augMatrix_cornerSum_castSucc] using h i j
  · simpa only [augMatrix_cornerSum_castSucc] using h i.castSucc j

/-- One-step downward Bruhat transition `NonnegSRMBruhatStep C C'` on
`NonnegSignRestrictedMatrix m n` (`C' <_B C`), consisting of the four elementary operations:
* `(i)` a Bruhat interchange on `C`,
* `(ii)` replacing a zero column `j` of `C` by a coordinate vector `e_i`,
* `(iii)` replacing a column `j` of `C` equal to `e_k` by `e_i` with `i < k`,
* `(iv)` interchanging a nonzero column `j` with a zero column `k` where `k < j`. -/
def NonnegSRMBruhatStep {m n : ℕ} (C C' : NonnegSignRestrictedMatrix m n) : Prop :=
  IsBruhatInterchangeStep C.toMatrix C'.toMatrix ∨
    (∃ (j : Fin n) (i : Fin m),
      (∀ p, C p j = 0) ∧ (∀ p, C' p j = if p = i then 1 else 0) ∧
        ∀ p q, q ≠ j → C' p q = C p q) ∨
    (∃ (j : Fin n) (i k : Fin m), i < k ∧
      (∀ p, C p j = if p = k then 1 else 0) ∧ (∀ p, C' p j = if p = i then 1 else 0) ∧
        ∀ p q, q ≠ j → C' p q = C p q) ∨
    (∃ (k j : Fin n), k < j ∧ (∀ p, C p k = 0) ∧ (∃ i, C i j ≠ 0) ∧
      (∀ p, C' p k = C p j) ∧ (∀ p, C' p j = 0) ∧ ∀ p q, q ≠ k → q ≠ j → C' p q = C p q)

theorem nonnegSRMBruhatStep_def {m n : ℕ} (C C' : NonnegSignRestrictedMatrix m n) :
    NonnegSRMBruhatStep C C' ↔
      IsBruhatInterchangeStep C.toMatrix C'.toMatrix ∨
        (∃ (j : Fin n) (i : Fin m),
          (∀ p, C p j = 0) ∧ (∀ p, C' p j = if p = i then 1 else 0) ∧
            ∀ p q, q ≠ j → C' p q = C p q) ∨
        (∃ (j : Fin n) (i k : Fin m), i < k ∧
          (∀ p, C p j = if p = k then 1 else 0) ∧ (∀ p, C' p j = if p = i then 1 else 0) ∧
            ∀ p q, q ≠ j → C' p q = C p q) ∨
        (∃ (k j : Fin n), k < j ∧ (∀ p, C p k = 0) ∧ (∃ i, C i j ≠ 0) ∧
          (∀ p, C' p k = C p j) ∧ (∀ p, C' p j = 0) ∧
          ∀ p q, q ≠ k → q ≠ j → C' p q = C p q) := Iff.rfl

@[simp, grind =]
theorem nonnegSRMBruhatStep_iff {m n : ℕ} {C C' : NonnegSignRestrictedMatrix m n} :
    NonnegSRMBruhatStep C C' ↔
      IsBruhatInterchangeStep C.toMatrix C'.toMatrix ∨
        (∃ (j : Fin n) (i : Fin m),
          (∀ p, C p j = 0) ∧ (∀ p, C' p j = if p = i then 1 else 0) ∧
            ∀ p q, q ≠ j → C' p q = C p q) ∨
        (∃ (j : Fin n) (i k : Fin m), i < k ∧
          (∀ p, C p j = if p = k then 1 else 0) ∧ (∀ p, C' p j = if p = i then 1 else 0) ∧
            ∀ p q, q ≠ j → C' p q = C p q) ∨
        (∃ (k j : Fin n), k < j ∧ (∀ p, C p k = 0) ∧ (∃ i, C i j ≠ 0) ∧
          (∀ p, C' p k = C p j) ∧ (∀ p, C' p j = 0) ∧
          ∀ p q, q ≠ k → q ≠ j → C' p q = C p q) := Iff.rfl

private lemma colCode_eq_iff_forall_apply_eq {m n : ℕ} {A B : NonnegSignRestrictedMatrix m n}
    {q : Fin n} : A.colCode q = B.colCode q ↔ ∀ p : Fin m, A p q = B p q := by
  refine ⟨fun h p ↦ by rw [A.apply_eq_ite_colCode, B.apply_eq_ite_colCode, h], fun h ↦ ?_⟩
  generalize hr : B.colCode q = r; revert hr
  refine Fin.lastCases (fun hr ↦ ?_) (fun i hr ↦ ?_) r
  · exact (A.colCode_eq_last_iff q).mpr fun p ↦ (h p).trans ((B.colCode_eq_last_iff q).mp hr p)
  · exact (A.colCode_eq_castSucc_iff q i).mpr ((h i).trans ((B.colCode_eq_castSucc_iff q i).mp hr))

private lemma swap_eq_add_interchangeDelta_of_colCode {m n : ℕ}
    {C C' : NonnegSignRestrictedMatrix m n} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (hii : i₁ < i₂) (hj : j₁ < j₂) (hc1 : C.colCode j₁ = i₂.castSucc)
    (hc2 : C.colCode j₂ = i₁.castSucc) (hc'1 : C'.colCode j₁ = i₁.castSucc)
    (hc'2 : C'.colCode j₂ = i₂.castSucc)
    (hrest : ∀ q, q ≠ j₁ → q ≠ j₂ → C'.colCode q = C.colCode q) :
    C'.toMatrix = C.toMatrix + interchangeDelta i₁ i₂ j₁ j₂ := by
  ext p q; change C' p q = C p q + interchangeDelta i₁ i₂ j₁ j₂ p q
  by_cases hq1 : q = j₁
  · subst q; rw [C'.apply_eq_ite_colCode, C.apply_eq_ite_colCode, hc'1, hc1]
    by_cases hp1 : p = i₁
    · subst p; rw [interchangeDelta_apply_fst_fst hii.ne hj.ne]; simp [hii.ne']
    · by_cases hp2 : p = i₂
      · subst p; rw [interchangeDelta_apply_snd_fst hii.ne hj.ne]; simp [hii.ne]
      · rw [interchangeDelta_apply_of_ne_rows _ _ _ hp1 hp2]
        simp [Fin.castSucc_inj, Ne.symm hp1, Ne.symm hp2]
  · by_cases hq2 : q = j₂
    · subst q; rw [C'.apply_eq_ite_colCode, C.apply_eq_ite_colCode, hc'2, hc2]
      by_cases hp1 : p = i₁
      · subst p; rw [interchangeDelta_apply_fst_snd hii.ne hj.ne]; simp [hii.ne']
      · by_cases hp2 : p = i₂
        · subst p; rw [interchangeDelta_apply_snd_snd hii.ne hj.ne]; simp [hii.ne]
        · rw [interchangeDelta_apply_of_ne_rows _ _ _ hp1 hp2]
          simp [Fin.castSucc_inj, Ne.symm hp1, Ne.symm hp2]
    · rw [colCode_eq_iff_forall_apply_eq.mp (hrest q hq1 hq2) p,
        interchangeDelta_apply_of_ne_cols _ _ _ hq1 hq2, add_zero]

private lemma bruhatSwap_of_colCode {m n : ℕ} {C C' : NonnegSignRestrictedMatrix m n}
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hii : i₁ < i₂) (hj : j₁ < j₂)
    (hc1 : C.colCode j₁ = i₂.castSucc) (hc2 : C.colCode j₂ = i₁.castSucc)
    (hc'1 : C'.colCode j₁ = i₁.castSucc) (hc'2 : C'.colCode j₂ = i₂.castSucc)
    (hrest : ∀ q, q ≠ j₁ → q ≠ j₂ → C'.colCode q = C.colCode q) :
    IsBruhatInterchangeStep C.toMatrix C'.toMatrix := by
  refine ⟨i₁, i₂, j₁, j₂, hii, hj, ?_,
    (C.colCode_eq_castSucc_iff j₂ i₁).mp hc2, (C.colCode_eq_castSucc_iff j₁ i₂).mp hc1, ?_,
    swap_eq_add_interchangeDelta_of_colCode hii hj hc1 hc2 hc'1 hc'2 hrest⟩
  · rw [C.apply_eq_ite_colCode, hc1, ite_eq_right_iff]
    intro heq; exact absurd (Fin.castSucc_inj.mp heq) hii.ne'
  · rw [C.apply_eq_ite_colCode, hc2, ite_eq_right_iff]
    intro heq; exact absurd (Fin.castSucc_inj.mp heq) hii.ne

/-- Column-code characterization of `NonnegSRMBruhatStep C C'`: either a single column's `colCode`
strictly decreases (operations `(ii)` and `(iii)`), or two inverted columns `j₁ < j₂` with
`C.colCode j₂ < C.colCode j₁` swap their codes (operations `(i)` and `(iv)`). -/
theorem nonnegSRMBruhatStep_iff_colCode {m n : ℕ} {C C' : NonnegSignRestrictedMatrix m n} :
    NonnegSRMBruhatStep C C' ↔
      (∃ j : Fin n, C'.colCode j < C.colCode j ∧ ∀ q ≠ j, C'.colCode q = C.colCode q) ∨
      (∃ j₁ j₂ : Fin n, j₁ < j₂ ∧ C.colCode j₂ < C.colCode j₁ ∧
        C'.colCode j₁ = C.colCode j₂ ∧ C'.colCode j₂ = C.colCode j₁ ∧
        ∀ q, q ≠ j₁ → q ≠ j₂ → C'.colCode q = C.colCode q) := by
  rw [nonnegSRMBruhatStep_def]; constructor
  · rintro (h1 | h2 | h3 | h4)
    · rcases h1 with ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22, hmat⟩
      have hc1 : C.colCode j₁ = i₂.castSucc := (C.colCode_eq_castSucc_iff j₁ i₂).mpr h21
      have hc2 : C.colCode j₂ = i₁.castSucc := (C.colCode_eq_castSucc_iff j₂ i₁).mpr h12
      have hc'1 : C'.colCode j₁ = i₁.castSucc := by
        rw [C'.colCode_eq_castSucc_iff]; have heq := congrFun (congrFun hmat i₁) j₁
        rwa [Matrix.add_apply, h11, interchangeDelta_apply_fst_fst hi.ne hj.ne, zero_add] at heq
      have hc'2 : C'.colCode j₂ = i₂.castSucc := by
        rw [C'.colCode_eq_castSucc_iff]; have heq := congrFun (congrFun hmat i₂) j₂
        rwa [Matrix.add_apply, h22, interchangeDelta_apply_snd_snd hi.ne hj.ne, zero_add] at heq
      refine Or.inr ⟨j₁, j₂, hj, ?_, hc'1.trans hc2.symm, hc'2.trans hc1.symm, fun q hq1 hq2 ↦ ?_⟩
      · rw [hc2, hc1]; exact Fin.castSucc_lt_castSucc_iff.mpr hi
      · rw [colCode_eq_iff_forall_apply_eq]; intro p; have heq := congrFun (congrFun hmat p) q
        rwa [Matrix.add_apply, interchangeDelta_apply_of_ne_cols i₁ i₂ p hq1 hq2, add_zero] at heq
    · rcases h2 with ⟨j, i, hCj, hC'j, hrest⟩
      refine Or.inl ⟨j, by
          rw [(C'.forall_apply_eq_ite_iff_colCode j i).mp hC'j,
            (C.colCode_eq_last_iff j).mpr hCj]; exact Fin.castSucc_lt_last i,
        fun q hq ↦ colCode_eq_iff_forall_apply_eq.mpr (fun p ↦ hrest p q hq)⟩
    · rcases h3 with ⟨j, i, k, hik, hCj, hC'j, hrest⟩
      refine Or.inl ⟨j, by
          rw [(C'.forall_apply_eq_ite_iff_colCode j i).mp hC'j,
            (C.forall_apply_eq_ite_iff_colCode j k).mp hCj]
          exact Fin.castSucc_lt_castSucc_iff.mpr hik,
        fun q hq ↦ colCode_eq_iff_forall_apply_eq.mpr (fun p ↦ hrest p q hq)⟩
    · rcases h4 with ⟨k, j, hkj, hCk, ⟨i₀, hi₀⟩, hC'k, hC'j, hrest⟩
      have hCi₀ : C i₀ j = 1 :=
        (isZeroOneValued_iff.mp C.isNonnegSignRestricted.isZeroOneValued i₀ j).resolve_left hi₀
      have hc1 : C.colCode k = Fin.last m := (C.colCode_eq_last_iff k).mpr hCk
      have hc2 : C.colCode j = i₀.castSucc := (C.colCode_eq_castSucc_iff j i₀).mpr hCi₀
      have hc'1 : C'.colCode k = i₀.castSucc :=
        (C'.colCode_eq_castSucc_iff k i₀).mpr ((hC'k i₀).trans hCi₀)
      have hc'2 : C'.colCode j = Fin.last m := (C'.colCode_eq_last_iff j).mpr hC'j
      exact Or.inr ⟨k, j, hkj, by rw [hc2, hc1]; exact Fin.castSucc_lt_last i₀,
        hc'1.trans hc2.symm, hc'2.trans hc1.symm,
        fun q hqk hqj ↦ colCode_eq_iff_forall_apply_eq.mpr (fun p ↦ hrest p q hqk hqj)⟩
  · rintro (⟨j, hlt, hrest⟩ | ⟨j₁, j₂, hj, hlt, hc'1, hc'2, hrest⟩)
    · have hc'_lt_last : C'.colCode j < Fin.last m := lt_of_lt_of_le hlt (Fin.le_last _)
      obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last hc'_lt_last.ne
      generalize hCj_eq : C.colCode j = r; revert hCj_eq
      refine Fin.lastCases (fun hCj ↦ ?_) (fun k hCj ↦ ?_) r
      · exact Or.inr (Or.inl ⟨j, i, (C.colCode_eq_last_iff j).mp hCj,
          (C'.forall_apply_eq_ite_iff_colCode j i).mpr hi.symm,
          fun p q hq ↦ colCode_eq_iff_forall_apply_eq.mp (hrest q hq) p⟩)
      · have hik : i < k := Fin.castSucc_lt_castSucc_iff.mp (by rwa [← hi, hCj] at hlt)
        exact Or.inr (Or.inr (Or.inl ⟨j, i, k, hik, (C.forall_apply_eq_ite_iff_colCode j k).mpr hCj,
          (C'.forall_apply_eq_ite_iff_colCode j i).mpr hi.symm,
          fun p q hq ↦ colCode_eq_iff_forall_apply_eq.mp (hrest q hq) p⟩))
    · have hc2_lt_last : C.colCode j₂ < Fin.last m := lt_of_lt_of_le hlt (Fin.le_last _)
      obtain ⟨i₁, hi₁⟩ := Fin.eq_castSucc_of_ne_last hc2_lt_last.ne
      generalize hc1_eq : C.colCode j₁ = r; revert hc1_eq
      refine Fin.lastCases (fun hc1 ↦ ?_) (fun i₂ hc1 ↦ ?_) r
      · refine Or.inr (Or.inr (Or.inr ⟨j₁, j₂, hj, (C.colCode_eq_last_iff j₁).mp hc1,
          ⟨i₁, by rw [(C.colCode_eq_castSucc_iff j₂ i₁).mp hi₁.symm]; decide⟩,
          fun p ↦ by rw [C'.apply_eq_ite_colCode, C.apply_eq_ite_colCode, hc'1],
          (C'.colCode_eq_last_iff j₂).mp (hc'2.trans hc1),
          fun p q hq1 hq2 ↦ colCode_eq_iff_forall_apply_eq.mp (hrest q hq1 hq2) p⟩))
      · have hii : i₁ < i₂ := Fin.castSucc_lt_castSucc_iff.mp (by rwa [← hi₁, hc1] at hlt)
        exact Or.inl (bruhatSwap_of_colCode hii hj hc1 hi₁.symm
          (hc'1.trans hi₁.symm) (hc'2.trans hc1) hrest)

private lemma cornerSum_augMatrix_single_col_change {m n : ℕ}
    {C C' : NonnegSignRestrictedMatrix m n} {j : Fin n} (hlt : C'.colCode j < C.colCode j)
    (hrest : ∀ q ≠ j, C'.colCode q = C.colCode q) (r : Fin (m + 1)) (q : Fin n) :
    (cornerSum (augMatrix C')) r q = (cornerSum (augMatrix C)) r q +
      if (C'.colCode j ≤ r ∧ r < C.colCode j) ∧ j ≤ q then 1 else 0 := by
  simp only [augMatrix_cornerSum]
  by_cases hjq : j ≤ q
  · have hmem : j ∈ univ.filter (fun s : Fin n ↦ s ≤ q) := mem_filter.mpr ⟨mem_univ j, hjq⟩
    rw [← add_sum_erase _ _ hmem, ← add_sum_erase (univ.filter fun s : Fin n ↦ s ≤ q) _ hmem]
    have herase : (∑ s ∈ (univ.filter fun s : Fin n ↦ s ≤ q).erase j,
        if C'.colCode s ≤ r then (1 : ℤ) else 0) =
        ∑ s ∈ (univ.filter fun s : Fin n ↦ s ≤ q).erase j,
          if C.colCode s ≤ r then 1 else 0 :=
      sum_congr rfl fun s hs ↦ by rw [hrest s (ne_of_mem_erase hs)]
    rw [herase]
    by_cases h1 : C'.colCode j ≤ r <;> by_cases h2 : r < C.colCode j
    · simp [hjq, h1, h2, not_le.mpr h2]; ring
    · simp [hjq, h1, h2, not_lt.mp h2]
    · have h3 : ¬ C.colCode j ≤ r := fun h3 ↦ h1 (le_trans (le_of_lt hlt) h3); simp [hjq, h1, h3]
    · have h3 : ¬ C.colCode j ≤ r := fun h3 ↦ h1 (le_trans (le_of_lt hlt) h3); simp [hjq, h1, h3]
  · simp only [hjq, and_false, ↓reduceIte, add_zero]
    exact sum_congr rfl fun s hs ↦ by
      simp only [mem_filter, mem_univ, true_and] at hs
      rw [hrest s (fun hsj ↦ hjq (hsj ▸ hs))]

private lemma augMatrix_swap_eq_add_interchangeDelta {m n : ℕ}
    {C C' : NonnegSignRestrictedMatrix m n} {j₁ j₂ : Fin n} (hj : j₁ < j₂)
    (hc'1 : C'.colCode j₁ = C.colCode j₂) (hc'2 : C'.colCode j₂ = C.colCode j₁)
    (hrest : ∀ q, q ≠ j₁ → q ≠ j₂ → C'.colCode q = C.colCode q) :
    augMatrix C' = augMatrix C + interchangeDelta (C.colCode j₂) (C.colCode j₁) j₁ j₂ := by
  ext r q
  by_cases hq1 : q = j₁
  · subst q; simp only [augMatrix, of_apply, Matrix.add_apply, hc'1,
      interchangeDelta_apply, ↓reduceIte, hj.ne, sub_zero, mul_one]; split_ifs <;> omega
  · by_cases hq2 : q = j₂
    · subst q; simp only [augMatrix, of_apply, Matrix.add_apply, hc'2,
        interchangeDelta_apply, ↓reduceIte, hj.ne', zero_sub, mul_neg, mul_one]; split_ifs <;> omega
    · rw [Matrix.add_apply, interchangeDelta_apply_of_ne_cols _ _ _ hq1 hq2, add_zero]
      simp [augMatrix, hrest q hq1 hq2]

private lemma sum_cornerSum_single_col_change {m n : ℕ}
    {C C' : NonnegSignRestrictedMatrix m n} {j : Fin n} (hlt : C'.colCode j < C.colCode j)
    (hrest : ∀ q ≠ j, C'.colCode q = C.colCode q) :
    ∑ i, ∑ q, (cornerSum C'.toMatrix) i q =
      (∑ i, ∑ q, (cornerSum C.toMatrix) i q) +
        (((C.colCode j).1 : ℤ) - ((C'.colCode j).1 : ℤ)) * ((n : ℤ) - (j.1 : ℤ)) := by
  have hcs (i : Fin m) (q : Fin n) : (cornerSum C'.toMatrix) i q = (cornerSum C.toMatrix) i q +
      if ((C'.colCode j).1 ≤ i.1 ∧ i.1 < (C.colCode j).1) ∧ (j.1 ≤ q.1 ∧ q.1 < n) then 1
      else 0 := by
    simpa only [augMatrix_cornerSum_castSucc, Fin.le_def, Fin.lt_def, Fin.val_castSucc,
      q.2, and_true] using cornerSum_augMatrix_single_col_change hlt hrest i.castSucc q
  simp_rw [hcs, sum_add_distrib]
  exact congrArg _ <| sum_rect_indicator (le_of_lt hlt) (Nat.le_of_lt_succ (C.colCode j).2)
    (le_of_lt j.2) le_rfl _ fun _ _ ↦ rfl

private lemma sum_cornerSum_col_swap {m n : ℕ}
    {C C' : NonnegSignRestrictedMatrix m n} {j₁ j₂ : Fin n} (hj : j₁ < j₂)
    (hlt : C.colCode j₂ < C.colCode j₁)
    (hc'1 : C'.colCode j₁ = C.colCode j₂) (hc'2 : C'.colCode j₂ = C.colCode j₁)
    (hrest : ∀ q, q ≠ j₁ → q ≠ j₂ → C'.colCode q = C.colCode q) :
    ∑ i, ∑ q, (cornerSum C'.toMatrix) i q =
      (∑ i, ∑ q, (cornerSum C.toMatrix) i q) +
        (((C.colCode j₁).1 : ℤ) - ((C.colCode j₂).1 : ℤ)) * ((j₂.1 : ℤ) - (j₁.1 : ℤ)) := by
  have hmat := augMatrix_swap_eq_add_interchangeDelta hj hc'1 hc'2 hrest
  have hcs (i : Fin m) (q : Fin n) : (cornerSum C'.toMatrix) i q = (cornerSum C.toMatrix) i q +
      if ((C.colCode j₂).1 ≤ i.1 ∧ i.1 < (C.colCode j₁).1) ∧ (j₁.1 ≤ q.1 ∧ q.1 < j₂.1)
        then 1 else 0 := by
    rw [← augMatrix_cornerSum_castSucc C', ← augMatrix_cornerSum_castSucc C, hmat,
      cornerSum_add_interchangeDelta_of_lt _ hlt hj]; rfl
  simp_rw [hcs, sum_add_distrib]
  exact congrArg _ <| sum_rect_indicator (le_of_lt hlt) (Nat.le_of_lt_succ (C.colCode j₁).2)
    (le_of_lt hj) (le_of_lt j₂.2) _ fun _ _ ↦ rfl

namespace NonnegSRMBruhatStep

variable {m n : ℕ} {C C' : NonnegSignRestrictedMatrix m n}

/-- Every `NonnegSRMBruhatStep C C'` moves downward (`C' ≤ C`) in `(𝒮⁺_{m,n}, ≤_B)`. -/
theorem le (h : NonnegSRMBruhatStep C C') : C' ≤ C := by
  rw [le_iff_bruhatLE_augMatrix, bruhatLE_iff]
  rcases nonnegSRMBruhatStep_iff_colCode.mp h with ⟨j, hlt, hrest⟩ |
    ⟨j₁, j₂, hj, hlt, hc'1, hc'2, hrest⟩
  · intro r q; rw [cornerSum_augMatrix_single_col_change hlt hrest]; split_ifs <;> omega
  · intro r q
    rw [augMatrix_swap_eq_add_interchangeDelta hj hc'1 hc'2 hrest,
      cornerSum_add_interchangeDelta_of_lt _ hlt hj]; split_ifs <;> omega

/-- Every `NonnegSRMBruhatStep C C'` strictly increases `∑ i, ∑ j, cornerSum`. -/
theorem sum_cornerSum_lt (h : NonnegSRMBruhatStep C C') :
    ∑ i, ∑ j, (cornerSum C.toMatrix) i j < ∑ i, ∑ j, (cornerSum C'.toMatrix) i j := by
  rcases nonnegSRMBruhatStep_iff_colCode.mp h with ⟨j, hlt, hrest⟩ |
    ⟨j₁, j₂, hj, hlt, hc'1, hc'2, hrest⟩
  · rw [sum_cornerSum_single_col_change hlt hrest]
    have hpos : 0 < (((C.colCode j).1 : ℤ) - ((C'.colCode j).1 : ℤ)) * ((n : ℤ) - (j.1 : ℤ)) :=
      mul_pos (by have := Fin.lt_def.mp hlt; omega) (by have := j.2; omega)
    omega
  · rw [sum_cornerSum_col_swap hj hlt hc'1 hc'2 hrest]
    have hpos : 0 < (((C.colCode j₁).1 : ℤ) - ((C.colCode j₂).1 : ℤ)) *
        ((j₂.1 : ℤ) - (j₁.1 : ℤ)) :=
      mul_pos (by have := Fin.lt_def.mp hlt; omega) (by have := Fin.lt_def.mp hj; omega)
    omega

/-- Every `NonnegSRMBruhatStep C C'` satisfies `C' < C` in `(𝒮⁺_{m,n}, ≤_B)`. -/
theorem lt (h : NonnegSRMBruhatStep C C') : C' < C :=
  lt_of_le_of_ne h.le fun heq ↦ by
    have hlt := h.sum_cornerSum_lt; rw [heq] at hlt; exact lt_irrefl _ hlt

end NonnegSRMBruhatStep

private lemma exists_nonnegSRMBruhatStep_of_lt {m n : ℕ} {A C : NonnegSignRestrictedMatrix m n}
    (hlt : A < C) :
    ∃ A' : NonnegSignRestrictedMatrix m n, NonnegSRMBruhatStep A' A ∧ A' ≤ C := by
  have hle_aug : BruhatLE (augMatrix A) (augMatrix C) := le_iff_bruhatLE_augMatrix.mp hlt.le
  have hne_aug : augMatrix A ≠ augMatrix C := fun heq ↦ hlt.ne <|
    NonnegSignRestrictedMatrix.ext_apply fun i j ↦ by
      have h := congrFun (congrFun heq i.castSucc) j
      simpa only [augMatrix, of_apply, ← A.apply_eq_ite_colCode, ← C.apply_eq_ite_colCode] using h
  obtain ⟨k, l₀, hk_min, -, hAkl₀, -, hl₀_cs⟩ :=
    first_diff_of_bruhatLE_of_ne (augMatrix_isZeroOneValued A) (augMatrix_isZeroOneValued C)
      hle_aug hne_aug
  have hk_ne_last : k ≠ Fin.last m := fun hlast ↦ by
    subst hlast; have hcs := hl₀_cs; simp [augMatrix_cornerSum, Fin.le_last] at hcs
  obtain ⟨r₀, hr₀⟩ := Fin.eq_castSucc_of_ne_last hk_ne_last
  by_cases hex_zero : ∃ q > l₀, (cornerSum (augMatrix A)) k q = (cornerSum (augMatrix C)) k q
  · obtain ⟨X, hstepX, hXle⟩ := exists_bruhatInterchangeStep_of_exists_zero_diff
      (augMatrix_isZeroOneValued A) (augMatrix_isZeroOneValued C)
      (augMatrix_colSum A) (augMatrix_colSum C) hle_aug hk_min hAkl₀ hl₀_cs hex_zero
    rcases isBruhatInterchangeStep_iff.mp hstepX with
      ⟨r₁, r₂, j₁, j₂, hr_lt, hj_lt, hX11, _, _, hX22, hAeq⟩
    have hAc1 : A.colCode j₁ = r₁ := by
      have h := congrFun (congrFun hAeq r₁) j₁
      simp only [augMatrix, of_apply, Matrix.add_apply, hX11,
        interchangeDelta_apply_fst_fst hr_lt.ne hj_lt.ne, zero_add] at h
      split_ifs at h with hc <;> [exact hc; omega]
    have hAc2 : A.colCode j₂ = r₂ := by
      have h := congrFun (congrFun hAeq r₂) j₂
      simp only [augMatrix, of_apply, Matrix.add_apply, hX22,
        interchangeDelta_apply_snd_snd hr_lt.ne hj_lt.ne, zero_add] at h
      split_ifs at h with hc <;> [exact hc; omega]
    let A' := NonnegSignRestrictedMatrix.ofColCode
      (Function.update (Function.update A.colCode j₁ r₂) j₂ r₁)
    have hc'1 : A'.colCode j₁ = r₂ := by simp [A', Function.update_of_ne hj_lt.ne]
    have hc'2 : A'.colCode j₂ = r₁ := by simp [A']
    have hc'rest : ∀ q, q ≠ j₁ → q ≠ j₂ → A'.colCode q = A.colCode q := fun q hq1 hq2 ↦ by
      simp [A', Function.update_of_ne hq2, Function.update_of_ne hq1]
    have hstepA' : NonnegSRMBruhatStep A' A :=
      nonnegSRMBruhatStep_iff_colCode.mpr <| Or.inr
        ⟨j₁, j₂, hj_lt, by rwa [hc'2, hc'1], hAc1.trans hc'2.symm, hAc2.trans hc'1.symm,
          fun q hq1 hq2 ↦ (hc'rest q hq1 hq2).symm⟩
    have hX_eq_aug : X = augMatrix A' := by
      have hsum_eq := augMatrix_swap_eq_add_interchangeDelta hj_lt
        (hAc1.trans hc'2.symm) (hAc2.trans hc'1.symm) (fun q hq1 hq2 ↦ (hc'rest q hq1 hq2).symm)
      rw [hc'2, hc'1] at hsum_eq; exact add_right_cancel (hAeq.symm.trans hsum_eq)
    exact ⟨A', hstepA', le_iff_bruhatLE_augMatrix.mpr (hX_eq_aug ▸ hXle)⟩
  · push Not at hex_zero
    have hAl₀_code : A.colCode l₀ = r₀.castSucc := by
      rw [hr₀]; simp only [augMatrix, of_apply] at hAkl₀
      split_ifs at hAkl₀ with hc <;> [exact hc; omega]
    let A' := NonnegSignRestrictedMatrix.ofColCode (Function.update A.colCode l₀ r₀.succ)
    have hc'l₀ : A'.colCode l₀ = r₀.succ := by simp [A']
    have hc'rest : ∀ q ≠ l₀, A'.colCode q = A.colCode q := fun q hq ↦ by
      simp [A', Function.update_of_ne hq]
    have hlt_code : A.colCode l₀ < A'.colCode l₀ := by
      rw [hAl₀_code, hc'l₀]; exact Fin.castSucc_lt_succ
    have hstepA' : NonnegSRMBruhatStep A' A :=
      nonnegSRMBruhatStep_iff_colCode.mpr <| Or.inl ⟨l₀, hlt_code, fun q hq ↦ (hc'rest q hq).symm⟩
    refine ⟨A', hstepA', le_iff_bruhatLE_augMatrix.mpr (bruhatLE_iff.mpr fun r q ↦ ?_)⟩
    have hcs := cornerSum_augMatrix_single_col_change hlt_code (fun s hs ↦ (hc'rest s hs).symm) r q
    rw [hAl₀_code, hc'l₀] at hcs
    split_ifs at hcs with hcond
    · have hr_eq : r = k := by
        rw [← hr₀]; exact Fin.ext (by
          have h1 := Fin.le_def.mp hcond.1.1; have h2 := Fin.lt_def.mp hcond.1.2
          rw [Fin.val_castSucc] at h1 ⊢; rw [Fin.val_succ] at h2; omega)
      subst hr_eq
      rcases eq_or_lt_of_le hcond.2 with rfl | hq_gt
      · omega
      · have hge := bruhatLE_iff.mp hle_aug r q; have hne_q := hex_zero q hq_gt; omega
    · have hge := bruhatLE_iff.mp hle_aug r q; omega

/-- **Four-Operation Bruhat Characterization on `𝒮⁺_{m,n}`**: for `A, C :
NonnegSignRestrictedMatrix m n`, `A ≤ C` (`A ≤_B C`) holds if and only if `A` can be obtained from
`C` by a finite sequence of operations `(i)`--`(iv)` (`NonnegSRMBruhatStep`). -/
theorem le_iff_reflTransGen_nonnegSRMBruhatStep {m n : ℕ} {A C : NonnegSignRestrictedMatrix m n} :
    A ≤ C ↔ ReflTransGen NonnegSRMBruhatStep C A := by
  refine ⟨fun hle ↦ ?_, fun hchain ↦ ?_⟩
  · suffices h : ∀ (d : ℕ) (B : NonnegSignRestrictedMatrix m n),
        (∑ i, ∑ j, ((cornerSum B.toMatrix) i j - (cornerSum C.toMatrix) i j)).toNat = d →
        B ≤ C → ReflTransGen NonnegSRMBruhatStep C B from
      h _ A rfl hle
    intro d; induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro B hd hBle
      rcases eq_or_lt_of_le hBle with rfl | hBlt
      · exact .refl
      · obtain ⟨B', hstep, hB'le⟩ := exists_nonnegSRMBruhatStep_of_lt hBlt
        have hsum_nn : 0 ≤ ∑ i, ∑ j, ((cornerSum B'.toMatrix) i j - (cornerSum C.toMatrix) i j) :=
          sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sub_nonneg.mpr (bruhatLE_iff.mp hB'le i j)
        have hsum_lt : (∑ i, ∑ j, ((cornerSum B'.toMatrix) i j - (cornerSum C.toMatrix) i j)) <
            ∑ i, ∑ j, ((cornerSum B.toMatrix) i j - (cornerSum C.toMatrix) i j) := by
          simp only [sum_sub_distrib]; have := hstep.sum_cornerSum_lt; omega
        exact (ih _ (by omega) B' rfl hB'le).tail hstep
  · induction hchain with
    | refl => exact le_rfl
    | @tail B₁ B₂ _ hstep ih => exact le_trans hstep.le ih

private lemma strictAnti_of_lt_succ {p : ℕ} {α : Type*} [Preorder α] {K : Fin (p + 1) → α}
    (hstep : ∀ t : Fin p, K t.succ < K t.castSucc) : StrictAnti K := by
  have haux : ∀ (d : ℕ) (a b : Fin (p + 1)), b.1 - a.1 = d → a < b → K b < K a := by
    intro d; induction d with
    | zero => intro a b hd hab; have := Fin.lt_def.mp hab; omega
    | succ d ih =>
      intro a b hd hab
      have hb_pos : 0 < b.1 := lt_of_le_of_lt (Nat.zero_le a.1) hab
      let t : Fin p := ⟨b.1 - 1, by omega⟩
      have hb_eq : b = t.succ := Fin.ext (by simp [t]; omega)
      have hle_t : a ≤ t.castSucc :=
        Fin.le_def.mpr (by simp [t]; have := Fin.lt_def.mp hab; omega)
      rw [hb_eq]
      by_cases hat : a = t.castSucc
      · rw [hat]; exact hstep t
      · exact lt_trans (hstep t) (ih a t.castSucc (by simp [t]; omega) (lt_of_le_of_ne hle_t hat))
  exact fun a b hab ↦ haux (b.1 - a.1) a b rfl hab

/-- **Monotone Four-Operation Chain Construction on `𝒮⁺_{m,n}`**: whenever `A ≤ C` in
`NonnegSignRestrictedMatrix m n`, there exists a finite strictly decreasing Bruhat chain
`A = K (Fin.last p) < ⋯ < K 0 = C` (so `K (t + 1) ≤ K t` at every step) in which each `K t.succ` is
constructed from `K t.castSucc` by one of operations `(i)`--`(iv)`. -/
theorem exists_monotone_nonnegSRMBruhatStep_chain {m n : ℕ}
    {A C : NonnegSignRestrictedMatrix m n} (hle : A ≤ C) :
    ∃ (p : ℕ) (K : Fin (p + 1) → NonnegSignRestrictedMatrix m n),
      K 0 = C ∧ K (Fin.last p) = A ∧ StrictAnti K ∧
        (∀ t : Fin p, K t.succ ≤ K t.castSucc) ∧
        ∀ t : Fin p, NonnegSRMBruhatStep (K t.castSucc) (K t.succ) := by
  have hchain := le_iff_reflTransGen_nonnegSRMBruhatStep.mp hle
  suffices hseq : ∃ (p : ℕ) (K : Fin (p + 1) → NonnegSignRestrictedMatrix m n),
      K 0 = C ∧ K (Fin.last p) = A ∧
        ∀ t : Fin p, NonnegSRMBruhatStep (K t.castSucc) (K t.succ) by
    obtain ⟨p, K, hK0, hKp, hKstep⟩ := hseq
    exact ⟨p, K, hK0, hKp, strictAnti_of_lt_succ fun t ↦ (hKstep t).lt,
      fun t ↦ (hKstep t).le, hKstep⟩
  clear hle
  induction hchain with
  | refl => exact ⟨0, fun _ ↦ C, rfl, rfl, fun t ↦ t.elim0⟩
  | @tail B₁ B₂ _ hstep ih =>
    obtain ⟨p, K, hK0, hKp, hKstep⟩ := ih
    refine ⟨p + 1, Fin.snoc K B₂, by simp [hK0], by simp, ?_⟩
    exact Fin.lastCases
      (by rw [Fin.snoc_castSucc, hKp, Fin.succ_last, Fin.snoc_last]; exact hstep)
      (fun s ↦ by rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hKstep s)

end NonnegSRMBruhatOperations

/-! ### 2. Cover relations in `(𝒮⁺_{m,n}, ≤_B)`, errata disproof, and sharp repair -/

section BruhatCovers

/-- Unit-corner-sum-increase Bruhat step relation `IsPaperBruhatCoverOp A C` (`C <_B A`) on
`NonnegSignRestrictedMatrix m n`, consisting of:
* `(i)` a Bruhat interchange on consecutive rows `i₁, i₁ + 1` and consecutive columns `j₁, j₁ + 1`,
* `(ii)` replacing a zero last column `n - 1` by `e_{m - 1}`, or replacing last column `n - 1` equal
  to `e_r` by `e_{r - 1}`,
* `(iii)` interchanging column `j` having `e_{m - 1}` with zero column `j - 1`. -/
def IsPaperBruhatCoverOp {m n : ℕ} (A C : NonnegSignRestrictedMatrix m n) : Prop :=
  (∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
    i₁.1 + 1 = i₂.1 ∧ j₁.1 + 1 = j₂.1 ∧
      A i₁ j₁ = 0 ∧ A i₁ j₂ = 1 ∧ A i₂ j₁ = 1 ∧ A i₂ j₂ = 0 ∧
      C.toMatrix = A.toMatrix + interchangeDelta i₁ i₂ j₁ j₂) ∨
  (∃ (hm : 0 < m) (hn : 0 < n),
    let i_last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    ((∀ p, A p j_last = 0) ∧ (∀ p, C p j_last = if p = i_last then 1 else 0) ∧
      ∀ p q, q ≠ j_last → C p q = A p q) ∨
    (∃ (r r' : Fin m), r'.1 + 1 = r.1 ∧
      (∀ p, A p j_last = if p = r then 1 else 0) ∧ (∀ p, C p j_last = if p = r' then 1 else 0) ∧
      ∀ p q, q ≠ j_last → C p q = A p q)) ∨
  (∃ (hm : 0 < m) (j' j : Fin n),
    j'.1 + 1 = j.1 ∧ (∀ p, A p j' = 0) ∧
      (∀ p, A p j = if p = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then 1 else 0) ∧
      (∀ p, C p j' = A p j) ∧ (∀ p, C p j = 0) ∧ ∀ p q, q ≠ j' → q ≠ j → C p q = A p q)

theorem isPaperBruhatCoverOp_def {m n : ℕ} (A C : NonnegSignRestrictedMatrix m n) :
    IsPaperBruhatCoverOp A C ↔
      (∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
        i₁.1 + 1 = i₂.1 ∧ j₁.1 + 1 = j₂.1 ∧
          A i₁ j₁ = 0 ∧ A i₁ j₂ = 1 ∧ A i₂ j₁ = 1 ∧ A i₂ j₂ = 0 ∧
          C.toMatrix = A.toMatrix + interchangeDelta i₁ i₂ j₁ j₂) ∨
      (∃ (hm : 0 < m) (hn : 0 < n),
        let i_last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
        let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        ((∀ p, A p j_last = 0) ∧ (∀ p, C p j_last = if p = i_last then 1 else 0) ∧
          ∀ p q, q ≠ j_last → C p q = A p q) ∨
        (∃ (r r' : Fin m), r'.1 + 1 = r.1 ∧
          (∀ p, A p j_last = if p = r then 1 else 0) ∧
          (∀ p, C p j_last = if p = r' then 1 else 0) ∧
          ∀ p q, q ≠ j_last → C p q = A p q)) ∨
      (∃ (hm : 0 < m) (j' j : Fin n),
        j'.1 + 1 = j.1 ∧ (∀ p, A p j' = 0) ∧
          (∀ p, A p j = if p = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then 1 else 0) ∧
          (∀ p, C p j' = A p j) ∧ (∀ p, C p j = 0) ∧
          ∀ p q, q ≠ j' → q ≠ j → C p q = A p q) := Iff.rfl

@[simp, grind =]
theorem isPaperBruhatCoverOp_iff {m n : ℕ} {A C : NonnegSignRestrictedMatrix m n} :
    IsPaperBruhatCoverOp A C ↔
      (∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
        i₁.1 + 1 = i₂.1 ∧ j₁.1 + 1 = j₂.1 ∧
          A i₁ j₁ = 0 ∧ A i₁ j₂ = 1 ∧ A i₂ j₁ = 1 ∧ A i₂ j₂ = 0 ∧
          C.toMatrix = A.toMatrix + interchangeDelta i₁ i₂ j₁ j₂) ∨
      (∃ (hm : 0 < m) (hn : 0 < n),
        let i_last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
        let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        ((∀ p, A p j_last = 0) ∧ (∀ p, C p j_last = if p = i_last then 1 else 0) ∧
          ∀ p q, q ≠ j_last → C p q = A p q) ∨
        (∃ (r r' : Fin m), r'.1 + 1 = r.1 ∧
          (∀ p, A p j_last = if p = r then 1 else 0) ∧
          (∀ p, C p j_last = if p = r' then 1 else 0) ∧
          ∀ p q, q ≠ j_last → C p q = A p q)) ∨
      (∃ (hm : 0 < m) (j' j : Fin n),
        j'.1 + 1 = j.1 ∧ (∀ p, A p j' = 0) ∧
          (∀ p, A p j = if p = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then 1 else 0) ∧
          (∀ p, C p j' = A p j) ∧ (∀ p, C p j = 0) ∧
          ∀ p q, q ≠ j' → q ≠ j → C p q = A p q) := Iff.rfl

private lemma int_mul_eq_one_of_pos {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (hxy : x * y = 1) :
    x = 1 ∧ y = 1 := by
  have hx1 : x ≤ 1 := by
    by_contra! hgt
    have h2 : 2 ≤ x * y := by nlinarith
    omega
  have hx_eq : x = 1 := by omega
  subst hx_eq; exact ⟨rfl, by simpa using hxy⟩

/-- `IsPaperBruhatCoverOp A C` holds if and only if `NonnegSRMBruhatStep A C` holds and `C`
increases the total corner-sum sum `∑ i, ∑ j, cornerSum` of `A` by exactly `1`. -/
theorem isPaperBruhatCoverOp_iff_nonnegSRMBruhatStep_and_sum_cornerSum_eq {m n : ℕ}
    {A C : NonnegSignRestrictedMatrix m n} :
    IsPaperBruhatCoverOp A C ↔
      NonnegSRMBruhatStep A C ∧
        ∑ i, ∑ j, (cornerSum C.toMatrix) i j = (∑ i, ∑ j, (cornerSum A.toMatrix) i j) + 1 := by
  constructor
  · rintro (h1 | ⟨hm, hn, h2a | h2b⟩ | h3)
    · rcases h1 with ⟨i₁, i₂, j₁, j₂, hi1, hj1, h11, h12, h21, h22, hmat⟩
      have hi : i₁ < i₂ := Fin.lt_def.mpr (by omega)
      have hj : j₁ < j₂ := Fin.lt_def.mpr (by omega)
      refine ⟨Or.inl ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22, hmat⟩, ?_⟩
      simp only [hmat, cornerSum_add, Matrix.add_apply, sum_add_distrib,
        sum_cornerSum_interchangeDelta_of_lt hi hj]
      have hdi : (i₂.1 : ℤ) - (i₁.1 : ℤ) = 1 := by omega
      have hdj : (j₂.1 : ℤ) - (j₁.1 : ℤ) = 1 := by omega
      rw [hdi, hdj, one_mul]
    · rcases h2a with ⟨hAj, hCj, hrest⟩
      let i_last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      have hcA : A.colCode j_last = Fin.last m := (A.colCode_eq_last_iff j_last).mpr hAj
      have hcC : C.colCode j_last = i_last.castSucc :=
        (C.forall_apply_eq_ite_iff_colCode j_last i_last).mp hCj
      refine ⟨Or.inr (Or.inl ⟨j_last, i_last, hAj, hCj, hrest⟩), ?_⟩
      rw [sum_cornerSum_single_col_change (j := j_last)
        (by rw [hcC, hcA]; exact Fin.castSucc_lt_last i_last)
        (fun q hq ↦ colCode_eq_iff_forall_apply_eq.mpr fun p ↦ hrest p q hq)]
      have hdi : ((A.colCode j_last).1 : ℤ) - ((C.colCode j_last).1 : ℤ) = 1 := by
        rw [hcA, hcC, Fin.val_last, Fin.val_castSucc]; simp [i_last]; omega
      have hdj : (n : ℤ) - (j_last.1 : ℤ) = 1 := by simp [j_last]; omega
      rw [hdi, hdj, one_mul]
    · rcases h2b with ⟨r, r', hrr', hAj, hCj, hrest⟩
      let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      have hr_lt : r' < r := Fin.lt_def.mpr (by omega)
      have hcA : A.colCode j_last = r.castSucc :=
        (A.forall_apply_eq_ite_iff_colCode j_last r).mp hAj
      have hcC : C.colCode j_last = r'.castSucc :=
        (C.forall_apply_eq_ite_iff_colCode j_last r').mp hCj
      refine ⟨Or.inr (Or.inr (Or.inl ⟨j_last, r', r, hr_lt, hAj, hCj, hrest⟩)), ?_⟩
      rw [sum_cornerSum_single_col_change (j := j_last)
        (by rw [hcC, hcA]; exact Fin.castSucc_lt_castSucc_iff.mpr hr_lt)
        (fun q hq ↦ colCode_eq_iff_forall_apply_eq.mpr fun p ↦ hrest p q hq)]
      have hdi : ((A.colCode j_last).1 : ℤ) - ((C.colCode j_last).1 : ℤ) = 1 := by
        rw [hcA, hcC, Fin.val_castSucc, Fin.val_castSucc]; omega
      have hdj : (n : ℤ) - (j_last.1 : ℤ) = 1 := by simp [j_last]; omega
      rw [hdi, hdj, one_mul]
    · rcases h3 with ⟨hm, j', j, hjj', hAj', hAj, hCj', hCj, hrest⟩
      let i_last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      have hj_lt : j' < j := Fin.lt_def.mpr (by omega)
      have hAj_last : A i_last j = 1 := by have h := hAj i_last; simpa [i_last] using h
      have hcA1 : A.colCode j' = Fin.last m := (A.colCode_eq_last_iff j').mpr hAj'
      have hcA2 : A.colCode j = i_last.castSucc :=
        (A.forall_apply_eq_ite_iff_colCode j i_last).mp hAj
      have hcC1 : C.colCode j' = i_last.castSucc :=
        (C.colCode_eq_castSucc_iff j' i_last).mpr ((hCj' i_last).trans hAj_last)
      have hcC2 : C.colCode j = Fin.last m := (C.colCode_eq_last_iff j).mpr hCj
      refine ⟨Or.inr (Or.inr (Or.inr
        ⟨j', j, hj_lt, hAj', ⟨i_last, by rw [hAj_last]; decide⟩, hCj', hCj, hrest⟩)), ?_⟩
      rw [sum_cornerSum_col_swap hj_lt (by rw [hcA2, hcA1]; exact Fin.castSucc_lt_last i_last)
        (hcC1.trans hcA2.symm) (hcC2.trans hcA1.symm)
        (fun q hq1 hq2 ↦ colCode_eq_iff_forall_apply_eq.mpr fun p ↦ hrest p q hq1 hq2)]
      have hdi : ((A.colCode j').1 : ℤ) - ((A.colCode j).1 : ℤ) = 1 := by
        rw [hcA1, hcA2, Fin.val_last, Fin.val_castSucc]; simp [i_last]; omega
      have hdj : (j.1 : ℤ) - (j'.1 : ℤ) = 1 := by omega
      rw [hdi, hdj, one_mul]
  · rintro ⟨hstep, hsum⟩
    rcases nonnegSRMBruhatStep_iff_colCode.mp hstep with
      ⟨j, hlt, hrest⟩ | ⟨j₁, j₂, hj, hlt, hcC1, hcC2, hrest⟩
    · rw [sum_cornerSum_single_col_change hlt hrest] at hsum
      have hprod : (((A.colCode j).1 : ℤ) - ((C.colCode j).1 : ℤ)) * ((n : ℤ) - (j.1 : ℤ)) = 1 :=
        by omega
      obtain ⟨hd1, hd2⟩ := int_mul_eq_one_of_pos
        (by have := Fin.lt_def.mp hlt; omega) (by have := j.2; omega) hprod
      have hm : 0 < m := by
        have hlt_nat : (C.colCode j).1 < (A.colCode j).1 := Fin.lt_def.mp hlt
        have hle_m : (A.colCode j).1 ≤ m := Nat.le_of_lt_succ (A.colCode j).2; omega
      have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le j.1) j.2
      have hj_eq : j = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by
        have hj_lt : j.1 < n := j.2; change j.1 = n - 1; omega)
      subst hj_eq
      have hC_lt_last : C.colCode ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ < Fin.last m :=
        lt_of_lt_of_le hlt (Fin.le_last _)
      obtain ⟨r', hr'⟩ := Fin.eq_castSucc_of_ne_last hC_lt_last.ne
      generalize hAj_eq : A.colCode ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = rA
      have hd1' : (rA.1 : ℤ) - (r'.1 : ℤ) = 1 := by
        have h : (rA.1 : ℤ) - (r'.castSucc.1 : ℤ) = 1 := by rw [← hAj_eq, hr']; exact hd1
        simpa [Fin.val_castSucc] using h
      revert hAj_eq hd1'
      refine Fin.lastCases (fun hAj_code hd1' ↦ ?_) (fun r hAj_code hd1' ↦ ?_) rA
      · have hr'_eq : r' = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext (by
          rw [Fin.val_last] at hd1'; change (r'.1 : ℕ) = m - 1; omega)
        subst hr'_eq
        exact Or.inr (Or.inl ⟨hm, hn, Or.inl
          ⟨(A.colCode_eq_last_iff _).mp hAj_code,
            (C.forall_apply_eq_ite_iff_colCode _ _).mpr hr'.symm,
            fun p q hq ↦ colCode_eq_iff_forall_apply_eq.mp (hrest q hq) p⟩⟩)
      · have hrr' : r'.1 + 1 = r.1 := by rw [Fin.val_castSucc] at hd1'; omega
        exact Or.inr (Or.inl ⟨hm, hn, Or.inr ⟨r, r', hrr',
          (A.forall_apply_eq_ite_iff_colCode _ _).mpr hAj_code,
          (C.forall_apply_eq_ite_iff_colCode _ _).mpr hr'.symm,
          fun p q hq ↦ colCode_eq_iff_forall_apply_eq.mp (hrest q hq) p⟩⟩)
    · rw [sum_cornerSum_col_swap hj hlt hcC1 hcC2 hrest] at hsum
      have hprod : (((A.colCode j₁).1 : ℤ) - ((A.colCode j₂).1 : ℤ)) *
          ((j₂.1 : ℤ) - (j₁.1 : ℤ)) = 1 := by omega
      obtain ⟨hd1, hd2⟩ := int_mul_eq_one_of_pos
        (by have := Fin.lt_def.mp hlt; omega) (by have := Fin.lt_def.mp hj; omega) hprod
      have hj_step : j₁.1 + 1 = j₂.1 := by omega
      have hA2_lt_last : A.colCode j₂ < Fin.last m := lt_of_lt_of_le hlt (Fin.le_last _)
      obtain ⟨i₁, hi₁⟩ := Fin.eq_castSucc_of_ne_last hA2_lt_last.ne
      generalize hA1_eq : A.colCode j₁ = rA
      have hd1' : (rA.1 : ℤ) - (i₁.1 : ℤ) = 1 := by
        have h : (rA.1 : ℤ) - (i₁.castSucc.1 : ℤ) = 1 := by rw [← hA1_eq, hi₁]; exact hd1
        simpa [Fin.val_castSucc] using h
      have hcC2' : C.colCode j₂ = rA := hcC2.trans hA1_eq
      revert hA1_eq hd1' hcC2'
      refine Fin.lastCases (fun hA1_code hd1' hcC2' ↦ ?_)
        (fun i₂ hA1_code hd1' hcC2' ↦ ?_) rA
      · have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le i₁.1) i₁.2
        have hi₁_eq : i₁ = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext (by
          rw [Fin.val_last] at hd1'; change (i₁.1 : ℕ) = m - 1; omega)
        subst hi₁_eq
        exact Or.inr (Or.inr ⟨hm, j₁, j₂, hj_step, (A.colCode_eq_last_iff j₁).mp hA1_code,
          (A.forall_apply_eq_ite_iff_colCode j₂ _).mpr hi₁.symm,
          fun p ↦ by rw [C.apply_eq_ite_colCode, A.apply_eq_ite_colCode, hcC1],
          (C.colCode_eq_last_iff j₂).mp hcC2',
          fun p q hq1 hq2 ↦ colCode_eq_iff_forall_apply_eq.mp (hrest q hq1 hq2) p⟩)
      · have hi_step : i₁.1 + 1 = i₂.1 := by rw [Fin.val_castSucc] at hd1'; omega
        have hii : i₁ < i₂ := Fin.lt_def.mpr (by omega)
        exact Or.inl ⟨i₁, i₂, j₁, j₂, hi_step, hj_step,
          (by rw [A.apply_eq_ite_colCode, hA1_code, ite_eq_right_iff]
              intro heq; exact absurd (Fin.castSucc_inj.mp heq) hii.ne'),
          (A.colCode_eq_castSucc_iff j₂ i₁).mp hi₁.symm,
          (A.colCode_eq_castSucc_iff j₁ i₂).mp hA1_code,
          (by rw [A.apply_eq_ite_colCode, ← hi₁, ite_eq_right_iff]
              intro heq; exact absurd (Fin.castSucc_inj.mp heq) hii.ne),
          swap_eq_add_interchangeDelta_of_colCode hii hj hA1_code hi₁.symm
            (hcC1.trans hi₁.symm) hcC2' hrest⟩

/-- Every `IsPaperBruhatCoverOp A C` increases `∑ i, ∑ j, cornerSum` by exactly `1`. -/
theorem IsPaperBruhatCoverOp.sum_cornerSum_eq {m n : ℕ} {A C : NonnegSignRestrictedMatrix m n}
    (h : IsPaperBruhatCoverOp A C) :
    ∑ i, ∑ j, (cornerSum C.toMatrix) i j = (∑ i, ∑ j, (cornerSum A.toMatrix) i j) + 1 :=
  (isPaperBruhatCoverOp_iff_nonnegSRMBruhatStep_and_sum_cornerSum_eq.mp h).2

private lemma sum_cornerSum_lt_of_lt {m n : ℕ} {B A : NonnegSignRestrictedMatrix m n}
    (hlt : B < A) :
    ∑ i, ∑ j, (cornerSum A.toMatrix) i j < ∑ i, ∑ j, (cornerSum B.toMatrix) i j := by
  obtain ⟨B', hstep, hB'le⟩ := exists_nonnegSRMBruhatStep_of_lt hlt
  have hle_sum : ∑ i, ∑ j, (cornerSum A.toMatrix) i j ≤ ∑ i, ∑ j, (cornerSum B'.toMatrix) i j :=
    sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ bruhatLE_iff.mp hB'le i j
  exact lt_of_le_of_lt hle_sum hstep.sum_cornerSum_lt

/-- If `C` is obtained from `A` by one of the three unit-jump operations in
`IsPaperBruhatCoverOp A C`, then `A` covers `C` (`CovBy C A`) in
`(NonnegSignRestrictedMatrix m n, ≤_B)`. -/
theorem IsPaperBruhatCoverOp.covBy {m n : ℕ} {A C : NonnegSignRestrictedMatrix m n}
    (h : IsPaperBruhatCoverOp A C) : CovBy C A := by
  obtain ⟨hstep, hsum1⟩ := isPaperBruhatCoverOp_iff_nonnegSRMBruhatStep_and_sum_cornerSum_eq.mp h
  refine ⟨hstep.lt, fun B hCB hBA ↦ ?_⟩
  have h1 := sum_cornerSum_lt_of_lt hBA; have h2 := sum_cornerSum_lt_of_lt hCB; omega

private lemma colCode_le_iff_of_augMatrix_cornerSum_eq {m n : ℕ}
    {B A : NonnegSignRestrictedMatrix m n} {r : Fin (m + 1)} {q : Fin n}
    (hq : (cornerSum (augMatrix B)) r q = (cornerSum (augMatrix A)) r q)
    (hprev : ∀ hp : 0 < q.1,
      (cornerSum (augMatrix B)) r ⟨q.1 - 1, lt_trans (Nat.sub_lt hp zero_lt_one) q.2⟩ =
        (cornerSum (augMatrix A)) r ⟨q.1 - 1, lt_trans (Nat.sub_lt hp zero_lt_one) q.2⟩) :
    B.colCode q ≤ r ↔ A.colCode q ≤ r := by
  have hpcs_eq : (partialColSum (augMatrix B)) r q = (partialColSum (augMatrix A)) r q := by
    rw [partialColSum_eq_cornerSum_sub, partialColSum_eq_cornerSum_sub, hq]
    split_ifs with hp
    · rw [hprev hp]
    · rfl
  rw [augMatrix_partialColSum, augMatrix_partialColSum] at hpcs_eq
  by_cases h1 : B.colCode q ≤ r <;> by_cases h2 : A.colCode q ≤ r <;> simp [h1, h2] at hpcs_eq ⊢

private lemma eq_or_mem_Icc_of_le_iff_outside_Ico {m : ℕ} {r₁ r₂ x y : Fin (m + 1)}
    (hiff : ∀ r : Fin (m + 1), ¬ (r₁ ≤ r ∧ r < r₂) → (x ≤ r ↔ y ≤ r)) :
    (¬ (r₁ ≤ y ∧ y ≤ r₂) → x = y) ∧ ((r₁ ≤ y ∧ y ≤ r₂) → r₁ ≤ x ∧ x ≤ r₂) := by
  refine ⟨fun hnot ↦ ?_, fun ⟨hy1, hy2⟩ ↦ ?_⟩
  · rcases lt_or_ge y r₁ with hylt | hyge
    · have hxy : x ≤ y := (hiff y (fun h ↦ not_lt_of_ge h.1 hylt)).mpr le_rfl
      refine le_antisymm hxy ?_; by_contra! hxlt
      exact not_le_of_gt hxlt ((hiff x (fun h ↦ not_lt_of_ge h.1 (lt_trans hxlt hylt))).mp le_rfl)
    · have hygt : r₂ < y := lt_of_not_ge fun hy2 ↦ hnot ⟨hyge, hy2⟩
      have hy_pos : 0 < y.1 := lt_of_le_of_lt (Nat.zero_le r₂.1) hygt
      let y_prev : Fin (m + 1) := ⟨y.1 - 1, lt_trans (Nat.sub_lt hy_pos zero_lt_one) y.2⟩
      have hr₂_le_prev : r₂ ≤ y_prev := Fin.le_def.mpr (Nat.le_sub_one_of_lt hygt)
      have hxy : x ≤ y := (hiff y (fun h ↦ not_lt_of_ge (le_of_lt hygt) h.2)).mpr le_rfl
      have hnot_x_prev : ¬ x ≤ y_prev := fun hxprev ↦ by
        have hle := Fin.le_def.mp ((hiff y_prev (fun h ↦ not_lt_of_ge hr₂_le_prev h.2)).mp hxprev)
        change y.1 ≤ y.1 - 1 at hle; omega
      exact Fin.ext (by
        have h1 := Fin.le_def.mp hxy
        have h2 : ¬ x.1 ≤ y.1 - 1 := fun hle ↦ hnot_x_prev (Fin.le_def.mpr hle); omega)
  · refine ⟨?_, (hiff r₂ (fun h ↦ lt_irrefl r₂ h.2)).mpr hy2⟩
    rcases Nat.eq_zero_or_pos r₁.1 with hr0 | hr_pos
    · exact Fin.le_def.mpr (by omega)
    · let r_prev : Fin (m + 1) := ⟨r₁.1 - 1, lt_trans (Nat.sub_lt hr_pos zero_lt_one) r₁.2⟩
      have hprev_lt : r_prev < r₁ := Fin.lt_def.mpr (Nat.sub_lt hr_pos zero_lt_one)
      by_contra! hxlt
      have hy_prev : y ≤ r_prev := (hiff r_prev (fun h ↦ not_lt_of_ge h.1 hprev_lt)).mp
        (Fin.le_def.mpr (Nat.le_sub_one_of_lt hxlt))
      exact not_lt_of_ge (le_trans hy1 hy_prev) hprev_lt

private lemma covBy_single_col_unit_rise {m n : ℕ} {A C : NonnegSignRestrictedMatrix m n}
    {j : Fin n} (hunit : (C.colCode j).1 + 1 = (A.colCode j).1)
    (hrest : ∀ q ≠ j, C.colCode q = A.colCode q)
    (hno_right : ∀ q > j, A.colCode q ≠ C.colCode j ∧ A.colCode q ≠ A.colCode j) :
    CovBy C A := by
  have hlt : C.colCode j < A.colCode j := Fin.lt_def.mpr (by omega)
  have hstep : NonnegSRMBruhatStep A C :=
    nonnegSRMBruhatStep_iff_colCode.mpr (Or.inl ⟨j, hlt, hrest⟩)
  rw [covBy_iff_lt_and_eq_or_eq]
  refine ⟨hstep.lt, fun B hCB hBA ↦ ?_⟩
  have hCB_aug := le_iff_bruhatLE_augMatrix.mp hCB
  have hBA_aug := le_iff_bruhatLE_augMatrix.mp hBA
  have hcs_eq : ∀ (r : Fin (m + 1)) (q : Fin n),
      ¬ ((C.colCode j ≤ r ∧ r < A.colCode j) ∧ j ≤ q) →
      (cornerSum (augMatrix B)) r q = (cornerSum (augMatrix A)) r q := fun r q hnot ↦ by
    have hCA := cornerSum_augMatrix_single_col_change hlt hrest r q
    simp only [hnot, ↓reduceIte, add_zero] at hCA
    have h1 := bruhatLE_iff.mp hBA_aug r q; have h2 := bruhatLE_iff.mp hCB_aug r q; omega
  have hout_iff : ∀ (q : Fin n) (r : Fin (m + 1)),
      ¬ (C.colCode j ≤ r ∧ r < A.colCode j) → (B.colCode q ≤ r ↔ A.colCode q ≤ r) :=
    fun q r hnr ↦ colCode_le_iff_of_augMatrix_cornerSum_eq
      (hcs_eq r q fun h ↦ hnr h.1) (fun hp ↦ hcs_eq r _ fun h ↦ hnr h.1)
  have hBq_eq : ∀ q ≠ j, B.colCode q = A.colCode q := fun q hqj ↦ by
    rcases lt_or_gt_of_ne hqj with hq_lt | hq_gt
    · have hall : ∀ r : Fin (m + 1), B.colCode q ≤ r ↔ A.colCode q ≤ r := fun r ↦
        colCode_le_iff_of_augMatrix_cornerSum_eq (hcs_eq r q fun h ↦ not_lt_of_ge h.2 hq_lt)
          (fun hp ↦ hcs_eq r _ fun h ↦ not_lt_of_ge h.2
            (lt_trans (Fin.lt_def.mpr (Nat.sub_lt hp zero_lt_one)) hq_lt))
      exact le_antisymm ((hall (A.colCode q)).mpr le_rfl) ((hall (B.colCode q)).mp le_rfl)
    · have ⟨hne1, hne2⟩ := hno_right q hq_gt
      exact (eq_or_mem_Icc_of_le_iff_outside_Ico (hout_iff q)).1 fun ⟨h1, h2⟩ ↦ hne1 (Fin.ext <| by
        have := Fin.le_def.mp h1; have := Fin.le_def.mp h2; omega)
  have hBj_mem : C.colCode j ≤ B.colCode j ∧ B.colCode j ≤ A.colCode j :=
    (eq_or_mem_Icc_of_le_iff_outside_Ico (hout_iff j)).2 ⟨le_of_lt hlt, le_rfl⟩
  have hBj_cases : B.colCode j = C.colCode j ∨ B.colCode j = A.colCode j := by
    have h1 := Fin.le_def.mp hBj_mem.1; have h2 := Fin.le_def.mp hBj_mem.2
    rcases eq_or_lt_of_le h1 with heq | hgt
    · exact Or.inl (Fin.ext heq.symm)
    · exact Or.inr (Fin.ext (by omega))
  rcases hBj_cases with hBjC | hBjA
  · left; rw [← NonnegSignRestrictedMatrix.ofColCode_colCode B,
      ← NonnegSignRestrictedMatrix.ofColCode_colCode C]
    exact congrArg NonnegSignRestrictedMatrix.ofColCode <| funext fun q ↦ by
      by_cases hqj : q = j
      · exact hqj ▸ hBjC
      · exact (hBq_eq q hqj).trans (hrest q hqj).symm
  · right; rw [← NonnegSignRestrictedMatrix.ofColCode_colCode B,
      ← NonnegSignRestrictedMatrix.ofColCode_colCode A]
    exact congrArg NonnegSignRestrictedMatrix.ofColCode <| funext fun q ↦ by
      by_cases hqj : q = j
      · exact hqj ▸ hBjA
      · exact hBq_eq q hqj

private lemma covBy_empty_rect_swap {m n : ℕ} {A C : NonnegSignRestrictedMatrix m n}
    {j₁ j₂ : Fin n} (hj : j₁ < j₂) (hlt : A.colCode j₂ < A.colCode j₁)
    (hcC1 : C.colCode j₁ = A.colCode j₂) (hcC2 : C.colCode j₂ = A.colCode j₁)
    (hrest : ∀ q, q ≠ j₁ → q ≠ j₂ → C.colCode q = A.colCode q)
    (hemp : ∀ q, j₁ < q → q < j₂ →
      ¬ (A.colCode j₂ ≤ A.colCode q ∧ A.colCode q ≤ A.colCode j₁)) :
    CovBy C A := by
  have hstep : NonnegSRMBruhatStep A C :=
    nonnegSRMBruhatStep_iff_colCode.mpr (Or.inr ⟨j₁, j₂, hj, hlt, hcC1, hcC2, hrest⟩)
  rw [covBy_iff_lt_and_eq_or_eq]
  refine ⟨hstep.lt, fun B hCB hBA ↦ ?_⟩
  have hCB_aug := le_iff_bruhatLE_augMatrix.mp hCB
  have hBA_aug := le_iff_bruhatLE_augMatrix.mp hBA
  have hmat_CA := augMatrix_swap_eq_add_interchangeDelta hj hcC1 hcC2 hrest
  have hcs_eq : ∀ (r : Fin (m + 1)) (q : Fin n),
      ¬ ((A.colCode j₂ ≤ r ∧ r < A.colCode j₁) ∧ (j₁ ≤ q ∧ q < j₂)) →
      (cornerSum (augMatrix B)) r q = (cornerSum (augMatrix A)) r q := fun r q hnot ↦ by
    have hCA : (cornerSum (augMatrix C)) r q = (cornerSum (augMatrix A)) r q := by
      rw [hmat_CA, cornerSum_add_interchangeDelta_of_lt _ hlt hj]; simp [hnot]
    have h1 := bruhatLE_iff.mp hBA_aug r q; have h2 := bruhatLE_iff.mp hCB_aug r q; omega
  have hout_iff : ∀ (q : Fin n) (r : Fin (m + 1)),
      ¬ (A.colCode j₂ ≤ r ∧ r < A.colCode j₁) → (B.colCode q ≤ r ↔ A.colCode q ≤ r) :=
    fun q r hnr ↦ colCode_le_iff_of_augMatrix_cornerSum_eq
      (hcs_eq r q fun h ↦ hnr h.1) (fun hp ↦ hcs_eq r _ fun h ↦ hnr h.1)
  have hBq_eq : ∀ q, q ≠ j₁ → q ≠ j₂ → B.colCode q = A.colCode q := fun q hq1 hq2 ↦ by
    rcases lt_or_gt_of_ne hq1 with hlt1 | hgt1
    · have hall : ∀ r : Fin (m + 1), B.colCode q ≤ r ↔ A.colCode q ≤ r := fun r ↦
        colCode_le_iff_of_augMatrix_cornerSum_eq (hcs_eq r q fun h ↦ not_lt_of_ge h.2.1 hlt1)
          (fun hp ↦ hcs_eq r _ fun h ↦ not_lt_of_ge h.2.1
            (lt_trans (Fin.lt_def.mpr (Nat.sub_lt hp zero_lt_one)) hlt1))
      exact le_antisymm ((hall (A.colCode q)).mpr le_rfl) ((hall (B.colCode q)).mp le_rfl)
    · rcases lt_or_gt_of_ne hq2 with hlt2 | hgt2
      · exact (eq_or_mem_Icc_of_le_iff_outside_Ico (hout_iff q)).1 (hemp q hgt1 hlt2)
      · have hall : ∀ r : Fin (m + 1), B.colCode q ≤ r ↔ A.colCode q ≤ r := fun r ↦
          colCode_le_iff_of_augMatrix_cornerSum_eq
            (hcs_eq r q fun h ↦ not_lt_of_ge (le_of_lt hgt2) h.2.2)
            (fun hp ↦ hcs_eq r _ fun h ↦ not_lt_of_ge
              (Fin.le_def.mpr (Nat.le_sub_one_of_lt hgt2)) h.2.2)
        exact le_antisymm ((hall (A.colCode q)).mpr le_rfl) ((hall (B.colCode q)).mp le_rfl)
  have hBj₁_mem : A.colCode j₂ ≤ B.colCode j₁ ∧ B.colCode j₁ ≤ A.colCode j₁ :=
    (eq_or_mem_Icc_of_le_iff_outside_Ico (hout_iff j₁)).2 ⟨le_of_lt hlt, le_rfl⟩
  have hBj₂_mem : A.colCode j₂ ≤ B.colCode j₂ ∧ B.colCode j₂ ≤ A.colCode j₁ :=
    (eq_or_mem_Icc_of_le_iff_outside_Ico (hout_iff j₂)).2 ⟨le_rfl, le_of_lt hlt⟩
  have hpair_sum : ∀ r : Fin (m + 1),
      (if B.colCode j₁ ≤ r then (1 : ℤ) else 0) + (if B.colCode j₂ ≤ r then 1 else 0) =
        (if A.colCode j₁ ≤ r then 1 else 0) + (if A.colCode j₂ ≤ r then 1 else 0) := fun r ↦ by
    have hcs_j₂ := hcs_eq r j₂ (fun h ↦ lt_irrefl j₂ h.2.2)
    simp only [augMatrix_cornerSum] at hcs_j₂
    let S : Finset (Fin n) := univ.filter (· ≤ j₂); let P : Finset (Fin n) := {j₁, j₂}
    have hPsub : P ⊆ S := fun s hs ↦ by
      rcases mem_insert.mp hs with rfl | hs2
      · exact mem_filter.mpr ⟨mem_univ _, le_of_lt hj⟩
      · rw [mem_singleton.mp hs2]; exact mem_filter.mpr ⟨mem_univ j₂, le_rfl⟩
    rw [← sum_sdiff hPsub] at hcs_j₂; conv_rhs at hcs_j₂ => rw [← sum_sdiff hPsub]
    have hsdiff_eq : (∑ s ∈ S \ P, if B.colCode s ≤ r then (1 : ℤ) else 0) =
        ∑ s ∈ S \ P, if A.colCode s ≤ r then 1 else 0 :=
      sum_congr rfl fun s hs ↦ by
        simp only [P, mem_sdiff, mem_insert, mem_singleton, not_or] at hs
        rw [hBq_eq s hs.2.1 hs.2.2]
    rw [hsdiff_eq, sum_pair hj.ne, sum_pair hj.ne] at hcs_j₂; omega
  have hr₁_pos : 0 < (A.colCode j₁).1 := lt_of_le_of_lt (Nat.zero_le _) hlt
  let r_prev : Fin (m + 1) :=
    ⟨(A.colCode j₁).1 - 1, lt_trans (Nat.sub_lt hr₁_pos zero_lt_one) (A.colCode j₁).2⟩
  have hr₂_le_prev : A.colCode j₂ ≤ r_prev := Fin.le_def.mpr (Nat.le_sub_one_of_lt hlt)
  have hprev_lt : r_prev < A.colCode j₁ := Fin.lt_def.mpr (Nat.sub_lt hr₁_pos zero_lt_one)
  have hsum_lo := hpair_sum (A.colCode j₂)
  simp only [not_le.mpr hlt, le_rfl, ↓reduceIte, zero_add] at hsum_lo
  have hsum_hi := hpair_sum r_prev
  simp only [not_le.mpr hprev_lt, hr₂_le_prev, ↓reduceIte, zero_add] at hsum_hi
  by_cases hBj₁_lo : B.colCode j₁ ≤ A.colCode j₂
  · have hBj₁_eq : B.colCode j₁ = A.colCode j₂ := le_antisymm hBj₁_lo hBj₁_mem.1
    have hBj₂_nprev : ¬ B.colCode j₂ ≤ r_prev := fun hle_p ↦ by
      simp only [hBj₁_eq, hr₂_le_prev, hle_p, ↓reduceIte] at hsum_hi; omega
    have hBj₂_eq : B.colCode j₂ = A.colCode j₁ := le_antisymm hBj₂_mem.2
      (Fin.le_def.mpr <| by simp [Fin.le_def, r_prev] at hBj₂_nprev; omega)
    left; rw [← NonnegSignRestrictedMatrix.ofColCode_colCode B,
      ← NonnegSignRestrictedMatrix.ofColCode_colCode C]
    exact congrArg NonnegSignRestrictedMatrix.ofColCode <| funext fun q ↦ by
      by_cases hq1 : q = j₁
      · exact hq1 ▸ hBj₁_eq.trans hcC1.symm
      · by_cases hq2 : q = j₂
        · exact hq2 ▸ hBj₂_eq.trans hcC2.symm
        · exact (hBq_eq q hq1 hq2).trans (hrest q hq1 hq2).symm
  · simp only [hBj₁_lo, ↓reduceIte, zero_add] at hsum_lo
    have hBj₂_lo : B.colCode j₂ ≤ A.colCode j₂ := by
      split_ifs at hsum_lo with h <;> [exact h; omega]
    have hBj₂_eq : B.colCode j₂ = A.colCode j₂ := le_antisymm hBj₂_lo hBj₂_mem.1
    have hBj₁_nprev : ¬ B.colCode j₁ ≤ r_prev := fun hle_p ↦ by
      simp only [hBj₂_eq, hr₂_le_prev, hle_p, ↓reduceIte] at hsum_hi; omega
    have hBj₁_eq : B.colCode j₁ = A.colCode j₁ := le_antisymm hBj₁_mem.2
      (Fin.le_def.mpr <| by simp [Fin.le_def, r_prev] at hBj₁_nprev; omega)
    right; rw [← NonnegSignRestrictedMatrix.ofColCode_colCode B,
      ← NonnegSignRestrictedMatrix.ofColCode_colCode A]
    exact congrArg NonnegSignRestrictedMatrix.ofColCode <| funext fun q ↦ by
      by_cases hq1 : q = j₁
      · exact hq1 ▸ hBj₁_eq
      · by_cases hq2 : q = j₂
        · exact hq2 ▸ hBj₂_eq
        · exact hBq_eq q hq1 hq2

/-- **Sharp Cover Relation Characterization in `(𝒮⁺_{m,n}, ≤_B)`**: `A` covers `C` (`CovBy C A`) in
`NonnegSignRestrictedMatrix m n` if and only if either:
1. **(Single-column unit rise)** `C.colCode` decreases `A.colCode` by `1` at a single column `j`,
   and no column `q > j` has `A.colCode q` equal to `C.colCode j` or `A.colCode j`, or
2. **(Empty-rectangle column swap)** `C.colCode` swaps `A.colCode j₁` and `A.colCode j₂` for some
   `j₁ < j₂` with `A.colCode j₂ < A.colCode j₁`, and no intermediate column `j₁ < q < j₂` has
   `A.colCode q ∈ [A.colCode j₂, A.colCode j₁]`. -/
theorem NonnegSignRestrictedMatrix.covBy_iff {m n : ℕ} {A C : NonnegSignRestrictedMatrix m n} :
    CovBy C A ↔
      (∃ j : Fin n, (C.colCode j).1 + 1 = (A.colCode j).1 ∧
        (∀ q ≠ j, C.colCode q = A.colCode q) ∧
        ∀ q > j, A.colCode q ≠ C.colCode j ∧ A.colCode q ≠ A.colCode j) ∨
      (∃ j₁ j₂ : Fin n, j₁ < j₂ ∧ A.colCode j₂ < A.colCode j₁ ∧
        C.colCode j₁ = A.colCode j₂ ∧ C.colCode j₂ = A.colCode j₁ ∧
        (∀ q, q ≠ j₁ → q ≠ j₂ → C.colCode q = A.colCode q) ∧
        ∀ q, j₁ < q → q < j₂ →
          ¬ (A.colCode j₂ ≤ A.colCode q ∧ A.colCode q ≤ A.colCode j₁)) := by
  constructor
  · intro hcov
    obtain ⟨B₀, hstepB₀, hB₀A⟩ := exists_nonnegSRMBruhatStep_of_lt hcov.lt
    have hB₀_eq : B₀ = A := eq_of_le_of_not_lt hB₀A (hcov.2 hstepB₀.lt)
    subst hB₀_eq
    rcases nonnegSRMBruhatStep_iff_colCode.mp hstepB₀ with
      ⟨j, hlt, hrest⟩ | ⟨j₁, j₂, hj, hlt, hcC1, hcC2, hrest⟩
    · refine Or.inl ⟨j, ?_, hrest, fun q hqj ↦ ⟨?_, ?_⟩⟩
      · by_contra hgap
        have hlt2 : (C.colCode j).1 + 1 < (B₀.colCode j).1 := by have := Fin.lt_def.mp hlt; omega
        let r_mid : Fin (m + 1) := ⟨(C.colCode j).1 + 1, lt_trans hlt2 (B₀.colCode j).2⟩
        let B := ofColCode (Function.update B₀.colCode j r_mid)
        have hAB : NonnegSRMBruhatStep B₀ B := nonnegSRMBruhatStep_iff_colCode.mpr <| Or.inl
          ⟨j, by simp [B, r_mid, Fin.lt_def, hlt2],
            fun s hs ↦ by simp [B, Function.update_of_ne hs]⟩
        have hBC : NonnegSRMBruhatStep B C := nonnegSRMBruhatStep_iff_colCode.mpr <| Or.inl
          ⟨j, by simp [B, r_mid, Fin.lt_def],
            fun s hs ↦ by simp [B, Function.update_of_ne hs, hrest s hs]⟩
        exact hcov.2 hBC.lt hAB.lt
      · intro hAq_eq
        let B := ofColCode (Function.update (Function.update B₀.colCode j (C.colCode j))
          q (B₀.colCode j))
        have hAB : NonnegSRMBruhatStep B₀ B := nonnegSRMBruhatStep_iff_colCode.mpr <| Or.inr
          ⟨j, q, hqj, hAq_eq ▸ hlt, by simp [B, Function.update_of_ne hqj.ne, hAq_eq], by simp [B],
            fun s hs1 hs2 ↦ by simp [B, Function.update_of_ne hs2, Function.update_of_ne hs1]⟩
        have hBC : NonnegSRMBruhatStep B C := nonnegSRMBruhatStep_iff_colCode.mpr <| Or.inl
          ⟨q, by simp [B, hrest q hqj.ne', hAq_eq, hlt], fun s hs ↦ by
            by_cases hsj : s = j
            · subst s; simp [B, Function.update_of_ne hqj.ne]
            · simp [B, Function.update_of_ne hs, Function.update_of_ne hsj, hrest s hsj]⟩
        exact hcov.2 hBC.lt hAB.lt
      · intro hAq_eq
        let B := ofColCode (Function.update B₀.colCode q (C.colCode j))
        have hAB : NonnegSRMBruhatStep B₀ B := nonnegSRMBruhatStep_iff_colCode.mpr <| Or.inl
          ⟨q, by simp [B, hAq_eq, hlt], fun s hs ↦ by simp [B, Function.update_of_ne hs]⟩
        have hBC : NonnegSRMBruhatStep B C := nonnegSRMBruhatStep_iff_colCode.mpr <| Or.inr
          ⟨j, q, hqj, by simp [B, Function.update_of_ne hqj.ne, hlt], by simp [B],
            by simp [B, Function.update_of_ne hqj.ne, hrest q hqj.ne', hAq_eq],
            fun s hs1 hs2 ↦ by simp [B, Function.update_of_ne hs2, hrest s hs1]⟩
        exact hcov.2 hBC.lt hAB.lt
    · refine Or.inr ⟨j₁, j₂, hj, hlt, hcC1, hcC2, hrest, fun q hq1 hq2 ⟨hlo, hhi⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le hhi with hAq_top | hAq_lt
      · let B := ofColCode (Function.update (Function.update B₀.colCode q (B₀.colCode j₂))
          j₂ (B₀.colCode j₁))
        have hAB : NonnegSRMBruhatStep B₀ B := nonnegSRMBruhatStep_iff_colCode.mpr <| Or.inr
          ⟨q, j₂, hq2, hAq_top ▸ hlt, by simp [B, Function.update_of_ne hq2.ne],
            by simp [B, hAq_top],
            fun s hs1 hs2 ↦ by simp [B, Function.update_of_ne hs2, Function.update_of_ne hs1]⟩
        have hBC : NonnegSRMBruhatStep B C := nonnegSRMBruhatStep_iff_colCode.mpr <| Or.inr
          ⟨j₁, q, hq1,
            by simp [B, Function.update_of_ne hq2.ne, Function.update_of_ne hj.ne,
              Function.update_of_ne hq1.ne, hlt],
            by simp [B, Function.update_of_ne hq2.ne, hcC1],
            by simp [B, Function.update_of_ne hj.ne, Function.update_of_ne hq1.ne,
              hrest q hq1.ne' hq2.ne, hAq_top],
            fun s hs1 hs2 ↦ by
              by_cases hsj₂ : s = j₂
              · subst s; simp [B, hcC2]
              · simp [B, Function.update_of_ne hsj₂, Function.update_of_ne hs2, hrest s hs1 hsj₂]⟩
        exact hcov.2 hBC.lt hAB.lt
      · let B₁ := ofColCode (Function.update (Function.update B₀.colCode j₁ (B₀.colCode q))
          q (B₀.colCode j₁))
        let B₂ := ofColCode (Function.update (Function.update (Function.update B₀.colCode j₁
          (B₀.colCode q)) q (B₀.colCode j₂)) j₂ (B₀.colCode j₁))
        have hAB₁ : NonnegSRMBruhatStep B₀ B₁ := nonnegSRMBruhatStep_iff_colCode.mpr <| Or.inr
          ⟨j₁, q, hq1, hAq_lt, by simp [B₁, Function.update_of_ne hq1.ne], by simp [B₁],
            fun s hs1 hs2 ↦ by simp [B₁, Function.update_of_ne hs2, Function.update_of_ne hs1]⟩
        have hB₁B₂ : NonnegSRMBruhatStep B₁ B₂ := nonnegSRMBruhatStep_iff_colCode.mpr <| Or.inr
          ⟨q, j₂, hq2,
            by simp [B₁, Function.update_of_ne hq2.ne', Function.update_of_ne hj.ne', hlt],
            by simp [B₁, B₂, Function.update_of_ne hq2.ne, Function.update_of_ne hq2.ne',
              Function.update_of_ne hj.ne'],
            by simp [B₁, B₂],
            fun s hs1 hs2 ↦ by
              by_cases hsj₁ : s = j₁
              · subst s; simp [B₁, B₂, Function.update_of_ne hj.ne, Function.update_of_ne hq1.ne]
              · simp [B₁, B₂, Function.update_of_ne hs2, Function.update_of_ne hs1,
                  Function.update_of_ne hsj₁]⟩
        have hCB₂ : C ≤ B₂ := by
          rcases eq_or_lt_of_le hlo with hAq_bot | hAq_gt
          · have hB₂_eq : B₂ = C := by
              rw [← ofColCode_colCode C]
              exact congrArg ofColCode <| funext fun s ↦ by
                by_cases hs1 : s = j₁
                · subst s; simp [Function.update_of_ne hj.ne, Function.update_of_ne hq1.ne,
                    hcC1, hAq_bot]
                · by_cases hs2 : s = j₂
                  · subst s; simp [hcC2]
                  · by_cases hsq : s = q
                    · subst s; simp [Function.update_of_ne hq2.ne, hrest q hq1.ne' hq2.ne, hAq_bot]
                    · simp [Function.update_of_ne hs2, Function.update_of_ne hsq,
                        Function.update_of_ne hs1, hrest s hs1 hs2]
            exact hB₂_eq ▸ le_rfl
          · refine NonnegSRMBruhatStep.le <| nonnegSRMBruhatStep_iff_colCode.mpr
              (Or.inr ⟨j₁, q, hq1, ?_, ?_, ?_, ?_⟩)
            · simp [B₂, Function.update_of_ne hq2.ne, Function.update_of_ne hj.ne,
                Function.update_of_ne hq1.ne, hAq_gt]
            · simp [B₂, Function.update_of_ne hq2.ne, hcC1]
            · simp [B₂, Function.update_of_ne hj.ne, Function.update_of_ne hq1.ne,
                hrest q hq1.ne' hq2.ne]
            · intro s hs1 hs2
              by_cases hsj₂ : s = j₂
              · subst s; simp [B₂, hcC2]
              · simp [B₂, Function.update_of_ne hsj₂, Function.update_of_ne hs2,
                  Function.update_of_ne hs1, hrest s hs1 hsj₂]
        exact hcov.2 (lt_of_le_of_lt hCB₂ hB₁B₂.lt) hAB₁.lt
  · rintro (⟨_, hunit, hrest, hno_right⟩ | ⟨_, _, hj, hlt, hcC1, hcC2, hrest, hemp⟩)
    · exact covBy_single_col_unit_rise hunit hrest hno_right
    · exact covBy_empty_rect_swap hj hlt hcC1 hcC2 hrest hemp

/-- Upper `2 × 2` counterexample matrix `A = ![![0, 1], ![0, 0]]` in
`NonnegSignRestrictedMatrix 2 2` (matrix `(c)` of the `2 × 2` Bruhat Hasse diagram). -/
def bruhatCoverCounterexampleTop : NonnegSignRestrictedMatrix 2 2 :=
  ⟨Matrix.of ![![0, 1], ![0, 0]], by decide⟩

/-- Lower `2 × 2` counterexample matrix `C = ![![1, 0], ![0, 0]]` in
`NonnegSignRestrictedMatrix 2 2` (matrix `(b)` of the `2 × 2` Bruhat Hasse diagram). -/
def bruhatCoverCounterexampleBot : NonnegSignRestrictedMatrix 2 2 :=
  ⟨Matrix.of ![![1, 0], ![0, 0]], by decide⟩

/-- In `(NonnegSignRestrictedMatrix 2 2, ≤_B)`, `bruhatCoverCounterexampleTop`
(`![![0, 1], ![0, 0]]`) covers `bruhatCoverCounterexampleBot` (`![![1, 0], ![0, 0]]`), yet
`¬ IsPaperBruhatCoverOp bruhatCoverCounterexampleTop bruhatCoverCounterexampleBot` and the total
corner-sum jumps from `2` to `4` (difference `2 ≠ 1`). -/
theorem covBy_bruhatCoverCounterexample :
    CovBy bruhatCoverCounterexampleBot bruhatCoverCounterexampleTop ∧
      ¬ IsPaperBruhatCoverOp bruhatCoverCounterexampleTop bruhatCoverCounterexampleBot ∧
      ∑ i, ∑ j, (cornerSum bruhatCoverCounterexampleBot.toMatrix) i j = 4 ∧
      ∑ i, ∑ j, (cornerSum bruhatCoverCounterexampleTop.toMatrix) i j = 2 := by
  have hsum_bot : ∑ i, ∑ j, (cornerSum bruhatCoverCounterexampleBot.toMatrix) i j = 4 := by decide
  have hsum_top : ∑ i, ∑ j, (cornerSum bruhatCoverCounterexampleTop.toMatrix) i j = 2 := by decide
  have hnot_op :
      ¬ IsPaperBruhatCoverOp bruhatCoverCounterexampleTop bruhatCoverCounterexampleBot := by
    intro hop; have h1 := hop.sum_cornerSum_eq; omega
  have hcov : CovBy bruhatCoverCounterexampleBot bruhatCoverCounterexampleTop := by
    rw [NonnegSignRestrictedMatrix.covBy_iff]
    refine Or.inr ⟨0, 1, by decide, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · decide
    · intro q hq0 hq1; fin_cases q <;> contradiction
    · intro q hq0 hq1; fin_cases q <;> omega
  exact ⟨hcov, hnot_op, hsum_bot, hsum_top⟩

/-- At `(m, n) = (2, 2)`, `CovBy C A` in `NonnegSignRestrictedMatrix 2 2` is not equivalent to
`IsPaperBruhatCoverOp A C`. -/
theorem not_forall_covBy_iff_isPaperBruhatCoverOp :
    ¬ ∀ A C : NonnegSignRestrictedMatrix 2 2, (CovBy C A ↔ IsPaperBruhatCoverOp A C) := by
  intro hall
  obtain ⟨hcov, hnot_op, -, -⟩ := covBy_bruhatCoverCounterexample
  exact hnot_op ((hall bruhatCoverCounterexampleTop bruhatCoverCounterexampleBot).mp hcov)

end BruhatCovers

end Papers.arxiv_2101_04150
