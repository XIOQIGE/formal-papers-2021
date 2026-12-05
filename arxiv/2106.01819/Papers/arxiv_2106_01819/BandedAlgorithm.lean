/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Maciążek, Uzy Smilansky, "Can one
   hear a matrix? Recovering a real symmetric matrix from its spectral data", arXiv:2106.01819,
   https://arxiv.org/abs/2106.01819, DOI: https://doi.org/10.1007/s00023-021-01135-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01819.DegenerateReduction

/-!
# `(2d + 1)`-Banded Algorithm, Repaired Sphere Condition, and Hyperplane Necessary Bounds

This module formalizes Section 3.3 of Maciążek–Smilansky
(`arXiv:2106.01819`), specializing the one-step telescopic bordered reconstruction to
`(2d + 1)`-diagonal (`Matrix.IsBanded d d`) real symmetric matrices:

1. **Banded column sparsity**: vanishing of `leadingBorderVec A hn k` for `k.1 + d < n`
   (1-based `k = 1, ..., n - d`), preservation of `Matrix.IsBanded d d` under
   `Matrix.leadingPrincipalSubmatrix`, and exact characterization of
   `(symBorderMatrix A v h).IsBanded d d` (including automatic preservation for `n ≤ d`).
2. **Sign-indexed candidate border vectors (`\label{ans}`, Eq 605)**:
   `bandedCandidateVec b xi s` for `s : Fin n → Bool`, Parseval/dot-product identities,
   link to `Matrix.borderedOffDiag`, and validity of all `2 ^ n` sign choices when `n ≤ d`.
3. **Repaired sphere condition (`\label{sphere-condition}`, Eq 611 vs Algorithm 1 line 624)**:
   `bandedTailNormSq d v` summing `v k ^ 2` over `n ≤ k.1 + d` (0-based `n - d .. n - 1`,
   matching 1-based `n - d + 1 .. n` in Algorithm 1), orthogonal norm decomposition, and exact
   equivalence `(∀ k : Fin n, k.1 + d < n → v k = 0) ↔ bandedTailNormSq d v = Rsq` when
   `v ⬝ᵥ v = Rsq`.
4. **Algorithm 1 (`\label{step-alg}`, lines 614–630)**:
   `stepAlgSolutions d b xi Rsq ε`, `≤ 2 ^ n` cardinality bound, monotonicity in `ε`,
   antipodal symmetry, small-`ε` exactness (`∃ ε₀ > 0, ...`), and soundness/completeness at `ε = 0`.
5. **Hyperplane distance necessary condition (Eq 644)**:
   `|leadingBorderVec A hn ⬝ᵥ ⇑(b r)| ≤ leadingBorderRadius A hn * √(bandedTailNormSq d ⇑(b r))`
   and quotient bound when `0 < bandedTailNormSq d ⇑(b r)`.
6. **Non-regular banded matrices (Remark, lines 646–648)**:
   `degenerateCandidateVec` and `degenerateStepAlgSolutions`, connecting Theorem 6
   (`thm_degenerate_case_II_III`, `thm_degenerate_case_I_repaired`) to banded
   sparsity with `≤ 2 ^ (Dᶜ.card)` reduced sign filtering.
7. **Non-vacuity witnesses**:
   `stepAlgSolutions` and Eq (644) verified on `Matrix.symTridiag 4 0 (fun _ ↦ 1)`
   (`d = 1`, `n = 3`) and `Matrix.pentaWitnessFive` (`d = 2`, `n = 4`), plus a degenerate
   `(1, 1)`-banded `4 × 4` witness.

## Main declarations

* `isBanded_leadingPrincipalSubmatrix`, `isBanded_leadingBorderVec_eq_zero`,
  `isBanded_symBorderMatrix_iff`, `isBanded_symBorderMatrix_step_iff`,
  `isBanded_symBorderMatrix_of_le`
* `bandedCandidateVec`, `bandedCandidateVec_def`,
  `bandedCandidateVec_dotProduct`, `bandedCandidateVec_dotProduct_self`,
  `bandedCandidateVec_eq_borderedOffDiag`, `bandedCandidateVec_valid_of_le`
* `bandedTailNormSq`, `bandedTailNormSq_def`,
  `dotProduct_self_eq_head_add_bandedTailNormSq`,
  `forall_lt_eq_zero_iff_bandedTailNormSq_eq`
* `stepAlgSolutions`, `stepAlgSolutions_def`, `mem_stepAlgSolutions_iff`,
  `card_stepAlgSolutions_le`, `stepAlgSolutions_mono`,
  `neg_mem_stepAlgSolutions_iff`, `exists_pos_stepAlgSolutions_eq_zero`,
  `sum_nodal_sqrt_sq_eq_dotProduct`, `stepAlgSolutions_iff_symBorderMatrix_isBanded`
* `isBanded_abs_leadingBorderVec_dotProduct_le`,
  `isBanded_hyperplane_dist_le_leadingBorderRadius`
* `degenerateCandidateVec`, `degenerateStepAlgSolutions`,
  `mem_degenerateStepAlgSolutions_of_orth`, `degenerateBanded_case_II_III`,
  `degenerateBanded_case_I`
* `symTridiag_four_stepAlgSolutions_witness`,
  `pentaWitnessFive_stepAlgSolutions_witness`,
  `degenerateBanded_witness_fin_four`

## Source correspondence

* `Inversion.tex` (`arXiv:2106.01819`), Section 3.3
  (`\label{sub:d-banded}`, lines 600–648): column sparsity (lines 601, 608), `\label{ans}`
  (Eq 605), `\label{sphere-condition}` (Eq 611 vs line 624), Algorithm 1 (`\label{step-alg}`,
  lines 614–630), hyperplane distance bound (Eq 644), and non-regular remark (lines 646–648).

## Formalization notes

* Eq (611): the 1-based summation limits `n - d .. n - 1` omit the
  final entry `n` and include the vanishing index `n - d`, whereas Algorithm 1 (line 624) gives
  the correct 1-based range `n - d + 1 .. n` (0-based `n - d .. n - 1`, i.e., `n ≤ k.1 + d`),
  formalized in `bandedTailNormSq` and `forall_lt_eq_zero_iff_bandedTailNormSq_eq`.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2106_01819

open Matrix

private lemma orthonormalBasis_dotProduct_eq_ite {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    (⇑(b i) : Fin n → ℝ) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
  rw [← star_trivial ⇑(b j), ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_comm]
  exact orthonormal_iff_ite.mp b.orthonormal i j

/-! ### 1. `(2d + 1)`-Diagonal Column Sparsity and Border Preservation -/

section BandedSparsity

/-- Every leading principal submatrix of an `(l, u)`-banded matrix is `(l, u)`-banded. -/
theorem isBanded_leadingPrincipalSubmatrix {N n l u : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin N) (Fin N) R} (hA : A.IsBanded l u) (hn : n ≤ N) :
    (A.leadingPrincipalSubmatrix hn).IsBanded l u := by
  rw [isBanded_def]; intro i j hgt; rw [leadingPrincipalSubmatrix_apply]
  exact hA (Fin.castLE hn i) (Fin.castLE hn j) (by simpa [Fin.val_castLE] using hgt)

/-- For a `(d, d)`-banded `N × N` matrix `A` and `n + 1 ≤ N`, `leadingBorderVec A hn k = 0`
whenever `k.1 + d < n` (1-based `k = 1, ..., n - d` when `d < n`). -/
theorem isBanded_leadingBorderVec_eq_zero {N n d : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin N) (Fin N) R} (hA : A.IsBanded d d) (hn : n + 1 ≤ N)
    {k : Fin n} (hk : k.1 + d < n) : leadingBorderVec A hn k = 0 := by
  rw [leadingBorderVec_apply]
  exact hA (Fin.castLE hn k.castSucc) (Fin.castLE hn (Fin.last n)) (Or.inr (by dsimp; omega))

/-- Characterization of `(d, d)`-bandedness for a bordered matrix `symBorderMatrix A v h`. -/
theorem isBanded_symBorderMatrix_iff {n d : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (h : R) :
    (symBorderMatrix A v h).IsBanded d d ↔
      A.IsBanded d d ∧ ∀ k : Fin n, k.1 + d < n → v k = 0 := by
  rw [isBanded_def, isBanded_def]
  constructor
  · intro hM
    refine ⟨fun i j hij ↦ ?_, fun k hk ↦ ?_⟩
    · simpa using hM i.castSucc j.castSucc (by simpa [Fin.val_castSucc] using hij)
    · simpa using hM k.castSucc (Fin.last n) (Or.inr (by simp; omega))
  · rintro ⟨hA, hv⟩ i j hgt
    induction i using Fin.lastCases with
    | last => induction j using Fin.lastCases with
      | last => simp only [Fin.val_last, sub_self, gt_iff_lt, or_self] at hgt; omega
      | cast j' => rw [symBorderMatrix_apply_last_castSucc]
                   exact hv j' (by simp only [Fin.val_last, Fin.val_castSucc] at hgt; omega)
    | cast i' => induction j using Fin.lastCases with
      | last => rw [symBorderMatrix_apply_castSucc_last]
                exact hv i' (by simp only [Fin.val_castSucc, Fin.val_last] at hgt; omega)
      | cast j' => rw [symBorderMatrix_apply_castSucc_castSucc]
                   exact hA i' j' (by simpa [Fin.val_castSucc] using hgt)

/-- Given `A.IsBanded d d`, `(symBorderMatrix A v h).IsBanded d d` holds if and only if
`v k = 0` for all `k : Fin n` with `k.1 + d < n`. -/
theorem isBanded_symBorderMatrix_step_iff {n d : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsBanded d d) (v : Fin n → R) (h : R) :
    (symBorderMatrix A v h).IsBanded d d ↔ ∀ k : Fin n, k.1 + d < n → v k = 0 := by
  rw [isBanded_symBorderMatrix_iff]; exact and_iff_right hA

/-- When `n ≤ d`, every border vector `v : Fin n → R` and corner `h : R` preserve
`(d, d)`-bandedness. -/
theorem isBanded_symBorderMatrix_of_le {n d : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsBanded d d) (hd : n ≤ d)
    (v : Fin n → R) (h : R) : (symBorderMatrix A v h).IsBanded d d :=
  (isBanded_symBorderMatrix_step_iff hA v h).mpr fun k hk ↦ False.elim (by omega)

end BandedSparsity

/-! ### 2. Sign-Indexed Candidate Border Vectors (`\label{ans}`, Eq 605) -/

section CandidateVectors

/-- Sign-indexed candidate border vector `|a^{(n)}(\mathbf{s})⟩` from Eq (605), where
`s : Fin n → Bool` chooses the sign `±1` of each eigenbasis overlap `|xi r|`. -/
@[expose] noncomputable def bandedCandidateVec {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (s : Fin n → Bool) : Fin n → ℝ :=
  ∑ r : Fin n, ((if s r then (1 : ℝ) else -1) * |xi r|) • ⇑(b r)

theorem bandedCandidateVec_def {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (s : Fin n → Bool) :
    bandedCandidateVec b xi s = ∑ r : Fin n, ((if s r then (1 : ℝ) else -1) * |xi r|) • ⇑(b r) :=
  rfl

@[simp]
theorem bandedCandidateVec_dotProduct {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (s : Fin n → Bool) (r : Fin n) :
    bandedCandidateVec b xi s ⬝ᵥ ⇑(b r) = (if s r then (1 : ℝ) else -1) * |xi r| := by
  rw [bandedCandidateVec_def, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, orthonormalBasis_dotProduct_eq_ite, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Negating all Boolean signs negates `bandedCandidateVec`. -/
@[simp]
theorem bandedCandidateVec_not {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (s : Fin n → Bool) :
    bandedCandidateVec b xi (fun r ↦ !s r) = -bandedCandidateVec b xi s := by
  rw [bandedCandidateVec_def, bandedCandidateVec_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  cases s r <;> simp [neg_smul]

/-- Parseval identity for `bandedCandidateVec`: its Euclidean norm squared is `∑ r, xi r ^ 2`,
independent of the sign vector `s`. -/
theorem bandedCandidateVec_dotProduct_self {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (s : Fin n → Bool) :
    bandedCandidateVec b xi s ⬝ᵥ bandedCandidateVec b xi s = ∑ r : Fin n, xi r ^ 2 := by
  rw [dotProduct_self_eq_sum_orthonormalBasis b (bandedCandidateVec b xi s)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [bandedCandidateVec_dotProduct, mul_pow, sq_abs]; cases s r <;> norm_num

/-- Identification of `bandedCandidateVec` with `borderedOffDiag` when `xi` equals the Gow nodal
square-root overlaps. -/
theorem bandedCandidateVec_eq_borderedOffDiag {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {lam : Fin n → ℝ} {mu : Fin (n + 1) → ℝ} {xi : Fin n → ℝ}
    (hxi : ∀ r : Fin n,
      xi r = Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))))
    (s : Fin n → Bool) :
    bandedCandidateVec b xi s = borderedOffDiag b lam mu (fun r ↦ if s r then 1 else -1) := by
  rw [bandedCandidateVec_def, borderedOffDiag_def]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hxi r, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma symBorderMatrix_bandedCandidateVec_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {lam : Fin n → ℝ} (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) {mu : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) (hmu : StrictMono mu)
    (hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ)
    {xi : Fin n → ℝ}
    (hxi : ∀ r : Fin n,
      xi r = Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))))
    (s : Fin n → Bool) :
    ∃ hM : (symBorderMatrix A (bandedCandidateVec b xi s) (borderedDiag lam mu)).IsHermitian,
      ∀ k : Fin (Fintype.card (Fin (n + 1))),
        hM.eigenvaluesInc k = mu (Fin.cast (Fintype.card_fin (n + 1)) k) := by
  have hs_sq : ∀ r : Fin n, (if s r then (1 : ℝ) else -1) ^ 2 = 1 := fun r ↦ by
    cases s r <;> norm_num
  have hex := eigenvaluesInc_symBorderMatrix_borderedOffDiag hA hb hlam hmu hinter hs_sq
  have hM : (symBorderMatrix A (bandedCandidateVec b xi s) (borderedDiag lam mu)).IsHermitian :=
    (isHermitian_symBorderMatrix_iff_of_trivialStar _ _ _).mpr hA
  refine ⟨hM, fun k ↦ ?_⟩
  rw [IsHermitian.eigenvaluesInc_congr (congrArg (fun v ↦ symBorderMatrix A v (borderedDiag lam mu))
    (bandedCandidateVec_eq_borderedOffDiag b hxi s)) hM
    ((isHermitian_symBorderMatrix_iff_of_trivialStar _ _ _).mpr hA)]
  exact hex.1 k

/-- When `n ≤ d` (the first `d` steps on line 607), every one of the `2 ^ n` sign vectors
`s : Fin n → Bool` produces a valid `(d, d)`-banded symmetric extension realizing spectrum `mu`. -/
theorem bandedCandidateVec_valid_of_le {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hAb : A.IsBanded d d) (hd : n ≤ d)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) {mu : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) (hmu : StrictMono mu)
    (hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ)
    {xi : Fin n → ℝ}
    (hxi : ∀ r : Fin n,
      xi r = Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))))
    (s : Fin n → Bool) :
    let M := symBorderMatrix A (bandedCandidateVec b xi s) (borderedDiag lam mu)
    M.IsBanded d d ∧ ∃ hM : M.IsHermitian, ∀ k : Fin (Fintype.card (Fin (n + 1))),
      hM.eigenvaluesInc k = mu (Fin.cast (Fintype.card_fin (n + 1)) k) :=
  ⟨isBanded_symBorderMatrix_of_le hAb hd _ _,
    symBorderMatrix_bandedCandidateVec_spec hA b hb hlam hmu hinter hxi s⟩

end CandidateVectors

/-! ### 3. Repaired Sphere Condition (`\label{sphere-condition}`, Eq 611 vs Line 624) -/

section RepairedSphereCondition

/-- Sum of squares of the in-band tail entries of `v : Fin n → ℝ` (`n ≤ k.1 + d`, i.e., 0-based
indices `n - d, ..., n - 1`, corresponding to 1-based `n - d + 1, ..., n` in Algorithm 1). -/
@[expose] def bandedTailNormSq (d : ℕ) {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ n ≤ k.1 + d), v k ^ 2

theorem bandedTailNormSq_def (d : ℕ) {n : ℕ} (v : Fin n → ℝ) :
    bandedTailNormSq d v =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ n ≤ k.1 + d), v k ^ 2 := rfl

theorem bandedTailNormSq_nonneg (d : ℕ) {n : ℕ} (v : Fin n → ℝ) : 0 ≤ bandedTailNormSq d v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp] theorem bandedTailNormSq_neg (d : ℕ) {n : ℕ} (v : Fin n → ℝ) :
    bandedTailNormSq d (-v) = bandedTailNormSq d v := by
  simp only [bandedTailNormSq_def, Pi.neg_apply, neg_sq]

theorem bandedTailNormSq_le_dotProduct (d : ℕ) {n : ℕ} (v : Fin n → ℝ) :
    bandedTailNormSq d v ≤ v ⬝ᵥ v := by
  rw [bandedTailNormSq_def, dotProduct]; simp_rw [← sq]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

theorem bandedTailNormSq_eq_dotProduct_of_le {d n : ℕ} (hd : n ≤ d) (v : Fin n → ℝ) :
    bandedTailNormSq d v = v ⬝ᵥ v := by
  rw [bandedTailNormSq_def, dotProduct, show Finset.univ.filter (fun k : Fin n ↦ n ≤ k.1 + d) =
    Finset.univ from by ext k; simp [show n ≤ k.1 + d by omega]]
  exact Finset.sum_congr rfl fun _ _ ↦ sq _

/-- Decomposition of `v ⬝ᵥ v` into the sum of squares over out-of-band indices `k.1 + d < n`
and the in-band tail norm squared `bandedTailNormSq d v`. -/
theorem dotProduct_self_eq_head_add_bandedTailNormSq (d : ℕ) {n : ℕ} (v : Fin n → ℝ) :
    v ⬝ᵥ v =
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 + d < n), v k ^ 2) +
        bandedTailNormSq d v := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
    (fun k : Fin n ↦ k.1 + d < n) (fun k : Fin n ↦ v k ^ 2)).symm
  have hnot : Finset.univ.filter (fun k : Fin n ↦ ¬ (k.1 + d < n)) =
      Finset.univ.filter (fun k : Fin n ↦ n ≤ k.1 + d) := by ext k; simp [not_lt]
  have hdot : v ⬝ᵥ v = ∑ k : Fin n, v k ^ 2 := by
    rw [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  rw [hdot, hsplit, hnot, bandedTailNormSq_def]

/-- **Repaired sphere condition (`\label{sphere-condition}`, Eq 611 vs Algorithm 1 line 624)**:
for any vector `v : Fin n → ℝ` satisfying `v ⬝ᵥ v = Rsq`, vanishing of all out-of-band entries
(`k.1 + d < n → v k = 0`) is equivalent to `bandedTailNormSq d v = Rsq`. -/
theorem forall_lt_eq_zero_iff_bandedTailNormSq_eq (d : ℕ) {n : ℕ} {v : Fin n → ℝ} {Rsq : ℝ}
    (hv : v ⬝ᵥ v = Rsq) :
    (∀ k : Fin n, k.1 + d < n → v k = 0) ↔ bandedTailNormSq d v = Rsq := by
  have hdec := dotProduct_self_eq_head_add_bandedTailNormSq d v
  rw [hv] at hdec
  have hhead : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 + d < n), v k ^ 2) = 0 ↔
      ∀ k : Fin n, k.1 + d < n → v k = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sq_eq_zero_iff]
  exact ⟨fun hz ↦ by have h0 := hhead.mpr hz; linarith, fun htail ↦ hhead.mp (by linarith)⟩

/-- For a `(d, d)`-banded symmetric matrix `A`, `bandedTailNormSq d (leadingBorderVec A hn)`
equals `leadingBorderNormSq A hn`. -/
theorem isBanded_bandedTailNormSq_leadingBorderVec_eq {N n d : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAb : A.IsBanded d d)
    (hn : n + 1 ≤ N) :
    bandedTailNormSq d (leadingBorderVec A hn) = leadingBorderNormSq A hn :=
  ((forall_lt_eq_zero_iff_bandedTailNormSq_eq d
    (isHermitian_leadingBorderNormSq_eq_dotProduct hA hn).symm).mp
    fun _ hk ↦ isBanded_leadingBorderVec_eq_zero hAb hn hk)

end RepairedSphereCondition

/-! ### 4. Algorithm 1: Finite Enumeration, Stability, and Completeness -/

section StepAlgorithm

/-- Candidate vectors returned by Algorithm 1 (`\label{step-alg}`, lines 614–630): the image of
all `s : Fin n → Bool` passing `|bandedTailNormSq d (bandedCandidateVec b xi s) - Rsq| ≤ ε`. -/
@[expose] noncomputable def stepAlgSolutions (d : ℕ) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (Rsq ε : ℝ) : Finset (Fin n → ℝ) := by
  classical
  exact ((Finset.univ : Finset (Fin n → Bool)).filter
    (fun s ↦ |bandedTailNormSq d (bandedCandidateVec b xi s) - Rsq| ≤ ε)).image
    (bandedCandidateVec b xi)

theorem stepAlgSolutions_def (d : ℕ) {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (Rsq ε : ℝ) :
    stepAlgSolutions d b xi Rsq ε =
      ((Finset.univ : Finset (Fin n → Bool)).filter
        (fun s ↦ |bandedTailNormSq d (bandedCandidateVec b xi s) - Rsq| ≤ ε)).image
        (bandedCandidateVec b xi) := by
  classical
  ext v; simp [stepAlgSolutions]

@[simp, grind =]
theorem mem_stepAlgSolutions_iff {d n : ℕ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {xi : Fin n → ℝ} {Rsq ε : ℝ} {v : Fin n → ℝ} :
    v ∈ stepAlgSolutions d b xi Rsq ε ↔
      ∃ s : Fin n → Bool,
        |bandedTailNormSq d (bandedCandidateVec b xi s) - Rsq| ≤ ε ∧
          bandedCandidateVec b xi s = v := by
  classical
  simp only [stepAlgSolutions, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Algorithm 1 outputs at most `2 ^ n` candidate border vectors. -/
theorem card_stepAlgSolutions_le (d : ℕ) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (Rsq ε : ℝ) : (stepAlgSolutions d b xi Rsq ε).card ≤ 2 ^ n := by
  classical
  calc (stepAlgSolutions d b xi Rsq ε).card
      ≤ ((Finset.univ : Finset (Fin n → Bool)).filter _).card := by
        rw [stepAlgSolutions_def]; exact Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ n := by simp

/-- `stepAlgSolutions` is monotone in the numerical tolerance `ε`. -/
theorem stepAlgSolutions_mono (d : ℕ) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (Rsq : ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    stepAlgSolutions d b xi Rsq ε₁ ⊆ stepAlgSolutions d b xi Rsq ε₂ := fun _ hv ↦ by
  obtain ⟨s, hs, rfl⟩ := mem_stepAlgSolutions_iff.mp hv
  exact mem_stepAlgSolutions_iff.mpr ⟨s, hs.trans hε, rfl⟩

/-- Antipodal symmetry of `stepAlgSolutions`: `v ∈ stepAlgSolutions` iff `-v ∈ stepAlgSolutions`. -/
theorem neg_mem_stepAlgSolutions_iff {d n : ℕ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {xi : Fin n → ℝ} {Rsq ε : ℝ} {v : Fin n → ℝ} :
    v ∈ stepAlgSolutions d b xi Rsq ε ↔ -v ∈ stepAlgSolutions d b xi Rsq ε := by
  have hfwd : ∀ u : Fin n → ℝ, u ∈ stepAlgSolutions d b xi Rsq ε →
      -u ∈ stepAlgSolutions d b xi Rsq ε := fun u hu ↦ by
    obtain ⟨s, hs, rfl⟩ := mem_stepAlgSolutions_iff.mp hu
    exact mem_stepAlgSolutions_iff.mpr ⟨fun r ↦ !s r,
      by rwa [bandedCandidateVec_not, bandedTailNormSq_neg], bandedCandidateVec_not b xi s⟩
  exact ⟨hfwd v, fun hv ↦ by simpa only [neg_neg] using hfwd (-v) hv⟩

/-- Small-tolerance exactness of Algorithm 1: there exists `ε₀ > 0` such that every tolerance
`0 ≤ ε < ε₀` returns the exact `ε = 0` solution set. -/
theorem exists_pos_stepAlgSolutions_eq_zero (d : ℕ) {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (Rsq : ℝ) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 ≤ ε → ε < ε₀ →
      stepAlgSolutions d b xi Rsq ε = stepAlgSolutions d b xi Rsq 0 := by
  classical
  let err : (Fin n → Bool) → ℝ :=
    fun s ↦ |bandedTailNormSq d (bandedCandidateVec b xi s) - Rsq|
  let posErrs : Finset ℝ := ((Finset.univ : Finset (Fin n → Bool)).image err).filter (0 < ·)
  by_cases hne : posErrs.Nonempty
  · refine ⟨posErrs.min' hne, (Finset.mem_filter.mp (posErrs.min'_mem hne)).2,
      fun ε hε0 hεlt ↦ Finset.Subset.antisymm (fun v hv ↦ ?_)
        (stepAlgSolutions_mono d b xi Rsq hε0)⟩
    obtain ⟨s, hs, rfl⟩ := mem_stepAlgSolutions_iff.mp hv
    have hnot : ¬ (0 < err s) := fun hpos ↦ (not_le.mpr (hs.trans_lt hεlt))
      (posErrs.min'_le (err s) (Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem err (Finset.mem_univ s), hpos⟩))
    exact mem_stepAlgSolutions_iff.mpr ⟨s, (le_antisymm (not_lt.mp hnot) (abs_nonneg _)).le, rfl⟩
  · refine ⟨1, one_pos, fun ε hε0 _ ↦
      Finset.Subset.antisymm (fun v hv ↦ ?_) (stepAlgSolutions_mono d b xi Rsq hε0)⟩
    obtain ⟨s, _, rfl⟩ := mem_stepAlgSolutions_iff.mp hv
    have hnot : ¬ (0 < err s) := fun hpos ↦ hne ⟨err s, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem err (Finset.mem_univ s), hpos⟩⟩
    exact mem_stepAlgSolutions_iff.mpr ⟨s, (le_antisymm (not_lt.mp hnot) (abs_nonneg _)).le, rfl⟩

/-- Sum of squared Gow nodal square-root overlaps equals `a ⬝ᵥ a` for any bordered extension
realizing strictly interlacing eigenvalues `mu`. -/
theorem sum_nodal_sqrt_sq_eq_dotProduct {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {lam : Fin n → ℝ} (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r))
    (hlam : StrictMono lam) {mu : Fin (n + 1) → ℝ} (hmu : StrictMono mu)
    (hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ)
    {a : Fin n → ℝ} {h : ℝ} (hM : (symBorderMatrix A a h).IsHermitian)
    (heig : ∀ k : Fin (Fintype.card (Fin (n + 1))),
      hM.eigenvaluesInc k = mu (Fin.cast (Fintype.card_fin (n + 1)) k)) :
    (∑ r : Fin n, Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))) ^ 2) =
      a ⬝ᵥ a := by
  have hdisj : ∀ k r, mu k ≠ lam r := fun k r hEq ↦ by
    rcases le_or_gt k.1 r.1 with hle | hgt
    · exact ((hmu.monotone (show k ≤ r.castSucc from hle)).trans_lt (hinter r).1).ne hEq
    · exact ((hinter r).2.trans_le (hmu.monotone (show r.succ ≤ k from hgt))).ne' hEq
  have heig_ex : ∀ k : Fin (n + 1),
      ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ symBorderMatrix A a h *ᵥ v = mu k • v := fun k ↦ by
    refine ⟨⇑(hM.eigenvectorBasisInc k), fun h0 ↦
      (hM.eigenvectorBasisInc.orthonormal.ne_zero k) (WithLp.ofLp_injective 2 h0), ?_⟩
    have hm := hM.mulVec_eigenvectorBasisInc k
    have hk := heig (Fin.cast (Fintype.card_fin (n + 1)).symm k)
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at hk; rwa [hk] at hm
  calc (∑ r : Fin n, Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))) ^ 2)
      = ∑ r : Fin n, -(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)) :=
        Finset.sum_congr rfl fun r _ ↦
          Real.sq_sqrt (nodalProd_div_nodalEraseProd_neg_pos hlam hmu hinter r).le
    _ = ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) ^ 2 := Finset.sum_congr rfl fun r _ ↦
        (xiSq_eq_cauchyInv_and_nodal hA hb hlam.injective hmu.injective hdisj heig_ex r).2.symm
    _ = a ⬝ᵥ a := (dotProduct_self_eq_sum_orthonormalBasis b a).symm

/-- **Algorithm 1 (`\label{step-alg}`, lines 614–630) Soundness and Completeness (`ε = 0`)**:
for a `(d, d)`-banded real symmetric `n × n` matrix `A` with orthonormal eigenbasis `b` and
strictly increasing spectrum `lam`, strictly interlacing target spectrum `mu`, spectral overlaps
`xi`, and sphere radius squared `Rsq = ∑ r, xi r ^ 2`, a bordered extension `symBorderMatrix A a h`
is `(d, d)`-banded and realizes spectrum `mu` if and only if `h = borderedDiag lam mu` and
`a ∈ stepAlgSolutions d b xi Rsq 0`. -/
theorem stepAlgSolutions_iff_symBorderMatrix_isBanded {d n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hAb : A.IsBanded d d)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : StrictMono lam)
    {mu : Fin (n + 1) → ℝ} (hmu : StrictMono mu)
    (hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ)
    {xi : Fin n → ℝ}
    (hxi : ∀ r : Fin n,
      xi r = Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))))
    {Rsq : ℝ} (hRsq : Rsq = ∑ r : Fin n, xi r ^ 2) (a : Fin n → ℝ) (h : ℝ) :
    ((symBorderMatrix A a h).IsBanded d d ∧ ∃ hM : (symBorderMatrix A a h).IsHermitian,
        ∀ k : Fin (Fintype.card (Fin (n + 1))),
          hM.eigenvaluesInc k = mu (Fin.cast (Fintype.card_fin (n + 1)) k)) ↔
      (h = borderedDiag lam mu ∧ a ∈ stepAlgSolutions d b xi Rsq 0) := by
  have hdisj : ∀ k r, mu k ≠ lam r := fun k r hEq ↦ by
    rcases le_or_gt k.1 r.1 with hle | hgt
    · exact ((hmu.monotone (show k ≤ r.castSucc from hle)).trans_lt (hinter r).1).ne hEq
    · exact ((hinter r).2.trans_le (hmu.monotone (show r.succ ≤ k from hgt))).ne' hEq
  constructor
  · rintro ⟨hband, hM, heig⟩
    let s : Fin n → Bool := fun r ↦ decide (0 ≤ a ⬝ᵥ ⇑(b r))
    let sReal : Fin n → ℝ := fun r ↦ if s r then 1 else -1
    have hs_eq : ∀ r : Fin n, sReal r = signInd (a ⬝ᵥ ⇑(b r)) := fun r ↦ by
      rw [signInd_def]; dsimp only [sReal, s]
      by_cases hnonneg : 0 ≤ a ⬝ᵥ ⇑(b r) <;> simp [hnonneg]
    obtain ⟨hh_eq, ha_eq, -⟩ := eq_symBorderMatrix_of_eigenvaluesInc_eq hA hb hlam.injective
      hmu.injective hdisj (s := sReal) (fun r ↦ by rw [hs_eq r]; exact signInd_sq _) hM heig
      (fun r ↦ by rw [hs_eq r]; exact signInd_mul_nonneg _)
    have ha_cand : bandedCandidateVec b xi s = a :=
      ha_eq ▸ bandedCandidateVec_eq_borderedOffDiag b hxi s
    have ha_dot : a ⬝ᵥ a = Rsq := by rw [← ha_cand, bandedCandidateVec_dotProduct_self, hRsq]
    have htail : bandedTailNormSq d (bandedCandidateVec b xi s) = Rsq := by
      rw [ha_cand]
      exact (forall_lt_eq_zero_iff_bandedTailNormSq_eq d ha_dot).mp
        ((isBanded_symBorderMatrix_step_iff hAb a h).mp hband)
    exact ⟨hh_eq, mem_stepAlgSolutions_iff.mpr ⟨s, by rw [htail, sub_self, abs_zero], ha_cand⟩⟩
  · rintro ⟨rfl, ha⟩
    obtain ⟨s, hs_le, rfl⟩ := mem_stepAlgSolutions_iff.mp ha
    have htail : bandedTailNormSq d (bandedCandidateVec b xi s) = Rsq :=
      sub_eq_zero.mp (abs_nonpos_iff.mp hs_le)
    have hdot : bandedCandidateVec b xi s ⬝ᵥ bandedCandidateVec b xi s = Rsq := by
      rw [bandedCandidateVec_dotProduct_self, hRsq]
    exact ⟨(isBanded_symBorderMatrix_step_iff hAb _ _).mpr
        ((forall_lt_eq_zero_iff_bandedTailNormSq_eq d hdot).mpr htail),
      symBorderMatrix_bandedCandidateVec_spec hA b hb hlam hmu hinter hxi s⟩

end StepAlgorithm

/-! ### 5. Hyperplane Distance Necessary Condition (Eq 644) -/

section HyperplaneDistance

private lemma abs_dotProduct_le_of_head_zero {d n : ℕ} {a v : Fin n → ℝ}
    (ha : ∀ k : Fin n, k.1 + d < n → a k = 0) :
    |a ⬝ᵥ v| ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (bandedTailNormSq d v) := by
  let S : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ n ≤ k.1 + d
  have hsum_dot : ∀ u : Fin n → ℝ, (∀ k : Fin n, k.1 + d < n → u k = 0) →
      u ⬝ᵥ v = ∑ k ∈ S, u k * v k := fun u hu ↦ by
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin n ↦ n ≤ k.1 + d),
      Finset.sum_eq_zero (s := Finset.univ.filter fun k : Fin n ↦ ¬ (n ≤ k.1 + d)) fun k hk ↦ by
        rw [hu k (Nat.lt_of_not_le (Finset.mem_filter.mp hk).2), zero_mul], add_zero]
  have htail_a : ∑ k ∈ S, a k ^ 2 = a ⬝ᵥ a := by
    rw [← bandedTailNormSq_def]; exact (forall_lt_eq_zero_iff_bandedTailNormSq_eq d rfl).mp ha
  have hcs_pos : a ⬝ᵥ v ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (bandedTailNormSq d v) := by
    rw [hsum_dot a ha]; have hcs := Real.sum_mul_le_sqrt_mul_sqrt S a v
    rwa [htail_a, ← bandedTailNormSq_def] at hcs
  have hcs_neg : -(a ⬝ᵥ v) ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (bandedTailNormSq d v) := by
    rw [← neg_dotProduct, hsum_dot (-a) fun k hk ↦ by simp [ha k hk]]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (-a) v
    have hneg_a : (∑ k ∈ S, (-a) k ^ 2) = a ⬝ᵥ a := by
      simp only [Pi.neg_apply, neg_sq]; exact htail_a
    rwa [hneg_a, ← bandedTailNormSq_def] at hcs
  exact abs_le.mpr ⟨by linarith, hcs_pos⟩

/-- **Hyperplane distance necessary condition (Eq 644, product form)**:
for a `(d, d)`-banded real symmetric matrix `A` with `n + 1 ≤ N` and any orthonormal basis `b`,
`|leadingBorderVec A hn ⬝ᵥ ⇑(b r)| ≤ leadingBorderRadius A hn * √(bandedTailNormSq d ⇑(b r))`. -/
theorem isBanded_abs_leadingBorderVec_dotProduct_le {N n d : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAb : A.IsBanded d d)
    (hn : n + 1 ≤ N) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (r : Fin n) :
    |leadingBorderVec A hn ⬝ᵥ ⇑(b r)| ≤
      leadingBorderRadius A hn * Real.sqrt (bandedTailNormSq d ⇑(b r)) := by
  have hcs := abs_dotProduct_le_of_head_zero (v := ⇑(b r)) fun k hk ↦
    isBanded_leadingBorderVec_eq_zero hAb hn hk
  rwa [← isHermitian_leadingBorderNormSq_eq_dotProduct hA hn, ← leadingBorderRadius_def] at hcs

/-- **Hyperplane distance necessary condition (Eq 644, quotient form)**:
whenever `0 < bandedTailNormSq d ⇑(b r)`, the origin distance to the hyperplane `H_r^{(n), ±}`
satisfies
`|leadingBorderVec A hn ⬝ᵥ ⇑(b r)| / √(bandedTailNormSq d ⇑(b r)) ≤ leadingBorderRadius A hn`. -/
theorem isBanded_hyperplane_dist_le_leadingBorderRadius {N n d : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hAb : A.IsBanded d d)
    (hn : n + 1 ≤ N) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {r : Fin n} (htail : 0 < bandedTailNormSq d ⇑(b r)) :
    |leadingBorderVec A hn ⬝ᵥ ⇑(b r)| / Real.sqrt (bandedTailNormSq d ⇑(b r)) ≤
      leadingBorderRadius A hn :=
  (div_le_iff₀ (Real.sqrt_pos.mpr htail)).mpr
    (isBanded_abs_leadingBorderVec_dotProduct_le hA hAb hn b r)

end HyperplaneDistance

/-! ### 6. Remark on Non-Regular Banded Matrices (Lines 646–648) -/

section DegenerateBanded

/-- Reduced sign-indexed candidate border vector supported on the non-degenerate eigenbasis indices
`Dᶜ` for a non-regular bordered step (`s : ↥(Dᶜ : Finset (Fin n)) → Bool`). -/
@[expose] noncomputable def degenerateCandidateVec {n : ℕ} (D : Finset (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (s : ↥(Dᶜ : Finset (Fin n)) → Bool) : Fin n → ℝ :=
  ∑ r : ↥(Dᶜ : Finset (Fin n)), ((if s r then (1 : ℝ) else -1) * |xi r.1|) • ⇑(b r.1)

theorem degenerateCandidateVec_def {n : ℕ} (D : Finset (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (s : ↥(Dᶜ : Finset (Fin n)) → Bool) :
    degenerateCandidateVec D b xi s =
      ∑ r : ↥(Dᶜ : Finset (Fin n)), ((if s r then (1 : ℝ) else -1) * |xi r.1|) • ⇑(b r.1) :=
  rfl

@[simp]
theorem degenerateCandidateVec_dotProduct_of_mem {n : ℕ} {D : Finset (Fin n)}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (s : ↥(Dᶜ : Finset (Fin n)) → Bool) {r : Fin n} (hr : r ∈ D) :
    degenerateCandidateVec D b xi s ⬝ᵥ ⇑(b r) = 0 := by
  rw [degenerateCandidateVec_def, sum_dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : j.1 ≠ r := fun hEq ↦ (Finset.mem_compl.mp j.2) (hEq ▸ hr)
  rw [smul_dotProduct, smul_eq_mul, orthonormalBasis_dotProduct_eq_ite,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), mul_zero]

@[simp]
theorem degenerateCandidateVec_dotProduct_of_notMem {n : ℕ} {D : Finset (Fin n)}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (s : ↥(Dᶜ : Finset (Fin n)) → Bool) {r : Fin n} (hr : r ∉ D) :
    degenerateCandidateVec D b xi s ⬝ᵥ ⇑(b r) =
      (if s ⟨r, Finset.mem_compl.mpr hr⟩ then (1 : ℝ) else -1) * |xi r| := by
  rw [degenerateCandidateVec_def, sum_dotProduct]
  let r₀ : ↥(Dᶜ : Finset (Fin n)) := ⟨r, Finset.mem_compl.mpr hr⟩
  rw [Finset.sum_eq_single r₀]
  · rw [smul_dotProduct, smul_eq_mul, orthonormalBasis_dotProduct_eq_ite]; simp [r₀]
  · intro j _ hne
    rw [smul_dotProduct, smul_eq_mul, orthonormalBasis_dotProduct_eq_ite,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hne (Subtype.ext h))), mul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_univ r₀) hmem

theorem degenerateCandidateVec_dotProduct_self {n : ℕ} (D : Finset (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (s : ↥(Dᶜ : Finset (Fin n)) → Bool) :
    degenerateCandidateVec D b xi s ⬝ᵥ degenerateCandidateVec D b xi s = ∑ r ∈ Dᶜ, xi r ^ 2 := by
  rw [dotProduct_self_eq_sum_orthonormalBasis b, ← Finset.sum_compl_add_sum D,
    Finset.sum_eq_zero (s := D) fun r hr ↦ by
      rw [degenerateCandidateVec_dotProduct_of_mem b xi s hr, sq, mul_zero], add_zero]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [degenerateCandidateVec_dotProduct_of_notMem b xi s (Finset.mem_compl.mp hr), mul_pow, sq_abs]
  cases s ⟨r, hr⟩ <;> norm_num

/-- Reduced `2 ^ (Dᶜ.card)` candidate set for a non-regular `(d, d)`-banded bordered step,
filtering sign vectors on `Dᶜ` by the repaired sphere condition `bandedTailNormSq d`. -/
@[expose] noncomputable def degenerateStepAlgSolutions (d : ℕ) {n : ℕ} (D : Finset (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (Rsq ε : ℝ) : Finset (Fin n → ℝ) := by
  classical
  exact ((Finset.univ : Finset (↥(Dᶜ : Finset (Fin n)) → Bool)).filter
    (fun s ↦ |bandedTailNormSq d (degenerateCandidateVec D b xi s) - Rsq| ≤ ε)).image
    (degenerateCandidateVec D b xi)

theorem degenerateStepAlgSolutions_def (d : ℕ) {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (D : Finset (Fin n)) (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (Rsq ε : ℝ) :
    degenerateStepAlgSolutions d D b xi Rsq ε =
      ((Finset.univ : Finset (↥(Dᶜ : Finset (Fin n)) → Bool)).filter
        (fun s ↦ |bandedTailNormSq d (degenerateCandidateVec D b xi s) - Rsq| ≤ ε)).image
        (degenerateCandidateVec D b xi) := by classical ext v; simp [degenerateStepAlgSolutions]

@[simp, grind =]
theorem mem_degenerateStepAlgSolutions_iff {d n : ℕ} {D : Finset (Fin n)}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {xi : Fin n → ℝ} {Rsq ε : ℝ} {v : Fin n → ℝ} :
    v ∈ degenerateStepAlgSolutions d D b xi Rsq ε ↔
      ∃ s : ↥(Dᶜ : Finset (Fin n)) → Bool,
        |bandedTailNormSq d (degenerateCandidateVec D b xi s) - Rsq| ≤ ε ∧
          degenerateCandidateVec D b xi s = v := by
  classical
  simp only [degenerateStepAlgSolutions, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- The reduced degenerate candidate set has cardinality at most `2 ^ (Dᶜ.card)`. -/
theorem card_degenerateStepAlgSolutions_le (d : ℕ) {n : ℕ} (D : Finset (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) (Rsq ε : ℝ) :
    (degenerateStepAlgSolutions d D b xi Rsq ε).card ≤ 2 ^ Dᶜ.card := by
  classical
  calc (degenerateStepAlgSolutions d D b xi Rsq ε).card
      ≤ ((Finset.univ : Finset (↥(Dᶜ : Finset (Fin n)) → Bool)).filter _).card := by
        rw [degenerateStepAlgSolutions_def]; exact Finset.card_image_le
    _ ≤ (Finset.univ : Finset (↥(Dᶜ : Finset (Fin n)) → Bool)).card := Finset.card_filter_le _ _
    _ = 2 ^ Dᶜ.card := by
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private lemma sum_dotProduct_smul_basis_aux {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ) :
    ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) • (⇑(b r) : Fin n → ℝ) = a := by
  have hrepr : ∀ r : Fin n, inner ℝ (b r) (WithLp.toLp 2 a) = a ⬝ᵥ ⇑(b r) := fun r ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hlp := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 a))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hlp
  exact (Finset.sum_congr rfl fun r _ ↦ by rw [hrepr r]).symm.trans hlp

/-- Structural connection for non-regular banded steps: whenever
`WithLp.toLp 2 a ∈ (eigenspaceAt A lam₀)ᗮ` and `(symBorderMatrix A a h).IsBanded d d`, `a` is
orthogonal to `b r` for `r ∈ D`, satisfies `bandedTailNormSq d a = a ⬝ᵥ a`, and lies in the
`2 ^ (Dᶜ.card)` reduced sign family filtered by `bandedTailNormSq d`. -/
theorem mem_degenerateStepAlgSolutions_of_orth {n d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAb : A.IsBanded d d)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (lam₀ : ℝ) {D : Finset (Fin n)}
    (hD : ∀ r : Fin n, lam r = lam₀ ↔ r ∈ D) {a : Fin n → ℝ} {h : ℝ}
    (ha_perp : WithLp.toLp 2 a ∈ (eigenspaceAt A lam₀)ᗮ)
    (hM_band : (symBorderMatrix A a h).IsBanded d d)
    {xi : Fin n → ℝ} (hxi : ∀ r ∉ D, |a ⬝ᵥ ⇑(b r)| = |xi r|)
    {Rsq : ℝ} (hRsq : Rsq = a ⬝ᵥ a) :
    (∀ r ∈ D, a ⬝ᵥ ⇑(b r) = 0) ∧ bandedTailNormSq d a = a ⬝ᵥ a ∧ Rsq = ∑ r ∈ Dᶜ, xi r ^ 2 ∧
      a ∈ degenerateStepAlgSolutions d D b xi Rsq 0 ∧
      (degenerateStepAlgSolutions d D b xi Rsq 0).card ≤ 2 ^ Dᶜ.card := by
  have hD0 : ∀ r ∈ D, a ⬝ᵥ ⇑(b r) = 0 :=
    (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb lam₀ D hD _).2.mp ha_perp
  have htail : bandedTailNormSq d a = a ⬝ᵥ a :=
    (forall_lt_eq_zero_iff_bandedTailNormSq_eq d rfl).mp
      ((isBanded_symBorderMatrix_step_iff hAb a h).mp hM_band)
  have hRsq_sum : Rsq = ∑ r ∈ Dᶜ, xi r ^ 2 := by
    rw [hRsq, dotProduct_self_eq_sum_orthonormalBasis b a, ← Finset.sum_compl_add_sum D,
      Finset.sum_eq_zero (s := D) fun r hr ↦ by rw [hD0 r hr, sq, mul_zero], add_zero]
    exact Finset.sum_congr rfl fun r hr ↦ by
      rw [← sq_abs (a ⬝ᵥ ⇑(b r)), hxi r (Finset.mem_compl.mp hr), sq_abs]
  let s : ↥(Dᶜ : Finset (Fin n)) → Bool := fun r ↦ decide (0 ≤ a ⬝ᵥ ⇑(b r.1))
  have hs_eq : degenerateCandidateVec D b xi s = a := by
    have ha_sum := (sum_dotProduct_smul_basis_aux b a).symm
    rw [← Finset.sum_compl_add_sum D,
      Finset.sum_eq_zero (s := D) fun r hr ↦ by rw [hD0 r hr, zero_smul], add_zero] at ha_sum
    rw [degenerateCandidateVec_def, ha_sum, ← Finset.sum_coe_sort Dᶜ]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg (· • ⇑(b r.1)) ?_
    rw [← hxi r.1 (Finset.mem_compl.mp r.2)]
    dsimp only [s]
    by_cases hnonneg : 0 ≤ a ⬝ᵥ ⇑(b r.1)
    · simp [hnonneg, abs_of_nonneg hnonneg]
    · simp [hnonneg, abs_of_neg (not_le.mp hnonneg)]
  refine ⟨hD0, htail, hRsq_sum, mem_degenerateStepAlgSolutions_iff.mpr ⟨s, ?_, hs_eq⟩,
    card_degenerateStepAlgSolutions_le d D b xi Rsq 0⟩
  rw [hs_eq, htail, hRsq, sub_self, abs_zero]

private lemma degenerateBanded_finish {n l m d : ℕ} (hlm : l + m < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hAb : A.IsBanded d d)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (lam₀ : ℝ)
    (hD : ∀ r : Fin n, lam r = lam₀ ↔ r ∈ degenSet n l m) {a : Fin n → ℝ} {h : ℝ}
    (ha_perp : WithLp.toLp 2 a ∈ (eigenspaceAt A lam₀)ᗮ)
    (hM_band : (symBorderMatrix A a h).IsBanded d d)
    {w : Fin n → ℝ} (hw : ∀ r ∉ degenSet n l m, (a ⬝ᵥ ⇑(b r)) ^ 2 = w r) :
    (∀ r ∈ degenSet n l m, a ⬝ᵥ ⇑(b r) = 0) ∧ bandedTailNormSq d a = a ⬝ᵥ a ∧
      a ∈ degenerateStepAlgSolutions d (degenSet n l m) b (fun r ↦ Real.sqrt (w r))
        (∑ r ∈ (degenSet n l m)ᶜ, Real.sqrt (w r) ^ 2) 0 ∧
      (degenerateStepAlgSolutions d (degenSet n l m) b (fun r ↦ Real.sqrt (w r))
        (∑ r ∈ (degenSet n l m)ᶜ, Real.sqrt (w r) ^ 2) 0).card ≤ 2 ^ (n - (m + 1)) ∧
      (d < n - (m + 1) → d < n) := by
  have hxi : ∀ r ∉ degenSet n l m, |a ⬝ᵥ ⇑(b r)| = |Real.sqrt (w r)| := fun r hr ↦ by
    rw [← hw r hr, Real.sqrt_sq_eq_abs, abs_abs]
  have hDc : (degenSet n l m)ᶜ.card = n - (m + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, card_degenSet hlm]
  have hRsq : (∑ r ∈ (degenSet n l m)ᶜ, Real.sqrt (w r) ^ 2) = a ⬝ᵥ a :=
    (mem_degenerateStepAlgSolutions_of_orth hAb hb lam₀ hD ha_perp hM_band hxi rfl).2.2.1.symm
  have hres := mem_degenerateStepAlgSolutions_of_orth hAb hb lam₀ hD ha_perp hM_band hxi hRsq
  exact ⟨hres.1, hres.2.1, hres.2.2.2.1, hDc ▸ hres.2.2.2.2, fun hlt ↦ by omega⟩

/-- **Remark on non-regular banded matrices (lines 646–648), Cases II & III**:
combining Theorem 6 (`thm_degenerate_case_II_III`) with `(d, d)`-bandedness restricts `a` to
at most `2 ^ (n - (m + 1))` candidates in `degenerateStepAlgSolutions`, with `n - d` vanishing
coordinates whenever the reduced dimension `n - (m + 1)` exceeds `d`. -/
theorem degenerateBanded_case_II_III {n l m d : ℕ} (hlm : l + m < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hAb : A.IsBanded d d)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r))
    (hlam_off : StrictMonoOn lam ((degenSet n l m)ᶜ : Finset (Fin n)))
    {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ}
    (lam₀ : ℝ) (hD : ∀ r : Fin n, lam r = lam₀ ↔ r ∈ degenSet n l m)
    {D' : Finset (Fin (n + 1))}
    (hD'_case : D' = degenNextSetII n l m ∨ D' = degenNextSetIII n l m)
    (hmu_off : StrictMonoOn mu (D'ᶜ : Finset (Fin (n + 1))))
    (hmu_ne_lam₀ : ∀ k ∉ D', mu k ≠ lam₀)
    (hdisj : ∀ k ∉ D', ∀ r ∉ degenSet n l m, mu k ≠ lam r)
    {wb : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hwb : ∀ k, symBorderMatrix A a h *ᵥ ⇑(wb k) = mu k • ⇑(wb k))
    (hmu_D' : ∀ k ∈ D', mu k = lam₀)
    (hM_band : (symBorderMatrix A a h).IsBanded d d) :
    let D := degenSet n l m
    let xi : Fin n → ℝ := fun r ↦
      Real.sqrt (-((∏ k ∈ D'ᶜ, (lam r - mu k)) / ∏ j ∈ Dᶜ.erase r, (lam r - lam j)))
    let Rsq : ℝ := ∑ r ∈ Dᶜ, xi r ^ 2
    (∀ r ∈ D, a ⬝ᵥ ⇑(b r) = 0) ∧
      bandedTailNormSq d a = a ⬝ᵥ a ∧
      a ∈ degenerateStepAlgSolutions d D b xi Rsq 0 ∧
      (degenerateStepAlgSolutions d D b xi Rsq 0).card ≤ 2 ^ (n - (m + 1)) ∧
      (d < n - (m + 1) → d < n) := by
  have hthm := thm_degenerate_case_II_III hlm hA hb hlam_off lam₀ hD hD'_case hmu_off
    hmu_ne_lam₀ hdisj hwb hmu_D'
  exact degenerateBanded_finish hlm hAb hb lam₀ hD hthm.1 hM_band hthm.2.2.2

/-- **Remark on non-regular banded matrices (lines 646–648), Case I**:
combining Theorem 6 (`thm_degenerate_case_I_repaired`) with `(d, d)`-bandedness restricts `a` to
at most `2 ^ (n - (m + 1))` candidates in `degenerateStepAlgSolutions`. -/
theorem degenerateBanded_case_I {n l m d : ℕ} (hlm : l + m < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hAb : A.IsBanded d d)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r))
    (hlam_off : StrictMonoOn lam ((degenSet n l m)ᶜ : Finset (Fin n)))
    {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ}
    (lam₀ : ℝ) (hD : ∀ r : Fin n, lam r = lam₀ ↔ r ∈ degenSet n l m)
    (hmu_off : StrictMonoOn mu ((degenNextSetI n l m)ᶜ : Finset (Fin (n + 1))))
    (hmu_ne_lam₀ : ∀ k ∉ degenNextSetI n l m, mu k ≠ lam₀)
    (hdisj : ∀ k ∉ degenNextSetI n l m, ∀ r ∉ degenSet n l m, mu k ≠ lam r)
    {wb : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hwb : ∀ k, symBorderMatrix A a h *ᵥ ⇑(wb k) = mu k • ⇑(wb k))
    (hmu_D' : ∀ k ∈ degenNextSetI n l m, mu k = lam₀)
    (hM_band : (symBorderMatrix A a h).IsBanded d d) :
    let D := degenSet n l m
    let D' := degenNextSetI n l m
    let xi : Fin n → ℝ := fun r ↦
      Real.sqrt (-(((lam r - lam₀) * ∏ k ∈ D'ᶜ, (lam r - mu k)) /
        ∏ j ∈ Dᶜ.erase r, (lam r - lam j)))
    let Rsq : ℝ := ∑ r ∈ Dᶜ, xi r ^ 2
    (∀ r ∈ D, a ⬝ᵥ ⇑(b r) = 0) ∧
      bandedTailNormSq d a = a ⬝ᵥ a ∧
      a ∈ degenerateStepAlgSolutions d D b xi Rsq 0 ∧
      (degenerateStepAlgSolutions d D b xi Rsq 0).card ≤ 2 ^ (n - (m + 1)) ∧
      (d < n - (m + 1) → d < n) := by
  have hthm := thm_degenerate_case_I_repaired hlm hA hb hlam_off lam₀ hD hmu_off
    hmu_ne_lam₀ hdisj hwb hmu_D'
  exact degenerateBanded_finish hlm hAb hb lam₀ hD hthm.2.1 hM_band hthm.2.2.2.1

end DegenerateBanded

/-! ### 7. Non-Vacuity Witnesses -/

section Witnesses

private lemma leadingRegular_banded_step_witness {N n d : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hAb : A.IsBanded d d) (hn : n + 1 ≤ N)
    {R₀ : ℝ} (hdot : leadingBorderVec A hn ⬝ᵥ leadingBorderVec A hn = R₀)
    (hh0 : A ⟨n, hn⟩ ⟨n, hn⟩ = 0) (hne : leadingBorderVec A hn ≠ -leadingBorderVec A hn) :
    let a := leadingBorderVec A hn
    let b := leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn)
    let hAn := hreg.isHermitian.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)
    let hAn1 := hreg.isHermitian.leadingPrincipalSubmatrix hn
    let lam : Fin n → ℝ := fun r ↦ hAn.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm r)
    let mu : Fin (n + 1) → ℝ :=
      fun k ↦ hAn1.eigenvaluesInc (Fin.cast (Fintype.card_fin (n + 1)).symm k)
    let xi : Fin n → ℝ := fun r ↦
      Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)))
    let Rsq : ℝ := ∑ r : Fin n, xi r ^ 2
    Rsq = R₀ ∧
      0 = borderedDiag lam mu ∧
      a ∈ stepAlgSolutions d b xi Rsq 0 ∧
      -a ∈ stepAlgSolutions d b xi Rsq 0 ∧
      2 ≤ (stepAlgSolutions d b xi Rsq 0).card ∧
      (stepAlgSolutions d b xi Rsq 0).card ≤ 2 ^ n := by
  dsimp only
  let An := A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)
  have hAn := hreg.isHermitian.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)
  have hAnb := isBanded_leadingPrincipalSubmatrix hAb (Nat.le_of_succ_le hn)
  let a := leadingBorderVec A hn
  let b := leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn)
  let hAn1 := hreg.isHermitian.leadingPrincipalSubmatrix hn
  let lam : Fin n → ℝ := fun r ↦ hAn.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm r)
  let mu : Fin (n + 1) → ℝ :=
    fun k ↦ hAn1.eigenvaluesInc (Fin.cast (Fintype.card_fin (n + 1)).symm k)
  let xi : Fin n → ℝ := fun r ↦
    Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)))
  let Rsq : ℝ := ∑ r : Fin n, xi r ^ 2
  have hlam := isLeadingRegular_strictMono_eigenvaluesInc_fin hreg (Nat.le_of_succ_le hn)
  have hmu := isLeadingRegular_strictMono_eigenvaluesInc_fin hreg hn
  have hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ := fun i ↦
    isLeadingRegular_leadingEigenvalues_strictInterlacing hreg hn i
  have hborder : A.leadingPrincipalSubmatrix hn = symBorderMatrix An a 0 := by
    have hb0 := isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix hreg.isHermitian hn
    rwa [hh0] at hb0
  have hbandM : (symBorderMatrix An a 0).IsBanded d d :=
    hborder ▸ isBanded_leadingPrincipalSubmatrix hAb hn
  have heig : ∀ k : Fin (Fintype.card (Fin (n + 1))),
      (hborder ▸ hAn1).eigenvaluesInc k = mu (Fin.cast (Fintype.card_fin (n + 1)) k) := fun k ↦ by
    rw [← IsHermitian.eigenvaluesInc_congr hborder hAn1 (hborder ▸ hAn1)]; rfl
  have hRsq_eq : Rsq = R₀ := by
    rw [show Rsq = a ⬝ᵥ a from sum_nodal_sqrt_sq_eq_dotProduct hAn b
      (leadingEigenbasisPosLast_mulVec hreg (Nat.le_of_succ_le hn)) hlam hmu hinter
      (hborder ▸ hAn1) heig, hdot]
  have hstep := (stepAlgSolutions_iff_symBorderMatrix_isBanded hAn hAnb b
    (leadingEigenbasisPosLast_mulVec hreg (Nat.le_of_succ_le hn)) hlam hmu hinter
    (fun _ ↦ rfl) rfl a 0).mp ⟨hbandM, hborder ▸ hAn1, heig⟩
  have hneg := neg_mem_stepAlgSolutions_iff.mp hstep.2
  have hsub : ({a, -a} : Finset (Fin n → ℝ)) ⊆ stepAlgSolutions d b xi Rsq 0 := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact hstep.2
    · rw [Finset.mem_singleton.mp hx2]; exact hneg
  exact ⟨hRsq_eq, hstep.1, hstep.2, hneg,
    (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub),
    card_stepAlgSolutions_le d b xi Rsq 0⟩

/-- Non-vacuity witness for Algorithm 1 and Eq (644) on `symTridiag 4 0 (fun _ ↦ 1)`
(`d = 1`, `n = 3`): both `a = ![0, 0, 1]` and its antipode `-a` belong to
`stepAlgSolutions 1 b xi Rsq 0`. -/
theorem symTridiag_four_stepAlgSolutions_witness :
    let J := symTridiag 4 0 (fun _ ↦ 1)
    let hreg := isLeadingRegular_symTridiag_zero_one 4
    let a := leadingBorderVec J (by decide : 3 + 1 ≤ 4)
    let b := leadingEigenbasisPosLast hreg 3 (by decide : 3 ≤ 4)
    let hJ3 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 3 ≤ 4)
    let hJ4 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 4 ≤ 4)
    let lam : Fin 3 → ℝ := fun r ↦ hJ3.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm r)
    let mu : Fin 4 → ℝ := fun k ↦ hJ4.eigenvaluesInc (Fin.cast (Fintype.card_fin 4).symm k)
    let xi : Fin 3 → ℝ := fun r ↦
      Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)))
    let Rsq : ℝ := ∑ r : Fin 3, xi r ^ 2
    J.IsBanded 1 1 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 1 ∧
      bandedTailNormSq 1 a = 1 ∧ Rsq = 1 ∧ 0 = borderedDiag lam mu ∧
      a ∈ stepAlgSolutions 1 b xi Rsq 0 ∧ -a ∈ stepAlgSolutions 1 b xi Rsq 0 ∧ a ≠ -a ∧
      2 ≤ (stepAlgSolutions 1 b xi Rsq 0).card ∧ (stepAlgSolutions 1 b xi Rsq 0).card ≤ 8 ∧
      (∀ r : Fin 3, |a ⬝ᵥ ⇑(b r)| ≤ leadingBorderRadius J (by decide : 3 + 1 ≤ 4) *
        Real.sqrt (bandedTailNormSq 1 ⇑(b r))) := by
  dsimp only
  let J := symTridiag 4 0 (fun _ ↦ 1)
  have hreg := isLeadingRegular_symTridiag_zero_one 4
  have hJb : J.IsBanded 1 1 := symTridiag_isBanded le_rfl 0 (fun _ ↦ 1)
  let a := leadingBorderVec J (by decide : 3 + 1 ≤ 4)
  have ha0 : a 0 = 0 := by simp [a, J, symTridiag_def]
  have ha1 : a 1 = 0 := by simp [a, J, symTridiag_def]
  have ha2 : a 2 = 1 := by simp [a, J, symTridiag_def]
  have htail : bandedTailNormSq 1 a = 1 := by
    rw [bandedTailNormSq_def, show (Finset.univ.filter fun k : Fin 3 ↦ 3 ≤ k.1 + 1) = {2} by
      decide, Finset.sum_singleton, ha2, one_pow]
  have hdot : a ⬝ᵥ a = 1 := by rw [dotProduct, Fin.sum_univ_three, ha0, ha1, ha2]; norm_num
  have hne : a ≠ -a := fun hEq ↦ by
    have h2 := congrFun hEq 2; simp only [Pi.neg_apply, ha2] at h2; linarith
  have hw := leadingRegular_banded_step_witness hreg hJb (by decide : 3 + 1 ≤ 4) hdot
    (by simp) hne
  exact ⟨hJb, ha0, ha1, ha2, htail, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hne,
    hw.2.2.2.2.1, by simpa using hw.2.2.2.2.2, fun r ↦
      isBanded_abs_leadingBorderVec_dotProduct_le hreg.isHermitian hJb (by decide : 3 + 1 ≤ 4) _ r⟩

/-- Non-vacuity and bandwidth separation witness for `stepAlgSolutions` on `pentaWitnessFive`
(`d = 2`, `n = 4`): both `a = ![0, 0, 2, 1]` and `-a` belong to `stepAlgSolutions 2 b xi Rsq 0`,
while `a ∉ stepAlgSolutions 1 b xi Rsq 0`. -/
theorem pentaWitnessFive_stepAlgSolutions_witness :
    let P := pentaWitnessFive
    let hreg := pentaWitnessFive_isLeadingRegular
    let a := leadingBorderVec P (by decide : 4 + 1 ≤ 5)
    let b := leadingEigenbasisPosLast hreg 4 (by decide : 4 ≤ 5)
    let hP4 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 4 ≤ 5)
    let hP5 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 5 ≤ 5)
    let lam : Fin 4 → ℝ := fun r ↦ hP4.eigenvaluesInc (Fin.cast (Fintype.card_fin 4).symm r)
    let mu : Fin 5 → ℝ := fun k ↦ hP5.eigenvaluesInc (Fin.cast (Fintype.card_fin 5).symm k)
    let xi : Fin 4 → ℝ := fun r ↦
      Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)))
    let Rsq : ℝ := ∑ r : Fin 4, xi r ^ 2
    P.IsBanded 2 2 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 2 ∧ a 3 = 1 ∧
      bandedTailNormSq 2 a = 5 ∧ Rsq = 5 ∧ 0 = borderedDiag lam mu ∧
      a ∈ stepAlgSolutions 2 b xi Rsq 0 ∧ -a ∈ stepAlgSolutions 2 b xi Rsq 0 ∧
      a ∉ stepAlgSolutions 1 b xi Rsq 0 ∧
      2 ≤ (stepAlgSolutions 2 b xi Rsq 0).card ∧ (stepAlgSolutions 2 b xi Rsq 0).card ≤ 16 := by
  dsimp only
  let P := pentaWitnessFive
  have hreg := pentaWitnessFive_isLeadingRegular
  have hPb : P.IsBanded 2 2 := pentaWitnessFive_isBanded.1
  let a := leadingBorderVec P (by decide : 4 + 1 ≤ 5)
  have ha0 : a 0 = 0 := by simp [a, P, pentaWitnessFive_apply]
  have ha1 : a 1 = 0 := by simp [a, P, pentaWitnessFive_apply]
  have ha2 : a 2 = 2 := by simp [a, P, pentaWitnessFive_apply]
  have ha3 : a 3 = 1 := by simp [a, P, pentaWitnessFive_apply]
  have htail : bandedTailNormSq 2 a = 5 := by
    rw [bandedTailNormSq_def, show (Finset.univ.filter fun k : Fin 4 ↦ 4 ≤ k.1 + 2) = {2, 3} by
      decide, Finset.sum_pair (by decide), ha2, ha3]; norm_num
  have hdot : a ⬝ᵥ a = 5 := by
    rw [dotProduct, Fin.sum_univ_four, ha0, ha1, ha2, ha3]; norm_num
  have hne : a ≠ -a := fun hEq ↦ by
    have h2 := congrFun hEq 2; simp only [Pi.neg_apply, ha2] at h2; linarith
  let b := leadingEigenbasisPosLast hreg 4 (by decide : 4 ≤ 5)
  let hP4 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 4 ≤ 5)
  let hP5 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 5 ≤ 5)
  let lam : Fin 4 → ℝ := fun r ↦ hP4.eigenvaluesInc (Fin.cast (Fintype.card_fin 4).symm r)
  let mu : Fin 5 → ℝ := fun k ↦ hP5.eigenvaluesInc (Fin.cast (Fintype.card_fin 5).symm k)
  let xi : Fin 4 → ℝ := fun r ↦ Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)))
  let Rsq : ℝ := ∑ r : Fin 4, xi r ^ 2
  have hw := leadingRegular_banded_step_witness hreg hPb (by decide : 4 + 1 ≤ 5) hdot
    (by simp [pentaWitnessFive_apply]) hne
  have hnot1 : a ∉ stepAlgSolutions 1 b xi Rsq 0 := by
    intro hmem
    obtain ⟨s, hs_le, hs_eq⟩ := mem_stepAlgSolutions_iff.mp hmem
    have htail1 : bandedTailNormSq 1 (bandedCandidateVec b xi s) = Rsq :=
      sub_eq_zero.mp (abs_nonpos_iff.mp hs_le)
    have hdot1 : bandedCandidateVec b xi s ⬝ᵥ bandedCandidateVec b xi s = Rsq :=
      bandedCandidateVec_dotProduct_self b xi s
    rw [hs_eq] at htail1 hdot1
    linarith [ha2, (forall_lt_eq_zero_iff_bandedTailNormSq_eq 1 hdot1).mpr htail1 2 (by decide)]
  exact ⟨hPb, ha0, ha1, ha2, ha3, htail, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hnot1,
    hw.2.2.2.2.1, by simpa using hw.2.2.2.2.2⟩

/-- Concrete non-vacuity witness for `mem_degenerateStepAlgSolutions_of_orth`: the `3 × 3`
diagonal matrix `A = diagonal ![1, 1, 2]` extended by `a = ![0, 0, 1]` and `h = 2` is
`(1, 1)`-banded, satisfies `WithLp.toLp 2 a ∈ (eigenspaceAt A 1)ᗮ`, and places `a` in the
`2 ^ 1`-element reduced candidate set `degenerateStepAlgSolutions 1 {0, 1}`. -/
theorem degenerateBanded_witness_fin_four :
    let lam : Fin 3 → ℝ := ![1, 1, 2]
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal lam
    let a : Fin 3 → ℝ := ![0, 0, 1]
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let D : Finset (Fin 3) := {0, 1}
    A.IsHermitian ∧ A.IsBanded 1 1 ∧ (symBorderMatrix A a 2).IsBanded 1 1 ∧
      WithLp.toLp 2 a ∈ (eigenspaceAt A 1)ᗮ ∧ bandedTailNormSq 1 a = a ⬝ᵥ a ∧
      a ∈ degenerateStepAlgSolutions 1 D b (fun r ↦ |a ⬝ᵥ ⇑(b r)|) (a ⬝ᵥ a) 0 ∧
      (degenerateStepAlgSolutions 1 D b (fun r ↦ |a ⬝ᵥ ⇑(b r)|) (a ⬝ᵥ a) 0).card ≤ 2 := by
  dsimp only
  let lam : Fin 3 → ℝ := ![1, 1, 2]
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal lam
  let a : Fin 3 → ℝ := ![0, 0, 1]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let D : Finset (Fin 3) := {0, 1}
  have hA : A.IsHermitian := isHermitian_diagonal_of_self_adjoint lam (by ext i; simp)
  have hAb : A.IsBanded 1 1 := by
    rw [isBanded_def]; intro i j hij; exact diagonal_apply_ne lam fun h ↦ by subst h; simp at hij
  have hM : (symBorderMatrix A a 2).IsBanded 1 1 :=
    (isBanded_symBorderMatrix_step_iff hAb a 2).mpr fun k hk ↦ by
      fin_cases k <;> simp at hk ⊢ <;> rfl
  have hb : ∀ r : Fin 3, A *ᵥ ⇑(b r) = lam r • ⇑(b r) := fun r ↦ by
    ext i; fin_cases r <;> fin_cases i <;>
      simp [A, b, lam, EuclideanSpace.basisFun_apply, mulVec_diagonal]
  have hD : ∀ r : Fin 3, lam r = 1 ↔ r ∈ D := fun r ↦ by fin_cases r <;> simp [lam, D]
  have ha_perp : WithLp.toLp 2 a ∈ (eigenspaceAt A 1)ᗮ :=
    (mem_eigenspaceAt_orthogonal_iff_orthonormalBasis hb 1 D hD _).2.mpr fun r hr ↦ by
      rw [show a ⬝ᵥ ⇑(b r) = a r by simp [b, EuclideanSpace.basisFun_apply, dotProduct]]
      rcases Finset.mem_insert.mp hr with rfl | hr2
      · rfl
      · rw [Finset.mem_singleton.mp hr2]; rfl
  have hres := mem_degenerateStepAlgSolutions_of_orth hAb hb 1 hD ha_perp hM
    (xi := fun r ↦ |a ⬝ᵥ ⇑(b r)|) (fun _ _ ↦ (abs_abs _).symm) rfl
  refine ⟨hA, hAb, hM, ha_perp, hres.2.1, hres.2.2.2.1, ?_⟩
  simpa only [show Dᶜ.card = 1 by decide, pow_one] using hres.2.2.2.2

end Witnesses

end Papers.arxiv_2106_01819
