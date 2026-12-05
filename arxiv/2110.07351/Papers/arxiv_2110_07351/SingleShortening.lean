module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Trofimiuk, "Shortened Polarization
   Kernels", arXiv:2110.07351 (v1), https://arxiv.org/abs/2110.07351. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07351.Defs
public import TauCeti.InformationTheory.Coding.Puncture.Basic
public import TauCeti.InformationTheory.Coding.Reindex

import TauCeti.InformationTheory.Coding.Puncture.Coherence

/-!
# Single-Coordinate Shortening of Polarization Kernels

Formalization of single-coordinate kernel shortening (`shortening.tex` §II-A and §III-A):

- **Single-coordinate shortening algorithm (`Algorithm 1` / `\label{shortening_step}`)**:
  `lastNonzeroRowInCol`, `shortenUpperTriangular`, `shortenSingleRowOp`, `shortenSingleCoordinate`,
  and invertibility preservation `isUnit_shortenSingleCoordinate`.
- **Kernel codes of single-coordinate shortened kernels (`Lemma 1` /
  `\label{shortened_kernel_codes}` and `Definition 1`)**: `shortened_kernel_codes_before`,
  `shortened_kernel_codes_from`, and `IsShortenedKernelAt`.
- **Partial distance bounds (`Lemma 2` / `\label{lemmaPD}` and `Lemma 4` / `\label{lemmaPDW}`)**:
  `partialDist_shortenSingle_ge_of_lt`, `partialDist_shortenSingle_eq_of_ge`,
  `singleModifiedRows`, and `partialDist_shortenSingle_of_weight_eq_pdp`.

## Main declarations

- `Papers.arxiv_2110_07351.colComplEquiv`, `Papers.arxiv_2110_07351.lastNonzeroRowInCol`,
  `Papers.arxiv_2110_07351.shortenUpperTriangular`,
  `Papers.arxiv_2110_07351.shortenSingleRowOp`,
  `Papers.arxiv_2110_07351.shortenSingleCoordinate`,
  `Papers.arxiv_2110_07351.isUnit_shortenSingleCoordinate`.
- `Papers.arxiv_2110_07351.shortened_kernel_codes_before`,
  `Papers.arxiv_2110_07351.shortened_kernel_codes_from`,
  `Papers.arxiv_2110_07351.IsShortenedKernelAt`,
  `Papers.arxiv_2110_07351.isShortenedKernelAt_shortenSingleCoordinate`.
- `Papers.arxiv_2110_07351.partialDist_shortenSingle_ge_of_lt`,
  `Papers.arxiv_2110_07351.partialDist_shortenSingle_eq_of_ge`,
  `Papers.arxiv_2110_07351.singleModifiedRows`,
  `Papers.arxiv_2110_07351.partialDist_shortenSingle_of_weight_eq_pdp`.

## Source correspondence

From `shortening.tex` (`arXiv:2110.07351v1`):

- §II-A: `lastNonzeroRowInCol`, `shortenUpperTriangular`,
  `shortenSingleRowOp`, `shortenSingleCoordinate`, `isUnit_shortenSingleCoordinate`.
- §II-A:
  `shortened_kernel_codes_before`, `shortened_kernel_codes_from`, `IsShortenedKernelAt`.
- §III-A:
  `partialDist_shortenSingle_ge_of_lt`, `partialDist_shortenSingle_eq_of_ge`,
  `singleModifiedRows`, `partialDist_shortenSingle_of_weight_eq_pdp`.

## Formalization Notes

None; `shortened_kernel_codes_from` proves
$\mathcal{C}_{K'}^{(i)} = s_{\{j\}}(\mathcal{C}_K^{(i+1)})$ for the full range $a \le i \le l - 1$,
strictly generalizing the paper's $a < i < l - 1$ (`shortening.tex:50`) so that
`IsShortenedKernelAt` covers all $i \in [l - 1]$.
-/

public section

open scoped Matrix BigOperators
open Finset Function Matrix

namespace Papers.arxiv_2110_07351

private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_ne_zero_iff {c : ZMod 2} : c ≠ 0 ↔ c = 1 :=
  ⟨fun h ↦ (zmod_two_eq_zero_or_one c).resolve_left h, fun h ↦ h ▸ one_ne_zero⟩

private lemma hammingDist_eq_hammingNorm_sub {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    hammingDist x y = hammingNorm (x - y) := by
  simp [hammingDist, hammingNorm, sub_eq_zero]

private noncomputable def predOfNe {n : ℕ} (j y : Fin (n + 1)) (hy : y ≠ j) : Fin n :=
  Classical.choose (Fin.exists_succAbove_eq hy)

private lemma succAbove_predOfNe {n : ℕ} (j y : Fin (n + 1)) (hy : y ≠ j) :
    j.succAbove (predOfNe j y hy) = y :=
  Classical.choose_spec (Fin.exists_succAbove_eq hy)

private lemma predOfNe_succAbove {n : ℕ} (j : Fin (n + 1)) (c : Fin n) :
    predOfNe j (j.succAbove c) (Fin.succAbove_ne j c) = c :=
  Fin.succAbove_right_injective (succAbove_predOfNe j (j.succAbove c) (Fin.succAbove_ne j c))

private lemma val_predOfNe_of_lt {n : ℕ} {a s : Fin (n + 1)} (hsa : s ≠ a) (hlt : s.1 < a.1) :
    (predOfNe a s hsa).1 = s.1 := by
  have hspec := congrArg Fin.val (succAbove_predOfNe a s hsa)
  rcases lt_or_ge (predOfNe a s hsa).1 a.1 with hc | hc
  · rw [Fin.succAbove_of_castSucc_lt a _ (Fin.lt_def.mpr hc), Fin.val_castSucc] at hspec
    exact hspec
  · rw [Fin.succAbove_of_le_castSucc a _ (Fin.le_def.mpr hc), Fin.val_succ] at hspec
    omega

private lemma val_predOfNe_of_gt {n : ℕ} {a s : Fin (n + 1)} (hsa : s ≠ a) (hgt : a.1 < s.1) :
    (predOfNe a s hsa).1 + 1 = s.1 := by
  have hspec := congrArg Fin.val (succAbove_predOfNe a s hsa)
  rcases lt_or_ge (predOfNe a s hsa).1 a.1 with hc | hc
  · rw [Fin.succAbove_of_castSucc_lt a _ (Fin.lt_def.mpr hc), Fin.val_castSucc] at hspec
    omega
  · rw [Fin.succAbove_of_le_castSucc a _ (Fin.le_def.mpr hc), Fin.val_succ] at hspec
    exact hspec

/-! ### Coordinate complement equivalence and Algorithm 1 (`ShortenSingleCoordinate`) -/

section SingleStep

/-- Canonical order-preserving equivalence `Fin n ≃ ({j}ᶜ : Set (Fin (n + 1)))` given by
`Fin.succAbove j`. -/
@[expose] noncomputable def colComplEquiv {n : ℕ} (j : Fin (n + 1)) :
    Fin n ≃ ({j}ᶜ : Set (Fin (n + 1))) where
  toFun c := ⟨j.succAbove c, Fin.succAbove_ne j c⟩
  invFun y := Classical.choose (Fin.exists_succAbove_eq y.2)
  left_inv c :=
    Fin.succAbove_right_injective
      (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne j c)))
  right_inv y := Subtype.ext (Classical.choose_spec (Fin.exists_succAbove_eq y.2))

/-- Forward evaluation of `colComplEquiv`. -/
@[simp, grind =]
theorem coe_colComplEquiv_apply {n : ℕ} (j : Fin (n + 1)) (c : Fin n) :
    ((colComplEquiv j c : ({j}ᶜ : Set (Fin (n + 1)))) : Fin (n + 1)) = j.succAbove c :=
  rfl

/-- In any invertible binary square matrix `K`, every column `j` has at least one nonzero entry. -/
theorem exists_nonzero_in_col_of_isUnit {n : ℕ} {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    (hK : IsUnit K) (j : Fin (n + 1)) :
    ∃ i : Fin (n + 1), K i j ≠ 0 := by
  by_contra! hall
  have hmul : K *ᵥ (Pi.single j (1 : ZMod 2) : Fin (n + 1) → ZMod 2) = 0 := by
    ext i
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [Finset.sum_eq_single j]
    · simp [hall i]
    · intro c _ hcj
      rw [Pi.single_apply, ite_eq_right hcj, mul_zero]
    · intro hj'
      exact absurd (Finset.mem_univ j) hj'
  have hdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
  have hzero : (Pi.single j (1 : ZMod 2) : Fin (n + 1) → ZMod 2) = 0 := by
    have hinv := congrArg (K⁻¹ *ᵥ ·) hmul
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul K hdet, one_mulVec, mulVec_zero] at hinv
    exact hinv
  have hj := congrFun hzero j
  simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at hj

/-- Index $a \in [n + 1]$ of the last nonzero row in column `j` of `K` (defaulting to `n` when
column `j` is identically zero, matching Algorithm 1 lines 1–6). -/
@[expose] def lastNonzeroRowInCol {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (j : Fin (n + 1)) : Fin (n + 1) :=
  let S := Finset.univ.filter (fun i : Fin (n + 1) ↦ K i j ≠ 0)
  if hS : S.Nonempty then S.max' hS else ⟨n, Nat.lt_succ_self n⟩

/-- When `IsUnit K`, `K (lastNonzeroRowInCol K j) j = 1`. -/
theorem lastNonzeroRowInCol_apply_eq_one {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K) (j : Fin (n + 1)) :
    K (lastNonzeroRowInCol K j) j = 1 := by
  let S := Finset.univ.filter (fun i : Fin (n + 1) ↦ K i j ≠ 0)
  obtain ⟨i₀, hi₀⟩ := exists_nonzero_in_col_of_isUnit hK j
  have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have ha : lastNonzeroRowInCol K j = S.max' hS := dite_eq_left hS
  rw [ha]
  have hmem := Finset.max'_mem S hS
  rw [Finset.mem_filter] at hmem
  exact zmod_two_ne_zero_iff.mp hmem.2

/-- Every row strictly below `a = lastNonzeroRowInCol K j` has a `0` in column `j`. -/
theorem lastNonzeroRowInCol_eq_zero_of_gt {n : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (j : Fin (n + 1))
    {i : Fin (n + 1)} (hi : lastNonzeroRowInCol K j < i) :
    K i j = 0 := by
  let S := Finset.univ.filter (fun r : Fin (n + 1) ↦ K r j ≠ 0)
  by_cases hS : S.Nonempty
  · have ha : lastNonzeroRowInCol K j = S.max' hS := dite_eq_left hS
    rw [ha] at hi
    by_contra hne
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    exact not_lt_of_ge (Finset.le_max' S i hmem) hi
  · have ha : lastNonzeroRowInCol K j = ⟨n, Nat.lt_succ_self n⟩ := dite_eq_right hS
    rw [ha] at hi
    have hlt : n < i.1 := hi
    omega

/-- Upper-unitriangular matrix $T$ implementing the row additions of Algorithm 1 lines 7–9. -/
@[expose] def shortenUpperTriangular {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (j : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  let a := lastNonzeroRowInCol K j
  Matrix.of fun i r ↦ (if i = r then 1 else 0) + (if i < a ∧ K i j = 1 ∧ r = a then 1 else 0)

/-- `shortenUpperTriangular K j` is upper unitriangular. -/
theorem isUpperUnitriangular_shortenUpperTriangular {n : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (j : Fin (n + 1)) :
    IsUpperUnitriangular (shortenUpperTriangular K j) := by
  refine ⟨fun i r hri ↦ ?_, fun i ↦ ?_⟩
  · simp only [shortenUpperTriangular, Matrix.of_apply]
    have hir : i ≠ r := ne_of_gt hri
    have hnot : ¬ (i < lastNonzeroRowInCol K j ∧ K i j = 1 ∧ r = lastNonzeroRowInCol K j) := by
      rintro ⟨hia, _, rfl⟩
      exact lt_asymm hri hia
    rw [ite_eq_right hir, ite_eq_right hnot, add_zero]
  · simp only [shortenUpperTriangular, Matrix.of_apply]
    have hnot : ¬ (i < lastNonzeroRowInCol K j ∧ K i j = 1 ∧ i = lastNonzeroRowInCol K j) := by
      rintro ⟨hia, _, rfl⟩
      exact lt_irrefl _ hia
    rw [ite_eq_right hnot, add_zero]
    simp

/-- `shortenUpperTriangular K j` is invertible over $\mathbb{F}_2$. -/
theorem isUnit_shortenUpperTriangular {n : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (j : Fin (n + 1)) :
    IsUnit (shortenUpperTriangular K j) := by
  have hU := isUpperUnitriangular_shortenUpperTriangular K j
  rw [Matrix.isUnit_iff_isUnit_det]
  have htri : (shortenUpperTriangular K j).BlockTriangular id := fun i r hri ↦ hU.1 i r hri
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hU.2]

/-- Intermediate matrix $\widehat{K} = T K$ after equivalent row additions in Algorithm 1. -/
@[expose] def shortenSingleRowOp {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (j : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
  shortenUpperTriangular K j * K

/-- Row evaluation of `shortenSingleRowOp K j`. -/
theorem row_shortenSingleRowOp {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (j i : Fin (n + 1)) :
    (shortenSingleRowOp K j).row i =
      if i < lastNonzeroRowInCol K j ∧ K i j = 1 then
        K.row i + K.row (lastNonzeroRowInCol K j)
      else K.row i := by
  ext c
  simp only [shortenSingleRowOp, shortenUpperTriangular, Matrix.row_apply, Matrix.mul_apply,
    Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ r : Fin (n + 1), (if i = r then (1 : ZMod 2) else 0) * K r c = K i c := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hri; simp [hri.symm]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  have h2 : ∑ r : Fin (n + 1),
      (if i < lastNonzeroRowInCol K j ∧ K i j = 1 ∧ r = lastNonzeroRowInCol K j
        then (1 : ZMod 2) else 0) * K r c =
      if i < lastNonzeroRowInCol K j ∧ K i j = 1
        then K (lastNonzeroRowInCol K j) c else 0 := by
    rw [Finset.sum_eq_single (lastNonzeroRowInCol K j)]
    · by_cases hcond : i < lastNonzeroRowInCol K j ∧ K i j = 1 <;> simp [hcond]
    · intro r _ hra; simp [hra]
    · intro ha'; exact absurd (Finset.mem_univ _) ha'
  rw [h1, h2]
  split_ifs <;> simp

/-- Column `j` of `shortenSingleRowOp K j` vanishes away from `a = lastNonzeroRowInCol K j`. -/
theorem shortenSingleRowOp_apply_col_of_ne {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K)
    (j : Fin (n + 1)) {i : Fin (n + 1)} (hia : i ≠ lastNonzeroRowInCol K j) :
    shortenSingleRowOp K j i j = 0 := by
  have hrow := congrFun (row_shortenSingleRowOp K j i) j
  simp only [Matrix.row_apply] at hrow
  rw [hrow]
  split_ifs with hcond
  · simp only [Pi.add_apply, Matrix.row_apply, hcond.2, lastNonzeroRowInCol_apply_eq_one hK j]
    exact CharTwo.add_self_eq_zero 1
  · simp only [Matrix.row_apply]
    rcases lt_trichotomy i (lastNonzeroRowInCol K j) with hlt | heq | hgt
    · rcases zmod_two_eq_zero_or_one (K i j) with h0 | h1
      · exact h0
      · exact absurd ⟨hlt, h1⟩ hcond
    · exact absurd heq hia
    · exact lastNonzeroRowInCol_eq_zero_of_gt K j hgt

/-- At `(a, j)`, `shortenSingleRowOp K j a j = 1` when `IsUnit K`. -/
theorem shortenSingleRowOp_apply_pivot {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K) (j : Fin (n + 1)) :
    shortenSingleRowOp K j (lastNonzeroRowInCol K j) j = 1 := by
  have hrow := congrFun (row_shortenSingleRowOp K j (lastNonzeroRowInCol K j)) j
  simp only [Matrix.row_apply, lt_irrefl, false_and, ↓reduceIte] at hrow
  rw [hrow, lastNonzeroRowInCol_apply_eq_one hK j]

/-- **Algorithm 1 (`\label{shortening_step}`, `ShortenSingleCoordinate`)**: obtain the $n \times n$
shortened kernel $\widetilde{K}$ from the $(n + 1) \times (n + 1)$ kernel $K$ on coordinate `j` by
applying `shortenSingleRowOp K j` and deleting row `a = lastNonzeroRowInCol K j` and column `j`. -/
@[expose] def shortenSingleCoordinate {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (j : Fin (n + 1)) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  (shortenSingleRowOp K j).submatrix (lastNonzeroRowInCol K j).succAbove j.succAbove

/-- Entrywise evaluation of `shortenSingleCoordinate`. -/
@[simp, grind =]
theorem shortenSingleCoordinate_apply {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (j : Fin (n + 1)) (r c : Fin n) :
    shortenSingleCoordinate K j r c =
      shortenSingleRowOp K j ((lastNonzeroRowInCol K j).succAbove r) (j.succAbove c) :=
  rfl

/-- `shortenSingleCoordinate K j` preserves invertibility (`IsUnit`). -/
theorem isUnit_shortenSingleCoordinate {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K) (j : Fin (n + 1)) :
    IsUnit (shortenSingleCoordinate K j) := by
  rw [← Matrix.linearIndependent_row_iff_isUnit, Fintype.linearIndependent_iff]
  intro v hv r
  let a := lastNonzeroRowInCol K j
  let w : Fin (n + 1) → ZMod 2 := fun i ↦ if hi : i = a then 0 else v (predOfNe a i hi)
  have hwa : w a = 0 := dite_eq_left rfl
  have hwsucc : ∀ s : Fin n, w (a.succAbove s) = v s := fun s ↦ by
    simp only [w, dite_eq_right (Fin.succAbove_ne a s), predOfNe_succAbove]
  have hw_mul : w ᵥ* shortenSingleRowOp K j = 0 := by
    ext c
    simp only [vecMul, dotProduct, Pi.zero_apply]
    rw [Fin.sum_univ_succAbove _ a, hwa, zero_mul, zero_add]
    by_cases hcj : c = j
    · subst hcj
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [shortenSingleRowOp_apply_col_of_ne hK c (Fin.succAbove_ne a s), mul_zero]
    · rw [← succAbove_predOfNe j c hcj]
      have hv_c := congrFun hv (predOfNe j c hcj)
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, smul_eq_mul,
        Pi.zero_apply] at hv_c
      simpa [hwsucc] using hv_c
  have hKhat_unit : IsUnit (shortenSingleRowOp K j) :=
    (isUnit_shortenUpperTriangular K j).mul hK
  have hdet : IsUnit (shortenSingleRowOp K j).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hKhat_unit
  have hw0 : w = 0 := by
    have hmul := congrArg (· ᵥ* (shortenSingleRowOp K j)⁻¹) hw_mul
    rw [vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, vecMul_one, zero_vecMul] at hmul
    exact hmul
  rw [← hwsucc r]
  exact congrFun hw0 (a.succAbove r)

end SingleStep

/-! ### Kernel codes of single-coordinate shortened kernels (Lemma 1 & Definition 1) -/

section KernelCodesShortSingle

private lemma kernelCode_shortenSingleRowOp {n : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) (j : Fin (n + 1)) (phi : ℕ) :
    kernelCode (shortenSingleRowOp K j) phi = kernelCode K phi :=
  kernelCode_upperUnitriangular_mul (isUpperUnitriangular_shortenUpperTriangular K j) K phi

private lemma mem_kernelCode_shortenSingleCoordinate_iff {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K) (j : Fin (n + 1))
    (i : ℕ) (y : Fin n → ZMod 2) :
    y ∈ kernelCode (shortenSingleCoordinate K j) i ↔
      ∃ x ∈ kernelCode K (if i ≤ (lastNonzeroRowInCol K j).1 then i else i + 1),
        x j = 0 ∧ ∀ c : Fin n, x (j.succAbove c) = y c := by
  let a := lastNonzeroRowInCol K j
  have hKhat_code : kernelCode (shortenSingleRowOp K j) (if i ≤ a.1 then i else i + 1) =
      kernelCode K (if i ≤ a.1 then i else i + 1) :=
    kernelCode_shortenSingleRowOp K j _
  constructor
  · intro hy
    obtain ⟨b, hb0, rfl⟩ := mem_kernelCode_iff.mp hy
    let x : Fin (n + 1) → ZMod 2 :=
      b ᵥ* (shortenSingleRowOp K j).submatrix a.succAbove id
    have hx_mem : x ∈ kernelCode (shortenSingleRowOp K j) (if i ≤ a.1 then i else i + 1) := by
      refine mem_kernelCode_iff.mpr
        ⟨fun s ↦ if hs : s = a then 0 else b (predOfNe a s hs), fun s hs ↦ ?_, ?_⟩
      · dsimp only
        by_cases hsa : s = a
        · exact dite_eq_left hsa
        · rw [dite_eq_right hsa]
          apply hb0
          have hne_val : s.1 ≠ a.1 := fun h ↦ hsa (Fin.ext h)
          by_cases hia : i ≤ a.1
          · rw [ite_eq_left hia] at hs
            by_cases hlt : s.1 < a.1
            · rw [val_predOfNe_of_lt hsa hlt]
              omega
            · omega
          · rw [ite_eq_right hia] at hs
            by_cases hlt : s.1 < a.1
            · rw [val_predOfNe_of_lt hsa hlt]
              omega
            · have hpred := val_predOfNe_of_gt hsa (by omega)
              change s.1 < i + 1 at hs
              omega
      · ext c
        simp only [x, vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
        rw [Fin.sum_univ_succAbove _ a, dite_eq_left rfl, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [dite_eq_right (Fin.succAbove_ne a r), predOfNe_succAbove]
    refine ⟨x, hKhat_code ▸ hx_mem, ?_, ?_⟩
    · simp only [x, vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [shortenSingleRowOp_apply_col_of_ne hK j (Fin.succAbove_ne a r), mul_zero]
    · intro c
      simp only [x, vecMul, dotProduct, Matrix.submatrix_apply, id_eq,
        shortenSingleCoordinate_apply]
      rfl
  · rintro ⟨x, hxK, hxj, hxy⟩
    have hxKhat : x ∈ kernelCode (shortenSingleRowOp K j) (if i ≤ a.1 then i else i + 1) :=
      hKhat_code.symm ▸ hxK
    obtain ⟨u, hu0, rfl⟩ := mem_kernelCode_iff.mp hxKhat
    have hua : u a = 0 := by
      have hcolj : (u ᵥ* shortenSingleRowOp K j) j = 0 := hxj
      simp only [vecMul, dotProduct] at hcolj
      rw [Finset.sum_eq_single a] at hcolj
      · rw [shortenSingleRowOp_apply_pivot hK j, mul_one] at hcolj
        exact hcolj
      · intro s _ hsa
        rw [shortenSingleRowOp_apply_col_of_ne hK j hsa, mul_zero]
      · intro ha'
        exact absurd (Finset.mem_univ a) ha'
    refine mem_kernelCode_iff.mpr ⟨fun r ↦ u (a.succAbove r), fun r hr ↦ ?_, ?_⟩
    · apply hu0
      by_cases hia : i ≤ a.1
      · rw [ite_eq_left hia]
        rcases lt_or_ge r.1 a.1 with hra | hra
        · have hsucc : (a.succAbove r).1 = r.1 := by
            rw [Fin.succAbove_of_castSucc_lt a r (Fin.lt_def.mpr hra), Fin.val_castSucc]
          omega
        · omega
      · rw [ite_eq_right hia]
        rcases lt_or_ge r.1 a.1 with hra | hra
        · have hsucc : (a.succAbove r).1 = r.1 := by
            rw [Fin.succAbove_of_castSucc_lt a r (Fin.lt_def.mpr hra), Fin.val_castSucc]
          change (a.succAbove r).1 < i + 1
          omega
        · have hsucc : (a.succAbove r).1 = r.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc a r (Fin.le_def.mpr hra), Fin.val_succ]
          change (a.succAbove r).1 < i + 1
          omega
    · ext c
      rw [← hxy c]
      simp only [vecMul, dotProduct, shortenSingleCoordinate_apply]
      rw [Fin.sum_univ_succAbove _ a, hua, zero_mul, zero_add]

/-- **Lemma 1 (`\label{shortened_kernel_codes}`, Eq. `\label{shortSingle1}`)**: for $i \le a$,
the $i$-th kernel code of $K' = \mathrm{ShortenSingleCoordinate}(K, j, l)$ coincides with the
shortened code $s_{\{j\}}(\mathcal{C}_K^{(i)})$. -/
theorem shortened_kernel_codes_before {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K) (j : Fin (n + 1))
    {i : ℕ} (hi : i ≤ (lastNonzeroRowInCol K j).1) :
    kernelCode (shortenSingleCoordinate K j) i =
      TauCeti.reindex (TauCeti.shortenAt (kernelCode K i) j) (colComplEquiv j) := by
  ext y
  rw [mem_kernelCode_shortenSingleCoordinate_iff hK j i y, ite_eq_left hi,
    TauCeti.mem_reindex]
  constructor
  · rintro ⟨x, hxK, hxj, hxy⟩
    refine ⟨fun c ↦ x c.1, TauCeti.mem_shortenAt.mpr ⟨x, hxK, hxj, fun _ ↦ rfl⟩, fun c ↦ hxy c⟩
  · rintro ⟨z, hz, hy⟩
    obtain ⟨x, hxK, hxj, hxz⟩ := TauCeti.mem_shortenAt.mp hz
    exact ⟨x, hxK, hxj, fun c ↦ (hxz (colComplEquiv j c)).trans (hy c)⟩

/-- **Lemma 1 (`\label{shortened_kernel_codes}`, Eq. `\label{shortSingle2}`)**: for $a \le i$,
the $i$-th kernel code of $K' = \mathrm{ShortenSingleCoordinate}(K, j, l)$ coincides with the
shortened code $s_{\{j\}}(\mathcal{C}_K^{(i+1)})$ (covering the full range $a \le i \le n$,
generalizing the paper's $a < i < l - 1$). -/
theorem shortened_kernel_codes_from {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K) (j : Fin (n + 1))
    {i : ℕ} (hi : (lastNonzeroRowInCol K j).1 ≤ i) :
    kernelCode (shortenSingleCoordinate K j) i =
      TauCeti.reindex (TauCeti.shortenAt (kernelCode K (i + 1)) j) (colComplEquiv j) := by
  by_cases heq : i = (lastNonzeroRowInCol K j).1
  · subst heq
    rw [shortened_kernel_codes_before hK j le_rfl]
    ext y
    simp only [TauCeti.mem_reindex, TauCeti.mem_shortenAt]
    constructor
    · rintro ⟨z, ⟨x, hxK, hxj, hxz⟩, hy⟩
      obtain ⟨u, hu0, rfl⟩ := mem_kernelCode_iff.mp hxK
      have hua : u (lastNonzeroRowInCol K j) = 0 := by
        have hcolj : (u ᵥ* K) j = 0 := hxj
        simp only [vecMul, dotProduct] at hcolj
        rw [Finset.sum_eq_single (lastNonzeroRowInCol K j)] at hcolj
        · rw [lastNonzeroRowInCol_apply_eq_one hK j, mul_one] at hcolj
          exact hcolj
        · intro s _ hsa
          rcases lt_trichotomy s (lastNonzeroRowInCol K j) with hlt | hEq | hgt
          · rw [hu0 s hlt, zero_mul]
          · exact absurd hEq hsa
          · rw [lastNonzeroRowInCol_eq_zero_of_gt K j hgt, mul_zero]
        · intro ha'; exact absurd (Finset.mem_univ _) ha'
      refine ⟨z, ⟨u ᵥ* K, mem_kernelCode_iff.mpr ⟨u, fun s hs ↦ ?_, rfl⟩, hxj, hxz⟩, hy⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hs) with hsEq | hsLt
      · have hs' : s = lastNonzeroRowInCol K j := Fin.ext hsEq
        rw [hs', hua]
      · exact hu0 s hsLt
    · rintro ⟨z, ⟨x, hxK, hxj, hxz⟩, hy⟩
      exact ⟨z, ⟨x, kernelCode_antitone K (Nat.le_succ _) hxK, hxj, hxz⟩, hy⟩
  · have hlt : (lastNonzeroRowInCol K j).1 < i := Nat.lt_of_le_of_ne hi (Ne.symm heq)
    ext y
    rw [mem_kernelCode_shortenSingleCoordinate_iff hK j i y, ite_eq_right (not_le.mpr hlt),
      TauCeti.mem_reindex]
    constructor
    · rintro ⟨x, hxK, hxj, hxy⟩
      refine ⟨fun c ↦ x c.1, TauCeti.mem_shortenAt.mpr ⟨x, hxK, hxj, fun _ ↦ rfl⟩, fun c ↦ hxy c⟩
    · rintro ⟨z, hz, hy⟩
      obtain ⟨x, hxK, hxj, hxz⟩ := TauCeti.mem_shortenAt.mp hz
      exact ⟨x, hxK, hxj, fun c ↦ (hxz (colComplEquiv j c)).trans (hy c)⟩

/-- **Definition 1 (`shortening.tex:60-62`)**: a kernel $K'$ is a **shortened kernel** of $K$ on
position `j` if its kernel codes satisfy `\label{shortSingle1}` for $i < a$ and
`\label{shortSingle2}` for $a \le i \le n$. -/
@[expose] def IsShortenedKernelAt {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (j : Fin (n + 1)) (K' : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  (∀ i : ℕ, i < (lastNonzeroRowInCol K j).1 →
    kernelCode K' i =
      TauCeti.reindex (TauCeti.shortenAt (kernelCode K i) j) (colComplEquiv j)) ∧
  (∀ i : ℕ, (lastNonzeroRowInCol K j).1 ≤ i →
    kernelCode K' i =
      TauCeti.reindex (TauCeti.shortenAt (kernelCode K (i + 1)) j) (colComplEquiv j))

/-- `shortenSingleCoordinate K j` is a valid shortened kernel of `K` on position `j`. -/
theorem isShortenedKernelAt_shortenSingleCoordinate {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K) (j : Fin (n + 1)) :
    IsShortenedKernelAt K j (shortenSingleCoordinate K j) :=
  ⟨fun _ hi ↦ shortened_kernel_codes_before hK j hi.le,
   fun _ hi ↦ shortened_kernel_codes_from hK j hi⟩

end KernelCodesShortSingle

/-! ### Partial distance bounds after single-coordinate shortening (Lemmas 2 & 4) -/

section PartialDistShortSingle

private lemma hammingDist_deleteCoord_eq_of_eq_zero {n : ℕ} (j : Fin (n + 1))
    {x y : Fin (n + 1) → ZMod 2} (hxj : x j = 0) (hyj : y j = 0) :
    hammingDist (fun c : Fin n ↦ x (j.succAbove c)) (fun c : Fin n ↦ y (j.succAbove c)) =
      hammingDist x y := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_succAbove _ j]
  have hj0 : ¬ x j ≠ y j := not_not.mpr (hxj.trans hyj.symm)
  simp [hj0]

/-- **Lemma 2 (`\label{lemmaPD}`, Eq. (13))**: for $0 \le k < a$, the $k$-th partial distance
cannot decrease under shortening on coordinate `j`: $\mathcal{D}_k(K) \le \mathcal{D}_k(K')$. -/
theorem partialDist_shortenSingle_ge_of_lt {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K) (j : Fin (n + 1))
    {k : Fin n} (hk : k.1 < (lastNonzeroRowInCol K j).1) :
    partialDist K ⟨k.1, by omega⟩ ≤ partialDist (shortenSingleCoordinate K j) k := by
  rw [← partialDist_upperUnitriangular_mul (isUpperUnitriangular_shortenUpperTriangular K j) K]
  change partialDist (shortenSingleRowOp K j) ⟨k.1, by omega⟩ ≤
    partialDist (shortenSingleCoordinate K j) k
  obtain ⟨c', hc', hceq⟩ := exists_partialDist_eq (shortenSingleCoordinate K j) k
  rw [← hceq]
  have hcode_eq : kernelCode (shortenSingleCoordinate K j) (k.1 + 1) =
      TauCeti.reindex (TauCeti.shortenAt (kernelCode K (k.1 + 1)) j) (colComplEquiv j) :=
    shortened_kernel_codes_before hK j (Nat.succ_le_of_lt hk)
  rw [hcode_eq, TauCeti.mem_reindex] at hc'
  obtain ⟨z, hz, hy⟩ := hc'
  obtain ⟨x, hxK, hxj, hxz⟩ := TauCeti.mem_shortenAt.mp hz
  have hxKhat : x ∈ kernelCode (shortenSingleRowOp K j) (k.1 + 1) :=
    (kernelCode_shortenSingleRowOp K j (k.1 + 1)).symm ▸ hxK
  have hasucc : (lastNonzeroRowInCol K j).succAbove k = ⟨k.1, by omega⟩ := by
    ext
    rw [Fin.succAbove_of_castSucc_lt _ k (Fin.lt_def.mpr hk), Fin.val_castSucc]
  have hrowj : shortenSingleRowOp K j ⟨k.1, by omega⟩ j = 0 := by
    rw [← hasucc]
    exact shortenSingleRowOp_apply_col_of_ne hK j (Fin.succAbove_ne _ k)
  have hdist : hammingDist ((shortenSingleCoordinate K j).row k) c' =
      hammingDist ((shortenSingleRowOp K j).row ⟨k.1, by omega⟩) x := by
    have hrow_eq : (shortenSingleCoordinate K j).row k =
        fun c : Fin n ↦ (shortenSingleRowOp K j).row ⟨k.1, by omega⟩ (j.succAbove c) := by
      ext c
      simp only [Matrix.row_apply, shortenSingleCoordinate_apply, hasucc]
    have hz_eq : c' = fun c : Fin n ↦ x (j.succAbove c) := by
      ext c
      exact (hy c).symm.trans (hxz (colComplEquiv j c)).symm
    rw [hrow_eq, hz_eq]
    exact hammingDist_deleteCoord_eq_of_eq_zero j hrowj hxj
  rw [hdist]
  exact partialDist_le (shortenSingleRowOp K j) ⟨k.1, by omega⟩ hxKhat

/-- **Lemma 2 (`\label{lemmaPD}`, Eq. (14))**: for $a \le k \le n - 1$, the $k$-th partial
distance of $K'$ equals $\mathcal{D}_{k+1}(K)$. -/
theorem partialDist_shortenSingle_eq_of_ge {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K) (j : Fin (n + 1))
    {k : Fin n} (hk : (lastNonzeroRowInCol K j).1 ≤ k.1) :
    partialDist (shortenSingleCoordinate K j) k = partialDist K k.succ := by
  have hasucc : (lastNonzeroRowInCol K j).succAbove k = k.succ := by
    ext
    rw [Fin.succAbove_of_le_castSucc _ k (Fin.le_def.mpr hk), Fin.val_succ]
  have hrow_eq : (shortenSingleRowOp K j).row k.succ = K.row k.succ := by
    have h := row_shortenSingleRowOp K j k.succ
    have hnot : ¬ (k.succ < lastNonzeroRowInCol K j ∧ K k.succ j = 1) := by
      rintro ⟨hlt, _⟩
      have : k.1 + 1 < (lastNonzeroRowInCol K j).1 := hlt
      omega
    rwa [ite_eq_right hnot] at h
  have hrowj : K.row k.succ j = 0 :=
    lastNonzeroRowInCol_eq_zero_of_gt K j (Fin.lt_def.mpr (by simp; omega))
  have hcode_eq : kernelCode (shortenSingleCoordinate K j) (k.1 + 1) =
      TauCeti.reindex (TauCeti.shortenAt (kernelCode K (k.1 + 2)) j) (colComplEquiv j) :=
    shortened_kernel_codes_from hK j (hk.trans (Nat.le_succ k.1))
  apply le_antisymm
  · obtain ⟨c, hc, hceq⟩ := exists_partialDist_eq K k.succ
    rw [← hceq]
    have hcj : c j = 0 := by
      obtain ⟨u, hu0, rfl⟩ := mem_kernelCode_iff.mp hc
      simp only [vecMul, dotProduct]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rcases lt_or_ge s.1 (k.succ.1 + 1) with hslt | hsge
      · rw [hu0 s hslt, zero_mul]
      · rw [lastNonzeroRowInCol_eq_zero_of_gt K j (Fin.lt_def.mpr (by simp at hsge; omega)),
          mul_zero]
    have hc' : (fun d : Fin n ↦ c (j.succAbove d)) ∈
        kernelCode (shortenSingleCoordinate K j) (k.1 + 1) := by
      rw [hcode_eq, TauCeti.mem_reindex]
      refine ⟨fun y ↦ c y.1, TauCeti.mem_shortenAt.mpr ⟨c, hc, hcj, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩
    have hdist : hammingDist ((shortenSingleCoordinate K j).row k)
        (fun d : Fin n ↦ c (j.succAbove d)) =
        hammingDist (K.row k.succ) c := by
      have hrowK' : (shortenSingleCoordinate K j).row k =
          fun d : Fin n ↦ K.row k.succ (j.succAbove d) := by
        ext d
        have h1 : shortenSingleRowOp K j k.succ (j.succAbove d) = K k.succ (j.succAbove d) :=
          congrFun hrow_eq (j.succAbove d)
        simp only [Matrix.row_apply, shortenSingleCoordinate_apply, hasucc, h1]
      rw [hrowK']
      exact hammingDist_deleteCoord_eq_of_eq_zero j hrowj hcj
    rw [← hdist]
    exact partialDist_le (shortenSingleCoordinate K j) k hc'
  · obtain ⟨c', hc', hceq⟩ := exists_partialDist_eq (shortenSingleCoordinate K j) k
    rw [← hceq]
    rw [hcode_eq, TauCeti.mem_reindex] at hc'
    obtain ⟨z, hz, hy⟩ := hc'
    obtain ⟨x, hxK, hxj, hxz⟩ := TauCeti.mem_shortenAt.mp hz
    have hdist : hammingDist ((shortenSingleCoordinate K j).row k) c' =
        hammingDist (K.row k.succ) x := by
      have hrowK' : (shortenSingleCoordinate K j).row k =
          fun d : Fin n ↦ K.row k.succ (j.succAbove d) := by
        ext d
        have h1 : shortenSingleRowOp K j k.succ (j.succAbove d) = K k.succ (j.succAbove d) :=
          congrFun hrow_eq (j.succAbove d)
        simp only [Matrix.row_apply, shortenSingleCoordinate_apply, hasucc, h1]
      have hz_eq : c' = fun d : Fin n ↦ x (j.succAbove d) := by
        ext d; exact (hy d).symm.trans (hxz (colComplEquiv j d)).symm
      rw [hrowK', hz_eq]
      exact hammingDist_deleteCoord_eq_of_eq_zero j hrowj hxj
    rw [hdist]
    exact partialDist_le K k.succ hxK

/-- Set $\mathcal{X}_{\{j\}}(K) = \{b < a \mid K[b, j] = 1\}$ of row indices modified by
equivalent additions when shortening `K` on column `j`. -/
@[expose] def singleModifiedRows {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (j : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun b : Fin (n + 1) ↦ b < lastNonzeroRowInCol K j ∧ K b j = 1)

/-- Membership characterization of `singleModifiedRows`. -/
@[simp, grind =]
theorem mem_singleModifiedRows {n : ℕ} {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)}
    {j b : Fin (n + 1)} :
    b ∈ singleModifiedRows K j ↔ b < lastNonzeroRowInCol K j ∧ K b j = 1 := by
  simp [singleModifiedRows]

/-- **Lemma 4**: for a reduced
kernel $K$ with $\mathrm{wt}(K[i]) = \mathcal{D}_i(K)$ for all $i$, the partial distances
$\mathcal{D}'$ of $K' = s_{\{j\}}(K)$ satisfy:
1. $\mathcal{D}'_k = \mathcal{D}_{k+1}$ for $a \le k < n$;
2. $\mathcal{D}_k \le \mathcal{D}'_k \le \mathrm{wt}(K'[k])$ for $k \in \mathcal{X}_{\{j\}}(K)$;
3. $\mathcal{D}'_k = \mathcal{D}_k$ for $k \in [a] \setminus \mathcal{X}_{\{j\}}(K)$. -/
theorem partialDist_shortenSingle_of_weight_eq_pdp {n : ℕ}
    {K : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)} (hK : IsUnit K)
    (hwt : ∀ i : Fin (n + 1), hammingNorm (K.row i) = partialDist K i)
    (j : Fin (n + 1)) (k : Fin n) :
    ((lastNonzeroRowInCol K j).1 ≤ k.1 →
      partialDist (shortenSingleCoordinate K j) k = partialDist K k.succ) ∧
    (k.1 < (lastNonzeroRowInCol K j).1 →
      ⟨k.1, by omega⟩ ∈ singleModifiedRows K j →
      partialDist K ⟨k.1, by omega⟩ ≤ partialDist (shortenSingleCoordinate K j) k ∧
        partialDist (shortenSingleCoordinate K j) k ≤
          hammingNorm ((shortenSingleCoordinate K j).row k)) ∧
    (k.1 < (lastNonzeroRowInCol K j).1 →
      ⟨k.1, by omega⟩ ∉ singleModifiedRows K j →
      partialDist (shortenSingleCoordinate K j) k = partialDist K ⟨k.1, by omega⟩) := by
  refine ⟨fun hk ↦ partialDist_shortenSingle_eq_of_ge hK j hk,
    fun hk _ ↦ ⟨partialDist_shortenSingle_ge_of_lt hK j hk, partialDist_le_hammingNorm _ k⟩,
    fun hk hnot ↦ ?_⟩
  let b : Fin (n + 1) := ⟨k.1, by omega⟩
  have hba : b < lastNonzeroRowInCol K j := Fin.lt_def.mpr hk
  have hKbj : K b j = 0 := by
    rw [mem_singleModifiedRows, not_and] at hnot
    rcases zmod_two_eq_zero_or_one (K b j) with h0 | h1
    · exact h0
    · exact absurd h1 (hnot hba)
  have hasucc : (lastNonzeroRowInCol K j).succAbove k = b := by
    ext
    rw [Fin.succAbove_of_castSucc_lt _ k (Fin.lt_def.mpr hk), Fin.val_castSucc]
  have hrow_unmod : (shortenSingleRowOp K j).row b = K.row b := by
    have h := row_shortenSingleRowOp K j b
    have hnot_cond : ¬ (b < lastNonzeroRowInCol K j ∧ K b j = 1) := fun hc ↦ by
      rw [hKbj] at hc; exact zero_ne_one hc.2
    rwa [ite_eq_right hnot_cond] at h
  have hnorm_eq : hammingNorm ((shortenSingleCoordinate K j).row k) = hammingNorm (K.row b) := by
    have h1 : (shortenSingleCoordinate K j).row k =
        fun c : Fin n ↦ K.row b (j.succAbove c) := by
      ext c
      have h2 : shortenSingleRowOp K j b (j.succAbove c) = K b (j.succAbove c) :=
        congrFun hrow_unmod (j.succAbove c)
      simp only [Matrix.row_apply, shortenSingleCoordinate_apply, hasucc, h2]
    rw [h1, ← hammingDist_zero_right, ← hammingDist_zero_right]
    exact hammingDist_deleteCoord_eq_of_eq_zero j hKbj (Pi.zero_apply j)
  apply le_antisymm
  · calc partialDist (shortenSingleCoordinate K j) k
      _ ≤ hammingNorm ((shortenSingleCoordinate K j).row k) := partialDist_le_hammingNorm _ k
      _ = hammingNorm (K.row b) := hnorm_eq
      _ = partialDist K b := hwt b
  · exact partialDist_shortenSingle_ge_of_lt hK j hk

end PartialDistShortSingle

end Papers.arxiv_2110_07351
