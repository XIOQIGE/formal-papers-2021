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
public import PaperLib.NumericalAnalysis.LinearAlgebra.MatrixCompletion.Jennrich

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Steps 4–5: Jennrich Decomposition and Third-Factor Recovery

This file formalizes Steps 4 and 5 of the Mickelin–Karaman algorithm (`arXiv:2102.09661`):
1. Genericity on the Stiefel manifold of the non-vanishing and distinct-ratio slice conditions
   needed by Jennrich's algorithm (`isGenericOnStiefel_jennrich_ready`), and exact recovery of the
   first two factors up to column permutation and nonzero scaling (`step4_jennrich_recovery`).
2. Genericity of full column rank for the Step 5 linear system matrix `step5Matrix` at each
   slice and simultaneously across all slices (`isGenericOnStiefel_step5Matrix_injective`,
   `isGenericOnStiefel_step5Matrix_injective_all`), proved via an explicit diagonal submatrix
   witness constructed from an orthogonal matrix with nowhere-zero first row.
3. Definition of `recoverThirdFactor` via the Moore–Penrose pseudoinverse and exact recovery of
   the third factor (with matching scaling) and full CP tensor (`step5_recoverThirdFactor_exact`).
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators Matrix

/-! ### Section 1: Step 4 Genericity and Jennrich Factor Recovery -/

private lemma evalFactorPoly_prod {n r : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (FactorVar n r) ℝ) (x : FactorTriple n r) :
    evalFactorPoly (∏ i ∈ s, f i) x = ∏ i ∈ s, evalFactorPoly (f i) x := by
  simp [evalFactorPoly_def]

/-- Generically on the Stiefel manifold, two distinct slices `l₀ ≠ l₂` of the third factor have
all entries nonzero and pairwise distinct entry ratios, satisfying the hypotheses of Jennrich's
algorithm. -/
theorem isGenericOnStiefel_jennrich_ready {n r : ℕ} (hr : r ≤ n) {l₀ l₂ : Fin n} (hl : l₀ ≠ l₂) :
    IsGenericOnStiefel n r fun x ↦
      (∀ k : Fin r, x.2.2 l₀ k ≠ 0) ∧
      (∀ k : Fin r, x.2.2 l₂ k ≠ 0) ∧
      Function.Injective (fun k : Fin r ↦ x.2.2 l₀ k / x.2.2 l₂ k) := by
  let p : MvPolynomial (FactorVar n r) ℝ :=
    (∏ k : Fin r, varC l₀ k * varC l₂ k) *
      ∏ q : {q : Fin r × Fin r // q.1 < q.2},
        (varC l₀ q.1.1 * varC l₂ q.1.2 - varC l₀ q.1.2 * varC l₂ q.1.1)
  have hmono : ∀ x : FactorTriple n r, AssumpON x.1 x.2.1 → evalFactorPoly p x ≠ 0 →
      (∀ k : Fin r, x.2.2 l₀ k ≠ 0) ∧ (∀ k : Fin r, x.2.2 l₂ k ≠ 0) ∧
      Function.Injective (fun k : Fin r ↦ x.2.2 l₀ k / x.2.2 l₂ k) := by
    intro x _ hx
    simp only [p, evalFactorPoly_mul, evalFactorPoly_prod, evalFactorPoly_sub,
      evalFactorPoly_varC] at hx
    rcases mul_ne_zero_iff.mp hx with ⟨hprod₁, hprod₂⟩
    rw [Finset.prod_ne_zero_iff] at hprod₁ hprod₂
    have h0 : ∀ k : Fin r, x.2.2 l₀ k ≠ 0 := fun k ↦
      (mul_ne_zero_iff.mp (hprod₁ k (Finset.mem_univ k))).1
    have h2 : ∀ k : Fin r, x.2.2 l₂ k ≠ 0 := fun k ↦
      (mul_ne_zero_iff.mp (hprod₁ k (Finset.mem_univ k))).2
    refine ⟨h0, h2, fun k₁ k₂ hdiv ↦ ?_⟩
    by_contra hne
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact hprod₂ ⟨(k₁, k₂), hlt⟩ (Finset.mem_univ _)
        (sub_eq_zero.mpr ((div_eq_div_iff (h2 k₁) (h2 k₂)).mp hdiv))
    · exact hne rfl
    · exact hprod₂ ⟨(k₂, k₁), hgt⟩ (Finset.mem_univ _)
        (sub_eq_zero.mpr ((div_eq_div_iff (h2 k₂) (h2 k₁)).mp hdiv.symm))
  refine (isGenericOnStiefel_evalFactorPoly_ne_zero_of_flip hr (p := p)
    (A₀ := truncCols hr (1 : Matrix (Fin n) (Fin n) ℝ))
    (B₀ := truncCols hr (1 : Matrix (Fin n) (Fin n) ℝ)) ?_ ?_).mono hmono
  · exact assumpON_iff.mpr
      ⟨isOrthonormalCols_truncCols hr (Matrix.orthogonalGroup (Fin n) ℝ).one_mem,
       isOrthonormalCols_truncCols hr (Matrix.orthogonalGroup (Fin n) ℝ).one_mem⟩
  · intro _ _
    let C₀ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun l k ↦
      if l = l₀ then (k.1 : ℝ) + 1 else if l = l₂ then 1 else 0
    refine ⟨C₀, ?_⟩
    simp only [p, evalFactorPoly_mul, evalFactorPoly_prod, evalFactorPoly_sub,
      evalFactorPoly_varC]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun q _ ↦ ?_)
    · simp only [C₀, Matrix.of_apply, ↓reduceIte, hl.symm, mul_one]; positivity
    · simp only [C₀, Matrix.of_apply, ↓reduceIte, hl.symm]
      have hlt : (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ) := Nat.cast_lt.mpr q.2
      linarith

/-- Step 4 recovery via Jennrich's algorithm: under `AssumpON A B` and the slice hypotheses at
`l₀` and `l₂`, `PaperLib.Matrix.jennrichDecomp` recovers `A` and `B` up to a common column
permutation `σ` and nonzero column scalings `α`, `β` satisfying `α j * β j = C l₀ (σ j)`, with
injective multiplication maps. -/
theorem step4_jennrich_recovery {n r : ℕ} {A B C : Matrix (Fin n) (Fin r) ℝ}
    (hON : AssumpON A B) {l₀ l₂ : Fin n} (h0 : ∀ k : Fin r, C l₀ k ≠ 0)
    (h2 : ∀ k : Fin r, C l₂ k ≠ 0)
    (hratio : Function.Injective fun k : Fin r ↦ C l₀ k / C l₂ k) :
    let res := PaperLib.Matrix.jennrichDecomp r (cpSliceMatrix A B C l₀) (cpSliceMatrix A B C l₂)
    ∃ (σ : Equiv.Perm (Fin r)) (α β : Fin r → ℝ),
      (∀ j, α j ≠ 0) ∧ (∀ j, β j ≠ 0) ∧ (∀ j, α j * β j = C l₀ (σ j)) ∧
      (∀ i j, res.1 i j = A i (σ j) * α j) ∧
      (∀ i j, res.2 i j = B i (σ j) * β j) ∧
      Function.Injective res.1.mulVec ∧ Function.Injective res.2.mulVec := by
  dsimp only
  have hspec := PaperLib.Matrix.jennrichDecomp_spec hON.mulVec_injective_left
    hON.mulVec_injective_right h0 h2 hratio
    (cpSliceMatrix_def A B C l₀) (cpSliceMatrix_def A B C l₂)
  have hinj := PaperLib.Matrix.jennrichDecomp_mulVec_injective hON.mulVec_injective_left
    hON.mulVec_injective_right h0 h2 hratio
    (cpSliceMatrix_def A B C l₀) (cpSliceMatrix_def A B C l₂)
  rcases hres :
      PaperLib.Matrix.jennrichDecomp r (cpSliceMatrix A B C l₀) (cpSliceMatrix A B C l₂) with
    ⟨A_hat, B_hat⟩
  rw [hres] at hspec hinj
  rcases hspec with ⟨σ, α, β, hα, hβ, hαβ, hA_hat, hB_hat⟩
  exact ⟨σ, α, β, hα, hβ, hαβ, hA_hat, hB_hat, hinj.1, hinj.2⟩

/-! ### Section 2: Step 5 Matrix Full-Column-Rank Genericity -/

private noncomputable def allNonzeroRow0OrthMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  match m with
  | 0 => 0
  | 1 => 1
  | 2 => !![(3 / 5 : ℝ), 4 / 5; -(4 / 5), 3 / 5]
  | m + 3 => 1 - (2 / ((m + 3 : ℕ) : ℝ)) • Matrix.of (fun _ _ : Fin (m + 3) ↦ (1 : ℝ))

private lemma allNonzeroRow0OrthMat_isOrthonormalCols (m : ℕ) :
    (allNonzeroRow0OrthMat m).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  match m with
  | 0 => ext i; exact Fin.elim0 i
  | 1 => simp [allNonzeroRow0OrthMat]
  | 2 =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [allNonzeroRow0OrthMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  | m + 3 =>
    let N : ℕ := m + 3
    let J : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun _ _ ↦ 1)
    let Q : Matrix (Fin N) (Fin N) ℝ := 1 - (2 / (N : ℝ)) • J
    change Qᵀ * Q = 1
    have hJT : Jᵀ = J := by ext; rfl
    have hQT : Qᵀ = Q := by
      simp only [Q, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hJT]
    have hJJ : J * J = (N : ℝ) • J := by
      ext i j; simp [J, Matrix.mul_apply, Finset.sum_const, nsmul_eq_mul]
    have hN : (N : ℝ) ≠ 0 := by positivity
    rw [hQT]; ext i j
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      hJJ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, J, Matrix.of_apply, smul_eq_mul,
      mul_one]
    field_simp; ring

private lemma allNonzeroRow0OrthMat_row0_ne_zero {m : ℕ} (hm : 0 < m) (j : Fin m) :
    allNonzeroRow0OrthMat m ⟨0, hm⟩ j ≠ 0 := by
  match m with
  | 0 => omega
  | 1 => fin_cases j; norm_num [allNonzeroRow0OrthMat]
  | 2 => fin_cases j <;> norm_num [allNonzeroRow0OrthMat]
  | m + 3 =>
    simp only [allNonzeroRow0OrthMat, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_one]
    have hN : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by norm_cast; omega
    by_cases hj : (⟨0, hm⟩ : Fin (m + 3)) = j <;>
      [simp only [hj, ↓reduceIte]; simp only [hj, ↓reduceIte]] <;>
      (intro h; field_simp at h; linarith)

private noncomputable def anchorEnum {n : ℕ} (T : Finset (Fin n)) (i₀ : Fin n)
    (hi₀ : i₀ ∈ T) : Fin T.card → Fin n :=
  fun u ↦ if hu : u.1 = 0 then i₀ else
    ((Finset.equivFin (T.erase i₀)).symm ⟨u.1 - 1, by
      have := Finset.card_erase_add_one hi₀; omega⟩).1

private lemma anchorEnum_zero {n : ℕ} (T : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∈ T) :
    anchorEnum T i₀ hi₀ ⟨0, Finset.card_pos.mpr ⟨i₀, hi₀⟩⟩ = i₀ := by
  simp [anchorEnum]

private lemma anchorEnum_mem {n : ℕ} (T : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∈ T)
    (u : Fin T.card) : anchorEnum T i₀ hi₀ u ∈ T := by
  dsimp [anchorEnum]; split_ifs
  · exact hi₀
  · exact Finset.erase_subset i₀ T (Finset.coe_mem _)

private lemma anchorEnum_injective {n : ℕ} (T : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∈ T) :
    Function.Injective (anchorEnum T i₀ hi₀) := by
  intro u v huv
  have hcard := Finset.card_erase_add_one hi₀
  dsimp [anchorEnum] at huv
  split_ifs at huv with hu hv
  · exact Fin.ext (by omega)
  · exact absurd (Finset.mem_erase.mp (huv ▸ Finset.coe_mem _)).1 (by simp)
  · exact absurd (Finset.mem_erase.mp (huv.symm ▸ Finset.coe_mem _)).1 (by simp)
  · have hsub : (Finset.equivFin (T.erase i₀)).symm ⟨u.1 - 1, by omega⟩ =
        (Finset.equivFin (T.erase i₀)).symm ⟨v.1 - 1, by omega⟩ := Subtype.ext huv
    have hval := congrArg Fin.val ((Finset.equivFin (T.erase i₀)).symm.injective hsub)
    exact Fin.ext (by dsimp at hval; omega)

private noncomputable def orthBlockCol {n : ℕ} (T : Finset (Fin n)) (i₀ : Fin n)
    (hi₀ : i₀ ∈ T) (k : Fin T.card) (i : Fin n) : ℝ :=
  ∑ u : Fin T.card, if anchorEnum T i₀ hi₀ u = i then allNonzeroRow0OrthMat T.card u k else 0

private def basisCol {n : ℕ} (s i : Fin n) : ℝ :=
  if i = s then 1 else 0

private lemma orthBlockCol_anchor {n : ℕ} (T : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∈ T)
    (k : Fin T.card) : orthBlockCol T i₀ hi₀ k i₀ ≠ 0 := by
  have hpos : 0 < T.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
  let u₀ : Fin T.card := ⟨0, hpos⟩
  have hsum : orthBlockCol T i₀ hi₀ k i₀ = allNonzeroRow0OrthMat T.card u₀ k := by
    rw [orthBlockCol]
    refine (Finset.sum_eq_single u₀ (fun u _ hu ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ u₀) h)).trans (by simp [anchorEnum_zero T i₀ hi₀, u₀])
    simp [show anchorEnum T i₀ hi₀ u ≠ i₀ from fun heq ↦
      hu ((anchorEnum_injective T i₀ hi₀) (heq.trans (anchorEnum_zero T i₀ hi₀).symm))]
  rw [hsum]; exact allNonzeroRow0OrthMat_row0_ne_zero hpos k

private lemma orthBlockCol_eq_zero_of_not_mem {n : ℕ} (T : Finset (Fin n)) (i₀ : Fin n)
    (hi₀ : i₀ ∈ T) (k : Fin T.card) {s : Fin n} (hs : s ∉ T) :
    orthBlockCol T i₀ hi₀ k s = 0 := by
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  simp [show anchorEnum T i₀ hi₀ u ≠ s from fun heq ↦ hs (heq ▸ anchorEnum_mem T i₀ hi₀ u)]

private lemma dot_orthBlockCol {n : ℕ} (T : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∈ T)
    (k₁ k₂ : Fin T.card) :
    ∑ i : Fin n, orthBlockCol T i₀ hi₀ k₁ i * orthBlockCol T i₀ hi₀ k₂ i =
      if k₁ = k₂ then 1 else 0 := by
  simp only [orthBlockCol, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
  have hinner : ∀ u v : Fin T.card,
      (∑ i : Fin n,
        (if anchorEnum T i₀ hi₀ u = i then allNonzeroRow0OrthMat T.card u k₁ else 0) *
        (if anchorEnum T i₀ hi₀ v = i then allNonzeroRow0OrthMat T.card v k₂ else 0)) =
      if v = u then allNonzeroRow0OrthMat T.card u k₁ * allNonzeroRow0OrthMat T.card v k₂
      else 0 := fun u v ↦ by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      (anchorEnum_injective T i₀ hi₀).eq_iff]
    split_ifs <;> simp
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have horth := (Matrix.isOrthonormalCols_iff).mp (allNonzeroRow0OrthMat_isOrthonormalCols T.card)
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrArg (fun M : Matrix (Fin T.card) (Fin T.card) ℝ ↦ M k₁ k₂) horth

private lemma dot_basisCol {n : ℕ} (s₁ s₂ : Fin n) :
    ∑ i : Fin n, basisCol s₁ i * basisCol s₂ i = if s₁ = s₂ then 1 else 0 := by
  simp only [basisCol, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases h : s₁ = s₂
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma dot_orthBlockCol_basisCol {n : ℕ} (T : Finset (Fin n)) (i₀ : Fin n)
    (hi₀ : i₀ ∈ T) (k : Fin T.card) {s : Fin n} (hs : s ∉ T) :
    ∑ i : Fin n, orthBlockCol T i₀ hi₀ k i * basisCol s i = 0 := by
  simp only [basisCol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, orthBlockCol_eq_zero_of_not_mem T i₀ hi₀ k hs]

private lemma isOrthonormalCols_of_dot {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ)
    (h : ∀ j₁ j₂ : Fin r, ∑ i : Fin n, M i j₁ * M i j₂ = if j₁ = j₂ then 1 else 0) :
    M.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h j₁ j₂

private noncomputable def splitOrthMat {n K₁ K₂ r : ℕ} (hK : K₁ + K₂ = r)
    (T : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∈ T) (hKT : K₁ ≤ T.card)
    (ι : Fin K₂ → Fin n) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    if hj : j.1 < K₁ then orthBlockCol T i₀ hi₀ ⟨j.1, by omega⟩ i
    else basisCol (ι ⟨j.1 - K₁, by omega⟩) i

private lemma splitOrthMat_isOrthonormalCols {n K₁ K₂ r : ℕ} (hK : K₁ + K₂ = r)
    (T : Finset (Fin n)) (i₀ : Fin n) (hi₀ : i₀ ∈ T) (hKT : K₁ ≤ T.card)
    (ι : Fin K₂ → Fin n) (hι_inj : Function.Injective ι) (hι_not : ∀ k, ι k ∉ T) :
    (splitOrthMat hK T i₀ hi₀ hKT ι).IsOrthonormalCols := by
  refine isOrthonormalCols_of_dot _ fun j₁ j₂ ↦ ?_
  dsimp [splitOrthMat]
  by_cases h1 : j₁.1 < K₁ <;> by_cases h2 : j₂.1 < K₁
  · simp only [h1, h2, ↓reduceDIte, dot_orthBlockCol]
    by_cases heq : j₁ = j₂
    · subst heq; simp
    · simp [heq, show (⟨j₁.1, by omega⟩ : Fin T.card) ≠ ⟨j₂.1, by omega⟩ from fun h ↦
        heq (Fin.ext (by simpa using congrArg (Fin.val (n := T.card)) h))]
  · have hne : j₁ ≠ j₂ := fun h ↦ h2 (h ▸ h1)
    simp only [h1, h2, ↓reduceDIte, hne, ↓reduceIte]
    exact dot_orthBlockCol_basisCol T i₀ hi₀ _ (hι_not _)
  · have hne : j₁ ≠ j₂ := fun h ↦ h1 (h ▸ h2)
    simp only [h1, h2, ↓reduceDIte, hne, ↓reduceIte]
    simp_rw [mul_comm (basisCol _ _)]; exact dot_orthBlockCol_basisCol T i₀ hi₀ _ (hι_not _)
  · simp only [h1, h2, ↓reduceDIte, dot_basisCol]
    by_cases heq : j₁ = j₂
    · subst heq; simp
    · simp [heq, show ι ⟨j₁.1 - K₁, by omega⟩ ≠ ι ⟨j₂.1 - K₁, by omega⟩ from fun h ↦
        heq (Fin.ext (by have hval := congrArg Fin.val (hι_inj h); dsimp at hval; omega))]

private lemma isOrthonormalCols_submatrix_equiv {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ)
    (hM : M.IsOrthonormalCols) (σ : Fin r ≃ Fin r) :
    (M.submatrix id σ).IsOrthonormalCols := by
  refine isOrthonormalCols_of_dot _ fun j₁ j₂ ↦ ?_
  have horth := (Matrix.isOrthonormalCols_iff).mp hM
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, σ.apply_eq_iff_eq] using
    congrArg (fun X : Matrix (Fin r) (Fin r) ℝ ↦ X (σ j₁) (σ j₂)) horth

private lemma evalFactorPoly_step5Submatrix {n r b : ℕ} (l : Fin n)
    (e : Fin r → Step5EqIdx n b l) (x : FactorTriple n r) :
    evalFactorPoly (Matrix.of fun row col ↦
        varA (e row).1.1 col * varB (e row).1.2 col).det x =
      ((step5Matrix x.1 x.2.1 b l).submatrix e id).det := by
  rw [← evalFactorPoly_matrix_det]
  congr 1; ext row col
  simp [evalFactorPoly_mul, evalFactorPoly_varA, evalFactorPoly_varB, step5Matrix_apply]

private lemma colFlip0_if_eq_zero_iff {n r : ℕ} (f : Bool) (M : Matrix (Fin n) (Fin r) ℝ)
    (i : Fin n) (j : Fin r) :
    (if f = true then colFlip0 M else M) i j = 0 ↔ M i j = 0 := by
  split_ifs <;> [simp only [colFlip0_apply]; rfl]; split_ifs <;> simp

private lemma card_sdiff_image_eq {n K : ℕ} (f : Fin K ↪ Fin n) :
    (Finset.univ \ Finset.univ.image f).card = n - K := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
    Finset.card_image_of_injective _ f.injective, Finset.card_fin]

private lemma anchor_mem_sdiff_image {n K : ℕ} {S₀ : Finset (Fin n)} {i₀ : Fin n}
    (hi₀ : i₀ ∉ S₀) (f : Fin K ↪ S₀) :
    i₀ ∈ Finset.univ \ Finset.univ.image (f.trans (Function.Embedding.subtype _)) :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k hk ↦ hi₀ (hk ▸ (f k).2)⟩

/-- Generically on the Stiefel manifold, the Step 5 matrix `step5Matrix x.1 x.2.1 b l` has
injective `mulVec` map at any fixed slice `l`, provided `8 * b + 4 ≤ n` and `r ≤ n`. -/
theorem isGenericOnStiefel_step5Matrix_injective {n r b : ℕ}
    (hn : 8 * b + 4 ≤ n) (hr : r ≤ n) (l : Fin n) :
    IsGenericOnStiefel n r fun x ↦ Function.Injective (step5Matrix x.1 x.2.1 b l).mulVec := by
  let i₀ : Fin n :=
    if h : l.1 + b + 1 < n then ⟨l.1 + b + 1, h⟩ else ⟨l.1 - (b + 1), by omega⟩
  have hi₀_val : i₀.1 = if l.1 + b + 1 < n then l.1 + b + 1 else l.1 - (b + 1) := by
    dsimp only [i₀]; split_ifs <;> rfl
  have hi₀_dist : b < natDist i₀.1 l.1 := by
    have hl_lt : l.1 < n := l.isLt
    rw [natDist_def, hi₀_val]; split_ifs <;> omega
  let S₀ : Finset (Fin n) := Finset.univ \ (intervalSet n i₀.1 b ∪ intervalSet n l.1 b)
  have hi₀_not_S₀ : i₀ ∉ S₀ := fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 <|
    Finset.mem_union_left _ (mem_intervalSet_iff.mpr (by rw [natDist_def]; simp))
  have hS₀_card : r ≤ 2 * S₀.card := by
    have hU : (intervalSet n i₀.1 b ∪ intervalSet n l.1 b).card ≤ 4 * b + 2 := by
      have := Finset.card_union_le (intervalSet n i₀.1 b) (intervalSet n l.1 b)
      have := card_intervalSet_le n i₀.1 b; have := card_intervalSet_le n l.1 b; omega
    have hsdiff : S₀.card = n - (intervalSet n i₀.1 b ∪ intervalSet n l.1 b).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
    omega
  let K₁ : ℕ := min r S₀.card
  let K₂ : ℕ := r - K₁
  have hK₁_le_S₀ : K₁ ≤ S₀.card := min_le_right _ _
  have hK₂_le_S₀ : K₂ ≤ S₀.card := by omega
  have hK_sum : K₁ + K₂ = r := Nat.add_sub_of_le (min_le_left _ _)
  let φ : Fin K₁ ↪ S₀ := (Fin.castLEEmb hK₁_le_S₀).trans (Finset.equivFin S₀).symm.toEmbedding
  let ψ : Fin K₂ ↪ S₀ := (Fin.castLEEmb hK₂_le_S₀).trans (Finset.equivFin S₀).symm.toEmbedding
  have hS₀_valid : ∀ j ∈ S₀,
      (i₀, j) ∉ unknownSliceSupport n b l.1 ∧ (j, i₀) ∉ unknownSliceSupport n b l.1 := by
    intro j hj
    have hnot := (Finset.mem_sdiff.mp hj).2
    have hj_i₀ : b < natDist j.1 i₀.1 := by
      by_contra h; exact hnot (Finset.mem_union_left _ (mem_intervalSet_iff.mpr (by omega)))
    have hi₀_j : b < natDist i₀.1 j.1 := by rwa [natDist_comm] at hj_i₀
    have hj_l : b < natDist j.1 l.1 := by
      by_contra h; exact hnot (Finset.mem_union_right _ (mem_intervalSet_iff.mpr (by omega)))
    simp only [mem_unknownSliceSupport_iff]; omega
  let e : Fin r → Step5EqIdx n b l := fun k ↦
    if hk : k.1 < K₁ then ⟨(i₀, (φ ⟨k.1, hk⟩).1), (hS₀_valid _ (φ ⟨k.1, hk⟩).2).1⟩
    else ⟨((ψ ⟨k.1 - K₁, by omega⟩).1, i₀), (hS₀_valid _ (ψ ⟨k.1 - K₁, by omega⟩).2).2⟩
  have he_inj : Function.Injective e := by
    intro k₁ k₂ heq
    have hval := congrArg Subtype.val heq; dsimp [e] at hval
    by_cases h1 : k₁.1 < K₁ <;> by_cases h2 : k₂.1 < K₁ <;> simp only [h1, h2, ↓reduceDIte] at hval
    · have hk := congrArg Fin.val (φ.injective (Subtype.ext (congrArg Prod.snd hval)))
      exact Fin.ext (by simpa using hk)
    · have h1st : i₀ = (ψ ⟨k₂.1 - K₁, by omega⟩).1 := by simpa using congrArg Prod.fst hval
      exact absurd (h1st ▸ (ψ ⟨k₂.1 - K₁, by omega⟩).2) hi₀_not_S₀
    · have h1st : (ψ ⟨k₁.1 - K₁, by omega⟩).1 = i₀ := by simpa using congrArg Prod.fst hval
      exact absurd (h1st ▸ (ψ ⟨k₁.1 - K₁, by omega⟩).2) hi₀_not_S₀
    · have hk := congrArg Fin.val (ψ.injective (Subtype.ext (congrArg Prod.fst hval)))
      exact Fin.ext (by dsimp at hk; omega)
  let P : Matrix (Fin r) (Fin r) (MvPolynomial (FactorVar n r) ℝ) :=
    Matrix.of fun row col ↦ varA (e row).1.1 col * varB (e row).1.2 col
  have hmono : ∀ x : FactorTriple n r, AssumpON x.1 x.2.1 → evalFactorPoly P.det x ≠ 0 →
      Function.Injective (step5Matrix x.1 x.2.1 b l).mulVec := fun x _ hx ↦ by
    rw [evalFactorPoly_step5Submatrix] at hx
    exact (mulVec_injective_iff_exists_submatrix_det_ne_zero _).mpr ⟨e, he_inj, hx⟩
  let φₙ : Fin K₁ ↪ Fin n := φ.trans (Function.Embedding.subtype _)
  let ψₙ : Fin K₂ ↪ Fin n := ψ.trans (Function.Embedding.subtype _)
  let T_A : Finset (Fin n) := Finset.univ \ Finset.univ.image ψₙ
  let T_B : Finset (Fin n) := Finset.univ \ Finset.univ.image φₙ
  have hi₀_TA : i₀ ∈ T_A := anchor_mem_sdiff_image hi₀_not_S₀ ψ
  have hi₀_TB : i₀ ∈ T_B := anchor_mem_sdiff_image hi₀_not_S₀ φ
  have hTA_card : K₁ ≤ T_A.card := by rw [card_sdiff_image_eq ψₙ]; omega
  have hTB_card : K₂ ≤ T_B.card := by rw [card_sdiff_image_eq φₙ]; omega
  let A₀ := splitOrthMat hK_sum T_A i₀ hi₀_TA hTA_card ψₙ
  let σ_swap : Fin r ≃ Fin r :=
    { toFun := fun j ↦ if h : j.1 < K₁ then ⟨j.1 + K₂, by omega⟩ else ⟨j.1 - K₁, by omega⟩
      invFun := fun j ↦ if h : j.1 < K₂ then ⟨j.1 + K₁, by omega⟩ else ⟨j.1 - K₂, by omega⟩
      left_inv := fun ⟨j, hj⟩ ↦ by
        dsimp only
        by_cases h1 : j < K₁
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : j + K₂ < K₂
          · omega
          · exact Fin.ext (by simp only [h2, ↓reduceDIte]; omega)
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : j - K₁ < K₂
          · exact Fin.ext (by simp only [h2, ↓reduceDIte]; omega)
          · omega
      right_inv := fun ⟨j, hj⟩ ↦ by
        dsimp only
        by_cases h1 : j < K₂
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : j + K₁ < K₁
          · omega
          · exact Fin.ext (by simp only [h2, ↓reduceDIte]; omega)
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : j - K₂ < K₁
          · exact Fin.ext (by simp only [h2, ↓reduceDIte]; omega)
          · omega }
  let B₀ := (splitOrthMat (Nat.add_comm K₁ K₂ ▸ hK_sum) T_B i₀ hi₀_TB hTB_card φₙ).submatrix
    id σ_swap
  have hA₀_ON : A₀.IsOrthonormalCols :=
    splitOrthMat_isOrthonormalCols hK_sum T_A i₀ hi₀_TA hTA_card ψₙ ψₙ.injective fun k hk ↦
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hB₀_ON : B₀.IsOrthonormalCols :=
    isOrthonormalCols_submatrix_equiv _ (splitOrthMat_isOrthonormalCols _ T_B i₀ hi₀_TB hTB_card
      φₙ φₙ.injective fun k hk ↦
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)) σ_swap
  have hB₀_lt : ∀ i (col : Fin r) (hc : col.1 < K₁), B₀ i col = basisCol (φ ⟨col.1, hc⟩).1 i := by
    intro i col hc
    simp only [B₀, Matrix.submatrix_apply, id_eq, σ_swap, Equiv.coe_fn_mk, hc, ↓reduceDIte,
      splitOrthMat, Matrix.of_apply, show ¬ col.1 + K₂ < K₂ by omega]
    rw [show (⟨col.1 + K₂ - K₂, by omega⟩ : Fin K₁) = ⟨col.1, hc⟩ from Fin.ext (by dsimp; omega)]
    rfl
  have hB₀_ge : ∀ i (col : Fin r) (hc : ¬ col.1 < K₁),
      B₀ i col = orthBlockCol T_B i₀ hi₀_TB ⟨col.1 - K₁, by omega⟩ i := by
    intro i col hc
    simp only [B₀, Matrix.submatrix_apply, id_eq, σ_swap, Equiv.coe_fn_mk, hc, ↓reduceDIte,
      splitOrthMat, Matrix.of_apply, show col.1 - K₁ < K₂ by omega]
  refine (isGenericOnStiefel_evalFactorPoly_ne_zero_of_flip hr (p := P.det)
    (A₀ := A₀) (B₀ := B₀) (assumpON_iff.mpr ⟨hA₀_ON, hB₀_ON⟩) ?_).mono hmono
  intro fA fB
  refine ⟨0, ?_⟩
  let A' : Matrix (Fin n) (Fin r) ℝ := if fA = true then colFlip0 A₀ else A₀
  let B' : Matrix (Fin n) (Fin r) ℝ := if fB = true then colFlip0 B₀ else B₀
  rw [evalFactorPoly_step5Submatrix]
  let d : Fin r → ℝ := fun col ↦ A' (e col).1.1 col * B' (e col).1.2 col
  have hdiag : (step5Matrix A' B' b l).submatrix e id = Matrix.diagonal d := by
    ext row col
    simp only [Matrix.submatrix_apply, id_eq, step5Matrix_apply, Matrix.diagonal_apply]
    split_ifs with hrc
    · subst hrc; rfl
    · dsimp only [A', B']
      by_cases hcol : col.1 < K₁
      · suffices B₀ (e row).1.2 col = 0 by
          rw [(colFlip0_if_eq_zero_iff fB B₀ (e row).1.2 col).mpr this, mul_zero]
        rw [hB₀_lt _ _ hcol]
        by_cases hrow : row.1 < K₁
        · simp only [e, hrow, ↓reduceDIte, basisCol]
          have hne : (φ ⟨row.1, hrow⟩).1 ≠ (φ ⟨col.1, hcol⟩).1 := fun heq ↦
            hrc (Fin.ext (by simpa using congrArg Fin.val (φ.injective (Subtype.ext heq))))
          simp [hne]
        · simp only [e, hrow, ↓reduceDIte, basisCol]
          simp [show i₀ ≠ (φ ⟨col.1, hcol⟩).1 from fun heq ↦ hi₀_not_S₀ (heq ▸ (φ _).2)]
      · suffices A₀ (e row).1.1 col = 0 by
          rw [(colFlip0_if_eq_zero_iff fA A₀ (e row).1.1 col).mpr this, zero_mul]
        simp only [A₀, splitOrthMat, Matrix.of_apply, hcol, ↓reduceDIte]
        by_cases hrow : row.1 < K₁
        · simp only [e, hrow, ↓reduceDIte, basisCol, ψₙ]
          simp [show i₀ ≠ (ψ ⟨col.1 - K₁, by omega⟩).1 from fun heq ↦ hi₀_not_S₀ (heq ▸ (ψ _).2)]
        · simp only [e, hrow, ↓reduceDIte, basisCol, ψₙ]
          have hne : (ψ ⟨row.1 - K₁, by omega⟩).1 ≠ (ψ ⟨col.1 - K₁, by omega⟩).1 := fun heq ↦ by
            have hval := congrArg Fin.val (ψ.injective (Subtype.ext heq))
            exact hrc (Fin.ext (by dsimp at hval; omega))
          simp [hne]
  rw [hdiag, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun col _ ↦ ?_
  refine mul_ne_zero (mt (colFlip0_if_eq_zero_iff fA A₀ (e col).1.1 col).mp ?_)
    (mt (colFlip0_if_eq_zero_iff fB B₀ (e col).1.2 col).mp ?_)
  · by_cases hc : col.1 < K₁
    · simp only [e, hc, ↓reduceDIte, A₀, splitOrthMat, Matrix.of_apply]
      exact orthBlockCol_anchor T_A i₀ hi₀_TA ⟨col.1, by omega⟩
    · simp only [e, hc, ↓reduceDIte, A₀, splitOrthMat, Matrix.of_apply]; simp [basisCol, ψₙ]
  · by_cases hc : col.1 < K₁
    · simp only [e, hc, ↓reduceDIte, hB₀_lt _ _ hc]; simp [basisCol]
    · simp only [e, hc, ↓reduceDIte, hB₀_ge _ _ hc]
      exact orthBlockCol_anchor T_B i₀ hi₀_TB ⟨col.1 - K₁, by omega⟩

/-- Generically on the Stiefel manifold, the Step 5 matrix `step5Matrix x.1 x.2.1 b l` has
injective `mulVec` map simultaneously for every slice `l : Fin n`, when `8 * b + 4 ≤ n` and
`r ≤ n`. -/
theorem isGenericOnStiefel_step5Matrix_injective_all {n r b : ℕ}
    (hn : 8 * b + 4 ≤ n) (hr : r ≤ n) :
    IsGenericOnStiefel n r fun x ↦
      ∀ l : Fin n, Function.Injective (step5Matrix x.1 x.2.1 b l).mulVec := by
  refine (IsGenericOnStiefel.iInter_finset (Finset.univ : Finset (Fin n))
    fun l _ ↦ isGenericOnStiefel_step5Matrix_injective hn hr l).mono ?_
  intro x _ hx l
  exact hx l (Finset.mem_univ l)

/-! ### Section 3: Step 5 Third-Factor Recovery -/

/-- Recover the third factor matrix `C_hat` from the estimated first two factors `A_hat, B_hat`
and the observed tensor `S` by solving the Step 5 overdetermined linear system at each slice `l`
via the Moore–Penrose pseudoinverse. -/
noncomputable def recoverThirdFactor {n r : ℕ} (A_hat B_hat : Matrix (Fin n) (Fin r) ℝ)
    (b : ℕ) (S : (Fin 3 → Fin n) → ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun l j ↦
    ((step5Matrix A_hat B_hat b l).pinv *ᵥ step5RhsVec (tensorSlice S l) b l) j

/-- Exactness of Step 5 third-factor recovery: if `S` differs from `cpTensor A B C` on each slice
`l` by an unknown matrix in `unknownMatSubmodule n b l`, `step5Matrix A B b l` has full column
rank for every `l`, and `A_hat, B_hat` match `A, B` up to permutation `σ` and nonzero column
scalings `α, β`, then `recoverThirdFactor A_hat B_hat b S` recovers `C` up to `σ` and scaling
`1 / (α * β)`, yielding `cpTensor A_hat B_hat C_hat = cpTensor A B C`. -/
theorem step5_recoverThirdFactor_exact {n r b : ℕ}
    {A B C A_hat B_hat : Matrix (Fin n) (Fin r) ℝ} {S : (Fin 3 → Fin n) → ℝ}
    (hS : ∀ l : Fin n, ∃ N ∈ unknownMatSubmodule n b l.1,
      tensorSlice S l = cpSliceMatrix A B C l + N)
    (hStep5 : ∀ l : Fin n, Function.Injective (step5Matrix A B b l).mulVec)
    {σ : Equiv.Perm (Fin r)} {α β : Fin r → ℝ} (hα : ∀ j, α j ≠ 0) (hβ : ∀ j, β j ≠ 0)
    (hA_hat : ∀ i j, A_hat i j = A i (σ j) * α j)
    (hB_hat : ∀ i j, B_hat i j = B i (σ j) * β j) :
    let C_hat := recoverThirdFactor A_hat B_hat b S
    (∀ l j, C_hat l j = C l (σ j) / (α j * β j)) ∧ cpTensor A_hat B_hat C_hat = cpTensor A B C := by
  intro C_hat
  let scale : Fin r → ℝ := fun k ↦ α (σ.symm k) * β (σ.symm k)
  have hmul : ∀ l (v : Fin r → ℝ),
      (step5Matrix A_hat B_hat b l).mulVec v =
        (step5Matrix A B b l).mulVec (fun k ↦ scale k * v (σ.symm k)) := by
    intro l v; ext p
    simp only [Matrix.mulVec, dotProduct, step5Matrix_apply, hA_hat, hB_hat]
    calc ∑ j : Fin r, (A p.1.1 (σ j) * α j) * (B p.1.2 (σ j) * β j) * v j
        = ∑ j : Fin r, (A p.1.1 (σ j) * B p.1.2 (σ j)) * (scale (σ j) * v j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [scale, Equiv.symm_apply_apply]; ring
      _ = ∑ k : Fin r, (A p.1.1 k * B p.1.2 k) * (scale k * v (σ.symm k)) := by
            rw [← Equiv.sum_comp σ (fun k ↦ (A p.1.1 k * B p.1.2 k) * (scale k * v (σ.symm k)))]
            simp [Equiv.symm_apply_apply]
  have hStep5_hat : ∀ l : Fin n, Function.Injective (step5Matrix A_hat B_hat b l).mulVec := by
    intro l v₁ v₂ hv
    rw [hmul l v₁, hmul l v₂] at hv
    have hvec := hStep5 l hv
    ext j
    have hkj := congrFun hvec (σ j)
    simp only [scale, Equiv.symm_apply_apply] at hkj
    exact mul_left_cancel₀ (mul_ne_zero (hα j) (hβ j)) hkj
  have hC_hat : ∀ l j, C_hat l j = C l (σ j) / (α j * β j) := by
    intro l j
    let w : Fin r → ℝ := fun j' ↦ C l (σ j') / (α j' * β j')
    have hw_eq : (step5Matrix A_hat B_hat b l).mulVec w = step5RhsVec (tensorSlice S l) b l := by
      rcases hS l with ⟨N, hN, hSl⟩
      rw [hmul l w, ← step5Matrix_mulVec_eq_rhs hSl hN]
      congr 1; ext k
      simp only [scale, w, Equiv.apply_symm_apply]
      field_simp [hα (σ.symm k), hβ (σ.symm k)]
    have hpinv : (step5Matrix A_hat B_hat b l).pinv * step5Matrix A_hat B_hat b l = 1 :=
      Matrix.pinv_mul_self_eq_one_of_mulVec_injective (hStep5_hat l)
    have hsol : (step5Matrix A_hat B_hat b l).pinv *ᵥ step5RhsVec (tensorSlice S l) b l = w := by
      rw [← hw_eq, Matrix.mulVec_mulVec, hpinv, Matrix.one_mulVec]
    change ((step5Matrix A_hat B_hat b l).pinv *ᵥ step5RhsVec (tensorSlice S l) b l) j = w j
    rw [hsol]
  refine ⟨hC_hat, ?_⟩
  funext θ
  simp only [cpTensor_apply, hA_hat, hB_hat, hC_hat]
  calc ∑ j : Fin r, (A (θ 0) (σ j) * α j) * (B (θ 1) (σ j) * β j) *
          (C (θ 2) (σ j) / (α j * β j))
      = ∑ j : Fin r, A (θ 0) (σ j) * B (θ 1) (σ j) * C (θ 2) (σ j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hα j, hβ j]
    _ = ∑ k : Fin r, A (θ 0) k * B (θ 1) k * C (θ 2) k :=
          Equiv.sum_comp σ (fun k ↦ A (θ 0) k * B (θ 1) k * C (θ 2) k)

end Papers.arxiv_2102_09661
