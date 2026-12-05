module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.CuttingProjector

/-!
# Scalar Linear Interpolation Projector Symbol and Block-Toeplitz Factorization

Formalization of the cutting blocks $A_1, A_2, A_3$, matrix symbol $\mathbf{p}_{L_r}(\theta)$, and
block-Toeplitz projector factorization (`\label{eqn:linear_interp_p}`–`\label{eq:structure_A2_A3}`)
of Section 5.2 of Bolten, Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean
axioms.

## Main declarations

* `tentStencil`, `scalarLinearInterpSymbol`, `linInterpMatA1`, `linInterpMatA2`, `linInterpMatA3`,
  `exists_linInterpMatA3_truncation_discrepancy`: scalar symbol $2 + 2\cos\theta$, cutting
  blocks $A_1, A_2, A_3$, row-sum identities, and `r = 3` unpadded truncation discrepancy witness.
* `linInterpCoeff`, `linInterpSymbol`, `toeplitzProjector_linInterpSymbol_eq`: uniform Fourier
  coefficients $\hat{a}_s$, symbol $\mathbf{p}_{L_r}(\theta)$, even/odd block formulas, and exact
  `finProdFinEquiv` factorization $P_{n, k}^r = T_n(\mathbf{p}_{L_r})(K^{\mathrm{Even}}_{n, k}
  \otimes I_r)$.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`), `\label{sec:linear_interpolation}`
(lines 1381–1490):
* `\label{eqn:linear_interp_p}`–`\label{eq:structure_A2_A3}`: `scalarLinearInterpSymbol`,
  `linInterpMatA1`, `linInterpMatA2`, `linInterpMatA3`,
  `exists_linInterpMatA3_truncation_discrepancy`, `linInterpCoeff`, `linInterpSymbol`,
  `toeplitzProjector_linInterpSymbol_eq`.

## Formalization notes

* Line 1453 (`\label{sec:linear_interpolation}`): for odd $r = 2m + 1$,
  $T_r(2 + 2\cos\theta) K^{\mathrm{Even}}_{r, (r+1)/2}$ has zero last column (`r = 3` bottom row
  sum $1 \ne 2$, `exists_linInterpMatA3_truncation_discrepancy`); `linInterpMatA3` formalizes the
  displayed right-hand matrix (top $2m + 1$ rows of
  $T_{2m+2}(2 + 2\cos\theta) K^{\mathrm{Even}}_{2m+2, m+1}$).
-/

public section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### 1. Scalar Linear Interpolation Symbol and Auxiliary Cutting Blocks $A_1, A_2, A_3$ -/

section ScalarAndAuxBlocks

/-- Scalar 1D linear-interpolation `[1, 2, 1]` tent stencil on integer shifts `t : ℤ`. -/
def tentStencil (t : ℤ) : ℂ :=
  if t = 0 then 2 else if t = 1 ∨ t = -1 then 1 else 0

/-- Unfolded definition of `tentStencil`. -/
theorem tentStencil_def (t : ℤ) :
    tentStencil t = if t = 0 then 2 else if t = 1 ∨ t = -1 then 1 else 0 := by rfl

/-- `tentStencil` is real-valued (`star`-invariant). -/
@[simp] theorem star_tentStencil (t : ℤ) : star (tentStencil t) = tentStencil t := by
  simp only [tentStencil]; split_ifs <;> simp

/-- Partition-of-two sum identity for even-shifted `tentStencil`. -/
theorem sum_tentStencil_two_mul {m : ℕ} {t : ℕ} (ht : t + 2 ≤ 2 * m) :
    ∑ j : Fin m, tentStencil ((t : ℤ) - 2 * (j.val : ℤ)) = 2 := by
  rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
  · rw [Finset.sum_eq_single (⟨q, by omega⟩ : Fin m)]
    · simp only [tentStencil]; split_ifs <;> first | rfl | omega
    · intro j _ hj; have hne : j.val ≠ q := fun h ↦ hj (Fin.ext h)
      simp only [tentStencil]; split_ifs <;> first | rfl | omega
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · let j₁ : Fin m := ⟨q, by omega⟩
    let j₂ : Fin m := ⟨q + 1, by omega⟩
    have hj₁_val : j₁.val = q := rfl
    have hj₂_val : j₂.val = q + 1 := rfl
    have hj₁₂ : j₁ ≠ j₂ := fun h ↦ by
      have hv := congrArg Fin.val h; rw [hj₁_val, hj₂_val] at hv; omega
    rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin m)))]
    · rw [Finset.sum_pair hj₁₂]
      have v₁ : tentStencil (((2 * q + 1 : ℕ) : ℤ) - 2 * (j₁.val : ℤ)) = 1 := by
        rw [hj₁_val]; simp only [tentStencil]; push_cast; split_ifs <;> first | rfl | omega
      have v₂ : tentStencil (((2 * q + 1 : ℕ) : ℤ) - 2 * (j₂.val : ℤ)) = 1 := by
        rw [hj₂_val]; simp only [tentStencil]; push_cast; split_ifs <;> first | rfl | omega
      rw [v₁, v₂]; norm_num
    · intro j _ hj; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hne1 : j.val ≠ q := fun h ↦ hj.1 (Fin.ext h)
      have hne2 : j.val ≠ q + 1 := fun h ↦ hj.2 (Fin.ext h)
      simp only [tentStencil]; push_cast; split_ifs <;> first | rfl | omega

/-- Scalar linear interpolation symbol $2 + 2\cos\theta$ viewed as a $1 \times 1$ matrix symbol. -/
noncomputable def scalarLinearInterpSymbol (θ : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  of fun _ _ ↦ (2 + 2 * Real.cos θ : ℂ)

/-- Unfolded definition of `scalarLinearInterpSymbol`. -/
theorem scalarLinearInterpSymbol_def (θ : ℝ) :
    scalarLinearInterpSymbol θ = of fun _ _ ↦ (2 + 2 * Real.cos θ : ℂ) := by rfl

@[simp, grind =] theorem scalarLinearInterpSymbol_apply (θ : ℝ) (α β : Fin 1) :
    scalarLinearInterpSymbol θ α β = (2 + 2 * Real.cos θ : ℂ) := by rfl

private lemma scalarLinearInterpSymbol_eq_trigPoly :
    scalarLinearInterpSymbol = fun θ : ℝ ↦ ∑ k ∈ ({-1, 0, 1} : Finset ℤ),
      Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) •
        of fun (_ _ : Fin 1) ↦ (if k = 0 then (2 : ℂ) else 1) := by
  funext θ; ext α β
  have hexp : Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ)) +
      Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) = (2 * Real.cos θ : ℂ) := by
    have hconj : Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (θ : ℂ)) =
        (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg, Int.cast_one]; ring
    rw [hconj, show Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ) = (θ : ℂ) * Complex.I by push_cast; ring]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, two_mul]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [scalarLinearInterpSymbol_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    of_apply, Int.reduceNeg, neg_eq_zero, one_ne_zero, ↓reduceIte, mul_one, Int.cast_zero,
    mul_zero, zero_mul, Complex.exp_zero, one_mul]
  linear_combination hexp.symm

/-- Matrix Fourier coefficients of `scalarLinearInterpSymbol`. -/
theorem symbolFourierCoeff_scalarLinearInterpSymbol (j : ℤ) (α β : Fin 1) :
    symbolFourierCoeff scalarLinearInterpSymbol j α β =
      if j = 0 then 2 else if |j| = 1 then 1 else 0 := by
  rw [scalarLinearInterpSymbol_eq_trigPoly, symbolFourierCoeff_trigPoly]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · by_cases hj1 : |j| = 1
    · have hmem : j ∈ ({-1, 0, 1} : Finset ℤ) := by
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hj1 with rfl | rfl <;> decide
      simp [hj0, hj1, hmem]
    · have hmem : j ∉ ({-1, 0, 1} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hj1 (by rw [h]; norm_num), hj0, fun h ↦ hj1 (by rw [h]; norm_num)⟩
      simp [hj0, hj1, hmem]

/-- Entrywise tridiagonal `[1, 2, 1]` formula for `blockToeplitz m scalarLinearInterpSymbol`. -/
theorem blockToeplitz_scalarLinearInterpSymbol_apply (m : ℕ) (i j : Fin m) (α β : Fin 1) :
    blockToeplitz m scalarLinearInterpSymbol (i, α) (j, β) =
      if i = j then 2 else if |(i.val : ℤ) - (j.val : ℤ)| = 1 then 1 else 0 := by
  rw [blockToeplitz_apply, symbolFourierCoeff_scalarLinearInterpSymbol]
  have hij : ((i.val : ℤ) - (j.val : ℤ) = 0) ↔ i = j := by
    rw [sub_eq_zero, Nat.cast_inj, Fin.ext_iff]
  simp only [hij]

/-- Auxiliary $2m \times m$ cutting block $A_1$ for even degree $r = 2m$. -/
def linInterpMatA1 (m : ℕ) : Matrix (Fin (2 * m)) (Fin m) ℂ :=
  of fun i j ↦
    if i.val = 2 * j.val + 1 then 2 else if i.val = 2 * j.val ∨ i.val = 2 * j.val + 2 then 1 else 0

/-- Unfolded definition of `linInterpMatA1`. -/
theorem linInterpMatA1_def (m : ℕ) :
    linInterpMatA1 m = of fun i j ↦
      if i.val = 2 * j.val + 1 then 2
      else if i.val = 2 * j.val ∨ i.val = 2 * j.val + 2 then 1 else 0 := by rfl

@[simp, grind =] theorem linInterpMatA1_apply (m : ℕ) (i : Fin (2 * m)) (j : Fin m) :
    linInterpMatA1 m i j =
      if i.val = 2 * j.val + 1 then 2
      else if i.val = 2 * j.val ∨ i.val = 2 * j.val + 2 then 1 else 0 := by rfl

/-- Exact factorization $A_1 = T_{2m}(2 + 2\cos\theta) K^{\mathrm{Even}}_{2m, m}$. -/
theorem linInterpMatA1_eq_blockToeplitz_mul_downsamplingEven (m : ℕ) :
    linInterpMatA1 m =
      (blockToeplitz (2 * m) scalarLinearInterpSymbol).submatrix (·, 0) (·, 0) *
        downsamplingEven (2 * m) m ℂ := by
  ext i j; have hj : 2 * j.val + 1 < 2 * m := by have := j.isLt; omega
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨2 * j.val + 1, hj⟩ : Fin (2 * m))]
  · simp only [submatrix_apply, blockToeplitz_scalarLinearInterpSymbol_apply,
      downsamplingEven_apply, ↓reduceIte, mul_one, linInterpMatA1_apply, Fin.ext_iff]
    by_cases h0 : i.val = 2 * j.val + 1
    · simp [h0]
    · have h1 : (|(i.val : ℤ) - (2 * (j.val : ℤ) + 1)| = 1) ↔
          (i.val = 2 * j.val ∨ i.val = 2 * j.val + 2) := by
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega
      have hcast : ((2 * j.val + 1 : ℕ) : ℤ) = 2 * (j.val : ℤ) + 1 := by push_cast; rfl
      simp only [h0, ↓reduceIte, hcast, h1]
  · intro l _ hl
    simp only [downsamplingEven_apply,
      show l.val ≠ 2 * j.val + 1 from fun h ↦ hl (Fin.ext h), ↓reduceIte, mul_zero]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Top row of `linInterpMatA1 m` (`m ≥ 1`) has row sum `1`. -/
theorem sum_linInterpMatA1_zero (m : ℕ) [NeZero m] :
    ∑ j : Fin m, linInterpMatA1 m 0 j = 1 := by
  rw [Finset.sum_eq_single (0 : Fin m)]
  · simp
  · intro j _ hj; have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
    have h0 : (0 : Fin (2 * m)).val = 0 := Nat.zero_mod (2 * m)
    have h1 : (0 : Fin (2 * m)).val ≠ 2 * j.val + 1 := by rw [h0]; omega
    have h2 : ¬ ((0 : Fin (2 * m)).val = 2 * j.val ∨ (0 : Fin (2 * m)).val = 2 * j.val + 2) := by
      rw [h0]; omega
    simp only [linInterpMatA1_apply, h1, h2, ↓reduceIte]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Every row `i` with `i.val ≠ 0` of `linInterpMatA1 m` has row sum `2`. -/
theorem sum_linInterpMatA1_of_ne_zero {m : ℕ} (i : Fin (2 * m)) (hi : i.val ≠ 0) :
    ∑ j : Fin m, linInterpMatA1 m i j = 2 := by
  have hrew : ∀ j : Fin m, linInterpMatA1 m i j =
      tentStencil (((i.val - 1 : ℕ) : ℤ) - 2 * (j.val : ℤ)) := fun j ↦ by
    simp only [linInterpMatA1_apply, tentStencil]; split_ifs <;> first | rfl | omega
  simp_rw [hrew]; exact sum_tentStencil_two_mul (by have := i.isLt; omega)

/-- Auxiliary $(2m + 1) \times (m + 1)$ cutting block $A_2$ for odd degree $r = 2m + 1$. -/
def linInterpMatA2 (m : ℕ) : Matrix (Fin (2 * m + 1)) (Fin (m + 1)) ℂ :=
  of fun i j ↦
    if i.val = 2 * j.val then 2 else if i.val + 1 = 2 * j.val ∨ i.val = 2 * j.val + 1 then 1 else 0

/-- Unfolded definition of `linInterpMatA2`. -/
theorem linInterpMatA2_def (m : ℕ) :
    linInterpMatA2 m = of fun i j ↦
      if i.val = 2 * j.val then 2
      else if i.val + 1 = 2 * j.val ∨ i.val = 2 * j.val + 1 then 1 else 0 := by rfl

@[simp, grind =] theorem linInterpMatA2_apply (m : ℕ) (i : Fin (2 * m + 1)) (j : Fin (m + 1)) :
    linInterpMatA2 m i j =
      if i.val = 2 * j.val then 2
      else if i.val + 1 = 2 * j.val ∨ i.val = 2 * j.val + 1 then 1 else 0 := by rfl

/-- Exact odd-row downsampling Toeplitz factorization
$A_2 = T_{2m+1}(2 + 2\cos\theta) K^{\mathrm{Odd}}_{2m+1, m+1}$. -/
theorem linInterpMatA2_eq_blockToeplitz_mul_downsamplingOdd (m : ℕ) :
    linInterpMatA2 m =
      (blockToeplitz (2 * m + 1) scalarLinearInterpSymbol).submatrix (·, 0) (·, 0) *
        (downsamplingOdd (m + 1) ℂ).submatrix (fun i ↦ ⟨i.val, by omega⟩) id := by
  ext i j; have hj : 2 * j.val < 2 * m + 1 := by have := j.isLt; omega
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨2 * j.val, hj⟩ : Fin (2 * m + 1))]
  · simp only [submatrix_apply, blockToeplitz_scalarLinearInterpSymbol_apply, id_eq,
      downsamplingOdd_apply, ↓reduceIte, mul_one, linInterpMatA2_apply, Fin.ext_iff]
    by_cases h0 : i.val = 2 * j.val
    · simp [h0]
    · have h1 : (|(i.val : ℤ) - (2 * (j.val : ℤ))| = 1) ↔
          (i.val + 1 = 2 * j.val ∨ i.val = 2 * j.val + 1) := by
        rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega
      have hcast : ((2 * j.val : ℕ) : ℤ) = 2 * (j.val : ℤ) := by push_cast; rfl
      simp only [h0, ↓reduceIte, hcast, h1]
  · intro l _ hl
    simp only [submatrix_apply, id_eq, downsamplingOdd_apply,
      show l.val ≠ 2 * j.val from fun h ↦ hl (Fin.ext h), ↓reduceIte, mul_zero]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Every row of `linInterpMatA2 m` has row sum `2`. -/
theorem sum_linInterpMatA2 (m : ℕ) (i : Fin (2 * m + 1)) :
    ∑ j : Fin (m + 1), linInterpMatA2 m i j = 2 := by
  have hrew : ∀ j : Fin (m + 1), linInterpMatA2 m i j =
      tentStencil ((i.val : ℤ) - 2 * (j.val : ℤ)) := fun j ↦ by
    simp only [linInterpMatA2_apply, tentStencil]; split_ifs <;> first | rfl | omega
  simp_rw [hrew]; exact sum_tentStencil_two_mul (by have := i.isLt; omega)

/-- Auxiliary $(2m + 1) \times (m + 1)$ block $A_3$ for odd degree $r = 2m + 1$, defined by the
explicit matrix displayed on the right-hand side of the odd-degree construction (the top $2m + 1$
rows of $T_{2m+2}(2 + 2\cos\theta) K^{\mathrm{Even}}_{2m+2, m+1}$). -/
def linInterpMatA3 (m : ℕ) : Matrix (Fin (2 * m + 1)) (Fin (m + 1)) ℂ :=
  of fun i j ↦
    if i.val = 2 * j.val + 1 then 2 else if i.val = 2 * j.val ∨ i.val = 2 * j.val + 2 then 1 else 0

/-- Unfolded definition of `linInterpMatA3`. -/
theorem linInterpMatA3_def (m : ℕ) :
    linInterpMatA3 m = of fun i j ↦
      if i.val = 2 * j.val + 1 then 2
      else if i.val = 2 * j.val ∨ i.val = 2 * j.val + 2 then 1 else 0 := by rfl

@[simp, grind =] theorem linInterpMatA3_apply (m : ℕ) (i : Fin (2 * m + 1)) (j : Fin (m + 1)) :
    linInterpMatA3 m i j =
      if i.val = 2 * j.val + 1 then 2
      else if i.val = 2 * j.val ∨ i.val = 2 * j.val + 2 then 1 else 0 := by rfl

/-- `linInterpMatA3 m` equals the top `2m + 1` rows of `linInterpMatA1 (m + 1)`. -/
theorem linInterpMatA3_eq_submatrix_linInterpMatA1 (m : ℕ) :
    linInterpMatA3 m = (linInterpMatA1 (m + 1)).submatrix (fun i ↦ ⟨i.val, by omega⟩) id := by
  ext i j; rfl

/-- Repaired Toeplitz-downsampling formula for $A_3$: `linInterpMatA3 m` equals the top $2m + 1$
rows of $T_{2(m+1)}(2 + 2\cos\theta) K^{\mathrm{Even}}_{2(m+1), m+1}$. -/
theorem linInterpMatA3_eq_submatrix_blockToeplitz_mul_downsamplingEven (m : ℕ) :
    linInterpMatA3 m =
      ((blockToeplitz (2 * (m + 1)) scalarLinearInterpSymbol).submatrix (·, 0) (·, 0) *
        downsamplingEven (2 * (m + 1)) (m + 1) ℂ).submatrix (fun i ↦ ⟨i.val, by omega⟩) id := by
  rw [← linInterpMatA1_eq_blockToeplitz_mul_downsamplingEven,
    linInterpMatA3_eq_submatrix_linInterpMatA1]

/-- Top row of `linInterpMatA3 m` has row sum `1`. -/
theorem sum_linInterpMatA3_zero (m : ℕ) :
    ∑ j : Fin (m + 1), linInterpMatA3 m 0 j = 1 := by
  rw [linInterpMatA3_eq_submatrix_linInterpMatA1]; exact sum_linInterpMatA1_zero (m + 1)

/-- Every nonzero row `i ≠ 0` of `linInterpMatA3 m` has row sum `2`. -/
theorem sum_linInterpMatA3_of_ne_zero {m : ℕ} {i : Fin (2 * m + 1)} (hi : i ≠ 0) :
    ∑ j : Fin (m + 1), linInterpMatA3 m i j = 2 := by
  rw [linInterpMatA3_eq_submatrix_linInterpMatA1]
  exact sum_linInterpMatA1_of_ne_zero ⟨i.val, by omega⟩ (fun h ↦ hi (Fin.ext h))

/-- Compiling discrepancy witness for $A_3$ at odd degree $r = 3$ ($m = 1$): the unpadded product
$T_3(2 + 2\cos\theta) K^{\mathrm{Even}}_{3, 2}$ has identically zero second column and bottom row
sum $1 \ne 2$, whereas `linInterpMatA3 1` equals the displayed $3 \times 2$ matrix
`[[1, 0], [2, 0], [1, 1]]` with bottom row sum `2`. -/
theorem exists_linInterpMatA3_truncation_discrepancy :
    ∃ m : ℕ, m = 1 ∧
      (∀ i : Fin (2 * m + 1),
        ((blockToeplitz (2 * m + 1) scalarLinearInterpSymbol).submatrix (·, 0) (·, 0) *
          downsamplingEven (2 * m + 1) (m + 1) ℂ) i ⟨m, Nat.lt_succ_self m⟩ = 0) ∧
      (∑ j : Fin (m + 1),
        ((blockToeplitz (2 * m + 1) scalarLinearInterpSymbol).submatrix (·, 0) (·, 0) *
          downsamplingEven (2 * m + 1) (m + 1) ℂ) ⟨2 * m, Nat.lt_succ_self (2 * m)⟩ j = 1) ∧
      (blockToeplitz (2 * m + 1) scalarLinearInterpSymbol).submatrix (·, 0) (·, 0) *
        downsamplingEven (2 * m + 1) (m + 1) ℂ ≠ linInterpMatA3 m ∧
      linInterpMatA3 1 = of fun (i : Fin 3) (j : Fin 2) ↦
        if i = 0 then (if j = 0 then 1 else 0)
        else if i = 1 then (if j = 0 then 2 else 0) else 1 := by
  have hrow2 : ∑ j : Fin 2, ((blockToeplitz 3 scalarLinearInterpSymbol).submatrix (·, 0) (·, 0) *
      downsamplingEven 3 2 ℂ) 2 j = 1 := by
    rw [Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply,
      Fin.sum_univ_three]
    simp only [submatrix_apply, blockToeplitz_scalarLinearInterpSymbol_apply,
      downsamplingEven_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num
  refine ⟨1, rfl, fun i ↦ ?_, hrow2, fun heq ↦ ?_, ?_⟩
  · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp only [downsamplingEven_apply, Nat.mul_one, show l.val ≠ 3 by have := l.isLt; omega,
      ↓reduceIte, mul_zero]
  · have hsum := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℂ ↦ ∑ j : Fin 2, M 2 j) heq
    rw [hrow2, sum_linInterpMatA3_of_ne_zero (by decide)] at hsum; norm_num at hsum
  · ext i j; fin_cases i <;> fin_cases j <;> simp [linInterpMatA3_apply]

end ScalarAndAuxBlocks

/-! ### 2. Uniform Symbol $\mathbf{p}_{L_r}$ and Block-Toeplitz Projector Factorization -/

section SymbolAndFactorization

/-- Uniform matrix Fourier coefficient $\hat{a}_s \in \mathbb{C}^{r \times r}$ of the scalar linear
interpolation projector symbol $\mathbf{p}_{L_r}$. -/
def linInterpCoeff (s : ℤ) (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  of fun α β ↦
    if |(s * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))| = 0 then 2
    else if |(s * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))| = 1 then 1 else 0

/-- Unfolded definition of `linInterpCoeff`. -/
theorem linInterpCoeff_def (s : ℤ) (r : ℕ) :
    linInterpCoeff s r = of fun α β ↦
      if |(s * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))| = 0 then 2
      else if |(s * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))| = 1 then 1
      else 0 := by rfl

@[simp, grind =] theorem linInterpCoeff_apply (s : ℤ) (r : ℕ) (α β : Fin r) :
    linInterpCoeff s r α β =
      if |(s * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))| = 0 then 2
      else if |(s * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))| = 1 then 1
      else 0 := by rfl

/-- Tent-difference characterization of `linInterpCoeff`. -/
theorem linInterpCoeff_apply_eq_tent (s : ℤ) (r : ℕ) (α β : Fin r) :
    linInterpCoeff s r α β =
      let d := (s * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))
      if d = 0 then 2 else if d = 1 ∨ d = -1 then 1 else 0 := by
  simp only [linInterpCoeff_apply, abs_eq_zero, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]

/-- Representation of `linInterpCoeff` via `tentStencil`. -/
theorem linInterpCoeff_eq_tentStencil (s : ℤ) (r : ℕ) (α β : Fin r) :
    linInterpCoeff s r α β =
      tentStencil ((s * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))) := by
  rw [linInterpCoeff_apply_eq_tent]; rfl

/-- `linInterpCoeff s r` vanishes identically whenever `1 < s.natAbs`. -/
theorem linInterpCoeff_eq_zero_of_natAbs_gt_one {s : ℤ} (hs : 1 < s.natAbs) (r : ℕ) :
    linInterpCoeff s r = 0 := by
  ext α β; have hα := α.isLt; have hβ := β.isLt
  rw [linInterpCoeff_apply_eq_tent, Matrix.zero_apply]; dsimp only
  rcases le_or_gt 2 s with hs_pos | hs_lt
  · have hsr : 2 * (r : ℤ) ≤ s * (r : ℤ) := mul_le_mul_of_nonneg_right hs_pos (Nat.cast_nonneg r)
    split_ifs <;> first | rfl | omega
  · have hsr : s * (r : ℤ) ≤ -2 * (r : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega : s ≤ -2) (Nat.cast_nonneg r)
    split_ifs <;> first | rfl | omega

/-- For every `r ≥ 1`, $\hat{a}_1$ has a single `1` in its top-right entry `(0, r - 1)` and `0`
elsewhere. -/
theorem linInterpCoeff_one (r : ℕ) [NeZero r] :
    linInterpCoeff 1 r = single 0 ⟨r - 1, Nat.sub_lt (NeZero.pos r) zero_lt_one⟩ 1 := by
  ext α β; have hα := α.isLt; have hβ := β.isLt; have hr : 0 < r := NeZero.pos r
  rw [linInterpCoeff_apply_eq_tent]; dsimp only
  simp only [one_mul, single_apply, Fin.ext_iff, Fin.val_zero]; split_ifs <;> first | rfl | omega

/-- Even-degree block formula $\hat{a}_{-1} = [A_1 \mid \mathbf{0}_{2m, m}]$. -/
theorem linInterpCoeff_neg_one_two_mul (m : ℕ) (α β : Fin (2 * m)) :
    linInterpCoeff (-1) (2 * m) α β =
      if h : β.val < m then linInterpMatA1 m α ⟨β.val, h⟩ else 0 := by
  have hα := α.isLt; have hβ := β.isLt; rw [linInterpCoeff_apply_eq_tent]; dsimp only
  by_cases h : β.val < m <;> simp only [h, ↓reduceDIte, linInterpMatA1_apply] <;> push_cast <;>
    (split_ifs <;> first | rfl | omega)

/-- Even-degree block formula for $\hat{a}_0$ on `Fin (2 * m)`. -/
theorem linInterpCoeff_zero_two_mul (m : ℕ) (α β : Fin (2 * m)) :
    linInterpCoeff 0 (2 * m) α β =
      if h : m ≤ β.val then linInterpMatA1 m α ⟨β.val - m, by omega⟩
      else if α.val = 0 ∧ β.val + 1 = m then 1 else 0 := by
  have hα := α.isLt; have hβ := β.isLt; rw [linInterpCoeff_apply_eq_tent]; dsimp only
  by_cases h : m ≤ β.val <;> simp only [h, ↓reduceDIte, linInterpMatA1_apply] <;> push_cast <;>
    (split_ifs <;> first | rfl | omega)

/-- Odd-degree block formula $\hat{a}_{-1} = [A_3 \mid \mathbf{0}_{2m+1, m}]$. -/
theorem linInterpCoeff_neg_one_two_mul_add_one (m : ℕ) (α β : Fin (2 * m + 1)) :
    linInterpCoeff (-1) (2 * m + 1) α β =
      if h : β.val < m + 1 then linInterpMatA3 m α ⟨β.val, h⟩ else 0 := by
  have hα := α.isLt; have hβ := β.isLt; rw [linInterpCoeff_apply_eq_tent]; dsimp only
  by_cases h : β.val < m + 1 <;> simp only [h, ↓reduceDIte, linInterpMatA3_apply] <;> push_cast <;>
    (split_ifs <;> first | rfl | omega)

/-- Odd-degree block formula $\hat{a}_0 = [\mathbf{0}_{2m+1, m} \mid A_2]$. -/
theorem linInterpCoeff_zero_two_mul_add_one (m : ℕ) (α β : Fin (2 * m + 1)) :
    linInterpCoeff 0 (2 * m + 1) α β =
      if h : m ≤ β.val then linInterpMatA2 m α ⟨β.val - m, by omega⟩ else 0 := by
  have hα := α.isLt; have hβ := β.isLt; rw [linInterpCoeff_apply_eq_tent]; dsimp only
  by_cases h : m ≤ β.val <;> simp only [h, ↓reduceDIte, linInterpMatA2_apply] <;> push_cast <;>
    (split_ifs <;> first | rfl | omega)

/-- Matrix-valued trigonometric polynomial symbol
$\mathbf{p}_{L_r}(\theta) = \hat{a}_0 + e^{-i\theta}\hat{a}_{-1} + e^{i\theta}\hat{a}_1$
associated with the scalar linear interpolation projector of polynomial degree `r`. -/
noncomputable def linInterpSymbol (r : ℕ) (θ : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  linInterpCoeff 0 r + Complex.exp (-Complex.I * (θ : ℂ)) • linInterpCoeff (-1) r +
    Complex.exp (Complex.I * (θ : ℂ)) • linInterpCoeff 1 r

/-- Unfolded definition of `linInterpSymbol`. -/
theorem linInterpSymbol_def (r : ℕ) (θ : ℝ) :
    linInterpSymbol r θ = linInterpCoeff 0 r +
      Complex.exp (-Complex.I * (θ : ℂ)) • linInterpCoeff (-1) r +
      Complex.exp (Complex.I * (θ : ℂ)) • linInterpCoeff 1 r := by rfl

@[simp, grind =] theorem linInterpSymbol_apply (r : ℕ) (θ : ℝ) (α β : Fin r) :
    linInterpSymbol r θ α β = linInterpCoeff 0 r α β +
      Complex.exp (-Complex.I * (θ : ℂ)) * linInterpCoeff (-1) r α β +
      Complex.exp (Complex.I * (θ : ℂ)) * linInterpCoeff 1 r α β := by simp [linInterpSymbol_def]

/-- Trigonometric polynomial sum form of `linInterpSymbol`. -/
theorem linInterpSymbol_eq_sum (r : ℕ) (θ : ℝ) :
    linInterpSymbol r θ = ∑ s ∈ ({-1, 0, 1} : Finset ℤ),
      Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) • linInterpCoeff s r := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    linInterpSymbol_def]
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_neg, mul_one, Int.cast_zero,
    mul_zero, zero_mul, Complex.exp_zero, one_smul]; abel

/-- Continuity of `linInterpSymbol r`. -/
theorem continuous_linInterpSymbol (r : ℕ) : Continuous (linInterpSymbol r) := by
  rw [funext (linInterpSymbol_def r)]; fun_prop

/-- Exact recovery of `linInterpCoeff j r` as the `j`-th Fourier coefficient of
`linInterpSymbol r` for every `j : ℤ`. -/
theorem symbolFourierCoeff_linInterpSymbol (r : ℕ) (j : ℤ) :
    symbolFourierCoeff (linInterpSymbol r) j = linInterpCoeff j r := by
  rw [funext (linInterpSymbol_eq_sum r), symbolFourierCoeff_trigPoly]
  by_cases hj : j ∈ ({-1, 0, 1} : Finset ℤ)
  · simp [hj]
  · simp only [hj, ↓reduceIte]
    refine (linInterpCoeff_eq_zero_of_natAbs_gt_one ?_ r).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; omega

/-- Exact block-Toeplitz projector factorization
$T_n(\mathbf{p}_{L_r})(K^{\mathrm{Even}}_{n, k} \otimes I_r) =
T_{nr}(2 + 2\cos\theta) K^{\mathrm{Even}}_{nr, kr}$ under `finProdFinEquiv` whenever `2 * k ≤ n`. -/
theorem toeplitzProjector_linInterpSymbol_eq {n k : ℕ} (hn : 2 * k ≤ n) (r : ℕ) :
    reindex finProdFinEquiv finProdFinEquiv (toeplitzProjector n k (linInterpSymbol r)) =
      (blockToeplitz (n * r) scalarLinearInterpSymbol).submatrix (·, 0) (·, 0) *
        downsamplingEven (n * r) (k * r) ℂ := by
  ext u v; obtain ⟨⟨i, α⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j, β⟩, rfl⟩ := finProdFinEquiv.surjective v
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    toeplitzProjector_def]
  have hj : 2 * j.val + 1 < n := by have := j.isLt; omega
  have hv_lt : 2 * (finProdFinEquiv (j, β)).val + 1 < n * r := by
    have := (finProdFinEquiv (j, β)).isLt
    have := (Nat.mul_assoc 2 k r).symm.trans_le (Nat.mul_le_mul_right r hn); omega
  have hLHS : (blockToeplitz n (linInterpSymbol r) *
      (downsamplingEven n k ℂ ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ))) (i, α) (j, β) =
      linInterpCoeff ((i.val : ℤ) - (2 * (j.val : ℤ) + 1)) r α β := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (⟨2 * j.val + 1, hj⟩ : Fin n)]
    · rw [Finset.sum_eq_single β]
      · rw [blockToeplitz_apply, symbolFourierCoeff_linInterpSymbol]
        simp only [kroneckerMap_apply, downsamplingEven_apply, ↓reduceIte, Matrix.one_apply,
          mul_one]; push_cast; rfl
      · intro γ _ hγ; simp only [kroneckerMap_apply, Matrix.one_apply, hγ, ↓reduceIte, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ β) habs
    · intro l _ hl; exact Finset.sum_eq_zero fun γ _ ↦ by
        simp only [kroneckerMap_apply, downsamplingEven_apply,
          show l.val ≠ 2 * j.val + 1 from fun h ↦ hl (Fin.ext h), ↓reduceIte, zero_mul, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hRHS : ((blockToeplitz (n * r) scalarLinearInterpSymbol).submatrix (·, 0) (·, 0) *
      downsamplingEven (n * r) (k * r) ℂ) (finProdFinEquiv (i, α)) (finProdFinEquiv (j, β)) =
      symbolFourierCoeff scalarLinearInterpSymbol
        (((finProdFinEquiv (i, α)).val : ℤ) -
          (2 * ((finProdFinEquiv (j, β)).val : ℤ) + 1)) 0 0 := by
    rw [Matrix.mul_apply,
      Finset.sum_eq_single (⟨2 * (finProdFinEquiv (j, β)).val + 1, hv_lt⟩ : Fin (n * r))]
    · simp only [submatrix_apply, blockToeplitz_apply, downsamplingEven_apply, ↓reduceIte, mul_one]
      push_cast; rfl
    · intro w _ hw; simp only [downsamplingEven_apply,
        show w.val ≠ 2 * (finProdFinEquiv (j, β)).val + 1 from fun h ↦ hw (Fin.ext h),
        ↓reduceIte, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hLHS, hRHS, symbolFourierCoeff_scalarLinearInterpSymbol, linInterpCoeff_apply]
  have hdiff : ((finProdFinEquiv (i, α)).val : ℤ) - (2 * ((finProdFinEquiv (j, β)).val : ℤ) + 1) =
      (((i.val : ℤ) - (2 * (j.val : ℤ) + 1)) * (r : ℤ) + (α.val : ℤ)) -
        (2 * (β.val : ℤ) + 1 - (r : ℤ)) := by
    simp only [finProdFinEquiv_apply_val]; push_cast; ring
  simp only [hdiff, abs_eq_zero]

end SymbolAndFactorization

end Papers.arxiv_2101_06434
