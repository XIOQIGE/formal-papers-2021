module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heejune Kim, "Cutoff phenomenon of the Glauber dynamics for the Ising model on complete
multipartite graphs in the high temperature regime", arXiv:2102.05279,
https://arxiv.org/abs/2102.05279. Original paper copyright (c) 2021 Heejune Kim, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.PerronReducible

import PaperLib.LinearAlgebra.Matrix.SymmetricPerron

/-!
# Spectral Theory of the Multipartite Ising Contraction Matrix

Spectral and Perron–Frobenius analysis of the interaction matrix and monotone-coupling contraction
matrix for the Glauber dynamics of the Ising model on complete multipartite graphs
(Heejune Kim, `arXiv:2102.05279`).

## Main declarations

* Interaction and contraction matrices: `interactionMatrix`, `isIrreducible_interactionMatrix`,
  `contractionMatrix`, `contractionMatrix_eq_add_smul`, `contractionMatrix_nonneg`,
  `contractionMatrix_pos`.
* Perron root, left eigenvector, critical inverse temperature, and cutoff parameters:
  `invBetaCr`, `perronLeftVec`, `perronLeftVec_vecMul_interactionMatrix`,
  `sum_div_invBetaCr_add_eq_one`, `invBetaCr_eq_mul_sum`, `perronLeftVec_mul_add_eq_sum`,
  `betaCr`, `betaCrTop`, `perronEigenvalue`, `upsilon`, `cutoffTime`.
* Independence of the Perron left eigenvector and contraction-rate formulas:
  `perronLeftVec_vecMul_contractionMatrix`, `perronLeftVec_unique_of_contractionMatrix`,
  `perronRoot_contractionMatrix`, `n_mul_one_sub_perronEigenvalue_eq_upsilon`,
  `upsilon_eq_one_sub_mul_sum`, `upsilon_eq_one_sub_div_betaCr`, `upsilon_pos_iff_lt_betaCr`,
  `upsilon_eq_one_of_one`, `perronEigenvalue_eq_one_sub_upsilon_div`, `perronEigenvalue_nonneg`,
  `perronEigenvalue_pos`, `perronEigenvalue_lt_one`, `cutoffTime_eq_betaCr`, `cutoffTime_eq_one`.
* Monotonicity and Chebyshev lower bound on the critical inverse temperature:
  `antitone_perronLeftVec`, `sum_perronLeftVec_mul_le_inv_card`,
  `sum_perronLeftVec_mul_eq_inv_card_iff`, `div_sub_one_le_betaCr`.
* Symmetric similarity and power-contraction bounds: `symContractionMatrix`,
  `isHermitian_symContractionMatrix`, `symContractionMatrix_eq_diagonal_mul_contractionMatrix`,
  `pow_contractionMatrix_eq_diagonal_mul_pow_symContractionMatrix`,
  `perronRoot_symContractionMatrix`, `sum_abs_pow_contractionMatrix_mulVec_le`,
  `sum_pow_contractionMatrix_mulVec_le`, `abs_pow_contractionMatrix_mulVec_apply_le`,
  `pow_contractionMatrix_mulVec_apply_le`, `sum_pow_contractionMatrix_mulVec_prop_le`,
  `pow_contractionMatrix_mulVec_prop_apply_le`.
* Quadratic characterization of the critical inverse temperature: `quad_denom_pos`,
  `betaCr_eq_quad_ratio`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.05279`):
* Equation `\label{upsilondef}` and `\label{betacrdef}`: `upsilon`, `betaCr`, `betaCrTop`.
* `\thlabel{upsilon}`: `perronLeftVec_vecMul_contractionMatrix`,
  `perronLeftVec_unique_of_contractionMatrix`, `perronRoot_contractionMatrix`,
  `n_mul_one_sub_perronEigenvalue_eq_upsilon`, `upsilon_eq_one_sub_mul_sum`,
  `upsilon_eq_one_sub_div_betaCr`, `upsilon_pos_iff_lt_betaCr`, `upsilon_eq_one_of_one`,
  `cutoffTime_eq_betaCr`, `cutoffTime_eq_one`.
* `\thlabel{finalfinallemma}`: `antitone_perronLeftVec`, `sum_perronLeftVec_mul_le_inv_card`,
  `sum_perronLeftVec_mul_eq_inv_card_iff`, `div_sub_one_le_betaCr`.
* `\thlabel{newlemma}`: `symContractionMatrix`, `isHermitian_symContractionMatrix`,
  `perronRoot_symContractionMatrix`, `sum_pow_contractionMatrix_mulVec_le`,
  `pow_contractionMatrix_mulVec_apply_le`, `sum_pow_contractionMatrix_mulVec_prop_le`,
  `pow_contractionMatrix_mulVec_prop_apply_le`.
* `\thlabel{slowmixinglemma}`: `quad_denom_pos`, `betaCr_eq_quad_ratio`.

## Implementation notes

* Defining `invBetaCr` and `perronLeftVec` directly from the `n`- and `β`-independent
  `interactionMatrix` avoids division by `β` and covers all `0 ≤ β` and `1 ≤ n`.
* Diagonal symmetrization and the Rayleigh-quotient bound on even powers of `symContractionMatrix`
  establish the power-contraction bounds of `\thlabel{newlemma}` for arbitrary real vectors `s`
  without sign restrictions.
* The extended-real wrapper `betaCrTop` records the `β_cr = ∞` convention when `m = 1`.

## Source notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05279

open scoped Matrix BigOperators

/-! ### Private matrix Perron–Frobenius helpers -/

private lemma perronRoot_transpose {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    Matrix.perronRoot Aᵀ = Matrix.perronRoot A := by
  classical
  have hspec : spectrum ℂ (Aᵀ.map Complex.ofReal) = spectrum ℂ (A.map Complex.ofReal) := by
    ext z
    simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    have htr : (z • (1 : Matrix ι ι ℂ) - A.map Complex.ofReal)ᵀ =
        z • (1 : Matrix ι ι ℂ) - Aᵀ.map Complex.ofReal := by
      ext i j
      simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
    rw [← htr, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  simp only [Matrix.perronRoot_def, spectralRadius_eq_of_unital, hspec]

private lemma perronRoot_eq_of_nonneg_mulVec {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    {r : ℝ} (hr : 0 ≤ r) (hAv : A *ᵥ v = r • v) : Matrix.perronRoot A = r := by
  rw [Matrix.perronRoot_def, Matrix.spectralRadius_eq_of_mulVec_eq_smul hA hv hAv,
    ENNReal.toReal_ofReal hr]

private lemma perronRoot_eq_of_nonneg_vecMul {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    {r : ℝ} (hr : 0 ≤ r) (huA : u ᵥ* A = r • u) : Matrix.perronRoot A = r := by
  rw [← perronRoot_transpose]
  refine perronRoot_eq_of_nonneg_mulVec (A := Aᵀ) (fun i j ↦ hA j i) hu hr ?_
  rwa [Matrix.mulVec_transpose]

private lemma pow_mulVec_eq_pow_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {v : ι → ℝ} {r : ℝ} (hAv : A *ᵥ v = r • v) (k : ℕ) :
    (A ^ k) *ᵥ v = r ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, pow_succ]

/-! ### 1. Interaction and contraction matrices -/

section Matrices

/-- The `m × m` interaction matrix of block proportions `p`, with `0` on the diagonal and `p i`
in every off-diagonal entry `(i, j)` (`i ≠ j`). -/
def interactionMatrix {m : ℕ} (p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else p i

/-- Definitional unfolding of `interactionMatrix`. -/
theorem interactionMatrix_def {m : ℕ} (p : Fin m → ℝ) :
    interactionMatrix p = Matrix.of fun i j ↦ if i = j then 0 else p i := rfl

@[simp, grind =]
theorem interactionMatrix_apply {m : ℕ} (p : Fin m → ℝ) (i j : Fin m) :
    interactionMatrix p i j = if i = j then 0 else p i := rfl

/-- Diagonal entries of `interactionMatrix p` vanish. -/
theorem interactionMatrix_diag {m : ℕ} (p : Fin m → ℝ) (i : Fin m) :
    interactionMatrix p i i = 0 := by
  simp

/-- Off-diagonal entries of `interactionMatrix p` equal `p i`. -/
theorem interactionMatrix_of_ne {m : ℕ} (p : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    interactionMatrix p i j = p i := by
  simp [hij]

/-- `interactionMatrix p` is entrywise nonnegative whenever `p` is nonnegative. -/
theorem interactionMatrix_nonneg {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (i j : Fin m) :
    0 ≤ interactionMatrix p i j := by
  by_cases h : i = j
  · simp [h]
  · simp [h, hp i]

/-- For `2 ≤ m` and strictly positive block proportions `p`, `interactionMatrix p` is
irreducible. -/
theorem isIrreducible_interactionMatrix {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) : (interactionMatrix p).IsIrreducible := by
  refine ⟨interactionMatrix_nonneg (fun i ↦ (hp i).le), fun i j ↦ ?_⟩
  let _ : Quiver (Fin m) := (interactionMatrix p).toQuiver
  by_cases hij : i = j
  · subst hij
    have hex : ∃ k : Fin m, k ≠ i := by
      by_cases hi0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by simp [hi0, Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
    obtain ⟨k, hki⟩ := hex
    have hik : i ≠ k := hki.symm
    have e1 : i ⟶ k := PLift.up (by simpa [hik] using hp i)
    have e2 : k ⟶ i := PLift.up (by simpa [hki] using hp k)
    exact ⟨Quiver.Path.cons (Quiver.Path.cons Quiver.Path.nil e1) e2, by simp⟩
  · have e : i ⟶ j := PLift.up (by simpa [hij] using hp i)
    exact ⟨Quiver.Path.cons Quiver.Path.nil e, by simp⟩

/-- The monotone-coupling contraction matrix `A_n` for inverse temperature `β` and `n` vertices,
with diagonal entries `1 - 1 / n` and off-diagonal entries `p i * β / n`. -/
noncomputable def contractionMatrix {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (β : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 - 1 / (n : ℝ) else p i * β / (n : ℝ)

/-- Definitional unfolding of `contractionMatrix`. -/
theorem contractionMatrix_def {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (β : ℝ) :
    contractionMatrix p n β =
      Matrix.of fun i j ↦ if i = j then 1 - 1 / (n : ℝ) else p i * β / (n : ℝ) := rfl

@[simp, grind =]
theorem contractionMatrix_apply {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (β : ℝ) (i j : Fin m) :
    contractionMatrix p n β i j = if i = j then 1 - 1 / (n : ℝ) else p i * β / (n : ℝ) := rfl

/-- Affine decomposition of `contractionMatrix` in terms of the identity and `interactionMatrix`. -/
theorem contractionMatrix_eq_add_smul {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (β : ℝ) :
    contractionMatrix p n β =
      (1 - 1 / (n : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) +
        (β / (n : ℝ)) • interactionMatrix p := by
  ext i j
  by_cases h : i = j
  · simp [h]
  · simp only [contractionMatrix_apply, h, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_zero, zero_add, interactionMatrix_apply]
    ring

/-- `contractionMatrix p n β` is entrywise nonnegative for `1 ≤ n`, `0 ≤ β`, and `0 ≤ p`. -/
theorem contractionMatrix_nonneg {m : ℕ} {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hp : ∀ i, 0 ≤ p i) (i j : Fin m) :
    0 ≤ contractionMatrix p n β i j := by
  by_cases h : i = j
  · simp only [contractionMatrix_apply, h, ↓reduceIte, sub_nonneg]
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_le_one_of_le₀ hn' (by positivity)
  · simp only [contractionMatrix_apply, h, ↓reduceIte]
    exact div_nonneg (mul_nonneg (hp i) hβ) (Nat.cast_nonneg n)

/-- `contractionMatrix p n β` is entrywise strictly positive for `2 ≤ n`, `0 < β`, and `0 < p`. -/
theorem contractionMatrix_pos {m : ℕ} {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 2 ≤ n) (hβ : 0 < β) (hp : ∀ i, 0 < p i) (i j : Fin m) :
    0 < contractionMatrix p n β i j := by
  by_cases h : i = j
  · simp only [contractionMatrix_apply, h, ↓reduceIte, sub_pos]
    have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    exact (div_lt_one (by positivity)).mpr hn'
  · simp only [contractionMatrix_apply, h, ↓reduceIte]
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact div_pos (mul_pos (hp i) hβ) hn'

private lemma isIrreducible_contractionMatrix {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 < β) (hp : ∀ i, 0 < p i) : (contractionMatrix p n β).IsIrreducible := by
  refine ⟨contractionMatrix_nonneg hn hβ.le (fun i ↦ (hp i).le), fun i j ↦ ?_⟩
  let _ : Quiver (Fin m) := (contractionMatrix p n β).toQuiver
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_cases hij : i = j
  · subst hij
    have hex : ∃ k : Fin m, k ≠ i := by
      by_cases hi0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by simp [hi0, Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
    obtain ⟨k, hki⟩ := hex
    have hik : i ≠ k := hki.symm
    have e1 : i ⟶ k := PLift.up (by
      simpa [contractionMatrix_apply, hik] using div_pos (mul_pos (hp i) hβ) hn')
    have e2 : k ⟶ i := PLift.up (by
      simpa [contractionMatrix_apply, hki] using div_pos (mul_pos (hp k) hβ) hn')
    exact ⟨Quiver.Path.cons (Quiver.Path.cons Quiver.Path.nil e1) e2, by simp⟩
  · have e : i ⟶ j := PLift.up (by
      simpa [contractionMatrix_apply, hij] using div_pos (mul_pos (hp i) hβ) hn')
    exact ⟨Quiver.Path.cons Quiver.Path.nil e, by simp⟩

end Matrices

/-! ### 2. Perron root, canonical `l¹`-normalized left eigenvector, `upsilon`, and `betaCr` -/

section PerronParameters

/-- The reciprocal critical inverse temperature `1 / β_cr`, defined as the Perron root of
`interactionMatrix p`. -/
noncomputable def invBetaCr {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  Matrix.perronRoot (interactionMatrix p)

/-- Definitional unfolding of `invBetaCr`. -/
theorem invBetaCr_def {m : ℕ} (p : Fin m → ℝ) :
    invBetaCr p = Matrix.perronRoot (interactionMatrix p) := rfl

/-- `invBetaCr p` is nonnegative for any `p`. -/
theorem invBetaCr_nonneg {m : ℕ} (p : Fin m → ℝ) : 0 ≤ invBetaCr p :=
  Matrix.perronRoot_nonneg _

/-- For a single block (`m = 1`), the interaction matrix vanishes and `invBetaCr p = 0`. -/
theorem invBetaCr_eq_zero_of_one (p : Fin 1 → ℝ) : invBetaCr p = 0 := by
  rw [invBetaCr_def]
  have hzero : interactionMatrix p = 0 := by
    ext i j
    simp [Subsingleton.elim i j]
  rw [hzero]
  exact perronRoot_eq_of_nonneg_mulVec (A := (0 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun _ _ ↦ le_rfl) (v := fun _ ↦ 1) (fun _ ↦ zero_lt_one) le_rfl (by simp)

/-- For `2 ≤ m` and strictly positive block proportions `p`, `invBetaCr p` is strictly positive. -/
theorem invBetaCr_pos {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    0 < invBetaCr p := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  exact Matrix.perronRoot_pos_of_isIrreducible (isIrreducible_interactionMatrix hm hp)

/-- The canonical `l¹`-normalized positive left Perron eigenvector of `interactionMatrix p` (and
hence of `contractionMatrix p n β`), given explicitly by
`a_i = (invBetaCr p + p i)⁻¹ / ∑ j, (invBetaCr p + p j)⁻¹`. -/
noncomputable def perronLeftVec {m : ℕ} (p : Fin m → ℝ) (i : Fin m) : ℝ :=
  (invBetaCr p + p i)⁻¹ / ∑ j : Fin m, (invBetaCr p + p j)⁻¹

/-- Definitional unfolding of `perronLeftVec`. -/
theorem perronLeftVec_def {m : ℕ} (p : Fin m → ℝ) (i : Fin m) :
    perronLeftVec p i = (invBetaCr p + p i)⁻¹ / ∑ j : Fin m, (invBetaCr p + p j)⁻¹ := rfl

private lemma invBetaCr_add_pos {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (i : Fin m) :
    0 < invBetaCr p + p i :=
  add_pos_of_nonneg_of_pos (invBetaCr_nonneg p) (hp i)

private lemma sum_inv_invBetaCr_add_pos {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) : 0 < ∑ j : Fin m, (invBetaCr p + p j)⁻¹ :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  Finset.sum_pos (fun j _ ↦ inv_pos.mpr (invBetaCr_add_pos hp j)) Finset.univ_nonempty

/-- Every entry of `perronLeftVec p` is strictly positive when `p` is strictly positive. -/
theorem perronLeftVec_pos {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (i : Fin m) :
    0 < perronLeftVec p i :=
  div_pos (inv_pos.mpr (invBetaCr_add_pos hp i)) (sum_inv_invBetaCr_add_pos (Fin.pos i) hp)

/-- The entries of `perronLeftVec p` sum to `1` for `0 < m` and strictly positive `p`. -/
theorem sum_perronLeftVec_eq_one {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    ∑ i : Fin m, perronLeftVec p i = 1 := by
  simp only [perronLeftVec_def, ← Finset.sum_div]
  exact div_self (sum_inv_invBetaCr_add_pos hm hp).ne'

/-- Auxiliary construction: for `2 ≤ m` and `p > 0`, `interactionMatrix p` has a strictly positive
left eigenvector for `invBetaCr p`, which must be proportional to `perronLeftVec p`. -/
private lemma perronLeftVec_vecMul_interactionMatrix_of_two_le {m : ℕ} (hm : 2 ≤ m)
    {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    perronLeftVec p ᵥ* interactionMatrix p = invBetaCr p • perronLeftVec p ∧
      ∑ i : Fin m, p i / (invBetaCr p + p i) = 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hM := isIrreducible_interactionMatrix hm hp
  obtain ⟨s, hs_pos, u, hu_pos, hMu⟩ := hM.transpose.exists_mulVec_eq_smul
  rw [Matrix.mulVec_transpose] at hMu
  have hs_eq : s = invBetaCr p := by
    rw [invBetaCr_def]
    exact (perronRoot_eq_of_nonneg_vecMul hM.nonneg hu_pos hs_pos.le hMu).symm
  subst hs_eq
  set S : ℝ := ∑ i : Fin m, u i * p i
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu_pos i) (hp i)) Finset.univ_nonempty
  have hrow : ∀ j : Fin m, (invBetaCr p + p j) * u j = S := fun j ↦ by
    have hj := congrFun hMu j
    simp only [Matrix.vecMul, dotProduct, interactionMatrix_apply, Pi.smul_apply,
      smul_eq_mul] at hj
    have hsplit : ∑ i : Fin m, u i * (if i = j then 0 else p i) = S - u j * p j := by
      have hite : ∀ i : Fin m, u i * (if i = j then 0 else p i) =
          u i * p i - if i = j then u i * p i else 0 := fun i ↦ by split_ifs <;> ring
      simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp [S]
    linarith
  have hu_eq : ∀ j : Fin m, u j = S * (invBetaCr p + p j)⁻¹ := fun j ↦ by
    have hpos := invBetaCr_add_pos hp j
    rw [← hrow j]
    field_simp
  have hsum_u : ∑ j : Fin m, u j = S * ∑ j : Fin m, (invBetaCr p + p j)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hu_eq j
  have hsum_u_pos : 0 < ∑ j : Fin m, u j :=
    Finset.sum_pos (fun j _ ↦ hu_pos j) Finset.univ_nonempty
  have hvec_eq : perronLeftVec p = (∑ j : Fin m, u j)⁻¹ • u := by
    ext j
    simp only [perronLeftVec_def, Pi.smul_apply, smul_eq_mul, hu_eq j, hsum_u]
    have hD : (∑ k : Fin m, (invBetaCr p + p k)⁻¹) ≠ 0 :=
      (sum_inv_invBetaCr_add_pos (by omega) hp).ne'
    have hS : S ≠ 0 := hS_pos.ne'
    field_simp
  have heig : perronLeftVec p ᵥ* interactionMatrix p = invBetaCr p • perronLeftVec p := by
    rw [hvec_eq, Matrix.smul_vecMul, hMu, smul_comm]
  have hsum_div : ∑ i : Fin m, p i / (invBetaCr p + p i) = 1 := by
    have hcalc : S = S * ∑ i : Fin m, p i / (invBetaCr p + p i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hu_eq i, div_eq_mul_inv]; ring
    exact mul_left_cancel₀ hS_pos.ne' (by linarith)
  exact ⟨heig, hsum_div⟩

/-- Characteristic equation for `invBetaCr p`: for `2 ≤ m` and `0 < p`,
`∑ i, p i / (invBetaCr p + p i) = 1`. -/
theorem sum_div_invBetaCr_add_eq_one {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) : ∑ i : Fin m, p i / (invBetaCr p + p i) = 1 :=
  (perronLeftVec_vecMul_interactionMatrix_of_two_le hm hp).2

/-- `perronLeftVec p` is a left eigenvector of `interactionMatrix p` for `invBetaCr p` whenever
`0 < m` and `0 < p`. -/
theorem perronLeftVec_vecMul_interactionMatrix {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) :
    perronLeftVec p ᵥ* interactionMatrix p = invBetaCr p • perronLeftVec p := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · have hzero : interactionMatrix p = 0 := by
      ext i j
      simp [Subsingleton.elim i j]
    rw [hzero, invBetaCr_eq_zero_of_one p, Matrix.vecMul_zero, zero_smul]
  · exact (perronLeftVec_vecMul_interactionMatrix_of_two_le hm2 hp).1

/-- Formula expressing `invBetaCr p` as `(m - 1) * ∑ i, perronLeftVec p i * p i` for `0 < m` and
strictly positive `p`. -/
theorem invBetaCr_eq_mul_sum {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    invBetaCr p = ((m : ℝ) - 1) * ∑ i : Fin m, perronLeftVec p i * p i := by
  have heig := perronLeftVec_vecMul_interactionMatrix hm hp
  have hsum := congrArg (fun v : Fin m → ℝ ↦ ∑ j : Fin m, v j) heig
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_perronLeftVec_eq_one hm hp,
    mul_one] at hsum
  rw [← hsum]
  simp only [Matrix.vecMul, dotProduct, interactionMatrix_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∑ j : Fin m, perronLeftVec p i * (if i = j then 0 else p i) =
      (perronLeftVec p i * p i) * ∑ j : Fin m, (if i = j then (0 : ℝ) else 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hcount : ∑ j : Fin m, (if i = j then (0 : ℝ) else 1) = (m : ℝ) - 1 := by
    have hsplit : ∑ j : Fin m, (1 : ℝ) =
        (∑ j : Fin m, if i = j then (1 : ℝ) else 0) +
          (∑ j : Fin m, if i = j then (0 : ℝ) else 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have hcard : ∑ _j : Fin m, (1 : ℝ) = (m : ℝ) := by simp
    have hone : ∑ j : Fin m, (if i = j then (1 : ℝ) else 0) = 1 := by simp
    linarith
  rw [hinner, hcount]
  ring

/-- Coordinate identity `(invBetaCr p + p k) * perronLeftVec p k = ∑ i, perronLeftVec p i * p i`
for any `k : Fin m` and strictly positive `p`. -/
theorem perronLeftVec_mul_add_eq_sum {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (k : Fin m) :
    (invBetaCr p + p k) * perronLeftVec p k = ∑ i : Fin m, perronLeftVec p i * p i := by
  have hk := congrFun (perronLeftVec_vecMul_interactionMatrix (Fin.pos k) hp) k
  simp only [Matrix.vecMul, dotProduct, interactionMatrix_apply, Pi.smul_apply, smul_eq_mul] at hk
  have hsplit : ∑ i : Fin m, perronLeftVec p i * (if i = k then 0 else p i) +
      perronLeftVec p k * p k = ∑ i : Fin m, perronLeftVec p i * p i := by
    have hite : ∀ i : Fin m, perronLeftVec p i * (if i = k then 0 else p i) =
        perronLeftVec p i * p i - if i = k then perronLeftVec p i * p i else 0 := fun i ↦ by
      split_ifs <;> ring
    simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  linarith

/-- The critical inverse temperature `β_cr = 1 / ((m - 1) ∑ i, a_i p_i)` for complete
multipartite graphs with `m ≥ 2` blocks of proportions `p`. -/
noncomputable def betaCr {m : ℕ} (p : Fin m → ℝ) : ℝ :=
  1 / (((m : ℝ) - 1) * ∑ i : Fin m, perronLeftVec p i * p i)

/-- Definitional unfolding of `betaCr`. -/
theorem betaCr_def {m : ℕ} (p : Fin m → ℝ) :
    betaCr p = 1 / (((m : ℝ) - 1) * ∑ i : Fin m, perronLeftVec p i * p i) := rfl

/-- For `2 ≤ m` and strictly positive `p`, `betaCr p = (invBetaCr p)⁻¹`. -/
theorem betaCr_eq_inv_invBetaCr {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    betaCr p = (invBetaCr p)⁻¹ := by
  rw [betaCr_def, ← invBetaCr_eq_mul_sum (by omega) hp, one_div]

/-- For `2 ≤ m` and strictly positive `p`, `betaCr p` is strictly positive. -/
theorem betaCr_pos {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    0 < betaCr p := by
  rw [betaCr_eq_inv_invBetaCr hm hp]
  exact inv_pos.mpr (invBetaCr_pos hm hp)

/-- For `2 ≤ m` and strictly positive `p`, `invBetaCr p = (betaCr p)⁻¹`. -/
theorem invBetaCr_eq_inv_betaCr {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    invBetaCr p = (betaCr p)⁻¹ := by
  rw [betaCr_eq_inv_invBetaCr hm hp, inv_inv]

/-- Extended-real critical inverse temperature `β_cr ∈ WithTop ℝ`, equal to `betaCr p` for
`2 ≤ m` and `⊤` for `m < 2` (in particular, `m = 1` corresponds to `β_cr = ∞`). -/
noncomputable def betaCrTop {m : ℕ} (p : Fin m → ℝ) : WithTop ℝ :=
  if 2 ≤ m then (betaCr p : WithTop ℝ) else ⊤

/-- Definitional unfolding of `betaCrTop`. -/
theorem betaCrTop_def {m : ℕ} (p : Fin m → ℝ) :
    betaCrTop p = if 2 ≤ m then (betaCr p : WithTop ℝ) else ⊤ := rfl

/-- For `2 ≤ m`, `betaCrTop p` coerces from `betaCr p`. -/
theorem betaCrTop_of_two_le {m : ℕ} (hm : 2 ≤ m) (p : Fin m → ℝ) :
    betaCrTop p = (betaCr p : WithTop ℝ) := by
  simp [betaCrTop_def, hm]

/-- For `m = 1`, `betaCrTop p = ⊤`. -/
theorem betaCrTop_of_one (p : Fin 1 → ℝ) : betaCrTop p = ⊤ := by
  simp [betaCrTop_def]

/-- The Perron eigenvalue `g_n = 1 - 1 / n + (β / n) * invBetaCr p` of `contractionMatrix p n β`.
-/
noncomputable def perronEigenvalue {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  1 - 1 / (n : ℝ) + (β / (n : ℝ)) * invBetaCr p

/-- Definitional unfolding of `perronEigenvalue`. -/
theorem perronEigenvalue_def {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (β : ℝ) :
    perronEigenvalue p n β = 1 - 1 / (n : ℝ) + (β / (n : ℝ)) * invBetaCr p := rfl

/-- The rescaled contraction rate `υ = 1 - β * invBetaCr p` (equal to `1 - β / β_cr` for `2 ≤ m`
and to `1` for `m = 1`). -/
noncomputable def upsilon {m : ℕ} (p : Fin m → ℝ) (β : ℝ) : ℝ :=
  1 - β * invBetaCr p

/-- Definitional unfolding of `upsilon`. -/
theorem upsilon_def {m : ℕ} (p : Fin m → ℝ) (β : ℝ) :
    upsilon p β = 1 - β * invBetaCr p := rfl

/-- The cutoff time `t_n = (1 / (2 * υ)) * n * log n` for Glauber dynamics on complete
multipartite graphs in the high-temperature regime. -/
noncomputable def cutoffTime {m : ℕ} (p : Fin m → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  (1 / (2 * upsilon p β)) * (n : ℝ) * Real.log (n : ℝ)

/-- Definitional unfolding of `cutoffTime`. -/
theorem cutoffTime_def {m : ℕ} (p : Fin m → ℝ) (β : ℝ) (n : ℕ) :
    cutoffTime p β n = (1 / (2 * upsilon p β)) * (n : ℝ) * Real.log (n : ℝ) := rfl

end PerronParameters

/-! ### 3. Contraction-matrix eigenvector uniqueness and `upsilon` identities -/

section UpsilonProperties

/-- `perronLeftVec p` is a left eigenvector of `contractionMatrix p n β` with eigenvalue
`perronEigenvalue p n β`, independent of `n` and `β`, for `0 < m` and strictly positive `p`. -/
theorem perronLeftVec_vecMul_contractionMatrix {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (n : ℕ) (β : ℝ) :
    perronLeftVec p ᵥ* contractionMatrix p n β = perronEigenvalue p n β • perronLeftVec p := by
  rw [contractionMatrix_eq_add_smul, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul,
    Matrix.vecMul_one, perronLeftVec_vecMul_interactionMatrix hm hp, smul_smul, ← add_smul,
    perronEigenvalue_def]

/-- Uniqueness of the `l¹`-normalized nonnegative left eigenvector of `contractionMatrix p n β`:
for `1 ≤ n`, `0 < β`, and strictly positive `p`, any nonnegative left eigenvector `v` with
`∑ i, v i = 1` equals `perronLeftVec p` (hence is independent of `n` and `β`). -/
theorem perronLeftVec_unique_of_contractionMatrix {m : ℕ} {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 < β) (hp : ∀ i, 0 < p i) {v : Fin m → ℝ} {μ : ℝ}
    (hv_nn : 0 ≤ v) (hv_sum : ∑ i : Fin m, v i = 1)
    (hv_eig : v ᵥ* contractionMatrix p n β = μ • v) :
    v = perronLeftVec p := by
  by_cases hm0 : m = 0
  · subst hm0
    simp at hv_sum
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · ext i
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hv0 : v 0 = 1 := by simpa using hv_sum
    have ha0 : perronLeftVec p 0 = 1 := by simpa using sum_perronLeftVec_eq_one hm hp
    rw [hv0, ha0]
  · have hA := (isIrreducible_contractionMatrix hm2 hn hβ hp).transpose
    have hv0 : v ≠ 0 := by
      intro h0
      simp [h0] at hv_sum
    have ha_eig : (contractionMatrix p n β)ᵀ *ᵥ perronLeftVec p =
        perronEigenvalue p n β • perronLeftVec p := by
      rw [Matrix.mulVec_transpose]
      exact perronLeftVec_vecMul_contractionMatrix hm hp n β
    have hv_eig' : (contractionMatrix p n β)ᵀ *ᵥ v = μ • v := by
      rwa [Matrix.mulVec_transpose]
    obtain ⟨c, _, rfl⟩ := hA.exists_pos_eq_smul_of_mulVec_eq_smul
      (perronLeftVec_pos hp) ha_eig hv_nn hv0 hv_eig'
    have hc : c = 1 := by
      simpa [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_perronLeftVec_eq_one hm hp]
        using hv_sum
    rw [hc, one_smul]

/-- For `0 < m`, `1 ≤ n`, `0 ≤ β`, and strictly positive `p`, the Perron root of
`contractionMatrix p n β` equals `perronEigenvalue p n β`. -/
theorem perronRoot_contractionMatrix {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hp : ∀ i, 0 < p i) :
    Matrix.perronRoot (contractionMatrix p n β) = perronEigenvalue p n β := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hge : 0 ≤ perronEigenvalue p n β := by
    rw [perronEigenvalue_def]
    have h1 : 0 ≤ 1 - 1 / (n : ℝ) := by
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact sub_nonneg.mpr (div_le_one_of_le₀ hn' (by positivity))
    have h2 : 0 ≤ (β / (n : ℝ)) * invBetaCr p :=
      mul_nonneg (div_nonneg hβ (Nat.cast_nonneg n)) (invBetaCr_nonneg p)
    linarith
  exact perronRoot_eq_of_nonneg_vecMul (contractionMatrix_nonneg hn hβ (fun i ↦ (hp i).le))
    (perronLeftVec_pos hp) hge (perronLeftVec_vecMul_contractionMatrix hm hp n β)

/-- `n * (1 - perronEigenvalue p n β) = upsilon p β` for any nonzero `n`. -/
theorem n_mul_one_sub_perronEigenvalue_eq_upsilon {m : ℕ} (p : Fin m → ℝ) {n : ℕ} (hn : n ≠ 0)
    (β : ℝ) : (n : ℝ) * (1 - perronEigenvalue p n β) = upsilon p β := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [perronEigenvalue_def, upsilon_def]
  field_simp
  ring

/-- `upsilon p β = 1 - β * (m - 1) * ∑ i, perronLeftVec p i * p i` for `0 < m` and `0 < p`. -/
theorem upsilon_eq_one_sub_mul_sum {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (β : ℝ) :
    upsilon p β = 1 - β * ((m : ℝ) - 1) * ∑ i : Fin m, perronLeftVec p i * p i := by
  rw [upsilon_def, invBetaCr_eq_mul_sum hm hp]
  ring

/-- For `2 ≤ m` and strictly positive `p`, `upsilon p β = 1 - β / betaCr p`. -/
theorem upsilon_eq_one_sub_div_betaCr {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (β : ℝ) : upsilon p β = 1 - β / betaCr p := by
  rw [upsilon_def, invBetaCr_eq_inv_betaCr hm hp, div_eq_mul_inv]

/-- For `2 ≤ m` and strictly positive `p`, the contraction rate `upsilon p β` is strictly positive
if and only if `β < betaCr p`. -/
theorem upsilon_pos_iff_lt_betaCr {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (β : ℝ) : 0 < upsilon p β ↔ β < betaCr p := by
  rw [upsilon_eq_one_sub_div_betaCr hm hp, sub_pos, div_lt_one (betaCr_pos hm hp)]

/-- For a single block (`m = 1`), `upsilon p β = 1` for every `β`. -/
theorem upsilon_eq_one_of_one (p : Fin 1 → ℝ) (β : ℝ) : upsilon p β = 1 := by
  rw [upsilon_def, invBetaCr_eq_zero_of_one p, mul_zero, sub_zero]

/-- `perronEigenvalue p n β = 1 - upsilon p β / n`. -/
theorem perronEigenvalue_eq_one_sub_upsilon_div {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (β : ℝ) :
    perronEigenvalue p n β = 1 - upsilon p β / (n : ℝ) := by
  rw [perronEigenvalue_def, upsilon_def, sub_div]
  ring

/-- `perronEigenvalue p n β` is nonnegative for `1 ≤ n` and `0 ≤ β`. -/
theorem perronEigenvalue_nonneg {m : ℕ} (p : Fin m → ℝ) {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ β) : 0 ≤ perronEigenvalue p n β := by
  rw [perronEigenvalue_def]
  have h1 : 0 ≤ 1 - 1 / (n : ℝ) := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact sub_nonneg.mpr (div_le_one_of_le₀ hn' (by positivity))
  have h2 : 0 ≤ (β / (n : ℝ)) * invBetaCr p :=
    mul_nonneg (div_nonneg hβ (Nat.cast_nonneg n)) (invBetaCr_nonneg p)
  linarith

/-- `perronEigenvalue p n β` is strictly positive for `2 ≤ n` and `0 ≤ β`. -/
theorem perronEigenvalue_pos {m : ℕ} (p : Fin m → ℝ) {n : ℕ} {β : ℝ}
    (hn : 2 ≤ n) (hβ : 0 ≤ β) : 0 < perronEigenvalue p n β := by
  rw [perronEigenvalue_def]
  have h1 : 0 < 1 - 1 / (n : ℝ) := by
    have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hn')
  have h2 : 0 ≤ (β / (n : ℝ)) * invBetaCr p :=
    mul_nonneg (div_nonneg hβ (Nat.cast_nonneg n)) (invBetaCr_nonneg p)
  linarith

/-- `perronEigenvalue p n β < 1` whenever `0 < n` and `0 < upsilon p β`. -/
theorem perronEigenvalue_lt_one {m : ℕ} {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 0 < n) (hυ : 0 < upsilon p β) : perronEigenvalue p n β < 1 := by
  rw [perronEigenvalue_eq_one_sub_upsilon_div]
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  linarith [div_pos hυ hn']

/-- For `2 ≤ m` and strictly positive `p`, `cutoffTime` takes the form
`(1 / (2 * (1 - β / betaCr p))) * n * log n`. -/
theorem cutoffTime_eq_betaCr {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i)
    (β : ℝ) (n : ℕ) :
    cutoffTime p β n = (1 / (2 * (1 - β / betaCr p))) * (n : ℝ) * Real.log (n : ℝ) := by
  rw [cutoffTime_def, upsilon_eq_one_sub_div_betaCr hm hp]

/-- For a single block (`m = 1`), `cutoffTime` reduces to `(1 / 2) * n * log n`. -/
theorem cutoffTime_eq_one (p : Fin 1 → ℝ) (β : ℝ) (n : ℕ) :
    cutoffTime p β n = (1 / 2) * (n : ℝ) * Real.log (n : ℝ) := by
  rw [cutoffTime_def, upsilon_eq_one_of_one, mul_one]

end UpsilonProperties

/-! ### 4. Monotonicity of `perronLeftVec` and Chebyshev lower bound on `betaCr` -/

section ChebyshevBound

/-- If the strictly positive block proportions `p` are monotone (`p 0 ≤ ... ≤ p (m - 1)`), then
the left Perron eigenvector `perronLeftVec p` is antitone. -/
theorem antitone_perronLeftVec {m : ℕ} {p : Fin m → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_mono : Monotone p) : Antitone (perronLeftVec p) := by
  intro i j hij
  simp only [perronLeftVec_def]
  have hS : 0 < ∑ k : Fin m, (invBetaCr p + p k)⁻¹ := sum_inv_invBetaCr_add_pos (Fin.pos i) hp_pos
  have hle : invBetaCr p + p i ≤ invBetaCr p + p j := add_le_add_right (hp_mono hij) _
  exact div_le_div_of_nonneg_right
    ((inv_le_inv₀ (invBetaCr_add_pos hp_pos j) (invBetaCr_add_pos hp_pos i)).mpr hle) hS.le

/-- Algebraic Chebyshev identity for `(perronLeftVec p, p)`:
`2 - 2 * m * ∑ i, a_i p_i = ∑ i, ∑ j, (p i - p j)^2 / (S * (r + p i) * (r + p j))`. -/
private lemma chebyshev_identity_perronLeftVec {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    2 - 2 * (m : ℝ) * ∑ i : Fin m, perronLeftVec p i * p i =
      ∑ i : Fin m, ∑ j : Fin m,
        (p i - p j) ^ 2 /
          ((∑ k : Fin m, (invBetaCr p + p k)⁻¹) * (invBetaCr p + p i) * (invBetaCr p + p j)) := by
  set a := perronLeftVec p
  set r := invBetaCr p
  set S := ∑ k : Fin m, (r + p k)⁻¹
  have hS : S ≠ 0 := (sum_inv_invBetaCr_add_pos hm hp_pos).ne'
  have hterm : ∀ i j : Fin m,
      (p i - p j) ^ 2 / (S * (r + p i) * (r + p j)) = (a j - a i) * (p i - p j) := fun i j ↦ by
    have hi : r + p i ≠ 0 := (invBetaCr_add_pos hp_pos i).ne'
    have hj : r + p j ≠ 0 := (invBetaCr_add_pos hp_pos j).ne'
    change (p i - p j) ^ 2 / (S * (r + p i) * (r + p j)) =
      ((r + p j)⁻¹ / S - (r + p i)⁻¹ / S) * (p i - p j)
    field_simp
    ring
  simp_rw [hterm]
  have hexpand : ∑ i : Fin m, ∑ j : Fin m, (a j - a i) * (p i - p j) =
      2 * (∑ i : Fin m, a i) * (∑ j : Fin m, p j) - 2 * (m : ℝ) * ∑ i : Fin m, a i * p i := by
    have h1 : ∀ i : Fin m, ∑ j : Fin m, (a j - a i) * (p i - p j) =
        (∑ j : Fin m, a j) * p i - ∑ j : Fin m, a j * p j - (m : ℝ) * (a i * p i) +
          a i * ∑ j : Fin m, p j := fun i ↦ by
      have hterm' : ∀ j : Fin m, (a j - a i) * (p i - p j) =
          a j * p i - a j * p j - a i * p i + a i * p j := fun j ↦ by ring
      simp_rw [hterm', Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexpand, sum_perronLeftVec_eq_one hm hp_pos, hp_sum]
  ring

/-- Chebyshev upper bound: for `0 < m` and strictly positive probabilities `p` summing to `1`,
`∑ i, perronLeftVec p i * p i ≤ 1 / m`. -/
theorem sum_perronLeftVec_mul_le_inv_card {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    ∑ i : Fin m, perronLeftVec p i * p i ≤ 1 / (m : ℝ) := by
  have hS : 0 < ∑ k : Fin m, (invBetaCr p + p k)⁻¹ := sum_inv_invBetaCr_add_pos hm hp_pos
  have hnn : 0 ≤ 2 - 2 * (m : ℝ) * ∑ i : Fin m, perronLeftVec p i * p i := by
    rw [chebyshev_identity_perronLeftVec hm hp_pos hp_sum]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    exact div_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg hS.le (invBetaCr_add_pos hp_pos i).le)
        (invBetaCr_add_pos hp_pos j).le)
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [le_div_iff₀ hm']
  linarith

/-- Equality in `sum_perronLeftVec_mul_le_inv_card` holds if and only if all block proportions `p i`
are equal. -/
theorem sum_perronLeftVec_mul_eq_inv_card_iff {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    ∑ i : Fin m, perronLeftVec p i * p i = 1 / (m : ℝ) ↔ ∀ i j : Fin m, p i = p j := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hS : 0 < ∑ k : Fin m, (invBetaCr p + p k)⁻¹ := sum_inv_invBetaCr_add_pos hm hp_pos
  have heq0 : ∑ i : Fin m, perronLeftVec p i * p i = 1 / (m : ℝ) ↔
      2 - 2 * (m : ℝ) * ∑ i : Fin m, perronLeftVec p i * p i = 0 := by
    constructor
    · intro h
      rw [h]
      field_simp
      ring
    · intro h
      rw [eq_div_iff hm'.ne']
      linarith
  rw [heq0, chebyshev_identity_perronLeftVec hm hp_pos hp_sum]
  have hnn_term : ∀ i j : Fin m, 0 ≤ (p i - p j) ^ 2 /
      ((∑ k : Fin m, (invBetaCr p + p k)⁻¹) * (invBetaCr p + p i) * (invBetaCr p + p j)) :=
    fun i j ↦ div_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg hS.le (invBetaCr_add_pos hp_pos i).le)
        (invBetaCr_add_pos hp_pos j).le)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn_term i j)]
  constructor
  · intro h i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hnn_term i k)] at hi
    have hij := hi j (Finset.mem_univ j)
    have hden : ((∑ k : Fin m, (invBetaCr p + p k)⁻¹) *
        (invBetaCr p + p i) * (invBetaCr p + p j)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hS.ne' (invBetaCr_add_pos hp_pos i).ne')
        (invBetaCr_add_pos hp_pos j).ne'
    have hsq : (p i - p j) ^ 2 = 0 := (div_eq_zero_iff.mp hij).resolve_right hden
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h i _
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [h i j]

/-- Universal lower bound `m / (m - 1) ≤ betaCr p` for `2 ≤ m` and strictly positive probabilities
`p` summing to `1`. -/
theorem div_sub_one_le_betaCr {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) :
    (m : ℝ) / ((m : ℝ) - 1) ≤ betaCr p := by
  have hm0 : 0 < m := by omega
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsum_pos : 0 < ∑ i : Fin m, perronLeftVec p i * p i :=
    have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
    Finset.sum_pos (fun i _ ↦ mul_pos (perronLeftVec_pos hp_pos i) (hp_pos i)) Finset.univ_nonempty
  have hsum_le := sum_perronLeftVec_mul_le_inv_card hm0 hp_pos hp_sum
  rw [betaCr_def, div_le_div_iff₀ hm1 (mul_pos hm1 hsum_pos)]
  have hmul : (m : ℝ) * ∑ i : Fin m, perronLeftVec p i * p i ≤ 1 := by
    rwa [le_div_iff₀ hm', mul_comm] at hsum_le
  nlinarith

end ChebyshevBound

/-! ### 5. Symmetric similarity and power-contraction bounds -/

section SymmetricContraction

/-- The symmetric matrix `C = D⁻¹ A D` similar to `contractionMatrix p n β` via
`D = diag(√p_1, ..., √p_m)`, with diagonal entries `1 - 1 / n` and off-diagonal entries
`√(p i * p j) * β / n`. -/
noncomputable def symContractionMatrix {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (β : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 - 1 / (n : ℝ) else Real.sqrt (p i * p j) * β / (n : ℝ)

/-- Definitional unfolding of `symContractionMatrix`. -/
theorem symContractionMatrix_def {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (β : ℝ) :
    symContractionMatrix p n β =
      Matrix.of fun i j ↦
        if i = j then 1 - 1 / (n : ℝ) else Real.sqrt (p i * p j) * β / (n : ℝ) := rfl

@[simp, grind =]
theorem symContractionMatrix_apply {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (β : ℝ) (i j : Fin m) :
    symContractionMatrix p n β i j =
      if i = j then 1 - 1 / (n : ℝ) else Real.sqrt (p i * p j) * β / (n : ℝ) := rfl

/-- `symContractionMatrix p n β` is real symmetric (Hermitian). -/
theorem isHermitian_symContractionMatrix {m : ℕ} (p : Fin m → ℝ) (n : ℕ) (β : ℝ) :
    (symContractionMatrix p n β).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, symContractionMatrix_apply]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', mul_comm]

/-- Diagonal similarity `C = D⁻¹ A D` with `D = diag(√p_1, ..., √p_m)` for strictly positive `p`.
-/
theorem symContractionMatrix_eq_diagonal_mul_contractionMatrix {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (n : ℕ) (β : ℝ) :
    symContractionMatrix p n β =
      Matrix.diagonal (fun i ↦ (Real.sqrt (p i))⁻¹) * contractionMatrix p n β *
        Matrix.diagonal (fun i ↦ Real.sqrt (p i)) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, symContractionMatrix_apply,
    contractionMatrix_apply]
  have hsi : Real.sqrt (p i) ≠ 0 := (Real.sqrt_pos.mpr (hp i)).ne'
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte]
    field_simp
  · simp only [h, ↓reduceIte, Real.sqrt_mul (hp i).le]
    have hsq : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (hp i).le
    field_simp
    rw [hsq]
    ring

/-- Power conjugation `A ^ t = D * C ^ t * D⁻¹` for strictly positive `p`. -/
theorem pow_contractionMatrix_eq_diagonal_mul_pow_symContractionMatrix {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (n : ℕ) (β : ℝ) (t : ℕ) :
    contractionMatrix p n β ^ t =
      Matrix.diagonal (fun i ↦ Real.sqrt (p i)) * symContractionMatrix p n β ^ t *
        Matrix.diagonal (fun i ↦ (Real.sqrt (p i))⁻¹) := by
  have hdiag1 : Matrix.diagonal (fun i ↦ Real.sqrt (p i)) *
      Matrix.diagonal (fun i ↦ (Real.sqrt (p i))⁻¹) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hp i)).ne'
    · rfl
  have hdiag2 : Matrix.diagonal (fun i ↦ (Real.sqrt (p i))⁻¹) *
      Matrix.diagonal (fun i ↦ Real.sqrt (p i)) = (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hp i)).ne'
    · rfl
  have hbase : contractionMatrix p n β =
      Matrix.diagonal (fun i ↦ Real.sqrt (p i)) * symContractionMatrix p n β *
        Matrix.diagonal (fun i ↦ (Real.sqrt (p i))⁻¹) := by
    rw [symContractionMatrix_eq_diagonal_mul_contractionMatrix hp n β]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ Real.sqrt (p i))), hdiag1, Matrix.one_mul,
      Matrix.mul_one]
  induction t with
  | zero =>
    simp [hdiag1]
  | succ t ih =>
    rw [pow_succ, ih, hbase]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal (fun i ↦ (Real.sqrt (p i))⁻¹)), hdiag2,
      Matrix.one_mul, ← Matrix.mul_assoc (symContractionMatrix p n β ^ t), ← pow_succ]

private lemma symContractionMatrix_nonneg {m : ℕ} {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (i j : Fin m) : 0 ≤ symContractionMatrix p n β i j := by
  by_cases h : i = j
  · simp only [symContractionMatrix_apply, h, ↓reduceIte, sub_nonneg]
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_le_one_of_le₀ hn' (by positivity)
  · simp only [symContractionMatrix_apply, h, ↓reduceIte]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hβ) (Nat.cast_nonneg n)

private lemma symContractionMatrix_mulVec_sqrt_perronLeftVec {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) (n : ℕ) (β : ℝ) :
    symContractionMatrix p n β *ᵥ (fun i ↦ perronLeftVec p i * Real.sqrt (p i)) =
      perronEigenvalue p n β • (fun i ↦ perronLeftVec p i * Real.sqrt (p i)) := by
  ext i
  have ha := congrFun (perronLeftVec_vecMul_contractionMatrix hm hp n β) i
  simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at ha ⊢
  have hsum : ∑ j : Fin m, symContractionMatrix p n β i j * (perronLeftVec p j * Real.sqrt (p j)) =
      Real.sqrt (p i) * ∑ j : Fin m, perronLeftVec p j * contractionMatrix p n β j i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [symContractionMatrix_apply, contractionMatrix_apply, ↓reduceIte]
      ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [symContractionMatrix_apply, contractionMatrix_apply, hij, hji, ↓reduceIte,
        Real.sqrt_mul (hp i).le]
      have hsq : Real.sqrt (p j) * Real.sqrt (p j) = p j := Real.mul_self_sqrt (hp j).le
      calc Real.sqrt (p i) * Real.sqrt (p j) * β / (n : ℝ) *
            (perronLeftVec p j * Real.sqrt (p j))
          = Real.sqrt (p i) * (perronLeftVec p j * ((Real.sqrt (p j) * Real.sqrt (p j)) * β /
              (n : ℝ))) := by ring
        _ = Real.sqrt (p i) * (perronLeftVec p j * (p j * β / (n : ℝ))) := by rw [hsq]
  rw [hsum, ha]
  ring

/-- For `0 < m`, `1 ≤ n`, `0 ≤ β`, and strictly positive `p`, the Perron root of
`symContractionMatrix p n β` equals `perronEigenvalue p n β`. -/
theorem perronRoot_symContractionMatrix {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hp : ∀ i, 0 < p i) :
    Matrix.perronRoot (symContractionMatrix p n β) = perronEigenvalue p n β := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact perronRoot_eq_of_nonneg_mulVec (symContractionMatrix_nonneg hn hβ)
    (fun i ↦ mul_pos (perronLeftVec_pos hp i) (Real.sqrt_pos.mpr (hp i)))
    (perronEigenvalue_nonneg p hn hβ)
    (symContractionMatrix_mulVec_sqrt_perronLeftVec hm hp n β)

private lemma dotProduct_pow_symContractionMatrix_mulVec_le {m : ℕ} (hm : 0 < m)
    {p : Fin m → ℝ} {n : ℕ} {β : ℝ} (hn : 1 ≤ n) (hβ : 0 ≤ β) (hp : ∀ i, 0 < p i)
    (t : ℕ) (x : Fin m → ℝ) :
    (symContractionMatrix p n β ^ t *ᵥ x) ⬝ᵥ (symContractionMatrix p n β ^ t *ᵥ x) ≤
      perronEigenvalue p n β ^ (2 * t) * (x ⬝ᵥ x) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set C := symContractionMatrix p n β
  have hCherm : C.IsHermitian := isHermitian_symContractionMatrix p n β
  have hCpow_herm : ∀ k : ℕ, (C ^ k).IsHermitian := fun k ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, hCherm.eq]
  have hCpow_symm : (C ^ t)ᵀ = C ^ t := by
    have h := (hCpow_herm t).eq
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdot : (C ^ t *ᵥ x) ⬝ᵥ (C ^ t *ᵥ x) = x ⬝ᵥ (C ^ (2 * t) *ᵥ x) := by
    calc (C ^ t *ᵥ x) ⬝ᵥ (C ^ t *ᵥ x)
        = (x ᵥ* (C ^ t)ᵀ) ⬝ᵥ (C ^ t *ᵥ x) := by
          rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = (x ᵥ* C ^ t) ⬝ᵥ (C ^ t *ᵥ x) := by rw [hCpow_symm]
      _ = x ⬝ᵥ (C ^ t *ᵥ (C ^ t *ᵥ x)) := (Matrix.dotProduct_mulVec x (C ^ t) (C ^ t *ᵥ x)).symm
      _ = x ⬝ᵥ ((C ^ t * C ^ t) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (C ^ (2 * t) *ᵥ x) := by rw [← pow_add, ← two_mul]
  have hroot : Matrix.perronRoot (C ^ (2 * t)) = perronEigenvalue p n β ^ (2 * t) := by
    refine perronRoot_eq_of_nonneg_mulVec
      (Matrix.pow_apply_nonneg (symContractionMatrix_nonneg hn hβ) (2 * t))
      (fun i ↦ mul_pos (perronLeftVec_pos hp i) (Real.sqrt_pos.mpr (hp i)))
      (pow_nonneg (perronEigenvalue_nonneg p hn hβ) (2 * t))
      (pow_mulVec_eq_pow_smul (symContractionMatrix_mulVec_sqrt_perronLeftVec hm hp n β) (2 * t))
  rw [hdot, ← hroot]
  exact (hCpow_herm (2 * t)).dotProduct_mulVec_le_perronRoot_mul_dotProduct x

private lemma pow_contractionMatrix_mulVec_apply_eq {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ i, 0 < p i) (n : ℕ) (β : ℝ) (t : ℕ) (s : Fin m → ℝ) (j : Fin m) :
    (contractionMatrix p n β ^ t *ᵥ s) j =
      Real.sqrt (p j) * (symContractionMatrix p n β ^ t *ᵥ (fun i ↦ s i / Real.sqrt (p i))) j := by
  rw [pow_contractionMatrix_eq_diagonal_mul_pow_symContractionMatrix hp n β t,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  have hdiag : Matrix.diagonal (fun i ↦ (Real.sqrt (p i))⁻¹) *ᵥ s =
      fun i ↦ s i / Real.sqrt (p i) := by
    ext i
    simp [Matrix.mulVec_diagonal, div_eq_inv_mul]
  rw [hdiag]

/-- Coordinatewise `L^2`-weighted bound for `|(A ^ t *ᵥ s) j|` for any vector `s`, `1 ≤ n`,
`0 ≤ β`, and strictly positive `p`. -/
theorem abs_pow_contractionMatrix_mulVec_apply_le {m : ℕ} {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hp : ∀ i, 0 < p i) (t : ℕ) (s : Fin m → ℝ) (j : Fin m) :
    |(contractionMatrix p n β ^ t *ᵥ s) j| ≤
      Real.sqrt (p j) * perronEigenvalue p n β ^ t *
        Real.sqrt (∑ i : Fin m, s i ^ 2 / p i) := by
  set x : Fin m → ℝ := fun i ↦ s i / Real.sqrt (p i)
  set y : Fin m → ℝ := symContractionMatrix p n β ^ t *ᵥ x
  have hdot_x : x ⬝ᵥ x = ∑ i : Fin m, s i ^ 2 / p i := by
    simp only [dotProduct, x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sq, div_pow, Real.sq_sqrt (hp i).le]
  have hy_sq : y j ^ 2 ≤ perronEigenvalue p n β ^ (2 * t) * (x ⬝ᵥ x) := by
    calc y j ^ 2 = y j * y j := sq (y j)
      _ ≤ ∑ k : Fin m, y k * y k :=
          Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (y k)) (Finset.mem_univ j)
      _ = y ⬝ᵥ y := rfl
      _ ≤ perronEigenvalue p n β ^ (2 * t) * (x ⬝ᵥ x) :=
          dotProduct_pow_symContractionMatrix_mulVec_le (Fin.pos j) hn hβ hp t x
  have hy_abs : |y j| ≤ perronEigenvalue p n β ^ t * Real.sqrt (x ⬝ᵥ x) := by
    have h1 : |y j| = Real.sqrt (y j ^ 2) := (Real.sqrt_sq_eq_abs (y j)).symm
    have hg_nn : 0 ≤ perronEigenvalue p n β ^ t := pow_nonneg (perronEigenvalue_nonneg p hn hβ) t
    have hpow : perronEigenvalue p n β ^ (2 * t) = (perronEigenvalue p n β ^ t) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [h1]
    calc Real.sqrt (y j ^ 2)
        ≤ Real.sqrt (perronEigenvalue p n β ^ (2 * t) * (x ⬝ᵥ x)) := Real.sqrt_le_sqrt hy_sq
      _ = Real.sqrt ((perronEigenvalue p n β ^ t) ^ 2) * Real.sqrt (x ⬝ᵥ x) := by
          rw [hpow, Real.sqrt_mul (sq_nonneg _)]
      _ = perronEigenvalue p n β ^ t * Real.sqrt (x ⬝ᵥ x) := by rw [Real.sqrt_sq hg_nn]
  rw [pow_contractionMatrix_mulVec_apply_eq hp n β t s j, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hdot_x ▸ hy_abs) (Real.sqrt_nonneg _)

/-- Coordinatewise `L^2`-weighted upper bound for `(A ^ t *ᵥ s) j` for any vector `s`, `1 ≤ n`,
`0 ≤ β`, and strictly positive `p`. -/
theorem pow_contractionMatrix_mulVec_apply_le {m : ℕ} {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hp : ∀ i, 0 < p i) (t : ℕ) (s : Fin m → ℝ) (j : Fin m) :
    (contractionMatrix p n β ^ t *ᵥ s) j ≤
      Real.sqrt (p j) * perronEigenvalue p n β ^ t *
        Real.sqrt (∑ i : Fin m, s i ^ 2 / p i) :=
  (le_abs_self _).trans (abs_pow_contractionMatrix_mulVec_apply_le hn hβ hp t s j)

/-- `l¹`-norm bound `∑ j, |(A ^ t *ᵥ s) j| ≤ g ^ t * √(∑ i, s i ^ 2 / p i)` for any vector `s`,
`1 ≤ n`, `0 ≤ β`, and strictly positive probabilities `p` summing to `1`. -/
theorem sum_abs_pow_contractionMatrix_mulVec_le {m : ℕ} {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (t : ℕ) (s : Fin m → ℝ) :
    ∑ j : Fin m, |(contractionMatrix p n β ^ t *ᵥ s) j| ≤
      perronEigenvalue p n β ^ t * Real.sqrt (∑ i : Fin m, s i ^ 2 / p i) := by
  have hm : 0 < m := by
    by_contra hm0
    have hm' : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm'
    simp at hp_sum
  set x : Fin m → ℝ := fun i ↦ s i / Real.sqrt (p i)
  set y : Fin m → ℝ := symContractionMatrix p n β ^ t *ᵥ x
  have hdot_x : x ⬝ᵥ x = ∑ i : Fin m, s i ^ 2 / p i := by
    simp only [dotProduct, x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sq, div_pow, Real.sq_sqrt (hp i).le]
  have hrew : ∑ j : Fin m, |(contractionMatrix p n β ^ t *ᵥ s) j| =
      ∑ j : Fin m, Real.sqrt (p j) * |y j| := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_contractionMatrix_mulVec_apply_eq hp n β t s j, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  have hcs : ∑ j : Fin m, Real.sqrt (p j) * |y j| ≤
      Real.sqrt (∑ j : Fin m, Real.sqrt (p j) ^ 2) * Real.sqrt (∑ j : Fin m, |y j| ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j ↦ Real.sqrt (p j)) (fun j ↦ |y j|)
  have hp_sq : ∑ j : Fin m, Real.sqrt (p j) ^ 2 = 1 := by
    calc ∑ j : Fin m, Real.sqrt (p j) ^ 2 = ∑ j : Fin m, p j :=
          Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hp j).le
      _ = 1 := hp_sum
  have hy_sq : ∑ j : Fin m, |y j| ^ 2 = y ⬝ᵥ y := by
    simp only [dotProduct, sq_abs]
    exact Finset.sum_congr rfl fun j _ ↦ sq (y j)
  have hg_nn : 0 ≤ perronEigenvalue p n β ^ t := pow_nonneg (perronEigenvalue_nonneg p hn hβ) t
  have hpow : perronEigenvalue p n β ^ (2 * t) = (perronEigenvalue p n β ^ t) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [hrew]
  calc ∑ j : Fin m, Real.sqrt (p j) * |y j|
      ≤ Real.sqrt (∑ j : Fin m, Real.sqrt (p j) ^ 2) * Real.sqrt (∑ j : Fin m, |y j| ^ 2) := hcs
    _ = Real.sqrt (y ⬝ᵥ y) := by rw [hp_sq, Real.sqrt_one, one_mul, hy_sq]
    _ ≤ Real.sqrt (perronEigenvalue p n β ^ (2 * t) * (x ⬝ᵥ x)) :=
        Real.sqrt_le_sqrt (dotProduct_pow_symContractionMatrix_mulVec_le hm hn hβ hp t x)
    _ = Real.sqrt ((perronEigenvalue p n β ^ t) ^ 2) * Real.sqrt (x ⬝ᵥ x) := by
        rw [hpow, Real.sqrt_mul (sq_nonneg _)]
    _ = perronEigenvalue p n β ^ t * Real.sqrt (∑ i : Fin m, s i ^ 2 / p i) := by
        rw [Real.sqrt_sq hg_nn, hdot_x]

/-- Sum bound `∑ j, (A ^ t *ᵥ s) j ≤ g ^ t * √(∑ i, s i ^ 2 / p i)` for any vector `s`, `1 ≤ n`,
`0 ≤ β`, and strictly positive probabilities `p` summing to `1`. -/
theorem sum_pow_contractionMatrix_mulVec_le {m : ℕ} {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (t : ℕ) (s : Fin m → ℝ) :
    ∑ j : Fin m, (contractionMatrix p n β ^ t *ᵥ s) j ≤
      perronEigenvalue p n β ^ t * Real.sqrt (∑ i : Fin m, s i ^ 2 / p i) :=
  (Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans
    (sum_abs_pow_contractionMatrix_mulVec_le hn hβ hp hp_sum t s)

/-- Specialization of `sum_pow_contractionMatrix_mulVec_le` to `s = p`:
`∑ j, (A ^ t *ᵥ p) j ≤ g ^ t` for `1 ≤ n`, `0 ≤ β`, and strictly positive probabilities `p`
summing to `1`. -/
theorem sum_pow_contractionMatrix_mulVec_prop_le {m : ℕ} {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1) (t : ℕ) :
    ∑ j : Fin m, (contractionMatrix p n β ^ t *ᵥ p) j ≤ perronEigenvalue p n β ^ t := by
  have hsum : ∑ i : Fin m, p i ^ 2 / p i = 1 := by
    calc ∑ i : Fin m, p i ^ 2 / p i = ∑ i : Fin m, p i :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hi : p i ≠ 0 := (hp i).ne'
            field_simp
      _ = 1 := hp_sum
  simpa [hsum] using sum_pow_contractionMatrix_mulVec_le hn hβ hp hp_sum t p

/-- Specialization of `pow_contractionMatrix_mulVec_apply_le` to `s = p`:
`(A ^ t *ᵥ p) j ≤ √(p j) * g ^ t` for `1 ≤ n`, `0 ≤ β`, and strictly positive probabilities `p`
summing to `1`. -/
theorem pow_contractionMatrix_mulVec_prop_apply_le {m : ℕ} {p : Fin m → ℝ} {n : ℕ} {β : ℝ}
    (hn : 1 ≤ n) (hβ : 0 ≤ β) (hp : ∀ i, 0 < p i) (hp_sum : ∑ i : Fin m, p i = 1)
    (t : ℕ) (j : Fin m) :
    (contractionMatrix p n β ^ t *ᵥ p) j ≤ Real.sqrt (p j) * perronEigenvalue p n β ^ t := by
  have hsum : ∑ i : Fin m, p i ^ 2 / p i = 1 := by
    calc ∑ i : Fin m, p i ^ 2 / p i = ∑ i : Fin m, p i :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hi : p i ≠ 0 := (hp i).ne'
            field_simp
      _ = 1 := hp_sum
  simpa [hsum] using pow_contractionMatrix_mulVec_apply_le hn hβ hp t p j

end SymmetricContraction

/-! ### 6. Quadratic characterization of `betaCr` for slow mixing -/

section SlowMixing

private lemma quad_denom_eq_invBetaCr_mul {m : ℕ} {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    (∑ i : Fin m, perronLeftVec p i * p i) ^ 2 -
        ∑ i : Fin m, perronLeftVec p i ^ 2 * p i ^ 2 =
      invBetaCr p * ∑ i : Fin m, perronLeftVec p i ^ 2 * p i := by
  set a := perronLeftVec p
  set S := ∑ i : Fin m, a i * p i
  have hsum : ∑ k : Fin m, (invBetaCr p + p k) * a k * (a k * p k) =
      ∑ k : Fin m, S * (a k * p k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [perronLeftVec_mul_add_eq_sum hp k]
  have hLHS : ∑ k : Fin m, (invBetaCr p + p k) * a k * (a k * p k) =
      invBetaCr p * ∑ k : Fin m, a k ^ 2 * p k + ∑ k : Fin m, a k ^ 2 * p k ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hRHS : ∑ k : Fin m, S * (a k * p k) = S ^ 2 := by
    rw [← Finset.mul_sum, sq]
  linarith

/-- For `2 ≤ m` and strictly positive `p`, the quadratic denominator
`(∑ i, a_i p_i)^2 - ∑ i, a_i^2 p_i^2` is strictly positive. -/
theorem quad_denom_pos {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    0 < (∑ i : Fin m, perronLeftVec p i * p i) ^ 2 -
      ∑ i : Fin m, perronLeftVec p i ^ 2 * p i ^ 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  rw [quad_denom_eq_invBetaCr_mul hp]
  exact mul_pos (invBetaCr_pos hm hp)
    (Finset.sum_pos (fun i _ ↦ mul_pos (sq_pos_of_pos (perronLeftVec_pos hp i)) (hp i))
      Finset.univ_nonempty)

/-- Quadratic characterization of the critical inverse temperature: for `2 ≤ m` and strictly
positive `p`, `betaCr p = (∑ i, a_i^2 p_i) / ((∑ i, a_i p_i)^2 - ∑ i, a_i^2 p_i^2)`. -/
theorem betaCr_eq_quad_ratio {m : ℕ} (hm : 2 ≤ m) {p : Fin m → ℝ} (hp : ∀ i, 0 < p i) :
    betaCr p = (∑ i : Fin m, perronLeftVec p i ^ 2 * p i) /
      ((∑ i : Fin m, perronLeftVec p i * p i) ^ 2 -
        ∑ i : Fin m, perronLeftVec p i ^ 2 * p i ^ 2) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hnum_pos : 0 < ∑ i : Fin m, perronLeftVec p i ^ 2 * p i :=
    Finset.sum_pos (fun i _ ↦ mul_pos (sq_pos_of_pos (perronLeftVec_pos hp i)) (hp i))
      Finset.univ_nonempty
  have hinv_pos : 0 < invBetaCr p := invBetaCr_pos hm hp
  rw [quad_denom_eq_invBetaCr_mul hp, betaCr_eq_inv_invBetaCr hm hp]
  have h1 : invBetaCr p ≠ 0 := hinv_pos.ne'
  have h2 : (∑ i : Fin m, perronLeftVec p i ^ 2 * p i) ≠ 0 := hnum_pos.ne'
  field_simp

end SlowMixing

end Papers.arxiv_2102_05279
