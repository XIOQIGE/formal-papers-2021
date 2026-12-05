/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha E. Kilmer, Arvind K. Saibaba,
   "Structured Matrix Approximations via Tensor Decompositions", arXiv:2105.01170v1,
   https://arxiv.org/abs/2105.01170. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01170.Multilevel

/-!
# Scalar-Block Multilevel Specializations and Witnesses

Formalizes Section 7.5 (`\label{sec:multilevel}`, `bHank2.tex` lines 1098–1134) of Kilmer and
Saibaba, *Structured Matrix Approximations via Tensor Decompositions* (`arXiv:2105.01170v1`),
inside `namespace Papers.arxiv_2105_01170`.

## Main declarations

* Scalar-block specializations (BTTB and 3D weighted PSF):
  `multiTensorToMat_multiTuckerEval_scalar`, `bandedToeplitzCount`,
  `bandedToeplitzPattern`, `isFrobOrthonormal_bandedToeplitzPattern`,
  `isToeplitz_bandedToeplitzPattern`, `isBanded_bandedToeplitzPattern`, `weightedPSF3D`,
  `blurringMat3D`, `multiMatToTensor_blurringMat3D`, `blurringMat3D_apply_of_abs_le`,
  `blurringMat3D_apply_of_lt`, `blurringMat3D_diag`, `frobenius_norm_blurringMat3D_sub`,
  `psf3DMiddleFactors`, `multiTuckerMiddleBlock_psf3D`, `blurringMat3D_tucker_expansion`,
  `bttbPattern`, `bttbMiddleFactors`, `frobenius_norm_sub_bttb`, `bttb_tucker_expansion`.
* Witnesses and formalization-notes counterexamples: `multilevel_fin_two_witness`,
  `exists_frobenius_norm_sub_multiTensorToMat_ne_of_not_mem_span`,
  `unweighted_multiMatToTensor_erratum_witness`, `symmPentadiagToeplitz_four_erratum_witness`.

## Source correspondence

* Section 7.5 (lines 1098–1133): `multiTensorToMat_multiTuckerEval_scalar`, `bttbPattern`,
  `frobenius_norm_sub_bttb`, and `bttb_tucker_expansion` (BTTB Kamm–Nagy case, line 1101);
  `bandedToeplitzPattern`, `weightedPSF3D` (line 1122), `blurringMat3D`,
  `blurringMat3D_apply_of_abs_le`, `blurringMat3D_apply_of_lt`, `blurringMat3D_diag`,
  `frobenius_norm_blurringMat3D_sub` (lines 1122–1123), `multiTuckerMiddleBlock_psf3D` (line 1125),
  and `blurringMat3D_tucker_expansion` (lines 1128–1131, Nagy–Kilmer 3D blurring operator).

## Formalization notes

1. **Section 7.2 (`bHank2.tex` lines 1044–1045)**: The square-root repetition weight
   `%\left( \prod_{k=1}^{L}\eta_{i_k} \right)^{1/2}` is commented out in the displayed formula
   `X_{:, i_1, \dots, i_L, :} = \mathrm{twist}(A^{(i_1, \dots, i_L)})`, leaving the slices
   unweighted even though line 1033 and line 1122 include the square-root weights. Whenever any
   repetition count $\eta_{i_t} > 1$, the unweighted formula violates
   $\mathcal{M}_{\mathcal{E}}[\mathcal{T}_{\mathcal{E}}[A]] = A$ (line 1056); proved by the
   counterexample `unweighted_multiMatToTensor_erratum_witness` and repaired in `multiMatToTensor`
   via `multiLateralSlice_multiMatToTensor_multiStructWeighted`.
2. **Example 7.1 (`bHank2.tex` line 1038)**: For the $4 \times 4$ symmetric block-pentadiagonal
   Toeplitz level-1 pattern ($p_1 = 3$, diagonals $|j - i| \in \{0, 1, 2\}$), the text states
   $\eta^{(1)}_1 = 4, \eta^{(1)}_2 = 3, \eta^{(1)}_3 = 2$, counting only one side of each
   symmetric off-diagonal pair instead of both. The true cardinalities are $4, 6, 4$, and
   normalizing the $|j - i| = 1$ indicator by $1/\sqrt{3}$ gives squared Frobenius norm $2 \ne 1$,
   destroying Frobenius orthonormality; proved in `symmPentadiagToeplitz_four_erratum_witness`.
3. **Section 7.5 (`bHank2.tex` line 1120)**: Switches notation from the odd image dimension $K$
   (lines 1109–1113, with bandwidth $b = (K - 1)/2$ so $K = 2b + 1$ nonzero diagonals per level)
   to $N$ ($p_1 = p_2 = p_3 = N$, tensor shape $1 \times N \times N \times N \times 1$) without
   redefining $N$ (used on line 967 for total matrix column size $N = n \prod_k q_k$). We use
   $K = 2b + 1$ consistently in `weightedPSF3D` and `blurringMat3D`.
-/

@[expose] public section

namespace Papers.arxiv_2105_01170

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 4. Scalar-block specializations: banded Toeplitz patterns, 3D weighted PSF, and BTTB -/

section Specializations

/-- Scalar-block (`m = n = k_x = k_z = 1`, `X_f = Z_f = 1`) specialization of the multilevel
Kronecker-sum Tucker expansion: each summand scales the `L`-mode Kronecker product by the scalar
core entry `multiLateralSlice G j 0 0`. -/
theorem multiTensorToMat_multiTuckerEval_scalar {L : ℕ} {ℓ q p k : Fin L → ℕ} {R : Type*}
    [CommSemiring R] (E : (t : Fin L) → Fin (p t) → Matrix (Fin (ℓ t)) (Fin (q t)) R)
    (G : ((d : Fin (L + 2)) → Fin (multiSliceDims 1 k 1 d)) → R)
    (Y_f : (t : Fin L) → Matrix (Fin (p t)) (Fin (k t)) R) :
    multiTensorToMat E
        (multiTuckerEval G (1 : Matrix (Fin 1) (Fin 1) R) Y_f
          (1 : Matrix (Fin 1) (Fin 1) R)) =
      ∑ j : (t : Fin L) → Fin (k t),
        (multiLateralSlice G j 0 0) •
          (modeKronOp (fun t : Fin L ↦ patternScalarSum (E t) (fun i ↦ Y_f t i (j t))) ⊗ₖ
            (1 : Matrix (Fin 1) (Fin 1) R)) := by
  rw [multiTensorToMat_multiTuckerEval]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext ⟨i, u⟩ ⟨c, v⟩
  fin_cases u; fin_cases v
  rw [kronecker_apply, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_apply, kronecker_apply, smul_eq_mul, Fin.zero_eta, Matrix.one_apply_eq,
    mul_one, mul_comm]

section BandedToeplitz

/-- Number of entries `K - |(i : ℤ) - b|` on diagonal `(i : ℤ) - b` of a `K × K` matrix. -/
def bandedToeplitzCount (K b : ℕ) (i : Fin (2 * b + 1)) : ℕ :=
  K - ((i.1 : ℤ) - (b : ℤ)).natAbs

/-- Definitional expansion of `bandedToeplitzCount`. -/
theorem bandedToeplitzCount_def (K b : ℕ) (i : Fin (2 * b + 1)) :
    bandedToeplitzCount K b i = K - ((i.1 : ℤ) - (b : ℤ)).natAbs := rfl

/-- For `b < K`, every diagonal in `Fin (2 * b + 1)` has strictly positive entry count
`0 < bandedToeplitzCount K b i`. -/
theorem bandedToeplitzCount_pos {K b : ℕ} (hb : b < K) (i : Fin (2 * b + 1)) :
    0 < bandedToeplitzCount K b i := by
  rw [bandedToeplitzCount_def]; have := i.2; omega

/-- Frobenius-orthonormal banded Toeplitz pattern family of size `K × K` and symmetric bandwidth
`b < K`: the `i`-th pattern matrix is supported on diagonal `(c : ℤ) - (r : ℤ) = (i : ℤ) - b`
with uniform nonzero value `(√(K - |(i : ℤ) - b|))⁻¹`. -/
noncomputable def bandedToeplitzPattern (K b : ℕ) (hb : b < K) (i : Fin (2 * b + 1)) :
    Matrix (Fin K) (Fin K) ℝ :=
  toeplitzPattern K <|
    if i.1 = b then ⟨0, by omega⟩
    else if i.1 < b then ⟨b - i.1, by omega⟩
    else ⟨K - 1 + (i.1 - b), by omega⟩

/-- Definitional expansion of `bandedToeplitzPattern`. -/
theorem bandedToeplitzPattern_def (K b : ℕ) (hb : b < K) (i : Fin (2 * b + 1)) :
    bandedToeplitzPattern K b hb i =
      toeplitzPattern K
        (if i.1 = b then ⟨0, by omega⟩
        else if i.1 < b then ⟨b - i.1, by omega⟩
        else ⟨K - 1 + (i.1 - b), by omega⟩) := rfl

/-- Entrywise evaluation of `bandedToeplitzPattern`. -/
@[simp, grind =] theorem bandedToeplitzPattern_apply (K b : ℕ) (hb : b < K)
    (i : Fin (2 * b + 1)) (r c : Fin K) :
    bandedToeplitzPattern K b hb i r c =
      if (c : ℤ) - (r : ℤ) = (i.1 : ℤ) - (b : ℤ) then
        (Real.sqrt (bandedToeplitzCount K b i : ℝ))⁻¹
      else 0 := by
  rw [bandedToeplitzPattern_def, bandedToeplitzCount_def]
  have hi : i.1 < 2 * b + 1 := i.2
  by_cases heq : i.1 = b
  · simp only [heq, ↓reduceIte, toeplitzPattern_apply, sub_self, Int.natAbs_zero, Nat.sub_zero]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [hrc, show (c : ℤ) - (r : ℤ) ≠ 0 from fun h ↦ hrc (Fin.ext (by omega))]
  · by_cases hlt : i.1 < b
    · have hne0 : b - i.1 ≠ 0 := by omega
      have hltK : b - i.1 < K := by omega
      have hnat : ((i.1 : ℤ) - (b : ℤ)).natAbs = b - i.1 := by omega
      simp only [heq, hlt, ↓reduceIte, toeplitzPattern_apply, hne0, hltK, hnat]
      by_cases hrc : (c : ℕ) + (b - i.1) = (r : ℕ) <;>
        simp [hrc, show ((c : ℤ) - (r : ℤ) = (i.1 : ℤ) - (b : ℤ)) ↔
          (c : ℕ) + (b - i.1) = (r : ℕ) by omega]
    · have hne0 : K - 1 + (i.1 - b) ≠ 0 := by omega
      have hnltK : ¬ K - 1 + (i.1 - b) < K := by omega
      have hsub : K - 1 + (i.1 - b) - (K - 1) = i.1 - b := by omega
      have hnat : ((i.1 : ℤ) - (b : ℤ)).natAbs = i.1 - b := by omega
      simp only [heq, hlt, ↓reduceIte, toeplitzPattern_apply, hne0, hnltK, hsub, hnat]
      by_cases hrc : (r : ℕ) + (i.1 - b) = (c : ℕ) <;>
        simp [hrc, show ((c : ℤ) - (r : ℤ) = (i.1 : ℤ) - (b : ℤ)) ↔
          (r : ℕ) + (i.1 - b) = (c : ℕ) by omega]

/-- `bandedToeplitzPattern K b hb` is Frobenius-orthonormal for all `b < K`. -/
theorem isFrobOrthonormal_bandedToeplitzPattern (K b : ℕ) (hb : b < K) :
    Matrix.IsFrobOrthonormal (bandedToeplitzPattern K b hb) := by
  let f : Fin (2 * b + 1) → Fin (2 * K - 1) := fun i ↦
    if i.1 = b then ⟨0, by omega⟩
    else if i.1 < b then ⟨b - i.1, by omega⟩
    else ⟨K - 1 + (i.1 - b), by omega⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hval := congr_arg Fin.val hij
    simp only [f] at hval
    have hi := i.2; have hj := j.2
    by_cases h1 : i.1 = b <;> by_cases h2 : j.1 = b <;>
      by_cases h3 : i.1 < b <;> by_cases h4 : j.1 < b <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] at hval <;>
      exact Fin.ext (by omega)
  have hT := isFrobOrthonormal_toeplitzPattern K
  exact ⟨fun i ↦ hT.norm_eq_one (f i), fun _ _ hne ↦ hT.inner_eq_zero (hf_inj.ne hne)⟩

/-- Every matrix in `bandedToeplitzPattern K b hb` is `Matrix.IsToeplitz`. -/
theorem isToeplitz_bandedToeplitzPattern (K b : ℕ) (hb : b < K) (i : Fin (2 * b + 1)) :
    (bandedToeplitzPattern K b hb i).IsToeplitz :=
  isToeplitz_toeplitzPattern K _

/-- Every matrix in `bandedToeplitzPattern K b hb` is `(b, b)`-banded. -/
theorem isBanded_bandedToeplitzPattern (K b : ℕ) (hb : b < K) (i : Fin (2 * b + 1)) :
    (bandedToeplitzPattern K b hb i).IsBanded b b := by
  rw [isBanded_def]; intro r c hgt
  rw [bandedToeplitzPattern_apply, ite_eq_right_iff]; intro heq
  have hi := i.2; omega

end BandedToeplitz

section WeightedPSF3D

/-- Weighted 5th-order tensor encoding a 3D `(2 * b + 1) × (2 * b + 1) × (2 * b + 1)` point-spread
function `P` with mode reversal `(i₃, i₂, i₁)` and diagonal multiplicity weights
`√(η_{i₁} η_{i₂} η_{i₃})`. -/
noncomputable def weightedPSF3D (b : ℕ)
    (P : Fin (2 * b + 1) → Fin (2 * b + 1) → Fin (2 * b + 1) → ℝ) :
    ((d : Fin 5) → Fin (multiSliceDims 1 (fun _ : Fin 3 ↦ 2 * b + 1) 1 d)) → ℝ :=
  multiSliceTensor fun idx : Fin 3 → Fin (2 * b + 1) ↦
    Matrix.of fun _ _ : Fin 1 ↦
      Real.sqrt ((bandedToeplitzCount (2 * b + 1) b (idx 0) : ℝ) *
        (bandedToeplitzCount (2 * b + 1) b (idx 1) : ℝ) *
        (bandedToeplitzCount (2 * b + 1) b (idx 2) : ℝ)) *
      P (idx 2) (idx 1) (idx 0)

/-- Definitional expansion of `weightedPSF3D`. -/
theorem weightedPSF3D_def (b : ℕ)
    (P : Fin (2 * b + 1) → Fin (2 * b + 1) → Fin (2 * b + 1) → ℝ) :
    weightedPSF3D b P =
      multiSliceTensor fun idx : Fin 3 → Fin (2 * b + 1) ↦
        Matrix.of fun _ _ : Fin 1 ↦
          Real.sqrt ((bandedToeplitzCount (2 * b + 1) b (idx 0) : ℝ) *
            (bandedToeplitzCount (2 * b + 1) b (idx 1) : ℝ) *
            (bandedToeplitzCount (2 * b + 1) b (idx 2) : ℝ)) *
          P (idx 2) (idx 1) (idx 0) := rfl

/-- Lateral-slice evaluation of `weightedPSF3D`. -/
@[grind =] theorem multiLateralSlice_weightedPSF3D (b : ℕ)
    (P : Fin (2 * b + 1) → Fin (2 * b + 1) → Fin (2 * b + 1) → ℝ)
    (idx : Fin 3 → Fin (2 * b + 1)) (u v : Fin 1) :
    multiLateralSlice (weightedPSF3D b P) idx u v =
      Real.sqrt ((bandedToeplitzCount (2 * b + 1) b (idx 0) : ℝ) *
        (bandedToeplitzCount (2 * b + 1) b (idx 1) : ℝ) *
        (bandedToeplitzCount (2 * b + 1) b (idx 2) : ℝ)) *
      P (idx 2) (idx 1) (idx 0) := by
  rw [weightedPSF3D_def, multiLateralSlice_multiSliceTensor]; rfl

/-- Triply banded Toeplitz 3D blurring matrix synthesized from `weightedPSF3D b P` via the
3-level `bandedToeplitzPattern (2 * b + 1) b` family. -/
noncomputable def blurringMat3D (b : ℕ)
    (P : Fin (2 * b + 1) → Fin (2 * b + 1) → Fin (2 * b + 1) → ℝ) :
    Matrix ((Fin 3 → Fin (2 * b + 1)) × Fin 1) ((Fin 3 → Fin (2 * b + 1)) × Fin 1) ℝ :=
  multiTensorToMat (fun _ : Fin 3 ↦ bandedToeplitzPattern (2 * b + 1) b (by omega))
    (weightedPSF3D b P)

/-- Definitional expansion of `blurringMat3D`. -/
theorem blurringMat3D_def (b : ℕ)
    (P : Fin (2 * b + 1) → Fin (2 * b + 1) → Fin (2 * b + 1) → ℝ) :
    blurringMat3D b P =
      multiTensorToMat (fun _ : Fin 3 ↦ bandedToeplitzPattern (2 * b + 1) b (by omega))
        (weightedPSF3D b P) := rfl

/-- Applying `multiMatToTensor` to `blurringMat3D b P` recovers `weightedPSF3D b P`. -/
@[simp, grind =] theorem multiMatToTensor_blurringMat3D (b : ℕ)
    (P : Fin (2 * b + 1) → Fin (2 * b + 1) → Fin (2 * b + 1) → ℝ) :
    multiMatToTensor (fun _ : Fin 3 ↦ bandedToeplitzPattern (2 * b + 1) b (by omega))
      (blurringMat3D b P) = weightedPSF3D b P :=
  multiMatToTensor_multiTensorToMat
    (fun _ ↦ isFrobOrthonormal_bandedToeplitzPattern (2 * b + 1) b (by omega)) (weightedPSF3D b P)

/-- Entrywise evaluation of `blurringMat3D b P` inside the 3-level bandwidth: when
`|(c t : ℤ) - (r t : ℤ)| ≤ b` for all `t : Fin 3`, the square-root repetition weights cancel and
the entry equals the PSF entry `P i₂ i₁ i₀` at shifted offsets `i_t = c t - r t + b`. -/
theorem blurringMat3D_apply_of_abs_le (b : ℕ)
    (P : Fin (2 * b + 1) → Fin (2 * b + 1) → Fin (2 * b + 1) → ℝ)
    (r c : Fin 3 → Fin (2 * b + 1))
    (hband : ∀ t : Fin 3, |(c t : ℤ) - (r t : ℤ)| ≤ (b : ℤ)) :
    blurringMat3D b P (r, 0) (c, 0) =
      P ⟨((c 2 : ℤ) - (r 2 : ℤ) + (b : ℤ)).toNat, by have := hband 2; rw [abs_le] at this; omega⟩
        ⟨((c 1 : ℤ) - (r 1 : ℤ) + (b : ℤ)).toNat, by have := hband 1; rw [abs_le] at this; omega⟩
        ⟨((c 0 : ℤ) - (r 0 : ℤ) + (b : ℤ)).toNat,
          by have := hband 0; rw [abs_le] at this; omega⟩ := by
  let idx₀ : Fin 3 → Fin (2 * b + 1) := fun t ↦
    ⟨((c t : ℤ) - (r t : ℤ) + (b : ℤ)).toNat, by have := hband t; rw [abs_le] at this; omega⟩
  have hdiff : ∀ t : Fin 3, (c t : ℤ) - (r t : ℤ) = ((idx₀ t).1 : ℤ) - (b : ℤ) := fun t ↦ by
    have := hband t; rw [abs_le] at this; dsimp only [idx₀]; omega
  change blurringMat3D b P (r, 0) (c, 0) = P (idx₀ 2) (idx₀ 1) (idx₀ 0)
  rw [blurringMat3D_def, multiTensorToMat_apply, Finset.sum_eq_single idx₀]
  · rw [multiLateralSlice_weightedPSF3D, Fin.prod_univ_three]
    simp only [bandedToeplitzPattern_apply, hdiff, ↓reduceIte]
    have hpos : ∀ t : Fin 3, 0 < (bandedToeplitzCount (2 * b + 1) b (idx₀ t) : ℝ) := fun t ↦
      Nat.cast_pos.mpr (bandedToeplitzCount_pos (by omega) (idx₀ t))
    rw [Real.sqrt_mul (mul_nonneg (hpos 0).le (hpos 1).le), Real.sqrt_mul (hpos 0).le]
    have hne : ∀ t : Fin 3, Real.sqrt (bandedToeplitzCount (2 * b + 1) b (idx₀ t) : ℝ) ≠ 0 :=
      fun t ↦ Real.sqrt_ne_zero'.mpr (hpos t)
    field_simp [hne 0, hne 1, hne 2]
  · intro idx _ hne
    obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hne
    have hne' : (c t₀ : ℤ) - (r t₀ : ℤ) ≠ ((idx t₀).1 : ℤ) - (b : ℤ) := by
      rw [hdiff t₀]; intro h; exact ht₀ (Fin.ext (by omega))
    have hzero : bandedToeplitzPattern (2 * b + 1) b (by omega) (idx t₀) (r t₀) (c t₀) = 0 := by
      rw [bandedToeplitzPattern_apply, ite_eq_right_iff]; exact fun h ↦ absurd h hne'
    rw [Finset.prod_eq_zero (Finset.mem_univ t₀) hzero, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ idx₀) h

/-- Off-band vanishing of `blurringMat3D b P`: whenever `(b : ℤ) < |(c t : ℤ) - (r t : ℤ)|` for
some level `t : Fin 3`, the entry `blurringMat3D b P (r, 0) (c, 0)` is `0`. -/
theorem blurringMat3D_apply_of_lt (b : ℕ)
    (P : Fin (2 * b + 1) → Fin (2 * b + 1) → Fin (2 * b + 1) → ℝ)
    (r c : Fin 3 → Fin (2 * b + 1))
    (hband : ∃ t : Fin 3, (b : ℤ) < |(c t : ℤ) - (r t : ℤ)|) :
    blurringMat3D b P (r, 0) (c, 0) = 0 := by
  obtain ⟨t₀, ht₀⟩ := hband
  rw [blurringMat3D_def, multiTensorToMat_apply]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  have hne : (c t₀ : ℤ) - (r t₀ : ℤ) ≠ ((idx t₀).1 : ℤ) - (b : ℤ) := by
    have h1 := (idx t₀).isLt
    intro heq
    have h2 : |(c t₀ : ℤ) - (r t₀ : ℤ)| ≤ (b : ℤ) := by
      rw [heq, abs_le]
      omega
    omega
  have hzero : bandedToeplitzPattern (2 * b + 1) b (by omega) (idx t₀) (r t₀) (c t₀) = 0 := by
    rw [bandedToeplitzPattern_apply, ite_eq_right_iff]
    exact fun h ↦ absurd h hne
  rw [Finset.prod_eq_zero (Finset.mem_univ t₀) hzero, zero_mul]

/-- Every main-diagonal entry of `blurringMat3D b P` equals the central PSF value
`P ⟨b, _⟩ ⟨b, _⟩ ⟨b, _⟩`. -/
theorem blurringMat3D_diag (b : ℕ)
    (P : Fin (2 * b + 1) → Fin (2 * b + 1) → Fin (2 * b + 1) → ℝ)
    (r : Fin 3 → Fin (2 * b + 1)) :
    blurringMat3D b P (r, 0) (r, 0) =
      P ⟨b, by omega⟩ ⟨b, by omega⟩ ⟨b, by omega⟩ := by
  have h := blurringMat3D_apply_of_abs_le b P r r (fun t ↦ by simp)
  simpa using h

/-- Exact Frobenius-norm equivalence for 3D weighted-PSF tensor approximations: for any 5th-order
tensor approximation `T`, the matrix error against `blurringMat3D b P` equals the tensor error
against `weightedPSF3D b P`. -/
theorem frobenius_norm_blurringMat3D_sub (b : ℕ)
    (P : Fin (2 * b + 1) → Fin (2 * b + 1) → Fin (2 * b + 1) → ℝ)
    (T : ((d : Fin 5) → Fin (multiSliceDims 1 (fun _ : Fin 3 ↦ 2 * b + 1) 1 d)) → ℝ) :
    ‖blurringMat3D b P -
        multiTensorToMat (fun _ : Fin 3 ↦ bandedToeplitzPattern (2 * b + 1) b (by omega)) T‖ =
      frobeniusNorm (weightedPSF3D b P - T) := by
  rw [blurringMat3D_def, ← multiTensorToMat_sub,
    frobenius_norm_multiTensorToMat fun _ ↦
      isFrobOrthonormal_bandedToeplitzPattern (2 * b + 1) b (by omega)]

/-- Three middle-mode Tucker factor matrices `(U, V, W)` packaged as a dependent family over
`Fin 3` with arbitrary mode ranks `k₁, k₂, k₃`. -/
def psf3DMiddleFactors {p k₁ k₂ k₃ : ℕ} {R : Type*}
    (U : Matrix (Fin p) (Fin k₁) R) (V : Matrix (Fin p) (Fin k₂) R)
    (W : Matrix (Fin p) (Fin k₃) R) :
    (t : Fin 3) → Matrix (Fin p) (Fin (![k₁, k₂, k₃] t)) R :=
  fun t ↦ match t with | ⟨0, _⟩ => U | ⟨1, _⟩ => V | ⟨2, _⟩ => W

/-- Definitional expansion of `psf3DMiddleFactors`. -/
theorem psf3DMiddleFactors_def {p k₁ k₂ k₃ : ℕ} {R : Type*}
    (U : Matrix (Fin p) (Fin k₁) R) (V : Matrix (Fin p) (Fin k₂) R)
    (W : Matrix (Fin p) (Fin k₃) R) :
    psf3DMiddleFactors U V W =
      fun t ↦ match t with | ⟨0, _⟩ => U | ⟨1, _⟩ => V | ⟨2, _⟩ => W := rfl

/-- Mode-`0` factor evaluation of `psf3DMiddleFactors`. -/
@[simp, grind =] theorem psf3DMiddleFactors_zero {p k₁ k₂ k₃ : ℕ} {R : Type*}
    (U : Matrix (Fin p) (Fin k₁) R) (V : Matrix (Fin p) (Fin k₂) R)
    (W : Matrix (Fin p) (Fin k₃) R) : psf3DMiddleFactors U V W 0 = U := rfl

/-- Mode-`1` factor evaluation of `psf3DMiddleFactors`. -/
@[simp, grind =] theorem psf3DMiddleFactors_one {p k₁ k₂ k₃ : ℕ} {R : Type*}
    (U : Matrix (Fin p) (Fin k₁) R) (V : Matrix (Fin p) (Fin k₂) R)
    (W : Matrix (Fin p) (Fin k₃) R) : psf3DMiddleFactors U V W 1 = V := rfl

/-- Mode-`2` factor evaluation of `psf3DMiddleFactors`. -/
@[simp, grind =] theorem psf3DMiddleFactors_two {p k₁ k₂ k₃ : ℕ} {R : Type*}
    (U : Matrix (Fin p) (Fin k₁) R) (V : Matrix (Fin p) (Fin k₂) R)
    (W : Matrix (Fin p) (Fin k₃) R) : psf3DMiddleFactors U V W 2 = W := rfl

private def fin3PiEquiv (k₁ k₂ k₃ : ℕ) :
    ((t : Fin 3) → Fin (![k₁, k₂, k₃] t)) ≃ Fin k₁ × Fin k₂ × Fin k₃ where
  toFun j := (j 0, j 1, j 2)
  invFun x t := match t with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2.1 | ⟨2, _⟩ => x.2.2
  left_inv j := funext fun t ↦ by fin_cases t <;> rfl
  right_inv _ := rfl

/-- Triple-sum formula for `multiTuckerMiddleBlock` with three mode factors `(U, V, W)`. -/
theorem multiTuckerMiddleBlock_psf3D {p k₁ k₂ k₃ : ℕ} {R : Type*} [CommSemiring R]
    (G : ((d : Fin 5) → Fin (multiSliceDims 1 ![k₁, k₂, k₃] 1 d)) → R)
    (U : Matrix (Fin p) (Fin k₁) R) (V : Matrix (Fin p) (Fin k₂) R)
    (W : Matrix (Fin p) (Fin k₃) R) (idx : Fin 3 → Fin p) :
    multiTuckerMiddleBlock G (psf3DMiddleFactors U V W) idx 0 0 =
      ∑ j₁ : Fin k₁, ∑ j₂ : Fin k₂, ∑ j₃ : Fin k₃,
        U (idx 0) j₁ * V (idx 1) j₂ * W (idx 2) j₃ *
          multiLateralSlice G
            (fun t ↦ match t with | ⟨0, _⟩ => j₁ | ⟨1, _⟩ => j₂ | ⟨2, _⟩ => j₃) 0 0 := by
  rw [multiTuckerMiddleBlock_apply]
  refine (Fintype.sum_equiv (fin3PiEquiv k₁ k₂ k₃) _
    (fun x ↦ U (idx 0) x.1 * V (idx 1) x.2.1 * W (idx 2) x.2.2 *
      multiLateralSlice G
        (fun t ↦ match t with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2.1 | ⟨2, _⟩ => x.2.2) 0 0)
    fun j ↦ ?_).trans ?_
  · rw [Fin.prod_univ_three]; congr 1
    exact congr_arg (multiLateralSlice G · 0 0) (funext fun t ↦ by fin_cases t <;> rfl)
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]

/-- Triple-sum banded Toeplitz Kronecker expansion for a 5th-order Tucker approximation of a 3D
blurring operator, together with `Matrix.IsToeplitz` and `(b, b)`-banded inheritance of every
Kronecker factor. -/
theorem blurringMat3D_tucker_expansion (b k₁ k₂ k₃ : ℕ)
    (G : ((d : Fin 5) → Fin (multiSliceDims 1 ![k₁, k₂, k₃] 1 d)) → ℝ)
    (U : Matrix (Fin (2 * b + 1)) (Fin k₁) ℝ)
    (V : Matrix (Fin (2 * b + 1)) (Fin k₂) ℝ)
    (W : Matrix (Fin (2 * b + 1)) (Fin k₃) ℝ) :
    let E := bandedToeplitzPattern (2 * b + 1) b (by omega)
    multiTensorToMat (fun _ : Fin 3 ↦ E)
        (multiTuckerEval G (1 : Matrix (Fin 1) (Fin 1) ℝ) (psf3DMiddleFactors U V W)
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (∑ j₁ : Fin k₁, ∑ j₂ : Fin k₂, ∑ j₃ : Fin k₃,
        (multiLateralSlice G
          (fun t ↦ match t with | ⟨0, _⟩ => j₁ | ⟨1, _⟩ => j₂ | ⟨2, _⟩ => j₃) 0 0) •
          (modeKronOp ![patternScalarSum E (fun i ↦ U i j₁),
            patternScalarSum E (fun i ↦ V i j₂),
            patternScalarSum E (fun i ↦ W i j₃)] ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
      (∀ j₁ : Fin k₁, (patternScalarSum E (fun i ↦ U i j₁)).IsToeplitz ∧
        (patternScalarSum E (fun i ↦ U i j₁)).IsBanded b b) ∧
      (∀ j₂ : Fin k₂, (patternScalarSum E (fun i ↦ V i j₂)).IsToeplitz ∧
        (patternScalarSum E (fun i ↦ V i j₂)).IsBanded b b) ∧
      (∀ j₃ : Fin k₃, (patternScalarSum E (fun i ↦ W i j₃)).IsToeplitz ∧
        (patternScalarSum E (fun i ↦ W i j₃)).IsBanded b b) := by
  intro E
  have hTB : ∀ {k : ℕ} (M : Matrix (Fin (2 * b + 1)) (Fin k) ℝ) (j : Fin k),
      (patternScalarSum E (fun i ↦ M i j)).IsToeplitz ∧
        (patternScalarSum E (fun i ↦ M i j)).IsBanded b b := fun M j ↦
    ⟨isToeplitz_patternScalarSum (isToeplitz_bandedToeplitzPattern (2 * b + 1) b _) _,
      isBanded_patternScalarSum (isBanded_bandedToeplitzPattern (2 * b + 1) b _) _⟩
  refine ⟨?_, hTB U, hTB V, hTB W⟩
  rw [multiTensorToMat_multiTuckerEval_scalar]
  refine (Fintype.sum_equiv (fin3PiEquiv k₁ k₂ k₃) _
    (fun x ↦
      (multiLateralSlice G
        (fun t ↦ match t with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2.1 | ⟨2, _⟩ => x.2.2) 0 0) •
        (modeKronOp ![patternScalarSum E (fun i ↦ U i x.1),
          patternScalarSum E (fun i ↦ V i x.2.1),
          patternScalarSum E (fun i ↦ W i x.2.2)] ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    fun j ↦ ?_).trans ?_
  · refine congrArg₂ HSMul.hSMul
      (congr_arg (fun j' ↦ multiLateralSlice G j' 0 0) (funext fun t ↦ by fin_cases t <;> rfl))
      (congrArg (· ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (congr_arg modeKronOp (funext fun t ↦ by fin_cases t <;> rfl)))
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]

end WeightedPSF3D

section BTTB

/-- Two-level block-Toeplitz with Toeplitz blocks (BTTB) pattern family using `toeplitzPattern` on
level `0` (size `ℓ₁`) and level `1` (size `ℓ₂`). -/
noncomputable def bttbPattern (ℓ₁ ℓ₂ : ℕ) :
    (t : Fin 2) → Fin (![2 * ℓ₁ - 1, 2 * ℓ₂ - 1] t) →
      Matrix (Fin (![ℓ₁, ℓ₂] t)) (Fin (![ℓ₁, ℓ₂] t)) ℝ :=
  fun t ↦ match t with | ⟨0, _⟩ => toeplitzPattern ℓ₁ | ⟨1, _⟩ => toeplitzPattern ℓ₂

/-- Definitional expansion of `bttbPattern`. -/
theorem bttbPattern_def (ℓ₁ ℓ₂ : ℕ) :
    bttbPattern ℓ₁ ℓ₂ =
      fun t ↦ match t with | ⟨0, _⟩ => toeplitzPattern ℓ₁ | ⟨1, _⟩ => toeplitzPattern ℓ₂ := rfl

/-- Level-`0` pattern evaluation of `bttbPattern`. -/
@[simp, grind =] theorem bttbPattern_zero (ℓ₁ ℓ₂ : ℕ) :
    bttbPattern ℓ₁ ℓ₂ 0 = toeplitzPattern ℓ₁ := rfl

/-- Level-`1` pattern evaluation of `bttbPattern`. -/
@[simp, grind =] theorem bttbPattern_one (ℓ₁ ℓ₂ : ℕ) :
    bttbPattern ℓ₁ ℓ₂ 1 = toeplitzPattern ℓ₂ := rfl

/-- Each level of `bttbPattern ℓ₁ ℓ₂` is Frobenius-orthonormal. -/
theorem isFrobOrthonormal_bttbPattern (ℓ₁ ℓ₂ : ℕ) (t : Fin 2) :
    Matrix.IsFrobOrthonormal (bttbPattern ℓ₁ ℓ₂ t) := by
  fin_cases t
  · exact isFrobOrthonormal_toeplitzPattern ℓ₁
  · exact isFrobOrthonormal_toeplitzPattern ℓ₂

/-- Two middle-mode Tucker factor matrices `(U, V)` packaged as a dependent family over `Fin 2`
with arbitrary mode ranks `k₁, k₂`. -/
def bttbMiddleFactors {p₁ p₂ k₁ k₂ : ℕ} {R : Type*}
    (U : Matrix (Fin p₁) (Fin k₁) R) (V : Matrix (Fin p₂) (Fin k₂) R) :
    (t : Fin 2) → Matrix (Fin (![p₁, p₂] t)) (Fin (![k₁, k₂] t)) R :=
  fun t ↦ match t with | ⟨0, _⟩ => U | ⟨1, _⟩ => V

/-- Definitional expansion of `bttbMiddleFactors`. -/
theorem bttbMiddleFactors_def {p₁ p₂ k₁ k₂ : ℕ} {R : Type*}
    (U : Matrix (Fin p₁) (Fin k₁) R) (V : Matrix (Fin p₂) (Fin k₂) R) :
    bttbMiddleFactors U V =
      fun t ↦ match t with | ⟨0, _⟩ => U | ⟨1, _⟩ => V := rfl

/-- Mode-`0` factor evaluation of `bttbMiddleFactors`. -/
@[simp, grind =] theorem bttbMiddleFactors_zero {p₁ p₂ k₁ k₂ : ℕ} {R : Type*}
    (U : Matrix (Fin p₁) (Fin k₁) R) (V : Matrix (Fin p₂) (Fin k₂) R) :
    bttbMiddleFactors U V 0 = U := rfl

/-- Mode-`1` factor evaluation of `bttbMiddleFactors`. -/
@[simp, grind =] theorem bttbMiddleFactors_one {p₁ p₂ k₁ k₂ : ℕ} {R : Type*}
    (U : Matrix (Fin p₁) (Fin k₁) R) (V : Matrix (Fin p₂) (Fin k₂) R) :
    bttbMiddleFactors U V 1 = V := rfl

private def fin2PiEquiv (k₁ k₂ : ℕ) :
    ((t : Fin 2) → Fin (![k₁, k₂] t)) ≃ Fin k₁ × Fin k₂ where
  toFun j := (j 0, j 1)
  invFun x t := match t with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2
  left_inv j := funext fun t ↦ by fin_cases t <;> rfl
  right_inv _ := rfl

/-- Exact Frobenius-norm equivalence for 2-level BTTB matrices (`L = 2, m = n = 1`): whenever `A`
lies in the BTTB pattern span, `‖A - multiTensorToMat (bttbPattern ℓ₁ ℓ₂) T‖` equals
`frobeniusNorm (multiMatToTensor (bttbPattern ℓ₁ ℓ₂) A - T)`. -/
theorem frobenius_norm_sub_bttb (ℓ₁ ℓ₂ : ℕ)
    {A : Matrix (((t : Fin 2) → Fin (![ℓ₁, ℓ₂] t)) × Fin 1)
      (((t : Fin 2) → Fin (![ℓ₁, ℓ₂] t)) × Fin 1) ℝ}
    (hA : ∃ B, A = patternKronSum (multiPattern (bttbPattern ℓ₁ ℓ₂)) B)
    (T : ((d : Fin 4) → Fin (multiSliceDims 1 ![2 * ℓ₁ - 1, 2 * ℓ₂ - 1] 1 d)) → ℝ) :
    ‖A - multiTensorToMat (bttbPattern ℓ₁ ℓ₂) T‖ =
      frobeniusNorm (multiMatToTensor (bttbPattern ℓ₁ ℓ₂) A - T) :=
  frobenius_norm_sub_multiTensorToMat (isFrobOrthonormal_bttbPattern ℓ₁ ℓ₂) hA T

/-- Double-sum Toeplitz Kronecker expansion for an order-4 Tucker approximation of a BTTB matrix,
together with `Matrix.IsToeplitz` inheritance for every Kronecker factor on both levels. -/
theorem bttb_tucker_expansion (ℓ₁ ℓ₂ k₁ k₂ : ℕ)
    (G : ((d : Fin 4) → Fin (multiSliceDims 1 ![k₁, k₂] 1 d)) → ℝ)
    (U : Matrix (Fin (2 * ℓ₁ - 1)) (Fin k₁) ℝ)
    (V : Matrix (Fin (2 * ℓ₂ - 1)) (Fin k₂) ℝ) :
    multiTensorToMat (bttbPattern ℓ₁ ℓ₂)
        (multiTuckerEval G (1 : Matrix (Fin 1) (Fin 1) ℝ) (bttbMiddleFactors U V)
          (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (∑ j₁ : Fin k₁, ∑ j₂ : Fin k₂,
        (multiLateralSlice G (fun t ↦ match t with | ⟨0, _⟩ => j₁ | ⟨1, _⟩ => j₂) 0 0) •
          (modeKronOp
            (fun t : Fin 2 ↦
              match t with
              | ⟨0, _⟩ => patternScalarSum (toeplitzPattern ℓ₁) (fun i ↦ U i j₁)
              | ⟨1, _⟩ => patternScalarSum (toeplitzPattern ℓ₂) (fun i ↦ V i j₂)) ⊗ₖ
            (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
      (∀ j₁ : Fin k₁, (patternScalarSum (toeplitzPattern ℓ₁) (fun i ↦ U i j₁)).IsToeplitz) ∧
      (∀ j₂ : Fin k₂, (patternScalarSum (toeplitzPattern ℓ₂) (fun i ↦ V i j₂)).IsToeplitz) := by
  refine ⟨?_,
    fun j₁ ↦ isToeplitz_patternScalarSum (isToeplitz_toeplitzPattern ℓ₁) _,
    fun j₂ ↦ isToeplitz_patternScalarSum (isToeplitz_toeplitzPattern ℓ₂) _⟩
  rw [multiTensorToMat_multiTuckerEval_scalar]
  refine (Fintype.sum_equiv (fin2PiEquiv k₁ k₂) _
    (fun x ↦
      (multiLateralSlice G (fun t ↦ match t with | ⟨0, _⟩ => x.1 | ⟨1, _⟩ => x.2) 0 0) •
        (modeKronOp
          (fun t : Fin 2 ↦
            match t with
            | ⟨0, _⟩ => patternScalarSum (toeplitzPattern ℓ₁) (fun i ↦ U i x.1)
            | ⟨1, _⟩ => patternScalarSum (toeplitzPattern ℓ₂) (fun i ↦ V i x.2)) ⊗ₖ
          (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    fun j ↦ ?_).trans ?_
  · refine congrArg₂ HSMul.hSMul
      (congr_arg (fun j' ↦ multiLateralSlice G j' 0 0) (funext fun t ↦ by fin_cases t <;> rfl))
      (congrArg (· ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (congr_arg modeKronOp (funext fun t ↦ by fin_cases t <;> rfl)))
  · rw [Fintype.sum_prod_type]

end BTTB

end Specializations

/-! ### 5. Non-vacuity witnesses and formalization-notes sharpness counterexamples -/

section Witnesses

/-- Concrete `L = 2` nontrivial witness on `Fin 2` verifying exact multilevel Frobenius
approximation equivalence, the multilevel Tucker Kronecker-sum expansion, and the left rank bound
with nonzero `A`, nonzero low-rank Tucker tensor `T`, and strictly positive approximation error. -/
theorem multilevel_fin_two_witness :
    let E : (t : Fin 2) → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ blockDiagPattern 2
    ∃ (A : Matrix ((Fin 2 → Fin 2) × Fin 2) ((Fin 2 → Fin 2) × Fin 2) ℝ)
      (G : ((d : Fin 4) → Fin (multiSliceDims 1 (fun _ : Fin 2 ↦ 1) 1 d)) → ℝ)
      (X_f : Matrix (Fin 2) (Fin 1) ℝ)
      (Y_f : (t : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ)
      (Z_f : Matrix (Fin 2) (Fin 1) ℝ),
      let T := multiTuckerEval G X_f Y_f Z_f
      A ≠ 0 ∧ T ≠ 0 ∧ 0 < ‖A - multiTensorToMat E T‖ ∧
        ‖A - multiTensorToMat E T‖ = frobeniusNorm (multiMatToTensor E A - T) ∧
        multiTensorToMat E T =
          ∑ j : (t : Fin 2) → Fin 1,
            modeKronOp (fun t : Fin 2 ↦ patternScalarSum (E t) (fun i ↦ Y_f t i (j t))) ⊗ₖ
              (X_f * multiLateralSlice G j * Z_fᵀ) ∧
        (multiTensorToMat E T).rank ≤ (∏ _ : Fin 2, (2 : ℕ)) * 1 := by
  intro E
  let A : Matrix ((Fin 2 → Fin 2) × Fin 2) ((Fin 2 → Fin 2) × Fin 2) ℝ :=
    patternKronSum (multiPattern E) (fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  let G : ((d : Fin 4) → Fin (multiSliceDims 1 (fun _ : Fin 2 ↦ 1) 1 d)) → ℝ := fun _ ↦ 1
  let X_f : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Y_f : (t : Fin 2) → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let Z_f : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then 1 else 0
  let T := multiTuckerEval G X_f Y_f Z_f
  have hE : ∀ t : Fin 2, Matrix.IsFrobOrthonormal (E t) :=
    fun _ ↦ isFrobOrthonormal_blockDiagPattern 2
  have hA_diag : ∀ u : Fin 2, A (fun _ ↦ 0, u) (fun _ ↦ 0, u) = 2 := fun u ↦ by
    simp only [A, patternKronSum_apply, multiPattern_apply, E, blockDiagPattern_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
    rw [Finset.sum_eq_single (fun _ : Fin 2 ↦ (0 : Fin 2))]
    · simp
    · intro idx _ hne
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht]), zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hT_slice : multiLateralSlice T (fun _ ↦ 0) 0 0 = 1 := by
    rw [multiLateralSlice_multiTuckerEval, Matrix.mul_apply]
    simp [Matrix.mul_apply, multiTuckerMiddleBlock_apply, X_f, Y_f, Z_f, G]
  have hT_slice1 : multiLateralSlice T (fun _ ↦ 0) 1 1 = 0 := by
    rw [multiLateralSlice_multiTuckerEval, Matrix.mul_apply]; simp [Matrix.mul_apply, X_f]
  have hAT1 : (A - multiTensorToMat E T) (fun _ ↦ 0, 1) (fun _ ↦ 0, 1) = 2 := by
    rw [Matrix.sub_apply, hA_diag 1, multiTensorToMat_apply,
      Finset.sum_eq_single (fun _ : Fin 2 ↦ (0 : Fin 2))]
    · rw [hT_slice1, mul_zero, sub_zero]
    · intro idx _ hne
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hne
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [E, blockDiagPattern_apply, ht]),
        zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  refine ⟨A, G, X_f, Y_f, Z_f, fun h ↦ by simpa [h] using hA_diag 0,
    fun h ↦ by
      have h0 := congr_arg (fun X ↦ multiLateralSlice X (fun _ ↦ 0) 0 0) h
      rw [hT_slice, multiLateralSlice_zero] at h0; exact one_ne_zero h0,
    norm_pos_iff.mpr (fun h ↦ by rw [h] at hAT1; simp at hAT1),
    frobenius_norm_sub_multiTensorToMat hE ⟨_, rfl⟩ T,
    multiTensorToMat_multiTuckerEval E G X_f Y_f Z_f,
    rank_multiTensorToMat_multiTuckerEval_le_left E G X_f Y_f Z_f⟩

/-- Sharpness negative witness showing the multilevel Frobenius approximation equivalence fails
when `A` does not lie in the `patternKronSum (multiPattern E)` subspace. -/
theorem exists_frobenius_norm_sub_multiTensorToMat_ne_of_not_mem_span :
    let E : (t : Fin 2) → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ blockDiagPattern 2
    ∃ A : Matrix ((Fin 2 → Fin 2) × Fin 2) ((Fin 2 → Fin 2) × Fin 2) ℝ,
      ‖A - multiTensorToMat E (0 : ((d : Fin 4) → Fin (multiSliceDims 2 (fun _ : Fin 2 ↦ 2) 2 d)) →
          ℝ)‖ ≠
        frobeniusNorm (multiMatToTensor E A - 0) := by
  intro E
  let i₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  let j₀ : Fin 2 → Fin 2 := fun t ↦ if t = 0 then 1 else 0
  let A : Matrix ((Fin 2 → Fin 2) × Fin 2) ((Fin 2 → Fin 2) × Fin 2) ℝ :=
    Matrix.single (i₀, 0) (j₀, 0) 1
  refine ⟨A, ?_⟩
  have hmat : multiMatToTensor E A = 0 := by
    rw [multiMatToTensor_def, ← multiSliceTensor_zero]; congr 1
    ext idx u v
    rw [kroneckerRightContract_apply, Pi.zero_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (i, u) = (i₀, 0) ∧ (j, v) = (j₀, 0)
    · rcases Prod.mk.inj hij.1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj hij.2 with ⟨rfl, rfl⟩
      have h0 : E 0 (idx 0) (i₀ 0) (j₀ 0) = 0 := by
        simp only [E, blockDiagPattern_apply, i₀, j₀, ↓reduceIte]
        by_cases h : idx 0 = 0 <;> simp [h]
      rw [star_trivial, multiPattern_apply, Finset.prod_eq_zero (Finset.mem_univ 0) h0, zero_mul]
    · have hA0 : A (i, u) (j, v) = 0 := by
        simp only [A, Matrix.single_apply, ite_eq_right_iff]
        exact fun h ↦ absurd ⟨h.1.symm, h.2.symm⟩ hij
      rw [hA0, mul_zero]
  rw [multiTensorToMat_zero, sub_zero, hmat, sub_zero, frobeniusNorm_zero]
  refine norm_ne_zero_iff.mpr fun hA0 ↦ ?_
  have h1 : A (i₀, 0) (j₀, 0) = 1 := by simp [A]
  rw [hA0] at h1; simp at h1

/-- Counterexample showing that omitting the square-root repetition weight `√(∏ t, |S t (idx t)|)`
from the multilevel tensor slices violates right inversion whenever any repetition count exceeds
`1`, whereas the weighted map `multiMatToTensor` restores exact inversion. -/
theorem unweighted_multiMatToTensor_erratum_witness :
    let S : (t : Fin 2) → Fin 2 → Finset (Fin 2 × Fin 2) := fun t k ↦
      if t = 0 then (if k = 0 then {(0, 0), (1, 1)} else {(0, 1), (1, 0)})
      else (if k = 0 then {(0, 0)} else {(1, 1)})
    let E : (t : Fin 2) → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun t k ↦ normIndicator (S t k)
    let A_blk : (Fin 2 → Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let A := multiStructWeighted S A_blk
    1 < (S 0 0).card ∧
      multiTensorToMat E (multiSliceTensor A_blk) ≠ A ∧
      multiTensorToMat E (multiMatToTensor E A) = A := by
  intro S E A_blk A
  have hne : ∀ t k, (S t k).Nonempty := fun t k ↦ by fin_cases t <;> fin_cases k <;> simp [S]
  have hdisj : ∀ t : Fin 2, Pairwise (Function.onFun Disjoint (S t)) := fun t j k hjk ↦ by
    fin_cases t <;> fin_cases j <;> fin_cases k <;> simp [S, Function.onFun] at hjk ⊢
  have hcard : (S 0 0).card = 2 := by decide
  have hA0 : A (fun _ ↦ 0, 0) (fun _ ↦ 0, 0) = 1 :=
    multiStructWeighted_apply_of_mem hdisj A_blk (idx := fun _ ↦ 0)
      (fun t ↦ by fin_cases t <;> simp [S]) 0 0
  have hU0 : multiTensorToMat E (multiSliceTensor A_blk) (fun _ ↦ 0, 0) (fun _ ↦ 0, 0) =
      (Real.sqrt 2)⁻¹ := by
    rw [multiTensorToMat_apply, Finset.sum_eq_single (fun _ : Fin 2 ↦ (0 : Fin 2))]
    · rw [multiLateralSlice_multiSliceTensor]
      simp only [Fin.prod_univ_two, E, normIndicator_apply, A_blk, Matrix.one_apply_eq, mul_one]
      have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ S 0 0 := by simp [S]
      have h10 : ((0 : Fin 2), (0 : Fin 2)) ∈ S 1 0 := by simp [S]
      simp [h00, h10, hcard, show (S 1 0).card = 1 by decide]
    · intro idx _ hne_idx
      obtain ⟨t, ht⟩ := Function.ne_iff.mp hne_idx
      have hnot : ((0 : Fin 2), (0 : Fin 2)) ∉ S t (idx t) := by
        have h1 : idx t = 1 := Fin.ext (by
          have := (idx t).2; have : (idx t).1 ≠ 0 := fun h0 ↦ ht (Fin.ext h0); omega)
        rw [h1]; fin_cases t <;> decide
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [E, normIndicator_apply, hnot]),
        zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  refine ⟨by omega, fun heq ↦ ?_,
    multiTensorToMat_multiMatToTensor_multiStructWeighted hne hdisj A_blk⟩
  have hval := congr_fun (congr_fun heq (fun _ ↦ 0, 0)) (fun _ ↦ 0, 0)
  rw [hU0, hA0] at hval
  have hsq : Real.sqrt 2 = 1 := by simpa only [inv_inv, inv_one] using congr_arg Inv.inv hval
  have h2 : (2 : ℝ) = 1 := by rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq, one_pow]
  norm_num at h2

/-- Counterexample for the `4 × 4` symmetric block-pentadiagonal Toeplitz pattern (`|j - i| ∈ {0, 1,
2}`): the true diagonal support cardinalities are `4, 6, 4` (not `4, 3, 2`), and normalizing the
`|j - i| = 1` indicator by `(√3)⁻¹` yields squared Frobenius norm `2 ≠ 1`, violating unit Frobenius
norm and `Matrix.IsFrobOrthonormal`. -/
theorem symmPentadiagToeplitz_four_erratum_witness :
    let S : Fin 3 → Finset (Fin 4 × Fin 4) := fun k ↦
      Finset.univ.filter fun ij : Fin 4 × Fin 4 ↦ |(ij.2 : ℤ) - (ij.1 : ℤ)| = (k.1 : ℤ)
    let E_bad : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j ↦ if (i, j) ∈ S 1 then (Real.sqrt 3)⁻¹ else 0
    ((S 0).card = 4 ∧ (S 1).card = 6 ∧ (S 2).card = 4) ∧
      ((S 1).card ≠ 3 ∧ (S 2).card ≠ 2) ∧
      Matrix.IsFrobOrthonormal (fun k : Fin 3 ↦ normIndicator (S k)) ∧
      ‖E_bad‖ ^ 2 = 2 ∧ ‖E_bad‖ ≠ 1 ∧
      ¬ Matrix.IsFrobOrthonormal
          (Function.update (fun k : Fin 3 ↦ normIndicator (S k)) 1 E_bad) := by
  intro S E_bad
  have hc0 : (S 0).card = 4 := by decide
  have hc1 : (S 1).card = 6 := by decide
  have hc2 : (S 2).card = 4 := by decide
  have hne : ∀ k : Fin 3, (S k).Nonempty := fun k ↦ by
    rw [← Finset.card_pos]; fin_cases k <;> simp [hc0, hc1, hc2]
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun j k hjk ↦
    Finset.disjoint_left.mpr fun ij hj hk ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      exact hjk (Fin.ext (Int.ofNat.inj (hj.symm.trans hk)))
  have hsq : ‖E_bad‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul,
      ← Fintype.sum_prod_type (f := fun ij : Fin 4 × Fin 4 ↦ E_bad ij.1 ij.2 * E_bad ij.1 ij.2)]
    have hite : (∑ ij : Fin 4 × Fin 4, E_bad ij.1 ij.2 * E_bad ij.1 ij.2) =
        ∑ ij : Fin 4 × Fin 4, if ij ∈ S 1 then (3 : ℝ)⁻¹ else 0 :=
      Finset.sum_congr rfl fun ij _ ↦ by
        by_cases hij : ij ∈ S 1
        · simp only [E_bad, of_apply, hij, ↓reduceIte, ← mul_inv,
            Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        · simp [E_bad, hij]
    rw [hite, ← Finset.sum_subset (Finset.subset_univ (S 1)) (fun _ _ h ↦ ite_eq_right h),
      Finset.sum_congr rfl (fun _ h ↦ ite_eq_left h), Finset.sum_const, hc1, nsmul_eq_mul]
    norm_num
  have hnorm_ne : ‖E_bad‖ ≠ 1 := fun h ↦ by rw [h, one_pow] at hsq; norm_num at hsq
  refine ⟨⟨hc0, hc1, hc2⟩, ⟨by omega, by omega⟩,
    isFrobOrthonormal_normIndicator hne hdisj, hsq, hnorm_ne, fun hbad ↦ ?_⟩
  exact hnorm_ne (by simpa only [Function.update_self] using hbad.norm_eq_one 1)

end Witnesses

end Papers.arxiv_2105_01170
