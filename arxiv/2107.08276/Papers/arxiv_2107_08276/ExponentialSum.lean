module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suresh Eswarathasan, Xiaolong Han, "Fractal
   uncertainty principle for discrete Cantor sets with random alphabets", arXiv:2107.08276,
   https://arxiv.org/abs/2107.08276. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Uncertainty.DiscreteCantor
public import Papers.arxiv_2107_08276.AlphabetConcentration

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Exponential Sums and Submultiplicativity for Random Alphabets

Formalization under standard Lean axioms of the first half of Section 3 of `arXiv:2107.08276`:

1. **Submultiplicativity**: `cantorNorm_submultiplicative` and `cantorNorm_le_pow` for the
   restricted discrete Fourier transform norms `r_k = ‖P_{C_k} F_{M^k} P_{C_k}‖`.
2. **Level-1 restricted DFT matrix and Gram matrix**: `alphabetDFTMatrix`, its entrywise
   description, symmetry, agreement of Euclidean operator norm with
   `Fourier.discreteCantorNorm M Ac 1`, exponential sums `alphabetExpSum`, and the Gram matrix
   entry formula `alphabetDFTMatrix_mul_conjTranspose_apply` (including diagonal value
   `Ac.card / M`).
3. **Square-root cancellation for random alphabets**: vanishing uniform expectation
   `alphabetExpectation_expSum_eq_zero` for non-multiples of `M`, Lipschitz norm bound
   `finLipschitzNorm_expSum_le_one`, and the repaired exponential concentration bound
   `exists_good_alphabet_expSum`.
4. **Sharpness counterexample for divisibility**: `counterexample_prop_exp_dvd` showing that the
   hypothesis `¬ ((M : ℤ) ∣ m)` cannot be weakened to `m ≠ 0`.

## Main declarations

* `Papers.arxiv_2107_08276.cantorNorm_submultiplicative`,
  `Papers.arxiv_2107_08276.cantorNorm_le_pow`
* `Papers.arxiv_2107_08276.alphabetDFTMatrix`,
  `Papers.arxiv_2107_08276.alphabetDFTMatrix_def`,
  `Papers.arxiv_2107_08276.alphabetDFTMatrix_apply`,
  `Papers.arxiv_2107_08276.alphabetDFTMatrix_transpose`,
  `Papers.arxiv_2107_08276.norm_alphabetDFTMatrix_eq_discreteCantorNorm_one`
* `Papers.arxiv_2107_08276.alphabetExpSum`, `Papers.arxiv_2107_08276.alphabetExpSum_def`,
  `Papers.arxiv_2107_08276.alphabetExpSum_zero`,
  `Papers.arxiv_2107_08276.alphabetExpSum_of_dvd`,
  `Papers.arxiv_2107_08276.alphabetDFTMatrix_mul_conjTranspose_apply`,
  `Papers.arxiv_2107_08276.alphabetDFTMatrix_mul_conjTranspose_diag`
* `Papers.arxiv_2107_08276.alphabetExpectation_expSum_eq_zero`,
  `Papers.arxiv_2107_08276.norm_alphabetExpSum_sub_le_dist`,
  `Papers.arxiv_2107_08276.finLipschitzNorm_expSum_le_one`
* `Papers.arxiv_2107_08276.exists_good_alphabet_expSum`,
  `Papers.arxiv_2107_08276.counterexample_prop_exp_dvd`

## Source correspondence

* `main.tex` (`arXiv:2107.08276`, Section 3 first half):
  * `\label{prop:subm}`, `\label{eq:sub}`:
    `Papers.arxiv_2107_08276.cantorNorm_submultiplicative`,
    `Papers.arxiv_2107_08276.cantorNorm_le_pow`.
  * Matrix `\mathcal{M}(\mathcal{A})` and Gram entries `F_{jk}(\mathcal{A})`:
    `Papers.arxiv_2107_08276.alphabetDFTMatrix`,
    `Papers.arxiv_2107_08276.norm_alphabetDFTMatrix_eq_discreteCantorNorm_one`,
    `Papers.arxiv_2107_08276.alphabetExpSum`,
    `Papers.arxiv_2107_08276.alphabetDFTMatrix_mul_conjTranspose_apply`,
    `Papers.arxiv_2107_08276.alphabetDFTMatrix_mul_conjTranspose_diag`.
  * `\label{prop:exp}` (repaired with `¬ ((M : ℤ) ∣ m)`):
    `Papers.arxiv_2107_08276.alphabetExpectation_expSum_eq_zero`,
    `Papers.arxiv_2107_08276.finLipschitzNorm_expSum_le_one`,
    `Papers.arxiv_2107_08276.exists_good_alphabet_expSum`.

## Formalization notes

* **Proposition `\label{prop:exp}` divisibility hypothesis**: The source statement assumes only
  `m ∈ ℤ \ {0}`, whereas the geometric sum `∑_{j=0}^{M-1} exp(2π i m j / M)` vanishes if and only
  if `M` does not divide `m` (and equals `M` whenever `M ∣ m`). In the subsequent proof of the
  main theorem, `\label{prop:exp}` is only invoked for `m ∈ {-M + 1, ..., -1, 1, ..., M - 1}`,
  where `M ∤ m` automatically holds. Here `exists_good_alphabet_expSum` adds the exact hypothesis
  `¬ ((M : ℤ) ∣ m)`, and `counterexample_prop_exp_dvd` disproves the unguarded `m ≠ 0` statement
  at `M = 26`, `A = 25`, `L = 4`, `m = 26`.
-/

@[expose] public section

namespace Papers.arxiv_2107_08276

open Fourier
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### 1. Submultiplicativity of Restricted Cantor DFT Norms -/

section Submultiplicativity

/-- **Submultiplicativity of discrete Cantor DFT norms**: for `1 ≤ M` and all `k₁, k₂ : ℕ`,
`discreteCantorNorm M Ac (k₁ + k₂) ≤ discreteCantorNorm M Ac k₁ * discreteCantorNorm M Ac k₂`. -/
theorem cantorNorm_submultiplicative {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) (k₁ k₂ : ℕ) :
    discreteCantorNorm M Ac (k₁ + k₂) ≤
      discreteCantorNorm M Ac k₁ * discreteCantorNorm M Ac k₂ :=
  discreteCantorNorm_add_le hM Ac k₁ k₂

/-- Power upper bound `r_k ≤ r_1 ^ k` for `1 ≤ M`. -/
theorem cantorNorm_le_pow {M : ℕ} (hM : 1 ≤ M) (Ac : Finset (Fin M)) (k : ℕ) :
    discreteCantorNorm M Ac k ≤ discreteCantorNorm M Ac 1 ^ k :=
  discreteCantorNorm_le_pow hM Ac k

end Submultiplicativity

/-! ### 2. Level-1 Restricted DFT Matrix and Gram Matrix Entries -/

section LevelOneMatrix

/-- The level-1 restricted unitary DFT matrix `M(Ac) = P_Ac F_M P_Ac` on `Fin M`. -/
noncomputable def alphabetDFTMatrix (M : ℕ) (Ac : Finset (Fin M)) : Matrix (Fin M) (Fin M) ℂ :=
  finsetIndicatorMatrix Ac * Matrix.unitaryDFT1D M * finsetIndicatorMatrix Ac

/-- Definitional unfolding of `Papers.arxiv_2107_08276.alphabetDFTMatrix`. -/
theorem alphabetDFTMatrix_def (M : ℕ) (Ac : Finset (Fin M)) :
    alphabetDFTMatrix M Ac =
      finsetIndicatorMatrix Ac * Matrix.unitaryDFT1D M * finsetIndicatorMatrix Ac := rfl

/-- Entrywise formula for `Papers.arxiv_2107_08276.alphabetDFTMatrix`. -/
@[simp, grind =]
theorem alphabetDFTMatrix_apply (M : ℕ) (Ac : Finset (Fin M)) (j l : Fin M) :
    alphabetDFTMatrix M Ac j l =
      if j ∈ Ac ∧ l ∈ Ac then Matrix.unitaryDFT1D M j l else 0 := by
  rw [alphabetDFTMatrix_def, finsetIndicatorMatrix_def, Matrix.mul_assoc, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  by_cases hj : j ∈ Ac <;> by_cases hl : l ∈ Ac <;> simp [hj, hl]

/-- The level-1 restricted DFT matrix `Papers.arxiv_2107_08276.alphabetDFTMatrix` is symmetric. -/
@[simp]
theorem alphabetDFTMatrix_transpose (M : ℕ) (Ac : Finset (Fin M)) :
    (alphabetDFTMatrix M Ac)ᵀ = alphabetDFTMatrix M Ac := by
  ext j l
  rw [Matrix.transpose_apply, alphabetDFTMatrix_apply, alphabetDFTMatrix_apply]
  by_cases hj : j ∈ Ac <;> by_cases hl : l ∈ Ac
  · simp only [hj, hl, and_self, ↓reduceIte]
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (Matrix.unitaryDFT1D_transpose M) j) l
  · simp [hj, hl]
  · simp [hj, hl]
  · simp [hj, hl]

/-- The Euclidean operator norm of `Papers.arxiv_2107_08276.alphabetDFTMatrix M Ac` equals
`Fourier.discreteCantorNorm M Ac 1` for `1 ≤ M`. -/
theorem norm_alphabetDFTMatrix_eq_discreteCantorNorm_one {M : ℕ} (hM : 1 ≤ M)
    (Ac : Finset (Fin M)) :
    ‖alphabetDFTMatrix M Ac‖ = discreteCantorNorm M Ac 1 := by
  let e : Fin (M ^ 1) ≃ Fin M := finCongr (pow_one M)
  have hentry : ∀ i j : Fin (M ^ 1),
      discreteCantorDFT M Ac 1 i j = alphabetDFTMatrix M Ac (e i) (e j) := fun i j ↦ by
    rw [discreteCantorDFT_apply, alphabetDFTMatrix_apply]
    have hi : i ∈ discreteCantorSet M Ac 1 ↔ e i ∈ Ac := by
      have heq : (⟨i.val, by simpa using i.isLt⟩ : Fin M) = e i := Fin.ext rfl
      simpa [heq] using mem_discreteCantorSet_one_iff hM Ac i
    have hj : j ∈ discreteCantorSet M Ac 1 ↔ e j ∈ Ac := by
      have heq : (⟨j.val, by simpa using j.isLt⟩ : Fin M) = e j := Fin.ext rfl
      simpa [heq] using mem_discreteCantorSet_one_iff hM Ac j
    by_cases hmem : e i ∈ Ac ∧ e j ∈ Ac
    · have hmem' : i ∈ discreteCantorSet M Ac 1 ∧ j ∈ discreteCantorSet M Ac 1 :=
        ⟨hi.mpr hmem.1, hj.mpr hmem.2⟩
      simp only [hmem, hmem', Matrix.unitaryDFT1D_apply]
      simp [e]
    · have hmem' : ¬ (i ∈ discreteCantorSet M Ac 1 ∧ j ∈ discreteCantorSet M Ac 1) :=
        fun h ↦ hmem ⟨hi.mp h.1, hj.mp h.2⟩
      simp [hmem, hmem']
  let U : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin (M ^ 1)) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).toContinuousLinearEquiv.toContinuousLinearMap
  have hU_norm : ∀ x : EuclideanSpace ℂ (Fin M), ‖U x‖ = ‖x‖ := fun x ↦
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e.symm).norm_map x
  let V : EuclideanSpace ℂ (Fin (M ^ 1)) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).toContinuousLinearEquiv.toContinuousLinearMap
  have hV_norm : ∀ y : EuclideanSpace ℂ (Fin (M ^ 1)), ‖V y‖ = ‖y‖ := fun y ↦
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).norm_map y
  let T₁ := Matrix.toEuclideanCLM (n := Fin M) (𝕜 := ℂ) (alphabetDFTMatrix M Ac)
  let T₂ := Matrix.toEuclideanCLM (n := Fin (M ^ 1)) (𝕜 := ℂ) (discreteCantorDFT M Ac 1)
  have hconj : ∀ x : EuclideanSpace ℂ (Fin M), T₁ x = V (T₂ (U x)) := fun x ↦ by
    ext j
    simp only [T₁, T₂, V, U, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.piLpCongrLeft_apply]
    change ∑ l : Fin M, alphabetDFTMatrix M Ac j l * x.ofLp l =
      ∑ l : Fin (M ^ 1), discreteCantorDFT M Ac 1 (e.symm j) l * x.ofLp (e l)
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hentry]
    simp
  rw [discreteCantorNorm_def, ← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun x ↦ ?_
    rw [hconj x, hV_norm]
    calc ‖T₂ (U x)‖ ≤ ‖T₂‖ * ‖U x‖ := T₂.le_opNorm (U x)
      _ = ‖T₂‖ * ‖x‖ := by rw [hU_norm]
  · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun y ↦ ?_
    have hinv : U (V y) = y := by
      ext i
      simp [U, V, LinearIsometryEquiv.piLpCongrLeft_apply]
    have hnorm_eq : ‖T₂ y‖ = ‖T₁ (V y)‖ := by
      rw [hconj (V y), hinv, hV_norm]
    rw [hnorm_eq]
    calc ‖T₁ (V y)‖ ≤ ‖T₁‖ * ‖V y‖ := T₁.le_opNorm (V y)
      _ = ‖T₁‖ * ‖y‖ := by rw [hV_norm]

/-- Exponential sum `∑_{l ∈ Ac} exp(2π i m l / M)` over an alphabet `Ac : Finset (Fin M)` at
frequency `m : ℤ`. -/
noncomputable def alphabetExpSum (M : ℕ) (m : ℤ) (Ac : Finset (Fin M)) : ℂ :=
  ∑ l ∈ Ac, Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (l.val : ℂ) / (M : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2107_08276.alphabetExpSum`. -/
theorem alphabetExpSum_def (M : ℕ) (m : ℤ) (Ac : Finset (Fin M)) :
    alphabetExpSum M m Ac =
      ∑ l ∈ Ac, Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (l.val : ℂ) / (M : ℂ)) := rfl

/-- At frequency `m = 0`, `Papers.arxiv_2107_08276.alphabetExpSum` equals `Ac.card`. -/
@[simp, grind =]
theorem alphabetExpSum_zero (M : ℕ) (Ac : Finset (Fin M)) :
    alphabetExpSum M 0 Ac = (Ac.card : ℂ) := by
  simp [alphabetExpSum_def]

/-- Whenever `(M : ℤ) ∣ m` with `1 ≤ M`, every term in `alphabetExpSum` equals `1`, so the
sum equals `Ac.card`. -/
theorem alphabetExpSum_of_dvd {M : ℕ} (hM : 1 ≤ M) {m : ℤ} (hdvd : (M : ℤ) ∣ m)
    (Ac : Finset (Fin M)) :
    alphabetExpSum M m Ac = (Ac.card : ℂ) := by
  rcases hdvd with ⟨q, rfl⟩
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [alphabetExpSum_def]
  have hterm : ∀ l ∈ Ac,
      Complex.exp (2 * ↑Real.pi * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) * (l.val : ℂ) / (M : ℂ)) =
        (1 : ℂ) := fun l _ ↦ by
    have harg :
        2 * ↑Real.pi * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) * (l.val : ℂ) / (M : ℂ) =
          ((q * (l.val : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      field_simp [hMne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Entrywise formula for the Gram matrix `M(Ac) * M(Ac)ᴴ`:
`(M(Ac) * M(Ac)ᴴ)_{j, k} = M⁻¹ * alphabetExpSum M (k - j) Ac` for `j, k ∈ Ac`, and `0`
otherwise. -/
theorem alphabetDFTMatrix_mul_conjTranspose_apply {M : ℕ} (Ac : Finset (Fin M))
    (j k : Fin M) :
    (alphabetDFTMatrix M Ac * (alphabetDFTMatrix M Ac)ᴴ) j k =
      if j ∈ Ac ∧ k ∈ Ac then
        (M : ℂ)⁻¹ * alphabetExpSum M ((k.val : ℤ) - (j.val : ℤ)) Ac
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, alphabetDFTMatrix_apply]
  by_cases hjk : j ∈ Ac ∧ k ∈ Ac
  · rcases hjk with ⟨hj, hk⟩
    simp only [hj, hk, true_and, and_self, ↓reduceIte]
    have hterm : ∀ l : Fin M,
        (if l ∈ Ac then Matrix.unitaryDFT1D M j l else 0) *
          star (if l ∈ Ac then Matrix.unitaryDFT1D M k l else 0) =
        if l ∈ Ac then
          (M : ℂ)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I *
            (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (l.val : ℂ) / (M : ℂ))
        else 0 := fun l ↦ by
      by_cases hl : l ∈ Ac
      · simp only [hl, ↓reduceIte, Matrix.unitaryDFT1D_apply, star_mul', Complex.star_def,
          map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
        have hsqrt_sq : (Real.sqrt (M : ℝ) : ℂ)⁻¹ * (Real.sqrt (M : ℝ) : ℂ)⁻¹ = (M : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg M),
            Complex.ofReal_natCast]
        have hconj :
            (starRingEnd ℂ) (-(2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (l.val : ℂ) / (M : ℂ))) =
              2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (l.val : ℂ) / (M : ℂ) := by
          simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
            map_natCast]
          ring
        rw [hconj]
        calc (Real.sqrt (M : ℝ) : ℂ)⁻¹ *
              Complex.exp (-(2 * ↑Real.pi * Complex.I * (j.val : ℂ) * (l.val : ℂ) / (M : ℂ))) *
              ((Real.sqrt (M : ℝ) : ℂ)⁻¹ *
                Complex.exp (2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (l.val : ℂ) / (M : ℂ)))
            = ((Real.sqrt (M : ℝ) : ℂ)⁻¹ * (Real.sqrt (M : ℝ) : ℂ)⁻¹) *
                (Complex.exp (-(2 * ↑Real.pi * Complex.I * (j.val : ℂ) * (l.val : ℂ) / (M : ℂ))) *
                  Complex.exp
                    (2 * ↑Real.pi * Complex.I * (k.val : ℂ) * (l.val : ℂ) / (M : ℂ))) := by
              ring
          _ = (M : ℂ)⁻¹ * Complex.exp (2 * ↑Real.pi * Complex.I *
                (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (l.val : ℂ) / (M : ℂ)) := by
              rw [hsqrt_sq, ← Complex.exp_add]
              congr 2
              push_cast
              ring
      · simp [hl]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, alphabetExpSum_def]
  · simp only [hjk, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hj : j ∈ Ac
    · have hk : k ∉ Ac := fun hk ↦ hjk ⟨hj, hk⟩
      simp [hk]
    · simp [hj]

/-- Diagonal entries of the Gram matrix `M(Ac) * M(Ac)ᴴ` for `j ∈ Ac` equal `Ac.card / M`. -/
theorem alphabetDFTMatrix_mul_conjTranspose_diag {M : ℕ} (Ac : Finset (Fin M))
    {j : Fin M} (hj : j ∈ Ac) :
    (alphabetDFTMatrix M Ac * (alphabetDFTMatrix M Ac)ᴴ) j j = (Ac.card : ℂ) / (M : ℂ) := by
  rw [alphabetDFTMatrix_mul_conjTranspose_apply Ac j j]
  simp [hj, div_eq_inv_mul]

end LevelOneMatrix

/-! ### 3. Expectation, Lipschitz Norm, and Concentration of Exponential Sums -/

section ExponentialSumConcentration

/-- Geometric-sum orthogonality over `Fin M`: when `1 ≤ M` and `¬ ((M : ℤ) ∣ m)`, the full
root-of-unity sum `∑ l : Fin M, exp(2π i m l / M)` vanishes. -/
private lemma sum_exp_fin_eq_zero_of_not_dvd {M : ℕ} (hM : 1 ≤ M) {m : ℤ}
    (hndvd : ¬ ((M : ℤ) ∣ m)) :
    ∑ l : Fin M, Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (l.val : ℂ) / (M : ℂ)) = 0 := by
  set ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) / (M : ℂ))
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hζ_ne : ζ ≠ 1 := by
    intro heq
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hdiv : (m : ℂ) / (M : ℂ) = (n : ℂ) :=
      mul_right_cancel₀ h2piI ((show 2 * ↑Real.pi * Complex.I * (m : ℂ) / (M : ℂ) =
        ((m : ℂ) / (M : ℂ)) * (2 * ↑Real.pi * Complex.I) by ring).symm.trans hn)
    have hmulC : (m : ℂ) = (n : ℂ) * (M : ℂ) := by
      rw [← hdiv, div_mul_cancel₀ _ hMne]
    have hmulZ : m = n * (M : ℤ) := by
      exact_mod_cast congrArg Complex.re hmulC
    exact hndvd ⟨n, by linarith⟩
  have hpow : ζ ^ M = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (M : ℂ) * (2 * ↑Real.pi * Complex.I * (m : ℂ) / (M : ℂ)) =
        (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      field_simp [hMne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hsum :
      (∑ l : Fin M, Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (l.val : ℂ) / (M : ℂ))) =
        ∑ l ∈ Finset.range M, ζ ^ l := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hsum, geom_sum_eq hζ_ne, hpow, sub_self, zero_div]

/-- Number of alphabets in `Alphabet M A` containing a fixed digit `l : Fin M` equals
`(M - 1).choose (A - 1)` when `1 ≤ A`. -/
private lemma card_filter_mem_alphabet {M A : ℕ} (hA : 1 ≤ A) (l : Fin M) :
    (Finset.univ.filter fun a : Alphabet M A ↦ l ∈ a.val).card = (M - 1).choose (A - 1) := by
  let S : Finset (Finset (Fin M)) := (Finset.univ.erase l).powersetCard (A - 1)
  let e : {a : Alphabet M A // l ∈ a.val} ≃ S :=
    { toFun := fun ⟨a, hl⟩ ↦
        ⟨a.val.erase l, Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase l (Finset.subset_univ _),
            by rw [Finset.card_erase_of_mem hl, a.card_eq]⟩⟩
      invFun := fun ⟨t, ht⟩ ↦
        have ht_sub : t ⊆ Finset.univ.erase l := (Finset.mem_powersetCard.mp ht).1
        have ht_card : t.card = A - 1 := (Finset.mem_powersetCard.mp ht).2
        have hl_not : l ∉ t := fun h ↦ (Finset.mem_erase.mp (ht_sub h)).1 rfl
        have hcard : (insert l t).card = A := by
          rw [Finset.card_insert_of_notMem hl_not, ht_card]
          omega
        ⟨⟨insert l t, hcard⟩, Finset.mem_insert_self l t⟩
      left_inv := fun ⟨a, hl⟩ ↦ by
        apply Subtype.ext
        apply Alphabet.ext
        exact Finset.insert_erase hl
      right_inv := fun ⟨t, ht⟩ ↦ by
        apply Subtype.ext
        have hl_not : l ∉ t := fun h ↦
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ht).1 h)).1 rfl
        exact Finset.erase_insert hl_not }
  calc (Finset.univ.filter fun a : Alphabet M A ↦ l ∈ a.val).card
      = Fintype.card {a : Alphabet M A // l ∈ a.val} := (Fintype.card_subtype _).symm
    _ = Fintype.card S := Fintype.card_congr e
    _ = S.card := Fintype.card_coe S
    _ = (M - 1).choose (A - 1) := by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ l),
          Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ M`, `1 ≤ A`, and `m : ℤ` not divisible by `M`, the uniform expectation of
`a ↦ alphabetExpSum M m a.val` over `Alphabet M A` vanishes. -/
theorem alphabetExpectation_expSum_eq_zero {M A : ℕ} (hM : 1 ≤ M) (hA : 1 ≤ A)
    {m : ℤ} (hndvd : ¬ ((M : ℤ) ∣ m)) :
    alphabetExpectation (fun a : Alphabet M A ↦ alphabetExpSum M m a.val) = 0 := by
  let e : Fin M → ℂ :=
    fun l ↦ Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (l.val : ℂ) / (M : ℂ))
  have hsum : ∑ a : Alphabet M A, alphabetExpSum M m a.val =
      (((M - 1).choose (A - 1) : ℕ) : ℂ) * ∑ l : Fin M, e l := by
    have hrew : ∀ a : Alphabet M A,
        alphabetExpSum M m a.val = ∑ l : Fin M, if l ∈ a.val then e l else 0 := fun a ↦ by
      rw [alphabetExpSum_def, Finset.sum_ite_mem, Finset.univ_inter]
    simp_rw [hrew]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_filter_mem_alphabet hA l, nsmul_eq_mul]
  rw [alphabetExpectation_def, hsum, sum_exp_fin_eq_zero_of_not_dvd hM hndvd, mul_zero,
    zero_div]

/-- Pointwise Lipschitz bound `‖alphabetExpSum M m a₁.val - alphabetExpSum M m a₂.val‖ ≤ dist a₁ a₂`
on `Alphabet M A`. -/
theorem norm_alphabetExpSum_sub_le_dist (M A : ℕ) (m : ℤ) (a₁ a₂ : Alphabet M A) :
    ‖alphabetExpSum M m a₁.val - alphabetExpSum M m a₂.val‖ ≤ dist a₁ a₂ := by
  let e : Fin M → ℂ :=
    fun l ↦ Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (l.val : ℂ) / (M : ℂ))
  have hnorm_e : ∀ l : Fin M, ‖e l‖ = 1 := fun l ↦ by
    dsimp [e]
    rw [show 2 * ↑Real.pi * Complex.I * (m : ℂ) * (l.val : ℂ) / (M : ℂ) =
        ((2 * Real.pi * (m : ℝ) * (l.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hsplit₁ : ∑ l ∈ a₁.val, e l = ∑ l ∈ a₁.val \ a₂.val, e l + ∑ l ∈ a₁.val ∩ a₂.val, e l := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter a₁.val a₂.val), Finset.sdiff_union_inter]
  have hsplit₂ : ∑ l ∈ a₂.val, e l = ∑ l ∈ a₂.val \ a₁.val, e l + ∑ l ∈ a₁.val ∩ a₂.val, e l := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter a₂.val a₁.val),
      Finset.sdiff_union_inter]
  have hdiff : alphabetExpSum M m a₁.val - alphabetExpSum M m a₂.val =
      (∑ l ∈ a₁.val \ a₂.val, e l) - (∑ l ∈ a₂.val \ a₁.val, e l) := by
    rw [alphabetExpSum_def, alphabetExpSum_def]
    change (∑ l ∈ a₁.val, e l) - (∑ l ∈ a₂.val, e l) = _
    rw [hsplit₁, hsplit₂]
    ring
  rw [hdiff, dist_alphabet_eq_sdiff_add_sdiff]
  calc ‖(∑ l ∈ a₁.val \ a₂.val, e l) - (∑ l ∈ a₂.val \ a₁.val, e l)‖
      ≤ ‖∑ l ∈ a₁.val \ a₂.val, e l‖ + ‖∑ l ∈ a₂.val \ a₁.val, e l‖ := norm_sub_le _ _
    _ ≤ (∑ l ∈ a₁.val \ a₂.val, ‖e l‖) + (∑ l ∈ a₂.val \ a₁.val, ‖e l‖) :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ = ((a₁.val \ a₂.val).card : ℝ) + ((a₂.val \ a₁.val).card : ℝ) := by
        simp [hnorm_e]

/-- The finite-space Lipschitz norm of `a ↦ alphabetExpSum M m a.val` on `Alphabet M A` is at most
`1`. -/
theorem finLipschitzNorm_expSum_le_one (M A : ℕ) (m : ℤ) :
    finLipschitzNorm (fun a : Alphabet M A ↦ alphabetExpSum M m a.val) ≤ 1 := by
  refine (finLipschitzNorm_le_iff zero_le_one).mpr fun a₁ a₂ ↦ ?_
  rw [one_mul]
  exact norm_alphabetExpSum_sub_le_dist M A m a₁ a₂

/-- **Square-root cancellation for exponential sums over random alphabets**: for `0 < A ≤ M`,
`0 < L`, and `m : ℤ` with `¬ ((M : ℤ) ∣ m)`, there exists a set `Gb ⊆ Alphabet M A` of complement
probability at most `2 * exp (-L ^ 2 / 16)` on which
`‖alphabetExpSum M m a.val‖ ≤ L * √A`. -/
theorem exists_good_alphabet_expSum {M A : ℕ} (hA : 0 < A) (hAM : A ≤ M)
    {L : ℝ} (hL : 0 < L) {m : ℤ} (hndvd : ¬ ((M : ℤ) ∣ m)) :
    ∃ Gb : Set (Alphabet M A),
      alphabetProb (Set.univ \ Gb) ≤ 2 * Real.exp (-L ^ 2 / 16) ∧
        ∀ a ∈ Gb, ‖alphabetExpSum M m a.val‖ ≤ L * Real.sqrt (A : ℝ) := by
  let F : Alphabet M A → ℂ := fun a ↦ alphabetExpSum M m a.val
  let Gb : Set (Alphabet M A) := {a : Alphabet M A | ‖F a‖ ≤ L * Real.sqrt (A : ℝ)}
  refine ⟨Gb, ?_, fun _ ha ↦ ha⟩
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have ht : 0 < L * Real.sqrt (A : ℝ) := mul_pos hL (Real.sqrt_pos.mpr hApos)
  have hmean : alphabetExpectation F = 0 :=
    alphabetExpectation_expSum_eq_zero (by omega) hA hndvd
  have hsub :
      Set.univ \ Gb ⊆
        {a : Alphabet M A | L * Real.sqrt (A : ℝ) ≤ ‖F a - alphabetExpectation F‖} := by
    intro a ha
    have hnot : ¬ ‖F a‖ ≤ L * Real.sqrt (A : ℝ) := ha.2
    simp only [Set.mem_ofPred_eq, hmean, sub_zero]
    linarith
  set lip : ℝ := finLipschitzNorm F
  have hlip_nonneg : 0 ≤ lip := finLipschitzNorm_nonneg F
  have hlip_le : lip ≤ 1 := finLipschitzNorm_expSum_le_one M A m
  rcases hlip_nonneg.eq_or_lt with hlip0 | hlip_pos
  · have hconst : ∀ a₁ a₂ : Alphabet M A, F a₁ = F a₂ :=
      finLipschitzNorm_eq_zero_iff.mp hlip0.symm
    obtain ⟨a₀⟩ := Alphabet.nonempty_of_le hAM
    have hF0 : ∀ a : Alphabet M A, F a = 0 := fun a ↦ by
      have havg : alphabetExpectation F = F a₀ := by
        rw [show F = fun _ : Alphabet M A ↦ F a₀ from funext fun b ↦ hconst b a₀]
        exact alphabetExpectation_const hAM (F a₀)
      rw [hconst a a₀, ← havg, hmean]
    have hempty : Set.univ \ Gb = ∅ := by
      ext a
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_empty_iff_false, iff_false,
        not_not, Gb, Set.mem_ofPred_eq, hF0 a, norm_zero]
      exact ht.le
    rw [hempty, alphabetProb_empty]
    positivity
  · have hconc := concentration_alphabet_space hA hAM F ht
    refine (alphabetProb_mono hsub).trans (hconc.trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have ht_sq : (L * Real.sqrt (A : ℝ)) ^ 2 = L ^ 2 * (A : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hApos.le]
    have hden_pos : 0 < 16 * (A : ℝ) * lip ^ 2 := by positivity
    have hden_le : 16 * (A : ℝ) * lip ^ 2 ≤ 16 * (A : ℝ) := by
      have hlip_sq : lip ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hdiv : L ^ 2 / 16 ≤ (L * Real.sqrt (A : ℝ)) ^ 2 / (16 * (A : ℝ) * lip ^ 2) := by
      rw [ht_sq, show L ^ 2 / 16 = (L ^ 2 * (A : ℝ)) / (16 * (A : ℝ)) by
        field_simp [hApos.ne']]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    rw [neg_div, neg_div]
    linarith

end ExponentialSumConcentration

/-! ### 4. Divisibility Sharpness Counterexample -/

section DivisibilityCounterexample

/-- Concrete counterexample showing that the hypothesis `¬ ((M : ℤ) ∣ m)` in
`exists_good_alphabet_expSum` cannot be relaxed to `m ≠ 0`: at `M = 26`, `A = 25`,
`L = 4`, and `m = 26`, every alphabet has `‖alphabetExpSum 26 26 a.val‖ = 25 > 20 = 4 * √25`,
forcing `Gb = ∅` and the contradiction `1 ≤ 2 * exp (-1)`. -/
theorem counterexample_prop_exp_dvd :
    ¬ ∃ Gb : Set (Alphabet 26 25),
      alphabetProb (Set.univ \ Gb) ≤ 2 * Real.exp (-(4 : ℝ) ^ 2 / 16) ∧
        ∀ a ∈ Gb, ‖alphabetExpSum 26 (26 : ℤ) a.val‖ ≤ 4 * Real.sqrt (25 : ℝ) := by
  rintro ⟨Gb, hprob, hbound⟩
  have hsqrt25 : Real.sqrt (25 : ℝ) = 5 := by
    rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hGb_empty : Gb = ∅ := by
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    have hle := hbound a ha
    have hsum : alphabetExpSum 26 (26 : ℤ) a.val = (25 : ℂ) := by
      rw [alphabetExpSum_of_dvd (M := 26) (by norm_num) (dvd_refl (26 : ℤ)) a.val, a.card_eq]
      norm_num
    rw [hsum, hsqrt25] at hle
    norm_num at hle
  rw [hGb_empty, Set.sdiff_empty, alphabetProb_univ (by omega : 25 ≤ 26)] at hprob
  have hexp_simp : -(4 : ℝ) ^ 2 / 16 = -1 := by norm_num
  rw [hexp_simp, Real.exp_neg] at hprob
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by
    have h1 := Real.exp_one_gt_d9
    linarith
  have hmul := mul_le_mul_of_nonneg_right hprob (Real.exp_pos 1).le
  rw [one_mul, mul_assoc, inv_mul_cancel₀ (Real.exp_pos 1).ne', mul_one] at hmul
  linarith

end DivisibilityCounterexample

end Papers.arxiv_2107_08276
