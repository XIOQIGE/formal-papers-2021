module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Schmidt, "A determinant of the
   Artin-Hasse exponential coefficients", arXiv:2106.06084, https://arxiv.org/abs/2106.06084.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06084.CycleTypeExpansion
public import Papers.arxiv_2106_06084.TonneTableaux

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convolution Determinant Reduction and Binomial–$p$-Element Evaluation

This module formalizes the first part of Section 4 (`\section{The Determinant}`, lines 353–436)
of Matthew Schmidt, *A determinant of the Artin-Hasse
exponential coefficients* (`arXiv:2106.06084v1`), proved under standard Lean axioms.

Combining a lower-triangular convolution determinant factorization over any commutative ring with
the cycle-type binomial expansion $h_n = \sum_{k=0}^{\lfloor n/p \rfloor} \binom{n}{k p} C_k$
(`CycleTypeExpansion`) and Tonne's staircase Young-tableau determinant evaluation
(`TonneTableaux`), we establish:
1. Lemma 4.1: `det_lowerConv_eq_det_mul_prod` and
   `det_sum_Icc_eq_det_mul_prod`.
2. Proposition 4.2: `scaled_artinHasseUInt_eq_sum_range`,
   `det_scaled_artinHasseUInt_eq`, `det_scaled_artinHasseUInt_eq_transposed`, and
   `det_scaled_artinHasseUInt_eq_of_pos`.
3. Corollary 4.3: `det_choose_mul_pElementCount_eq_det_choose` and
   `det_choose_mul_pElementCount_eq_det_choose_int`.
4. Theorem 4.4: `det_choose_mul_pElementCount_eq_pow_mul_card`,
   `det_choose_mul_pElementCount_eq_card_staircaseTableau`,
   `det_choose_mul_pElementCount_eq_pow_sum_rat`, `det_choose_mul_pElementCount_eq_pow_sum`, and
   positivity `det_scaled_artinHasseUInt_pos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_06084

open scoped Finset

/-! ### 1. Lower-triangular convolution determinant identity -/

private lemma reflectBelow_involutive {ℓ : ℕ} (i : Fin ℓ) :
    Function.Involutive
      (fun k : Fin ℓ ↦ if hk : k.1 ≤ i.1 then ⟨i.1 - k.1, by omega⟩ else k) := by
  intro k; dsimp only
  by_cases hk : k.1 ≤ i.1
  · have hk' : i.1 - k.1 ≤ i.1 := Nat.sub_le i.1 k.1
    rw [dite_eq_left hk]
    dsimp only
    rw [dite_eq_left hk']
    exact Fin.ext (by dsimp; omega)
  · rw [dite_eq_right hk, dite_eq_right hk]

private def reflectBelowEquiv {ℓ : ℕ} (i : Fin ℓ) : Fin ℓ ≃ Fin ℓ :=
  (reflectBelow_involutive i).toPerm

/-- Lower-triangular convolution determinant identity over any commutative ring `R`: for `1 ≤ ℓ`
and matrices `E, X : Fin ℓ → Fin ℓ → R`, the determinant of the matrix with `(i, j)`-entry
`∑_{k ≤ i} E j (i - k) * X i k` equals `(Matrix.of E).det * ∏ i, X i 0`. -/
theorem det_lowerConv_eq_det_mul_prod {R : Type*} [CommRing R] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (E X : Fin ℓ → Fin ℓ → R) :
    (Matrix.of fun i j : Fin ℓ ↦
      ∑ k : Fin ℓ, if hk : k.1 ≤ i.1 then E j ⟨i.1 - k.1, by omega⟩ * X i k else 0).det =
      (Matrix.of E).det * ∏ i : Fin ℓ, X i ⟨0, hℓ⟩ := by
  let L : Matrix (Fin ℓ) (Fin ℓ) R :=
    Matrix.of fun i v : Fin ℓ ↦ if hv : v.1 ≤ i.1 then X i ⟨i.1 - v.1, by omega⟩ else 0
  have hfac :
      (Matrix.of fun i j : Fin ℓ ↦
        ∑ k : Fin ℓ, if hk : k.1 ≤ i.1 then E j ⟨i.1 - k.1, by omega⟩ * X i k else 0) =
        L * (Matrix.of E).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, L]
    refine Fintype.sum_equiv (reflectBelowEquiv i) _
      (fun v : Fin ℓ ↦
        (if hv : v.1 ≤ i.1 then X i ⟨i.1 - v.1, by omega⟩ else 0) * E j v) fun k ↦ ?_
    change (if hk : k.1 ≤ i.1 then E j ⟨i.1 - k.1, by omega⟩ * X i k else 0) =
      (if hv : (if hk : k.1 ≤ i.1 then (⟨i.1 - k.1, by omega⟩ : Fin ℓ) else k).1 ≤ i.1 then
        X i ⟨i.1 - (if hk : k.1 ≤ i.1 then (⟨i.1 - k.1, by omega⟩ : Fin ℓ) else k).1, by omega⟩
      else 0) * E j (if hk : k.1 ≤ i.1 then ⟨i.1 - k.1, by omega⟩ else k)
    by_cases hk : k.1 ≤ i.1
    · have hk' : i.1 - k.1 ≤ i.1 := Nat.sub_le i.1 k.1
      have hsub : (⟨i.1 - (i.1 - k.1), by omega⟩ : Fin ℓ) = k := Fin.ext (by dsimp; omega)
      simp only [dite_eq_left hk, dite_eq_left hk', hsub, mul_comm]
    · simp only [dite_eq_right hk, zero_mul]
  have hLower : L.IsLowerTriangular := fun i v hiv ↦
    dite_eq_right (by have : i.1 < v.1 := hiv; omega : ¬ v.1 ≤ i.1)
  have hdetL : L.det = ∏ i : Fin ℓ, X i ⟨0, hℓ⟩ := by
    rw [Matrix.det_of_isLowerTriangular L hLower]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [L, Matrix.of_apply, dite_eq_left (le_rfl : i.1 ≤ i.1)]
    exact congrArg (X i) (Fin.ext (by dsimp; omega))
  rw [hfac, Matrix.det_mul, hdetL, Matrix.det_transpose, mul_comm]

/-- 1-indexed lower-triangular convolution determinant identity over any commutative ring `R`: if
`E j m = 0` whenever `m < 1`, then
`det (∑ k ∈ Icc 1 ℓ, E j (i - k + 1) * X i k)_{1 ≤ i, j ≤ ℓ} = det (E j k) * ∏ i, X i 1`. -/
theorem det_sum_Icc_eq_det_mul_prod {R : Type*} [CommRing R] (ℓ : ℕ)
    (E : ℕ → ℤ → R) (X : ℕ → ℕ → R) (hE : ∀ j m, m < 1 → E j m = 0) :
    (Matrix.of fun i j : Fin ℓ ↦
      ∑ k ∈ Finset.Icc 1 ℓ, E (j.1 + 1) ((i.1 + 1 : ℤ) - k + 1) * X (i.1 + 1) k).det =
      (Matrix.of fun j k : Fin ℓ ↦ E (j.1 + 1) (k.1 + 1)).det *
        ∏ i : Fin ℓ, X (i.1 + 1) 1 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · have hmat :
        (Matrix.of fun i j : Fin ℓ ↦
          ∑ k ∈ Finset.Icc 1 ℓ, E (j.1 + 1) ((i.1 + 1 : ℤ) - k + 1) * X (i.1 + 1) k) =
          Matrix.of fun i j : Fin ℓ ↦
            ∑ k : Fin ℓ,
              if hk : k.1 ≤ i.1 then
                E (j.1 + 1) ((i.1 - k.1 : ℕ) + 1) * X (i.1 + 1) (k.1 + 1)
              else 0 := by
      ext i j
      simp only [Matrix.of_apply]
      symm
      refine Finset.sum_bij (fun (k : Fin ℓ) _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
      · intro k _
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ hEq
        exact Fin.ext (by omega)
      · intro m hm
        rcases Finset.mem_Icc.mp hm with ⟨hm1, hmℓ⟩
        exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro k _
        by_cases hk : k.1 ≤ i.1
        · rw [dite_eq_left hk]
          have hidx : ((i.1 - k.1 : ℕ) : ℤ) + 1 = (i.1 + 1 : ℤ) - (k.1 + 1 : ℕ) + 1 := by omega
          rw [hidx]
        · rw [dite_eq_right hk, hE (j.1 + 1) _ (by omega), zero_mul]
    rw [hmat]
    simpa using det_lowerConv_eq_det_mul_prod hℓ
      (fun j k : Fin ℓ ↦ E (j.1 + 1) (k.1 + 1))
      (fun i k : Fin ℓ ↦ X (i.1 + 1) (k.1 + 1))

/-! ### 2. Reciprocal factorials and scaled Artin–Hasse determinant reduction -/

/-- At `0 : ℤ`, `invFactorialInt 0 = 1`. -/
theorem invFactorialInt_zero : invFactorialInt 0 = 1 := by
  simpa using invFactorialInt_natCast 0

private lemma choose_div_factorial_eq_invFactorialInt_div (n r : ℕ) :
    (n.choose r : ℚ) / (n.factorial : ℚ) = invFactorialInt ((n : ℤ) - r) / (r.factorial : ℚ) := by
  by_cases hle : r ≤ n
  · have hsub : (n : ℤ) - (r : ℤ) = ((n - r : ℕ) : ℤ) := by omega
    rw [hsub, invFactorialInt_natCast]
    have hfac : (n.choose r : ℚ) * (r.factorial : ℚ) * ((n - r).factorial : ℚ) =
        (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hr_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hnr_ne : ((n - r).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
    rw [div_eq_div_iff hn_ne hr_ne, inv_mul_eq_div, eq_div_iff hnr_ne]
    linarith
  · have hlt : n < r := Nat.lt_of_not_ge hle
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_div,
      invFactorialInt_of_neg (by omega : (n : ℤ) - r < 0), zero_div]

/-- Convolution expansion of `α * β * u_{p i - j}` in terms of reciprocal factorials and deranged
`p`-element counts `C_k` (`derangedPElementCount p k`): whenever `p` is prime, `i ≤ ℓ`, and
`1 ≤ j`,
`α * β * u_{p i - j} = ∑ k ∈ range (ℓ + 1), (α / (p(i - k) - j)!) * (β * C_k / (p k)!)`. -/
theorem scaled_artinHasseUInt_eq_sum_range {p : ℕ} (hp : p.Prime) (α β : ℚ)
    {i j ℓ : ℕ} (hiℓ : i ≤ ℓ) (hj : 1 ≤ j) :
    α * β * artinHasseUInt p ((p : ℤ) * i - j) =
      ∑ k ∈ Finset.range (ℓ + 1),
        (α * invFactorialInt ((p : ℤ) * ((i : ℤ) - k) - j)) *
          (β * (derangedPElementCount p k : ℚ) / ((p * k).factorial : ℚ)) := by
  by_cases hge : j ≤ p * i
  · set n : ℕ := p * i - j
    have hn_cast : (p : ℤ) * i - j = (n : ℤ) := by omega
    rw [hn_cast, artinHasseUInt_natCast, artinHasseU_eq_pElementCount_div_factorial hp n,
      pElementCount_eq_sum_choose_mul hp n, Nat.cast_sum]
    have hdiv_lt : n / p < i :=
      (Nat.div_lt_iff_lt_mul hp.pos).mpr (by have := mul_comm p i; omega)
    have hsub_range : Finset.range (n / p + 1) ⊆ Finset.range (ℓ + 1) :=
      Finset.range_mono (by omega)
    have hlhs :
        α * β * ((∑ k ∈ Finset.range (n / p + 1),
            ((n.choose (k * p) * derangedPElementCount p k : ℕ) : ℚ)) / (n.factorial : ℚ)) =
          ∑ k ∈ Finset.range (n / p + 1),
            α * β * (derangedPElementCount p k : ℚ) *
              ((n.choose (k * p) : ℚ) / (n.factorial : ℚ)) := by
      rw [mul_div_assoc', div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [hlhs, Finset.sum_subset hsub_range]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [choose_div_factorial_eq_invFactorialInt_div, mul_comm k p]
      have harg : (n : ℤ) - ((p * k : ℕ) : ℤ) = (p : ℤ) * ((i : ℤ) - k) - j := by
        push_cast; linarith [hn_cast]
      rw [harg]; ring
    · intro k _ hk_not
      rw [Finset.mem_range, not_lt, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hp.pos] at hk_not
      rw [Nat.choose_eq_zero_of_lt hk_not, Nat.cast_zero, zero_div, mul_zero]
  · have hlt : p * i < j := Nat.lt_of_not_ge hge
    have hneg0 : (p : ℤ) * i - j < 0 := by
      have hlt_z : (p : ℤ) * (i : ℤ) < (j : ℤ) := by exact_mod_cast hlt
      linarith
    rw [artinHasseUInt_of_neg hneg0, mul_zero, eq_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hpk_nonneg : 0 ≤ (p : ℤ) * (k : ℤ) := by positivity
    have hnegk : (p : ℤ) * ((i : ℤ) - k) - j < 0 := by linarith
    rw [invFactorialInt_of_neg hnegk, mul_zero, zero_mul]

private lemma det_scaled_artinHasseUInt_eq_of_one_le {p : ℕ} (hp : p.Prime) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α β : Fin ℓ → ℚ) :
    (Matrix.of fun i j : Fin ℓ ↦
      α j * β i * artinHasseUInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1))).det =
      (Matrix.of fun j k : Fin ℓ ↦
        α j * β k * invFactorialInt ((p : ℤ) * (k.1 + 1) - (j.1 + 1))).det := by
  let E : Fin ℓ → Fin ℓ → ℚ := fun j v ↦
    α j * invFactorialInt ((p : ℤ) * (v.1 + 1) - (j.1 + 1))
  let X : Fin ℓ → Fin ℓ → ℚ := fun i k ↦
    β i * (derangedPElementCount p k.1 : ℚ) / ((p * k.1).factorial : ℚ)
  have hconv :
      (Matrix.of fun i j : Fin ℓ ↦
        α j * β i * artinHasseUInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1))) =
        Matrix.of fun i j : Fin ℓ ↦
          ∑ k : Fin ℓ, if hk : k.1 ≤ i.1 then E j ⟨i.1 - k.1, by omega⟩ * X i k else 0 := by
    ext i j
    simp only [Matrix.of_apply]
    have hidx : (p : ℤ) * ((i.1 : ℤ) + 1) - ((j.1 : ℤ) + 1) =
        (p : ℤ) * ((i.1 + 1 : ℕ) : ℤ) - ((j.1 + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hidx, scaled_artinHasseUInt_eq_sum_range hp (α j) (β i) (ℓ := ℓ)
      (by omega : i.1 + 1 ≤ ℓ) (by omega : 1 ≤ j.1 + 1), Finset.sum_range_succ]
    have hj_pos : (0 : ℤ) < ((j.1 + 1 : ℕ) : ℤ) := by omega
    have htop_neg : (p : ℤ) * (((i.1 + 1 : ℕ) : ℤ) - (ℓ : ℤ)) - ((j.1 + 1 : ℕ) : ℤ) < 0 := by
      have hp_nonpos : (p : ℤ) * (((i.1 + 1 : ℕ) : ℤ) - (ℓ : ℤ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      linarith
    rw [invFactorialInt_of_neg htop_neg, mul_zero, zero_mul, add_zero, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.1 ≤ i.1
    · rw [dite_eq_left hk]
      simp only [E, X]
      have hsub : ((i.1 + 1 : ℕ) : ℤ) - (k.1 : ℤ) = ((i.1 - k.1 : ℕ) : ℤ) + 1 := by omega
      have hj_eq : ((j.1 + 1 : ℕ) : ℤ) = (j.1 : ℤ) + 1 := by push_cast; rfl
      rw [hsub, hj_eq]
    · rw [dite_eq_right hk]
      have hneg : (p : ℤ) * (((i.1 + 1 : ℕ) : ℤ) - (k.1 : ℤ)) - ((j.1 + 1 : ℕ) : ℤ) < 0 := by
        have hp_nonpos : (p : ℤ) * (((i.1 + 1 : ℕ) : ℤ) - (k.1 : ℤ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
        linarith
      rw [invFactorialInt_of_neg hneg, mul_zero, zero_mul]
  rw [hconv, det_lowerConv_eq_det_mul_prod hℓ E X]
  have hX0 : (∏ i : Fin ℓ, X i ⟨0, hℓ⟩) = ∏ k : Fin ℓ, β k :=
    Finset.prod_congr rfl fun i _ ↦ by simp [X]
  have hcol :
      (Matrix.of fun j k : Fin ℓ ↦
        α j * β k * invFactorialInt ((p : ℤ) * (k.1 + 1) - (j.1 + 1))) =
        Matrix.of fun j k : Fin ℓ ↦ β k * (Matrix.of E) j k := by
    ext j k; simp only [Matrix.of_apply, E]; ring
  rw [hX0, hcol, Matrix.det_mul_row, mul_comm]

/-- Scaled Artin–Hasse determinant reduction: for every prime `p`, `ℓ : ℕ`, and `α, β : Fin ℓ → ℚ`,
`det (α_j * β_i * u_{p i - j})_{1 ≤ i, j ≤ ℓ} = det (α_j * β_k / (p k - j)!)_{1 ≤ j, k ≤ ℓ}`. -/
theorem det_scaled_artinHasseUInt_eq {p : ℕ} (hp : p.Prime) {ℓ : ℕ} (α β : Fin ℓ → ℚ) :
    (Matrix.of fun i j : Fin ℓ ↦
      α j * β i * artinHasseUInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1))).det =
      (Matrix.of fun j k : Fin ℓ ↦
        α j * β k * invFactorialInt ((p : ℤ) * (k.1 + 1) - (j.1 + 1))).det := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · exact det_scaled_artinHasseUInt_eq_of_one_le hp hℓ α β

/-- Transposed `(i, j)`-indexed form of the scaled Artin–Hasse determinant reduction: for every
prime `p`, `ℓ : ℕ`, and `α, β : Fin ℓ → ℚ`,
`det (α_j * β_i * u_{p i - j})_{1 ≤ i, j ≤ ℓ} = det (α_j * β_i / (p i - j)!)_{1 ≤ i, j ≤ ℓ}`. -/
theorem det_scaled_artinHasseUInt_eq_transposed {p : ℕ} (hp : p.Prime) {ℓ : ℕ}
    (α β : Fin ℓ → ℚ) :
    (Matrix.of fun i j : Fin ℓ ↦
      α j * β i * artinHasseUInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1))).det =
      (Matrix.of fun i j : Fin ℓ ↦
        α j * β i * invFactorialInt ((p : ℤ) * (i.1 + 1) - (j.1 + 1))).det := by
  rw [det_scaled_artinHasseUInt_eq hp α β, ← Matrix.det_transpose]
  rfl

/-- Positive-scalar specialization of the scaled Artin–Hasse determinant reduction for `1 ≤ ℓ` and
`α, β : Fin ℓ → {q : ℚ // 0 < q}`. -/
theorem det_scaled_artinHasseUInt_eq_of_pos {p : ℕ} (hp : p.Prime) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α β : Fin ℓ → {q : ℚ // 0 < q}) :
    (Matrix.of fun i j : Fin ℓ ↦
      (α j).1 * (β i).1 * artinHasseUInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1))).det =
      (Matrix.of fun j k : Fin ℓ ↦
        (α j).1 * (β k).1 * invFactorialInt ((p : ℤ) * (k.1 + 1) - (j.1 + 1))).det :=
  det_scaled_artinHasseUInt_eq_of_one_le hp hℓ (fun j ↦ (α j).1) (fun i ↦ (β i).1)

/-! ### 3. Binomial–$p$-element determinant reduction -/

/-- Factorial-binomial identity for the signed Artin–Hasse coefficients: for a prime `p` and
`m, r : ℕ`, `(r!)⁻¹ * m! * u_{m - r} = m.choose r * h_{m - r}` in `ℚ`. -/
theorem factorial_div_mul_artinHasseUInt {p : ℕ} (hp : p.Prime) (m r : ℕ) :
    (r.factorial : ℚ)⁻¹ * (m.factorial : ℚ) * artinHasseUInt p ((m : ℤ) - r) =
      ((m.choose r * pElementCountInt p ((m : ℤ) - r) : ℕ) : ℚ) := by
  by_cases hle : r ≤ m
  · have hsub : (m : ℤ) - (r : ℤ) = ((m - r : ℕ) : ℤ) := by omega
    rw [hsub, artinHasseUInt_natCast, pElementCountInt_natCast,
      artinHasseU_eq_pElementCount_div_factorial hp (m - r)]
    have hfac : (m.choose r : ℚ) * (r.factorial : ℚ) * ((m - r).factorial : ℚ) =
        (m.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hr_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hmr_ne : ((m - r).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - r))
    rw [Nat.cast_mul, ← hfac]
    field_simp [hr_ne, hmr_ne]
  · have hlt : m < r := Nat.lt_of_not_ge hle
    rw [artinHasseUInt_of_neg (by omega : (m : ℤ) - r < 0), mul_zero,
      Nat.choose_eq_zero_of_lt hlt, zero_mul, Nat.cast_zero]

private lemma factorial_div_mul_invFactorialInt (m r : ℕ) :
    (r.factorial : ℚ)⁻¹ * (m.factorial : ℚ) * invFactorialInt ((m : ℤ) - r) =
      (m.choose r : ℚ) := by
  by_cases hle : r ≤ m
  · have hsub : (m : ℤ) - (r : ℤ) = ((m - r : ℕ) : ℤ) := by omega
    rw [hsub, invFactorialInt_natCast]
    have hfac : (m.choose r : ℚ) * (r.factorial : ℚ) * ((m - r).factorial : ℚ) =
        (m.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    have hr_ne : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hmr_ne : ((m - r).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - r))
    rw [← hfac]
    field_simp [hr_ne, hmr_ne]
  · have hlt : m < r := Nat.lt_of_not_ge hle
    rw [invFactorialInt_of_neg (by omega : (m : ℤ) - r < 0), mul_zero,
      Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

/-- Rational binomial determinant reduction: for every prime `p` and `ℓ : ℕ`,
`det (choose (p i) j * h_{p i - j})_{1 ≤ i, j ≤ ℓ} = det (choose (p i) j)_{1 ≤ i, j ≤ ℓ}` over
`ℚ`. -/
theorem det_choose_mul_pElementCount_eq_det_choose {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    (Matrix.of fun i j : Fin ℓ ↦
      (((p * (i.1 + 1)).choose (j.1 + 1) *
        pElementCountInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) : ℕ) : ℚ)).det =
      (Matrix.of fun i j : Fin ℓ ↦ ((p * (i.1 + 1)).choose (j.1 + 1) : ℚ)).det := by
  let α : Fin ℓ → ℚ := fun j ↦ ((j.1 + 1).factorial : ℚ)⁻¹
  let β : Fin ℓ → ℚ := fun i ↦ ((p * (i.1 + 1)).factorial : ℚ)
  have hL :
      (Matrix.of fun i j : Fin ℓ ↦
        (((p * (i.1 + 1)).choose (j.1 + 1) *
          pElementCountInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) : ℕ) : ℚ)) =
        Matrix.of fun i j : Fin ℓ ↦
          α j * β i * artinHasseUInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) := by
    ext i j
    simp only [Matrix.of_apply, α, β]
    have hcast : (p : ℤ) * ((i.1 : ℤ) + 1) - ((j.1 : ℤ) + 1) =
        ((p * (i.1 + 1) : ℕ) : ℤ) - ((j.1 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, factorial_div_mul_artinHasseUInt hp]
  have hR :
      (Matrix.of fun i j : Fin ℓ ↦ ((p * (i.1 + 1)).choose (j.1 + 1) : ℚ)) =
        Matrix.of fun i j : Fin ℓ ↦
          α j * β i * invFactorialInt ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) := by
    ext i j
    simp only [Matrix.of_apply, α, β]
    have hcast : (p : ℤ) * ((i.1 : ℤ) + 1) - ((j.1 : ℤ) + 1) =
        ((p * (i.1 + 1) : ℕ) : ℤ) - ((j.1 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, factorial_div_mul_invFactorialInt]
  rw [hL, hR, det_scaled_artinHasseUInt_eq_transposed hp α β]

private lemma intCast_det_of {ℓ : ℕ} (f : Fin ℓ → Fin ℓ → ℤ) :
    (((Matrix.of f).det : ℤ) : ℚ) = (Matrix.of fun i j : Fin ℓ ↦ (f i j : ℚ)).det := by
  change (Int.castRingHom ℚ) (Matrix.of f).det = _
  rw [RingHom.map_det, RingHom.mapMatrix_apply]; rfl

/-- Integer binomial determinant reduction: for every prime `p` and `ℓ : ℕ`,
`det (choose (p i) j * h_{p i - j})_{1 ≤ i, j ≤ ℓ} = det (choose (p i) j)_{1 ≤ i, j ≤ ℓ}` over
`ℤ`. -/
theorem det_choose_mul_pElementCount_eq_det_choose_int {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    (Matrix.of fun i j : Fin ℓ ↦
      (((p * (i.1 + 1)).choose (j.1 + 1) *
        pElementCountInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) : ℕ) : ℤ)).det =
      (Matrix.of fun i j : Fin ℓ ↦ ((p * (i.1 + 1)).choose (j.1 + 1) : ℤ)).det := by
  apply Int.cast_injective (α := ℚ)
  rw [intCast_det_of, intCast_det_of]
  simpa only [Int.cast_natCast] using det_choose_mul_pElementCount_eq_det_choose hp ℓ

/-! ### 4. Closed-form evaluation via staircase Young tableaux -/

/-- Factored Tonne–tableau evaluation: for prime `p` and `1 ≤ ℓ`,
`det (choose (p i) j * h_{p i - j})_{1 ≤ i, j ≤ ℓ} = p ^ ℓ * |StaircaseTableau p (ℓ - 1)|`. -/
theorem det_choose_mul_pElementCount_eq_pow_mul_card {p : ℕ} (hp : p.Prime) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) :
    (Matrix.of fun i j : Fin ℓ ↦
      (((p * (i.1 + 1)).choose (j.1 + 1) *
        pElementCountInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) : ℕ) : ℚ)).det =
      (p : ℚ) ^ ℓ * (Fintype.card (StaircaseTableau p (ℓ - 1)) : ℚ) := by
  rw [det_choose_mul_pElementCount_eq_det_choose hp ℓ, det_choose_mul_eq_pow_mul_card p hℓ]

/-- Staircase-tableau cardinality form of the binomial–`p`-element determinant: for prime `p` and
`ℓ : ℕ`, `det (choose (p i) j * h_{p i - j})_{1 ≤ i, j ≤ ℓ} = |StaircaseTableau p ℓ|`. -/
theorem det_choose_mul_pElementCount_eq_card_staircaseTableau {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    (Matrix.of fun i j : Fin ℓ ↦
      (((p * (i.1 + 1)).choose (j.1 + 1) *
        pElementCountInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) : ℕ) : ℚ)).det =
      (Fintype.card (StaircaseTableau p ℓ) : ℚ) := by
  rw [det_choose_mul_pElementCount_eq_det_choose hp ℓ,
    det_choose_mul_eq_card_staircaseTableau p ℓ]

/-- Closed-form prime-power evaluation over `ℚ`: for every prime `p` and `ℓ : ℕ`,
`det (choose (p i) j * h_{p i - j})_{1 ≤ i, j ≤ ℓ} = p ^ (∑ k ∈ Icc 1 ℓ, k)`. -/
theorem det_choose_mul_pElementCount_eq_pow_sum_rat {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    (Matrix.of fun i j : Fin ℓ ↦
      (((p * (i.1 + 1)).choose (j.1 + 1) *
        pElementCountInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) : ℕ) : ℚ)).det =
      (p : ℚ) ^ (∑ k ∈ Finset.Icc 1 ℓ, k) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · rw [det_choose_mul_pElementCount_eq_pow_mul_card hp hℓ, card_staircaseTableau, Nat.cast_pow,
      ← pow_add]
    congr 1
    have htop : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
    rw [← htop, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (ℓ - 1)), htop, add_comm]

/-- Closed-form prime-power evaluation over `ℤ`: for every prime `p` and `ℓ : ℕ`,
`det (choose (p i) j * h_{p i - j})_{1 ≤ i, j ≤ ℓ} = p ^ (∑ k ∈ Icc 1 ℓ, k)`. -/
theorem det_choose_mul_pElementCount_eq_pow_sum {p : ℕ} (hp : p.Prime) (ℓ : ℕ) :
    (Matrix.of fun i j : Fin ℓ ↦
      (((p * (i.1 + 1)).choose (j.1 + 1) *
        pElementCountInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1)) : ℕ) : ℤ)).det =
      (p : ℤ) ^ (∑ k ∈ Finset.Icc 1 ℓ, k) := by
  apply Int.cast_injective (α := ℚ)
  rw [intCast_det_of, Int.cast_pow, Int.cast_natCast]
  simpa only [Int.cast_natCast] using det_choose_mul_pElementCount_eq_pow_sum_rat hp ℓ

/-- When `p` is prime and all scalars `α_j` and `β_i` are strictly positive, the scaled Artin–Hasse
determinant `det (α_j * β_i * u_{p i - j})_{1 ≤ i, j ≤ ℓ}` is strictly positive. -/
theorem det_scaled_artinHasseUInt_pos {p : ℕ} (hp : p.Prime) {ℓ : ℕ} {α β : Fin ℓ → ℚ}
    (hα : ∀ j, 0 < α j) (hβ : ∀ i, 0 < β i) :
    0 < (Matrix.of fun i j : Fin ℓ ↦
      α j * β i * artinHasseUInt p ((p : ℤ) * (i.1 + 1) - (j.1 + 1))).det := by
  rw [det_scaled_artinHasseUInt_eq_transposed hp α β]
  let C : Matrix (Fin ℓ) (Fin ℓ) ℚ :=
    Matrix.of fun r c ↦ ((p * (r.1 + 1)).choose (c.1 + 1) : ℚ)
  let B : Matrix (Fin ℓ) (Fin ℓ) ℚ :=
    Matrix.of fun r c ↦ (α c * ((c.1 + 1).factorial : ℚ)) * C r c
  have hmat :
      (Matrix.of fun i j : Fin ℓ ↦
        α j * β i * invFactorialInt ((p : ℤ) * (i.1 + 1) - (j.1 + 1))) =
        Matrix.of fun i j : Fin ℓ ↦ (β i / ((p * (i.1 + 1)).factorial : ℚ)) * B i j := by
    ext i j
    simp only [Matrix.of_apply, B, C]
    have hcast : (p : ℤ) * ((i.1 : ℤ) + 1) - ((j.1 : ℤ) + 1) =
        ((p * (i.1 + 1) : ℕ) : ℤ) - ((j.1 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, ← factorial_div_mul_invFactorialInt]
    have hr_ne : ((j.1 + 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_ne : ((p * (i.1 + 1)).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hr_ne, hm_ne]
  have hB : B.det = (∏ j : Fin ℓ, (α j * ((j.1 + 1).factorial : ℚ))) *
      (p : ℚ) ^ (∑ k ∈ Finset.Icc 1 ℓ, k) := by
    dsimp only [B, C]
    rw [Matrix.det_mul_row, det_choose_mul_eq_pow_sum]
  rw [hmat, Matrix.det_mul_column, hB]
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hprod1 : 0 < ∏ i : Fin ℓ, (β i / ((p * (i.1 + 1)).factorial : ℚ)) :=
    Finset.prod_pos fun i _ ↦ div_pos (hβ i)
      (Nat.cast_pos.mpr (Nat.factorial_pos (p * (i.1 + 1))))
  have hprod2 : 0 < ∏ j : Fin ℓ, (α j * ((j.1 + 1).factorial : ℚ)) :=
    Finset.prod_pos fun j _ ↦ mul_pos (hα j) (Nat.cast_pos.mpr (Nat.factorial_pos (j.1 + 1)))
  positivity

end Papers.arxiv_2106_06084

end
