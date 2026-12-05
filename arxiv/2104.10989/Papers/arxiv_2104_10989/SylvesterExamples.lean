module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Uday Kiran, "An Algebraic Approach to
   q-Partial Fractions and Sylvester Denumerants", arXiv:2104.10989,
   https://arxiv.org/abs/2104.10989, DOI: https://doi.org/10.1007/s11139-022-00595-z. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10989.SylvesterWaves

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Sylvester Wave Examples: `p_5(t)` and `\mathbf{C} = (n_1, n_1, n_2)`

Formalizes the worked Sylvester-wave examples from Sections 1.1 and 7.2 of N. Uday Kiran,
*An Algebraic Approach to $q$-Partial Fractions and Sylvester Denumerants*
(`main.tex`, `arXiv:2104.10989`):

- **Restricted partition function `p_5(t)` (`main.tex`, lines 129, 233--241)**:
  `exmp_p5_gen_fun`, `exmp_p5_W3`, `exmp_p5_W5`, `exmp_p5_W4_leading`,
  `exmp_p5_W4_printed_factor_counterexample`.
- **Example `\ref{n1n1n2}` (`main.tex`, lines 1381--1416)**:
  `exmp_n1n1n2_W1`, `exmp_n1n1n2_Wn2`, `exmp_n1n1n2_Wn1_leading`,
  `exmp_n1n1n2_euler_recurrence`, `exmp_n1n1n2_denumerant_two_formula`.
-/

public section

namespace Papers.arxiv_2104_10989

open Complex Polynomial
open scoped BigOperators Polynomial PowerSeries

private lemma one_sub_X_pow_ne_zero_ex {K : Type*} [Field K] {b : ℕ} (hb : 1 ≤ b) :
    (1 - Polynomial.X ^ b : K[X]) ≠ 0 := fun h ↦ by
  have hd : (1 - Polynomial.X ^ b : K[X]).degree = (b : WithBot ℕ) := by
    rw [sub_eq_add_neg, add_comm, Polynomial.degree_add_eq_left_of_degree_lt (by
      rw [Polynomial.degree_neg, Polynomial.degree_X_pow, Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr hb), Polynomial.degree_neg, Polynomial.degree_X_pow]
  rw [h, Polynomial.degree_zero] at hd; exact WithBot.bot_ne_coe hd

private lemma rootOfUnity_pow_ne_one_of_Ico_ex {b α : ℕ} (hα : α ∈ Finset.Ico 1 b) :
    rootOfUnity b ^ α ≠ 1 := by
  rw [Finset.mem_Ico] at hα
  have hprim := isPrimitiveRoot_rootOfUnity (show 1 ≤ b by omega)
  intro heq
  have hdvd : b ∣ α := hprim.dvd_of_pow_eq_one α heq
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

private lemma rootOfUnity_pow_mul_ne_one_of_coprime_ex {b c α : ℕ} (hcop : Nat.Coprime c b)
    (hα : α ∈ Finset.Ico 1 b) : rootOfUnity b ^ (α * c) ≠ 1 := by
  rw [Finset.mem_Ico] at hα
  have hprim := isPrimitiveRoot_rootOfUnity (show 1 ≤ b by omega)
  intro heq
  have hdvd : b ∣ α * c := hprim.dvd_of_pow_eq_one (α * c) heq
  have hdvd' : b ∣ α := hcop.symm.dvd_of_dvd_mul_right hdvd
  exact absurd (Nat.le_of_dvd (by omega) hdvd') (by omega)

/-! ### Worked Example `p_5(t)` (`main.tex`, lines 129, 233--241) -/

/-- **Eq. `(\ref{exmp_5_case})` (`main.tex`, line 129)**: generating function identity for the
restricted partition function `p_5(t)` into parts `{1, 2, 3, 4, 5}`. -/
theorem exmp_p5_gen_fun :
    ∏ j : Fin 5, (1 : RatFunc ℚ) / (1 - RatFunc.X ^ (j.1 + 1)) =
      (1 + RatFunc.X ^ 2) /
        ((1 - RatFunc.X) * (1 - RatFunc.X ^ 3) * (1 - RatFunc.X ^ 4) ^ 2 *
          (1 - RatFunc.X ^ 5)) := by
  rw [Fin.prod_univ_five]
  have h3v : ((3 : Fin 5) : ℕ) = 3 := rfl
  have h4v : ((4 : Fin 5) : ℕ) = 4 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3v, h4v, zero_add, Nat.reduceAdd, pow_one]
  have hne : ∀ b : ℕ, 1 ≤ b → (1 - RatFunc.X ^ b : RatFunc ℚ) ≠ 0 := fun b hb ↦ by
    simpa [map_sub, map_one, map_pow, RatFunc.algebraMap_X] using
      RatFunc.algebraMap_ne_zero (one_sub_X_pow_ne_zero_ex (K := ℚ) hb)
  have h1 : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := by simpa using hne 1 (by omega)
  have h2 := hne 2 (by omega)
  have h3 := hne 3 (by omega)
  have h4 := hne 4 (by omega)
  have h5 := hne 5 (by omega)
  field_simp [h1, h2, h3, h4, h5]
  ring

/-- **Example `p_5(t)` (`main.tex`, line 236)**: explicit formula for the period-3 wave `W_3(t)`. -/
theorem exmp_p5_W3 (t : ℕ) :
    (sylvesterWave ![3, 4, 5] ![1, 2, 1] 1 (1 + Polynomial.X ^ 2) 0 t : ℂ) =
      (3 : ℂ)⁻¹ * ∑ j ∈ Finset.Ico (1 : ℕ) 3,
        rootOfUnity 3 ^ (-(j : ℤ) * (t : ℤ)) /
          ((1 - rootOfUnity 3 ^ j) * (1 - rootOfUnity 3 ^ (2 * j)) *
            (1 - rootOfUnity 3 ^ (4 * j)) * (1 - rootOfUnity 3 ^ (5 * j))) := by
  have hn : ∀ l : Fin 3, 2 ≤ (![3, 4, 5] : Fin 3 → ℕ) l := fun l ↦ by fin_cases l <;> decide
  have hr : ∀ l : Fin 3, 1 ≤ (![1, 2, 1] : Fin 3 → ℕ) l := fun l ↦ by fin_cases l <;> decide
  have hcop : Pairwise fun i l : Fin 3 ↦
      Nat.Coprime ((![3, 4, 5] : Fin 3 → ℕ) i) ((![3, 4, 5] : Fin 3 → ℕ) l) := by
    intro i l hil; fin_cases i <;> fin_cases l <;> first | exact absurd rfl hil | decide
  rw [sylvesterWave_eq_waveLeadingCoeff_of_r_eq_one _ _ _ _ 0 hn hr rfl hcop t,
    waveLeadingCoeff_def]
  simp only [Matrix.cons_val_zero, pow_one, Nat.cast_ofNat]
  refine congrArg ((3 : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have herase : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  rw [herase, Finset.prod_pair (by decide)]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, pow_one, Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X]
  set z : ℂ := rootOfUnity 3 ^ j
  have h1z2 : (1 : ℂ) - z ^ 2 ≠ 0 := by
    dsimp only [z]; rw [← pow_mul]
    exact sub_ne_zero.mpr (Ne.symm (rootOfUnity_pow_mul_ne_one_of_coprime_ex (by decide) hj))
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (rootOfUnity_pow_ne_one_of_Ico_ex hj))
  have h1z4 : (1 : ℂ) - z ^ 4 ≠ 0 := by
    dsimp only [z]; rw [← pow_mul]
    exact sub_ne_zero.mpr (Ne.symm (rootOfUnity_pow_mul_ne_one_of_coprime_ex (by decide) hj))
  have h1z5 : (1 : ℂ) - z ^ 5 ≠ 0 := by
    dsimp only [z]; rw [← pow_mul]
    exact sub_ne_zero.mpr (Ne.symm (rootOfUnity_pow_mul_ne_one_of_coprime_ex (by decide) hj))
  have hpow2 : rootOfUnity 3 ^ (2 * j) = z ^ 2 := by dsimp only [z]; rw [mul_comm, pow_mul]
  have hpow4 : rootOfUnity 3 ^ (j * 4) = z ^ 4 := by dsimp only [z]; rw [pow_mul]
  have hpow4' : rootOfUnity 3 ^ (4 * j) = z ^ 4 := by dsimp only [z]; rw [mul_comm, pow_mul]
  have hpow5 : rootOfUnity 3 ^ (j * 5) = z ^ 5 := by dsimp only [z]; rw [pow_mul]
  have hpow5' : rootOfUnity 3 ^ (5 * j) = z ^ 5 := by dsimp only [z]; rw [mul_comm, pow_mul]
  rw [hpow2, hpow4, hpow4', hpow5, hpow5']
  field_simp [h1z, h1z2, h1z4, h1z5]
  ring

/-- **Example `p_5(t)` (`main.tex`, line 237)**: explicit formula for the period-5 wave `W_5(t)`. -/
theorem exmp_p5_W5 (t : ℕ) :
    (sylvesterWave ![3, 4, 5] ![1, 2, 1] 1 (1 + Polynomial.X ^ 2) 2 t : ℂ) =
      (5 : ℂ)⁻¹ * ∑ j ∈ Finset.Ico (1 : ℕ) 5,
        rootOfUnity 5 ^ (-(j : ℤ) * (t : ℤ)) /
          ((1 - rootOfUnity 5 ^ j) * (1 - rootOfUnity 5 ^ (2 * j)) *
            (1 - rootOfUnity 5 ^ (3 * j)) * (1 - rootOfUnity 5 ^ (4 * j))) := by
  have hn : ∀ l : Fin 3, 2 ≤ (![3, 4, 5] : Fin 3 → ℕ) l := fun l ↦ by fin_cases l <;> decide
  have hr : ∀ l : Fin 3, 1 ≤ (![1, 2, 1] : Fin 3 → ℕ) l := fun l ↦ by fin_cases l <;> decide
  have hcop : Pairwise fun i l : Fin 3 ↦
      Nat.Coprime ((![3, 4, 5] : Fin 3 → ℕ) i) ((![3, 4, 5] : Fin 3 → ℕ) l) := by
    intro i l hil; fin_cases i <;> fin_cases l <;> first | exact absurd rfl hil | decide
  rw [sylvesterWave_eq_waveLeadingCoeff_of_r_eq_one _ _ _ _ 2 hn hr rfl hcop t,
    waveLeadingCoeff_def]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, pow_one, Nat.cast_ofNat]
  refine congrArg ((5 : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  have herase : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
  rw [herase, Finset.prod_pair (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_one,
    Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  set z : ℂ := rootOfUnity 5 ^ j
  have h1z : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm (rootOfUnity_pow_ne_one_of_Ico_ex hj))
  have h1z2 : (1 : ℂ) - z ^ 2 ≠ 0 := by
    dsimp only [z]; rw [← pow_mul]
    exact sub_ne_zero.mpr (Ne.symm (rootOfUnity_pow_mul_ne_one_of_coprime_ex (by decide) hj))
  have h1z3 : (1 : ℂ) - z ^ 3 ≠ 0 := by
    dsimp only [z]; rw [← pow_mul]
    exact sub_ne_zero.mpr (Ne.symm (rootOfUnity_pow_mul_ne_one_of_coprime_ex (by decide) hj))
  have h1z4 : (1 : ℂ) - z ^ 4 ≠ 0 := by
    dsimp only [z]; rw [← pow_mul]
    exact sub_ne_zero.mpr (Ne.symm (rootOfUnity_pow_mul_ne_one_of_coprime_ex (by decide) hj))
  have hpow2 : rootOfUnity 5 ^ (2 * j) = z ^ 2 := by dsimp only [z]; rw [mul_comm, pow_mul]
  have hpow3 : rootOfUnity 5 ^ (j * 3) = z ^ 3 := by dsimp only [z]; rw [pow_mul]
  have hpow3' : rootOfUnity 5 ^ (3 * j) = z ^ 3 := by dsimp only [z]; rw [mul_comm, pow_mul]
  have hpow4 : rootOfUnity 5 ^ (j * 4) = z ^ 4 := by dsimp only [z]; rw [pow_mul]
  have hpow4' : rootOfUnity 5 ^ (4 * j) = z ^ 4 := by dsimp only [z]; rw [mul_comm, pow_mul]
  rw [hpow2, hpow3, hpow3', hpow4, hpow4']
  field_simp [h1z, h1z2, h1z3, h1z4]
  ring

/-- **Example `p_5(t)` (`main.tex`, line 238)**: the leading coefficient of `W_4(t)` evaluates
to `(-1)^t / 2^6`. -/
theorem exmp_p5_W4_leading (t : ℤ) :
    waveLeadingCoeff ![3, 4, 5] ![1, 2, 1] 1 (1 + Polynomial.X ^ 2) 1 t =
      (-1 : ℂ) ^ t / (2 : ℂ) ^ 6 := by
  rw [waveLeadingCoeff_def]
  have hIco : Finset.Ico (1 : ℕ) 4 = {1, 2, 3} := by decide
  have herase : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
  have hξ4_sq : rootOfUnity 4 ^ 2 = -1 := by
    rw [rootOfUnity_def, ← Complex.exp_nat_mul]
    have harg : (2 : ℕ) * (2 * Real.pi * Complex.I / (4 : ℕ)) = Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have hξ4_pow : ∀ k : ℕ, rootOfUnity 4 ^ (2 * k) = (-1 : ℂ) ^ k := fun k ↦ by
    rw [pow_mul, hξ4_sq]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, herase]
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, pow_one, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  have ht1 : (1 : ℂ) + rootOfUnity 4 ^ 2 = 0 := by rw [hξ4_sq]; ring
  have ht3 : (1 : ℂ) + (rootOfUnity 4 ^ 3) ^ 2 = 0 := by
    rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, hξ4_pow 3]; norm_num
  have ht2_sq : (rootOfUnity 4 ^ 2) ^ 2 = 1 := by rw [hξ4_sq]; norm_num
  have ht2_6 : rootOfUnity 4 ^ (2 * 3) = -1 := by rw [hξ4_pow 3]; norm_num
  have ht2_10 : rootOfUnity 4 ^ (2 * 5) = -1 := by rw [hξ4_pow 5]; norm_num
  have ht2_t : rootOfUnity 4 ^ (-((2 : ℕ) : ℤ) * t) = (-1 : ℂ) ^ t := by
    rw [show -((2 : ℕ) : ℤ) * t = (2 : ℤ) * (-t) by push_cast; ring, zpow_mul, zpow_ofNat,
      hξ4_sq, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [ht1, zero_mul, zero_div, zero_add, ht3, zero_mul, zero_div, add_zero, ht2_sq, hξ4_sq,
    ht2_6, ht2_10, ht2_t]
  ring

/-- **Source erratum counterexample (`main.tex`, Example `p_5(t)`, line 238)**: the intermediate
expression prints `\frac{1}{4}` instead of `\frac{1}{4^2}` in front of the sum for `W_4(t)`,
evaluating to `(-1)^t / 16` rather than the claimed `(-1)^t / 2^6`. -/
theorem exmp_p5_W4_printed_factor_counterexample :
    (4 : ℂ)⁻¹ * ∑ j ∈ Finset.Ico (1 : ℕ) 4,
      rootOfUnity 4 ^ (-(j : ℤ) * (0 : ℤ)) * (1 + rootOfUnity 4 ^ (2 * j)) /
        ((1 - rootOfUnity 4 ^ j) * (1 - rootOfUnity 4 ^ (3 * j)) *
          (1 - rootOfUnity 4 ^ (5 * j))) ≠
      (-1 : ℂ) ^ (0 : ℤ) / (2 : ℂ) ^ 6 := by
  have hIco : Finset.Ico (1 : ℕ) 4 = {1, 2, 3} := by decide
  have hξ4_sq : rootOfUnity 4 ^ 2 = -1 := by
    rw [rootOfUnity_def, ← Complex.exp_nat_mul]
    have harg : (2 : ℕ) * (2 * Real.pi * Complex.I / (4 : ℕ)) = Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have hξ4_pow : ∀ k : ℕ, rootOfUnity 4 ^ (2 * k) = (-1 : ℂ) ^ k := fun k ↦ by
    rw [pow_mul, hξ4_sq]
  rw [hIco, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [mul_zero, zpow_zero, one_mul, mul_one]
  have h1 : (1 : ℂ) + rootOfUnity 4 ^ 2 = 0 := by rw [hξ4_sq]; ring
  have h6 : (1 : ℂ) + rootOfUnity 4 ^ (2 * 3) = 0 := by rw [hξ4_pow 3]; norm_num
  have h4 : rootOfUnity 4 ^ (2 * 2) = 1 := by rw [hξ4_pow 2]; norm_num
  have h32 : rootOfUnity 4 ^ (3 * 2) = -1 := by
    rw [show 3 * 2 = 2 * 3 by norm_num, hξ4_pow 3]; norm_num
  have h52 : rootOfUnity 4 ^ (5 * 2) = -1 := by
    rw [show 5 * 2 = 2 * 5 by norm_num, hξ4_pow 5]; norm_num
  rw [h1, zero_div, zero_add, h6, zero_div, add_zero, h4, hξ4_sq, h32, h52]
  norm_num

/-! ### Worked Example `\mathbf{C} = (n_1, n_1, n_2)` (`main.tex`, lines 1381--1416) -/

/-- **Example `\ref{n1n1n2}` (`main.tex`, line 1405)**: explicit quadratic formula for
`W_1(t; n_1, n_1, n_2)`. -/
theorem exmp_n1n1n2_W1 {n₁ n₂ : ℕ} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) (t : ℚ) :
    polyWave t ![n₁, n₁, n₂] =
      t ^ 2 / (2 * (n₁ : ℚ) ^ 2 * (n₂ : ℚ)) +
        (2 * (n₁ : ℚ) + (n₂ : ℚ)) * t / (2 * (n₁ : ℚ) ^ 2 * (n₂ : ℚ)) +
        (5 * (n₁ : ℚ) ^ 2 + (n₂ : ℚ) ^ 2 + 6 * (n₁ : ℚ) * (n₂ : ℚ)) /
          (12 * (n₁ : ℚ) ^ 2 * (n₂ : ℚ)) := by
  have hA : ∀ i : Fin 3, 1 ≤ (![n₁, n₁, n₂] : Fin 3 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
  rw [polyWave_eq_qpfPolyWave t ![n₁, n₁, n₂] hA, qpfPolyWave_def]
  have hsum1 : ∑ _l : Fin 3, (1 : ℕ) = 3 := by simp
  simp only [hsum1, zero_add, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : qpfCoeff ![n₁, n₁, n₂] (fun _ ↦ 1) 1 0 = ((n₁ : ℚ) ^ 2 * (n₂ : ℚ))⁻¹ := by
    rw [qpfCoeff_one_eq _ hA 0]
    have huniq : ∀ x : {f : Fin 3 → ℕ // ∑ l, f l = 0}, x = ⟨fun _ ↦ 0, by simp⟩ := by
      intro x; apply Subtype.ext; ext i
      exact Finset.sum_eq_zero_iff.mp x.2 i (Finset.mem_univ i)
    rw [Finset.sum_eq_single ⟨fun _ ↦ 0, by simp⟩ (fun x _ hx ↦ absurd (huniq x) hx)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [Fin.prod_univ_three, sq]
  have hc1 : qpfCoeff ![n₁, n₁, n₂] (fun _ ↦ 1) 1 1 =
      ((n₁ : ℚ) ^ 2 * (n₂ : ℚ))⁻¹ * (2 * ((n₁ : ℚ) - 1) / 2 + ((n₂ : ℚ) - 1) / 2) := by
    rw [qpfCoeff_one_eq _ hA 1]
    have hprod : ∏ l : Fin 3, ((![n₁, n₁, n₂] : Fin 3 → ℕ) l : ℚ) = (n₁ : ℚ) ^ 2 * (n₂ : ℚ) := by
      simp [Fin.prod_univ_three, sq]
    rw [hprod]; congr 1
    let e0 : {f : Fin 3 → ℕ // ∑ l, f l = 1} := ⟨![1, 0, 0], by decide⟩
    let e1 : {f : Fin 3 → ℕ // ∑ l, f l = 1} := ⟨![0, 1, 0], by decide⟩
    let e2 : {f : Fin 3 → ℕ // ∑ l, f l = 1} := ⟨![0, 0, 1], by decide⟩
    have huniv : (Finset.univ : Finset {f : Fin 3 → ℕ // ∑ l, f l = 1}) = {e0, e1, e2} := by
      ext ⟨f, hf⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rw [Fin.sum_univ_three] at hf
      have hcases : (f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 0) ∨ (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 0) ∨
          (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 1) := by omega
      rcases hcases with ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩
      · left; apply Subtype.ext; ext i; fin_cases i <;> simp [e0, h0, h1', h2']
      · right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [e1, h0, h1', h2']
      · right; right; apply Subtype.ext; ext i; fin_cases i <;> simp [e2, h0, h1', h2']
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [e0, e1, e2, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, fPoly_zero_eval_one,
      fPoly_one_eval_one h1, fPoly_one_eval_one h2]
    ring
  have hc2 : qpfCoeff ![n₁, n₁, n₂] (fun _ ↦ 1) 1 2 =
      ((n₁ : ℚ) ^ 2 * (n₂ : ℚ))⁻¹ *
        (2 * (((n₁ : ℚ) ^ 2 - 1) / 12) + (((n₂ : ℚ) ^ 2 - 1) / 12) +
          (((n₁ : ℚ) - 1) / 2) ^ 2 + 2 * (((n₁ : ℚ) - 1) / 2) * (((n₂ : ℚ) - 1) / 2)) := by
    rw [qpfCoeff_one_eq _ hA 2]
    have hprod : ∏ l : Fin 3, ((![n₁, n₁, n₂] : Fin 3 → ℕ) l : ℚ) = (n₁ : ℚ) ^ 2 * (n₂ : ℚ) := by
      simp [Fin.prod_univ_three, sq]
    rw [hprod]; congr 1
    let u0 : {f : Fin 3 → ℕ // ∑ l, f l = 2} := ⟨![2, 0, 0], by decide⟩
    let u1 : {f : Fin 3 → ℕ // ∑ l, f l = 2} := ⟨![0, 2, 0], by decide⟩
    let u2 : {f : Fin 3 → ℕ // ∑ l, f l = 2} := ⟨![0, 0, 2], by decide⟩
    let u3 : {f : Fin 3 → ℕ // ∑ l, f l = 2} := ⟨![1, 1, 0], by decide⟩
    let u4 : {f : Fin 3 → ℕ // ∑ l, f l = 2} := ⟨![1, 0, 1], by decide⟩
    let u5 : {f : Fin 3 → ℕ // ∑ l, f l = 2} := ⟨![0, 1, 1], by decide⟩
    have huniv : (Finset.univ : Finset {f : Fin 3 → ℕ // ∑ l, f l = 2}) =
        {u0, u1, u2, u3, u4, u5} := by
      ext ⟨f, hf⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rw [Fin.sum_univ_three] at hf
      have hcases : (f 0 = 2 ∧ f 1 = 0 ∧ f 2 = 0) ∨ (f 0 = 0 ∧ f 1 = 2 ∧ f 2 = 0) ∨
          (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 2) ∨ (f 0 = 1 ∧ f 1 = 1 ∧ f 2 = 0) ∨
          (f 0 = 1 ∧ f 1 = 0 ∧ f 2 = 1) ∨ (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 1) := by omega
      rcases hcases with ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩ |
        ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩ | ⟨h0, h1', h2'⟩
      · left; apply Subtype.ext; ext i; fin_cases i <;> simp [u0, h0, h1', h2']
      · right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [u1, h0, h1', h2']
      · right; right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [u2, h0, h1', h2']
      · right; right; right; left; apply Subtype.ext; ext i; fin_cases i <;> simp [u3, h0, h1', h2']
      · right; right; right; right; left
        apply Subtype.ext; ext i; fin_cases i <;> simp [u4, h0, h1', h2']
      · right; right; right; right; right
        apply Subtype.ext; ext i; fin_cases i <;> simp [u5, h0, h1', h2']
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [u0, u1, u2, u3, u4, u5, Fin.prod_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      fPoly_zero_eval_one, fPoly_one_eval_one h1, fPoly_one_eval_one h2,
      fPoly_two_eval_one h1, fPoly_two_eval_one h2]
    ring
  rw [hc0, hc1, hc2]
  simp only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero, ratChoose_def,
    Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
  have hn1ne : (n₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2ne : (n₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn1ne, hn2ne]; ring

/-- **Example `\ref{n1n1n2}` (`main.tex`, line 1408)**: explicit formula for `W_{n_2}(t)`. -/
theorem exmp_n1n1n2_Wn2 {n₁ n₂ : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂) (hcop : Nat.Coprime n₁ n₂)
    (t : ℕ) :
    (sylvesterWave ![n₁, n₂] ![2, 1] 0 1 1 t : ℂ) =
      (n₂ : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 n₂,
        rootOfUnity n₂ ^ (-(j : ℤ) * (t : ℤ)) / (1 - rootOfUnity n₂ ^ (j * n₁)) ^ 2 := by
  have hn : ∀ l : Fin 2, 2 ≤ (![n₁, n₂] : Fin 2 → ℕ) l := fun l ↦ by fin_cases l <;> assumption
  have hr : ∀ l : Fin 2, 1 ≤ (![2, 1] : Fin 2 → ℕ) l := fun l ↦ by fin_cases l <;> decide
  have hcop' : Pairwise fun i l : Fin 2 ↦
      Nat.Coprime ((![n₁, n₂] : Fin 2 → ℕ) i) ((![n₁, n₂] : Fin 2 → ℕ) l) := by
    intro i l hil
    fin_cases i <;> fin_cases l
    · exact absurd rfl hil
    · exact hcop
    · exact hcop.symm
    · exact absurd rfl hil
  rw [sylvesterWave_eq_waveLeadingCoeff_of_r_eq_one _ _ _ _ 1 hn hr rfl hcop' t,
    waveLeadingCoeff_def]
  have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  simp [herase]

/-- **Example `\ref{n1n1n2}` (`main.tex`, line 1407)**: leading coefficient of `W_{n_1}(t)`. -/
theorem exmp_n1n1n2_Wn1_leading {n₁ n₂ : ℕ} (t : ℤ) :
    waveLeadingCoeff ![n₁, n₂] ![2, 1] 0 1 0 t =
      ((n₁ : ℂ) ^ 2)⁻¹ * ∑ j ∈ Finset.Ico 1 n₁,
        rootOfUnity n₁ ^ (-(j : ℤ) * t) / (1 - rootOfUnity n₁ ^ (j * n₂)) := by
  rw [waveLeadingCoeff_def]
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  simp [herase]

/-- **Example `\ref{n1n1n2}` (`main.tex`, lines 1411--1415)**: Euler's recurrence
`d(t; n_1, n_1, n_2) - d(t - n_1; n_1, n_1, n_2) = d(t; n_1, n_2)` for `t ≥ n_1`. -/
theorem exmp_n1n1n2_euler_recurrence {n₁ n₂ t : ℕ} (h1 : 1 ≤ n₁) (h2 : 1 ≤ n₂) (ht : n₁ ≤ t) :
    (denumerant t ![n₁, n₁, n₂] : ℤ) - (denumerant (t - n₁) ![n₁, n₁, n₂] : ℤ) =
      (denumerant t ![n₁, n₂] : ℤ) := by
  have hgen3 := denumerant_generating_function ![n₁, n₁, n₂] (fun i ↦ by fin_cases i <;> assumption)
  have hgen2 := denumerant_generating_function ![n₁, n₂] (fun i ↦ by fin_cases i <;> assumption)
  set a : PowerSeries ℚ := 1 - PowerSeries.X ^ n₁
  set b : PowerSeries ℚ := 1 - PowerSeries.X ^ n₂
  set F3 : PowerSeries ℚ := PowerSeries.mk fun k ↦ (denumerant k ![n₁, n₁, n₂] : ℚ)
  set F2 : PowerSeries ℚ := PowerSeries.mk fun k ↦ (denumerant k ![n₁, n₂] : ℚ)
  have hmul : a * F3 = F2 := by
    have hunit : IsUnit (a * b) :=
      (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [a, Nat.ne_of_gt h1])).mul
        (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [b, Nat.ne_of_gt h2]))
    apply hunit.mul_left_cancel
    rw [Fin.prod_univ_three] at hgen3
    rw [Fin.prod_univ_two] at hgen2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hgen3 hgen2
    have h3 : F3 * (a * a * b) = 1 := hgen3
    have h2' : F2 * (a * b) = 1 := hgen2
    calc (a * b) * (a * F3) = F3 * (a * a * b) := by
          rw [mul_comm (a * b), mul_comm a F3, mul_assoc, mul_left_comm a a b, ← mul_assoc a a b]
      _ = 1 := h3
      _ = F2 * (a * b) := h2'.symm
      _ = (a * b) * F2 := mul_comm _ _
  have hcoeff := congrArg (PowerSeries.coeff t) hmul
  rw [show a * F3 = F3 - PowerSeries.X ^ n₁ * F3 by dsimp only [a]; rw [sub_mul, one_mul],
    map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left ht] at hcoeff
  simp only [F3, F2, PowerSeries.coeff_mk] at hcoeff
  exact_mod_cast hcoeff

/-- **Example `\ref{n1n1n2}` (`main.tex`, line 1413)**: explicit Sylvester-wave expansion of
`d(t; n_1, n_2)` appearing as the intermediate expression in Euler's recurrence verification. -/
theorem exmp_n1n1n2_denumerant_two_formula {n₁ n₂ : ℕ} (h1 : 2 ≤ n₁) (h2 : 2 ≤ n₂)
    (hcop : Nat.Coprime n₁ n₂) (t : ℕ) :
    (denumerant t ![n₁, n₂] : ℂ) =
      (2 * (t : ℂ) + (n₁ : ℂ) + (n₂ : ℂ)) / (2 * (n₁ : ℂ) * (n₂ : ℂ)) +
        (n₁ : ℂ)⁻¹ *
          ∑ j ∈ Finset.Ico 1 n₁, rootOfUnity n₁ ^ (-(j : ℤ) * (t : ℤ)) /
            (1 - rootOfUnity n₁ ^ (j * n₂)) +
        (n₂ : ℂ)⁻¹ *
          ∑ j ∈ Finset.Ico 1 n₂, rootOfUnity n₂ ^ (-(j : ℤ) * (t : ℤ)) /
            (1 - rootOfUnity n₂ ^ (j * n₁)) := by
  have hA : ∀ i : Fin 2, 1 ≤ (![n₁, n₂] : Fin 2 → ℕ) i := fun i ↦ by
    fin_cases i <;> simp <;> omega
  have hn : ∀ i : Fin 2, 2 ≤ (![n₁, n₂] : Fin 2 → ℕ) i := fun i ↦ by fin_cases i <;> assumption
  have hcop' : Pairwise fun i j : Fin 2 ↦
      Nat.Coprime ((![n₁, n₂] : Fin 2 → ℕ) i) ((![n₁, n₂] : Fin 2 → ℕ) j) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hcop
    · exact hcop.symm
    · exact absurd rfl hij
  have hgen : algebraMap ℚ[X] (RatFunc ℚ) (1 : ℚ[X]) /
      ((1 - RatFunc.X) ^ 0 *
        ∏ j : Fin 2, (1 - RatFunc.X ^ ((![n₁, n₂] : Fin 2 → ℕ) j)) ^ 1) =
      1 / ∏ i : Fin 2, (1 - RatFunc.X ^ ((![n₁, n₂] : Fin 2 → ℕ) i)) := by simp
  have hden := ratGenCoeff_eq_denumerant ![n₁, n₂] (fun _ ↦ 1) 0 1 ![n₁, n₂] hA
    (fun j ↦ by have := hA j; omega) hgen t
  have hdeg : (1 : ℚ[X]).degree <
      ((0 + ∑ j : Fin 2, 1 * (![n₁, n₂] : Fin 2 → ℕ) j : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_one, Fin.sum_univ_two]
    exact WithBot.coe_lt_coe.mpr (by simp; omega)
  have hdecomp := ratGenCoeff_eq_wave_decomp ![n₁, n₂] (fun _ ↦ 1) 0 1 hn (fun _ ↦ le_rfl)
    hcop' hdeg t
  rw [hden] at hdecomp
  have hdecompC := congrArg ((↑) : ℚ → ℂ) hdecomp
  push_cast at hdecompC
  rw [hdecompC, Fin.sum_univ_two]
  have hw0 := sylvesterWave_eq_waveLeadingCoeff_of_r_eq_one ![n₁, n₂] (fun _ ↦ 1) 0 1 (0 : Fin 2)
    hn (fun _ ↦ le_rfl) rfl hcop' t
  have hw1 := sylvesterWave_eq_waveLeadingCoeff_of_r_eq_one ![n₁, n₂] (fun _ ↦ 1) 0 1 (1 : Fin 2)
    hn (fun _ ↦ le_rfl) rfl hcop' t
  rw [hw0, hw1, waveLeadingCoeff_def, waveLeadingCoeff_def]
  have he0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have he1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp only [he0, he1, Finset.prod_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    pow_zero, pow_one, one_mul, Polynomial.map_one, Polynomial.eval_one]
  have hpoly : qpfPolyWave ![n₁, n₂] (fun _ ↦ 1) 0 1 (t : ℚ) =
      (2 * (t : ℚ) + (n₁ : ℚ) + (n₂ : ℚ)) / (2 * (n₁ : ℚ) * (n₂ : ℚ)) := by
    rw [← polyWave_eq_qpfPolyWave (t : ℚ) ![n₁, n₂] hA, polyWave_def]
    rw [Fin.prod_univ_two, Finset.sum_range_succ, Finset.sum_range_one]
    have hb0 : ∀ m : ℕ, 1 ≤ m → recipDegBernoulli m 0 = 1 := fun _ _ ↦ by simp
    have h0 : ∑ c : {f : Fin 2 → ℕ // ∑ i, f i = 0},
        ∏ i : Fin 2, recipDegBernoulli (![n₁, n₂] i) (c.1 i) / ((c.1 i).factorial : ℚ) = 1 := by
      have hsub : ∀ c : {f : Fin 2 → ℕ // ∑ i, f i = 0}, c = ⟨fun _ ↦ 0, by simp⟩ := fun c ↦ by
        apply Subtype.ext; ext i; have hc := c.2; rw [Fin.sum_univ_two] at hc
        fin_cases i <;> dsimp <;> omega
      rw [Finset.sum_eq_single ⟨fun _ ↦ 0, by simp⟩ (fun b _ hb ↦ absurd (hsub b) hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.factorial_zero, Nat.cast_one, div_one]
      rw [hb0 n₁ (by omega), hb0 n₂ (by omega), one_mul]
    let e0 : {f : Fin 2 → ℕ // ∑ i, f i = 1} := ⟨![1, 0], by decide⟩
    let e1 : {f : Fin 2 → ℕ // ∑ i, f i = 1} := ⟨![0, 1], by decide⟩
    have huniv : (Finset.univ : Finset {f : Fin 2 → ℕ // ∑ i, f i = 1}) = {e0, e1} := by
      ext ⟨f, hf⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rw [Fin.sum_univ_two] at hf
      have hcases : (f 0 = 1 ∧ f 1 = 0) ∨ (f 0 = 0 ∧ f 1 = 1) := by omega
      rcases hcases with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
      · left; apply Subtype.ext; ext i; fin_cases i <;> simp [e0, h0', h1']
      · right; apply Subtype.ext; ext i; fin_cases i <;> simp [e1, h0', h1']
    have h1' : ∑ c : {f : Fin 2 → ℕ // ∑ i, f i = 1},
        ∏ i : Fin 2, recipDegBernoulli (![n₁, n₂] i) (c.1 i) / ((c.1 i).factorial : ℚ) =
        -((n₁ : ℚ) - 1) / 2 - ((n₂ : ℚ) - 1) / 2 := by
      rw [huniv, Finset.sum_pair (by decide)]
      have hb1 : ∀ m : ℕ, 1 ≤ m → recipDegBernoulli m 1 = -(((m : ℚ) - 1) / 2) := fun m hm ↦ by
        have h := fPoly_eval_one hm 1; rw [fPoly_one_eval_one hm] at h
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h; linarith
      simp only [e0, e1, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
      rw [hb0 n₁ (by omega), hb0 n₂ (by omega), hb1 n₁ (by omega), hb1 n₂ (by omega)]
      ring
    rw [h0, h1', ratChoose_one, ratChoose_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_zero,
      pow_zero, pow_one, one_mul, mul_one, neg_one_mul]
    have hn1 : (n₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn2 : (n₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h12 : (n₁ : ℚ) * (n₂ : ℚ) ≠ 0 := mul_ne_zero hn1 hn2
    field_simp [hn1, hn2, h12]; ring
  rw [hpoly]; push_cast; ring

end Papers.arxiv_2104_10989
