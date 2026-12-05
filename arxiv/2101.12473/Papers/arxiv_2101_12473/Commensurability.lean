module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janne Heittokangas, Katsuya Ishizaki,
   Kazuya Tohge, Zhi-Tao Wen, "Dual exponential polynomials and a problem of Ozawa",
   arXiv:2101.12473, https://arxiv.org/abs/2101.12473, DOI: https://doi.org/10.1017/prm.2021.29.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2101_12473.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Commensurability, Constant-Multiplier Factorization, and Strong-Duality Preliminaries

This module formalizes the commensurable-frequency examples, rational frequency-ratio properties,
order-`1` constant-multiplier algebraic factorization and zero-line confinement, `ℚ`-linear
dependence versus commensurability, and strong-duality positive and negative examples from
Section 2 of `arXiv:2101.12473` under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:348-356`: `commensurableExampleF`, `commensurableExampleG`,
  `isExpCommonFactor_commensurableExampleF_pi_and_half_pi`,
  `isExpCommonFactor_commensurableExampleG_I_and_two_I`,
  `exists_pos_rat_div_of_hasCommensurableExpFreqs`,
  `exists_ne_zero_rat_div_of_areStronglyDualExpPoly`.
* `main.tex:358-364`: `exists_prod_cexp_sub_of_order_one_const_multipliers`,
  `exists_common_factor_prod_cexp_sub_of_order_one`.
* `main.tex:365-368`: `not_linearIndependent_rat_of_hasCommensurableExpFreqs`,
  `ratDepCounterexample`, `isSimpleExpPoly_ratDepCounterexample`,
  `not_linearIndependent_rat_ratDepCounterexample`,
  `not_hasCommensurableExpFreqs_ratDepCounterexample`.
* `main.tex:377-378`: `strongDualExampleF`, `strongDualExampleG`, `strongDualCounterexampleH`,
  `areStronglyDualExpPoly_strongDualExample`,
  `not_areStronglyDualExpPoly_strongDualCounterexample`.
* `main.tex:381-393`: `strongDual_product_erratum_order_one`,
  `strongDual_product_erratum_order_two`, `strongDual_sum_pow_and_product_commensurable`.
-/

public section

namespace Papers.arxiv_2101_12473

open Complex Polynomial Set Filter

private lemma isExpCommonFactor_of_common_factor {f : ℂ → ℂ} (hf : IsExpPoly f)
    (hq : 1 ≤ exactExpOrder f) {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    (hcomm : ∀ w ∈ expFreqSet (exactExpOrder f) f, ∃ n : ℕ, 1 ≤ n ∧ w = (n : ℂ) * w₀) :
    IsExpCommonFactor f w₀ := by
  refine (isExpCommonFactor_def f w₀).mpr ⟨(isSimpleExpPoly_def f).mpr ⟨hf, hq, w₀.arg,
    fun w hw ↦ ?_⟩, hw₀, hcomm⟩
  obtain ⟨n, hn, rfl⟩ := hcomm w hw
  refine ⟨(n : ℝ) * ‖w₀‖, mul_pos (Nat.cast_pos.mpr hn) (norm_pos_iff.mpr hw₀), ?_⟩
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I w₀]
  push_cast
  ring

private lemma order_one_decomp_of_sum {f : ℂ → ℂ} (W : Finset ℂ) (hW_ne : W.Nonempty)
    (hW0 : (0 : ℂ) ∉ W) (F₀ : ℂ → ℂ) (F : ℂ → ℂ → ℂ)
    (hF₀ : IsExpPolyOfOrderLe 0 F₀) (hF : ∀ w ∈ W, IsExpPolyOfOrderLe 0 (F w))
    (hF_ne : ∀ w ∈ W, F w ≠ 0)
    (hf_eq : ∀ z : ℂ, f z = F₀ z + ∑ w ∈ W, F w z * Complex.exp (w * z)) :
    IsExpPolyOfOrderLe 1 f ∧ exactExpOrder f = 1 ∧ expFreqSet 1 f = W ∧
      expMultiplier 1 f 0 = F₀ := by
  have hd := eq_zero_and_expFreqSet_eq_of_sum_eq (by omega : 1 ≤ 1) hW0 hF₀ hF hF_ne
    fun z ↦ by simpa only [pow_one] using hf_eq z
  exact ⟨hd.1, (exactExpOrder_eq_iff hd.1).mpr (Or.inr (hd.2.1 ▸ hW_ne)), hd.2.1, hd.2.2.1⟩

/-! ### 1. Commensurability Examples and Rational Frequency Ratios -/

/-- First commensurability example `exp (π z) + 3 exp (2 π z) + z exp (3 π z)`. -/
noncomputable def commensurableExampleF (z : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * z) + 3 * Complex.exp (2 * (Real.pi : ℂ) * z) +
    z * Complex.exp (3 * (Real.pi : ℂ) * z)

/-- Unapplied definitional expansion of `commensurableExampleF`. -/
theorem commensurableExampleF_def :
    commensurableExampleF = fun z ↦
      Complex.exp ((Real.pi : ℂ) * z) + 3 * Complex.exp (2 * (Real.pi : ℂ) * z) +
        z * Complex.exp (3 * (Real.pi : ℂ) * z) := by
  rfl

/-- Pointwise evaluation of `commensurableExampleF`. -/
@[simp, grind =]
theorem commensurableExampleF_apply (z : ℂ) :
    commensurableExampleF z =
      Complex.exp ((Real.pi : ℂ) * z) + 3 * Complex.exp (2 * (Real.pi : ℂ) * z) +
        z * Complex.exp (3 * (Real.pi : ℂ) * z) := by
  rfl

private lemma commensurableExampleF_freqSet :
    IsExpPoly commensurableExampleF ∧ exactExpOrder commensurableExampleF = 1 ∧
      expFreqSet 1 commensurableExampleF =
        {(Real.pi : ℂ), 2 * (Real.pi : ℂ), 3 * (Real.pi : ℂ)} := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h12 : (Real.pi : ℂ) ≠ 2 * (Real.pi : ℂ) := fun h ↦ hpi (by linear_combination -h)
  have h13 : (Real.pi : ℂ) ≠ 3 * (Real.pi : ℂ) := fun h ↦ hpi (by linear_combination -h / 2)
  have h23 : 2 * (Real.pi : ℂ) ≠ 3 * (Real.pi : ℂ) := fun h ↦ hpi (by linear_combination -h)
  let F : ℂ → ℂ → ℂ := fun w ↦
    if w = (Real.pi : ℂ) then fun _ ↦ 1
    else if w = 2 * (Real.pi : ℂ) then fun _ ↦ 3 else fun z ↦ z
  have hd := order_one_decomp_of_sum (f := commensurableExampleF)
    {(Real.pi : ℂ), 2 * (Real.pi : ℂ), 3 * (Real.pi : ℂ)} ⟨(Real.pi : ℂ), by simp⟩
    (by simp [hpi.symm]) (fun _ ↦ 0) F (isExpPolyOfOrderLe_const 0 0)
    (fun w _ ↦ by
      dsimp only [F]
      split_ifs
      · exact isExpPolyOfOrderLe_const 0 1
      · exact isExpPolyOfOrderLe_const 0 3
      · exact (isExpPolyOfOrderLe_polynomial_eval 0 Polynomial.X).congr fun z ↦ by simp)
    (fun w _ h0 ↦ by
      have hz := congr_fun h0 1
      dsimp only [F] at hz
      split_ifs at hz <;> norm_num at hz)
    (fun z ↦ by
      have hm1 : (Real.pi : ℂ) ∉ ({2 * (Real.pi : ℂ), 3 * (Real.pi : ℂ)} : Finset ℂ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
      have hm2 : 2 * (Real.pi : ℂ) ∉ ({3 * (Real.pi : ℂ)} : Finset ℂ) := by
        simp only [Finset.mem_singleton]; exact h23
      rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
      have hF1 : F (Real.pi : ℂ) z = 1 := by simp [F]
      have hF2 : F (2 * (Real.pi : ℂ)) z = 3 := by simp [F, h12.symm]
      have hF3 : F (3 * (Real.pi : ℂ)) z = z := by simp [F, h13.symm, h23.symm]
      rw [hF1, hF2, hF3, commensurableExampleF_apply]
      ring)
  exact ⟨hd.1.isExpPoly, hd.2.1, hd.2.2.1⟩

/-- Both `π` and `π / 2` are distinct common factors of `commensurableExampleF`, witnessing
non-uniqueness of common factors and `HasCommensurableExpFreqs commensurableExampleF`. -/
theorem isExpCommonFactor_commensurableExampleF_pi_and_half_pi :
    HasCommensurableExpFreqs commensurableExampleF ∧
      IsExpCommonFactor commensurableExampleF (Real.pi : ℂ) ∧
      IsExpCommonFactor commensurableExampleF ((Real.pi / 2 : ℝ) : ℂ) ∧
      (Real.pi : ℂ) ≠ ((Real.pi / 2 : ℝ) : ℂ) := by
  obtain ⟨hf_ep, hord, hfreq⟩ := commensurableExampleF_freqSet
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hhpi : ((Real.pi / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero Real.pi_ne_zero two_ne_zero)
  have hc1 : IsExpCommonFactor commensurableExampleF (Real.pi : ℂ) := by
    refine isExpCommonFactor_of_common_factor hf_ep (by omega) hpi ?_
    rw [hord, hfreq]
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨1, le_rfl, by simp⟩
    · exact ⟨2, by omega, by norm_num⟩
    · exact ⟨3, by omega, by norm_num⟩
  have hc2 : IsExpCommonFactor commensurableExampleF ((Real.pi / 2 : ℝ) : ℂ) := by
    refine isExpCommonFactor_of_common_factor hf_ep (by omega) hhpi ?_
    rw [hord, hfreq]
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨2, by omega, by push_cast; ring⟩
    · exact ⟨4, by omega, by push_cast; ring⟩
    · exact ⟨6, by omega, by push_cast; ring⟩
  refine ⟨(hasCommensurableExpFreqs_iff_exists_isExpCommonFactor _).mpr ⟨_, hc1⟩, hc1, hc2, ?_⟩
  intro heq
  linarith [Complex.ofReal_injective heq, Real.pi_pos]

/-- Second commensurability example `exp (4 i z) + exp (6 i z)`. -/
noncomputable def commensurableExampleG (z : ℂ) : ℂ :=
  Complex.exp (4 * Complex.I * z) + Complex.exp (6 * Complex.I * z)

/-- Unapplied definitional expansion of `commensurableExampleG`. -/
theorem commensurableExampleG_def :
    commensurableExampleG =
      fun z ↦ Complex.exp (4 * Complex.I * z) + Complex.exp (6 * Complex.I * z) := by
  rfl

/-- Pointwise evaluation of `commensurableExampleG`. -/
@[simp, grind =]
theorem commensurableExampleG_apply (z : ℂ) :
    commensurableExampleG z =
      Complex.exp (4 * Complex.I * z) + Complex.exp (6 * Complex.I * z) := by
  rfl

/-- Both `i` and `2 i` are distinct common factors of `commensurableExampleG`, witnessing
`HasCommensurableExpFreqs commensurableExampleG` and non-uniqueness of common factors. -/
theorem isExpCommonFactor_commensurableExampleG_I_and_two_I :
    HasCommensurableExpFreqs commensurableExampleG ∧
      IsExpCommonFactor commensurableExampleG Complex.I ∧
      IsExpCommonFactor commensurableExampleG (2 * Complex.I) ∧
      Complex.I ≠ 2 * Complex.I := by
  have h46 : (4 : ℂ) * Complex.I ≠ 6 * Complex.I := fun h ↦ by
    have := mul_right_cancel₀ Complex.I_ne_zero h; norm_num at this
  have hd := order_one_decomp_of_sum (f := commensurableExampleG)
    {4 * Complex.I, 6 * Complex.I} ⟨4 * Complex.I, by simp⟩ (by simp [Complex.I_ne_zero])
    (fun _ ↦ 0) (fun _ _ ↦ 1) (isExpPolyOfOrderLe_const 0 0)
    (fun _ _ ↦ isExpPolyOfOrderLe_const 0 1) (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0))
    (fun z ↦ by rw [Finset.sum_pair h46, commensurableExampleG_apply]; ring)
  have hc1 : IsExpCommonFactor commensurableExampleG Complex.I := by
    refine isExpCommonFactor_of_common_factor hd.1.isExpPoly (by omega) Complex.I_ne_zero ?_
    rw [hd.2.1, hd.2.2.1]
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ⟨4, by omega, by norm_num⟩
    · exact ⟨6, by omega, by norm_num⟩
  have hc2 : IsExpCommonFactor commensurableExampleG (2 * Complex.I) := by
    refine isExpCommonFactor_of_common_factor hd.1.isExpPoly (by omega)
      (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
    rw [hd.2.1, hd.2.2.1]
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ⟨2, by omega, by norm_num; ring⟩
    · exact ⟨3, by omega, by norm_num; ring⟩
  refine ⟨(hasCommensurableExpFreqs_iff_exists_isExpCommonFactor _).mpr ⟨_, hc1⟩, hc1, hc2, ?_⟩
  intro heq
  simp at heq

/-- Any two top-order frequencies of a commensurable exponential polynomial have a strictly
positive rational ratio. -/
theorem exists_pos_rat_div_of_hasCommensurableExpFreqs {f : ℂ → ℂ}
    (hf : HasCommensurableExpFreqs f) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ expFreqSet (exactExpOrder f) f)
    (hw₂ : w₂ ∈ expFreqSet (exactExpOrder f) f) :
    ∃ q : ℚ, 0 < q ∧ w₁ / w₂ = (q : ℂ) := by
  obtain ⟨-, w₀, hw₀, hcomm⟩ := (hasCommensurableExpFreqs_def f).mp hf
  obtain ⟨n₁, hn₁, rfl⟩ := hcomm w₁ hw₁
  obtain ⟨n₂, hn₂, rfl⟩ := hcomm w₂ hw₂
  refine ⟨(n₁ : ℚ) / (n₂ : ℚ), div_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂), ?_⟩
  rw [mul_div_mul_right _ _ hw₀]
  push_cast
  rfl

/-- Any two frequencies drawn from the combined top-order frequency sets of a strongly dual pair
have a nonzero rational ratio. -/
theorem exists_ne_zero_rat_div_of_areStronglyDualExpPoly {f g : ℂ → ℂ}
    (hfg : AreStronglyDualExpPoly f g) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ expFreqSet (exactExpOrder f) f ∪ expFreqSet (exactExpOrder g) g)
    (hw₂ : w₂ ∈ expFreqSet (exactExpOrder f) f ∪ expFreqSet (exactExpOrder g) g) :
    ∃ q : ℚ, q ≠ 0 ∧ w₁ / w₂ = (q : ℂ) := by
  obtain ⟨-, w₀, hw₀, hcf, hcg, -⟩ := (areStronglyDualExpPoly_def f g).mp hfg
  have hmem : ∀ w ∈ expFreqSet (exactExpOrder f) f ∪ expFreqSet (exactExpOrder g) g,
      ∃ z : ℤ, z ≠ 0 ∧ w = (z : ℂ) * w₀ := fun w hw ↦ by
    rcases Finset.mem_union.mp hw with hwf | hwg
    · obtain ⟨n, hn, rfl⟩ := hcf w hwf
      exact ⟨(n : ℤ), by omega, by simp⟩
    · obtain ⟨m, hm, rfl⟩ := hcg w hwg
      exact ⟨-(m : ℤ), by omega, by push_cast; ring⟩
  obtain ⟨z₁, hz₁, rfl⟩ := hmem w₁ hw₁
  obtain ⟨z₂, hz₂, rfl⟩ := hmem w₂ hw₂
  refine ⟨(z₁ : ℚ) / (z₂ : ℚ),
    div_ne_zero (Int.cast_ne_zero.mpr hz₁) (Int.cast_ne_zero.mpr hz₂), ?_⟩
  rw [mul_div_mul_right _ _ hw₀]
  push_cast
  rfl

/-! ### 2. Order-1 Constant-Multiplier Factorization and `ℚ`-Linear Dependence -/

private lemma eval_list_prod_X_sub_C :
    ∀ (L : List ℂ) (u : ℂ),
      ((L.map fun a ↦ Polynomial.X - Polynomial.C a).prod).eval u =
        ∏ j : Fin L.length, (u - L[j.1])
  | [], _ => by simp
  | a :: tl, u => by
    rw [List.map_cons, List.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, eval_list_prod_X_sub_C tl u]
    simp [Fin.prod_univ_succ]

/-- Order-`1` constant-multiplier commensurable factorization: if `f` has exact exponential
order `1`, common factor `w₀`, and constant degree-`1` multipliers, then
`f z = A * ∏_{j = 1}^m (exp (w₀ z) - α_j)` with `A ≠ 0` and `1 ≤ m`, and all zeros of `f` lie on
at most `m` parallel real lines `Re(w₀ z) = log ‖α_j‖` (`α_j ≠ 0`). -/
theorem exists_prod_cexp_sub_of_order_one_const_multipliers {f : ℂ → ℂ} {w₀ : ℂ}
    (hf : IsExpCommonFactor f w₀) (hq : exactExpOrder f = 1)
    (hconst : ∀ w ∈ insert 0 (expFreqSet 1 f), ∃ c : ℂ, expMultiplier 1 f w = fun _ ↦ c) :
    ∃ A : ℂ, A ≠ 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ ∃ α : Fin m → ℂ,
      (∀ z : ℂ, f z = A * ∏ j : Fin m, (Complex.exp (w₀ * z) - α j)) ∧
      {z : ℂ | f z = 0} ⊆ ⋃ j : Fin m, {z : ℂ | α j ≠ 0 ∧ (w₀ * z).re = Real.log ‖α j‖} := by
  classical
  obtain ⟨hf_simp, hw₀, hcomm⟩ := (isExpCommonFactor_def f w₀).mp hf
  rw [hq] at hcomm
  have hf_ep : IsExpPoly f := hf_simp.isExpPoly
  have hW_ne : (expFreqSet 1 f).Nonempty :=
    hq ▸ expFreqSet_nonempty_of_exactExpOrder hf_ep (by omega)
  have hconst_val : ∀ w ∈ insert 0 (expFreqSet 1 f), ∀ z : ℂ,
      expMultiplier 1 f w z = expMultiplier 1 f w 0 := fun w hw z ↦ by
    obtain ⟨c, hc⟩ := hconst w hw
    rw [congr_fun hc z, congr_fun hc 0]
  have hcomm' : ∀ w : ℂ, ∃ n : ℕ, w ∈ expFreqSet 1 f → 1 ≤ n ∧ w = (n : ℂ) * w₀ := fun w ↦ by
    by_cases hw : w ∈ expFreqSet 1 f
    · obtain ⟨n, hn, hwn⟩ := hcomm w hw
      exact ⟨n, fun _ ↦ ⟨hn, hwn⟩⟩
    · exact ⟨0, fun hw' ↦ absurd hw' hw⟩
  choose idx hidx using hcomm'
  let P : ℂ[X] := Polynomial.C (expMultiplier 1 f 0 0) +
    ∑ w ∈ expFreqSet 1 f, Polynomial.C (expMultiplier 1 f w 0) * Polynomial.X ^ idx w
  have hf_eval : ∀ z : ℂ, f z = P.eval (Complex.exp (w₀ * z)) := fun z ↦ by
    rw [← sum_expMultiplier_mul_cexp 1 hf_ep z]
    simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum]
    congr 1
    · exact hconst_val 0 (Finset.mem_insert_self 0 _) z
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [hconst_val w (Finset.mem_insert_of_mem hw) z, ← Complex.exp_nat_mul]
      congr 2
      nth_rw 1 [(hidx w hw).2]
      rw [pow_one, mul_assoc]
  obtain ⟨w_max, hw_max, -⟩ := Finset.exists_mem_eq_sup' hW_ne idx
  let k_max : ℕ := idx w_max
  have hk1 : 1 ≤ k_max := (hidx w_max hw_max).1
  have hcoeff_ne : P.coeff k_max ≠ 0 := by
    have hC0 : (Polynomial.C (expMultiplier 1 f 0 0)).coeff k_max = 0 := by
      rw [Polynomial.coeff_C]
      exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by omega)
    have hsum_c : (∑ w ∈ expFreqSet 1 f,
        Polynomial.C (expMultiplier 1 f w 0) * Polynomial.X ^ idx w).coeff k_max =
        expMultiplier 1 f w_max 0 := by
      rw [← Polynomial.lcoeff_apply (R := ℂ), map_sum, Finset.sum_eq_single w_max]
      · simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, k_max]
      · intro w hw hne
        have hidx_ne : k_max ≠ idx w := fun heq ↦ hne <| by
          rw [(hidx w hw).2, (hidx w_max hw_max).2, ← heq]
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hidx_ne]
      · exact fun hnot ↦ absurd hw_max hnot
    dsimp only [P]
    rw [Polynomial.coeff_add, hC0, zero_add, hsum_c]
    intro h0
    refine ((mem_expFreqSet_iff (by omega)).mp hw_max).2 ?_
    ext z
    rw [hconst_val w_max (Finset.mem_insert_of_mem hw_max) z, h0, Pi.zero_apply]
  have hdeg_ge : 1 ≤ P.natDegree := hk1.trans (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_ge
  let L : List ℂ := P.roots.toList
  have hL_len : L.length = P.natDegree := by
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree]
  let A : ℂ := P.leadingCoeff
  have hA : A ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  let α : Fin L.length → ℂ := fun j ↦ L[j.1]
  have hfac_poly : Polynomial.C A * (P.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
      P := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  have hfac : ∀ z : ℂ, f z = A * ∏ j : Fin L.length, (Complex.exp (w₀ * z) - α j) := fun z ↦ by
    rw [hf_eval z, ← hfac_poly, Polynomial.eval_mul, Polynomial.eval_C,
      ← Multiset.coe_toList P.roots, Multiset.map_coe, Multiset.prod_coe,
      eval_list_prod_X_sub_C]
  refine ⟨A, hA, L.length, hL_len ▸ hdeg_ge, α, hfac, fun z hz ↦ ?_⟩
  have hprod0 : (∏ j : Fin L.length, (Complex.exp (w₀ * z) - α j)) = 0 :=
    (mul_eq_zero.mp ((hfac z).symm.trans hz)).resolve_left hA
  obtain ⟨j, -, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
  have hexp_eq : Complex.exp (w₀ * z) = α j := sub_eq_zero.mp hj0
  have hα_ne : α j ≠ 0 := hexp_eq ▸ Complex.exp_ne_zero (w₀ * z)
  refine Set.mem_iUnion.mpr ⟨j, hα_ne, ?_⟩
  have hnorm : Real.exp (w₀ * z).re = ‖α j‖ := by rw [← Complex.norm_exp, hexp_eq]
  rw [← hnorm, Real.log_exp]

/-- Existential common-factor form of order-`1` constant-multiplier factorization for any
commensurable exponential polynomial of exact order `1`. -/
theorem exists_common_factor_prod_cexp_sub_of_order_one {f : ℂ → ℂ}
    (hf : HasCommensurableExpFreqs f) (hq : exactExpOrder f = 1)
    (hconst : ∀ w ∈ insert 0 (expFreqSet 1 f), ∃ c : ℂ, expMultiplier 1 f w = fun _ ↦ c) :
    ∃ w₀ : ℂ, w₀ ≠ 0 ∧ ∃ A : ℂ, A ≠ 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ ∃ α : Fin m → ℂ,
      (∀ z : ℂ, f z = A * ∏ j : Fin m, (Complex.exp (w₀ * z) - α j)) ∧
      {z : ℂ | f z = 0} ⊆ ⋃ j : Fin m, {z : ℂ | α j ≠ 0 ∧ (w₀ * z).re = Real.log ‖α j‖} := by
  obtain ⟨w₀, hw₀⟩ := (hasCommensurableExpFreqs_iff_exists_isExpCommonFactor f).mp hf
  exact ⟨w₀, ((isExpCommonFactor_def f w₀).mp hw₀).2.1,
    exists_prod_cexp_sub_of_order_one_const_multipliers hw₀ hq hconst⟩

/-- Any commensurable exponential polynomial having at least two distinct top-order frequencies
has a `ℚ`-linearly dependent frequency set. -/
theorem not_linearIndependent_rat_of_hasCommensurableExpFreqs {f : ℂ → ℂ}
    (hf : HasCommensurableExpFreqs f) (hcard : 2 ≤ (expFreqSet (exactExpOrder f) f).card) :
    ¬ LinearIndependent ℚ (fun w : expFreqSet (exactExpOrder f) f ↦ (w : ℂ)) := by
  classical
  let W := expFreqSet (exactExpOrder f) f
  have hcardW : 1 < W.card := by dsimp only [W]; omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hcardW
  obtain ⟨q, -, hdiv⟩ := exists_pos_rat_div_of_hasCommensurableExpFreqs hf hw₁ hw₂
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ zero_notMem_expFreqSet _ f (h0 ▸ hw₂)
  have hrel : w₁ = (q : ℂ) * w₂ := (div_eq_iff hw₂_ne).mp hdiv
  let i₁ : W := ⟨w₁, hw₁⟩
  let i₂ : W := ⟨w₂, hw₂⟩
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg Subtype.val h)
  rw [not_linearIndependent_iff]
  refine ⟨{i₁, i₂}, fun i ↦ if i = i₁ then 1 else -q, ?_, i₁, by simp, by simp⟩
  rw [Finset.sum_pair hi_ne]
  simp only [↓reduceIte, hi_ne.symm, one_smul, neg_smul, Rat.smul_def, i₁, i₂]
  rw [hrel, add_neg_cancel]

/-- Counterexample `exp z + exp (√2 z) + exp ((√2 - 1) z)` whose frequencies are `ℚ`-linearly
dependent yet not commensurable. -/
noncomputable def ratDepCounterexample (z : ℂ) : ℂ :=
  Complex.exp z + Complex.exp ((Real.sqrt 2 : ℂ) * z) +
    Complex.exp (((Real.sqrt 2 - 1 : ℝ) : ℂ) * z)

/-- Unapplied definitional expansion of `ratDepCounterexample`. -/
theorem ratDepCounterexample_def :
    ratDepCounterexample = fun z ↦
      Complex.exp z + Complex.exp ((Real.sqrt 2 : ℂ) * z) +
        Complex.exp (((Real.sqrt 2 - 1 : ℝ) : ℂ) * z) := by
  rfl

/-- Pointwise evaluation of `ratDepCounterexample`. -/
@[simp, grind =]
theorem ratDepCounterexample_apply (z : ℂ) :
    ratDepCounterexample z =
      Complex.exp z + Complex.exp ((Real.sqrt 2 : ℂ) * z) +
        Complex.exp (((Real.sqrt 2 - 1 : ℝ) : ℂ) * z) := by
  rfl

private lemma sqrt_two_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma ratDepCounterexample_freqSet :
    IsExpPoly ratDepCounterexample ∧ exactExpOrder ratDepCounterexample = 1 ∧
      expFreqSet 1 ratDepCounterexample =
        {1, (Real.sqrt 2 : ℂ), ((Real.sqrt 2 - 1 : ℝ) : ℂ)} := by
  obtain ⟨hs2_gt1, hs2_lt2⟩ := sqrt_two_bounds
  have h12 : (1 : ℂ) ≠ (Real.sqrt 2 : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have h13 : (1 : ℂ) ≠ ((Real.sqrt 2 - 1 : ℝ) : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have h23 : (Real.sqrt 2 : ℂ) ≠ ((Real.sqrt 2 - 1 : ℝ) : ℂ) := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hW0 : (0 : ℂ) ∉ ({1, (Real.sqrt 2 : ℂ), ((Real.sqrt 2 - 1 : ℝ) : ℂ)} : Finset ℂ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨zero_ne_one, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hre := congrArg Complex.re h; simp at hre; linarith
    · have hre := congrArg Complex.re h; simp at hre; linarith
  have hd := order_one_decomp_of_sum (f := ratDepCounterexample)
    {1, (Real.sqrt 2 : ℂ), ((Real.sqrt 2 - 1 : ℝ) : ℂ)} ⟨1, by simp⟩ hW0
    (fun _ ↦ 0) (fun _ _ ↦ 1) (isExpPolyOfOrderLe_const 0 0)
    (fun _ _ ↦ isExpPolyOfOrderLe_const 0 1) (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0))
    (fun z ↦ by
      have hm1 : (1 : ℂ) ∉ ({(Real.sqrt 2 : ℂ), ((Real.sqrt 2 - 1 : ℝ) : ℂ)} : Finset ℂ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
      have hm2 : (Real.sqrt 2 : ℂ) ∉ ({((Real.sqrt 2 - 1 : ℝ) : ℂ)} : Finset ℂ) := by
        simp only [Finset.mem_singleton]; exact h23
      rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton,
        ratDepCounterexample_apply]
      simp only [one_mul]
      ring)
  exact ⟨hd.1.isExpPoly, hd.2.1, hd.2.2.1⟩

/-- `ratDepCounterexample` is a simple exponential polynomial of exact order `1`. -/
theorem isSimpleExpPoly_ratDepCounterexample : IsSimpleExpPoly ratDepCounterexample := by
  obtain ⟨hf_ep, hord, hfreq⟩ := ratDepCounterexample_freqSet
  obtain ⟨hs2_gt1, -⟩ := sqrt_two_bounds
  refine (isSimpleExpPoly_def _).mpr ⟨hf_ep, by omega, 0, fun w hw ↦ ?_⟩
  rw [hord, hfreq] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨1, one_pos, by simp⟩
  · exact ⟨Real.sqrt 2, by linarith, by simp⟩
  · exact ⟨Real.sqrt 2 - 1, by linarith, by simp⟩

/-- The top-order frequency set `{1, √2, √2 - 1}` of `ratDepCounterexample` is linearly dependent
over `ℚ`. -/
theorem not_linearIndependent_rat_ratDepCounterexample :
    ¬ LinearIndependent ℚ
      (fun w : expFreqSet (exactExpOrder ratDepCounterexample) ratDepCounterexample ↦ (w : ℂ)) := by
  classical
  obtain ⟨-, hord, hfreq⟩ := ratDepCounterexample_freqSet
  obtain ⟨hs2_gt1, hs2_lt2⟩ := sqrt_two_bounds
  let W := expFreqSet (exactExpOrder ratDepCounterexample) ratDepCounterexample
  have hw_eq : W = {1, (Real.sqrt 2 : ℂ), ((Real.sqrt 2 - 1 : ℝ) : ℂ)} := by
    dsimp only [W]; rw [hord, hfreq]
  let i₁ : W := ⟨1, by rw [hw_eq]; simp⟩
  let i₂ : W := ⟨(Real.sqrt 2 : ℂ), by rw [hw_eq]; simp⟩
  let i₃ : W := ⟨((Real.sqrt 2 - 1 : ℝ) : ℂ), by rw [hw_eq]; simp⟩
  have h12 : i₁ ≠ i₂ := fun h ↦ by
    have hre := congrArg (fun x : W ↦ x.1.re) h; simp [i₁, i₂] at hre; linarith
  have h13 : i₁ ≠ i₃ := fun h ↦ by
    have hre := congrArg (fun x : W ↦ x.1.re) h; simp [i₁, i₃] at hre; linarith
  have h23 : i₂ ≠ i₃ := fun h ↦ by
    have hre := congrArg (fun x : W ↦ x.1.re) h; simp [i₂, i₃] at hre; linarith
  rw [not_linearIndependent_iff]
  refine ⟨{i₁, i₂, i₃}, fun i ↦ if i = i₂ then -1 else 1, ?_, i₁, by simp, by simp [h12]⟩
  have hm1 : i₁ ∉ ({i₂, i₃} : Finset W) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  have hm2 : i₂ ∉ ({i₃} : Finset W) := by simp only [Finset.mem_singleton]; exact h23
  rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton]
  simp only [h12, ↓reduceIte, h23.symm, one_smul, neg_smul, i₁, i₂, i₃]
  push_cast
  ring

/-- `ratDepCounterexample` does not have commensurable frequencies, showing that `ℚ`-linear
dependence of frequencies does not imply commensurability. -/
theorem not_hasCommensurableExpFreqs_ratDepCounterexample :
    ¬ HasCommensurableExpFreqs ratDepCounterexample := by
  intro hcomm
  obtain ⟨-, hord, hfreq⟩ := ratDepCounterexample_freqSet
  have hw₁ : (Real.sqrt 2 : ℂ) ∈
      expFreqSet (exactExpOrder ratDepCounterexample) ratDepCounterexample := by
    rw [hord, hfreq]; simp
  have hw₂ : (1 : ℂ) ∈
      expFreqSet (exactExpOrder ratDepCounterexample) ratDepCounterexample := by
    rw [hord, hfreq]; simp
  obtain ⟨q, -, hdiv⟩ := exists_pos_rat_div_of_hasCommensurableExpFreqs hcomm hw₁ hw₂
  rw [div_one] at hdiv
  have hrat : Real.sqrt 2 = (q : ℝ) := by
    simpa using congrArg Complex.re hdiv
  exact irrational_sqrt_two.ne_rat q hrat

/-! ### 3. Strong-Duality Positive and Negative Examples -/

/-- First function `1 + z exp z + 2 exp (3 z)` in the strong-duality examples. -/
noncomputable def strongDualExampleF (z : ℂ) : ℂ :=
  1 + z * Complex.exp z + 2 * Complex.exp (3 * z)

/-- Unapplied definitional expansion of `strongDualExampleF`. -/
theorem strongDualExampleF_def :
    strongDualExampleF = fun z ↦ 1 + z * Complex.exp z + 2 * Complex.exp (3 * z) := by
  rfl

/-- Pointwise evaluation of `strongDualExampleF`. -/
@[simp, grind =]
theorem strongDualExampleF_apply (z : ℂ) :
    strongDualExampleF z = 1 + z * Complex.exp z + 2 * Complex.exp (3 * z) := by
  rfl

/-- Strongly dual partner `1 - exp (-z)` of `strongDualExampleF`. -/
noncomputable def strongDualExampleG (z : ℂ) : ℂ :=
  1 - Complex.exp (-z)

/-- Unapplied definitional expansion of `strongDualExampleG`. -/
theorem strongDualExampleG_def :
    strongDualExampleG = fun z ↦ 1 - Complex.exp (-z) := by
  rfl

/-- Pointwise evaluation of `strongDualExampleG`. -/
@[simp, grind =]
theorem strongDualExampleG_apply (z : ℂ) :
    strongDualExampleG z = 1 - Complex.exp (-z) := by
  rfl

/-- Dual but non-strongly-dual partner `1 - exp (-z) + 2 z^2 exp (-2 z)` of
`strongDualExampleF`. -/
noncomputable def strongDualCounterexampleH (z : ℂ) : ℂ :=
  1 - Complex.exp (-z) + 2 * z ^ 2 * Complex.exp (-2 * z)

/-- Unapplied definitional expansion of `strongDualCounterexampleH`. -/
theorem strongDualCounterexampleH_def :
    strongDualCounterexampleH =
      fun z ↦ 1 - Complex.exp (-z) + 2 * z ^ 2 * Complex.exp (-2 * z) := by
  rfl

/-- Pointwise evaluation of `strongDualCounterexampleH`. -/
@[simp, grind =]
theorem strongDualCounterexampleH_apply (z : ℂ) :
    strongDualCounterexampleH z =
      1 - Complex.exp (-z) + 2 * z ^ 2 * Complex.exp (-2 * z) := by
  rfl

private lemma strongDualExamples_freqSets :
    (IsExpPoly strongDualExampleF ∧ exactExpOrder strongDualExampleF = 1 ∧
      expFreqSet 1 strongDualExampleF = {1, 3}) ∧
    (IsExpPoly strongDualExampleG ∧ exactExpOrder strongDualExampleG = 1 ∧
      expFreqSet 1 strongDualExampleG = {-1}) ∧
    (IsExpPoly strongDualCounterexampleH ∧ exactExpOrder strongDualCounterexampleH = 1 ∧
      expFreqSet 1 strongDualCounterexampleH = {-1, -2}) := by
  let Ff : ℂ → ℂ → ℂ := fun w ↦ if w = 1 then fun z ↦ z else fun _ ↦ 2
  have hdf := order_one_decomp_of_sum (f := strongDualExampleF) {1, 3} ⟨1, by simp⟩
    (by norm_num) (fun _ ↦ 1) Ff (isExpPolyOfOrderLe_const 0 1)
    (fun w _ ↦ by
      dsimp only [Ff]
      split_ifs
      · exact (isExpPolyOfOrderLe_polynomial_eval 0 Polynomial.X).congr fun z ↦ by simp
      · exact isExpPolyOfOrderLe_const 0 2)
    (fun w _ h0 ↦ by
      have hz := congr_fun h0 1
      dsimp only [Ff] at hz
      split_ifs at hz <;> norm_num at hz)
    (fun z ↦ by
      rw [Finset.sum_pair (by norm_num : (1 : ℂ) ≠ 3), strongDualExampleF_apply]
      have h1 : Ff 1 z = z := by simp [Ff]
      have h3 : Ff 3 z = 2 := by simp [Ff, (by norm_num : (3 : ℂ) ≠ 1)]
      rw [h1, h3]
      simp only [one_mul]
      ring)
  have hdg := order_one_decomp_of_sum (f := strongDualExampleG) {-1} ⟨-1, by simp⟩
    (by norm_num) (fun _ ↦ 1) (fun _ _ ↦ -1) (isExpPolyOfOrderLe_const 0 1)
    (fun _ _ ↦ isExpPolyOfOrderLe_const 0 (-1))
    (fun _ _ h0 ↦ by have := congr_fun h0 0; norm_num at this)
    (fun z ↦ by
      rw [Finset.sum_singleton, strongDualExampleG_apply]
      simp only [neg_one_mul]
      ring)
  let Fh : ℂ → ℂ → ℂ := fun w ↦ if w = -1 then fun _ ↦ -1 else fun z ↦ 2 * z ^ 2
  have hdh := order_one_decomp_of_sum (f := strongDualCounterexampleH) {-1, -2}
    ⟨-1, by simp⟩ (by norm_num) (fun _ ↦ 1) Fh (isExpPolyOfOrderLe_const 0 1)
    (fun w _ ↦ by
      dsimp only [Fh]
      split_ifs
      · exact isExpPolyOfOrderLe_const 0 (-1)
      · exact (isExpPolyOfOrderLe_polynomial_eval 0 (Polynomial.C 2 * Polynomial.X ^ 2)).congr
          fun z ↦ by simp)
    (fun w _ h0 ↦ by
      have hz := congr_fun h0 1
      dsimp only [Fh] at hz
      split_ifs at hz <;> norm_num at hz)
    (fun z ↦ by
      rw [Finset.sum_pair (by norm_num : (-1 : ℂ) ≠ -2), strongDualCounterexampleH_apply]
      have h1 : Fh (-1) z = -1 := by simp [Fh]
      have h2 : Fh (-2) z = 2 * z ^ 2 := by simp [Fh, (by norm_num : (-2 : ℂ) ≠ -1)]
      rw [h1, h2]
      simp only [neg_one_mul]
      ring)
  exact ⟨⟨hdf.1.isExpPoly, hdf.2.1, hdf.2.2.1⟩, ⟨hdg.1.isExpPoly, hdg.2.1, hdg.2.2.1⟩,
    ⟨hdh.1.isExpPoly, hdh.2.1, hdh.2.2.1⟩⟩

/-- `strongDualExampleF` (`1 + z exp z + 2 exp (3 z)`) and `strongDualExampleG` (`1 - exp (-z)`)
are strongly dual exponential polynomials. -/
theorem areStronglyDualExpPoly_strongDualExample :
    AreStronglyDualExpPoly strongDualExampleF strongDualExampleG := by
  obtain ⟨⟨hf_ep, hfo, hff⟩, ⟨hg_ep, hgo, hgf⟩, -⟩ := strongDualExamples_freqSets
  have hdual : AreDualExpPoly strongDualExampleF strongDualExampleG := by
    refine (areDualExpPoly_def _ _).mpr ⟨hf_ep, hg_ep, by omega, hfo.trans hgo.symm, 0,
      fun w hw ↦ ?_, fun lam hlam ↦ ?_⟩
    · rw [hfo, hff] at hw
      rcases (by simpa using hw : w = 1 ∨ w = 3) with rfl | rfl
      · exact ⟨1, one_pos, by simp⟩
      · exact ⟨3, by norm_num, by simp⟩
    · rw [hgo, hgf, Finset.mem_singleton] at hlam
      subst hlam
      exact ⟨1, one_pos, by simp [Complex.exp_pi_mul_I]⟩
  refine (areStronglyDualExpPoly_def _ _).mpr ⟨hdual, 1, one_ne_zero, fun w hw ↦ ?_,
    fun lam hlam ↦ ?_, 0, fun w hw lam hlam ↦ ?_⟩
  · rw [hfo, hff] at hw
    rcases (by simpa using hw : w = 1 ∨ w = 3) with rfl | rfl
    · exact ⟨1, le_rfl, by simp⟩
    · exact ⟨3, by omega, by norm_num⟩
  · rw [hgo, hgf, Finset.mem_singleton] at hlam
    subst hlam; exact ⟨1, le_rfl, by simp⟩
  · rw [hfo, hff] at hw
    rw [hgo, hgf, Finset.mem_singleton] at hlam
    subst hlam
    rcases (by simpa using hw : w = 1 ∨ w = 3) with rfl | rfl
    · exact ⟨0, le_rfl, by simp⟩
    · exact ⟨2, by norm_num, by norm_num⟩

/-- `strongDualExampleF` and `strongDualCounterexampleH` are dual and both have commensurable
frequencies, yet they are *not* strongly dual. -/
theorem not_areStronglyDualExpPoly_strongDualCounterexample :
    AreDualExpPoly strongDualExampleF strongDualCounterexampleH ∧
      HasCommensurableExpFreqs strongDualCounterexampleH ∧
      ¬ AreStronglyDualExpPoly strongDualExampleF strongDualCounterexampleH := by
  obtain ⟨⟨hf_ep, hfo, hff⟩, -, ⟨hh_ep, hho, hhf⟩⟩ := strongDualExamples_freqSets
  have hdual : AreDualExpPoly strongDualExampleF strongDualCounterexampleH := by
    refine (areDualExpPoly_def _ _).mpr ⟨hf_ep, hh_ep, by omega, hfo.trans hho.symm, 0,
      fun w hw ↦ ?_, fun lam hlam ↦ ?_⟩
    · rw [hfo, hff] at hw
      rcases (by simpa using hw : w = 1 ∨ w = 3) with rfl | rfl
      · exact ⟨1, one_pos, by simp⟩
      · exact ⟨3, by norm_num, by simp⟩
    · rw [hho, hhf] at hlam
      rcases (by simpa using hlam : lam = -1 ∨ lam = -2) with rfl | rfl
      · exact ⟨1, one_pos, by simp [Complex.exp_pi_mul_I]⟩
      · exact ⟨2, by norm_num, by simp [Complex.exp_pi_mul_I]⟩
  have hcomm_h : HasCommensurableExpFreqs strongDualCounterexampleH := by
    refine (hasCommensurableExpFreqs_def _).mpr ⟨hdual.isSimpleExpPoly_right, -1,
      neg_ne_zero.mpr one_ne_zero, fun lam hlam ↦ ?_⟩
    rw [hho, hhf] at hlam
    rcases (by simpa using hlam : lam = -1 ∨ lam = -2) with rfl | rfl
    · exact ⟨1, le_rfl, by simp⟩
    · exact ⟨2, by omega, by norm_num⟩
  refine ⟨hdual, hcomm_h, fun hstrong ↦ ?_⟩
  obtain ⟨-, -, -, -, -, η, hη⟩ := (areStronglyDualExpPoly_def _ _).mp hstrong
  have hw3 : (3 : ℂ) ∈ expFreqSet (exactExpOrder strongDualExampleF) strongDualExampleF := by
    rw [hfo, hff]; simp
  have hw1 : (1 : ℂ) ∈ expFreqSet (exactExpOrder strongDualExampleF) strongDualExampleF := by
    rw [hfo, hff]; simp
  have hl1 : (-1 : ℂ) ∈
      expFreqSet (exactExpOrder strongDualCounterexampleH) strongDualCounterexampleH := by
    rw [hho, hhf]; simp
  have hl2 : (-2 : ℂ) ∈
      expFreqSet (exactExpOrder strongDualCounterexampleH) strongDualCounterexampleH := by
    rw [hho, hhf]; simp
  obtain ⟨r₁, hr₁, hs₁⟩ := hη 3 hw3 (-1) hl1
  obtain ⟨r₂, hr₂, hs₂⟩ := hη 1 hw1 (-2) hl2
  have hcomb : ((r₁ + 2 * r₂ : ℝ) : ℂ) * Complex.exp ((η : ℂ) * Complex.I) = 0 := by
    push_cast
    linear_combination -hs₁ - 2 * hs₂
  have hr_sum : r₁ + 2 * r₂ = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right (Complex.exp_ne_zero _))
  have hr₁0 : r₁ = 0 := by linarith
  rw [hr₁0, Complex.ofReal_zero, zero_mul] at hs₁
  norm_num at hs₁

/-! ### 4. Section 2 Product Commensurability: Counterexamples and Sharp Repair -/

private lemma iterate_deriv_const_eq_zero_local (n : ℕ) (c : ℂ) (hn : 1 ≤ n) :
    deriv^[n] (fun _ : ℂ ↦ c) = 0 := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  have hd : deriv (fun _ : ℂ ↦ c) = 0 := by ext; simp
  rw [Function.iterate_add_apply, Function.iterate_one, hd]
  induction n' with
  | zero => rfl
  | succ n' ih => rw [Function.iterate_succ_apply', ih]; ext; simp

private lemma iterate_deriv_cexp_const_mul (a : ℂ) (n : ℕ) :
    deriv^[n] (fun z : ℂ ↦ Complex.exp (a * z)) = fun z ↦ a ^ n * Complex.exp (a * z) := by
  induction n with
  | zero => ext z; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext z
    have hd : HasDerivAt (fun w : ℂ ↦ a ^ n * Complex.exp (a * w))
        (a ^ n * (a * Complex.exp (a * z))) z := by
      have h1 : HasDerivAt (fun w : ℂ ↦ a * w) a z := by
        simpa using (hasDerivAt_id z).const_mul a
      convert (h1.cexp).const_mul (a ^ n) using 1
      ring
    rw [hd.deriv, pow_succ]
    ring

private lemma iterate_deriv_one_add_cexp {k : ℕ} (hk : 1 ≤ k) :
    deriv^[k] (fun z : ℂ ↦ (1 : ℂ) + Complex.exp z) = fun z ↦ Complex.exp z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Function.iterate_add_apply, Function.iterate_one]
  have hd1 : deriv (fun z : ℂ ↦ (1 : ℂ) + Complex.exp z) = fun z ↦ Complex.exp z := by
    ext z
    have h : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + Complex.exp w) (0 + Complex.exp z) z :=
      (hasDerivAt_const z (1 : ℂ)).add (Complex.hasDerivAt_exp z)
    simp [h.deriv]
  rw [hd1]
  have h1 := iterate_deriv_cexp_const_mul 1 m
  simp only [one_mul, one_pow] at h1
  exact h1

private lemma strongDual_order_two_single_props {F : ℂ → ℂ} (hF_ep : IsExpPolyOfOrderLe 1 F)
    (hF_ne : F ≠ 0) :
    let f : ℂ → ℂ := fun z ↦ F z * Complex.exp (z ^ 2)
    let g : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ 2)
    AreStronglyDualExpPoly f g ∧ exactExpOrder f = 2 ∧ exactExpOrder g = 2 ∧
      expFreqSet 2 f = {1} ∧ expFreqSet 2 g = {-1} ∧
      expMultiplier 2 f 0 = 0 ∧ expMultiplier 2 g 0 = 0 := by
  intro f g
  have hf_decomp := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 2) (by omega)
    (f := f) (W := {1}) (F₀ := 0) (F := fun _ ↦ F)
    (by simp) (isExpPolyOfOrderLe_zero_fun 1) (fun _ _ ↦ hF_ep) (fun _ _ ↦ hF_ne)
    (fun z ↦ by simp [f])
  have hg_decomp := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 2) (by omega)
    (f := g) (W := {-1}) (F₀ := 0) (F := fun _ _ ↦ 1)
    (by simp) (isExpPolyOfOrderLe_zero_fun 1) (fun _ _ ↦ isExpPolyOfOrderLe_const 1 1)
    (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0))
    (fun z ↦ by simp [g])
  have hf_ord : exactExpOrder f = 2 :=
    (exactExpOrder_eq_iff hf_decomp.1).mpr (Or.inr (by rw [hf_decomp.2.1]; simp))
  have hg_ord : exactExpOrder g = 2 :=
    (exactExpOrder_eq_iff hg_decomp.1).mpr (Or.inr (by rw [hg_decomp.2.1]; simp))
  have hdual : AreDualExpPoly f g := by
    refine (areDualExpPoly_def f g).mpr ⟨hf_decomp.1.isExpPoly, hg_decomp.1.isExpPoly,
      by omega, hf_ord.trans hg_ord.symm, 0, fun w hw ↦ ?_, fun lam hlam ↦ ?_⟩
    · rw [hf_ord, hf_decomp.2.1, Finset.mem_singleton] at hw
      subst hw; exact ⟨1, one_pos, by simp⟩
    · rw [hg_ord, hg_decomp.2.1, Finset.mem_singleton] at hlam
      subst hlam; exact ⟨1, one_pos, by simp [Complex.exp_pi_mul_I]⟩
  have hstrong : AreStronglyDualExpPoly f g := by
    refine (areStronglyDualExpPoly_def f g).mpr ⟨hdual, 1, one_ne_zero, fun w hw ↦ ?_,
      fun lam hlam ↦ ?_, 0, fun w hw lam hlam ↦ ?_⟩
    · rw [hf_ord, hf_decomp.2.1, Finset.mem_singleton] at hw
      subst hw; exact ⟨1, le_rfl, by simp⟩
    · rw [hg_ord, hg_decomp.2.1, Finset.mem_singleton] at hlam
      subst hlam; exact ⟨1, le_rfl, by simp⟩
    · rw [hf_ord, hf_decomp.2.1, Finset.mem_singleton] at hw
      rw [hg_ord, hg_decomp.2.1, Finset.mem_singleton] at hlam
      subst hw; subst hlam; exact ⟨0, le_rfl, by simp⟩
  exact ⟨hstrong, hf_ord, hg_ord, hf_decomp.2.1, hg_decomp.2.1, hf_decomp.2.2.1, hg_decomp.2.2.1⟩

/-- **Erratum counterexample (order `1`) to Section 2 product commensurability**
(`main.tex:392-393`): `f(z) = 1 + exp z` and `g(z) = exp (-z)` are strongly dual of exact order `1`
with constant degree-`0` multipliers `F₀ = 1` and `G₀ = 0`, yet `(f - F₀) * (g - G₀) ≡ 1` and
`deriv^[k] f * deriv^[ℓ] g ≡ (-1)^ℓ` (`k, ℓ ≥ 1`) drop into `Exp_0` and fail
`HasCommensurableExpFreqs`. -/
theorem strongDual_product_erratum_order_one :
    let f : ℂ → ℂ := fun z ↦ 1 + Complex.exp z
    let g : ℂ → ℂ := fun z ↦ Complex.exp (-z)
    AreStronglyDualExpPoly f g ∧
      exactExpOrder f = 1 ∧ exactExpOrder g = 1 ∧
      expMultiplier 1 f 0 = (fun _ ↦ 1) ∧ expMultiplier 1 g 0 = (fun _ ↦ 0) ∧
      (fun z ↦ (f z - expMultiplier 1 f 0 z) * (g z - expMultiplier 1 g 0 z)) = (fun _ ↦ 1) ∧
      ¬ HasCommensurableExpFreqs
        (fun z ↦ (f z - expMultiplier 1 f 0 z) * (g z - expMultiplier 1 g 0 z)) ∧
      ∀ {k ℓ : ℕ}, 1 ≤ k → 1 ≤ ℓ →
        (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z) = (fun _ ↦ (-1 : ℂ) ^ ℓ) ∧
        ¬ HasCommensurableExpFreqs (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z) := by
  intro f g
  have hf_decomp := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl
    (f := f) (W := {1}) (F₀ := fun _ ↦ 1) (F := fun _ _ ↦ 1)
    (by simp) (isExpPolyOfOrderLe_const 0 1) (fun _ _ ↦ isExpPolyOfOrderLe_const 0 1)
    (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0)) (fun z ↦ by simp [f])
  have hg_decomp := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl
    (f := g) (W := {-1}) (F₀ := fun _ ↦ 0) (F := fun _ _ ↦ 1)
    (by simp) (isExpPolyOfOrderLe_const 0 0) (fun _ _ ↦ isExpPolyOfOrderLe_const 0 1)
    (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0)) (fun z ↦ by simp [g])
  have hf_ord : exactExpOrder f = 1 :=
    (exactExpOrder_eq_iff hf_decomp.1).mpr (Or.inr (by rw [hf_decomp.2.1]; simp))
  have hg_ord : exactExpOrder g = 1 :=
    (exactExpOrder_eq_iff hg_decomp.1).mpr (Or.inr (by rw [hg_decomp.2.1]; simp))
  have hdual : AreDualExpPoly f g := by
    refine (areDualExpPoly_def f g).mpr ⟨hf_decomp.1.isExpPoly, hg_decomp.1.isExpPoly,
      by omega, hf_ord.trans hg_ord.symm, 0, fun w hw ↦ ?_, fun lam hlam ↦ ?_⟩
    · rw [hf_ord, hf_decomp.2.1, Finset.mem_singleton] at hw
      subst hw; exact ⟨1, one_pos, by simp⟩
    · rw [hg_ord, hg_decomp.2.1, Finset.mem_singleton] at hlam
      subst hlam; exact ⟨1, one_pos, by simp [Complex.exp_pi_mul_I]⟩
  have hstrong : AreStronglyDualExpPoly f g := by
    refine (areStronglyDualExpPoly_def f g).mpr ⟨hdual, 1, one_ne_zero, fun w hw ↦ ?_,
      fun lam hlam ↦ ?_, 0, fun w hw lam hlam ↦ ?_⟩
    · rw [hf_ord, hf_decomp.2.1, Finset.mem_singleton] at hw
      subst hw; exact ⟨1, le_rfl, by simp⟩
    · rw [hg_ord, hg_decomp.2.1, Finset.mem_singleton] at hlam
      subst hlam; exact ⟨1, le_rfl, by simp⟩
    · rw [hf_ord, hf_decomp.2.1, Finset.mem_singleton] at hw
      rw [hg_ord, hg_decomp.2.1, Finset.mem_singleton] at hlam
      subst hw; subst hlam; exact ⟨0, le_rfl, by simp⟩
  have hsub_eq : (fun z ↦ (f z - expMultiplier 1 f 0 z) * (g z - expMultiplier 1 g 0 z)) =
      fun _ ↦ 1 := by
    ext z
    rw [hf_decomp.2.2.1, hg_decomp.2.2.1]
    simp [f, g, ← Complex.exp_add]
  have hnot_const : ∀ c : ℂ, ¬ HasCommensurableExpFreqs (fun _ : ℂ ↦ c) := fun c hc ↦ by
    have h1 := ((isSimpleExpPoly_def _).mp ((hasCommensurableExpFreqs_def _).mp hc).1).2.1
    have h0 : exactExpOrder (fun _ : ℂ ↦ c) = 0 :=
      Nat.eq_zero_of_le_zero (exactExpOrder_le_of_isExpPolyOfOrderLe (isExpPolyOfOrderLe_const 0 c))
    omega
  refine ⟨hstrong, hf_ord, hg_ord, hf_decomp.2.2.1, hg_decomp.2.2.1, hsub_eq,
    by rw [hsub_eq]; exact hnot_const 1, fun {k ℓ} hk hℓ ↦ ?_⟩
  have hderiv_eq : (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z) = fun _ ↦ (-1 : ℂ) ^ ℓ := by
    have hfk := iterate_deriv_one_add_cexp hk
    have hg_rew : g = fun z : ℂ ↦ Complex.exp ((-1 : ℂ) * z) := by ext z; simp [g]
    have hgℓ := iterate_deriv_cexp_const_mul (-1) ℓ
    ext z
    rw [show f = fun w : ℂ ↦ 1 + Complex.exp w from rfl, hfk, hg_rew, hgℓ]
    have hexp : Complex.exp z * Complex.exp ((-1 : ℂ) * z) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (-1 : ℂ) ^ ℓ * hexp
  exact ⟨hderiv_eq, by rw [hderiv_eq]; exact hnot_const ((-1 : ℂ) ^ ℓ)⟩

/-- **Erratum counterexamples (order `2`) to Section 2 product commensurability**
(`main.tex:392-393`): when `(f - F₀) * (g - G₀)` drops from order `2` into `Exp_1`,
1. `f₁(z) = (exp z + exp (I * z)) * exp (z^2)` and `g(z) = exp (-z^2)` are strongly dual of order
   `2` with `F₀ = G₀ = 0`, yet `(f₁ - F₀) * (g - G₀) = exp z + exp (I * z)` has non-collinear
   frequencies `{1, I}` and is not even simple (hence not commensurable).
2. `f₂(z) = exp (I * z) * exp (z^2)` and `g(z) = exp (-z^2)` are strongly dual of order `2` with
   frequencies `{1}` and `{-1}` and `F₀ = G₀ = 0`, yet `(f₂ - F₀) * (g - G₀) = exp (I * z)` has
   neither `1` nor `-1` as a common factor. -/
theorem strongDual_product_erratum_order_two :
    let f₁ : ℂ → ℂ := fun z ↦ (Complex.exp z + Complex.exp (Complex.I * z)) * Complex.exp (z ^ 2)
    let f₂ : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * z) * Complex.exp (z ^ 2)
    let g : ℂ → ℂ := fun z ↦ Complex.exp (-z ^ 2)
    (AreStronglyDualExpPoly f₁ g ∧ exactExpOrder f₁ = 2 ∧ exactExpOrder g = 2 ∧
      expFreqSet 2 f₁ = {1} ∧ expFreqSet 2 g = {-1} ∧
      expMultiplier 2 f₁ 0 = 0 ∧ expMultiplier 2 g 0 = 0 ∧
      (fun z ↦ (f₁ z - expMultiplier 2 f₁ 0 z) * (g z - expMultiplier 2 g 0 z)) =
        (fun z ↦ Complex.exp z + Complex.exp (Complex.I * z)) ∧
      ¬ IsSimpleExpPoly
        (fun z ↦ (f₁ z - expMultiplier 2 f₁ 0 z) * (g z - expMultiplier 2 g 0 z)) ∧
      ¬ HasCommensurableExpFreqs
        (fun z ↦ (f₁ z - expMultiplier 2 f₁ 0 z) * (g z - expMultiplier 2 g 0 z))) ∧
    (AreStronglyDualExpPoly f₂ g ∧ exactExpOrder f₂ = 2 ∧ exactExpOrder g = 2 ∧
      expFreqSet 2 f₂ = {1} ∧ expFreqSet 2 g = {-1} ∧
      expMultiplier 2 f₂ 0 = 0 ∧ expMultiplier 2 g 0 = 0 ∧
      (fun z ↦ (f₂ z - expMultiplier 2 f₂ 0 z) * (g z - expMultiplier 2 g 0 z)) =
        (fun z ↦ Complex.exp (Complex.I * z)) ∧
      ¬ IsExpCommonFactor
        (fun z ↦ (f₂ z - expMultiplier 2 f₂ 0 z) * (g z - expMultiplier 2 g 0 z)) 1 ∧
      ¬ IsExpCommonFactor
        (fun z ↦ (f₂ z - expMultiplier 2 f₂ 0 z) * (g z - expMultiplier 2 g 0 z)) (-1)) := by
  intro f₁ f₂ g
  let F₁ : ℂ → ℂ := fun z ↦ Complex.exp z + Complex.exp (Complex.I * z)
  let F₂ : ℂ → ℂ := fun z ↦ Complex.exp (Complex.I * z)
  have hF₁_decomp := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl
    (f := F₁) (W := {1, Complex.I}) (F₀ := 0) (F := fun _ _ ↦ 1)
    (by simp [Complex.I_ne_zero.symm]) (isExpPolyOfOrderLe_zero_fun 0)
    (fun _ _ ↦ isExpPolyOfOrderLe_const 0 1) (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0))
    (fun z ↦ by
      rw [Finset.sum_pair (by intro h; have := congr_arg Complex.im h; simp at this)]
      simp [F₁])
  have hF₁_ne : F₁ ≠ 0 := fun h0 ↦ by
    have hv := congr_fun h0 0
    norm_num [F₁] at hv
  have hF₁_ord : exactExpOrder F₁ = 1 :=
    (exactExpOrder_eq_iff hF₁_decomp.1).mpr (Or.inr (by rw [hF₁_decomp.2.1]; simp))
  have hF₁_not_simple : ¬ IsSimpleExpPoly F₁ := by
    intro hs
    obtain ⟨_, _, θ, hθ⟩ := (isSimpleExpPoly_def F₁).mp hs
    have h1 : (1 : ℂ) ∈ expFreqSet (exactExpOrder F₁) F₁ := by
      rw [hF₁_ord, hF₁_decomp.2.1]; simp
    have hI : Complex.I ∈ expFreqSet (exactExpOrder F₁) F₁ := by
      rw [hF₁_ord, hF₁_decomp.2.1]; simp
    obtain ⟨r₁, hr₁, h1eq⟩ := hθ 1 h1
    obtain ⟨r₂, hr₂, hIeq⟩ := hθ Complex.I hI
    have hdiv : ((r₂ : ℂ) / (r₁ : ℂ)) = Complex.I := by
      have h1d : Complex.I / (1 : ℂ) = (r₂ : ℂ) / (r₁ : ℂ) := by
        rw [hIeq, h1eq, mul_div_mul_right _ _ (Complex.exp_ne_zero _)]
      simpa using h1d.symm
    have him := congr_arg Complex.im hdiv
    rw [← Complex.ofReal_div, Complex.ofReal_im, Complex.I_im] at him
    norm_num at him
  have hF₂_decomp := eq_zero_and_expFreqSet_eq_of_sum_eq (q := 1) le_rfl
    (f := F₂) (W := {Complex.I}) (F₀ := 0) (F := fun _ _ ↦ 1)
    (by simp [Complex.I_ne_zero.symm]) (isExpPolyOfOrderLe_zero_fun 0)
    (fun _ _ ↦ isExpPolyOfOrderLe_const 0 1) (fun _ _ h0 ↦ one_ne_zero (congr_fun h0 0))
    (fun z ↦ by simp [F₂])
  have hF₂_ne : F₂ ≠ 0 := fun h0 ↦ Complex.exp_ne_zero 0 (by simpa [F₂] using congr_fun h0 0)
  have hF₂_ord : exactExpOrder F₂ = 1 :=
    (exactExpOrder_eq_iff hF₂_decomp.1).mpr (Or.inr (by rw [hF₂_decomp.2.1]; simp))
  obtain ⟨hs1, hord1, hordg, hfr1, hfrg, hm1, hmg⟩ :=
    strongDual_order_two_single_props hF₁_decomp.1 hF₁_ne
  obtain ⟨hs2, hord2, -, hfr2, -, hm2, -⟩ :=
    strongDual_order_two_single_props hF₂_decomp.1 hF₂_ne
  have hprod1 : (fun z ↦ (f₁ z - expMultiplier 2 f₁ 0 z) * (g z - expMultiplier 2 g 0 z)) = F₁ := by
    ext z
    rw [hm1, hmg]
    have hexp : Complex.exp (z ^ 2) * Complex.exp (-z ^ 2) = 1 := by
      rw [← Complex.exp_add]; simp
    simp only [f₁, g, F₁, Pi.zero_apply, sub_zero, mul_assoc, hexp, mul_one]
  have hprod2 : (fun z ↦ (f₂ z - expMultiplier 2 f₂ 0 z) * (g z - expMultiplier 2 g 0 z)) = F₂ := by
    ext z
    rw [hm2, hmg]
    have hexp : Complex.exp (z ^ 2) * Complex.exp (-z ^ 2) = 1 := by
      rw [← Complex.exp_add]; simp
    simp only [f₂, g, F₂, Pi.zero_apply, sub_zero, mul_assoc, hexp, mul_one]
  refine ⟨⟨hs1, hord1, hordg, hfr1, hfrg, hm1, hmg, hprod1,
      by rw [hprod1]; exact hF₁_not_simple,
      fun hc ↦ hF₁_not_simple (by rw [← hprod1]; exact ((hasCommensurableExpFreqs_def _).mp hc).1)⟩,
    ⟨hs2, hord2, hordg, hfr2, hfrg, hm2, hmg, hprod2, ?_, ?_⟩⟩
  · rw [hprod2]
    intro hcf
    obtain ⟨_, _, hmul⟩ := (isExpCommonFactor_def F₂ 1).mp hcf
    obtain ⟨n, _, hn⟩ := hmul Complex.I (by rw [hF₂_ord, hF₂_decomp.2.1]; simp)
    have him := congr_arg Complex.im hn
    simp at him
  · rw [hprod2]
    intro hcf
    obtain ⟨_, _, hmul⟩ := (isExpCommonFactor_def F₂ (-1)).mp hcf
    obtain ⟨n, _, hn⟩ := hmul Complex.I (by rw [hF₂_ord, hF₂_decomp.2.1]; simp)
    have him := congr_arg Complex.im hn
    simp at him

private lemma sum_pow_freq_mem_Icc_sec2 {q : ℕ} (hq : 1 ≤ q) {f : ℂ → ℂ} {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    {m : ℕ} {F : ℕ → ℂ → ℂ} (hF_ep : ∀ j ≤ m, IsExpPolyOfOrderLe (q - 1) (F j))
    (hf_sum : ∀ z : ℂ, f z = ∑ j ∈ Finset.range (m + 1), F j z * Complex.exp (w₀ * z ^ q) ^ j) :
    ∀ w ∈ expFreqSet q f, ∃ j ∈ Finset.Icc 1 m, F j ≠ 0 ∧ w = (j : ℂ) * w₀ := by
  classical
  let J : Finset ℕ := (Finset.Icc 1 m).filter fun j : ℕ ↦ F j ≠ 0
  have hJ_inj : Function.Injective fun j : ℕ ↦ (j : ℂ) * w₀ := fun a b h ↦
    Nat.cast_injective (mul_right_cancel₀ hw₀ h)
  let F' : ℂ → ℂ → ℂ := fun w z ↦ ∑ j ∈ J.filter (fun j : ℕ ↦ (j : ℂ) * w₀ = w), F j z
  have hf_repr : ∀ z : ℂ, f z = F 0 z +
      ∑ w ∈ J.image (fun j : ℕ ↦ (j : ℂ) * w₀), F' w z * Complex.exp (w * z ^ q) := fun z ↦ by
    rw [hf_sum z, Finset.sum_range_succ']
    simp only [pow_zero, mul_one, add_comm]
    congr 1
    have hrng : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, hm⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, _, heq⟩ ↦ by omega⟩
    have hpow : ∑ j ∈ Finset.Icc 1 m, F j z * Complex.exp (((j : ℂ) * w₀) * z ^ q) =
        ∑ k ∈ Finset.range m, F (k + 1) z * Complex.exp (w₀ * z ^ q) ^ (k + 1) := by
      rw [hrng, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_nat_mul]
      congr 2
      ring
    rw [← hpow, Finset.sum_image (fun a _ b _ h ↦ hJ_inj h)]
    refine (Finset.sum_subset (Finset.filter_subset (fun j : ℕ ↦ F j ≠ 0) (Finset.Icc 1 m))
      fun j hj hnot ↦ ?_).symm.trans ?_
    · have h0 : F j = 0 := by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
      simp [h0]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hfilt : J.filter (fun a : ℕ ↦ (a : ℂ) * w₀ = (j : ℂ) * w₀) = {j} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_singleton, hJ_inj.eq_iff]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun ha ↦ ⟨ha ▸ hj, ha⟩⟩
      dsimp only [F']
      rw [hfilt, Finset.sum_singleton]
  have h0_not : (0 : ℂ) ∉ J.image (fun j : ℕ ↦ (j : ℂ) * w₀) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j hj
    exact mul_ne_zero
      (Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1])) hw₀
  have hF'_ep : ∀ w ∈ J.image (fun j : ℕ ↦ (j : ℂ) * w₀), IsExpPolyOfOrderLe (q - 1) (F' w) :=
    fun _ _ ↦ IsExpPolyOfOrderLe.sum fun j hj ↦
      hF_ep j (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1).2
  have hF'_ne : ∀ w ∈ J.image (fun j : ℕ ↦ (j : ℂ) * w₀), F' w ≠ 0 := fun w hw ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    have hfilt : J.filter (fun a : ℕ ↦ (a : ℂ) * w₀ = (j : ℂ) * w₀) = {j} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_singleton, hJ_inj.eq_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun ha ↦ ⟨ha ▸ hj, ha⟩⟩
    have hF'_eq : F' ((j : ℂ) * w₀) = F j := by
      ext z; dsimp only [F']; rw [hfilt, Finset.sum_singleton]
    rw [hF'_eq]
    exact (Finset.mem_filter.mp hj).2
  have hfreq_eq := (eq_zero_and_expFreqSet_eq_of_sum_eq hq h0_not (hF_ep 0 (Nat.zero_le m))
    hF'_ep hF'_ne hf_repr).2.1
  intro w hw
  rw [hfreq_eq, Finset.mem_image] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  exact ⟨j, (Finset.mem_filter.mp hj).1, (Finset.mem_filter.mp hj).2, rfl⟩

/-- **Sharp Section 2 strong-duality power expansion and product commensurability**
(`main.tex:381-393`, `\eqref{fg}`): any strongly dual pair `f, g` of order
`q := exactExpOrder f ≥ 1` admits expansions in powers of `exp (±w₀ * z^q)` with one-sided index
dominance, has common factors `w₀` and `-w₀` respectively, and admits a single sign choice
`w₁ ∈ {w₀, -w₀}` such that both `(f - F₀) * (g - G₀)` and (for constant `F₀, G₀` and `k, ℓ ≥ 1`)
`deriv^[k] f * deriv^[ℓ] g` are commensurable with common factor `w₁` whenever the product does not
drop into `Exp_{q - 1}`. -/
theorem strongDual_sum_pow_and_product_commensurable {f g : ℂ → ℂ}
    (hstrong : AreStronglyDualExpPoly f g) :
    let q := exactExpOrder f
    1 ≤ q ∧ exactExpOrder g = q ∧
      ∃ w₀ : ℂ, w₀ ≠ 0 ∧
        (∃ m : ℕ, 1 ≤ m ∧ ∃ F G : ℕ → ℂ → ℂ,
          (∀ j ≤ m, IsExpPolyOfOrderLe (q - 1) (F j)) ∧
          (∀ i ≤ m, IsExpPolyOfOrderLe (q - 1) (G i)) ∧
          (∀ z : ℂ, f z = ∑ j ∈ Finset.range (m + 1), F j z * Complex.exp (w₀ * z ^ q) ^ j) ∧
          (∀ z : ℂ, g z = ∑ i ∈ Finset.range (m + 1), G i z * Complex.exp (-w₀ * z ^ q) ^ i) ∧
          (∃ j ∈ Finset.Icc 1 m, F j ≠ 0) ∧ (∃ i ∈ Finset.Icc 1 m, G i ≠ 0) ∧
          ((∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, F j ≠ 0 → G i ≠ 0 → i ≤ j) ∨
            (∀ i ∈ Finset.Icc 1 m, ∀ j ∈ Finset.Icc 1 m, F j ≠ 0 → G i ≠ 0 → j ≤ i))) ∧
        IsExpCommonFactor f w₀ ∧ IsExpCommonFactor g (-w₀) ∧
        ∃ w₁ : ℂ, (w₁ = w₀ ∨ w₁ = -w₀) ∧
          ((¬ IsExpPolyOfOrderLe (q - 1)
              (fun z ↦ (f z - expMultiplier q f 0 z) * (g z - expMultiplier q g 0 z))) →
            HasCommensurableExpFreqs
              (fun z ↦ (f z - expMultiplier q f 0 z) * (g z - expMultiplier q g 0 z)) ∧
            IsExpCommonFactor
              (fun z ↦ (f z - expMultiplier q f 0 z) * (g z - expMultiplier q g 0 z)) w₁) ∧
          ∀ {c₀ d₀ : ℂ}, expMultiplier q f 0 = (fun _ ↦ c₀) →
            expMultiplier q g 0 = (fun _ ↦ d₀) → ∀ {k ℓ : ℕ}, 1 ≤ k → 1 ≤ ℓ →
            (¬ IsExpPolyOfOrderLe (q - 1) (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z)) →
            HasCommensurableExpFreqs (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z) ∧
            IsExpCommonFactor (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z) w₁ := by
  let q := exactExpOrder f
  have hdual : AreDualExpPoly f g := ((areStronglyDualExpPoly_def f g).mp hstrong).1
  obtain ⟨hf, hg, hq, hord_eq, -⟩ := (areDualExpPoly_def f g).mp hdual
  have hg_ord : exactExpOrder g = q := hord_eq.symm
  obtain ⟨w₀, hw₀, m, hm1, F, G, hF_ep, hG_ep, hf_sum, hg_sum, hF_ex, hG_ex, hord⟩ :=
    (areStronglyDualExpPoly_iff_exists_sum_pow hq hf hg rfl hg_ord).mp hstrong
  have hf_mem := sum_pow_freq_mem_Icc_sec2 hq hw₀ hF_ep hf_sum
  have hg_mem := sum_pow_freq_mem_Icc_sec2 hq (neg_ne_zero.mpr hw₀) hG_ep hg_sum
  have hf_cf : IsExpCommonFactor f w₀ :=
    isExpCommonFactor_of_common_factor hf hq hw₀ fun w hw ↦
      let ⟨j, hj, _, hwj⟩ := hf_mem w hw; ⟨j, (Finset.mem_Icc.mp hj).1, hwj⟩
  have hg_cf : IsExpCommonFactor g (-w₀) :=
    isExpCommonFactor_of_common_factor hg (hg_ord ▸ hq) (neg_ne_zero.mpr hw₀) fun ν hν ↦
      let ⟨i, hi, _, hνi⟩ := hg_mem ν (by rwa [hg_ord] at hν)
      ⟨i, (Finset.mem_Icc.mp hi).1, hνi⟩
  have hf_ep : IsExpPolyOfOrderLe q f := isExpPolyOfOrderLe_exactExpOrder hf
  have hg_ep : IsExpPolyOfOrderLe q g := hg_ord ▸ isExpPolyOfOrderLe_exactExpOrder hg
  let f₁ : ℂ → ℂ := fun z ↦ f z - expMultiplier q f 0 z
  let g₁ : ℂ → ℂ := fun z ↦ g z - expMultiplier q g 0 z
  have hf₁_ep : IsExpPolyOfOrderLe q f₁ :=
    hf_ep.sub ((isExpPolyOfOrderLe_expMultiplier hq hf_ep 0).mono (Nat.sub_le q 1))
  have hg₁_ep : IsExpPolyOfOrderLe q g₁ :=
    hg_ep.sub ((isExpPolyOfOrderLe_expMultiplier hq hg_ep 0).mono (Nat.sub_le q 1))
  have hsub_props : ∀ (u : ℂ → ℂ), IsExpPolyOfOrderLe q u →
      expMultiplier q (fun z ↦ u z - expMultiplier q u 0 z) 0 = 0 ∧
        expFreqSet q (fun z ↦ u z - expMultiplier q u 0 z) = expFreqSet q u := fun u hu ↦ by
    have hdecomp := eq_zero_and_expFreqSet_eq_of_sum_eq hq
      (f := fun z ↦ u z - expMultiplier q u 0 z) (zero_notMem_expFreqSet q u)
      (isExpPolyOfOrderLe_zero_fun (q - 1))
      (fun w _ ↦ isExpPolyOfOrderLe_expMultiplier hq hu w)
      (fun w hw ↦ ((mem_expFreqSet_iff hq).mp hw).2)
      (fun z ↦ by
        have hs := sum_expMultiplier_mul_cexp q hu.isExpPoly z
        simp only [Pi.zero_apply, zero_add]
        linear_combination -hs)
    exact ⟨hdecomp.2.2.1, hdecomp.2.1⟩
  obtain ⟨hf₁_0, hf₁_freq⟩ := hsub_props f hf_ep
  obtain ⟨hg₁_0, hg₁_freq⟩ := hsub_props g hg_ep
  have hsub_mul_subset : ∀ w ∈ expFreqSet q (fun z ↦ f₁ z * g₁ z),
      ∃ u ∈ expFreqSet q f, ∃ v ∈ expFreqSet q g, w = u + v := by
    have hmul := expFreqSet_mul_subset_of_expMultiplier_zero_eq_zero hq hf₁_ep hg₁_ep hf₁_0 hg₁_0
    rwa [hf₁_freq, hg₁_freq] at hmul
  have hderiv_mul_subset : ∀ {c₀ d₀ : ℂ}, expMultiplier q f 0 = (fun _ ↦ c₀) →
      expMultiplier q g 0 = (fun _ ↦ d₀) → ∀ {k ℓ : ℕ}, 1 ≤ k → 1 ≤ ℓ →
      ∀ w ∈ expFreqSet q (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z),
      ∃ u ∈ expFreqSet q f, ∃ v ∈ expFreqSet q g, w = u + v := by
    intro c₀ d₀ hF₀ hG₀ k ℓ hk hℓ
    have hfk_ep : IsExpPolyOfOrderLe q (deriv^[k] f) := by
      rw [← iteratedDeriv_eq_iterate]; exact hf_ep.iteratedDeriv k
    have hgℓ_ep : IsExpPolyOfOrderLe q (deriv^[ℓ] g) := by
      rw [← iteratedDeriv_eq_iterate]; exact hg_ep.iteratedDeriv ℓ
    have hfk_0 : expMultiplier q (deriv^[k] f) 0 = 0 := by
      rw [expMultiplier_iterate_deriv_zero hq hf_ep k, hF₀]
      exact iterate_deriv_const_eq_zero_local k c₀ hk
    have hgℓ_0 : expMultiplier q (deriv^[ℓ] g) 0 = 0 := by
      rw [expMultiplier_iterate_deriv_zero hq hg_ep ℓ, hG₀]
      exact iterate_deriv_const_eq_zero_local ℓ d₀ hℓ
    have hmul := expFreqSet_mul_subset_of_expMultiplier_zero_eq_zero hq hfk_ep hgℓ_ep hfk_0 hgℓ_0
    rwa [expFreqSet_iterate_deriv hq hf_ep k, expFreqSet_iterate_deriv hq hg_ep ℓ] at hmul
  have hdiff_step : ∀ {a b : ℕ} {v w : ℂ}, a ≤ b → w ≠ 0 → w = (b : ℂ) * v + (a : ℂ) * (-v) →
      ∃ d : ℕ, 1 ≤ d ∧ w = (d : ℂ) * v := by
    intro a b v w hab hw0 heq
    have heq' : w = ((b - a : ℕ) : ℂ) * v := by rw [heq, Nat.cast_sub hab]; ring
    have hd : 1 ≤ b - a := by
      by_contra! hle
      have h0 : b - a = 0 := by omega
      rw [h0, Nat.cast_zero, zero_mul] at heq'
      exact hw0 heq'
    exact ⟨b - a, hd, heq'⟩
  have hord_of_not : ∀ {h : ℂ → ℂ}, IsExpPolyOfOrderLe q h → ¬ IsExpPolyOfOrderLe (q - 1) h →
      exactExpOrder h = q := fun {h} hh hnot ↦ by
    refine le_antisymm (exactExpOrder_le_of_isExpPolyOfOrderLe hh) ?_
    by_contra! hlt
    exact hnot ((isExpPolyOfOrderLe_exactExpOrder hh.isExpPoly).mono (by omega))
  refine ⟨hq, hg_ord, w₀, hw₀,
    ⟨m, hm1, F, G, hF_ep, hG_ep, hf_sum, hg_sum, hF_ex, hG_ex, hord⟩, hf_cf, hg_cf, ?_⟩
  rcases hord with hle | hge
  · refine ⟨w₀, Or.inl rfl, fun hnot ↦ ?_, fun hF₀ hG₀ k ℓ hk hℓ hnot ↦ ?_⟩
    · have hh_ep : IsExpPolyOfOrderLe q (fun z ↦ f₁ z * g₁ z) := hf₁_ep.mul hg₁_ep
      have hh_ord : exactExpOrder (fun z ↦ f₁ z * g₁ z) = q := hord_of_not hh_ep hnot
      refine ⟨(hasCommensurableExpFreqs_sub_mul_sub_of_areStronglyDualExpPoly
          hq hf hg rfl hg_ord hstrong hnot).1,
        isExpCommonFactor_of_common_factor hh_ep.isExpPoly (hh_ord ▸ hq) hw₀ fun w hw ↦ ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := hsub_mul_subset w (hh_ord ▸ hw)
      obtain ⟨j, hj, hFj, rfl⟩ := hf_mem u hu
      obtain ⟨i, hi, hGi, rfl⟩ := hg_mem v hv
      exact hdiff_step (hle i hi j hj hFj hGi) (Finset.ne_of_mem_erase (hh_ord ▸ hw)) rfl
    · have hh_ep : IsExpPolyOfOrderLe q (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z) := by
        have h1 : IsExpPolyOfOrderLe q (deriv^[k] f) := by
          rw [← iteratedDeriv_eq_iterate]; exact hf_ep.iteratedDeriv k
        have h2 : IsExpPolyOfOrderLe q (deriv^[ℓ] g) := by
          rw [← iteratedDeriv_eq_iterate]; exact hg_ep.iteratedDeriv ℓ
        exact h1.mul h2
      have hh_ord : exactExpOrder (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z) = q :=
        hord_of_not hh_ep hnot
      refine ⟨(hasCommensurableExpFreqs_iterate_deriv_mul_of_areStronglyDualExpPoly
          hq hf hg rfl hg_ord hstrong hF₀ hG₀ hk hℓ hnot).1,
        isExpCommonFactor_of_common_factor hh_ep.isExpPoly (hh_ord ▸ hq) hw₀ fun w hw ↦ ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := hderiv_mul_subset hF₀ hG₀ hk hℓ w (hh_ord ▸ hw)
      obtain ⟨j, hj, hFj, rfl⟩ := hf_mem u hu
      obtain ⟨i, hi, hGi, rfl⟩ := hg_mem v hv
      exact hdiff_step (hle i hi j hj hFj hGi) (Finset.ne_of_mem_erase (hh_ord ▸ hw)) rfl
  · refine ⟨-w₀, Or.inr rfl, fun hnot ↦ ?_, fun hF₀ hG₀ k ℓ hk hℓ hnot ↦ ?_⟩
    · have hh_ep : IsExpPolyOfOrderLe q (fun z ↦ f₁ z * g₁ z) := hf₁_ep.mul hg₁_ep
      have hh_ord : exactExpOrder (fun z ↦ f₁ z * g₁ z) = q := hord_of_not hh_ep hnot
      refine ⟨(hasCommensurableExpFreqs_sub_mul_sub_of_areStronglyDualExpPoly
          hq hf hg rfl hg_ord hstrong hnot).1,
        isExpCommonFactor_of_common_factor hh_ep.isExpPoly (hh_ord ▸ hq)
          (neg_ne_zero.mpr hw₀) fun w hw ↦ ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := hsub_mul_subset w (hh_ord ▸ hw)
      obtain ⟨j, hj, hFj, rfl⟩ := hf_mem u hu
      obtain ⟨i, hi, hGi, rfl⟩ := hg_mem v hv
      exact hdiff_step (hge i hi j hj hFj hGi) (Finset.ne_of_mem_erase (hh_ord ▸ hw))
        (by rw [add_comm, neg_neg])
    · have hh_ep : IsExpPolyOfOrderLe q (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z) := by
        have h1 : IsExpPolyOfOrderLe q (deriv^[k] f) := by
          rw [← iteratedDeriv_eq_iterate]; exact hf_ep.iteratedDeriv k
        have h2 : IsExpPolyOfOrderLe q (deriv^[ℓ] g) := by
          rw [← iteratedDeriv_eq_iterate]; exact hg_ep.iteratedDeriv ℓ
        exact h1.mul h2
      have hh_ord : exactExpOrder (fun z ↦ deriv^[k] f z * deriv^[ℓ] g z) = q :=
        hord_of_not hh_ep hnot
      refine ⟨(hasCommensurableExpFreqs_iterate_deriv_mul_of_areStronglyDualExpPoly
          hq hf hg rfl hg_ord hstrong hF₀ hG₀ hk hℓ hnot).1,
        isExpCommonFactor_of_common_factor hh_ep.isExpPoly (hh_ord ▸ hq)
          (neg_ne_zero.mpr hw₀) fun w hw ↦ ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := hderiv_mul_subset hF₀ hG₀ hk hℓ w (hh_ord ▸ hw)
      obtain ⟨j, hj, hFj, rfl⟩ := hf_mem u hu
      obtain ⟨i, hi, hGi, rfl⟩ := hg_mem v hv
      exact hdiff_step (hge i hi j hj hFj hGi) (Finset.ne_of_mem_erase (hh_ord ▸ hw))
        (by rw [add_comm, neg_neg])

end Papers.arxiv_2101_12473
