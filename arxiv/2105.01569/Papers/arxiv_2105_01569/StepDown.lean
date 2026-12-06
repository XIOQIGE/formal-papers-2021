module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahadi Ddamulira, Florian Luca, Robert
   Tichy, "On the Shorey-Tijdeman Diophantine equation involving terms of Lucas sequences",
   arXiv:2105.01569, https://arxiv.org/abs/2105.01569, DOI:
   https://doi.org/10.1016/j.indag.2021.08.001. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2105_01569.Basic

/-!
# Step-Down Exponential Gap and Sporadic Bounds for the Shorey–Tijdeman Lucas Equation

Sharpened step-down exponential estimates and parametric-family bridges for normalized four-term
Lucas equations $A_1 U_{n_1}(r) + A_2 U_{n_2}(r) + A_3 U_{n_3}(r) + A_4 U_{n_4}(r) = 0$ in
Section 2 of Ddamulira, Luca, and Tichy (`arXiv:2105.01569v2`):

* `Papers.arxiv_2105_01569.threeTerm_parametric_solution` and
  `Papers.arxiv_2105_01569.fourTerm_parametric_solution`
* `Papers.arxiv_2105_01569.sortedFourTerm_rpow_gap_lt_sharp`
* `Papers.arxiv_2105_01569.step1_n2_or_gap_bound`
* `Papers.arxiv_2105_01569.step2_parametric_or_n3_or_gap_bound`
* `Papers.arxiv_2105_01569.step3_parametric_or_sporadic_bound`

## Source correspondence

* `main.tex` (`arXiv:2105.01569v2`), Section 2 (lines 188–352):
  * Eqs. (11)–(15) (lines 196–239): `step1_n2_or_gap_bound`.
  * Eqs. (16)–(21) (lines 242–305):
    `threeTerm_parametric_solution`, `step2_parametric_or_n3_or_gap_bound`.
  * Eqs. (22)–(24) (lines 308–350):
    `fourTerm_parametric_solution`, `step3_parametric_or_sporadic_bound`.
-/

public section

namespace Papers.arxiv_2105_01569

open scoped Polynomial
open LehmerSequence

section NormAndParametricHelpers

private lemma abs_intCast_le {A X₀ : ℤ} (h : |A| ≤ X₀) : |(A : ℝ)| ≤ (X₀ : ℝ) := by
  rw [← Int.cast_abs]; exact_mod_cast h

private lemma poly_norm_lower_bound {r : ℤ} {P : ℤ[X]} {B : ℝ} (hr : 1 ≤ r) (hB : 0 < B)
    (hP : Polynomial.aeval (lucasCharRootPos r) P ≠ 0)
    (hneg : |Polynomial.aeval (lucasCharRootNeg r) P| ≤ B) :
    1 / B ≤ |Polynomial.aeval (lucasCharRootPos r) P| :=
  (div_le_iff₀ hB).mpr ((one_le_abs_aeval_mul_abs_aeval_lucasCharRoot hr hP).trans
    (mul_le_mul_of_nonneg_left hneg (abs_nonneg _)))

private lemma aeval_twoTerm_ne_zero {r A₁ A₂ : ℤ} {k : ℕ} (hr : 1 ≤ r) (hA₁ : A₁ ≠ 0)
    (hk : 1 ≤ k) :
    Polynomial.aeval (lucasCharRootPos r)
      (Polynomial.C A₁ * Polynomial.X ^ k + Polynomial.C A₂) ≠ 0 := by
  intro h0
  simp only [map_add, map_mul, map_pow, map_intCast, Polynomial.aeval_X, eq_intCast] at h0
  rw [lucasCharRootPos_pow_eq r hk] at h0
  have hlin : ((A₁ * lucasSeqInt r (-1) k : ℤ) : ℝ) * lucasCharRootPos r +
      ((A₁ * lucasSeqInt r (-1) (k - 1) + A₂ : ℤ) : ℝ) = 0 := by
    push_cast; linear_combination h0
  have hU_r : (lucasSeqInt r (-1) k : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (lucasSeqInt_neg_one_pos hr hk).ne'
  have hq : lucasCharRootPos r =
      ((-(A₁ * lucasSeqInt r (-1) (k - 1) + A₂ : ℤ) : ℚ) /
        ((A₁ * lucasSeqInt r (-1) k : ℤ) : ℚ) : ℚ) := by
    push_cast at hlin ⊢; field_simp [hU_r]; linarith
  exact (irrational_lucasCharRootPos hr) ⟨_, hq.symm⟩

private lemma three_halves_lt_goldenRatio : (3 / 2 : ℝ) < Real.goldenRatio := by
  rw [Real.goldenRatio]
  have h : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤
      2)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma five_halves_lt_goldenRatio_sq : (5 / 2 : ℝ) < Real.goldenRatio ^ 2 := by
  rw [Real.goldenRatio_sq]; linarith [three_halves_lt_goldenRatio]

private lemma inv_lucasCharRootPos_lt_two_thirds {r : ℤ} (hr : 1 ≤ r) :
    (lucasCharRootPos r)⁻¹ < 2 / 3 := by
  have hα := lt_of_lt_of_le three_halves_lt_goldenRatio (goldenRatio_le_lucasCharRootPos hr)
  rw [inv_lt_comm₀ (lucasCharRootPos_pos r) (by norm_num : (0 : ℝ) < 2 / 3)]; linarith

private lemma inv_lucasCharRootPos_sq_lt_two_fifths {r : ℤ} (hr : 1 ≤ r) :
    (lucasCharRootPos r)⁻¹ ^ 2 < 2 / 5 := by
  have hα : (5 / 2 : ℝ) < lucasCharRootPos r ^ 2 :=
    five_halves_lt_goldenRatio_sq.trans_le
      (pow_le_pow_left₀ Real.goldenRatio_pos.le (goldenRatio_le_lucasCharRootPos hr) 2)
  rw [inv_pow, inv_lt_comm₀ (pow_pos (lucasCharRootPos_pos r) 2) (by norm_num : (0 : ℝ) < 2 / 5)]
  linarith

private lemma abs_pow_sub_pow_lucasCharRoot_le_seven_fifths {r : ℤ} {k s : ℕ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) (hks : k ≤ s) :
    |lucasCharRootPos r ^ k - lucasCharRootNeg r ^ k| ≤
      (7 / 5 : ℝ) * lucasCharRootPos r ^ s := by
  set α := lucasCharRootPos r; set β := lucasCharRootNeg r
  have hα0 : 0 < α := lucasCharRootPos_pos r; have hα1 : 1 < α := one_lt_lucasCharRootPos hr
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, sub_self, abs_zero]; positivity
  · have hα_pow : α ^ k ≤ α ^ s := pow_le_pow_right₀ hα1.le hks
    have hβ_le : |β ^ k| ≤ (2 / 5 : ℝ) * α ^ s := by
      have hpow_le : α⁻¹ ^ k ≤ α⁻¹ := by
        simpa using pow_le_pow_of_le_one (inv_nonneg.mpr hα0.le)
          (inv_le_one_of_one_le₀ hα1.le) hk
      calc |β ^ k| = α⁻¹ ^ k := by rw [abs_pow, abs_lucasCharRootNeg]
        _ ≤ α⁻¹ := hpow_le
        _ = α⁻¹ ^ 2 * α := by field_simp [hα0.ne']
        _ ≤ (2 / 5 : ℝ) * α ^ s :=
          mul_le_mul (inv_lucasCharRootPos_sq_lt_two_fifths hr).le
            (by simpa using pow_le_pow_right₀ hα1.le hs) hα0.le (by norm_num)
    calc |α ^ k - β ^ k| ≤ |α ^ k| + |β ^ k| := abs_sub _ _
      _ = α ^ k + |β ^ k| := by rw [abs_of_pos (pow_pos hα0 k)]
      _ ≤ α ^ s + (2 / 5 : ℝ) * α ^ s := by linarith
      _ = (7 / 5 : ℝ) * α ^ s := by ring

private lemma tail_beta_two_sharp_le {r A₁ A₂ : ℤ} {n₁ n₂ : ℕ} {X₀ : ℤ} (hr : 1 ≤ r) (hX0 : 0 ≤ X₀)
    (hn21 : n₂ < n₁) (hA₁ : |A₁| ≤ X₀) (hA₂ : |A₂| ≤ X₀) :
    |(A₁ : ℝ) * lucasCharRootNeg r ^ n₁ + (A₂ : ℝ) * lucasCharRootNeg r ^ n₂| ≤
      (5 * (X₀ : ℝ)) / (3 * lucasCharRootPos r ^ n₂) := by
  set α := lucasCharRootPos r; set β := lucasCharRootNeg r
  have hα0 : 0 < α := lucasCharRootPos_pos r; have hα1 : 1 < α := one_lt_lucasCharRootPos hr
  have hX_r : (0 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hX0
  have hA1_r := abs_intCast_le hA₁; have hA2_r := abs_intCast_le hA₂
  have hp1 : |β ^ n₁| ≤ (2 / 3 : ℝ) * (α ^ n₂)⁻¹ := by
    have hsub : n₁ = (n₁ - n₂) + n₂ := (Nat.sub_add_cancel hn21.le).symm
    have hpow_ge1 : α⁻¹ ^ (n₁ - n₂) ≤ α⁻¹ := by
      simpa using pow_le_pow_of_le_one (inv_nonneg.mpr hα0.le)
        (inv_le_one_of_one_le₀ hα1.le) (by omega : 1 ≤ n₁ - n₂)
    calc |β ^ n₁| = α⁻¹ ^ ((n₁ - n₂) + n₂) := by rw [abs_pow, abs_lucasCharRootNeg, ← hsub]
      _ = α⁻¹ ^ (n₁ - n₂) * (α ^ n₂)⁻¹ := by rw [pow_add, ← inv_pow]
      _ ≤ (2 / 3 : ℝ) * (α ^ n₂)⁻¹ := mul_le_mul_of_nonneg_right
          (hpow_ge1.trans (inv_lucasCharRootPos_lt_two_thirds hr).le) (by positivity)
  have hp2 : |β ^ n₂| = (α ^ n₂)⁻¹ := by rw [abs_pow, abs_lucasCharRootNeg, inv_pow]
  calc |(A₁ : ℝ) * β ^ n₁ + (A₂ : ℝ) * β ^ n₂|
      ≤ |(A₁ : ℝ) * β ^ n₁| + |(A₂ : ℝ) * β ^ n₂| := abs_add_le _ _
    _ = |(A₁ : ℝ)| * |β ^ n₁| + |(A₂ : ℝ)| * |β ^ n₂| := by simp only [abs_mul]
    _ ≤ (X₀ : ℝ) * ((2 / 3 : ℝ) * (α ^ n₂)⁻¹) + (X₀ : ℝ) * (α ^ n₂)⁻¹ := by rw [hp2]; gcongr
    _ = (5 * (X₀ : ℝ)) / (3 * α ^ n₂) := by ring

private lemma tail_beta_three_le {r A₁ A₂ A₃ : ℤ} {n₁ n₂ n₃ : ℕ} {X₀ : ℤ} (hr : 1 ≤ r)
    (hX0 : 0 ≤ X₀) (hn32 : n₃ ≤ n₂) (hn21 : n₂ < n₁)
    (hA₁ : |A₁| ≤ X₀) (hA₂ : |A₂| ≤ X₀) (hA₃ : |A₃| ≤ X₀) :
    |(A₁ : ℝ) * lucasCharRootNeg r ^ n₁ + (A₂ : ℝ) * lucasCharRootNeg r ^ n₂ +
        (A₃ : ℝ) * lucasCharRootNeg r ^ n₃| ≤
      3 * (X₀ : ℝ) / lucasCharRootPos r ^ n₃ := by
  set α := lucasCharRootPos r; set β := lucasCharRootNeg r
  have hα0 : 0 < α := lucasCharRootPos_pos r; have hα1 : 1 < α := one_lt_lucasCharRootPos hr
  have hX_r : (0 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hX0
  have hA1_r := abs_intCast_le hA₁; have hA2_r := abs_intCast_le hA₂; have hA3_r :=
    abs_intCast_le hA₃
  have hp1 : |β ^ n₁| ≤ (α ^ n₃)⁻¹ := by
    rw [abs_pow, abs_lucasCharRootNeg, inv_pow]
    exact inv_anti₀ (pow_pos hα0 n₃) (pow_le_pow_right₀ hα1.le (by omega))
  have hp2 : |β ^ n₂| ≤ (α ^ n₃)⁻¹ := by
    rw [abs_pow, abs_lucasCharRootNeg, inv_pow]
    exact inv_anti₀ (pow_pos hα0 n₃) (pow_le_pow_right₀ hα1.le hn32)
  have hp3 : |β ^ n₃| ≤ (α ^ n₃)⁻¹ := by rw [abs_pow, abs_lucasCharRootNeg, inv_pow]
  calc |(A₁ : ℝ) * β ^ n₁ + (A₂ : ℝ) * β ^ n₂ + (A₃ : ℝ) * β ^ n₃|
      ≤ |(A₁ : ℝ) * β ^ n₁ + (A₂ : ℝ) * β ^ n₂| + |(A₃ : ℝ) * β ^ n₃| := abs_add_le _ _
    _ ≤ |(A₁ : ℝ) * β ^ n₁| + |(A₂ : ℝ) * β ^ n₂| + |(A₃ : ℝ) * β ^ n₃| := by
        linarith [abs_add_le ((A₁ : ℝ) * β ^ n₁) ((A₂ : ℝ) * β ^ n₂)]
    _ = |(A₁ : ℝ)| * |β ^ n₁| + |(A₂ : ℝ)| * |β ^ n₂| + |(A₃ : ℝ)| * |β ^ n₃| := by
        simp only [abs_mul]
    _ ≤ (X₀ : ℝ) * (α ^ n₃)⁻¹ + (X₀ : ℝ) * (α ^ n₃)⁻¹ + (X₀ : ℝ) * (α ^ n₃)⁻¹ := by gcongr
    _ = 3 * (X₀ : ℝ) / α ^ n₃ := by ring

private lemma binet_linear_comb_eq_zero {r A₁ A₂ A₃ A₄ : ℤ} {n₁ n₂ n₃ n₄ : ℕ}
    (heq : A₁ * lucasSeqInt r (-1) n₁ + A₂ * lucasSeqInt r (-1) n₂ +
      A₃ * lucasSeqInt r (-1) n₃ + A₄ * lucasSeqInt r (-1) n₄ = 0) :
    (A₁ : ℝ) * (lucasCharRootPos r ^ n₁ - lucasCharRootNeg r ^ n₁) +
      (A₂ : ℝ) * (lucasCharRootPos r ^ n₂ - lucasCharRootNeg r ^ n₂) +
      (A₃ : ℝ) * (lucasCharRootPos r ^ n₃ - lucasCharRootNeg r ^ n₃) +
      (A₄ : ℝ) * (lucasCharRootPos r ^ n₄ - lucasCharRootNeg r ^ n₄) = 0 := by
  have heq_r : (A₁ : ℝ) * lucasSeqInt r (-1) n₁ + (A₂ : ℝ) * lucasSeqInt r (-1) n₂ +
      (A₃ : ℝ) * lucasSeqInt r (-1) n₃ + (A₄ : ℝ) * lucasSeqInt r (-1) n₄ = 0 := by
    exact_mod_cast heq
  linear_combination (by rw [heq_r, mul_zero] : (lucasCharRootPos r - lucasCharRootNeg r) *
      ((A₁ : ℝ) * lucasSeqInt r (-1) n₁ + (A₂ : ℝ) * lucasSeqInt r (-1) n₂ +
        (A₃ : ℝ) * lucasSeqInt r (-1) n₃ + (A₄ : ℝ) * lucasSeqInt r (-1) n₄) = 0) -
    (A₁ : ℝ) * sub_mul_cast_lucasSeqInt_neg_one_real r n₁ -
    (A₂ : ℝ) * sub_mul_cast_lucasSeqInt_neg_one_real r n₂ -
    (A₃ : ℝ) * sub_mul_cast_lucasSeqInt_neg_one_real r n₃ -
    (A₄ : ℝ) * sub_mul_cast_lucasSeqInt_neg_one_real r n₄

/-- Four-term parametric family bridge: if $r \ge 1$ and
$A_1 \alpha_r^k + A_2 \alpha_r^j + A_3 \alpha_r^i + A_4 = 0$, then
$A_1 \beta_r^k + A_2 \beta_r^j + A_3 \beta_r^i + A_4 = 0$ and
$A_1 U_{t + k}(r) + A_2 U_{t + j}(r) + A_3 U_{t + i}(r) + A_4 U_t(r) = 0$ for all $t$. -/
theorem fourTerm_parametric_solution {r A₁ A₂ A₃ A₄ : ℤ} {i j k : ℕ} (hr : 1 ≤ r)
    (hroot : (A₁ : ℝ) * lucasCharRootPos r ^ k + (A₂ : ℝ) * lucasCharRootPos r ^ j +
      (A₃ : ℝ) * lucasCharRootPos r ^ i + (A₄ : ℝ) = 0) :
    ((A₁ : ℝ) * lucasCharRootNeg r ^ k + (A₂ : ℝ) * lucasCharRootNeg r ^ j +
      (A₃ : ℝ) * lucasCharRootNeg r ^ i + (A₄ : ℝ) = 0) ∧
      ∀ t : ℕ,
        A₁ * lucasSeqInt r (-1) (t + k) + A₂ * lucasSeqInt r (-1) (t + j) +
          A₃ * lucasSeqInt r (-1) (t + i) + A₄ * lucasSeqInt r (-1) t = 0 := by
  let P : ℤ[X] := Polynomial.C A₁ * Polynomial.X ^ k + Polynomial.C A₂ * Polynomial.X ^ j +
    Polynomial.C A₃ * Polynomial.X ^ i + Polynomial.C A₄
  have hroot_neg :
      (A₁ : ℝ) * lucasCharRootNeg r ^ k + (A₂ : ℝ) * lucasCharRootNeg r ^ j +
        (A₃ : ℝ) * lucasCharRootNeg r ^ i + (A₄ : ℝ) = 0 := by
    simpa [P] using (aeval_lucasCharRootNeg_eq_zero_iff hr P).mpr (by simpa [P] using hroot)
  refine ⟨hroot_neg, fun t ↦ ?_⟩
  set α := lucasCharRootPos r; set β := lucasCharRootNeg r
  have hdiff_ne : α - β ≠ 0 := by
    change lucasCharRootPos r - lucasCharRootNeg r ≠ 0; rw [lucasCharRootPos_sub_neg]; positivity
  have hreal : (α - β) * ((A₁ : ℝ) * lucasSeqInt r (-1) (t + k) +
      (A₂ : ℝ) * lucasSeqInt r (-1) (t + j) + (A₃ : ℝ) * lucasSeqInt r (-1) (t + i) +
      (A₄ : ℝ) * lucasSeqInt r (-1) t) = 0 := by
    linear_combination (A₁ : ℝ) * sub_mul_cast_lucasSeqInt_neg_one_real r (t + k) +
      (A₂ : ℝ) * sub_mul_cast_lucasSeqInt_neg_one_real r (t + j) +
      (A₃ : ℝ) * sub_mul_cast_lucasSeqInt_neg_one_real r (t + i) +
      (A₄ : ℝ) * sub_mul_cast_lucasSeqInt_neg_one_real r t +
      (A₁ : ℝ) * pow_add α t k + (A₂ : ℝ) * pow_add α t j + (A₃ : ℝ) * pow_add α t i -
      (A₁ : ℝ) * pow_add β t k - (A₂ : ℝ) * pow_add β t j - (A₃ : ℝ) * pow_add β t i +
      α ^ t * hroot - β ^ t * hroot_neg
  exact_mod_cast (mul_eq_zero.mp hreal).resolve_left hdiff_ne

/-- Three-term parametric family bridge: if $r \ge 1$ and
$A_1 \alpha_r^j + A_2 \alpha_r^i + A_3 = 0$, then $A_1 \beta_r^j + A_2 \beta_r^i + A_3 = 0$ and
$A_1 U_{t + j}(r) + A_2 U_{t + i}(r) + A_3 U_t(r) + A_4 U_0(r) = 0$ for all $t$. -/
theorem threeTerm_parametric_solution {r A₁ A₂ A₃ : ℤ} (A₄ : ℤ) {i j : ℕ} (hr : 1 ≤ r)
    (hroot : (A₁ : ℝ) * lucasCharRootPos r ^ j + (A₂ : ℝ) * lucasCharRootPos r ^ i +
      (A₃ : ℝ) = 0) :
    ((A₁ : ℝ) * lucasCharRootNeg r ^ j + (A₂ : ℝ) * lucasCharRootNeg r ^ i + (A₃ : ℝ) = 0) ∧
      ∀ t : ℕ,
        A₁ * lucasSeqInt r (-1) (t + j) + A₂ * lucasSeqInt r (-1) (t + i) +
          A₃ * lucasSeqInt r (-1) t + A₄ * lucasSeqInt r (-1) 0 = 0 := by
  obtain ⟨hneg4, hfam4⟩ := fourTerm_parametric_solution hr (by simpa using hroot :
    (A₁ : ℝ) * lucasCharRootPos r ^ j + (A₂ : ℝ) * lucasCharRootPos r ^ i +
      (A₃ : ℝ) * lucasCharRootPos r ^ 0 + ((0 : ℤ) : ℝ) = 0)
  refine ⟨by simpa using hneg4, fun t ↦ ?_⟩
  have ht := hfam4 t; simp only [add_zero, zero_mul] at ht
  rw [ht, lucasSeqInt_zero, mul_zero, add_zero]

end NormAndParametricHelpers

section StepDownAnalysis

private lemma coeffMax_pos_real {A₁ A₂ A₃ A₄ : ℤ} (hA1 : A₁ ≠ 0) :
    (0 : ℝ) < (coeffMax A₁ A₂ A₃ A₄ : ℝ) := by
  have := one_le_coeffMax_of_first_ne_zero A₂ A₃ A₄ hA1
  exact_mod_cast (by omega : 0 < coeffMax A₁ A₂ A₃ A₄)

private lemma pow_mul_pow_sub (x : ℝ) {a b : ℕ} (h : a ≤ b) :
    x ^ a * x ^ (b - a) = x ^ b := by rw [← pow_add, Nat.add_sub_cancel' h]

private lemma pow_sub_mul_pow (x : ℝ) {a b : ℕ} (h : a ≤ b) :
    x ^ (b - a) * x ^ a = x ^ b := by rw [← pow_add, Nat.sub_add_cancel h]

private lemma pow_sub_le_of_gap_chain {α c₁ c₂ : ℝ} {a b c : ℕ} (hα : 0 ≤ α)
    (hab : a ≤ b) (hbc : b ≤ c) (h1 : α ^ (c - b) ≤ c₁) (h2 : α ^ (b - a) ≤ c₂) :
    α ^ (c - a) ≤ c₁ * c₂ := by
  have hexp : α ^ (c - a) = α ^ (c - b) * α ^ (b - a) := by rw [← pow_add]; congr 1; omega
  rw [hexp]; exact mul_le_mul h1 h2 (pow_nonneg hα _) ((pow_nonneg hα _).trans h1)

private lemma pow_sub_lt_of_gap_chain {α c₁ c₂ : ℝ} {a b c : ℕ} (hα : 0 ≤ α)
    (hc₂ : 0 < c₂) (hab : a ≤ b) (hbc : b ≤ c) (h1 : α ^ (c - b) < c₁)
    (h2 : α ^ (b - a) ≤ c₂) :
    α ^ (c - a) < c₁ * c₂ := by
  have hexp : α ^ (c - a) = α ^ (c - b) * α ^ (b - a) := by rw [← pow_add]; congr 1; omega
  rw [hexp]; exact mul_lt_mul_of_nonneg_of_pos h1 h2 (pow_nonneg hα _) hc₂

private lemma pow_le_of_gap_chain {α c₁ c₂ : ℝ} {b c : ℕ} (hα : 0 ≤ α)
    (hbc : b ≤ c) (h1 : α ^ (c - b) ≤ c₁) (h2 : α ^ b ≤ c₂) : α ^ c ≤ c₁ * c₂ := by
  simpa using pow_sub_le_of_gap_chain hα (Nat.zero_le b) hbc h1 (by simpa using h2)

private lemma pow_lt_of_gap_chain {α c₁ c₂ : ℝ} {b c : ℕ} (hα : 0 ≤ α)
    (hc₂ : 0 < c₂) (hbc : b ≤ c) (h1 : α ^ (c - b) < c₁) (h2 : α ^ b ≤ c₂) :
    α ^ c < c₁ * c₂ := by
  simpa using pow_sub_lt_of_gap_chain hα hc₂ (Nat.zero_le b) hbc h1 (by simpa using h2)

private lemma abs_mul_sub_ge {a b c d e : ℝ} (ha : 0 ≤ a) (hbc : c ≤ |b|) (hde : |d| ≤ e) :
    a * c - e ≤ |a * b - d| := by
  have h1 := abs_sub_abs_le_abs_sub (a * b) d
  have h2 : a * c ≤ |a * b| := by
    rw [abs_mul, abs_of_nonneg ha]; exact mul_le_mul_of_nonneg_left hbc ha
  linarith

private lemma abs_mul_pow_sub_pow_le {r A : ℤ} {k s : ℕ} {X₀ : ℤ} (hr : 1 ≤ r)
    (hs : 1 ≤ s) (hks : k ≤ s) (hA : |A| ≤ X₀) :
    |(A : ℝ) * (lucasCharRootPos r ^ k - lucasCharRootNeg r ^ k)| ≤
      (7 / 5 : ℝ) * (X₀ : ℝ) * lucasCharRootPos r ^ s := by
  rw [abs_mul]
  have hA_r := abs_intCast_le hA
  have hd := abs_pow_sub_pow_lucasCharRoot_le_seven_fifths hr hs hks
  have hX0 : (0 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast (abs_nonneg A).trans hA
  calc |(A : ℝ)| * |lucasCharRootPos r ^ k - lucasCharRootNeg r ^ k|
      ≤ (X₀ : ℝ) * ((7 / 5 : ℝ) * lucasCharRootPos r ^ s) :=
        mul_le_mul hA_r hd (abs_nonneg _) hX0
    _ = (7 / 5 : ℝ) * (X₀ : ℝ) * lucasCharRootPos r ^ s := by ring

/-- Sharpened leading exponential gap bound $\alpha_r^{n_1 - n_2} < \frac{23}{5} X_0$. -/
theorem sortedFourTerm_rpow_gap_lt_sharp {r A₁ A₂ A₃ A₄ : ℤ} {n₁ n₂ n₃ n₄ : ℕ} (hr : 1 ≤ r)
    (h : SortedFourTermLucasEq r A₁ A₂ A₃ A₄ n₁ n₂ n₃ n₄) :
    lucasCharRootPos r ^ (n₁ - n₂) < (23 / 5 : ℝ) * (coeffMax A₁ A₂ A₃ A₄ : ℝ) := by
  rcases h with ⟨hn43, hn32, hn21, hA1, _, _, heq⟩
  set X₀ : ℤ := coeffMax A₁ A₂ A₃ A₄
  have hX_pos := coeffMax_pos_real (A₂ := A₂) (A₃ := A₃) (A₄ := A₄) hA1
  set α := lucasCharRootPos r; set β := lucasCharRootNeg r
  have hα0 : 0 < α := lucasCharRootPos_pos r; have hα1 : 1 < α := one_lt_lucasCharRootPos hr
  have hA1_r : (1 : ℝ) ≤ |(A₁ : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA1
  have hA1X_r := abs_intCast_le (abs_first_le_coeffMax A₁ A₂ A₃ A₄)
  have htri : |(A₁ : ℝ) * α ^ n₁| ≤
      |(A₂ : ℝ) * (α ^ n₂ - β ^ n₂)| + |(A₃ : ℝ) * (α ^ n₃ - β ^ n₃)| +
        |(A₄ : ℝ) * (α ^ n₄ - β ^ n₄)| + |(A₁ : ℝ) * β ^ n₁| := by
    have hlin : (A₁ : ℝ) * α ^ n₁ =
        (-((A₂ : ℝ) * (α ^ n₂ - β ^ n₂)) + -((A₃ : ℝ) * (α ^ n₃ - β ^ n₃))) +
          (-((A₄ : ℝ) * (α ^ n₄ - β ^ n₄)) + (A₁ : ℝ) * β ^ n₁) := by
      linear_combination binet_linear_comb_eq_zero heq
    rw [hlin]
    have t1 := abs_add_le (-((A₂ : ℝ) * (α ^ n₂ - β ^ n₂)) + -((A₃ : ℝ) * (α ^ n₃ - β ^ n₃)))
      (-((A₄ : ℝ) * (α ^ n₄ - β ^ n₄)) + (A₁ : ℝ) * β ^ n₁)
    have t2 := abs_add_le (-((A₂ : ℝ) * (α ^ n₂ - β ^ n₂))) (-((A₃ : ℝ) * (α ^ n₃ - β ^ n₃)))
    have t3 := abs_add_le (-((A₄ : ℝ) * (α ^ n₄ - β ^ n₄))) ((A₁ : ℝ) * β ^ n₁)
    simp only [abs_neg] at t1 t2 t3; linarith
  have hrhs_lt : |(A₁ : ℝ) * α ^ n₁| < (23 / 5 : ℝ) * (X₀ : ℝ) * α ^ n₂ := by
    rcases Nat.eq_zero_or_pos n₂ with hn2_0 | hn2_pos
    · have hn3_0 : n₃ = 0 := by omega
      have hn4_0 : n₄ = 0 := by omega
      have hβn1 : |β ^ n₁| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_lucasCharRootNeg_lt_one hr).le
      have h4 : |(A₁ : ℝ) * β ^ n₁| ≤ (X₀ : ℝ) := by
        rw [abs_mul]; simpa using mul_le_mul hA1X_r hβn1 (abs_nonneg _) hX_pos.le
      simp only [hn2_0, hn3_0, hn4_0, pow_zero, sub_self, mul_zero, abs_zero, add_zero, zero_add]
        at htri ⊢
      linarith
    · have h1 := abs_mul_pow_sub_pow_le hr hn2_pos le_rfl (abs_second_le_coeffMax A₁ A₂ A₃ A₄)
      have h2 := abs_mul_pow_sub_pow_le hr hn2_pos hn32 (abs_third_le_coeffMax A₁ A₂ A₃ A₄)
      have h3 := abs_mul_pow_sub_pow_le hr hn2_pos (hn43.trans hn32)
        (abs_fourth_le_coeffMax A₁ A₂ A₃ A₄)
      have hβn1_lt : |β ^ n₁| < (2 / 5 : ℝ) * α ^ n₂ := by
        have hpow_le : α⁻¹ ^ n₁ ≤ α⁻¹ ^ 2 := pow_le_pow_of_le_one (inv_nonneg.mpr hα0.le)
          (inv_le_one_of_one_le₀ hα1.le) (by omega : 2 ≤ n₁)
        calc |β ^ n₁| = α⁻¹ ^ n₁ := by rw [abs_pow, abs_lucasCharRootNeg]
          _ ≤ α⁻¹ ^ 2 := hpow_le
          _ < 2 / 5 := inv_lucasCharRootPos_sq_lt_two_fifths hr
          _ ≤ (2 / 5 : ℝ) * α ^ n₂ := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hα1.le)
      have h4_lt : |(A₁ : ℝ) * β ^ n₁| < (X₀ : ℝ) * ((2 / 5 : ℝ) * α ^ n₂) := by
        rw [abs_mul]; exact (mul_lt_mul_of_pos_left hβn1_lt (by linarith)).trans_le (by gcongr)
      linarith
  have hle : α ^ n₁ ≤ |(A₁ : ℝ) * α ^ n₁| := by
    rw [abs_mul, abs_of_pos (pow_pos hα0 n₁)]; nlinarith [pow_pos hα0 n₁]
  have hmul_lt : α ^ n₁ < (23 / 5 : ℝ) * (X₀ : ℝ) * α ^ n₂ := hle.trans_lt hrhs_lt
  rw [← pow_sub_mul_pow α hn21.le] at hmul_lt
  exact lt_of_mul_lt_mul_right hmul_lt (pow_nonneg hα0.le n₂)

private lemma stepDown_setup {r A₁ A₂ A₃ A₄ : ℤ} {n₁ n₂ n₃ n₄ : ℕ} (hr : 1 ≤ r)
    (h : SortedFourTermLucasEq r A₁ A₂ A₃ A₄ n₁ n₂ n₃ n₄) :
    lucasCharRootPos r ^ (n₁ - n₂) < (23 / 5 : ℝ) * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ∧
      (0 : ℝ) < (coeffMax A₁ A₂ A₃ A₄ : ℝ) ∧
      0 < lucasCharRootPos r :=
  ⟨sortedFourTerm_rpow_gap_lt_sharp hr h,
    coeffMax_pos_real (A₂ := A₂) (A₃ := A₃) (A₄ := A₄) h.2.2.2.1,
    lucasCharRootPos_pos r⟩

/-- Sharpened first step-down dichotomy: either $\alpha_r^{n_2} < 3 X_0$ and
$\alpha_r^{n_1} < 21 X_0^2$, or $\alpha_r^{n_2 - n_3} \le \frac{28}{3} X_0^2$. -/
theorem step1_n2_or_gap_bound {r A₁ A₂ A₃ A₄ : ℤ} {n₁ n₂ n₃ n₄ : ℕ} (hr : 1 ≤ r)
    (h : SortedFourTermLucasEq r A₁ A₂ A₃ A₄ n₁ n₂ n₃ n₄) :
    (lucasCharRootPos r ^ n₂ < 3 * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ∧
      lucasCharRootPos r ^ n₁ < 21 * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 2) ∨
    lucasCharRootPos r ^ (n₂ - n₃) ≤ (28 / 3 : ℝ) * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 2 := by
  obtain ⟨hgap1, hX_pos, hα0⟩ := stepDown_setup hr h
  rcases h with ⟨hn43, hn32, hn21, hA1, _, _, heq⟩
  set X₀ : ℤ := coeffMax A₁ A₂ A₃ A₄
  set α := lucasCharRootPos r; set β := lucasCharRootNeg r
  have htail2 := tail_beta_two_sharp_le hr (coeffMax_nonneg A₁ A₂ A₃ A₄) hn21
    (abs_first_le_coeffMax A₁ A₂ A₃ A₄) (abs_second_le_coeffMax A₁ A₂ A₃ A₄)
  have hP₂_pos_ge : 1 / (2 * (X₀ : ℝ)) ≤ |(A₁ : ℝ) * α ^ (n₁ - n₂) + (A₂ : ℝ)| := by
    let P₂ : ℤ[X] := Polynomial.C A₁ * Polynomial.X ^ (n₁ - n₂) + Polynomial.C A₂
    have ht := tail_beta_two_sharp_le hr (coeffMax_nonneg A₁ A₂ A₃ A₄) (by omega : 0 < n₁ - n₂)
      (abs_first_le_coeffMax A₁ A₂ A₃ A₄) (abs_second_le_coeffMax A₁ A₂ A₃ A₄)
    have hneg : |Polynomial.aeval β P₂| ≤ 2 * (X₀ : ℝ) := by
      simp only [P₂, map_add, map_mul, map_pow, map_intCast, Polynomial.aeval_X, eq_intCast]
      simp only [pow_zero, mul_one] at ht; linarith
    simpa [P₂] using poly_norm_lower_bound (P := P₂) (B := 2 * (X₀ : ℝ)) hr (by positivity)
      (aeval_twoTerm_ne_zero hr hA1 (by omega)) hneg
  have hbinet_eq :
      α ^ n₂ * ((A₁ : ℝ) * α ^ (n₁ - n₂) + (A₂ : ℝ)) - ((A₁ : ℝ) * β ^ n₁ + (A₂ : ℝ) * β ^ n₂) =
        -(A₃ : ℝ) * (α ^ n₃ - β ^ n₃) - (A₄ : ℝ) * (α ^ n₄ - β ^ n₄) := by
    linear_combination binet_linear_comb_eq_zero heq + (A₁ : ℝ) * pow_mul_pow_sub α hn21.le
  have hrhs_le : |-(A₃ : ℝ) * (α ^ n₃ - β ^ n₃) - (A₄ : ℝ) * (α ^ n₄ - β ^ n₄)| ≤
      (14 / 5 : ℝ) * (X₀ : ℝ) * α ^ n₃ := by
    rcases Nat.eq_zero_or_pos n₃ with hn3_0 | hn3_pos
    · have hn4_0 : n₄ = 0 := by omega
      simp only [hn3_0, hn4_0, pow_zero, sub_self, mul_zero, abs_zero]; positivity
    · have h3 := abs_mul_pow_sub_pow_le hr hn3_pos le_rfl (abs_third_le_coeffMax A₁ A₂ A₃ A₄)
      have h4 := abs_mul_pow_sub_pow_le hr hn3_pos hn43 (abs_fourth_le_coeffMax A₁ A₂ A₃ A₄)
      have hsub := abs_sub (-(A₃ : ℝ) * (α ^ n₃ - β ^ n₃)) ((A₄ : ℝ) * (α ^ n₄ - β ^ n₄))
      rw [neg_mul] at hsub ⊢; rw [abs_neg] at hsub; linarith
  have hlhs_ge := abs_mul_sub_ge (pow_nonneg hα0.le n₂) hP₂_pos_ge htail2
  rw [hbinet_eq] at hlhs_ge
  have h0 : α ^ n₂ / (2 * (X₀ : ℝ)) = α ^ n₂ * (1 / (2 * (X₀ : ℝ))) := by ring
  have hcomb : α ^ n₂ / (2 * (X₀ : ℝ)) - (5 * (X₀ : ℝ)) / (3 * α ^ n₂) ≤
      (14 / 5 : ℝ) * (X₀ : ℝ) * α ^ n₃ := by linarith
  by_cases hcase :
      α ^ n₂ / (2 * (X₀ : ℝ)) - (5 * (X₀ : ℝ)) / (3 * α ^ n₂) ≤ 3 * α ^ n₂ / (10 * (X₀ : ℝ))
  · left
    have hfrac : α ^ n₂ / (2 * (X₀ : ℝ)) - 3 * α ^ n₂ / (10 * (X₀ : ℝ)) =
        α ^ n₂ / (5 * (X₀ : ℝ)) := by ring
    have hdiv : α ^ n₂ / (5 * (X₀ : ℝ)) ≤ (5 * (X₀ : ℝ)) / (3 * α ^ n₂) := by linarith
    have hmul : 3 * (α ^ n₂) ^ 2 ≤ 25 * (X₀ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hdiv; linarith
    have hn2_lt : α ^ n₂ < 3 * (X₀ : ℝ) := by nlinarith [pow_pos hα0 n₂]
    exact ⟨hn2_lt, by
      rw [← pow_sub_mul_pow α hn21.le]
      have hprod := mul_lt_mul'' hgap1 hn2_lt (pow_nonneg hα0.le _) (pow_nonneg hα0.le _)
      nlinarith [sq_nonneg (X₀ : ℝ)]⟩
  · right
    push Not at hcase
    have hstep : 3 * α ^ n₂ / (10 * (X₀ : ℝ)) ≤ (14 / 5 : ℝ) * (X₀ : ℝ) * α ^ n₃ := by linarith
    have hmul : α ^ n₂ ≤ (28 / 3 : ℝ) * (X₀ : ℝ) ^ 2 * α ^ n₃ := by
      rw [div_le_iff₀ (by positivity)] at hstep; linarith
    rw [← pow_sub_mul_pow α hn32] at hmul
    exact le_of_mul_le_mul_right hmul (pow_pos hα0 n₃)

/-- Sharpened second step-down trichotomy: three-term parametric equation with $n_4 = 0$,
small-$n_3$ bounds, or $\alpha_r^{n_3 - n_4} \le \frac{48}{5} X_0^2$. -/
theorem step2_parametric_or_n3_or_gap_bound {r A₁ A₂ A₃ A₄ : ℤ} {n₁ n₂ n₃ n₄ : ℕ} (hr : 1 ≤ r)
    (h : SortedFourTermLucasEq r A₁ A₂ A₃ A₄ n₁ n₂ n₃ n₄)
    (hA4_norm : A₄ = 0 → n₄ = 0)
    (hgap2 : lucasCharRootPos r ^ (n₂ - n₃) ≤ (28 / 3 : ℝ) * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 2) :
    ((A₁ : ℝ) * lucasCharRootPos r ^ (n₁ - n₃) +
        (A₂ : ℝ) * lucasCharRootPos r ^ (n₂ - n₃) + (A₃ : ℝ) = 0 ∧
      n₄ = 0 ∧
      lucasCharRootPos r ^ (n₁ - n₃) < (644 / 15 : ℝ) * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 3) ∨
    (lucasCharRootPos r ^ n₃ ≤ 4 * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ∧
      lucasCharRootPos r ^ n₂ ≤ (112 / 3 : ℝ) * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 3 ∧
      lucasCharRootPos r ^ n₁ < (2576 / 15 : ℝ) * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 4) ∨
    lucasCharRootPos r ^ (n₃ - n₄) ≤ (48 / 5 : ℝ) * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 2 := by
  obtain ⟨hgap1, hX_pos, hα0⟩ := stepDown_setup hr h
  rcases h with ⟨hn43, hn32, hn21, _, _, _, heq⟩
  set X₀ : ℤ := coeffMax A₁ A₂ A₃ A₄
  set α := lucasCharRootPos r
  set β := lucasCharRootNeg r
  have hj_lt : α ^ (n₁ - n₃) < (644 / 15 : ℝ) * (X₀ : ℝ) ^ 3 :=
    (pow_sub_lt_of_gap_chain hα0.le (by positivity) hn32 hn21.le hgap1 hgap2).trans_eq (by ring)
  by_cases h6 : (A₁ : ℝ) * α ^ (n₁ - n₃) + (A₂ : ℝ) * α ^ (n₂ - n₃) + (A₃ : ℝ) = 0
  · left
    have hn4_eq0 : n₄ = 0 := by
      by_cases hA4_0 : A₄ = 0
      · exact hA4_norm hA4_0
      · obtain ⟨_, hfam⟩ := threeTerm_parametric_solution A₄ hr h6
        have hfam_n3 := hfam n₃
        rw [Nat.add_sub_cancel' (by omega : n₃ ≤ n₁), Nat.add_sub_cancel' hn32,
          lucasSeqInt_zero, mul_zero, add_zero] at hfam_n3
        have hUn4 : lucasSeqInt r (-1) n₄ = 0 :=
          (mul_eq_zero.mp (by linarith : A₄ * lucasSeqInt r (-1) n₄ = 0)).resolve_left hA4_0
        by_contra! hn4_pos
        exact (lucasSeqInt_neg_one_pos hr (by omega : 1 ≤ n₄)).ne' hUn4
    exact ⟨h6, hn4_eq0, hj_lt⟩
  · right
    have htail3 := tail_beta_three_le hr (coeffMax_nonneg A₁ A₂ A₃ A₄) hn32 hn21
      (abs_first_le_coeffMax A₁ A₂ A₃ A₄) (abs_second_le_coeffMax A₁ A₂ A₃ A₄)
      (abs_third_le_coeffMax A₁ A₂ A₃ A₄)
    have hP₃_pos_ge : 1 / (3 * (X₀ : ℝ)) ≤
        |(A₁ : ℝ) * α ^ (n₁ - n₃) + (A₂ : ℝ) * α ^ (n₂ - n₃) + (A₃ : ℝ)| := by
      let P₃ : ℤ[X] := Polynomial.C A₁ * Polynomial.X ^ (n₁ - n₃) +
        Polynomial.C A₂ * Polynomial.X ^ (n₂ - n₃) + Polynomial.C A₃
      have ht := tail_beta_three_le hr (coeffMax_nonneg A₁ A₂ A₃ A₄) (by omega : 0 ≤ n₂ - n₃)
        (by omega : n₂ - n₃ < n₁ - n₃) (abs_first_le_coeffMax A₁ A₂ A₃ A₄)
        (abs_second_le_coeffMax A₁ A₂ A₃ A₄) (abs_third_le_coeffMax A₁ A₂ A₃ A₄)
      simpa [P₃] using poly_norm_lower_bound (P := P₃) (B := 3 * (X₀ : ℝ)) hr (by positivity)
        (by simpa [P₃] using h6) (by simpa [P₃] using ht)
    have hbinet_eq :
        α ^ n₃ * ((A₁ : ℝ) * α ^ (n₁ - n₃) + (A₂ : ℝ) * α ^ (n₂ - n₃) + (A₃ : ℝ)) -
          ((A₁ : ℝ) * β ^ n₁ + (A₂ : ℝ) * β ^ n₂ + (A₃ : ℝ) * β ^ n₃) =
          -(A₄ : ℝ) * (α ^ n₄ - β ^ n₄) := by
      linear_combination binet_linear_comb_eq_zero heq +
        (A₁ : ℝ) * pow_mul_pow_sub α (by omega : n₃ ≤ n₁) + (A₂ : ℝ) * pow_mul_pow_sub α hn32
    have hrhs_le : |-(A₄ : ℝ) * (α ^ n₄ - β ^ n₄)| ≤ (7 / 5 : ℝ) * (X₀ : ℝ) * α ^ n₄ := by
      rcases Nat.eq_zero_or_pos n₄ with hn4_0 | hn4_pos
      · simp only [hn4_0, pow_zero, sub_self, mul_zero, abs_zero]; positivity
      · rw [neg_mul, abs_neg]
        exact abs_mul_pow_sub_pow_le hr hn4_pos le_rfl (abs_fourth_le_coeffMax A₁ A₂ A₃ A₄)
    have hlhs_ge := abs_mul_sub_ge (pow_nonneg hα0.le n₃) hP₃_pos_ge htail3
    rw [hbinet_eq] at hlhs_ge
    have h0 : α ^ n₃ / (3 * (X₀ : ℝ)) = α ^ n₃ * (1 / (3 * (X₀ : ℝ))) := by ring
    have hcomb : α ^ n₃ / (3 * (X₀ : ℝ)) - 3 * (X₀ : ℝ) / α ^ n₃ ≤
        (7 / 5 : ℝ) * (X₀ : ℝ) * α ^ n₄ := by linarith
    by_cases hcase :
        α ^ n₃ / (3 * (X₀ : ℝ)) - 3 * (X₀ : ℝ) / α ^ n₃ ≤ 7 * α ^ n₃ / (48 * (X₀ : ℝ))
    · left
      have hfrac : α ^ n₃ / (3 * (X₀ : ℝ)) - 7 * α ^ n₃ / (48 * (X₀ : ℝ)) =
          3 * α ^ n₃ / (16 * (X₀ : ℝ)) := by ring
      have hdiv : 3 * α ^ n₃ / (16 * (X₀ : ℝ)) ≤ 3 * (X₀ : ℝ) / α ^ n₃ := by linarith
      have hmul : 3 * (α ^ n₃) ^ 2 ≤ 48 * (X₀ : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)] at hdiv; linarith
      have hn3_le : α ^ n₃ ≤ 4 * (X₀ : ℝ) := by nlinarith [pow_pos hα0 n₃]
      have hn2_le : α ^ n₂ ≤ (112 / 3 : ℝ) * (X₀ : ℝ) ^ 3 :=
        (pow_le_of_gap_chain hα0.le hn32 hgap2 hn3_le).trans_eq (by ring)
      exact ⟨hn3_le, hn2_le,
        (pow_lt_of_gap_chain hα0.le (by positivity) hn21.le hgap1 hn2_le).trans_eq (by ring)⟩
    · right
      push Not at hcase
      have hstep : 7 * α ^ n₃ / (48 * (X₀ : ℝ)) ≤ (7 / 5 : ℝ) * (X₀ : ℝ) * α ^ n₄ := by linarith
      have hmul : α ^ n₃ ≤ (48 / 5 : ℝ) * (X₀ : ℝ) ^ 2 * α ^ n₄ := by
        rw [div_le_iff₀ (by positivity)] at hstep; linarith
      rw [← pow_sub_mul_pow α hn43] at hmul
      exact le_of_mul_le_mul_right hmul (pow_pos hα0 n₄)

/-- Sharpened third step-down dichotomy into the four-term parametric family or sporadic bounds. -/
theorem step3_parametric_or_sporadic_bound {r A₁ A₂ A₃ A₄ : ℤ} {n₁ n₂ n₃ n₄ : ℕ} (hr : 1 ≤ r)
    (h : SortedFourTermLucasEq r A₁ A₂ A₃ A₄ n₁ n₂ n₃ n₄)
    (h6_ne : (A₁ : ℝ) * lucasCharRootPos r ^ (n₁ - n₃) +
      (A₂ : ℝ) * lucasCharRootPos r ^ (n₂ - n₃) + (A₃ : ℝ) ≠ 0)
    (hgap2 : lucasCharRootPos r ^ (n₂ - n₃) ≤ (28 / 3 : ℝ) * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 2)
    (hgap3 : lucasCharRootPos r ^ (n₃ - n₄) ≤ (48 / 5 : ℝ) * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 2) :
    (A₄ ≠ 0 ∧
      (A₁ : ℝ) * lucasCharRootPos r ^ (n₁ - n₄) +
        (A₂ : ℝ) * lucasCharRootPos r ^ (n₂ - n₄) +
        (A₃ : ℝ) * lucasCharRootPos r ^ (n₃ - n₄) + (A₄ : ℝ) = 0 ∧
      lucasCharRootPos r ^ (n₃ - n₄) ≤ 3 * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ∧
      lucasCharRootPos r ^ (n₂ - n₄) ≤ 28 * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 3 ∧
      lucasCharRootPos r ^ (n₁ - n₄) < (644 / 5 : ℝ) * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 4) ∨
    (lucasCharRootPos r ^ n₄ ≤ 4 * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ∧
      lucasCharRootPos r ^ n₃ ≤ 50 * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 3 ∧
      lucasCharRootPos r ^ n₂ ≤ 1000 * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 5 ∧
      lucasCharRootPos r ^ n₁ < 10000 * (coeffMax A₁ A₂ A₃ A₄ : ℝ) ^ 6) := by
  obtain ⟨hgap1, hX_pos, hα0⟩ := stepDown_setup hr h
  rcases h with ⟨hn43, hn32, hn21, _, _, _, heq⟩
  set X₀ : ℤ := coeffMax A₁ A₂ A₃ A₄
  set α := lucasCharRootPos r
  set β := lucasCharRootNeg r
  have htail := tail_beta_three_le hr (coeffMax_nonneg A₁ A₂ A₃ A₄)
    (by omega : n₃ - n₄ ≤ n₂ - n₄) (by omega : n₂ - n₄ < n₁ - n₄)
    (abs_first_le_coeffMax A₁ A₂ A₃ A₄) (abs_second_le_coeffMax A₁ A₂ A₃ A₄)
    (abs_third_le_coeffMax A₁ A₂ A₃ A₄)
  by_cases h10 : (A₁ : ℝ) * α ^ (n₁ - n₄) + (A₂ : ℝ) * α ^ (n₂ - n₄) +
      (A₃ : ℝ) * α ^ (n₃ - n₄) + (A₄ : ℝ) = 0
  · left
    have hA4_ne : A₄ ≠ 0 := by
      rintro rfl
      have hp1 : α ^ (n₁ - n₄) = α ^ (n₃ - n₄) * α ^ (n₁ - n₃) := by rw [← pow_add]; congr 1; omega
      have hp2 : α ^ (n₂ - n₄) = α ^ (n₃ - n₄) * α ^ (n₂ - n₃) := by rw [← pow_add]; congr 1; omega
      have hfac : α ^ (n₃ - n₄) *
          ((A₁ : ℝ) * α ^ (n₁ - n₃) + (A₂ : ℝ) * α ^ (n₂ - n₃) + (A₃ : ℝ)) = 0 := by
        linear_combination h10 - (A₁ : ℝ) * hp1 - (A₂ : ℝ) * hp2
      exact h6_ne ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hα0.ne'))
    obtain ⟨hconj, _⟩ := fourTerm_parametric_solution hr h10
    have htail_eq :
        (A₁ : ℝ) * β ^ (n₁ - n₄) + (A₂ : ℝ) * β ^ (n₂ - n₄) + (A₃ : ℝ) * β ^ (n₃ - n₄) =
          -(A₄ : ℝ) := by linear_combination hconj
    rw [htail_eq, abs_neg] at htail
    have hA4_ge : (1 : ℝ) ≤ |(A₄ : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hA4_ne
    have hgap3_sharp : α ^ (n₃ - n₄) ≤ 3 * (X₀ : ℝ) := by
      simpa [X₀] using (le_div_iff₀ (pow_pos hα0 _)).mp (hA4_ge.trans htail)
    have hj4_le : α ^ (n₂ - n₄) ≤ 28 * (X₀ : ℝ) ^ 3 :=
      (pow_sub_le_of_gap_chain hα0.le hn43 hn32 hgap2 hgap3_sharp).trans_eq (by ring)
    exact ⟨hA4_ne, h10, hgap3_sharp, hj4_le,
      (pow_sub_lt_of_gap_chain hα0.le (by positivity) (hn43.trans hn32) hn21.le hgap1
        hj4_le).trans_eq (by ring)⟩
  · right
    have hP₄_neg : |(A₁ : ℝ) * β ^ (n₁ - n₄) + (A₂ : ℝ) * β ^ (n₂ - n₄) +
        (A₃ : ℝ) * β ^ (n₃ - n₄) + (A₄ : ℝ)| ≤ 4 * (X₀ : ℝ) := by
      have hdiv1 : 3 * (X₀ : ℝ) / α ^ (n₃ - n₄) ≤ 3 * (X₀ : ℝ) :=
        div_le_self (by positivity) (one_le_pow₀ (one_lt_lucasCharRootPos hr).le)
      have hA4_r := abs_intCast_le (abs_fourth_le_coeffMax A₁ A₂ A₃ A₄)
      linarith [abs_add_le
        ((A₁ : ℝ) * β ^ (n₁ - n₄) + (A₂ : ℝ) * β ^ (n₂ - n₄) + (A₃ : ℝ) * β ^ (n₃ - n₄))
        (A₄ : ℝ)]
    have hP₄_pos_ge : 1 / (4 * (X₀ : ℝ)) ≤ |(A₁ : ℝ) * α ^ (n₁ - n₄) +
        (A₂ : ℝ) * α ^ (n₂ - n₄) + (A₃ : ℝ) * α ^ (n₃ - n₄) + (A₄ : ℝ)| := by
      let P₄ : ℤ[X] := Polynomial.C A₁ * Polynomial.X ^ (n₁ - n₄) + Polynomial.C A₂ *
        Polynomial.X ^ (n₂ - n₄) + Polynomial.C A₃ * Polynomial.X ^ (n₃ - n₄) + Polynomial.C A₄
      simpa [P₄] using poly_norm_lower_bound (P := P₄) (B := 4 * (X₀ : ℝ)) hr (by positivity)
        (by simpa [P₄] using h10) (by simpa [P₄] using hP₄_neg)
    have hbinet_eq :
        α ^ n₄ * ((A₁ : ℝ) * α ^ (n₁ - n₄) + (A₂ : ℝ) * α ^ (n₂ - n₄) +
          (A₃ : ℝ) * α ^ (n₃ - n₄) + (A₄ : ℝ)) =
        β ^ n₄ * ((A₁ : ℝ) * β ^ (n₁ - n₄) + (A₂ : ℝ) * β ^ (n₂ - n₄) +
          (A₃ : ℝ) * β ^ (n₃ - n₄) + (A₄ : ℝ)) := by
      linear_combination binet_linear_comb_eq_zero heq +
        (A₁ : ℝ) * pow_mul_pow_sub α (by omega : n₄ ≤ n₁) +
        (A₂ : ℝ) * pow_mul_pow_sub α (by omega : n₄ ≤ n₂) + (A₃ : ℝ) * pow_mul_pow_sub α hn43 -
        (A₁ : ℝ) * pow_mul_pow_sub β (by omega : n₄ ≤ n₁) -
        (A₂ : ℝ) * pow_mul_pow_sub β (by omega : n₄ ≤ n₂) - (A₃ : ℝ) * pow_mul_pow_sub β hn43
    have hlhs : α ^ n₄ / (4 * (X₀ : ℝ)) ≤ |α ^ n₄ * ((A₁ : ℝ) * α ^ (n₁ - n₄) +
        (A₂ : ℝ) * α ^ (n₂ - n₄) + (A₃ : ℝ) * α ^ (n₃ - n₄) + (A₄ : ℝ))| := by
      rw [abs_mul, abs_of_pos (pow_pos hα0 n₄), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using hP₄_pos_ge)
        (pow_nonneg hα0.le n₄)
    have hrhs : |β ^ n₄ * ((A₁ : ℝ) * β ^ (n₁ - n₄) + (A₂ : ℝ) * β ^ (n₂ - n₄) +
        (A₃ : ℝ) * β ^ (n₃ - n₄) + (A₄ : ℝ))| ≤ 4 * (X₀ : ℝ) / α ^ n₄ := by
      rw [abs_mul, abs_pow, abs_lucasCharRootNeg, inv_pow, div_eq_mul_inv, mul_comm (4 * (X₀ : ℝ))]
      exact mul_le_mul_of_nonneg_left hP₄_neg (by positivity)
    have hdiv : α ^ n₄ / (4 * (X₀ : ℝ)) ≤ 4 * (X₀ : ℝ) / α ^ n₄ :=
      hlhs.trans (by rw [hbinet_eq]; exact hrhs)
    have hmul : (α ^ n₄) ^ 2 ≤ 16 * (X₀ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (pow_pos hα0 n₄)] at hdiv; linarith
    have hn4_le : α ^ n₄ ≤ 4 * (X₀ : ℝ) := by nlinarith [pow_pos hα0 n₄]
    have hn3_le : α ^ n₃ ≤ 50 * (X₀ : ℝ) ^ 3 :=
      (pow_le_of_gap_chain hα0.le hn43 hgap3 hn4_le).trans (by nlinarith [pow_pos hX_pos 3])
    have hn2_le : α ^ n₂ ≤ 1000 * (X₀ : ℝ) ^ 5 :=
      (pow_le_of_gap_chain hα0.le hn32 hgap2 hn3_le).trans (by nlinarith [pow_pos hX_pos 5])
    exact ⟨hn4_le, hn3_le, hn2_le,
      (pow_lt_of_gap_chain hα0.le (by positivity) hn21.le hgap1 hn2_le).trans_le
        (by nlinarith [pow_pos hX_pos 6])⟩

end StepDownAnalysis

end Papers.arxiv_2105_01569
