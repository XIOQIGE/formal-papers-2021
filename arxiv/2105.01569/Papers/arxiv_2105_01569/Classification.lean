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

public import «Papers».arxiv_2105_01569.ParameterBound
public import «Papers».arxiv_2105_01569.StepDown

/-!
# Classification of Sporadic and Parametric Solutions (Theorem 3)

This module formalizes Theorem 3 of Ddamulira, Luca, and Tichy
(`arXiv:2105.01569v2`), combining the Section 1 reduction (`ParameterBound.lean`) with the
sharpened three-stage step-down bounds and parametric-family bridges of Section 2 (`StepDown.lean`):

1. **Direct sorted four-term classification (`classification_of_sortedFourTerm`)**: Theorem 3 on a
   normalized sorted four-term equation `SortedFourTermLucasEq r A₁ A₂ A₃ A₄ k₁ k₂ k₃ k₄`
   ($r \ge 1$, $A_4 = 0 \to k_4 = 0$, $k_4 < k_3 < k_2 < k_1$) with height
   $X_0 = \mathrm{coeffMax}(A_1, A_2, A_3, A_4)$, yielding the sporadic bounds
   $k_4 \le \log(4 X_0) / \log \varphi$, $k_3 \le \log(50 X_0^3) / \log \varphi$,
   $k_2 \le \log(1000 X_0^5) / \log \varphi$, $k_1 \le \log(10000 X_0^6) / \log \varphi$ and the
   two fixed-coefficient infinite parametric families.
2. **Theorem 3 (`classification_of_solutions`)**: complete dichotomy of solutions of
   `LucasPillaiEquation r A B C D n m n₁ m₁` ($r \ge 1$, $A \ne 0$, $B \ne 0$, $C = 0 \to D = 0$)
   into sporadic solutions (with all four printed logarithmic bounds at $X \mapsto 2 X$:
   $k_4 \le \log(8 X) / \log \varphi$, $k_3 \le \log(400 X^3) / \log \varphi$,
   $k_2 \le \log(32000 X^5) / \log \varphi$, $k_1 \le \log(640000 X^6) / \log \varphi$) and the two
   infinite parametric families (with $1 \le i < j$, $i \le 2 \log(8 X) / \log \varphi$,
   $j \le \log(500 X^3) / \log \varphi$ for the first family and $A_4 \ne 0$, $1 \le i < j < k$,
   $i \le \log(50 X^2) / \log \varphi$, $j \le \log(1600 X^3) / \log \varphi$,
   $k \le \log(25000 X^4) / \log \varphi$ for the second family), threading the signed universal
   linear-combination coupling witness
   $\varepsilon (A s(n) + B s(m) - C s(n_1) - D s(m_1)) = \sum_{l=1}^4 A_l s(k_l)$ across all three
   branches. All nine printed numerical bounds of Theorem 3 hold verbatim.
3. **Transposed-exponent counterexamples and disproofs
   (`theorem3_transposed_exponent_counterexample`,
   `theorem3_transposed_exponent_sorted_counterexample`, `theorem3_transposed_exponent_disproof`,
   and `theorem3_literal_transposed_disproof`)**: witnesses and full disproofs (even assuming
   $C = 0 \to D = 0$ and $r \le 14 X$) showing that Theorem 3(ii) requires
   $A_1 \alpha_r^j + A_2 \alpha_r^i + A_3 = 0$ rather than the printed transposed equation
   $A_1 \alpha_r^i + A_2 \alpha_r^j + A_3 = 0$.
4. **Non-degeneracy disproof when $C = 0$ (`theorem3_c_zero_unrepaired_disproof`)**: refutation of
   the coupled Theorem 3 statement when $C = 0 \to D = 0$ is omitted, even assuming $r \le 14 X$,
   witnessed at $(r, A, B, C, D) = (1, 1, 1, 0, 1)$, $(n, m, n_1, m_1) = (28, 0, 29, 28)$.

## Main declarations

* `Papers.arxiv_2105_01569.classification_of_sortedFourTerm`: direct classification of
  `SortedFourTermLucasEq` with `X₀` sporadic bounds and both fixed-coefficient parametric families.
* `Papers.arxiv_2105_01569.classification_of_solutions`: Theorem 3 with all
  nine exact printed numerical bounds, repaired polynomial order $A_1 T^j + A_2 T^i + A_3 = 0$,
  and universal linear-combination coupling witnesses in all three branches.
* `Papers.arxiv_2105_01569.Theorem3SporadicBranch`,
  `Papers.arxiv_2105_01569.Theorem3FirstFamilyBranch`, and
  `Papers.arxiv_2105_01569.Theorem3SecondFamilyBranch`: reducible branch predicates matching
  the three disjuncts of `classification_of_solutions`.
* `Papers.arxiv_2105_01569.theorem3_transposed_exponent_counterexample`,
  `Papers.arxiv_2105_01569.theorem3_transposed_exponent_sorted_counterexample`,
  `Papers.arxiv_2105_01569.theorem3_transposed_exponent_disproof`, and
  `Papers.arxiv_2105_01569.theorem3_literal_transposed_disproof`: witnesses and disproofs for
  the transposed exponents in Theorem 3(ii).
* `Papers.arxiv_2105_01569.theorem3_c_zero_unrepaired_disproof`: disproof of the coupled
  Theorem 3 statement without $C = 0 \to D = 0$.
* `Papers.arxiv_2105_01569.classification_nonvacuous`: unconditional non-degenerate witness for
  `classification_of_solutions`.

## Source correspondence

* `main.tex` (`arXiv:2105.01569v2`):
  * Eq. (24) (lines 342–349) & Section 2 (lines 240–351):
    `classification_of_sortedFourTerm`.
  * Theorem 3 (lines 353–394): `classification_of_solutions`,
    `theorem3_literal_transposed_disproof`, `theorem3_c_zero_unrepaired_disproof`.

## Formalization notes

* All nine printed numerical bounds of Theorem 3 (lines 369–392) hold verbatim.
* In Theorem 3(ii) (lines 374–381), $(n_1, n_2, n_3, n_4) = (n_3 + j, n_3 + i, n_3, 0)$ requires
  $\alpha_r$ to be a root of $A_1 T^j + A_2 T^i + A_3 = 0$ (not the transposed polynomial
  $A_1 T^i + A_2 T^j + A_3 = 0$). Formalized in `theorem3_transposed_exponent_counterexample`,
  `theorem3_transposed_exponent_sorted_counterexample`, `theorem3_transposed_exponent_disproof`,
  `theorem3_literal_transposed_disproof`, and `classification_of_solutions`; see
  `README.md` (`## Formalization Notes`).
* Without the non-degeneracy hypothesis $C = 0 \to D = 0$, the coupled Theorem 3 statement fails
  even assuming $r \le 14 X$ (`theorem3_c_zero_unrepaired_disproof`); see
  `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2105_01569

open LehmerSequence

section Theorem3Classification

private lemma pow_sporadic_two_mul_log_bounds {r X₀ X : ℤ} {k₁ k₂ k₃ k₄ : ℕ} (hr : 1 ≤ r)
    (hX0_pos : (0 : ℝ) < (X₀ : ℝ)) (hX0_le : (X₀ : ℝ) ≤ 2 * (X : ℝ))
    (h4 : lucasCharRootPos r ^ k₄ ≤ 4 * (X₀ : ℝ))
    (h3 : lucasCharRootPos r ^ k₃ ≤ 50 * (X₀ : ℝ) ^ 3)
    (h2 : lucasCharRootPos r ^ k₂ ≤ 1000 * (X₀ : ℝ) ^ 5)
    (h1 : lucasCharRootPos r ^ k₁ ≤ 10000 * (X₀ : ℝ) ^ 6) :
    (k₄ : ℝ) ≤ Real.log (8 * (X : ℝ)) / Real.log Real.goldenRatio ∧
      (k₃ : ℝ) ≤ Real.log (400 * (X : ℝ) ^ 3) / Real.log Real.goldenRatio ∧
      (k₂ : ℝ) ≤ Real.log (32000 * (X : ℝ) ^ 5) / Real.log Real.goldenRatio ∧
      (k₁ : ℝ) ≤ Real.log (640000 * (X : ℝ) ^ 6) / Real.log Real.goldenRatio := by
  have h4' : lucasCharRootPos r ^ k₄ ≤ 8 * (X : ℝ) := h4.trans (by linarith)
  have h3' : lucasCharRootPos r ^ k₃ ≤ 400 * (X : ℝ) ^ 3 := h3.trans (by
    have := pow_le_pow_left₀ hX0_pos.le hX0_le 3; linarith)
  have h2' : lucasCharRootPos r ^ k₂ ≤ 32000 * (X : ℝ) ^ 5 := h2.trans (by
    have := pow_le_pow_left₀ hX0_pos.le hX0_le 5; linarith)
  have h1' : lucasCharRootPos r ^ k₁ ≤ 640000 * (X : ℝ) ^ 6 := h1.trans (by
    have := pow_le_pow_left₀ hX0_pos.le hX0_le 6; linarith)
  exact ⟨le_log_div_log_goldenRatio_of_pow_le hr h4',
    le_log_div_log_goldenRatio_of_pow_le hr h3',
    le_log_div_log_goldenRatio_of_pow_le hr h2',
    le_log_div_log_goldenRatio_of_pow_le hr h1'⟩

private lemma pow_family1_log_bounds {r X₀ M : ℤ} {i j : ℕ} (hr : 1 ≤ r)
    (hX0_pos : (0 : ℝ) < (X₀ : ℝ)) (hM_pos : (0 : ℝ) < (M : ℝ))
    (hX0_le : (X₀ : ℝ) ≤ 2 * (M : ℝ))
    (hi : lucasCharRootPos r ^ i ≤ (28 / 3 : ℝ) * (X₀ : ℝ) ^ 2)
    (hj : lucasCharRootPos r ^ j ≤ (644 / 15 : ℝ) * (X₀ : ℝ) ^ 3) :
    (i : ℝ) ≤ 2 * (Real.log (8 * (M : ℝ)) / Real.log Real.goldenRatio) ∧
      (j : ℝ) ≤ Real.log (500 * (M : ℝ) ^ 3) / Real.log Real.goldenRatio := by
  have hi_pow : lucasCharRootPos r ^ i ≤ (8 * (M : ℝ)) ^ 2 := by
    have h2 : (X₀ : ℝ) ^ 2 ≤ 4 * (M : ℝ) ^ 2 :=
      (pow_le_pow_left₀ hX0_pos.le hX0_le 2).trans_eq (by ring)
    have hM2 : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg (M : ℝ)
    calc lucasCharRootPos r ^ i ≤ (28 / 3 : ℝ) * (X₀ : ℝ) ^ 2 := hi
      _ ≤ (28 / 3 : ℝ) * (4 * (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 64 * (M : ℝ) ^ 2 := by linarith
      _ = (8 * (M : ℝ)) ^ 2 := by ring
  have hi_log : (i : ℝ) ≤ 2 * (Real.log (8 * (M : ℝ)) / Real.log Real.goldenRatio) := by
    have h := le_log_div_log_goldenRatio_of_pow_le hr hi_pow
    rw [show (8 * (M : ℝ)) ^ 2 = (8 * (M : ℝ)) ^ (2 : ℕ) by ring, Real.log_pow] at h
    push_cast at h
    simpa only [mul_div_assoc] using h
  have hj_pow : lucasCharRootPos r ^ j ≤ 500 * (M : ℝ) ^ 3 := by
    have h3 : (X₀ : ℝ) ^ 3 ≤ 8 * (M : ℝ) ^ 3 :=
      (pow_le_pow_left₀ hX0_pos.le hX0_le 3).trans_eq (by ring)
    have hM3 : 0 ≤ (M : ℝ) ^ 3 := pow_nonneg hM_pos.le 3
    calc lucasCharRootPos r ^ j ≤ (644 / 15 : ℝ) * (X₀ : ℝ) ^ 3 := hj
      _ ≤ (644 / 15 : ℝ) * (8 * (M : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ ≤ 500 * (M : ℝ) ^ 3 := by linarith
  exact ⟨hi_log, le_log_div_log_goldenRatio_of_pow_le hr hj_pow⟩

private lemma pow_family2_log_bounds {r X₀ M : ℤ} {i j k : ℕ} (hr : 1 ≤ r) (hM1 : 1 ≤ M)
    (hX0_pos : (0 : ℝ) < (X₀ : ℝ)) (hM_pos : (0 : ℝ) < (M : ℝ))
    (hX0_le : (X₀ : ℝ) ≤ 2 * (M : ℝ))
    (hi : lucasCharRootPos r ^ i ≤ 3 * (X₀ : ℝ))
    (hj : lucasCharRootPos r ^ j ≤ 28 * (X₀ : ℝ) ^ 3)
    (hk : lucasCharRootPos r ^ k ≤ (644 / 5 : ℝ) * (X₀ : ℝ) ^ 4) :
    (i : ℝ) ≤ Real.log (50 * (M : ℝ) ^ 2) / Real.log Real.goldenRatio ∧
      (j : ℝ) ≤ Real.log (1600 * (M : ℝ) ^ 3) / Real.log Real.goldenRatio ∧
      (k : ℝ) ≤ Real.log (25000 * (M : ℝ) ^ 4) / Real.log Real.goldenRatio := by
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hi_pow : lucasCharRootPos r ^ i ≤ 50 * (M : ℝ) ^ 2 := by
    have hM12 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    calc lucasCharRootPos r ^ i ≤ 3 * (X₀ : ℝ) := hi
      _ ≤ 3 * (2 * (M : ℝ)) := by linarith
      _ ≤ 50 * (M : ℝ) ^ 2 := by linarith
  have hj_pow : lucasCharRootPos r ^ j ≤ 1600 * (M : ℝ) ^ 3 := by
    have h3 : (X₀ : ℝ) ^ 3 ≤ 8 * (M : ℝ) ^ 3 :=
      (pow_le_pow_left₀ hX0_pos.le hX0_le 3).trans_eq (by ring)
    have hM3 : 0 ≤ (M : ℝ) ^ 3 := pow_nonneg hM_pos.le 3
    calc lucasCharRootPos r ^ j ≤ 28 * (X₀ : ℝ) ^ 3 := hj
      _ ≤ 28 * (8 * (M : ℝ) ^ 3) := mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ ≤ 1600 * (M : ℝ) ^ 3 := by linarith
  have hk_pow : lucasCharRootPos r ^ k ≤ 25000 * (M : ℝ) ^ 4 := by
    have h4 : (X₀ : ℝ) ^ 4 ≤ 16 * (M : ℝ) ^ 4 :=
      (pow_le_pow_left₀ hX0_pos.le hX0_le 4).trans_eq (by ring)
    have hM4 : 0 ≤ (M : ℝ) ^ 4 := pow_nonneg hM_pos.le 4
    calc lucasCharRootPos r ^ k ≤ (644 / 5 : ℝ) * (X₀ : ℝ) ^ 4 := hk
      _ ≤ (644 / 5 : ℝ) * (16 * (M : ℝ) ^ 4) := mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ ≤ 25000 * (M : ℝ) ^ 4 := by linarith
  exact ⟨le_log_div_log_goldenRatio_of_pow_le hr hi_pow,
    le_log_div_log_goldenRatio_of_pow_le hr hj_pow,
    le_log_div_log_goldenRatio_of_pow_le hr hk_pow⟩

private lemma sortedFourTerm_pow_classification {r A₁ A₂ A₃ A₄ : ℤ} {k₁ k₂ k₃ k₄ : ℕ}
    (hr : 1 ≤ r) (hs : SortedFourTermLucasEq r A₁ A₂ A₃ A₄ k₁ k₂ k₃ k₄)
    (hA4_norm : A₄ = 0 → k₄ = 0) (hk43 : k₄ < k₃) (hk32 : k₃ < k₂) :
    let X₀ : ℤ := coeffMax A₁ A₂ A₃ A₄
    let α : ℝ := lucasCharRootPos r
    (α ^ k₄ ≤ 4 * (X₀ : ℝ) ∧ α ^ k₃ ≤ 50 * (X₀ : ℝ) ^ 3 ∧
      α ^ k₂ ≤ 1000 * (X₀ : ℝ) ^ 5 ∧ α ^ k₁ ≤ 10000 * (X₀ : ℝ) ^ 6) ∨
    (∃ i j : ℕ,
      1 ≤ i ∧ i < j ∧ k₁ = k₃ + j ∧ k₂ = k₃ + i ∧ k₄ = 0 ∧
      α ^ i ≤ (28 / 3 : ℝ) * (X₀ : ℝ) ^ 2 ∧
      α ^ j ≤ (644 / 15 : ℝ) * (X₀ : ℝ) ^ 3 ∧
      (A₁ : ℝ) * α ^ j + (A₂ : ℝ) * α ^ i + (A₃ : ℝ) = 0 ∧
      ∀ t : ℕ,
        A₁ * lucasSeqInt r (-1) (t + j) + A₂ * lucasSeqInt r (-1) (t + i) +
          A₃ * lucasSeqInt r (-1) t + A₄ * lucasSeqInt r (-1) 0 = 0) ∨
    (∃ i j k : ℕ,
      A₄ ≠ 0 ∧ 1 ≤ i ∧ i < j ∧ j < k ∧ k₁ = k₄ + k ∧ k₂ = k₄ + j ∧ k₃ = k₄ + i ∧
      α ^ i ≤ 3 * (X₀ : ℝ) ∧
      α ^ j ≤ 28 * (X₀ : ℝ) ^ 3 ∧
      α ^ k ≤ (644 / 5 : ℝ) * (X₀ : ℝ) ^ 4 ∧
      (A₁ : ℝ) * α ^ k + (A₂ : ℝ) * α ^ j + (A₃ : ℝ) * α ^ i + (A₄ : ℝ) = 0 ∧
      ∀ t : ℕ,
        A₁ * lucasSeqInt r (-1) (t + k) + A₂ * lucasSeqInt r (-1) (t + j) +
          A₃ * lucasSeqInt r (-1) (t + i) + A₄ * lucasSeqInt r (-1) t = 0) := by
  dsimp only
  have hk21 : k₂ < k₁ := hs.2.2.1
  have hA1_ne : A₁ ≠ 0 := hs.2.2.2.1
  set X₀ : ℤ := coeffMax A₁ A₂ A₃ A₄
  have hX0_ge1 : (1 : ℝ) ≤ (X₀ : ℝ) := by
    exact_mod_cast one_le_coeffMax_of_first_ne_zero A₂ A₃ A₄ hA1_ne
  have hX0_pos : (0 : ℝ) < (X₀ : ℝ) := by linarith
  set α : ℝ := lucasCharRootPos r
  have hα0 : 0 < α := lucasCharRootPos_pos r
  have hα1 : 1 < α := one_lt_lucasCharRootPos hr
  have hfamily1_of :
      ((A₁ : ℝ) * α ^ (k₁ - k₃) + (A₂ : ℝ) * α ^ (k₂ - k₃) + (A₃ : ℝ) = 0) →
      α ^ (k₂ - k₃) ≤ (28 / 3 : ℝ) * (X₀ : ℝ) ^ 2 →
      (∃ i j : ℕ,
        1 ≤ i ∧ i < j ∧ k₁ = k₃ + j ∧ k₂ = k₃ + i ∧ k₄ = 0 ∧
        α ^ i ≤ (28 / 3 : ℝ) * (X₀ : ℝ) ^ 2 ∧
        α ^ j ≤ (644 / 15 : ℝ) * (X₀ : ℝ) ^ 3 ∧
        (A₁ : ℝ) * α ^ j + (A₂ : ℝ) * α ^ i + (A₃ : ℝ) = 0 ∧
        ∀ t : ℕ,
          A₁ * lucasSeqInt r (-1) (t + j) + A₂ * lucasSeqInt r (-1) (t + i) +
            A₃ * lucasSeqInt r (-1) t + A₄ * lucasSeqInt r (-1) 0 = 0) := by
    intro hroot3 hgap2
    obtain ⟨_, hfam⟩ := threeTerm_parametric_solution A₄ hr hroot3
    have hk4_zero : k₄ = 0 := by
      by_cases hA4_0 : A₄ = 0
      · exact hA4_norm hA4_0
      · have hfam_k3 := hfam k₃
        rw [Nat.add_sub_cancel' (hk32.le.trans hk21.le), Nat.add_sub_cancel' hk32.le,
          lucasSeqInt_zero, mul_zero, add_zero] at hfam_k3
        have heq4 := hs.2.2.2.2.2.2
        have hUn4 : lucasSeqInt r (-1) k₄ = 0 :=
          (mul_eq_zero.mp (by linarith : A₄ * lucasSeqInt r (-1) k₄ = 0)).resolve_left hA4_0
        by_contra! hk4_pos
        exact (lucasSeqInt_neg_one_pos hr (by omega : 1 ≤ k₄)).ne' hUn4
    have hgap1 := sortedFourTerm_rpow_gap_lt_sharp hr hs
    have hj_lt : α ^ (k₁ - k₃) < (644 / 15 : ℝ) * (X₀ : ℝ) ^ 3 := by
      have hsplit : α ^ (k₁ - k₃) = α ^ (k₁ - k₂) * α ^ (k₂ - k₃) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]
      calc α ^ (k₁ - k₂) * α ^ (k₂ - k₃)
          < ((23 / 5 : ℝ) * (X₀ : ℝ)) * ((28 / 3 : ℝ) * (X₀ : ℝ) ^ 2) :=
            mul_lt_mul_of_nonneg_of_pos hgap1 hgap2 (pow_nonneg hα0.le _) (by positivity)
        _ = (644 / 15 : ℝ) * (X₀ : ℝ) ^ 3 := by ring
    set i := k₂ - k₃
    set j := k₁ - k₃
    exact ⟨i, j, by omega, by omega, by omega, by omega, hk4_zero, hgap2, hj_lt.le, hroot3, hfam⟩
  rcases step1_n2_or_gap_bound hr hs with ⟨hn2_lt, hn1_lt⟩ | hgap2
  · left
    change α ^ k₂ < 3 * (X₀ : ℝ) at hn2_lt
    change α ^ k₁ < 21 * (X₀ : ℝ) ^ 2 at hn1_lt
    have hn4_le : α ^ k₄ ≤ 4 * (X₀ : ℝ) :=
      (pow_le_pow_right₀ hα1.le (hk43.le.trans hk32.le)).trans (hn2_lt.le.trans (by linarith))
    have hn3_le : α ^ k₃ ≤ 50 * (X₀ : ℝ) ^ 3 := by
      have hX0_13 : (X₀ : ℝ) ≤ (X₀ : ℝ) ^ 3 := by
        calc (X₀ : ℝ) = (X₀ : ℝ) * 1 := by ring
          _ ≤ (X₀ : ℝ) * (X₀ : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hX0_ge1) hX0_pos.le
          _ = (X₀ : ℝ) ^ 3 := by ring
      calc α ^ k₃ ≤ α ^ k₂ := pow_le_pow_right₀ hα1.le hk32.le
        _ ≤ 3 * (X₀ : ℝ) := hn2_lt.le
        _ ≤ 50 * (X₀ : ℝ) ^ 3 := by linarith
    have hn2_le : α ^ k₂ ≤ 1000 * (X₀ : ℝ) ^ 5 := by
      have hX0_15 : (X₀ : ℝ) ≤ (X₀ : ℝ) ^ 5 := by
        calc (X₀ : ℝ) = (X₀ : ℝ) * 1 := by ring
          _ ≤ (X₀ : ℝ) * (X₀ : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hX0_ge1) hX0_pos.le
          _ = (X₀ : ℝ) ^ 5 := by ring
      calc α ^ k₂ ≤ 3 * (X₀ : ℝ) := hn2_lt.le
        _ ≤ 1000 * (X₀ : ℝ) ^ 5 := by linarith
    have hn1_le : α ^ k₁ ≤ 10000 * (X₀ : ℝ) ^ 6 := by
      have hX0_26 : (X₀ : ℝ) ^ 2 ≤ (X₀ : ℝ) ^ 6 := by
        calc (X₀ : ℝ) ^ 2 = (X₀ : ℝ) ^ 2 * 1 := by ring
          _ ≤ (X₀ : ℝ) ^ 2 * (X₀ : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hX0_ge1) (sq_nonneg _)
          _ = (X₀ : ℝ) ^ 6 := by ring
      have h2sq : 0 ≤ (X₀ : ℝ) ^ 2 := sq_nonneg _
      calc α ^ k₁ ≤ 21 * (X₀ : ℝ) ^ 2 := hn1_lt.le
        _ ≤ 10000 * (X₀ : ℝ) ^ 6 := by linarith
    exact ⟨hn4_le, hn3_le, hn2_le, hn1_le⟩
  · rcases step2_parametric_or_n3_or_gap_bound hr hs hA4_norm hgap2 with
        ⟨hroot3, _, _⟩ | ⟨hn3_le, hn2_le, hn1_lt⟩ | hgap3
    · right; left
      exact hfamily1_of hroot3 hgap2
    · left
      change α ^ k₃ ≤ 4 * (X₀ : ℝ) at hn3_le
      change α ^ k₂ ≤ (112 / 3 : ℝ) * (X₀ : ℝ) ^ 3 at hn2_le
      change α ^ k₁ < (2576 / 15 : ℝ) * (X₀ : ℝ) ^ 4 at hn1_lt
      have hn4_le : α ^ k₄ ≤ 4 * (X₀ : ℝ) :=
        (pow_le_pow_right₀ hα1.le hk43.le).trans hn3_le
      have hn3_le' : α ^ k₃ ≤ 50 * (X₀ : ℝ) ^ 3 := by
        have hX0_13 : (X₀ : ℝ) ≤ (X₀ : ℝ) ^ 3 := by
          calc (X₀ : ℝ) = (X₀ : ℝ) * 1 := by ring
            _ ≤ (X₀ : ℝ) * (X₀ : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hX0_ge1) hX0_pos.le
            _ = (X₀ : ℝ) ^ 3 := by ring
        calc α ^ k₃ ≤ 4 * (X₀ : ℝ) := hn3_le
          _ ≤ 50 * (X₀ : ℝ) ^ 3 := by linarith
      have hn2_le' : α ^ k₂ ≤ 1000 * (X₀ : ℝ) ^ 5 := by
        have hX0_35 : (X₀ : ℝ) ^ 3 ≤ (X₀ : ℝ) ^ 5 := by
          calc (X₀ : ℝ) ^ 3 = (X₀ : ℝ) ^ 3 * 1 := by ring
            _ ≤ (X₀ : ℝ) ^ 3 * (X₀ : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hX0_ge1) (pow_nonneg hX0_pos.le 3)
            _ = (X₀ : ℝ) ^ 5 := by ring
        have hX3 : 0 ≤ (X₀ : ℝ) ^ 3 := pow_nonneg hX0_pos.le 3
        calc α ^ k₂ ≤ (112 / 3 : ℝ) * (X₀ : ℝ) ^ 3 := hn2_le
          _ ≤ 1000 * (X₀ : ℝ) ^ 5 := by linarith
      have hn1_le' : α ^ k₁ ≤ 10000 * (X₀ : ℝ) ^ 6 := by
        have hX0_46 : (X₀ : ℝ) ^ 4 ≤ (X₀ : ℝ) ^ 6 := by
          calc (X₀ : ℝ) ^ 4 = (X₀ : ℝ) ^ 4 * 1 := by ring
            _ ≤ (X₀ : ℝ) ^ 4 * (X₀ : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hX0_ge1) (pow_nonneg hX0_pos.le 4)
            _ = (X₀ : ℝ) ^ 6 := by ring
        have hX4 : 0 ≤ (X₀ : ℝ) ^ 4 := pow_nonneg hX0_pos.le 4
        calc α ^ k₁ ≤ (2576 / 15 : ℝ) * (X₀ : ℝ) ^ 4 := hn1_lt.le
          _ ≤ 10000 * (X₀ : ℝ) ^ 6 := by linarith
      exact ⟨hn4_le, hn3_le', hn2_le', hn1_le'⟩
    · by_cases h6 : (A₁ : ℝ) * α ^ (k₁ - k₃) + (A₂ : ℝ) * α ^ (k₂ - k₃) + (A₃ : ℝ) = 0
      · right; left
        exact hfamily1_of h6 hgap2
      · rcases step3_parametric_or_sporadic_bound hr hs h6 hgap2 hgap3 with
            ⟨hA4_ne, hroot4, hi_le, hj_le, hk_lt⟩ | ⟨hn4_le, hn3_le, hn2_le, hn1_lt⟩
        · right; right
          set i := k₃ - k₄
          set j := k₂ - k₄
          set k := k₁ - k₄
          obtain ⟨_, hfam⟩ := fourTerm_parametric_solution hr hroot4
          exact ⟨i, j, k, hA4_ne, by omega, by omega, by omega, by omega, by omega, by omega,
            hi_le, hj_le, hk_lt.le, hroot4, hfam⟩
        · left
          exact ⟨hn4_le, hn3_le, hn2_le, hn1_lt.le⟩

/-- Direct classification for a normalized sorted four-term Lucas equation
$A_1 U_{k_1}(r) + A_2 U_{k_2}(r) + A_3 U_{k_3}(r) + A_4 U_{k_4}(r) = 0$ with
$r \ge 1$, $A_4 = 0 \to k_4 = 0$, $k_4 < k_3 < k_2 < k_1$, and height
$X_0 = \mathrm{coeffMax}(A_1, A_2, A_3, A_4)$: every solution is either sporadic (satisfying Eq.
(24) in $X_0$) or belongs to one of the two fixed-coefficient infinite parametric
families. -/
theorem classification_of_sortedFourTerm {r A₁ A₂ A₃ A₄ : ℤ} {k₁ k₂ k₃ k₄ : ℕ} (hr : 1 ≤ r)
    (hs : SortedFourTermLucasEq r A₁ A₂ A₃ A₄ k₁ k₂ k₃ k₄)
    (hA4_norm : A₄ = 0 → k₄ = 0) (hk43 : k₄ < k₃) (hk32 : k₃ < k₂) :
    let X₀ : ℤ := coeffMax A₁ A₂ A₃ A₄
    ((k₄ : ℝ) ≤ Real.log (4 * (X₀ : ℝ)) / Real.log Real.goldenRatio ∧
      (k₃ : ℝ) ≤ Real.log (50 * (X₀ : ℝ) ^ 3) / Real.log Real.goldenRatio ∧
      (k₂ : ℝ) ≤ Real.log (1000 * (X₀ : ℝ) ^ 5) / Real.log Real.goldenRatio ∧
      (k₁ : ℝ) ≤ Real.log (10000 * (X₀ : ℝ) ^ 6) / Real.log Real.goldenRatio) ∨
    (∃ i j : ℕ,
      1 ≤ i ∧ i < j ∧
      k₁ = k₃ + j ∧ k₂ = k₃ + i ∧ k₄ = 0 ∧
      (i : ℝ) ≤ 2 * (Real.log (8 * (X₀ : ℝ)) / Real.log Real.goldenRatio) ∧
      (j : ℝ) ≤ Real.log (500 * (X₀ : ℝ) ^ 3) / Real.log Real.goldenRatio ∧
      (A₁ : ℝ) * lucasCharRootPos r ^ j + (A₂ : ℝ) * lucasCharRootPos r ^ i + (A₃ : ℝ) = 0 ∧
      ∀ t : ℕ,
        A₁ * lucasSeqInt r (-1) (t + j) + A₂ * lucasSeqInt r (-1) (t + i) +
          A₃ * lucasSeqInt r (-1) t + A₄ * lucasSeqInt r (-1) 0 = 0) ∨
    (∃ i j k : ℕ,
      A₄ ≠ 0 ∧ 1 ≤ i ∧ i < j ∧ j < k ∧
      k₁ = k₄ + k ∧ k₂ = k₄ + j ∧ k₃ = k₄ + i ∧
      (i : ℝ) ≤ Real.log (50 * (X₀ : ℝ) ^ 2) / Real.log Real.goldenRatio ∧
      (j : ℝ) ≤ Real.log (1600 * (X₀ : ℝ) ^ 3) / Real.log Real.goldenRatio ∧
      (k : ℝ) ≤ Real.log (25000 * (X₀ : ℝ) ^ 4) / Real.log Real.goldenRatio ∧
      (A₁ : ℝ) * lucasCharRootPos r ^ k + (A₂ : ℝ) * lucasCharRootPos r ^ j +
        (A₃ : ℝ) * lucasCharRootPos r ^ i + (A₄ : ℝ) = 0 ∧
      ∀ t : ℕ,
        A₁ * lucasSeqInt r (-1) (t + k) + A₂ * lucasSeqInt r (-1) (t + j) +
          A₃ * lucasSeqInt r (-1) (t + i) + A₄ * lucasSeqInt r (-1) t = 0) := by
  dsimp only
  set X₀ : ℤ := coeffMax A₁ A₂ A₃ A₄
  have hX0_1 : 1 ≤ X₀ := one_le_coeffMax_of_first_ne_zero A₂ A₃ A₄ hs.2.2.2.1
  have hX0_pos : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast (by omega : 0 < X₀)
  have hX0_le : (X₀ : ℝ) ≤ 2 * (X₀ : ℝ) := by linarith
  rcases sortedFourTerm_pow_classification hr hs hA4_norm hk43 hk32 with
      ⟨h4, h3, h2, h1⟩ |
      ⟨i, j, hi1, hij, hk1_eq, hk2_eq, hk4_eq, hi_pow, hj_pow, hroot3, hfam⟩ |
      ⟨i, j, k, hA4_ne, hi1, hij, hjk, hk1_eq, hk2_eq, hk3_eq, hi_pow, hj_pow, hk_pow,
        hroot4, hfam⟩
  · left
    exact ⟨le_log_div_log_goldenRatio_of_pow_le hr h4,
      le_log_div_log_goldenRatio_of_pow_le hr h3,
      le_log_div_log_goldenRatio_of_pow_le hr h2,
      le_log_div_log_goldenRatio_of_pow_le hr h1⟩
  · right; left
    obtain ⟨hi_log, hj_log⟩ := pow_family1_log_bounds hr hX0_pos hX0_pos hX0_le hi_pow hj_pow
    exact ⟨i, j, hi1, hij, hk1_eq, hk2_eq, hk4_eq, hi_log, hj_log, hroot3, hfam⟩
  · right; right
    obtain ⟨hi_log, hj_log, hk_log⟩ :=
      pow_family2_log_bounds hr hX0_1 hX0_pos hX0_pos hX0_le hi_pow hj_pow hk_pow
    exact ⟨i, j, k, hA4_ne, hi1, hij, hjk, hk1_eq, hk2_eq, hk3_eq,
      hi_log, hj_log, hk_log, hroot4, hfam⟩

/-- **Theorem 3** (Ddamulira, Luca, Tichy, `arXiv:2105.01569v2`, with
repaired polynomial order $A_1 T^j + A_2 T^i + A_3 = 0$, all nine exact printed numerical bounds,
and signed universal linear-combination coupling witnesses): every solution of Eq. (7)
(`LucasPillaiEquation r A B C D n m n₁ m₁`) with $r \ge 1$, $A \ne 0$, $B \ne 0$, and
$C = 0 \to D = 0$ reduces to a normalized non-degenerate equation
$A_1 U_{k_1}(r) + A_2 U_{k_2}(r) + A_3 U_{k_3}(r) + A_4 U_{k_4}(r) = 0$ with $A_1, A_2 \ne 0$,
$k_1 > k_2 \ge k_3 \ge k_4 \ge 0$, $k_1 = \max\{n, n_1^{\mathrm{act}}\}$,
$\mathrm{coeffMax}(A_1, A_2, A_3, A_4) \le 2 X$, every active input index bounded by $k_1$ (and
covered by $\{k_1, k_2, k_3, k_4\}$ in the four-term normal form), and a sign $\varepsilon \in \{\pm
1\}$
witnessing $\varepsilon (A s(n) + B s(m) - C s(n_1) - D s(m_1)) = \sum_{l=1}^4 A_l s(k_l)$ for
every $s : \mathbb{N} \to \mathbb{Z}$ with $s(0) = 0$, that is either:
1. **Sporadic**: $k_4 \le \frac{\log(8 X)}{\log \varphi}$,
   $k_3 \le \frac{\log(400 X^3)}{\log \varphi}$,
   $k_2 \le \frac{\log(32000 X^5)}{\log \varphi}$, and
   $k_1 \le \frac{\log(640000 X^6)}{\log \varphi}$; or
2. **Parametric (first family)**: $A_3 \ne 0$ and
   $(k_1, k_2, k_3, k_4) = (k_3 + j, k_3 + i, k_3, 0)$ with
   $1 \le i < j$, $i \le 2 \frac{\log(8 X)}{\log \varphi}$,
   $j \le \frac{\log(500 X^3)}{\log \varphi}$,
   $A_1 \alpha_r^j + A_2 \alpha_r^i + A_3 = 0$, and
   $A_1 U_{t + j}(r) + A_2 U_{t + i}(r) + A_3 U_t(r) + A_4 U_0(r) = 0$ for all
   $t \in \mathbb{N}$; or
3. **Parametric (second family)**: $A_3 \ne 0$, $A_4 \ne 0$, and
   $(k_1, k_2, k_3, k_4) = (k_4 + k, k_4 + j, k_4 + i, k_4)$ with
   $1 \le i < j < k$, $i \le \frac{\log(50 X^2)}{\log \varphi}$,
   $j \le \frac{\log(1600 X^3)}{\log \varphi}$,
   $k \le \frac{\log(25000 X^4)}{\log \varphi}$,
   $A_1 \alpha_r^k + A_2 \alpha_r^j + A_3 \alpha_r^i + A_4 = 0$, and
   $A_1 U_{t + k}(r) + A_2 U_{t + j}(r) + A_3 U_{t + i}(r) + A_4 U_t(r) = 0$ for all
   $t \in \mathbb{N}$. -/
theorem classification_of_solutions {r A B C D : ℤ} {n m n₁ m₁ : ℕ} (hr : 1 ≤ r)
    (hA : A ≠ 0) (hB : B ≠ 0) (hCD : C = 0 → D = 0)
    (heq : LucasPillaiEquation r A B C D n m n₁ m₁) :
    let X : ℤ := coeffMax A B C D
    (∃ A₁ A₂ A₃ A₄ : ℤ, ∃ k₁ k₂ k₃ k₄ : ℕ,
      A₁ ≠ 0 ∧ A₂ ≠ 0 ∧
      k₄ ≤ k₃ ∧ k₃ ≤ k₂ ∧ k₂ < k₁ ∧
      k₁ = max n (if C = 0 then 0 else n₁) ∧
      n ≤ k₁ ∧ m ≤ k₁ ∧
      (if C = 0 then 0 else n₁) ≤ k₁ ∧
      (if D = 0 then 0 else m₁) ≤ k₁ ∧
      coeffMax A₁ A₂ A₃ A₄ ≤ 2 * X ∧
      A₁ * lucasSeqInt r (-1) k₁ + A₂ * lucasSeqInt r (-1) k₂ +
        A₃ * lucasSeqInt r (-1) k₃ + A₄ * lucasSeqInt r (-1) k₄ = 0 ∧
      (k₄ : ℝ) ≤ Real.log (8 * (X : ℝ)) / Real.log Real.goldenRatio ∧
      (k₃ : ℝ) ≤ Real.log (400 * (X : ℝ) ^ 3) / Real.log Real.goldenRatio ∧
      (k₂ : ℝ) ≤ Real.log (32000 * (X : ℝ) ^ 5) / Real.log Real.goldenRatio ∧
      (k₁ : ℝ) ≤ Real.log (640000 * (X : ℝ) ^ 6) / Real.log Real.goldenRatio ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ s : ℕ → ℤ, s 0 = 0 →
          ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
            A₁ * s k₁ + A₂ * s k₂ + A₃ * s k₃ + A₄ * s k₄) ∨
    (∃ A₁ A₂ A₃ A₄ : ℤ, ∃ i j : ℕ,
      A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₃ ≠ 0 ∧
      1 ≤ i ∧ i < j ∧ coeffMax A₁ A₂ A₃ A₄ ≤ 2 * X ∧
      (∃ k₃ : ℕ,
        CoversActiveIndices C D n m n₁ m₁ (k₃ + j) (k₃ + i) k₃ 0 ∧
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          ∀ s : ℕ → ℤ, s 0 = 0 →
            ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
              A₁ * s (k₃ + j) + A₂ * s (k₃ + i) + A₃ * s k₃ + A₄ * s 0) ∧
      (i : ℝ) ≤ 2 * (Real.log (8 * (X : ℝ)) / Real.log Real.goldenRatio) ∧
      (j : ℝ) ≤ Real.log (500 * (X : ℝ) ^ 3) / Real.log Real.goldenRatio ∧
      (A₁ : ℝ) * lucasCharRootPos r ^ j + (A₂ : ℝ) * lucasCharRootPos r ^ i + (A₃ : ℝ) = 0 ∧
      ∀ t : ℕ,
        A₁ * lucasSeqInt r (-1) (t + j) + A₂ * lucasSeqInt r (-1) (t + i) +
          A₃ * lucasSeqInt r (-1) t + A₄ * lucasSeqInt r (-1) 0 = 0) ∨
    (∃ A₁ A₂ A₃ A₄ : ℤ, ∃ i j k : ℕ,
      A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₃ ≠ 0 ∧ A₄ ≠ 0 ∧
      1 ≤ i ∧ i < j ∧ j < k ∧ coeffMax A₁ A₂ A₃ A₄ ≤ 2 * X ∧
      (∃ k₄ : ℕ,
        CoversActiveIndices C D n m n₁ m₁ (k₄ + k) (k₄ + j) (k₄ + i) k₄ ∧
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          ∀ s : ℕ → ℤ, s 0 = 0 →
            ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
              A₁ * s (k₄ + k) + A₂ * s (k₄ + j) + A₃ * s (k₄ + i) + A₄ * s k₄) ∧
      (i : ℝ) ≤ Real.log (50 * (X : ℝ) ^ 2) / Real.log Real.goldenRatio ∧
      (j : ℝ) ≤ Real.log (1600 * (X : ℝ) ^ 3) / Real.log Real.goldenRatio ∧
      (k : ℝ) ≤ Real.log (25000 * (X : ℝ) ^ 4) / Real.log Real.goldenRatio ∧
      (A₁ : ℝ) * lucasCharRootPos r ^ k + (A₂ : ℝ) * lucasCharRootPos r ^ j +
        (A₃ : ℝ) * lucasCharRootPos r ^ i + (A₄ : ℝ) = 0 ∧
      ∀ t : ℕ,
        A₁ * lucasSeqInt r (-1) (t + k) + A₂ * lucasSeqInt r (-1) (t + j) +
          A₃ * lucasSeqInt r (-1) (t + i) + A₄ * lucasSeqInt r (-1) t = 0) := by
  dsimp only
  set X : ℤ := coeffMax A B C D
  have hX1 : 1 ≤ X := one_le_coeffMax_of_first_ne_zero B C D hA
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hlogφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos hφ1
  rcases exists_twoTerm_or_sortedFourTerm_of_lucasPillaiEquation hr hA hB hCD heq with
      ⟨A', B', n', m', hA', hB', hmn', hmax', hn'_eq, hn_le_n', hm_le_n', hn1_le_n',
        hm1_le_n', heq', ε, hε, hs_eq⟩ |
      ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hs', hcov, hmax', hA4', hk43, hk32, ε, hε, hs_eq⟩
  · -- Two-term homogeneous branch is contained in the sporadic regime (Eq. (8)).
    left
    obtain ⟨_, _, hn'_log⟩ := two_term_lucas_eq_bounds hr hA' hB' hmn' heq'
    set M : ℤ := max |A'| |B'|
    have hM1 : 1 ≤ M := le_trans (Int.one_le_abs hA') (le_max_left _ _)
    have hM_le : (M : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hmax'
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hφ6 : Real.goldenRatio ^ 6 < 20 := by
      have hsq := Real.goldenRatio_sq
      have hlt17 : Real.goldenRatio < 17 / 10 := by
        rw [Real.goldenRatio]
        have : Real.sqrt 5 < 24 / 10 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 24 / 10)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith
      have h3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
        calc Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
          _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [hsq]
          _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
          _ = 2 * Real.goldenRatio + 1 := by rw [hsq]; ring
      calc Real.goldenRatio ^ 6 = (Real.goldenRatio ^ 3) ^ 2 := by ring
        _ = (2 * Real.goldenRatio + 1) ^ 2 := by rw [h3]
        _ = 4 * Real.goldenRatio ^ 2 + 4 * Real.goldenRatio + 1 := by ring
        _ = 4 * (Real.goldenRatio + 1) + 4 * Real.goldenRatio + 1 := by rw [hsq]
        _ = 8 * Real.goldenRatio + 5 := by ring
        _ < 20 := by linarith [hlt17]
    have hn'_log' : (n' : ℝ) ≤ 6 + 2 * (Real.log (M : ℝ) / Real.log Real.goldenRatio) := by
      simpa [M] using hn'_log
    have hn'_bound : (n' : ℝ) ≤ Real.log (32000 * (X : ℝ) ^ 5) / Real.log Real.goldenRatio := by
      have hn'_log'' : (n' : ℝ) * Real.log Real.goldenRatio ≤
          6 * Real.log Real.goldenRatio + 2 * Real.log (M : ℝ) := by
        have h1 : (n' : ℝ) - 6 ≤ (2 * Real.log (M : ℝ)) / Real.log Real.goldenRatio := by
          linarith [show 2 * (Real.log (M : ℝ) / Real.log Real.goldenRatio) =
            (2 * Real.log (M : ℝ)) / Real.log Real.goldenRatio by ring]
        have h2 := (le_div_iff₀ hlogφ_pos).mp h1
        linarith
      rw [le_div_iff₀ hlogφ_pos]
      have hlogM : Real.log (M : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log hM_pos hM_le
      have h6_le : 6 * Real.log Real.goldenRatio ≤ Real.log 20 := by
        have hlog6 : Real.log (Real.goldenRatio ^ 6) = 6 * Real.log Real.goldenRatio := by
          rw [Real.log_pow]; norm_num
        rw [← hlog6]
        exact Real.log_le_log (pow_pos Real.goldenRatio_pos 6) hφ6.le
      have h2_le : 2 * Real.log (M : ℝ) ≤ Real.log ((2 * (X : ℝ)) ^ 2) := by
        rw [Real.log_pow]; push_cast; linarith
      have hsum : Real.log 20 + Real.log ((2 * (X : ℝ)) ^ 2) =
          Real.log (20 * (2 * (X : ℝ)) ^ 2) :=
        (Real.log_mul (by norm_num) (by positivity)).symm
      have hmono : Real.log (20 * (2 * (X : ℝ)) ^ 2) ≤ Real.log (32000 * (X : ℝ) ^ 5) := by
        refine Real.log_le_log (by positivity) ?_
        have hX2_le_X5 : (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 5 := by
          calc (X : ℝ) ^ 2 = (X : ℝ) ^ 2 * 1 := by ring
            _ ≤ (X : ℝ) ^ 2 * (X : ℝ) ^ 3 :=
                mul_le_mul_of_nonneg_left (one_le_pow₀ hX_ge1) (by positivity)
            _ = (X : ℝ) ^ 5 := by ring
        nlinarith [pow_nonneg hX_pos.le 2]
      linarith
    have h0_le_8X : ((0 : ℕ) : ℝ) ≤ Real.log (8 * (X : ℝ)) / Real.log Real.goldenRatio := by
      rw [Nat.cast_zero]
      exact div_nonneg (Real.log_nonneg (by linarith)) hlogφ_pos.le
    have h8_400 : Real.log (8 * (X : ℝ)) / Real.log Real.goldenRatio ≤
        Real.log (400 * (X : ℝ) ^ 3) / Real.log Real.goldenRatio := by
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlogφ_pos.le
      have hX_le_X3 : (X : ℝ) ≤ (X : ℝ) ^ 3 := by
        calc (X : ℝ) = (X : ℝ) * 1 := by ring
          _ ≤ (X : ℝ) * (X : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hX_ge1) (by positivity)
          _ = (X : ℝ) ^ 3 := by ring
      nlinarith
    have h32000_640000 : Real.log (32000 * (X : ℝ) ^ 5) / Real.log Real.goldenRatio ≤
        Real.log (640000 * (X : ℝ) ^ 6) / Real.log Real.goldenRatio := by
      refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hlogφ_pos.le
      have hX5_le_X6 : (X : ℝ) ^ 5 ≤ (X : ℝ) ^ 6 := by
        calc (X : ℝ) ^ 5 = (X : ℝ) ^ 5 * 1 := by ring
          _ ≤ (X : ℝ) ^ 5 * (X : ℝ) := mul_le_mul_of_nonneg_left hX_ge1 (by positivity)
          _ = (X : ℝ) ^ 6 := by ring
      nlinarith [pow_nonneg hX_pos.le 5]
    refine ⟨A', B', 0, 0, n', m', 0, 0, hA', hB', le_rfl, Nat.zero_le m', hmn',
      hn'_eq, hn_le_n', hm_le_n', hn1_le_n', hm1_le_n', ?_, ?_,
      h0_le_8X, h0_le_8X.trans h8_400,
      (by exact_mod_cast hmn'.le : (m' : ℝ) ≤ (n' : ℝ)).trans hn'_bound,
      hn'_bound.trans h32000_640000, ⟨ε, hε, fun s hs ↦ (hs_eq s hs).trans (by ring)⟩⟩
    · rw [coeffMax_def, abs_zero]
      exact max_le hmax' (max_le (by linarith) (by linarith))
    · simpa using heq'
  · -- Sorted four-term branch with `X₀ ≤ 2 * X` and `k₄ < k₃ < k₂ < k₁`.
    have hk21 : k₂ < k₁ := hs'.2.2.1
    have hA1_ne : A₁ ≠ 0 := hs'.2.2.2.1
    have hA2_ne : A₂ ≠ 0 := hs'.2.2.2.2.1
    have hA3_ne : A₃ ≠ 0 := hs'.2.2.2.2.2.1
    have hk1_eq : k₁ = max n (if C = 0 then 0 else n₁) := hcov.1
    have hn_le_k1 : n ≤ k₁ := by rcases hcov.2.1 with h | h | h | h <;> omega
    have hm_le_k1 : m ≤ k₁ := by rcases hcov.2.2.1 with h | h | h | h <;> omega
    have hn1_le_k1 : (if C = 0 then 0 else n₁) ≤ k₁ := by
      rcases hcov.2.2.2.1 with h | h | h | h <;> omega
    have hm1_le_k1 : (if D = 0 then 0 else m₁) ≤ k₁ := by
      rcases hcov.2.2.2.2 with h | h | h | h <;> omega
    set X₀ : ℤ := coeffMax A₁ A₂ A₃ A₄
    have hX0_ge1 : (1 : ℝ) ≤ (X₀ : ℝ) := by
      exact_mod_cast one_le_coeffMax_of_first_ne_zero A₂ A₃ A₄ hA1_ne
    have hX0_pos : (0 : ℝ) < (X₀ : ℝ) := by linarith
    have hX0_le : (X₀ : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hmax'
    rcases sortedFourTerm_pow_classification hr hs' hA4' hk43 hk32 with
        ⟨h4, h3, h2, h1⟩ |
        ⟨i, j, hi1, hij, hk1_sub, hk2_sub, hk4_zero, hi_pow, hj_pow, hroot3, hfam⟩ |
        ⟨i, j, k, hA4_ne, hi1, hij, hjk, hk1_sub, hk2_sub, hk3_sub, hi_pow, hj_pow, hk_pow,
          hroot4, hfam⟩
    · left
      obtain ⟨b4, b3, b2, b1⟩ := pow_sporadic_two_mul_log_bounds hr hX0_pos hX0_le h4 h3 h2 h1
      exact ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hA1_ne, hA2_ne, hk43.le, hk32.le, hk21,
        hk1_eq, hn_le_k1, hm_le_k1, hn1_le_k1, hm1_le_k1, hmax',
        hs'.2.2.2.2.2.2, b4, b3, b2, b1, ⟨ε, hε, hs_eq⟩⟩
    · right; left
      have hcov3 : CoversActiveIndices C D n m n₁ m₁ (k₃ + j) (k₃ + i) k₃ 0 := by
        simpa only [← hk1_sub, ← hk2_sub, ← hk4_zero] using hcov
      have hcouple3 :
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            ∀ s : ℕ → ℤ, s 0 = 0 →
              ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
                A₁ * s (k₃ + j) + A₂ * s (k₃ + i) + A₃ * s k₃ + A₄ * s 0 :=
        ⟨ε, hε, fun s hs ↦ by rw [← hk1_sub, ← hk2_sub, ← hk4_zero]; exact hs_eq s hs⟩
      obtain ⟨hi_log, hj_log⟩ := pow_family1_log_bounds hr hX0_pos hX_pos hX0_le hi_pow hj_pow
      exact ⟨A₁, A₂, A₃, A₄, i, j, hA1_ne, hA2_ne, hA3_ne, hi1, hij, hmax',
        ⟨k₃, hcov3, hcouple3⟩, hi_log, hj_log, hroot3, hfam⟩
    · right; right
      have hcov4 : CoversActiveIndices C D n m n₁ m₁ (k₄ + k) (k₄ + j) (k₄ + i) k₄ := by
        simpa only [← hk1_sub, ← hk2_sub, ← hk3_sub] using hcov
      have hcouple4 :
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            ∀ s : ℕ → ℤ, s 0 = 0 →
              ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
                A₁ * s (k₄ + k) + A₂ * s (k₄ + j) + A₃ * s (k₄ + i) + A₄ * s k₄ :=
        ⟨ε, hε, fun s hs ↦ by rw [← hk1_sub, ← hk2_sub, ← hk3_sub]; exact hs_eq s hs⟩
      obtain ⟨hi_log, hj_log, hk_log⟩ :=
        pow_family2_log_bounds hr hX1 hX0_pos hX_pos hX0_le hi_pow hj_pow hk_pow
      exact ⟨A₁, A₂, A₃, A₄, i, j, k, hA1_ne, hA2_ne, hA3_ne, hA4_ne, hi1, hij, hjk, hmax',
        ⟨k₄, hcov4, hcouple4⟩, hi_log, hj_log, hk_log, hroot4, hfam⟩

/-- **Theorem 3** (lines 374–381) transposed-exponent counterexample:
for $r = 1$ ($\alpha_1 = \varphi$), $(A_1, A_2, A_3, A_4) = (1, -1, -1, 0)$, and the Fibonacci
parametric family $(n_1, n_2, n_3, n_4) = (n_3 + 2, n_3 + 1, n_3, 0)$ (so $j = 2, i = 1$), the
equation $F_{n_3 + 2} - F_{n_3 + 1} - F_{n_3} + 0 \cdot F_0 = 0$ holds for every $n_3 \ge 0$ and
$A_1 \alpha_1^j + A_2 \alpha_1^i + A_3 = 0$, whereas the transposed polynomial printed in
Theorem 3(ii) evaluates to $A_1 \alpha_1^i + A_2 \alpha_1^j + A_3 = -2 \ne 0$. -/
theorem theorem3_transposed_exponent_counterexample :
    (∀ n₃ : ℕ,
      (1 : ℤ) * lucasSeqInt 1 (-1) (n₃ + 2) + (-1 : ℤ) * lucasSeqInt 1 (-1) (n₃ + 1) +
        (-1 : ℤ) * lucasSeqInt 1 (-1) n₃ + (0 : ℤ) * lucasSeqInt 1 (-1) 0 = 0) ∧
    ((1 : ℝ) * lucasCharRootPos 1 ^ 2 + (-1 : ℝ) * lucasCharRootPos 1 ^ 1 + (-1 : ℝ) = 0) ∧
    ((1 : ℝ) * lucasCharRootPos 1 ^ 1 + (-1 : ℝ) * lucasCharRootPos 1 ^ 2 + (-1 : ℝ) ≠ 0) := by
  refine ⟨fun n₃ ↦ ?_, ?_, ?_⟩
  · rw [lucasSeqInt_neg_one_add_two]
    ring
  · rw [lucasCharRootPos_one, pow_one, Real.goldenRatio_sq]
    ring
  · rw [lucasCharRootPos_one, pow_one, Real.goldenRatio_sq]
    norm_num

/-- **Theorem 3** (lines 374–381) sorted four-term transposed-exponent counterexample:
at $r = 1$ and $n_3 = 28$, $(A_1, A_2, A_3, A_4) = (1, -1, -1, 0)$ and
$(k_1, k_2, k_3, k_4) = (30, 29, 28, 0)$ give a valid solution of both `SortedFourTermLucasEq` and
`LucasPillaiEquation` with $X = 1$ that lies outside both the sporadic regime
($30 > \log(640000) / \log \varphi$) and the second parametric family
($28 > \log(50) / \log \varphi$), while satisfying
$\varphi^2 - \varphi - 1 = 0$ and $\varphi^1 - \varphi^2 - 1 \ne 0$. -/
theorem theorem3_transposed_exponent_sorted_counterexample :
    SortedFourTermLucasEq 1 1 (-1) (-1) 0 30 29 28 0 ∧
    LucasPillaiEquation 1 1 (-1) 1 0 30 29 28 0 ∧
    ¬ ((30 : ℝ) ≤ Real.log (640000 * (1 : ℝ) ^ 6) / Real.log Real.goldenRatio) ∧
    ¬ ((28 : ℝ) ≤ Real.log (50 * (1 : ℝ) ^ 2) / Real.log Real.goldenRatio) ∧
    ((1 : ℝ) * lucasCharRootPos 1 ^ 2 + (-1 : ℝ) * lucasCharRootPos 1 ^ 1 + (-1 : ℝ) = 0) ∧
    ((1 : ℝ) * lucasCharRootPos 1 ^ 1 + (-1 : ℝ) * lucasCharRootPos 1 ^ 2 + (-1 : ℝ) ≠ 0) := by
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hφ : (1618 / 1000 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]
    have hsqrt : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hpow_fib : ∀ m : ℕ, 1 ≤ m →
      Real.goldenRatio ^ m = (Nat.fib m : ℝ) * Real.goldenRatio + (Nat.fib (m - 1) : ℝ) := by
    intro m hm
    simpa [lucasCharRootPos_one, lucasSeqInt_one_neg_one] using lucasCharRootPos_pow_eq 1 hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [lucasSeqInt_neg_one_add_two]
    ring
  · refine ⟨by omega, by omega, ?_, ?_⟩
    · have hU29 : 0 < lucasSeqInt 1 (-1) 29 := lucasSeqInt_neg_one_pos (by omega) (by omega)
      rw [lucasSeqInt_neg_one_add_two]
      linarith
    · rw [lucasSeqInt_neg_one_add_two]
      ring
  · intro hle
    have h30 := hpow_fib 30 (by omega)
    have hf30 : Nat.fib 30 = 832040 := by decide
    have hf29 : Nat.fib 29 = 514229 := by decide
    rw [hf30, hf29] at h30
    have hgt : (640000 * (1 : ℝ) ^ 6) < Real.goldenRatio ^ 30 := by
      norm_num at h30 ⊢
      linarith
    have hlog_lt : Real.log (640000 * (1 : ℝ) ^ 6) < Real.log (Real.goldenRatio ^ 30) :=
      Real.log_lt_log (by positivity) hgt
    rw [Real.log_pow] at hlog_lt
    have hmul : (30 : ℝ) * Real.log Real.goldenRatio ≤ Real.log (640000 * (1 : ℝ) ^ 6) :=
      (le_div_iff₀ hlogφ).mp hle
    norm_num only [one_pow, mul_one] at hmul hlog_lt
    linarith
  · intro hle
    have h28 := hpow_fib 28 (by omega)
    have hf28 : Nat.fib 28 = 317811 := by decide
    have hf27 : Nat.fib 27 = 196418 := by decide
    rw [hf28, hf27] at h28
    have hgt : (50 * (1 : ℝ) ^ 2) < Real.goldenRatio ^ 28 := by
      norm_num at h28 ⊢
      linarith
    have hlog_lt : Real.log (50 * (1 : ℝ) ^ 2) < Real.log (Real.goldenRatio ^ 28) :=
      Real.log_lt_log (by positivity) hgt
    rw [Real.log_pow] at hlog_lt
    have hmul : (28 : ℝ) * Real.log Real.goldenRatio ≤ Real.log (50 * (1 : ℝ) ^ 2) :=
      (le_div_iff₀ hlogφ).mp hle
    norm_num only [one_pow, mul_one] at hmul hlog_lt
    linarith
  · rw [lucasCharRootPos_one, pow_one, Real.goldenRatio_sq]
    ring
  · rw [lucasCharRootPos_one, pow_one, Real.goldenRatio_sq]
    norm_num

/-- Literal disproof of the printed transposed-exponent polynomial condition
$A_1 \alpha_r^i + A_2 \alpha_r^j + A_3 = 0$ in Theorem 3(ii) (`arXiv:2105.01569v2`,
lines 374–381). -/
theorem theorem3_transposed_exponent_disproof :
    ¬ ∀ (r A₁ A₂ A₃ A₄ : ℤ) (i j : ℕ),
      1 ≤ r → A₁ ≠ 0 → A₂ ≠ 0 → A₃ ≠ 0 → 1 ≤ i → i < j →
      (∀ t : ℕ,
        A₁ * lucasSeqInt r (-1) (t + j) + A₂ * lucasSeqInt r (-1) (t + i) +
          A₃ * lucasSeqInt r (-1) t + A₄ * lucasSeqInt r (-1) 0 = 0) →
      (A₁ : ℝ) * lucasCharRootPos r ^ i + (A₂ : ℝ) * lucasCharRootPos r ^ j +
        (A₃ : ℝ) = 0 := by
  intro h
  obtain ⟨hfam, _, hne⟩ := theorem3_transposed_exponent_counterexample
  have h0 := h 1 1 (-1) (-1) 0 1 2 le_rfl one_ne_zero (by decide) (by decide)
    le_rfl (by omega) hfam
  simp only [Int.cast_one, Int.cast_neg] at h0
  exact hne h0

/-- Sporadic branch of Theorem 3 (`classification_of_solutions`) with signed universal
linear-combination coupling witness. -/
abbrev Theorem3SporadicBranch (r A B C D : ℤ) (n m n₁ m₁ : ℕ) : Prop :=
  let X : ℤ := coeffMax A B C D
  ∃ A₁ A₂ A₃ A₄ : ℤ, ∃ k₁ k₂ k₃ k₄ : ℕ,
    A₁ ≠ 0 ∧ A₂ ≠ 0 ∧
    k₄ ≤ k₃ ∧ k₃ ≤ k₂ ∧ k₂ < k₁ ∧
    k₁ = max n (if C = 0 then 0 else n₁) ∧
    n ≤ k₁ ∧ m ≤ k₁ ∧
    (if C = 0 then 0 else n₁) ≤ k₁ ∧
    (if D = 0 then 0 else m₁) ≤ k₁ ∧
    coeffMax A₁ A₂ A₃ A₄ ≤ 2 * X ∧
    A₁ * lucasSeqInt r (-1) k₁ + A₂ * lucasSeqInt r (-1) k₂ +
      A₃ * lucasSeqInt r (-1) k₃ + A₄ * lucasSeqInt r (-1) k₄ = 0 ∧
    (k₄ : ℝ) ≤ Real.log (8 * (X : ℝ)) / Real.log Real.goldenRatio ∧
    (k₃ : ℝ) ≤ Real.log (400 * (X : ℝ) ^ 3) / Real.log Real.goldenRatio ∧
    (k₂ : ℝ) ≤ Real.log (32000 * (X : ℝ) ^ 5) / Real.log Real.goldenRatio ∧
    (k₁ : ℝ) ≤ Real.log (640000 * (X : ℝ) ^ 6) / Real.log Real.goldenRatio ∧
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∀ s : ℕ → ℤ, s 0 = 0 →
        ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
          A₁ * s k₁ + A₂ * s k₂ + A₃ * s k₃ + A₄ * s k₄

/-- First parametric family branch of Theorem 3 (`classification_of_solutions`) with signed
universal linear-combination coupling witness. -/
abbrev Theorem3FirstFamilyBranch (r A B C D : ℤ) (n m n₁ m₁ : ℕ) : Prop :=
  let X : ℤ := coeffMax A B C D
  ∃ A₁ A₂ A₃ A₄ : ℤ, ∃ i j : ℕ,
    A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₃ ≠ 0 ∧
    1 ≤ i ∧ i < j ∧ coeffMax A₁ A₂ A₃ A₄ ≤ 2 * X ∧
    (∃ k₃ : ℕ,
      CoversActiveIndices C D n m n₁ m₁ (k₃ + j) (k₃ + i) k₃ 0 ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ s : ℕ → ℤ, s 0 = 0 →
          ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
            A₁ * s (k₃ + j) + A₂ * s (k₃ + i) + A₃ * s k₃ + A₄ * s 0) ∧
    (i : ℝ) ≤ 2 * (Real.log (8 * (X : ℝ)) / Real.log Real.goldenRatio) ∧
    (j : ℝ) ≤ Real.log (500 * (X : ℝ) ^ 3) / Real.log Real.goldenRatio ∧
    (A₁ : ℝ) * lucasCharRootPos r ^ j + (A₂ : ℝ) * lucasCharRootPos r ^ i + (A₃ : ℝ) = 0 ∧
    ∀ t : ℕ,
      A₁ * lucasSeqInt r (-1) (t + j) + A₂ * lucasSeqInt r (-1) (t + i) +
        A₃ * lucasSeqInt r (-1) t + A₄ * lucasSeqInt r (-1) 0 = 0

/-- Second parametric family branch of Theorem 3 (`classification_of_solutions`) with signed
universal linear-combination coupling witness. -/
abbrev Theorem3SecondFamilyBranch (r A B C D : ℤ) (n m n₁ m₁ : ℕ) : Prop :=
  let X : ℤ := coeffMax A B C D
  ∃ A₁ A₂ A₃ A₄ : ℤ, ∃ i j k : ℕ,
    A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₃ ≠ 0 ∧ A₄ ≠ 0 ∧
    1 ≤ i ∧ i < j ∧ j < k ∧ coeffMax A₁ A₂ A₃ A₄ ≤ 2 * X ∧
    (∃ k₄ : ℕ,
      CoversActiveIndices C D n m n₁ m₁ (k₄ + k) (k₄ + j) (k₄ + i) k₄ ∧
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ s : ℕ → ℤ, s 0 = 0 →
          ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
            A₁ * s (k₄ + k) + A₂ * s (k₄ + j) + A₃ * s (k₄ + i) + A₄ * s k₄) ∧
    (i : ℝ) ≤ Real.log (50 * (X : ℝ) ^ 2) / Real.log Real.goldenRatio ∧
    (j : ℝ) ≤ Real.log (1600 * (X : ℝ) ^ 3) / Real.log Real.goldenRatio ∧
    (k : ℝ) ≤ Real.log (25000 * (X : ℝ) ^ 4) / Real.log Real.goldenRatio ∧
    (A₁ : ℝ) * lucasCharRootPos r ^ k + (A₂ : ℝ) * lucasCharRootPos r ^ j +
      (A₃ : ℝ) * lucasCharRootPos r ^ i + (A₄ : ℝ) = 0 ∧
    ∀ t : ℕ,
      A₁ * lucasSeqInt r (-1) (t + k) + A₂ * lucasSeqInt r (-1) (t + j) +
        A₃ * lucasSeqInt r (-1) (t + i) + A₄ * lucasSeqInt r (-1) t = 0

/-- Full disproof of the literal printed Theorem 3 (`arXiv:2105.01569v2`,
lines 353–394) when branch (ii) uses the printed transposed polynomial
$A_1 \alpha_r^i + A_2 \alpha_r^j + A_3 = 0$, even assuming $C = 0 \to D = 0$ and
$r \le 14 X$: witnessed by `theorem3_transposed_exponent_sorted_counterexample` at
$(r, A, B, C, D) = (1, 1, -1, 1, 0)$ and $(n, m, n_1, m_1) = (30, 29, 28, 0)$. -/
theorem theorem3_literal_transposed_disproof :
    ¬ ∀ (r A B C D : ℤ) (n m n₁ m₁ : ℕ),
      1 ≤ r → A ≠ 0 → B ≠ 0 → (C = 0 → D = 0) → r ≤ 14 * coeffMax A B C D →
      LucasPillaiEquation r A B C D n m n₁ m₁ →
      let X : ℤ := coeffMax A B C D
      Theorem3SporadicBranch r A B C D n m n₁ m₁ ∨
      (∃ A₁ A₂ A₃ A₄ : ℤ, ∃ i j : ℕ,
        A₁ ≠ 0 ∧ A₂ ≠ 0 ∧ A₃ ≠ 0 ∧
        1 ≤ i ∧ i < j ∧ coeffMax A₁ A₂ A₃ A₄ ≤ 2 * X ∧
        (∃ k₃ : ℕ,
          CoversActiveIndices C D n m n₁ m₁ (k₃ + j) (k₃ + i) k₃ 0 ∧
          ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
            ∀ s : ℕ → ℤ, s 0 = 0 →
              ε * (A * s n + B * s m - C * s n₁ - D * s m₁) =
                A₁ * s (k₃ + j) + A₂ * s (k₃ + i) + A₃ * s k₃ + A₄ * s 0) ∧
        (i : ℝ) ≤ 2 * (Real.log (8 * (X : ℝ)) / Real.log Real.goldenRatio) ∧
        (j : ℝ) ≤ Real.log (500 * (X : ℝ) ^ 3) / Real.log Real.goldenRatio ∧
        (A₁ : ℝ) * lucasCharRootPos r ^ i + (A₂ : ℝ) * lucasCharRootPos r ^ j +
          (A₃ : ℝ) = 0 ∧
        ∀ t : ℕ,
          A₁ * lucasSeqInt r (-1) (t + j) + A₂ * lucasSeqInt r (-1) (t + i) +
            A₃ * lucasSeqInt r (-1) t + A₄ * lucasSeqInt r (-1) 0 = 0) ∨
      Theorem3SecondFamilyBranch r A B C D n m n₁ m₁ := by
  intro h
  obtain ⟨_, heq, hnot30, hnot28, _, htrans⟩ := theorem3_transposed_exponent_sorted_counterexample
  have hX : coeffMax 1 (-1) 1 0 = 1 := by simp [coeffMax_def]
  have hcls := h 1 1 (-1) 1 0 30 29 28 0 le_rfl one_ne_zero (by decide) (by omega)
    (by rw [hX]; omega) heq
  dsimp only [Theorem3SporadicBranch, Theorem3SecondFamilyBranch] at hcls
  rw [hX] at hcls
  rcases hcls with
      ⟨_, _, _, _, k₁, _, _, _, _, _, _, _, _, hk1_eq, _, _, _, _, _, _, _, _, _, hk1_b, _⟩ |
      ⟨A₁, A₂, A₃, A₄, i, j, _, _, _, hi1, hij, _, ⟨k₃, hcov, ε, hε, hs_eq⟩, _, _, hroot, _⟩ |
      ⟨_, _, _, _, i, j, k, _, _, _, _, hi1, hij, hjk, _, ⟨k₄, hcov, _⟩, hi_b, _⟩
  · have hk1 : k₁ = 30 := by simpa using hk1_eq
    subst hk1
    push_cast at hk1_b
    exact hnot30 hk1_b
  · rcases hcov with ⟨hk3j, _, hm_cov, hn1_cov, _⟩
    simp only [one_ne_zero, ↓reduceIte] at hk3j hn1_cov
    have hk3 : k₃ = 28 := by omega
    have hi : i = 1 := by omega
    have hj : j = 2 := by omega
    subst hi; subst hj; rw [hk3] at hs_eq
    have hA1 : A₁ = ε := by
      have hs := hs_eq (fun t ↦ if t = 30 then 1 else 0) (by decide)
      simpa using hs.symm
    have hA2 : A₂ = -ε := by
      have hs := hs_eq (fun t ↦ if t = 29 then 1 else 0) (by decide)
      simpa using hs.symm
    have hA3 : A₃ = -ε := by
      have hs := hs_eq (fun t ↦ if t = 28 then 1 else 0) (by decide)
      simpa using hs.symm
    rw [hA1, hA2, hA3] at hroot
    have hε_ne : (ε : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (by rcases hε with rfl | rfl <;> decide)
    have h0 : (1 : ℝ) * lucasCharRootPos 1 ^ 1 + (-1 : ℝ) * lucasCharRootPos 1 ^ 2 +
        (-1 : ℝ) = 0 := by
      apply mul_left_cancel₀ hε_ne
      push_cast at hroot
      linarith
    exact htrans h0
  · rcases hcov with ⟨hk4k, _, hm_cov, hn1_cov, hm1_cov⟩
    simp only [one_ne_zero, ↓reduceIte] at hk4k hn1_cov hm1_cov
    have hi : i = 28 := by omega
    subst hi
    push_cast at hi_b
    exact hnot28 hi_b

private lemma eq_zero_of_coupling_vanish {A₁ A₂ A₃ A₄ ε : ℤ} {k₁ k₂ k₃ k₄ : ℕ}
    (hk1 : 0 < k₁) (hk2 : k₂ < k₁) (hk3 : k₃ < k₁) (hk4 : k₄ < k₁)
    (hs_eq : ∀ s : ℕ → ℤ, s 0 = 0 →
      ε * (1 * s 28 + 1 * s 0 - 0 * s 29 - 1 * s 28) =
        A₁ * s k₁ + A₂ * s k₂ + A₃ * s k₃ + A₄ * s k₄) : A₁ = 0 := by
  have hs0 : (if (0 : ℕ) = k₁ then (1 : ℤ) else 0) = 0 := ite_eq_right_iff.mpr (fun h ↦ by omega)
  have h := hs_eq (fun t ↦ if t = k₁ then 1 else 0) hs0
  have h2 : (if k₂ = k₁ then (1 : ℤ) else 0) = 0 := ite_eq_right_iff.mpr (fun h ↦ by omega)
  have h3 : (if k₃ = k₁ then (1 : ℤ) else 0) = 0 := ite_eq_right_iff.mpr (fun h ↦ by omega)
  have h4 : (if k₄ = k₁ then (1 : ℤ) else 0) = 0 := ite_eq_right_iff.mpr (fun h ↦ by omega)
  simp only [hs0, h2, h3, h4, ↓reduceIte, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
    sub_self] at h
  exact h.symm

/-- Disproof of omitting the non-degeneracy hypothesis $C = 0 \to D = 0$ from the coupled
Theorem 3 statement (`classification_of_solutions`), even assuming $r \le 14 X$:
witnessed at $(r, A, B, C, D) = (1, 1, 1, 0, 1)$ and $(n, m, n_1, m_1) = (28, 0, 29, 28)$, where
evaluating the coupling identity at $s(t) = \mathbf{1}_{t = k_1}$ forces $A_1 = 0$. -/
theorem theorem3_c_zero_unrepaired_disproof :
    ¬ ∀ (r A B C D : ℤ) (n m n₁ m₁ : ℕ),
      1 ≤ r → A ≠ 0 → B ≠ 0 → r ≤ 14 * coeffMax A B C D →
      LucasPillaiEquation r A B C D n m n₁ m₁ →
      Theorem3SporadicBranch r A B C D n m n₁ m₁ ∨
        Theorem3FirstFamilyBranch r A B C D n m n₁ m₁ ∨
        Theorem3SecondFamilyBranch r A B C D n m n₁ m₁ := by
  intro h
  have hU28_pos : 0 < lucasSeqInt 1 (-1) 28 := lucasSeqInt_neg_one_pos le_rfl (by omega)
  have heq : LucasPillaiEquation 1 1 1 0 1 28 0 29 28 := by
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [zero_mul]
      exact mul_ne_zero one_ne_zero hU28_pos.ne'
    · simp [lucasSeqInt_zero]
  have hX : coeffMax 1 1 0 1 = 1 := by simp [coeffMax_def]
  have hcls := h 1 1 1 0 1 28 0 29 28 le_rfl one_ne_zero one_ne_zero (by rw [hX]; omega) heq
  dsimp only [Theorem3SporadicBranch, Theorem3FirstFamilyBranch, Theorem3SecondFamilyBranch] at hcls
  rcases hcls with
      ⟨A₁, A₂, A₃, A₄, k₁, k₂, k₃, k₄, hA1, _, hk43, hk32, hk21, _, _, _, _, _, _, _,
        _, _, _, _, ε, _, hs_eq⟩ |
      ⟨A₁, A₂, A₃, A₄, i, j, hA1, _, _, hi1, hij, _, ⟨k₃, _, ε, _, hs_eq⟩, _⟩ |
      ⟨A₁, A₂, A₃, A₄, i, j, k, hA1, _, _, _, hi1, hij, hjk, _, ⟨k₄, _, ε, _, hs_eq⟩, _⟩
  · exact hA1 (eq_zero_of_coupling_vanish (by omega) hk21 (hk32.trans_lt hk21)
      (hk43.trans_lt (hk32.trans_lt hk21)) hs_eq)
  · exact hA1 (eq_zero_of_coupling_vanish (by omega) (by omega) (by omega) (by omega) hs_eq)
  · exact hA1 (eq_zero_of_coupling_vanish (by omega) (by omega) (by omega) (by omega) hs_eq)

/-- Unconditional non-degenerate witness for the joint hypotheses of
`classification_of_solutions` with $r = 2$, nonzero coefficients, and active equation
$U_4(2) + U_2(2) = 2 U_3(2) + 4 U_1(2)$ ($12 + 2 = 2 \cdot 5 + 4$). -/
theorem classification_nonvacuous :
    ∃ (r A B C D : ℤ) (n m n₁ m₁ : ℕ),
      1 ≤ r ∧ A ≠ 0 ∧ B ≠ 0 ∧ (C = 0 → D = 0) ∧
      LucasPillaiEquation r A B C D n m n₁ m₁ := by
  refine ⟨2, 1, 1, 2, 4, 4, 2, 3, 1, by omega, by norm_num, by norm_num, by omega,
    ⟨by omega, by omega, ?_, ?_⟩⟩ <;> simp

end Theorem3Classification

end Papers.arxiv_2105_01569
