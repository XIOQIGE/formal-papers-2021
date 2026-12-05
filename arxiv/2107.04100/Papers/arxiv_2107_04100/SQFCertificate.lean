module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Kurpisz, Aaron Potechin, Elias Wirth,
   "SoS Certification for Symmetric Quadratic Functions and Its Connection to Constrained
   Boolean Hypercube Optimization", arXiv:2107.04100, https://arxiv.org/abs/2107.04100, DOI:
   https://doi.org/10.1287/moor.2024.0422. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04100.Preliminaries
public import Papers.arxiv_2107_04100.SQFPolyS2

import Papers.arxiv_2107_04100.SQFPolyS1

/-!
# Sum-of-Squares Degree Bounds for Symmetric Quadratic Functions

Formalization of Section 3 ("SoS rank for SQFs") of Adam Kurpisz, Aaron Potechin, and Elias Samuel
Wirth, *SoS certification for symmetric quadratic functions and its connection to constrained
Boolean hypercube optimization* (`arxiv-2107.04100`), assembling the univariate building blocks
`sqfPolyS1` and `sqfPolyS2` into sublinear $O(\sqrt{n k} \log n)$ Boolean hypercube sum-of-squares
certificates for the symmetric quadratic functions $q_k(x) = (|x| - k)(|x| - (k - 1))$:

1. **Product assembly proposition (`sqf_product_s1_s2_certificate`)**: combining a univariate
   polynomial $s_1 = r_1 q_k$ whose Hamming-weight composition lies in `IsHypercubeIdealSOS d₁`
   with a univariate sum of squares $s_2$ in `IsUniBoundedSOS d₂` under matching interval bounds on
   $[k - 1, k]$, $[0, k - 1] \cup [k, 2k - 1]$, and $[2k - 1, |σ|]$ yields $s = s_1 s_2$ whose
   Hamming-weight composition lies in `IsHypercubeIdealSOS (d₁ + d₂)` and satisfies
   $q_k(x) - s(x) \ge 0$ for all $x \in [0, |σ|]$.
2. **Univariate lower-approximating certificate (`exists_univariate_sqf_lower_approx`,
   `exists_univariate_sqf_lower_approx_max_log`)**: for every finite index type $σ$ and
   $1 \le k \le |σ|$, constructs $s \in \mathbb{R}[X]$ of degree at most $2(d + 1)$ with
   $d = O(\sqrt{k |σ|} \log |σ|)$ such that $s(\sum_i X_i) \in \mathrm{IsHypercubeIdealSOS}\,d$ and
   $q_k - s \ge 0$ on $[0, |σ|]$, handling $k = 1$ directly via $q_1$ (at degree $d = 0$ for
   $|σ| = 1$ and $d = 1$ for $|σ| \ge 2$), $2 \le k$ with $2k \le |σ| + 1$ via
   `sqfPolyS1 k * sqfPolyS2 |σ| k`, and $2k > |σ| + 1$ via Boolean complement reflection
   $k' = |σ| + 1 - k$.
3. **Main SQF sum-of-squares degree theorems (`sqf_isHypercubeIdealSOS_bigO`,
   `sqf_isHypercubeIdealSOS_all_k`, `sqf_closer_roots_isHypercubeIdealSOS_bigO`,
   `sqf_two_isHypercubeIdealSOS_bigO`, `sqf_sosRank_empty_le_bigO`)**: lifts the nonnegative
   residual $q_k - s$ on $[0, |σ|]$ via Markov–Lukács to prove $O(\sqrt{n k} \log n)$ Boolean
   hypercube sum-of-squares certificates and unconstrained `sosRank` upper bounds for $q_k$ and for
   arbitrary symmetric quadratics $(|x| - a)(|x| - b)$ with roots $a, b \in [k - 1, k]$, together
   with concrete `Fin 4` / $k = 2$ witnesses.

## Main declarations

- **Product assembly**: `Papers.arxiv_2107_04100.sqf_product_s1_s2_certificate`.
- **Univariate lower approximation**: `Papers.arxiv_2107_04100.sqfLowerApproxConst`,
  `Papers.arxiv_2107_04100.sqfLowerApproxConst_def`,
  `Papers.arxiv_2107_04100.sqfLowerApproxConst_pos`,
  `Papers.arxiv_2107_04100.exists_univariate_sqf_lower_approx`,
  `Papers.arxiv_2107_04100.exists_univariate_sqf_lower_approx_max_log`.
- **SQF sum-of-squares certificates & rank bounds**:
  `Papers.arxiv_2107_04100.sqf_isHypercubeIdealSOS_all_k`,
  `Papers.arxiv_2107_04100.sqf_isHypercubeIdealSOS_bigO`,
  `Papers.arxiv_2107_04100.sqf_closer_roots_isHypercubeIdealSOS_bigO`,
  `Papers.arxiv_2107_04100.sqf_two_isHypercubeIdealSOS_bigO`,
  `Papers.arxiv_2107_04100.sqf_sosRank_empty_le_bigO`.
- **Nontrivial `Fin 4` / `k = 2` witnesses**:
  `Papers.arxiv_2107_04100.exists_isHypercubeIdealSOS_sqfPoly_fin_four_two`,
  `Papers.arxiv_2107_04100.not_isHypercubeIdealSOS_zero_sqfPoly_fin_four_two`.

## Source correspondence

Corresponds to `arxiv.tex`:
- `` (lines 253–256, 444–458, 512):
  `sqf_isHypercubeIdealSOS_bigO`, `sqf_isHypercubeIdealSOS_all_k`,
  `sqf_two_isHypercubeIdealSOS_bigO`, `sqf_sosRank_empty_le_bigO`.
- `` (lines 435–442):
  `sqfLowerApproxConst`, `exists_univariate_sqf_lower_approx`,
  `exists_univariate_sqf_lower_approx_max_log`.
- `` (lines 460–479):
  `sqf_closer_roots_isHypercubeIdealSOS_bigO`.
- Product assembly proposition in Section 3.1 (lines 483–511):
  `sqf_product_s1_s2_certificate`.

## Formalization Notes

None.
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares PaperLib
open scoped Polynomial

namespace Papers.arxiv_2107_04100

/-! ### 1. Product Assembly of `s₁` and `s₂` -/

section ProductAssembly

/-- Assembling a Boolean hypercube sum-of-squares factor `s₁ = r₁ * sqfUniPoly k` with a univariate
sum-of-squares amplifier `s₂` under matching bounds on `[k - 1, k]`,
`[0, k - 1] ∪ [k, 2 * k - 1]`, and `[2 * k - 1, |σ|]` produces a product `s₁ * s₂` whose
Hamming-weight evaluation lies in `IsHypercubeIdealSOS (d₁ + d₂)` and minorizes `sqfUniPoly k`
across `[0, |σ|]`. -/
theorem sqf_product_s1_s2_certificate {σ : Type*} [Fintype σ] {k d₁ d₂ : ℕ} (hk : 1 ≤ k)
    {s₁ r₁ s₂ : ℝ[X]} (hs₁_eq : s₁ = r₁ * sqfUniPoly k)
    (hs₁_sos : IsHypercubeIdealSOS d₁ (Polynomial.aeval (hammingWeightPoly σ) s₁))
    (hs₂_sos : IsUniBoundedSOS d₂ s₂)
    (h_mid : ∀ x ∈ Set.Icc ((k : ℝ) - 1) k, 1 ≤ r₁.eval x ∧ 1 ≤ s₂.eval x)
    (h_side : ∀ x ∈ Set.Icc (0 : ℝ) ((k : ℝ) - 1) ∪ Set.Icc (k : ℝ) (2 * k - 1),
      r₁.eval x ≤ 1 ∧ s₂.eval x ≤ 1)
    (h_tail : ∀ x ∈ Set.Icc (2 * (k : ℝ) - 1) (Fintype.card σ),
      |r₁.eval x| ≤ (Fintype.card σ : ℝ) ^ (40 * k) ∧
        s₂.eval x ≤ ((Fintype.card σ : ℝ) ^ (40 * k))⁻¹) :
    IsHypercubeIdealSOS (d₁ + d₂) (Polynomial.aeval (hammingWeightPoly σ) (s₁ * s₂)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (Fintype.card σ), 0 ≤ (sqfUniPoly k - s₁ * s₂).eval x := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [map_mul]
    exact hs₁_sos.mul_isBoundedDegreeSOS (aeval_hammingWeightPoly_isBoundedDegreeSOS hs₂_sos)
  · have hs₂_nn : 0 ≤ s₂.eval x := hs₂_sos.eval_nonneg x
    have hfac : (sqfUniPoly k - s₁ * s₂).eval x =
        (sqfUniPoly k).eval x * (1 - r₁.eval x * s₂.eval x) := by
      rw [hs₁_eq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul]
      ring
    rw [hfac, eval_sqfUniPoly]
    rcases le_or_gt x ((k : ℝ) - 1) with hx1 | hx1
    · obtain ⟨hr₁, hs₂⟩ := h_side x (Or.inl ⟨hx.1, hx1⟩)
      have hq_nn : 0 ≤ (x - (k : ℝ)) * (x - ((k : ℝ) - 1)) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hprod_le : r₁.eval x * s₂.eval x ≤ 1 := by nlinarith
      exact mul_nonneg hq_nn (by linarith)
    · rcases le_or_gt x (k : ℝ) with hx2 | hx2
      · obtain ⟨hr₁, hs₂⟩ := h_mid x ⟨hx1.le, hx2⟩
        have hq_np : (x - (k : ℝ)) * (x - ((k : ℝ) - 1)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have hprod_ge : 1 ≤ r₁.eval x * s₂.eval x :=
          one_le_mul_of_one_le_of_one_le hr₁ hs₂
        exact mul_nonneg_of_nonpos_of_nonpos hq_np (by linarith)
      · rcases le_or_gt x (2 * (k : ℝ) - 1) with hx3 | hx3
        · obtain ⟨hr₁, hs₂⟩ := h_side x (Or.inr ⟨hx2.le, hx3⟩)
          have hq_nn : 0 ≤ (x - (k : ℝ)) * (x - ((k : ℝ) - 1)) :=
            mul_nonneg (by linarith) (by linarith)
          have hprod_le : r₁.eval x * s₂.eval x ≤ 1 := by nlinarith
          exact mul_nonneg hq_nn (by linarith)
        · obtain ⟨hr₁_abs, hs₂⟩ := h_tail x ⟨hx3.le, hx.2⟩
          have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hn_pos : (0 : ℝ) < (Fintype.card σ : ℝ) := by linarith [hx.2]
          have hpow_pos : (0 : ℝ) < (Fintype.card σ : ℝ) ^ (40 * k) := pow_pos hn_pos _
          have hr₁ : r₁.eval x ≤ (Fintype.card σ : ℝ) ^ (40 * k) :=
            (le_abs_self _).trans hr₁_abs
          have hinv_eq :
              (Fintype.card σ : ℝ) ^ (40 * k) * ((Fintype.card σ : ℝ) ^ (40 * k))⁻¹ = 1 :=
            mul_inv_cancel₀ hpow_pos.ne'
          have h1 : 0 ≤ ((Fintype.card σ : ℝ) ^ (40 * k) - r₁.eval x) * s₂.eval x :=
            mul_nonneg (by linarith) hs₂_nn
          have h2 : 0 ≤ (Fintype.card σ : ℝ) ^ (40 * k) *
              (((Fintype.card σ : ℝ) ^ (40 * k))⁻¹ - s₂.eval x) :=
            mul_nonneg hpow_pos.le (by linarith)
          have hprod_le : r₁.eval x * s₂.eval x ≤ 1 := by linarith
          have hq_nn : 0 ≤ (x - (k : ℝ)) * (x - ((k : ℝ) - 1)) :=
            mul_nonneg (by linarith) (by linarith)
          exact mul_nonneg hq_nn (by linarith)

end ProductAssembly

/-! ### 2. Univariate Lower-Approximating Certificate `s` for `sqfUniPoly k` -/

section UnivariateLowerApprox

/-- Explicit positive universal constant `sqfConstS2Deg + 19 / log 2` bounding the Boolean
hypercube sum-of-squares order `d` in `exists_univariate_sqf_lower_approx` and
`sqf_isHypercubeIdealSOS_all_k`. -/
noncomputable def sqfLowerApproxConst : ℝ :=
  sqfConstS2Deg + 19 / Real.log 2

lemma sqfLowerApproxConst_def :
    sqfLowerApproxConst = sqfConstS2Deg + 19 / Real.log 2 :=
  rfl

/-- `sqfLowerApproxConst` is strictly positive. -/
theorem sqfLowerApproxConst_pos : 0 < sqfLowerApproxConst := by
  rw [sqfLowerApproxConst_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith [sqfConstS2Deg_pos, div_pos (by norm_num : (0 : ℝ) < 19) hlog2]

private lemma exists_univariate_sqf_lower_approx_half {σ : Type*} [Fintype σ] {k : ℕ}
    (hn : 2 ≤ Fintype.card σ) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ Fintype.card σ + 1) :
    ∃ (s : ℝ[X]) (d : ℕ),
      (d : ℝ) ≤ sqfLowerApproxConst * Real.sqrt ((k : ℝ) * (Fintype.card σ : ℝ)) *
        Real.log (Fintype.card σ : ℝ) ∧
      s.natDegree ≤ 2 * (d + 1) ∧
      IsHypercubeIdealSOS d (Polynomial.aeval (hammingWeightPoly σ) s) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (Fintype.card σ : ℝ), 0 ≤ (sqfUniPoly k - s).eval x := by
  set n : ℕ := Fintype.card σ
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_ge2
  rcases eq_or_lt_of_le hk1 with rfl | hk2_lt
  · refine ⟨sqfUniPoly 1, 1, ?_, ?_, ?_, fun x _ ↦ by simp⟩
    · have hsqrt_ge1 : 1 ≤ Real.sqrt ((1 : ℝ) * (n : ℝ)) := by
        rw [Real.one_le_sqrt]; linarith
      have hprod_ge : Real.log 2 ≤ Real.sqrt ((1 : ℝ) * (n : ℝ)) * Real.log (n : ℝ) := by
        nlinarith
      rw [sqfLowerApproxConst_def, Nat.cast_one]
      have h19 : (1 : ℝ) ≤ (19 / Real.log 2) * Real.log 2 := by
        rw [div_mul_cancel₀ _ hlog2_pos.ne']; norm_num
      have hnn : 0 ≤ sqfConstS2Deg + 19 / Real.log 2 := by
        linarith [sqfConstS2Deg_pos, div_pos (by norm_num : (0 : ℝ) < 19) hlog2_pos]
      have hstep := mul_le_mul_of_nonneg_left hprod_ge hnn
      have hpos_extra : 0 ≤ sqfConstS2Deg * Real.log 2 :=
        mul_nonneg sqfConstS2Deg_pos.le hlog2_pos.le
      linarith
    · rw [natDegree_sqfUniPoly]; norm_num
    · simpa only [Nat.cast_one, sqfPoly_def] using isHypercubeIdealSOS_sqfPoly_one σ
  · have hk2 : 2 ≤ k := hk2_lt
    have hkn : k ≤ n := by omega
    obtain ⟨m_deg, hs₂_sos, hm_deg⟩ := exists_isUniBoundedSOS_sqfPolyS2 hn hk2
    have hs₁_eq : sqfPolyS1 k = sqfQuotientR1 k * sqfUniPoly k := by
      rw [sqfPolyS1_def, sqfUniPoly_def]; ring
    have hs₁_sos := isHypercubeIdealSOS_aeval_sqfPolyS1 σ hk1
    obtain ⟨hprod_sos, hdiff_nn⟩ := sqf_product_s1_s2_certificate (σ := σ) hk1 hs₁_eq hs₁_sos
      hs₂_sos
      (fun x hx ↦ ⟨one_le_eval_sqfQuotientR1 hx, one_le_eval_sqfPolyS2 n hk2 x hx⟩)
      (fun x hx ↦ ⟨eval_sqfQuotientR1_le_one hx, eval_sqfPolyS2_le_one n hk2 x hx⟩)
      (fun x hx ↦ ⟨abs_eval_sqfQuotientR1_le_pow hk1 hkn hx,
        eval_sqfPolyS2_le_inv_pow n hk2 x hx⟩)
    refine ⟨sqfPolyS1 k * sqfPolyS2 n k, (18 * k + 1) + m_deg, ?_, ?_, hprod_sos, hdiff_nn⟩
    · have hk_le_sqrt : (k : ℝ) ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) := by
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
        exact Real.le_sqrt_of_sq_le (by nlinarith)
      have h18k : (18 * (k : ℝ) + 1) ≤
          (19 / Real.log 2) * Real.sqrt ((k : ℝ) * (n : ℝ)) * Real.log (n : ℝ) := by
        have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have h1 : 18 * (k : ℝ) + 1 ≤ 19 * (k : ℝ) := by linarith
        have hlog_ratio : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogn_ge
        have h2 : (k : ℝ) ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) * (Real.log (n : ℝ) / Real.log 2) := by
          calc
            (k : ℝ) ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) * 1 := by linarith
            _ ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) * (Real.log (n : ℝ) / Real.log 2) :=
                mul_le_mul_of_nonneg_left hlog_ratio (Real.sqrt_nonneg _)
        calc
          18 * (k : ℝ) + 1 ≤ 19 * (k : ℝ) := h1
          _ ≤ 19 * (Real.sqrt ((k : ℝ) * (n : ℝ)) * (Real.log (n : ℝ) / Real.log 2)) := by
              linarith
          _ = (19 / Real.log 2) * Real.sqrt ((k : ℝ) * (n : ℝ)) * Real.log (n : ℝ) := by ring
      rw [sqfLowerApproxConst_def]
      push_cast
      linarith
    · have hd1 := natDegree_sqfPolyS1_le k
      have hd2 := hs₂_sos.natDegree_le
      exact Polynomial.natDegree_mul_le.trans (by omega)

/-- For every finite index type `σ` and every `1 ≤ k ≤ |σ|`, there exists a univariate polynomial
`s : ℝ[X]` of degree at most `2 * (d + 1)` with
`d ≤ sqfLowerApproxConst * √(k * |σ|) * log |σ|` such that `s(∑ i, X i)` lies in
`IsHypercubeIdealSOS d` and `(sqfUniPoly k - s)(x) ≥ 0` for all `x ∈ [0, |σ|]`. -/
theorem exists_univariate_sqf_lower_approx {σ : Type*} [Fintype σ] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card σ) :
    ∃ (s : ℝ[X]) (d : ℕ),
      (d : ℝ) ≤ sqfLowerApproxConst * Real.sqrt ((k : ℝ) * (Fintype.card σ : ℝ)) *
        Real.log (Fintype.card σ : ℝ) ∧
      s.natDegree ≤ 2 * (d + 1) ∧
      IsHypercubeIdealSOS d (Polynomial.aeval (hammingWeightPoly σ) s) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (Fintype.card σ : ℝ), 0 ≤ (sqfUniPoly k - s).eval x := by
  set n : ℕ := Fintype.card σ
  rcases eq_or_lt_of_le (hk1.trans hkn) with hn1 | hn
  · have hcard1 : Fintype.card σ = 1 := hn1.symm
    have hk_eq1 : k = 1 := by omega
    subst hk_eq1
    refine ⟨sqfUniPoly 1, 0, ?_, ?_, ?_, fun x _ ↦ by simp⟩
    · simp [n, hcard1]
    · rw [natDegree_sqfUniPoly]
    · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard1
      have hhw : hammingWeightPoly σ = X i₀ := by
        rw [hammingWeightPoly_def]
        exact Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (hi₀ j) hj)
          fun h ↦ False.elim (h (Finset.mem_univ i₀))
      have hsqf : sqfPoly σ 1 = 1 * (X i₀ ^ 2 - X i₀) := by
        rw [sqfPoly_eq_mul, hhw]
        simp only [sub_self, map_zero, map_one]
        ring
      rw [← sqfPoly_def, hsqf]
      exact isHypercubeIdealSOS_ideal_mul (by simp) i₀
  · rcases le_or_gt (2 * k) (n + 1) with h2k | h2k
    · exact exists_univariate_sqf_lower_approx_half hn hk1 h2k
    · set k' : ℕ := n + 1 - k
      have hk'1 : 1 ≤ k' := by omega
      have h2k' : 2 * k' ≤ n + 1 := by omega
      have hk'_le_k : k' ≤ k := by omega
      obtain ⟨s', d', hd', hs'_deg, hs'_sos, hdiff'⟩ :=
        exists_univariate_sqf_lower_approx_half (σ := σ) (k := k') hn hk'1 h2k'
      let s : ℝ[X] := s'.comp (Polynomial.C (n : ℝ) - Polynomial.X)
      refine ⟨s, d', ?_, ?_, hs'_sos.aeval_hammingWeight_comp_card_sub, fun x hx ↦ ?_⟩
      · have hsqrt_mono :
            Real.sqrt ((k' : ℝ) * (n : ℝ)) ≤ Real.sqrt ((k : ℝ) * (n : ℝ)) := by
          refine Real.sqrt_le_sqrt ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk'_le_k) (Nat.cast_nonneg n)
        have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        calc
          (d' : ℝ) ≤ sqfLowerApproxConst * Real.sqrt ((k' : ℝ) * (n : ℝ)) * Real.log (n : ℝ) :=
            hd'
          _ ≤ sqfLowerApproxConst * Real.sqrt ((k : ℝ) * (n : ℝ)) * Real.log (n : ℝ) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsqrt_mono sqfLowerApproxConst_pos.le) hlog_nn
      · have hlin : (Polynomial.C (n : ℝ) - Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        exact Polynomial.natDegree_comp_le.trans
          ((Nat.mul_le_mul_left s'.natDegree hlin).trans (by simpa using hs'_deg))
      · have hy_mem : (n : ℝ) - x ∈ Set.Icc (0 : ℝ) (n : ℝ) :=
          ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have hk'_cast : (k' : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
          dsimp [k']
          rw [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one]
        have hsqf_sym : (sqfUniPoly k).eval x = (sqfUniPoly k').eval ((n : ℝ) - x) := by
          rw [eval_sqfUniPoly, eval_sqfUniPoly, hk'_cast]
          ring
        have hs_eval : s.eval x = s'.eval ((n : ℝ) - x) := by
          simp [s]
        rw [Polynomial.eval_sub, hsqf_sym, hs_eval, ← Polynomial.eval_sub]
        exact hdiff' ((n : ℝ) - x) hy_mem

/-- Corollary of `exists_univariate_sqf_lower_approx` for `1 ≤ k ≤ |σ|` with `max 1 (log |σ|)` in
place of `log |σ|`. -/
theorem exists_univariate_sqf_lower_approx_max_log {σ : Type*} [Fintype σ] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card σ) :
    ∃ (s : ℝ[X]) (d : ℕ),
      (d : ℝ) ≤ sqfLowerApproxConst * Real.sqrt ((k : ℝ) * (Fintype.card σ : ℝ)) *
        max 1 (Real.log (Fintype.card σ : ℝ)) ∧
      s.natDegree ≤ 2 * (d + 1) ∧
      IsHypercubeIdealSOS d (Polynomial.aeval (hammingWeightPoly σ) s) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (Fintype.card σ : ℝ), 0 ≤ (sqfUniPoly k - s).eval x := by
  obtain ⟨s, d, hd, hdeg, hsos, hnn⟩ := exists_univariate_sqf_lower_approx hk1 hkn
  refine ⟨s, d, hd.trans ?_, hdeg, hsos, hnn⟩
  exact mul_le_mul_of_nonneg_left (le_max_right 1 _)
    (mul_nonneg sqfLowerApproxConst_pos.le (Real.sqrt_nonneg _))

end UnivariateLowerApprox

/-! ### 3. Main Sum-of-Squares Degree Bounds for `sqfPoly` and Closer-Roots Quadratics -/

section MainSQFTheorems

/-- For every finite index type `σ` and every `1 ≤ k ≤ |σ|`, the symmetric quadratic function
`sqfPoly σ k` belongs to `IsHypercubeIdealSOS d` for some `d` bounded by
`sqfLowerApproxConst * √(|σ| * k) * log |σ|`. -/
theorem sqf_isHypercubeIdealSOS_all_k {σ : Type*} [Fintype σ] {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card σ) :
    ∃ d : ℕ,
      (d : ℝ) ≤ sqfLowerApproxConst * Real.sqrt ((Fintype.card σ : ℝ) * (k : ℝ)) *
        Real.log (Fintype.card σ : ℝ) ∧
      IsHypercubeIdealSOS d (sqfPoly σ k) := by
  obtain ⟨s, d, hd, hs_deg, hs_sos, hdiff_nn⟩ := exists_univariate_sqf_lower_approx hk1 hkn
  have hr_deg : (sqfUniPoly k - s).natDegree ≤ 2 * d + 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    rw [natDegree_sqfUniPoly]
    omega
  have hr_sos : IsHypercubeIdealSOS d
      (Polynomial.aeval (hammingWeightPoly σ) (sqfUniPoly k - s)) :=
    isHypercubeIdealSOS_aeval_hammingWeight_of_eval_nonneg hr_deg hdiff_nn
  have hsum : sqfPoly σ k =
      Polynomial.aeval (hammingWeightPoly σ) s +
        Polynomial.aeval (hammingWeightPoly σ) (sqfUniPoly k - s) := by
    rw [sqfPoly_def, ← map_add, add_sub_cancel]
  refine ⟨d, ?_, hsum ▸ hs_sos.add hr_sos⟩
  rwa [mul_comm (Fintype.card σ : ℝ) (k : ℝ)]

/-- **Sublinear Sum-of-Squares Degree Bound for Symmetric Quadratic Functions**: there exists a
universal constant `C > 0` such that for every finite index type `σ` and every integer `k` with
`2 ≤ k` and `2 * k ≤ |σ| + 1`, `sqfPoly σ k` admits a Boolean hypercube sum-of-squares certificate
of degree `d ≤ C * √(|σ| * k) * log |σ|`. -/
theorem sqf_isHypercubeIdealSOS_bigO :
    ∃ C > 0, ∀ (σ : Type*) [Fintype σ] (k : ℕ),
      2 ≤ k → 2 * k ≤ Fintype.card σ + 1 →
      ∃ d : ℕ,
        (d : ℝ) ≤ C * Real.sqrt ((Fintype.card σ : ℝ) * (k : ℝ)) *
          Real.log (Fintype.card σ : ℝ) ∧
        IsHypercubeIdealSOS d (sqfPoly σ k) := by
  refine ⟨sqfLowerApproxConst, sqfLowerApproxConst_pos, fun σ _ k hk2 h2k ↦ ?_⟩
  exact sqf_isHypercubeIdealSOS_all_k (by omega) (by omega)

/-- **Closer-Roots Sum-of-Squares Degree Bound**: there exists `C > 0` such that for every finite
index type `σ`, every `1 ≤ k ≤ |σ|`, and any real roots `a, b ∈ [k - 1, k]`, the symmetric
quadratic `(|x| - a)(|x| - b)` belongs to `IsHypercubeIdealSOS d` for some
`d ≤ C * √(|σ| * k) * log |σ|`. -/
theorem sqf_closer_roots_isHypercubeIdealSOS_bigO :
    ∃ C > 0, ∀ (σ : Type*) [Fintype σ] (k : ℕ),
      1 ≤ k → k ≤ Fintype.card σ →
      ∀ a b : ℝ, a ∈ Set.Icc ((k : ℝ) - 1) k → b ∈ Set.Icc ((k : ℝ) - 1) k →
      ∃ d : ℕ,
        (d : ℝ) ≤ C * Real.sqrt ((Fintype.card σ : ℝ) * (k : ℝ)) *
          Real.log (Fintype.card σ : ℝ) ∧
        IsHypercubeIdealSOS d
          (Polynomial.aeval (hammingWeightPoly σ)
            ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b))) := by
  refine ⟨sqfLowerApproxConst, sqfLowerApproxConst_pos,
    fun σ _ k hk1 hkn a b ha hb ↦ ?_⟩
  obtain ⟨d, hd, hk_sos⟩ := sqf_isHypercubeIdealSOS_all_k (σ := σ) hk1 hkn
  exact ⟨d, hd, isHypercubeIdealSOS_roots_in_interval_of_sqfPoly ha.1 ha.2 hb.1 hb.2 hk_sos⟩

/-- Specialization of the SQF sum-of-squares bound to `k = 2`: there exists `C > 0` such that for
every finite index type `σ` with `2 ≤ |σ|`, `sqfPoly σ 2 = (|x| - 2)(|x| - 1)` belongs to
`IsHypercubeIdealSOS d` for some `d ≤ C * √|σ| * log |σ|`. -/
theorem sqf_two_isHypercubeIdealSOS_bigO :
    ∃ C > 0, ∀ (σ : Type*) [Fintype σ], 2 ≤ Fintype.card σ →
      ∃ d : ℕ,
        (d : ℝ) ≤ C * Real.sqrt (Fintype.card σ : ℝ) * Real.log (Fintype.card σ : ℝ) ∧
        IsHypercubeIdealSOS d (sqfPoly σ 2) := by
  have hpos : 0 < sqfLowerApproxConst * Real.sqrt 2 :=
    mul_pos sqfLowerApproxConst_pos (Real.sqrt_pos.mpr zero_lt_two)
  refine ⟨sqfLowerApproxConst * Real.sqrt 2, hpos, fun σ _ hn ↦ ?_⟩
  obtain ⟨d, hd, hsos⟩ := sqf_isHypercubeIdealSOS_all_k (σ := σ) (k := 2) (by omega) hn
  refine ⟨d, ?_, hsos⟩
  have hsqrt : Real.sqrt ((Fintype.card σ : ℝ) * (2 : ℕ)) =
      Real.sqrt 2 * Real.sqrt (Fintype.card σ : ℝ) := by
    rw [Nat.cast_ofNat, mul_comm, Real.sqrt_mul zero_le_two]
  rw [hsqrt] at hd
  linarith

/-- Unconstrained `sosRank` upper bound for `sqfPoly σ k`: there exists `C > 0` such that for every
finite index type `σ` and every `1 ≤ k ≤ |σ|`,
`sosRank ∅ (sqfPoly σ k) ≤ C * √(|σ| * k) * log |σ|`. -/
theorem sqf_sosRank_empty_le_bigO :
    ∃ C > 0, ∀ (σ : Type*) [Fintype σ] (k : ℕ),
      1 ≤ k → k ≤ Fintype.card σ →
      (sosRank (∅ : Finset (MvPolynomial σ ℝ)) (sqfPoly σ k) : ℝ) ≤
        C * Real.sqrt ((Fintype.card σ : ℝ) * (k : ℝ)) * Real.log (Fintype.card σ : ℝ) := by
  refine ⟨sqfLowerApproxConst, sqfLowerApproxConst_pos, fun σ _ k hk1 hkn ↦ ?_⟩
  obtain ⟨d, hd, hsos⟩ := sqf_isHypercubeIdealSOS_all_k (σ := σ) hk1 hkn
  let x_k : σ → ℝ := fun i ↦ if (Fintype.equivFin σ i).1 < k then 1 else 0
  have hx_bin : UnitCommitment.IsBinaryVec x_k :=
    (UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ by
      dsimp [x_k]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hx_sum : ∑ i : σ, x_k i = (k : ℝ) := by
    have heq : ∑ i : σ, x_k i =
        ∑ j : Fin (Fintype.card σ), if j.1 < k then (1 : ℝ) else 0 :=
      Equiv.sum_comp (Fintype.equivFin σ) fun j : Fin (Fintype.card σ) ↦
        if j.1 < k then (1 : ℝ) else 0
    rw [heq, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun j : Fin (Fintype.card σ) ↦ j.1 < k)).card = k := by
      refine (Finset.card_bij (fun (j : Fin (Fintype.card σ)) _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) ?_).trans (Finset.card_range k)
      intro m hm
      have hmk : m < k := Finset.mem_range.mp hm
      exact ⟨⟨m, hmk.trans_le hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
    rw [hcard]
  have hfeas : (hypercubeFeasibleSet (∅ : Finset (MvPolynomial σ ℝ))).Nonempty :=
    ⟨x_k, hx_bin, fun _ hg ↦ False.elim (by simp at hg)⟩
  have hopt : cpopOptVal (∅ : Finset (MvPolynomial σ ℝ)) (sqfPoly σ k) = 0 := by
    refine le_antisymm ?_ ((le_cpopOptVal_iff hfeas).mpr fun x hx ↦ hsos.eval_nonneg hx.1)
    have hmem : x_k ∈ hypercubeFeasibleSet (∅ : Finset (MvPolynomial σ ℝ)) :=
      ⟨hx_bin, fun _ hg ↦ False.elim (by simp at hg)⟩
    have hle := cpopOptVal_le_eval (f := sqfPoly σ k) hmem
    rw [eval_sqfPoly, hx_sum, sub_self, zero_mul] at hle
    exact hle
  have hex : IsExactSoS (∅ : Finset (MvPolynomial σ ℝ)) d (sqfPoly σ k) := by
    rw [isExactSoS_iff, hopt, map_zero, sub_zero,
      ← isHypercubeIdealSOS_iff_isConstrainedHypercubeSOS_empty]
    exact hsos
  exact (Nat.cast_le.mpr (sosRank_le_of_isExactSoS hex)).trans hd

end MainSQFTheorems

/-! ### 4. Concrete `Fin 4` / `k = 2` Witnesses -/

section Witnesses

/-- Active `Fin 4` / `k = 2` witness activating the `2 ≤ k` and `2 * k ≤ |σ| + 1` regime:
`sqfPoly (Fin 4) 2` belongs to `IsHypercubeIdealSOS d` for some
`d ≤ sqfLowerApproxConst * √8 * log 4`. -/
theorem exists_isHypercubeIdealSOS_sqfPoly_fin_four_two :
    ∃ d : ℕ,
      (d : ℝ) ≤ sqfLowerApproxConst * Real.sqrt 8 * Real.log 4 ∧
      IsHypercubeIdealSOS d (sqfPoly (Fin 4) 2) := by
  obtain ⟨d, hd, hsos⟩ := sqf_isHypercubeIdealSOS_all_k (σ := Fin 4) (k := 2)
    (by decide) (by decide)
  refine ⟨d, ?_, hsos⟩
  simpa [show ((4 : ℝ) * (2 : ℝ)) = 8 by norm_num] using hd

/-- Degree-`0` refutation witness on `Fin 4` at `k = 2`: `sqfPoly (Fin 4) 2` does not belong to
`IsHypercubeIdealSOS 0`, showing strictly positive hierarchy degree is required. -/
theorem not_isHypercubeIdealSOS_zero_sqfPoly_fin_four_two :
    ¬ IsHypercubeIdealSOS 0 (sqfPoly (Fin 4) 2) := by
  rw [isHypercubeIdealSOS_iff]
  rintro ⟨s₀, r, hs₀, hr, heq⟩
  have hrC : ∀ i : Fin 4, r i = C ((r i).coeff 0) := fun i ↦
    totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (by simpa using hr i))
  let x₁ : Fin 4 → ℝ := ![(1 : ℝ), 1 / 2, 0, 0]
  let x₂ : Fin 4 → ℝ := ![(0 : ℝ), 2, 0, 0]
  have hev₁ := congrArg (eval x₁) heq
  have hev₂ := congrArg (eval x₂) heq
  have hs₁ := hs₀.eval_nonneg x₁
  have hs₂ := hs₀.eval_nonneg x₂
  rw [Fin.sum_univ_four, hrC 0, hrC 1, hrC 2, hrC 3] at hev₁ hev₂
  simp only [x₁, x₂, eval_sqfPoly, Fin.sum_univ_four, map_add, map_mul, map_sub, map_pow,
    eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev₁ hev₂
  norm_num at hev₁ hev₂
  linarith

end Witnesses

end Papers.arxiv_2107_04100
