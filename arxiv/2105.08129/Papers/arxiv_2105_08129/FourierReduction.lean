module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Solomyak, "Fourier decay for
   homogeneous self-affine measures", arXiv:2105.08129, https://arxiv.org/abs/2105.08129, DOI:
   https://doi.org/10.4171/jfg/119. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08129.SelfAffineMeasure
public import Papers.arxiv_2105_08129.ErdosKahane

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier Scale Truncation, Bernoulli Reduction, and Proposition 2.2

This module formalizes the elementary exponential-sum inequality, the dyadic-style scale truncation
of the infinite Fourier product, Proposition 2.2 for self-affine Bernoulli convolutions outside the
exceptional set, and the reduction from general affinely irreducible digit sets to Bernoulli
convolutions on coordinate subspaces from §2 of `arXiv:2105.08129`:

1. **Elementary exponential-sum bound** (Lemma 2.1):
   `abs_cos_pi_mul_le_one_sub_pi_mul_distToInt_sq` and `norm_sum_prob_expChar_le_one_sub`.
2. **Scale truncation** (`\eqref{eq2}`): `truncationScale`, `truncatedFreq`, the sup-norm
   sandwich `1 ≤ ‖(truncatedFreq θ ξ).ofLp‖ ≤ b₂` and `‖ξ.ofLp‖ ≤ b₂ ^ (truncationScale θ ξ + 1)`,
   and the finite-product Fourier bounds `norm_fourierMeasure_diagSelfAffineMeasure_le_prod_Icc` and
   `norm_fourierMeasure_diagSelfAffineMeasure_le_truncation`.
3. **Proposition 2.2**: `bernoulliDecayExponent` and
   `bernoulliSelfAffineMeasure_mem_powerFourierDecayWith_of_not_mem_exceptionalSetH`, proving
   $\mu(\boldsymbol{\theta}, \mathbf{p}) \in \mathscr{D}_d(\alpha)$ for
   $\boldsymbol{\theta} \in H \setminus \mathcal{E}_H(\delta, \rho)$.
4. **General digit-set reduction** (`\eqref{eq-decay3}`):
   `diagSelfAffineMeasure_mem_powerFourierDecayWith_of_subspace_nonexceptional`, deducing
   $\mu(\boldsymbol{\theta}, \mathcal{D}, \mathbf{p}) \in \mathscr{D}_d(\alpha)$ for any
   affinely irreducible digit set $\mathcal{D}$ whenever every coordinate restriction of
   $\boldsymbol{\theta}$ avoids the corresponding subspace exceptional set.

## Main declarations

* `Papers.arxiv_2105_08129.abs_cos_pi_mul_le_one_sub_pi_mul_distToInt_sq`,
  `Papers.arxiv_2105_08129.norm_sum_prob_expChar_le_one_sub`
* `Papers.arxiv_2105_08129.truncationScale`,
  `Papers.arxiv_2105_08129.truncatedFreq`,
  `Papers.arxiv_2105_08129.one_le_supNorm_truncatedFreq`,
  `Papers.arxiv_2105_08129.supNorm_truncatedFreq_le`,
  `Papers.arxiv_2105_08129.supNorm_le_pow_truncationScale_succ`,
  `Papers.arxiv_2105_08129.norm_fourierMeasure_diagSelfAffineMeasure_le_prod_Icc`,
  `Papers.arxiv_2105_08129.norm_fourierMeasure_diagSelfAffineMeasure_le_truncation`
* `Papers.arxiv_2105_08129.bernoulliDecayExponent`,
  `Papers.arxiv_2105_08129.bernoulliDecayExponent_pos`,
  `Papers.arxiv_2105_08129.exceptionalSetH_mono`,
  `bernoulliSelfAffineMeasure_mem_powerFourierDecayWith_of_not_mem_exceptionalSetH`,
  `diagSelfAffineMeasure_mem_powerFourierDecayWith_of_subspace_nonexceptional`

## Source correspondence

Read against `SAF13.tex` (`arXiv:2105.08129`):
* §2 lines 400–414 (Lemma 2.1):
  `abs_cos_pi_mul_le_one_sub_pi_mul_distToInt_sq`, `norm_sum_prob_expChar_le_one_sub`.
* §2 lines 420–423 (scale truncation `\eqref{eq2}`):
  `truncationScale`, `truncatedFreq`, `one_le_supNorm_truncatedFreq`,
  `supNorm_truncatedFreq_le`, `supNorm_le_pow_truncationScale_succ`,
  `norm_fourierMeasure_diagSelfAffineMeasure_le_prod_Icc`,
  `norm_fourierMeasure_diagSelfAffineMeasure_le_truncation`.
* §2 lines 488–521 (Proposition 2.2):
  `bernoulliDecayExponent`, `bernoulliDecayExponent_pos`,
  `bernoulliSelfAffineMeasure_mem_powerFourierDecayWith_of_not_mem_exceptionalSetH`.
* §2 lines 425–446 (reduction of general digit sets to $\mathcal{D} = \{0, (1, \dots, 1)\}$ on
  coordinate subspaces `\eqref{eq-decay3}`):
  `diagSelfAffineMeasure_mem_powerFourierDecayWith_of_subspace_nonexceptional`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_08129

open Filter Finset Matrix MeasureTheory Set
open scoped Topology

/-! ### Elementary trigonometric bound and Lemma 2.1 -/

section ElementaryInequality

private lemma abs_cos_add_int_mul_pi (y : ℝ) (k : ℤ) :
    |Real.cos (y + (k : ℝ) * Real.pi)| = |Real.cos y| := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [show y + ((n : ℝ) + 1) * Real.pi = (y + (n : ℝ) * Real.pi) + Real.pi by ring,
      Real.cos_add_pi, abs_neg]
    simpa using ih
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one,
      show y + (-(n : ℝ) - 1) * Real.pi = (y + (-(n : ℝ)) * Real.pi) - Real.pi by ring,
      Real.cos_sub_pi, abs_neg]
    simpa using ih

/-- Elementary quadratic bound `|cos(π x)| ≤ 1 - π · dist(x, ℤ)^2` (`SAF13.tex:413`). -/
lemma abs_cos_pi_mul_le_one_sub_pi_mul_distToInt_sq (x : ℝ) :
    |Real.cos (Real.pi * x)| ≤ 1 - Real.pi * (Real.distToInt x) ^ 2 := by
  let k : ℤ := round x
  let u : ℝ := x - (k : ℝ)
  have hu_abs : |u| = Real.distToInt x := (Real.distToInt_def x).symm
  have hu_le : |u| ≤ 1 / 2 := hu_abs ▸ Real.distToInt_le_half x
  have hcos_eq : |Real.cos (Real.pi * x)| = Real.cos (Real.pi * |u|) := by
    have hsplit : Real.pi * x = Real.pi * u + (k : ℝ) * Real.pi := by dsimp [u]; ring
    rw [hsplit, abs_cos_add_int_mul_pi, ← Real.cos_abs (Real.pi * u),
      abs_mul, abs_of_pos Real.pi_pos]
    have ht_nonneg : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_pos.le (abs_nonneg u)
    have ht_le : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ht_nonneg], ht_le⟩)
  rw [hcos_eq, ← hu_abs]
  rcases eq_or_lt_of_le (abs_nonneg u) with hu0 | hu_pos
  · rw [← hu0]; simp
  · let y : ℝ := Real.pi * |u| / 2
    have hy_pos : 0 < y := by dsimp [y]; positivity
    have hy_le_one : y ≤ 1 := by
      have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
      dsimp [y]; nlinarith
    have hy_cube_le : y ^ 3 ≤ y := by nlinarith [sq_nonneg y]
    have hsin_gt : y - y ^ 3 / 6 < Real.sin y := Real.sin_gt_sub_cube hy_pos
    have hy_sub_nonneg : 0 ≤ y - y ^ 3 / 6 := by linarith
    have hsq_le : (y - y ^ 3 / 6) ^ 2 ≤ Real.sin y ^ 2 := by nlinarith
    have hcos_double : Real.cos (Real.pi * |u|) = 1 - 2 * Real.sin y ^ 2 := by
      have h2y : Real.pi * |u| = 2 * y := by dsimp [y]; ring
      rw [h2y, Real.cos_two_mul', Real.cos_sq']; ring
    have hpi3 : (3 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hpoly : Real.pi * |u| ^ 2 ≤ 2 * (y - y ^ 3 / 6) ^ 2 := by
      have hy_ge : (5 / 6 : ℝ) * y ≤ y - y ^ 3 / 6 := by linarith
      have hsq_ge : ((5 / 6 : ℝ) * y) ^ 2 ≤ (y - y ^ 3 / 6) ^ 2 := by nlinarith
      have hy_sq : y ^ 2 = Real.pi ^ 2 * |u| ^ 2 / 4 := by dsimp [y]; ring
      nlinarith [sq_nonneg |u|, sq_nonneg (Real.pi - 3)]
    linarith

private lemma norm_one_add_exp_neg_two_pi_mul_I (x : ℝ) :
    ‖(1 : ℂ) + Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ))‖ =
      2 * |Real.cos (Real.pi * x)| := by
  have heuler : (1 : ℂ) + Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ)) =
      2 * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) * Complex.I) *
        ((Real.cos (Real.pi * x) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_cos, Complex.cos, mul_div, mul_add, mul_assoc, ← Complex.exp_add]
    have h1 : -(Real.pi : ℂ) * ((x : ℂ) * Complex.I) +
        ((Real.pi * x : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
    have h2 : -(Real.pi : ℂ) * ((x : ℂ) * Complex.I) +
        -((Real.pi * x : ℝ) : ℂ) * Complex.I =
        -(2 * ((Real.pi : ℂ) * Complex.I)) * (x : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.exp_zero]; ring
  rw [heuler, norm_mul, norm_mul,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show -(Real.pi : ℂ) * (x : ℂ) * Complex.I =
      ((-(Real.pi * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_two_term_exp_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ))‖ ≤
      a + b - 2 * Real.pi * min a b * (Real.distToInt x) ^ 2 := by
  have hcase : ∀ {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u) (y : ℝ),
      ‖(u : ℂ) + (v : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (y : ℂ))‖ ≤
        u + v - 2 * Real.pi * v * (Real.distToInt y) ^ 2 := by
    intro u v _ hv hvu y
    let z : ℂ := Complex.exp (-(2 * Real.pi * Complex.I) * (y : ℂ))
    have hsplit : (u : ℂ) + (v : ℂ) * z = ((u - v : ℝ) : ℂ) + (v : ℂ) * ((1 : ℂ) + z) := by
      push_cast; ring
    rw [hsplit]
    calc ‖((u - v : ℝ) : ℂ) + (v : ℂ) * ((1 : ℂ) + z)‖
        ≤ ‖((u - v : ℝ) : ℂ)‖ + ‖(v : ℂ) * ((1 : ℂ) + z)‖ := norm_add_le _ _
      _ = (u - v) + v * (2 * |Real.cos (Real.pi * y)|) := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr hvu), abs_of_nonneg hv,
            norm_one_add_exp_neg_two_pi_mul_I]
      _ ≤ (u - v) + v * (2 * (1 - Real.pi * (Real.distToInt y) ^ 2)) := by
          gcongr
          exact abs_cos_pi_mul_le_one_sub_pi_mul_distToInt_sq y
      _ = u + v - 2 * Real.pi * v * (Real.distToInt y) ^ 2 := by ring
  rcases le_total b a with hba | hab
  · rw [min_eq_right hba]
    exact hcase ha hb hba x
  · rw [min_eq_left hab]
    have hrot :
        ‖(a : ℂ) + (b : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ))‖ =
          ‖(b : ℂ) + (a : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((-x : ℝ) : ℂ))‖ := by
      have hunit : ‖Complex.exp ((2 * Real.pi * Complex.I) * (x : ℂ))‖ = 1 := by
        rw [show (2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) =
          ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      calc ‖(a : ℂ) + (b : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ))‖
          = ‖((a : ℂ) + (b : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (x : ℂ))) *
              Complex.exp ((2 * Real.pi * Complex.I) * (x : ℂ))‖ := by rw [norm_mul, hunit, mul_one]
        _ = ‖(b : ℂ) + (a : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((-x : ℝ) : ℂ))‖ := by
            congr 1
            have hexp0 : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = 1 := by
              rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (x : ℂ) +
                2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = 0 by ring, Complex.exp_zero]
            rw [add_mul, mul_assoc (b : ℂ), ← Complex.exp_add, hexp0, mul_one, add_comm]
            congr 3
            push_cast; ring
    have hdist_neg : Real.distToInt (-x) = Real.distToInt x := by
      have h0 : (0 : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨0, Int.cast_zero⟩
      rw [Real.distToInt_eq_infDist, Real.distToInt_eq_infDist]
      refine le_antisymm ?_ ?_
      · refine (Metric.le_infDist ⟨0, h0⟩).mpr ?_
        rintro _ ⟨z, rfl⟩
        have hmem : ((-z : ℤ) : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨-z, rfl⟩
        calc Metric.infDist (-x) (Set.range (Int.cast : ℤ → ℝ))
            ≤ dist (-x) ((-z : ℤ) : ℝ) := Metric.infDist_le_dist_of_mem hmem
          _ = dist x (z : ℝ) := by
              rw [Real.dist_eq, Real.dist_eq, Int.cast_neg, neg_sub_neg, abs_sub_comm]
      · refine (Metric.le_infDist ⟨0, h0⟩).mpr ?_
        rintro _ ⟨z, rfl⟩
        have hmem : ((-z : ℤ) : ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := ⟨-z, rfl⟩
        calc Metric.infDist x (Set.range (Int.cast : ℤ → ℝ))
            ≤ dist x ((-z : ℤ) : ℝ) := Metric.infDist_le_dist_of_mem hmem
          _ = dist (-x) (z : ℝ) := by
              rw [Real.dist_eq, Real.dist_eq, Int.cast_neg, sub_neg_eq_add, neg_sub_left, abs_neg]
              ring_nf
    rw [hrot, ← hdist_neg]
    linarith [hcase hb ha hab (-x)]

/-- **Lemma 2.1 (`\label{elem}`, `SAF13.tex:400-405`)**: if $\mathbf{p} > 0$ is a probability
vector with $\min_j p_j \ge \varepsilon$ and $\alpha_{j_0} = 0$, then for every $k \le m$,
$\left|\sum_{j=1}^m p_j e^{-2\pi i \alpha_j}\right| \le 1 - 2\pi\varepsilon \|\alpha_k\|^2$. -/
theorem norm_sum_prob_expChar_le_one_sub {m : ℕ} {p : Fin m → ℝ} {α : Fin m → ℝ}
    (hp : IsPosProbVec p) {ε : ℝ} (hε : ∀ j, ε ≤ p j)
    {j₀ : Fin m} (hα₀ : α j₀ = 0) (k : Fin m) :
    ‖∑ j : Fin m, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α j : ℂ))‖ ≤
      1 - 2 * Real.pi * ε * (Real.distToInt (α k)) ^ 2 := by
  have hexp_norm : ∀ j : Fin m,
      ‖(p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α j : ℂ))‖ = p j := fun j ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp.pos j),
      show -(2 * (Real.pi : ℂ) * Complex.I) * (α j : ℂ) =
        ((-(2 * Real.pi * α j) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hkj : k = j₀
  · subst hkj
    rw [hα₀, Real.distToInt_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
    calc ‖∑ j : Fin m, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α j : ℂ))‖
        ≤ ∑ j : Fin m, ‖(p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α j : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ j : Fin m, p j := Finset.sum_congr rfl fun j _ ↦ hexp_norm j
      _ = 1 := hp.isProbVec.sum_eq_one
  · let rest : Finset (Fin m) := (Finset.univ.erase j₀).erase k
    have hj₀_mem : j₀ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ j₀
    have hk_mem : k ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
    have hsum_split :
        (∑ j : Fin m, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α j : ℂ))) =
          ((p j₀ : ℂ) + (p k : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α k : ℂ))) +
            ∑ j ∈ rest, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α j : ℂ)) := by
      rw [← Finset.add_sum_erase Finset.univ _ hj₀_mem,
        ← Finset.add_sum_erase (Finset.univ.erase j₀) _ hk_mem]
      simp only [hα₀, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, add_assoc]
      rfl
    have hp_rest : ∑ j ∈ rest, p j = 1 - p j₀ - p k := by
      have hp_split : ∑ j : Fin m, p j = p j₀ + (p k + ∑ j ∈ rest, p j) := by
        rw [← Finset.add_sum_erase Finset.univ p hj₀_mem,
          ← Finset.add_sum_erase (Finset.univ.erase j₀) p hk_mem]
      linarith [hp.isProbVec.sum_eq_one]
    have hrest_norm :
        ‖∑ j ∈ rest, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α j : ℂ))‖ ≤
          1 - p j₀ - p k := by
      calc ‖∑ j ∈ rest, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α j : ℂ))‖
          ≤ ∑ j ∈ rest, ‖(p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α j : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ j ∈ rest, p j := Finset.sum_congr rfl fun j _ ↦ hexp_norm j
        _ = 1 - p j₀ - p k := hp_rest
    have hpair := norm_two_term_exp_le (hp.isProbVec.nonneg j₀) (hp.isProbVec.nonneg k) (α k)
    have hmin_ge : ε ≤ min (p j₀) (p k) := le_min (hε j₀) (hε k)
    have hpair' :
        ‖(p j₀ : ℂ) + (p k : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α k : ℂ))‖ ≤
          p j₀ + p k - 2 * Real.pi * ε * (Real.distToInt (α k)) ^ 2 := by
      have hmul : 2 * Real.pi * ε * (Real.distToInt (α k)) ^ 2 ≤
          2 * Real.pi * min (p j₀) (p k) * (Real.distToInt (α k)) ^ 2 := by
        gcongr
      linarith
    rw [hsum_split]
    calc ‖((p j₀ : ℂ) + (p k : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α k : ℂ))) +
            ∑ j ∈ rest, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α j : ℂ))‖
        ≤ ‖(p j₀ : ℂ) + (p k : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α k : ℂ))‖ +
            ‖∑ j ∈ rest, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * (α j : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ (p j₀ + p k - 2 * Real.pi * ε * (Real.distToInt (α k)) ^ 2) + (1 - p j₀ - p k) :=
          add_le_add hpair' hrest_norm
      _ = 1 - 2 * Real.pi * ε * (Real.distToInt (α k)) ^ 2 := by ring

end ElementaryInequality

/-! ### Scale truncation of the infinite Fourier product -/

section ScaleTruncation

lemma exists_truncationScale {d : ℕ} {θ : Fin d → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ j, 1 < |θ j|) (hξ : 1 ≤ ‖ξ.ofLp‖) :
    ∃ N : ℕ, ¬ (1 ≤ ‖(fun k : Fin d ↦ (θ k)⁻¹ ^ (N + 1) * ξ.ofLp k)‖) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, ?_⟩
    have h0 : ‖(fun k : Fin 0 ↦ (θ k)⁻¹ ^ (0 + 1) * ξ.ofLp k)‖ = 0 :=
      le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).mpr fun i ↦ Fin.elim0 i) (norm_nonneg _)
    linarith
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    let η : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ |θ j|
    have hη_gt : 1 < η := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hθ j
    have hη_pos : 0 < η := zero_lt_one.trans hη_gt
    have hlim : Tendsto (fun N : ℕ ↦ η⁻¹ ^ (N + 1) * ‖ξ.ofLp‖) atTop (𝓝 0) := by
      have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr hη_pos.le) (inv_lt_one_of_one_lt₀ hη_gt)
      simpa using (hgeom.comp (tendsto_add_atTop_nat 1)).mul_const ‖ξ.ofLp‖
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num))
    have hN_lt : η⁻¹ ^ (N + 1) * ‖ξ.ofLp‖ < 1 := by
      have h0 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
      linarith
    refine ⟨N, fun hge ↦ ?_⟩
    have hle : ‖(fun k : Fin d ↦ (θ k)⁻¹ ^ (N + 1) * ξ.ofLp k)‖ ≤ η⁻¹ ^ (N + 1) * ‖ξ.ofLp‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_inv]
      have hη_le : η ≤ |θ k| := Finset.inf'_le _ (Finset.mem_univ k)
      have hinv_le : |θ k|⁻¹ ≤ η⁻¹ :=
        (inv_le_inv₀ (zero_lt_one.trans (hθ k)) hη_pos).mpr hη_le
      calc |θ k|⁻¹ ^ (N + 1) * |ξ.ofLp k|
          ≤ η⁻¹ ^ (N + 1) * |ξ.ofLp k| :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinv_le _) (abs_nonneg _)
        _ ≤ η⁻¹ ^ (N + 1) * ‖ξ.ofLp‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm ξ.ofLp k) (by positivity)
    linarith

/-- The maximal scale $N(\xi) \ge 0$ such that $\|(A^t)^{N(\xi)} \xi\|_\infty \ge 1$ for
$A = \mathrm{diag}(\theta_1^{-1}, \dots, \theta_d^{-1})$ (`SAF13.tex:420`). -/
@[expose] def truncationScale {d : ℕ} (θ : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : ℕ := by
  classical
  exact if h : (∀ j, 1 < |θ j|) ∧ 1 ≤ ‖ξ.ofLp‖ then
    Nat.find (exists_truncationScale h.1 h.2)
  else 0

/-- The truncated frequency vector $\eta(\xi) = (A^t)^{N(\xi)} \xi$ with components
$\eta_k = \theta_k^{-N(\xi)} \xi_k$ (`SAF13.tex:420`). -/
@[expose] def truncatedFreq {d : ℕ} (θ : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k : Fin d ↦ (θ k)⁻¹ ^ (truncationScale θ ξ) * ξ.ofLp k

lemma truncatedFreq_apply {d : ℕ} (θ : Fin d → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (truncatedFreq θ ξ).ofLp k = (θ k)⁻¹ ^ (truncationScale θ ξ) * ξ.ofLp k := rfl

private lemma truncationScale_eq_find {d : ℕ} {θ : Fin d → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ j, 1 < |θ j|) (hξ : 1 ≤ ‖ξ.ofLp‖) :
    truncationScale θ ξ = Nat.find (exists_truncationScale hθ hξ) := by
  classical
  unfold truncationScale
  split_ifs with h
  · rfl
  · exact absurd ⟨hθ, hξ⟩ h

/-- Lower sup-norm bound `1 ≤ ‖η(ξ)‖_∞` (`SAF13.tex:420`). -/
theorem one_le_supNorm_truncatedFreq {d : ℕ} {θ : Fin d → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ j, 1 < |θ j|) (hξ : 1 ≤ ‖ξ.ofLp‖) :
    1 ≤ ‖(truncatedFreq θ ξ).ofLp‖ := by
  classical
  have hspec := truncationScale_eq_find hθ hξ
  rcases Nat.eq_zero_or_pos (truncationScale θ ξ) with h0 | hpos
  · have heq : (truncatedFreq θ ξ).ofLp = ξ.ofLp := by
      ext k
      simp [truncatedFreq_apply, h0]
    rwa [heq]
  · obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlt : M < Nat.find (exists_truncationScale hθ hξ) := by omega
    have hmin := Nat.find_min (exists_truncationScale hθ hξ) hlt
    push Not at hmin
    have heq : (truncatedFreq θ ξ).ofLp =
        fun k : Fin d ↦ (θ k)⁻¹ ^ (M + 1) * ξ.ofLp k := by
      ext k
      simp [truncatedFreq_apply, hM]
    rwa [heq]

/-- Upper sup-norm bound `‖η(ξ)‖_∞ ≤ b₂` (`SAF13.tex:432`). -/
theorem supNorm_truncatedFreq_le {d : ℕ} {θ : Fin d → ℝ} {ξ : EuclideanSpace ℝ (Fin d)}
    {b₂ : ℝ} (hθ : ∀ j, 1 < |θ j|) (hb₂ : ∀ j, |θ j| ≤ b₂) (hξ : 1 ≤ ‖ξ.ofLp‖) :
    ‖(truncatedFreq θ ξ).ofLp‖ ≤ b₂ := by
  classical
  have hspec := truncationScale_eq_find hθ hξ
  have hnot := Nat.find_spec (exists_truncationScale hθ hξ)
  rw [← hspec] at hnot
  push Not at hnot
  have hb₂_nonneg : 0 ≤ b₂ := (abs_nonneg _).trans (hb₂ ⟨0, by
    by_contra hd0
    have hd_eq : d = 0 := Nat.eq_zero_of_not_pos hd0
    subst hd_eq
    have h0 : ‖ξ.ofLp‖ = 0 :=
      le_antisymm ((pi_norm_le_iff_of_nonneg le_rfl).mpr fun i ↦ Fin.elim0 i) (norm_nonneg _)
    linarith⟩)
  refine (pi_norm_le_iff_of_nonneg hb₂_nonneg).mpr fun k ↦ ?_
  have hcoord_lt : |(θ k)⁻¹ ^ (truncationScale θ ξ + 1) * ξ.ofLp k| < 1 :=
    (norm_le_pi_norm (fun j : Fin d ↦ (θ j)⁻¹ ^ (truncationScale θ ξ + 1) * ξ.ofLp j) k).trans_lt
      hnot
  have hθk_pos : 0 < |θ k| := zero_lt_one.trans (hθ k)
  rw [pow_succ, mul_right_comm, abs_mul, abs_inv, mul_comm] at hcoord_lt
  have hmul_lt : |(truncatedFreq θ ξ).ofLp k| < |θ k| := by
    rw [truncatedFreq_apply]
    exact ((inv_mul_lt_iff₀ hθk_pos).mp hcoord_lt).trans_eq (mul_one _)
  rw [Real.norm_eq_abs]
  exact hmul_lt.le.trans (hb₂ k)

/-- Scale growth bound `‖ξ‖_∞ ≤ b₂ ^ (N(ξ) + 1)` (`SAF13.tex:513`). -/
theorem supNorm_le_pow_truncationScale_succ {d : ℕ} {θ : Fin d → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {b₂ : ℝ} (hθ : ∀ j, 1 < |θ j|) (hb₂ : ∀ j, |θ j| ≤ b₂)
    (hξ : 1 ≤ ‖ξ.ofLp‖) :
    ‖ξ.ofLp‖ ≤ b₂ ^ (truncationScale θ ξ + 1) := by
  classical
  have hspec := truncationScale_eq_find hθ hξ
  have hnot := Nat.find_spec (exists_truncationScale hθ hξ)
  rw [← hspec] at hnot
  push Not at hnot
  have hb₂_nonneg : 0 ≤ b₂ := zero_le_one.trans
    ((one_le_supNorm_truncatedFreq hθ hξ).trans (supNorm_truncatedFreq_le hθ hb₂ hξ))
  refine (pi_norm_le_iff_of_nonneg (pow_nonneg hb₂_nonneg _)).mpr fun k ↦ ?_
  have hcoord_lt : |(θ k)⁻¹ ^ (truncationScale θ ξ + 1) * ξ.ofLp k| < 1 :=
    (norm_le_pi_norm (fun j : Fin d ↦ (θ j)⁻¹ ^ (truncationScale θ ξ + 1) * ξ.ofLp j) k).trans_lt
      hnot
  have hpow_pos : 0 < |θ k| ^ (truncationScale θ ξ + 1) :=
    pow_pos (zero_lt_one.trans (hθ k)) _
  rw [abs_mul, abs_pow, abs_inv, inv_pow, inv_mul_lt_iff₀ hpow_pos, mul_one] at hcoord_lt
  rw [Real.norm_eq_abs]
  exact hcoord_lt.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hb₂ k) _)

private lemma prod_le_pow_of_nonneg_of_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hc : ∀ i ∈ s, f i ≤ c) :
    ∏ i ∈ s, f i ≤ c ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hc a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hc i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a s)).trans (hc a (Finset.mem_insert_self a s)))

/-- Finite-product bound obtained by truncating `\eqref{eq1}` at any scale `N : ℕ` and
reindexing `m = N - n` for `n ∈ {1, ..., N}` (`SAF13.tex:422, 429`). -/
theorem norm_fourierMeasure_diagSelfAffineMeasure_le_prod_Icc {d m : ℕ} {θ : Fin d → ℝ}
    (hθ : ∀ j, 1 < |θ j|) (a : Fin m → EuclideanSpace ℝ (Fin d)) {p : Fin m → ℝ}
    (hp : IsProbVec p) (ξ : EuclideanSpace ℝ (Fin d)) (N : ℕ) :
    ‖fourierMeasure (diagSelfAffineMeasure θ a p) ξ‖ ≤
      ∏ n ∈ Finset.Icc 1 N,
        ‖∑ j : Fin m, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
          ((∑ k : Fin d, ((θ k)⁻¹ ^ N * ξ.ofLp k) * θ k ^ n * (a j).ofLp k : ℝ) : ℂ))‖ := by
  have hA : IsLinearContraction (diagInvMatrix θ) := isLinearContraction_diagInvMatrix hθ
  have hlim : Tendsto
      (fun M : ℕ ↦ ‖∏ r ∈ Finset.range M,
        ∑ j : Fin m, (p j : ℂ) *
          expChar ξ (((toEuclideanCLM (diagInvMatrix θ)) ^ r) (a j))‖)
      atTop (𝓝 ‖fourierMeasure (diagSelfAffineMeasure θ a p) ξ‖) :=
    continuous_norm.continuousAt.tendsto.comp
      (tendsto_fourierMeasure_selfAffineMeasure hA a p hp ξ)
  have hstep_le : ∀ r : ℕ,
      ‖∑ j : Fin m, (p j : ℂ) *
        expChar ξ (((toEuclideanCLM (diagInvMatrix θ)) ^ r) (a j))‖ ≤ 1 := fun r ↦ by
    calc ‖∑ j : Fin m, (p j : ℂ) *
            expChar ξ (((toEuclideanCLM (diagInvMatrix θ)) ^ r) (a j))‖
        ≤ ∑ j : Fin m, ‖(p j : ℂ) *
            expChar ξ (((toEuclideanCLM (diagInvMatrix θ)) ^ r) (a j))‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, p j := Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg j),
            norm_expChar, mul_one]
      _ = 1 := hp.sum_eq_one
  have hhead_eq :
      ‖∏ r ∈ Finset.range N,
        ∑ j : Fin m, (p j : ℂ) *
          expChar ξ (((toEuclideanCLM (diagInvMatrix θ)) ^ r) (a j))‖ =
      ∏ n ∈ Finset.Icc 1 N,
        ‖∑ j : Fin m, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
          ((∑ k : Fin d, ((θ k)⁻¹ ^ N * ξ.ofLp k) * θ k ^ n * (a j).ofLp k : ℝ) : ℂ))‖ := by
    rw [norm_prod]
    refine Finset.prod_bij (fun (r : ℕ) _ ↦ N - r)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hr; omega, Nat.sub_le N r⟩)
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have := Finset.mem_range.mp hr₁; have := Finset.mem_range.mp hr₂; omega)
      (fun n hn ↦ ⟨N - n, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hn; omega),
        by have := Finset.mem_Icc.mp hn; omega⟩)
      (fun r hr ↦ ?_)
    have hr_lt : r < N := Finset.mem_range.mp hr
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    have hpow_diag : (diagInvMatrix θ) ^ r = Matrix.diagonal fun k : Fin d ↦ ((θ k)⁻¹) ^ r := by
      rw [diagInvMatrix_def, Matrix.diagonal_pow]; rfl
    rw [expChar_def, ← toEuclideanCLM_pow, toEuclideanCLM_apply, hpow_diag,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    congr 2
    refine congrArg (fun x : ℝ ↦ (x : ℂ)) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hθk_ne : θ k ≠ 0 := fun h0 ↦ by have h1 := hθ k; rw [h0, abs_zero] at h1; linarith
    have hpow_cancel : (θ k)⁻¹ ^ N * θ k ^ (N - r) = (θ k)⁻¹ ^ r := by
      calc (θ k)⁻¹ ^ N * θ k ^ (N - r)
          = (θ k)⁻¹ ^ (r + (N - r)) * θ k ^ (N - r) := by
              rw [Nat.add_sub_of_le hr_lt.le]
        _ = (θ k)⁻¹ ^ r * ((θ k)⁻¹ * θ k) ^ (N - r) := by
              rw [pow_add, mul_assoc, ← mul_pow]
        _ = (θ k)⁻¹ ^ r := by
              rw [inv_mul_cancel₀ hθk_ne, one_pow, mul_one]
    simp only [Matrix.mulVec_diagonal, star_trivial]
    calc (θ k)⁻¹ ^ r * (a j).ofLp k * ξ.ofLp k
        = ((θ k)⁻¹ ^ N * θ k ^ (N - r)) * (a j).ofLp k * ξ.ofLp k := by rw [hpow_cancel]
      _ = ((θ k)⁻¹ ^ N * ξ.ofLp k) * θ k ^ (N - r) * (a j).ofLp k := by ring
  refine le_of_tendsto hlim (eventually_atTop.mpr ⟨N, fun M hMN ↦ ?_⟩)
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hMN
  rw [Finset.prod_range_add, norm_mul, hhead_eq]
  have htail_le :
      ‖∏ x ∈ Finset.range K,
        ∑ j : Fin m, (p j : ℂ) *
          expChar ξ (((toEuclideanCLM (diagInvMatrix θ)) ^ (N + x)) (a j))‖ ≤ 1 := by
    rw [norm_prod]
    exact (prod_le_pow_of_nonneg_of_le (Finset.range K) (fun _ _ ↦ norm_nonneg _)
      fun x _ ↦ hstep_le (N + x)).trans_eq (one_pow _)
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) htail_le

/-- Scale-truncated product bound `\eqref{eq2}` at `N = truncationScale θ ξ` (`SAF13.tex:422`). -/
theorem norm_fourierMeasure_diagSelfAffineMeasure_le_truncation {d m : ℕ} {θ : Fin d → ℝ}
    (hθ : ∀ j, 1 < |θ j|) (a : Fin m → EuclideanSpace ℝ (Fin d)) {p : Fin m → ℝ}
    (hp : IsProbVec p) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fourierMeasure (diagSelfAffineMeasure θ a p) ξ‖ ≤
      ∏ n ∈ Finset.Icc 1 (truncationScale θ ξ),
        ‖∑ j : Fin m, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
          ((∑ k : Fin d, (truncatedFreq θ ξ).ofLp k * θ k ^ n * (a j).ofLp k : ℝ) : ℂ))‖ :=
  norm_fourierMeasure_diagSelfAffineMeasure_le_prod_Icc hθ a hp ξ (truncationScale θ ξ)

end ScaleTruncation

/-! ### Proposition 2.2: power Fourier decay for Bernoulli convolutions -/

section PropositionTwoTwo

/-- Explicit power Fourier decay exponent
$\alpha = -\delta \log \max(1 - 2\pi\varepsilon \rho^2, 1/2) / \log b_2$ from Proposition 2.2
(`SAF13.tex:520`). -/
@[expose] def bernoulliDecayExponent (b₂ ε δ ρ : ℝ) : ℝ :=
  -(δ * Real.log (max (1 - 2 * Real.pi * ε * ρ ^ 2) (1 / 2))) / Real.log b₂

lemma bernoulliDecayExponent_pos {b₂ ε δ ρ : ℝ} (hb₂ : 1 < b₂) (hε : 0 < ε) (hδ : 0 < δ)
    (hρ : 0 < ρ) : 0 < bernoulliDecayExponent b₂ ε δ ρ := by
  let q : ℝ := max (1 - 2 * Real.pi * ε * ρ ^ 2) (1 / 2)
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hterm_pos : 0 < 2 * Real.pi * ε * ρ ^ 2 := by positivity
  have hq_lt_one : q < 1 := max_lt (by linarith) (by norm_num)
  have hlog_q : Real.log q < 0 := Real.log_neg hq_pos hq_lt_one
  have hlog_b₂ : 0 < Real.log b₂ := Real.log_pos hb₂
  dsimp [bernoulliDecayExponent]
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hδ hlog_q)) hlog_b₂

/-- Monotonicity of the exceptional set $\mathcal{E}_H(\delta, \rho)$ in $\delta$ and $\rho$. -/
lemma exceptionalSetH_mono {d : ℕ} {b₁ b₂ c₁ δ₁ δ₂ ρ₁ ρ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hρ : ρ₁ ≤ ρ₂) :
    exceptionalSetH d b₁ b₂ c₁ δ₁ ρ₁ ⊆ exceptionalSetH d b₁ b₂ c₁ δ₂ ρ₂ := by
  intro θ hθ
  rw [mem_exceptionalSetH_iff] at hθ ⊢
  intro N₀
  obtain ⟨N, hN, hbad⟩ := hθ N₀
  refine ⟨N, hN, ?_⟩
  rw [mem_badSetAtScale_iff] at hbad ⊢
  rcases hbad with ⟨hH, η, h1, hb2, hcard⟩
  refine ⟨hH, η, h1, hb2, ?_⟩
  have hsub :
      ((Finset.Icc 1 N).filter fun n ↦ Real.distToInt (∑ k : Fin d, η k * θ k ^ n) < ρ₁) ⊆
        (Finset.Icc 1 N).filter fun n ↦ Real.distToInt (∑ k : Fin d, η k * θ k ^ n) < ρ₂ := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.trans_le hρ⟩
  have hcard_le :
      (((Finset.Icc 1 N).filter fun n ↦
        Real.distToInt (∑ k : Fin d, η k * θ k ^ n) < ρ₁).card : ℝ) ≤
      (((Finset.Icc 1 N).filter fun n ↦
        Real.distToInt (∑ k : Fin d, η k * θ k ^ n) < ρ₂).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hmul_le : (1 - δ₂) * (N : ℝ) ≤ (1 - δ₁) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)
  linarith

private lemma tail_rpow_le_const_mul_norm_rpow_neg {b₂ ε δ ρ C_scale : ℝ}
    (hb₂ : 1 < b₂) (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) (hC_pos : 0 < C_scale)
    {normξ : ℝ} (hnormξ_pos : 0 < normξ) {N : ℕ}
    (hscale : C_scale * normξ ≤ b₂ ^ (N + 1)) :
    (max (1 - 2 * Real.pi * ε * ρ ^ 2) (1 / 2)) ^ (δ * (N : ℝ)) ≤
      (Real.exp (-δ * Real.log (max (1 - 2 * Real.pi * ε * ρ ^ 2) (1 / 2))) *
        C_scale ^ (-bernoulliDecayExponent b₂ ε δ ρ)) *
        normξ ^ (-bernoulliDecayExponent b₂ ε δ ρ) := by
  let q : ℝ := max (1 - 2 * Real.pi * ε * ρ ^ 2) (1 / 2)
  let α : ℝ := bernoulliDecayExponent b₂ ε δ ρ
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hterm_pos : 0 < 2 * Real.pi * ε * ρ ^ 2 := by positivity
  have hq_lt_one : q < 1 := max_lt (by linarith) (by norm_num)
  have hlog_q_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt_one
  have hlog_b₂_pos : 0 < Real.log b₂ := Real.log_pos hb₂
  have hlog_le : Real.log (C_scale * normξ) ≤ (N + 1 : ℝ) * Real.log b₂ := by
    have h1 := Real.log_le_log (mul_pos hC_pos hnormξ_pos) hscale
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
  have hN_ge : Real.log (C_scale * normξ) / Real.log b₂ - 1 ≤ (N : ℝ) := by
    have hdiv := (div_le_iff₀ hlog_b₂_pos).mpr hlog_le
    linarith
  have hexp_le : δ * (N : ℝ) * Real.log q ≤
      (-α) * Real.log (C_scale * normξ) - δ * Real.log q := by
    have hneg_factor : δ * Real.log q < 0 := mul_neg_of_pos_of_neg hδ hlog_q_neg
    have hmul := mul_le_mul_of_nonpos_right hN_ge hneg_factor.le
    have hid : δ * (Real.log (C_scale * normξ) / Real.log b₂ - 1) * Real.log q =
        (-α) * Real.log (C_scale * normξ) - δ * Real.log q := by
      dsimp [α, bernoulliDecayExponent, q]
      field_simp [hlog_b₂_pos.ne']
    linarith
  rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hC_pos, Real.rpow_def_of_pos hnormξ_pos,
    ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_mul hC_pos.ne' hnormξ_pos.ne'] at hexp_le
  linarith

/-- **Proposition 2.2 (`\label{prop-excep}`, `SAF13.tex:488-491`)**: for any $\rho, \delta > 0$
and $\boldsymbol{\theta} \in H \setminus \mathcal{E}_H(\delta, \rho)$, the self-affine Bernoulli
convolution $\mu(\boldsymbol{\theta}, \mathbf{p})$ belongs to $\mathscr{D}_d(\alpha)$ with
$\alpha = \mathrm{bernoulliDecayExponent}(b_2, \varepsilon, \delta, \rho) > 0$. -/
theorem bernoulliSelfAffineMeasure_mem_powerFourierDecayWith_of_not_mem_exceptionalSetH
    {d : ℕ} [NeZero d] {b₁ b₂ c₁ ε δ ρ : ℝ}
    (hb₁ : 1 < b₁) (hb₁b₂ : b₁ ≤ b₂)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ)
    {p : Fin 2 → ℝ} (hp : IsPosProbVec p) (hpε : ∀ i, ε ≤ p i)
    {θ : EuclideanSpace ℝ (Fin d)} (hθH : θ ∈ paramBox d b₁ b₂ c₁)
    (hθE : θ ∉ exceptionalSetH d b₁ b₂ c₁ δ ρ) :
    bernoulliSelfAffineMeasure θ.ofLp p ∈
      powerFourierDecayWith d (bernoulliDecayExponent b₂ ε δ ρ) := by
  have hθ_gt : ∀ j : Fin d, 1 < |θ.ofLp j| := fun j ↦ hb₁.trans_le (hθH.1 j).1
  have hθ_le : ∀ j : Fin d, |θ.ofLp j| ≤ b₂ := fun j ↦ (hθH.1 j).2
  have hb₂ : 1 < b₂ := hb₁.trans_le hb₁b₂
  have : IsProbabilityMeasure (bernoulliSelfAffineMeasure θ.ofLp p) :=
    isProbabilityMeasure_selfAffineMeasure (isLinearContraction_diagInvMatrix hθ_gt)
      (bernoulliDigits d) p hp.isProbVec
  rw [mem_exceptionalSetH_iff] at hθE
  push Not at hθE
  obtain ⟨N₀, hN₀⟩ := hθE
  let q : ℝ := max (1 - 2 * Real.pi * ε * ρ ^ 2) (1 / 2)
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let α : ℝ := bernoulliDecayExponent b₂ ε δ ρ
  have hα_pos : 0 < α := bernoulliDecayExponent_pos hb₂ hε hδ hρ
  let R : ℝ := b₂ ^ (N₀ + 2)
  have hR_pos : 0 < R := pow_pos (zero_lt_one.trans hb₂) _
  let C : ℝ := Real.exp (-δ * Real.log q) * (1 : ℝ) ^ (-α)
  refine mem_powerFourierDecayWith_of_supNorm_bound (C := C) (R := R) hα_pos hR_pos fun ξ hξR ↦ ?_
  have h1_le_R : 1 ≤ R := one_le_pow₀ hb₂.le
  have hξ_ge_one : 1 ≤ ‖ξ.ofLp‖ := h1_le_R.trans hξR
  let N : ℕ := truncationScale θ.ofLp ξ
  let η : EuclideanSpace ℝ (Fin d) := truncatedFreq θ.ofLp ξ
  have hξ_le_pow : ‖ξ.ofLp‖ ≤ b₂ ^ (N + 1) :=
    supNorm_le_pow_truncationScale_succ hθ_gt hθ_le hξ_ge_one
  have hN_ge : N₀ + 1 ≤ N := by
    have hpow_le : b₂ ^ (N₀ + 2) ≤ b₂ ^ (N + 1) := hξR.trans hξ_le_pow
    have hexp_le := (pow_le_pow_iff_right₀ hb₂).mp hpow_le
    omega
  have hnot_bad : θ ∉ badSetAtScale d b₁ b₂ c₁ δ ρ N := hN₀ N hN_ge
  rw [mem_badSetAtScale_iff] at hnot_bad
  push Not at hnot_bad
  have hcard_le := hnot_bad hθH η (one_le_supNorm_truncatedFreq hθ_gt hξ_ge_one)
    (supNorm_truncatedFreq_le hθ_gt hθ_le hξ_ge_one)
  let bad : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦
    Real.distToInt (∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n) < ρ
  let good : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦
    ¬ (Real.distToInt (∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n) < ρ)
  have hgood_card : δ * (N : ℝ) ≤ (good.card : ℝ) := by
    have hsum_card : bad.card + good.card = (Finset.Icc 1 N).card :=
      Finset.card_filter_add_card_filter_not _
    have hIcc_card : (Finset.Icc 1 N).card = N := by simp
    have hcast : (bad.card : ℝ) + (good.card : ℝ) = (N : ℝ) := by
      exact_mod_cast hsum_card.trans hIcc_card
    linarith
  have hprod_le :
      ‖fourierMeasure (bernoulliSelfAffineMeasure θ.ofLp p) ξ‖ ≤ q ^ good.card := by
    have htrunc := norm_fourierMeasure_diagSelfAffineMeasure_le_truncation
      hθ_gt (bernoulliDigits d) hp.isProbVec ξ
    have hfactor : ∀ n ∈ Finset.Icc 1 N,
        ‖∑ j : Fin 2, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
          ((∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n * (bernoulliDigits d j).ofLp k : ℝ) : ℂ))‖ ≤
          1 - 2 * Real.pi * ε *
            (Real.distToInt (∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n)) ^ 2 := fun n _ ↦ by
      let β : Fin 2 → ℝ := fun j ↦
        ∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n * (bernoulliDigits d j).ofLp k
      have h0 : β 0 = 0 := by
        change ∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n * (0 : EuclideanSpace ℝ (Fin d)).ofLp k = 0
        simp
      have h1 : β 1 = ∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n := by
        change ∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n *
          (WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))).ofLp k =
          ∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n
        simp
      simpa only [β, h1] using norm_sum_prob_expChar_le_one_sub (α := β) hp hpε h0 (1 : Fin 2)
    have hfactor_le_one : ∀ n ∈ Finset.Icc 1 N,
        ‖∑ j : Fin 2, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
          ((∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n * (bernoulliDigits d j).ofLp k : ℝ) : ℂ))‖ ≤ 1 :=
      fun n hn ↦ (hfactor n hn).trans (by
        have : 0 ≤ 2 * Real.pi * ε *
            (Real.distToInt (∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n)) ^ 2 := by positivity
        linarith)
    have hfactor_good : ∀ n ∈ good,
        ‖∑ j : Fin 2, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
          ((∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n * (bernoulliDigits d j).ofLp k : ℝ) :
            ℂ))‖ ≤ q := by
      intro n hn
      simp only [good, Finset.mem_filter, not_lt] at hn
      refine (hfactor n hn.1).trans ((le_max_left _ _).trans' ?_)
      have hsq : ρ ^ 2 ≤ (Real.distToInt (∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n)) ^ 2 :=
        pow_le_pow_left₀ hρ.le hn.2 2
      have hmul : 2 * Real.pi * ε * ρ ^ 2 ≤
          2 * Real.pi * ε * (Real.distToInt (∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n)) ^ 2 := by
        gcongr
      linarith
    let rest : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦
      ¬ ¬ (Real.distToInt (∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n) < ρ)
    calc ‖fourierMeasure (bernoulliSelfAffineMeasure θ.ofLp p) ξ‖
        ≤ ∏ n ∈ Finset.Icc 1 N,
            ‖∑ j : Fin 2, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
              ((∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n * (bernoulliDigits d j).ofLp k : ℝ) : ℂ))‖ :=
          htrunc
      _ = (∏ n ∈ good,
            ‖∑ j : Fin 2, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
              ((∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n * (bernoulliDigits d j).ofLp k : ℝ) : ℂ))‖) *
          (∏ n ∈ rest,
            ‖∑ j : Fin 2, (p j : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
              ((∑ k : Fin d, η.ofLp k * θ.ofLp k ^ n * (bernoulliDigits d j).ofLp k : ℝ) : ℂ))‖) :=
          (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
      _ ≤ q ^ good.card * (1 : ℝ) ^ rest.card :=
          mul_le_mul (prod_le_pow_of_nonneg_of_le good (fun _ _ ↦ norm_nonneg _) hfactor_good)
            (prod_le_pow_of_nonneg_of_le rest (fun _ _ ↦ norm_nonneg _)
              fun n hn ↦ hfactor_le_one n (Finset.mem_filter.mp hn).1)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            (pow_nonneg hq_pos.le _)
      _ = q ^ good.card := by simp
  have hpow_le_rpow : q ^ good.card ≤ q ^ (δ * (N : ℝ)) := by
    rw [← Real.rpow_natCast]
    have hterm_pos : 0 < 2 * Real.pi * ε * ρ ^ 2 := by positivity
    have hq_le_one : q ≤ 1 := max_le (by linarith) (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le_one hgood_card
  have htail := tail_rpow_le_const_mul_norm_rpow_neg hb₂ hε hδ hρ zero_lt_one
    (zero_lt_one.trans_le hξ_ge_one) (by simpa only [one_mul] using hξ_le_pow)
  exact hprod_le.trans (hpow_le_rpow.trans htail)

end PropositionTwoTwo

/-! ### General digit-set reduction to Bernoulli convolutions -/

section DigitSetReduction

private lemma two_le_of_isAffinelyIrreducible {d m : ℕ} [NeZero d] {θ : Fin d → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin d)}
    (hirr : IsAffinelyIrreducible (diagInvMatrix θ) a) : 2 ≤ m := by
  have hd_pos : 0 < d := NeZero.pos d
  let i₀ : Fin d := ⟨0, hd_pos⟩
  have hne_top : (⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    intro heq
    have hmem : EuclideanSpace.single i₀ (1 : ℝ) ∈
        ((⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [heq]; exact AffineSubspace.mem_top ℝ _ _
    simp at hmem
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hattr_empty : homSelfAffineAttractor (diagInvMatrix θ) a = ∅ := by
      ext x; simp [homSelfAffineAttractor_def]
    exact absurd (hirr ⊥ (hattr_empty ▸ Set.empty_subset _)) hne_top
  · by_contra hm_lt2
    have hm1 : m = 1 := by omega
    subst hm1
    let x₀ : EuclideanSpace ℝ (Fin d) :=
      ∑' n : ℕ, ((toEuclideanCLM (diagInvMatrix θ)) ^ n) (a 0)
    have hattr_sub : homSelfAffineAttractor (diagInvMatrix θ) a ⊆
        ((AffineSubspace.mk' x₀ ⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))) := by
      rintro _ ⟨ω, rfl⟩
      have hω : ω = fun _ ↦ 0 := funext fun n ↦ Fin.ext (by omega)
      have hcode : homSelfAffineCoding (diagInvMatrix θ) a ω = x₀ := by
        rw [homSelfAffineCoding_def]
        congr 1 with n
        simp [hω]
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq]
      exact hcode
    have htop := hirr (AffineSubspace.mk' x₀ ⊥) hattr_sub
    have hdir := congrArg AffineSubspace.direction htop
    rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at hdir
    have hsingle : EuclideanSpace.single i₀ (1 : ℝ) ∈
        (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := hdir.symm ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hsingle
    simp at hsingle

private lemma exists_coord_ne_zero_of_isCyclicFamily {d m : ℕ} {θ : Fin d → ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin d)}
    (hcyc : IsCyclicFamily (diagInvMatrix θ) a) (k : Fin d) :
    ∃ j : Fin m, (a j).ofLp k ≠ 0 := by
  by_contra hall
  push Not at hall
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    { carrier := {x | x.ofLp k = 0}
      add_mem' := fun hx hy ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢; rw [hx, hy, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c _ hx ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢; rw [hx, mul_zero] }
  have hspan_le : Submodule.span ℝ
      {x | ∃ (n : ℕ) (j : Fin m), x = ((toEuclideanCLM (diagInvMatrix θ)) ^ n) (a j)} ≤ H := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, j, rfl⟩
    change (((toEuclideanCLM (diagInvMatrix θ)) ^ n) (a j)).ofLp k = 0
    have hpow_diag : (diagInvMatrix θ) ^ n = Matrix.diagonal fun i : Fin d ↦ ((θ i)⁻¹) ^ n := by
      rw [diagInvMatrix_def, Matrix.diagonal_pow]; rfl
    rw [← toEuclideanCLM_pow, toEuclideanCLM_apply, hpow_diag, WithLp.ofLp_toLp,
      Matrix.mulVec_diagonal, hall j, mul_zero]
  rw [hcyc, top_le_iff] at hspan_le
  have hsingle : EuclideanSpace.single k (1 : ℝ) ∈ H := hspan_le ▸ Submodule.mem_top
  change (EuclideanSpace.single k (1 : ℝ)).ofLp k = 0 at hsingle
  simp at hsingle

private lemma norm_fourierMeasure_sub_const_eq {d m : ℕ} {θ : Fin d → ℝ}
    (hθ : ∀ j, 1 < |θ j|) (a : Fin m → EuclideanSpace ℝ (Fin d))
    (p : Fin m → ℝ) (c ξ : EuclideanSpace ℝ (Fin d)) :
    ‖fourierMeasure (diagSelfAffineMeasure θ a p) ξ‖ =
      ‖fourierMeasure (diagSelfAffineMeasure θ (fun j ↦ a j - c) p) ξ‖ := by
  have hB : IsLinearContraction (diagInvMatrix θ) := isLinearContraction_diagInvMatrix hθ
  let shift : EuclideanSpace ℝ (Fin d) := ∑' n : ℕ, ((toEuclideanCLM (diagInvMatrix θ)) ^ n) c
  have hsumm_c : Summable (fun n : ℕ ↦ ((toEuclideanCLM (diagInvMatrix θ)) ^ n) c) :=
    summable_homSelfAffineCoding hB (fun _ : Fin 1 ↦ c) (fun _ ↦ 0)
  have hmap : diagSelfAffineMeasure θ (fun j ↦ a j - c) p =
      (diagSelfAffineMeasure θ a p).map (· + (-shift)) := by
    change selfAffineMeasure (diagInvMatrix θ) (fun j ↦ a j - c) p =
      (selfAffineMeasure (diagInvMatrix θ) a p).map (· + (-shift))
    rw [selfAffineMeasure_def, selfAffineMeasure_def,
      Measure.map_map (measurable_add_const (-shift))
        (continuous_homSelfAffineCoding hB a).measurable]
    congr 1
    ext ω
    simp only [Function.comp_apply, homSelfAffineCoding_def]
    have hterm : (fun n : ℕ ↦ ((toEuclideanCLM (diagInvMatrix θ)) ^ n) (a (ω n) - c)) =
        fun n : ℕ ↦ ((toEuclideanCLM (diagInvMatrix θ)) ^ n) (a (ω n)) -
          ((toEuclideanCLM (diagInvMatrix θ)) ^ n) c := by
      funext n; exact map_sub _ _ _
    rw [hterm, (summable_homSelfAffineCoding hB a ω).tsum_sub hsumm_c]
    simp only [shift, sub_eq_add_neg]
  rw [hmap, fourierMeasure_map_add_const, norm_mul, norm_expChar, one_mul]

/-- **General digit-set reduction (`\eqref{eq-decay3}`, `SAF13.tex:425-446`)**: if for every
nonempty coordinate subset $S \subseteq \{1, \dots, d\}$, the restricted parameter tuple
$\boldsymbol{\theta}_S$ avoids the corresponding subspace exceptional set
$\mathcal{E}_{H_S}(\delta, \rho)$, then for every affinely irreducible digit set $\mathcal{D}$
and every probability vector $\mathbf{p}$ with $\min_j p_j \ge \varepsilon$, the homogeneous
self-affine measure $\mu(\boldsymbol{\theta}, \mathcal{D}, \mathbf{p})$ belongs to
$\mathscr{D}_d(\alpha)$ with $\alpha = \mathrm{bernoulliDecayExponent}(b_2, \varepsilon, \delta,
\rho)$. -/
theorem diagSelfAffineMeasure_mem_powerFourierDecayWith_of_subspace_nonexceptional
    {d m : ℕ} [NeZero d] {b₁ b₂ c₁ ε δ ρ : ℝ}
    (hb₁ : 1 < b₁) (hb₁b₂ : b₁ ≤ b₂)
    (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθH : θ ∈ paramBox d b₁ b₂ c₁)
    (hsub : ∀ S : Finset (Fin d), (hS : S.Nonempty) →
      WithLp.toLp 2 (θ.ofLp ∘ S.orderEmbOfFin rfl) ∉
        exceptionalSetH S.card b₁ b₂ c₁ δ ρ)
    {a : Fin m → EuclideanSpace ℝ (Fin d)}
    (hirr : IsAffinelyIrreducible (diagInvMatrix θ.ofLp) a)
    {p : Fin m → ℝ} (hp : IsPosProbVec p) (hpε : ∀ j, ε ≤ p j) :
    diagSelfAffineMeasure θ.ofLp a p ∈
      powerFourierDecayWith d (bernoulliDecayExponent b₂ ε δ ρ) := by
  have hθ_gt : ∀ k : Fin d, 1 < |θ.ofLp k| := fun k ↦ hb₁.trans_le (hθH.1 k).1
  have hθ_le : ∀ k : Fin d, |θ.ofLp k| ≤ b₂ := fun k ↦ (hθH.1 k).2
  have hb₂ : 1 < b₂ := hb₁.trans_le hb₁b₂
  have hm2 : 2 ≤ m := two_le_of_isAffinelyIrreducible hirr
  have hm : 0 < m := by omega
  have : IsProbabilityMeasure (diagSelfAffineMeasure θ.ofLp a p) :=
    isProbabilityMeasure_selfAffineMeasure (isLinearContraction_diagInvMatrix hθ_gt) a p
      hp.isProbVec
  let j₀ : Fin m := ⟨0, hm⟩
  let a' : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦ a j - a j₀
  have ha'₀ : a' j₀ = 0 := sub_self _
  have hirr' : IsAffinelyIrreducible (diagInvMatrix θ.ofLp) a' := by
    have hB : IsLinearContraction (diagInvMatrix θ.ofLp) := isLinearContraction_diagInvMatrix hθ_gt
    let shift : EuclideanSpace ℝ (Fin d) :=
      ∑' n : ℕ, ((toEuclideanCLM (diagInvMatrix θ.ofLp)) ^ n) (a j₀)
    have hsumm_c : Summable (fun n : ℕ ↦ ((toEuclideanCLM (diagInvMatrix θ.ofLp)) ^ n) (a j₀)) :=
      summable_homSelfAffineCoding hB (fun _ : Fin 1 ↦ a j₀) (fun _ ↦ 0)
    let T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      AffineEquiv.vaddConst ℝ (-shift)
    intro S hS
    have hS_pre : homSelfAffineAttractor (diagInvMatrix θ.ofLp) a ⊆
        (S.comap T.toAffineMap : Set (EuclideanSpace ℝ (Fin d))) := by
      rintro _ ⟨ω, rfl⟩
      rw [SetLike.mem_coe, AffineSubspace.mem_comap]
      refine hS ⟨ω, ?_⟩
      simp only [T, AffineEquiv.coe_toAffineMap, AffineEquiv.vaddConst_apply, vadd_eq_add,
        homSelfAffineCoding_def, a', shift]
      have hterm : (fun n : ℕ ↦ ((toEuclideanCLM (diagInvMatrix θ.ofLp)) ^ n) (a (ω n) - a j₀)) =
          fun n : ℕ ↦ ((toEuclideanCLM (diagInvMatrix θ.ofLp)) ^ n) (a (ω n)) -
            ((toEuclideanCLM (diagInvMatrix θ.ofLp)) ^ n) (a j₀) :=
        funext fun n ↦ map_sub _ _ _
      rw [hterm, (summable_homSelfAffineCoding hB a ω).tsum_sub hsumm_c, sub_eq_add_neg]
    have htop := hirr (S.comap T.toAffineMap) hS_pre
    ext x
    simp only [AffineSubspace.mem_top, iff_true]
    have hx : T.symm x ∈ (S.comap T.toAffineMap : Set _) := htop ▸ AffineSubspace.mem_top ℝ _ _
    rw [SetLike.mem_coe, AffineSubspace.mem_comap] at hx
    simpa using hx
  have hcyc' : IsCyclicFamily (diagInvMatrix θ.ofLp) a' :=
    (isAffinelyIrreducible_iff_isCyclicFamily (isLinearContraction_diagInvMatrix hθ_gt)
      ⟨j₀, ha'₀⟩).mp hirr'
  choose jOfCoord hjOfCoord using exists_coord_ne_zero_of_isCyclicFamily hcyc'
  let q : ℝ := max (1 - 2 * Real.pi * ε * ρ ^ 2) (1 / 2)
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let α : ℝ := bernoulliDecayExponent b₂ ε δ ρ
  have hα_pos : 0 < α := bernoulliDecayExponent_pos hb₂ hε hδ hρ
  have hcone : ∀ j : Fin m, (∃ k : Fin d, (a' j).ofLp k ≠ 0) →
      ∃ C_j > 0, ∃ R_j > 0, ∀ ξ : EuclideanSpace ℝ (Fin d), R_j ≤ ‖ξ.ofLp‖ →
        (∃ k₀ : Fin d, jOfCoord k₀ = j ∧ |ξ.ofLp k₀| = ‖ξ.ofLp‖) →
        ‖fourierMeasure (diagSelfAffineMeasure θ.ofLp a p) ξ‖ ≤ C_j * ‖ξ.ofLp‖ ^ (-α) := by
    intro j hj_ne
    let S : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ (a' j).ofLp k ≠ 0
    have hS_ne : S.Nonempty := by
      rcases hj_ne with ⟨k, hk⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    have : Nonempty (Fin S.card) := Fin.pos_iff_nonempty.mp hS_ne.card_pos
    let e : Fin S.card ↪ Fin d := (S.orderEmbOfFin rfl).toEmbedding
    let θ_S : EuclideanSpace ℝ (Fin S.card) := WithLp.toLp 2 (θ.ofLp ∘ e)
    have hθ_S_gt : ∀ i : Fin S.card, 1 < |θ_S.ofLp i| := fun i ↦ hθ_gt (e i)
    have hθ_S_le : ∀ i : Fin S.card, |θ_S.ofLp i| ≤ b₂ := fun i ↦ hθ_le (e i)
    have hθ_S_H : θ_S ∈ paramBox S.card b₁ b₂ c₁ :=
      ⟨fun i ↦ hθH.1 (e i), fun i₁ i₂ hi ↦ hθH.2 (e i₁) (e i₂) (e.injective.ne hi)⟩
    have hθ_S_E : θ_S ∉ exceptionalSetH S.card b₁ b₂ c₁ δ ρ := hsub S hS_ne
    rw [mem_exceptionalSetH_iff] at hθ_S_E
    push Not at hθ_S_E
    obtain ⟨N₀, hN₀⟩ := hθ_S_E
    let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin S.card ↦ |(a' j).ofLp (e i)|
    have hc_min_pos : 0 < c_min := by
      rw [Finset.lt_inf'_iff]
      intro i _
      have hei : e i ∈ S := Finset.orderEmbOfFin_mem S rfl i
      exact abs_pos.mpr (Finset.mem_filter.mp hei).2
    let R_j : ℝ := max (1 / c_min) (b₂ ^ (N₀ + 2) / c_min)
    have hR_j_pos : 0 < R_j := lt_of_lt_of_le (div_pos zero_lt_one hc_min_pos) (le_max_left _ _)
    let C_j : ℝ := Real.exp (-δ * Real.log q) * c_min ^ (-α)
    have hC_j_pos : 0 < C_j := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hc_min_pos _)
    refine ⟨C_j, hC_j_pos, R_j, hR_j_pos, fun ξ hξR ⟨k₀, hk₀_j, hk₀_norm⟩ ↦ ?_⟩
    have hk₀_S : k₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_j ▸ hjOfCoord k₀⟩
    have hk₀_range : k₀ ∈ Set.range e := by
      change k₀ ∈ Set.range (S.orderEmbOfFin rfl)
      rw [Finset.range_orderEmbOfFin S rfl]; exact hk₀_S
    obtain ⟨i₀, hi₀⟩ := hk₀_range
    let ζ : EuclideanSpace ℝ (Fin S.card) :=
      WithLp.toLp 2 fun i : Fin S.card ↦ ξ.ofLp (e i) * (a' j).ofLp (e i)
    have hζ_ge_mul : c_min * ‖ξ.ofLp‖ ≤ ‖ζ.ofLp‖ := by
      have hi₀_le : |ζ.ofLp i₀| ≤ ‖ζ.ofLp‖ := by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm ζ.ofLp i₀
      have hc_le : c_min ≤ |(a' j).ofLp k₀| := by
        rw [← hi₀]; exact Finset.inf'_le _ (Finset.mem_univ i₀)
      calc c_min * ‖ξ.ofLp‖
          ≤ |(a' j).ofLp k₀| * |ξ.ofLp k₀| := by
            rw [hk₀_norm]
            exact mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
        _ = |ζ.ofLp i₀| := by
            simp only [ζ, hi₀, abs_mul, mul_comm]
        _ ≤ ‖ζ.ofLp‖ := hi₀_le
    have hζ_ge_one : 1 ≤ ‖ζ.ofLp‖ := by
      have h1 := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hξR) hc_min_pos.le
      rw [mul_one_div_cancel hc_min_pos.ne'] at h1
      exact h1.trans hζ_ge_mul
    have hζ_ge_pow : b₂ ^ (N₀ + 2) ≤ ‖ζ.ofLp‖ := by
      have h1 := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hξR) hc_min_pos.le
      rw [mul_div_cancel₀ _ hc_min_pos.ne'] at h1
      exact h1.trans hζ_ge_mul
    let N : ℕ := truncationScale θ_S.ofLp ζ
    let η : EuclideanSpace ℝ (Fin S.card) := truncatedFreq θ_S.ofLp ζ
    have hζ_le_pow : ‖ζ.ofLp‖ ≤ b₂ ^ (N + 1) :=
      supNorm_le_pow_truncationScale_succ hθ_S_gt hθ_S_le hζ_ge_one
    have hN_ge : N₀ + 1 ≤ N := by
      have hexp_le := (pow_le_pow_iff_right₀ hb₂).mp (hζ_ge_pow.trans hζ_le_pow)
      omega
    have hnot_bad : θ_S ∉ badSetAtScale S.card b₁ b₂ c₁ δ ρ N := hN₀ N hN_ge
    rw [mem_badSetAtScale_iff] at hnot_bad
    push Not at hnot_bad
    have hcard_le := hnot_bad hθ_S_H η (one_le_supNorm_truncatedFreq hθ_S_gt hζ_ge_one)
      (supNorm_truncatedFreq_le hθ_S_gt hθ_S_le hζ_ge_one)
    let good : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦
      ¬ (Real.distToInt (∑ i : Fin S.card, η.ofLp i * θ_S.ofLp i ^ n) < ρ)
    have hgood_card : δ * (N : ℝ) ≤ (good.card : ℝ) := by
      let bad : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦
        Real.distToInt (∑ i : Fin S.card, η.ofLp i * θ_S.ofLp i ^ n) < ρ
      have hsum_card : bad.card + good.card = (Finset.Icc 1 N).card :=
        Finset.card_filter_add_card_filter_not _
      have hIcc_card : (Finset.Icc 1 N).card = N := by simp
      have hcast : (bad.card : ℝ) + (good.card : ℝ) = (N : ℝ) := by
        exact_mod_cast hsum_card.trans hIcc_card
      linarith
    have hsum_bridge : ∀ n : ℕ,
        (∑ k : Fin d, ((θ.ofLp k)⁻¹ ^ N * ξ.ofLp k) * θ.ofLp k ^ n * (a' j).ofLp k) =
          ∑ i : Fin S.card, η.ofLp i * θ_S.ofLp i ^ n := fun n ↦ by
      have hrestrict :
          (∑ k : Fin d, ((θ.ofLp k)⁻¹ ^ N * ξ.ofLp k) * θ.ofLp k ^ n * (a' j).ofLp k) =
            ∑ k ∈ S, ((θ.ofLp k)⁻¹ ^ N * ξ.ofLp k) * θ.ofLp k ^ n * (a' j).ofLp k := by
        refine (Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ ?_).symm
        have ha0 : (a' j).ofLp k = 0 := by
          by_contra hne
          exact hkS (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
        rw [ha0, mul_zero]
      rw [hrestrict]
      refine (Finset.sum_bij (fun (i : Fin S.card) _ ↦ e i)
        (fun i _ ↦ Finset.orderEmbOfFin_mem S rfl i)
        (fun i₁ _ i₂ _ h ↦ e.injective h)
        (fun k hkS ↦ ?_)
        (fun i _ ↦ ?_)).symm
      · have hk_range : k ∈ Set.range e := by
          change k ∈ Set.range (S.orderEmbOfFin rfl)
          rw [Finset.range_orderEmbOfFin S rfl]; exact hkS
        rcases hk_range with ⟨i, rfl⟩
        exact ⟨i, Finset.mem_univ i, rfl⟩
      · simp only [η, truncatedFreq_apply, ζ, θ_S, Function.comp_apply]
        ring
    have hprod_le :
        ‖fourierMeasure (diagSelfAffineMeasure θ.ofLp a' p) ξ‖ ≤ q ^ good.card := by
      have htrunc := norm_fourierMeasure_diagSelfAffineMeasure_le_prod_Icc hθ_gt a' hp.isProbVec ξ N
      have hfactor : ∀ n ∈ Finset.Icc 1 N,
          ‖∑ r : Fin m, (p r : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
            ((∑ k : Fin d, ((θ.ofLp k)⁻¹ ^ N * ξ.ofLp k) * θ.ofLp k ^ n * (a' r).ofLp k : ℝ) :
              ℂ))‖ ≤
            1 - 2 * Real.pi * ε *
              (Real.distToInt (∑ i : Fin S.card, η.ofLp i * θ_S.ofLp i ^ n)) ^ 2 := fun n _ ↦ by
        have h0 :
            (∑ k : Fin d, ((θ.ofLp k)⁻¹ ^ N * ξ.ofLp k) * θ.ofLp k ^ n * (a' j₀).ofLp k) = 0 := by
          simp [ha'₀]
        rw [← hsum_bridge n]
        exact norm_sum_prob_expChar_le_one_sub hp hpε h0 j
      have hfactor_le_one : ∀ n ∈ Finset.Icc 1 N,
          ‖∑ r : Fin m, (p r : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
            ((∑ k : Fin d, ((θ.ofLp k)⁻¹ ^ N * ξ.ofLp k) * θ.ofLp k ^ n * (a' r).ofLp k : ℝ) :
              ℂ))‖ ≤ 1 :=
        fun n hn ↦ (hfactor n hn).trans (by
          have : 0 ≤ 2 * Real.pi * ε *
              (Real.distToInt (∑ i : Fin S.card, η.ofLp i * θ_S.ofLp i ^ n)) ^ 2 := by positivity
          linarith)
      have hfactor_good : ∀ n ∈ good,
          ‖∑ r : Fin m, (p r : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
            ((∑ k : Fin d, ((θ.ofLp k)⁻¹ ^ N * ξ.ofLp k) * θ.ofLp k ^ n * (a' r).ofLp k : ℝ) :
              ℂ))‖ ≤ q := by
        intro n hn
        simp only [good, Finset.mem_filter, not_lt] at hn
        refine (hfactor n hn.1).trans ((le_max_left _ _).trans' ?_)
        have hsq : ρ ^ 2 ≤ (Real.distToInt (∑ i : Fin S.card, η.ofLp i * θ_S.ofLp i ^ n)) ^ 2 :=
          pow_le_pow_left₀ hρ.le hn.2 2
        have hmul : 2 * Real.pi * ε * ρ ^ 2 ≤
            2 * Real.pi * ε *
              (Real.distToInt (∑ i : Fin S.card, η.ofLp i * θ_S.ofLp i ^ n)) ^ 2 := by
          gcongr
        linarith
      let rest : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦
        ¬ ¬ (Real.distToInt (∑ i : Fin S.card, η.ofLp i * θ_S.ofLp i ^ n) < ρ)
      calc ‖fourierMeasure (diagSelfAffineMeasure θ.ofLp a' p) ξ‖
          ≤ ∏ n ∈ Finset.Icc 1 N,
              ‖∑ r : Fin m, (p r : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
                ((∑ k : Fin d, ((θ.ofLp k)⁻¹ ^ N * ξ.ofLp k) * θ.ofLp k ^ n * (a' r).ofLp k : ℝ) :
                  ℂ))‖ := htrunc
        _ = (∏ n ∈ good,
              ‖∑ r : Fin m, (p r : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
                ((∑ k : Fin d, ((θ.ofLp k)⁻¹ ^ N * ξ.ofLp k) * θ.ofLp k ^ n * (a' r).ofLp k : ℝ) :
                  ℂ))‖) *
            (∏ n ∈ rest,
              ‖∑ r : Fin m, (p r : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) *
                ((∑ k : Fin d, ((θ.ofLp k)⁻¹ ^ N * ξ.ofLp k) * θ.ofLp k ^ n * (a' r).ofLp k : ℝ) :
                  ℂ))‖) :=
            (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
        _ ≤ q ^ good.card * (1 : ℝ) ^ rest.card :=
            mul_le_mul (prod_le_pow_of_nonneg_of_le good (fun _ _ ↦ norm_nonneg _) hfactor_good)
              (prod_le_pow_of_nonneg_of_le rest (fun _ _ ↦ norm_nonneg _)
                fun n hn ↦ hfactor_le_one n (Finset.mem_filter.mp hn).1)
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              (pow_nonneg hq_pos.le _)
        _ = q ^ good.card := by simp
    have hpow_le_rpow : q ^ good.card ≤ q ^ (δ * (N : ℝ)) := by
      rw [← Real.rpow_natCast]
      have hterm_pos : 0 < 2 * Real.pi * ε * ρ ^ 2 := by positivity
      have hq_le_one : q ≤ 1 := max_le (by linarith) (by norm_num)
      exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le_one hgood_card
    have hnormξ_pos : 0 < ‖ξ.ofLp‖ := lt_of_lt_of_le hR_j_pos hξR
    have htail := tail_rpow_le_const_mul_norm_rpow_neg hb₂ hε hδ hρ hc_min_pos hnormξ_pos
      (hζ_ge_mul.trans hζ_le_pow)
    rw [norm_fourierMeasure_sub_const_eq hθ_gt a p (a j₀) ξ]
    exact hprod_le.trans (hpow_le_rpow.trans htail)
  let J : Finset (Fin m) := Finset.univ.image jOfCoord
  have hd_pos : 0 < d := NeZero.pos d
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
  have hJ_ne : J.Nonempty := Finset.univ_nonempty.image jOfCoord
  have hj_active : ∀ j ∈ J, ∃ k : Fin d, (a' j).ofLp k ≠ 0 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
    exact ⟨k, hjOfCoord k⟩
  choose C_of hC_of_pos R_of hR_of_pos hbound_of using fun (j : {j // j ∈ J}) ↦
    hcone j.1 (hj_active j.1 j.2)
  have hJ_sub_ne : (Finset.univ : Finset {j // j ∈ J}).Nonempty := by
    rcases hJ_ne with ⟨j, hj⟩
    exact ⟨⟨j, hj⟩, Finset.mem_univ _⟩
  let C_max : ℝ := Finset.univ.sup' hJ_sub_ne C_of
  let R_max : ℝ := Finset.univ.sup' hJ_sub_ne R_of
  have hR_max_pos : 0 < R_max := by
    rcases hJ_sub_ne with ⟨js, hjs⟩
    exact (hR_of_pos js).trans_le (Finset.le_sup' R_of hjs)
  refine mem_powerFourierDecayWith_of_supNorm_bound (C := C_max) (R := R_max) hα_pos hR_max_pos
    fun ξ hξR ↦ ?_
  have hsup : ‖ξ.ofLp‖ = Finset.univ.sup' Finset.univ_nonempty fun k : Fin d ↦ |ξ.ofLp k| := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun k ↦ ?_
      · exact (abs_nonneg _).trans
          (Finset.le_sup' (fun i : Fin d ↦ |ξ.ofLp i|) (Finset.mem_univ ⟨0, hd_pos⟩))
      · rw [Real.norm_eq_abs]
        exact Finset.le_sup' (fun i : Fin d ↦ |ξ.ofLp i|) (Finset.mem_univ k)
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm ξ.ofLp k
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun k : Fin d ↦ |ξ.ofLp k|
  have hk₀_norm : |ξ.ofLp k₀| = ‖ξ.ofLp‖ := by rw [hsup, hk₀]
  let j_sub : {j // j ∈ J} := ⟨jOfCoord k₀, Finset.mem_image.mpr ⟨k₀, Finset.mem_univ k₀, rfl⟩⟩
  have hRj_le : R_of j_sub ≤ ‖ξ.ofLp‖ :=
    (Finset.le_sup' R_of (Finset.mem_univ j_sub)).trans hξR
  have hCj_le : C_of j_sub ≤ C_max := Finset.le_sup' C_of (Finset.mem_univ j_sub)
  have hξ_pos : 0 < ‖ξ.ofLp‖ := lt_of_lt_of_le hR_max_pos hξR
  calc ‖fourierMeasure (diagSelfAffineMeasure θ.ofLp a p) ξ‖
      ≤ C_of j_sub * ‖ξ.ofLp‖ ^ (-α) := hbound_of j_sub ξ hRj_le ⟨k₀, rfl, hk₀_norm⟩
    _ ≤ C_max * ‖ξ.ofLp‖ ^ (-α) :=
        mul_le_mul_of_nonneg_right hCj_le (Real.rpow_nonneg hξ_pos.le _)

end DigitSetReduction

end Papers.arxiv_2105_08129
