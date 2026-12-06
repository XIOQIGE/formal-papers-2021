module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantinos Poulias, "Diophantine
   inequalities of fractional degree", arXiv:2107.14536 (v1), https://arxiv.org/abs/2107.14536,
   DOI: https://doi.org/10.1112/mtk.12112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_14536.Kernels

import Mathlib.Algebra.Order.Chebyshev

/-!
# Weighted Fractional Discrete Restriction Reduction

Section 9 discrete $L^2$-restriction reduction for Constantinos Poulias,
*Diophantine Inequalities of Fractional Degree*, *Mathematika* (2021), `arXiv:2107.14536v1`,
independent of the inhomogeneous counting asymptotic:

1. **Integrability and Fourier expansion**: integrability of
   $\alpha \mapsto |f_{\mathfrak{a}}(\alpha; P)|^{2s} K(\alpha)$ and the exact double-box
   tent-kernel expansion `(2.9.2)`–`(2.9.3)` via `fejerSincKernel_fourier`.
2. **Nearest-integer binning and Cauchy–Schwarz reduction**: reducing the $L^{2s}(K)$ moment
   of $f_{\mathfrak{a}}(\alpha; P)$ to the uniform unit-width inhomogeneous box count
   $\sup_{\ell \in \mathbb{Z}} \mathcal{N}_{s, \theta}^1(P; \mathbf{1}, \ell)$ times
   $(\sum_{1 \le x \le P} |\mathfrak{a}_x|^2)^s$ (`(2.9.4)`–`(2.9.5)`).

## Main declarations

- `Papers.«arxiv-2107.14536».integrable_weightedFracExpSum_pow_mul_fejerSincKernel`:
  integrability of $|f_{\mathfrak{a}}(\alpha; P)|^{2s} K(\alpha)$ on $\mathbb{R}$.
- `Papers.«arxiv-2107.14536».integral_weightedFracExpSum_pow_mul_fejerSincKernel`: exact
  double-box tent-kernel Fourier expansion of
  $\int_{\mathbb{R}} |f_{\mathfrak{a}}(\alpha; P)|^{2s} K(\alpha)\,d\alpha$.
- `Papers.«arxiv-2107.14536».integral_weightedFracExpSum_pow_mul_fejerSincKernel_le`:
  Section 9 discrete $L^2$-restriction bound in terms of the uniform unit-width inhomogeneous
  box count bound.

## Source correspondence

- `main.tex` (`\label{eq2.9.1}`–`\label{eq2.9.5}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2107_14536

open MeasureTheory
open scoped BigOperators

private lemma stdExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    CircleMethod.stdExp (∑ i ∈ s, f i) = ∏ i ∈ s, CircleMethod.stdExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, CircleMethod.stdExp_add, ih, Finset.prod_insert ha]

private lemma weightedFracExpSum_pow (s : ℕ) (θ : ℝ) (a : ℕ → ℂ) (P α : ℝ) :
    (weightedFracExpSum θ a P α) ^ s =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊),
        (∏ i : Fin s, a (x i)) *
          CircleMethod.stdExp (α * fracPoly θ (fun _ ↦ 1) x) := by
  rw [weightedFracExpSum_def, Finset.sum_pow']
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.prod_mul_distrib, fracPoly_def]
  congr 1
  simp_rw [one_mul]
  rw [Finset.mul_sum, stdExp_sum]

private lemma norm_weightedFracExpSum_le (θ : ℝ) (a : ℕ → ℂ) (P α : ℝ) :
    ‖weightedFracExpSum θ a P α‖ ≤ ∑ x ∈ Finset.Icc 1 ⌊P⌋₊, ‖a x‖ := by
  rw [weightedFracExpSum_def]
  refine (norm_sum_le _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [norm_mul, CircleMethod.norm_stdExp, mul_one]

/-- Integrability of $\alpha \mapsto |f_{\mathfrak{a}}(\alpha; P)|^{2s} K(\alpha)$ on
$\mathbb{R}$. -/
theorem integrable_weightedFracExpSum_pow_mul_fejerSincKernel (s : ℕ) (θ : ℝ) (a : ℕ → ℂ)
    (P : ℝ) :
    Integrable (fun α : ℝ ↦ ‖weightedFracExpSum θ a P α‖ ^ (2 * s) * fejerSincKernel α) := by
  have hcont_w : Continuous (weightedFracExpSum θ a P) := by
    rw [funext (weightedFracExpSum_def θ a P)]
    fun_prop
  refine integrable_fejerSincKernel.bdd_mul
    (c := (∑ x ∈ Finset.Icc 1 ⌊P⌋₊, ‖a x‖) ^ (2 * s))
    (hcont_w.norm.pow (2 * s)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun α ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_weightedFracExpSum_le θ a P α) (2 * s)

/-- Exact double-box Fourier expansion `(2.9.2)`–`(2.9.3)` of the Fejér–sinc weighted $2s$-th
moment:
$\int_{\mathbb{R}} |f_{\mathfrak{a}}(\alpha; P)|^{2s} K(\alpha)\,d\alpha =
\sum_{\mathbf{x}, \mathbf{y} \in [1, P]^s} \prod_{i=1}^s \mathfrak{a}_{x_i}
\overline{\mathfrak{a}_{y_i}}\,\Lambda(\sum x_i^\theta - \sum y_i^\theta)$. -/
theorem integral_weightedFracExpSum_pow_mul_fejerSincKernel (s : ℕ) (θ : ℝ) (a : ℕ → ℂ)
    (P : ℝ) :
    ((∫ α : ℝ, ‖weightedFracExpSum θ a P α‖ ^ (2 * s) * fejerSincKernel α : ℝ) : ℂ) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊),
        ∑ y ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊),
          (∏ i : Fin s, a (x i)) * star (∏ i : Fin s, a (y i)) *
            (tentKernel (fracPoly θ (fun _ ↦ 1) x - fracPoly θ (fun _ ↦ 1) y) : ℂ) := by
  set B := Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊)
  let A : (Fin s → ℕ) → ℂ := fun x ↦ ∏ i : Fin s, a (x i)
  let S : (Fin s → ℕ) → ℝ := fun x ↦ fracPoly θ (fun _ ↦ 1) x
  have hexp : ∀ α : ℝ,
      ((‖weightedFracExpSum θ a P α‖ ^ (2 * s) * fejerSincKernel α : ℝ) : ℂ) =
        ∑ x ∈ B, ∑ y ∈ B,
          (A x * star (A y)) *
            (CircleMethod.stdExp ((S x - S y) * α) * (fejerSincKernel α : ℂ)) := by
    intro α
    have hpow_norm :
        ((‖weightedFracExpSum θ a P α‖ ^ (2 * s) : ℝ) : ℂ) =
          (weightedFracExpSum θ a P α) ^ s * star ((weightedFracExpSum θ a P α) ^ s) := by
      have hsq : ‖weightedFracExpSum θ a P α‖ ^ (2 * s) =
          ‖(weightedFracExpSum θ a P α) ^ s‖ ^ 2 := by
        rw [mul_comm 2 s, pow_mul, norm_pow]
      rw [hsq, Complex.star_def]
      simpa only [Complex.ofReal_pow] using
        (Complex.mul_conj' ((weightedFracExpSum θ a P α) ^ s)).symm
    rw [Complex.ofReal_mul, hpow_norm, weightedFracExpSum_pow, star_sum, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [star_mul, CircleMethod.star_stdExp]
    have harg : α * S x + -(α * S y) = (S x - S y) * α := by ring
    calc
      A x * CircleMethod.stdExp (α * S x) *
          (CircleMethod.stdExp (-(α * S y)) * star (A y)) * (fejerSincKernel α : ℂ)
        = (A x * star (A y)) *
            ((CircleMethod.stdExp (α * S x) * CircleMethod.stdExp (-(α * S y))) *
              (fejerSincKernel α : ℂ)) := by ring
      _ = (A x * star (A y)) *
            (CircleMethod.stdExp ((S x - S y) * α) * (fejerSincKernel α : ℂ)) := by
          rw [← CircleMethod.stdExp_add, harg]
  have hint_term : ∀ x ∈ B, ∀ y ∈ B,
      Integrable (fun α : ℝ ↦
        (A x * star (A y)) *
          (CircleMethod.stdExp ((S x - S y) * α) * (fejerSincKernel α : ℂ))) := by
    intro x _ y _
    refine Integrable.const_mul
      (integrable_fejerSincKernel.ofReal.bdd_mul (c := 1)
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_) _
    exact Filter.Eventually.of_forall fun α ↦ by rw [CircleMethod.norm_stdExp]
  have hofReal :
      ((∫ α : ℝ, ‖weightedFracExpSum θ a P α‖ ^ (2 * s) * fejerSincKernel α : ℝ) : ℂ) =
        ∫ α : ℝ, ((‖weightedFracExpSum θ a P α‖ ^ (2 * s) * fejerSincKernel α : ℝ) : ℂ) :=
    (Complex.ofRealCLM.integral_comp_comm
      (integrable_weightedFracExpSum_pow_mul_fejerSincKernel s θ a P)).symm
  rw [hofReal, integral_congr_ae (Filter.Eventually.of_forall hexp),
    integral_finsetSum B fun x hx ↦ integrable_finsetSum B (hint_term x hx)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [integral_finsetSum B (hint_term x hx)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [integral_const_mul]
  simp_rw [mul_comm (CircleMethod.stdExp _)]
  rw [fejerSincKernel_fourier]

private lemma prod_tentKernel_le_ite_bin {s : ℕ} {θ : ℝ} {a : ℕ → ℂ}
    {x y : Fin s → ℕ} :
    ‖∏ i : Fin s, a (x i)‖ * ‖∏ i : Fin s, a (y i)‖ *
        tentKernel (fracPoly θ (fun _ ↦ 1) x - fracPoly θ (fun _ ↦ 1) y) ≤
      if |round (fracPoly θ (fun _ ↦ 1) x) - round (fracPoly θ (fun _ ↦ 1) y)| ≤ 1 then
        ‖∏ i : Fin s, a (x i)‖ * ‖∏ i : Fin s, a (y i)‖
      else 0 := by
  set Sx := fracPoly θ (fun _ ↦ 1) x
  set Sy := fracPoly θ (fun _ ↦ 1) y
  rcases lt_or_ge |Sx - Sy| 1 with hlt | hge
  · have hrx : |Sx - (round Sx : ℝ)| ≤ 1 / 2 := abs_sub_round Sx
    have hry : |Sy - (round Sy : ℝ)| ≤ 1 / 2 := abs_sub_round Sy
    have hdiff_real : |((round Sx - round Sy : ℤ) : ℝ)| < 2 := by
      have heq : ((round Sx - round Sy : ℤ) : ℝ) =
          (Sx - Sy) - (Sx - (round Sx : ℝ)) + (Sy - (round Sy : ℝ)) := by
        push_cast; ring
      rw [heq]
      have htri1 : |(Sx - Sy) - (Sx - (round Sx : ℝ)) + (Sy - (round Sy : ℝ))| ≤
          |(Sx - Sy) - (Sx - (round Sx : ℝ))| + |Sy - (round Sy : ℝ)| := abs_add_le _ _
      have htri2 : |(Sx - Sy) - (Sx - (round Sx : ℝ))| ≤
          |Sx - Sy| + |Sx - (round Sx : ℝ)| := abs_sub _ _
      linarith
    have hdiff_int : |round Sx - round Sy| ≤ 1 := by
      have hcast : |round Sx - round Sy| < (2 : ℤ) := by exact_mod_cast hdiff_real
      omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiff_int h]
    exact mul_le_of_le_one_right
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (tentKernel_le_one _)
  · rw [tentKernel_eq_zero_of_one_le_abs hge, mul_zero]
    split_ifs
    · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact le_rfl

private lemma sum_ite_abs_sub_le_one_le (L₀ : Finset ℤ) (u : ℤ → ℝ) :
    ∑ ℓ₁ ∈ L₀, ∑ ℓ₂ ∈ L₀, (if |ℓ₁ - ℓ₂| ≤ 1 then u ℓ₁ * u ℓ₂ else 0) ≤
      3 * ∑ ℓ ∈ L₀, u ℓ ^ 2 := by
  have hhalf_bound : ∀ ℓ₁ : ℤ,
      ∑ ℓ₂ ∈ L₀, (if |ℓ₁ - ℓ₂| ≤ 1 then u ℓ₁ ^ 2 / 2 else 0) ≤ (3 / 2 : ℝ) * u ℓ₁ ^ 2 := by
    intro ℓ₁
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : L₀.filter (fun ℓ₂ : ℤ ↦ |ℓ₁ - ℓ₂| ≤ 1) ⊆ ({ℓ₁ - 1, ℓ₁, ℓ₁ + 1} : Finset ℤ) := by
      intro ℓ₂ hmem
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, abs_le] at hmem ⊢
      omega
    have hcard : ((L₀.filter (fun ℓ₂ : ℤ ↦ |ℓ₁ - ℓ₂| ≤ 1)).card : ℝ) ≤ 3 := by
      have hle := Finset.card_le_card hsub
      have htri : ({ℓ₁ - 1, ℓ₁, ℓ₁ + 1} : Finset ℤ).card ≤ 3 := by
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        simp
      exact_mod_cast hle.trans htri
    calc
      ((L₀.filter (fun ℓ₂ : ℤ ↦ |ℓ₁ - ℓ₂| ≤ 1)).card : ℝ) * (u ℓ₁ ^ 2 / 2)
        ≤ 3 * (u ℓ₁ ^ 2 / 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (3 / 2 : ℝ) * u ℓ₁ ^ 2 := by ring
  have hsplit :
      ∑ ℓ₁ ∈ L₀, ∑ ℓ₂ ∈ L₀, (if |ℓ₁ - ℓ₂| ≤ 1 then u ℓ₁ * u ℓ₂ else 0) ≤
        (∑ ℓ₁ ∈ L₀, ∑ ℓ₂ ∈ L₀, (if |ℓ₁ - ℓ₂| ≤ 1 then u ℓ₁ ^ 2 / 2 else 0)) +
        (∑ ℓ₁ ∈ L₀, ∑ ℓ₂ ∈ L₀, (if |ℓ₁ - ℓ₂| ≤ 1 then u ℓ₂ ^ 2 / 2 else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ₁ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ₂ _ ↦ ?_
    split_ifs
    · linarith [sq_nonneg (u ℓ₁ - u ℓ₂)]
    · norm_num
  have hterm1 :
      ∑ ℓ₁ ∈ L₀, ∑ ℓ₂ ∈ L₀, (if |ℓ₁ - ℓ₂| ≤ 1 then u ℓ₁ ^ 2 / 2 else 0) ≤
        (3 / 2 : ℝ) * ∑ ℓ ∈ L₀, u ℓ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun ℓ₁ _ ↦ hhalf_bound ℓ₁
  have hterm2 :
      ∑ ℓ₁ ∈ L₀, ∑ ℓ₂ ∈ L₀, (if |ℓ₁ - ℓ₂| ≤ 1 then u ℓ₂ ^ 2 / 2 else 0) ≤
        (3 / 2 : ℝ) * ∑ ℓ ∈ L₀, u ℓ ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ₂ _ ↦ ?_
    simpa only [abs_sub_comm] using hhalf_bound ℓ₂
  linarith

/-- Section 9 discrete $L^2$-restriction reduction (`(2.9.4)`–`(2.9.5)`): for any uniform upper
bound $M$ on the unit-width inhomogeneous box count
$\mathcal{N}_{s, \theta}^1(P; \mathbf{1}, \ell)$ over $\ell \in \mathbb{Z}$,
$\int_{\mathbb{R}} |f_{\mathfrak{a}}(\alpha; P)|^{2s} K(\alpha)\,d\alpha \le
3 M (\sum_{1 \le x \le P} |\mathfrak{a}_x|^2)^s$. -/
theorem integral_weightedFracExpSum_pow_mul_fejerSincKernel_le (s : ℕ) (θ : ℝ) (a : ℕ → ℂ)
    (P : ℝ) {M : ℝ}
    (hM : ∀ ℓ : ℤ, (inhomogBoxCount θ (fun _ : Fin s ↦ 1) (ℓ : ℝ) 1 P : ℝ) ≤ M) :
    ∫ α : ℝ, ‖weightedFracExpSum θ a P α‖ ^ (2 * s) * fejerSincKernel α ≤
      3 * M * (∑ x ∈ Finset.Icc 1 ⌊P⌋₊, ‖a x‖ ^ 2) ^ s := by
  set B := Fintype.piFinset (fun _ : Fin s ↦ Finset.Icc 1 ⌊P⌋₊)
  let A : (Fin s → ℕ) → ℂ := fun x ↦ ∏ i : Fin s, a (x i)
  let S : (Fin s → ℕ) → ℝ := fun x ↦ fracPoly θ (fun _ ↦ 1) x
  let bin : (Fin s → ℕ) → ℤ := fun x ↦ round (S x)
  let L₀ : Finset ℤ := B.image bin
  let Bbin : ℤ → Finset (Fin s → ℕ) := fun ℓ ↦ B.filter fun x ↦ bin x = ℓ
  let u : ℤ → ℝ := fun ℓ ↦ ∑ x ∈ Bbin ℓ, ‖A x‖
  have hmaps : ∀ x ∈ B, bin x ∈ L₀ := fun x hx ↦ Finset.mem_image_of_mem bin hx
  have hstep1 :
      ∫ α : ℝ, ‖weightedFracExpSum θ a P α‖ ^ (2 * s) * fejerSincKernel α ≤
        ∑ x ∈ B, ∑ y ∈ B, ‖A x‖ * ‖A y‖ * tentKernel (S x - S y) := by
    have hre := congrArg Complex.re (integral_weightedFracExpSum_pow_mul_fejerSincKernel s θ a P)
    rw [Complex.ofReal_re] at hre
    rw [hre]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun x _ ↦ (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun y _ ↦ le_of_eq ?_
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (tentKernel_nonneg _)]
  have hstep2 :
      ∑ x ∈ B, ∑ y ∈ B, ‖A x‖ * ‖A y‖ * tentKernel (S x - S y) ≤
        ∑ ℓ₁ ∈ L₀, ∑ ℓ₂ ∈ L₀, (if |ℓ₁ - ℓ₂| ≤ 1 then u ℓ₁ * u ℓ₂ else 0) := by
    refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      prod_tentKernel_le_ite_bin).trans_eq ?_
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_
    have hinner :
        ∑ x ∈ Bbin ℓ₁, ∑ y ∈ B,
            (if |bin x - bin y| ≤ 1 then ‖A x‖ * ‖A y‖ else 0) =
          ∑ x ∈ Bbin ℓ₁, ∑ ℓ₂ ∈ L₀, ∑ y ∈ Bbin ℓ₂,
            (if |ℓ₁ - ℓ₂| ≤ 1 then ‖A x‖ * ‖A y‖ else 0) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun ℓ₂ _ ↦ Finset.sum_congr rfl fun y hy ↦ ?_
      rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2]
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
    split_ifs with h12
    · rw [Finset.sum_mul_sum]
    · simp
  have hstep3 :
      ∑ ℓ ∈ L₀, u ℓ ^ 2 ≤ M * ∑ x ∈ B, ‖A x‖ ^ 2 := by
    have hbin_le : ∀ ℓ ∈ L₀, u ℓ ^ 2 ≤ M * ∑ x ∈ Bbin ℓ, ‖A x‖ ^ 2 := by
      intro ℓ _
      have hcs : u ℓ ^ 2 ≤ ((Bbin ℓ).card : ℝ) * ∑ x ∈ Bbin ℓ, ‖A x‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      have hbox : ((Bbin ℓ).card : ℝ) ≤ M := by
        have hsub : Bbin ℓ ⊆ B.filter fun x ↦ |S x - (ℓ : ℝ)| < 1 := by
          intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxB, hxbin⟩
          refine Finset.mem_filter.mpr ⟨hxB, ?_⟩
          have hround : |S x - (ℓ : ℝ)| ≤ 1 / 2 := by
            simpa only [bin, hxbin] using abs_sub_round (S x)
          linarith
        have hcard :
            ((Bbin ℓ).card : ℝ) ≤ (inhomogBoxCount θ (fun _ : Fin s ↦ 1) (ℓ : ℝ) 1 P : ℝ) := by
          rw [inhomogBoxCount_def]
          exact_mod_cast Finset.card_le_card hsub
        exact hcard.trans (hM ℓ)
      exact hcs.trans (mul_le_mul_of_nonneg_right hbox (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    calc
      ∑ ℓ ∈ L₀, u ℓ ^ 2 ≤ ∑ ℓ ∈ L₀, M * ∑ x ∈ Bbin ℓ, ‖A x‖ ^ 2 :=
        Finset.sum_le_sum hbin_le
      _ = M * ∑ ℓ ∈ L₀, ∑ x ∈ Bbin ℓ, ‖A x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = M * ∑ x ∈ B, ‖A x‖ ^ 2 := by rw [Finset.sum_fiberwise_of_maps_to hmaps]
  have hnorm_sum : ∑ x ∈ B, ‖A x‖ ^ 2 = (∑ x ∈ Finset.Icc 1 ⌊P⌋₊, ‖a x‖ ^ 2) ^ s := by
    rw [Finset.sum_pow']
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [A, norm_prod, Finset.prod_pow]
  calc
    ∫ α : ℝ, ‖weightedFracExpSum θ a P α‖ ^ (2 * s) * fejerSincKernel α
      ≤ ∑ x ∈ B, ∑ y ∈ B, ‖A x‖ * ‖A y‖ * tentKernel (S x - S y) := hstep1
    _ ≤ ∑ ℓ₁ ∈ L₀, ∑ ℓ₂ ∈ L₀, (if |ℓ₁ - ℓ₂| ≤ 1 then u ℓ₁ * u ℓ₂ else 0) := hstep2
    _ ≤ 3 * ∑ ℓ ∈ L₀, u ℓ ^ 2 := sum_ite_abs_sub_le_one_le L₀ u
    _ ≤ 3 * (M * ∑ x ∈ B, ‖A x‖ ^ 2) := mul_le_mul_of_nonneg_left hstep3 (by norm_num)
    _ = 3 * M * (∑ x ∈ Finset.Icc 1 ⌊P⌋₊, ‖a x‖ ^ 2) ^ s := by rw [hnorm_sum, mul_assoc]

end Papers.arxiv_2107_14536
