module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadong Zheng, "Liouville theorems to system
   of elliptic differential inequalities on the Heisenberg group", arXiv:2106.01724,
   https://arxiv.org/abs/2106.01724. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01724.TestFunctions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Cesàro Dyadic Sum Cutoff Test Functions (Section 3, Third Proof)

This module constructs the Cesàro dyadic sum cutoff test functions
$\varphi^{(3)}_n(\eta) = \frac{1}{n} \sum_{k=n+1}^{2n} \varphi_{2^{k-1}}(\eta)$ from Section 3
of `arXiv:2106.01724`, proves their admissibility (`isAdmissibleTest_cesaroDyadicCutoff`),
establishes pairwise disjointness of the supports of $\Delta_{\mathrm{H}} \varphi_{2^{k-1}}$ across
dyadic scales, and proves the integral scaling bound (`\eqref{1-16}`).

## Main declarations

- `cesaroDyadicCutoff` ($\varphi^{(3)}_n$).
- `contDiff_cesaroDyadicCutoff`, `cesaroDyadicCutoff_nonneg`, `cesaroDyadicCutoff_le_one`,
  `cesaroDyadicCutoff_eq_one_of_mem_closedBall`, `cesaroDyadicCutoff_eq_zero_of_notMem_closedBall`,
  `isAdmissibleTest_cesaroDyadicCutoff`.
- `pairwiseDisjoint_support_subLaplacian_quarticCutoff`.
- `abs_subLaplacian_cesaroDyadicCutoff_rpow`.
- `cesaroDyadicCutoff_K_le` (`\eqref{1-16}`).

## Source correspondence

* `main.tex` (`arXiv:2106.01724`):
  * Section 3 (`\eqref{1-16}`): `cesaroDyadicCutoff`,
    `pairwiseDisjoint_support_subLaplacian_quarticCutoff`,
    `abs_subLaplacian_cesaroDyadicCutoff_rpow`, `cesaroDyadicCutoff_K_le`.

## Formalization notes

- In `main.tex`, Section 3 (`\eqref{1-16}`), the geometric-sum
  bound $\sum_{k=n+1}^{2n} 2^{k[(1-\lambda_j)\gamma_j - 2\lambda_j + Q]} \lesssim
  n\, 2^{[(1-\lambda_j)\gamma_j - 2\lambda_j + Q]n}$ requires $(1 - \lambda_j)\gamma_j -
  2\lambda_j + Q \le 0$ (when the exponent is positive, the sum grows as $2^{2n[\cdots]}$ rather
  than $n\, 2^{n[\cdots]}$); `cesaroDyadicCutoff_K_le` includes this sign condition explicitly.
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section TestFunction3

variable {N : ℕ}

private abbrev ProdSpace (N : ℕ) := EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ

/-- **Test Function 3** (Cesàro dyadic sum cutoff `\eqref{1-16}`):
$$\varphi^{(3)}_n(\eta) = \frac{1}{n} \sum_{k=n+1}^{2n} \varphi_{2^{k-1}}(\eta).$$ -/
noncomputable def cesaroDyadicCutoff (n : ℕ) (η : HeisenbergGroupN N) : ℝ :=
  (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (n + 1) (2 * n), quarticCutoff (2 ^ (k - 1)) η

/-- `cesaroDyadicCutoff n` is $C^2$-smooth on `HeisenbergGroupN N`. -/
theorem contDiff_cesaroDyadicCutoff (n : ℕ) :
    ContDiff ℝ 2 (cesaroDyadicCutoff (N := N) n ∘ HeisenbergGroupN.equivProd.symm) :=
  contDiff_const.mul (ContDiff.sum fun _ _ ↦ contDiff_quarticCutoff _)

/-- `cesaroDyadicCutoff n η` is everywhere non-negative. -/
theorem cesaroDyadicCutoff_nonneg (n : ℕ) (η : HeisenbergGroupN N) :
    0 ≤ cesaroDyadicCutoff n η :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ quarticCutoff_nonneg _ η)

/-- `cesaroDyadicCutoff n η` is everywhere bounded above by `1`. -/
theorem cesaroDyadicCutoff_le_one (n : ℕ) (η : HeisenbergGroupN N) :
    cesaroDyadicCutoff n η ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cesaroDyadicCutoff]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum : ∑ k ∈ Finset.Icc (n + 1) (2 * n), quarticCutoff (N := N) (2 ^ (k - 1)) η ≤
        (n : ℝ) := by
      calc ∑ k ∈ Finset.Icc (n + 1) (2 * n), quarticCutoff (N := N) (2 ^ (k - 1)) η
          ≤ ∑ _k ∈ Finset.Icc (n + 1) (2 * n), (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ quarticCutoff_le_one _ η
        _ = (n : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; congr 1; omega
    calc cesaroDyadicCutoff n η
        ≤ (1 / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hn_pos.ne'

/-- `cesaroDyadicCutoff n` equals `1` on the closed Korányi ball $\overline{B}(1, 2^n)$ for
$n \ge 1$. -/
theorem cesaroDyadicCutoff_eq_one_of_mem_closedBall {n : ℕ} (hn : 1 ≤ n)
    {η : HeisenbergGroupN N} (hη : η ∈ closedBall (1 : HeisenbergGroupN N) (2 ^ n : ℝ)) :
    cesaroDyadicCutoff n η = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm : HeisenbergGroupN.koranyiNorm η ≤ (2 : ℝ) ^ n := by
    simpa [mem_closedBall, dist_one_right] using hη
  have hsum : ∑ k ∈ Finset.Icc (n + 1) (2 * n), quarticCutoff (N := N) (2 ^ (k - 1)) η =
      (n : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc (n + 1) (2 * n),
        quarticCutoff (N := N) (2 ^ (k - 1)) η = 1 := by
      intro k hk
      have hk1 : n ≤ k - 1 := by have := (Finset.mem_Icc.mp hk).1; omega
      have hle : HeisenbergGroupN.koranyiNorm η ≤ (2 : ℝ) ^ (k - 1) :=
        hnorm.trans (pow_le_pow_right₀ one_le_two hk1)
      exact quarticCutoff_eq_one_of_mem_closedBall (pow_pos zero_lt_two _)
        (by simpa [mem_closedBall, dist_one_right] using hle)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    congr 1; omega
  rw [cesaroDyadicCutoff, hsum, one_div_mul_cancel hn_pos.ne']

/-- `cesaroDyadicCutoff n` vanishes outside $\overline{B}(1, 2^{2n})$. -/
theorem cesaroDyadicCutoff_eq_zero_of_notMem_closedBall {n : ℕ} {η : HeisenbergGroupN N}
    (hη : η ∉ closedBall (1 : HeisenbergGroupN N) (2 ^ (2 * n) : ℝ)) :
    cesaroDyadicCutoff n η = 0 := by
  have hgt : (2 : ℝ) ^ (2 * n) < HeisenbergGroupN.koranyiNorm η := by
    simpa [mem_closedBall, dist_one_right, not_le] using hη
  have hsum : ∑ k ∈ Finset.Icc (n + 1) (2 * n), quarticCutoff (N := N) (2 ^ (k - 1)) η = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk2 : k ≤ 2 * n := (Finset.mem_Icc.mp hk).2
    have h2 : 2 * (2 : ℝ) ^ (k - 1) < HeisenbergGroupN.koranyiNorm η := by
      have hk_pos : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      have hpow : 2 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
        calc 2 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - 1 + 1) := (pow_succ' _ _).symm
          _ = (2 : ℝ) ^ k := by rw [Nat.sub_add_cancel hk_pos]
      rw [hpow]
      exact (pow_le_pow_right₀ one_le_two hk2).trans_lt hgt
    exact quarticCutoff_eq_zero_of_two_mul_le (pow_pos zero_lt_two _) h2.le
  rw [cesaroDyadicCutoff, hsum, mul_zero]

/-- `cesaroDyadicCutoff n` is an admissible test function on `wholeDomain N`. -/
theorem isAdmissibleTest_cesaroDyadicCutoff (n : ℕ) :
    IsAdmissibleTest (wholeDomain N) (cesaroDyadicCutoff n) :=
  isAdmissibleTest_of_contDiff_tsupport_subset (isOpen_wholeDomain N)
    (contDiff_cesaroDyadicCutoff n) (cesaroDyadicCutoff_nonneg n)
    ((isCompact_closedBall_one ((2 : ℝ) ^ (2 * n))).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (fun _ hη ↦ by_contra fun hnot ↦
        hη (cesaroDyadicCutoff_eq_zero_of_notMem_closedBall hnot)) isClosed_closedBall))
    (Set.subset_univ _)

private theorem leftFieldX_sum_of_differentiable {ι : Type*} (s : Finset ι)
    {f : ι → HeisenbergGroupN N → ℝ}
    (hf : ∀ k ∈ s, Differentiable ℝ (f k ∘ HeisenbergGroupN.equivProd.symm))
    (j : Fin N) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.leftFieldX j (fun ξ ↦ ∑ k ∈ s, f k ξ) η =
      ∑ k ∈ s, HeisenbergGroupN.leftFieldX j (f k) η := by
  have hsum : (fun ξ ↦ ∑ k ∈ s, f k ξ) ∘ HeisenbergGroupN.equivProd.symm =
      ∑ k ∈ s, (f k ∘ HeisenbergGroupN.equivProd.symm) := by ext p; simp
  have hdiff : DifferentiableAt ℝ ((fun ξ ↦ ∑ k ∈ s, f k ξ) ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) := by
    rw [hsum]; exact DifferentiableAt.sum fun k hk ↦ (hf k hk).differentiableAt
  rw [HeisenbergGroupN.leftFieldX_eq_fderiv j hdiff, HeisenbergGroupN.centralDeriv_eq_fderiv hdiff,
    hsum, fderiv_sum fun k hk ↦ (hf k hk).differentiableAt]
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [HeisenbergGroupN.leftFieldX_eq_fderiv j (hf k hk).differentiableAt,
    HeisenbergGroupN.centralDeriv_eq_fderiv (hf k hk).differentiableAt]

private theorem leftFieldY_sum_of_differentiable {ι : Type*} (s : Finset ι)
    {f : ι → HeisenbergGroupN N → ℝ}
    (hf : ∀ k ∈ s, Differentiable ℝ (f k ∘ HeisenbergGroupN.equivProd.symm))
    (j : Fin N) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.leftFieldY j (fun ξ ↦ ∑ k ∈ s, f k ξ) η =
      ∑ k ∈ s, HeisenbergGroupN.leftFieldY j (f k) η := by
  have hsum : (fun ξ ↦ ∑ k ∈ s, f k ξ) ∘ HeisenbergGroupN.equivProd.symm =
      ∑ k ∈ s, (f k ∘ HeisenbergGroupN.equivProd.symm) := by ext p; simp
  have hdiff : DifferentiableAt ℝ ((fun ξ ↦ ∑ k ∈ s, f k ξ) ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd η) := by
    rw [hsum]; exact DifferentiableAt.sum fun k hk ↦ (hf k hk).differentiableAt
  rw [HeisenbergGroupN.leftFieldY_eq_fderiv j hdiff, HeisenbergGroupN.centralDeriv_eq_fderiv hdiff,
    hsum, fderiv_sum fun k hk ↦ (hf k hk).differentiableAt]
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [HeisenbergGroupN.leftFieldY_eq_fderiv j (hf k hk).differentiableAt,
    HeisenbergGroupN.centralDeriv_eq_fderiv (hf k hk).differentiableAt]

private theorem differentiable_leftField_of_contDiff {g : HeisenbergGroupN N → ℝ}
    (hg : ContDiff ℝ 2 (g ∘ HeisenbergGroupN.equivProd.symm)) (j : Fin N) :
    Differentiable ℝ (HeisenbergGroupN.leftFieldX j g ∘ HeisenbergGroupN.equivProd.symm) ∧
    Differentiable ℝ (HeisenbergGroupN.leftFieldY j g ∘ HeisenbergGroupN.equivProd.symm) := by
  have hF' : Differentiable ℝ (fderiv ℝ (g ∘ HeisenbergGroupN.equivProd.symm)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  constructor
  · have heq : (HeisenbergGroupN.leftFieldX j g ∘ HeisenbergGroupN.equivProd.symm) =
        fun p : ProdSpace N ↦
          fderiv ℝ (g ∘ HeisenbergGroupN.equivProd.symm) p (EuclideanSpace.single j 1, 0, 0) -
          2 * p.2.1 j * fderiv ℝ (g ∘ HeisenbergGroupN.equivProd.symm) p (0, 0, 1) := by
      ext p
      have hξ := HeisenbergGroupN.equivProd.apply_symm_apply p
      have hdiff' : DifferentiableAt ℝ (g ∘ HeisenbergGroupN.equivProd.symm)
          (HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p)) := by
        rw [hξ]; exact (hg.differentiable two_ne_zero).differentiableAt
      change HeisenbergGroupN.leftFieldX j g (HeisenbergGroupN.equivProd.symm p) = _
      rw [HeisenbergGroupN.leftFieldX_eq_fderiv j hdiff',
        HeisenbergGroupN.centralDeriv_eq_fderiv hdiff', hξ]; rfl
    rw [heq]; intro p
    let hyj : ProdSpace N →L[ℝ] ℝ := (EuclideanSpace.proj j).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    exact (hF'.differentiableAt.clm_apply (differentiableAt_const _)).sub
      (((differentiableAt_const (2 : ℝ)).mul hyj.differentiableAt).mul
        (hF'.differentiableAt.clm_apply (differentiableAt_const _)))
  · have heq : (HeisenbergGroupN.leftFieldY j g ∘ HeisenbergGroupN.equivProd.symm) =
        fun p : ProdSpace N ↦
          fderiv ℝ (g ∘ HeisenbergGroupN.equivProd.symm) p (0, EuclideanSpace.single j 1, 0) +
          2 * p.1 j * fderiv ℝ (g ∘ HeisenbergGroupN.equivProd.symm) p (0, 0, 1) := by
      ext p
      have hξ := HeisenbergGroupN.equivProd.apply_symm_apply p
      have hdiff' : DifferentiableAt ℝ (g ∘ HeisenbergGroupN.equivProd.symm)
          (HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p)) := by
        rw [hξ]; exact (hg.differentiable two_ne_zero).differentiableAt
      change HeisenbergGroupN.leftFieldY j g (HeisenbergGroupN.equivProd.symm p) = _
      rw [HeisenbergGroupN.leftFieldY_eq_fderiv j hdiff',
        HeisenbergGroupN.centralDeriv_eq_fderiv hdiff', hξ]; rfl
    rw [heq]; intro p
    let hxj : ProdSpace N →L[ℝ] ℝ :=
      (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ _ _)
    exact (hF'.differentiableAt.clm_apply (differentiableAt_const _)).add
      (((differentiableAt_const (2 : ℝ)).mul hxj.differentiableAt).mul
        (hF'.differentiableAt.clm_apply (differentiableAt_const _)))

private theorem subLaplacian_sum {ι : Type*} (s : Finset ι) {f : ι → HeisenbergGroupN N → ℝ}
    (hf : ∀ k ∈ s, ContDiff ℝ 2 (f k ∘ HeisenbergGroupN.equivProd.symm))
    (η : HeisenbergGroupN N) :
    HeisenbergGroupN.subLaplacian (fun ξ ↦ ∑ k ∈ s, f k ξ) η =
      ∑ k ∈ s, HeisenbergGroupN.subLaplacian (f k) η := by
  simp only [HeisenbergGroupN.subLaplacian_def, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := s) (t := Finset.univ), Finset.sum_comm (s := s) (t := Finset.univ)]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : HeisenbergGroupN.leftFieldX j (fun ξ ↦ ∑ k ∈ s, f k ξ) =
        fun ζ ↦ ∑ k ∈ s, HeisenbergGroupN.leftFieldX j (f k) ζ :=
      funext fun ζ ↦ leftFieldX_sum_of_differentiable s
        (fun k hk ↦ (hf k hk).differentiable two_ne_zero) j ζ
    rw [h1]
    exact leftFieldX_sum_of_differentiable s
      (fun k hk ↦ (differentiable_leftField_of_contDiff (hf k hk) j).1) j η
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : HeisenbergGroupN.leftFieldY j (fun ξ ↦ ∑ k ∈ s, f k ξ) =
        fun ζ ↦ ∑ k ∈ s, HeisenbergGroupN.leftFieldY j (f k) ζ :=
      funext fun ζ ↦ leftFieldY_sum_of_differentiable s
        (fun k hk ↦ (hf k hk).differentiable two_ne_zero) j ζ
    rw [h1]
    exact leftFieldY_sum_of_differentiable s
      (fun k hk ↦ (differentiable_leftField_of_contDiff (hf k hk) j).2) j η

/-- Pairwise disjointness of the supports of $\Delta_{\mathrm{H}} \varphi_{2^{k-1}}$ across
dyadic indices $k \ge 1$. -/
theorem pairwiseDisjoint_support_subLaplacian_quarticCutoff :
    Set.PairwiseDisjoint (Set.Ici (1 : ℕ)) fun k ↦
      Function.support (HeisenbergGroupN.subLaplacian (quarticCutoff (N := N) (2 ^ (k - 1)))) := by
  intro k₁ hk₁ k₂ hk₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro η hη₁ hη₂
  have hb1 : (2 : ℝ) ^ (k₁ - 1) ≤ HeisenbergGroupN.koranyiNorm η ∧
      HeisenbergGroupN.koranyiNorm η < 2 * (2 : ℝ) ^ (k₁ - 1) := by
    by_contra hnot
    exact hη₁ (subLaplacian_quarticCutoff_eq_zero_of_notMem_halfOpenAnnulus
      (pow_pos zero_lt_two _) hnot)
  have hb2 : (2 : ℝ) ^ (k₂ - 1) ≤ HeisenbergGroupN.koranyiNorm η ∧
      HeisenbergGroupN.koranyiNorm η < 2 * (2 : ℝ) ^ (k₂ - 1) := by
    by_contra hnot
    exact hη₂ (subLaplacian_quarticCutoff_eq_zero_of_notMem_halfOpenAnnulus
      (pow_pos zero_lt_two _) hnot)
  have hstep : ∀ {a b : ℕ}, 1 ≤ a → a < b →
      2 * (2 : ℝ) ^ (a - 1) ≤ (2 : ℝ) ^ (b - 1) := by
    intro a b ha hab
    have hpow : 2 * (2 : ℝ) ^ (a - 1) = (2 : ℝ) ^ a := by
      calc 2 * (2 : ℝ) ^ (a - 1) = (2 : ℝ) ^ (a - 1 + 1) := (pow_succ' _ _).symm
        _ = (2 : ℝ) ^ a := by rw [Nat.sub_add_cancel ha]
    rw [hpow]
    exact pow_le_pow_right₀ one_le_two (by omega)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hstep (Set.mem_Ici.mp hk₁) hlt]
  · linarith [hstep (Set.mem_Ici.mp hk₂) hgt]

/-- Pointwise $\lambda$-power identity for the sub-Laplacian of `cesaroDyadicCutoff n`
($\lambda > 0$):
$$|\Delta_{\mathrm{H}} \varphi^{(3)}_n(\eta)|^\lambda = n^{-\lambda} \sum_{k=n+1}^{2n}
|\Delta_{\mathrm{H}} \varphi_{2^{k-1}}(\eta)|^\lambda.$$ -/
theorem abs_subLaplacian_cesaroDyadicCutoff_rpow (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (η : HeisenbergGroupN N) :
    |HeisenbergGroupN.subLaplacian (cesaroDyadicCutoff n) η| ^ lam =
      (n : ℝ) ^ (-lam) * ∑ k ∈ Finset.Icc (n + 1) (2 * n),
        |HeisenbergGroupN.subLaplacian (quarticCutoff (2 ^ (k - 1))) η| ^ lam := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : cesaroDyadicCutoff (N := N) 0 = fun _ ↦ 0 := by ext ζ; simp [cesaroDyadicCutoff]
    rw [h0, subLaplacian_const, abs_zero, Real.zero_rpow hlam.ne',
      Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr hlam.ne'), zero_mul]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlap_eq : HeisenbergGroupN.subLaplacian (cesaroDyadicCutoff n) η =
        (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (n + 1) (2 * n),
          HeisenbergGroupN.subLaplacian (quarticCutoff (2 ^ (k - 1))) η := by
      let S : HeisenbergGroupN N → ℝ :=
        fun ξ ↦ ∑ k ∈ Finset.Icc (n + 1) (2 * n), quarticCutoff (2 ^ (k - 1)) ξ
      have hS_cd : ContDiff ℝ 2 (S ∘ HeisenbergGroupN.equivProd.symm) :=
        ContDiff.sum fun _ _ ↦ contDiff_quarticCutoff _
      have hmul := subLaplacian_mul (f := fun _ : HeisenbergGroupN N ↦ 1 / (n : ℝ)) (g := S)
        contDiffAt_const hS_cd.contDiffAt (η := η)
      have hgrad0 : horizGradInner (fun _ : HeisenbergGroupN N ↦ 1 / (n : ℝ)) S η = 0 := by
        simp [horizGradInner_def, HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def]
      change HeisenbergGroupN.subLaplacian (fun ξ ↦ (1 / (n : ℝ)) * S ξ) η = _
      rw [hmul, hgrad0, subLaplacian_const, mul_zero, add_zero, mul_zero, add_zero,
        subLaplacian_sum _ fun _ _ ↦ contDiff_quarticCutoff _]
    rw [hlap_eq, abs_mul, abs_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (abs_nonneg _),
      one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
    congr 1
    by_cases hex : ∃ k₀ ∈ Finset.Icc (n + 1) (2 * n),
        HeisenbergGroupN.subLaplacian (quarticCutoff (N := N) (2 ^ (k₀ - 1))) η ≠ 0
    · obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hex
      have hzero : ∀ k ∈ Finset.Icc (n + 1) (2 * n), k ≠ k₀ →
          HeisenbergGroupN.subLaplacian (quarticCutoff (N := N) (2 ^ (k - 1))) η = 0 := by
        intro k hk hne
        by_contra hne0
        have hk1 : k ∈ Set.Ici 1 := by have := (Finset.mem_Icc.mp hk).1; simp; omega
        have hk₀1 : k₀ ∈ Set.Ici 1 := by have := (Finset.mem_Icc.mp hk₀_mem).1; simp; omega
        exact Set.disjoint_left.mp
          (pairwiseDisjoint_support_subLaplacian_quarticCutoff hk1 hk₀1 hne) hne0 hk₀_ne
      rw [Finset.sum_eq_single k₀ (fun k hk hne ↦ hzero k hk hne) (fun hnot ↦ absurd hk₀_mem hnot),
        Finset.sum_eq_single k₀
          (fun k hk hne ↦ by rw [hzero k hk hne, abs_zero, Real.zero_rpow hlam.ne'])
          (fun hnot ↦ absurd hk₀_mem hnot)]
    · push Not at hex
      rw [Finset.sum_eq_zero hex, abs_zero, Real.zero_rpow hlam.ne',
        Finset.sum_eq_zero fun k hk ↦ by rw [hex k hk, abs_zero, Real.zero_rpow hlam.ne']]

/-- **Test Function 3 integral scaling bound** (`\eqref{1-16}`): for $\lambda > 0$ and
$\beta = (1 - \lambda)\gamma - 2\lambda + Q \le 0$, there exists $C > 0$ such that for all
$n \ge 1$,
$$K(\mathbf{H}_N, 1, \gamma, \lambda, \varphi^{(3)}_n) \le
C \, n^{-1 + 1/\lambda} 2^{\left(\frac{(1-\lambda)\gamma + Q}{\lambda} - 2\right) n}.$$ -/
theorem cesaroDyadicCutoff_K_le {γ lam : ℝ} (hlam : 0 < lam)
    (hβ : (1 - lam) * γ - 2 * lam + homDim N ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      subLaplacianTestIntegral (wholeDomain N) 1 γ lam (cesaroDyadicCutoff n) ≤
        C * (n : ℝ) ^ (-1 + 1 / lam) *
          (2 : ℝ) ^ ((((1 - lam) * γ + homDim N) / lam - 2) * (n : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hK1⟩ := quarticCutoff_K1_le (N := N) hlam γ
  refine ⟨C₁, hC₁_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let β : ℝ := (1 - lam) * γ - 2 * lam + homDim N
  have hterm_int : ∀ k ∈ Finset.Icc (n + 1) (2 * n),
      IntegrableOn (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
          |HeisenbergGroupN.subLaplacian (quarticCutoff (2 ^ (k - 1))) η| ^ lam)
        (wholeDomain N) := by
    intro k _
    let Rk : ℝ := (2 : ℝ) ^ (k - 1)
    have hRk_pos : 0 < Rk := pow_pos zero_lt_two _
    let Ek : Set (HeisenbergGroupN N) :=
      {η | Rk ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * Rk}
    have hEk_cl : IsClosed Ek :=
      (isClosed_le continuous_const continuous_koranyiNorm).inter
        (isClosed_le continuous_koranyiNorm continuous_const)
    let g : HeisenbergGroupN N → ℝ := fun η ↦
      HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
        |HeisenbergGroupN.subLaplacian (quarticCutoff Rk) η| ^ lam
    have hcont : ContinuousOn g Ek := by
      have hlap_cont := continuous_subLaplacian_of_contDiff (contDiff_quarticCutoff (N := N) Rk)
      refine (((continuous_koranyiNorm.continuousOn).rpow_const fun η hη ↦
        Or.inl (by linarith [hη.1])).mul continuousOn_const).mul ?_
      exact (hlap_cont.abs.continuousOn).rpow_const fun _ _ ↦ Or.inr hlam.le
    have hEk_comp : IsCompact Ek := (isCompact_closedBall_one (2 * Rk)).of_isClosed_subset hEk_cl
      fun η hη ↦ by simpa [mem_closedBall, dist_one_right] using hη.2
    have h_on_Ek : IntegrableOn g Ek := by
      rcases Ek.eq_empty_or_nonempty with hemp | hne
      · simp [hemp]
      · obtain ⟨η₀, _, hmax⟩ := hEk_comp.exists_isMaxOn hne hcont.norm
        refine ((integrableOn_closedBall_const (by positivity : 0 ≤ 2 * Rk) ‖g η₀‖).mono_set
          fun η hη ↦ by simpa [mem_closedBall, dist_one_right] using hη.2).mono'
          (hcont.aestronglyMeasurable hEk_cl.measurableSet)
          (ae_restrict_of_forall_mem hEk_cl.measurableSet fun η hη ↦ hmax hη)
    rw [wholeDomain_def, integrableOn_univ] at *
    refine (h_on_Ek.integrable_indicator hEk_cl.measurableSet).congr (ae_of_all _ fun η ↦ ?_)
    by_cases hη : η ∈ Ek
    · simp [g, hη, Rk]
    · have h0 : HeisenbergGroupN.subLaplacian (quarticCutoff (N := N) Rk) η = 0 :=
        subLaplacian_quarticCutoff_eq_zero_of_notMem_annulus hRk_pos hη
      simp [g, hη, h0, Real.zero_rpow hlam.ne', Rk]
  have hterm_le : ∀ k ∈ Finset.Icc (n + 1) (2 * n),
      (∫ η in wholeDomain N,
        HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
          |HeisenbergGroupN.subLaplacian (quarticCutoff (2 ^ (k - 1))) η| ^ lam) ≤
        C₁ ^ lam * (2 : ℝ) ^ (β * (n : ℝ)) := by
    intro k hk
    let Rk : ℝ := (2 : ℝ) ^ (k - 1)
    have hRk_ge : 1 ≤ Rk := one_le_pow₀ one_le_two
    have hRk_pos : 0 < Rk := pow_pos zero_lt_two _
    have hK := hK1 hRk_ge
    rw [subLaplacianTestIntegral_def] at hK
    have hnonneg : 0 ≤ ∫ η in wholeDomain N,
        HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
          |HeisenbergGroupN.subLaplacian (quarticCutoff Rk) η| ^ lam :=
      setIntegral_nonneg MeasurableSet.univ fun _ _ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)
          zero_le_one) (Real.rpow_nonneg (abs_nonneg _) _)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hK hlam.le
    rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hlam.ne', Real.rpow_one,
      Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hRk_pos.le _),
      ← Real.rpow_mul hRk_pos.le] at hrpow
    have hexp1 : (((1 - lam) * γ + homDim N) / lam - 2) * lam = β := by
      dsimp [β]; field_simp; ring
    rw [hexp1] at hrpow
    refine hrpow.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC₁_pos.le _))
    have hRk_eq : Rk = (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) := by dsimp [Rk]; rw [Real.rpow_natCast]
    rw [hRk_eq, ← Real.rpow_mul zero_le_two]
    have hk1 : (n : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ k - 1 by have := (Finset.mem_Icc.mp hk).1; omega)
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_comm ((k - 1 : ℕ) : ℝ) β ▸ mul_le_mul_of_nonpos_left hk1 hβ)
  have hint_eq : ∫ η in wholeDomain N,
      HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
        |HeisenbergGroupN.subLaplacian (cesaroDyadicCutoff n) η| ^ lam =
      (n : ℝ) ^ (-lam) * ∑ k ∈ Finset.Icc (n + 1) (2 * n),
        ∫ η in wholeDomain N,
          HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
            |HeisenbergGroupN.subLaplacian (quarticCutoff (2 ^ (k - 1))) η| ^ lam := by
    have hfun : (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
          |HeisenbergGroupN.subLaplacian (cesaroDyadicCutoff n) η| ^ lam) =
        fun η ↦ (n : ℝ) ^ (-lam) * ∑ k ∈ Finset.Icc (n + 1) (2 * n),
          (HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
            |HeisenbergGroupN.subLaplacian (quarticCutoff (2 ^ (k - 1))) η| ^ lam) := by
      ext η; rw [abs_subLaplacian_cesaroDyadicCutoff_rpow n hlam η]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, integral_const_mul, wholeDomain_def, setIntegral_univ,
      integral_finset_sum_aux _ fun k hk ↦ by simpa [wholeDomain_def] using hterm_int k hk]
    simp only [setIntegral_univ]
  have hint_le : ∫ η in wholeDomain N,
      HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
        |HeisenbergGroupN.subLaplacian (cesaroDyadicCutoff n) η| ^ lam ≤
      C₁ ^ lam * (n : ℝ) ^ (-lam + 1) * (2 : ℝ) ^ (β * (n : ℝ)) := by
    rw [hint_eq]
    have hsum_le : ∑ k ∈ Finset.Icc (n + 1) (2 * n),
        ∫ η in wholeDomain N,
          HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
            |HeisenbergGroupN.subLaplacian (quarticCutoff (2 ^ (k - 1))) η| ^ lam ≤
        (n : ℝ) * (C₁ ^ lam * (2 : ℝ) ^ (β * (n : ℝ))) := by
      calc ∑ k ∈ Finset.Icc (n + 1) (2 * n), _
          ≤ ∑ _k ∈ Finset.Icc (n + 1) (2 * n), (C₁ ^ lam * (2 : ℝ) ^ (β * (n : ℝ))) :=
            Finset.sum_le_sum hterm_le
        _ = (n : ℝ) * (C₁ ^ lam * (2 : ℝ) ^ (β * (n : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2; omega
    refine (mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hn_pos.le _)).trans_eq ?_
    calc (n : ℝ) ^ (-lam) * ((n : ℝ) * (C₁ ^ lam * (2 : ℝ) ^ (β * (n : ℝ))))
        = ((n : ℝ) ^ (-lam) * (n : ℝ)) * (C₁ ^ lam * (2 : ℝ) ^ (β * (n : ℝ))) := by ring
      _ = C₁ ^ lam * (n : ℝ) ^ (-lam + 1) * (2 : ℝ) ^ (β * (n : ℝ)) := by
          rw [← Real.rpow_add_one hn_pos.ne']; ring
  rw [subLaplacianTestIntegral_def]
  have hnonneg : 0 ≤ ∫ η in wholeDomain N,
      HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
        |HeisenbergGroupN.subLaplacian (cesaroDyadicCutoff n) η| ^ lam :=
    setIntegral_nonneg MeasurableSet.univ fun _ _ ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)
        zero_le_one) (Real.rpow_nonneg (abs_nonneg _) _)
  refine (Real.rpow_le_rpow hnonneg hint_le (one_div_nonneg.mpr hlam.le)).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC₁_pos.le _) (Real.rpow_nonneg hn_pos.le _))
      (Real.rpow_nonneg zero_le_two _),
    Real.mul_rpow (Real.rpow_nonneg hC₁_pos.le _) (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hC₁_pos.le, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul zero_le_two,
    mul_one_div_cancel hlam.ne', Real.rpow_one]
  have hexp_n : (-lam + 1) * (1 / lam) = -1 + 1 / lam := by field_simp
  have hexp_2 : β * (n : ℝ) * (1 / lam) = (((1 - lam) * γ + homDim N) / lam - 2) * (n : ℝ) := by
    dsimp [β]; field_simp; ring
  rw [hexp_n, hexp_2]

/-- Pairwise disjointness of the supports of $|\nabla_{\mathrm{H}} \varphi_{2^{k-1}}|^2$ across
dyadic indices $k \ge 1$. -/
theorem pairwiseDisjoint_support_horizGradNormSq_quarticCutoff :
    Set.PairwiseDisjoint (Set.Ici (1 : ℕ)) fun k ↦
      Function.support (horizGradNormSq (quarticCutoff (N := N) (2 ^ (k - 1)))) := by
  intro k₁ hk₁ k₂ hk₂ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro η hη₁ hη₂
  have hb1 : (2 : ℝ) ^ (k₁ - 1) ≤ HeisenbergGroupN.koranyiNorm η ∧
      HeisenbergGroupN.koranyiNorm η < 2 * (2 : ℝ) ^ (k₁ - 1) := by
    by_contra hnot
    have hg0 := horizGradNorm_quarticCutoff_eq_zero_of_notMem_halfOpenAnnulus
      (pow_pos zero_lt_two _) hnot
    exact hη₁ (by rw [← horizGradNorm_sq, hg0, zero_pow two_ne_zero])
  have hb2 : (2 : ℝ) ^ (k₂ - 1) ≤ HeisenbergGroupN.koranyiNorm η ∧
      HeisenbergGroupN.koranyiNorm η < 2 * (2 : ℝ) ^ (k₂ - 1) := by
    by_contra hnot
    have hg0 := horizGradNorm_quarticCutoff_eq_zero_of_notMem_halfOpenAnnulus
      (pow_pos zero_lt_two _) hnot
    exact hη₂ (by rw [← horizGradNorm_sq, hg0, zero_pow two_ne_zero])
  have hstep : ∀ {a b : ℕ}, 1 ≤ a → a < b →
      2 * (2 : ℝ) ^ (a - 1) ≤ (2 : ℝ) ^ (b - 1) := by
    intro a b ha hab
    have hpow : 2 * (2 : ℝ) ^ (a - 1) = (2 : ℝ) ^ a := by
      calc 2 * (2 : ℝ) ^ (a - 1) = (2 : ℝ) ^ (a - 1 + 1) := (pow_succ' _ _).symm
        _ = (2 : ℝ) ^ a := by rw [Nat.sub_add_cancel ha]
    rw [hpow]
    exact pow_le_pow_right₀ one_le_two (by omega)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hstep (Set.mem_Ici.mp hk₁) hlt]
  · linarith [hstep (Set.mem_Ici.mp hk₂) hgt]

/-- Pointwise $\lambda$-power identity for the squared horizontal gradient of
`cesaroDyadicCutoff n` ($\lambda > 0$):
$$(|\nabla_{\mathrm{H}} \varphi^{(3)}_n(\eta)|^2)^\lambda = n^{-2\lambda} \sum_{k=n+1}^{2n}
(|\nabla_{\mathrm{H}} \varphi_{2^{k-1}}(\eta)|^2)^\lambda.$$ -/
theorem horizGradNormSq_cesaroDyadicCutoff_rpow (n : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (η : HeisenbergGroupN N) :
    horizGradNormSq (cesaroDyadicCutoff n) η ^ lam =
      (n : ℝ) ^ (-2 * lam) * ∑ k ∈ Finset.Icc (n + 1) (2 * n),
        horizGradNormSq (quarticCutoff (2 ^ (k - 1))) η ^ lam := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : cesaroDyadicCutoff (N := N) 0 = fun _ ↦ 0 := by ext ζ; simp [cesaroDyadicCutoff]
    have hg0 : horizGradNormSq (fun _ : HeisenbergGroupN N ↦ (0 : ℝ)) η = 0 := by
      simp [horizGradNormSq_def, HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def]
    rw [h0, hg0, Real.zero_rpow hlam.ne', Nat.cast_zero,
      Real.zero_rpow (by linarith : -2 * lam ≠ 0), zero_mul]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let S : HeisenbergGroupN N → ℝ :=
      fun ξ ↦ ∑ k ∈ Finset.Icc (n + 1) (2 * n), quarticCutoff (2 ^ (k - 1)) ξ
    have hS_diff : Differentiable ℝ (S ∘ HeisenbergGroupN.equivProd.symm) :=
      ((ContDiff.sum fun _ _ ↦ contDiff_quarticCutoff _) : ContDiff ℝ 2 _).differentiable
        two_ne_zero
    have hsq_eq : horizGradNormSq (cesaroDyadicCutoff n) η =
        (1 / (n : ℝ)) ^ 2 * horizGradNormSq S η := by
      rw [horizGradNormSq_def, horizGradNormSq_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hX := leftFieldX_mul (f := fun _ : HeisenbergGroupN N ↦ 1 / (n : ℝ)) (g := S) (η := η)
        (differentiableAt_const _) hS_diff.differentiableAt j
      have hY := leftFieldY_mul (f := fun _ : HeisenbergGroupN N ↦ 1 / (n : ℝ)) (g := S) (η := η)
        (differentiableAt_const _) hS_diff.differentiableAt j
      have hcX :
          HeisenbergGroupN.leftFieldX j (fun _ : HeisenbergGroupN N ↦ 1 / (n : ℝ)) η = 0 := by
        simp [HeisenbergGroupN.leftFieldX_def]
      have hcY :
          HeisenbergGroupN.leftFieldY j (fun _ : HeisenbergGroupN N ↦ 1 / (n : ℝ)) η = 0 := by
        simp [HeisenbergGroupN.leftFieldY_def]
      change HeisenbergGroupN.leftFieldX j (fun ξ ↦ (1 / (n : ℝ)) * S ξ) η ^ 2 +
        HeisenbergGroupN.leftFieldY j (fun ξ ↦ (1 / (n : ℝ)) * S ξ) η ^ 2 = _
      rw [hX, hY, hcX, hcY]; ring
    rw [hsq_eq, Real.mul_rpow (by positivity) (horizGradNormSq_nonneg _ _),
      ← Real.rpow_natCast (1 / (n : ℝ)) 2, ← Real.rpow_mul (by positivity),
      one_div, Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le, Nat.cast_ofNat, neg_mul]
    congr 1
    have hX_zero_of_sq : ∀ {k : ℕ}, horizGradNormSq (quarticCutoff (N := N) (2 ^ (k - 1))) η = 0 →
        ∀ j : Fin N, HeisenbergGroupN.leftFieldX j (quarticCutoff (2 ^ (k - 1))) η = 0 ∧
          HeisenbergGroupN.leftFieldY j (quarticCutoff (2 ^ (k - 1))) η = 0 := by
      intro k hsq j
      have hle : HeisenbergGroupN.leftFieldX j (quarticCutoff (2 ^ (k - 1))) η ^ 2 +
          HeisenbergGroupN.leftFieldY j (quarticCutoff (2 ^ (k - 1))) η ^ 2 ≤
          horizGradNormSq (quarticCutoff (2 ^ (k - 1))) η :=
        Finset.single_le_sum (f := fun i ↦
          HeisenbergGroupN.leftFieldX i (quarticCutoff (2 ^ (k - 1))) η ^ 2 +
            HeisenbergGroupN.leftFieldY i (quarticCutoff (2 ^ (k - 1))) η ^ 2)
          (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
      rw [hsq] at hle
      exact ⟨by nlinarith [
          sq_nonneg (HeisenbergGroupN.leftFieldX j (quarticCutoff (2 ^ (k - 1))) η),
          sq_nonneg (HeisenbergGroupN.leftFieldY j (quarticCutoff (2 ^ (k - 1))) η)],
        by nlinarith [sq_nonneg (HeisenbergGroupN.leftFieldX j (quarticCutoff (2 ^ (k - 1))) η),
          sq_nonneg (HeisenbergGroupN.leftFieldY j (quarticCutoff (2 ^ (k - 1))) η)]⟩
    have hk_diff : ∀ k ∈ Finset.Icc (n + 1) (2 * n),
        Differentiable ℝ (quarticCutoff (N := N) (2 ^ (k - 1)) ∘ HeisenbergGroupN.equivProd.symm) :=
      fun k _ ↦ (contDiff_quarticCutoff _).differentiable two_ne_zero
    by_cases hex : ∃ k₀ ∈ Finset.Icc (n + 1) (2 * n),
        horizGradNormSq (quarticCutoff (N := N) (2 ^ (k₀ - 1))) η ≠ 0
    · obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hex
      have hzero : ∀ k ∈ Finset.Icc (n + 1) (2 * n), k ≠ k₀ →
          horizGradNormSq (quarticCutoff (N := N) (2 ^ (k - 1))) η = 0 := by
        intro k hk hne
        by_contra hne0
        have hk1 : k ∈ Set.Ici 1 := by have := (Finset.mem_Icc.mp hk).1; simp; omega
        have hk₀1 : k₀ ∈ Set.Ici 1 := by have := (Finset.mem_Icc.mp hk₀_mem).1; simp; omega
        exact Set.disjoint_left.mp
          (pairwiseDisjoint_support_horizGradNormSq_quarticCutoff hk1 hk₀1 hne) hne0 hk₀_ne
      have hS_sq : horizGradNormSq S η = horizGradNormSq (quarticCutoff (2 ^ (k₀ - 1))) η := by
        rw [horizGradNormSq_def, horizGradNormSq_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [leftFieldX_sum_of_differentiable _ hk_diff j η,
          leftFieldY_sum_of_differentiable _ hk_diff j η,
          Finset.sum_eq_single k₀ (fun k hk hne ↦ (hX_zero_of_sq (hzero k hk hne) j).1)
            (fun hnot ↦ absurd hk₀_mem hnot),
          Finset.sum_eq_single k₀ (fun k hk hne ↦ (hX_zero_of_sq (hzero k hk hne) j).2)
            (fun hnot ↦ absurd hk₀_mem hnot)]
      rw [hS_sq, Finset.sum_eq_single k₀
        (fun k hk hne ↦ by rw [hzero k hk hne, Real.zero_rpow hlam.ne'])
        (fun hnot ↦ absurd hk₀_mem hnot)]
    · push Not at hex
      have hS_sq : horizGradNormSq S η = 0 := by
        rw [horizGradNormSq_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [leftFieldX_sum_of_differentiable _ hk_diff j η,
          leftFieldY_sum_of_differentiable _ hk_diff j η,
          Finset.sum_eq_zero (fun k hk ↦ (hX_zero_of_sq (hex k hk) j).1),
          Finset.sum_eq_zero (fun k hk ↦ (hX_zero_of_sq (hex k hk) j).2)]
        simp
      rw [hS_sq, Real.zero_rpow hlam.ne',
        Finset.sum_eq_zero fun k hk ↦ by rw [hex k hk, Real.zero_rpow hlam.ne']]

/-- **Test Function 3 squared-gradient scaling bound**: for $\lambda > 0$ and
$\beta = (1 - \lambda)\gamma - 2\lambda + Q \le 0$, there exists $C > 0$ such that for all
$n \ge 1$,
$$M(\mathbf{H}_N, 1, \gamma, \lambda, \varphi^{(3)}_n) \le
C \, n^{-1 + 1/\lambda} 2^{\left(\frac{(1-\lambda)\gamma + Q}{\lambda} - 2\right) n}.$$ -/
theorem cesaroDyadicCutoff_M_le {γ lam : ℝ} (hlam : 0 < lam)
    (hβ : (1 - lam) * γ - 2 * lam + homDim N ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      gradSqTestIntegral (wholeDomain N) 1 γ lam (cesaroDyadicCutoff n) ≤
        C * (n : ℝ) ^ (-1 + 1 / lam) *
          (2 : ℝ) ^ ((((1 - lam) * γ + homDim N) / lam - 2) * (n : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hM1⟩ := quarticCutoff_M1_le (N := N) hlam γ
  refine ⟨C₁, hC₁_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  let β : ℝ := (1 - lam) * γ - 2 * lam + homDim N
  have hterm_int : ∀ k ∈ Finset.Icc (n + 1) (2 * n),
      IntegrableOn (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
          horizGradNormSq (quarticCutoff (2 ^ (k - 1))) η ^ lam)
        (wholeDomain N) := by
    intro k _
    let Rk : ℝ := (2 : ℝ) ^ (k - 1)
    have hRk_pos : 0 < Rk := pow_pos zero_lt_two _
    let Ek : Set (HeisenbergGroupN N) :=
      {η | Rk ≤ HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η ≤ 2 * Rk}
    have hEk_cl : IsClosed Ek :=
      (isClosed_le continuous_const continuous_koranyiNorm).inter
        (isClosed_le continuous_koranyiNorm continuous_const)
    let g : HeisenbergGroupN N → ℝ := fun η ↦
      HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
        horizGradNormSq (quarticCutoff Rk) η ^ lam
    have hcont : ContinuousOn g Ek := by
      have hsq_cont : Continuous (horizGradNormSq (quarticCutoff (N := N) Rk)) := by
        rw [show horizGradNormSq (quarticCutoff (N := N) Rk) =
            fun η ↦ horizGradNorm (quarticCutoff Rk) η ^ 2 from
          funext fun η ↦ (horizGradNorm_sq _ η).symm]
        exact (continuous_horizGradNorm_of_contDiff (contDiff_quarticCutoff Rk)).pow 2
      refine (((continuous_koranyiNorm.continuousOn).rpow_const fun η hη ↦
        Or.inl (by linarith [hη.1])).mul continuousOn_const).mul ?_
      exact (hsq_cont.continuousOn).rpow_const fun _ _ ↦ Or.inr hlam.le
    have hEk_comp : IsCompact Ek := (isCompact_closedBall_one (2 * Rk)).of_isClosed_subset hEk_cl
      fun η hη ↦ by simpa [mem_closedBall, dist_one_right] using hη.2
    have h_on_Ek : IntegrableOn g Ek := by
      rcases Ek.eq_empty_or_nonempty with hemp | hne
      · simp [hemp]
      · obtain ⟨η₀, _, hmax⟩ := hEk_comp.exists_isMaxOn hne hcont.norm
        refine ((integrableOn_closedBall_const (by positivity : 0 ≤ 2 * Rk) ‖g η₀‖).mono_set
          fun η hη ↦ by simpa [mem_closedBall, dist_one_right] using hη.2).mono'
          (hcont.aestronglyMeasurable hEk_cl.measurableSet)
          (ae_restrict_of_forall_mem hEk_cl.measurableSet fun η hη ↦ hmax hη)
    rw [wholeDomain_def, integrableOn_univ] at *
    refine (h_on_Ek.integrable_indicator hEk_cl.measurableSet).congr (ae_of_all _ fun η ↦ ?_)
    by_cases hη : η ∈ Ek
    · simp [g, hη, Rk]
    · have h0 : horizGradNorm (quarticCutoff (N := N) Rk) η = 0 :=
        horizGradNorm_quarticCutoff_eq_zero_of_notMem_annulus hRk_pos hη
      have hsq0 : horizGradNormSq (quarticCutoff (N := N) Rk) η = 0 := by
        rw [← horizGradNorm_sq, h0, zero_pow two_ne_zero]
      simp [g, hη, hsq0, Real.zero_rpow hlam.ne', Rk]
  have hterm_le : ∀ k ∈ Finset.Icc (n + 1) (2 * n),
      (∫ η in wholeDomain N,
        HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
          horizGradNormSq (quarticCutoff (2 ^ (k - 1))) η ^ lam) ≤
        C₁ ^ lam * (2 : ℝ) ^ (β * (n : ℝ)) := by
    intro k hk
    let Rk : ℝ := (2 : ℝ) ^ (k - 1)
    have hRk_ge : 1 ≤ Rk := one_le_pow₀ one_le_two
    have hRk_pos : 0 < Rk := pow_pos zero_lt_two _
    have hM := hM1 hRk_ge
    rw [gradSqTestIntegral_def] at hM
    have hnonneg : 0 ≤ ∫ η in wholeDomain N,
        HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
          horizGradNormSq (quarticCutoff Rk) η ^ lam :=
      setIntegral_nonneg MeasurableSet.univ fun _ _ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)
          zero_le_one) (Real.rpow_nonneg (horizGradNormSq_nonneg _ _) _)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hnonneg _) hM hlam.le
    rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hlam.ne', Real.rpow_one,
      Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hRk_pos.le _),
      ← Real.rpow_mul hRk_pos.le] at hrpow
    have hexp1 : (((1 - lam) * γ + homDim N) / lam - 2) * lam = β := by
      dsimp [β]; field_simp; ring
    rw [hexp1] at hrpow
    refine hrpow.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC₁_pos.le _))
    have hRk_eq : Rk = (2 : ℝ) ^ ((k - 1 : ℕ) : ℝ) := by dsimp [Rk]; rw [Real.rpow_natCast]
    rw [hRk_eq, ← Real.rpow_mul zero_le_two]
    have hk1 : (n : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n ≤ k - 1 by have := (Finset.mem_Icc.mp hk).1; omega)
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_comm ((k - 1 : ℕ) : ℝ) β ▸ mul_le_mul_of_nonpos_left hk1 hβ)
  have hint_eq : ∫ η in wholeDomain N,
      HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
        horizGradNormSq (cesaroDyadicCutoff n) η ^ lam =
      (n : ℝ) ^ (-2 * lam) * ∑ k ∈ Finset.Icc (n + 1) (2 * n),
        ∫ η in wholeDomain N,
          HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
            horizGradNormSq (quarticCutoff (2 ^ (k - 1))) η ^ lam := by
    have hfun : (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
          horizGradNormSq (cesaroDyadicCutoff n) η ^ lam) =
        fun η ↦ (n : ℝ) ^ (-2 * lam) * ∑ k ∈ Finset.Icc (n + 1) (2 * n),
          (HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
            horizGradNormSq (quarticCutoff (2 ^ (k - 1))) η ^ lam) := by
      ext η; rw [horizGradNormSq_cesaroDyadicCutoff_rpow n hlam η]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, integral_const_mul, wholeDomain_def, setIntegral_univ,
      integral_finset_sum_aux _ fun k hk ↦ by simpa [wholeDomain_def] using hterm_int k hk]
    simp only [setIntegral_univ]
  have hint_le : ∫ η in wholeDomain N,
      HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
        horizGradNormSq (cesaroDyadicCutoff n) η ^ lam ≤
      C₁ ^ lam * (n : ℝ) ^ (-lam + 1) * (2 : ℝ) ^ (β * (n : ℝ)) := by
    rw [hint_eq]
    have hsum_le : ∑ k ∈ Finset.Icc (n + 1) (2 * n),
        ∫ η in wholeDomain N,
          HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
            horizGradNormSq (quarticCutoff (2 ^ (k - 1))) η ^ lam ≤
        (n : ℝ) * (C₁ ^ lam * (2 : ℝ) ^ (β * (n : ℝ))) := by
      calc ∑ k ∈ Finset.Icc (n + 1) (2 * n), _
          ≤ ∑ _k ∈ Finset.Icc (n + 1) (2 * n), (C₁ ^ lam * (2 : ℝ) ^ (β * (n : ℝ))) :=
            Finset.sum_le_sum hterm_le
        _ = (n : ℝ) * (C₁ ^ lam * (2 : ℝ) ^ (β * (n : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2; omega
    have hn_pow_le : (n : ℝ) ^ (-2 * lam) ≤ (n : ℝ) ^ (-lam) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    refine (mul_le_mul hn_pow_le hsum_le
      (Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg MeasurableSet.univ fun _ _ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)
          zero_le_one) (Real.rpow_nonneg (horizGradNormSq_nonneg _ _) _))
      (Real.rpow_nonneg hn_pos.le _)).trans_eq ?_
    calc (n : ℝ) ^ (-lam) * ((n : ℝ) * (C₁ ^ lam * (2 : ℝ) ^ (β * (n : ℝ))))
        = ((n : ℝ) ^ (-lam) * (n : ℝ)) * (C₁ ^ lam * (2 : ℝ) ^ (β * (n : ℝ))) := by ring
      _ = C₁ ^ lam * (n : ℝ) ^ (-lam + 1) * (2 : ℝ) ^ (β * (n : ℝ)) := by
          rw [← Real.rpow_add_one hn_pos.ne']; ring
  rw [gradSqTestIntegral_def]
  have hnonneg : 0 ≤ ∫ η in wholeDomain N,
      HeisenbergGroupN.koranyiNorm η ^ ((1 - lam) * γ) * 1 *
        horizGradNormSq (cesaroDyadicCutoff n) η ^ lam :=
    setIntegral_nonneg MeasurableSet.univ fun _ _ ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)
        zero_le_one) (Real.rpow_nonneg (horizGradNormSq_nonneg _ _) _)
  refine (Real.rpow_le_rpow hnonneg hint_le (one_div_nonneg.mpr hlam.le)).trans_eq ?_
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hC₁_pos.le _) (Real.rpow_nonneg hn_pos.le _))
      (Real.rpow_nonneg zero_le_two _),
    Real.mul_rpow (Real.rpow_nonneg hC₁_pos.le _) (Real.rpow_nonneg hn_pos.le _),
    ← Real.rpow_mul hC₁_pos.le, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul zero_le_two,
    mul_one_div_cancel hlam.ne', Real.rpow_one]
  have hexp_n : (-lam + 1) * (1 / lam) = -1 + 1 / lam := by field_simp
  have hexp_2 : β * (n : ℝ) * (1 / lam) = (((1 - lam) * γ + homDim N) / lam - 2) * (n : ℝ) := by
    dsimp [β]; field_simp; ring
  rw [hexp_n, hexp_2]

end TestFunction3

end Papers.arxiv_2106_01724
