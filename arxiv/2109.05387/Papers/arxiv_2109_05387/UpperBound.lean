module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Levin, Chandan Tankala, "Fast
   mixing of a randomized shift-register Markov chain", arXiv:2109.05387,
   https://arxiv.org/abs/2109.05387. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SpectralDecomposition
public import Papers.arxiv_2109_05387.Defs

/-!
# Fourier Analysis and Upper Bound for the Randomized Shift-Register Chain

Discrete Walsh–Fourier analysis on $(\mathbb{Z}/2\mathbb{Z})^n$ (`Fin n → ZMod 2`), exact
factorization of the $(n + 1)$-step Fourier coefficients of `shiftRegisterChain`, discrete valley
unimodality of the binomial-power summands, and the upper bound $d_n(n + 1) \le 2 / n$ on worst-case
total-variation distance to uniformity.

## Main declarations

* `Papers.arxiv_2109_05387.sum_zmod2Sign_eq_sub_two_mul_hammingNorm`,
  `Papers.arxiv_2109_05387.shiftRegisterFourier`,
  `Papers.arxiv_2109_05387.two_pow_mul_l2Dist_shiftRegisterChain_pow_sq`,
  `Papers.arxiv_2109_05387.tvDistVec_shiftRegisterChain_pow_sq_le`,
  `Papers.arxiv_2109_05387.shiftRegisterFourier_eq_mul_prod`: hypercube character-sum identity,
  Walsh–Fourier transform of `shiftRegisterChain`, product factorization, and Parseval/Plancherel
  total-variation upper bound.
* `Papers.arxiv_2109_05387.shiftRegisterFourier_succ_eq_prod_factors`,
  `Papers.arxiv_2109_05387.shiftRegisterFourier_succ_eq`,
  `Papers.arxiv_2109_05387.shiftRegisterFourier_succ_eq_zero_of_hammingNorm_eq_one`,
  `Papers.arxiv_2109_05387.shiftRegisterFourier_succ_eq_zero_of_hammingNorm_eq_self`,
  `Papers.arxiv_2109_05387.sum_shiftRegisterFourier_succ_sq`,
  `Papers.arxiv_2109_05387.sum_shiftRegisterFourier_succ_sq_le_sum_binomPowerTerm`: $(n + 1)$-step
  factorization and Hamming-shell sum.
* `Papers.arxiv_2109_05387.binomPowerTerm`, `Papers.arxiv_2109_05387.binomPowerTerm_sub`,
  `Papers.arxiv_2109_05387.binomPowerTerm_le_of_le_of_le_sub`,
  `binomPowerTerm_le_inv_sq`, `binomPowerTerm_sub_one_le_inv`,
  `Papers.arxiv_2109_05387.sum_binomPowerTerm_le_add_inv`,
  `sum_binomPowerTerm_le_two_div`: binomial-power summand $h(n, k)$, discrete
  valley unimodality, endpoint bounds, and summed upper bounds.
* `Papers.arxiv_2109_05387.sum_shiftRegisterFourier_succ_sq_le`,
  `Papers.arxiv_2109_05387.tvDistVec_shiftRegisterChain_pow_succ_le`,
  `Papers.arxiv_2109_05387.shiftRegisterTvProfile_succ_le`,
  `Papers.arxiv_2109_05387.shiftRegisterTvProfile_succ_le_of_five_le`,
  `shiftRegisterTvProfile_succ_eq_zero_of_le_two`: $16 / n^2$ Fourier-square sum
  bound, upper bound $d_n(n + 1) \le 2 / n$, and exact uniformity for $n \in \{1, 2\}$.

## Source correspondence

`hypercube_revised.tex` (`\label{section:5}`):
* `\label{eq:5.3}`, `\label{eq:5.4}`: `BooleanFunction.zmod2Sign`,
  `shiftRegisterFourier`, `shiftRegisterFourier_eq_mul_prod`.
* `\label{lemma:5.1}`: `Papers.arxiv_2109_05387.shiftRegisterMatrix_pow_succ_eq_one` (used in
  `Papers.arxiv_2109_05387.shiftRegisterFourier_succ_eq_prod_factors`).
* `\label{lemma:5.2}`: `Papers.arxiv_2109_05387.two_pow_mul_l2Dist_shiftRegisterChain_pow_sq`,
  `Papers.arxiv_2109_05387.tvDistVec_shiftRegisterChain_pow_sq_le`.
* `\label{eq:hnk}`, `\label{lemma:5.6}`: `Papers.arxiv_2109_05387.binomPowerTerm`,
  `Papers.arxiv_2109_05387.binomPowerTerm_le_of_le_of_le_sub`,
  `binomPowerTerm_le_inv_sq`, `binomPowerTerm_sub_one_le_inv`.
* `\label{eq:secondcase}`, `\label{eq:fac1}`, `\label{eq:5.5}`, `\label{eq:5.6}`:
  `Papers.arxiv_2109_05387.sum_zmod2Sign_eq_sub_two_mul_hammingNorm`,
  `Papers.arxiv_2109_05387.shiftRegisterFourier_succ_eq_prod_factors`,
  `Papers.arxiv_2109_05387.shiftRegisterFourier_succ_eq`,
  `Papers.arxiv_2109_05387.shiftRegisterFourier_succ_eq_zero_of_hammingNorm_eq_one`,
  `Papers.arxiv_2109_05387.shiftRegisterFourier_succ_eq_zero_of_hammingNorm_eq_self`,
  `Papers.arxiv_2109_05387.sum_shiftRegisterFourier_succ_sq`,
  `Papers.arxiv_2109_05387.sum_shiftRegisterFourier_succ_sq_le_sum_binomPowerTerm`.
* `\label{eq:finbound}`, `\label{thm:main}`(i):
  `Papers.arxiv_2109_05387.sum_binomPowerTerm_le_add_inv`,
  `Papers.arxiv_2109_05387.sum_binomPowerTerm_le_two_div`,
  `Papers.arxiv_2109_05387.sum_shiftRegisterFourier_succ_sq_le`,
  `Papers.arxiv_2109_05387.tvDistVec_shiftRegisterChain_pow_succ_le`,
  `Papers.arxiv_2109_05387.shiftRegisterTvProfile_succ_le`,
  `Papers.arxiv_2109_05387.shiftRegisterTvProfile_succ_le_of_five_le`.

## Formalization notes

In Equations (19) and (20) (lines 490 and 508–516), discarding the factor
$(1 - k / n)^2$ and replacing $(k - 1) / n$ by $k / n$ weakens the bound on
$\sum_{y \ne 0} \widehat{Q_1^{n+1}}(x, y)^2$ from $O(1 / n^2)$ to $2 / n$ (which after
Lemma 2 would yield $O(1 / \sqrt{n})$ rather than $2 / n$). Bounding the exact identity
on line 489 directly via valley unimodality of $h(n, k)$ gives
$\sum_{y \ne 0} \widehat{Q_1^{n+1}}(x, y)^2 \le 16 / n^2$ and hence $d_n(n + 1) \le 2 / n$ as
claimed in Theorem 1(i) (and in fact for every $n \ge 1$); the paper's intermediate bound
Equation (20) on $\sum_{k=2}^{n-1} h(n, k)$ is also formalized directly as
`Papers.arxiv_2109_05387.sum_binomPowerTerm_le_add_inv` and
`Papers.arxiv_2109_05387.sum_binomPowerTerm_le_two_div`.
-/

@[expose] public section

open scoped BigOperators Matrix
open BooleanFunction Finset ProbabilityTheory

namespace Papers.arxiv_2109_05387

/-! ### 1. Character sum identity on `Fin n → ZMod 2` -/

section ZMod2Character

private lemma zmod2Sign_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmod2Sign (∑ i ∈ s, f i) = ∏ i ∈ s, zmod2Sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, zmod2Sign_add, prod_insert ha, ih]

private lemma sq_zmod2Sign (a : ZMod 2) : zmod2Sign a ^ 2 = 1 := by
  rw [sq, zmod2Sign_mul_self]

/-- Summing `BooleanFunction.zmod2Sign (y i)` over `i : Fin n` yields `n - 2 * hammingNorm y`. -/
theorem sum_zmod2Sign_eq_sub_two_mul_hammingNorm {n : ℕ} (y : Fin n → ZMod 2) :
    ∑ i : Fin n, zmod2Sign (y i) = (n : ℝ) - 2 * (hammingNorm y : ℝ) := by
  have hterm (i : Fin n) : zmod2Sign (y i) = 1 - 2 * (if y i = 1 then (1 : ℝ) else 0) := by
    generalize y i = a
    rcases (by revert a; decide : a = 0 ∨ a = 1) with rfl | rfl <;> simp
    norm_num
  simp_rw [hterm, sum_sub_distrib, ← mul_sum, ← hammingNorm_zmod2_eq_sum_ite]
  simp

end ZMod2Character

/-! ### 2. Walsh–Fourier transform of `shiftRegisterChain` and Plancherel upper bound -/

section ShiftRegisterFourier

/-- Walsh–Fourier transform `∑ z, (-1)^(y ⬝ᵥ z) * (Q₁^t)(x, z)` of the `t`-step row distribution of
`shiftRegisterChain n` starting at `x`. -/
noncomputable def shiftRegisterFourier (n t : ℕ) (x y : Fin n → ZMod 2) : ℝ :=
  ∑ z : Fin n → ZMod 2, zmod2Sign (y ⬝ᵥ z) * (shiftRegisterChain n ^ t) x z

lemma shiftRegisterFourier_def (n t : ℕ) (x y : Fin n → ZMod 2) : shiftRegisterFourier n t x y =
    ∑ z : Fin n → ZMod 2, zmod2Sign (y ⬝ᵥ z) * (shiftRegisterChain n ^ t) x z := rfl

@[simp, grind =] lemma shiftRegisterFourier_zero_step (n : ℕ) (x y : Fin n → ZMod 2) :
    shiftRegisterFourier n 0 x y = zmod2Sign (y ⬝ᵥ x) := by
  rw [shiftRegisterFourier_def, pow_zero, Fintype.sum_eq_single x]
  · simp
  · intro z hz; simp [Matrix.one_apply_ne (Ne.symm hz)]

@[simp, grind =] lemma shiftRegisterFourier_zero_right (n t : ℕ) (x : Fin n → ZMod 2) :
    shiftRegisterFourier n t x 0 = 1 := by
  simp only [shiftRegisterFourier_def, zero_dotProduct, zmod2Sign_zero, one_mul]
  exact ((isStochasticMatrix_shiftRegisterChain n).pow t).row_sum x

/-- Parseval identity expressing `2 ^ n * l2Dist ((Q₁^t) x) π ^ 2` as the sum of squared nonzero
Walsh–Fourier coefficients. -/
theorem two_pow_mul_l2Dist_shiftRegisterChain_pow_sq {n : ℕ} (t : ℕ) (x : Fin n → ZMod 2) :
    (2 : ℝ) ^ n * l2Dist ((shiftRegisterChain n ^ t) x) (uniformDist (Fin n → ZMod 2)) ^ 2 =
      ∑ y ∈ univ.erase 0, shiftRegisterFourier n t x y ^ 2 := by
  set p : (Fin n → ZMod 2) → ℝ := (shiftRegisterChain n ^ t) x
  set u : (Fin n → ZMod 2) → ℝ := uniformDist (Fin n → ZMod 2)
  have hu : u = fun _ ↦ ((2 : ℝ) ^ n)⁻¹ := funext (uniformDist_hypercube_apply n)
  have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by simp
  have hp_wf (y : Fin n → ZMod 2) :
      walshFourier p (dotProductDualEquiv n y) =
        ((2 : ℝ) ^ n)⁻¹ * shiftRegisterFourier n t x y := by
    rw [walshFourier_apply, hcard, shiftRegisterFourier_def]
    congr 1
    exact sum_congr rfl fun z _ ↦ by rw [dotProductDualEquiv_apply, mul_comm]
  have h0_wf : walshFourier (p - u) (dotProductDualEquiv n 0) = 0 := by
    rw [walshFourier_sub, hp_wf 0, map_zero, hu, walshFourier_const_zero,
      shiftRegisterFourier_zero_right, mul_one, sub_self]
  have hne_wf {y : Fin n → ZMod 2} (hy : y ≠ 0) :
      walshFourier (p - u) (dotProductDualEquiv n y) =
        ((2 : ℝ) ^ n)⁻¹ * shiftRegisterFourier n t x y := by
    have hγ : dotProductDualEquiv n y ≠ 0 :=
      fun h ↦ hy ((dotProductDualEquiv n).injective (h.trans (map_zero _).symm))
    rw [walshFourier_sub, hp_wf y, hu, walshFourier_const_of_ne _ hγ, sub_zero]
  let instDual : Fintype (Module.Dual (ZMod 2) (Fin n → ZMod 2)) :=
    Fintype.ofEquiv (Fin n → ZMod 2) (dotProductDualEquiv n).toEquiv
  have hparseval :
      ∑ y : Fin n → ZMod 2, walshFourier (p - u) (dotProductDualEquiv n y) ^ 2 =
        ((2 : ℝ) ^ n)⁻¹ * l2Dist p u ^ 2 := by
    have hsum := @sum_walshFourier_sq (Fin n → ZMod 2) _ _ _ instDual (p - u)
    have heq : ∑ y : Fin n → ZMod 2, walshFourier (p - u) (dotProductDualEquiv n y) ^ 2 =
        @Finset.sum _ _ _ (@Finset.univ _ instDual) (fun γ ↦ walshFourier (p - u) γ ^ 2) :=
      @Fintype.sum_equiv (Fin n → ZMod 2) (Module.Dual (ZMod 2) (Fin n → ZMod 2)) ℝ _ instDual _
        (dotProductDualEquiv n).toEquiv
        (fun y ↦ walshFourier (p - u) (dotProductDualEquiv n y) ^ 2)
        (fun γ ↦ walshFourier (p - u) γ ^ 2) fun _ ↦ rfl
    rw [heq, hsum, hcard, l2Dist_apply, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rfl
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin n → ZMod 2)), h0_wf, zero_pow (by decide : 2 ≠ 0),
    zero_add] at hparseval
  have hrewrite :
      ∑ y ∈ univ.erase (0 : Fin n → ZMod 2),
          walshFourier (p - u) (dotProductDualEquiv n y) ^ 2 =
        (((2 : ℝ) ^ n)⁻¹) ^ 2 * ∑ y ∈ univ.erase 0, shiftRegisterFourier n t x y ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun y hy ↦ by rw [hne_wf (mem_erase.mp hy).1, mul_pow]
  rw [hrewrite] at hparseval
  have hpow0 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hmul := congrArg (((2 : ℝ) ^ n) ^ 2 * ·) hparseval
  field_simp [hpow0] at hmul
  linarith

/-- Upper bound on the squared total-variation distance from `(shiftRegisterChain n ^ t) x` to
`uniformDist` in terms of nonzero Walsh–Fourier coefficients. -/
theorem tvDistVec_shiftRegisterChain_pow_sq_le {n : ℕ} (t : ℕ) (x : Fin n → ZMod 2) :
    tvDistVec ((shiftRegisterChain n ^ t) x) (uniformDist (Fin n → ZMod 2)) ^ 2 ≤
      (1 / 4 : ℝ) * ∑ y ∈ univ.erase 0, shiftRegisterFourier n t x y ^ 2 := by
  have hcs := tvDistVec_le_half_sqrt_card_mul_l2Dist ((shiftRegisterChain n ^ t) x)
    (uniformDist (Fin n → ZMod 2))
  have hnn := tvDistVec_nonneg ((shiftRegisterChain n ^ t) x) (uniformDist (Fin n → ZMod 2))
  have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
  refine (pow_le_pow_left₀ hnn hcs 2).trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hcard, Nat.cast_pow,
    Nat.cast_ofNat, mul_assoc, two_pow_mul_l2Dist_shiftRegisterChain_pow_sq]; ring

/-- Product factorization of `shiftRegisterFourier n t x y` (`0 < n`) over the `t` independent
coordinate-and-bit updates. -/
theorem shiftRegisterFourier_eq_mul_prod {n : ℕ} (hn : 0 < n) (t : ℕ)
    (x y : Fin n → ZMod 2) :
    shiftRegisterFourier n t x y =
      zmod2Sign (y ⬝ᵥ ((shiftRegisterMatrix n ^ t) *ᵥ x)) *
        ∏ j : Fin t, ((1 / 2 : ℝ) + (2 * (n : ℝ))⁻¹ *
          ∑ i : Fin n,
            zmod2Sign (y ⬝ᵥ ((shiftRegisterMatrix n ^ (t - j.val)) *ᵥ Pi.single i 1))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [shiftRegisterFourier_def,
    show (∑ z, zmod2Sign (y ⬝ᵥ z) * (shiftRegisterChain n ^ t) x z) =
      ∑ z, (shiftRegisterChain n ^ t) x z * zmod2Sign (y ⬝ᵥ z) from
      sum_congr rfl fun _ _ ↦ mul_comm _ _,
    sum_shiftRegisterChain_pow_mul_of_pos hn t x (fun z ↦ zmod2Sign (y ⬝ᵥ z))]
  have htraj (r : Fin t → ZMod 2) (u : Fin t → Fin n) :
      zmod2Sign (y ⬝ᵥ shiftRegisterTrajectory x r u) =
        zmod2Sign (y ⬝ᵥ ((shiftRegisterMatrix n ^ t) *ᵥ x)) *
          ∏ j : Fin t, zmod2Sign
            (y ⬝ᵥ ((shiftRegisterMatrix n ^ (t - j.val)) *ᵥ Pi.single (u j) (r j))) := by
    rw [shiftRegisterTrajectory_eq_add_sum, dotProduct_add, zmod2Sign_add, dotProduct_sum,
      zmod2Sign_finset_sum]
  simp_rw [htraj, ← mul_sum]; rw [mul_left_comm ((2 * (n : ℝ)) ^ t)⁻¹]; congr 1
  have hprod :
      (∏ j : Fin t, ∑ b : ZMod 2, ∑ i : Fin n,
          zmod2Sign (y ⬝ᵥ ((shiftRegisterMatrix n ^ (t - j.val)) *ᵥ Pi.single i b))) =
        ∑ r : Fin t → ZMod 2, ∑ u : Fin t → Fin n, ∏ j : Fin t,
          zmod2Sign (y ⬝ᵥ ((shiftRegisterMatrix n ^ (t - j.val)) *ᵥ
            Pi.single (u j) (r j))) := by
    rw [Fintype.prod_sum]; exact sum_congr rfl fun _ _ ↦ Fintype.prod_sum _
  have hpow : (2 * (n : ℝ))⁻¹ ^ t = ∏ _j : Fin t, (2 * (n : ℝ))⁻¹ := by
    rw [prod_const, card_univ, Fintype.card_fin]
  rw [← hprod, ← inv_pow, hpow, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [Pi.single_zero, Matrix.mulVec_zero, dotProduct_zero, zmod2Sign_zero, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_add]
  congr 1; field_simp [hn0]

end ShiftRegisterFourier

/-! ### 3. Explicit `(n + 1)`-step Fourier factors and Hamming-shell sum -/

section SuccStepFactors

private def partnerEquiv {n : ℕ} (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) : Fin n ≃ Fin n where
  toFun i :=
    if hi1 : i.val + 1 < m then ⟨i.val + n + 1 - m, by omega⟩
    else if i.val = m - 1 then ⟨n - m, by omega⟩
    else ⟨i.val - m, by have := i.isLt; omega⟩
  invFun q :=
    if hq1 : q.val < n - m then ⟨q.val + m, by omega⟩
    else if q.val = n - m then ⟨m - 1, by omega⟩
    else ⟨q.val + m - (n + 1), by have := q.isLt; omega⟩
  left_inv i := by
    have := i.isLt
    by_cases hi1 : i.val + 1 < m
    · have h1 : ¬ i.val + n + 1 - m < n - m := by omega
      have h2 : i.val + n + 1 - m ≠ n - m := by omega
      dsimp; simp only [hi1, ↓reduceDIte, h1, h2, ↓reduceIte]; ext; dsimp; omega
    · by_cases hi2 : i.val = m - 1
      · have h1 : ¬ n - m < n - m := by omega
        dsimp; simp only [hi1, ↓reduceDIte]; simp only [hi2, ↓reduceIte, h1, ↓reduceDIte]
        ext; dsimp; exact hi2.symm
      · have h1 : i.val - m < n - m := by omega
        dsimp; simp only [hi1, hi2, ↓reduceDIte, ↓reduceIte, h1]; ext; dsimp; omega
  right_inv q := by
    have := q.isLt
    by_cases hq1 : q.val < n - m
    · have h1 : ¬ q.val + m + 1 < m := by omega
      have h2 : q.val + m ≠ m - 1 := by omega
      dsimp; simp only [hq1, ↓reduceDIte, h1, h2, ↓reduceIte]; ext; dsimp; omega
    · by_cases hq2 : q.val = n - m
      · have h1 : ¬ m - 1 + 1 < m := by omega
        dsimp; simp only [hq1, ↓reduceDIte]; simp only [hq2, ↓reduceIte, h1, ↓reduceDIte]
        ext; dsimp; exact hq2.symm
      · have h1 : q.val + m - (n + 1) + 1 < m := by omega
        dsimp; simp only [hq1, hq2, ↓reduceDIte, ↓reduceIte, h1]; ext; dsimp; omega
private lemma add_mod_succ_eq {n m k : ℕ} (hk : k < n) (hmn : m ≤ n) :
    (k + m) % (n + 1) = if k + m < n + 1 then k + m else k + m - (n + 1) := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · conv_lhs => rw [show k + m = (k + m - (n + 1)) + (n + 1) by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
private lemma dotProduct_shiftRegisterMatrix_pow_single_one {n : ℕ} (m : ℕ) (hm1 : 1 ≤ m)
    (hmn : m ≤ n) (y : Fin n → ZMod 2) (i : Fin n) :
    let p : Fin n := ⟨n - m, by omega⟩
    let q : Fin n := partnerEquiv m hm1 hmn i
    y ⬝ᵥ ((shiftRegisterMatrix n ^ m) *ᵥ Pi.single i 1) =
      if q = p then y p else y p + y q := by
  intro p q; have hi_lt := i.isLt
  have hvec (k : Fin n) : ((shiftRegisterMatrix n ^ m) *ᵥ Pi.single i (1 : ZMod 2)) k =
      if (k.val + m) % (n + 1) = i.val ∨ (k.val + m) % (n + 1) = n then 1 else 0 := by
    have h := congrFun (zeroSumEmbed_pow_mulVec m (Pi.single i (1 : ZMod 2))) k.castSucc
    rw [zeroSumEmbed_castSucc, cyclicShiftSucc_iterate_apply, zeroSumEmbed_single_one_apply] at h
    simpa [Fin.val_castSucc] using h
  have hmod_n (k : Fin n) : (k.val + m) % (n + 1) = n ↔ k = p := by
    have := k.isLt; rw [add_mod_succ_eq k.isLt hmn]
    exact ⟨fun hk ↦ by ext; dsimp [p]; split_ifs at hk <;> omega,
      fun hk ↦ by rw [hk]; dsimp [p]; split_ifs <;> omega⟩
  by_cases hi : i.val = m - 1
  · have hqp : q = p := by
      have hi1 : ¬ i.val + 1 < m := by omega
      dsimp [q, p, partnerEquiv]; simp only [hi1, ↓reduceDIte]; simp only [hi, ↓reduceIte]
    have hno_i (k : Fin n) : (k.val + m) % (n + 1) ≠ i.val := by
      have := k.isLt; rw [add_mod_succ_eq k.isLt hmn]; split_ifs <;> omega
    have heq : (shiftRegisterMatrix n ^ m) *ᵥ Pi.single i (1 : ZMod 2) = Pi.single p 1 := by
      ext k; rw [hvec k]; simp only [hno_i k, false_or, hmod_n k]
      by_cases hkp : k = p; · subst hkp; simp
      · simp [hkp]
    simp only [hqp, ↓reduceIte, heq, dotProduct_single, mul_one]
  · have hqp : q ≠ p := by
      intro h; have hv : q.val = p.val := congrArg Fin.val h
      dsimp [q, p, partnerEquiv] at hv; split_ifs at hv <;> dsimp at hv <;> omega
    have hmod_i (k : Fin n) : (k.val + m) % (n + 1) = i.val ↔ k = q := by
      by_cases hi1 : i.val + 1 < m
      · have hq_val : q = ⟨i.val + n + 1 - m, by omega⟩ := by
          dsimp [q, partnerEquiv]; simp only [hi1, ↓reduceDIte]
        rw [hq_val, add_mod_succ_eq k.isLt hmn]; have := k.isLt
        exact ⟨fun hk ↦ by ext; dsimp; split_ifs at hk <;> omega,
          fun hk ↦ by rw [hk]; dsimp; split_ifs <;> omega⟩
      · have hq_val : q = ⟨i.val - m, by omega⟩ := by
          dsimp [q, partnerEquiv]; simp only [hi1, hi, ↓reduceDIte, ↓reduceIte]
        rw [hq_val, add_mod_succ_eq k.isLt hmn]; have := k.isLt
        exact ⟨fun hk ↦ by ext; dsimp; split_ifs at hk <;> omega,
          fun hk ↦ by rw [hk]; dsimp; split_ifs <;> omega⟩
    have heq : (shiftRegisterMatrix n ^ m) *ᵥ Pi.single i (1 : ZMod 2) =
        Pi.single p 1 + Pi.single q 1 := by
      ext k; rw [hvec k, Pi.add_apply]; simp only [hmod_i k, hmod_n k]
      by_cases hkq : k = q; · subst hkq; simp [Pi.single_eq_of_ne hqp]
      · by_cases hkp : k = p; · subst hkp; simp [hqp.symm]
        · simp [hkq, hkp]
    simp only [hqp, ↓reduceIte, heq, dotProduct_add, dotProduct_single, mul_one]

private lemma sum_zmod2Sign_shiftRegisterMatrix_pow_single_one {n : ℕ} (m : ℕ) (hm1 : 1 ≤ m)
    (hmn : m ≤ n) (y : Fin n → ZMod 2) :
    let p : Fin n := ⟨n - m, by omega⟩
    ∑ i : Fin n, zmod2Sign (y ⬝ᵥ ((shiftRegisterMatrix n ^ m) *ᵥ Pi.single i 1)) =
      zmod2Sign (y p) + ∑ q ∈ univ.erase p, zmod2Sign (y p + y q) := by
  intro p
  have hrew : ∑ i : Fin n, zmod2Sign (y ⬝ᵥ ((shiftRegisterMatrix n ^ m) *ᵥ Pi.single i 1)) =
      ∑ q : Fin n, if q = p then zmod2Sign (y p) else zmod2Sign (y p + y q) := by
    refine Fintype.sum_equiv (partnerEquiv m hm1 hmn) _ _ fun i ↦ ?_
    rw [dotProduct_shiftRegisterMatrix_pow_single_one m hm1 hmn y i]; split_ifs <;> rfl
  rw [hrew, ← add_sum_erase _ _ (mem_univ p)]; simp only [↓reduceIte]; congr 1
  exact sum_congr rfl fun q hq ↦ by simp only [(mem_erase.mp hq).1, ↓reduceIte]

/-- Explicit `(n + 1)`-step Walsh–Fourier factorization of `shiftRegisterChain n` (`0 < n`). -/
theorem shiftRegisterFourier_succ_eq_prod_factors {n : ℕ} (hn : 0 < n) (x y : Fin n → ZMod 2) :
    shiftRegisterFourier n (n + 1) x y =
      zmod2Sign (y ⬝ᵥ x) *
        ((1 / 2 : ℝ) + (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, zmod2Sign (y i)) *
        ∏ p : Fin n, ((1 / 2 : ℝ) + (2 * (n : ℝ))⁻¹ *
          (zmod2Sign (y p) + ∑ q ∈ univ.erase p, zmod2Sign (y p + y q))) := by
  rw [shiftRegisterFourier_eq_mul_prod hn (n + 1) x y, shiftRegisterMatrix_pow_succ_eq_one,
    Matrix.one_mulVec, Fin.prod_univ_succ, ← mul_assoc]
  congr 1
  · congr 1
    simp only [Fin.val_zero, Nat.sub_zero, shiftRegisterMatrix_pow_succ_eq_one, Matrix.one_mulVec,
      dotProduct_single, mul_one]
  · refine prod_congr rfl fun p _ ↦ ?_
    have hm1 : 1 ≤ n + 1 - p.succ.val := by simp only [Fin.val_succ]; omega
    have hmn : n + 1 - p.succ.val ≤ n := by simp only [Fin.val_succ]; omega
    rw [sum_zmod2Sign_shiftRegisterMatrix_pow_single_one (n + 1 - p.succ.val) hm1 hmn y]
    have hp : (⟨n - (n + 1 - p.succ.val), by omega⟩ : Fin n) = p := by
      ext; simp only [Fin.val_succ]; omega
    rw [hp]

/-- Closed-form evaluation of `shiftRegisterFourier n (n + 1) x y` (`0 < n`) in terms of
`hammingNorm y`. -/
theorem shiftRegisterFourier_succ_eq {n : ℕ} (hn : 0 < n) (x y : Fin n → ZMod 2) :
    shiftRegisterFourier n (n + 1) x y =
      zmod2Sign (y ⬝ᵥ x) *
        (1 - (hammingNorm y : ℝ) / n) ^ (n - hammingNorm y + 1) *
        (((hammingNorm y : ℝ) - 1) / n) ^ hammingNorm y := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set k : ℕ := hammingNorm y
  have hfirst : (1 / 2 : ℝ) + (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, zmod2Sign (y i) =
      1 - (k : ℝ) / n := by
    rw [sum_zmod2Sign_eq_sub_two_mul_hammingNorm]
    change (1 / 2 : ℝ) + (2 * (n : ℝ))⁻¹ * ((n : ℝ) - 2 * (k : ℝ)) = 1 - (k : ℝ) / n
    field_simp [hn0]; ring
  let fac : Fin n → ℝ := fun p ↦ (1 / 2 : ℝ) + (2 * (n : ℝ))⁻¹ *
    (zmod2Sign (y p) + ∑ q ∈ univ.erase p, zmod2Sign (y p + y q))
  have hfac (p : Fin n) :
      fac p = if y p = 0 then 1 - (k : ℝ) / n else ((k : ℝ) - 1) / n := by
    have herase : ∑ q ∈ univ.erase p, zmod2Sign (y p + y q) =
        zmod2Sign (y p) * ((n : ℝ) - 2 * (k : ℝ)) - 1 := by
      have htot : ∑ q : Fin n, zmod2Sign (y p + y q) =
          zmod2Sign (y p) * ((n : ℝ) - 2 * (k : ℝ)) := by
        simp_rw [zmod2Sign_add, ← mul_sum, sum_zmod2Sign_eq_sub_two_mul_hammingNorm]; rfl
      have hsplit := add_sum_erase univ (fun q ↦ zmod2Sign (y p + y q)) (mem_univ p)
      rw [CharTwo.add_self_eq_zero, zmod2Sign_zero, htot] at hsplit; linarith
    dsimp [fac]; rw [herase]
    generalize y p = a
    rcases (by revert a; decide : a = 0 ∨ a = 1) with rfl | rfl
    · simp only [↓reduceIte, zmod2Sign_zero]; field_simp [hn0]; ring
    · simp only [one_ne_zero, ↓reduceIte, zmod2Sign_one]; field_simp [hn0]; ring
  have hprod : ∏ p : Fin n, fac p =
      (1 - (k : ℝ) / n) ^ (n - k) * (((k : ℝ) - 1) / n) ^ k := by
    simp_rw [hfac, TauCeti.prod_ite_eq_zero_eq_pow_mul_pow_hammingNorm, Fintype.card_fin]
    rfl
  rw [shiftRegisterFourier_succ_eq_prod_factors hn, hfirst]
  change zmod2Sign (y ⬝ᵥ x) * (1 - (k : ℝ) / n) * (∏ p : Fin n, fac p) = _
  rw [hprod]
  calc zmod2Sign (y ⬝ᵥ x) * (1 - (k : ℝ) / n) *
        ((1 - (k : ℝ) / n) ^ (n - k) * (((k : ℝ) - 1) / n) ^ k)
      = zmod2Sign (y ⬝ᵥ x) * ((1 - (k : ℝ) / n) * (1 - (k : ℝ) / n) ^ (n - k)) *
          (((k : ℝ) - 1) / n) ^ k := by ring
    _ = zmod2Sign (y ⬝ᵥ x) * (1 - (k : ℝ) / n) ^ (n - k + 1) *
          (((k : ℝ) - 1) / n) ^ k := by rw [pow_succ']

/-- Every weight-`1` character (`hammingNorm y = 1`) has zero `(n + 1)`-step Walsh–Fourier
coefficient (`0 < n`). -/
theorem shiftRegisterFourier_succ_eq_zero_of_hammingNorm_eq_one {n : ℕ} (hn : 0 < n)
    (x : Fin n → ZMod 2) {y : Fin n → ZMod 2} (hy : hammingNorm y = 1) :
    shiftRegisterFourier n (n + 1) x y = 0 := by
  rw [shiftRegisterFourier_succ_eq hn, hy]; simp

/-- The all-ones character (`hammingNorm y = n`) has zero `(n + 1)`-step Walsh–Fourier
coefficient (`0 < n`). -/
theorem shiftRegisterFourier_succ_eq_zero_of_hammingNorm_eq_self {n : ℕ} (hn : 0 < n)
    (x : Fin n → ZMod 2) {y : Fin n → ZMod 2} (hy : hammingNorm y = n) :
    shiftRegisterFourier n (n + 1) x y = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [shiftRegisterFourier_succ_eq hn, hy, Nat.sub_self, zero_add, pow_one, div_self hn0,
    sub_self, mul_zero, zero_mul]

private lemma card_filter_hammingNorm_eq (n k : ℕ) :
    (univ.filter (fun y : Fin n → ZMod 2 ↦ hammingNorm y = k)).card = n.choose k := by
  let e : (Fin n → ZMod 2) ≃ Finset (Fin n) :=
    { toFun := fun y ↦ univ.filter (fun i ↦ y i ≠ 0)
      invFun := fun S i ↦ if i ∈ S then 1 else 0
      left_inv := fun y ↦ funext fun i ↦ by
        simp only [mem_filter, mem_univ, true_and]
        generalize y i = a
        rcases (by revert a; decide : a = 0 ∨ a = 1) with rfl | rfl <;> simp
      right_inv := fun S ↦ by ext i; by_cases hi : i ∈ S <;> simp [hi] }
  have hcard : (univ.filter (fun y : Fin n → ZMod 2 ↦ hammingNorm y = k)).card =
      (powersetCard k (univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun y _ ↦ e y) ?_ ?_ ?_
    · intro y hy; rw [mem_powersetCard]
      exact ⟨subset_univ _, by simpa [e, hammingNorm] using (mem_filter.mp hy).2⟩
    · intro y₁ _ y₂ _ h; exact e.injective h
    · intro S hS
      refine ⟨e.symm S, ?_, e.apply_symm_apply S⟩
      rw [mem_filter]
      have happ : univ.filter (fun i ↦ e.symm S i ≠ 0) = S := e.apply_symm_apply S
      exact ⟨mem_univ _, by rw [hammingNorm, happ]; exact (mem_powersetCard.mp hS).2⟩
  rw [hcard, card_powersetCard, card_univ, Fintype.card_fin]

/-- Exact Hamming-shell formula for the sum of squared nonzero `(n + 1)`-step Walsh–Fourier
coefficients (`0 < n`). -/
theorem sum_shiftRegisterFourier_succ_sq {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2) :
    ∑ y ∈ univ.erase 0, shiftRegisterFourier n (n + 1) x y ^ 2 =
      ∑ k ∈ Icc 2 (n - 1),
        (n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ (2 * n - 2 * k + 2) *
          (((k : ℝ) - 1) / n) ^ (2 * k) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmaps : ∀ y ∈ (univ.erase (0 : Fin n → ZMod 2)), hammingNorm y ∈ Icc 1 n := by
    intro y hy
    have hy0 : hammingNorm y ≠ 0 := mt hammingNorm_eq_zero.mp (mem_erase.mp hy).1
    have hle : hammingNorm y ≤ n :=
      (hammingNorm_le_card_fintype (x := y)).trans_eq (Fintype.card_fin n)
    rw [mem_Icc]; omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  let term : ℕ → ℝ := fun k ↦
    (n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ (2 * n - 2 * k + 2) * (((k : ℝ) - 1) / n) ^ (2 * k)
  have hshell : ∀ k ∈ Icc 1 n,
      (∑ y ∈ (univ.erase 0).filter (fun y ↦ hammingNorm y = k),
        shiftRegisterFourier n (n + 1) x y ^ 2) = term k := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hfilt : (univ.erase (0 : Fin n → ZMod 2)).filter (fun y ↦ hammingNorm y = k) =
        univ.filter (fun y : Fin n → ZMod 2 ↦ hammingNorm y = k) := by
      ext y; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
      exact ⟨fun h ↦ h.2, fun hyk ↦ ⟨fun h0 ↦ by subst h0; simp at hyk; omega, hyk⟩⟩
    rw [hfilt]
    have hval : ∀ y ∈ univ.filter (fun y : Fin n → ZMod 2 ↦ hammingNorm y = k),
        shiftRegisterFourier n (n + 1) x y ^ 2 =
          (1 - (k : ℝ) / n) ^ (2 * n - 2 * k + 2) * (((k : ℝ) - 1) / n) ^ (2 * k) := by
      intro y hy
      have hyk : hammingNorm y = k := (mem_filter.mp hy).2
      rw [shiftRegisterFourier_succ_eq hn, hyk, mul_pow, mul_pow, sq_zmod2Sign, one_mul,
        ← pow_mul, ← pow_mul, show (n - k + 1) * 2 = 2 * n - 2 * k + 2 by omega, mul_comm k 2]
    rw [sum_congr rfl hval, sum_const, card_filter_hammingNorm_eq, nsmul_eq_mul, ← mul_assoc]
  rw [sum_congr rfl hshell]
  have ht1 : term 1 = 0 := by simp [term]
  have htn : term n = 0 := by
    dsimp [term]; rw [Nat.sub_self, zero_add, pow_two, div_self hn0, sub_self]; ring
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · simp [term]
  · have hsplit1 : Icc 1 n = insert 1 (Icc 2 n) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hsplit2 : Icc 2 n = insert n (Icc 2 (n - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    dsimp only [term] at ht1 htn
    rw [hsplit1, sum_insert (by simp), ht1, zero_add, hsplit2, sum_insert (by simp; omega),
      htn, zero_add]

end SuccStepFactors

/-! ### 4. Binomial-power summand `binomPowerTerm` and discrete valley unimodality -/

section BinomPowerTerm

/-- Binomial-power term `h(n, k) = n.choose k * (1 - k / n) ^ (2 * n - 2 * k) * (k / n) ^ (2 * k)`
bounding the Hamming-weight-`k` shell of squared Fourier coefficients. -/
noncomputable def binomPowerTerm (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ (2 * n - 2 * k) * ((k : ℝ) / n) ^ (2 * k)
lemma binomPowerTerm_def (n k : ℕ) : binomPowerTerm n k =
    (n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ (2 * n - 2 * k) * ((k : ℝ) / n) ^ (2 * k) := rfl
lemma binomPowerTerm_nonneg (n k : ℕ) : 0 ≤ binomPowerTerm n k := by
  by_cases hk : k ≤ n
  · rw [binomPowerTerm_def]
    have h1 : 0 ≤ 1 - (k : ℝ) / n := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn; · simp
      · exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hk))
    positivity
  · rw [binomPowerTerm_def, Nat.choose_eq_zero_of_lt (not_le.mp hk)]; simp
@[simp, grind =] lemma binomPowerTerm_zero_right (n : ℕ) : binomPowerTerm n 0 = 1 := by
  simp [binomPowerTerm_def]
@[simp, grind =] lemma binomPowerTerm_self (n : ℕ) : binomPowerTerm n n = 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn; · simp [binomPowerTerm_def]
  · simp [binomPowerTerm_def, div_self (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]

/-- Symmetry `h(n, n - k) = h(n, k)` for `k ≤ n`. -/
theorem binomPowerTerm_sub {n k : ℕ} (hk : k ≤ n) :
    binomPowerTerm n (n - k) = binomPowerTerm n k := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · obtain rfl := Nat.eq_zero_of_le_zero hk; rfl
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [binomPowerTerm_def, binomPowerTerm_def, Nat.choose_symm hk, Nat.cast_sub hk,
      show 2 * n - 2 * (n - k) = 2 * k by omega, show 2 * (n - k) = 2 * n - 2 * k by omega,
      show ((n : ℝ) - k) / n = 1 - (k : ℝ) / n by field_simp [hn0],
      show (1 : ℝ) - (1 - (k : ℝ) / n) = (k : ℝ) / n by ring]; ring

private noncomputable def fourierWeightTerm (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (1 - (k : ℝ) / n) ^ (2 * n - 2 * k + 2) * (((k : ℝ) - 1) / n) ^ (2 * k)
private lemma fourierWeightTerm_le_binomPowerTerm {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n) : fourierWeightTerm n k ≤ binomPowerTerm n k := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsub_nn : 0 ≤ 1 - (k : ℝ) / n := sub_nonneg.mpr ((div_le_one hn0).mpr (Nat.cast_le.mpr hkn))
  have hkm1_nn : 0 ≤ ((k : ℝ) - 1) / n := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk1)) hn0.le
  dsimp [fourierWeightTerm]
  rw [binomPowerTerm_def, pow_add, mul_assoc ((n.choose k : ℝ)), mul_assoc ((n.choose k : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) _)
  exact mul_le_mul
    (mul_le_of_le_one_right (pow_nonneg hsub_nn _)
      (pow_le_one₀ hsub_nn (sub_le_self _ (by positivity))))
    (pow_le_pow_left₀ hkm1_nn (div_le_div_of_nonneg_right (by linarith) hn0.le) (2 * k))
    (pow_nonneg hkm1_nn _) (pow_nonneg hsub_nn _)

/-- Upper bound comparing the exact `(n + 1)`-step squared Fourier sum with the sum of
`binomPowerTerm n k` over `2 ≤ k ≤ n - 1` (`0 < n`). -/
theorem sum_shiftRegisterFourier_succ_sq_le_sum_binomPowerTerm {n : ℕ} (hn : 0 < n)
    (x : Fin n → ZMod 2) :
    ∑ y ∈ univ.erase 0, shiftRegisterFourier n (n + 1) x y ^ 2 ≤
      ∑ k ∈ Icc 2 (n - 1), binomPowerTerm n k := by
  rw [sum_shiftRegisterFourier_succ_sq hn]
  exact sum_le_sum fun k hk ↦ fourierWeightTerm_le_binomPowerTerm hn
    (by have := (mem_Icc.mp hk).1; omega) (by have := (mem_Icc.mp hk).2; omega)

private lemma binomPowerTerm_mul_pow_eq {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    binomPowerTerm n k * (n : ℝ) ^ (2 * n) =
      (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) ^ (2 * (n - k)) * (k : ℝ) ^ (2 * k) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [binomPowerTerm_def, show 2 * n - 2 * k = 2 * (n - k) by omega,
    show (1 : ℝ) - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n by rw [Nat.cast_sub hk]; field_simp [hn0],
    div_pow, div_pow, show (n : ℝ) ^ (2 * n) = (n : ℝ) ^ (2 * (n - k)) * (n : ℝ) ^ (2 * k) by
      rw [← pow_add]; congr 1; omega]
  field_simp [pow_ne_zero _ hn0]
private lemma euler_step_le {m : ℕ} (hm : 1 ≤ m) :
    (((m : ℝ) + 1) / m) ^ m ≤ (((m : ℝ) + 2) / (m + 1)) ^ (m + 1) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hx : -2 ≤ -1 / ((m : ℝ) + 1) ^ 2 := by
    have hdiv : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    rw [neg_div]; linarith
  have hbern := one_add_mul_le_pow hx (m + 1)
  have hlhs : 1 + ((m + 1 : ℕ) : ℝ) * (-1 / ((m : ℝ) + 1) ^ 2) = (m : ℝ) / ((m : ℝ) + 1) := by
    push_cast; field_simp [hm1.ne']; ring
  have h1x : 1 + (-1 / ((m : ℝ) + 1) ^ 2) = (m : ℝ) * ((m : ℝ) + 2) / ((m : ℝ) + 1) ^ 2 := by
    field_simp [hm1.ne']; ring
  rw [hlhs, h1x] at hbern
  have hmul := mul_le_mul_of_nonneg_right hbern
    (by positivity : 0 ≤ (((m : ℝ) + 1) / m) ^ (m + 1))
  have hleft : (m : ℝ) / ((m : ℝ) + 1) * (((m : ℝ) + 1) / m) ^ (m + 1) =
      (((m : ℝ) + 1) / m) ^ m := by
    rw [pow_succ', ← mul_assoc, div_mul_div_cancel₀ hm1.ne', div_self hm0.ne', one_mul]
  have hright : ((m : ℝ) * ((m : ℝ) + 2) / ((m : ℝ) + 1) ^ 2) ^ (m + 1) *
      (((m : ℝ) + 1) / m) ^ (m + 1) = (((m : ℝ) + 2) / (m + 1)) ^ (m + 1) := by
    rw [← mul_pow]; congr 1; field_simp [hm0.ne', hm1.ne']
  linarith
private lemma aux_valley_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ((a : ℝ) + 1) * (((a : ℝ) + 1) / a) ^ (2 * a) ≤
      ((b : ℝ) + 1) * (((b : ℝ) + 1) / b) ^ (2 * b) := by
  induction hab with
  | refl => exact le_rfl
  | @step m hma ih =>
    refine ih.trans ?_
    have hsq : (((m : ℝ) + 1) / m) ^ (2 * m) ≤
        (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ (2 * (m + 1)) := by
      simpa only [← pow_mul, mul_comm _ 2] using
        pow_le_pow_left₀ (by positivity) (euler_step_le (le_trans ha hma)) 2
    push_cast
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans <| by
      rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
private lemma binomPowerTerm_succ_le_of_two_mul_succ_le {n k : ℕ} (hk : 1 ≤ k)
    (hkn : 2 * k + 1 ≤ n) : binomPowerTerm n (k + 1) ≤ binomPowerTerm n k := by
  have hn : 0 < n := by omega
  set r : ℕ := n - 1 - k; have hrk : k ≤ r := by omega
  have hr1 : 1 ≤ r := le_trans hk hrk
  suffices h : binomPowerTerm n (k + 1) * (n : ℝ) ^ (2 * n) ≤
      binomPowerTerm n k * (n : ℝ) ^ (2 * n) from le_of_mul_le_mul_right h (by positivity)
  rw [binomPowerTerm_mul_pow_eq hn (by omega), binomPowerTerm_mul_pow_eq hn (by omega)]
  have hsub0 : n - k = r + 1 := by omega
  rw [show n - (k + 1) = r by omega, hsub0]
  have hchoose : ((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) = ((r : ℝ) + 1) * (n.choose k : ℝ) := by
    have h := Nat.choose_succ_right_eq n k
    rw [hsub0, mul_comm (n.choose (k + 1)), mul_comm (n.choose k)] at h; exact_mod_cast h
  have hmono := aux_valley_le hk hrk
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ (2 * k) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) ^ (2 * r) := by positivity
  have hcross : ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (2 * k) * (r : ℝ) ^ (2 * r) ≤
      ((r : ℝ) + 1) * ((r : ℝ) + 1) ^ (2 * r) * (k : ℝ) ^ (2 * k) := by
    rw [div_pow, div_pow] at hmono
    have hm1 := mul_le_mul_of_nonneg_right hmono (mul_nonneg hk_pos.le hr_pos.le)
    have hl : ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ (2 * k) / (k : ℝ) ^ (2 * k)) *
        ((k : ℝ) ^ (2 * k) * (r : ℝ) ^ (2 * r)) =
        ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (2 * k) * (r : ℝ) ^ (2 * r) := by field_simp [hk_pos.ne']
    have hr' : ((r : ℝ) + 1) * (((r : ℝ) + 1) ^ (2 * r) / (r : ℝ) ^ (2 * r)) *
        ((k : ℝ) ^ (2 * k) * (r : ℝ) ^ (2 * r)) =
        ((r : ℝ) + 1) * ((r : ℝ) + 1) ^ (2 * r) * (k : ℝ) ^ (2 * k) := by field_simp [hr_pos.ne']
    linarith
  push_cast
  have hid1 : (n.choose (k + 1) : ℝ) * (r : ℝ) ^ (2 * r) * ((k : ℝ) + 1) ^ (2 * (k + 1)) =
      (n.choose k : ℝ) * (((r : ℝ) + 1) * ((k : ℝ) + 1) ^ (2 * k + 1) * (r : ℝ) ^ (2 * r)) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
    linear_combination ((r : ℝ) ^ (2 * r) * ((k : ℝ) + 1) ^ (2 * k + 1)) * hchoose
  have hid2 : (n.choose k : ℝ) * ((r : ℝ) + 1) ^ (2 * (r + 1)) * (k : ℝ) ^ (2 * k) =
      (n.choose k : ℝ) * (((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) ^ (2 * r) * (k : ℝ) ^ (2 * k)) := by
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]; ring
  rw [hid1, hid2]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) _)
  calc ((r : ℝ) + 1) * ((k : ℝ) + 1) ^ (2 * k + 1) * (r : ℝ) ^ (2 * r)
      = ((r : ℝ) + 1) * (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (2 * k) * (r : ℝ) ^ (2 * r)) := by
        rw [pow_succ']; ring
    _ ≤ ((r : ℝ) + 1) * (((r : ℝ) + 1) * ((r : ℝ) + 1) ^ (2 * r) * (k : ℝ) ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left hcross (by positivity)
    _ = ((r : ℝ) + 1) ^ 2 * ((r : ℝ) + 1) ^ (2 * r) * (k : ℝ) ^ (2 * k) := by ring
private lemma binomPowerTerm_antitone_half {n m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hkn : 2 * k ≤ n) : binomPowerTerm n k ≤ binomPowerTerm n m := by
  induction hmk with
  | refl => exact le_rfl
  | @step j hmj ih =>
    exact (binomPowerTerm_succ_le_of_two_mul_succ_le (le_trans hm hmj) (by omega)).trans
      (ih (by omega))

/-- Discrete valley unimodality: for `1 ≤ m`, `binomPowerTerm n k ≤ binomPowerTerm n m` across the
entire symmetric interior interval `m ≤ k ≤ n - m`. -/
theorem binomPowerTerm_le_of_le_of_le_sub {n m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hkn : k ≤ n - m) : binomPowerTerm n k ≤ binomPowerTerm n m := by
  by_cases hhalf : 2 * k ≤ n
  · exact binomPowerTerm_antitone_half hm hmk hhalf
  · rw [← binomPowerTerm_sub (by omega : k ≤ n)]
    exact binomPowerTerm_antitone_half hm (by omega) (by omega)
private lemma nat_two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.choose_succ_succ, Nat.choose_one_right, mul_add]; rw [ih]
    rcases n with _ | m; · simp
    · simp only [Nat.add_sub_cancel]; ring
private lemma choose_two_le_sq_div_two (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
    rw [nat_two_mul_choose_two, sq]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
  linarith [show (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 by exact_mod_cast hnat]
private lemma choose_sub_one_eq {n : ℕ} (hn : 1 ≤ n) : n.choose (n - 1) = n := by
  rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn, Nat.choose_one_right]
private lemma nat_six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.choose_succ_succ, mul_add]
    change 6 * n.choose 2 + 6 * n.choose 3 = (n + 1) * n * (n + 1 - 2)
    rw [ih, show 6 * n.choose 2 = 3 * (2 * n.choose 2) by ring, nat_two_mul_choose_two]
    rcases n with _ | _ | l; · simp
    · simp
    · rw [show l + 1 + 1 - 1 = l + 1 by omega, show l + 1 + 1 - 2 = l by omega,
        show l + 1 + 1 + 1 - 2 = l + 1 by omega]; ring
private lemma sub_div_pow_two_mul_le {n c : ℕ} (hc : 1 ≤ c) (hcn : c < n) :
    (1 - (c : ℝ) / n) ^ (2 * n - 2 * c) ≤ 1 / ((c : ℝ) + 1) ^ 2 := by
  set m : ℕ := n - c
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcm : 0 ≤ (c : ℝ) / m := by positivity
  have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (c : ℝ) / m) m
  have hnm : (n : ℝ) = (m : ℝ) + c := by dsimp [m]; exact_mod_cast (Nat.sub_add_cancel hcn.le).symm
  have hlhs : 1 + (m : ℝ) * ((c : ℝ) / m) = (c : ℝ) + 1 := by field_simp [hm0.ne']; ring
  have hrhs : 1 + (c : ℝ) / m = (n : ℝ) / m := by rw [hnm]; field_simp [hm0.ne']
  rw [hlhs, hrhs] at hbern
  have hsq : ((c : ℝ) + 1) ^ 2 ≤ (((n : ℝ) / m) ^ m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hbern 2
  rw [← pow_mul, mul_comm m 2, div_pow] at hsq
  have hm_pow : (0 : ℝ) < (m : ℝ) ^ (2 * m) := by positivity
  have hn_pow : (0 : ℝ) < (n : ℝ) ^ (2 * m) := by positivity
  have hclear : ((c : ℝ) + 1) ^ 2 * (m : ℝ) ^ (2 * m) ≤ (n : ℝ) ^ (2 * m) :=
    (le_div_iff₀ hm_pow).mp hsq
  have hrew : (1 - (c : ℝ) / n) ^ (2 * n - 2 * c) = (m : ℝ) ^ (2 * m) / (n : ℝ) ^ (2 * m) := by
    rw [show 1 - (c : ℝ) / n = (m : ℝ) / n by rw [hnm]; field_simp [hn0.ne']; ring,
      show 2 * n - 2 * c = 2 * m by omega, div_pow]
  rw [hrew, div_le_div_iff₀ hn_pow (by positivity)]; linarith
private lemma binomPowerTerm_two_le {n : ℕ} (hn : 3 ≤ n) :
    binomPowerTerm n 2 ≤ 8 / (9 * (n : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hpow := sub_div_pow_two_mul_le (n := n) (c := 2) (by decide) (by omega)
  norm_num at hpow; rw [binomPowerTerm_def]
  have hmul : (n.choose 2 : ℝ) * (1 - (2 : ℝ) / n) ^ (2 * n - 2 * 2) ≤
      ((n : ℝ) ^ 2 / 2) * (1 / 9) :=
    mul_le_mul (choose_two_le_sq_div_two n) hpow (pow_nonneg (sub_nonneg.mpr ((div_le_one hn0).mpr
      (by exact_mod_cast (show 2 ≤ n by omega)))) _) (by positivity)
  calc (n.choose 2 : ℝ) * (1 - ((2 : ℕ) : ℝ) / n) ^ (2 * n - 2 * 2) * (((2 : ℕ) : ℝ) / n) ^ (2 * 2)
      ≤ ((n : ℝ) ^ 2 / 2 * (1 / 9)) * ((2 : ℝ) / n) ^ 4 := by
        push_cast; exact mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = 8 / (9 * (n : ℝ) ^ 2) := by field_simp [hn0.ne']; ring
private lemma binomPowerTerm_three_le {n : ℕ} (hn : 4 ≤ n) :
    binomPowerTerm n 3 ≤ 8 / (n : ℝ) ^ 3 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hch : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 / 6 := by
    have hnat : 6 * n.choose 3 ≤ n ^ 3 := by
      rw [nat_six_mul_choose_three, pow_three, ← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)
    linarith [show (6 : ℝ) * (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 by exact_mod_cast hnat]
  have hpow := sub_div_pow_two_mul_le (n := n) (c := 3) (by decide) (by omega)
  norm_num at hpow; rw [binomPowerTerm_def]
  have hmul : (n.choose 3 : ℝ) * (1 - (3 : ℝ) / n) ^ (2 * n - 2 * 3) ≤
      ((n : ℝ) ^ 3 / 6) * (1 / 16) :=
    mul_le_mul hch hpow (pow_nonneg (sub_nonneg.mpr ((div_le_one hn0).mpr
      (by exact_mod_cast (show 3 ≤ n by omega)))) _) (by positivity)
  calc (n.choose 3 : ℝ) * (1 - ((3 : ℕ) : ℝ) / n) ^ (2 * n - 2 * 3) * (((3 : ℕ) : ℝ) / n) ^ (2 * 3)
      ≤ ((n : ℝ) ^ 3 / 6 * (1 / 16)) * ((3 : ℝ) / n) ^ 6 := by
        push_cast; exact mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = (243 / 32 : ℝ) / (n : ℝ) ^ 3 := by field_simp [hn0.ne']; ring
    _ ≤ 8 / (n : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- For `2 ≤ k ≤ n - 2`, `binomPowerTerm n k ≤ 1 / n ^ 2`. -/
theorem binomPowerTerm_le_inv_sq {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 2) :
    binomPowerTerm n k ≤ 1 / (n : ℝ) ^ 2 := by
  calc binomPowerTerm n k ≤ binomPowerTerm n 2 :=
        binomPowerTerm_le_of_le_of_le_sub (by decide) hk2 hkn
    _ ≤ 8 / (9 * (n : ℝ) ^ 2) := binomPowerTerm_two_le (by omega)
    _ = (8 / 9 : ℝ) / (n : ℝ) ^ 2 := by ring
    _ ≤ 1 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- For `0 < n`, `binomPowerTerm n (n - 1) ≤ 1 / n`. -/
theorem binomPowerTerm_sub_one_le_inv {n : ℕ} (hn : 0 < n) :
    binomPowerTerm n (n - 1) ≤ 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; push_cast; rfl
  rw [binomPowerTerm_def, choose_sub_one_eq hn, show 2 * n - 2 * (n - 1) = 2 by omega, hcast,
    show 1 - ((n : ℝ) - 1) / n = 1 / (n : ℝ) by field_simp [hn0.ne']; ring]
  have hp : (((n : ℝ) - 1) / n) ^ (2 * (n - 1)) ≤ 1 :=
    pow_le_one₀ (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hn)) hn0.le)
      ((div_le_one hn0).mpr (by linarith))
  calc (n : ℝ) * (1 / (n : ℝ)) ^ 2 * (((n : ℝ) - 1) / n) ^ (2 * (n - 1))
      ≤ (n : ℝ) * (1 / (n : ℝ)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 1 / (n : ℝ) := by field_simp [hn0.ne']

/-- For `3 ≤ n`, the sum of `binomPowerTerm n k` over `2 ≤ k ≤ n - 1` is at most
`(n - 3) / n ^ 2 + 1 / n`. -/
theorem sum_binomPowerTerm_le_add_inv {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Icc 2 (n - 1), binomPowerTerm n k ≤
      ((n : ℝ) - 3) / (n : ℝ) ^ 2 + 1 / (n : ℝ) := by
  have hsplit : Icc 2 (n - 1) = insert (n - 1) (Icc 2 (n - 2)) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp; omega), add_comm]
  refine add_le_add ?_ (binomPowerTerm_sub_one_le_inv (by omega))
  calc ∑ k ∈ Icc 2 (n - 2), binomPowerTerm n k
      ≤ ∑ _k ∈ Icc 2 (n - 2), (1 / (n : ℝ) ^ 2) :=
        sum_le_sum fun k hk ↦ binomPowerTerm_le_inv_sq (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    _ = ((Icc 2 (n - 2)).card : ℝ) * (1 / (n : ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ = ((n : ℝ) - 3) / (n : ℝ) ^ 2 := by
        rw [Nat.card_Icc, show n - 2 + 1 - 2 = n - 3 by omega, Nat.cast_sub hn]
        push_cast; ring

/-- For `3 ≤ n`, the sum of `binomPowerTerm n k` over `2 ≤ k ≤ n - 1` is at most `2 / n`. -/
theorem sum_binomPowerTerm_le_two_div {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Icc 2 (n - 1), binomPowerTerm n k ≤ 2 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine (sum_binomPowerTerm_le_add_inv hn).trans ?_
  have h1 : ((n : ℝ) - 3) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  linarith [show (1 : ℝ) / n + 1 / n = 2 / n by ring]

end BinomPowerTerm

/-! ### 5. `(n + 1)`-step total-variation upper bound -/

section UpperBoundMain

private lemma fourierWeightTerm_two_le {n : ℕ} (hn : 2 ≤ n) :
    fourierWeightTerm n 2 ≤ 1 / (2 * (n : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp : (1 - (2 : ℝ) / n) ^ (2 * n - 2 * 2 + 2) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr ((div_le_one hn0).mpr (by exact_mod_cast hn)))
      (sub_le_self _ (by positivity))
  dsimp [fourierWeightTerm]
  have hmul : (n.choose 2 : ℝ) * (1 - ((2 : ℕ) : ℝ) / n) ^ (2 * n - 2 * 2 + 2) ≤
      (n : ℝ) ^ 2 / 2 := by
    push_cast
    exact (mul_le_mul (choose_two_le_sq_div_two n) hp
      (pow_nonneg (sub_nonneg.mpr ((div_le_one hn0).mpr (by exact_mod_cast hn))) _)
      (by positivity)).trans_eq (mul_one _)
  calc (n.choose 2 : ℝ) * (1 - ((2 : ℕ) : ℝ) / n) ^ (2 * n - 2 * 2 + 2) *
        ((((2 : ℕ) : ℝ) - 1) / n) ^ (2 * 2)
      ≤ ((n : ℝ) ^ 2 / 2) * ((((2 : ℕ) : ℝ) - 1) / n) ^ (2 * 2) :=
        mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = 1 / (2 * (n : ℝ) ^ 2) := by push_cast; field_simp [hn0.ne']; ring
private lemma fourierWeightTerm_sub_one_le {n : ℕ} (hn : 2 ≤ n) :
    fourierWeightTerm n (n - 1) ≤ 1 / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hp : ((((n - 1 : ℕ) : ℝ) - 1) / n) ^ (2 * (n - 1)) ≤ 1 := by
    have hge1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    have hle : ((n - 1 : ℕ) : ℝ) - 1 ≤ n := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; linarith
    exact pow_le_one₀ (div_nonneg (by linarith) hn0.le) ((div_le_one hn0).mpr hle)
  dsimp [fourierWeightTerm]
  rw [choose_sub_one_eq (by omega), show 2 * n - 2 * (n - 1) + 2 = 4 by omega,
    show 1 - ((n - 1 : ℕ) : ℝ) / n = 1 / (n : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; field_simp [hn0.ne']; ring]
  calc (n : ℝ) * (1 / (n : ℝ)) ^ 4 * ((((n - 1 : ℕ) : ℝ) - 1) / n) ^ (2 * (n - 1))
      ≤ (n : ℝ) * (1 / (n : ℝ)) ^ 4 * 1 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 1 / (n : ℝ) ^ 3 := by field_simp [hn0.ne']
    _ ≤ 1 / (n : ℝ) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) <| by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith
private lemma fourierWeightTerm_sub_two_le {n : ℕ} (hn : 4 ≤ n) :
    fourierWeightTerm n (n - 2) ≤ 2 / (n : ℝ) ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hch : (n.choose (n - 2) : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [← Nat.choose_symm (Nat.sub_le n 2), Nat.sub_sub_self (by omega)]
    exact choose_two_le_sq_div_two n
  have hge1 : (1 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 2 by omega)
  have hnn : 0 ≤ (((n - 2 : ℕ) : ℝ) - 1) / n := div_nonneg (by linarith) hn0.le
  have hp : ((((n - 2 : ℕ) : ℝ) - 1) / n) ^ (2 * (n - 2)) ≤ 1 := by
    have hle : ((n - 2 : ℕ) : ℝ) - 1 ≤ n := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; linarith
    exact pow_le_one₀ hnn ((div_le_one hn0).mpr hle)
  dsimp [fourierWeightTerm]
  rw [show 2 * n - 2 * (n - 2) + 2 = 6 by omega,
    show 1 - ((n - 2 : ℕ) : ℝ) / n = 2 / (n : ℝ) by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast; field_simp [hn0.ne']; ring]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hch (by positivity)) hp
    (pow_nonneg hnn _) (by positivity)).trans ?_
  rw [show ((n : ℝ) ^ 2 / 2) * (2 / (n : ℝ)) ^ 6 * 1 = 32 / (n : ℝ) ^ 4 by
    field_simp [hn0.ne']; ring, div_le_div_iff₀ (by positivity) (by positivity)]
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [sq_nonneg ((n : ℝ) - 4)]

/-- Uniform `16 / n ^ 2` upper bound on the sum of squared nonzero `(n + 1)`-step Walsh–Fourier
coefficients (`0 < n`). -/
theorem sum_shiftRegisterFourier_succ_sq_le {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2) :
    ∑ y ∈ univ.erase 0, shiftRegisterFourier n (n + 1) x y ^ 2 ≤ 16 / (n : ℝ) ^ 2 := by
  rw [sum_shiftRegisterFourier_succ_sq hn]
  change ∑ k ∈ Icc 2 (n - 1), fourierWeightTerm n k ≤ 16 / (n : ℝ) ^ 2
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  by_cases hn2 : n ≤ 2
  · rw [Icc_eq_empty_of_lt (by omega : n - 1 < 2), sum_empty]; positivity
  · by_cases hn4 : n ≤ 4
    · rcases (by omega : n = 3 ∨ n = 4) with rfl | rfl
      · rw [show Icc 2 (3 - 1) = {2} by rfl, sum_singleton]
        exact (fourierWeightTerm_two_le (by decide)).trans (by norm_num)
      · rw [show Icc 2 (4 - 1) = insert 2 {3} by rfl, sum_insert (by decide), sum_singleton]
        have h2 := fourierWeightTerm_two_le (n := 4) (by decide)
        have h3 := fourierWeightTerm_sub_one_le (n := 4) (by decide)
        norm_num at h2 h3 ⊢; linarith
    · have hs1 : Icc 2 (n - 1) = insert 2 (Icc 3 (n - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hs2 : Icc 3 (n - 1) = insert (n - 1) (Icc 3 (n - 2)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hs3 : Icc 3 (n - 2) = insert (n - 2) (Icc 3 (n - 3)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hs1, sum_insert (by simp), hs2, sum_insert (by simp; omega),
        hs3, sum_insert (by simp; omega)]
      have hbmid : ∑ k ∈ Icc 3 (n - 3), fourierWeightTerm n k ≤ 8 / (n : ℝ) ^ 2 := by
        have hterm : ∀ k ∈ Icc 3 (n - 3), fourierWeightTerm n k ≤ 8 / (n : ℝ) ^ 3 := fun k hk ↦
          (fourierWeightTerm_le_binomPowerTerm hn (by have := (mem_Icc.mp hk).1; omega)
            (by have := (mem_Icc.mp hk).2; omega)).trans <|
            (binomPowerTerm_le_of_le_of_le_sub (by decide) (mem_Icc.mp hk).1
              (mem_Icc.mp hk).2).trans (binomPowerTerm_three_le (by omega))
        have hcard : ((Icc 3 (n - 3)).card : ℝ) ≤ n := by
          rw [Nat.card_Icc]; exact_mod_cast (show n - 3 + 1 - 3 ≤ n by omega)
        calc ∑ k ∈ Icc 3 (n - 3), fourierWeightTerm n k
            ≤ ∑ _k ∈ Icc 3 (n - 3), (8 / (n : ℝ) ^ 3) := sum_le_sum hterm
          _ = ((Icc 3 (n - 3)).card : ℝ) * (8 / (n : ℝ) ^ 3) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (8 / (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = 8 / (n : ℝ) ^ 2 := by
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp [hn0]
      refine (add_le_add (fourierWeightTerm_two_le (by omega))
        (add_le_add (fourierWeightTerm_sub_one_le (by omega))
          (add_le_add (fourierWeightTerm_sub_two_le (by omega)) hbmid))).trans ?_
      rw [show 1 / (2 * (n : ℝ) ^ 2) + (1 / (n : ℝ) ^ 2 + (2 / (n : ℝ) ^ 2 + 8 / (n : ℝ) ^ 2)) =
        (23 / 2 : ℝ) / (n : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hn2_pos.le

/-- Pointwise `(n + 1)`-step total-variation upper bound `≤ 2 / n` (`0 < n`) from any initial state
`x : Fin n → ZMod 2`. -/
theorem tvDistVec_shiftRegisterChain_pow_succ_le {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2) :
    tvDistVec ((shiftRegisterChain n ^ (n + 1)) x) (uniformDist (Fin n → ZMod 2)) ≤
      2 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq : tvDistVec ((shiftRegisterChain n ^ (n + 1)) x) (uniformDist (Fin n → ZMod 2)) ^ 2 ≤
      (2 / (n : ℝ)) ^ 2 :=
    calc tvDistVec ((shiftRegisterChain n ^ (n + 1)) x) (uniformDist (Fin n → ZMod 2)) ^ 2
        ≤ (1 / 4 : ℝ) * ∑ y ∈ univ.erase 0, shiftRegisterFourier n (n + 1) x y ^ 2 :=
          tvDistVec_shiftRegisterChain_pow_sq_le (n + 1) x
      _ ≤ (1 / 4 : ℝ) * (16 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_shiftRegisterFourier_succ_sq_le hn x) (by norm_num)
      _ = (2 / (n : ℝ)) ^ 2 := by ring
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

/-- Worst-case `(n + 1)`-step total-variation upper bound `shiftRegisterTvProfile n (n + 1) ≤ 2 / n`
for all `0 < n`. -/
theorem shiftRegisterTvProfile_succ_le {n : ℕ} (hn : 0 < n) :
    shiftRegisterTvProfile n (n + 1) ≤ 2 / (n : ℝ) := by
  rw [shiftRegisterTvProfile_eq_sup', sup'_le_iff]
  exact fun x _ ↦ tvDistVec_shiftRegisterChain_pow_succ_le hn x

/-- Worst-case `(n + 1)`-step total-variation upper bound `shiftRegisterTvProfile n (n + 1) ≤ 2 / n`
for `5 ≤ n`. -/
theorem shiftRegisterTvProfile_succ_le_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    shiftRegisterTvProfile n (n + 1) ≤ 2 / (n : ℝ) := shiftRegisterTvProfile_succ_le (by omega)

/-- For `1 ≤ n ≤ 2`, `shiftRegisterChain n` reaches the exact uniform distribution in `n + 1`
steps (`shiftRegisterTvProfile n (n + 1) = 0`). -/
theorem shiftRegisterTvProfile_succ_eq_zero_of_le_two {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    shiftRegisterTvProfile n (n + 1) = 0 := by
  refine le_antisymm ?_ (shiftRegisterTvProfile_nonneg n (n + 1))
  rw [shiftRegisterTvProfile_eq_sup', sup'_le_iff]; intro x _
  have hsq := tvDistVec_shiftRegisterChain_pow_sq_le (n + 1) x
  rw [sum_shiftRegisterFourier_succ_sq hn1 x, Icc_eq_empty_of_lt (by omega : n - 1 < 2),
    sum_empty, mul_zero] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq le_rfl (by simpa only [sq, mul_zero] using hsq)

end UpperBoundMain
end Papers.arxiv_2109_05387
