module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alegría, Juan C. Pozo, "Non-local
   in time telegraph equations and very slowly growing variances", arXiv:2101.07323 (v1),
   https://arxiv.org/abs/2101.07323, DOI: https://doi.org/10.1090/proc/15390.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07323.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Goldstein–Kac Telegraph Law: Kernel, Symmetry, and Variance

Properties of the rescaled Goldstein–Kac interior Bessel kernel `kacUnitKernel`, the dimensionless
law `kacUnitLaw`, and the classical $1$-dimensional Goldstein–Kac telegraph law `kacTelegraphLaw`
for `arXiv:2101.07323v1`, proved under standard Lean axioms:

- Nonnegativity on $[-1, 1]$, spatial symmetry, and joint continuity of `kacUnitKernel`.
- Exact beta-type polynomial interval integrals on $[-1, 1]$ by integration by parts.
- Probability measure verification, reflection invariance, integration formula, $L^2$-integrability,
  zero mean, and the closed-form variance
  $\frac{2\nu}{\eta}\bigl(\tau - \frac{1 - \mathrm{e}^{-\eta\tau}}{\eta}\bigr)$ of
  `kacTelegraphLaw`.

## Main declarations

- `Papers.arxiv_2101_07323.kacUnitKernel_nonneg`,
  `Papers.arxiv_2101_07323.kacUnitKernel_neg`,
  `Papers.arxiv_2101_07323.continuous_kacUnitKernel_prod`,
  `Papers.arxiv_2101_07323.continuous_kacUnitKernel`
- `Papers.arxiv_2101_07323.integral_one_sub_sq_pow`,
  `Papers.arxiv_2101_07323.integral_pow_mul_one_sub_sq_pow`
- `Papers.arxiv_2101_07323.integral_kacUnitKernel`,
  `Papers.arxiv_2101_07323.isProbabilityMeasure_kacUnitLaw`,
  `Papers.arxiv_2101_07323.kacUnitLaw_map_neg`,
  `Papers.arxiv_2101_07323.integral_kacUnitLaw`
- `Papers.arxiv_2101_07323.isProbabilityMeasure_kacTelegraphLaw`,
  `Papers.arxiv_2101_07323.kacTelegraphLaw_map_neg`,
  `Papers.arxiv_2101_07323.memLp_id_two_kacTelegraphLaw`,
  `Papers.arxiv_2101_07323.integral_id_kacTelegraphLaw`,
  `Papers.arxiv_2101_07323.variance_id_kacTelegraphLaw`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`):

- Section 1 (``, ``, ``) and
  Section 3 (``, ``): classical Goldstein–Kac telegraph
  kernel and fundamental solution law subordinated in the representation of the non-local
  telegraph process.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Goldstein–Kac Interior Kernel: Positivity, Symmetry, and Continuity -/

private def kacCoeff (a : ℝ) (m : ℕ) : ℝ :=
  (a ^ 2 / 4) ^ m *
    (1 / ((m.factorial : ℝ) ^ 2) +
      a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)))

private def kacTerm (a x : ℝ) (m : ℕ) : ℝ :=
  kacCoeff a m * (1 - x ^ 2) ^ m

private lemma kacUnitKernel_eq_tsum_kacTerm (a x : ℝ) :
    kacUnitKernel a x = (a * Real.exp (-a) / 2) * ∑' m : ℕ, kacTerm a x m := by
  rw [kacUnitKernel_apply]; rfl

private lemma hasSum_exp_real (a : ℝ) :
    HasSum (fun k : ℕ ↦ a ^ k / (k.factorial : ℝ)) (Real.exp a) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) a

private lemma norm_kacTerm_le {a x R S : ℝ} (ha : |a| ≤ R) (hx : |x| ≤ S) (m : ℕ) :
    ‖kacTerm a x m‖ ≤
      (1 + R / 2) * ((R ^ 2 / 4 * (1 + S ^ 2)) ^ m / (m.factorial : ℝ)) := by
  have hR : 0 ≤ R := (abs_nonneg a).trans ha
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm_ge1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hm1_ge : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ m)
  have ha2 : a ^ 2 ≤ R ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hx2_le : x ^ 2 ≤ S ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hx2 : |1 - x ^ 2| ≤ 1 + S ^ 2 :=
    (abs_sub 1 (x ^ 2)).trans (by rw [abs_one, abs_of_nonneg (sq_nonneg x)]; linarith)
  have hcoeff :
      |1 / ((m.factorial : ℝ) ^ 2) +
          a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))| ≤
        (1 + R / 2) / (m.factorial : ℝ) := by
    calc |1 / ((m.factorial : ℝ) ^ 2) +
            a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))|
      _ ≤ |1 / ((m.factorial : ℝ) ^ 2)| +
            |a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))| := abs_add_le _ _
      _ = 1 / ((m.factorial : ℝ) ^ 2) +
            |a| / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
          rw [abs_of_nonneg (by positivity : 0 ≤ 1 / ((m.factorial : ℝ) ^ 2)), abs_div,
            abs_of_nonneg (by positivity : 0 ≤ 2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))]
      _ ≤ 1 / (m.factorial : ℝ) + R / (2 * (m.factorial : ℝ)) := by
          refine add_le_add ?_ ?_
          · rw [sq, one_div, one_div]
            exact inv_anti₀ hm_pos (le_mul_of_one_le_right hm_pos.le hm_ge1)
          · have hden : 2 * (m.factorial : ℝ) ≤
                2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ) :=
              le_mul_of_one_le_right (by positivity) (hm_ge1.trans hm1_ge)
            gcongr
      _ = (1 + R / 2) / (m.factorial : ℝ) := by ring
  rw [Real.norm_eq_abs, kacTerm, kacCoeff, abs_mul, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (div_nonneg (sq_nonneg a) (by norm_num))]
  calc (a ^ 2 / 4) ^ m *
        |1 / ((m.factorial : ℝ) ^ 2) +
          a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))| *
        |1 - x ^ 2| ^ m
    _ ≤ (R ^ 2 / 4) ^ m * ((1 + R / 2) / (m.factorial : ℝ)) * (1 + S ^ 2) ^ m :=
        mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right ha2 (by norm_num)) m) hcoeff
          (abs_nonneg _) (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) hx2 m) (by positivity) (by positivity)
    _ = (1 + R / 2) * ((R ^ 2 / 4 * (1 + S ^ 2)) ^ m / (m.factorial : ℝ)) := by
        rw [mul_pow]; ring

private lemma summable_exp_bound (C B : ℝ) :
    Summable (fun m : ℕ ↦ C * (B ^ m / (m.factorial : ℝ))) :=
  (hasSum_exp_real B).summable.mul_left C

private lemma summable_kacTerm (a x : ℝ) : Summable (kacTerm a x) :=
  .of_norm_bounded (summable_exp_bound (1 + |a| / 2) (|a| ^ 2 / 4 * (1 + |x| ^ 2)))
    fun m ↦ norm_kacTerm_le le_rfl le_rfl m

private lemma abs_kacUnitKernel_le {a x R : ℝ} (ha : |a| ≤ R) (hx : |x| ≤ 1) :
    |kacUnitKernel a x| ≤
      (R / 2 * Real.exp R) * ((1 + R / 2) * Real.exp (R ^ 2 / 4 * 2)) := by
  have hR : 0 ≤ R := (abs_nonneg a).trans ha
  have hsum_bd := summable_exp_bound (1 + R / 2) (R ^ 2 / 4 * 2)
  have hsum_val :
      ∑' m : ℕ, (1 + R / 2) * ((R ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ)) =
        (1 + R / 2) * Real.exp (R ^ 2 / 4 * 2) := by
    rw [tsum_mul_left, (hasSum_exp_real (R ^ 2 / 4 * 2)).tsum_eq]
  have hpre : |a * Real.exp (-a) / 2| ≤ R / 2 * Real.exp R := by
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : Real.exp (-a) ≤ Real.exp R := Real.exp_le_exp.mpr (by linarith [neg_le_abs a])
    calc |a| * Real.exp (-a) / 2
      _ ≤ R * Real.exp R / 2 := div_le_div_of_nonneg_right
          (mul_le_mul ha hexp (Real.exp_pos _).le hR) (by norm_num)
      _ = R / 2 * Real.exp R := by ring
  have htsum_le : |∑' m : ℕ, kacTerm a x m| ≤ (1 + R / 2) * Real.exp (R ^ 2 / 4 * 2) := by
    rw [← hsum_val]
    calc |∑' m : ℕ, kacTerm a x m|
      _ = ‖∑' m : ℕ, kacTerm a x m‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖kacTerm a x m‖ := norm_tsum_le_tsum_norm (summable_kacTerm a x).norm
      _ ≤ ∑' m : ℕ, (1 + R / 2) * ((R ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ)) := by
          refine (summable_kacTerm a x).norm.tsum_le_tsum (fun m ↦ ?_) hsum_bd
          convert norm_kacTerm_le ha hx m using 1; norm_num
  rw [kacUnitKernel_eq_tsum_kacTerm, abs_mul]
  exact mul_le_mul hpre htsum_le (abs_nonneg _) (by positivity)

/-- For $a \ge 0$ and $x \in [-1, 1]$, the Goldstein–Kac interior kernel `kacUnitKernel a x` is
nonnegative. -/
theorem kacUnitKernel_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    0 ≤ kacUnitKernel a x := by
  rw [kacUnitKernel_eq_tsum_kacTerm]
  refine mul_nonneg (by positivity) (tsum_nonneg fun m ↦ ?_)
  have hx1 : 0 ≤ 1 - x ^ 2 := by
    have hsq : x ^ 2 ≤ 1 := by rw [← sq_abs x]; exact pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx)
    linarith
  dsimp only [kacTerm, kacCoeff]
  exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (pow_nonneg hx1 m)

/-- Spatial evenness `kacUnitKernel a (-x) = kacUnitKernel a x`. -/
theorem kacUnitKernel_neg (a x : ℝ) :
    kacUnitKernel a (-x) = kacUnitKernel a x := by
  simp only [kacUnitKernel_apply, neg_sq]

/-- Joint continuity of $(a, x) \mapsto \mathrm{kacUnitKernel}\;a\;x$ on
$\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_kacUnitKernel_prod :
    Continuous (fun p : ℝ × ℝ ↦ kacUnitKernel p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨a₀, x₀⟩
  let R : ℝ := max |a₀| |x₀| + 1
  have hcontOn :
      ContinuousOn (fun p : ℝ × ℝ ↦ kacUnitKernel p.1 p.2) (Icc (-R) R ×ˢ Icc (-R) R) := by
    have htsum :
        ContinuousOn (fun p : ℝ × ℝ ↦ ∑' m : ℕ, kacTerm p.1 p.2 m)
          (Icc (-R) R ×ˢ Icc (-R) R) := by
      refine continuousOn_tsum (fun m ↦ Continuous.continuousOn ?_)
        (summable_exp_bound (1 + R / 2) (R ^ 2 / 4 * (1 + R ^ 2))) ?_
      · dsimp only [kacTerm, kacCoeff]; fun_prop
      · intro m p hp; exact norm_kacTerm_le (abs_le.mpr hp.1) (abs_le.mpr hp.2) m
    have hpre :
        ContinuousOn (fun p : ℝ × ℝ ↦ p.1 * Real.exp (-p.1) / 2)
          (Icc (-R) R ×ˢ Icc (-R) R) := Continuous.continuousOn (by fun_prop)
    exact (hpre.mul htsum).congr fun p _ ↦ kacUnitKernel_eq_tsum_kacTerm p.1 p.2
  refine hcontOn.continuousAt ?_
  have hmem : (a₀, x₀) ∈ Ioo (-R) R ×ˢ Ioo (-R) R :=
    ⟨mem_Ioo.mpr (abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))),
      mem_Ioo.mpr (abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)))⟩
  exact Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem)
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- For every $a \in \mathbb{R}$, `kacUnitKernel a` is continuous on $\mathbb{R}$. -/
theorem continuous_kacUnitKernel (a : ℝ) :
    Continuous (kacUnitKernel a) :=
  continuous_kacUnitKernel_prod.comp (continuous_const.prodMk continuous_id)

/-! ### 2. Elementary Polynomial Interval Integrals on $[-1, 1]$ -/

/-- Closed form $\int_{-1}^1 (1 - x^2)^m\,\mathrm{d}x = \frac{2 \cdot 4^m (m!)^2}{(2m+1)!}$. -/
theorem integral_one_sub_sq_pow (m : ℕ) :
    ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m =
      2 * 4 ^ m * (m.factorial : ℝ) ^ 2 / ((2 * m + 1).factorial : ℝ) := by
  induction m with
  | zero => simp; norm_num
  | succ m ih =>
      let F : ℝ → ℝ := fun x ↦ x * (1 - x ^ 2) ^ (m + 1)
      have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt F
            ((2 * (m : ℝ) + 3) * (1 - x ^ 2) ^ (m + 1) -
              2 * ((m : ℝ) + 1) * (1 - x ^ 2) ^ m) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
        have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
        have h3 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (m + 1))
            (((m + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ m * (-(2 * x))) x := by
          simpa using h2.fun_pow (m + 1)
        convert h1.mul h3 using 1
        push_cast; rw [pow_succ (1 - x ^ 2) m]; ring
      have hint1 : IntervalIntegrable (fun x : ℝ ↦ (1 - x ^ 2) ^ (m + 1)) volume (-1) 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦ (1 - x ^ 2) ^ (m + 1)).intervalIntegrable (-1) 1
      have hint0 : IntervalIntegrable (fun x : ℝ ↦ (1 - x ^ 2) ^ m) volume (-1) 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦ (1 - x ^ 2) ^ m).intervalIntegrable (-1) 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous _).intervalIntegrable (-1) 1)
      have hF_sub : F 1 - F (-1) = 0 := by simp [F]
      rw [hF_sub, intervalIntegral.integral_sub (hint1.const_mul _) (hint0.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
      have hrel : (2 * (m : ℝ) + 3) * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ (m + 1) =
          2 * ((m : ℝ) + 1) * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m := by linarith
      rw [ih] at hrel
      have h2m3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
      have hfac_m : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_2m : ((2 * (m + 1) + 1).factorial : ℝ) =
          (2 * (m : ℝ) + 3) * (2 * ((m : ℝ) + 1)) * ((2 * m + 1).factorial : ℝ) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        push_cast; ring
      refine mul_left_cancel₀ h2m3 ?_
      rw [hrel, hfac_m, hfac_2m]
      have hf1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hf2 : ((2 * m + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m + 1))
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring

/-- Closed form for $\int_{-1}^1 x^{2j} (1 - x^2)^m\,\mathrm{d}x$. -/
theorem integral_pow_mul_one_sub_sq_pow (j m : ℕ) :
    ∫ x in (-1 : ℝ)..1, x ^ (2 * j) * (1 - x ^ 2) ^ m =
      2 * 4 ^ m * (m.factorial : ℝ) * ((2 * j).factorial : ℝ) * ((m + j).factorial : ℝ) /
        ((j.factorial : ℝ) * ((2 * m + 2 * j + 1).factorial : ℝ)) := by
  induction j generalizing m with
  | zero =>
      simp only [mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, add_zero]
      rw [integral_one_sub_sq_pow m]; ring
  | succ j ih =>
      let G : ℝ → ℝ := fun x ↦ x ^ (2 * j + 1) * (1 - x ^ 2) ^ (m + 1)
      have hderiv : ∀ x ∈ uIcc (-1 : ℝ) 1,
          HasDerivAt G
            ((2 * (j : ℝ) + 1) * x ^ (2 * j) * (1 - x ^ 2) ^ (m + 1) -
              2 * ((m : ℝ) + 1) * x ^ (2 * (j + 1)) * (1 - x ^ 2) ^ m) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (2 * j + 1))
            (((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j)) x := by
          simpa using hasDerivAt_pow (2 * j + 1) x
        have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)
        have h3 : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ (m + 1))
            (((m + 1 : ℕ) : ℝ) * (1 - x ^ 2) ^ m * (-(2 * x))) x := by
          simpa using h2.fun_pow (m + 1)
        convert h1.mul h3 using 1
        push_cast
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, pow_succ x (2 * j + 1)]
        ring
      have hint1 : IntervalIntegrable
          (fun x : ℝ ↦ x ^ (2 * j) * (1 - x ^ 2) ^ (m + 1)) volume (-1) 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦
          x ^ (2 * j) * (1 - x ^ 2) ^ (m + 1)).intervalIntegrable (-1) 1
      have hint2 : IntervalIntegrable
          (fun x : ℝ ↦ x ^ (2 * (j + 1)) * (1 - x ^ 2) ^ m) volume (-1) 1 :=
        (by fun_prop : Continuous fun x : ℝ ↦
          x ^ (2 * (j + 1)) * (1 - x ^ 2) ^ m).intervalIntegrable (-1) 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous _).intervalIntegrable (-1) 1)
      have hG_sub : G 1 - G (-1) = 0 := by simp [G]
      have hsplit1 : (fun x : ℝ ↦ (2 * (j : ℝ) + 1) * x ^ (2 * j) * (1 - x ^ 2) ^ (m + 1)) =
          (fun x : ℝ ↦ (2 * (j : ℝ) + 1) * (x ^ (2 * j) * (1 - x ^ 2) ^ (m + 1))) := by
        ext x; ring
      have hsplit2 : (fun x : ℝ ↦ 2 * ((m : ℝ) + 1) * x ^ (2 * (j + 1)) * (1 - x ^ 2) ^ m) =
          (fun x : ℝ ↦ 2 * ((m : ℝ) + 1) * (x ^ (2 * (j + 1)) * (1 - x ^ 2) ^ m)) := by
        ext x; ring
      rw [hG_sub,
        intervalIntegral.integral_sub (by rw [hsplit1]; exact hint1.const_mul _)
          (by rw [hsplit2]; exact hint2.const_mul _),
        hsplit1, hsplit2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hftc
      have hrel : 2 * ((m : ℝ) + 1) * ∫ x in (-1 : ℝ)..1, x ^ (2 * (j + 1)) * (1 - x ^ 2) ^ m =
          (2 * (j : ℝ) + 1) * ∫ x in (-1 : ℝ)..1, x ^ (2 * j) * (1 - x ^ 2) ^ (m + 1) := by
        linarith
      rw [ih (m + 1)] at hrel
      have h2m2 : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
      have hfac_m1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_j1 : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_2j1 : ((2 * (j + 1)).factorial : ℝ) =
          (2 * ((j : ℝ) + 1)) * (2 * (j : ℝ) + 1) * ((2 * j).factorial : ℝ) := by
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hidx1 : (m + 1) + j = m + (j + 1) := by omega
      have hidx2 : 2 * (m + 1) + 2 * j + 1 = 2 * m + 2 * (j + 1) + 1 := by omega
      refine mul_left_cancel₀ h2m2 ?_
      rw [hrel, hidx1, hidx2, hfac_m1, hfac_j1, hfac_2j1]
      have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hfden : ((2 * m + 2 * (j + 1) + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp; ring

/-! ### 3. Total Mass, Symmetry, and Integration Formula for `kacUnitLaw` -/

private lemma tsum_odd_even_shift {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) :
    HasSum (fun m : ℕ ↦ f (2 * m + 1) + f (2 * m + 2)) (S - f 0) := by
  have h1 : Summable (fun m : ℕ ↦ f (2 * m + 1)) :=
    hf.summable.comp_injective (fun m n h ↦ by omega)
  have h2 : Summable (fun m : ℕ ↦ f (2 * m + 2)) :=
    hf.summable.comp_injective (fun m n h ↦ by omega)
  have hsum : Summable (fun m : ℕ ↦ f (2 * m + 1) + f (2 * m + 2)) := h1.add h2
  have hpart : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, (f (2 * m + 1) + f (2 * m + 2)) =
        ∑ k ∈ Finset.range (2 * N + 1), f k - f 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ,
          show 2 * (N + 1) + 1 = ((2 * N + 1) + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          show (2 * N + 1) + 1 = 2 * N + 2 by omega]
        linarith
  have htend_idx : Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩
  have htend : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (f (2 * m + 1) + f (2 * m + 2)))
      atTop (𝓝 (S - f 0)) := by
    simp_rw [hpart]
    exact (hf.tendsto_sum_nat.comp htend_idx).sub_const (f 0)
  rw [← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat htend]
  exact hsum.hasSum

private lemma hasSum_kacUnitKernel_terms (a : ℝ) :
    HasSum
      (fun m : ℕ ↦ (a * Real.exp (-a) / 2) *
        (kacCoeff a m * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m))
      (1 - Real.exp (-a)) := by
  have hterm : ∀ m : ℕ,
      (a * Real.exp (-a) / 2) * (kacCoeff a m * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m) =
        Real.exp (-a) * (a ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) +
          a ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ)) := by
    intro m
    rw [kacCoeff, integral_one_sub_sq_pow m]
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfm1 : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hf2m1 : ((2 * m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m + 1))
    have hfac_m : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_2m2 : ((2 * m + 2).factorial : ℝ) =
        2 * ((m : ℝ) + 1) * ((2 * m + 1).factorial : ℝ) := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have ha2m : (a ^ 2 / 4) ^ m * 4 ^ m = a ^ (2 * m) := by
      rw [div_pow, div_mul_cancel₀ _ (by positivity), ← pow_mul]
    rw [hfac_2m2]
    calc (a * Real.exp (-a) / 2) *
          (((a ^ 2 / 4) ^ m * (1 / (m.factorial : ℝ) ^ 2 +
            a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)))) *
            (2 * 4 ^ m * (m.factorial : ℝ) ^ 2 / ((2 * m + 1).factorial : ℝ)))
      _ = Real.exp (-a) * (a * ((a ^ 2 / 4) ^ m * 4 ^ m) *
            ((m.factorial : ℝ) ^ 2 / (m.factorial : ℝ) ^ 2 / ((2 * m + 1).factorial : ℝ) +
              a * (m.factorial : ℝ) * (m.factorial : ℝ) /
                (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ) *
                  ((2 * m + 1).factorial : ℝ)))) := by ring
      _ = Real.exp (-a) * (a ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) +
            a ^ (2 * m + 2) / (2 * ((m : ℝ) + 1) * ((2 * m + 1).factorial : ℝ))) := by
          rw [ha2m, hfac_m]
          have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
          field_simp; ring
  have hshift := (tsum_odd_even_shift (hasSum_exp_real a)).mul_left (Real.exp (-a))
  simp_rw [hterm]
  convert hshift using 1
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Total interior density integral $\int_{-1}^1 \mathrm{kacUnitKernel}\;a\;x\,\mathrm{d}x =
1 - \mathrm{e}^{-a}$. -/
theorem integral_kacUnitKernel (a : ℝ) :
    ∫ x in (-1 : ℝ)..1, kacUnitKernel a x = 1 - Real.exp (-a) := by
  have hhas : HasSum
      (fun m : ℕ ↦ ∫ x in (-1 : ℝ)..1, kacTerm a x m)
      (∫ x in (-1 : ℝ)..1, ∑' m : ℕ, kacTerm a x m) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun m _ ↦ (1 + |a| / 2) * ((|a| ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ)))
      (fun m ↦ (by dsimp only [kacTerm, kacCoeff]; fun_prop :
        Continuous fun x ↦ kacTerm a x m).aestronglyMeasurable)
      (fun m ↦ Eventually.of_forall fun x hx ↦ by
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
        convert norm_kacTerm_le le_rfl hx1 m using 1; norm_num)
      (Eventually.of_forall fun _ _ ↦ summable_exp_bound (1 + |a| / 2) (|a| ^ 2 / 4 * 2))
      intervalIntegrable_const
      (Eventually.of_forall fun x _ ↦ (summable_kacTerm a x).hasSum)
  have hkern : (fun x ↦ kacUnitKernel a x) =
      fun x ↦ (a * Real.exp (-a) / 2) * ∑' m : ℕ, kacTerm a x m :=
    funext (kacUnitKernel_eq_tsum_kacTerm a)
  rw [hkern, intervalIntegral.integral_const_mul, ← (hhas.mul_left (a * Real.exp (-a) / 2)).tsum_eq]
  have heq : (fun m : ℕ ↦ (a * Real.exp (-a) / 2) * ∫ x in (-1 : ℝ)..1, kacTerm a x m) =
      fun m : ℕ ↦ (a * Real.exp (-a) / 2) *
        (kacCoeff a m * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ m) := by
    ext m; congr 1; exact intervalIntegral.integral_const_mul (kacCoeff a m) _
  rw [heq]
  exact (hasSum_kacUnitKernel_terms a).tsum_eq

/-- For $a \ge 0$, `kacUnitLaw a` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_kacUnitLaw {a : ℝ} (ha : 0 ≤ a) :
    IsProbabilityMeasure (kacUnitLaw a) := by
  refine ⟨?_⟩
  rw [kacUnitLaw_def, add_apply, smul_apply, smul_eq_mul, add_apply,
    measure_univ, measure_univ,
    withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_restrict MeasurableSet.univ, univ_inter]
  have heq_set : volume.restrict (Ioo (-1 : ℝ) 1) = volume.restrict (Ioc (-1 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hint_ker : IntegrableOn (kacUnitKernel a) (Ioc (-1 : ℝ) 1) volume :=
    (continuous_kacUnitKernel a).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] kacUnitKernel a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact kacUnitKernel_nonneg ha x (Ioc_subset_Icc_self hx)
  have hlint : ∫⁻ x in Ioo (-1 : ℝ) 1, ENNReal.ofReal (kacUnitKernel a x) =
      ENNReal.ofReal (1 - Real.exp (-a)) := by
    rw [heq_set, ← ofReal_integral_eq_lintegral_ofReal hint_ker hnn,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_kacUnitKernel]
  have hdirac : ENNReal.ofReal (Real.exp (-a) / 2) * (1 + 1) = ENNReal.ofReal (Real.exp (-a)) := by
    have h2 : (1 : ℝ≥0∞) + 1 = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hle1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [hlint, hdirac, ← ENNReal.ofReal_add (Real.exp_pos _).le (sub_nonneg.mpr hle1)]
  simp

/-- Reflection invariance `(kacUnitLaw a).map Neg.neg = kacUnitLaw a`. -/
theorem kacUnitLaw_map_neg (a : ℝ) :
    (kacUnitLaw a).map Neg.neg = kacUnitLaw a := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, kacUnitLaw_def, add_apply, add_apply,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, add_apply, add_apply,
    Measure.dirac_apply' _ (measurable_neg hs), Measure.dirac_apply' _ (measurable_neg hs),
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  have hdirac_symm :
      (Neg.neg ⁻¹' s).indicator (1 : ℝ → ℝ≥0∞) (-1) + (Neg.neg ⁻¹' s).indicator 1 1 =
        s.indicator 1 (-1) + s.indicator 1 1 := by
    change s.indicator (1 : ℝ → ℝ≥0∞) (-(-1 : ℝ)) + s.indicator 1 (-1 : ℝ) = _
    rw [neg_neg, add_comm]
  have hdens :
      (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (kacUnitKernel a x))
          (Neg.neg ⁻¹' s) =
        (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
          (fun x ↦ ENNReal.ofReal (kacUnitKernel a x)) s := by
    rw [withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs,
      ← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs,
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    calc ∫⁻ x, (Ioo (-1 : ℝ) 1).indicator
            ((Neg.neg ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (kacUnitKernel a y))) x
      _ = ∫⁻ x, (Ioo (-1 : ℝ) 1).indicator
            (s.indicator (fun y ↦ ENNReal.ofReal (kacUnitKernel a y))) (-x) := by
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : -x ∈ Ioo (-1 : ℝ) 1
          · have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
            rw [indicator_of_mem hx', indicator_of_mem hx]
            by_cases hxs : -x ∈ s
            · rw [indicator_of_mem (mem_preimage.mpr hxs), indicator_of_mem hxs, kacUnitKernel_neg]
            · rw [indicator_of_notMem (mem_preimage.not.mpr hxs), indicator_of_notMem hxs]
          · have hx' : x ∉ Ioo (-1 : ℝ) 1 := fun h ↦
              hx ⟨by linarith [h.2], by linarith [h.1]⟩
            rw [indicator_of_notMem hx', indicator_of_notMem hx]
      _ = ∫⁻ x, (Ioo (-1 : ℝ) 1).indicator
            (s.indicator (fun y ↦ ENNReal.ofReal (kacUnitKernel a y))) x :=
          (Measure.measurePreserving_neg volume).lintegral_comp_emb
            (MeasurableEquiv.neg ℝ).measurableEmbedding _
  rw [hdirac_symm, hdens]

private lemma ae_abs_le_one_kacUnitLaw {a : ℝ} :
    ∀ᵐ x ∂(kacUnitLaw a), |x| ≤ 1 := by
  let S : Set ℝ := {x : ℝ | ¬ |x| ≤ 1}
  have hmS : MeasurableSet S := (measurableSet_le continuous_abs.measurable measurable_const).compl
  have h1 : Measure.dirac (-1 : ℝ) S = 0 := by rw [Measure.dirac_apply' _ hmS]; simp [S]
  have h2 : Measure.dirac (1 : ℝ) S = 0 := by rw [Measure.dirac_apply' _ hmS]; simp [S]
  have h3 : (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (kacUnitKernel a x)) S = 0 := by
    have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (kacUnitKernel a x)) :=
      ENNReal.measurable_ofReal.comp (continuous_kacUnitKernel a).measurable
    rw [withDensity_apply _ hmS, setLIntegral_eq_zero_iff hmS hm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx hxS
    exfalso; exact hxS (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
  rw [ae_iff]
  change (kacUnitLaw a) S = 0
  rw [kacUnitLaw_def, add_apply, smul_apply, smul_eq_mul, add_apply, h1, h2, h3]
  simp

/-- Integration formula against `kacUnitLaw a` for continuous Banach-valued test functions. -/
theorem integral_kacUnitLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : ℝ} (ha : 0 ≤ a) {f : ℝ → E} (hf : Continuous f) :
    ∫ x, f x ∂(kacUnitLaw a) =
      (Real.exp (-a) / 2) • (f (-1) + f 1) +
        ∫ x in (-1 : ℝ)..1, kacUnitKernel a x • f x := by
  let μ₁ : Measure ℝ :=
    (ENNReal.ofReal (Real.exp (-a) / 2)) • (Measure.dirac (-1 : ℝ) + Measure.dirac (1 : ℝ))
  let μ₂ : Measure ℝ :=
    (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity (fun x ↦ ENNReal.ofReal (kacUnitKernel a x))
  have hprob : IsProbabilityMeasure (kacUnitLaw a) := isProbabilityMeasure_kacUnitLaw ha
  have hle₁ : μ₁ ≤ kacUnitLaw a :=
    Measure.le_iff.mpr fun s _ ↦ by rw [kacUnitLaw_def, add_apply]; exact le_self_add
  have hle₂ : μ₂ ≤ kacUnitLaw a :=
    Measure.le_iff.mpr fun s _ ↦ by rw [kacUnitLaw_def, add_apply]; exact le_add_self
  have hfin₁ : IsFiniteMeasure μ₁ := isFiniteMeasure_of_le (kacUnitLaw a) hle₁
  have hfin₂ : IsFiniteMeasure μ₂ := isFiniteMeasure_of_le (kacUnitLaw a) hle₂
  have hbd : ∀ᵐ x ∂(kacUnitLaw a), ‖f x‖ ≤ sSup ((fun y ↦ ‖f y‖) '' Icc (-1 : ℝ) 1) := by
    filter_upwards [ae_abs_le_one_kacUnitLaw] with x hx
    exact le_csSup (isCompact_Icc.image hf.norm).bddAbove ⟨x, abs_le.mp hx, rfl⟩
  have hint : Integrable f (kacUnitLaw a) := Integrable.of_bound hf.aestronglyMeasurable _ hbd
  have hint₁ : Integrable f μ₁ := hint.mono_measure hle₁
  have hint₂ : Integrable f μ₂ := hint.mono_measure hle₂
  have hd₁ : Integrable f (Measure.dirac (-1 : ℝ)) := integrable_dirac (by simp)
  have hd₂ : Integrable f (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
  have hI₁ : ∫ x, f x ∂μ₁ = (Real.exp (-a) / 2) • (f (-1) + f 1) := by
    simp only [μ₁, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp (-a) / 2)]
    rw [integral_add_measure hd₁ hd₂, integral_dirac, integral_dirac]
  have hI₂ : ∫ x, f x ∂μ₂ = ∫ x in (-1 : ℝ)..1, kacUnitKernel a x • f x := by
    have hm : Measurable (fun x ↦ ENNReal.ofReal (kacUnitKernel a x)) :=
      ENNReal.measurable_ofReal.comp (continuous_kacUnitKernel a).measurable
    rw [integral_withDensity_eq_integral_toReal_smul hm
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [ENNReal.toReal_ofReal (kacUnitKernel_nonneg ha x (Ioc_subset_Icc_self hx))]
  rw [kacUnitLaw_def]
  change ∫ x, f x ∂(μ₁ + μ₂) = _
  rw [integral_add_measure hint₁ hint₂, hI₁, hI₂]

/-! ### 4. Probability Measure, Symmetry, $L^2$-Integrability, and Mean of `kacTelegraphLaw` -/

/-- For $\eta \ge 0$, $\nu \in \mathbb{R}$, and $\tau \ge 0$, `kacTelegraphLaw η ν τ` is a
probability measure. -/
theorem isProbabilityMeasure_kacTelegraphLaw {η : ℝ} (hη : 0 ≤ η) (ν : ℝ) (τ : ℝ≥0) :
    IsProbabilityMeasure (kacTelegraphLaw η ν τ) := by
  have hunit : IsProbabilityMeasure (kacUnitLaw (η * (τ : ℝ) / 2)) :=
    isProbabilityMeasure_kacUnitLaw (by positivity)
  rw [kacTelegraphLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr hunit

/-- Spatial reflection invariance `(kacTelegraphLaw η ν τ).map Neg.neg = kacTelegraphLaw η ν τ`. -/
theorem kacTelegraphLaw_map_neg (η ν : ℝ) (τ : ℝ≥0) :
    (kacTelegraphLaw η ν τ).map Neg.neg = kacTelegraphLaw η ν τ := by
  rw [kacTelegraphLaw_def, Measure.map_map measurable_neg (by fun_prop)]
  have hcomp : (Neg.neg ∘ fun x : ℝ ↦ Real.sqrt ν * (τ : ℝ) * x) =
      (fun x : ℝ ↦ Real.sqrt ν * (τ : ℝ) * x) ∘ Neg.neg := by
    ext x; simp [mul_neg]
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_neg, kacUnitLaw_map_neg]

/-- Compactly supported $L^2$-integrability `MemLp id 2 (kacTelegraphLaw η ν τ)`. -/
theorem memLp_id_two_kacTelegraphLaw {η : ℝ} (hη : 0 ≤ η) (ν : ℝ) (τ : ℝ≥0) :
    MemLp id 2 (kacTelegraphLaw η ν τ) := by
  have hprob : IsProbabilityMeasure (kacTelegraphLaw η ν τ) :=
    isProbabilityMeasure_kacTelegraphLaw hη ν τ
  have hbound : ∀ᵐ z ∂(kacTelegraphLaw η ν τ), ‖z‖ ≤ Real.sqrt ν * (τ : ℝ) := by
    rw [kacTelegraphLaw_def, ae_map_iff (by fun_prop) (by measurability)]
    filter_upwards [ae_abs_le_one_kacUnitLaw] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg ν) τ.coe_nonneg)]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg ν) τ.coe_nonneg) hx
  exact MemLp.of_bound aestronglyMeasurable_id (Real.sqrt ν * (τ : ℝ)) hbound

/-- Zero mean $\int z\,\mathrm{d}(\mathrm{kacTelegraphLaw}\;\eta\;\nu\;\tau)(z) = 0$. -/
theorem integral_id_kacTelegraphLaw (η ν : ℝ) (τ : ℝ≥0) :
    ∫ z : ℝ, z ∂(kacTelegraphLaw η ν τ) = 0 := by
  have hsymm : ∫ z : ℝ, z ∂(kacTelegraphLaw η ν τ) =
      ∫ z : ℝ, z ∂((kacTelegraphLaw η ν τ).map Neg.neg) := by
    rw [kacTelegraphLaw_map_neg]
  rw [integral_map (f := fun z : ℝ ↦ z) measurable_neg.aemeasurable (by fun_prop)] at hsymm
  have hsymm' : ∫ z : ℝ, z ∂(kacTelegraphLaw η ν τ) =
      ∫ z : ℝ, -z ∂(kacTelegraphLaw η ν τ) := hsymm
  rw [integral_neg] at hsymm'
  linarith

/-! ### 5. Closed-Form Variance of `kacTelegraphLaw` -/

private lemma tsum_pair_odd_even_two {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) :
    HasSum (fun m : ℕ ↦ f (2 * m + 2) + f (2 * m + 3)) (S - (f 0 + f 1)) := by
  have hf1 : HasSum (fun k : ℕ ↦ f (k + 1)) (S - f 0) := by
    rw [← Finset.sum_range_one f]
    exact (hasSum_nat_add_iff' (f := f) 1).mpr hf
  have h2 := tsum_odd_even_shift hf1
  simpa only [show ∀ m : ℕ, 2 * m + 1 + 1 = 2 * m + 2 by intro m; omega,
    show ∀ m : ℕ, 2 * m + 2 + 1 = 2 * m + 3 by intro m; omega,
    show f (0 + 1) = f 1 by rfl, sub_sub] using h2

private lemma integral_sq_kacUnitLaw {a : ℝ} (ha : 0 ≤ a) :
    2 * a ^ 2 * Real.exp a * ∫ x : ℝ, x ^ 2 ∂(kacUnitLaw a) =
      (2 * a - 1) * Real.exp a + Real.exp (-a) := by
  have hlaw : ∫ x : ℝ, x ^ 2 ∂(kacUnitLaw a) =
      Real.exp (-a) + ∫ x in (-1 : ℝ)..1, x ^ 2 * kacUnitKernel a x := by
    rw [integral_kacUnitLaw ha (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2)]
    simp only [smul_eq_mul, neg_sq, one_pow]
    congr 1
    · ring
    · exact intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hhas : HasSum
      (fun m : ℕ ↦ ∫ x in (-1 : ℝ)..1, x ^ 2 * kacTerm a x m)
      (∫ x in (-1 : ℝ)..1, ∑' m : ℕ, x ^ 2 * kacTerm a x m) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun m _ ↦ (1 + a / 2) * ((a ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ)))
      (fun m ↦ (by dsimp only [kacTerm, kacCoeff]; fun_prop :
        Continuous fun x ↦ x ^ 2 * kacTerm a x m).aestronglyMeasurable)
      (fun m ↦ Eventually.of_forall fun x hx ↦ by
        rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
        have hx1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
        have hx2 : ‖x ^ 2‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), ← sq_abs x]
          exact pow_le_one₀ (abs_nonneg x) hx1
        calc ‖x ^ 2 * kacTerm a x m‖
          _ = ‖x ^ 2‖ * ‖kacTerm a x m‖ := norm_mul _ _
          _ ≤ 1 * ((1 + |a| / 2) * ((|a| ^ 2 / 4 * (1 + 1 ^ 2)) ^ m / (m.factorial : ℝ))) :=
              mul_le_mul hx2 (norm_kacTerm_le le_rfl hx1 m) (norm_nonneg _) zero_le_one
          _ = (1 + a / 2) * ((a ^ 2 / 4 * 2) ^ m / (m.factorial : ℝ)) := by
              rw [abs_of_nonneg ha]; norm_num)
      (Eventually.of_forall fun _ _ ↦ summable_exp_bound (1 + a / 2) (a ^ 2 / 4 * 2))
      intervalIntegrable_const
      (Eventually.of_forall fun x _ ↦ ((summable_kacTerm a x).mul_left (x ^ 2)).hasSum)
  have hterm : ∀ m : ℕ,
      2 * a ^ 2 * Real.exp a * ((a * Real.exp (-a) / 2) *
          ∫ x in (-1 : ℝ)..1, x ^ 2 * kacTerm a x m) =
        2 * a ^ (2 * m + 3) / ((2 * m + 2).factorial : ℝ) -
          2 * a ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) +
          2 * a ^ (2 * m + 4) / ((2 * m + 3).factorial : ℝ) := by
    intro m
    have hfun : (fun x : ℝ ↦ x ^ 2 * kacTerm a x m) =
        fun x ↦ kacCoeff a m * (x ^ (2 * 1) * (1 - x ^ 2) ^ m) := by
      ext x; dsimp only [kacTerm]; ring
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_sq_pow 1 m, kacCoeff]
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfm1 : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hf2m2 : ((2 * m + 2).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m + 2))
    have hfac_m1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_2m3 : ((2 * m + 3).factorial : ℝ) =
        (2 * (m : ℝ) + 3) * ((2 * m + 2).factorial : ℝ) := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hexpa : Real.exp a * Real.exp (-a) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have ha4 : (a ^ 2 / 4) ^ m * 4 ^ m = a ^ (2 * m) := by
      rw [div_pow, div_mul_cancel₀ _ (by positivity), ← pow_mul]
    have hsimp1 : 2 * a ^ 2 * Real.exp a *
        ((a * Real.exp (-a) / 2) *
          (((a ^ 2 / 4) ^ m * (1 / (m.factorial : ℝ) ^ 2 +
            a / (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)))) *
            (2 * 4 ^ m * (m.factorial : ℝ) * ((2 * 1).factorial : ℝ) *
              ((m + 1).factorial : ℝ) /
              ((1 : ℕ).factorial * ((2 * m + 2 * 1 + 1).factorial : ℝ))))) =
        (Real.exp a * Real.exp (-a)) *
          (4 * a ^ 3 * ((a ^ 2 / 4) ^ m * 4 ^ m) *
            ((m.factorial : ℝ) * ((m + 1).factorial : ℝ) / ((m.factorial : ℝ) ^ 2 *
              ((2 * m + 3).factorial : ℝ)) +
            a * (m.factorial : ℝ) * ((m + 1).factorial : ℝ) /
              (2 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ) *
                ((2 * m + 3).factorial : ℝ)))) := by
      simp only [Nat.factorial_one, Nat.cast_one, one_mul, mul_one,
        show (2 : ℕ).factorial = 2 by rfl, Nat.cast_ofNat]
      ring
    rw [hsimp1, hexpa, one_mul, ha4, hfac_2m3, hfac_m1]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h2m3 : (2 * (m : ℝ) + 3) ≠ 0 := by positivity
    field_simp; ring
  let f : ℕ → ℝ := fun k ↦
    2 * (a ^ (k + 1) / (k.factorial : ℝ)) - a ^ k / (k.factorial : ℝ) +
      (-a) ^ k / (k.factorial : ℝ)
  have hf_sum : HasSum f ((2 * a - 1) * Real.exp a + Real.exp (-a)) := by
    have h1 : HasSum (fun k : ℕ ↦ 2 * (a ^ (k + 1) / (k.factorial : ℝ))) (2 * a * Real.exp a) := by
      have h1' := (hasSum_exp_real a).mul_left (2 * a)
      refine h1'.congr_fun fun k ↦ ?_
      ring
    have h2 : HasSum (fun k : ℕ ↦ -(a ^ k / (k.factorial : ℝ))) (-Real.exp a) :=
      (hasSum_exp_real a).neg
    have hadd := (h1.add h2).add (hasSum_exp_real (-a))
    rw [show 2 * a * Real.exp a + -Real.exp a + Real.exp (-a) =
      (2 * a - 1) * Real.exp a + Real.exp (-a) by ring] at hadd
    exact hadd.congr_fun fun k ↦ by dsimp only [f]; ring
  have hshift := tsum_pair_odd_even_two hf_sum
  have hf01 : f 0 + f 1 = 2 * a ^ 2 := by simp [f]; ring
  have hterm_f : ∀ m : ℕ,
      f (2 * m + 2) + f (2 * m + 3) =
        2 * a ^ (2 * m + 3) / ((2 * m + 2).factorial : ℝ) -
          2 * a ^ (2 * m + 3) / ((2 * m + 3).factorial : ℝ) +
          2 * a ^ (2 * m + 4) / ((2 * m + 3).factorial : ℝ) := by
    intro m
    dsimp only [f]
    have heven : (-a) ^ (2 * m + 2) = a ^ (2 * m + 2) := by
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, neg_sq, ← pow_mul]
    have hodd : (-a) ^ (2 * m + 3) = -(a ^ (2 * m + 3)) := by
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, pow_succ, heven]; ring
    rw [heven, hodd]; ring
  rw [hlaw, mul_add,
    show 2 * a ^ 2 * Real.exp a * Real.exp (-a) = 2 * a ^ 2 by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]]
  have hker_eq : (fun x ↦ x ^ 2 * kacUnitKernel a x) =
      fun x ↦ (a * Real.exp (-a) / 2) * ∑' m : ℕ, x ^ 2 * kacTerm a x m := by
    ext x; rw [kacUnitKernel_eq_tsum_kacTerm]
    calc x ^ 2 * (a * Real.exp (-a) / 2 * ∑' m : ℕ, kacTerm a x m)
      _ = (a * Real.exp (-a) / 2) * (x ^ 2 * ∑' m : ℕ, kacTerm a x m) := by ring
      _ = (a * Real.exp (-a) / 2) * ∑' m : ℕ, x ^ 2 * kacTerm a x m := by rw [← tsum_mul_left]
  rw [hker_eq, intervalIntegral.integral_const_mul,
    ← ((hhas.mul_left (a * Real.exp (-a) / 2)).mul_left (2 * a ^ 2 * Real.exp a)).tsum_eq]
  simp_rw [hterm, ← hterm_f]
  rw [hshift.tsum_eq, hf01]
  ring

/-- Closed-form variance of the classical Goldstein–Kac telegraph law:
$\mathrm{Var}[X(\tau)] = \frac{2\nu}{\eta}
\bigl(\tau - \frac{1 - \mathrm{e}^{-\eta\tau}}{\eta}\bigr)$. -/
theorem variance_id_kacTelegraphLaw {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) (τ : ℝ≥0) :
    variance id (kacTelegraphLaw η ν τ) =
      (2 * ν / η) * ((τ : ℝ) - (1 - Real.exp (-η * (τ : ℝ))) / η) := by
  have hτ : (0 : ℝ) ≤ (τ : ℝ) := τ.coe_nonneg
  have hmap : variance id (kacTelegraphLaw η ν τ) =
      ν * (τ : ℝ) ^ 2 * variance id (kacUnitLaw (η * (τ : ℝ) / 2)) := by
    rw [kacTelegraphLaw_def, variance_id_map (by fun_prop : AEMeasurable _ _)]
    rw [variance_const_mul, mul_pow, Real.sq_sqrt hν]
    rfl
  rw [hmap]
  rcases eq_or_lt_of_le hτ with h0 | hpos
  · simp [← h0]
  · set a : ℝ := η * (τ : ℝ) / 2
    have ha : 0 < a := by positivity
    have hmean_zero : ∫ x : ℝ, x ∂(kacUnitLaw a) = 0 := by
      have hsymm : ∫ x : ℝ, x ∂(kacUnitLaw a) = ∫ x : ℝ, x ∂((kacUnitLaw a).map Neg.neg) := by
        rw [kacUnitLaw_map_neg]
      rw [integral_map (f := fun x : ℝ ↦ x) measurable_neg.aemeasurable (by fun_prop)] at hsymm
      have hsymm' : ∫ x : ℝ, x ∂(kacUnitLaw a) = ∫ x : ℝ, -x ∂(kacUnitLaw a) := hsymm
      rw [integral_neg] at hsymm'
      linarith
    rw [variance_of_integral_eq_zero measurable_id.aemeasurable hmean_zero]
    have hsq := integral_sq_kacUnitLaw ha.le
    have hden : 2 * a ^ 2 * Real.exp a ≠ 0 := by positivity
    have hvar_u : ∫ x : ℝ, x ^ 2 ∂(kacUnitLaw a) =
        ((2 * a - 1) * Real.exp a + Real.exp (-a)) / (2 * a ^ 2 * Real.exp a) :=
      (eq_div_iff hden).mpr (by linarith)
    simp only [id_eq]
    rw [hvar_u]
    have hτ_eq : (τ : ℝ) = 2 * a / η := by dsimp only [a]; field_simp
    have h2a_eq : 2 * a = η * (τ : ℝ) := by dsimp only [a]; ring
    have hexp_2a : Real.exp (-a) / Real.exp a = Real.exp (-η * (τ : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, show -a + -a = -(2 * a) by ring,
        h2a_eq, neg_mul]
    rw [← hexp_2a, hτ_eq]
    have hη_ne : η ≠ 0 := hη.ne'
    have ha_ne : a ≠ 0 := ha.ne'
    have hexp_ne : Real.exp a ≠ 0 := Real.exp_ne_zero a
    field_simp; ring

end Papers.arxiv_2101_07323
