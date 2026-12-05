module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Second Order Transfer
   Equations; and Generalizations to Arbitrary Orders", arXiv:2103.09292,
   https://arxiv.org/abs/2103.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2103_09292.Examples
public import Papers.arxiv_2103_09292.TransferEquationCore

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Real Positivity, Global Bounds, and Two-Sided Asymptotics of Example 3

This module establishes the real-axis positivity, global real upper bounds, and two-sided Gaussian
asymptotics of entire left-bounded solutions to the Gaussian-factor transfer equation from the
unnumbered `Some Examples` section of James David Nixon's preprint *Second Order Transfer
Equations; and Generalizations to Arbitrary Orders* (`arXiv:2103.09292v1`), under standard Lean
axioms.

For any entire left-bounded solution $y : \mathbb{C} \to \mathbb{C}$ of
$$y(s + k) = \exp\!\bigl(y(s) y(s + 1) \cdots y(s + k - 1) - s^2\bigr),$$
we prove:

1. **Schwarz reflection and real-axis positivity** (`example3_schwarzReflection_differentiable`,
   `example3_schwarzReflection_eqOn`, `example3_real_eq`, `example3_real_pos`): Schwarz reflection
   $s \mapsto \overline{y(\bar{s})}$ solves the same transfer equation and is left-bounded on
   $\{|\mathrm{Im}(s)| < 1\}$, so sub-strip uniqueness `eqOn_transfer_substrip` forces
   $y(x) \in (0, \infty)$ for all $x \in \mathbb{R}$.
2. **Global real upper bound** (`example3_real_bounded`): combining left-decay with elementary
   exponential estimates and step-$1$ rightward induction for $k = 0$, $k = 1$, and $k \ge 2$
   yields a global bound $0 < y(x) \le C$ on $\mathbb{R}$.
3. **Gaussian bound and two-sided real and strip asymptotics** (`example3_real_gaussian_bound`,
   `example3_real_tendsto_zero`, `example3_twoSided_asymptotic`,
   `example3_strip_twoSided_asymptotic`): $|y(x)| \le \exp(C^k) \exp(-(x - k)^2)$ on $\mathbb{R}$,
   whence for $1 \le k$ both along $\mathbb{R}$ and on an open horizontal strip
   $\{|\mathrm{Im}(s)| < \eta\}$ one has $y(s) \to 0$ and $y(s) / \exp(-(s - k)^2) \to 1$ as
   $\mathrm{Re}(s) \to \pm \infty$.
4. **Disproof of positive-exponent asymptotic** (`example3_not_pos_exp_asymptotic`): along
   $\mathbb{R}$, $y(x) / \exp((x - k)^2) \to 0 \ne 1$ as $x \to \pm \infty$.

## Main declarations

* `Papers.arxiv_2103_09292.example3_schwarzReflection_differentiable` and
  `Papers.arxiv_2103_09292.example3_schwarzReflection_eqOn`: holomorphy and sub-strip invariance
  under Schwarz reflection.
* `Papers.arxiv_2103_09292.example3_real_eq`, `Papers.arxiv_2103_09292.example3_real_pos`, and
  `Papers.arxiv_2103_09292.example3_real_bounded`: real-axis functional equation, strict
  positivity, and global upper bound on $\mathbb{R}$.
* `Papers.arxiv_2103_09292.example3_real_gaussian_bound`,
  `Papers.arxiv_2103_09292.example3_real_tendsto_zero`,
  `Papers.arxiv_2103_09292.example3_twoSided_asymptotic`, and
  `Papers.arxiv_2103_09292.example3_strip_twoSided_asymptotic`: global Gaussian decay and
  two-sided Gaussian asymptotics on $\mathbb{R}$ and on an open horizontal strip.
* `Papers.arxiv_2103_09292.example3_not_pos_exp_asymptotic`: disproof of the positive-exponent
  asymptotic $e^{(s - k)^2}$.

## Source correspondence

* `Some Examples` (`arXiv:2103.09292v1`, lines 394–403): two-sided Gaussian asymptotic of the
  solution to $y(s + k) = \exp(y(s)\cdots y(s + k - 1) - s^2)$ as $\mathrm{Re}(s) \to \pm \infty$.

## Formalization Notes

* In `Some Examples` (`arXiv:2103.09292v1`, line 403), the asymptotic of the Gaussian-factor
  solution as $\mathrm{Re}(s) \to \pm \infty$ is printed as $e^{(s - k)^2}$ rather than
  $e^{-(s - k)^2}$; `example3_not_pos_exp_asymptotic` proves that
  $y(x) / \exp((x - k)^2) \to 0 \ne 1$ as $x \to \pm \infty$, while `example3_twoSided_asymptotic`
  and `example3_strip_twoSided_asymptotic` establish $y(s) / \exp(-(s - k)^2) \to 1$.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2103_09292

/-! ### Private helper bounds on `example3F` -/

private theorem compact_norm_bound {K : Set ℂ} (hK : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s ∈ K, ‖s‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun s hs ↦ ?_⟩
  have hmem := hR hs
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left R 0)

private theorem example3F_differentiableOn (k : ℕ) :
    DifferentiableOn ℂ (fun p : ℂ × (Fin k → ℂ) ↦ example3F k p.1 p.2)
      (Set.univ ×ˢ Set.univ.pi fun _ ↦ Set.univ) := by
  have hd : Differentiable ℂ
      (fun p : ℂ × (Fin k → ℂ) ↦ Complex.exp ((∏ i : Fin k, p.2 i) - p.1 ^ 2)) := by
    have hprod : Differentiable ℂ (fun p : ℂ × (Fin k → ℂ) ↦ ∏ i : Fin k, p.2 i) := by
      have hcoord : ∀ i : Fin k, Differentiable ℂ (fun p : ℂ × (Fin k → ℂ) ↦ p.2 i) := fun i ↦
        (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin k ↦ ℂ) i).comp
          (differentiable_snd (𝕜 := ℂ) (E := ℂ) (F := Fin k → ℂ))
      have hfin : ∀ t : Finset (Fin k),
          Differentiable ℂ (fun p : ℂ × (Fin k → ℂ) ↦ ∏ i ∈ t, p.2 i) := by
        intro t
        induction t using Finset.induction with
        | empty => simp [differentiable_const]
        | insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact (hcoord a).mul ih
      exact hfin Finset.univ
    exact (hprod.sub ((differentiable_fst (𝕜 := ℂ)).pow 2)).cexp
  simpa only [example3F_apply] using hd.differentiableOn

private theorem example3F_summable (k : ℕ) :
    ∀ K ⊆ (Set.univ : Set ℂ), IsCompact K → ∀ N ⊆ (Set.univ : Set ℂ), IsCompact N →
      ∃ c : ℕ → ℝ, Summable c ∧ ∀ j : ℕ, 1 ≤ j →
        ∀ s ∈ K, ∀ z : Fin k → ℂ, (∀ i, z i ∈ N) → ‖example3F k (s - j) z - 0‖ ≤ c j := by
  intro K _ hK N _ hN
  obtain ⟨R_K, _, hRK⟩ := compact_norm_bound hK
  obtain ⟨R_N, _, hRN⟩ := compact_norm_bound hN
  let J₀ : ℕ := max 4 (Nat.ceil (2 * R_K))
  let C : ℝ := Real.exp (R_N ^ k + R_K ^ 2)
  let c : ℕ → ℝ := fun j ↦ if j < J₀ then C else C * (Real.exp (-1)) ^ j
  refine ⟨c, ?_, fun j _ s hs z hz ↦ ?_⟩
  · rw [← summable_nat_add_iff J₀]
    have htail : (fun j : ℕ ↦ c (j + J₀)) =
        fun j : ℕ ↦ C * (Real.exp (-1)) ^ (j + J₀) := by
      ext j
      have hnot : ¬ j + J₀ < J₀ := by omega
      simp [c, hnot]
    rw [htail]
    have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact (summable_nat_add_iff J₀).mpr
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hexp_lt).mul_left C)
  · rw [sub_zero, example3F_apply, Complex.norm_exp]
    have hprod_bd : (∏ i : Fin k, z i).re ≤ R_N ^ k := by
      calc
        (∏ i : Fin k, z i).re ≤ ‖∏ i : Fin k, z i‖ :=
          le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
        _ = ∏ i : Fin k, ‖z i‖ := norm_prod _ _
        _ ≤ ∏ _i : Fin k, R_N := Finset.prod_le_prod₀
          (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hRN (z i) (hz i))
        _ = R_N ^ k := by simp
    have him_bd : s.im ^ 2 ≤ R_K ^ 2 := by
      have him_abs : |s.im| ≤ R_K := (Complex.abs_im_le_norm s).trans (hRK s hs)
      calc
        s.im ^ 2 = |s.im| ^ 2 := (sq_abs _).symm
        _ ≤ R_K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) him_abs 2
    have hsq_re : ((s - (j : ℂ)) ^ 2).re = (s.re - j) ^ 2 - s.im ^ 2 := by
      simp [sq, sub_re, sub_im]
    have hre_le : ((∏ i : Fin k, z i) - (s - (j : ℂ)) ^ 2).re ≤
        R_N ^ k + R_K ^ 2 - (s.re - j) ^ 2 := by
      rw [sub_re, hsq_re]; linarith
    by_cases hj : j < J₀
    · simp only [c, hj, ↓reduceIte, C]
      exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (s.re - j)])
    · simp only [c, hj, ↓reduceIte, C]
      have hj_ge : J₀ ≤ j := Nat.le_of_not_lt hj
      have hj_ge4 : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_max_left 4 _).trans hj_ge
      have h2RK_le : 2 * R_K ≤ (j : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 4 _).trans hj_ge)
      have hsre_le : s.re ≤ R_K :=
        (le_trans (le_abs_self _) (Complex.abs_re_le_norm s)).trans (hRK s hs)
      have hhalf_le : (j : ℝ) / 2 ≤ (j : ℝ) - s.re := by linarith
      have hj_le_sq : (j : ℝ) ≤ (s.re - j) ^ 2 := by
        have h1 : (j : ℝ) ^ 2 / 4 ≤ (s.re - j) ^ 2 := by
          calc
            (j : ℝ) ^ 2 / 4 = ((j : ℝ) / 2) ^ 2 := by ring
            _ ≤ ((j : ℝ) - s.re) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf_le 2
            _ = (s.re - j) ^ 2 := by ring
        exact (by nlinarith : (j : ℝ) ≤ (j : ℝ) ^ 2 / 4).trans h1
      calc
        Real.exp ((∏ i : Fin k, z i) - (s - (j : ℂ)) ^ 2).re
          ≤ Real.exp (R_N ^ k + R_K ^ 2 + (j : ℕ) * (-1 : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = C * (Real.exp (-1)) ^ j := by rw [Real.exp_add, Real.exp_nat_mul]

/-! ### Schwarz reflection and real-axis positivity -/

/-- Schwarz reflection preserves entire holomorphic functions: if `y : ℂ → ℂ` is entire, then so
is `s ↦ star (y (star s))`. -/
theorem example3_schwarzReflection_differentiable {y : ℂ → ℂ} (hy_diff : Differentiable ℂ y) :
    Differentiable ℂ (fun s : ℂ ↦ star (y (star s))) := by
  intro s₀
  have hslope : Tendsto (slope y (star s₀)) (𝓝[≠] (star s₀)) (𝓝 (deriv y (star s₀))) :=
    hasDerivAt_iff_tendsto_slope.mp (hy_diff (star s₀)).hasDerivAt
  have hstar_tend : Tendsto (star : ℂ → ℂ) (𝓝[≠] s₀) (𝓝[≠] (star s₀)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_star.tendsto s₀).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun s hs ↦
        star_injective.ne (Set.mem_compl_singleton_iff.mp hs)
  have hcomp : Tendsto (fun s : ℂ ↦ star (slope y (star s₀) (star s))) (𝓝[≠] s₀)
      (𝓝 (star (deriv y (star s₀)))) :=
    (continuous_star.tendsto _).comp (hslope.comp hstar_tend)
  have hcongr : slope (fun s : ℂ ↦ star (y (star s))) s₀ =
      fun s : ℂ ↦ star (slope y (star s₀) (star s)) := by
    ext s
    simp only [slope, vsub_eq_sub, smul_eq_mul, star_mul, star_inv₀, star_sub, star_star]
    ring
  rw [← hcongr] at hcomp
  exact (hasDerivAt_iff_tendsto_slope.mpr hcomp).differentiableAt

/-- Schwarz reflection fixes any left-bounded solution of the Gaussian-factor transfer equation on
the horizontal strip `{s : ℂ | -1 < s.im ∧ s.im < 1}`. -/
theorem example3_schwarzReflection_eqOn {k : ℕ} {y : ℂ → ℂ}
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ) :
    Set.EqOn (fun s : ℂ ↦ star (y (star s))) y {s : ℂ | -1 < s.im ∧ s.im < 1} := by
  let yRef : ℂ → ℂ := fun s ↦ star (y (star s))
  have hyRef_eq : ∀ s : ℂ, -1 < s.im → s.im < 1 →
      yRef (s + k) = example3F k s (fun i ↦ yRef (s + i)) := by
    intro s _ _
    dsimp only [yRef]
    rw [example3F_apply]
    change (starRingEnd ℂ) (y ((starRingEnd ℂ) (s + (k : ℂ)))) =
      Complex.exp ((∏ i : Fin k, (starRingEnd ℂ) (y ((starRingEnd ℂ) (s + (i : ℂ))))) - s ^ 2)
    have harg : (starRingEnd ℂ) (s + (k : ℂ)) = (starRingEnd ℂ) s + (k : ℂ) := by simp
    rw [harg, hy_eq ((starRingEnd ℂ) s), ← Complex.exp_conj]
    congr 1
    rw [map_sub, map_prod, map_pow, Complex.conj_conj]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  have hS : (Set.univ : Set ℂ) = {s : ℂ | ⊥ < (s.im : EReal) ∧ (s.im : EReal) < ⊤} := by
    ext s; simp [EReal.bot_lt_coe, EReal.coe_lt_top]
  let δ' : ℝ := max δ 1
  have hδ' : 0 < δ' := lt_of_lt_of_le zero_lt_one (le_max_right δ 1)
  have hyRef_bd : ∃ J₁ : ℝ, ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J₁ →
      yRef s ∈ Metric.closedBall (0 : ℂ) δ' := by
    refine ⟨J, fun s hs₁ hs₂ hs_re ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    change ‖star (y (star s))‖ ≤ δ'
    rw [norm_star]
    have hsim : -1 < (star s).im ∧ (star s).im < 1 := by
      simp only [Complex.star_def, conj_im]
      exact ⟨by linarith, by linarith⟩
    exact (hy_bd (star s) hsim.1 hsim.2 (by simpa using hs_re)).trans (le_max_left δ 1)
  have hy_bd' : ∃ J₂ : ℝ, ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J₂ →
      y s ∈ Metric.closedBall (0 : ℂ) δ' :=
    ⟨J, fun s hs₁ hs₂ hs_re ↦ mem_closedBall_zero_iff.mpr
      ((hy_bd s hs₁ hs₂ hs_re).trans (le_max_left δ 1))⟩
  exact eqOn_transfer_substrip hS (example3F_differentiableOn k) (example3F_summable k)
    hδ' (subset_univ _) (EReal.bot_lt_coe (-1)) (EReal.coe_lt_top 1)
    hyRef_eq (fun s _ _ ↦ by rw [example3F_apply]; exact hy_eq s) hyRef_bd hy_bd'

/-- Real-axis functional equation for any solution of the Gaussian-factor transfer equation that
is real-valued on `ℝ`. -/
theorem example3_real_eq {k : ℕ} {y : ℂ → ℂ}
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    (hy_real : ∀ x : ℝ, (y x).im = 0) (x : ℝ) :
    (y x).re = Real.exp ((∏ i : Fin k, (y (x - k + i)).re) - (x - k) ^ 2) := by
  have hy_back : y x = Complex.exp ((∏ i : Fin k, y (x - k + i)) - ((x : ℂ) - k) ^ 2) := by
    simpa [sub_add_cancel] using hy_eq ((x : ℂ) - k)
  have hreal_val : ∀ t : ℝ, y (t : ℂ) = ((y (t : ℂ)).re : ℂ) := fun t ↦
    Complex.ext rfl (by simp [hy_real t])
  have hexp_arg : (∏ i : Fin k, y ((x : ℂ) - k + i)) - ((x : ℂ) - k) ^ 2 =
      (((∏ i : Fin k, (y (x - k + i)).re) - (x - k) ^ 2 : ℝ) : ℂ) := by
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : ((x : ℂ) - (k : ℂ) + (i : ℂ)) = ((x - k + (i : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hi, hreal_val (x - k + i)]
    simp only [Complex.ofReal_re]
  rw [hy_back, hexp_arg, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Any left-bounded solution of the Gaussian-factor transfer equation is real-valued and strictly
positive on the real axis. -/
theorem example3_real_pos {k : ℕ} {y : ℂ → ℂ}
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ) :
    ∀ x : ℝ, (y x).im = 0 ∧ 0 < (y x).re ∧ y x = ((y x).re : ℂ) := by
  have heqOn := example3_schwarzReflection_eqOn hy_eq hy_bd
  have hy_im : ∀ x : ℝ, (y x).im = 0 := by
    intro x
    have hx_mem : (x : ℂ) ∈ {s : ℂ | -1 < s.im ∧ s.im < 1} := by
      simp only [Set.mem_ofPred_eq, Complex.ofReal_im]
      constructor <;> norm_num
    have href : star (y (x : ℂ)) = y (x : ℂ) := by simpa using heqOn hx_mem
    have him := congrArg Complex.im href
    simp only [Complex.star_def, conj_im] at him
    linarith
  intro x
  refine ⟨hy_im x, ?_, Complex.ext rfl (by simp [hy_im x])⟩
  rw [example3_real_eq hy_eq hy_im x]
  exact Real.exp_pos _

/-! ### Elementary exponential bounds and global real upper bound -/

private theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := sub_pos.mpr hx
  rw [Real.exp_neg] at h1
  calc
    Real.exp x = ((Real.exp x)⁻¹)⁻¹ := (inv_inv _).symm
    _ ≤ (1 - x)⁻¹ := inv_anti₀ hpos h1

private theorem exp_neg_le_inv_one_add {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ (1 + x)⁻¹ := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg]
  exact inv_anti₀ (by linarith) h1

private theorem exp_le_one_of_nonpos {x : ℝ} (hx : x ≤ 0) : Real.exp x ≤ 1 := by
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr hx

private theorem exp_half_lt : Real.exp (1 / 2) < 1.65 := by
  have hsq : Real.exp (1 / 2) ^ 2 < (1.65 : ℝ) ^ 2 := by
    calc
      Real.exp (1 / 2) ^ 2 = Real.exp (2 * (1 / 2 : ℝ)) := by
        simpa [sq] using (Real.exp_nat_mul (1 / 2) 2).symm
      _ = Real.exp 1 := by norm_num
      _ < 2.7182818286 := Real.exp_one_lt_d9
      _ < (1.65 : ℝ) ^ 2 := by norm_num
  nlinarith [Real.exp_pos (1 / 2)]

private theorem exp_quarter_lt : Real.exp (1 / 4) < 1.29 := by
  have hsq : Real.exp (1 / 4) ^ 2 < (1.29 : ℝ) ^ 2 := by
    calc
      Real.exp (1 / 4) ^ 2 = Real.exp (2 * (1 / 4 : ℝ)) := by
        simpa [sq] using (Real.exp_nat_mul (1 / 4) 2).symm
      _ = Real.exp (1 / 2) := by norm_num
      _ < 1.65 := exp_half_lt
      _ < (1.29 : ℝ) ^ 2 := by norm_num
  nlinarith [Real.exp_pos (1 / 4)]

private theorem exp_eighth_lt : Real.exp (1 / 8) < 1.14 := by
  have hsq : Real.exp (1 / 8) ^ 2 < (1.14 : ℝ) ^ 2 := by
    calc
      Real.exp (1 / 8) ^ 2 = Real.exp (2 * (1 / 8 : ℝ)) := by
        simpa [sq] using (Real.exp_nat_mul (1 / 8) 2).symm
      _ = Real.exp (1 / 4) := by norm_num
      _ < 1.29 := exp_quarter_lt
      _ < (1.14 : ℝ) ^ 2 := by norm_num
  nlinarith [Real.exp_pos (1 / 8)]

private theorem exp_neg_three_lt : Real.exp (-3) < 1 / 19 := by
  have hexp3 : (19 : ℝ) < Real.exp 3 := by
    have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc
      (19 : ℝ) < (2.7 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := by gcongr
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg]
  exact (inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)).mpr (by linarith)

private theorem exp_neg_17_18_lt : Real.exp (-17 / 18) < 2 / 5 := by
  have hsmall : Real.exp (1 / 18) ≤ 18 / 17 :=
    (exp_le_inv_one_sub (by norm_num : (1 / 18 : ℝ) < 1)).trans (by norm_num)
  have hsplit : Real.exp (-17 / 18) = (Real.exp 1)⁻¹ * Real.exp (1 / 18) := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  have hgt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hinv : (Real.exp 1)⁻¹ < (2.718 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr hgt
  calc
    Real.exp (-17 / 18) = (Real.exp 1)⁻¹ * Real.exp (1 / 18) := hsplit
    _ ≤ (Real.exp 1)⁻¹ * (18 / 17) :=
      mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr (Real.exp_pos 1).le)
    _ < (2.718 : ℝ)⁻¹ * (18 / 17) := by nlinarith
    _ < 2 / 5 := by norm_num

private theorem exp_neg_99_100_lt : Real.exp (-99 / 100) < 3 / 8 := by
  have hsmall : Real.exp (1 / 100) ≤ 100 / 99 :=
    (exp_le_inv_one_sub (by norm_num : (1 / 100 : ℝ) < 1)).trans (by norm_num)
  have hsplit : Real.exp (-99 / 100) = (Real.exp 1)⁻¹ * Real.exp (1 / 100) := by
    rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
  have hgt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hinv : (Real.exp 1)⁻¹ < (2.718 : ℝ)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr hgt
  calc
    Real.exp (-99 / 100) = (Real.exp 1)⁻¹ * Real.exp (1 / 100) := hsplit
    _ ≤ (Real.exp 1)⁻¹ * (100 / 99) :=
      mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr (Real.exp_pos 1).le)
    _ < (2.718 : ℝ)⁻¹ * (100 / 99) := by nlinarith
    _ < 3 / 8 := by norm_num

private theorem example3_real_left_tail_bound {k : ℕ} (hk : 1 ≤ k) {y : ℂ → ℂ}
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ)
    (hy_pos : ∀ x : ℝ, 0 < (y x).re)
    (hy_real_eq : ∀ x : ℝ,
      (y x).re = Real.exp ((∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re) - (x - k) ^ 2)) :
    ∀ x : ℝ, x ≤ (k : ℝ) - 2 → (y x).re ≤ Real.exp (-3) := by
  have hleft := (example3_left_asymptotic hk hy_eq hy_bd).2.2.1
  have hofReal : Tendsto (fun x : ℝ ↦ (x : ℂ)) atBot
      (comap Complex.re atBot ⊓ 𝓟 {s : ℂ | -1 < s.im ∧ s.im < 1}) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr tendsto_id, tendsto_principal.mpr ?_⟩
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [Set.mem_ofPred_eq, Complex.ofReal_im]
    constructor <;> norm_num
  have hf_bot : Tendsto (fun x : ℝ ↦ (y x).re) atBot (𝓝 0) :=
    (Complex.continuous_re.tendsto 0).comp (hleft.comp hofReal)
  obtain ⟨J₁, hJ₁⟩ := Filter.eventually_atBot.mp (hf_bot.eventually (Iio_mem_nhds zero_lt_one))
  let M : ℕ := Nat.ceil (max 0 ((k : ℝ) - 2 - J₁))
  have hM_le : (k : ℝ) - 2 - M ≤ J₁ := by
    have hle : (k : ℝ) - 2 - J₁ ≤ (M : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
    linarith
  have hstep1 : ∀ n : ℕ, ∀ x : ℝ, x ≤ (k : ℝ) - 2 → x ≤ (k : ℝ) - 2 - M + n →
      (y x).re ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro x _ hxn
      simp only [Nat.cast_zero, add_zero] at hxn
      exact (hJ₁ x (by linarith)).le
    | succ n ih =>
      intro x hxk hxn
      by_cases hx_prev : x ≤ (k : ℝ) - 2 - M + n
      · exact ih x hxk hx_prev
      · have hprod_le : ∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re ≤ 1 := by
          refine Finset.prod_le_one₀ (fun i _ ↦ (hy_pos _).le) fun i _ ↦ ?_
          have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
          refine ih (x - k + i) (by linarith) ?_
          push_cast at hxn; linarith
        have hsq : (4 : ℝ) ≤ (x - k) ^ 2 := by
          have : x - k ≤ -2 := by linarith
          nlinarith
        rw [hy_real_eq x]
        exact exp_le_one_of_nonpos (by linarith)
  have hle1 : ∀ x : ℝ, x ≤ (k : ℝ) - 2 → (y x).re ≤ 1 := fun x hx ↦
    hstep1 M x hx (by simp [hx])
  intro x hx
  have hprod_le : ∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re ≤ 1 := by
    refine Finset.prod_le_one₀ (fun i _ ↦ (hy_pos _).le) fun i _ ↦ hle1 _ ?_
    have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
    linarith
  have hsq : (4 : ℝ) ≤ (x - k) ^ 2 := by
    have : x - k ≤ -2 := by linarith
    nlinarith
  rw [hy_real_eq x]
  exact Real.exp_le_exp.mpr (by linarith)

private theorem example3_real_bounded_k1 {y : ℂ → ℂ}
    (hy_real_eq : ∀ x : ℝ, (y x).re = Real.exp ((y ((x - 1 : ℝ) : ℂ)).re - (x - 1) ^ 2))
    (hleft : ∀ x : ℝ, x ≤ -1 → (y x).re ≤ Real.exp (-3)) :
    ∀ x : ℝ, (y x).re ≤ 4.75 := by
  have hm1 : ∀ x : ℝ, x ≤ -1 → (y x).re ≤ 1 / 19 := fun x hx ↦
    (hleft x hx).trans exp_neg_three_lt.le
  have hstep_le : ∀ z M B : ℝ, (y ((z - 1 : ℝ) : ℂ)).re ≤ M → Real.exp (M - (z - 1) ^ 2) ≤ B →
      (y z).re ≤ B := fun z M B hM hB ↦ by
    rw [hy_real_eq z]; exact (Real.exp_le_exp.mpr (by linarith)).trans hB
  have h0 : ∀ x : ℝ, -1 < x → x ≤ 0 → (y x).re ≤ 2 / 5 := by
    intro x _ hx0
    refine hstep_le x (1 / 19) (2 / 5) (hm1 (x - 1) (by linarith)) ?_
    have hsq : (1 : ℝ) ≤ (x - 1) ^ 2 := by nlinarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_17_18_lt.le
  have h01 : ∀ t : ℝ, 0 < t → t ≤ 1 → (y t).re ≤ Real.exp (2 / 5 - (1 - t) ^ 2) := by
    intro t ht0 ht1
    refine hstep_le t (2 / 5) _ (h0 (t - 1) (by linarith) (by linarith)) ?_
    exact Real.exp_le_exp.mpr (by linarith [show (t - 1) ^ 2 = (1 - t) ^ 2 by ring])
  have h05 : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (y t).re ≤ 1.5 ∧ (y ((t + 1 : ℝ) : ℂ)).re ≤ 3.51 ∧ (y ((t + 2 : ℝ) : ℂ)).re ≤ 4.73 ∧
        (y ((t + 3 : ℝ) : ℂ)).re ≤ 1.65 ∧ (y ((t + 4 : ℝ) : ℂ)).re ≤ 1 := by
    intro t ht0 ht1
    have h1lt : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsub1 : ∀ a b : ℝ, a - 1 = b → ((t + a - 1 : ℝ) : ℂ) = ((t + b : ℝ) : ℂ) :=
      fun a b hab ↦ by congr 1; linarith
    rcases le_or_gt t (1 / 4) with htq1 | htq1
    · have hf0 : (y t).re ≤ 7 / 8 := by
        have hsq : (9 / 16 : ℝ) ≤ (1 - t) ^ 2 := by nlinarith
        have hb : Real.exp (-0.1625) ≤ (1 + 0.1625)⁻¹ := exp_neg_le_inv_one_add (by norm_num)
        exact ((h01 t ht0 ht1).trans (Real.exp_le_exp.mpr (by linarith))).trans
          (hb.trans (by norm_num))
      have hf1 : (y ((t + 1 : ℝ) : ℂ)).re ≤ 2.43 := by
        refine hstep_le (t + 1) (7 / 8) 2.43 (by simpa [add_sub_cancel_right] using hf0) ?_
        have h78 : Real.exp (7 / 8 : ℝ) =
            Real.exp (1 / 2) * Real.exp (1 / 4) * Real.exp (1 / 8) := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        have hmul : Real.exp (1 / 2) * Real.exp (1 / 4) * Real.exp (1 / 8) ≤ 2.43 := by
          have hab : Real.exp (1 / 2) * Real.exp (1 / 4) < 1.65 * 1.29 := by
            nlinarith [exp_half_lt, exp_quarter_lt, Real.exp_pos (1 / 2), Real.exp_pos (1 / 4)]
          nlinarith [hab, exp_eighth_lt, Real.exp_pos (1 / 8),
            mul_pos (Real.exp_pos (1 / 2)) (Real.exp_pos (1 / 4))]
        exact (Real.exp_le_exp.mpr (by linarith [sq_nonneg (t + 1 - 1)])).trans (h78 ▸ hmul)
      have hf2 : (y ((t + 2 : ℝ) : ℂ)).re ≤ 4.49 := by
        refine hstep_le (t + 2) 2.43 4.49 (by rw [hsub1 2 1 (by norm_num)]; exact hf1) ?_
        have hsq : (1 : ℝ) ≤ (t + 2 - 1) ^ 2 := by nlinarith
        have h32 : Real.exp (3 / 2 : ℝ) = Real.exp 1 * Real.exp (1 / 2) := by
          rw [← Real.exp_add]; norm_num
        have hmul : Real.exp 1 * Real.exp (1 / 2) ≤ 4.49 := by
          nlinarith [h1lt, exp_half_lt, Real.exp_pos 1, Real.exp_pos (1 / 2)]
        exact (Real.exp_le_exp.mpr (by linarith)).trans (h32 ▸ hmul)
      have hf3 : (y ((t + 3 : ℝ) : ℂ)).re ≤ 1.65 := by
        refine hstep_le (t + 3) 4.49 1.65 (by rw [hsub1 3 2 (by norm_num)]; exact hf2) ?_
        have hsq : (4 : ℝ) ≤ (t + 3 - 1) ^ 2 := by nlinarith
        exact (Real.exp_le_exp.mpr (by linarith)).trans exp_half_lt.le
      have hf4 : (y ((t + 4 : ℝ) : ℂ)).re ≤ 1 := by
        refine hstep_le (t + 4) 1.65 1 (by rw [hsub1 4 3 (by norm_num)]; exact hf3) ?_
        have hsq : (9 : ℝ) ≤ (t + 4 - 1) ^ 2 := by nlinarith
        exact exp_le_one_of_nonpos (by linarith)
      exact ⟨hf0.trans (by norm_num), hf1.trans (by norm_num), hf2.trans (by norm_num), hf3, hf4⟩
    · rcases le_or_gt t (1 / 2) with htq2 | htq2
      · have hf0 : (y t).re ≤ 1.18 := by
          have hsq : (1 / 4 : ℝ) ≤ (1 - t) ^ 2 := by nlinarith
          have hb : Real.exp 0.15 ≤ (1 - 0.15 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
          exact ((h01 t ht0 ht1).trans (Real.exp_le_exp.mpr (by linarith))).trans
            (hb.trans (by norm_num))
        have hf1 : (y ((t + 1 : ℝ) : ℂ)).re ≤ 3.11 := by
          refine hstep_le (t + 1) 1.18 3.11 (by simpa [add_sub_cancel_right] using hf0) ?_
          have hsq : (1 / 16 : ℝ) ≤ (t + 1 - 1) ^ 2 := by nlinarith
          have h98 : Real.exp (9 / 8 : ℝ) = Real.exp 1 * Real.exp (1 / 8) := by
            rw [← Real.exp_add]; norm_num
          have hmul : Real.exp 1 * Real.exp (1 / 8) ≤ 3.11 := by
            nlinarith [h1lt, exp_eighth_lt, Real.exp_pos 1, Real.exp_pos (1 / 8)]
          exact (Real.exp_le_exp.mpr (by linarith)).trans (h98 ▸ hmul)
        have hf2 : (y ((t + 2 : ℝ) : ℂ)).re ≤ 4.73 := by
          refine hstep_le (t + 2) 3.11 4.73 (by rw [hsub1 2 1 (by norm_num)]; exact hf1) ?_
          have hsq : (25 / 16 : ℝ) ≤ (t + 2 - 1) ^ 2 := by nlinarith
          have h155 : Real.exp (1.55 : ℝ) =
              Real.exp 1 * Real.exp (1 / 2) * Real.exp (0.05 : ℝ) := by
            rw [← Real.exp_add, ← Real.exp_add]; norm_num
          have hsm : Real.exp (0.05 : ℝ) ≤ 20 / 19 :=
            (exp_le_inv_one_sub (by norm_num : (0.05 : ℝ) < 1)).trans (by norm_num)
          have hmul : Real.exp 1 * Real.exp (1 / 2) * Real.exp (0.05 : ℝ) ≤ 4.73 := by
            have hab : Real.exp 1 * Real.exp (1 / 2) < 2.72 * 1.65 := by
              nlinarith [h1lt, exp_half_lt, Real.exp_pos 1, Real.exp_pos (1 / 2)]
            nlinarith [hab, hsm, Real.exp_pos (0.05 : ℝ),
              mul_pos (Real.exp_pos 1) (Real.exp_pos (1 / 2))]
          exact (Real.exp_le_exp.mpr (by linarith)).trans (h155 ▸ hmul)
        have hf3 : (y ((t + 3 : ℝ) : ℂ)).re ≤ 1 := by
          refine hstep_le (t + 3) 4.73 1 (by rw [hsub1 3 2 (by norm_num)]; exact hf2) ?_
          have hsq : (81 / 16 : ℝ) ≤ (t + 3 - 1) ^ 2 := by nlinarith
          exact exp_le_one_of_nonpos (by linarith)
        have hf4 : (y ((t + 4 : ℝ) : ℂ)).re ≤ 1 := by
          refine hstep_le (t + 4) 1 1 (by rw [hsub1 4 3 (by norm_num)]; exact hf3) ?_
          have hsq : (9 : ℝ) ≤ (t + 4 - 1) ^ 2 := by nlinarith
          exact exp_le_one_of_nonpos (by linarith)
        exact ⟨hf0.trans (by norm_num), hf1.trans (by norm_num), hf2, hf3.trans (by norm_num), hf4⟩
      · rcases le_or_gt t (3 / 4) with htq3 | htq3
        · have hf0 : (y t).re ≤ 1.48 := by
            have hsq : (1 / 16 : ℝ) ≤ (1 - t) ^ 2 := by nlinarith
            have h38 : Real.exp (3 / 8 : ℝ) = Real.exp (1 / 4) * Real.exp (1 / 8) := by
              rw [← Real.exp_add]; norm_num
            have hmul : Real.exp (1 / 4) * Real.exp (1 / 8) ≤ 1.48 := by
              nlinarith [exp_quarter_lt, exp_eighth_lt, Real.exp_pos (1 / 4), Real.exp_pos (1 / 8)]
            exact ((h01 t ht0 ht1).trans (Real.exp_le_exp.mpr (by linarith))).trans (h38 ▸ hmul)
          have hf1 : (y ((t + 1 : ℝ) : ℂ)).re ≤ 3.51 := by
            refine hstep_le (t + 1) 1.48 3.51 (by simpa [add_sub_cancel_right] using hf0) ?_
            have hsq : (1 / 4 : ℝ) ≤ (t + 1 - 1) ^ 2 := by nlinarith
            have h54 : Real.exp (5 / 4 : ℝ) = Real.exp 1 * Real.exp (1 / 4) := by
              rw [← Real.exp_add]; norm_num
            have hmul : Real.exp 1 * Real.exp (1 / 4) ≤ 3.51 := by
              nlinarith [h1lt, exp_quarter_lt, Real.exp_pos 1, Real.exp_pos (1 / 4)]
            exact (Real.exp_le_exp.mpr (by linarith)).trans (h54 ▸ hmul)
          have hf2 : (y ((t + 2 : ℝ) : ℂ)).re ≤ 4.01 := by
            refine hstep_le (t + 2) 3.51 4.01 (by rw [hsub1 2 1 (by norm_num)]; exact hf1) ?_
            have hsq : (9 / 4 : ℝ) ≤ (t + 2 - 1) ^ 2 := by nlinarith
            have h118 : Real.exp (11 / 8 : ℝ) =
                Real.exp 1 * Real.exp (1 / 4) * Real.exp (1 / 8) := by
              rw [← Real.exp_add, ← Real.exp_add]; norm_num
            have hmul : Real.exp 1 * Real.exp (1 / 4) * Real.exp (1 / 8) ≤ 4.01 := by
              have hab : Real.exp 1 * Real.exp (1 / 4) < 2.72 * 1.29 := by
                nlinarith [h1lt, exp_quarter_lt, Real.exp_pos 1, Real.exp_pos (1 / 4)]
              nlinarith [hab, exp_eighth_lt, Real.exp_pos (1 / 8),
                mul_pos (Real.exp_pos 1) (Real.exp_pos (1 / 4))]
            exact (Real.exp_le_exp.mpr (by linarith)).trans (h118 ▸ hmul)
          have hf3 : (y ((t + 3 : ℝ) : ℂ)).re ≤ 1 := by
            refine hstep_le (t + 3) 4.01 1 (by rw [hsub1 3 2 (by norm_num)]; exact hf2) ?_
            have hsq : (25 / 4 : ℝ) ≤ (t + 3 - 1) ^ 2 := by nlinarith
            exact exp_le_one_of_nonpos (by linarith)
          have hf4 : (y ((t + 4 : ℝ) : ℂ)).re ≤ 1 := by
            refine hstep_le (t + 4) 1 1 (by rw [hsub1 4 3 (by norm_num)]; exact hf3) ?_
            have hsq : (9 : ℝ) ≤ (t + 4 - 1) ^ 2 := by nlinarith
            exact exp_le_one_of_nonpos (by linarith)
          exact ⟨hf0.trans (by norm_num), hf1, hf2.trans (by norm_num), hf3.trans (by norm_num),
            hf4⟩
        · have hf0 : (y t).re ≤ 1.5 := by
            have h04 : Real.exp (0.4 : ℝ) = Real.exp (1 / 2) * Real.exp (-0.1 : ℝ) := by
              rw [← Real.exp_add]; norm_num
            have hsm : Real.exp (-0.1 : ℝ) ≤ (1 + 0.1 : ℝ)⁻¹ :=
              exp_neg_le_inv_one_add (by norm_num)
            have hmul : Real.exp (1 / 2) * Real.exp (-0.1 : ℝ) ≤ 1.5 := by
              nlinarith [exp_half_lt, hsm, Real.exp_pos (1 / 2), Real.exp_pos (-0.1 : ℝ)]
            exact ((h01 t ht0 ht1).trans
              (Real.exp_le_exp.mpr (by linarith [sq_nonneg (1 - t)]))).trans (h04 ▸ hmul)
          have hf1 : (y ((t + 1 : ℝ) : ℂ)).re ≤ 2.72 := by
            refine hstep_le (t + 1) 1.5 2.72 (by simpa [add_sub_cancel_right] using hf0) ?_
            have hsq : (9 / 16 : ℝ) ≤ (t + 1 - 1) ^ 2 := by nlinarith
            exact (Real.exp_le_exp.mpr (by linarith)).trans h1lt.le
          have hf2 : (y ((t + 2 : ℝ) : ℂ)).re ≤ 1 := by
            refine hstep_le (t + 2) 2.72 1 (by rw [hsub1 2 1 (by norm_num)]; exact hf1) ?_
            have hsq : (49 / 16 : ℝ) ≤ (t + 2 - 1) ^ 2 := by nlinarith
            exact exp_le_one_of_nonpos (by linarith)
          have hf3 : (y ((t + 3 : ℝ) : ℂ)).re ≤ 1 := by
            refine hstep_le (t + 3) 1 1 (by rw [hsub1 3 2 (by norm_num)]; exact hf2) ?_
            have hsq : (4 : ℝ) ≤ (t + 3 - 1) ^ 2 := by nlinarith
            exact exp_le_one_of_nonpos (by linarith)
          have hf4 : (y ((t + 4 : ℝ) : ℂ)).re ≤ 1 := by
            refine hstep_le (t + 4) 1 1 (by rw [hsub1 4 3 (by norm_num)]; exact hf3) ?_
            have hsq : (9 : ℝ) ≤ (t + 4 - 1) ^ 2 := by nlinarith
            exact exp_le_one_of_nonpos (by linarith)
          exact ⟨hf0, hf1.trans (by norm_num), hf2.trans (by norm_num),
            hf3.trans (by norm_num), hf4⟩
  have hle_five : ∀ x : ℝ, x ≤ 5 → (y x).re ≤ 4.75 := by
    intro x hx5
    by_cases hxm1 : x ≤ -1
    · exact (hm1 x hxm1).trans (by norm_num)
    · by_cases hx0 : x ≤ 0
      · exact (h0 x (by linarith) hx0).trans (by norm_num)
      · by_cases hx1 : x ≤ 1
        · exact (h05 x (by linarith) hx1).1.trans (by norm_num)
        · by_cases hx2 : x ≤ 2
          · simpa [sub_add_cancel] using (h05 (x - 1) (by linarith) (by linarith)).2.1.trans
              (by norm_num)
          · by_cases hx3 : x ≤ 3
            · simpa [sub_add_cancel] using (h05 (x - 2) (by linarith) (by linarith)).2.2.1.trans
                (by norm_num)
            · by_cases hx4 : x ≤ 4
              · simpa [sub_add_cancel] using
                  (h05 (x - 3) (by linarith) (by linarith)).2.2.2.1.trans (by norm_num)
              · simpa [sub_add_cancel] using
                  (h05 (x - 4) (by linarith) (by linarith)).2.2.2.2.trans (by norm_num)
  have hright : ∀ n : ℕ, ∀ x : ℝ, 4 < x → x ≤ 5 + n → (y x).re ≤ 1 := by
    intro n
    induction n with
    | zero =>
      intro x hx4 hx5
      have hx5' : x ≤ 5 := by simpa using hx5
      simpa [sub_add_cancel] using (h05 (x - 4) (by linarith) (by linarith)).2.2.2.2
    | succ n ih =>
      intro x hx4 hxn
      by_cases hx_le : x ≤ 5 + n
      · exact ih x hx4 hx_le
      · have hx5 : 5 < x := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hprev : (y ((x - 1 : ℝ) : ℂ)).re ≤ 1 :=
          ih (x - 1) (by linarith) (by push_cast at hxn; linarith)
        have hsq : (1 : ℝ) ≤ (x - 1) ^ 2 := by nlinarith
        rw [hy_real_eq x]
        exact exp_le_one_of_nonpos (by linarith)
  intro x
  by_cases hx5 : x ≤ 5
  · exact hle_five x hx5
  · let n : ℕ := Nat.ceil (max 0 (x - 5))
    have hxn : x ≤ 5 + n := by
      have hle : x - 5 ≤ (n : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
      linarith
    exact (hright n x (by linarith) hxn).trans (by norm_num)

private theorem prod_fin_le_of_two {k : ℕ} {g : Fin k → ℝ} (hg_nn : ∀ i, 0 ≤ g i)
    {i₁ i₂ : Fin k} (hne : i₁ ≠ i₂) {a b : ℝ} (ha : g i₁ ≤ a) (hb : g i₂ ≤ b)
    (hrest : ∀ i, i ≠ i₁ → i ≠ i₂ → g i ≤ 1) :
    ∏ i : Fin k, g i ≤ a * b := by
  have ha_nn : 0 ≤ a := (hg_nn i₁).trans ha
  have hsplit : ∏ i : Fin k, g i =
      g i₁ * (g i₂ * ∏ i ∈ (Finset.univ.erase i₁).erase i₂, g i) := by
    rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i₁)]
    congr 1
    exact (Finset.mul_prod_erase (Finset.univ.erase i₁) g
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)).symm
  have hrest_le : ∏ i ∈ (Finset.univ.erase i₁).erase i₂, g i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ hg_nn i) fun i hi ↦
      hrest i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1
  have hrest_nn : 0 ≤ ∏ i ∈ (Finset.univ.erase i₁).erase i₂, g i :=
    Finset.prod_nonneg fun i _ ↦ hg_nn i
  rw [hsplit]
  have h2 : g i₂ * ∏ i ∈ (Finset.univ.erase i₁).erase i₂, g i ≤ b := by
    have h1 := mul_le_mul_of_nonneg_left hrest_le (hg_nn i₂)
    linarith [mul_one (g i₂)]
  exact mul_le_mul ha h2 (mul_nonneg (hg_nn i₂) hrest_nn) ha_nn

private theorem example3_real_bounded_k_ge_2 {k : ℕ} (hk : 2 ≤ k) {y : ℂ → ℂ}
    (hy_pos : ∀ x : ℝ, 0 < (y x).re)
    (hy_real_eq : ∀ x : ℝ,
      (y x).re = Real.exp ((∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re) - (x - k) ^ 2))
    (hleft : ∀ x : ℝ, x ≤ (k : ℝ) - 2 → (y x).re ≤ Real.exp (-3)) :
    ∀ x : ℝ, (y x).re ≤ 2.15 := by
  have hm2 : ∀ x : ℝ, x ≤ (k : ℝ) - 2 → (y x).re ≤ 1 / 19 := fun x hx ↦
    (hleft x hx).trans exp_neg_three_lt.le
  have hm1 : ∀ x : ℝ, (k : ℝ) - 2 < x → x ≤ (k : ℝ) - 1 → (y x).re ≤ 3 / 8 := by
    intro x _ hxk1
    have hprod : ∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re ≤ (1 / 19 : ℝ) ^ k := by
      calc
        ∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re ≤ ∏ _i : Fin k, (1 / 19 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ (hy_pos _).le) fun i _ ↦ hm2 _ ?_
          have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
          linarith
        _ = (1 / 19 : ℝ) ^ k := by simp
    have hpow : (1 / 19 : ℝ) ^ k ≤ 1 / 100 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans (by norm_num)
    have hsq : (1 : ℝ) ≤ (x - k) ^ 2 := by
      have : x - k ≤ -1 := by linarith
      nlinarith
    rw [hy_real_eq x]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_99_100_lt.le
  have hk0 : ∀ x : ℝ, (k : ℝ) - 1 < x → x ≤ k → (y x).re ≤ 1.05 := by
    intro x hxk1 hxk
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨k - 1, by omega⟩
    have hne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this; omega
    have hi0 : (y ((x - k + (i₀ : ℝ) : ℝ) : ℂ)).re ≤ 1 / 19 := by
      apply hm2
      simp only [i₀, Nat.cast_zero, add_zero]
      linarith [show (2 : ℝ) ≤ k from by exact_mod_cast hk]
    have hi1 : (y ((x - k + (i₁ : ℝ) : ℝ) : ℂ)).re ≤ 3 / 8 := by
      have hkcast : ((i₁ : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simp only [i₁]; rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hkcast]; exact hm1 _ (by linarith) (by linarith)
    have hrest : ∀ i : Fin k, i ≠ i₀ → i ≠ i₁ → (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re ≤ 1 := by
      intro i _ hi
      have hle : (i : ℝ) + 2 ≤ (k : ℝ) := by
        have := i.isLt; have hne' : (i : ℕ) ≠ k - 1 := fun h ↦ hi (Fin.ext h)
        exact_mod_cast (by omega : (i : ℕ) + 2 ≤ k)
      exact (hm2 _ (by linarith)).trans (by norm_num)
    have hprod := prod_fin_le_of_two
      (g := fun i : Fin k ↦ (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re)
      (fun i ↦ (hy_pos _).le) hne hi0 hi1 hrest
    rw [hy_real_eq x]
    exact (Real.exp_le_exp.mpr (by linarith [sq_nonneg (x - k)])).trans
      ((exp_le_inv_one_sub (by norm_num : (1 / 50 : ℝ) < 1)).trans (by norm_num))
  have hk1 : ∀ x : ℝ, (k : ℝ) < x → x ≤ k + 1 → (y x).re ≤ 1.66 := by
    intro x hxk hxk1
    let i₁ : Fin k := ⟨k - 2, by omega⟩
    let i₂ : Fin k := ⟨k - 1, by omega⟩
    have hne : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; simp [i₁, i₂] at this; omega
    have hi1 : (y ((x - k + (i₁ : ℝ) : ℝ) : ℂ)).re ≤ 3 / 8 := by
      have hkcast : ((i₁ : ℕ) : ℝ) = (k : ℝ) - 2 := by
        simp only [i₁]; rw [Nat.cast_sub (by omega), Nat.cast_two]
      rw [hkcast]; exact hm1 _ (by linarith) (by linarith)
    have hi2 : (y ((x - k + (i₂ : ℝ) : ℝ) : ℂ)).re ≤ 1.05 := by
      have hkcast : ((i₂ : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simp only [i₂]; rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hkcast]; exact hk0 _ (by linarith) (by linarith)
    have hrest : ∀ i : Fin k, i ≠ i₁ → i ≠ i₂ → (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re ≤ 1 := by
      intro i h1 h2
      have hle : (i : ℝ) + 3 ≤ (k : ℝ) := by
        have := i.isLt
        have h1' : (i : ℕ) ≠ k - 2 := fun h ↦ h1 (Fin.ext h)
        have h2' : (i : ℕ) ≠ k - 1 := fun h ↦ h2 (Fin.ext h)
        exact_mod_cast (by omega : (i : ℕ) + 3 ≤ k)
      exact (hm2 _ (by linarith)).trans (by norm_num)
    have hprod := prod_fin_le_of_two
      (g := fun i : Fin k ↦ (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re)
      (fun i ↦ (hy_pos _).le) hne hi1 hi2 hrest
    rw [hy_real_eq x]
    have h04 : Real.exp (0.4 : ℝ) = Real.exp (1 / 2) * Real.exp (-0.1 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    have hsm : Real.exp (-0.1 : ℝ) ≤ (1 + 0.1 : ℝ)⁻¹ := exp_neg_le_inv_one_add (by norm_num)
    have hmul : Real.exp (1 / 2) * Real.exp (-0.1 : ℝ) ≤ 1.66 := by
      nlinarith [exp_half_lt, hsm, Real.exp_pos (1 / 2), Real.exp_pos (-0.1 : ℝ)]
    exact (Real.exp_le_exp.mpr (by linarith [sq_nonneg (x - k)])).trans (h04 ▸ hmul)
  have hk2 : ∀ x : ℝ, (k : ℝ) + 1 < x → x ≤ k + 2 → (y x).re ≤ 2.15 := by
    intro x hxk1 hxk2
    let i₁ : Fin k := ⟨k - 2, by omega⟩
    let i₂ : Fin k := ⟨k - 1, by omega⟩
    have hne : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; simp [i₁, i₂] at this; omega
    have hi1 : (y ((x - k + (i₁ : ℝ) : ℝ) : ℂ)).re ≤ 1.05 := by
      have hkcast : ((i₁ : ℕ) : ℝ) = (k : ℝ) - 2 := by
        simp only [i₁]; rw [Nat.cast_sub (by omega), Nat.cast_two]
      rw [hkcast]; exact hk0 _ (by linarith) (by linarith)
    have hi2 : (y ((x - k + (i₂ : ℝ) : ℝ) : ℂ)).re ≤ 1.66 := by
      have hkcast : ((i₂ : ℕ) : ℝ) = (k : ℝ) - 1 := by
        simp only [i₂]; rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hkcast]; exact hk1 _ (by linarith) (by linarith)
    have hrest : ∀ i : Fin k, i ≠ i₁ → i ≠ i₂ → (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re ≤ 1 := by
      intro i h1 h2
      have hle : (i : ℝ) + 3 ≤ (k : ℝ) := by
        have := i.isLt
        have h1' : (i : ℕ) ≠ k - 2 := fun h ↦ h1 (Fin.ext h)
        have h2' : (i : ℕ) ≠ k - 1 := fun h ↦ h2 (Fin.ext h)
        exact_mod_cast (by omega : (i : ℕ) + 3 ≤ k)
      by_cases hm : x - k + i ≤ (k : ℝ) - 2
      · exact (hm2 _ hm).trans (by norm_num)
      · exact (hm1 _ (by linarith) (by linarith)).trans (by norm_num)
    have hprod := prod_fin_le_of_two
      (g := fun i : Fin k ↦ (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re)
      (fun i ↦ (hy_pos _).le) hne hi1 hi2 hrest
    have hsq : (1 : ℝ) ≤ (x - k) ^ 2 := by nlinarith
    rw [hy_real_eq x]
    have h34 : Real.exp (0.75 : ℝ) = Real.exp (1 / 2) * Real.exp (1 / 4) := by
      rw [← Real.exp_add]; norm_num
    have hmul : Real.exp (1 / 2) * Real.exp (1 / 4) ≤ 2.15 := by
      nlinarith [exp_half_lt, exp_quarter_lt, Real.exp_pos (1 / 2), Real.exp_pos (1 / 4)]
    exact (Real.exp_le_exp.mpr (by linarith)).trans (h34 ▸ hmul)
  let B : ℝ → ℝ := fun t ↦
    if t ≤ (k : ℝ) - 1 then 1 else
      if t ≤ k then 1.05 else
        if t ≤ k + 1 then 1.66 else
          if t ≤ k + 2 then 2.15 else 1
  have hB_ge1 : ∀ t, 1 ≤ B t := fun t ↦ by dsimp [B]; split_ifs <;> norm_num
  have hB_le : ∀ t, B t ≤ 2.15 := fun t ↦ by dsimp [B]; split_ifs <;> norm_num
  have hB_init : ∀ x : ℝ, x ≤ k + 2 → (y x).re ≤ B x := by
    intro x hx
    dsimp [B]
    by_cases h1 : x ≤ (k : ℝ) - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
      by_cases h0 : x ≤ (k : ℝ) - 2
      · exact (hm2 x h0).trans (by norm_num)
      · exact (hm1 x (by linarith) h1).trans (by norm_num)
    · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim)]
      by_cases h2 : x ≤ k
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]; exact hk0 x (by linarith) h2
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
        by_cases h3 : x ≤ k + 1
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h h3).elim)]; exact hk1 x (by linarith) h3
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h3 h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]
          exact hk2 x (by linarith) hx
  have hB_prod : ∀ x : ℝ, ∏ i : Fin k, B (x - k + i) ≤ 1.05 * 1.66 * 2.15 := by
    intro x
    let S₁ := Finset.univ.filter fun i : Fin k ↦ (k : ℝ) - 1 < x - k + i ∧ x - k + i ≤ k
    let S₂ := Finset.univ.filter fun i : Fin k ↦ (k : ℝ) < x - k + i ∧ x - k + i ≤ k + 1
    let S₃ := Finset.univ.filter fun i : Fin k ↦ (k : ℝ) + 1 < x - k + i ∧ x - k + i ≤ k + 2
    have hcard_one : ∀ a : ℝ,
        (Finset.univ.filter fun i : Fin k ↦ a < x - k + i ∧ x - k + i ≤ a + 1).card ≤ 1 := by
      intro a
      rw [Finset.card_le_one]
      intro i hi j hj
      rw [Finset.mem_filter] at hi hj
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
      · exfalso; linarith [hi.2.1, hj.2.2, show (i : ℝ) + 1 ≤ j from by exact_mod_cast hij]
      · exact Fin.ext hij
      · exfalso; linarith [hj.2.1, hi.2.2, show (j : ℝ) + 1 ≤ i from by exact_mod_cast hij]
    have hc1 : S₁.card ≤ 1 := by simpa [S₁, sub_add_cancel] using hcard_one ((k : ℝ) - 1)
    have hc2 : S₂.card ≤ 1 := hcard_one (k : ℝ)
    have hc3 : S₃.card ≤ 1 := by simpa [S₃, add_assoc, one_add_one_eq_two] using hcard_one (k + 1)
    have hB_bd : ∀ i : Fin k, B (x - k + i) ≤
        (if i ∈ S₁ then 1.05 else 1) * (if i ∈ S₂ then 1.66 else 1) *
          (if i ∈ S₃ then 2.15 else 1) := by
      intro i
      rcases le_or_gt (x - k + i) ((k : ℝ) - 1) with h1 | h1
      · dsimp [B]; split_ifs <;> norm_num
      rcases le_or_gt (x - k + i) k with h2 | h2
      · have hi1 : i ∈ S₁ := by simp [S₁, h1, h2]
        dsimp [B]; simp only [hi1, ↓reduceIte]; split_ifs <;> norm_num
      rcases le_or_gt (x - k + i) ((k : ℝ) + 1) with h3 | h3
      · have hi2 : i ∈ S₂ := by simp [S₂, h2, h3]
        dsimp [B]; simp only [hi2, ↓reduceIte]; split_ifs <;> norm_num
      rcases le_or_gt (x - k + i) ((k : ℝ) + 2) with h4 | h4
      · have hi3 : i ∈ S₃ := by simp [S₃, h3, h4]
        dsimp [B]; simp only [hi3, ↓reduceIte]; split_ifs <;> norm_num
      · have hB1 : B (x - k + i) = 1 := by dsimp [B]; split_ifs <;> linarith
        rw [hB1]; split_ifs <;> norm_num
    calc
      ∏ i : Fin k, B (x - k + i)
        ≤ ∏ i : Fin k, (if i ∈ S₁ then (1.05 : ℝ) else 1) *
            (if i ∈ S₂ then (1.66 : ℝ) else 1) * (if i ∈ S₃ then (2.15 : ℝ) else 1) :=
          Finset.prod_le_prod₀ (fun i _ ↦ by linarith [hB_ge1 (x - k + i)]) (fun i _ ↦ hB_bd i)
      _ = (∏ i : Fin k, if i ∈ S₁ then (1.05 : ℝ) else 1) *
            (∏ i : Fin k, if i ∈ S₂ then (1.66 : ℝ) else 1) *
            (∏ i : Fin k, if i ∈ S₃ then (2.15 : ℝ) else 1) := by
          simp only [Finset.prod_mul_distrib]
      _ = (1.05 : ℝ) ^ S₁.card * (1.66 : ℝ) ^ S₂.card * (2.15 : ℝ) ^ S₃.card := by
          simp [Finset.prod_ite_mem]
      _ ≤ (1.05 : ℝ) ^ 1 * (1.66 : ℝ) ^ 1 * (2.15 : ℝ) ^ 1 := by
          have h1 : (1.05 : ℝ) ^ S₁.card ≤ (1.05 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hc1
          have h2 : (1.66 : ℝ) ^ S₂.card ≤ (1.66 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hc2
          have h3 : (2.15 : ℝ) ^ S₃.card ≤ (2.15 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hc3
          gcongr
      _ = 1.05 * 1.66 * 2.15 := by ring
  have hstep : ∀ n : ℕ, ∀ x : ℝ, x ≤ (k : ℝ) + 2 + n → (y x).re ≤ B x := by
    intro n
    induction n with
    | zero => intro x hx; exact hB_init x (by simpa using hx)
    | succ n ih =>
      intro x hxn
      by_cases hx_le : x ≤ (k : ℝ) + 2 + n
      · exact ih x hx_le
      · have hxk2 : (k : ℝ) + 2 < x := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have hprod : ∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re ≤
            ∏ i : Fin k, B (x - k + i) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ (hy_pos _).le) fun i _ ↦ ih _ ?_
          have hi_le : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
          push_cast at hxn; linarith
        have hlt4 : ∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re < 4 :=
          lt_of_le_of_lt (hprod.trans (hB_prod x)) (by norm_num)
        have hsq : (4 : ℝ) < (x - k) ^ 2 := by nlinarith
        have hfx_le1 : (y x).re ≤ 1 := by
          rw [hy_real_eq x]
          exact exp_le_one_of_nonpos (by linarith)
        exact hfx_le1.trans (hB_ge1 x)
  intro x
  let n : ℕ := Nat.ceil (max 0 (x - ((k : ℝ) + 2)))
  have hxn : x ≤ (k : ℝ) + 2 + n := by
    have hle : x - ((k : ℝ) + 2) ≤ (n : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
    linarith
  exact (hstep n x hxn).trans (hB_le x)

/-- Any left-bounded solution of the Gaussian-factor transfer equation is globally bounded above on
the real axis. -/
theorem example3_real_bounded {k : ℕ} {y : ℂ → ℂ}
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ) :
    ∃ C > 0, ∀ x : ℝ, 0 < (y x).re ∧ (y x).re ≤ C ∧ (y x).im = 0 := by
  have hpos := example3_real_pos hy_eq hy_bd
  have hreq' : ∀ x : ℝ,
      (y x).re = Real.exp ((∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re) - (x - k) ^ 2) := by
    intro x
    rw [example3_real_eq hy_eq (fun t ↦ (hpos t).1) x]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; push_cast; ring
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have hkr : k = 0 := by omega
    subst hkr
    refine ⟨Real.exp 1, Real.exp_pos 1, fun x ↦ ⟨(hpos x).2.1, ?_, (hpos x).1⟩⟩
    rw [hreq' x]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_zero, sub_zero]
    exact Real.exp_le_exp.mpr (by linarith [sq_nonneg x])
  · subst hk1
    have hleft := example3_real_left_tail_bound (le_refl 1) hy_eq hy_bd
      (fun x ↦ (hpos x).2.1) hreq'
    have hk1_req : ∀ x : ℝ,
        (y x).re = Real.exp ((y ((x - 1 : ℝ) : ℂ)).re - (x - 1) ^ 2) := fun x ↦ by
      have := hreq' x
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, Nat.cast_zero, add_zero,
        Nat.cast_one, Finset.prod_singleton] at this
      exact this
    refine ⟨4.75, by norm_num, fun x ↦ ⟨(hpos x).2.1, ?_, (hpos x).1⟩⟩
    exact example3_real_bounded_k1 hk1_req (fun t ht ↦ hleft t (by norm_num; linarith)) x
  · have hleft := example3_real_left_tail_bound (by omega) hy_eq hy_bd
      (fun x ↦ (hpos x).2.1) hreq'
    refine ⟨2.15, by norm_num, fun x ↦ ⟨(hpos x).2.1, ?_, (hpos x).1⟩⟩
    exact example3_real_bounded_k_ge_2 hk2 (fun x ↦ (hpos x).2.1) hreq' hleft x

/-! ### Gaussian upper bound, two-sided real and strip asymptotics, and positive-exponent decay -/

/-- Global Gaussian upper bound on `ℝ` for any left-bounded solution of the Gaussian-factor
transfer equation. -/
theorem example3_real_gaussian_bound {k : ℕ} {y : ℂ → ℂ}
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ) :
    ∃ C > 0, ∀ x : ℝ, ‖y x‖ ≤ Real.exp (C ^ k) * Real.exp (-((x - k) ^ 2)) := by
  obtain ⟨C, hC, hbd⟩ := example3_real_bounded hy_eq hy_bd
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hnorm : ‖y (x : ℂ)‖ = (y (x : ℂ)).re := by
    have heq : y (x : ℂ) = ((y (x : ℂ)).re : ℂ) := Complex.ext rfl (by simp [(hbd x).2.2])
    nth_rw 1 [heq]
    rw [Complex.norm_real, Real.norm_of_nonneg (hbd x).1.le]
  have hreq' :
      (y x).re = Real.exp ((∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re) - (x - k) ^ 2) := by
    rw [example3_real_eq hy_eq (fun t ↦ (hbd t).2.2) x]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; push_cast; ring
  rw [hnorm, hreq']
  have hprod : ∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re ≤ C ^ k := by
    calc
      ∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re ≤ ∏ _i : Fin k, C :=
        Finset.prod_le_prod₀ (fun i _ ↦ (hbd _).1.le) (fun i _ ↦ (hbd _).2.1)
      _ = C ^ k := by simp
  calc
    Real.exp ((∏ i : Fin k, (y ((x - k + (i : ℝ) : ℝ) : ℂ)).re) - (x - k) ^ 2)
      ≤ Real.exp (C ^ k + -((x - k) ^ 2)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (C ^ k) * Real.exp (-((x - k) ^ 2)) := Real.exp_add _ _

/-- Two-sided vanishing along the real axis for any left-bounded solution of the Gaussian-factor
transfer equation: `y x → 0` as `x → +∞` and as `x → -∞`. -/
theorem example3_real_tendsto_zero {k : ℕ} {y : ℂ → ℂ}
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ) :
    Tendsto (fun x : ℝ ↦ y x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ y x) atBot (𝓝 0) := by
  obtain ⟨C, _, hgauss⟩ := example3_real_gaussian_bound hy_eq hy_bd
  have hk_abs : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
  have htend_dir : ∀ (F : Filter ℝ), Tendsto (fun x : ℝ ↦ |x|) F atTop →
      Tendsto (fun x : ℝ ↦ y x) F (𝓝 0) := by
    intro F hF
    have hshift : Tendsto (fun x : ℝ ↦ |x - (k : ℝ)|) F atTop := by
      rw [Filter.tendsto_atTop] at hF ⊢
      intro b
      filter_upwards [hF (b + (k : ℝ))] with x hx
      have htri : |x| ≤ |x - (k : ℝ)| + (k : ℝ) := by
        calc
          |x| = |(x - (k : ℝ)) + (k : ℝ)| := by ring_nf
          _ ≤ |x - (k : ℝ)| + |(k : ℝ)| := abs_add_le _ _
          _ = |x - (k : ℝ)| + (k : ℝ) := by rw [hk_abs]
      linarith
    have hsq : Tendsto (fun x : ℝ ↦ (x - (k : ℝ)) ^ 2) F atTop := by
      have heq : (fun x : ℝ ↦ (x - (k : ℝ)) ^ 2) = fun x ↦ |x - (k : ℝ)| ^ 2 := by
        ext x; rw [sq_abs]
      rw [heq]
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hshift
    have hrhs : Tendsto (fun x : ℝ ↦ Real.exp (C ^ k) * Real.exp (-((x - k) ^ 2))) F (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).const_mul
        (Real.exp (C ^ k))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall hgauss)
  exact ⟨htend_dir atTop tendsto_abs_atTop_atTop, htend_dir atBot tendsto_abs_atBot_atTop⟩

/-- Two-sided real-axis asymptotic for any left-bounded solution of the Gaussian-factor transfer
equation with `1 ≤ k`: `y x → 0` and `y x / exp (-((x - k) ^ 2)) → 1` as `x → ±∞`. -/
theorem example3_twoSided_asymptotic {k : ℕ} (hk : 1 ≤ k) {y : ℂ → ℂ}
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ) :
    Tendsto (fun x : ℝ ↦ y x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ y x) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ y x / Complex.exp (-(((x : ℂ) - k) ^ 2))) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ ↦ y x / Complex.exp (-(((x : ℂ) - k) ^ 2))) atBot (𝓝 1) := by
  obtain ⟨htop, hbot⟩ := example3_real_tendsto_zero hy_eq hy_bd
  have hratio_eq : (fun x : ℝ ↦ y x / Complex.exp (-(((x : ℂ) - k) ^ 2))) =
      fun x : ℝ ↦ Complex.exp (∏ i : Fin k, y ((x - k + (i : ℝ) : ℝ) : ℂ)) := by
    ext x
    have hy_back : y (x : ℂ) =
        Complex.exp ((∏ i : Fin k, y ((x : ℂ) - k + i)) - ((x : ℂ) - k) ^ 2) := by
      simpa [sub_add_cancel] using hy_eq ((x : ℂ) - k)
    rw [hy_back, sub_eq_add_neg, Complex.exp_add,
      mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
    refine congrArg Complex.exp (Finset.prod_congr rfl fun i _ ↦ ?_)
    congr 1; push_cast; ring
  have hratio_dir : ∀ (F : Filter ℝ),
      (∀ a : ℝ, Tendsto (fun x : ℝ ↦ x + a) F F) →
      Tendsto (fun x : ℝ ↦ y x) F (𝓝 0) →
      Tendsto (fun x : ℝ ↦ y x / Complex.exp (-(((x : ℂ) - k) ^ 2))) F (𝓝 1) := by
    intro F hshift hF
    rw [hratio_eq]
    have hfac : ∀ i : Fin k,
        Tendsto (fun x : ℝ ↦ y ((x - k + (i : ℝ) : ℝ) : ℂ)) F (𝓝 0) := fun i ↦ by
      have heq : (fun x : ℝ ↦ y ((x - k + (i : ℝ) : ℝ) : ℂ)) =
          fun x : ℝ ↦ y ((x + ((i : ℝ) - k) : ℝ) : ℂ) := by ext x; ring_nf
      rw [heq]; exact hF.comp (hshift ((i : ℝ) - k))
    have hprod : Tendsto (fun x : ℝ ↦ ∏ i : Fin k, y ((x - k + (i : ℝ) : ℝ) : ℂ)) F
        (𝓝 (∏ _i : Fin k, (0 : ℂ))) := by
      have hfin : ∀ t : Finset (Fin k),
          Tendsto (fun x : ℝ ↦ ∏ i ∈ t, y ((x - k + (i : ℝ) : ℝ) : ℂ)) F
            (𝓝 (∏ _i ∈ t, (0 : ℂ))) := by
        intro t
        induction t using Finset.induction with
        | empty => simpa using tendsto_const_nhds
        | insert a s ha ih => simpa [Finset.prod_insert ha] using (hfac a).mul ih
      exact hfin Finset.univ
    have hprod_zero : (∏ _i : Fin k, (0 : ℂ)) = 0 := by
      simp [Finset.prod_const, zero_pow (by omega : k ≠ 0)]
    rw [hprod_zero] at hprod
    have hexp := (Complex.continuous_exp.continuousAt (x := (0 : ℂ))).tendsto.comp hprod
    simpa only [Function.comp_def, Complex.exp_zero] using hexp
  exact ⟨htop, hbot,
    hratio_dir atTop (fun a ↦ tendsto_atTop_add_const_right atTop a tendsto_id) htop,
    hratio_dir atBot (fun a ↦ tendsto_atBot_add_const_right atBot a tendsto_id) hbot⟩

/-- Two-sided horizontal-strip asymptotic for any left-bounded entire solution of the
Gaussian-factor transfer equation when `1 ≤ k`: there exists a strip half-width `η ∈ (0, 1]` such
that on `{s : ℂ | |s.im| < η}`, `y s → 0` and `y s / exp (-((s - k) ^ 2)) → 1` both as
`Re(s) → +∞` and as `Re(s) → -∞`. -/
theorem example3_strip_twoSided_asymptotic {k : ℕ} (hk : 1 ≤ k) {y : ℂ → ℂ}
    (hy_diff : Differentiable ℂ y)
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      Tendsto y (comap Complex.re atTop ⊓ 𝓟 {s : ℂ | |s.im| < η}) (𝓝 0) ∧
      Tendsto y (comap Complex.re atBot ⊓ 𝓟 {s : ℂ | |s.im| < η}) (𝓝 0) ∧
      Tendsto (fun s : ℂ ↦ y s / Complex.exp (-((s - k) ^ 2)))
        (comap Complex.re atTop ⊓ 𝓟 {s : ℂ | |s.im| < η}) (𝓝 1) ∧
      Tendsto (fun s : ℂ ↦ y s / Complex.exp (-((s - k) ^ 2)))
        (comap Complex.re atBot ⊓ 𝓟 {s : ℂ | |s.im| < η}) (𝓝 1) := by
  have htop_norm : Tendsto (fun x : ℝ ↦ ‖y x‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (example3_real_tendsto_zero hy_eq hy_bd).1
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (htop_norm.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / 2)))
  let X : ℝ := max (X₀ + k) ((k : ℝ) + 3)
  have hX_real : ∀ x : ℝ, X - k ≤ x → ‖y x‖ < 1 / 2 := fun x hx ↦
    hX₀ x (by linarith [le_max_left (X₀ + k) ((k : ℝ) + 3)])
  let rect : Set (ℝ × ℝ) := Set.Icc (X - k) X ×ˢ Set.Icc (-1 : ℝ) 1
  have hrect_comp : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  let g : ℝ × ℝ → ℂ := fun p ↦ y ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
  have hg_cont : Continuous g := hy_diff.continuous.comp
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (hrect_comp.uniformContinuousOn_of_continuous hg_cont.continuousOn) (1 / 2) (by positivity)
  let η : ℝ := min (1 / 2) δ₀
  have hη_pos : 0 < η := lt_min (by positivity) hδ₀
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hinit : ∀ s : ℂ, |s.im| < η → X - k ≤ s.re → s.re ≤ X → ‖y s‖ ≤ 1 := by
    intro s hsim hs1 hs2
    have hsim1 : -1 ≤ s.im ∧ s.im ≤ 1 := by
      have hlt := abs_lt.mp (hsim.trans_le (min_le_left _ _))
      exact ⟨by linarith, by linarith⟩
    have hp1 : (s.re, s.im) ∈ rect := ⟨⟨hs1, hs2⟩, hsim1⟩
    have hp0 : (s.re, (0 : ℝ)) ∈ rect := ⟨⟨hs1, hs2⟩, by norm_num⟩
    have hdist : dist (s.re, s.im) (s.re, (0 : ℝ)) < δ₀ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg _)]
      exact hsim.trans_le (min_le_right _ _)
    have hdiff_lt : ‖y s - y (s.re : ℂ)‖ < 1 / 2 := by
      have hu := hunif (s.re, s.im) hp1 (s.re, 0) hp0 hdist
      rw [dist_eq_norm] at hu
      simpa [g, Complex.re_add_im] using hu
    have hre_lt : ‖y (s.re : ℂ)‖ < 1 / 2 := hX_real s.re hs1
    have htri : ‖y s‖ ≤ ‖y s - y (s.re : ℂ)‖ + ‖y (s.re : ℂ)‖ := by
      simpa using norm_add_le (y s - y (s.re : ℂ)) (y (s.re : ℂ))
    linarith
  have hy_back : ∀ s : ℂ, y s = Complex.exp ((∏ i : Fin k, y (s - k + i)) - (s - k) ^ 2) :=
    fun s ↦ by simpa [sub_add_cancel] using hy_eq (s - (k : ℂ))
  have hstep : ∀ n : ℕ, ∀ s : ℂ, |s.im| < η → X - k ≤ s.re → s.re ≤ X + n → ‖y s‖ ≤ 1 := by
    intro n
    induction n with
    | zero => intro s hsim hs1 hs2; exact hinit s hsim hs1 (by simpa using hs2)
    | succ n ih =>
      intro s hsim hs1 hs2
      by_cases hprev : s.re ≤ X + n
      · exact ih s hsim hs1 hprev
      · have hprod_le : (∏ i : Fin k, y (s - k + i)).re ≤ 1 := by
          calc
            (∏ i : Fin k, y (s - k + i)).re ≤ ‖∏ i : Fin k, y (s - k + i)‖ :=
              (le_abs_self _).trans (Complex.abs_re_le_norm _)
            _ = ∏ i : Fin k, ‖y (s - k + i)‖ := norm_prod _ _
            _ ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
          have hi_lt : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast i.isLt
          refine ih (s - k + i) (by simpa using hsim) ?_ ?_
          · simp only [add_re, sub_re, natCast_re]
            linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) i]
          · simp only [add_re, sub_re, natCast_re]
            push_cast at hs2; linarith
        have hX_ge : (k : ℝ) + 3 ≤ X := le_max_right _ _
        have hsre_gt : X < s.re := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hsq_re : ((s - (k : ℂ)) ^ 2).re = (s.re - k) ^ 2 - s.im ^ 2 := by
          simp [sq, sub_re, sub_im]
        have him_sq : s.im ^ 2 ≤ 1 := by
          have h1 : |s.im| ≤ 1 := (hsim.trans_le hη_le1).le
          nlinarith [sq_abs s.im, abs_nonneg s.im]
        have hre_sq : (9 : ℝ) ≤ (s.re - k) ^ 2 := by nlinarith
        rw [hy_back s, Complex.norm_exp, sub_re, hsq_re]
        exact exp_le_one_of_nonpos (by linarith)
  have hbd_right : ∀ s : ℂ, |s.im| < η → X - k ≤ s.re → ‖y s‖ ≤ 1 := by
    intro s hsim hs1
    let n : ℕ := Nat.ceil (max 0 (s.re - X))
    have hsn : s.re ≤ X + n := by
      have hle : s.re - X ≤ (n : ℝ) := (le_max_right 0 _).trans (Nat.le_ceil _)
      linarith
    exact hstep n s hsim hs1 hsn
  have hgauss_right : ∀ s : ℂ, |s.im| < η → X ≤ s.re →
      ‖y s‖ ≤ Real.exp (1 + η ^ 2) * Real.exp (-((s.re - k) ^ 2)) := by
    intro s hsim hsX
    have hprod_le : (∏ i : Fin k, y (s - k + i)).re ≤ 1 := by
      calc
        (∏ i : Fin k, y (s - k + i)).re ≤ ‖∏ i : Fin k, y (s - k + i)‖ :=
          (le_abs_self _).trans (Complex.abs_re_le_norm _)
        _ = ∏ i : Fin k, ‖y (s - k + i)‖ := norm_prod _ _
        _ ≤ 1 := Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦
          hbd_right (s - k + i) (by simpa using hsim) (by
            simp only [add_re, sub_re, natCast_re]
            linarith [Nat.cast_nonneg (α := ℝ) i])
    have him_sq : s.im ^ 2 ≤ η ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsim.le 2
    have hsq_re : ((s - (k : ℂ)) ^ 2).re = (s.re - k) ^ 2 - s.im ^ 2 := by
      simp [sq, sub_re, sub_im]
    rw [hy_back s, Complex.norm_exp, sub_re, hsq_re, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  let F_top : Filter ℂ := comap Complex.re atTop ⊓ 𝓟 {s : ℂ | |s.im| < η}
  have hy_top : Tendsto y F_top (𝓝 0) := by
    have hre_top : Tendsto (fun s : ℂ ↦ s.re - (k : ℝ)) F_top atTop := by
      have hsub : (fun s : ℂ ↦ s.re - (k : ℝ)) = fun s : ℂ ↦ s.re + (-(k : ℝ)) := by ext s; ring
      rw [hsub]
      exact tendsto_atTop_add_const_right F_top (-(k : ℝ)) (tendsto_comap.mono_left inf_le_left)
    have hsq_top : Tendsto (fun s : ℂ ↦ (s.re - (k : ℝ)) ^ 2) F_top atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hre_top
    have hrhs_tend : Tendsto
        (fun s : ℂ ↦ Real.exp (1 + η ^ 2) * Real.exp (-((s.re - k) ^ 2))) F_top (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq_top)).const_mul
        (Real.exp (1 + η ^ 2))
    have hnorm_ev : ∀ᶠ s in F_top,
        ‖y s‖ ≤ Real.exp (1 + η ^ 2) * Real.exp (-((s.re - k) ^ 2)) := by
      have hre_ev : ∀ᶠ s in F_top, X ≤ s.re :=
        (tendsto_comap.mono_left inf_le_left).eventually (eventually_ge_atTop X)
      have him_ev : ∀ᶠ s in F_top, |s.im| < η :=
        Filter.mem_inf_of_right (mem_principal_self _)
      filter_upwards [him_ev, hre_ev] with s hsim hsre using hgauss_right s hsim hsre
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_ev
  have hratio_top : Tendsto (fun s : ℂ ↦ y s / Complex.exp (-((s - k) ^ 2))) F_top (𝓝 1) := by
    have heq_ratio : (fun s : ℂ ↦ y s / Complex.exp (-((s - k) ^ 2))) =
        fun s : ℂ ↦ Complex.exp (∏ i : Fin k, y (s - k + i)) := by
      ext s
      rw [hy_back s, sub_eq_add_neg, Complex.exp_add,
        mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
    rw [heq_ratio]
    have hshift_tend : ∀ i : Fin k, Tendsto (fun s : ℂ ↦ y (s - k + i)) F_top (𝓝 0) := by
      intro i
      refine hy_top.comp (tendsto_inf.mpr ⟨?_, ?_⟩)
      · rw [tendsto_comap_iff]
        have hshift_re : (Complex.re ∘ fun s : ℂ ↦ s - (k : ℂ) + (i : ℂ)) =
            fun s : ℂ ↦ s.re + ((i : ℝ) - (k : ℝ)) := by
          ext s; simp only [Function.comp_apply, add_re, sub_re, natCast_re]; ring
        rw [hshift_re]
        exact tendsto_atTop_add_const_right F_top ((i : ℝ) - (k : ℝ))
          (tendsto_comap.mono_left inf_le_left)
      · refine tendsto_principal.mpr ?_
        filter_upwards [Filter.mem_inf_of_right (mem_principal_self {s : ℂ | |s.im| < η})]
          with s hs
        simpa using hs
    have hprod_tend :
        Tendsto (fun s : ℂ ↦ ∏ i : Fin k, y (s - k + i)) F_top (𝓝 (∏ _i : Fin k, (0 : ℂ))) := by
      have hfin : ∀ t : Finset (Fin k),
          Tendsto (fun s : ℂ ↦ ∏ i ∈ t, y (s - k + i)) F_top (𝓝 (∏ _i ∈ t, (0 : ℂ))) := by
        intro t
        induction t using Finset.induction with
        | empty => simpa using tendsto_const_nhds
        | insert a s ha ih => simpa [Finset.prod_insert ha] using (hshift_tend a).mul ih
      exact hfin Finset.univ
    have hprod_zero : (∏ _i : Fin k, (0 : ℂ)) = 0 := by
      simp [Finset.prod_const, zero_pow (by omega : k ≠ 0)]
    rw [hprod_zero] at hprod_tend
    simpa only [Function.comp_def, Complex.exp_zero] using
      (Complex.continuous_exp.continuousAt (x := (0 : ℂ))).tendsto.comp hprod_tend
  have hset_eq : {s : ℂ | |s.im| < η} = {s : ℂ | -η < s.im ∧ s.im < η} := by
    ext s; simp [abs_lt]
  have hy_bd_η : ∀ s : ℂ, -η < s.im → s.im < η → s.re < -J → ‖y s‖ ≤ δ :=
    fun s hs1 hs2 hsre ↦ hy_bd s (by linarith) (by linarith) hsre
  have hleft_η := example3_left_asymptotic hk hy_eq hy_bd_η
  rw [← hset_eq] at hleft_η
  exact ⟨η, hη_pos, hη_le1, hy_top, hleft_η.2.2.1, hratio_top, hleft_η.2.2.2⟩

/-- For any left-bounded solution of the Gaussian-factor transfer equation, the positive-exponent
ratio `y x / exp ((x - k) ^ 2)` tends to `0` at both `+∞` and `-∞` along the real axis, and hence
cannot tend to `1`. -/
theorem example3_not_pos_exp_asymptotic {k : ℕ} {y : ℂ → ℂ}
    (hy_eq : ∀ s : ℂ, y (s + k) = Complex.exp ((∏ i : Fin k, y (s + i)) - s ^ 2))
    {δ J : ℝ} (hy_bd : ∀ s : ℂ, -1 < s.im → s.im < 1 → s.re < -J → ‖y s‖ ≤ δ) :
    Tendsto (fun x : ℝ ↦ y x / Complex.exp (((x : ℂ) - k) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ y x / Complex.exp (((x : ℂ) - k) ^ 2)) atBot (𝓝 0) ∧
    ¬ Tendsto (fun x : ℝ ↦ y x / Complex.exp (((x : ℂ) - k) ^ 2)) atTop (𝓝 1) ∧
    ¬ Tendsto (fun x : ℝ ↦ y x / Complex.exp (((x : ℂ) - k) ^ 2)) atBot (𝓝 1) := by
  obtain ⟨htop, hbot⟩ := example3_real_tendsto_zero hy_eq hy_bd
  have hle_norm : ∀ x : ℝ, ‖y x / Complex.exp (((x : ℂ) - k) ^ 2)‖ ≤ ‖y x‖ := by
    intro x
    rw [norm_div, Complex.norm_exp]
    have hre : (((x : ℂ) - k) ^ 2).re = (x - k) ^ 2 := by
      have : ((x : ℂ) - k) ^ 2 = (((x - k) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [hre]
    exact div_le_self (norm_nonneg _) (Real.one_le_exp (sq_nonneg _))
  have ht0 : ∀ (F : Filter ℝ), Tendsto (fun x : ℝ ↦ y x) F (𝓝 0) →
      Tendsto (fun x : ℝ ↦ y x / Complex.exp (((x : ℂ) - k) ^ 2)) F (𝓝 0) := fun F hF ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_zero_iff_norm_tendsto_zero.mp hF)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall hle_norm)
  have ht_top := ht0 atTop htop
  have ht_bot := ht0 atBot hbot
  exact ⟨ht_top, ht_bot, fun h1 ↦ zero_ne_one (tendsto_nhds_unique ht_top h1),
    fun h1 ↦ zero_ne_one (tendsto_nhds_unique ht_bot h1)⟩

end Papers.arxiv_2103_09292
