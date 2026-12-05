module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dagnachew Jenber, Mollalign Haile, "Type of
   Leibniz Rule on Riemann-Liouville Variable-Order Fractional Integral and Derivative
   Operator", arXiv:2101.07644 (v1), https://arxiv.org/abs/2101.07644. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.VariableOrder

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Preliminaries, Standing-Hypothesis Non-Vacuity, and Benchmark Evaluations

Formalizes the preliminary definitions of Jenber and Haile (`arXiv:2101.07644v1`), verifies joint
inhabitation of the paper's standing integral and derivative hypotheses on genuinely non-constant
smooth variable orders and smooth functions, and records exact constant-order evaluations at
$\alpha = 1$ and $\alpha = 1/2$ used to refute the erroneous Leibniz-type rules.

## Main declarations

- `Papers.arxiv_2101_07644.gamma_eq_integral_of_re_pos`,
  `Papers.arxiv_2101_07644.gamma_differentiableOn_re_pos`: integral representation and
  holomorphicity of $\Gamma(z)$ on $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$.
- `Papers.arxiv_2101_07644.standingHyps_integral_nonvacuous`,
  `Papers.arxiv_2101_07644.standingHyps_deriv_nonvacuous`: non-vacuity witnesses for the
  standing variable-order integral and derivative assumptions with non-constant $\alpha, \beta$.
- `Papers.arxiv_2101_07644.rlOne_const_one`, `Papers.arxiv_2101_07644.rlOne_id`,
  `Papers.arxiv_2101_07644.rlOne_sq`, `Papers.arxiv_2101_07644.rlOne_cube`,
  `Papers.arxiv_2101_07644.rlOne_sq_add_id`, `Papers.arxiv_2101_07644.rlOne_comp_sq_add_id`,
  `Papers.arxiv_2101_07644.rlHalf_const_one_eq`, `Papers.arxiv_2101_07644.rlHalf_id_eq`,
  `Papers.arxiv_2101_07644.rlHalf_sq_eq`,
  `Papers.arxiv_2101_07644.rlHalfDeriv_const_one_at_one`,
  `Papers.arxiv_2101_07644.rlHalfDeriv_id_at_one`,
  `Papers.arxiv_2101_07644.rlHalfDeriv_sq_at_one`: exact evaluations at $\alpha = 1$ and
  $\alpha = 1/2$.

## Source correspondence

* `main.tex` (`arXiv:2101.07644v1`):
  - Definition 1 (Gamma function, `main.tex:233-238`):
    `Papers.arxiv_2101_07644.gamma_eq_integral_of_re_pos`,
    `Papers.arxiv_2101_07644.gamma_differentiableOn_re_pos`.
  - Definition 2 (Eq. (1), `main.tex:241-246`): `MeasureTheory.variableOrderRLIntegral`
    (`PaperLib.Analysis.FractionalCalculus.VariableOrder`).
  - Definition 3 (Eq. (2), `main.tex:248-253`): `MeasureTheory.variableOrderRLDeriv`
    (`PaperLib.Analysis.FractionalCalculus.VariableOrder`).

## Formalization notes

None in Section 2. See `README.md#formalization-notes` for discrepancies in Section 3.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2101_07644

/-! ### 1. Gamma Function Preliminaries -/

/-- Integral representation of the complex Gamma function on the open right half-plane
$\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem gamma_eq_integral_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.Gamma z =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (z - 1) * Complex.exp (-(t : ℂ)) := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

/-- Holomorphicity of `Complex.Gamma` on $\{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}$. -/
theorem gamma_differentiableOn_re_pos :
    DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
  intro z hz
  refine (Complex.differentiableAt_Gamma z fun m hm ↦ ?_).differentiableWithinAt
  have hre : z.re = (-(m : ℂ)).re := congrArg Complex.re hm
  rw [Complex.neg_re, Complex.natCast_re] at hre
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith [mem_ofPred_eq.mp hz]

/-! ### 2. Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Joint non-vacuity of the standing variable-order integral assumptions: there exist intervals
$a < b$, $c < d$, interior points $t \in (a, b)$, $s \in (c, d)$, genuinely non-constant smooth
positive orders $\alpha, \beta : \mathbb{R} \to \mathbb{R} \to (0, \infty)$, and smooth
functions $f, g$ with $f$ strictly increasing on $[a, b]$, $f(a) = c < f(t)$, and strictly
positive unit integrals. -/
theorem standingHyps_integral_nonvacuous :
    ∃ (a b c d : ℝ) (_ : a < b) (_ : c < d)
      (α β : ℝ → ℝ → ℝ)
      (_ : ∀ x y, 0 < α x y) (_ : ∀ x y, 0 < β x y)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (_ : ContDiff ℝ ⊤ (Function.uncurry β))
      (_ : α 0 0 ≠ α 0 1) (_ : β 0 0 ≠ β 0 1)
      (t s : ℝ) (_ : t ∈ Ioo a b) (_ : s ∈ Ioo c d)
      (f g : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ g)
      (_ : StrictMonoOn f (Icc a b)) (_ : f a = c) (_ : c < f t),
      0 < variableOrderRLIntegral α a (fun _ ↦ (1 : ℝ)) t ∧
      0 < variableOrderRLIntegral β c (fun _ ↦ (1 : ℝ)) s := by
  let α : ℝ → ℝ → ℝ := fun x y ↦ 1 + (x - y) ^ 2
  let β : ℝ → ℝ → ℝ := fun x y ↦ 1 + x ^ 2 + y ^ 2
  let f : ℝ → ℝ := fun x ↦ x ^ 2 + x
  let g : ℝ → ℝ := fun x ↦ x + 1
  have hα_pos : ∀ x y, 0 < α x y := fun x y ↦ by positivity
  have hβ_pos : ∀ x y, 0 < β x y := fun x y ↦ by positivity
  have hα_sm : ContDiff ℝ ⊤ (Function.uncurry α) := by
    change ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ 1 + (p.1 - p.2) ^ 2
    fun_prop
  have hβ_sm : ContDiff ℝ ⊤ (Function.uncurry β) := by
    change ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ 1 + p.1 ^ 2 + p.2 ^ 2
    fun_prop
  have hf_sm : ContDiff ℝ ⊤ f := by dsimp [f]; fun_prop
  have hg_sm : ContDiff ℝ ⊤ g := by dsimp [g]; fun_prop
  have hf_mono : StrictMonoOn f (Icc (0 : ℝ) 2) := by
    intro x hx y hy hxy
    dsimp [f]
    nlinarith [hx.1, hy.1]
  have hα_cont : ContinuousOn (fun y ↦ α 1 y) (Icc (0 : ℝ) 2) :=
    (hα_sm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hβ_cont : ContinuousOn (fun y ↦ β 1 y) (Icc (0 : ℝ) 2) :=
    (hβ_sm.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 2 := fun x hx ↦ ⟨hx.1, hx.2.trans (by norm_num)⟩
  refine ⟨0, 2, 0, 2, by norm_num, by norm_num, α, β, hα_pos, hβ_pos, hα_sm, hβ_sm,
    by norm_num [α], by norm_num [β], 1, 1, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, f, g, hf_sm, hg_sm, hf_mono, by norm_num [f],
    by norm_num [f], ?_, ?_⟩
  · exact variableOrderRLIntegral_pos_of_pos (by norm_num) (hα_cont.mono hsub)
      (fun y _ ↦ hα_pos 1 y) continuousOn_const fun _ _ ↦ zero_lt_one
  · exact variableOrderRLIntegral_pos_of_pos (by norm_num) (hβ_cont.mono hsub)
      (fun y _ ↦ hβ_pos 1 y) continuousOn_const fun _ _ ↦ zero_lt_one

/-- Joint non-vacuity of the standing variable-order derivative assumptions: there exist $a < b$,
an interior point $t \in (a, b)$, a genuinely non-constant smooth order
$\alpha : \mathbb{R} \to \mathbb{R} \to (0, 1)$, and smooth functions $f, g$ with strictly
positive complementary integral ${}_a^{RL} I_t^{1 - \alpha}(1)$. -/
theorem standingHyps_deriv_nonvacuous :
    ∃ (a b : ℝ) (_ : a < b) (α : ℝ → ℝ → ℝ)
      (_ : ∀ x y, α x y ∈ Ioo 0 1)
      (_ : ContDiff ℝ ⊤ (Function.uncurry α))
      (_ : α 0 0 ≠ α 0 1)
      (t : ℝ) (_ : t ∈ Ioo a b)
      (f g : ℝ → ℝ) (_ : ContDiff ℝ ⊤ f) (_ : ContDiff ℝ ⊤ g),
      0 < variableOrderRLIntegral (fun u s ↦ 1 - α u s) a (fun _ ↦ (1 : ℝ)) t := by
  let α : ℝ → ℝ → ℝ := fun x y ↦ 1 / 2 + 1 / (4 + x ^ 2 + y ^ 2)
  have hα_mem : ∀ x y, α x y ∈ Ioo 0 1 := fun x y ↦ by
    have h4 : (4 : ℝ) ≤ 4 + x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
    refine ⟨by positivity, ?_⟩
    have hle : 1 / (4 + x ^ 2 + y ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    dsimp [α]
    linarith
  have hα_sm : ContDiff ℝ ⊤ (Function.uncurry α) := by
    change ContDiff ℝ ⊤ fun p : ℝ × ℝ ↦ 1 / 2 + 1 / (4 + p.1 ^ 2 + p.2 ^ 2)
    refine ContDiff.add contDiff_const (ContDiff.div contDiff_const ?_ fun p ↦ ?_)
    · fun_prop
    · nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have h1α_cont : ContinuousOn (fun y ↦ 1 - α 1 y) (Icc (0 : ℝ) 1) :=
    continuous_const.sub (hα_sm.continuous.comp (continuous_const.prodMk continuous_id))
      |>.continuousOn
  refine ⟨0, 2, by norm_num, α, hα_mem, hα_sm, by norm_num [α], 1, ⟨by norm_num, by norm_num⟩,
    id, fun x ↦ x ^ 2, contDiff_id, by fun_prop, ?_⟩
  exact variableOrderRLIntegral_pos_of_pos (by norm_num) h1α_cont
    (fun y _ ↦ sub_pos.mpr (hα_mem 1 y).2) continuousOn_const fun _ _ ↦ zero_lt_one

/-! ### 3. Order-1 and Order-1/2 Benchmark Evaluations -/

private lemma integral_Ioo_eq_interval (a t : ℝ) (hat : a ≤ t) (f : ℝ → ℝ) :
    ∫ s in Ioo a t, f s = ∫ s in a..t, f s := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hat]

/-- At constant order $1$ and $a = 0$, the variable-order integral of $1$ at $t = 1$ is $1$. -/
theorem rlOne_const_one :
    variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun _ ↦ (1 : ℝ)) 1 = 1 := by
  rw [variableOrderRLIntegral_one, integral_Ioo_eq_interval 0 1 zero_le_one]
  norm_num

/-- At constant order $1$ and $a = 0$, the variable-order integral of $1$ at $t = 2$ is $2$. -/
theorem rlOne_const_one_at_two :
    variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun _ ↦ (1 : ℝ)) 2 = 2 := by
  rw [variableOrderRLIntegral_one, integral_Ioo_eq_interval 0 2 (by norm_num)]
  norm_num

/-- At constant order $1$ and $a = 0$, the variable-order integral of $\mathrm{id}$ at $t = 1$
is $1/2$. -/
theorem rlOne_id :
    variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 id 1 = 1 / 2 := by
  rw [variableOrderRLIntegral_one, integral_Ioo_eq_interval 0 1 zero_le_one]
  norm_num

/-- At constant order $1$ and $a = 0$, the variable-order integral of $\mathrm{id}$ at $t = 2$
is $2$. -/
theorem rlOne_id_at_two :
    variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 id 2 = 2 := by
  rw [variableOrderRLIntegral_one, integral_Ioo_eq_interval 0 2 (by norm_num)]
  norm_num

/-- At constant order $1$ and $a = 0$, the variable-order integral of $x \mapsto x^2$ at
$t = 1$ is $1/3$. -/
theorem rlOne_sq :
    variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun x ↦ x ^ 2) 1 = 1 / 3 := by
  rw [variableOrderRLIntegral_one, integral_Ioo_eq_interval 0 1 zero_le_one]
  norm_num

/-- At constant order $1$ and $a = 0$, the variable-order integral of $x \mapsto x^3$ at
$t = 1$ is $1/4$. -/
theorem rlOne_cube :
    variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun x ↦ x ^ 3) 1 = 1 / 4 := by
  rw [variableOrderRLIntegral_one, integral_Ioo_eq_interval 0 1 zero_le_one]
  norm_num

/-- At constant order $1$ and $a = 0$, the variable-order integral of $x \mapsto x + 1$ at
$t = 1$ is $3/2$. -/
theorem rlOne_add_one :
    variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun x ↦ x + 1) 1 = 3 / 2 := by
  rw [variableOrderRLIntegral_one, integral_Ioo_eq_interval 0 1 zero_le_one,
    intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id intervalIntegrable_const]
  norm_num

/-- At constant order $1$ and $a = 0$, the variable-order integral of $x \mapsto x(x + 1)$ at
$t = 1$ is $5/6$. -/
theorem rlOne_mul_add_one :
    variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun x ↦ x * (x + 1)) 1 = 5 / 6 := by
  rw [variableOrderRLIntegral_one, integral_Ioo_eq_interval 0 1 zero_le_one]
  have heq : (fun x : ℝ ↦ x * (x + 1)) = fun x ↦ x ^ 2 + x := by ext x; ring
  rw [heq, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  norm_num

/-- At constant order $1$ and $a = 0$, the variable-order integral of $x \mapsto x^2 + x$ at
$t = 1$ is $5/6$. -/
theorem rlOne_sq_add_id :
    variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun x ↦ x ^ 2 + x) 1 = 5 / 6 := by
  simpa [sq, add_mul, mul_add] using rlOne_mul_add_one

/-- At constant order $1$ and $a = 0$, the variable-order integral of $x \mapsto x^2 + x$ at
$t = 2$ is $14/3$. -/
theorem rlOne_sq_add_id_at_two :
    variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0 (fun x ↦ x ^ 2 + x) 2 = 14 / 3 := by
  rw [variableOrderRLIntegral_one, integral_Ioo_eq_interval 0 2 (by norm_num),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 2)
      (Continuous.intervalIntegrable (by fun_prop) 0 2)]
  norm_num

/-- At constant order $1$ and $a = 0$, the variable-order integral of
$x \mapsto (x^2 + x)^2 + (x^2 + x)$ at $t = 1$ is $28/15$. -/
theorem rlOne_comp_sq_add_id :
    variableOrderRLIntegral (fun _ _ ↦ (1 : ℝ)) 0
      (fun x ↦ (x ^ 2 + x) ^ 2 + (x ^ 2 + x)) 1 = 28 / 15 := by
  rw [variableOrderRLIntegral_one, integral_Ioo_eq_interval 0 1 zero_le_one]
  have heq : (fun x : ℝ ↦ (x ^ 2 + x) ^ 2 + (x ^ 2 + x)) =
      fun x ↦ x ^ 4 + (2 * x ^ 3 + (2 * x ^ 2 + x)) := by ext x; ring
  rw [heq, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  norm_num

/-- At constant order $1/2$ and $a = 0$, for every $t > 0$,
${}_0^{RL} I_t^{1/2}(1) = \frac{2}{\Gamma(1/2)} t^{1/2}$. -/
theorem rlHalf_const_one_eq {t : ℝ} (ht : 0 < t) :
    variableOrderRLIntegral (fun _ _ ↦ (1 / 2 : ℝ)) 0 (fun _ ↦ (1 : ℝ)) t =
      (2 / Real.Gamma (1 / 2)) * t ^ (1 / 2 : ℝ) := by
  rw [variableOrderRLIntegral_const_order,
    riemannLiouvilleIntegral_const (by norm_num : (0 : ℝ) < 1 / 2) ht.le (1 : ℝ),
    smul_eq_mul, mul_one, sub_zero, show (1 / 2 : ℝ) + 1 = 1 / 2 + 1 by rfl,
    Real.Gamma_add_one (by norm_num)]
  field_simp

/-- At constant order $1/2$ and $a = 0$, for every $t > 0$,
${}_0^{RL} I_t^{1/2}(\mathrm{id})(t) = \frac{4}{3\Gamma(1/2)} t^{3/2}$. -/
theorem rlHalf_id_eq {t : ℝ} (ht : 0 < t) :
    variableOrderRLIntegral (fun _ _ ↦ (1 / 2 : ℝ)) 0 id t =
      (4 / (3 * Real.Gamma (1 / 2))) * t ^ (3 / 2 : ℝ) := by
  rw [variableOrderRLIntegral_const_order]
  have hcongr : riemannLiouvilleIntegral (1 / 2) 0 id t =
      riemannLiouvilleIntegral (1 / 2) 0 (fun x ↦ (x - 0) ^ (1 : ℝ)) t := by
    refine riemannLiouvilleIntegral_congr fun x _ ↦ ?_
    simp
  rw [hcongr, riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) ht, sub_zero,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_ofNat_eq_factorial 1, Nat.factorial_one,
    Nat.cast_one, show (1 / 2 : ℝ) + 1 + 1 = 3 / 2 + 1 by ring,
    Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by ring,
    Real.Gamma_add_one (by norm_num), show (1 / 2 : ℝ) + (1 : ℝ) = 3 / 2 by ring]
  have hG : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hG]
  ring

/-- At constant order $1/2$ and $a = 0$, for every $t > 0$,
${}_0^{RL} I_t^{1/2}(x \mapsto x^2)(t) = \frac{16}{15\Gamma(1/2)} t^{5/2}$. -/
theorem rlHalf_sq_eq {t : ℝ} (ht : 0 < t) :
    variableOrderRLIntegral (fun _ _ ↦ (1 / 2 : ℝ)) 0 (fun x ↦ x ^ 2) t =
      (16 / (15 * Real.Gamma (1 / 2))) * t ^ (5 / 2 : ℝ) := by
  rw [variableOrderRLIntegral_const_order]
  have hcongr : riemannLiouvilleIntegral (1 / 2) 0 (fun x ↦ x ^ 2) t =
      riemannLiouvilleIntegral (1 / 2) 0 (fun x ↦ (x - 0) ^ (2 : ℝ)) t := by
    refine riemannLiouvilleIntegral_congr fun x _ ↦ ?_
    simp
  have hnum : Real.Gamma ((2 : ℝ) + 1) = 2 := by
    rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hden : Real.Gamma ((1 / 2 : ℝ) + 2 + 1) = (15 / 8 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (1 / 2 : ℝ) + 2 + 1 = 5 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      show (5 / 2 : ℝ) = 3 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num)]
    ring
  rw [hcongr, riemannLiouvilleIntegral_sub_rpow (by norm_num) (by norm_num) ht, sub_zero,
    hnum, hden, show (1 / 2 : ℝ) + (2 : ℝ) = 5 / 2 by ring]
  have hG : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hG]
  ring

private lemma hasDerivAt_const_mul_rpow_one (c p : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * t ^ p) (c * p) 1 := by
  have hr : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * (1 : ℝ) ^ (p - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  simpa using hr.const_mul c

/-- At constant order $1/2$ and $a = 0$, ${}_0^{RL} D_1^{1/2}(1) = \frac{1}{\Gamma(1/2)}$. -/
theorem rlHalfDeriv_const_one_at_one :
    variableOrderRLDeriv (fun _ _ ↦ (1 / 2 : ℝ)) 0 (fun _ ↦ (1 : ℝ)) 1 =
      1 / Real.Gamma (1 / 2) := by
  rw [variableOrderRLDeriv_def]
  have hev : variableOrderRLIntegral (fun u s ↦ 1 - (1 / 2 : ℝ)) 0 (fun _ ↦ (1 : ℝ)) =ᶠ[𝓝 1]
      fun t : ℝ ↦ (2 / Real.Gamma (1 / 2)) * t ^ (1 / 2 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [show (fun u s : ℝ ↦ 1 - (1 / 2 : ℝ)) = fun _ _ ↦ (1 / 2 : ℝ) by ext; norm_num]
    exact rlHalf_const_one_eq (mem_Ioi.mp ht)
  have hd := (hasDerivAt_const_mul_rpow_one (2 / Real.Gamma (1 / 2)) (1 / 2)).congr_of_eventuallyEq
    hev
  rw [hd.deriv]
  ring

/-- At constant order $1/2$ and $a = 0$,
${}_0^{RL} D_1^{1/2}(\mathrm{id}) = \frac{2}{\Gamma(1/2)}$. -/
theorem rlHalfDeriv_id_at_one :
    variableOrderRLDeriv (fun _ _ ↦ (1 / 2 : ℝ)) 0 id 1 = 2 / Real.Gamma (1 / 2) := by
  rw [variableOrderRLDeriv_def]
  have hev : variableOrderRLIntegral (fun u s ↦ 1 - (1 / 2 : ℝ)) 0 id =ᶠ[𝓝 1]
      fun t : ℝ ↦ (4 / (3 * Real.Gamma (1 / 2))) * t ^ (3 / 2 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [show (fun u s : ℝ ↦ 1 - (1 / 2 : ℝ)) = fun _ _ ↦ (1 / 2 : ℝ) by ext; norm_num]
    exact rlHalf_id_eq (mem_Ioi.mp ht)
  have hd := (hasDerivAt_const_mul_rpow_one (4 / (3 * Real.Gamma (1 / 2)))
    (3 / 2)).congr_of_eventuallyEq hev
  rw [hd.deriv]
  ring

/-- At constant order $1/2$ and $a = 0$,
${}_0^{RL} D_1^{1/2}(x \mapsto x^2) = \frac{8}{3\Gamma(1/2)}$. -/
theorem rlHalfDeriv_sq_at_one :
    variableOrderRLDeriv (fun _ _ ↦ (1 / 2 : ℝ)) 0 (fun x ↦ x ^ 2) 1 =
      8 / (3 * Real.Gamma (1 / 2)) := by
  rw [variableOrderRLDeriv_def]
  have hev : variableOrderRLIntegral (fun u s ↦ 1 - (1 / 2 : ℝ)) 0 (fun x ↦ x ^ 2) =ᶠ[𝓝 1]
      fun t : ℝ ↦ (16 / (15 * Real.Gamma (1 / 2))) * t ^ (5 / 2 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [show (fun u s : ℝ ↦ 1 - (1 / 2 : ℝ)) = fun _ _ ↦ (1 / 2 : ℝ) by ext; norm_num]
    exact rlHalf_sq_eq (mem_Ioi.mp ht)
  have hd := (hasDerivAt_const_mul_rpow_one (16 / (15 * Real.Gamma (1 / 2)))
    (5 / 2)).congr_of_eventuallyEq hev
  rw [hd.deriv]
  ring

end Papers.arxiv_2101_07644
