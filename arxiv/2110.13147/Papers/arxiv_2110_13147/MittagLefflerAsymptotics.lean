module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Diethelm, Hoang The Tuan, "Upper and
   lower estimates for the separation of solutions to fractional differential equations",
   arXiv:2110.13147, https://arxiv.org/abs/2110.13147, DOI:
   https://doi.org/10.1007/s13540-021-00007-x. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Mittag-Leffler Global Monotonicity and Asymptotics (Lemma 2.1)

Formalizes the global monotonicity of `Real.mittagLeffler` on $\mathbb{R}$ for $0 < \alpha \le 1$,
$\beta \ge \alpha$ (used in Corollary 4.1) and Lemma 2.1 (`lemma:ml-asymp`) of Diethelm and Tuan
(`arXiv:2110.13147`):

- For $\lambda > 0$, $E_\alpha(\lambda t^\alpha) = \frac{1}{\alpha}\exp(\lambda^{1/\alpha} t)
  + O(t^{-\alpha})$ as $t \to \infty$, proved via Hankel log-polar contour integration, Cauchy's
  residue formula on a rectangle via `dslope`, and ray/vertical remainder bounds.
- For $\lambda < 0$ and $\alpha \in (0, 1)$, the literal source text
  $-\lambda \frac{t^{-\alpha}}{\Gamma(1-\alpha)} + O(t^{-2\alpha})$ in Lemma 2.1 is refuted
  whenever $\lambda \neq -1$ (Case-1 discrepancy: $\lambda$ appears in the numerator instead of
  $-\lambda^{-1}$), while the sharp repaired asymptotic
  $-\frac{1}{\lambda}\frac{t^{-\alpha}}{\Gamma(1-\alpha)} + O(t^{-2\alpha})$ and
  $\lim_{t\to\infty} E_\alpha(\lambda t^\alpha) = 0$ are proved for all $\alpha \in (0, 1]$ and
  $\lambda < 0$.

## Main declarations

- `Papers.arxiv_2110_13147.mittagLeffler_monotone_of_le`: global monotonicity of
  `Real.mittagLeffler α β` on $\mathbb{R}$ for $0 < \alpha \le 1$, $\alpha \le \beta$.
- `Papers.arxiv_2110_13147.mittagLefflerOne_monotone_of_le`: global monotonicity of
  `Real.mittagLefflerOne α` on $\mathbb{R}$ for $0 < \alpha \le 1$.
- `Papers.arxiv_2110_13147.lemma_ml_asymp_pos`,
  `Papers.arxiv_2110_13147.tendsto_mittagLefflerOne_pos_atTop`: positive-$\lambda$ asymptotic
  and exponential growth of $E_\alpha(\lambda t^\alpha)$ (Lemma 2.1, $\lambda > 0$).
- `Papers.arxiv_2110_13147.lemma_ml_asymp_neg_literal_false`,
  `Papers.arxiv_2110_13147.lemma_ml_asymp_neg_literal_false_of_mem_Ioo`: Case-1 refutation of the
  literal $\lambda < 0$ formula in Lemma 2.1.
- `Papers.arxiv_2110_13147.lemma_ml_asymp_neg_repaired`,
  `Papers.arxiv_2110_13147.tendsto_mittagLefflerOne_neg_atTop_zero`: sharp repaired
  $\lambda < 0$ asymptotic and decay to $0$.

## Source correspondence

- `arXiv:2110.13147` (`Diethelm-Tuan-arxiv.tex`): Lemma 2.1,
  and the monotonicity property of $E_\alpha$ cited in the proof of Corollary 4.1
  (`\label{cor:stability-lin}`, citing Gorenflo--Kilbas--Mainardi--Rogosin 2020, Proposition 3.10).

## Formalization Notes

- In `Diethelm-Tuan-arxiv.tex:185`, the literal $\lambda < 0$ branch
  prints $-\lambda \frac{t^{-\alpha}}{\Gamma(1-\alpha)} + O(t^{-2\alpha})$ instead of
  $-\frac{1}{\lambda} \frac{t^{-\alpha}}{\Gamma(1-\alpha)} + O(t^{-2\alpha})$. Both the
  refutation of the literal formula (`lemma_ml_asymp_neg_literal_false`,
  `lemma_ml_asymp_neg_literal_false_of_mem_Ioo`) and the sharp repaired asymptotic
  (`lemma_ml_asymp_neg_repaired`) are formalized.
-/

public section

namespace Papers.arxiv_2110_13147

open Complex Filter MeasureTheory Set
open scoped Real Topology

/-! ### Global Monotonicity on `ℝ` -/

/-- Global monotonicity of `Real.mittagLeffler α β` on all of $\mathbb{R}$ for
$0 < \alpha \le 1$ and $\alpha \le \beta$ (cf. [GKMR2020, Proposition 3.10]). -/
theorem mittagLeffler_monotone_of_le {α β x y : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hαβ : α ≤ β) (hxy : x ≤ y) :
    Real.mittagLeffler α β x ≤ Real.mittagLeffler α β y := by
  have hβ0 : 0 < β := hα0.trans_le hαβ
  rcases le_or_gt 0 x with hx0 | hx0
  · exact MeasureTheory.mittagLeffler_mono_of_nonneg hα0 hβ0 hx0 hxy
  · rcases le_or_gt y 0 with hy0 | hy0
    · exact Real.monotoneOn_mittagLeffler_Iic hα0 hα1 hαβ hx0.le hy0 hxy
    · exact (Real.monotoneOn_mittagLeffler_Iic hα0 hα1 hαβ hx0.le le_rfl hx0.le).trans
        (MeasureTheory.mittagLeffler_mono_of_nonneg hα0 hβ0 le_rfl hy0.le)

/-- Global monotonicity of `Real.mittagLefflerOne α` on all of $\mathbb{R}$ for
$0 < \alpha \le 1$. -/
theorem mittagLefflerOne_monotone_of_le {α x y : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hxy : x ≤ y) :
    Real.mittagLefflerOne α x ≤ Real.mittagLefflerOne α y :=
  mittagLeffler_monotone_of_le hα0 hα1 hα1 hxy

/-! ### Positive-Parameter Hankel Contour Asymptotic (Lemma 2.1, $\lambda > 0$) -/

private lemma norm_exp_exp_add_mul_ofReal (c : ℝ) (u θ : ℝ) :
    ‖Complex.exp (Complex.exp ((u : ℂ) + (θ : ℂ) * I) +
        (c : ℂ) * ((u : ℂ) + (θ : ℂ) * I))‖ =
      Real.exp (Real.exp u * Real.cos θ + c * u) := by
  rw [Complex.norm_exp, Complex.add_re, Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]
  simp [Complex.mul_re]

private lemma integrableOn_hankel_kernel_ray {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (a : ℝ) (c : ℝ) (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) + (c : ℂ) * ((u : ℂ) + (σ : ℂ) * I)))
      (Ioi a) := by
  have hcos : Real.cos σ = Real.cos φ := by rcases hσ with rfl | rfl <;> simp
  have hκ : Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith)
  have hdom_tail : ∃ R > max a 0, ∀ u ≥ R,
      Real.exp (Real.cos φ * Real.exp u + c * u) ≤ Real.exp (-u) := by
    let M : ℝ := max 1 ((|c| + 2) / (-Real.cos φ) * 2)
    refine ⟨max (max a 0) M + 1, (le_max_left (max a 0) M).trans_lt (lt_add_one _),
      fun u hu ↦ ?_⟩
    have hu0 : 0 ≤ u := by
      exact (le_max_right a 0).trans ((le_max_left (max a 0) M).trans (by linarith))
    have hexp_ge : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
      simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hu0 3
    have hM_le : (|c| + 2) / (-Real.cos φ) * 2 ≤ u :=
      (le_max_right (1 : ℝ) _).trans ((le_max_right (max a 0) M).trans (by linarith))
    have hneg_cos : 0 < -Real.cos φ := neg_pos.mpr hκ
    have hquad : (-Real.cos φ) * (u ^ 2 / 2) ≥ (|c| + 2) * u := by
      have h1 : (-Real.cos φ) * u / 2 ≥ |c| + 2 := by
        rw [ge_iff_le, le_div_iff₀ zero_lt_two, ← div_le_iff₀' hneg_cos]
        linarith [show (|c| + 2) * 2 / (-Real.cos φ) = (|c| + 2) / (-Real.cos φ) * 2 by ring]
      nlinarith
    have hc_le : c * u ≤ |c| * u := mul_le_mul_of_nonneg_right (le_abs_self c) hu0
    have hexp_le : Real.cos φ * Real.exp u + c * u ≤ -u := by
      nlinarith
    exact Real.exp_le_exp.mpr hexp_le
  obtain ⟨R, hR_gt, hR_bd⟩ := hdom_tail
  have hRa : a ≤ R := (le_max_left a 0).trans hR_gt.le
  let g : ℝ → ℂ := fun u ↦
    Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) + (c : ℂ) * ((u : ℂ) + (σ : ℂ) * I))
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have h1 : IntegrableOn g (Ioc a R) :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn g (Ioi R) := by
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) R).mono'
      hg_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_exp_exp_add_mul_ofReal, hcos, mul_comm (Real.exp u)]
    simpa [neg_one_mul] using hR_bd u (mem_Ioi.mp hu).le
  change IntegrableOn g (Ioi a)
  rw [← Ioc_union_Ioi_eq_Ioi hRa]
  exact h1.union h2

private lemma tsum_integral_hankel_ge_R {s : Set ℝ} (hs : MeasurableSet s)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ) {α R x : ℝ} (hα : 0 < α) (hx : 1 ≤ x)
    (hγ_re : ∀ t ∈ s, R ≤ (γ t).re)
    (hR : Real.log x + 1 ≤ α * R)
    (hbase : IntegrableOn (fun t : ℝ ↦ Complex.exp (Complex.exp (γ t))) s) :
    (∑' n : ℕ, (x : ℂ) ^ n * ∫ t in s,
        Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + 1)) * γ t)) =
      ∫ t in s, Complex.exp (Complex.exp (γ t) + (α : ℂ) * γ t) /
        (Complex.exp ((α : ℂ) * γ t) - (x : ℂ)) := by
  have hx_pos : 0 < x := by positivity
  let base : ℝ → ℂ := fun t ↦ Complex.exp (Complex.exp (γ t))
  let r : ℝ := Real.exp (-1)
  have hr_lt : r < 1 := by simp [r]
  have hr_nn : 0 ≤ r := (Real.exp_pos (-1)).le
  let q : ℝ → ℂ := fun t ↦ (x : ℂ) * Complex.exp (-((α : ℂ) * γ t))
  have hq_bd : ∀ t ∈ s, ‖q t‖ ≤ r := fun t ht ↦ by
    dsimp only [q]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, Complex.norm_exp]
    have hre : (-((α : ℂ) * γ t)).re = -(α * (γ t).re) := by simp [Complex.mul_re]
    rw [hre]
    have hα_re : Real.log x + 1 ≤ α * (γ t).re :=
      hR.trans (mul_le_mul_of_nonneg_left (hγ_re t ht) hα.le)
    calc x * Real.exp (-(α * (γ t).re))
        ≤ x * Real.exp (-(Real.log x + 1)) := by gcongr
      _ = x * (Real.exp (-Real.log x) * Real.exp (-1)) := by
          rw [neg_add, Real.exp_add]
      _ = Real.exp (-1) := by
          rw [Real.exp_neg, Real.exp_log hx_pos]
          field_simp [hx_pos.ne']
  let g : ℕ → ℝ → ℂ := fun n t ↦
    (x : ℂ) ^ n * Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + 1)) * γ t)
  have hg_eq : ∀ n : ℕ, ∀ t : ℝ, g n t = base t * q t ^ n := fun n t ↦ by
    dsimp only [g, base, q]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have h1 : Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + 1)) * γ t) =
        Complex.exp (Complex.exp (γ t)) * Complex.exp ((n : ℂ) * -((α : ℂ) * γ t)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [h1]
    ring
  have hg_int : ∀ n : ℕ, IntegrableOn (g n) s := fun n ↦ by
    refine (hbase.norm.const_mul (r ^ n)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [hg_eq n t, norm_mul, norm_pow, mul_comm (r ^ n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hq_bd t ht) n)
      (norm_nonneg _)
  have hsum_geom : Summable fun n : ℕ ↦ ∫ t in s, ‖g n t‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one hr_nn hr_lt).mul_right (∫ t in s, ‖base t‖))
    calc ∫ t in s, ‖g n t‖
        ≤ ∫ t in s, r ^ n * ‖base t‖ := by
          refine setIntegral_mono_on (hg_int n).norm (hbase.norm.const_mul _) hs fun t ht ↦ ?_
          rw [hg_eq n t, norm_mul, norm_pow, mul_comm (‖base t‖)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hq_bd t ht) n)
            (norm_nonneg _)
      _ = r ^ n * ∫ t in s, ‖base t‖ := integral_const_mul _ _
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hsum_geom
  have hlhs : (∑' n : ℕ, (x : ℂ) ^ n * ∫ t in s,
        Complex.exp (Complex.exp (γ t) + (1 - ((α : ℂ) * n + 1)) * γ t)) =
      ∑' n : ℕ, ∫ t in s, g n t := by
    congr 1; ext n; rw [← integral_const_mul]
  rw [hlhs, htsum]
  refine setIntegral_congr_fun hs fun t ht ↦ ?_
  have hqt : ‖q t‖ < 1 := (hq_bd t ht).trans_lt hr_lt
  simp_rw [hg_eq _ t]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hqt]
  have h1q : 1 - q t =
      (Complex.exp ((α : ℂ) * γ t) - (x : ℂ)) * Complex.exp (-((α : ℂ) * γ t)) := by
    dsimp only [q]; rw [sub_mul, ← Complex.exp_add]; simp
  have hnum : Complex.exp (Complex.exp (γ t) + (α : ℂ) * γ t) =
      base t * Complex.exp ((α : ℂ) * γ t) := by
    dsimp only [base]; rw [← Complex.exp_add]
  rw [h1q, hnum, div_eq_mul_inv, mul_inv, ← Complex.exp_neg, neg_neg]
  ring

private lemma hankel_shifted_repr {α φ x : ℝ} (hα : 0 < α)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (hx : 1 ≤ x) :
    let R : ℝ := (Real.log x + 1) / α
    let F : ℂ → ℂ := fun w ↦
      Complex.exp (Complex.exp w + (α : ℂ) * w) / (Complex.exp ((α : ℂ) * w) - (x : ℂ))
    Complex.mittagLeffler (α : ℂ) 1 (x : ℂ) =
      (2 * (π : ℂ) * I)⁻¹ * Complex.hankelLogPolarIntegral R φ F := by
  intro R F
  have hR : Real.log x + 1 ≤ α * R := by
    dsimp only [R]
    rw [mul_div_cancel₀ _ hα.ne']
  have hml : Complex.mittagLeffler (α : ℂ) 1 (x : ℂ) =
      (2 * (π : ℂ) * I)⁻¹ * ∑' n : ℕ, (x : ℂ) ^ n *
        Complex.hankelLogPolarIntegral R φ
          (fun w ↦ Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + 1)) * w)) := by
    rw [Complex.mittagLeffler_def, ← tsum_mul_left]
    congr 1; ext n
    rw [div_eq_mul_inv, Complex.inv_Gamma_eq_hankelLogPolarIntegral R hφ₁ hφ₂ ((α : ℂ) * n + 1)]
    ring
  rw [hml]; congr 1
  have hbase_pos : IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I))) (Ioi R) := by
    simpa using integrableOn_hankel_kernel_ray hφ₁ hφ₂ R 0 φ (Or.inl rfl)
  have hbase_neg : IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I))) (Ioi R) := by
    have h := integrableOn_hankel_kernel_ray hφ₁ hφ₂ R 0 (-φ) (Or.inr rfl)
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp [sub_eq_add_neg]
  have hbase_arc : IntegrableOn (fun θ : ℝ ↦
      Complex.exp (Complex.exp ((R : ℂ) + (θ : ℂ) * I))) (Ioc (-φ) φ) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpos := tsum_integral_hankel_ge_R measurableSet_Ioi (by fun_prop) hα hx
    (fun u hu ↦ by simpa using (mem_Ioi.mp hu).le) hR hbase_pos
  have hneg := tsum_integral_hankel_ge_R measurableSet_Ioi (by fun_prop) hα hx
    (fun u hu ↦ by simpa using (mem_Ioi.mp hu).le) hR hbase_neg
  have harc := tsum_integral_hankel_ge_R measurableSet_Ioc (by fun_prop) hα hx
    (fun _ _ ↦ by simp) hR hbase_arc
  have hle : -φ ≤ φ := by linarith [Real.pi_pos]
  let gpos : ℕ → ℂ := fun n ↦ (x : ℂ) ^ n * ∫ u in Ioi R,
    Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
      (1 - ((α : ℂ) * n + 1)) * ((u : ℂ) + (φ : ℂ) * I))
  let gneg : ℕ → ℂ := fun n ↦ (x : ℂ) ^ n * ∫ u in Ioi R,
    Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
      (1 - ((α : ℂ) * n + 1)) * ((u : ℂ) - (φ : ℂ) * I))
  let garc : ℕ → ℂ := fun n ↦ (x : ℂ) ^ n * ∫ θ in Ioc (-φ) φ,
    Complex.exp (Complex.exp ((R : ℂ) + (θ : ℂ) * I) +
      (1 - ((α : ℂ) * n + 1)) * ((R : ℂ) + (θ : ℂ) * I))
  have hs_pos : Summable gpos := by
    have h1 := integrableOn_hankel_kernel_ray hφ₁ hφ₂ R 0 φ (Or.inl rfl)
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (Real.exp (-1)) ^ n * ∫ u in Ioi R,
        ‖Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I))‖)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le (by simp)).mul_right _) fun n ↦ ?_
    dsimp only [gpos]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp_n : ‖∫ u in Ioi R, Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
          (1 - ((α : ℂ) * n + 1)) * ((u : ℂ) + (φ : ℂ) * I))‖ ≤
        Real.exp (-α * R) ^ n *
          ∫ u in Ioi R, ‖Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I))‖ := by
      have hint_n : IntegrableOn (fun u : ℝ ↦
          Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
            (1 - ((α : ℂ) * n + 1)) * ((u : ℂ) + (φ : ℂ) * I))) (Ioi R) := by
        have h := integrableOn_hankel_kernel_ray hφ₁ hφ₂ R (-(α * n)) φ (Or.inl rfl)
        refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
        rw [show ((-(α * (n : ℝ)) : ℝ) : ℂ) = 1 - ((α : ℂ) * n + 1) by push_cast; ring]
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_n.norm
        (hbase_pos.norm.const_mul _) measurableSet_Ioi fun u hu ↦ ?_)
      have hsplit : Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
            (1 - ((α : ℂ) * n + 1)) * ((u : ℂ) + (φ : ℂ) * I)) =
          Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I)) *
            Complex.exp (-((α * (n : ℝ) : ℝ) : ℂ) * ((u : ℂ) + (φ : ℂ) * I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsplit, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre : (-((α * (n : ℝ) : ℝ) : ℂ) * ((u : ℂ) + (φ : ℂ) * I)).re = -(α * (n : ℝ) * u) := by
        simp [Complex.mul_re]
      rw [hre, ← Real.exp_nat_mul, mul_comm (Real.exp ((n : ℝ) * (-α * R)))]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [Real.exp_le_exp, show (n : ℝ) * (-α * R) = -(α * (n : ℝ) * R) by ring, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (mem_Ioi.mp hu).le (mul_nonneg hα.le (Nat.cast_nonneg n))
    have hmul : x ^ n * Real.exp (-α * R) ^ n = (Real.exp (-1)) ^ n := by
      rw [← mul_pow]; congr 1
      have h1 : α * R = Real.log x + 1 := mul_div_cancel₀ _ hα.ne'
      rw [show -α * R = -(Real.log x + 1) by linarith, neg_add, Real.exp_add, Real.exp_neg,
        Real.exp_log (by positivity)]
      field_simp [show x ≠ 0 by positivity]
    calc x ^ n * ‖∫ u in Ioi R, _‖
        ≤ x ^ n * (Real.exp (-α * R) ^ n * ∫ u in Ioi R, _) :=
          mul_le_mul_of_nonneg_left hexp_n (by positivity)
      _ = (Real.exp (-1)) ^ n * ∫ u in Ioi R, _ := by rw [← mul_assoc, hmul]
  have hs_neg : Summable gneg := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (Real.exp (-1)) ^ n * ∫ u in Ioi R,
        ‖Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I))‖)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le (by simp)).mul_right _) fun n ↦ ?_
    dsimp only [gneg]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp_n : ‖∫ u in Ioi R, Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
          (1 - ((α : ℂ) * n + 1)) * ((u : ℂ) - (φ : ℂ) * I))‖ ≤
        Real.exp (-α * R) ^ n *
          ∫ u in Ioi R, ‖Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I))‖ := by
      have hint_n : IntegrableOn (fun u : ℝ ↦
          Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
            (1 - ((α : ℂ) * n + 1)) * ((u : ℂ) - (φ : ℂ) * I))) (Ioi R) := by
        have h := integrableOn_hankel_kernel_ray hφ₁ hφ₂ R (-(α * n)) (-φ) (Or.inr rfl)
        refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
        dsimp only
        rw [show ((-(α * (n : ℝ)) : ℝ) : ℂ) = 1 - ((α : ℂ) * n + 1) by push_cast; ring,
          Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_n.norm
        (hbase_neg.norm.const_mul _) measurableSet_Ioi fun u hu ↦ ?_)
      have hsplit : Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
            (1 - ((α : ℂ) * n + 1)) * ((u : ℂ) - (φ : ℂ) * I)) =
          Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I)) *
            Complex.exp (-((α * (n : ℝ) : ℝ) : ℂ) * ((u : ℂ) - (φ : ℂ) * I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsplit, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre : (-((α * (n : ℝ) : ℝ) : ℂ) * ((u : ℂ) - (φ : ℂ) * I)).re = -(α * (n : ℝ) * u) := by
        simp [Complex.mul_re]
      rw [hre, ← Real.exp_nat_mul, mul_comm (Real.exp ((n : ℝ) * (-α * R)))]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [Real.exp_le_exp, show (n : ℝ) * (-α * R) = -(α * (n : ℝ) * R) by ring, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (mem_Ioi.mp hu).le (mul_nonneg hα.le (Nat.cast_nonneg n))
    have hmul : x ^ n * Real.exp (-α * R) ^ n = (Real.exp (-1)) ^ n := by
      rw [← mul_pow]; congr 1
      have h1 : α * R = Real.log x + 1 := mul_div_cancel₀ _ hα.ne'
      rw [show -α * R = -(Real.log x + 1) by linarith, neg_add, Real.exp_add, Real.exp_neg,
        Real.exp_log (by positivity)]
      field_simp [show x ≠ 0 by positivity]
    calc x ^ n * ‖∫ u in Ioi R, _‖
        ≤ x ^ n * (Real.exp (-α * R) ^ n * ∫ u in Ioi R, _) :=
          mul_le_mul_of_nonneg_left hexp_n (by positivity)
      _ = (Real.exp (-1)) ^ n * ∫ u in Ioi R, _ := by rw [← mul_assoc, hmul]
  have hs_arc : Summable garc := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (Real.exp (-1)) ^ n * ∫ θ in Ioc (-φ) φ,
        ‖Complex.exp (Complex.exp ((R : ℂ) + (θ : ℂ) * I))‖)
      ((summable_geometric_of_lt_one (Real.exp_pos _).le (by simp)).mul_right _) fun n ↦ ?_
    dsimp only [garc]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hexp_n : ‖∫ θ in Ioc (-φ) φ, Complex.exp (Complex.exp ((R : ℂ) + (θ : ℂ) * I) +
          (1 - ((α : ℂ) * n + 1)) * ((R : ℂ) + (θ : ℂ) * I))‖ ≤
        Real.exp (-α * R) ^ n * ∫ θ in Ioc (-φ) φ,
          ‖Complex.exp (Complex.exp ((R : ℂ) + (θ : ℂ) * I))‖ := by
      have hint_n : IntegrableOn (fun θ : ℝ ↦
          Complex.exp (Complex.exp ((R : ℂ) + (θ : ℂ) * I) +
            (1 - ((α : ℂ) * n + 1)) * ((R : ℂ) + (θ : ℂ) * I))) (Ioc (-φ) φ) :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_n.norm
        (hbase_arc.norm.const_mul _) measurableSet_Ioc fun θ _ ↦ ?_)
      have hsplit : Complex.exp (Complex.exp ((R : ℂ) + (θ : ℂ) * I) +
            (1 - ((α : ℂ) * n + 1)) * ((R : ℂ) + (θ : ℂ) * I)) =
          Complex.exp (Complex.exp ((R : ℂ) + (θ : ℂ) * I)) *
            Complex.exp (-((α * (n : ℝ) : ℝ) : ℂ) * ((R : ℂ) + (θ : ℂ) * I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsplit, norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre : (-((α * (n : ℝ) : ℝ) : ℂ) * ((R : ℂ) + (θ : ℂ) * I)).re = -(α * (n : ℝ) * R) := by
        simp [Complex.mul_re]
      rw [hre, ← Real.exp_nat_mul, mul_comm (Real.exp ((n : ℝ) * (-α * R))),
        show (n : ℝ) * (-α * R) = -(α * (n : ℝ) * R) by ring]
    have hmul : x ^ n * Real.exp (-α * R) ^ n = (Real.exp (-1)) ^ n := by
      rw [← mul_pow]; congr 1
      have h1 : α * R = Real.log x + 1 := mul_div_cancel₀ _ hα.ne'
      rw [show -α * R = -(Real.log x + 1) by linarith, neg_add, Real.exp_add, Real.exp_neg,
        Real.exp_log (by positivity)]
      field_simp [show x ≠ 0 by positivity]
    calc x ^ n * ‖∫ θ in Ioc (-φ) φ, _‖
        ≤ x ^ n * (Real.exp (-α * R) ^ n * ∫ θ in Ioc (-φ) φ, _) :=
          mul_le_mul_of_nonneg_left hexp_n (by positivity)
      _ = (Real.exp (-1)) ^ n * ∫ θ in Ioc (-φ) φ, _ := by rw [← mul_assoc, hmul]
  have hsplit : ∀ n : ℕ, (x : ℂ) ^ n * Complex.hankelLogPolarIntegral R φ
        (fun w ↦ Complex.exp (Complex.exp w + (1 - ((α : ℂ) * n + 1)) * w)) =
      gpos n - gneg n + I * garc n := fun n ↦ by
    rw [Complex.hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]
    dsimp only [gpos, gneg, garc]; ring
  simp_rw [hsplit]
  rw [(hs_pos.sub hs_neg).tsum_add (hs_arc.mul_left I), hs_pos.tsum_sub hs_neg, tsum_mul_left]
  change (∑' n : ℕ, gpos n) - (∑' n : ℕ, gneg n) + I * ∑' n : ℕ, garc n = _
  rw [hpos, hneg, harc, Complex.hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]

private lemma exp_alpha_mul_ne_ofReal_of_ne {α φ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hφ : φ = 3 * π / 4) (hx : 1 ≤ x) {w : ℂ} (hw_im : |w.im| ≤ φ)
    (hne : w ≠ ((Real.log x / α : ℝ) : ℂ)) :
    Complex.exp ((α : ℂ) * w) - (x : ℂ) ≠ 0 := by
  intro h0
  have heq : Complex.exp ((α : ℂ) * w) = (x : ℂ) := sub_eq_zero.mp h0
  have hx_pos : 0 < x := by positivity
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) heq
  rw [Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hx_pos.le] at hnorm
  have hre_α : ((α : ℂ) * w).re = α * w.re := by simp [Complex.mul_re]
  rw [hre_α] at hnorm
  have hw_re : w.re = Real.log x / α := by
    have hlog := congrArg Real.log hnorm
    rw [Real.log_exp] at hlog
    field_simp [hα0.ne'] at hlog ⊢
    linarith
  have him_exp : Complex.exp (((α * w.im : ℝ) : ℂ) * I) = 1 := by
    have hfac : Complex.exp ((α : ℂ) * w) =
        ((Real.exp (α * w.re) : ℝ) : ℂ) * Complex.exp (((α * w.im : ℝ) : ℂ) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    rw [hfac, hnorm] at heq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne') (by simpa using heq)
  rw [Complex.exp_eq_one_iff] at him_exp
  rcases him_exp with ⟨k, hk⟩
  have hk0 : k = 0 := by
    have hk_im : α * w.im = (k : ℝ) * (2 * π) := by
      simpa using congrArg Complex.im hk
    have hlt : |α * w.im| < 2 * π := by
      rw [abs_mul, abs_of_pos hα0]
      have h1 : α * |w.im| ≤ α * φ := mul_le_mul_of_nonneg_left hw_im hα0.le
      nlinarith [Real.pi_pos, hφ]
    rw [hk_im, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
    have hk_lt1 : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hk_lt1)
  rw [hk0, Int.cast_zero, zero_mul] at hk
  have hw_im0 : w.im = 0 := by
    have h1 := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_im, zero_mul, add_zero, mul_one] at h1
    exact (mul_eq_zero.mp h1).resolve_left hα0.ne'
  apply hne
  apply Complex.ext <;> simp [hw_re, hw_im0]

private lemma integrableOn_F_ray {α φ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hx : 1 ≤ x)
    (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (hφ : φ = 3 * π / 4) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * I) +
          (α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) /
        (Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - (x : ℂ))) (Ioi (-1)) := by
  have hsin_pos : 0 < Real.sin (α * φ) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hφ])
      (by nlinarith [Real.pi_pos, hφ])
  have hden_lb : ∀ u : ℝ, x * Real.sin (α * φ) ≤
      ‖Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - (x : ℂ)‖ := fun u ↦ by
    let ψ : ℝ := α * σ
    have hfac : Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - (x : ℂ) =
        Complex.exp ((ψ : ℂ) * I) *
          (((Real.exp (α * u) : ℝ) : ℂ) - (x : ℂ) * Complex.exp (-((ψ : ℂ) * I))) := by
      have hexp : Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) =
          ((Real.exp (α * u) : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * I) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; apply Complex.ext <;> simp [ψ, Complex.mul_re, Complex.mul_im]
      rw [hexp, mul_sub, mul_comm (Complex.exp ((ψ : ℂ) * I))]
      congr 1
      rw [mul_left_comm (Complex.exp ((ψ : ℂ) * I)), ← Complex.exp_add]; simp
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have him : |((((Real.exp (α * u) : ℝ) : ℂ) -
        (x : ℂ) * Complex.exp (-((ψ : ℂ) * I))).im)| = x * Real.sin (α * φ) := by
      have him_eq : ((((Real.exp (α * u) : ℝ) : ℂ) -
          (x : ℂ) * Complex.exp (-((ψ : ℂ) * I))).im) = x * Real.sin ψ := by
        rw [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero,
          show -((ψ : ℂ) * I) = ((-ψ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]
        ring
      rw [him_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x)]
      have hsin_abs : |Real.sin ψ| = Real.sin (α * φ) := by
        rcases hσ with rfl | rfl
        · exact abs_of_pos hsin_pos
        · simp [ψ, mul_neg, Real.sin_neg, abs_of_pos hsin_pos]
      rw [hsin_abs]
    rw [← him]
    exact Complex.abs_im_le_norm _
  have hnum := integrableOn_hankel_kernel_ray hφ₁ hφ₂ (-1) α σ hσ
  refine (hnum.norm.div_const (x * Real.sin (α * φ))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun u _ ↦ ?_) measurableSet_Ioi
    have hne : Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - (x : ℂ) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (by positivity) hsin_pos) (hden_lb u))
    have hc1 : ContinuousAt (fun t : ℝ ↦
        Complex.exp (Complex.exp ((t : ℂ) + (σ : ℂ) * I) +
          (α : ℂ) * ((t : ℂ) + (σ : ℂ) * I))) u := by fun_prop
    have hc2 : ContinuousAt (fun t : ℝ ↦
        Complex.exp ((α : ℂ) * ((t : ℂ) + (σ : ℂ) * I)) - (x : ℂ)) u := by fun_prop
    exact (hc1.div hc2 hne).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos (by positivity) hsin_pos) (hden_lb u)

private lemma abs_mittagLefflerOne_sub_inv_mul_exp_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |Real.mittagLefflerOne α x - α⁻¹ * Real.exp (x ^ (1 / α))| ≤ C / x := by
  let φ : ℝ := 3 * π / 4
  have hφ : φ = 3 * π / 4 := rfl
  have hφ₁ : π / 2 < φ := by dsimp only [φ]; linarith [Real.pi_pos]
  have hφ₂ : φ < π := by dsimp only [φ]; linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (α * φ) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hφ])
      (by nlinarith [Real.pi_pos, hφ])
  have hvert_den : 0 < 1 - Real.exp (-α) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα0)]
  let Ipos : ℝ := ∫ u in Ioi (-1 : ℝ),
    ‖Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * I) +
      (α : ℂ) * ((u : ℂ) + (φ : ℂ) * I))‖
  let Ineg : ℝ := ∫ u in Ioi (-1 : ℝ),
    ‖Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * I) +
      (α : ℂ) * ((u : ℂ) - (φ : ℂ) * I))‖
  let Iarc : ℝ := ∫ θ in (-φ)..φ,
    ‖Complex.exp (Complex.exp ((-1 : ℝ) + (θ : ℂ) * I) +
      (α : ℂ) * ((-1 : ℝ) + (θ : ℂ) * I))‖
  let C : ℝ := max 1 ((2 * π)⁻¹ * ((Ipos + Ineg) / Real.sin (α * φ) + Iarc / (1 - Real.exp (-α))))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by positivity
  let R : ℝ := (Real.log x + 1) / α
  let w₀ : ℂ := ((Real.log x / α : ℝ) : ℂ)
  let F : ℂ → ℂ := fun w ↦
    Complex.exp (Complex.exp w + (α : ℂ) * w) / (Complex.exp ((α : ℂ) * w) - (x : ℂ))
  have hrepr : Complex.mittagLeffler (α : ℂ) 1 (x : ℂ) =
      (2 * (π : ℂ) * I)⁻¹ * Complex.hankelLogPolarIntegral R φ F :=
    hankel_shifted_repr hα0 hφ₁ hφ₂ hx
  have hw₀_re_lo : (-1 : ℝ) < w₀.re := by
    have h0 : 0 ≤ Real.log x / α := div_nonneg (Real.log_nonneg hx) hα0.le
    simp only [w₀, Complex.ofReal_re]
    linarith
  have hw₀_re_hi : w₀.re < R := by
    simp only [w₀, Complex.ofReal_re, R]
    exact div_lt_div_of_pos_right (by linarith) hα0
  have hw₀_im_lo : -φ < w₀.im := by simp [w₀]; linarith [Real.pi_pos, hφ]
  have hw₀_im_hi : w₀.im < φ := by simp [w₀]; linarith [Real.pi_pos, hφ]
  let num : ℂ → ℂ := fun w ↦ Complex.exp (Complex.exp w + (α : ℂ) * w)
  let h : ℂ → ℂ := fun w ↦ Complex.exp ((α : ℂ) * w) - (x : ℂ)
  let g : ℂ → ℂ := fun w ↦ num w / dslope h w₀ w
  have hh_diff : Differentiable ℂ h := fun w ↦ by dsimp only [h]; fun_prop
  have hh_deriv_w₀ : deriv h w₀ = (α : ℂ) * (x : ℂ) := by
    have hd : HasDerivAt h ((α : ℂ) * Complex.exp ((α : ℂ) * w₀)) w₀ := by
      have h1 := ((hasDerivAt_id' w₀).const_mul (α : ℂ)).cexp.sub_const (x : ℂ)
      exact h1.congr_deriv (by ring)
    have hexp_w₀ : Complex.exp ((α : ℂ) * w₀) = (x : ℂ) := by
      have hr : (α : ℂ) * w₀ = ((Real.log x : ℝ) : ℂ) := by
        dsimp only [w₀]
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hα0.ne']
      rw [hr, ← Complex.ofReal_exp, Real.exp_log hx_pos]
    rw [hd.deriv, hexp_w₀]
  have hh_w₀ : h w₀ = 0 := by
    dsimp only [h, w₀]
    have hr : (α : ℂ) * ((Real.log x / α : ℝ) : ℂ) = ((Real.log x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hα0.ne']
    rw [hr, ← Complex.ofReal_exp, Real.exp_log hx_pos, sub_self]
  have hdslope_ne : ∀ w ∈ Icc (-1 : ℝ) R ×ℂ Icc (-φ) φ, dslope h w₀ w ≠ 0 := by
    intro w hw
    by_cases hww₀ : w = w₀
    · subst hww₀
      rw [dslope_same, hh_deriv_w₀]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hα0.ne')
        (Complex.ofReal_ne_zero.mpr hx_pos.ne')
    · rw [dslope_of_ne _ hww₀, slope_def_field, hh_w₀, sub_zero]
      have hhw_ne : h w ≠ 0 :=
        exp_alpha_mul_ne_ofReal_of_ne hα0 hα1 hφ hx (abs_le.mpr hw.2) hww₀
      exact div_ne_zero hhw_ne (sub_ne_zero.mpr hww₀)
  have hg_diff : ∀ w ∈ Icc (-1 : ℝ) R ×ℂ Icc (-φ) φ, DifferentiableAt ℂ g w := by
    intro w hw
    have hnum_d : DifferentiableAt ℂ num w := by dsimp only [num]; fun_prop
    have hds_d : DifferentiableAt ℂ (dslope h w₀) w :=
      ((AnalyticOnNhd.dslope ((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
        hh_diff.differentiableOn) w₀) w (mem_univ w)).differentiableAt
    exact hnum_d.div hds_d (hdslope_ne w hw)
  have hrect := Complex.integral_boundary_rect_sub_inv_smul hw₀_re_lo hw₀_re_hi hw₀_im_lo hw₀_im_hi
    hg_diff
  have hF_eq_of_ne : ∀ w : ℂ, w ≠ w₀ → (w - w₀)⁻¹ • g w = F w := by
    intro w hne
    rw [smul_eq_mul]
    dsimp only [g, F]
    rw [dslope_of_ne _ hne, slope_def_field, hh_w₀, sub_zero]
    have hinv : (w - w₀)⁻¹ * (num w / (h w / (w - w₀))) = num w / h w := by
      have h1 : w - w₀ ≠ 0 := sub_ne_zero.mpr hne
      field_simp [h1]
    exact hinv
  have hg_w₀ : g w₀ = (α : ℂ)⁻¹ * Complex.exp ((x ^ (1 / α) : ℝ) : ℂ) := by
    dsimp only [g]
    rw [dslope_same, hh_deriv_w₀]
    have hnum_w₀ : num w₀ = Complex.exp ((x ^ (1 / α) : ℝ) : ℂ) * (x : ℂ) := by
      dsimp only [num, w₀]
      rw [Complex.exp_add]
      congr 1
      · rw [← Complex.ofReal_exp, Real.rpow_def_of_pos hx_pos, mul_one_div]
      · have hr : (α : ℂ) * ((Real.log x / α : ℝ) : ℂ) = ((Real.log x : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hα0.ne']
        rw [hr, ← Complex.ofReal_exp, Real.exp_log hx_pos]
    rw [hnum_w₀]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    field_simp [hx_ne]
  have hrect_F : (∫ u : ℝ in (-1 : ℝ)..R, F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) -
      (∫ u : ℝ in (-1 : ℝ)..R, F ((u : ℂ) + (φ : ℂ) * I)) +
      I * (∫ θ : ℝ in (-φ)..φ, F ((R : ℂ) + (θ : ℂ) * I)) -
      I * (∫ θ : ℝ in (-φ)..φ, F ((-1 : ℝ) + (θ : ℂ) * I)) =
      2 * (π : ℂ) * I * ((α : ℂ)⁻¹ * Complex.exp ((x ^ (1 / α) : ℝ) : ℂ)) := by
    have hc1 : (∫ u : ℝ in (-1 : ℝ)..R,
        ((u : ℂ) + ((-φ : ℝ) : ℂ) * I - w₀)⁻¹ • g ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) =
        ∫ u : ℝ in (-1 : ℝ)..R, F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I) :=
      intervalIntegral.integral_congr fun u _ ↦ hF_eq_of_ne _ fun h0 ↦
        hw₀_im_lo.ne (by simpa using congrArg Complex.im h0)
    have hc2 : (∫ u : ℝ in (-1 : ℝ)..R,
        ((u : ℂ) + (φ : ℂ) * I - w₀)⁻¹ • g ((u : ℂ) + (φ : ℂ) * I)) =
        ∫ u : ℝ in (-1 : ℝ)..R, F ((u : ℂ) + (φ : ℂ) * I) :=
      intervalIntegral.integral_congr fun u _ ↦ hF_eq_of_ne _ fun h0 ↦
        hw₀_im_hi.ne' (by simpa using congrArg Complex.im h0)
    have hc3 : (∫ θ : ℝ in (-φ)..φ,
        ((R : ℂ) + (θ : ℂ) * I - w₀)⁻¹ • g ((R : ℂ) + (θ : ℂ) * I)) =
        ∫ θ : ℝ in (-φ)..φ, F ((R : ℂ) + (θ : ℂ) * I) :=
      intervalIntegral.integral_congr fun θ _ ↦ hF_eq_of_ne _ fun h0 ↦
        hw₀_re_hi.ne' (by simpa using congrArg Complex.re h0)
    have hc4 : (∫ θ : ℝ in (-φ)..φ,
        ((-1 : ℝ) + (θ : ℂ) * I - w₀)⁻¹ • g ((-1 : ℝ) + (θ : ℂ) * I)) =
        ∫ θ : ℝ in (-φ)..φ, F ((-1 : ℝ) + (θ : ℂ) * I) :=
      intervalIntegral.integral_congr fun θ _ ↦ hF_eq_of_ne _ fun h0 ↦
        hw₀_re_lo.ne (by simpa using congrArg Complex.re h0)
    rw [hc1, hc2, hc3, hc4, hg_w₀] at hrect
    simpa [smul_eq_mul] using hrect
  have hint_pos_1 : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) + (φ : ℂ) * I)) (Ioi (-1)) :=
    integrableOn_F_ray hα0 hα1 hx φ (Or.inl rfl) hφ₁ hφ₂ hφ
  have hint_pos_R : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) + (φ : ℂ) * I)) (Ioi R) :=
    hint_pos_1.mono_set (Ioi_subset_Ioi (hw₀_re_lo.trans hw₀_re_hi).le)
  have hint_neg_1 : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) - (φ : ℂ) * I)) (Ioi (-1)) := by
    have h := integrableOn_F_ray hα0 hα1 hx (-φ) (Or.inr rfl) hφ₁ hφ₂ hφ
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [F]; simp [sub_eq_add_neg]
  have hint_neg_R : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) - (φ : ℂ) * I)) (Ioi R) :=
    hint_neg_1.mono_set (Ioi_subset_Ioi (hw₀_re_lo.trans hw₀_re_hi).le)
  have hsplit_pos : (∫ u in Ioi (-1 : ℝ), F ((u : ℂ) + (φ : ℂ) * I)) =
      (∫ u in (-1 : ℝ)..R, F ((u : ℂ) + (φ : ℂ) * I)) +
        ∫ u in Ioi R, F ((u : ℂ) + (φ : ℂ) * I) :=
    (intervalIntegral.integral_interval_add_Ioi hint_pos_1 hint_pos_R).symm
  have hsplit_neg : (∫ u in Ioi (-1 : ℝ), F ((u : ℂ) - (φ : ℂ) * I)) =
      (∫ u in (-1 : ℝ)..R, F ((u : ℂ) - (φ : ℂ) * I)) +
        ∫ u in Ioi R, F ((u : ℂ) - (φ : ℂ) * I) :=
    (intervalIntegral.integral_interval_add_Ioi hint_neg_1 hint_neg_R).symm
  have hneg_eq : (fun u : ℝ ↦ F ((u : ℂ) + ((-φ : ℝ) : ℂ) * I)) =
      fun u : ℝ ↦ F ((u : ℂ) - (φ : ℂ) * I) := by
    ext u; simp [sub_eq_add_neg]
  rw [hneg_eq] at hrect_F
  have hdiff_hankel : Complex.hankelLogPolarIntegral R φ F -
      Complex.hankelLogPolarIntegral (-1) φ F =
      2 * (π : ℂ) * I * ((α : ℂ)⁻¹ * Complex.exp ((x ^ (1 / α) : ℝ) : ℂ)) := by
    rw [Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def,
      hsplit_pos, hsplit_neg]
    linear_combination hrect_F
  have h2pi_ne : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have herr_complex : Complex.mittagLeffler (α : ℂ) 1 (x : ℂ) -
      (α : ℂ)⁻¹ * Complex.exp ((x ^ (1 / α) : ℝ) : ℂ) =
      (2 * (π : ℂ) * I)⁻¹ * Complex.hankelLogPolarIntegral (-1) φ F := by
    calc Complex.mittagLeffler (α : ℂ) 1 (x : ℂ) -
          (α : ℂ)⁻¹ * Complex.exp ((x ^ (1 / α) : ℝ) : ℂ)
        = (2 * (π : ℂ) * I)⁻¹ * Complex.hankelLogPolarIntegral R φ F -
          (2 * (π : ℂ) * I)⁻¹ * (2 * (π : ℂ) * I *
            ((α : ℂ)⁻¹ * Complex.exp ((x ^ (1 / α) : ℝ) : ℂ))) := by
          rw [hrepr, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]
      _ = (2 * (π : ℂ) * I)⁻¹ * Complex.hankelLogPolarIntegral (-1) φ F := by
          rw [← mul_sub, ← hdiff_hankel]; ring
  have hreal_lhs : ((Real.mittagLefflerOne α x - α⁻¹ * Real.exp (x ^ (1 / α)) : ℝ) : ℂ) =
      Complex.mittagLeffler (α : ℂ) 1 (x : ℂ) -
      (α : ℂ)⁻¹ * Complex.exp ((x ^ (1 / α) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mittagLefflerOne, Complex.mittagLefflerOne_def,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
  have hnorm_lhs : |Real.mittagLefflerOne α x - α⁻¹ * Real.exp (x ^ (1 / α))| =
      ‖(2 * (π : ℂ) * I)⁻¹ * Complex.hankelLogPolarIntegral (-1) φ F‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hreal_lhs, herr_complex]
  have hbd_ray : ∀ σ : ℝ, σ = φ ∨ σ = -φ →
      ‖∫ u in Ioi (-1 : ℝ), F ((u : ℂ) + (σ : ℂ) * I)‖ ≤
        (∫ u in Ioi (-1 : ℝ), ‖num ((u : ℂ) + (σ : ℂ) * I)‖) / (x * Real.sin (α * φ)) := by
    intro σ hσ
    have hint_F : IntegrableOn (fun u : ℝ ↦ F ((u : ℂ) + (σ : ℂ) * I)) (Ioi (-1)) :=
      integrableOn_F_ray hα0 hα1 hx σ hσ hφ₁ hφ₂ hφ
    have hnum_int := (integrableOn_hankel_kernel_ray hφ₁ hφ₂ (-1) α σ hσ).norm
    calc ‖∫ u in Ioi (-1 : ℝ), F ((u : ℂ) + (σ : ℂ) * I)‖
        ≤ ∫ u in Ioi (-1 : ℝ), ‖F ((u : ℂ) + (σ : ℂ) * I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi (-1 : ℝ), ‖num ((u : ℂ) + (σ : ℂ) * I)‖ / (x * Real.sin (α * φ)) := by
          refine setIntegral_mono_on hint_F.norm (hnum_int.div_const _) measurableSet_Ioi
            fun u _ ↦ ?_
          dsimp only [F]
          rw [norm_div]
          refine div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hx_pos hsin_pos) ?_
          let ψ : ℝ := α * σ
          have hfac : Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) - (x : ℂ) =
              Complex.exp ((ψ : ℂ) * I) *
                (((Real.exp (α * u) : ℝ) : ℂ) - (x : ℂ) * Complex.exp (-((ψ : ℂ) * I))) := by
            have hexp : Complex.exp ((α : ℂ) * ((u : ℂ) + (σ : ℂ) * I)) =
                ((Real.exp (α * u) : ℝ) : ℂ) * Complex.exp ((ψ : ℂ) * I) := by
              rw [Complex.ofReal_exp, ← Complex.exp_add]
              congr 1; apply Complex.ext <;> simp [ψ, Complex.mul_re, Complex.mul_im]
            rw [hexp, mul_sub, mul_comm (Complex.exp ((ψ : ℂ) * I))]
            congr 1; rw [mul_left_comm (Complex.exp ((ψ : ℂ) * I)), ← Complex.exp_add]; simp
          rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          have him : |((((Real.exp (α * u) : ℝ) : ℂ) -
              (x : ℂ) * Complex.exp (-((ψ : ℂ) * I))).im)| = x * Real.sin (α * φ) := by
            have him_eq : ((((Real.exp (α * u) : ℝ) : ℂ) -
                (x : ℂ) * Complex.exp (-((ψ : ℂ) * I))).im) = x * Real.sin ψ := by
              rw [Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, add_zero,
                show -((ψ : ℂ) * I) = ((-ψ : ℝ) : ℂ) * I by push_cast; ring,
                Complex.exp_ofReal_mul_I_im, Real.sin_neg]
              ring
            rw [him_eq, abs_mul, abs_of_nonneg hx_pos.le]
            rcases hσ with rfl | rfl
            · rw [abs_of_pos hsin_pos]
            · simp [ψ, mul_neg, Real.sin_neg, abs_of_pos hsin_pos]
          rw [← him]
          exact Complex.abs_im_le_norm _
      _ = (∫ u in Ioi (-1 : ℝ), ‖num ((u : ℂ) + (σ : ℂ) * I)‖) / (x * Real.sin (α * φ)) :=
          integral_div _ _
  have hbd_pos := hbd_ray φ (Or.inl rfl)
  have hbd_neg : ‖∫ u in Ioi (-1 : ℝ), F ((u : ℂ) - (φ : ℂ) * I)‖ ≤
      Ineg / (x * Real.sin (α * φ)) := by
    have h := hbd_ray (-φ) (Or.inr rfl)
    simpa [sub_eq_add_neg, Ineg, num] using h
  have hbd_arc : ‖I * ∫ θ in (-φ)..φ, F ((-1 : ℝ) + (θ : ℂ) * I)‖ ≤
      Iarc / (x * (1 - Real.exp (-α))) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hcont_F : ContinuousOn (fun θ : ℝ ↦ F ((-1 : ℝ) + (θ : ℂ) * I)) (Icc (-φ) φ) := by
      intro θ hθ
      have hne : Complex.exp ((α : ℂ) * ((-1 : ℝ) + (θ : ℂ) * I)) - (x : ℂ) ≠ 0 :=
        exp_alpha_mul_ne_ofReal_of_ne hα0 hα1 hφ hx
          (by simpa using abs_le.mpr hθ)
          fun h0 ↦ hw₀_re_lo.ne (by dsimp only [w₀]; simpa using congrArg Complex.re h0)
      dsimp only [F]
      have hc1 : ContinuousAt (fun t : ℝ ↦
          Complex.exp (Complex.exp ((-1 : ℝ) + (t : ℂ) * I) +
            (α : ℂ) * ((-1 : ℝ) + (t : ℂ) * I))) θ := by fun_prop
      have hc2 : ContinuousAt (fun t : ℝ ↦
          Complex.exp ((α : ℂ) * ((-1 : ℝ) + (t : ℂ) * I)) - (x : ℂ)) θ := by fun_prop
      exact (hc1.div hc2 hne).continuousWithinAt
    have hint_F : IntervalIntegrable (fun θ : ℝ ↦ F ((-1 : ℝ) + (θ : ℂ) * I)) volume (-φ) φ :=
      (hcont_F.mono (by rw [uIcc_of_le (by linarith [Real.pi_pos])])).intervalIntegrable
    have hnorm_int :
        IntervalIntegrable (fun θ : ℝ ↦ ‖num ((-1 : ℝ) + (θ : ℂ) * I)‖) volume (-φ) φ := by
      dsimp only [num]
      exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    calc ‖∫ θ in (-φ)..φ, F ((-1 : ℝ) + (θ : ℂ) * I)‖
        ≤ ∫ θ in (-φ)..φ, ‖F ((-1 : ℝ) + (θ : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
      _ ≤ ∫ θ in (-φ)..φ, ‖num ((-1 : ℝ) + (θ : ℂ) * I)‖ / (x * (1 - Real.exp (-α))) := by
          refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
            hint_F.norm (hnorm_int.div_const _) fun θ _ ↦ ?_
          dsimp only [F]; rw [norm_div]
          refine div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hx_pos hvert_den) ?_
          have hnorm_e : ‖Complex.exp ((α : ℂ) * ((-1 : ℝ) + (θ : ℂ) * I))‖ = Real.exp (-α) := by
            rw [Complex.norm_exp]; simp [Complex.mul_re]
          have hrev := norm_sub_norm_le (x : ℂ) (Complex.exp ((α : ℂ) * ((-1 : ℝ) + (θ : ℂ) * I)))
          rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hx_pos.le, hnorm_e] at hrev
          have hle : x * (1 - Real.exp (-α)) ≤ x - Real.exp (-α) := by
            nlinarith [Real.exp_pos (-α)]
          exact hle.trans hrev
      _ = Iarc / (x * (1 - Real.exp (-α))) := intervalIntegral.integral_div _ _
  rw [hnorm_lhs, Complex.hankelLogPolarIntegral_def, norm_mul, norm_inv]
  have h2pi_norm : ‖(2 : ℂ) * (π : ℂ) * I‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
  rw [h2pi_norm]
  have htri : ‖(∫ u in Ioi (-1 : ℝ), F ((u : ℂ) + (φ : ℂ) * I)) -
      (∫ u in Ioi (-1 : ℝ), F ((u : ℂ) - (φ : ℂ) * I)) +
      I * ∫ θ in (-φ)..φ, F ((-1 : ℝ) + (θ : ℂ) * I)‖ ≤
      ((Ipos + Ineg) / Real.sin (α * φ) + Iarc / (1 - Real.exp (-α))) / x := by
    have h1 := norm_add_le
      ((∫ u in Ioi (-1 : ℝ), F ((u : ℂ) + (φ : ℂ) * I)) -
        (∫ u in Ioi (-1 : ℝ), F ((u : ℂ) - (φ : ℂ) * I)))
      (I * ∫ θ in (-φ)..φ, F ((-1 : ℝ) + (θ : ℂ) * I))
    have h2 := norm_sub_le
      (∫ u in Ioi (-1 : ℝ), F ((u : ℂ) + (φ : ℂ) * I))
      (∫ u in Ioi (-1 : ℝ), F ((u : ℂ) - (φ : ℂ) * I))
    have hIpos : ‖∫ u in Ioi (-1 : ℝ), F ((u : ℂ) + (φ : ℂ) * I)‖ ≤
        Ipos / (x * Real.sin (α * φ)) := by
      simpa [Ipos, num] using hbd_pos
    have hrew : (Ipos / (x * Real.sin (α * φ)) + Ineg / (x * Real.sin (α * φ))) +
        Iarc / (x * (1 - Real.exp (-α))) =
        ((Ipos + Ineg) / Real.sin (α * φ) + Iarc / (1 - Real.exp (-α))) / x := by
      field_simp [hx_pos.ne', hsin_pos.ne', hvert_den.ne']
    linarith
  calc (2 * π)⁻¹ * ‖_‖
      ≤ (2 * π)⁻¹ * (((Ipos + Ineg) / Real.sin (α * φ) + Iarc / (1 - Real.exp (-α))) / x) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = ((2 * π)⁻¹ * ((Ipos + Ineg) / Real.sin (α * φ) + Iarc / (1 - Real.exp (-α)))) / x := by
        ring
    _ ≤ C / x := div_le_div_of_nonneg_right (le_max_right _ _) hx_pos.le

/-- Positive-parameter Mittag-Leffler asymptotic: for $\alpha \in (0, 1]$ and $\lambda > 0$,
$E_\alpha(\lambda t^\alpha) = \frac{1}{\alpha}\exp(\lambda^{1/\alpha} t) + O(t^{-\alpha})$
as $t \to \infty$. -/
theorem lemma_ml_asymp_pos {α lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hlam : 0 < lam) :
    (fun t : ℝ ↦ Real.mittagLefflerOne α (lam * t ^ α) -
        α⁻¹ * Real.exp (lam ^ (1 / α) * t)) =O[atTop] (fun t : ℝ ↦ t ^ (-α)) ∧
      ∃ C > 0, ∃ T > 0, ∀ t ≥ T,
        |Real.mittagLefflerOne α (lam * t ^ α) - α⁻¹ * Real.exp (lam ^ (1 / α) * t)| ≤
          C * t ^ (-α) := by
  have hbound : ∃ C > 0, ∃ T > 0, ∀ t ≥ T,
      |Real.mittagLefflerOne α (lam * t ^ α) - α⁻¹ * Real.exp (lam ^ (1 / α) * t)| ≤
        C * t ^ (-α) := by
    rcases hα1.eq_or_lt with rfl | hα_lt
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun t ht ↦ ?_⟩
      simp only [Real.rpow_one, Real.mittagLefflerOne_one, div_one, inv_one, one_mul, sub_self,
        abs_zero, Real.rpow_neg_one]
      positivity
    · obtain ⟨C₀, hC₀, hbd⟩ := abs_mittagLefflerOne_sub_inv_mul_exp_le hα0 hα_lt
      let T : ℝ := max 1 (lam ^ (-(1 / α)))
      have hT : 0 < T := by positivity
      refine ⟨C₀ / lam, div_pos hC₀ hlam, T, hT, fun t ht ↦ ?_⟩
      have ht1 : 1 ≤ t := (le_max_left 1 _).trans ht
      have ht_pos : 0 < t := by positivity
      have hlam_ge : 1 ≤ lam * t ^ α := by
        have h1 : lam ^ (-(1 / α)) ≤ t := (le_max_right 1 _).trans ht
        have h2 : (lam ^ (-(1 / α))) ^ α ≤ t ^ α :=
          Real.rpow_le_rpow (by positivity) h1 hα0.le
        rw [← Real.rpow_mul hlam.le, neg_mul, one_div_mul_cancel hα0.ne',
          Real.rpow_neg_one] at h2
        calc (1 : ℝ) = lam * lam⁻¹ := (mul_inv_cancel₀ hlam.ne').symm
          _ ≤ lam * t ^ α := mul_le_mul_of_nonneg_left h2 hlam.le
      have hx_pow : (lam * t ^ α) ^ (1 / α) = lam ^ (1 / α) * t := by
        rw [Real.mul_rpow hlam.le (Real.rpow_nonneg ht_pos.le α),
          ← Real.rpow_mul ht_pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one]
      have hspec := hbd (lam * t ^ α) hlam_ge
      rw [hx_pow] at hspec
      refine hspec.trans_eq ?_
      rw [Real.rpow_neg ht_pos.le]
      ring
  obtain ⟨C, hC, T, hT, hbd⟩ := hbound
  refine ⟨Asymptotics.IsBigO.of_bound C ?_, ⟨C, hC, T, hT, hbd⟩⟩
  filter_upwards [eventually_ge_atTop (max T 1)] with t ht
  have htT : T ≤ t := (le_max_left T 1).trans ht
  have ht1 : 1 ≤ t := (le_max_right T 1).trans ht
  have ht_pos : 0 < t := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht_pos (-α))]
  exact hbd t htT

/-- Exponential divergence to $+\infty$ of $E_\alpha(\lambda t^\alpha)$ for
$\alpha \in (0, 1]$ and $\lambda > 0$. -/
theorem tendsto_mittagLefflerOne_pos_atTop {α lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (lam * t ^ α)) atTop atTop := by
  obtain ⟨_, C, _, T, _, hbd⟩ := lemma_ml_asymp_pos hα0 hα1 hlam
  have hexp : Tendsto (fun t : ℝ ↦ α⁻¹ * Real.exp (lam ^ (1 / α) * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (Real.rpow_pos_of_pos hlam _))).const_mul_atTop
      (inv_pos.mpr hα0)
  have hrem : Tendsto (fun t : ℝ ↦ C * t ^ (-α)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop hα0).const_mul C
  have hdiff : Tendsto (fun t : ℝ ↦ α⁻¹ * Real.exp (lam ^ (1 / α) * t) - C * t ^ (-α))
      atTop atTop :=
    (hexp.atTop_add hrem.neg).congr fun t ↦ (sub_eq_add_neg _ _).symm
  refine tendsto_atTop_mono' atTop ?_ hdiff
  filter_upwards [eventually_ge_atTop T] with t ht
  linarith [(abs_le.mp (hbd t ht)).1]

/-! ### Negative-Parameter Asymptotic and Case-1 Erratum ($\lambda < 0$) -/

/-- Sharp repaired negative-parameter asymptotic: for $\alpha \in (0, 1]$ and $\lambda < 0$,
$$E_\alpha(\lambda t^\alpha) = -\frac{1}{\lambda} \frac{t^{-\alpha}}{\Gamma(1 - \alpha)} +
  O(t^{-2\alpha}) \qquad (t \to \infty).$$ -/
theorem lemma_ml_asymp_neg_repaired {α lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hlam : lam < 0) :
    (fun t : ℝ ↦ Real.mittagLefflerOne α (lam * t ^ α) -
        (-lam⁻¹ * t ^ (-α) / Real.Gamma (1 - α))) =O[atTop] (fun t : ℝ ↦ t ^ (-2 * α)) ∧
      ∃ C > 0, ∀ t : ℝ, 0 < t →
        |Real.mittagLefflerOne α (lam * t ^ α) -
          (-lam⁻¹ * t ^ (-α) / Real.Gamma (1 - α))| ≤ C * t ^ (-2 * α) := by
  have hbound : ∃ C > 0, ∀ t : ℝ, 0 < t →
      |Real.mittagLefflerOne α (lam * t ^ α) -
        (-lam⁻¹ * t ^ (-α) / Real.Gamma (1 - α))| ≤ C * t ^ (-2 * α) := by
    rcases hα1.eq_or_lt with rfl | hα_lt
    · refine ⟨2 / lam ^ 2, div_pos zero_lt_two (sq_pos_of_neg hlam), fun t ht ↦ ?_⟩
      simp only [sub_self, Real.Gamma_zero, div_zero, sub_zero, Real.rpow_one,
        Real.mittagLefflerOne_one]
      have hu : 0 < (-lam) * t := mul_pos (neg_pos.mpr hlam) ht
      have hexp : ((-lam) * t) ^ 2 / 2 ≤ Real.exp ((-lam) * t) := by
        have hsum := Real.sum_le_exp_of_nonneg hu.le 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        linarith
      rw [abs_of_pos (Real.exp_pos _), show lam * t = -((-lam) * t) by ring, Real.exp_neg]
      have hinv : (Real.exp ((-lam) * t))⁻¹ ≤ 2 / ((-lam) * t) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hu)]
        calc (Real.exp ((-lam) * t))⁻¹ * ((-lam) * t) ^ 2
            ≤ (Real.exp ((-lam) * t))⁻¹ * (2 * Real.exp ((-lam) * t)) := by
              gcongr; linarith
          _ = 2 := by field_simp [(Real.exp_pos _).ne']
      refine hinv.trans_eq ?_
      rw [show ((-2 : ℝ) * 1) = (-2 : ℝ) by ring, Real.rpow_neg ht.le,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.rpow_natCast]
      ring
    · obtain ⟨C₀, hC₀, hbd⟩ := Real.exists_abs_mittagLeffler_one_neg_sub_le hα0 (by linarith)
      refine ⟨C₀ / lam ^ 2, div_pos hC₀ (sq_pos_of_neg hlam), fun t ht ↦ ?_⟩
      have hneg_lam : 0 < -lam := neg_pos.mpr hlam
      have hη : 0 < (-lam) * t ^ α := mul_pos hneg_lam (Real.rpow_pos_of_pos ht α)
      have hspec := hbd ((-lam) * t ^ α) hη
      rw [show -((-lam) * t ^ α) = lam * t ^ α by ring, ← Real.mittagLefflerOne_def] at hspec
      have hmain : (Real.Gamma (1 - α))⁻¹ / ((-lam) * t ^ α) =
          -lam⁻¹ * t ^ (-α) / Real.Gamma (1 - α) := by
        rw [Real.rpow_neg ht.le]
        field_simp [hlam.ne]
      rw [hmain] at hspec
      refine hspec.trans ?_
      have hden : ((-lam) * t ^ α) ^ 2 ≤ ((-lam) * t ^ α) * (1 + (-lam) * t ^ α) := by
        nlinarith [hη.le]
      have h1 : C₀ / (((-lam) * t ^ α) * (1 + (-lam) * t ^ α)) ≤ C₀ / ((-lam) * t ^ α) ^ 2 :=
        div_le_div_of_nonneg_left hC₀.le (sq_pos_of_pos hη) hden
      refine h1.trans_eq ?_
      rw [mul_pow, neg_sq, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le,
        Nat.cast_ofNat, show α * 2 = 2 * α by ring, div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg ht.le, show -(2 * α) = -2 * α by ring]
      ring
  obtain ⟨C, hC, hbd⟩ := hbound
  refine ⟨Asymptotics.IsBigO.of_bound C ?_, ⟨C, hC, hbd⟩⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht (-2 * α))]
  exact hbd t ht

/-- Pointwise refutation of the literal negative-parameter formula
$E_\alpha(\lambda t^\alpha) = -\lambda \frac{t^{-\alpha}}{\Gamma(1 - \alpha)} + O(t^{-2\alpha})$
for any $\alpha \in (0, 1)$ and $\lambda < 0$ with $\lambda \neq -1$ (the coefficient should be
$-\lambda^{-1}$, not $-\lambda$). -/
theorem lemma_ml_asymp_neg_literal_false_of_mem_Ioo {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : lam < 0) (hne : lam ≠ -1) :
    ¬ ((fun t : ℝ ↦ Real.mittagLefflerOne α (lam * t ^ α) -
        (-lam * t ^ (-α) / Real.Gamma (1 - α))) =O[atTop] (fun t : ℝ ↦ t ^ (-2 * α))) := by
  intro hlit
  have hrep := (lemma_ml_asymp_neg_repaired hα0 hα1.le hlam).1
  have hdiff := hrep.sub hlit
  have hcoef_ne : (lam⁻¹ - lam) / Real.Gamma (1 - α) ≠ 0 := by
    have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    refine div_ne_zero ?_ hG
    intro h0
    have hsq : lam ^ 2 = 1 := by
      have := congrArg (lam * ·) h0
      rw [mul_zero] at this
      field_simp [hlam.ne] at this
      linarith
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · linarith
    · exact hne rfl
  have hsim : (fun t : ℝ ↦
      (Real.mittagLefflerOne α (lam * t ^ α) - (-lam⁻¹ * t ^ (-α) / Real.Gamma (1 - α))) -
      (Real.mittagLefflerOne α (lam * t ^ α) - (-lam * t ^ (-α) / Real.Gamma (1 - α)))) =
      fun t : ℝ ↦ ((lam⁻¹ - lam) / Real.Gamma (1 - α)) * t ^ (-α) := by
    ext t; ring
  rw [hsim] at hdiff
  obtain ⟨C, hC_ev⟩ := hdiff.bound
  have htend_zero : Tendsto (fun t : ℝ ↦ |C| * t ^ (-α)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop hα0).const_mul |C|
  have hle_ev : ∀ᶠ t : ℝ in atTop,
      |(lam⁻¹ - lam) / Real.Gamma (1 - α)| ≤ |C| * t ^ (-α) := by
    filter_upwards [hC_ev, eventually_gt_atTop (0 : ℝ)] with t ht ht_pos
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ht_pos (-α)),
      abs_of_pos (Real.rpow_pos_of_pos ht_pos (-2 * α))] at ht
    have hpow : t ^ (-2 * α) = t ^ (-α) * t ^ (-α) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    rw [hpow] at ht
    have hC_le : C * (t ^ (-α) * t ^ (-α)) ≤ |C| * t ^ (-α) * t ^ (-α) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    exact le_of_mul_le_mul_right (ht.trans hC_le) (Real.rpow_pos_of_pos ht_pos (-α))
  have hle0 : |(lam⁻¹ - lam) / Real.Gamma (1 - α)| ≤ 0 :=
    ge_of_tendsto htend_zero hle_ev
  exact hcoef_ne (abs_nonpos_iff.mp hle0)

/-- Universally quantified refutation of the literal negative-parameter asymptotic formula
$E_\alpha(\lambda t^\alpha) = -\lambda \frac{t^{-\alpha}}{\Gamma(1 - \alpha)} + O(t^{-2\alpha})$
for $\alpha \in (0, 1]$ and $\lambda < 0$. -/
theorem lemma_ml_asymp_neg_literal_false :
    ¬ (∀ α ∈ Ioc (0 : ℝ) 1, ∀ lam : ℝ, lam < 0 →
      (fun t : ℝ ↦ Real.mittagLefflerOne α (lam * t ^ α) -
        (-lam * t ^ (-α) / Real.Gamma (1 - α))) =O[atTop] (fun t : ℝ ↦ t ^ (-2 * α))) := by
  intro h
  exact lemma_ml_asymp_neg_literal_false_of_mem_Ioo (α := 1 / 2) (lam := -2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (h (1 / 2) ⟨by norm_num, by norm_num⟩ (-2) (by norm_num))

/-- Algebraic decay to $0$ of $E_\alpha(\lambda t^\alpha)$ for $\alpha \in (0, 1]$ and
$\lambda < 0$. -/
theorem tendsto_mittagLefflerOne_neg_atTop_zero {α lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlam : lam < 0) :
    Tendsto (fun t : ℝ ↦ Real.mittagLefflerOne α (lam * t ^ α)) atTop (𝓝 0) := by
  obtain ⟨_, C, _, hbd⟩ := lemma_ml_asymp_neg_repaired hα0 hα1 hlam
  have hlead : Tendsto (fun t : ℝ ↦ -lam⁻¹ * t ^ (-α) / Real.Gamma (1 - α)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ (-lam⁻¹ / Real.Gamma (1 - α)) * t ^ (-α)) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_rpow_neg_atTop hα0).const_mul (-lam⁻¹ / Real.Gamma (1 - α))
    exact h0.congr fun t ↦ by ring
  have htail : Tendsto (fun t : ℝ ↦ C * t ^ (-2 * α)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * α)).const_mul C
  have hdiff : Tendsto (fun t : ℝ ↦
      Real.mittagLefflerOne α (lam * t ^ α) - (-lam⁻¹ * t ^ (-α) / Real.Gamma (1 - α)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    exact hbd t ht
  simpa using hdiff.add hlead

end Papers.arxiv_2110_13147
