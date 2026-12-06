module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Tail estimations for functions belonging to Grand Lebesgue Spaces builded on the set with
   infinite measure", arXiv:2110.02761, https://arxiv.org/abs/2110.02761. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_02761.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Section 1 Examples: Subgaussian Equivalence, Natural Generating Function, and Weibull Decay

This module formalizes the concrete examples and remarks of Section 1 (`Statement of problem.`)
of M. R. Formica, E. Ostrovsky, and L. Sirota, *Tail estimations for functions belonging to Grand
Lebesgue Spaces builded on the set with infinite measure*, `arXiv:2110.02761` (2021).

## Main declarations

* `Papers.arxiv_2110_02761.SubgaussianMomentBound`,
  `Papers.arxiv_2110_02761.SubgaussianTailBound`: polynomial-in-$p^{1/m}$ $L^p$-moment growth
  and stretched-exponential $O(\exp(-c t^m))$ tail decay (`\label{m condit}`,
  `\label{m tail estim}`).
* `Papers.arxiv_2110_02761.example_1_0_tail_of_moment`,
  `Papers.arxiv_2110_02761.example_1_0_moment_of_tail`,
  `Papers.arxiv_2110_02761.example_1_0_subgaussian_equiv`: Example 1.0 equivalence between
  subgaussian-type moment growth and tail decay on probability spaces and for
  $h(x) = h_0(x)\,\mathbf{1}_{[0,1]}(x)$ on $(\mathbb{R}, dx)$.
* `Papers.arxiv_2110_02761.naturalGenerating`,
  `Papers.arxiv_2110_02761.example_1_1_natural_generating`: Example 1.1 showing that the natural
  function $\psi_g(p) = \|g\|_p$ is a Grand Lebesgue Space generating function with
  $\|g\|_{G\psi_g} = 1$.
* `Papers.arxiv_2110_02761.weibullDecay`,
  `Papers.arxiv_2110_02761.sub_example_1_2_rpow_norm`,
  `Papers.arxiv_2110_02761.sub_example_1_2_exp_one`,
  `Papers.arxiv_2110_02761.sub_example_1_2_anti_subgaussian`: Sub-example 1.2 exact $L^p$-norm
  formulas for $g[c, \theta](x) = \exp(-c x^\theta)$ on $(0, \infty)$ and the specializations
  $g[1, 1](x) = e^{-x}$ and the anti-subgaussian $g[1, 2](x) = e^{-x^2}$.
* `Papers.arxiv_2110_02761.remark_1_2_weibull_limits`: Remark 1.2 showing that
  $\lim_{p \to \infty} \|g[c, \theta]\|_p^p = 0$ while
  $\inf_{p \in [1, \infty)} \|g[c, \theta]\|_p > 0$.

## Source correspondence

* `main.tex`, Section 1 (`Statement of problem.`, lines 179–276):
  Example 1.0 (`\label{m condit}`, `\label{m tail estim}`, lines 179–200), Example 1.1
  (`\label{natural function}`, lines 204–211), Sub-example 1.2 (`\label{anti subgaussian}`,
  `\label{mom anti sub}`, lines 215–263), and Remark 1.2 (lines 267–276).

## Formalization notes

In `main.tex` line 195 (`\label{m tail estim}`), the upper bound is printed without a
multiplicative prefactor $C \ge 1$ for small $t \ge 0$ (where $T[h](t) \le 1$ while
$\exp(-c t^m) < 1$ for $t > 0$) and without specifying $c(m) = (m e C_1^m)^{-1}$. Both
`SubgaussianTailBound` and `example_1_0_tail_of_moment` state the corrected inequality with
explicit prefactor $C = \exp(1 / m)$ and decay rate $c = (m e C_1^m)^{-1}$.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2110_02761

section Example1_0

/-- Subgaussian-type $L^p$-moment growth condition (`\label{m condit}` of `arXiv:2110.02761`):
$\|h\|_p \le C_1 p^{1/m}$ for all $p \in [1, \infty)$. -/
def SubgaussianMomentBound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : α → ℝ) (m C₁ : ℝ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → eLpNorm h (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C₁ * p ^ (1 / m))

lemma subgaussianMomentBound_def {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : α → ℝ) (m C₁ : ℝ) :
    SubgaussianMomentBound μ h m C₁ =
      (∀ p : ℝ, 1 ≤ p → eLpNorm h (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C₁ * p ^ (1 / m))) := by
  rfl

@[simp]
lemma subgaussianMomentBound_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : α → ℝ} {m C₁ : ℝ} :
    SubgaussianMomentBound μ h m C₁ ↔
      ∀ p : ℝ, 1 ≤ p → eLpNorm h (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C₁ * p ^ (1 / m)) := by
  exact Iff.rfl

/-- Stretched-exponential tail bound (`\label{m tail estim}` of `arXiv:2110.02761`, with
prefactor $C$): $T[h](t) \le C \exp(-c t^m)$ for all $t \ge 0$. -/
def SubgaussianTailBound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : α → ℝ) (m C c : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → tailMeasure μ h t ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ m))

lemma subgaussianTailBound_def {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : α → ℝ) (m C c : ℝ) :
    SubgaussianTailBound μ h m C c =
      (∀ t : ℝ, 0 ≤ t → tailMeasure μ h t ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ m))) := by
  rfl

@[simp]
lemma subgaussianTailBound_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : α → ℝ} {m C c : ℝ} :
    SubgaussianTailBound μ h m C c ↔
      ∀ t : ℝ, 0 ≤ t → tailMeasure μ h t ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ m)) := by
  exact Iff.rfl

private lemma subgaussianTailBound_of_moment_of_tail_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : α → ℝ} (htail_le : ∀ t : ℝ, 0 ≤ t → tailMeasure μ h t ≤ 1)
    {m C₁ : ℝ} (hm : 0 < m) (hC₁ : 0 < C₁)
    (hmom : SubgaussianMomentBound μ h m C₁) :
    SubgaussianTailBound μ h m (Real.exp (1 / m)) (1 / (m * Real.exp 1 * C₁ ^ m)) := by
  intro t ht
  set c : ℝ := 1 / (m * Real.exp 1 * C₁ ^ m)
  have hc_pos : 0 < c := by positivity
  by_cases hsmall : m * c * t ^ m ≤ 1
  · have hct : c * t ^ m ≤ 1 / m := by
      have hmul := mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr hm.le)
      have hsimp : m⁻¹ * (m * c * t ^ m) = c * t ^ m := by field_simp [hm.ne']
      rwa [hsimp, inv_mul_eq_div] at hmul
    have hexp_ge : 1 ≤ Real.exp (1 / m) * Real.exp (-c * t ^ m) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc
      tailMeasure μ h t ≤ 1 := htail_le t ht
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (Real.exp (1 / m) * Real.exp (-c * t ^ m)) :=
          ENNReal.ofReal_le_ofReal hexp_ge
  · push Not at hsmall
    have ht_pos : 0 < t := by
      rcases eq_or_lt_of_le ht with rfl | hpos
      · rw [Real.zero_rpow hm.ne', mul_zero] at hsmall
        linarith
      · exact hpos
    set p : ℝ := m * c * t ^ m
    have hp_gt_one : 1 < p := hsmall
    have hp_pos : 0 < p := lt_trans zero_lt_one hp_gt_one
    have hmarkov : ENNReal.ofReal t ^ p * tailMeasure μ h t ≤
        ENNReal.ofReal (C₁ * p ^ (1 / m)) ^ p :=
      le_trans (mul_rpow_tailMeasure_le_eLpNorm_rpow μ hp_pos t)
        (ENNReal.rpow_le_rpow (hmom p hp_gt_one.le) hp_pos.le)
    have hmom_pos : 0 < C₁ * p ^ (1 / m) := mul_pos hC₁ (Real.rpow_pos_of_pos hp_pos _)
    rw [ENNReal.ofReal_rpow_of_pos ht_pos, ENNReal.ofReal_rpow_of_pos hmom_pos, mul_comm] at hmarkov
    have htp_pos : 0 < t ^ p := Real.rpow_pos_of_pos ht_pos p
    have hdiv :
        tailMeasure μ h t ≤ ENNReal.ofReal ((C₁ * p ^ (1 / m)) ^ p) / ENNReal.ofReal (t ^ p) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr htp_pos).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr hmarkov
    rw [← ENNReal.ofReal_div_of_pos htp_pos] at hdiv
    have hp_eq : p = t ^ m / (Real.exp 1 * C₁ ^ m) := by
      dsimp [p, c]
      field_simp [hm.ne']
    have hp_rpow : p ^ (1 / m) = t / (Real.exp (1 / m) * C₁) := by
      rw [hp_eq, Real.div_rpow (Real.rpow_nonneg ht_pos.le m)
        (mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg hC₁.le m)),
        ← Real.rpow_mul ht_pos.le, mul_one_div_cancel hm.ne', Real.rpow_one,
        Real.mul_rpow (Real.exp_pos 1).le (Real.rpow_nonneg hC₁.le m),
        ← Real.rpow_mul hC₁.le, mul_one_div_cancel hm.ne', Real.rpow_one,
        ← Real.exp_mul, one_mul]
    have hratio : C₁ * p ^ (1 / m) / t = Real.exp (-(1 / m)) := by
      rw [hp_rpow, Real.exp_neg]
      have hexp_ne : Real.exp (1 / m) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [ht_pos.ne', hC₁.ne', hexp_ne]
    have hval : (C₁ * p ^ (1 / m)) ^ p / t ^ p = Real.exp (-c * t ^ m) := by
      rw [← Real.div_rpow hmom_pos.le ht_pos.le, hratio, ← Real.exp_mul]
      congr 1
      have hpm : p / m = c * t ^ m := by
        dsimp [p]
        field_simp [hm.ne']
      have hneg : -(1 / m) * p = -(p / m) := by ring
      linarith
    have hexp_le : Real.exp (-c * t ^ m) ≤ Real.exp (1 / m) * Real.exp (-c * t ^ m) := by
      have h1 : 1 ≤ Real.exp (1 / m) := Real.one_le_exp (one_div_nonneg.mpr hm.le)
      nlinarith [Real.exp_pos (-c * t ^ m)]
    rw [hval] at hdiv
    exact le_trans hdiv (ENNReal.ofReal_le_ofReal hexp_le)

/-- Example 1.0 (`(m condit) \Rightarrow (m tail estim)`): on any space with $\mu(X) \le 1$,
subgaussian-type moment growth $\|h\|_p \le C_1 p^{1/m}$ ($p \ge 1$) implies the stretched
exponential tail bound $T[h](t) \le \exp(1 / m) \exp(-c t^m)$ for all $t \ge 0$ with
$c = (m e C_1^m)^{-1}$. -/
theorem example_1_0_tail_of_moment {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : μ univ ≤ 1) {h : α → ℝ} {m C₁ : ℝ} (hm : 0 < m) (hC₁ : 0 < C₁)
    (hmom : SubgaussianMomentBound μ h m C₁) :
    SubgaussianTailBound μ h m (Real.exp (1 / m)) (1 / (m * Real.exp 1 * C₁ ^ m)) :=
  subgaussianTailBound_of_moment_of_tail_le_one
    (fun t _ ↦ le_trans (tailMeasure_le_univ μ h t) hμ) hm hC₁ hmom

private lemma gamma_le_one_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (1 : ℝ) 2) :
    Real.Gamma u ≤ 1 := by
  have hu_eq : u = (2 - u) • (1 : ℝ) + (u - 1) • (2 : ℝ) := by
    simp only [smul_eq_mul]
    ring
  have hconv := Real.convexOn_Gamma.2 (by norm_num : (1 : ℝ) ∈ Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Ioi 0) (by linarith [hu.2] : 0 ≤ 2 - u)
    (by linarith [hu.1] : 0 ≤ u - 1) (by ring : (2 - u) + (u - 1) = 1)
  rw [← hu_eq, smul_eq_mul, smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
  linarith

private lemma gamma_add_one_le_max_rpow_of_nat (n : ℕ) :
    ∀ x : ℝ, (n : ℝ) < x → x ≤ (n : ℝ) + 1 → Real.Gamma (x + 1) ≤ (max 1 x) ^ x := by
  induction n with
  | zero =>
    intro x hx0 hx1
    simp only [Nat.cast_zero, zero_add] at hx0 hx1
    have hle : Real.Gamma (x + 1) ≤ 1 := gamma_le_one_of_mem_Icc ⟨by linarith, by linarith⟩
    rw [max_eq_left hx1, Real.one_rpow]
    exact hle
  | succ n ih =>
    intro x hxn hxn1
    push_cast at hxn hxn1
    have hy0 : (n : ℝ) < x - 1 := by linarith
    have hy1 : x - 1 ≤ (n : ℝ) + 1 := by linarith
    have hy_pos : 0 < x - 1 := lt_of_le_of_lt (Nat.cast_nonneg n) hy0
    have hx_gt_one : 1 < x := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt_one
    have hrec : Real.Gamma (x + 1) = x * Real.Gamma ((x - 1) + 1) := by
      have hsub : x - 1 + 1 = x := by ring
      rw [hsub]
      exact Real.Gamma_add_one hx_pos.ne'
    have hih := ih (x - 1) hy0 hy1
    have hmax_y_le : max 1 (x - 1) ≤ x := max_le hx_gt_one.le (by linarith)
    have hrpow_le : (max 1 (x - 1)) ^ (x - 1) ≤ x ^ (x - 1) :=
      Real.rpow_le_rpow (lt_of_lt_of_le zero_lt_one (le_max_left 1 (x - 1))).le
        hmax_y_le hy_pos.le
    rw [hrec, max_eq_right hx_gt_one.le]
    calc
      x * Real.Gamma ((x - 1) + 1) ≤ x * (max 1 (x - 1)) ^ (x - 1) :=
        mul_le_mul_of_nonneg_left hih hx_pos.le
      _ ≤ x * x ^ (x - 1) := mul_le_mul_of_nonneg_left hrpow_le hx_pos.le
      _ = x ^ (1 : ℝ) * x ^ (x - 1) := by rw [Real.rpow_one]
      _ = x ^ (1 + (x - 1)) := (Real.rpow_add hx_pos 1 (x - 1)).symm
      _ = x ^ x := by ring_nf

private lemma gamma_add_one_le_max_rpow {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1) ≤ (max 1 x) ^ x := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  have hex : ∃ k : ℕ, (k : ℝ) < x ∧ x ≤ (k : ℝ) + 1 := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero] at hn
      linarith
    | succ n ih =>
      by_cases hx_le : x ≤ (n : ℝ)
      · rcases eq_or_lt_of_le hx_le with rfl | hlt
        · cases n with
          | zero =>
            simp only [Nat.cast_zero, lt_self_iff_false] at hx
          | succ m =>
            refine ⟨m, ?_, ?_⟩ <;> push_cast <;> linarith
        · exact ih hlt
      · push Not at hx_le
        refine ⟨n, hx_le, ?_⟩
        push_cast at hn
        exact hn.le
  obtain ⟨k, hk1, hk2⟩ := hex
  exact gamma_add_one_le_max_rpow_of_nat k x hk1 hk2

/-- Example 1.0 (`(m tail estim) \Rightarrow (m condit)`): a stretched-exponential tail bound
$T[h](t) \le C \exp(-c t^m)$ for all $t \ge 0$ implies polynomial-in-$p^{1/m}$ $L^p$-moment growth
$\|h\|_p \le C_1 p^{1/m}$ for all $p \in [1, \infty)$ for an explicit constant $C_1 > 0$. -/
theorem example_1_0_moment_of_tail {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : α → ℝ} {m C c : ℝ} (hm : 0 < m) (hC : 0 < C) (hc : 0 < c)
    (hh : AEMeasurable h μ) (htail : SubgaussianTailBound μ h m C c) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ SubgaussianMomentBound μ h m C₁ := by
  set M₁ : ℝ := max 1 (1 / m)
  have hM₁_ge_one : 1 ≤ M₁ := le_max_left 1 (1 / m)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM₁_ge_one
  set MC : ℝ := max 1 C
  have hMC_ge_one : 1 ≤ MC := le_max_left 1 C
  have hMC_pos : 0 < MC := lt_of_lt_of_le zero_lt_one hMC_ge_one
  set C₁ : ℝ := MC * c ^ (-(1 / m)) * M₁ ^ (1 / m)
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁_pos, ?_⟩
  intro p hp1
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hlayer := eLpNorm_rpow_eq_lintegral_tailMeasure μ hh hp_pos
  have hint_on :
      IntegrableOn (fun t : ℝ ↦ C * (t ^ (p - 1) * Real.exp (-c * t ^ m))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) hm hc).const_mul C
  have hle_lint :
      ∫⁻ t in Ioi (0 : ℝ), tailMeasure μ h t * ENNReal.ofReal (t ^ (p - 1)) ≤
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (C * (t ^ (p - 1) * Real.exp (-c * t ^ m))) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := ht
    calc
      tailMeasure μ h t * ENNReal.ofReal (t ^ (p - 1))
        ≤ ENNReal.ofReal (C * Real.exp (-c * t ^ m)) * ENNReal.ofReal (t ^ (p - 1)) :=
          mul_le_mul_left (htail t ht_pos.le) _
      _ = ENNReal.ofReal (C * (t ^ (p - 1) * Real.exp (-c * t ^ m))) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hC.le (Real.exp_pos _).le)]
          congr 1
          ring
  have hnonneg_ae :
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ C * (t ^ (p - 1) * Real.exp (-c * t ^ m)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnonneg_ae,
    MeasureTheory.integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow hm (by linarith) hc] at hle_lint
  have hpow_le : eLpNorm h (ENNReal.ofReal p) μ ^ p ≤
      ENNReal.ofReal (C * c ^ (-p / m) * Real.Gamma (p / m + 1)) := by
    rw [hlayer]
    refine le_trans (mul_le_mul_right hle_lint _) ?_
    rw [← ENNReal.ofReal_mul hp_pos.le]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hpm : (p - 1 + 1) / m = p / m := by ring
    have hnpm : -(p - 1 + 1) / m = -p / m := by ring
    rw [hpm, hnpm, Real.Gamma_add_one (div_pos hp_pos hm).ne']
    ring
  have hMC_le : MC ≤ MC ^ p := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hMC_ge_one hp1
  have hC_le : C ≤ MC ^ p := le_trans (le_max_right 1 C) hMC_le
  have hc_eq : c ^ (-p / m) = (c ^ (-(1 / m))) ^ p := by
    rw [← Real.rpow_mul hc.le]
    congr 1
    ring
  have hmax_le : max 1 (p / m) ≤ M₁ * p := by
    refine max_le ?_ ?_
    · nlinarith
    · have hm_le : 1 / m ≤ M₁ := le_max_right 1 (1 / m)
      have hdiv_eq : p / m = (1 / m) * p := by ring
      rw [hdiv_eq]
      exact mul_le_mul_of_nonneg_right hm_le hp_pos.le
  have hgam_le : Real.Gamma (p / m + 1) ≤ (M₁ ^ (1 / m) * p ^ (1 / m)) ^ p := by
    calc
      Real.Gamma (p / m + 1) ≤ (max 1 (p / m)) ^ (p / m) :=
        gamma_add_one_le_max_rpow (div_pos hp_pos hm)
      _ ≤ (M₁ * p) ^ (p / m) :=
          Real.rpow_le_rpow (lt_of_lt_of_le zero_lt_one (le_max_left 1 (p / m))).le
            hmax_le (div_pos hp_pos hm).le
      _ = ((M₁ * p) ^ (1 / m)) ^ p := by
          rw [← Real.rpow_mul (mul_nonneg hM₁_pos.le hp_pos.le)]
          congr 1
          ring
      _ = (M₁ ^ (1 / m) * p ^ (1 / m)) ^ p := by
          rw [Real.mul_rpow hM₁_pos.le hp_pos.le]
  have hreal_le : C * c ^ (-p / m) * Real.Gamma (p / m + 1) ≤ (C₁ * p ^ (1 / m)) ^ p := by
    have hprod :
        C * c ^ (-p / m) * Real.Gamma (p / m + 1) ≤
          MC ^ p * (c ^ (-(1 / m))) ^ p * (M₁ ^ (1 / m) * p ^ (1 / m)) ^ p := by
      refine mul_le_mul ?_ hgam_le (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
      rw [hc_eq]
      exact mul_le_mul_of_nonneg_right hC_le (by positivity)
    refine le_trans hprod (le_of_eq ?_)
    dsimp [C₁]
    rw [Real.mul_rpow (x := MC * c ^ (-(1 / m)) * M₁ ^ (1 / m)) (y := p ^ (1 / m))
        (by positivity) (by positivity),
      Real.mul_rpow (x := MC * c ^ (-(1 / m))) (y := M₁ ^ (1 / m))
        (by positivity) (by positivity),
      Real.mul_rpow (x := MC) (y := c ^ (-(1 / m))) (by positivity) (by positivity),
      Real.mul_rpow (x := M₁ ^ (1 / m)) (y := p ^ (1 / m)) (by positivity) (by positivity)]
    ring
  have heLp_rpow :
      eLpNorm h (ENNReal.ofReal p) μ ^ p ≤ ENNReal.ofReal (C₁ * p ^ (1 / m)) ^ p := by
    rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
    exact le_trans hpow_le (ENNReal.ofReal_le_ofReal hreal_le)
  have hroot := ENNReal.rpow_le_rpow heLp_rpow (one_div_nonneg.mpr hp_pos.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hroot

private lemma tailMeasure_mul_indicator_Icc_le_one (h₀ : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    tailMeasure volume (fun x : ℝ ↦ h₀ x * (Icc (0 : ℝ) 1).indicator 1 x) t ≤ 1 := by
  have hsub : {x : ℝ | t < |h₀ x * (Icc (0 : ℝ) 1).indicator 1 x|} ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    by_contra hx_not
    rw [indicator_of_notMem hx_not, mul_zero, abs_zero] at hx
    linarith
  rw [tailMeasure_def]
  calc
    volume {x : ℝ | t < |h₀ x * (Icc (0 : ℝ) 1).indicator 1 x|}
      ≤ volume (Icc (0 : ℝ) 1) := measure_mono hsub
    _ = 1 := by simp [Real.volume_Icc]

/-- Example 1.0 (full equivalence on $(\mathbb{R}, dx)$ for $h(x) = h_0(x)\,\mathbf{1}_{[0,1]}(x)$):
for $m > 0$, polynomial-in-$p^{1/m}$ $L^p$-moment growth $\|h\|_p \le C_1 p^{1/m}$ ($p \ge 1$) is
equivalent to stretched-exponential tail decay $T[h](t) \le C \exp(-c t^m)$ ($t \ge 0$). -/
theorem example_1_0_subgaussian_equiv {h₀ : ℝ → ℝ} (hh₀ : AEMeasurable h₀ volume)
    {m : ℝ} (hm : 0 < m) :
    (∃ C₁ : ℝ, 0 < C₁ ∧
      SubgaussianMomentBound volume (fun x : ℝ ↦ h₀ x * (Icc (0 : ℝ) 1).indicator 1 x) m C₁) ↔
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      SubgaussianTailBound volume (fun x : ℝ ↦ h₀ x * (Icc (0 : ℝ) 1).indicator 1 x) m C c) := by
  let h : ℝ → ℝ := fun x : ℝ ↦ h₀ x * (Icc (0 : ℝ) 1).indicator 1 x
  have hh_meas : AEMeasurable h volume :=
    hh₀.mul (measurable_const.indicator measurableSet_Icc).aemeasurable
  constructor
  · rintro ⟨C₁, hC₁, hmom⟩
    exact ⟨Real.exp (1 / m), 1 / (m * Real.exp 1 * C₁ ^ m), Real.exp_pos _, by positivity,
      subgaussianTailBound_of_moment_of_tail_le_one
        (fun t ht ↦ tailMeasure_mul_indicator_Icc_le_one h₀ ht) hm hC₁ hmom⟩
  · rintro ⟨C, c, hC, hc, htail⟩
    exact example_1_0_moment_of_tail hm hC hc hh_meas htail

end Example1_0

section Example1_1

/-- The natural function $\psi_g(p) = \|g\|_p$ associated with a measurable function $g$
(`\label{natural function}` of `arXiv:2110.02761`). -/
noncomputable def naturalGenerating {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (p : ℝ) : ℝ :=
  lpNorm g (ENNReal.ofReal p) μ

lemma naturalGenerating_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℝ) :
    naturalGenerating μ g = fun p ↦ lpNorm g (ENNReal.ofReal p) μ := by
  rfl

@[simp]
lemma naturalGenerating_apply {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (p : ℝ) :
    naturalGenerating μ g p = lpNorm g (ENNReal.ofReal p) μ := by
  rfl

/-- Example 1.1 (`\label{natural function}`): if $1 \le a < b \le \infty$ and $g$ has finite
nonzero $L^p$ norms on $(a, b)$, then the natural function $\psi_g(p) = \|g\|_p$ is a Grand
Lebesgue Space generating function on $(a, b)$ and $\|g\|_{G\psi_g} = 1$. -/
theorem example_1_1_natural_generating {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {a : ℝ} {b : ℝ≥0∞} (ha : 1 ≤ a) (hab : ENNReal.ofReal a < b)
    {g : α → ℝ}
    (hg : ∀ p ∈ glsSupp a b,
      0 < lpNorm g (ENNReal.ofReal p) μ ∧ eLpNorm g (ENNReal.ofReal p) μ ≠ ∞) :
    IsGLSGenerating a b (naturalGenerating μ g) ∧
      glsNorm μ a b (naturalGenerating μ g) g = 1 := by
  have ha0 : 0 ≤ a := le_trans zero_le_one ha
  have hg_ne_zero : ∀ p ∈ glsSupp a b, eLpNorm g (ENNReal.ofReal p) μ ≠ 0 := by
    intro p hp hzero
    have hpos := (hg p hp).1
    change 0 < (eLpNorm g (ENNReal.ofReal p) μ).toReal at hpos
    rw [hzero, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have hgen : IsGLSGenerating a b (naturalGenerating μ g) := by
    rw [isGLSGenerating_iff]
    refine ⟨ha0, hab, fun p hp ↦ (hg p hp).1, ?_⟩
    obtain ⟨p₀, hp₀⟩ := glsSupp_nonempty ha0 hab
    have hp₀_gt_one : 1 < p₀ := lt_of_le_of_lt ha hp₀.1
    have hp₀_pos : 0 < p₀ := lt_trans zero_lt_one hp₀_gt_one
    have hex_tail : ∃ n : ℕ, tailMeasure μ g (1 / ((n : ℝ) + 1)) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : {x : α | 0 < |g x|} ⊆ ⋃ n : ℕ, {x : α | 1 / ((n : ℝ) + 1) < |g x|} := by
        intro x hx
        simp only [mem_ofPred_eq, mem_iUnion] at hx ⊢
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
        exact ⟨n, hn⟩
      have hnull : μ {x : α | 0 < |g x|} = 0 :=
        measure_mono_null hsub (measure_iUnion_null fun n ↦ hall n)
      have hae_zero : g =ᵐ[μ] 0 := by
        rw [Filter.EventuallyEq, ae_iff]
        convert hnull using 2
        ext x
        simp [abs_pos]
      have heLp_zero : eLpNorm g (ENNReal.ofReal p₀) μ = 0 := by
        rw [eLpNorm_congr_ae hae_zero, eLpNorm_zero]
      exact hg_ne_zero p₀ hp₀ heLp_zero
    obtain ⟨n, hn_ne⟩ := hex_tail
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    have htail_ne_top : tailMeasure μ g ε ≠ ∞ := by
      have hmarkov := mul_rpow_tailMeasure_le_eLpNorm_rpow (f := g) μ hp₀_pos ε
      have heLp_top : eLpNorm g (ENNReal.ofReal p₀) μ ^ p₀ < ∞ :=
        ENNReal.rpow_lt_top_of_nonneg hp₀_pos.le (hg p₀ hp₀).2
      have hprod_lt : ENNReal.ofReal ε ^ p₀ * tailMeasure μ g ε < ∞ :=
        lt_of_le_of_lt hmarkov heLp_top
      have hε_pow_ne : ENNReal.ofReal ε ^ p₀ ≠ 0 := by
        rw [ENNReal.ofReal_rpow_of_pos hε_pos]
        exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε_pos p₀)).ne'
      intro htop
      rw [htop, ENNReal.mul_top hε_pow_ne] at hprod_lt
      exact lt_irrefl ∞ hprod_lt
    set M : ℝ := (tailMeasure μ g ε).toReal
    have hM_pos : 0 < M := ENNReal.toReal_pos hn_ne htail_ne_top
    refine ⟨ε * min 1 M, by positivity, ?_⟩
    intro p hp
    have hp1 : 1 ≤ p := (lt_of_le_of_lt ha hp.1).le
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
    have hmarkov := mul_rpow_tailMeasure_le_eLpNorm_rpow (f := g) μ hp_pos ε
    rw [ENNReal.ofReal_rpow_of_pos hε_pos] at hmarkov
    have hreal_markov : ε ^ p * M ≤ lpNorm g (ENNReal.ofReal p) μ ^ p := by
      have htoReal := ENNReal.toReal_mono
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le (hg p hp).2) hmarkov
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hε_pos.le p),
        ← ENNReal.toReal_rpow] at htoReal
      exact htoReal
    have hrpow_le : ε * M ^ (1 / p) ≤ lpNorm g (ENNReal.ofReal p) μ := by
      have hroot := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hε_pos.le p) hM_pos.le)
        hreal_markov (one_div_nonneg.mpr hp_pos.le)
      rw [Real.mul_rpow (Real.rpow_nonneg hε_pos.le p) hM_pos.le,
        ← Real.rpow_mul hε_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (lpNorm_nonneg ..), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hroot
      exact hroot
    have hmin_le : min 1 M ≤ M ^ (1 / p) := by
      rcases le_total 1 M with h1M | hM1
      · rw [min_eq_left h1M]
        simpa [Real.one_rpow] using
          Real.rpow_le_rpow zero_le_one h1M (one_div_nonneg.mpr hp_pos.le)
      · rw [min_eq_right hM1]
        have h1p : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hM_pos hM1 h1p
    calc
      ε * min 1 M ≤ ε * M ^ (1 / p) := mul_le_mul_of_nonneg_left hmin_le hε_pos.le
      _ ≤ naturalGenerating μ g p := hrpow_le
  have hnorm : glsNorm μ a b (naturalGenerating μ g) g = 1 := by
    rw [glsNorm_def, naturalGenerating_def,
      glsENorm_natural_eq_one ha0 hab fun p hp ↦ ⟨hg_ne_zero p hp, (hg p hp).2⟩,
      ENNReal.toReal_one]
  exact ⟨hgen, hnorm⟩

end Example1_1

section SubExample1_2

/-- The Weibull-type exponential decay function $g[c, \theta](x) = \exp(-c x^\theta)$ on
$(0, \infty)$ (extended by $0$ on $(-\infty, 0]$), from Sub-example 1.2 of `arXiv:2110.02761`. -/
noncomputable def weibullDecay (c θ x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-c * x ^ θ) else 0

lemma weibullDecay_def (c θ : ℝ) :
    weibullDecay c θ = fun x ↦ if 0 < x then Real.exp (-c * x ^ θ) else 0 := by
  rfl

@[simp]
lemma weibullDecay_apply_pos (c θ : ℝ) {x : ℝ} (hx : 0 < x) :
    weibullDecay c θ x = Real.exp (-c * x ^ θ) := by
  rw [weibullDecay, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp]
lemma weibullDecay_apply_nonpos (c θ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    weibullDecay c θ x = 0 := by
  rw [weibullDecay, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

private lemma measurable_weibullDecay (c θ : ℝ) : Measurable (weibullDecay c θ) := by
  rw [weibullDecay_def]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma integrableOn_abs_weibullDecay_rpow {c θ p : ℝ} (hc : 0 < c) (hθ : 0 < θ)
    (hp : 0 < p) :
    IntegrableOn (fun x : ℝ ↦ |weibullDecay c θ x| ^ p) (Ioi 0) := by
  have hcongr : EqOn (fun x : ℝ ↦ |weibullDecay c θ x| ^ p)
      (fun x : ℝ ↦ x ^ (0 : ℝ) * Real.exp (-(c * p) * x ^ θ)) (Ioi 0) := by
    intro x hx
    have hx_pos : 0 < x := hx
    dsimp only
    rw [weibullDecay_apply_pos c θ hx_pos, abs_of_pos (Real.exp_pos _), ← Real.exp_mul,
      Real.rpow_zero, one_mul]
    congr 1
    ring
  exact (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 0) hθ
    (mul_pos hc hp)).congr_fun hcongr.symm measurableSet_Ioi

/-- Sub-example 1.2 (integral moment identity): for $c > 0$, $\theta > 0$, and $p > 0$,
$\int_0^\infty |g[c, \theta](x)|^p\,dx =
\theta^{-1} c^{-1/\theta} p^{-1/\theta} \Gamma(1/\theta)$. -/
theorem sub_example_1_2_integral_rpow {c θ p : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hp : 0 < p) :
    ∫ x in Ioi (0 : ℝ), |weibullDecay c θ x| ^ p =
      θ⁻¹ * c ^ (-1 / θ) * p ^ (-1 / θ) * Real.Gamma (1 / θ) := by
  have hcongr : EqOn (fun x : ℝ ↦ |weibullDecay c θ x| ^ p)
      (fun x : ℝ ↦ Real.exp (-(c * p) * x ^ θ)) (Ioi 0) := by
    intro x hx
    have hx_pos : 0 < x := hx
    dsimp only
    rw [weibullDecay_apply_pos c θ hx_pos, abs_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_exp_neg_mul_rpow hθ (mul_pos hc hp),
    Real.Gamma_add_one (one_div_pos.mpr hθ).ne',
    Real.mul_rpow hc.le hp.le, one_div]
  ring

/-- Sub-example 1.2 ($L^p$-norm formula): for $c > 0$, $\theta > 0$, and $p > 0$,
$\|g[c, \theta]\|_{L^p(0,\infty)} = \theta^{-1/p} (c p)^{-1/(p\theta)} \Gamma(1/\theta)^{1/p}$. -/
theorem sub_example_1_2_lpNorm {c θ p : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hp : 0 < p) :
    lpNorm (weibullDecay c θ) (ENNReal.ofReal p) ((volume : Measure ℝ).restrict (Ioi 0)) =
      θ ^ (-1 / p) * (c * p) ^ (-1 / (p * θ)) * Real.Gamma (1 / θ) ^ (1 / p) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (weibullDecay c θ) μ :=
    (measurable_weibullDecay c θ).aestronglyMeasurable
  have hint := integrableOn_abs_weibullDecay_rpow hc hθ hp
  have hcongr :
      ∫⁻ x in Ioi (0 : ℝ), ‖weibullDecay c θ x‖ₑ ^ p =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (|weibullDecay c θ x| ^ p) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have heLp_eq :
      eLpNorm (weibullDecay c θ) (ENNReal.ofReal p) μ =
        ENNReal.ofReal ((∫ x in Ioi (0 : ℝ), |weibullDecay c θ x| ^ p) ^ (1 / p)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hmeas, ENNReal.toReal_ofReal hp.le,
      hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) p),
      ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg measurableSet_Ioi
        fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (one_div_nonneg.mpr hp.le)]
  change (eLpNorm (weibullDecay c θ) (ENNReal.ofReal p) μ).toReal = _
  rw [heLp_eq, ENNReal.toReal_ofReal
    (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioi
      fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (1 / p)),
    sub_example_1_2_integral_rpow hc hθ hp]
  have hgam_pos : 0 < Real.Gamma (1 / θ) := Real.Gamma_pos_of_pos (one_div_pos.mpr hθ)
  have hcp_eq : c ^ (-1 / θ) * p ^ (-1 / θ) = (c * p) ^ (-1 / θ) :=
    (Real.mul_rpow hc.le hp.le).symm
  have hprod_eq :
      θ⁻¹ * c ^ (-1 / θ) * p ^ (-1 / θ) * Real.Gamma (1 / θ) =
        θ⁻¹ * (c * p) ^ (-1 / θ) * Real.Gamma (1 / θ) := by
    rw [← hcp_eq]
    ring
  rw [hprod_eq, Real.mul_rpow (by positivity) hgam_pos.le,
    Real.mul_rpow (inv_nonneg.mpr hθ.le) (by positivity),
    ← Real.rpow_neg_one θ, ← Real.rpow_mul hθ.le,
    ← Real.rpow_mul (mul_nonneg hc.le hp.le)]
  congr 1
  congr 1
  · congr 1
    ring
  · congr 1
    field_simp [hp.ne', hθ.ne']

/-- Sub-example 1.2 (combined $L^p$-moment and $L^p$-norm formulas for $g[c, \theta](x) =
\exp(-c x^\theta)$ on $(0, \infty)$). -/
theorem sub_example_1_2_rpow_norm {c θ p : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hp : 0 < p) :
    (∫ x in Ioi (0 : ℝ), |weibullDecay c θ x| ^ p =
      θ⁻¹ * c ^ (-1 / θ) * p ^ (-1 / θ) * Real.Gamma (1 / θ)) ∧
    lpNorm (weibullDecay c θ) (ENNReal.ofReal p) ((volume : Measure ℝ).restrict (Ioi 0)) =
      θ ^ (-1 / p) * (c * p) ^ (-1 / (p * θ)) * Real.Gamma (1 / θ) ^ (1 / p) :=
  ⟨sub_example_1_2_integral_rpow hc hθ hp, sub_example_1_2_lpNorm hc hθ hp⟩

/-- Sub-example 1.2 (exponential specialization $c = \theta = 1$): for $g[1, 1](x) = e^{-x}$ on
$(0, \infty)$, $\|g[1, 1]\|_{L^p(0,\infty)} = p^{-1/p}$ for all $p > 0$. -/
theorem sub_example_1_2_exp_one {p : ℝ} (hp : 0 < p) :
    lpNorm (weibullDecay 1 1) (ENNReal.ofReal p) ((volume : Measure ℝ).restrict (Ioi 0)) =
      p ^ (-1 / p) := by
  rw [sub_example_1_2_lpNorm zero_lt_one zero_lt_one hp]
  simp [Real.Gamma_one]

/-- Sub-example 1.2 (anti-subgaussian specialization $c = 1, \theta = 2$, `\label{anti subgaussian}`
and `\label{mom anti sub}`): for $g[1, 2](x) = e^{-x^2}$ on $(0, \infty)$,
$\int_0^\infty |g[1, 2](x)|^p\,dx = \frac{1}{2} \pi^{1/2} p^{-1/2}$ for all $p > 0$. -/
theorem sub_example_1_2_anti_subgaussian {p : ℝ} (hp : 0 < p) :
    ∫ x in Ioi (0 : ℝ), |weibullDecay 1 2 x| ^ p =
      (1 / 2 : ℝ) * Real.pi ^ (1 / 2 : ℝ) * p ^ (-1 / 2 : ℝ) := by
  rw [sub_example_1_2_integral_rpow zero_lt_one zero_lt_two hp, Real.Gamma_one_half_eq,
    Real.sqrt_eq_rpow]
  norm_num
  ring

/-- Remark 1.2: for every $c > 0$ and $\theta > 0$, the $L^p$-powers of $g[c, \theta]$ vanish as
$p \to \infty$ ($\lim_{p \to \infty} \|g[c, \theta]\|_p^p = 0$), whereas the $L^p$ norms remain
uniformly bounded away from zero on $[1, \infty)$
($\inf_{p \in [1, \infty)} \|g[c, \theta]\|_p > 0$). -/
theorem remark_1_2_weibull_limits {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    Tendsto (fun p : ℝ ↦ ∫ x in Ioi (0 : ℝ), |weibullDecay c θ x| ^ p) atTop (𝓝 0) ∧
      ∃ δ : ℝ, 0 < δ ∧
        ∀ p : ℝ, 1 ≤ p →
          δ ≤ lpNorm (weibullDecay c θ) (ENNReal.ofReal p)
            ((volume : Measure ℝ).restrict (Ioi 0)) := by
  constructor
  · have hev :
        (fun p : ℝ ↦ ∫ x in Ioi (0 : ℝ), |weibullDecay c θ x| ^ p) =ᶠ[atTop]
          fun p : ℝ ↦ (θ⁻¹ * c ^ (-θ⁻¹) * Real.Gamma θ⁻¹) * p ^ (-θ⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
      rw [sub_example_1_2_integral_rpow hc hθ hp, neg_div, one_div]
      ring
    rw [tendsto_congr' hev]
    have hlim := (tendsto_rpow_neg_atTop (one_div_pos.mpr hθ)).const_mul
      (θ⁻¹ * c ^ (-θ⁻¹) * Real.Gamma θ⁻¹)
    simp only [one_div] at hlim
    simpa only [mul_zero] using hlim
  · have hgam_pos : 0 < Real.Gamma (1 / θ) := Real.Gamma_pos_of_pos (one_div_pos.mpr hθ)
    set δ : ℝ :=
      min 1 θ⁻¹ * min 1 (c ^ (-1 / θ)) * (Real.exp (-1)) ^ (1 / θ) * min 1 (Real.Gamma (1 / θ))
    refine ⟨δ, by positivity, ?_⟩
    intro p hp1
    have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
    have hdiv_le : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1
    have hdiv_nonneg : 0 ≤ 1 / p := one_div_nonneg.mpr hp_pos.le
    rw [sub_example_1_2_lpNorm hc hθ hp_pos]
    have hθ_ge : min 1 θ⁻¹ ≤ θ ^ (-1 / p) := by
      have hrewrite : θ ^ (-1 / p) = (θ⁻¹) ^ (1 / p) := by
        rw [← Real.rpow_neg_one θ, ← Real.rpow_mul hθ.le]
        congr 1
        ring
      rw [hrewrite]
      rcases le_total 1 θ⁻¹ with h1 | h2
      · rw [min_eq_left h1]
        simpa [Real.one_rpow] using Real.rpow_le_rpow zero_le_one h1 hdiv_nonneg
      · rw [min_eq_right h2]
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hθ) h2 hdiv_le
    have hc_ge : min 1 (c ^ (-1 / θ)) ≤ (c ^ (-1 / θ)) ^ (1 / p) := by
      rcases le_total 1 (c ^ (-1 / θ)) with h1 | h2
      · rw [min_eq_left h1]
        simpa [Real.one_rpow] using Real.rpow_le_rpow zero_le_one h1 hdiv_nonneg
      · rw [min_eq_right h2]
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by positivity) h2 hdiv_le
    have hp_ge : (Real.exp (-1)) ^ (1 / θ) ≤ (p ^ (-1 / p)) ^ (1 / θ) := by
      refine Real.rpow_le_rpow (Real.exp_pos _).le ?_ (one_div_nonneg.mpr hθ.le)
      rw [Real.rpow_def_of_pos hp_pos]
      refine Real.exp_le_exp.mpr ?_
      have hlog : Real.log p ≤ p - 1 := Real.log_le_sub_one_of_pos hp_pos
      have hmul : (1 / p) * Real.log p ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one hp_pos]
        linarith
      have hneg_eq : Real.log p * (-1 / p) = -((1 / p) * Real.log p) := by ring
      linarith
    have hgam_ge : min 1 (Real.Gamma (1 / θ)) ≤ Real.Gamma (1 / θ) ^ (1 / p) := by
      rcases le_total 1 (Real.Gamma (1 / θ)) with h1 | h2
      · rw [min_eq_left h1]
        simpa [Real.one_rpow] using Real.rpow_le_rpow zero_le_one h1 hdiv_nonneg
      · rw [min_eq_right h2]
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hgam_pos h2 hdiv_le
    have hcp_split :
        (c * p) ^ (-1 / (p * θ)) = (c ^ (-1 / θ)) ^ (1 / p) * (p ^ (-1 / p)) ^ (1 / θ) := by
      rw [Real.mul_rpow hc.le hp_pos.le, ← Real.rpow_mul hc.le, ← Real.rpow_mul hp_pos.le]
      congr 1
      · congr 1
        field_simp [hp_pos.ne', hθ.ne']
      · congr 1
        field_simp [hp_pos.ne', hθ.ne']
    rw [hcp_split]
    dsimp [δ]
    calc
      min 1 θ⁻¹ * min 1 (c ^ (-1 / θ)) * (Real.exp (-1)) ^ (1 / θ) * min 1 (Real.Gamma (1 / θ))
        ≤ θ ^ (-1 / p) * (c ^ (-1 / θ)) ^ (1 / p) * (p ^ (-1 / p)) ^ (1 / θ) *
            Real.Gamma (1 / θ) ^ (1 / p) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul hθ_ge hc_ge (by positivity) (by positivity))
            hp_ge (by positivity) (by positivity)) hgam_ge (by positivity) (by positivity)
      _ = θ ^ (-1 / p) * ((c ^ (-1 / θ)) ^ (1 / p) * (p ^ (-1 / p)) ^ (1 / θ)) *
            Real.Gamma (1 / θ) ^ (1 / p) := by ring

end SubExample1_2

end Papers.arxiv_2110_02761
