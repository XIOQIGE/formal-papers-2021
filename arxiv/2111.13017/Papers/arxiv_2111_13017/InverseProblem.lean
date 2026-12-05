module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Zhang, Xianzheng Jia, Gongsheng Li,
   "Uniqueness in determination of the fractional order in the TFDE using one measurement",
   arXiv:2111.13017 (v1), https://arxiv.org/abs/2111.13017. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2111_13017.ForwardProblem
public import Papers.arxiv_2111_13017.NonlinearEq
public import Papers.arxiv_2111_13017.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local Well-Posedness, Refutation of Conditional Global Uniqueness, and Examples

This module formalizes Section 4 of Yi Zhang, Xianzheng Jia, and Gongsheng Li,
*Uniqueness in determination of the fractional order in the TFDE using one measurement*
(`arXiv:2111.13017v1`).

## Main declarations

- `Papers.arxiv_2111_13017.theorem_one_local_well_posedness`: Theorem 1 — for any positive
  diffusion coefficient $D > 0$, time horizon $T > 0$, and nonzero finite-mode initial data
  $f(x) = \sum_{n \in \Sigma} f_n \sin(n x)$, there exist $x_0 \in (0, \pi)$, $t_1 \in (0, T)$,
  $\alpha_0 \in (0, 1)$, and $\delta > 0$ such that $F'(\alpha_0) \neq 0$ and $F$ is a
  homeomorphism from $\overline{B}(\alpha_0, \delta) \subseteq (0, 1)$ onto its image.
- `Papers.arxiv_2111_13017.theorem_two_hypotheses_nonempty`: Standing-hypothesis non-vacuity
  witness for Theorem 2.
- `Papers.arxiv_2111_13017.mittagLefflerOne_neg_not_injOn_Ioo`,
  `Papers.arxiv_2111_13017.theorem_two_counterexample_all_points`, and
  `Papers.arxiv_2111_13017.not_theorem_two_conditional_uniqueness`: Disproof of Theorem 2
  under all standing and local hypotheses of the paper.
- `Papers.arxiv_2111_13017.higher_mode_sign_change_on_Ioo`: Every eigenmode $n \ge 2$ with
  $f_n \neq 0$ changes sign on $(0, \pi)$.
- `Papers.arxiv_2111_13017.example_one_measurementMap_eq`,
  `Papers.arxiv_2111_13017.example_one_endpoint_zero`,
  `Papers.arxiv_2111_13017.example_one_endpoint_one`,
  `Papers.arxiv_2111_13017.example_two_forwardSolution_eq`, and
  `Papers.arxiv_2111_13017.example_two_measurementMap_eq`: Closed-form algebraic identities
  for Section 4.3 Examples 1 and 2 (eqs. (4.8), (4.10), (4.11), (4.12)).

## Source correspondence

- Theorem 1 (`Identification_orders_one-data.tex:275-277`): `theorem_one_local_well_posedness`.
- Theorem 2 (`Identification_orders_one-data.tex:283-285`):
  `theorem_two_hypotheses_nonempty`, `theorem_two_counterexample_all_points`,
  `not_theorem_two_conditional_uniqueness` (refuted).
- Section 4.3 Examples 1–2 (`Identification_orders_one-data.tex:309-355`):
  `example_one_measurementMap_eq`, `example_one_endpoint_zero`, `example_one_endpoint_one`,
  `example_two_forwardSolution_eq`, `example_two_measurementMap_eq`.

## Formalization Notes

Theorem 2 (`Identification_orders_one-data.tex:283-285`) claims that for finite-mode initial
data satisfying $f_n \varphi_n(x) \ge 0$ on $(0, \pi)$, $\alpha \in (0, 1)$ is uniquely
determined by a single measurement $u(x_0, t_1)$ whenever $\varphi_n(x_0) \neq 0$ and $t_1 > 0$.
This claim is refuted by `not_theorem_two_conditional_uniqueness` and
`theorem_two_counterexample_all_points`: for $D = 1/100$, $\Sigma = \{1\}$, $f(x) = \sin(x)$,
and $t_1 = 1$, $\alpha \mapsto E_\alpha(-1/100)$ has a strict interior minimum on $(0, 1)$ (driven
by the minimum of $\Gamma(\alpha + 1)$ on $(1, 2)$), so there exist $\alpha_1 < \alpha_2$ in
$(0, 1)$ with $u(\alpha_1)(x_0, 1) = u(\alpha_2)(x_0, 1)$ for every $x_0 \in (0, \pi)$.
-/

public section

namespace Papers.arxiv_2111_13017

open MeasureTheory Metric Set Topology

/-! ### Section 4.1: Local Well-Posedness (Theorem 1) -/

private lemma exists_point_nonzero_weighted_sum {D : ℝ} (hD : 0 < D) {modes : Finset ℕ}
    (hmodes_ne : modes.Nonempty) (hmodes_pos : ∀ n ∈ modes, 0 < n) {fCoeff : ℕ → ℝ}
    (hf : ∀ n ∈ modes, fCoeff n ≠ 0) :
    ∃ x₀ ∈ Ioo (0 : ℝ) Real.pi, (∀ n ∈ modes, Real.sin ((n : ℝ) * x₀) ≠ 0) ∧
      ∑ n ∈ modes, fCoeff n * (D * (n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x₀) ≠ 0 := by
  let gCoeff : ℕ → ℝ := fun n ↦ fCoeff n * (D * (n : ℝ) ^ 2)
  let h : ℝ → ℝ := finiteModeInitial modes gCoeff
  obtain ⟨n₀, hn₀⟩ := hmodes_ne
  have hfc := finiteModeInitial_fourier_coeff hmodes_pos gCoeff (hmodes_pos n₀ hn₀)
  simp only [hn₀, ↓reduceIte] at hfc
  have hg_ne : gCoeff n₀ ≠ 0 :=
    mul_ne_zero (hf n₀ hn₀)
      (mul_ne_zero hD.ne' (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (hmodes_pos n₀ hn₀).ne')))
  have hy_exists : ∃ y ∈ Ioo (0 : ℝ) Real.pi, h y ≠ 0 := by
    by_contra hall
    push Not at hall
    have hint_zero : ∫ x in (0 : ℝ)..Real.pi, h x * Real.sin ((n₀ : ℝ) * x) = 0 := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      rw [hall x hx, zero_mul]
    rw [hint_zero, mul_zero] at hfc
    exact hg_ne hfc.symm
  obtain ⟨y, hy_mem, hy_ne⟩ := hy_exists
  have hh_cont : Continuous h := continuous_finiteModeInitial modes gCoeff
  have hopen : IsOpen {x : ℝ | x ∈ Ioo (0 : ℝ) Real.pi ∧ h x ≠ 0} :=
    isOpen_Ioo.inter (isOpen_ne_fun hh_cont continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y ⟨hy_mem, hy_ne⟩
  have hsub_ioo : Ioo (y - ε) (y + ε) ⊆ {x : ℝ | x ∈ Ioo (0 : ℝ) Real.pi ∧ h x ≠ 0} := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hZ_fin : ({x ∈ Ioo (0 : ℝ) Real.pi | ∃ n ∈ modes, Real.sin ((n : ℝ) * x) = 0}).Finite := by
    have hsub : {x ∈ Ioo (0 : ℝ) Real.pi | ∃ n ∈ modes, Real.sin ((n : ℝ) * x) = 0} ⊆
        ⋃ n ∈ (modes : Set ℕ),
          (fun k : ℕ ↦ (k : ℝ) * Real.pi / (n : ℝ)) '' (Finset.range n : Set ℕ) := by
      intro x ⟨hx, n, hn, hsin⟩
      rw [Set.mem_iUnion₂]
      refine ⟨n, hn, ?_⟩
      rw [Real.sin_eq_zero_iff] at hsin
      obtain ⟨k, hk⟩ := hsin
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hmodes_pos n hn)
      have hk_pos : (0 : ℤ) < k := by
        have h1 : (0 : ℝ) < (k : ℝ) * Real.pi := by nlinarith [hx.1]
        have h2 : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
        exact_mod_cast h2
      have hk_lt : k < (n : ℤ) := by
        have h1 : (k : ℝ) * Real.pi < (n : ℝ) * Real.pi := by nlinarith [hx.2]
        have h2 : (k : ℝ) < (n : ℝ) := by nlinarith [Real.pi_pos]
        exact_mod_cast h2
      refine ⟨k.toNat, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), ?_⟩
      have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk_pos.le
      dsimp only
      rw [hk_cast, hk]
      field_simp [hn_pos.ne']
    exact (modes.finite_toSet.biUnion fun n _ ↦ (Finset.range n).finite_toSet.image _).subset hsub
  have hinf : (Ioo (y - ε) (y + ε)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨x₀, hx₀_ioo, hx₀_notZ⟩ := (hinf.sdiff hZ_fin).nonempty
  obtain ⟨hx₀_mem, hx₀_hne⟩ := hsub_ioo hx₀_ioo
  refine ⟨x₀, hx₀_mem, fun n hn hsin ↦ hx₀_notZ ⟨hx₀_mem, n, hn, hsin⟩, ?_⟩
  simpa only [h, finiteModeInitial_def, gCoeff] using hx₀_hne

private lemma single_mode_quarter_diff_bound {cn u : ℝ} (hcn : 0 < cn) (hu0 : 0 < u)
    (hu_half : u ≤ 1 / 2) (hcu : cn * u ≤ 1 / 2) :
    |(Real.mittagLefflerOne (3 / 4) (-(cn * u ^ 3)) - 1) -
      (Real.mittagLefflerOne (1 / 4) (-(cn * u)) - (1 - cn * u / Real.Gamma (5 / 4 : ℝ)))| ≤
      (3 * cn + 12 * cn ^ 2) * u ^ 2 := by
  have hu2 : u ^ 2 ≤ u := by nlinarith
  have hu3 : u ^ 3 ≤ u ^ 2 := by nlinarith
  have hu3_u : u ^ 3 ≤ u := hu3.trans hu2
  have hcu3 : cn * u ^ 3 ≤ 1 / 2 := by nlinarith
  have hG74 : (1 / 3 : ℝ) ≤ Real.Gamma (7 / 4 : ℝ) :=
    one_third_le_Gamma_of_one_le (by norm_num)
  have hb1 := abs_mittagLefflerOne_neg_sub_linear_le (α := 1 / 4) (r := cn * u)
    (by norm_num) (mul_nonneg hcn.le hu0.le) (by linarith)
  have harg1 : (1 / 4 : ℝ) + 1 = 5 / 4 := by norm_num
  rw [harg1] at hb1
  have hb1' : |Real.mittagLefflerOne (1 / 4) (-(cn * u)) -
      (1 - cn * u / Real.Gamma (5 / 4 : ℝ))| ≤ 6 * cn ^ 2 * u ^ 2 := by
    have hdiv : 3 * (cn * u) ^ 2 / (1 - cn * u) ≤ 3 * (cn * u) ^ 2 / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have heq : 3 * (cn * u) ^ 2 / (1 / 2 : ℝ) = 6 * cn ^ 2 * u ^ 2 := by ring
    linarith
  have hb2 := abs_mittagLefflerOne_neg_sub_linear_le (α := 3 / 4) (r := cn * u ^ 3)
    (by norm_num) (by positivity) (by linarith)
  have harg2 : (3 / 4 : ℝ) + 1 = 7 / 4 := by norm_num
  rw [harg2] at hb2
  have hb2_tail : 3 * (cn * u ^ 3) ^ 2 / (1 - cn * u ^ 3) ≤ 6 * cn ^ 2 * u ^ 2 := by
    have hdiv : 3 * (cn * u ^ 3) ^ 2 / (1 - cn * u ^ 3) ≤ 3 * (cn * u ^ 3) ^ 2 / (1 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hu6 : u ^ 6 ≤ u ^ 2 := by
      have : u ^ 3 ≤ 1 := by linarith
      have : u ^ 6 = (u ^ 3) ^ 2 := by ring
      nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
    have heq : 3 * (cn * u ^ 3) ^ 2 / (1 / 2 : ℝ) = 6 * cn ^ 2 * u ^ 6 := by ring
    nlinarith [sq_nonneg cn]
  have hlin2 : cn * u ^ 3 / Real.Gamma (7 / 4 : ℝ) ≤ 3 * cn * u ^ 2 := by
    have h1 : cn * u ^ 3 / Real.Gamma (7 / 4 : ℝ) ≤ cn * u ^ 3 / (1 / 3) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hG74
    have heq : cn * u ^ 3 / (1 / 3 : ℝ) = 3 * cn * u ^ 3 := by ring
    nlinarith
  have hb2' : |Real.mittagLefflerOne (3 / 4) (-(cn * u ^ 3)) - 1| ≤
      (3 * cn + 6 * cn ^ 2) * u ^ 2 := by
    have heq : Real.mittagLefflerOne (3 / 4) (-(cn * u ^ 3)) - 1 =
        (Real.mittagLefflerOne (3 / 4) (-(cn * u ^ 3)) -
          (1 - cn * u ^ 3 / Real.Gamma (7 / 4 : ℝ))) -
        (cn * u ^ 3 / Real.Gamma (7 / 4 : ℝ)) := by ring
    have htri := abs_sub (Real.mittagLefflerOne (3 / 4) (-(cn * u ^ 3)) -
        (1 - cn * u ^ 3 / Real.Gamma (7 / 4 : ℝ)))
      (cn * u ^ 3 / Real.Gamma (7 / 4 : ℝ))
    rw [← heq] at htri
    have habs2 : |cn * u ^ 3 / Real.Gamma (7 / 4 : ℝ)| = cn * u ^ 3 / Real.Gamma (7 / 4 : ℝ) :=
      abs_of_nonneg (div_nonneg (by positivity) (by linarith))
    linarith
  have hsub := abs_sub (Real.mittagLefflerOne (3 / 4) (-(cn * u ^ 3)) - 1)
    (Real.mittagLefflerOne (1 / 4) (-(cn * u)) - (1 - cn * u / Real.Gamma (5 / 4 : ℝ)))
  linarith

/-- Local well-posedness of the single-measurement inverse fractional order problem: for any
$D > 0$, $T > 0$, nonempty finite set of positive modes $\Sigma$, and nonzero Fourier
coefficients $(f_n)_{n \in \Sigma}$, there exist $x_0 \in (0, \pi)$ (with $\sin(n x_0) \neq 0$
on $\Sigma$), $t_1 \in (0, T)$, $\alpha_0 \in (0, 1)$, and $\delta > 0$ such that
$F'(\alpha_0) \neq 0$, $V_0 = \overline{B}(\alpha_0, \delta) \subseteq (0, 1)$, and
$F|_{V_0} : V_0 \to F(V_0)$ is a homeomorphism with unique local solutions. -/
theorem theorem_one_local_well_posedness {D T : ℝ} (hD : 0 < D) (hT : 0 < T)
    {modes : Finset ℕ} (hmodes_ne : modes.Nonempty) (hmodes_pos : ∀ n ∈ modes, 0 < n)
    {fCoeff : ℕ → ℝ} (hf : ∀ n ∈ modes, fCoeff n ≠ 0) :
    ∃ x₀ ∈ Ioo (0 : ℝ) Real.pi, (∀ n ∈ modes, Real.sin ((n : ℝ) * x₀) ≠ 0) ∧
      ∃ t₁ ∈ Ioo (0 : ℝ) T, ∃ α₀ ∈ Ioo (0 : ℝ) 1,
        deriv (measurementMap D modes fCoeff x₀ t₁) α₀ ≠ 0 ∧
        ∃ δ > 0, closedBall α₀ δ ⊆ Ioo (0 : ℝ) 1 ∧
          (∃ e : closedBall α₀ δ ≃ₜ (measurementMap D modes fCoeff x₀ t₁ '' closedBall α₀ δ),
            ∀ a, (e a).1 = measurementMap D modes fCoeff x₀ t₁ a.1) ∧
          (∀ d ∈ measurementMap D modes fCoeff x₀ t₁ '' closedBall α₀ δ,
            ∃! α ∈ closedBall α₀ δ, measurementMap D modes fCoeff x₀ t₁ α = d) := by
  obtain ⟨x₀, hx₀_mem, hx₀_sin, hS_ne⟩ :=
    exists_point_nonzero_weighted_sum hD hmodes_ne hmodes_pos hf
  let a : ℕ → ℝ := fun n ↦ fCoeff n * Real.sin ((n : ℝ) * x₀)
  let c : ℕ → ℝ := fun n ↦ D * (n : ℝ) ^ 2
  have hc_pos : ∀ n ∈ modes, 0 < c n := fun n hn ↦
    mul_pos hD (sq_pos_of_pos (Nat.cast_pos.mpr (hmodes_pos n hn)))
  set S : ℝ := ∑ n ∈ modes, a n * c n
  have hS : S ≠ 0 := by
    have hEq : S = ∑ n ∈ modes, fCoeff n * (D * (n : ℝ) ^ 2) * Real.sin ((n : ℝ) * x₀) :=
      Finset.sum_congr rfl fun n _ ↦ by simp only [a, c]; ring
    rwa [hEq]
  set Cmax : ℝ := ∑ n ∈ modes, c n
  have hCmax : 0 < Cmax := Finset.sum_pos (fun n hn ↦ hc_pos n hn) hmodes_ne
  set A1 : ℝ := ∑ n ∈ modes, |a n| * c n
  set A2 : ℝ := ∑ n ∈ modes, |a n| * c n ^ 2
  have hA1 : 0 ≤ A1 := Finset.sum_nonneg fun n hn ↦ mul_nonneg (abs_nonneg _) (hc_pos n hn).le
  have hA2 : 0 ≤ A2 := Finset.sum_nonneg fun n hn ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hG54_pos : 0 < Real.Gamma (5 / 4 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  set M : ℝ := 3 * A1 + 12 * A2 + 1
  have hM : 0 < M := by linarith
  set u : ℝ := min (min (1 / 2) ((T / 2) ^ (1 / 4 : ℝ)))
    (min (1 / (2 * Cmax)) (|S| / (2 * Real.Gamma (5 / 4 : ℝ) * M)))
  have hu_pos : 0 < u := lt_min
    (lt_min (by norm_num) (Real.rpow_pos_of_pos (half_pos hT) _))
    (lt_min (div_pos one_pos (by linarith))
      (div_pos (abs_pos.mpr hS) (by positivity)))
  have hu_le_half : u ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hu_le_T : u ≤ (T / 2) ^ (1 / 4 : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  have hu_le_C : u ≤ 1 / (2 * Cmax) := (min_le_right _ _).trans (min_le_left _ _)
  have hu_le_S : u ≤ |S| / (2 * Real.Gamma (5 / 4 : ℝ) * M) :=
    (min_le_right _ _).trans (min_le_right _ _)
  set t₁ : ℝ := u ^ 4
  have ht₁_pos : 0 < t₁ := pow_pos hu_pos 4
  have ht₁_lt_T : t₁ < T := by
    have h1 : u ^ 4 ≤ ((T / 2) ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ hu_pos.le hu_le_T 4
    have h2 : ((T / 2) ^ (1 / 4 : ℝ)) ^ 4 = T / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (half_pos hT).le]
      norm_num
    linarith
  have ht1_14 : t₁ ^ (1 / 4 : ℝ) = u := by
    rw [show t₁ = u ^ 4 from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    norm_num
  have ht1_34 : t₁ ^ (3 / 4 : ℝ) = u ^ 3 := by
    rw [show t₁ = u ^ 4 from rfl, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    norm_num
  have hcu : ∀ n ∈ modes, c n * u ≤ 1 / 2 := by
    intro n hn
    have hcle : c n ≤ Cmax := Finset.single_le_sum (fun m hm ↦ (hc_pos m hm).le) hn
    calc c n * u ≤ Cmax * (1 / (2 * Cmax)) :=
          mul_le_mul hcle hu_le_C hu_pos.le hCmax.le
      _ = 1 / 2 := by field_simp [hCmax.ne']
  have hdiff_ne : measurementMap D modes fCoeff x₀ t₁ (3 / 4) ≠
      measurementMap D modes fCoeff x₀ t₁ (1 / 4) := by
    have hbound_sum : |measurementMap D modes fCoeff x₀ t₁ (3 / 4) -
        measurementMap D modes fCoeff x₀ t₁ (1 / 4) - S * u / Real.Gamma (5 / 4 : ℝ)| ≤
        M * u ^ 2 := by
      have hexp : measurementMap D modes fCoeff x₀ t₁ (3 / 4) -
          measurementMap D modes fCoeff x₀ t₁ (1 / 4) - S * u / Real.Gamma (5 / 4 : ℝ) =
          ∑ n ∈ modes, a n * ((Real.mittagLefflerOne (3 / 4) (-(c n * u ^ 3)) - 1) -
            (Real.mittagLefflerOne (1 / 4) (-(c n * u)) -
              (1 - c n * u / Real.Gamma (5 / 4 : ℝ)))) := by
        rw [measurementMap_eq_sum, measurementMap_eq_sum]
        simp only [mittagLefflerOrderMap_def, ht1_14, ht1_34]
        have hS_mul : S * u / Real.Gamma (5 / 4 : ℝ) =
            ∑ n ∈ modes, a n * (c n * u / Real.Gamma (5 / 4 : ℝ)) := by
          rw [show S = ∑ n ∈ modes, a n * c n from rfl, Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
        rw [hS_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have h1 : -(c n) * u ^ 3 = -(c n * u ^ 3) := by ring
        have h2 : -(c n) * u = -(c n * u) := by ring
        dsimp [a, c]
        rw [h1, h2]
        ring
      rw [hexp]
      calc |∑ n ∈ modes, a n * ((Real.mittagLefflerOne (3 / 4) (-(c n * u ^ 3)) - 1) -
              (Real.mittagLefflerOne (1 / 4) (-(c n * u)) -
                (1 - c n * u / Real.Gamma (5 / 4 : ℝ))))|
          ≤ ∑ n ∈ modes, |a n * ((Real.mittagLefflerOne (3 / 4) (-(c n * u ^ 3)) - 1) -
              (Real.mittagLefflerOne (1 / 4) (-(c n * u)) -
                (1 - c n * u / Real.Gamma (5 / 4 : ℝ))))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ modes, (3 * |a n| * c n + 12 * |a n| * c n ^ 2) * u ^ 2 := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rw [abs_mul]
            have hb := single_mode_quarter_diff_bound (hc_pos n hn) hu_pos hu_le_half (hcu n hn)
            have hmul := mul_le_mul_of_nonneg_left hb (abs_nonneg (a n))
            linarith
        _ ≤ M * u ^ 2 := by
            have hsum_eq : ∑ n ∈ modes, (3 * |a n| * c n + 12 * |a n| * c n ^ 2) * u ^ 2 =
                (3 * A1 + 12 * A2) * u ^ 2 := by
              rw [← Finset.sum_mul, Finset.sum_add_distrib]
              rw [show A1 = ∑ n ∈ modes, |a n| * c n from rfl,
                show A2 = ∑ n ∈ modes, |a n| * c n ^ 2 from rfl,
                Finset.mul_sum, Finset.mul_sum]
              congr 1
              · congr 1
                · exact Finset.sum_congr rfl fun n _ ↦ by ring
                · exact Finset.sum_congr rfl fun n _ ↦ by ring
            rw [hsum_eq]
            have hMle : 3 * A1 + 12 * A2 ≤ M := by linarith
            exact mul_le_mul_of_nonneg_right hMle (sq_nonneg u)
    intro heq
    rw [heq, sub_self, zero_sub, abs_neg, abs_div, abs_mul, abs_of_pos hu_pos,
      abs_of_pos hG54_pos] at hbound_sum
    have hstrict : M * u < |S| / Real.Gamma (5 / 4 : ℝ) := by
      have h1 : M * u ≤ M * (|S| / (2 * Real.Gamma (5 / 4 : ℝ) * M)) :=
        mul_le_mul_of_nonneg_left hu_le_S hM.le
      have h2 : M * (|S| / (2 * Real.Gamma (5 / 4 : ℝ) * M)) =
          |S| / (2 * Real.Gamma (5 / 4 : ℝ)) := by
        field_simp [hM.ne', hG54_pos.ne']
      have hpos : 0 < |S| / Real.Gamma (5 / 4 : ℝ) := div_pos (abs_pos.mpr hS) hG54_pos
      have hhalf : |S| / (2 * Real.Gamma (5 / 4 : ℝ)) = (|S| / Real.Gamma (5 / 4 : ℝ)) / 2 := by
        ring
      linarith
    have hmul := mul_lt_mul_of_pos_right hstrict hu_pos
    have heq2 : |S| / Real.Gamma (5 / 4 : ℝ) * u = |S| * u / Real.Gamma (5 / 4 : ℝ) := by ring
    have heq3 : M * u * u = M * u ^ 2 := by ring
    linarith
  have hcd := contDiffOn_one_measurementMap hD hmodes_pos fCoeff x₀ ht₁_pos
  have hsub_icc : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Ioo (0 : ℝ) 1 := by
    intro α hα; exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hcont : ContinuousOn (measurementMap D modes fCoeff x₀ t₁) (Icc (1 / 4) (3 / 4)) :=
    (hcd.continuousOn).mono hsub_icc
  have hdiff_on : DifferentiableOn ℝ (measurementMap D modes fCoeff x₀ t₁) (Ioo (1 / 4) (3 / 4)) :=
    (hcd.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hsub_icc)
  obtain ⟨α₀, hα₀_ioo, hslope⟩ := exists_deriv_eq_slope (measurementMap D modes fCoeff x₀ t₁)
    (by norm_num : (1 / 4 : ℝ) < 3 / 4) hcont hdiff_on
  have hα₀_mem : α₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα₀_ioo.1], by linarith [hα₀_ioo.2]⟩
  have hderiv_ne : deriv (measurementMap D modes fCoeff x₀ t₁) α₀ ≠ 0 := by
    rw [hslope]
    exact div_ne_zero (sub_ne_zero.mpr hdiff_ne) (by norm_num)
  obtain ⟨δ, hδ, hball, he, huniq⟩ :=
    exists_closedBall_homeomorph_of_contDiffOn isOpen_Ioo hcd hα₀_mem hderiv_ne
  exact ⟨x₀, hx₀_mem, hx₀_sin, t₁, ⟨ht₁_pos, ht₁_lt_T⟩, α₀, hα₀_mem, hderiv_ne,
    δ, hδ, hball, he, huniq⟩

/-! ### Section 4.2: Refutation of Theorem 2 (Conditional Uniqueness) -/

/-- Standing-hypothesis non-vacuity for the conditional uniqueness setup: positive diffusion
coefficient $D > 0$, positive horizon $T > 0$, nonempty finite positive mode set $\Sigma$, nonzero
Fourier coefficients $f_n$, $f \in L^2(0, \pi)$ with exact Fourier sine coefficients,
nonnegativity $f_n \sin(n x) \ge 0$ on all of $(0, \pi)$, $\sin(n x_0) > 0$ at $x_0 \in (0, \pi)$,
$t_1 \in (0, T)$, and the forward Caputo TFDE with homogeneous Dirichlet boundary conditions and
initial condition all hold jointly on a concrete instance. -/
theorem theorem_two_hypotheses_nonempty :
    ∃ (D T : ℝ) (modes : Finset ℕ) (fCoeff : ℕ → ℝ) (x₀ t₁ : ℝ),
      0 < D ∧ 0 < T ∧ modes.Nonempty ∧ (∀ n ∈ modes, 0 < n) ∧ (∀ n ∈ modes, fCoeff n ≠ 0) ∧
      MemLp (finiteModeInitial modes fCoeff) 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) ∧
      (∀ m : ℕ, 0 < m →
        (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi,
          finiteModeInitial modes fCoeff x * Real.sin ((m : ℝ) * x) =
          if m ∈ modes then fCoeff m else 0) ∧
      (∀ n ∈ modes, ∀ x ∈ Ioo (0 : ℝ) Real.pi, 0 ≤ fCoeff n * Real.sin ((n : ℝ) * x)) ∧
      x₀ ∈ Ioo (0 : ℝ) Real.pi ∧ (∀ n ∈ modes, 0 < Real.sin ((n : ℝ) * x₀)) ∧
      t₁ ∈ Ioo (0 : ℝ) T ∧
      (∀ α ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) Real.pi, ∀ t ∈ Ioo (0 : ℝ) T,
        caputoDeriv α 0 (fun s ↦ forwardSolution D modes fCoeff α x s) t -
          D * deriv (deriv (fun y ↦ forwardSolution D modes fCoeff α y t)) x = 0) ∧
      (∀ α ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ,
        forwardSolution D modes fCoeff α 0 t = 0 ∧
          forwardSolution D modes fCoeff α Real.pi t = 0) ∧
      (∀ α ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ,
        forwardSolution D modes fCoeff α x 0 = finiteModeInitial modes fCoeff x) := by
  let D : ℝ := 1 / 100
  let T : ℝ := 2
  let modes : Finset ℕ := {1}
  let fCoeff : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
  let x₀ : ℝ := Real.pi / 2
  let t₁ : ℝ := 1
  have hmodes_pos : ∀ n ∈ modes, 0 < n := by
    intro n hn; simp only [modes, Finset.mem_singleton] at hn; omega
  refine ⟨D, T, modes, fCoeff, x₀, t₁, by norm_num, by norm_num, ⟨1, by simp [modes]⟩,
    hmodes_pos, ?_, memLp_finiteModeInitial modes fCoeff,
    fun m hm ↦ finiteModeInitial_fourier_coeff hmodes_pos fCoeff hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    simp only [modes, Finset.mem_singleton] at hn
    subst hn
    simp [fCoeff]
  · intro n hn x hx
    simp only [modes, Finset.mem_singleton] at hn
    subst hn
    simp only [fCoeff, ↓reduceIte, one_mul, Nat.cast_one]
    exact (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le
  · exact ⟨half_pos Real.pi_pos, by dsimp [x₀]; linarith [Real.pi_pos]⟩
  · intro n hn
    simp only [modes, Finset.mem_singleton] at hn
    subst hn
    simp [x₀]
  · norm_num [t₁, T]
  · intro α hα x _ t ht
    exact forwardSolution_solves_tfde D modes fCoeff hα.1 hα.2 x ht.1
  · intro α _ t
    exact ⟨forwardSolution_boundary_zero D modes fCoeff α t,
      forwardSolution_boundary_pi D modes fCoeff α t⟩
  · intro α hα x
    exact forwardSolution_initial D modes fCoeff hα.1 x

/-- For $c = 1/100$, the map $\alpha \mapsto E_\alpha(-c)$ is not injective on $(0, 1)$,
because $E_{1/2}(-c) < 0.9893$ while $E_\alpha(-c) > 0.98945$ both near $\alpha = 0^+$ and near
$\alpha = 1^-$. -/
theorem mittagLefflerOne_neg_not_injOn_Ioo :
    ∃ α₁ ∈ Ioo (0 : ℝ) 1, ∃ α₂ ∈ Ioo (0 : ℝ) 1, α₁ < α₂ ∧
      Real.mittagLefflerOne α₁ (-(1 / 100 : ℝ)) = Real.mittagLefflerOne α₂ (-(1 / 100 : ℝ)) := by
  have hc : (0 : ℝ) < 1 / 100 := by norm_num
  have hc1 : (1 / 100 : ℝ) < 1 := by norm_num
  have htail : 3 * (1 / 100 : ℝ) ^ 2 / (1 - 1 / 100) < 31 / 100000 := by norm_num
  have hmid : Real.mittagLefflerOne (1 / 2) (-(1 / 100 : ℝ)) < 9893 / 10000 := by
    have hb := abs_mittagLefflerOne_neg_sub_linear_le (α := 1 / 2) (r := 1 / 100)
      (by norm_num) hc.le hc1
    have hG32 : Real.Gamma ((1 / 2 : ℝ) + 1) < 9 / 10 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      have hpi : Real.pi < (18 / 10 : ℝ) ^ 2 := by
        have := Real.pi_lt_d2
        linarith
      have hsqrt : Real.sqrt Real.pi < 18 / 10 := by
        rw [Real.sqrt_lt' (by norm_num)]
        exact hpi
      linarith
    have hGpos : 0 < Real.Gamma ((1 / 2 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
    have hdiv : 111 / 10000 < (1 / 100 : ℝ) / Real.Gamma ((1 / 2 : ℝ) + 1) := by
      rw [lt_div_iff₀ hGpos]
      nlinarith
    have hle := (abs_le.mp hb).2
    linarith
  have hcont_G : ∀ x : ℝ, 0 < x → ContinuousAt Real.Gamma x := fun x hx ↦
    (Real.differentiableAt_Gamma fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hadd_cont : Continuous (fun a : ℝ ↦ a + 1) := continuous_id.add continuous_const
  have hleft_ex : ∃ αa ∈ Ioo (0 : ℝ) (1 / 2), 99 / 100 < Real.Gamma (αa + 1) := by
    have hca : ContinuousAt (fun a : ℝ ↦ Real.Gamma (a + 1)) 0 :=
      ContinuousAt.comp (g := Real.Gamma) (f := fun a : ℝ ↦ a + 1)
        (by simpa using hcont_G 1 zero_lt_one) (hadd_cont.continuousAt (x := 0))
    have hopen := hca.eventually (Ioi_mem_nhds (by rw [zero_add, Real.Gamma_one]; norm_num :
      (99 / 100 : ℝ) < Real.Gamma (0 + 1)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hopen
    let αa : ℝ := min (1 / 4) (δ / 2)
    have hαa_pos : 0 < αa := lt_min (by norm_num) (half_pos hδ)
    have hαa_lt : αa < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨αa, ⟨hαa_pos, hαa_lt⟩, hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hαa_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  have hright_ex : ∃ αb ∈ Ioo (1 / 2 : ℝ) 1, 99 / 100 < Real.Gamma (αb + 1) := by
    have hca : ContinuousAt (fun a : ℝ ↦ Real.Gamma (a + 1)) 1 :=
      ContinuousAt.comp (g := Real.Gamma) (f := fun a : ℝ ↦ a + 1)
        (by norm_num; exact hcont_G 2 (by norm_num)) (hadd_cont.continuousAt (x := 1))
    have hopen := hca.eventually (Ioi_mem_nhds (by
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]; norm_num :
      (99 / 100 : ℝ) < Real.Gamma (1 + 1)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hopen
    let αb : ℝ := max (3 / 4) (1 - δ / 2)
    have hαb_gt : 1 / 2 < αb := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hαb_lt : αb < 1 := max_lt (by norm_num) (by linarith)
    refine ⟨αb, ⟨hαb_gt, hαb_lt⟩, hball ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hαb_lt), neg_sub]
    have h1 : 1 - δ / 2 ≤ αb := le_max_right _ _
    linarith
  obtain ⟨αa, hαa, hGa⟩ := hleft_ex
  obtain ⟨αb, hαb, hGb⟩ := hright_ex
  have hval_a : 98945 / 100000 < Real.mittagLefflerOne αa (-(1 / 100 : ℝ)) := by
    have hb := abs_mittagLefflerOne_neg_sub_linear_le hαa.1 hc.le hc1
    have hdiv : (1 / 100 : ℝ) / Real.Gamma (αa + 1) < 102 / 10000 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hge := (abs_le.mp hb).1
    linarith
  have hval_b : 98945 / 100000 < Real.mittagLefflerOne αb (-(1 / 100 : ℝ)) := by
    have hb := abs_mittagLefflerOne_neg_sub_linear_le (by linarith [hαb.1] : 0 < αb) hc.le hc1
    have hdiv : (1 / 100 : ℝ) / Real.Gamma (αb + 1) < 102 / 10000 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hge := (abs_le.mp hb).1
    linarith
  have hcont_ml :
      ContinuousOn (fun α : ℝ ↦ Real.mittagLefflerOne α (-(1 / 100 : ℝ))) (Ioo 0 1) := by
    have hcd := (contDiffOn_one_mittagLefflerOrderMap hc zero_lt_one).continuousOn
    refine hcd.congr fun α _ ↦ ?_
    rw [mittagLefflerOrderMap_def, Real.one_rpow, mul_one]
  have hcont_left : ContinuousOn (fun α : ℝ ↦ Real.mittagLefflerOne α (-(1 / 100 : ℝ)))
      (Icc αa (1 / 2)) :=
    hcont_ml.mono fun α hα ↦ ⟨lt_of_lt_of_le hαa.1 hα.1, lt_of_le_of_lt hα.2 (by norm_num)⟩
  have hcont_right : ContinuousOn (fun α : ℝ ↦ Real.mittagLefflerOne α (-(1 / 100 : ℝ)))
      (Icc (1 / 2) αb) :=
    hcont_ml.mono fun α hα ↦ ⟨lt_of_lt_of_le (by norm_num) hα.1, lt_of_le_of_lt hα.2 hαb.2⟩
  have hy_left : (9894 / 10000 : ℝ) ∈
      Icc (Real.mittagLefflerOne (1 / 2) (-(1 / 100 : ℝ)))
        (Real.mittagLefflerOne αa (-(1 / 100 : ℝ))) :=
    ⟨by linarith, by linarith⟩
  have hy_right : (9894 / 10000 : ℝ) ∈
      Icc (Real.mittagLefflerOne (1 / 2) (-(1 / 100 : ℝ)))
        (Real.mittagLefflerOne αb (-(1 / 100 : ℝ))) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨α₁, hα₁_icc, hα₁_eq⟩ := intermediate_value_Icc' hαa.2.le hcont_left hy_left
  obtain ⟨α₂, hα₂_icc, hα₂_eq⟩ := intermediate_value_Icc hαb.1.le hcont_right hy_right
  have hα₁_lt : α₁ < 1 / 2 := lt_of_le_of_ne hα₁_icc.2 fun h ↦ by
    rw [h] at hα₁_eq; linarith
  have hα₂_gt : 1 / 2 < α₂ := lt_of_le_of_ne hα₂_icc.1 fun h ↦ by
    rw [← h] at hα₂_eq; linarith
  exact ⟨α₁, ⟨lt_of_lt_of_le hαa.1 hα₁_icc.1, by linarith⟩,
    α₂, ⟨by linarith, lt_of_le_of_lt hα₂_icc.2 hαb.2⟩,
    lt_trans hα₁_lt hα₂_gt, hα₁_eq.trans hα₂_eq.symm⟩

/-- Concrete counterexample to global single-measurement uniqueness: for $D = 1/100$,
$\Sigma = \{1\}$, $f(x) = \sin(x)$, and $t_1 = 1$, there exist two distinct fractional orders
$\alpha_1 < \alpha_2$ in $(0, 1)$ giving identical measurements
$u(\alpha_1)(x_0, 1) = u(\alpha_2)(x_0, 1)$ at every point $x_0 \in (0, \pi)$, and at
$x_0 = \pi/2$ the measurement map $F$ is neither injective, nor strictly increasing, nor
strictly decreasing on $(0, 1)$. -/
theorem theorem_two_counterexample_all_points :
    let D : ℝ := 1 / 100
    let modes : Finset ℕ := {1}
    let fCoeff : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
    (∃ α₁ ∈ Ioo (0 : ℝ) 1, ∃ α₂ ∈ Ioo (0 : ℝ) 1, α₁ < α₂ ∧
      ∀ x₀ ∈ Ioo (0 : ℝ) Real.pi,
        measurementMap D modes fCoeff x₀ 1 α₁ = measurementMap D modes fCoeff x₀ 1 α₂) ∧
    ¬ InjOn (measurementMap D modes fCoeff (Real.pi / 2) 1) (Ioo 0 1) ∧
    ¬ StrictMonoOn (measurementMap D modes fCoeff (Real.pi / 2) 1) (Ioo 0 1) ∧
    ¬ StrictAntiOn (measurementMap D modes fCoeff (Real.pi / 2) 1) (Ioo 0 1) := by
  dsimp only
  obtain ⟨α₁, hα₁, α₂, hα₂, hlt, heq⟩ := mittagLefflerOne_neg_not_injOn_Ioo
  have hmeas : ∀ x₀ α : ℝ, measurementMap (1 / 100) {1} (fun n ↦ if n = 1 then 1 else 0) x₀ 1 α =
      Real.mittagLefflerOne α (-(1 / 100 : ℝ)) * Real.sin x₀ := by
    intro x₀ α
    rw [measurementMap_def, forwardSolution_def, Finset.sum_singleton]
    simp [Real.one_rpow]
  have hsame : ∀ x₀ ∈ Ioo (0 : ℝ) Real.pi,
      measurementMap (1 / 100) {1} (fun n ↦ if n = 1 then 1 else 0) x₀ 1 α₁ =
      measurementMap (1 / 100) {1} (fun n ↦ if n = 1 then 1 else 0) x₀ 1 α₂ := by
    intro x₀ _
    rw [hmeas, hmeas, heq]
  have hnot_inj : ¬ InjOn (measurementMap (1 / 100) {1} (fun n ↦ if n = 1 then 1 else 0)
      (Real.pi / 2) 1) (Ioo 0 1) := by
    intro hinj
    have h1 := hinj hα₁ hα₂ (hsame (Real.pi / 2) ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩)
    linarith
  refine ⟨⟨α₁, hα₁, α₂, hα₂, hlt, hsame⟩, hnot_inj, ?_, ?_⟩
  · intro hmono
    exact hnot_inj hmono.injOn
  · intro hanti
    exact hnot_inj hanti.injOn

/-- Refutation of global conditional uniqueness under all standing and local hypotheses: it is
false that every finite-mode initial function satisfying $f_n \sin(n x) \ge 0$ on $(0, \pi)$,
measured point $x_0 \in (0, \pi)$ with $\sin(n x_0) > 0$, positive time $t_1 \in (0, T)$, and
forward Caputo TFDE with homogeneous Dirichlet boundary conditions and initial condition yields
injectivity of $\alpha \mapsto u(\alpha)(x_0, t_1)$ on $(0, 1)$. -/
theorem not_theorem_two_conditional_uniqueness :
    ¬ (∀ (D T : ℝ) (modes : Finset ℕ) (fCoeff : ℕ → ℝ) (x₀ t₁ : ℝ),
        0 < D → 0 < T → modes.Nonempty → (∀ n ∈ modes, 0 < n) → (∀ n ∈ modes, fCoeff n ≠ 0) →
        MemLp (finiteModeInitial modes fCoeff) 2 (volume.restrict (Ioo (0 : ℝ) Real.pi)) →
        (∀ m : ℕ, 0 < m →
          (2 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi,
            finiteModeInitial modes fCoeff x * Real.sin ((m : ℝ) * x) =
            if m ∈ modes then fCoeff m else 0) →
        (∀ n ∈ modes, ∀ x ∈ Ioo (0 : ℝ) Real.pi, 0 ≤ fCoeff n * Real.sin ((n : ℝ) * x)) →
        x₀ ∈ Ioo (0 : ℝ) Real.pi → (∀ n ∈ modes, 0 < Real.sin ((n : ℝ) * x₀)) →
        t₁ ∈ Ioo (0 : ℝ) T →
        (∀ α ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) Real.pi, ∀ t ∈ Ioo (0 : ℝ) T,
          caputoDeriv α 0 (fun s ↦ forwardSolution D modes fCoeff α x s) t -
            D * deriv (deriv (fun y ↦ forwardSolution D modes fCoeff α y t)) x = 0) →
        (∀ α ∈ Ioo (0 : ℝ) 1, ∀ t : ℝ,
          forwardSolution D modes fCoeff α 0 t = 0 ∧
            forwardSolution D modes fCoeff α Real.pi t = 0) →
        (∀ α ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ,
          forwardSolution D modes fCoeff α x 0 = finiteModeInitial modes fCoeff x) →
        InjOn (measurementMap D modes fCoeff x₀ t₁) (Ioo 0 1)) := by
  intro hthm
  let D : ℝ := 1 / 100
  let T : ℝ := 2
  let modes : Finset ℕ := {1}
  let fCoeff : ℕ → ℝ := fun n ↦ if n = 1 then 1 else 0
  let x₀ : ℝ := Real.pi / 2
  let t₁ : ℝ := 1
  have hmodes_pos : ∀ n ∈ modes, 0 < n := by
    intro n hn; simp only [modes, Finset.mem_singleton] at hn; omega
  have hinj := hthm D T modes fCoeff x₀ t₁ (by norm_num) (by norm_num) ⟨1, by simp [modes]⟩
    hmodes_pos
    (fun n hn ↦ by simp only [modes, Finset.mem_singleton] at hn; subst hn; simp [fCoeff])
    (memLp_finiteModeInitial modes fCoeff)
    (fun m hm ↦ finiteModeInitial_fourier_coeff hmodes_pos fCoeff hm)
    (fun n hn x hx ↦ by
      simp only [modes, Finset.mem_singleton] at hn; subst hn
      simp only [fCoeff, ↓reduceIte, one_mul, Nat.cast_one]
      exact (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le)
    ⟨half_pos Real.pi_pos, by dsimp [x₀]; linarith [Real.pi_pos]⟩
    (fun n hn ↦ by simp only [modes, Finset.mem_singleton] at hn; subst hn; simp [x₀])
    (by norm_num [t₁, T])
    (fun α hα x _ t ht ↦ forwardSolution_solves_tfde D modes fCoeff hα.1 hα.2 x ht.1)
    (fun α _ t ↦ ⟨forwardSolution_boundary_zero D modes fCoeff α t,
      forwardSolution_boundary_pi D modes fCoeff α t⟩)
    (fun α hα x ↦ forwardSolution_initial D modes fCoeff hα.1 x)
  exact theorem_two_counterexample_all_points.2.1 hinj

/-- For every eigenmode $n \ge 2$ and any nonzero coefficient $c \neq 0$, the product
$c \sin(n x)$ changes sign on $(0, \pi)$ and hence cannot be nonnegative throughout
$(0, \pi)$. -/
theorem higher_mode_sign_change_on_Ioo {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ≠ 0) :
    ¬ (∀ x ∈ Ioo (0 : ℝ) Real.pi, 0 ≤ c * Real.sin ((n : ℝ) * x)) := by
  intro hall
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let x₁ : ℝ := Real.pi / (2 * (n : ℝ))
  let x₂ : ℝ := 3 * Real.pi / (2 * (n : ℝ))
  have hx₁ : x₁ ∈ Ioo (0 : ℝ) Real.pi := by
    refine ⟨div_pos Real.pi_pos (by linarith), ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hx₂ : x₂ ∈ Ioo (0 : ℝ) Real.pi := by
    refine ⟨div_pos (by linarith [Real.pi_pos]) (by linarith), ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]
  have hs1 : Real.sin ((n : ℝ) * x₁) = 1 := by
    have harg : (n : ℝ) * x₁ = Real.pi / 2 := by dsimp [x₁]; field_simp [hn_pos.ne']
    rw [harg, Real.sin_pi_div_two]
  have hs2 : Real.sin ((n : ℝ) * x₂) = -1 := by
    have harg : (n : ℝ) * x₂ = Real.pi / 2 + Real.pi := by
      dsimp [x₂]; field_simp [hn_pos.ne']; ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_two]
  have h1 := hall x₁ hx₁
  have h2 := hall x₂ hx₂
  rw [hs1, mul_one] at h1
  rw [hs2, mul_neg_one] at h2
  exact hc (le_antisymm (by linarith) h1)

/-! ### Closed-form algebraic evaluations for two test configurations -/

/-- With $D = 1/10$, $f(x) = \frac{1}{2} \sin(2 x)$, $x_0 = \pi/4$, and $t_1 = 2$, the
measurement map satisfies $F(\alpha) = \frac{1}{2} E_\alpha(-2^{1+\alpha}/5)$ for all
$\alpha \in \mathbb{R}$. -/
theorem example_one_measurementMap_eq (α : ℝ) :
    measurementMap (1 / 10) {2} (fun n ↦ if n = 2 then 1 / 2 else 0) (Real.pi / 4) 2 α =
      (1 / 2 : ℝ) * Real.mittagLefflerOne α (-((2 : ℝ) ^ (1 + α) / 5)) := by
  rw [measurementMap_def, forwardSolution_def, Finset.sum_singleton]
  have hsin : Real.sin ((2 : ℝ) * (Real.pi / 4)) = 1 := by
    rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have harg : -(1 / 10 : ℝ) * ((2 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ α = -((2 : ℝ) ^ (1 + α) / 5) := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
    norm_num
    ring
  simp only [↓reduceIte, Nat.cast_ofNat, hsin, mul_one]
  congr 1
  rw [← harg]
  norm_num

/-- At the left endpoint $\alpha = 0$, the measurement map with $D = 1/10$,
$f(x) = \frac{1}{2} \sin(2 x)$, $x_0 = \pi/4$, and $t_1 = 2$ equals
$\frac{1}{2} \sum_{k=0}^\infty (-2/5)^k = 5/14$. -/
theorem example_one_endpoint_zero :
    measurementMap (1 / 10) {2} (fun n ↦ if n = 2 then 1 / 2 else 0) (Real.pi / 4) 2 0 =
      (1 / 2 : ℝ) * ∑' k : ℕ, (-2 / 5 : ℝ) ^ k ∧
    measurementMap (1 / 10) {2} (fun n ↦ if n = 2 then 1 / 2 else 0) (Real.pi / 4) 2 0 =
      5 / 14 := by
  have hml : Real.mittagLefflerOne 0 (-((2 : ℝ) ^ (1 + (0 : ℝ)) / 5)) =
      ∑' k : ℕ, (-2 / 5 : ℝ) ^ k := by
    have harg : -((2 : ℝ) ^ (1 + (0 : ℝ)) / 5) = -2 / 5 := by norm_num
    rw [harg, Real.mittagLefflerOne_def, Real.mittagLeffler_def, Complex.mittagLeffler_def]
    have hterm : (fun k : ℕ ↦ ((-2 / 5 : ℝ) : ℂ) ^ k / Complex.Gamma ((0 : ℂ) * k + 1)) =
        fun k : ℕ ↦ ((((-2 / 5 : ℝ) ^ k) : ℝ) : ℂ) := by
      ext k
      simp [Complex.Gamma_one]
    simp only [Complex.ofReal_zero, Complex.ofReal_one]
    rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have h1 : measurementMap (1 / 10) {2} (fun n ↦ if n = 2 then 1 / 2 else 0) (Real.pi / 4) 2 0 =
      (1 / 2 : ℝ) * ∑' k : ℕ, (-2 / 5 : ℝ) ^ k := by
    rw [example_one_measurementMap_eq 0, hml]
  refine ⟨h1, ?_⟩
  rw [h1, tsum_geometric_of_abs_lt_one (r := (-2 / 5 : ℝ)) (by norm_num)]
  norm_num

/-- At the right endpoint $\alpha = 1$, the measurement map with $D = 1/10$,
$f(x) = \frac{1}{2} \sin(2 x)$, $x_0 = \pi/4$, and $t_1 = 2$ equals
$\frac{1}{2} e^{-4/5}$. -/
theorem example_one_endpoint_one :
    measurementMap (1 / 10) {2} (fun n ↦ if n = 2 then 1 / 2 else 0) (Real.pi / 4) 2 1 =
      (1 / 2 : ℝ) * Real.exp (-(4 / 5 : ℝ)) := by
  rw [example_one_measurementMap_eq, Real.mittagLefflerOne_one]
  norm_num

/-- With $D = 1/20$ and $f(x) = 2 \sin(x) + \frac{1}{2} \sin(3 x)$, the forward solution equals
$u(\alpha)(x, t) = 2 E_\alpha(-0.05 t^\alpha) \sin(x) + \frac{1}{2} E_\alpha(-0.45 t^\alpha)
\sin(3 x)$. -/
theorem example_two_forwardSolution_eq (α x t : ℝ) :
    forwardSolution (1 / 20) {1, 3}
        (fun n ↦ if n = 1 then 2 else if n = 3 then 1 / 2 else 0) α x t =
      2 * Real.mittagLefflerOne α (-(1 / 20 : ℝ) * t ^ α) * Real.sin x +
        (1 / 2 : ℝ) * Real.mittagLefflerOne α (-(9 / 20 : ℝ) * t ^ α) * Real.sin (3 * x) := by
  rw [forwardSolution_def, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
  simp only [↓reduceIte, show (3 : ℕ) ≠ 1 by decide, Nat.cast_one, Nat.cast_ofNat, one_mul]
  have h1 : -(1 / 20 : ℝ) * (1 : ℝ) ^ 2 * t ^ α = -(1 / 20 : ℝ) * t ^ α := by ring
  have h2 : -(1 / 20 : ℝ) * (3 : ℝ) ^ 2 * t ^ α = -(9 / 20 : ℝ) * t ^ α := by ring
  rw [h1, h2]

/-- With $D = 1/20$, $f(x) = 2 \sin(x) + \frac{1}{2} \sin(3 x)$, $x_0 = \pi/6$, and $t_1 = 10$,
the measurement map equals
$F(\alpha) = E_\alpha(-0.05 \cdot 10^\alpha) + \frac{1}{2} E_\alpha(-0.45 \cdot 10^\alpha)$. -/
theorem example_two_measurementMap_eq (α : ℝ) :
    measurementMap (1 / 20) {1, 3}
        (fun n ↦ if n = 1 then 2 else if n = 3 then 1 / 2 else 0) (Real.pi / 6) 10 α =
      Real.mittagLefflerOne α (-(1 / 20 : ℝ) * (10 : ℝ) ^ α) +
        (1 / 2 : ℝ) * Real.mittagLefflerOne α (-(9 / 20 : ℝ) * (10 : ℝ) ^ α) := by
  rw [measurementMap_def, example_two_forwardSolution_eq, Real.sin_pi_div_six]
  have hsin3 : Real.sin (3 * (Real.pi / 6)) = 1 := by
    rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [hsin3]
  ring

end Papers.arxiv_2111_13017
