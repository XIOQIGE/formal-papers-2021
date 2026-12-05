module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Aïcha Balhag, Zaki Chbani,
   and Hassan Riahi, "Damped inertial dynamics with vanishing Tikhonov regularization: strong
   asymptotic convergence towards the minimum norm solution", arXiv:2108.00203v1 (2021),
   https://arxiv.org/abs/2108.00203 (J. Differential Equations, 2022, DOI
   https://doi.org/10.1016/j.jde.2021.12.005). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import Papers.arxiv_2108_00203.StandingAssumptions

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2108_00203.CauchyWellPosed
import Papers.arxiv_2108_00203.TikhonovTrajectory

/-!
# Polynomial and Inverse-Square Regularization Schedules for `(TRIGS)`

Convergence rates of objective values, squared distance to the Tikhonov curve, and strong
trajectory convergence towards the minimum-norm global minimizer on an arbitrary real Hilbert space
`H` for `(TRIGS)` under polynomial schedules `\varepsilon(t) = t^{-p}` (`0 < p < 2`), the balanced
compromise exponent `p = 2 / 3`, and the boundary inverse-square schedule
`\varepsilon(t) = c_0 / t^2` (`p = 2`):

1. **Differential equation schedule rewrites**: `sqrt_rpow_neg_eq`, `isTrigsSol_rpow_neg_iff`, and
   `isTrigsSol_two_thirds_iff` rewrite `\delta \sqrt{t^{-p}}` as `\delta / t^{p/2}` and `t^{-p}` as
   `1 / t^p` on `[t_0, +\infty)` (`t_0 > 0`).
2. **Polynomial schedules `0 < p < 2`**:
   `trigs_rpow_neg_value_isBigO_min`, `trigs_rpow_neg_value_isBigO`,
   `trigs_rpow_neg_value_isBigO_one_div`, `trigs_rpow_neg_tikhonov_dist_sq_isBigO`,
   `trigs_rpow_neg_tendsto_trigsMinNorm`, and `trigs_rpow_neg_convergence`.
3. **Balanced compromise schedule `p = 2 / 3`**:
   `trigs_two_thirds_convergence` establishes simultaneous `O(t^{-2/3})` objective and Tikhonov
   tracking rates together with strong convergence `x(t) \to x^*`.
4. **Boundary inverse-square schedule `\varepsilon(t) = c_0 / t^2` (`p = 2`)**:
   `trigs_div_sq_value_isBigO_min_of_isControlledDecayH1`,
   `trigs_div_sq_value_isBigO_of_isControlledDecayH1`, and
   `exists_c0_trigs_div_sq_value_isBigO` establish `O(1 / t^2)` objective decay under
   `(\mathcal{H}_1)`, and hence for every `c_0 \ge C_0(\delta, t_0) > 0`.
5. **Non-stationary Hilbert space witness**: `exists_nontrivial_trigs_rpow_neg_witness` constructs
   a non-stationary global `(TRIGS)` trajectory starting at `(0, 0)` on any nontrivial real Hilbert
   space `H` converging strongly to `x^* \ne 0` with the polynomial rates above.

## Main declarations

* `Papers.arxiv_2108_00203.sqrt_rpow_neg_eq`, `Papers.arxiv_2108_00203.isTrigsSol_rpow_neg_iff`,
  `Papers.arxiv_2108_00203.isTrigsSol_two_thirds_iff`.
* `Papers.arxiv_2108_00203.trigs_rpow_neg_value_isBigO_min`,
  `Papers.arxiv_2108_00203.trigs_rpow_neg_value_isBigO`,
  `Papers.arxiv_2108_00203.trigs_rpow_neg_value_isBigO_one_div`,
  `Papers.arxiv_2108_00203.trigs_rpow_neg_tikhonov_dist_sq_isBigO`,
  `Papers.arxiv_2108_00203.trigs_rpow_neg_tendsto_trigsMinNorm`,
  `Papers.arxiv_2108_00203.trigs_rpow_neg_convergence`.
* `Papers.arxiv_2108_00203.trigs_two_thirds_convergence`.
* `Papers.arxiv_2108_00203.trigs_div_sq_value_isBigO_min_of_isControlledDecayH1`,
  `Papers.arxiv_2108_00203.trigs_div_sq_value_isBigO_of_isControlledDecayH1`,
  `Papers.arxiv_2108_00203.exists_c0_trigs_div_sq_value_isBigO`.
* `Papers.arxiv_2108_00203.exists_nontrivial_trigs_rpow_neg_witness`.

## Source correspondence

* `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex`:
  - Model convergence theorem (`\label{thm:model-a}`, lines 380–393) and polynomial schedule
    theorem (`\label{thm:model-aa}`, lines 837–968): `Papers.arxiv_2108_00203.sqrt_rpow_neg_eq`,
    `Papers.arxiv_2108_00203.isTrigsSol_rpow_neg_iff`,
    `Papers.arxiv_2108_00203.trigs_rpow_neg_value_isBigO_min`,
    `Papers.arxiv_2108_00203.trigs_rpow_neg_value_isBigO`,
    `Papers.arxiv_2108_00203.trigs_rpow_neg_value_isBigO_one_div`,
    `Papers.arxiv_2108_00203.trigs_rpow_neg_tikhonov_dist_sq_isBigO`,
    `Papers.arxiv_2108_00203.trigs_rpow_neg_tendsto_trigsMinNorm`,
    `Papers.arxiv_2108_00203.trigs_rpow_neg_convergence`.
  - Compromise exponent `p = 2 / 3` corollary (`\label{thm:model-b}`, lines 1048–1059):
    `Papers.arxiv_2108_00203.isTrigsSol_two_thirds_iff`,
    `Papers.arxiv_2108_00203.trigs_two_thirds_convergence`.
  - Repaired boundary `p = 2` remark (lines 981–986):
    `Papers.arxiv_2108_00203.trigs_div_sq_value_isBigO_min_of_isControlledDecayH1`,
    `Papers.arxiv_2108_00203.trigs_div_sq_value_isBigO_of_isControlledDecayH1`,
    `Papers.arxiv_2108_00203.exists_c0_trigs_div_sq_value_isBigO`.

## Formalization Notes

* `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex` (arXiv:2108.00203v1, Section 3, Remark lines 981–986):
  the remark states that taking `\varepsilon(t) = c / t^2` with `c` sufficiently small satisfies
  `(\mathcal{H}_1)` and yields `f(x(t)) - \min_{\mathcal{H}} f = O(1 / t^2)`. As established in
  `Papers.arxiv_2108_00203.not_isControlledDecayH1_div_sq_of_le`, `(\mathcal{H}_1)` fails whenever
  `0 < c \le 9 / \delta^2` because `\frac{d}{dt}(1 / \sqrt{c / t^2}) = 1 / \sqrt{c} \ge \delta / 3`
  exceeds `\min(2\lambda - \delta, \delta - \frac{a+1}{a}\lambda) < \delta / 3`. Conversely,
  `Papers.arxiv_2108_00203.exists_c0_trigs_div_sq_value_isBigO` proves the `O(1 / t^2)` objective
  value
  rate for `c` sufficiently large (`c \ge C_0(\delta, t_0) > 0`).
-/

public noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2108_00203

/-! ### Differential equation schedule rewrites -/

/-- For `t > 0` and any real exponent `p`, `\sqrt{t^{-p}} = t^{-(p/2)}` and
`(t^{p/2})^{-1} = \sqrt{t^{-p}}`. -/
theorem sqrt_rpow_neg_eq {t : ℝ} (ht : 0 < t) (p : ℝ) :
    Real.sqrt (t ^ (-p)) = t ^ (-(p / 2)) ∧ (t ^ (p / 2))⁻¹ = Real.sqrt (t ^ (-p)) := by
  have h1 : Real.sqrt (t ^ (-p)) = t ^ (-(p / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    congr 1
    ring
  exact ⟨h1, by rw [h1, Real.rpow_neg ht.le]⟩

private lemma isBigO_of_eventually_nonneg_le {g h k : ℝ → ℝ}
    (hbound : ∀ᶠ t in atTop, 0 ≤ g t ∧ g t ≤ h t)
    (hh : Asymptotics.IsBigO atTop h k) :
    Asymptotics.IsBigO atTop g k := by
  refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound 1 ?_) hh
  filter_upwards [hbound] with t ⟨hg, hle⟩
  rw [one_mul, Real.norm_of_nonneg hg, Real.norm_of_nonneg (hg.trans hle)]
  exact hle

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For `t₀ > 0`, `IsTrigsSol f (fun t ↦ t ^ (-p)) δ x x' x'' t₀` is equivalent on `[t₀, +∞)` to
the explicit polynomial-damping differential equation
`x''(t) + (δ / t ^ (p / 2)) • x'(t) + ∇f(x(t)) + (1 / t ^ p) • x(t) = 0`. -/
theorem isTrigsSol_rpow_neg_iff {f : H → ℝ} {δ p t₀ : ℝ} (ht₀ : 0 < t₀)
    {x x' x'' : ℝ → H} :
    IsTrigsSol f (fun t ↦ t ^ (-p)) δ x x' x'' t₀ ↔
      (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
        (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
        ∀ t ≥ t₀,
          x'' t + (δ / t ^ (p / 2)) • x' t + gradient f (x t) + (1 / t ^ p) • x t = 0 := by
  rw [isTrigsSol_iff]
  refine Iff.and Iff.rfl (Iff.and Iff.rfl (forall₂_congr fun t ht ↦ ?_))
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hdamp : δ * Real.sqrt (t ^ (-p)) = δ / t ^ (p / 2) := by
    rw [← (sqrt_rpow_neg_eq ht_pos p).2]
    exact (div_eq_mul_inv δ (t ^ (p / 2))).symm
  have hreg : t ^ (-p) = 1 / t ^ p := by
    rw [Real.rpow_neg ht_pos.le, one_div]
  rw [hdamp, hreg]

/-- For `t₀ > 0` and `p = 2 / 3`, `IsTrigsSol f (fun t ↦ t ^ (-(2 / 3 : ℝ))) δ x x' x'' t₀` is
equivalent on `[t₀, +∞)` to
`x''(t) + (δ / t ^ (1 / 3 : ℝ)) • x'(t) + ∇f(x(t)) + (1 / t ^ (2 / 3 : ℝ)) • x(t) = 0`. -/
theorem isTrigsSol_two_thirds_iff {f : H → ℝ} {δ t₀ : ℝ} (ht₀ : 0 < t₀)
    {x x' x'' : ℝ → H} :
    IsTrigsSol f (fun t ↦ t ^ (-(2 / 3 : ℝ))) δ x x' x'' t₀ ↔
      (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
        (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
        ∀ t ≥ t₀,
          x'' t + (δ / t ^ (1 / 3 : ℝ)) • x' t + gradient f (x t) +
            (1 / t ^ (2 / 3 : ℝ)) • x t = 0 := by
  rw [isTrigsSol_rpow_neg_iff ht₀]
  have hexp : (2 / 3 : ℝ) / 2 = 1 / 3 := by norm_num
  rw [hexp]

/-! ### Polynomial schedule `ε(t) = t ^ (-p)` (`0 < p < 2`) -/

private lemma exists_lyapunovEnergy_rpow_neg_isBigO {f : H → ℝ} (hf : IsConvexC1Min f)
    {δ p t₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀)
    {x x' x'' : ℝ → H} (hsol : IsTrigsSol f (fun t ↦ t ^ (-p)) δ x x' x'' t₀) :
    ∃ τ : ℝ → ℝ,
      Asymptotics.IsBigO atTop
        (lyapunovEnergy f (fun s ↦ s ^ (-p)) τ x x')
        (fun t ↦ t ^ (-(p + 2) / 2)) := by
  obtain ⟨a, c, lam, t₁, hH1⟩ := exists_h1_rpow_neg hδ hp₀ hp₂ ht₀
  let ε : ℝ → ℝ := fun s ↦ s ^ (-p)
  let τ : ℝ → ℝ := fun s ↦ lam * Real.sqrt (ε s)
  have he₁ : 0 ≤ lyapunovEnergy f ε τ x x' t₁ :=
    lyapunovEnergy_nonneg hf.convexOn hf.continuous τ x x' (hH1.schedule.pos hH1.le_start)
  have hRhs := lyapEnergyRhs_rpow_neg_isBigO hp₀ hp₂ ht₀ hH1 (sq_nonneg ‖trigsMinNorm f‖) he₁
  refine ⟨τ, isBigO_of_eventually_nonneg_le ?_ hRhs⟩
  filter_upwards [eventually_ge_atTop t₁] with t ht
  exact ⟨lyapunovEnergy_nonneg hf.convexOn hf.continuous τ x x'
    (hH1.schedule.pos (hH1.le_start.trans ht)), trigs_lyapunov_bound hf hH1 hsol ht⟩

private lemma exists_lyapunovEnergy_div_rpow_neg_isBigO {f : H → ℝ} (hf : IsConvexC1Min f)
    {δ p t₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀)
    {x x' x'' : ℝ → H} (hsol : IsTrigsSol f (fun t ↦ t ^ (-p)) δ x x' x'' t₀) :
    ∃ τ : ℝ → ℝ,
      Asymptotics.IsBigO atTop
        (fun t ↦ lyapunovEnergy f (fun s ↦ s ^ (-p)) τ x x' t / t ^ (-p))
        (fun t ↦ t ^ (-((2 - p) / 2))) := by
  obtain ⟨τ, hE⟩ := exists_lyapunovEnergy_rpow_neg_isBigO hf hδ hp₀ hp₂ ht₀ hsol
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hE
  refine ⟨τ, Asymptotics.IsBigO.of_bound (max C 0) ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℝ)] with t htC ht1
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht1
  have hε_pos : 0 < t ^ (-p) := Real.rpow_pos_of_pos ht_pos (-p)
  have hrpow1_nn : 0 ≤ t ^ (-(p + 2) / 2) := Real.rpow_nonneg ht_pos.le _
  have hrpow2_nn : 0 ≤ t ^ (-((2 - p) / 2)) := Real.rpow_nonneg ht_pos.le _
  have hle_max : ‖lyapunovEnergy f (fun s ↦ s ^ (-p)) τ x x' t‖ ≤
      max C 0 * t ^ (-(p + 2) / 2) := by
    rw [Real.norm_of_nonneg hrpow1_nn] at htC
    exact htC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hrpow1_nn)
  have hdiv := div_le_div_of_nonneg_right hle_max hε_pos.le
  have hpow_div : t ^ (-(p + 2) / 2) / t ^ (-p) = t ^ (-((2 - p) / 2)) := by
    rw [← Real.rpow_sub ht_pos]
    congr 1
    ring
  rw [norm_div, Real.norm_of_nonneg hε_pos.le, Real.norm_of_nonneg hrpow2_nn]
  calc ‖lyapunovEnergy f (fun s ↦ s ^ (-p)) τ x x' t‖ / t ^ (-p)
      ≤ max C 0 * t ^ (-(p + 2) / 2) / t ^ (-p) := hdiv
    _ = max C 0 * (t ^ (-(p + 2) / 2) / t ^ (-p)) := mul_div_assoc _ _ _
    _ = max C 0 * t ^ (-((2 - p) / 2)) := by rw [hpow_div]

/-- Under `IsConvexC1Min f`, `0 < δ`, `0 < p < 2`, and `0 < t₀`, every `(TRIGS)` trajectory on
`[t₀, +∞)` with polynomial schedule `ε(t) = t ^ (-p)` satisfies
`f(x(t)) - f(trigsMinNorm f) =O[atTop] (fun t ↦ t ^ (-p))`. -/
theorem trigs_rpow_neg_value_isBigO_min {f : H → ℝ} (hf : IsConvexC1Min f)
    {δ p t₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀)
    {x x' x'' : ℝ → H} (hsol : IsTrigsSol f (fun t ↦ t ^ (-p)) δ x x' x'' t₀) :
    Asymptotics.IsBigO atTop (fun t ↦ f (x t) - f (trigsMinNorm f))
      (fun t ↦ t ^ (-p)) := by
  obtain ⟨τ, hE⟩ := exists_lyapunovEnergy_rpow_neg_isBigO hf hδ hp₀ hp₂ ht₀ hsol
  have hrpow : Asymptotics.IsBigO atTop (fun t : ℝ ↦ t ^ (-(p + 2) / 2))
      (fun t ↦ t ^ (-p)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht1
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hreg : Asymptotics.IsBigO atTop (fun t : ℝ ↦ t ^ (-p) / 2 * ‖trigsMinNorm f‖ ^ 2)
      (fun t ↦ t ^ (-p)) := by
    refine Asymptotics.IsBigO.of_bound (‖trigsMinNorm f‖ ^ 2 / 2) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht1
    have hε_nn : 0 ≤ t ^ (-p) := Real.rpow_nonneg ht_pos.le _
    have hterm_nn : 0 ≤ t ^ (-p) / 2 * ‖trigsMinNorm f‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hterm_nn, Real.norm_of_nonneg hε_nn]
    linarith
  refine isBigO_of_eventually_nonneg_le ?_ ((hE.trans hrpow).add hreg)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht1
  exact ⟨sub_nonneg.mpr (isMinOn_trigsMinNorm hf (Set.mem_univ (x t))),
    sub_min_le_lyapunovEnergy_add (ε := fun s ↦ s ^ (-p)) hf τ x x'
      (Real.rpow_pos_of_pos ht_pos (-p))⟩

/-- Under `IsConvexC1Min f`, `0 < δ`, `0 < p < 2`, and `0 < t₀`, every `(TRIGS)` trajectory on
`[t₀, +∞)` with polynomial schedule `ε(t) = t ^ (-p)` satisfies
`f(x(t)) - sInf (Set.range f) =O[atTop] (fun t ↦ t ^ (-p))`. -/
theorem trigs_rpow_neg_value_isBigO {f : H → ℝ} (hf : IsConvexC1Min f)
    {δ p t₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀)
    {x x' x'' : ℝ → H} (hsol : IsTrigsSol f (fun t ↦ t ^ (-p)) δ x x' x'' t₀) :
    Asymptotics.IsBigO atTop (fun t ↦ f (x t) - sInf (Set.range f))
      (fun t ↦ t ^ (-p)) := by
  simp_rw [sInf_range_eq_trigsMinNorm hf]
  exact trigs_rpow_neg_value_isBigO_min hf hδ hp₀ hp₂ ht₀ hsol

/-- Reciprocal-power form of the polynomial objective value convergence rate: under
`IsConvexC1Min f`, `0 < δ`, `0 < p < 2`, and `0 < t₀`, every `(TRIGS)` trajectory for
`ε(t) = t ^ (-p)` satisfies `f(x(t)) - sInf (Set.range f) =O[atTop] (fun t ↦ 1 / t ^ p)`. -/
theorem trigs_rpow_neg_value_isBigO_one_div {f : H → ℝ} (hf : IsConvexC1Min f)
    {δ p t₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀)
    {x x' x'' : ℝ → H} (hsol : IsTrigsSol f (fun t ↦ t ^ (-p)) δ x x' x'' t₀) :
    Asymptotics.IsBigO atTop (fun t ↦ f (x t) - sInf (Set.range f))
      (fun t ↦ 1 / t ^ p) := by
  refine (trigs_rpow_neg_value_isBigO hf hδ hp₀ hp₂ ht₀ hsol).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht1
  rw [Real.rpow_neg ht_pos.le, one_div]

/-- Under `IsConvexC1Min f`, `0 < δ`, `0 < p < 2`, and `0 < t₀`, every `(TRIGS)` trajectory on
`[t₀, +∞)` with polynomial schedule `ε(t) = t ^ (-p)` tracks the Tikhonov curve at squared rate
`‖x(t) - trigsTikhonovPoint f (fun s ↦ s ^ (-p)) t‖ ^ 2 =O[atTop] (fun t ↦ t ^ (-((2 - p) / 2)))`.
-/
theorem trigs_rpow_neg_tikhonov_dist_sq_isBigO {f : H → ℝ} (hf : IsConvexC1Min f)
    {δ p t₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀)
    {x x' x'' : ℝ → H} (hsol : IsTrigsSol f (fun t ↦ t ^ (-p)) δ x x' x'' t₀) :
    Asymptotics.IsBigO atTop
      (fun t ↦ ‖x t - trigsTikhonovPoint f (fun s ↦ s ^ (-p)) t‖ ^ 2)
      (fun t ↦ t ^ (-((2 - p) / 2))) := by
  obtain ⟨τ, hdiv⟩ := exists_lyapunovEnergy_div_rpow_neg_isBigO hf hδ hp₀ hp₂ ht₀ hsol
  refine isBigO_of_eventually_nonneg_le ?_ (hdiv.const_mul_left 2)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht1
  have hbound := norm_sub_trigsTikhonovPoint_sq_le (ε := fun s ↦ s ^ (-p))
    hf.convexOn hf.continuous τ x x' (Real.rpow_pos_of_pos ht_pos (-p))
  exact ⟨sq_nonneg _, by simpa only [mul_div_assoc] using hbound⟩

/-- Under `IsConvexC1Min f`, `0 < δ`, `0 < p < 2`, and `0 < t₀`, every `(TRIGS)` trajectory on
`[t₀, +∞)` with polynomial schedule `ε(t) = t ^ (-p)` converges strongly in `H` to the
minimum-norm global minimizer `trigsMinNorm f` as `t → +∞`. -/
theorem trigs_rpow_neg_tendsto_trigsMinNorm {f : H → ℝ} (hf : IsConvexC1Min f)
    {δ p t₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀)
    {x x' x'' : ℝ → H} (hsol : IsTrigsSol f (fun t ↦ t ^ (-p)) δ x x' x'' t₀) :
    Tendsto x atTop (𝓝 (trigsMinNorm f)) := by
  obtain ⟨τ, hdiv⟩ := exists_lyapunovEnergy_div_rpow_neg_isBigO hf hδ hp₀ hp₂ ht₀ hsol
  have hlim : Tendsto (fun t ↦ lyapunovEnergy f (fun s ↦ s ^ (-p)) τ x x' t / t ^ (-p))
      atTop (𝓝 0) :=
    hdiv.trans_tendsto (tendsto_rpow_neg_atTop (by linarith : 0 < (2 - p) / 2))
  exact tendsto_trigsMinNorm_of_tendsto_lyapunovEnergy_div hf
    (isTikhonovSchedule_rpow_neg hp₀ ht₀) hlim

/-- **Combined convergence theorem for polynomial schedules `0 < p < 2`**: under
`IsConvexC1Min f`, `0 < δ`, `0 < p < 2`, and `0 < t₀`, every `(TRIGS)` solution trajectory on
`[t₀, +∞)` for `ε(t) = t ^ (-p)` simultaneously satisfies:
1. `f(x(t)) - sInf (Set.range f) =O[atTop] (fun t ↦ t ^ (-p))`,
2. `‖x(t) - trigsTikhonovPoint f (fun s ↦ s ^ (-p)) t‖ ^ 2` is
   `=O[atTop] (fun t ↦ t ^ (-((2 - p) / 2)))`,
3. strong convergence `Tendsto x atTop (𝓝 (trigsMinNorm f))`. -/
theorem trigs_rpow_neg_convergence {f : H → ℝ} (hf : IsConvexC1Min f)
    {δ p t₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀)
    {x x' x'' : ℝ → H} (hsol : IsTrigsSol f (fun t ↦ t ^ (-p)) δ x x' x'' t₀) :
    Asymptotics.IsBigO atTop (fun t ↦ f (x t) - sInf (Set.range f)) (fun t ↦ t ^ (-p)) ∧
      Asymptotics.IsBigO atTop
        (fun t ↦ ‖x t - trigsTikhonovPoint f (fun s ↦ s ^ (-p)) t‖ ^ 2)
        (fun t ↦ t ^ (-((2 - p) / 2))) ∧
      Tendsto x atTop (𝓝 (trigsMinNorm f)) :=
  ⟨trigs_rpow_neg_value_isBigO hf hδ hp₀ hp₂ ht₀ hsol,
    trigs_rpow_neg_tikhonov_dist_sq_isBigO hf hδ hp₀ hp₂ ht₀ hsol,
    trigs_rpow_neg_tendsto_trigsMinNorm hf hδ hp₀ hp₂ ht₀ hsol⟩

/-! ### Balanced compromise exponent `p = 2 / 3` -/

/-- **Balanced `p = 2 / 3` convergence rate**: under `IsConvexC1Min f`, `0 < δ`, and `0 < t₀`,
every `(TRIGS)` solution trajectory on `[t₀, +∞)` with `ε(t) = t ^ (-(2 / 3 : ℝ))` achieves the
simultaneous `O(t ^ (-2/3))` rate for both `f(x(t)) - sInf (Set.range f)` and
`‖x(t) - trigsTikhonovPoint f (fun s ↦ s ^ (-(2 / 3 : ℝ))) t‖ ^ 2`, and converges strongly in `H`
to `trigsMinNorm f`. -/
theorem trigs_two_thirds_convergence {f : H → ℝ} (hf : IsConvexC1Min f)
    {δ t₀ : ℝ} (hδ : 0 < δ) (ht₀ : 0 < t₀)
    {x x' x'' : ℝ → H}
    (hsol : IsTrigsSol f (fun t ↦ t ^ (-(2 / 3 : ℝ))) δ x x' x'' t₀) :
    Asymptotics.IsBigO atTop (fun t ↦ f (x t) - sInf (Set.range f))
        (fun t ↦ t ^ (-(2 / 3 : ℝ))) ∧
      Asymptotics.IsBigO atTop
        (fun t ↦ ‖x t - trigsTikhonovPoint f (fun s ↦ s ^ (-(2 / 3 : ℝ))) t‖ ^ 2)
        (fun t ↦ t ^ (-(2 / 3 : ℝ))) ∧
      Tendsto x atTop (𝓝 (trigsMinNorm f)) := by
  have h := trigs_rpow_neg_convergence hf hδ (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (2 / 3 : ℝ) < 2) ht₀ hsol
  have hexp : -((2 - (2 / 3 : ℝ)) / 2) = -(2 / 3 : ℝ) := by norm_num
  rwa [hexp] at h

/-! ### Repaired boundary inverse-square schedule `ε(t) = c₀ / t ^ 2` (`p = 2`) -/

/-- Under `IsConvexC1Min f`, `0 < c₀`, `0 < t₀`, and the strengthened controlled-decay condition
`IsControlledDecayH1 δ lam a c (fun t ↦ c₀ / t ^ 2) t₀ t₁`, every `(TRIGS)` trajectory for the
inverse-square schedule `ε(t) = c₀ / t ^ 2` achieves the fast objective value decay rate
`f(x(t)) - f(trigsMinNorm f) =O[atTop] (fun t ↦ 1 / t ^ 2)`. -/
theorem trigs_div_sq_value_isBigO_min_of_isControlledDecayH1 {f : H → ℝ}
    (hf : IsConvexC1Min f) {δ lam a c c₀ t₀ t₁ : ℝ} (hc₀ : 0 < c₀) (ht₀ : 0 < t₀)
    (hH1 : IsControlledDecayH1 δ lam a c (fun t ↦ c₀ / t ^ 2) t₀ t₁)
    {x x' x'' : ℝ → H} (hsol : IsTrigsSol f (fun t ↦ c₀ / t ^ 2) δ x x' x'' t₀) :
    Asymptotics.IsBigO atTop (fun t ↦ f (x t) - f (trigsMinNorm f))
      (fun t ↦ 1 / t ^ 2) := by
  let ε : ℝ → ℝ := fun t ↦ c₀ / t ^ 2
  let τ : ℝ → ℝ := fun s ↦ lam * Real.sqrt (ε s)
  have he₁ : 0 ≤ lyapunovEnergy f ε τ x x' t₁ :=
    lyapunovEnergy_nonneg hf.convexOn hf.continuous τ x x' (hH1.schedule.pos hH1.le_start)
  have hRhs := lyapEnergyRhs_div_sq_isBigO hc₀ ht₀ hH1 (sq_nonneg ‖trigsMinNorm f‖) he₁
  have hreg : Asymptotics.IsBigO atTop (fun t : ℝ ↦ ε t / 2 * ‖trigsMinNorm f‖ ^ 2)
      (fun t ↦ 1 / t ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (c₀ * ‖trigsMinNorm f‖ ^ 2 / 2)
      (Eventually.of_forall fun t ↦ ?_)
    have hinv_nn : 0 ≤ 1 / t ^ 2 := by positivity
    have hterm_nn : 0 ≤ (c₀ / t ^ 2) / 2 * ‖trigsMinNorm f‖ ^ 2 := by positivity
    dsimp only [ε]
    rw [Real.norm_of_nonneg hterm_nn, Real.norm_of_nonneg hinv_nn]
    linarith [show (c₀ / t ^ 2) / 2 * ‖trigsMinNorm f‖ ^ 2 =
      c₀ * ‖trigsMinNorm f‖ ^ 2 / 2 * (1 / t ^ 2) by ring]
  refine isBigO_of_eventually_nonneg_le ?_ (hRhs.add hreg)
  filter_upwards [eventually_ge_atTop t₁] with t ht
  have hε_pos : 0 < ε t := hH1.schedule.pos (hH1.le_start.trans ht)
  have hgap_le := sub_min_le_lyapunovEnergy_add (ε := ε) hf τ x x' hε_pos
  have hE_le := trigs_lyapunov_bound hf hH1 hsol ht
  exact ⟨sub_nonneg.mpr (isMinOn_trigsMinNorm hf (Set.mem_univ (x t))), by linarith⟩

/-- Under `IsConvexC1Min f`, `0 < c₀`, `0 < t₀`, and
`IsControlledDecayH1 δ lam a c (fun t ↦ c₀ / t ^ 2) t₀ t₁`, every `(TRIGS)` trajectory for
`ε(t) = c₀ / t ^ 2` satisfies `f(x(t)) - sInf (Set.range f) =O[atTop] (fun t ↦ 1 / t ^ 2)`. -/
theorem trigs_div_sq_value_isBigO_of_isControlledDecayH1 {f : H → ℝ}
    (hf : IsConvexC1Min f) {δ lam a c c₀ t₀ t₁ : ℝ} (hc₀ : 0 < c₀) (ht₀ : 0 < t₀)
    (hH1 : IsControlledDecayH1 δ lam a c (fun t ↦ c₀ / t ^ 2) t₀ t₁)
    {x x' x'' : ℝ → H} (hsol : IsTrigsSol f (fun t ↦ c₀ / t ^ 2) δ x x' x'' t₀) :
    Asymptotics.IsBigO atTop (fun t ↦ f (x t) - sInf (Set.range f))
      (fun t ↦ 1 / t ^ 2) := by
  simp_rw [sInf_range_eq_trigsMinNorm hf]
  exact trigs_div_sq_value_isBigO_min_of_isControlledDecayH1 hf hc₀ ht₀ hH1 hsol

/-- **Repaired inverse-square value rate (`p = 2`)**: for every `δ > 0` and `t₀ > 0`, there exists
a threshold `C₀ > 0` such that for every `c₀ ≥ C₀`, every objective `f : H → ℝ` satisfying
`IsConvexC1Min f`, and every `(TRIGS)` trajectory `x` on `[t₀, +∞)` for `ε(t) = c₀ / t ^ 2`,
`f(x(t)) - sInf (Set.range f) =O[atTop] (fun t ↦ 1 / t ^ 2)`. -/
theorem exists_c0_trigs_div_sq_value_isBigO {δ t₀ : ℝ} (hδ : 0 < δ) (ht₀ : 0 < t₀) :
    ∃ C₀ > 0, ∀ c₀ ≥ C₀, ∀ {f : H → ℝ}, IsConvexC1Min f →
      ∀ {x x' x'' : ℝ → H}, IsTrigsSol f (fun t ↦ c₀ / t ^ 2) δ x x' x'' t₀ →
        Asymptotics.IsBigO atTop (fun t ↦ f (x t) - sInf (Set.range f))
          (fun t ↦ 1 / t ^ 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_c0_isControlledDecayH1_div_sq hδ ht₀
  refine ⟨C₀, hC₀_pos, fun c₀ hc₀ {f} hf {x x' x''} hsol ↦ ?_⟩
  obtain ⟨a, c, lam, hH1⟩ := hC₀ c₀ hc₀
  exact trigs_div_sq_value_isBigO_of_isControlledDecayH1 hf
    (lt_of_lt_of_le hC₀_pos hc₀) ht₀ hH1 hsol

/-! ### Non-stationary Hilbert space witness -/

/-- Non-stationary joint witness on any nontrivial real Hilbert space `H`: for every `δ > 0`,
`0 < p < 2`, and `t₀ > 0`, there exist a nonzero minimizer `xStar ≠ 0` and a global `(TRIGS)`
solution trajectory `x` starting from rest at the origin (`x t₀ = 0`, `x' t₀ = 0`) for
`f(u) = 1 / 2 * ‖u - xStar‖ ^ 2` and `ε(t) = t ^ (-p)` that converges strongly to `xStar ≠ 0`
with the polynomial objective and Tikhonov tracking rates. -/
theorem exists_nontrivial_trigs_rpow_neg_witness [Nontrivial H]
    {δ p t₀ : ℝ} (hδ : 0 < δ) (hp₀ : 0 < p) (hp₂ : p < 2) (ht₀ : 0 < t₀) :
    ∃ (xStar : H) (x x' x'' : ℝ → H),
      xStar ≠ 0 ∧
      x t₀ = 0 ∧
      x' t₀ = 0 ∧
      IsConvexC1Min (fun u : H ↦ 1 / 2 * ‖u - xStar‖ ^ 2) ∧
      IsTrigsSol (fun u : H ↦ 1 / 2 * ‖u - xStar‖ ^ 2) (fun t ↦ t ^ (-p)) δ x x' x'' t₀ ∧
      Asymptotics.IsBigO atTop
        (fun t ↦ (1 / 2 * ‖x t - xStar‖ ^ 2) -
          sInf (Set.range (fun u : H ↦ 1 / 2 * ‖u - xStar‖ ^ 2)))
        (fun t ↦ t ^ (-p)) ∧
      Asymptotics.IsBigO atTop
        (fun t ↦ ‖x t - trigsTikhonovPoint (fun u : H ↦ 1 / 2 * ‖u - xStar‖ ^ 2)
          (fun s ↦ s ^ (-p)) t‖ ^ 2)
        (fun t ↦ t ^ (-((2 - p) / 2))) ∧
      Tendsto x atTop (𝓝 xStar) := by
  obtain ⟨xStar, hxStar⟩ := exists_ne (0 : H)
  let f : H → ℝ := fun u ↦ 1 / 2 * ‖u - xStar‖ ^ 2
  have hf : IsConvexC1Min f := isConvexC1Min_half_norm_sub_sq xStar
  have hLip : IsLipschitzOnBounded (gradient f) :=
    isLipschitzOnBounded_grad_half_norm_sub_sq xStar
  have hε : IsTikhonovSchedule (fun t ↦ t ^ (-p)) t₀ :=
    isTikhonovSchedule_rpow_neg hp₀ ht₀
  obtain ⟨x, x', x'', hx₀, hv₀, hsol, -, -, -⟩ :=
    existsUnique_trigsSol hf hLip hε hδ 0 0
  obtain ⟨hval, hdist, htend⟩ := trigs_rpow_neg_convergence hf hδ hp₀ hp₂ ht₀ hsol
  rw [trigsMinNorm_half_norm_sub_sq xStar] at htend
  exact ⟨xStar, x, x', x'', hxStar, hx₀, hv₀, hf, hsol, hval, hdist, htend⟩

end Hilbert

end Papers.arxiv_2108_00203

end
