module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.FastDecayComparison
public import Papers.arxiv_2108_11872.FastDecayPolyComparison
public import Papers.arxiv_2108_11872.Setup
public import Papers.arxiv_2108_11872.SlowDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Asymptotic Relative Sub-Optimality Limits for Gradient Descent vs. Ridge Regression

Formalization of the asymptotic limits of the relative sub-optimality
$\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta, k), \mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min}, k))$
as $d, n \to \infty$ with fixed aspect ratio $d / n = \gamma > 0$ and then as the class size
$k \to \infty$, covering both slow power-law eigenvalue decay (`RiskLimit:Formal`) and fast
exponential or fast power-law eigenvalue decay (`RiskLimit:Lower:Formal`).

## Main declarations

- `Papers.arxiv_2108_11872.relSuboptimality_uniform_upper`: $n, d, r$-independent upper bound
  on relative sub-optimality in terms of the eigenvalue trace when $s_1 = 1 > \lambda_{\star}$.
- `Papers.arxiv_2108_11872.slow_decay_riskLimit_part1`,
  `Papers.arxiv_2108_11872.slow_decay_riskLimit_part1_half`,
  `Papers.arxiv_2108_11872.slow_decay_riskLimit_part1_half_explicit`,
  `Papers.arxiv_2108_11872.slow_decay_riskLimit_part2`,
  `Papers.arxiv_2108_11872.slow_decay_params_eventually`,
  `Papers.arxiv_2108_11872.slow_decay_riskLimit_combined`: fixed-$k$ $\limsup$ bounds and
  vanishing $k \to \infty$ limit under slow power-law decay ($s_i = i^{-\alpha}$, $\alpha \in (0,
  1)$).
- `Papers.arxiv_2108_11872.slow_decay_riskLimit_endpoint_violation`,
  `Papers.arxiv_2108_11872.slow_decay_delta_one_floor_le_one`: verification that $j \in \{0, 1\}$
  (including every admissible $j$ at $\delta = 1$) violates $2 / k < \lambda_{\min}$.
- `Papers.arxiv_2108_11872.fast_decay_exp_riskLimit_part1`,
  `Papers.arxiv_2108_11872.fast_decay_poly_riskLimit_part1`,
  `Papers.arxiv_2108_11872.fast_decay_riskLimit_exp`,
  `Papers.arxiv_2108_11872.fast_decay_riskLimit_poly`: fixed-$k$ $\liminf$ lower bounds and
  divergence to $+\infty$ as $k \to \infty$ under exponential and fast power-law decay.

## Source correspondence

- Asymptotic risk limits and proofs (`RiskLimit:Formal`, `RiskLimit:Lower:Formal`): Appendix B
  (`Sections_app_tex/Proof_GDvsRR.tex`, lines 453–582).

## Formalization Notes

- Corollary `RiskLimit:Formal` permits $\delta = 1$ and $j_k \in \{0, 1\}$ in its second sentence;
  while the bound factor $C_{\lambda_{\star, k}} \lambda_{\star, k}^2$ still vanishes as
  $k \to \infty$ (`slow_decay_riskLimit_part2`), any $j \in \{0, 1\}$ (and hence every choice at
  $\delta = 1$) strictly violates Theorem `thm:mainGDvsRidge_Upper`'s condition
  $2 / k < \lambda_{\min}$ (`slow_decay_riskLimit_endpoint_violation`). Requiring
  $\delta \in (0, 1)$ and eventually $2 \le j_k$ recovers all finite-$k$ hypotheses and the
  vanishing iterated limit (`slow_decay_riskLimit_combined`).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2108_11872

/-! ### Shared Asymptotic and Uniform-Bound Helpers -/

section SharedHelpers

private lemma relSuboptimality_nonneg_of_grids {n d : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {C₁ C₂ : Finset (ℝ → ℝ)} (hC₁ : C₁.Nonempty) (hC₂ : C₂.Nonempty) :
    0 ≤ M.relSuboptimality C₁ C₂ := by
  rw [LinearRegressionModel.relSuboptimality_apply]
  exact div_nonneg
    ((M.le_classExcessRisk_iff C₁ hC₁ 0).mpr fun _ _ => M.excessRisk_spectralShrinker_nonneg _)
    ((M.le_classExcessRisk_iff C₂ hC₂ 0).mpr fun _ _ => M.excessRisk_spectralShrinker_nonneg _)

private lemma rank_min_tendsto_atTop {n d : ℕ → ℕ} [∀ m, NeZero (n m)] [∀ m, NeZero (d m)]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (M : ∀ m, LinearRegressionModel (n m) (d m) (Ω m)) {γ : ℝ} (hγ : 0 < γ)
    (hn_tend : Tendsto n atTop atTop) (hd_ratio : ∀ m, (d m : ℝ) / (n m : ℝ) = γ)
    (hr_eq : ∀ m, (M m).sampleCov.rank = min (d m) (n m)) :
    Tendsto (fun m => ((M m).sampleCov.rank : ℝ)) atTop atTop := by
  have hn_real : Tendsto (fun m => (n m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_tend
  have hd_real : Tendsto (fun m => (d m : ℝ)) atTop atTop := by
    have hfun : (fun m => (d m : ℝ)) = fun m => γ * (n m : ℝ) := by
      ext m
      exact (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne (n m)))).mp (hd_ratio m)
    rw [hfun]
    exact hn_real.const_mul_atTop hγ
  rw [Filter.tendsto_atTop]
  intro B
  filter_upwards [(Filter.tendsto_atTop.mp hd_real) B, (Filter.tendsto_atTop.mp hn_real) B] with
      m hmd hmn
  rw [hr_eq m, Nat.cast_min]
  exact le_min hmd hmn

private lemma tendsto_natCast_sub_one_atTop :
    Tendsto (fun k : ℕ => (k : ℝ) - 1) atTop atTop :=
  tendsto_atTop.mpr fun B =>
    (tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) (B + 1)).mono fun _ h => by
      linarith

private lemma tendsto_natCast_sub_one_rpow_neg_nhds_zero {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k : ℕ => ((k : ℝ) - 1) ^ (-δ)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_sub_one_atTop

private lemma seq_lamStar_eq {k j : ℕ} {eps lamStar lamMin : ℝ}
    (hk : 2 ≤ k) (heps : 0 ≤ eps)
    (hlamStar : lamStar = 2 * (eps + (j : ℝ)) / ((k : ℝ) - 1 + eps + (j : ℝ)))
    (hlamMin : lamMin = lamStar / 2) :
    lamStar = lamMin + ((j : ℝ) + eps) * ((1 - lamMin) / (k - 1 : ℝ)) := by
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hden_ne : (k : ℝ) - 1 + eps + (j : ℝ) ≠ 0 := by linarith
  rw [hlamMin, hlamStar]
  field_simp
  ring

private lemma seq_lamStar_tendsto_zero {d eps : ℝ} {j : ℕ → ℕ} {lamStar : ℕ → ℝ}
    (hd0 : 0 < d) (heps0 : 0 < eps)
    (hj_ub : ∀ᶠ (k : ℕ) in atTop, j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - d)))
    (hlamStar : ∀ k, lamStar k = 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ))) :
    Tendsto lamStar atTop (𝓝 0) := by
  have hub_tend : Tendsto (fun k : ℕ =>
      2 * (eps / ((k : ℝ) - 1) + ((k : ℝ) - 1) ^ (-d))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => eps / ((k : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_sub_one_atTop
    simpa only [add_zero, mul_zero] using
      (h1.add (tendsto_natCast_sub_one_rpow_neg_nhds_zero hd0)).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hj_nn : (0 : ℝ) ≤ j k := Nat.cast_nonneg (j k)
    rw [hlamStar k]
    exact div_nonneg (by positivity) (by linarith)
  · filter_upwards [eventually_ge_atTop 2, hj_ub] with k hk hjk
    have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hj_nn : (0 : ℝ) ≤ j k := Nat.cast_nonneg (j k)
    have hj_r : (j k : ℝ) ≤ ((k : ℝ) - 1) ^ (1 - d) :=
      (Nat.cast_le.mpr hjk).trans (Nat.floor_le (by positivity))
    have hrpow_div : ((k : ℝ) - 1) ^ (1 - d) / ((k : ℝ) - 1) = ((k : ℝ) - 1) ^ (-d) := by
      conv_lhs => rhs; rw [← Real.rpow_one ((k : ℝ) - 1)]
      rw [← Real.rpow_sub hk1_pos]
      congr 1; ring
    rw [hlamStar k, ← hrpow_div]
    calc 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ))
        ≤ 2 * (eps + ((k : ℝ) - 1) ^ (1 - d)) / ((k : ℝ) - 1) :=
          div_le_div₀ (by positivity) (by linarith) hk1_pos (by linarith)
      _ = 2 * (eps / ((k : ℝ) - 1) + ((k : ℝ) - 1) ^ (1 - d) / ((k : ℝ) - 1)) := by ring

private lemma exp_posEigenvalues_sum_le (r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∑ i : Fin r, Real.exp (-ρ * (i : ℝ)) ≤ (1 - Real.exp (-ρ))⁻¹ := by
  have hexp_lt : Real.exp (-ρ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ)
  have h1sub_pos : 0 < 1 - Real.exp (-ρ) := sub_pos.mpr hexp_lt
  have hsum : ∑ i : Fin r, Real.exp (-ρ * (i : ℝ)) =
      ∑ i ∈ Finset.range r, (Real.exp (-ρ)) ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.exp (-ρ * (i : ℝ)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hsum, geom_sum_eq hexp_lt.ne]
  have hnum : (Real.exp (-ρ)) ^ r - 1 = -(1 - (Real.exp (-ρ)) ^ r) := by ring
  have hden : Real.exp (-ρ) - 1 = -(1 - Real.exp (-ρ)) := by ring
  rw [hnum, hden, neg_div_neg_eq, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr h1sub_pos.le)
    (sub_le_self 1 (pow_nonneg (Real.exp_pos (-ρ)).le r))

private lemma fast_poly_posEigenvalues_sum_le (r : ℕ) {α : ℝ} (hα : 1 < α) :
    ∑ i : Fin r, ((i : ℕ) + 1 : ℝ) ^ (-α) ≤ α / (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hαm : 0 < α - 1 := sub_pos.mpr hα
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  · rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 1) ^ (-α)),
      ← Finset.sum_range_add_sum_Ico (fun i : ℕ => ((i : ℝ) + 1) ^ (-α)) hr_pos]
    have h0 : ∑ i ∈ Finset.range 1, ((i : ℝ) + 1) ^ (-α) = 1 := by simp
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-α))
        (Set.Icc ((Nat.succ 0 : ℕ) : ℝ) (r : ℝ)) := by
      intro x hx y _ hxy
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (by simpa using hx.1))
        hxy (neg_nonpos.mpr hα0.le)
    have hint1 : ∑ i ∈ Finset.Ico 1 r, ((i + 1 : ℕ) : ℝ) ^ (-α) ≤
        ∫ x in (1 : ℝ)..(r : ℝ), x ^ (-α) := by
      simpa only [Nat.cast_one] using hanti.sum_le_integral_Ico hr_pos
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
    have hint_eq : ∫ x in (1 : ℝ)..(r : ℝ), x ^ (-α) =
        (1 - (r : ℝ) ^ (1 - α)) / (α - 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith, fun hmem => by
        rw [Set.uIcc_of_le hr_ge1] at hmem; linarith [hmem.1]⟩), Real.one_rpow,
        show (-α + 1 : ℝ) = 1 - α by ring,
        div_eq_div_iff (by linarith : 1 - α ≠ 0) hαm.ne']
      ring
    have hint2 : ∫ x in (1 : ℝ)..(r : ℝ), x ^ (-α) ≤ 1 / (α - 1) := by
      rw [hint_eq]
      exact div_le_div_of_nonneg_right
        (sub_le_self 1 (Real.rpow_nonneg (Nat.cast_nonneg r) (1 - α))) hαm.le
    have hIco : ∑ i ∈ Finset.Ico 1 r, ((i : ℝ) + 1) ^ (-α) =
        ∑ i ∈ Finset.Ico 1 r, ((i + 1 : ℕ) : ℝ) ^ (-α) :=
      Finset.sum_congr rfl fun i _ => by norm_cast
    rw [h0, hIco]
    have hsum_ub : 1 + 1 / (α - 1) = α / (α - 1) := by field_simp; ring
    linarith

/-- Uniform ($n, d, r$-independent-prefactor) upper bound on
`M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k)` in terms of the eigenvalue trace
whenever the top eigenvalue equals `1 > M.optLam`. -/
theorem relSuboptimality_uniform_upper
    {n d : ℕ} [NeZero n] [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel n d Ω) {lamMin eps δ η : ℝ} {k j : ℕ}
    (hk : 2 ≤ k) (hlamMin0 : 0 < lamMin) (hlamMin_le : lamMin ≤ M.optLam)
    (hopt_lt : M.optLam < 1) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hδ_le : δ ≤ M.optLam) (hj : j ≤ k - 2)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : M.optLam = lamMin + ((j : ℝ) + eps) * δ) (hψ : M.ψ = 1)
    (hr_pos : 0 < M.sampleCov.rank) (hs0 : M.posEigenvalues ⟨0, hr_pos⟩ = 1) :
    M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ≤
      (32 * M.optLam * (M.optLam⁻¹ + 1) * (M.optLam⁻¹ + η) ^ 2 *
        ∑ i : Fin M.sampleCov.rank, M.posEigenvalues i) /
        (min (1 - eps) eps ^ 2 * δ ^ 2) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hlam0 : 0 < M.optLam := M.optLam_pos
  have hη0 : 0 < η := by rw [hη_def]; positivity
  have hδ_pos : 0 < δ := by
    rw [hδ_def]; exact div_pos (sub_pos.mpr (hlamMin_le.trans_lt hopt_lt)) (by linarith)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hgd_mem : gdShrinker η 1 ∈ gdGrid η k := by
    change gdShrinker η 1 ∈ @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
      (fun m : ℕ => gdShrinker η (m + 1)) (Finset.range k)
    rw [@Finset.mem_image ℕ (ℝ → ℝ) (Classical.decEq _)]
    exact ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  have hgd_le1 : M.classExcessRisk (gdGrid η k) ≤
      M.excessRisk (M.spectralShrinker (gdShrinker η 1)) := by
    rw [M.classExcessRisk_eq_min' (gdGrid η k) (gdGrid_nonempty η (by omega))]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hgd_mem)
  have hterm_le : ∀ i : Fin M.sampleCov.rank,
      (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
          ((1 - η * M.posEigenvalues i) ^ 1 -
            M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 ≤
        ((M.optLam⁻¹ + 1) * (M.optLam⁻¹ + η) ^ 2) * M.posEigenvalues i := by
    intro i
    set s : ℝ := M.posEigenvalues i
    have hs_pos : 0 < s := M.posEigenvalues_pos i
    have hs_le1 : s ≤ 1 :=
      (M.posEigenvalues_antitone (Fin.mk_le_mk.mpr (Nat.zero_le (i : ℕ)))).trans_eq hs0
    have hdiff_id : (1 - η * s) ^ 1 - M.optLam / (M.optLam + s) =
        s * ((M.optLam + s)⁻¹ - η) := by
      have hden : M.optLam + s ≠ 0 := by linarith
      rw [pow_one]; field_simp; ring
    have hfactor_id : (M.optLam⁻¹ + s⁻¹) * (s * ((M.optLam + s)⁻¹ - η)) ^ 2 =
        (s * M.optLam⁻¹ + 1) * s * ((M.optLam + s)⁻¹ - η) ^ 2 := by field_simp
    have h1 : s * M.optLam⁻¹ + 1 ≤ M.optLam⁻¹ + 1 := by nlinarith [inv_pos.mpr hlam0]
    have h2 : ((M.optLam + s)⁻¹ - η) ^ 2 ≤ (M.optLam⁻¹ + η) ^ 2 := by
      have hinv_le : (M.optLam + s)⁻¹ ≤ M.optLam⁻¹ := inv_anti₀ hlam0 (by linarith)
      have hinv_nn : 0 ≤ (M.optLam + s)⁻¹ := by positivity
      exact sq_le_sq' (by linarith) (by linarith)
    rw [hdiff_id, hfactor_id]
    calc (s * M.optLam⁻¹ + 1) * s * ((M.optLam + s)⁻¹ - η) ^ 2
        ≤ (M.optLam⁻¹ + 1) * s * (M.optLam⁻¹ + η) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 hs_pos.le) h2 (sq_nonneg _) (by positivity)
      _ = ((M.optLam⁻¹ + 1) * (M.optLam⁻¹ + η) ^ 2) * s := by ring
  have hgd_ub : M.classExcessRisk (gdGrid η k) ≤
      (M.optLam / d) * ((M.optLam⁻¹ + 1) * (M.optLam⁻¹ + η) ^ 2 *
        ∑ i : Fin M.sampleCov.rank, M.posEigenvalues i) := by
    refine hgd_le1.trans ?_
    rw [excessRisk_gdShrinker, hψ, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hterm_le i
  have hridge_lb : (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * (δ ^ 2 / d) ≤
      M.classExcessRisk (uniformRidgeGrid lamMin k) := by
    have hrb := (ridge_fine_discretization_bounds M hk hδ_def hlamMin0.le hlamMin_le
      hopt_lt.le hδ_pos hδ_le hj heps0.le heps1.le hopt_eq hψ).1
    rw [M.integral_spectralMeasure_of_zero_eq_zero (ridgeErrorFun_zero hlam0.le δ)] at hrb
    let i0 : Fin M.sampleCov.rank := ⟨0, hr_pos⟩
    have hsingle : ridgeErrorFun M.optLam δ (M.posEigenvalues i0) ≤
        ∑ i : Fin M.sampleCov.rank, ridgeErrorFun M.optLam δ (M.posEigenvalues i) :=
      Finset.single_le_sum
        (f := fun i : Fin M.sampleCov.rank => ridgeErrorFun M.optLam δ (M.posEigenvalues i))
        (fun i _ => by
          have hsi := M.posEigenvalues_pos i
          rw [ridgeErrorFun_apply]; split_ifs <;> positivity)
        (Finset.mem_univ i0)
    have hi0_val : ridgeErrorFun M.optLam δ (M.posEigenvalues i0) = δ ^ 2 / M.optLam := by
      have hs0' : M.posEigenvalues i0 = 1 := hs0
      rw [ridgeErrorFun_apply, hs0', ite_eq_left_iff.mpr fun h => False.elim (h hopt_lt)]
      field_simp
    have heps_nn : 0 ≤ min (1 - eps) eps ^ 2 := sq_nonneg _
    have hmul : (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * M.optLam *
          ((d : ℝ)⁻¹ * (δ ^ 2 / M.optLam)) ≤
        (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * M.optLam *
          ((d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
            ridgeErrorFun M.optLam δ (M.posEigenvalues i)) := by
      gcongr; exact hi0_val ▸ hsingle
    have heq : (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * M.optLam *
          ((d : ℝ)⁻¹ * (δ ^ 2 / M.optLam)) =
        (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * (δ ^ 2 / d) := by field_simp
    exact (heq ▸ hmul).trans hrb
  have heps_min_pos : 0 < min (1 - eps) eps ^ 2 :=
    sq_pos_of_pos (lt_min (sub_pos.mpr heps1) heps0)
  have hden_pos : 0 < (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * (δ ^ 2 / d) := by positivity
  have hgd_nn : 0 ≤ M.classExcessRisk (gdGrid η k) :=
    (M.le_classExcessRisk_iff (gdGrid η k) (gdGrid_nonempty η (by omega)) 0).mpr fun _ _ =>
      M.excessRisk_spectralShrinker_nonneg _
  rw [LinearRegressionModel.relSuboptimality_apply]
  refine (div_le_div₀ (hgd_nn.trans hgd_ub) hgd_ub hden_pos hridge_lb).trans_eq ?_
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  field_simp

private lemma grid_params_from_hk64 {k j : ℕ} {lamStar lamMin eps δ : ℝ}
    (hk : 2 ≤ k) (hlamMin0 : 0 < lamMin) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : lamStar = lamMin + ((j : ℝ) + eps) * δ)
    (hlam0 : 0 < lamStar) (hlam_fourth : lamStar < 1 / 4)
    (hk_64 : (1 / lamMin) * (64 * Real.log (1 + 1 / lamStar)) ≤ (k : ℝ)) :
    lamMin < 1 ∧ 0 < δ ∧ lamMin ≤ lamStar ∧ δ ≤ lamStar := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hlog_gt1 : 1 < Real.log (1 + 1 / lamStar) := by
    have h5 : 5 < 1 + 1 / lamStar := by
      have : 4 < 1 / lamStar := (lt_div_iff₀ hlam0).mpr (by linarith)
      linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr
      ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 5).trans h5)
  have hk_lamMin_gt : 64 < (k : ℝ) * lamMin := by
    have h1 : 64 / lamMin < (1 / lamMin) * (64 * Real.log (1 + 1 / lamStar)) := by
      rw [show (1 / lamMin) * (64 * Real.log (1 + 1 / lamStar)) =
        (64 * Real.log (1 + 1 / lamStar)) / lamMin by ring]
      exact div_lt_div_of_pos_right (by linarith) hlamMin0
    exact (div_lt_iff₀ hlamMin0).mp (h1.trans_le hk_64)
  have hlamMin_lt1 : lamMin < 1 := by
    by_contra hge
    push Not at hge
    have hj_le : (j : ℝ) + eps ≤ (k : ℝ) - 1 := by
      have hj' : (j : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hj
      rw [Nat.cast_sub hk, Nat.cast_ofNat] at hj'
      linarith
    have hmul : ((j : ℝ) + eps) * δ = (((j : ℝ) + eps) / ((k : ℝ) - 1)) * (1 - lamMin) := by
      rw [hδ_def]; ring
    have hfrac_le : ((j : ℝ) + eps) / ((k : ℝ) - 1) ≤ 1 := (div_le_one hk1_pos).mpr hj_le
    have hge1 : 1 ≤ lamMin + (((j : ℝ) + eps) / ((k : ℝ) - 1)) * (1 - lamMin) := by
      nlinarith [show 1 - lamMin ≤ 0 by linarith]
    linarith
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact div_pos (sub_pos.mpr hlamMin_lt1) hk1_pos
  have hlamMin_le : lamMin ≤ lamStar := by
    rw [hopt_eq]
    linarith [mul_nonneg (add_nonneg (Nat.cast_nonneg j) heps0.le) hδ_pos.le]
  have hδ_le : δ ≤ lamStar := by
    have h1 : 1 - lamMin ≤ 1 := by linarith
    have h2 : 1 / ((k : ℝ) - 1) ≤ 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ hk1_pos hk_pos]; linarith
    have h3 : 2 / (k : ℝ) ≤ lamMin := (div_le_iff₀ hk_pos).mpr (by linarith)
    calc δ = (1 - lamMin) * (1 / ((k : ℝ) - 1)) := by rw [hδ_def]; ring
      _ ≤ 1 * (2 / (k : ℝ)) := mul_le_mul h1 h2 (div_nonneg zero_le_one hk1_pos.le) zero_le_one
      _ = 2 / (k : ℝ) := one_mul _
      _ ≤ lamMin := h3
      _ ≤ lamStar := hlamMin_le
  exact ⟨hlamMin_lt1, hδ_pos, hlamMin_le, hδ_le⟩

private lemma fast_decay_liminf_from_bounds {k j : ℕ} {lamStar lamMin eps δ η S_ub C : ℝ}
    (hk : 2 ≤ k) (hlamMin0 : 0 < lamMin) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : lamStar = lamMin + ((j : ℝ) + eps) * δ) (hlam_lt1 : lamStar < 1)
    (hlamMin_le : lamMin ≤ lamStar) (hδ_le : δ ≤ lamStar)
    {n d : ℕ → ℕ} [∀ m, NeZero (n m)] [∀ m, NeZero (d m)]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (M : ∀ m, LinearRegressionModel (n m) (d m) (Ω m))
    (hr_eq : ∀ m, (M m).sampleCov.rank = min (d m) (n m))
    (hs0_all : ∀ m (hr : 0 < (M m).sampleCov.rank), (M m).posEigenvalues ⟨0, hr⟩ = 1)
    (hsum_all : ∀ m, ∑ i : Fin (M m).sampleCov.rank, (M m).posEigenvalues i ≤ S_ub)
    (hopt : ∀ m, (M m).optLam = lamStar) (hψ : ∀ m, (M m).ψ = 1)
    (hev_lb : ∀ᶠ m in atTop,
      C ≤ (M m).relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k)) :
    C ≤ liminf (fun m => (M m).relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k))
      atTop := by
  set C_ub : ℝ := (32 * lamStar * (lamStar⁻¹ + 1) * (lamStar⁻¹ + η) ^ 2 * S_ub) /
    (min (1 - eps) eps ^ 2 * δ ^ 2)
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun m => (M m).relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k)) := by
    refine Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := C_ub)
      (Eventually.of_forall fun m => ?_)
    have hr_pos : 0 < (M m).sampleCov.rank := by
      rw [hr_eq m]; exact lt_min (NeZero.pos (d m)) (NeZero.pos (n m))
    have hopt_m := hopt m
    have hub := relSuboptimality_uniform_upper (M m) hk hlamMin0 (hopt_m.symm ▸ hlamMin_le)
      (hopt_m.symm ▸ hlam_lt1) hδ_def hη_def (hopt_m.symm ▸ hδ_le) hj heps0 heps1
      (hopt_m.symm ▸ hopt_eq) (hψ m) hr_pos (hs0_all m hr_pos)
    rw [hopt_m] at hub
    have hlam0 : 0 < lamStar := hopt_m ▸ (M m).optLam_pos
    have hη0 : 0 < η := by rw [hη_def]; positivity
    exact hub.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hsum_all m) (by positivity)) (by positivity))
  exact Filter.le_liminf_of_le hcobdd hev_lb

private lemma fast_decay_branch1_le {k : ℕ} {lamStar lamMin : ℝ}
    (hlam0 : 0 < lamStar) (hlamMin : lamMin = lamStar / 2)
    (h128 : 128 ≤ (k : ℝ) * lamStar ^ 2) :
    (1 / lamMin) * (64 * Real.log (1 + 1 / lamStar)) ≤ (k : ℝ) := by
  have hlog_le : Real.log (1 + 1 / lamStar) ≤ 1 / lamStar := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / lamStar)]
  have hlamMin0 : 0 ≤ lamMin := by rw [hlamMin]; positivity
  calc (1 / lamMin) * (64 * Real.log (1 + 1 / lamStar))
      ≤ (1 / lamMin) * (64 * (1 / lamStar)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by norm_num)) (by positivity)
    _ = 128 / lamStar ^ 2 := by rw [hlamMin]; field_simp; ring
    _ ≤ (k : ℝ) := (div_le_iff₀ (sq_pos_of_pos hlam0)).mpr (by linarith)

private lemma fast_decay_iterated_step {C eps : ℝ} {lamStar lamMin η : ℕ → ℝ}
    {n d : ℕ → ℕ → ℕ} [∀ k m, NeZero (n k m)] [∀ k m, NeZero (d k m)]
    {Ω : ℕ → ℕ → Type*} [∀ k m, MeasurableSpace (Ω k m)]
    (M : ∀ k m, LinearRegressionModel (n k m) (d k m) (Ω k m))
    (hC_pos : 0 < C) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hlamMin_def : ∀ k, lamMin k = lamStar k / 2)
    (hprod_sq : Tendsto (fun k : ℕ => (lamStar k * (k : ℝ)) ^ 2) atTop atTop)
    (hlb : ∀ᶠ (k : ℕ) in atTop, 0 < lamMin k ∧ lamStar k < 1 ∧
      (C / min (1 - eps) eps ^ 2) * (lamStar k * (k : ℝ) / (1 - lamMin k)) ^ 2 ≤
        liminf (fun m =>
          (M k m).relSuboptimality (gdGrid (η k) k) (uniformRidgeGrid (lamMin k) k)) atTop) :
    Tendsto (fun k => liminf (fun m =>
        (M k m).relSuboptimality (gdGrid (η k) k) (uniformRidgeGrid (lamMin k) k)) atTop)
      atTop atTop := by
  have heps_min_pos : 0 < min (1 - eps) eps ^ 2 :=
    sq_pos_of_pos (lt_min (sub_pos.mpr heps1) heps0)
  have hK_pos : 0 < C / min (1 - eps) eps ^ 2 := div_pos hC_pos heps_min_pos
  refine Filter.tendsto_atTop_mono' atTop ?_ (hprod_sq.const_mul_atTop hK_pos)
  filter_upwards [hlb] with k ⟨hlamMin0, _, h1⟩
  have hlamMin_le1 : 1 - lamMin k ≤ 1 := by linarith [hlamMin0.le]
  have h1m_pos : 0 < 1 - lamMin k := by rw [hlamMin_def k]; linarith
  have hratio_ge : (lamStar k * (k : ℝ)) ^ 2 ≤ (lamStar k * (k : ℝ) / (1 - lamMin k)) ^ 2 := by
    rw [div_pow]
    exact le_div_self (sq_nonneg _) (pow_pos h1m_pos 2) (pow_le_one₀ h1m_pos.le hlamMin_le1)
  exact (mul_le_mul_of_nonneg_left hratio_ge hK_pos.le).trans h1

end SharedHelpers

/-! ### Slow Power-Law Eigenvalue Decay Limits (`RiskLimit:Formal`) -/

section SlowDecayRiskLimits

/-- Fixed-$k$ asymptotic upper bound on the $\limsup$ of relative sub-optimality as
$d, n \to \infty$ with fixed aspect ratio $\gamma = d / n > 0$ under slow power-law eigenvalue
decay $s_i = i^{-\alpha}$ with $\alpha \in (0, 1)$ (`RiskLimit:Formal`, Part 1). -/
theorem slow_decay_riskLimit_part1
    {k j : ℕ} {α γ lamStar lamMin eps δ η : ℝ}
    (hk : 2 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hlamMin_le : lamMin ≤ lamStar)
    (hlamStar_le : lamStar ≤ 1) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : lamStar = lamMin + ((j : ℝ) + eps) * δ)
    {n d : ℕ → ℕ} [∀ m, NeZero (n m)] [∀ m, NeZero (d m)]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (M : ∀ m, LinearRegressionModel (n m) (d m) (Ω m))
    (hn_tend : Tendsto n atTop atTop) (hd_ratio : ∀ m, (d m : ℝ) / (n m : ℝ) = γ)
    (hr_eq : ∀ m, (M m).sampleCov.rank = min (d m) (n m))
    (heig : ∀ m (i : Fin (M m).sampleCov.rank), (M m).posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hopt : ∀ m, (M m).optLam = lamStar) (hψ : ∀ m, (M m).ψ = 1) :
    limsup (fun m => (M m).relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k)) atTop ≤
      (1152 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) * (lamStar ^ 4 / lamMin ^ 2) := by
  have hr_tend := rank_min_tendsto_atTop M hγ hn_tend hd_ratio hr_eq
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  set C_tail : ℝ := lamStar ^ (-(α⁻¹ - 1)) + slowDecayTailJ α lamStar k lamMin
  set C_pre : ℝ := 1152 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)
  have hA_tend : Tendsto (fun m => slowDecayRemainderA k (M m).sampleCov.rank α lamStar lamMin)
      atTop (𝓝 0) := by
    have hfun : (fun m => slowDecayRemainderA k (M m).sampleCov.rank α lamStar lamMin) =
        fun m => ((k : ℝ) ^ 2 / ((M m).sampleCov.rank : ℝ) ^ (1 - α)) * C_tail := by
      ext m; exact slowDecayRemainderA_apply k (M m).sampleCov.rank α lamStar lamMin
    rw [hfun]
    simpa only [Function.comp_apply, zero_mul] using
      (tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop h1m).comp hr_tend)).mul_const C_tail
  have hrhs_tend : Tendsto (fun m => C_pre *
      (slowDecayRemainderA k (M m).sampleCov.rank α lamStar lamMin + lamStar ^ 4 / lamMin ^ 2))
      atTop (𝓝 (C_pre * (lamStar ^ 4 / lamMin ^ 2))) := by
    simpa only [zero_add] using (hA_tend.add tendsto_const_nhds).const_mul C_pre
  have hev_le : ∀ᶠ m in atTop,
      (M m).relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ≤
        C_pre * (slowDecayRemainderA k (M m).sampleCov.rank α lamStar lamMin +
          lamStar ^ 4 / lamMin ^ 2) := by
    filter_upwards [(Filter.tendsto_atTop.mp hr_tend)
      ((2 : ℝ) ^ (1 / (1 - α)) * (1 + lamStar ^ (-α⁻¹)))] with m hm
    have hopt_m := hopt m
    have hup := relSuboptimality_slow_decay_upper (M m) hk hlamMin_gt
      (hopt_m.symm ▸ hlamMin_le) (hopt_m.symm ▸ hlamStar_le) hδ_def hη_def hα0 hα1
      (hopt_m.symm ▸ hm) (heig m) hj heps0 heps1 (hopt_m.symm ▸ hopt_eq) (hψ m)
    rwa [hopt_m] at hup
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop
      (fun m => (M m).relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k)) :=
    Filter.isCoboundedUnder_le_of_le atTop fun m =>
      relSuboptimality_nonneg_of_grids (M m) (gdGrid_nonempty η (by omega))
        (uniformRidgeGrid_nonempty lamMin (by omega))
  exact (Filter.limsup_le_limsup hev_le hcobdd hrhs_tend.isBoundedUnder_le).trans_eq
    hrhs_tend.limsup_eq

/-- Fixed-$k$ $\limsup$ bound under $\lambda_{\min} = \lambda_{\star} / 2$ (`RiskLimit:Formal`,
Part 1 with $\lambda_{\min} = \lambda_{\star} / 2$). -/
theorem slow_decay_riskLimit_part1_half
    {k j : ℕ} {α γ lamStar lamMin eps δ η : ℝ}
    (hk : 2 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hlamMin_half : lamMin = lamStar / 2)
    (hlamStar_le : lamStar ≤ 1) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : lamStar = lamMin + ((j : ℝ) + eps) * δ)
    {n d : ℕ → ℕ} [∀ m, NeZero (n m)] [∀ m, NeZero (d m)]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (M : ∀ m, LinearRegressionModel (n m) (d m) (Ω m))
    (hn_tend : Tendsto n atTop atTop) (hd_ratio : ∀ m, (d m : ℝ) / (n m : ℝ) = γ)
    (hr_eq : ∀ m, (M m).sampleCov.rank = min (d m) (n m))
    (heig : ∀ m (i : Fin (M m).sampleCov.rank), (M m).posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hopt : ∀ m, (M m).optLam = lamStar) (hψ : ∀ m, (M m).ψ = 1) :
    limsup (fun m => (M m).relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k)) atTop ≤
      (18432 / min (1 - eps) eps ^ 2) * lamStar ^ 2 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlamMin0 : 0 < lamMin := lt_trans (by positivity) hlamMin_gt
  have h1 := slow_decay_riskLimit_part1 hk hα0 hα1 hγ hlamMin_gt (by linarith) hlamStar_le
    hδ_def hη_def hj heps0 heps1 hopt_eq M hn_tend hd_ratio hr_eq heig hopt hψ
  have hmin_pos : 0 < min (1 - eps) eps ^ 2 :=
    sq_pos_of_pos (lt_min (sub_pos.mpr heps1) heps0)
  have hlamStar_ne : lamStar ≠ 0 := by linarith
  have hid1 : lamStar ^ 4 / lamMin ^ 2 = 4 * lamStar ^ 2 := by
    rw [hlamMin_half]; field_simp; ring
  have hid2 : 4608 / min (1 - eps) eps ^ 2 = 1152 / (min (1 - eps) eps ^ 2 * (1 / 4 : ℝ)) := by
    field_simp; ring
  have hdiv : 1152 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2) ≤
      4608 / min (1 - eps) eps ^ 2 := by
    rw [hid2]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith [show (1 / 2 : ℝ) ≤ 1 - lamMin by linarith])
        hmin_pos.le)
  refine h1.trans (hid1 ▸ ?_)
  calc (1152 / (min (1 - eps) eps ^ 2 * (1 - lamMin) ^ 2)) * (4 * lamStar ^ 2)
      ≤ (4608 / min (1 - eps) eps ^ 2) * (4 * lamStar ^ 2) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = (18432 / min (1 - eps) eps ^ 2) * lamStar ^ 2 := by ring

/-- Explicit discretization-index form of `slow_decay_riskLimit_part1_half` with constant `73728`
matching the proof of `RiskLimit:Formal`. -/
theorem slow_decay_riskLimit_part1_half_explicit
    {k j : ℕ} {α γ lamStar lamMin eps δ η : ℝ}
    (hk : 2 ≤ k) (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ)
    (hlamMin_gt : 2 / (k : ℝ) < lamMin) (hlamMin_half : lamMin = lamStar / 2)
    (hlamStar_le : lamStar ≤ 1) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : lamStar = lamMin + ((j : ℝ) + eps) * δ)
    (hlamStar_eq : lamStar = 2 * (eps + (j : ℝ)) / ((k : ℝ) - 1 + eps + (j : ℝ)))
    {n d : ℕ → ℕ} [∀ m, NeZero (n m)] [∀ m, NeZero (d m)]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (M : ∀ m, LinearRegressionModel (n m) (d m) (Ω m))
    (hn_tend : Tendsto n atTop atTop) (hd_ratio : ∀ m, (d m : ℝ) / (n m : ℝ) = γ)
    (hr_eq : ∀ m, (M m).sampleCov.rank = min (d m) (n m))
    (heig : ∀ m (i : Fin (M m).sampleCov.rank), (M m).posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hopt : ∀ m, (M m).optLam = lamStar) (hψ : ∀ m, (M m).ψ = 1) :
    limsup (fun m => (M m).relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k)) atTop ≤
      (73728 / min (1 - eps) eps ^ 2) * ((eps + (j : ℝ)) / ((k : ℝ) - 1 + eps + (j : ℝ))) ^ 2 :=
  (slow_decay_riskLimit_part1_half hk hα0 hα1 hγ hlamMin_gt hlamMin_half hlamStar_le hδ_def hη_def
    hj heps0 heps1 hopt_eq M hn_tend hd_ratio hr_eq heig hopt hψ).trans_eq
    (by rw [hlamStar_eq]; ring)

/-- Vanishing $k \to \infty$ limit of the prefactor-weighted $\lambda_{\star, k}^2$ bound for all
$\delta \in (0, 1]$ and $j_k \le \lfloor (k - 1)^{1 - \delta} \rfloor$
(`RiskLimit:Formal`, Part 2). -/
theorem slow_decay_riskLimit_part2 {δ eps : ℝ} {j : ℕ → ℕ} {lamStar : ℕ → ℝ}
    (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) (heps0 : 0 < eps) (_heps1 : eps < 1)
    (hj_ub : ∀ᶠ (k : ℕ) in atTop, j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ)))
    (hlamStar_def : ∀ k, lamStar k = 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ))) :
    Tendsto (fun k : ℕ => (18432 / min (1 - eps) eps ^ 2) * (lamStar k) ^ 2) atTop (𝓝 0) := by
  have hlam := seq_lamStar_tendsto_zero hδ0 heps0 hj_ub hlamStar_def
  have hsq : Tendsto (fun k : ℕ => (lamStar k) ^ 2) atTop (𝓝 0) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hlam.pow 2
  simpa only [mul_zero] using hsq.const_mul (18432 / min (1 - eps) eps ^ 2)

/-- Asymptotic verification that all finite-$k$ parameter conditions of Theorem
`thm:mainGDvsRidge_Upper` hold eventually when $\delta \in (0, 1)$ and
$2 \le j_k \le \lfloor (k - 1)^{1 - \delta} \rfloor$. -/
theorem slow_decay_params_eventually {δ eps : ℝ} {j : ℕ → ℕ} {lamStar lamMin : ℕ → ℝ}
    (hδ0 : 0 < δ) (_hδ1 : δ < 1) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hj_range : ∀ᶠ (k : ℕ) in atTop, 2 ≤ j k ∧ j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ)))
    (hlamStar_def : ∀ k, lamStar k = 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ)))
    (hlamMin_def : ∀ k, lamMin k = lamStar k / 2) :
    ∀ᶠ (k : ℕ) in atTop,
      2 ≤ k ∧ 2 / (k : ℝ) < lamMin k ∧ lamMin k ≤ lamStar k ∧ lamStar k ≤ 1 ∧
        j k ≤ k - 2 ∧
        lamStar k = lamMin k + ((j k : ℝ) + eps) * ((1 - lamMin k) / (k - 1 : ℝ)) := by
  have hrpow_small : ∀ᶠ (k : ℕ) in atTop, ((k : ℝ) - 1) ^ (-δ) ≤ (1 / 2 : ℝ) :=
    (tendsto_natCast_sub_one_rpow_neg_nhds_zero hδ0).eventually (Iic_mem_nhds (by norm_num))
  have hk_eps : ∀ᶠ (k : ℕ) in atTop, 2 + 2 * eps < (k : ℝ) * eps := by
    have hk_tend : Tendsto (fun k : ℕ => (k : ℝ) * eps) atTop atTop := by
      simpa only [mul_comm eps] using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop heps0
    exact ((Filter.tendsto_atTop.mp hk_tend) (3 + 2 * eps)).mono fun _ h => by linarith
  filter_upwards [eventually_ge_atTop 3, hj_range, hrpow_small, hk_eps] with
      k hk3 ⟨hj_ge2, hj_ub⟩ hrpow hk_eps_k
  have hk2 : 2 ≤ k := by omega
  have hk_r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk_pos : (0 : ℝ) < k := by linarith
  have hj_real_ub : (j k : ℝ) ≤ ((k : ℝ) - 1) ^ (1 - δ) :=
    (Nat.cast_le.mpr hj_ub).trans (Nat.floor_le (by positivity))
  have hj_half : (j k : ℝ) ≤ ((k : ℝ) - 1) / 2 := by
    have hid : ((k : ℝ) - 1) ^ (1 - δ) = ((k : ℝ) - 1) * ((k : ℝ) - 1) ^ (-δ) := by
      rw [show (1 - δ : ℝ) = 1 + (-δ) by ring, Real.rpow_add hk1_pos, Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_left hrpow hk1_pos.le]
  have hj_le_k2 : j k ≤ k - 2 := by
    have : (j k : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk2, Nat.cast_ofNat]; linarith
    exact Nat.cast_le.mp this
  have hj_nn : (0 : ℝ) ≤ j k := Nat.cast_nonneg (j k)
  have hden_pos : 0 < (k : ℝ) - 1 + eps + (j k : ℝ) := by linarith
  have hlamStar_nn : 0 ≤ lamStar k := by
    rw [hlamStar_def k]; exact div_nonneg (by positivity) hden_pos.le
  have hlamMin_le : lamMin k ≤ lamStar k := by rw [hlamMin_def k]; linarith
  have hlamStar_le1 : lamStar k ≤ 1 := by
    rw [hlamStar_def k, div_le_one hden_pos]
    have hj_r : (j k : ℝ) ≤ (k : ℝ) - 2 := by
      have := Nat.cast_le (α := ℝ).mpr hj_le_k2; rwa [Nat.cast_sub hk2, Nat.cast_ofNat] at this
    linarith
  have hlamMin_gt : 2 / (k : ℝ) < lamMin k := by
    rw [hlamMin_def k, hlamStar_def k,
      show 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ)) / 2 =
        (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ)) by ring,
      div_lt_div_iff₀ hk_pos hden_pos]
    have hj_ge2_r : (2 : ℝ) ≤ (j k : ℝ) := by exact_mod_cast hj_ge2
    nlinarith
  exact ⟨hk2, hlamMin_gt, hlamMin_le, hlamStar_le1, hj_le_k2,
    seq_lamStar_eq hk2 heps0.le (hlamStar_def k) (hlamMin_def k)⟩

/-- Iterated limit $\lim_{k \to \infty} \limsup_{d, n \to \infty,\, d/n = \gamma}
\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta_k, k), \mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min, k},
k)) = 0$ under slow power-law eigenvalue decay with $\delta \in (0, 1)$ and eventually
$2 \le j_k \le \lfloor (k - 1)^{1 - \delta} \rfloor$ (`RiskLimit:Formal`, combined). -/
theorem slow_decay_riskLimit_combined
    {α γ δ eps : ℝ} {j : ℕ → ℕ} {lamStar lamMin η : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hj_range : ∀ᶠ (k : ℕ) in atTop, 2 ≤ j k ∧ j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ)))
    (hlamStar_def : ∀ k, lamStar k = 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ)))
    (hlamMin_def : ∀ k, lamMin k = lamStar k / 2)
    (hη_def : ∀ k, η k = ((k : ℝ) * lamMin k)⁻¹)
    {n d : ℕ → ℕ → ℕ} [∀ k m, NeZero (n k m)] [∀ k m, NeZero (d k m)]
    {Ω : ℕ → ℕ → Type*} [∀ k m, MeasurableSpace (Ω k m)]
    (M : ∀ k m, LinearRegressionModel (n k m) (d k m) (Ω k m))
    (hn_tend : ∀ᶠ k in atTop, Tendsto (n k) atTop atTop)
    (hd_ratio : ∀ᶠ k in atTop, ∀ m, (d k m : ℝ) / (n k m : ℝ) = γ)
    (hr_eq : ∀ᶠ k in atTop, ∀ m, (M k m).sampleCov.rank = min (d k m) (n k m))
    (heig : ∀ᶠ k in atTop, ∀ m (i : Fin (M k m).sampleCov.rank),
      (M k m).posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hopt : ∀ᶠ k in atTop, ∀ m, (M k m).optLam = lamStar k)
    (hψ : ∀ᶠ k in atTop, ∀ m, (M k m).ψ = 1) :
    Tendsto (fun k => limsup (fun m =>
        (M k m).relSuboptimality (gdGrid (η k) k) (uniformRidgeGrid (lamMin k) k)) atTop)
      atTop (𝓝 0) := by
  have hparams := slow_decay_params_eventually hδ0 hδ1 heps0 heps1 hj_range hlamStar_def hlamMin_def
  have hpart2 := slow_decay_riskLimit_part2 hδ0 hδ1.le heps0 heps1
    (hj_range.mono fun _ h => h.2) hlamStar_def
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpart2 ?_ ?_
  · filter_upwards [hparams, hn_tend, hd_ratio, hr_eq, heig, hopt, hψ] with
        k ⟨hk2, hlamMin_gt, hlamMin_le, hlamStar_le, hj_k, hopt_eq⟩
        hn_k hd_k hr_k heig_k hopt_k hψ_k
    have hr_tend := rank_min_tendsto_atTop (M k) hγ hn_k hd_k hr_k
    have h1m : 0 < 1 - α := sub_pos.mpr hα1
    have hA_tend : Tendsto (fun m =>
        slowDecayRemainderA k (M k m).sampleCov.rank α (lamStar k) (lamMin k)) atTop (𝓝 0) := by
      have hfun : (fun m =>
            slowDecayRemainderA k (M k m).sampleCov.rank α (lamStar k) (lamMin k)) =
          fun m => ((k : ℝ) ^ 2 / ((M k m).sampleCov.rank : ℝ) ^ (1 - α)) *
            ((lamStar k) ^ (-(α⁻¹ - 1)) + slowDecayTailJ α (lamStar k) k (lamMin k)) := by
        ext m; exact slowDecayRemainderA_apply k (M k m).sampleCov.rank α (lamStar k) (lamMin k)
      rw [hfun]
      simpa only [Function.comp_apply, zero_mul] using
        (tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop h1m).comp hr_tend)).mul_const _
    have hbound : IsBoundedUnder (· ≤ ·) atTop (fun m =>
        (M k m).relSuboptimality (gdGrid (η k) k) (uniformRidgeGrid (lamMin k) k)) := by
      set C_pre : ℝ := 1152 / (min (1 - eps) eps ^ 2 * (1 - lamMin k) ^ 2)
      obtain ⟨B, hB⟩ :=
        ((hA_tend.add (tendsto_const_nhds (x := (lamStar k) ^ 4 / (lamMin k) ^ 2))).const_mul
          C_pre).isBoundedUnder_le
      have hB' : ∀ᶠ m in atTop,
          C_pre * (slowDecayRemainderA k (M k m).sampleCov.rank α (lamStar k) (lamMin k) +
            (lamStar k) ^ 4 / (lamMin k) ^ 2) ≤ B :=
        Filter.eventually_map.mp hB
      refine ⟨B, Filter.eventually_map.mpr ?_⟩
      filter_upwards [(Filter.tendsto_atTop.mp hr_tend)
        ((2 : ℝ) ^ (1 / (1 - α)) * (1 + (lamStar k) ^ (-α⁻¹))), hB'] with m hm hmB
      have hup := relSuboptimality_slow_decay_upper (M k m) hk2 hlamMin_gt
        ((hopt_k m).symm ▸ hlamMin_le) ((hopt_k m).symm ▸ hlamStar_le) rfl (hη_def k)
        hα0 hα1 ((hopt_k m).symm ▸ hm) (heig_k m) hj_k heps0 heps1
        ((hopt_k m).symm ▸ hopt_eq) (hψ_k m)
      rw [hopt_k m] at hup
      exact hup.trans hmB
    exact Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall fun m =>
      relSuboptimality_nonneg_of_grids (M k m) (gdGrid_nonempty (η k) (by omega))
        (uniformRidgeGrid_nonempty (lamMin k) (by omega))) hbound
  · filter_upwards [hparams, hn_tend, hd_ratio, hr_eq, heig, hopt, hψ] with
        k ⟨hk2, hlamMin_gt, _, hlamStar_le, hj_k, hopt_eq⟩ hn_k hd_k hr_k heig_k hopt_k hψ_k
    exact slow_decay_riskLimit_part1_half hk2 hα0 hα1 hγ hlamMin_gt (hlamMin_def k) hlamStar_le
      rfl (hη_def k) hj_k heps0 heps1 hopt_eq (M k) hn_k hd_k hr_k heig_k hopt_k hψ_k

/-- Endpoint violation for `RiskLimit:Formal`: for every `k ≥ 2`, `0 < eps < 1`, and `j ≤ 1`
(which covers every integer `j ≤ Nat.floor ((k - 1 : ℝ) ^ (1 - (1 : ℝ)))` at endpoint `δ = 1`),
setting `lamStar = 2 * (eps + j) / (k - 1 + eps + j)` and `lamMin = lamStar / 2` strictly
violates `2 / k < lamMin` (and when `j = 0`, also violates `η ≤ 1 / max s₁ lamStar` via
`1 < (k * lamMin)⁻¹`). -/
theorem slow_decay_riskLimit_endpoint_violation {k j : ℕ} {eps lamStar lamMin : ℝ}
    (hk : 2 ≤ k) (heps0 : 0 < eps) (heps1 : eps < 1) (hj : j ≤ 1)
    (hlamStar : lamStar = 2 * (eps + (j : ℝ)) / ((k : ℝ) - 1 + eps + (j : ℝ)))
    (hlamMin : lamMin = lamStar / 2) :
    lamMin < 2 / (k : ℝ) ∧
      (j = 0 → lamMin < 1 / (k : ℝ) ∧ 1 < ((k : ℝ) * lamMin)⁻¹) := by
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hden_pos : 0 < (k : ℝ) - 1 + eps + (j : ℝ) := by linarith
  have hlamMin_eq : lamMin = (eps + (j : ℝ)) / ((k : ℝ) - 1 + eps + (j : ℝ)) := by
    rw [hlamMin, hlamStar]; ring
  have hlt2 : lamMin < 2 / (k : ℝ) := by
    rw [hlamMin_eq, div_lt_div_iff₀ hden_pos hk_pos]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · simp only [Nat.cast_zero, add_zero]; nlinarith
    · simp only [Nat.cast_one]; nlinarith
  refine ⟨hlt2, fun hj0 => ?_⟩
  subst hj0
  have hlamMin_eq0 : lamMin = eps / ((k : ℝ) - 1 + eps) := by rw [hlamMin_eq]; simp
  have hden0_pos : 0 < (k : ℝ) - 1 + eps := by linarith
  have hlamMin0 : 0 < lamMin := by rw [hlamMin_eq0]; exact div_pos heps0 hden0_pos
  have hlt1 : lamMin < 1 / (k : ℝ) := by
    rw [hlamMin_eq0, div_lt_div_iff₀ hden0_pos hk_pos]; nlinarith
  have hk_lamMin_lt1 : (k : ℝ) * lamMin < 1 := by
    have := mul_lt_mul_of_pos_left hlt1 hk_pos
    rwa [mul_one_div_cancel hk_pos.ne'] at this
  exact ⟨hlt1, (one_lt_inv₀ (mul_pos hk_pos hlamMin0)).mpr hk_lamMin_lt1⟩

/-- At the endpoint `δ = 1`, `Nat.floor ((k - 1 : ℝ) ^ (1 - (1 : ℝ))) ≤ 1` for every `k ≥ 2`, so
every admissible choice of `j` at `δ = 1` satisfies `j ≤ 1`. -/
theorem slow_decay_delta_one_floor_le_one {k : ℕ} (hk : 2 ≤ k) :
    Nat.floor (((k : ℝ) - 1) ^ (1 - (1 : ℝ))) ≤ 1 := by
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hne : (k : ℝ) - 1 ≠ 0 := by linarith
  rw [sub_self, Real.rpow_zero]
  norm_num

end SlowDecayRiskLimits

/-! ### Fast Exponential and Power-Law Decay Limits (`RiskLimit:Lower:Formal`) -/

section FastDecayRiskLimits

/-- Fixed-$k$ asymptotic lower bound on the $\liminf$ of relative sub-optimality as
$d, n \to \infty$ with fixed aspect ratio $\gamma = d / n > 0$ under exponential eigenvalue decay
$s_i = e^{-\rho (i - 1)}$ ($\rho > 0$) (`RiskLimit:Lower:Formal`, exponential case Part 1). -/
theorem fast_decay_exp_riskLimit_part1
    {k j : ℕ} {ρ γ lamStar lamMin eps δ η : ℝ}
    (hk : 2 ≤ k) (hlamMin0 : 0 < lamMin) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hρ : 0 < ρ) (hγ : 0 < γ)
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : lamStar = lamMin + ((j : ℝ) + eps) * δ)
    (hlam : lamStar < (2 * expDecayC ρ)⁻¹)
    (hk_ge : (1 / lamMin) * max (64 * Real.log (1 + 1 / lamStar))
        ((8 * Real.exp 1 / lamStar) *
          ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))))) ≤ (k : ℝ))
    {n d : ℕ → ℕ} [∀ m, NeZero (n m)] [∀ m, NeZero (d m)]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (M : ∀ m, LinearRegressionModel (n m) (d m) (Ω m))
    (hn_tend : Tendsto n atTop atTop) (hd_ratio : ∀ m, (d m : ℝ) / (n m : ℝ) = γ)
    (hr_eq : ∀ m, (M m).sampleCov.rank = min (d m) (n m))
    (heig : ∀ m (i : Fin (M m).sampleCov.rank),
      (M m).posEigenvalues i = Real.exp (-ρ * (i : ℝ)))
    (hopt : ∀ m, (M m).optLam = lamStar) (hψ : ∀ m, (M m).ψ = 1) :
    (expComparisonConst ρ / min (1 - eps) eps ^ 2) * (lamStar * k / (1 - lamMin)) ^ 2 ≤
      liminf (fun m => (M m).relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k)) atTop := by
  have hlam0 : 0 < lamStar := hopt 0 ▸ (M 0).optLam_pos
  have hlam_fourth : lamStar < 1 / 4 := by
    have h4 : (4 : ℝ) < 2 * expDecayC ρ := by linarith [two_lt_expDecayC ρ]
    have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < 4) h4
    rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num] at hinv
    exact hlam.trans hinv
  have hk_64 : (1 / lamMin) * (64 * Real.log (1 + 1 / lamStar)) ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hk_ge
  obtain ⟨_, _, hlamMin_le, hδ_le⟩ :=
    grid_params_from_hk64 hk hlamMin0 hδ_def hj heps0 heps1 hopt_eq hlam0 hlam_fourth hk_64
  have hr_tend := rank_min_tendsto_atTop M hγ hn_tend hd_ratio hr_eq
  refine fast_decay_liminf_from_bounds hk hlamMin0 hδ_def hη_def hj heps0 heps1 hopt_eq
    (by linarith) hlamMin_le hδ_le M hr_eq
    (fun m hr => by rw [heig m ⟨0, hr⟩]; simp)
    (fun m => by simp_rw [heig m]; exact exp_posEigenvalues_sum_le (M m).sampleCov.rank hρ)
    hopt hψ ?_
  filter_upwards [(Filter.tendsto_atTop.mp hr_tend) (1 + ρ⁻¹ * Real.log (1 / lamStar))] with m hm
  have hopt_m := hopt m
  have hlow := relSuboptimality_exp_decay_lower (M m) hk hlamMin0 hδ_def hη_def hρ
    (hopt_m.symm ▸ hm) (heig m) hj heps0.le heps1.le (hopt_m.symm ▸ hopt_eq)
    (hopt_m.symm ▸ hlam) (hopt_m.symm ▸ hk_ge) (hψ m)
  rwa [hopt_m] at hlow

/-- Fixed-$k$ asymptotic lower bound on the $\liminf$ of relative sub-optimality as
$d, n \to \infty$ with fixed aspect ratio $\gamma = d / n > 0$ under fast power-law eigenvalue
decay $s_i = i^{-\alpha}$ ($\alpha > 1$) (`RiskLimit:Lower:Formal`, polynomial case Part 1). -/
theorem fast_decay_poly_riskLimit_part1
    {k j : ℕ} {α γ lamStar lamMin eps δ η : ℝ}
    (hk : 2 ≤ k) (hlamMin0 : 0 < lamMin) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη_def : η = (k * lamMin)⁻¹) (hα : 1 < α) (hγ : 0 < γ)
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_eq : lamStar = lamMin + ((j : ℝ) + eps) * δ)
    (hlam : lamStar < (2 : ℝ) ^ (-(1 + 2 * α)) *
      (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)))
    (hk_ge : (1 / lamMin) * max (64 * Real.log (1 + 1 / lamStar))
        (((17 * (2 : ℝ) ^ α) / lamStar ^ (1 - α⁻¹)) *
          ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ))
    {n d : ℕ → ℕ} [∀ m, NeZero (n m)] [∀ m, NeZero (d m)]
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    (M : ∀ m, LinearRegressionModel (n m) (d m) (Ω m))
    (hn_tend : Tendsto n atTop atTop) (hd_ratio : ∀ m, (d m : ℝ) / (n m : ℝ) = γ)
    (hr_eq : ∀ m, (M m).sampleCov.rank = min (d m) (n m))
    (heig : ∀ m (i : Fin (M m).sampleCov.rank), (M m).posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hopt : ∀ m, (M m).optLam = lamStar) (hψ : ∀ m, (M m).ψ = 1) :
    (polyComparisonConst α / min (1 - eps) eps ^ 2) * (lamStar * k / (1 - lamMin)) ^ 2 ≤
      liminf (fun m => (M m).relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k)) atTop := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α + 1 := by linarith
  have hlam0 : 0 < lamStar := hopt 0 ▸ (M 0).optLam_pos
  have hc64 : 0 < 1 - Real.exp (-(1 / 64 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlam_fourth : lamStar < 1 / 4 := by
    have h2pow : (2 : ℝ) ^ (-(1 + 2 * α)) ≤ 1 / 8 := by
      rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-(3 : ℝ)) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hbr_gt1 : 1 < 1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ :=
      lt_add_of_pos_right 1 (by positivity)
    have hbr_le1 : (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^
        (-α / (α + 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbr_gt1.le
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα0.le) hα1.le)
    linarith [mul_le_mul h2pow hbr_le1 (by positivity) (by norm_num)]
  have hk_64 : (1 / lamMin) * (64 * Real.log (1 + 1 / lamStar)) ≤ (k : ℝ) :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hk_ge
  obtain ⟨_, _, hlamMin_le, hδ_le⟩ :=
    grid_params_from_hk64 hk hlamMin0 hδ_def hj heps0 heps1 hopt_eq hlam0 hlam_fourth hk_64
  have hr_tend := rank_min_tendsto_atTop M hγ hn_tend hd_ratio hr_eq
  refine fast_decay_liminf_from_bounds hk hlamMin0 hδ_def hη_def hj heps0 heps1 hopt_eq
    (by linarith) hlamMin_le hδ_le M hr_eq
    (fun m hr => by rw [heig m ⟨0, hr⟩]; simp)
    (fun m => by simp_rw [heig m]; exact fast_poly_posEigenvalues_sum_le (M m).sampleCov.rank hα)
    hopt hψ ?_
  filter_upwards [(Filter.tendsto_atTop.mp hr_tend) (lamStar ^ (-α⁻¹))] with m hm
  have hopt_m := hopt m
  have hlow := relSuboptimality_poly_decay_lower (M m) hk hlamMin0 hδ_def hη_def hα
    (hopt_m.symm ▸ hm) (heig m) hj heps0.le heps1.le (hopt_m.symm ▸ hopt_eq)
    (hopt_m.symm ▸ hlam) (hopt_m.symm ▸ hk_ge) (hψ m)
  rwa [hopt_m] at hlow

/-- Convergence `lamStar k → 0` along the fast-decay schedule
$j_k \in \{\lceil (k - 1)^{1/2 + \delta'} \rceil, \dots,
\lfloor (k - 1)^{1 - \delta''} \rfloor\}$. -/
theorem fast_decay_seq_tendsto_zero {δ' δ'' eps : ℝ} {j : ℕ → ℕ} {lamStar : ℕ → ℝ}
    (_hδ'0 : 0 < δ') (_hδ'1 : δ' < 1 / 2) (hδ''0 : 0 < δ'') (_hδ''1 : δ'' < 1 / 2 - δ')
    (heps0 : 0 < eps) (_heps1 : eps < 1)
    (hj_ub : ∀ᶠ (k : ℕ) in atTop, j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ'')))
    (hlamStar_def : ∀ k, lamStar k = 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ))) :
    Tendsto lamStar atTop (𝓝 0) :=
  seq_lamStar_tendsto_zero hδ''0 heps0 hj_ub hlamStar_def

private lemma fast_decay_seq_lb {δ' δ'' eps : ℝ} {j : ℕ → ℕ} {lamStar : ℕ → ℝ}
    (_hδ'0 : 0 < δ') (_hδ'1 : δ' < 1 / 2) (hδ''0 : 0 < δ'') (_hδ''1 : δ'' < 1 / 2 - δ')
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hj_range : ∀ᶠ (k : ℕ) in atTop,
      Nat.ceil (((k : ℝ) - 1) ^ (1 / 2 + δ')) ≤ j k ∧
        j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ'')))
    (hlamStar_def : ∀ k, lamStar k = 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ))) :
    ∀ᶠ (k : ℕ) in atTop,
      j k ≤ k - 2 ∧ 0 < lamStar k ∧ lamStar k < 1 ∧
        ((k : ℝ) - 1) ^ (-(1 / 2 - δ')) ≤ lamStar k := by
  have hrpow_small : ∀ᶠ (k : ℕ) in atTop, ((k : ℝ) - 1) ^ (-δ'') ≤ (1 / 2 : ℝ) :=
    (tendsto_natCast_sub_one_rpow_neg_nhds_zero hδ''0).eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 3, hj_range, hrpow_small] with
      k hk3 ⟨hj_lb, hj_ub⟩ hrpow
  have hk2 : 2 ≤ k := by omega
  have hk_r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hj_real_ub : (j k : ℝ) ≤ ((k : ℝ) - 1) ^ (1 - δ'') :=
    (Nat.cast_le.mpr hj_ub).trans (Nat.floor_le (by positivity))
  have hj_half : (j k : ℝ) ≤ ((k : ℝ) - 1) / 2 := by
    have hid : ((k : ℝ) - 1) ^ (1 - δ'') = ((k : ℝ) - 1) * ((k : ℝ) - 1) ^ (-δ'') := by
      rw [show (1 - δ'' : ℝ) = 1 + (-δ'') by ring, Real.rpow_add hk1_pos, Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_left hrpow hk1_pos.le]
  have hj_le_k2 : j k ≤ k - 2 := by
    have : (j k : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk2, Nat.cast_ofNat]; linarith
    exact Nat.cast_le.mp this
  have hjk_lt : eps + (j k : ℝ) < (k : ℝ) - 1 := by
    have hj_r : (j k : ℝ) ≤ (k : ℝ) - 2 := by
      have := Nat.cast_le (α := ℝ).mpr hj_le_k2; rwa [Nat.cast_sub hk2, Nat.cast_ofNat] at this
    linarith
  have hj_nn : (0 : ℝ) ≤ j k := Nat.cast_nonneg (j k)
  have hden_pos : 0 < (k : ℝ) - 1 + eps + (j k : ℝ) := by linarith
  have hlam0 : 0 < lamStar k := by rw [hlamStar_def k]; exact div_pos (by positivity) hden_pos
  have hlam1 : lamStar k < 1 := by rw [hlamStar_def k, div_lt_one hden_pos]; linarith
  have hj_real_lb : ((k : ℝ) - 1) ^ (1 / 2 + δ') ≤ (j k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hj_lb)
  have hrpow_div : ((k : ℝ) - 1) ^ (1 / 2 + δ') / ((k : ℝ) - 1) =
      ((k : ℝ) - 1) ^ (-(1 / 2 - δ')) := by
    conv_lhs => rhs; rw [← Real.rpow_one ((k : ℝ) - 1)]
    rw [← Real.rpow_sub hk1_pos]; congr 1; ring
  have hlb : ((k : ℝ) - 1) ^ (-(1 / 2 - δ')) ≤ lamStar k := by
    rw [hlamStar_def k, ← hrpow_div]
    calc ((k : ℝ) - 1) ^ (1 / 2 + δ') / ((k : ℝ) - 1)
        = (2 * ((k : ℝ) - 1) ^ (1 / 2 + δ')) / (2 * ((k : ℝ) - 1)) :=
          (mul_div_mul_left _ _ two_ne_zero).symm
      _ ≤ (2 * (eps + (j k : ℝ))) / ((k : ℝ) - 1 + eps + (j k : ℝ)) :=
          div_le_div₀ (by positivity) (by linarith) hden_pos (by linarith)
  exact ⟨hj_le_k2, hlam0, hlam1, hlb⟩

/-- Divergence `k * (lamStar k)^2 → +∞` and `(lamStar k * k)^2 → +∞` along the fast-decay
schedule. -/
theorem fast_decay_seq_mul_sq_tendsto_atTop {δ' δ'' eps : ℝ} {j : ℕ → ℕ} {lamStar : ℕ → ℝ}
    (hδ'0 : 0 < δ') (hδ'1 : δ' < 1 / 2) (hδ''0 : 0 < δ'') (hδ''1 : δ'' < 1 / 2 - δ')
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hj_range : ∀ᶠ (k : ℕ) in atTop,
      Nat.ceil (((k : ℝ) - 1) ^ (1 / 2 + δ')) ≤ j k ∧
        j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ'')))
    (hlamStar_def : ∀ k, lamStar k = 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ))) :
    Tendsto (fun k : ℕ => (k : ℝ) * (lamStar k) ^ 2) atTop atTop ∧
      Tendsto (fun k : ℕ => (lamStar k * (k : ℝ)) ^ 2) atTop atTop := by
  have hlb := fast_decay_seq_lb hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1 hj_range hlamStar_def
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) - 1) ^ (2 * δ')) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 2 * δ')).comp tendsto_natCast_sub_one_atTop
  have hk_mul_sq : Tendsto (fun k : ℕ => (k : ℝ) * (lamStar k) ^ 2) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop 2, hlb] with k hk ⟨_, _, _, hlam_lb⟩
    have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hsq : (((k : ℝ) - 1) ^ (-(1 / 2 - δ'))) ^ 2 ≤ (lamStar k) ^ 2 := by gcongr
    have hrpow_eq : ((k : ℝ) - 1) * (((k : ℝ) - 1) ^ (-(1 / 2 - δ'))) ^ 2 =
        ((k : ℝ) - 1) ^ (2 * δ') := by
      conv_lhs => lhs; rw [← Real.rpow_one ((k : ℝ) - 1)]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk1_pos.le, ← Real.rpow_add hk1_pos]
      congr 1; push_cast; ring
    calc ((k : ℝ) - 1) ^ (2 * δ')
        = ((k : ℝ) - 1) * (((k : ℝ) - 1) ^ (-(1 / 2 - δ'))) ^ 2 := hrpow_eq.symm
      _ ≤ (k : ℝ) * (lamStar k) ^ 2 := mul_le_mul (by linarith) hsq (by positivity) (by positivity)
  have h2 : Tendsto (fun k : ℕ => ((k : ℝ) - 1) ^ (1 + 2 * δ')) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 1 + 2 * δ')).comp tendsto_natCast_sub_one_atTop
  have hprod_sq : Tendsto (fun k : ℕ => (lamStar k * (k : ℝ)) ^ 2) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ h2
    filter_upwards [eventually_ge_atTop 2, hlb] with k hk ⟨_, _, _, hlam_lb⟩
    have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hmul : ((k : ℝ) - 1) ^ (1 / 2 + δ') ≤ lamStar k * (k : ℝ) := by
      have hid : ((k : ℝ) - 1) ^ (1 / 2 + δ') =
          ((k : ℝ) - 1) ^ (-(1 / 2 - δ')) * ((k : ℝ) - 1) := by
        conv_rhs => rhs; rw [← Real.rpow_one ((k : ℝ) - 1)]
        rw [← Real.rpow_add hk1_pos]; congr 1; ring
      rw [hid]
      exact mul_le_mul hlam_lb (by linarith) hk1_pos.le (by positivity)
    have hsq : (((k : ℝ) - 1) ^ (1 / 2 + δ')) ^ 2 ≤ (lamStar k * (k : ℝ)) ^ 2 := by gcongr
    have hrpow_eq : (((k : ℝ) - 1) ^ (1 / 2 + δ')) ^ 2 = ((k : ℝ) - 1) ^ (1 + 2 * δ') := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk1_pos.le]; congr 1; push_cast; ring
    rwa [hrpow_eq] at hsq
  exact ⟨hk_mul_sq, hprod_sq⟩

/-- Asymptotic verification that all parameter conditions of `thm:mainGDvsRidge_Upper:exp` hold
eventually along the fast-decay schedule. -/
theorem fast_decay_exp_params_eventually
    {ρ δ' δ'' eps : ℝ} {j : ℕ → ℕ} {lamStar lamMin : ℕ → ℝ}
    (_hρ : 0 < ρ) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1 / 2)
    (hδ''0 : 0 < δ'') (hδ''1 : δ'' < 1 / 2 - δ')
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hj_range : ∀ᶠ (k : ℕ) in atTop,
      Nat.ceil (((k : ℝ) - 1) ^ (1 / 2 + δ')) ≤ j k ∧
        j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ'')))
    (hlamStar_def : ∀ k, lamStar k = 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ)))
    (hlamMin_def : ∀ k, lamMin k = lamStar k / 2) :
    ∀ᶠ (k : ℕ) in atTop,
      2 ≤ k ∧ 0 < lamMin k ∧ j k ≤ k - 2 ∧
        lamStar k < (2 * expDecayC ρ)⁻¹ ∧
        (1 / lamMin k) * max (64 * Real.log (1 + 1 / lamStar k))
          ((8 * Real.exp 1 / lamStar k) *
            ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))))) ≤ (k : ℝ) := by
  have hlb := fast_decay_seq_lb hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1 hj_range hlamStar_def
  have hzero := fast_decay_seq_tendsto_zero hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1
    (hj_range.mono fun _ h => h.2) hlamStar_def
  have hmul_sq := (fast_decay_seq_mul_sq_tendsto_atTop hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1
    hj_range hlamStar_def).1
  have hC_pos : 0 < (2 * expDecayC ρ)⁻¹ := inv_pos.mpr (mul_pos zero_lt_two (expDecayC_pos ρ))
  set C_exp : ℝ := (8 * Real.exp 1) * ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))))
  filter_upwards [eventually_ge_atTop 2, hlb, hzero.eventually (Iio_mem_nhds hC_pos),
    (Filter.tendsto_atTop.mp hmul_sq) (max 128 (2 * C_exp))] with
      k hk2 ⟨hj_le_k2, hlam0, _, _⟩ hlam_lt hk_l
  have hlamMin0 : 0 < lamMin k := by rw [hlamMin_def k]; positivity
  have hbranch1 := fast_decay_branch1_le hlam0 (hlamMin_def k) ((le_max_left _ _).trans hk_l)
  have hbranch2 : (1 / lamMin k) * ((8 * Real.exp 1 / lamStar k) *
        ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))))) ≤ (k : ℝ) := by
    have h2C : 2 * C_exp ≤ (k : ℝ) * (lamStar k) ^ 2 := (le_max_right _ _).trans hk_l
    have heq : (1 / lamMin k) * ((8 * Real.exp 1 / lamStar k) *
          ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))))) =
        (2 * C_exp) / (lamStar k) ^ 2 := by
      rw [hlamMin_def k]; dsimp [C_exp]; field_simp
    rw [heq, div_le_iff₀ (sq_pos_of_pos hlam0)]; linarith
  have hk_ge : (1 / lamMin k) * max (64 * Real.log (1 + 1 / lamStar k))
      ((8 * Real.exp 1 / lamStar k) *
        ((1 + Real.exp (-ρ)) / (1 - Real.exp (-(1 / 64 : ℝ))))) ≤ (k : ℝ) := by
    rw [mul_max_of_nonneg _ _ (by positivity)]; exact max_le hbranch1 hbranch2
  exact ⟨hk2, hlamMin0, hj_le_k2, hlam_lt, hk_ge⟩

/-- Asymptotic verification that all parameter conditions of `thm:mainGDvsRidge_Upper:poly` hold
eventually along the fast-decay schedule. -/
theorem fast_decay_poly_params_eventually
    {α δ' δ'' eps : ℝ} {j : ℕ → ℕ} {lamStar lamMin : ℕ → ℝ}
    (hα : 1 < α) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1 / 2)
    (hδ''0 : 0 < δ'') (hδ''1 : δ'' < 1 / 2 - δ')
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hj_range : ∀ᶠ (k : ℕ) in atTop,
      Nat.ceil (((k : ℝ) - 1) ^ (1 / 2 + δ')) ≤ j k ∧
        j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ'')))
    (hlamStar_def : ∀ k, lamStar k = 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ)))
    (hlamMin_def : ∀ k, lamMin k = lamStar k / 2) :
    ∀ᶠ (k : ℕ) in atTop,
      2 ≤ k ∧ 0 < lamMin k ∧ j k ≤ k - 2 ∧
        lamStar k < (2 : ℝ) ^ (-(1 + 2 * α)) *
          (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1)) ∧
        (1 / lamMin k) * max (64 * Real.log (1 + 1 / lamStar k))
          (((17 * (2 : ℝ) ^ α) / lamStar k ^ (1 - α⁻¹)) *
            ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hαm : 0 < α - 1 := sub_pos.mpr hα
  have hlb := fast_decay_seq_lb hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1 hj_range hlamStar_def
  have hzero := fast_decay_seq_tendsto_zero hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1
    (hj_range.mono fun _ h => h.2) hlamStar_def
  have hmul_sq := (fast_decay_seq_mul_sq_tendsto_atTop hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1
    hj_range hlamStar_def).1
  have hc64 : 0 < 1 - Real.exp (-(1 / 64 : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  set B_poly : ℝ := (2 : ℝ) ^ (-(1 + 2 * α)) *
    (1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ^ (-α / (α + 1))
  have hB_pos : 0 < B_poly := by
    have : 0 < 1 + (2 : ℝ) ^ (4 + 3 * α) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹ := by positivity
    positivity
  set C_poly : ℝ := (17 * (2 : ℝ) ^ α) * ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹
  filter_upwards [eventually_ge_atTop 2, hlb, hzero.eventually (Iio_mem_nhds hB_pos),
    (Filter.tendsto_atTop.mp hmul_sq) (max 128 (2 * C_poly))] with
      k hk2 ⟨hj_le_k2, hlam0, hlam1, _⟩ hlam_lt hk_l
  have hlamMin0 : 0 < lamMin k := by rw [hlamMin_def k]; positivity
  have hbranch1 := fast_decay_branch1_le hlam0 (hlamMin_def k) ((le_max_left _ _).trans hk_l)
  have hbranch2 : (1 / lamMin k) * (((17 * (2 : ℝ) ^ α) / lamStar k ^ (1 - α⁻¹)) *
        ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ) := by
    have h2C : 2 * C_poly ≤ (k : ℝ) * (lamStar k) ^ 2 := (le_max_right _ _).trans hk_l
    have hpow_ge : (lamStar k) ^ 2 ≤ lamStar k * (lamStar k) ^ (1 - α⁻¹) := by
      have hexp : lamStar k ^ (1 : ℝ) * (lamStar k) ^ (1 - α⁻¹) = (lamStar k) ^ (2 - α⁻¹) := by
        rw [← Real.rpow_add hlam0]; congr 1; ring
      conv_lhs => rw [← Real.rpow_natCast (lamStar k) 2, Nat.cast_ofNat]
      conv_rhs => lhs; rw [← Real.rpow_one (lamStar k)]
      rw [hexp]
      exact Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1.le (by linarith [(inv_pos.mpr hα0).le])
    have h2_inv : (lamStar k * (lamStar k) ^ (1 - α⁻¹))⁻¹ ≤ ((lamStar k) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hlam0) hpow_ge
    have heq : (1 / lamMin k) * (((17 * (2 : ℝ) ^ α) / lamStar k ^ (1 - α⁻¹)) *
          ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) =
        (2 * C_poly) * (lamStar k * (lamStar k) ^ (1 - α⁻¹))⁻¹ := by
      rw [hlamMin_def k]; dsimp [C_poly]
      have hne1 : lamStar k ≠ 0 := hlam0.ne'
      have hne2 : (lamStar k) ^ (1 - α⁻¹) ≠ 0 := (Real.rpow_pos_of_pos hlam0 _).ne'
      field_simp
    rw [heq]
    calc (2 * C_poly) * (lamStar k * (lamStar k) ^ (1 - α⁻¹))⁻¹
        ≤ (2 * C_poly) * ((lamStar k) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left h2_inv (by positivity)
      _ = (2 * C_poly) / (lamStar k) ^ 2 := (div_eq_mul_inv _ _).symm
      _ ≤ (k : ℝ) := (div_le_iff₀ (sq_pos_of_pos hlam0)).mpr (by linarith)
  have hk_ge : (1 / lamMin k) * max (64 * Real.log (1 + 1 / lamStar k))
      (((17 * (2 : ℝ) ^ α) / lamStar k ^ (1 - α⁻¹)) *
        ((α + 1) / (α - 1)) * (1 - Real.exp (-(1 / 64 : ℝ)))⁻¹) ≤ (k : ℝ) := by
    rw [mul_max_of_nonneg _ _ (by positivity)]; exact max_le hbranch1 hbranch2
  exact ⟨hk2, hlamMin0, hj_le_k2, hlam_lt, hk_ge⟩

/-- Iterated limit $\lim_{k \to \infty} \liminf_{d, n \to \infty,\, d/n = \gamma}
\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta_k, k), \mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min, k},
k)) = \infty$ under exponential eigenvalue decay (`RiskLimit:Lower:Formal`, exponential case). -/
theorem fast_decay_riskLimit_exp
    {ρ γ δ' δ'' eps : ℝ} {j : ℕ → ℕ} {lamStar lamMin η : ℕ → ℝ}
    (hρ : 0 < ρ) (hγ : 0 < γ) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1 / 2)
    (hδ''0 : 0 < δ'') (hδ''1 : δ'' < 1 / 2 - δ')
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hj_range : ∀ᶠ (k : ℕ) in atTop,
      Nat.ceil (((k : ℝ) - 1) ^ (1 / 2 + δ')) ≤ j k ∧
        j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ'')))
    (hlamStar_def : ∀ k, lamStar k = 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ)))
    (hlamMin_def : ∀ k, lamMin k = lamStar k / 2)
    (hη_def : ∀ k, η k = ((k : ℝ) * lamMin k)⁻¹)
    {n d : ℕ → ℕ → ℕ} [∀ k m, NeZero (n k m)] [∀ k m, NeZero (d k m)]
    {Ω : ℕ → ℕ → Type*} [∀ k m, MeasurableSpace (Ω k m)]
    (M : ∀ k m, LinearRegressionModel (n k m) (d k m) (Ω k m))
    (hn_tend : ∀ᶠ k in atTop, Tendsto (n k) atTop atTop)
    (hd_ratio : ∀ᶠ k in atTop, ∀ m, (d k m : ℝ) / (n k m : ℝ) = γ)
    (hr_eq : ∀ᶠ k in atTop, ∀ m, (M k m).sampleCov.rank = min (d k m) (n k m))
    (heig : ∀ᶠ k in atTop, ∀ m (i : Fin (M k m).sampleCov.rank),
      (M k m).posEigenvalues i = Real.exp (-ρ * (i : ℝ)))
    (hopt : ∀ᶠ k in atTop, ∀ m, (M k m).optLam = lamStar k)
    (hψ : ∀ᶠ k in atTop, ∀ m, (M k m).ψ = 1) :
    Tendsto (fun k => liminf (fun m =>
        (M k m).relSuboptimality (gdGrid (η k) k) (uniformRidgeGrid (lamMin k) k)) atTop)
      atTop atTop := by
  refine fast_decay_iterated_step M (expComparisonConst_pos ρ) heps0 heps1 hlamMin_def
    (fast_decay_seq_mul_sq_tendsto_atTop hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1
      hj_range hlamStar_def).2 ?_
  filter_upwards [fast_decay_exp_params_eventually hρ hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1 hj_range
    hlamStar_def hlamMin_def, fast_decay_seq_lb hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1 hj_range
    hlamStar_def, hn_tend, hd_ratio, hr_eq, heig, hopt, hψ] with
      k ⟨hk2, hlamMin0, hj_k, hlam_lt, hk_ge⟩ ⟨_, _, hlam1, _⟩
      hn_k hd_k hr_k heig_k hopt_k hψ_k
  exact ⟨hlamMin0, hlam1, fast_decay_exp_riskLimit_part1 hk2 hlamMin0 rfl (hη_def k) hρ hγ hj_k
    heps0 heps1 (seq_lamStar_eq hk2 heps0.le (hlamStar_def k) (hlamMin_def k))
    hlam_lt hk_ge (M k) hn_k hd_k hr_k heig_k hopt_k hψ_k⟩

/-- Iterated limit $\lim_{k \to \infty} \liminf_{d, n \to \infty,\, d/n = \gamma}
\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta_k, k), \mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min, k},
k)) = \infty$ under fast power-law eigenvalue decay (`RiskLimit:Lower:Formal`, polynomial case). -/
theorem fast_decay_riskLimit_poly
    {α γ δ' δ'' eps : ℝ} {j : ℕ → ℕ} {lamStar lamMin η : ℕ → ℝ}
    (hα : 1 < α) (hγ : 0 < γ) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1 / 2)
    (hδ''0 : 0 < δ'') (hδ''1 : δ'' < 1 / 2 - δ')
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hj_range : ∀ᶠ (k : ℕ) in atTop,
      Nat.ceil (((k : ℝ) - 1) ^ (1 / 2 + δ')) ≤ j k ∧
        j k ≤ Nat.floor (((k : ℝ) - 1) ^ (1 - δ'')))
    (hlamStar_def : ∀ k, lamStar k = 2 * (eps + (j k : ℝ)) / ((k : ℝ) - 1 + eps + (j k : ℝ)))
    (hlamMin_def : ∀ k, lamMin k = lamStar k / 2)
    (hη_def : ∀ k, η k = ((k : ℝ) * lamMin k)⁻¹)
    {n d : ℕ → ℕ → ℕ} [∀ k m, NeZero (n k m)] [∀ k m, NeZero (d k m)]
    {Ω : ℕ → ℕ → Type*} [∀ k m, MeasurableSpace (Ω k m)]
    (M : ∀ k m, LinearRegressionModel (n k m) (d k m) (Ω k m))
    (hn_tend : ∀ᶠ k in atTop, Tendsto (n k) atTop atTop)
    (hd_ratio : ∀ᶠ k in atTop, ∀ m, (d k m : ℝ) / (n k m : ℝ) = γ)
    (hr_eq : ∀ᶠ k in atTop, ∀ m, (M k m).sampleCov.rank = min (d k m) (n k m))
    (heig : ∀ᶠ k in atTop, ∀ m (i : Fin (M k m).sampleCov.rank),
      (M k m).posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α))
    (hopt : ∀ᶠ k in atTop, ∀ m, (M k m).optLam = lamStar k)
    (hψ : ∀ᶠ k in atTop, ∀ m, (M k m).ψ = 1) :
    Tendsto (fun k => liminf (fun m =>
        (M k m).relSuboptimality (gdGrid (η k) k) (uniformRidgeGrid (lamMin k) k)) atTop)
      atTop atTop := by
  refine fast_decay_iterated_step M (polyComparisonConst_pos hα) heps0 heps1 hlamMin_def
    (fast_decay_seq_mul_sq_tendsto_atTop hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1
      hj_range hlamStar_def).2 ?_
  filter_upwards [fast_decay_poly_params_eventually hα hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1 hj_range
    hlamStar_def hlamMin_def, fast_decay_seq_lb hδ'0 hδ'1 hδ''0 hδ''1 heps0 heps1 hj_range
    hlamStar_def, hn_tend, hd_ratio, hr_eq, heig, hopt, hψ] with
      k ⟨hk2, hlamMin0, hj_k, hlam_lt, hk_ge⟩ ⟨_, _, hlam1, _⟩
      hn_k hd_k hr_k heig_k hopt_k hψ_k
  exact ⟨hlamMin0, hlam1, fast_decay_poly_riskLimit_part1 hk2 hlamMin0 rfl (hη_def k) hα hγ hj_k
    heps0 heps1 (seq_lamStar_eq hk2 heps0.le (hlamStar_def k) (hlamMin_def k))
    hlam_lt hk_ge (M k) hn_k hd_k hr_k heig_k hopt_k hψ_k⟩

end FastDecayRiskLimits

end Papers.arxiv_2108_11872
