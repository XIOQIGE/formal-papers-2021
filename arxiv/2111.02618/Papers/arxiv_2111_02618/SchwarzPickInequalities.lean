module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Bojana Purtić, and Miodrag
   Mateljević, "Schwarz-Pick Lemma for Harmonic and Hyperbolic Harmonic Functions",
   arXiv:2111.02618 (v1), https://arxiv.org/abs/2111.02618. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperbolicHarmonic.GeneralizedPoisson
public import PaperLib.Analysis.HyperbolicHarmonic.Laplacian
public import Papers.arxiv_2111_02618.PoincareContraction

import PaperLib.Analysis.HyperbolicHarmonic.MobiusExt
import Papers.arxiv_2111_02618.CapAngleInequalities
import Papers.arxiv_2111_02618.LiuConjectureCounterexample
import TauCeti.Analysis.InnerProductSpace.Harmonic.Ball

/-!
# Higher-Dimensional Schwarz–Pick Inequalities for Harmonic and Hyperbolic Harmonic Functions

Gradient and Poincaré-distance Schwarz–Pick inequalities in dimensions $n \ge 3$ for generalized
$(\alpha, \beta)$-Poisson integrals, bounded Euclidean harmonic functions, and bounded hyperbolic
harmonic functions on the Euclidean unit ball $\mathbb{B}^n$:

1. **Generalized $(\alpha, \beta)$-Poisson origin gradient bound**: for $n \ge 3$, $\beta \ge 0$,
   and $h^* : \mathbb{S}^{n-1} \to [-1, 1]$,
   $\|\nabla P_{\alpha,\beta}[h^*](0)\| \le \beta (1 - P_{\alpha,\beta}[h^*](0)^2)$, with sharp
   constant $\beta$ whenever $\beta > 0$ (characterized both via approximation and via `IsLUB`).
2. **Origin gradient Schwarz–Pick bounds for harmonic and hyperbolic harmonic functions**: for
   $n \ge 3$ and $h : \mathbb{B}^n \to (-1, 1)$,
   $\|\nabla h(0)\| \le \frac{n}{2}(1 - h(0)^2)$ when $h$ is harmonic and
   $\|\nabla h(0)\| \le (n - 1)(1 - h(0)^2)$ when $h$ is hyperbolic harmonic, with sharp
   constants in all dimensions $n \ge 3$ and strict inequality in dimensions $n \ge 4$.
3. **Full-ball Euclidean harmonic Schwarz–Pick inequality**: for $n \ge 3$ and harmonic
   $h : \mathbb{B}^n \to (-1, 1)$,
   $\|\nabla h(x)\| \le \frac{n}{2} \frac{1 - h(x)^2}{1 - \|x\|}$ on $\mathbb{B}^n$, with strict
   inequality for $n \ge 4$.
4. **Full-ball hyperbolic harmonic Schwarz–Pick and Poincaré contraction inequalities**: for
   $n \ge 3$ and hyperbolic harmonic $h : \mathbb{B}^n \to (-1, 1)$,
   $\|\nabla h(x)\| \le (n - 1) \frac{1 - h(x)^2}{1 - \|x\|^2}$ on $\mathbb{B}^n$ (strict for
   $n \ge 4$), and $d_{h_2}(h(x_1), h(x_2)) \le (n - 1)\, d_{h_n}(x_1, x_2)$ for all
   $x_1, x_2 \in \mathbb{B}^n$.

## Main declarations

* `norm_gradient_genPoissonIntegral_zero_le_mul_one_sub_sq`,
  `exists_genPoissonIntegral_norm_gradient_zero_gt`,
  `isLub_norm_gradient_genPoissonIntegral_zero_div_one_sub_sq`.
* `norm_gradient_zero_le_half_dim_mul_of_harmonicOnNhd`,
  `norm_gradient_zero_lt_half_dim_mul_of_harmonicOnNhd`,
  `exists_harmonicOnNhd_norm_gradient_zero_gt`.
* `norm_gradient_zero_le_dim_sub_one_mul_of_isHyperbolicHarmonic`,
  `norm_gradient_zero_lt_dim_sub_one_mul_of_isHyperbolicHarmonic`,
  `exists_isHyperbolicHarmonic_norm_gradient_zero_gt`.
* `norm_gradient_le_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd`,
  `norm_gradient_lt_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd`.
* `norm_gradient_le_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic`,
  `norm_gradient_lt_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic`,
  `poincareBallDist_le_dim_sub_one_mul_of_isHyperbolicHarmonic`.

## Source correspondence

* `main.tex` (`arXiv:2111.02618v1`):
  - Section 2, Theorem `\label{thm2.4}` (lines 461–469) and Section 3 (lines 817–820):
    `norm_gradient_genPoissonIntegral_zero_le_mul_one_sub_sq`,
    `exists_genPoissonIntegral_norm_gradient_zero_gt`,
    `isLub_norm_gradient_genPoissonIntegral_zero_div_one_sub_sq`.
  - Section 2, Corollary `\label{cor11}` (lines 472–485) and Section 3 (lines 818–820):
    `norm_gradient_zero_le_half_dim_mul_of_harmonicOnNhd`,
    `norm_gradient_zero_lt_half_dim_mul_of_harmonicOnNhd`,
    `exists_harmonicOnNhd_norm_gradient_zero_gt`,
    `norm_gradient_zero_le_dim_sub_one_mul_of_isHyperbolicHarmonic`,
    `norm_gradient_zero_lt_dim_sub_one_mul_of_isHyperbolicHarmonic`,
    `exists_isHyperbolicHarmonic_norm_gradient_zero_gt`.
  - Section 2, Theorem `\label{thm2.5}` (lines 489–495) and Section 3 (lines 821–825):
    `norm_gradient_le_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd`,
    `norm_gradient_lt_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd`.
  - Section 2, Theorem `\label{thm2.6}` (lines 497–509) and Section 3 (lines 826–828):
    `norm_gradient_le_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic`,
    `norm_gradient_lt_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic`,
    `poincareBallDist_le_dim_sub_one_mul_of_isHyperbolicHarmonic`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2111_02618

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

/-! ### Section 1: Generalized `(α, β)`-Poisson Origin Gradient Bound and Sharpness -/

/-- Schwarz–Pick origin gradient inequality for generalized `(α, β)`-Poisson integrals in
dimension `n ≥ 3`: for `0 ≤ β` and boundary data `hStar : sphere 0 1 → [-1, 1]` that is a.e.
strongly measurable with respect to the uniform sphere measure,
`‖gradient (genPoissonIntegral α β hStar) 0‖ ≤ β * (1 - (genPoissonIntegral α β hStar 0) ^ 2)`. -/
theorem norm_gradient_genPoissonIntegral_zero_le_mul_one_sub_sq {n : ℕ} (hn : 3 ≤ n) (α : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {hStar : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hhStar_meas : AEStronglyMeasurable hStar
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hhStar_bdd : ∀ y, hStar y ∈ Icc (-1 : ℝ) 1) :
    ‖gradient (genPoissonIntegral α β hStar) 0‖ ≤
      β * (1 - (genPoissonIntegral α β hStar 0) ^ 2) := by
  have hn2 : 2 ≤ n := by omega
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; omega
  set a : ℝ := genPoissonIntegral α β hStar 0
  have ha : a ∈ Icc (-1 : ℝ) 1 := genPoissonIntegral_zero_mem_Icc hd α β hhStar_meas hhStar_bdd
  have hle :=
    norm_gradient_genPoissonIntegral_zero_euclideanSpace_le hn2 α hβ hhStar_meas hhStar_bdd
  change ‖gradient (genPoissonIntegral α β hStar) 0‖ ≤
    genPoissonOriginGradBound n (sphericalCapAngle n a) β at hle
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [genPoissonOriginGradBound_def, unitBallVolumeRatio_three,
      sin_sphericalCapAngle_three_pow ha] at hle
    have hcoeff : 4 * β / (3 : ℕ) * (3 / 4) * (1 - a ^ 2) = β * (1 - a ^ 2) := by
      push_cast; ring
    rwa [hcoeff] at hle
  · rw [genPoissonOriginGradBound_eq_unitSphereAreaRatio hn2] at hle
    have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hσ_pos : 0 < unitSphereAreaRatio n := unitSphereAreaRatio_pos hn2
    have hsin_le := sin_sphericalCapAngle_pow_le_mul_one_sub_sq hn4 ha
    have hmul := mul_le_mul_of_nonneg_left hsin_le
      (by positivity : 0 ≤ 4 * β / ((n : ℝ) - 1) * unitSphereAreaRatio n)
    have hcancel : 4 * β / ((n : ℝ) - 1) * unitSphereAreaRatio n *
        (((n : ℝ) - 1) / (4 * unitSphereAreaRatio n) * (1 - a ^ 2)) = β * (1 - a ^ 2) := by
      field_simp [hn1_pos.ne', hσ_pos.ne']
    exact hle.trans (hmul.trans_eq hcancel)

private lemma exists_capExtremal_origin_gt {n : ℕ} (hn : 3 ≤ n) (α : ℝ) {β c : ℝ}
    (hβ : 0 < β) (hc : c < β) :
    ∃ γ ∈ Ioo (0 : ℝ) Real.pi,
      ∃ a ∈ Ioo (-1 : ℝ) 1,
        ∃ e : EuclideanSpace ℝ (Fin n),
          ‖e‖ = 1 ∧
            a = 2 * normalizedSphericalCapArea n γ - 1 ∧
            sphericalCapAngle n a = γ ∧
            c < β * sphericalCapOriginRatio n γ ∧
            genPoissonCapExtremal α β e γ 0 = a ∧
            ‖gradient (genPoissonCapExtremal α β e γ) 0‖ = genPoissonOriginGradBound n γ β := by
  have hn2 : 2 ≤ n := by omega
  have hlim := tendsto_sphericalCapOriginRatio_nhdsGT_zero hn2
  have hev_gt : ∀ᶠ γ in 𝓝[>] (0 : ℝ), c / β < sphericalCapOriginRatio n γ :=
    hlim.eventually (Ioi_mem_nhds ((div_lt_one hβ).mpr hc))
  have hev_ioo : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ∈ Ioo (0 : ℝ) Real.pi :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds Real.pi_pos))
  obtain ⟨γ, hγ_gt, hγ_ioo⟩ := (hev_gt.and hev_ioo).exists
  have hγ_icc : γ ∈ Icc 0 Real.pi := Ioo_subset_Icc_self hγ_ioo
  set a : ℝ := 2 * normalizedSphericalCapArea n γ - 1
  have ha_mem : a ∈ Ioo (-1 : ℝ) 1 := by
    have h0_lt : 0 < normalizedSphericalCapArea n γ := by
      rw [← normalizedSphericalCapArea_zero n]
      exact strictMonoOn_normalizedSphericalCapArea hn2 ⟨le_rfl, Real.pi_pos.le⟩ hγ_icc hγ_ioo.1
    have hlt_1 : normalizedSphericalCapArea n γ < 1 := by
      rw [← normalizedSphericalCapArea_pi hn2]
      exact strictMonoOn_normalizedSphericalCapArea hn2 hγ_icc ⟨Real.pi_pos.le, le_rfl⟩ hγ_ioo.2
    dsimp only [a]; exact ⟨by linarith, by linarith⟩
  have hγ_eq : sphericalCapAngle n a = γ :=
    sphericalCapAngle_normalizedSphericalCapArea hn2 hγ_icc
  let i₀ : Fin n := ⟨0, by omega⟩
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hatt := genPoissonCapExtremal_attainment hn2 α hβ.le (Ioo_subset_Icc_self ha_mem) he
  rw [hγ_eq] at hatt
  have hc_lt : c < β * sphericalCapOriginRatio n γ := (div_lt_iff₀' hβ).mp hγ_gt
  exact ⟨γ, hγ_ioo, a, ha_mem, e, he, rfl, hγ_eq, hc_lt, hatt.1, hatt.2.2⟩

/-- Sharpness of the constant `β` in the generalized `(α, β)`-Poisson origin gradient inequality:
for `3 ≤ n`, `α : ℝ`, `0 < β`, and every `c < β`, there exists measurable
`hStar : sphere 0 1 → [-1, 1]` such that
`c * (1 - (genPoissonIntegral α β hStar 0) ^ 2) < ‖gradient (genPoissonIntegral α β hStar) 0‖`. -/
theorem exists_genPoissonIntegral_norm_gradient_zero_gt {n : ℕ} (hn : 3 ≤ n) (α : ℝ)
    {β c : ℝ} (hβ : 0 < β) (hc : c < β) :
    ∃ hStar : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
      Measurable hStar ∧ (∀ y, hStar y ∈ Icc (-1 : ℝ) 1) ∧
        c * (1 - (genPoissonIntegral α β hStar 0) ^ 2) <
          ‖gradient (genPoissonIntegral α β hStar) 0‖ := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨γ, hγ_ioo, a, ha_mem, e, _, ha_def, _, hc_lt, h0, hgrad⟩ :=
    exists_capExtremal_origin_gt hn α hβ hc
  refine ⟨sphericalCapExtremalData e γ, measurable_sphericalCapExtremalData e γ,
    sphericalCapExtremalData_mem_Icc e γ, ?_⟩
  have hdef : genPoissonIntegral α β (sphericalCapExtremalData e γ) =
      genPoissonCapExtremal α β e γ :=
    (genPoissonCapExtremal_def α β e γ).symm
  have hbound : genPoissonOriginGradBound n γ β =
      β * sphericalCapOriginRatio n γ * (1 - a ^ 2) :=
    genPoissonOriginGradBound_eq_mul_sphericalCapOriginRatio hn2 hγ_ioo β ha_def
  rw [hdef, h0, hgrad, hbound]
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith [ha_mem.1, ha_mem.2]
  exact mul_lt_mul_of_pos_right hc_lt h1a2

/-- Least-upper-bound characterization (`IsLUB`) of the sharp constant `β` for the normalized
origin gradient ratio `‖gradient (genPoissonIntegral α β hStar) 0‖ / (1 - (h 0) ^ 2)` across all
measurable `[-1, 1]`-valued boundary functions `hStar` with
`genPoissonIntegral α β hStar 0 ∈ (-1, 1)` in dimension `n ≥ 3` when `0 < β`. -/
theorem isLub_norm_gradient_genPoissonIntegral_zero_div_one_sub_sq {n : ℕ} (hn : 3 ≤ n) (α : ℝ)
    {β : ℝ} (hβ : 0 < β) :
    IsLUB
      {r : ℝ | ∃ hStar : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
        Measurable hStar ∧ (∀ y, hStar y ∈ Icc (-1 : ℝ) 1) ∧
          genPoissonIntegral α β hStar 0 ∈ Ioo (-1 : ℝ) 1 ∧
          r = ‖gradient (genPoissonIntegral α β hStar) 0‖ /
            (1 - (genPoissonIntegral α β hStar 0) ^ 2)}
      β := by
  refine ⟨?_, ?_⟩
  · rintro r ⟨hStar, hhStar_meas, hhStar_bdd, h0_mem, rfl⟩
    have h1a2 : 0 < 1 - (genPoissonIntegral α β hStar 0) ^ 2 := by
      nlinarith [h0_mem.1, h0_mem.2]
    refine (div_le_iff₀ h1a2).mpr ?_
    exact norm_gradient_genPoissonIntegral_zero_le_mul_one_sub_sq hn α hβ.le
      hhStar_meas.aestronglyMeasurable hhStar_bdd
  · intro u hu
    by_contra hlt
    push Not at hlt
    obtain ⟨hStar, hhStar_meas, hhStar_bdd, hgt⟩ :=
      exists_genPoissonIntegral_norm_gradient_zero_gt hn α hβ hlt
    have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_euclideanSpace_fin]; omega
    have h0_icc : genPoissonIntegral α β hStar 0 ∈ Icc (-1 : ℝ) 1 :=
      genPoissonIntegral_zero_mem_Icc hd α β hhStar_meas.aestronglyMeasurable hhStar_bdd
    have h1a2_nn : 0 ≤ 1 - (genPoissonIntegral α β hStar 0) ^ 2 := by
      nlinarith [h0_icc.1, h0_icc.2]
    have h1a2_pos : 0 < 1 - (genPoissonIntegral α β hStar 0) ^ 2 := by
      rcases h1a2_nn.eq_or_lt with h0 | hpos
      · have hle0 := norm_gradient_genPoissonIntegral_zero_le_mul_one_sub_sq hn α hβ.le
          hhStar_meas.aestronglyMeasurable hhStar_bdd
        rw [← h0, mul_zero] at hgt hle0
        linarith
      · exact hpos
    have h0_ioo : genPoissonIntegral α β hStar 0 ∈ Ioo (-1 : ℝ) 1 := by
      have habs : |genPoissonIntegral α β hStar 0| < 1 := by
        rw [← sq_lt_one_iff_abs_lt_one]; linarith
      exact abs_lt.mp habs
    have hmem : ‖gradient (genPoissonIntegral α β hStar) 0‖ /
        (1 - (genPoissonIntegral α β hStar 0) ^ 2) ∈
        {r : ℝ | ∃ hStar : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ,
          Measurable hStar ∧ (∀ y, hStar y ∈ Icc (-1 : ℝ) 1) ∧
            genPoissonIntegral α β hStar 0 ∈ Ioo (-1 : ℝ) 1 ∧
            r = ‖gradient (genPoissonIntegral α β hStar) 0‖ /
              (1 - (genPoissonIntegral α β hStar 0) ^ 2)} :=
      ⟨hStar, hhStar_meas, hhStar_bdd, h0_ioo, rfl⟩
    have hle := (div_le_iff₀ h1a2_pos).mp (hu hmem)
    linarith

/-! ### Section 2: Origin Gradient Schwarz–Pick Bounds for Harmonic and Hyperbolic Harmonic Maps -/

/-- Origin gradient Schwarz–Pick inequality for bounded Euclidean harmonic functions in dimension
`n ≥ 3`: for `HarmonicOnNhd h (ball 0 1)` with `h : 𝔹ⁿ → (-1, 1)`,
`‖gradient h 0‖ ≤ (n / 2) * (1 - h 0 ^ 2)`. -/
theorem norm_gradient_zero_le_half_dim_mul_of_harmonicOnNhd {n : ℕ} (hn : 3 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HarmonicOnNhd h (ball 0 1))
    (hbdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1) :
    ‖gradient h 0‖ ≤ ((n : ℝ) / 2) * (1 - h 0 ^ 2) := by
  have hn2 : 2 ≤ n := by omega
  have hle := norm_gradient_zero_le_of_harmonicOnNhd hn2 hu hbdd
  have ha : h 0 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (hbdd 0 (mem_ball_self one_pos))
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [unitBallVolumeRatio_three, sin_sphericalCapAngle_three_pow ha] at hle
    have hcoeff : 2 * (3 / 4 : ℝ) * (1 - h 0 ^ 2) = ((3 : ℕ) / 2 : ℝ) * (1 - h 0 ^ 2) := by
      push_cast; ring
    rwa [hcoeff] at hle
  · have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hω_pos : 0 < unitBallVolumeRatio n := unitBallVolumeRatio_pos n
    have hσ_eq := unitSphereAreaRatio_eq_mul_unitBallVolumeRatio (by omega : 1 ≤ n)
    have hsin_le := sin_sphericalCapAngle_pow_le_mul_one_sub_sq hn4 ha
    have hmul := mul_le_mul_of_nonneg_left hsin_le (by positivity : 0 ≤ 2 * unitBallVolumeRatio n)
    have hcancel : 2 * unitBallVolumeRatio n *
        (((n : ℝ) - 1) / (4 * unitSphereAreaRatio n) * (1 - h 0 ^ 2)) =
        ((n : ℝ) / 2) * (1 - h 0 ^ 2) := by
      rw [hσ_eq]
      field_simp [hn0, hn1, hω_pos.ne']
      ring
    exact hle.trans (hmul.trans_eq hcancel)

/-- Strict origin gradient Schwarz–Pick inequality for bounded Euclidean harmonic functions in
dimensions `n ≥ 4`: for `HarmonicOnNhd h (ball 0 1)` with `h : 𝔹ⁿ → (-1, 1)`,
`‖gradient h 0‖ < (n / 2) * (1 - h 0 ^ 2)`. -/
theorem norm_gradient_zero_lt_half_dim_mul_of_harmonicOnNhd {n : ℕ} (hn : 4 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HarmonicOnNhd h (ball 0 1))
    (hbdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1) :
    ‖gradient h 0‖ < ((n : ℝ) / 2) * (1 - h 0 ^ 2) := by
  have hn2 : 2 ≤ n := by omega
  have hle := norm_gradient_zero_le_of_harmonicOnNhd hn2 hu hbdd
  have ha : h 0 ∈ Ioo (-1 : ℝ) 1 := hbdd 0 (mem_ball_self one_pos)
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hω_pos : 0 < unitBallVolumeRatio n := unitBallVolumeRatio_pos n
  have hσ_eq := unitSphereAreaRatio_eq_mul_unitBallVolumeRatio (by omega : 1 ≤ n)
  have hsin_lt := sin_sphericalCapAngle_pow_lt_mul_one_sub_sq hn ha
  have hmul := mul_lt_mul_of_pos_left hsin_lt (by positivity : 0 < 2 * unitBallVolumeRatio n)
  have hcancel : 2 * unitBallVolumeRatio n *
      (((n : ℝ) - 1) / (4 * unitSphereAreaRatio n) * (1 - h 0 ^ 2)) =
      ((n : ℝ) / 2) * (1 - h 0 ^ 2) := by
    rw [hσ_eq]
    field_simp [hn0, hn1, hω_pos.ne']
    ring
  exact hle.trans_lt (hmul.trans_eq hcancel)

/-- Sharpness of the constant `n / 2` in the Euclidean harmonic origin gradient inequality in
dimension `n ≥ 3`: for every `c < n / 2`, there exists a harmonic function `h : 𝔹ⁿ → (-1, 1)`
such that `c * (1 - h 0 ^ 2) < ‖gradient h 0‖`. -/
theorem exists_harmonicOnNhd_norm_gradient_zero_gt {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c < (n : ℝ) / 2) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      HarmonicOnNhd h (ball 0 1) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1) ∧
        c * (1 - h 0 ^ 2) < ‖gradient h 0‖ := by
  have hn2 : 2 ≤ n := by omega
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hβ : (0 : ℝ) < (n : ℝ) / 2 := by linarith
  obtain ⟨γ, hγ_ioo, a, ha_mem, e, he, ha_def, hγ_eq, hc_lt, _, _⟩ :=
    exists_capExtremal_origin_gt hn 1 hβ hc
  have hsharp := genPoissonCapExtremal_harmonic_sharp hn2 ha_mem he
  dsimp only at hsharp
  rw [hγ_eq] at hsharp
  refine ⟨genPoissonCapExtremal 1 ((n : ℝ) / 2) e γ, hsharp.1, hsharp.2.1, ?_⟩
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hbound : 2 * unitBallVolumeRatio n * Real.sin γ ^ (n - 1) =
      genPoissonOriginGradBound n γ ((n : ℝ) / 2) := by
    rw [genPoissonOriginGradBound_def]
    have hcoeff : 4 * ((n : ℝ) / 2) / (n : ℝ) = 2 := by field_simp [hn0]; ring
    rw [hcoeff]
  have hbound2 : genPoissonOriginGradBound n γ ((n : ℝ) / 2) =
      ((n : ℝ) / 2) * sphericalCapOriginRatio n γ * (1 - a ^ 2) :=
    genPoissonOriginGradBound_eq_mul_sphericalCapOriginRatio hn2 hγ_ioo ((n : ℝ) / 2) ha_def
  rw [hsharp.2.2.1, hsharp.2.2.2, hbound, hbound2]
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith [ha_mem.1, ha_mem.2]
  exact mul_lt_mul_of_pos_right hc_lt h1a2

/-- Origin gradient Schwarz–Pick inequality for bounded hyperbolic harmonic functions in dimension
`n ≥ 3`: for `IsHyperbolicHarmonic h` with `h : 𝔹ⁿ → (-1, 1)`,
`‖gradient h 0‖ ≤ (n - 1) * (1 - h 0 ^ 2)`. -/
theorem norm_gradient_zero_le_dim_sub_one_mul_of_isHyperbolicHarmonic {n : ℕ} (hn : 3 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonic h)
    (hbdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1) :
    ‖gradient h 0‖ ≤ ((n : ℝ) - 1) * (1 - h 0 ^ 2) := by
  have hn2 : 2 ≤ n := by omega
  have hle := norm_gradient_zero_le_of_isHyperbolicHarmonic hn2 hu hbdd
  have ha : h 0 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (hbdd 0 (mem_ball_self one_pos))
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [unitSphereAreaRatio_three, sin_sphericalCapAngle_three_pow ha] at hle
    have hcoeff : 4 * (1 / 2 : ℝ) * (1 - h 0 ^ 2) = ((3 : ℕ) - 1 : ℝ) * (1 - h 0 ^ 2) := by
      push_cast; ring
    rwa [hcoeff] at hle
  · have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hσ_pos : 0 < unitSphereAreaRatio n := unitSphereAreaRatio_pos hn2
    have hsin_le := sin_sphericalCapAngle_pow_le_mul_one_sub_sq hn4 ha
    have hmul := mul_le_mul_of_nonneg_left hsin_le (by positivity : 0 ≤ 4 * unitSphereAreaRatio n)
    have hcancel : 4 * unitSphereAreaRatio n *
        (((n : ℝ) - 1) / (4 * unitSphereAreaRatio n) * (1 - h 0 ^ 2)) =
        ((n : ℝ) - 1) * (1 - h 0 ^ 2) := by
      field_simp [hn1_pos.ne', hσ_pos.ne']
    exact hle.trans (hmul.trans_eq hcancel)

/-- Strict origin gradient Schwarz–Pick inequality for bounded hyperbolic harmonic functions in
dimensions `n ≥ 4`: for `IsHyperbolicHarmonic h` with `h : 𝔹ⁿ → (-1, 1)`,
`‖gradient h 0‖ < (n - 1) * (1 - h 0 ^ 2)`. -/
theorem norm_gradient_zero_lt_dim_sub_one_mul_of_isHyperbolicHarmonic {n : ℕ} (hn : 4 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonic h)
    (hbdd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1) :
    ‖gradient h 0‖ < ((n : ℝ) - 1) * (1 - h 0 ^ 2) := by
  have hn2 : 2 ≤ n := by omega
  have hle := norm_gradient_zero_le_of_isHyperbolicHarmonic hn2 hu hbdd
  have ha : h 0 ∈ Ioo (-1 : ℝ) 1 := hbdd 0 (mem_ball_self one_pos)
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hσ_pos : 0 < unitSphereAreaRatio n := unitSphereAreaRatio_pos hn2
  have hsin_lt := sin_sphericalCapAngle_pow_lt_mul_one_sub_sq hn ha
  have hmul := mul_lt_mul_of_pos_left hsin_lt (by positivity : 0 < 4 * unitSphereAreaRatio n)
  have hcancel : 4 * unitSphereAreaRatio n *
      (((n : ℝ) - 1) / (4 * unitSphereAreaRatio n) * (1 - h 0 ^ 2)) =
      ((n : ℝ) - 1) * (1 - h 0 ^ 2) := by
    field_simp [hn1_pos.ne', hσ_pos.ne']
  exact hle.trans_lt (hmul.trans_eq hcancel)

/-- Sharpness of the constant `n - 1` in the hyperbolic harmonic origin gradient inequality in
dimension `n ≥ 3`: for every `c < n - 1`, there exists a hyperbolic harmonic function
`h : 𝔹ⁿ → (-1, 1)` such that `c * (1 - h 0 ^ 2) < ‖gradient h 0‖`. -/
theorem exists_isHyperbolicHarmonic_norm_gradient_zero_gt {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c < (n : ℝ) - 1) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ,
      IsHyperbolicHarmonic h ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h x ∈ Ioo (-1 : ℝ) 1) ∧
        c * (1 - h 0 ^ 2) < ‖gradient h 0‖ := by
  have hn2 : 2 ≤ n := by omega
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hβ : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  obtain ⟨γ, hγ_ioo, a, ha_mem, e, he, ha_def, hγ_eq, hc_lt, _, _⟩ :=
    exists_capExtremal_origin_gt hn ((n : ℝ) - 1) hβ hc
  have hsharp := genPoissonCapExtremal_hyperbolic_sharp hn2 ha_mem he
  dsimp only at hsharp
  rw [hγ_eq] at hsharp
  refine ⟨genPoissonCapExtremal ((n : ℝ) - 1) ((n : ℝ) - 1) e γ, hsharp.1, hsharp.2.1, ?_⟩
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hbound : 4 * unitSphereAreaRatio n * Real.sin γ ^ (n - 1) =
      genPoissonOriginGradBound n γ ((n : ℝ) - 1) := by
    rw [genPoissonOriginGradBound_eq_unitSphereAreaRatio hn2]
    have hcoeff : 4 * ((n : ℝ) - 1) / ((n : ℝ) - 1) = 4 := by field_simp [hn1]
    rw [hcoeff]
  have hbound2 : genPoissonOriginGradBound n γ ((n : ℝ) - 1) =
      ((n : ℝ) - 1) * sphericalCapOriginRatio n γ * (1 - a ^ 2) :=
    genPoissonOriginGradBound_eq_mul_sphericalCapOriginRatio hn2 hγ_ioo ((n : ℝ) - 1) ha_def
  rw [hsharp.2.2.1, hsharp.2.2.2, hbound, hbound2]
  have h1a2 : 0 < 1 - a ^ 2 := by nlinarith [ha_mem.1, ha_mem.2]
  exact mul_lt_mul_of_pos_right hc_lt h1a2

/-! ### Section 3: Full-Ball Euclidean Harmonic Schwarz–Pick Inequality -/

private lemma harmonicOnNhd_affineRescale {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HarmonicOnNhd h (ball 0 1))
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h y ∈ Ioo (-1 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ h (x + (1 - ‖x‖) • y)
    HarmonicOnNhd g (ball 0 1) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, g y ∈ Ioo (-1 : ℝ) 1) ∧
      g 0 = h x ∧
      ‖gradient g 0‖ = (1 - ‖x‖) * ‖gradient h x‖ := by
  intro g
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hr : 0 < 1 - ‖x‖ := sub_pos.mpr hx1
  have hsub : ball x (1 - ‖x‖) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro y hy
    rw [mem_ball] at hy ⊢
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
      _ < (1 - ‖x‖) + ‖x‖ := by rw [dist_zero_right]; linarith
      _ = 1 := by ring
  have hmap : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, x + (1 - ‖x‖) • y ∈ ball 0 1 := by
    intro y hy
    rw [mem_ball_zero_iff] at hy ⊢
    calc ‖x + (1 - ‖x‖) • y‖
        ≤ ‖x‖ + ‖(1 - ‖x‖) • y‖ := norm_add_le _ _
      _ = ‖x‖ + (1 - ‖x‖) * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
      _ < ‖x‖ + (1 - ‖x‖) * 1 := by nlinarith
      _ = 1 := by ring
  refine ⟨(TauCeti.harmonicOnNhd_comp_const_add_smul_ball_iff x hr).mpr (hu.mono hsub),
    fun y hy ↦ hbdd _ (hmap y hy), ?_, ?_⟩
  · dsimp only [g]; rw [smul_zero, add_zero]
  · have hh_diff : DifferentiableAt ℝ h x := (hu x hx).1.differentiableAt two_ne_zero
    have haff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ x + (1 - ‖x‖) • y)
        ((1 - ‖x‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 := by
      have h1 := ((hasFDerivAt_id (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin n))).const_smul
        (1 - ‖x‖)).const_add x
      simpa using h1
    have h0 : x + (1 - ‖x‖) • (0 : EuclideanSpace ℝ (Fin n)) = x := by simp
    have hh_diff0 : HasFDerivAt h (fderiv ℝ h x)
        (x + (1 - ‖x‖) • (0 : EuclideanSpace ℝ (Fin n))) := by
      rw [h0]
      exact hh_diff.hasFDerivAt
    have hcomp : HasFDerivAt g
        ((fderiv ℝ h x).comp ((1 - ‖x‖) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))
        0 :=
      hh_diff0.comp (0 : EuclideanSpace ℝ (Fin n)) haff
    have hgrad_g : gradient g 0 = (1 - ‖x‖) • gradient h x := by
      rw [gradient, hcomp.fderiv, gradient]
      ext v
      simp [ContinuousLinearMap.comp_id]
    rw [hgrad_g, norm_smul, Real.norm_of_nonneg hr.le]

/-- Full-ball Schwarz–Pick gradient inequality for bounded Euclidean harmonic functions in
dimension `n ≥ 3`: for `HarmonicOnNhd h (ball 0 1)` with `h : 𝔹ⁿ → (-1, 1)` and `x ∈ ball 0 1`,
`‖gradient h x‖ ≤ (n / 2) * (1 - h x ^ 2) / (1 - ‖x‖)`. -/
theorem norm_gradient_le_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd {n : ℕ} (hn : 3 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HarmonicOnNhd h (ball 0 1))
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h y ∈ Ioo (-1 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ‖gradient h x‖ ≤ ((n : ℝ) / 2) * (1 - h x ^ 2) / (1 - ‖x‖) := by
  have hr : 0 < 1 - ‖x‖ := sub_pos.mpr (mem_ball_zero_iff.mp hx)
  obtain ⟨hg_harm, hg_bdd, _, hg_grad⟩ := harmonicOnNhd_affineRescale hu hbdd hx
  have h0 := norm_gradient_zero_le_half_dim_mul_of_harmonicOnNhd hn hg_harm hg_bdd
  simp only [smul_zero, add_zero] at h0
  rw [hg_grad] at h0
  exact (le_div_iff₀ hr).mpr (by linarith)

/-- Strict full-ball Schwarz–Pick gradient inequality for bounded Euclidean harmonic functions in
dimensions `n ≥ 4`: for `HarmonicOnNhd h (ball 0 1)` with `h : 𝔹ⁿ → (-1, 1)` and `x ∈ ball 0 1`,
`‖gradient h x‖ < (n / 2) * (1 - h x ^ 2) / (1 - ‖x‖)`. -/
theorem norm_gradient_lt_half_dim_mul_div_one_sub_norm_of_harmonicOnNhd {n : ℕ} (hn : 4 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hu : HarmonicOnNhd h (ball 0 1))
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h y ∈ Ioo (-1 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ‖gradient h x‖ < ((n : ℝ) / 2) * (1 - h x ^ 2) / (1 - ‖x‖) := by
  have hr : 0 < 1 - ‖x‖ := sub_pos.mpr (mem_ball_zero_iff.mp hx)
  obtain ⟨hg_harm, hg_bdd, _, hg_grad⟩ := harmonicOnNhd_affineRescale hu hbdd hx
  have h0 := norm_gradient_zero_lt_half_dim_mul_of_harmonicOnNhd hn hg_harm hg_bdd
  simp only [smul_zero, add_zero] at h0
  rw [hg_grad] at h0
  exact (lt_div_iff₀ hr).mpr (by linarith)

/-! ### Section 4: Full-Ball Hyperbolic Harmonic Schwarz–Pick and Poincaré Contraction -/

private lemma isHyperbolicHarmonic_mobiusCompose {n : ℕ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsHyperbolicHarmonic h)
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h y ∈ Ioo (-1 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    IsHyperbolicHarmonic (h ∘ realBallMobius x) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, (h ∘ realBallMobius x) y ∈ Ioo (-1 : ℝ) 1) ∧
      (h ∘ realBallMobius x) 0 = h x ∧
      ‖gradient (h ∘ realBallMobius x) 0‖ = (1 - ‖x‖ ^ 2) * ‖gradient h x‖ := by
  refine ⟨hu.comp_realBallMobius hx,
    fun y hy ↦ hbdd _ (mapsTo_ball_realBallMobius hx hy), ?_, ?_⟩
  · simp [realBallMobius_zero_right]
  · exact norm_gradient_comp_realBallMobius_zero hx (hu.differentiableAt hx)

/-- Full-ball Schwarz–Pick gradient inequality for bounded hyperbolic harmonic functions in
dimension `n ≥ 3`: for `IsHyperbolicHarmonic h` with `h : 𝔹ⁿ → (-1, 1)` and `x ∈ ball 0 1`,
`‖gradient h x‖ ≤ (n - 1) * (1 - h x ^ 2) / (1 - ‖x‖ ^ 2)`. -/
theorem norm_gradient_le_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic {n : ℕ}
    (hn : 3 ≤ n) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonic h)
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h y ∈ Ioo (-1 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ‖gradient h x‖ ≤ ((n : ℝ) - 1) * (1 - h x ^ 2) / (1 - ‖x‖ ^ 2) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  obtain ⟨hg_harm, hg_bdd, hg0, hg_grad⟩ := isHyperbolicHarmonic_mobiusCompose hu hbdd hx
  have h0 := norm_gradient_zero_le_dim_sub_one_mul_of_isHyperbolicHarmonic hn hg_harm hg_bdd
  rw [hg0, hg_grad] at h0
  exact (le_div_iff₀ h1x2).mpr (by linarith)

/-- Strict full-ball Schwarz–Pick gradient inequality for bounded hyperbolic harmonic functions in
dimensions `n ≥ 4`: for `IsHyperbolicHarmonic h` with `h : 𝔹ⁿ → (-1, 1)` and `x ∈ ball 0 1`,
`‖gradient h x‖ < (n - 1) * (1 - h x ^ 2) / (1 - ‖x‖ ^ 2)`. -/
theorem norm_gradient_lt_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic {n : ℕ}
    (hn : 4 ≤ n) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonic h)
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h y ∈ Ioo (-1 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    ‖gradient h x‖ < ((n : ℝ) - 1) * (1 - h x ^ 2) / (1 - ‖x‖ ^ 2) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  obtain ⟨hg_harm, hg_bdd, hg0, hg_grad⟩ := isHyperbolicHarmonic_mobiusCompose hu hbdd hx
  have h0 := norm_gradient_zero_lt_dim_sub_one_mul_of_isHyperbolicHarmonic hn hg_harm hg_bdd
  rw [hg0, hg_grad] at h0
  exact (lt_div_iff₀ h1x2).mpr (by linarith)

/-- Poincaré-ball hyperbolic distance contraction for bounded hyperbolic harmonic functions in
dimension `n ≥ 3`: any hyperbolic harmonic function `h : 𝔹ⁿ → (-1, 1)` satisfies
`d_{h_2}(h(x_1), h(x_2)) ≤ (n - 1) * d_{h_n}(x_1, x_2)` for all `x_1, x_2 ∈ 𝔹ⁿ`, embedded along
the first coordinate axis of `Metric.PoincareBall (EuclideanSpace ℝ (Fin 2))`. -/
theorem poincareBallDist_le_dim_sub_one_mul_of_isHyperbolicHarmonic {n : ℕ} (hn : 3 ≤ n)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsHyperbolicHarmonic h)
    (hbdd : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, h y ∈ Ioo (-1 : ℝ) 1)
    (x₁ x₂ : Metric.PoincareBall (EuclideanSpace ℝ (Fin n))) :
    dist
      (Metric.PoincareBall.ofBall
        ⟨EuclideanSpace.single (0 : Fin 2) (h x₁.1), by
          rw [mem_ball_zero_iff, norm_euclideanSpace_single_zero]
          exact abs_lt.mpr (hbdd x₁.1 x₁.2)⟩)
      (Metric.PoincareBall.ofBall
        ⟨EuclideanSpace.single (0 : Fin 2) (h x₂.1), by
          rw [mem_ball_zero_iff, norm_euclideanSpace_single_zero]
          exact abs_lt.mpr (hbdd x₂.1 x₂.2)⟩) ≤
    ((n : ℝ) - 1) * dist x₁ x₂ := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact poincareBallDist_le_mul_of_gradient_bound (by linarith)
    (fun z hz ↦ (hu.differentiableAt hz).differentiableWithinAt) hbdd
    (fun z hz ↦ norm_gradient_le_dim_sub_one_mul_div_one_sub_norm_sq_of_isHyperbolicHarmonic
      hn hu hbdd hz)
    x₁ x₂

end Papers.arxiv_2111_02618
