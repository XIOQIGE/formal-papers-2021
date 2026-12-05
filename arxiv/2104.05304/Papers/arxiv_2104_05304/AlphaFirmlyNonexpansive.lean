module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Bërdëllima, Gabriele Steidl, "On
   α-Firmly Nonexpansive Operators in r-Uniformly Convex Spaces", arXiv:2104.05304v3,
   https://arxiv.org/abs/2104.05304, DOI: https://doi.org/10.1007/s00025-021-01481-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.LpPowerConvexity
public import Papers.arxiv_2104_05304.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# $r$-Uniformly Convex Spaces, Bruck Operators, and $\alpha$-Firmly Nonexpansive Calculus

This module formalizes Section 2 and Subsections 3.1–3.2 of Section 3 of Arian Bërdëllima and
Gabriele Steidl, *On $\alpha$-Firmly
Nonexpansive Operators in $r$-Uniformly Convex Spaces* (`arXiv:2104.05304v3`):

1. **Section 2 ($r$-uniformly convex spaces and metric projections)**:
   - Equivalence between $r$-uniform convexity and a power-type lower bound on the modulus of
     convexity, two-point midpoint $r$-uniform convexity (`\eqref{eq:r-unif}`), Proposition 2.1
     including the sharp $r = 2$ midpoint upgrade, the $c_r \le 2$
     bound on nontrivial normed spaces, the Hilbert parallelogram and weighted quadratic
     identities, and Clarkson / Ball--Carlen--Lieb specializations on $L^p$ and $\ell^p$.
   - Proposition 2.2: singleton existence/uniqueness and quantitative
     $r$-uniformly convex inequalities (`\eqref{eq:identity}`, `\eqref{eq:identityprojection}`) for
     the metric projection onto a nonempty closed convex subset of an $r$-uniformly convex Banach
     space, plus Hilbert-space firm nonexpansiveness of metric projections (Remark 2.3).
2. **Section 3.1–3.2 (Bruck firmly nonexpansive maps and $\alpha$-firmly nonexpansive calculus)**:
   - Remark 3.1: coincidence of Bruck's firm nonexpansiveness (`w ∈ [0, 1)`)
     with antitonicity of `bruckPhi · T x y` on `[0, 1]` on arbitrary real seminormed spaces.
   - Proposition 3.2: inclusion of $w$-firmly nonexpansive operators in
     $\alpha$-firmly nonexpansive operators for $\alpha \in [1 / (1 + w), 1)$, and of Bruck firmly
     nonexpansive operators for $\alpha \in [1 / 2, 1)$.
   - Proposition 3.3 i) & ii): closure of $\alpha$-firmly
     nonexpansive operators under finite convex combinations and finite compositions with explicit
     constants $\alpha_{\max}$ and $(1 + (1 - \alpha_{\max}) / (n^{r - 1} \alpha_{\max}))^{-1}$.

## Main declarations

* `Papers.arxiv_2104_05304.hasMidpointRUniformConvexity_iff_norm_div_two_mul`,
  `Papers.arxiv_2104_05304.norm_midpoint_add_sq_add_norm_midpoint_sub_sq`,
  `Papers.arxiv_2104_05304.norm_one_sub_smul_add_smul_rpow_two`,
  `Papers.arxiv_2104_05304.isRUniformConvex_iff_modulusOfConvexity_power_type`,
  `Papers.arxiv_2104_05304.hasMidpointRUniformConvexity_of_eq_p1_half`,
  `Papers.arxiv_2104_05304.isRUniformConvexWith_four_div_of_eq_r_unif`,
  `Papers.arxiv_2104_05304.isRUniformConvexWith_eight_div_two_of_eq_r_unif`,
  `Papers.arxiv_2104_05304.Lp_eq_r_unif_clarkson`,
  `Papers.arxiv_2104_05304.lp_eq_r_unif_clarkson`,
  `Papers.arxiv_2104_05304.Lp_eq_r_unif_ballCarlenLieb`,
  `Papers.arxiv_2104_05304.lp_eq_r_unif_ballCarlenLieb`,
  `Papers.arxiv_2104_05304.metricProj_singleton_and_rpow_bounds`,
  `Papers.arxiv_2104_05304.lipschitzWith_one_metricProj_hilbert`.
* `Papers.arxiv_2104_05304.isBruckFirmlyNonexpansive_iff_antitoneOn_bruckPhi`,
  `Papers.arxiv_2104_05304.IsWFirmlyNonexpansive.isAlphaFirmlyNonexpansive`,
  `Papers.arxiv_2104_05304.IsBruckFirmlyNonexpansive.isAlphaFirmlyNonexpansive`.
* `Papers.arxiv_2104_05304.isAlphaFirmlyNonexpansive_operatorConvComb`,
  `Papers.arxiv_2104_05304.isAlphaFirmlyNonexpansive_operatorFinComp`.

## Source correspondence

* `fne_Berdellima--Steidl.tex`:
  - Section 2, Proposition 2.1 (`\label{p:p-uniformcvx}`, lines 184–272):
    `hasMidpointRUniformConvexity_iff_norm_div_two_mul`,
    `norm_midpoint_add_sq_add_norm_midpoint_sub_sq`,
    `norm_one_sub_smul_add_smul_rpow_two`,
    `isRUniformConvex_iff_modulusOfConvexity_power_type`,
    `hasMidpointRUniformConvexity_of_eq_p1_half`,
    `isRUniformConvexWith_four_div_of_eq_r_unif`,
    `isRUniformConvexWith_eight_div_two_of_eq_r_unif`,
    `Lp_eq_r_unif_clarkson`, `lp_eq_r_unif_clarkson`,
    `Lp_eq_r_unif_ballCarlenLieb`, `lp_eq_r_unif_ballCarlenLieb`.
  - Proposition 2.2,
    `\label{eq:identityprojection}` (lines 277–306) and Remark 2.3 (`\label{rem:hilbert}`,
    lines 308–316): `metricProj_singleton_and_rpow_bounds`,
    `lipschitzWith_one_metricProj_hilbert`.
  - Remark 3.1 (`\label{rem:bruck}`, lines 334–356):
    `isBruckFirmlyNonexpansive_iff_antitoneOn_bruckPhi`.
  - Proposition 3.2 (`\label{p:Bruck}`, lines 361–392):
    `IsWFirmlyNonexpansive.isAlphaFirmlyNonexpansive`,
    `IsBruckFirmlyNonexpansive.isAlphaFirmlyNonexpansive`.
  - Proposition 3.3 i) & ii) (`\label{p:convexcombinations}`, lines 397–465):
    `isAlphaFirmlyNonexpansive_operatorConvComb`,
    `isAlphaFirmlyNonexpansive_operatorFinComp`.
    (The final sentence of Proposition 3.3 concerning quasi $\alpha$-firmly nonexpansive operators
    requires $\bigcap_{i=1}^n \mathrm{Fix}\,T_i \neq \emptyset$ and is formalized with
    counterexamples and sharp repair in `QuasiAlphaFirmly.lean`.)

## Formalization notes

* For the final sentence of Proposition 3.3 (`fne_Berdellima--Steidl.tex:409`), see
  `Papers/arxiv_2104_05304/QuasiAlphaFirmly.lean` and `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2104_05304

open Filter Metric NormedSpace Real Set
open scoped ENNReal Topology

/-! ### Section 2: $r$-uniformly convex spaces and metric projections -/

section Preliminaries

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Equivalence between `HasMidpointRUniformConvexity X r K` and the scaled-difference midpoint
inequality `‖(2 : ℝ)⁻¹ • (x + y)‖ ^ r + ‖(2 * K)⁻¹ • (x - y)‖ ^ r ≤ (‖x‖ ^ r + ‖y‖ ^ r) / 2`. -/
theorem hasMidpointRUniformConvexity_iff_norm_div_two_mul {r K : ℝ} :
    HasMidpointRUniformConvexity X r K ↔
      2 ≤ r ∧ 0 < K ∧ ∀ x y : X,
        ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ r + ‖(2 * K)⁻¹ • (x - y)‖ ^ r ≤ (‖x‖ ^ r + ‖y‖ ^ r) / 2 := by
  rw [hasMidpointRUniformConvexity_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hK ↦ forall₂_congr fun x y ↦ ?_
  have h2K : 0 ≤ (2 * K)⁻¹ := inv_nonneg.mpr (mul_pos zero_lt_two hK).le
  rw [norm_smul (2 * K)⁻¹ (x - y), Real.norm_of_nonneg h2K, Real.mul_rpow h2K (norm_nonneg _)]

/-- Midpoint parallelogram identity on a real inner product space:
`‖(2 : ℝ)⁻¹ • (x + y)‖ ^ 2 + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2`. -/
theorem norm_midpoint_add_sq_add_norm_midpoint_sub_sq {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x y : H) :
    ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ 2 + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
  have hpar := parallelogram_law_with_norm ℝ x y
  linarith

/-- Exact weighted `r = 2, c = 2` uniform-convexity identity on a real inner product space. -/
theorem norm_one_sub_smul_add_smul_rpow_two {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (w : ℝ) (x y : H) :
    ‖(1 - w) • x + w • y‖ ^ (2 : ℝ) =
      (1 - w) * ‖x‖ ^ (2 : ℝ) + w * ‖y‖ ^ (2 : ℝ) -
        (2 : ℝ) / 2 * w * (1 - w) * ‖x - y‖ ^ (2 : ℝ) := by
  simp only [Real.rpow_two]
  rw [InnerProductSpace.norm_one_sub_smul_add_smul_sq_real]
  ring

/-- A real seminormed space is $r$-uniformly convex if and only if `2 ≤ r` and its modulus of
convexity admits a power-type lower bound `(ε / C) ^ r ≤ TauCeti.modulusOfConvexity X (2 * ε)`
for all `ε ∈ (0, 1]`. -/
theorem isRUniformConvex_iff_modulusOfConvexity_power_type {r : ℝ} :
    IsRUniformConvex X r ↔
      2 ≤ r ∧ ∃ C > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        (ε / C) ^ r ≤ TauCeti.modulusOfConvexity X (2 * ε) := by
  constructor
  · rintro ⟨c, hc⟩
    have hr : 2 ≤ r := hc.1
    refine ⟨hr, max 1 ((2 * r / c) ^ r⁻¹), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun ε hε ↦ hc.le_modulusOfConvexity hε⟩
  · rintro ⟨hr, C, hC, hmod⟩
    exact isRUniformConvex_of_le_modulusOfConvexity hr hC hmod

/-- Proposition 2.1 (first part): if the weighted $r$-uniform convexity inequality holds at
`w = 1 / 2` with constant `c = 8 / (2 * K) ^ r` (`2 ≤ r`, `0 < K`), then two-point midpoint
$r$-uniform convexity holds with constant `K`. -/
theorem hasMidpointRUniformConvexity_of_eq_p1_half {r c K : ℝ} (hr : 2 ≤ r) (hK : 0 < K)
    (hc : c = 8 / (2 * K) ^ r)
    (hhalf : ∀ x y : X,
      ‖(1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y‖ ^ r ≤
        (1 - 1 / 2) * ‖x‖ ^ r + (1 / 2) * ‖y‖ ^ r -
          c / 2 * (1 / 2) * (1 - 1 / 2) * ‖x - y‖ ^ r) :
    HasMidpointRUniformConvexity X r K := by
  rw [hasMidpointRUniformConvexity_iff]
  refine ⟨hr, hK, fun x y ↦ ?_⟩
  have hxy := hhalf x y
  have hcomb : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (2 : ℝ)⁻¹ • (x + y) := by
    rw [show (1 - (1 / 2 : ℝ)) = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, ← smul_add]
  have h2K : 0 < 2 * K := mul_pos zero_lt_two hK
  have hcoeff : c / 2 * (1 / 2) * (1 - 1 / 2) = (2 * K)⁻¹ ^ r := by
    rw [hc, Real.inv_rpow h2K.le, div_eq_mul_inv]
    ring
  rw [hcomb, hcoeff] at hxy
  linarith

/-- Proposition 2.1 (second part): if the two-point midpoint inequality holds with `2 ≤ r` and
`0 < K`, then `X` is $r$-uniformly convex with constant `4 / (2 * K) ^ r`. -/
theorem isRUniformConvexWith_four_div_of_eq_r_unif {r K : ℝ} (hr : 2 ≤ r) (hK : 0 < K)
    (hmid : ∀ x y : X,
      ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ r + ‖(2 * K)⁻¹ • (x - y)‖ ^ r ≤ (‖x‖ ^ r + ‖y‖ ^ r) / 2) :
    IsRUniformConvexWith X r (4 / (2 * K) ^ r) :=
  ((hasMidpointRUniformConvexity_iff_norm_div_two_mul (X := X)).mpr ⟨hr, hK, hmid⟩)
    |>.isRUniformConvexWith

/-- Proposition 2.1 (sharp `r = 2` upgrade): if the two-point midpoint inequality holds for `r = 2`
with `0 < K`, then `X` is $2$-uniformly convex with constant `8 / (2 * K) ^ 2`. -/
theorem isRUniformConvexWith_eight_div_two_of_eq_r_unif {K : ℝ} (hK : 0 < K)
    (hmid : ∀ x y : X,
      ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ (2 : ℝ) + ‖(2 * K)⁻¹ • (x - y)‖ ^ (2 : ℝ) ≤
        (‖x‖ ^ (2 : ℝ) + ‖y‖ ^ (2 : ℝ)) / 2) :
    IsRUniformConvexWith X 2 (8 / (2 * K) ^ 2) :=
  ((hasMidpointRUniformConvexity_iff_norm_div_two_mul (X := X)).mpr ⟨le_rfl, hK, hmid⟩)
    |>.isRUniformConvexWith_two

/-- Clarkson's midpoint inequality (`K = 1`) on `MeasureTheory.Lp ℝ p μ` for `2 ≤ p < ∞`. -/
theorem Lp_eq_r_unif_clarkson {α : Type*} {m : MeasurableSpace α} {μ : MeasureTheory.Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞) (f g : MeasureTheory.Lp ℝ p μ) :
    ‖(2 : ℝ)⁻¹ • (f + g)‖ ^ p.toReal + ‖(2 * (1 : ℝ))⁻¹ • (f - g)‖ ^ p.toReal ≤
      (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) / 2 :=
  ((hasMidpointRUniformConvexity_iff_norm_div_two_mul).mp
    (MeasureTheory.Lp.hasMidpointRUniformConvexity (μ := μ) hp hp_top)).2.2 f g

/-- Clarkson's midpoint inequality (`K = 1`) on `lp (fun _ : ι ↦ ℝ) p` for `2 ≤ p < ∞`. -/
theorem lp_eq_r_unif_clarkson {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hp_top : p ≠ ∞)
    (f g : lp (fun _ : ι ↦ ℝ) p) :
    ‖(2 : ℝ)⁻¹ • (f + g)‖ ^ p.toReal + ‖(2 * (1 : ℝ))⁻¹ • (f - g)‖ ^ p.toReal ≤
      (‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal) / 2 :=
  ((hasMidpointRUniformConvexity_iff_norm_div_two_mul).mp
    (lp.hasMidpointRUniformConvexity (ι := ι) hp hp_top)).2.2 f g

/-- Ball--Carlen--Lieb $2$-uniform midpoint inequality (`K = 1 / √(p - 1)`) on
`MeasureTheory.Lp ℝ p μ` for `1 < p ≤ 2`. -/
theorem Lp_eq_r_unif_ballCarlenLieb {α : Type*} {m : MeasurableSpace α}
    {μ : MeasureTheory.Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp2 : p ≤ 2)
    (f g : MeasureTheory.Lp ℝ p μ) :
    ‖(2 : ℝ)⁻¹ • (f + g)‖ ^ (2 : ℝ) +
        ‖(2 * (1 / √(p.toReal - 1)))⁻¹ • (f - g)‖ ^ (2 : ℝ) ≤
      (‖f‖ ^ (2 : ℝ) + ‖g‖ ^ (2 : ℝ)) / 2 := by
  rw [one_div]
  exact ((hasMidpointRUniformConvexity_iff_norm_div_two_mul).mp
    (MeasureTheory.Lp.hasMidpointRUniformConvexity_two_ballCarlenLieb (μ := μ) hp1 hp2)).2.2 f g

/-- Ball--Carlen--Lieb $2$-uniform midpoint inequality (`K = 1 / √(p - 1)`) on
`lp (fun _ : ι ↦ ℝ) p` for `1 < p ≤ 2`. -/
theorem lp_eq_r_unif_ballCarlenLieb {ι : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p ≤ 2) (f g : lp (fun _ : ι ↦ ℝ) p) :
    ‖(2 : ℝ)⁻¹ • (f + g)‖ ^ (2 : ℝ) +
        ‖(2 * (1 / √(p.toReal - 1)))⁻¹ • (f - g)‖ ^ (2 : ℝ) ≤
      (‖f‖ ^ (2 : ℝ) + ‖g‖ ^ (2 : ℝ)) / 2 := by
  rw [one_div]
  exact ((hasMidpointRUniformConvexity_iff_norm_div_two_mul).mp
    (lp.hasMidpointRUniformConvexity_two_ballCarlenLieb (ι := ι) hp1 hp2)).2.2 f g

end Preliminaries

section MetricProjectionPaper

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Proposition 2.2: for any nonempty closed convex subset `C` of a complete $r$-uniformly convex
Banach space `X`: (1) the set of best approximations in `C` to any `x : X` is `{metricProj C x}`,
(2) `‖x - metricProj C x‖ ^ r + c / 2 * ‖metricProj C x - y‖ ^ r ≤ ‖x - y‖ ^ r` for all `y ∈ C`,
and (3) `‖metricProj C x - metricProj C y‖ ^ r ≤ (1 / c) * (‖x - metricProj C y‖ ^ r +
‖y - metricProj C x‖ ^ r - ‖x - metricProj C x‖ ^ r - ‖y - metricProj C y‖ ^ r)` for all `x, y`. -/
theorem metricProj_singleton_and_rpow_bounds {r c : ℝ} (hX : IsRUniformConvexWith X r c)
    {C : Set X} (hC : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    (∀ x : X, {p ∈ C | ∀ y ∈ C, ‖x - p‖ ≤ ‖x - y‖} = {metricProj C x}) ∧
      (∀ x : X, ∀ y ∈ C,
        ‖x - metricProj C x‖ ^ r + c / 2 * ‖metricProj C x - y‖ ^ r ≤ ‖x - y‖ ^ r) ∧
      (∀ x y : X,
        ‖metricProj C x - metricProj C y‖ ^ r ≤
          1 / c * (‖x - metricProj C y‖ ^ r + ‖y - metricProj C x‖ ^ r -
            ‖x - metricProj C x‖ ^ r - ‖y - metricProj C y‖ ^ r)) := by
  refine ⟨fun x ↦ ?_, fun x y hy ↦ norm_sub_metricProj_rpow_add_le hX hC hclosed hconv x hy,
    fun x y ↦ ?_⟩
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact (metricProj_eq_iff hX hC hclosed hconv).symm.trans eq_comm
  · rw [one_div]
    exact norm_metricProj_sub_metricProj_rpow_le hX hC hclosed hconv x y

/-- Remark 2.3 (Hilbert metric projections): on a real Hilbert space `H`, the metric projection
`metricProj C` onto any nonempty closed convex subset `C ⊆ H` is $1/2$-firmly nonexpansive
(`r = 2`, `c = 2`) and hence nonexpansive (`LipschitzWith 1`). -/
theorem lipschitzWith_one_metricProj_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H}
    (hC : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C) :
    IsAlphaFirmlyNonexpansive 2 2 (1 / 2) (metricProj C) ∧ LipschitzWith 1 (metricProj C) := by
  have hH : IsRUniformConvexWith H 2 2 := InnerProductSpace.isRUniformConvexWith_two_two
  have hbounds := (metricProj_singleton_and_rpow_bounds hH hC hclosed hconv).2.1
  have hfirm : IsAlphaFirmlyNonexpansive 2 2 (1 / 2) (metricProj C) := by
    rw [isAlphaFirmlyNonexpansive_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun x y ↦ ?_⟩
    have hx := hbounds x (metricProj C y) (metricProj_mem hH hC hclosed hconv y)
    have hy := hbounds y (metricProj C x) (metricProj_mem hH hC hclosed hconv x)
    simp only [Real.rpow_two] at hx hy ⊢
    let px : H := metricProj C x
    let py : H := metricProj C y
    let rx : H := x - px
    let ry : H := y - py
    let d : H := px - py
    have hx' : ‖rx‖ ^ 2 + ‖d‖ ^ 2 ≤ ‖rx + d‖ ^ 2 := by
      have h1 : x - py = rx + d := by dsimp [rx, d]; abel
      dsimp [rx, d]
      linarith [show ‖x - py‖ ^ 2 = ‖rx + d‖ ^ 2 by rw [h1]]
    have hy' : ‖ry‖ ^ 2 + ‖d‖ ^ 2 ≤ ‖ry - d‖ ^ 2 := by
      have h1 : y - px = ry - d := by dsimp [ry, d]; abel
      have h2 : ‖py - px‖ = ‖d‖ := norm_sub_rev py px
      dsimp [ry, d]
      linarith [show ‖y - px‖ ^ 2 = ‖ry - d‖ ^ 2 by rw [h1],
        show ‖py - px‖ ^ 2 = ‖d‖ ^ 2 by rw [h2]]
    have hexp1 : ‖rx + d‖ ^ 2 = ‖rx‖ ^ 2 + 2 * @inner ℝ H _ rx d + ‖d‖ ^ 2 :=
      norm_add_sq_real rx d
    have hexp2 : ‖ry - d‖ ^ 2 = ‖ry‖ ^ 2 - 2 * @inner ℝ H _ ry d + ‖d‖ ^ 2 :=
      norm_sub_sq_real ry d
    have hxy_id : ‖x - y‖ ^ 2 - ‖rx - ry‖ ^ 2 = 2 * @inner ℝ H _ (rx - ry) d + ‖d‖ ^ 2 := by
      have hsplit : x - y = (rx - ry) + d := by dsimp [rx, ry, d]; abel
      rw [hsplit, norm_add_sq_real]
      ring
    have hinner_sub : @inner ℝ H _ (rx - ry) d = @inner ℝ H _ rx d - @inner ℝ H _ ry d :=
      inner_sub_left rx ry d
    change ‖d‖ ^ 2 ≤ ‖x - y‖ ^ 2 - (2 : ℝ) / 2 * ((1 - 1 / 2) / (1 / 2)) * ‖rx - ry‖ ^ 2
    rw [show (2 : ℝ) / 2 * ((1 - 1 / 2) / (1 / 2)) = 1 by norm_num, one_mul]
    linarith
  exact ⟨hfirm, hfirm.lipschitzWith_one zero_lt_two (by norm_num)⟩

end MetricProjectionPaper

/-! ### Section 3.1: Bruck firmly nonexpansive operators and $\alpha$-firmly nonexpansive maps -/

section BruckRelations

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Remark 3.1: on any real seminormed space, Bruck's firm nonexpansiveness
(`bruckPhi 1 T x y ≤ bruckPhi w T x y` for all `w ∈ [0, 1)`) is equivalent to `w ↦ bruckPhi w T x y`
being antitone (nonincreasing) on `[0, 1]` for all `x, y : X`. -/
theorem isBruckFirmlyNonexpansive_iff_antitoneOn_bruckPhi {T : X → X} :
    IsBruckFirmlyNonexpansive T ↔
      ∀ x y : X, AntitoneOn (fun w ↦ bruckPhi w T x y) (Set.Icc 0 1) := by
  rw [isBruckFirmlyNonexpansive_iff]
  constructor
  · intro hT x y s hs t ht hst
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · obtain rfl : t = 1 := le_antisymm ht.2 hst
      exact le_rfl
    · have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt
      let θ : ℝ := (t - s) / (1 - s)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hst) h1s_pos.le
      have h1θ_eq : 1 - θ = (1 - t) / (1 - s) := by
        dsimp [θ]; field_simp [h1s_pos.ne']; ring
      have h1θ0 : 0 ≤ 1 - θ := by
        rw [h1θ_eq]; exact div_nonneg (sub_nonneg.mpr ht.2) h1s_pos.le
      let a : X := x - y
      let b : X := T x - T y
      have hcomb : (1 - t) • a + t • b = (1 - θ) • ((1 - s) • a + s • b) + θ • b := by
        rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
        have hc1 : (1 - θ) * (1 - s) = 1 - t := by
          rw [h1θ_eq]; field_simp [h1s_pos.ne']
        have hc2 : (1 - θ) * s + θ = t := by
          rw [h1θ_eq]; dsimp [θ]; field_simp [h1s_pos.ne']; ring
        rw [hc1, hc2]
      calc bruckPhi t T x y
          = ‖(1 - t) • a + t • b‖ := bruckPhi_eq_norm_smul_add t T x y
        _ = ‖(1 - θ) • ((1 - s) • a + s • b) + θ • b‖ := by rw [hcomb]
        _ ≤ ‖(1 - θ) • ((1 - s) • a + s • b)‖ + ‖θ • b‖ := norm_add_le _ _
        _ = (1 - θ) * bruckPhi s T x y + θ * bruckPhi 1 T x y := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1θ0, Real.norm_of_nonneg hθ0,
              ← bruckPhi_eq_norm_smul_add s T x y, bruckPhi_one]
        _ ≤ (1 - θ) * bruckPhi s T x y + θ * bruckPhi s T x y :=
            add_le_add_right (mul_le_mul_of_nonneg_left (hT s ⟨hs.1, hs_lt⟩ x y) hθ0) _
        _ = bruckPhi s T x y := by ring
  · intro hanti w hw x y
    exact hanti x y ⟨hw.1, hw.2.le⟩ ⟨zero_le_one, le_rfl⟩ hw.2.le

private lemma norm_rpow_le_of_isWFirmlyNonexpansive {r c w : ℝ} {T : X → X}
    (hX : IsRUniformConvexWith X r c) (hT : IsWFirmlyNonexpansive w T) (x y : X) :
    ‖T x - T y‖ ^ r ≤ ‖x - y‖ ^ r - c / 2 * w * ‖(x - T x) - (y - T y)‖ ^ r := by
  rw [isRUniformConvexWith_iff] at hX
  rw [isWFirmlyNonexpansive_iff] at hT
  obtain ⟨hr, _, huc⟩ := hX
  obtain ⟨hw, hphi⟩ := hT
  have hr0 : 0 < r := by linarith
  have h1w : 0 < 1 - w := sub_pos.mpr hw.2
  have hpow : ‖T x - T y‖ ^ r ≤ (bruckPhi w T x y) ^ r := by
    have hle := hphi x y
    rw [bruckPhi_one] at hle
    exact Real.rpow_le_rpow (norm_nonneg _) hle hr0.le
  have huc_xy := huc w ⟨hw.1, hw.2.le⟩ (x - y) (T x - T y)
  rw [← bruckPhi_eq_norm_smul_add w T x y,
    show (x - y) - (T x - T y) = (x - T x) - (y - T y) by abel] at huc_xy
  have hcomb := hpow.trans huc_xy
  have hmul : (1 - w) * ‖T x - T y‖ ^ r ≤
      (1 - w) * (‖x - y‖ ^ r - c / 2 * w * ‖(x - T x) - (y - T y)‖ ^ r) := by
    linarith
  exact le_of_mul_le_mul_left hmul h1w

/-- Proposition 3.2 (first part): in an $r$-uniformly convex space, every $w$-firmly nonexpansive
operator (`w ∈ [0, 1)`) is $\alpha$-firmly nonexpansive for every `α ∈ [1 / (1 + w), 1)`. -/
theorem IsWFirmlyNonexpansive.isAlphaFirmlyNonexpansive {r c w α : ℝ} {T : X → X}
    (hX : IsRUniformConvexWith X r c) (hT : IsWFirmlyNonexpansive w T)
    (hα : α ∈ Set.Ico (1 / (1 + w)) 1) :
    IsAlphaFirmlyNonexpansive r c α T := by
  have hw := (isWFirmlyNonexpansive_iff.mp hT).1
  have hc_pos : 0 < c := (isRUniformConvexWith_iff.mp hX).2.1
  have h1pw : 0 < 1 + w := by linarith [hw.1]
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos zero_lt_one h1pw) hα.1
  have hdiv_le : (1 - α) / α ≤ w := by
    rw [div_le_iff₀ hα_pos]
    have hmul : 1 ≤ α * (1 + w) := (div_le_iff₀ h1pw).mp hα.1
    linarith
  rw [isAlphaFirmlyNonexpansive_iff]
  refine ⟨⟨hα_pos, hα.2⟩, fun x y ↦ ?_⟩
  have hbase := norm_rpow_le_of_isWFirmlyNonexpansive hX hT x y
  have hpen : c / 2 * ((1 - α) / α) * ‖(x - T x) - (y - T y)‖ ^ r ≤
      c / 2 * w * ‖(x - T x) - (y - T y)‖ ^ r :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
      (Real.rpow_nonneg (norm_nonneg _) r)
  linarith

/-- Proposition 3.2 (second part): in an $r$-uniformly convex space, every Bruck firmly
nonexpansive operator is $\alpha$-firmly nonexpansive for every `α ∈ [1 / 2, 1)`. -/
theorem IsBruckFirmlyNonexpansive.isAlphaFirmlyNonexpansive {r c α : ℝ} {T : X → X}
    (hX : IsRUniformConvexWith X r c) (hT : IsBruckFirmlyNonexpansive T)
    (hα : α ∈ Set.Ico (1 / 2) 1) :
    IsAlphaFirmlyNonexpansive r c α T := by
  have hc_pos : 0 < c := (isRUniformConvexWith_iff.mp hX).2.1
  have hhalf : IsAlphaFirmlyNonexpansive r c (1 / 2) T := by
    rw [isAlphaFirmlyNonexpansive_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun x y ↦ ?_⟩
    have hlim : Tendsto
        (fun w : ℝ ↦ ‖x - y‖ ^ r - c / 2 * w * ‖(x - T x) - (y - T y)‖ ^ r)
        (𝓝[<] (1 : ℝ))
        (𝓝 (‖x - y‖ ^ r - c / 2 * 1 * ‖(x - T x) - (y - T y)‖ ^ r)) := by
      have hcont : Continuous
          (fun w : ℝ ↦ ‖x - y‖ ^ r - c / 2 * w * ‖(x - T x) - (y - T y)‖ ^ r) := by
        fun_prop
      exact (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ w in 𝓝[<] (1 : ℝ),
        ‖T x - T y‖ ^ r ≤ ‖x - y‖ ^ r - c / 2 * w * ‖(x - T x) - (y - T y)‖ ^ r := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with w hw
      have hw_fne : IsWFirmlyNonexpansive w T :=
        isWFirmlyNonexpansive_iff.mpr ⟨⟨hw.1.le, hw.2⟩, (isBruckFirmlyNonexpansive_iff.mp hT) w
          ⟨hw.1.le, hw.2⟩⟩
      exact norm_rpow_le_of_isWFirmlyNonexpansive hX hw_fne x y
    have h1 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
    rw [show ((1 : ℝ) - 1 / 2) / (1 / 2) = 1 by norm_num]
    exact h1
  exact hhalf.mono_alpha hc_pos.le hα.1 hα.2

end BruckRelations

/-! ### Section 3.2: Convex combinations and compositions of $\alpha$-firmly nonexpansive maps -/

section AlphaFirmlyCalculus

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

private lemma norm_sum_smul_rpow_le {ι : Type*} {s : Finset ι} {w : ι → ℝ} {r : ℝ}
    (hr : 1 ≤ r) (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (v : ι → X) :
    ‖∑ i ∈ s, w i • v i‖ ^ r ≤ ∑ i ∈ s, w i * ‖v i‖ ^ r := by
  have hconv := (TauCeti.convexOn_norm_rpow (E := X) hr).map_sum_le hw0 hw1
    (fun i _ ↦ Set.mem_univ (v i))
  simpa only [smul_eq_mul] using hconv

/-- Proposition 3.3 i): finite convex combinations of $\alpha_i$-firmly nonexpansive operators in
an $r$-uniformly convex space are $\alpha_{\max}$-firmly nonexpansive, where
`α_max = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α`. -/
theorem isAlphaFirmlyNonexpansive_operatorConvComb {n : ℕ} (hn : 0 < n) {r c : ℝ}
    (hX : IsRUniformConvexWith X r c) {α w : Fin n → ℝ} {T : Fin n → X → X}
    (hT : ∀ i, IsAlphaFirmlyNonexpansive r c (α i) (T i))
    (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) (hw_sum : ∑ i, w i = 1) :
    IsAlphaFirmlyNonexpansive r c
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α)
      (operatorConvComb Finset.univ w T) := by
  obtain ⟨hr, hc_pos, _⟩ := isRUniformConvexWith_iff.mp hX
  have hr1 : 1 ≤ r := by linarith
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let α_max : ℝ := Finset.univ.sup' hne α
  have hα_max_lt : α_max < 1 :=
    (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (isAlphaFirmlyNonexpansive_iff.mp (hT i)).1.2
  have hα_max_pos : 0 < α_max :=
    lt_of_lt_of_le (isAlphaFirmlyNonexpansive_iff.mp (hT ⟨0, hn⟩)).1.1
      (Finset.le_sup' α (Finset.mem_univ ⟨0, hn⟩))
  have hT_max : ∀ i, IsAlphaFirmlyNonexpansive r c α_max (T i) := fun i ↦
    (hT i).mono_alpha hc_pos.le (Finset.le_sup' α (Finset.mem_univ i)) hα_max_lt
  rw [isAlphaFirmlyNonexpansive_iff]
  refine ⟨⟨hα_max_pos, hα_max_lt⟩, fun x y ↦ ?_⟩
  let S := operatorConvComb Finset.univ w T
  have hS_diff : ‖S x - S y‖ ^ r ≤ ∑ i, w i * ‖T i x - T i y‖ ^ r := by
    rw [operatorConvComb_sub_operatorConvComb]
    exact norm_sum_smul_rpow_le hr1 (fun i _ ↦ (hw i).1) hw_sum (fun i ↦ T i x - T i y)
  have hS_res : ‖(x - S x) - (y - S y)‖ ^ r ≤ ∑ i, w i * ‖(x - T i x) - (y - T i y)‖ ^ r := by
    rw [sub_operatorConvComb_sub_of_sum_eq_one hw_sum T x y]
    exact norm_sum_smul_rpow_le hr1 (fun i _ ↦ (hw i).1) hw_sum
      (fun i ↦ (x - T i x) - (y - T i y))
  have hsum_bound :
      ∑ i, w i * ‖T i x - T i y‖ ^ r ≤
        ‖x - y‖ ^ r - c / 2 * ((1 - α_max) / α_max) *
          ∑ i, w i * ‖(x - T i x) - (y - T i y)‖ ^ r := by
    calc ∑ i, w i * ‖T i x - T i y‖ ^ r
        ≤ ∑ i, w i * (‖x - y‖ ^ r -
            c / 2 * ((1 - α_max) / α_max) * ‖(x - T i x) - (y - T i y)‖ ^ r) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((isAlphaFirmlyNonexpansive_iff.mp (hT_max i)).2 x y) (hw i).1
      _ = (∑ i, w i) * ‖x - y‖ ^ r -
            c / 2 * ((1 - α_max) / α_max) * ∑ i, w i * ‖(x - T i x) - (y - T i y)‖ ^ r := by
          have hring : ∀ i : Fin n,
              w i * (‖x - y‖ ^ r -
                c / 2 * ((1 - α_max) / α_max) * ‖(x - T i x) - (y - T i y)‖ ^ r) =
              w i * ‖x - y‖ ^ r -
                c / 2 * ((1 - α_max) / α_max) * (w i * ‖(x - T i x) - (y - T i y)‖ ^ r) :=
            fun _ ↦ by ring
          simp_rw [hring]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = ‖x - y‖ ^ r -
            c / 2 * ((1 - α_max) / α_max) * ∑ i, w i * ‖(x - T i x) - (y - T i y)‖ ^ r := by
          rw [hw_sum, one_mul]
  have hcoeff_nn : 0 ≤ c / 2 * ((1 - α_max) / α_max) :=
    mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hα_max_lt.le) hα_max_pos.le)
  have hpen := mul_le_mul_of_nonneg_left hS_res hcoeff_nn
  linarith

private lemma norm_operatorFinComp_sub_rpow_le_telescoping {Y : Type*} [SeminormedAddCommGroup Y]
    {m : ℕ} {r c β : ℝ} {U : Fin m → Y → Y}
    (hU : ∀ i, IsAlphaFirmlyNonexpansive r c β (U i)) (x y : Y) :
    ‖operatorFinComp U x - operatorFinComp U y‖ ^ r ≤
      ‖x - y‖ ^ r - c / 2 * ((1 - β) / β) *
        ∑ k : Fin m,
          ‖(operatorFinComp (U ∘ Fin.castLE k.isLt.le) x -
              U k (operatorFinComp (U ∘ Fin.castLE k.isLt.le) x)) -
            (operatorFinComp (U ∘ Fin.castLE k.isLt.le) y -
              U k (operatorFinComp (U ∘ Fin.castLE k.isLt.le) y))‖ ^ r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [operatorFinComp_succ_last, Function.comp_apply, Function.comp_apply, Fin.sum_univ_castSucc]
    have hlast := (isAlphaFirmlyNonexpansive_iff.mp (hU (Fin.last m))).2
      (operatorFinComp (Fin.init U) x) (operatorFinComp (Fin.init U) y)
    have hih := ih (U := Fin.init U) (fun i ↦ hU i.castSucc)
    have hcast_eq :
        (∑ i : Fin m,
          ‖(operatorFinComp (U ∘ Fin.castLE i.castSucc.isLt.le) x -
              U i.castSucc (operatorFinComp (U ∘ Fin.castLE i.castSucc.isLt.le) x)) -
            (operatorFinComp (U ∘ Fin.castLE i.castSucc.isLt.le) y -
              U i.castSucc (operatorFinComp (U ∘ Fin.castLE i.castSucc.isLt.le) y))‖ ^ r) =
        ∑ i : Fin m,
          ‖(operatorFinComp (Fin.init U ∘ Fin.castLE i.isLt.le) x -
              Fin.init U i (operatorFinComp (Fin.init U ∘ Fin.castLE i.isLt.le) x)) -
            (operatorFinComp (Fin.init U ∘ Fin.castLE i.isLt.le) y -
              Fin.init U i (operatorFinComp (Fin.init U ∘ Fin.castLE i.isLt.le) y))‖ ^ r :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have hlast_eq :
        operatorFinComp (U ∘ Fin.castLE (Fin.last m).isLt.le) = operatorFinComp (Fin.init U) := rfl
    rw [hcast_eq, hlast_eq, mul_add]
    linarith

private lemma norm_sum_univ_rpow_le_card_rpow_sub_one {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 1 ≤ r)
    (d : Fin n → X) :
    ‖∑ k : Fin n, d k‖ ^ r ≤ (n : ℝ) ^ (r - 1) * ∑ k : Fin n, ‖d k‖ ^ r := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw_sum : ∑ _k : Fin n, (n : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, mul_inv_cancel₀ hn_pos.ne']
  have hjensen := norm_sum_smul_rpow_le hr (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) hw_sum d
  have hrewrite : ∑ k : Fin n, d k = (n : ℝ) • ∑ k : Fin n, (n : ℝ)⁻¹ • d k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_inv_smul₀ hn_pos.ne' (d k)).symm
  rw [hrewrite, norm_smul, Real.norm_of_nonneg hn_pos.le,
    Real.mul_rpow hn_pos.le (norm_nonneg _)]
  calc (n : ℝ) ^ r * ‖∑ k : Fin n, (n : ℝ)⁻¹ • d k‖ ^ r
      ≤ (n : ℝ) ^ r * ∑ k : Fin n, (n : ℝ)⁻¹ * ‖d k‖ ^ r :=
        mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hn_pos.le r)
    _ = ((n : ℝ) ^ r * (n : ℝ)⁻¹) * ∑ k : Fin n, ‖d k‖ ^ r := by
        rw [← Finset.mul_sum]; ring
    _ = (n : ℝ) ^ (r - 1) * ∑ k : Fin n, ‖d k‖ ^ r := by
        have hpow : (n : ℝ) ^ r * (n : ℝ)⁻¹ = (n : ℝ) ^ (r - 1) := by
          rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
          ring_nf
        rw [hpow]

/-- Proposition 3.3 ii): ordered finite compositions of $\alpha_i$-firmly nonexpansive operators in
an $r$-uniformly convex space are $\alpha_{\mathrm{comp}}$-firmly nonexpansive with
`α_comp = (1 + (1 - α_max) / ((n : ℝ) ^ (r - 1) * α_max))⁻¹`. -/
theorem isAlphaFirmlyNonexpansive_operatorFinComp {n : ℕ} (hn : 0 < n) {r c : ℝ}
    (hX : IsRUniformConvexWith X r c) {α : Fin n → ℝ} {T : Fin n → X → X}
    (hT : ∀ i, IsAlphaFirmlyNonexpansive r c (α i) (T i)) :
    IsAlphaFirmlyNonexpansive r c
      ((1 + (1 - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α) /
        ((n : ℝ) ^ (r - 1) * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ α))⁻¹)
      (operatorFinComp T) := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let α_max : ℝ := Finset.univ.sup' hne α
  obtain ⟨hr, hc_pos, _⟩ := isRUniformConvexWith_iff.mp hX
  have hr1 : 1 ≤ r := by linarith
  have hα_max_lt : α_max < 1 :=
    (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (isAlphaFirmlyNonexpansive_iff.mp (hT i)).1.2
  have hα_max_pos : 0 < α_max :=
    lt_of_lt_of_le (isAlphaFirmlyNonexpansive_iff.mp (hT ⟨0, hn⟩)).1.1
      (Finset.le_sup' α (Finset.mem_univ ⟨0, hn⟩))
  have hT_max : ∀ i, IsAlphaFirmlyNonexpansive r c α_max (T i) := fun i ↦
    (hT i).mono_alpha hc_pos.le (Finset.le_sup' α (Finset.mem_univ i)) hα_max_lt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnr_pos : 0 < (n : ℝ) ^ (r - 1) := Real.rpow_pos_of_pos hn_pos (r - 1)
  let q : ℝ := (1 - α_max) / ((n : ℝ) ^ (r - 1) * α_max)
  have hq_pos : 0 < q := div_pos (sub_pos.mpr hα_max_lt) (mul_pos hnr_pos hα_max_pos)
  have h1q_pos : 0 < 1 + q := by linarith
  have hα_comp_pos : 0 < (1 + q)⁻¹ := inv_pos.mpr h1q_pos
  have hα_comp_lt : (1 + q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hratio : (1 - (1 + q)⁻¹) / (1 + q)⁻¹ = q := by
    field_simp [h1q_pos.ne', hα_comp_pos.ne']
    ring
  rw [isAlphaFirmlyNonexpansive_iff]
  refine ⟨⟨hα_comp_pos, hα_comp_lt⟩, fun x y ↦ ?_⟩
  have htele := norm_operatorFinComp_sub_rpow_le_telescoping hT_max x y
  let d : Fin n → X := fun k ↦
    (operatorFinComp (T ∘ Fin.castLE k.isLt.le) x -
        T k (operatorFinComp (T ∘ Fin.castLE k.isLt.le) x)) -
      (operatorFinComp (T ∘ Fin.castLE k.isLt.le) y -
        T k (operatorFinComp (T ∘ Fin.castLE k.isLt.le) y))
  have hres_norm : ‖(x - operatorFinComp T x) - (y - operatorFinComp T y)‖ ^ r ≤
      (n : ℝ) ^ (r - 1) * ∑ k : Fin n, ‖d k‖ ^ r := by
    rw [sub_operatorFinComp_sub_apply T x y]
    exact norm_sum_univ_rpow_le_card_rpow_sub_one hn hr1 d
  have hdiv_res : ((n : ℝ) ^ (r - 1))⁻¹ *
      ‖(x - operatorFinComp T x) - (y - operatorFinComp T y)‖ ^ r ≤ ∑ k : Fin n, ‖d k‖ ^ r := by
    have hmul := mul_le_mul_of_nonneg_left hres_norm (inv_nonneg.mpr hnr_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hnr_pos.ne', one_mul] at hmul
  have hcoeff_nn : 0 ≤ c / 2 * ((1 - α_max) / α_max) :=
    mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hα_max_lt.le) hα_max_pos.le)
  have hpen := mul_le_mul_of_nonneg_left hdiv_res hcoeff_nn
  have hq_eq : c / 2 * q * ‖(x - operatorFinComp T x) - (y - operatorFinComp T y)‖ ^ r =
      c / 2 * ((1 - α_max) / α_max) *
        (((n : ℝ) ^ (r - 1))⁻¹ * ‖(x - operatorFinComp T x) - (y - operatorFinComp T y)‖ ^ r) := by
    dsimp [q]; field_simp [hnr_pos.ne', hα_max_pos.ne']
  rw [hratio, hq_eq]
  linarith

end AlphaFirmlyCalculus

end Papers.arxiv_2104_05304
