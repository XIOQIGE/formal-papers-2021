module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Lekang, Andrew Lamperski,
   "Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic
   Adaptive Control", arXiv:2109.12198, https://arxiv.org/abs/2109.12198. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2109_12198.ConcaveProfile

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Metric-Space Structure, Semicontinuity, and Wasserstein Finiteness

This module proves the convex projection argmin characterization (`absIntroNotation.tex:42`),
the first claim of Theorem 1 (`thm:genContraction` Part 1: `paperMetric` is a metric over
`𝒳`, proved in `appendixGen.tex:10–33`), lower semicontinuity and Borel measurability of
`ENNReal.ofReal ∘ paperMetric`, lower comparison bounds, and finiteness of the induced
`1`-Wasserstein distance `W_ρ(P₀, Q₀)` under finite `V`-integrability.

## Main declarations

* `Papers.arxiv_2109_12198.norm_sub_metricProj_sq_add_le`,
  `Papers.arxiv_2109_12198.norm_sub_metricProj_le`,
  `Papers.arxiv_2109_12198.eq_metricProj_of_norm_sub_le`:
  variational argmin characterization
  $\Pi_{\mathcal{X}}(y) = \arg\min_{x \in \mathcal{X}} \|y - x\|$.
* `Papers.arxiv_2109_12198.paperMetric_nonneg`,
  `Papers.arxiv_2109_12198.paperMetric_comm`,
  `Papers.arxiv_2109_12198.paperMetric_eq_zero_iff`,
  `Papers.arxiv_2109_12198.paperMetric_triangle`,
  `Papers.arxiv_2109_12198.paperMetricSpace`:
  proof that `paperMetric` defines a metric on `𝒳` (`thm:genContraction` Part 1).
* `Papers.arxiv_2109_12198.lowerSemicontinuous_ofReal_paperMetric`,
  `Papers.arxiv_2109_12198.measurable_ofReal_paperMetric`,
  `Papers.arxiv_2109_12198.two_mul_phi_le_paperMetric`,
  `Papers.arxiv_2109_12198.paperMetric_le_linear`,
  `Papers.arxiv_2109_12198.metricWassersteinOneEDist_paperMetric_lt_top`:
  semicontinuity, separation and linear upper bounds, and finiteness of `W_ρ(P₀, Q₀)`.

## Source correspondence

* `absIntroNotation.tex`, line 42 (`\Pi_{\mathcal{X}}(y)`).
* `general.tex`, Section 3.D, Theorem `\label{thm:genContraction}` (`general.tex:90–96, 127–129`).
* `appendixGen.tex`, subsection *"Showing That $\rho$ is a Metric"* (`appendixGen.tex:10–33`).

## Formalization Notes

None (this module covers only Part 1 of `thm:genContraction` and true metric/integrability bounds).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_12198

open Filter MeasureTheory Optimization Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Variational argmin property of `Optimization.metricProj` -/

section MetricProjArgmin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pythagorean-obtuse inequality for the Hilbert convex projection `Optimization.metricProj`:
for nonempty closed convex `𝒳` and any `x ∈ 𝒳`,
`‖y - metricProj 𝒳 y‖ ^ 2 + ‖metricProj 𝒳 y - x‖ ^ 2 ≤ ‖y - x‖ ^ 2`. -/
theorem norm_sub_metricProj_sq_add_le {𝒳 : Set H} (hne : 𝒳.Nonempty) (hclosed : IsClosed 𝒳)
    (hconv : Convex ℝ 𝒳) (y : H) {x : H} (hx : x ∈ 𝒳) :
    ‖y - metricProj 𝒳 y‖ ^ 2 + ‖metricProj 𝒳 y - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
  set p := metricProj 𝒳 y
  have hvi : ⟪y - p, x - p⟫_ℝ ≤ 0 := inner_sub_metricProj_le_zero hne hclosed hconv y hx
  have hinner : 0 ≤ ⟪y - p, p - x⟫_ℝ := by
    rw [show p - x = -(x - p) by abel, inner_neg_right, neg_nonneg]
    exact hvi
  have hsq : ‖y - x‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * ⟪y - p, p - x⟫_ℝ + ‖p - x‖ ^ 2 := by
    rw [show y - x = (y - p) + (p - x) by abel, norm_add_sq_real]
  linarith

/-- Distance minimization characterization (`absIntroNotation.tex:42`):
`‖y - metricProj 𝒳 y‖ ≤ ‖y - x‖` for every `x ∈ 𝒳`. -/
theorem norm_sub_metricProj_le {𝒳 : Set H} (hne : 𝒳.Nonempty) (hclosed : IsClosed 𝒳)
    (hconv : Convex ℝ 𝒳) (y : H) {x : H} (hx : x ∈ 𝒳) :
    ‖y - metricProj 𝒳 y‖ ≤ ‖y - x‖ := by
  have hsq := norm_sub_metricProj_sq_add_le hne hclosed hconv y hx
  have hle : ‖y - metricProj 𝒳 y‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by linarith [sq_nonneg ‖metricProj 𝒳 y - x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- Uniqueness of the argmin (`absIntroNotation.tex:42`): any `x ∈ 𝒳` achieving
`‖y - x‖ ≤ ‖y - metricProj 𝒳 y‖` equals `metricProj 𝒳 y`. -/
theorem eq_metricProj_of_norm_sub_le {𝒳 : Set H} (hne : 𝒳.Nonempty) (hclosed : IsClosed 𝒳)
    (hconv : Convex ℝ 𝒳) (y : H) {x : H} (hx : x ∈ 𝒳)
    (hle : ‖y - x‖ ≤ ‖y - metricProj 𝒳 y‖) :
    x = metricProj 𝒳 y := by
  have hsq := norm_sub_metricProj_sq_add_le hne hclosed hconv y hx
  have hsq2 : ‖y - x‖ ^ 2 ≤ ‖y - metricProj 𝒳 y‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hzero : ‖metricProj 𝒳 y - x‖ = 0 := by nlinarith [sq_nonneg ‖metricProj 𝒳 y - x‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

end MetricProjArgmin

/-! ### 2. Metric axioms, semicontinuity, and Wasserstein bounds for `paperMetric` -/

section PaperMetricProperties

variable {E : Type*} {𝒳 : Set E} {σMin α M R₁ R₂ C : ℝ} {κ : ℝ → ℝ} {V : E → ℝ} {phi : ℝ → ℝ}

private lemma metric_triangle_aux [SeminormedAddCommGroup E] (hα : 0 ≤ α) (hM : 0 ≤ M)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    {ρ : E → E → ℝ} {w : E → ℝ}
    (hρ_self : ∀ u, ρ u u = 0)
    (hρ_nonneg : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳, 0 ≤ ρ u v)
    (hρ_ne : ∀ {u v : E}, u ≠ v → ρ u v = auxF σMin α M R₁ R₂ κ ‖u - v‖ + w u + w v)
    (hw_nonneg : ∀ u ∈ 𝒳, 0 ≤ w u)
    {x y z : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hz : z ∈ 𝒳) :
    ρ x z ≤ ρ x y + ρ y z := by
  by_cases hxz : x = z
  · subst hxz; rw [hρ_self]; exact add_nonneg (hρ_nonneg x hx y hy) (hρ_nonneg y hy x hx)
  by_cases hxy : x = y
  · subst hxy; rw [hρ_self, zero_add]
  by_cases hyz : y = z
  · subst hyz; rw [hρ_self, add_zero]
  rw [hρ_ne hxz, hρ_ne hxy, hρ_ne hyz]
  have hf_mono : MonotoneOn (auxF σMin α M R₁ R₂ κ) (Set.Ici 0) :=
    auxF_mono hα hM hR₁ hR₂ hκ_nonneg hκ_int
  have hf_sub :
      auxF σMin α M R₁ R₂ κ ‖x - z‖ ≤
        auxF σMin α M R₁ R₂ κ ‖x - y‖ + auxF σMin α M R₁ R₂ κ ‖y - z‖ :=
    (hf_mono (norm_nonneg (x - z))
      (add_nonneg (norm_nonneg (x - y)) (norm_nonneg (y - z)))
      (norm_sub_le_norm_sub_add_norm_sub x y z)).trans
      (auxF_add_le hα hM hR₁ hR₂ hκ_nonneg hκ_int (norm_nonneg (x - y)) (norm_nonneg (y - z)))
  linarith [hw_nonneg y hy]

/-- Nonnegativity of `paperMetric` on `𝒳` when `V ≥ 0` on `𝒳` and `phi M ≥ 0`. -/
theorem paperMetric_nonneg [SeminormedAddCommGroup E] (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hC : 0 < C) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hV : ∀ x ∈ 𝒳, 0 ≤ V x) (hphi : 0 ≤ phi M) {x y : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) :
    0 ≤ paperMetric σMin α M R₁ R₂ C κ V phi x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [paperMetric_of_ne σMin α M R₁ R₂ C κ V phi hxy]
    have hf : 0 ≤ auxF σMin α M R₁ R₂ κ ‖x - y‖ :=
      auxF_nonneg hα hM hR₁ hR₂ hκ_nonneg hκ_int (norm_nonneg (x - y))
    have hγ : 0 ≤ auxGamma σMin α M R₁ C κ := auxGamma_nonneg hα hM hR₁ hC hκ_nonneg hκ_int
    have hm1 : 0 ≤ max (V x) (phi M) := hphi.trans (le_max_right _ _)
    have hm2 : 0 ≤ max (V y) (phi M) := hphi.trans (le_max_right _ _)
    linarith [mul_nonneg hγ (hV x hx), mul_nonneg hγ (hV y hy)]

/-- Symmetry of `paperMetric`. -/
theorem paperMetric_comm [SeminormedAddCommGroup E] (σMin α M R₁ R₂ C : ℝ) (κ : ℝ → ℝ)
    (V : E → ℝ) (phi : ℝ → ℝ) (x y : E) :
    paperMetric σMin α M R₁ R₂ C κ V phi x y = paperMetric σMin α M R₁ R₂ C κ V phi y x := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [paperMetric_of_ne σMin α M R₁ R₂ C κ V phi hxy,
      paperMetric_of_ne σMin α M R₁ R₂ C κ V phi (Ne.symm hxy), norm_sub_rev]
    ring

/-- Definiteness `paperMetric ... x y = 0 ↔ x = y` on `𝒳` in a normed additive group. -/
theorem paperMetric_eq_zero_iff [NormedAddCommGroup E] (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hC : 0 < C) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hV : ∀ x ∈ 𝒳, 0 ≤ V x) (hphi : 0 ≤ phi M) {x y : E} (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) :
    paperMetric σMin α M R₁ R₂ C κ V phi x y = 0 ↔ x = y := by
  refine ⟨fun h0 ↦ ?_, fun hxy ↦ hxy ▸ paperMetric_self σMin α M R₁ R₂ C κ V phi x⟩
  by_contra hxy
  rw [paperMetric_of_ne σMin α M R₁ R₂ C κ V phi hxy] at h0
  have hf : 0 < auxF σMin α M R₁ R₂ κ ‖x - y‖ :=
    auxF_pos hα hM hR₁ hR₂ hκ_nonneg hκ_int (norm_sub_pos_iff.mpr hxy)
  have hγ : 0 ≤ auxGamma σMin α M R₁ C κ := auxGamma_nonneg hα hM hR₁ hC hκ_nonneg hκ_int
  have hm1 : 0 ≤ max (V x) (phi M) := hphi.trans (le_max_right _ _)
  have hm2 : 0 ≤ max (V y) (phi M) := hphi.trans (le_max_right _ _)
  linarith [mul_nonneg hγ (hV x hx), mul_nonneg hγ (hV y hy)]

/-- Triangle inequality for `paperMetric` on `𝒳`. -/
theorem paperMetric_triangle [SeminormedAddCommGroup E] (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hC : 0 < C) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hV : ∀ x ∈ 𝒳, 0 ≤ V x) (hphi : 0 ≤ phi M) {x y z : E}
    (hx : x ∈ 𝒳) (hy : y ∈ 𝒳) (hz : z ∈ 𝒳) :
    paperMetric σMin α M R₁ R₂ C κ V phi x z ≤
      paperMetric σMin α M R₁ R₂ C κ V phi x y + paperMetric σMin α M R₁ R₂ C κ V phi y z := by
  have hγ : 0 ≤ auxGamma σMin α M R₁ C κ := auxGamma_nonneg hα hM hR₁ hC hκ_nonneg hκ_int
  refine metric_triangle_aux hα hM hR₁ hR₂ hκ_nonneg hκ_int
    (w := fun u ↦ auxGamma σMin α M R₁ C κ * V u + max (V u) (phi M))
    (paperMetric_self σMin α M R₁ R₂ C κ V phi)
    (fun _ hu _ hv ↦ paperMetric_nonneg hα hM hR₁ hR₂ hC hκ_nonneg hκ_int hV hphi hu hv)
    (fun hne ↦ by rw [paperMetric_of_ne σMin α M R₁ R₂ C κ V phi hne]; ring)
    (fun u hu ↦ add_nonneg (mul_nonneg hγ (hV u hu)) (hphi.trans (le_max_right _ _))) hx hy hz

/-- Metric-space structure on `𝒳` induced by `paperMetric` (Theorem `\label{thm:genContraction}`
Part 1, proved in `appendixGen.tex:10–33`). -/
@[expose, instance_reducible]
def paperMetricSpace [NormedAddCommGroup E] (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hC : 0 < C) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hV : ∀ x ∈ 𝒳, 0 ≤ V x) (hphi : 0 ≤ phi M) : MetricSpace 𝒳 where
  dist x y := paperMetric σMin α M R₁ R₂ C κ V phi x.1 y.1
  dist_self x := paperMetric_self σMin α M R₁ R₂ C κ V phi x.1
  dist_comm x y := paperMetric_comm σMin α M R₁ R₂ C κ V phi x.1 y.1
  dist_triangle x y z :=
    paperMetric_triangle hα hM hR₁ hR₂ hC hκ_nonneg hκ_int hV hphi x.2 y.2 z.2
  eq_of_dist_eq_zero {x y} h :=
    Subtype.ext ((paperMetric_eq_zero_iff hα hM hR₁ hR₂ hC hκ_nonneg hκ_int hV hphi x.2 y.2).1 h)

@[simp]
theorem paperMetricSpace_dist [NormedAddCommGroup E] (σMin α M R₁ R₂ C : ℝ) (κ : ℝ → ℝ)
    (V : E → ℝ) (phi : ℝ → ℝ) (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hC : 0 < C) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hV : ∀ x ∈ 𝒳, 0 ≤ V x) (hphi : 0 ≤ phi M) (x y : 𝒳) :
    @dist 𝒳 (paperMetricSpace (σMin := σMin) (α := α) (M := M) (R₁ := R₁) (R₂ := R₂)
      (C := C) (κ := κ) (V := V) (phi := phi) hα hM hR₁ hR₂ hC hκ_nonneg hκ_int hV hphi).toDist
      x y = paperMetric σMin α M R₁ R₂ C κ V phi x.1 y.1 := rfl

private lemma lowerSemicontinuous_ofReal_off_diag [NormedAddCommGroup E]
    {ρ : E → E → ℝ} {g : 𝒳 × 𝒳 → ℝ}
    (hρ_self : ∀ u, ρ u u = 0)
    (hg_cont : Continuous g)
    (hρ_eq : ∀ q : 𝒳 × 𝒳, q.1 ≠ q.2 → ENNReal.ofReal (ρ q.1.1 q.2.1) = ENNReal.ofReal (g q)) :
    LowerSemicontinuous (fun p : 𝒳 × 𝒳 ↦ ENNReal.ofReal (ρ p.1.1 p.2.1)) := by
  intro p
  by_cases hp : p.1 = p.2
  · intro y hy
    change y < ENNReal.ofReal (ρ p.1.1 p.2.1) at hy
    rw [hp, hρ_self, ENNReal.ofReal_zero] at hy
    exact absurd hy not_lt_zero
  · have hopen : IsOpen {q : 𝒳 × 𝒳 | q.1 ≠ q.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    have hev :
        (fun q : 𝒳 × 𝒳 ↦ ENNReal.ofReal (ρ q.1.1 q.2.1)) =ᶠ[𝓝 p]
          (fun q : 𝒳 × 𝒳 ↦ ENNReal.ofReal (g q)) := by
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact hρ_eq q hq
    exact ((ENNReal.continuous_ofReal.comp hg_cont).continuousAt.congr_of_eventuallyEq
      hev).lowerSemicontinuousAt

/-- Lower semicontinuity of `ENNReal.ofReal ∘ paperMetric` on `𝒳 × 𝒳` in the norm topology. -/
theorem lowerSemicontinuous_ofReal_paperMetric [NormedAddCommGroup E] (hα : 0 ≤ α) (hM : 0 ≤ M)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hV : ContinuousOn V 𝒳) :
    LowerSemicontinuous
      (fun p : 𝒳 × 𝒳 ↦ ENNReal.ofReal (paperMetric σMin α M R₁ R₂ C κ V phi p.1.1 p.2.1)) := by
  have hV1 : Continuous (fun q : 𝒳 × 𝒳 ↦ V q.1.1) :=
    hV.comp_continuous (continuous_subtype_val.comp continuous_fst) (fun q ↦ q.1.2)
  have hV2 : Continuous (fun q : 𝒳 × 𝒳 ↦ V q.2.1) :=
    hV.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun q ↦ q.2.2)
  have hnorm : Continuous (fun q : 𝒳 × 𝒳 ↦ ‖q.1.1 - q.2.1‖) :=
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm
  have hf_cont : Continuous (fun q : 𝒳 × 𝒳 ↦ auxF σMin α M R₁ R₂ κ ‖q.1.1 - q.2.1‖) :=
    (continuousOn_auxF hα hM hR₁ hR₂ hκ_nonneg hκ_int).comp_continuous hnorm
      (fun _ ↦ norm_nonneg _)
  let γ : ℝ := auxGamma σMin α M R₁ C κ
  let φM : ℝ := phi M
  let g : 𝒳 × 𝒳 → ℝ := fun q ↦
    auxF σMin α M R₁ R₂ κ ‖q.1.1 - q.2.1‖ + γ * V q.1.1 + γ * V q.2.1 +
      max (V q.1.1) φM + max (V q.2.1) φM
  have hg_cont : Continuous g :=
    (((hf_cont.add (continuous_const.mul hV1)).add (continuous_const.mul hV2)).add
      (hV1.max continuous_const)).add (hV2.max continuous_const)
  refine lowerSemicontinuous_ofReal_off_diag (paperMetric_self σMin α M R₁ R₂ C κ V phi) hg_cont
    fun q hq ↦ ?_
  dsimp only [g, γ, φM]
  rw [paperMetric_of_ne σMin α M R₁ R₂ C κ V phi (fun h ↦ hq (Subtype.ext h))]

/-- Borel measurability of `ENNReal.ofReal ∘ paperMetric` on `𝒳 × 𝒳`. -/
theorem measurable_ofReal_paperMetric [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hV : ContinuousOn V 𝒳) :
    Measurable
      (fun p : 𝒳 × 𝒳 ↦ ENNReal.ofReal (paperMetric σMin α M R₁ R₂ C κ V phi p.1.1 p.2.1)) :=
  (lowerSemicontinuous_ofReal_paperMetric hα hM hR₁ hR₂ hκ_nonneg hκ_int hV).measurable

/-- Off-diagonal floor lower bound `2 * phi M ≤ paperMetric ... x y` when `V x, V y ≥ 0`. -/
theorem two_mul_phi_le_paperMetric [SeminormedAddCommGroup E] (hα : 0 ≤ α) (hM : 0 ≤ M)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hC : 0 < C) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    {x y : E} (hxy : x ≠ y) (hVx : 0 ≤ V x) (hVy : 0 ≤ V y) :
    2 * phi M ≤ paperMetric σMin α M R₁ R₂ C κ V phi x y := by
  rw [paperMetric_of_ne σMin α M R₁ R₂ C κ V phi hxy]
  have hf : 0 ≤ auxF σMin α M R₁ R₂ κ ‖x - y‖ :=
    auxF_nonneg hα hM hR₁ hR₂ hκ_nonneg hκ_int (norm_nonneg (x - y))
  have hγ : 0 ≤ auxGamma σMin α M R₁ C κ := auxGamma_nonneg hα hM hR₁ hC hκ_nonneg hκ_int
  have hgx := mul_nonneg hγ hVx
  have hgy := mul_nonneg hγ hVy
  linarith [le_max_right (V x) (phi M), le_max_right (V y) (phi M)]

/-- Linear Lyapunov upper bound on `paperMetric`:
`paperMetric ... x y ≤ R₂ + 2 * phi M + (1 + γ) * V x + (1 + γ) * V y` for `V x, V y ≥ 0` and
`phi M ≥ 0`. -/
theorem paperMetric_le_linear [SeminormedAddCommGroup E] (hα : 0 ≤ α) (hM : 0 ≤ M)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hC : 0 < C) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hphi : 0 ≤ phi M) {x y : E} (hVx : 0 ≤ V x) (hVy : 0 ≤ V y) :
    paperMetric σMin α M R₁ R₂ C κ V phi x y ≤
      R₂ + 2 * phi M + (1 + auxGamma σMin α M R₁ C κ) * V x +
        (1 + auxGamma σMin α M R₁ C κ) * V y := by
  have hγ : 0 ≤ auxGamma σMin α M R₁ C κ := auxGamma_nonneg hα hM hR₁ hC hκ_nonneg hκ_int
  by_cases hxy : x = y
  · subst hxy; rw [paperMetric_self]; nlinarith
  · rw [paperMetric_of_ne σMin α M R₁ R₂ C κ V phi hxy]
    have hf : auxF σMin α M R₁ R₂ κ ‖x - y‖ ≤ R₂ :=
      auxF_le_right hα hM hR₁ hR₂ hκ_nonneg hκ_int (norm_nonneg (x - y))
    have hm1 : max (V x) (phi M) ≤ V x + phi M :=
      max_le (le_add_of_nonneg_right hphi) (le_add_of_nonneg_left hVx)
    have hm2 : max (V y) (phi M) ≤ V y + phi M :=
      max_le (le_add_of_nonneg_right hphi) (le_add_of_nonneg_left hVy)
    linarith

private lemma lintegral_ofReal_lt_top_of_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤ := by
  exact (lintegral_mono fun x ↦ Real.ofReal_le_eNorm (f x)).trans_lt hf.hasFiniteIntegral

private lemma metricWassersteinOneEDist_lt_top_of_linear [MeasurableSpace E]
    {ρ : E → E → ℝ} {a c : ℝ} (hc : 0 ≤ c)
    {P₀ Q₀ : Measure E} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    (hP₀_supp : ∀ᵐ x ∂P₀, x ∈ 𝒳) (hQ₀_supp : ∀ᵐ y ∂Q₀, y ∈ 𝒳)
    (hVP₀ : Integrable V P₀) (hVQ₀ : Integrable V Q₀)
    (hlin : ∀ x ∈ 𝒳, ∀ y ∈ 𝒳, ρ x y ≤ a + c * V x + c * V y) :
    metricWassersteinOneEDist ρ P₀ Q₀ < ⊤ := by
  let π := P₀.prod Q₀
  have hπ : TauCeti.IsCoupling π P₀ Q₀ := TauCeti.isCoupling_prod P₀ Q₀
  have h1 : ∀ᵐ z : E × E ∂π, z.1 ∈ 𝒳 :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae hP₀_supp
  have h2 : ∀ᵐ z : E × E ∂π, z.2 ∈ 𝒳 :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae hQ₀_supp
  have hae :
      ∀ᵐ z : E × E ∂π,
        ENNReal.ofReal (ρ z.1 z.2) ≤
          ENNReal.ofReal a + ENNReal.ofReal c * ENNReal.ofReal (V z.1) +
            ENNReal.ofReal c * ENNReal.ofReal (V z.2) := by
    filter_upwards [h1, h2] with z hz1 hz2
    calc
      ENNReal.ofReal (ρ z.1 z.2) ≤ ENNReal.ofReal (a + c * V z.1 + c * V z.2) :=
        ENNReal.ofReal_le_ofReal (hlin z.1 hz1 z.2 hz2)
      _ ≤ ENNReal.ofReal (a + c * V z.1) + ENNReal.ofReal (c * V z.2) :=
        ENNReal.ofReal_add_le
      _ ≤ (ENNReal.ofReal a + ENNReal.ofReal (c * V z.1)) + ENNReal.ofReal (c * V z.2) :=
        add_le_add ENNReal.ofReal_add_le le_rfl
      _ = ENNReal.ofReal a + ENNReal.ofReal c * ENNReal.ofReal (V z.1) +
            ENNReal.ofReal c * ENNReal.ofReal (V z.2) := by
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_mul hc]
  have hmV1_base : AEMeasurable (fun z : E × E ↦ ENNReal.ofReal (V z.1)) π :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hVP₀.aemeasurable).comp_quasiMeasurePreserving
      hπ.measurePreserving_fst.quasiMeasurePreserving
  have hmV2_base : AEMeasurable (fun z : E × E ↦ ENNReal.ofReal (V z.2)) π :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hVQ₀.aemeasurable).comp_quasiMeasurePreserving
      hπ.measurePreserving_snd.quasiMeasurePreserving
  have hfst_int : ∫⁻ z : E × E, ENNReal.ofReal (V z.1) ∂π = ∫⁻ x, ENNReal.ofReal (V x) ∂P₀ :=
    hπ.lintegral_comp_fst (ENNReal.measurable_ofReal.comp_aemeasurable hVP₀.aemeasurable)
  have hsnd_int : ∫⁻ z : E × E, ENNReal.ofReal (V z.2) ∂π = ∫⁻ y, ENNReal.ofReal (V y) ∂Q₀ :=
    hπ.lintegral_comp_snd (ENNReal.measurable_ofReal.comp_aemeasurable hVQ₀.aemeasurable)
  have hint_bound :
      ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂π ≤
        ENNReal.ofReal a + ENNReal.ofReal c * (∫⁻ x, ENNReal.ofReal (V x) ∂P₀) +
          ENNReal.ofReal c * (∫⁻ y, ENNReal.ofReal (V y) ∂Q₀) := by
    calc
      ∫⁻ z, ENNReal.ofReal (ρ z.1 z.2) ∂π
          ≤ ∫⁻ z, (ENNReal.ofReal a + ENNReal.ofReal c * ENNReal.ofReal (V z.1) +
              ENNReal.ofReal c * ENNReal.ofReal (V z.2)) ∂π := lintegral_mono_ae hae
      _ = (∫⁻ _, ENNReal.ofReal a ∂π) +
            (∫⁻ z, ENNReal.ofReal c * ENNReal.ofReal (V z.1) ∂π) +
            (∫⁻ z, ENNReal.ofReal c * ENNReal.ofReal (V z.2) ∂π) := by
          rw [lintegral_add_right' _ (hmV2_base.const_mul _),
            lintegral_add_right' _ (hmV1_base.const_mul _)]
      _ = ENNReal.ofReal a + ENNReal.ofReal c * (∫⁻ x, ENNReal.ofReal (V x) ∂P₀) +
            ENNReal.ofReal c * (∫⁻ y, ENNReal.ofReal (V y) ∂Q₀) := by
          have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
          rw [lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hfst_int, hsnd_int]
  refine (metricWassersteinOneEDist_le_of_isCoupling hπ).trans_lt (hint_bound.trans_lt ?_)
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_ofReal_lt_top_of_integrable hVP₀)⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_ofReal_lt_top_of_integrable hVQ₀)⟩

/-- Finiteness of `metricWassersteinOneEDist (paperMetric ...) P₀ Q₀` whenever `P₀` and `Q₀`
are probability measures supported on `𝒳` with finite `V`-integrability (`general.tex:128`). -/
theorem metricWassersteinOneEDist_paperMetric_lt_top [SeminormedAddCommGroup E]
    [MeasurableSpace E] (hα : 0 ≤ α) (hM : 0 ≤ M) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hC : 0 < C) (hκ_nonneg : ∀ s > 0, 0 ≤ κ s)
    (hκ_int : ∀ r ≥ 0, IntervalIntegrable (fun s ↦ s * κ s) volume 0 r)
    (hV : ∀ x ∈ 𝒳, 0 ≤ V x) (hphi : 0 ≤ phi M)
    {P₀ Q₀ : Measure E} [IsProbabilityMeasure P₀] [IsProbabilityMeasure Q₀]
    (hP₀_supp : ∀ᵐ x ∂P₀, x ∈ 𝒳) (hQ₀_supp : ∀ᵐ y ∂Q₀, y ∈ 𝒳)
    (hVP₀ : Integrable V P₀) (hVQ₀ : Integrable V Q₀) :
    metricWassersteinOneEDist (paperMetric σMin α M R₁ R₂ C κ V phi) P₀ Q₀ < ⊤ :=
  metricWassersteinOneEDist_lt_top_of_linear
    (add_nonneg zero_le_one (auxGamma_nonneg hα hM hR₁ hC hκ_nonneg hκ_int))
    hP₀_supp hQ₀_supp hVP₀ hVQ₀
    fun _ hx _ hy ↦ paperMetric_le_linear (σMin := σMin) hα hM hR₁ hR₂ hC hκ_nonneg hκ_int
      hphi (hV _ hx) (hV _ hy)

end PaperMetricProperties

end Papers.arxiv_2109_12198
