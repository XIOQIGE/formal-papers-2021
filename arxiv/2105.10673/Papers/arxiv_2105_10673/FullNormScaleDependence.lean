module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. Jain and M. Gerritsma, "Estimation and numerical validation of inf-sup constant for bilinear
form (p, div u)", arXiv:2105.10673 (v1), https://arxiv.org/abs/2105.10673. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2105_10673.ContinuousInfSup

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Full `H(div; Ω)` Graph-Norm Comparison and Domain-Scale Dependence on `(0, L)^2`

This module analyzes the contrast between the reduced norm `‖u‖_{K^⊥}` and the full graph norm
`‖u‖_{H(div; Ω)}` from Section 1 Eq. (2) vs. line 146 and the benchmark domains `[0, 1]^2` and
`[0, 2]^2` in Section 4 of V. Jain and M. Gerritsma,
*"Estimation and numerical validation of inf-sup constant for bilinear form `(p, div u)`"*,
`arXiv:2105.10673v1`:

1. **Strict `< 1` bound under the full `H(div; Ω)` graph norm**: proves that on every open subset
   `Ω ⊆ E` and nonzero `p ∈ L^2(Ω)`, the Riesz maximizer `u* ∈ H(div; Ω)` of `u ↦ (p, div u)` has
   nonvanishing `L^2` vector field (by `HDiv.ext`), yielding `‖divBilinForm mu Ω p‖ < ‖p‖` and
   `(divBilinForm mu Ω).infSupConstant < 1`, while on nonempty bounded open `Ω ⊂ ℝ^{d+1}`,
   `0 < (divBilinForm volume Ω).infSupConstant < 1`.
2. **Domain-scale dependence on planar squares `squareDomain L = (0, L)^2`**: proves that while the
   reduced-norm inf–sup constant equals `1` on every `squareDomain L` (`L > 0`, including
   `squareDomain 1` and `squareDomain 2`), the full-norm inf–sup constant decays at rate `O(L⁻¹)`
   as `L → ∞` (`exists_const_divBilinForm_infSupConstant_squareDomain_le`,
   `tendsto_divBilinForm_infSupConstant_squareDomain_atTop`), so it depends strictly on domain size
   (`exists_scale_divBilinForm_infSupConstant_lt`).

## Main declarations

- `Papers.arxiv_2105_10673.norm_divBilinForm_apply_lt_norm`,
  `Papers.arxiv_2105_10673.divBilinForm_infSupConstant_lt_one`,
  `Papers.arxiv_2105_10673.divBilinForm_infSupConstant_le_testFunction_ratio`,
  `Papers.arxiv_2105_10673.divBilinForm_infSupConstant_ge_of_subset_slab`,
  `Papers.arxiv_2105_10673.divBilinForm_infSupConstant_pos_and_lt_one`: strict
  `0 < β_{H(div)} < 1` bounds under the full `H(div; Ω)` graph norm.
- `Papers.arxiv_2105_10673.squareDomain`, `Papers.arxiv_2105_10673.nonempty_squareDomain`,
  `Papers.arxiv_2105_10673.isBounded_squareDomain`,
  `Papers.arxiv_2105_10673.divReducedBilinForm_infSupConstant_squareDomain`,
  `Papers.arxiv_2105_10673.exists_const_divBilinForm_infSupConstant_squareDomain_le`,
  `Papers.arxiv_2105_10673.tendsto_divBilinForm_infSupConstant_squareDomain_atTop`,
  `Papers.arxiv_2105_10673.exists_scale_divBilinForm_infSupConstant_lt`: planar square domains
  `(0, L)^2` and `O(L⁻¹)` scale decay under the full `H(div; Ω)` graph norm.

## Source correspondence

- `stability_constant3.tex`:
  - Section 1, Eq. (2) vs line 146 & Section 4 benchmark domains `[0, 1]^2`, `[0, 2]^2`
    (lines 140–148, 323–360):
    `divBilinForm_infSupConstant_pos_and_lt_one`, `squareDomain`,
    `divReducedBilinForm_infSupConstant_squareDomain`,
    `exists_const_divBilinForm_infSupConstant_squareDomain_le`,
    `exists_scale_divBilinForm_infSupConstant_lt`.

## Formalization notes

- Section 1 Eq. (2) (line 141) displays `‖u‖_{H(div; Ω)}` in the inf–sup denominator before line
  146 clarifies that the velocity norm is measured in `K^⊥` (`‖u‖_{K^⊥} = ‖div u‖_{L^2(Ω)}`).
  Under the full `H(div; Ω)` graph norm, `0 < β_{H(div)}(Ω) < 1` and `β_{H(div)}((0, L)^2) = O(L⁻¹)`
  depends strictly on domain size.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10673

open Filter MeasureTheory Metric Module Set SobolevDiv TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Strict `< 1` Bounds under the Full `H(div; Ω)` Graph Norm -/

section GeneralOpen

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Ω : Opens E}

/-- **Strict `< 1` dual-norm bound under the full `H(div; Ω)` graph norm.** On any open subset
`Ω ⊆ E`, every nonzero `p ∈ L^2(Ω)` satisfies `‖divBilinForm mu Ω p‖ < ‖p‖_{L^2(Ω)}`: the Riesz
maximizer `u* ∈ H(div; Ω)` of `u ↦ (p, div u)` cannot have vanishing `L^2` vector field unless
`u* = 0` (by `HDiv.ext`), making `‖div u*‖_{L^2} < ‖u*‖_{H(div; Ω)}`. -/
theorem norm_divBilinForm_apply_lt_norm {p : Lp ℝ 2 (mu.restrict Ω)} (hp : p ≠ 0) :
    ‖divBilinForm mu Ω p‖ < ‖p‖ := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  let u_star : HDiv mu Ω := (InnerProductSpace.toDual ℝ (HDiv mu Ω)).symm (divBilinForm mu Ω p)
  have hu_norm : ‖u_star‖ = ‖divBilinForm mu Ω p‖ :=
    (InnerProductSpace.toDual ℝ (HDiv mu Ω)).symm.norm_map (divBilinForm mu Ω p)
  rw [← hu_norm]
  rcases eq_or_ne u_star 0 with hu0 | hu_ne
  · simpa [hu0] using hp_pos
  · have hfield_ne : HDiv.field u_star ≠ 0 := fun hf0 ↦
      hu_ne (HDiv.ext_field (hf0.trans (map_zero HDiv.fieldL).symm))
    have hfield_pos : 0 < ‖HDiv.field u_star‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfield_ne)
    have hdiv_lt : ‖HDiv.div u_star‖ < ‖u_star‖ := by
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg u_star) ?_
      rw [HDiv.norm_sq_eq]
      linarith
    have hriesz : ‖u_star‖ ^ 2 = ⟪p, HDiv.div u_star⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      exact InnerProductSpace.toDual_symm_apply
    have hcs : ‖u_star‖ ^ 2 ≤ ‖p‖ * ‖HDiv.div u_star‖ :=
      hriesz.trans_le (real_inner_le_norm p (HDiv.div u_star))
    have hstrict : ‖u_star‖ * ‖u_star‖ < ‖p‖ * ‖u_star‖ := by
      rw [← sq]
      exact hcs.trans_lt (mul_lt_mul_of_pos_left hdiv_lt hp_pos)
    exact lt_of_mul_lt_mul_right hstrict (norm_nonneg u_star)

/-- On every open set `Ω ⊆ E`, the full `H(div; Ω)`-normed inf–sup constant satisfies
`(divBilinForm mu Ω).infSupConstant < 1`. -/
theorem divBilinForm_infSupConstant_lt_one :
    (divBilinForm mu Ω).infSupConstant < 1 := by
  by_cases hnt : Nontrivial (Lp ℝ 2 (mu.restrict Ω))
  · obtain ⟨p₀, hp₀⟩ := exists_ne (0 : Lp ℝ 2 (mu.restrict Ω))
    have hle : (divBilinForm mu Ω).infSupConstant ≤ ‖divBilinForm mu Ω p₀‖ / ‖p₀‖ := by
      rw [ContinuousLinearMap.infSupConstant_def]
      exact csInf_le ⟨0, by rintro _ ⟨p, -, rfl⟩; positivity⟩ ⟨⟨p₀, hp₀⟩, Set.mem_univ _, rfl⟩
    exact hle.trans_lt ((div_lt_one (norm_pos_iff.mpr hp₀)).mpr
      (norm_divBilinForm_apply_lt_norm hp₀))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [ContinuousLinearMap.infSupConstant_of_subsingleton]
    exact one_pos

end GeneralOpen

section TestFunctionRatio

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Ω : Opens E}

/-- Upper bound on the full `H(div; Ω)`-normed inf–sup constant from any nonzero test function
`φ ∈ 𝓓(Ω, ℝ)`: `(divBilinForm mu Ω).infSupConstant ≤ ‖∇φ‖_{L^2(Ω)} / ‖φ‖_{L^2(Ω)}`. -/
theorem divBilinForm_infSupConstant_le_testFunction_ratio {φ : 𝓓(Ω, ℝ)}
    (hφ : testFunctionLp (mu := mu) 2 φ ≠ 0) :
    (divBilinForm mu Ω).infSupConstant ≤
      ‖gradientTestFunctionLp (mu := mu) 2 φ‖ / ‖testFunctionLp (mu := mu) 2 φ‖ := by
  let p := testFunctionLp (mu := mu) 2 φ
  have hp_bound : ‖divBilinForm mu Ω p‖ ≤ ‖gradientTestFunctionLp (mu := mu) 2 φ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg (gradientTestFunctionLp (mu := mu) 2 φ)) fun u ↦ ?_
    rw [divBilinForm_testFunctionLp, Real.norm_eq_abs, abs_neg]
    calc |⟪HDiv.field u, gradientTestFunctionLp (mu := mu) 2 φ⟫_ℝ|
        ≤ ‖HDiv.field u‖ * ‖gradientTestFunctionLp (mu := mu) 2 φ‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * ‖gradientTestFunctionLp (mu := mu) 2 φ‖ :=
          mul_le_mul_of_nonneg_right (HDiv.norm_field_le u) (norm_nonneg _)
      _ = ‖gradientTestFunctionLp (mu := mu) 2 φ‖ * ‖u‖ := mul_comm _ _
  have hle : (divBilinForm mu Ω).infSupConstant ≤ ‖divBilinForm mu Ω p‖ / ‖p‖ := by
    rw [ContinuousLinearMap.infSupConstant_def]
    exact csInf_le ⟨0, by rintro _ ⟨q, -, rfl⟩; positivity⟩ ⟨⟨p, hφ⟩, Set.mem_univ _, rfl⟩
  exact hle.trans (div_le_div_of_nonneg_right hp_bound (norm_nonneg p))

end TestFunctionRatio

section BoundedEuclidean

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}

private lemma nontrivial_lp_two_of_nonempty'
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty) :
    Nontrivial (Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict Ω)) := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))) (Omega := Ω) (p := 2) hΩ_ne
  exact ⟨⟨W1p.value (w : W1p volume Ω 2), 0, hw⟩⟩

private lemma exists_subset_slab_of_isBounded'
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    ∃ R ≥ 0, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      x (0 : Fin (d + 1)) ∈ Icc (-R) R := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hΩ
  refine ⟨max R₀ 0, le_max_right R₀ 0, fun x hx ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ max R₀ 0 :=
    (mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left R₀ 0)
  have hcoord : |x.ofLp (0 : Fin (d + 1))| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin (d + 1))
  exact abs_le.mp (hcoord.trans hx_norm)

private lemma divBilinForm_infSupConstant_ge_of_exists_div_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Ω' : Opens E} (hnt : Nontrivial (Lp ℝ 2 (mu.restrict Ω')))
    {C : ℝ} (hC_pos : 0 < C)
    (hex : ∀ p : Lp ℝ 2 (mu.restrict Ω'), ∃ u : HDiv mu Ω', HDiv.div u = p ∧ ‖u‖ ≤ C * ‖p‖) :
    C⁻¹ ≤ (divBilinForm mu Ω').infSupConstant := by
  rw [ContinuousLinearMap.le_infSupConstant_iff]
  intro p
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · obtain ⟨u, hu_div, hu_norm⟩ := hex p
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hval : ‖p‖ ^ 2 ≤ ‖divBilinForm mu Ω' p‖ * (C * ‖p‖) := by
      calc ‖p‖ ^ 2 = divBilinForm mu Ω' p u := by
            rw [divBilinForm_apply, hu_div, real_inner_self_eq_norm_sq]
        _ ≤ |divBilinForm mu Ω' p u| := le_abs_self _
        _ ≤ ‖divBilinForm mu Ω' p‖ * ‖u‖ := by
            simpa only [Real.norm_eq_abs] using (divBilinForm mu Ω' p).le_opNorm u
        _ ≤ ‖divBilinForm mu Ω' p‖ * (C * ‖p‖) :=
            mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
    have hval' : ‖p‖ * ‖p‖ ≤ (C * ‖divBilinForm mu Ω' p‖) * ‖p‖ := by
      calc ‖p‖ * ‖p‖ = ‖p‖ ^ 2 := (sq ‖p‖).symm
        _ ≤ ‖divBilinForm mu Ω' p‖ * (C * ‖p‖) := hval
        _ = (C * ‖divBilinForm mu Ω' p‖) * ‖p‖ := by ring
    have hp_le : ‖p‖ ≤ C * ‖divBilinForm mu Ω' p‖ := le_of_mul_le_mul_right hval' hp_pos
    exact (inv_mul_le_iff₀ hC_pos).mpr hp_le

/-- Explicit Poincaré lower bound on `(divBilinForm volume Ω).infSupConstant` for any nonempty
slab-bounded open set `Ω ⊆ ℝ^{d+1}`. -/
theorem divBilinForm_infSupConstant_ge_of_subset_slab
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {i : Fin (d + 1)} {a b : ℝ}
    (hΩ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b) :
    (Real.sqrt (1 + (1 + max (b - a) 0) ^ 2))⁻¹ ≤
      (divBilinForm volume Ω).infSupConstant := by
  have hC_pos : 0 < Real.sqrt (1 + (1 + max (b - a) 0) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  refine divBilinForm_infSupConstant_ge_of_exists_div_eq
    (nontrivial_lp_two_of_nonempty' hΩ_ne) hC_pos fun p ↦ ?_
  obtain ⟨u, hu_div, -, hu_norm⟩ := HDiv.exists_div_eq_of_subset_slab hΩ p
  exact ⟨u, hu_div, hu_norm⟩

/-- **Strict bounds `0 < β_{H(div)}(Ω) < 1` under the full `H(div; Ω)` norm.** On every nonempty
bounded open domain `Ω ⊂ ℝ^{d+1}`, the full-norm inf–sup constant is strictly positive yet strictly
less than `1`. -/
theorem divBilinForm_infSupConstant_pos_and_lt_one
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    0 < (divBilinForm (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω).infSupConstant ∧
      (divBilinForm (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω).infSupConstant < 1 := by
  obtain ⟨R, _, hslab⟩ := exists_subset_slab_of_isBounded' hΩ
  have hpos : 0 < (Real.sqrt (1 + (1 + max (R - -R) 0) ^ 2))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  exact ⟨hpos.trans_le (divBilinForm_infSupConstant_ge_of_subset_slab hΩ_ne hslab),
    divBilinForm_infSupConstant_lt_one⟩

end BoundedEuclidean

/-! ### 2. Planar Square Domains `(0, L)^2` and `O(L⁻¹)` Scale Decay -/

section SquareDomains

theorem squareDomain_def (L : ℝ) :
    (squareDomain L : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | ∀ i : Fin 2, 0 < x.ofLp i ∧ x.ofLp i < L} :=
  rfl

/-- For every `L > 0`, `squareDomain L = (0, L)^2` is nonempty. -/
theorem nonempty_squareDomain {L : ℝ} (hL : 0 < L) :
    (squareDomain L : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨WithLp.toLp 2 fun _ ↦ L / 2, fun _ ↦ ⟨by linarith, by linarith⟩⟩

/-- For every `L : ℝ`, `squareDomain L = (0, L)^2` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_squareDomain (L : ℝ) :
    Bornology.IsBounded (squareDomain L : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  let M := max L 0
  refine ⟨Real.sqrt 2 * M, fun x hx ↦ ?_⟩
  have hM : 0 ≤ M := le_max_right L 0
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    ← Real.sqrt_sq hM, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_two]
  have h0 := hx 0
  have h1 := hx 1
  have hL_le : L ≤ M := le_max_left L 0
  have hb0 : ‖x.ofLp 0‖ ^ 2 ≤ M ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [h0.1, h0.2, hL_le]
  have hb1 : ‖x.ofLp 1‖ ^ 2 ≤ M ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [h1.1, h1.2, hL_le]
  change ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 ≤ 2 * M ^ 2
  linarith

/-- On every planar square `squareDomain L = (0, L)^2` with `L > 0` (including `squareDomain 1` and
`squareDomain 2`), the reduced-norm continuous inf–sup constant equals `1`. -/
theorem divReducedBilinForm_infSupConstant_squareDomain {L : ℝ} (hL : 0 < L) :
    (divReducedBilinForm (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (squareDomain L)).infSupConstant = 1 :=
  divReducedBilinForm_infSupConstant_eq_one (d := 1) (nonempty_squareDomain hL)
    (isBounded_squareDomain L)

/-- Dilation by `L > 0` maps `squareDomain 1` into `squareDomain L`. -/
private lemma mapsTo_smul_squareDomain {L : ℝ} (hL : 0 < L) :
    MapsTo (fun x : EuclideanSpace ℝ (Fin 2) ↦ L • x) (squareDomain 1) (squareDomain L) := by
  intro x hx i
  have hxi := hx i
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact ⟨mul_pos hL hxi.1, by nlinarith⟩

/-- **`O(L⁻¹)` decay bound for the full `H(div; (0, L)^2)`-normed inf–sup constant.** There exists
`C > 0` such that `(divBilinForm volume (squareDomain L)).infSupConstant ≤ C / L` for all `L > 0`.
-/
theorem exists_const_divBilinForm_infSupConstant_squareDomain_le :
    ∃ C > 0, ∀ {L : ℝ}, 0 < L →
      (divBilinForm (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (squareDomain L)).infSupConstant ≤ C / L := by
  let μ2 : Measure (EuclideanSpace ℝ (Fin 2)) := volume
  obtain ⟨x₀, hx₀⟩ := nonempty_squareDomain (L := 1) one_pos
  obtain ⟨g, hgs, hgc, hg, _, hgx₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) ((squareDomain 1).isOpen.mem_nhds hx₀)
  let φ₁ : 𝓓(squareDomain 1, ℝ) := ⟨g, hg, hgc, hgs⟩
  have hφ₁_ne : testFunctionLp (mu := μ2) 2 φ₁ ≠ 0 := by
    intro hzero
    have hzero0 : testFunctionLp (mu := μ2) (Omega := squareDomain 1) 2
        (0 : 𝓓(squareDomain 1, ℝ)) = 0 := by
      apply Lp.ext
      filter_upwards [testFunctionLp_apply_ae (mu := μ2) 2 (0 : 𝓓(squareDomain 1, ℝ)),
        Lp.coeFn_zero ℝ 2 (μ2.restrict (squareDomain 1))] with x hx1 hx2
      rw [hx1, hx2]
      simp
    have hφ₁_eq : φ₁ = 0 := testFunctionLp_injective 2 (hzero.trans hzero0.symm)
    have : g x₀ = 0 := by simpa [φ₁] using congrArg (fun q : 𝓓(squareDomain 1, ℝ) ↦ q x₀) hφ₁_eq
    linarith
  have hp₁_pos : 0 < ‖testFunctionLp (mu := μ2) 2 φ₁‖ := norm_pos_iff.mpr hφ₁_ne
  let C : ℝ := (‖gradientTestFunctionLp (mu := μ2) 2 φ₁‖ + 1) /
      ‖testFunctionLp (mu := μ2) 2 φ₁‖
  have hC_pos : 0 < C := div_pos (by positivity) hp₁_pos
  refine ⟨C, hC_pos, fun {L} hL ↦ ?_⟩
  let φL : 𝓓(squareDomain L, ℝ) := dilateTestFunction hL.ne' (mapsTo_smul_squareDomain hL) φ₁
  have hdim : (finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / (2 : ℝ≥0∞).toReal = 1 := by
    simp [finrank_euclideanSpace]
  have hnorm_val : ‖testFunctionLp (mu := μ2) 2 φL‖ =
      L * ‖testFunctionLp (mu := μ2) 2 φ₁‖ := by
    have hen : ‖testFunctionLp (mu := μ2) 2 φL‖ₑ =
        ENNReal.ofReal L * ‖testFunctionLp (mu := μ2) 2 φ₁‖ₑ := by
      rw [enorm_testFunctionLp_eq_eLpNorm, enorm_testFunctionLp_eq_eLpNorm]
      have hfun : (φL : EuclideanSpace ℝ (Fin 2) → ℝ) = fun x ↦ φ₁ (L⁻¹ • x) :=
        funext fun x ↦ dilateTestFunction_apply hL.ne' (mapsTo_smul_squareDomain hL) φ₁ x
      rw [hfun, Measure.eLpNorm_comp_inv_smul μ2 (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) hL.ne' 2,
        abs_of_pos hL, hdim, Real.rpow_one]
    rw [← toReal_eNorm, hen, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le, toReal_eNorm]
  have hnorm_grad : ‖gradientTestFunctionLp (mu := μ2) 2 φL‖ =
      ‖gradientTestFunctionLp (mu := μ2) 2 φ₁‖ := by
    have hen : ‖gradientTestFunctionLp (mu := μ2) 2 φL‖ₑ =
        ‖gradientTestFunctionLp (mu := μ2) 2 φ₁‖ₑ := by
      rw [enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv,
        enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
      have hfderiv : fderiv ℝ (φL : EuclideanSpace ℝ (Fin 2) → ℝ) =
          L⁻¹ • fun x ↦ fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (L⁻¹ • x) := by
        ext x v
        simp [φL]
      rw [hfderiv, eLpNorm_const_smul,
        Measure.eLpNorm_comp_inv_smul μ2
          (fderiv ℝ (φ₁ : EuclideanSpace ℝ (Fin 2) → ℝ)) hL.ne' 2,
        abs_of_pos hL, hdim, Real.rpow_one, Real.eNorm_eq_ofReal (inv_nonneg.mpr hL.le),
        ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le), inv_mul_cancel₀ hL.ne',
        ENNReal.ofReal_one, one_mul]
    rw [← toReal_eNorm, hen, toReal_eNorm]
  have hφL_ne : testFunctionLp (mu := μ2) 2 φL ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm_val]
    exact (mul_pos hL hp₁_pos).ne'
  calc (divBilinForm μ2 (squareDomain L)).infSupConstant
      ≤ ‖gradientTestFunctionLp (mu := μ2) 2 φL‖ /
          ‖testFunctionLp (mu := μ2) 2 φL‖ :=
        divBilinForm_infSupConstant_le_testFunction_ratio hφL_ne
    _ = ‖gradientTestFunctionLp (mu := μ2) 2 φ₁‖ /
          (L * ‖testFunctionLp (mu := μ2) 2 φ₁‖) := by rw [hnorm_grad, hnorm_val]
    _ ≤ (‖gradientTestFunctionLp (mu := μ2) 2 φ₁‖ + 1) /
          (L * ‖testFunctionLp (mu := μ2) 2 φ₁‖) := by
        gcongr
        linarith
    _ = C / L := by
        dsimp only [C]
        rw [div_div, mul_comm L]

/-- As `L → ∞`, the full `H(div; (0, L)^2)`-normed inf–sup constant converges to `0`. -/
theorem tendsto_divBilinForm_infSupConstant_squareDomain_atTop :
    Tendsto (fun L : ℝ ↦
      (divBilinForm (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (squareDomain L)).infSupConstant) atTop (𝓝 0) := by
  obtain ⟨C, _, hC_le⟩ := exists_const_divBilinForm_infSupConstant_squareDomain_le
  have h0 : Tendsto (fun L : ℝ ↦ C / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun L ↦ ContinuousLinearMap.infSupConstant_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact hC_le hL

/-- **Domain-scale dependence under the full `H(div; Ω)` norm.** There exists `L > 0` such that
`(divBilinForm volume (squareDomain L)).infSupConstant <
  (divBilinForm volume (squareDomain 1)).infSupConstant`, refuting domain-size invariance when the
velocity norm is measured in the full `H(div; Ω)` graph norm instead of `‖u‖_{K^⊥}`. -/
theorem exists_scale_divBilinForm_infSupConstant_lt :
    ∃ L > 0,
      (divBilinForm (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (squareDomain L)).infSupConstant <
        (divBilinForm (volume : Measure (EuclideanSpace ℝ (Fin 2)))
          (squareDomain 1)).infSupConstant := by
  let μ2 : Measure (EuclideanSpace ℝ (Fin 2)) := volume
  obtain ⟨C, hC_pos, hC_le⟩ := exists_const_divBilinForm_infSupConstant_squareDomain_le
  have hβ₁ : 0 < (divBilinForm μ2 (squareDomain 1)).infSupConstant :=
    (divBilinForm_infSupConstant_pos_and_lt_one (d := 1) (nonempty_squareDomain one_pos)
      (isBounded_squareDomain 1)).1
  let L := 2 * C / (divBilinForm μ2 (squareDomain 1)).infSupConstant
  have hL_pos : 0 < L := div_pos (by positivity) hβ₁
  refine ⟨L, hL_pos, (hC_le hL_pos).trans_lt ?_⟩
  have hEq : C / L = (divBilinForm μ2 (squareDomain 1)).infSupConstant / 2 := by
    dsimp only [L]
    field_simp [hC_pos.ne', hβ₁.ne']
  rw [hEq]
  linarith

end SquareDomains

end Papers.arxiv_2105_10673
