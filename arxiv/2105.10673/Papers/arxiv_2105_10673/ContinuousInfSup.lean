module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
V. Jain and M. Gerritsma, "Estimation and numerical validation of inf-sup constant for bilinear
form (p, div u)", arXiv:2105.10673 (v1), https://arxiv.org/abs/2105.10673. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2105_10673.Defs

/-!
# Continuous Divergence Bilinear Form, Reduced Norm on `K^⊥`, and Exact Inf–Sup Constant `β = 1`

This module formalizes the continuous stability analysis of the divergence bilinear form
`b(p, u) = (p, div u)` from Sections 1 and 2 of V. Jain and M. Gerritsma,
*"Estimation and numerical validation of inf-sup constant for bilinear form `(p, div u)`"*,
`arXiv:2105.10673v1`, using the shared definitions from `Papers.arxiv_2105_10673.Defs`:

1. **Divergence bilinear form, kernel `K = ker div`, and reduced norm `‖u‖_{K^⊥}`**: establishes
   set-integral and test-function Green identities for `divBilinForm`, characterizes `hDivKer` as
   the right kernel of `divBilinForm`, proves seminorm and domination properties of
   `hDivReducedNorm u = ‖HDiv.div u‖`, and proves the Cauchy–Schwarz upper bounds `≤ 1`
   (``).
2. **Surjectivity of weak divergence and exact continuous inf–sup constant `β = 1`**: using
   `TauCeti.W1p0.exists_pure_divergence_eq_of_subset_slab` and `SobolevDiv.HDiv.mkOfTest`, proves
   surjectivity of `HDiv.divL` on slab-bounded and bounded open domains `Ω ⊂ ℝ^{d+1}` (including
   planar domains `Ω ⊂ ℝ^2`), constructs the linear isometry equivalence
   `HDivKerOrthReduced.divEquivOfIsBounded`, and proves that on every nonempty bounded open domain
   `Ω ⊂ ℝ^{d+1}`, the reduced-norm continuous inf–sup constant equals `1` independently of domain
   size and shape (`divReducedBilinForm_infSupConstant_eq_one`,
   `sInf_sSup_divBilinForm_kerOrth_eq_one`, `sInf_sSup_divBilinForm_notMem_ker_eq_one`,
   `sInf_sSup_divBilinForm_kerOrth_planar_eq_one`).

## Main declarations

- `Papers.arxiv_2105_10673.divBilinForm_eq_setIntegral`,
  `Papers.arxiv_2105_10673.divBilinForm_testFunctionLp`,
  `Papers.arxiv_2105_10673.hDivKer_eq_ker_divBilinForm_flip`,
  `Papers.arxiv_2105_10673.HDiv.div_coe_eq_zero_iff`: integral, integration-by-parts, and
  kernel characterizations of `divBilinForm` and `hDivKer`.
- `Papers.arxiv_2105_10673.hDivReducedNorm_nonneg`,
  `Papers.arxiv_2105_10673.hDivReducedNorm_add_le`,
  `Papers.arxiv_2105_10673.hDivReducedNorm_le_norm`,
  `Papers.arxiv_2105_10673.hDivReducedNorm_eq_zero_iff`,
  `Papers.arxiv_2105_10673.hDivReducedNorm_pos_iff`,
  `Papers.arxiv_2105_10673.divBilinForm_le_norm_mul_hDivReducedNorm`,
  `Papers.arxiv_2105_10673.abs_divBilinForm_le_norm_mul_hDivReducedNorm`,
  `Papers.arxiv_2105_10673.divBilinForm_div_le_one`: reduced seminorm and Cauchy–Schwarz upper
  bounds.
- `Papers.arxiv_2105_10673.HDiv.exists_div_eq_of_subset_slab`,
  `Papers.arxiv_2105_10673.HDiv.exists_div_eq_of_isBounded`,
  `Papers.arxiv_2105_10673.HDiv.divL_surjective_of_isBounded`,
  `Papers.arxiv_2105_10673.HDivKerOrthReduced.divEquivOfIsBounded`,
  `Papers.arxiv_2105_10673.divReducedBilinForm_infSupConstant_eq_one`,
  `Papers.arxiv_2105_10673.sInf_sSup_divBilinForm_kerOrth_eq_one`,
  `Papers.arxiv_2105_10673.sInf_sSup_divBilinForm_notMem_ker_eq_one`,
  `Papers.arxiv_2105_10673.sInf_sSup_divBilinForm_kerOrth_planar_eq_one`: surjectivity of weak
  divergence, isometric identification `(K^⊥, ‖·‖_{K^⊥}) ≃ₗᵢ L^2(Ω)`, and exact inf–sup constant
  `β = 1`.

## Source correspondence

- `stability_constant3.tex`:
  - Abstract (lines 118–119) & Section 1, `` (lines 135–146):
    `divBilinForm_eq_setIntegral`, `divBilinForm_testFunctionLp`,
    `hDivKer_eq_ker_divBilinForm_flip`.
  - Section 2, `` (lines 252–254) & `` (lines 255–260):
    `hDivReducedNorm_le_norm`, `divBilinForm_le_norm_mul_hDivReducedNorm`,
    `divBilinForm_div_le_one`.
  - Section 2, continuous counterpart of ``–`` and domain
    independence (lines 236, 263–276):
    `HDiv.exists_div_eq_of_subset_slab`, `HDiv.exists_div_eq_of_isBounded`,
    `HDivKerOrthReduced.divEquivOfIsBounded`, `divReducedBilinForm_infSupConstant_eq_one`,
    `sInf_sSup_divBilinForm_kerOrth_eq_one`, `sInf_sSup_divBilinForm_notMem_ker_eq_one`,
    `sInf_sSup_divBilinForm_kerOrth_planar_eq_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_10673

open Filter MeasureTheory Metric Module Set SobolevDiv TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Properties of `divBilinForm`, `hDivKer`, and `hDivReducedNorm` -/

section DivBilinAndReducedNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Ω : Opens E}

/-- Integral representation `b(p, u) = ∫_Ω p(x) div u(x) dμ(x)` of `divBilinForm`. -/
theorem divBilinForm_eq_setIntegral (p : Lp ℝ 2 (mu.restrict (Ω : Set E))) (u : HDiv mu Ω) :
    divBilinForm mu Ω p u = ∫ x in Ω, p x * SobolevDiv.HDiv.div u x ∂mu := by
  rw [divBilinForm_apply, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])

/-- Integration-by-parts evaluation of `divBilinForm` on a smooth compactly supported pressure test
function `φ ∈ 𝓓(Ω, ℝ)`: `b(φ, u) = -⟪u, ∇φ⟫_{L^2(Ω)}`. -/
theorem divBilinForm_testFunctionLp (φ : 𝓓(Ω, ℝ)) (u : HDiv mu Ω) :
    divBilinForm mu Ω (testFunctionLp (mu := mu) 2 φ) u =
      -⟪SobolevDiv.HDiv.field u, gradientTestFunctionLp (mu := mu) 2 φ⟫_ℝ := by
  have h := SobolevDiv.mem_hDivSubmodule_iff.mp u.2 φ
  rw [SobolevDiv.HDiv.coe_fst, SobolevDiv.HDiv.coe_snd,
    W1p.gradient_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ] at h
  rw [divBilinForm_apply, real_inner_comm]
  exact eq_neg_of_add_eq_zero_right h

/-- `hDivKer mu Ω` coincides with the right kernel `(divBilinForm mu Ω).flip.ker` of `b(p, u)`. -/
theorem hDivKer_eq_ker_divBilinForm_flip :
    hDivKer mu Ω = LinearMap.ker (divBilinForm mu Ω).flip.toLinearMap := by
  ext u
  rw [mem_hDivKer_iff, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · ext p
    simp [hu]
  · have h0 := DFunLike.congr_fun hu (SobolevDiv.HDiv.div u)
    simpa using h0

/-- On `(hDivKer mu Ω)ᗮ`, a vector field vanishes if and only if its weak divergence vanishes. -/
@[simp, grind =]
theorem HDiv.div_coe_eq_zero_iff {u : (hDivKer mu Ω)ᗮ} :
    SobolevDiv.HDiv.div u.1 = 0 ↔ u = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hmem : u.1 ∈ hDivKer mu Ω := mem_hDivKer_iff.mpr h0
  exact Subtype.ext (inner_self_eq_zero.mp (u.2 u.1 hmem))

theorem hDivReducedNorm_nonneg (u : HDiv mu Ω) : 0 ≤ hDivReducedNorm u :=
  norm_nonneg _

theorem hDivReducedNorm_add_le (u v : HDiv mu Ω) :
    hDivReducedNorm (u + v) ≤ hDivReducedNorm u + hDivReducedNorm v := by
  simpa only [hDivReducedNorm_def, map_add] using
    norm_add_le (SobolevDiv.HDiv.div u) (SobolevDiv.HDiv.div v)

/-- The reduced divergence seminorm is dominated by the full `H(div; Ω)` graph norm. -/
theorem hDivReducedNorm_le_norm (u : HDiv mu Ω) : hDivReducedNorm u ≤ ‖u‖ :=
  SobolevDiv.HDiv.norm_div_le u

/-- `hDivReducedNorm u` vanishes if and only if `u` belongs to `hDivKer mu Ω = ker(div)`. -/
@[simp, grind =]
theorem hDivReducedNorm_eq_zero_iff {u : HDiv mu Ω} :
    hDivReducedNorm u = 0 ↔ u ∈ hDivKer mu Ω := by
  rw [hDivReducedNorm_def, norm_eq_zero, mem_hDivKer_iff]

/-- `hDivReducedNorm u` is strictly positive if and only if `u ∉ hDivKer mu Ω`. -/
theorem hDivReducedNorm_pos_iff {u : HDiv mu Ω} :
    0 < hDivReducedNorm u ↔ u ∉ hDivKer mu Ω := by
  rw [hDivReducedNorm_def, norm_pos_iff, mem_hDivKer_iff]

/-- **Continuous Cauchy–Schwarz upper bound.** For all `p ∈ L^2(Ω)` and `u ∈ H(div; Ω)`,
`b(p, u) ≤ ‖p‖_{L^2(Ω)} ‖u‖_{K^⊥}`. -/
theorem divBilinForm_le_norm_mul_hDivReducedNorm
    (p : Lp ℝ 2 (mu.restrict (Ω : Set E))) (u : HDiv mu Ω) :
    divBilinForm mu Ω p u ≤ ‖p‖ * hDivReducedNorm u :=
  real_inner_le_norm p (SobolevDiv.HDiv.div u)

/-- Two-sided Cauchy–Schwarz bound `|b(p, u)| ≤ ‖p‖_{L^2(Ω)} ‖u‖_{K^⊥}`. -/
theorem abs_divBilinForm_le_norm_mul_hDivReducedNorm
    (p : Lp ℝ 2 (mu.restrict (Ω : Set E))) (u : HDiv mu Ω) :
    |divBilinForm mu Ω p u| ≤ ‖p‖ * hDivReducedNorm u :=
  abs_real_inner_le_norm p (SobolevDiv.HDiv.div u)

/-- Normalized Rayleigh quotient form of the continuous Cauchy–Schwarz bound: for `p ≠ 0` and
`u ∉ ker(div)`, `b(p, u) / (‖u‖_{K^⊥} ‖p‖_{L^2(Ω)}) ≤ 1`, with the intermediate Cauchy–Schwarz
majorant `(‖div u‖_{L^2(Ω)} ‖p‖_{L^2(Ω)}) / (‖u‖_{K^⊥} ‖p‖_{L^2(Ω)})` equal to `1`. -/
theorem divBilinForm_div_le_one {p : Lp ℝ 2 (mu.restrict (Ω : Set E))} {u : HDiv mu Ω}
    (hp : p ≠ 0) (hu : u ∉ hDivKer mu Ω) :
    divBilinForm mu Ω p u / (hDivReducedNorm u * ‖p‖) ≤
        (‖SobolevDiv.HDiv.div u‖ * ‖p‖) / (hDivReducedNorm u * ‖p‖) ∧
      (‖SobolevDiv.HDiv.div u‖ * ‖p‖) / (hDivReducedNorm u * ‖p‖) = 1 := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hu_pos : 0 < hDivReducedNorm u := hDivReducedNorm_pos_iff.mpr hu
  have hden_pos : 0 < hDivReducedNorm u * ‖p‖ := mul_pos hu_pos hp_pos
  refine ⟨div_le_div_of_nonneg_right ?_ hden_pos.le, ?_⟩
  · rw [mul_comm]
    exact divBilinForm_le_norm_mul_hDivReducedNorm p u
  · rw [hDivReducedNorm_def]
    exact div_self hden_pos.ne'

end DivBilinAndReducedNorm

/-! ### 2. Surjectivity of Weak Divergence and Exact Continuous Inf–Sup Constant `β = 1` -/

section SurjectivityAndExactInfSup

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (d + 1)))}

section SlabSurjectivity

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **Surjectivity of weak divergence on slab-bounded open sets with Poincaré bound.** If
`Ω ⊆ ℝ^{d+1}` lies in a slab `{x | x i ∈ [a, b]}`, every `p ∈ L^2(Ω)` is the weak divergence of an
element `u ∈ H(div; Ω)` satisfying `‖HDiv.field u‖ ≤ (1 + max(b - a, 0)) ‖p‖` and
`‖u‖_{H(div; Ω)} ≤ √(1 + (1 + max(b - a, 0))^2) ‖p‖`. -/
theorem HDiv.exists_div_eq_of_subset_slab {i : Fin (d + 1)} {a b : ℝ}
    (hΩ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), x i ∈ Icc a b)
    (p : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict Ω)) :
    ∃ u : HDiv volume Ω,
      SobolevDiv.HDiv.div u = p ∧
        ‖SobolevDiv.HDiv.field u‖ ≤ (1 + max (b - a) 0) * ‖p‖ ∧
        ‖u‖ ≤ Real.sqrt (1 + (1 + max (b - a) 0) ^ 2) * ‖p‖ := by
  let T : StrongDual ℝ (W1p0 volume Ω 2) :=
    -(innerSL ℝ p).comp (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2))
  have hT_norm : ‖T‖ ≤ ‖p‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun v ↦ ?_
    simp only [T, neg_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, norm_neg, Real.norm_eq_abs]
    calc |⟪p, W1p0.valueL v⟫_ℝ|
        ≤ ‖p‖ * ‖W1p0.valueL v‖ := abs_real_inner_le_norm p (W1p0.valueL v)
      _ ≤ ‖p‖ * ‖v‖ := by
          gcongr
          rw [W1p0.valueL_apply, ← Submodule.norm_coe]
          exact W1p.norm_value_le (v : W1p volume Ω 2)
  obtain ⟨G, hG_repr, hG_norm⟩ := W1p0.exists_pure_divergence_eq_of_subset_slab
    hΩ (p := 2) (q := 2) (by norm_num) (by simp) T
  have hmem : ∀ φ : 𝓓(Ω, ℝ),
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ⟪G x, _root_.gradient (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x⟫_ℝ ∂volume) +
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), p x * φ x ∂volume = 0 := by
    intro φ
    let v : W1p0 volume Ω 2 :=
      ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hv := hG_repr v
    have hTv : T v = -⟪testFunctionLp (mu := volume) 2 φ, p⟫_ℝ := by
      simp only [T, v, neg_apply, ContinuousLinearMap.comp_apply,
        W1p0.valueL_apply, W1p.value_ofTestFunctionₗ, innerSL_apply_apply, real_inner_comm]
    have hGv : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        ⟪G x, _root_.gradient (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) x⟫_ℝ ∂volume =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))),
          ⟪G x, W1p.gradient (v : W1p volume Ω 2) x⟫_ℝ ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      simp [v, W1p.gradient_ofTestFunctionₗ, hx]
    have hpv : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))), p x * φ x ∂volume =
        ⟪testFunctionLp (mu := volume) 2 φ, p⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
      simp [hx, RCLike.inner_apply]
    linarith [hv, hTv, hGv, hpv]
  let u : HDiv volume Ω := SobolevDiv.HDiv.mkOfTest G p hmem
  have hfield_le : ‖SobolevDiv.HDiv.field u‖ ≤ (1 + max (b - a) 0) * ‖p‖ := by
    rw [SobolevDiv.HDiv.field_mkOfTest]
    exact hG_norm.trans (mul_le_mul_of_nonneg_left hT_norm (by positivity))
  refine ⟨u, SobolevDiv.HDiv.div_mkOfTest G p hmem, hfield_le, ?_⟩
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt (1 + (1 + max (b - a) 0) ^ 2) * ‖p‖) ^ 2 := by
    rw [SobolevDiv.HDiv.norm_sq_eq, SobolevDiv.HDiv.div_mkOfTest,
      mul_pow, Real.sq_sqrt (by positivity)]
    have hG_sq : ‖SobolevDiv.HDiv.field u‖ ^ 2 ≤ ((1 + max (b - a) 0) * ‖p‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hfield_le 2
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

end SlabSurjectivity

private lemma exists_subset_slab_of_isBounded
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

private lemma exists_kerOrth_div_eq_of_exists_div_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
    {Ω' : Opens E} {C : ℝ}
    (hex : ∀ p : Lp ℝ 2 (mu.restrict (Ω' : Set E)),
      ∃ w : HDiv mu Ω', SobolevDiv.HDiv.div w = p ∧ ‖w‖ ≤ C * ‖p‖)
    (p : Lp ℝ 2 (mu.restrict (Ω' : Set E))) :
    ∃ u : HDiv mu Ω', u ∈ (hDivKer mu Ω')ᗮ ∧ SobolevDiv.HDiv.div u = p ∧ ‖u‖ ≤ C * ‖p‖ := by
  let K : Submodule ℝ (HDiv mu Ω') := hDivKer mu Ω'
  have hK_closed : IsClosed (K : Set (HDiv mu Ω')) :=
    isClosed_eq (SobolevDiv.HDiv.divL (mu := mu) (Ω := Ω')).continuous continuous_const
  have : CompleteSpace K := hK_closed.completeSpace_coe
  obtain ⟨w, hw_div, hw_norm⟩ := hex p
  let u : HDiv mu Ω' := w - K.starProjection w
  have hu_mem : u ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal w
  have hproj_div : SobolevDiv.HDiv.div (K.starProjection w) = 0 :=
    mem_hDivKer_iff.mp (K.starProjection_apply_mem w)
  have hu_div : SobolevDiv.HDiv.div u = p := by
    simp only [u, map_sub, hproj_div, sub_zero, hw_div]
  have hu_norm : ‖u‖ ≤ C * ‖p‖ := by
    have hu_eq : u = Kᗮ.starProjection w := by
      simp [u, Submodule.starProjection_orthogonal]
    rw [hu_eq]
    exact ((Kᗮ.starProjection).le_opNorm w).trans
      (mul_le_of_le_one_left (norm_nonneg w) Kᗮ.starProjection_norm_le |>.trans hw_norm)
  exact ⟨u, hu_mem, hu_div, hu_norm⟩

/-- **Surjectivity of weak divergence on bounded open domains in `ℝ^{d+1}` with orthogonal right
inverse.** For any bounded open set `Ω ⊆ ℝ^{d+1}`, every `p ∈ L^2(Ω)` admits
`u ∈ (hDivKer volume Ω)ᗮ` with `HDiv.div u = p`. -/
theorem HDiv.exists_div_eq_of_isBounded
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (p : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict Ω)) :
    ∃ u : HDiv (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω,
      u ∈ (hDivKer (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω)ᗮ ∧
        SobolevDiv.HDiv.div u = p := by
  obtain ⟨R, _, hslab⟩ := exists_subset_slab_of_isBounded (d := d) (Ω := Ω) hΩ
  obtain ⟨u, hu_mem, hu_div, _⟩ := exists_kerOrth_div_eq_of_exists_div_eq
    (fun q ↦ (HDiv.exists_div_eq_of_subset_slab (i := 0) (a := -R) (b := R) hslab q).elim
      fun w hw ↦ ⟨w, hw.1, hw.2.2⟩) p
  exact ⟨u, hu_mem, hu_div⟩

/-- On any bounded open set `Ω ⊆ ℝ^{d+1}`, `HDiv.divL : H(div; Ω) →L[ℝ] L^2(Ω)` is surjective. -/
theorem HDiv.divL_surjective_of_isBounded
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    Function.Surjective
      (SobolevDiv.HDiv.divL
        (mu := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))) (Ω := Ω)) := by
  intro p
  obtain ⟨u, _, hu⟩ := HDiv.exists_div_eq_of_isBounded hΩ p
  exact ⟨u, hu⟩

/-- **Isometric divergence equivalence `(K^⊥, ‖·‖_{K^⊥}) ≃ₗᵢ[ℝ] L^2(Ω)`.** On any bounded open set
`Ω ⊆ ℝ^{d+1}`, the weak divergence induces a linear isometry equivalence between
`HDivKerOrthReduced volume Ω` and `Lp ℝ 2 (volume.restrict Ω)`. -/
@[expose] def HDivKerOrthReduced.divEquivOfIsBounded
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    HDivKerOrthReduced (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω ≃ₗᵢ[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict Ω) :=
  LinearIsometryEquiv.ofSurjective
    (HDivKerOrthReduced.divₗᵢ
      (mu := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))) (Ω := Ω))
    fun p ↦ by
      obtain ⟨u, hu_mem, hu⟩ := HDiv.exists_div_eq_of_isBounded hΩ p
      exact ⟨⟨⟨u, hu_mem⟩⟩, hu⟩

@[simp, grind =]
theorem HDivKerOrthReduced.divEquivOfIsBounded_apply
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (u : HDivKerOrthReduced (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω) :
    HDivKerOrthReduced.divEquivOfIsBounded hΩ u = SobolevDiv.HDiv.div u.toKerOrth.1 :=
  rfl

@[simp, grind =]
theorem HDiv.div_divEquivOfIsBounded_symm
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (p : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict Ω)) :
    SobolevDiv.HDiv.div ((HDivKerOrthReduced.divEquivOfIsBounded hΩ).symm p).toKerOrth.1 = p :=
  (HDivKerOrthReduced.divEquivOfIsBounded hΩ).apply_symm_apply p

section GeneralSurjectiveDiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {Ω' : Opens E}

private lemma sSup_image_univ_eq_one {α : Type*} (f : α → ℝ) (a₀ : α)
    (hle : ∀ a, f a ≤ 1) (heq : f a₀ = 1) :
    sSup (f '' Set.univ) = 1 := by
  apply le_antisymm
  · refine csSup_le ⟨f a₀, a₀, Set.mem_univ _, rfl⟩ ?_
    rintro _ ⟨a, -, rfl⟩
    exact hle a
  · refine le_csSup_of_le ⟨1, by rintro _ ⟨a, -, rfl⟩; exact hle a⟩ ⟨a₀, Set.mem_univ _, rfl⟩ ?_
    exact heq.ge

private lemma sInf_image_univ_const {α : Type*} [Nonempty α] (g : α → ℝ) (hg : ∀ a, g a = 1) :
    sInf (g '' Set.univ) = 1 := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hconst : g '' Set.univ = {1} := by
    ext r
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, hr⟩ ↦ hr ▸ hg a, fun hr ↦ ⟨a₀, hr ▸ hg a₀⟩⟩
  rw [hconst, csInf_singleton]

private lemma norm_divReducedBilinForm_apply_of_surj
    (hsurj : Function.Surjective (HDivKerOrthReduced.divₗᵢ (mu := mu) (Ω := Ω')))
    (p : Lp ℝ 2 (mu.restrict (Ω' : Set E))) :
    ‖divReducedBilinForm mu Ω' p‖ = ‖p‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg p) fun u ↦ ?_
    rw [divReducedBilinForm_apply, Real.norm_eq_abs]
    exact abs_divBilinForm_le_norm_mul_hDivReducedNorm p u.toKerOrth.1
  · rcases eq_or_ne p 0 with rfl | hp
    · simp
    · let e := LinearIsometryEquiv.ofSurjective
        (HDivKerOrthReduced.divₗᵢ (mu := mu) (Ω := Ω')) hsurj
      let u_star := e.symm p
      have hu_div : SobolevDiv.HDiv.div u_star.toKerOrth.1 = p := e.apply_symm_apply p
      have hu_norm : ‖u_star‖ = ‖p‖ := e.symm.norm_map p
      have hval : divReducedBilinForm mu Ω' p u_star = ‖p‖ ^ 2 := by
        rw [divReducedBilinForm_apply, divBilinForm_apply, hu_div, real_inner_self_eq_norm_sq]
      have hle := (divReducedBilinForm mu Ω' p).le_opNorm u_star
      rw [hval, Real.norm_of_nonneg (sq_nonneg ‖p‖), hu_norm, sq] at hle
      exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hp)

private lemma divReducedBilinForm_infSupConstant_eq_one_of_surj
    (hnt : Nontrivial (Lp ℝ 2 (mu.restrict (Ω' : Set E))))
    (hsurj : Function.Surjective (HDivKerOrthReduced.divₗᵢ (mu := mu) (Ω := Ω'))) :
    (divReducedBilinForm mu Ω').infSupConstant = 1 := by
  apply le_antisymm
  · obtain ⟨p₀, hp₀⟩ := exists_ne (0 : Lp ℝ 2 (mu.restrict (Ω' : Set E)))
    rw [ContinuousLinearMap.infSupConstant_def]
    refine csInf_le_of_le ⟨0, by rintro _ ⟨p, -, rfl⟩; positivity⟩
      ⟨⟨p₀, hp₀⟩, Set.mem_univ _, rfl⟩ ?_
    dsimp only
    rw [norm_divReducedBilinForm_apply_of_surj hsurj p₀, div_self (norm_ne_zero_iff.mpr hp₀)]
  · rw [ContinuousLinearMap.le_infSupConstant_iff]
    intro p
    rw [one_mul, norm_divReducedBilinForm_apply_of_surj hsurj p]

private lemma divReducedBilinForm_satisfiesInfSupWith_one_of_surj
    (hsurj : Function.Surjective (HDivKerOrthReduced.divₗᵢ (mu := mu) (Ω := Ω'))) :
    (divReducedBilinForm mu Ω').SatisfiesInfSupWith 1 ∧
      (divReducedBilinForm mu Ω').IsAdjointNondegenerate := by
  refine ⟨ContinuousLinearMap.satisfiesInfSupWith_iff.mpr
    ⟨one_pos, fun p ↦ by rw [one_mul, norm_divReducedBilinForm_apply_of_surj hsurj p]⟩, ?_⟩
  rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
  intro u hu
  have hdiv0 : SobolevDiv.HDiv.div u.toKerOrth.1 = 0 :=
    inner_self_eq_zero.mp (hu (SobolevDiv.HDiv.div u.toKerOrth.1))
  ext1
  exact HDiv.div_coe_eq_zero_iff.mp hdiv0

private lemma sSup_divBilinForm_kerOrth_eq_one_of_surj
    (hsurj : Function.Surjective (HDivKerOrthReduced.divₗᵢ (mu := mu) (Ω := Ω')))
    {p : Lp ℝ 2 (mu.restrict (Ω' : Set E))} (hp : p ≠ 0) :
    sSup ((fun u : {u : (hDivKer mu Ω')ᗮ // u ≠ 0} ↦
      divBilinForm mu Ω' p u.1.1 / (hDivReducedNorm u.1.1 * ‖p‖)) '' Set.univ) = 1 := by
  obtain ⟨u_red, hu_div0⟩ := hsurj p
  have hu_div : SobolevDiv.HDiv.div u_red.toKerOrth.1 = p := by
    simpa only [HDivKerOrthReduced.divₗᵢ_apply] using hu_div0
  let u_star : (hDivKer mu Ω')ᗮ := u_red.toKerOrth
  have hu_ne : u_star ≠ 0 := fun h0 ↦ hp (by
    have h0' : SobolevDiv.HDiv.div u_star.1 = 0 := by simp [h0]
    exact hu_div.symm.trans h0')
  refine sSup_image_univ_eq_one _ ⟨u_star, hu_ne⟩ (fun u ↦ ?_) ?_
  · have hu_not_ker : u.1.1 ∉ hDivKer mu Ω' := fun hker ↦
      u.2 (HDiv.div_coe_eq_zero_iff.mp hker)
    exact (divBilinForm_div_le_one hp hu_not_ker).1.trans_eq
      (divBilinForm_div_le_one hp hu_not_ker).2
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    rw [divBilinForm_apply, hDivReducedNorm_def]
    change ⟪p, SobolevDiv.HDiv.div u_red.toKerOrth.1⟫_ℝ /
      (‖SobolevDiv.HDiv.div u_red.toKerOrth.1‖ * ‖p‖) = 1
    rw [hu_div, real_inner_self_eq_norm_sq, sq]
    exact div_self (mul_pos hp_pos hp_pos).ne'

private lemma sInf_sSup_divBilinForm_notMem_ker_eq_one_of_surj
    (hnt : Nontrivial (Lp ℝ 2 (mu.restrict (Ω' : Set E))))
    (hsurj : Function.Surjective (HDivKerOrthReduced.divₗᵢ (mu := mu) (Ω := Ω'))) :
    sInf ((fun p : {p : Lp ℝ 2 (mu.restrict (Ω' : Set E)) // p ≠ 0} ↦
      sSup ((fun u : {u : HDiv mu Ω' // u ∉ hDivKer mu Ω'} ↦
        divBilinForm mu Ω' p.1 u.1 /
          (hDivReducedNorm u.1 * ‖p.1‖)) '' Set.univ)) '' Set.univ) = 1 := by
  obtain ⟨p₀, hp₀⟩ := exists_ne (0 : Lp ℝ 2 (mu.restrict (Ω' : Set E)))
  have : Nonempty {p : Lp ℝ 2 (mu.restrict (Ω' : Set E)) // p ≠ 0} := ⟨⟨p₀, hp₀⟩⟩
  refine sInf_image_univ_const _ fun p ↦ ?_
  obtain ⟨u_red, hu_div0⟩ := hsurj p.1
  have hu_div : SobolevDiv.HDiv.div u_red.toKerOrth.1 = p.1 := by
    simpa only [HDivKerOrthReduced.divₗᵢ_apply] using hu_div0
  let u_star : HDiv mu Ω' := u_red.toKerOrth.1
  have hu_not_ker : u_star ∉ hDivKer mu Ω' := by
    rw [mem_hDivKer_iff, hu_div]
    exact p.2
  refine sSup_image_univ_eq_one _ ⟨u_star, hu_not_ker⟩ (fun u ↦ ?_) ?_
  · exact (divBilinForm_div_le_one p.2 u.2).1.trans_eq (divBilinForm_div_le_one p.2 u.2).2
  · have hp_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr p.2
    rw [divBilinForm_apply, hDivReducedNorm_def]
    change ⟪p.1, SobolevDiv.HDiv.div u_red.toKerOrth.1⟫_ℝ /
      (‖SobolevDiv.HDiv.div u_red.toKerOrth.1‖ * ‖p.1‖) = 1
    rw [hu_div, real_inner_self_eq_norm_sq, sq]
    exact div_self (mul_pos hp_pos hp_pos).ne'

end GeneralSurjectiveDiv

/-- Dual-norm isometry of `divReducedBilinForm` on bounded open domains `Ω ⊆ ℝ^{d+1}`: for every
`p ∈ L^2(Ω)`, `‖divReducedBilinForm volume Ω p‖ = ‖p‖_{L^2(Ω)}`. -/
theorem norm_divReducedBilinForm_apply
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (p : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict Ω)) :
    ‖divReducedBilinForm (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω p‖ = ‖p‖ :=
  norm_divReducedBilinForm_apply_of_surj (HDivKerOrthReduced.divEquivOfIsBounded hΩ).surjective p

private lemma nontrivial_lp_two_of_nonempty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure] {U : Opens E} (hU : (U : Set E).Nonempty) :
    Nontrivial (Lp ℝ 2 (mu.restrict (U : Set E))) := by
  obtain ⟨w, hw⟩ := W1p0.exists_value_ne_zero (mu := mu) (Omega := U) (p := 2) hU
  exact ⟨⟨W1p.value (w : W1p mu U 2), 0, hw⟩⟩

/-- **Exact continuous inf–sup constant `β = 1` on `(ker div)ᗮ` (`infSupConstant` form).** On every
nonempty bounded open domain `Ω ⊂ ℝ^{d+1}` (independent of domain size and shape), the reduced-norm
divergence bilinear form `divReducedBilinForm volume Ω` has exact trial inf–sup constant `1`. -/
theorem divReducedBilinForm_infSupConstant_eq_one
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    (divReducedBilinForm
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω).infSupConstant = 1 :=
  divReducedBilinForm_infSupConstant_eq_one_of_surj
    (nontrivial_lp_two_of_nonempty _ hΩ_ne)
    (HDivKerOrthReduced.divEquivOfIsBounded hΩ).surjective

/-- On any bounded open domain `Ω ⊂ ℝ^{d+1}`, `divReducedBilinForm volume Ω` satisfies the trial
inf–sup condition with constant `1` and is adjoint-nondegenerate. -/
theorem divReducedBilinForm_satisfiesInfSupWith_one
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    (divReducedBilinForm
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω).SatisfiesInfSupWith 1 ∧
      (divReducedBilinForm
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω).IsAdjointNondegenerate :=
  divReducedBilinForm_satisfiesInfSupWith_one_of_surj
    (HDivKerOrthReduced.divEquivOfIsBounded hΩ).surjective

/-- Inner supremum identity: for any bounded open `Ω ⊂ ℝ^{d+1}` and nonzero `p ∈ L^2(Ω)`, the
supremum of `b(p, u) / (‖u‖_{K^⊥} ‖p‖_{L^2(Ω)})` over nonzero `u ∈ (hDivKer volume Ω)ᗮ` equals `1`.
-/
theorem sSup_divBilinForm_kerOrth_eq_one
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {p : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict Ω)} (hp : p ≠ 0) :
    sSup ((fun u : {u : (hDivKer (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω)ᗮ //
          u ≠ 0} ↦
        divBilinForm (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω p u.1.1 /
          (hDivReducedNorm u.1.1 * ‖p‖)) '' Set.univ) = 1 :=
  sSup_divBilinForm_kerOrth_eq_one_of_surj
    (HDivKerOrthReduced.divEquivOfIsBounded hΩ).surjective hp

/-- **Exact Rayleigh–Babuška quotient equality `β = 1` over `(ker div)ᗮ \ {0}`.** On every
nonempty bounded open domain `Ω ⊂ ℝ^{d+1}`, the inf–sup quotient of `b(p, u) = (p, div u)` over
`p ∈ L^2(Ω) \ {0}` and `u ∈ (hDivKer volume Ω)ᗮ \ {0}` with the reduced norm `‖u‖_{K^⊥}` equals
`1`, independent of the size and shape of `Ω`. -/
theorem sInf_sSup_divBilinForm_kerOrth_eq_one
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    sInf ((fun p : {p : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict Ω) //
        p ≠ 0} ↦
      sSup ((fun u : {u : (hDivKer (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω)ᗮ //
          u ≠ 0} ↦
        divBilinForm (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω p.1 u.1.1 /
          (hDivReducedNorm u.1.1 * ‖p.1‖)) '' Set.univ)) '' Set.univ) = 1 := by
  have : Nonempty {p : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict Ω) //
      p ≠ 0} :=
    let ⟨p₀, hp₀⟩ := @exists_ne _ (nontrivial_lp_two_of_nonempty
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) hΩ_ne) 0
    ⟨⟨p₀, hp₀⟩⟩
  exact sInf_image_univ_const _ fun p ↦ sSup_divBilinForm_kerOrth_eq_one hΩ p.2

/-- **Exact Rayleigh–Babuška quotient equality `β = 1` over `H(div; Ω) \ ker(div)`.** On every
nonempty bounded open domain `Ω ⊂ ℝ^{d+1}`, the inf–sup quotient of `b(p, u) = (p, div u)` over
`p ∈ L^2(Ω) \ {0}` and `u ∉ hDivKer volume Ω` with the reduced norm `‖u‖_{K^⊥}` also equals `1`. -/
theorem sInf_sSup_divBilinForm_notMem_ker_eq_one
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    sInf ((fun p : {p : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict Ω) //
        p ≠ 0} ↦
      sSup ((fun u : {u : HDiv (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω //
          u ∉ hDivKer (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω} ↦
        divBilinForm (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) Ω p.1 u.1 /
          (hDivReducedNorm u.1 * ‖p.1‖)) '' Set.univ)) '' Set.univ) = 1 :=
  sInf_sSup_divBilinForm_notMem_ker_eq_one_of_surj
    (nontrivial_lp_two_of_nonempty _ hΩ_ne)
    (HDivKerOrthReduced.divEquivOfIsBounded hΩ).surjective

/-- **Planar continuous inf–sup constant `β = 1` on `Ω ⊂ ℝ²`** (Section 2, line 236:
*"Let `Ω ⊂ ℝ²` be an open, bounded domain"*). On every nonempty bounded open domain
`Ω ⊂ ℝ²`, the reduced-norm continuous inf–sup constant of `b(p, u) = (p, div u)` equals `1`. -/
theorem sInf_sSup_divBilinForm_kerOrth_planar_eq_one
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    sInf ((fun p : {p : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict Ω) //
        p ≠ 0} ↦
      sSup ((fun u : {u : (hDivKer (volume : Measure (EuclideanSpace ℝ (Fin 2))) Ω)ᗮ //
          u ≠ 0} ↦
        divBilinForm (volume : Measure (EuclideanSpace ℝ (Fin 2))) Ω p.1 u.1.1 /
          (hDivReducedNorm u.1.1 * ‖p.1‖)) '' Set.univ)) '' Set.univ) = 1 :=
  sInf_sSup_divBilinForm_kerOrth_eq_one (d := 1) hΩ_ne hΩ

end SurjectivityAndExactInfSup

end Papers.arxiv_2105_10673
