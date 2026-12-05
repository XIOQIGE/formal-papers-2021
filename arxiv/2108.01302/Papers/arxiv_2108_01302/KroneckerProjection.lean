module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01302.MeanErgodic

import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Properties of the Almost-Periodic Projection and Action Eigenvalue Subgroups

Formalization of the positivity, `[0, 1]`-preservation, and integral-preservation properties of
the orthogonal projection `almostPeriodicProjection` onto `almostPeriodicSubspace`, together with
ergodic action eigenvalues, simplicity of eigenspaces, the point-spectrum subgroup, and countable
eigenvalue-subgroup approximation for countable families in `almostPeriodicSubspace`, supporting
Section 3.5 of John T. Griesmer, *Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, lines 498–505).

## Main declarations

- **Positivity, `[0, 1]`-preservation, and integral preservation**:
  `integral_almostPeriodicProjection`, `almostPeriodicProjection_star`,
  `almostPeriodicProjection_im_ae_eq_zero`, `almostPeriodicProjection_nonneg_ae`,
  `almostPeriodicProjection_le_one_ae`, `almostPeriodicProjection_mem_Icc_ae`,
  `ofRealIccLp`, `ofRealIccLp_def`, `ofRealIccLp_coeFn`, `ofRealIccLp_eq_of_ae_eq`,
  `exists_measurable_almostPeriodicProj_real`.
- **Ergodic eigenvalues and countable eigenvalue subgroups**:
  `HasActionEigenvalue`, `hasActionEigenvalue_def`, `hasActionEigenvalue_iff`,
  `inner_eq_zero_of_isActionEigenfunction_ne`, `exists_ae_eq_const_of_vadd_ae_eq`,
  `ae_norm_eq_norm_of_isActionEigenfunction`, `ae_norm_eq_const_of_isActionEigenfunction`,
  `memLp_top_of_isActionEigenfunction`, `ae_eq_smul_of_isActionEigenfunction`,
  `isActionEigenfunction_mulLpTop`, `hasActionEigenvalue_one`, `hasActionEigenvalue_mul`,
  `hasActionEigenvalue_inv`, `actionEigenvalueSubgroup`, `actionEigenvalueSubgroup_def`,
  `mem_actionEigenvalueSubgroup_iff`, `subgroupAPSubspace`, `subgroupAPSubspace_def`,
  `isClosed_subgroupAPSubspace`, `mem_subgroupAPSubspace_of_isActionEigenfunction`,
  `subgroupAPSubspace_mono`, `subgroupAPSubspace_le_almostPeriodicSubspace`,
  `subgroupAPSubspace_actionEigenvalueSubgroup_eq`,
  `exists_countable_subgroup_mem_subgroupAPSubspace`.

## Source correspondence

In `BohrNhoodsGeneralDiffs.tex`:

- Section 3.5 projection properties (lines 498–505):
  `integral_almostPeriodicProjection`, `almostPeriodicProjection_nonneg_ae`,
  `almostPeriodicProjection_le_one_ae`, `almostPeriodicProjection_mem_Icc_ae`,
  `exists_measurable_almostPeriodicProj_real`.
- Ergodic point spectrum and countable-spectrum reduction supporting Section 3.5:
  `HasActionEigenvalue`, `ae_norm_eq_const_of_isActionEigenfunction`,
  `ae_eq_smul_of_isActionEigenfunction`, `actionEigenvalueSubgroup`, `subgroupAPSubspace`,
  `exists_countable_subgroup_mem_subgroupAPSubspace`.
-/

public section

open Filter Finset Function MeasureTheory Polynomial Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2108_01302

/-! ### 1. Positivity, `[0, 1]` Preservation, and Integral Preservation -/

section ProjectionProperties

variable {G X : Type*} [AddCommGroup G] [MeasurableSpace X]

private lemma inner_const_one_left {μ : Measure X} [IsFiniteMeasure μ] (f : Lp ℂ 2 μ) :
    ⟪Lp.const 2 μ (1 : ℂ), f⟫_ℂ = ∫ x, (f : X → ℂ) x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ)] with x hx
  rw [hx, Function.const_apply, RCLike.inner_apply, map_one, mul_one]

/-- **Integral preservation** (Section 3.5): on a finite measure space, the almost-periodic
projection preserves integrals. -/
theorem integral_almostPeriodicProjection (μ : Measure X) [IsFiniteMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] (f : Lp ℂ 2 μ) :
    ∫ x, (almostPeriodicProjection G X μ f : X → ℂ) x ∂μ = ∫ x, (f : X → ℂ) x ∂μ := by
  rw [← inner_const_one_left, ← inner_const_one_left]
  have horth : ⟪Lp.const 2 μ (1 : ℂ), f - almostPeriodicProjection G X μ f⟫_ℂ = 0 :=
    (mem_weakMixingSubspace_iff.mp (sub_almostPeriodicProjection_mem_weakMixingSubspace μ f))
      (Lp.const 2 μ (1 : ℂ)) (const_mem_almostPeriodicSubspace μ 1)
  rw [inner_sub_right, sub_eq_zero] at horth
  exact horth.symm

/-- `almostPeriodicProjection` commutes with pointwise complex conjugation `star`. -/
theorem almostPeriodicProjection_star (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] (f : Lp ℂ 2 μ) :
    almostPeriodicProjection G X μ (star f) = star (almostPeriodicProjection G X μ f) := by
  have hmem : star (almostPeriodicProjection G X μ f) ∈ almostPeriodicSubspace G X μ :=
    star_mem_almostPeriodicSubspace (G := G) (almostPeriodicProjection_mem μ f)
  have horth : star f - star (almostPeriodicProjection G X μ f) ∈
      (almostPeriodicSubspace G X μ)ᗮ := by
    rw [← star_sub, ← weakMixingSubspace_def]
    exact star_mem_weakMixingSubspace (G := G)
      (sub_almostPeriodicProjection_mem_weakMixingSubspace μ f)
  conv_lhs => rw [almostPeriodicProjection_def]
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth

/-- `almostPeriodicProjection` preserves real-valued functions (functions with imaginary part `0`
almost everywhere). -/
theorem almostPeriodicProjection_im_ae_eq_zero (μ : Measure X) [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {f : Lp ℂ 2 μ}
    (hf : ∀ᵐ x ∂μ, ((f : X → ℂ) x).im = 0) :
    ∀ᵐ x ∂μ, ((almostPeriodicProjection G X μ f : X → ℂ) x).im = 0 := by
  have hstar_f : star f = f := Lp.ext <| by
    filter_upwards [Lp.coeFn_star f, hf] with x hx him
    rw [hx, Pi.star_apply, RCLike.star_def]
    exact Complex.conj_eq_iff_im.mpr him
  have hstar_p : star (almostPeriodicProjection G X μ f) = almostPeriodicProjection G X μ f := by
    rw [← almostPeriodicProjection_star, hstar_f]
  filter_upwards [Lp.coeFn_star (almostPeriodicProjection G X μ f)] with x hx
  rw [hstar_p] at hx
  exact Complex.conj_eq_iff_im.mp (by simpa [Pi.star_apply, RCLike.star_def] using hx.symm)

private lemma pow_mem_almostPeriodicSubspace {μ : Measure X} [IsFiniteMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {q : Lp ℂ 2 μ}
    (hq_top : MemLp (q : X → ℂ) ⊤ μ) (hq_ap : q ∈ almostPeriodicSubspace G X μ) (n : ℕ) :
    ∃ qn : Lp ℂ 2 μ, qn ∈ almostPeriodicSubspace G X μ ∧ MemLp (qn : X → ℂ) ⊤ μ ∧
      (qn : X → ℂ) =ᵐ[μ] fun x ↦ ((q : X → ℂ) x) ^ n := by
  induction n with
  | zero =>
    refine ⟨Lp.const 2 μ (1 : ℂ), const_mem_almostPeriodicSubspace μ 1, ?_, ?_⟩
    · exact (memLp_top_const (1 : ℂ)).ae_eq (Lp.coeFn_const 2 μ (1 : ℂ)).symm
    · filter_upwards [Lp.coeFn_const 2 μ (1 : ℂ)] with x hx
      rw [hx]; simp
  | succ k ih =>
    rcases ih with ⟨qk, hqk_ap, hqk_top, hqk_ae⟩
    have hmul2 : MemLp (fun x ↦ (q : X → ℂ) x * (qk : X → ℂ) x) 2 μ :=
      memLp_two_mul_top hq_top (Lp.memLp qk)
    let w : Lp ℂ 2 μ := hmul2.toLp (fun x ↦ (q : X → ℂ) x * (qk : X → ℂ) x)
    have hw_ap : w ∈ almostPeriodicSubspace G X μ :=
      mul_mem_almostPeriodicSubspace_of_memLp_top hq_top hq_ap hqk_ap hmul2
    have hw_top : MemLp (w : X → ℂ) ⊤ μ :=
      (hq_top.mul hqk_top).ae_eq hmul2.coeFn_toLp.symm
    have hw_ae : (w : X → ℂ) =ᵐ[μ] fun x ↦ ((q : X → ℂ) x) ^ (k + 1) := by
      filter_upwards [hmul2.coeFn_toLp, hqk_ae] with x h1 h2
      rw [h1, h2, pow_succ']
    exact ⟨w, hw_ap, hw_top, hw_ae⟩

private lemma poly_eval_re_mem_almostPeriodicSubspace {μ : Measure X} [IsFiniteMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {q : Lp ℂ 2 μ}
    (hq_top : MemLp (q : X → ℂ) ⊤ μ) (hq_ap : q ∈ almostPeriodicSubspace G X μ)
    (hq_im : ∀ᵐ x ∂μ, ((q : X → ℂ) x).im = 0) (p : ℝ[X]) :
    ∃ u : Lp ℂ 2 μ, u ∈ almostPeriodicSubspace G X μ ∧
      (u : X → ℂ) =ᵐ[μ] fun x ↦ ((p.eval ((q : X → ℂ) x).re : ℝ) : ℂ) := by
  choose qpow hqpow_ap _ hqpow_ae using pow_mem_almostPeriodicSubspace hq_top hq_ap
  let u : Lp ℂ 2 μ := ∑ i ∈ p.support, (p.coeff i : ℂ) • qpow i
  have hu_ap : u ∈ almostPeriodicSubspace G X μ :=
    sum_mem fun i _ ↦ (almostPeriodicSubspace G X μ).smul_mem _ (hqpow_ap i)
  have hsum_ae : ∀ s : Finset ℕ,
      ((∑ i ∈ s, (p.coeff i : ℂ) • qpow i : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        fun x ↦ ∑ i ∈ s, (p.coeff i : ℂ) * ((q : X → ℂ) x) ^ i := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with _ hx using hx
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add ((p.coeff a : ℂ) • qpow a)
          (∑ i ∈ s, (p.coeff i : ℂ) • qpow i),
        Lp.coeFn_smul (p.coeff a : ℂ) (qpow a), hqpow_ae a, ih] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Finset.sum_insert ha]
  refine ⟨u, hu_ap, ?_⟩
  filter_upwards [hsum_ae p.support, hq_im] with x hsum him
  rw [hsum, Polynomial.eval_eq_sum, Polynomial.sum_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hq_re : (((q : X → ℂ) x).re : ℂ) = (q : X → ℂ) x := by
    apply Complex.ext <;> simp [him]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, hq_re]

private lemma memLp_negPart_re {μ : Measure X} (g : Lp ℂ 2 μ) :
    MemLp (fun x ↦ ((max (0 : ℝ) (-((g : X → ℂ) x).re) : ℝ) : ℂ)) 2 μ := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ((max (0 : ℝ) (-((g : X → ℂ) x).re) : ℝ) : ℂ)) μ := by
    have hcont : Continuous (fun z : ℂ ↦ ((max (0 : ℝ) (-z.re) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.max Complex.continuous_re.neg)
    exact hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)
  refine (Lp.memLp g).mono hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
  exact (max_le (abs_nonneg _) (by simpa using le_abs_self (-((g : X → ℂ) x).re))).trans
    (by simpa [abs_neg] using Complex.abs_re_le_norm ((g : X → ℂ) x))

private noncomputable def negPartReLp {μ : Measure X} (g : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_negPart_re g).toLp (fun x ↦ ((max (0 : ℝ) (-((g : X → ℂ) x).re) : ℝ) : ℂ))

private lemma negPartReLp_coeFn {μ : Measure X} (g : Lp ℂ 2 μ) :
    (negPartReLp g : X → ℂ) =ᵐ[μ] fun x ↦ ((max (0 : ℝ) (-((g : X → ℂ) x).re) : ℝ) : ℂ) :=
  (memLp_negPart_re g).coeFn_toLp

private lemma norm_negPartReLp_sub_le {μ : Measure X} (g₁ g₂ : Lp ℂ 2 μ) :
    ‖negPartReLp g₁ - negPartReLp g₂‖ ≤ ‖g₁ - g₂‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have hle : eLpNorm ((negPartReLp g₁ - negPartReLp g₂ : Lp ℂ 2 μ) : X → ℂ) 2 μ ≤
      eLpNorm ((g₁ - g₂ : Lp ℂ 2 μ) : X → ℂ) 2 μ := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Lp.coeFn_sub (negPartReLp g₁) (negPartReLp g₂), negPartReLp_coeFn g₁,
      negPartReLp_coeFn g₂, Lp.coeFn_sub g₁ g₂] with x hsub1 h1 h2 hsub2
    rw [hsub1, Pi.sub_apply, h1, h2, hsub2, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hlip : |max (0 : ℝ) (-((g₁ : X → ℂ) x).re) - max (0 : ℝ) (-((g₂ : X → ℂ) x).re)| ≤
        |((g₁ : X → ℂ) x).re - ((g₂ : X → ℂ) x).re| := by
      rw [max_comm 0, max_comm 0]
      have h1' := abs_max_sub_max_le_abs (-((g₁ : X → ℂ) x).re) (-((g₂ : X → ℂ) x).re) (0 : ℝ)
      rwa [show -((g₁ : X → ℂ) x).re - -((g₂ : X → ℂ) x).re =
        -(((g₁ : X → ℂ) x).re - ((g₂ : X → ℂ) x).re) by ring, abs_neg] at h1'
    exact hlip.trans (by simpa [Complex.sub_re] using
      Complex.abs_re_le_norm ((g₁ : X → ℂ) x - (g₂ : X → ℂ) x))
  exact (ENNReal.toReal_le_toReal (Lp.memLp _).eLpNorm_lt_top.ne
    (Lp.memLp _).eLpNorm_lt_top.ne).mpr hle

private lemma negPartReLp_mem_of_bounded {μ : Measure X} [IsFiniteMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {q : Lp ℂ 2 μ}
    (hq_top : MemLp (q : X → ℂ) ⊤ μ) (hq_ap : q ∈ almostPeriodicSubspace G X μ)
    (hq_im : ∀ᵐ x ∂μ, ((q : X → ℂ) x).im = 0) :
    negPartReLp q ∈ almostPeriodicSubspace G X μ := by
  have hcl : negPartReLp q ∈ closure (almostPeriodicSubspace G X μ : Set (Lp ℂ 2 μ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let M : ℝ := (eLpNorm (q : X → ℂ) ⊤ μ).toReal
    have hM_nonneg : 0 ≤ M := ENNReal.toReal_nonneg
    have hq_bd : ∀ᵐ x ∂μ, ‖(q : X → ℂ) x‖ ≤ M := by
      have hae := ae_le_eLpNormEssSup (f := (q : X → ℂ)) (μ := μ)
      filter_upwards [hae] with x hx
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable q)] at hx
      exact ENNReal.ofReal_le_iff_le_toReal hq_top.eLpNorm_lt_top.ne |>.mp
        (by simpa [Real.eNorm_eq_ofReal (norm_nonneg _)] using hx)
    let C : ℝ := (μ Set.univ ^ (2 : ℝ)⁻¹).toReal
    have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
    let δ : ℝ := ε / (1 + C)
    have hδ_pos : 0 < δ := div_pos hε (by linarith)
    have hcont : ContinuousOn (fun t : ℝ ↦ max 0 (-t)) (Set.Icc (-M) M) :=
      (continuous_const.max continuous_neg).continuousOn
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M (fun t : ℝ ↦ max 0 (-t))
      hcont δ hδ_pos
    obtain ⟨u, hu_ap, hu_ae⟩ := poly_eval_re_mem_almostPeriodicSubspace hq_top hq_ap hq_im p
    refine ⟨u, hu_ap, ?_⟩
    rw [dist_comm, dist_eq_norm, Lp.norm_def]
    have hdiff_bd : ∀ᵐ x ∂μ, ‖((u - negPartReLp q : Lp ℂ 2 μ) : X → ℂ) x‖ ≤ δ := by
      filter_upwards [Lp.coeFn_sub u (negPartReLp q), hu_ae, negPartReLp_coeFn q, hq_bd]
        with x hsub hu hn hbd
      rw [hsub, Pi.sub_apply, hu, hn, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hre_mem : ((q : X → ℂ) x).re ∈ Set.Icc (-M) M :=
        abs_le.mp ((Complex.abs_re_le_norm _).trans hbd)
      exact (hp _ hre_mem).le
    have heLp : eLpNorm ((u - negPartReLp q : Lp ℂ 2 μ) : X → ℂ) 2 μ ≤
        μ Set.univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal δ := by
      simpa using eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable _) hdiff_bd
    have hne : μ Set.univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal δ ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _))
        ENNReal.ofReal_ne_top
    calc (eLpNorm ((u - negPartReLp q : Lp ℂ 2 μ) : X → ℂ) 2 μ).toReal
        ≤ (μ Set.univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal δ).toReal :=
          ENNReal.toReal_mono hne heLp
      _ = C * δ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le]
      _ < (1 + C) * δ := by nlinarith
      _ = ε := mul_div_cancel₀ ε (by linarith)
  rwa [(isClosed_almostPeriodicSubspace (G := G) μ).closure_eq] at hcl

private lemma negPartReLp_mem_almostPeriodicSubspace {μ : Measure X} [IsFiniteMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {g : Lp ℂ 2 μ}
    (hg_ap : g ∈ almostPeriodicSubspace G X μ) (hg_im : ∀ᵐ x ∂μ, ((g : X → ℂ) x).im = 0) :
    negPartReLp g ∈ almostPeriodicSubspace G X μ := by
  have hstar_g : star g = g := Lp.ext <| by
    filter_upwards [Lp.coeFn_star g, hg_im] with x hx him
    rw [hx, Pi.star_apply, RCLike.star_def]
    exact Complex.conj_eq_iff_im.mpr him
  have hg_cl : g ∈ (Submodule.span ℂ
      {u : Lp ℂ 2 μ | MemLp (u : X → ℂ) ⊤ μ ∧
        ∃ χ : Multiplicative G →* Circle, IsActionEigenfunction G X μ χ u}).topologicalClosure :=
    (span_bounded_eigenfunctions_closure_eq_almostPeriodicSubspace (G := G) μ).symm ▸ hg_ap
  have hspan_props : ∀ w ∈ Submodule.span ℂ
      {u : Lp ℂ 2 μ | MemLp (u : X → ℂ) ⊤ μ ∧
        ∃ χ : Multiplicative G →* Circle, IsActionEigenfunction G X μ χ u},
      MemLp (w : X → ℂ) ⊤ μ ∧ w ∈ almostPeriodicSubspace G X μ := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem u hu =>
      exact ⟨hu.1, let ⟨_, h⟩ := hu.2; mem_almostPeriodicSubspace_of_isActionEigenfunction h⟩
    | zero =>
      exact ⟨(MemLp.zero (p := ⊤) (μ := μ)).ae_eq (Lp.coeFn_zero ℂ 2 μ).symm,
        (almostPeriodicSubspace G X μ).zero_mem⟩
    | add u v _ _ hu hv =>
      exact ⟨(hu.1.add hv.1).ae_eq (Lp.coeFn_add u v).symm,
        (almostPeriodicSubspace G X μ).add_mem hu.2 hv.2⟩
    | smul c u _ hu =>
      exact ⟨(hu.1.const_smul c).ae_eq (Lp.coeFn_smul c u).symm,
        (almostPeriodicSubspace G X μ).smul_mem c hu.2⟩
  have hcl : negPartReLp g ∈ closure (almostPeriodicSubspace G X μ : Set (Lp ℂ 2 μ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨r, hr_span, hr_dist⟩ := Metric.mem_closure_iff.mp hg_cl ε hε
    have hr_props : MemLp (r : X → ℂ) ⊤ μ ∧ r ∈ almostPeriodicSubspace G X μ :=
      hspan_props r hr_span
    let q : Lp ℂ 2 μ := ((2 : ℂ)⁻¹) • (r + star r)
    have hsr_top : MemLp ((star r : Lp ℂ 2 μ) : X → ℂ) ⊤ μ :=
      ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' hr_props.1).ae_eq
        (Lp.coeFn_star r).symm
    have hq_top : MemLp (q : X → ℂ) ⊤ μ :=
      (((hr_props.1.add hsr_top).ae_eq (Lp.coeFn_add r (star r)).symm).const_smul _).ae_eq
        (Lp.coeFn_smul _ _).symm
    have hq_ap : q ∈ almostPeriodicSubspace G X μ :=
      (almostPeriodicSubspace G X μ).smul_mem _
        ((almostPeriodicSubspace G X μ).add_mem hr_props.2
          (star_mem_almostPeriodicSubspace hr_props.2))
    have hq_im : ∀ᵐ x ∂μ, ((q : X → ℂ) x).im = 0 := by
      filter_upwards [Lp.coeFn_smul ((2 : ℂ)⁻¹) (r + star r), Lp.coeFn_add r (star r),
        Lp.coeFn_star r] with x h1 h2 h3
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, Pi.star_apply, RCLike.star_def,
        Complex.add_conj]
      simp
    have hqg_dist : dist (negPartReLp g) (negPartReLp q) < ε := by
      rw [dist_eq_norm]
      calc ‖negPartReLp g - negPartReLp q‖
          ≤ ‖g - q‖ := norm_negPartReLp_sub_le g q
        _ = ‖((2 : ℂ)⁻¹) • ((g - r) + star (g - r))‖ := by
            congr 1
            dsimp only [q]
            rw [star_sub, hstar_g]
            have hhalf : ((2 : ℂ)⁻¹) • g + ((2 : ℂ)⁻¹) • g = g := by
              rw [← add_smul]; norm_num
            rw [smul_add, smul_add, smul_sub, smul_sub]
            calc g - (((2 : ℂ)⁻¹) • r + ((2 : ℂ)⁻¹) • star r)
                = (((2 : ℂ)⁻¹) • g + ((2 : ℂ)⁻¹) • g) -
                    (((2 : ℂ)⁻¹) • r + ((2 : ℂ)⁻¹) • star r) := by rw [hhalf]
              _ = (((2 : ℂ)⁻¹) • g - ((2 : ℂ)⁻¹) • r) +
                    (((2 : ℂ)⁻¹) • g - ((2 : ℂ)⁻¹) • star r) := by abel
        _ ≤ (2 : ℝ)⁻¹ * (‖g - r‖ + ‖star (g - r)‖) := by
            rw [norm_smul, norm_inv, Complex.norm_ofNat]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        _ = ‖g - r‖ := by rw [norm_star]; ring
        _ < ε := by rwa [← dist_eq_norm]
    exact ⟨negPartReLp q, negPartReLp_mem_of_bounded hq_top hq_ap hq_im, hqg_dist⟩
  rwa [(isClosed_almostPeriodicSubspace (G := G) μ).closure_eq] at hcl

/-- **Positivity** (Section 3.5): if `f : Lp ℂ 2 μ` is almost-everywhere real and nonnegative, then
`almostPeriodicProjection G X μ f` is almost-everywhere nonnegative. -/
theorem almostPeriodicProjection_nonneg_ae (μ : Measure X) [IsFiniteMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {f : Lp ℂ 2 μ}
    (hf : ∀ᵐ x ∂μ, ((f : X → ℂ) x).im = 0 ∧ 0 ≤ ((f : X → ℂ) x).re) :
    ∀ᵐ x ∂μ, 0 ≤ ((almostPeriodicProjection G X μ f : X → ℂ) x).re := by
  let g : Lp ℂ 2 μ := almostPeriodicProjection G X μ f
  have hg_im : ∀ᵐ x ∂μ, ((g : X → ℂ) x).im = 0 :=
    almostPeriodicProjection_im_ae_eq_zero μ (hf.mono fun _ h ↦ h.1)
  let h : Lp ℂ 2 μ := negPartReLp g
  have hh_ap : h ∈ almostPeriodicSubspace G X μ :=
    negPartReLp_mem_almostPeriodicSubspace (almostPeriodicProjection_mem μ f) hg_im
  have hinner_eq : ⟪h, g⟫_ℂ = ⟪h, f⟫_ℂ := by
    have horth : ⟪h, f - g⟫_ℂ = 0 :=
      (mem_weakMixingSubspace_iff.mp (sub_almostPeriodicProjection_mem_weakMixingSubspace μ f))
        h hh_ap
    rw [inner_sub_right, sub_eq_zero] at horth
    exact horth.symm
  have hre_f_nonneg : 0 ≤ (⟪h, f⟫_ℂ).re := by
    rw [L2.inner_def]
    change 0 ≤ Complex.reCLM (∫ x, ⟪(h : X → ℂ) x, (f : X → ℂ) x⟫_ℂ ∂μ)
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner h f)]
    refine integral_nonneg_of_ae ?_
    filter_upwards [negPartReLp_coeFn g, hf] with x hx ⟨him, hre⟩
    have hf_eq : (f : X → ℂ) x = (((f : X → ℂ) x).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    change 0 ≤ (⟪(h : X → ℂ) x, (f : X → ℂ) x⟫_ℂ).re
    rw [hx, hf_eq, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_nonneg hre (le_max_left 0 _)
  have hinner_g : ⟪h, g⟫_ℂ = -⟪h, h⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [negPartReLp_coeFn g, hg_im] with x hx him
    let t : ℝ := ((g : X → ℂ) x).re
    have hg_eq : (g : X → ℂ) x = (t : ℂ) := by
      apply Complex.ext <;> simp [t, him]
    rw [hx, hg_eq, RCLike.inner_apply, RCLike.inner_apply, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    congr 1
    simp only [Complex.ofReal_re]
    by_cases hnonneg : 0 ≤ t
    · have hmax : max (0 : ℝ) (-t) = 0 := max_eq_left (by linarith)
      simp [hmax]
    · have hmax : max (0 : ℝ) (-t) = -t := max_eq_right (by linarith)
      rw [hmax]; ring
  have hnorm_sq : ‖h‖ ^ 2 ≤ 0 := by
    have hre_g : (⟪h, g⟫_ℂ).re = -(‖h‖ ^ 2) := by
      rw [hinner_g, Complex.neg_re]
      simpa using congrArg Neg.neg (inner_self_eq_norm_sq (𝕜 := ℂ) h)
    linarith [congrArg Complex.re hinner_eq]
  have hh_zero : h = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _)))
  filter_upwards [negPartReLp_coeFn g,
    (show (h : X → ℂ) =ᵐ[μ] 0 by rw [hh_zero]; exact Lp.coeFn_zero ℂ 2 μ)] with x hx h0
  have hmax0 : max (0 : ℝ) (-((g : X → ℂ) x).re) = 0 :=
    Complex.ofReal_injective (by simpa [Pi.zero_apply] using hx.symm.trans h0)
  linarith [le_max_right (0 : ℝ) (-((g : X → ℂ) x).re)]

/-- Upper bound preservation (`f ≤ 1 ⇒ P_𝒜𝒫 f ≤ 1`) for `almostPeriodicProjection`. -/
theorem almostPeriodicProjection_le_one_ae (μ : Measure X) [IsFiniteMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {f : Lp ℂ 2 μ}
    (hf : ∀ᵐ x ∂μ, ((f : X → ℂ) x).im = 0 ∧ ((f : X → ℂ) x).re ≤ 1) :
    ∀ᵐ x ∂μ, ((almostPeriodicProjection G X μ f : X → ℂ) x).re ≤ 1 := by
  have hsub_nonneg : ∀ᵐ x ∂μ,
      (((Lp.const 2 μ (1 : ℂ) - f : Lp ℂ 2 μ) : X → ℂ) x).im = 0 ∧
      0 ≤ (((Lp.const 2 μ (1 : ℂ) - f : Lp ℂ 2 μ) : X → ℂ) x).re := by
    filter_upwards [Lp.coeFn_sub (Lp.const 2 μ (1 : ℂ)) f, Lp.coeFn_const 2 μ (1 : ℂ), hf]
      with x hsub h1 ⟨him, hle⟩
    rw [hsub, Pi.sub_apply, h1]
    exact ⟨by simp [him], by simpa using sub_nonneg.mpr hle⟩
  have hproj_sub : almostPeriodicProjection G X μ (Lp.const 2 μ (1 : ℂ) - f) =
      Lp.const 2 μ (1 : ℂ) - almostPeriodicProjection G X μ f := by
    rw [map_sub,
      (almostPeriodicProjection_eq_self_iff μ).mpr (const_mem_almostPeriodicSubspace μ 1)]
  have hpos := almostPeriodicProjection_nonneg_ae (G := G) μ hsub_nonneg
  rw [hproj_sub] at hpos
  filter_upwards [hpos, Lp.coeFn_sub (Lp.const 2 μ (1 : ℂ)) (almostPeriodicProjection G X μ f),
    Lp.coeFn_const 2 μ (1 : ℂ)] with x hx hsub h1
  rw [hsub, Pi.sub_apply, h1] at hx
  simpa using sub_nonneg.mp hx

/-- **`[0, 1]`-preservation** (Section 3.5): if `f : Lp ℂ 2 μ` takes real values in `[0, 1]` almost
everywhere, then `almostPeriodicProjection G X μ f` also takes real values in `[0, 1]` almost
everywhere. -/
theorem almostPeriodicProjection_mem_Icc_ae (μ : Measure X) [IsFiniteMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {f : Lp ℂ 2 μ}
    (hf : ∀ᵐ x ∂μ, ((f : X → ℂ) x).im = 0 ∧ ((f : X → ℂ) x).re ∈ Set.Icc 0 1) :
    ∀ᵐ x ∂μ, ((almostPeriodicProjection G X μ f : X → ℂ) x).im = 0 ∧
      ((almostPeriodicProjection G X μ f : X → ℂ) x).re ∈ Set.Icc 0 1 := by
  have him := almostPeriodicProjection_im_ae_eq_zero (G := G) μ (hf.mono fun _ h ↦ h.1)
  have h0 := almostPeriodicProjection_nonneg_ae (G := G) μ (hf.mono fun _ h ↦ ⟨h.1, h.2.1⟩)
  have h1 := almostPeriodicProjection_le_one_ae (G := G) μ (hf.mono fun _ h ↦ ⟨h.1, h.2.2⟩)
  filter_upwards [him, h0, h1] with x hx0 hx1 hx2
  exact ⟨hx0, hx1, hx2⟩

/-- A measurable `[0, 1]`-valued real function on a finite measure space lies in `L²(μ, ℂ)`. -/
theorem memLp_ofReal_of_mem_Icc (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hIcc : ∀ x, f x ∈ Set.Icc 0 1) :
    MemLp (fun x ↦ (f x : ℂ)) 2 μ :=
  (memLp_top_of_bound (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hIcc x).1]
      exact (hIcc x).2)).mono_exponent le_top

/-- Canonical `Lp ℂ 2 μ` embedding of a measurable `[0, 1]`-valued real function on a finite
measure space. -/
noncomputable def ofRealIccLp (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hIcc : ∀ x, f x ∈ Set.Icc 0 1) : Lp ℂ 2 μ :=
  (memLp_ofReal_of_mem_Icc μ hf hIcc).toLp (fun x ↦ (f x : ℂ))

/-- Definitional unfolding of `ofRealIccLp`. -/
theorem ofRealIccLp_def (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hIcc : ∀ x, f x ∈ Set.Icc 0 1) :
    ofRealIccLp μ hf hIcc = (memLp_ofReal_of_mem_Icc μ hf hIcc).toLp (fun x ↦ (f x : ℂ)) := by
  rfl

/-- Almost-everywhere evaluation of `ofRealIccLp`. -/
theorem ofRealIccLp_coeFn (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hIcc : ∀ x, f x ∈ Set.Icc 0 1) :
    (ofRealIccLp μ hf hIcc : X → ℂ) =ᵐ[μ] fun x ↦ (f x : ℂ) :=
  (memLp_ofReal_of_mem_Icc μ hf hIcc).coeFn_toLp

/-- Any `Lp ℂ 2 μ` class agreeing almost everywhere with `fun x ↦ (f x : ℂ)` equals
`ofRealIccLp μ hf hIcc`. -/
theorem ofRealIccLp_eq_of_ae_eq (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hIcc : ∀ x, f x ∈ Set.Icc 0 1)
    {v : Lp ℂ 2 μ} (hv : (v : X → ℂ) =ᵐ[μ] fun x ↦ (f x : ℂ)) :
    v = ofRealIccLp μ hf hIcc :=
  Lp.ext (hv.trans (ofRealIccLp_coeFn μ hf hIcc).symm)

/-- Packaged Section 3.5 real representative of `almostPeriodicProjection`: for any measurable
`f : X → [0, 1]`, there exists a measurable `p : X → [0, 1]` with the same integral that represents
`almostPeriodicProjection G X μ (ofRealIccLp μ hf hIcc)` almost everywhere. -/
theorem exists_measurable_almostPeriodicProj_real (μ : Measure X) [IsFiniteMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    {f : X → ℝ} (hf : Measurable f) (hIcc : ∀ x, f x ∈ Set.Icc 0 1) :
    ∃ p : X → ℝ, Measurable p ∧ (∀ x, p x ∈ Set.Icc 0 1) ∧
      ∫ x, p x ∂μ = ∫ x, f x ∂μ ∧
      (fun x ↦ (p x : ℂ)) =ᵐ[μ]
        (almostPeriodicProjection G X μ (ofRealIccLp μ hf hIcc) : X → ℂ) := by
  let f_lp : Lp ℂ 2 μ := ofRealIccLp μ hf hIcc
  let g : Lp ℂ 2 μ := almostPeriodicProjection G X μ f_lp
  let g₀ : X → ℂ := (Lp.aestronglyMeasurable g).mk g
  have hg₀_meas : Measurable g₀ := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hg₀_ae : (g : X → ℂ) =ᵐ[μ] g₀ := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hf_ae : ∀ᵐ x ∂μ, ((f_lp : X → ℂ) x).im = 0 ∧ ((f_lp : X → ℂ) x).re ∈ Set.Icc 0 1 := by
    filter_upwards [ofRealIccLp_coeFn μ hf hIcc] with x hx
    rw [hx]; exact ⟨rfl, hIcc x⟩
  have hg_Icc := almostPeriodicProjection_mem_Icc_ae (G := G) μ hf_ae
  let p : X → ℝ := fun x ↦ max 0 (min 1 (g₀ x).re)
  have hp_meas : Measurable p :=
    measurable_const.max (measurable_const.min (Complex.measurable_re.comp hg₀_meas))
  have hp_Icc : ∀ x, p x ∈ Set.Icc 0 1 := fun x ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  have hp_ae : (fun x ↦ (p x : ℂ)) =ᵐ[μ] (g : X → ℂ) := by
    filter_upwards [hg₀_ae, hg_Icc] with x h0 ⟨him, hre0, hre1⟩
    have hp_eq : p x = ((g : X → ℂ) x).re := by
      dsimp only [p]
      rw [← h0, min_eq_right hre1, max_eq_right hre0]
    rw [hp_eq]
    apply Complex.ext
    · simp
    · exact him.symm
  have hp_int : ∫ x, p x ∂μ = ∫ x, f x ∂μ := by
    apply Complex.ofReal_injective
    calc ((∫ x, p x ∂μ : ℝ) : ℂ)
        = ∫ x, (p x : ℂ) ∂μ := (integral_ofReal).symm
      _ = ∫ x, (g : X → ℂ) x ∂μ := integral_congr_ae hp_ae
      _ = ∫ x, (f_lp : X → ℂ) x ∂μ := integral_almostPeriodicProjection μ f_lp
      _ = ∫ x, (f x : ℂ) ∂μ := integral_congr_ae (ofRealIccLp_coeFn μ hf hIcc)
      _ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal
  exact ⟨p, hp_meas, hp_Icc, hp_int, hp_ae⟩

end ProjectionProperties

/-! ### 2. Eigenvalues and Countable Eigenvalue Subgroups -/

/-- A character `χ : Multiplicative G →* Circle` is an *action eigenvalue* of `(X, μ, G)` when
there exists a nonzero `L²` action eigenfunction for `χ`. -/
def HasActionEigenvalue (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (χ : Multiplicative G →* Circle) : Prop :=
  ∃ u : Lp ℂ 2 μ, u ≠ 0 ∧ IsActionEigenfunction G X μ χ u

/-- Definitional unfolding of `HasActionEigenvalue`. -/
theorem hasActionEigenvalue_def (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (χ : Multiplicative G →* Circle) :
    HasActionEigenvalue G X μ χ =
      (∃ u : Lp ℂ 2 μ, u ≠ 0 ∧ IsActionEigenfunction G X μ χ u) := by rfl

@[simp, grind =]
theorem hasActionEigenvalue_iff {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    {χ : Multiplicative G →* Circle} :
    HasActionEigenvalue G X μ χ ↔
      ∃ u : Lp ℂ 2 μ, u ≠ 0 ∧ IsActionEigenfunction G X μ χ u := by rfl

section ErgodicSpectrum

variable {G X : Type*} [AddCommGroup G] [MeasurableSpace X]

/-- Action eigenfunctions corresponding to distinct characters are orthogonal in `Lp ℂ 2 μ`. -/
theorem inner_eq_zero_of_isActionEigenfunction_ne {μ : Measure X} [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    {χ₁ χ₂ : Multiplicative G →* Circle} {u v : Lp ℂ 2 μ}
    (hu : IsActionEigenfunction G X μ χ₁ u) (hv : IsActionEigenfunction G X μ χ₂ v)
    (hne : χ₁ ≠ χ₂) : ⟪u, v⟫_ℂ = 0 := by
  have hex : ∃ g : G, (χ₁ (Multiplicative.ofAdd g) : ℂ) ≠ (χ₂ (Multiplicative.ofAdd g) : ℂ) := by
    by_contra hall
    push Not at hall
    apply hne
    refine MonoidHom.ext fun a ↦ Subtype.ext ?_
    simpa using hall (Multiplicative.toAdd a)
  rcases hex with ⟨g, hg⟩
  have hiso := (koopmanUnitary G X μ (Multiplicative.ofAdd g)).inner_map_map u v
  rw [isActionEigenfunction_iff.mp hu g, isActionEigenfunction_iff.mp hv g, inner_smul_left,
    inner_smul_right] at hiso
  have hmul : (conj (χ₁ (Multiplicative.ofAdd g) : ℂ) * (χ₂ (Multiplicative.ofAdd g) : ℂ) - 1) *
      ⟪u, v⟫_ℂ = 0 := by
    linear_combination hiso
  refine (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr fun h1 ↦ hg ?_)
  have hprod : (χ₁ (Multiplicative.ofAdd g) : ℂ) *
      (conj (χ₁ (Multiplicative.ofAdd g) : ℂ) * (χ₂ (Multiplicative.ofAdd g) : ℂ)) =
      (χ₁ (Multiplicative.ofAdd g) : ℂ) * 1 := congrArg _ h1
  rw [← mul_assoc, Complex.mul_conj', Circle.norm_coe, Complex.ofReal_one, one_pow, one_mul,
    mul_one] at hprod
  exact hprod.symm

/-- Every `G`-almost-invariant `AEMeasurable` function on an ergodic probability space into a
nonempty countably separated measurable space is almost-everywhere constant. -/
theorem exists_ae_eq_const_of_vadd_ae_eq {E : Type*} [Nonempty E] [MeasurableSpace E]
    [MeasurableSpace.CountablySeparated E] (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X] [ErgodicVAdd G X μ] {φ : X → E} (hφ : AEMeasurable φ μ)
    (hinv : ∀ g : G, (fun x ↦ φ (g +ᵥ x)) =ᵐ[μ] φ) :
    ∃ c : E, φ =ᵐ[μ] Function.const X c := by
  have _ : NeBot (ae μ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  refine Filter.exists_eventuallyEq_const_of_forall_separating (l := ae μ) (f := φ) MeasurableSet
    fun U hU ↦ ?_
  have hpre_inv : ∀ g : G, (g +ᵥ ·) ⁻¹' (φ ⁻¹' U) =ᵐ[μ] φ ⁻¹' U := fun g ↦
    ((hinv g).mono fun x hx ↦ by
      dsimp only at hx
      simp only [Set.mem_preimage]
      rw [hx]).set_eq
  have h01 := aeconst_of_forall_preimage_vadd_ae_eq G (hφ.nullMeasurable hU) hpre_inv
  rw [eventuallyEmptyOrUniv_iff'] at h01
  rcases h01 with h0 | huniv
  · right
    have hμ0 : μ (φ ⁻¹' U) = 0 := ae_eq_empty.mp h0
    rw [ae_iff]
    have hset : {a : X | ¬ φ a ∉ U} = φ ⁻¹' U := by ext a; simp
    rw [hset]
    exact hμ0
  · left
    have hμ0 : μ (φ ⁻¹' U)ᶜ = 0 := ae_eq_univ.mp huniv
    rw [ae_iff]
    exact hμ0

/-- For an ergodic probability-preserving `G`-action, every eigenfunction `u` has constant
pointwise modulus `‖u‖` almost everywhere. -/
theorem ae_norm_eq_norm_of_isActionEigenfunction (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
    {χ : Multiplicative G →* Circle} {u : Lp ℂ 2 μ} (hu : IsActionEigenfunction G X μ χ u) :
    (fun x ↦ ‖(u : X → ℂ) x‖) =ᵐ[μ] fun _ ↦ ‖u‖ := by
  have hinv : ∀ g : G, (fun x ↦ ‖(u : X → ℂ) (g +ᵥ x)‖) =ᵐ[μ] fun x ↦ ‖(u : X → ℂ) x‖ := fun g ↦ by
    have hgu : (fun x ↦ (u : X → ℂ) (g +ᵥ x)) =ᵐ[μ]
        fun x ↦ (χ (Multiplicative.ofAdd g) : ℂ) * (u : X → ℂ) x :=
      (koopmanUnitary_apply_coeFn μ g u).symm.trans
        ((isActionEigenfunction_iff.mp hu g) ▸ Lp.coeFn_smul _ u)
    filter_upwards [hgu] with x hx
    rw [hx, norm_mul, Circle.norm_coe, one_mul]
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_vadd_ae_eq (G := G) μ
    (Lp.aestronglyMeasurable u).norm.aemeasurable hinv
  have _ : NeBot (ae μ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  have hc_nonneg : 0 ≤ c := by
    obtain ⟨x, hx⟩ := hc.exists
    rw [Function.const_apply] at hx
    exact hx ▸ norm_nonneg _
  have hc_eq : c = ‖u‖ := by
    rw [Lp.norm_def]
    have heLp : eLpNorm (u : X → ℂ) 2 μ = eLpNorm (fun _ : X ↦ c) 2 μ := by
      rw [← eLpNorm_norm (u : X → ℂ) (Lp.aestronglyMeasurable u)]
      exact eLpNorm_congr_ae hc
    rw [heLp, eLpNorm_const c (by norm_num) (IsProbabilityMeasure.ne_zero μ)]
    simp [Real.eNorm_eq_ofReal hc_nonneg, ENNReal.toReal_ofReal hc_nonneg]
  exact hc.mono fun _ hx ↦ by simpa [hc_eq] using hx

/-- For an ergodic probability-preserving `G`-action, every eigenfunction has constant nonnegative
pointwise modulus almost everywhere. -/
theorem ae_norm_eq_const_of_isActionEigenfunction (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
    {χ : Multiplicative G →* Circle} {u : Lp ℂ 2 μ} (hu : IsActionEigenfunction G X μ χ u) :
    ∃ c : ℝ, 0 ≤ c ∧ (fun x ↦ ‖(u : X → ℂ) x‖) =ᵐ[μ] fun _ ↦ c :=
  ⟨‖u‖, norm_nonneg u, ae_norm_eq_norm_of_isActionEigenfunction μ hu⟩

/-- Every eigenfunction of an ergodic probability-preserving action is essentially bounded
(`L^∞`). -/
theorem memLp_top_of_isActionEigenfunction (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
    {χ : Multiplicative G →* Circle} {u : Lp ℂ 2 μ} (hu : IsActionEigenfunction G X μ χ u) :
    MemLp (u : X → ℂ) ⊤ μ :=
  memLp_top_of_bound (Lp.aestronglyMeasurable u) ‖u‖
    ((ae_norm_eq_norm_of_isActionEigenfunction μ hu).mono fun _ hx ↦ hx.le)

/-- **Simplicity of eigenspaces** for ergodic probability-preserving actions: any two eigenfunctions
with the same character `χ` are proportional. -/
theorem ae_eq_smul_of_isActionEigenfunction (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
    {χ : Multiplicative G →* Circle} {u v : Lp ℂ 2 μ} (hu0 : u ≠ 0)
    (hu : IsActionEigenfunction G X μ χ u) (hv : IsActionEigenfunction G X μ χ v) :
    ∃ c : ℂ, v = c • u := by
  have hu_ne : ∀ᵐ x ∂μ, (u : X → ℂ) x ≠ 0 := by
    filter_upwards [ae_norm_eq_norm_of_isActionEigenfunction μ hu] with x hx
    intro h0
    rw [h0, norm_zero] at hx
    exact hu0 (norm_eq_zero.mp hx.symm)
  have hq_meas : AEMeasurable (fun x ↦ (v : X → ℂ) x / (u : X → ℂ) x) μ :=
    (Lp.aestronglyMeasurable v).aemeasurable.div (Lp.aestronglyMeasurable u).aemeasurable
  have hq_inv : ∀ g : G,
      (fun x ↦ (v : X → ℂ) (g +ᵥ x) / (u : X → ℂ) (g +ᵥ x)) =ᵐ[μ]
        fun x ↦ (v : X → ℂ) x / (u : X → ℂ) x := fun g ↦ by
    let cg : ℂ := (χ (Multiplicative.ofAdd g) : ℂ)
    have hgu := (koopmanUnitary_apply_coeFn μ g u).symm.trans
      ((isActionEigenfunction_iff.mp hu g) ▸ Lp.coeFn_smul cg u)
    have hgv := (koopmanUnitary_apply_coeFn μ g v).symm.trans
      ((isActionEigenfunction_iff.mp hv g) ▸ Lp.coeFn_smul cg v)
    filter_upwards [hgu, hgv] with x hxu hxv
    rw [hxu, hxv, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ (Circle.coe_ne_zero _)]
  obtain ⟨c, hc⟩ := exists_ae_eq_const_of_vadd_ae_eq (G := G) μ hq_meas hq_inv
  refine ⟨c, Lp.ext ?_⟩
  filter_upwards [hc, hu_ne, Lp.coeFn_smul c u] with x hcx hux hsmul
  rw [hsmul, Pi.smul_apply, smul_eq_mul]
  exact (div_eq_iff hux).mp hcx

/-- Pointwise multiplication of a bounded eigenfunction for `χ₁` and an eigenfunction for `χ₂` is an
eigenfunction for `χ₁ * χ₂`. -/
theorem isActionEigenfunction_mulLpTop {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {χ₁ χ₂ : Multiplicative G →* Circle} {u v : Lp ℂ 2 μ}
    (hu_top : MemLp (u : X → ℂ) ⊤ μ) (hu : IsActionEigenfunction G X μ χ₁ u)
    (hv : IsActionEigenfunction G X μ χ₂ v) :
    IsActionEigenfunction G X μ (χ₁ * χ₂) (mulLpTop u hu_top v) := by
  rw [isActionEigenfunction_iff]
  intro g
  apply Lp.ext
  let c₁ : ℂ := (χ₁ (Multiplicative.ofAdd g) : ℂ)
  let c₂ : ℂ := (χ₂ (Multiplicative.ofAdd g) : ℂ)
  let c₁₂ : ℂ := ((χ₁ * χ₂) (Multiplicative.ofAdd g) : ℂ)
  have hc₁₂ : c₁₂ = c₁ * c₂ := by simp [c₁₂, c₁, c₂]
  have hu_g := (koopmanUnitary_apply_coeFn μ g u).symm.trans
    ((isActionEigenfunction_iff.mp hu g) ▸ Lp.coeFn_smul c₁ u)
  have hv_g := (koopmanUnitary_apply_coeFn μ g v).symm.trans
    ((isActionEigenfunction_iff.mp hv g) ▸ Lp.coeFn_smul c₂ v)
  filter_upwards [koopmanUnitary_apply_coeFn μ g (mulLpTop u hu_top v),
    (measurePreserving_vadd g μ).quasiMeasurePreserving.ae_eq_comp (mulLpTop_coeFn u hu_top v),
    Lp.coeFn_smul c₁₂ (mulLpTop u hu_top v), mulLpTop_coeFn u hu_top v,
    hu_g, hv_g] with x h1 h2 h3 h4 hug hvg
  dsimp only [Function.comp_apply] at h2
  change (koopmanUnitary G X μ (Multiplicative.ofAdd g) (mulLpTop u hu_top v) : X → ℂ) x =
    ((c₁₂ • mulLpTop u hu_top v : Lp ℂ 2 μ) : X → ℂ) x
  rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, hug, hvg, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, hc₁₂]
  ring

/-- The trivial character `1` is always an action eigenvalue on a probability space. -/
theorem hasActionEigenvalue_one (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] :
    HasActionEigenvalue G X μ 1 := by
  refine ⟨Lp.const 2 μ (1 : ℂ), ?_, isActionEigenfunction_iff.mpr fun g ↦ Lp.ext ?_⟩
  · intro h0
    have hnorm : ‖Lp.const 2 μ (1 : ℂ)‖ = 1 := by
      rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_const 2 μ (1 : ℂ))]
      change (eLpNorm (fun _ : X ↦ (1 : ℂ)) 2 μ).toReal = 1
      rw [eLpNorm_const (1 : ℂ) (by norm_num) (IsProbabilityMeasure.ne_zero μ)]
      simp
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · filter_upwards [koopmanUnitary_apply_coeFn μ g (Lp.const 2 μ (1 : ℂ)),
      (measurePreserving_vadd g μ).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 μ (1 : ℂ)),
      Lp.coeFn_smul ((1 : Multiplicative G →* Circle) (Multiplicative.ofAdd g) : ℂ)
        (Lp.const 2 μ (1 : ℂ)), Lp.coeFn_const 2 μ (1 : ℂ)] with x h1 h2 h3 h4
    dsimp only [Function.comp_apply] at h2
    rw [h1, h2, h3, Pi.smul_apply, h4]
    simp

/-- For an ergodic probability-preserving action, the product of two action eigenvalues is an action
eigenvalue. -/
theorem hasActionEigenvalue_mul (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X]
    [MeasurableConstVAdd G X] [ErgodicVAdd G X μ] {χ₁ χ₂ : Multiplicative G →* Circle}
    (h₁ : HasActionEigenvalue G X μ χ₁) (h₂ : HasActionEigenvalue G X μ χ₂) :
    HasActionEigenvalue G X μ (χ₁ * χ₂) := by
  rcases h₁ with ⟨u, hu0, hu⟩
  rcases h₂ with ⟨v, hv0, hv⟩
  have hu_top : MemLp (u : X → ℂ) ⊤ μ := memLp_top_of_isActionEigenfunction μ hu
  refine ⟨mulLpTop u hu_top v, ?_, isActionEigenfunction_mulLpTop hu_top hu hv⟩
  intro h0
  have _ : NeBot (ae μ) := ae_neBot.mpr (IsProbabilityMeasure.ne_zero μ)
  have hprod : ∀ᵐ x ∂μ, (0 : ℝ) = ‖u‖ * ‖v‖ := by
    filter_upwards [mulLpTop_coeFn u hu_top v,
      (show (mulLpTop u hu_top v : X → ℂ) =ᵐ[μ] 0 by rw [h0]; exact Lp.coeFn_zero ℂ 2 μ),
      ae_norm_eq_norm_of_isActionEigenfunction μ hu,
      ae_norm_eq_norm_of_isActionEigenfunction μ hv] with x hmul hz hnu hnv
    have hzx : (u : X → ℂ) x * (v : X → ℂ) x = 0 := hmul.symm.trans hz
    have hnz : ‖(u : X → ℂ) x * (v : X → ℂ) x‖ = 0 := by rw [hzx, norm_zero]
    rw [norm_mul, hnu, hnv] at hnz
    exact hnz.symm
  obtain ⟨_, hx⟩ := hprod.exists
  exact (mul_pos (norm_pos_iff.mpr hu0) (norm_pos_iff.mpr hv0)).ne hx

/-- The inverse of an action eigenvalue is an action eigenvalue (via complex conjugation). -/
theorem hasActionEigenvalue_inv {μ : Measure X} [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {χ : Multiplicative G →* Circle}
    (h : HasActionEigenvalue G X μ χ) : HasActionEigenvalue G X μ χ⁻¹ := by
  rcases h with ⟨u, hu0, hu⟩
  refine ⟨star u, fun h0 ↦ hu0 ?_, hu.star_mem⟩
  simpa using congrArg star h0

end ErgodicSpectrum

/-- The point-spectrum subgroup of all action eigenvalues of an ergodic probability-preserving
`G`-action on `(X, μ)`. -/
def actionEigenvalueSubgroup (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [ErgodicVAdd G X μ] : Subgroup (Multiplicative G →* Circle) where
  carrier := {χ | HasActionEigenvalue G X μ χ}
  one_mem' := hasActionEigenvalue_one μ
  mul_mem' h₁ h₂ := hasActionEigenvalue_mul μ h₁ h₂
  inv_mem' h := hasActionEigenvalue_inv h

/-- Definitional unfolding of `actionEigenvalueSubgroup`. -/
theorem actionEigenvalueSubgroup_def (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [ErgodicVAdd G X μ] :
    (actionEigenvalueSubgroup G X μ : Set (Multiplicative G →* Circle)) =
      {χ | HasActionEigenvalue G X μ χ} := by rfl

@[simp, grind =]
theorem mem_actionEigenvalueSubgroup_iff {G X : Type*} [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [AddAction G X] [MeasurableConstVAdd G X]
    [ErgodicVAdd G X μ] {χ : Multiplicative G →* Circle} :
    χ ∈ actionEigenvalueSubgroup G X μ ↔ HasActionEigenvalue G X μ χ := by rfl

/-- Closed subspace of `Lp ℂ 2 μ` spanned by action eigenfunctions whose characters belong to a
given subgroup `Γ ≤ (Multiplicative G →* Circle)`. -/
noncomputable def subgroupAPSubspace (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (Γ : Subgroup (Multiplicative G →* Circle)) : Submodule ℂ (Lp ℂ 2 μ) :=
  (Submodule.span ℂ
    {u : Lp ℂ 2 μ | ∃ χ ∈ Γ, IsActionEigenfunction G X μ χ u}).topologicalClosure

/-- Definitional unfolding of `subgroupAPSubspace`. -/
theorem subgroupAPSubspace_def (G X : Type*) [AddCommGroup G] [MeasurableSpace X]
    (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (Γ : Subgroup (Multiplicative G →* Circle)) :
    subgroupAPSubspace G X μ Γ =
      (Submodule.span ℂ
        {u : Lp ℂ 2 μ | ∃ χ ∈ Γ, IsActionEigenfunction G X μ χ u}).topologicalClosure := by rfl

section SubgroupAPAPI

variable {G X : Type*} [AddCommGroup G] [MeasurableSpace X]

/-- `subgroupAPSubspace G X μ Γ` is norm-closed in `Lp ℂ 2 μ`. -/
theorem isClosed_subgroupAPSubspace (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] (Γ : Subgroup (Multiplicative G →* Circle)) :
    IsClosed (subgroupAPSubspace G X μ Γ : Set (Lp ℂ 2 μ)) := by
  rw [subgroupAPSubspace_def]
  exact Submodule.isClosed_topologicalClosure _

/-- Every eigenfunction with character `χ ∈ Γ` lies in `subgroupAPSubspace G X μ Γ`. -/
theorem mem_subgroupAPSubspace_of_isActionEigenfunction {μ : Measure X} [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    {Γ : Subgroup (Multiplicative G →* Circle)} {χ : Multiplicative G →* Circle} (hχ : χ ∈ Γ)
    {u : Lp ℂ 2 μ} (hu : IsActionEigenfunction G X μ χ u) :
    u ∈ subgroupAPSubspace G X μ Γ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨χ, hχ, hu⟩)

/-- Monotonicity of `subgroupAPSubspace` in the character subgroup `Γ`. -/
theorem subgroupAPSubspace_mono (μ : Measure X) [AddAction G X] [MeasurableConstVAdd G X]
    [VAddInvariantMeasure G X μ] {Γ₁ Γ₂ : Subgroup (Multiplicative G →* Circle)}
    (h : Γ₁ ≤ Γ₂) :
    subgroupAPSubspace G X μ Γ₁ ≤ subgroupAPSubspace G X μ Γ₂ := by
  rw [subgroupAPSubspace_def, subgroupAPSubspace_def]
  exact Submodule.topologicalClosure_mono (Submodule.span_mono fun _ ⟨χ, hχ, hu⟩ ↦ ⟨χ, h hχ, hu⟩)

/-- For every character subgroup `Γ`, `subgroupAPSubspace G X μ Γ ≤ almostPeriodicSubspace G X μ`.
-/
theorem subgroupAPSubspace_le_almostPeriodicSubspace (μ : Measure X) [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ]
    (Γ : Subgroup (Multiplicative G →* Circle)) :
    subgroupAPSubspace G X μ Γ ≤ almostPeriodicSubspace G X μ := by
  rw [subgroupAPSubspace_def, almostPeriodicSubspace_def]
  exact Submodule.topologicalClosure_mono (Submodule.span_mono fun _ ⟨χ, _, hu⟩ ↦ ⟨χ, hu⟩)

/-- For an ergodic probability-preserving action, the subgroup subspace of the full eigenvalue
subgroup `actionEigenvalueSubgroup G X μ` equals `almostPeriodicSubspace G X μ`. -/
theorem subgroupAPSubspace_actionEigenvalueSubgroup_eq (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [ErgodicVAdd G X μ] :
    subgroupAPSubspace G X μ (actionEigenvalueSubgroup G X μ) =
      almostPeriodicSubspace G X μ := by
  refine le_antisymm (subgroupAPSubspace_le_almostPeriodicSubspace μ _) ?_
  rw [almostPeriodicSubspace_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isClosed_subgroupAPSubspace μ _)
  rintro u ⟨χ, hu⟩
  by_cases hu0 : u = 0
  · subst hu0; exact (subgroupAPSubspace G X μ _).zero_mem
  · exact mem_subgroupAPSubspace_of_isActionEigenfunction
      ((mem_actionEigenvalueSubgroup_iff μ).mpr ⟨u, hu0, hu⟩) hu

private lemma countable_subgroup_closure {M : Type*} [Group M] {S : Set M} (hS : S.Countable) :
    Countable (Subgroup.closure S) := by
  have _ : Countable S := hS.to_subtype
  let evalWord : List (S × Bool) → M := fun l ↦ (l.map fun p ↦ if p.2 then p.1.1 else p.1.1⁻¹).prod
  have hrev : ∀ l : List (S × Bool),
      evalWord (l.map fun p ↦ (p.1, !p.2)).reverse = (evalWord l)⁻¹ := fun l ↦ by
    induction l with
    | nil => simp [evalWord]
    | cons hd tl ih =>
      simp only [evalWord, List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons,
        List.map_append, List.prod_append] at ih ⊢
      rw [ih]
      cases hd.2 <;> simp
  have hsub : (Subgroup.closure S : Set M) ⊆ Set.range evalWord := fun x hx ↦ by
    refine Subgroup.closure_induction (p := fun x _ ↦ x ∈ Set.range evalWord)
      (fun a ha ↦ ⟨[(⟨a, ha⟩, true)], by simp [evalWord]⟩)
      ⟨[], by simp [evalWord]⟩
      (fun _ _ _ _ ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦ ⟨l₁ ++ l₂, by simp [evalWord, hl₁, hl₂]⟩)
      (fun _ _ ⟨l, hl⟩ ↦ ⟨(l.map fun p ↦ (p.1, !p.2)).reverse, hl ▸ hrev l⟩) hx
  exact ((Set.countable_range evalWord).mono hsub).to_subtype

private lemma exists_finset_eigenvalues_of_mem_span {μ : Measure X} [AddAction G X]
    [MeasurableConstVAdd G X] [VAddInvariantMeasure G X μ] {w : Lp ℂ 2 μ}
    (hw : w ∈ Submodule.span ℂ
      {u : Lp ℂ 2 μ | ∃ χ : Multiplicative G →* Circle, IsActionEigenfunction G X μ χ u}) :
    ∃ s : Finset (Multiplicative G →* Circle),
      (∀ χ ∈ s, HasActionEigenvalue G X μ χ) ∧
      w ∈ Submodule.span ℂ {u : Lp ℂ 2 μ | ∃ χ ∈ s, IsActionEigenfunction G X μ χ u} := by
  classical
  refine Submodule.span_induction (p := fun (w : Lp ℂ 2 μ) _ ↦
      ∃ s : Finset (Multiplicative G →* Circle),
        (∀ χ ∈ s, HasActionEigenvalue G X μ χ) ∧
        w ∈ Submodule.span ℂ {u : Lp ℂ 2 μ | ∃ χ ∈ s, IsActionEigenfunction G X μ χ u})
    ?_ ⟨∅, by simp, Submodule.zero_mem _⟩ ?_ ?_ hw
  · rintro u ⟨χ, hu⟩
    by_cases hu0 : u = 0
    · subst hu0; exact ⟨∅, by simp, Submodule.zero_mem _⟩
    · refine ⟨{χ}, fun _ h ↦ ?_, Submodule.subset_span ⟨χ, Finset.mem_singleton_self χ, hu⟩⟩
      rw [Finset.mem_singleton.mp h]
      exact ⟨u, hu0, hu⟩
  · rintro x y _ _ ⟨s₁, hs₁, hx⟩ ⟨s₂, hs₂, hy⟩
    have hsub₁ : {u : Lp ℂ 2 μ | ∃ χ ∈ s₁, IsActionEigenfunction G X μ χ u} ⊆
        {u : Lp ℂ 2 μ | ∃ χ ∈ s₁ ∪ s₂, IsActionEigenfunction G X μ χ u} := by
      rintro u ⟨χ, h, hu⟩
      exact ⟨χ, Finset.mem_union_left s₂ h, hu⟩
    have hsub₂ : {u : Lp ℂ 2 μ | ∃ χ ∈ s₂, IsActionEigenfunction G X μ χ u} ⊆
        {u : Lp ℂ 2 μ | ∃ χ ∈ s₁ ∪ s₂, IsActionEigenfunction G X μ χ u} := by
      rintro u ⟨χ, h, hu⟩
      exact ⟨χ, Finset.mem_union_right s₁ h, hu⟩
    refine ⟨s₁ ∪ s₂, fun χ hχ ↦ ?_,
      Submodule.add_mem _ (Submodule.span_mono hsub₁ hx) (Submodule.span_mono hsub₂ hy)⟩
    rcases Finset.mem_union.mp hχ with h | h
    · exact hs₁ χ h
    · exact hs₂ χ h
  · rintro c x _ ⟨s, hs, hx⟩
    exact ⟨s, hs, Submodule.smul_mem _ c hx⟩

/-- **Countable eigenvalue-subgroup approximation**: for any countable family `F : ι → Lp ℂ 2 μ` in
`almostPeriodicSubspace G X μ` of an ergodic probability-preserving `G`-action, there exists a
countable subgroup `Γ` of action eigenvalues such that every `F i` lies in
`subgroupAPSubspace G X μ Γ`. -/
theorem exists_countable_subgroup_mem_subgroupAPSubspace (μ : Measure X) [IsProbabilityMeasure μ]
    [AddAction G X] [MeasurableConstVAdd G X] [ErgodicVAdd G X μ]
    {ι : Type*} [Countable ι] (F : ι → Lp ℂ 2 μ)
    (hF : ∀ i, F i ∈ almostPeriodicSubspace G X μ) :
    ∃ Γ : Subgroup (Multiplicative G →* Circle),
      Countable Γ ∧ (∀ χ ∈ Γ, HasActionEigenvalue G X μ χ) ∧
      ∀ i, F i ∈ subgroupAPSubspace G X μ Γ := by
  have hex : ∀ (i : ι) (n : ℕ), ∃ (w : Lp ℂ 2 μ) (s : Finset (Multiplicative G →* Circle)),
      dist (F i) w < 1 / ((n : ℝ) + 1) ∧
      (∀ χ ∈ s, HasActionEigenvalue G X μ χ) ∧
      w ∈ Submodule.span ℂ {u : Lp ℂ 2 μ | ∃ χ ∈ s, IsActionEigenfunction G X μ χ u} := by
    intro i n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hFi : F i ∈ (Submodule.span ℂ
        {u : Lp ℂ 2 μ | ∃ χ : Multiplicative G →* Circle, IsActionEigenfunction G X μ χ u}
        ).topologicalClosure := by
      simpa only [almostPeriodicSubspace_def] using hF i
    obtain ⟨w, hw_span, hdist⟩ := Metric.mem_closure_iff.mp hFi (1 / ((n : ℝ) + 1)) hpos
    obtain ⟨s, hs_eig, hw_s⟩ := exists_finset_eigenvalues_of_mem_span hw_span
    exact ⟨w, s, hdist, hs_eig, hw_s⟩
  choose w s hdist hs_eig hw_s using hex
  let S : Set (Multiplicative G →* Circle) := ⋃ (i : ι) (n : ℕ), (s i n : Set _)
  let Γ : Subgroup (Multiplicative G →* Circle) := Subgroup.closure S
  have hS_cnt : S.Countable :=
    Set.countable_iUnion fun i ↦ Set.countable_iUnion fun n ↦ (s i n).countable_toSet
  have hΓ_cnt : Countable Γ := countable_subgroup_closure hS_cnt
  have hΓ_eig : ∀ χ ∈ Γ, HasActionEigenvalue G X μ χ := by
    have hle : Γ ≤ actionEigenvalueSubgroup G X μ := (Subgroup.closure_le _).mpr fun χ hχ ↦ by
      rcases Set.mem_iUnion.mp hχ with ⟨i, hi⟩
      rcases Set.mem_iUnion.mp hi with ⟨n, hn⟩
      exact hs_eig i n χ hn
    exact fun χ hχ ↦ (mem_actionEigenvalueSubgroup_iff μ).mp (hle hχ)
  refine ⟨Γ, hΓ_cnt, hΓ_eig, fun i ↦ ?_⟩
  have hmem_cl : F i ∈ closure (subgroupAPSubspace G X μ Γ : Set (Lp ℂ 2 μ)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hw_mem : w i n ∈ subgroupAPSubspace G X μ Γ := by
      refine Submodule.le_topologicalClosure _ (Submodule.span_mono ?_ (hw_s i n))
      rintro u ⟨χ, hχ, hu⟩
      refine ⟨χ, Subgroup.subset_closure ?_, hu⟩
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨n, hχ⟩⟩
    exact ⟨w i n, hw_mem, (hdist i n).trans hn⟩
  rwa [(isClosed_subgroupAPSubspace (G := G) μ Γ).closure_eq] at hmem_cl

end SubgroupAPAPI

end Papers.arxiv_2108_01302
