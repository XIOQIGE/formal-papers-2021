module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Toader, Jerome Boulanger, Yury
   Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan, "Image
   reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise",
   arXiv:2108.03642 (v1), https://arxiv.org/abs/2108.03642. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.BoundedVariation.LipschitzEmbedding
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_2108_03642.ForwardModel

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Total-Variation Regulariser Theory and Existence of Exact TV-Minimising Solutions

This module develops the functional-analytic and variational theory of the extended total-variation
regulariser `tvExtended Ω p` on bounded Lipschitz domains `Ω ⊂ Space3` (`1 ≤ p ≤ 3 / 2`) and proves
existence of nonnegative total-variation-minimising exact solutions `IsTVMinimizingSolution` under
standard Lean axioms:

1. **Extended-real algebra, convexity, and `L^p(Ω)` lower semicontinuity**:
   `tvExtended_zero`, properness `isProper_tvExtended`, symmetry `tvExtended_neg`, nonnegative
   positive homogeneity `tvExtended_smul_of_nonneg`, subadditivity `tvExtended_add_le`, epigraph
   convexity `convex_epigraph_tvExtended`, the continuous domain inclusion `lpToL1CLM :
   LpSpace Ω p →L[ℝ] LpSpace Ω 1`, and lower semicontinuity `lowerSemicontinuous_tvExtended`.
2. **Null-space characterization**:
   `tvExtended_constOneLp`, invariance under adding constants
   `tvExtended_add_const_smul_constOneLp`, null-space span identity `tvExtended_eq_zero_iff`
   (`ker(TV) = span{𝟏}` on bounded preconnected Lipschitz domains), and joint kernel triviality
   `tvExtended_eq_zero_and_apply_eq_zero_iff` (`ker(TV) ∩ ker(L) = {0}` when `𝟏 ∉ ker(L)`).
3. **Poincaré-Wirtinger inequality and operator-seminorm coercivity**:
   `L^p(Ω)` Poincaré-Wirtinger bound `exists_norm_sub_average_le_tvExtended` (`1 ≤ p ≤ 3 / 2`),
   zero-mean corollary `exists_norm_le_tvExtended_of_integral_eq_zero`, and combined coercivity
   `exists_norm_le_apply_add_tvExtended` (`‖u‖_{L^p(Ω)} ≤ C (‖L u‖ + TV(u))` when `𝟏 ∉ ker(L)`).
4. **Rellich-Kondrachov precompactness and `IsTVMinimizingSolution` existence**:
   sequential precompactness `exists_convergent_subseq_of_bdd_l1_and_tvExtended` (and `L^p`-bounded
   variant `exists_convergent_subseq_of_bdd_norm_and_tvExtended`) in the subcritical range
   `1 ≤ p < 3 / 2`, together with direct-method existence `exists_isTVMinimizingSolution` of a
   nonnegative TV-minimising exact solution `u†` of `L u = f_bar`.

## Main declarations

* `Papers.arxiv_2108_03642.tvExtended_zero`, `Papers.arxiv_2108_03642.isProper_tvExtended`,
  `Papers.arxiv_2108_03642.tvExtended_smul_of_nonneg`,
  `Papers.arxiv_2108_03642.tvExtended_add_le`,
  `Papers.arxiv_2108_03642.convex_epigraph_tvExtended`, `Papers.arxiv_2108_03642.lpToL1CLM`,
  `Papers.arxiv_2108_03642.lowerSemicontinuous_tvExtended`: properness, sublinearity, convexity,
  and lower semicontinuity of `tvExtended`.
* `Papers.arxiv_2108_03642.tvExtended_constOneLp`,
  `Papers.arxiv_2108_03642.tvExtended_eq_zero_iff`,
  `Papers.arxiv_2108_03642.tvExtended_eq_zero_and_apply_eq_zero_iff`: null-space characterization
  of `tvExtended` and trivial intersection with `ker L`.
* `Papers.arxiv_2108_03642.exists_norm_sub_average_le_tvExtended`,
  `Papers.arxiv_2108_03642.exists_norm_le_tvExtended_of_integral_eq_zero`,
  `Papers.arxiv_2108_03642.exists_norm_le_apply_add_tvExtended`: Poincaré-Wirtinger inequality
  and operator-seminorm coercivity in `LpSpace Ω p` (`1 ≤ p ≤ 3 / 2`).
* `Papers.arxiv_2108_03642.exists_convergent_subseq_of_bdd_l1_and_tvExtended`,
  `Papers.arxiv_2108_03642.exists_convergent_subseq_of_bdd_norm_and_tvExtended`,
  `Papers.arxiv_2108_03642.exists_isTVMinimizingSolution`: Rellich-Kondrachov sequential
  compactness (`1 ≤ p < 3 / 2`) and existence of TV-minimising exact solutions.

## Source correspondence

* `arXiv:2108.03642v1`, Section 3.1 (``): definition and functional-analytic
  properties of `TV` on `L^p(Ω)` (`1 ≤ p < 3 / 2`), Sobolev embedding into `L^{3/2}(Ω)`, compact
  Rellich-Kondrachov embedding into `L^p(Ω)`, and existence and positivity properties of the
  `TV`-minimising exact solution `u†` of ``.
* `arXiv:2108.03642v1`, Section 3.2.1 (Parameter choice rules, bullets 4–6): properness, convexity,
  lower semicontinuity, null space `ker(TV) = span{𝟏}`, coercivity on the complement of `ker(TV)`,
  and `ker(TV) ∩ ker(L) = {0}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace Module
open scoped ENNReal NNReal Topology

/-! ### 1. Extended-Real Algebra, Convexity, and Lower Semicontinuity of `tvExtended` -/

/-- Extended total variation vanishes at the zero element of `LpSpace Ω p`. -/
@[simp] theorem tvExtended_zero (Ω : Opens Space3) (p : ℝ≥0∞) :
    tvExtended Ω p 0 = 0 := by
  have hae : ((0 : LpSpace Ω p) : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
      (0 : Space3 → ℝ) := Lp.coeFn_zero ℝ p _
  have hbv : TauCeti.MemBV volume Ω ((0 : LpSpace Ω p) : Space3 → ℝ) :=
    (TauCeti.memBV_congr_ae hae).mpr TauCeti.MemBV.zero
  rw [tvExtended_of_memBV hbv, TauCeti.totalVariationOn_congr_ae hae,
    TauCeti.totalVariationOn_zero, EReal.coe_ennreal_zero]

/-- `tvExtended Ω p` is a proper extended-real functional on `LpSpace Ω p`. -/
theorem isProper_tvExtended (Ω : Opens Space3) (p : ℝ≥0∞) :
    TauCeti.IsProper (tvExtended Ω p) :=
  TauCeti.isProper_iff.mpr
    ⟨tvExtended_ne_bot Ω p, 0, by rw [tvExtended_zero]; exact EReal.zero_ne_top⟩

/-- Symmetry of `tvExtended Ω p` under negation. -/
@[simp] theorem tvExtended_neg (Ω : Opens Space3) (p : ℝ≥0∞) (u : LpSpace Ω p) :
    tvExtended Ω p (-u) = tvExtended Ω p u := by
  have hae : ((-u : LpSpace Ω p) : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
      -(u : Space3 → ℝ) := Lp.coeFn_neg u
  have hbv_iff : TauCeti.MemBV volume Ω ((-u : LpSpace Ω p) : Space3 → ℝ) ↔
      TauCeti.MemBV volume Ω (u : Space3 → ℝ) :=
    (TauCeti.memBV_congr_ae hae).trans TauCeti.memBV_neg_iff
  by_cases hbv : TauCeti.MemBV volume Ω (u : Space3 → ℝ)
  · rw [tvExtended_of_memBV (hbv_iff.mpr hbv), tvExtended_of_memBV hbv,
      TauCeti.totalVariationOn_congr_ae hae, TauCeti.totalVariationOn_neg]
  · rw [tvExtended_of_not_memBV (hbv ∘ hbv_iff.mp), tvExtended_of_not_memBV hbv]

/-- Nonnegative positive homogeneity of `tvExtended Ω p`. -/
theorem tvExtended_smul_of_nonneg {Ω : Opens Space3} {p : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (u : LpSpace Ω p) :
    tvExtended Ω p (c • u) = (c : EReal) * tvExtended Ω p u := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  have hae : ((c • u : LpSpace Ω p) : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
      c • (u : Space3 → ℝ) := Lp.coeFn_smul c u
  by_cases hbv : TauCeti.MemBV volume Ω (u : Space3 → ℝ)
  · have hbv_c : TauCeti.MemBV volume Ω ((c • u : LpSpace Ω p) : Space3 → ℝ) :=
      (TauCeti.memBV_congr_ae hae).mpr (hbv.smul c)
    rw [tvExtended_of_memBV hbv_c, tvExtended_of_memBV hbv,
      TauCeti.totalVariationOn_congr_ae hae, TauCeti.totalVariationOn_smul_of_nonneg hc,
      EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hc]
  · have hnot_c : ¬ TauCeti.MemBV volume Ω ((c • u : LpSpace Ω p) : Space3 → ℝ) := by
      intro hbv_c
      have h1 : TauCeti.MemBV volume Ω (c • (u : Space3 → ℝ)) :=
        (TauCeti.memBV_congr_ae hae).mp hbv_c
      have h2 := h1.smul c⁻¹
      rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] at h2
      exact hbv h2
    rw [tvExtended_of_not_memBV hnot_c, tvExtended_of_not_memBV hbv,
      EReal.coe_mul_top_of_pos hc_pos]

/-- Subadditivity of `tvExtended Ω p` on `LpSpace Ω p`. -/
theorem tvExtended_add_le (Ω : Opens Space3) (p : ℝ≥0∞) (u v : LpSpace Ω p) :
    tvExtended Ω p (u + v) ≤ tvExtended Ω p u + tvExtended Ω p v := by
  by_cases hu : TauCeti.MemBV volume Ω (u : Space3 → ℝ)
  · by_cases hv : TauCeti.MemBV volume Ω (v : Space3 → ℝ)
    · have hae : ((u + v : LpSpace Ω p) : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
          (u : Space3 → ℝ) + (v : Space3 → ℝ) := Lp.coeFn_add u v
      have huv : TauCeti.MemBV volume Ω ((u + v : LpSpace Ω p) : Space3 → ℝ) :=
        (TauCeti.memBV_congr_ae hae).mpr (hu.add hv)
      rw [tvExtended_of_memBV huv, tvExtended_of_memBV hu, tvExtended_of_memBV hv,
        ← EReal.coe_ennreal_add]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        ((TauCeti.totalVariationOn_congr_ae hae).le.trans
          (TauCeti.totalVariationOn_add_le hu.integrableOn.locallyIntegrableOn))
    · rw [tvExtended_of_not_memBV hv, EReal.add_top_of_ne_bot (tvExtended_ne_bot Ω p u)]
      exact le_top
  · rw [tvExtended_of_not_memBV hu, EReal.top_add_of_ne_bot (tvExtended_ne_bot Ω p v)]
    exact le_top

/-- Conic sublinearity of `tvExtended Ω p`: for `0 ≤ a` and `0 ≤ b`,
`tvExtended Ω p (a • u + b • v) ≤ a * tvExtended Ω p u + b * tvExtended Ω p v`. -/
theorem tvExtended_smul_add_smul_le (Ω : Opens Space3) (p : ℝ≥0∞) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : LpSpace Ω p) :
    tvExtended Ω p (a • u + b • v) ≤
      (a : EReal) * tvExtended Ω p u + (b : EReal) * tvExtended Ω p v :=
  (tvExtended_add_le Ω p (a • u) (b • v)).trans
    (add_le_add (tvExtended_smul_of_nonneg ha u).le (tvExtended_smul_of_nonneg hb v).le)

/-- Convexity of the epigraph `{q : LpSpace Ω p × ℝ | tvExtended Ω p q.1 ≤ q.2}`. -/
theorem convex_epigraph_tvExtended (Ω : Opens Space3) (p : ℝ≥0∞) :
    Convex ℝ {q : LpSpace Ω p × ℝ | tvExtended Ω p q.1 ≤ (q.2 : EReal)} := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb _
  change tvExtended Ω p (a • q₁.1 + b • q₂.1) ≤ ((a * q₁.2 + b * q₂.2 : ℝ) : EReal)
  calc tvExtended Ω p (a • q₁.1 + b • q₂.1)
      ≤ (a : EReal) * tvExtended Ω p q₁.1 + (b : EReal) * tvExtended Ω p q₂.1 :=
        tvExtended_smul_add_smul_le Ω p ha hb q₁.1 q₂.1
    _ ≤ (a : EReal) * (q₁.2 : EReal) + (b : EReal) * (q₂.2 : EReal) :=
        add_le_add (mul_le_mul_of_nonneg_left hq₁ (EReal.coe_nonneg.mpr ha))
          (mul_le_mul_of_nonneg_left hq₂ (EReal.coe_nonneg.mpr hb))
    _ = ((a * q₁.2 + b * q₂.2 : ℝ) : EReal) := by norm_cast

private lemma memLp_one_of_lpSpace (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : LpSpace Ω p) :
    MemLp (u : Space3 → ℝ) 1 (volume.restrict (Ω : Set Space3)) := by
  have := isFiniteMeasure_restrict_of_isBounded hbdd
  exact (Lp.memLp u).mono_exponent (Fact.out : 1 ≤ p)

private lemma norm_toLp_one_le (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : LpSpace Ω p) :
    ‖(memLp_one_of_lpSpace Ω hbdd p u).toLp (u : Space3 → ℝ)‖ ≤
      volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal) * ‖u‖ := by
  let μ := volume.restrict (Ω : Set Space3)
  have hp1 : 1 ≤ p := Fact.out
  have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp
    · have hp_one : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
      linarith [div_le_one_of_le₀ hp_one (by positivity)]
  have henorm : eLpNorm (u : Space3 → ℝ) 1 μ ≤
      eLpNorm (u : Space3 → ℝ) p μ * μ Set.univ ^ (1 - 1 / p.toReal) := by
    simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp1 zero_lt_one
      (f := (u : Space3 → ℝ)) (μ := μ)
  have hμ_univ : μ Set.univ = volume (Ω : Set Space3) := Measure.restrict_apply_univ _
  have hrhs_ne_top : eLpNorm (u : Space3 → ℝ) p μ * μ Set.univ ^ (1 - 1 / p.toReal) ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_lt_top u).ne
      (by rw [hμ_univ]; exact (ENNReal.rpow_lt_top_of_nonneg hexp_nn hbdd.measure_lt_top.ne).ne)
  rw [Lp.norm_toLp]
  have htr := ENNReal.toReal_mono hrhs_ne_top henorm
  rw [ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow, hμ_univ] at htr
  simpa [Measure.real, mul_comm] using htr

/-- Continuous linear inclusion `LpSpace Ω p →L[ℝ] LpSpace Ω 1` on a bounded open set `Ω` for
`1 ≤ p`. -/
noncomputable def lpToL1CLM (Ω : Opens Space3) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : LpSpace Ω p →L[ℝ] LpSpace Ω 1 :=
  let lm : LpSpace Ω p →ₗ[ℝ] LpSpace Ω 1 :=
    { toFun u := (memLp_one_of_lpSpace Ω hbdd p u).toLp (u : Space3 → ℝ)
      map_add' u v := by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_add u v)
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Lp.coeFn_smul c u) }
  lm.mkContinuous (volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal))
    (norm_toLp_one_le Ω hbdd p)

/-- Almost-everywhere agreement of `lpToL1CLM Ω hbdd p u` with `u` on `Ω`. -/
theorem coeFn_lpToL1CLM (Ω : Opens Space3) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : LpSpace Ω p) :
    (lpToL1CLM Ω hbdd p u : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
      (u : Space3 → ℝ) :=
  MemLp.coeFn_toLp (memLp_one_of_lpSpace Ω hbdd p u)

/-- Hölder norm bound `‖lpToL1CLM Ω hbdd p u‖_{L¹(Ω)} ≤ |Ω|^{1 - 1/p} ‖u‖_{L^p(Ω)}`. -/
theorem norm_lpToL1CLM_apply_le (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : LpSpace Ω p) :
    ‖lpToL1CLM Ω hbdd p u‖ ≤ volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal) * ‖u‖ :=
  norm_toLp_one_le Ω hbdd p u

/-- Lower semicontinuity of `tvExtended Ω p` on `LpSpace Ω p` for any bounded open domain `Ω` and
`1 ≤ p`. -/
theorem lowerSemicontinuous_tvExtended {Ω : Opens Space3}
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    LowerSemicontinuous (tvExtended Ω p) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y using EReal.rec with
  | bot =>
    have hempty : tvExtended Ω p ⁻¹' Set.Iic ⊥ = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      exact not_le_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (tvExtended_nonneg Ω p u))
    rw [hempty]; exact isClosed_empty
  | top =>
    have huniv : tvExtended Ω p ⁻¹' Set.Iic ⊤ = Set.univ := by ext u; simp
    rw [huniv]; exact isClosed_univ
  | coe c =>
    by_cases hc : c < 0
    · have hempty : tvExtended Ω p ⁻¹' Set.Iic (c : EReal) = ∅ := by
        ext u
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        exact not_le_of_gt ((EReal.coe_neg'.mpr hc).trans_le (tvExtended_nonneg Ω p u))
      rw [hempty]; exact isClosed_empty
    · push Not at hc
      have hset_eq : tvExtended Ω p ⁻¹' Set.Iic (c : EReal) =
          {u : LpSpace Ω p |
            TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ) ≤ ENNReal.ofReal c} := by
        have hc_eq : (c : EReal) = (ENNReal.ofReal c : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hc]
        ext u
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq,
          tvExtended_eq_totalVariationOn_of_isBounded hbdd Fact.out u]
        rw [hc_eq, EReal.coe_ennreal_le_coe_ennreal_iff]
      rw [hset_eq]
      refine IsSeqClosed.isClosed fun u_seq u hu_mem hu_lim ↦ ?_
      have hl1_lim : Tendsto (fun n ↦ lpToL1CLM Ω hbdd p (u_seq n)) atTop
          (𝓝 (lpToL1CLM Ω hbdd p u)) :=
        (lpToL1CLM Ω hbdd p).continuous.tendsto u |>.comp hu_lim
      have hfreq : ∃ᶠ n in atTop,
          TauCeti.totalVariationOn volume Ω (lpToL1CLM Ω hbdd p (u_seq n) : Space3 → ℝ) ≤
            ENNReal.ofReal c := by
        refine Filter.Frequently.of_forall fun n ↦ ?_
        rw [TauCeti.totalVariationOn_congr_ae (coeFn_lpToL1CLM Ω hbdd p (u_seq n))]
        exact hu_mem n
      have hlim_le := TauCeti.totalVariationOn_le_of_tendsto_L1 hl1_lim hfreq
      rwa [TauCeti.totalVariationOn_congr_ae (coeFn_lpToL1CLM Ω hbdd p u)] at hlim_le

/-! ### 2. Null-Space Characterization of `tvExtended` -/

/-- The constant-one element `constOneLp Ω hbdd p` has zero extended total variation. -/
@[simp] theorem tvExtended_constOneLp (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) :
    tvExtended Ω p (constOneLp Ω hbdd p) = 0 := by
  have hae := coeFn_constOneLp Ω hbdd p
  have hbv_const : TauCeti.MemBV volume Ω (fun _ : Space3 ↦ (1 : ℝ)) := by
    refine TauCeti.memBV_iff.mpr
      ⟨integrableOn_const (hs := hbdd.measure_lt_top.ne), ?_⟩
    rw [TauCeti.totalVariationOn_const]; exact ENNReal.zero_lt_top
  have hbv : TauCeti.MemBV volume Ω (constOneLp Ω hbdd p : Space3 → ℝ) :=
    (TauCeti.memBV_congr_ae hae).mpr hbv_const
  rw [tvExtended_of_memBV hbv, TauCeti.totalVariationOn_congr_ae hae,
    TauCeti.totalVariationOn_const, EReal.coe_ennreal_zero]

/-- Invariance of `tvExtended Ω p` under adding a scalar multiple of `constOneLp Ω hbdd p`. -/
theorem tvExtended_add_const_smul_constOneLp {Ω : Opens Space3}
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : LpSpace Ω p) (c : ℝ) :
    tvExtended Ω p (u + c • constOneLp Ω hbdd p) = tvExtended Ω p u := by
  rw [tvExtended_eq_totalVariationOn_of_isBounded hbdd Fact.out,
    tvExtended_eq_totalVariationOn_of_isBounded hbdd Fact.out]
  have hae : ((u + c • constOneLp Ω hbdd p : LpSpace Ω p) : Space3 → ℝ)
      =ᵐ[volume.restrict (Ω : Set Space3)] fun x ↦ (u : Space3 → ℝ) x + c := by
    filter_upwards [Lp.coeFn_add u (c • constOneLp Ω hbdd p),
      Lp.coeFn_smul c (constOneLp Ω hbdd p), coeFn_constOneLp Ω hbdd p] with x hadd hsmul h1
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, h1, smul_eq_mul, mul_one]
  rw [TauCeti.totalVariationOn_congr_ae hae, TauCeti.totalVariationOn_add_const]

/-- Invariance of `tvExtended Ω p` under subtracting a scalar multiple of `constOneLp Ω hbdd p`. -/
theorem tvExtended_sub_const_smul_constOneLp {Ω : Opens Space3}
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : LpSpace Ω p) (c : ℝ) :
    tvExtended Ω p (u - c • constOneLp Ω hbdd p) = tvExtended Ω p u := by
  rw [sub_eq_add_neg, ← neg_smul]
  exact tvExtended_add_const_smul_constOneLp hbdd u (-c)

/-- Null-space characterization of `tvExtended Ω p` on bounded preconnected Lipschitz domains:
`tvExtended Ω p u = 0` if and only if `u` is a scalar multiple of `constOneLp Ω hbdd p`. -/
theorem tvExtended_eq_zero_iff {Ω : Opens Space3}
    (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : LpSpace Ω p) :
    tvExtended Ω p u = 0 ↔ ∃ c : ℝ, u = c • constOneLp Ω hbdd p := by
  constructor
  · intro htv0
    have hbv : TauCeti.MemBV volume Ω (u : Space3 → ℝ) := by
      by_contra hnot
      rw [tvExtended_of_not_memBV hnot] at htv0
      exact EReal.top_ne_zero htv0
    rw [tvExtended_of_memBV hbv] at htv0
    have hvar0 : TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ) = 0 :=
      EReal.coe_ennreal_eq_zero.mp htv0
    let v : TauCeti.BV volume Ω := TauCeti.BV.ofFunction (u : Space3 → ℝ) hbv
    have hv_var0 : TauCeti.totalVariationOn volume Ω (v : Space3 → ℝ) = 0 := by
      rwa [TauCeti.BV.totalVariationOn_ofFunction]
    obtain ⟨c, hc_ae⟩ :=
      (TauCeti.BV.totalVariationOn_eq_zero_iff_ae_eq_const_of_isLipschitzDomain Space2
        hlip hbdd hconn v).mp hv_var0
    refine ⟨c, Lp.ext ?_⟩
    have hu_ae : (u : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] fun _ ↦ c :=
      (TauCeti.BV.coeFn_ofFunction (u : Space3 → ℝ) hbv).symm.trans hc_ae
    filter_upwards [hu_ae, Lp.coeFn_smul c (constOneLp Ω hbdd p),
      coeFn_constOneLp Ω hbdd p] with x hx hsmul h1
    rw [hx, hsmul, Pi.smul_apply, h1, smul_eq_mul, mul_one]
  · rintro ⟨c, rfl⟩
    have hc := tvExtended_add_const_smul_constOneLp hbdd (0 : LpSpace Ω p) c
    simpa using hc

/-- Trivial intersection of the TV null space with `ker L`: on a bounded preconnected Lipschitz
domain `Ω`, if `constOneLp Ω hbdd p ∉ ker L`, then `tvExtended Ω p u = 0 ∧ L u = 0 ↔ u = 0`. -/
theorem tvExtended_eq_zero_and_apply_eq_zero_iff {Ω : Opens Space3}
    (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : LpSpace Ω p →L[ℝ] Y)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap) (u : LpSpace Ω p) :
    (tvExtended Ω p u = 0 ∧ L u = 0) ↔ u = 0 := by
  constructor
  · rintro ⟨htv0, hLu0⟩
    obtain ⟨c, rfl⟩ := (tvExtended_eq_zero_iff hlip hbdd hconn u).mp htv0
    rw [map_smul] at hLu0
    have hL1_ne : L (constOneLp Ω hbdd p) ≠ 0 := fun h0 ↦
      hker (LinearMap.mem_ker.mpr h0)
    rcases smul_eq_zero.mp hLu0 with rfl | h0
    · simp
    · exact (hL1_ne h0).elim
  · rintro rfl
    exact ⟨tvExtended_zero Ω p, map_zero L⟩

/-! ### 3. Poincaré-Wirtinger Inequality and Operator-Seminorm Coercivity -/

private lemma critical_sobolev_exponent_space3 :
    (3 / 2 : ℝ≥0∞)⁻¹ + (finrank ℝ Space3 : ℝ≥0∞)⁻¹ = 1 := by
  rw [finrank_euclideanSpace_fin,
    ENNReal.inv_div (Or.inl (by finiteness)) (Or.inl (by norm_num))]
  have hnn : (2 / 3 : ℝ≥0) + (3 : ℝ≥0)⁻¹ = 1 := by norm_num
  have hcoe := congrArg (fun x : ℝ≥0 ↦ (x : ℝ≥0∞)) hnn
  simpa [ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0),
    ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0)] using hcoe

/-- Combined BV-Sobolev and Poincaré-Wirtinger inequality on bounded preconnected Lipschitz
domains `Ω ⊂ Space3` for `p ≤ 3 / 2`: there exists `C > 0` such that
`‖u - (⨍_Ω u) • 𝟏‖_{L^p(Ω)} ≤ C · TV(u)` for all `u ∈ L^p(Ω)`. -/
theorem exists_norm_sub_average_le_tvExtended {Ω : Opens Space3}
    (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) {p : ℝ≥0∞}
    (hp : p ≤ 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : LpSpace Ω p,
      (((‖u - (⨍ x in (Ω : Set Space3), (u : Space3 → ℝ) x) •
          constOneLp Ω hbdd p‖ : ℝ)) : EReal) ≤
        (C : EReal) * tvExtended Ω p u := by
  rcases (Ω : Set Space3).eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    have hzero : ‖u - (⨍ x in (Ω : Set Space3), (u : Space3 → ℝ) x) •
        constOneLp Ω hbdd p‖ = 0 := by
      rw [Lp.norm_def]
      have hae : ((u - (⨍ x in (Ω : Set Space3), (u : Space3 → ℝ) x) •
          constOneLp Ω hbdd p : LpSpace Ω p) : Space3 → ℝ)
          =ᵐ[volume.restrict (Ω : Set Space3)] 0 := by
        simp [EventuallyEq, hempty]
      rw [eLpNorm_congr_ae hae, eLpNorm_zero, ENNReal.toReal_zero]
    rw [hzero]
    simpa using tvExtended_nonneg Ω p u
  have hvol0 : volume (Ω : Set Space3) ≠ 0 := (Ω.isOpen.measure_pos volume hne).ne'
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    TauCeti.BV.exists_setIntegral_sub_setAverage_le_of_isLipschitzDomain Space2
      hlip hbdd hconn subset_rfl hvol0
  obtain ⟨C₂, hC₂⟩ :=
    TauCeti.BV.exists_eLpNorm_le_of_isLipschitzDomain Space2
      (by finiteness : (3 / 2 : ℝ≥0∞) ≠ ∞) critical_sobolev_exponent_space3 hlip hbdd hp
  let C : ℝ := (C₂ : ℝ) * (C₁ + 1) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  by_cases hbv : TauCeti.MemBV volume Ω (u : Space3 → ℝ)
  · rw [tvExtended_of_memBV hbv]
    let c_u : ℝ := ⨍ x in (Ω : Set Space3), (u : Space3 → ℝ) x
    let w_lp : LpSpace Ω p := u - c_u • constOneLp Ω hbdd p
    have hw_ae : (w_lp : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
        fun x ↦ (u : Space3 → ℝ) x - c_u := by
      filter_upwards [Lp.coeFn_sub u (c_u • constOneLp Ω hbdd p),
        Lp.coeFn_smul c_u (constOneLp Ω hbdd p), coeFn_constOneLp Ω hbdd p] with x hsub hsm h1
      rw [hsub, Pi.sub_apply, hsm, Pi.smul_apply, h1, smul_eq_mul, mul_one]
    have hbv_const : TauCeti.MemBV volume Ω (fun _ : Space3 ↦ c_u) := by
      refine TauCeti.memBV_iff.mpr
        ⟨integrableOn_const (hs := hbdd.measure_lt_top.ne), ?_⟩
      rw [TauCeti.totalVariationOn_const]; exact ENNReal.zero_lt_top
    have hbv_w : TauCeti.MemBV volume Ω (w_lp : Space3 → ℝ) :=
      (TauCeti.memBV_congr_ae hw_ae).mpr (hbv.sub hbv_const)
    let v : TauCeti.BV volume Ω := TauCeti.BV.ofFunction (u : Space3 → ℝ) hbv
    let w : TauCeti.BV volume Ω := TauCeti.BV.ofFunction (w_lp : Space3 → ℝ) hbv_w
    have hv_ae : (v : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] (u : Space3 → ℝ) :=
      TauCeti.BV.coeFn_ofFunction _ hbv
    have hw_bv_ae : (w : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
        (w_lp : Space3 → ℝ) :=
      TauCeti.BV.coeFn_ofFunction _ hbv_w
    have hc_eq : (⨍ y in (Ω : Set Space3), (v : Space3 → ℝ) y) = c_u := by
      dsimp only [c_u]
      rw [setAverage_eq, setAverage_eq, integral_congr_ae hv_ae]
    have hw_l1 : ‖w.toL1‖ ≤ C₁ * (TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toReal := by
      rw [MeasureTheory.L1.norm_eq_integral_norm]
      have hint_eq : (∫ x in (Ω : Set Space3), ‖(w.toL1 : Space3 → ℝ) x‖) =
          ∫ x in (Ω : Set Space3), ‖(v : Space3 → ℝ) x - ⨍ y in (Ω : Set Space3), v y‖ := by
        rw [hc_eq]
        refine integral_congr_ae ?_
        filter_upwards [hw_bv_ae, hw_ae, hv_ae] with x hwx hwlp hvx
        rw [hwx, hwlp, hvx]
      rw [hint_eq]
      exact (hC₁ v).trans_eq (by rw [TauCeti.BV.totalVariationOn_ofFunction])
    have hw_tv : TauCeti.totalVariationOn volume Ω (w : Space3 → ℝ) =
        TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ) := by
      have hw_add : (w : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
          fun x ↦ (u : Space3 → ℝ) x + (-c_u) := by
        filter_upwards [hw_bv_ae, hw_ae] with x h1 h2
        rw [h1, h2, sub_eq_add_neg]
      rw [TauCeti.totalVariationOn_congr_ae hw_add, TauCeti.totalVariationOn_add_const]
    have hw_norm : ‖w‖ ≤
        (C₁ + 1) * (TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toReal := by
      rw [TauCeti.BV.norm_def, hw_tv]
      linarith
    have henorm_w := hC₂ w
    have hrhs_fin : (C₂ : ℝ≥0∞) * ‖w‖ₑ ≠ ∞ := by finiteness
    have hto := ENNReal.toReal_mono hrhs_fin henorm_w
    rw [eLpNorm_congr_ae hw_bv_ae, ← Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal,
      toReal_eNorm] at hto
    have hreal_le : ‖w_lp‖ ≤
        C * (TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toReal := by
      have h1 : ‖w_lp‖ ≤ (C₂ : ℝ) * ((C₁ + 1) *
          (TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toReal) :=
        hto.trans (mul_le_mul_of_nonneg_left hw_norm C₂.coe_nonneg)
      have htv_nn : 0 ≤ (TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ)).toReal :=
        ENNReal.toReal_nonneg
      dsimp only [C]
      nlinarith
    have hfin_tv : TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ) ≠ ∞ :=
      hbv.totalVariationOn_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin_tv, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hreal_le
  · rw [tvExtended_of_not_memBV hbv, EReal.coe_mul_top_of_pos hC_pos]
    exact le_top

/-- Zero-mean Poincaré-Wirtinger corollary: on a bounded preconnected Lipschitz domain
`Ω ⊂ Space3` with `p ≤ 3 / 2`, there exists `C > 0` such that `‖u‖_{L^p(Ω)} ≤ C · TV(u)` for
all `u ∈ L^p(Ω)` satisfying `∫_Ω u = 0`. -/
theorem exists_norm_le_tvExtended_of_integral_eq_zero {Ω : Opens Space3}
    (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) {p : ℝ≥0∞}
    (hp : p ≤ 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : LpSpace Ω p,
      ∫ x in (Ω : Set Space3), (u : Space3 → ℝ) x = 0 →
        (((‖u‖ : ℝ)) : EReal) ≤ (C : EReal) * tvExtended Ω p u := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_sub_average_le_tvExtended hlip hbdd hconn hp
  refine ⟨C, hC_pos, fun u hint0 ↦ ?_⟩
  have havg0 : (⨍ x in (Ω : Set Space3), (u : Space3 → ℝ) x) = 0 := by
    rw [setAverage_eq, hint0, smul_zero]
  have h := hC u
  rwa [havg0, zero_smul, sub_zero] at h

/-- Operator-seminorm coercivity in `LpSpace Ω p` (`1 ≤ p ≤ 3 / 2`): on a bounded preconnected
Lipschitz domain `Ω ⊂ Space3`, if `constOneLp Ω hbdd p ∉ ker L`, then there exists `C > 0` such
that `‖u‖_{L^p(Ω)} ≤ C * (‖L u‖ + (tvExtended Ω p u).toReal)` whenever `tvExtended Ω p u ≠ ⊤`. -/
theorem exists_norm_le_apply_add_tvExtended {Ω : Opens Space3}
    (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≤ 3 / 2) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : LpSpace Ω p →L[ℝ] Y)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : LpSpace Ω p,
      tvExtended Ω p u ≠ ⊤ → ‖u‖ ≤ C * (‖L u‖ + (tvExtended Ω p u).toReal) := by
  obtain ⟨C_pw, hC_pw, hpw⟩ := exists_norm_sub_average_le_tvExtended hlip hbdd hconn hp
  let e₁ := constOneLp Ω hbdd p
  have hLe₁_ne : L e₁ ≠ 0 := fun h0 ↦ hker (LinearMap.mem_ker.mpr h0)
  have hLe₁_pos : 0 < ‖L e₁‖ := norm_pos_iff.mpr hLe₁_ne
  let K₁ : ℝ := ‖e₁‖ / ‖L e₁‖
  let K₂ : ℝ := (1 + K₁ * ‖L‖) * C_pw
  let C : ℝ := max K₁ K₂ + 1
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₂_pos : 0 < K₂ := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun u hu_top ↦ ?_⟩
  let c_u : ℝ := ⨍ x in (Ω : Set Space3), (u : Space3 → ℝ) x
  let w : LpSpace Ω p := u - c_u • e₁
  have htv_coe : tvExtended Ω p u = (((tvExtended Ω p u).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hu_top (tvExtended_ne_bot Ω p u)).symm
  have htv_nn : 0 ≤ (tvExtended Ω p u).toReal := EReal.toReal_nonneg (tvExtended_nonneg Ω p u)
  have hw_le : ‖w‖ ≤ C_pw * (tvExtended Ω p u).toReal := by
    have h1 := hpw u
    rw [htv_coe, ← EReal.coe_mul] at h1
    exact EReal.coe_le_coe_iff.mp h1
  have hc_mul : |c_u| * ‖L e₁‖ ≤ ‖L u‖ + ‖L‖ * ‖w‖ := by
    have hsub : c_u • L e₁ = L u - L w := by
      rw [← map_smul, ← map_sub]
      congr 1
      dsimp [w]; abel
    calc |c_u| * ‖L e₁‖ = ‖c_u • L e₁‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖L u - L w‖ := by rw [hsub]
      _ ≤ ‖L u‖ + ‖L w‖ := norm_sub_le _ _
      _ ≤ ‖L u‖ + ‖L‖ * ‖w‖ := by linarith [L.le_opNorm w]
  have hc_le : |c_u| ≤ (‖L u‖ + ‖L‖ * ‖w‖) / ‖L e₁‖ :=
    (le_div_iff₀ hLe₁_pos).mpr hc_mul
  have hu_split : u = w + c_u • e₁ := by dsimp [w]; abel
  have h1K : 0 ≤ 1 + K₁ * ‖L‖ := by positivity
  have hstep : ‖u‖ ≤ K₁ * ‖L u‖ + K₂ * (tvExtended Ω p u).toReal := by
    calc ‖u‖ = ‖w + c_u • e₁‖ := by rw [hu_split]
      _ ≤ ‖w‖ + ‖c_u • e₁‖ := norm_add_le _ _
      _ = ‖w‖ + |c_u| * ‖e₁‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖w‖ + ((‖L u‖ + ‖L‖ * ‖w‖) / ‖L e₁‖) * ‖e₁‖ := by
          linarith [mul_le_mul_of_nonneg_right hc_le (norm_nonneg e₁)]
      _ = K₁ * ‖L u‖ + (1 + K₁ * ‖L‖) * ‖w‖ := by dsimp [K₁]; ring
      _ ≤ K₁ * ‖L u‖ + (1 + K₁ * ‖L‖) * (C_pw * (tvExtended Ω p u).toReal) := by
          linarith [mul_le_mul_of_nonneg_left hw_le h1K]
      _ = K₁ * ‖L u‖ + K₂ * (tvExtended Ω p u).toReal := by dsimp [K₂]; ring
  have hK₁C : K₁ ≤ C := (le_max_left K₁ K₂).trans (by linarith)
  have hK₂C : K₂ ≤ C := (le_max_right K₁ K₂).trans (by linarith)
  calc ‖u‖ ≤ K₁ * ‖L u‖ + K₂ * (tvExtended Ω p u).toReal := hstep
    _ ≤ C * ‖L u‖ + C * (tvExtended Ω p u).toReal :=
        add_le_add (mul_le_mul_of_nonneg_right hK₁C (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hK₂C htv_nn)
    _ = C * (‖L u‖ + (tvExtended Ω p u).toReal) := by ring

/-! ### 4. Rellich-Kondrachov Precompactness and `IsTVMinimizingSolution` Existence -/

/-- Rellich-Kondrachov sequential precompactness in `LpSpace Ω p` (`1 ≤ p < 3 / 2`) on bounded
Lipschitz domains `Ω ⊂ Space3`: every sequence with bounded `L¹(Ω)` norms and bounded
`tvExtended Ω p` admits a strongly convergent subsequence in `LpSpace Ω p` whose limit satisfies
the same `tvExtended` bound. -/
theorem exists_convergent_subseq_of_bdd_l1_and_tvExtended {Ω : Opens Space3}
    (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p < 3 / 2) {u_seq : ℕ → LpSpace Ω p} {B M : ℝ}
    (hl1 : ∀ n, ‖lpToL1CLM Ω hbdd p (u_seq n)‖ ≤ B)
    (htv : ∀ n, tvExtended Ω p (u_seq n) ≤ (M : EReal)) :
    ∃ (u : LpSpace Ω p) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (u_seq ∘ φ) atTop (𝓝 u) ∧ tvExtended Ω p u ≤ (M : EReal) := by
  have hp_ne_top : p ≠ ∞ := (hp.trans (by finiteness : (3 / 2 : ℝ≥0∞) < ∞)).ne
  have hsub : 1 < p⁻¹ + (finrank ℝ Space3 : ℝ≥0∞)⁻¹ := by
    have hinv_lt : (3 / 2 : ℝ≥0∞)⁻¹ < p⁻¹ := ENNReal.inv_lt_inv.mpr hp
    calc (1 : ℝ≥0∞) = (3 / 2 : ℝ≥0∞)⁻¹ + (finrank ℝ Space3 : ℝ≥0∞)⁻¹ :=
          critical_sobolev_exponent_space3.symm
      _ < p⁻¹ + (finrank ℝ Space3 : ℝ≥0∞)⁻¹ :=
          ENNReal.add_lt_add_right (by rw [finrank_euclideanSpace_fin]; simp) hinv_lt
  obtain ⟨K, hKcpt, hK_ae⟩ :=
    TauCeti.BV.exists_isCompactOperator_of_isLipschitzDomain Space2 hp_ne_top hsub hlip hbdd
  have hbv_seq : ∀ n, TauCeti.MemBV volume Ω (u_seq n : Space3 → ℝ) := by
    intro n
    by_contra hnot
    have htop := htv n
    rw [tvExtended_of_not_memBV hnot] at htop
    exact (EReal.coe_lt_top M).not_ge htop
  let v_seq : ℕ → TauCeti.BV volume Ω :=
    fun n ↦ TauCeti.BV.ofFunction (u_seq n : Space3 → ℝ) (hbv_seq n)
  have hKv_eq : ∀ n, K (v_seq n) = u_seq n := by
    intro n
    apply Lp.ext
    exact (hK_ae (v_seq n)).trans (TauCeti.BV.coeFn_ofFunction _ (hbv_seq n))
  let R : ℝ := max B 0 + max M 0
  have hv_ball : ∀ n, v_seq n ∈ Metric.closedBall (0 : TauCeti.BV volume Ω) R := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right, TauCeti.BV.norm_def,
      TauCeti.BV.totalVariationOn_ofFunction]
    have hl1_eq : (v_seq n).toL1 = lpToL1CLM Ω hbdd p (u_seq n) := by
      apply Lp.ext
      exact (TauCeti.BV.coeFn_ofFunction _ (hbv_seq n)).trans
        (coeFn_lpToL1CLM Ω hbdd p (u_seq n)).symm
    have htv_le : (TauCeti.totalVariationOn volume Ω (u_seq n : Space3 → ℝ)).toReal ≤ max M 0 := by
      have h1 := htv n
      rw [tvExtended_of_memBV (hbv_seq n)] at h1
      have hfin : TauCeti.totalVariationOn volume Ω (u_seq n : Space3 → ℝ) ≠ ∞ :=
        (hbv_seq n).totalVariationOn_lt_top.ne
      rw [← ENNReal.ofReal_toReal hfin, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg] at h1
      exact (EReal.coe_le_coe_iff.mp h1).trans (le_max_left M 0)
    have hl1_le : ‖(v_seq n).toL1‖ ≤ max B 0 := by
      rw [hl1_eq]; exact (hl1 n).trans (le_max_left B 0)
    exact add_le_add hl1_le htv_le
  have hK_cpt_set : IsCompact (closure (K '' Metric.closedBall 0 R)) :=
    hKcpt.isCompact_closure_image_closedBall R
  have hu_mem : ∀ n, u_seq n ∈ closure (K '' Metric.closedBall 0 R) := fun n ↦
    subset_closure ⟨v_seq n, hv_ball n, hKv_eq n⟩
  obtain ⟨u, -, φ, hφ, hlim⟩ := hK_cpt_set.tendsto_subseq hu_mem
  have hcl : IsClosed (tvExtended Ω p ⁻¹' Set.Iic (M : EReal)) :=
    (lowerSemicontinuous_tvExtended hbdd p).isClosed_preimage (M : EReal)
  have hu_tv : tvExtended Ω p u ≤ (M : EReal) :=
    hcl.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ htv (φ k))
  exact ⟨u, φ, hφ, hlim, hu_tv⟩

/-- `L^p`-bounded Rellich-Kondrachov sequential precompactness in `LpSpace Ω p` (`1 ≤ p < 3 / 2`):
every sequence with bounded `L^p(Ω)` norms and bounded `tvExtended Ω p` admits a strongly
convergent subsequence in `LpSpace Ω p`. -/
theorem exists_convergent_subseq_of_bdd_norm_and_tvExtended {Ω : Opens Space3}
    (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p < 3 / 2) {u_seq : ℕ → LpSpace Ω p} {B M : ℝ}
    (hnorm : ∀ n, ‖u_seq n‖ ≤ B)
    (htv : ∀ n, tvExtended Ω p (u_seq n) ≤ (M : EReal)) :
    ∃ (u : LpSpace Ω p) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (u_seq ∘ φ) atTop (𝓝 u) ∧ tvExtended Ω p u ≤ (M : EReal) := by
  have hl1 : ∀ n, ‖lpToL1CLM Ω hbdd p (u_seq n)‖ ≤ ‖lpToL1CLM Ω hbdd p‖ * max B 0 := fun n ↦
    ((lpToL1CLM Ω hbdd p).le_opNorm (u_seq n)).trans
      (mul_le_mul_of_nonneg_left ((hnorm n).trans (le_max_left B 0)) (norm_nonneg _))
  exact exists_convergent_subseq_of_bdd_l1_and_tvExtended hlip hbdd hp hl1 htv

/-- Existence of a nonnegative total-variation-minimising exact solution `u†` of `L u = f_bar`
(`IsTVMinimizingSolution`) on a bounded preconnected Lipschitz domain `Ω ⊂ Space3` in the
subcritical range `1 ≤ p < 3 / 2`, provided `constOneLp Ω hbdd p ∉ ker L` and the exact equation
admits at least one finite-TV nonnegative solution. -/
theorem exists_isTVMinimizingSolution {Ω : Opens Space3}
    (hlip : (Ω : Set Space3).IsLipschitzDomain Space2)
    (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hconn : IsPreconnected (Ω : Set Space3)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p < 3 / 2) (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f_bar : LpSpace Ω 1)
    (hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap)
    (hfeas : ∃ u₀ ∈ lpNonnegCone Ω p, tvExtended Ω p u₀ ≠ ⊤ ∧ L u₀ = f_bar) :
    ∃ u_dag, IsTVMinimizingSolution Ω p L f_bar u_dag := by
  let S : Set (LpSpace Ω p) :=
    {u | u ∈ lpNonnegCone Ω p ∧ tvExtended Ω p u ≠ ⊤ ∧ L u = f_bar}
  obtain ⟨u₀, hu₀_cone, hu₀_tv, hu₀_L⟩ := hfeas
  have hS_ne : S.Nonempty := ⟨u₀, hu₀_cone, hu₀_tv, hu₀_L⟩
  let valSet : Set ℝ := (fun u ↦ (tvExtended Ω p u).toReal) '' S
  have hval_ne : valSet.Nonempty := hS_ne.image _
  have hval_bdd : BddBelow valSet :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact EReal.toReal_nonneg (tvExtended_nonneg Ω p u)⟩
  let m : ℝ := sInf valSet
  have hmin_seq : ∀ n : ℕ, ∃ u ∈ S,
      (tvExtended Ω p u).toReal < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : m < m + 1 / ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨y, ⟨u, huS, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hval_ne hlt
    exact ⟨u, huS, hy⟩
  choose u_seq hu_mem hu_lt using hmin_seq
  obtain ⟨C_coerc, hC_coerc_pos, hcoerc⟩ :=
    exists_norm_le_apply_add_tvExtended hlip hbdd hconn hp.le L hker
  have htv_bdd : ∀ n, tvExtended Ω p (u_seq n) ≤ ((m + 1 : ℝ) : EReal) := by
    intro n
    rcases hu_mem n with ⟨-, htop, -⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have htr_le : (tvExtended Ω p (u_seq n)).toReal ≤ m + 1 := (hu_lt n).le.trans (by linarith)
    rw [← EReal.coe_toReal htop (tvExtended_ne_bot Ω p (u_seq n))]
    exact EReal.coe_le_coe_iff.mpr htr_le
  have hnorm_bdd : ∀ n, ‖u_seq n‖ ≤ C_coerc * (‖f_bar‖ + (m + 1)) := by
    intro n
    rcases hu_mem n with ⟨-, htop, hLu⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have htr_le : (tvExtended Ω p (u_seq n)).toReal ≤ m + 1 := (hu_lt n).le.trans (by linarith)
    refine (hcoerc (u_seq n) htop).trans ?_
    rw [hLu]
    exact mul_le_mul_of_nonneg_left (by linarith) hC_coerc_pos.le
  obtain ⟨u_dag, φ, hφ, hlim, htv_dag_bdd⟩ :=
    exists_convergent_subseq_of_bdd_norm_and_tvExtended hlip hbdd hp hnorm_bdd htv_bdd
  have hdag_cone : u_dag ∈ lpNonnegCone Ω p :=
    (isClosed_lpNonnegCone Ω p).mem_of_tendsto hlim
      (Filter.Eventually.of_forall fun k ↦ (hu_mem (φ k)).1)
  have hdag_L : L u_dag = f_bar := by
    have hL_lim : Tendsto (fun k ↦ L (u_seq (φ k))) atTop (𝓝 (L u_dag)) :=
      (L.continuous.tendsto u_dag).comp hlim
    have hL_const : Tendsto (fun k ↦ L (u_seq (φ k))) atTop (𝓝 f_bar) := by
      simp [(hu_mem _).2.2]
    exact tendsto_nhds_unique hL_lim hL_const
  have hdag_tv_le_m : tvExtended Ω p u_dag ≤ (m : EReal) := by
    have hdag_top : tvExtended Ω p u_dag ≠ ⊤ :=
      (htv_dag_bdd.trans_lt (EReal.coe_lt_top _)).ne
    rw [← EReal.coe_toReal hdag_top (tvExtended_ne_bot Ω p u_dag), EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcl : IsClosed (tvExtended Ω p ⁻¹' Set.Iic ((m + ε : ℝ) : EReal)) :=
      (lowerSemicontinuous_tvExtended hbdd p).isClosed_preimage ((m + ε : ℝ) : EReal)
    have hδ : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hev : ∀ᶠ k in atTop, u_seq (φ k) ∈ tvExtended Ω p ⁻¹' Set.Iic ((m + ε : ℝ) : EReal) := by
      filter_upwards [hδ.eventually (gt_mem_nhds hε)] with k hk
      change tvExtended Ω p (u_seq (φ k)) ≤ ((m + ε : ℝ) : EReal)
      rw [← EReal.coe_toReal (hu_mem (φ k)).2.1 (tvExtended_ne_bot Ω p _), EReal.coe_le_coe_iff]
      linarith [hu_lt (φ k)]
    have hmem := hcl.mem_of_tendsto hlim hev
    change tvExtended Ω p u_dag ≤ ((m + ε : ℝ) : EReal) at hmem
    rwa [← EReal.coe_toReal hdag_top (tvExtended_ne_bot Ω p u_dag), EReal.coe_le_coe_iff] at hmem
  have hdag_top : tvExtended Ω p u_dag ≠ ⊤ :=
    (hdag_tv_le_m.trans_lt (EReal.coe_lt_top m)).ne
  refine ⟨u_dag, isTVMinimizingSolution_iff.mpr
    ⟨hdag_cone, hdag_top, hdag_L, fun u hu_cone hu_L ↦ ?_⟩⟩
  by_cases hu_top : tvExtended Ω p u = ⊤
  · rw [hu_top]; exact le_top
  · have hm_le : m ≤ (tvExtended Ω p u).toReal :=
      csInf_le hval_bdd ⟨u, ⟨hu_cone, hu_top, hu_L⟩, rfl⟩
    refine hdag_tv_le_m.trans ?_
    rw [← EReal.coe_toReal hu_top (tvExtended_ne_bot Ω p u)]
    exact EReal.coe_le_coe_iff.mpr hm_le

/-- Positivity of exact noise-free data `f_bar`: when `L` maps `lpNonnegCone Ω p` into
`lpNonnegCone Ω 1` and `u_dag` is a TV-minimising exact solution (`IsTVMinimizingSolution`), the
exact data `f_bar` belongs to `lpNonnegCone Ω 1`. -/
theorem mem_lpNonnegCone_of_isTVMinimizingSolution {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f_bar : LpSpace Ω 1} {u_dag : LpSpace Ω p}
    (hpos : ∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1)
    (hdag : IsTVMinimizingSolution Ω p L f_bar u_dag) :
    f_bar ∈ lpNonnegCone Ω 1 := by
  rcases isTVMinimizingSolution_iff.mp hdag with ⟨hdag_cone, -, rfl, -⟩
  exact hpos u_dag hdag_cone

end Papers.arxiv_2108_03642
