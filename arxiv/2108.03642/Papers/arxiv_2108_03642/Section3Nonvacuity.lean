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

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Papers.arxiv_2108_03642.FidelityCoercivity
public import Papers.arxiv_2108_03642.TotalVariationReg

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.BoundedVariation.TotalVariation
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Section 3 Joint Non-Vacuity Witness and Shared Cube Bump Helpers

This module provides an explicit genuine-carrier witness on the centered cube
`Ω = rectDomain (1 / 2) (1 / 2) (1 / 2) = (-1 / 4, 1 / 4)³` (`p = 5 / 4 ∈ (1, 3 / 2)`) under
standard Lean axioms:

* **Joint Section 3 non-vacuity witness** (`exists_joint_nonvacuous_section3_instance`):
  a genuine spatially varying forward operator `L = lightSheetCLM Ω hbdd p l h` built from smooth
  nonnegative symmetric compactly supported PSFs (`constOneLp ∉ ker L`), together with a
  non-constant ground truth `u_dag` and nonzero source dual variable `μ_dag ≠ 0` satisfying
  `IsTVMinimizingSolution`, simplex normalization, `0 < tvExtended < ⊤`, and
  `SatisfiesSourceCondition`.
* **Shared cube/bump building blocks** (`sec1_source_pair_props` and auxiliary cube integration
  and bump lemmas) reused by `NonuniquenessCounterexample` and `VariationalCounterexamples`.

## Main declarations

* `Papers.arxiv_2108_03642.exists_joint_nonvacuous_section3_instance`: joint non-vacuity
  witness for the Section 3 variational framework with non-constant `u_dag` and `μ_dag ≠ 0`.

## Source correspondence

* `arXiv:2108.03642v1`, Section 3.1 (``): Section 3.1 source-condition and
  TV-minimising variational setup.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

private noncomputable def space3ProdEquiv : Space3 ≃ᵐ (ℝ × ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans (TauCeti.finThreeArrow (β := ℝ))

private lemma space3ProdEquiv_apply (p : Space3) : space3ProdEquiv p = (p 0, p 1, p 2) := by
  simp [space3ProdEquiv, TauCeti.finThreeArrow_apply]

private lemma cube_rect_eq_preimage (r : ℝ) :
    (rectDomain (2 * r) (2 * r) (2 * r) : Set Space3) =
      space3ProdEquiv ⁻¹' (Ioo (-r) r ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r)) := by
  ext p; simp only [rectDomain_coe, mem_ofPred_eq, mem_preimage, mem_prod, mem_Ioo,
    space3ProdEquiv_apply]
  rw [show -(2 * r) / 2 = -r by ring, show (2 * r) / 2 = r by ring]

private lemma cube_measurePreserving :
    MeasurePreserving space3ProdEquiv (volume : Measure Space3)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
  have h1 : MeasurePreserving (TauCeti.finThreeArrow (β := ℝ)) (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) := by
    simpa [MeasureTheory.volume_pi] using
      TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ)
  exact h1.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

private lemma integral_cube_prod3 {r : ℝ} (f₀ f₁ f₂ : ℝ → ℝ) :
    ∫ p in (rectDomain (2 * r) (2 * r) (2 * r) : Set Space3), f₀ (p 0) * f₁ (p 1) * f₂ (p 2) =
      (∫ x in Ioo (-r) r, f₀ x) * (∫ y in Ioo (-r) r, f₁ y) * (∫ z in Ioo (-r) r, f₂ z) := by
  have h1 : ∫ p in (rectDomain (2 * r) (2 * r) (2 * r) : Set Space3),
      f₀ (p 0) * f₁ (p 1) * f₂ (p 2) =
      ∫ xyz in (Ioo (-r) r ×ˢ (Ioo (-r) r ×ˢ Ioo (-r) r)),
        f₀ xyz.1 * (f₁ xyz.2.1 * f₂ xyz.2.2) ∂(volume.prod (volume.prod volume)) := by
    rw [cube_rect_eq_preimage r, ← cube_measurePreserving.setIntegral_preimage_emb
      space3ProdEquiv.measurableEmbedding
      (fun xyz : ℝ × ℝ × ℝ ↦ f₀ xyz.1 * (f₁ xyz.2.1 * f₂ xyz.2.2)) _]
    exact setIntegral_congr_fun
      (cube_rect_eq_preimage r ▸ (rectDomain (2 * r) (2 * r) (2 * r)).isOpen.measurableSet)
      fun p _ ↦ by simp [space3ProdEquiv_apply, mul_assoc]
  rw [h1, MeasureTheory.setIntegral_prod_mul f₀ (fun yz : ℝ × ℝ ↦ f₁ yz.1 * f₂ yz.2)
    (Ioo (-r) r) (Ioo (-r) r ×ˢ Ioo (-r) r),
    MeasureTheory.setIntegral_prod_mul f₁ f₂ (Ioo (-r) r) (Ioo (-r) r), mul_assoc]

theorem integral_cube_x_only (f : ℝ → ℝ) :
    ∫ q in (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3), f (q 0) =
      (1 / 4 : ℝ) * ∫ x in Ioo (-1 / 4 : ℝ) (1 / 4), f x := by
  have hrect : rectDomain (1 / 2) (1 / 2) (1 / 2) =
      rectDomain (2 * (1 / 4 : ℝ)) (2 * (1 / 4 : ℝ)) (2 * (1 / 4 : ℝ)) := by congr 1 <;> norm_num
  have h1 : ∫ q in (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3), f (q 0) =
      ∫ q in (rectDomain (2 * (1 / 4 : ℝ)) (2 * (1 / 4 : ℝ)) (2 * (1 / 4 : ℝ)) : Set Space3),
        f (q 0) * (fun _ ↦ (1 : ℝ)) (q 1) * (fun _ ↦ (1 : ℝ)) (q 2) := by rw [← hrect]; simp
  rw [h1, integral_cube_prod3 f (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))]
  simp only [setIntegral_const, smul_eq_mul, mul_one, show -(1 / 4 : ℝ) = -1 / 4 by ring,
    show volume.real (Ioo (-1 / 4 : ℝ) (1 / 4)) = 1 / 2 by
      simp [Measure.real, Real.volume_Ioo]; norm_num]; ring

theorem integrableOn_of_continuous_on_cube {F : Space3 → ℝ} (hF : Continuous F) :
    IntegrableOn F (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3) volume :=
  (hF.continuousOn.integrableOn_compact
    (isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)).isCompact_closure).mono_set subset_closure

private lemma setIntegral_Ioo_pos_of_cont_pos {a b : ℝ} {f : ℝ → ℝ}
    (hcont : Continuous f) (hnn : ∀ x, 0 ≤ f x) (hpos : ∃ x ∈ Ioo a b, 0 < f x) :
    0 < ∫ x in Ioo a b, f x := by
  rcases hpos with ⟨x₀, hx₀, hf₀⟩
  rw [← integral_indicator measurableSet_Ioo]
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ indicator_nonneg (fun y _ ↦ hnn y) x)
    ((integrable_indicator_iff measurableSet_Ioo).mpr
      (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self))).mpr ?_
  exact lt_of_lt_of_le ((isOpen_Ioo.inter (isOpen_Ioi.preimage hcont)).measure_pos volume
    ⟨x₀, hx₀, hf₀⟩) (measure_mono fun x hx ↦ by
      rw [Function.mem_support, indicator_of_mem hx.1]; exact (mem_Ioi.mp hx.2).ne')

theorem integral_mul_deriv_x_le_totalVariationOn
    (Ψ : ℝ → ℝ) (hΨ_cd : ContDiff ℝ (⊤ : ℕ∞) Ψ)
    (hΨ_supp : tsupport Ψ ⊆ Ioo (-1 / 4 : ℝ) (1 / 4)) (hΨ_bnd : ∀ s, |Ψ s| ≤ 1)
    (v : Space3 → ℝ)
    (hv_int : IntegrableOn v (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3) volume) :
    ENNReal.ofReal (∫ q in (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3),
        v q * deriv Ψ (q 0)) ≤
      TauCeti.totalVariationOn volume (rectDomain (1 / 2) (1 / 2) (1 / 2)) v := by
  let Ω := rectDomain (1 / 2) (1 / 2) (1 / 2)
  let b : ℕ → ContDiffBump (0 : ℝ) := fun k ↦
    ⟨1 / 4 - 1 / (8 * (k + 1 : ℝ)), 1 / 4 - 1 / (16 * (k + 1 : ℝ)),
      by linarith [(one_div_le_one_div (by positivity) (by positivity)).mpr
            (by linarith [Nat.cast_nonneg (α := ℝ) k] : (8 : ℝ) ≤ 8 * (k + 1 : ℝ))],
      by linarith [(one_div_lt_one_div (by positivity) (by positivity)).mpr
            (by linarith [Nat.cast_nonneg (α := ℝ) k] : 8 * (k + 1 : ℝ) < 16 * (k + 1 : ℝ))]⟩
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  let ξfun : ℕ → Space3 → Space3 := fun k q ↦
    (Ψ (q 0) * (b k : ℝ → ℝ) (q 1) * (b k : ℝ → ℝ) (q 2)) • EuclideanSpace.single 0 (1 : ℝ)
  have hξ_tsupp : ∀ k, tsupport (ξfun k) ⊆ (Ω : Set Space3) := fun k ↦ by
    refine (closure_minimal (fun q hq ↦ by
      have hp : Ψ (q 0) * (b k : ℝ → ℝ) (q 1) * (b k : ℝ → ℝ) (q 2) ≠ 0 :=
        fun hz ↦ hq (by simp [ξfun, hz])
      rcases mul_ne_zero_iff.mp hp with ⟨h01, h2⟩; rcases mul_ne_zero_iff.mp h01 with ⟨h0, h1⟩
      exact ⟨subset_tsupport _ h0, subset_tsupport _ h1, subset_tsupport _ h2⟩)
      (((isClosed_tsupport Ψ).preimage p0.continuous).inter
        (((isClosed_tsupport (b k : ℝ → ℝ)).preimage p1.continuous).inter
          ((isClosed_tsupport (b k : ℝ → ℝ)).preimage p2.continuous)))).trans fun q hq ↦ ?_
    have hb_in : ∀ {t : ℝ}, t ∈ tsupport (b k : ℝ → ℝ) → t ∈ Ioo (-1 / 4 : ℝ) (1 / 4) :=
      fun {t} ht ↦ by
        have ht' : t ∈ Metric.closedBall (0 : ℝ) (b k).rOut := by
          simpa [(b k).tsupport_eq] using ht
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le,
          show (b k).rOut = 1 / 4 - 1 / (16 * (k + 1 : ℝ)) from rfl] at ht'
        have : (0 : ℝ) < 1 / (16 * (k + 1 : ℝ)) := by positivity
        exact ⟨by linarith, by linarith⟩
    rw [SetLike.mem_coe, mem_rectDomain_iff, show -(1 / 2 : ℝ) / 2 = -1 / 4 by norm_num,
      show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]
    exact ⟨hΨ_supp hq.1, hb_in hq.2.1, hb_in hq.2.2⟩
  let ξ : ℕ → TestFunction Ω Space3 ⊤ := fun k ↦
    TestFunction.mk (ξfun k)
      ((((hΨ_cd.comp p0.contDiff).mul ((b k).contDiff.comp p1.contDiff)).mul
        ((b k).contDiff.comp p2.contDiff)).smul contDiff_const)
      (HasCompactSupport.of_support_subset_isCompact
        (isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)).isCompact_closure
        ((subset_tsupport _).trans ((hξ_tsupp k).trans subset_closure))) (hξ_tsupp k)
  have hξ_bnd : ∀ k q, ‖ξ k q‖ ≤ 1 := fun k q ↦ by
    change ‖ξfun k q‖ ≤ 1; dsimp [ξfun]
    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, abs_mul, abs_mul,
      abs_of_nonneg ((b k).nonneg' (q 1)), abs_of_nonneg ((b k).nonneg' (q 2))]
    have h01 := (mul_le_mul (hΨ_bnd (q 0)) ((b k).le_one (x := q 1)) ((b k).nonneg' _)
      zero_le_one).trans_eq (mul_one _)
    exact (mul_le_mul h01 ((b k).le_one (x := q 2)) ((b k).nonneg' _)
      zero_le_one).trans_eq (mul_one _)
  have hdiv : ∀ k q, TestFunction.divergenceCLM (ξ k) q =
      deriv Ψ (q 0) * ((b k : ℝ → ℝ) (q 1) * (b k : ℝ → ℝ) (q 2)) := fun k q ↦ by
    let bs := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [TestFunction.divergenceCLM_apply_eq_sum bs (ξ k) q]
    have hrep : ∀ m y, bs.repr (ξ k y) m = (ξfun k y) m := fun m y ↦ by
      change (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr (ξfun k y) m = (ξfun k y) m
      rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [Finset.sum_eq_single 0 (fun m _ hm ↦ by
      have hfn : (fun y : Space3 ↦ bs.repr (ξ k y) m) = 0 := by
        ext y; rw [hrep m y]; dsimp [ξfun]
        have hsm : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space3) m = 0 := by
          change (PiLp.single 2 (0 : Fin 3) (1 : ℝ) : Space3) m = 0
          rw [PiLp.single_apply, ite_eq_right_iff]; exact fun h ↦ (hm h).elim
        change (Ψ (y 0) * (b k : ℝ → ℝ) (y 1) * (b k : ℝ → ℝ) (y 2)) *
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space3) m = 0
        rw [hsm, mul_zero]
      rw [hfn]; exact ((hasFDerivAt_const (0 : ℝ) q).hasLineDerivAt (bs m)).lineDeriv)
      (fun h ↦ (h (Finset.mem_univ 0)).elim)]
    have h0_fn : (fun y : Space3 ↦ bs.repr (ξ k y) 0) =
        fun y ↦ Ψ (y 0) * ((b k : ℝ → ℝ) (y 1) * (b k : ℝ → ℝ) (y 2)) := by
      ext y; rw [hrep 0 y]; dsimp [ξfun]
      have hs0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space3) 0 = 1 := by
        change (PiLp.single 2 (0 : Fin 3) (1 : ℝ) : Space3) 0 = 1; simp
      change (Ψ (y 0) * (b k : ℝ → ℝ) (y 1) * (b k : ℝ → ℝ) (y 2)) *
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space3) 0 = _
      rw [hs0, mul_one, mul_assoc]
    have hbs0 : bs 0 = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      simp [bs, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [h0_fn]
    refine HasLineDerivAt.lineDeriv ?_
    change HasDerivAt (fun t : ℝ ↦ Ψ ((q + t • bs 0) 0) *
      ((b k : ℝ → ℝ) ((q + t • bs 0) 1) * (b k : ℝ → ℝ) ((q + t • bs 0) 2))) _ 0
    have hline : (fun t : ℝ ↦ Ψ ((q + t • bs 0) 0) *
        ((b k : ℝ → ℝ) ((q + t • bs 0) 1) * (b k : ℝ → ℝ) ((q + t • bs 0) 2))) =
        fun t ↦ Ψ (q 0 + t) * ((b k : ℝ → ℝ) (q 1) * (b k : ℝ → ℝ) (q 2)) := by
      ext t; rw [hbs0]; simp
    rw [hline]
    have hψ' : HasDerivAt (fun t : ℝ ↦ Ψ (q 0 + t)) (deriv Ψ (q 0)) 0 := by
      have hd : HasDerivAt Ψ (deriv Ψ (q 0 + id (0 : ℝ))) (q 0 + id (0 : ℝ)) := by
        simpa using ((hΨ_cd.differentiable (by simp)).differentiableAt (x := q 0)).hasDerivAt
      simpa [Function.comp_def, add_zero] using
        hd.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (q 0))
    exact hψ'.mul_const ((b k : ℝ → ℝ) (q 1) * (b k : ℝ → ℝ) (q 2))
  have hle_k : ∀ k, ENNReal.ofReal (∫ q in (Ω : Set Space3),
      v q * (deriv Ψ (q 0) * ((b k : ℝ → ℝ) (q 1) * (b k : ℝ → ℝ) (q 2)))) ≤
      TauCeti.totalVariationOn volume Ω v := fun k ↦ by
    have hint_eq : (∫ q, TestFunction.divergenceCLM (ξ k) q * v q) =
        ∫ q in (Ω : Set Space3),
          v q * (deriv Ψ (q 0) * ((b k : ℝ → ℝ) (q 1) * (b k : ℝ → ℝ) (q 2))) := by
      rw [← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (μ := volume) (Filter.Eventually.of_forall fun q ↦ ?_)
      by_cases hq : q ∈ (Ω : Set Space3)
      · rw [indicator_of_mem hq]; dsimp only; rw [hdiv k q, mul_comm]
      · rw [indicator_of_notMem hq]
        exact Classical.byContradiction fun h ↦ hq
          ((TestFunction.tsupport_subset (TestFunction.divergenceCLM (ξ k)))
            (subset_tsupport _ (left_ne_zero_of_mul h)))
    rw [← hint_eq]; exact TauCeti.ofReal_integral_le_totalVariationOn (ξ k) (hξ_bnd k)
  obtain ⟨C_dΨ, hC_dΨ⟩ : ∃ C : ℝ, ∀ s, |deriv Ψ s| ≤ C :=
    (hΨ_cd.continuous_deriv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1 / 4) (b := 1 / 4))
        fun s hs ↦ Ioo_subset_Icc_self (hΨ_supp (Classical.byContradiction fun hnot ↦
          hs (by rw [(notMem_tsupport_iff_eventuallyEq.mp hnot).deriv_eq]; simp))))
  have hC0 : 0 ≤ C_dΨ := (abs_nonneg _).trans (hC_dΨ 0)
  have htend : Tendsto (fun k ↦ ∫ q in (Ω : Set Space3),
      v q * (deriv Ψ (q 0) * ((b k : ℝ → ℝ) (q 1) * (b k : ℝ → ℝ) (q 2))))
      atTop (𝓝 (∫ q in (Ω : Set Space3), v q * deriv Ψ (q 0))) := by
    refine tendsto_integral_of_dominated_convergence (fun q ↦ C_dΨ * ‖v q‖)
      (fun k ↦ hv_int.aestronglyMeasurable.mul
        ((((hΨ_cd.continuous_deriv (by simp)).measurable.comp p0.continuous.measurable).mul
          (((b k).continuous.measurable.comp p1.continuous.measurable).mul
            ((b k).continuous.measurable.comp p2.continuous.measurable))).aestronglyMeasurable))
      (hv_int.norm.const_mul C_dΨ) (fun k ↦ Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, mul_comm |v q|,
          abs_of_nonneg ((b k).nonneg' (q 1)), abs_of_nonneg ((b k).nonneg' (q 2))]
        have hb12 := (mul_le_mul ((b k).le_one (x := q 1)) ((b k).le_one (x := q 2))
          ((b k).nonneg' _) zero_le_one).trans_eq (mul_one _)
        exact (mul_le_mul_of_nonneg_right ((mul_le_mul (hC_dΨ (q 0)) hb12
          (mul_nonneg ((b k).nonneg' _) ((b k).nonneg' _)) hC0).trans_eq (mul_one _))
          (abs_nonneg _)).trans_eq (by rw [Real.norm_eq_abs])) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with q hq
    change q ∈ rectDomain (1 / 2) (1 / 2) (1 / 2) at hq
    rw [mem_rectDomain_iff, mem_Ioo, mem_Ioo, mem_Ioo,
      show -(1 / 2 : ℝ) / 2 = -1 / 4 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hq
    have hlim : ∀ t ∈ Ioo (-1 / 4 : ℝ) (1 / 4),
        Tendsto (fun k ↦ (b k : ℝ → ℝ) t) atTop (𝓝 1) := fun t ht ↦ by
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (8 * (1 / 4 - |t|)))
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦
        (b k).one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      have hpos1 : 0 < 1 / 4 - |t| := sub_pos.mpr (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)
      have h2 : 1 < 8 * ((k : ℝ) + 1) * (1 / 4 - |t|) := by
        have hK_le : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have hlt : 1 / (8 * (1 / 4 - |t|)) < (k : ℝ) + 1 := lt_of_lt_of_le hK (by linarith)
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (1 / 4 - |t|))).mp hlt
        linarith
      have hgt := (one_div_lt (by positivity) hpos1).mpr ((div_lt_iff₀ hpos1).mpr h2)
      change |t| ≤ 1 / 4 - 1 / (8 * ((k : ℝ) + 1)); linarith
    simpa [mul_one] using (tendsto_const_nhds (x := v q)).mul
      ((tendsto_const_nhds (x := deriv Ψ (q 0))).mul
        ((hlim (q 1) hq.2.1).mul (hlim (q 2) hq.2.2)))
  exact le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend)
    (Filter.Eventually.of_forall hle_k)

/-- Smooth 1D bump function equal to `1` on `[-1 / 2, 1 / 2]` and supported in `(-1, 1)`. -/
noncomputable def sec1EtaBigBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Real-valued smooth bump function induced by `sec1EtaBigBump`. -/
noncomputable def sec1EtaBig : ℝ → ℝ := sec1EtaBigBump

theorem sec1EtaBig_one {x : ℝ} (hx : |x| ≤ 1 / 2) : sec1EtaBig x = 1 :=
  sec1EtaBigBump.one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall, dist_zero_right,
      show sec1EtaBigBump.rIn = 1 / 2 from rfl] using hx)

/-- Smooth 1D bump function supported on `(-1 / 32, 1 / 32)` for the detection PSF x-factor. -/
noncomputable def sec1H1Bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 64, 1 / 32, by norm_num, by norm_num⟩

/-- Real-valued smooth bump function induced by `sec1H1Bump`. -/
noncomputable def sec1H1 : ℝ → ℝ := sec1H1Bump

theorem sec1H1_zero {x : ℝ} (hx : 1 / 32 ≤ |x|) : sec1H1 x = 0 :=
  sec1H1Bump.zero_of_le_dist (by
    simpa [dist_zero_right, show sec1H1Bump.rOut = 1 / 32 from rfl] using hx)

/-- Total 1D Lebesgue integral of `sec1H1` on `(-1 / 32, 1 / 32)`. -/
noncomputable def sec1Ch : ℝ := ∫ x in Ioo (-1 / 32 : ℝ) (1 / 32), sec1H1 x
theorem sec1Ch_pos : 0 < sec1Ch :=
  setIntegral_Ioo_pos_of_cont_pos sec1H1Bump.continuous sec1H1Bump.nonneg'
    ⟨0, ⟨by norm_num, by norm_num⟩,
      sec1H1Bump.pos_of_mem_ball (Metric.mem_ball_self sec1H1Bump.rOut_pos)⟩

private noncomputable def sec1LOuter : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 9 / 32, by norm_num, by norm_num⟩
private noncomputable def sec1LInnerLeft : ContDiffBump (0 : ℝ) :=
  ⟨3 / 128, 1 / 32, by norm_num, by norm_num⟩
private noncomputable def sec1LInnerRight : ContDiffBump (0 : ℝ) :=
  ⟨1 / 256, 1 / 64, by norm_num, by norm_num⟩
private noncomputable def sec1L1 (s : ℝ) : ℝ :=
  (sec1LOuter : ℝ → ℝ) s * (1 - (sec1LInnerLeft : ℝ → ℝ) s + (sec1LInnerRight : ℝ → ℝ) s)

private lemma sec1L1_cd : ContDiff ℝ (⊤ : ℕ∞) sec1L1 :=
  sec1LOuter.contDiff.mul
    ((contDiff_const.sub sec1LInnerLeft.contDiff).add sec1LInnerRight.contDiff)

private lemma sec1L1_bounds (s : ℝ) : 0 ≤ sec1L1 s ∧ sec1L1 s ≤ 2 := by
  have h1 := sec1LOuter.nonneg' s
  have h2 : (sec1LOuter : ℝ → ℝ) s ≤ 1 := sec1LOuter.le_one
  have h3 := sec1LInnerLeft.nonneg' s
  have h4 : (sec1LInnerLeft : ℝ → ℝ) s ≤ 1 := sec1LInnerLeft.le_one
  have h5 := sec1LInnerRight.nonneg' s
  have h6 : (sec1LInnerRight : ℝ → ℝ) s ≤ 1 := sec1LInnerRight.le_one
  dsimp [sec1L1]; exact ⟨by nlinarith, by nlinarith⟩

private lemma sec1L1_zero : sec1L1 0 = 1 := by
  simp [sec1L1,
    sec1LOuter.one_of_mem_closedBall (Metric.mem_closedBall_self sec1LOuter.rIn_pos.le),
    sec1LInnerLeft.one_of_mem_closedBall (Metric.mem_closedBall_self sec1LInnerLeft.rIn_pos.le),
    sec1LInnerRight.one_of_mem_closedBall (Metric.mem_closedBall_self sec1LInnerRight.rIn_pos.le)]

private lemma sec1L1_zero_on_gap {s : ℝ} (hs1 : 1 / 64 ≤ s) (hs2 : s ≤ 3 / 128) :
    sec1L1 s = 0 := by
  have hL : (sec1LInnerLeft : ℝ → ℝ) s = 1 := sec1LInnerLeft.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact hs2)
  have hR : (sec1LInnerRight : ℝ → ℝ) s = 0 := sec1LInnerRight.zero_of_le_dist (by
    simpa [dist_zero_right, show sec1LInnerRight.rOut = 1 / 64 from rfl,
      abs_of_nonneg (by linarith : 0 ≤ s)] using hs1)
  simp [sec1L1, hL, hR]

private lemma sec1L1_one_on_band {s : ℝ} (hs1 : 1 / 32 ≤ |s|) (hs2 : |s| ≤ 1 / 4) :
    sec1L1 s = 1 := by
  have hO : (sec1LOuter : ℝ → ℝ) s = 1 := sec1LOuter.one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall, dist_zero_right, show sec1LOuter.rIn = 1 / 4 from rfl] using hs2)
  have hL : (sec1LInnerLeft : ℝ → ℝ) s = 0 := sec1LInnerLeft.zero_of_le_dist (by
    simpa [dist_zero_right, show sec1LInnerLeft.rOut = 1 / 32 from rfl] using hs1)
  have hR : (sec1LInnerRight : ℝ → ℝ) s = 0 := sec1LInnerRight.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs]; change 1 / 64 ≤ |s|; linarith)
  simp [sec1L1, hO, hL, hR]

/-- Smooth nonnegative compactly supported excitation kernel on `Space3`, symmetric in `(x, z)`
and equal to `1` in `(y, z)` on `[-1 / 2, 1 / 2]²`. -/
noncomputable def sec1L (q : Space3) : ℝ :=
  sec1L1 (q 0) * sec1EtaBig (q 1) * sec1EtaBig (q 2)

/-- Smooth nonnegative compactly supported detection kernel on `Space3`, symmetric in
`(x, y, z)`. -/
noncomputable def sec1H (q : Space3) : ℝ :=
  sec1H1 (q 0) * sec1EtaBig (q 1) * sec1EtaBig (q 2)

private lemma hasCompactSupport_tensor3 {f : ℝ → ℝ} (hf : ∀ x, 1 ≤ |x| → f x = 0) :
    HasCompactSupport fun q : Space3 ↦ f (q 0) * sec1EtaBig (q 1) * sec1EtaBig (q 2) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 4)
    fun q hq ↦ ?_
  rcases mul_ne_zero_iff.mp (Function.mem_support.mp hq) with ⟨hq01, hq2⟩
  rcases mul_ne_zero_iff.mp hq01 with ⟨hq0, hq1⟩
  have h0 : |q 0| ≤ 1 := by by_contra h; push Not at h; exact hq0 (hf _ h.le)
  have h12 : ∀ t : ℝ, sec1EtaBig t ≠ 0 → |t| ≤ 1 := fun t ht ↦ by
    by_contra h; push Not at h
    exact ht (sec1EtaBigBump.zero_of_le_dist (by
      simpa [dist_zero_right, show sec1EtaBigBump.rOut = 1 from rfl] using h.le))
  rw [Metric.mem_closedBall, dist_zero_right]
  refine nonneg_le_nonneg_of_sq_le_sq (by norm_num) ?_
  nlinarith [norm_space3_sq q, abs_le.mp h0, abs_le.mp (h12 (q 1) hq1), abs_le.mp (h12 (q 2) hq2)]

theorem sec1L_props :
    ContDiff ℝ (⊤ : ℕ∞) sec1L ∧ HasCompactSupport sec1L ∧ (∀ q, 0 ≤ sec1L q) ∧
      (∃ C, ∀ q, |sec1L q| ≤ C) ∧ sec1L 0 = 1 ∧
      (∀ x y z, sec1L (mkSpace3 (-x) y (-z)) = sec1L (mkSpace3 x y z)) := by
  refine ⟨((sec1L1_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff).mul
      (sec1EtaBigBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff)).mul
      (sec1EtaBigBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff),
    hasCompactSupport_tensor3 fun x hx ↦ by
      have hO : (sec1LOuter : ℝ → ℝ) x = 0 := sec1LOuter.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs]; change 9 / 32 ≤ |x|; linarith)
      simp [sec1L1, hO],
    fun q ↦ mul_nonneg (mul_nonneg (sec1L1_bounds _).1 (sec1EtaBigBump.nonneg' _))
      (sec1EtaBigBump.nonneg' _),
    ⟨2, fun q ↦ by
      dsimp [sec1L, sec1EtaBig]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sec1L1_bounds _).1 (sec1EtaBigBump.nonneg' _))
        (sec1EtaBigBump.nonneg' _))]
      have h01 := (mul_le_mul (sec1L1_bounds (q 0)).2 (sec1EtaBigBump.le_one (x := q 1))
        (sec1EtaBigBump.nonneg' _) (by norm_num)).trans_eq (mul_one _)
      exact (mul_le_mul h01 (sec1EtaBigBump.le_one (x := q 2)) (sec1EtaBigBump.nonneg' _)
        (by norm_num)).trans_eq (mul_one _)⟩,
    by simp [sec1L, sec1L1_zero, sec1EtaBig_one (by norm_num : |(0 : ℝ)| ≤ 1 / 2)],
    fun x y z ↦ by simp [sec1L, sec1L1, sec1EtaBig, sec1LOuter.neg, sec1LInnerLeft.neg,
      sec1LInnerRight.neg, sec1EtaBigBump.neg]⟩

theorem sec1H_props :
    ContDiff ℝ (⊤ : ℕ∞) sec1H ∧ HasCompactSupport sec1H ∧ (∀ q, 0 ≤ sec1H q) ∧
      (∃ C, ∀ q, |sec1H q| ≤ C) ∧ sec1H 0 = 1 ∧
      (∀ x y z, sec1H (mkSpace3 (-x) (-y) (-z)) = sec1H (mkSpace3 x y z)) := by
  refine ⟨((sec1H1Bump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff).mul
      (sec1EtaBigBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).contDiff)).mul
      (sec1EtaBigBump.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff),
    hasCompactSupport_tensor3 fun _ hx ↦ sec1H1_zero (by linarith),
    fun q ↦ mul_nonneg (mul_nonneg (sec1H1Bump.nonneg' _) (sec1EtaBigBump.nonneg' _))
      (sec1EtaBigBump.nonneg' _),
    ⟨1, fun q ↦ by
      dsimp [sec1H, sec1H1, sec1EtaBig]
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sec1H1Bump.nonneg' _) (sec1EtaBigBump.nonneg' _))
        (sec1EtaBigBump.nonneg' _))]
      have h01 := (mul_le_mul (sec1H1Bump.le_one (x := q 0)) (sec1EtaBigBump.le_one (x := q 1))
        (sec1EtaBigBump.nonneg' _) zero_le_one).trans_eq (mul_one _)
      exact (mul_le_mul h01 (sec1EtaBigBump.le_one (x := q 2)) (sec1EtaBigBump.nonneg' _)
        zero_le_one).trans_eq (mul_one _)⟩,
    by simp [sec1H, sec1H1, sec1H1Bump.one_of_mem_closedBall (Metric.mem_closedBall_self
        sec1H1Bump.rIn_pos.le), sec1EtaBig_one (by norm_num : |(0 : ℝ)| ≤ 1 / 2)],
    fun x y z ↦ by simp [sec1H, sec1H1, sec1EtaBig, sec1H1Bump.neg, sec1EtaBigBump.neg]⟩

private lemma shiftedKernel_sec1 (q s : Space3)
    (hq : q ∈ rectDomain (1 / 2) (1 / 2) (1 / 2)) (hs : s ∈ rectDomain (1 / 2) (1 / 2) (1 / 2)) :
    sec1L (mkSpace3 (s 0) (s 1) (s 2 + q 2)) *
        sec1H (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2 + q 2)) =
      sec1L1 (s 0) * sec1H1 (q 0 - s 0) := by
  rw [mem_rectDomain_iff, mem_Ioo, mem_Ioo, mem_Ioo] at hq hs
  rw [show -(1 / 2 : ℝ) / 2 = -1 / 4 by norm_num, show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hq hs
  have he1 : sec1EtaBig (s 1) = 1 :=
    sec1EtaBig_one (abs_le.mpr ⟨by linarith [hs.2.1.1], by linarith [hs.2.1.2]⟩)
  have he2 : sec1EtaBig (q 1 - s 1) = 1 :=
    sec1EtaBig_one (abs_le.mpr ⟨by linarith [hq.2.1.1, hs.2.1.2], by linarith [hq.2.1.2, hs.2.1.1]⟩)
  have he3 : sec1EtaBig (s 2 + q 2) = 1 :=
    sec1EtaBig_one (abs_le.mpr ⟨by linarith [hs.2.2.1, hq.2.2.1], by linarith [hs.2.2.2, hq.2.2.2]⟩)
  simp [sec1L, sec1H, he1, he2, he3]

private noncomputable def sec1SmoothStep (a b s : ℝ) : ℝ :=
  Real.smoothTransition ((s - a) / (b - a))
private noncomputable def sec1Phi1Raw (s : ℝ) : ℝ := 1 + sec1SmoothStep (1 / 64) (3 / 128) s
private noncomputable def sec1Phi2Raw (s : ℝ) : ℝ := 1 + sec1SmoothStep (1 / 64) (5 / 256) s
private lemma sec1SmoothStep_cd {a b : ℝ} : ContDiff ℝ (⊤ : ℕ∞) (sec1SmoothStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))
private lemma sec1SmoothStep_mono {a b : ℝ} (hab : a < b) : Monotone (sec1SmoothStep a b) :=
  fun _ _ hxy ↦ Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (sub_pos.mpr hab).le)

private lemma sec1Phi_eq_outside_gap (s : ℝ) (hs : s ∉ Ioo (1 / 64 : ℝ) (3 / 128)) :
    sec1Phi1Raw s = sec1Phi2Raw s := by
  rw [mem_Ioo, not_and, not_lt] at hs; dsimp [sec1Phi1Raw, sec1Phi2Raw, sec1SmoothStep]
  by_cases hs1 : s ≤ 1 / 64
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs1)
        (by norm_num)),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs1)
        (by norm_num))]
  · push Not at hs1; have hs2 := hs hs1
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith))]

private lemma sec1Phi1Raw_ne_sec1Phi2Raw : sec1Phi1Raw (5 / 256) ≠ sec1Phi2Raw (5 / 256) := by
  have h2 : sec1Phi2Raw (5 / 256) = 2 := by
    dsimp [sec1Phi2Raw, sec1SmoothStep]
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]; norm_num
  have h1 : sec1Phi1Raw (5 / 256) < 2 := by
    dsimp [sec1Phi1Raw, sec1SmoothStep]
    rw [show (5 / 256 - 1 / 64 : ℝ) / (3 / 128 - 1 / 64) = 1 / 2 by norm_num]
    linarith [Real.smoothTransition.lt_one_of_lt_one (by norm_num : (1 / 2 : ℝ) < 1)]
  linarith

private lemma sec1_L_x_formula (φ : ℝ → ℝ) {q : Space3}
    (hq : q ∈ (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3)) :
    lightSheetDomainIntegral (rectDomain (1 / 2) (1 / 2) (1 / 2)) sec1L sec1H
        (fun s ↦ φ (s 0)) q =
      (1 / 4 : ℝ) * ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), sec1L1 s * sec1H1 (q 0 - s) * φ s := by
  rw [lightSheetDomainIntegral_eq_setIntegral,
    setIntegral_congr_fun (rectDomain (1 / 2) (1 / 2) (1 / 2)).isOpen.measurableSet
      fun s hs ↦ by rw [shiftedKernel_sec1 q s hq hs],
    integral_cube_x_only (fun x ↦ sec1L1 x * sec1H1 (q 0 - x) * φ x)]

/-- Unnormalized 1D forward image profile `x ↦ ∫_{(-1/4, 1/4)} sec1L1(s) * sec1H1(x - s) *
sec1Phi1Raw(s) ds`. -/
noncomputable def sec1InnerL (x : ℝ) : ℝ :=
  ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4), sec1L1 s * sec1H1 (x - s) * sec1Phi1Raw s

theorem sec1InnerL_cont : Continuous sec1InnerL := by
  have hcont_un : Continuous (Function.uncurry
      fun (x s : ℝ) ↦ sec1L1 s * sec1H1 (x - s) * sec1Phi1Raw s) :=
    ((sec1L1_cd.continuous.comp continuous_snd).mul
      (sec1H1Bump.continuous.comp (continuous_fst.sub continuous_snd))).mul
      ((continuous_const.add sec1SmoothStep_cd.continuous).comp continuous_snd)
  rw [continuous_iff_continuousAt]; intro x₀
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ (4 : ℝ))
    (Filter.Eventually.of_forall fun x ↦
      (hcont_un.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ Filter.Eventually.of_forall fun s ↦ by
      have hphi_nn : 0 ≤ sec1Phi1Raw s := by
        change 0 ≤ 1 + Real.smoothTransition _
        linarith [Real.smoothTransition.nonneg ((s - 1 / 64) / (3 / 128 - 1 / 64))]
      have hphi_le : sec1Phi1Raw s ≤ 2 := by
        change 1 + Real.smoothTransition _ ≤ 2
        linarith [Real.smoothTransition.le_one ((s - 1 / 64) / (3 / 128 - 1 / 64))]
      have hH_nn : 0 ≤ sec1H1 (x - s) := sec1H1Bump.nonneg' (x - s)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sec1L1_bounds s).1,
        abs_of_nonneg hH_nn, abs_of_nonneg hphi_nn]
      have h1 := (mul_le_mul (sec1L1_bounds s).2 (sec1H1Bump.le_one (x := x - s))
        hH_nn (by norm_num)).trans_eq (mul_one _)
      exact (mul_le_mul h1 hphi_le hphi_nn (by norm_num)).trans_eq (by norm_num))
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    (Filter.Eventually.of_forall fun s ↦
      (hcont_un.comp (continuous_id.prodMk continuous_const)).continuousAt)

private lemma sec1InnerL_pos_on_Icc : ∀ x ∈ Icc (-1 / 4 : ℝ) (1 / 4), 0 < sec1InnerL x := by
  intro x hx
  have hphi_pos : ∀ s, 0 < sec1Phi1Raw s := fun s ↦ by
    change 0 < 1 + Real.smoothTransition _
    linarith [Real.smoothTransition.nonneg ((s - 1 / 64) / (3 / 128 - 1 / 64))]
  have hex_s0 : ∃ s₀ ∈ Ioo (-1 / 4 : ℝ) (1 / 4), |x - s₀| < 1 / 32 ∧ sec1L1 s₀ = 1 := by
    by_cases hx1 : 1 / 32 ≤ x
    · by_cases hx2 : x ≤ 7 / 32
      · exact ⟨x + 1 / 64, ⟨by linarith [hx.1], by linarith⟩,
          by rw [abs_of_nonpos (by linarith)]; norm_num,
          sec1L1_one_on_band (by rw [abs_of_nonneg (by linarith)]; linarith)
            (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
      · exact ⟨x - 1 / 64, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
          by rw [abs_of_nonneg (by linarith)]; norm_num,
          sec1L1_one_on_band (by rw [abs_of_nonneg (by linarith)]; linarith)
            (abs_le.mpr ⟨by linarith, by linarith [hx.2]⟩)⟩
    · by_cases hx2 : x ≤ -1 / 32
      · by_cases hx3 : -7 / 32 ≤ x
        · exact ⟨x - 1 / 64, ⟨by linarith, by linarith [hx.2]⟩,
            by rw [abs_of_nonneg (by linarith)]; norm_num,
            sec1L1_one_on_band (by rw [abs_of_nonpos (by linarith)]; linarith)
              (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨x + 1 / 64, ⟨by linarith [hx.1], by linarith [hx.2]⟩,
            by rw [abs_of_nonpos (by linarith)]; norm_num,
            sec1L1_one_on_band (by rw [abs_of_nonpos (by linarith)]; linarith)
              (abs_le.mpr ⟨by linarith [hx.1], by linarith⟩)⟩
      · exact ⟨0, ⟨by norm_num, by norm_num⟩,
          by rw [sub_zero]; exact abs_lt.mpr ⟨by linarith, by linarith⟩, sec1L1_zero⟩
  rcases hex_s0 with ⟨s₀, hs₀, hxs₀, hL1⟩
  exact setIntegral_Ioo_pos_of_cont_pos
    ((sec1L1_cd.continuous.mul
      (sec1H1Bump.continuous.comp (continuous_const.sub continuous_id))).mul
      (continuous_const.add sec1SmoothStep_cd.continuous))
    (fun s ↦ mul_nonneg (mul_nonneg (sec1L1_bounds s).1 (sec1H1Bump.nonneg' _)) (hphi_pos s).le)
    ⟨s₀, hs₀, mul_pos (mul_pos (hL1.symm ▸ zero_lt_one) (sec1H1Bump.pos_of_mem_ball (by
      simpa [Metric.mem_ball, dist_zero_right, show sec1H1Bump.rOut = 1 / 32 from rfl] using hxs₀)))
      (hphi_pos s₀)⟩

/-- Total integral mass of `L(s ↦ sec1Phi1Raw (s 0))` over `rectDomain (1 / 2) (1 / 2) (1 / 2)`. -/
noncomputable def sec1Mass : ℝ :=
  (1 / 16 : ℝ) * ∫ x in Ioo (-1 / 4 : ℝ) (1 / 4), sec1InnerL x

theorem sec1Mass_pos : 0 < sec1Mass :=
  mul_pos (by norm_num) (setIntegral_Ioo_pos_of_cont_pos sec1InnerL_cont
    (fun x ↦ setIntegral_nonneg measurableSet_Ioo fun s _ ↦
      mul_nonneg (mul_nonneg (sec1L1_bounds s).1 (sec1H1Bump.nonneg' _)) (by
        change 0 ≤ 1 + Real.smoothTransition _
        linarith [Real.smoothTransition.nonneg ((s - 1 / 64) / (3 / 128 - 1 / 64))]))
    ⟨0, ⟨by norm_num, by norm_num⟩, sec1InnerL_pos_on_Icc 0 ⟨by norm_num, by norm_num⟩⟩)

/-- Normalized 1D forward data profile `x ↦ (1 / (4 * sec1Mass)) * sec1InnerL x` whose 3D
extension `q ↦ sec1GStarFun (q 0)` belongs to `l1ProbSimplex`. -/
noncomputable def sec1GStarFun (x : ℝ) : ℝ := (1 / (4 * sec1Mass)) * sec1InnerL x
theorem sec1GStarFun_min :
    ∃ gMin : ℝ, 0 < gMin ∧ ∀ x ∈ Icc (-1 / 4 : ℝ) (1 / 4), gMin ≤ sec1GStarFun x := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4))
    (continuous_const.mul sec1InnerL_cont).continuousOn
  exact ⟨sec1GStarFun x₀, mul_pos (one_div_pos.mpr (mul_pos (by norm_num) sec1Mass_pos))
    (sec1InnerL_pos_on_Icc x₀ hx₀), fun _ hx ↦ hmin hx⟩

private lemma sec1Phi_tv_eq (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_mono : Monotone φ) :
    TauCeti.totalVariationOn volume (rectDomain (1 / 2) (1 / 2) (1 / 2))
        (fun s : Space3 ↦ (1 / sec1Mass) * φ (s 0)) =
      ENNReal.ofReal ((1 / (4 * sec1Mass)) * (φ (1 / 4) - φ (-1 / 4))) := by
  let Ω := rectDomain (1 / 2) (1 / 2) (1 / 2)
  let u : Space3 → ℝ := fun s ↦ (1 / sec1Mass) * φ (s 0)
  have hu_cd1 : ContDiff ℝ 1 u :=
    contDiff_const.mul ((hφ_cd.of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).contDiff)
  have hu_loclip : LocallyLipschitzOn (Ω : Set Space3) u := fun x _ ↦
    let ⟨K, t, ht, hlip⟩ := hu_cd1.locallyLipschitz x; ⟨K, t, nhdsWithin_le_nhds ht, hlip⟩
  rw [hu_loclip.totalVariationOn_eq_setLIntegral_enorm_fderiv]
  have hproj1 : ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0‖ = 1 := by
    refine le_antisymm ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).opNorm_le_bound zero_le_one
      fun q ↦ by simpa [Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le q 0) ?_
    have hev : (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0)
        (EuclideanSpace.single 0 (1 : ℝ) : Space3) = 1 := by
      change (PiLp.single 2 (0 : Fin 3) (1 : ℝ) : Space3) 0 = 1; simp
    simpa [hev, PiLp.norm_single] using (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).le_opNorm
      (EuclideanSpace.single 0 (1 : ℝ) : Space3)
  have hnorm_fd : ∀ s : Space3, ‖fderiv ℝ u s‖ = (1 / sec1Mass) * deriv φ (s 0) := fun s ↦ by
    have h1 := (((hφ_cd.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivAt s
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt).const_mul (1 / sec1Mass)
    have hf : fderiv ℝ u s =
        ((1 / sec1Mass) * deriv φ (s 0)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 := by
      simpa [u, smul_smul] using h1.fderiv
    rw [hf, norm_smul, Real.norm_of_nonneg (mul_nonneg (one_div_nonneg.mpr sec1Mass_pos.le)
      hφ_mono.deriv_nonneg), hproj1, mul_one]
  have hlint : ∫⁻ s in (Ω : Set Space3), ‖fderiv ℝ u s‖ₑ =
      ENNReal.ofReal (∫ s in (Ω : Set Space3), (1 / sec1Mass) * deriv φ (s 0)) := by
    rw [setLIntegral_congr_fun Ω.isOpen.measurableSet fun s _ ↦ by
      rw [← ofReal_norm, hnorm_fd]]
    symm
    exact ofReal_integral_eq_lintegral_ofReal (integrableOn_of_continuous_on_cube
      (continuous_const.mul ((hφ_cd.continuous_deriv (by simp)).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous)))
      (Filter.Eventually.of_forall fun _ ↦
        mul_nonneg (one_div_nonneg.mpr sec1Mass_pos.le) hφ_mono.deriv_nonneg)
  rw [hlint, integral_cube_x_only (fun x ↦ (1 / sec1Mass) * deriv φ x), integral_const_mul,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4),
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ ↦ (hφ_cd.differentiable (by simp)).differentiableAt)
      ((hφ_cd.continuous_deriv (by simp)).intervalIntegrable _ _)]
  congr 1; ring

/-- Smooth 1D bump function supported on `(-1 / 128, 1 / 128)` used to build the dual source
witness `sec1MuFun`. -/
noncomputable def sec1MuPosBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 256, 1 / 128, by norm_num, by norm_num⟩

/-- Real-valued smooth bump function induced by `sec1MuPosBump`. -/
noncomputable def sec1MuPos : ℝ → ℝ := sec1MuPosBump

theorem sec1MuPos_zero_of_le {y : ℝ} (hy : 1 / 128 ≤ |y|) : sec1MuPos y = 0 :=
  sec1MuPosBump.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact hy)

/-- Total 1D Lebesgue integral of `sec1MuPos` on `(-1 / 128, 1 / 128)`. -/
noncomputable def sec1MuMass : ℝ := ∫ x in Ioo (-1 / 128 : ℝ) (1 / 128), sec1MuPos x

theorem sec1MuMass_pos : 0 < sec1MuMass :=
  setIntegral_Ioo_pos_of_cont_pos sec1MuPosBump.continuous sec1MuPosBump.nonneg'
    ⟨0, ⟨by norm_num, by norm_num⟩,
      sec1MuPosBump.pos_of_mem_ball (Metric.mem_ball_self sec1MuPosBump.rOut_pos)⟩

/-- Antisymmetric normalized 1D dual profile
`x ↦ (sec1MuPos (x - 5 / 32) - sec1MuPos (x + 5 / 32)) / sec1MuMass`. -/
noncomputable def sec1Mu1 (x : ℝ) : ℝ :=
  (sec1MuPos (x - 5 / 32) - sec1MuPos (x + 5 / 32)) / sec1MuMass

/-- 3D dual source witness function `q ↦ (4 / sec1Ch) * sec1Mu1 (q 0)` for `L* μ† ∈ ∂TV(u†)`. -/
noncomputable def sec1MuFun (q : Space3) : ℝ := (4 / sec1Ch) * sec1Mu1 (q 0)
private noncomputable def sec1AFun (s : ℝ) : ℝ :=
  (1 / sec1Ch) * ∫ x in Ioo (-1 / 4 : ℝ) (1 / 4), sec1H1 (x - s) * sec1Mu1 x

theorem sec1L_y_inv (x y₁ y₂ z : ℝ) (hy₁ : |y₁| ≤ 1 / 2) (hy₂ : |y₂| ≤ 1 / 2) :
    sec1L (mkSpace3 x y₁ z) = sec1L (mkSpace3 x y₂ z) := by
  simp [sec1L, sec1EtaBig_one hy₁, sec1EtaBig_one hy₂]

theorem sec1GStarFun_continuous : Continuous sec1GStarFun :=
  continuous_const.mul sec1InnerL_cont

theorem sec1MuFun_continuous : Continuous sec1MuFun := by
  change Continuous fun q : Space3 ↦
    (4 / sec1Ch) * ((sec1MuPosBump (q 0 - 5 / 32) - sec1MuPosBump (q 0 + 5 / 32)) / sec1MuMass)
  have hp0 : Continuous (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) :=
    ContinuousLinearMap.continuous _
  exact continuous_const.mul
    ((((sec1MuPosBump.continuous.comp (continuous_id.sub continuous_const)).sub
      (sec1MuPosBump.continuous.comp (continuous_id.add continuous_const))).div_const _).comp
      hp0)

theorem sec1MuFun_abs_le (q : Space3) :
    |sec1MuFun q| ≤ (4 / sec1Ch) * (2 / sec1MuMass) := by
  dsimp [sec1MuFun, sec1Mu1]
  rw [abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos sec1Ch_pos, abs_of_pos sec1MuMass_pos]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ sec1MuMass_pos.le)
    (div_pos (by norm_num) sec1Ch_pos).le
  have h1 : 0 ≤ sec1MuPos (q 0 - 5 / 32) := sec1MuPosBump.nonneg' (q 0 - 5 / 32)
  have h2 : sec1MuPos (q 0 - 5 / 32) ≤ 1 := sec1MuPosBump.le_one
  have h3 : 0 ≤ sec1MuPos (q 0 + 5 / 32) := sec1MuPosBump.nonneg' (q 0 + 5 / 32)
  have h4 : sec1MuPos (q 0 + 5 / 32) ≤ 1 := sec1MuPosBump.le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sec1Mu1_neg (x : ℝ) : sec1Mu1 (-x) = -sec1Mu1 x := by
  dsimp [sec1Mu1, sec1MuPos]
  rw [show -x - 5 / 32 = -(x + 5 / 32) by ring, show -x + 5 / 32 = -(x - 5 / 32) by ring,
    sec1MuPosBump.neg, sec1MuPosBump.neg]; ring

private lemma sec1AFun_neg (s : ℝ) : sec1AFun (-s) = -sec1AFun s := by
  dsimp [sec1AFun]; rw [← mul_neg]; congr 1
  rw [← integral_neg, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioo,
    ← MeasureTheory.integral_neg_eq_self (fun x ↦ (Ioo (-1 / 4 : ℝ) (1 / 4)).indicator
      (fun y ↦ -(sec1H1 (y - s) * sec1Mu1 y)) x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hmem : -x ∈ Ioo (-1 / 4 : ℝ) (1 / 4) ↔ x ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := by
    simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hx : x ∈ Ioo (-1 / 4 : ℝ) (1 / 4)
  · dsimp only; rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx), sec1Mu1_neg]
    have hH : sec1H1 (-x - s) = sec1H1 (x - -s) := by
      dsimp [sec1H1]; rw [show -x - s = -(x - -s) by ring, sec1H1Bump.neg]
    rw [hH]; ring
  · dsimp only; rw [indicator_of_notMem hx, indicator_of_notMem (mt hmem.mp hx)]

private lemma sec1AFun_supp (s : ℝ) (hs : |s| ≤ 11 / 128 ∨ 13 / 64 ≤ |s|) : sec1AFun s = 0 := by
  dsimp [sec1AFun]
  suffices ∫ x in Ioo (-1 / 4 : ℝ) (1 / 4), sec1H1 (x - s) * sec1Mu1 x = 0 by rw [this, mul_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  by_cases hH : 1 / 32 ≤ |x - s|
  · rw [sec1H1_zero hH, zero_mul]
  · push Not at hH; rcases abs_lt.mp hH with ⟨h1, h2⟩
    have hz : ∀ (c : ℝ), |c| = 5 / 32 → sec1MuPos (x + c) = 0 := fun c hc ↦
      sec1MuPos_zero_of_le (by
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 5 / 32) |>.mp hc with rfl | rfl <;>
        rcases hs with hs1 | hs2
        · rw [abs_of_nonneg (by linarith [(abs_le.mp hs1).1])]; linarith [(abs_le.mp hs1).1]
        · rcases le_or_gt 0 s with hs0 | hs0
          · rw [abs_of_nonneg hs0] at hs2; rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos hs0.le] at hs2; rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith [(abs_le.mp hs1).2])]; linarith [(abs_le.mp hs1).2]
        · rcases le_or_gt 0 s with hs0 | hs0
          · rw [abs_of_nonneg hs0] at hs2; rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos hs0.le] at hs2; rw [abs_of_nonpos (by linarith)]; linarith)
    have hsub : sec1MuPos (x - 5 / 32) = 0 := by
      simpa [sub_eq_add_neg] using hz (-(5 / 32)) (by norm_num)
    simp [sec1Mu1, hsub, hz (5 / 32) (by norm_num)]

private lemma sec1AFun_cd : ContDiff ℝ (⊤ : ℕ∞) sec1AFun :=
  contDiff_const.mul (ContDiff.parametric_integral isCompact_Icc Ioo_subset_Icc_self
    measure_Ioo_lt_top.ne ((sec1H1Bump.contDiff.comp (contDiff_snd.sub contDiff_fst)).mul
      (((sec1MuPosBump.contDiff.comp (contDiff_snd.sub contDiff_const)).sub
        (sec1MuPosBump.contDiff.comp (contDiff_snd.add contDiff_const))).div_const _)))

private noncomputable def sec1Psi (s : ℝ) : ℝ := ∫ σ in (-1 / 4 : ℝ)..s, sec1AFun σ
private lemma sec1Psi_hasDeriv (s : ℝ) : HasDerivAt sec1Psi (sec1AFun s) s :=
  intervalIntegral.integral_hasDerivAt_right (sec1AFun_cd.continuous.intervalIntegrable _ _)
    (sec1AFun_cd.continuous.stronglyMeasurableAtFilter _ _) sec1AFun_cd.continuous.continuousAt
private lemma sec1Psi_cd : ContDiff ℝ (⊤ : ℕ∞) sec1Psi :=
  contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (sec1Psi_hasDeriv s).differentiableAt,
    by convert sec1AFun_cd using 1; ext s; exact (sec1Psi_hasDeriv s).deriv⟩
private lemma sec1Psi_deriv (s : ℝ) : deriv sec1Psi s = sec1AFun s := (sec1Psi_hasDeriv s).deriv

private lemma setIntegral_shift_bump {f : ℝ → ℝ} {r a b c : ℝ} (hr : 0 < r)
    (hzero : ∀ y, r ≤ |y| → f y = 0) (h1 : a + r < c) (h2 : c < b - r) :
    (∫ x in Ioo a b, f (x - c)) = ∫ t in Ioo (-r) r, f t := by
  have hcongr : ∀ x, (Ioo a b).indicator (fun y ↦ f (y - c)) x =
      (Ioo (-r) r).indicator f (x - c) := fun x ↦ by
    by_cases hx : x ∈ Ioo a b
    · rw [indicator_of_mem hx]; by_cases hxc : x - c ∈ Ioo (-r) r
      · rw [indicator_of_mem hxc]
      · rw [indicator_of_notMem hxc]
        exact hzero _ (by
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hxc
          rcases hxc with hle | hle
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_nonneg (by linarith)]; linarith)
    · rw [indicator_of_notMem hx]; by_cases hxc : x - c ∈ Ioo (-r) r
      · exact absurd ⟨by linarith [hxc.1], by linarith [hxc.2]⟩ hx
      · rw [indicator_of_notMem hxc]
  rw [← integral_indicator measurableSet_Ioo,
    show ∫ x, (Ioo a b).indicator (fun y ↦ f (y - c)) x =
      ∫ x, (Ioo (-r) r).indicator f (x - c) from
        integral_congr_ae (Filter.Eventually.of_forall hcongr),
    MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ)) _ c,
    integral_indicator measurableSet_Ioo]

private lemma sec1Psi_properties :
    tsupport sec1Psi ⊆ Ioo (-1 / 4 : ℝ) (1 / 4) ∧
    (∀ s, |sec1Psi s| ≤ 1) ∧
    (∀ s ∈ Icc (-11 / 128 : ℝ) (11 / 128), sec1Psi s = -1) := by
  have hpos_s : ∀ s, 0 ≤ s → 0 ≤ sec1AFun s := fun s hs ↦ by
    refine mul_nonneg (one_div_nonneg.mpr sec1Ch_pos.le)
      (setIntegral_nonneg measurableSet_Ioo fun x _ ↦ ?_)
    rcases le_or_gt 0 x with hx0 | hx0
    · have h0 : sec1MuPos (x + 5 / 32) = 0 :=
        sec1MuPos_zero_of_le (by rw [abs_of_nonneg (by linarith)]; linarith)
      exact mul_nonneg (sec1H1Bump.nonneg' _)
        (by dsimp [sec1Mu1]; rw [h0, sub_zero]
            exact div_nonneg (sec1MuPosBump.nonneg' _) sec1MuMass_pos.le)
    · by_cases hH : 1 / 32 ≤ |x - s|
      · rw [sec1H1_zero hH, zero_mul]
      · push Not at hH; have hx_gt : -1 / 32 < x := by linarith [(abs_lt.mp hH).1]
        rw [sec1Mu1, sec1MuPos_zero_of_le (by rw [abs_of_nonpos (by linarith)]; linarith),
          sec1MuPos_zero_of_le (by rw [abs_of_nonneg (by linarith)]; linarith),
          sub_self, zero_div, mul_zero]
  have hneg_s : ∀ s, s ≤ 0 → sec1AFun s ≤ 0 := fun s hs ↦ by
    have := hpos_s (-s) (by linarith); rw [sec1AFun_neg] at this; linarith
  have hint_pos : (∫ s in (0 : ℝ)..(1 / 4), sec1AFun s) = 1 := by
    simp_rw [sec1AFun, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hmu_cont : Continuous sec1Mu1 :=
      ((sec1MuPosBump.continuous.comp (continuous_id.sub continuous_const)).sub
        (sec1MuPosBump.continuous.comp (continuous_id.add continuous_const))).div_const _
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ sec1H1 (p.2 - p.1) * sec1Mu1 p.2)
        ((volume.restrict (Ioo (0 : ℝ) (1 / 4))).prod
          (volume.restrict (Ioo (-1 / 4 : ℝ) (1 / 4)))) := by
      rw [Measure.prod_restrict]
      exact (((sec1H1Bump.continuous.comp (continuous_snd.sub continuous_fst)).mul
        (hmu_cont.comp continuous_snd)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    rw [MeasureTheory.integral_integral_swap hint_prod]
    have hcongr : ∫ x in Ioo (-1 / 4 : ℝ) (1 / 4),
        (∫ s in Ioo (0 : ℝ) (1 / 4), sec1H1 (x - s) * sec1Mu1 x) =
        (sec1Ch / sec1MuMass) * ∫ x in Ioo (-1 / 4 : ℝ) (1 / 4), sec1MuPos (x - 5 / 32) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
      rw [integral_mul_const]
      by_cases h5 : |x - 5 / 32| < 1 / 128
      · rcases abs_lt.mp h5 with ⟨h1, h2⟩
        have hadd : sec1MuPos (x + 5 / 32) = 0 :=
          sec1MuPos_zero_of_le (by rw [abs_of_nonneg (by linarith)]; linarith)
        have hH_eq : (∫ s in Ioo (0 : ℝ) (1 / 4), sec1H1 (x - s)) = sec1Ch := by
          have : (fun s ↦ sec1H1 (x - s)) = fun s ↦ sec1H1 (s - x) := by
            ext s; dsimp [sec1H1]; rw [show x - s = -(s - x) by ring, sec1H1Bump.neg]
          rw [this, setIntegral_shift_bump (r := 1 / 32) (a := 0) (b := 1 / 4) (c := x)
            (by norm_num) (fun _ ↦ sec1H1_zero) (by linarith) (by linarith),
            show -(1 / 32 : ℝ) = -1 / 32 by ring]; rfl
        rw [sec1Mu1, hadd, sub_zero, hH_eq]; ring
      · have h0 : sec1MuPos (x - 5 / 32) = 0 := sec1MuPos_zero_of_le (not_lt.mp h5)
        by_cases h5' : |x + 5 / 32| < 1 / 128
        · have hH0 : ∀ s ∈ Ioo (0 : ℝ) (1 / 4), sec1H1 (x - s) = 0 := fun s hs ↦
            sec1H1_zero (by rw [abs_of_nonpos (by linarith [(abs_lt.mp h5').2, hs.1])]
                            linarith [(abs_lt.mp h5').2, hs.1])
          rw [setIntegral_eq_zero_of_forall_eq_zero hH0, h0, zero_mul, mul_zero]
        · simp [sec1Mu1, h0, sec1MuPos_zero_of_le (not_lt.mp h5')]
    rw [hcongr, setIntegral_shift_bump (r := 1 / 128) (a := -1 / 4) (b := 1 / 4) (c := 5 / 32)
      (by norm_num) (fun _ ↦ sec1MuPos_zero_of_le) (by norm_num) (by norm_num),
      show -(1 / 128 : ℝ) = -1 / 128 by ring]
    change (1 / sec1Ch) * (sec1Ch / sec1MuMass * sec1MuMass) = 1
    field_simp [sec1Ch_pos.ne', sec1MuMass_pos.ne']
  have hint_neg : (∫ s in (-1 / 4 : ℝ)..0, sec1AFun s) = -1 := by
    have hcomp := intervalIntegral.integral_comp_neg sec1AFun (a := (-1 / 4 : ℝ)) (b := 0)
    simp only [neg_zero, sec1AFun_neg, intervalIntegral.integral_neg,
      show -(-1 / 4 : ℝ) = 1 / 4 by norm_num] at hcomp; linarith [hcomp, hint_pos]
  have hint0_eq : ∀ s ≤ -13 / 64, sec1Psi s = 0 := fun s hs ↦ by
    dsimp [sec1Psi]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun σ hσ ↦ sec1AFun_supp σ (Or.inr
      (by rcases Set.mem_uIcc.mp hσ with ⟨_, h⟩ | ⟨_, h⟩
          · rw [abs_of_nonpos (by linarith [h.trans hs])]; linarith [h.trans hs]
          · rw [abs_of_nonpos (by linarith)]; linarith)), intervalIntegral.integral_zero]
  have h14_val : sec1Psi (1 / 4) = 0 := by
    dsimp [sec1Psi]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (sec1AFun_cd.continuous.intervalIntegrable (-1 / 4) 0)
      (sec1AFun_cd.continuous.intervalIntegrable 0 (1 / 4)), hint_neg, hint_pos, neg_add_cancel]
  have hhi_eq : ∀ s, 13 / 64 ≤ s → sec1Psi s = 0 := fun s hs ↦ by
    dsimp [sec1Psi]
    rw [(intervalIntegral.integral_add_adjacent_intervals
      (sec1AFun_cd.continuous.intervalIntegrable (-1 / 4) (1 / 4))
      (sec1AFun_cd.continuous.intervalIntegrable (1 / 4) s)).symm]
    change sec1Psi (1 / 4) + ∫ σ in (1 / 4 : ℝ)..s, sec1AFun σ = 0
    rw [h14_val, zero_add,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun σ hσ ↦ sec1AFun_supp σ (Or.inr
        (by rcases Set.mem_uIcc.mp hσ with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith [hs.trans h1])]; linarith [hs.trans h1])),
      intervalIntegral.integral_zero]
  refine ⟨(closure_minimal (fun s hs ↦ by
      by_contra hnot; rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with h1 | h2
      · exact hs (hint0_eq s h1.le)
      · exact hs (hhi_eq s h2.le))
      (isClosed_Icc (a := (-13 / 64 : ℝ)) (b := 13 / 64))).trans
      (Icc_subset_Ioo (by norm_num) (by norm_num)),
    fun s ↦ by
      rw [abs_le]; by_cases hs0 : s ≤ 0
      · have hanti : AntitoneOn sec1Psi (Iic 0) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) sec1Psi_cd.continuous.continuousOn
            (fun x _ ↦ (sec1Psi_hasDeriv x).hasDerivWithinAt)
            fun x hx ↦ hneg_s x (by rw [interior_Iic] at hx; exact le_of_lt hx)
        have hle0 : sec1Psi s ≤ 0 := by
          rcases le_or_gt s (-1 / 4) with h | h
          · exact (hint0_eq s (by linarith)).le
          · rw [← hint0_eq (-1 / 4) (by norm_num)]; exact hanti (by norm_num) hs0 h.le
        exact ⟨by rw [← hint_neg]; exact hanti hs0 le_rfl hs0, by linarith⟩
      · push Not at hs0
        have hmono : MonotoneOn sec1Psi (Ici 0) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) sec1Psi_cd.continuous.continuousOn
            (fun x _ ↦ (sec1Psi_hasDeriv x).hasDerivWithinAt)
            fun x hx ↦ hpos_s x (by rw [interior_Ici] at hx; exact le_of_lt hx)
        have hle0 : sec1Psi s ≤ 0 := by
          rcases le_or_gt s (1 / 4) with h | h
          · rw [← h14_val]; exact hmono hs0.le (by norm_num) h
          · exact (hhi_eq s (by linarith)).le
        exact ⟨by rw [← hint_neg]; exact hmono le_rfl hs0.le hs0.le, by linarith⟩,
    fun s hs ↦ by
      have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (sec1AFun_cd.continuous.intervalIntegrable (-1 / 4) 0)
        (sec1AFun_cd.continuous.intervalIntegrable 0 s)).symm
      have h0i : ∫ σ in (0 : ℝ)..s, sec1AFun σ = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun σ hσ ↦ sec1AFun_supp σ
          (Or.inl (by rcases Set.mem_uIcc.mp hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)),
          intervalIntegral.integral_zero]
      change sec1Psi 0 = -1 at hint_neg
      change sec1Psi s = sec1Psi 0 + ∫ σ in (0 : ℝ)..s, sec1AFun σ at hsp
      linarith⟩

theorem memLp_of_continuous_on_cube {q : ℝ≥0∞} {F : Space3 → ℝ} (hF : Continuous F) :
    MemLp F q (volume.restrict (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3)) := by
  have : IsFiniteMeasure (volume.restrict (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isBounded_rectDomain _ _ _).measure_lt_top⟩
  obtain ⟨C, hC⟩ := (isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)).isCompact_closure
    |>.exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound hF.aestronglyMeasurable C
    (by filter_upwards [ae_restrict_mem (rectDomain (1 / 2) (1 / 2) (1 / 2)).isOpen.measurableSet]
          with x hx; exact hC x (subset_closure hx))

theorem lp_ne_of_continuous_ne {q : ℝ≥0∞} {F G : Space3 → ℝ}
    (hF : Continuous F) (hG : Continuous G) {x₀ : Space3}
    (hx₀ : x₀ ∈ (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3)) (hne : F x₀ ≠ G x₀) :
    (memLp_of_continuous_on_cube (q := q) hF).toLp F ≠
      (memLp_of_continuous_on_cube (q := q) hG).toLp G := by
  intro heq
  have hae : F =ᵐ[volume.restrict (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3)] G := by
    have h1 := (memLp_of_continuous_on_cube (q := q) hF).coeFn_toLp
    rw [heq] at h1; exact h1.symm.trans (memLp_of_continuous_on_cube (q := q) hG).coeFn_toLp
  have hne_open : IsOpen {x : Space3 | F x ≠ G x} := isOpen_ne_fun hF hG
  have hpos := ((rectDomain (1 / 2) (1 / 2) (1 / 2)).isOpen.inter hne_open).measure_pos
    volume ⟨x₀, hx₀, hne⟩
  have hzero : volume ((rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3) ∩
      {x | F x ≠ G x}) = 0 := by
    rw [Set.inter_comm, ← Measure.restrict_apply hne_open.measurableSet]; exact ae_iff.mp hae
  exact hpos.ne' hzero

theorem volume_real_cube_half :
    volume.real (rectDomain (1 / 2) (1 / 2) (1 / 2) : Set Space3) = 1 / 8 := by
  have h := integral_cube_x_only (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one,
    show volume.real (Ioo (-1 / 4 : ℝ) (1 / 4)) = 1 / 2 by
      simp [Measure.real, Real.volume_Ioo]; norm_num] at h
  linarith

theorem sec1_source_pair_props :
    let Ω : Opens Space3 := rectDomain (1 / 2) (1 / 2) (1 / 2)
    let hbdd : Bornology.IsBounded (Ω : Set Space3) := isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)
    let p : ℝ≥0∞ := 5 / 4
    let _instP : Fact (1 ≤ p) :=
      ⟨ENNReal.le_div_iff_mul_le (Or.inr (by simp)) (Or.inl (by simp)) |>.mpr (by norm_num)⟩
    let L : LpSpace Ω p →L[ℝ] LpSpace Ω 1 :=
      lightSheetCLM Ω hbdd p sec1L sec1H sec1L_props.1.continuous.measurable
        sec1H_props.1.continuous.measurable sec1L_props.2.2.2.1 sec1H_props.2.2.2.1
    ∃ (u₁ u₂ : LpSpace Ω p) (μ_dag : LpSpace Ω ∞),
      u₁ ≠ u₂ ∧ μ_dag ≠ 0 ∧ L u₁ = L u₂ ∧ L u₁ ∈ l1ProbSimplex Ω ∧
      ((L u₁ : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] fun q ↦ sec1GStarFun (q 0)) ∧
      ((μ_dag : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] sec1MuFun) ∧
      constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap ∧
      (∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1) ∧
      (∀ u' : LpSpace Ω p, ((adjointL1Linfty Ω p L μ_dag u' : ℝ) : EReal) ≤ tvExtended Ω p u') ∧
      (∀ u ∈ ({u₁, u₂} : Set (LpSpace Ω p)),
        u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω (u : Space3 → ℝ) ∧
        0 < tvExtended Ω p u ∧ tvExtended Ω p u ≠ ⊤ ∧
        ((adjointL1Linfty Ω p L μ_dag u : ℝ) : EReal) = tvExtended Ω p u ∧
        IsTVMinimizingSolution Ω p L (L u₁) u ∧ SatisfiesSourceCondition Ω p L u μ_dag) := by
  intro Ω hbdd p _instP L
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  have hF1_cont : Continuous fun s : Space3 ↦ (1 / sec1Mass) * sec1Phi1Raw (s 0) :=
    continuous_const.mul ((continuous_const.add sec1SmoothStep_cd.continuous).comp p0.continuous)
  have hF2_cont : Continuous fun s : Space3 ↦ (1 / sec1Mass) * sec1Phi2Raw (s 0) :=
    continuous_const.mul ((continuous_const.add sec1SmoothStep_cd.continuous).comp p0.continuous)
  have hmu_cont : Continuous sec1MuFun := continuous_const.mul
    ((((sec1MuPosBump.continuous.comp (continuous_id.sub continuous_const)).sub
      (sec1MuPosBump.continuous.comp (continuous_id.add continuous_const))).div_const _).comp
      p0.continuous)
  let u₁ : LpSpace Ω p := (memLp_of_continuous_on_cube (q := p) hF1_cont).toLp _
  let u₂ : LpSpace Ω p := (memLp_of_continuous_on_cube (q := p) hF2_cont).toLp _
  let μ_dag : LpSpace Ω ∞ := (memLp_of_continuous_on_cube (q := ∞) hmu_cont).toLp sec1MuFun
  have hu₁_ae := (memLp_of_continuous_on_cube (q := p) hF1_cont).coeFn_toLp
  have hu₂_ae := (memLp_of_continuous_on_cube (q := p) hF2_cont).coeFn_toLp
  have hmu_ae := (memLp_of_continuous_on_cube (q := ∞) hmu_cont).coeFn_toLp
  have hne_u : u₁ ≠ u₂ := lp_ne_of_continuous_ne hF1_cont hF2_cont (x₀ := mkSpace3 (5 / 256) 0 0)
    (by rw [SetLike.mem_coe, mem_rectDomain_iff]; simp; norm_num)
    (fun h ↦ sec1Phi1Raw_ne_sec1Phi2Raw (mul_left_cancel₀ (one_div_ne_zero sec1Mass_pos.ne')
      (by simpa [mkSpace3_def] using h)))
  have hne_mu : μ_dag ≠ 0 := by
    rw [show (0 : LpSpace Ω ∞) = (memLp_of_continuous_on_cube (q := ∞) continuous_const).toLp
      (fun _ ↦ (0 : ℝ)) from Lp.ext ((Lp.coeFn_zero ℝ ∞ _).trans
        (memLp_of_continuous_on_cube (q := ∞) continuous_const).coeFn_toLp.symm)]
    refine lp_ne_of_continuous_ne hmu_cont continuous_const (x₀ := mkSpace3 (5 / 32) 0 0)
      (by rw [SetLike.mem_coe, mem_rectDomain_iff]; simp; norm_num) (ne_of_gt ?_)
    have hm2 : sec1MuPos (5 / 32 + 5 / 32) = 0 :=
      sec1MuPos_zero_of_le (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    have hm1 : 0 < sec1MuPos (5 / 32 - 5 / 32) := by
      rw [sub_self]
      exact sec1MuPosBump.pos_of_mem_ball (Metric.mem_ball_self sec1MuPosBump.rOut_pos)
    dsimp [sec1MuFun, sec1Mu1]; simp only [mkSpace3_zero]; rw [hm2, sub_zero]
    exact mul_pos (div_pos (by norm_num) sec1Ch_pos) (div_pos hm1 sec1MuMass_pos)
  have hLu_ae_gen : ∀ (u : LpSpace Ω p) (φ : ℝ → ℝ),
      ((u : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] fun s ↦ (1 / sec1Mass) * φ (s 0)) →
      (∀ s, s ∉ Ioo (1 / 64 : ℝ) (3 / 128) → φ s = sec1Phi1Raw s) →
      (L u : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] fun q ↦ sec1GStarFun (q 0) := by
    intro u φ hu_ae hφ_eq
    filter_upwards [coeFn_lightSheetCLM Ω hbdd p sec1L sec1H sec1L_props.1.continuous.measurable
      sec1H_props.1.continuous.measurable sec1L_props.2.2.2.1 sec1H_props.2.2.2.1 u,
      ae_restrict_mem Ω.isOpen.measurableSet] with q hLq hq
    have hint_ae : (fun s : Space3 ↦ sec1L (mkSpace3 (s 0) (s 1) (s 2 + q 2)) *
          sec1H (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2 + q 2)) * (u : Space3 → ℝ) s) =ᵐ[
            volume.restrict (Ω : Set Space3)]
        fun s ↦ sec1L (mkSpace3 (s 0) (s 1) (s 2 + q 2)) *
          sec1H (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2 + q 2)) * ((1 / sec1Mass) * φ (s 0)) :=
      hu_ae.mono fun s hs ↦ by simp only [hs]
    have hform : lightSheetDomainIntegral Ω sec1L sec1H
        (fun s ↦ (1 / sec1Mass) * φ (s 0)) q =
        (1 / 4 : ℝ) * ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
          sec1L1 s * sec1H1 (q 0 - s) * ((1 / sec1Mass) * φ s) :=
      sec1_L_x_formula (fun x ↦ (1 / sec1Mass) * φ x) hq
    rw [hLq, lightSheetDomainIntegral_eq_setIntegral, integral_congr_ae hint_ae,
      ← lightSheetDomainIntegral_eq_setIntegral, hform]
    have hcongr : ∫ s in Ioo (-1 / 4 : ℝ) (1 / 4),
        sec1L1 s * sec1H1 (q 0 - s) * ((1 / sec1Mass) * φ s) =
        (1 / sec1Mass) * sec1InnerL (q 0) := by
      dsimp [sec1InnerL]; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      by_cases hs : s ∈ Ioo (1 / 64 : ℝ) (3 / 128)
      · rw [sec1L1_zero_on_gap hs.1.le hs.2.le]; ring
      · rw [hφ_eq s hs]; ring
    rw [hcongr]; dsimp [sec1GStarFun]; ring
  have hLu1_ae := hLu_ae_gen u₁ sec1Phi1Raw hu₁_ae (fun _ _ ↦ rfl)
  have hLu_eq : L u₁ = L u₂ := Lp.ext (hLu1_ae.trans
    (hLu_ae_gen u₂ sec1Phi2Raw hu₂_ae (fun s hs ↦ (sec1Phi_eq_outside_gap s hs).symm)).symm)
  have hLu1_simp : L u₁ ∈ l1ProbSimplex Ω := by
    rw [mem_l1ProbSimplex_iff]; refine ⟨mem_lpNonnegCone_iff.mpr ?_, ?_⟩
    · filter_upwards [hLu1_ae, ae_restrict_mem Ω.isOpen.measurableSet] with q hq hqΩ
      rw [hq]; change q ∈ rectDomain (1 / 2) (1 / 2) (1 / 2) at hqΩ
      rw [mem_rectDomain_iff, mem_Ioo, show -(1 / 2 : ℝ) / 2 = -1 / 4 by norm_num,
        show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hqΩ
      exact (mul_pos (one_div_pos.mpr (mul_pos (by norm_num) sec1Mass_pos))
        (sec1InnerL_pos_on_Icc (q 0) (Ioo_subset_Icc_self hqΩ.1))).le
    · rw [integral_congr_ae hLu1_ae, integral_cube_x_only sec1GStarFun]
      simp only [sec1GStarFun, integral_const_mul]
      have h2 : (∫ x in Ioo (-1 / 4 : ℝ) (1 / 4), sec1InnerL x) = 16 * sec1Mass := by
        dsimp [sec1Mass]; ring
      rw [h2, show (16 : ℝ) = 4 ^ 2 by norm_num]; field_simp [sec1Mass_pos.ne']
  have hker : constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap :=
    (constOneLp_notMem_ker_of_pos_at_zero Ω hbdd p sec1L sec1H sec1L_props.1.continuous
      sec1H_props.1.continuous sec1L_props.2.2.2.1 sec1H_props.2.2.2.1 sec1L_props.2.2.1
      sec1H_props.2.2.1 (by rw [SetLike.mem_coe, mem_rectDomain_iff]; simp; norm_num)
      (by linarith [sec1L_props.2.2.2.2.1]) (by linarith [sec1H_props.2.2.2.2.1])).2
  have hpos : ∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1 := fun _ hu ↦
    lightSheetCLM_mem_lpNonnegCone Ω hbdd p sec1L sec1H sec1L_props.1.continuous.measurable
      sec1H_props.1.continuous.measurable sec1L_props.2.2.2.1 sec1H_props.2.2.2.1
      sec1L_props.2.2.1 sec1H_props.2.2.1 hu
  have hadj_eq : ∀ u' : LpSpace Ω p, adjointL1Linfty Ω p L μ_dag u' =
      ∫ s in (Ω : Set Space3), (u' : Space3 → ℝ) s * deriv sec1Psi (s 0) := fun u' ↦ by
    rw [adjointL1Linfty_apply]
    have hstep1 : ∫ q in (Ω : Set Space3), (μ_dag : Space3 → ℝ) q * (L u' : Space3 → ℝ) q =
        ∫ q in (Ω : Set Space3), ∫ s in (Ω : Set Space3),
          sec1MuFun q * (sec1L1 (s 0) * sec1H1 (q 0 - s 0) * (u' : Space3 → ℝ) s) := by
      refine integral_congr_ae ?_
      filter_upwards [hmu_ae, coeFn_lightSheetCLM Ω hbdd p sec1L sec1H
        sec1L_props.1.continuous.measurable sec1H_props.1.continuous.measurable
        sec1L_props.2.2.2.1 sec1H_props.2.2.2.1 u',
        ae_restrict_mem Ω.isOpen.measurableSet] with q hmq hLq hq
      rw [hmq, hLq, lightSheetDomainIntegral_eq_setIntegral, ← integral_const_mul]
      exact setIntegral_congr_fun Ω.isOpen.measurableSet fun s hs ↦
        by rw [shiftedKernel_sec1 q s hq hs]
    rw [hstep1]
    obtain ⟨Cμ, hCμ⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hmu_cont.continuousOn
    have hprod_int : Integrable (fun qs : Space3 × Space3 ↦
        sec1MuFun qs.1 * (sec1L1 (qs.2 0) * sec1H1 (qs.1 0 - qs.2 0) * (u' : Space3 → ℝ) qs.2))
        ((volume.restrict (Ω : Set Space3)).prod (volume.restrict (Ω : Set Space3))) := by
      refine ((integrable_const (2 * Cμ)).mul_prod
        ((Lp.memLp u').integrable (Fact.out : 1 ≤ p)).norm).mono'
        ((hmu_cont.comp continuous_fst).aestronglyMeasurable.mul
          ((((sec1L1_cd.continuous.comp (p0.continuous.comp continuous_snd)).mul
            (sec1H1Bump.continuous.comp ((p0.continuous.comp continuous_fst).sub
              (p0.continuous.comp continuous_snd)))).aestronglyMeasurable).mul
            ((Lp.aestronglyMeasurable u').comp_snd))) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem Ω.isOpen.measurableSet)] with qs hq1
      have hH_nn : 0 ≤ sec1H1 (qs.1 0 - qs.2 0) := sec1H1Bump.nonneg' (qs.1 0 - qs.2 0)
      have hL_nn : 0 ≤ sec1L1 (qs.2 0) := (sec1L1_bounds (qs.2 0)).1
      rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hL_nn, Real.norm_of_nonneg hH_nn]
      have hCμ0 : 0 ≤ Cμ := (norm_nonneg _).trans (hCμ qs.1 (subset_closure hq1))
      have h1 : sec1L1 (qs.2 0) * sec1H1 (qs.1 0 - qs.2 0) ≤ 2 :=
        (mul_le_mul (sec1L1_bounds (qs.2 0)).2 (sec1H1Bump.le_one (x := qs.1 0 - qs.2 0))
          hH_nn (by norm_num)).trans_eq (mul_one _)
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul (hCμ qs.1 (subset_closure hq1)) h1
        (mul_nonneg hL_nn hH_nn) hCμ0) (norm_nonneg ((u' : Space3 → ℝ) qs.2))
      linarith [h2]
    rw [MeasureTheory.integral_integral_swap hprod_int]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun s hs ↦ ?_
    have hpull : ∫ q in (Ω : Set Space3),
        sec1MuFun q * (sec1L1 (s 0) * sec1H1 (q 0 - s 0) * (u' : Space3 → ℝ) s) =
        (u' : Space3 → ℝ) s * (sec1L1 (s 0) *
          ∫ q in (Ω : Set Space3), sec1MuFun q * sec1H1 (q 0 - s 0)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact setIntegral_congr_fun Ω.isOpen.measurableSet fun q _ ↦ by ring
    have hq_int : ∫ q in (Ω : Set Space3), sec1MuFun q * sec1H1 (q 0 - s 0) = sec1AFun (s 0) := by
      have hsub : (fun q : Space3 ↦ sec1MuFun q * sec1H1 (q 0 - s 0)) =
          fun q ↦ (4 / sec1Ch) * sec1Mu1 (q 0) * sec1H1 (q 0 - s 0) := rfl
      rw [hsub, integral_cube_x_only (fun x ↦ (4 / sec1Ch) * sec1Mu1 x * sec1H1 (x - s 0)),
        show (fun x ↦ (4 / sec1Ch) * sec1Mu1 x * sec1H1 (x - s 0)) =
          fun x ↦ (4 / sec1Ch) * (sec1H1 (x - s 0) * sec1Mu1 x) by ext x; ring,
        integral_const_mul]; dsimp [sec1AFun]; ring
    have hL1A : sec1L1 (s 0) * sec1AFun (s 0) = sec1AFun (s 0) := by
      by_cases hs1 : |s 0| ≤ 11 / 128
      · rw [sec1AFun_supp (s 0) (Or.inl hs1), mul_zero]
      · push Not at hs1; change s ∈ rectDomain (1 / 2) (1 / 2) (1 / 2) at hs
        rw [mem_rectDomain_iff, mem_Ioo, show -(1 / 2 : ℝ) / 2 = -1 / 4 by norm_num,
          show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hs
        rw [sec1L1_one_on_band (by linarith) (abs_le.mpr ⟨by linarith [hs.1.1], hs.1.2.le⟩),
          one_mul]
    rw [hpull, hq_int, hL1A, sec1Psi_deriv]
  have hadj_le : ∀ u' : LpSpace Ω p,
      ((adjointL1Linfty Ω p L μ_dag u' : ℝ) : EReal) ≤ tvExtended Ω p u' := fun u' ↦ by
    by_cases hbv : TauCeti.MemBV volume Ω (u' : Space3 → ℝ)
    · rw [tvExtended_of_memBV hbv]
      rcases le_or_gt (adjointL1Linfty Ω p L μ_dag u') 0 with hle | hpos'
      · exact (EReal.coe_nonpos.mpr hle).trans (EReal.coe_ennreal_nonneg _)
      · have hle_tv := integral_mul_deriv_x_le_totalVariationOn sec1Psi sec1Psi_cd
          sec1Psi_properties.1 sec1Psi_properties.2.1 u'
          ((Lp.memLp u').integrable (Fact.out : 1 ≤ p))
        rw [← hadj_eq u'] at hle_tv
        rw [show ((adjointL1Linfty Ω p L μ_dag u' : ℝ) : EReal) =
            (ENNReal.ofReal (adjointL1Linfty Ω p L μ_dag u')).toEReal by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hpos'.le]]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_tv
    · rw [tvExtended_of_not_memBV hbv]; exact le_top
  have hu_props : ∀ (u : LpSpace Ω p) (φ : ℝ → ℝ) (b_step : ℝ),
      1 / 64 < b_step → b_step ≤ 3 / 128 →
      φ = (fun s ↦ 1 + sec1SmoothStep (1 / 64) b_step s) →
      ((u : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] fun s ↦ (1 / sec1Mass) * φ (s 0)) →
      L u = L u₁ →
      u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω (u : Space3 → ℝ) ∧
        0 < tvExtended Ω p u ∧ tvExtended Ω p u ≠ ⊤ ∧
        ((adjointL1Linfty Ω p L μ_dag u : ℝ) : EReal) = tvExtended Ω p u ∧
        IsTVMinimizingSolution Ω p L (L u₁) u ∧ SatisfiesSourceCondition Ω p L u μ_dag := by
    intro u φ b_step hb1 hb2 hφ_def hu_ae hLu
    have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hφ_def ▸ contDiff_const.add sec1SmoothStep_cd
    have hφ_mono : Monotone φ := hφ_def ▸ fun _ _ h ↦ by linarith [sec1SmoothStep_mono hb1 h]
    have hφ_lo : ∀ s ≤ 1 / 64, φ s = 1 := fun s hs ↦ by
      rw [hφ_def]; dsimp [sec1SmoothStep]
      rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by linarith)), add_zero]
    have hφ_hi : ∀ s, b_step ≤ s → φ s = 2 := fun s hs ↦ by
      rw [hφ_def]; dsimp [sec1SmoothStep]
      rw [Real.smoothTransition.one_of_one_le
        ((one_le_div (by linarith)).mpr (by linarith))]
      norm_num
    have hu_cone : u ∈ lpNonnegCone Ω p := mem_lpNonnegCone_iff.mpr
      (hu_ae.mono fun s hs ↦ by
        rw [hs, hφ_def]; refine mul_nonneg (one_div_nonneg.mpr sec1Mass_pos.le) ?_
        change 0 ≤ 1 + Real.smoothTransition _
        linarith [Real.smoothTransition.nonneg ((s 0 - 1 / 64) / (b_step - 1 / 64))])
    have htv_eq_raw : TauCeti.totalVariationOn volume Ω (u : Space3 → ℝ) =
        ENNReal.ofReal (1 / (4 * sec1Mass)) := by
      rw [TauCeti.totalVariationOn_congr_ae hu_ae, sec1Phi_tv_eq φ hφ_cd hφ_mono,
        hφ_hi (1 / 4) (by linarith), hφ_lo (-1 / 4) (by norm_num)]; norm_num
    have hu_bv : TauCeti.MemBV volume Ω (u : Space3 → ℝ) :=
      TauCeti.memBV_iff.mpr ⟨(Lp.memLp u).integrable (Fact.out : 1 ≤ p),
        htv_eq_raw.symm ▸ ENNReal.ofReal_lt_top⟩
    have htv_val : tvExtended Ω p u = ((1 / (4 * sec1Mass) : ℝ) : EReal) := by
      rw [tvExtended_of_memBV hu_bv, htv_eq_raw, EReal.coe_ennreal_ofReal,
        max_eq_left (one_div_nonneg.mpr (mul_nonneg (by norm_num) sec1Mass_pos.le))]
    have hadj_u : adjointL1Linfty Ω p L μ_dag u = 1 / (4 * sec1Mass) := by
      rw [hadj_eq u, integral_congr_ae (hu_ae.mono fun s hs ↦ by rw [hs]),
        integral_cube_x_only (fun x ↦ (1 / sec1Mass) * φ x * deriv sec1Psi x),
        show (fun x ↦ (1 / sec1Mass) * φ x * deriv sec1Psi x) =
          fun x ↦ (1 / sec1Mass) * (φ x * deriv sec1Psi x) by ext x; ring,
        integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4),
        intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 / 4 : ℝ)) (b := 1 / 4)
          (fun x _ ↦ (hφ_cd.differentiable (by simp)).differentiableAt.hasDerivAt)
          (fun x _ ↦ (sec1Psi_cd.differentiable (by simp)).differentiableAt.hasDerivAt)
          ((hφ_cd.continuous_deriv (by simp)).intervalIntegrable _ _)
          ((sec1Psi_cd.continuous_deriv (by simp)).intervalIntegrable _ _),
        image_eq_zero_of_notMem_tsupport (fun h ↦ (sec1Psi_properties.1 h).2.ne rfl),
        image_eq_zero_of_notMem_tsupport (fun h ↦ (sec1Psi_properties.1 h).1.ne rfl)]
      have hcongr_d : ∫ x in (-1 / 4 : ℝ)..(1 / 4), deriv φ x * sec1Psi x =
          -(∫ x in (-1 / 4 : ℝ)..(1 / 4), deriv φ x) := by
        rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun x _ ↦ ?_
        by_cases hx : x ∈ Icc (-11 / 128 : ℝ) (11 / 128)
        · rw [sec1Psi_properties.2.2 x hx]; ring
        · have hd0 : deriv φ x = 0 := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hx
            rcases hx with hlt | hgt
            · have hev : φ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
                Filter.eventually_of_mem (Iio_mem_nhds (by linarith : x < 1 / 64))
                  fun y hy ↦ hφ_lo y (le_of_lt hy)
              rw [hev.deriv_eq]; simp
            · have hev : φ =ᶠ[𝓝 x] fun _ ↦ (2 : ℝ) :=
                Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : b_step < x))
                  fun y hy ↦ hφ_hi y (le_of_lt hy)
              rw [hev.deriv_eq]; simp
          rw [hd0, zero_mul, neg_zero]
      rw [hcongr_d, intervalIntegral.integral_deriv_eq_sub
        (fun x _ ↦ (hφ_cd.differentiable (by simp)).differentiableAt)
        ((hφ_cd.continuous_deriv (by simp)).intervalIntegrable _ _),
        hφ_hi (1 / 4) (by linarith), hφ_lo (-1 / 4) (by norm_num)]; ring
    refine ⟨hu_cone, hu_bv,
      htv_val ▸ EReal.coe_pos.mpr (one_div_pos.mpr (mul_pos (by norm_num) sec1Mass_pos)),
      htv_val ▸ EReal.coe_ne_top _, by rw [hadj_u, htv_val], ?_, ?_⟩
    · rw [isTVMinimizingSolution_iff]
      refine ⟨hu_cone, htv_val ▸ EReal.coe_ne_top _, hLu, fun u' _ hLu' ↦ ?_⟩
      rw [htv_val, ← hadj_u, show adjointL1Linfty Ω p L μ_dag u = adjointL1Linfty Ω p L μ_dag u' by
        rw [adjointL1Linfty_apply, adjointL1Linfty_apply, hLu, hLu']]
      exact hadj_le u'
    · rw [satisfiesSourceCondition_iff, TauCeti.mem_subdifferential_iff]
      refine ⟨tvExtended_ne_bot Ω p u, htv_val ▸ EReal.coe_ne_top _, fun u' ↦ ?_⟩
      rw [dualPairing_apply, map_sub, htv_val, ← EReal.coe_add, hadj_u, add_sub_cancel]
      exact hadj_le u'
  refine ⟨u₁, u₂, μ_dag, hne_u, hne_mu, hLu_eq, hLu1_simp, hLu1_ae, hmu_ae, hker, hpos, hadj_le, ?_⟩
  rintro u (rfl | rfl)
  · exact hu_props u₁ sec1Phi1Raw (3 / 128) (by norm_num) le_rfl rfl hu₁_ae rfl
  · exact hu_props u₂ sec1Phi2Raw (5 / 256) (by norm_num) (by norm_num) rfl hu₂_ae hLu_eq.symm

/-- **Joint Section 3 non-vacuity witness**: on `Ω = rectDomain (1 / 2) (1 / 2) (1 / 2)` with
`p = 5 / 4 ∈ (1, 3 / 2)`, there exist smooth nonnegative compactly supported symmetric kernels
`l, h : Space3 → ℝ` (`constOneLp ∉ ker L`, `L` maps `lpNonnegCone` into `lpNonnegCone`), a
non-constant ground truth `u_dag : LpSpace Ω p`, and a nonzero source dual variable
`μ_dag : LpSpace Ω ∞` (`μ_dag ≠ 0`) simultaneously satisfying `IsTVMinimizingSolution`, simplex
normalization `L u_dag ∈ l1ProbSimplex Ω`, `0 < tvExtended Ω p u_dag`, `tvExtended Ω p u_dag ≠ ⊤`,
and `SatisfiesSourceCondition Ω p L u_dag μ_dag`. -/
theorem exists_joint_nonvacuous_section3_instance :
    let Ω : Opens Space3 := rectDomain (1 / 2) (1 / 2) (1 / 2)
    let hbdd : Bornology.IsBounded (Ω : Set Space3) := isBounded_rectDomain (1 / 2) (1 / 2) (1 / 2)
    let p : ℝ≥0∞ := 5 / 4
    let _instP : Fact (1 ≤ p) :=
      ⟨ENNReal.le_div_iff_mul_le (Or.inr (by simp)) (Or.inl (by simp)) |>.mpr (by norm_num)⟩
    ∃ (l h : Space3 → ℝ) (hl_cd : ContDiff ℝ (⊤ : ℕ∞) l) (hh_cd : ContDiff ℝ (⊤ : ℕ∞) h)
      (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂),
      HasCompactSupport l ∧ HasCompactSupport h ∧ (∀ x, 0 ≤ l x) ∧ (∀ x, 0 ≤ h x) ∧
      (∀ x y z, l (mkSpace3 (-x) y (-z)) = l (mkSpace3 x y z)) ∧
      (∀ x y z, h (mkSpace3 (-x) (-y) (-z)) = h (mkSpace3 x y z)) ∧
      (Function.support l ∩ Function.support h).Nonempty ∧
      let L : LpSpace Ω p →L[ℝ] LpSpace Ω 1 :=
        lightSheetCLM Ω hbdd p l h hl_cd.continuous.measurable hh_cd.continuous.measurable
          hl_bdd hh_bdd
      constOneLp Ω hbdd p ∉ LinearMap.ker L.toLinearMap ∧
      (∀ u ∈ lpNonnegCone Ω p, L u ∈ lpNonnegCone Ω 1) ∧
      ∃ (u_dag : LpSpace Ω p) (μ_dag : LpSpace Ω ∞),
        μ_dag ≠ 0 ∧ IsTVMinimizingSolution Ω p L (L u_dag) u_dag ∧
        L u_dag ∈ l1ProbSimplex Ω ∧ 0 < tvExtended Ω p u_dag ∧ tvExtended Ω p u_dag ≠ ⊤ ∧
        SatisfiesSourceCondition Ω p L u_dag μ_dag := by
  intro Ω hbdd p _instP
  obtain ⟨u₁, u₂, μ_dag, -, hne_mu, -, hLu1_simp, -, -, hker, hpos, -, hprops⟩ :=
    sec1_source_pair_props
  obtain ⟨-, -, htv_pos, htv_top, -, htv_min, hsc⟩ :=
    hprops u₁ (Set.mem_insert u₁ ({u₂} : Set (LpSpace Ω p)))
  exact ⟨sec1L, sec1H, sec1L_props.1, sec1H_props.1, sec1L_props.2.2.2.1, sec1H_props.2.2.2.1,
    sec1L_props.2.1, sec1H_props.2.1, sec1L_props.2.2.1, sec1H_props.2.2.1,
    sec1L_props.2.2.2.2.2, sec1H_props.2.2.2.2.2,
    ⟨0, by simp [Function.mem_support, sec1L_props.2.2.2.2.1, sec1H_props.2.2.2.2.1]⟩,
    hker, hpos, u₁, μ_dag, hne_mu, htv_min, hLu1_simp, htv_pos, htv_top, hsc⟩

end Papers.arxiv_2108_03642
