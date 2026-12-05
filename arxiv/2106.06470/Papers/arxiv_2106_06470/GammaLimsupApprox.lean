module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.GammaLimsupSBV

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.BoundedVariation.Convolution
import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# `SBV²` Density Relaxation of `BV` Admissible Pairs (`arXiv:2106.06470v2`)

Three-part mollification, jump truncation, and `L^∞`-scaling approximation of admissible pairs
`(u, γ) ∈ BV(a, b) × 𝓜(a, b)` with `‖u‖_{L^∞(a, b)} ≤ K` by `SBV²(a, b) × 𝓜(a, b)` pairs in
`L¹(a, b)` and the flat norm with asymptotically non-increasing limiting energy under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».stepSum`: finite right-continuous jump sum `∑_{y ∈ F, y ≤ x} c(y)`.
- `Papers.«arxiv-2106.06470».ac_add_stepSum_sbv2_props`: `SBV²(a, b)` membership, Radon derivative
  decomposition, and cohesive jump sum of `φ + stepSum F c`.
- `Papers.«arxiv-2106.06470».flatNormIoo_admissible_sub_le`: flat-norm difference estimate for two
  admissible `(u_i, γ_i)` pairs in terms of `‖u₁ - u₂‖_{L¹}` and `‖(u₁' - g₁) - (u₂' - g₂)‖_{L¹}`.
- `Papers.«arxiv-2106.06470».nonneg_and_abs_le_of_memLinftyLe_rc`: pointwise `|uR x| ≤ K` bound.
- `Papers.«arxiv-2106.06470».exists_sbv2_recovery_approx_uniform`: uniform-on-`(a, b)` AC-plus-step
  `SBV²` approximation of a right-continuous `BV` representative `uR` with limiting energy bound.
- `Papers.«arxiv-2106.06470».exists_sbv2_recovery_approx`: `SBV²(a, b)` recovery approximation of
  every admissible `(u, γ) ∈ BV(a, b) × 𝓜(a, b)`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:upper-limit`, recovery approximation in proof of Theorem
  `thm:Gmma-limsup` (`main.tex:1402–1489`).

## Formalization notes

None.
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology Distributions Convolution

namespace Papers.arxiv_2106_06470

/-! ### 1. `SBV²` structure of AC-plus-step functions and flat-norm difference bound -/

private lemma integrable_deriv_mul {a b : ℝ} (ψ : 𝓓(iooOpens a b, ℝ)) {w : ℝ → ℝ}
    (hw : IntegrableOn w (Ioo a b) volume) : Integrable (fun x ↦ deriv ψ x * w x) volume := by
  have hd_c : Continuous (deriv (ψ : ℝ → ℝ)) := (ψ.contDiff.of_le (by simp)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.deriv.exists_bound_of_continuous hd_c
  have hind : (fun x ↦ deriv ψ x * w x) = (Ioo a b).indicator (fun x ↦ deriv ψ x * w x) :=
    funext fun x ↦ if hx : x ∈ Ioo a b then by rw [indicator_of_mem hx]
      else by rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (ψ.tsupport_subset (tsupport_deriv_subset hm)), zero_mul]
  rw [hind, integrable_indicator_iff measurableSet_Ioo]
  refine Integrable.mono' (hw.norm.const_mul C)
    (hd_c.aestronglyMeasurable.restrict.mul hw.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (deriv ψ x), ← Real.norm_eq_abs (w x)]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

/-- Finite right-continuous jump sum `∑_{y ∈ F} c(y) 1_{[y, ∞)}(x)`. -/
noncomputable def stepSum (F : Finset ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ y ∈ F, if y ≤ x then c y else 0

/-- Unapplied unfolding identity for `stepSum`. -/
theorem stepSum_def (F : Finset ℝ) (c : ℝ → ℝ) :
    stepSum F c = fun x ↦ ∑ y ∈ F, if y ≤ x then c y else 0 := by
  funext x; unfold stepSum; rfl

/-- Pointwise evaluation of `stepSum`. -/
@[simp] theorem stepSum_apply (F : Finset ℝ) (c : ℝ → ℝ) (x : ℝ) :
    stepSum F c x = ∑ y ∈ F, if y ≤ x then c y else 0 := by
  unfold stepSum; rfl

private lemma boundedVariationOn_singleStep (y r : ℝ) :
    BoundedVariationOn (fun x : ℝ ↦ if y ≤ x then r else 0) univ := by
  let f : ℝ → ℝ := fun x ↦ if y ≤ x then r else 0
  let ind : ℝ → ℝ := (Ici y).indicator 1
  have hind_mono : Monotone ind := fun x₁ x₂ hle ↦ by
    by_cases h₁ : y ≤ x₁
    · simp [ind, h₁, h₁.trans hle]
    · by_cases h₂ : y ≤ x₂ <;> simp [ind, h₁, h₂]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := |r|)) (iSup_le fun ⟨n, p, hp, _⟩ ↦ ?_)
  have hterm (i : ℕ) : edist (f (p (i + 1))) (f (p i)) =
      ENNReal.ofReal (|r| * (ind (p (i + 1)) - ind (p i))) := by
    have hf_eq (z : ℝ) : f z = r * ind z := by by_cases hz : y ≤ z <;> simp [f, ind, hz]
    rw [edist_dist, Real.dist_eq, hf_eq, hf_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (hind_mono (hp (Nat.le_succ i))))]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (abs_nonneg r) (sub_nonneg.mpr (hind_mono (hp (Nat.le_succ i)))),
    ← Finset.mul_sum, Finset.sum_range_sub (fun i ↦ ind (p i)) n]
  have h0 : 0 ≤ ind (p 0) := by by_cases h : y ≤ p 0 <;> simp [ind, h]
  have h1 : ind (p n) ≤ 1 := by by_cases h : y ≤ p n <;> simp [ind, h]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg r])

private lemma boundedVariationOn_stepSum (F : Finset ℝ) (c : ℝ → ℝ) :
    BoundedVariationOn (stepSum F c) univ := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rw [show stepSum ∅ c = fun _ ↦ 0 from funext fun _ ↦ by simp]
    exact ne_of_eq_of_ne (eVariationOn.constant_on (fun _ ⟨_, _, h₁⟩ _ ⟨_, _, h₂⟩ ↦
      h₁.symm.trans h₂)) ENNReal.zero_ne_top
  | insert y₀ s hy₀ ih =>
    rw [show stepSum (insert y₀ s) c = fun x ↦ (if y₀ ≤ x then c y₀ else 0) + stepSum s c x from
      funext fun x ↦ by simp [Finset.sum_insert hy₀]]
    exact BoundedVariationOn.add (boundedVariationOn_singleStep y₀ (c y₀)) ih

private lemma tendsto_stepSum_sides (F : Finset ℝ) (c : ℝ → ℝ) (x : ℝ) :
    Tendsto (stepSum F c) (𝓝[>] x) (𝓝 (stepSum F c x)) ∧
      Tendsto (stepSum F c) (𝓝[<] x) (𝓝 (∑ y ∈ F, if y < x then c y else 0)) := by
  classical
  refine ⟨?_, ?_⟩ <;> simp_rw [stepSum_def] <;> refine tendsto_finsetSum F fun y _ ↦ ?_
  · by_cases hyx : y ≤ x
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hyx).elim]
      exact tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with z (hz : x < z)
        using (ite_eq_left_iff.mpr fun hnot ↦ (hnot (hyx.trans hz.le)).elim).symm)
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hyx hc).elim]; push Not at hyx
      exact tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsGT hyx] with z ⟨_, hzy⟩
        using (ite_eq_right_iff.mpr fun hnot ↦ (hzy.not_ge hnot).elim).symm)
  · by_cases hyx : y < x
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc hyx).elim]
      exact tendsto_const_nhds.congr' (by filter_upwards [Ioo_mem_nhdsLT hyx] with z ⟨hyz, _⟩
        using (ite_eq_left_iff.mpr fun hnot ↦ (hnot hyz.le).elim).symm)
    · rw [ite_eq_right_iff.mpr fun hc ↦ (hyx hc).elim]; push Not at hyx
      exact tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with z (hz : z < x)
        using (ite_eq_right_iff.mpr fun hnot ↦ ((hz.trans_le hyx).not_ge hnot).elim).symm)

private lemma isPurelyAtomic_and_ms_finset_sum_dirac {a b : ℝ} (S : Finset (Ioo a b))
    (r : Ioo a b → ℝ) :
    IsPurelyAtomicSignedMeasure (∑ z ∈ S, r z • (Measure.dirac z).toSignedMeasure) ∧
      (∑ z ∈ S, r z • (Measure.dirac z).toSignedMeasure) ⟂ᵥ
        (lebesgueIoo a b).toENNRealVectorMeasure := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨isPurelyAtomicSignedMeasure_zero, VectorMeasure.MutuallySingular.zero_left⟩
  | insert z₀ s hz₀ ih =>
    rw [Finset.sum_insert hz₀]
    have hdir : IsPurelyAtomicSignedMeasure (Measure.dirac z₀).toSignedMeasure :=
      ⟨{z₀}, countable_singleton z₀, by
        rw [SignedMeasure.totalVariation_eq_variation, Measure.variation_toSignedMeasure]; simp⟩
    rcases hdir.smul (r z₀) with ⟨A, hAc, hA⟩
    have hms₀ : (r z₀ • (Measure.dirac z₀).toSignedMeasure) ⟂ᵥ
        (lebesgueIoo a b).toENNRealVectorMeasure := by
      rw [SignedMeasure.mutuallySingular_ennreal_iff,
        VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
      exact ⟨Aᶜ, hAc.measurableSet.compl, hA, by
        rw [compl_compl]; exact hAc.measure_zero (lebesgueIoo a b)⟩
    exact ⟨(hdir.smul (r z₀)).add ih.1, hms₀.add_left ih.2⟩

private lemma signedIntegralIoo_attach_dirac {a b : ℝ} (F : Finset ℝ)
    (hF : ∀ y ∈ F, y ∈ Ioo a b) (c : ℝ → ℝ) {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Ioo a b))
    {M : ℝ} (hM : ∀ x ∈ Ioo a b, |φ x| ≤ M) :
    signedIntegralIoo
      (∑ y ∈ F.attach, c y.1 • (Measure.dirac ⟨y.1, hF y.1 y.2⟩).toSignedMeasure) φ =
      ∑ y ∈ F, c y * φ y := by
  classical
  have hsub : ∀ S : Finset (Ioo a b),
      signedIntegralIoo (∑ y ∈ S, c y.1 • (Measure.dirac y).toSignedMeasure) φ =
        ∑ y ∈ S, c y.1 * φ y.1 := fun S ↦
    Finset.induction_on S (by simp [signedIntegralIoo_zero_measure]) fun y₀ s hy₀ ih ↦ by
      rw [Finset.sum_insert hy₀, Finset.sum_insert hy₀,
        signedIntegralIoo_measure_add (integrable_of_continuousOn_bounded hφc hM)
          (integrable_of_continuousOn_bounded hφc hM),
        signedIntegralIoo_measure_smul (c y₀.1) (integrable_of_continuousOn_bounded hφc hM),
        signedIntegralIoo_dirac, ih]
  let emb : {y : ℝ // y ∈ F} ↪ Ioo a b :=
    ⟨fun y ↦ ⟨y.1, hF y.1 y.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : Ioo a b ↦ z.1) h)⟩
  have hmap : (∑ y ∈ F.attach, c y.1 • (Measure.dirac ⟨y.1, hF y.1 y.2⟩).toSignedMeasure) =
      ∑ z ∈ F.attach.map emb, c z.1 • (Measure.dirac z).toSignedMeasure := by
    rw [Finset.sum_map]; rfl
  rw [hmap, hsub, Finset.sum_map]; exact Finset.sum_attach F (fun y ↦ c y * φ y)

/-- `SBV²(a, b)` regularity, Radon derivative decomposition, and cohesive jump sum of
`x ↦ φ x + stepSum F c x` for an absolutely continuous `φ` with `φ' ∈ L²(a, b)` and finite jump
set `F ⊆ (a, b)`. -/
theorem ac_add_stepSum_sbv2_props {a b c₀ : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ_ac : AbsolutelyContinuousOnInterval φ a b)
    (hφ_l2 : MemLp (deriv φ) 2 (volume.restrict (Ioo a b)))
    (F : Finset ℝ) (hF : ∀ y ∈ F, y ∈ Ioo a b) (c : ℝ → ℝ) :
    let v : ℝ → ℝ := fun x ↦ φ x + stepSum F c x
    MemSBV2 a b v ∧ IntegrableOn v (Ioo a b) volume ∧
      bvACDeriv a b v =ᵐ[volume.restrict (Ioo a b)] deriv φ ∧ bvCantorPart a b v = 0 ∧
      bvSingularPart a b v =
        (∑ y ∈ F.attach, c y.1 • (Measure.dirac ⟨y.1, hF y.1 y.2⟩).toSignedMeasure) ∧
      (∀ x ∈ Ioo a b, approxJump v x = if x ∈ F then c x else 0) ∧
      (∑' x : approxJumpSet a b v, cohesiveF c₀ (|approxJump v x.1| / 2)) =
        ∑ y ∈ F, cohesiveF c₀ (|c y| / 2) := by
  classical
  intro v
  let φ_ext : ℝ → ℝ := IccExtend hab.le (fun x : Icc a b ↦ φ x.1)
  have hφ_cont : ContinuousOn φ (Icc a b) := by simpa [uIcc_of_le hab.le] using hφ_ac.continuousOn
  have hφ_ext_cont : Continuous φ_ext :=
    (hφ_cont.comp_continuous continuous_subtype_val fun x ↦ x.2).comp
      (LipschitzWith.projIcc hab.le).continuous
  have hφ_ext_bv : BoundedVariationOn φ_ext univ :=
    BoundedVariationOn.IccExtend (by simpa [uIcc_of_le hab.le] using hφ_ac.boundedVariationOn)
      hab.le
  let vR : ℝ → ℝ := fun x ↦ φ_ext x + stepSum F c x
  have hvR_bv : BoundedVariationOn vR univ :=
    BoundedVariationOn.add hφ_ext_bv (boundedVariationOn_stepSum F c)
  have hvR_ae : vR =ᵐ[volume.restrict (Ioo a b)] v :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
      dsimp [vR, v, φ_ext]; rw [IccExtend_of_mem hab.le _ (Ioo_subset_Icc_self hx)]
  have hvR_int : IntegrableOn vR (Ioo a b) volume :=
    ((hvR_bv.memLp_top.locallyIntegrable le_top).integrableOn_isCompact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hv_int : IntegrableOn v (Ioo a b) volume := hvR_int.congr_fun_ae hvR_ae
  have hv_bv : MemBV volume (iooOpens a b) v :=
    (memBV_congr_ae hvR_ae).mp <| memBV_iff.mpr ⟨hvR_int, hvR_bv.totalVariationOn_lt_top _⟩
  have hvR_rlim (x : ℝ) : vR.rightLim x = vR x :=
    have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨x + 1, lt_add_of_pos_right x zero_lt_one⟩
    rightLim_eq_of_tendsto ((hφ_ext_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      (tendsto_stepSum_sides F c x).1)
  have hvR_llim (x : ℝ) : vR.leftLim x = φ_ext x + ∑ y ∈ F, if y < x then c y else 0 :=
    have : (𝓝[<] x).NeBot := nhdsLT_neBot_of_exists_lt ⟨x - 1, sub_lt_self x zero_lt_one⟩
    leftLim_eq_of_tendsto ((hφ_ext_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add
      (tendsto_stepSum_sides F c x).2)
  have hjump : ∀ x ∈ Ioo a b, approxJump v x = if x ∈ F then c x else 0 := fun x hx ↦ by
    rw [(hasApproxRightLim_and_hasApproxLeftLim_Ioo_of_memBV hv_bv hvR_bv hvR_ae).2.2 x hx,
      hvR_rlim x, hvR_llim x]
    dsimp [vR]
    have hdiff : stepSum F c x - (∑ y ∈ F, if y < x then c y else 0) =
        ∑ y ∈ F, if y = x then c y else 0 := by
      rw [stepSum_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · simp [hlt.le, hlt, hlt.ne]
      · simp
      · simp [hgt.not_ge, hgt.not_gt, hgt.ne']
    have hsum_eq : (∑ y ∈ F, if y = x then c y else 0) = if x ∈ F then c x else 0 := by
      by_cases hxF : x ∈ F
      · rw [Finset.sum_eq_single x (fun y _ hyx ↦ ite_eq_right_iff.mpr fun h ↦ (hyx h).elim)
          (fun hnot ↦ (hnot hxF).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hxF).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hxF h).elim]
        exact Finset.sum_eq_zero fun y hy ↦ ite_eq_right_iff.mpr fun hyx ↦ (hxF (hyx ▸ hy)).elim
    linarith
  let F_nz := F.filter (fun y ↦ c y ≠ 0)
  have hjumpSet : approxJumpSet a b v = (F_nz : Set ℝ) := by
    ext x; simp only [mem_approxJumpSet_iff, Finset.mem_coe, Finset.mem_filter, F_nz]
    refine ⟨fun ⟨hx, hne⟩ ↦ ?_, fun ⟨hxF, hne⟩ ↦ ⟨hF x hxF, ?_⟩⟩
    · rw [hjump x hx] at hne; split_ifs at hne with hxF
      · exact ⟨hxF, hne⟩
      · exact (hne rfl).elim
    · rw [hjump x (hF x hxF), ite_eq_left_iff.mpr fun h ↦ (h hxF).elim]; exact hne
  have hJ_fin : (approxJumpSet a b v).Finite := hjumpSet ▸ F_nz.finite_toSet
  have htsum : (∑' x : approxJumpSet a b v, cohesiveF c₀ (|approxJump v x.1| / 2)) =
      ∑ y ∈ F, cohesiveF c₀ (|c y| / 2) := by
    let e : {y : ℝ // y ∈ F_nz} ≃ approxJumpSet a b v :=
      ⟨fun y ↦ ⟨y.1, hjumpSet.symm ▸ Finset.mem_coe.mpr y.2⟩,
       fun x ↦ ⟨x.1, Finset.mem_coe.mp (hjumpSet ▸ x.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← e.tsum_eq (fun x : approxJumpSet a b v ↦ cohesiveF c₀ (|approxJump v x.1| / 2))]
    erw [Finset.tsum_subtype' F_nz (fun y ↦ cohesiveF c₀ (|approxJump v y| / 2))]
    have hcongr : ∑ y ∈ F_nz, cohesiveF c₀ (|approxJump v y| / 2) =
        ∑ y ∈ F_nz, cohesiveF c₀ (|c y| / 2) := Finset.sum_congr rfl fun y hy ↦ by
      have hyF := (Finset.mem_filter.mp hy).1
      rw [hjump y (hF y hyF), ite_eq_left_iff.mpr fun h ↦ (h hyF).elim]
    have hzero : ∑ y ∈ F.filter (fun y ↦ ¬c y ≠ 0), cohesiveF c₀ (|c y| / 2) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [Classical.not_not.mp (Finset.mem_filter.mp hy).2]
    rw [hcongr, ← Finset.sum_filter_add_sum_filter_not F (fun y ↦ c y ≠ 0), hzero, add_zero]
  obtain ⟨hφ_bv, hφ_dint, hφ_dsm⟩ := bvDeriv_of_absolutelyContinuousOnInterval hab hφ_ac
  let σ : SignedMeasure (Ioo a b) :=
    ∑ y ∈ F.attach, c y.1 • (Measure.dirac ⟨y.1, hF y.1 y.2⟩).toSignedMeasure
  have hdsm_v : derivSignedMeasure a b v = σ + lebesgueDensityMeasure a b (deriv φ) := by
    refine signedMeasure_ext_of_testFunction_Ioo fun ψ ↦ ?_
    obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
    have hbd_ioo : ∀ x ∈ Ioo a b, |ψ x| ≤ Mψ := fun x _ ↦ hMψ x
    have hRHS : ∫ᵛ z : Ioo a b, ψ z.1 ∂[mul ℝ ℝ; σ + lebesgueDensityMeasure a b (deriv φ)] =
        (∑ y ∈ F, c y * ψ y) +
          ∫ᵛ z : Ioo a b, ψ z.1 ∂[mul ℝ ℝ; lebesgueDensityMeasure a b (deriv φ)] := by
      rw [← signedIntegralIoo_eq_integral_mul
          (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo),
        signedIntegralIoo_measure_add
          (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo)
          (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo),
        signedIntegralIoo_attach_dirac F hF c ψ.continuous.continuousOn hbd_ioo,
        signedIntegralIoo_eq_integral_mul
          (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo)]
    have h₁ := integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure hv_bv ψ
    have hφ_ibp := integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure hφ_bv ψ
    rw [← bvDeriv_def, hφ_dsm] at hφ_ibp
    have hdψ_int : Integrable (deriv (ψ : ℝ → ℝ)) volume :=
      ((ψ.contDiff.of_le (by simp)).continuous_deriv le_rfl).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.deriv
    have hint_step_ioo : IntegrableOn (stepSum F c) (Ioo a b) volume := by
      rw [show stepSum F c = fun x ↦ v x - φ x from funext fun x ↦ by dsimp [v]; ring]
      exact hv_int.sub hφ_bv.integrableOn
    have hstep_int : ∫ x, deriv ψ x * stepSum F c x = -∑ y ∈ F, c y * ψ y := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (ψ.tsupport_subset (tsupport_deriv_subset hm)), zero_mul]]
      have hcongr : ∀ x ∈ Ioo a b, deriv ψ x * stepSum F c x =
          ∑ y ∈ F, (Ici y).indicator (fun t ↦ c y * deriv ψ t) x := fun x _ ↦ by
        rw [stepSum_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs with hyx
        · rw [indicator_of_mem hyx]; ring
        · rw [indicator_of_notMem hyx, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
        integral_finsetSum F fun y _ ↦
          ((hdψ_int.const_mul (c y)).indicator measurableSet_Ici).integrableOn]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy_ioo := hF y hy
      have hinter : Ioo a b ∩ Ici y = Ico y b := by
        ext z; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
        exact ⟨fun ⟨⟨_, hzb⟩, hyz⟩ ↦ ⟨hyz, hzb⟩,
          fun ⟨hyz, hzb⟩ ↦ ⟨⟨hy_ioo.1.trans_le hyz, hzb⟩, hyz⟩⟩
      have hψ1 : ContDiff ℝ 1 (ψ : ℝ → ℝ) := ψ.contDiff.of_le (by simp)
      have hftc := intervalIntegral.integral_deriv_eq_sub' (a := y) (b := b) (ψ : ℝ → ℝ) rfl
        (fun x _ ↦ hψ1.differentiable one_ne_zero x) (hψ1.continuous_deriv le_rfl).continuousOn
      have hψb : ψ b = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ (ψ.tsupport_subset hm).2.ne rfl
      rw [setIntegral_indicator measurableSet_Ici, hinter, integral_const_mul,
        setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hy_ioo.2.le,
        hftc, hψb, zero_sub, mul_neg]
    have hsplit : ∫ x, deriv ψ x * v x =
        (∫ x, deriv ψ x * φ x) + ∫ x, deriv ψ x * stepSum F c x := by
      simp_rw [show ∀ x, deriv ψ x * v x = deriv ψ x * φ x + deriv ψ x * stepSum F c x from
        fun x ↦ by dsimp [v]; ring]
      exact integral_add (integrable_deriv_mul ψ hφ_bv.integrableOn)
        (integrable_deriv_mul ψ hint_step_ioo)
    rw [hRHS]; linarith [h₁, hφ_ibp, hstep_int, hsplit]
  obtain ⟨hσ_atom, hσ_ms⟩ : IsPurelyAtomicSignedMeasure σ ∧
      σ ⟂ᵥ (lebesgueIoo a b).toENNRealVectorMeasure := by
    let emb : {y : ℝ // y ∈ F} ↪ Ioo a b :=
      ⟨fun y ↦ ⟨y.1, hF y.1 y.2⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : Ioo a b ↦ z.1) h)⟩
    rw [show σ = ∑ z ∈ F.attach.map emb, c z.1 • (Measure.dirac z).toSignedMeasure by
      dsimp [σ]; rw [Finset.sum_map]; rfl]
    exact isPurelyAtomic_and_ms_finset_sum_dirac _ (fun z ↦ c z.1)
  have hsing_props := singular_add_lebesgueDensityMeasure_props hσ_ms hφ_dint
  have hsing : bvSingularPart a b v = σ := by rw [bvSingularPart_def, hdsm_v]; exact hsing_props.1
  have hcantor : bvCantorPart a b v = 0 := by
    rw [bvCantorPart_def, SignedMeasure.singularContinuousPart_def, ← bvSingularPart_def, hsing,
      (SignedMeasure.isPurelyAtomicSignedMeasure_iff_diffusePart_eq_zero σ).mp hσ_atom]
  have hac_ae : bvACDeriv a b v =ᵐ[volume.restrict (Ioo a b)] deriv φ := by
    have h := hsing_props.2.1; rwa [← hdsm_v, ← bvDeriv_def] at h
  exact ⟨(memSBV2_iff v).mpr ⟨(memSBV_iff v).mpr ⟨hv_bv, hcantor⟩, hφ_l2.ae_eq hac_ae.symm,
    hJ_fin⟩, hv_int, hac_ae, hcantor, hsing, hjump, htsum⟩

private lemma bvDeriv_sub_of_memBV {a b : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : MemBV volume (iooOpens a b) u₁) (hu₂ : MemBV volume (iooOpens a b) u₂) :
    bvDeriv a b (u₁ - u₂) = bvDeriv a b u₁ - bvDeriv a b u₂ := by
  have hsub : MemBV volume (iooOpens a b) (u₁ - u₂) := hu₁.sub hu₂
  rw [bvDeriv_def, bvDeriv_def, bvDeriv_def]
  refine signedMeasure_ext_of_testFunction_Ioo fun ψ ↦ ?_
  obtain ⟨Mψ, hMψ⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hbd_ioo : ∀ x ∈ Ioo a b, |ψ x| ≤ Mψ := fun x _ ↦ hMψ x
  have hRHS : ∫ᵛ x : Ioo a b, ψ x.1 ∂[mul ℝ ℝ; derivSignedMeasure a b u₁ -
        derivSignedMeasure a b u₂] =
      (∫ᵛ x : Ioo a b, ψ x.1 ∂[mul ℝ ℝ; derivSignedMeasure a b u₁]) -
        ∫ᵛ x : Ioo a b, ψ x.1 ∂[mul ℝ ℝ; derivSignedMeasure a b u₂] := by
    rw [← signedIntegralIoo_eq_integral_mul
        (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo),
      signedIntegralIoo_measure_sub
        (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo)
        (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo),
      signedIntegralIoo_eq_integral_mul
        (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo),
      signedIntegralIoo_eq_integral_mul
        (integrable_of_continuousOn_bounded ψ.continuous.continuousOn hbd_ioo)]
  have h₁ := integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure hu₁ ψ
  have h₂ := integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure hu₂ ψ
  have h₁₂ := integral_deriv_testFunction_eq_neg_integral_derivSignedMeasure hsub ψ
  have hdiff_int : ∫ x, deriv ψ x * (u₁ - u₂) x =
      (∫ x, deriv ψ x * u₁ x) - ∫ x, deriv ψ x * u₂ x := by
    simp_rw [show ∀ x, deriv ψ x * (u₁ - u₂) x = deriv ψ x * u₁ x - deriv ψ x * u₂ x from
      fun _ ↦ by dsimp; ring]
    exact integral_sub (integrable_deriv_mul ψ hu₁.integrableOn)
      (integrable_deriv_mul ψ hu₂.integrableOn)
  rw [hRHS]; linarith

/-- Flat-norm difference estimate between two admissible pairs `(u₁, γ₁)` and `(u₂, γ₂)` with
`γ_i = D^s u_i + g_i ℒ¹` on `(a, b)`. -/
theorem flatNormIoo_admissible_sub_le {a b : ℝ} {u₁ u₂ g₁ g₂ : ℝ → ℝ}
    {γ₁ γ₂ : SignedMeasure (Ioo a b)}
    (hu₁ : MemBV volume (iooOpens a b) u₁) (hg₁ : IntegrableOn g₁ (Ioo a b) volume)
    (hγ₁ : γ₁ = bvSingularPart a b u₁ + lebesgueDensityMeasure a b g₁)
    (hu₂ : MemBV volume (iooOpens a b) u₂) (hg₂ : IntegrableOn g₂ (Ioo a b) volume)
    (hγ₂ : γ₂ = bvSingularPart a b u₂ + lebesgueDensityMeasure a b g₂) :
    flatNormIoo a b (γ₁ - γ₂) ≤
      (∫ x in Ioo a b, |u₁ x - u₂ x|) +
        ∫ x in Ioo a b, |(bvACDeriv a b u₁ x - g₁ x) - (bvACDeriv a b u₂ x - g₂ x)| := by
  have h₁ : γ₁ = bvDeriv a b u₁ - lebesgueDensityMeasure a b (fun x ↦ bvACDeriv a b u₁ x - g₁ x) :=
    by rw [hγ₁, bvDeriv_eq_add_singularPart u₁,
         lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b u₁) hg₁]; abel
  have h₂ : γ₂ = bvDeriv a b u₂ - lebesgueDensityMeasure a b (fun x ↦ bvACDeriv a b u₂ x - g₂ x) :=
    by rw [hγ₂, bvDeriv_eq_add_singularPart u₂,
         lebesgueDensityMeasure_sub (integrableOn_bvACDeriv a b u₂) hg₂]; abel
  let ξ : ℝ → ℝ := fun x ↦ (bvACDeriv a b u₁ x - g₁ x) - (bvACDeriv a b u₂ x - g₂ x)
  have hdiff : γ₁ - γ₂ = bvDeriv a b (u₁ - u₂) - lebesgueDensityMeasure a b ξ := by
    have hleb_sub : lebesgueDensityMeasure a b ξ =
        lebesgueDensityMeasure a b (fun x ↦ bvACDeriv a b u₁ x - g₁ x) -
          lebesgueDensityMeasure a b (fun x ↦ bvACDeriv a b u₂ x - g₂ x) :=
      lebesgueDensityMeasure_sub ((integrableOn_bvACDeriv a b u₁).sub hg₁)
        ((integrableOn_bvACDeriv a b u₂).sub hg₂)
    rw [h₁, h₂, bvDeriv_sub_of_memBV hu₁ hu₂, hleb_sub]; abel
  rw [hdiff]
  refine (flatNormIoo_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [bvDeriv_def, derivSignedMeasure_def]
    exact flatNormIoo_bvDeriv_le_integral_abs (hu₁.sub hu₂)
  · rw [lebesgueDensityMeasure_def, lebesgueIoo_def]
    exact flatNormIoo_withDensityᵥ_le_integral_abs
      (((integrableOn_bvACDeriv a b u₁).sub hg₁).sub
        ((integrableOn_bvACDeriv a b u₂).sub hg₂))

/-! ### 2. Three-part mollification, jump truncation, and `SBV²` recovery approximation -/

/-- Pointwise bound `|uR x| ≤ K` on `(a, b)` (and `0 ≤ K`) for any right-continuous representative
`uR` of `u` satisfying `MemLinftyLe a b K u`. -/
theorem nonneg_and_abs_le_of_memLinftyLe_rc {a b K : ℝ} (hab : a < b) {u uR : ℝ → ℝ}
    (hK : MemLinftyLe a b K u) (huR_rc : ∀ x, ContinuousWithinAt uR (Ici x) x)
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] u) :
    0 ≤ K ∧ ∀ x ∈ Ioo a b, |uR x| ≤ K := by
  have hKR : ∀ᵐ x ∂volume.restrict (Ioo a b), |uR x| ≤ K := by
    filter_upwards [(memLinftyLe_iff u).mp hK, huR_ae] with x hx hxu; rwa [hxu]
  have hne : (ae (volume.restrict (Ioo a b))).NeBot := by
    rw [ae_neBot]; intro hz
    have hv := congrArg (fun μ : Measure ℝ ↦ μ (Ioo a b)) hz
    simp only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply] at hv
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv; linarith
  obtain ⟨x₀, hx₀⟩ := hKR.exists
  refine ⟨(abs_nonneg _).trans hx₀, fun x hx ↦ ?_⟩
  by_contra hgt; push Not at hgt
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (continuous_abs.continuousAt.comp_continuousWithinAt (huR_rc x)) (|uR x| - K) (sub_pos.mpr hgt)
  let r := min (x + δ) b
  have hxr : x < r := lt_min (lt_add_of_pos_right x hδ) hx.2
  have hsub : Ioo x r ⊆ Ioo a b := Ioo_subset_Ioo hx.1.le (min_le_right _ _)
  have hfalse : ∀ᵐ _ ∂volume.restrict (Ioo x r), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hKR,
      ae_restrict_mem measurableSet_Ioo] with z hle hz
    have hb := hball hz.1.le (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]; linarith [hz.2.trans_le (min_le_left _ _)])
    dsimp only [Function.comp_apply] at hb; rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
  rw [eventually_false_iff_eq_bot, ae_eq_bot] at hfalse
  have hm0 := congrArg (fun μ : Measure ℝ ↦ μ (Ioo x r)) hfalse
  simp only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply, Real.volume_Ioo,
    ENNReal.ofReal_eq_zero] at hm0; linarith

private lemma summable_cohesiveF_approxJump {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀) {u : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) :
    Summable (fun x : approxJumpSet a b u ↦ cohesiveF c₀ (|approxJump u x.1| / 2)) :=
  let ⟨_, hsum, _⟩ := countable_approxJumpSet_and_summable_of_memBV hab hu
  Summable.of_nonneg_of_le (fun _ ↦ cohesiveF_nonneg hc₀ (by positivity))
    (fun _ ↦ (cohesiveF_le_mul hc₀ _).trans_eq (by ring)) (hsum.mul_left (c₀ / 2))

private lemma cantor_iccExtend_props {a b : ℝ} (hab : a < b) {u u_c : ℝ → ℝ}
    (huc_cont : ContinuousOn u_c (Icc a b)) (huc_bv : MemBV volume (iooOpens a b) u_c)
    (huc_dsm : derivSignedMeasure a b u_c =
      (derivSignedMeasure a b u).singularContinuousPart (lebesgueIoo a b)) :
    ∃ u_cR : ℝ → ℝ, UniformContinuous u_cR ∧ LocallyIntegrable u_cR volume ∧
      (∀ x ∈ Icc a b, u_cR x = u_c x) ∧
      totalVariationOn volume ⊤ u_cR = ENNReal.ofReal (bvCantorPart a b u).radonNorm := by
  obtain ⟨u_cR, hucR_bv, hucR_le_a, hucR_ge_b, hucR_rlim, hucR_rc, hucR_ae, hucR_var_ioo,
    hucR_var_univ⟩ := exists_rightContinuous_univ_bv_rep_Ioo hab huc_bv
  have hucR_ioo : ∀ x ∈ Ioo a b, u_cR x = u_c x := fun x hx ↦ by
    have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hx.2⟩
    have hnhds : 𝓝[>] x ≤ 𝓝[Icc a b] x := nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hx.2) fun z hz ↦ ⟨(hx.1.trans hz.1).le, hz.2.le⟩)
    refine tendsto_nhds_unique_of_frequently_eq
      ((hucR_rc x).tendsto.mono_left (nhdsWithin_mono x Ioi_subset_Ici_self))
      ((huc_cont x ⟨hx.1.le, hx.2.le⟩).tendsto.mono_left hnhds) ?_
    rw [Filter.Frequently, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    rintro ⟨δ, hδ, hball⟩
    let r := min (x + δ) b
    have hxr : x < r := lt_min (lt_add_of_pos_right x hδ) hx.2
    have hne_ae : (ae (volume.restrict (Ioo x r))).NeBot := by
      rw [ae_neBot]; intro hz
      have hm := congrArg (fun μ : Measure ℝ ↦ μ (Ioo x r)) hz
      simp only [Measure.restrict_apply_self, FunLike.coe_zero, Pi.zero_apply, Real.volume_Ioo,
        ENNReal.ofReal_eq_zero] at hm; linarith
    have hsub : Ioo x r ⊆ Ioo a b := Ioo_subset_Ioo hx.1.le (min_le_right _ _)
    obtain ⟨z, hz_mem, hz_eq⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub hucR_ae).and
      (ae_restrict_mem measurableSet_Ioo)).exists
    have hdist : dist z x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz_eq.1)]
      linarith [hz_eq.2.trans_le (min_le_left _ _)]
    exact hball hdist hz_eq.1 hz_mem
  have hucR_a : u_cR a = u_c a := by
    have : (𝓝[>] a).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hab⟩
    have hnhds : 𝓝[>] a ≤ 𝓝[Icc a b] a :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)
    exact tendsto_nhds_unique
      ((hucR_rc a).tendsto.mono_left (nhdsWithin_mono a Ioi_subset_Ici_self))
      (((huc_cont a (left_mem_Icc.mpr hab.le)).tendsto.mono_left hnhds).congr'
        (by filter_upwards [Ioo_mem_nhdsGT hab] with z hz using (hucR_ioo z hz).symm))
  have hucR_llim_b : u_cR.leftLim b = u_c b := by
    have : (𝓝[<] b).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hab⟩
    have hnhds : 𝓝[<] b ≤ 𝓝[Icc a b] b :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self)
    exact leftLim_eq_of_tendsto <| ((huc_cont b (right_mem_Icc.mpr hab.le)).tendsto.mono_left
      hnhds).congr' (by filter_upwards [Ioo_mem_nhdsLT hab] with z hz using (hucR_ioo z hz).symm)
  have hucR_b : u_cR b = u_c b := by
    have hvar_ioo : hucR_bv.vectorMeasure.variation (Ioo a b) =
        totalVariationOn volume (iooOpens a b) u_c := by
      rw [hucR_bv.variation_vectorMeasure_Ioo_right, funext hucR_rlim, hucR_var_ioo]; rfl
    have hvar_ioc : hucR_bv.vectorMeasure.variation (Ioc a b) ≤
        totalVariationOn volume (iooOpens a b) u_c := by
      rw [hucR_bv.variation_vectorMeasure_Ioc, funext hucR_rlim]
      exact (eVariationOn.mono u_cR (subset_univ _)).trans_eq hucR_var_univ
    have hadd : hucR_bv.vectorMeasure.variation (Ioo a b) +
        hucR_bv.vectorMeasure.variation {b} ≤ hucR_bv.vectorMeasure.variation (Ioo a b) := by
      rw [← measure_union (disjoint_singleton_right.mpr fun (h : b ∈ Ioo a b) ↦ h.2.ne rfl)
        (measurableSet_singleton b), Ioo_union_right hab, hvar_ioo]; exact hvar_ioc
    have hb_zero : hucR_bv.vectorMeasure.variation {b} = 0 := nonpos_iff_eq_zero.mp
      ((ENNReal.add_le_add_iff_left (hvar_ioo ▸ huc_bv.totalVariationOn_lt_top).ne).mp
        (by simpa using hadd))
    rw [hucR_bv.variation_vectorMeasure_singleton, eNorm_eq_zero, sub_eq_zero,
      hucR_rlim b, hucR_llim_b] at hb_zero; exact hb_zero
  have hucR_icc : ∀ x ∈ Icc a b, u_cR x = u_c x := fun x hx ↦ by
    rcases hx.1.eq_or_lt with rfl | hax
    · exact hucR_a
    · rcases hx.2.lt_or_eq with hxb | rfl
      · exact hucR_ioo x ⟨hax, hxb⟩
      · exact hucR_b
  have hucR_ext : u_cR = (fun x : Icc a b ↦ u_c x.1) ∘ projIcc a b hab.le := funext fun x ↦ by
    dsimp only [Function.comp_apply]
    rcases lt_or_ge x a with hxa | hax
    · rw [projIcc_of_le_left hab.le hxa.le, hucR_le_a x hxa.le, hucR_a]
    · rcases le_or_gt x b with hxb | hbx
      · rw [projIcc_of_mem hab.le ⟨hax, hxb⟩, hucR_icc x ⟨hax, hxb⟩]
      · rw [projIcc_of_right_le hab.le hbx.le, hucR_ge_b x hbx.le, hucR_b]
  have hucR_unif : UniformContinuous u_cR := hucR_ext ▸
    (CompactSpace.uniformContinuous_of_continuous
      (huc_cont.comp_continuous continuous_subtype_val fun x ↦ x.2)).comp
        (LipschitzWith.projIcc hab.le).uniformContinuous
  have htv_eq : totalVariationOn volume ⊤ u_cR = totalVariationOn volume (iooOpens a b) u_c := by
    refine le_antisymm ?_ ((totalVariationOn_congr_ae (μ := volume) (Ω := iooOpens a b)
      hucR_ae) ▸ totalVariationOn_mono (subset_univ _))
    rw [hucR_bv.totalVariationOn_eq_variation_vectorMeasure ⊤, Opens.coe_top]
    have hcov : (univ : Set ℝ) ⊆ Iio a ∪ Icc a b ∪ Ioi b := fun z _ ↦ by
      rcases lt_or_ge z a with hza | haz
      · exact Or.inl (Or.inl hza)
      · rcases le_or_gt z b with hzb | hbz
        · exact Or.inl (Or.inr ⟨haz, hzb⟩)
        · exact Or.inr hbz
    have hconst_iio : eVariationOn u_cR (Iio a) = 0 :=
      eVariationOn.constant_on fun x ⟨x₁, hx₁, hx_eq⟩ y ⟨y₁, hy₁, hy_eq⟩ ↦
        hx_eq ▸ hy_eq ▸ (hucR_le_a x₁ hx₁.le).trans (hucR_le_a y₁ hy₁.le).symm
    have hv1 : hucR_bv.vectorMeasure.variation (Iio a) = 0 :=
      le_antisymm (hucR_bv.variation_vectorMeasure_Iio_le.trans_eq hconst_iio) bot_le
    have hconst_ioi : eVariationOn u_cR (Ioi b) = 0 :=
      eVariationOn.constant_on fun x ⟨x₁, hx₁, hx_eq⟩ y ⟨y₁, hy₁, hy_eq⟩ ↦
        hx_eq ▸ hy_eq ▸ (hucR_ge_b x₁ hx₁.le).trans (hucR_ge_b y₁ hy₁.le).symm
    have hv3 : hucR_bv.vectorMeasure.variation (Ioi b) = 0 := by
      rw [hucR_bv.variation_vectorMeasure_Ioi, funext hucR_rlim]; exact hconst_ioi
    have hllim_eq (z : ℝ) : u_cR.leftLim z = u_cR z :=
      have : (𝓝[<] z).NeBot := nhdsLT_neBot_of_exists_lt ⟨z - 1, sub_lt_self z zero_lt_one⟩
      leftLim_eq_of_tendsto (hucR_unif.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hv2 : hucR_bv.vectorMeasure.variation (Icc a b) ≤
        totalVariationOn volume (iooOpens a b) u_c := by
      refine (hucR_bv.variation_vectorMeasure_Icc_le).trans ?_
      rw [hucR_rlim a, hllim_eq a, sub_self, eNorm_zero, add_zero,
        hucR_rlim b, hllim_eq b, sub_self, eNorm_zero, add_zero, hucR_var_ioo]; rfl
    calc hucR_bv.vectorMeasure.variation univ
        ≤ hucR_bv.vectorMeasure.variation (Iio a ∪ Icc a b ∪ Ioi b) := measure_mono hcov
      _ ≤ hucR_bv.vectorMeasure.variation (Iio a ∪ Icc a b) +
            hucR_bv.vectorMeasure.variation (Ioi b) := measure_union_le _ _
      _ ≤ hucR_bv.vectorMeasure.variation (Iio a) + hucR_bv.vectorMeasure.variation (Icc a b) +
            hucR_bv.vectorMeasure.variation (Ioi b) := add_le_add_left (measure_union_le _ _) _
      _ ≤ totalVariationOn volume (iooOpens a b) u_c := by
          rw [hv1, zero_add, hv3, add_zero]; exact hv2
  have htv_radon : totalVariationOn volume (iooOpens a b) u_c =
      ENNReal.ofReal (bvCantorPart a b u).radonNorm := by
    rw [bvCantorPart_def, ← huc_dsm, radonNorm_derivSignedMeasure huc_bv]
    exact (ENNReal.ofReal_toReal huc_bv.totalVariationOn_lt_top.ne).symm
  exact ⟨u_cR, hucR_unif, hucR_unif.continuous.locallyIntegrable, hucR_icc, htv_eq.trans htv_radon⟩

private lemma tendsto_l1_normed_convolution_sub {ρ : ℕ → ContDiffBump (0 : ℝ)}
    (hρ : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0)) {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun n ↦ ∫ t, |((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) t - f t|)
      atTop (𝓝 0) := by
  have ht := TauCeti.tendsto_lintegral_enorm_normed_convolution_sub hρ hf
  have hfin (n : ℕ) : (∫⁻ t, ‖((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) t - f t‖ₑ) =
      ENNReal.ofReal (∫ t, |((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) t - f t|) := by
    have hint := ((ρ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf).sub hf
    simp_rw [Real.eNorm_eq_ofReal_abs]
    exact (ofReal_integral_eq_lintegral_ofReal hint.norm (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
  simp_rw [hfin] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at ht'
  exact ht'.congr fun n ↦ ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)

private lemma exists_unscaled_three_part_approx {a b c₀ : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {u : L1Ioo a b} {g : ℝ → ℝ} (hu : MemBV volume (iooOpens a b) u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    {uR : ℝ → ℝ} (huR_bv : BoundedVariationOn uR univ) (huR_rlim : ∀ x, uR.rightLim x = uR x)
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] u) :
    ∃ (ψSeq : ℕ → ℝ → ℝ) (FSeq : ℕ → Finset ℝ) (gMol gan : ℕ → ℝ → ℝ) (B_unif : ℕ → ℝ),
      (∀ n, ContDiff ℝ 1 (ψSeq n)) ∧
      (∀ n, ∀ y ∈ FSeq n, y ∈ Ioo a b) ∧
      (∀ n, ∀ x ∈ Ioo a b, |ψSeq n x + stepSum (FSeq n) (approxJump u) x - uR x| ≤ B_unif n) ∧
      (∀ n, 0 ≤ B_unif n) ∧ Tendsto B_unif atTop (𝓝 0) ∧
      (∀ n, IntegrableOn (gan n) (Ioo a b) volume) ∧
      (∀ n, IntegrableOn (gMol n) (Ioo a b) volume) ∧
      (∀ n, MemLp (fun x ↦ deriv (ψSeq n) x - gMol n x) 2 (volume.restrict (Ioo a b))) ∧
      (∀ n, ∫ x in Ioo a b, |gMol n x| ≤
        (∫ x in Ioo a b, |gan n x|) + (bvCantorPart a b u).radonNorm) ∧
      Tendsto (fun n ↦ ∫ x in Ioo a b, |gan n x|) atTop (𝓝 (∫ x in Ioo a b, |g x|)) ∧
      Tendsto (fun n ↦ ∫ x in Ioo a b,
        |(deriv (ψSeq n) x - gMol n x) - (bvACDeriv a b u x - g x)|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x in Ioo a b, (deriv (ψSeq n) x - gMol n x) ^ 2) atTop
        (𝓝 (∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2)) ∧
      (∀ n, (∑ y ∈ FSeq n, cohesiveF c₀ (|approxJump u y| / 2)) ≤
        ∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2)) := by
  classical
  obtain ⟨u_a, u_j, u_c, -, hsum_uR, hua_ac, -, -, -, hua_rn, huj_def, -, -,
    huc_cont, huc_bv, huc_dsm⟩ :=
    exists_three_part_decomposition_Ioo hab hu huR_bv (fun x _ ↦ huR_rlim x) huR_ae
  obtain ⟨u_cR, hucR_unif, hucR_loc, hucR_icc, hucR_tv⟩ :=
    cantor_iccExtend_props hab huc_cont huc_bv huc_dsm
  obtain ⟨-, hsum_jump, -⟩ := countable_approxJumpSet_and_summable_of_memBV hab hu
  have hua_deriv_ae : deriv u_a =ᵐ[volume.restrict (Ioo a b)] bvACDeriv a b u :=
    ae_lebesgueIoo_iff.mp <| hua_rn.mono fun x hx ↦ by
      rw [bvACDeriv_apply, bvDeriv_def, measureACDensity_apply, dite_eq_left x.2, hx]
  let ρ : ℕ → ContDiffBump (0 : ℝ) := ContDiffBump.shrinking zero_lt_one
  have hρ_out : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking zero_lt_one
  let w : ℝ → ℝ := (Ioo a b).indicator (bvACDeriv a b u)
  let g₀ : ℝ → ℝ := (Ioo a b).indicator g
  have hw_int : Integrable w volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_bvACDeriv a b u)
  have hg₀_int : Integrable g₀ volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hw_sub_g₀_l2 : MemLp (w - g₀) 2 volume := by
    have heq : w - g₀ = (Ioo a b).indicator (fun x ↦ bvACDeriv a b u x - g x) :=
      funext fun x ↦ by dsimp [w, g₀]; by_cases hx : x ∈ Ioo a b <;> simp [hx]
    rwa [heq, memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
  let wn : ℕ → ℝ → ℝ := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] w
  let gan : ℕ → ℝ → ℝ := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] g₀
  let ucn : ℕ → ℝ → ℝ := fun n ↦ (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] u_cR
  have hwn_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (wn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _
      ((ρ n).contDiff_normed (n := (⊤ : ℕ∞))) hw_int.locallyIntegrable
  have hucn_c1 (n : ℕ) : ContDiff ℝ 1 (ucn n) :=
    ((ρ n).hasCompactSupport_normed.contDiff_convolution_left _
      ((ρ n).contDiff_normed (n := (⊤ : ℕ∞))) hucR_loc).of_le (by simp)
  let uan : ℕ → ℝ → ℝ := fun n x ↦ u_a a + ∫ t in a..x, wn n t
  have huan_hasDeriv (n : ℕ) (x : ℝ) : HasDerivAt (uan n) (wn n x) x := by
    have h := (hasDerivAt_const x (u_a a)).add
      ((hwn_smooth n).continuous.integral_hasStrictDerivAt a x).hasDerivAt
    rw [zero_add] at h; exact h.congr_of_eventuallyEq Filter.EventuallyEq.rfl
  have huan_c1 (n : ℕ) : ContDiff ℝ 1 (uan n) :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (huan_hasDeriv n x).differentiableAt,
      by rw [funext fun x ↦ (huan_hasDeriv n x).deriv]; exact (hwn_smooth n).continuous⟩
  have hwn_int (n : ℕ) : Integrable (wn n) volume :=
    (ρ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hw_int
  have hgan_int (n : ℕ) : Integrable (gan n) volume :=
    (ρ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hg₀_int
  let B_a : ℕ → ℝ := fun n ↦ ∫ t, |wn n t - w t|
  have hBa_nn (n : ℕ) : 0 ≤ B_a n := integral_nonneg fun _ ↦ abs_nonneg _
  have hBa_lim : Tendsto B_a atTop (𝓝 0) := tendsto_l1_normed_convolution_sub hρ_out hw_int
  have huan_unif (n : ℕ) : ∀ x ∈ Ioo a b, |uan n x - u_a x| ≤ B_a n := fun x hx ↦ by
    have hua_eq : u_a x = u_a a + ∫ t in Ioo a x, w t := by
      have h1 := (hua_ac.mono (by
        rw [uIcc_of_le hx.1.le, uIcc_of_le hab.le]; exact Icc_subset_Icc_right hx.2.le
        )).integral_deriv_eq_sub
      rw [intervalIntegral.integral_of_le hx.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
          (Ioo_subset_Ioo_right hx.2.le) hua_deriv_ae)] at h1
      have hind : ∫ t in Ioo a x, bvACDeriv a b u t = ∫ t in Ioo a x, w t :=
        setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
          (indicator_of_mem (s := Ioo a b) ⟨ht.1, ht.2.trans hx.2⟩ (bvACDeriv a b u)).symm
      linarith
    have huan_eq : uan n x = u_a a + ∫ t in Ioo a x, wn n t := by
      dsimp [uan]
      rw [intervalIntegral.integral_of_le hx.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    rw [huan_eq, hua_eq, add_sub_add_left_eq_sub,
      ← integral_sub (hwn_int n).integrableOn hw_int.integrableOn]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_le_integral ((hwn_int n).sub hw_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _))
  let P_jump : ℕ → Set (approxJumpSet a b u) :=
    fun n ↦ {y | 1 / ((n : ℝ) + 1) < |approxJump u y.1|}
  have hP_fin (n : ℕ) : (P_jump n).Finite :=
    (hsum_jump.tendsto_cofinite_zero (Iio_mem_nhds (by positivity))).subset
      fun _ hy ↦ not_lt.mpr hy.le
  let FSeq : ℕ → Finset ℝ := fun n ↦ (hP_fin n).toFinset.image Subtype.val
  have hFSeq_ioo (n : ℕ) : ∀ y ∈ FSeq n, y ∈ Ioo a b := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩; exact z.2.1
  let B_j : ℕ → ℝ :=
    fun n ↦ ∑' y : approxJumpSet a b u, if y ∈ P_jump n then 0 else |approxJump u y.1|
  have hBj_nn (n : ℕ) : 0 ≤ B_j n := tsum_nonneg fun _ ↦ by split_ifs <;> positivity
  have hBj_lim : Tendsto B_j atTop (𝓝 0) := by
    have ht := tendsto_tsum_of_dominated_convergence (f := fun n (y : approxJumpSet a b u) ↦
        if y ∈ P_jump n then (0 : ℝ) else |approxJump u y.1|) hsum_jump
      (fun y ↦ tendsto_const_nhds.congr' (by
        filter_upwards [(tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2
          |approxJump u y.1| (abs_pos.mpr y.2.2)] with n hn
        exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot hn).elim).symm))
      (Filter.Eventually.of_forall fun n y ↦ by
        rw [Real.norm_eq_abs]; by_cases hy : y ∈ P_jump n <;> simp [hy, abs_nonneg])
    rwa [tsum_zero] at ht
  have huj_tsum (x : ℝ) :
      u_j x = ∑' y : approxJumpSet a b u, if y.1 ≤ x then approxJump u y.1 else 0 := by
    rw [huj_def x]
    let Q : Set (approxJumpSet a b u) := {y | y.1 ≤ x}
    let e : {y : ℝ // y ∈ approxJumpSet a b u ∧ y ≤ x} ≃ Q :=
      ⟨fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, fun y ↦ ⟨y.1.1, y.1.2, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show (∑' y : {y : ℝ // y ∈ approxJumpSet a b u ∧ y ≤ x}, approxJump u y.1) =
        ∑' y : Q, approxJump u y.1.1 by simpa [e] using e.tsum_eq (fun y : Q ↦ approxJump u y.1.1),
      tsum_subtype Q (fun y : approxJumpSet a b u ↦ approxJump u y.1)]
    refine tsum_congr fun y ↦ ?_
    change Q.indicator (fun y : approxJumpSet a b u ↦ approxJump u y.1) y =
      if y.1 ≤ x then approxJump u y.1 else 0
    by_cases hy : y ∈ Q
    · rw [indicator_of_mem hy]; exact (ite_eq_left_iff.mpr fun h ↦ (h hy).elim).symm
    · rw [indicator_of_notMem hy]; exact (ite_eq_right_iff.mpr fun h ↦ (hy h).elim).symm
  have huj_unif (n : ℕ) (x : ℝ) : |stepSum (FSeq n) (approxJump u) x - u_j x| ≤ B_j n := by
    have hstep_eq : stepSum (FSeq n) (approxJump u) x =
        ∑' y : approxJumpSet a b u,
          if y ∈ P_jump n then (if y.1 ≤ x then approxJump u y.1 else 0) else 0 := by
      rw [stepSum_apply]; dsimp [FSeq]
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h),
        ← Finset.tsum_subtype' (hP_fin n).toFinset
          (fun y : approxJumpSet a b u ↦ if y.1 ≤ x then approxJump u y.1 else 0),
        tsum_subtype ((hP_fin n).toFinset : Set (approxJumpSet a b u))
          (fun y : approxJumpSet a b u ↦ if y.1 ≤ x then approxJump u y.1 else 0)]
      refine tsum_congr fun y ↦ ?_
      by_cases hy : y ∈ P_jump n
      · rw [indicator_of_mem (Finset.mem_coe.mpr ((hP_fin n).mem_toFinset.mpr hy)),
          ite_eq_left_iff.mpr fun h ↦ (h hy).elim]
      · rw [indicator_of_notMem (fun hm ↦ hy ((hP_fin n).mem_toFinset.mp (Finset.mem_coe.mp hm))),
          ite_eq_right_iff.mpr fun h ↦ (hy h).elim]
    have hsum₁ : Summable (fun y : approxJumpSet a b u ↦
        if y ∈ P_jump n then (if y.1 ≤ x then approxJump u y.1 else 0) else 0) :=
      hsum_jump.of_norm_bounded fun _ ↦ by split_ifs <;> simp [abs_nonneg]
    have hsum₂ : Summable (fun y : approxJumpSet a b u ↦
        if y.1 ≤ x then approxJump u y.1 else 0) :=
      hsum_jump.of_norm_bounded fun _ ↦ by split_ifs <;> simp [abs_nonneg]
    have hsum_B : Summable (fun y : approxJumpSet a b u ↦
        if y ∈ P_jump n then (0 : ℝ) else |approxJump u y.1|) :=
      hsum_jump.of_norm_bounded fun _ ↦ by split_ifs <;> simp [abs_nonneg]
    rw [hstep_eq, huj_tsum x, ← hsum₁.tsum_sub hsum₂]
    exact (norm_tsum_le_tsum_norm (hsum₁.sub hsum₂).norm).trans <|
      (hsum₁.sub hsum₂).norm.tsum_le_tsum (fun y ↦ by
        rw [Real.norm_eq_abs]; by_cases hy : y ∈ P_jump n
        · simp [hy]
        · by_cases hyx : y.1 ≤ x <;> simp [hy, hyx, abs_nonneg]) hsum_B
  let B_c : ℕ → ℝ := fun n ↦ sSup (range fun z : Icc a b ↦ |ucn n z.1 - u_cR z.1|)
  have hBc_bdd (n : ℕ) : BddAbove (range fun z : Icc a b ↦ |ucn n z.1 - u_cR z.1|) :=
    (isCompact_range <| continuous_abs.comp <|
      ((hucn_c1 n).continuous.comp continuous_subtype_val).sub
        (hucR_unif.continuous.comp continuous_subtype_val)).bddAbove
  have hBc_nn (n : ℕ) : 0 ≤ B_c n :=
    (abs_nonneg _).trans (le_csSup (hBc_bdd n) ⟨⟨a, left_mem_Icc.mpr hab.le⟩, rfl⟩)
  have hucn_unif (n : ℕ) : ∀ x ∈ Ioo a b, |ucn n x - u_c x| ≤ B_c n := fun x hx ↦ by
    rw [← hucR_icc x (Ioo_subset_Icc_self hx)]
    exact le_csSup (hBc_bdd n) ⟨⟨x, Ioo_subset_Icc_self hx⟩, rfl⟩
  have hBc_lim : Tendsto B_c atTop (𝓝 0) := by
    have hunif := Metric.tendstoUniformly_iff.mp
      (ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hρ_out hucR_unif)
    rw [Metric.tendsto_atTop]; intro δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif (δ / 2) (half_pos hδ))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hBc_nn n)]
    refine lt_of_le_of_lt
      (csSup_le ⟨|ucn n a - u_cR a|, ⟨⟨a, left_mem_Icc.mpr hab.le⟩, rfl⟩⟩ ?_) (half_lt_self hδ)
    rintro _ ⟨z, rfl⟩; have hd := (hN n hn z.1).le; rwa [Real.dist_eq, abs_sub_comm] at hd
  have hucn_tv (n : ℕ) : ∫ x in Ioo a b, |deriv (ucn n) x| ≤ (bvCantorPart a b u).radonNorm := by
    have htv_le : totalVariationOn volume (iooOpens a b) (ucn n) ≤
        totalVariationOn volume ⊤ u_cR :=
      (ρ n).totalVariationOn_normed_convolution_le (hucR_loc.locallyIntegrableOn _)
        fun _ _ _ _ ↦ trivial
    have hloc : LocallyLipschitzOn (iooOpens a b) (ucn n) :=
      (hucn_c1 n).locallyLipschitz.locallyLipschitzOn
    rw [hloc.totalVariationOn_eq_setLIntegral_enorm_fderiv, coe_iooOpens, hucR_tv] at htv_le
    have hd_int : IntegrableOn (fun x ↦ |deriv (ucn n) x|) (Ioo a b) volume :=
      (((hucn_c1 n).continuous_deriv le_rfl).abs.continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hlint : (∫⁻ x in Ioo a b, ‖fderiv ℝ (ucn n) x‖ₑ) =
        ENNReal.ofReal (∫ x in Ioo a b, |deriv (ucn n) x|) := by
      simp_rw [show ∀ x, ‖fderiv ℝ (ucn n) x‖ₑ = ENNReal.ofReal |deriv (ucn n) x| from fun _ ↦ by
        rw [← ofReal_norm, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]]
      exact (ofReal_integral_eq_lintegral_ofReal hd_int (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
    rw [hlint] at htv_le
    exact (ENNReal.ofReal_le_ofReal_iff (SignedMeasure.radonNorm_nonneg _)).mp htv_le
  have hgan_l1_sub : Tendsto (fun n ↦ ∫ x in Ioo a b, |gan n x - g x|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (tendsto_l1_normed_convolution_sub hρ_out hg₀_int)
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      show |gan n x - g x| = |gan n x - g₀ x| by dsimp [g₀]; rw [indicator_of_mem hx]]
    exact setIntegral_le_integral ((hgan_int n).sub hg₀_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hgan_norm_lim :
      Tendsto (fun n ↦ ∫ x in Ioo a b, |gan n x|) atTop (𝓝 (∫ x in Ioo a b, |g x|)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgan_l1_sub
    rw [Real.norm_eq_abs, ← integral_sub (hgan_int n).integrableOn.abs hg.abs]
    exact abs_integral_le_integral_abs.trans <| integral_mono_ae
      ((hgan_int n).integrableOn.abs.sub hg.abs).abs ((hgan_int n).integrableOn.sub hg).abs
      (ae_of_all _ fun x ↦ abs_abs_sub_abs_le_abs_sub (gan n x) (g x))
  have hconv_sub (n : ℕ) (x : ℝ) :
      wn n x - gan n x = ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] (w - g₀)) x := by
    have hc1 := ((ρ n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
      ((ρ n).continuous_normed (μ := volume)) hw_int.locallyIntegrable (L := lsmul ℝ ℝ) x
    have hc2 := ((ρ n).hasCompactSupport_normed (μ := volume)).convolutionExists_left
      ((ρ n).continuous_normed (μ := volume)) hg₀_int.locallyIntegrable (L := lsmul ℝ ℝ) x
    dsimp [wn, gan]; rw [convolution_def, convolution_def, convolution_def,
      ← integral_sub hc1.integrable hc2.integrable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp [Pi.sub_apply, sub_eq_add_neg, mul_add])
  have hdiff_l1_lim :
      Tendsto (fun n ↦ ∫ x in Ioo a b, |(wn n x - gan n x) - (bvACDeriv a b u x - g x)|)
        atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (tendsto_l1_normed_convolution_sub hρ_out (hw_int.sub hg₀_int))
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ show |(wn n x - gan n x) -
        (bvACDeriv a b u x - g x)| = |((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] (w - g₀)) x -
        (w - g₀) x| by rw [hconv_sub n x]; dsimp [w, g₀]; simp [hx]]
    exact setIntegral_le_integral (((ρ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ)
      (hw_int.sub hg₀_int)).sub (hw_int.sub hg₀_int)).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hdiff_l2 (n : ℕ) : MemLp (fun x ↦ wn n x - gan n x) 2 (volume.restrict (Ioo a b)) := by
    have hm_univ : MemLp ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] (w - g₀)) 2 volume :=
      (TauCeti.eLpNorm_normed_convolution_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        (ρ n) hw_sub_g₀_l2).trans_lt hw_sub_g₀_l2.eLpNorm_lt_top
    exact (hm_univ.restrict (Ioo a b)).ae_eq
      (Filter.Eventually.of_forall fun x ↦ (hconv_sub n x).symm)
  have hdiff_sq_lim :
      Tendsto (fun n ↦ ∫ x in Ioo a b, (wn n x - gan n x) ^ 2) atTop
        (𝓝 (∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2)) := by
    have ht_snorm : Tendsto
        (fun n ↦ eLpNorm (fun x ↦ (wn n x - gan n x) - (bvACDeriv a b u x - g x))
          2 (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (TauCeti.tendsto_eLpNorm_normed_convolution_sub (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
          hρ_out hw_sub_g₀_l2)
        (Filter.Eventually.of_forall fun _ ↦ bot_le) (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
        show (wn n x - gan n x) - (bvACDeriv a b u x - g x) =
          (((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] (w - g₀)) - (w - g₀)) x by
          rw [hconv_sub n x]; dsimp [w, g₀]; simp [hx])]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    have ht_lp : Tendsto (fun n ↦ (hdiff_l2 n).toLp (fun x ↦ wn n x - gan n x)) atTop
        (𝓝 (hl2.toLp (fun x ↦ bvACDeriv a b u x - g x))) := by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
      refine ht_snorm.congr fun n ↦ eLpNorm_congr_ae ?_
      filter_upwards [(hdiff_l2 n).coeFn_toLp, hl2.coeFn_toLp] with x h1 h2
      dsimp only [Pi.sub_apply]; rw [h1, h2]
    have ht_norm_sq := (((continuous_pow 2).comp continuous_norm).tendsto _).comp ht_lp
    have hsq_n (n : ℕ) : ‖(hdiff_l2 n).toLp (fun x ↦ wn n x - gan n x)‖ ^ 2 =
        ∫ x in Ioo a b, (wn n x - gan n x) ^ 2 := by
      rw [(hdiff_l2 n).norm_toLp_sq]; simp_rw [Real.norm_eq_abs, sq_abs]
    have hsq_0 : ‖hl2.toLp (fun x ↦ bvACDeriv a b u x - g x)‖ ^ 2 =
        ∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2 := by
      rw [hl2.norm_toLp_sq]; simp_rw [Real.norm_eq_abs, sq_abs]
    dsimp only [Function.comp_def] at ht_norm_sq; simp_rw [hsq_n] at ht_norm_sq
    rwa [hsq_0] at ht_norm_sq
  let ψSeq : ℕ → ℝ → ℝ := fun n x ↦ uan n x + ucn n x
  let gMol : ℕ → ℝ → ℝ := fun n x ↦ gan n x + deriv (ucn n) x
  have hψ_deriv (n : ℕ) (x : ℝ) : deriv (ψSeq n) x = wn n x + deriv (ucn n) x :=
    ((huan_hasDeriv n x).add (((hucn_c1 n).differentiable one_ne_zero x).hasDerivAt)).deriv
  have hgMol_diff (n : ℕ) (x : ℝ) : deriv (ψSeq n) x - gMol n x = wn n x - gan n x := by
    rw [hψ_deriv n x]; dsimp [gMol]; ring
  have hgMol_int (n : ℕ) : IntegrableOn (gMol n) (Ioo a b) volume :=
    (hgan_int n).integrableOn.add ((((hucn_c1 n).continuous_deriv le_rfl).continuousOn
      |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
  have hgMol_norm (n : ℕ) : ∫ x in Ioo a b, |gMol n x| ≤
      (∫ x in Ioo a b, |gan n x|) + (bvCantorPart a b u).radonNorm := by
    have hd_int : IntegrableOn (deriv (ucn n)) (Ioo a b) volume :=
      (((hucn_c1 n).continuous_deriv le_rfl).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hpt : ∫ x in Ioo a b, |gMol n x| ≤
        (∫ x in Ioo a b, |gan n x|) + ∫ x in Ioo a b, |deriv (ucn n) x| := by
      rw [← integral_add (hgan_int n).integrableOn.abs hd_int.abs]
      exact integral_mono_ae (hgMol_int n).abs ((hgan_int n).integrableOn.abs.add hd_int.abs)
        (ae_of_all _ fun x ↦ abs_add_le _ _)
    exact hpt.trans (add_le_add_right (hucn_tv n) _)
  have hjump_le (n : ℕ) : (∑ y ∈ FSeq n, cohesiveF c₀ (|approxJump u y| / 2)) ≤
      ∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2) := by
    rw [show (∑ y ∈ FSeq n, cohesiveF c₀ (|approxJump u y| / 2)) =
        ∑ z ∈ (hP_fin n).toFinset, cohesiveF c₀ (|approxJump u z.1| / 2) from
      Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
    exact (summable_cohesiveF_approxJump hab hc₀ hu).sum_le_tsum (hP_fin n).toFinset
      fun _ _ ↦ cohesiveF_nonneg hc₀ (by positivity)
  refine ⟨ψSeq, FSeq, gMol, gan, fun n ↦ B_a n + B_j n + B_c n,
    fun n ↦ (huan_c1 n).add (hucn_c1 n), hFSeq_ioo, fun n x hx ↦ ?_,
    fun n ↦ add_nonneg (add_nonneg (hBa_nn n) (hBj_nn n)) (hBc_nn n),
    by simpa using (hBa_lim.add hBj_lim).add hBc_lim, fun n ↦ (hgan_int n).integrableOn,
    hgMol_int, fun n ↦ by simp_rw [hgMol_diff]; exact hdiff_l2 n, hgMol_norm, hgan_norm_lim,
    by simp_rw [hgMol_diff]; exact hdiff_l1_lim,
    by simp_rw [hgMol_diff]; exact hdiff_sq_lim, hjump_le⟩
  rw [hsum_uR x hx, show (ψSeq n x + stepSum (FSeq n) (approxJump u) x) -
      (u_a x + u_j x + u_c x) = (uan n x - u_a x) +
        (stepSum (FSeq n) (approxJump u) x - u_j x) + (ucn n x - u_c x) by dsimp [ψSeq]; ring]
  exact (abs_add_le _ _).trans <| add_le_add
    ((abs_add_le _ _).trans (add_le_add (huan_unif n x hx) (huj_unif n x))) (hucn_unif n x hx)

/-- Uniform-on-`(a, b)` AC-plus-step `SBV²` recovery approximation of a right-continuous `BV`
representative `uR` of an admissible pair `(u, γ) ∈ BV(a, b) × 𝓜(a, b)`. -/
theorem exists_sbv2_recovery_approx_uniform {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b)))
    {uR : ℝ → ℝ} (huR_bv : BoundedVariationOn uR univ) (huR_rlim : ∀ x, uR.rightLim x = uR x)
    (huR_rc : ∀ x, ContinuousWithinAt uR (Ici x) x)
    (huR_ae : uR =ᵐ[volume.restrict (Ioo a b)] u) :
    let E_lim : ℝ :=
      (∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2) + c₀ * (∫ x in Ioo a b, |g x|) +
        2 * (∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2)) +
        c₀ * (bvCantorPart a b u).radonNorm
    ∃ (φSeq : ℕ → ℝ → ℝ) (FSeq : ℕ → Finset ℝ) (cSeq gHat : ℕ → ℝ → ℝ) (err B_en : ℕ → ℝ),
      (∀ n, ContDiff ℝ 1 (φSeq n)) ∧
      (∀ n, MemLp (deriv (φSeq n)) 2 (volume.restrict (Ioo a b))) ∧
      (∀ n, ∀ y ∈ FSeq n, y ∈ Ioo a b) ∧
      (∀ n, ∀ x ∈ Ioo a b, |φSeq n x + stepSum (FSeq n) (cSeq n) x| ≤ K) ∧
      (∀ n, ∀ x ∈ Ioo a b, |φSeq n x + stepSum (FSeq n) (cSeq n) x - uR x| ≤ err n) ∧
      Tendsto err atTop (𝓝 0) ∧ (∀ n, IntegrableOn (gHat n) (Ioo a b) volume) ∧
      (∀ n, MemLp (fun x ↦ deriv (φSeq n) x - gHat n x) 2 (volume.restrict (Ioo a b))) ∧
      Tendsto (fun n ↦ ∫ x in Ioo a b,
        |(deriv (φSeq n) x - gHat n x) - (bvACDeriv a b u x - g x)|) atTop (𝓝 0) ∧
      Tendsto B_en atTop (𝓝 E_lim) ∧
      (∀ n, (∫ x in Ioo a b, (deriv (φSeq n) x - gHat n x) ^ 2) +
          c₀ * (∫ x in Ioo a b, |gHat n x|) +
          2 * (∑ y ∈ FSeq n, cohesiveF c₀ (|cSeq n y| / 2)) ≤ B_en n) ∧
      (∃ (uHat : ℕ → L1Ioo a b) (γHat : ℕ → SignedMeasure (Ioo a b)),
        (∀ n, (uHat n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          fun x ↦ φSeq n x + stepSum (FSeq n) (cSeq n) x) ∧
        (∀ n, MemSBV2 a b (uHat n) ∧ MemLinftyLe a b K (uHat n) ∧
          γHat n = bvSingularPart a b (uHat n) + lebesgueDensityMeasure a b (gHat n) ∧
          MemLp (fun x ↦ bvACDeriv a b (uHat n) x - gHat n x) 2 (volume.restrict (Ioo a b))) ∧
        TendstoL1Flat a b uHat γHat u γ ∧
        limsup (fun n ↦ limitEnergy a b c₀ K (uHat n) (γHat n)) atTop ≤
          limitEnergy a b c₀ K u γ) := by
  classical
  intro E_lim
  have hE_lim_eq : limitEnergy a b c₀ K u γ = (E_lim : EReal) := by
    rw [hγ]; exact limitEnergy_eq_of_admissible hc₀ hu hK hg hl2
  obtain ⟨hK_nn, huR_bd⟩ := nonneg_and_abs_le_of_memLinftyLe_rc hab hK huR_rc huR_ae
  rcases hK_nn.eq_or_lt with hK_zero | hK_pos
  · subst hK_zero
    have huR_zero : ∀ x ∈ Ioo a b, uR x = 0 := fun x hx ↦ abs_nonpos_iff.mp (huR_bd x hx)
    have hu_ae_zero : (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] (0 : ℝ → ℝ) :=
      huR_ae.symm.trans (ae_restrict_of_forall_mem measurableSet_Ioo huR_zero)
    have h0_l2 : MemLp (deriv (fun _ : ℝ ↦ (0 : ℝ))) 2 (volume.restrict (Ioo a b)) := by
      simp [deriv_const']
    obtain ⟨h0_sbv2, -, h0_ac, h0_cantor, -, -, -⟩ := ac_add_stepSum_sbv2_props (c₀ := c₀) hab
      ((LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval) h0_l2
      ∅ (fun _ h ↦ (Finset.notMem_empty _ h).elim) (fun _ ↦ 0)
    rw [show (fun x : ℝ ↦ (0 : ℝ) + stepSum ∅ (fun _ ↦ 0) x) = (0 : ℝ → ℝ) from
      funext fun _ ↦ by simp] at h0_sbv2 h0_ac h0_cantor
    have hu_ac_zero : bvACDeriv a b u =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (0 : ℝ) :=
      (bvACDeriv_congr_ae hu_ae_zero) ▸ h0_ac.trans
        (Filter.Eventually.of_forall fun _ ↦ deriv_const _ (0 : ℝ))
    have hu_cantor_zero : bvCantorPart a b u = 0 :=
      (bvCantorPart_congr_ae hu_ae_zero).trans h0_cantor
    have hsq_eq : (∫ x in Ioo a b, (deriv (fun _ : ℝ ↦ (0 : ℝ)) x - g x) ^ 2) =
        ∫ x in Ioo a b, (bvACDeriv a b u x - g x) ^ 2 :=
      integral_congr_ae (hu_ac_zero.mono fun x hx ↦ by dsimp only; rw [hx, deriv_const])
    have hz : (∫ x in Ioo a b,
        |(deriv (fun _ : ℝ ↦ (0 : ℝ)) x - g x) - (bvACDeriv a b u x - g x)|) = 0 := by
      have hae : (fun x ↦ |(deriv (fun _ : ℝ ↦ (0 : ℝ)) x - g x) - (bvACDeriv a b u x - g x)|)
          =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ (0 : ℝ) :=
        hu_ac_zero.mono fun x hx ↦ by dsimp only; rw [hx, deriv_const, sub_self, abs_zero]
      rw [integral_congr_ae hae, integral_zero]
    refine ⟨fun _ _ ↦ 0, fun _ ↦ ∅, fun _ _ ↦ 0, fun _ ↦ g, fun _ ↦ 0, fun _ ↦ E_lim,
      fun _ ↦ contDiff_const, fun _ ↦ h0_l2, fun _ _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ _ _ ↦ by simp, fun _ x hx ↦ by simp [huR_zero x hx], tendsto_const_nhds,
      fun _ ↦ hg,
      fun _ ↦ hl2.ae_eq (hu_ac_zero.mono fun x hx ↦ by dsimp only; rw [hx, deriv_const]),
      by simp_rw [hz]; exact tendsto_const_nhds, tendsto_const_nhds, fun _ ↦ ?_, fun _ ↦ u,
      fun _ ↦ γ, fun _ ↦ hu_ae_zero.trans (Filter.Eventually.of_forall fun _ ↦ by simp),
      fun _ ↦ ⟨h0_sbv2.congr_ae hu_ae_zero.symm, hK, hγ, hl2⟩,
      ⟨tendsto_const_nhds, tendsto_const_nhds⟩, by rw [limsup_const]⟩
    dsimp [E_lim]
    rw [hsq_eq, hu_cantor_zero, SignedMeasure.radonNorm_zero]
    simp only [mul_zero, add_zero]
    have hsum_nn : 0 ≤ ∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2) :=
      tsum_nonneg fun x ↦ cohesiveF_nonneg hc₀ (div_nonneg (abs_nonneg _) zero_le_two)
    linarith [mul_nonneg zero_le_two hsum_nn]
  · obtain ⟨ψSeq, FSeq, gMol, gan, B_unif, hψ_c1, hFSeq_ioo, hunif, hBunif_nn, hBunif_lim,
      _, hgMol_int, hdiff_l2, hgMol_norm, hgan_lim, hdiff_l1, hdiff_sq, hjump_le⟩ :=
      exists_unscaled_three_part_approx hab hc₀ hu hg hl2 huR_bv huR_rlim huR_ae
    let η : ℕ → ℝ := fun n ↦ B_unif n + 1 / ((n : ℝ) + 1)
    have hη_pos (n : ℕ) : 0 < η n := add_pos_of_nonneg_of_pos (hBunif_nn n) (by positivity)
    have hη_lim : Tendsto η atTop (𝓝 0) := by
      have h := hBunif_lim.add tendsto_one_div_add_atTop_nhds_zero_nat; rwa [add_zero] at h
    let lam : ℕ → ℝ := fun n ↦ K / (K + η n)
    have hlam_pos (n : ℕ) : 0 < lam n := div_pos hK_pos (add_pos hK_pos (hη_pos n))
    have hlam_le_one (n : ℕ) : lam n ≤ 1 :=
      (div_le_one (add_pos hK_pos (hη_pos n))).mpr (le_add_of_nonneg_right (hη_pos n).le)
    have hlam_lim : Tendsto lam atTop (𝓝 1) := by
      have hden : Tendsto (fun n ↦ K + η n) atTop (𝓝 (K + 0)) := tendsto_const_nhds.add hη_lim
      rw [add_zero] at hden
      have h := (tendsto_const_nhds (x := K)).div hden hK_pos.ne'; rwa [div_self hK_pos.ne'] at h
    let φSeq : ℕ → ℝ → ℝ := fun n x ↦ lam n * ψSeq n x
    let cSeq : ℕ → ℝ → ℝ := fun n y ↦ lam n * approxJump u y
    let gHat : ℕ → ℝ → ℝ := fun n x ↦ lam n * gMol n x
    have hφSeq_c1 (n : ℕ) : ContDiff ℝ 1 (φSeq n) := contDiff_const.mul (hψ_c1 n)
    have hφSeq_deriv (n : ℕ) (x : ℝ) : deriv (φSeq n) x = lam n * deriv (ψSeq n) x :=
      (((hψ_c1 n).differentiable one_ne_zero x).hasDerivAt.const_mul (lam n)).deriv
    have hv_scale (n : ℕ) (x : ℝ) :
        φSeq n x + stepSum (FSeq n) (cSeq n) x =
          lam n * (ψSeq n x + stepSum (FSeq n) (approxJump u) x) := by
      simp only [φSeq, cSeq, stepSum_apply, mul_add, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    have hv_bd_K (n : ℕ) : ∀ x ∈ Ioo a b, |φSeq n x + stepSum (FSeq n) (cSeq n) x| ≤ K :=
      fun x hx ↦ by
        rw [hv_scale n x, abs_mul, abs_of_pos (hlam_pos n)]
        have htri := abs_add_le
          ((ψSeq n x + stepSum (FSeq n) (approxJump u) x) - uR x) (uR x)
        rw [sub_add_cancel] at htri
        have hraw : |ψSeq n x + stepSum (FSeq n) (approxJump u) x| ≤ K + η n := by
          have h12 := add_le_add (hunif n x hx) (huR_bd x hx)
          linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
        calc lam n * |ψSeq n x + stepSum (FSeq n) (approxJump u) x|
            ≤ (K / (K + η n)) * (K + η n) := mul_le_mul_of_nonneg_left hraw (hlam_pos n).le
          _ = K := div_mul_cancel₀ K (add_pos hK_pos (hη_pos n)).ne'
    let err : ℕ → ℝ := fun n ↦ B_unif n + (1 - lam n) * K
    have herr_nn (n : ℕ) : 0 ≤ err n :=
      add_nonneg (hBunif_nn n) (mul_nonneg (sub_nonneg.mpr (hlam_le_one n)) hK_pos.le)
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (1 - lam n) * K) atTop (𝓝 ((1 - 1) * K)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hlam_lim).mul (tendsto_const_nhds (x := K))
      rw [sub_self, zero_mul] at h1; simpa using hBunif_lim.add h1
    have hv_unif_err (n : ℕ) : ∀ x ∈ Ioo a b,
        |φSeq n x + stepSum (FSeq n) (cSeq n) x - uR x| ≤ err n := fun x hx ↦ by
      rw [hv_scale n x, show lam n * (ψSeq n x + stepSum (FSeq n) (approxJump u) x) - uR x =
          lam n * ((ψSeq n x + stepSum (FSeq n) (approxJump u) x) - uR x) -
            (1 - lam n) * uR x by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (hlam_pos n), abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (hlam_le_one n))]
      have h1 := mul_le_mul (hlam_le_one n) (hunif n x hx) (abs_nonneg _) zero_le_one
      have h2 := mul_le_mul_of_nonneg_left (huR_bd x hx) (sub_nonneg.mpr (hlam_le_one n))
      dsimp [err]; linarith
    have hgHat_int (n : ℕ) : IntegrableOn (gHat n) (Ioo a b) volume :=
      (hgMol_int n).const_mul (lam n)
    have hφ_sub_gHat (n : ℕ) (x : ℝ) :
        deriv (φSeq n) x - gHat n x = lam n * (deriv (ψSeq n) x - gMol n x) := by
      rw [hφSeq_deriv n x]; dsimp [gHat]; ring
    have hφ_sub_gHat_l2 (n : ℕ) :
        MemLp (fun x ↦ deriv (φSeq n) x - gHat n x) 2 (volume.restrict (Ioo a b)) := by
      rw [funext (hφ_sub_gHat n)]; exact (hdiff_l2 n).const_mul (lam n)
    have hφSeq_ac (n : ℕ) : AbsolutelyContinuousOnInterval (φSeq n) a b := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hφSeq_c1 n).continuous_deriv le_rfl).continuousOn
      let Mnn : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
      have hlip : LipschitzOnWith Mnn (φSeq n) (Icc a b) :=
        Convex.lipschitzOnWith_of_nnNorm_deriv_le
          (fun x _ ↦ (hφSeq_c1 n).differentiable one_ne_zero x)
          (fun x hx ↦ show ‖deriv (φSeq n) x‖ ≤ (Mnn : ℝ) from (hM x hx).trans (le_max_left M 0))
          (convex_Icc a b)
      exact (by simpa [uIcc_of_le hab.le] using hlip :
        LipschitzOnWith Mnn (φSeq n) (uIcc a b)).absolutelyContinuousOnInterval
    have hφSeq_deriv_l2 (n : ℕ) : MemLp (deriv (φSeq n)) 2 (volume.restrict (Ioo a b)) := by
      have hcont := (hφSeq_c1 n).continuous_deriv le_rfl
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
      have htop : MemLp (deriv (φSeq n)) ⊤ (volume.restrict (Ioo a b)) := memLp_top_of_bound
        hcont.aestronglyMeasurable.restrict M
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ hM x (Ioo_subset_Icc_self hx))
      have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
      exact htop.mono_exponent le_top
    have hsbv_props (n : ℕ) := ac_add_stepSum_sbv2_props (c₀ := c₀) hab (hφSeq_ac n)
      (hφSeq_deriv_l2 n) (FSeq n) (hFSeq_ioo n) (cSeq n)
    let uHat : ℕ → L1Ioo a b := fun n ↦ (memLp_one_iff_integrable.mpr (hsbv_props n).2.1).toLp
      (fun x ↦ φSeq n x + stepSum (FSeq n) (cSeq n) x)
    let γHat : ℕ → SignedMeasure (Ioo a b) := fun n ↦
      bvSingularPart a b (uHat n) + lebesgueDensityMeasure a b (gHat n)
    have huHat_ae (n : ℕ) : (uHat n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun x ↦ φSeq n x + stepSum (FSeq n) (cSeq n) x :=
      (memLp_one_iff_integrable.mpr (hsbv_props n).2.1).coeFn_toLp
    have huHat_sbv2 (n : ℕ) : MemSBV2 a b (uHat n) := (hsbv_props n).1.congr_ae (huHat_ae n).symm
    have huHat_K (n : ℕ) : MemLinftyLe a b K (uHat n) :=
      MemLinftyLe.congr_ae (huHat_ae n).symm
        (ae_restrict_of_forall_mem measurableSet_Ioo (hv_bd_K n))
    have huHat_ac_ae (n : ℕ) :
        bvACDeriv a b (uHat n) =ᵐ[volume.restrict (Ioo a b)] deriv (φSeq n) :=
      (bvACDeriv_congr_ae (huHat_ae n)) ▸ (hsbv_props n).2.2.1
    have huHat_l2 (n : ℕ) :
        MemLp (fun x ↦ bvACDeriv a b (uHat n) x - gHat n x) 2 (volume.restrict (Ioo a b)) :=
      (hφ_sub_gHat_l2 n).ae_eq ((huHat_ac_ae n).mono fun x hx ↦ by dsimp only; rw [hx])
    let B_en : ℕ → ℝ := fun n ↦
      (∫ x in Ioo a b, (deriv (ψSeq n) x - gMol n x) ^ 2) + c₀ * (∫ x in Ioo a b, |gan n x|) +
        2 * (∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2)) +
        c₀ * (bvCantorPart a b u).radonNorm
    have hBen_lim : Tendsto B_en atTop (𝓝 E_lim) :=
      ((hdiff_sq.add (hgan_lim.const_mul c₀)).add tendsto_const_nhds).add tendsto_const_nhds
    have hcSeq_jump_le (n : ℕ) : (∑ y ∈ FSeq n, cohesiveF c₀ (|cSeq n y| / 2)) ≤
        ∑' x : approxJumpSet a b u, cohesiveF c₀ (|approxJump u x.1| / 2) :=
      (Finset.sum_le_sum fun y _ ↦ monotone_cohesiveF hc₀ <| by
        dsimp [cSeq]; rw [abs_mul, abs_of_pos (hlam_pos n)]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_left (abs_nonneg _) (hlam_le_one n)) zero_le_two).trans (hjump_le n)
    have hBen_bound (n : ℕ) : (∫ x in Ioo a b, (deriv (φSeq n) x - gHat n x) ^ 2) +
        c₀ * (∫ x in Ioo a b, |gHat n x|) +
        2 * (∑ y ∈ FSeq n, cohesiveF c₀ (|cSeq n y| / 2)) ≤ B_en n := by
      have hsq_le : (∫ x in Ioo a b, (deriv (φSeq n) x - gHat n x) ^ 2) ≤
          ∫ x in Ioo a b, (deriv (ψSeq n) x - gMol n x) ^ 2 := by
        refine integral_mono_ae ((hφ_sub_gHat_l2 n).integrable_sq) ((hdiff_l2 n).integrable_sq)
          (ae_of_all _ fun x ↦ ?_)
        dsimp only; rw [hφ_sub_gHat n x, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hlam_pos n, hlam_le_one n])
      have hgHat_le : ∫ x in Ioo a b, |gHat n x| ≤
          (∫ x in Ioo a b, |gan n x|) + (bvCantorPart a b u).radonNorm :=
        (integral_mono_ae (hgHat_int n).abs (hgMol_int n).abs (ae_of_all _ fun x ↦ by
          dsimp [gHat]; rw [abs_mul, abs_of_pos (hlam_pos n)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hlam_le_one n))).trans (hgMol_norm n)
      dsimp [B_en]
      linarith [mul_le_mul_of_nonneg_left hgHat_le hc₀,
        mul_le_mul_of_nonneg_left (hcSeq_jump_le n) zero_le_two]
    have hxi_scaled_lim : Tendsto (fun n ↦ ∫ x in Ioo a b,
        |(deriv (φSeq n) x - gHat n x) - (bvACDeriv a b u x - g x)|) atTop (𝓝 0) := by
      let B_xi : ℕ → ℝ := fun n ↦
        (∫ x in Ioo a b, |(deriv (ψSeq n) x - gMol n x) - (bvACDeriv a b u x - g x)|) +
          |1 - lam n| * ∫ x in Ioo a b, |bvACDeriv a b u x - g x|
      have hbd (n : ℕ) : (∫ x in Ioo a b,
          |(deriv (φSeq n) x - gHat n x) - (bvACDeriv a b u x - g x)|) ≤ B_xi n := by
        simp_rw [hφ_sub_gHat n]
        have hxi0_int : IntegrableOn (fun x ↦ |bvACDeriv a b u x - g x|) (Ioo a b) volume :=
          ((integrableOn_bvACDeriv a b u).sub hg).abs
        have hxin_int : IntegrableOn (fun x ↦
            |(deriv (ψSeq n) x - gMol n x) - (bvACDeriv a b u x - g x)|) (Ioo a b) volume :=
          (((hdiff_l2 n).integrable one_le_two).sub ((integrableOn_bvACDeriv a b u).sub hg)).abs
        have hadd : (∫ x in Ioo a b,
              |(deriv (ψSeq n) x - gMol n x) - (bvACDeriv a b u x - g x)|) +
            |1 - lam n| * (∫ x in Ioo a b, |bvACDeriv a b u x - g x|) =
            ∫ x in Ioo a b,
              (|(deriv (ψSeq n) x - gMol n x) - (bvACDeriv a b u x - g x)| +
                |1 - lam n| * |bvACDeriv a b u x - g x|) := by
          rw [← integral_const_mul, ← integral_add hxin_int (hxi0_int.const_mul |1 - lam n|)]
        dsimp [B_xi]; rw [hadd]
        refine integral_mono_ae ((((hdiff_l2 n).integrable one_le_two).const_mul (lam n)).sub
          ((integrableOn_bvACDeriv a b u).sub hg)).abs (hxin_int.add (hxi0_int.const_mul _))
          (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [show lam n * (deriv (ψSeq n) x - gMol n x) - (bvACDeriv a b u x - g x) =
            lam n * ((deriv (ψSeq n) x - gMol n x) - (bvACDeriv a b u x - g x)) -
              (1 - lam n) * (bvACDeriv a b u x - g x) by ring]
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_pos (hlam_pos n), abs_mul]
        linarith [mul_le_mul (hlam_le_one n)
          (le_rfl : |(deriv (ψSeq n) x - gMol n x) - (bvACDeriv a b u x - g x)| ≤ _)
          (abs_nonneg _) zero_le_one]
      have hc : Tendsto (fun n ↦ |1 - lam n|) atTop (𝓝 |(1 : ℝ) - 1|) :=
        (continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hlam_lim)
      rw [sub_self, abs_zero] at hc
      exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hbd
        (by simpa [B_xi] using hdiff_l1.add (hc.mul_const _))
    have huHat_tend : Tendsto uHat atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbd (n : ℕ) : ‖uHat n - u‖ ≤ (b - a) * err n := by
        have hsub_ae : (↑(uHat n - u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
            fun x ↦ φSeq n x + stepSum (FSeq n) (cSeq n) x - uR x := by
          filter_upwards [Lp.coeFn_sub (uHat n) u, huHat_ae n, huR_ae] with x h1 h2 h3
          rw [h1, Pi.sub_apply, h2, h3]
        rw [Lp.norm_def, eLpNorm_congr_ae hsub_ae, eLpNorm_one_eq_lintegral_eNorm]
        · have hle_lint : (∫⁻ x in Ioo a b, ‖φSeq n x + stepSum (FSeq n) (cSeq n) x - uR x‖ₑ) ≤
              ∫⁻ _ in Ioo a b, ENNReal.ofReal (err n) :=
            setLIntegral_mono measurable_const fun x hx ↦ by
              rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hv_unif_err n x hx)
          rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (herr_nn n)] at hle_lint
          have hreal := (ENNReal.toReal_le_toReal (hle_lint.trans_lt ENNReal.ofReal_lt_top).ne
            ENNReal.ofReal_ne_top).mpr hle_lint
          rwa [ENNReal.toReal_ofReal (mul_nonneg (herr_nn n) (sub_pos.mpr hab).le),
            mul_comm] at hreal
        · exact ((hsbv_props n).2.1.sub
            (hu.integrableOn.congr_fun_ae huR_ae.symm)).aestronglyMeasurable
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd (by simpa using herr_lim.const_mul (b - a))
    have hγHat_tend : Tendsto (fun n ↦ FlatMeasureIoo.ofSignedMeasure (γHat n)) atTop
        (𝓝 (FlatMeasureIoo.ofSignedMeasure γ)) := by
      rw [tendsto_flatMeasureIoo_iff]
      refine squeeze_zero (fun _ ↦ flatNormIoo_nonneg _) (fun n ↦ ?_)
        (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp huHat_tend).add hxi_scaled_lim)
      have h1 := flatNormIoo_admissible_sub_le ((memSBV_iff _).mp (huHat_sbv2 n).1).1
        (hgHat_int n) rfl hu hg hγ
      have hl1_u : ∫ x in Ioo a b, |(uHat n : ℝ → ℝ) x - (u : ℝ → ℝ) x| = ‖uHat n - u‖ := by
        rw [L1.norm_eq_integral_norm (uHat n - u)]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (uHat n) u] with x hx; rw [hx, Pi.sub_apply, Real.norm_eq_abs]
      have hl1_xi : (∫ x in Ioo a b, |(bvACDeriv a b (uHat n) x - gHat n x) -
            (bvACDeriv a b u x - g x)|) =
          ∫ x in Ioo a b, |(deriv (φSeq n) x - gHat n x) - (bvACDeriv a b u x - g x)| :=
        integral_congr_ae ((huHat_ac_ae n).mono fun x hx ↦ by dsimp only; rw [hx])
      linarith
    have hEHat_le (n : ℕ) : limitEnergy a b c₀ K (uHat n) (γHat n) ≤ (B_en n : EReal) := by
      dsimp only [γHat]
      rw [limitEnergy_eq_of_admissible hc₀ ((memSBV_iff _).mp (huHat_sbv2 n).1).1 (huHat_K n)
        (hgHat_int n) (huHat_l2 n)]
      have hcantor0 : bvCantorPart a b (uHat n) = 0 :=
        (bvCantorPart_congr_ae (huHat_ae n)).trans (hsbv_props n).2.2.2.1
      have hjump_uHat :
          (∑' x : approxJumpSet a b (uHat n), cohesiveF c₀ (|approxJump (uHat n) x.1| / 2)) =
            ∑ y ∈ FSeq n, cohesiveF c₀ (|cSeq n y| / 2) := by
        have hbv_uH : MemBV volume (iooOpens a b) (uHat n) := ((memSBV_iff _).mp (huHat_sbv2 n).1).1
        rw [tsum_subtype (approxJumpSet a b (uHat n))
            (fun x ↦ cohesiveF c₀ (|approxJump (uHat n) x| / 2)), ← (hsbv_props n).2.2.2.2.2.2,
          tsum_subtype (approxJumpSet a b (fun x ↦ φSeq n x + stepSum (FSeq n) (cSeq n) x))
            (fun x ↦ cohesiveF c₀
              (|approxJump (fun z ↦ φSeq n z + stepSum (FSeq n) (cSeq n) z) x| / 2))]
        refine tsum_congr fun x ↦ ?_
        have hset := approxJumpSet_congr_ae_of_memBV hbv_uH (huHat_ae n)
        by_cases hx : x ∈ approxJumpSet a b (uHat n)
        · rw [indicator_of_mem hx, indicator_of_mem (hset ▸ hx),
            approxJump_congr_ae_of_memBV hbv_uH (huHat_ae n) hx.1]
        · rw [indicator_of_notMem hx, indicator_of_notMem (fun hm ↦ hx (hset.symm ▸ hm))]
      have hsq_eq : (∫ x in Ioo a b, (bvACDeriv a b (uHat n) x - gHat n x) ^ 2) =
          ∫ x in Ioo a b, (deriv (φSeq n) x - gHat n x) ^ 2 :=
        integral_congr_ae ((huHat_ac_ae n).mono fun x hx ↦ by dsimp only; rw [hx])
      rw [hsq_eq, hjump_uHat, hcantor0, SignedMeasure.radonNorm_zero, mul_zero, add_zero]
      exact EReal.coe_le_coe_iff.mpr (hBen_bound n)
    have hlimsup_le : limsup (fun n ↦ limitEnergy a b c₀ K (uHat n) (γHat n)) atTop ≤
        limitEnergy a b c₀ K u γ := by
      have hBen_ereal : Tendsto (fun n ↦ (B_en n : EReal)) atTop (𝓝 (E_lim : EReal)) :=
        (continuous_coe_real_ereal.tendsto E_lim).comp hBen_lim
      rw [hE_lim_eq, ← hBen_ereal.limsup_eq]
      exact limsup_le_limsup (Filter.Eventually.of_forall hEHat_le)
    exact ⟨φSeq, FSeq, cSeq, gHat, err, B_en, hφSeq_c1, hφSeq_deriv_l2, hFSeq_ioo, hv_bd_K,
      hv_unif_err, herr_lim, hgHat_int, hφ_sub_gHat_l2, hxi_scaled_lim, hBen_lim, hBen_bound,
      ⟨uHat, γHat, huHat_ae, fun n ↦ ⟨huHat_sbv2 n, huHat_K n, rfl, huHat_l2 n⟩,
        ⟨huHat_tend, hγHat_tend⟩, hlimsup_le⟩⟩

/-- Approximation of any admissible pair `(u, γ) ∈ BV(a, b) × 𝓜(a, b)` satisfying
`‖u‖_{L^∞(a, b)} ≤ K`, `γ = D^s u + g ℒ¹`, and `u' - g ∈ L²(a, b)` by a sequence of
`SBV²(a, b) × 𝓜(a, b)` pairs converging in `L¹(a, b)` and the flat norm with asymptotically
non-increasing limiting energy. -/
theorem exists_sbv2_recovery_approx {a b c₀ K : ℝ} (hab : a < b) (hc₀ : 0 ≤ c₀)
    {u : L1Ioo a b} {γ : SignedMeasure (Ioo a b)} {g : ℝ → ℝ}
    (hu : MemBV volume (iooOpens a b) u) (hK : MemLinftyLe a b K u)
    (hg : IntegrableOn g (Ioo a b) volume)
    (hγ : γ = bvSingularPart a b u + lebesgueDensityMeasure a b g)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u x - g x) 2 (volume.restrict (Ioo a b))) :
    ∃ (uHat : ℕ → L1Ioo a b) (γHat : ℕ → SignedMeasure (Ioo a b)) (gHat : ℕ → ℝ → ℝ),
      (∀ n, MemSBV2 a b (uHat n) ∧ MemLinftyLe a b K (uHat n) ∧
        IntegrableOn (gHat n) (Ioo a b) volume ∧
        γHat n = bvSingularPart a b (uHat n) + lebesgueDensityMeasure a b (gHat n) ∧
        MemLp (fun x ↦ bvACDeriv a b (uHat n) x - gHat n x) 2 (volume.restrict (Ioo a b))) ∧
      TendstoL1Flat a b uHat γHat u γ ∧
      limsup (fun n ↦ limitEnergy a b c₀ K (uHat n) (γHat n)) atTop ≤
        limitEnergy a b c₀ K u γ := by
  obtain ⟨uR, huR_bv, -, -, huR_rlim, huR_rc, huR_ae, -, -⟩ :=
    exists_rightContinuous_univ_bv_rep_Ioo hab hu
  obtain ⟨_, _, _, gHat, _, _, _, _, _, _, _, _, hgHat_int, _, _, _, _,
    uHat, γHat, _, hprops, hconv, hlimsup⟩ :=
    exists_sbv2_recovery_approx_uniform hab hc₀ hu hK hg hγ hl2 huR_bv huR_rlim huR_rc huR_ae
  exact ⟨uHat, γHat, gHat, fun n ↦ ⟨(hprops n).1, (hprops n).2.1, hgHat_int n,
    (hprops n).2.2.1, (hprops n).2.2.2⟩, hconv, hlimsup⟩

end Papers.arxiv_2106_06470
