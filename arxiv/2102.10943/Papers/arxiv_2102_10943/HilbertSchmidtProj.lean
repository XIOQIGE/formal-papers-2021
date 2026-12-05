module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vitalii Konarovskyi, "On Number of Particles in Coalescing-Fragmentating Wasserstein Dynamics",
arXiv:2102.10943v2 (submitted 2021-02-22, updated 2021-04-29),
https://arxiv.org/abs/2102.10943v2. Original paper copyright (c)
2021 Vitalii Konarovskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Papers.arxiv_2102_10943.MonotoneProjection

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Hilbert–Schmidt Norm of `pr_f` and Lower Semicontinuity (Eqs. (2), (5) and Lemma A.4)

This module proves:

1. `separableSpace_L2Unit`: `L₂ = L²((0, 1), du)` is separable.
2. **Equation `(2)` (`equ_hilber_schimdt_norm` / Lemma 6.1 of `Konarovskyi:EJP:2017`)**:
   `(projCLM f).hilbertSchmidtEnergy b = (distinctValuesCount f).toENNReal` for every
   `HilbertBasis ι ℝ L2Unit`, `(projCLM f).IsHilbertSchmidt ↔ distinctValuesCount f ≠ ⊤`, and
   `‖pr_f‖_HS^2 = ♯f` when `♯f < ∞`, together with
   `‖(innerSL ℝ h).comp (projCLM f)‖_HS^2 = ‖projCLM f h‖^2`.
3. **Equation `(5)` / Lemma A.4 of `Konarovskyi:CFWDPA:2017`**:
   * `lowerSemicontinuous_norm_projCLM_apply`: `h ↦ ‖projCLM h.1 f‖` is lower semicontinuous on
     `L2Monotone` for each `f ∈ L₂`.
   * `lowerSemicontinuous_hilbertSchmidtEnergy_projCLM`: `h ↦ (projCLM h.1).hilbertSchmidtEnergy b`
     is lower semicontinuous on `L2Monotone`.
   * `lowerSemicontinuous_distinctValuesCount`: `h ↦ (distinctValuesCount h.1).toENNReal` is lower
     semicontinuous on `L2Monotone`.

## Main declarations

* `Papers.«arxiv-2102.10943».separableSpace_L2Unit`
* `Papers.«arxiv-2102.10943».hilbertSchmidtEnergy_projCLM`
* `Papers.«arxiv-2102.10943».isHilbertSchmidt_projCLM_iff`
* `Papers.«arxiv-2102.10943».hilbertSchmidtNorm_sq_projCLM`
* `Papers.«arxiv-2102.10943».hilbertSchmidtNorm_sq_innerSL_comp_projCLM`
* `Papers.«arxiv-2102.10943».lowerSemicontinuous_norm_projCLM_apply`
* `Papers.«arxiv-2102.10943».lowerSemicontinuous_hilbertSchmidtEnergy_projCLM`
* `Papers.«arxiv-2102.10943».lowerSemicontinuous_distinctValuesCount`

## Source correspondence

* `Konarovskyi.tex`, Section 1 (`equ_hilber_schimdt_norm`) and
  Section 2 (`equ_lover_semicontinuity`, Lemma A.4 of `Konarovskyi:CFWDPA:2017`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2102_10943

/-! ### General `L₂` and `ENNReal` helper lemmas -/

private lemma norm_sq_eq_integral_sq (g : L2Unit) :
    ‖g‖ ^ 2 = ∫ u, (g : ℝ → ℝ) u ^ 2 ∂unitIntervalMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp [sq]

private lemma ennreal_tsum_sum {α ι : Type*} (s : Finset α) (f : α → ι → ℝ≥0∞) :
    (∑' i : ι, ∑ a ∈ s, f a i) = ∑ a ∈ s, ∑' i : ι, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, ← ih, tsum_add]

private lemma lp_coeFn_finset_sum {α : Type*} (s : Finset α) (f : α → L2Unit) :
    ((∑ a ∈ s, f a : L2Unit) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun u ↦ ∑ a ∈ s, (f a : ℝ → ℝ) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact Lp.coeFn_zero ℝ 2 unitIntervalMeasure
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ b ∈ s, f b), ih] with u hu1 hu2
    rw [hu1, Pi.add_apply, hu2]

/-! ### Separability of `L₂((0, 1), du)` -/

private lemma unitIccToL2_memLp (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    MemLp (fun u ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one u)) 2 unitIntervalMeasure := by
  have hcont : Continuous (fun u ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one u)) :=
    g.continuous.comp continuous_projIcc
  obtain ⟨C, hC⟩ := (isCompact_univ.image g.continuous).isBounded.exists_norm_le
  refine MemLp.of_bound hcont.aestronglyMeasurable C (Eventually.of_forall fun u ↦ ?_)
  exact hC _ (Set.mem_image_of_mem _ (Set.mem_univ _))

private noncomputable def unitIccToL2 (g : C(Set.Icc (0 : ℝ) 1, ℝ)) : L2Unit :=
  (unitIccToL2_memLp g).toLp (fun u ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one u))

private lemma unitIccToL2_ae_eq (g : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    (unitIccToL2 g : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun u ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one u) :=
  (unitIccToL2_memLp g).coeFn_toLp

private lemma continuous_unitIccToL2 : Continuous unitIccToL2 := by
  rw [Metric.continuous_iff]
  intro g ε hε
  refine ⟨ε, hε, fun {g'} hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hsq : ‖unitIccToL2 g' - unitIccToL2 g‖ ^ 2 ≤ ‖g' - g‖ ^ 2 := by
    rw [norm_sq_eq_integral_sq]
    have hae :
        (fun u ↦ ((unitIccToL2 g' - unitIccToL2 g : L2Unit) : ℝ → ℝ) u ^ 2) =ᵐ[unitIntervalMeasure]
          fun u ↦ (g' (Set.projIcc 0 1 zero_le_one u) - g (Set.projIcc 0 1 zero_le_one u)) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (unitIccToL2 g') (unitIccToL2 g),
        unitIccToL2_ae_eq g', unitIccToL2_ae_eq g] with u hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    rw [integral_congr_ae hae]
    have hint1 : Integrable
        (fun u ↦ (g' (Set.projIcc 0 1 zero_le_one u) - g (Set.projIcc 0 1 zero_le_one u)) ^ 2)
        unitIntervalMeasure :=
      ((unitIccToL2_memLp g').sub (unitIccToL2_memLp g)).integrable_sq
    calc ∫ u, (g' (Set.projIcc 0 1 zero_le_one u) -
          g (Set.projIcc 0 1 zero_le_one u)) ^ 2 ∂unitIntervalMeasure
        ≤ ∫ _ : ℝ, ‖g' - g‖ ^ 2 ∂unitIntervalMeasure := by
          refine integral_mono hint1 (integrable_const _) fun u ↦ ?_
          have hbd := (g' - g).norm_coe_le_norm (Set.projIcc 0 1 zero_le_one u)
          have hbd_sq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
          simpa [Real.norm_eq_abs, sq_abs] using hbd_sq
      _ = ‖g' - g‖ ^ 2 := by simp [Measure.real]
  have hle : ‖unitIccToL2 g' - unitIccToL2 g‖ ≤ ‖g' - g‖ := by
    by_contra hlt
    have hgt : ‖g' - g‖ < ‖unitIccToL2 g' - unitIccToL2 g‖ := lt_of_not_ge hlt
    have hsq_lt := pow_lt_pow_left₀ hgt (norm_nonneg _) (by norm_num : 2 ≠ 0)
    linarith
  exact hle.trans_lt hdist

/-- The Hilbert space `L₂((0, 1), du)` is separable. -/
theorem separableSpace_L2Unit : TopologicalSpace.SeparableSpace L2Unit := by
  have hdense : DenseRange unitIccToL2 := by
    rw [Metric.denseRange_iff]
    intro f r hr
    obtain ⟨φ, hφ_lp, _⟩ :=
      (Lp.memLp f).exists_boundedContinuous_eLpNorm_sub_le (p := 2) (μ := unitIntervalMeasure)
        ENNReal.coe_ne_top (ENNReal.ofReal_pos.2 (half_pos hr)).ne'
    let φC : C(ℝ, ℝ) := ⟨φ, φ.continuous⟩
    let g : C(Set.Icc (0 : ℝ) 1, ℝ) := φC.comp ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨g, ?_⟩
    have hφ_mem : MemLp (φ : ℝ → ℝ) 2 unitIntervalMeasure :=
      MemLp.of_bound φ.continuous.aestronglyMeasurable ‖φ‖ (Eventually.of_forall fun u ↦ by
        simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm u)
    have htoLp_eq : unitIccToL2 g = hφ_mem.toLp φ := by
      apply Lp.ext
      filter_upwards [unitIccToL2_ae_eq g, hφ_mem.coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with u hu1 hu2 hu
      have hproj : (Set.projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = u := by
        simp [Set.projIcc_of_mem zero_le_one ⟨hu.1.le, hu.2.le⟩]
      rw [hu1, hu2]
      simp [g, φC, hproj]
    rw [htoLp_eq, Lp.dist_def]
    have he_eq :
        eLpNorm ((f : ℝ → ℝ) - (hφ_mem.toLp φ : ℝ → ℝ)) 2 unitIntervalMeasure =
          eLpNorm ((f : ℝ → ℝ) - (φ : ℝ → ℝ)) 2 unitIntervalMeasure :=
      eLpNorm_congr_ae (EventuallyEq.rfl.sub hφ_mem.coeFn_toLp)
    rw [he_eq]
    exact (ENNReal.toReal_le_of_le_ofReal (half_pos hr).le hφ_lp).trans_lt (half_lt_self hr)
  exact hdense.separableSpace continuous_unitIccToL2

/-! ### Equation `(2)`: Hilbert–Schmidt energy and norm of `pr_f` -/

private lemma rightContinuousWithinAt_rightContVersion_any (f : L2Unit) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousWithinAt (rightContVersion f) (Set.Ici u) u := by
  by_cases hf : InL2Monotone f
  · exact rightContinuousWithinAt_rightContVersion hf hu
  · have hneg : rightContVersion f = 0 := dite_eq_right hf
    rw [hneg]
    exact continuous_const.continuousWithinAt

private lemma unitIntervalMeasure_preimage_open_pos {f : L2Unit} {c : ℝ}
    (hc : c ∈ (rightContVersion f) '' Set.Ioo (0 : ℝ) 1)
    {U : Set ℝ} (hUo : IsOpen U) (hcU : c ∈ U) :
    0 < unitIntervalMeasure ((rightContVersion f) ⁻¹' U) := by
  obtain ⟨u, hu, rfl⟩ := hc
  have hcont := rightContinuousWithinAt_rightContVersion_any f hu
  obtain ⟨rU, hrU, hrU_sub⟩ := Metric.isOpen_iff.mp hUo (rightContVersion f u) hcU
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcont rU hrU
  let b := min (u + δ) 1
  have hub : u < b := lt_min (by linarith) hu.2
  have hsub : Set.Ioo u b ⊆ (rightContVersion f) ⁻¹' U := by
    intro x hx
    refine hrU_sub (hball hx.1.le ?_)
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
    linarith [hx.2.trans_le (min_le_left (u + δ) 1)]
  have hpos : 0 < unitIntervalMeasure (Set.Ioo u b) := by
    rw [unitIntervalMeasure_def, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hu.1.le (min_le_right _ _)), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hub)
  exact hpos.trans_le (measure_mono hsub)

private noncomputable def projBasisVec (f : L2Unit) (s : Set ℝ)
    (hs : MeasurableSet[projMeas f] s) : L2Unit :=
  (Real.sqrt (unitIntervalMeasure.real s))⁻¹ • indicatorL2 s (projMeas_le f s hs)

private lemma projBasisVec_mem_projSubspace (f : L2Unit) (s : Set ℝ)
    (hs : MeasurableSet[projMeas f] s) :
    projBasisVec f s hs ∈ projSubspace f := by
  rw [projSubspace_def, mem_lpMeas_iff_aestronglyMeasurable]
  have hs_sm : StronglyMeasurable[projMeas f]
      (fun x ↦ (Real.sqrt (unitIntervalMeasure.real s))⁻¹ •
        s.indicator (fun _ ↦ (1 : ℝ)) x) :=
    ((stronglyMeasurable_const : StronglyMeasurable[projMeas f] fun _ ↦ (1 : ℝ)).indicator
      hs).const_smul (Real.sqrt (unitIntervalMeasure.real s))⁻¹
  refine hs_sm.aestronglyMeasurable.congr ?_
  filter_upwards [Lp.coeFn_smul (Real.sqrt (unitIntervalMeasure.real s))⁻¹
    (indicatorL2 s (projMeas_le f s hs)), indicatorL2_ae_eq s (projMeas_le f s hs)] with x hx1 hx2
  simp [projBasisVec, hx1, hx2]

private lemma projCLM_projBasisVec (f : L2Unit) (s : Set ℝ)
    (hs : MeasurableSet[projMeas f] s) :
    projCLM f (projBasisVec f s hs) = projBasisVec f s hs :=
  projCLM_of_aestronglyMeasurable f
    (mem_lpMeas_iff_aestronglyMeasurable.mp (projBasisVec_mem_projSubspace f s hs))

private lemma norm_projBasisVec {f : L2Unit} {s : Set ℝ} (hs : MeasurableSet[projMeas f] s)
    (hpos : 0 < unitIntervalMeasure.real s) :
    ‖projBasisVec f s hs‖ = 1 := by
  rw [projBasisVec, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hnorm : ‖indicatorL2 s (projMeas_le f s hs)‖ = Real.sqrt (unitIntervalMeasure.real s) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_indicatorL2_sq]
  rw [hnorm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)]

private lemma inner_projBasisVec_eq_zero {f : L2Unit} {s t : Set ℝ}
    (hs : MeasurableSet[projMeas f] s) (ht : MeasurableSet[projMeas f] t)
    (hd : Disjoint s t) :
    ⟪projBasisVec f s hs, projBasisVec f t ht⟫_ℝ = 0 := by
  simp only [projBasisVec, inner_smul_left, inner_smul_right, inner_indicatorL2_indicatorL2,
    hd.inter_eq, measureReal_empty, mul_zero]

private lemma norm_sq_sum_of_orthonormal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) {v : ι → E} (hv : Orthonormal ℝ v) (a : ι → ℝ) :
    ‖∑ i ∈ s, a i • v i‖ ^ 2 = ∑ i ∈ s, a i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum]
  simp_rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
  rw [Finset.sum_eq_single i]
  · simp [hv.1 i, sq]
  · intro j _ hji
    simp [hv.2 hji.symm]
  · intro hni; exact absurd hi hni

/-- **Equation `(2)` (`equ_hilber_schimdt_norm` / Lemma 6.1 of `Konarovskyi:EJP:2017`)**:
for every orthonormal basis `b` of `L₂((0, 1), du)`, the Hilbert–Schmidt energy of `pr_f` equals
the number of distinct values `♯f` in `ℝ≥0∞`. -/
theorem hilbertSchmidtEnergy_projCLM (f : L2Unit) {ι : Type*} (b : HilbertBasis ι ℝ L2Unit) :
    (projCLM f).hilbertSchmidtEnergy b = (distinctValuesCount f).toENNReal := by
  classical
  let φ := rightContVersion f
  let S : Set ℝ := φ '' Set.Ioo (0 : ℝ) 1
  by_cases hfin : S.Finite
  · let F : Finset ℝ := hfin.toFinset
    have hcard : F.card = (distinctValuesCount f).toNat := by
      rw [distinctValuesCount_def, hfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast]
    have hS_eq : (distinctValuesCount f).toENNReal = (F.card : ℝ≥0∞) := by
      rw [distinctValuesCount_def, hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
    rw [hS_eq]
    let A : ℝ → Set ℝ := fun c ↦ φ ⁻¹' {c}
    have hA_meas (c : ℝ) : MeasurableSet[projMeas f] (A c) :=
      (comap_measurable φ) (measurableSet_singleton c)
    let e : ℝ → L2Unit := fun c ↦ projBasisVec f (A c) (hA_meas c)
    have hA_pos (c : ℝ) (hc : c ∈ F) : 0 < unitIntervalMeasure.real (A c) := by
      have hcS : c ∈ S := hfin.mem_toFinset.mp hc
      let D := F.erase c
      let r : ℝ := if hD : D.Nonempty then D.inf' hD (fun d ↦ |d - c|) else 1
      have hr : 0 < r := by
        dsimp only [r]
        split_ifs with hD
        · rw [Finset.lt_inf'_iff]
          intro d hd
          exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hd))
        · exact zero_lt_one
      have hposU := unitIntervalMeasure_preimage_open_pos hcS Metric.isOpen_ball
        (Metric.mem_ball_self hr)
      have heq_set :
          unitIntervalMeasure (φ ⁻¹' Metric.ball c r) = unitIntervalMeasure (A c) := by
        have h1 : unitIntervalMeasure (φ ⁻¹' Metric.ball c r) =
            unitIntervalMeasure (φ ⁻¹' Metric.ball c r ∩ Set.Ioo 0 1) := by
          rw [unitIntervalMeasure_def, Measure.restrict_apply
            ((measurable_rightContVersion f) measurableSet_ball),
            Measure.restrict_apply (((measurable_rightContVersion f) measurableSet_ball).inter
              measurableSet_Ioo), Set.inter_assoc, Set.inter_self]
        have h2 : unitIntervalMeasure (A c) = unitIntervalMeasure (A c ∩ Set.Ioo 0 1) := by
          rw [unitIntervalMeasure_def, Measure.restrict_apply
            ((measurable_rightContVersion f) (measurableSet_singleton c)),
            Measure.restrict_apply
              (((measurable_rightContVersion f) (measurableSet_singleton c)).inter
                measurableSet_Ioo), Set.inter_assoc, Set.inter_self]
        have hset : φ ⁻¹' Metric.ball c r ∩ Set.Ioo 0 1 = A c ∩ Set.Ioo 0 1 := by
          ext u
          refine ⟨fun ⟨hu1, hu2⟩ ↦ ⟨?_, hu2⟩, fun ⟨hu1, hu2⟩ ↦ ⟨?_, hu2⟩⟩
          · have hmem : φ u ∈ F := hfin.mem_toFinset.mpr ⟨u, hu2, rfl⟩
            by_contra hne
            have hmemD : φ u ∈ D := Finset.mem_erase.mpr ⟨hne, hmem⟩
            have hle : r ≤ |φ u - c| := by
              dsimp only [r]
              have hD : D.Nonempty := ⟨φ u, hmemD⟩
              simp only [hD, ↓reduceDIte]
              exact Finset.inf'_le _ hmemD
            have hlt : |φ u - c| < r := by simpa [Real.dist_eq] using hu1
            linarith
          · have hu_eq : φ u = c := hu1
            simp [hu_eq, hr]
        rw [h1, h2, hset]
      rw [heq_set] at hposU
      exact ENNReal.toReal_pos hposU.ne' (measure_ne_top _ _)
    have he_ortho : Orthonormal ℝ (fun c : F ↦ e c.1) := by
      refine orthonormal_iff_ite.mpr fun c₁ c₂ ↦ ?_
      split_ifs with h
      · subst h
        rw [real_inner_self_eq_norm_sq, norm_projBasisVec (hA_meas c₁.1)
          (hA_pos c₁.1 c₁.2), one_pow]
      · refine inner_projBasisVec_eq_zero (hA_meas c₁.1) (hA_meas c₂.1) ?_
        exact Set.disjoint_left.mpr fun u hu1 hu2 ↦ h (Subtype.ext (hu1.symm.trans hu2))
    have hproj_rep (g : L2Unit) : projCLM f g = ∑ c : F, ⟪e c.1, g⟫_ℝ • e c.1 := by
      obtain ⟨G₀, hG₀_sm, hG₀_ae⟩ := aestronglyMeasurable_projCLM f g
      have hfact := hG₀_sm.factorsThrough
      have ex_u (c : F) : ∃ u ∈ Set.Ioo (0 : ℝ) 1, φ u = c.1 := hfin.mem_toFinset.mp c.2
      choose u hu_mem hu_eq using ex_u
      let coeff : F → ℝ := fun c ↦ G₀ (u c) * Real.sqrt (unitIntervalMeasure.real (A c.1))
      have hrep : projCLM f g = ∑ c : F, coeff c • e c.1 := by
        apply Lp.ext
        have hsum_ae :
            ((∑ c : F, coeff c • e c.1 : L2Unit) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
              fun x ↦ ∑ c : F, ((coeff c • e c.1 : L2Unit) : ℝ → ℝ) x :=
          lp_coeFn_finset_sum Finset.univ (fun c : F ↦ coeff c • e c.1)
        have hsum_ae' :
            (fun x ↦ ∑ c : F, ((coeff c • e c.1 : L2Unit) : ℝ → ℝ) x) =ᵐ[unitIntervalMeasure]
              fun x ↦ ∑ c : F, G₀ (u c) * (A c.1).indicator (fun _ ↦ (1 : ℝ)) x := by
          have hterm (c : F) :
              (fun x ↦ ((coeff c • e c.1 : L2Unit) : ℝ → ℝ) x) =ᵐ[unitIntervalMeasure]
                fun x ↦ G₀ (u c) * (A c.1).indicator (fun _ ↦ (1 : ℝ)) x := by
            filter_upwards [Lp.coeFn_smul (coeff c) (e c.1),
              Lp.coeFn_smul (Real.sqrt (unitIntervalMeasure.real (A c.1)))⁻¹
                (indicatorL2 (A c.1) (projMeas_le f _ (hA_meas c.1))),
              indicatorL2_ae_eq (A c.1) (projMeas_le f _ (hA_meas c.1))] with x hx1 hx2 hx3
            have hsq : Real.sqrt (unitIntervalMeasure.real (A c.1)) *
                (Real.sqrt (unitIntervalMeasure.real (A c.1)))⁻¹ = 1 :=
              mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hA_pos c.1 c.2))
            have hx2' : (e c.1 : ℝ → ℝ) x =
                (Real.sqrt (unitIntervalMeasure.real (A c.1)))⁻¹ *
                  (A c.1).indicator (fun _ ↦ (1 : ℝ)) x := by
              dsimp only [e, projBasisVec]
              rw [hx2, Pi.smul_apply, smul_eq_mul, hx3]
            rw [hx1, Pi.smul_apply, smul_eq_mul, hx2']
            dsimp only [coeff]
            rw [mul_assoc, ← mul_assoc (Real.sqrt _), hsq, one_mul]
          filter_upwards [ae_all_iff.mpr hterm] with x hx
          exact Finset.sum_congr rfl fun c _ ↦ hx c
        refine hG₀_ae.trans ?_
        refine EventuallyEq.symm ((hsum_ae.trans hsum_ae').trans ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        have hxF : φ x ∈ F := hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩
        let c₀ : F := ⟨φ x, hxF⟩
        rw [Finset.sum_eq_single c₀]
        · have hxA : x ∈ A c₀.1 := rfl
          rw [Set.indicator_of_mem hxA, mul_one]
          exact hfact (hu_eq c₀)
        · intro c _ hc
          have hx_not : x ∉ A c.1 := fun hxA ↦ hc (Subtype.ext hxA.symm)
          simp [Set.indicator_of_notMem hx_not]
        · intro hni; exact absurd (Finset.mem_univ c₀) hni
      have hcoeff_eq (d : F) : coeff d = ⟪e d.1, g⟫_ℝ := by
        have h1 : ⟪e d.1, projCLM f g⟫_ℝ = coeff d := by
          rw [hrep, inner_sum, Finset.sum_eq_single d]
          · rw [inner_smul_right, real_inner_self_eq_norm_sq,
              norm_projBasisVec (hA_meas d.1) (hA_pos d.1 d.2), one_pow, mul_one]
          · intro c _ hcd
            rw [inner_smul_right, (orthonormal_iff_ite.mp he_ortho) d c]
            simp [hcd.symm]
          · intro hni; exact absurd (Finset.mem_univ d) hni
        have h2 : ⟪e d.1, projCLM f g⟫_ℝ = ⟪e d.1, g⟫_ℝ := by
          rw [← inner_projCLM_left, projCLM_projBasisVec f (A d.1) (hA_meas d.1)]
        exact h1.symm.trans h2
      rw [hrep]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hcoeff_eq c]
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    have hterm_eq (i : ι) :
        ‖projCLM f (b i)‖ₑ ^ 2 = ∑ c : F, ENNReal.ofReal (⟪b i, e c.1⟫_ℝ ^ 2) := by
      have hnorm : ‖projCLM f (b i)‖ ^ 2 = ∑ c : F, ⟪b i, e c.1⟫_ℝ ^ 2 := by
        rw [hproj_rep (b i), norm_sq_sum_of_orthonormal Finset.univ he_ortho]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [real_inner_comm]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm,
        ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ sq_nonneg _)]
    simp_rw [hterm_eq, ennreal_tsum_sum]
    have he_parseval (c : F) :
        ∑' i : ι, ENNReal.ofReal (⟪b i, e c.1⟫_ℝ ^ 2) = 1 := by
      have h1 := b.tsum_enorm_sq_inner (e c.1)
      have hnorm1 : ‖e c.1‖ₑ ^ 2 = 1 := by
        rw [← ofReal_norm, norm_projBasisVec (hA_meas c.1) (hA_pos c.1 c.2), ENNReal.ofReal_one,
          one_pow]
      rw [hnorm1] at h1
      refine (tsum_congr fun i ↦ ?_).trans h1
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp_rw [he_parseval, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      mul_one]
  · have hinf : S.Infinite := hfin
    rw [distinctValuesCount_def, hinf.encard_eq, ENat.toENNReal_top]
    have hnat (n : ℕ) : (n : ℝ≥0∞) ≤ (projCLM f).hilbertSchmidtEnergy b := by
      obtain ⟨F, hFS, hcard⟩ := hinf.exists_subset_card_eq n
      let r : ℝ → ℝ := fun c ↦
        if hD : (F.erase c).Nonempty then ((F.erase c).inf' hD fun d ↦ |d - c|) / 2 else 1
      have hr (c : ℝ) : 0 < r c := by
        dsimp only [r]
        split_ifs with hD
        · refine half_pos ?_
          rw [Finset.lt_inf'_iff]
          intro d hd
          exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hd))
        · exact zero_lt_one
      let A : ℝ → Set ℝ := fun c ↦ φ ⁻¹' Metric.ball c (r c)
      have hA_meas (c : ℝ) : MeasurableSet[projMeas f] (A c) :=
        (comap_measurable φ) measurableSet_ball
      have hA_pos (c : F) : 0 < unitIntervalMeasure.real (A c.1) := by
        have hposU := unitIntervalMeasure_preimage_open_pos (hFS c.2) Metric.isOpen_ball
          (Metric.mem_ball_self (hr c.1))
        exact ENNReal.toReal_pos hposU.ne' (measure_ne_top _ _)
      let e : ℝ → L2Unit := fun c ↦ projBasisVec f (A c) (hA_meas c)
      have he_ortho : Orthonormal ℝ (fun c : F ↦ e c.1) := by
        refine orthonormal_iff_ite.mpr fun c₁ c₂ ↦ ?_
        split_ifs with h
        · subst h
          rw [real_inner_self_eq_norm_sq,
            norm_projBasisVec (hA_meas c₁.1) (hA_pos c₁), one_pow]
        · refine inner_projBasisVec_eq_zero (hA_meas c₁.1) (hA_meas c₂.1) ?_
          refine Set.disjoint_left.mpr fun u hu1 hu2 ↦ ?_
          have hne : c₁.1 ≠ c₂.1 := fun heq ↦ h (Subtype.ext heq)
          have hc2D : c₂.1 ∈ F.erase c₁.1 := Finset.mem_erase.mpr ⟨hne.symm, c₂.2⟩
          have hc1D : c₁.1 ∈ F.erase c₂.1 := Finset.mem_erase.mpr ⟨hne, c₁.2⟩
          have hr1 : r c₁.1 ≤ |c₂.1 - c₁.1| / 2 := by
            dsimp only [r]
            have hD1 : (F.erase c₁.1).Nonempty := ⟨c₂.1, hc2D⟩
            simp only [hD1, ↓reduceDIte]
            exact div_le_div_of_nonneg_right (Finset.inf'_le _ hc2D) (by norm_num)
          have hr2 : r c₂.1 ≤ |c₁.1 - c₂.1| / 2 := by
            dsimp only [r]
            have hD2 : (F.erase c₂.1).Nonempty := ⟨c₁.1, hc1D⟩
            simp only [hD2, ↓reduceDIte]
            exact div_le_div_of_nonneg_right (Finset.inf'_le _ hc1D) (by norm_num)
          have hd1 : |φ u - c₁.1| < r c₁.1 := by simpa [A, Real.dist_eq] using hu1
          have hd2 : |φ u - c₂.1| < r c₂.1 := by simpa [A, Real.dist_eq] using hu2
          have htri : |c₁.1 - c₂.1| ≤ |φ u - c₁.1| + |φ u - c₂.1| := by
            calc |c₁.1 - c₂.1| = |(φ u - c₂.1) - (φ u - c₁.1)| := by ring_nf
              _ ≤ |φ u - c₂.1| + |φ u - c₁.1| := abs_sub _ _
              _ = |φ u - c₁.1| + |φ u - c₂.1| := add_comm _ _
          rw [abs_sub_comm c₂.1 c₁.1] at hr1
          linarith
      have hterm_le (i : ι) :
          ∑ c : F, ENNReal.ofReal (⟪b i, e c.1⟫_ℝ ^ 2) ≤ ‖projCLM f (b i)‖ₑ ^ 2 := by
        have hbes := he_ortho.sum_inner_products_le (projCLM f (b i)) (s := Finset.univ)
        have hbes_eq :
            ∑ c : F, ‖⟪e c.1, projCLM f (b i)⟫_ℝ‖ ^ 2 = ∑ c : F, ⟪b i, e c.1⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          dsimp only [e]
          rw [← inner_projCLM_left, projCLM_projBasisVec f (A c.1) (hA_meas c.1),
            Real.norm_eq_abs, sq_abs, real_inner_comm]
        rw [hbes_eq] at hbes
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
          ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal hbes
      have he_parseval (c : F) : ∑' i : ι, ENNReal.ofReal (⟪b i, e c.1⟫_ℝ ^ 2) = 1 := by
        have h1 := b.tsum_enorm_sq_inner (e c.1)
        have hnorm1 : ‖e c.1‖ₑ ^ 2 = 1 := by
          rw [← ofReal_norm, norm_projBasisVec (hA_meas c.1) (hA_pos c), ENNReal.ofReal_one,
            one_pow]
        rw [hnorm1] at h1
        refine (tsum_congr fun i ↦ ?_).trans h1
        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      calc (n : ℝ≥0∞) = (F.card : ℝ≥0∞) := by rw [hcard]
        _ = ∑ c : F, (1 : ℝ≥0∞) := by simp
        _ = ∑ c : F, ∑' i : ι, ENNReal.ofReal (⟪b i, e c.1⟫_ℝ ^ 2) := by simp_rw [he_parseval]
        _ = ∑' i : ι, ∑ c : F, ENNReal.ofReal (⟪b i, e c.1⟫_ℝ ^ 2) :=
            (ennreal_tsum_sum Finset.univ _).symm
        _ ≤ ∑' i : ι, ‖projCLM f (b i)‖ₑ ^ 2 := tsum_le_tsum hterm_le
        _ = (projCLM f).hilbertSchmidtEnergy b := by
            rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_gt ((projCLM f).hilbertSchmidtEnergy b).toReal
    have hle := hnat n
    have hle_real : (n : ℝ) ≤ ((projCLM f).hilbertSchmidtEnergy b).toReal := by
      simpa using ENNReal.toReal_mono hne hle
    linarith

/-- `pr_f` is Hilbert–Schmidt if and only if `♯f ≠ ⊤`. -/
theorem isHilbertSchmidt_projCLM_iff (f : L2Unit) :
    (projCLM f).IsHilbertSchmidt ↔ distinctValuesCount f ≠ ⊤ := by
  let b := (exists_hilbertBasis ℝ L2Unit).choose_spec.choose
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top (projCLM f) b,
    hilbertSchmidtEnergy_projCLM]
  cases h : distinctValuesCount f with
  | top => simp
  | coe n => simp

/-- For every `f ∈ L₂`, `‖pr_f‖_HS ^ 2` equals the `toReal` part of `(♯f).toENNReal` (and hence
vanishes by totalization when `♯f = ⊤`). -/
theorem hilbertSchmidtNorm_sq_projCLM_eq_hilbertSchmidtEnergy_toReal (f : L2Unit) :
    (projCLM f).hilbertSchmidtNorm ^ 2 = ((distinctValuesCount f).toENNReal).toReal := by
  let b := (exists_hilbertBasis ℝ L2Unit).choose_spec.choose
  rw [(projCLM f).sq_hilbertSchmidtNorm b, hilbertSchmidtEnergy_projCLM]

/-- **Equation `(2)` (`equ_hilber_schimdt_norm` / Lemma 6.1 of `Konarovskyi:EJP:2017`)**:
when `♯f ≠ ⊤`, `‖pr_f‖_HS ^ 2 = ♯f`. -/
theorem hilbertSchmidtNorm_sq_projCLM {f : L2Unit} (hf : distinctValuesCount f ≠ ⊤) :
    (projCLM f).hilbertSchmidtNorm ^ 2 = ((distinctValuesCount f).toNat : ℝ) := by
  rw [hilbertSchmidtNorm_sq_projCLM_eq_hilbertSchmidtEnergy_toReal]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hf
  rw [← hn]
  simp

/-- For every `f h : L₂`, the scalar linear functional `g ↦ ⟪h, pr_f g⟫` is Hilbert–Schmidt with
squared Hilbert–Schmidt norm `‖pr_f h‖ ^ 2`. -/
theorem hilbertSchmidtNorm_sq_innerSL_comp_projCLM (f h : L2Unit) :
    ((innerSL ℝ h).comp (projCLM f)).hilbertSchmidtNorm ^ 2 = ‖projCLM f h‖ ^ 2 := by
  let b := (exists_hilbertBasis ℝ L2Unit).choose_spec.choose
  have henergy :
      ((innerSL ℝ h).comp (projCLM f)).hilbertSchmidtEnergy b = ‖projCLM f h‖ₑ ^ 2 := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    calc ∑' i, ‖((innerSL ℝ h).comp (projCLM f)) (b i)‖ₑ ^ 2
        = ∑' i, ‖⟪b i, projCLM f h⟫_ℝ‖ₑ ^ 2 := by
            refine tsum_congr fun i ↦ ?_
            simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
            rw [real_inner_comm, inner_projCLM_left]
      _ = ‖projCLM f h‖ₑ ^ 2 := b.tsum_enorm_sq_inner (projCLM f h)
  have hL : ((innerSL ℝ h).comp (projCLM f)).IsHilbertSchmidt := by
    rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b, henergy]
    exact ENNReal.pow_ne_top eNorm_lt_top.ne
  rw [← hL.tsum_norm_sq_apply b]
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def] at henergy
  have htsum_eq :
      ENNReal.ofReal (∑' i, ‖((innerSL ℝ h).comp (projCLM f)) (b i)‖ ^ 2) =
        ENNReal.ofReal (‖projCLM f h‖ ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hL.summable_norm_sq_apply b),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    refine (tsum_congr fun i ↦ ?_).trans henergy
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp htsum_eq

/-! ### Equation `(5)` and Lemma A.4: lower semicontinuity on `L₂↑` -/

private lemma abs_le_of_continuous_hasCompactSupport {k : ℝ → ℝ} (hkc : Continuous k)
    (hks : HasCompactSupport k) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |k x| ≤ C := by
  have hbdd : BddAbove ((fun x ↦ |k x|) '' tsupport k) :=
    (hks.isCompact.image hkc.abs).bddAbove
  obtain ⟨C₀, hC₀⟩ := hbdd
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport k
  · exact (hC₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · have hkx : k x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [hkx, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

private lemma compRightCont_memLp (k : ℝ → ℝ) (hkc : Continuous k)
    (hks : HasCompactSupport k) (h : L2Unit) :
    MemLp (fun u ↦ k (rightContVersion h u)) 2 unitIntervalMeasure := by
  let C := (abs_le_of_continuous_hasCompactSupport hkc hks).choose
  have hC := (abs_le_of_continuous_hasCompactSupport hkc hks).choose_spec.2
  exact MemLp.of_bound (hkc.measurable.comp (measurable_rightContVersion h)).aestronglyMeasurable
    C (Eventually.of_forall fun u ↦ by simpa [Real.norm_eq_abs] using hC _)

private noncomputable def compRightCont (k : ℝ → ℝ) (hkc : Continuous k)
    (hks : HasCompactSupport k) (h : L2Unit) : L2Unit :=
  (compRightCont_memLp k hkc hks h).toLp (fun u ↦ k (rightContVersion h u))

private lemma compRightCont_ae_eq (k : ℝ → ℝ) (hkc : Continuous k)
    (hks : HasCompactSupport k) (h : L2Unit) :
    (compRightCont k hkc hks h : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
      fun u ↦ k (rightContVersion h u) :=
  (compRightCont_memLp k hkc hks h).coeFn_toLp

private lemma compRightCont_aestronglyMeasurable (k : ℝ → ℝ) (hkc : Continuous k)
    (hks : HasCompactSupport k) (h : L2Unit) :
    AEStronglyMeasurable[projMeas h] (compRightCont k hkc hks h : ℝ → ℝ) unitIntervalMeasure :=
  (hkc.measurable.comp
    (comap_measurable (rightContVersion h))).stronglyMeasurable.aestronglyMeasurable.congr
    (compRightCont_ae_eq k hkc hks h).symm

private lemma continuous_compRightCont (k : ℝ → ℝ) (hkc : Continuous k)
    (hks : HasCompactSupport k) :
    Continuous (fun h : L2Monotone ↦ compRightCont k hkc hks h.1) := by
  rw [Metric.continuous_iff]
  intro h₀ ε hε
  obtain ⟨C, hC_pos, hC⟩ := abs_le_of_continuous_hasCompactSupport hkc hks
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  have huc : UniformContinuous k := hks.uniformContinuous_of_continuous hkc
  obtain ⟨γ, hγ, hγ_uc⟩ := Metric.uniformContinuous_iff.mp huc η hη
  let δ : ℝ := γ * ε / (4 * C)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun {h} hdist ↦ ?_⟩
  rw [dist_eq_norm]
  change dist h.1 h₀.1 < δ at hdist
  rw [dist_eq_norm] at hdist
  let φ := rightContVersion h.1
  let φ₀ := rightContVersion h₀.1
  have hdiff_mem : MemLp (fun u ↦ φ u - φ₀ u) 2 unitIntervalMeasure :=
    (memLp_rightContVersion h.2).sub (memLp_rightContVersion h₀.2)
  have hdiff_sq_int : Integrable (fun u ↦ (φ u - φ₀ u) ^ 2) unitIntervalMeasure :=
    hdiff_mem.integrable_sq
  have hdiff_sq_eq : ∫ u, (φ u - φ₀ u) ^ 2 ∂unitIntervalMeasure = ‖h.1 - h₀.1‖ ^ 2 := by
    rw [norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [ae_eq_rightContVersion h.2, ae_eq_rightContVersion h₀.2,
      Lp.coeFn_sub h.1 h₀.1] with u hu1 hu2 hsub
    rw [hsub, Pi.sub_apply, hu1, hu2]
  let D : Set ℝ := {u | γ ^ 2 ≤ (φ u - φ₀ u) ^ 2}
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun u ↦ sq_nonneg (φ u - φ₀ u)) hdiff_sq_int (γ ^ 2)
  have hD_le : unitIntervalMeasure.real D ≤ ‖h.1 - h₀.1‖ ^ 2 / γ ^ 2 := by
    rw [le_div_iff₀ (pow_pos hγ 2), mul_comm]
    exact hmarkov.trans_eq hdiff_sq_eq
  have hcomp_diff :
      MemLp (fun u ↦ k (φ u) - k (φ₀ u)) 2 unitIntervalMeasure := by
    refine MemLp.of_bound
      ((hkc.measurable.comp (measurable_rightContVersion h.1)).sub
        (hkc.measurable.comp (measurable_rightContVersion h₀.1))).aestronglyMeasurable
      (2 * C) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hC (φ u), hC (φ₀ u)])
  have hnorm_sub :
      ‖compRightCont k hkc hks h.1 - compRightCont k hkc hks h₀.1‖ ^ 2 =
        ∫ u, (k (φ u) - k (φ₀ u)) ^ 2 ∂unitIntervalMeasure := by
    rw [norm_sq_eq_integral_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (compRightCont k hkc hks h.1) (compRightCont k hkc hks h₀.1),
      compRightCont_ae_eq k hkc hks h.1,
      compRightCont_ae_eq k hkc hks h₀.1] with u hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hD_meas : MeasurableSet D :=
    ((measurable_rightContVersion h.1).sub (measurable_rightContVersion h₀.1) |>.pow_const 2)
      measurableSet_Ici
  have hpt (u : ℝ) :
      (k (φ u) - k (φ₀ u)) ^ 2 ≤ η ^ 2 + (2 * C) ^ 2 * D.indicator (fun _ ↦ (1 : ℝ)) u := by
    by_cases hu : u ∈ D
    · rw [Set.indicator_of_mem hu, mul_one]
      have hdiff_bd : |k (φ u) - k (φ₀ u)| ≤ 2 * C :=
        (abs_sub _ _).trans (by linarith [hC (φ u), hC (φ₀ u)])
      have hsq_bd : (k (φ u) - k (φ₀ u)) ^ 2 ≤ (2 * C) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff_bd 2
      linarith [sq_nonneg η]
    · rw [Set.indicator_of_notMem hu, mul_zero, add_zero]
      have hlt_sq : (φ u - φ₀ u) ^ 2 < γ ^ 2 := lt_of_not_ge hu
      have hlt_abs : |φ u - φ₀ u| < γ := by
        by_contra hge
        have hle_sq := pow_le_pow_left₀ hγ.le (le_of_not_gt hge) 2
        rw [sq_abs] at hle_sq
        linarith
      have hdist_k : |k (φ u) - k (φ₀ u)| < η := by
        simpa [Real.dist_eq] using hγ_uc hlt_abs
      have hsq_lt := pow_le_pow_left₀ (abs_nonneg _) hdist_k.le 2
      simpa [sq_abs] using hsq_lt
  have hint_rhs :
      Integrable (fun u ↦ η ^ 2 + (2 * C) ^ 2 * D.indicator (fun _ ↦ (1 : ℝ)) u)
        unitIntervalMeasure :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hD_meas).const_mul _)
  have hint_le :
      ∫ u, (k (φ u) - k (φ₀ u)) ^ 2 ∂unitIntervalMeasure ≤
        η ^ 2 + (2 * C) ^ 2 * unitIntervalMeasure.real D := by
    calc ∫ u, (k (φ u) - k (φ₀ u)) ^ 2 ∂unitIntervalMeasure
        ≤ ∫ u, (η ^ 2 + (2 * C) ^ 2 * D.indicator (fun _ ↦ (1 : ℝ)) u) ∂unitIntervalMeasure :=
          integral_mono hcomp_diff.integrable_sq hint_rhs hpt
      _ = η ^ 2 + (2 * C) ^ 2 * unitIntervalMeasure.real D := by
          rw [integral_add (integrable_const _)
            (((integrable_const (1 : ℝ)).indicator hD_meas).const_mul _),
            integral_const, smul_eq_mul, integral_const_mul, integral_indicator hD_meas,
            setIntegral_const, smul_eq_mul, mul_one]
          simp [Measure.real]
  have hterm2_lt : (2 * C) ^ 2 * (‖h.1 - h₀.1‖ ^ 2 / γ ^ 2) < (ε / 2) ^ 2 := by
    have h1 : (2 * C) ^ 2 * (‖h.1 - h₀.1‖ ^ 2 / γ ^ 2) = (2 * C / γ * ‖h.1 - h₀.1‖) ^ 2 := by
      ring
    have h2 : 2 * C / γ * ‖h.1 - h₀.1‖ < ε / 2 := by
      calc 2 * C / γ * ‖h.1 - h₀.1‖ < 2 * C / γ * δ := by
            exact mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε / 2 := by dsimp [δ]; field_simp [hγ.ne', hC_pos.ne']; ring
    rw [h1]
    exact pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
  have hsq_lt : ‖compRightCont k hkc hks h.1 - compRightCont k hkc hks h₀.1‖ ^ 2 < ε ^ 2 := by
    calc ‖compRightCont k hkc hks h.1 - compRightCont k hkc hks h₀.1‖ ^ 2
        ≤ η ^ 2 + (2 * C) ^ 2 * unitIntervalMeasure.real D := hnorm_sub ▸ hint_le
      _ ≤ η ^ 2 + (2 * C) ^ 2 * (‖h.1 - h₀.1‖ ^ 2 / γ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hD_le (sq_nonneg (2 * C))
          linarith
      _ < (ε / 2) ^ 2 + (ε / 2) ^ 2 := by dsimp [η]; linarith
      _ < ε ^ 2 := by nlinarith [hε]
  by_contra hge
  have hge_sq := pow_le_pow_left₀ hε.le (le_of_not_gt hge) 2
  linarith

/-- **Equation `(5)` (`equ_lover_semicontinuity`, Lemma A.4 of `Konarovskyi:CFWDPA:2017`)**:
for every `f ∈ L₂((0, 1), du)`, the map `h ↦ ‖pr_h f‖` is lower semicontinuous on `L₂↑`. -/
theorem lowerSemicontinuous_norm_projCLM_apply (f : L2Unit) :
    LowerSemicontinuous (fun h : L2Monotone ↦ ‖projCLM h.1 f‖) := by
  intro h₀ y hy
  by_cases hy0 : y < 0
  · exact Eventually.of_forall fun h ↦ hy0.trans_le (norm_nonneg _)
  · have hy_nn : 0 ≤ y := not_lt.mp hy0
    have hpos : 0 < ‖projCLM h₀.1 f‖ := hy_nn.trans_lt hy
    let gap := ‖projCLM h₀.1 f‖ - y
    have hgap : 0 < gap := sub_pos.mpr hy
    let η : ℝ := gap / 4
    have hη : 0 < η := by positivity
    obtain ⟨G₀, hG₀_sm, hG₀_ae⟩ := aestronglyMeasurable_projCLM h₀.1 f
    obtain ⟨ψ, hψ_meas, hψ_eq⟩ := hG₀_sm.measurable.exists_eq_measurable_comp
    let φ₀ := rightContVersion h₀.1
    let μ₀ := unitIntervalMeasure.map φ₀
    have : IsProbabilityMeasure μ₀ :=
      (Measure.isProbabilityMeasure_map_iff (measurable_rightContVersion h₀.1).aemeasurable).mpr
        inferInstance
    have hψ_mem : MemLp ψ 2 μ₀ := by
      have hcomp : MemLp (ψ ∘ φ₀) 2 unitIntervalMeasure := by
        refine (Lp.memLp (projCLM h₀.1 f)).ae_eq ?_
        filter_upwards [hG₀_ae] with u hu
        exact (congrFun hψ_eq u) ▸ hu
      exact (memLp_map_measure_iff hψ_meas.aestronglyMeasurable
        (measurable_rightContVersion h₀.1).aemeasurable).mpr hcomp
    obtain ⟨k, hks, hke, hkc, _⟩ :=
      hψ_mem.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace ENNReal.coe_ne_top
        (ENNReal.ofReal_pos.2 hη).ne'
    let K₀ := compRightCont k hkc hks h₀.1
    have hdiff_le : ‖projCLM h₀.1 f - K₀‖ ≤ η := by
      have he_eq :
          eLpNorm ((projCLM h₀.1 f - K₀ : L2Unit) : ℝ → ℝ) 2 unitIntervalMeasure =
            eLpNorm (ψ - k) 2 μ₀ := by
        rw [eLpNorm_map_measure (hψ_meas.sub hkc.measurable).aestronglyMeasurable
          (measurable_rightContVersion h₀.1).aemeasurable]
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (projCLM h₀.1 f) K₀, hG₀_ae,
          compRightCont_ae_eq k hkc hks h₀.1] with u hsub hG hK
        have hG' : G₀ u = ψ (φ₀ u) := congrFun hψ_eq u
        change _ = (ψ - k) (φ₀ u)
        rw [hsub, Pi.sub_apply, hG, hG', hK]
        rfl
      rw [Lp.norm_def, he_eq]
      exact ENNReal.toReal_le_of_le_ofReal hη.le hke
    have hK₀_norm : ‖projCLM h₀.1 f‖ - η ≤ ‖K₀‖ := by
      have := norm_sub_norm_le (projCLM h₀.1 f) K₀
      linarith
    have hK₀_pos : 0 < ‖K₀‖ := by dsimp [η, gap] at *; linarith
    have hinner₀ :
        ‖projCLM h₀.1 f‖ ^ 2 - ‖projCLM h₀.1 f‖ * η ≤ ⟪f, K₀⟫_ℝ := by
      have hprojK : ⟪f, K₀⟫_ℝ = ⟪projCLM h₀.1 f, K₀⟫_ℝ :=
        (inner_projCLM_eq_inner_of_aestronglyMeasurable h₀.1 f K₀
          (compRightCont_aestronglyMeasurable k hkc hks h₀.1)).symm
      have hcs : |⟪projCLM h₀.1 f, K₀ - projCLM h₀.1 f⟫_ℝ| ≤
          ‖projCLM h₀.1 f‖ * ‖K₀ - projCLM h₀.1 f‖ := abs_real_inner_le_norm _ _
      have hnorm_sym : ‖K₀ - projCLM h₀.1 f‖ ≤ η := by
        simpa [norm_sub_rev] using hdiff_le
      have hge := (abs_le.mp (hcs.trans (mul_le_mul_of_nonneg_left hnorm_sym (norm_nonneg _)))).1
      rw [hprojK]
      have hid : ⟪projCLM h₀.1 f, K₀⟫_ℝ =
          ‖projCLM h₀.1 f‖ ^ 2 + ⟪projCLM h₀.1 f, K₀ - projCLM h₀.1 f⟫_ℝ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        ring
      linarith
    let r₀ := ⟪f, K₀⟫_ℝ / ‖K₀‖
    have hr₀_gt : y < r₀ := by
      have hnum :
          (y + η) * (‖projCLM h₀.1 f‖ + η) < ‖projCLM h₀.1 f‖ ^ 2 - ‖projCLM h₀.1 f‖ * η := by
        dsimp [η, gap]
        nlinarith
      have hK₀_le : ‖K₀‖ ≤ ‖projCLM h₀.1 f‖ + η := by
        have := norm_sub_norm_le K₀ (projCLM h₀.1 f)
        rw [norm_sub_rev] at this
        linarith
      have hdiv : y + η < ⟪f, K₀⟫_ℝ / ‖K₀‖ := by
        rw [lt_div_iff₀ hK₀_pos]
        calc (y + η) * ‖K₀‖ ≤ (y + η) * (‖projCLM h₀.1 f‖ + η) :=
              mul_le_mul_of_nonneg_left hK₀_le (by positivity)
          _ < ‖projCLM h₀.1 f‖ ^ 2 - ‖projCLM h₀.1 f‖ * η := hnum
          _ ≤ ⟪f, K₀⟫_ℝ := hinner₀
      dsimp [r₀]; linarith
    have hcontK := (continuous_compRightCont k hkc hks).continuousAt (x := h₀)
    have hcont_inner :
        Tendsto (fun h : L2Monotone ↦ ⟪f, compRightCont k hkc hks h.1⟫_ℝ) (𝓝 h₀)
          (𝓝 ⟪f, K₀⟫_ℝ) :=
      ((continuous_const.inner continuous_id).continuousAt.tendsto).comp hcontK
    have hcont_norm :
        Tendsto (fun h : L2Monotone ↦ ‖compRightCont k hkc hks h.1‖) (𝓝 h₀) (𝓝 ‖K₀‖) :=
      (continuous_norm.continuousAt.tendsto).comp hcontK
    have hcont_ratio :
        Tendsto (fun h : L2Monotone ↦ ⟪f, compRightCont k hkc hks h.1⟫_ℝ /
          ‖compRightCont k hkc hks h.1‖) (𝓝 h₀) (𝓝 r₀) :=
      hcont_inner.div hcont_norm hK₀_pos.ne'
    have h_ev1 : ∀ᶠ h in 𝓝 h₀, y <
        ⟪f, compRightCont k hkc hks h.1⟫_ℝ / ‖compRightCont k hkc hks h.1‖ :=
      hcont_ratio.eventually (Ioi_mem_nhds hr₀_gt)
    have h_ev2 : ∀ᶠ h in 𝓝 h₀, 0 < ‖compRightCont k hkc hks h.1‖ :=
      hcont_norm.eventually (Ioi_mem_nhds hK₀_pos)
    filter_upwards [h_ev1, h_ev2] with h h1 h2
    have hproj_eq : ⟪f, compRightCont k hkc hks h.1⟫_ℝ =
        ⟪projCLM h.1 f, compRightCont k hkc hks h.1⟫_ℝ :=
      (inner_projCLM_eq_inner_of_aestronglyMeasurable h.1 f _
        (compRightCont_aestronglyMeasurable k hkc hks h.1)).symm
    have hcs := real_inner_le_norm (projCLM h.1 f) (compRightCont k hkc hks h.1)
    rw [← hproj_eq] at hcs
    have hle : ⟪f, compRightCont k hkc hks h.1⟫_ℝ / ‖compRightCont k hkc hks h.1‖ ≤
        ‖projCLM h.1 f‖ := (div_le_iff₀ h2).mpr hcs
    exact h1.trans_le hle

/-- The Hilbert–Schmidt energy `h ↦ (pr_h).hilbertSchmidtEnergy b` is lower semicontinuous on
`L₂↑` for any orthonormal basis `b`. -/
theorem lowerSemicontinuous_hilbertSchmidtEnergy_projCLM {ι : Type*}
    (b : HilbertBasis ι ℝ L2Unit) :
    LowerSemicontinuous (fun h : L2Monotone ↦ (projCLM h.1).hilbertSchmidtEnergy b) := by
  have hterm (i : ι) : LowerSemicontinuous (fun h : L2Monotone ↦ ‖projCLM h.1 (b i)‖ₑ ^ 2) := by
    intro h₀ c hc
    have hnorm_top : ‖projCLM h₀.1 (b i)‖ₑ ^ 2 < ⊤ :=
      ENNReal.pow_lt_top eNorm_lt_top
    have hc_top : c < ⊤ := hc.trans hnorm_top
    have hc_eq : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc_top.ne
    have hpos : 0 < ‖projCLM h₀.1 (b i)‖ := norm_pos_iff.mpr fun hzero ↦ by
      dsimp only at hc
      rw [hzero, eNorm_zero, zero_pow (by norm_num)] at hc
      exact not_lt_bot hc
    have hlt_sq : c.toReal < ‖projCLM h₀.1 (b i)‖ ^ 2 := by
      rw [← ENNReal.ofReal_lt_ofReal_iff (pow_pos hpos 2), hc_eq,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      exact hc
    have hlt_sqrt : Real.sqrt c.toReal < ‖projCLM h₀.1 (b i)‖ :=
      Real.sqrt_lt' hpos |>.mpr hlt_sq
    filter_upwards [lowerSemicontinuous_norm_projCLM_apply (b i) h₀ (Real.sqrt c.toReal) hlt_sqrt]
      with h hh
    have hsq : c.toReal < ‖projCLM h.1 (b i)‖ ^ 2 := by
      have h1 := pow_lt_pow_left₀ hh (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      simpa [Real.sq_sqrt ENNReal.toReal_nonneg] using h1
    rw [← hc_eq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (sq_pos_of_pos ((Real.sqrt_nonneg _).trans_lt hh))).mpr hsq
  simpa [ContinuousLinearMap.hilbertSchmidtEnergy_def] using lowerSemicontinuous_tsum hterm

/-- The distinct-values count `h ↦ (♯h).toENNReal` is lower semicontinuous on `L₂↑`. -/
theorem lowerSemicontinuous_distinctValuesCount :
    LowerSemicontinuous (fun h : L2Monotone ↦ (distinctValuesCount h.1).toENNReal) := by
  let b := (exists_hilbertBasis ℝ L2Unit).choose_spec.choose
  simpa [hilbertSchmidtEnergy_projCLM] using lowerSemicontinuous_hilbertSchmidtEnergy_projCLM b

end Papers.arxiv_2102_10943
