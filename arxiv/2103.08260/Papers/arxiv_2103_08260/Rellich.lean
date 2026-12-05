module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2103_08260.Semigroup

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Rellich Multiplier Operators and Spatial Identities (`Section 3`, `(4.1.4)`–`(4.1.5)`)

This module establishes the spatial Rellich multiplier infrastructure for Section 3
(`main.tex:890-945`) of `arXiv:2103.08260`:
* Bounded Rellich multiplier operator `rellichMulCLM V : V¹_{a,0}(Ω) →L[ℝ] L²(Ω)` sending `u` to
  `(x - 1) u_x`, together with the endpoint bound `(4.1.5.1)` (`abs_inner_rellichMulCLM_vel_le`).
* Weighted Rellich quadratic form `rellichWeightedQuad V` and upper bound `(4.1.5.2)`
  (`rellichWeightedQuad_le`).
* Classical boundary normal derivative functionals `domainTraceLeft V` (`y_x(t, c)`) and
  `domainTraceRight V` (`y_x(t, d)`) on `D(\mathcal{A})` and their orbit continuity.
* Spatial Rellich identities `(4.1.4)` (`two_mul_inner_rellichMulCLM_valueCLM`) and `(4.1.5)`
  (`two_mul_inner_rellichMulCLM_fluxDeriv`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Semigroups
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Rellich multiplier `(x - 1) u_x` and weighted Rellich quadratic form -/

section RellichOperators

variable {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)

lemma memLp_rellich_omega (u : WeightedH1Jet D W) :
    MemLp (fun x ↦ (x - 1) * u.deriv x) 2 (volume.restrict D.omega) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (x - 1) * u.deriv x) (volume.restrict D.omega) :=
    (continuous_id.sub continuous_const).aestronglyMeasurable.mul
      ((Lp.memLp u.deriv).aestronglyMeasurable.mono_ac
        (restrict_omega_absolutelyContinuous_weightedMeasure D W))
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  exact (integral_sq_sub_one_mul_deriv_sq_le u).1.congr
    (Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- Continuous linear Rellich multiplier `u ↦ (x - 1) u_x` from `V¹_{a,0}(Ω)` to `L²(Ω)`
bounded by `C_a / 2` via `(1.1.2)`. -/
def rellichMulCLM : V1a0Energy V →L[ℝ] Lp ℝ 2 (volume.restrict D.omega) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_rellich_omega u.jet).toLp _
      map_add' := fun u v ↦ by
        ext1
        have h1 := MemLp.coeFn_toLp (memLp_rellich_omega (u + v).jet)
        have h2 : ((u + v).jet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            (u.jet.deriv : ℝ → ℝ) + (v.jet.deriv : ℝ → ℝ) := by
          rw [V1a0Energy.jet_add, WeightedH1Jet.deriv_add]
          exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le (Lp.coeFn_add _ _)
        have h3 := (Lp.coeFn_add ((memLp_rellich_omega u.jet).toLp _)
          ((memLp_rellich_omega v.jet).toLp _)).trans
          ((MemLp.coeFn_toLp (memLp_rellich_omega u.jet)).add
            (MemLp.coeFn_toLp (memLp_rellich_omega v.jet)))
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        dsimp only [Pi.add_apply] at hx1 hx2 hx3 ⊢
        rw [hx1, hx2, hx3]; ring
      map_smul' := fun c u ↦ by
        ext1
        have h1 := MemLp.coeFn_toLp (memLp_rellich_omega (c • u).jet)
        have h2 : ((c • u).jet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            c • (u.jet.deriv : ℝ → ℝ) := by
          rw [V1a0Energy.jet_smul, WeightedH1Jet.deriv_smul]
          exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
            (Lp.coeFn_smul c _)
        have h3 := (Lp.coeFn_smul c ((memLp_rellich_omega u.jet).toLp _)).trans
          ((MemLp.coeFn_toLp (memLp_rellich_omega u.jet)).const_smul c)
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 hx3 ⊢
        rw [hx1, hx2, hx3]; ring }
    (W.friedrichsC / 2)
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(memLp_rellich_omega u.jet).toLp _‖ ^ 2 ≤ (W.friedrichsC / 2 * ‖u‖) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        have hae : (fun x ↦ ‖((memLp_rellich_omega u.jet).toLp _ : ℝ → ℝ) x‖ ^ 2) =ᵐ[
            volume.restrict D.omega] fun x ↦ (x - 1) ^ 2 * (u.jet.deriv x) ^ 2 := by
          filter_upwards [MemLp.coeFn_toLp (memLp_rellich_omega u.jet)] with x hx
          rw [hx, Real.norm_eq_abs, sq_abs]
          ring
        rw [integral_congr_ae hae, mul_pow, div_pow, W.friedrichsC_def,
          Real.sq_sqrt W.friedrichsCSq_pos.le, show (2 : ℝ) ^ 2 = 4 by norm_num,
          V1a0Energy.norm_sq_eq_norm_deriv_sq]
        exact (integral_sq_sub_one_mul_deriv_sq_le u.jet).2
      have hfc : 0 ≤ W.friedrichsC := by rw [W.friedrichsC_def]; exact Real.sqrt_nonneg _
      have hnn : 0 ≤ W.friedrichsC / 2 * ‖u‖ :=
        mul_nonneg (div_nonneg hfc zero_le_two) (norm_nonneg _)
      exact le_of_pow_le_pow_left₀ two_ne_zero hnn hsq)

lemma rellichMulCLM_ae {V : V1a0Space D W} (u : V1a0Energy V) :
    (rellichMulCLM V u : ℝ → ℝ) =ᵐ[volume.restrict D.omega] fun x ↦ (x - 1) * u.jet.deriv x := by
  exact MemLp.coeFn_toLp (memLp_rellich_omega u.jet)

lemma norm_rellichMulCLM_sq_le {V : V1a0Space D W} (u : V1a0Energy V) :
    ‖rellichMulCLM V u‖ ^ 2 ≤ (W.friedrichsCSq / 4) * ‖u‖ ^ 2 := by
  have hle := (rellichMulCLM V).le_opNorm u
  have hfc : 0 ≤ W.friedrichsC := by rw [W.friedrichsC_def]; exact Real.sqrt_nonneg _
  have hop : ‖rellichMulCLM V‖ ≤ W.friedrichsC / 2 :=
    LinearMap.mkContinuous_norm_le _ (div_nonneg hfc zero_le_two) _
  have h1 : ‖rellichMulCLM V u‖ ≤ W.friedrichsC / 2 * ‖u‖ :=
    hle.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [mul_pow, div_pow, W.friedrichsC_def, Real.sq_sqrt W.friedrichsCSq_pos.le,
    show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq

/-- Endpoint estimate `(4.1.5.1)` (`main.tex:932-936`): for every `U ∈ \mathcal{H}_a`,
`|⟪(x - 1) u_x, v⟫_{L²(Ω)}| ≤ (max{4, C_a²} / 4) E_U`. -/
theorem abs_inner_rellichMulCLM_vel_le {V : V1a0Space D W} (U : StateSpace V) :
    |⟪rellichMulCLM V U.disp, U.vel⟫_ℝ| ≤ (max 4 W.friedrichsCSq / 4) * waveEnergy U := by
  have hcs := abs_real_inner_le_norm (rellichMulCLM V U.disp) U.vel
  have hamgm : ‖rellichMulCLM V U.disp‖ * ‖U.vel‖ ≤
      (1 / 2 : ℝ) * (‖rellichMulCLM V U.disp‖ ^ 2 + ‖U.vel‖ ^ 2) := by
    nlinarith [sq_nonneg (‖rellichMulCLM V U.disp‖ - ‖U.vel‖)]
  have hrel := norm_rellichMulCLM_sq_le U.disp
  have hM1 : 1 ≤ max 4 W.friedrichsCSq / 4 := by
    have : (4 : ℝ) ≤ max 4 W.friedrichsCSq := le_max_left _ _
    linarith
  have hM2 : W.friedrichsCSq / 4 ≤ max 4 W.friedrichsCSq / 4 := by
    have : W.friedrichsCSq ≤ max 4 W.friedrichsCSq := le_max_right _ _
    linarith
  rw [waveEnergy_eq_half_norm_sq, StateSpace.norm_sq_eq]
  have hbound : ‖rellichMulCLM V U.disp‖ ^ 2 + ‖U.vel‖ ^ 2 ≤
      (max 4 W.friedrichsCSq / 4) * (‖U.disp‖ ^ 2 + ‖U.vel‖ ^ 2) := by
    calc
      ‖rellichMulCLM V U.disp‖ ^ 2 + ‖U.vel‖ ^ 2
          ≤ (W.friedrichsCSq / 4) * ‖U.disp‖ ^ 2 + 1 * ‖U.vel‖ ^ 2 := by linarith
      _ ≤ (max 4 W.friedrichsCSq / 4) * ‖U.disp‖ ^ 2 +
            (max 4 W.friedrichsCSq / 4) * ‖U.vel‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hM2 (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hM1 (sq_nonneg _))
      _ = (max 4 W.friedrichsCSq / 4) * (‖U.disp‖ ^ 2 + ‖U.vel‖ ^ 2) := (mul_add _ _ _).symm
  linarith

/-- Rellich weight coefficient `1 - (x - 1) a'(x) / a(x)` appearing in `(4.1.2)`. -/
def rellichWeightQ (D : SpatialDomain) (W : DegenerateWeight D) (x : ℝ) : ℝ :=
  1 - (x - 1) * weightDeriv D W.a x / W.a x

lemma rellichWeightQ_def (D : SpatialDomain) (W : DegenerateWeight D) (x : ℝ) :
    rellichWeightQ D W x = 1 - (x - 1) * weightDeriv D W.a x / W.a x := by rfl

lemma abs_rellichWeightQ_le {x : ℝ} (hx : x ∈ D.omega0) :
    |rellichWeightQ D W x| ≤ 1 + max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2) := by
  dsimp only [rellichWeightQ]
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hx1 : x ∈ D.omega1 := ⟨hx.1.1.le, hlt⟩
    have hrat := W.leftWeightRatio_le_kappa1_mul_mu1 hx1
    have h1x : 0 < 1 - x := sub_pos.2 hlt
    have ha_pos : 0 < W.a x := W.a_pos_omega0 hx
    have habs_q : |(x - 1) * weightDeriv D W.a x / W.a x| = leftWeightRatio D W.a x := by
      rw [leftWeightRatio_def, abs_div, abs_mul, abs_of_pos ha_pos,
        abs_of_neg (sub_neg.2 hlt), neg_sub]
    have htri := abs_sub (1 : ℝ) ((x - 1) * weightDeriv D W.a x / W.a x)
    rw [abs_one, habs_q] at htri
    linarith [le_max_left (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)]
  · exact False.elim (hx.2 rfl)
  · have hx2 : x ∈ D.omega2 := ⟨hgt, hx.1.2.le⟩
    have hrat := W.rightWeightRatio_le_kappa2_mul_mu2 hx2
    have hx1 : 0 < x - 1 := sub_pos.2 hgt
    have ha_pos : 0 < W.a x := W.a_pos_omega0 hx
    have habs_q : |(x - 1) * weightDeriv D W.a x / W.a x| = rightWeightRatio D W.a x := by
      rw [rightWeightRatio_def, abs_div, abs_mul, abs_of_pos ha_pos, abs_of_pos hx1]
    have htri := abs_sub (1 : ℝ) ((x - 1) * weightDeriv D W.a x / W.a x)
    rw [abs_one, habs_q] at htri
    linarith [le_max_right (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)]

private lemma aestronglyMeasurable_rellichWeightQ :
    AEStronglyMeasurable (rellichWeightQ D W) (volume.restrict D.omega) := by
  have h_eq : volume.restrict D.omega = volume.restrict D.omega0 := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [volume.ae_ne (1 : ℝ)] with x hx
    exact ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
  rw [h_eq]
  have hopen1 : IsOpen (Ioo D.c 1) := isOpen_Ioo
  have hopen2 : IsOpen (Ioo 1 D.d) := isOpen_Ioo
  have hunion : D.omega0 = Ioo D.c 1 ∪ Ioo 1 D.d := by
    ext x
    simp only [SpatialDomain.omega0_def, Set.mem_sdiff, mem_Ioo, mem_union]
    exact ⟨fun ⟨⟨hc, hd⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (fun h ↦ ⟨hc, h⟩) (fun h ↦ ⟨h, hd⟩),
      fun h ↦ h.elim (fun ⟨hc, h1⟩ ↦ ⟨⟨hc, h1.trans D.one_lt_hd⟩, by simpa using h1.ne⟩)
        (fun ⟨h1, hd⟩ ↦ ⟨⟨D.hc_lt_one.trans h1, hd⟩, by simpa using h1.ne'⟩)⟩
  have hc1 : ContinuousOn (rellichWeightQ D W) (Ioo D.c 1) := by
    refine continuousOn_const.sub (((continuousOn_id.sub continuousOn_const).mul
      (W.continuousOn_weightDeriv_left.mono fun _ (hx : _ ∈ Ioo D.c 1) ↦ ⟨hx.1.le, hx.2⟩)).div
      (W.a_continuousOn.mono fun _ (hx : _ ∈ Ioo D.c 1) ↦
        ⟨hx.1.le, hx.2.le.trans D.one_lt_hd.le⟩) fun x hx ↦ ?_)
    exact (W.a_pos x ⟨hx.1.le, hx.2.le.trans D.one_lt_hd.le⟩ hx.2.ne).ne'
  have hc2 : ContinuousOn (rellichWeightQ D W) (Ioo 1 D.d) := by
    refine continuousOn_const.sub (((continuousOn_id.sub continuousOn_const).mul
      (W.continuousOn_weightDeriv_right.mono fun _ (hx : _ ∈ Ioo 1 D.d) ↦ ⟨hx.1, hx.2.le⟩)).div
      (W.a_continuousOn.mono fun _ (hx : _ ∈ Ioo 1 D.d) ↦
        ⟨D.hc_lt_one.le.trans hx.1.le, hx.2.le⟩) fun x hx ↦ ?_)
    exact (W.a_pos x ⟨D.hc_lt_one.le.trans hx.1.le, hx.2.le⟩ hx.1.ne').ne'
  rw [hunion]
  exact (hc1.union_of_isOpen hc2 hopen1 hopen2).aestronglyMeasurable
    (hopen1.union hopen2).measurableSet

private lemma memLp_rellichWeightQ_mul (g : Lp ℝ 2 (weightedMeasure D W)) :
    MemLp (fun x ↦ rellichWeightQ D W x * g x) 2 (weightedMeasure D W) := by
  let B : ℝ := 1 + max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    linarith [mul_pos ( zero_lt_one.trans_le W.one_le_kappa1) W.mu1_pos,
      le_max_left (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)]
  have hq_meas : AEStronglyMeasurable (rellichWeightQ D W) (weightedMeasure D W) :=
    (aestronglyMeasurable_rellichWeightQ (D := D) (W := W)).mono_ac
      (weightedMeasure_absolutelyContinuous D W)
  have hmeas := hq_meas.mul (Lp.memLp g).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  rw [integrable_weightedMeasure_iff]
  have hint_g : IntegrableOn (fun x ↦ W.a x * (g x) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp g).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have ha_meas : AEStronglyMeasurable (fun x ↦ W.a x * (rellichWeightQ D W x * g x) ^ 2)
      (volume.restrict D.omega) :=
    ((W.a_continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      (((aestronglyMeasurable_rellichWeightQ (D := D) (W := W)).mul
        ((Lp.memLp g).aestronglyMeasurable.mono_ac
          (restrict_omega_absolutelyContinuous_weightedMeasure D W))).pow 2)
  refine (hint_g.const_mul (B ^ 2)).mono' ha_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hx hx1
  have ha_nn : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
  have hq_le : (rellichWeightQ D W x) ^ 2 ≤ B ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_rellichWeightQ_le (W := W) ⟨hx, hx1⟩) 2
    rwa [sq_abs] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha_nn (sq_nonneg _))]
  calc
    W.a x * (rellichWeightQ D W x * g x) ^ 2
        = (rellichWeightQ D W x) ^ 2 * (W.a x * (g x) ^ 2) := by ring
    _ ≤ B ^ 2 * (W.a x * (g x) ^ 2) :=
        mul_le_mul_of_nonneg_right hq_le (mul_nonneg ha_nn (sq_nonneg _))

/-- Bounded multiplication operator `g ↦ (1 - (x - 1) a'/a) g` on `L²(Ω, a dx)`. -/
def rellichWeightMulL (D : SpatialDomain) (W : DegenerateWeight D) :
    Lp ℝ 2 (weightedMeasure D W) →L[ℝ] Lp ℝ 2 (weightedMeasure D W) :=
  let B : ℝ := 1 + max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_rellichWeightQ_mul (D := D) (W := W) g).toLp _
      map_add' := fun g h ↦ by
        ext1
        have h1 := MemLp.coeFn_toLp (memLp_rellichWeightQ_mul (D := D) (W := W) (g + h))
        have h2 := Lp.coeFn_add g h
        have h3 := (Lp.coeFn_add ((memLp_rellichWeightQ_mul (D := D) (W := W) g).toLp _)
          ((memLp_rellichWeightQ_mul (D := D) (W := W) h).toLp _)).trans
          ((MemLp.coeFn_toLp (memLp_rellichWeightQ_mul (D := D) (W := W) g)).add
            (MemLp.coeFn_toLp (memLp_rellichWeightQ_mul (D := D) (W := W) h)))
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        dsimp only [Pi.add_apply] at hx1 hx2 hx3 ⊢
        rw [hx1, hx2, hx3, mul_add]
      map_smul' := fun c g ↦ by
        ext1
        have h1 := MemLp.coeFn_toLp (memLp_rellichWeightQ_mul (D := D) (W := W) (c • g))
        have h2 := Lp.coeFn_smul c g
        have h3 := (Lp.coeFn_smul c ((memLp_rellichWeightQ_mul (D := D) (W := W) g).toLp _)).trans
          ((MemLp.coeFn_toLp (memLp_rellichWeightQ_mul (D := D) (W := W) g)).const_smul c)
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 hx3 ⊢
        rw [hx1, hx2, hx3]; ring }
    B
    (fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hB_nn : 0 ≤ B := by
        dsimp only [B]
        linarith [mul_pos (zero_lt_one.trans_le W.one_le_kappa1) W.mu1_pos,
          le_max_left (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)]
      have hsq : ‖(memLp_rellichWeightQ_mul (D := D) (W := W) g).toLp _‖ ^ 2 ≤ (B * ‖g‖) ^ 2 := by
        rw [mul_pow, ← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq g,
          integral_weightedMeasure, integral_weightedMeasure, ← integral_const_mul]
        have hae1 : (fun x ↦ W.a x *
            ‖((memLp_rellichWeightQ_mul (D := D) (W := W) g).toLp _ : ℝ → ℝ) x‖ ^ 2) =ᵐ[
            volume.restrict D.omega] fun x ↦ W.a x * (rellichWeightQ D W x * g x) ^ 2 := by
          filter_upwards [(restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
            (MemLp.coeFn_toLp (memLp_rellichWeightQ_mul (D := D) (W := W) g))] with x hx
          rw [hx, Real.norm_eq_abs, sq_abs]
        rw [integral_congr_ae hae1]
        have hint1 : IntegrableOn (fun x ↦ W.a x * (rellichWeightQ D W x * g x) ^ 2) D.omega := by
          rw [← integrable_weightedMeasure_iff]
          exact (memLp_rellichWeightQ_mul (D := D) (W := W) g).integrable_sq.congr
            (Eventually.of_forall fun _ ↦ by simp)
        have hint2 : IntegrableOn (fun x ↦ B ^ 2 * (W.a x * ‖g x‖ ^ 2)) D.omega := by
          have hg0 : IntegrableOn (fun x ↦ W.a x * ‖g x‖ ^ 2) D.omega := by
            rw [← integrable_weightedMeasure_iff]
            exact (Lp.memLp g).integrable_sq.congr
              (Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])
          exact hg0.const_mul (B ^ 2)
        refine integral_mono_ae hint1 hint2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hx hx1
        have ha_nn : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
        have hq_le : (rellichWeightQ D W x) ^ 2 ≤ B ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_rellichWeightQ_le (W := W) ⟨hx, hx1⟩) 2
          rwa [sq_abs] at h1
        rw [Real.norm_eq_abs, sq_abs]
        calc
          W.a x * (rellichWeightQ D W x * g x) ^ 2
              = (rellichWeightQ D W x) ^ 2 * (W.a x * (g x) ^ 2) := by ring
          _ ≤ B ^ 2 * (W.a x * (g x) ^ 2) :=
              mul_le_mul_of_nonneg_right hq_le (mul_nonneg ha_nn (sq_nonneg _))
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hB_nn (norm_nonneg _)) hsq)

/-- Weighted Rellich quadratic form `∫_Ω [1 - (x - 1) a_x / a] a(x) u_x² dx` from `(4.1.2)`. -/
def rellichWeightedQuad (u : V1a0Energy V) : ℝ :=
  ⟪rellichWeightMulL D W (V1a0Energy.derivCLM V u), V1a0Energy.derivCLM V u⟫_ℝ

lemma continuous_rellichWeightedQuad : Continuous (rellichWeightedQuad V) := by
  unfold rellichWeightedQuad
  exact Continuous.inner
    ((rellichWeightMulL D W).continuous.comp (V1a0Energy.derivCLM V).continuous)
    (V1a0Energy.derivCLM V).continuous

lemma rellichWeightedQuad_eq_integral {V : V1a0Space D W} (u : V1a0Energy V) :
    rellichWeightedQuad V u =
      ∫ x in D.omega, rellichWeightQ D W x * (W.a x * (u.jet.deriv x) ^ 2) := by
  rw [rellichWeightedQuad, L2.inner_def, integral_weightedMeasure, V1a0Energy.derivCLM_apply]
  refine integral_congr_ae ?_
  filter_upwards [(restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
    (MemLp.coeFn_toLp (memLp_rellichWeightQ_mul (D := D) (W := W) u.jet.deriv))] with x hx
  dsimp only [rellichWeightMulL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [RCLike.inner_apply, conj_trivial, hx]
  ring

/-- Upper bound `(4.1.5.2)` (`main.tex:938`):
`∫_Ω [1 - (x - 1) a_x / a] a u_x² dx ≤ (1 + max{κ_{1,a} μ_{1,a}, κ_{2,a} μ_{2,a}}) ‖u‖²`. -/
theorem rellichWeightedQuad_le {V : V1a0Space D W} (u : V1a0Energy V) :
    rellichWeightedQuad V u ≤
      (1 + max (W.kappa1 * W.mu1) (W.kappa2 * W.mu2)) * ‖u‖ ^ 2 := by
  rw [rellichWeightedQuad_eq_integral, V1a0Energy.norm_sq_eq_integral, ← integral_const_mul]
  have hint_w : IntegrableOn (fun x ↦ W.a x * (u.jet.deriv x) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp u.jet.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_q : IntegrableOn (fun x ↦ rellichWeightQ D W x * (W.a x * (u.jet.deriv x) ^ 2))
      D.omega := by
    have h1 : Integrable (fun x ↦ ⟪(rellichWeightMulL D W u.jet.deriv) x, u.jet.deriv x⟫_ℝ)
        (weightedMeasure D W) := L2.integrable_inner _ _
    rw [integrable_weightedMeasure_iff] at h1
    refine h1.congr ?_
    filter_upwards [(restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
      (MemLp.coeFn_toLp (memLp_rellichWeightQ_mul (D := D) (W := W) u.jet.deriv))] with x hx
    dsimp only [rellichWeightMulL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [RCLike.inner_apply, conj_trivial, hx]
    ring
  refine integral_mono_ae hint_q (hint_w.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hx hx1
  have ha_nn : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (abs_rellichWeightQ_le (W := W) ⟨hx, hx1⟩))
    (mul_nonneg ha_nn (sq_nonneg _))


lemma integrableOn_rellichWeightQ_mul_deriv_sq (u : WeightedH1Jet D W) :
    IntegrableOn (fun x ↦ rellichWeightQ D W x * (W.a x * (u.deriv x) ^ 2)) D.omega := by
  have h1 : Integrable (fun x ↦ ⟪(rellichWeightMulL D W u.deriv) x, u.deriv x⟫_ℝ)
      (weightedMeasure D W) := L2.integrable_inner _ _
  rw [integrable_weightedMeasure_iff] at h1
  refine h1.congr ?_
  filter_upwards [(restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
    (MemLp.coeFn_toLp (memLp_rellichWeightQ_mul (D := D) (W := W) u.deriv))] with x hx
  dsimp only [rellichWeightMulL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [RCLike.inner_apply, conj_trivial, hx]
  ring

lemma integrableOn_abs_rellichWeightQ_mul_deriv_sq (u : WeightedH1Jet D W) :
    IntegrableOn (fun x ↦ |rellichWeightQ D W x * (W.a x * (u.deriv x) ^ 2)|) D.omega :=
  (integrableOn_rellichWeightQ_mul_deriv_sq u).norm.congr
    (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)

end RellichOperators

/-! ### Classical boundary traces & spatial Rellich identities `(4.1.4)` and `(4.1.5)` -/

section SpatialRellich

variable {D : SpatialDomain} {W : DegenerateWeight D} (V : V1a0Space D W)

/-- Classical left boundary normal derivative `u_x(c) = (a u_x)(c) / a(c)` on `D(\mathcal{A})`. -/
def domainTraceLeft (U : waveDomain V) : ℝ :=
  U.2.1.fluxCont D.c / W.a D.c

lemma domainTraceLeft_def (U : waveDomain V) :
    domainTraceLeft V U = U.2.1.fluxCont D.c / W.a D.c := by rfl

/-- Classical right boundary normal derivative `u_x(d) = (a u_x)(d) / a(d)` on `D(\mathcal{A})`. -/
def domainTraceRight (U : waveDomain V) : ℝ :=
  U.2.1.fluxCont D.d / W.a D.d

lemma domainTraceRight_def (U : waveDomain V) :
    domainTraceRight V U = U.2.1.fluxCont D.d / W.a D.d := by rfl

lemma domainTraceLeft_add (U Z : waveDomain V) :
    domainTraceLeft V (U + Z) = domainTraceLeft V U + domainTraceLeft V Z := by
  dsimp only [domainTraceLeft]
  have hjet : ((U + Z : waveDomain V) : StateSpace V).disp.jet =
      U.1.disp.jet + Z.1.disp.jet := by
    rw [Submodule.coe_add, StateSpace.disp_add, V1a0Energy.jet_add]
  rw [(U + Z).2.1.fluxCont_congr (U.2.1.add Z.2.1) hjet, HasW12Flux.fluxCont_add, add_div]

lemma domainTraceLeft_smul (c : ℝ) (U : waveDomain V) :
    domainTraceLeft V (c • U) = c * domainTraceLeft V U := by
  dsimp only [domainTraceLeft]
  have hjet : ((c • U : waveDomain V) : StateSpace V).disp.jet = c • U.1.disp.jet := by
    rw [Submodule.coe_smul, StateSpace.disp_smul, V1a0Energy.jet_smul]
  rw [(c • U).2.1.fluxCont_congr (U.2.1.smul c) hjet, HasW12Flux.fluxCont_smul, mul_div_assoc]

lemma domainTraceRight_add (U Z : waveDomain V) :
    domainTraceRight V (U + Z) = domainTraceRight V U + domainTraceRight V Z := by
  dsimp only [domainTraceRight]
  have hjet : ((U + Z : waveDomain V) : StateSpace V).disp.jet =
      U.1.disp.jet + Z.1.disp.jet := by
    rw [Submodule.coe_add, StateSpace.disp_add, V1a0Energy.jet_add]
  rw [(U + Z).2.1.fluxCont_congr (U.2.1.add Z.2.1) hjet, HasW12Flux.fluxCont_add, add_div]

lemma domainTraceRight_smul (c : ℝ) (U : waveDomain V) :
    domainTraceRight V (c • U) = c * domainTraceRight V U := by
  dsimp only [domainTraceRight]
  have hjet : ((c • U : waveDomain V) : StateSpace V).disp.jet = c • U.1.disp.jet := by
    rw [Submodule.coe_smul, StateSpace.disp_smul, V1a0Energy.jet_smul]
  rw [(c • U).2.1.fluxCont_congr (U.2.1.smul c) hjet, HasW12Flux.fluxCont_smul, mul_div_assoc]

/-- Along any classical orbit `t ↦ waveGroup V t U₀` (`U₀ ∈ D(\mathcal{A})`), the flux path
`t ↦ (hmem t).1.fluxW1p` is continuous into `W^{1,2}(Ω)`. -/
lemma continuous_fluxW1p_orbit (U₀ : (waveOperator V).domain) :
    let hmem := (isClassicalSolution_waveGroup V U₀).1
    Continuous (fun t : ℝ ↦ (hmem t).1.fluxW1p) := by
  dsimp only
  let hmem := (isClassicalSolution_waveGroup V U₀).1
  let F_orb : ℝ → W1p volume D.omegaOpens 2 := fun s ↦ (hmem s).1.fluxW1p
  change Continuous F_orb
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨M, hM_pos, hM_le⟩ := W.exists_upper_bound
  have hcont_U : Continuous (fun t : ℝ ↦ waveGroup V t (U₀ : StateSpace V)) :=
    (waveGroup V).continuous_orbit (U₀ : StateSpace V)
  have hcont_AU : Continuous (fun t : ℝ ↦ waveGroup V t (waveOperator V U₀)) :=
    (waveGroup V).continuous_orbit (waveOperator V U₀)
  have ht_val : Tendsto (fun t : ℝ ↦
      ‖W1p.value (F_orb t) - W1p.value (F_orb t₀)‖) (𝓝 t₀) (𝓝 0) := by
    have hnorm_le : ∀ t : ℝ,
        ‖W1p.value (F_orb t) - W1p.value (F_orb t₀)‖ ≤
          Real.sqrt M * ‖waveGroup V t (U₀ : StateSpace V) -
            waveGroup V t₀ (U₀ : StateSpace V)‖ := fun t ↦ by
      let D_disp := (waveGroup V t (U₀ : StateSpace V) - waveGroup V t₀ (U₀ : StateSpace V)).disp
      have hval_ae : ((W1p.value (F_orb t) - W1p.value (F_orb t₀) :
          Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ))) : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
          fun x ↦ W.a x * D_disp.jet.deriv x := by
        have h1 : (W1p.value (F_orb t) : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            fun x ↦ W.a x * (waveGroup V t (U₀ : StateSpace V)).disp.jet.deriv x :=
          (hmem t).1.fluxW1p_value_ae
        have h2 : (W1p.value (F_orb t₀) : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            fun x ↦ W.a x * (waveGroup V t₀ (U₀ : StateSpace V)).disp.jet.deriv x :=
          (hmem t₀).1.fluxW1p_value_ae
        have h3 : (D_disp.jet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            (waveGroup V t (U₀ : StateSpace V)).disp.jet.deriv -
              (waveGroup V t₀ (U₀ : StateSpace V)).disp.jet.deriv := by
          have hd : D_disp.jet = (waveGroup V t (U₀ : StateSpace V)).disp.jet -
              (waveGroup V t₀ (U₀ : StateSpace V)).disp.jet := by
            dsimp only [D_disp]; rw [StateSpace.disp_sub, V1a0Energy.jet_sub]
          rw [hd, WeightedH1Jet.deriv_sub]
          exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le (Lp.coeFn_sub _ _)
        filter_upwards [Lp.coeFn_sub (W1p.value (F_orb t)) (W1p.value (F_orb t₀)),
          h1, h2, h3] with x hx hxt hxt0 hxd
        dsimp only [Pi.sub_apply] at hx hxt hxt0 hxd ⊢
        rw [hx, hxt, hxt0, hxd]
        ring
      have hsq : ‖W1p.value (F_orb t) - W1p.value (F_orb t₀)‖ ^ 2 ≤
          (Real.sqrt M * ‖waveGroup V t (U₀ : StateSpace V) -
            waveGroup V t₀ (U₀ : StateSpace V)‖) ^ 2 := by
        rw [← Lp.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt hM_pos.le]
        have hae_sq : (fun x ↦ ‖((W1p.value (F_orb t) - W1p.value (F_orb t₀) :
            Lp ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ))) : ℝ → ℝ) x‖ ^ 2) =ᵐ[
            volume.restrict D.omega] fun x ↦ (W.a x) ^ 2 * (D_disp.jet.deriv x) ^ 2 := by
          filter_upwards [hval_ae] with x hx
          rw [hx, Real.norm_eq_abs, sq_abs]
          ring
        change ∫ x in D.omega, _ ≤ _
        rw [integral_congr_ae hae_sq]
        have hint_w : IntegrableOn (fun x ↦ W.a x * (D_disp.jet.deriv x) ^ 2) D.omega := by
          rw [← integrable_weightedMeasure_iff]
          exact (Lp.memLp D_disp.jet.deriv).integrable_sq.congr
            (Eventually.of_forall fun _ ↦ by simp)
        have hint1 : IntegrableOn (fun x ↦ (W.a x) ^ 2 * (D_disp.jet.deriv x) ^ 2) D.omega := by
          refine (hint_w.const_mul M).mono' ?_ ?_
          · exact (((W.a_continuousOn.mono Ioo_subset_Icc_self).pow 2).aestronglyMeasurable
              measurableSet_Ioo).mul (((Lp.memLp D_disp.jet.deriv).aestronglyMeasurable.mono_ac
                (restrict_omega_absolutelyContinuous_weightedMeasure D W)).pow 2)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            have ha_nn : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            calc
              (W.a x) ^ 2 * (D_disp.jet.deriv x) ^ 2
                  = W.a x * (W.a x * (D_disp.jet.deriv x) ^ 2) := by ring
              _ ≤ M * (W.a x * (D_disp.jet.deriv x) ^ 2) :=
                  mul_le_mul_of_nonneg_right (hM_le x (Ioo_subset_Icc_self hx))
                    (mul_nonneg ha_nn (sq_nonneg _))
        have hle_M : ∫ x in D.omega, (W.a x) ^ 2 * (D_disp.jet.deriv x) ^ 2 ≤
            M * ∫ x in D.omega, W.a x * (D_disp.jet.deriv x) ^ 2 := by
          rw [← integral_const_mul]
          refine integral_mono_ae hint1 (hint_w.const_mul M) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          have ha_nn : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
          calc
            (W.a x) ^ 2 * (D_disp.jet.deriv x) ^ 2
                = W.a x * (W.a x * (D_disp.jet.deriv x) ^ 2) := by ring
            _ ≤ M * (W.a x * (D_disp.jet.deriv x) ^ 2) :=
                mul_le_mul_of_nonneg_right (hM_le x (Ioo_subset_Icc_self hx))
                  (mul_nonneg ha_nn (sq_nonneg _))
        rw [← V1a0Energy.norm_sq_eq_integral] at hle_M
        have hd_le : ‖D_disp‖ ^ 2 ≤
            ‖waveGroup V t (U₀ : StateSpace V) - waveGroup V t₀ (U₀ : StateSpace V)‖ ^ 2 := by
          rw [StateSpace.norm_sq_eq]
          linarith [sq_nonneg ‖(waveGroup V t (U₀ : StateSpace V) -
            waveGroup V t₀ (U₀ : StateSpace V)).vel‖]
        exact hle_M.trans (mul_le_mul_of_nonneg_left hd_le hM_pos.le)
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
    have ht0 : Tendsto (fun t : ℝ ↦ Real.sqrt M *
        ‖waveGroup V t (U₀ : StateSpace V) - waveGroup V t₀ (U₀ : StateSpace V)‖) (𝓝 t₀) (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.1 hcont_U.continuousAt).const_mul (Real.sqrt M)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun _ ↦ norm_nonneg _) hnorm_le
  have ht_grad : Tendsto (fun t : ℝ ↦
      ‖W1p.gradient (F_orb t) - W1p.gradient (F_orb t₀)‖) (𝓝 t₀) (𝓝 0) := by
    have hgrad_eq : ∀ t : ℝ, W1p.gradient (F_orb t) =
        (waveGroup V t (waveOperator V U₀)).vel := fun t ↦ by
      have hgen := waveOperator_waveGroup_eq V U₀ t
      rw [waveOperator_apply] at hgen
      have hvel := congrArg StateSpace.vel hgen
      rw [StateSpace.vel_mk, HasW12Flux.fluxDeriv_def] at hvel
      have hcongr := (hmem t).1.fluxW1p_congr (waveGroup_mem_waveDomain V U₀ t).1 rfl
      dsimp only [F_orb]
      rw [hcongr]
      exact hvel
    have hnorm_eq : ∀ t : ℝ, ‖W1p.gradient (F_orb t) - W1p.gradient (F_orb t₀)‖ =
        ‖(waveGroup V t (waveOperator V U₀)).vel -
          (waveGroup V t₀ (waveOperator V U₀)).vel‖ := fun t ↦ by
      rw [hgrad_eq t, hgrad_eq t₀]
      rfl
    simp_rw [hnorm_eq]
    simpa only [Function.comp_def, StateSpace.velL_apply] using
      tendsto_iff_norm_sub_tendsto_zero.1
        (((StateSpace.velL V).continuous.comp hcont_AU).continuousAt (x := t₀))
  have ht_sum : Tendsto (fun t : ℝ ↦
      ‖W1p.value (F_orb t) - W1p.value (F_orb t₀)‖ +
        ‖W1p.gradient (F_orb t) - W1p.gradient (F_orb t₀)‖) (𝓝 t₀) (𝓝 0) := by
    simpa only [add_zero] using ht_val.add ht_grad
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_sum
    (fun _ ↦ norm_nonneg _) fun t ↦ ?_
  have hle := W1p.norm_le_norm_value_add_norm_gradient (F_orb t - F_orb t₀)
  rwa [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, W1p.gradient_sub] at hle

lemma continuous_domainTraceLeft_orbit (U₀ : (waveOperator V).domain) :
    let hmem := (isClassicalSolution_waveGroup V U₀).1
    Continuous (fun t : ℝ ↦ domainTraceLeft V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) := by
  dsimp only
  have hcF := continuous_fluxW1p_orbit V U₀
  have hcRep : Continuous (fun F : W1p volume D.omegaOpens 2 ↦
      W1p.intervalRepresentativeL D.c_lt_d F ⟨D.c, left_mem_Icc.2 D.c_le_d⟩ / W.a D.c) :=
    ((ContinuousMap.evalCLM ℝ (⟨D.c, left_mem_Icc.2 D.c_le_d⟩ : Icc D.c D.d)).continuous.comp
      (W1p.intervalRepresentativeL D.c_lt_d).continuous).div_const (W.a D.c)
  refine (hcRep.comp hcF).congr fun t ↦ ?_
  dsimp only [Function.comp_apply, domainTraceLeft]
  rw [HasW12Flux.fluxCont_def, projIcc_of_mem D.c_le_d (left_mem_Icc.2 D.c_le_d)]

lemma continuous_domainTraceRight_orbit (U₀ : (waveOperator V).domain) :
    let hmem := (isClassicalSolution_waveGroup V U₀).1
    Continuous (fun t : ℝ ↦ domainTraceRight V ⟨waveGroup V t (U₀ : StateSpace V), hmem t⟩) := by
  dsimp only
  have hcF := continuous_fluxW1p_orbit V U₀
  have hcRep : Continuous (fun F : W1p volume D.omegaOpens 2 ↦
      W1p.intervalRepresentativeL D.c_lt_d F ⟨D.d, right_mem_Icc.2 D.c_le_d⟩ / W.a D.d) :=
    ((ContinuousMap.evalCLM ℝ (⟨D.d, right_mem_Icc.2 D.c_le_d⟩ : Icc D.c D.d)).continuous.comp
      (W1p.intervalRepresentativeL D.c_lt_d).continuous).div_const (W.a D.d)
  refine (hcRep.comp hcF).congr fun t ↦ ?_
  dsimp only [Function.comp_apply, domainTraceRight]
  rw [HasW12Flux.fluxCont_def, projIcc_of_mem D.c_le_d (right_mem_Icc.2 D.c_le_d)]

/-- Spatial Rellich identity `(4.1.4)` (`main.tex:909-915`): for every `v ∈ V¹_{a,0}(Ω)`,
`2 ⟪(x - 1) v_x, v⟫_{L²(Ω)} = -‖v‖_{L²(Ω)}²`. -/
theorem two_mul_inner_rellichMulCLM_valueCLM (v : V1a0Energy V) :
    2 * ⟪rellichMulCLM V v, V1a0Energy.valueCLM V v⟫_ℝ = -‖V1a0Energy.valueCLM V v‖ ^ 2 := by
  let vW := v.toW1a
  have hint_v2 : IntegrableOn (fun x ↦ (v.jet.value x) ^ 2) D.omega :=
    (Lp.memLp v.jet.value).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  have hint_prod :
      IntegrableOn (fun x ↦ 2 * ((x - 1) * v.jet.deriv x * v.jet.value x)) D.omega := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (rellichMulCLM V v) (V1a0Energy.valueCLM V v)
    refine (h1.const_mul 2).congr ?_
    filter_upwards [rellichMulCLM_ae v] with x hx
    rw [V1a0Energy.valueCLM_apply, RCLike.inner_apply, conj_trivial, hx]
    ring
  let b : ℕ → ℝ := fun n ↦ 1 - (1 - D.c) / ((n : ℝ) + 2)
  let a : ℕ → ℝ := fun n ↦ 1 + (D.d - 1) / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, b n ∈ Ioo D.c 1 := fun n ↦ by
    have hpos : 0 < (1 - D.c) / ((n : ℝ) + 2) := div_pos (sub_pos.2 D.hc_lt_one) (by positivity)
    have hle : (1 - D.c) / ((n : ℝ) + 2) ≤ (1 - D.c) / 2 :=
      div_le_div_of_nonneg_left (sub_pos.2 D.hc_lt_one).le zero_lt_two
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have ha_mem : ∀ n : ℕ, a n ∈ Ioo 1 D.d := fun n ↦ by
    have hpos : 0 < (D.d - 1) / ((n : ℝ) + 2) := div_pos (sub_pos.2 D.one_lt_hd) (by positivity)
    have hle : (D.d - 1) / ((n : ℝ) + 2) ≤ (D.d - 1) / 2 :=
      div_le_div_of_nonneg_left (sub_pos.2 D.one_lt_hd).le zero_lt_two
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hb_tend : Tendsto b atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (hb_mem n).2)
    have h0 : Tendsto (fun n : ℕ ↦ (1 - D.c) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have ha_tend : Tendsto a atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (ha_mem n).1)
    have h0 : Tendsto (fun n : ℕ ↦ (D.d - 1) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hftcL : ∀ n : ℕ,
      (∫ s in Ioo D.c (b n), 2 * ((s - 1) * v.jet.deriv s * v.jet.value s)) +
        (∫ s in Ioo D.c (b n), (v.jet.value s) ^ 2) =
          (b n - 1) * (leftRep D W vW (b n)) ^ 2 := fun n ↦ by
    have hbn := hb_mem n
    have hac_u := leftRep_absolutelyContinuousOnInterval D W le_rfl hbn.1.le hbn.2 vW
    have hac_lin : AbsolutelyContinuousOnInterval (fun s ↦ s - 1) D.c (b n) :=
      (LipschitzWith.id.sub (LipschitzWith.const 1)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hac_p : AbsolutelyContinuousOnInterval (fun s ↦ (s - 1) * (leftRep D W vW s) ^ 2)
        D.c (b n) :=
      hac_lin.mul ((hac_u.mul hac_u).congr fun s _ ↦ (sq (leftRep D W vW s)).symm)
    have hae_u := ae_hasDerivAt_leftRep D W le_rfl hbn.1 hbn.2 vW
    have hvW_der : (vW : WeightedH1Jet D W).deriv = v.jet.deriv := by
      dsimp only [vW]; rw [V1a0Energy.toW1a_def]
    rw [hvW_der] at hae_u
    have hae_p : ∀ᵐ s, s ∈ uIoc D.c (b n) →
        HasDerivAt (fun t ↦ (t - 1) * (leftRep D W vW t) ^ 2)
          ((leftRep D W vW s) ^ 2 + 2 * ((s - 1) * v.jet.deriv s * leftRep D W vW s)) s := by
      filter_upwards [hae_u] with s hs hmem
      have hd_sq : HasDerivAt (fun t ↦ (leftRep D W vW t) ^ 2)
          (2 * leftRep D W vW s * v.jet.deriv s) s :=
        (((hs hmem).mul (hs hmem)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by
            dsimp only [Pi.mul_apply]; exact sq (leftRep D W vW t))).congr_deriv (by ring)
      exact (((hasDerivAt_id s).sub_const 1).mul hd_sq).congr_deriv (by dsimp only [id_eq]; ring)
    have h := hac_p.integral_eq_sub_of_ae_hasDerivAt hae_p
    rw [leftRep_c, V1a0Energy.traceLeft_eq_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
      intervalIntegral.integral_of_le hbn.1.le, integral_Ioc_eq_integral_Ioo] at h
    have hsub : Ioo D.c (b n) ⊆ D.omega := Ioo_subset_Ioo_right (hbn.2.le.trans D.one_lt_hd.le)
    have hae_rep := (leftRep_ae_eq_value D W vW).filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hbn.2.le) le_rfl))
    have hc_sum : ∫ s in Ioo D.c (b n),
        ((leftRep D W vW s) ^ 2 + 2 * ((s - 1) * v.jet.deriv s * leftRep D W vW s)) =
        (∫ s in Ioo D.c (b n), (v.jet.value s) ^ 2) +
          ∫ s in Ioo D.c (b n), 2 * ((s - 1) * v.jet.deriv s * v.jet.value s) := by
      rw [← integral_add (hint_v2.mono_set hsub) (hint_prod.mono_set hsub)]
      have hvW_val : (vW : WeightedH1Jet D W).value = v.jet.value := by
        dsimp only [vW]; rw [V1a0Energy.toW1a_def]
      refine integral_congr_ae (hae_rep.mono fun s hs ↦ ?_)
      dsimp only [Pi.add_apply] at hs ⊢
      rw [hs, hvW_val]
    linarith
  have hftcR : ∀ n : ℕ,
      (∫ s in Ioo (a n) D.d, 2 * ((s - 1) * v.jet.deriv s * v.jet.value s)) +
        (∫ s in Ioo (a n) D.d, (v.jet.value s) ^ 2) =
          -((a n - 1) * (rightRep D W vW (a n)) ^ 2) := fun n ↦ by
    have han := ha_mem n
    have hac_u := rightRep_absolutelyContinuousOnInterval D W han.1 han.2.le le_rfl vW
    have hac_lin : AbsolutelyContinuousOnInterval (fun s ↦ s - 1) (a n) D.d :=
      (LipschitzWith.id.sub (LipschitzWith.const 1)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hac_p : AbsolutelyContinuousOnInterval (fun s ↦ (s - 1) * (rightRep D W vW s) ^ 2)
        (a n) D.d :=
      hac_lin.mul ((hac_u.mul hac_u).congr fun s _ ↦ (sq (rightRep D W vW s)).symm)
    have hae_u := ae_hasDerivAt_rightRep D W han.1 han.2 le_rfl vW
    have hvW_der : (vW : WeightedH1Jet D W).deriv = v.jet.deriv := by
      dsimp only [vW]; rw [V1a0Energy.toW1a_def]
    rw [hvW_der] at hae_u
    have hae_p : ∀ᵐ s, s ∈ uIoc (a n) D.d →
        HasDerivAt (fun t ↦ (t - 1) * (rightRep D W vW t) ^ 2)
          ((rightRep D W vW s) ^ 2 + 2 * ((s - 1) * v.jet.deriv s * rightRep D W vW s)) s := by
      filter_upwards [hae_u] with s hs hmem
      have hd_sq : HasDerivAt (fun t ↦ (rightRep D W vW t) ^ 2)
          (2 * rightRep D W vW s * v.jet.deriv s) s :=
        (((hs hmem).mul (hs hmem)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by
            dsimp only [Pi.mul_apply]; exact sq (rightRep D W vW t))).congr_deriv (by ring)
      exact (((hasDerivAt_id s).sub_const 1).mul hd_sq).congr_deriv (by dsimp only [id_eq]; ring)
    have h := hac_p.integral_eq_sub_of_ae_hasDerivAt hae_p
    rw [rightRep_d, V1a0Energy.traceRight_eq_zero, zero_pow two_ne_zero, mul_zero, zero_sub,
      intervalIntegral.integral_of_le han.2.le, integral_Ioc_eq_integral_Ioo] at h
    have hsub : Ioo (a n) D.d ⊆ D.omega := Ioo_subset_Ioo_left (D.hc_lt_one.le.trans han.1.le)
    have hae_rep := (rightRep_ae_eq_value D W vW).filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left han.1.le) le_rfl))
    have hc_sum : ∫ s in Ioo (a n) D.d,
        ((rightRep D W vW s) ^ 2 + 2 * ((s - 1) * v.jet.deriv s * rightRep D W vW s)) =
        (∫ s in Ioo (a n) D.d, (v.jet.value s) ^ 2) +
          ∫ s in Ioo (a n) D.d, 2 * ((s - 1) * v.jet.deriv s * v.jet.value s) := by
      rw [← integral_add (hint_v2.mono_set hsub) (hint_prod.mono_set hsub)]
      have hvW_val : (vW : WeightedH1Jet D W).value = v.jet.value := by
        dsimp only [vW]; rw [V1a0Energy.toW1a_def]
      refine integral_congr_ae (hae_rep.mono fun s hs ↦ ?_)
      dsimp only [Pi.add_apply] at hs ⊢
      rw [hs, hvW_val]
    linarith
  obtain ⟨hlimL0, hlimR0⟩ :=
    tendsto_abs_sub_one_mul_rep_sq_at_one (V1aSpace.ofW1a D W) v.jet_mem_w1a
  have htR_end : Tendsto (fun n ↦ (b n - 1) * (leftRep D W vW (b n)) ^ 2 -
      (a n - 1) * (rightRep D W vW (a n)) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (b n - 1) * (leftRep D W vW (b n)) ^ 2) atTop (𝓝 0) := by
      have hneg := (hlimL0.comp hb_tend).neg
      rw [neg_zero] at hneg
      refine hneg.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, vW]
      rw [V1a0Energy.toW1a_def, abs_of_neg (sub_neg.2 (hb_mem n).2)]; ring
    have h2 : Tendsto (fun n ↦ (a n - 1) * (rightRep D W vW (a n)) ^ 2) atTop (𝓝 0) := by
      refine (hlimR0.comp ha_tend).congr fun n ↦ ?_
      dsimp only [Function.comp_apply, vW]
      rw [V1a0Energy.toW1a_def, abs_of_pos (sub_pos.2 (ha_mem n).1)]
    simpa only [sub_zero] using h1.sub h2
  -- Monotone / dominated convergence of `Ioo D.c (b n) ∪ Ioo (a n) D.d` to `D.omega`
  let S_n : ℕ → Set ℝ := fun n ↦ Ioo D.c (b n) ∪ Ioo (a n) D.d
  have hdisj : ∀ n : ℕ, Disjoint (Ioo D.c (b n)) (Ioo (a n) D.d) := fun n ↦
    Set.disjoint_left.2 fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1, (hb_mem n).2, (ha_mem n).1]
  have hInt_all : IntegrableOn (fun s ↦ 2 * ((s - 1) * v.jet.deriv s * v.jet.value s) +
      (v.jet.value s) ^ 2) D.omega := hint_prod.add hint_v2
  have htLHS : Tendsto (fun n ↦ ∫ s in S_n n,
      (2 * ((s - 1) * v.jet.deriv s * v.jet.value s) + (v.jet.value s) ^ 2))
      atTop (𝓝 (∫ s in D.omega,
        (2 * ((s - 1) * v.jet.deriv s * v.jet.value s) + (v.jet.value s) ^ 2))) := by
    have hmOm : MeasurableSet D.omega := by rw [SpatialDomain.omega_def]; exact measurableSet_Ioo
    have hmS : ∀ n : ℕ, MeasurableSet (S_n n) := fun _ ↦ measurableSet_Ioo.union measurableSet_Ioo
    have hsubS : ∀ n : ℕ, S_n n ⊆ D.omega := fun n ↦ union_subset
      (Ioo_subset_Ioo_right ((hb_mem n).2.le.trans D.one_lt_hd.le))
      (Ioo_subset_Ioo_left (D.hc_lt_one.le.trans (ha_mem n).1.le))
    simp_rw [← integral_indicator (hmS _), ← integral_indicator hmOm]
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ ‖D.omega.indicator (fun t ↦ 2 * ((t - 1) * v.jet.deriv t * v.jet.value t) +
        (v.jet.value t) ^ 2) s‖)
      (fun n ↦ ((integrable_indicator_iff (hmS n)).2 (hInt_all.mono_set (hsubS n)))
        |>.aestronglyMeasurable)
      (((integrable_indicator_iff hmOm).2 hInt_all).norm)
      (fun n ↦ Eventually.of_forall fun s ↦ ?_) ?_
    · by_cases hs : s ∈ S_n n
      · rw [indicator_of_mem hs, indicator_of_mem (hsubS n hs)]
      · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _
    · filter_upwards [volume.ae_ne (1 : ℝ)] with s hs1
      by_cases hs_om : s ∈ D.omega
      · rw [indicator_of_mem hs_om]
        rcases lt_or_gt_of_ne hs1 with hlt | hgt
        · have hev : ∀ᶠ n in atTop, s < b n :=
            (hb_tend.mono_right nhdsWithin_le_nhds).eventually (lt_mem_nhds hlt)
          exact tendsto_const_nhds.congr' (hev.mono fun n hsb ↦
            (indicator_of_mem (s := S_n n) (Or.inl ⟨hs_om.1, hsb⟩) _).symm)
        · have hev : ∀ᶠ n in atTop, a n < s :=
            (ha_tend.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hgt)
          exact tendsto_const_nhds.congr' (hev.mono fun n has ↦
            (indicator_of_mem (s := S_n n) (Or.inr ⟨has, hs_om.2⟩) _).symm)
      · rw [indicator_of_notMem hs_om]
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
          (indicator_of_notMem (s := S_n n) (fun hs ↦ hs_om (hsubS n hs)) _).symm)
  have heq_seq : ∀ n : ℕ, ∫ s in S_n n,
      (2 * ((s - 1) * v.jet.deriv s * v.jet.value s) + (v.jet.value s) ^ 2) =
      (b n - 1) * (leftRep D W vW (b n)) ^ 2 - (a n - 1) * (rightRep D W vW (a n)) ^ 2 :=
    fun n ↦ by
      have hsubL : Ioo D.c (b n) ⊆ D.omega :=
        Ioo_subset_Ioo_right ((hb_mem n).2.le.trans D.one_lt_hd.le)
      have hsubR : Ioo (a n) D.d ⊆ D.omega :=
        Ioo_subset_Ioo_left (D.hc_lt_one.le.trans (ha_mem n).1.le)
      rw [setIntegral_union (hdisj n) measurableSet_Ioo (hInt_all.mono_set hsubL)
        (hInt_all.mono_set hsubR),
        integral_add (hint_prod.mono_set hsubL) (hint_v2.mono_set hsubL),
        integral_add (hint_prod.mono_set hsubR) (hint_v2.mono_set hsubR)]
      linarith [hftcL n, hftcR n]
  have hzero_sum : ∫ s in D.omega,
      (2 * ((s - 1) * v.jet.deriv s * v.jet.value s) + (v.jet.value s) ^ 2) = 0 :=
    tendsto_nhds_unique htLHS (htR_end.congr fun n ↦ (heq_seq n).symm)
  rw [integral_add hint_prod hint_v2] at hzero_sum
  have h1 : 2 * ⟪rellichMulCLM V v, V1a0Energy.valueCLM V v⟫_ℝ =
      ∫ s in D.omega, 2 * ((s - 1) * v.jet.deriv s * v.jet.value s) := by
    rw [L2.inner_def, ← integral_const_mul, V1a0Energy.valueCLM_apply]
    refine integral_congr_ae ((rellichMulCLM_ae v).mono fun s hs ↦ ?_)
    dsimp only at hs ⊢
    rw [RCLike.inner_apply, conj_trivial, hs]; ring
  have h2 : ‖V1a0Energy.valueCLM V v‖ ^ 2 = ∫ s in D.omega, (v.jet.value s) ^ 2 := by
    rw [V1a0Energy.valueCLM_apply, WeightedH1Jet.norm_value_sq_eq_integral]
  linarith

/-- Spatial Rellich identity `(4.1.5)` (`main.tex:917-926`): for every `U ∈ D(\mathcal{A})`,
`2 ⟪(x - 1) u_x, (a u_x)_x⟫_{L²(Ω)} + ∫_Ω [1 - (x - 1) a_x / a] a u_x² dx =
  (1 - c) a(c) u_x(c)² + (d - 1) a(d) u_x(d)²`. -/
theorem two_mul_inner_rellichMulCLM_fluxDeriv (U : waveDomain V) :
    2 * ⟪rellichMulCLM V U.1.disp, U.2.1.fluxDeriv⟫_ℝ + rellichWeightedQuad V U.1.disp =
      (1 - D.c) * W.a D.c * (domainTraceLeft V U) ^ 2 +
        (D.d - 1) * W.a D.d * (domainTraceRight V U) ^ 2 := by
  let u := U.1.disp
  let hu := U.2.1
  let F : ℝ → ℝ := fun s ↦ (s - 1) * (hu.fluxCont s) ^ 2 / W.a s
  let G : ℝ → ℝ := fun s ↦ 2 * ((s - 1) * u.jet.deriv s * hu.fluxDeriv s) +
    rellichWeightQ D W s * (W.a s * (u.jet.deriv s) ^ 2)
  have hint_prod :
      IntegrableOn (fun s ↦ 2 * ((s - 1) * u.jet.deriv s * hu.fluxDeriv s)) D.omega := by
    have h1 := L2.integrable_inner (𝕜 := ℝ) (rellichMulCLM V u) hu.fluxDeriv
    refine (h1.const_mul 2).congr ?_
    filter_upwards [rellichMulCLM_ae u] with s hs
    rw [RCLike.inner_apply, conj_trivial, hs]
    ring
  have hint_q : IntegrableOn (fun s ↦ rellichWeightQ D W s * (W.a s * (u.jet.deriv s) ^ 2))
      D.omega := by
    have h1 : Integrable (fun s ↦ ⟪(rellichWeightMulL D W u.jet.deriv) s, u.jet.deriv s⟫_ℝ)
        (weightedMeasure D W) := L2.integrable_inner _ _
    rw [integrable_weightedMeasure_iff] at h1
    refine h1.congr ?_
    filter_upwards [(restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
      (MemLp.coeFn_toLp (memLp_rellichWeightQ_mul (D := D) (W := W) u.jet.deriv))] with s hs
    dsimp only [rellichWeightMulL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [RCLike.inner_apply, conj_trivial, hs]
    ring
  have hInt_G : IntegrableOn G D.omega := hint_prod.add hint_q
  let b : ℕ → ℝ := fun n ↦ 1 - (1 - D.c) / ((n : ℝ) + 2)
  let a : ℕ → ℝ := fun n ↦ 1 + (D.d - 1) / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, b n ∈ Ioo D.c 1 := fun n ↦ by
    have hpos : 0 < (1 - D.c) / ((n : ℝ) + 2) := div_pos (sub_pos.2 D.hc_lt_one) (by positivity)
    have hle : (1 - D.c) / ((n : ℝ) + 2) ≤ (1 - D.c) / 2 :=
      div_le_div_of_nonneg_left (sub_pos.2 D.hc_lt_one).le zero_lt_two
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have ha_mem : ∀ n : ℕ, a n ∈ Ioo 1 D.d := fun n ↦ by
    have hpos : 0 < (D.d - 1) / ((n : ℝ) + 2) := div_pos (sub_pos.2 D.one_lt_hd) (by positivity)
    have hle : (D.d - 1) / ((n : ℝ) + 2) ≤ (D.d - 1) / 2 :=
      div_le_div_of_nonneg_left (sub_pos.2 D.one_lt_hd).le zero_lt_two
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hb_tend : Tendsto b atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (hb_mem n).2)
    have h0 : Tendsto (fun n : ℕ ↦ (1 - D.c) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have ha_tend : Tendsto a atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (ha_mem n).1)
    have h0 : Tendsto (fun n : ℕ ↦ (D.d - 1) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hftcL : ∀ n : ℕ, ∫ s in Ioo D.c (b n), G s = F (b n) - F D.c := fun n ↦ by
    have hbn := hb_mem n
    let q : ℝ → ℝ := fun s ↦ (s - 1) / W.a s
    let q' : ℝ → ℝ := fun s ↦ (W.a s - (s - 1) * weightDeriv D W.a s) / (W.a s) ^ 2
    have hsub1 : Icc D.c (b n) ⊆ D.omega1 := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hbn.2⟩
    have hq'_cont : ContinuousOn q' (Icc D.c (b n)) := by
      refine ((W.a_continuousOn.mono (hsub1.trans D.omega1_subset_omegaClosure)).sub
        ((continuousOn_id.sub continuousOn_const).mul
          (W.continuousOn_weightDeriv_left.mono hsub1))).div
        ((W.a_continuousOn.mono (hsub1.trans D.omega1_subset_omegaClosure)).pow 2) fun s hs ↦ ?_
      exact pow_ne_zero 2 (W.a_pos s (D.omega1_subset_omegaClosure (hsub1 hs))
        (hsub1 hs).2.ne).ne'
    have hq_deriv_oo : ∀ s ∈ Ioo D.c (b n), HasDerivAt q (q' s) s := fun s hs ↦ by
      have hs_oo : s ∈ Ioo D.c 1 := ⟨hs.1, hs.2.trans hbn.2⟩
      have ha_ne : W.a s ≠ 0 :=
        (W.a_pos s ⟨hs_oo.1.le, hs_oo.2.le.trans D.one_lt_hd.le⟩ hs_oo.2.ne).ne'
      have hd := ((hasDerivAt_id s).sub_const 1).div (W.hasDerivAt_left hs_oo) ha_ne
      exact hd.congr_deriv (by dsimp [q']; rw [W.weightDeriv_eq_deriv_left hs_oo]; ring)
    have hq_cont : ContinuousOn q (Icc D.c (b n)) :=
      (continuousOn_id.sub continuousOn_const).div
        (W.a_continuousOn.mono (hsub1.trans D.omega1_subset_omegaClosure)) fun s hs ↦
          (W.a_pos s (D.omega1_subset_omegaClosure (hsub1 hs)) (hsub1 hs).2.ne).ne'
    have hq_ac : AbsolutelyContinuousOnInterval q D.c (b n) := by
      have hq_eq : ∀ s ∈ Icc D.c (b n), q s = q D.c + ∫ r in D.c..s, q' r := fun s hs ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
          (hq_cont.mono (Icc_subset_Icc_right hs.2))
          (fun t ht ↦ hq_deriv_oo t ⟨ht.1, ht.2.trans_le hs.2⟩)
          ((hq'_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
        linarith
      have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ q D.c) D.c (b n) :=
        (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
      have hprim : AbsolutelyContinuousOnInterval (fun s ↦ ∫ r in D.c..s, q' r) D.c (b n) :=
        (hq'_cont.intervalIntegrable_of_Icc hbn.1.le)
          |>.absolutelyContinuousOnInterval_intervalIntegral'
            (by rw [uIcc_of_le hbn.1.le]; exact left_mem_Icc.2 hbn.1.le)
      refine (hconst.add hprim).congr fun s hs ↦ ?_
      rw [uIcc_of_le hbn.1.le] at hs
      exact (hq_eq s hs).symm
    have hflux_ac : AbsolutelyContinuousOnInterval hu.fluxCont D.c (b n) :=
      hu.absolutelyContinuousOnInterval_fluxCont.mono (by
        rw [uIcc_of_le hbn.1.le, uIcc_of_le D.c_le_d]
        exact Icc_subset_Icc_right (hbn.2.le.trans D.one_lt_hd.le))
    have hF_ac : AbsolutelyContinuousOnInterval F D.c (b n) :=
      (hq_ac.mul ((hflux_ac.mul hflux_ac).congr fun s _ ↦ (sq (hu.fluxCont s)).symm)).congr
        fun s _ ↦ by dsimp only [Pi.mul_apply, F, q]; ring
    let dF : ℝ → ℝ := fun s ↦ q' s * (hu.fluxCont s) ^ 2 +
      2 * q s * hu.fluxCont s * hu.fluxDeriv s
    have hae_F : ∀ᵐ s, s ∈ uIoc D.c (b n) → HasDerivAt F (dF s) s := by
      filter_upwards [hu.ae_hasDerivAt_fluxCont, volume.ae_ne (b n)] with s hs hs_ne hmem
      rw [uIoc_of_le hbn.1.le] at hmem
      have hs_oo : s ∈ Ioo D.c (b n) := ⟨hmem.1, lt_of_le_of_ne hmem.2 hs_ne⟩
      have hmem_cd : s ∈ uIoc D.c D.d := by
        rw [uIoc_of_le D.c_le_d]
        exact ⟨hmem.1, hmem.2.trans (hbn.2.le.trans D.one_lt_hd.le)⟩
      have hd_sq : HasDerivAt (fun t ↦ (hu.fluxCont t) ^ 2)
          (2 * hu.fluxCont s * hu.fluxDeriv s) s :=
        (((hs hmem_cd).mul (hs hmem_cd)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by
            dsimp only [Pi.mul_apply]; exact sq (hu.fluxCont t))).congr_deriv (by ring)
      exact (((hq_deriv_oo s hs_oo).mul hd_sq).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply, F, q]; ring)).congr_deriv
          (by dsimp [dF]; ring)
    have h := hF_ac.integral_eq_sub_of_ae_hasDerivAt hae_F
    rw [intervalIntegral.integral_of_le hbn.1.le, integral_Ioc_eq_integral_Ioo] at h
    rw [← h]
    have hsub_om : Ioo D.c (b n) ⊆ D.omega :=
      Ioo_subset_Ioo_right (hbn.2.le.trans D.one_lt_hd.le)
    refine integral_congr_ae ?_
    filter_upwards [hu.fluxCont_ae_eq.filter_mono (ae_mono (Measure.restrict_mono hsub_om le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with s hfs hs
    have ha_ne : W.a s ≠ 0 :=
      (W.a_pos s ⟨hs.1.le, (hs.2.trans hbn.2).le.trans D.one_lt_hd.le⟩ (hs.2.trans hbn.2).ne).ne'
    dsimp only [G, dF, q, q', rellichWeightQ]
    rw [hfs]
    field_simp [ha_ne]
    ring
  have hftcR : ∀ n : ℕ, ∫ s in Ioo (a n) D.d, G s = F D.d - F (a n) := fun n ↦ by
    have han := ha_mem n
    let q : ℝ → ℝ := fun s ↦ (s - 1) / W.a s
    let q' : ℝ → ℝ := fun s ↦ (W.a s - (s - 1) * weightDeriv D W.a s) / (W.a s) ^ 2
    have hsub2 : Icc (a n) D.d ⊆ D.omega2 := fun s hs ↦ ⟨han.1.trans_le hs.1, hs.2⟩
    have hq'_cont : ContinuousOn q' (Icc (a n) D.d) := by
      refine ((W.a_continuousOn.mono (hsub2.trans D.omega2_subset_omegaClosure)).sub
        ((continuousOn_id.sub continuousOn_const).mul
          (W.continuousOn_weightDeriv_right.mono hsub2))).div
        ((W.a_continuousOn.mono (hsub2.trans D.omega2_subset_omegaClosure)).pow 2) fun s hs ↦ ?_
      exact pow_ne_zero 2 (W.a_pos s (D.omega2_subset_omegaClosure (hsub2 hs))
        (hsub2 hs).1.ne').ne'
    have hq_deriv_oo : ∀ s ∈ Ioo (a n) D.d, HasDerivAt q (q' s) s := fun s hs ↦ by
      have hs_oo : s ∈ Ioo 1 D.d := ⟨han.1.trans hs.1, hs.2⟩
      have ha_ne : W.a s ≠ 0 :=
        (W.a_pos s ⟨D.hc_lt_one.le.trans hs_oo.1.le, hs_oo.2.le⟩ hs_oo.1.ne').ne'
      have hd := ((hasDerivAt_id s).sub_const 1).div (W.hasDerivAt_right hs_oo) ha_ne
      exact hd.congr_deriv (by dsimp [q']; rw [W.weightDeriv_eq_deriv_right hs_oo]; ring)
    have hq_cont : ContinuousOn q (Icc (a n) D.d) :=
      (continuousOn_id.sub continuousOn_const).div
        (W.a_continuousOn.mono (hsub2.trans D.omega2_subset_omegaClosure)) fun s hs ↦
          (W.a_pos s (D.omega2_subset_omegaClosure (hsub2 hs)) (hsub2 hs).1.ne').ne'
    have hq_ac : AbsolutelyContinuousOnInterval q (a n) D.d := by
      have hq_eq : ∀ s ∈ Icc (a n) D.d, q s = q (a n) + ∫ r in (a n)..s, q' r := fun s hs ↦ by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
          (hq_cont.mono (Icc_subset_Icc_right hs.2))
          (fun t ht ↦ hq_deriv_oo t ⟨ht.1, ht.2.trans_le hs.2⟩)
          ((hq'_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
        linarith
      have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ q (a n)) (a n) D.d :=
        (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
      have hprim : AbsolutelyContinuousOnInterval (fun s ↦ ∫ r in (a n)..s, q' r) (a n) D.d :=
        (hq'_cont.intervalIntegrable_of_Icc han.2.le)
          |>.absolutelyContinuousOnInterval_intervalIntegral'
            (by rw [uIcc_of_le han.2.le]; exact left_mem_Icc.2 han.2.le)
      refine (hconst.add hprim).congr fun s hs ↦ ?_
      rw [uIcc_of_le han.2.le] at hs
      exact (hq_eq s hs).symm
    have hflux_ac : AbsolutelyContinuousOnInterval hu.fluxCont (a n) D.d :=
      hu.absolutelyContinuousOnInterval_fluxCont.mono (by
        rw [uIcc_of_le han.2.le, uIcc_of_le D.c_le_d]
        exact Icc_subset_Icc_left (D.hc_lt_one.le.trans han.1.le))
    have hF_ac : AbsolutelyContinuousOnInterval F (a n) D.d :=
      (hq_ac.mul ((hflux_ac.mul hflux_ac).congr fun s _ ↦ (sq (hu.fluxCont s)).symm)).congr
        fun s _ ↦ by dsimp only [Pi.mul_apply, F, q]; ring
    let dF : ℝ → ℝ := fun s ↦ q' s * (hu.fluxCont s) ^ 2 +
      2 * q s * hu.fluxCont s * hu.fluxDeriv s
    have hae_F : ∀ᵐ s, s ∈ uIoc (a n) D.d → HasDerivAt F (dF s) s := by
      filter_upwards [hu.ae_hasDerivAt_fluxCont, volume.ae_ne D.d] with s hs hs_ne hmem
      rw [uIoc_of_le han.2.le] at hmem
      have hs_oo : s ∈ Ioo (a n) D.d := ⟨hmem.1, lt_of_le_of_ne hmem.2 hs_ne⟩
      have hmem_cd : s ∈ uIoc D.c D.d := by
        rw [uIoc_of_le D.c_le_d]
        exact ⟨(D.hc_lt_one.le.trans han.1.le).trans_lt hmem.1, hmem.2⟩
      have hd_sq : HasDerivAt (fun t ↦ (hu.fluxCont t) ^ 2)
          (2 * hu.fluxCont s * hu.fluxDeriv s) s :=
        (((hs hmem_cd).mul (hs hmem_cd)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by
            dsimp only [Pi.mul_apply]; exact sq (hu.fluxCont t))).congr_deriv (by ring)
      exact (((hq_deriv_oo s hs_oo).mul hd_sq).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply, F, q]; ring)).congr_deriv
          (by dsimp [dF]; ring)
    have h := hF_ac.integral_eq_sub_of_ae_hasDerivAt hae_F
    rw [intervalIntegral.integral_of_le han.2.le, integral_Ioc_eq_integral_Ioo] at h
    rw [← h]
    have hsub_om : Ioo (a n) D.d ⊆ D.omega :=
      Ioo_subset_Ioo_left (D.hc_lt_one.le.trans han.1.le)
    refine integral_congr_ae ?_
    filter_upwards [hu.fluxCont_ae_eq.filter_mono (ae_mono (Measure.restrict_mono hsub_om le_rfl)),
      ae_restrict_mem measurableSet_Ioo] with s hfs hs
    have ha_ne : W.a s ≠ 0 :=
      (W.a_pos s ⟨D.hc_lt_one.le.trans (han.1.trans hs.1).le, hs.2.le⟩ (han.1.trans hs.1).ne').ne'
    dsimp only [G, dF, q, q', rellichWeightQ]
    rw [hfs]
    field_simp [ha_ne]
    ring
  have hu_v2a : u.jet ∈ v2aSubmodule (V1aSpace.ofW1a D W) := ⟨u.jet_mem_w1a, hu⟩
  obtain ⟨hlimL, hlimR⟩ := tendsto_abs_sub_one_mul_a_deriv_sq_at_one (V1aSpace.ofW1a D W) hu_v2a
  have hF_b_tend : Tendsto (fun n ↦ F (b n)) atTop (𝓝 0) := by
    have hneg := (hlimL.comp hb_tend).neg
    rw [neg_zero] at hneg
    refine hneg.congr fun n ↦ ?_
    have hbn := hb_mem n
    have ha_ne : W.a (b n) ≠ 0 :=
      (W.a_pos (b n) ⟨hbn.1.le, hbn.2.le.trans D.one_lt_hd.le⟩ hbn.2.ne).ne'
    have hfx := hu.a_mul_deriv_leftRep u.jet_mem_w1a hbn
    dsimp only [Function.comp_apply, F]
    rw [abs_of_neg (sub_neg.2 hbn.2), ← hfx]
    field_simp [ha_ne]
  have hF_a_tend : Tendsto (fun n ↦ F (a n)) atTop (𝓝 0) := by
    refine (hlimR.comp ha_tend).congr fun n ↦ ?_
    have han := ha_mem n
    have ha_ne : W.a (a n) ≠ 0 :=
      (W.a_pos (a n) ⟨D.hc_lt_one.le.trans han.1.le, han.2.le⟩ han.1.ne').ne'
    have hfx := hu.a_mul_deriv_rightRep u.jet_mem_w1a han
    dsimp only [Function.comp_apply, F]
    rw [abs_of_pos (sub_pos.2 han.1), ← hfx]
    field_simp [ha_ne]
  let S_n : ℕ → Set ℝ := fun n ↦ Ioo D.c (b n) ∪ Ioo (a n) D.d
  have hdisj : ∀ n : ℕ, Disjoint (Ioo D.c (b n)) (Ioo (a n) D.d) := fun n ↦
    Set.disjoint_left.2 fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1, (hb_mem n).2, (ha_mem n).1]
  have htLHS : Tendsto (fun n ↦ ∫ s in S_n n, G s) atTop (𝓝 (∫ s in D.omega, G s)) := by
    have hmOm : MeasurableSet D.omega := by rw [SpatialDomain.omega_def]; exact measurableSet_Ioo
    have hmS : ∀ n : ℕ, MeasurableSet (S_n n) := fun _ ↦ measurableSet_Ioo.union measurableSet_Ioo
    have hsubS : ∀ n : ℕ, S_n n ⊆ D.omega := fun n ↦ union_subset
      (Ioo_subset_Ioo_right ((hb_mem n).2.le.trans D.one_lt_hd.le))
      (Ioo_subset_Ioo_left (D.hc_lt_one.le.trans (ha_mem n).1.le))
    simp_rw [← integral_indicator (hmS _), ← integral_indicator hmOm]
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ ‖D.omega.indicator G s‖)
      (fun n ↦ ((integrable_indicator_iff (hmS n)).2 (hInt_G.mono_set (hsubS n)))
        |>.aestronglyMeasurable)
      (((integrable_indicator_iff hmOm).2 hInt_G).norm)
      (fun n ↦ Eventually.of_forall fun s ↦ ?_) ?_
    · by_cases hs : s ∈ S_n n
      · rw [indicator_of_mem hs, indicator_of_mem (hsubS n hs)]
      · rw [indicator_of_notMem hs, norm_zero]; exact norm_nonneg _
    · filter_upwards [volume.ae_ne (1 : ℝ)] with s hs1
      by_cases hs_om : s ∈ D.omega
      · rw [indicator_of_mem hs_om]
        rcases lt_or_gt_of_ne hs1 with hlt | hgt
        · have hev : ∀ᶠ n in atTop, s < b n :=
            (hb_tend.mono_right nhdsWithin_le_nhds).eventually (lt_mem_nhds hlt)
          exact tendsto_const_nhds.congr' (hev.mono fun n hsb ↦
            (indicator_of_mem (s := S_n n) (Or.inl ⟨hs_om.1, hsb⟩) G).symm)
        · have hev : ∀ᶠ n in atTop, a n < s :=
            (ha_tend.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hgt)
          exact tendsto_const_nhds.congr' (hev.mono fun n has ↦
            (indicator_of_mem (s := S_n n) (Or.inr ⟨has, hs_om.2⟩) G).symm)
      · rw [indicator_of_notMem hs_om]
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦
          (indicator_of_notMem (s := S_n n) (fun hs ↦ hs_om (hsubS n hs)) G).symm)
  have htRHS : Tendsto (fun n ↦ (F (b n) - F D.c) + (F D.d - F (a n)))
      atTop (𝓝 ((0 - F D.c) + (F D.d - 0))) :=
    (hF_b_tend.sub tendsto_const_nhds).add (tendsto_const_nhds.sub hF_a_tend)
  have heq_lim : ∫ s in D.omega, G s = (0 - F D.c) + (F D.d - 0) :=
    tendsto_nhds_unique htLHS (htRHS.congr fun n ↦ by
      have hsubL : Ioo D.c (b n) ⊆ D.omega :=
        Ioo_subset_Ioo_right ((hb_mem n).2.le.trans D.one_lt_hd.le)
      have hsubR : Ioo (a n) D.d ⊆ D.omega :=
        Ioo_subset_Ioo_left (D.hc_lt_one.le.trans (ha_mem n).1.le)
      rw [setIntegral_union (hdisj n) measurableSet_Ioo (hInt_G.mono_set hsubL)
        (hInt_G.mono_set hsubR), hftcL n, hftcR n])
  rw [integral_add hint_prod hint_q] at heq_lim
  have h1 : 2 * ⟪rellichMulCLM V u, hu.fluxDeriv⟫_ℝ =
      ∫ s in D.omega, 2 * ((s - 1) * u.jet.deriv s * hu.fluxDeriv s) := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ((rellichMulCLM_ae u).mono fun s hs ↦ ?_)
    dsimp only at hs ⊢
    rw [RCLike.inner_apply, conj_trivial, hs]; ring
  rw [h1, rellichWeightedQuad_eq_integral]
  have hac_ne : W.a D.c ≠ 0 :=
    (W.a_pos D.c (left_mem_Icc.2 D.c_le_d) D.hc_lt_one.ne).ne'
  have had_ne : W.a D.d ≠ 0 :=
    (W.a_pos D.d (right_mem_Icc.2 D.c_le_d) D.one_lt_hd.ne').ne'
  have hFc : -F D.c = (1 - D.c) * W.a D.c * (domainTraceLeft V U) ^ 2 := by
    dsimp only [F, domainTraceLeft, hu]
    field_simp [hac_ne]
    ring
  have hFd : F D.d = (D.d - 1) * W.a D.d * (domainTraceRight V U) ^ 2 := by
    dsimp only [F, domainTraceRight, hu]
    field_simp [had_ne]
  linarith

end SpatialRellich

end Papers.arxiv_2103_08260
