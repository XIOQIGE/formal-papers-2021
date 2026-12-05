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

public import Papers.arxiv_2103_08260.Spaces
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Density
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Local `W^{1,2}` Restrictions and Boundary Traces on `W¹_a(Ω)`

This module embeds `W^{1,2}(Ω)` and `W^{1,2}_0(Ω)` into `H¹_a(Ω)` and `H¹_{a,0}(Ω)`, constructs
local `W^{1,2}` restrictions of elements of `W¹_a(Ω)` on compact subintervals `[a, b] ⊆ Ω̄ \ {1}`,
and defines continuous linear boundary trace functionals `y ↦ y(c)` and `y ↦ y(d)` on `W¹_a(Ω)`.
Canonical continuous representatives on `[c, 1)` and `(1, d]` follow in `Representatives.lean`, and
`W¹_{a,0}(Ω)` together with strong-degeneration counterexamples follow in `BoundarySpaces.lean`.

## Main declarations

* `Papers.«arxiv-2103.08260».ofW1pL_mem_h1aSubmodule`,
  `Papers.«arxiv-2103.08260».ofW1p0L_mem_h1a0Submodule`: inclusions `W^{1,2}(Ω) ⊆ H¹_a(Ω)` and
  `W^{1,2}_0(Ω) ⊆ H¹_{a,0}(Ω)`.
* `Papers.«arxiv-2103.08260».toLocalW1pL`: continuous linear restriction
  `W1a D W →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2` for `[a, b] ⊆ Ω̄ \ {1}`.
* `Papers.«arxiv-2103.08260».traceLeftL`, `Papers.«arxiv-2103.08260».traceRightL`:
  continuous linear boundary traces `y ↦ y(c)` and `y ↦ y(d)` on `W1a D W`.

## Source correspondence

* `main.tex`:
  * Section 1 embeddings `W^{1,2}(Ω) ⊆ H¹_a(Ω)` and `W^{1,2}_0(Ω) ⊆ H¹_{a,0}(Ω)` (lines 147–158).
  * Well-definedness of boundary traces `y(c), y(d)` on `W¹_a(Ω)` away from `x₀ = 1`
    (lines 150–158).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Inclusions `W^{1,2}(Ω) ⊆ H¹_a(Ω)` and `W^{1,2}_0(Ω) ⊆ H¹_{a,0}(Ω)` -/

section W1pInclusions

variable {D : SpatialDomain} {W : DegenerateWeight D}

lemma ofW1pL_mem_h1aSubmodule (u : W1p volume D.omegaOpens 2) :
    WeightedH1Jet.ofW1pL D W u ∈ h1aSubmodule D W := by
  have hd : Dense {v : W1p volume ⟨Ioo D.c D.d, isOpen_Ioo⟩ 2 |
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
        W1p.value v =ᵐ[volume.restrict (Ioo D.c D.d)] f} :=
    W1p.dense_contDiff_representatives_Ioo (p := 2) (by norm_num)
  have hu_cl : u ∈ closure {v : W1p volume ⟨Ioo D.c D.d, isOpen_Ioo⟩ 2 |
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
        W1p.value v =ᵐ[volume.restrict (Ioo D.c D.d)] f} :=
    hd u
  have hu_mem := Metric.mem_closure_iff.1 hu_cl
  choose v hv_rep hv_dist using
    fun n : ℕ ↦ hu_mem ((n : ℝ) + 1)⁻¹ (inv_pos.2 (by positivity))
  have htend_v : Tendsto v atTop (𝓝 u) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdn : (n : ℝ) + 1 ≥ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := inv_anti₀ (by positivity) hdn
    have hdist := hv_dist n
    rw [dist_comm] at hdist
    exact hdist.trans_le (hinv.trans (by simpa [one_div] using hN.le))
  refine (h1aSubmodule D W).isClosed.mem_of_tendsto
    ((WeightedH1Jet.ofW1pL D W).continuous.tendsto u |>.comp htend_v) ?_
  refine Eventually.of_forall fun n ↦ ?_
  obtain ⟨f, hf_cd, hf_ae⟩ := hv_rep n
  have heq : WeightedH1Jet.ofW1pL D W (v n) =
      WeightedH1Jet.ofSmoothFun D W f hf_cd.contDiffOn := by
    refine mem_w1aSubmodule_ext (ofW1pL_mem_w1aSubmodule (v n))
      (ofSmoothFun_mem_w1aSubmodule f hf_cd.contDiffOn) ?_
    ext1
    rw [WeightedH1Jet.ofW1pL_value]
    exact hf_ae.trans (WeightedH1Jet.ofSmoothFun_value_ae D W f hf_cd.contDiffOn).symm
  dsimp only [Function.comp_apply]
  rw [heq]
  exact ofSmoothFun_mem_h1aSubmodule f hf_cd.contDiffOn

lemma ofW1p0L_mem_h1a0Submodule {u : W1p volume D.omegaOpens 2}
    (hu : u ∈ w1p0Submodule volume D.omegaOpens 2) :
    WeightedH1Jet.ofW1pL D W u ∈ h1a0Submodule D W := by
  have hsub : (w1p0Submodule volume D.omegaOpens 2 : Set (W1p volume D.omegaOpens 2)) ⊆
      WeightedH1Jet.ofW1pL D W ⁻¹' (h1a0Submodule D W : Set (WeightedH1Jet D W)) := by
    refine w1p0Submodule_subset_of_isClosed
      ((h1a0Submodule D W).isClosed.preimage (WeightedH1Jet.ofW1pL D W).continuous) ?_
    intro φ
    rw [Set.mem_preimage, SetLike.mem_coe, ← ofTestFunctionL_eq_ofW1pL]
    exact ofTestFunctionL_mem_h1a0Submodule φ
  exact hsub hu

end W1pInclusions

/-! ### Local `W^{1,2}` restrictions on compact subintervals of `Ω̄ \ {1}` -/

section LocalW1p

variable (D : SpatialDomain) (W : DegenerateWeight D)

private lemma ioo_subset_omega0_of_icc {a b : ℝ} (hsub : Icc a b ⊆ D.omegaClosure \ {1}) :
    Ioo a b ⊆ D.omega0 := by
  intro x hx
  have hx_cc : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hmem := hsub hx_cc
  have hle : a ≤ b := le_of_lt (lt_trans hx.1 hx.2)
  have ha_cc : a ∈ Icc a b := left_mem_Icc.2 hle
  have hb_cc : b ∈ Icc a b := right_mem_Icc.2 hle
  have hac : D.c ≤ a := (hsub ha_cc).1.1
  have hbd : b ≤ D.d := (hsub hb_cc).1.2
  exact ⟨⟨lt_of_le_of_lt hac hx.1, lt_of_lt_of_le hx.2 hbd⟩, hmem.2⟩

private lemma opens_le_omega0_of_icc {a b : ℝ} (hsub : Icc a b ⊆ D.omegaClosure \ {1}) :
    (⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) ≤ D.omega0Opens :=
  ioo_subset_omega0_of_icc D hsub

private lemma memLp_value_of_icc {a b : ℝ} (hsub : Icc a b ⊆ D.omegaClosure \ {1})
    (u : W1a D W) :
    MemLp ((u : WeightedH1Jet D W).value : ℝ → ℝ) 2 (volume.restrict (Ioo a b)) :=
  (Lp.memLp _).mono_measure
    (Measure.restrict_mono ((ioo_subset_omega0_of_icc D hsub).trans D.omega0_subset_omega) le_rfl)

private lemma memLp_deriv_of_icc {a b : ℝ} (hsub : Icc a b ⊆ D.omegaClosure \ {1})
    (u : W1a D W) :
    MemLp ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) 2 (volume.restrict (Ioo a b)) := by
  obtain ⟨m, hm, hmle⟩ := W.exists_lower_bound_of_compact isCompact_Icc hsub
  have hsub_omega : Ioo a b ⊆ D.omega :=
    (ioo_subset_omega0_of_icc D hsub).trans D.omega0_subset_omega
  have hmem : MemLp ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) 2 (weightedMeasure D W) :=
    Lp.memLp _
  have hmeas : AEStronglyMeasurable ((u : WeightedH1Jet D W).deriv : ℝ → ℝ)
      (volume.restrict (Ioo a b)) :=
    (hmem.aestronglyMeasurable.mono_ac
      (restrict_omega_absolutelyContinuous_weightedMeasure D W)).mono_measure
      (Measure.restrict_mono hsub_omega le_rfl)
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  have hint_w : IntegrableOn (fun x ↦ W.a x * ((u : WeightedH1Jet D W).deriv x) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact hmem.integrable_sq.congr (Eventually.of_forall fun x ↦ by simp)
  have hint_sub : IntegrableOn
      (fun x ↦ m⁻¹ * (W.a x * ((u : WeightedH1Jet D W).deriv x) ^ 2)) (Ioo a b) :=
    (hint_w.mono_set hsub_omega).const_mul m⁻¹
  refine hint_sub.mono' (hmeas.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : 1 ≤ m⁻¹ * W.a x := by
    rw [inv_mul_eq_div, le_div_iff₀ hm, one_mul]
    exact hmle x (Ioo_subset_Icc_self hx)
  calc
    ((u : WeightedH1Jet D W).deriv x) ^ 2
        = 1 * ((u : WeightedH1Jet D W).deriv x) ^ 2 := (one_mul _).symm
    _ ≤ (m⁻¹ * W.a x) * ((u : WeightedH1Jet D W).deriv x) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = m⁻¹ * (W.a x * ((u : WeightedH1Jet D W).deriv x) ^ 2) := mul_assoc _ _ _

/-- Continuous linear restriction `W¹_a(Ω) →L[ℝ] W^{1,2}(a, b)` for `[a, b] ⊆ Ω̄ \ {1}`. -/
def toLocalW1pL {a b : ℝ} (_hab : a < b) (hsub : Icc a b ⊆ D.omegaClosure \ {1}) :
    W1a D W →L[ℝ] W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 :=
  let m : ℝ := (W.exists_lower_bound_of_compact isCompact_Icc hsub).choose
  let hspec := (W.exists_lower_bound_of_compact isCompact_Icc hsub).choose_spec
  let hm : 0 < m := hspec.1
  let hmle : ∀ x ∈ Icc a b, m ≤ W.a x := hspec.2
  let mkFun : W1a D W → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun u ↦
    let u_lp := (memLp_value_of_icc D W hsub u).toLp _
    let g_lp := (memLp_deriv_of_icc D W hsub u).toLp _
    have hweak : HasWeakFDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (u_lp : ℝ → ℝ)
        (fun x ↦ innerSL ℝ (g_lp x)) := by
      refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
      have h0 : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          ((u : WeightedH1Jet D W).value : ℝ → ℝ)
          ((u : WeightedH1Jet D W).deriv : ℝ → ℝ) 1 :=
        ((hasWeightedWeakDeriv_iff _).1 (mem_w1aSubmodule_iff.1 u.2)).1.mono
          (opens_le_omega0_of_icc D hsub)
      have hv : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          ((u : WeightedH1Jet D W).value : ℝ → ℝ)
          (v • ((u : WeightedH1Jet D W).deriv : ℝ → ℝ)) v := by
        simpa only [smul_eq_mul, mul_one] using h0.smul_direction v
      refine (hv.congr_ae (MemLp.coeFn_toLp _).symm).congr_ae_deriv ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_deriv_of_icc D W hsub u)] with x hx
      rw [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
        hx, mul_comm]
    W1p.mk u_lp g_lp hweak
  LinearMap.mkContinuous
    { toFun := mkFun
      map_add' := fun u v ↦ by
        apply W1p.ext_value
        ext1
        have h1 : (W1p.value (mkFun (u + v)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
            ((u + v : W1a D W) : WeightedH1Jet D W).value := by
          rw [W1p.value_mk]; exact MemLp.coeFn_toLp _
        have h2 : (((u + v : W1a D W) : WeightedH1Jet D W).value : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo a b)]
            ((u : WeightedH1Jet D W).value : ℝ → ℝ) +
              ((v : WeightedH1Jet D W).value : ℝ → ℝ) := by
          have hs : ((u + v : W1a D W) : WeightedH1Jet D W).value =
              (u : WeightedH1Jet D W).value + (v : WeightedH1Jet D W).value := by
            simp [WeightedH1Jet.value_add]
          rw [hs]
          exact ae_mono (Measure.restrict_mono
            ((ioo_subset_omega0_of_icc D hsub).trans D.omega0_subset_omega) le_rfl)
            (Lp.coeFn_add _ _)
        have h3 : (W1p.value (mkFun u + mkFun v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
            ((u : WeightedH1Jet D W).value : ℝ → ℝ) +
              ((v : WeightedH1Jet D W).value : ℝ → ℝ) := by
          refine (W1p.value_add_ae (mkFun u) (mkFun v)).trans ?_
          rw [W1p.value_mk, W1p.value_mk]
          exact (MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)
        exact h1.trans (h2.trans h3.symm)
      map_smul' := fun c u ↦ by
        apply W1p.ext_value
        ext1
        have h1 : (W1p.value (mkFun (c • u)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
            ((c • u : W1a D W) : WeightedH1Jet D W).value := by
          rw [W1p.value_mk]; exact MemLp.coeFn_toLp _
        have h2 : (((c • u : W1a D W) : WeightedH1Jet D W).value : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo a b)]
            c • ((u : WeightedH1Jet D W).value : ℝ → ℝ) := by
          have hs : ((c • u : W1a D W) : WeightedH1Jet D W).value =
              c • (u : WeightedH1Jet D W).value := by
            simp [WeightedH1Jet.value_smul]
          rw [hs]
          exact ae_mono (Measure.restrict_mono
            ((ioo_subset_omega0_of_icc D hsub).trans D.omega0_subset_omega) le_rfl)
            (Lp.coeFn_smul c _)
        have h3 : (W1p.value (c • mkFun u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
            c • ((u : WeightedH1Jet D W).value : ℝ → ℝ) := by
          refine (W1p.value_smul_ae c (mkFun u)).trans ?_
          rw [W1p.value_mk]
          exact (MemLp.coeFn_toLp _).const_smul c
        exact h1.trans (h2.trans h3.symm) }
    (Real.sqrt (max 1 m⁻¹))
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsub_omega : Ioo a b ⊆ D.omega :=
        (ioo_subset_omega0_of_icc D hsub).trans D.omega0_subset_omega
      have hsq : ‖mkFun u‖ ^ 2 ≤ (Real.sqrt (max 1 m⁻¹) * ‖u‖) ^ 2 := by
        rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
          ← W1p.integral_value_sq_eq_norm_value_sq,
          ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
        have hval_le : ∫ x in Ioo a b, (W1p.value (mkFun u) x) ^ 2 ≤
            ‖(u : WeightedH1Jet D W).value‖ ^ 2 := by
          rw [WeightedH1Jet.norm_value_sq_eq_integral]
          have hae : (fun x ↦ (W1p.value (mkFun u) x) ^ 2) =ᵐ[volume.restrict (Ioo a b)]
              fun x ↦ ((u : WeightedH1Jet D W).value x) ^ 2 := by
            have hv : (W1p.value (mkFun u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
                (u : WeightedH1Jet D W).value := by
              rw [W1p.value_mk]; exact MemLp.coeFn_toLp _
            filter_upwards [hv] with x hx
            rw [hx]
          rw [integral_congr_ae hae]
          refine setIntegral_mono_set ?_ ?_ (Eventually.of_forall hsub_omega)
          · exact (Lp.memLp (u : WeightedH1Jet D W).value).integrable_sq.congr
              (Eventually.of_forall fun x ↦ by simp)
          · exact Eventually.of_forall fun x ↦ sq_nonneg _
        have hder_le : ∫ x in Ioo a b, ‖W1p.gradient (mkFun u) x‖ ^ 2 ≤
            m⁻¹ * ‖(u : WeightedH1Jet D W).deriv‖ ^ 2 := by
          rw [WeightedH1Jet.norm_deriv_sq_eq_integral]
          have hint_w : IntegrableOn
              (fun x ↦ W.a x * ((u : WeightedH1Jet D W).deriv x) ^ 2) D.omega := by
            rw [← integrable_weightedMeasure_iff]
            exact (Lp.memLp (u : WeightedH1Jet D W).deriv).integrable_sq.congr
              (Eventually.of_forall fun x ↦ by simp)
          have hint_ab : IntegrableOn
              (fun x ↦ m⁻¹ * (W.a x * ((u : WeightedH1Jet D W).deriv x) ^ 2)) (Ioo a b) :=
            (hint_w.mono_set hsub_omega).const_mul m⁻¹
          have hint_g : IntegrableOn (fun x ↦ ‖W1p.gradient (mkFun u) x‖ ^ 2) (Ioo a b) :=
            (Lp.memLp (W1p.gradient (mkFun u))).integrable_sq.congr
              (Eventually.of_forall fun x ↦ by simp)
          have h1 : ∫ x in Ioo a b, ‖W1p.gradient (mkFun u) x‖ ^ 2 ≤
              ∫ x in Ioo a b, m⁻¹ * (W.a x * ((u : WeightedH1Jet D W).deriv x) ^ 2) := by
            refine integral_mono_ae hint_g hint_ab ?_
            have hg : (W1p.gradient (mkFun u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
                (u : WeightedH1Jet D W).deriv := by
              rw [W1p.gradient_mk]; exact MemLp.coeFn_toLp _
            filter_upwards [hg, ae_restrict_mem measurableSet_Ioo] with x hxg hx
            rw [hxg, Real.norm_eq_abs, sq_abs]
            have hm1 : 1 ≤ m⁻¹ * W.a x := by
              rw [inv_mul_eq_div, le_div_iff₀ hm, one_mul]
              exact hmle x (Ioo_subset_Icc_self hx)
            calc
              ((u : WeightedH1Jet D W).deriv x) ^ 2
                  = 1 * ((u : WeightedH1Jet D W).deriv x) ^ 2 := (one_mul _).symm
              _ ≤ (m⁻¹ * W.a x) * ((u : WeightedH1Jet D W).deriv x) ^ 2 :=
                  mul_le_mul_of_nonneg_right hm1 (sq_nonneg _)
              _ = m⁻¹ * (W.a x * ((u : WeightedH1Jet D W).deriv x) ^ 2) := mul_assoc _ _ _
          have h2 : ∫ x in Ioo a b, m⁻¹ * (W.a x * ((u : WeightedH1Jet D W).deriv x) ^ 2) ≤
              m⁻¹ * ∫ x in D.omega, W.a x * ((u : WeightedH1Jet D W).deriv x) ^ 2 := by
            rw [integral_const_mul]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hm.le)
            refine setIntegral_mono_set hint_w ?_ (Eventually.of_forall hsub_omega)
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
            exact mul_nonneg (W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)) (sq_nonneg _)
          exact h1.trans h2
        have hsum : (∫ x in Ioo a b, (W1p.value (mkFun u) x) ^ 2) +
            (∫ x in Ioo a b, ‖W1p.gradient (mkFun u) x‖ ^ 2) ≤
            max 1 m⁻¹ * ‖(u : WeightedH1Jet D W).value‖ ^ 2 +
              max 1 m⁻¹ * ‖(u : WeightedH1Jet D W).deriv‖ ^ 2 :=
          add_le_add
            (hval_le.trans (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)))
            (hder_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
        have hsq_u : ‖(u : WeightedH1Jet D W).value‖ ^ 2 +
            ‖(u : WeightedH1Jet D W).deriv‖ ^ 2 = ‖u‖ ^ 2 :=
          (WeightedH1Jet.norm_sq_eq (u : WeightedH1Jet D W)).symm
        calc
          (∫ x in Ioo a b, (W1p.value (mkFun u) x) ^ 2) +
              (∫ x in Ioo a b, ‖W1p.gradient (mkFun u) x‖ ^ 2)
              ≤ max 1 m⁻¹ * (‖(u : WeightedH1Jet D W).value‖ ^ 2 +
                  ‖(u : WeightedH1Jet D W).deriv‖ ^ 2) := by
                rw [mul_add]; exact hsum
          _ = max 1 m⁻¹ * ‖u‖ ^ 2 := by rw [hsq_u]
          _ = (Real.sqrt (max 1 m⁻¹) * ‖u‖) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq)

lemma toLocalW1pL_value_ae {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ D.omegaClosure \ {1})
    (u : W1a D W) :
    (W1p.value (toLocalW1pL D W hab hsub u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (u : WeightedH1Jet D W).value := by
  change (W1p.value (W1p.mk _ _ _) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] _
  rw [W1p.value_mk]
  exact MemLp.coeFn_toLp _

lemma toLocalW1pL_gradient_ae {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ D.omegaClosure \ {1})
    (u : W1a D W) :
    (W1p.gradient (toLocalW1pL D W hab hsub u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      (u : WeightedH1Jet D W).deriv := by
  change (W1p.gradient (W1p.mk _ _ _) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] _
  rw [W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

lemma intervalRepresentativeL_toLocalW1pL_eq_of_subset
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hsub₁ : Icc a₁ b₁ ⊆ D.omegaClosure \ {1}) (hsub₂ : Icc a₂ b₂ ⊆ D.omegaClosure \ {1})
    (hIcc : Icc a₁ b₁ ⊆ Icc a₂ b₂) (u : W1a D W) {x : ℝ} (hx : x ∈ Icc a₁ b₁) :
    W1p.intervalRepresentativeL hab₁ (toLocalW1pL D W hab₁ hsub₁ u) ⟨x, hx⟩ =
      W1p.intervalRepresentativeL hab₂ (toLocalW1pL D W hab₂ hsub₂ u) ⟨x, hIcc hx⟩ := by
  let f₁ : ℝ → ℝ := fun t ↦
    W1p.intervalRepresentativeL hab₁ (toLocalW1pL D W hab₁ hsub₁ u) (projIcc a₁ b₁ hab₁.le t)
  let f₂ : ℝ → ℝ := fun t ↦
    W1p.intervalRepresentativeL hab₂ (toLocalW1pL D W hab₂ hsub₂ u) (projIcc a₂ b₂ hab₂.le t)
  have hf₁_ae : f₁ =ᵐ[volume.restrict (Ioo a₁ b₁)] (u : WeightedH1Jet D W).value :=
    (W1p.value_ae_eq_intervalRepresentativeL hab₁ (toLocalW1pL D W hab₁ hsub₁ u)).symm.trans
      (toLocalW1pL_value_ae D W hab₁ hsub₁ u)
  have hf₂_ae : f₂ =ᵐ[volume.restrict (Ioo a₁ b₁)] (u : WeightedH1Jet D W).value := by
    have hsub_oo : Ioo a₁ b₁ ⊆ Ioo a₂ b₂ := by
      have ha : a₂ ≤ a₁ := (hIcc (left_mem_Icc.2 hab₁.le)).1
      have hb : b₁ ≤ b₂ := (hIcc (right_mem_Icc.2 hab₁.le)).2
      exact Ioo_subset_Ioo ha hb
    exact ((W1p.value_ae_eq_intervalRepresentativeL hab₂ (toLocalW1pL D W hab₂ hsub₂ u)).symm.trans
      (toLocalW1pL_value_ae D W hab₂ hsub₂ u)).filter_mono
      (ae_mono (Measure.restrict_mono hsub_oo le_rfl))
  have hae_cc : f₁ =ᵐ[volume.restrict (Icc a₁ b₁)] f₂ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hf₁_ae.trans hf₂_ae.symm
  have hc₁ : ContinuousOn f₁ (Icc a₁ b₁) :=
    (W1p.intervalRepresentativeL hab₁ (toLocalW1pL D W hab₁ hsub₁ u)).continuous.comp
      continuous_projIcc |>.continuousOn
  have hc₂ : ContinuousOn f₂ (Icc a₁ b₁) :=
    (W1p.intervalRepresentativeL hab₂ (toLocalW1pL D W hab₂ hsub₂ u)).continuous.comp
      continuous_projIcc |>.continuousOn
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab₁.ne hae_cc hc₁ hc₂ hx
  simpa [f₁, f₂, projIcc_of_mem hab₁.le hx, projIcc_of_mem hab₂.le (hIcc hx)] using heq

end LocalW1p

/-! ### Boundary traces `y(c)` and `y(d)` on `W¹_a(Ω)` -/

section Traces

variable (D : SpatialDomain) (W : DegenerateWeight D)

private def xLeftMid (D : SpatialDomain) : ℝ := (D.c + 1) / 2
private def xRightMid (D : SpatialDomain) : ℝ := (1 + D.d) / 2

private lemma c_lt_xLeftMid : D.c < xLeftMid D := by
  dsimp only [xLeftMid]; linarith [D.hc_lt_one]

private lemma xLeftMid_lt_one : xLeftMid D < 1 := by
  dsimp only [xLeftMid]; linarith [D.hc_lt_one]

private lemma one_lt_xRightMid : 1 < xRightMid D := by
  dsimp only [xRightMid]; linarith [D.one_lt_hd]

private lemma xRightMid_lt_d : xRightMid D < D.d := by
  dsimp only [xRightMid]; linarith [D.one_lt_hd]

private lemma icc_left_subset_sdiff {b : ℝ} (hb1 : b < 1) :
    Icc D.c b ⊆ D.omegaClosure \ {1} := fun _ hx ↦
  ⟨⟨hx.1, hx.2.trans (hb1.le.trans D.one_lt_hd.le)⟩, fun h ↦ by linarith [h ▸ hx.2]⟩

private lemma icc_right_subset_sdiff {a : ℝ} (ha1 : 1 < a) :
    Icc a D.d ⊆ D.omegaClosure \ {1} := fun _ hx ↦
  ⟨⟨(D.hc_lt_one.le.trans ha1.le).trans hx.1, hx.2⟩, fun h ↦ by linarith [h ▸ hx.1]⟩

private def evalAtCLM {X : Type*} [TopologicalSpace X] [CompactSpace X] (x : X) :
    C(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x)

/-- Continuous linear left boundary trace `y ↦ y(c)` on `W¹_a(Ω)`. -/
def traceLeftL : W1a D W →L[ℝ] ℝ :=
  (evalAtCLM ⟨D.c, left_mem_Icc.2 (c_lt_xLeftMid D).le⟩).comp
    ((W1p.intervalRepresentativeL (c_lt_xLeftMid D)).comp
      (toLocalW1pL D W (c_lt_xLeftMid D)
        (icc_left_subset_sdiff D (xLeftMid_lt_one D))))

/-- Continuous linear right boundary trace `y ↦ y(d)` on `W¹_a(Ω)`. -/
def traceRightL : W1a D W →L[ℝ] ℝ :=
  (evalAtCLM ⟨D.d, right_mem_Icc.2 (xRightMid_lt_d D).le⟩).comp
    ((W1p.intervalRepresentativeL (xRightMid_lt_d D)).comp
      (toLocalW1pL D W (xRightMid_lt_d D)
        (icc_right_subset_sdiff D (one_lt_xRightMid D))))

lemma traceLeftL_eq_intervalRepresentativeL {b : ℝ} (hcb : D.c < b)
    (hsub : Icc D.c b ⊆ D.omegaClosure \ {1}) (u : W1a D W) :
    traceLeftL D W u =
      W1p.intervalRepresentativeL hcb (toLocalW1pL D W hcb hsub u)
        ⟨D.c, left_mem_Icc.2 hcb.le⟩ := by
  let m := min (xLeftMid D) b
  have hcm : D.c < m := lt_min (c_lt_xLeftMid D) hcb
  have hsub_m : Icc D.c m ⊆ D.omegaClosure \ {1} :=
    (Icc_subset_Icc_right (min_le_right _ _)).trans hsub
  have h1 := intervalRepresentativeL_toLocalW1pL_eq_of_subset D W hcm (c_lt_xLeftMid D)
    hsub_m (icc_left_subset_sdiff D (xLeftMid_lt_one D))
    (Icc_subset_Icc_right (min_le_left _ _)) u (left_mem_Icc.2 hcm.le)
  have h2 := intervalRepresentativeL_toLocalW1pL_eq_of_subset D W hcm hcb
    hsub_m hsub (Icc_subset_Icc_right (min_le_right _ _)) u (left_mem_Icc.2 hcm.le)
  exact h1.symm.trans h2

lemma traceRightL_eq_intervalRepresentativeL {a : ℝ} (had : a < D.d)
    (hsub : Icc a D.d ⊆ D.omegaClosure \ {1}) (u : W1a D W) :
    traceRightL D W u =
      W1p.intervalRepresentativeL had (toLocalW1pL D W had hsub u)
        ⟨D.d, right_mem_Icc.2 had.le⟩ := by
  let m := max (xRightMid D) a
  have hmd : m < D.d := max_lt (xRightMid_lt_d D) had
  have hsub_m : Icc m D.d ⊆ D.omegaClosure \ {1} :=
    (Icc_subset_Icc_left (le_max_right _ _)).trans hsub
  have h1 := intervalRepresentativeL_toLocalW1pL_eq_of_subset D W hmd (xRightMid_lt_d D)
    hsub_m (icc_right_subset_sdiff D (one_lt_xRightMid D))
    (Icc_subset_Icc_left (le_max_left _ _)) u (right_mem_Icc.2 hmd.le)
  have h2 := intervalRepresentativeL_toLocalW1pL_eq_of_subset D W hmd had
    hsub_m hsub (Icc_subset_Icc_left (le_max_right _ _)) u (right_mem_Icc.2 hmd.le)
  exact h1.symm.trans h2

lemma traceLeftL_ofW1pL (u : W1p volume D.omegaOpens 2) :
    traceLeftL D W ⟨WeightedH1Jet.ofW1pL D W u, ofW1pL_mem_w1aSubmodule u⟩ =
      W1p.intervalRepresentativeL D.c_lt_d u ⟨D.c, left_mem_Icc.2 D.c_le_d⟩ := by
  let uW : W1a D W := ⟨WeightedH1Jet.ofW1pL D W u, ofW1pL_mem_w1aSubmodule u⟩
  have hsub_m := icc_left_subset_sdiff D (xLeftMid_lt_one D)
  let f₁ : ℝ → ℝ := fun t ↦
    W1p.intervalRepresentativeL (c_lt_xLeftMid D)
      (toLocalW1pL D W (c_lt_xLeftMid D) hsub_m uW)
      (projIcc D.c (xLeftMid D) (c_lt_xLeftMid D).le t)
  let f₂ : ℝ → ℝ := fun t ↦
    W1p.intervalRepresentativeL D.c_lt_d u (projIcc D.c D.d D.c_le_d t)
  have hsub_oo : Ioo D.c (xLeftMid D) ⊆ Ioo D.c D.d :=
    Ioo_subset_Ioo_right ((xLeftMid_lt_one D).le.trans D.one_lt_hd.le)
  have hf₁ : f₁ =ᵐ[volume.restrict (Ioo D.c (xLeftMid D))] (uW : WeightedH1Jet D W).value :=
    (W1p.value_ae_eq_intervalRepresentativeL (c_lt_xLeftMid D)
      (toLocalW1pL D W (c_lt_xLeftMid D) hsub_m uW)).symm.trans
      (toLocalW1pL_value_ae D W (c_lt_xLeftMid D) hsub_m uW)
  have hf₂ : f₂ =ᵐ[volume.restrict (Ioo D.c (xLeftMid D))] (uW : WeightedH1Jet D W).value := by
    have hval : (uW : WeightedH1Jet D W).value = W1p.value u :=
      WeightedH1Jet.ofW1pL_value u
    rw [hval]
    exact (W1p.value_ae_eq_intervalRepresentativeL D.c_lt_d u).symm.filter_mono
      (ae_mono (Measure.restrict_mono hsub_oo le_rfl))
  have hae : f₁ =ᵐ[volume.restrict (Icc D.c (xLeftMid D))] f₂ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hf₁.trans hf₂.symm
  have hc₁ : ContinuousOn f₁ (Icc D.c (xLeftMid D)) :=
    (W1p.intervalRepresentativeL (c_lt_xLeftMid D) _).continuous.comp
      continuous_projIcc |>.continuousOn
  have hc₂ : ContinuousOn f₂ (Icc D.c (xLeftMid D)) :=
    (W1p.intervalRepresentativeL D.c_lt_d u).continuous.comp continuous_projIcc |>.continuousOn
  have heq := Measure.eqOn_Icc_of_ae_eq volume (c_lt_xLeftMid D).ne hae hc₁ hc₂
    (left_mem_Icc.2 (c_lt_xLeftMid D).le)
  change traceLeftL D W uW = _
  simpa [traceLeftL, evalAtCLM, f₁, f₂, projIcc_of_mem (c_lt_xLeftMid D).le
    (left_mem_Icc.2 (c_lt_xLeftMid D).le), projIcc_of_mem D.c_le_d
    (left_mem_Icc.2 D.c_le_d)] using heq

lemma traceRightL_ofW1pL (u : W1p volume D.omegaOpens 2) :
    traceRightL D W ⟨WeightedH1Jet.ofW1pL D W u, ofW1pL_mem_w1aSubmodule u⟩ =
      W1p.intervalRepresentativeL D.c_lt_d u ⟨D.d, right_mem_Icc.2 D.c_le_d⟩ := by
  let uW : W1a D W := ⟨WeightedH1Jet.ofW1pL D W u, ofW1pL_mem_w1aSubmodule u⟩
  have hsub_m := icc_right_subset_sdiff D (one_lt_xRightMid D)
  let f₁ : ℝ → ℝ := fun t ↦
    W1p.intervalRepresentativeL (xRightMid_lt_d D)
      (toLocalW1pL D W (xRightMid_lt_d D) hsub_m uW)
      (projIcc (xRightMid D) D.d (xRightMid_lt_d D).le t)
  let f₂ : ℝ → ℝ := fun t ↦
    W1p.intervalRepresentativeL D.c_lt_d u (projIcc D.c D.d D.c_le_d t)
  have hsub_oo : Ioo (xRightMid D) D.d ⊆ Ioo D.c D.d :=
    Ioo_subset_Ioo_left (D.hc_lt_one.le.trans (one_lt_xRightMid D).le)
  have hf₁ : f₁ =ᵐ[volume.restrict (Ioo (xRightMid D) D.d)] (uW : WeightedH1Jet D W).value :=
    (W1p.value_ae_eq_intervalRepresentativeL (xRightMid_lt_d D)
      (toLocalW1pL D W (xRightMid_lt_d D) hsub_m uW)).symm.trans
      (toLocalW1pL_value_ae D W (xRightMid_lt_d D) hsub_m uW)
  have hf₂ : f₂ =ᵐ[volume.restrict (Ioo (xRightMid D) D.d)] (uW : WeightedH1Jet D W).value := by
    have hval : (uW : WeightedH1Jet D W).value = W1p.value u :=
      WeightedH1Jet.ofW1pL_value u
    rw [hval]
    exact (W1p.value_ae_eq_intervalRepresentativeL D.c_lt_d u).symm.filter_mono
      (ae_mono (Measure.restrict_mono hsub_oo le_rfl))
  have hae : f₁ =ᵐ[volume.restrict (Icc (xRightMid D) D.d)] f₂ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hf₁.trans hf₂.symm
  have hc₁ : ContinuousOn f₁ (Icc (xRightMid D) D.d) :=
    (W1p.intervalRepresentativeL (xRightMid_lt_d D) _).continuous.comp
      continuous_projIcc |>.continuousOn
  have hc₂ : ContinuousOn f₂ (Icc (xRightMid D) D.d) :=
    (W1p.intervalRepresentativeL D.c_lt_d u).continuous.comp continuous_projIcc |>.continuousOn
  have heq := Measure.eqOn_Icc_of_ae_eq volume (xRightMid_lt_d D).ne hae hc₁ hc₂
    (right_mem_Icc.2 (xRightMid_lt_d D).le)
  change traceRightL D W uW = _
  simpa [traceRightL, evalAtCLM, f₁, f₂, projIcc_of_mem (xRightMid_lt_d D).le
    (right_mem_Icc.2 (xRightMid_lt_d D).le), projIcc_of_mem D.c_le_d
    (right_mem_Icc.2 D.c_le_d)] using heq

lemma traceLeftL_ofSmoothFun (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D.omegaClosure) :
    traceLeftL D W ⟨WeightedH1Jet.ofSmoothFun D W f hf, ofSmoothFun_mem_w1aSubmodule f hf⟩ =
      f D.c := by
  let uS : W1a D W := ⟨WeightedH1Jet.ofSmoothFun D W f hf, ofSmoothFun_mem_w1aSubmodule f hf⟩
  have hsub_m := icc_left_subset_sdiff D (xLeftMid_lt_one D)
  let g : ℝ → ℝ := fun t ↦
    W1p.intervalRepresentativeL (c_lt_xLeftMid D)
      (toLocalW1pL D W (c_lt_xLeftMid D) hsub_m uS)
      (projIcc D.c (xLeftMid D) (c_lt_xLeftMid D).le t)
  have hsub_oo : Ioo D.c (xLeftMid D) ⊆ D.omega :=
    Ioo_subset_Ioo_right ((xLeftMid_lt_one D).le.trans D.one_lt_hd.le)
  have hg : g =ᵐ[volume.restrict (Ioo D.c (xLeftMid D))] f := by
    have h1 := (W1p.value_ae_eq_intervalRepresentativeL (c_lt_xLeftMid D)
      (toLocalW1pL D W (c_lt_xLeftMid D) hsub_m uS)).symm.trans
      (toLocalW1pL_value_ae D W (c_lt_xLeftMid D) hsub_m uS)
    have h2 := (WeightedH1Jet.ofSmoothFun_value_ae D W f hf).filter_mono
      (ae_mono (Measure.restrict_mono hsub_oo le_rfl))
    exact h1.trans h2
  have hae : g =ᵐ[volume.restrict (Icc D.c (xLeftMid D))] f := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hg
  have hcg : ContinuousOn g (Icc D.c (xLeftMid D)) :=
    (W1p.intervalRepresentativeL (c_lt_xLeftMid D) _).continuous.comp
      continuous_projIcc |>.continuousOn
  have hcf : ContinuousOn f (Icc D.c (xLeftMid D)) :=
    hf.continuousOn.mono (hsub_m.trans sdiff_subset)
  have heq := Measure.eqOn_Icc_of_ae_eq volume (c_lt_xLeftMid D).ne hae hcg hcf
    (left_mem_Icc.2 (c_lt_xLeftMid D).le)
  change traceLeftL D W uS = _
  simpa [traceLeftL, evalAtCLM, g, projIcc_of_mem (c_lt_xLeftMid D).le
    (left_mem_Icc.2 (c_lt_xLeftMid D).le)] using heq

lemma traceRightL_ofSmoothFun (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f D.omegaClosure) :
    traceRightL D W ⟨WeightedH1Jet.ofSmoothFun D W f hf, ofSmoothFun_mem_w1aSubmodule f hf⟩ =
      f D.d := by
  let uS : W1a D W := ⟨WeightedH1Jet.ofSmoothFun D W f hf, ofSmoothFun_mem_w1aSubmodule f hf⟩
  have hsub_m := icc_right_subset_sdiff D (one_lt_xRightMid D)
  let g : ℝ → ℝ := fun t ↦
    W1p.intervalRepresentativeL (xRightMid_lt_d D)
      (toLocalW1pL D W (xRightMid_lt_d D) hsub_m uS)
      (projIcc (xRightMid D) D.d (xRightMid_lt_d D).le t)
  have hsub_oo : Ioo (xRightMid D) D.d ⊆ D.omega :=
    Ioo_subset_Ioo_left (D.hc_lt_one.le.trans (one_lt_xRightMid D).le)
  have hg : g =ᵐ[volume.restrict (Ioo (xRightMid D) D.d)] f := by
    have h1 := (W1p.value_ae_eq_intervalRepresentativeL (xRightMid_lt_d D)
      (toLocalW1pL D W (xRightMid_lt_d D) hsub_m uS)).symm.trans
      (toLocalW1pL_value_ae D W (xRightMid_lt_d D) hsub_m uS)
    have h2 := (WeightedH1Jet.ofSmoothFun_value_ae D W f hf).filter_mono
      (ae_mono (Measure.restrict_mono hsub_oo le_rfl))
    exact h1.trans h2
  have hae : g =ᵐ[volume.restrict (Icc (xRightMid D) D.d)] f := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hg
  have hcg : ContinuousOn g (Icc (xRightMid D) D.d) :=
    (W1p.intervalRepresentativeL (xRightMid_lt_d D) _).continuous.comp
      continuous_projIcc |>.continuousOn
  have hcf : ContinuousOn f (Icc (xRightMid D) D.d) :=
    hf.continuousOn.mono (hsub_m.trans sdiff_subset)
  have heq := Measure.eqOn_Icc_of_ae_eq volume (xRightMid_lt_d D).ne hae hcg hcf
    (right_mem_Icc.2 (xRightMid_lt_d D).le)
  change traceRightL D W uS = _
  simpa [traceRightL, evalAtCLM, g, projIcc_of_mem (xRightMid_lt_d D).le
    (right_mem_Icc.2 (xRightMid_lt_d D).le)] using heq

lemma traceLeftL_ofTestFunctionL (φ : 𝓓(D.omegaOpens, ℝ)) :
    traceLeftL D W ⟨ofTestFunctionL D W φ,
      h1aSubmodule_le_w1aSubmodule (h1a0Submodule_le_h1aSubmodule
        (ofTestFunctionL_mem_h1a0Submodule φ))⟩ = 0 := by
  have heq : (⟨ofTestFunctionL D W φ,
      h1aSubmodule_le_w1aSubmodule (h1a0Submodule_le_h1aSubmodule
        (ofTestFunctionL_mem_h1a0Submodule φ))⟩ : W1a D W) =
      ⟨WeightedH1Jet.ofSmoothFun D W (φ : ℝ → ℝ) φ.contDiff.contDiffOn,
        ofSmoothFun_mem_w1aSubmodule _ _⟩ :=
    Subtype.ext (ofTestFunctionL_eq_ofSmoothFun φ)
  rw [heq, traceLeftL_ofSmoothFun]
  exact image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl D.c (φ.tsupport_subset h).1

lemma traceRightL_ofTestFunctionL (φ : 𝓓(D.omegaOpens, ℝ)) :
    traceRightL D W ⟨ofTestFunctionL D W φ,
      h1aSubmodule_le_w1aSubmodule (h1a0Submodule_le_h1aSubmodule
        (ofTestFunctionL_mem_h1a0Submodule φ))⟩ = 0 := by
  have heq : (⟨ofTestFunctionL D W φ,
      h1aSubmodule_le_w1aSubmodule (h1a0Submodule_le_h1aSubmodule
        (ofTestFunctionL_mem_h1a0Submodule φ))⟩ : W1a D W) =
      ⟨WeightedH1Jet.ofSmoothFun D W (φ : ℝ → ℝ) φ.contDiff.contDiffOn,
        ofSmoothFun_mem_w1aSubmodule _ _⟩ :=
    Subtype.ext (ofTestFunctionL_eq_ofSmoothFun φ)
  rw [heq, traceRightL_ofSmoothFun]
  exact image_eq_zero_of_notMem_tsupport fun h ↦ lt_irrefl D.d (φ.tsupport_subset h).2

end Traces

end Papers.arxiv_2103_08260
