module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Floridia, H. Takase, M. Yamamoto, "A
   Carleman estimate and an energy method for a first-order symmetric hyperbolic system",
   arXiv:2110.12465, https://arxiv.org/abs/2110.12465, DOI: https://doi.org/10.3934/ipi.2022016.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.SegmentCondition
public import Papers.arxiv_2110_12465.Defs
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Cylinder Geometry, Fubini Theorems, Segment Condition, and Smooth Density

Develops the geometric and Sobolev approximation infrastructure on the space-time cylinder
`Q = Ω × (0, T)` inside `SpaceTime d`:
* compactness of `closure Q` when `Ω` is bounded and `C¹(closure Q)` regularity bounds;
* measure preservation between `SpaceTime d` and `ℝ^d × ℝ` plus space-time Fubini formulas;
* `Set.SatisfiesSegmentCondition` for `Q` for every smooth bounded domain `Ω` in any spatial
  dimension `d : ℕ` and any `T : ℝ`, yielding global density of `C_c^∞(SpaceTime d)` in
  `H¹(Q; ℝ^N)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

section CylinderCompactnessAndFubini

theorem closure_cylOpenSet_subset {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    closure (cylOpenSet Ω T) ⊆ WithLp.ofLp ⁻¹' (closure Ω ×ˢ Icc 0 T) := by
  have hclosed : IsClosed (WithLp.ofLp ⁻¹' (closure Ω ×ˢ Icc (0 : ℝ) T)) :=
    (isClosed_closure.prod isClosed_Icc).preimage
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).continuous
  refine closure_minimal (fun z hz => ?_) hclosed
  rw [mem_preimage, mem_prod]
  rw [mem_cylOpenSet_iff] at hz
  exact ⟨subset_closure hz.1, Ioo_subset_Icc_self ⟨hz.2.1, hz.2.2⟩⟩

theorem isBounded_cylOpenSet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) (T : ℝ) :
    Bornology.IsBounded (cylOpenSet Ω T) := by
  have hprod : Bornology.IsBounded (Ω ×ˢ Ioo (0 : ℝ) T) :=
    hΩ.prod (Metric.isBounded_Ioo 0 T)
  let e : (EuclideanSpace ℝ (Fin d) × ℝ) →L[ℝ] SpaceTime d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm
  have himg : cylOpenSet Ω T ⊆ e '' (Ω ×ˢ Ioo (0 : ℝ) T) := by
    intro z hz
    refine ⟨z.ofLp, ?_, WithLp.ofLp_injective 2 rfl⟩
    rwa [mem_cylOpenSet_iff] at hz
  exact (e.lipschitzWith.isBounded_image hprod).subset himg

theorem isCompact_closure_cylOpenSet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) (T : ℝ) :
    IsCompact (closure (cylOpenSet Ω T)) :=
  (isBounded_cylOpenSet hΩ T).isCompact_closure

theorem measurableSet_cylOpenSet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (T : ℝ) :
    MeasurableSet (cylOpenSet Ω T) :=
  (isOpen_cylOpenSet hΩ T).measurableSet

theorem isFiniteMeasure_cylOpenSet {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) (T : ℝ) :
    IsFiniteMeasure (volume.restrict (cylOpenSet Ω T)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isBounded_cylOpenSet hΩ T).measure_lt_top⟩

private theorem measurePreserving_toLp_spaceTime (d : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) volume volume :=
  WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) ℝ

theorem integrableOn_cylOpenSet_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} {f : SpaceTime d → F} :
    IntegrableOn f (cylOpenSet Ω T) volume ↔
      IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => f (mkST p.1 p.2))
        (Ω ×ˢ Ioo 0 T) volume := by
  let e := MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
  have hpre : e ⁻¹' cylOpenSet Ω T = Ω ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩
    simp [e, cylOpenSet_def]
  have hiff := (measurePreserving_toLp_spaceTime d).integrableOn_comp_preimage
    (s := cylOpenSet Ω T) e.measurableEmbedding (f := f)
  rw [hpre] at hiff
  simpa only [Function.comp_def, e, MeasurableEquiv.coe_toLp, mkST_def] using hiff.symm

theorem setIntegral_cylOpenSet_eq_prod {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} {f : SpaceTime d → F} :
    ∫ z in cylOpenSet Ω T, f z =
      ∫ p : EuclideanSpace ℝ (Fin d) × ℝ in Ω ×ˢ Ioo 0 T, f (mkST p.1 p.2) := by
  let e := MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)
  have hpre : e ⁻¹' cylOpenSet Ω T = Ω ×ˢ Ioo 0 T := by
    ext ⟨x, t⟩
    simp [e, cylOpenSet_def]
  have h := (measurePreserving_toLp_spaceTime d).setIntegral_preimage_emb
    e.measurableEmbedding f (cylOpenSet Ω T)
  rw [hpre] at h
  simpa only [e, MeasurableEquiv.coe_toLp, mkST_def] using h.symm

theorem setIntegral_cylOpenSet_fubini_space_time {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} {f : SpaceTime d → F}
    (hf : IntegrableOn f (cylOpenSet Ω T) volume) :
    ∫ z in cylOpenSet Ω T, f z = ∫ x in Ω, ∫ t in Ioo 0 T, f (mkST x t) := by
  rw [setIntegral_cylOpenSet_eq_prod, Measure.volume_eq_prod]
  have hp := integrableOn_cylOpenSet_iff.mp hf
  rw [Measure.volume_eq_prod] at hp
  exact MeasureTheory.setIntegral_prod _ hp

theorem setIntegral_cylOpenSet_fubini_time_space {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} {f : SpaceTime d → F}
    (hf : IntegrableOn f (cylOpenSet Ω T) volume) :
    ∫ z in cylOpenSet Ω T, f z = ∫ t in Ioo 0 T, ∫ x in Ω, f (mkST x t) := by
  rw [setIntegral_cylOpenSet_eq_prod, Measure.volume_eq_prod,
    ← MeasureTheory.setIntegral_prod_swap Ω (Ioo 0 T) (fun p => f (mkST p.1 p.2))]
  have hswap : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) => f (mkST p.2 p.1))
      (Ioo 0 T ×ˢ Ω) (volume.prod volume) := by
    have hp := integrableOn_cylOpenSet_iff.mp hf
    rw [Measure.volume_eq_prod] at hp
    exact hp.swap
  exact MeasureTheory.setIntegral_prod _ hswap

theorem isC1OnClosure_continuousOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {f : E → F}
    (hf : IsC1OnClosure S f) :
    ContinuousOn f (closure S) := by
  obtain ⟨W, _, hSW, hcd⟩ := (isC1OnClosure_iff S f).mp hf
  exact hcd.continuousOn.mono hSW

theorem isC1OnClosure_memLp_cylOpenSet {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (T : ℝ) {f : SpaceTime d → F}
    (hf : IsC1OnClosure (cylOpenSet Ω T) f) (p : ENNReal) :
    MemLp f p (volume.restrict (cylOpenSet Ω T)) :=
  (isC1OnClosure_continuousOn hf).memLp_restrict_of_subset_isCompact
    (isCompact_closure_cylOpenSet hΩb T) (measurableSet_cylOpenSet hΩ T) subset_closure p

theorem isC1OnClosure_stDeriv_memLp_cylOpenSet {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (T : ℝ) {f : SpaceTime d → F}
    (hf : IsC1OnClosure (cylOpenSet Ω T) f) (k : Fin (d + 1)) (p : ENNReal) :
    MemLp (stDeriv k f) p (volume.restrict (cylOpenSet Ω T)) := by
  obtain ⟨W, hW, hSW, hcd⟩ := (isC1OnClosure_iff (cylOpenSet Ω T) f).mp hf
  have hcont : ContinuousOn (stDeriv k f) (closure (cylOpenSet Ω T)) := by
    have hfd : ContinuousOn (fderiv ℝ f) W := hcd.continuousOn_fderiv_of_isOpen hW le_rfl
    exact ((hfd.mono hSW).clm_apply continuousOn_const).congr fun z _ => by
      rw [stDeriv_def]
  exact hcont.memLp_restrict_of_subset_isCompact (isCompact_closure_cylOpenSet hΩb T)
    (measurableSet_cylOpenSet hΩ T) subset_closure p

end CylinderCompactnessAndFubini

section SegmentConditionAndDensity

private theorem le_zero_of_definingChart {d : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hV : IsOpen V) (hφ : Continuous φ)
    (hchart : V ∩ Ω = V ∩ {y | φ y < 0}) {x : EuclideanSpace ℝ (Fin d)}
    (hxcl : x ∈ closure Ω) (hxV : x ∈ V) :
    φ x ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hW : IsOpen (V ∩ {y | 0 < φ y}) := hV.inter (isOpen_lt continuous_const hφ)
  obtain ⟨z, ⟨hzV, hzφ⟩, hzΩ⟩ := mem_closure_iff.mp hxcl _ hW ⟨hxV, hpos⟩
  have hzφ' : φ z < 0 := (Set.ext_iff.mp hchart z |>.mp ⟨hzV, hzΩ⟩).2
  change 0 < φ z at hzφ
  linarith

theorem satisfiesSegmentCondition_cylOpenSet {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ) :
    (cylOpenSet Ω T).SatisfiesSegmentCondition := by
  rw [Set.satisfiesSegmentCondition_iff]
  by_cases hT : 0 < T
  · intro z₀ hz₀
    have hcl_sub := closure_cylOpenSet_subset Ω T
    have hz₀cl : z₀ ∈ closure (cylOpenSet Ω T) := frontier_subset_closure hz₀
    have hz₀not : z₀ ∉ cylOpenSet Ω T := by
      simpa [frontier, (isOpen_cylOpenSet hΩ.isOpen T).interior_eq] using hz₀.2
    have hz₀fst : z₀.fst ∈ closure Ω := (hcl_sub hz₀cl).1
    have hz₀snd : z₀.snd ∈ Icc 0 T := (hcl_sub hz₀cl).2
    have hcontST : Continuous (WithLp.prodContinuousLinearEquiv 2 ℝ
        (EuclideanSpace ℝ (Fin d)) ℝ) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ ℝ).continuous
    have hfst_cont : Continuous fun z : SpaceTime d => z.fst :=
      continuous_fst.comp hcontST
    have hsnd_cont : Continuous fun z : SpaceTime d => z.snd :=
      continuous_snd.comp hcontST
    by_cases hx₀ : z₀.fst ∈ Ω
    · have ht0orT : z₀.snd = 0 ∨ z₀.snd = T := by
        rcases lt_or_eq_of_le hz₀snd.1 with ht0 | ht0
        · rcases lt_or_eq_of_le hz₀snd.2 with htT | htT
          · exact False.elim (hz₀not (mem_cylOpenSet_iff.mpr ⟨hx₀, ht0, htT⟩))
          · exact Or.inr htT
        · exact Or.inl ht0.symm
      rcases ht0orT with ht0 | htT
      · refine ⟨{z : SpaceTime d | z.fst ∈ Ω ∧ z.snd < T / 2},
          (hΩ.isOpen.preimage hfst_cont).inter (isOpen_Iio.preimage hsnd_cont),
          ⟨hx₀, by rw [ht0]; positivity⟩, mkST 0 (T / 2), ?_, fun z hz s hs => ?_⟩
        · intro hy
          have := congrArg (fun p : SpaceTime d => p.snd) hy
          rw [mkST_snd, ← mkST_zero (d := d), mkST_snd] at this
          linarith [hT]
        · have hadd : z + s • mkST (0 : EuclideanSpace ℝ (Fin d)) (T / 2) =
              mkST z.fst (z.snd + s * (T / 2)) := by
            conv_lhs => rw [← mkST_fst_snd z, ← mkST_smul, ← mkST_add, smul_zero, add_zero]
          rw [hadd, mkST_mem_cylOpenSet_iff]
          have hzt : z.snd ∈ Icc 0 T := (hcl_sub hz.1).2
          have hzU : z.fst ∈ Ω ∧ z.snd < T / 2 := hz.2
          refine ⟨hzU.1, ?_, ?_⟩
          · nlinarith [hzt.1, hs.1, hT]
          · nlinarith [hzU.2, hs.2, hT]
      · refine ⟨{z : SpaceTime d | z.fst ∈ Ω ∧ T / 2 < z.snd},
          (hΩ.isOpen.preimage hfst_cont).inter (isOpen_Ioi.preimage hsnd_cont),
          ⟨hx₀, by rw [htT]; linarith⟩, mkST 0 (-(T / 2)), ?_, fun z hz s hs => ?_⟩
        · intro hy
          have := congrArg (fun p : SpaceTime d => p.snd) hy
          rw [mkST_snd, ← mkST_zero (d := d), mkST_snd] at this
          linarith [hT]
        · have hadd : z + s • mkST (0 : EuclideanSpace ℝ (Fin d)) (-(T / 2)) =
              mkST z.fst (z.snd + s * (-(T / 2))) := by
            conv_lhs => rw [← mkST_fst_snd z, ← mkST_smul, ← mkST_add, smul_zero, add_zero]
          rw [hadd, mkST_mem_cylOpenSet_iff]
          have hzt : z.snd ∈ Icc 0 T := (hcl_sub hz.1).2
          have hzU : z.fst ∈ Ω ∧ T / 2 < z.snd := hz.2
          refine ⟨hzU.1, ?_, ?_⟩
          · nlinarith [hzU.2, hs.2, hT]
          · nlinarith [hzt.2, hs.1, hT]
    · have hx₀_fr : z₀.fst ∈ frontier Ω :=
        ⟨hz₀fst, by rwa [hΩ.isOpen.interior_eq]⟩
      obtain ⟨V, φ, hV, hx₀V, hφ, _, hgrad, hchart⟩ :=
        (TauCeti.PDE.isSmoothBoundedDomain_iff.mp hΩ).2.2 z₀.fst hx₀_fr
      let g := gradient φ z₀.fst
      have hg_ne : g ≠ 0 := hgrad
      have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
      have hfd_at : fderiv ℝ φ z₀.fst (-g) < 0 := by
        have hfg : fderiv ℝ φ z₀.fst g = ‖g‖ ^ 2 := by
          rw [← InnerProductSpace.toDual_symm_apply]
          change ⟪gradient φ z₀.fst, g⟫_ℝ = ‖g‖ ^ 2
          rw [real_inner_self_eq_norm_sq]
        rw [map_neg, hfg]
        exact neg_lt_zero.mpr (sq_pos_of_pos hg_pos)
      have hfd_cont : Continuous (fun x => fderiv ℝ φ x (-g)) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hev : ∀ᶠ x in 𝓝 z₀.fst, x ∈ V ∧ fderiv ℝ φ x (-g) < 0 :=
        Filter.Eventually.and (hV.mem_nhds hx₀V)
          (hfd_cont.continuousAt.eventually (Iio_mem_nhds hfd_at))
      obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
      let ε : ℝ := r / (2 * ‖g‖)
      have hε : 0 < ε := div_pos hr (by positivity)
      let vx : EuclideanSpace ℝ (Fin d) := -ε • g
      have hvx_norm : ‖vx‖ = r / 2 := by
        simp only [vx, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε, ε]
        field_simp [hg_pos.ne']
      have hspace : ∀ x ∈ closure Ω ∩ Metric.ball z₀.fst (r / 2), ∀ s ∈ Ioo (0 : ℝ) 1,
          x + s • vx ∈ Ω := by
        intro x ⟨hxcl, hxball⟩ s hs
        have hseg : ∀ θ ∈ Icc (0 : ℝ) s, x + θ • vx ∈ Metric.ball z₀.fst r := fun θ hθ => by
          rw [Metric.mem_ball, dist_eq_norm]
          calc
            ‖x + θ • vx - z₀.fst‖ = ‖(x - z₀.fst) + θ • vx‖ := by
              congr 1; abel
            _ ≤ ‖x - z₀.fst‖ + ‖θ • vx‖ := norm_add_le _ _
            _ = dist x z₀.fst + θ * ‖vx‖ := by
              rw [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
            _ < r / 2 + 1 * (r / 2) := by
              have h1 : θ * ‖vx‖ ≤ 1 * (r / 2) := by
                rw [hvx_norm]
                exact mul_le_mul_of_nonneg_right (hθ.2.trans hs.2.le) (by positivity)
              linarith [Metric.mem_ball.mp hxball]
            _ = r := by ring
        have hxsV : x + s • vx ∈ V :=
          (hr_sub (hseg s ⟨hs.1.le, le_rfl⟩)).1
        have hxV : x ∈ V :=
          (hr_sub (by simpa using hseg 0 ⟨le_rfl, hs.1.le⟩)).1
        have hφx : φ x ≤ 0 := le_zero_of_definingChart hV hφ.continuous hchart hxcl hxV
        let γ : ℝ → ℝ := fun θ => φ (x + θ • vx)
        have hγ_deriv : ∀ θ ∈ Icc (0 : ℝ) s,
            HasDerivAt γ (ε * fderiv ℝ φ (x + θ • vx) (-g)) θ := by
          intro θ _
          have hline : HasDerivAt (fun t : ℝ => x + t • vx) vx θ := by
            simpa using ((hasDerivAt_id θ).smul_const vx).const_add x
          have hφd : HasFDerivAt φ (fderiv ℝ φ (x + θ • vx)) (x + θ • vx) :=
            (hφ.differentiable (by simp) _).hasFDerivAt
          have hcomp := hφd.comp_hasDerivAt θ hline
          have hvx_eq : fderiv ℝ φ (x + θ • vx) vx = ε * fderiv ℝ φ (x + θ • vx) (-g) := by
            simp only [vx, neg_smul, ← smul_neg, map_smul, smul_eq_mul]
          rwa [hvx_eq] at hcomp
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope γ
          (fun θ => ε * fderiv ℝ φ (x + θ • vx) (-g))
          hs.1 (fun θ hθ => (hγ_deriv θ hθ).continuousAt.continuousWithinAt)
          (fun θ hθ => hγ_deriv θ ⟨hθ.1.le, hθ.2.le⟩)
        have hc_neg : fderiv ℝ φ (x + c • vx) (-g) < 0 :=
          (hr_sub (hseg c ⟨hc.1.le, hc.2.le⟩)).2
        have hdiff_neg : (γ s - γ 0) / s < 0 := by
          simp only [sub_zero] at hslope
          rw [← hslope]
          exact mul_neg_of_pos_of_neg hε hc_neg
        have hγs_lt : γ s < γ 0 := by
          have := mul_neg_of_neg_of_pos hdiff_neg hs.1
          rw [div_mul_cancel₀ _ hs.1.ne'] at this
          linarith
        have hφ_neg : φ (x + s • vx) < 0 := by
          have h0 : γ 0 = φ x := by simp [γ]
          have hs' : γ s = φ (x + s • vx) := rfl
          linarith
        have hmem : x + s • vx ∈ V ∩ {y | φ y < 0} := ⟨hxsV, hφ_neg⟩
        rw [← hchart] at hmem
        exact hmem.2
      by_cases htside : z₀.snd ≤ T / 2
      · refine ⟨{z : SpaceTime d | z.fst ∈ Metric.ball z₀.fst (r / 2) ∧ z.snd < 2 * T / 3},
          ((Metric.isOpen_ball.preimage hfst_cont).inter (isOpen_Iio.preimage hsnd_cont)),
          ⟨Metric.mem_ball_self (half_pos hr), by linarith⟩, mkST vx (T / 3), ?_,
          fun z hz s hs => ?_⟩
        · intro hy
          have := congrArg (fun p : SpaceTime d => p.snd) hy
          rw [mkST_snd, ← mkST_zero (d := d), mkST_snd] at this
          linarith
        · have hadd : z + s • mkST vx (T / 3) =
              mkST (z.fst + s • vx) (z.snd + s * (T / 3)) := by
            conv_lhs => rw [← mkST_fst_snd z, ← mkST_smul, ← mkST_add]
          rw [hadd, mkST_mem_cylOpenSet_iff]
          have hzt : z.snd ∈ Icc 0 T := (hcl_sub hz.1).2
          have hzxf : z.fst ∈ closure Ω := (hcl_sub hz.1).1
          refine ⟨hspace z.fst ⟨hzxf, hz.2.1⟩ s hs, ?_, ?_⟩
          · nlinarith [hzt.1, hs.1, hT]
          · nlinarith [hz.2.2, hs.2, hT]
      · push Not at htside
        refine ⟨{z : SpaceTime d | z.fst ∈ Metric.ball z₀.fst (r / 2) ∧ T / 3 < z.snd},
          ((Metric.isOpen_ball.preimage hfst_cont).inter (isOpen_Ioi.preimage hsnd_cont)),
          ⟨Metric.mem_ball_self (half_pos hr), by linarith⟩, mkST vx (-(T / 3)), ?_,
          fun z hz s hs => ?_⟩
        · intro hy
          have := congrArg (fun p : SpaceTime d => p.snd) hy
          rw [mkST_snd, ← mkST_zero (d := d), mkST_snd] at this
          linarith
        · have hadd : z + s • mkST vx (-(T / 3)) =
              mkST (z.fst + s • vx) (z.snd + s * (-(T / 3))) := by
            conv_lhs => rw [← mkST_fst_snd z, ← mkST_smul, ← mkST_add]
          rw [hadd, mkST_mem_cylOpenSet_iff]
          have hzt : z.snd ∈ Icc 0 T := (hcl_sub hz.1).2
          have hzxf : z.fst ∈ closure Ω := (hcl_sub hz.1).1
          refine ⟨hspace z.fst ⟨hzxf, hz.2.1⟩ s hs, ?_, ?_⟩
          · nlinarith [hz.2.2, hs.2, hT]
          · nlinarith [hzt.2, hs.1, hT]
  · intro z₀ hz₀
    have hempty : cylOpenSet Ω T = ∅ := by
      ext z
      simp only [mem_cylOpenSet_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ h0 hT'
      exact hT (h0.trans hT')
    rw [hempty, frontier_empty] at hz₀
    exact False.elim hz₀

theorem denseRange_testFunction_cylOpen {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ) :
    DenseRange fun psi : 𝓓((⊤ : Opens (SpaceTime d)), ℝ) =>
      TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 psi) :=
  TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top_of_segmentCondition (by simp)
    (coe_cylOpen hΩ.isOpen T ▸ satisfiesSegmentCondition_cylOpenSet hΩ T)

theorem exists_testFunction_seq_tendsto_h1Cyl {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω) (T : ℝ)
    (u : H1Cyl hΩ.isOpen T N) :
    ∃ ψ : ℕ → Fin N → 𝓓((⊤ : Opens (SpaceTime d)), ℝ),
      ∀ i : Fin N, Tendsto
        (fun n => TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ n i)))
        atTop (𝓝 (u i)) := by
  have hd := Metric.denseRange_iff.mp (denseRange_testFunction_cylOpen hΩ T)
  choose φ hφ using fun (i : Fin N) (n : ℕ) => hd (u i) ((n + 1 : ℝ)⁻¹) (by positivity)
  refine ⟨fun n i => φ i n, fun i => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun n hn => ?_⟩
  refine lt_trans (by rw [dist_comm]; exact hφ i n) ?_
  calc
    (n + 1 : ℝ)⁻¹ = 1 / ((n : ℝ) + 1) := by rw [one_div]
    _ ≤ 1 / ((K : ℝ) + 1) := by
      gcongr
    _ < ε := hK

private theorem withLp_toLp_eq_sum_single {N : ℕ} (v : Fin N → ℝ) :
    WithLp.toLp 2 v = ∑ i : Fin N, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

theorem h1ValVec_memLp {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsOpen Ω} {T : ℝ}
    (u : H1Cyl hΩ T N) :
    MemLp (h1ValVec u) 2 (volume.restrict (cylOpenSet Ω T)) := by
  have hfun : h1ValVec u = fun z => ∑ i : Fin N,
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ)))
        (TauCeti.W1p.value (u i) z) := by
    funext z
    rw [h1ValVec_def, withLp_toLp_eq_sum_single]
    rfl
  rw [hfun, ← coe_cylOpen hΩ T]
  refine MeasureTheory.memLp_finsetSum Finset.univ fun i _ => ?_
  exact (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).comp_memLp
    (TauCeti.W1p.value (u i))

theorem h1PartialVec_memLp {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsOpen Ω}
    {T : ℝ} (u : H1Cyl hΩ T N) (k : Fin (d + 1)) :
    MemLp (h1PartialVec u k) 2 (volume.restrict (cylOpenSet Ω T)) := by
  have hfun : h1PartialVec u k = fun z => ∑ i : Fin N,
      ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (innerSL ℝ (stDir k))) (TauCeti.W1p.gradient (u i) z) := by
    funext z
    rw [h1PartialVec_def, withLp_toLp_eq_sum_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      real_inner_comm]
    rfl
  rw [hfun, ← coe_cylOpen hΩ T]
  refine MeasureTheory.memLp_finsetSum Finset.univ fun i _ => ?_
  exact ((ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))).comp
    (innerSL ℝ (stDir k))).comp_memLp (TauCeti.W1p.gradient (u i))

theorem tendsto_h1ValVec_L2 {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsOpen Ω}
    {T : ℝ} {uₙ : ℕ → H1Cyl hΩ T N} {u : H1Cyl hΩ T N}
    (hu : ∀ i : Fin N, Tendsto (fun n => uₙ n i) atTop (𝓝 (u i))) :
    Tendsto (fun n => ∫ z in cylOpenSet Ω T, ‖h1ValVec (uₙ n) z - h1ValVec u z‖ ^ 2)
      atTop (𝓝 0) := by
  let μ := volume.restrict (cylOpenSet Ω T)
  have hμ : μ = volume.restrict (cylOpen hΩ T : Set (SpaceTime d)) := by
    dsimp [μ]
    rw [coe_cylOpen]
  have hterm : ∀ n, ∫ z in cylOpenSet Ω T, ‖h1ValVec (uₙ n) z - h1ValVec u z‖ ^ 2 =
      ∑ i : Fin N, ‖TauCeti.W1p.value (uₙ n i) - TauCeti.W1p.value (u i)‖ ^ 2 := by
    intro n
    have hsub : ∀ z : SpaceTime d,
        ‖h1ValVec (uₙ n) z - h1ValVec u z‖ ^ 2 =
          ∑ i : Fin N, (TauCeti.W1p.value (uₙ n i) z - TauCeti.W1p.value (u i) z) ^ 2 := by
      intro z
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [PiLp.sub_apply, h1ValVec_apply, Real.norm_eq_abs, sq_abs]
    simp_rw [hsub]
    have hint : ∀ i : Fin N, Integrable
        (fun z => (TauCeti.W1p.value (uₙ n i) z - TauCeti.W1p.value (u i) z) ^ 2) μ := by
      intro i
      rw [hμ]
      have h0 : Integrable
          (fun z => ((TauCeti.W1p.value (uₙ n i) - TauCeti.W1p.value (u i)) z) ^ 2)
          (volume.restrict (cylOpen hΩ T : Set (SpaceTime d))) := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (Lp.memLp (TauCeti.W1p.value (uₙ n i) - TauCeti.W1p.value (u i))).integrable_norm_pow
            two_ne_zero
      refine h0.congr ?_
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (uₙ n i)) (TauCeti.W1p.value (u i))] with
        z hz
      rw [hz, Pi.sub_apply]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ => hint i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hμ]
    have hval_eq : TauCeti.W1p.value (uₙ n i - u i) =
        TauCeti.W1p.value (uₙ n i) - TauCeti.W1p.value (u i) := by
      rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply,
        map_sub]
    have hnorm : ∫ z in cylOpen hΩ T, (TauCeti.W1p.value (uₙ n i - u i) z) ^ 2 =
        ‖TauCeti.W1p.value (uₙ n i) - TauCeti.W1p.value (u i)‖ ^ 2 := by
      rw [← hval_eq]
      exact TauCeti.W1p.integral_value_sq_eq_norm_value_sq (uₙ n i - u i)
    rw [← hnorm]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_sub_ae (uₙ n i) (u i)] with z hz
    rw [hz, Pi.sub_apply]
  simp_rw [hterm]
  have hzero : (0 : ℝ) = ∑ _i : Fin N, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hv := (TauCeti.W1p.tendsto_iff_value_gradient.mp (hu i)).1
  have hnorm0 : Tendsto (fun n => ‖TauCeti.W1p.value (uₙ n i) - TauCeti.W1p.value (u i)‖)
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hv
  simpa using hnorm0.pow 2

theorem tendsto_h1PartialVec_L2 {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {hΩ : IsOpen Ω}
    {T : ℝ} {uₙ : ℕ → H1Cyl hΩ T N} {u : H1Cyl hΩ T N} (k : Fin (d + 1))
    (hu : ∀ i : Fin N, Tendsto (fun n => uₙ n i) atTop (𝓝 (u i))) :
    Tendsto (fun n => ∫ z in cylOpenSet Ω T, ‖h1PartialVec (uₙ n) k z - h1PartialVec u k z‖ ^ 2)
      atTop (𝓝 0) := by
  let μ := volume.restrict (cylOpenSet Ω T)
  have hint_lhs : ∀ n, Integrable
      (fun z => ‖h1PartialVec (uₙ n) k z - h1PartialVec u k z‖ ^ 2) μ := fun n => by
    have hm := (h1PartialVec_memLp (uₙ n) k).sub (h1PartialVec_memLp u k)
    simpa using hm.integrable_norm_pow two_ne_zero
  have hint_g : ∀ (n : ℕ) (i : Fin N), Integrable
      (fun z => ‖TauCeti.W1p.gradient (uₙ n i) z - TauCeti.W1p.gradient (u i) z‖ ^ 2) μ := by
    intro n i
    dsimp [μ]
    rw [← coe_cylOpen hΩ T]
    refine ((Lp.memLp (TauCeti.W1p.gradient (uₙ n i - u i))).integrable_norm_pow
      two_ne_zero).congr ?_
    have hsub := Lp.coeFn_sub (TauCeti.W1p.gradient (uₙ n i)) (TauCeti.W1p.gradient (u i))
    filter_upwards [hsub] with z hz
    rw [TauCeti.W1p.gradient_sub, hz, Pi.sub_apply]
  have hint_rhs : ∀ n, Integrable
      (fun z => ∑ i : Fin N,
        ‖TauCeti.W1p.gradient (uₙ n i) z - TauCeti.W1p.gradient (u i) z‖ ^ 2) μ := fun n =>
    MeasureTheory.integrable_finsetSum Finset.univ fun i _ => hint_g n i
  have hle : ∀ n, ∫ z in cylOpenSet Ω T, ‖h1PartialVec (uₙ n) k z - h1PartialVec u k z‖ ^ 2 ≤
      ∑ i : Fin N, ‖TauCeti.W1p.gradient (uₙ n i) - TauCeti.W1p.gradient (u i)‖ ^ 2 := by
    intro n
    have hpt : ∀ z : SpaceTime d,
        ‖h1PartialVec (uₙ n) k z - h1PartialVec u k z‖ ^ 2 ≤
          ∑ i : Fin N, ‖TauCeti.W1p.gradient (uₙ n i) z - TauCeti.W1p.gradient (u i) z‖ ^ 2 := by
      intro z
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [PiLp.sub_apply, h1PartialVec_apply, Real.norm_eq_abs, sq_abs, ← inner_sub_left]
      have hcs := abs_real_inner_le_norm
        (TauCeti.W1p.gradient (uₙ n i) z - TauCeti.W1p.gradient (u i) z) (stDir k)
      rw [norm_stDir, mul_one] at hcs
      exact sq_le_sq' (abs_le.mp hcs).1 (abs_le.mp hcs).2
    calc
      ∫ z in cylOpenSet Ω T, ‖h1PartialVec (uₙ n) k z - h1PartialVec u k z‖ ^ 2
        ≤ ∫ z in cylOpenSet Ω T,
            ∑ i : Fin N, ‖TauCeti.W1p.gradient (uₙ n i) z - TauCeti.W1p.gradient (u i) z‖ ^ 2 :=
          integral_mono (hint_lhs n) (hint_rhs n) hpt
      _ = ∑ i : Fin N, ∫ z in cylOpenSet Ω T,
            ‖TauCeti.W1p.gradient (uₙ n i) z - TauCeti.W1p.gradient (u i) z‖ ^ 2 :=
          MeasureTheory.integral_finsetSum Finset.univ fun i _ => hint_g n i
      _ = ∑ i : Fin N, ‖TauCeti.W1p.gradient (uₙ n i) - TauCeti.W1p.gradient (u i)‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← coe_cylOpen hΩ T]
          have hnorm : ∫ z in cylOpen hΩ T,
              ‖TauCeti.W1p.gradient (uₙ n i - u i) z‖ ^ 2 =
              ‖TauCeti.W1p.gradient (uₙ n i) - TauCeti.W1p.gradient (u i)‖ ^ 2 := by
            rw [← TauCeti.W1p.gradient_sub]
            exact TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (uₙ n i - u i)
          rw [← hnorm]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient (uₙ n i))
            (TauCeti.W1p.gradient (u i))] with z hz
          rw [TauCeti.W1p.gradient_sub, hz, Pi.sub_apply]
  have hnonneg : ∀ n, (0 : ℝ) ≤
      ∫ z in cylOpenSet Ω T, ‖h1PartialVec (uₙ n) k z - h1PartialVec u k z‖ ^ 2 := fun n =>
    integral_nonneg fun _ => sq_nonneg _
  have hrhs_tend : Tendsto
      (fun n => ∑ i : Fin N, ‖TauCeti.W1p.gradient (uₙ n i) - TauCeti.W1p.gradient (u i)‖ ^ 2)
      atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∑ _i : Fin N, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    have hg := (TauCeti.W1p.tendsto_iff_value_gradient.mp (hu i)).2
    have hnorm0 :
        Tendsto (fun n => ‖TauCeti.W1p.gradient (uₙ n i) - TauCeti.W1p.gradient (u i)‖)
          atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hg
    simpa using hnorm0.pow 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_tend hnonneg hle

theorem h1ValVec_ofTestFunction_ae {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (T : ℝ) (ψ : Fin N → 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    let u : H1Cyl hΩ T N := WithLp.toLp 2 fun i =>
      TauCeti.W1p.restrictL (le_top : cylOpen hΩ T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i))
    h1ValVec u =ᵐ[volume.restrict (cylOpenSet Ω T)]
      fun z => WithLp.toLp 2 fun i => (ψ i : SpaceTime d → ℝ) z := by
  intro u
  have hcomp : ∀ i : Fin N, ∀ᵐ z ∂volume.restrict (cylOpenSet Ω T),
      TauCeti.W1p.value (u i) z = (ψ i : SpaceTime d → ℝ) z := fun i => by
    rw [← coe_cylOpen hΩ T]
    exact TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : cylOpen hΩ T ≤ ⊤) (ψ i)
  rw [← Filter.eventually_all] at hcomp
  filter_upwards [hcomp] with z hz
  ext i
  rw [h1ValVec_apply, hz i]

theorem h1PartialVec_ofTestFunction_ae {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (T : ℝ) (ψ : Fin N → 𝓓((⊤ : Opens (SpaceTime d)), ℝ))
    (k : Fin (d + 1)) :
    let u : H1Cyl hΩ T N := WithLp.toLp 2 fun i =>
      TauCeti.W1p.restrictL (le_top : cylOpen hΩ T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i))
    h1PartialVec u k =ᵐ[volume.restrict (cylOpenSet Ω T)]
      fun z => WithLp.toLp 2 fun i => stDeriv k (ψ i : SpaceTime d → ℝ) z := by
  intro u
  have hcomp : ∀ i : Fin N, ∀ᵐ z ∂volume.restrict (cylOpenSet Ω T),
      TauCeti.W1p.gradient (u i) z = _root_.gradient (ψ i : SpaceTime d → ℝ) z := fun i => by
    rw [← coe_cylOpen hΩ T]
    have h1 := TauCeti.W1p.gradient_restrictL_ae (mu := volume) (p := 2)
      (le_top : cylOpen hΩ T ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i))
    have h2 : ∀ᵐ z ∂volume.restrict (cylOpen hΩ T : Set (SpaceTime d)),
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ i)) z =
          _root_.gradient (ψ i : SpaceTime d → ℝ) z :=
      ae_restrict_of_ae (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (ψ i))
    filter_upwards [h1, h2] with z hz1 hz2
    exact hz1.trans hz2
  rw [← Filter.eventually_all] at hcomp
  filter_upwards [hcomp] with z hz
  ext i
  rw [h1PartialVec_apply, hz i, _root_.gradient, InnerProductSpace.toDual_symm_apply, ← stDeriv_def]

end SegmentConditionAndDensity

end Papers.arxiv_2110_12465
