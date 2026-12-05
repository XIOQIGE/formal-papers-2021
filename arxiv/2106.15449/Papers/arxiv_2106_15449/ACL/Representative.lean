module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Creutz, Nikita Evseev, "An approach to
   metric space valued Sobolev maps via weak* derivatives", arXiv:2106.15449v1,
   https://arxiv.org/abs/2106.15449v1, DOI: https://doi.org/10.1515/agms-2023-0107. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15449.ACL.CoordLines

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# ACL Representatives of Weakly Differentiable Functions

Constructs coordinate-line ACL representatives of real-valued Sobolev functions via bump
mollification and orthogonal line slicing, together with line-restriction integrability.

## Main declarations

- `Papers.arxiv_2106_15449.ae_forall_intervalIntegrable_coordLine`.
- `Papers.arxiv_2106_15449.exists_acl_rep_of_hasWeakLineDerivOn`.
- `Papers.arxiv_2106_15449.exists_acl_rep_of_hasWeakFDerivOn`.
- `Papers.arxiv_2106_15449.exists_acl_rep_abs_sub_le_integral_of_hasWeakFDerivOn`.

## Source correspondence

Infrastructure supporting Sections 3 and 4 of `main.tex`
(`arXiv:2106.15449v1`), specifically Lemma 3.3, Proposition 3.4, and
Proposition 3.5.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_15449

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Interval NNReal Topology

/-! ### Coordinate box cover and interval integrability along lines -/

section BoxCover

private abbrev BoxIdx {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n))) (j : Fin n) :=
  {p : ℕ × ℚ × ℚ × ℚ //
    0 < p.2.1 ∧ p.2.2.1 < p.2.2.2 ∧
      (TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)) ''
        (closedBall (denseSeq (ℝ ∙ coordUnit j)ᗮ p.1) (p.2.1 : ℝ) ×ˢ
          Icc (p.2.2.1 : ℝ) (p.2.2.2 : ℝ)) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))}

private def boxCenter {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : (ℝ ∙ coordUnit j)ᗮ :=
  denseSeq (ℝ ∙ coordUnit j)ᗮ m.1.1

private def boxRadius {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : ℝ :=
  (m.1.2.1 : ℝ)

private def boxLeft {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : ℝ :=
  (m.1.2.2.1 : ℝ)

private def boxRight {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : ℝ :=
  (m.1.2.2.2 : ℝ)

private lemma boxRadius_pos {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : 0 < boxRadius m :=
  Rat.cast_pos.2 m.2.1

private lemma boxLeft_lt_boxRight {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : boxLeft m < boxRight m :=
  Rat.cast_lt.2 m.2.2.1

private def boxClosedRect {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : Set ((ℝ ∙ coordUnit j)ᗮ × ℝ) :=
  closedBall (boxCenter m) (boxRadius m) ×ˢ Icc (boxLeft m) (boxRight m)

private def boxOpenRect {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : Set ((ℝ ∙ coordUnit j)ᗮ × ℝ) :=
  ball (boxCenter m) (boxRadius m) ×ˢ Ioo (boxLeft m) (boxRight m)

private def boxCompact {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : Set (EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)) '' boxClosedRect m

private def boxOpen {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : Set (EuclideanSpace ℝ (Fin n)) :=
  (TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)) '' boxOpenRect m

private lemma boxOpenRect_subset_boxClosedRect {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n} (m : BoxIdx Ω j) :
    boxOpenRect m ⊆ boxClosedRect m :=
  Set.prod_mono ball_subset_closedBall Ioo_subset_Icc_self

private lemma boxCompact_subset_opens {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : boxCompact m ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
  m.2.2.2

private lemma boxOpen_subset_boxCompact {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {j : Fin n} (m : BoxIdx Ω j) : boxOpen m ⊆ boxCompact m :=
  image_mono (boxOpenRect_subset_boxClosedRect m)

private lemma isCompact_boxCompact {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : IsCompact (boxCompact m) :=
  ((isCompact_closedBall (boxCenter m) (boxRadius m)).prod isCompact_Icc).image
    (TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)).continuous

private lemma isOpen_boxOpen {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    (m : BoxIdx Ω j) : IsOpen (boxOpen m) :=
  (TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)).toHomeomorph.isOpenMap _
    (isOpen_ball.prod isOpen_Ioo)

private lemma exists_mem_boxOpenRect {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} {j : Fin n}
    {y : (ℝ ∙ coordUnit j)ᗮ} {t : ℝ}
    (hyt : coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ m : BoxIdx Ω j, (y, t) ∈ boxOpenRect m := by
  let Φ := TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)
  have hΦopen : IsOpen (Φ ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    Ω.isOpen.preimage Φ.continuous
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hΦopen (y, t) <| by
    simpa [Φ, coordLine_eq_orthogonalLineEquiv] using hyt
  obtain ⟨r, hr0, hrη⟩ := exists_rat_btwn (half_pos hη)
  obtain ⟨a, haη, hat⟩ := exists_rat_btwn (sub_lt_self t hη)
  obtain ⟨b, htb, hbη⟩ := exists_rat_btwn (lt_add_of_pos_right t hη)
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
  obtain ⟨k, hk⟩ := (denseRange_denseSeq (ℝ ∙ coordUnit j)ᗮ).exists_dist_lt y hrpos
  have hsub : Φ '' (closedBall (denseSeq (ℝ ∙ coordUnit j)ᗮ k) (r : ℝ) ×ˢ
      Icc (a : ℝ) (b : ℝ)) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro _ ⟨⟨y', t'⟩, ⟨hy', ht'⟩, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · calc dist y' y ≤ dist y' (denseSeq (ℝ ∙ coordUnit j)ᗮ k) +
            dist (denseSeq (ℝ ∙ coordUnit j)ᗮ k) y := dist_triangle _ _ _
        _ < (r : ℝ) + (r : ℝ) :=
          add_lt_add_of_le_of_lt (mem_closedBall.1 hy') (dist_comm y _ ▸ hk)
        _ < η := by linarith
    · rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
  refine ⟨⟨(k, r, a, b), Rat.cast_pos.1 hrpos, Rat.cast_lt.1 (hat.trans htb), hsub⟩, ?_⟩
  exact ⟨by simpa [Metric.mem_ball, boxCenter, boxRadius] using hk, ⟨hat, htb⟩⟩

private lemma exists_mem_boxOpen {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))} (j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ m : BoxIdx Ω j, x ∈ boxOpen m := by
  let Φ := TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)
  obtain ⟨m, hm⟩ := exists_mem_boxOpenRect (Ω := Ω) (j := j) (y := (Φ.symm x).1)
    (t := (Φ.symm x).2) (by dsimp only [Φ]; rwa [coordLine_orthogonalLineEquiv_symm])
  exact ⟨m, (Φ.symm x), hm, Φ.apply_symm_apply x⟩

/-- A function locally integrable on an open set `Ω ⊆ EuclideanSpace ℝ (Fin n)` is
interval-integrable on every compact segment of almost every coordinate line in `Ω`. -/
theorem ae_forall_intervalIntegrable_coordLine {n : ℕ} {F : Type*}
    [NormedAddCommGroup F]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {g : EuclideanSpace ℝ (Fin n) → F}
    (hg : LocallyIntegrableOn g Ω volume) (j : Fin n) :
    ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
      (∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      IntervalIntegrable (fun τ ↦ g (coordLine j y τ)) volume a b := by
  have hΦ := TauCeti.measurePreserving_orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)
  have hm (m : BoxIdx Ω j) : ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume,
      Integrable (fun τ ↦ (boxCompact m).indicator g (coordLine j y τ)) volume := by
    have hint : Integrable ((boxCompact m).indicator g) volume :=
      (hg.integrableOn_compact_subset (boxCompact_subset_opens m)
        (isCompact_boxCompact m)).integrable_indicator (isCompact_boxCompact m).measurableSet
    simpa only [Function.comp_apply, coordLine_eq_orthogonalLineEquiv] using
      (hΦ.integrable_comp_of_integrable hint).prod_right_ae
  filter_upwards [ae_all_iff.2 hm] with y hy a b hab hsub
  have hcov : Icc a b ⊆
      ⋃ m : {m : BoxIdx Ω j // y ∈ ball (boxCenter m) (boxRadius m)},
        Ioo (boxLeft m.1) (boxRight m.1) := by
    intro t ht
    obtain ⟨m, hm1, hm2⟩ := exists_mem_boxOpenRect (hsub t ht)
    exact mem_iUnion.2 ⟨⟨m, hm1⟩, hm2⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun m : {m : BoxIdx Ω j // y ∈ ball (boxCenter m) (boxRadius m)} ↦
      Ioo (boxLeft m.1) (boxRight m.1))
    (fun _ ↦ isOpen_Ioo) hcov
  have hIntOn : IntegrableOn (fun τ ↦ g (coordLine j y τ)) (Icc a b) volume := by
    refine (integrableOn_finset_iUnion.2 fun m _ ↦ ?_).mono_set hs
    have heq : EqOn (fun τ ↦ (boxCompact m.1).indicator g (coordLine j y τ))
        (fun τ ↦ g (coordLine j y τ)) (Ioo (boxLeft m.1) (boxRight m.1)) := by
      intro τ hτ
      refine indicator_of_mem ?_ _
      exact ⟨(y, τ), ⟨ball_subset_closedBall m.2, Ioo_subset_Icc_self hτ⟩,
        (coordLine_eq_orthogonalLineEquiv j y τ).symm⟩
    exact ((hy m.1).integrableOn).congr_fun heq measurableSet_Ioo
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hIntOn

end BoxCover

/-! ### ACL representatives of weakly differentiable functions -/

section ACLRepresentative

private lemma hasDerivAt_of_hasLineDerivAt_coordLine {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ} {j : Fin n}
    {y : (ℝ ∙ coordUnit j)ᗮ} {t : ℝ}
    (h : HasLineDerivAt ℝ f c (coordLine j y t) (coordUnit j)) :
    HasDerivAt (fun s ↦ f (coordLine j y s)) c t := by
  have h0 : HasDerivAt (fun r : ℝ ↦ f (coordLine j y t + r • coordUnit j)) c 0 := h
  have h2 : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id' t).sub_const t
  have hcomp := h0.comp_of_eq t h2 (sub_self t).symm
  simp only [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_apply]
  congr 1
  simp only [coordLine_def, sub_smul]
  abel

private lemma exists_rep_on_box {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u u' : EuclideanSpace ℝ (Fin n) → ℝ} {j : Fin n}
    (h : TauCeti.HasWeakLineDerivOn volume Ω u u' (coordUnit j)) (m : BoxIdx Ω j) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      w =ᵐ[volume.restrict (boxOpen m)] u ∧
      ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume,
        y ∈ ball (boxCenter m) (boxRadius m) →
          ContinuousOn (fun t ↦ w (coordLine j y t)) (Icc (boxLeft m) (boxRight m)) ∧
          (fun t ↦ w (coordLine j y t)) =ᵐ[volume.restrict (Ioo (boxLeft m) (boxRight m))]
            (fun t ↦ u (coordLine j y t)) ∧
          IntegrableOn (fun τ ↦ u' (coordLine j y τ)) (Icc (boxLeft m) (boxRight m)) volume ∧
          ∀ s ∈ Icc (boxLeft m) (boxRight m), ∀ t ∈ Icc (boxLeft m) (boxRight m),
            w (coordLine j y t) - w (coordLine j y s) = ∫ τ in s..t, u' (coordLine j y τ) := by
  let e := coordUnit j
  let he := norm_coordUnit j
  let K := boxCompact m
  have hKc : IsCompact K := isCompact_boxCompact m
  obtain ⟨δ, hδ, hδΩ⟩ := hKc.exists_cthickening_subset_open Ω.isOpen (boxCompact_subset_opens m)
  let O : Opens (EuclideanSpace ℝ (Fin n)) := ⟨thickening δ K, isOpen_thickening⟩
  have hKO : K ⊆ (O : Set (EuclideanSpace ℝ (Fin n))) := self_subset_thickening hδ K
  have hOc : (O : Set (EuclideanSpace ℝ (Fin n))) ⊆ cthickening δ K :=
    thickening_subset_cthickening δ K
  have hOΩ : O ≤ Ω := hOc.trans hδΩ
  have huO : Integrable ((O : Set (EuclideanSpace ℝ (Fin n))).indicator u) volume :=
    ((h.locallyIntegrableOn.integrableOn_compact_subset hδΩ hKc.cthickening).mono_set
      hOc).integrable_indicator O.isOpen.measurableSet
  have hu'O : Integrable ((O : Set (EuclideanSpace ℝ (Fin n))).indicator u') volume :=
    ((h.locallyIntegrableOn_deriv.integrableOn_compact_subset hδΩ hKc.cthickening).mono_set
      hOc).integrable_indicator O.isOpen.measurableSet
  let u₀ := (O : Set (EuclideanSpace ℝ (Fin n))).indicator u
  let u'₀ := (O : Set (EuclideanSpace ℝ (Fin n))).indicator u'
  have hδ2 : 0 < δ / 2 := half_pos hδ
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ContDiffBump.shrinking hδ2
  have hφ_tendsto : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking hδ2
  let v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦
    u₀ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ k).normed volume
  let v' : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦
    u'₀ ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] (φ k).normed volume
  have hv'_cont (k : ℕ) : Continuous (v' k) :=
    (φ k).hasCompactSupport_normed.continuous_convolution_right _ hu'O.locallyIntegrable
      (φ k).continuous_normed
  have hv_ftc (k : ℕ) {y : (ℝ ∙ e)ᗮ} (hy : y ∈ closedBall (boxCenter m) (boxRadius m))
      {s t : ℝ} (hs : s ∈ Icc (boxLeft m) (boxRight m))
      (ht : t ∈ Icc (boxLeft m) (boxRight m)) :
      v k (coordLine j y t) - v k (coordLine j y s) = ∫ τ in s..t, v' k (coordLine j y τ) := by
    have hderiv : ∀ τ ∈ uIcc s t,
        HasDerivAt (fun r ↦ v k (coordLine j y r)) (v' k (coordLine j y τ)) τ := by
      intro τ hτ
      have hτIcc : τ ∈ Icc (boxLeft m) (boxRight m) := uIcc_subset_Icc hs ht hτ
      have hxK : coordLine j y τ ∈ K :=
        ⟨(y, τ), ⟨hy, hτIcc⟩, (coordLine_eq_orthogonalLineEquiv j y τ).symm⟩
      have hsupp : ∀ z ∈ tsupport ((φ k).normed volume), coordLine j y τ - z ∈ O := by
        intro z hz
        rw [(φ k).tsupport_normed_eq, mem_closedBall_zero_iff] at hz
        have hdist : dist (coordLine j y τ - z) (coordLine j y τ) < δ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          have hle : (φ k).rOut ≤ δ / 2 := by
            simpa [φ, ContDiffBump.rOut_shrinking] using div_le_self hδ2.le (by linarith)
          exact hz.trans_lt (hle.trans_lt (half_lt_self hδ))
        exact ball_subset_thickening hxK δ hdist
      exact hasDerivAt_of_hasLineDerivAt_coordLine
        ((h.mono hOΩ).indicator.hasLineDerivAt_convolution_right huO.locallyIntegrable
          ((φ k).normed volume) (φ k).contDiff_normed (φ k).hasCompactSupport_normed
          (coordLine j y τ) hsupp)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((hv'_cont k).comp (continuous_coordLine j y)).intervalIntegrable s t)).symm
  have hconv_u : Tendsto (fun k ↦ ∫⁻ x, ‖v k x - u₀ x‖ₑ ∂volume) atTop (𝓝 0) := by
    simpa only [v, convolution_flip] using
      TauCeti.tendsto_lintegral_enorm_normed_convolution_sub hφ_tendsto huO
  have hconv_u' : Tendsto (fun k ↦ ∫⁻ x, ‖v' k x - u'₀ x‖ₑ ∂volume) atTop (𝓝 0) := by
    simpa only [v', convolution_flip] using
      TauCeti.tendsto_lintegral_enorm_normed_convolution_sub hφ_tendsto hu'O
  have hm_u (k : ℕ) : AEMeasurable (fun x ↦ ‖v k x - u₀ x‖ₑ) volume :=
    (((φ k).hasCompactSupport_normed.continuous_convolution_right _ huO.locallyIntegrable
      (φ k).continuous_normed).aestronglyMeasurable.sub huO.aestronglyMeasurable).eNorm
  obtain ⟨φ₁, hφ₁, h_ae_x⟩ :=
    TauCeti.exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral hm_u hconv_u
  have hm_u' (l : ℕ) : AEMeasurable (fun x ↦ ‖v' (φ₁ l) x - u'₀ x‖ₑ) volume :=
    (((hv'_cont (φ₁ l)).aestronglyMeasurable.sub hu'O.aestronglyMeasurable).eNorm)
  obtain ⟨φ₂, hφ₂, h_ae_line_u'⟩ :=
    TauCeti.exists_strictMono_ae_tendsto_lintegral_line e he hm_u'
      (hconv_u'.comp hφ₁.tendsto_atTop)
  let kSub : ℕ → ℕ := φ₁ ∘ φ₂
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ limUnder atTop (fun p ↦ v (kSub p) x)
  have hw_tendsto : ∀ᵐ x ∂volume, Tendsto (fun p ↦ v (kSub p) x) atTop (𝓝 (u₀ x)) := by
    filter_upwards [h_ae_x] with x hx
    have hsub : Tendsto (fun p ↦ ‖v (kSub p) x - u₀ x‖ₑ) atTop (𝓝 0) :=
      hx.comp hφ₂.tendsto_atTop
    rw [tendsto_iff_edist_tendsto_0]
    simpa only [eDist_eq_eNorm_sub] using hsub
  have hw_ae_u₀ : w =ᵐ[volume] u₀ := by
    filter_upwards [hw_tendsto] with x hx
    exact hx.limUnder_eq
  have hw_ae_open : w =ᵐ[volume.restrict (boxOpen m)] u := by
    filter_upwards [ae_restrict_of_ae hw_ae_u₀, ae_restrict_mem (isOpen_boxOpen m).measurableSet]
      with x hxw hxO
    rw [hxw]
    exact indicator_of_mem (hKO (boxOpen_subset_boxCompact m hxO)) u
  have hΦ := TauCeti.measurePreserving_orthogonalLineEquiv e he
  have h_ae_line_u'Int : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
      Integrable (fun τ ↦ u'₀ (coordLine j y τ)) volume := by
    simpa only [Function.comp_apply, coordLine_eq_orthogonalLineEquiv] using
      (hΦ.integrable_comp_of_integrable hu'O).prod_right_ae
  have h_ae_line_conv_u : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
      ∀ᵐ τ : ℝ ∂volume, Tendsto (fun p ↦ v (kSub p) (coordLine j y τ)) atTop
        (𝓝 (u₀ (coordLine j y τ))) := by
    have hnull : {x | ¬ Tendsto (fun p ↦ v (kSub p) x) atTop (𝓝 (u₀ x))} =ᵐ[volume]
        (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
      ae_eq_empty.2 hw_tendsto
    filter_upwards [TauCeti.ae_lineSection_eq e he hnull] with y hy
    filter_upwards [hy] with τ hτ
    by_contra hneg
    have hmem : τ ∈ {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • e ∈
        {x | ¬ Tendsto (fun p ↦ v (kSub p) x) atTop (𝓝 (u₀ x))}} := by
      simpa only [mem_ofPred, coordLine_def] using hneg
    have hfalse : τ ∈ (∅ : Set ℝ) := hτ.mp hmem
    exact hfalse
  have h_ae_line_diff_int (p : ℕ) : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume,
      Integrable (fun τ ↦ v' (kSub p) (coordLine j y τ) - u'₀ (coordLine j y τ)) volume := by
    have hint_p : Integrable (fun x ↦ v' (kSub p) x - u'₀ x) volume := by
      have h1 : Integrable (v' (kSub p)) volume := by
        simpa only [v', convolution_flip] using
          ((φ (kSub p)).integrable_normed.integrable_convolution
            (ContinuousLinearMap.lsmul ℝ ℝ) hu'O)
      exact h1.sub hu'O
    simpa only [Function.comp_apply, coordLine_eq_orthogonalLineEquiv] using
      (hΦ.integrable_comp_of_integrable hint_p).prod_right_ae
  refine ⟨w, hw_ae_open, ?_⟩
  filter_upwards [h_ae_line_u'Int, h_ae_line_u', h_ae_line_conv_u,
    ae_all_iff.2 h_ae_line_diff_int]
    with y hy_u'Int hy_l1 hy_pt hy_diffInt hy_ball
  have hy_c : y ∈ closedBall (boxCenter m) (boxRadius m) := ball_subset_closedBall hy_ball
  have hcoord_memO : ∀ τ ∈ Icc (boxLeft m) (boxRight m),
      coordLine j y τ ∈ (O : Set (EuclideanSpace ℝ (Fin n))) := fun τ hτ ↦
    hKO ⟨(y, τ), ⟨hy_c, hτ⟩, (coordLine_eq_orthogonalLineEquiv j y τ).symm⟩
  have hu'Icc :
      IntegrableOn (fun τ ↦ u' (coordLine j y τ)) (Icc (boxLeft m) (boxRight m)) volume := by
    have heq : EqOn (fun τ ↦ u'₀ (coordLine j y τ)) (fun τ ↦ u' (coordLine j y τ))
        (Icc (boxLeft m) (boxRight m)) := fun τ hτ ↦ indicator_of_mem (hcoord_memO τ hτ) u'
    exact hy_u'Int.integrableOn.congr_fun heq measurableSet_Icc
  have hpos : 0 < volume (Ioo (boxLeft m) (boxRight m)) := by
    simp [Real.volume_Ioo, boxLeft_lt_boxRight m]
  obtain ⟨t₀, ht₀Ioo, ht₀_conv⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne' (ae_restrict_of_ae hy_pt)
  have ht₀Icc : t₀ ∈ Icc (boxLeft m) (boxRight m) := Ioo_subset_Icc_self ht₀Ioo
  have ht₀_tendsto : Tendsto (fun p ↦ v (kSub p) (coordLine j y t₀)) atTop
      (𝓝 (u (coordLine j y t₀))) := by
    have heq0 : u₀ (coordLine j y t₀) = u (coordLine j y t₀) :=
      indicator_of_mem (hcoord_memO t₀ ht₀Icc) u
    exact heq0 ▸ ht₀_conv
  have hw_tendsto_t : ∀ t ∈ Icc (boxLeft m) (boxRight m),
      Tendsto (fun p ↦ v (kSub p) (coordLine j y t)) atTop
        (𝓝 (u (coordLine j y t₀) + ∫ τ in t₀..t, u' (coordLine j y τ))) := by
    intro t ht
    have hInt_err : Tendsto (fun p ↦ ∫ τ in t₀..t, v' (kSub p) (coordLine j y τ)) atTop
        (𝓝 (∫ τ in t₀..t, u' (coordLine j y τ))) := by
      have hint_u'0 : IntervalIntegrable (fun τ ↦ u'₀ (coordLine j y τ)) volume t₀ t :=
        hy_u'Int.intervalIntegrable
      have heq_int : ∫ τ in t₀..t, u' (coordLine j y τ) =
          ∫ τ in t₀..t, u'₀ (coordLine j y τ) := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        exact (indicator_of_mem (hcoord_memO τ (uIcc_subset_Icc ht₀Icc ht hτ)) u').symm
      rw [heq_int, tendsto_iff_norm_sub_tendsto_zero]
      have hbound (p : ℕ) :
          ‖(∫ τ in t₀..t, v' (kSub p) (coordLine j y τ)) -
              ∫ τ in t₀..t, u'₀ (coordLine j y τ)‖ ≤
            (∫⁻ τ : ℝ,
              ‖v' (kSub p) (coordLine j y τ) - u'₀ (coordLine j y τ)‖ₑ ∂volume).toReal := by
        rw [← intervalIntegral.integral_sub
          (f := fun τ ↦ v' (kSub p) (coordLine j y τ))
          (g := fun τ ↦ u'₀ (coordLine j y τ))
          (((hv'_cont (kSub p)).comp (continuous_coordLine j y)).intervalIntegrable t₀ t) hint_u'0]
        refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
        rw [← integral_norm_eq_lintegral_eNorm (hy_diffInt p).aestronglyMeasurable]
        exact setIntegral_le_integral (hy_diffInt p).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
      have hy_l1' : Tendsto (fun p ↦ ∫⁻ τ : ℝ,
          ‖v' (kSub p) (coordLine j y τ) - u'₀ (coordLine j y τ)‖ₑ ∂volume) atTop (𝓝 0) := by
        simpa only [mem_ofPred, kSub, Function.comp_apply, e, coordLine_def] using hy_l1
      have hreal : Tendsto (fun p ↦ (∫⁻ τ : ℝ,
          ‖v' (kSub p) (coordLine j y τ) - u'₀ (coordLine j y τ)‖ₑ ∂volume).toReal) atTop (𝓝 0) :=
        ENNReal.toReal_zero ▸ (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hy_l1'
      exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hreal
    have hrewrite : (fun p ↦ v (kSub p) (coordLine j y t)) =
        fun p ↦ v (kSub p) (coordLine j y t₀) + ∫ τ in t₀..t, v' (kSub p) (coordLine j y τ) := by
      funext p
      linarith [hv_ftc (kSub p) hy_c ht₀Icc ht]
    rw [hrewrite]
    exact ht₀_tendsto.add hInt_err
  have hw_eq : ∀ t ∈ Icc (boxLeft m) (boxRight m),
      w (coordLine j y t) = u (coordLine j y t₀) + ∫ τ in t₀..t, u' (coordLine j y τ) :=
    fun t ht ↦ (hw_tendsto_t t ht).limUnder_eq
  refine ⟨?_, ?_, hu'Icc, ?_⟩
  · have hcont : ContinuousOn
        (fun t ↦ u (coordLine j y t₀) + ∫ τ in t₀..t, u' (coordLine j y τ))
        (Icc (boxLeft m) (boxRight m)) :=
      continuousOn_const.add
        (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
          (hu'Icc.mono_set Ioo_subset_Icc_self) ht₀Icc)
    exact hcont.congr fun t ht ↦ hw_eq t ht
  · filter_upwards [ae_restrict_of_ae hy_pt, ae_restrict_mem measurableSet_Ioo] with t ht_conv htIoo
    have htIcc : t ∈ Icc (boxLeft m) (boxRight m) := Ioo_subset_Icc_self htIoo
    have ht_w := hw_eq t htIcc ▸ hw_tendsto_t t htIcc
    have heq_t : u₀ (coordLine j y t) = u (coordLine j y t) :=
      indicator_of_mem (hcoord_memO t htIcc) u
    have ht_u : Tendsto (fun p ↦ v (kSub p) (coordLine j y t)) atTop (𝓝 (u (coordLine j y t))) :=
      heq_t ▸ ht_conv
    exact tendsto_nhds_unique ht_w ht_u
  · intro s hs t ht
    rw [hw_eq t ht, hw_eq s hs, add_sub_add_left_eq_sub]
    have hsub (r : ℝ) (hr : r ∈ Icc (boxLeft m) (boxRight m)) :
        IntervalIntegrable (fun τ ↦ u' (coordLine j y τ)) volume t₀ r := by
      rcases le_total t₀ r with htr | hrt
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le htr).2
          (hu'Icc.mono_set (Icc_subset_Icc ht₀Icc.1 hr.2))
      · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hrt).2
          (hu'Icc.mono_set (Icc_subset_Icc hr.1 ht₀Icc.2))).symm
    exact intervalIntegral.integral_interval_sub_left (hsub t ht) (hsub s hs)

/-- **ACL representative of a function with a weak coordinate derivative.**
If `u` has weak directional derivative `u'` along `coordUnit j` on `Ω`, then `u` agrees a.e. on
`Ω` with a function `uRep` that is ACL along `coordUnit j` and satisfies the fundamental theorem of
calculus on every compact subinterval of almost every coordinate line in `Ω`. -/
theorem exists_acl_rep_of_hasWeakLineDerivOn {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u u' : EuclideanSpace ℝ (Fin n) → ℝ} {j : Fin n}
    (h : TauCeti.HasWeakLineDerivOn volume Ω u u' (coordUnit j)) :
    ∃ uRep : EuclideanSpace ℝ (Fin n) → ℝ,
      uRep =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u ∧
      IsACLAlong Ω j uRep ∧
      ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
        (∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        IntervalIntegrable (fun τ ↦ u' (coordLine j y τ)) volume a b ∧
          ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
            uRep (coordLine j y t) - uRep (coordLine j y s) =
              ∫ τ in s..t, u' (coordLine j y τ) := by
  classical
  choose w hw_open hw_line using fun m : BoxIdx Ω j ↦ exists_rep_on_box h m
  let uRep : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    if hx : ∃ m : BoxIdx Ω j, x ∈ boxOpen m then w (Classical.choose hx) x else 0
  have huRep_ae : uRep =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u := by
    rw [EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    have hnull_m (m : BoxIdx Ω j) : volume {x ∈ boxOpen m | w m x ≠ u x} = 0 := by
      have h' := (ae_restrict_iff' (isOpen_boxOpen m).measurableSet).1 (hw_open m)
      simpa only [ae_iff, Classical.not_imp] using h'
    have hsub : {x | ¬ (x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) → uRep x = u x)} ⊆
        ⋃ m : BoxIdx Ω j, {x ∈ boxOpen m | w m x ≠ u x} := by
      intro x hx
      simp only [mem_ofPred, not_imp] at hx
      obtain ⟨hxΩ, hxne⟩ := hx
      obtain ⟨m, hm⟩ := exists_mem_boxOpen j hxΩ
      have hex : ∃ m' : BoxIdx Ω j, x ∈ boxOpen m' := ⟨m, hm⟩
      refine mem_iUnion.2 ⟨Classical.choose hex, Classical.choose_spec hex, ?_⟩
      simpa only [uRep, hex, ↓reduceDIte] using hxne
    exact measure_mono_null hsub (measure_iUnion_null hnull_m)
  have huRep_lines : ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
      (∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
      IntervalIntegrable (fun τ ↦ u' (coordLine j y τ)) volume a b ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
          uRep (coordLine j y t) - uRep (coordLine j y s) = ∫ τ in s..t, u' (coordLine j y τ) := by
    filter_upwards [ae_all_iff.2 hw_line] with y hy
    have hglue (m : BoxIdx Ω j) (hm : y ∈ ball (boxCenter m) (boxRadius m)) :
        EqOn (fun t ↦ uRep (coordLine j y t)) (fun t ↦ w m (coordLine j y t))
          (Ioo (boxLeft m) (boxRight m)) := by
      intro t ht
      have hex : ∃ m' : BoxIdx Ω j, coordLine j y t ∈ boxOpen m' :=
        ⟨m, (y, t), ⟨hm, ht⟩, (coordLine_eq_orthogonalLineEquiv j y t).symm⟩
      let m' := Classical.choose hex
      obtain ⟨⟨y', t'⟩, ⟨hy', ht'⟩, hpt⟩ := Classical.choose_spec hex
      have h1 : (y', t') = (y, t) :=
        (TauCeti.orthogonalLineEquiv (coordUnit j) (norm_coordUnit j)).injective <| by
          simpa only [← coordLine_eq_orthogonalLineEquiv] using hpt
      have hyeq : y' = y := congrArg Prod.fst h1
      have hteq : t' = t := congrArg Prod.snd h1
      subst hyeq hteq
      have heq_ae : (fun s ↦ w m' (coordLine j y' s)) =ᵐ[volume.restrict
          (Ioo (boxLeft m) (boxRight m) ∩ Ioo (boxLeft m') (boxRight m'))]
          (fun s ↦ w m (coordLine j y' s)) := by
        have h1' : (fun s ↦ w m' (coordLine j y' s)) =ᵐ[volume.restrict
            (Ioo (boxLeft m) (boxRight m) ∩ Ioo (boxLeft m') (boxRight m'))]
            (fun s ↦ u (coordLine j y' s)) :=
          ae_restrict_of_ae_restrict_of_subset inter_subset_right (hy m' hy').2.1
        have h2' : (fun s ↦ w m (coordLine j y' s)) =ᵐ[volume.restrict
            (Ioo (boxLeft m) (boxRight m) ∩ Ioo (boxLeft m') (boxRight m'))]
            (fun s ↦ u (coordLine j y' s)) :=
          ae_restrict_of_ae_restrict_of_subset inter_subset_left (hy m hm).2.1
        exact h1'.trans h2'.symm
      have h_eqon := Measure.eqOn_open_of_ae_eq heq_ae (isOpen_Ioo.inter isOpen_Ioo)
        ((hy m' hy').1.mono (inter_subset_right.trans Ioo_subset_Icc_self))
        ((hy m hm).1.mono (inter_subset_left.trans Ioo_subset_Icc_self)) ⟨ht, ht'⟩
      simpa only [uRep, hex, ↓reduceDIte] using h_eqon
    have huRep_cont : ContinuousOn (fun t ↦ uRep (coordLine j y t))
        {t : ℝ | coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))} := by
      intro t ht
      obtain ⟨m, hm1, hm2⟩ := exists_mem_boxOpenRect ht
      have hcont_m : ContinuousAt (fun s ↦ w m (coordLine j y s)) t :=
        ((hy m hm1).1.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hm2)
      have hcont_uRep : ContinuousAt (fun s ↦ uRep (coordLine j y s)) t :=
        hcont_m.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hm2)
          fun s hs ↦ (hglue m hm1 hs).symm)
      exact hcont_uRep.continuousWithinAt
    intro a b hab hsub
    have hcov : Icc a b ⊆
        ⋃ m : {m : BoxIdx Ω j // y ∈ ball (boxCenter m) (boxRadius m)},
          Ioo (boxLeft m.1) (boxRight m.1) := by
      intro t ht
      obtain ⟨m, hm1, hm2⟩ := exists_mem_boxOpenRect (hsub t ht)
      exact mem_iUnion.2 ⟨⟨m, hm1⟩, hm2⟩
    obtain ⟨sc, hsc⟩ := isCompact_Icc.elim_finite_subcover
      (fun m : {m : BoxIdx Ω j // y ∈ ball (boxCenter m) (boxRadius m)} ↦
        Ioo (boxLeft m.1) (boxRight m.1))
      (fun _ ↦ isOpen_Ioo) hcov
    have hint_ab : IntervalIntegrable (fun τ ↦ u' (coordLine j y τ)) volume a b := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 ?_
      exact (integrableOn_finset_iUnion.2 fun m _ ↦
        ((hy m.1 m.2).2.2.1).mono_set Ioo_subset_Icc_self).mono_set hsc
    refine ⟨hint_ab, ?_⟩
    rcases hab.eq_or_lt with heq | hlt
    · intro s hs t ht
      obtain rfl : s = t := le_antisymm (hs.2.trans (heq ▸ ht.1)) (ht.2.trans (heq ▸ hs.1))
      simp
    have hprim_eq : ∀ t ∈ Icc a b,
        uRep (coordLine j y t) = uRep (coordLine j y a) + ∫ τ in a..t, u' (coordLine j y τ) := by
      let P : ℝ → ℝ := fun t ↦ uRep (coordLine j y a) + ∫ τ in a..t, u' (coordLine j y τ)
      let d : ℝ → ℝ := fun t ↦ uRep (coordLine j y t) - P t
      have hd_cont : ContinuousOn d (Icc a b) :=
        (huRep_cont.mono hsub).sub (continuousOn_const.add
          (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
            ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hint_ab)
            (left_mem_Icc.2 hab)))
      have hd_loc_const : ∀ t ∈ Ioo a b, ∀ᶠ s in 𝓝 t, d s = d t := by
        intro t ht
        obtain ⟨m, hm1, hm2⟩ := exists_mem_boxOpenRect (hsub t (Ioo_subset_Icc_self ht))
        have hnhds : Ioo a b ∩ Ioo (boxLeft m) (boxRight m) ∈ 𝓝 t :=
          (isOpen_Ioo.inter isOpen_Ioo).mem_nhds ⟨ht, hm2⟩
        filter_upwards [hnhds] with s hs
        have hsIcc : s ∈ Icc (boxLeft m) (boxRight m) := Ioo_subset_Icc_self hs.2
        have htIcc : t ∈ Icc (boxLeft m) (boxRight m) := Ioo_subset_Icc_self hm2
        have hs_ab : s ∈ Icc a b := Ioo_subset_Icc_self hs.1
        have ht_ab : t ∈ Icc a b := Ioo_subset_Icc_self ht
        have hs_eq : uRep (coordLine j y s) = w m (coordLine j y s) := hglue m hm1 hs.2
        have ht_eq : uRep (coordLine j y t) = w m (coordLine j y t) := hglue m hm1 hm2
        have hu_diff : uRep (coordLine j y s) - uRep (coordLine j y t) =
            ∫ τ in t..s, u' (coordLine j y τ) := by
          rw [hs_eq, ht_eq]
          exact (hy m hm1).2.2.2 t htIcc s hsIcc
        have hP_diff : P s - P t = ∫ τ in t..s, u' (coordLine j y τ) := by
          simp only [P, add_sub_add_left_eq_sub]
          exact intervalIntegral.integral_interval_sub_left
            (hint_ab.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hs_ab)))
            (hint_ab.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ ht_ab)))
        dsimp only [d]
        linarith
      have hd_deriv : ∀ t ∈ Ioo a b, deriv d t = 0 := fun t ht ↦
        ((hasDerivAt_const t (d t)).congr_of_eventuallyEq (hd_loc_const t ht)).deriv
      have hd_diff : DifferentiableOn ℝ d (Ioo a b) := fun t ht ↦
        ((hasDerivAt_const t (d t)).congr_of_eventuallyEq
          (hd_loc_const t ht)).differentiableAt.differentiableWithinAt
      obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        hd_diff hd_deriv
      have hc_Icc : EqOn d (fun _ ↦ c) (Icc a b) :=
        EqOn.of_subset_closure hc hd_cont continuousOn_const Ioo_subset_Icc_self
          (closure_Ioo hlt.ne).ge
      have hda : d a = 0 := by simp [d, P]
      intro t ht
      have hdt : d t = 0 := by rw [hc_Icc ht, ← hc_Icc (left_mem_Icc.2 hab), hda]
      exact sub_eq_zero.1 hdt
    intro s hs t ht
    rw [hprim_eq t ht, hprim_eq s hs, add_sub_add_left_eq_sub]
    exact intervalIntegral.integral_interval_sub_left
      (hint_ab.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ ht)))
      (hint_ab.mono_set (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ hs)))
  refine ⟨uRep, huRep_ae, ?_, huRep_lines⟩
  rw [isACLAlong_iff]
  filter_upwards [huRep_lines] with y hy a b hab hsub
  obtain ⟨hint_ab, hftc⟩ := hy a b hab hsub
  have hconst :=
    (LipschitzWith.const (uRep (coordLine j y a))).lipschitzOnWith.absolutelyContinuousOnInterval
      (a := a) (b := b)
  refine (hconst.add (hint_ab.absolutelyContinuousOnInterval_intervalIntegral'
    left_mem_uIcc)).congr fun t ht ↦ ?_
  simp only [Pi.add_apply]
  linarith [hftc a (left_mem_Icc.2 hab) t (uIcc_of_le hab ▸ ht)]

/-- **Real Sobolev functions have ACL representatives along every coordinate direction.**
If `u` has weak Fréchet derivative `D` on `Ω`, then for every `j : Fin n`, `u` agrees a.e. on `Ω`
with a function `uRep` that is ACL along `coordUnit j` and satisfies the fundamental theorem of
calculus against `τ ↦ D (coordLine j y τ) (coordUnit j)` on every compact subinterval of almost
every coordinate line in `Ω`. -/
theorem exists_acl_rep_of_hasWeakFDerivOn {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (h : TauCeti.HasWeakFDerivOn volume Ω u D) (j : Fin n) :
    ∃ uRep : EuclideanSpace ℝ (Fin n) → ℝ,
      uRep =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u ∧
      IsACLAlong Ω j uRep ∧
      ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
        (∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) →
        IntervalIntegrable (fun τ ↦ D (coordLine j y τ) (coordUnit j)) volume a b ∧
          ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
            uRep (coordLine j y t) - uRep (coordLine j y s) =
              ∫ τ in s..t, D (coordLine j y τ) (coordUnit j) :=
  exists_acl_rep_of_hasWeakLineDerivOn (h.hasWeakLineDerivOn (coordUnit j))

/-- **Upper-gradient bound along coordinate lines for ACL representatives.**
If `g : EuclideanSpace ℝ (Fin n) → ℝ` is locally integrable on `Ω` and bounds
`|D x (coordUnit j)|` a.e. on `Ω`, then the ACL representative `uRep` satisfies
`|uRep (coordLine j y t) - uRep (coordLine j y s)| ≤ ∫ τ in s..t, g (coordLine j y τ)` on every
compact segment inside almost every coordinate line in `Ω`. -/
theorem exists_acl_rep_abs_sub_le_integral_of_hasWeakFDerivOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : TauCeti.HasWeakFDerivOn volume Ω u D) (hg : LocallyIntegrableOn g Ω volume)
    (j : Fin n) (hbound : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      |D x (coordUnit j)| ≤ g x) :
    ∃ uRep : EuclideanSpace ℝ (Fin n) → ℝ,
      uRep =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u ∧
      IsACLAlong Ω j uRep ∧
      ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ a b : ℝ, a ≤ b →
        coordLine j y '' Icc a b ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        IntervalIntegrable (fun τ ↦ g (coordLine j y τ)) volume a b ∧
          ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
            |uRep (coordLine j y t) - uRep (coordLine j y s)| ≤
              ∫ τ in s..t, g (coordLine j y τ) := by
  obtain ⟨uRep, huRep_ae, huRep_acl, huRep_ftc⟩ := exists_acl_rep_of_hasWeakFDerivOn h j
  have hnull : {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | ¬ |D x (coordUnit j)| ≤ g x} =ᵐ[volume]
      (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [ae_eq_empty]
    have h' := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hbound
    simpa only [ae_iff, Classical.not_imp] using h'
  have h_ae_bound : ∀ᵐ y : (ℝ ∙ coordUnit j)ᗮ ∂volume, ∀ᵐ τ : ℝ ∂volume,
      coordLine j y τ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        |D (coordLine j y τ) (coordUnit j)| ≤ g (coordLine j y τ) := by
    filter_upwards [TauCeti.ae_lineSection_eq (coordUnit j) (norm_coordUnit j) hnull] with y hy
    filter_upwards [hy] with τ hτ hmem
    by_contra hneg
    have hbad : τ ∈ {t : ℝ | (y : EuclideanSpace ℝ (Fin n)) + t • coordUnit j ∈
        {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | ¬ |D x (coordUnit j)| ≤ g x}} := by
      simpa only [mem_ofPred, coordLine_def] using And.intro hmem hneg
    have hfalse : τ ∈ (∅ : Set ℝ) := hτ.mp hbad
    exact hfalse
  refine ⟨uRep, huRep_ae, huRep_acl, ?_⟩
  filter_upwards [huRep_ftc, ae_forall_intervalIntegrable_coordLine hg j, h_ae_bound]
    with y hy_ftc hy_gInt hy_bound a b hab himg
  have hsub : ∀ t ∈ Icc a b, coordLine j y t ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    image_subset_iff.1 himg
  obtain ⟨hDInt, hftc⟩ := hy_ftc a b hab hsub
  have hgInt := hy_gInt a b hab hsub
  refine ⟨hgInt, fun s hs t ht hst ↦ ?_⟩
  rw [hftc s hs t ht]
  have hst_sub : uIcc s t ⊆ uIcc a b := uIcc_subset_uIcc (uIcc_of_le hab ▸ hs) (uIcc_of_le hab ▸ ht)
  have hD_st : IntervalIntegrable (fun τ ↦ |D (coordLine j y τ) (coordUnit j)|) volume s t :=
    (hDInt.mono_set hst_sub).abs
  have hg_st : IntervalIntegrable (fun τ ↦ g (coordLine j y τ)) volume s t :=
    hgInt.mono_set hst_sub
  refine (intervalIntegral.abs_integral_le_integral_abs hst).trans ?_
  refine intervalIntegral.integral_mono_ae_restrict hst hD_st hg_st ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hy_bound] with τ hτ hτIcc
  exact hτ (hsub τ (Icc_subset_Icc hs.1 ht.2 hτIcc))

end ACLRepresentative

end Papers.arxiv_2106_15449
