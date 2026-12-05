module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Kunze, "A second look at the Kurth
   solution in galactic dynamics", arXiv:2107.01541, https://arxiv.org/abs/2107.01541 (Kinetic
   and Related Models, DOI: 10.3934/krm.2021028). Original paper copyright (c) 2021 Markus Kunze,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Papers.arxiv_2107_01541.PointTransformation

import Papers.arxiv_2107_01541.ForceMatching
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Kurth Rigidity Theorem and Explicit Time-Dependent Scale Recovery

Formalizes the main rigidity theorem (`\ref{mainthm}`) and radial potential recovery on
`closure I` (as well as `[0, R_max]` when `I = (0, R_max)`) in Markus Kunze, *A second look at the
Kurth solution in galactic dynamics* (`arXiv:2107.01541`). Non-vacuity instantiation on the
periodic Kurth family `kurthFamily (1 / 2)` lives in `Papers.«arxiv-2107.01541».RigidityWitness`.

## Main declarations

* `Papers.«arxiv-2107.01541».activePlanarSupport`,
  `Papers.«arxiv-2107.01541».activePlanarSupport_def`,
  `Papers.«arxiv-2107.01541».mem_activePlanarSupport_iff`,
  `Papers.«arxiv-2107.01541».activePlanarSupport_zero_left`: open planar active support
  `{(R', P') | 0 < R' ∧ ∃ β > 0, Qtilde(e(R', P', β), β) > 0}`.
* `Papers.«arxiv-2107.01541».kurth_rigidity_theorem`: Theorem `\ref{mainthm}` on an arbitrary
  open preconnected radial support set `I ⊆ (0, ∞)` (both bounded `(0, R_max)` and unbounded
  `(0, ∞)`), deriving `∂_{p_r} R = 0` on the open active preimage
  `Z_t⁻¹(activePlanarSupport Qtilde uQ)`, `uQ'(r) = α r` on `closure I` with `α = uQ''(0)`,
  `R(t, r, p_r) = r / φ(t)` and `P(t, r, p_r) = φ(t) p_r - φ'(t) r` on the active preimage, and
  `IsKurthScaleODE α φ`.
* `Papers.«arxiv-2107.01541».kurth_rigidity_profile_on_closure`,
  `Papers.«arxiv-2107.01541».kurth_rigidity_profile_on_Icc`: integration of `uQ'(r) = α r` to
  `uQ r = α * r ^ 2 / 2 + uQ 0` on `closure I` and on `[0, R_max]`.

## Source correspondence

* `main.tex`:
  * Section 1, Theorem `\ref{mainthm}` (lines 287--316).
  * Section 2, synthesis of `(\ref{ziss})`--`(\ref{sepi})` (lines 361--650).

## Formalization Notes

* See `Papers/arxiv_2107_01541/Errata.lean` and `README.md` (`## Formalization Notes`) for
  boundary-assumption remarks concerning non-stationarity (`R(t, r) ≢ r`), support-restricted
  potential identification `uQ'(r) = α r`, and non-unit Jacobian constants `det DZ(0) = c ≠ 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_01541

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Interval Laplacian Real RealInnerProductSpace Topology

section KurthRigidityTheorem

/-- Open active planar support
`{(R', P') | 0 < R' ∧ ∃ β > 0, 0 < Qtilde(P'^2/2 + uQ R' + β/(2 R'^2), β)}` obtained by
projecting the positive support of `jeansPhaseFunc Qtilde uQ` onto `(R', P')`. -/
def activePlanarSupport (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {w : ℝ × ℝ | 0 < w.1 ∧ ∃ β > 0, 0 < Qtilde (w.2 ^ 2 / 2 + uQ w.1 + β / (2 * w.1 ^ 2)) β}

/-- Definitional unfolding of `Papers.«arxiv-2107.01541».activePlanarSupport`. -/
theorem activePlanarSupport_def (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ) :
    activePlanarSupport Qtilde uQ =
      {w : ℝ × ℝ | 0 < w.1 ∧ ∃ β > 0, 0 < Qtilde (w.2 ^ 2 / 2 + uQ w.1 + β / (2 * w.1 ^ 2)) β} :=
  rfl

/-- Membership characterization for `Papers.«arxiv-2107.01541».activePlanarSupport`. -/
@[simp, grind =] theorem mem_activePlanarSupport_iff (Qtilde : ℝ → ℝ → ℝ) (uQ : ℝ → ℝ)
    (w : ℝ × ℝ) : w ∈ activePlanarSupport Qtilde uQ ↔
      0 < w.1 ∧ ∃ β > 0, 0 < Qtilde (w.2 ^ 2 / 2 + uQ w.1 + β / (2 * w.1 ^ 2)) β := Iff.rfl

/-- Empty active planar support when `Qtilde = 0`. -/
@[simp, grind =] theorem activePlanarSupport_zero_left (uQ : ℝ → ℝ) :
    activePlanarSupport 0 uQ = ∅ := by
  ext w; simp

private lemma isOpen_activePlanarSupport {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    (huQ_cont : ContinuousOn uQ (Set.Ici 0))
    (hQ_open : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ 0 < Qtilde q.1 q.2}) :
    IsOpen (activePlanarSupport Qtilde uQ) := by
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨R₀, P₀⟩ ⟨hR₀, β, hβ, hQpos⟩
  have hcont_at : ContinuousAt (fun w : ℝ × ℝ ↦
      (w.2 ^ 2 / 2 + uQ w.1 + β / (2 * w.1 ^ 2), β)) (R₀, P₀) := by
    have huQ_at : ContinuousAt (fun w : ℝ × ℝ ↦ uQ w.1) (R₀, P₀) :=
      (huQ_cont.continuousAt (Ici_mem_nhds hR₀)).comp continuousAt_fst
    refine ContinuousAt.prodMk ?_ continuousAt_const
    exact (((continuousAt_snd.pow 2).div_const 2).add huQ_at).add
      (continuousAt_const.div (continuousAt_const.mul (continuousAt_fst.pow 2))
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hR₀.ne')))
  have hnhds : ((fun w : ℝ × ℝ ↦ (w.2 ^ 2 / 2 + uQ w.1 + β / (2 * w.1 ^ 2), β)) ⁻¹'
      {q : ℝ × ℝ | 0 < q.2 ∧ 0 < Qtilde q.1 q.2}) ∩ (Set.Ioi 0 ×ˢ Set.univ) ∈ 𝓝 (R₀, P₀) :=
    Filter.inter_mem (hcont_at.preimage_mem_nhds (hQ_open.mem_nhds ⟨hβ, hQpos⟩))
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hR₀, Set.mem_univ _⟩)
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := _root_.mem_nhds_iff.mp hnhds
  exact ⟨U, fun w hw ↦ ⟨(hU_sub hw).2.1, β, hβ, (hU_sub hw).1.2⟩, hU_open, hU_mem⟩

private lemma exists_three_betas_of_mem_activePlanarSupport {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    (hQ_open : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ 0 < Qtilde q.1 q.2})
    {R' P' : ℝ} (hw : (R', P') ∈ activePlanarSupport Qtilde uQ) :
    ∃ β : Fin 3 → ℝ, (∀ i, 0 < β i) ∧ Function.Injective β ∧
      ∀ i, 0 < Qtilde (P' ^ 2 / 2 + uQ R' + β i / (2 * R' ^ 2)) (β i) := by
  obtain ⟨_, β₀, hβ₀, hQ₀⟩ := hw
  have hcont : Continuous (fun b : ℝ ↦ (P' ^ 2 / 2 + uQ R' + b / (2 * R' ^ 2), b)) := by fun_prop
  have hopen_b : IsOpen {b : ℝ | 0 < b ∧ 0 < Qtilde (P' ^ 2 / 2 + uQ R' + b / (2 * R' ^ 2)) b} :=
    hQ_open.preimage hcont
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_b β₀ ⟨hβ₀, hQ₀⟩
  let β : Fin 3 → ℝ := fun i ↦ β₀ + ((i : ℕ) + 1 : ℝ) * (δ / 4)
  refine ⟨β, fun i ↦ by positivity, fun i j hij ↦ ?_, fun i ↦ (hball ?_).2⟩
  · dsimp only [β] at hij
    have hmul := mul_right_cancel₀ (by linarith : δ / 4 ≠ 0) (add_left_cancel hij)
    exact Fin.ext (Nat.cast_injective (add_right_cancel hmul))
  · rw [Metric.mem_ball, Real.dist_eq]
    dsimp only [β]
    have hi : ((i : ℕ) + 1 : ℝ) ≤ 3 := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hpos : 0 < ((i : ℕ) + 1 : ℝ) * (δ / 4) := by positivity
    have hle : ((i : ℕ) + 1 : ℝ) * (δ / 4) ≤ 3 * (δ / 4) :=
      mul_le_mul_of_nonneg_right hi (by positivity)
    rw [add_sub_cancel_left, abs_of_pos hpos]
    linarith

private lemma u_profile_c1_of_vp {U : Vec3 → ℝ} {u : ℝ → ℝ}
    (hU : ∀ x : Vec3, U x = u ‖x‖) (hU_c1 : ContDiff ℝ 1 U) :
    ContDiffOn ℝ 1 u (Set.Ici 0) := by
  let e₀ : Vec3 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hcomp : ContDiff ℝ 1 (fun r : ℝ ↦ U (r • e₀)) :=
    hU_c1.comp ((contDiff_id : ContDiff ℝ 1 id).smul contDiff_const)
  exact hcomp.contDiffOn.congr fun r (hr : 0 ≤ r) ↦ by
    rw [hU (r • e₀), norm_smul, he₀, mul_one, Real.norm_of_nonneg hr]

private lemma spatialDensity_spherical_radial_eq {f : ℝ → Vec3 → Vec3 → ℝ}
    {F : ℝ → ℝ → ℝ → ℝ → ℝ} {t : ℝ} {e₀ : Vec3} (he₀ : ‖e₀‖ = 1)
    (hf : ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3,
      f t x v = F t ‖x‖ (TauCeti.radialMomentum (x, v)) (angMomSq x v)) (y : Vec3) :
    spatialDensity f t y = spatialDensity f t (‖y‖ • e₀) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hnx : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let u₁ : Vec3 := ‖y‖⁻¹ • y; have hu₁ : ‖u₁‖ = 1 := by simp [u₁, norm_smul, hy]
    let idx0 : Fin (Module.finrank ℝ Vec3) := ⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩
    obtain ⟨f₁, hf₁⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval u₁ idx0
    obtain ⟨f₂, hf₂⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval e₀ idx0
    let pCongr : EuclideanSpace ℝ (Fin (Module.finrank ℝ Vec3)) ≃ₗᵢ[ℝ] Vec3 :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr finrank_euclideanSpace_fin)
    let T₁ := f₁.trans pCongr; let T₂ := f₂.trans pCongr
    have hT_single : ∀ {u : Vec3} (T : Vec3 ≃ₗᵢ[ℝ] Vec3) (g : Vec3 ≃ₗᵢ[ℝ] _),
        T = g.trans pCongr → ‖u‖ = 1 → (g u).ofLp idx0 = 1 → T u = EuclideanSpace.single 0 1 := by
      intro u T g hTg hu hgu
      have h0 : T u 0 = 1 := by
        rw [hTg]; exact (congrArg (fun j ↦ (g u).ofLp j) (Fin.ext rfl)).trans hgu
      have hnorm : ‖T u‖ ^ 2 = 1 := by rw [T.norm_map, hu, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h0] at hnorm
      have h12 : (T u 1) ^ 2 + (T u 2) ^ 2 = 0 := by
        simp only [Real.norm_eq_abs, sq_abs, one_pow] at hnorm; linarith
      have h1 : T u 1 = 0 := by nlinarith [sq_nonneg (T u 1), sq_nonneg (T u 2)]
      have h2 : T u 2 = 0 := by nlinarith [sq_nonneg (T u 1), sq_nonneg (T u 2)]
      ext i; fin_cases i <;> simp [h0, h1, h2]
    have hT1 := hT_single T₁ f₁ rfl hu₁ (by simpa [hu₁] using (hf₁ u₁).symm)
    have hT2 := hT_single T₂ f₂ rfl he₀ (by simpa [he₀] using (hf₂ e₀).symm)
    let T : Vec3 ≃ₗᵢ[ℝ] Vec3 := T₁.trans T₂.symm
    have hTu1 : T u₁ = e₀ := show T₂.symm (T₁ u₁) = e₀ by rw [hT1, ← hT2, T₂.symm_apply_apply]
    have hy_eq : y = ‖y‖ • u₁ := by simp [u₁, smul_smul, hnx.ne']
    have hTy : T y = ‖y‖ • e₀ := by conv_lhs => rw [hy_eq, map_smul, hTu1]
    have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero)
    have hye_ne : ‖y‖ • e₀ ≠ 0 := smul_ne_zero hnx.ne' he₀_ne
    have hnorm_ye : ‖‖y‖ • e₀‖ = ‖y‖ := by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hnx.le]
    rw [spatialDensity_def, spatialDensity_def,
      ← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding (f t (‖y‖ • e₀))]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hf y hy v, hf (‖y‖ • e₀) hye_ne (T v), hnorm_ye, ← hTy,
      TauCeti.radialMomentum_apply, TauCeti.radialMomentum_apply, angMomSq_def, angMomSq_def,
      T.inner_map_map, T.norm_map, T.norm_map]

private lemma integrableOn_radial_Icc_of_div_norm {ρ₀ : ℝ → ℝ}
    (hint : Integrable (fun y : Vec3 ↦ ρ₀ ‖y‖ / ‖y - 0‖)) (r_top : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s ^ 2 * ρ₀ s) (Set.Icc 0 r_top) := by
  have hprod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere
    (fun y : Vec3 ↦ ρ₀ ‖y‖ / ‖y - 0‖) hint).1
  have hIoi_int_pow : Integrable (fun s : Set.Ioi (0 : ℝ) ↦
      ∫ θ : Metric.sphere (0 : Vec3) 1, ρ₀ ‖(s : ℝ) • (θ : Vec3)‖ / ‖(s : ℝ) • (θ : Vec3) - 0‖
        ∂(volume : Measure Vec3).toSphere) (Measure.volumeIoiPow 2) := by
    simpa [finrank_euclideanSpace_fin] using hprod.integral_prod_right
  have hIoi_int_raw : IntegrableOn (fun s : ℝ ↦ s ^ 2 *
      ∫ θ : Metric.sphere (0 : Vec3) 1, ρ₀ ‖s • (θ : Vec3)‖ / ‖s • (θ : Vec3) - 0‖
        ∂(volume : Measure Vec3).toSphere) (Set.Ioi (0 : ℝ)) volume := by
    have hsmul : Integrable (fun s : Set.Ioi (0 : ℝ) ↦ Real.toNNReal ((s : ℝ) ^ 2) •
        ∫ θ : Metric.sphere (0 : Vec3) 1, ρ₀ ‖(s : ℝ) • (θ : Vec3)‖ / ‖(s : ℝ) • (θ : Vec3) - 0‖
          ∂(volume : Measure Vec3).toSphere) (volume.comap Subtype.val) := by
      rwa [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul'] at hIoi_int_pow
      · fun_prop
      · exact ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr
      (hsmul.congr (ae_of_all _ fun s ↦ by
        change Real.toNNReal ((s : ℝ) ^ 2) • _ = (s : ℝ) ^ 2 * _
        rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _), smul_eq_mul]))
  have h4pi : IntegrableOn (fun s : ℝ ↦ 4 * π * (s * ρ₀ s)) (Set.Ioi 0) volume := by
    refine hIoi_int_raw.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    dsimp only
    have hnorm : ∀ θ : Metric.sphere (0 : Vec3) 1, ‖s • (θ : Vec3)‖ = s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.le]
    have hconst : (∫ θ : Metric.sphere (0 : Vec3) 1, ρ₀ ‖s • (θ : Vec3)‖ / ‖s • (θ : Vec3) - 0‖
        ∂(volume : Measure Vec3).toSphere) = 4 * π * (ρ₀ s / s) := by
      simp_rw [sub_zero, hnorm, integral_const, smul_eq_mul, volume_toSphere_fin_three]
    rw [hconst]; field_simp [hs.ne']
  have hs_int : IntegrableOn (fun s : ℝ ↦ s * ρ₀ s) (Set.Ioc 0 r_top) volume := by
    have h1 : IntegrableOn (fun s : ℝ ↦ (4 * π)⁻¹ * (4 * π * (s * ρ₀ s)))
        (Set.Ioc 0 r_top) volume :=
      (h4pi.mono_set (show Set.Ioc 0 r_top ⊆ Set.Ioi 0 from fun _ h ↦ h.1)).const_mul (4 * π)⁻¹
    exact h1.congr_fun (fun s _ ↦ by dsimp only; field_simp [Real.pi_ne_zero]) measurableSet_Ioc
  have hid_bdd : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 r_top), ‖s‖ ≤ max 0 r_top := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun s hs ↦ by
      rw [Real.norm_of_nonneg hs.1.le]; exact hs.2.trans (le_max_right 0 r_top)
  have hs2_int : IntegrableOn (fun s : ℝ ↦ s ^ 2 * ρ₀ s) (Set.Ioc 0 r_top) volume := by
    have hm : IntegrableOn (fun s : ℝ ↦ s * (s * ρ₀ s)) (Set.Ioc 0 r_top) volume :=
      Integrable.bdd_mul hs_int measurable_id.aestronglyMeasurable hid_bdd
    exact hm.congr_fun (fun s _ ↦ by dsimp only; ring) measurableSet_Ioc
  exact (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr hs2_int

private lemma integrableOn_truncated_profile {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {e₀ : Vec3} {R_top : ℝ} (he₀ : ‖e₀‖ = 1)
    (huQ_cont : ContinuousOn uQ (Set.Ici 0))
    (hQtilde_meas : Measurable (Function.uncurry Qtilde))
    (hQtilde_nn : ∀ e β : ℝ, 0 ≤ β → 0 ≤ Qtilde e β)
    (hQ_int_all : ∀ R' : ℝ, 0 < R' →
      Integrable (fun v : Vec3 ↦ jeansPhaseFunc Qtilde uQ (R' • e₀) v))
    (hQ_int_Icc : IntegrableOn
      (fun R' ↦ R' ^ 2 * ∫ v : Vec3, jeansPhaseFunc Qtilde uQ (R' • e₀) v)
      (Set.Icc 0 R_top)) :
    IntegrableOn (Function.uncurry fun R' P' : ℝ ↦
      if 0 < R' then ∫ β in Set.Ioi (0 : ℝ), Qtilde (P' ^ 2 / 2 + uQ R' + β / (2 * R' ^ 2)) β
      else 0) (Set.Ioo 0 R_top ×ˢ Set.univ) := by
  let uQ₀ : ℝ → ℝ := (Set.Ici (0 : ℝ)).indicator uQ
  have huQ₀_meas : Measurable uQ₀ := by
    refine measurable_of_restrict_of_restrict_compl (s := Set.Ici (0 : ℝ)) measurableSet_Ici ?_ ?_
    · have h1 : (Set.Ici (0 : ℝ)).domRestrict uQ₀ = (Set.Ici (0 : ℝ)).domRestrict uQ :=
        funext fun ⟨x, hx⟩ ↦ by simp [uQ₀, Set.domRestrict, Set.indicator_of_mem hx]
      rw [h1]
      exact (continuousOn_iff_continuous_domRestrict.mp huQ_cont).measurable
    · have h2 : (Set.Ici (0 : ℝ))ᶜ.domRestrict uQ₀ = fun _ ↦ (0 : ℝ) :=
        funext fun ⟨x, hx⟩ ↦ by simp [uQ₀, Set.domRestrict, Set.indicator_of_notMem hx]
      rw [h2]
      exact measurable_const
  let H : (ℝ × ℝ) × ℝ → ℝ := fun p ↦
    if 0 < p.1.1 then Qtilde (p.1.2 ^ 2 / 2 + uQ₀ p.1.1 + p.2 / (2 * p.1.1 ^ 2)) p.2 else 0
  have hH_meas : Measurable H := by
    refine Measurable.ite
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)) ?_ measurable_const
    have he : Measurable fun p : (ℝ × ℝ) × ℝ ↦
        p.1.2 ^ 2 / 2 + uQ₀ p.1.1 + p.2 / (2 * p.1.1 ^ 2) := by
      have hm1 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 ^ 2 / 2 :=
        ((measurable_snd.comp measurable_fst).pow_const 2).div_const 2
      have hm2 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ uQ₀ p.1.1 :=
        huQ₀_meas.comp (measurable_fst.comp measurable_fst)
      have hm3 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ p.2 / (2 * p.1.1 ^ 2) :=
        measurable_snd.div (measurable_const.mul ((measurable_fst.comp measurable_fst).pow_const 2))
      exact (hm1.add hm2).add hm3
    exact hQtilde_meas.comp (he.prodMk measurable_snd)
  let g : ℝ → ℝ → ℝ := fun R' P' ↦
    if 0 < R' then ∫ β in Set.Ioi (0 : ℝ), Qtilde (P' ^ 2 / 2 + uQ R' + β / (2 * R' ^ 2)) β else 0
  have hg_sm : StronglyMeasurable (Function.uncurry g) := by
    have hg_eq_H : Function.uncurry g = fun w : ℝ × ℝ ↦ ∫ β in Set.Ioi (0 : ℝ), H (w, β) := by
      ext ⟨R', P'⟩; dsimp only [Function.uncurry, g, H]
      by_cases hR : 0 < R'
      · have huQ_eq : uQ₀ R' = uQ R' := Set.indicator_of_mem (Set.mem_Ici.mpr hR.le) uQ
        simp [hR, huQ_eq]
      · simp [hR]
    rw [hg_eq_H]
    exact hH_meas.stronglyMeasurable.integral_prod_right'
  have hg_nn : ∀ R' P' : ℝ, 0 ≤ g R' P' := fun R' P' ↦ by
    dsimp only [g]; split_ifs with hR
    · exact setIntegral_nonneg measurableSet_Ioi fun β (hβ : 0 < β) ↦ hQtilde_nn _ β hβ.le
    · exact le_rfl
  refine ⟨hg_sm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun w : ℝ × ℝ ↦ ‖Function.uncurry g w‖ₑ) =
      fun w : ℝ × ℝ ↦ ENNReal.ofReal (g w.1 w.2) from
      funext fun w ↦ by
        rw [Function.uncurry, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn w.1 w.2)],
    Measure.volume_eq_prod,
    setLIntegral_prod (μ := volume) (ν := volume) (s := Set.Ioo 0 R_top) (t := Set.univ)
      (fun w : ℝ × ℝ ↦ ENNReal.ofReal (g w.1 w.2))
      (ENNReal.measurable_ofReal.comp hg_sm.measurable).aemeasurable]
  simp only [Measure.restrict_univ]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero)
  have hle : ∀ R' ∈ Set.Ioo 0 R_top,
      (∫⁻ P' : ℝ, ENNReal.ofReal (g R' P')) ≤
        ENNReal.ofReal (π⁻¹ * (R' ^ 2 * ∫ v : Vec3, jeansPhaseFunc Qtilde uQ (R' • e₀) v)) := by
    intro R' hR'
    have hx_ne : R' • e₀ ≠ 0 := smul_ne_zero hR'.1.ne' he₀_ne
    have hnorm : ‖R' • e₀‖ = R' := by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hR'.1.le]
    let g0 : ℝ → ℝ → ℝ := fun p_r β ↦ Qtilde (p_r ^ 2 / 2 + uQ R' + β / (2 * R' ^ 2)) β
    have hg0_meas : Measurable (Function.uncurry g0) := by
      have he0 : Measurable fun q : ℝ × ℝ ↦ q.1 ^ 2 / 2 + uQ R' + q.2 / (2 * R' ^ 2) := by
        have ha : Measurable fun q : ℝ × ℝ ↦ q.1 ^ 2 / 2 := (measurable_fst.pow_const 2).div_const 2
        have hb : Measurable fun _ : ℝ × ℝ ↦ uQ R' := measurable_const
        have hc : Measurable fun q : ℝ × ℝ ↦ q.2 / (2 * R' ^ 2) :=
          measurable_snd.div_const (2 * R' ^ 2)
        exact (ha.add hb).add hc
      exact hQtilde_meas.comp (he0.prodMk measurable_snd)
    have hQ_eq : ∀ v : Vec3, jeansPhaseFunc Qtilde uQ (R' • e₀) v =
        g0 (TauCeti.radialMomentum (R' • e₀, v)) (angMomSq (R' • e₀) v) := fun v ↦ by
      rw [jeansPhaseFunc_eq_sphericalVars Qtilde uQ hx_ne v, hnorm]
    have hQ_nn : ∀ v : Vec3, 0 ≤ jeansPhaseFunc Qtilde uQ (R' • e₀) v := fun v ↦ by
      rw [hQ_eq v]; exact hQtilde_nn _ _ (angMomSq_nonneg _ _)
    have hpoint : ∀ P' : ℝ, ENNReal.ofReal (g R' P') ≤
        ∫⁻ β in Set.Ioi (0 : ℝ), ENNReal.ofReal (g0 P' β) := fun P' ↦ by
      dsimp only [g]; rw [ite_eq_left hR'.1]
      by_cases hint_β : IntegrableOn (g0 P') (Set.Ioi 0) volume
      · rw [ofReal_integral_eq_lintegral_ofReal hint_β
          ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun β (hβ : 0 < β) ↦
            hQtilde_nn _ β hβ.le))]
      · rw [integral_undef hint_β, ENNReal.ofReal_zero]; exact zero_le
    have hc : 0 < π / R' ^ 2 := div_pos Real.pi_pos (sq_pos_of_pos hR'.1)
    have hlin_v := lintegral_ofReal_radialMomentum_angMomSq (x := R' • e₀) hx_ne hg0_meas
    rw [hnorm] at hlin_v
    have hlin_Q : (∫⁻ v : Vec3, ENNReal.ofReal (jeansPhaseFunc Qtilde uQ (R' • e₀) v)) =
        ENNReal.ofReal (π / R' ^ 2) *
          ∫⁻ P' : ℝ, ∫⁻ β in Set.Ioi (0 : ℝ), ENNReal.ofReal (g0 P' β) := by
      rw [← hlin_v]; exact lintegral_congr fun v ↦ by rw [hQ_eq v]
    calc (∫⁻ P' : ℝ, ENNReal.ofReal (g R' P'))
        ≤ ∫⁻ P' : ℝ, ∫⁻ β in Set.Ioi (0 : ℝ), ENNReal.ofReal (g0 P' β) := lintegral_mono hpoint
      _ = (ENNReal.ofReal (π / R' ^ 2))⁻¹ *
            (ENNReal.ofReal (π / R' ^ 2) *
              ∫⁻ P' : ℝ, ∫⁻ β in Set.Ioi (0 : ℝ), ENNReal.ofReal (g0 P' β)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne'
            ENNReal.ofReal_ne_top, one_mul]
      _ = (ENNReal.ofReal (π / R' ^ 2))⁻¹ *
            ∫⁻ v : Vec3, ENNReal.ofReal (jeansPhaseFunc Qtilde uQ (R' • e₀) v) := by
          rw [hlin_Q]
      _ = (ENNReal.ofReal (π / R' ^ 2))⁻¹ *
            ENNReal.ofReal (∫ v : Vec3, jeansPhaseFunc Qtilde uQ (R' • e₀) v) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hQ_int_all R' hR'.1) (ae_of_all _ hQ_nn)]
      _ = ENNReal.ofReal (π⁻¹ * (R' ^ 2 * ∫ v : Vec3, jeansPhaseFunc Qtilde uQ (R' • e₀) v)) := by
          rw [← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
          congr 1; field_simp [Real.pi_ne_zero, hR'.1.ne']
  have hint_Ioo : IntegrableOn
      (fun R' ↦ π⁻¹ * (R' ^ 2 * ∫ v : Vec3, jeansPhaseFunc Qtilde uQ (R' • e₀) v))
      (Set.Ioo 0 R_top) :=
    (hQ_int_Icc.mono_set Set.Ioo_subset_Icc_self).const_mul π⁻¹
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo hle) ?_
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo fun R' _ ↦ ?_) hint_Ioo.2
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private lemma deriv_uF_eq_of_activePlanarSupport {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {R P : ℝ → ℝ → ℝ → ℝ} {f : ℝ → Vec3 → Vec3 → ℝ} {Uf : ℝ → Vec3 → ℝ} {uF : ℝ → ℝ → ℝ}
    {Q : Vec3 → Vec3 → ℝ} {UQ : Vec3 → ℝ} {SQ_rad : Finset ℝ} {Sf : ℝ → Finset ℝ}
    {ΩVlasov_f ΩVlasov_Q : Set (ℝ × Vec3 × Vec3)} {t r_tilde R_top : ℝ}
    (hr_tilde : 0 < r_tilde) (hR_top : 0 < R_top)
    (hQtilde_meas : Measurable (Function.uncurry Qtilde))
    (hQtilde_nn : ∀ e β : ℝ, 0 ≤ β → 0 ≤ Qtilde e β)
    (hQ_open : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ 0 < Qtilde q.1 q.2})
    (hQ_ansatz : ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3, Q x v = jeansPhaseFunc Qtilde uQ x v)
    (hUQ : ∀ x : Vec3, UQ x = uQ ‖x‖) (huQ_c1 : ContDiffOn ℝ 1 uQ (Set.Ici 0))
    (hQ_vp : IsGravitationalVlasovPoissonOn (fun _ ↦ Q) (fun _ ↦ UQ) ΩVlasov_Q
      {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (SQ_rad : Set ℝ)})
    (hf_ansatz : ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3,
      f t x v = ansatzPhaseFunc Qtilde uQ R P t x v)
    (hUf : ∀ x : Vec3, Uf t x = uF t ‖x‖) (huF_c1 : ContDiffOn ℝ 1 (uF t) (Set.Ici 0))
    (hf_vp : IsGravitationalVlasovPoissonOn f Uf ΩVlasov_f
      {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (Sf q.1 : Set ℝ)})
    (hZ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_bij : Set.BijOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_det : ∀ q ∈ Set.Ioi 0 ×ˢ Set.univ, |jacobianDet2 R P t q.1 q.2| = 1)
    (hIm : (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) '' (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩
      activePlanarSupport Qtilde uQ =
        (Set.Ioo 0 R_top ×ˢ Set.univ) ∩ activePlanarSupport Qtilde uQ) :
    deriv (uF t) r_tilde = (R_top ^ 2 / r_tilde ^ 2) * deriv uQ R_top := by
  let e₀ : Vec3 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero)
  let ρf : ℝ → ℝ := fun r ↦ spatialDensity f t (r • e₀)
  let ρQ : ℝ → ℝ := fun R' ↦ spatialDensity (fun _ ↦ Q) 0 (R' • e₀)
  have hρf_rad : ∀ y : Vec3, spatialDensity f t y = ρf ‖y‖ :=
    spatialDensity_spherical_radial_eq (F := ansatzRadial Qtilde uQ R P) he₀ hf_ansatz
  have hρQ_rad : ∀ y : Vec3, spatialDensity (fun _ ↦ Q) 0 y = ρQ ‖y‖ :=
    spatialDensity_spherical_radial_eq
      (F := fun _ r p β ↦ Qtilde (p ^ 2 / 2 + uQ r + β / (2 * r ^ 2)) β) he₀
      (fun x hx v ↦ (hQ_ansatz x hx v).trans (jeansPhaseFunc_eq_sphericalVars Qtilde uQ hx v))
  have hUf_c2 : ContDiffOn ℝ 2 (Uf t) {x : Vec3 | ‖x‖ ∉ insert (0 : ℝ) (Sf t : Set ℝ)} :=
    fun x hx ↦ (hf_vp.2.1 t x hx).1.contDiffWithinAt
  have hUQ_c2 : ContDiffOn ℝ 2 UQ {x : Vec3 | ‖x‖ ∉ insert (0 : ℝ) (SQ_rad : Set ℝ)} :=
    fun x hx ↦ (hQ_vp.2.1 0 x hx).1.contDiffWithinAt
  have hΔf : ∀ x : Vec3, ‖x‖ ∉ insert (0 : ℝ) (Sf t : Set ℝ) → Δ (Uf t) x = 4 * π * ρf ‖x‖ :=
    fun x hx ↦ by rw [(hf_vp.2.1 t x hx).2, hρf_rad x]
  have hΔQ : ∀ x : Vec3, ‖x‖ ∉ insert (0 : ℝ) (SQ_rad : Set ℝ) → Δ UQ x = 4 * π * ρQ ‖x‖ :=
    fun x hx ↦ by rw [(hQ_vp.2.1 0 x hx).2, hρQ_rad x]
  have hf_Icc : IntegrableOn (fun r ↦ r ^ 2 * ρf r) (Set.Icc 0 r_tilde) := by
    have hdiv := (hf_vp.2.2.2 t 0).2.1
    simp_rw [hρf_rad] at hdiv
    exact integrableOn_radial_Icc_of_div_norm hdiv r_tilde
  have hQ_Icc : IntegrableOn (fun R' ↦ R' ^ 2 * ρQ R') (Set.Icc 0 R_top) := by
    have hdiv := (hQ_vp.2.2.2 0 0).2.1
    simp_rw [hρQ_rad] at hdiv
    exact integrableOn_radial_Icc_of_div_norm hdiv R_top
  rw [deriv_radial_poisson_eq hUf huF_c1 hUf_c2 hΔf hr_tilde hf_Icc,
    deriv_radial_poisson_eq hUQ huQ_c1 hUQ_c2 hΔQ hR_top hQ_Icc]
  let g : ℝ → ℝ → ℝ := fun R' P' ↦
    if 0 < R' then ∫ β in Set.Ioi (0 : ℝ), Qtilde (P' ^ 2 / 2 + uQ R' + β / (2 * R' ^ 2)) β else 0
  have hg_supp : ∀ R' P', (R', P') ∉ activePlanarSupport Qtilde uQ → g R' P' = 0 := by
    intro R' P' hnot
    dsimp only [g]
    split_ifs with hR'
    · refine setIntegral_eq_zero_of_forall_eq_zero fun β (hβ : 0 < β) ↦ ?_
      refine le_antisymm ?_ (hQtilde_nn _ β hβ.le)
      by_contra hpos; push Not at hpos
      exact hnot ⟨hR', β, hβ, hpos⟩
    · rfl
  have hQ_int_jeans : ∀ R' : ℝ, 0 < R' →
      Integrable (fun v : Vec3 ↦ jeansPhaseFunc Qtilde uQ (R' • e₀) v) := fun R' hR' ↦ by
    have hxe : R' • e₀ ≠ 0 := smul_ne_zero hR'.ne' he₀_ne
    exact (hQ_vp.2.2.2 0 (R' • e₀)).1.congr (ae_of_all _ fun v ↦ hQ_ansatz (R' • e₀) hxe v)
  have hQ_Icc_jeans : IntegrableOn
      (fun R' ↦ R' ^ 2 * ∫ v : Vec3, jeansPhaseFunc Qtilde uQ (R' • e₀) v)
      (Set.Icc 0 R_top) := by
    refine (integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr
      ((hQ_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun R' hR' ↦ ?_) measurableSet_Ioc)
    dsimp only [ρQ]
    rw [spatialDensity_def]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun v ↦ hQ_ansatz _ (smul_ne_zero hR'.1.ne' he₀_ne) v)
  have hg_int : IntegrableOn (Function.uncurry g) (Set.Ioo 0 R_top ×ˢ Set.univ) :=
    integrableOn_truncated_profile he₀ huQ_c1.continuousOn hQtilde_meas hQtilde_nn
      hQ_int_jeans hQ_Icc_jeans
  have hf_eq : Set.EqOn (fun r ↦ r ^ 2 * ρf r)
      (fun r ↦ π * ∫ p_r : ℝ, g (R t r p_r) (P t r p_r)) (Set.Ioo 0 r_tilde) := fun r hr ↦ by
    have hxe : r • e₀ ≠ 0 := smul_ne_zero hr.1.ne' he₀_ne
    have hnorm : ‖r • e₀‖ = r := by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hr.1.le]
    have hint_f : Integrable (fun v : Vec3 ↦ ansatzPhaseFunc Qtilde uQ R P t (r • e₀) v) :=
      (hf_vp.2.2.2 t (r • e₀)).1.congr (ae_of_all _ fun v ↦ hf_ansatz (r • e₀) hxe v)
    have hρ_eq : ρf r = ∫ v : Vec3, ansatzRadial Qtilde uQ R P t r
        (TauCeti.radialMomentum (r • e₀, v)) (angMomSq (r • e₀) v) := by
      dsimp only [ρf]
      rw [spatialDensity_def]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      rw [hf_ansatz (r • e₀) hxe v, ansatzPhaseFunc_def, hnorm]
    have hint_rad : Integrable (fun v : Vec3 ↦ ansatzRadial Qtilde uQ R P t r
        (TauCeti.radialMomentum (r • e₀, v)) (angMomSq (r • e₀) v)) := by
      simpa only [ansatzPhaseFunc_def, hnorm] using hint_f
    have hpi : r ^ 2 * (π / r ^ 2) = π := by field_simp [hr.1.ne']
    dsimp only
    rw [hρ_eq, integral_radialMomentum_angMomSq hxe (g := ansatzRadial Qtilde uQ R P t r) hint_rad,
      hnorm, ← mul_assoc, hpi]
    congr 1; refine integral_congr_ae (ae_of_all _ fun p_r ↦ ?_)
    have hR_pos_pt : 0 < R t r p_r :=
      ((hZ_bij.mapsTo (⟨Set.mem_Ioi.mpr hr.1, Set.mem_univ p_r⟩ :
        (r, p_r) ∈ Set.Ioi 0 ×ˢ Set.univ)).1)
    dsimp only [g]
    rw [ite_eq_left hR_pos_pt]
    refine integral_congr_ae (ae_of_all _ fun β ↦ ?_)
    rw [ansatzRadial_def]
  have hQ_eq : Set.EqOn (fun R' ↦ R' ^ 2 * ρQ R')
      (fun R' ↦ π * ∫ P' : ℝ, g R' P') (Set.Ioo 0 R_top) := fun R' hR' ↦ by
    have hxe : R' • e₀ ≠ 0 := smul_ne_zero hR'.1.ne' he₀_ne
    have hnorm : ‖R' • e₀‖ = R' := by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hR'.1.le]
    let g0 : ℝ → ℝ → ℝ := fun p_r β ↦ Qtilde (p_r ^ 2 / 2 + uQ R' + β / (2 * R' ^ 2)) β
    have hρ_eq : ρQ R' = ∫ v : Vec3,
        g0 (TauCeti.radialMomentum (R' • e₀, v)) (angMomSq (R' • e₀) v) := by
      dsimp only [ρQ]
      rw [spatialDensity_def]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      rw [hQ_ansatz (R' • e₀) hxe v, jeansPhaseFunc_eq_sphericalVars Qtilde uQ hxe v, hnorm]
    have hint_g0 : Integrable
        (fun v : Vec3 ↦ g0 (TauCeti.radialMomentum (R' • e₀, v)) (angMomSq (R' • e₀) v)) :=
      (hQ_int_jeans R' hR'.1).congr (ae_of_all _ fun v ↦ by
        dsimp only
        rw [jeansPhaseFunc_eq_sphericalVars Qtilde uQ hxe v, hnorm])
    have hpi : R' ^ 2 * (π / R' ^ 2) = π := by field_simp [hR'.1.ne']
    dsimp only
    rw [hρ_eq, integral_radialMomentum_angMomSq hxe (g := g0) hint_g0, hnorm, ← mul_assoc, hpi]
    congr 1; refine integral_congr_ae (ae_of_all _ fun P' ↦ ?_)
    dsimp only [g, g0]
    rw [ite_eq_left hR'.1]
  have hS_open : IsOpen (activePlanarSupport Qtilde uQ) :=
    isOpen_activePlanarSupport huQ_c1.continuousOn hQ_open
  rw [intervalIntegral.integral_of_le hr_tilde.le, intervalIntegral.integral_of_le hR_top.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_fun measurableSet_Ioo hf_eq, setIntegral_congr_fun measurableSet_Ioo hQ_eq,
    integral_const_mul, integral_const_mul,
    integral_radial_prod_change_of_vars hZ_c1 hZ_bij.injOn hZ_det hS_open hIm hg_supp hg_int]
  field_simp [hr_tilde.ne', hR_top.ne']

private lemma local_radial_ode_on_omega {R P : ℝ → ℝ → ℝ → ℝ}
    (hRP_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (R q.1 q.2.1 q.2.2, P q.1 q.2.1 q.2.2)))
    {t r p_r : ℝ} (hr : 0 < r) (hR_pos : 0 < R t r p_r)
    (hR_dr_pos : 0 < partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r))
    (hR_snd_3d : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t, r, p_r),
      partialSnd (fun x : ℝ × ℝ ↦ R p.1 x.1 x.2) (p.2.1, p.2.2) = 0)
    (hprod_loc : ∀ᶠ q : ℝ × ℝ in 𝓝 (r, p_r),
      partialFst (fun x : ℝ × ℝ ↦ R t x.1 x.2) q *
        partialSnd (fun x : ℝ × ℝ ↦ P t x.1 x.2) q = 1)
    (htra2_loc : ∀ᶠ q : ℝ × ℝ in 𝓝 (r, p_r),
      0 < q.1 ∧ 0 < R t q.1 q.2 ∧ 0 < partialFst (fun x : ℝ × ℝ ↦ R t x.1 x.2) q ∧
      P t q.1 q.2 * partialSnd (fun x : ℝ × ℝ ↦ P t x.1 x.2) q / q.1 ^ 3 -
        (deriv (fun s ↦ R s q.1 q.2) t +
          q.2 * partialFst (fun x : ℝ × ℝ ↦ R t x.1 x.2) q) / R t q.1 q.2 ^ 3 = 0) :
    partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = R t r p_r / r ∧
      P t r p_r = partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) *
        (r ^ 3 / R t r p_r ^ 3) *
        (deriv (fun s ↦ R s r p_r) t +
          p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) := by
  have hP_eq_loc : ∀ᶠ y : ℝ in 𝓝 p_r,
      P t r y = partialFst (fun x : ℝ × ℝ ↦ R t x.1 x.2) (r, y) *
        (r ^ 3 / R t r y ^ 3) *
        (deriv (fun s ↦ R s r y) t +
          y * partialFst (fun x : ℝ × ℝ ↦ R t x.1 x.2) (r, y)) := by
    have hemb : ContinuousAt (fun y : ℝ ↦ (r, y)) p_r :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hemb.eventually hprod_loc, hemb.eventually htra2_loc] with y hpr htr
    obtain ⟨hr_y, hR_y, hdr_y, htra_y⟩ := htr
    have hdp_inv : partialSnd (fun x : ℝ × ℝ ↦ P t x.1 x.2) (r, y) =
        (partialFst (fun x : ℝ × ℝ ↦ R t x.1 x.2) (r, y))⁻¹ :=
      eq_inv_of_mul_eq_one_right hpr
    rw [hdp_inv] at htra_y
    field_simp [hr_y.ne', hR_y.ne', hdr_y.ne'] at htra_y ⊢
    linarith
  have hP_eq_pt := hP_eq_loc.self_of_nhds
  obtain ⟨ε, hε, hball3⟩ := Metric.eventually_nhds_iff_ball.mp hR_snd_3d
  have hR_const_y : ∀ s ∈ Set.Ioo (t - ε / 2) (t + ε / 2),
      ∀ x ∈ Set.Ioo (r - ε / 2) (r + ε / 2),
      ∀ y ∈ Set.Ioo (p_r - ε / 2) (p_r + ε / 2), R s x y = R s x p_r := by
    intro s hs x hx y hy
    have hsub_ball : ∀ x' ∈ Set.Ioo (r - ε / 2) (r + ε / 2),
        ∀ y' ∈ Set.Ioo (p_r - ε / 2) (p_r + ε / 2),
        (s, x', y') ∈ Metric.ball (t, r, p_r) ε := fun x' hx' y' hy' ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      refine ⟨?_, ?_, ?_⟩ <;> rw [Real.dist_eq, abs_lt]
      · exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
      · exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    have hRs_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ R s q.1 q.2)
        (Set.Ioo (r - ε / 2) (r + ε / 2) ×ˢ Set.Ioo (p_r - ε / 2) (p_r + ε / 2)) :=
      ((hRP_cd.fst.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))).of_le
        (by norm_num)).contDiffOn
    exact eq_of_partialSnd_eq_zero isOpen_Ioo isOpen_Ioo (convex_Ioo _ _) hRs_c1
      (fun q hq ↦ hball3 _ (hsub_ball q.1 hq.1 q.2 hq.2)) hx hy ⟨by linarith, by linarith⟩
  have hp_mem : Set.Ioo (p_r - ε / 2) (p_r + ε / 2) ∈ 𝓝 p_r :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hdr_const_y : ∀ᶠ y : ℝ in 𝓝 p_r,
      partialFst (fun x : ℝ × ℝ ↦ R t x.1 x.2) (r, y) =
        partialFst (fun x : ℝ × ℝ ↦ R t x.1 x.2) (r, p_r) := by
    filter_upwards [hp_mem] with y hy
    rw [partialFst_def, partialFst_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds (by linarith : r - ε / 2 < r)
      (by linarith : r < r + ε / 2)] with x hx
    exact hR_const_y t ⟨by linarith, by linarith⟩ x hx y hy
  have hdt_const_y : ∀ᶠ y : ℝ in 𝓝 p_r,
      deriv (fun s ↦ R s r y) t = deriv (fun s ↦ R s r p_r) t := by
    filter_upwards [hp_mem] with y hy
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds (by linarith : t - ε / 2 < t)
      (by linarith : t < t + ε / 2)] with s hs
    exact hR_const_y s hs r ⟨by linarith, by linarith⟩ y hy
  have hR_val_y : ∀ᶠ y : ℝ in 𝓝 p_r, R t r y = R t r p_r := by
    filter_upwards [hp_mem] with y hy
    exact hR_const_y t ⟨by linarith, by linarith⟩ r ⟨by linarith, by linarith⟩ y hy
  let drR := partialFst (fun x : ℝ × ℝ ↦ R t x.1 x.2) (r, p_r)
  let dtR := deriv (fun s ↦ R s r p_r) t
  let R₀ := R t r p_r
  have hP_lin_ev : (fun y : ℝ ↦ P t r y) =ᶠ[𝓝 p_r]
      fun y ↦ drR * (r ^ 3 / R₀ ^ 3) * (dtR + y * drR) := by
    filter_upwards [hP_eq_loc, hdr_const_y, hdt_const_y, hR_val_y] with y h1 h2 h3 h4
    dsimp only [drR, dtR, R₀]
    rw [h1, h2, h3, h4]
  have hd_lin : HasDerivAt (fun y : ℝ ↦ drR * (r ^ 3 / R₀ ^ 3) * (dtR + y * drR))
      (drR ^ 2 * (r ^ 3 / R₀ ^ 3)) p_r := by
    refine ((((hasDerivAt_id p_r).mul_const drR).const_add dtR).const_mul
      (drR * (r ^ 3 / R₀ ^ 3))).congr_deriv ?_
    ring
  have hdp_eq : partialSnd (fun x : ℝ × ℝ ↦ P t x.1 x.2) (r, p_r) =
      drR ^ 2 * (r ^ 3 / R₀ ^ 3) := by
    rw [partialSnd_def]
    exact (hd_lin.congr_of_eventuallyEq hP_lin_ev).deriv
  have hprod_pt : drR * partialSnd (fun x : ℝ × ℝ ↦ P t x.1 x.2) (r, p_r) = 1 :=
    hprod_loc.self_of_nhds
  rw [hdp_eq] at hprod_pt
  have hcube : (drR * r / R₀) ^ 3 = 1 := by
    dsimp only [R₀] at hprod_pt ⊢
    field_simp [hr.ne', hR_pos.ne'] at hprod_pt ⊢
    linarith
  have hpos_ratio : 0 < drR * r / R₀ := div_pos (mul_pos hR_dr_pos hr) hR_pos
  have hratio : drR * r / R₀ = 1 := by
    nlinarith [sq_nonneg (drR * r / R₀ - 1), hpos_ratio,
      show (drR * r / R₀) ^ 3 - 1 =
        (drR * r / R₀ - 1) * ((drR * r / R₀) ^ 2 + drR * r / R₀ + 1) by ring]
  refine ⟨?_, hP_eq_pt⟩
  dsimp only [drR, R₀] at hratio ⊢
  field_simp [hr.ne'] at hratio ⊢
  linarith

private lemma origin_fiber_zero {R P : ℝ → ℝ → ℝ → ℝ} {σ : ℝ → ℝ} {t : ℝ}
    (hRP_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (R q.1 q.2.1 q.2.2, P q.1 q.2.1 q.2.2)))
    (hR_lim : ∀ p_r : ℝ, Tendsto (fun δ ↦ R t δ p_r / δ) (𝓝[>] 0) (𝓝 (σ t)))
    (hR_dr_pos : ∀ r p_r : ℝ, 0 < r → 0 < partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r))
    (hdet : ∀ r p_r : ℝ, jacobianDet2 R P t r p_r = 1) :
    0 < σ t ∧ ∃ p₀ : ℝ, R t 0 p₀ = 0 ∧ P t 0 p₀ = 0 := by
  have hR_zero : ∀ p_r : ℝ, R t 0 p_r = 0 := fun p_r ↦ by
    have hcont : Continuous (fun δ : ℝ ↦ R t δ p_r) :=
      (hRP_cd.fst.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).continuous
    have h1 : Tendsto (fun δ : ℝ ↦ R t δ p_r) (𝓝[>] 0) (𝓝 (R t 0 p_r)) :=
      hcont.continuousAt.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun δ : ℝ ↦ (R t δ p_r / δ) * δ) (𝓝[>] 0) (𝓝 (σ t * 0)) :=
      (hR_lim p_r).mul (continuous_id.continuousAt.mono_left nhdsWithin_le_nhds)
    have hev : (fun δ : ℝ ↦ (R t δ p_r / δ) * δ) =ᶠ[𝓝[>] 0] fun δ ↦ R t δ p_r := by
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      exact div_mul_cancel₀ _ hδ.ne'
    simpa using tendsto_nhds_unique h1 (h2.congr' hev)
  have hfst_zero : ∀ p_r : ℝ, partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (0, p_r) = σ t :=
    fun p_r ↦ by
      have hdiff : DifferentiableAt ℝ (fun x : ℝ ↦ R t x p_r) 0 :=
        (hRP_cd.fst.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
          (by norm_num) 0
      have hs1 : Tendsto (slope (fun x : ℝ ↦ R t x p_r) 0) (𝓝[>] 0)
          (𝓝 (deriv (fun x : ℝ ↦ R t x p_r) 0)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
          (nhdsWithin_mono 0 fun _ (hx : 0 < _) ↦ hx.ne')
      have hs2 : Tendsto (slope (fun x : ℝ ↦ R t x p_r) 0) (𝓝[>] 0) (𝓝 (σ t)) := by
        refine (hR_lim p_r).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with δ _
        simp [slope_def_field, hR_zero p_r]
      rw [partialFst_def]
      exact tendsto_nhds_unique hs1 hs2
  have hsnd_zero : ∀ p_r : ℝ, partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (0, p_r) = 0 := fun p_r ↦ by
    rw [partialSnd_def, show (fun y : ℝ ↦ R t 0 y) = fun _ ↦ (0 : ℝ) from funext hR_zero,
      deriv_const]
  have hσ_nonneg : 0 ≤ σ t := by
    have hpf_cont : Continuous (fun r : ℝ ↦ partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, 0)) := by
      have hRt : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ R t q.1 q.2) :=
        hRP_cd.fst.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
      have heq : (fun q : ℝ × ℝ ↦ partialFst (fun x : ℝ × ℝ ↦ R t x.1 x.2) q) =
          fun q ↦ fderiv ℝ (fun x : ℝ × ℝ ↦ R t x.1 x.2) q (1, 0) :=
        funext fun q ↦ (hRt.differentiable (by norm_num) q).hasFDerivAt.partialFst_eq
      exact (((hRt.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).continuous.congr
        (fun q ↦ (congrFun heq q).symm)).comp (continuous_id.prodMk continuous_const)
    have hlim_pf : Tendsto (fun r : ℝ ↦ partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, 0))
        (𝓝[>] 0) (𝓝 (σ t)) := by
      rw [← hfst_zero 0]
      exact hpf_cont.continuousAt.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim_pf
      (Filter.Eventually.mono self_mem_nhdsWithin fun r (hr : 0 < r) ↦ (hR_dr_pos r 0 hr).le)
  have hdp_zero : ∀ p_r : ℝ, σ t * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (0, p_r) = 1 :=
    fun p_r ↦ by
      have hd := hdet 0 p_r
      rwa [jacobianDet2_eq_mul_of_partialSnd_eq_zero (hsnd_zero p_r), hfst_zero p_r] at hd
  have hσ_ne : σ t ≠ 0 := fun hz ↦ by
    have h0 := hdp_zero 0; rw [hz, zero_mul] at h0; exact zero_ne_one h0
  have hσ_pos : 0 < σ t := lt_of_le_of_ne hσ_nonneg hσ_ne.symm
  have hP0_cd : ContDiff ℝ 2 (fun q : ℝ ↦ P t 0 q) :=
    hRP_cd.snd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hP_aff : ∀ p_r : ℝ, P t 0 p_r = P t 0 0 + (σ t)⁻¹ * p_r := fun p_r ↦ by
    have hP_diff : ∀ y ∈ Set.uIcc 0 p_r, HasDerivAt (fun q ↦ P t 0 q) (σ t)⁻¹ y := fun y _ ↦ by
      have hd := (hP0_cd.differentiable (by norm_num) y).hasDerivAt
      have hmul := hdp_zero y; rw [partialSnd_def] at hmul
      rwa [eq_inv_of_mul_eq_one_right hmul] at hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_diff intervalIntegrable_const
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hftc
    linarith
  refine ⟨hσ_pos, -σ t * P t 0 0, hR_zero _, ?_⟩
  rw [hP_aff]
  field_simp [hσ_pos.ne']
  ring

private lemma sigma_c2_and_P_on_omega {R P : ℝ → ℝ → ℝ → ℝ} {σ : ℝ → ℝ}
    {S_Q : Set (ℝ × ℝ)}
    (hRP_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (R q.1 q.2.1 q.2.2, P q.1 q.2.1 q.2.2)))
    (hS_open : IsOpen S_Q)
    (hσ_pos : ∀ t : ℝ, 0 < σ t)
    (hΩ_ne : ∀ t : ℝ, ∃ r₁ p₁ : ℝ, 0 < r₁ ∧ (R t r₁ p₁, P t r₁ p₁) ∈ S_Q)
    (hR_lin_Ω : ∀ t r p_r : ℝ, 0 < r → (R t r p_r, P t r p_r) ∈ S_Q → R t r p_r = σ t * r)
    (hP_ode_Ω : ∀ t r p_r : ℝ, 0 < r → (R t r p_r, P t r p_r) ∈ S_Q →
      P t r p_r = partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) *
        (r ^ 3 / R t r p_r ^ 3) *
        (deriv (fun s ↦ R s r p_r) t +
          p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r))) :
    ContDiff ℝ 2 σ ∧
      ∀ t r p_r : ℝ, 0 < r → (R t r p_r, P t r p_r) ∈ S_Q →
        P t r p_r = (deriv σ t / σ t ^ 2) * r + (σ t)⁻¹ * p_r := by
  have hσ_cd : ContDiff ℝ 2 σ := by
    rw [contDiff_iff_contDiffAt]
    intro t
    obtain ⟨r₁, p₁, hr₁, hmem₁⟩ := hΩ_ne t
    have hZ_cont : Continuous (fun s : ℝ ↦ (R s r₁ p₁, P s r₁ p₁)) :=
      (hRP_cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).continuous
    have hev : σ =ᶠ[𝓝 t] fun s : ℝ ↦ R s r₁ p₁ / r₁ := by
      filter_upwards [hZ_cont.continuousAt.preimage_mem_nhds (hS_open.mem_nhds hmem₁)] with s hs
      rw [hR_lin_Ω s r₁ p₁ hr₁ hs, mul_div_cancel_right₀ _ hr₁.ne']
    have hcd_div : ContDiff ℝ 2 (fun s : ℝ ↦ R s r₁ p₁ / r₁) :=
      (hRP_cd.fst.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).div_const r₁
    exact hcd_div.contDiffAt.congr_of_eventuallyEq hev
  refine ⟨hσ_cd, fun t r p_r hr hmem ↦ ?_⟩
  have hZ_x : Continuous (fun x : ℝ ↦ (R t x p_r, P t x p_r)) :=
    (hRP_cd.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).continuous
  have hZ_s : Continuous (fun s : ℝ ↦ (R s r p_r, P s r p_r)) :=
    (hRP_cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).continuous
  have hdr_eq : partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = σ t := by
    have hev_x : (fun x : ℝ ↦ R t x p_r) =ᶠ[𝓝 r] fun x : ℝ ↦ σ t * x := by
      filter_upwards [Ioi_mem_nhds hr,
        hZ_x.continuousAt.preimage_mem_nhds (hS_open.mem_nhds hmem)] with x hx0 hxS
      exact hR_lin_Ω t x p_r hx0 hxS
    rw [partialFst_def, hev_x.deriv_eq]
    exact (((hasDerivAt_id r).const_mul (σ t)).deriv).trans (mul_one _)
  have hdt_eq : deriv (fun s ↦ R s r p_r) t = deriv σ t * r := by
    have hev_s : (fun s ↦ R s r p_r) =ᶠ[𝓝 t] fun s ↦ σ s * r := by
      filter_upwards [hZ_s.continuousAt.preimage_mem_nhds (hS_open.mem_nhds hmem)] with s hsS
      exact hR_lin_Ω s r p_r hr hsS
    rw [hev_s.deriv_eq]
    exact (((hσ_cd.differentiable (by norm_num) t).hasDerivAt).mul_const r).deriv
  rw [hP_ode_Ω t r p_r hr hmem, hdr_eq, hdt_eq, hR_lin_Ω t r p_r hr hmem]
  have hσ0 : σ t ≠ 0 := (hσ_pos t).ne'
  field_simp [hr.ne', hσ0]

private lemma haberl_from_P_linear_on_omega {R P : ℝ → ℝ → ℝ → ℝ} {σ uQ : ℝ → ℝ}
    {S_Q : Set (ℝ × ℝ)}
    (hRP_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (R q.1 q.2.1 q.2.2, P q.1 q.2.1 q.2.2)))
    (hS_open : IsOpen S_Q)
    (hσ_cd : ContDiff ℝ 2 σ)
    (hσ_pos : ∀ s : ℝ, 0 < σ s)
    (hR_lin_Ω : ∀ s r p_r : ℝ, 0 < r → (R s r p_r, P s r p_r) ∈ S_Q → R s r p_r = σ s * r)
    (hP_lin_Ω : ∀ s r p_r : ℝ, 0 < r → (R s r p_r, P s r p_r) ∈ S_Q →
      P s r p_r = (deriv σ s / σ s ^ 2) * r + (σ s)⁻¹ * p_r)
    (hcarca_Ω : ∀ t r p_r : ℝ, 0 < r → (R t r p_r, P t r p_r) ∈ S_Q → P t r p_r ≠ 0 →
      r ^ 3 * (deriv (fun s ↦ P s r p_r) t +
          p_r * partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r)) +
        R t r p_r ^ 2 * (R t r p_r - r) * deriv uQ (R t r p_r) *
          partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r) = 0)
    {t r p₀ : ℝ} (hr : 0 < r) (ht1 : σ t ≠ 1) (hmem0 : (R t r p₀, P t r p₀) ∈ S_Q) :
    deriv uQ (σ t * r) =
      ((2 * deriv σ t ^ 2 - σ t * deriv (deriv σ) t) / (σ t ^ 5 * (σ t - 1))) * (σ t * r) := by
  have hZ_y : Continuous (fun y : ℝ ↦ (R t r y, P t r y)) :=
    (hRP_cd.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).continuous
  have hex_p : ∃ p_r : ℝ, (R t r p_r, P t r p_r) ∈ S_Q ∧ P t r p_r ≠ 0 := by
    by_cases hP0 : P t r p₀ ≠ 0
    · exact ⟨p₀, hmem0, hP0⟩
    · push Not at hP0
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
        (hZ_y.continuousAt.preimage_mem_nhds (hS_open.mem_nhds hmem0))
      have hp_mem : (R t r (p₀ + δ / 2), P t r (p₀ + δ / 2)) ∈ S_Q :=
        hball (p₀ + δ / 2) (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left,
          abs_of_pos (half_pos hδ)]; linarith)
      refine ⟨p₀ + δ / 2, hp_mem, ?_⟩
      have h1 := hP_lin_Ω t r p₀ hr hmem0
      have h2 := hP_lin_Ω t r (p₀ + δ / 2) hr hp_mem
      have hdiff : P t r (p₀ + δ / 2) - P t r p₀ = (σ t)⁻¹ * (δ / 2) := by
        rw [h2, h1]; ring
      rw [hP0, sub_zero] at hdiff
      rw [hdiff]
      exact mul_ne_zero (inv_ne_zero (hσ_pos t).ne') (half_pos hδ).ne'
  obtain ⟨p_r, hmem, hP_ne⟩ := hex_p
  have hc := hcarca_Ω t r p_r hr hmem hP_ne
  have hZ_s : Continuous (fun s : ℝ ↦ (R s r p_r, P s r p_r)) :=
    (hRP_cd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).continuous
  have hZ_x : Continuous (fun x : ℝ ↦ (R t x p_r, P t x p_r)) :=
    (hRP_cd.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).continuous
  have hderiv_σ_c1 : ContDiff ℝ 1 (deriv σ) := by
    have heq : deriv σ = fun s ↦ fderiv ℝ σ s (1 : ℝ) := funext fun s ↦ by simp
    rw [heq]; exact (hσ_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hdtP : deriv (fun s ↦ P s r p_r) t =
      ((deriv (deriv σ) t * σ t ^ 2 - deriv σ t * (2 * σ t * deriv σ t)) / (σ t ^ 2) ^ 2) * r +
        (-(deriv σ t / σ t ^ 2)) * p_r := by
    have hev_s : (fun s ↦ P s r p_r) =ᶠ[𝓝 t]
        fun s ↦ (deriv σ s / σ s ^ 2) * r + (σ s)⁻¹ * p_r := by
      filter_upwards [hZ_s.continuousAt.preimage_mem_nhds (hS_open.mem_nhds hmem)] with s hs
      exact hP_lin_Ω s r p_r hr hs
    rw [hev_s.deriv_eq]
    have hd1 : HasDerivAt σ (deriv σ t) t := (hσ_cd.differentiable (by norm_num) t).hasDerivAt
    have hd2 : HasDerivAt (deriv σ) (deriv (deriv σ) t) t :=
      (hderiv_σ_c1.differentiable one_ne_zero t).hasDerivAt
    have hd_sq : HasDerivAt (fun s ↦ σ s ^ 2) (2 * σ t * deriv σ t) t := by
      simpa [mul_assoc] using hd1.fun_pow 2
    have hq1 := (hd2.div hd_sq (pow_ne_zero 2 (hσ_pos t).ne')).mul_const r
    have hq2 := ((hd1.inv (hσ_pos t).ne').congr_deriv (by ring :
      -deriv σ t / σ t ^ 2 = -(deriv σ t / σ t ^ 2))).mul_const p_r
    exact (hq1.add hq2).deriv
  have hdrP : partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r) = deriv σ t / σ t ^ 2 := by
    have hev_x : (fun x ↦ P t x p_r) =ᶠ[𝓝 r]
        fun x ↦ (deriv σ t / σ t ^ 2) * x + (σ t)⁻¹ * p_r := by
      filter_upwards [Ioi_mem_nhds hr,
        hZ_x.continuousAt.preimage_mem_nhds (hS_open.mem_nhds hmem)] with x hx0 hxS
      exact hP_lin_Ω t x p_r hx0 hxS
    rw [partialFst_def, hev_x.deriv_eq]
    exact (((hasDerivAt_id r).const_mul (deriv σ t / σ t ^ 2)).add_const _).deriv.trans (mul_one _)
  have hdpP : partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r) = (σ t)⁻¹ := by
    have hev_y : (fun y ↦ P t r y) =ᶠ[𝓝 p_r]
        fun y ↦ (deriv σ t / σ t ^ 2) * r + (σ t)⁻¹ * y := by
      filter_upwards [hZ_y.continuousAt.preimage_mem_nhds (hS_open.mem_nhds hmem)] with y hyS
      exact hP_lin_Ω t r y hr hyS
    rw [partialSnd_def, hev_y.deriv_eq]
    exact (((hasDerivAt_id p_r).const_mul (σ t)⁻¹).const_add _).deriv.trans (mul_one _)
  rw [hdtP, hdrP, hdpP, hR_lin_Ω t r p_r hr hmem] at hc
  have hσ0 : σ t ≠ 0 := (hσ_pos t).ne'
  have hdenom : σ t ^ 5 * (σ t - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 5 hσ0) (sub_ne_zero.mpr ht1)
  field_simp [hr.ne', hσ0, hdenom] at hc ⊢
  rw [mul_zero] at hc
  have hc2 := (mul_eq_zero.mp hc).resolve_left (pow_ne_zero 3 hr.ne')
  linarith

private lemma deriv_uQ_linear_closure_of_open {uQ : ℝ → ℝ} {I : Set ℝ} {α : ℝ}
    (hI_pos : I ⊆ Set.Ioi 0) (huQ_c1 : ContDiffOn ℝ 1 uQ (Set.Ici 0)) (huQ_zero : deriv uQ 0 = 0)
    (huQ_lin : ∀ r ∈ I, deriv uQ r = α * r) :
    ∀ r ∈ closure I, deriv uQ r = α * r := by
  have hd_pos : ContinuousOn (deriv uQ) (Set.Ioi 0) :=
    ((huQ_c1.mono Set.Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi (m := 0)
      (by norm_num)).continuousOn
  have hcl_sub : closure I ⊆ Set.Ici 0 :=
    (closure_mono (hI_pos.trans Set.Ioi_subset_Ici_self)).trans isClosed_Ici.closure_eq.subset
  intro r hr
  rcases eq_or_lt_of_le (hcl_sub hr) with rfl | hr0
  · simp [huQ_zero]
  · obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hr
    have hlim1 : Tendsto (fun n ↦ deriv uQ (u n)) atTop (𝓝 (deriv uQ r)) :=
      (hd_pos.continuousAt (Ioi_mem_nhds hr0)).tendsto.comp hu_lim
    have hlim2 : Tendsto (fun n ↦ α * u n) atTop (𝓝 (α * r)) :=
      ((continuous_const.mul continuous_id).continuousAt.tendsto).comp hu_lim
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun n ↦ (huQ_lin (u n) (hu_mem n)).symm)

private lemma reduced_pde_on_activeSupport {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {f : ℝ → Vec3 → Vec3 → ℝ} {Uf : ℝ → Vec3 → ℝ} {uF : ℝ → ℝ → ℝ}
    {R P : ℝ → ℝ → ℝ → ℝ} {ΩVlasov_f : Set (ℝ × Vec3 × Vec3)} {Sf : ℝ → Finset ℝ}
    (huQ_c1 : ContDiffOn ℝ 1 uQ (Set.Ici 0))
    (huF_c1 : ∀ t : ℝ, ContDiffOn ℝ 1 (uF t) (Set.Ici 0))
    (hQ_open : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ 0 < Qtilde q.1 q.2})
    (hQtilde_reg : ∀ q : ℝ × ℝ, 0 < q.2 → 0 < Qtilde q.1 q.2 →
      DifferentiableAt ℝ (Function.uncurry Qtilde) q ∧
        deriv (fun e ↦ Qtilde e q.2) q.1 ≠ 0)
    (hf_vp : IsGravitationalVlasovPoissonOn f Uf ΩVlasov_f
      {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (Sf q.1 : Set ℝ)})
    (hf_ansatz : ∀ t : ℝ, ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3,
      f t x v = ansatzPhaseFunc Qtilde uQ R P t x v)
    (hf_supp_vlasov : ∀ t : ℝ, ∀ x v : Vec3, x ≠ 0 → 0 < f t x v → (t, x, v) ∈ ΩVlasov_f)
    (hUf : ∀ t : ℝ, ∀ x : Vec3, Uf t x = uF t ‖x‖)
    (hRP_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (R q.1 q.2.1 q.2.2, P q.1 q.2.1 q.2.2)))
    (hZ_c1 : ∀ t : ℝ, ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ))
    (hR_pos_all : ∀ t r p_r : ℝ, 0 < r → 0 < R t r p_r)
    {t r p_r : ℝ} (hr : 0 < r) (hmem : (R t r p_r, P t r p_r) ∈ activePlanarSupport Qtilde uQ) :
    partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = 0 ∧
      (P t r p_r * (deriv (fun s ↦ P s r p_r) t + p_r * partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2)
          (r, p_r) - deriv (uF t) r * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r)) +
        deriv uQ (R t r p_r) * (deriv (fun s ↦ R s r p_r) t +
          p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) = 0) ∧
      (P t r p_r * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r) / r ^ 3 -
        (deriv (fun s ↦ R s r p_r) t +
          p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) / R t r p_r ^ 3 = 0) := by
  have hR0 : R t r p_r ≠ 0 := (hR_pos_all t r p_r hr).ne'
  have htR : DifferentiableAt ℝ (fun s ↦ R s r p_r) t :=
    (hRP_cd.fst.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable
      (by norm_num) t
  have htP : DifferentiableAt ℝ (fun s ↦ P s r p_r) t :=
    (hRP_cd.snd.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable
      (by norm_num) t
  have hZd := ((hZ_c1 t).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
    (⟨Set.mem_Ioi.mpr hr, Set.mem_univ p_r⟩ :
      (r, p_r) ∈ Set.Ioi 0 ×ˢ Set.univ))).differentiableAt one_ne_zero
  have huQ_d : DifferentiableAt ℝ uQ (R t r p_r) :=
    (huQ_c1.contDiffAt (Ici_mem_nhds (hR_pos_all t r p_r hr))).differentiableAt one_ne_zero
  have huF_d : DifferentiableAt ℝ (uF t) r :=
    ((huF_c1 t).contDiffAt (Ici_mem_nhds hr)).differentiableAt one_ne_zero
  obtain ⟨β, hβ_pos, hβ_inj, hQ_pos_β⟩ := exists_three_betas_of_mem_activePlanarSupport hQ_open
    hmem
  have hQreg_i : ∀ i : Fin 3,
      DifferentiableAt ℝ (Function.uncurry Qtilde)
        (P t r p_r ^ 2 / 2 + uQ (R t r p_r) + β i / (2 * R t r p_r ^ 2), β i) ∧
      deriv (fun e ↦ Qtilde e (β i))
        (P t r p_r ^ 2 / 2 + uQ (R t r p_r) + β i / (2 * R t r p_r ^ 2)) ≠ 0 :=
    fun i ↦ hQtilde_reg
      (P t r p_r ^ 2 / 2 + uQ (R t r p_r) + β i / (2 * R t r p_r ^ 2), β i)
      (hβ_pos i) (hQ_pos_β i)
  refine reduced_pde_of_vlasov hr hR0 htR htP hZd.fst hZd.snd huQ_d (hUf t) huF_d
    hβ_pos hβ_inj (fun i ↦ (hQreg_i i).1) (fun i ↦ (hQreg_i i).2) ?_
  intro i x v hxr hxpr hxb
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hxr]; exact hr.ne')
  have hf_pos : 0 < f t x v := by
    rw [hf_ansatz t x hx_ne v, ansatzPhaseFunc_def, ansatzRadial_def, hxr, hxpr, hxb]
    exact hQ_pos_β i
  have hvlas := (hf_vp.1 t x v (hf_supp_vlasov t x v hx_ne hf_pos)).2.2.2.2
  have hev_t : (fun s ↦ f s x v) =ᶠ[𝓝 t] fun s ↦ ansatzPhaseFunc Qtilde uQ R P s x v :=
    Eventually.of_forall fun s ↦ hf_ansatz s x hx_ne v
  have hev_x : (fun y ↦ f t y v) =ᶠ[𝓝 x] fun y ↦ ansatzPhaseFunc Qtilde uQ R P t y v := by
    filter_upwards [isOpen_ne.mem_nhds hx_ne] with y hy
    exact hf_ansatz t y hy v
  have hev_v : (fun w ↦ f t x w) =ᶠ[𝓝 v] fun w ↦ ansatzPhaseFunc Qtilde uQ R P t x w :=
    Eventually.of_forall fun w ↦ hf_ansatz t x hx_ne w
  rw [vlasovResidual_def, ← hev_t.deriv_eq,
    show gradient (fun y ↦ ansatzPhaseFunc Qtilde uQ R P t y v) x =
      gradient (fun y ↦ f t y v) x by simp [gradient, hev_x.fderiv_eq],
    show gradient (fun w ↦ ansatzPhaseFunc Qtilde uQ R P t x w) v =
      gradient (fun w ↦ f t x w) v by simp [gradient, hev_v.fderiv_eq], ← vlasovResidual_def]
  exact hvlas

private lemma local_radial_ode_on_activeSupport {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {R P : ℝ → ℝ → ℝ → ℝ}
    (hRP_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (R q.1 q.2.1 q.2.2, P q.1 q.2.1 q.2.2)))
    (hS_open : IsOpen (activePlanarSupport Qtilde uQ))
    (hR_pos_all : ∀ t r p_r : ℝ, 0 < r → 0 < R t r p_r)
    (hR_dr_pos : ∀ t r p_r : ℝ, 0 < r → 0 < partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r))
    (hdet_all : ∀ t r p_r : ℝ, jacobianDet2 R P t r p_r = 1)
    (hPDE_Ω : ∀ t r p_r : ℝ, 0 < r → (R t r p_r, P t r p_r) ∈ activePlanarSupport Qtilde uQ →
      partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = 0 ∧
      (P t r p_r * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r) / r ^ 3 -
        (deriv (fun s ↦ R s r p_r) t +
          p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) / R t r p_r ^ 3 = 0))
    {t r p_r : ℝ} (hr : 0 < r) (hmem : (R t r p_r, P t r p_r) ∈ activePlanarSupport Qtilde uQ) :
    partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = R t r p_r / r ∧
      P t r p_r = partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) *
        (r ^ 3 / R t r p_r ^ 3) *
        (deriv (fun s ↦ R s r p_r) t +
          p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) := by
  have hΩ_open_3d : IsOpen
      {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧
        (R p.1 p.2.1 p.2.2, P p.1 p.2.1 p.2.2) ∈ activePlanarSupport Qtilde uQ} :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      (hS_open.preimage hRP_cd.continuous)
  have hnhds3 : {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧
      (R p.1 p.2.1 p.2.2, P p.1 p.2.1 p.2.2) ∈ activePlanarSupport Qtilde uQ} ∈ 𝓝 (t, r, p_r) :=
    hΩ_open_3d.mem_nhds ⟨hr, hmem⟩
  have hnhds2 : {q : ℝ × ℝ | 0 < q.1 ∧ (R t q.1 q.2, P t q.1 q.2) ∈ activePlanarSupport Qtilde uQ} ∈
      𝓝 (r, p_r) :=
    (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds hnhds3
  refine local_radial_ode_on_omega hRP_cd hr (hR_pos_all t r p_r hr) (hR_dr_pos t r p_r hr)
    (Filter.Eventually.mono hnhds3 fun p hp ↦ (hPDE_Ω p.1 p.2.1 p.2.2 hp.1 hp.2).1)
    (Filter.Eventually.mono hnhds2 fun q hq ↦
      prod_partial_eq_one (hdet_all t q.1 q.2) (hPDE_Ω t q.1 q.2 hq.1 hq.2).1)
    (Filter.Eventually.mono hnhds2 fun q hq ↦
      ⟨hq.1, hR_pos_all t q.1 q.2 hq.1, hR_dr_pos t q.1 q.2 hq.1,
        (hPDE_Ω t q.1 q.2 hq.1 hq.2).2⟩)

private lemma linear_scale_on_activeSupport {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {R P : ℝ → ℝ → ℝ → ℝ} {σ : ℝ → ℝ} {I : Set ℝ} {δ₀ ε₀ : ℝ}
    (hI_conn : IsPreconnected I) (hI_pos : I ⊆ Set.Ioi 0) (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀)
    (hS_open : IsOpen (activePlanarSupport Qtilde uQ))
    (hS_sub : activePlanarSupport Qtilde uQ ⊆ I ×ˢ Set.univ)
    (hS_slice : ∀ R' ∈ I,
      ({P' : ℝ | (R', P') ∈ activePlanarSupport Qtilde uQ}).Nonempty ∧
        IsPreconnected {P' : ℝ | (R', P') ∈ activePlanarSupport Qtilde uQ})
    (hS_origin : Set.Ioo 0 δ₀ ×ˢ Set.Ioo (-ε₀) ε₀ ⊆ activePlanarSupport Qtilde uQ)
    (hRP_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (R q.1 q.2.1 q.2.2, P q.1 q.2.1 q.2.2)))
    (hZ_c1 : ∀ t : ℝ, ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ))
    (hZ_bij : ∀ t : ℝ, Set.BijOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ))
    (hR_lim : ∀ t p_r : ℝ, Tendsto (fun δ ↦ R t δ p_r / δ) (𝓝[>] 0) (𝓝 (σ t)))
    (hR_dr_pos : ∀ t r p_r : ℝ, 0 < r → 0 < partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r))
    (hdet_all : ∀ t r p_r : ℝ, jacobianDet2 R P t r p_r = 1)
    (hR_pos_all : ∀ t r p_r : ℝ, 0 < r → 0 < R t r p_r)
    (hPDE_snd : ∀ t r p_r : ℝ, 0 < r →
      (R t r p_r, P t r p_r) ∈ activePlanarSupport Qtilde uQ →
        partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = 0)
    (hode_fst : ∀ t r p_r : ℝ, 0 < r →
      (R t r p_r, P t r p_r) ∈ activePlanarSupport Qtilde uQ →
        partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = R t r p_r / r)
    (t : ℝ) :
    (∃ r₁ p₁ : ℝ, 0 < r₁ ∧ (R t r₁ p₁, P t r₁ p₁) ∈ activePlanarSupport Qtilde uQ) ∧
      (∀ r p_r : ℝ, 0 < r →
        (R t r p_r, P t r p_r) ∈ activePlanarSupport Qtilde uQ → R t r p_r = σ t * r) := by
  let S_Q := activePlanarSupport Qtilde uQ
  obtain ⟨_, p₀, hR0, hP0⟩ := origin_fiber_zero hRP_cd (hR_lim t) (hR_dr_pos t) (hdet_all t)
  have hZ_δ : Continuous (fun δ : ℝ ↦ (R t δ p₀, P t δ p₀)) :=
    (hRP_cd.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).continuous
  have hlim_Z0 : Tendsto (fun δ : ℝ ↦ (R t δ p₀, P t δ p₀)) (𝓝[>] 0)
      (𝓝 (R t 0 p₀, P t 0 p₀)) :=
    hZ_δ.continuousAt.mono_left nhdsWithin_le_nhds
  have hlim_Z : Tendsto (fun δ : ℝ ↦ (R t δ p₀, P t δ p₀)) (𝓝[>] 0) (𝓝 (0, 0)) := by
    rwa [hR0, hP0] at hlim_Z0
  have hbox_nhds : Set.Iio δ₀ ×ˢ Set.Ioo (-ε₀) ε₀ ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    (isOpen_Iio.prod isOpen_Ioo).mem_nhds ⟨hδ₀, by linarith, by linarith⟩
  have hev_S : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ (R t δ p₀, P t δ p₀) ∈ S_Q := by
    filter_upwards [self_mem_nhdsWithin, hlim_Z.eventually hbox_nhds] with δ (hδ : 0 < δ) hmem_b
    exact ⟨hδ, hS_origin ⟨⟨hR_pos_all t δ p₀ hδ, hmem_b.1⟩, hmem_b.2⟩⟩
  obtain ⟨r₁, hr₁_pos, hr₁_S⟩ := hev_S.exists
  let a_t : ℝ := R t r₁ p₀ / r₁
  have ha_t_pos : 0 < a_t := div_pos (hR_pos_all t r₁ p₀ hr₁_pos) hr₁_pos
  have hIm_t : ∀ r_tilde : ℝ,
      (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) '' (Set.Ioo 0 r_tilde ×ˢ Set.univ) ∩ S_Q =
        (Set.Ioo 0 (a_t * r_tilde) ×ˢ Set.univ) ∩ S_Q := fun r_tilde ↦
    image_inter_support_eq_of_radial_ode hI_conn hI_pos hS_open hS_sub hS_slice (hZ_c1 t) (hZ_bij t)
      (fun q _ ↦ by rw [hdet_all t q.1 q.2]; exact one_ne_zero)
      (fun q hq hqS ↦ hPDE_snd t q.1 q.2 hq.1 hqS)
      (fun q hq hqS ↦ hode_fst t q.1 q.2 hq.1 hqS)
      ⟨(r₁, p₀), ⟨Set.mem_Ioi.mpr hr₁_pos, Set.mem_univ _⟩, hr₁_S, rfl⟩
  have hR_at : ∀ r p_r : ℝ, 0 < r → (R t r p_r, P t r p_r) ∈ S_Q → R t r p_r = a_t * r := by
    intro r p_r hr hmem
    have hle : R t r p_r ≤ a_t * r := by
      by_contra hgt; push Not at hgt
      let ε : ℝ := (R t r p_r - a_t * r) / (2 * a_t)
      have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (mul_pos two_pos ha_t_pos)
      have hmem_lhs : (R t r p_r, P t r p_r) ∈
          (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) '' (Set.Ioo 0 (r + ε) ×ˢ Set.univ) ∩ S_Q :=
        ⟨⟨(r, p_r), ⟨⟨hr, by linarith⟩, Set.mem_univ _⟩, rfl⟩, hmem⟩
      rw [hIm_t (r + ε)] at hmem_lhs
      have hlt : R t r p_r < a_t * (r + ε) := hmem_lhs.1.1.2
      have heq_ε : a_t * (r + ε) = a_t * r + (R t r p_r - a_t * r) / 2 := by
        dsimp only [ε]; field_simp [ha_t_pos.ne']
      linarith
    have hge : a_t * r ≤ R t r p_r := by
      by_contra hlt; push Not at hlt
      have hmem_rhs : (R t r p_r, P t r p_r) ∈ (Set.Ioo 0 (a_t * r) ×ˢ Set.univ) ∩ S_Q :=
        ⟨⟨⟨hR_pos_all t r p_r hr, hlt⟩, Set.mem_univ _⟩, hmem⟩
      rw [← hIm_t r] at hmem_rhs
      obtain ⟨q', ⟨⟨hq'0, hq'r⟩, _⟩, hZq'⟩ := hmem_rhs.1
      have hinj := (hZ_bij t).injOn
        (⟨Set.mem_Ioi.mpr hq'0, Set.mem_univ q'.2⟩ : q' ∈ Set.Ioi 0 ×ˢ Set.univ)
        (⟨Set.mem_Ioi.mpr hr, Set.mem_univ p_r⟩ : (r, p_r) ∈ Set.Ioi 0 ×ˢ Set.univ) hZq'
      have hq'1 : q'.1 = r := congrArg Prod.fst hinj
      linarith
    exact le_antisymm hle hge
  have ha_t_eq : a_t = σ t := by
    have hlim_a : Tendsto (fun δ ↦ R t δ p₀ / δ) (𝓝[>] 0) (𝓝 a_t) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_S] with δ ⟨hδ, hδS⟩
      rw [hR_at δ p₀ hδ hδS, mul_div_cancel_right₀ _ hδ.ne']
    exact tendsto_nhds_unique hlim_a (hR_lim t p₀)
  refine ⟨⟨r₁, p₀, hr₁_pos, hr₁_S⟩, fun r p_r hr hmem ↦ ?_⟩
  rw [hR_at r p_r hr hmem, ha_t_eq]

private lemma extend_scale_ode_all_times {σ : ℝ → ℝ} {α : ℝ}
    (hσ_cd : ContDiff ℝ 2 σ) (hderiv_σ_c1 : ContDiff ℝ 1 (deriv σ))
    (hode_ne1 : ∀ t : ℝ, σ t ≠ 1 →
      2 * deriv σ t ^ 2 - σ t * deriv (deriv σ) t = α * σ t ^ 5 * (σ t - 1)) :
    ∀ t : ℝ, 2 * deriv σ t ^ 2 - σ t * deriv (deriv σ) t = α * σ t ^ 5 * (σ t - 1) := by
  let T_set : Set ℝ := {t : ℝ | σ t ≠ 1}
  intro t
  by_cases ht1 : σ t = 1
  · by_cases ht_cl : t ∈ closure T_set
    · obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp ht_cl
      have hLHS_cont : Continuous (fun s ↦ 2 * deriv σ s ^ 2 - σ s * deriv (deriv σ) s) := by
        have h1 : Continuous (deriv σ) := hderiv_σ_c1.continuous
        have h2 : Continuous (deriv (deriv σ)) := hderiv_σ_c1.continuous_deriv le_rfl
        have h0 : Continuous σ := hσ_cd.continuous
        fun_prop
      have hRHS_cont : Continuous (fun s ↦ α * σ s ^ 5 * (σ s - 1)) := by
        have h0 : Continuous σ := hσ_cd.continuous
        fun_prop
      have hL := hLHS_cont.continuousAt.tendsto.comp hu_lim
      have hR := hRHS_cont.continuousAt.tendsto.comp hu_lim
      have heq_u : ∀ n : ℕ, 2 * deriv σ (u n) ^ 2 - σ (u n) * deriv (deriv σ) (u n) =
          α * σ (u n) ^ 5 * (σ (u n) - 1) := fun n ↦ hode_ne1 (u n) (hu_mem n)
      exact tendsto_nhds_unique hL (hR.congr fun n ↦ (heq_u n).symm)
    · have hnhds : (closure T_set)ᶜ ∈ 𝓝 t := isClosed_closure.isOpen_compl.mem_nhds ht_cl
      have hev_one : σ =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hnhds] with s (hs : s ∉ closure T_set)
        by_contra hs1
        exact hs (subset_closure hs1)
      have hd1 : deriv σ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hev_one.eventually_nhds] with s (hs : σ =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ))
        rw [hs.deriv_eq, deriv_const]
      have hd1_t : deriv σ t = 0 := hd1.self_of_nhds
      have hd2_t : deriv (deriv σ) t = 0 := by rw [hd1.deriv_eq, deriv_const]
      rw [ht1, hd1_t, hd2_t]
      ring
  · exact hode_ne1 t ht1

/-- **Kurth rigidity theorem**: suppose a spherically symmetric steady state
`Q = jeansPhaseFunc Qtilde uQ` (`x ≠ 0`) with `C^1` radial potential `UQ x = uQ ‖x‖` (`uQ''(0)`
existing) and a time-dependent ansatz `f(t) = ansatzPhaseFunc Qtilde uQ R P t` (`x ≠ 0`) with
`C^1` radial potential `Uf t x = uF t ‖x‖` solve the three-dimensional gravitational
Vlasov-Poisson system (with `f > 0` contained in the open Vlasov locus `ΩVlasov_f` away from
`x = 0`), where `(R, P)` is a `C^2` planar transformation independent of `β` with `B = β`
constant, bijective on `(0, ∞) × ℝ` at each time `t`, governed by a `C^2` time-dependent
Hamiltonian `H(t, R, P)`, and satisfying:
1. **Steady-state & active-support regularity**: `Qtilde ≥ 0` is measurable with open positive
   locus `{(e, β) | 0 < β ∧ 0 < Qtilde e β}` on which `Qtilde` is differentiable with
   `∂_e Qtilde ≠ 0`, `deriv uQ 0 = 0`, and `activePlanarSupport Qtilde uQ ⊆ I × ℝ` for a
   preconnected radial set `I ⊆ (0, ∞)` (either bounded `(0, R_max)` or unbounded `(0, ∞)`) with
   nonempty preconnected vertical momentum slices for every `R' ∈ I` and an origin-adjacent box
   `(0, δ₀) × (-ε₀, ε₀) ⊆ activePlanarSupport Qtilde uQ` (`δ₀, ε₀ > 0`);
2. **Radial monotonicity & origin slope**: `∂_r R > 0` for `r > 0` and
   `R(t, δ, p_r) / δ → σ(t)` as `δ → 0+`;
3. **Unit initial Jacobian**: `jacobianDet2 R P 0 r p_r = 1`;
4. **Non-stationarity**: `∃ t₀, σ t₀ ≠ 1` (excluding the stationary identity `R(t, r) ≡ r`).

Then `∂_{p_r} R = 0` on the open active preimage `Z_t⁻¹(activePlanarSupport Qtilde uQ)`, and
setting `α = deriv (deriv uQ) 0` and `φ(t) = (σ t)⁻¹`, we have `deriv uQ r = α * r` for all
`r ∈ closure I`, `R(t, r, p_r) = r / φ(t)` and `P(t, r, p_r) = φ(t) * p_r - deriv φ t * r` on the
active preimage, and `IsKurthScaleODE α φ`. -/
theorem kurth_rigidity_theorem
    {Q : Vec3 → Vec3 → ℝ} {UQ : Vec3 → ℝ} {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {f : ℝ → Vec3 → Vec3 → ℝ} {Uf : ℝ → Vec3 → ℝ} {uF : ℝ → ℝ → ℝ}
    {R P : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    {ΩVlasov_Q ΩVlasov_f : Set (ℝ × Vec3 × Vec3)}
    {SQ_rad : Finset ℝ} {Sf : ℝ → Finset ℝ}
    {I : Set ℝ} {δ₀ ε₀ : ℝ}
    (hI_conn : IsPreconnected I) (hI_pos : I ⊆ Set.Ioi 0)
    (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀)
    (hQ_vp : IsGravitationalVlasovPoissonOn (fun _ ↦ Q) (fun _ ↦ UQ) ΩVlasov_Q
      {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (SQ_rad : Set ℝ)})
    (hQ_ansatz : ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3, Q x v = jeansPhaseFunc Qtilde uQ x v)
    (hUQ : ∀ x : Vec3, UQ x = uQ ‖x‖)
    (hUQ_c1 : ContDiff ℝ 1 UQ)
    (huQ_c2_zero : DifferentiableAt ℝ (deriv uQ) 0)
    (huQ_deriv_zero : deriv uQ 0 = 0)
    (hQtilde_nn : ∀ e β : ℝ, 0 ≤ β → 0 ≤ Qtilde e β)
    (hQtilde_meas : Measurable (Function.uncurry Qtilde))
    (hQ_open : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ 0 < Qtilde q.1 q.2})
    (hQtilde_reg : ∀ q : ℝ × ℝ, 0 < q.2 → 0 < Qtilde q.1 q.2 →
      DifferentiableAt ℝ (Function.uncurry Qtilde) q ∧
        deriv (fun e ↦ Qtilde e q.2) q.1 ≠ 0)
    (hS_sub : activePlanarSupport Qtilde uQ ⊆ I ×ˢ Set.univ)
    (hS_slice : ∀ R' ∈ I,
      ({P' : ℝ | (R', P') ∈ activePlanarSupport Qtilde uQ}).Nonempty ∧
        IsPreconnected {P' : ℝ | (R', P') ∈ activePlanarSupport Qtilde uQ})
    (hS_origin : Set.Ioo 0 δ₀ ×ˢ Set.Ioo (-ε₀) ε₀ ⊆ activePlanarSupport Qtilde uQ)
    (hf_vp : IsGravitationalVlasovPoissonOn f Uf ΩVlasov_f
      {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (Sf q.1 : Set ℝ)})
    (hf_ansatz : ∀ t : ℝ, ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3,
      f t x v = ansatzPhaseFunc Qtilde uQ R P t x v)
    (hf_supp_vlasov : ∀ t : ℝ, ∀ x v : Vec3, x ≠ 0 → 0 < f t x v → (t, x, v) ∈ ΩVlasov_f)
    (hUf : ∀ t : ℝ, ∀ x : Vec3, Uf t x = uF t ‖x‖)
    (hUf_c1 : ∀ t : ℝ, ContDiff ℝ 1 (Uf t))
    (hRP_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (R q.1 q.2.1 q.2.2, P q.1 q.2.1 q.2.2)))
    (hZ_bij : ∀ t : ℝ, Set.BijOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ))
    (hH_cd : ContDiff ℝ 2 (Function.uncurry H))
    (hODE : ∀ r p_r s : ℝ, HasDerivAt (fun τ ↦ (R τ r p_r, P τ r p_r))
      (partialSnd (H s) (R s r p_r, P s r p_r), -partialFst (H s) (R s r p_r, P s r p_r)) s)
    (hR_dr_pos : ∀ t r p_r : ℝ, 0 < r → 0 < partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r))
    (hR_lim : ∀ t p_r : ℝ, Tendsto (fun δ ↦ R t δ p_r / δ) (𝓝[>] 0) (𝓝 (σ t)))
    (hdet0 : ∀ r p_r : ℝ, jacobianDet2 R P 0 r p_r = 1)
    (hNonStatic : ∃ t₀ : ℝ, σ t₀ ≠ 1) :
    ∃ (α : ℝ) (φ : ℝ → ℝ),
      α = deriv (deriv uQ) 0 ∧
      (∀ t r p_r : ℝ, 0 < r →
        (R t r p_r, P t r p_r) ∈ activePlanarSupport Qtilde uQ →
          partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = 0) ∧
      (∀ r ∈ closure I, deriv uQ r = α * r) ∧
      (∀ t r p_r : ℝ, 0 < r →
        (R t r p_r, P t r p_r) ∈ activePlanarSupport Qtilde uQ →
          R t r p_r = r / φ t ∧ P t r p_r = φ t * p_r - deriv φ t * r) ∧
      IsKurthScaleODE α φ := by
  let S_Q : Set (ℝ × ℝ) := activePlanarSupport Qtilde uQ
  have hIoo_sub_I : Set.Ioo 0 δ₀ ⊆ I := fun r hr ↦
    (hS_sub (a := (r, (0 : ℝ))) (hS_origin ⟨hr, neg_lt_zero.mpr hε₀, hε₀⟩)).1
  have huQ_c1 : ContDiffOn ℝ 1 uQ (Set.Ici 0) := u_profile_c1_of_vp hUQ hUQ_c1
  have huF_c1 : ∀ t : ℝ, ContDiffOn ℝ 1 (uF t) (Set.Ici 0) :=
    fun t ↦ u_profile_c1_of_vp (hUf t) (hUf_c1 t)
  have hS_open : IsOpen S_Q := isOpen_activePlanarSupport huQ_c1.continuousOn hQ_open
  have hRP_uncurry : ContDiffOn ℝ 2
      (Function.uncurry fun s (q : ℝ × ℝ) ↦ (R s q.1 q.2, P s q.1 q.2))
      (Set.univ ×ˢ Set.univ) := by
    have heq : (Function.uncurry fun s (q : ℝ × ℝ) ↦ (R s q.1 q.2, P s q.1 q.2)) =
        fun p : ℝ × (ℝ × ℝ) ↦ (R p.1 p.2.1 p.2.2, P p.1 p.2.1 p.2.2) :=
      funext fun ⟨_, _, _⟩ ↦ rfl
    rw [heq]; exact hRP_cd.contDiffOn
  have hdet_all : ∀ t r p_r : ℝ, jacobianDet2 R P t r p_r = 1 := fun t r p_r ↦ by
    have hH_loc : ∀ s : ℝ, ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (R s r p_r, P s r p_r) ∈ V ∧
        ContDiffOn ℝ 2 (H s) V := fun s ↦
      ⟨Set.univ, isOpen_univ, Set.mem_univ _,
        (hH_cd.comp (contDiff_const.prodMk contDiff_id)).contDiffOn⟩
    rw [jacobianDet2_eq_initial_of_hamiltonian isOpen_univ hRP_uncurry (Set.mem_univ (r, p_r))
      hH_loc Filter.univ_mem (fun z' _ s ↦ hODE z'.1 z'.2 s) t, hdet0 r p_r]
  have hZ_c1 : ∀ t : ℝ, ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ) := fun t ↦
    ((hRP_cd.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))).of_le
      (by norm_num)).contDiffOn
  have hR_pos_all : ∀ t r p_r : ℝ, 0 < r → 0 < R t r p_r := fun t r p_r hr ↦
    ((hZ_bij t).mapsTo (x := (r, p_r)) ⟨Set.mem_Ioi.mpr hr, Set.mem_univ p_r⟩).1
  have hPDE_Ω : ∀ t r p_r : ℝ, 0 < r → (R t r p_r, P t r p_r) ∈ S_Q →
      partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = 0 ∧
      (P t r p_r * (deriv (fun s ↦ P s r p_r) t + p_r * partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2)
          (r, p_r) - deriv (uF t) r * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r)) +
        deriv uQ (R t r p_r) * (deriv (fun s ↦ R s r p_r) t +
          p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) = 0) ∧
      (P t r p_r * partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r) / r ^ 3 -
        (deriv (fun s ↦ R s r p_r) t +
          p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) / R t r p_r ^ 3 = 0) :=
    fun _ _ _ hr hmem ↦ reduced_pde_on_activeSupport huQ_c1 huF_c1 hQ_open hQtilde_reg hf_vp
      hf_ansatz hf_supp_vlasov hUf hRP_cd hZ_c1 hR_pos_all hr hmem
  have hode_Ω : ∀ t r p_r : ℝ, 0 < r → (R t r p_r, P t r p_r) ∈ S_Q →
      partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = R t r p_r / r ∧
        P t r p_r = partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) *
          (r ^ 3 / R t r p_r ^ 3) *
          (deriv (fun s ↦ R s r p_r) t +
            p_r * partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r)) :=
    fun _ _ _ hr hmem ↦ local_radial_ode_on_activeSupport hRP_cd hS_open hR_pos_all hR_dr_pos
      hdet_all (fun s x y hx hm ↦ ⟨(hPDE_Ω s x y hx hm).1, (hPDE_Ω s x y hx hm).2.2⟩) hr hmem
  have hσ_pos : ∀ t : ℝ, 0 < σ t :=
    fun t ↦ (origin_fiber_zero hRP_cd (hR_lim t) (hR_dr_pos t) (hdet_all t)).1
  have hΩ_main : ∀ t : ℝ, (∃ r₁ p₁ : ℝ, 0 < r₁ ∧ (R t r₁ p₁, P t r₁ p₁) ∈ S_Q) ∧
      (∀ r p_r : ℝ, 0 < r → (R t r p_r, P t r p_r) ∈ S_Q → R t r p_r = σ t * r) :=
    fun t ↦ linear_scale_on_activeSupport hI_conn hI_pos hδ₀ hε₀ hS_open hS_sub hS_slice hS_origin
      hRP_cd hZ_c1 hZ_bij hR_lim hR_dr_pos hdet_all hR_pos_all
      (fun s x y hx hm ↦ (hPDE_Ω s x y hx hm).1) (fun s x y hx hm ↦ (hode_Ω s x y hx hm).1) t
  have hΩ_ne : ∀ t : ℝ, ∃ r₁ p₁ : ℝ, 0 < r₁ ∧ (R t r₁ p₁, P t r₁ p₁) ∈ S_Q :=
    fun t ↦ (hΩ_main t).1
  have hR_lin_Ω : ∀ t r p_r : ℝ, 0 < r → (R t r p_r, P t r p_r) ∈ S_Q → R t r p_r = σ t * r :=
    fun t r p_r hr hmem ↦ (hΩ_main t).2 r p_r hr hmem
  obtain ⟨hσ_cd, hP_lin_Ω⟩ := sigma_c2_and_P_on_omega hRP_cd hS_open hσ_pos hΩ_ne hR_lin_Ω
    (fun t r p_r hr hmem ↦ (hode_Ω t r p_r hr hmem).2)
  have humd_Ω : ∀ t r p_r : ℝ, 0 < r → (R t r p_r, P t r p_r) ∈ S_Q →
      deriv (uF t) r = (R t r p_r ^ 2 / r ^ 2) * deriv uQ (R t r p_r) := by
    intro t r p_r hr hmem
    have hR_eq : R t r p_r = σ t * r := hR_lin_Ω t r p_r hr hmem
    have hIm_r :
        (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2)) '' (Set.Ioo 0 r ×ˢ Set.univ) ∩ S_Q =
          (Set.Ioo 0 (σ t * r) ×ˢ Set.univ) ∩ S_Q :=
      image_inter_support_eq_of_radial_ode hI_conn hI_pos hS_open hS_sub hS_slice (hZ_c1 t)
        (hZ_bij t) (fun q _ ↦ by rw [hdet_all t q.1 q.2]; exact one_ne_zero)
        (fun q hq hqS ↦ (hPDE_Ω t q.1 q.2 hq.1 hqS).1)
        (fun q hq hqS ↦ (hode_Ω t q.1 q.2 hq.1 hqS).1)
        ⟨(r, p_r), ⟨Set.mem_Ioi.mpr hr, Set.mem_univ _⟩, hmem,
          by rw [hR_eq, mul_div_cancel_right₀ _ hr.ne']⟩
    have humd := deriv_uF_eq_of_activePlanarSupport hr (mul_pos (hσ_pos t) hr) hQtilde_meas
      hQtilde_nn hQ_open hQ_ansatz hUQ huQ_c1 hQ_vp (hf_ansatz t) (hUf t) (huF_c1 t) hf_vp
      (hZ_c1 t) (hZ_bij t) (fun q _ ↦ by rw [hdet_all t q.1 q.2, abs_one]) hIm_r
    rwa [← hR_eq] at humd
  have hcarca_Ω : ∀ t r p_r : ℝ, 0 < r → (R t r p_r, P t r p_r) ∈ S_Q → P t r p_r ≠ 0 →
      r ^ 3 * (deriv (fun s ↦ P s r p_r) t +
          p_r * partialFst (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r)) +
        R t r p_r ^ 2 * (R t r p_r - r) * deriv uQ (R t r p_r) *
          partialSnd (fun q : ℝ × ℝ ↦ P t q.1 q.2) (r, p_r) = 0 := fun t r p_r hr hmem hP0 ↦
    radial_pde_transport_eq hr.ne' (hR_pos_all t r p_r hr).ne' hP0
      (hPDE_Ω t r p_r hr hmem).2.1 (hPDE_Ω t r p_r hr hmem).2.2 (humd_Ω t r p_r hr hmem)
  have hhaberl_Ω : ∀ {t r p₀ : ℝ}, 0 < r → σ t ≠ 1 → (R t r p₀, P t r p₀) ∈ S_Q →
      deriv uQ (σ t * r) =
        ((2 * deriv σ t ^ 2 - σ t * deriv (deriv σ) t) / (σ t ^ 5 * (σ t - 1))) * (σ t * r) :=
    fun hr ht1 hmem0 ↦ haberl_from_P_linear_on_omega hRP_cd hS_open hσ_cd hσ_pos hR_lin_Ω
      hP_lin_Ω hcarca_Ω hr ht1 hmem0
  let α : ℝ := deriv (deriv uQ) 0
  have hα_sep : (∀ R' ∈ I, deriv uQ R' = α * R') ∧
      (∀ t : ℝ, σ t ≠ 1 →
        2 * deriv σ t ^ 2 - σ t * deriv (deriv σ) t = α * σ t ^ 5 * (σ t - 1)) := by
    let α₀ : ℝ := deriv uQ (δ₀ / 2) / (δ₀ / 2)
    have hsep0 := separation_of_variables_potential_and_scale (a := σ) (uQ := uQ)
      (T_set := {t : ℝ | σ t ≠ 1}) (R_img := I) (α := α₀)
      hσ_pos (fun _ ht ↦ ht) hNonStatic (fun _ hR' ↦ hI_pos hR')
      (fun t _ R' hR' ↦ ⟨R' / σ t, div_pos (hI_pos hR') (hσ_pos t),
        mul_div_cancel₀ _ (hσ_pos t).ne'⟩)
      (fun t ht r hr hmem_img ↦ by
        obtain ⟨P', hP'S⟩ := (hS_slice (σ t * r) hmem_img).1
        obtain ⟨q₀, hq₀D, hZq₀⟩ := (hZ_bij t).surjOn
          (⟨hI_pos hmem_img, Set.mem_univ P'⟩ : (σ t * r, P') ∈ Set.Ioi 0 ×ˢ Set.univ)
        have hZq₀' : R t q₀.1 q₀.2 = σ t * r ∧ P t q₀.1 q₀.2 = P' :=
          Prod.ext_iff.mp hZq₀
        have hq₀S : (R t q₀.1 q₀.2, P t q₀.1 q₀.2) ∈ S_Q := by
          rw [hZq₀'.1, hZq₀'.2]
          exact hP'S
        have hq₀_lin : R t q₀.1 q₀.2 = σ t * q₀.1 := hR_lin_Ω t q₀.1 q₀.2 hq₀D.1 hq₀S
        have hq₀1 : q₀.1 = r := mul_left_cancel₀ (hσ_pos t).ne' (hq₀_lin.symm.trans hZq₀'.1)
        have hmem_r : (R t r q₀.2, P t r q₀.2) ∈ S_Q := hq₀1 ▸ hq₀S
        exact hhaberl_Ω hr ht hmem_r)
      ⟨δ₀ / 2, hIoo_sub_I ⟨half_pos hδ₀, half_lt_self hδ₀⟩, rfl⟩
    have hα_eq : α = α₀ :=
      deriv_deriv_uQ_zero_eq hδ₀ huQ_c2_zero fun r hr ↦ hsep0.1 r (hIoo_sub_I hr)
    rwa [← hα_eq] at hsep0
  have hderiv_σ_c1 : ContDiff ℝ 1 (deriv σ) := by
    have heq : deriv σ = fun s ↦ fderiv ℝ σ s (1 : ℝ) := funext fun s ↦ by simp
    rw [heq]
    exact (hσ_cd.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hode_all : ∀ t : ℝ,
      2 * deriv σ t ^ 2 - σ t * deriv (deriv σ) t = α * σ t ^ 5 * (σ t - 1) :=
    extend_scale_ode_all_times hσ_cd hderiv_σ_c1 hα_sep.2
  let φ : ℝ → ℝ := fun t ↦ (σ t)⁻¹
  have hφ_ode : IsKurthScaleODE α φ := by
    refine isKurthScaleODE_inv (fun t ↦ (hσ_pos t).ne') ?_ ?_ hode_all
    · intro t; exact (hσ_cd.differentiable (by norm_num) t).hasDerivAt
    · intro t; exact (hderiv_σ_c1.differentiable one_ne_zero t).hasDerivAt
  refine ⟨α, φ, rfl, fun t r p_r hr hmem ↦ (hPDE_Ω t r p_r hr hmem).1,
    deriv_uQ_linear_closure_of_open hI_pos huQ_c1 huQ_deriv_zero hα_sep.1, ?_, hφ_ode⟩
  intro t r p_r hr hmem
  have hR_eq : R t r p_r = r / φ t := by
    rw [hR_lin_Ω t r p_r hr hmem]
    dsimp only [φ]
    rw [div_inv_eq_mul, mul_comm]
  have hφ_deriv : deriv φ t = -deriv σ t / σ t ^ 2 := by
    have hd_inv : ∀ s : ℝ, HasDerivAt φ (-deriv σ s / σ s ^ 2) s := fun s ↦
      (((hσ_cd.differentiable (by norm_num) s).hasDerivAt).inv (hσ_pos s).ne').congr_deriv
        (by ring)
    exact (hd_inv t).deriv
  refine ⟨hR_eq, ?_⟩
  rw [hP_lin_Ω t r p_r hr hmem, hφ_deriv]
  dsimp only [φ]
  ring

/-- **Kurth radial potential recovery on `closure I`**: under the hypotheses of
`kurth_rigidity_theorem`, integrating `deriv uQ r = α * r` on `closure I` recovers the harmonic
profile `uQ r = α * r ^ 2 / 2 + uQ 0` for all `r ∈ closure I`. -/
theorem kurth_rigidity_profile_on_closure
    {Q : Vec3 → Vec3 → ℝ} {UQ : Vec3 → ℝ} {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {f : ℝ → Vec3 → Vec3 → ℝ} {Uf : ℝ → Vec3 → ℝ} {uF : ℝ → ℝ → ℝ}
    {R P : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    {ΩVlasov_Q ΩVlasov_f : Set (ℝ × Vec3 × Vec3)}
    {SQ_rad : Finset ℝ} {Sf : ℝ → Finset ℝ}
    {I : Set ℝ} {δ₀ ε₀ : ℝ}
    (hI_conn : IsPreconnected I) (hI_pos : I ⊆ Set.Ioi 0)
    (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀)
    (hQ_vp : IsGravitationalVlasovPoissonOn (fun _ ↦ Q) (fun _ ↦ UQ) ΩVlasov_Q
      {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (SQ_rad : Set ℝ)})
    (hQ_ansatz : ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3, Q x v = jeansPhaseFunc Qtilde uQ x v)
    (hUQ : ∀ x : Vec3, UQ x = uQ ‖x‖)
    (hUQ_c1 : ContDiff ℝ 1 UQ)
    (huQ_c2_zero : DifferentiableAt ℝ (deriv uQ) 0)
    (huQ_deriv_zero : deriv uQ 0 = 0)
    (hQtilde_nn : ∀ e β : ℝ, 0 ≤ β → 0 ≤ Qtilde e β)
    (hQtilde_meas : Measurable (Function.uncurry Qtilde))
    (hQ_open : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ 0 < Qtilde q.1 q.2})
    (hQtilde_reg : ∀ q : ℝ × ℝ, 0 < q.2 → 0 < Qtilde q.1 q.2 →
      DifferentiableAt ℝ (Function.uncurry Qtilde) q ∧
        deriv (fun e ↦ Qtilde e q.2) q.1 ≠ 0)
    (hS_sub : activePlanarSupport Qtilde uQ ⊆ I ×ˢ Set.univ)
    (hS_slice : ∀ R' ∈ I,
      ({P' : ℝ | (R', P') ∈ activePlanarSupport Qtilde uQ}).Nonempty ∧
        IsPreconnected {P' : ℝ | (R', P') ∈ activePlanarSupport Qtilde uQ})
    (hS_origin : Set.Ioo 0 δ₀ ×ˢ Set.Ioo (-ε₀) ε₀ ⊆ activePlanarSupport Qtilde uQ)
    (hf_vp : IsGravitationalVlasovPoissonOn f Uf ΩVlasov_f
      {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (Sf q.1 : Set ℝ)})
    (hf_ansatz : ∀ t : ℝ, ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3,
      f t x v = ansatzPhaseFunc Qtilde uQ R P t x v)
    (hf_supp_vlasov : ∀ t : ℝ, ∀ x v : Vec3, x ≠ 0 → 0 < f t x v → (t, x, v) ∈ ΩVlasov_f)
    (hUf : ∀ t : ℝ, ∀ x : Vec3, Uf t x = uF t ‖x‖)
    (hUf_c1 : ∀ t : ℝ, ContDiff ℝ 1 (Uf t))
    (hRP_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (R q.1 q.2.1 q.2.2, P q.1 q.2.1 q.2.2)))
    (hZ_bij : ∀ t : ℝ, Set.BijOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ))
    (hH_cd : ContDiff ℝ 2 (Function.uncurry H))
    (hODE : ∀ r p_r s : ℝ, HasDerivAt (fun τ ↦ (R τ r p_r, P τ r p_r))
      (partialSnd (H s) (R s r p_r, P s r p_r), -partialFst (H s) (R s r p_r, P s r p_r)) s)
    (hR_dr_pos : ∀ t r p_r : ℝ, 0 < r → 0 < partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r))
    (hR_lim : ∀ t p_r : ℝ, Tendsto (fun δ ↦ R t δ p_r / δ) (𝓝[>] 0) (𝓝 (σ t)))
    (hdet0 : ∀ r p_r : ℝ, jacobianDet2 R P 0 r p_r = 1)
    (hNonStatic : ∃ t₀ : ℝ, σ t₀ ≠ 1) :
    ∃ (α : ℝ) (φ : ℝ → ℝ),
      α = deriv (deriv uQ) 0 ∧
      (∀ t r p_r : ℝ, 0 < r →
        (R t r p_r, P t r p_r) ∈ activePlanarSupport Qtilde uQ →
          partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = 0) ∧
      (∀ r ∈ closure I, uQ r = α * r ^ 2 / 2 + uQ 0) ∧
      (∀ t r p_r : ℝ, 0 < r →
        (R t r p_r, P t r p_r) ∈ activePlanarSupport Qtilde uQ →
          R t r p_r = r / φ t ∧ P t r p_r = φ t * p_r - deriv φ t * r) ∧
      IsKurthScaleODE α φ := by
  obtain ⟨α, φ, hα, hRsnd, hderiv_lin, hRP, hφ⟩ :=
    kurth_rigidity_theorem hI_conn hI_pos hδ₀ hε₀ hQ_vp hQ_ansatz hUQ hUQ_c1 huQ_c2_zero
      huQ_deriv_zero hQtilde_nn hQtilde_meas hQ_open hQtilde_reg hS_sub hS_slice hS_origin hf_vp
      hf_ansatz hf_supp_vlasov hUf hUf_c1 hRP_cd hZ_bij hH_cd hODE hR_dr_pos hR_lim hdet0 hNonStatic
  refine ⟨α, φ, hα, hRsnd, ?_, hRP, hφ⟩
  have hIoo_sub_I : Set.Ioo 0 δ₀ ⊆ I := fun x hx ↦
    (hS_sub (a := (x, (0 : ℝ))) (hS_origin ⟨hx, neg_lt_zero.mpr hε₀, hε₀⟩)).1
  have h0_cl : (0 : ℝ) ∈ closure I :=
    closure_mono hIoo_sub_I (by rw [closure_Ioo hδ₀.ne]; exact ⟨le_rfl, hδ₀.le⟩)
  have hcl_ord : OrdConnected (closure I) := isPreconnected_iff_ordConnected.mp hI_conn.closure
  have hcl_sub : closure I ⊆ Set.Ici 0 :=
    (closure_mono (hI_pos.trans Set.Ioi_subset_Ici_self)).trans isClosed_Ici.closure_eq.subset
  intro r hr
  have huQ_c1 : ContDiffOn ℝ 1 uQ (Set.Ici 0) := u_profile_c1_of_vp hUQ hUQ_c1
  let F : ℝ → ℝ := fun x ↦ uQ x - (α * x ^ 2 / 2 + uQ 0)
  have hIcc_cl : Set.Icc 0 r ⊆ closure I := hcl_ord.out h0_cl hr
  have hF_cont : ContinuousOn F (Set.Icc 0 r) :=
    (huQ_c1.continuousOn.mono Set.Icc_subset_Ici_self).sub
      (((continuous_const.mul (continuous_id.pow 2)).div_const 2).add
        continuous_const).continuousOn
  have hF_deriv_zero : ∀ x ∈ Set.Ioo 0 r, HasDerivAt F 0 x := fun x hx ↦ by
    have hx_diff : DifferentiableAt ℝ uQ x :=
      (huQ_c1.contDiffAt (Ici_mem_nhds hx.1)).differentiableAt one_ne_zero
    have hpoly : HasDerivAt (fun y : ℝ ↦ α * y ^ 2 / 2 + uQ 0) (α * x) x := by
      refine ((((hasDerivAt_pow 2 x).const_mul α).div_const 2).add_const _).congr_deriv ?_
      ring
    have hsub := hx_diff.hasDerivAt.fun_sub hpoly
    rw [hderiv_lin x (hIcc_cl ⟨hx.1.le, hx.2.le⟩), sub_self] at hsub
    exact hsub
  have hF_const : F r = F 0 := by
    rcases eq_or_lt_of_le (hcl_sub hr) with rfl | hpos
    · rfl
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hpos hF_cont hF_deriv_zero
      have hsub : (F r - F 0) / (r - 0) = 0 := hslope.symm
      rw [sub_zero, div_eq_zero_iff] at hsub
      exact sub_eq_zero.mp (hsub.resolve_right hpos.ne')
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at hF_const
  dsimp only [F] at hF_const
  linarith

/-- **Kurth radial potential recovery on `[0, R_max]`**: specialization of
`kurth_rigidity_profile_on_closure` to a bounded open radial interval `I = Set.Ioo 0 R_max`
(`0 < R_max`, where `closure (Set.Ioo 0 R_max) = Set.Icc 0 R_max`). -/
theorem kurth_rigidity_profile_on_Icc
    {Q : Vec3 → Vec3 → ℝ} {UQ : Vec3 → ℝ} {Qtilde : ℝ → ℝ → ℝ} {uQ : ℝ → ℝ}
    {f : ℝ → Vec3 → Vec3 → ℝ} {Uf : ℝ → Vec3 → ℝ} {uF : ℝ → ℝ → ℝ}
    {R P : ℝ → ℝ → ℝ → ℝ} {H : ℝ → ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    {ΩVlasov_Q ΩVlasov_f : Set (ℝ × Vec3 × Vec3)}
    {SQ_rad : Finset ℝ} {Sf : ℝ → Finset ℝ}
    {R_max δ₀ ε₀ : ℝ} (hR_max : 0 < R_max) (hδ₀ : 0 < δ₀) (hε₀ : 0 < ε₀)
    (hQ_vp : IsGravitationalVlasovPoissonOn (fun _ ↦ Q) (fun _ ↦ UQ) ΩVlasov_Q
      {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (SQ_rad : Set ℝ)})
    (hQ_ansatz : ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3, Q x v = jeansPhaseFunc Qtilde uQ x v)
    (hUQ : ∀ x : Vec3, UQ x = uQ ‖x‖)
    (hUQ_c1 : ContDiff ℝ 1 UQ)
    (huQ_c2_zero : DifferentiableAt ℝ (deriv uQ) 0)
    (huQ_deriv_zero : deriv uQ 0 = 0)
    (hQtilde_nn : ∀ e β : ℝ, 0 ≤ β → 0 ≤ Qtilde e β)
    (hQtilde_meas : Measurable (Function.uncurry Qtilde))
    (hQ_open : IsOpen {q : ℝ × ℝ | 0 < q.2 ∧ 0 < Qtilde q.1 q.2})
    (hQtilde_reg : ∀ q : ℝ × ℝ, 0 < q.2 → 0 < Qtilde q.1 q.2 →
      DifferentiableAt ℝ (Function.uncurry Qtilde) q ∧
        deriv (fun e ↦ Qtilde e q.2) q.1 ≠ 0)
    (hS_sub : activePlanarSupport Qtilde uQ ⊆ Set.Ioo 0 R_max ×ˢ Set.univ)
    (hS_slice : ∀ R' ∈ Set.Ioo 0 R_max,
      ({P' : ℝ | (R', P') ∈ activePlanarSupport Qtilde uQ}).Nonempty ∧
        IsPreconnected {P' : ℝ | (R', P') ∈ activePlanarSupport Qtilde uQ})
    (hS_origin : Set.Ioo 0 δ₀ ×ˢ Set.Ioo (-ε₀) ε₀ ⊆ activePlanarSupport Qtilde uQ)
    (hf_vp : IsGravitationalVlasovPoissonOn f Uf ΩVlasov_f
      {q : ℝ × Vec3 | ‖q.2‖ ∉ insert (0 : ℝ) (Sf q.1 : Set ℝ)})
    (hf_ansatz : ∀ t : ℝ, ∀ x : Vec3, x ≠ 0 → ∀ v : Vec3,
      f t x v = ansatzPhaseFunc Qtilde uQ R P t x v)
    (hf_supp_vlasov : ∀ t : ℝ, ∀ x v : Vec3, x ≠ 0 → 0 < f t x v → (t, x, v) ∈ ΩVlasov_f)
    (hUf : ∀ t : ℝ, ∀ x : Vec3, Uf t x = uF t ‖x‖)
    (hUf_c1 : ∀ t : ℝ, ContDiff ℝ 1 (Uf t))
    (hRP_cd : ContDiff ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ (R q.1 q.2.1 q.2.2, P q.1 q.2.1 q.2.2)))
    (hZ_bij : ∀ t : ℝ, Set.BijOn (fun q : ℝ × ℝ ↦ (R t q.1 q.2, P t q.1 q.2))
      (Set.Ioi 0 ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ))
    (hH_cd : ContDiff ℝ 2 (Function.uncurry H))
    (hODE : ∀ r p_r s : ℝ, HasDerivAt (fun τ ↦ (R τ r p_r, P τ r p_r))
      (partialSnd (H s) (R s r p_r, P s r p_r), -partialFst (H s) (R s r p_r, P s r p_r)) s)
    (hR_dr_pos : ∀ t r p_r : ℝ, 0 < r → 0 < partialFst (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r))
    (hR_lim : ∀ t p_r : ℝ, Tendsto (fun δ ↦ R t δ p_r / δ) (𝓝[>] 0) (𝓝 (σ t)))
    (hdet0 : ∀ r p_r : ℝ, jacobianDet2 R P 0 r p_r = 1)
    (hNonStatic : ∃ t₀ : ℝ, σ t₀ ≠ 1) :
    ∃ (α : ℝ) (φ : ℝ → ℝ),
      α = deriv (deriv uQ) 0 ∧
      (∀ t r p_r : ℝ, 0 < r →
        (R t r p_r, P t r p_r) ∈ activePlanarSupport Qtilde uQ →
          partialSnd (fun q : ℝ × ℝ ↦ R t q.1 q.2) (r, p_r) = 0) ∧
      (∀ r ∈ Set.Icc 0 R_max, uQ r = α * r ^ 2 / 2 + uQ 0) ∧
      (∀ t r p_r : ℝ, 0 < r →
        (R t r p_r, P t r p_r) ∈ activePlanarSupport Qtilde uQ →
          R t r p_r = r / φ t ∧ P t r p_r = φ t * p_r - deriv φ t * r) ∧
      IsKurthScaleODE α φ := by
  have hcl : closure (Set.Ioo 0 R_max) = Set.Icc 0 R_max := closure_Ioo hR_max.ne
  rw [← hcl]
  exact kurth_rigidity_profile_on_closure isPreconnected_Ioo Set.Ioo_subset_Ioi_self
    hδ₀ hε₀ hQ_vp hQ_ansatz hUQ hUQ_c1 huQ_c2_zero huQ_deriv_zero hQtilde_nn hQtilde_meas
    hQ_open hQtilde_reg hS_sub hS_slice hS_origin hf_vp hf_ansatz hf_supp_vlasov hUf hUf_c1
    hRP_cd hZ_bij hH_cd hODE hR_dr_pos hR_lim hdet0 hNonStatic

end KurthRigidityTheorem

end Papers.arxiv_2107_01541

end
