module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2101_05532.SupercriticalConvergence
import Papers.arxiv_2101_05532.SupercriticalTraps
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.Dynamics.Flow.OfLipschitz

/-!
# Open Upper Hemisphere, Continuous Poincaré Flow, and Global $\{c \le e_T\}$ Convergence

Canonical global flow `ReactionRates.sphereSol` on `poincareSphere`, continuity of the time-$t$
flow map, global supercritical convergence from $\{c \le e_T\}$ to `equatorP1`, and a signed
Barbalat convergence criterion to `liftUpperHemisphere r.stationaryPt` on compact orbits
(`arXiv:2101.05532v1`, §6 Remark, lines 740--742).

## Main declarations

* `Papers.arxiv_2101_05532.upperHemisphere`, `isConnected_upperHemisphere`.
* `Papers.arxiv_2101_05532.ReactionRates.sphereSol`, `continuous_sphereSol_at`.
* `Papers.arxiv_2101_05532.ReactionRates.isPositivelyInvariant_le_eT`,
  `Papers.arxiv_2101_05532.ReactionRates.tendsto_equatorP1_of_le_eT`.
* `Papers.arxiv_2101_05532.ReactionRates.tendsto_stationaryPt_of_compact_orbit`.

## Source correspondence

* `openMM1.tex` §6, Remark (lines 740--742): flow infrastructure and $\{c \le e_T\}$ convergence.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function Matrix Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### 1. Open Upper Hemisphere and Continuous Poincaré Sphere Flow -/

/-- The open upper Poincaré hemisphere $H^+ = \{X \in S^2 \mid X_3 > 0\}$. -/
noncomputable def upperHemisphere : Set (EuclideanSpace ℝ (Fin 3)) :=
  poincareSphere ∩ {X | 0 < X 2}

theorem upperHemisphere_def :
    upperHemisphere = poincareSphere ∩ {X : EuclideanSpace ℝ (Fin 3) | 0 < X 2} := by rfl

@[simp, grind =]
theorem mem_upperHemisphere_iff {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ upperHemisphere ↔ X ∈ poincareSphere ∧ 0 < X 2 := by rfl

theorem liftUpperHemisphere_mem_upperHemisphere (x : ℝ × ℝ) :
    liftUpperHemisphere x ∈ upperHemisphere :=
  ⟨liftUpperHemisphere_mem_poincareSphere x, liftUpperHemisphere_two_pos x⟩

theorem isConnected_upperHemisphere : IsConnected upperHemisphere := by
  have himg : upperHemisphere = liftUpperHemisphere '' univ := by
    ext X; simp only [mem_upperHemisphere_iff, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨hS, h2⟩ ↦ ⟨centralProj X, liftUpperHemisphere_centralProj hS h2⟩,
      fun ⟨x, hx⟩ ↦ hx ▸ liftUpperHemisphere_mem_upperHemisphere x⟩
  rw [himg]
  exact isConnected_univ.image liftUpperHemisphere
    contDiff_liftUpperHemisphere.continuous.continuousOn

private lemma hasDerivAt_sq_min_zero (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (min x 0) ^ 2) (2 * min u 0) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · simpa [min_eq_left hlt.le] using (hasDerivAt_pow 2 u).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hlt) fun x hx ↦ by simp [min_eq_left hx.le])
  · rw [hasDerivAt_iff_tendsto_slope_zero]; simp only [min_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero, zero_add]
    refine squeeze_zero_norm (a := fun t : ℝ ↦ |t|) (fun t ↦ ?_)
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
    rcases le_or_gt t 0 with hle | _
    · by_cases ht : t = 0
      · simp [ht]
      · rw [min_eq_left hle, sq, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]
    · simp [min_eq_right (le_of_lt ‹_›)]
  · simpa [min_eq_right hgt.le] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun x hx ↦ by simp [min_eq_right hx.le])

namespace ReactionRates

private lemma sphereFlow_data (r : ReactionRates) :
    ∃ (K : ℝ≥0) (vCut : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      LipschitzWith K vCut ∧
      (∀ X, ‖X‖ ≤ 2 → vCut X = r.sphereField X) ∧
      (∀ X, ⟪X, vCut X⟫ = 0) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).exists_bound_of_continuousOn
      (((r.contDiff_sphereField.of_le (by simp)).continuous_fderiv one_ne_zero).norm).continuousOn
  let K0 : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hLip : LipschitzOnWith K0 r.sphereField (closedBall 0 2) :=
    (convex_closedBall 0 2).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun X _ ↦ (r.contDiff_sphereField.of_le (by simp)).differentiable one_ne_zero X)
      fun X hX ↦ ((le_abs_self _).trans (hC X hX)).trans (le_max_left _ _)
  let vCut := r.sphereField ∘ TauCeti.centeredRadialRetraction 0 2
  refine ⟨K0 * 2, vCut, hLip.comp_centeredRadialRetraction (by norm_num), fun X hX ↦
    congrArg r.sphereField (TauCeti.centeredRadialRetraction_of_mem_closedBall
      (by rwa [mem_closedBall_zero_iff])), fun X ↦ ?_⟩
  by_cases hX : X = 0
  · simp [vCut, hX]
  · have hs : 0 < min 1 (2 / ‖X‖) := lt_min one_pos (div_pos two_pos (norm_pos_iff.mpr hX))
    have h := r.inner_sphereField_self (min 1 (2 / ‖X‖) • X)
    rw [real_inner_smul_left] at h
    simpa only [vCut, Function.comp_apply, TauCeti.centeredRadialRetraction_zero,
      TauCeti.radialRetraction_def] using (mul_eq_zero.mp h).resolve_left hs.ne'

/-- Canonical global trajectory of `r.sphereField` starting at `X₀` at $t = 0$. -/
noncomputable def sphereSol (r : ReactionRates) (X₀ : EuclideanSpace ℝ (Fin 3)) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  (r.existsUnique_globalSolution_sphereField X₀).choose

theorem sphereSol_zero (r : ReactionRates) (X₀ : EuclideanSpace ℝ (Fin 3)) :
    r.sphereSol X₀ 0 = X₀ :=
  (r.existsUnique_globalSolution_sphereField X₀).choose_spec.1

theorem hasDerivAt_sphereSol (r : ReactionRates) (X₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (r.sphereSol X₀) (r.sphereField (r.sphereSol X₀ t)) t :=
  (r.existsUnique_globalSolution_sphereField X₀).choose_spec.2.1 t

theorem norm_sphereSol (r : ReactionRates) (X₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ‖r.sphereSol X₀ t‖ = ‖X₀‖ :=
  (r.existsUnique_globalSolution_sphereField X₀).choose_spec.2.2.1 t

theorem eq_sphereSol_of_hasDerivAt {r : ReactionRates} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t) {t₀ : ℝ} :
    ∀ t : ℝ, γ (t + t₀) = r.sphereSol (γ t₀) t := fun t ↦ by
  have hd : ∀ s, HasDerivAt (fun u ↦ γ (u + t₀)) (r.sphereField (γ (s + t₀))) s := fun s ↦
    ((hγ (s + t₀)).scomp s ((hasDerivAt_id s).add_const t₀)).congr_deriv (one_smul _ _)
  have heq := (r.existsUnique_globalSolution_sphereField (γ t₀)).choose_spec.2.2.2
    (fun u ↦ γ (u + t₀)) (by simp) hd
  exact congrFun heq t

theorem sphereSol_add (r : ReactionRates) (X₀ : EuclideanSpace ℝ (Fin 3)) (t₁ t₂ : ℝ) :
    r.sphereSol X₀ (t₁ + t₂) = r.sphereSol (r.sphereSol X₀ t₂) t₁ :=
  r.eq_sphereSol_of_hasDerivAt (r.hasDerivAt_sphereSol X₀) t₁

theorem sphereSol_neg_rev (r : ReactionRates) (X₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    r.sphereSol (-X₀) t = -r.sphereSol X₀ (-t) := by
  have hd : ∀ s, HasDerivAt (fun u ↦ -r.sphereSol X₀ (-u))
      (r.sphereField (-r.sphereSol X₀ (-s))) s := fun s ↦
    (r.sphereField_sol_neg_rev s).mpr (r.hasDerivAt_sphereSol X₀ (-s))
  have heq := (r.existsUnique_globalSolution_sphereField (-X₀)).choose_spec.2.2.2
    (fun u ↦ -r.sphereSol X₀ (-u)) (by simp [r.sphereSol_zero]) hd
  exact (congrFun heq t).symm

theorem sphereSol_mem_poincareSphere {r : ReactionRates} {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hS : X₀ ∈ poincareSphere) (t : ℝ) : r.sphereSol X₀ t ∈ poincareSphere := by
  rw [poincareSphere_def, mem_sphere_zero_iff_norm] at hS ⊢
  rw [r.norm_sphereSol X₀ t, hS]

theorem sphereSol_mem_upperHemisphere {r : ReactionRates} {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hX : X₀ ∈ upperHemisphere) (t : ℝ) : r.sphereSol X₀ t ∈ upperHemisphere := by
  refine ⟨r.sphereSol_mem_poincareSphere hX.1 t, ?_⟩
  have hsign := (r.sphereField_sol_equator_sign convex_univ.ordConnected
    (fun s _ ↦ (r.hasDerivAt_sphereSol X₀ s).hasDerivWithinAt) (mem_univ 0) (mem_univ t)).2.1
  rw [r.sphereSol_zero] at hsign
  exact hsign hX.2

theorem continuous_sphereSol_at (r : ReactionRates) (t : ℝ) :
    ContinuousOn (fun X₀ ↦ r.sphereSol X₀ t) poincareSphere := by
  obtain ⟨K, vCut, hv, hv_eq, _⟩ := r.sphereFlow_data
  have heq : EqOn (fun X₀ ↦ r.sphereSol X₀ t) (fun X₀ ↦ TauCeti.flowOfLipschitz vCut hv t X₀)
      poincareSphere := fun X₀ hS ↦ by
    rw [poincareSphere_def, mem_sphere_zero_iff_norm] at hS
    have hnorm : ∀ s, ‖r.sphereSol X₀ s‖ ≤ 2 := fun s ↦ by rw [r.norm_sphereSol, hS]; norm_num
    have hd : ∀ s, HasDerivAt (r.sphereSol X₀) (vCut (r.sphereSol X₀ s)) s := fun s ↦ by
      rw [hv_eq _ (hnorm s)]; exact r.hasDerivAt_sphereSol X₀ s
    have hfl := TauCeti.eq_flowOfLipschitz hv hd t
    rwa [r.sphereSol_zero] at hfl
  exact ((TauCeti.lipschitzWith_flowOfLipschitz hv t).continuous.continuousOn).congr heq

/-! ### 2. Global $\{c \le e_T\}$ Convergence and Compact-Orbit Barbalat Engine -/

private lemma le_eT_of_isLocalForwardODESol {r : ReactionRates} (hr : r.IsNonneg)
    {x₀ : ℝ × ℝ} (hx₀ : x₀.2 ≤ r.eT) {T : ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsLocalForwardODESol r.field univ x₀ T x) :
    ∀ t ∈ Icc 0 T, (x t).2 ≤ r.eT := fun t ht ↦ by
  rw [isNonneg_iff] at hr
  rcases hr with ⟨_, _, hk1, hk2, hkm1⟩
  have hloc := hx.restrict_Icc ht.1 ht.2
  have hcont : ContinuousOn x (Icc 0 t) := hloc.continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let E : ℝ → ℝ := fun u ↦ (min (r.eT - (x u).2) 0) ^ 2
  let K : ℝ := 2 * r.k1 * |M| + 1
  have hE_d : ∀ u ∈ Ioo 0 t,
      HasDerivAt E (2 * min (r.eT - (x u).2) 0 * (-r.cDot (x u).1 (x u).2)) u := fun u hu ↦ by
    have hcd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
      (hloc.hasDerivWithinAt (Ioo_subset_Icc_self hu))).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
    rw [field_apply] at hcd
    exact ((hasDerivAt_sq_min_zero _).comp u ((hasDerivAt_const u r.eT).sub hcd)).congr_deriv
      (by simp only [ContinuousLinearMap.coe_snd', zero_sub, mul_neg]; rfl)
  have hE_zero : EqOn E (fun _ ↦ 0) (Icc 0 t) :=
    TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := K)
      (((continuous_id.min continuous_const).pow 2).comp_continuousOn
        (continuousOn_const.sub hcont.snd))
      (fun u hu ↦ (hE_d u hu).differentiableAt)
      (by simp [E, hloc.apply_zero, min_eq_right (sub_nonneg.mpr hx₀)])
      (fun _ _ ↦ sq_nonneg _) fun u hu ↦ by
        rw [(hE_d u hu).deriv]
        dsimp [E]
        set d : ℝ := r.eT - (x u).2
        by_cases hle : d ≤ 0
        · have hd_nn : 0 ≤ -d := neg_nonneg.mpr hle
          rw [min_eq_left hle, cDot_apply]
          have hs_bd : |(x u).1| ≤ |M| := by
            have := hM u (Ioo_subset_Icc_self hu)
            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at this
            exact (le_max_left _ _).trans (this.trans (le_abs_self M))
          have h1 : r.k1 * d * (x u).1 ≤ r.k1 * |M| * (-d) := by
            nlinarith [mul_le_mul_of_nonneg_left hs_bd (mul_nonneg hk1 hd_nn),
              mul_le_mul_of_nonneg_left (neg_le_abs (x u).1) (mul_nonneg hk1 hd_nn)]
          have h2 : 0 ≤ (r.km1 + r.k2) * (x u).2 :=
            mul_nonneg (add_nonneg hkm1 hk2) (by dsimp [d] at hle; linarith)
          have h3 : 2 * (-d) * (r.k1 * d * (x u).1 - (r.km1 + r.k2) * (x u).2) ≤
              2 * r.k1 * |M| * d ^ 2 := by
            have hn := mul_le_mul_of_nonneg_left (show r.k1 * d * (x u).1 -
              (r.km1 + r.k2) * (x u).2 ≤ r.k1 * |M| * (-d) by linarith)
              (by linarith : 0 ≤ 2 * (-d))
            nlinarith [hn]
          dsimp [K]; nlinarith [sq_nonneg d]
        · have hm : min d 0 = 0 := min_eq_right (le_of_not_ge hle)
          simp [hm]
  have h0 : min (r.eT - (x t).2) 0 = 0 := sq_eq_zero_iff.mp (hE_zero ⟨ht.1, le_rfl⟩)
  linarith [min_le_left (r.eT - (x t).2) 0]

theorem isPositivelyInvariant_le_eT {r : ReactionRates} (hr : r.IsNonneg) :
    ODE.IsPositivelyInvariant r.field {x : ℝ × ℝ | x.2 ≤ r.eT} :=
  fun x hx hx₀ t ht ↦ le_eT_of_isLocalForwardODESol hr (by rwa [hx.apply_zero])
    (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- In the supercritical regime $k_2 e_T < k_0$ under nonnegative generic parameters, every
initial condition $(s_0, c_0) \in \mathbb{R}^2$ with $c_0 \le e_T$ yields a unique global forward
solution on $\mathbb{R}^2$ satisfying $s(t) \to +\infty$, $c(t) \to e_T$, and convergence to
$P_1$ on `poincareSphere`. -/
theorem tendsto_equatorP1_of_le_eT {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric)
    (hcap : r.k2 * r.eT < r.k0) {x₀ : ℝ × ℝ} (hc₀ : x₀.2 ≤ r.eT) :
    ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol r.field univ x₀ x ∧
      (∀ t ≥ 0, (x t).2 ≤ r.eT) ∧
      Tendsto (fun t ↦ (x t).1) atTop atTop ∧ Tendsto (fun t ↦ (x t).2) atTop (𝓝 r.eT) ∧
      Tendsto (fun t ↦ liftUpperHemisphere (x t)) atTop (𝓝 equatorP1) := by
  obtain ⟨_, heT_nn, hk1_nn, hk2_nn, hkm1_nn⟩ := isNonneg_iff.mp hr
  obtain ⟨hk1, hk2, hk0, hsum, _, _, _, _, _, _, _⟩ := supercritical_saddle_data hr hgen hcap
  let L : ℝ := min 0 (min x₀.2 (x₀.1 + x₀.2))
  have hL0 : L ≤ 0 := min_le_left _ _
  have hLc : L ≤ x₀.2 := (min_le_right _ _).trans (min_le_left _ _)
  have hLsum : L ≤ x₀.1 + x₀.2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsum_step : ∀ {T : ℝ} {y : ℝ → ℝ × ℝ}, 0 ≤ T →
      ODE.IsLocalForwardODESol r.field univ x₀ T y → ∀ u ∈ Icc 0 T,
      x₀.1 + x₀.2 + (r.k0 - r.k2 * r.eT) * u ≤ (y u).1 + (y u).2 ∧ L ≤ (y u).2 := by
    intro T y hT hy u hu
    have hle_eT : ∀ v ∈ Icc 0 T, (y v).2 ≤ r.eT := le_eT_of_isLocalForwardODESol hr hc₀ hy
    have hlin : (y 0).1 + (y 0).2 + (r.k0 - r.k2 * r.eT) * (u - 0) ≤ (y u).1 + (y u).2 :=
      linear_lower_on_Icc (f := fun s ↦ (y s).1 + (y s).2) (η := r.k0 - r.k2 * r.eT) hu.1
        (fun v hv ↦ by
          have hd := (hy.hasDerivWithinAt ⟨hv.1, hv.2.trans hu.2⟩).mono
            (Icc_subset_Icc_right hu.2)
          rw [field_apply] at hd
          exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt v hd).add
            ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt v hd)).congr_deriv
            (r.sDot_add_cDot _ _)) fun v hv ↦ by
        have hkm := mul_le_mul_of_nonneg_left (hle_eT v ⟨hv.1, hv.2.trans hu.2⟩) hk2.le
        linarith
    rw [hy.apply_zero, sub_zero] at hlin
    have hLc_u : L ≤ (y u).2 := ge_on_Icc_of_deriv_nonneg_below (T₀ := 0) (t := u) (L := L)
      (f := fun s ↦ (y s).2)
      (fun v hv ↦ by
        have hd := (hy.hasDerivWithinAt ⟨hv.1, hv.2.trans hu.2⟩).mono
          (Icc_subset_Icc_right hu.2)
        rw [field_apply] at hd
        exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt v hd)
      (by rw [hy.apply_zero]; exact hLc)
      (fun v hv hvL ↦ by
        have hs_nn : 0 ≤ (y v).1 := by
          have hv_lin := linear_lower_on_Icc (f := fun s ↦ (y s).1 + (y s).2)
            (η := r.k0 - r.k2 * r.eT) hv.1.le (fun w hw ↦ by
              have hd := (hy.hasDerivWithinAt ⟨hw.1, (hw.2.trans hv.2.le).trans hu.2⟩).mono
                (Icc_subset_Icc_right (hv.2.le.trans hu.2))
              rw [field_apply] at hd
              exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt w hd).add
                ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt w
                  hd)).congr_deriv (r.sDot_add_cDot _ _)) fun w hw ↦ by
            have hkm := mul_le_mul_of_nonneg_left
              (hle_eT w ⟨hw.1, (hw.2.trans hv.2.le).trans hu.2⟩) hk2.le
            linarith
          rw [hy.apply_zero, sub_zero] at hv_lin
          have hcapv : 0 ≤ (r.k0 - r.k2 * r.eT) * v :=
            mul_nonneg (sub_pos.mpr hcap).le hv.1.le
          have hcv : (y v).2 ≤ L := hvL
          linarith
        have hc_np : (y v).2 ≤ 0 := hvL.trans hL0
        have hce_v : (y v).2 ≤ r.eT := hc_np.trans heT_nn
        rw [ContinuousLinearMap.coe_snd', cDot_apply]
        nlinarith [mul_nonneg (mul_nonneg hk1.le (sub_nonneg.mpr hce_v)) hs_nn,
          mul_nonneg (add_nonneg hkm1_nn hk2.le) (neg_nonneg.mpr hc_np)])
      hu.1
    exact ⟨hlin, hLc_u⟩
  have hex_glob : ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol r.field univ x₀ x := by
    rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ r.locallyLipschitzOn_field
      (mem_univ x₀) with ⟨x, hx, _⟩ | ⟨Tmax, _, x, _, hxIco, _, hexit⟩
    · exact ⟨x, hx⟩
    · exfalso
      let B₀ : ℝ := r.k0 + r.km1 * max (|r.eT|) (|L|)
      let K₁ : ℝ := r.k1 * (r.eT - L)
      have hK₁ : 0 ≤ K₁ := mul_nonneg hk1.le (by linarith [hLc, hc₀])
      have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
      let Smax : ℝ := Real.sqrt (x₀.1 ^ 2 + 1) * Real.exp ((K₁ + B₀) * Tmax) + 1
      let Kset : Set (ℝ × ℝ) := Icc (-Smax) Smax ×ˢ Icc L r.eT
      have hstay : ∀ t ∈ Ico 0 Tmax, x t ∈ Kset := fun t ht ↦ by
        have hloc := hxIco.restrict_Icc ht.1 ht.2
        have hce : ∀ u ∈ Icc 0 t, (x u).2 ≤ r.eT := le_eT_of_isLocalForwardODESol hr hc₀ hloc
        have hstep := hsum_step ht.1 hloc
        let E : ℝ → ℝ := fun τ ↦ Real.sqrt ((x τ).1 ^ 2 + 1)
        have hE_c : ContinuousOn E (Icc 0 t) := Real.continuous_sqrt.comp_continuousOn
          (((ContinuousOn.fst hloc.continuousOn).pow 2).add continuousOn_const)
        have hE_d : ∀ τ ∈ Ico 0 t, HasDerivWithinAt E
            ((x τ).1 / Real.sqrt ((x τ).1 ^ 2 + 1) * r.sDot (x τ).1 (x τ).2) (Ici τ) τ :=
          fun τ hτ ↦ by
            have hmem : Icc 0 t ∈ 𝓝[Ici τ] τ :=
              mem_nhdsGE_iff_exists_Icc_subset.mpr ⟨t, hτ.2, Icc_subset_Icc_left hτ.1⟩
            have hd := (hloc.hasDerivWithinAt (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin hmem
            rw [field_apply] at hd
            have hs1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ hd
            have hp : 0 < Real.sqrt ((x τ).1 ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
            refine ((Real.hasDerivAt_sqrt
              (by positivity : (x τ).1 ^ 2 + 1 ≠ 0)).comp_hasDerivWithinAt
              τ ((hs1.pow 2).add_const 1)).congr_deriv ?_
            dsimp only [Function.comp_apply, ContinuousLinearMap.coe_fst']
            field_simp [hp.ne']; ring
        have hE_le := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := -(K₁ + B₀))
          hE_c hE_d (fun τ hτ ↦ by
            have hτ' : τ ∈ Icc 0 t := Ico_subset_Icc_self hτ
            have hcτ_le : (x τ).2 ≤ r.eT := hce τ hτ'
            have hcτ_ge : L ≤ (x τ).2 := (hstep τ hτ').2
            have hp : 0 < E τ := Real.sqrt_pos.mpr (by positivity)
            have h1_le : 1 ≤ E τ := by
              rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
              exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x τ).1])
            have hs_le : |(x τ).1| ≤ E τ := by
              rw [← Real.sqrt_sq_eq_abs (x τ).1]
              exact Real.sqrt_le_sqrt (by linarith)
            have h_abs_c : |(x τ).2| ≤ max |r.eT| |L| :=
              abs_le.mpr ⟨by linarith [neg_le_abs L, le_max_right |r.eT| |L|],
                by linarith [le_abs_self r.eT, le_max_left |r.eT| |L|]⟩
            have hsd_le : |r.sDot (x τ).1 (x τ).2| ≤ K₁ * |(x τ).1| + B₀ := by
              rw [sDot_apply]
              have habs1 : |r.k0 - r.k1 * (r.eT - (x τ).2) * (x τ).1| ≤
                  r.k0 + r.k1 * (r.eT - (x τ).2) * |(x τ).1| := by
                refine (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg hk0.le]) ?_)
                rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg hk1.le,
                  abs_of_nonneg (sub_nonneg.mpr hcτ_le), mul_assoc]
              have habs2 : |r.km1 * (x τ).2| ≤ r.km1 * |(x τ).2| := by
                rw [abs_mul, abs_of_nonneg hkm1_nn]
              have h1 : r.k1 * (r.eT - (x τ).2) * |(x τ).1| ≤ K₁ * |(x τ).1| := by
                dsimp [K₁]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (sub_le_sub_left hcτ_ge r.eT) hk1.le) (abs_nonneg _)
              have h2 : r.km1 * |(x τ).2| ≤ r.km1 * max |r.eT| |L| :=
                mul_le_mul_of_nonneg_left h_abs_c hkm1_nn
              have ht1 := (abs_add_le (r.k0 - r.k1 * (r.eT - (x τ).2) * (x τ).1)
                (r.km1 * (x τ).2)).trans (add_le_add habs1 habs2)
              dsimp [B₀]; linarith
            have hdiv : |(x τ).1 / E τ| ≤ 1 := by
              rw [abs_div, abs_of_pos hp, div_le_one hp]; exact hs_le
            have hbd : |(x τ).1 / E τ * r.sDot (x τ).1 (x τ).2| ≤ (K₁ + B₀) * E τ :=
              (abs_mul ((x τ).1 / E τ) (r.sDot (x τ).1 (x τ).2)).trans_le <|
                (mul_le_mul hdiv hsd_le (abs_nonneg _) zero_le_one).trans (by
                  rw [one_mul]
                  nlinarith [mul_le_mul_of_nonneg_left hs_le hK₁,
                    mul_le_mul_of_nonneg_left h1_le hB₀])
            have hle := (le_abs_self _).trans hbd
            simpa [neg_mul] using hle) ⟨ht.1, le_rfl⟩
        rw [sub_zero, neg_mul, neg_neg,
          show E 0 = Real.sqrt (x₀.1 ^ 2 + 1) by simp [E, hloc.apply_zero]] at hE_le
        have hE_Smax : E t ≤ Smax := by
          have hexp : Real.exp ((K₁ + B₀) * t) ≤ Real.exp ((K₁ + B₀) * Tmax) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le (by positivity))
          have hm := mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg (x₀.1 ^ 2 + 1))
          dsimp [Smax]; linarith
        have hs_abs : |(x t).1| ≤ Smax := by
          have : |(x t).1| ≤ E t := by
            rw [← Real.sqrt_sq_eq_abs (x t).1]; exact Real.sqrt_le_sqrt (by linarith)
          exact this.trans hE_Smax
        exact ⟨⟨(abs_le.mp hs_abs).1, (abs_le.mp hs_abs).2⟩, ⟨(hstep t ⟨ht.1, le_rfl⟩).2,
          hce t ⟨ht.1, le_rfl⟩⟩⟩
      obtain ⟨t, ht, hnot⟩ := hexit Kset (isCompact_Icc.prod isCompact_Icc) (subset_univ _)
      exact hnot t ⟨le_rfl, ht.2⟩ (hstay t ht)
  obtain ⟨x, hx⟩ := hex_glob
  have hce_all : ∀ t ≥ 0, (x t).2 ≤ r.eT := fun t ht ↦
    le_eT_of_isLocalForwardODESol hr hc₀ (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩
  have hsum_all : ∀ t ≥ 0, x₀.1 + x₀.2 + (r.k0 - r.k2 * r.eT) * t ≤ (x t).1 + (x t).2 ∧
      L ≤ (x t).2 := fun t ht ↦ hsum_step ht (hx.restrict_Icc ht) t ⟨ht, le_rfl⟩
  have hs_top : Tendsto (fun t ↦ (x t).1) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun t ht ↦
      show x₀.1 + x₀.2 + (r.k0 - r.k2 * r.eT) * t - r.eT ≤ (x t).1 by
        linarith [(hsum_all t ht).1, hce_all t ht]) <|
      ((tendsto_const_nhds.add_atTop
        (Tendsto.const_mul_atTop (sub_pos.mpr hcap) tendsto_id)).atTop_add tendsto_const_nhds)
  obtain ⟨T₁, hT₁⟩ :=
    eventually_atTop.mp ((eventually_ge_atTop 0).and (hs_top.eventually_ge_atTop 1))
  have hT₁0 : 0 ≤ T₁ := (hT₁ T₁ le_rfl).1
  have hshift_sol : ∀ T ≥ 0, ODE.IsGlobalForwardODESol r.field univ (x T) (fun u ↦ x (u + T)) :=
    fun T hT ↦ by simpa [zero_add] using hx.shift hT
  have hsub_P1 : ∀ {T : ℝ}, 0 ≤ T → x T ∈ firstQuadrant →
      Tendsto (fun t ↦ (x t).2) atTop (𝓝 r.eT) ∧
        Tendsto (fun t ↦ liftUpperHemisphere (x t)) atTop (𝓝 equatorP1) := fun {T} hT hxT ↦ by
    obtain ⟨_, hc_sh, hP1_sh⟩ :=
      r.tendsto_equatorP1_of_supercritical_firstQuadrant hr hgen hcap hxT (hshift_sol T hT)
    have hsub : Tendsto (fun t : ℝ ↦ t - T) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    exact ⟨(hc_sh.comp hsub).congr (fun t ↦ by simp),
      (hP1_sh.comp hsub).congr (fun t ↦ by simp)⟩
  have hconv : Tendsto (fun t ↦ (x t).2) atTop (𝓝 r.eT) ∧
      Tendsto (fun t ↦ liftUpperHemisphere (x t)) atTop (𝓝 equatorP1) := by
    by_cases hexQ : ∃ T ≥ T₁, 0 ≤ (x T).2
    · obtain ⟨T, hT, hcT⟩ := hexQ
      exact hsub_P1 (hT₁0.trans hT) (mem_firstQuadrant_iff.mpr ⟨by linarith [(hT₁ T hT).2], hcT⟩)
    · push Not at hexQ
      rcases eq_or_lt_of_le heT_nn with heT0 | heT
      · have hc_neg : ∀ t ≥ T₁, (x t).2 < 0 := hexQ
        have hc_exp : ∀ t ≥ T₁, -(x t).2 ≤ -(x T₁).2 * Real.exp (-(r.k2 * (t - T₁))) :=
          fun t ht ↦ ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := r.k2)
            (V := fun u ↦ -(x u).2) (V' := fun u ↦ -r.cDot (x u).1 (x u).2)
            ((ContinuousOn.snd (hx.continuousOn.mono
              (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT₁0)))).neg)
            (fun u hu ↦ by
              have hmem : Ici 0 ∈ 𝓝[Ici u] u :=
                mem_nhdsGE_iff_exists_Icc_subset.mpr ⟨u + 1, lt_add_one u,
                  fun _ h ↦ hT₁0.trans (hu.1.trans h.1)⟩
              have hd := (hx.hasDerivWithinAt (hT₁0.trans hu.1)).mono_of_mem_nhdsWithin hmem
              rw [field_apply] at hd
              exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt u
                hd).neg.congr_deriv (by simp only [ContinuousLinearMap.coe_snd']))
            (fun u hu ↦ by
              have huT₁ : T₁ ≤ u := hu.1
              have hsu : 0 ≤ (x u).1 := by linarith [(hT₁ u huT₁).2]
              have hcu : (x u).2 ≤ 0 := (hc_neg u huT₁).le
              change -r.cDot (x u).1 (x u).2 ≤ -r.k2 * -(x u).2
              rw [cDot_apply, ← heT0]
              nlinarith [mul_nonneg (mul_nonneg hk1.le (neg_nonneg.mpr hcu)) hsu,
                mul_nonneg hkm1_nn (neg_nonneg.mpr hcu)])
            ⟨ht, le_rfl⟩
        have hc_lim : Tendsto (fun t ↦ (x t).2) atTop (𝓝 r.eT) := by
          rw [← heT0]
          have hneg_lim : Tendsto (fun t ↦ -(x t).2) atTop (𝓝 0) :=
            squeeze_zero'
              (eventually_ge_atTop T₁ |>.mono fun t ht ↦ neg_nonneg.mpr (hc_neg t ht).le)
              (eventually_ge_atTop T₁ |>.mono hc_exp)
              (by simpa [sub_eq_add_neg, neg_mul] using
                (tendsto_const_nhds (x := -(x T₁).2)).mul (Real.tendsto_exp_atBot.comp <|
                  tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hk2
                    (tendsto_id.atTop_add (tendsto_const_nhds (x := -T₁))))))
          simpa using hneg_lim.neg
        have hcs : Tendsto (fun t ↦ (x t).2 / (x t).1) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using hc_lim.mul (tendsto_inv_atTop_zero.comp hs_top)
        exact ⟨hc_lim, tendsto_liftUpperHemisphere_equatorP1_of hs_top hcs⟩
      · exfalso
        have hcd : ∀ t ∈ Ici T₁, HasDerivWithinAt (fun u ↦ (x u).2) (r.cDot (x t).1 (x t).2)
            (Ici T₁) t := fun t ht ↦
          ((hasDerivWithinAt_coords_Ici hx (hT₁0.trans ht)).2).mono (Ici_subset_Ici.mpr hT₁0)
        obtain ⟨T₂, hT₂, hge0⟩ := eventually_ge_of_deriv_ge_pos (L := 0) (mul_pos hk1 heT) hcd
          fun t ht hle ↦ by
            have hs1 : 1 ≤ (x t).1 := (hT₁ t ht).2
            rw [cDot_apply]
            have hkm := mul_nonneg (add_nonneg hkm1_nn hk2.le) (neg_nonneg.mpr hle)
            have hce : r.eT ≤ r.eT - (x t).2 := by linarith
            nlinarith [mul_le_mul_of_nonneg_left hce hk1.le,
              mul_le_mul_of_nonneg_left hs1 (mul_pos hk1 heT).le]
        linarith [hexQ T₂ hT₂, hge0 T₂ le_rfl]
  exact ⟨x, hx, hce_all, hs_top, hconv.1, hconv.2⟩

lemma tendsto_stationaryPt_of_compact_scaled_orbit {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ σ, HasDerivAt γ (sgn • r.sphereField (γ σ)) σ)
    (hS : ∀ σ, γ σ ∈ poincareSphere) (h2 : ∀ σ, 0 < γ σ 2)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hyK : ∀ σ ≥ 0, centralProj (γ σ) ∈ K)
    {L₁ : ℝ} (hsum_lim : Tendsto (fun σ ↦ (centralProj (γ σ)).1 + (centralProj (γ σ)).2)
      atTop (𝓝 L₁)) :
    Tendsto γ atTop (𝓝 (liftUpperHemisphere r.stationaryPt)) := by
  obtain ⟨hk1, hk2, _, _, _, hc_gt, _, _, _, _, hc_id⟩ := supercritical_saddle_data hr hgen hcap
  let y : ℝ → ℝ × ℝ := fun σ ↦ centralProj (γ σ)
  have hγ_res : ∀ σ : ℝ, HasDerivAt (fun t ↦ γ (sgn * t)) (r.sphereField (γ (sgn * σ))) σ :=
    fun σ ↦ by
      have h1 := ((hγ (sgn * σ)).scomp σ ((hasDerivAt_id σ).const_mul sgn))
      rcases hsgn with rfl | rfl
      · simpa [Function.comp_def] using h1
      · simpa [Function.comp_def, neg_smul, neg_neg] using h1
  have hy_d : ∀ σ, HasDerivAt y ((sgn * γ σ 2) • r.field (y σ)) σ := fun σ ↦ by
    have hcp := (r.hasDerivWithinAt_centralProj_of_sphereField (γ := fun t ↦ γ (sgn * t))
      (fun s _ ↦ hS _) (fun s _ ↦ (h2 _).ne') (fun s _ ↦ (hγ_res s).hasDerivWithinAt)
      (mem_univ (sgn * σ))).hasDerivAt univ_mem
    have hcomp := hcp.scomp σ ((hasDerivAt_id σ).const_mul sgn)
    refine (hcomp.congr_of_eventuallyEq (.of_forall fun t ↦ by
      rcases hsgn with rfl | rfl <;> simp [y])).congr_deriv ?_
    rcases hsgn with rfl | rfl
    · simp only [one_mul, one_smul]; simp [y]
    · rw [show (-1 : ℝ) * (-1 * σ) = σ by ring, smul_smul]; simp [y]
  have hy_cont : ContinuousOn y (Ici 0) :=
    (continuous_iff_continuousAt.mpr fun σ ↦ (hy_d σ).continuousAt).continuousOn
  have hγ_lift : ∀ σ, γ σ = liftUpperHemisphere (y σ) := fun σ ↦
    (liftUpperHemisphere_centralProj (hS σ) (h2 σ)).symm
  have h2_eq : ∀ σ, γ σ 2 = 1 / Real.sqrt (1 + (y σ).1 ^ 2 + (y σ).2 ^ 2) := fun σ ↦ by
    simpa only [liftUpperHemisphere_two] using
      congrArg (fun X : EuclideanSpace ℝ (Fin 3) ↦ X 2) (hγ_lift σ)
  let cfn : ℝ × ℝ → ℝ := fun p ↦ 1 / Real.sqrt (1 + p.1 ^ 2 + p.2 ^ 2)
  have hcfn_cont : Continuous cfn := continuous_const.div (Real.continuous_sqrt.comp <|
    (continuous_const.add (continuous_fst.pow 2)).add (continuous_snd.pow 2))
    fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  obtain ⟨p₀, _, hp_min⟩ := hK.exists_isMinOn ⟨y 0, hyK 0 le_rfl⟩ hcfn_cont.continuousOn
  let c_min : ℝ := cfn p₀
  have hc_min : 0 < c_min := div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
  have hc_lb : ∀ σ ≥ 0, c_min ≤ γ σ 2 := fun σ hσ ↦ by
    rw [h2_eq σ]; exact hp_min (hyK σ hσ)
  obtain ⟨Mf, hMf⟩ := (hK.image r.contDiff_field.continuous).isBounded.exists_norm_le
  have hy_uc : UniformContinuousOn y (Ici 0) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨max Mf 0, le_max_right _ _⟩) fun s hs t ht ↦ by
      rw [dist_eq_norm, Real.dist_eq, ← Real.norm_eq_abs]
      refine (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ ↦ (hy_d u).hasDerivWithinAt) (fun u hu ↦ ?_) ht hs
      have h1 : ‖sgn * γ u 2‖ ≤ 1 := by
        have hsq := mem_poincareSphere_iff.mp (hS u)
        have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> simp
        rw [Real.norm_eq_abs, abs_mul, hs1, one_mul, abs_of_pos (h2 u)]
        nlinarith [sq_nonneg (γ u 0), sq_nonneg (γ u 1),
          show γ u 2 ^ 2 ≤ 1 by nlinarith [sq_nonneg (γ u 0), sq_nonneg (γ u 1)]]
      calc ‖(sgn * γ u 2) • r.field (y u)‖ = ‖sgn * γ u 2‖ * ‖r.field (y u)‖ := norm_smul _ _
        _ ≤ 1 * Mf := mul_le_mul h1 (hMf _ ⟨y u, hyK u hu, rfl⟩) (norm_nonneg _) zero_le_one
        _ ≤ max Mf 0 := by rw [one_mul]; exact le_max_left _ _).uniformContinuousOn
  let g₁ : ℝ → ℝ := fun σ ↦ (y σ).1 + (y σ).2
  let dg₁ : ℝ × ℝ → ℝ := fun p ↦ sgn * cfn p * (r.k0 - r.k2 * p.2)
  have hdg₁_uc : UniformContinuousOn (fun σ ↦ dg₁ (y σ)) (Ici 0) :=
    (hK.uniformContinuousOn_of_continuous ((continuous_const.mul hcfn_cont).mul
      (continuous_const.sub (continuous_const.mul continuous_snd))).continuousOn).comp
      hy_uc hyK
  have hg₁_d : ∀ σ ≥ 0, HasDerivWithinAt g₁ (dg₁ (y σ)) (Ici σ) σ := fun σ _ ↦ by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hy_d σ)
    have h2' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hy_d σ)
    refine ((h1.add h2').congr_deriv ?_).hasDerivWithinAt
    simp only [dg₁, field_apply, h2_eq σ, cfn]
    change sgn * (1 / Real.sqrt (1 + (y σ).1 ^ 2 + (y σ).2 ^ 2)) * r.sDot (y σ).1 (y σ).2 +
      sgn * (1 / Real.sqrt (1 + (y σ).1 ^ 2 + (y σ).2 ^ 2)) * r.cDot (y σ).1 (y σ).2 = _
    rw [← mul_add, r.sDot_add_cDot]
  have hdg₁_zero := ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
    (hy_cont.fst.add hy_cont.snd) hsum_lim hg₁_d hdg₁_uc
  have hc_lim : Tendsto (fun σ ↦ (y σ).2) atTop (𝓝 r.stationaryPt.2) := by
    have hdiff : Tendsto (fun σ ↦ r.k0 - r.k2 * (y σ).2) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (eventually_ge_atTop 0 |>.mono fun σ hσ ↦ ?_)
        (((hdg₁_zero.norm).div_const c_min).trans_eq (by simp))
      have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc_lb σ hσ)
        (abs_nonneg (r.k0 - r.k2 * (y σ).2))) hc_min.le
      rw [mul_div_cancel_left₀ _ hc_min.ne'] at hdiv
      have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> simp
      have hcf : cfn (y σ) = γ σ 2 := (h2_eq σ).symm
      simpa only [dg₁, hcf, Real.norm_eq_abs, abs_mul, hs1, one_mul,
        abs_of_pos (h2 σ)] using hdiv
    have h2_eq' : (fun σ ↦ (y σ).2) = fun σ ↦ r.k0 / r.k2 - (r.k0 - r.k2 * (y σ).2) / r.k2 := by
      ext σ; field_simp [hk2.ne']; ring
    rw [h2_eq', stationaryPt_snd]
    simpa using (tendsto_const_nhds.sub (hdiff.div_const r.k2))
  let dg₂ : ℝ × ℝ → ℝ := fun p ↦ sgn * cfn p * r.cDot p.1 p.2
  have hcDot_cont : Continuous (fun p : ℝ × ℝ ↦ r.cDot p.1 p.2) := by
    simpa only [Function.comp_def, field_apply] using
      continuous_snd.comp r.contDiff_field.continuous
  have hdg₂_uc : UniformContinuousOn (fun σ ↦ dg₂ (y σ)) (Ici 0) :=
    (hK.uniformContinuousOn_of_continuous
      ((continuous_const.mul hcfn_cont).mul hcDot_cont).continuousOn).comp hy_uc hyK
  have hg₂_d : ∀ σ ≥ 0, HasDerivWithinAt (fun u ↦ (y u).2) (dg₂ (y σ)) (Ici σ) σ := fun σ _ ↦
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hy_d σ)).congr_deriv
      (by simp [dg₂, cfn, h2_eq σ, mul_assoc])).hasDerivWithinAt
  have hdg₂_zero := ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
    hy_cont.snd hc_lim hg₂_d hdg₂_uc
  have hcDot_zero : Tendsto (fun σ ↦ r.cDot (y σ).1 (y σ).2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_ge_atTop 0 |>.mono fun σ hσ ↦ ?_)
      (((hdg₂_zero.norm).div_const c_min).trans_eq (by simp))
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hc_lb σ hσ)
      (abs_nonneg (r.cDot (y σ).1 (y σ).2))) hc_min.le
    rw [mul_div_cancel_left₀ _ hc_min.ne'] at hdiv
    have hs1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> simp
    have hcf : cfn (y σ) = γ σ 2 := (h2_eq σ).symm
    simpa only [dg₂, hcf, Real.norm_eq_abs, abs_mul, hs1, one_mul,
      abs_of_pos (h2 σ)] using hdiv
  have hs_lim : Tendsto (fun σ ↦ (y σ).1) atTop (𝓝 r.stationaryPt.1) := by
    have hprod_zero : Tendsto (fun σ ↦ r.k1 * ((y σ).2 - r.eT) * ((y σ).1 - r.stationaryPt.1))
        atTop (𝓝 0) := by
      have hid : (fun σ ↦ r.k1 * ((y σ).2 - r.eT) * ((y σ).1 - r.stationaryPt.1)) =
          fun σ ↦ -(r.cDot (y σ).1 (y σ).2) -
            (r.k1 * r.stationaryPt.1 + r.km1 + r.k2) * ((y σ).2 - r.stationaryPt.2) := by
        ext σ; rw [hc_id]; ring
      rw [hid]
      exact (hcDot_zero.neg.sub
        (((hc_lim.sub_const r.stationaryPt.2).const_mul
          (r.k1 * r.stationaryPt.1 + r.km1 + r.k2)).trans_eq
            (by rw [sub_self, mul_zero]))).trans_eq (by simp)
    have hdiff_lim : Tendsto (fun σ ↦ (y σ).1 - r.stationaryPt.1) atTop (𝓝 0) := by
      let δ₀ : ℝ := r.k1 * (r.stationaryPt.2 - r.eT) / 2
      have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; nlinarith [sub_pos.mpr hc_gt]
      refine squeeze_zero_norm' ?_ (((hprod_zero.norm).div_const δ₀).trans_eq (by simp))
      filter_upwards [hc_lim.eventually (Ioi_mem_nhds
        (show (r.eT + r.stationaryPt.2) / 2 < r.stationaryPt.2 by linarith))] with σ hσ
      have hsub_gt : (r.stationaryPt.2 - r.eT) / 2 < (y σ).2 - r.eT := by linarith
      have hge : δ₀ ≤ |r.k1 * ((y σ).2 - r.eT)| := by
        rw [abs_of_pos (mul_pos hk1 (by linarith))]
        dsimp [δ₀]; nlinarith [mul_le_mul_of_nonneg_left hsub_gt.le hk1.le]
      have hm := mul_le_mul_of_nonneg_right hge (abs_nonneg ((y σ).1 - r.stationaryPt.1))
      have hdiv := div_le_div_of_nonneg_right hm hδ₀.le
      rw [mul_div_cancel_left₀ _ hδ₀.ne', ← abs_mul] at hdiv
      simpa only [Real.norm_eq_abs] using hdiv
    simpa using hdiff_lim.add_const r.stationaryPt.1
  have hy_lim : Tendsto y atTop (𝓝 r.stationaryPt) := hs_lim.prodMk_nhds hc_lim
  exact ((contDiff_liftUpperHemisphere.continuous.tendsto _).comp hy_lim).congr
    (fun σ ↦ (hγ_lift σ).symm)

lemma tendsto_stationaryPt_of_compact_orbit {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ σ, HasDerivAt γ (r.sphereField (γ σ)) σ) (hS : ∀ σ, γ σ ∈ poincareSphere)
    (h2 : ∀ σ, 0 < γ σ 2) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hyK : ∀ σ ≥ 0, centralProj (γ σ) ∈ K)
    {L₁ : ℝ} (hsum_lim : Tendsto (fun σ ↦ (centralProj (γ σ)).1 + (centralProj (γ σ)).2)
      atTop (𝓝 L₁)) :
    Tendsto γ atTop (𝓝 (liftUpperHemisphere r.stationaryPt)) :=
  r.tendsto_stationaryPt_of_compact_scaled_orbit hr hgen hcap (sgn := 1) (Or.inl rfl)
    (fun σ ↦ by simpa using hγ σ) hS h2 hK hyK hsum_lim

end ReactionRates

end Papers.arxiv_2101_05532
