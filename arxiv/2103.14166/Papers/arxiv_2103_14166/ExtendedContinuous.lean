module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taeyoung Lee, Molei Tao, Melvin Leok,
   "Variational Symplectic Accelerated Optimization on Lie Groups", arXiv:2103.14166,
   https://arxiv.org/abs/2103.14166. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14166.ExtendedMechanics
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuous-Time Extended Lagrangian and Euler–Poincaré Equations

Formalization of Section II.A of Taeyoung Lee, Molei Tao, and Melvin Leok, *Variational Symplectic
Accelerated Optimization on Lie Groups* (`arXiv:2103.14166v1`,
`CDC21.1.tex`, lines 136–167): time-reparameterization calculus of
extended paths, the continuous-time Euler–Lagrange and momentum-form Euler–Poincaré equations,
integration by parts for left-trivialized variations, and the fundamental lemma of the calculus of
variations on Lie algebras.

## Main declarations

* `Papers.«arxiv-2103.14166».leftTrivializedVelocity_associatedCurve`,
  `extendedPathAction_eq_param_integral`: velocity scaling and parameter-space integral
  representation of `extendedPathAction`.
* `Papers.«arxiv-2103.14166».SatisfiesContinuousEL`, `SatisfiesContinuousEulerPoincare`,
  `satisfiesContinuousEL_iff_eulerPoincare`: continuous-time Euler–Lagrange (`\label{eqn:EL}`) and
  momentum Euler–Poincaré (`\label{eqn:HE}`) equations and their equivalence.
* `Papers.«arxiv-2103.14166».eulerPoincare_variation_ibp`,
  `satisfiesContinuousEL_of_variation_zero`: continuous variational stationarity principle.

## Source correspondence

In `CDC21.1.tex` (`arXiv:2103.14166v1`):
* `\label{eqn:ac}`, `\label{eqn:AI}` (lines 142–156): `leftTrivializedVelocity_associatedCurve`,
  `extendedPathAction_eq_param_integral`.
* `\label{eqn:EL}`, `\label{eqn:HE}` (lines 157–166): `SatisfiesContinuousEL`,
  `SatisfiesContinuousEulerPoincare`, `satisfiesContinuousEL_iff_eulerPoincare`,
  `eulerPoincare_variation_ibp`, `satisfiesContinuousEL_of_variation_zero`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_14166

open Bundle Function Filter Manifold MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Interval Manifold Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section ContinuousExtendedTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local instance instLieGroupOneCont : LieGroup I 1 G :=
  LieGroup.of_le (m := 1) (n := ∞) (by norm_num)

private theorem strictMonoOn_of_pos_deriv_on_Ioo {c_t : ℝ → ℝ} {a₀ a_f : ℝ}
    (hc_cont : ContinuousOn c_t (Icc a₀ a_f))
    (hc_deriv : ∀ s ∈ Ioo a₀ a_f, DifferentiableAt ℝ c_t s ∧ 0 < deriv c_t s) :
    StrictMonoOn c_t (Icc a₀ a_f) := by
  intro x hx y hy hxy
  have hdiff : DifferentiableOn ℝ c_t (interior (Icc a₀ a_f)) := by
    rw [interior_Icc]; exact fun s hs ↦ (hc_deriv s hs).1.differentiableWithinAt
  have hpos : ∀ s ∈ interior (Icc a₀ a_f), (0 : ℝ) < deriv c_t s := by
    rw [interior_Icc]; exact fun s hs ↦ (hc_deriv s hs).2
  linarith [(convex_Icc a₀ a_f).mul_sub_lt_image_sub_of_lt_deriv hc_cont hdiff hpos x hx y hy hxy]

private theorem hasDerivAt_invFunOn_of_deriv_pos {c_t : ℝ → ℝ} {a₀ a_f a : ℝ}
    (hc_cont : ContinuousOn c_t (Icc a₀ a_f))
    (hc_deriv : ∀ s ∈ Ioo a₀ a_f, DifferentiableAt ℝ c_t s ∧ 0 < deriv c_t s)
    (ha : a ∈ Ioo a₀ a_f) :
    HasDerivAt (invFunOn c_t (Icc a₀ a_f)) (deriv c_t a)⁻¹ (c_t a) := by
  have hmono := strictMonoOn_of_pos_deriv_on_Ioo hc_cont hc_deriv
  have ha_Icc : a ∈ Icc a₀ a_f := Ioo_subset_Icc_self ha
  have hinv_a : invFunOn c_t (Icc a₀ a_f) (c_t a) = a :=
    hmono.injOn.leftInvOn_invFunOn ha_Icc
  have hloc : ∀ δ > 0, a - δ ∈ Icc a₀ a_f → a + δ ∈ Icc a₀ a_f →
      ∀ y ∈ Ioo (c_t (a - δ)) (c_t (a + δ)),
        c_t (invFunOn c_t (Icc a₀ a_f) y) = y ∧ |invFunOn c_t (Icc a₀ a_f) y - a| ≤ δ := by
    intro δ _ hL hR y hy
    have hsub : Icc (a - δ) (a + δ) ⊆ Icc a₀ a_f := Icc_subset_Icc hL.1 hR.2
    obtain ⟨b, hb, rfl⟩ := intermediate_value_Icc (by linarith) (hc_cont.mono hsub)
      (Ioo_subset_Icc_self hy)
    rw [hmono.injOn.leftInvOn_invFunOn (hsub hb)]
    rw [mem_Icc] at hb
    exact ⟨rfl, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  have hδ₀ : 0 < min ((a - a₀) / 2) ((a_f - a) / 2) :=
    lt_min (by linarith [ha.1]) (by linarith [ha.2])
  have hcont_at : ContinuousAt (invFunOn c_t (Icc a₀ a_f)) (c_t a) := by
    rw [Metric.continuousAt_iff]; intro ε hε
    let δ := min (min ((a - a₀) / 2) ((a_f - a) / 2)) (ε / 2)
    have hδ : 0 < δ := lt_min hδ₀ (half_pos hε)
    have hδ1 : δ ≤ (a - a₀) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ (a_f - a) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ3 : δ ≤ ε / 2 := min_le_right _ _
    have hL : a - δ ∈ Icc a₀ a_f := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hR : a + δ ∈ Icc a₀ a_f := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hlt1 : c_t (a - δ) < c_t a := hmono hL ha_Icc (by linarith)
    have hlt2 : c_t a < c_t (a + δ) := hmono ha_Icc hR (by linarith)
    refine ⟨min (c_t a - c_t (a - δ)) (c_t (a + δ) - c_t a), lt_min (sub_pos.mpr hlt1)
      (sub_pos.mpr hlt2), fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy
    have hy1 : y - c_t a < c_t (a + δ) - c_t a :=
      (le_abs_self _).trans_lt (hy.trans_le (min_le_right _ _))
    have hy2 : -(y - c_t a) < c_t a - c_t (a - δ) :=
      (neg_le_abs _).trans_lt (hy.trans_le (min_le_left _ _))
    have hbound := (hloc δ hδ hL hR y ⟨by linarith, by linarith⟩).2
    rw [hinv_a, Real.dist_eq]; linarith
  have hev : ∀ᶠ y in 𝓝 (c_t a), c_t (invFunOn c_t (Icc a₀ a_f) y) = y := by
    let δ := min ((a - a₀) / 2) ((a_f - a) / 2)
    have hδ1 : δ ≤ (a - a₀) / 2 := min_le_left _ _
    have hδ2 : δ ≤ (a_f - a) / 2 := min_le_right _ _
    have hL : a - δ ∈ Icc a₀ a_f := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hR : a + δ ∈ Icc a₀ a_f := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    filter_upwards [Ioo_mem_nhds (hmono hL ha_Icc (by linarith)) (hmono ha_Icc hR (by linarith))]
      with y hy using (hloc δ hδ₀ hL hR y hy).1
  have hca : HasDerivAt c_t (deriv c_t a) (invFunOn c_t (Icc a₀ a_f) (c_t a)) := by
    rw [hinv_a]; exact (hc_deriv a ha).1.hasDerivAt
  exact HasDerivAt.of_local_left_inverse hcont_at hca (hc_deriv a ha).2.ne' hev

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- Left-trivialized velocity of `associatedCurve` at $t = c_t(a)$ scales by $(c_t'(a))^{-1}$. -/
theorem leftTrivializedVelocity_associatedCurve {c_t : ℝ → ℝ} {c_g : ℝ → G} {a₀ a_f a : ℝ}
    (hc_cont : ContinuousOn c_t (Icc a₀ a_f))
    (hc_deriv : ∀ s ∈ Ioo a₀ a_f, DifferentiableAt ℝ c_t s ∧ 0 < deriv c_t s)
    (ha : a ∈ Ioo a₀ a_f) (hcg : MDifferentiableAt 𝓘(ℝ, ℝ) I c_g a) :
    leftTrivializedVelocity I (associatedCurve c_t c_g a₀ a_f) (c_t a) =
      (deriv c_t a)⁻¹ • leftTrivializedVelocity I c_g a := by
  have hmono := strictMonoOn_of_pos_deriv_on_Ioo hc_cont hc_deriv
  have hinv_a : invFunOn c_t (Icc a₀ a_f) (c_t a) = a :=
    hmono.injOn.leftInvOn_invFunOn (Ioo_subset_Icc_self ha)
  have hinv_mf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (invFunOn c_t (Icc a₀ a_f)) (c_t a)
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((deriv c_t a)⁻¹ : ℝ)) :=
    (hasDerivAt_invFunOn_of_deriv_pos hc_cont hc_deriv ha).hasFDerivAt.hasMFDerivAt
  have hcg' : HasMFDerivAt 𝓘(ℝ, ℝ) I c_g (invFunOn c_t (Icc a₀ a_f) (c_t a))
      (mfderiv 𝓘(ℝ, ℝ) I c_g a) := by rw [hinv_a]; exact hcg.hasMFDerivAt
  have hvel : curveVelocity I (associatedCurve c_t c_g a₀ a_f) (c_t a) =
      (deriv c_t a)⁻¹ • curveVelocity I c_g a := by
    rw [curveVelocity_apply, curveVelocity_apply,
      show associatedCurve c_t c_g a₀ a_f = c_g ∘ invFunOn c_t (Icc a₀ a_f) from
        funext fun _ ↦ associatedCurve_def _ _ _ _ _]
    rw [(hcg'.comp (c_t a) hinv_mf).mfderiv]
    have hsm : (1 : ℝ) • (deriv c_t a)⁻¹ = (deriv c_t a)⁻¹ • (1 : ℝ) := by
      simp only [smul_eq_mul, mul_one, one_mul]
    have hmap : mfderiv 𝓘(ℝ, ℝ) I c_g a ((deriv c_t a)⁻¹ • (1 : TangentSpace 𝓘(ℝ, ℝ) a)) =
        (deriv c_t a)⁻¹ • mfderiv 𝓘(ℝ, ℝ) I c_g a (1 : TangentSpace 𝓘(ℝ, ℝ) a) :=
      map_smul _ _ _
    change mfderiv 𝓘(ℝ, ℝ) I c_g a ((1 : ℝ) • (deriv c_t a)⁻¹) = _
    rw [hsm]; exact hmap
  rw [leftTrivializedVelocity_def, leftTrivializedVelocity_def,
    associatedCurve_comp_time c_g hmono (Ioo_subset_Icc_self ha), hvel, map_smul]; rfl

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- **Change-of-variables representation of `extendedPathAction`** (`CDC21.1.tex` lines 148–152):
pulling back $\mathfrak{G}(c_t, c_g)$ to $[a_0, a_f]$ expresses the action directly in parameter
space. -/
theorem extendedPathAction_eq_param_integral
    (L : ℝ → G → GroupLieAlgebra I G → ℝ) {a₀ a_f : ℝ} {c_t : ℝ → ℝ} {c_g : ℝ → G}
    (ha : a₀ ≤ a_f) (hc_cont : ContinuousOn c_t (Icc a₀ a_f))
    (hc_deriv : ∀ a ∈ Ioo a₀ a_f, DifferentiableAt ℝ c_t a ∧ 0 < deriv c_t a)
    (hcg : ∀ a ∈ Ioo a₀ a_f, MDifferentiableAt 𝓘(ℝ, ℝ) I c_g a) :
    extendedPathAction I L a₀ a_f c_t c_g =
      ∫ a in a₀..a_f,
        L (c_t a) (c_g a) ((deriv c_t a)⁻¹ • leftTrivializedVelocity I c_g a) * deriv c_t a := by
  rcases eq_or_lt_of_le ha with rfl | _
  · simp only [extendedPathAction_def, extendedAction_def, intervalIntegral.integral_same]
  have hmono := strictMonoOn_of_pos_deriv_on_Ioo hc_cont hc_deriv
  rw [extendedPathAction_def, extendedAction_def]
  have hcont_u : ContinuousOn c_t [[a₀, a_f]] := by rwa [uIcc_of_le ha]
  have hder_u : ∀ a ∈ Ioo (min a₀ a_f) (max a₀ a_f), HasDerivAt c_t (deriv c_t a) a := by
    rw [min_eq_left ha, max_eq_right ha]; exact fun a ha_oo ↦ (hc_deriv a ha_oo).1.hasDerivAt
  have hnonneg_u : ∀ a ∈ Ioo (min a₀ a_f) (max a₀ a_f), 0 ≤ deriv c_t a := by
    rw [min_eq_left ha, max_eq_right ha]; exact fun a ha_oo ↦ (hc_deriv a ha_oo).2.le
  rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hcont_u hder_u hnonneg_u]
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le ha]
  have hae : ∀ᵐ a ∂volume, a ∈ Ioc a₀ a_f → a ≠ a_f := by
    rw [ae_iff]
    refine measure_mono_null (fun a ha_in ↦ ?_) (measure_singleton a_f)
    simp only [mem_ofPred_eq, not_imp, Classical.not_not] at ha_in
    exact mem_singleton_iff.mpr ha_in.2
  filter_upwards [hae] with a ha_ne ha_mem
  have ha_oo : a ∈ Ioo a₀ a_f := ⟨ha_mem.1, lt_of_le_of_ne ha_mem.2 (ha_ne ha_mem)⟩
  simp only [Function.comp_apply, associatedCurve_comp_time c_g hmono (Ioo_subset_Icc_self ha_oo),
    leftTrivializedVelocity_associatedCurve hc_cont hc_deriv ha_oo (hcg a ha_oo)]

variable (I) in
/-- Continuous-time Euler–Lagrange equation (`\label{eqn:EL}`) on $S \subseteq \mathbb{R}$:
kinematics $\dot g = g\xi$ together with $\frac{d}{dt}\!\left(\frac{\partial L}{\partial
\xi}\right) - \mathrm{ad}_\xi^* \frac{\partial L}{\partial \xi} -
\mathsf{T}_e^*\mathsf{L}_g(\mathbf{D}_g L) = 0$. -/
def SatisfiesContinuousEL (L : ℝ → G → GroupLieAlgebra I G → ℝ)
    (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G) (S : Set ℝ) : Prop :=
  IsKinematicsCurve I g ξ S ∧
    ∀ t ∈ S,
      dualCurveDeriv I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ)) t -
        dualInfAd I (ξ t) (legendreTransform I L t (g t) (ξ t)) -
        leftTrivializedDiff I (fun x ↦ L t x (ξ t)) (g t) = 0

theorem satisfiesContinuousEL_def (L : ℝ → G → GroupLieAlgebra I G → ℝ)
    (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G) (S : Set ℝ) :
    SatisfiesContinuousEL I L g ξ S =
      (IsKinematicsCurve I g ξ S ∧
        ∀ t ∈ S,
          dualCurveDeriv I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ)) t -
            dualInfAd I (ξ t) (legendreTransform I L t (g t) (ξ t)) -
            leftTrivializedDiff I (fun x ↦ L t x (ξ t)) (g t) = 0) := by rfl

@[simp]
theorem satisfiesContinuousEL_iff (L : ℝ → G → GroupLieAlgebra I G → ℝ)
    (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G) (S : Set ℝ) :
    SatisfiesContinuousEL I L g ξ S ↔
      IsKinematicsCurve I g ξ S ∧
        ∀ t ∈ S,
          dualCurveDeriv I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ)) t -
            dualInfAd I (ξ t) (legendreTransform I L t (g t) (ξ t)) -
            leftTrivializedDiff I (fun x ↦ L t x (ξ t)) (g t) = 0 := by rfl

variable (I) in
/-- Momentum-form continuous Euler–Poincaré equation (`\label{eqn:HE}`):
$\dot\mu - \mathrm{ad}_\xi^*\mu - \mathsf{T}_e^*\mathsf{L}_g(\mathbf{D}_g L) = 0$ with
$\dot g = g\xi$. -/
def SatisfiesContinuousEulerPoincare (L : ℝ → G → GroupLieAlgebra I G → ℝ)
    (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G)
    (μ : ℝ → StrongDual ℝ (GroupLieAlgebra I G)) (S : Set ℝ) : Prop :=
  IsKinematicsCurve I g ξ S ∧
    ∀ t ∈ S,
      dualCurveDeriv I μ t - dualInfAd I (ξ t) (μ t) -
        leftTrivializedDiff I (fun x ↦ L t x (ξ t)) (g t) = 0

theorem satisfiesContinuousEulerPoincare_def (L : ℝ → G → GroupLieAlgebra I G → ℝ)
    (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G)
    (μ : ℝ → StrongDual ℝ (GroupLieAlgebra I G)) (S : Set ℝ) :
    SatisfiesContinuousEulerPoincare I L g ξ μ S =
      (IsKinematicsCurve I g ξ S ∧
        ∀ t ∈ S,
          dualCurveDeriv I μ t - dualInfAd I (ξ t) (μ t) -
            leftTrivializedDiff I (fun x ↦ L t x (ξ t)) (g t) = 0) := by rfl

/-- Equivalence of `SatisfiesContinuousEL` (`\label{eqn:EL}`) and
`SatisfiesContinuousEulerPoincare` (`\label{eqn:HE}`) under $\mu(t) =
\frac{\partial L}{\partial \xi}(t, g(t), \xi(t))$ on an open time domain. -/
theorem satisfiesContinuousEL_iff_eulerPoincare
    (L : ℝ → G → GroupLieAlgebra I G → ℝ) (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G)
    {μ : ℝ → StrongDual ℝ (GroupLieAlgebra I G)} {S : Set ℝ} (hS : IsOpen S)
    (hμ : ∀ t ∈ S, μ t = legendreTransform I L t (g t) (ξ t)) :
    SatisfiesContinuousEL I L g ξ S ↔ SatisfiesContinuousEulerPoincare I L g ξ μ S := by
  rw [satisfiesContinuousEL_iff, satisfiesContinuousEulerPoincare_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_
  have hev : dualCurveModel I μ =ᶠ[𝓝 t]
      dualCurveModel I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ)) := by
    filter_upwards [hS.mem_nhds ht] with τ hτ
    ext v; rw [dualCurveModel_apply, dualCurveModel_apply, hμ τ hτ]
  have hder : dualCurveDeriv I μ t =
      dualCurveDeriv I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ)) t := by
    rw [dualCurveDeriv_def, dualCurveDeriv_def, hev.deriv_eq]
  rw [hder, hμ t ht]

variable (I G) in
private def lieBracketModelCLM : E →L[ℝ] E →L[ℝ] E :=
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
    (lieAlgEquivModel I G).symm.toLinearEquiv.finiteDimensional
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦
            lieAlgEquivModel I G ⁅(lieAlgEquivModel I G).symm u, (lieAlgEquivModel I G).symm v⁆
          map_add' := fun v₁ v₂ ↦ by simp [lie_add]
          map_smul' := fun c v ↦ by simp [lie_smul] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [add_lie]
      map_smul' := fun c u ↦ by ext v; simp [smul_lie] }

private theorem lieBracketModelCLM_apply (u v : E) :
    lieBracketModelCLM I G u v =
      lieAlgEquivModel I G ⁅(lieAlgEquivModel I G).symm u, (lieAlgEquivModel I G).symm v⁆ := by
  rfl

/-- **Continuous Euler–Poincaré integration-by-parts identity**: for any $C^1$ endpoint-vanishing
Lie algebra variation $\eta$ ($\eta(t_0) = \eta(t_f) = 0$), integrating the pointwise variation
$\langle \mathsf{T}_e^*\mathsf{L}_g(\mathbf{D}_g L), \eta \rangle +
\langle \frac{\partial L}{\partial \xi}, \dot\eta + [\xi, \eta] \rangle$ over $[t_0, t_f]$ yields
minus the Euler–Lagrange residual paired with $\eta$. -/
theorem eulerPoincare_variation_ibp
    (L : ℝ → G → GroupLieAlgebra I G → ℝ) (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G)
    {t₀ t_f : ℝ} {η : ℝ → GroupLieAlgebra I G}
    (hμ_diff : ∀ t ∈ [[t₀, t_f]],
      DifferentiableAt ℝ (dualCurveModel I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ))) t)
    (hμ'_cont : ContinuousOn
      (deriv (dualCurveModel I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ)))) [[t₀, t_f]])
    (hξ : ContinuousOn (fun τ ↦ lieAlgEquivModel I G (ξ τ)) [[t₀, t_f]])
    (hdL : ContinuousOn
      (dualCurveModel I (fun τ ↦ leftTrivializedDiff I (fun x ↦ L τ x (ξ τ)) (g τ)))
      [[t₀, t_f]])
    (hη : ContDiff ℝ 1 (fun τ ↦ lieAlgEquivModel I G (η τ)))
    (hη₀ : η t₀ = 0) (hηf : η t_f = 0) :
    (∫ t in t₀..t_f,
        (leftTrivializedDiff I (fun x ↦ L t x (ξ t)) (g t) (η t) +
          legendreTransform I L t (g t) (ξ t) (lieAlgCurveDeriv I η t + ⁅ξ t, η t⁆))) =
      -∫ t in t₀..t_f,
        (dualCurveDeriv I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ)) t -
          dualInfAd I (ξ t) (legendreTransform I L t (g t) (ξ t)) -
          leftTrivializedDiff I (fun x ↦ L t x (ξ t)) (g t)) (η t) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
    (lieAlgEquivModel I G).symm.toLinearEquiv.finiteDimensional
  let μE := dualCurveModel I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ))
  let dLE := dualCurveModel I (fun τ ↦ leftTrivializedDiff I (fun x ↦ L τ x (ξ τ)) (g τ))
  let ηE : ℝ → E := fun τ ↦ lieAlgEquivModel I G (η τ)
  have hμ_cont : ContinuousOn μE [[t₀, t_f]] := fun t ht ↦
    (hμ_diff t ht).continuousAt.continuousWithinAt
  have hη_cont : Continuous ηE := hη.continuous
  have hη'_cont : Continuous (deriv ηE) := hη.continuous_deriv le_rfl
  have hη_diff : Differentiable ℝ ηE := hη.differentiable one_ne_zero
  have hbilin : IsBoundedBilinearMap ℝ (fun p : StrongDual ℝ E × E ↦ p.1 p.2) :=
    isBoundedBilinearMap_apply
  have hprod_der : ∀ t ∈ [[t₀, t_f]], HasDerivAt (fun τ ↦ μE τ (ηE τ))
      (deriv μE t (ηE t) + μE t (deriv ηE t)) t := fun t ht ↦ by
    have hc := ((hbilin.hasFDerivAt (μE t, ηE t)).comp t
      ((hμ_diff t ht).hasDerivAt.hasFDerivAt.prodMk
        (hη_diff t).hasDerivAt.hasFDerivAt)).hasDerivAt
    refine hc.congr_deriv ?_
    dsimp only [μE, hbilin]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul, IsBoundedBilinearMap.deriv_apply]
    rw [add_comm]
  have hInt_μ'η : IntervalIntegrable (fun t ↦ deriv μE t (ηE t)) volume t₀ t_f :=
    (hbilin.continuous.comp_continuousOn (hμ'_cont.prodMk hη_cont.continuousOn)).intervalIntegrable
  have hInt_μη' : IntervalIntegrable (fun t ↦ μE t (deriv ηE t)) volume t₀ t_f :=
    (hbilin.continuous.comp_continuousOn (hμ_cont.prodMk hη'_cont.continuousOn)).intervalIntegrable
  have hibp : (∫ t in t₀..t_f, (deriv μE t (ηE t) + μE t (deriv ηE t))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_der (hInt_μ'η.add hInt_μη')]
    simp only [ηE, hη₀, hηf, map_zero, sub_self]
  have hlie_cont : ContinuousOn (fun t ↦ lieAlgEquivModel I G ⁅ξ t, η t⁆) [[t₀, t_f]] := by
    have hBeq : (fun t ↦ lieAlgEquivModel I G ⁅ξ t, η t⁆) =
        fun t ↦ lieBracketModelCLM I G (lieAlgEquivModel I G (ξ t)) (ηE t) := by
      funext t; simp [lieBracketModelCLM_apply, ηE]
    rw [hBeq]
    have hη_contOn : ContinuousOn ηE [[t₀, t_f]] := hη_diff.continuous.continuousOn
    exact ((lieBracketModelCLM I G).continuous.comp_continuousOn hξ).clm_apply hη_contOn
  have hInt_lie : IntervalIntegrable
      (fun t ↦ μE t (lieAlgEquivModel I G ⁅ξ t, η t⁆)) volume t₀ t_f :=
    (hbilin.continuous.comp_continuousOn (hμ_cont.prodMk hlie_cont)).intervalIntegrable
  have hInt_dL : IntervalIntegrable (fun t ↦ dLE t (ηE t)) volume t₀ t_f :=
    (hbilin.continuous.comp_continuousOn (hdL.prodMk hη_cont.continuousOn)).intervalIntegrable
  have hLHS : (∫ t in t₀..t_f,
      (leftTrivializedDiff I (fun x ↦ L t x (ξ t)) (g t) (η t) +
        legendreTransform I L t (g t) (ξ t) (lieAlgCurveDeriv I η t + ⁅ξ t, η t⁆))) =
      ∫ t in t₀..t_f,
        (dLE t (ηE t) + (μE t (deriv ηE t) + μE t (lieAlgEquivModel I G ⁅ξ t, η t⁆))) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [dLE, μE, ηE, dualCurveModel_apply, lieAlgCurveDeriv_def, map_add,
      lieAlgEquivModel_symm_apply_lieAlgEquivModel]
  have hRHS : (∫ t in t₀..t_f,
      (dualCurveDeriv I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ)) t -
        dualInfAd I (ξ t) (legendreTransform I L t (g t) (ξ t)) -
        leftTrivializedDiff I (fun x ↦ L t x (ξ t)) (g t)) (η t)) =
      ∫ t in t₀..t_f,
        (deriv μE t (ηE t) - μE t (lieAlgEquivModel I G ⁅ξ t, η t⁆) - dLE t (ηE t)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [sub_apply, dualCurveDeriv_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, dualInfAd_apply, μE, dLE, ηE, dualCurveModel_apply,
      lieAlgEquivModel_symm_apply_lieAlgEquivModel]
  rw [hLHS, hRHS, intervalIntegral.integral_add hInt_dL (hInt_μη'.add hInt_lie),
    intervalIntegral.integral_add hInt_μη' hInt_lie,
    intervalIntegral.integral_sub (hInt_μ'η.sub hInt_lie) hInt_dL,
    intervalIntegral.integral_sub hInt_μ'η hInt_lie]
  rw [intervalIntegral.integral_add hInt_μ'η hInt_μη'] at hibp
  linarith

/-- **Continuous Euler–Poincaré variational stationarity principle**: if $\dot g = g\xi$ on
$(t_0, t_f)$ ($t_0 < t_f$) and the left-trivialized first variation vanishes for every smooth
endpoint-vanishing variation $\eta : \mathbb{R} \to \mathfrak{g}$, then `(g, ξ)` satisfies the
continuous Euler–Lagrange equation (`\label{eqn:EL}`) on $(t_0, t_f)$. -/
theorem satisfiesContinuousEL_of_variation_zero
    (L : ℝ → G → GroupLieAlgebra I G → ℝ) (g : ℝ → G) (ξ : ℝ → GroupLieAlgebra I G)
    {t₀ t_f : ℝ} (ht : t₀ < t_f) (hkin : IsKinematicsCurve I g ξ (Ioo t₀ t_f))
    (hμ_diff : ∀ t ∈ Icc t₀ t_f,
      DifferentiableAt ℝ (dualCurveModel I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ))) t)
    (hμ'_cont : ContinuousOn
      (deriv (dualCurveModel I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ)))) (Icc t₀ t_f))
    (hξ : ContinuousOn (fun τ ↦ lieAlgEquivModel I G (ξ τ)) (Icc t₀ t_f))
    (hdL : ContinuousOn
      (dualCurveModel I (fun τ ↦ leftTrivializedDiff I (fun x ↦ L τ x (ξ τ)) (g τ)))
      (Icc t₀ t_f))
    (hvar : ∀ η : ℝ → GroupLieAlgebra I G,
      ContDiff ℝ ∞ (fun τ ↦ lieAlgEquivModel I G (η τ)) → η t₀ = 0 → η t_f = 0 →
        (∫ t in t₀..t_f,
          (leftTrivializedDiff I (fun x ↦ L t x (ξ t)) (g t) (η t) +
            legendreTransform I L t (g t) (ξ t) (lieAlgCurveDeriv I η t + ⁅ξ t, η t⁆))) = 0) :
    SatisfiesContinuousEL I L g ξ (Ioo t₀ t_f) := by
  refine ⟨hkin, fun ts hts ↦ ?_⟩
  let e := lieAlgEquivModel I G
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := e.symm.toLinearEquiv.finiteDimensional
  let R : ℝ → StrongDual ℝ (GroupLieAlgebra I G) := fun t ↦
    dualCurveDeriv I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ)) t -
      dualInfAd I (ξ t) (legendreTransform I L t (g t) (ξ t)) -
      leftTrivializedDiff I (fun x ↦ L t x (ξ t)) (g t)
  ext v; rw [zero_apply]; by_contra hv
  let w : GroupLieAlgebra I G := if 0 < R ts v then v else -v
  have hw_pos : 0 < R ts w := by
    dsimp only [w]; split_ifs with hpos
    · exact hpos
    · rw [map_neg, neg_pos]; exact lt_of_le_of_ne (not_lt.mp hpos) hv
  let φ : ℝ → ℝ := fun t ↦ R t w
  have hφ_cont : ContinuousOn φ (Icc t₀ t_f) := by
    let μE := dualCurveModel I (fun τ ↦ legendreTransform I L τ (g τ) (ξ τ))
    let dLE := dualCurveModel I (fun τ ↦ leftTrivializedDiff I (fun x ↦ L τ x (ξ τ)) (g τ))
    have hμ_cont : ContinuousOn μE (Icc t₀ t_f) := fun t htm ↦
      (hμ_diff t htm).continuousAt.continuousWithinAt
    have h1 : ContinuousOn (fun t ↦ deriv μE t (e w)) (Icc t₀ t_f) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (hμ'_cont.prodMk continuousOn_const)
    have h2 : ContinuousOn (fun t ↦ μE t (lieBracketModelCLM I G (e (ξ t)) (e w))) (Icc t₀ t_f) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (hμ_cont.prodMk ((lieBracketModelCLM I G).isBoundedBilinearMap.continuous.comp_continuousOn
          (hξ.prodMk continuousOn_const)))
    have h3 : ContinuousOn (fun t ↦ dLE t (e w)) (Icc t₀ t_f) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn (hdL.prodMk continuousOn_const)
    refine ((h1.sub h2).sub h3).congr fun t _ ↦ ?_
    simp only [φ, R, Pi.sub_apply, sub_apply, dualCurveDeriv_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, dualInfAd_apply, μE, dLE, dualCurveModel_apply,
      lieBracketModelCLM_apply, e, lieAlgEquivModel_symm_apply_lieAlgEquivModel]
  have hφ_at : ContinuousAt φ ts := hφ_cont.continuousAt (Icc_mem_nhds hts.1 hts.2)
  obtain ⟨δ₁, hδ₁, hφ_ball⟩ := Metric.continuousAt_iff.mp hφ_at (φ ts / 2) (half_pos hw_pos)
  let rOut := min δ₁ (min (ts - t₀) (t_f - ts))
  have hrOut : 0 < rOut :=
    lt_min hδ₁ (lt_min (sub_pos.mpr hts.1) (sub_pos.mpr hts.2))
  let χ : ContDiffBump ts := ⟨rOut / 2, rOut, half_pos hrOut, half_lt_self hrOut⟩
  let η : ℝ → GroupLieAlgebra I G := fun t ↦ (χ t : ℝ) • w
  have hη_smooth : ContDiff ℝ ∞ (fun τ ↦ e (η τ)) := by
    rw [show (fun τ ↦ e (η τ)) = fun τ ↦ (χ τ : ℝ) • e w from funext fun _ ↦ map_smul e _ _]
    exact χ.contDiff.smul contDiff_const
  have hχ₀ : χ t₀ = 0 := χ.zero_of_le_dist <| by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hts.1), neg_sub]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hχf : χ t_f = 0 := χ.zero_of_le_dist <| by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hts.2)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hη₀ : η t₀ = 0 := by simp [η, hχ₀]
  have hηf : η t_f = 0 := by simp [η, hχf]
  have hu : [[t₀, t_f]] = Icc t₀ t_f := uIcc_of_le ht.le
  have hibp := eulerPoincare_variation_ibp L g ξ (η := η)
    (by rwa [hu]) (by rwa [hu]) (by rwa [hu]) (by rwa [hu]) (hη_smooth.of_le (by simp)) hη₀ hηf
  rw [hvar η hη_smooth hη₀ hηf] at hibp
  have hint_zero : (∫ t in t₀..t_f, (χ t : ℝ) * φ t) = 0 := by
    have hcongr : (∫ t in t₀..t_f, R t (η t)) = ∫ t in t₀..t_f, (χ t : ℝ) * φ t :=
      intervalIntegral.integral_congr fun t _ ↦ by simp [η, φ, map_smul, smul_eq_mul]
    linarith
  have hint_pos : 0 < ∫ t in t₀..t_f, (χ t : ℝ) * φ t := by
    refine intervalIntegral.integral_pos ht (χ.continuous.continuousOn.mul hφ_cont)
      (fun t _ ↦ ?_) ⟨ts, Ioo_subset_Icc_self hts, ?_⟩
    · by_cases hdist : dist t ts < rOut
      · have hd := hφ_ball (lt_of_lt_of_le hdist (min_le_left _ _))
        rw [Real.dist_eq] at hd
        exact mul_nonneg χ.nonneg (by linarith [(abs_lt.mp hd).1])
      · rw [χ.zero_of_le_dist (not_lt.mp hdist), zero_mul]
    · rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hrOut).le), one_mul]
      exact hw_pos
  linarith

end ContinuousExtendedTheorems

end Papers.arxiv_2103_14166
