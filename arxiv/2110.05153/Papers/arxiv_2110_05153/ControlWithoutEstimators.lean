module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dung Van Vu, Minh Hoang Trinh,
   "Decentralized sliding-mode control laws for the bearing-based formation tracking problem",
   arXiv:2110.05153 (v1), https://arxiv.org/abs/2110.05153. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2110_05153.Defs
public import Papers.arxiv_2110_05153.StabilityTools

import PaperLib.Analysis.ODE.HurwitzISS
import PaperLib.Analysis.ODE.HyperbolicLinear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Decentralized Sliding-Mode Control Without Estimators (`arXiv:2110.05153v1`, Section 3.1)

Formalizes the formation-tracking invariance helpers and the first decentralized sliding-mode
control law from Section 3.1 of `arXiv:2110.05153v1`:

- `desired_rel_pos_const`, `leader_vel_eq_vc`, `solvesProblem1_of_follower_tendsto`:
  invariance of desired relative positions `p_j^*(t) - p_i^*(t)` and reduction of `SolvesProblem1`
  to follower position/velocity error convergence.
- `slidingVar1`: sliding surface `s_i = ∑_{j ∈ 𝒩_i} P_{g_{ij}^*} (v_i - v_j + k_1 (p_i - p_j))`
  (Eq. (5)).
- `IsClosedLoopControl1`: Filippov closed-loop dynamics for `u_i = -k_1 v_i - k_2 sign(s_i)`
  (Eqs. (1), (2), (4), (5)).
- `slidingVar1_eq_followerBearingLaplacian_mulVec`: exact identity
  `s_F = ℬ_{ff} (v_F - 1_f ⊗ v_c + k_1 (p_F - p_F^*))` (Eqs. (10)–(11)).
- `slidingVar1_finiteTime_zero` (Eq. (12)) and `theorem1_control_without_estimators`
  (**Theorem 1**): finite-time convergence of `s_F` to `0`, exponential decay
  of position/velocity tracking errors after reaching the sliding manifold, and `SolvesProblem1`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set Topology
open scoped Kronecker NNReal

namespace Papers.arxiv_2110_05153

/-! ### 1. Rigid Desired Displacement Invariance and Convergence Helpers -/

section FormationHelpers

variable {l f d : ℕ}

lemma coord_intervalIntegral {ι : Type*} [Fintype ι] {g : ℝ → ι → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (q : ι) :
    (∫ s in a..b, g s) q = ∫ s in a..b, g s q :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) q).intervalIntegral_comp_comm
    hg).symm

lemma continuousOn_Ici_of_Icc {α : Type*} [TopologicalSpace α] {g : ℝ → α}
    (hg : ∀ T > (0 : ℝ), ContinuousOn g (Set.Icc 0 T)) :
    ContinuousOn g (Set.Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht
  let T : ℝ := t + 1
  have hT : 0 < T := by change 0 < t + 1; linarith
  have hnhds : Set.Ico 0 T ∈ 𝓝[Set.Ici 0] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, by change t < t + 1; linarith,
      fun _ hs ↦ ⟨hs.2, hs.1⟩⟩
  exact ((hg T hT).mono Set.Ico_subset_Icc_self t
    ⟨ht0, by change t < t + 1; linarith⟩).mono_of_mem_nhdsWithin hnhds

lemma hasDerivAt_of_eq_add_intervalIntegral_Ioi
    {ι : Type*} [Fintype ι] {x : ℝ → ι → ℝ} {w : ℝ → ι → ℝ} {T₀ : ℝ}
    (hT₀ : 0 ≤ T₀)
    (hw_int : ∀ T > (0 : ℝ), IntervalIntegrable w volume 0 T)
    (hint : ∀ T > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) T, x t = x 0 + ∫ s in (0 : ℝ)..t, w s)
    {wCont : ℝ → ι → ℝ}
    (hwCont : ContinuousOn wCont (Set.Ici T₀))
    (hae : ∀ T > T₀, ∀ᵐ s ∂(volume.restrict (Set.Icc T₀ T)), w s = wCont s)
    {t : ℝ} (ht : T₀ < t) :
    HasDerivAt x (wCont t) t := by
  let T : ℝ := t + 1
  have hT_gt : T₀ < T := by change T₀ < t + 1; linarith
  have hT_pos : 0 < T := lt_of_le_of_lt hT₀ hT_gt
  have hmem_Ioo : t ∈ Set.Ioo T₀ T := ⟨ht, by change t < t + 1; linarith⟩
  have hmem_Icc : t ∈ Set.Icc T₀ T := Set.Ioo_subset_Icc_self hmem_Ioo
  have hnhds : Set.Icc T₀ T ∈ 𝓝 t := Icc_mem_nhds hmem_Ioo.1 hmem_Ioo.2
  have hw_0T₀ : IntervalIntegrable w volume 0 T₀ := (hw_int T hT_pos).mono_set (by
    rw [uIcc_of_le hT₀, uIcc_of_le hT_pos.le]; exact Set.Icc_subset_Icc_right hT_gt.le)
  have hw_T₀T : IntervalIntegrable w volume T₀ T := (hw_int T hT_pos).mono_set (by
    rw [uIcc_of_le hT_gt.le, uIcc_of_le hT_pos.le]; exact Set.Icc_subset_Icc_left hT₀)
  have hwCont_Icc : ContinuousOn wCont (Set.Icc T₀ T) :=
    hwCont.mono Set.Icc_subset_Ici_self
  have hwCont_int : IntervalIntegrable wCont volume T₀ T :=
    hwCont_Icc.intervalIntegrable_of_Icc hT_gt.le
  have heq_on : ∀ s ∈ Set.Icc T₀ T, x s = (x 0 + ∫ τ in (0 : ℝ)..T₀, w τ) +
      ∫ τ in T₀..s, wCont τ := by
    intro s hs
    have hs0T : s ∈ Set.Icc (0 : ℝ) T := ⟨hT₀.trans hs.1, hs.2⟩
    have hw_T₀s : IntervalIntegrable w volume T₀ s := hw_T₀T.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le hT_gt.le]; exact Set.Icc_subset_Icc_right hs.2)
    have hae_s : ∀ᵐ τ ∂volume, τ ∈ uIoc T₀ s → w τ = wCont τ := by
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le hs.1]
      exact ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2)) (hae T hT_gt)
    rw [hint T hT_pos s hs0T, ← intervalIntegral.integral_add_adjacent_intervals hw_0T₀ hw_T₀s,
      add_assoc, intervalIntegral.integral_congr_ae hae_s]
  have hwCont_int_t : IntervalIntegrable wCont volume T₀ t := hwCont_int.mono_set (by
    rw [uIcc_of_le ht.le, uIcc_of_le hT_gt.le]; exact Set.Icc_subset_Icc_right hmem_Icc.2)
  have hmeas : StronglyMeasurableAtFilter wCont (𝓝 t) volume :=
    (hwCont_Icc.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t hmem_Ioo
  have hderiv_int : HasDerivAt (fun s ↦ (x 0 + ∫ τ in (0 : ℝ)..T₀, w τ) +
      ∫ τ in T₀..s, wCont τ) (wCont t) t :=
    (intervalIntegral.integral_hasDerivAt_right hwCont_int_t hmeas
      (hwCont_Icc.continuousAt hnhds)).const_add _
  exact hderiv_int.congr_of_eventuallyEq (eventuallyEq_of_mem hnhds heq_on)

lemma exp_decay_of_hasDerivAt_linear_Ici
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {z : ℝ → ι → ℝ} {t₀ : ℝ}
    (hM : M.IsHurwitzStable)
    (hz : ∀ t ≥ t₀, HasDerivAt z (M *ᵥ z t) t) :
    ∃ C β : ℝ, 0 ≤ C ∧ 0 < β ∧ ∀ t ≥ t₀, ‖z t‖ ≤ C * Real.exp (-β * t) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm
  let eCLM : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι := e.toContinuousLinearMap
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hL_hurwitz : L.IsHurwitzStable := (Matrix.isHurwitzStable_toEuclideanCLM_iff M).mpr hM
  have he_mulVec : ∀ v : ι → ℝ, L (e v) = e (M *ᵥ v) := fun v ↦ by
    ext i
    simp [L, e, Matrix.mulVec, dotProduct]
  let y : ℝ → EuclideanSpace ℝ ι := fun t ↦ e (z t)
  have hy_deriv : ∀ t ≥ t₀, HasDerivAt y (L (y t) + 0) t := by
    intro t ht
    refine (eCLM.hasFDerivAt.comp_hasDerivAt t (hz t ht)).congr_deriv ?_
    simp only [y, eCLM, ContinuousLinearEquiv.coe_coe, he_mulVec, add_zero]
  have hy_sol : ODE.IsLinearCaratheodorySolFrom L (fun _ ↦ 0) t₀ y :=
    ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt hy_deriv fun _ _ ↦ intervalIntegrable_const
  obtain ⟨K, α, hK, hα, hiss⟩ := ODE.exists_iss_bound_Ici_of_isHurwitzStable hL_hurwitz
  have hy_bound : ∀ t ≥ t₀, ‖y t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖y t₀‖ := by
    intro t ht
    have h0 := hiss y (fun _ ↦ 0) t₀ 0 hy_sol le_rfl
      (ae_restrict_of_forall_mem measurableSet_Ici fun _ _ ↦ by simp) t ht
    simpa [mul_zero, add_zero] using h0
  let C : ℝ := ‖e.symm.toContinuousLinearMap‖ * (K * Real.exp (α * t₀) * ‖y t₀‖)
  refine ⟨C, α, by positivity, hα, fun t ht ↦ ?_⟩
  have hzt : z t = e.symm (y t) := by simp [y]
  have hexp_eq : K * Real.exp (-α * (t - t₀)) * ‖y t₀‖ =
      (K * Real.exp (α * t₀) * ‖y t₀‖) * Real.exp (-α * t) := by
    have harg : -α * (t - t₀) = α * t₀ + -α * t := by ring
    rw [harg, Real.exp_add]
    ring
  calc ‖z t‖ = ‖e.symm.toContinuousLinearMap (y t)‖ := by rw [hzt]; rfl
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖y t‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * (K * Real.exp (-α * (t - t₀)) * ‖y t₀‖) :=
        mul_le_mul_of_nonneg_left (hy_bound t ht) (norm_nonneg _)
    _ = C * Real.exp (-α * t) := by
        rw [hexp_eq]; dsimp only [C]; ring

/-- Because every desired agent position has common velocity `v_c(t)`, the desired relative
displacement `p_j^*(t) - p_i^*(t)` is invariant in time. -/
theorem desired_rel_pos_const
    {G : LeaderFollowerGraph l f}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {pStar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {p : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {vc : ℝ → Fin d → ℝ}
    (hA1 : Assumption1 G gStar pStar p vc)
    (t : ℝ) (i j : Fin l ⊕ Fin f) :
    pStar t j - pStar t i = pStar 0 j - pStar 0 i := by
  ext a
  let h : ℝ → ℝ := fun τ ↦ pStar τ j a - pStar τ i a
  have hh_deriv : ∀ s : ℝ, HasDerivAt h 0 s := fun s ↦ by
    have h1 := hasDerivAt_pi.mp (hA1.hasDeriv_pStar s j) a
    have h2 := hasDerivAt_pi.mp (hA1.hasDeriv_pStar s i) a
    have h12 := h1.sub h2
    rw [sub_self] at h12
    exact h12
  have hconst_ab : ∀ u w : ℝ, u < w → h w = h u := by
    intro u w huw
    have hcont : ContinuousOn h (Set.Icc u w) := Continuous.continuousOn
      (continuous_iff_continuousAt.mpr fun s ↦ (hh_deriv s).continuousAt)
    obtain ⟨_, _, hc_slope⟩ := exists_hasDerivAt_eq_slope h (fun _ ↦ 0) huw hcont
      (fun s _ ↦ hh_deriv s)
    have hsub0 : h w - h u = 0 := by
      have hne : w - u ≠ 0 := sub_ne_zero.mpr huw.ne'
      have hmul : 0 * (w - u) = h w - h u := by
        rw [hc_slope]
        exact div_mul_cancel₀ _ hne
      linarith
    exact sub_eq_zero.mp hsub0
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact (hconst_ab t 0 hlt).symm
  · rfl
  · exact hconst_ab 0 t hgt

/-- For every leader `k ∈ ℒ`, matching `ṗ_k = v_c` with `ṗ_k = v_k` yields `v_k(t) = v_c(t)`. -/
theorem leader_vel_eq_vc
    {p v : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {vc dvc : ℝ → Fin d → ℝ} {δ₁ δ₂ : ℝ}
    (hA2 : Assumption2 p vc dvc δ₁ δ₂)
    (hp : ∀ t (i : Fin l ⊕ Fin f), HasDerivAt (fun s ↦ p s i) (v t i) t)
    (t : ℝ) (k : Fin l) :
    v t (Sum.inl k) = vc t :=
  (hp t (Sum.inl k)).unique (hA2.leader_motion t k)

private lemma continuous_euclidNorm : Continuous (euclidNorm : (Fin d → ℝ) → ℝ) := by
  have heq : (euclidNorm : (Fin d → ℝ) → ℝ) = fun x ↦ Real.sqrt (∑ i : Fin d, x i * x i) :=
    funext fun x ↦ by rw [euclidNorm_def, vecDot_def]
  rw [heq]
  refine Real.continuous_sqrt.comp ?_
  refine Finset.induction_on (Finset.univ : Finset (Fin d)) continuous_const fun a s ha ih ↦ ?_
  simp_rw [Finset.sum_insert ha]
  exact ((continuous_apply a).mul (continuous_apply a)).add ih

private lemma tendsto_bearingVec_of_tendsto_pos
    {p : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {pStar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {i j : Fin l ⊕ Fin f}
    (hconst : ∀ t : ℝ, pStar t j - pStar t i = pStar 0 j - pStar 0 i)
    (hreal : pStar 0 i ≠ pStar 0 j ∧ gStar i j = bearingVec (pStar 0 i) (pStar 0 j))
    (hpi : Tendsto (fun t ↦ p t i - pStar t i) atTop (𝓝 0))
    (hpj : Tendsto (fun t ↦ p t j - pStar t j) atTop (𝓝 0)) :
    Tendsto (fun t ↦ bearingVec (p t i) (p t j)) atTop (𝓝 (gStar i j)) := by
  let d₀ : Fin d → ℝ := pStar 0 j - pStar 0 i
  have hd₀_ne : d₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm hreal.1)
  have hnorm_pos : 0 < euclidNorm d₀ := euclidNorm_pos_iff.mpr hd₀_ne
  have hdiff_tendsto : Tendsto (fun t ↦ p t j - p t i) atTop (𝓝 d₀) := by
    have hrew : (fun t ↦ p t j - p t i) =
        fun t ↦ (p t j - pStar t j) - (p t i - pStar t i) + d₀ := by
      ext t a
      have hc := congrFun (hconst t) a
      simp only [Pi.add_apply, Pi.sub_apply, d₀] at hc ⊢
      linarith
    rw [hrew]
    simpa [sub_zero, zero_add] using (hpj.sub hpi).add tendsto_const_nhds
  let phi : (Fin d → ℝ) → (Fin d → ℝ) := fun y ↦ (euclidNorm y)⁻¹ • y
  have hphi_cont : ContinuousAt phi d₀ :=
    (continuous_euclidNorm.continuousAt.inv₀ hnorm_pos.ne').smul continuousAt_id
  have hlim : phi d₀ = gStar i j := by
    rw [hreal.2, bearingVec_def]
  rw [← hlim]
  exact hphi_cont.tendsto.comp hdiff_tendsto

/-- Sufficient condition for `SolvesProblem1` in terms of leader velocity matching and follower
tracking error convergence. -/
theorem solvesProblem1_of_follower_tendsto
    {G : LeaderFollowerGraph l f}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {pStar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {p v : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {vc : ℝ → Fin d → ℝ}
    (hA1 : Assumption1 G gStar pStar p vc)
    (hv_lead : ∀ t (k : Fin l), v t (Sum.inl k) = vc t)
    (hp_fol : ∀ i : Fin f, Tendsto (fun t ↦ p t (Sum.inr i) - pStar t (Sum.inr i)) atTop (𝓝 0))
    (hv_fol : ∀ i : Fin f, Tendsto (fun t ↦ v t (Sum.inr i) - vc t) atTop (𝓝 0)) :
    SolvesProblem1 G gStar pStar p v vc := by
  have hp_all : ∀ i : Fin l ⊕ Fin f, Tendsto (fun t ↦ p t i - pStar t i) atTop (𝓝 0) := by
    intro i
    cases i with
    | inl k =>
      have h0 : (fun t ↦ p t (Sum.inl k) - pStar t (Sum.inl k)) = fun _ ↦ 0 := by
        ext t; simp [hA1.matches_leaders t k]
      rw [h0]; exact tendsto_const_nhds
    | inr i => exact hp_fol i
  refine ⟨?_, hp_all, ?_⟩
  · intro i j hadj
    exact tendsto_bearingVec_of_tendsto_pos
      (fun t ↦ desired_rel_pos_const hA1 t i j)
      (hA1.realizes_bearings 0 i j hadj)
      (hp_all i) (hp_all j)
  · intro i
    cases i with
    | inl k =>
      have h0 : (fun t ↦ v t (Sum.inl k) - vc t) = fun _ ↦ 0 := by
        ext t; simp [hv_lead t k]
      rw [h0]; exact tendsto_const_nhds
    | inr i => exact hv_fol i

end FormationHelpers

/-! ### 2. Section 3.1: Decentralized Control Without Estimators (Theorem 1) -/

section ControlWithoutEstimators

variable {l f d : ℕ}

/-- Decentralized sliding surface `s_i` for follower `i ∈ ℱ` (Eq. (5)):
`s_i = ∑_{j ∈ 𝒩_i} P_{g_{ij}^*} (v_i - v_j + k_1 (p_i - p_j))`. -/
def slidingVar1 (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (k₁ : ℝ)
    (p v : (Fin l ⊕ Fin f) → Fin d → ℝ)
    (i : Fin f) : Fin d → ℝ :=
  ∑ j ∈ G.neighbors (Sum.inr i),
    bearingProj (gStar (Sum.inr i) j) *ᵥ (v (Sum.inr i) - v j + k₁ • (p (Sum.inr i) - p j))

theorem slidingVar1_def (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (k₁ : ℝ)
    (p v : (Fin l ⊕ Fin f) → Fin d → ℝ)
    (i : Fin f) :
    slidingVar1 G gStar k₁ p v i =
      ∑ j ∈ G.neighbors (Sum.inr i),
        bearingProj (gStar (Sum.inr i) j) *ᵥ
          (v (Sum.inr i) - v j + k₁ • (p (Sum.inr i) - p j)) := rfl

/-- Closed-loop Filippov trajectory predicate for Control Law 1 (Eqs. (1), (2), (4), (5)):
- `ṗ_i(t) = v_i(t)` for all agents `i ∈ 𝒱` and `t : ℝ`;
- on every `[0, T]`, follower accelerations `u_F` are integrable with
  `v_F(t) = v_F(0) + ∫_0^t u_F(s) ds` and `u_F(s) = -k_1 v_F(s) - k_2 η(s)` a.e. for a
  Filippov signum selection `η(s) ∈ SGN(s_F(s))`. -/
structure IsClosedLoopControl1 (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (k₁ k₂ : ℝ)
    (p v : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ) : Prop where
  /-- Kinematics `ṗ_i(t) = v_i(t)` for all agents `i ∈ 𝒱`. -/
  hasDeriv_p : ∀ t (i : Fin l ⊕ Fin f), HasDerivAt (fun s ↦ p s i) (v t i) t
  /-- Filippov acceleration law `v̇_F ∈ -k_1 v_F - k_2 SGN(s_F)` on every `[0, T]`. -/
  filippov_acc : ∀ T > (0 : ℝ),
    ∃ (uF : ℝ → Fin f × Fin d → ℝ) (η : ℝ → EuclideanSpace ℝ (Fin f × Fin d)),
      IntervalIntegrable uF volume 0 T ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (i : Fin f) (a : Fin d),
        v t (Sum.inr i) a = v 0 (Sum.inr i) a + ∫ s in (0 : ℝ)..t, uF s (i, a)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        η t ∈ ODE.euclideanSetValuedSgn
          (WithLp.toLp 2 (fun q : Fin f × Fin d ↦ slidingVar1 G gStar k₁ (p t) (v t) q.1 q.2)) ∧
        ∀ (i : Fin f) (a : Fin d),
          uF t (i, a) = -k₁ * v t (Sum.inr i) a - k₂ * (WithLp.ofLp (η t)) (i, a))

private lemma followerBearingLaplacian_mulVec_block
    (G : LeaderFollowerGraph l f)
    (gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ)
    (z : Fin f → Fin d → ℝ) (i : Fin f) (a : Fin d) :
    (followerBearingLaplacian G gStar *ᵥ (fun q : Fin f × Fin d ↦ z q.1 q.2)) (i, a) =
      ∑ k : Fin l, (if G.adj (Sum.inr i) (Sum.inl k) then
        (bearingProj (gStar (Sum.inr i) (Sum.inl k)) *ᵥ z i) a else 0) +
      ∑ j : Fin f, (if G.adj (Sum.inr i) (Sum.inr j) then
        (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ (z i - z j)) a else 0) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hsplit : ∀ j : Fin f,
      ∑ b : Fin d, followerBearingLaplacian G gStar (i, a) (j, b) * z j b =
      (if i = j then
        ∑ u ∈ G.neighbors (Sum.inr i), (bearingProj (gStar (Sum.inr i) u) *ᵥ z i) a else 0) +
      (if G.adj (Sum.inr i) (Sum.inr j) then
        -((bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ z j) a) else 0) := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp only [followerBearingLaplacian_apply, reduceIte, G.loopless (Sum.inr i), add_zero]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [Matrix.mulVec, dotProduct]
    · by_cases hadj : G.adj (Sum.inr i) (Sum.inr j)
      · simp [followerBearingLaplacian_apply, hij, hadj, Matrix.mulVec, dotProduct]
      · simp [followerBearingLaplacian_apply, hij, hadj]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, reduceIte]
  have hnb : ∑ u ∈ G.neighbors (Sum.inr i), (bearingProj (gStar (Sum.inr i) u) *ᵥ z i) a =
      ∑ k : Fin l, (if G.adj (Sum.inr i) (Sum.inl k) then
        (bearingProj (gStar (Sum.inr i) (Sum.inl k)) *ᵥ z i) a else 0) +
      ∑ j : Fin f, (if G.adj (Sum.inr i) (Sum.inr j) then
        (bearingProj (gStar (Sum.inr i) (Sum.inr j)) *ᵥ z i) a else 0) := by
    rw [LeaderFollowerGraph.neighbors_def, Finset.sum_filter, Fintype.sum_sum_type]
  rw [hnb, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G.adj (Sum.inr i) (Sum.inr j)
  · simp [hadj, ← sub_eq_add_neg, Matrix.mulVec_sub]
  · simp [hadj]

/-- **Algebraic sliding variable identity** (Eqs. (10)–(11)): under Assumption 1 and `v_k = v_c`
for all leaders `k ∈ ℒ`, the stacked follower sliding vector equals
`s_F = ℬ_{ff} (v_F - 1_f ⊗ v_c + k_1 (p_F - p_F^*))`. -/
theorem slidingVar1_eq_followerBearingLaplacian_mulVec
    {G : LeaderFollowerGraph l f}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {pStar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {p v : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {vc : ℝ → Fin d → ℝ}
    (hA1 : Assumption1 G gStar pStar p vc)
    (hv_lead : ∀ t (k : Fin l), v t (Sum.inl k) = vc t)
    (k₁ : ℝ) (t : ℝ) (i : Fin f) (a : Fin d) :
    slidingVar1 G gStar k₁ (p t) (v t) i a =
      (followerBearingLaplacian G gStar *ᵥ
        (fun q : Fin f × Fin d ↦
          (v t (Sum.inr q.1) q.2 - vc t q.2) +
          k₁ * (p t (Sum.inr q.1) q.2 - pStar t (Sum.inr q.1) q.2))) (i, a) := by
  let z : Fin f → Fin d → ℝ := fun j b ↦
    (v t (Sum.inr j) b - vc t b) + k₁ * (p t (Sum.inr j) b - pStar t (Sum.inr j) b)
  have hterm : ∀ u ∈ G.neighbors (Sum.inr i),
      (bearingProj (gStar (Sum.inr i) u) *ᵥ
        (v t (Sum.inr i) - v t u + k₁ • (p t (Sum.inr i) - p t u))) a =
      match u with
      | Sum.inl _ => (bearingProj (gStar (Sum.inr i) u) *ᵥ z i) a
      | Sum.inr j => (bearingProj (gStar (Sum.inr i) u) *ᵥ (z i - z j)) a := by
    intro u hu
    have hadj : G.adj (Sum.inr i) u := G.mem_neighbors_iff.mp hu
    have hproj_star : bearingProj (gStar (Sum.inr i) u) *ᵥ
        (pStar t (Sum.inr i) - pStar t u) = 0 := by
      rw [(hA1.realizes_bearings t (Sum.inr i) u hadj).2]
      exact bearingProj_mulVec_bearingVec_sub
    cases u with
    | inl k =>
      have hvec : v t (Sum.inr i) - v t (Sum.inl k) + k₁ • (p t (Sum.inr i) - p t (Sum.inl k)) =
          z i + k₁ • (pStar t (Sum.inr i) - pStar t (Sum.inl k)) := by
        ext b
        have hpk : pStar t (Sum.inl k) = p t (Sum.inl k) := hA1.matches_leaders t k
        have hvk : v t (Sum.inl k) = vc t := hv_lead t k
        simp only [z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hpk, hvk]
        ring
      rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, hproj_star, smul_zero, add_zero]
    | inr j =>
      have hvec : v t (Sum.inr i) - v t (Sum.inr j) + k₁ • (p t (Sum.inr i) - p t (Sum.inr j)) =
          (z i - z j) + k₁ • (pStar t (Sum.inr i) - pStar t (Sum.inr j)) := by
        ext b
        simp only [z, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, hproj_star, smul_zero, add_zero]
  rw [slidingVar1, Finset.sum_apply, Finset.sum_congr rfl hterm,
    LeaderFollowerGraph.neighbors_def, Finset.sum_filter, Fintype.sum_sum_type]
  exact (followerBearingLaplacian_mulVec_block G gStar z i a).symm

private lemma slidingVar1_finiteTime_zero_aux
    {G : LeaderFollowerGraph l f}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {pStar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {p v : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {vc dvc : ℝ → Fin d → ℝ} {δ₁ δ₂ k₁ k₂ : ℝ}
    (Bff : Matrix (Fin f × Fin d) (Fin f × Fin d) ℝ)
    (hBff_posDef : Bff.PosDef)
    (hBff_rel : ∀ t : ℝ,
      (fun q : Fin f × Fin d ↦ slidingVar1 G gStar k₁ (p t) (v t) q.1 q.2) =
        Bff *ᵥ (fun q : Fin f × Fin d ↦
          (v t (Sum.inr q.1) q.2 - vc t q.2) +
          k₁ * (p t (Sum.inr q.1) q.2 - pStar t (Sum.inr q.1) q.2)))
    (hA1 : Assumption1 G gStar pStar p vc)
    (hA2 : Assumption2 p vc dvc δ₁ δ₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hgain : δ₂ + k₁ * δ₁ < k₂)
    (hcl : IsClosedLoopControl1 G gStar k₁ k₂ p v) :
    ∃ T_s ≥ (0 : ℝ), ∀ t ≥ T_s, ∀ i : Fin f, slidingVar1 G gStar k₁ (p t) (v t) i = 0 := by
  let sF : ℝ → Fin f × Fin d → ℝ := fun t q ↦ slidingVar1 G gStar k₁ (p t) (v t) q.1 q.2
  let ωc : ℝ → Fin d → ℝ := fun t ↦ dvc t + k₁ • vc t
  have hω_bound : ∀ t ≥ (0 : ℝ), euclidNorm (ωc t) ≤ δ₂ + k₁ * δ₁ := by
    intro t ht
    calc euclidNorm (dvc t + k₁ • vc t)
        ≤ euclidNorm (dvc t) + euclidNorm (k₁ • vc t) := euclidNorm_add_le _ _
      _ = euclidNorm (dvc t) + |k₁| * euclidNorm (vc t) := by rw [euclidNorm_smul]
      _ = euclidNorm (dvc t) + k₁ * euclidNorm (vc t) := by rw [abs_of_pos hk₁]
      _ ≤ δ₂ + k₁ * δ₁ := by nlinarith [hA2.dvc_bound t ht, hA2.vc_bound t ht]
  let ep : ℝ → Fin f × Fin d → ℝ := fun t q ↦ p t (Sum.inr q.1) q.2 - pStar t (Sum.inr q.1) q.2
  let ev : ℝ → Fin f × Fin d → ℝ := fun t q ↦ v t (Sum.inr q.1) q.2 - vc t q.2
  have hsF_eq : ∀ t : ℝ, sF t = Bff *ᵥ (ev t + k₁ • ep t) := fun t ↦ by
    have hvec : ev t + k₁ • ep t = fun q : Fin f × Fin d ↦
        (v t (Sum.inr q.1) q.2 - vc t q.2) +
        k₁ * (p t (Sum.inr q.1) q.2 - pStar t (Sum.inr q.1) q.2) := by
      ext ⟨i, a⟩
      simp [ev, ep]
    rw [hvec]
    exact hBff_rel t
  have hep_deriv : ∀ t : ℝ, HasDerivAt ep (ev t) t := fun t ↦ by
    rw [hasDerivAt_pi]
    intro ⟨i, a⟩
    exact (hasDerivAt_pi.mp (hcl.hasDeriv_p t (Sum.inr i)) a).sub
      (hasDerivAt_pi.mp (hA1.hasDeriv_pStar t (Sum.inr i)) a)
  have hev_cont : ContinuousOn ev (Set.Ici 0) := by
    refine continuousOn_Ici_of_Icc fun T hT ↦ ?_
    obtain ⟨uF, _, huF_int, hv_int, _⟩ := hcl.filippov_acc T hT
    have hac : ODE.IsAbsolutelyContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, uF s) 0 T :=
      ⟨uF, huF_int, fun t _ ↦ by simp⟩
    have hx₀ : ContinuousOn (fun t (q : Fin f × Fin d) ↦ v 0 (Sum.inr q.1) q.2 - vc t q.2)
        (Set.Icc 0 T) :=
      Continuous.continuousOn (continuous_pi fun q ↦
        continuous_const.sub ((continuous_apply q.2).comp
          (continuous_iff_continuousAt.mpr fun t ↦ (hA2.hasDeriv_vc t).continuousAt)))
    refine (hx₀.add (hac.continuousOn hT.le)).congr fun t ht ↦ ?_
    ext ⟨i, a⟩
    have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2
    simp only [ev, Pi.add_apply]
    rw [coord_intervalIntegral (huF_int.mono_set hsub) (i, a)]
    have hv := hv_int t ht i a
    linarith
  have hsF_cont : ContinuousOn sF (Set.Ici 0) := by
    have hep_cont : ContinuousOn ep (Set.Ici 0) := Continuous.continuousOn
      (continuous_iff_continuousAt.mpr fun t ↦ (hep_deriv t).continuousAt)
    have hlin : Continuous (fun z : Fin f × Fin d → ℝ ↦ Bff *ᵥ z) :=
      (LinearMap.toContinuousLinearMap Bff.mulVecLin).continuous
    have hsum_cont : ContinuousOn (fun t ↦ ev t + k₁ • ep t) (Set.Ici 0) :=
      hev_cont.add (continuousOn_pi.mpr fun q ↦
        continuousOn_const.mul ((continuous_apply q).comp_continuousOn hep_cont))
    exact (hlin.comp_continuousOn hsum_cont).congr fun t _ ↦ hsF_eq t
  have hsol : ODE.IsNonautDiffInclusionSolFrom (filippovSignumField Bff k₂ ωc) 0 sF := by
    refine ⟨hsF_cont, fun T hT ↦ ?_⟩
    obtain ⟨uF, η, huF_int, hv_int, hae⟩ := hcl.filippov_acc T hT
    let Bop : (Fin f × Fin d → ℝ) →L[ℝ] (Fin f × Fin d → ℝ) :=
      LinearMap.toContinuousLinearMap Bff.mulVecLin
    let w : ℝ → Fin f × Fin d → ℝ := fun s ↦
      Bop (uF s - kroneckerOneVec f d (dvc s) + k₁ • ev s)
    have hdvc_cont : Continuous (fun s ↦ kroneckerOneVec f d (dvc s)) :=
      continuous_pi fun q ↦ (continuous_apply q.2).comp hA2.continuous_dvc
    have hw_int : IntervalIntegrable w volume 0 T := by
      have hev_int : IntervalIntegrable ev volume 0 T :=
        (hev_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
      have hsum_int : IntervalIntegrable
          (fun s ↦ uF s - kroneckerOneVec f d (dvc s) + k₁ • ev s) volume 0 T :=
        (huF_int.sub (hdvc_cont.intervalIntegrable 0 T)).add (hev_int.smul k₁)
      exact ⟨Bop.integrable_comp hsum_int.1, Bop.integrable_comp hsum_int.2⟩
    refine ⟨w, hw_int, fun t ht ↦ ?_, ?_⟩
    · have ht0 : 0 ≤ t := ht.1
      have hsub : uIcc (0 : ℝ) t ⊆ uIcc (0 : ℝ) T := by
        rw [uIcc_of_le ht0, uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2
      have hvc_int : vc t - vc 0 = ∫ s in (0 : ℝ)..t, dvc s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hA2.hasDeriv_vc s) (hA2.continuous_dvc.intervalIntegrable 0 t)).symm
      have hep_int : ep t - ep 0 = ∫ s in (0 : ℝ)..t, ev s :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hep_deriv s)
          (((hev_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le).mono_set
            hsub)).symm
      have h1_t : IntervalIntegrable uF volume 0 t := huF_int.mono_set hsub
      have h2_t : IntervalIntegrable (fun s ↦ kroneckerOneVec f d (dvc s)) volume 0 t :=
        hdvc_cont.intervalIntegrable 0 t
      have h3_t : IntervalIntegrable (fun s ↦ k₁ • ev s) volume 0 t :=
        (((hev_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le).smul k₁).mono_set
          hsub
      have hdiff_ev : ev t - ev 0 = ∫ s in (0 : ℝ)..t, (uF s - kroneckerOneVec f d (dvc s)) := by
        rw [intervalIntegral.integral_sub h1_t h2_t]
        ext ⟨i, a⟩
        rw [Pi.sub_apply, Pi.sub_apply, coord_intervalIntegral h1_t (i, a),
          coord_intervalIntegral h2_t (i, a)]
        have hv_eq := hv_int t ht i a
        have hvc_eq := congrFun hvc_int a
        rw [coord_intervalIntegral (hA2.continuous_dvc.intervalIntegrable 0 t) a] at hvc_eq
        simp only [ev, kroneckerOneVec_apply, Pi.sub_apply] at hvc_eq ⊢
        linarith
      have hcomb_int :
          (ev t + k₁ • ep t) - (ev 0 + k₁ • ep 0) =
            ∫ s in (0 : ℝ)..t, (uF s - kroneckerOneVec f d (dvc s) + k₁ • ev s) := by
        rw [intervalIntegral.integral_add (h1_t.sub h2_t) h3_t, intervalIntegral.integral_smul,
          ← hdiff_ev, ← hep_int]
        ext ⟨i, a⟩
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hB_int : Bop ((ev t + k₁ • ep t) - (ev 0 + k₁ • ep 0)) = ∫ s in (0 : ℝ)..t, w s := by
        rw [hcomb_int]
        exact (Bop.intervalIntegral_comp_comm ((h1_t.sub h2_t).add h3_t)).symm
      have hsub_map : Bop (ev t + k₁ • ep t) - Bop (ev 0 + k₁ • ep 0) =
          ∫ s in (0 : ℝ)..t, w s := by
        rw [← map_sub, hB_int]
      rw [hsF_eq t, hsF_eq 0, show Bff *ᵥ (ev t + k₁ • ep t) = Bop (ev t + k₁ • ep t) from rfl,
        show Bff *ᵥ (ev 0 + k₁ • ep 0) = Bop (ev 0 + k₁ • ep 0) from rfl]
      ext ⟨i, a⟩
      have hcoord := congrFun hsub_map (i, a)
      simp only [Pi.sub_apply, Pi.add_apply] at hcoord ⊢
      linarith
    · filter_upwards [hae] with s ⟨hη, hu_eq⟩
      refine ⟨η s, hη, ?_⟩
      have hvec : uF s - kroneckerOneVec f d (dvc s) + k₁ • ev s =
          -(k₂ • WithLp.ofLp (η s) + kroneckerOneVec f d (ωc s)) := by
        ext ⟨i, a⟩
        have hui := hu_eq i a
        simp only [ev, ωc, kroneckerOneVec_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul] at hui ⊢
        linarith
      change Bff *ᵥ (uF s - kroneckerOneVec f d (dvc s) + k₁ • ev s) = _
      rw [hvec, Matrix.mulVec_neg]
  obtain ⟨T_s, hT_s, hzero⟩ := filippovSignumSystem_finiteTime_zero
    hBff_posDef hk₂ hω_bound hgain hsol
  refine ⟨T_s, hT_s, fun t ht i ↦ ?_⟩
  ext a
  exact congrFun (hzero t ht) (i, a)

/-- **Finite-time convergence of the sliding variable `s_F`** under Control Law 1 (Eq. (12)
of Section 3.1): there exists `T_s ≥ 0` such that `s_i(t) = 0` for all `t ≥ T_s` and `i ∈ ℱ`. -/
theorem slidingVar1_finiteTime_zero
    {G : LeaderFollowerGraph l f}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {pStar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {p v : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {vc dvc : ℝ → Fin d → ℝ} {δ₁ δ₂ k₁ k₂ : ℝ}
    (hA1 : Assumption1 G gStar pStar p vc)
    (hA2 : Assumption2 p vc dvc δ₁ δ₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hgain : δ₂ + k₁ * δ₁ < k₂)
    (hcl : IsClosedLoopControl1 G gStar k₁ k₂ p v) :
    ∃ T_s ≥ (0 : ℝ), ∀ t ≥ T_s, ∀ i : Fin f, slidingVar1 G gStar k₁ (p t) (v t) i = 0 := by
  have hv_lead : ∀ t (k : Fin l), v t (Sum.inl k) = vc t := leader_vel_eq_vc hA2 hcl.hasDeriv_p
  exact slidingVar1_finiteTime_zero_aux
    (followerBearingLaplacian G gStar)
    (followerBearingLaplacian_posDef G (pStar 0) gStar
      hA1.leaders_ge_two (hA1.leaders_distinct 0) (hA1.realizes_bearings 0)
      (hA1.infinitesimally_bearing_rigid 0))
    (fun t ↦ by
      ext ⟨i, a⟩
      exact slidingVar1_eq_followerBearingLaplacian_mulVec hA1 hv_lead k₁ t i a)
    hA1 hA2 hk₁ hk₂ hgain hcl

/-- **Theorem 1** (`\label{Theorem 1}`): Under Control Law 1 (Eqs. (4)–(5)) with positive gains
`k_1, k_2 > 0` satisfying `k_2 > δ_2 + k_1 δ_1`:
1. The sliding surface `s_i(t)` reaches `0` in finite time `T_s ≥ 0`;
2. For all `t ≥ T_s`, the follower position and velocity tracking errors decay exponentially as
   `p_i(t) - p_i^*(t) = e^{-k_1 (t - T_s)} (p_i(T_s) - p_i^*(T_s))` and
   `v_i(t) - v_c(t) = -k_1 e^{-k_1 (t - T_s)} (p_i(T_s) - p_i^*(T_s))`;
3. `SolvesProblem1 G gStar pStar p v vc` holds (`g_{ij}(t) → g_{ij}^*`, `p_i(t) - p_i^*(t) → 0`,
   and `v_i(t) - v_c(t) → 0` as `t → ∞`). -/
theorem theorem1_control_without_estimators
    {G : LeaderFollowerGraph l f}
    {gStar : (Fin l ⊕ Fin f) → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {pStar : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {p v : ℝ → (Fin l ⊕ Fin f) → Fin d → ℝ}
    {vc dvc : ℝ → Fin d → ℝ} {δ₁ δ₂ k₁ k₂ : ℝ}
    (hA1 : Assumption1 G gStar pStar p vc)
    (hA2 : Assumption2 p vc dvc δ₁ δ₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hgain : δ₂ + k₁ * δ₁ < k₂)
    (hcl : IsClosedLoopControl1 G gStar k₁ k₂ p v) :
    (∃ T_s ≥ (0 : ℝ),
      (∀ t ≥ T_s, ∀ i : Fin f, slidingVar1 G gStar k₁ (p t) (v t) i = 0) ∧
      (∀ t ≥ T_s, ∀ i : Fin f,
        p t (Sum.inr i) - pStar t (Sum.inr i) =
          Real.exp (-k₁ * (t - T_s)) • (p T_s (Sum.inr i) - pStar T_s (Sum.inr i))) ∧
      (∀ t ≥ T_s, ∀ i : Fin f,
        v t (Sum.inr i) - vc t =
          (-k₁ * Real.exp (-k₁ * (t - T_s))) • (p T_s (Sum.inr i) - pStar T_s (Sum.inr i)))) ∧
    SolvesProblem1 G gStar pStar p v vc := by
  have hBff_posDef : (followerBearingLaplacian G gStar).PosDef :=
    followerBearingLaplacian_posDef G (pStar 0) gStar
      hA1.leaders_ge_two (hA1.leaders_distinct 0) (hA1.realizes_bearings 0)
      (hA1.infinitesimally_bearing_rigid 0)
  have hv_lead : ∀ t (k : Fin l), v t (Sum.inl k) = vc t := leader_vel_eq_vc hA2 hcl.hasDeriv_p
  obtain ⟨T_s, hT_s, hs_zero⟩ := slidingVar1_finiteTime_zero hA1 hA2 hk₁ hk₂ hgain hcl
  have hrel_zero : ∀ t ≥ T_s, ∀ (i : Fin f) (a : Fin d),
      (v t (Sum.inr i) a - vc t a) + k₁ * (p t (Sum.inr i) a - pStar t (Sum.inr i) a) = 0 := by
    intro t ht i a
    let z : Fin f × Fin d → ℝ := fun q ↦
      (v t (Sum.inr q.1) q.2 - vc t q.2) +
      k₁ * (p t (Sum.inr q.1) q.2 - pStar t (Sum.inr q.1) q.2)
    have hBz : followerBearingLaplacian G gStar *ᵥ z = 0 := by
      ext ⟨j, b⟩
      rw [← slidingVar1_eq_followerBearingLaplacian_mulVec hA1 hv_lead k₁ t j b]
      exact congrFun (hs_zero t ht j) b
    have hz0 : z = 0 := Matrix.eq_zero_of_mulVec_eq_zero hBff_posDef.det_pos.ne' hBz
    exact congrFun hz0 (i, a)
  have hexp_pos : ∀ t ≥ T_s, ∀ i : Fin f,
      p t (Sum.inr i) - pStar t (Sum.inr i) =
        Real.exp (-k₁ * (t - T_s)) • (p T_s (Sum.inr i) - pStar T_s (Sum.inr i)) := by
    intro t ht i
    ext a
    let y : ℝ → ℝ := fun s ↦ p s (Sum.inr i) a - pStar s (Sum.inr i) a
    have hy_deriv : ∀ s : ℝ, HasDerivAt y (v s (Sum.inr i) a - vc s a) s := fun s ↦
      (hasDerivAt_pi.mp (hcl.hasDeriv_p s (Sum.inr i)) a).sub
        (hasDerivAt_pi.mp (hA1.hasDeriv_pStar s (Sum.inr i)) a)
    let w : ℝ → ℝ := fun s ↦ Real.exp (k₁ * s) * y s
    have hw_deriv : ∀ s ≥ T_s, HasDerivAt w 0 s := by
      intro s hs
      have hexp_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (k₁ * τ)) (Real.exp (k₁ * s) * k₁) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul k₁).exp
      refine (hexp_d.mul (hy_deriv s)).congr_deriv ?_
      have hrel := hrel_zero s hs i a
      dsimp only [y]
      calc Real.exp (k₁ * s) * k₁ * (p s (Sum.inr i) a - pStar s (Sum.inr i) a) +
              Real.exp (k₁ * s) * (v s (Sum.inr i) a - vc s a)
          = Real.exp (k₁ * s) *
              ((v s (Sum.inr i) a - vc s a) +
                k₁ * (p s (Sum.inr i) a - pStar s (Sum.inr i) a)) := by
            ring
        _ = 0 := by rw [hrel, mul_zero]
    have hw_eq : w t = w T_s := by
      rcases ht.eq_or_lt with rfl | hlt
      · rfl
      · have hcont : ContinuousOn w (Set.Icc T_s t) := Continuous.continuousOn
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_iff_continuousAt.mpr fun s ↦ (hy_deriv s).continuousAt))
        obtain ⟨_, _, hc_slope⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) hlt hcont
          (fun s hs ↦ hw_deriv s hs.1.le)
        have hsub0 : w t - w T_s = 0 := by
          have hne : t - T_s ≠ 0 := sub_ne_zero.mpr hlt.ne'
          have hmul : 0 * (t - T_s) = w t - w T_s := by
            rw [hc_slope]
            exact div_mul_cancel₀ _ hne
          linarith
        exact sub_eq_zero.mp hsub0
    dsimp only [w, y] at hw_eq
    have hexp_ne : Real.exp (k₁ * t) ≠ 0 := Real.exp_ne_zero _
    have hexp_split : Real.exp (k₁ * t) * Real.exp (-k₁ * (t - T_s)) = Real.exp (k₁ * T_s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ hexp_ne
    calc Real.exp (k₁ * t) * (p t (Sum.inr i) a - pStar t (Sum.inr i) a)
        = Real.exp (k₁ * T_s) * (p T_s (Sum.inr i) a - pStar T_s (Sum.inr i) a) := hw_eq
      _ = (Real.exp (k₁ * t) * Real.exp (-k₁ * (t - T_s))) *
            (p T_s (Sum.inr i) a - pStar T_s (Sum.inr i) a) := by rw [hexp_split]
      _ = Real.exp (k₁ * t) *
            (Real.exp (-k₁ * (t - T_s)) * (p T_s (Sum.inr i) a - pStar T_s (Sum.inr i) a)) := by
          ring
  have hexp_vel : ∀ t ≥ T_s, ∀ i : Fin f,
      v t (Sum.inr i) - vc t =
        (-k₁ * Real.exp (-k₁ * (t - T_s))) • (p T_s (Sum.inr i) - pStar T_s (Sum.inr i)) := by
    intro t ht i
    ext a
    have hrel := hrel_zero t ht i a
    have hp_eq := congrFun (hexp_pos t ht i) a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp_eq ⊢
    nlinarith
  refine ⟨⟨T_s, hT_s, hs_zero, hexp_pos, hexp_vel⟩, ?_⟩
  refine solvesProblem1_of_follower_tendsto hA1 hv_lead ?_ ?_
  · intro i
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-k₁ * (t - T_s))) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -k₁ * (t - T_s)) atTop atBot :=
        (tendsto_atTop_add_const_right atTop (-T_s) tendsto_id).const_mul_atTop_of_neg
          (neg_lt_zero.mpr hk₁)
      exact Real.tendsto_exp_atBot.comp harg
    have hlim : Tendsto (fun t : ℝ ↦
        Real.exp (-k₁ * (t - T_s)) • (p T_s (Sum.inr i) - pStar T_s (Sum.inr i))) atTop (𝓝 0) := by
      simpa [zero_smul] using hexp_lim.smul_const (p T_s (Sum.inr i) - pStar T_s (Sum.inr i))
    refine Tendsto.congr' ?_ hlim
    filter_upwards [eventually_ge_atTop T_s] with t ht
    exact (hexp_pos t ht i).symm
  · intro i
    have hexp_lim : Tendsto (fun t : ℝ ↦ -k₁ * Real.exp (-k₁ * (t - T_s))) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -k₁ * (t - T_s)) atTop atBot :=
        (tendsto_atTop_add_const_right atTop (-T_s) tendsto_id).const_mul_atTop_of_neg
          (neg_lt_zero.mpr hk₁)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul (-k₁)
    have hlim : Tendsto (fun t : ℝ ↦
        (-k₁ * Real.exp (-k₁ * (t - T_s))) • (p T_s (Sum.inr i) - pStar T_s (Sum.inr i)))
        atTop (𝓝 0) := by
      simpa [zero_smul] using hexp_lim.smul_const (p T_s (Sum.inr i) - pStar T_s (Sum.inr i))
    refine Tendsto.congr' ?_ hlim
    filter_upwards [eventually_ge_atTop T_s] with t ht
    exact (hexp_vel t ht i).symm

end ControlWithoutEstimators

end Papers.arxiv_2110_05153
