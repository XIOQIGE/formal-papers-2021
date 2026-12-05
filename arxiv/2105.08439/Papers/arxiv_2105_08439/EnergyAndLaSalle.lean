module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08439.CompactnessAndSemigroup
public import Papers.arxiv_2105_08439.Defs
public import Papers.arxiv_2105_08439.IntegrationByParts
public import Papers.arxiv_2105_08439.Operators
public import Papers.arxiv_2105_08439.StateSpace

import PaperLib.Analysis.Semigroups.Duhamel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Dynamics.OmegaLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Lyapunov Energy Dissipation and Precompact-Semigroup LaSalle Invariance

This module proves the integrated Lyapunov energy dissipation identity for the closed-loop
beam-shaker semigroup `{\tilde{S}(t)}_{t ≥ 0}` on `BeamStateSpace P` (`Asymptotic.tex`,
Section 3, lines 350–351) and establishes the precompact-semigroup LaSalle invariance principle
via `omegaLimit` (`Asymptotic.tex`, Section 5, lines 482–502).

## Main declarations

* `Papers.arxiv_2105_08439.neg_inner_beamFeedbackCLM_nonneg`,
  `Papers.arxiv_2105_08439.beamFeedbackCLM_eq_zero_of_inner_eq_zero`: dissipation nonnegativity
  and kernel characterization `-⟪K η, η⟫_ℝ = 0 ↔ K η = 0`.
* `Papers.arxiv_2105_08439.dampedBeamSemigroup_energy_identity`: exact integrated Lyapunov energy
  dissipation identity `‖\tilde{S}(T) ξ₀‖² + 2 ∫₀ᵀ (-⟪K \tilde{S}(s) ξ₀, \tilde{S}(s) ξ₀⟫) ds =
  ‖ξ₀‖²` for all `ξ₀ ∈ X₀` and `T ≥ 0`.
* `Papers.arxiv_2105_08439.dampedBeamOmegaLimit`,
  `Papers.arxiv_2105_08439.dampedBeamOmegaLimit_nonempty`,
  `Papers.arxiv_2105_08439.dampedBeamOmegaLimit_invariant`,
  `Papers.arxiv_2105_08439.beamFeedbackCLM_eq_zero_of_mem_dampedBeamOmegaLimit`,
  `Papers.arxiv_2105_08439.dampedBeamSemigroup_eq_undamped_of_mem_dampedBeamOmegaLimit`,
  `Papers.arxiv_2105_08439.tendsto_dampedBeamSemigroup_zero_of_omegaLimit_subset_zero`: LaSalle
  invariance and reduction of `ω(ξ₀)` to undamped trajectories in `ker K`.

## Source correspondence

* `Asymptotic.tex`:
  * Section 3 (`lines 350–351`): `dampedBeamSemigroup_energy_identity`.
  * Section 5 (`lines 482–502`, proof of Theorem 2 ``): `dampedBeamOmegaLimit`,
    `dampedBeamOmegaLimit_invariant`,
    `dampedBeamSemigroup_eq_undamped_of_mem_dampedBeamOmegaLimit`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

/-! ### Section 1: Lyapunov Energy Dissipation Identity on `BeamStateSpace P` -/

section EnergyDissipation

variable {k : ℕ} (P : BeamShaker k)

private lemma dampedGenerator_apply {x : BeamStateSpace P}
    (hx : x ∈ (dampedBeamSemigroup P).toStronglyContinuousSemigroup.generator.domain) :
    ((dampedBeamSemigroup P).toStronglyContinuousSemigroup.generator ⟨x, hx⟩ :
      BeamStateSpace P) =
      dampedBeamOp P ⟨x, (dampedBeamSemigroup_generator P) ▸ hx⟩ := by
  obtain ⟨_, hval⟩ := LinearPMap.ext_iff.mp (dampedBeamSemigroup_generator P)
  exact @hval x hx ((dampedBeamSemigroup_generator P) ▸ hx)

/-- Nonnegativity of `-⟪K η, η⟫_ℝ` on `BeamStateSpace P`. -/
theorem neg_inner_beamFeedbackCLM_nonneg (η : BeamStateSpace P) :
    0 ≤ -⟪beamFeedbackCLM P η, η⟫_ℝ := by
  rw [inner_beamFeedbackCLM]
  simp_rw [mul_assoc, ← sq]
  have h1 : 0 ≤ ∑ j : Fin k, P.alpha j *
      (∫ x in Ioo 0 P.l, P.secondDeriv j x * η.1.v x) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.alpha_pos j).le (sq_nonneg _)
  have h2 : 0 ≤ P.alpha0 * η.1.q ^ 2 := mul_nonneg P.alpha0_pos.le (sq_nonneg _)
  linarith only [h1, h2]

/-- Vanishing of `-⟪K η, η⟫_ℝ` characterizes `K η = 0`. -/
theorem beamFeedbackCLM_eq_zero_of_inner_eq_zero {η : BeamStateSpace P}
    (h0 : ⟪beamFeedbackCLM P η, η⟫_ℝ = 0) : beamFeedbackCLM P η = 0 := by
  rw [inner_beamFeedbackCLM] at h0
  simp_rw [mul_assoc, ← sq] at h0
  let f : Fin k → ℝ := fun j ↦ P.alpha j *
    (∫ x in Ioo 0 P.l, P.secondDeriv j x * η.1.v x) ^ 2
  have hsum : 0 ≤ ∑ j : Fin k, f j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (P.alpha_pos j).le (sq_nonneg _)
  have hq_nn : 0 ≤ P.alpha0 * η.1.q ^ 2 := mul_nonneg P.alpha0_pos.le (sq_nonneg _)
  have hq0 : η.1.q = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (by change -(∑ j : Fin k, f j) - P.alpha0 * η.1.q ^ 2 = 0 at h0
                         linarith only [h0, hsum, hq_nn])).resolve_left P.alpha0_pos.ne')
  have hj0 : ∀ j : Fin k, ∫ x in Ioo 0 P.l, P.secondDeriv j x * η.1.v x = 0 := fun j ↦ by
    have hle : f j ≤ ∑ i : Fin k, f i :=
      Finset.single_le_sum (f := f) (fun i _ ↦ mul_nonneg (P.alpha_pos i).le (sq_nonneg _))
        (Finset.mem_univ j)
    have hge : 0 ≤ f j := mul_nonneg (P.alpha_pos j).le (sq_nonneg _)
    have hfj0 : f j = 0 := by
      change -(∑ i : Fin k, f i) - P.alpha0 * η.1.q ^ 2 = 0 at h0
      linarith only [h0, hle, hge, hq_nn]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hfj0).resolve_left (P.alpha_pos j).ne')
  apply Subtype.ext
  apply BeamAmbientSpace.ext
  · exact beamFeedbackCLM_apply_u P η
  · rw [beamFeedbackCLM_apply_v]; simp [hj0]
  · exact beamFeedbackCLM_apply_p P η
  · rw [beamFeedbackCLM_apply_q, hq0, mul_zero]; rfl

private lemma dampedBeamSemigroup_energy_identity_domain {ξ₀ : BeamStateSpace P}
    (hξ₀ : ξ₀ ∈ beamDomain P) {T : ℝ} (hT : 0 ≤ T) :
    ‖(dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator T ξ₀‖ ^ 2 +
      2 * ∫ s in (0 : ℝ)..T,
        (-⟪beamFeedbackCLM P
            ((dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator s ξ₀),
          (dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator s ξ₀⟫_ℝ) =
      ‖ξ₀‖ ^ 2 := by
  let S := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
  have hdomS : ξ₀ ∈ S.domain := by
    rw [← S.generator_domain]
    dsimp only [S]
    rw [dampedBeamSemigroup_generator, dampedBeamOp_domain]
    exact hξ₀
  have hcl := S.isClassicalSolution_realOperator ⟨ξ₀, hdomS⟩
  let u : ℝ → BeamStateSpace P := fun s ↦ S.realOperator s ξ₀
  let φ : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * ‖u s‖ ^ 2
  let ψ : ℝ → ℝ := fun s ↦ ⟪beamFeedbackCLM P (u s), u s⟫_ℝ
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) T, HasDerivWithinAt φ (ψ s) (Ioi s) s := by
    intro s hs
    have hd1 : HasDerivWithinAt u (S.generator ⟨u s, hcl.mem_domain hs.1.le⟩ : BeamStateSpace P)
        (Ioi s) s :=
      (hcl.hasDerivWithinAt hs.1.le).mono fun _ hy ↦ le_of_lt (lt_trans hs.1 hy)
    have hd_inner : HasDerivWithinAt (fun r : ℝ ↦ ⟪u r, u r⟫_ℝ)
        (⟪u s, (S.generator ⟨u s, hcl.mem_domain hs.1.le⟩ : BeamStateSpace P)⟫_ℝ +
          ⟪(S.generator ⟨u s, hcl.mem_domain hs.1.le⟩ : BeamStateSpace P), u s⟫_ℝ) (Ioi s) s :=
      HasDerivWithinAt.inner ℝ hd1 hd1
    have hnorm_eq : (fun r : ℝ ↦ ⟪u r, u r⟫_ℝ) = (fun r : ℝ ↦ ‖u r‖ ^ 2) :=
      funext fun r ↦ real_inner_self_eq_norm_sq (u r)
    rw [hnorm_eq] at hd_inner
    have hd_half := hd_inner.const_mul (1 / 2 : ℝ)
    have hcomm : ⟪u s, (S.generator ⟨u s, hcl.mem_domain hs.1.le⟩ : BeamStateSpace P)⟫_ℝ =
        ⟪(S.generator ⟨u s, hcl.mem_domain hs.1.le⟩ : BeamStateSpace P), u s⟫_ℝ :=
      real_inner_comm _ _
    have hdamped_inner :
        ⟪(S.generator ⟨u s, hcl.mem_domain hs.1.le⟩ : BeamStateSpace P), u s⟫_ℝ = ψ s := by
      dsimp only [S]
      rw [dampedGenerator_apply P, dampedBeamOp_apply, inner_add_left]
      have hskew :
          ⟪(undampedBeamOp P (toUndampedDomain P
              ⟨u s, (dampedBeamSemigroup_generator P) ▸ hcl.mem_domain hs.1.le⟩) :
              BeamStateSpace P), u s⟫_ℝ = 0 :=
        inner_undampedBeamOp_self P
          (toUndampedDomain P ⟨u s, (dampedBeamSemigroup_generator P) ▸ hcl.mem_domain hs.1.le⟩)
      rw [hskew, add_zero]
    have hscale : (1 / 2 : ℝ) *
        (⟪u s, (S.generator ⟨u s, hcl.mem_domain hs.1.le⟩ : BeamStateSpace P)⟫_ℝ +
          ⟪(S.generator ⟨u s, hcl.mem_domain hs.1.le⟩ : BeamStateSpace P), u s⟫_ℝ) = ψ s := by
      rw [hcomm, hdamped_inner]
      ring
    exact hscale ▸ hd_half
  have hcont_φ : ContinuousOn φ (Icc (0 : ℝ) T) :=
    continuousOn_const.mul ((hcl.continuousOn.mono Icc_subset_Ici_self).norm.pow 2)
  have hcont_ψ : ContinuousOn ψ (Icc (0 : ℝ) T) :=
    ((beamFeedbackCLM P).continuous.comp_continuousOn
      (hcl.continuousOn.mono Icc_subset_Ici_self)).inner
      (hcl.continuousOn.mono Icc_subset_Ici_self)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcont_φ hderiv
    (hcont_ψ.intervalIntegrable_of_Icc hT)
  have hu0 : u 0 = ξ₀ := S.realOperator_zero_apply ξ₀
  have hneg_int : ∫ s in (0 : ℝ)..T, (-ψ s) = -∫ s in (0 : ℝ)..T, ψ s :=
    intervalIntegral.integral_neg
  dsimp only [φ] at hftc
  rw [hu0] at hftc
  change ‖S.realOperator T ξ₀‖ ^ 2 + 2 * ∫ s in (0 : ℝ)..T, (-ψ s) = ‖ξ₀‖ ^ 2
  rw [hneg_int, hftc]
  ring

/-- **Lyapunov energy dissipation identity (`Asymptotic.tex`, lines 350–351):** For every initial
state `ξ₀ ∈ X₀` and every `T ≥ 0`,
`‖\tilde{S}(T) ξ₀‖² + 2 ∫₀ᵀ (-⟪K \tilde{S}(s) ξ₀, \tilde{S}(s) ξ₀⟫) ds = ‖ξ₀‖²`. -/
theorem dampedBeamSemigroup_energy_identity (ξ₀ : BeamStateSpace P) {T : ℝ} (hT : 0 ≤ T) :
    ‖(dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator T ξ₀‖ ^ 2 +
      2 * ∫ s in (0 : ℝ)..T,
        (-⟪beamFeedbackCLM P
            ((dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator s ξ₀),
          (dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator s ξ₀⟫_ℝ) =
      ‖ξ₀‖ ^ 2 := by
  let S := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
  let LHS : BeamStateSpace P → ℝ := fun x ↦
    ‖S.realOperator T x‖ ^ 2 +
      2 * ∫ s in (0 : ℝ)..T, (-⟪beamFeedbackCLM P (S.realOperator s x), S.realOperator s x⟫_ℝ)
  let RHS : BeamStateSpace P → ℝ := fun x ↦ ‖x‖ ^ 2
  have hF_dom : ∀ η ∈ beamDomain P, LHS η = RHS η := fun η hη ↦
    dampedBeamSemigroup_energy_identity_domain P hη hT
  have hLHS_cont : Continuous LHS := by
    have h1 : Continuous fun x : BeamStateSpace P ↦ ‖S.realOperator T x‖ ^ 2 :=
      ((S.realOperator T).continuous.norm).pow 2
    have h2 : Continuous fun x : BeamStateSpace P ↦
        ∫ s in (0 : ℝ)..T, (-⟪beamFeedbackCLM P (S.realOperator s x), S.realOperator s x⟫_ℝ) := by
      rw [continuous_iff_seqContinuous]
      intro u x hu
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hu 1 zero_lt_one)
      let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
        fun n ↦ ‖u n‖
      let M : ℝ := max B (‖x‖ + 1)
      have hM : 0 ≤ M := le_trans (norm_nonneg x) (le_trans (by linarith) (le_max_right _ _))
      have huM : ∀ n : ℕ, ‖u n‖ ≤ M := by
        intro n
        by_cases hn : n ≤ N
        · exact (Finset.le_sup' (fun m ↦ ‖u m‖)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_left _ _)
        · have hdist := hN n (Nat.le_of_not_ge hn)
          rw [dist_eq_norm] at hdist
          have htri : ‖u n‖ ≤ ‖x‖ + 1 := by
            calc ‖u n‖ = ‖(u n - x) + x‖ := by abel_nf
              _ ≤ ‖u n - x‖ + ‖x‖ := norm_add_le _ _
              _ ≤ 1 + ‖x‖ := by gcongr
              _ = ‖x‖ + 1 := add_comm _ _
          exact htri.trans (le_max_right _ _)
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ ‖beamFeedbackCLM P‖ * M ^ 2) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun n ↦ ?_
        have hcont_n : Continuous fun s : ℝ ↦
            -⟪beamFeedbackCLM P (S.realOperator s (u n)), S.realOperator s (u n)⟫_ℝ :=
          (((beamFeedbackCLM P).continuous.comp (S.continuous_realOperator_apply (u n))).inner
            (S.continuous_realOperator_apply (u n))).neg
        exact hcont_n.aestronglyMeasurable
      · refine Eventually.of_forall fun n ↦ ae_of_all _ fun s _ ↦ ?_
        have hcontr : ‖S.realOperator s (u n)‖ ≤ ‖u n‖ := by
          calc ‖S.realOperator s (u n)‖ ≤ ‖S.realOperator s‖ * ‖u n‖ :=
                (S.realOperator s).le_opNorm _
            _ ≤ 1 * ‖u n‖ := mul_le_mul_of_nonneg_right
                ((dampedBeamSemigroup P).contracting_real s) (norm_nonneg _)
            _ = ‖u n‖ := one_mul _
        have hsq : ‖S.realOperator s (u n)‖ ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hcontr.trans (huM n)) 2
        rw [Real.norm_eq_abs, abs_of_nonneg (neg_inner_beamFeedbackCLM_nonneg P _)]
        calc -⟪beamFeedbackCLM P (S.realOperator s (u n)), S.realOperator s (u n)⟫_ℝ
            ≤ ‖-⟪beamFeedbackCLM P (S.realOperator s (u n)), S.realOperator s (u n)⟫_ℝ‖ :=
              Real.le_norm_self _
          _ = ‖⟪beamFeedbackCLM P (S.realOperator s (u n)), S.realOperator s (u n)⟫_ℝ‖ :=
              norm_neg _
          _ ≤ ‖beamFeedbackCLM P (S.realOperator s (u n))‖ * ‖S.realOperator s (u n)‖ :=
              norm_inner_le_norm _ _
          _ ≤ (‖beamFeedbackCLM P‖ * ‖S.realOperator s (u n)‖) * ‖S.realOperator s (u n)‖ :=
              mul_le_mul_of_nonneg_right ((beamFeedbackCLM P).le_opNorm _) (norm_nonneg _)
          _ = ‖beamFeedbackCLM P‖ * ‖S.realOperator s (u n)‖ ^ 2 := by ring
          _ ≤ ‖beamFeedbackCLM P‖ * M ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
      · refine ae_of_all _ fun s _ ↦ ?_
        have hlim : Tendsto (fun n : ℕ ↦ S.realOperator s (u n)) atTop (𝓝 (S.realOperator s x)) :=
          (S.realOperator s).continuous.continuousAt.tendsto.comp hu
        exact (((beamFeedbackCLM P).continuous.continuousAt.tendsto.comp hlim).inner hlim).neg
    exact Continuous.add h1 (Continuous.mul continuous_const h2)
  have hRHS_cont : Continuous RHS := continuous_norm.pow 2
  have hcl_eq : (beamDomain P : Set (BeamStateSpace P)) ⊆ {x | LHS x = RHS x} :=
    fun η hη ↦ hF_dom η hη
  have hsub := closure_minimal hcl_eq (isClosed_eq hLHS_cont hRHS_cont)
  rw [(dense_beamDomain P).closure_eq] at hsub
  exact hsub (Set.mem_univ ξ₀)

/-- Norm nonincrease along closed-loop trajectories `t ↦ \tilde{S}(t) ξ₀`. -/
theorem norm_dampedBeamSemigroup_realOperator_antitone (ξ₀ : BeamStateSpace P)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖(dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t ξ₀‖ ≤
      ‖(dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator s ξ₀‖ := by
  let S := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
  have hsub : 0 ≤ t - s := sub_nonneg.mpr hst
  have hadd : t = (t - s) + s := (sub_add_cancel t s).symm
  rw [hadd, S.realOperator_add_apply (t - s) s hsub hs]
  calc ‖S.realOperator (t - s) (S.realOperator s ξ₀)‖
      ≤ ‖S.realOperator (t - s)‖ * ‖S.realOperator s ξ₀‖ := (S.realOperator _).le_opNorm _
    _ ≤ 1 * ‖S.realOperator s ξ₀‖ :=
        mul_le_mul_of_nonneg_right ((dampedBeamSemigroup P).contracting_real _) (norm_nonneg _)
    _ = ‖S.realOperator s ξ₀‖ := one_mul _

end EnergyDissipation

/-! ### Section 2: Precompact-Semigroup LaSalle Invariance Principle -/

section LaSalleInvariance

variable {k : ℕ} (P : BeamShaker k)

/-- The `ω`-limit set `ω(ξ₀)` of the closed-loop trajectory `t ↦ \tilde{S}(t) ξ₀` as `t → ∞`. -/
def dampedBeamOmegaLimit (ξ₀ : BeamStateSpace P) : Set (BeamStateSpace P) :=
  omegaLimit Filter.atTop
    (fun t : ℝ ↦ (dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t) {ξ₀}

/-- Sequential characterization of `ζ ∈ dampedBeamOmegaLimit P ξ₀`. -/
theorem mem_dampedBeamOmegaLimit_iff (ξ₀ ζ : BeamStateSpace P) :
    ζ ∈ dampedBeamOmegaLimit P ξ₀ ↔
      ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧ (∀ n : ℕ, 0 ≤ u n) ∧
        Tendsto (fun n : ℕ ↦
          (dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator (u n) ξ₀)
          atTop (𝓝 ζ) := by
  let S := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
  dsimp only [dampedBeamOmegaLimit]
  rw [mem_omegaLimit_singleton_iff_mapClusterPt]
  constructor
  · intro hcl
    have hfreq : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧
        S.realOperator t ξ₀ ∈ Metric.ball ζ (1 / ((n : ℝ) + 1)) := by
      intro n
      have h1 := (mapClusterPt_iff_frequently.mp hcl)
        (Metric.ball ζ (1 / ((n : ℝ) + 1))) (Metric.ball_mem_nhds ζ (by positivity))
      obtain ⟨t, ht1, ht2⟩ := (h1.and_eventually (eventually_ge_atTop (n : ℝ))).exists
      exact ⟨t, ht2, ht1⟩
    choose u hu_ge hu_ball using hfreq
    refine ⟨u, tendsto_atTop_mono hu_ge tendsto_natCast_atTop_atTop,
      fun n ↦ (Nat.cast_nonneg n).trans (hu_ge n), ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hpos]
      have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      nlinarith
    exact (Metric.mem_ball.mp (hu_ball n)).trans hlt
  · rintro ⟨u, hu_top, _, hu_lim⟩
    rw [mapClusterPt_iff_frequently]
    intro U hU
    rw [Filter.frequently_atTop]
    intro a
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((hu_lim.eventually hU).and (hu_top.eventually (eventually_ge_atTop a)))
    exact ⟨u N, (hN N le_rfl).2, (hN N le_rfl).1⟩

/-- Nonemptiness of the `ω`-limit set `dampedBeamOmegaLimit P ξ₀` by trajectory precompactness. -/
theorem dampedBeamOmegaLimit_nonempty (ξ₀ : BeamStateSpace P) :
    (dampedBeamOmegaLimit P ξ₀).Nonempty := by
  let S := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
  let K : Set (BeamStateSpace P) :=
    closure (Set.range fun t : ℝ≥0 ↦ dampedBeamSemigroup P t ξ₀)
  have hK : IsCompact K := precompact_dampedBeamSemigroup_orbit P ξ₀
  let f : ℕ → BeamStateSpace P := fun n ↦ S.realOperator (n : ℝ) ξ₀
  have hf_mem : ∀ n : ℕ, f n ∈ K := fun n ↦ by
    apply subset_closure
    let tn : ℝ≥0 := ⟨(n : ℝ), Nat.cast_nonneg n⟩
    refine ⟨tn, ?_⟩
    dsimp only [f]
    have hcoe : (dampedBeamSemigroup P tn) = S tn :=
      ((dampedBeamSemigroup P).toStronglyContinuousSemigroup_apply tn).symm
    rw [hcoe, ← S.realOperator_coe tn]
    rfl
  obtain ⟨ζ, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hf_mem
  refine ⟨ζ, (mem_dampedBeamOmegaLimit_iff P ξ₀ ζ).mpr ?_⟩
  exact ⟨fun n ↦ (φ n : ℝ), tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop,
    fun _ ↦ Nat.cast_nonneg _, hφ_lim⟩

/-- Positive invariance of `dampedBeamOmegaLimit P ξ₀` under `\tilde{S}(t)` for all `t ≥ 0`. -/
theorem dampedBeamOmegaLimit_invariant (ξ₀ : BeamStateSpace P) {ζ : BeamStateSpace P}
    (hζ : ζ ∈ dampedBeamOmegaLimit P ξ₀) {t : ℝ} (ht : 0 ≤ t) :
    (dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t ζ ∈
      dampedBeamOmegaLimit P ξ₀ := by
  obtain ⟨u, hu_top, hu_nn, hu_lim⟩ := (mem_dampedBeamOmegaLimit_iff P ξ₀ ζ).mp hζ
  rw [mem_dampedBeamOmegaLimit_iff]
  refine ⟨fun n ↦ u n + t, ?_, fun n ↦ add_nonneg (hu_nn n) ht, ?_⟩
  · exact Filter.tendsto_atTop_add_const_right atTop t hu_top
  · have heq : (fun n : ℕ ↦
        (dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator (u n + t) ξ₀) =
        fun n : ℕ ↦
          (dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t
            ((dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator (u n) ξ₀) := by
      funext n
      rw [add_comm (u n) t,
        (dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator_add_apply
          t (u n) ht (hu_nn n)]
    rw [heq]
    exact (((dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t).continuous.tendsto
      ζ).comp hu_lim

/-- All states in `dampedBeamOmegaLimit P ξ₀` share the same energy norm. -/
theorem norm_eq_of_mem_dampedBeamOmegaLimit (ξ₀ : BeamStateSpace P) {ζ₁ ζ₂ : BeamStateSpace P}
    (h₁ : ζ₁ ∈ dampedBeamOmegaLimit P ξ₀) (h₂ : ζ₂ ∈ dampedBeamOmegaLimit P ξ₀) :
    ‖ζ₁‖ = ‖ζ₂‖ := by
  let S := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
  let E : Set ℝ := (fun t : ℝ ↦ ‖S.realOperator t ξ₀‖) '' Set.Ici 0
  have hE_ne : E.Nonempty := ⟨‖S.realOperator 0 ξ₀‖, ⟨0, self_mem_Ici, rfl⟩⟩
  have hE_bdd : BddBelow E := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, _, rfl⟩
    exact norm_nonneg _
  let L : ℝ := sInf E
  have hnorm_eq : ∀ ζ ∈ dampedBeamOmegaLimit P ξ₀, ‖ζ‖ = L := by
    intro ζ hζ
    obtain ⟨u, hu_top, hu_nn, hu_lim⟩ := (mem_dampedBeamOmegaLimit_iff P ξ₀ ζ).mp hζ
    have hlim_norm : Tendsto (fun n : ℕ ↦ ‖S.realOperator (u n) ξ₀‖) atTop (𝓝 ‖ζ‖) :=
      hu_lim.norm
    have hge : L ≤ ‖ζ‖ :=
      ge_of_tendsto hlim_norm (Eventually.of_forall fun n ↦
        csInf_le hE_bdd (show ‖S.realOperator (u n) ξ₀‖ ∈ E from ⟨u n, hu_nn n, rfl⟩))
    have hle : ‖ζ‖ ≤ L := by
      refine le_csInf hE_ne ?_
      rintro _ ⟨s, hs, rfl⟩
      refine le_of_tendsto hlim_norm ?_
      exact (hu_top.eventually (eventually_ge_atTop s)).mono fun n hn ↦
        norm_dampedBeamSemigroup_realOperator_antitone P ξ₀ hs hn
    exact le_antisymm hle hge
  exact (hnorm_eq ζ₁ h₁).trans (hnorm_eq ζ₂ h₂).symm

/-- Every trajectory starting at `ζ ∈ dampedBeamOmegaLimit P ξ₀` lies in `ker K` for all
`t ≥ 0`. -/
theorem beamFeedbackCLM_eq_zero_of_mem_dampedBeamOmegaLimit (ξ₀ : BeamStateSpace P)
    {ζ : BeamStateSpace P} (hζ : ζ ∈ dampedBeamOmegaLimit P ξ₀) {t : ℝ} (ht : 0 ≤ t) :
    beamFeedbackCLM P
      ((dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t ζ) = 0 := by
  let S := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
  let T : ℝ := t + 1
  have hT : 0 ≤ T := by linarith
  have hζ0 : S.realOperator 0 ζ ∈ dampedBeamOmegaLimit P ξ₀ :=
    dampedBeamOmegaLimit_invariant P ξ₀ hζ le_rfl
  have hζT : S.realOperator T ζ ∈ dampedBeamOmegaLimit P ξ₀ :=
    dampedBeamOmegaLimit_invariant P ξ₀ hζ hT
  have hnorm_T : ‖S.realOperator T ζ‖ = ‖ζ‖ := by
    have h0 := S.realOperator_zero_apply ζ
    have heq := norm_eq_of_mem_dampedBeamOmegaLimit P ξ₀ hζT hζ0
    rwa [h0] at heq
  have henergy := dampedBeamSemigroup_energy_identity P ζ hT
  rw [hnorm_T] at henergy
  let g : ℝ → ℝ := fun s ↦ -⟪beamFeedbackCLM P (S.realOperator s ζ), S.realOperator s ζ⟫_ℝ
  have hint0 : ∫ s in (0 : ℝ)..T, g s = 0 := by
    change ∫ s in (0 : ℝ)..T, (-⟪beamFeedbackCLM P (S.realOperator s ζ), S.realOperator s ζ⟫_ℝ) = 0
    linarith
  have hg_cont : Continuous g :=
    (((beamFeedbackCLM P).continuous.comp (S.continuous_realOperator_apply ζ)).inner
      (S.continuous_realOperator_apply ζ)).neg
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦ neg_inner_beamFeedbackCLM_nonneg P _
  have hgt0 : g t = 0 := by
    by_contra hne
    have hpos : 0 < g t := lt_of_le_of_ne (hg_nn t) (Ne.symm hne)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
      (g t / 2) (half_pos hpos)
    let a : ℝ := max 0 (t - δ / 2)
    let b : ℝ := min T (t + δ / 2)
    have ha_nn : 0 ≤ a := le_max_left _ _
    have ha_le_t : a ≤ t := max_le ht (by linarith)
    have ht_lt_b : t < b := lt_min (by dsimp only [T]; linarith) (by linarith)
    have hab : a < b := lt_of_le_of_lt ha_le_t ht_lt_b
    have hb_le_T : b ≤ T := min_le_left _ _
    have hlow : ∀ s ∈ Icc a b, g t / 2 ≤ g s := by
      intro s hs
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        have ha1 : t - δ / 2 ≤ a := le_max_right _ _
        have hb1 : b ≤ t + δ / 2 := min_le_right _ _
        constructor <;> linarith [hs.1, hs.2]
      have h1 := hδ hdist
      rw [Real.dist_eq, abs_lt] at h1
      linarith [h1.1]
    have hsub_pos : 0 < ∫ s in a..b, g s := by
      have hconst_pos : 0 < ∫ _ in a..b, (g t / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        exact mul_pos (sub_pos.mpr hab) (half_pos hpos)
      exact lt_of_lt_of_le hconst_pos (intervalIntegral.integral_mono_on hab.le
        intervalIntegrable_const (hg_cont.intervalIntegrable a b) hlow)
    have h0a : 0 ≤ ∫ s in (0 : ℝ)..a, g s :=
      intervalIntegral.integral_nonneg ha_nn fun s _ ↦ hg_nn s
    have hbT : 0 ≤ ∫ s in b..T, g s :=
      intervalIntegral.integral_nonneg hb_le_T fun s _ ↦ hg_nn s
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 a) (hg_cont.intervalIntegrable (μ := volume) a b)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) 0 b) (hg_cont.intervalIntegrable (μ := volume) b T)
    linarith
  exact beamFeedbackCLM_eq_zero_of_inner_eq_zero P (neg_eq_zero.mp hgt0)

/-- On `dampedBeamOmegaLimit P ξ₀`, the closed-loop semigroup `\tilde{S}(t)` coincides with the
undamped open-loop semigroup `S(t)` for all `t ≥ 0`. -/
theorem dampedBeamSemigroup_eq_undamped_of_mem_dampedBeamOmegaLimit (ξ₀ : BeamStateSpace P)
    {ζ : BeamStateSpace P} (hζ : ζ ∈ dampedBeamOmegaLimit P ξ₀) {t : ℝ} (ht : 0 ≤ t) :
    (dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t ζ =
      (undampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t ζ := by
  let S_d := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
  let S_u := (undampedBeamSemigroup P).toStronglyContinuousSemigroup
  have hgen : S_d.generator =
      (beamFeedbackCLM P : BeamStateSpace P →ₗ[ℝ] BeamStateSpace P) +ᵥ S_u.generator := by
    rw [dampedBeamSemigroup_generator, undampedBeamSemigroup_generator]
    refine LinearPMap.ext ((dampedBeamOp_domain P).trans (undampedBeamOp_domain P).symm)
      fun x y _ ↦ ?_
    rw [dampedBeamOp_apply, LinearPMap.vadd_apply]
    rfl
  rw [S_u.realOperator_eq_duhamel_of_generator_eq_vadd hgen ζ ht,
    S_u.duhamel_apply]
  have hint : ∫ s in Ioc (0 : ℝ) t,
      S_u.realOperator (t - s) (beamFeedbackCLM P (S_d.realOperator s ζ)) = 0 := by
    have hcongr : EqOn
        (fun s : ℝ ↦ S_u.realOperator (t - s) (beamFeedbackCLM P (S_d.realOperator s ζ)))
        (fun _ ↦ 0) (Ioc 0 t) := by
      intro s hs
      have hK := beamFeedbackCLM_eq_zero_of_mem_dampedBeamOmegaLimit P ξ₀ hζ hs.1.le
      dsimp only [S_d]
      rw [hK, map_zero]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, MeasureTheory.integral_zero]
  rw [hint, add_zero]

/-- If `dampedBeamOmegaLimit P ξ₀ ⊆ {0}`, then `\tilde{S}(t) ξ₀ → 0` as `t → ∞`. -/
theorem tendsto_dampedBeamSemigroup_zero_of_omegaLimit_subset_zero (ξ₀ : BeamStateSpace P)
    (hsub : dampedBeamOmegaLimit P ξ₀ ⊆ {0}) :
    Tendsto (fun t : ℝ ↦
      (dampedBeamSemigroup P).toStronglyContinuousSemigroup.realOperator t ξ₀)
      atTop (𝓝 0) := by
  let S := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ ε ≤ dist (S.realOperator t ξ₀) 0 := by
    intro n
    obtain ⟨t, ht1, ht2⟩ := (hnot.and_eventually (eventually_ge_atTop (n : ℝ))).exists
    exact ⟨t, ht2, not_lt.mp ht1⟩
  choose u hu_ge hu_dist using hfreq
  let K : Set (BeamStateSpace P) :=
    closure (Set.range fun t : ℝ≥0 ↦ dampedBeamSemigroup P t ξ₀)
  have hK : IsCompact K := precompact_dampedBeamSemigroup_orbit P ξ₀
  have hmemK : ∀ n : ℕ, S.realOperator (u n) ξ₀ ∈ K := fun n ↦ by
    apply subset_closure
    let tn : ℝ≥0 := ⟨u n, (Nat.cast_nonneg n).trans (hu_ge n)⟩
    refine ⟨tn, ?_⟩
    dsimp only
    have hcoe : (dampedBeamSemigroup P tn) = S tn :=
      ((dampedBeamSemigroup P).toStronglyContinuousSemigroup_apply tn).symm
    rw [hcoe, ← S.realOperator_coe tn]
    rfl
  obtain ⟨ζ, _, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hmemK
  have hζ_mem : ζ ∈ dampedBeamOmegaLimit P ξ₀ := by
    rw [mem_dampedBeamOmegaLimit_iff]
    exact ⟨u ∘ φ, (tendsto_atTop_mono hu_ge tendsto_natCast_atTop_atTop).comp
        hφ_mono.tendsto_atTop,
      fun n ↦ (Nat.cast_nonneg (φ n)).trans (hu_ge (φ n)), hφ_lim⟩
  have hζ0 : ζ = 0 := Set.mem_singleton_iff.mp (hsub hζ_mem)
  have hdist_lim : Tendsto (fun n : ℕ ↦ dist (S.realOperator (u (φ n)) ξ₀) 0) atTop (𝓝 0) := by
    have h1 := hφ_lim.dist (tendsto_const_nhds (x := (0 : BeamStateSpace P)))
    rwa [hζ0, dist_self] at h1
  have hge_eps : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun n ↦ hu_dist (φ n))
  linarith

end LaSalleInvariance

end

end Papers.arxiv_2105_08439

end
