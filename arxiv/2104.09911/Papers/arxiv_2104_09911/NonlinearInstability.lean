/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09911.LinearGrowth

import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation

/-!
# Nonlinear Orbital Instability Bootstrap on Full and Symmetric Energy Spaces

Formalization of the nonlinear orbital instability bootstrap (`\cite{HPW82}`, `\cite{AngNat16}`,
`\cite{ALN08}`) on both `H¹(Y) × L²(Y)` and the closed permutation-symmetric invariant subspace
`R = (C₁ ∩ H¹(Y)) × C₁` from Angulo Pava & Plaza (`arXiv:2104.09911`):

* `perturbed_nonlinear_instability_of_morseIndex_one` & `nonlinear_instability_of_morseIndex_one`
  (full energy space);
* `perturbed_nonlinear_instability_of_symmetric` & `nonlinear_instability_of_symmetric`
  (symmetric subspace `R`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti.Semigroups
open scoped ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p Wkp)
open TauCeti.W1p (halfLineEval)
open TauCeti.Wkp (halfLineH2Val)

private lemma ae_hl_ni {P : ℝ → Prop} :
    (∀ᵐ x ∂volume.restrict (TauCeti.W1p.halfLineOpens : Set ℝ), P x) ↔
      (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P x) := by rw [TauCeti.W1p.coe_halfLineOpens]

private lemma linearPMap_congr_apply_ni {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q : E →ₗ.[ℝ] E} (h : P = Q) {z : E} (hz₁ : z ∈ P.domain) (hz₂ : z ∈ Q.domain) :
    P ⟨z, hz₁⟩ = Q ⟨z, hz₂⟩ := by subst h; rfl

private lemma perturbed_eq_add_potential (c : Fin 3 → ℝ) (lam : ℝ) (φ : Fin 3 → ℝ → ℝ)
    (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)))
    (S_free : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hS_free : S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam)) :
    let V : Fin 3 → ℝ → ℝ := fun j x ↦ Real.cos (φ j x)
    let hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)) :=
      fun j ↦ (Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
    let hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C :=
      fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩
    ∃ S_lin : StronglyContinuousSemigroup TricrystalEnergySpace,
      S_lin.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb) ∧
      S_lin.generator = (hamiltonianPotentialCLM V hVm hVb).toLinearMap +ᵥ S_free.generator := by
  let V : Fin 3 → ℝ → ℝ := fun j x ↦ Real.cos (φ j x)
  let hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)) :=
    fun j ↦ (Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
  let hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C :=
    fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩
  obtain ⟨om, M, hb⟩ := S_free.existsGrowthBound
  obtain ⟨S_lin, hS_gen, _⟩ :=
    S_free.exists_generator_eq_vadd hb (hamiltonianPotentialCLM V hVm hVb)
  refine ⟨S_lin, ?_, hS_gen⟩
  rw [hS_gen, hS_free, ← hamiltonianGenerator_schrodinger_eq_vadd]

private lemma isSemilinearMildSolutionOn_lift_subspace {W : Submodule ℝ TricrystalEnergySpace}
    (hWc : IsClosed (W : Set TricrystalEnergySpace))
    {S : StronglyContinuousSemigroup TricrystalEnergySpace}
    (hinv : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) {R : TricrystalEnergySpace → TricrystalEnergySpace}
    (hR_cont : Continuous R) (hRW : ∀ w ∈ W, R w ∈ W) {z₀ : W} {T : ℝ} {z : ℝ → W}
    (hz : FractionalEvolution.IsSemilinearMildSolutionOn (S.restrict W hinv)
      (fun w : W ↦ ⟨R (w : TricrystalEnergySpace), hRW (w : TricrystalEnergySpace) w.2⟩) z₀ T z) :
    FractionalEvolution.IsSemilinearMildSolutionOn S R (z₀ : TricrystalEnergySpace) T
      (fun t ↦ (z t : TricrystalEnergySpace)) := by
  have : CompleteSpace W := hWc.completeSpace_coe
  let R_W : W → W := fun w ↦ ⟨R w, hRW w w.2⟩
  have hRW_cont : Continuous R_W := (hR_cont.comp W.subtypeL.continuous).subtype_mk _
  rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
  refine ⟨W.subtypeL.continuous.comp_continuousOn hz.continuousOn, fun t ht ↦ ?_⟩
  have hmild := hz.eq_integral ht
  have hcont : ContinuousOn (fun s ↦ (S.restrict W hinv).realOperator (t - s) (R_W (z s)))
      (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact (S.restrict W hinv).continuousOn_realOperator_apply
      (continuous_const.sub continuous_id).continuousOn
      ((hRW_cont.comp_continuousOn hz.continuousOn).mono (Icc_subset_Icc_right ht.2))
  have hint_eq : W.subtypeL (∫ s in (0 : ℝ)..t,
      (S.restrict W hinv).realOperator (t - s) (R_W (z s))) =
      ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (R (z s : TricrystalEnergySpace)) := by
    rw [← W.subtypeL.intervalIntegral_comp_comm hcont.intervalIntegrable]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (((S.restrict W hinv).realOperator (t - s) (R_W (z s)) : W) : TricrystalEnergySpace) = _
    rw [S.coe_restrict_realOperator_apply]
  have hS0 : (((S.restrict W hinv).realOperator t z₀ : W) : TricrystalEnergySpace) =
      S.realOperator t (z₀ : TricrystalEnergySpace) :=
    S.coe_restrict_realOperator_apply W hinv t z₀
  calc (z t : TricrystalEnergySpace)
      = W.subtypeL (z t) := rfl
    _ = W.subtypeL ((S.restrict W hinv).realOperator t z₀ +
          ∫ s in (0 : ℝ)..t, (S.restrict W hinv).realOperator (t - s) (R_W (z s))) := by
          rw [hmild]
    _ = S.realOperator t (z₀ : TricrystalEnergySpace) +
          ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (R (z s : TricrystalEnergySpace)) := by
          rw [map_add, hint_eq]; exact congrArg (· + _) hS0

private lemma domain_le_range_H1 (c : Fin 3 → ℝ) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    (tricrystalSchrodingerOp c lam V hVm hVb).domain ≤
      LinearMap.range tricrystalH1ToL2CLM.toLinearMap := by
  intro y hy
  obtain ⟨uH2, _, hu_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam y).mp
    (tricrystalSchrodingerOp_domain c lam V hVm hVb ▸ hy)
  exact ⟨tricrystalH2ToH1CLM uH2, by rw [ContinuousLinearMap.coe_coe, tricrystalH1ToL2CLM_H2ToH1,
    hu_eq]⟩

private lemma remainder_lip_and_cont (φ : Fin 3 → ℝ → ℝ)
    (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)))
    (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    let B := hamiltonianPotentialCLM V hVm hVb
    let R : TricrystalEnergySpace → TricrystalEnergySpace :=
      fun z ↦ perturbedSineGordonNonlinearity φ hφ z - B z
    (∀ x y : TricrystalEnergySpace, ‖R x - R y‖ ≤ (1 + ‖B‖) * ‖x - y‖) ∧ Continuous R := by
  intro B R
  have hlip : ∀ x y : TricrystalEnergySpace, ‖R x - R y‖ ≤ (1 + ‖B‖) * ‖x - y‖ := fun x y ↦ by
    have h1 := perturbedSineGordonNonlinearity_lipschitz φ hφ x y
    have h2 : ‖B x - B y‖ ≤ ‖B‖ * ‖x - y‖ := by rw [← map_sub]; exact B.le_opNorm _
    calc ‖R x - R y‖
        = ‖(perturbedSineGordonNonlinearity φ hφ x - perturbedSineGordonNonlinearity φ hφ y) -
            (B x - B y)‖ := by dsimp only [R]; rw [sub_sub_sub_comm]
      _ ≤ ‖perturbedSineGordonNonlinearity φ hφ x - perturbedSineGordonNonlinearity φ hφ y‖ +
            ‖B x - B y‖ := norm_sub_le _ _
      _ ≤ 1 * ‖x - y‖ + ‖B‖ * ‖x - y‖ := add_le_add h1 h2
      _ = (1 + ‖B‖) * ‖x - y‖ := by ring
  refine ⟨hlip, (LipschitzWith.of_dist_le_mul (K := ⟨1 + ‖B‖, by positivity⟩) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hlip x y).continuous⟩

/-- **Nonlinear orbital instability (perturbed system, full energy space)**: if `L = T_λ + cos(φ)`
has Morse index `1` with `σ(L) ⊆ {λ₀} ∪ [r₀, ∞)` (`λ₀ < 0 < r₀`), then `φ` is nonlinearly
orbitally unstable in `H¹(Y) × L²(Y)`. -/
theorem perturbed_nonlinear_instability_of_morseIndex_one (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    {lam : ℝ} (hlam : lam ≠ 0) (φ : Fin 3 → ℝ → ℝ)
    (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)))
    (hSA : IsSelfAdjoint (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
      (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
      (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).complexifyL2)
    (hmorse : HasMorseIndex (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
      (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
      (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).complexifyL2 hSA 1)
    {lam₀ r₀ : ℝ} (hlam₀ : lam₀ < 0) (hr₀ : 0 < r₀)
    (hmem : (lam₀ : ℂ) ∈ (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
      (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
      (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).complexifyL2.spectrum)
    (hsub : (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
      (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
      (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).complexifyL2.spectrum ⊆
        {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀)
    (S_free : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hS_free : S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam)) :
    IsPerturbedNonlinearlyUnstable S_free φ hφ := by
  let V : Fin 3 → ℝ → ℝ := fun j x ↦ Real.cos (φ j x)
  let hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)) :=
    fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j)
  let hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C :=
    fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩
  obtain ⟨S_lin, hS_lin, hS_vadd⟩ := perturbed_eq_add_potential c lam φ hφ S_free hS_free
  have hdom := domain_le_range_H1 c lam V hVm hVb
  obtain ⟨M₀, hM₀, hbd⟩ := linearized_semigroup_growth_bound c hc hlam V hVm hVb hdom
    hSA hmorse hlam₀ hr₀ hmem hsub S_lin hS_lin
  obtain ⟨hμ, Ψpos, _, _, _, hΨpos_ne, _, _, _, hOrb, _, _⟩ :=
    linear_instability_criterion _ hdom S_lin hS_lin hSA hmorse hlam₀ hr₀ hmem hsub
  let B := hamiltonianPotentialCLM V hVm hVb
  let R : TricrystalEnergySpace → TricrystalEnergySpace :=
    fun z ↦ perturbedSineGordonNonlinearity φ hφ z - B z
  obtain ⟨hRlip, hRcont⟩ := remainder_lip_and_cont φ hφ V hVm hVb
  obtain ⟨ε, hε, hinst⟩ := hpw82_nonlinear_instability_of_duhamel_sq S_lin
    (by positivity : (0 : ℝ) ≤ 1 + ‖B‖) hRlip (by positivity : (0 : ℝ) ≤ 1 / 2)
    (perturbedSineGordonNonlinearity_taylor_sq φ hφ hVm hVb) hμ hM₀ hbd hΨpos_ne hOrb
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨z₀, T, hT, t₀, ht₀, z, hz₀, hzmild, hzeps⟩ := hinst δ hδ
  have hlift := isSemilinearMildSolutionOn_of_generator_eq_vadd hS_vadd hRcont hT.le hzmild
  have hF_eq : (fun w ↦ B w + R w) = perturbedSineGordonNonlinearity φ hφ := by
    ext1 w; dsimp only [R]; exact add_sub_cancel _ _
  rw [hF_eq] at hlift
  exact ⟨z₀, T, hT, t₀, ht₀, z, hz₀, hlift, hzeps⟩

private lemma aestronglyMeasurable_halfLineH2Val_vec (ΥH2 : TricrystalH2) (j : Fin 3) :
    AEStronglyMeasurable (fun x ↦ halfLineH2Val (ΥH2 j) x) (volume.restrict (Ioi 0)) := by
  have h1 : AEStronglyMeasurable (TauCeti.Wkp.value 2 (ΥH2 j) : ℝ → ℝ)
      (volume.restrict (Ioi 0)) := by
    rw [← TauCeti.W1p.coe_halfLineOpens]; exact Lp.aestronglyMeasurable _
  exact h1.congr (TauCeti.Wkp.value_ae_eq_halfLineH2Val (ΥH2 j))

/-- Measurability of the cosine potential generated by an `H²` profile. -/
theorem aestronglyMeasurable_cos_halfLineH2Val (ΥH2 : TricrystalH2) (j : Fin 3) :
    AEStronglyMeasurable (fun x ↦ Real.cos (halfLineH2Val (ΥH2 j) x))
      (volume.restrict (Ioi 0)) :=
  Real.continuous_cos.comp_aestronglyMeasurable (aestronglyMeasurable_halfLineH2Val_vec ΥH2 j)

private lemma equilibrium_generator_add_sineGordon_eq_zero (c : Fin 3 → ℝ) (lam : ℝ)
    (ΥH2 : TricrystalH2)
    (hΥ_dom : tricrystalH2ToL2CLM ΥH2 ∈ (tricrystalLaplacianExt c lam).domain)
    (hstat : ∀ j : Fin 3,
      (tricrystalSecondDerivCLM c ΥH2 j : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ -Real.sin (halfLineH2Val (ΥH2 j) x))
    {S_free : StronglyContinuousSemigroup TricrystalEnergySpace}
    (hS_free : S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam)) :
    let Υ : TricrystalEnergySpace := WithLp.toLp 2 (tricrystalH2ToH1CLM ΥH2, 0)
    ∃ hΥ : Υ ∈ S_free.generator.domain,
      S_free.generator ⟨Υ, hΥ⟩ + sineGordonNonlinearity Υ = 0 := by
  let Υ : TricrystalEnergySpace := WithLp.toLp 2 (tricrystalH2ToH1CLM ΥH2, 0)
  have hΥ_ham : Υ ∈ (hamiltonianGenerator (tricrystalLaplacianExt c lam)).domain := by
    rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff]
    exact ⟨tricrystalH1ToL2CLM_H2ToH1 ΥH2 ▸ hΥ_dom, ⟨0, map_zero _⟩⟩
  have hΥ_gen : Υ ∈ S_free.generator.domain := hS_free ▸ hΥ_ham
  refine ⟨hΥ_gen, ?_⟩
  rw [linearPMap_congr_apply_ni hS_free hΥ_gen hΥ_ham]
  have hΥ_eq : Υ = WithLp.toLp 2 (tricrystalH2ToH1CLM ΥH2, tricrystalH1ToL2CLM 0) :=
    WithLp.ofLp_injective 2 (Prod.ext rfl (map_zero _).symm)
  have hΥ_ham' := hΥ_eq ▸ hΥ_ham
  have h1 : tricrystalH1ToL2CLM (tricrystalH2ToH1CLM ΥH2) ∈
      (tricrystalLaplacianExt c lam).domain :=
    tricrystalH1ToL2CLM_H2ToH1 ΥH2 ▸ hΥ_dom
  rw [congrArg (hamiltonianGenerator (tricrystalLaplacianExt c lam))
      (Subtype.ext hΥ_eq :
        (⟨Υ, hΥ_ham⟩ : (hamiltonianGenerator (tricrystalLaplacianExt c lam)).domain) =
          ⟨_, hΥ_ham'⟩),
    hamiltonianGenerator_apply h1 hΥ_ham',
    show (⟨tricrystalH1ToL2CLM (tricrystalH2ToH1CLM ΥH2), h1⟩ :
        (tricrystalLaplacianExt c lam).domain) = ⟨tricrystalH2ToL2CLM ΥH2, hΥ_dom⟩ from
      Subtype.ext (tricrystalH1ToL2CLM_H2ToH1 ΥH2),
    tricrystalLaplacianExt_apply hΥ_dom]
  apply WithLp.ofLp_injective 2
  refine Prod.ext (by change (0 + (sineGordonNonlinearity Υ).ofLp.1) = 0; rw [zero_add,
    sineGordonNonlinearity_fst]) ?_
  change -(tricrystalSecondDerivCLM c ΥH2) + (sineGordonNonlinearity Υ).ofLp.2 = 0
  ext j : 1; simp only [PiLp.zero_apply]; apply Lp.ext
  have hval_ae : halfLineEval (tricrystalH2ToH1CLM ΥH2 j) = halfLineH2Val (ΥH2 j) := by
    ext x; rw [tricrystalH2ToH1CLM_apply, TauCeti.Wkp.halfLineH2Val_def]
  filter_upwards [Lp.coeFn_add (-(tricrystalSecondDerivCLM c ΥH2 j))
      ((sineGordonNonlinearity Υ).ofLp.2 j),
    Lp.coeFn_neg (tricrystalSecondDerivCLM c ΥH2 j),
    ae_hl_ni.mpr (hstat j), ae_hl_ni.mpr (sineGordonNonlinearity_snd_ae Υ j),
    Lp.coeFn_zero ℝ 2 (volume.restrict (TauCeti.W1p.halfLineOpens : Set ℝ))]
      with x hadd hneg hst hsin hz
  change ((-(tricrystalSecondDerivCLM c ΥH2 j) +
      (sineGordonNonlinearity Υ).ofLp.2 j : HalfLineL2) : ℝ → ℝ) x = _
  rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hst, hsin, hz, Pi.zero_apply]
  change -(-Real.sin (halfLineH2Val (ΥH2 j) x)) + -Real.sin (halfLineEval (Υ.ofLp.1 j) x) = 0
  have hev : halfLineEval (Υ.ofLp.1 j) x = halfLineH2Val (ΥH2 j) x := congrFun hval_ae x
  rw [hev]; ring

private lemma sineGordon_shift_eq_perturbed (ΥH2 : TricrystalH2) (z : TricrystalEnergySpace) :
    let Υ : TricrystalEnergySpace := WithLp.toLp 2 (tricrystalH2ToH1CLM ΥH2, 0)
    sineGordonNonlinearity (Υ + z) - sineGordonNonlinearity Υ =
      perturbedSineGordonNonlinearity (fun j x ↦ halfLineH2Val (ΥH2 j) x)
        (aestronglyMeasurable_halfLineH2Val_vec ΥH2) z := by
  let Υ : TricrystalEnergySpace := WithLp.toLp 2 (tricrystalH2ToH1CLM ΥH2, 0)
  apply WithLp.ofLp_injective 2
  refine Prod.ext (by
    rw [WithLp.ofLp_sub, Prod.fst_sub, sineGordonNonlinearity_fst, sineGordonNonlinearity_fst,
      sub_self, perturbedSineGordonNonlinearity_fst]) ?_
  ext j : 1
  rw [WithLp.ofLp_sub, Prod.snd_sub, PiLp.sub_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub ((sineGordonNonlinearity (Υ + z)).ofLp.2 j)
      ((sineGordonNonlinearity Υ).ofLp.2 j),
    ae_hl_ni.mpr (sineGordonNonlinearity_snd_ae (Υ + z) j),
    ae_hl_ni.mpr (sineGordonNonlinearity_snd_ae Υ j),
    ae_hl_ni.mpr (perturbedSineGordonNonlinearity_snd_ae (fun j x ↦ halfLineH2Val (ΥH2 j) x)
      (aestronglyMeasurable_halfLineH2Val_vec ΥH2) z j)] with x hsub hs1 hs2 hp
  change ((sineGordonNonlinearity (Υ + z)).ofLp.2 j - (sineGordonNonlinearity Υ).ofLp.2 j :
    HalfLineL2) x = _
  rw [hsub, Pi.sub_apply, hs1, hs2, hp]
  have h2 : halfLineEval (Υ.ofLp.1 j) x = halfLineH2Val (ΥH2 j) x := by
    change halfLineEval (tricrystalH2ToH1CLM ΥH2 j) x = _
    rw [tricrystalH2ToH1CLM_apply, TauCeti.Wkp.halfLineH2Val_def]
  have h1 : halfLineEval ((Υ + z).ofLp.1 j) x =
      halfLineH2Val (ΥH2 j) x + halfLineEval (z.ofLp.1 j) x := by
    change halfLineEval (Υ.ofLp.1 j + z.ofLp.1 j) x = _
    rw [W1p.halfLineEval_add, h2]
  rw [h1, h2, add_comm (halfLineH2Val (ΥH2 j) x) (halfLineEval (z.ofLp.1 j) x)]; ring

private lemma nonlinear_instability_of_perturbed_eq (c : Fin 3 → ℝ) (lam : ℝ) (ΥH2 : TricrystalH2)
    (hΥ_dom : tricrystalH2ToL2CLM ΥH2 ∈ (tricrystalLaplacianExt c lam).domain)
    (hstat : ∀ j : Fin 3,
      (tricrystalSecondDerivCLM c ΥH2 j : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ -Real.sin (halfLineH2Val (ΥH2 j) x))
    {S_free : StronglyContinuousSemigroup TricrystalEnergySpace}
    (hS_free : S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam))
    (hinst_p : IsPerturbedNonlinearlyUnstable S_free
      (fun j x ↦ halfLineH2Val (ΥH2 j) x) (aestronglyMeasurable_halfLineH2Val_vec ΥH2)) :
    IsNonlinearlyUnstable S_free (WithLp.toLp 2 (tricrystalH2ToH1CLM ΥH2, 0)) := by
  let Υ : TricrystalEnergySpace := WithLp.toLp 2 (tricrystalH2ToH1CLM ΥH2, 0)
  let φ : Fin 3 → ℝ → ℝ := fun j x ↦ halfLineH2Val (ΥH2 j) x
  have hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)) :=
    aestronglyMeasurable_halfLineH2Val_vec ΥH2
  obtain ⟨hΥ_gen, hΥ_stat⟩ :=
    equilibrium_generator_add_sineGordon_eq_zero c lam ΥH2 hΥ_dom hstat hS_free
  obtain ⟨ε, hε, hinst⟩ := hinst_p
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨z₀, T, hT, t₀, ht₀, z, hz₀, hzmild, hzeps⟩ := hinst δ hδ
  have hF_eq : (fun w ↦ sineGordonNonlinearity (Υ + w) - sineGordonNonlinearity Υ) =
      perturbedSineGordonNonlinearity φ hφ := by
    ext1 w; exact sineGordon_shift_eq_perturbed ΥH2 w
  rw [← hF_eq] at hzmild
  have hF_cont : Continuous sineGordonNonlinearity :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one]
      exact sineGordonNonlinearity_lipschitz x y).continuous
  have hwmild := isSemilinearMildSolutionOn_add_equilibrium hF_cont hΥ_gen hΥ_stat hT.le hzmild
  refine ⟨Υ + z₀, T, hT, t₀, ht₀, fun t ↦ Υ + z t, ?_, hwmild, ?_⟩
  · simpa only [Υ, sub_add_cancel_left, norm_neg] using hz₀
  · simpa only [Υ, add_sub_cancel_left] using hzeps

/-- **Nonlinear orbital instability (stationary equilibrium `Υ ∈ H²`, full energy space)**:
every stationary solution `Υ = (ΥH2, 0)` of `-c_j² u_j'' + sin u_j = 0` in `D(T_λ)` whose
linearized operator has Morse index `1` with `σ(L) ⊆ {λ₀} ∪ [r₀, ∞)` (`λ₀ < 0 < r₀`) is
nonlinearly orbitally unstable in `H¹(Y) × L²(Y)`. -/
theorem nonlinear_instability_of_morseIndex_one (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    {lam : ℝ} (hlam : lam ≠ 0) (ΥH2 : TricrystalH2)
    (hΥ_dom : tricrystalH2ToL2CLM ΥH2 ∈ (tricrystalLaplacianExt c lam).domain)
    (hstat : ∀ j : Fin 3,
      (tricrystalSecondDerivCLM c ΥH2 j : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ -Real.sin (halfLineH2Val (ΥH2 j) x))
    (hSA : IsSelfAdjoint (tricrystalSchrodingerOp c lam
      (fun j x ↦ Real.cos (halfLineH2Val (ΥH2 j) x))
      (aestronglyMeasurable_cos_halfLineH2Val ΥH2)
      (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).complexifyL2)
    (hmorse : HasMorseIndex (tricrystalSchrodingerOp c lam
      (fun j x ↦ Real.cos (halfLineH2Val (ΥH2 j) x))
      (aestronglyMeasurable_cos_halfLineH2Val ΥH2)
      (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).complexifyL2 hSA 1)
    {lam₀ r₀ : ℝ} (hlam₀ : lam₀ < 0) (hr₀ : 0 < r₀)
    (hmem : (lam₀ : ℂ) ∈ (tricrystalSchrodingerOp c lam
      (fun j x ↦ Real.cos (halfLineH2Val (ΥH2 j) x))
      (aestronglyMeasurable_cos_halfLineH2Val ΥH2)
      (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).complexifyL2.spectrum)
    (hsub : (tricrystalSchrodingerOp c lam
      (fun j x ↦ Real.cos (halfLineH2Val (ΥH2 j) x))
      (aestronglyMeasurable_cos_halfLineH2Val ΥH2)
      (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).complexifyL2.spectrum ⊆
        {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀)
    (S_free : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hS_free : S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam)) :
    IsNonlinearlyUnstable S_free (WithLp.toLp 2 (tricrystalH2ToH1CLM ΥH2, 0)) :=
  nonlinear_instability_of_perturbed_eq c lam ΥH2 hΥ_dom hstat hS_free <|
    perturbed_nonlinear_instability_of_morseIndex_one c hc hlam
      (fun j x ↦ halfLineH2Val (ΥH2 j) x) (aestronglyMeasurable_halfLineH2Val_vec ΥH2)
      hSA hmorse hlam₀ hr₀ hmem hsub S_free hS_free

/-- **Nonlinear orbital instability (perturbed system, symmetric subspace `R`)**: when
`c₀ = c₁ = c₂`, `φ₀ = φ₁ = φ₂` a.e., and a symmetric reduction `L_sub` of `T_λ + cos(φ)`
satisfies Morse index `1` with `σ(L_sub) ⊆ {λ₀} ∪ [r₀, ∞)` (`λ₀ < 0 < r₀`), `φ` is nonlinearly
orbitally unstable in `H¹(Y) × L²(Y)` along orbits inside `R = (C₁ ∩ H¹(Y)) × C₁`. -/
theorem perturbed_nonlinear_instability_of_symmetric {H_sub : Type*} [NormedAddCommGroup H_sub]
    [InnerProductSpace ℝ H_sub] [CompleteSpace H_sub] (ι : H_sub →ₗᵢ[ℝ] TricrystalL2)
    (hι_rng : LinearMap.range ι.toLinearMap = symmetricL2Subspace)
    {c : Fin 3 → ℝ} (hc : ∀ j, c j ≠ 0) (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2)
    {lam : ℝ} (hlam : lam ≠ 0) (φ : Fin 3 → ℝ → ℝ)
    (hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)))
    (hφ₀₁ : φ 0 =ᵐ[volume.restrict (Ioi 0)] φ 1)
    (hφ₁₂ : φ 1 =ᵐ[volume.restrict (Ioi 0)] φ 2)
    (L_sub : H_sub →ₗ.[ℝ] H_sub)
    (hdom_sub : ∀ ψ : L_sub.domain, ∃ u : symmetricH1Subspace,
      tricrystalH1ToL2CLM (u : TricrystalH1) = ι (ψ : H_sub))
    (hres : ∀ ψ : L_sub.domain, ∃ hL : ι (ψ : H_sub) ∈
        (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
          (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
          (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).domain,
      tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
        (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
        (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)
          ⟨ι (ψ : H_sub), hL⟩ = ι (L_sub ψ))
    (hdom_to_sub : ∀ u : symmetricH1Subspace,
      ∀ hu : tricrystalH1ToL2CLM (u : TricrystalH1) ∈
        (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
          (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
          (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).domain,
      ∃ x : L_sub.domain, ι (x : H_sub) = tricrystalH1ToL2CLM (u : TricrystalH1) ∧
        ι (L_sub x) = tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
          (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
          (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)
          ⟨tricrystalH1ToL2CLM (u : TricrystalH1), hu⟩)
    (hSA : IsSelfAdjoint L_sub.complexifyL2) (hmorse : HasMorseIndex L_sub.complexifyL2 hSA 1)
    {lam₀ r₀ : ℝ} (hlam₀ : lam₀ < 0) (hr₀ : 0 < r₀)
    (hmem : (lam₀ : ℂ) ∈ L_sub.complexifyL2.spectrum)
    (hsub : L_sub.complexifyL2.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀)
    (S_free : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hS_free : S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam)) :
    IsPerturbedNonlinearlyUnstable S_free φ hφ := by
  let V : Fin 3 → ℝ → ℝ := fun j x ↦ Real.cos (φ j x)
  let hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)) :=
    fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j)
  let hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C :=
    fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩
  have hV₀₁ : V 0 =ᵐ[volume.restrict (Ioi 0)] V 1 := hφ₀₁.fun_comp Real.cos
  have hV₁₂ : V 1 =ᵐ[volume.restrict (Ioi 0)] V 2 := hφ₁₂.fun_comp Real.cos
  obtain ⟨S_lin, hS_lin, hS_vadd⟩ := perturbed_eq_add_potential c lam φ hφ S_free hS_free
  have hinv : ∀ t : ℝ≥0, ∀ x ∈ symmetricEnergySubspace, S_lin t x ∈ symmetricEnergySubspace :=
    fun t x hx ↦ invariant_symmetricEnergySubspace_linearizedSemigroup hc₀₁ hc₁₂ lam hV₀₁ hV₁₂
      S_lin hS_lin t x hx
  obtain ⟨M₀, hM₀, hbd⟩ := symmetric_linearized_semigroup_growth_bound ι hι_rng c hc hlam V
    hVm hVb L_sub hdom_sub hres hdom_to_sub hSA hmorse hlam₀ hr₀ hmem hsub S_lin hS_lin hinv
  let L := tricrystalSchrodingerOp c lam V hVm hVb
  obtain ⟨ψ₀, hψ₀, hψ₀_norm, hLψ₀, _⟩ :=
    exists_eigenvector_of_morseIndex_one hSA hmorse hlam₀ hr₀ hmem hsub
  obtain ⟨u₀, hu₀⟩ := hdom_sub ⟨ψ₀, hψ₀⟩
  obtain ⟨hLu₀_dom, hLu₀⟩ := hres ⟨ψ₀, hψ₀⟩
  have hu₀_dom : tricrystalH1ToL2CLM (u₀ : TricrystalH1) ∈ L.domain := hu₀ ▸ hLu₀_dom
  have hL_eq : L ⟨tricrystalH1ToL2CLM (u₀ : TricrystalH1), hu₀_dom⟩ =
      lam₀ • tricrystalH1ToL2CLM (u₀ : TricrystalH1) := by
    have hs : (⟨tricrystalH1ToL2CLM (u₀ : TricrystalH1), hu₀_dom⟩ : L.domain) =
        ⟨ι ψ₀, hLu₀_dom⟩ := Subtype.ext hu₀
    rw [hs, hLu₀, hLψ₀, map_smul, hu₀]
  let μ := Real.sqrt (-lam₀)
  have hμ : 0 < μ := Real.sqrt_pos.mpr (neg_pos.mpr hlam₀)
  have hμ_sq : μ * μ = -lam₀ := Real.mul_self_sqrt (neg_pos.mpr hlam₀).le
  let Ψpos_amb : TricrystalEnergySpace :=
    WithLp.toLp 2 ((u₀ : TricrystalH1), tricrystalH1ToL2CLM (μ • (u₀ : TricrystalH1)))
  have hPos : Ψpos_amb ∈ (hamiltonianGenerator L).domain := by
    rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff]
    exact ⟨hu₀_dom, ⟨μ • (u₀ : TricrystalH1), rfl⟩⟩
  have heigPos : hamiltonianGenerator L ⟨Ψpos_amb, hPos⟩ = μ • Ψpos_amb := by
    rw [hamiltonianGenerator_apply hu₀_dom hPos, hL_eq]
    apply WithLp.ofLp_injective 2; refine Prod.ext rfl ?_
    change -(lam₀ • tricrystalH1ToL2CLM (u₀ : TricrystalH1)) =
      μ • tricrystalH1ToL2CLM (μ • (u₀ : TricrystalH1))
    rw [map_smul, smul_smul, hμ_sq, neg_smul]
  have hu₀_ne : (u₀ : TricrystalH1) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hu₀
    have hn : ‖ψ₀‖ = 0 := by rw [← ι.norm_map ψ₀, ← hu₀, norm_zero]
    linarith [hψ₀_norm]
  have hΨpos_W : Ψpos_amb ∈ symmetricEnergySubspace := by
    rw [mem_symmetricEnergySubspace_iff]
    refine ⟨u₀.2, ?_⟩
    rw [mem_symmetricL2Subspace_iff]
    have h1 := (mem_symmetricH1Subspace_iff _).mp u₀.2
    refine ⟨?_, ?_⟩ <;>
      change tricrystalH1ToL2CLM (μ • (u₀ : TricrystalH1)) _ =
        tricrystalH1ToL2CLM (μ • (u₀ : TricrystalH1)) _ <;>
      rw [map_smul, PiLp.smul_apply, PiLp.smul_apply, tricrystalH1ToL2CLM_apply,
        tricrystalH1ToL2CLM_apply]
    · rw [h1.1]
    · rw [h1.2]
  let Ψpos : symmetricEnergySubspace := ⟨Ψpos_amb, hΨpos_W⟩
  have hΨpos_ne : Ψpos ≠ 0 := fun h0 ↦ hu₀_ne <| by
    have := congrArg (fun z : symmetricEnergySubspace ↦ (z : TricrystalEnergySpace).ofLp.1) h0
    simpa [Ψpos, Ψpos_amb] using this
  have hOrb_amb : ∀ t : ℝ, 0 ≤ t →
      S_lin.realOperator t Ψpos_amb = Real.exp (μ * t) • Ψpos_amb := fun t ht ↦ by
    let ψ_t : ℝ → TricrystalEnergySpace := fun s ↦ Real.exp (μ * s) • Ψpos_amb
    have hcl : IsClassicalSolution S_lin.generator Ψpos_amb ψ_t := by
      rw [TauCeti.Semigroups.isClassicalSolution_iff]
      refine ⟨by simp [ψ_t], fun s ↦ (μ * Real.exp (μ * s)) • Ψpos_amb, ?_, fun s _ ↦ ?_⟩
      · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          μ).smul continuous_const).continuousOn
      · have hs_ham : ψ_t s ∈ (hamiltonianGenerator L).domain :=
          (hamiltonianGenerator L).domain.smul_mem _ hPos
        have hs_gen : ψ_t s ∈ S_lin.generator.domain := hS_lin ▸ hs_ham
        have hd : HasDerivAt ψ_t ((μ * Real.exp (μ * s)) • Ψpos_amb) s := by
          have h1 := ((hasDerivAt_id s).const_mul μ).exp
          exact (h1.congr_deriv (by simp [mul_comm])).smul_const _
        refine ⟨hs_gen, hd.hasDerivWithinAt, ?_⟩
        rw [linearPMap_congr_apply_ni hS_lin hs_gen hs_ham,
          show (⟨ψ_t s, hs_ham⟩ : (hamiltonianGenerator L).domain) =
            Real.exp (μ * s) • ⟨Ψpos_amb, hPos⟩ from rfl,
          (hamiltonianGenerator L).map_smul, heigPos, smul_smul, mul_comm]
    exact (hcl.eq_realOperator ht).symm
  have hOrb : ∀ t : ℝ, 0 ≤ t →
      (S_lin.restrict symmetricEnergySubspace hinv).realOperator t Ψpos =
        Real.exp (μ * t) • Ψpos := fun t ht ↦ Subtype.ext (by
    rw [S_lin.coe_restrict_realOperator_apply, hOrb_amb t ht]; rfl)
  let B := hamiltonianPotentialCLM V hVm hVb
  let R : TricrystalEnergySpace → TricrystalEnergySpace :=
    fun z ↦ perturbedSineGordonNonlinearity φ hφ z - B z
  have hRW : ∀ w ∈ symmetricEnergySubspace, R w ∈ symmetricEnergySubspace := fun w hw ↦ by
    have hw1 := (mem_symmetricH1Subspace_iff _).mp ((mem_symmetricEnergySubspace_iff _).mp hw).1
    have hF_sym : perturbedSineGordonNonlinearity φ hφ w ∈ symmetricEnergySubspace := by
      rw [mem_symmetricEnergySubspace_iff, mem_symmetricH1Subspace_iff,
        mem_symmetricL2Subspace_iff, perturbedSineGordonNonlinearity_fst]
      refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
      · apply Lp.ext
        filter_upwards [ae_hl_ni.mpr (perturbedSineGordonNonlinearity_snd_ae φ hφ w 0),
          ae_hl_ni.mpr (perturbedSineGordonNonlinearity_snd_ae φ hφ w 1),
          ae_hl_ni.mpr hφ₀₁] with x h0 h1 hf
        change ((perturbedSineGordonNonlinearity φ hφ w).ofLp.2 0 : ℝ → ℝ) x = _
        rw [h0, h1, hw1.1, hf]
      · apply Lp.ext
        filter_upwards [ae_hl_ni.mpr (perturbedSineGordonNonlinearity_snd_ae φ hφ w 1),
          ae_hl_ni.mpr (perturbedSineGordonNonlinearity_snd_ae φ hφ w 2),
          ae_hl_ni.mpr hφ₁₂] with x h1 h2 hf
        change ((perturbedSineGordonNonlinearity φ hφ w).ofLp.2 1 : ℝ → ℝ) x = _
        rw [h1, h2, hw1.2, hf]
    have hB_pair : ∀ {i j : Fin 3}, (w.ofLp.1 i = w.ofLp.1 j) →
        (V i =ᵐ[volume.restrict (Ioi 0)] V j) → (B w).ofLp.2 i = (B w).ofLp.2 j :=
      fun {i j} hwij hVij ↦ by
        rw [show (B w).ofLp.2 i = -(potentialCLM V hVm hVb (tricrystalH1ToL2CLM w.ofLp.1) i) by
              simp [B, hamiltonianPotentialCLM_apply],
            show (B w).ofLp.2 j = -(potentialCLM V hVm hVb (tricrystalH1ToL2CLM w.ofLp.1) j) by
              simp [B, hamiltonianPotentialCLM_apply]]
        apply Lp.ext
        filter_upwards [Lp.coeFn_neg (potentialCLM V hVm hVb (tricrystalH1ToL2CLM w.ofLp.1) i),
          Lp.coeFn_neg (potentialCLM V hVm hVb (tricrystalH1ToL2CLM w.ofLp.1) j),
          ae_hl_ni.mpr (potentialCLM_apply_ae V hVm hVb (tricrystalH1ToL2CLM w.ofLp.1) i),
          ae_hl_ni.mpr (potentialCLM_apply_ae V hVm hVb (tricrystalH1ToL2CLM w.ofLp.1) j),
          ae_hl_ni.mpr hVij] with x hni hnj hpi hpj hv
        change ((-potentialCLM V hVm hVb (tricrystalH1ToL2CLM w.ofLp.1) i : HalfLineL2) :
            ℝ → ℝ) x =
          ((-potentialCLM V hVm hVb (tricrystalH1ToL2CLM w.ofLp.1) j : HalfLineL2) : ℝ → ℝ) x
        rw [hni, Pi.neg_apply, hnj, Pi.neg_apply, hpi, hpj, hv]
        simp only [tricrystalH1ToL2CLM_apply, hwij]
    have hB_sym : B w ∈ symmetricEnergySubspace := by
      rw [mem_symmetricEnergySubspace_iff, mem_symmetricH1Subspace_iff,
        mem_symmetricL2Subspace_iff]
      refine ⟨⟨?_, ?_⟩, hB_pair hw1.1 hV₀₁, hB_pair hw1.2 hV₁₂⟩ <;>
        simp only [B, hamiltonianPotentialCLM_apply, WithLp.ofLp_toLp, PiLp.zero_apply]
    exact symmetricEnergySubspace.sub_mem hF_sym hB_sym
  obtain ⟨hRlip, hRcont⟩ := remainder_lip_and_cont φ hφ V hVm hVb
  have : CompleteSpace symmetricEnergySubspace :=
    isClosed_symmetricEnergySubspace.completeSpace_coe
  let R_W : symmetricEnergySubspace → symmetricEnergySubspace :=
    fun w ↦ ⟨R (w : TricrystalEnergySpace), hRW (w : TricrystalEnergySpace) w.2⟩
  have hR_W_lip : ∀ x y : symmetricEnergySubspace, ‖R_W x - R_W y‖ ≤ (1 + ‖B‖) * ‖x - y‖ :=
    fun x y ↦ hRlip x y
  have hR_W_sq : ∀ w : symmetricEnergySubspace, ‖R_W w‖ ≤ (1 / 2) * ‖w‖ ^ 2 := fun w ↦
    perturbedSineGordonNonlinearity_taylor_sq φ hφ hVm hVb w
  obtain ⟨ε, hε, hinst⟩ := hpw82_nonlinear_instability_of_duhamel_sq
    (S_lin.restrict symmetricEnergySubspace hinv) (by positivity : (0 : ℝ) ≤ 1 + ‖B‖)
    hR_W_lip (by positivity : (0 : ℝ) ≤ 1 / 2) hR_W_sq hμ hM₀ hbd hΨpos_ne hOrb
  refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨z₀, T, hT, t₀, ht₀, z, hz₀, hzmild, hzeps⟩ := hinst δ hδ
  have hlift_W := isSemilinearMildSolutionOn_lift_subspace isClosed_symmetricEnergySubspace
    hinv hRcont hRW hzmild
  have hlift := isSemilinearMildSolutionOn_of_generator_eq_vadd hS_vadd hRcont hT.le hlift_W
  have hF_eq : (fun w ↦ B w + R w) = perturbedSineGordonNonlinearity φ hφ := by
    ext1 w; dsimp only [R]; exact add_sub_cancel _ _
  rw [hF_eq] at hlift
  exact ⟨(z₀ : TricrystalEnergySpace), T, hT, t₀, ht₀, fun t ↦ (z t : TricrystalEnergySpace),
    hz₀, hlift, hzeps⟩

/-- **Nonlinear orbital instability (stationary equilibrium `Υ ∈ H²`, symmetric subspace `R`)**:
when `c₀ = c₁ = c₂` and `Υ₀ = Υ₁ = Υ₂` a.e., every stationary equilibrium whose symmetric
linearized reduction has Morse index `1` with `σ(L_sub) ⊆ {λ₀} ∪ [r₀, ∞)` (`λ₀ < 0 < r₀`) is
nonlinearly orbitally unstable in `H¹(Y) × L²(Y)`. -/
theorem nonlinear_instability_of_symmetric {H_sub : Type*} [NormedAddCommGroup H_sub]
    [InnerProductSpace ℝ H_sub] [CompleteSpace H_sub] (ι : H_sub →ₗᵢ[ℝ] TricrystalL2)
    (hι_rng : LinearMap.range ι.toLinearMap = symmetricL2Subspace)
    {c : Fin 3 → ℝ} (hc : ∀ j, c j ≠ 0) (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2)
    {lam : ℝ} (hlam : lam ≠ 0) (ΥH2 : TricrystalH2)
    (hΥ_dom : tricrystalH2ToL2CLM ΥH2 ∈ (tricrystalLaplacianExt c lam).domain)
    (hΥ₀₁ : (fun x ↦ halfLineH2Val (ΥH2 0) x) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ halfLineH2Val (ΥH2 1) x)
    (hΥ₁₂ : (fun x ↦ halfLineH2Val (ΥH2 1) x) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ halfLineH2Val (ΥH2 2) x)
    (hstat : ∀ j : Fin 3,
      (tricrystalSecondDerivCLM c ΥH2 j : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ -Real.sin (halfLineH2Val (ΥH2 j) x))
    (L_sub : H_sub →ₗ.[ℝ] H_sub)
    (hdom_sub : ∀ ψ : L_sub.domain, ∃ u : symmetricH1Subspace,
      tricrystalH1ToL2CLM (u : TricrystalH1) = ι (ψ : H_sub))
    (hres : ∀ ψ : L_sub.domain, ∃ hL : ι (ψ : H_sub) ∈
        (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (halfLineH2Val (ΥH2 j) x))
          (aestronglyMeasurable_cos_halfLineH2Val ΥH2)
          (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).domain,
      tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (halfLineH2Val (ΥH2 j) x))
        (aestronglyMeasurable_cos_halfLineH2Val ΥH2)
        (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)
          ⟨ι (ψ : H_sub), hL⟩ = ι (L_sub ψ))
    (hdom_to_sub : ∀ u : symmetricH1Subspace,
      ∀ hu : tricrystalH1ToL2CLM (u : TricrystalH1) ∈
        (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (halfLineH2Val (ΥH2 j) x))
          (aestronglyMeasurable_cos_halfLineH2Val ΥH2)
          (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).domain,
      ∃ x : L_sub.domain, ι (x : H_sub) = tricrystalH1ToL2CLM (u : TricrystalH1) ∧
        ι (L_sub x) = tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (halfLineH2Val (ΥH2 j) x))
          (aestronglyMeasurable_cos_halfLineH2Val ΥH2)
          (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)
          ⟨tricrystalH1ToL2CLM (u : TricrystalH1), hu⟩)
    (hSA : IsSelfAdjoint L_sub.complexifyL2) (hmorse : HasMorseIndex L_sub.complexifyL2 hSA 1)
    {lam₀ r₀ : ℝ} (hlam₀ : lam₀ < 0) (hr₀ : 0 < r₀)
    (hmem : (lam₀ : ℂ) ∈ L_sub.complexifyL2.spectrum)
    (hsub : L_sub.complexifyL2.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀)
    (S_free : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hS_free : S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam)) :
    IsNonlinearlyUnstable S_free (WithLp.toLp 2 (tricrystalH2ToH1CLM ΥH2, 0)) :=
  nonlinear_instability_of_perturbed_eq c lam ΥH2 hΥ_dom hstat hS_free <|
    perturbed_nonlinear_instability_of_symmetric ι hι_rng hc hc₀₁ hc₁₂ hlam
      (fun j x ↦ halfLineH2Val (ΥH2 j) x) (aestronglyMeasurable_halfLineH2Val_vec ΥH2)
      hΥ₀₁ hΥ₁₂ L_sub hdom_sub hres hdom_to_sub hSA hmorse hlam₀ hr₀ hmem hsub S_free hS_free

end Papers.arxiv_2104_09911

end
