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

public import Papers.arxiv_2104_09911.CauchyProblem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Quadratic Energy Form and Sharp Linearized Semigroup Growth Bounds

Formalization of the Henry–Perez–Wreszinski (`\cite{HPW82}`, `\cite{AngNat16}`) energy
conservation and sharp semigroup growth estimate on both the full energy space
`H¹(Y) × L²(Y)` and the closed permutation-symmetric invariant subspace `R = (C₁ ∩ H¹(Y)) × C₁`
from Section 2 and Subsection 3.1.3 of Angulo Pava & Plaza (`arXiv:2104.09911`):

1. **Quadratic energy form `Q_L` & conservation**: `tricrystalSchrodingerForm`, symmetry, upper
   bounds, coercivity outside `ψ₀^⊥`, and exact invariance of `Q_L(u(t), u(t)) + ‖v(t)‖²` along
   classical semigroup orbits in `D(J E)`.
2. **Spectral orthogonal decay & sharp growth bound**: decomposing `w₀ ∈ D(J E) ∩ W` as
   `α₊ Ψ₊ + α₋ Ψ₋ + w_⊥` preserves orthogonality to `ψ₀` and proves
   `‖S(t)‖ ≤ M₀ exp(√(-λ₀) t)` on `H¹(Y) × L²(Y)` (`linearized_semigroup_growth_bound`) and on
   `symmetricEnergySubspace` (`symmetric_linearized_semigroup_growth_bound`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set TauCeti.Semigroups
open scoped ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p Wkp)
open TauCeti.W1p (halfLineEval halfLineEvalCLM)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2Val)

/-! ### 1. Quadratic Energy Form `Q_L`, Coercivity, and Orbit Conservation -/

/-- Symmetric quadratic energy form `Q_L(u₁, u₂)` on `H¹(Y)` associated with `L = T_λ + V`. -/
@[expose] def tricrystalSchrodingerForm (c : Fin 3 → ℝ) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (u₁ u₂ : TricrystalH1) : ℝ :=
  tricrystalBForm c lam⁻¹ 0 u₁ u₂ +
    ⟪potentialCLM V hVm hVb (tricrystalH1ToL2CLM u₁), tricrystalH1ToL2CLM u₂⟫_ℝ

lemma tricrystalSchrodingerForm_symm (c : Fin 3 → ℝ) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (u₁ u₂ : TricrystalH1) :
    tricrystalSchrodingerForm c lam V hVm hVb u₁ u₂ =
      tricrystalSchrodingerForm c lam V hVm hVb u₂ u₁ := by
  dsimp only [tricrystalSchrodingerForm]
  rw [tricrystalBForm_symm,
    real_inner_comm (tricrystalH1ToL2CLM u₂) (potentialCLM V hVm hVb (tricrystalH1ToL2CLM u₁)),
    inner_potentialCLM]

lemma tricrystalSchrodingerForm_eq_inner (c : Fin 3 → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    {uH2 : TricrystalH2} (huH2 : InTricrystalDeltaPrimeDom c lam uH2) (v : TricrystalH1) :
    ⟪potentialCLM V hVm hVb (tricrystalH2ToL2CLM uH2) + tricrystalSecondDerivCLM c uH2,
        tricrystalH1ToL2CLM v⟫_ℝ =
      tricrystalSchrodingerForm c lam V hVm hVb (tricrystalH2ToH1CLM uH2) v := by
  rw [inner_add_left, tricrystalLaplacianExt_inner_h1 c lam huH2 v]
  have hbc : c 0 * halfLineH2Deriv (uH2 0) 0 =
      lam⁻¹ * ∑ j : Fin 3, c j * halfLineEval ((tricrystalH2ToH1CLM uH2) j) 0 := by
    have hsum : ∑ j : Fin 3, c j * halfLineEval ((tricrystalH2ToH1CLM uH2) j) 0 =
        ∑ j : Fin 3, c j * halfLineH2Val (uH2 j) 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [tricrystalH2ToH1CLM_apply, TauCeti.Wkp.halfLineH2Val_def]
    rw [hsum, huH2.2.2]; field_simp [hlam]
  have hgrad : ∀ j : Fin 3,
      TauCeti.Wkp.halfLineH2ToH1L (uH2 j) = (tricrystalH2ToH1CLM uH2) j :=
    fun j ↦ (tricrystalH2ToH1CLM_apply uH2 j).symm
  simp_rw [hgrad]
  rw [hbc, ← tricrystalH1ToL2CLM_H2ToH1]
  dsimp only [tricrystalSchrodingerForm]
  rw [tricrystalBForm_def]
  simp only [zero_mul, add_zero]
  ring

lemma tricrystalSchrodingerForm_upper (c : Fin 3 → ℝ) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (u : TricrystalH1) :
    tricrystalSchrodingerForm c lam V hVm hVb u u ≤
      ((∑ j : Fin 3, c j ^ 2 + |lam⁻¹| * ∑ j : Fin 3, c j ^ 2) +
        ‖potentialCLM V hVm hVb‖) * ‖u‖ ^ 2 := by
  have hb := tricrystalBForm_upper c lam⁻¹ le_rfl u
  rw [add_zero] at hb
  have hv : ⟪potentialCLM V hVm hVb (tricrystalH1ToL2CLM u), tricrystalH1ToL2CLM u⟫_ℝ ≤
      ‖potentialCLM V hVm hVb‖ * ‖u‖ ^ 2 := by
    have h1 := real_inner_le_norm (potentialCLM V hVm hVb (tricrystalH1ToL2CLM u))
      (tricrystalH1ToL2CLM u)
    have h2 : ‖potentialCLM V hVm hVb (tricrystalH1ToL2CLM u)‖ ≤
        ‖potentialCLM V hVm hVb‖ * ‖u‖ :=
      ((potentialCLM V hVm hVb).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_tricrystalH1ToL2CLM_le u) (norm_nonneg _))
    calc ⟪potentialCLM V hVm hVb (tricrystalH1ToL2CLM u), tricrystalH1ToL2CLM u⟫_ℝ
        ≤ ‖potentialCLM V hVm hVb (tricrystalH1ToL2CLM u)‖ * ‖tricrystalH1ToL2CLM u‖ := h1
      _ ≤ (‖potentialCLM V hVm hVb‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul h2 (norm_tricrystalH1ToL2CLM_le u) (norm_nonneg _) (by positivity)
      _ = ‖potentialCLM V hVm hVb‖ * ‖u‖ ^ 2 := by ring
  dsimp only [tricrystalSchrodingerForm]; linarith

lemma tricrystalSchrodingerForm_coercive (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (lam : ℝ)
    (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ δ₀ > 0, ∀ u : TricrystalH1,
      r₀ * ‖tricrystalH1ToL2CLM u‖ ^ 2 ≤ tricrystalSchrodingerForm c lam V hVm hVb u u →
      δ₀ * ‖u‖ ^ 2 ≤ tricrystalSchrodingerForm c lam V hVm hVb u u := by
  let cmin := min (c 0 ^ 2) (min (c 1 ^ 2) (c 2 ^ 2))
  let S2 := ∑ j : Fin 3, c j ^ 2
  let α := cmin / (2 * (|lam⁻¹| * S2 + 1))
  let M := |lam⁻¹| * S2 * α⁻¹ + 1
  have hcmin : 0 < cmin := lt_min (sq_pos_of_ne_zero (hc 0))
    (lt_min (sq_pos_of_ne_zero (hc 1)) (sq_pos_of_ne_zero (hc 2)))
  let δ := min (cmin / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hcmin) zero_lt_one
  let C_V := ‖potentialCLM V hVm hVb‖
  have hM_nn : 0 ≤ M := by positivity
  let κ := 1 + (M + C_V) / r₀
  have hκ : 0 < κ := by positivity
  refine ⟨δ / κ, div_pos hδ hκ, fun u hu_r₀ ↦ ?_⟩
  have hcoerc := tricrystalBForm_coercive_of_shift c hc lam⁻¹ M le_rfl u
  rw [tricrystalBForm_eq_add_mul, real_inner_self_eq_norm_sq] at hcoerc
  change δ * ‖u‖ ^ 2 ≤ tricrystalBForm c lam⁻¹ 0 u u + M * ‖tricrystalH1ToL2CLM u‖ ^ 2 at hcoerc
  have hV_lb : -(C_V * ‖tricrystalH1ToL2CLM u‖ ^ 2) ≤
      ⟪potentialCLM V hVm hVb (tricrystalH1ToL2CLM u), tricrystalH1ToL2CLM u⟫_ℝ := by
    have h1 := neg_le_abs
      ⟪potentialCLM V hVm hVb (tricrystalH1ToL2CLM u), tricrystalH1ToL2CLM u⟫_ℝ
    have h2 : |⟪potentialCLM V hVm hVb (tricrystalH1ToL2CLM u), tricrystalH1ToL2CLM u⟫_ℝ| ≤
        C_V * ‖tricrystalH1ToL2CLM u‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_right ((potentialCLM V hVm hVb).le_opNorm _)
          (norm_nonneg _)).trans_eq (by ring)
    linarith
  have hq_ge : δ * ‖u‖ ^ 2 ≤ tricrystalSchrodingerForm c lam V hVm hVb u u +
      (M + C_V) * ‖tricrystalH1ToL2CLM u‖ ^ 2 := by
    dsimp only [tricrystalSchrodingerForm]; linarith
  have hL2_le : (M + C_V) * ‖tricrystalH1ToL2CLM u‖ ^ 2 ≤
      ((M + C_V) / r₀) * tricrystalSchrodingerForm c lam V hVm hVb u u := by
    calc (M + C_V) * ‖tricrystalH1ToL2CLM u‖ ^ 2
        = ((M + C_V) / r₀) * (r₀ * ‖tricrystalH1ToL2CLM u‖ ^ 2) := by field_simp [hr₀.ne']
      _ ≤ ((M + C_V) / r₀) * tricrystalSchrodingerForm c lam V hVm hVb u u :=
          mul_le_mul_of_nonneg_left hu_r₀ (by positivity)
  have hcomb : δ * ‖u‖ ^ 2 ≤ κ * tricrystalSchrodingerForm c lam V hVm hVb u u := by
    dsimp only [κ]; linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hκ]; linarith

private lemma constantOn_Ici_of_hasDerivWithinAt_zero {f : ℝ → ℝ}
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f 0 (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  have hcont : ContinuousOn f (Icc 0 t) :=
    fun s hs ↦ (hd s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hder : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt f 0 s :=
    fun s hs ↦ (hd s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hder
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  linarith

private lemma linearPMap_congr_apply' {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P Q : E →ₗ.[ℝ] E} (h : P = Q) {z : E} (hz₁ : z ∈ P.domain) (hz₂ : z ∈ Q.domain) :
    P ⟨z, hz₁⟩ = Q ⟨z, hz₂⟩ := by
  subst h; rfl

private lemma orbit_energy_constant (c : Fin 3 → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (S : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hgen : S.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb))
    {w₀ : TricrystalEnergySpace} (hw₀ : w₀ ∈ S.domain) {t : ℝ} (ht : 0 ≤ t) :
    tricrystalSchrodingerForm c lam V hVm hVb
        (S.realOperator t w₀).ofLp.1 (S.realOperator t w₀).ofLp.1 +
      ‖(S.realOperator t w₀).ofLp.2‖ ^ 2 =
    tricrystalSchrodingerForm c lam V hVm hVb w₀.ofLp.1 w₀.ofLp.1 + ‖w₀.ofLp.2‖ ^ 2 := by
  let L := tricrystalSchrodingerOp c lam V hVm hVb
  let fstE : TricrystalEnergySpace →L[ℝ] TricrystalH1 :=
    (ContinuousLinearMap.fst ℝ TricrystalH1 TricrystalL2).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).toContinuousLinearMap
  let sndE : TricrystalEnergySpace →L[ℝ] TricrystalL2 :=
    (ContinuousLinearMap.snd ℝ TricrystalH1 TricrystalL2).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).toContinuousLinearMap
  let gradJ : Fin 3 → TricrystalH1 →L[ℝ] HalfLineL2 := fun j ↦
    W1p.gradientL.comp (PiLp.proj 2 (fun _ : Fin 3 ↦ HalfLineH1) j)
  let traceCLM : TricrystalH1 →L[ℝ] ℝ :=
    ∑ j : Fin 3, c j • (halfLineEvalCLM 0 le_rfl).comp
      (PiLp.proj 2 (fun _ : Fin 3 ↦ HalfLineH1) j)
  let potH1 : TricrystalH1 →L[ℝ] TricrystalL2 :=
    (potentialCLM V hVm hVb).comp tricrystalH1ToL2CLM
  let w : ℝ → TricrystalEnergySpace := fun s ↦ S.realOperator s w₀
  let u : ℝ → TricrystalH1 := fun s ↦ fstE (w s)
  let v : ℝ → TricrystalL2 := fun s ↦ sndE (w s)
  let E : ℝ → ℝ := fun s ↦
    tricrystalSchrodingerForm c lam V hVm hVb (u s) (u s) + ⟪v s, v s⟫_ℝ
  have hfst_apply (x : TricrystalEnergySpace) : fstE x = x.ofLp.1 := by
    simp [fstE]
  have hsnd_apply (x : TricrystalEnergySpace) : sndE x = x.ofLp.2 := by
    simp [sndE]
  have hd : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt E 0 (Ici 0) s := fun s hs ↦ by
    have hws_dom : w s ∈ S.domain := S.realOperator_mem_domain hw₀
    have hws_gen : w s ∈ S.generator.domain := S.generator_domain ▸ hws_dom
    have hws_ham : w s ∈ (hamiltonianGenerator L).domain := hgen ▸ hws_gen
    have hw_der := S.realOperator_hasDerivWithinAt_Ici ⟨w₀, hw₀⟩ hs
    have hu_mem_dom : tricrystalH1ToL2CLM (u s) ∈ L.domain :=
      ((mem_energyOpDomain_iff L.domain _).mp ((hamiltonianGenerator_domain L) ▸ hws_ham)).1
    obtain ⟨uH2, huH2, huH2_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp
      (tricrystalSchrodingerOp_domain c lam V hVm hVb ▸ hu_mem_dom)
    have hu_eq : u s = tricrystalH2ToH1CLM uH2 :=
      injective_tricrystalH1ToL2CLM ((tricrystalH1ToL2CLM_H2ToH1 uH2).symm ▸ huH2_eq.symm)
    obtain ⟨v₁, hv₁⟩ :=
      ((mem_energyOpDomain_iff L.domain _).mp ((hamiltonianGenerator_domain L) ▸ hws_ham)).2
    rw [ContinuousLinearMap.coe_coe] at hv₁
    have hws_eq : w s = WithLp.toLp 2 (u s, tricrystalH1ToL2CLM v₁) :=
      WithLp.ofLp_injective 2 (Prod.ext (hfst_apply _) hv₁.symm)
    have hws_ham' : WithLp.toLp 2 (u s, tricrystalH1ToL2CLM v₁) ∈
        (hamiltonianGenerator L).domain := hws_eq ▸ hws_ham
    have hgen_val : S.generator ⟨w s, hws_gen⟩ =
        WithLp.toLp 2 (v₁, -(potentialCLM V hVm hVb (tricrystalH2ToL2CLM uH2) +
          tricrystalSecondDerivCLM c uH2)) := by
      rw [linearPMap_congr_apply' hgen hws_gen hws_ham,
        congrArg (hamiltonianGenerator L)
          (Subtype.ext hws_eq : (⟨w s, hws_ham⟩ : (hamiltonianGenerator L).domain) = ⟨_, hws_ham'⟩),
        hamiltonianGenerator_apply hu_mem_dom hws_ham']
      apply WithLp.ofLp_injective 2; refine Prod.ext rfl ?_
      change -(L ⟨tricrystalH1ToL2CLM (u s), hu_mem_dom⟩) = _
      have hu_l2 : tricrystalH1ToL2CLM (u s) = tricrystalH2ToL2CLM uH2 :=
        (congrArg tricrystalH1ToL2CLM hu_eq).trans (tricrystalH1ToL2CLM_H2ToH1 uH2)
      have hu_mem' : tricrystalH2ToL2CLM uH2 ∈ L.domain := hu_l2 ▸ hu_mem_dom
      rw [congrArg L (Subtype.ext hu_l2 :
        (⟨tricrystalH1ToL2CLM (u s), hu_mem_dom⟩ : L.domain) =
          ⟨tricrystalH2ToL2CLM uH2, hu_mem'⟩),
        tricrystalSchrodingerOp_apply hu_mem']
    have hu_der : HasDerivWithinAt u v₁ (Ici 0) s := by
      have h := fstE.hasFDerivAt.comp_hasDerivWithinAt s hw_der
      refine h.congr_deriv ?_
      change fstE (S.generator ⟨w s, hws_gen⟩) = v₁
      rw [hgen_val, hfst_apply]
    have hv_der : HasDerivWithinAt v
        (-(potentialCLM V hVm hVb (tricrystalH2ToL2CLM uH2) + tricrystalSecondDerivCLM c uH2))
        (Ici 0) s := by
      have h := sndE.hasFDerivAt.comp_hasDerivWithinAt s hw_der
      refine h.congr_deriv ?_
      change sndE (S.generator ⟨w s, hws_gen⟩) = _
      rw [hgen_val, hsnd_apply]
    have hgrad_der : ∀ j : Fin 3, HasDerivWithinAt
        (fun r ↦ c j ^ 2 * ⟪gradJ j (u r), gradJ j (u r)⟫_ℝ)
        (2 * (c j ^ 2 * ⟪gradJ j (u s), gradJ j v₁⟫_ℝ)) (Ici 0) s := fun j ↦ by
      have h1 := ((gradJ j).hasFDerivAt.comp_hasDerivWithinAt s hu_der).inner ℝ
        ((gradJ j).hasFDerivAt.comp_hasDerivWithinAt s hu_der)
      refine (h1.const_mul (c j ^ 2)).congr_deriv ?_
      change c j ^ 2 * (⟪gradJ j (u s), gradJ j v₁⟫_ℝ + ⟪gradJ j v₁, gradJ j (u s)⟫_ℝ) = _
      rw [real_inner_comm (gradJ j v₁) (gradJ j (u s))]; ring
    have hsum_der := HasDerivWithinAt.sum fun j (_ : j ∈ Finset.univ) ↦ hgrad_der j
    have htr_der : HasDerivWithinAt (fun r ↦ lam⁻¹ * (traceCLM (u r) * traceCLM (u r)))
        (2 * (lam⁻¹ * (traceCLM (u s) * traceCLM v₁))) (Ici 0) s := by
      have h1 := traceCLM.hasFDerivAt.comp_hasDerivWithinAt s hu_der
      refine ((h1.mul h1).const_mul lam⁻¹).congr_deriv ?_
      dsimp only [Function.comp_apply]; ring
    have hpot_der : HasDerivWithinAt (fun r ↦ ⟪potH1 (u r), tricrystalH1ToL2CLM (u r)⟫_ℝ)
        (2 * ⟪potH1 (u s), tricrystalH1ToL2CLM v₁⟫_ℝ) (Ici 0) s := by
      have h1 := potH1.hasFDerivAt.comp_hasDerivWithinAt s hu_der
      have h2 := tricrystalH1ToL2CLM.hasFDerivAt.comp_hasDerivWithinAt s hu_der
      refine (h1.inner ℝ h2).congr_deriv ?_
      have hsym : ⟪potH1 v₁, tricrystalH1ToL2CLM (u s)⟫_ℝ =
          ⟪potH1 (u s), tricrystalH1ToL2CLM v₁⟫_ℝ := by
        dsimp only [potH1, comp_apply]
        rw [real_inner_comm, inner_potentialCLM]
      change ⟪potH1 (u s), tricrystalH1ToL2CLM v₁⟫_ℝ + ⟪potH1 v₁, tricrystalH1ToL2CLM (u s)⟫_ℝ = _
      rw [hsym]; ring
    have hv_sq_der : HasDerivWithinAt (fun r ↦ ⟪v r, v r⟫_ℝ)
        (2 * ⟪v s, -(potentialCLM V hVm hVb (tricrystalH2ToL2CLM uH2) +
          tricrystalSecondDerivCLM c uH2)⟫_ℝ) (Ici 0) s := by
      refine (hv_der.inner ℝ hv_der).congr_deriv ?_
      rw [real_inner_comm _ (v s)]; ring
    have hE_eq : ((((∑ i, fun r ↦ c i ^ 2 * ⟪gradJ i (u r), gradJ i (u r)⟫_ℝ) +
            fun r ↦ lam⁻¹ * (traceCLM (u r) * traceCLM (u r))) +
            fun r ↦ ⟪potH1 (u r), tricrystalH1ToL2CLM (u r)⟫_ℝ) +
            fun r ↦ ⟪v r, v r⟫_ℝ) = E := by
      ext r; dsimp only [E, tricrystalSchrodingerForm, gradJ, traceCLM, potH1]
      rw [tricrystalBForm_def]
      simp only [Pi.add_apply, Finset.sum_apply, comp_apply, PiLp.proj_apply,
        W1p.gradientL_apply, FunLike.coe_sum, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        TauCeti.W1p.halfLineEvalCLM_apply, zero_mul, add_zero]
    have hE_der := ((hsum_der.add htr_der).add hpot_der).add hv_sq_der
    rw [hE_eq] at hE_der
    refine hE_der.congr_deriv ?_
    have hibp := tricrystalSchrodingerForm_eq_inner c hlam V hVm hVb huH2 v₁
    rw [← hu_eq] at hibp
    have hvs_eq : v s = tricrystalH1ToL2CLM v₁ := by dsimp only [v]; rw [hsnd_apply, hv₁]
    have hpot_id : ⟪potH1 (u s), tricrystalH1ToL2CLM v₁⟫_ℝ =
        ⟪potentialCLM V hVm hVb (tricrystalH1ToL2CLM (u s)), tricrystalH1ToL2CLM v₁⟫_ℝ := rfl
    have hv_comm : ⟪v s, -(potentialCLM V hVm hVb (tricrystalH2ToL2CLM uH2) +
          tricrystalSecondDerivCLM c uH2)⟫_ℝ =
        -tricrystalSchrodingerForm c lam V hVm hVb (u s) v₁ := by
      rw [hvs_eq, inner_neg_right, real_inner_comm, hibp]
    have hsum_id : (∑ j : Fin 3, 2 * (c j ^ 2 * ⟪gradJ j (u s), gradJ j v₁⟫_ℝ)) =
        2 * ∑ j : Fin 3, c j ^ 2 * ⟪W1p.gradient ((u s) j), W1p.gradient (v₁ j)⟫_ℝ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
        simp only [gradJ, comp_apply, PiLp.proj_apply, W1p.gradientL_apply]
    have htr_id : traceCLM (u s) * traceCLM v₁ =
        (∑ j : Fin 3, c j * halfLineEval ((u s) j) 0) *
          (∑ j : Fin 3, c j * halfLineEval (v₁ j) 0) := by
      simp only [traceCLM, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, comp_apply, PiLp.proj_apply, TauCeti.W1p.halfLineEvalCLM_apply]
    rw [hsum_id, htr_id, hpot_id, hv_comm]
    dsimp only [tricrystalSchrodingerForm]
    rw [tricrystalBForm_def]
    simp only [zero_mul, add_zero]; ring
  have hconst := constantOn_Ici_of_hasDerivWithinAt_zero hd ht
  have hEt : E t = tricrystalSchrodingerForm c lam V hVm hVb
      (S.realOperator t w₀).ofLp.1 (S.realOperator t w₀).ofLp.1 +
      ⟪(S.realOperator t w₀).ofLp.2, (S.realOperator t w₀).ofLp.2⟫_ℝ := by
    dsimp only [E, u, v, w]; rw [hfst_apply, hsnd_apply]
  have hE0 : E 0 = tricrystalSchrodingerForm c lam V hVm hVb w₀.ofLp.1 w₀.ofLp.1 +
      ⟪w₀.ofLp.2, w₀.ofLp.2⟫_ℝ := by
    dsimp only [E, u, v, w]; rw [hfst_apply, hsnd_apply, S.realOperator_zero_apply]
  rw [hEt, hE0, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hconst
  exact hconst

/-! ### 2. Orthogonal Projection Decay and Sharp Linearized Semigroup Growth Bound -/

private lemma exp_cancel_linear_ode {μ : ℝ} (hμ : 0 < μ) {p q : ℝ → ℝ}
    (hp0 : p 0 = 0) (hq0 : q 0 = 0)
    (hp : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt p (q t) (Ici 0) t)
    (hq : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt q (μ ^ 2 * p t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : p t = 0 ∧ q t = 0 := by
  let f₁ : ℝ → ℝ := fun s ↦ Real.exp (-μ * s) * (μ * p s + q s)
  let f₂ : ℝ → ℝ := fun s ↦ Real.exp (μ * s) * (μ * p s - q s)
  have hf₁ : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt f₁ 0 (Ici 0) s := fun s hs ↦ by
    have he := (((hasDerivAt_id' s).const_mul (-μ)).exp).hasDerivWithinAt (s := Ici 0)
    have hl := ((hp s hs).const_mul μ).add (hq s hs)
    refine (he.mul hl).congr_deriv ?_
    dsimp only [Pi.add_apply]; ring
  have hf₂ : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt f₂ 0 (Ici 0) s := fun s hs ↦ by
    have he := (((hasDerivAt_id' s).const_mul μ).exp).hasDerivWithinAt (s := Ici 0)
    have hl := ((hp s hs).const_mul μ).sub (hq s hs)
    refine (he.mul hl).congr_deriv ?_
    dsimp only [Pi.sub_apply]; ring
  have h1 : Real.exp (-μ * t) * (μ * p t + q t) = 0 := by
    have hc := constantOn_Ici_of_hasDerivWithinAt_zero hf₁ ht
    simpa only [f₁, hp0, hq0, mul_zero, add_zero] using hc
  have h2 : Real.exp (μ * t) * (μ * p t - q t) = 0 := by
    have hc := constantOn_Ici_of_hasDerivWithinAt_zero hf₂ ht
    simpa only [f₂, hp0, hq0, mul_zero, sub_zero] using hc
  have h1' : μ * p t + q t = 0 := (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
  have h2' : μ * p t - q t = 0 := (mul_eq_zero.mp h2).resolve_left (Real.exp_pos _).ne'
  have hp_eq : p t = 0 := mul_left_cancel₀ hμ.ne' (by linarith)
  exact ⟨hp_eq, by linarith⟩

private lemma tricrystalSchrodingerOp_isFormalAdjoint (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0)
    (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    {x y : TricrystalL2} (hx : x ∈ (tricrystalSchrodingerOp c lam V hVm hVb).domain)
    (hy : y ∈ (tricrystalSchrodingerOp c lam V hVm hVb).domain) :
    ⟪tricrystalSchrodingerOp c lam V hVm hVb ⟨x, hx⟩, y⟫_ℝ =
      ⟪x, tricrystalSchrodingerOp c lam V hVm hVb ⟨y, hy⟩⟫_ℝ := by
  have hT_sym := isSelfAdjoint_tricrystalLaplacianExt c hc lam
  have hxT : x ∈ (tricrystalLaplacianExt c lam).domain :=
    (tricrystalLaplacianExt_domain c lam).symm ▸
      (tricrystalSchrodingerOp_domain c lam V hVm hVb ▸ hx)
  have hyT : y ∈ (tricrystalLaplacianExt c lam).domain :=
    (tricrystalLaplacianExt_domain c lam).symm ▸
      (tricrystalSchrodingerOp_domain c lam V hVm hVb ▸ hy)
  have hT_real : ⟪tricrystalLaplacianExt c lam ⟨x, hxT⟩, y⟫_ℝ =
      ⟪x, tricrystalLaplacianExt c lam ⟨y, hyT⟩⟫_ℝ :=
    hT_sym.isFormalAdjoint ⟨x, hxT⟩ ⟨y, hyT⟩
  obtain ⟨u, _, rfl⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam x).mp
    (tricrystalSchrodingerOp_domain c lam V hVm hVb ▸ hx)
  obtain ⟨v, _, rfl⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam y).mp
    (tricrystalSchrodingerOp_domain c lam V hVm hVb ▸ hy)
  rw [tricrystalSchrodingerOp_apply hx, tricrystalSchrodingerOp_apply hy, inner_add_left,
    inner_add_right, inner_potentialCLM,
    ← tricrystalLaplacianExt_apply hxT, ← tricrystalLaplacianExt_apply hyT, hT_real]

private lemma perp_orbit_fst_orth {H_sub : Type*} [NormedAddCommGroup H_sub]
    [InnerProductSpace ℝ H_sub] (ι : H_sub →ₗᵢ[ℝ] TricrystalL2)
    (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (L_sub : H_sub →ₗ.[ℝ] H_sub)
    {ψ₀ : H_sub} (hψ₀ : ψ₀ ∈ L_sub.domain) {lam₀ μ : ℝ} (hμ_pos : 0 < μ) (hμ_sq : μ ^ 2 = -lam₀)
    (hLψ₀ : L_sub ⟨ψ₀, hψ₀⟩ = lam₀ • ψ₀)
    (hLu₀_dom : ι ψ₀ ∈ (tricrystalSchrodingerOp c lam V hVm hVb).domain)
    (hLu₀ : tricrystalSchrodingerOp c lam V hVm hVb ⟨ι ψ₀, hLu₀_dom⟩ = ι (L_sub ⟨ψ₀, hψ₀⟩))
    (S_lin : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hgen : S_lin.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb))
    {w_perp : TricrystalEnergySpace} (hw_perp_amb : w_perp ∈ S_lin.domain)
    (hp0 : ⟪tricrystalH1ToL2CLM w_perp.ofLp.1, ι ψ₀⟫_ℝ = 0)
    (hq0 : ⟪w_perp.ofLp.2, ι ψ₀⟫_ℝ = 0) {t : ℝ} (ht : 0 ≤ t) :
    ⟪tricrystalH1ToL2CLM (S_lin.realOperator t w_perp).ofLp.1, ι ψ₀⟫_ℝ = 0 := by
  let L := tricrystalSchrodingerOp c lam V hVm hVb
  let p : ℝ → ℝ := fun s ↦ ⟪tricrystalH1ToL2CLM (S_lin.realOperator s w_perp).ofLp.1, ι ψ₀⟫_ℝ
  let q : ℝ → ℝ := fun s ↦ ⟪(S_lin.realOperator s w_perp).ofLp.2, ι ψ₀⟫_ℝ
  have hp_der : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt p (q s) (Ici 0) s := fun s hs ↦ by
    have hs_dom : S_lin.realOperator s w_perp ∈ S_lin.domain :=
      S_lin.realOperator_mem_domain hw_perp_amb
    have hs_gen : S_lin.realOperator s w_perp ∈ S_lin.generator.domain :=
      S_lin.generator_domain ▸ hs_dom
    have hs_ham : S_lin.realOperator s w_perp ∈ (hamiltonianGenerator L).domain := hgen ▸ hs_gen
    let hclm : TricrystalEnergySpace →L[ℝ] ℝ :=
      (innerSL ℝ (ι ψ₀)).comp
        (tricrystalH1ToL2CLM.comp ((ContinuousLinearMap.fst ℝ TricrystalH1 TricrystalL2).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).toContinuousLinearMap))
    have hclm_apply : ∀ z : TricrystalEnergySpace,
        hclm z = ⟪tricrystalH1ToL2CLM z.ofLp.1, ι ψ₀⟫_ℝ := fun z ↦ by
      dsimp only [hclm, comp_apply]
      rw [innerSL_apply_apply]
      exact real_inner_comm _ _
    have hp_eq : (hclm ∘ fun r ↦ S_lin.realOperator r w_perp) = p :=
      funext fun r ↦ hclm_apply _
    have hd := hp_eq ▸ hclm.hasFDerivAt.comp_hasDerivWithinAt s
      (S_lin.realOperator_hasDerivWithinAt_Ici ⟨w_perp, hw_perp_amb⟩ hs)
    have hm := ((mem_energyOpDomain_iff L.domain _).mp
      ((hamiltonianGenerator_domain L) ▸ hs_ham))
    obtain ⟨v₁, hv₁⟩ := hm.2; rw [ContinuousLinearMap.coe_coe] at hv₁
    have hseq : S_lin.realOperator s w_perp =
        WithLp.toLp 2 ((S_lin.realOperator s w_perp).ofLp.1, tricrystalH1ToL2CLM v₁) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl hv₁.symm)
    have hs_ham' := hseq ▸ hs_ham
    have hgen_fst : (S_lin.generator ⟨S_lin.realOperator s w_perp, hs_gen⟩ :
        TricrystalEnergySpace).ofLp.1 = v₁ := by
      rw [linearPMap_congr_apply' hgen hs_gen hs_ham,
        congrArg (hamiltonianGenerator L)
          (Subtype.ext hseq : (⟨_, hs_ham⟩ : (hamiltonianGenerator L).domain) = ⟨_, hs_ham'⟩),
        hamiltonianGenerator_apply hm.1 hs_ham']
    refine hd.congr_deriv ?_
    rw [hclm_apply, hgen_fst, hv₁]
  have hq_der : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt q (μ ^ 2 * p s) (Ici 0) s := fun s hs ↦ by
    have hs_dom : S_lin.realOperator s w_perp ∈ S_lin.domain :=
      S_lin.realOperator_mem_domain hw_perp_amb
    have hs_gen : S_lin.realOperator s w_perp ∈ S_lin.generator.domain :=
      S_lin.generator_domain ▸ hs_dom
    have hs_ham : S_lin.realOperator s w_perp ∈ (hamiltonianGenerator L).domain := hgen ▸ hs_gen
    let hclm : TricrystalEnergySpace →L[ℝ] ℝ :=
      (innerSL ℝ (ι ψ₀)).comp ((ContinuousLinearMap.snd ℝ TricrystalH1 TricrystalL2).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).toContinuousLinearMap)
    have hclm_apply : ∀ z : TricrystalEnergySpace, hclm z = ⟪z.ofLp.2, ι ψ₀⟫_ℝ := fun z ↦ by
      dsimp only [hclm, comp_apply]
      rw [innerSL_apply_apply]
      exact real_inner_comm _ _
    have hq_eq : (hclm ∘ fun r ↦ S_lin.realOperator r w_perp) = q :=
      funext fun r ↦ hclm_apply _
    have hd := hq_eq ▸ hclm.hasFDerivAt.comp_hasDerivWithinAt s
      (S_lin.realOperator_hasDerivWithinAt_Ici ⟨w_perp, hw_perp_amb⟩ hs)
    have hm := ((mem_energyOpDomain_iff L.domain _).mp
      ((hamiltonianGenerator_domain L) ▸ hs_ham))
    obtain ⟨v₁, hv₁⟩ := hm.2; rw [ContinuousLinearMap.coe_coe] at hv₁
    have hseq : S_lin.realOperator s w_perp =
        WithLp.toLp 2 ((S_lin.realOperator s w_perp).ofLp.1, tricrystalH1ToL2CLM v₁) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl hv₁.symm)
    have hs_ham' := hseq ▸ hs_ham
    have hgen_snd : (S_lin.generator ⟨S_lin.realOperator s w_perp, hs_gen⟩ :
        TricrystalEnergySpace).ofLp.2 =
        -(L ⟨tricrystalH1ToL2CLM (S_lin.realOperator s w_perp).ofLp.1, hm.1⟩) := by
      rw [linearPMap_congr_apply' hgen hs_gen hs_ham,
        congrArg (hamiltonianGenerator L)
          (Subtype.ext hseq : (⟨_, hs_ham⟩ : (hamiltonianGenerator L).domain) = ⟨_, hs_ham'⟩),
        hamiltonianGenerator_apply hm.1 hs_ham']
    have hL_sym : ⟪L ⟨tricrystalH1ToL2CLM (S_lin.realOperator s w_perp).ofLp.1, hm.1⟩, ι ψ₀⟫_ℝ =
        ⟪tricrystalH1ToL2CLM (S_lin.realOperator s w_perp).ofLp.1, L ⟨ι ψ₀, hLu₀_dom⟩⟫_ℝ :=
      tricrystalSchrodingerOp_isFormalAdjoint c hc lam V hVm hVb hm.1 hLu₀_dom
    refine hd.congr_deriv ?_
    rw [hclm_apply, hgen_snd, inner_neg_left, hL_sym, hLu₀, hLψ₀, map_smul, inner_smul_right,
      hμ_sq]
    dsimp only [p]; ring
  exact (exp_cancel_linear_ode hμ_pos
    (by simp only [p, S_lin.realOperator_zero_apply]; exact hp0)
    (by simp only [q, S_lin.realOperator_zero_apply]; exact hq0) hp_der hq_der ht).1

private lemma perp_orbit_norm_le {H_sub : Type*} [NormedAddCommGroup H_sub]
    [InnerProductSpace ℝ H_sub] (ι : H_sub →ₗᵢ[ℝ] TricrystalL2)
    (U_sub : Submodule ℝ TricrystalH1) (W_sub : Submodule ℝ TricrystalEnergySpace)
    (hW_iff : ∀ w : TricrystalEnergySpace, w ∈ W_sub ↔
      w.ofLp.1 ∈ U_sub ∧ w.ofLp.2 ∈ LinearMap.range ι.toLinearMap)
    (c : Fin 3 → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (L_sub : H_sub →ₗ.[ℝ] H_sub)
    (hdom_to_sub : ∀ u : U_sub,
      ∀ hu : tricrystalH1ToL2CLM (u : TricrystalH1) ∈
        (tricrystalSchrodingerOp c lam V hVm hVb).domain,
      ∃ x : L_sub.domain, ι (x : H_sub) = tricrystalH1ToL2CLM (u : TricrystalH1) ∧
        ι (L_sub x) = tricrystalSchrodingerOp c lam V hVm hVb
          ⟨tricrystalH1ToL2CLM (u : TricrystalH1), hu⟩)
    {ψ₀ : H_sub} {r₀ : ℝ}
    (hgap : ∀ x : L_sub.domain, ⟪(x : H_sub), ψ₀⟫_ℝ = 0 →
      r₀ * ‖(x : H_sub)‖ ^ 2 ≤ ⟪L_sub x, (x : H_sub)⟫_ℝ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hcoerc : ∀ u : TricrystalH1,
      r₀ * ‖tricrystalH1ToL2CLM u‖ ^ 2 ≤ tricrystalSchrodingerForm c lam V hVm hVb u u →
      δ₀ * ‖u‖ ^ 2 ≤ tricrystalSchrodingerForm c lam V hVm hVb u u)
    {C_up C_e C_inv : ℝ}
    (hC_up_bd : ∀ u : TricrystalH1,
      tricrystalSchrodingerForm c lam V hVm hVb u u ≤ C_up * ‖u‖ ^ 2)
    (hC_up_le : C_up ≤ C_e) (h1_le_e : 1 ≤ C_e) (hd_le_inv : δ₀⁻¹ ≤ C_inv)
    (h1_le_inv : 1 ≤ C_inv) (hC_inv_nn : 0 ≤ C_inv) (hC_e_nn : 0 ≤ C_e)
    (S_lin : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hgen : S_lin.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb))
    (hinv : ∀ t : ℝ≥0, ∀ x ∈ W_sub, S_lin t x ∈ W_sub)
    {w_perp : W_sub} (hw_perp_amb : (w_perp : TricrystalEnergySpace) ∈ S_lin.domain)
    {t : ℝ} (ht : 0 ≤ t)
    (hp_zero : ⟪tricrystalH1ToL2CLM (S_lin.realOperator t w_perp).ofLp.1, ι ψ₀⟫_ℝ = 0) :
    ‖(S_lin.restrict W_sub hinv).realOperator t w_perp‖ ≤
      Real.sqrt (C_inv * C_e) * ‖w_perp‖ := by
  let L := tricrystalSchrodingerOp c lam V hVm hVb
  let S_W := S_lin.restrict W_sub hinv
  have hsw_coe : ((S_W.realOperator t w_perp : W_sub) : TricrystalEnergySpace) =
      S_lin.realOperator t (w_perp : TricrystalEnergySpace) :=
    S_lin.coe_restrict_realOperator_apply W_sub hinv t w_perp
  have hw_perp_S : S_lin.realOperator t (w_perp : TricrystalEnergySpace) ∈ W_sub :=
    hsw_coe ▸ (S_W.realOperator t w_perp).2
  have hu_perp_U : (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1 ∈ U_sub :=
    ((hW_iff _).mp hw_perp_S).1
  have hu_perp_dom : tricrystalH1ToL2CLM
      (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1 ∈ L.domain := by
    have hs_dom : S_lin.realOperator t (w_perp : TricrystalEnergySpace) ∈ S_lin.domain :=
      S_lin.realOperator_mem_domain hw_perp_amb
    have hs_ham : S_lin.realOperator t (w_perp : TricrystalEnergySpace) ∈
        (hamiltonianGenerator L).domain :=
      hgen ▸ (S_lin.generator_domain ▸ hs_dom)
    exact ((mem_energyOpDomain_iff L.domain _).mp ((hamiltonianGenerator_domain L) ▸ hs_ham)).1
  obtain ⟨x_sub, hx_eq, hLx_eq⟩ := hdom_to_sub ⟨_, hu_perp_U⟩ hu_perp_dom
  have hx_orth : ⟪(x_sub : H_sub), ψ₀⟫_ℝ = 0 := by rw [← ι.inner_map_map, hx_eq]; exact hp_zero
  have hq_r₀ : r₀ * ‖tricrystalH1ToL2CLM
      (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1‖ ^ 2 ≤
      tricrystalSchrodingerForm c lam V hVm hVb
        (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1
        (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1 := by
    rw [← hx_eq, ι.norm_map]
    refine (hgap x_sub hx_orth).trans_eq ?_
    rw [← ι.inner_map_map, hLx_eq, hx_eq]
    obtain ⟨uH2, huH2, huH2_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp
      (tricrystalSchrodingerOp_domain c lam V hVm hVb ▸ hu_perp_dom)
    have hu_eq : (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1 =
        tricrystalH2ToH1CLM uH2 :=
      injective_tricrystalH1ToL2CLM ((tricrystalH1ToL2CLM_H2ToH1 uH2).symm ▸ huH2_eq.symm)
    have hxm : tricrystalH2ToL2CLM uH2 ∈ L.domain :=
      tricrystalH1ToL2CLM_H2ToH1 uH2 ▸ hu_eq ▸ hu_perp_dom
    have hLs : L ⟨tricrystalH1ToL2CLM
          (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1, hu_perp_dom⟩ =
        L ⟨tricrystalH2ToL2CLM uH2, hxm⟩ :=
      congrArg L (Subtype.ext huH2_eq.symm)
    rw [hLs, tricrystalSchrodingerOp_apply hxm]
    exact (tricrystalSchrodingerForm_eq_inner c hlam V hVm hVb huH2 _).trans (by rw [← hu_eq])
  have hcoerc_x := hcoerc _ hq_r₀
  have hcons := orbit_energy_constant c hlam V hVm hVb S_lin hgen hw_perp_amb ht
  have hup := hC_up_bd (w_perp : TricrystalEnergySpace).ofLp.1
  have hco_sq : ‖(S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1‖ ^ 2 ≤
      C_inv * tricrystalSchrodingerForm c lam V hVm hVb
        (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1
        (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1 := by
    calc ‖(S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1‖ ^ 2
        = δ₀⁻¹ * (δ₀ * ‖(S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1‖ ^ 2) := by
            field_simp [hδ₀.ne']
      _ ≤ δ₀⁻¹ * tricrystalSchrodingerForm c lam V hVm hVb
            (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1
            (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1 :=
            mul_le_mul_of_nonneg_left hcoerc_x (inv_nonneg.mpr hδ₀.le)
      _ ≤ C_inv * tricrystalSchrodingerForm c lam V hVm hVb
            (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1
            (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1 :=
            mul_le_mul_of_nonneg_right hd_le_inv (le_trans (by positivity) hcoerc_x)
  have hv_sq : ‖(S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.2‖ ^ 2 ≤
      C_inv * ‖(S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.2‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) h1_le_inv
  have hform0_nn : ‖w_perp‖ ^ 2 = ‖(w_perp : TricrystalEnergySpace).ofLp.1‖ ^ 2 +
      ‖(w_perp : TricrystalEnergySpace).ofLp.2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 (w_perp : TricrystalEnergySpace)
  have hsq : ‖S_W.realOperator t w_perp‖ ^ 2 ≤ (C_inv * C_e) * ‖w_perp‖ ^ 2 := by
    calc ‖S_W.realOperator t w_perp‖ ^ 2
        = ‖S_lin.realOperator t (w_perp : TricrystalEnergySpace)‖ ^ 2 := by rw [← hsw_coe]; rfl
      _ = ‖(S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1‖ ^ 2 +
            ‖(S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.2‖ ^ 2 :=
            WithLp.prod_norm_sq_eq_of_L2 _
      _ ≤ C_inv * (tricrystalSchrodingerForm c lam V hVm hVb
              (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1
              (S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.1 +
            ‖(S_lin.realOperator t (w_perp : TricrystalEnergySpace)).ofLp.2‖ ^ 2) := by linarith
      _ = C_inv * (tricrystalSchrodingerForm c lam V hVm hVb
              (w_perp : TricrystalEnergySpace).ofLp.1 (w_perp : TricrystalEnergySpace).ofLp.1 +
            ‖(w_perp : TricrystalEnergySpace).ofLp.2‖ ^ 2) := by rw [hcons]
      _ ≤ C_inv * (C_e * ‖(w_perp : TricrystalEnergySpace).ofLp.1‖ ^ 2 +
            C_e * ‖(w_perp : TricrystalEnergySpace).ofLp.2‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_inv_nn
            · exact hup.trans (mul_le_mul_of_nonneg_right hC_up_le (sq_nonneg _))
            · exact le_mul_of_one_le_left (sq_nonneg _) h1_le_e
      _ = (C_inv * C_e) * ‖w_perp‖ ^ 2 := by
            rw [← mul_add, ← hform0_nn]; ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hC_inv_nn hC_e_nn)]
  exact hsq

private lemma norm_sub_smul_sub_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x y z : E) {a b k C : ℝ} (_hC : 0 ≤ C) (ha : |a| ≤ k * C) (hb : |b| ≤ k * C) :
    ‖x - a • y - b • z‖ ≤ (1 + k * (‖y‖ + ‖z‖)) * C + (‖x‖ - C) := by
  have h1 : ‖x - a • y - b • z‖ ≤ ‖x‖ + |a| * ‖y‖ + |b| * ‖z‖ := by
    calc ‖x - a • y - b • z‖
        ≤ ‖x - a • y‖ + ‖b • z‖ := norm_sub_le _ _
      _ ≤ (‖x‖ + ‖a • y‖) + ‖b • z‖ := by gcongr; exact norm_sub_le _ _
      _ = ‖x‖ + |a| * ‖y‖ + |b| * ‖z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |a| * ‖y‖ + |b| * ‖z‖ ≤ k * (‖y‖ + ‖z‖) * C := by
    have ha' := mul_le_mul_of_nonneg_right ha (norm_nonneg y)
    have hb' := mul_le_mul_of_nonneg_right hb (norm_nonneg z)
    nlinarith [norm_nonneg y, norm_nonneg z]
  linarith

private lemma semigroup_decomp_norm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →ₗ[ℝ] E) (w₀ Ψp Ψm wp : E) (αp αm μ t C_sqrt nw₀ : ℝ)
    (hμ : 0 < μ) (ht : 0 ≤ t) (hC_nn : 0 ≤ C_sqrt) (hnw₀ : ‖w₀‖ = nw₀)
    (hdecomp : w₀ = αp • Ψp + αm • Ψm + wp)
    (hTp : T Ψp = Real.exp (μ * t) • Ψp) (hTm : T Ψm = Real.exp (-μ * t) • Ψm)
    (hwp_bd : ‖T wp‖ ≤ C_sqrt * ((1 + (1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖)) * nw₀))
    (hα_sum : |αp| + |αm| ≤ (1 + μ⁻¹) * nw₀) :
    ‖T w₀‖ ≤ ((1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖) + C_sqrt * (1 + (1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖))) *
      Real.exp (μ * t) * nw₀ := by
  have hexp_ge1 : 1 ≤ Real.exp (μ * t) := Real.one_le_exp (mul_nonneg hμ.le ht)
  have hexp_neg : Real.exp (-μ * t) ≤ Real.exp (μ * t) :=
    Real.exp_le_exp.mpr (by nlinarith [hμ.le])
  have htri : ‖T w₀‖ ≤ |αp| * Real.exp (μ * t) * ‖Ψp‖ + |αm| * Real.exp (-μ * t) * ‖Ψm‖ +
      ‖T wp‖ := by
    calc ‖T w₀‖
        = ‖(αp • T Ψp + αm • T Ψm) + T wp‖ := by
            conv_lhs => rw [hdecomp]
            rw [map_add, map_add, map_smul, map_smul]
      _ ≤ ‖αp • T Ψp + αm • T Ψm‖ + ‖T wp‖ := norm_add_le _ _
      _ ≤ (‖αp • T Ψp‖ + ‖αm • T Ψm‖) + ‖T wp‖ := by gcongr; exact norm_add_le _ _
      _ = |αp| * Real.exp (μ * t) * ‖Ψp‖ + |αm| * Real.exp (-μ * t) * ‖Ψm‖ + ‖T wp‖ := by
            simp only [hTp, hTm, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            ring
  have hneg_bd : |αm| * Real.exp (-μ * t) * ‖Ψm‖ ≤ |αm| * Real.exp (μ * t) * ‖Ψm‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_neg (abs_nonneg _)) (norm_nonneg _)
  have hnw₀_nn : 0 ≤ nw₀ := by rw [← hnw₀]; exact norm_nonneg _
  have hwp_exp : ‖T wp‖ ≤ C_sqrt * (1 + (1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖)) * nw₀ * Real.exp (μ * t) := by
    rw [mul_assoc C_sqrt _ nw₀]
    exact hwp_bd.trans (le_mul_of_one_le_right (by positivity) hexp_ge1)
  have hα_pos : |αp| * ‖Ψp‖ + |αm| * ‖Ψm‖ ≤ (1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖) * nw₀ := by
    have h1 : |αp| * ‖Ψp‖ + |αm| * ‖Ψm‖ ≤ |αp| * (‖Ψp‖ + ‖Ψm‖) + |αm| * (‖Ψp‖ + ‖Ψm‖) := by
      gcongr <;> [linarith [norm_nonneg Ψm]; linarith [norm_nonneg Ψp]]
    have h2 : (|αp| + |αm|) * (‖Ψp‖ + ‖Ψm‖) ≤ (1 + μ⁻¹) * nw₀ * (‖Ψp‖ + ‖Ψm‖) :=
      mul_le_mul_of_nonneg_right hα_sum (by positivity)
    linarith
  have hlin : (|αp| * ‖Ψp‖ + |αm| * ‖Ψm‖ +
        C_sqrt * (1 + (1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖)) * nw₀) * Real.exp (μ * t) ≤
      ((1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖) * nw₀ +
        C_sqrt * (1 + (1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖)) * nw₀) * Real.exp (μ * t) := by
    gcongr
  calc ‖T w₀‖
      ≤ |αp| * Real.exp (μ * t) * ‖Ψp‖ + |αm| * Real.exp (μ * t) * ‖Ψm‖ +
          C_sqrt * (1 + (1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖)) * nw₀ * Real.exp (μ * t) :=
          htri.trans (add_le_add (add_le_add le_rfl hneg_bd) hwp_exp)
    _ = (|αp| * ‖Ψp‖ + |αm| * ‖Ψm‖ +
          C_sqrt * (1 + (1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖)) * nw₀) * Real.exp (μ * t) := by ring
    _ ≤ ((1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖) * nw₀ +
          C_sqrt * (1 + (1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖)) * nw₀) * Real.exp (μ * t) := hlin
    _ = ((1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖) + C_sqrt * (1 + (1 + μ⁻¹) * (‖Ψp‖ + ‖Ψm‖))) *
          Real.exp (μ * t) * nw₀ := by ring

private lemma semigroup_growth_bound_dom_step {H_sub : Type*} [NormedAddCommGroup H_sub]
    [InnerProductSpace ℝ H_sub] (ι : H_sub →ₗᵢ[ℝ] TricrystalL2)
    (U_sub : Submodule ℝ TricrystalH1) (W_sub : Submodule ℝ TricrystalEnergySpace)
    (hW_iff : ∀ w : TricrystalEnergySpace, w ∈ W_sub ↔
      w.ofLp.1 ∈ U_sub ∧ w.ofLp.2 ∈ LinearMap.range ι.toLinearMap)
    (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) {lam : ℝ} (hlam : lam ≠ 0)
    (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (L_sub : H_sub →ₗ.[ℝ] H_sub)
    (hdom_to_sub : ∀ u : U_sub,
      ∀ hu : tricrystalH1ToL2CLM (u : TricrystalH1) ∈
        (tricrystalSchrodingerOp c lam V hVm hVb).domain,
      ∃ x : L_sub.domain, ι (x : H_sub) = tricrystalH1ToL2CLM (u : TricrystalH1) ∧
        ι (L_sub x) = tricrystalSchrodingerOp c lam V hVm hVb
          ⟨tricrystalH1ToL2CLM (u : TricrystalH1), hu⟩)
    {ψ₀ : H_sub} (hψ₀ : ψ₀ ∈ L_sub.domain) {lam₀ r₀ μ : ℝ}
    (hμ_pos : 0 < μ) (hμ_sq : μ ^ 2 = -lam₀)
    (hLψ₀ : L_sub ⟨ψ₀, hψ₀⟩ = lam₀ • ψ₀) (hψ₀_len : ‖ι ψ₀‖ = 1)
    {u₀ : U_sub} (hu₀ : tricrystalH1ToL2CLM (u₀ : TricrystalH1) = ι ψ₀)
    (hLu₀_dom : ι ψ₀ ∈ (tricrystalSchrodingerOp c lam V hVm hVb).domain)
    (hLu₀ : tricrystalSchrodingerOp c lam V hVm hVb ⟨ι ψ₀, hLu₀_dom⟩ = ι (L_sub ⟨ψ₀, hψ₀⟩))
    (hgap : ∀ x : L_sub.domain, ⟪(x : H_sub), ψ₀⟫_ℝ = 0 →
      r₀ * ‖(x : H_sub)‖ ^ 2 ≤ ⟪L_sub x, (x : H_sub)⟫_ℝ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hcoerc : ∀ u : TricrystalH1,
      r₀ * ‖tricrystalH1ToL2CLM u‖ ^ 2 ≤ tricrystalSchrodingerForm c lam V hVm hVb u u →
      δ₀ * ‖u‖ ^ 2 ≤ tricrystalSchrodingerForm c lam V hVm hVb u u)
    {C_up C_e C_inv : ℝ}
    (hC_up_bd : ∀ u : TricrystalH1,
      tricrystalSchrodingerForm c lam V hVm hVb u u ≤ C_up * ‖u‖ ^ 2)
    (hC_up_le : C_up ≤ C_e) (h1_le_e : 1 ≤ C_e) (hd_le_inv : δ₀⁻¹ ≤ C_inv)
    (h1_le_inv : 1 ≤ C_inv) (hC_inv_nn : 0 ≤ C_inv) (hC_e_nn : 0 ≤ C_e)
    (S_lin : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hgen : S_lin.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb))
    (hinv : ∀ t : ℝ≥0, ∀ x ∈ W_sub, S_lin t x ∈ W_sub)
    (Ψpos Ψneg : W_sub)
    (hΨpos_coe : (Ψpos : TricrystalEnergySpace) = WithLp.toLp 2 ((u₀ : TricrystalH1), μ • ι ψ₀))
    (hΨneg_coe : (Ψneg : TricrystalEnergySpace) = WithLp.toLp 2 ((u₀ : TricrystalH1), -(μ • ι ψ₀)))
    {t : ℝ} (ht : 0 ≤ t)
    (hΨpos_orb : (S_lin.restrict W_sub hinv).realOperator t Ψpos = Real.exp (μ * t) • Ψpos)
    (hΨneg_orb : (S_lin.restrict W_sub hinv).realOperator t Ψneg = Real.exp (-μ * t) • Ψneg)
    (hΨpos_amb : (Ψpos : TricrystalEnergySpace) ∈ S_lin.domain)
    (hΨneg_amb : (Ψneg : TricrystalEnergySpace) ∈ S_lin.domain)
    {w₀ : W_sub} (hw₀_dom : w₀ ∈ (S_lin.restrict W_sub hinv).domain) :
    ‖(S_lin.restrict W_sub hinv).realOperator t w₀‖ ≤
      ((1 + μ⁻¹) * (‖Ψpos‖ + ‖Ψneg‖) +
        Real.sqrt (C_inv * C_e) * (1 + (1 + μ⁻¹) * (‖Ψpos‖ + ‖Ψneg‖))) *
        Real.exp (μ * t) * ‖w₀‖ := by
  let a : ℝ := ⟪tricrystalH1ToL2CLM (w₀ : TricrystalEnergySpace).ofLp.1, ι ψ₀⟫_ℝ
  let b : ℝ := ⟪(w₀ : TricrystalEnergySpace).ofLp.2, ι ψ₀⟫_ℝ / μ
  let αp : ℝ := (a + b) / 2
  let αm : ℝ := (a - b) / 2
  let w_perp : W_sub := w₀ - αp • Ψpos - αm • Ψneg
  have hw₀_amb : (w₀ : TricrystalEnergySpace) ∈ S_lin.domain :=
    S_lin.coe_mem_domain_of_mem_restrict_domain W_sub hinv hw₀_dom
  have hw_perp_amb : (w_perp : TricrystalEnergySpace) ∈ S_lin.domain := by
    have hcoe : (w_perp : TricrystalEnergySpace) =
        (w₀ : TricrystalEnergySpace) - αp • (Ψpos : TricrystalEnergySpace) -
          αm • (Ψneg : TricrystalEnergySpace) := rfl
    rw [hcoe]
    exact S_lin.domain.sub_mem (S_lin.domain.sub_mem hw₀_amb (S_lin.domain.smul_mem αp hΨpos_amb))
      (S_lin.domain.smul_mem αm hΨneg_amb)
  have ha_le : |a| ≤ ‖w₀‖ := by
    calc |a| ≤ ‖tricrystalH1ToL2CLM (w₀ : TricrystalEnergySpace).ofLp.1‖ * ‖ι ψ₀‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖(w₀ : TricrystalEnergySpace).ofLp.1‖ * 1 := by
          rw [hψ₀_len]; exact mul_le_mul_of_nonneg_right (norm_tricrystalH1ToL2CLM_le _) zero_le_one
      _ ≤ ‖(w₀ : TricrystalEnergySpace)‖ := by
          rw [mul_one, WithLp.prod_norm_eq_of_L2]
          exact Real.le_sqrt_of_sq_le (by
            change ‖(w₀ : TricrystalEnergySpace).ofLp.1‖ ^ 2 ≤
              ‖(w₀ : TricrystalEnergySpace).ofLp.1‖ ^ 2 + ‖(w₀ : TricrystalEnergySpace).ofLp.2‖ ^ 2
            linarith [sq_nonneg ‖(w₀ : TricrystalEnergySpace).ofLp.2‖])
  have hb_le : |b| ≤ μ⁻¹ * ‖w₀‖ := by
    dsimp only [b]; rw [abs_div, abs_of_pos hμ_pos, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hμ_pos.le)
    calc |⟪(w₀ : TricrystalEnergySpace).ofLp.2, ι ψ₀⟫_ℝ|
        ≤ ‖(w₀ : TricrystalEnergySpace).ofLp.2‖ * ‖ι ψ₀‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖(w₀ : TricrystalEnergySpace)‖ := by
          rw [hψ₀_len, mul_one, WithLp.prod_norm_eq_of_L2]
          exact Real.le_sqrt_of_sq_le (by
            change ‖(w₀ : TricrystalEnergySpace).ofLp.2‖ ^ 2 ≤
              ‖(w₀ : TricrystalEnergySpace).ofLp.1‖ ^ 2 + ‖(w₀ : TricrystalEnergySpace).ofLp.2‖ ^ 2
            linarith [sq_nonneg ‖(w₀ : TricrystalEnergySpace).ofLp.1‖])
  have hα_sum_le : |αp| + |αm| ≤ (1 + μ⁻¹) * ‖w₀‖ := by
    have h1 : |(a + b) / 2| ≤ (|a| + |b|) / 2 := by
      rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right (abs_add_le _ _) zero_le_two
    have h2 : |(a - b) / 2| ≤ (|a| + |b|) / 2 := by
      rw [abs_div, abs_two]; exact div_le_div_of_nonneg_right (abs_sub _ _) zero_le_two
    change |(a + b) / 2| + |(a - b) / 2| ≤ (1 + μ⁻¹) * ‖w₀‖; linarith
  have hp0 : ⟪tricrystalH1ToL2CLM (w_perp : TricrystalEnergySpace).ofLp.1, ι ψ₀⟫_ℝ = 0 := by
    have hfst : tricrystalH1ToL2CLM (w_perp : TricrystalEnergySpace).ofLp.1 =
        tricrystalH1ToL2CLM (w₀ : TricrystalEnergySpace).ofLp.1 - (αp + αm) • ι ψ₀ := by
      dsimp only [w_perp]
      simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Prod.fst_sub, Prod.smul_fst, map_sub, map_smul, hΨpos_coe, hΨneg_coe, hu₀]
      rw [add_smul]; abel
    rw [hfst, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, hψ₀_len, one_pow, mul_one]
    dsimp only [αp, αm, a]; ring
  have hq0 : ⟪(w_perp : TricrystalEnergySpace).ofLp.2, ι ψ₀⟫_ℝ = 0 := by
    have hsnd : (w_perp : TricrystalEnergySpace).ofLp.2 =
        (w₀ : TricrystalEnergySpace).ofLp.2 - ((αp - αm) * μ) • ι ψ₀ := by
      dsimp only [w_perp]
      simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, WithLp.ofLp_sub, WithLp.ofLp_smul,
        Prod.snd_sub, Prod.smul_snd, hΨpos_coe, hΨneg_coe, smul_neg, smul_smul]
      rw [sub_mul, sub_smul]; abel
    rw [hsnd, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_self_eq_norm_sq, hψ₀_len, one_pow, mul_one]
    have hmul : ((αp - αm) * μ) = ⟪(w₀ : TricrystalEnergySpace).ofLp.2, ι ψ₀⟫_ℝ := by
      dsimp only [αp, αm, b]; field_simp [hμ_pos.ne']; ring
    rw [hmul, sub_self]
  have hp_zero := perp_orbit_fst_orth ι c hc lam V hVm hVb L_sub hψ₀ hμ_pos hμ_sq hLψ₀ hLu₀_dom
    hLu₀ S_lin hgen hw_perp_amb hp0 hq0 ht
  have hnorm_perp := perp_orbit_norm_le ι U_sub W_sub hW_iff c hlam V hVm hVb L_sub hdom_to_sub
    hgap hδ₀ hcoerc hC_up_bd hC_up_le h1_le_e hd_le_inv h1_le_inv hC_inv_nn hC_e_nn S_lin hgen
    hinv hw_perp_amb ht hp_zero
  have hα1 : |αp| ≤ (1 + μ⁻¹) * ‖w₀‖ := (le_add_of_nonneg_right (abs_nonneg _)).trans hα_sum_le
  have hα2 : |αm| ≤ (1 + μ⁻¹) * ‖w₀‖ := (le_add_of_nonneg_left (abs_nonneg _)).trans hα_sum_le
  have hw_perp_le : ‖w_perp‖ ≤ (1 + (1 + μ⁻¹) * (‖Ψpos‖ + ‖Ψneg‖)) * ‖w₀‖ := by
    have h0 := norm_sub_smul_sub_smul_le w₀ Ψpos Ψneg (norm_nonneg w₀) hα1 hα2
    rwa [sub_self, add_zero] at h0
  have hwp_bd : ‖(S_lin.restrict W_sub hinv).realOperator t w_perp‖ ≤
      Real.sqrt (C_inv * C_e) * ((1 + (1 + μ⁻¹) * (‖Ψpos‖ + ‖Ψneg‖)) * ‖w₀‖) :=
    hnorm_perp.trans (mul_le_mul_of_nonneg_left hw_perp_le (Real.sqrt_nonneg _))
  exact semigroup_decomp_norm_le
    ((S_lin.restrict W_sub hinv).realOperator t).toLinearMap w₀ Ψpos Ψneg w_perp αp αm μ t
    (Real.sqrt (C_inv * C_e)) ‖w₀‖ hμ_pos ht (Real.sqrt_nonneg _) rfl
    (by dsimp only [w_perp]; abel) hΨpos_orb hΨneg_orb hwp_bd hα_sum_le

private lemma semigroup_growth_bound_core {H_sub : Type*} [NormedAddCommGroup H_sub]
    [InnerProductSpace ℝ H_sub] [CompleteSpace H_sub] (ι : H_sub →ₗᵢ[ℝ] TricrystalL2)
    (U_sub : Submodule ℝ TricrystalH1) (W_sub : Submodule ℝ TricrystalEnergySpace)
    (hWc : IsClosed (W_sub : Set TricrystalEnergySpace))
    (hW_iff : ∀ w : TricrystalEnergySpace, w ∈ W_sub ↔
      w.ofLp.1 ∈ U_sub ∧ w.ofLp.2 ∈ LinearMap.range ι.toLinearMap)
    (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) {lam : ℝ} (hlam : lam ≠ 0)
    (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (L_sub : H_sub →ₗ.[ℝ] H_sub)
    (hdom_sub : ∀ ψ : L_sub.domain, ∃ u : U_sub,
      tricrystalH1ToL2CLM (u : TricrystalH1) = ι (ψ : H_sub))
    (hres : ∀ ψ : L_sub.domain, ∃ hL : ι (ψ : H_sub) ∈
        (tricrystalSchrodingerOp c lam V hVm hVb).domain,
      tricrystalSchrodingerOp c lam V hVm hVb ⟨ι (ψ : H_sub), hL⟩ = ι (L_sub ψ))
    (hdom_to_sub : ∀ u : U_sub,
      ∀ hu : tricrystalH1ToL2CLM (u : TricrystalH1) ∈
        (tricrystalSchrodingerOp c lam V hVm hVb).domain,
      ∃ x : L_sub.domain, ι (x : H_sub) = tricrystalH1ToL2CLM (u : TricrystalH1) ∧
        ι (L_sub x) = tricrystalSchrodingerOp c lam V hVm hVb
          ⟨tricrystalH1ToL2CLM (u : TricrystalH1), hu⟩)
    (hSA : IsSelfAdjoint L_sub.complexifyL2) (hmorse : HasMorseIndex L_sub.complexifyL2 hSA 1)
    {lam₀ r₀ : ℝ} (hlam₀ : lam₀ < 0) (hr₀ : 0 < r₀)
    (hmem : (lam₀ : ℂ) ∈ L_sub.complexifyL2.spectrum)
    (hsub : L_sub.complexifyL2.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀)
    (S_lin : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hgen : S_lin.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb))
    (hinv : ∀ t : ℝ≥0, ∀ x ∈ W_sub, S_lin t x ∈ W_sub) :
    ∃ M₀ > 0, ∀ t : ℝ, 0 ≤ t →
      ‖(S_lin.restrict W_sub hinv).realOperator t‖ ≤ M₀ * Real.exp (Real.sqrt (-lam₀) * t) := by
  have : CompleteSpace W_sub := hWc.completeSpace_coe
  let L := tricrystalSchrodingerOp c lam V hVm hVb
  let μ : ℝ := Real.sqrt (-lam₀)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (neg_pos.mpr hlam₀)
  have hμ_sq : μ ^ 2 = -lam₀ := Real.sq_sqrt (neg_nonneg.mpr hlam₀.le)
  obtain ⟨ψ₀, hψ₀, hψ₀_norm, hLψ₀, hgap⟩ :=
    exists_eigenvector_of_morseIndex_one hSA hmorse hlam₀ hr₀ hmem hsub
  obtain ⟨u₀, hu₀⟩ := hdom_sub ⟨ψ₀, hψ₀⟩
  obtain ⟨hLu₀_dom, hLu₀⟩ := hres ⟨ψ₀, hψ₀⟩
  have hu₀_dom : tricrystalH1ToL2CLM (u₀ : TricrystalH1) ∈ L.domain := hu₀ ▸ hLu₀_dom
  have hL_eq : L ⟨tricrystalH1ToL2CLM (u₀ : TricrystalH1), hu₀_dom⟩ = lam₀ • ι ψ₀ := by
    have hs : (⟨tricrystalH1ToL2CLM (u₀ : TricrystalH1), hu₀_dom⟩ : L.domain) =
        ⟨ι ψ₀, hLu₀_dom⟩ := Subtype.ext hu₀
    rw [hs, hLu₀, hLψ₀, map_smul]
  let Ψpos_amb : TricrystalEnergySpace := WithLp.toLp 2 ((u₀ : TricrystalH1), μ • ι ψ₀)
  let Ψneg_amb : TricrystalEnergySpace := WithLp.toLp 2 ((u₀ : TricrystalH1), -(μ • ι ψ₀))
  have hΨpos_W : Ψpos_amb ∈ W_sub :=
    (hW_iff _).mpr ⟨u₀.2, ⟨μ • ψ₀, by change ι (μ • ψ₀) = _; rw [map_smul]⟩⟩
  have hΨneg_W : Ψneg_amb ∈ W_sub :=
    (hW_iff _).mpr ⟨u₀.2, ⟨-(μ • ψ₀), by change ι (-(μ • ψ₀)) = _; rw [map_neg, map_smul]⟩⟩
  let Ψpos : W_sub := ⟨Ψpos_amb, hΨpos_W⟩
  let Ψneg : W_sub := ⟨Ψneg_amb, hΨneg_W⟩
  have hΨpos_dom : Ψpos_amb ∈ (hamiltonianGenerator L).domain := by
    rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff]
    exact ⟨hu₀_dom, ⟨μ • (u₀ : TricrystalH1), by rw [ContinuousLinearMap.coe_coe, map_smul, hu₀]⟩⟩
  have hΨneg_dom : Ψneg_amb ∈ (hamiltonianGenerator L).domain := by
    rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff]
    exact ⟨hu₀_dom, ⟨-(μ • (u₀ : TricrystalH1)), by
      rw [ContinuousLinearMap.coe_coe, map_neg, map_smul, hu₀]⟩⟩
  have hΨpos_amb_dom : (Ψpos : TricrystalEnergySpace) ∈ S_lin.domain := by
    rw [← S_lin.generator_domain, hgen]; exact hΨpos_dom
  have hΨneg_amb_dom : (Ψneg : TricrystalEnergySpace) ∈ S_lin.domain := by
    rw [← S_lin.generator_domain, hgen]; exact hΨneg_dom
  have heigPos_amb : hamiltonianGenerator L ⟨Ψpos_amb, hΨpos_dom⟩ = μ • Ψpos_amb := by
    have hw_eq : Ψpos_amb =
        WithLp.toLp 2 ((u₀ : TricrystalH1), tricrystalH1ToL2CLM (μ • (u₀ : TricrystalH1))) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl (by rw [map_smul, hu₀]))
    have hdom' := hw_eq ▸ hΨpos_dom
    have hsub_pos : (⟨Ψpos_amb, hΨpos_dom⟩ : (hamiltonianGenerator L).domain) =
        ⟨_, hdom'⟩ := Subtype.ext hw_eq
    rw [congrArg (hamiltonianGenerator L) hsub_pos,
      hamiltonianGenerator_apply hu₀_dom hdom', hL_eq]
    apply WithLp.ofLp_injective 2; refine Prod.ext rfl ?_
    change -(lam₀ • ι ψ₀) = μ • (μ • ι ψ₀)
    rw [smul_smul, ← sq, hμ_sq, neg_smul]
  have heigNeg_amb : hamiltonianGenerator L ⟨Ψneg_amb, hΨneg_dom⟩ = (-μ) • Ψneg_amb := by
    have hw_eq : Ψneg_amb =
        WithLp.toLp 2 ((u₀ : TricrystalH1), tricrystalH1ToL2CLM (-(μ • (u₀ : TricrystalH1)))) :=
      WithLp.ofLp_injective 2 (Prod.ext rfl (by rw [map_neg, map_smul, hu₀]))
    have hdom' := hw_eq ▸ hΨneg_dom
    have hsub_neg : (⟨Ψneg_amb, hΨneg_dom⟩ : (hamiltonianGenerator L).domain) =
        ⟨_, hdom'⟩ := Subtype.ext hw_eq
    rw [congrArg (hamiltonianGenerator L) hsub_neg,
      hamiltonianGenerator_apply hu₀_dom hdom', hL_eq]
    apply WithLp.ofLp_injective 2; refine Prod.ext (by simp [Ψneg_amb, neg_smul]) ?_
    change -(lam₀ • ι ψ₀) = (-μ) • -(μ • ι ψ₀)
    rw [smul_neg, neg_smul, neg_neg, smul_smul, ← sq, hμ_sq, neg_smul]
  have horb_eig : ∀ (a : ℝ) (Ψ : W_sub)
      (hΨ : (Ψ : TricrystalEnergySpace) ∈ (hamiltonianGenerator L).domain),
      hamiltonianGenerator L ⟨(Ψ : TricrystalEnergySpace), hΨ⟩ = a • (Ψ : TricrystalEnergySpace) →
      ∀ t : ℝ, 0 ≤ t → S_lin.realOperator t (Ψ : TricrystalEnergySpace) =
        Real.exp (a * t) • (Ψ : TricrystalEnergySpace) := fun a Ψ hΨ heig t ht ↦ by
    let φ : ℝ → TricrystalEnergySpace := fun s ↦ Real.exp (a * s) • (Ψ : TricrystalEnergySpace)
    have hcl : IsClassicalSolution S_lin.generator (Ψ : TricrystalEnergySpace) φ := by
      rw [TauCeti.Semigroups.isClassicalSolution_iff]
      refine ⟨by simp [φ], fun s ↦ (a * Real.exp (a * s)) • (Ψ : TricrystalEnergySpace), ?_,
        fun s _ ↦ ?_⟩
      · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          a).smul continuous_const).continuousOn
      · have hs_dom' : φ s ∈ (hamiltonianGenerator L).domain :=
          (hamiltonianGenerator L).domain.smul_mem _ hΨ
        have hs_dom : φ s ∈ S_lin.generator.domain := hgen ▸ hs_dom'
        have hd : HasDerivAt φ ((a * Real.exp (a * s)) • (Ψ : TricrystalEnergySpace)) s := by
          have h1 := ((hasDerivAt_id s).const_mul a).exp
          exact (h1.congr_deriv (by simp [mul_comm])).smul_const _
        refine ⟨hs_dom, hd.hasDerivWithinAt, ?_⟩
        rw [linearPMap_congr_apply' hgen hs_dom hs_dom',
          show (⟨φ s, hs_dom'⟩ : (hamiltonianGenerator L).domain) =
            Real.exp (a * s) • ⟨_, hΨ⟩ from rfl,
          (hamiltonianGenerator L).map_smul, heig, smul_smul, mul_comm]
    exact (hcl.eq_realOperator ht).symm
  have hΨpos_orb : ∀ t : ℝ, 0 ≤ t →
      (S_lin.restrict W_sub hinv).realOperator t Ψpos = Real.exp (μ * t) • Ψpos :=
    fun t ht ↦ Subtype.ext (by
      rw [StronglyContinuousSemigroup.coe_restrict_realOperator_apply,
        horb_eig μ Ψpos hΨpos_dom heigPos_amb t ht]; rfl)
  have hΨneg_orb : ∀ t : ℝ, 0 ≤ t →
      (S_lin.restrict W_sub hinv).realOperator t Ψneg = Real.exp (-μ * t) • Ψneg :=
    fun t ht ↦ Subtype.ext (by
      rw [StronglyContinuousSemigroup.coe_restrict_realOperator_apply,
        horb_eig (-μ) Ψneg hΨneg_dom heigNeg_amb t ht]; rfl)
  obtain ⟨δ₀, hδ₀, hcoerc⟩ := tricrystalSchrodingerForm_coercive c hc lam V hVm hVb hr₀
  let C_up : ℝ := (∑ j : Fin 3, c j ^ 2 + |lam⁻¹| * ∑ j : Fin 3, c j ^ 2) +
    ‖potentialCLM V hVm hVb‖
  let C_e : ℝ := max C_up 1
  have hC_e : 0 < C_e := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_inv : ℝ := max (δ₀⁻¹) 1
  have hC_inv : 0 < C_inv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ₀_len : ‖ι ψ₀‖ = 1 := (ι.norm_map ψ₀).trans hψ₀_norm
  let M₀ : ℝ := (1 + μ⁻¹) * (‖Ψpos‖ + ‖Ψneg‖) +
    Real.sqrt (C_inv * C_e) * (1 + (1 + μ⁻¹) * (‖Ψpos‖ + ‖Ψneg‖))
  have hM₀ : 0 < M₀ := by
    have : 0 < Real.sqrt (C_inv * C_e) * (1 + (1 + μ⁻¹) * (‖Ψpos‖ + ‖Ψneg‖)) :=
      mul_pos (Real.sqrt_pos.mpr (mul_pos hC_inv hC_e)) (by positivity)
    linarith [show 0 ≤ (1 + μ⁻¹) * (‖Ψpos‖ + ‖Ψneg‖) by positivity]
  refine ⟨M₀, hM₀, fun t ht ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x₀ ↦ ?_⟩
  have hdense : Dense ((S_lin.restrict W_sub hinv).domain : Set W_sub) :=
    (S_lin.restrict W_sub hinv).dense_domain
  have hcont_l : Continuous fun z : W_sub ↦ ‖(S_lin.restrict W_sub hinv).realOperator t z‖ :=
    ((S_lin.restrict W_sub hinv).realOperator t).continuous.norm
  have hcont_r : Continuous fun z : W_sub ↦ M₀ * Real.exp (μ * t) * ‖z‖ :=
    continuous_const.mul continuous_norm
  have hle_dom : ∀ z ∈ (S_lin.restrict W_sub hinv).domain,
      ‖(S_lin.restrict W_sub hinv).realOperator t z‖ ≤ M₀ * Real.exp (μ * t) * ‖z‖ :=
    fun w₀ hw₀_dom ↦ semigroup_growth_bound_dom_step ι U_sub W_sub hW_iff c hc hlam V hVm hVb
      L_sub hdom_to_sub hψ₀ hμ_pos hμ_sq hLψ₀ hψ₀_len hu₀ hLu₀_dom hLu₀
      (fun x hx ↦ (hgap x hx).trans_eq (real_inner_comm _ _)) hδ₀ hcoerc
      (tricrystalSchrodingerForm_upper c lam V hVm hVb) (le_max_left C_up 1) (le_max_right C_up 1)
      (le_max_left δ₀⁻¹ 1) (le_max_right δ₀⁻¹ 1) hC_inv.le hC_e.le S_lin hgen hinv Ψpos Ψneg
      rfl rfl ht (hΨpos_orb t ht) (hΨneg_orb t ht) hΨpos_amb_dom hΨneg_amb_dom hw₀_dom
  have hcl := (isClosed_le hcont_l hcont_r).closure_subset_iff.mpr hle_dom
  rw [hdense.closure_eq] at hcl
  exact hcl (mem_univ x₀)

/-- **Sharp linearized semigroup growth bound on `H¹(Y) × L²(Y)`** (`\cite{HPW82}`, Section 2):
under `(S₁)–(S₃)` (`HasMorseIndex 1`, `σ(L) ⊆ {λ₀} ∪ [r₀, ∞)` with `λ₀ < 0 < r₀`),
`‖S_lin(t)‖ ≤ M₀ exp(√(-λ₀) t)` for all `t ≥ 0`. -/
theorem linearized_semigroup_growth_bound (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) {lam : ℝ}
    (hlam : lam ≠ 0) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (hdom : (tricrystalSchrodingerOp c lam V hVm hVb).domain ≤
      LinearMap.range tricrystalH1ToL2CLM.toLinearMap)
    (hSA : IsSelfAdjoint (tricrystalSchrodingerOp c lam V hVm hVb).complexifyL2)
    (hmorse : HasMorseIndex (tricrystalSchrodingerOp c lam V hVm hVb).complexifyL2 hSA 1)
    {lam₀ r₀ : ℝ} (hlam₀ : lam₀ < 0) (hr₀ : 0 < r₀)
    (hmem : (lam₀ : ℂ) ∈ (tricrystalSchrodingerOp c lam V hVm hVb).complexifyL2.spectrum)
    (hsub : (tricrystalSchrodingerOp c lam V hVm hVb).complexifyL2.spectrum ⊆
      {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀)
    (S_lin : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hgen : S_lin.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb)) :
    ∃ M₀ > 0, ∀ t : ℝ, 0 ≤ t →
      ‖S_lin.realOperator t‖ ≤ M₀ * Real.exp (Real.sqrt (-lam₀) * t) := by
  have hinv : ∀ t : ℝ≥0, ∀ x ∈ (⊤ : Submodule ℝ TricrystalEnergySpace),
      S_lin t x ∈ (⊤ : Submodule ℝ TricrystalEnergySpace) := fun _ _ _ ↦ trivial
  obtain ⟨M₀, hM₀, hbd⟩ := semigroup_growth_bound_core
    (LinearIsometry.id : TricrystalL2 →ₗᵢ[ℝ] TricrystalL2)
    (⊤ : Submodule ℝ TricrystalH1) (⊤ : Submodule ℝ TricrystalEnergySpace) isClosed_univ
    (fun w ↦ by simp) c hc hlam V hVm hVb (tricrystalSchrodingerOp c lam V hVm hVb)
    (fun ψ ↦ by
      obtain ⟨u, hu⟩ := hdom ψ.2
      exact ⟨⟨u, trivial⟩, hu⟩)
    (fun ψ ↦ ⟨ψ.2, rfl⟩)
    (fun _ hu ↦ ⟨⟨_, hu⟩, rfl, rfl⟩)
    hSA hmorse hlam₀ hr₀ hmem hsub S_lin hgen hinv
  refine ⟨M₀, hM₀, fun t ht ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_⟩
  have hS_x : S_lin.realOperator t x =
      (((S_lin.restrict (⊤ : Submodule ℝ TricrystalEnergySpace) hinv).realOperator t
        ⟨x, trivial⟩ : (⊤ : Submodule ℝ TricrystalEnergySpace)) : TricrystalEnergySpace) :=
    (S_lin.coe_restrict_realOperator_apply ⊤ hinv t ⟨x, trivial⟩).symm
  rw [hS_x]
  change ‖(S_lin.restrict (⊤ : Submodule ℝ TricrystalEnergySpace) hinv).realOperator t
    ⟨x, trivial⟩‖ ≤ _
  exact ((S_lin.restrict ⊤ hinv).realOperator t |>.le_opNorm ⟨x, trivial⟩).trans
    (mul_le_mul_of_nonneg_right (hbd t ht) (norm_nonneg _))

/-- **Sharp linearized semigroup growth bound on `symmetricEnergySubspace`** (`R`):
for any symmetric reduction `L_sub` with Morse index `1` and spectral gap `r₀ > 0`,
`‖(S_lin.restrict symmetricEnergySubspace hinv).realOperator t‖ ≤ M₀ exp(√(-λ₀) t)`. -/
theorem symmetric_linearized_semigroup_growth_bound {H_sub : Type*} [NormedAddCommGroup H_sub]
    [InnerProductSpace ℝ H_sub] [CompleteSpace H_sub] (ι : H_sub →ₗᵢ[ℝ] TricrystalL2)
    (hι_rng : LinearMap.range ι.toLinearMap = symmetricL2Subspace)
    (c : Fin 3 → ℝ) (hc : ∀ j, c j ≠ 0) {lam : ℝ} (hlam : lam ≠ 0)
    (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (L_sub : H_sub →ₗ.[ℝ] H_sub)
    (hdom_sub : ∀ ψ : L_sub.domain, ∃ u : symmetricH1Subspace,
      tricrystalH1ToL2CLM (u : TricrystalH1) = ι (ψ : H_sub))
    (hres : ∀ ψ : L_sub.domain, ∃ hL : ι (ψ : H_sub) ∈
        (tricrystalSchrodingerOp c lam V hVm hVb).domain,
      tricrystalSchrodingerOp c lam V hVm hVb ⟨ι (ψ : H_sub), hL⟩ = ι (L_sub ψ))
    (hdom_to_sub : ∀ u : symmetricH1Subspace,
      ∀ hu : tricrystalH1ToL2CLM (u : TricrystalH1) ∈
        (tricrystalSchrodingerOp c lam V hVm hVb).domain,
      ∃ x : L_sub.domain, ι (x : H_sub) = tricrystalH1ToL2CLM (u : TricrystalH1) ∧
        ι (L_sub x) = tricrystalSchrodingerOp c lam V hVm hVb
          ⟨tricrystalH1ToL2CLM (u : TricrystalH1), hu⟩)
    (hSA : IsSelfAdjoint L_sub.complexifyL2) (hmorse : HasMorseIndex L_sub.complexifyL2 hSA 1)
    {lam₀ r₀ : ℝ} (hlam₀ : lam₀ < 0) (hr₀ : 0 < r₀)
    (hmem : (lam₀ : ℂ) ∈ L_sub.complexifyL2.spectrum)
    (hsub : L_sub.complexifyL2.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀)
    (S_lin : StronglyContinuousSemigroup TricrystalEnergySpace)
    (hgen : S_lin.generator = hamiltonianGenerator (tricrystalSchrodingerOp c lam V hVm hVb))
    (hinv : ∀ t : ℝ≥0, ∀ x ∈ symmetricEnergySubspace, S_lin t x ∈ symmetricEnergySubspace) :
    ∃ M₀ > 0, ∀ t : ℝ, 0 ≤ t →
      ‖(S_lin.restrict symmetricEnergySubspace hinv).realOperator t‖ ≤
        M₀ * Real.exp (Real.sqrt (-lam₀) * t) :=
  semigroup_growth_bound_core ι symmetricH1Subspace symmetricEnergySubspace
    isClosed_symmetricEnergySubspace (fun w ↦ by
      rw [mem_symmetricEnergySubspace_iff, hι_rng])
    c hc hlam V hVm hVb L_sub hdom_sub hres hdom_to_sub hSA hmorse hlam₀ hr₀ hmem hsub
    S_lin hgen hinv

end Papers.arxiv_2104_09911

end
