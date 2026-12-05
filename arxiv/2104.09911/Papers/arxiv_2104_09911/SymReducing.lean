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

public import PaperLib.Analysis.UnboundedOperator.EssentialSpectrum
public import Papers.arxiv_2104_09911.AntiKinkEssentialKer
public import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Reducing

import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent

/-!
# Permutation-Symmetric Reducing Subspace Theory for `L_λ`

General reducing-subspace machinery for `symmetricL2Subspace` (`C₁`), used in Subsection 3.2.3
(`Proposition \ref{Appanti}`) and Theorem `\ref{trimain}` part 2 from Angulo Pava & Plaza
(`arXiv:2104.09911`):

1. **Symmetric projection & orthogonal complement**: `symAvgCLM`,
   `symmetricL2Subspace_starProjection_eq`, and `mem_symmetricL2Subspace_orthogonal_iff`
   (`v ∈ C₁ᗮ ↔ v₀ + v₁ + v₂ = 0`).
2. **Reducing tricrystal Schrödinger operator**: `isReducing_tricrystalSchrodingerOp_sym`,
   `tricrystalSchrodingerSymOp`, `isSelfAdjoint_tricrystalSchrodingerSymOp_complexifyL2`,
   and domain/operator bridges for `nonlinear_instability_of_symmetric`.
3. **General reducing-subspace spectral transfer**: `resolvent_restrict_complexifyL2_eq`,
   `norm_resolvent_restrict_sub_le`, `hasLowerBound_restrict_complexifyL2`,
   `nonDiscreteSpectrum_restrict_complexifyL2_subset`, and
   `finiteDimensional_and_finrank_negProj_restrict_le`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p Wkp)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2SecondDerivL halfLineH2Val halfLineH2ValueL)

/-! ### 1. Orthogonal Projection onto `symmetricL2Subspace` (`C₁`) -/

/-- Orthogonal averaging projection onto `symmetricL2Subspace` (`C₁`). -/
def symAvgCLM : TricrystalL2 →L[ℝ] TricrystalL2 where
  toFun u := WithLp.toLp 2 fun _ ↦ (1 / 3 : ℝ) • (u 0 + u 1 + u 2)
  map_add' u v := by
    ext j : 1
    simp only [PiLp.add_apply, ← smul_add]
    congr 1; abel
  map_smul' r u := by
    ext j : 1
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_add, smul_comm r (1 / 3 : ℝ)]
  cont := by
    refine (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ ↦ (continuous_const_smul (1 / 3 : ℝ)).comp ?_)
    exact ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)).add
      (PiLp.continuous_apply 2 _ 2)

theorem symAvgCLM_apply (u : TricrystalL2) (j : Fin 3) :
    symAvgCLM u j = (1 / 3 : ℝ) • (u 0 + u 1 + u 2) := by
  rw [symAvgCLM]; rfl

lemma mem_symmetricL2Subspace_orthogonal_iff (v : TricrystalL2) :
    v ∈ symmetricL2Subspaceᗮ ↔ v 0 + v 1 + v 2 = 0 := by
  rw [Submodule.mem_orthogonal']
  constructor
  · intro hv
    let w : TricrystalL2 := WithLp.toLp 2 fun _ ↦ v 0 + v 1 + v 2
    have hw : w ∈ symmetricL2Subspace := (mem_symmetricL2Subspace_iff w).mpr ⟨rfl, rfl⟩
    have h0 := hv w hw
    rw [tricrystalL2_inner_eq, Fin.sum_univ_three] at h0
    dsimp only [w] at h0
    change ⟪v 0, v 0 + v 1 + v 2⟫_ℝ + ⟪v 1, v 0 + v 1 + v 2⟫_ℝ +
      ⟪v 2, v 0 + v 1 + v 2⟫_ℝ = 0 at h0
    rw [← inner_add_left, ← inner_add_left, inner_self_eq_zero] at h0
    exact h0
  · intro hsum w hw
    obtain ⟨hw01, hw12⟩ := (mem_symmetricL2Subspace_iff w).mp hw
    have hw2 : w 2 = w 0 := (hw01.trans hw12).symm
    rw [tricrystalL2_inner_eq, Fin.sum_univ_three, ← hw01, hw2, ← inner_add_left,
      ← inner_add_left, hsum, inner_zero_left]

lemma symmetricL2Subspace_starProjection_eq (u : TricrystalL2) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    symmetricL2Subspace.starProjection u = symAvgCLM u := by
  let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  have hmem_avg : symAvgCLM u ∈ symmetricL2Subspace :=
    (mem_symmetricL2Subspace_iff _).mpr ⟨rfl, rfl⟩
  have hsub_orth : symAvgCLM u - u ∈ symmetricL2Subspaceᗮ := by
    rw [mem_symmetricL2Subspace_orthogonal_iff]
    simp only [PiLp.sub_apply, symAvgCLM_apply]
    module
  have hproj_orth : u - symmetricL2Subspace.starProjection u ∈ symmetricL2Subspaceᗮ :=
    Submodule.sub_starProjection_mem_orthogonal u
  have hdiff_sub : symAvgCLM u - symmetricL2Subspace.starProjection u ∈ symmetricL2Subspace :=
    symmetricL2Subspace.sub_mem hmem_avg
      (Submodule.starProjection_apply_mem (U := symmetricL2Subspace) u)
  have hdiff_orth : symAvgCLM u - symmetricL2Subspace.starProjection u ∈ symmetricL2Subspaceᗮ := by
    have heq : symAvgCLM u - symmetricL2Subspace.starProjection u =
        (symAvgCLM u - u) + (u - symmetricL2Subspace.starProjection u) := by abel
    rw [heq]
    exact symmetricL2Subspaceᗮ.add_mem hsub_orth hproj_orth
  have h0 : symAvgCLM u - symmetricL2Subspace.starProjection u = 0 :=
    (inner_self_eq_zero (𝕜 := ℝ)).mp
      ((Submodule.mem_orthogonal' _ _).mp hdiff_orth _ hdiff_sub)
  exact (sub_eq_zero.mp h0).symm

/-! ### 2. Reducing Tricrystal Schrödinger Operator on `C₁` -/

theorem isReducing_tricrystalSchrodingerOp_sym
    {c : Fin 3 → ℝ} (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (hV₀₁ : V 0 =ᵐ[volume.restrict (Ioi 0)] V 1)
    (hV₁₂ : V 1 =ᵐ[volume.restrict (Ioi 0)] V 2) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    (tricrystalSchrodingerOp c lam V hVm hVb).IsReducing symmetricL2Subspace := by
  let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  have hc_eq : ∀ j : Fin 3, c j = c 0 := fun j ↦ by
    fin_cases j; exacts [rfl, hc₀₁.symm, (hc₀₁.trans hc₁₂).symm]
  have hV_eq : ∀ j : Fin 3, V j =ᵐ[volume.restrict (Ioi 0)] V 0 := fun j ↦ by
    fin_cases j; exacts [EventuallyEq.rfl, hV₀₁.symm, hV₁₂.symm.trans hV₀₁.symm]
  let L := tricrystalSchrodingerOp c lam V hVm hVb
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [symmetricL2Subspace_starProjection_eq]
    rw [tricrystalSchrodingerOp_domain, mem_tricrystalDeltaPrimeDom_iff] at hx ⊢
    obtain ⟨u, hu, rfl⟩ := hx
    let uAvg : TricrystalH2 := WithLp.toLp 2 fun _ ↦ (1 / 3 : ℝ) • (u 0 + u 1 + u 2)
    refine ⟨uAvg, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [uAvg, hc_eq 1]
    · simp only [uAvg, hc_eq 1, hc_eq 2]
    · have hval : ∀ j : Fin 3, c j * halfLineH2Val (uAvg j) 0 =
          (1 / 3 : ℝ) * (c 0 * halfLineH2Val (u 0) 0 + c 1 * halfLineH2Val (u 1) 0 +
            c 2 * halfLineH2Val (u 2) 0) := fun j ↦ by
        change c j * halfLineH2Val ((1 / 3 : ℝ) • (u 0 + u 1 + u 2)) 0 = _
        rw [TauCeti.Wkp.halfLineH2Val_smul, TauCeti.Wkp.halfLineH2Val_add,
          TauCeti.Wkp.halfLineH2Val_add, hc_eq j]
        rw [hc_eq 1, hc_eq 2]
        ring
      have hderiv0 : c 0 * halfLineH2Deriv (uAvg 0) 0 = c 0 * halfLineH2Deriv (u 0) 0 := by
        change c 0 * halfLineH2Deriv ((1 / 3 : ℝ) • (u 0 + u 1 + u 2)) 0 = _
        rw [TauCeti.Wkp.halfLineH2Deriv_smul, TauCeti.Wkp.halfLineH2Deriv_add,
          TauCeti.Wkp.halfLineH2Deriv_add]
        have hd1 : c 0 * halfLineH2Deriv (u 1) 0 = c 0 * halfLineH2Deriv (u 0) 0 := by
          have := hu.1.symm; rwa [hc_eq 1] at this
        have hd2 : c 0 * halfLineH2Deriv (u 2) 0 = c 0 * halfLineH2Deriv (u 0) 0 := by
          have := (hu.1.trans hu.2.1).symm; rwa [hc_eq 2] at this
        linarith
      rw [Fin.sum_univ_three, hval 0, hval 1, hval 2, hderiv0]
      have hkirch := hu.2.2
      rw [Fin.sum_univ_three] at hkirch
      linarith
    · ext j : 1
      rw [tricrystalH2ToL2CLM_apply, symAvgCLM_apply, tricrystalH2ToL2CLM_apply,
        tricrystalH2ToL2CLM_apply, tricrystalH2ToL2CLM_apply]
      change halfLineH2ValueL ((1 / 3 : ℝ) • (u 0 + u 1 + u 2)) = _
      rw [map_smul, map_add, map_add]
  · rw [LinearPMap.isInvariant_iff]
    intro x hx
    have hx_dom : (x : TricrystalL2) ∈ tricrystalDeltaPrimeDom c lam := by
      simpa only [L, tricrystalSchrodingerOp_domain] using x.2
    obtain ⟨u, _, hu_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp hx_dom
    have hx_sym := (mem_symmetricL2Subspace_iff _).mp hx
    have hu01 : u 0 = u 1 := injective_halfLineH2ValueL <| by
      have := congrArg (fun z : TricrystalL2 ↦ z 0) hu_eq
      have h1 := congrArg (fun z : TricrystalL2 ↦ z 1) hu_eq
      simpa only [tricrystalH2ToL2CLM_apply] using this.trans (hx_sym.1.trans h1.symm)
    have hu12 : u 1 = u 2 := injective_halfLineH2ValueL <| by
      have h1 := congrArg (fun z : TricrystalL2 ↦ z 1) hu_eq
      have h2 := congrArg (fun z : TricrystalL2 ↦ z 2) hu_eq
      simpa only [tricrystalH2ToL2CLM_apply] using h1.trans (hx_sym.2.trans h2.symm)
    have hx_m : tricrystalH2ToL2CLM u ∈ L.domain := hu_eq.symm ▸ x.2
    have hLx : L x = potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) +
        tricrystalSecondDerivCLM c u := by
      rw [show x = ⟨tricrystalH2ToL2CLM u, hx_m⟩ from Subtype.ext hu_eq.symm]
      exact tricrystalSchrodingerOp_apply hx_m
    rw [hLx, mem_symmetricL2Subspace_iff]
    have hpot : ∀ j : Fin 3, potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) j =
        potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 0 := fun j ↦ by
      apply Lp.ext
      filter_upwards [ae_hl.mpr (potentialCLM_apply_ae V hVm hVb (tricrystalH2ToL2CLM u) j),
        ae_hl.mpr (potentialCLM_apply_ae V hVm hVb (tricrystalH2ToL2CLM u) 0),
        ae_hl.mpr (hV_eq j)] with t hj h0 hv
      rw [hj, h0, hv, tricrystalH2ToL2CLM_apply, tricrystalH2ToL2CLM_apply]
      have huj : u j = u 0 := by
        fin_cases j; exacts [rfl, hu01.symm, (hu01.trans hu12).symm]
      rw [huj]
    have hsec : ∀ j : Fin 3, tricrystalSecondDerivCLM c u j =
        tricrystalSecondDerivCLM c u 0 := fun j ↦ by
      rw [tricrystalSecondDerivCLM_apply, tricrystalSecondDerivCLM_apply, hc_eq j]
      have huj : u j = u 0 := by
        fin_cases j; exacts [rfl, hu01.symm, (hu01.trans hu12).symm]
      rw [huj]
    exact ⟨by simp [hpot 1, hsec 1], by simp [hpot 1, hpot 2, hsec 1, hsec 2]⟩
  · rw [LinearPMap.isInvariant_iff]
    intro x hx
    have hx_dom : (x : TricrystalL2) ∈ tricrystalDeltaPrimeDom c lam := by
      simpa only [L, tricrystalSchrodingerOp_domain] using x.2
    obtain ⟨u, _, hu_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp hx_dom
    have hsum_L2 : tricrystalH2ToL2CLM u 0 + tricrystalH2ToL2CLM u 1 +
        tricrystalH2ToL2CLM u 2 = 0 := by
      have hx0 := (mem_symmetricL2Subspace_orthogonal_iff (x : TricrystalL2)).mp hx
      rwa [← hu_eq] at hx0
    have hsum_H2 : u 0 + u 1 + u 2 = 0 := injective_halfLineH2ValueL <| by
      simpa only [tricrystalH2ToL2CLM_apply, map_add, map_zero] using hsum_L2
    have hx_m : tricrystalH2ToL2CLM u ∈ L.domain := hu_eq.symm ▸ x.2
    have hLx : L x = potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) +
        tricrystalSecondDerivCLM c u := by
      rw [show x = ⟨tricrystalH2ToL2CLM u, hx_m⟩ from Subtype.ext hu_eq.symm]
      exact tricrystalSchrodingerOp_apply hx_m
    rw [hLx, mem_symmetricL2Subspace_orthogonal_iff]
    have hpot_sum : potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 0 +
        potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 1 +
        potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 2 = 0 := by
      apply Lp.ext
      filter_upwards [ae_hl.mp (Lp.coeFn_add
          (potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 0 +
            potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 1)
          (potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 2)),
        ae_hl.mp (Lp.coeFn_add (potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 0)
          (potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 1)),
        ae_hl.mpr (potentialCLM_apply_ae V hVm hVb (tricrystalH2ToL2CLM u) 0),
        ae_hl.mpr (potentialCLM_apply_ae V hVm hVb (tricrystalH2ToL2CLM u) 1),
        ae_hl.mpr (potentialCLM_apply_ae V hVm hVb (tricrystalH2ToL2CLM u) 2),
        ae_hl.mpr hV₀₁, ae_hl.mpr hV₁₂,
        ae_hl.mp (Lp.coeFn_add ((tricrystalH2ToL2CLM u 0) + (tricrystalH2ToL2CLM u 1))
          (tricrystalH2ToL2CLM u 2)),
        ae_hl.mp (Lp.coeFn_add (tricrystalH2ToL2CLM u 0) (tricrystalH2ToL2CLM u 1)),
        ae_hl.mp (Lp.ext_iff.mp hsum_L2),
        ae_hl.mp (Lp.coeFn_zero ℝ 2 (volume.restrict (TauCeti.W1p.halfLineOpens : Set ℝ)))] with
          t ha12 ha01 hp0 hp1 hp2 hv01 hv12 hu12 hu01 hsum_t hz
      rw [ha12, Pi.add_apply, ha01, Pi.add_apply, hp0, hp1, hp2, hz, Pi.zero_apply, ← hv12,
        ← hv01]
      have hu_t : (tricrystalH2ToL2CLM u 0 : ℝ → ℝ) t + (tricrystalH2ToL2CLM u 1 : ℝ → ℝ) t +
          (tricrystalH2ToL2CLM u 2 : ℝ → ℝ) t = 0 := by
        have hst : ((tricrystalH2ToL2CLM u 0 + tricrystalH2ToL2CLM u 1 +
            tricrystalH2ToL2CLM u 2 : HalfLineL2) : ℝ → ℝ) t = 0 := by
          rw [hsum_t, hz, Pi.zero_apply]
        rwa [hu12, Pi.add_apply, hu01, Pi.add_apply] at hst
      calc V 0 t * (tricrystalH2ToL2CLM u 0 : ℝ → ℝ) t +
            V 0 t * (tricrystalH2ToL2CLM u 1 : ℝ → ℝ) t +
            V 0 t * (tricrystalH2ToL2CLM u 2 : ℝ → ℝ) t
          = V 0 t * ((tricrystalH2ToL2CLM u 0 : ℝ → ℝ) t +
              (tricrystalH2ToL2CLM u 1 : ℝ → ℝ) t +
              (tricrystalH2ToL2CLM u 2 : ℝ → ℝ) t) := by ring
        _ = 0 := by rw [hu_t, mul_zero]
    have hsec_sum : tricrystalSecondDerivCLM c u 0 + tricrystalSecondDerivCLM c u 1 +
        tricrystalSecondDerivCLM c u 2 = 0 := by
      simp only [tricrystalSecondDerivCLM_apply, hc_eq 1, hc_eq 2, ← smul_add,
        ← map_add, hsum_H2, map_zero, smul_zero]
    simp only [PiLp.add_apply]
    calc (potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 0 + tricrystalSecondDerivCLM c u 0) +
          (potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 1 + tricrystalSecondDerivCLM c u 1) +
          (potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 2 + tricrystalSecondDerivCLM c u 2)
        = (potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 0 +
            potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 1 +
            potentialCLM V hVm hVb (tricrystalH2ToL2CLM u) 2) +
          (tricrystalSecondDerivCLM c u 0 + tricrystalSecondDerivCLM c u 1 +
            tricrystalSecondDerivCLM c u 2) := by abel
      _ = 0 := by rw [hpot_sum, hsec_sum, add_zero]

/-- Self-adjoint restriction of `tricrystalSchrodingerOp` to `symmetricL2Subspace` (`C₁`). -/
def tricrystalSchrodingerSymOp {c : Fin 3 → ℝ} (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ)
    (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (hV₀₁ : V 0 =ᵐ[volume.restrict (Ioi 0)] V 1)
    (hV₁₂ : V 1 =ᵐ[volume.restrict (Ioi 0)] V 2) :
    symmetricL2Subspace →ₗ.[ℝ] symmetricL2Subspace :=
  let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  (tricrystalSchrodingerOp c lam V hVm hVb).restrict
    (isReducing_tricrystalSchrodingerOp_sym hc₀₁ hc₁₂ lam V hVm hVb hV₀₁ hV₁₂).isInvariant.apply_mem

lemma isSelfAdjoint_tricrystalSchrodingerSymOp_complexifyL2 {c : Fin 3 → ℝ} (hc : ∀ j, c j ≠ 0)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (hV₀₁ : V 0 =ᵐ[volume.restrict (Ioi 0)] V 1)
    (hV₁₂ : V 1 =ᵐ[volume.restrict (Ioi 0)] V 2) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    IsSelfAdjoint
      (tricrystalSchrodingerSymOp hc₀₁ hc₁₂ lam V hVm hVb hV₀₁ hV₁₂).complexifyL2 := by
  have _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  rw [LinearPMap.isSelfAdjoint_complexifyL2_iff]
  have hT_SA : IsSelfAdjoint (tricrystalSchrodingerOp c lam V hVm hVb) := by
    rw [tricrystalSchrodingerOp_eq_vadd]
    exact LinearPMap.isSelfAdjoint_perturb_bounded
      (isSelfAdjoint_tricrystalLaplacianExt c hc lam) (isSelfAdjoint_potentialCLM V hVm hVb)
  exact (isReducing_tricrystalSchrodingerOp_sym hc₀₁ hc₁₂ lam V hVm hVb hV₀₁
    hV₁₂).isSelfAdjoint_restrict hT_SA

lemma tricrystalSchrodingerSymOp_bridges {c : Fin 3 → ℝ} (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2)
    (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (hV₀₁ : V 0 =ᵐ[volume.restrict (Ioi 0)] V 1)
    (hV₁₂ : V 1 =ᵐ[volume.restrict (Ioi 0)] V 2) :
    let L := tricrystalSchrodingerOp c lam V hVm hVb
    let L_sym := tricrystalSchrodingerSymOp hc₀₁ hc₁₂ lam V hVm hVb hV₀₁ hV₁₂
    (∀ ψ : L_sym.domain, ∃ u : symmetricH1Subspace,
      tricrystalH1ToL2CLM (u : TricrystalH1) = ((ψ : symmetricL2Subspace) : TricrystalL2)) ∧
    (∀ ψ : L_sym.domain, ∃ hL : ((ψ : symmetricL2Subspace) : TricrystalL2) ∈ L.domain,
      L ⟨((ψ : symmetricL2Subspace) : TricrystalL2), hL⟩ =
        ((L_sym ψ : symmetricL2Subspace) : TricrystalL2)) ∧
    (∀ u : symmetricH1Subspace,
      ∀ hu : tricrystalH1ToL2CLM (u : TricrystalH1) ∈ L.domain,
        ∃ x : L_sym.domain,
          ((x : symmetricL2Subspace) : TricrystalL2) = tricrystalH1ToL2CLM (u : TricrystalH1) ∧
          ((L_sym x : symmetricL2Subspace) : TricrystalL2) =
            L ⟨tricrystalH1ToL2CLM (u : TricrystalH1), hu⟩) := by
  intro L L_sym
  refine ⟨fun ψ ↦ ?_, fun ψ ↦ ?_, fun u hu ↦ ?_⟩
  · have hmem : ((ψ : symmetricL2Subspace) : TricrystalL2) ∈ L.domain :=
      (LinearPMap.mem_restrict_domain _).1 ψ.2
    obtain ⟨w, _, hw⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp
      (tricrystalSchrodingerOp_domain c lam V hVm hVb ▸ hmem)
    have hsym := (mem_symmetricL2Subspace_iff _).mp (ψ : symmetricL2Subspace).2
    have hw01 : w 0 = w 1 := injective_halfLineH2ValueL <| by
      have e0 := congrArg (fun z : TricrystalL2 ↦ z 0) hw
      have e1 := congrArg (fun z : TricrystalL2 ↦ z 1) hw
      simpa only [tricrystalH2ToL2CLM_apply] using e0.trans (hsym.1.trans e1.symm)
    have hw12 : w 1 = w 2 := injective_halfLineH2ValueL <| by
      have e1 := congrArg (fun z : TricrystalL2 ↦ z 1) hw
      have e2 := congrArg (fun z : TricrystalL2 ↦ z 2) hw
      simpa only [tricrystalH2ToL2CLM_apply] using e1.trans (hsym.2.trans e2.symm)
    refine ⟨⟨tricrystalH2ToH1CLM w, (mem_symmetricH1Subspace_iff _).mpr ?_⟩, ?_⟩
    · simp [tricrystalH2ToH1CLM_apply, hw01, hw12]
    · ext j : 1
      rw [tricrystalH1ToL2CLM_apply, tricrystalH2ToH1CLM_apply, ← hw, tricrystalH2ToL2CLM_apply,
        TauCeti.Wkp.halfLineH2ValueL_apply]
  · have hmem : ((ψ : symmetricL2Subspace) : TricrystalL2) ∈ L.domain :=
      (LinearPMap.mem_restrict_domain _).1 ψ.2
    exact ⟨hmem, (LinearPMap.coe_restrict_apply _ ψ).symm⟩
  · have husym : tricrystalH1ToL2CLM (u : TricrystalH1) ∈ symmetricL2Subspace := by
      have hu1 := (mem_symmetricH1Subspace_iff _).mp u.2
      rw [mem_symmetricL2Subspace_iff]
      simp [tricrystalH1ToL2CLM_apply, hu1.1, hu1.2]
    let x_sub : symmetricL2Subspace := ⟨tricrystalH1ToL2CLM (u : TricrystalH1), husym⟩
    have hx_dom : x_sub ∈ L_sym.domain := (LinearPMap.mem_restrict_domain _).2 hu
    exact ⟨⟨x_sub, hx_dom⟩, rfl, LinearPMap.coe_restrict_apply _ ⟨x_sub, hx_dom⟩⟩

/-! ### 3. General Reducing Subspace Complexification Spectral Transfer -/

/-- Canonical isometric inclusion `U_ℂ →ₗᵢ[ℂ] H_ℂ` of complexified subspaces. -/
def subComplexIncl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) :
    WithLp 2 (Complexification U) →ₗᵢ[ℂ] WithLp 2 (Complexification H) where
  toLinearMap := U.subtypeL.complexifyL2.toLinearMap
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq]
    change ‖((U.subtypeL.complexifyL2 z).ofLp.re : H)‖ ^ 2 +
        ‖((U.subtypeL.complexifyL2 z).ofLp.im : H)‖ ^ 2 = _
    simp

/-- Orthogonal projection `H_ℂ →L[ℂ] U_ℂ` induced by `U.orthogonalProjectionOnto`. -/
def subComplexProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) [CompleteSpace U] :
    WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification U) :=
  U.orthogonalProjectionOnto.complexifyL2

private lemma subComplexIncl_apply_re {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) (z : WithLp 2 (Complexification U)) :
    (subComplexIncl U z).ofLp.re = (z.ofLp.re : H) := by
  change (U.subtypeL.complexifyL2 z).ofLp.re = _
  simp

private lemma subComplexIncl_apply_im {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) (z : WithLp 2 (Complexification U)) :
    (subComplexIncl U z).ofLp.im = (z.ofLp.im : H) := by
  change (U.subtypeL.complexifyL2 z).ofLp.im = _
  simp

private lemma subComplexProj_apply_re {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) [CompleteSpace U] (z : WithLp 2 (Complexification H)) :
    (subComplexProj U z).ofLp.re = U.orthogonalProjectionOnto z.ofLp.re := by
  rw [subComplexProj, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re]

private lemma subComplexProj_apply_im {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) [CompleteSpace U] (z : WithLp 2 (Complexification H)) :
    (subComplexProj U z).ofLp.im = U.orthogonalProjectionOnto z.ofLp.im := by
  rw [subComplexProj, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_im]

lemma subComplexProj_comp_subComplexIncl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (U : Submodule ℝ H) [CompleteSpace U] :
    (subComplexProj U).comp (subComplexIncl U).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (WithLp 2 (Complexification U)) := by
  ext1 z
  apply WithLp.ofLp_injective 2
  apply Complexification.ext
  · change (subComplexProj U (subComplexIncl U z)).ofLp.re = z.ofLp.re
    rw [subComplexProj_apply_re, subComplexIncl_apply_re]
    exact U.orthogonalProjectionOnto_mem_subspace_eq_self z.ofLp.re
  · change (subComplexProj U (subComplexIncl U z)).ofLp.im = z.ofLp.im
    rw [subComplexProj_apply_im, subComplexIncl_apply_im]
    exact U.orthogonalProjectionOnto_mem_subspace_eq_self z.ofLp.im

lemma norm_subComplexProj_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Submodule ℝ H) [CompleteSpace U] :
    ‖subComplexProj U‖ ≤ 1 := by
  rw [subComplexProj, ContinuousLinearMap.norm_complexifyL2]
  exact U.orthogonalProjectionOnto_norm_le

private lemma subComplexIncl_intertwines {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Submodule ℝ H} {A : H →ₗ.[ℝ] H} (hU : A.IsInvariant U) :
    (A.restrict hU.apply_mem).complexifyL2.Intertwines A.complexifyL2
      (subComplexIncl U).toContinuousLinearMap := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hx := ((A.restrict hU.apply_mem).mem_complexifyL2_domain _).mp x.2
    rw [LinearPMap.mem_complexifyL2_domain]
    change (subComplexIncl U (x : WithLp 2 (Complexification U))).ofLp.re ∈ A.domain ∧
      (subComplexIncl U (x : WithLp 2 (Complexification U))).ofLp.im ∈ A.domain
    rw [subComplexIncl_apply_re, subComplexIncl_apply_im]
    exact ⟨(LinearPMap.mem_restrict_domain _).1 hx.1, (LinearPMap.mem_restrict_domain _).1 hx.2⟩
  · apply WithLp.ofLp_injective 2
    apply Complexification.ext
    · change (subComplexIncl U ((A.restrict hU.apply_mem).complexifyL2 x)).ofLp.re =
        (A.complexifyL2 ⟨subComplexIncl U x, _⟩).ofLp.re
      rw [subComplexIncl_apply_re, LinearPMap.complexifyL2_apply_re,
        LinearPMap.complexifyL2_apply_re, LinearPMap.coe_restrict_apply]
      congr 1; exact Subtype.ext (subComplexIncl_apply_re U (x : _)).symm
    · change (subComplexIncl U ((A.restrict hU.apply_mem).complexifyL2 x)).ofLp.im =
        (A.complexifyL2 ⟨subComplexIncl U x, _⟩).ofLp.im
      rw [subComplexIncl_apply_im, LinearPMap.complexifyL2_apply_im,
        LinearPMap.complexifyL2_apply_im, LinearPMap.coe_restrict_apply]
      congr 1; exact Subtype.ext (subComplexIncl_apply_im U (x : _)).symm

private lemma subComplexProj_intertwines {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Submodule ℝ H} [CompleteSpace U]
    {A : H →ₗ.[ℝ] H} (hR : A.IsReducing U) :
    A.complexifyL2.Intertwines (A.restrict hR.isInvariant.apply_mem).complexifyL2
      (subComplexProj U) := by
  have hreal_apply : ∀ y : A.domain, ∀ hpy : U.orthogonalProjectionOnto (y : H) ∈
      (A.restrict hR.isInvariant.apply_mem).domain,
      U.orthogonalProjectionOnto (A y) =
        A.restrict hR.isInvariant.apply_mem ⟨U.orthogonalProjectionOnto (y : H), hpy⟩ := by
    intro y hpy
    have hp_dom : U.starProjection (y : H) ∈ A.domain := hR.starProjection_mem_domain y.2
    have hq_dom : (y : H) - U.starProjection (y : H) ∈ A.domain :=
      hR.sub_starProjection_mem_domain y.2
    have hsplit : A y = A ⟨U.starProjection (y : H), hp_dom⟩ +
        A ⟨(y : H) - U.starProjection (y : H), hq_dom⟩ := by
      rw [← A.map_add]; congr 1; exact Subtype.ext (add_sub_cancel _ _).symm
    have hAp_U : A ⟨U.starProjection (y : H), hp_dom⟩ ∈ U :=
      hR.isInvariant.apply_mem ⟨_, hp_dom⟩ (U.starProjection_apply_mem _)
    have hAq_orth : A ⟨(y : H) - U.starProjection (y : H), hq_dom⟩ ∈ Uᗮ :=
      hR.isInvariant_orthogonal.apply_mem ⟨_, hq_dom⟩ (U.sub_starProjection_mem_orthogonal _)
    have hq_proj :
        U.starProjection (A ⟨(y : H) - U.starProjection (y : H), hq_dom⟩) = 0 := by
      rw [Submodule.starProjection_apply,
        U.orthogonalProjectionOnto_apply_of_mem_orthogonal hAq_orth, Submodule.coe_zero]
    have hstar : U.starProjection (A y) = A ⟨U.starProjection (y : H), hp_dom⟩ := by
      rw [hsplit, map_add, Submodule.starProjection_eq_self_iff.mpr hAp_U, hq_proj, add_zero]
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply, LinearPMap.coe_restrict_apply]
    simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using hstar
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have hx := (A.mem_complexifyL2_domain _).mp x.2
    rw [LinearPMap.mem_complexifyL2_domain]
    change (subComplexProj U (x : WithLp 2 (Complexification H))).ofLp.re ∈
        (A.restrict hR.isInvariant.apply_mem).domain ∧
      (subComplexProj U (x : WithLp 2 (Complexification H))).ofLp.im ∈
        (A.restrict hR.isInvariant.apply_mem).domain
    rw [subComplexProj_apply_re, subComplexProj_apply_im, LinearPMap.mem_restrict_domain,
      LinearPMap.mem_restrict_domain, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply]
    exact ⟨hR.starProjection_mem_domain hx.1, hR.starProjection_mem_domain hx.2⟩
  · have hx := (A.mem_complexifyL2_domain _).mp x.2
    have hdom_proj : subComplexProj U (x : WithLp 2 (Complexification H)) ∈
        (A.restrict hR.isInvariant.apply_mem).complexifyL2.domain := by
      rw [LinearPMap.mem_complexifyL2_domain, subComplexProj_apply_re, subComplexProj_apply_im,
        LinearPMap.mem_restrict_domain, LinearPMap.mem_restrict_domain,
        Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.coe_orthogonalProjectionOnto_apply]
      exact ⟨hR.starProjection_mem_domain hx.1, hR.starProjection_mem_domain hx.2⟩
    have hre_dom := ((A.restrict hR.isInvariant.apply_mem).mem_complexifyL2_domain _).mp hdom_proj
    apply WithLp.ofLp_injective 2
    apply Complexification.ext
    · rw [subComplexProj_apply_re, LinearPMap.complexifyL2_apply_re,
        LinearPMap.complexifyL2_apply_re]
      refine (hreal_apply ⟨(x : WithLp 2 (Complexification H)).ofLp.re, hx.1⟩
        ((subComplexProj_apply_re U (x : _)).symm ▸ hre_dom.1)).trans ?_
      congr 1; exact Subtype.ext (subComplexProj_apply_re U (x : _)).symm
    · rw [subComplexProj_apply_im, LinearPMap.complexifyL2_apply_im,
        LinearPMap.complexifyL2_apply_im]
      refine (hreal_apply ⟨(x : WithLp 2 (Complexification H)).ofLp.im, hx.2⟩
        ((subComplexProj_apply_im U (x : _)).symm ▸ hre_dom.2)).trans ?_
      congr 1; exact Subtype.ext (subComplexProj_apply_im U (x : _)).symm

theorem resolvent_restrict_complexifyL2_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Submodule ℝ H} [CompleteSpace U]
    {A : H →ₗ.[ℝ] H} (hR : A.IsReducing U) {z : ℂ} (hz : z ∈ A.complexifyL2.resolventSet) :
    z ∈ (A.restrict hR.isInvariant.apply_mem).complexifyL2.resolventSet ∧
      (A.restrict hR.isInvariant.apply_mem).complexifyL2.resolvent z =
        (subComplexProj U).comp
          ((A.complexifyL2.resolvent z).comp (subComplexIncl U).toContinuousLinearMap) := by
  let A_U := A.restrict hR.isInvariant.apply_mem
  let j := (subComplexIncl U).toContinuousLinearMap
  let p := subComplexProj U
  let R := A.complexifyL2.resolvent z
  let R_U := p.comp (R.comp j)
  have hj_int := subComplexIncl_intertwines hR.isInvariant
  have hp_int := subComplexProj_intertwines hR
  have hres_at : LinearPMap.IsResolventAt A_U.complexifyL2 z R_U := by
    refine ⟨fun y ↦ hp_int.mem_domain ⟨R (j y), LinearPMap.resolvent_mem_domain hz (j y)⟩,
      fun y ↦ ?_, fun x ↦ ?_⟩
    · change z • p (R (j y)) - A_U.complexifyL2 ⟨p (R (j y)), _⟩ = y
      dsimp only [p, A_U]
      rw [← hp_int.apply_eq ⟨R (j y), LinearPMap.resolvent_mem_domain hz (j y)⟩,
        ← (subComplexProj U).map_smul, ← (subComplexProj U).map_sub,
        LinearPMap.smul_sub_apply_resolvent hz (j y)]
      exact DFunLike.congr_fun (subComplexProj_comp_subComplexIncl U) y
    · change p (R (j (z • (x : WithLp 2 (Complexification U)) - A_U.complexifyL2 x))) =
        (x : WithLp 2 (Complexification U))
      dsimp only [j, A_U]
      rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul, hj_int.apply_eq x,
        LinearPMap.resolvent_smul_sub_apply hz
          ⟨(subComplexIncl U).toContinuousLinearMap (x : WithLp 2 (Complexification U)),
            hj_int.mem_domain x⟩]
      exact DFunLike.congr_fun (subComplexProj_comp_subComplexIncl U) _
  exact ⟨hres_at.mem_resolventSet, LinearPMap.resolvent_eq_of_isResolventAt hres_at⟩

lemma spectrum_restrict_complexifyL2_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Submodule ℝ H} [CompleteSpace U]
    {A : H →ₗ.[ℝ] H} (hR : A.IsReducing U) :
    (A.restrict hR.isInvariant.apply_mem).complexifyL2.spectrum ⊆ A.complexifyL2.spectrum := by
  intro z hz
  rw [LinearPMap.mem_spectrum_iff] at hz ⊢
  intro hres
  exact hz (resolvent_restrict_complexifyL2_eq hR hres).1

lemma norm_resolvent_restrict_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Submodule ℝ H} [CompleteSpace U]
    {A₁ A₀ : H →ₗ.[ℝ] H} (hR₁ : A₁.IsReducing U) (hR₀ : A₀.IsReducing U) {z : ℂ}
    (hz₁ : z ∈ A₁.complexifyL2.resolventSet) (hz₀ : z ∈ A₀.complexifyL2.resolventSet) :
    ‖(A₁.restrict hR₁.isInvariant.apply_mem).complexifyL2.resolvent z -
        (A₀.restrict hR₀.isInvariant.apply_mem).complexifyL2.resolvent z‖ ≤
      ‖A₁.complexifyL2.resolvent z - A₀.complexifyL2.resolvent z‖ := by
  rw [(resolvent_restrict_complexifyL2_eq hR₁ hz₁).2,
    (resolvent_restrict_complexifyL2_eq hR₀ hz₀).2]
  let p := subComplexProj U
  let j := (subComplexIncl U).toContinuousLinearMap
  have hfac : p.comp ((A₁.complexifyL2.resolvent z).comp j) -
      p.comp ((A₀.complexifyL2.resolvent z).comp j) =
      p.comp ((A₁.complexifyL2.resolvent z - A₀.complexifyL2.resolvent z).comp j) := by
    ext1 v; simp [comp_apply]
  rw [hfac]
  calc ‖p.comp ((A₁.complexifyL2.resolvent z - A₀.complexifyL2.resolvent z).comp j)‖
      ≤ ‖p‖ * ‖(A₁.complexifyL2.resolvent z - A₀.complexifyL2.resolvent z).comp j‖ :=
        opNorm_comp_le _ _
    _ ≤ 1 * (‖A₁.complexifyL2.resolvent z - A₀.complexifyL2.resolvent z‖ * ‖j‖) :=
        mul_le_mul (norm_subComplexProj_le U) (opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖A₁.complexifyL2.resolvent z - A₀.complexifyL2.resolvent z‖ * 1) := by
        gcongr
        exact LinearIsometry.norm_toContinuousLinearMap_le (subComplexIncl U)
    _ = ‖A₁.complexifyL2.resolvent z - A₀.complexifyL2.resolvent z‖ := by ring

lemma hasLowerBound_restrict_complexifyL2 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Submodule ℝ H} {A : H →ₗ.[ℝ] H} (hU : A.IsInvariant U)
    {γ : ℝ} (hγ : A.complexifyL2.HasLowerBound γ) :
    (A.restrict hU.apply_mem).complexifyL2.HasLowerBound γ := fun x ↦ by
  have hj_int := subComplexIncl_intertwines hU
  let jx : A.complexifyL2.domain :=
    ⟨(subComplexIncl U).toContinuousLinearMap (x : WithLp 2 (Complexification U)),
      hj_int.mem_domain x⟩
  have hx_lb := hγ jx
  have hinner : ⟪(jx : WithLp 2 (Complexification H)), A.complexifyL2 jx⟫_ℂ =
      ⟪(x : WithLp 2 (Complexification U)), (A.restrict hU.apply_mem).complexifyL2 x⟫_ℂ := by
    change ⟪(subComplexIncl U).toContinuousLinearMap (x : WithLp 2 (Complexification U)),
      A.complexifyL2 jx⟫_ℂ = _
    dsimp only [jx]
    rw [← hj_int.apply_eq x]
    simp only [LinearIsometry.coe_toContinuousLinearMap]
    exact (subComplexIncl U).inner_map_map _ _
  have hnorm : ‖(jx : WithLp 2 (Complexification H))‖ =
      ‖(x : WithLp 2 (Complexification U))‖ :=
    (subComplexIncl U).norm_map _
  rwa [hinner, hnorm] at hx_lb

private lemma proj_singleton_ker_mem_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    (r : ℝ) (ξ : H) :
    ∃ hdom : (B.realSpectralPVM hB).proj {r} (MeasurableSet.singleton r) ξ ∈ B.domain,
      B ⟨(B.realSpectralPVM hB).proj {r} (MeasurableSet.singleton r) ξ, hdom⟩ =
        (r : ℂ) • (B.realSpectralPVM hB).proj {r} (MeasurableSet.singleton r) ξ := by
  set P := B.realSpectralPVM hB
  set u := P.proj {r} (MeasurableSet.singleton r) ξ
  have hu_diag : P.diag u = (P.diag ξ).restrict {r} := by
    refine Measure.ext fun S hS ↦ ?_
    have hC : (((P.diag u) S).toReal : ℂ) = ((((P.diag ξ).restrict {r}) S).toReal : ℂ) := by
      rw [← P.inner_proj S hS u, Measure.restrict_apply hS,
        ← P.inner_proj (S ∩ {r}) (hS.inter (MeasurableSet.singleton r)) ξ,
        ← P.proj_inter S {r} hS (MeasurableSet.singleton r), mul_apply_eq_comp]
      calc ⟪P.proj {r} (MeasurableSet.singleton r) ξ,
            P.proj S hS (P.proj {r} (MeasurableSet.singleton r) ξ)⟫_ℂ
          = ⟪ξ, P.proj {r} (MeasurableSet.singleton r)
              (P.proj S hS (P.proj {r} (MeasurableSet.singleton r) ξ))⟫_ℂ :=
            (P.isSelfAdjoint_proj {r} (MeasurableSet.singleton r)).isSymmetric _ _
        _ = ⟪ξ, ((P.proj {r} (MeasurableSet.singleton r) * P.proj S hS) *
              P.proj {r} (MeasurableSet.singleton r)) ξ⟫_ℂ := by simp only [mul_apply_eq_comp]
        _ = ⟪ξ, (P.proj S hS * P.proj {r} (MeasurableSet.singleton r)) ξ⟫_ℂ := by
            rw [P.proj_mul_comm {r} S (MeasurableSet.singleton r) hS, mul_assoc, P.proj_idem]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (by exact_mod_cast hC)
  have hsupp : (P.diag u) ({r}ᶜ) = 0 := by
    rw [hu_diag, Measure.restrict_apply (MeasurableSet.singleton r).compl]; simp
  have hu_dom : u ∈ B.domain := by
    rw [LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hB, hu_diag]
    exact IntegrableOn.integrable (IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop)
      (r ^ 2) ((ae_restrict_mem (MeasurableSet.singleton r)).mono fun t ht ↦ by
        rw [mem_singleton_iff.mp ht, Real.norm_of_nonneg (sq_nonneg _)]))
  refine ⟨hu_dom, ?_⟩
  have hsub : ‖B ⟨u, hu_dom⟩ - (r : ℂ) • u‖ ^ 2 = 0 := by
    have hBsq := LinearPMap.norm_sq_apply_eq_integral_realSpectralPVM hB ⟨u, hu_dom⟩
    have hBint := LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hB ⟨u, hu_dom⟩
    have hint_const : ∀ (f : ℝ → ℝ), Continuous f → ∫ t : ℝ, f t ∂(P.diag u) = f r * ‖u‖ ^ 2 :=
      fun f _ ↦ by
        have hae : f =ᵐ[P.diag u] fun _ ↦ f r := by
          rw [Filter.EventuallyEq, ae_iff]
          exact measure_mono_null (fun t (ht : ¬f t = f r) ↦
            show t ∈ ({r} : Set ℝ)ᶜ from fun hm ↦ ht (congrArg f (mem_singleton_iff.mp hm))) hsupp
        rw [integral_congr_ae hae, integral_const, smul_eq_mul, P.diag_real_univ, mul_comm]
    have hBsq_val : ‖B ⟨u, hu_dom⟩‖ ^ 2 = r ^ 2 * ‖u‖ ^ 2 := by
      rw [hBsq]; exact hint_const (fun t ↦ t ^ 2) (by fun_prop)
    have hBint_val : ⟪u, B ⟨u, hu_dom⟩⟫_ℂ = (r : ℂ) * (‖u‖ ^ 2 : ℂ) := by
      rw [hBint]
      have hae : (fun t : ℝ ↦ (t : ℂ)) =ᵐ[P.diag u] fun _ ↦ (r : ℂ) := by
        rw [Filter.EventuallyEq, ae_iff]
        exact measure_mono_null (fun t (ht : ¬(t : ℂ) = (r : ℂ)) ↦
          show t ∈ ({r} : Set ℝ)ᶜ from
            fun hm ↦ ht (congrArg Complex.ofReal (mem_singleton_iff.mp hm))) hsupp
      rw [integral_congr_ae hae, integral_const, Complex.real_smul, P.diag_real_univ,
        Complex.ofReal_pow, mul_comm]
    have hre_term : RCLike.re ⟪B ⟨u, hu_dom⟩, (r : ℂ) • u⟫_ℂ = r ^ 2 * ‖u‖ ^ 2 := by
      have hval : ⟪B ⟨u, hu_dom⟩, (r : ℂ) • u⟫_ℂ = ((r * (r * ‖u‖ ^ 2) : ℝ) : ℂ) := by
        rw [inner_smul_right, ← inner_conj_symm, hBint_val]
        simp only [map_mul, map_pow, Complex.conj_ofReal]; push_cast; ring
      rw [hval]
      change ((r * (r * ‖u‖ ^ 2) : ℝ) : ℂ).re = r ^ 2 * ‖u‖ ^ 2
      rw [Complex.ofReal_re]; ring
    rw [@norm_sub_sq ℂ, hBsq_val, hre_term, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))

lemma isolated_mem_pointSpectrum_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →ₗ.[ℂ] H} (hB : IsSelfAdjoint B)
    {z : ℂ} (hz : z ∈ B.spectrum) (hiso : ∃ r > 0, Metric.ball z r ∩ B.spectrum = {z}) :
    z ∈ B.pointSpectrum := by
  obtain ⟨r, hr, hball⟩ := hiso
  have him : z.im = 0 := hB.spectrum_subset_im_eq_zero hz
  have hz_eq : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl him.symm
  rw [← hz_eq] at hz hball ⊢
  set P := B.realSpectralPVM hB
  let I : Set ℝ := Ioo (z.re - r) (z.re + r)
  have hP_ne0 : P.proj I isOpen_Ioo.measurableSet ≠ 0 :=
    LinearPMap.realSpectralPVM_proj_ne_zero_of_isOpen hB isOpen_Ioo
      ⟨z.re, ⟨by linarith, by linarith⟩, hz⟩
  have hdisj : Disjoint (I \ {z.re}) (Complex.ofReal ⁻¹' B.spectrum) := by
    rw [disjoint_left]
    rintro t ⟨htI, hne⟩ hspec
    have htb : (t : ℂ) ∈ Metric.ball (z.re : ℂ) r := by
      rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_lt_iff]
      exact ⟨by linarith [htI.2], by linarith [htI.1]⟩
    have hmem : (t : ℂ) ∈ ({(z.re : ℂ)} : Set ℂ) := hball ▸ ⟨htb, hspec⟩
    exact hne (Complex.ofReal_injective (mem_singleton_iff.mp hmem))
  have hms : MeasurableSet (I \ {z.re}) := isOpen_Ioo.measurableSet.diff (MeasurableSet.singleton _)
  have hP_diff0 : P.proj (I \ {z.re}) hms = 0 :=
    LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hB hms hdisj
  have hzI : z.re ∈ I := ⟨by linarith, by linarith⟩
  have hun : I = {z.re} ∪ (I \ {z.re}) := (union_sdiff_cancel (singleton_subset_iff.mpr hzI)).symm
  have hP_sing : P.proj {z.re} (MeasurableSet.singleton z.re) ≠ 0 := by
    intro h0
    apply hP_ne0
    rw [P.proj_congr hun isOpen_Ioo.measurableSet ((MeasurableSet.singleton z.re).union hms),
      P.proj_union (MeasurableSet.singleton z.re) hms disjoint_sdiff_self_right, h0, hP_diff0,
      add_zero]
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H, P.proj {z.re} (MeasurableSet.singleton z.re) ξ ≠ 0 :=
    by_contra fun h ↦ hP_sing (ContinuousLinearMap.ext fun y ↦ not_not.mp (not_exists.mp h y))
  obtain ⟨hdom, heig⟩ := proj_singleton_ker_mem_of_ne_zero hB z.re ξ
  exact ⟨⟨P.proj {z.re} (MeasurableSet.singleton z.re) ξ, hdom⟩, hξ, heig⟩

lemma nonDiscreteSpectrum_restrict_complexifyL2_subset {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {U : Submodule ℝ H} [CompleteSpace U]
    {A : H →ₗ.[ℝ] H} (hR : A.IsReducing U)
    (hAU : IsSelfAdjoint (A.restrict hR.isInvariant.apply_mem).complexifyL2) :
    (A.restrict hR.isInvariant.apply_mem).complexifyL2.nonDiscreteSpectrum ⊆
      A.complexifyL2.nonDiscreteSpectrum := by
  let A_U := A.restrict hR.isInvariant.apply_mem
  intro μ hμ_nd
  have hμ_U : μ ∈ A_U.complexifyL2.spectrum :=
    LinearPMap.nonDiscreteSpectrum_subset_spectrum _ hμ_nd
  have hμ_A : μ ∈ A.complexifyL2.spectrum :=
    spectrum_restrict_complexifyL2_subset hR hμ_U
  by_contra hnot
  have hμ_discA : μ ∈ A.complexifyL2.discreteSpectrum :=
    (A.complexifyL2.discreteSpectrum_union_nonDiscreteSpectrum ▸ hμ_A).resolve_right hnot
  obtain ⟨_, ⟨r, hr, hball⟩, _, hfd⟩ := hμ_discA
  have hball_U : Metric.ball μ r ∩ A_U.complexifyL2.spectrum = {μ} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨Metric.mem_ball_self hr, hμ_U⟩)
    intro z hz
    exact hball ▸ ⟨hz.1, spectrum_restrict_complexifyL2_subset hR hz.2⟩
  have hpt_U : μ ∈ A_U.complexifyL2.pointSpectrum :=
    isolated_mem_pointSpectrum_of_isSelfAdjoint hAU hμ_U ⟨r, hr, hball_U⟩
  have hj_int := subComplexIncl_intertwines hR.isInvariant
  let φ : LinearMap.ker (A_U.complexifyL2.smulSub μ) →ₗ[ℂ]
      LinearMap.ker (A.complexifyL2.smulSub μ) :=
    { toFun := fun v ↦ ⟨⟨(subComplexIncl U).toContinuousLinearMap
          (v.1 : WithLp 2 (Complexification U)), hj_int.mem_domain v.1⟩, by
        rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, ← hj_int.apply_eq v.1,
          ← (subComplexIncl U).toContinuousLinearMap.map_smul,
          ← (subComplexIncl U).toContinuousLinearMap.map_sub]
        have hv0 := LinearMap.mem_ker.mp v.2
        rw [LinearPMap.smulSub_apply] at hv0
        rw [hv0, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (by simp [map_add]))
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (by simp [map_smul])) }
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have hval := congrArg (fun z : LinearMap.ker (A.complexifyL2.smulSub μ) ↦
      (z.1 : WithLp 2 (Complexification H))) hab
    exact Subtype.ext (Subtype.ext ((subComplexIncl U).injective hval))
  have hfd_U : FiniteDimensional ℂ (LinearMap.ker (A_U.complexifyL2.smulSub μ)) :=
    Module.Finite.of_injective φ hφ_inj
  exact hμ_nd.2 ⟨hμ_U, ⟨r, hr, hball_U⟩, hpt_U, hfd_U⟩

private lemma integral_neg_of_ae_neg_ne_zero
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hae : ∀ᵐ t ∂μ, t < 0)
    (hint : Integrable (fun t : ℝ ↦ t) μ) :
    ∫ t : ℝ, t ∂μ < 0 := by
  have huniv_pos : 0 < μ Set.univ := Measure.measure_univ_pos.mpr hμ
  have hcov : Set.univ = (⋃ n : ℕ, {t : ℝ | t ≤ -(((n + 1 : ℕ) : ℝ)⁻¹)}) ∪
      {t : ℝ | 0 ≤ t} := by
    ext t; constructor
    · intro _
      by_cases ht : 0 ≤ t
      · exact Or.inr ht
      · refine Or.inl (mem_iUnion.mpr ?_)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr (not_le.mp ht))
        refine ⟨n, ?_⟩
        change t ≤ -(((n + 1 : ℕ) : ℝ)⁻¹)
        rw [one_div] at hn
        push_cast
        linarith
    · intro _; exact trivial
  have hnull : μ {t : ℝ | 0 ≤ t} = 0 := by
    rw [ae_iff] at hae; convert hae using 2; ext t; simp
  have hiUnion_pos : 0 < μ (⋃ n : ℕ, {t : ℝ | t ≤ -(((n + 1 : ℕ) : ℝ)⁻¹)}) := by
    have hle := measure_union_le (μ := μ)
      (⋃ n : ℕ, {t : ℝ | t ≤ -(((n + 1 : ℕ) : ℝ)⁻¹)}) {t : ℝ | 0 ≤ t}
    rw [← hcov, hnull, add_zero] at hle
    exact huniv_pos.trans_le hle
  obtain ⟨n, hn_pos⟩ : ∃ n : ℕ, 0 < μ {t : ℝ | t ≤ -(((n + 1 : ℕ) : ℝ)⁻¹)} := by
    by_contra hnone; push Not at hnone
    have h0 : ∀ n, μ {t : ℝ | t ≤ -(((n + 1 : ℕ) : ℝ)⁻¹)} = 0 := fun n ↦
      le_antisymm (hnone n) bot_le
    have hsum0 := measure_iUnion_null_iff.mpr h0
    rw [hsum0] at hiUnion_pos
    exact hiUnion_pos.false
  let ε : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
  have hε : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  let S : Set ℝ := {t : ℝ | t ≤ -ε}
  have hS_ms : MeasurableSet S := (isClosed_le continuous_id continuous_const).measurableSet
  let g : ℝ → ℝ := S.indicator fun _ ↦ -ε
  have hg_int : Integrable g μ := (integrable_const (-ε)).indicator hS_ms
  have hmono : ∫ t : ℝ, t ∂μ ≤ ∫ t : ℝ, g t ∂μ := by
    refine integral_mono_ae hint hg_int ?_
    filter_upwards [hae] with t ht
    dsimp only [g]
    by_cases htS : t ∈ S
    · rw [indicator_of_mem htS]; exact htS
    · rw [indicator_of_notMem htS]; exact ht.le
  have hg_val : ∫ t : ℝ, g t ∂μ = -ε * (μ S).toReal := by
    dsimp only [g]
    rw [integral_indicator hS_ms, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have hS_real_pos : 0 < (μ S).toReal :=
    ENNReal.toReal_pos hn_pos.ne' (measure_ne_top μ S)
  linarith [mul_pos hε hS_real_pos]

lemma finiteDimensional_and_finrank_negProj_restrict_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {U : Submodule ℝ H} [CompleteSpace U]
    {A : H →ₗ.[ℝ] H} (hR : A.IsReducing U) (hA : IsSelfAdjoint A.complexifyL2)
    (hAU : IsSelfAdjoint (A.restrict hR.isInvariant.apply_mem).complexifyL2)
    {γ : ℝ} (hγ : A.complexifyL2.HasLowerBound γ)
    {k : ℕ} (hk : HasMorseIndex A.complexifyL2 hA k) :
    FiniteDimensional ℂ (((A.restrict hR.isInvariant.apply_mem).complexifyL2.realSpectralPVM
      hAU).proj (Iio 0) measurableSet_Iio).range ∧
      Module.finrank ℂ (((A.restrict hR.isInvariant.apply_mem).complexifyL2.realSpectralPVM
        hAU).proj (Iio 0) measurableSet_Iio).range ≤ k := by
  let A_U := A.restrict hR.isInvariant.apply_mem
  let P_U := A_U.complexifyL2.realSpectralPVM hAU
  let Q_U := P_U.proj (Iio 0) measurableSet_Iio
  let P_A := A.complexifyL2.realSpectralPVM hA
  let Q_A := P_A.proj (Iio 0) measurableSet_Iio
  let j := (subComplexIncl U).toContinuousLinearMap
  have hAU_lb : A_U.complexifyL2.HasLowerBound γ :=
    hasLowerBound_restrict_complexifyL2 hR.isInvariant hγ
  have hj_int := subComplexIncl_intertwines hR.isInvariant
  let Φ : LinearMap.range Q_U.toLinearMap →ₗ[ℂ] LinearMap.range Q_A.toLinearMap :=
    { toFun := fun v ↦ ⟨Q_A (j (v : WithLp 2 (Complexification U))), ⟨j v, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul]) }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    let v₀ : WithLp 2 (Complexification U) := (v : WithLp 2 (Complexification U))
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
    have hQA0 : Q_A (j v₀) = 0 := congrArg Subtype.val hv
    have hQU_idem : Q_U v₀ = v₀ := by
      obtain ⟨w, hw⟩ := v.2
      change Q_U (w : WithLp 2 (Complexification U)) = _ at *
      have hw' : Q_U w = v₀ := hw
      rw [← hw', ← mul_apply_eq_comp, P_U.proj_idem]
    have hae_lt : ∀ᵐ t ∂(P_U.diag v₀), t < 0 := by
      have hcompl : P_U.proj (Iio 0)ᶜ measurableSet_Iio.compl v₀ = 0 := by
        rw [P_U.proj_compl (Iio 0) measurableSet_Iio, sub_apply, ContinuousLinearMap.id_apply,
          hQU_idem, sub_self]
      have h0 : (P_U.diag v₀) (Iio 0)ᶜ = 0 := by
        have hsq := congrArg (fun z ↦ ‖z‖ ^ 2) hcompl
        rw [P_U.norm_sq_proj_apply, norm_zero, zero_pow two_ne_zero,
          ENNReal.toReal_eq_zero_iff] at hsq
        exact hsq.resolve_right (measure_ne_top _ _)
      rw [ae_iff]; exact h0
    have hae_lb : ∀ᵐ t ∂(P_U.diag v₀), γ ≤ t := by
      have hdisj : Disjoint (Iio γ) (Complex.ofReal ⁻¹' A_U.complexifyL2.spectrum) :=
        disjoint_left.mpr fun t ht hspec ↦ (A_U.complexifyL2.mem_spectrum_iff _).mp hspec
          (LinearPMap.HasLowerBound.ofReal_mem_resolventSet hAU_lb hAU ht)
      have hP0 := LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hAU
        measurableSet_Iio hdisj
      have h0 : (P_U.diag v₀) (Iio γ) = 0 := by
        have hsq := congrArg (fun z ↦ ‖z‖ ^ 2) (DFunLike.congr_fun hP0 v₀)
        rw [P_U.norm_sq_proj_apply, zero_apply, norm_zero, zero_pow two_ne_zero,
          ENNReal.toReal_eq_zero_iff] at hsq
        exact hsq.resolve_right (measure_ne_top _ _)
      rw [ae_iff]; exact measure_mono_null (fun t ht ↦ not_le.mp ht) h0
    have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) (P_U.diag v₀) := by
      refine (integrable_const (γ ^ 2)).mono' (by fun_prop) ?_
      filter_upwards [hae_lt, hae_lb] with t ht_lt ht_lb
      rw [Real.norm_of_nonneg (sq_nonneg t), ← sq_abs t, ← sq_abs γ]
      refine pow_le_pow_left₀ (abs_nonneg t) ?_ 2
      rw [abs_of_neg ht_lt]
      calc -t ≤ -γ := by linarith
        _ ≤ |γ| := neg_le_abs γ
    have hv₀_dom : v₀ ∈ A_U.complexifyL2.domain :=
      (LinearPMap.mem_domain_iff_integrable_sq_realSpectralPVM hAU v₀).mpr hint2
    have hint1 : Integrable (fun t : ℝ ↦ t) (P_U.diag v₀) :=
      (hint2.add (integrable_const (1 : ℝ))).mono' (by fun_prop) (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; change |t| ≤ t ^ 2 + 1; nlinarith [sq_nonneg (|t| - 1), sq_abs t])
    have hdiag_ne0 : P_U.diag v₀ ≠ 0 := fun h0 ↦ hv₀_ne <| by
      have hsq : ‖v₀‖ ^ 2 = 0 := by
        rw [← P_U.diag_real_univ v₀, h0]; simp [Measure.real]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hint_neg : ∫ t : ℝ, t ∂(P_U.diag v₀) < 0 :=
      integral_neg_of_ae_neg_ne_zero hdiag_ne0 hae_lt hint1
    have hre_U : RCLike.re ⟪v₀, A_U.complexifyL2 ⟨v₀, hv₀_dom⟩⟫_ℂ < 0 := by
      have hre : (∫ t : ℝ, (t : ℂ) ∂(P_U.diag v₀)).re = ∫ t : ℝ, t ∂(P_U.diag v₀) := by
        simpa using (Complex.reCLM.integral_comp_comm hint1.ofReal).symm
      rw [RCLike.re_to_complex,
        LinearPMap.inner_self_apply_eq_integral_realSpectralPVM hAU ⟨v₀, hv₀_dom⟩, hre]
      exact hint_neg
    have hj_dom : j v₀ ∈ A.complexifyL2.domain := hj_int.mem_domain ⟨v₀, hv₀_dom⟩
    have hre_A : RCLike.re ⟪j v₀, A.complexifyL2 ⟨j v₀, hj_dom⟩⟫_ℂ < 0 := by
      have happ := hj_int.apply_eq ⟨v₀, hv₀_dom⟩
      change (subComplexIncl U).toContinuousLinearMap (A_U.complexifyL2 ⟨v₀, hv₀_dom⟩) =
        A.complexifyL2 ⟨j v₀, hj_dom⟩ at happ
      rw [← happ, show j v₀ = (subComplexIncl U).toContinuousLinearMap v₀ from rfl]
      simp only [LinearIsometry.coe_toContinuousLinearMap]
      rwa [(subComplexIncl U).inner_map_map]
    have hge0 := re_inner_ge_of_proj_Iio_eq_zero hA ⟨j v₀, hj_dom⟩ hQA0
    rw [zero_mul] at hge0
    exact absurd hge0 (not_le.mpr hre_A)
  obtain ⟨hfd_A, hfin_A⟩ := (hasMorseIndex_iff_finiteDimensional_finrank _ hA k).mp hk
  have _ : FiniteDimensional ℂ (LinearMap.range Q_A.toLinearMap) := hfd_A
  refine ⟨Module.Finite.of_injective Φ hΦ_inj, ?_⟩
  exact (LinearMap.finrank_le_finrank_of_injective hΦ_inj).trans_eq hfin_A

lemma tricrystalSchrodingerSymOp_norm_resolvent_sub_le
    {c : Fin 3 → ℝ} (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam₁ lam₀ : ℝ}
    {V₁ V₀ : Fin 3 → ℝ → ℝ}
    {hVm₁ : ∀ j : Fin 3, AEStronglyMeasurable (V₁ j) (volume.restrict (Ioi 0))}
    {hVb₁ : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V₁ j x| ≤ C}
    {hV₀₁₁ : V₁ 0 =ᵐ[volume.restrict (Ioi 0)] V₁ 1}
    {hV₁₂₁ : V₁ 1 =ᵐ[volume.restrict (Ioi 0)] V₁ 2}
    {hVm₀ : ∀ j : Fin 3, AEStronglyMeasurable (V₀ j) (volume.restrict (Ioi 0))}
    {hVb₀ : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V₀ j x| ≤ C}
    {hV₀₁₀ : V₀ 0 =ᵐ[volume.restrict (Ioi 0)] V₀ 1}
    {hV₁₂₀ : V₀ 1 =ᵐ[volume.restrict (Ioi 0)] V₀ 2}
    {z : ℂ}
    (hz₁ : z ∈ (tricrystalSchrodingerOp c lam₁ V₁ hVm₁ hVb₁).complexifyL2.resolventSet)
    (hz₀ : z ∈ (tricrystalSchrodingerOp c lam₀ V₀ hVm₀ hVb₀).complexifyL2.resolventSet) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    ‖(tricrystalSchrodingerSymOp hc₀₁ hc₁₂ lam₁ V₁ hVm₁ hVb₁ hV₀₁₁ hV₁₂₁).complexifyL2.resolvent
          z -
        (tricrystalSchrodingerSymOp hc₀₁ hc₁₂ lam₀ V₀ hVm₀ hVb₀ hV₀₁₀ hV₁₂₀).complexifyL2.resolvent
          z‖ ≤
      ‖(tricrystalSchrodingerOp c lam₁ V₁ hVm₁ hVb₁).complexifyL2.resolvent z -
        (tricrystalSchrodingerOp c lam₀ V₀ hVm₀ hVb₀).complexifyL2.resolvent z‖ := by
  have _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  exact norm_resolvent_restrict_sub_le
    (isReducing_tricrystalSchrodingerOp_sym hc₀₁ hc₁₂ lam₁ V₁ hVm₁ hVb₁ hV₀₁₁ hV₁₂₁)
    (isReducing_tricrystalSchrodingerOp_sym hc₀₁ hc₁₂ lam₀ V₀ hVm₀ hVb₀ hV₀₁₀ hV₁₂₀)
    hz₁ hz₀

lemma tricrystalSchrodingerSymOp_hasLowerBound
    {c : Fin 3 → ℝ} (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (hV₀₁ : V 0 =ᵐ[volume.restrict (Ioi 0)] V 1)
    (hV₁₂ : V 1 =ᵐ[volume.restrict (Ioi 0)] V 2)
    {γ : ℝ} (hγ : (tricrystalSchrodingerOp c lam V hVm hVb).complexifyL2.HasLowerBound γ) :
    (tricrystalSchrodingerSymOp hc₀₁ hc₁₂ lam V hVm hVb hV₀₁ hV₁₂).complexifyL2.HasLowerBound
      γ := by
  have _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  exact hasLowerBound_restrict_complexifyL2
    (isReducing_tricrystalSchrodingerOp_sym hc₀₁ hc₁₂ lam V hVm hVb hV₀₁ hV₁₂).isInvariant hγ

lemma tricrystalSchrodingerSymOp_nonDiscreteSpectrum_subset
    {c : Fin 3 → ℝ} (hc : ∀ j, c j ≠ 0) (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2)
    (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (hV₀₁ : V 0 =ᵐ[volume.restrict (Ioi 0)] V 1)
    (hV₁₂ : V 1 =ᵐ[volume.restrict (Ioi 0)] V 2) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    (tricrystalSchrodingerSymOp hc₀₁ hc₁₂ lam V hVm hVb hV₀₁
        hV₁₂).complexifyL2.nonDiscreteSpectrum ⊆
      (tricrystalSchrodingerOp c lam V hVm hVb).complexifyL2.nonDiscreteSpectrum := by
  have _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  exact nonDiscreteSpectrum_restrict_complexifyL2_subset
    (isReducing_tricrystalSchrodingerOp_sym hc₀₁ hc₁₂ lam V hVm hVb hV₀₁ hV₁₂)
    (isSelfAdjoint_tricrystalSchrodingerSymOp_complexifyL2 hc hc₀₁ hc₁₂ lam V hVm hVb hV₀₁ hV₁₂)

lemma tricrystalSchrodingerSymOp_morseIndex_le
    {c : Fin 3 → ℝ} (hc : ∀ j, c j ≠ 0) (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2)
    (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C)
    (hV₀₁ : V 0 =ᵐ[volume.restrict (Ioi 0)] V 1)
    (hV₁₂ : V 1 =ᵐ[volume.restrict (Ioi 0)] V 2)
    {γ : ℝ} (hγ : (tricrystalSchrodingerOp c lam V hVm hVb).complexifyL2.HasLowerBound γ)
    {k : ℕ}
    (hA : IsSelfAdjoint (tricrystalSchrodingerOp c lam V hVm hVb).complexifyL2)
    (hk : HasMorseIndex (tricrystalSchrodingerOp c lam V hVm hVb).complexifyL2 hA k) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    let A_sym := (tricrystalSchrodingerSymOp hc₀₁ hc₁₂ lam V hVm hVb hV₀₁ hV₁₂).complexifyL2
    let hSA_sym :=
      isSelfAdjoint_tricrystalSchrodingerSymOp_complexifyL2 hc hc₀₁ hc₁₂ lam V hVm hVb hV₀₁ hV₁₂
    FiniteDimensional ℂ ((A_sym.realSpectralPVM hSA_sym).proj (Iio 0) measurableSet_Iio).range ∧
      Module.finrank ℂ ((A_sym.realSpectralPVM hSA_sym).proj (Iio 0) measurableSet_Iio).range ≤
        k := by
  have _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  exact finiteDimensional_and_finrank_negProj_restrict_le
    (isReducing_tricrystalSchrodingerOp_sym hc₀₁ hc₁₂ lam V hVm hVb hV₀₁ hV₁₂)
    hA (isSelfAdjoint_tricrystalSchrodingerSymOp_complexifyL2 hc hc₀₁ hc₁₂ lam V hVm hVb hV₀₁ hV₁₂)
    hγ hk

end Papers.arxiv_2104_09911

end
