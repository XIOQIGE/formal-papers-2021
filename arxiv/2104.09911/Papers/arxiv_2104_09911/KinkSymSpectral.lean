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

public import Papers.arxiv_2104_09911.KinkSpectral
public import Papers.arxiv_2104_09911.SpectralContinuation

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Symmetric-Subspace Spectral Continuation for Kink Operator `W_λ` (`Theorem \ref{trimain}` part 2)

Formalization of the `C₁`-reducing restriction `W_λ|_{B₁}` (`B₁ = C₁ ∩ D(W_λ)`) for equal edge
speeds `c₀ = c₁ = c₂ > 0` and `λ ≤ -(π/2) ∑ c_j`, proving:

1. `kinkSchrodingerC1Op`: the self-adjoint reducing restriction of `W_λ` on `symmetricL2Subspace`.
2. `kinkSchrodingerC1_ker_eq_bot`: trivial kernel of `(W_λ|_{B₁})_ℂ` for all `λ < -∑ c_j`
   (including the threshold `λ = -(π/2) ∑ c_j`).
3. `kinkSchrodingerC1_morseIndex_one_and_gap`: Morse index `1`, unique negative eigenvalue
   `λ₀ < 0`, and isolated spectral gap `σ((W_λ|_{B₁})_ℂ) ⊆ {λ₀} ∪ [r₀, ∞)` for all
   `λ ≤ -(π/2) ∑ c_j` via `hasMorseIndex_const_tricrystalSchrodingerSymOp_kinkComponent`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Interval LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p Wkp)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2Val halfLineH2ValueL)

/-! ### 1. Kink Operator Restriction to `symmetricL2Subspace` (`C₁`) -/

lemma kinkPotential_ae_01 {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1) (lam : ℝ) :
    kinkPotential c hc lam 0 =ᵐ[volume.restrict (Ioi 0)] kinkPotential c hc lam 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [kinkPotential_eq_cos_kinkComponent hc lam 0 (mem_Ioi.mp hx).le,
    kinkPotential_eq_cos_kinkComponent hc lam 1 (mem_Ioi.mp hx).le,
    kinkShiftB_def, kinkShiftB_def, hc₀₁]

lemma kinkPotential_ae_12 {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    kinkPotential c hc lam 1 =ᵐ[volume.restrict (Ioi 0)] kinkPotential c hc lam 2 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [kinkPotential_eq_cos_kinkComponent hc lam 1 (mem_Ioi.mp hx).le,
    kinkPotential_eq_cos_kinkComponent hc lam 2 (mem_Ioi.mp hx).le,
    kinkShiftB_def, kinkShiftB_def, hc₁₂]

/-- Self-adjoint restriction of the kink operator `W_λ` to `symmetricL2Subspace` (`C₁`) for
`c₀ = c₁ = c₂ > 0`. -/
def kinkSchrodingerC1Op {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1)
    (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    symmetricL2Subspace →ₗ.[ℝ] symmetricL2Subspace :=
  tricrystalSchrodingerSymOp hc₀₁ hc₁₂ lam (kinkPotential c hc lam)
    (aestronglyMeasurable_kinkPotential c hc lam) (kinkPotential_bound c hc lam)
    (kinkPotential_ae_01 hc hc₀₁ lam) (kinkPotential_ae_12 hc hc₁₂ lam)

theorem kinkSchrodingerC1Op_def {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1)
    (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam =
      tricrystalSchrodingerSymOp hc₀₁ hc₁₂ lam (kinkPotential c hc lam)
        (aestronglyMeasurable_kinkPotential c hc lam) (kinkPotential_bound c hc lam)
        (kinkPotential_ae_01 hc hc₀₁ lam) (kinkPotential_ae_12 hc hc₁₂ lam) := by
  rw [kinkSchrodingerC1Op]

theorem isSelfAdjoint_kinkSchrodingerC1Op_complexifyL2 {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    IsSelfAdjoint (kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).complexifyL2 := by
  have _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  rw [kinkSchrodingerC1Op_def]
  exact isSelfAdjoint_tricrystalSchrodingerSymOp_complexifyL2 (fun j ↦ (hc j).ne')
    hc₀₁ hc₁₂ lam _ _ _ _ _

theorem kinkSchrodingerC1Op_bridges {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1)
    (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    let W := kinkSchrodingerOp c hc lam
    let W_sym := kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam
    (∀ ψ : W_sym.domain, ∃ u : symmetricH1Subspace,
      tricrystalH1ToL2CLM (u : TricrystalH1) = ((ψ : symmetricL2Subspace) : TricrystalL2)) ∧
    (∀ ψ : W_sym.domain, ∃ hW : ((ψ : symmetricL2Subspace) : TricrystalL2) ∈ W.domain,
      W ⟨((ψ : symmetricL2Subspace) : TricrystalL2), hW⟩ =
        ((W_sym ψ : symmetricL2Subspace) : TricrystalL2)) ∧
    (∀ u : symmetricH1Subspace,
      ∀ hu : tricrystalH1ToL2CLM (u : TricrystalH1) ∈ W.domain,
        ∃ x : W_sym.domain,
          ((x : symmetricL2Subspace) : TricrystalL2) = tricrystalH1ToL2CLM (u : TricrystalH1) ∧
          ((W_sym x : symmetricL2Subspace) : TricrystalL2) =
            W ⟨tricrystalH1ToL2CLM (u : TricrystalH1), hu⟩) := by
  intro W W_sym
  dsimp only [W, W_sym]
  rw [kinkSchrodingerOp_def, kinkSchrodingerC1Op_def]
  exact tricrystalSchrodingerSymOp_bridges hc₀₁ hc₁₂ lam (kinkPotential c hc lam)
    (aestronglyMeasurable_kinkPotential c hc lam) (kinkPotential_bound c hc lam)
    (kinkPotential_ae_01 hc hc₀₁ lam) (kinkPotential_ae_12 hc hc₁₂ lam)

theorem kinkSchrodingerC1Op_nonDiscreteSpectrum_subset {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    (kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).complexifyL2.nonDiscreteSpectrum ⊆
      Complex.ofReal '' Ici (1 : ℝ) := by
  have _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  rw [kinkSchrodingerC1Op_def, ← nonDiscreteSpectrum_kinkSchrodingerOp c hc lam,
    kinkSchrodingerOp_def]
  exact tricrystalSchrodingerSymOp_nonDiscreteSpectrum_subset (fun j ↦ (hc j).ne') hc₀₁ hc₁₂
    lam _ _ _ _ _

/-! ### 2. Trivial Kernel on `B₁ = C₁ ∩ D(W_λ)` for All `λ < -∑ c_j` -/

private lemma kinkSchrodingerC1_real_ker_eq_bot {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ} (hlam : lam < -(∑ j : Fin 3, c j))
    {x : (kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).domain}
    (hx : kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam x = 0) :
    (x : symmetricL2Subspace) = 0 := by
  obtain ⟨hx_dom, hx_app⟩ := (kinkSchrodingerC1Op_bridges hc hc₀₁ hc₁₂ lam).2.1 x
  have hWx0 : kinkSchrodingerOp c hc lam ⟨((x : symmetricL2Subspace) : TricrystalL2), hx_dom⟩ =
      0 := by
    rw [hx_app, hx, Submodule.coe_zero]
  apply Subtype.ext
  by_cases hne : lam = -(Real.pi / 2) * ∑ j : Fin 3, c j
  · have hx_dp : ((x : symmetricL2Subspace) : TricrystalL2) ∈ tricrystalDeltaPrimeDom c lam := by
      rw [← kinkSchrodingerOp_domain c hc lam]; exact hx_dom
    obtain ⟨u, hu, hu_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp hx_dp
    have hxm : tricrystalH2ToL2CLM u ∈ (kinkSchrodingerOp c hc lam).domain := hu_eq.symm ▸ hx_dom
    have hode : potentialCLM (kinkPotential c hc lam) (aestronglyMeasurable_kinkPotential c hc lam)
          (kinkPotential_bound c hc lam) (tricrystalH2ToL2CLM u) +
        tricrystalSecondDerivCLM c u = 0 := by
      rw [← kinkSchrodingerOp_apply hxm,
        show (⟨tricrystalH2ToL2CLM u, hxm⟩ : (kinkSchrodingerOp c hc lam).domain) =
          ⟨((x : symmetricL2Subspace) : TricrystalL2), hx_dom⟩ from Subtype.ext hu_eq]
      exact hWx0
    obtain ⟨α, hα⟩ := kink_ode_ker_eq hc hode
    have hsym := (mem_symmetricL2Subspace_iff _).mp (x : symmetricL2Subspace).2
    have hu01 : u 0 = u 1 := injective_halfLineH2ValueL <| by
      have e0 := congrArg (fun z : TricrystalL2 ↦ z 0) hu_eq
      have e1 := congrArg (fun z : TricrystalL2 ↦ z 1) hu_eq
      simpa only [tricrystalH2ToL2CLM_apply] using e0.trans (hsym.1.trans e1.symm)
    have hu12 : u 1 = u 2 := injective_halfLineH2ValueL <| by
      have e1 := congrArg (fun z : TricrystalL2 ↦ z 1) hu_eq
      have e2 := congrArg (fun z : TricrystalL2 ↦ z 2) hu_eq
      simpa only [tricrystalH2ToL2CLM_apply] using e1.trans (hsym.2.trans e2.symm)
    have hy1 : kinkShiftY c lam = 1 := by
      have hsum : c 0 + c 1 + c 2 ≠ 0 := by linarith [hc 0, hc 1, hc 2]
      rw [kinkShiftY_def, hne, Fin.sum_univ_three,
        show -(-(Real.pi / 2) * (c 0 + c 1 + c 2)) / (c 0 + c 1 + c 2) =
          Real.pi / 2 by field_simp [hsum], invKinkShift_pi_div_two]
    have hψ_val : ∀ j : Fin 3,
        c j * halfLineH2Val (kinkComponentDerivH2 (hc j) (kinkShiftB c lam j)) 0 = -2 :=
      fun j ↦ by
        have hb := (kinkComponentDerivH2_boundary c hc hlam j).2.1
        rw [hy1] at hb; norm_num at hb; exact hb
    have hψ_deriv : ∀ j : Fin 3,
        halfLineH2Deriv (kinkComponentDerivH2 (hc j) (kinkShiftB c lam j)) 0 = 0 := fun j ↦ by
      have hb := (kinkComponentDerivH2_boundary c hc hlam j).2.2
      rw [hy1, one_pow, sub_self, mul_zero, zero_div, mul_eq_zero] at hb
      exact hb.resolve_left (pow_ne_zero 2 (hc j).ne')
    have hu_val : ∀ j : Fin 3, c j * halfLineH2Val (u j) 0 = -2 * α j := fun j ↦ by
      rw [hα j, TauCeti.Wkp.halfLineH2Val_smul, mul_left_comm, hψ_val j]; ring
    have hα01 : α 0 = α 1 := by
      have h1 : c 0 * halfLineH2Val (u 0) 0 = c 1 * halfLineH2Val (u 1) 0 := by rw [hc₀₁, hu01]
      rw [hu_val 0, hu_val 1] at h1; linarith
    have hα12 : α 1 = α 2 := by
      have h1 : c 1 * halfLineH2Val (u 1) 0 = c 2 * halfLineH2Val (u 2) 0 := by rw [hc₁₂, hu12]
      rw [hu_val 1, hu_val 2] at h1; linarith
    have hkirch := hu.2.2
    have hd0 : halfLineH2Deriv (u 0) 0 = 0 := by
      rw [hα 0, TauCeti.Wkp.halfLineH2Deriv_smul, hψ_deriv 0, mul_zero]
    rw [Fin.sum_univ_three, hu_val 0, hu_val 1, hu_val 2, hd0, mul_zero, mul_zero] at hkirch
    have hα0 : α 0 = 0 := by linarith
    have hu0 : u = 0 := by
      ext j : 1; rw [PiLp.zero_apply, hα j]
      have hαj : α j = 0 := by
        fin_cases j
        · exact hα0
        · exact hα01.symm.trans hα0
        · exact hα12.symm.trans (hα01.symm.trans hα0)
      rw [hαj, zero_smul]
    rw [← hu_eq, hu0, map_zero, Submodule.coe_zero]
  · exact kinkSchrodinger_real_ker_eq_bot c hc hlam hne hWx0

/-- **Trivial symmetric kernel (`Theorem \ref{trimain}` part 2)**: for `c₀ = c₁ = c₂ > 0` and
all `λ < -∑ c_j`, `ker((W_λ|_{B₁})_ℂ) = ⊥`. -/
theorem kinkSchrodingerC1_ker_eq_bot {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1)
    (hc₁₂ : c 1 = c 2) {lam : ℝ} (hlam : lam < -(∑ j : Fin 3, c j)) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    LinearMap.ker ((kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).complexifyL2.smulSub 0) = ⊥ := by
  intro _
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, zero_smul, zero_sub, neg_eq_zero] at hx
  have hx_mem := ((kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).mem_complexifyL2_domain _).mp x.2
  have hre := kinkSchrodingerC1_real_ker_eq_bot hc hc₀₁ hc₁₂ hlam
    (x := ⟨(x : WithLp 2 (Complexification symmetricL2Subspace)).ofLp.re, hx_mem.1⟩)
    (by
      have h := congrArg (fun z : WithLp 2 (Complexification symmetricL2Subspace) ↦ z.ofLp.re) hx
      simpa only [LinearPMap.complexifyL2_apply_re, WithLp.ofLp_zero, Complexification.zero_re]
        using h)
  have him := kinkSchrodingerC1_real_ker_eq_bot hc hc₀₁ hc₁₂ hlam
    (x := ⟨(x : WithLp 2 (Complexification symmetricL2Subspace)).ofLp.im, hx_mem.2⟩)
    (by
      have h := congrArg (fun z : WithLp 2 (Complexification symmetricL2Subspace) ↦ z.ofLp.im) hx
      simpa only [LinearPMap.complexifyL2_apply_im, WithLp.ofLp_zero, Complexification.zero_im]
        using h)
  exact Subtype.ext (WithLp.ofLp_injective 2 (Complexification.ext hre him))

theorem kinkSchrodingerC1_notMem_pointSpectrum_zero {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ} (hlam : lam < -(∑ j : Fin 3, c j)) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    (0 : ℂ) ∉ (kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).complexifyL2.pointSpectrum := by
  intro _
  rintro ⟨x, hx0, hWx⟩
  have hx_ker : x ∈
      LinearMap.ker ((kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).complexifyL2.smulSub 0) := by
    rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, hWx, zero_smul, sub_self]
  rw [kinkSchrodingerC1_ker_eq_bot hc hc₀₁ hc₁₂ hlam] at hx_ker
  exact hx0 (congrArg Subtype.val hx_ker)

/-! ### 3. Threshold Morse Index and Continuation for `λ ≤ -(π/2) ∑ c_j` -/

private lemma hasMorseIndex_congr_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →ₗ.[ℂ] H} (hAB : A = B) {hA : IsSelfAdjoint A}
    {hB : IsSelfAdjoint B} {k : ℕ} (hk : HasMorseIndex A hA k) : HasMorseIndex B hB k := by
  subst hAB; exact hk

private lemma finiteDimensional_finrank_negProj_congr_op {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →ₗ.[ℂ] H} (hAB : A = B)
    {hA : IsSelfAdjoint A} {hB : IsSelfAdjoint B} {k : ℕ}
    (h : FiniteDimensional ℂ ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).range ∧
      Module.finrank ℂ ((A.realSpectralPVM hA).proj (Iio 0) measurableSet_Iio).range ≤ k) :
    FiniteDimensional ℂ ((B.realSpectralPVM hB).proj (Iio 0) measurableSet_Iio).range ∧
      Module.finrank ℂ ((B.realSpectralPVM hB).proj (Iio 0) measurableSet_Iio).range ≤ k := by
  subst hAB; exact h

private lemma sym_h1ToL2_h2ToH1 (u : TricrystalH2) :
    tricrystalH1ToL2CLM (tricrystalH2ToH1CLM u) = tricrystalH2ToL2CLM u := by
  ext j : 1
  rw [tricrystalH1ToL2CLM_apply, tricrystalH2ToH1CLM_apply, tricrystalH2ToL2CLM_apply,
    TauCeti.Wkp.halfLineH2ValueL_apply]

private lemma tricrystalKinkH2_mem_symmetricH1Subspace {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    tricrystalH2ToH1CLM (tricrystalKinkH2 hc lam) ∈ symmetricH1Subspace := by
  rw [mem_symmetricH1Subspace_iff]
  have hcomp : ∀ i j : Fin 3, c i = c j →
      tricrystalH2ToH1CLM (tricrystalKinkH2 hc lam) i =
        tricrystalH2ToH1CLM (tricrystalKinkH2 hc lam) j := fun i j hij ↦ by
    apply W1p.ext_value
    rw [tricrystalH2ToH1CLM_apply, tricrystalH2ToH1CLM_apply,
      ← TauCeti.Wkp.halfLineH2ValueL_apply, ← TauCeti.Wkp.halfLineH2ValueL_apply]
    apply Lp.ext
    have hval := fun k ↦
      TauCeti.Wkp.halfLineH2ValueL_apply (tricrystalKinkH2 hc lam k) ▸
        W1p.value_ae_eq_halfLineEval
          (TauCeti.Wkp.halfLineH2ToH1L (tricrystalKinkH2 hc lam k))
    filter_upwards [ae_hl.mpr (hval i), ae_hl.mpr (hval j),
      ae_restrict_mem measurableSet_Ioi] with x hi hj hx
    rw [hi, hj, ← TauCeti.Wkp.halfLineH2Val_def, ← TauCeti.Wkp.halfLineH2Val_def,
      tricrystalKinkH2_apply, tricrystalKinkH2_apply,
      halfLineH2Val_kinkComponentH2 (hc i) _ (mem_Ioi.mp hx).le,
      halfLineH2Val_kinkComponentH2 (hc j) _ (mem_Ioi.mp hx).le,
      kinkShiftB_def, kinkShiftB_def, hij]
  exact ⟨hcomp 0 1 hc₀₁, hcomp 1 2 hc₁₂⟩

private lemma kinkSchrodingerC1_morseIndex_one_of_threshold {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    HasMorseIndex
      (kinkSchrodingerC1Op hc hc₀₁ hc₁₂ (-(Real.pi / 2) * ∑ j : Fin 3, c j)).complexifyL2
      (isSelfAdjoint_kinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂
        (-(Real.pi / 2) * ∑ j : Fin 3, c j)) 1 := by
  intro _
  let l₀ := -(Real.pi / 2) * ∑ j : Fin 3, c j
  have hsum_pos : 0 < ∑ j : Fin 3, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  have hl₀_lt : l₀ < -(∑ j : Fin 3, c j) := by dsimp only [l₀]; nlinarith [Real.pi_gt_three]
  obtain ⟨γ, hγ⟩ := kinkSchrodingerOp_hasLowerBound c hc l₀
  have hγ' : (tricrystalSchrodingerOp c l₀ (kinkPotential c hc l₀)
      (aestronglyMeasurable_kinkPotential c hc l₀)
      (kinkPotential_bound c hc l₀)).complexifyL2.HasLowerBound γ := by
    rw [← kinkSchrodingerOp_def]
    exact complexifyL2_hasLowerBound hγ
  have hSA_tr : IsSelfAdjoint (tricrystalSchrodingerOp c l₀ (kinkPotential c hc l₀)
      (aestronglyMeasurable_kinkPotential c hc l₀)
      (kinkPotential_bound c hc l₀)).complexifyL2 := by
    rw [← kinkSchrodingerOp_def]
    exact isSelfAdjoint_kinkSchrodingerOp_complexifyL2 c hc l₀
  have hmorse_W := (kinkSchrodinger_morseIndex_one_of_mem_Ico c hc le_rfl hl₀_lt).1
  have hmorse_tr : HasMorseIndex (tricrystalSchrodingerOp c l₀ (kinkPotential c hc l₀)
      (aestronglyMeasurable_kinkPotential c hc l₀)
      (kinkPotential_bound c hc l₀)).complexifyL2 hSA_tr 1 :=
    hasMorseIndex_congr_op (congrArg LinearPMap.complexifyL2 (kinkSchrodingerOp_def c hc l₀))
      hmorse_W
  have hle := tricrystalSchrodingerSymOp_morseIndex_le (fun j ↦ (hc j).ne') hc₀₁ hc₁₂ l₀
    (kinkPotential c hc l₀) (aestronglyMeasurable_kinkPotential c hc l₀)
    (kinkPotential_bound c hc l₀) (kinkPotential_ae_01 hc hc₀₁ l₀)
    (kinkPotential_ae_12 hc hc₁₂ l₀) hγ' hSA_tr hmorse_tr
  obtain ⟨hfd, hrk_le⟩ := finiteDimensional_finrank_negProj_congr_op
    (congrArg LinearPMap.complexifyL2 (kinkSchrodingerC1Op_def hc hc₀₁ hc₁₂ l₀).symm) hle
  have hrk_pos : 0 < Module.finrank ℂ
      (((kinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀).complexifyL2.realSpectralPVM
        (isSelfAdjoint_kinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ l₀)).proj
          (Iio 0) measurableSet_Iio).range := by
    by_contra h0
    have hbot : (((kinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀).complexifyL2.realSpectralPVM
        (isSelfAdjoint_kinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ l₀)).proj
          (Iio 0) measurableSet_Iio).range = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    have hP0 : ∀ z, ((kinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀).complexifyL2.realSpectralPVM
        (isSelfAdjoint_kinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ l₀)).proj
          (Iio 0) measurableSet_Iio z = 0 :=
      fun z ↦ (Submodule.eq_bot_iff _).mp hbot _ ⟨z, rfl⟩
    obtain ⟨hdom, hw_neg⟩ := kink_neg_witness_of_mem_Ico c hc le_rfl hl₀_lt
    let uH1 : symmetricH1Subspace :=
      ⟨tricrystalH2ToH1CLM (tricrystalKinkH2 hc l₀),
        tricrystalKinkH2_mem_symmetricH1Subspace hc hc₀₁ hc₁₂ l₀⟩
    have hu_dom : tricrystalH1ToL2CLM (uH1 : TricrystalH1) ∈
        (kinkSchrodingerOp c hc l₀).domain := by
      rwa [show tricrystalH1ToL2CLM (uH1 : TricrystalH1) =
        tricrystalH2ToL2CLM (tricrystalKinkH2 hc l₀) from
          sym_h1ToL2_h2ToH1 (tricrystalKinkH2 hc l₀)]
    obtain ⟨x_sym, hx_eq, hx_app⟩ := (kinkSchrodingerC1Op_bridges hc hc₀₁ hc₁₂ l₀).2.2 uH1 hu_dom
    have hw_sym_neg : ⟪(x_sym : symmetricL2Subspace),
        kinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀ x_sym⟫_ℝ < 0 := by
      have h1 : ((x_sym : symmetricL2Subspace) : TricrystalL2) =
          tricrystalH2ToL2CLM (tricrystalKinkH2 hc l₀) :=
        hx_eq.trans (sym_h1ToL2_h2ToH1 _)
      have h2 : ((kinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀ x_sym : symmetricL2Subspace) :
          TricrystalL2) =
          kinkSchrodingerOp c hc l₀ ⟨tricrystalH2ToL2CLM (tricrystalKinkH2 hc l₀), hdom⟩ := by
        refine hx_app.trans (congrArg (kinkSchrodingerOp c hc l₀) (Subtype.ext ?_))
        exact sym_h1ToL2_h2ToH1 _
      change ⟪((x_sym : symmetricL2Subspace) : TricrystalL2),
        ((kinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀ x_sym : symmetricL2Subspace) : TricrystalL2)⟫_ℝ < 0
      rwa [h1, h2]
    have hge := re_inner_ge_of_proj_Iio_eq_zero
      (isSelfAdjoint_kinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ l₀)
      ⟨WithLp.toLp 2 (Complexification.ofReal (x_sym : symmetricL2Subspace)),
        mem_complexifyL2_domain_ofReal _ x_sym.2⟩
      (hP0 _)
    have hge' : 0 ≤ ⟪(x_sym : symmetricL2Subspace),
        kinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀ x_sym⟫_ℝ := by
      simpa [LinearPMap.complexifyL2_ofReal, WithLp.complexification_re_inner, real_inner_comm]
        using hge
    linarith
  exact (hasMorseIndex_iff_finiteDimensional_finrank _
    (isSelfAdjoint_kinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ l₀) 1).mpr
    ⟨hfd, le_antisymm hrk_le hrk_pos⟩

/-- **Symmetric spectral continuation (`Theorem \ref{trimain}` part 2)**: for `c₀ = c₁ = c₂ > 0`
and all `λ ≤ -(π/2) ∑ c_j`, `W_λ|_{B₁}` has trivial kernel, Morse index `1`, a unique negative
eigenvalue `λ₀ < 0`, and spectral gap `σ((W_λ|_{B₁})_ℂ) ⊆ {λ₀} ∪ [r₀, ∞)` (`r₀ > 0`). -/
theorem kinkSchrodingerC1_morseIndex_one_and_gap {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ}
    (hlam : lam ≤ -(Real.pi / 2) * ∑ j : Fin 3, c j) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    let A := (kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).complexifyL2
    let hSA := isSelfAdjoint_kinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ lam
    HasMorseIndex A hSA 1 ∧
      ∃ (lam₀ r₀ : ℝ), lam₀ < 0 ∧ 0 < r₀ ∧ (lam₀ : ℂ) ∈ A.spectrum ∧
        A.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀ := by
  intro _ A hSA
  let l₀ := -(Real.pi / 2) * ∑ j : Fin 3, c j
  have hsum_pos : 0 < ∑ j : Fin 3, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  have hl₀_neg : l₀ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos Real.pi_pos two_pos))
    hsum_pos
  have hl₀_lt : l₀ < -(∑ j : Fin 3, c j) := by dsimp only [l₀]; nlinarith [Real.pi_gt_three]
  have hm_sym := hasMorseIndex_const_tricrystalSchrodingerSymOp_kinkComponent hc hc₀₁ hc₁₂
    hl₀_neg (kinkPotential c hc) (kinkShiftB c)
    (aestronglyMeasurable_kinkPotential c hc) (kinkPotential_bound c hc)
    (kinkPotential_ae_01 hc hc₀₁) (kinkPotential_ae_12 hc hc₁₂)
    (fun l _ j x ↦ abs_kinkPotential_le_one c hc l j x)
    (fun l _ j _ hx ↦ kinkPotential_eq_cos_kinkComponent hc l j hx)
    (fun l hl j ↦
      (analyticAt_kinkShiftB hc (lt_of_le_of_lt (mem_Iic.mp hl) hl₀_lt) j).continuousAt)
    (fun l _ ↦ by
      rw [← kinkSchrodingerOp_def, nonDiscreteSpectrum_kinkSchrodingerOp]
      rintro ⟨r, hr, h0⟩
      linarith [mem_Ici.mp hr, Complex.ofReal_injective h0])
    (fun l hl ↦ by
      rw [← kinkSchrodingerC1Op_def]
      exact kinkSchrodingerC1_notMem_pointSpectrum_zero hc hc₀₁ hc₁₂
        (lt_of_le_of_lt (mem_Iic.mp hl) hl₀_lt))
    (hasMorseIndex_congr_op
      (congrArg LinearPMap.complexifyL2 (kinkSchrodingerC1Op_def hc hc₀₁ hc₁₂ l₀))
      (kinkSchrodingerC1_morseIndex_one_of_threshold hc hc₀₁ hc₁₂))
    lam (mem_Iic.mpr hlam)
  have hmorse : HasMorseIndex A hSA 1 :=
    hasMorseIndex_congr_op
      (congrArg LinearPMap.complexifyL2 (kinkSchrodingerC1Op_def hc hc₀₁ hc₁₂ lam).symm)
      hm_sym
  have hnd_le : ∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ A.nonDiscreteSpectrum := fun r hr hmem ↦ by
    obtain ⟨s, hs, hsr⟩ := kinkSchrodingerC1Op_nonDiscreteSpectrum_subset hc hc₀₁ hc₁₂ lam hmem
    linarith [mem_Ici.mp hs, Complex.ofReal_injective hsr]
  have hpt0 := kinkSchrodingerC1_notMem_pointSpectrum_zero hc hc₀₁ hc₁₂ (hlam.trans_lt hl₀_lt)
  exact ⟨hmorse, morseIndex_one_unique_neg_eigenvalue_and_gap hSA hmorse hnd_le hpt0⟩

end Papers.arxiv_2104_09911

end
