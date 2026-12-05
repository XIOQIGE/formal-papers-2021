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

public import Papers.arxiv_2104_09911.AntiKinkSpectral
public import Papers.arxiv_2104_09911.SpectralContinuation

/-!
# Symmetric-Subspace Spectral Analysis of Anti-Kink Operator `L_λ` (`Proposition \ref{Appanti}`)

Formalization of the `C₁`-reducing restriction `L_λ|_{\mathcal{B}}` (`\mathcal{B} = C₁ ∩ D(L_λ)`)
for equal edge speeds `c₀ = c₁ = c₂ > 0` and `λ ≤ -(π/2) c₀` from Subsection 3.2.3
(`Proposition \ref{Appanti}`) of Angulo Pava & Plaza (`arXiv:2104.09911`):

1. `antiKinkSchrodingerC1Op`: self-adjoint reducing restriction of `L_λ` on `symmetricL2Subspace`.
2. `antiKinkSchrodingerC1_ker_eq_bot`: trivial kernel of `(L_λ|_{\mathcal{B}})_ℂ` for all `λ ∈ ℝ`
   (including the threshold `λ = -(π/2) c₀`).
3. `antiKinkSchrodingerC1_morseIndex_one_and_gap` (**Proposition `\ref{Appanti}`**): Morse index
   `1`, unique negative eigenvalue `λ₀ < 0`, and isolated spectral gap
   `σ((L_λ|_{\mathcal{B}})_ℂ) ⊆ {λ₀} ∪ [r₀, ∞)` for all `λ ≤ -(π/2) c₀`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace Interval LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p Wkp)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2Val halfLineH2ValueL)

/-! ### 1. Anti-Kink Operator Restriction to `symmetricL2Subspace` (`C₁`) -/

lemma antiKinkPotential_ae_01 {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1) (lam : ℝ) :
    antiKinkPotential c hc lam 0 =ᵐ[volume.restrict (Ioi 0)] antiKinkPotential c hc lam 1 :=
  Eventually.of_forall fun x ↦ by
    rw [antiKinkPotential_eq_cos_kinkComponent, antiKinkPotential_eq_cos_kinkComponent,
      antiKinkShiftA_def, antiKinkShiftA_def, hc₀₁]

lemma antiKinkPotential_ae_12 {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    antiKinkPotential c hc lam 1 =ᵐ[volume.restrict (Ioi 0)] antiKinkPotential c hc lam 2 :=
  Eventually.of_forall fun x ↦ by
    rw [antiKinkPotential_eq_cos_kinkComponent, antiKinkPotential_eq_cos_kinkComponent,
      antiKinkShiftA_def, antiKinkShiftA_def, hc₁₂]

/-- Self-adjoint restriction of the anti-kink/kink operator `L_λ` to `symmetricL2Subspace`
(`C₁`) for `c₀ = c₁ = c₂ > 0`. -/
def antiKinkSchrodingerC1Op {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1)
    (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    symmetricL2Subspace →ₗ.[ℝ] symmetricL2Subspace :=
  tricrystalSchrodingerSymOp hc₀₁ hc₁₂ lam (antiKinkPotential c hc lam)
    (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
    (antiKinkPotential_ae_01 hc hc₀₁ lam) (antiKinkPotential_ae_12 hc hc₁₂ lam)

theorem antiKinkSchrodingerC1Op_def {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1)
    (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam =
      tricrystalSchrodingerSymOp hc₀₁ hc₁₂ lam (antiKinkPotential c hc lam)
        (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
        (antiKinkPotential_ae_01 hc hc₀₁ lam) (antiKinkPotential_ae_12 hc hc₁₂ lam) := by
  rw [antiKinkSchrodingerC1Op]

theorem isSelfAdjoint_antiKinkSchrodingerC1Op_complexifyL2 {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    IsSelfAdjoint (antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).complexifyL2 := by
  have _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  rw [antiKinkSchrodingerC1Op_def]
  exact isSelfAdjoint_tricrystalSchrodingerSymOp_complexifyL2 (fun j ↦ (hc j).ne')
    hc₀₁ hc₁₂ lam _ _ _ _ _

theorem antiKinkSchrodingerC1Op_bridges {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1)
    (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    let L := antiKinkSchrodingerOp c hc lam
    let L_sym := antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam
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
  dsimp only [L, L_sym]
  rw [antiKinkSchrodingerOp_def, antiKinkSchrodingerC1Op_def]
  exact tricrystalSchrodingerSymOp_bridges hc₀₁ hc₁₂ lam (antiKinkPotential c hc lam)
    (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
    (antiKinkPotential_ae_01 hc hc₀₁ lam) (antiKinkPotential_ae_12 hc hc₁₂ lam)

theorem antiKinkSchrodingerC1Op_nonDiscreteSpectrum_subset {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    (antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).complexifyL2.nonDiscreteSpectrum ⊆
      Complex.ofReal '' Ici (1 : ℝ) := by
  have _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  rw [antiKinkSchrodingerC1Op_def, ← nonDiscreteSpectrum_antiKinkSchrodingerOp c hc lam,
    antiKinkSchrodingerOp_def]
  exact tricrystalSchrodingerSymOp_nonDiscreteSpectrum_subset (fun j ↦ (hc j).ne') hc₀₁ hc₁₂
    lam _ _ _ _ _

/-! ### 2. Trivial Kernel on `\mathcal{B} = C₁ ∩ D(L_λ)` for All `λ ∈ ℝ` -/

private lemma antiKinkSchrodingerC1_real_ker_eq_bot {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ)
    {x : (antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).domain}
    (hx : antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam x = 0) :
    (x : symmetricL2Subspace) = 0 := by
  obtain ⟨hx_dom, hx_app⟩ := (antiKinkSchrodingerC1Op_bridges hc hc₀₁ hc₁₂ lam).2.1 x
  have hLx0 : antiKinkSchrodingerOp c hc lam ⟨((x : symmetricL2Subspace) : TricrystalL2), hx_dom⟩ =
      0 := by
    rw [hx_app, hx, Submodule.coe_zero]
  apply Subtype.ext
  by_cases hne : lam = -(Real.pi / 2) * (c 1 + c 2 - c 0)
  · have hx_dp : ((x : symmetricL2Subspace) : TricrystalL2) ∈ tricrystalDeltaPrimeDom c lam := by
      rw [← antiKinkSchrodingerOp_domain c hc lam]; exact hx_dom
    obtain ⟨u, hu, hu_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp hx_dp
    have hxm : tricrystalH2ToL2CLM u ∈ (antiKinkSchrodingerOp c hc lam).domain :=
      hu_eq.symm ▸ hx_dom
    have hode : potentialCLM (antiKinkPotential c hc lam)
          (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
          (tricrystalH2ToL2CLM u) + tricrystalSecondDerivCLM c u = 0 := by
      rw [← antiKinkSchrodingerOp_apply hxm,
        show (⟨tricrystalH2ToL2CLM u, hxm⟩ : (antiKinkSchrodingerOp c hc lam).domain) =
          ⟨((x : symmetricL2Subspace) : TricrystalL2), hx_dom⟩ from Subtype.ext hu_eq]
      exact hLx0
    obtain ⟨α, hα⟩ := antiKink_ode_ker_eq hc hode
    have hsym := (mem_symmetricL2Subspace_iff _).mp (x : symmetricL2Subspace).2
    have hu01 : u 0 = u 1 := injective_halfLineH2ValueL <| by
      have e0 := congrArg (fun z : TricrystalL2 ↦ z 0) hu_eq
      have e1 := congrArg (fun z : TricrystalL2 ↦ z 1) hu_eq
      simpa only [tricrystalH2ToL2CLM_apply] using e0.trans (hsym.1.trans e1.symm)
    have hu12 : u 1 = u 2 := injective_halfLineH2ValueL <| by
      have e1 := congrArg (fun z : TricrystalL2 ↦ z 1) hu_eq
      have e2 := congrArg (fun z : TricrystalL2 ↦ z 2) hu_eq
      simpa only [tricrystalH2ToL2CLM_apply] using e1.trans (hsym.2.trans e2.symm)
    have hy1 : antiKinkShiftY c hc lam = 1 :=
      hne ▸ (antiKinkShiftY_eq_iff hc one_pos).mpr (antiKinkShiftFun_one c)
    have hψ_val : ∀ j : Fin 3,
        c j * halfLineH2Val (antiKinkDerivH2 (hc j) (antiKinkShiftA c hc lam j)) 0 = 2 :=
      fun j ↦ by
        have hb := (antiKinkDerivH2_boundary c hc lam j).2.1
        rw [hy1] at hb; norm_num at hb; exact hb
    have hψ_deriv : ∀ j : Fin 3,
        halfLineH2Deriv (antiKinkDerivH2 (hc j) (antiKinkShiftA c hc lam j)) 0 = 0 :=
      fun j ↦ by
        have hb := (antiKinkDerivH2_boundary c hc lam j).2.2
        rw [hy1, one_pow, sub_self, mul_zero, zero_div, mul_eq_zero] at hb
        exact hb.resolve_left (pow_ne_zero 2 (hc j).ne')
    have hu_val : ∀ j : Fin 3, c j * halfLineH2Val (u j) 0 = 2 * α j := fun j ↦ by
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
  · let y : (antiKinkSchrodingerOp c hc lam).domain :=
      ⟨((x : symmetricL2Subspace) : TricrystalL2), hx_dom⟩
    let xC : (antiKinkSchrodingerOp c hc lam).complexifyL2.domain :=
      ⟨WithLp.toLp 2 (Complexification.ofReal (y : TricrystalL2)),
        mem_complexifyL2_domain_ofReal _ y.2⟩
    have hxC_ker :
        xC ∈ LinearMap.ker ((antiKinkSchrodingerOp c hc lam).complexifyL2.smulSub 0) := by
      rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, zero_smul, zero_sub, neg_eq_zero]
      dsimp only [xC]
      rw [LinearPMap.complexifyL2_ofReal (antiKinkSchrodingerOp c hc lam) y]
      dsimp only [y]
      rw [hLx0, Complexification.ofReal_zero]
      exact WithLp.toLp_zero 2
    rw [antiKinkSchrodinger_ker_eq_bot c hc hne] at hxC_ker
    have hval := congrArg (fun z : TricrystalL2C ↦ z.ofLp.re)
      (congrArg (fun z : (antiKinkSchrodingerOp c hc lam).complexifyL2.domain ↦ (z : TricrystalL2C))
        hxC_ker)
    simpa only [xC, y, WithLp.ofLp_toLp, Complexification.ofReal_re, Submodule.coe_zero,
      WithLp.ofLp_zero, Complexification.zero_re] using hval

/-- **Trivial symmetric kernel (`Proposition \ref{Appanti}`)**: for `c₀ = c₁ = c₂ > 0` and all
`λ ∈ ℝ`, `ker((L_λ|_{\mathcal{B}})_ℂ) = ⊥`. -/
theorem antiKinkSchrodingerC1_ker_eq_bot {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1)
    (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    LinearMap.ker ((antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).complexifyL2.smulSub 0) = ⊥ := by
  intro _
  rw [Submodule.eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, zero_smul, zero_sub, neg_eq_zero] at hx
  have hx_mem := ((antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).mem_complexifyL2_domain _).mp x.2
  have hre := antiKinkSchrodingerC1_real_ker_eq_bot hc hc₀₁ hc₁₂ lam
    (x := ⟨(x : WithLp 2 (Complexification symmetricL2Subspace)).ofLp.re, hx_mem.1⟩)
    (by
      have h := congrArg (fun z : WithLp 2 (Complexification symmetricL2Subspace) ↦ z.ofLp.re) hx
      simpa only [LinearPMap.complexifyL2_apply_re, WithLp.ofLp_zero, Complexification.zero_re]
        using h)
  have him := antiKinkSchrodingerC1_real_ker_eq_bot hc hc₀₁ hc₁₂ lam
    (x := ⟨(x : WithLp 2 (Complexification symmetricL2Subspace)).ofLp.im, hx_mem.2⟩)
    (by
      have h := congrArg (fun z : WithLp 2 (Complexification symmetricL2Subspace) ↦ z.ofLp.im) hx
      simpa only [LinearPMap.complexifyL2_apply_im, WithLp.ofLp_zero, Complexification.zero_im]
        using h)
  exact Subtype.ext (WithLp.ofLp_injective 2 (Complexification.ext hre him))

theorem antiKinkSchrodingerC1_notMem_pointSpectrum_zero {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) (lam : ℝ) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    (0 : ℂ) ∉ (antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).complexifyL2.pointSpectrum := by
  intro _
  rintro ⟨x, hx0, hLx⟩
  have hx_ker : x ∈
      LinearMap.ker ((antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).complexifyL2.smulSub 0) := by
    rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, hLx, zero_smul, sub_self]
  rw [antiKinkSchrodingerC1_ker_eq_bot hc hc₀₁ hc₁₂ lam] at hx_ker
  exact hx0 (congrArg Subtype.val hx_ker)

/-! ### 3. Threshold Morse Index and Continuation (`Proposition \ref{Appanti}`) -/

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

private lemma antiKinkSchrodingerC1_morseIndex_one_of_threshold {c : Fin 3 → ℝ}
    (hc : ∀ j, 0 < c j) (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    HasMorseIndex (antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ (-(Real.pi / 2) * c 0)).complexifyL2
      (isSelfAdjoint_antiKinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ (-(Real.pi / 2) * c 0))
      1 := by
  intro _
  let l₀ := -(Real.pi / 2) * c 0
  have hl₀_neg : l₀ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos Real.pi_pos two_pos))
    (hc 0)
  obtain ⟨γ, hγ⟩ := antiKinkSchrodingerOp_hasLowerBound c hc l₀
  have hγ' : (tricrystalSchrodingerOp c l₀ (antiKinkPotential c hc l₀)
      (aestronglyMeasurable_antiKinkPotential c hc l₀)
      (antiKinkPotential_bound c hc l₀)).complexifyL2.HasLowerBound γ := by
    rw [← antiKinkSchrodingerOp_def]
    exact complexifyL2_hasLowerBound hγ
  have hSA_tr : IsSelfAdjoint (tricrystalSchrodingerOp c l₀ (antiKinkPotential c hc l₀)
      (aestronglyMeasurable_antiKinkPotential c hc l₀)
      (antiKinkPotential_bound c hc l₀)).complexifyL2 := by
    rw [← antiKinkSchrodingerOp_def]
    exact isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc l₀
  have hmorse_L := (antiKinkSchrodinger_morseIndex_one_of_mem_Ico c hc hc₀₁ hc₁₂ le_rfl hl₀_neg).1
  have hmorse_tr : HasMorseIndex (tricrystalSchrodingerOp c l₀ (antiKinkPotential c hc l₀)
      (aestronglyMeasurable_antiKinkPotential c hc l₀)
      (antiKinkPotential_bound c hc l₀)).complexifyL2 hSA_tr 1 :=
    hasMorseIndex_congr_op (congrArg LinearPMap.complexifyL2 (antiKinkSchrodingerOp_def c hc l₀))
      hmorse_L
  have hle := tricrystalSchrodingerSymOp_morseIndex_le (fun j ↦ (hc j).ne') hc₀₁ hc₁₂ l₀
    (antiKinkPotential c hc l₀) (aestronglyMeasurable_antiKinkPotential c hc l₀)
    (antiKinkPotential_bound c hc l₀) (antiKinkPotential_ae_01 hc hc₀₁ l₀)
    (antiKinkPotential_ae_12 hc hc₁₂ l₀) hγ' hSA_tr hmorse_tr
  obtain ⟨hfd, hrk_le⟩ := finiteDimensional_finrank_negProj_congr_op
    (congrArg LinearPMap.complexifyL2 (antiKinkSchrodingerC1Op_def hc hc₀₁ hc₁₂ l₀).symm) hle
  have hrk_pos : 0 < Module.finrank ℂ
      (((antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀).complexifyL2.realSpectralPVM
        (isSelfAdjoint_antiKinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ l₀)).proj
          (Iio 0) measurableSet_Iio).range := by
    by_contra h0
    have hbot : (((antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀).complexifyL2.realSpectralPVM
        (isSelfAdjoint_antiKinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ l₀)).proj
          (Iio 0) measurableSet_Iio).range = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    have hP0 : ∀ z, ((antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀).complexifyL2.realSpectralPVM
        (isSelfAdjoint_antiKinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ l₀)).proj
          (Iio 0) measurableSet_Iio z = 0 :=
      fun z ↦ (Submodule.eq_bot_iff _).mp hbot _ ⟨z, rfl⟩
    obtain ⟨w, hw_sym, hw_neg⟩ := antiKink_neg_witness_symmetric c hc hc₀₁ hc₁₂ hl₀_neg
    have hw_dp : (w : TricrystalL2) ∈ tricrystalDeltaPrimeDom c l₀ := by
      rw [← antiKinkSchrodingerOp_domain c hc l₀]; exact w.2
    obtain ⟨uH2, _, huH2⟩ := (mem_tricrystalDeltaPrimeDom_iff c l₀ _).mp hw_dp
    have hw_sym' := (mem_symmetricL2Subspace_iff _).mp hw_sym
    have hu_sym : tricrystalH2ToH1CLM uH2 ∈ symmetricH1Subspace := by
      rw [mem_symmetricH1Subspace_iff]
      have e01 : tricrystalH2ToL2CLM uH2 0 = tricrystalH2ToL2CLM uH2 1 := by
        simpa only [huH2] using hw_sym'.1
      have e12 : tricrystalH2ToL2CLM uH2 1 = tricrystalH2ToL2CLM uH2 2 := by
        simpa only [huH2] using hw_sym'.2
      rw [← sym_h1ToL2_h2ToH1] at e01 e12
      exact ⟨W1p.ext_value (by simpa only [tricrystalH1ToL2CLM_apply] using e01),
        W1p.ext_value (by simpa only [tricrystalH1ToL2CLM_apply] using e12)⟩
    let uH1 : symmetricH1Subspace := ⟨tricrystalH2ToH1CLM uH2, hu_sym⟩
    have hu_dom : tricrystalH1ToL2CLM (uH1 : TricrystalH1) ∈
        (antiKinkSchrodingerOp c hc l₀).domain := by
      rw [show tricrystalH1ToL2CLM (uH1 : TricrystalH1) = (w : TricrystalL2) from
        (sym_h1ToL2_h2ToH1 uH2).trans huH2]
      exact w.2
    obtain ⟨x_sym, hx_eq, hx_app⟩ := (antiKinkSchrodingerC1Op_bridges hc hc₀₁ hc₁₂ l₀).2.2 uH1
      hu_dom
    have hw_sym_neg : ⟪(x_sym : symmetricL2Subspace),
        antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀ x_sym⟫_ℝ < 0 := by
      have h1 : ((x_sym : symmetricL2Subspace) : TricrystalL2) = (w : TricrystalL2) :=
        hx_eq.trans ((sym_h1ToL2_h2ToH1 uH2).trans huH2)
      have h2 : ((antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀ x_sym : symmetricL2Subspace) :
          TricrystalL2) = antiKinkSchrodingerOp c hc l₀ w := by
        refine hx_app.trans (congrArg (antiKinkSchrodingerOp c hc l₀) (Subtype.ext ?_))
        exact (sym_h1ToL2_h2ToH1 uH2).trans huH2
      change ⟪((x_sym : symmetricL2Subspace) : TricrystalL2),
        ((antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀ x_sym : symmetricL2Subspace) : TricrystalL2)⟫_ℝ <
        0
      rwa [h1, h2]
    have hge := re_inner_ge_of_proj_Iio_eq_zero
      (isSelfAdjoint_antiKinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ l₀)
      ⟨WithLp.toLp 2 (Complexification.ofReal (x_sym : symmetricL2Subspace)),
        mem_complexifyL2_domain_ofReal _ x_sym.2⟩
      (hP0 _)
    have hge' : 0 ≤ ⟪(x_sym : symmetricL2Subspace),
        antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ l₀ x_sym⟫_ℝ := by
      simpa [LinearPMap.complexifyL2_ofReal, WithLp.complexification_re_inner, real_inner_comm]
        using hge
    linarith
  exact (hasMorseIndex_iff_finiteDimensional_finrank _
    (isSelfAdjoint_antiKinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ l₀) 1).mpr
    ⟨hfd, le_antisymm hrk_le hrk_pos⟩

/-- **Proposition `\ref{Appanti}`**: for `c₀ = c₁ = c₂ > 0` and all `λ ≤ -(π/2) c₀`,
`L_λ|_{\mathcal{B}}` (`antiKinkSchrodingerC1Op`) has trivial kernel, Morse index `1`, a unique
negative eigenvalue `λ₀ < 0`, and isolated spectral gap
`σ((L_λ|_{\mathcal{B}})_ℂ) ⊆ {λ₀} ∪ [r₀, ∞)` (`r₀ > 0`). -/
theorem antiKinkSchrodingerC1_morseIndex_one_and_gap {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ} (hlam : lam ≤ -(Real.pi / 2) * c 0) :
    let _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    let A := (antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).complexifyL2
    let hSA := isSelfAdjoint_antiKinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ lam
    LinearMap.ker (A.smulSub 0) = ⊥ ∧
      HasMorseIndex A hSA 1 ∧
      ∃ (lam₀ r₀ : ℝ), lam₀ < 0 ∧ 0 < r₀ ∧ (lam₀ : ℂ) ∈ A.spectrum ∧
        A.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀ := by
  intro _ A hSA
  let l₀ := -(Real.pi / 2) * c 0
  have hl₀_neg : l₀ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos Real.pi_pos two_pos))
    (hc 0)
  have hm_sym := hasMorseIndex_const_tricrystalSchrodingerSymOp_kinkComponent hc hc₀₁ hc₁₂
    hl₀_neg (antiKinkPotential c hc) (antiKinkShiftA c hc)
    (aestronglyMeasurable_antiKinkPotential c hc) (antiKinkPotential_bound c hc)
    (antiKinkPotential_ae_01 hc hc₀₁) (antiKinkPotential_ae_12 hc hc₁₂)
    (fun l _ j x ↦ abs_antiKinkPotential_le_one c hc l j x)
    (fun l _ j _ _ ↦ antiKinkPotential_eq_cos_kinkComponent c hc l j _)
    (fun l _ j ↦ (analyticAt_antiKinkShiftA hc l j).continuousAt)
    (fun l _ ↦ by
      rw [← antiKinkSchrodingerOp_def, nonDiscreteSpectrum_antiKinkSchrodingerOp]
      rintro ⟨r, hr, h0⟩
      linarith [mem_Ici.mp hr, Complex.ofReal_injective h0])
    (fun l _ ↦ by
      rw [← antiKinkSchrodingerC1Op_def]
      exact antiKinkSchrodingerC1_notMem_pointSpectrum_zero hc hc₀₁ hc₁₂ l)
    (hasMorseIndex_congr_op
      (congrArg LinearPMap.complexifyL2 (antiKinkSchrodingerC1Op_def hc hc₀₁ hc₁₂ l₀))
      (antiKinkSchrodingerC1_morseIndex_one_of_threshold hc hc₀₁ hc₁₂))
    lam (mem_Iic.mpr hlam)
  have hmorse : HasMorseIndex A hSA 1 :=
    hasMorseIndex_congr_op
      (congrArg LinearPMap.complexifyL2 (antiKinkSchrodingerC1Op_def hc hc₀₁ hc₁₂ lam).symm)
      hm_sym
  have hnd_le : ∀ r : ℝ, r ≤ 0 → (r : ℂ) ∉ A.nonDiscreteSpectrum := fun r hr hmem ↦ by
    obtain ⟨s, hs, hsr⟩ := antiKinkSchrodingerC1Op_nonDiscreteSpectrum_subset hc hc₀₁ hc₁₂ lam hmem
    linarith [mem_Ici.mp hs, Complex.ofReal_injective hsr]
  have hpt0 := antiKinkSchrodingerC1_notMem_pointSpectrum_zero hc hc₀₁ hc₁₂ lam
  refine ⟨antiKinkSchrodingerC1_ker_eq_bot hc hc₀₁ hc₁₂ lam, hmorse,
    morseIndex_one_unique_neg_eigenvalue_and_gap hSA hmorse hnd_le hpt0⟩

end Papers.arxiv_2104_09911

end
