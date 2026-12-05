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

public import Papers.arxiv_2104_09911.AntiKinkSymSpectral
public import Papers.arxiv_2104_09911.NonlinearInstability

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation

/-!
# Anti-Kink/Kink Instability for `λ < 0` (`Theorem \ref{0antimain}`) and Spectral Stability for
`λ ≥ 0` (Erratum #4)

Formalization of `Theorem \ref{0antimain}` for `λ < 0` and Erratum #4 for `λ ≥ 0` from
Angulo Pava & Plaza (`arXiv:2104.09911`):

1. `tricrystalAntiKink_unstable_of_neg`: for `c₀ = c₁ = c₂ > 0` and `λ < 0`, the stationary
   anti-kink/kink profile `Φ_{λ,δ'} = tricrystalAntiKinkProfile c hc lam` satisfies well-posedness
   in `H¹(Y) × L²(Y)`, explicit Hamiltonian eigenvalues `±μ = ±√(-λ₀)`, spectral instability, and
   perturbed nonlinear orbital instability (using the full energy space on `(-(π/2)c₀, 0)` and the
   `C₁`-symmetric reduction on `(-∞, -(π/2)c₀]`).
2. **Erratum #4** (`tricrystalAntiKink_spectrallyStable_of_nonneg`): for `c₀ = c₁ = c₂ > 0` and
   `λ ≥ 0`, `L_λ ≥ 0` implies `σ((J E)_ℂ) ⊆ iℝ`, so `Φ_{λ,δ'}` is spectrally stable (hence not
   spectrally unstable as claimed for all `λ ∈ ℝ` in `Theorem \ref{0antimain}`), verified explicitly
   by `antiKink_erratum_counterexample_zero` (`λ = 0`) and `antiKink_erratum_counterexample_one`
   (`λ = 1`).
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set TauCeti.Semigroups
open scoped ComplexConjugate ENNReal InnerProductSpace Interval LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (Complexification W1p Wkp)
open TauCeti.W1p (halfLineEval)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2ToH1L halfLineH2Val)

/-! ### 1. Congruence & `2π`-Periodicity Helpers for `Φ_{λ,δ'}` -/

private lemma hasMorseIndex_congr_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →ₗ.[ℂ] H} (hAB : A = B) {hA : IsSelfAdjoint A}
    {hB : IsSelfAdjoint B} {k : ℕ} (hk : HasMorseIndex A hA k) : HasMorseIndex B hB k := by
  subst hAB; exact hk

private lemma tricrystalSchrodingerOp_congr_proofs (c : Fin 3 → ℝ) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm₁ hVm₂ : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb₁ hVb₂ : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    tricrystalSchrodingerOp c lam V hVm₁ hVb₁ = tricrystalSchrodingerOp c lam V hVm₂ hVb₂ := rfl

/-- Continuity of each edge component of `tricrystalAntiKinkProfile`. -/
lemma continuous_tricrystalAntiKinkProfile (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) : Continuous (tricrystalAntiKinkProfile c hc lam j) := by
  match j with
  | 0 =>
    rw [tricrystalAntiKinkProfile_zero]
    exact (continuous_const.sub (continuous_kinkComponent _ _)).congr fun x ↦
      (antiKinkFirst_eq_two_pi_sub_kinkComponent _ _ x).symm
  | 1 =>
    rw [tricrystalAntiKinkProfile_one]
    exact (continuous_kinkComponent _ _).neg.congr fun x ↦
      (antiKinkOther_eq_neg_kinkComponent _ _ x).symm
  | 2 =>
    rw [tricrystalAntiKinkProfile_two]
    exact (continuous_kinkComponent _ _).neg.congr fun x ↦
      (antiKinkOther_eq_neg_kinkComponent _ _ x).symm

private lemma perturbedSineGordonNonlinearity_antiKink_eq_sym (c : Fin 3 → ℝ)
    (hc : ∀ j, 0 < c j) (lam : ℝ) :
    let φ₀ := tricrystalAntiKinkProfile c hc lam
    let hφ₀ : ∀ j : Fin 3, AEStronglyMeasurable (φ₀ j) (volume.restrict (Ioi 0)) :=
      fun j ↦ (continuous_tricrystalAntiKinkProfile c hc lam j).aestronglyMeasurable
    let φ_sym : Fin 3 → ℝ → ℝ := fun j x ↦ -kinkComponent (c j) (antiKinkShiftA c hc lam j) x
    let hφ_sym : ∀ j : Fin 3, AEStronglyMeasurable (φ_sym j) (volume.restrict (Ioi 0)) :=
      fun j ↦ (continuous_kinkComponent (c j)
        (antiKinkShiftA c hc lam j)).neg.aestronglyMeasurable
    perturbedSineGordonNonlinearity φ₀ hφ₀ = perturbedSineGordonNonlinearity φ_sym hφ_sym := by
  intro φ₀ hφ₀ φ_sym hφ_sym
  ext1 w; apply WithLp.ofLp_injective 2
  refine Prod.ext (by rw [perturbedSineGordonNonlinearity_fst, perturbedSineGordonNonlinearity_fst])
    ?_
  ext j : 1; apply Lp.ext
  filter_upwards [ae_hl.mpr (perturbedSineGordonNonlinearity_snd_ae φ₀ hφ₀ w j),
    ae_hl.mpr (perturbedSineGordonNonlinearity_snd_ae φ_sym hφ_sym w j)] with x h0 hs
  rw [h0, hs]
  match j with
  | 0 =>
    dsimp only [φ₀, φ_sym]
    rw [tricrystalAntiKinkProfile_zero, antiKinkFirst_eq_two_pi_sub_kinkComponent,
      Real.sin_two_pi_sub, ← Real.sin_neg,
      show halfLineEval (w.ofLp.1 0) x + (2 * Real.pi -
        kinkComponent (c 0) (antiKinkShiftA c hc lam 0) x) =
        (halfLineEval (w.ofLp.1 0) x + -kinkComponent (c 0) (antiKinkShiftA c hc lam 0) x) +
          2 * Real.pi by ring,
      Real.sin_add_two_pi]
  | 1 =>
    dsimp only [φ₀, φ_sym]
    rw [tricrystalAntiKinkProfile_one, antiKinkOther_eq_neg_kinkComponent]
  | 2 =>
    dsimp only [φ₀, φ_sym]
    rw [tricrystalAntiKinkProfile_two, antiKinkOther_eq_neg_kinkComponent]

private lemma tricrystalSchrodingerOp_antiKink_sym_eq (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (lam : ℝ) :
    let φ_sym : Fin 3 → ℝ → ℝ := fun j x ↦ -kinkComponent (c j) (antiKinkShiftA c hc lam j) x
    let hφ_sym : ∀ j : Fin 3, AEStronglyMeasurable (φ_sym j) (volume.restrict (Ioi 0)) :=
      fun j ↦ (continuous_kinkComponent (c j)
        (antiKinkShiftA c hc lam j)).neg.aestronglyMeasurable
    tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ_sym j x))
      (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ_sym j))
      (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩) =
      antiKinkSchrodingerOp c hc lam := by
  intro φ_sym hφ_sym
  have hcos : (fun j x ↦ Real.cos (φ_sym j x)) = antiKinkPotential c hc lam := by
    ext j x
    dsimp only [φ_sym]
    rw [Real.cos_neg, antiKinkPotential_eq_cos_kinkComponent]
  rw [antiKinkSchrodingerOp_def]
  simp_rw [hcos]

/-! ### 2. `Theorem \ref{0antimain}` for `λ < 0` -/

/-- **Theorem `\ref{0antimain}` (`λ < 0`)**: for `c₀ = c₁ = c₂ > 0` and `λ < 0`, the perturbed
sine-Gordon system around `Φ_{λ,δ'}` (`tricrystalAntiKinkProfile c hc lam`) is globally well-posed
in `H¹(Y) × L²(Y)`, the linearized operator `J E` admits nonzero eigenvalues `±μ = ±√(-λ₀)` and is
spectrally unstable, and `Φ_{λ,δ'}` is nonlinearly orbitally unstable for perturbed `H¹(Y) × L²(Y)`
flows in `X(Y) × L²(Y)`. -/
theorem tricrystalAntiKink_unstable_of_neg (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ} (hlt : lam < 0) :
    let φ := tricrystalAntiKinkProfile c hc lam
    let hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)) :=
      fun j ↦ (continuous_tricrystalAntiKinkProfile c hc lam j).aestronglyMeasurable
    (∃ S_free : StronglyContinuousSemigroup TricrystalEnergySpace,
      S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) ∧
      (∀ (Ψ : TricrystalEnergySpace) {T : ℝ}, 0 ≤ T →
        ∃ w : ℝ → TricrystalEnergySpace,
          FractionalEvolution.IsSemilinearMildSolutionOn S_free
            (perturbedSineGordonNonlinearity φ hφ) Ψ T w ∧
          ∀ w' : ℝ → TricrystalEnergySpace,
            FractionalEvolution.IsSemilinearMildSolutionOn S_free
              (perturbedSineGordonNonlinearity φ hφ) Ψ T w' → EqOn w' w (Icc 0 T)) ∧
      (∀ {T₀ : ℝ} (hT₀ : 0 ≤ T₀),
        ContDiff ℝ 2 (semilinearMildSolutionMap S_free zero_le_one
          (perturbedSineGordonNonlinearity_lipschitz φ hφ) hT₀))) ∧
      (∃ μ : ℝ, 0 < μ ∧
        ∃ (Ψpos Ψneg : TricrystalEnergySpace)
          (hPos : Ψpos ∈ (hamiltonianGenerator (antiKinkSchrodingerOp c hc lam)).domain)
          (hNeg : Ψneg ∈ (hamiltonianGenerator (antiKinkSchrodingerOp c hc lam)).domain),
          Ψpos ≠ 0 ∧ Ψneg ≠ 0 ∧
          hamiltonianGenerator (antiKinkSchrodingerOp c hc lam) ⟨Ψpos, hPos⟩ = μ • Ψpos ∧
          hamiltonianGenerator (antiKinkSchrodingerOp c hc lam) ⟨Ψneg, hNeg⟩ = (-μ) • Ψneg) ∧
      IsSpectrallyUnstable (hamiltonianGenerator (antiKinkSchrodingerOp c hc lam)) ∧
      ∀ (S_free : StronglyContinuousSemigroup TricrystalEnergySpace),
        S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) →
          IsPerturbedNonlinearlyUnstable S_free φ hφ := by
  dsimp only
  have hc_ne : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ (hc j).ne'
  have hwp := perturbedSineGordon_wellPosed_and_contDiff c hc_ne lam hlt.ne
    (tricrystalAntiKinkProfile c hc lam)
    (fun j ↦ (continuous_tricrystalAntiKinkProfile c hc lam j).aestronglyMeasurable)
  refine ⟨hwp, ?_⟩
  rcases lt_or_ge (-(Real.pi / 2) * c 0) lam with hgt | hle
  · obtain ⟨S_free₀, hS_free₀, _, _⟩ := hwp
    obtain ⟨hmorse, lam₀, r₀, hlam₀, hr₀, hmem, hsub⟩ :=
      antiKinkSchrodinger_morseIndex_one_and_gap_of_mem_Ioo c hc hc₀₁ hc₁₂ hgt hlt
    obtain ⟨om, M, hb⟩ := S_free₀.existsGrowthBound
    let V := antiKinkPotential c hc lam
    let hVm := aestronglyMeasurable_antiKinkPotential c hc lam
    let hVb := antiKinkPotential_bound c hc lam
    obtain ⟨S_lin, hS_lin, _⟩ :=
      S_free₀.exists_generator_eq_vadd hb (hamiltonianPotentialCLM V hVm hVb)
    have hS_lin' : S_lin.generator = hamiltonianGenerator (antiKinkSchrodingerOp c hc lam) := by
      rw [hS_lin, hS_free₀, ← hamiltonianGenerator_schrodinger_eq_vadd,
        ← antiKinkSchrodingerOp_def]
    let μ : ℝ := Real.sqrt (-lam₀)
    obtain ⟨hμ, Ψpos, Ψneg, hPos, hNeg, hΨpos_ne, hΨneg_ne, heigPos, heigNeg, _, _, hspec⟩ :=
      linear_instability_criterion (antiKinkSchrodingerOp c hc lam)
        (antiKinkSchrodingerOp_domain_le_range_H1 c hc lam) S_lin hS_lin'
        (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam) hmorse hlam₀ hr₀ hmem hsub
    refine ⟨⟨μ, hμ, Ψpos, Ψneg, hPos, hNeg, hΨpos_ne, hΨneg_ne, heigPos, heigNeg⟩, hspec, ?_⟩
    intro S_free hS_free
    let φ := tricrystalAntiKinkProfile c hc lam
    let hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)) :=
      fun j ↦ (continuous_tricrystalAntiKinkProfile c hc lam j).aestronglyMeasurable
    have hop_eq : tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
        (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
        (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩) =
        antiKinkSchrodingerOp c hc lam := by
      rw [antiKinkSchrodingerOp_def]
      exact tricrystalSchrodingerOp_congr_proofs c lam _ _ _ _ _
    have hSA_nl : IsSelfAdjoint (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
        (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
        (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).complexifyL2 := by
      rw [hop_eq]; exact isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam
    have hmorse_nl : HasMorseIndex (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
        (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
        (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).complexifyL2
        hSA_nl 1 :=
      hasMorseIndex_congr_op (congrArg LinearPMap.complexifyL2 hop_eq.symm) hmorse
    have hmem_nl : (lam₀ : ℂ) ∈ (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
        (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
        (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).complexifyL2.spectrum :=
      by rwa [hop_eq]
    have hsub_nl : (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ j x))
        (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ j))
        (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).complexifyL2.spectrum ⊆
        {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀ := by rwa [hop_eq]
    exact perturbed_nonlinear_instability_of_morseIndex_one c hc_ne hlt.ne φ hφ hSA_nl hmorse_nl
      hlam₀ hr₀ hmem_nl hsub_nl S_free hS_free
  · have _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
    obtain ⟨_, hmorse, lam₀, r₀, hlam₀, hr₀, hmem, hsub⟩ :=
      antiKinkSchrodingerC1_morseIndex_one_and_gap hc hc₀₁ hc₁₂ hle
    obtain ⟨hdom_sub, hres, hdom_to_sub⟩ := antiKinkSchrodingerC1Op_bridges hc hc₀₁ hc₁₂ lam
    let μ : ℝ := Real.sqrt (-lam₀)
    obtain ⟨hμ, u₀, hPos, hNeg, hu₀_ne, heigPos, heigNeg⟩ :=
      exists_hamiltonianEigenpair_of_embedding symmetricH1Subspace (antiKinkSchrodingerOp c hc lam)
        (antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam) hdom_sub hres
        (isSelfAdjoint_antiKinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ lam)
        hmorse hlam₀ hr₀ hmem hsub
    let Ψpos : TricrystalEnergySpace :=
      WithLp.toLp 2 ((u₀ : TricrystalH1), tricrystalH1ToL2CLM (μ • (u₀ : TricrystalH1)))
    let Ψneg : TricrystalEnergySpace :=
      WithLp.toLp 2 ((u₀ : TricrystalH1), tricrystalH1ToL2CLM (-(μ • (u₀ : TricrystalH1))))
    have hΨpos_ne : Ψpos ≠ 0 := fun h0 ↦ hu₀_ne <| by
      have := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.1) h0
      simpa [Ψpos] using this
    have hΨneg_ne : Ψneg ≠ 0 := fun h0 ↦ hu₀_ne <| by
      have := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.1) h0
      simpa [Ψneg] using this
    have hspec : IsSpectrallyUnstable (hamiltonianGenerator (antiKinkSchrodingerOp c hc lam)) := by
      intro hstab
      have hmem_spec : (μ : ℂ) ∈
          (hamiltonianGenerator (antiKinkSchrodingerOp c hc lam)).complexify.spectrum :=
        complex_mem_spectrum_of_eigenvector hΨpos_ne heigPos
      have hre0 := hstab (μ : ℂ) hmem_spec
      rw [Complex.ofReal_re] at hre0
      linarith
    refine ⟨⟨μ, hμ, Ψpos, Ψneg, hPos, hNeg, hΨpos_ne, hΨneg_ne, heigPos, heigNeg⟩, hspec, ?_⟩
    intro S_free hS_free
    let φ₀ := tricrystalAntiKinkProfile c hc lam
    let hφ₀ : ∀ j : Fin 3, AEStronglyMeasurable (φ₀ j) (volume.restrict (Ioi 0)) :=
      fun j ↦ (continuous_tricrystalAntiKinkProfile c hc lam j).aestronglyMeasurable
    let φ_sym : Fin 3 → ℝ → ℝ := fun j x ↦ -kinkComponent (c j) (antiKinkShiftA c hc lam j) x
    let hφ_sym : ∀ j : Fin 3, AEStronglyMeasurable (φ_sym j) (volume.restrict (Ioi 0)) :=
      fun j ↦ (continuous_kinkComponent _ _).neg.aestronglyMeasurable
    have hφ_01 : φ_sym 0 =ᵐ[volume.restrict (Ioi 0)] φ_sym 1 := Eventually.of_forall fun x ↦ by
      dsimp only [φ_sym]; rw [antiKinkShiftA_def, antiKinkShiftA_def, hc₀₁]
    have hφ_12 : φ_sym 1 =ᵐ[volume.restrict (Ioi 0)] φ_sym 2 := Eventually.of_forall fun x ↦ by
      dsimp only [φ_sym]; rw [antiKinkShiftA_def, antiKinkShiftA_def, hc₁₂]
    have hop_eq := tricrystalSchrodingerOp_antiKink_sym_eq c hc lam
    let ι : symmetricL2Subspace →ₗᵢ[ℝ] TricrystalL2 := symmetricL2Subspace.subtypeₗᵢ
    have hι_rng : LinearMap.range ι.toLinearMap = symmetricL2Subspace :=
      Submodule.range_subtype symmetricL2Subspace
    have hres_nl : ∀ ψ : (antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).domain,
        ∃ hL : ι (ψ : symmetricL2Subspace) ∈
            (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ_sym j x))
              (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ_sym j))
              (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).domain,
          tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ_sym j x))
            (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ_sym j))
            (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)
            ⟨ι (ψ : symmetricL2Subspace), hL⟩ =
            ι (antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam ψ) := fun ψ ↦ by
      obtain ⟨hL, hEq⟩ := hres ψ
      have hL' : ι (ψ : symmetricL2Subspace) ∈
          (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ_sym j x))
            (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ_sym j))
            (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).domain := by
        rw [hop_eq]; exact hL
      exact ⟨hL', (pmap_apply_eq_of_eq hop_eq hL' hL).trans hEq⟩
    have hdom_to_sub_nl : ∀ u : symmetricH1Subspace,
        ∀ hu : tricrystalH1ToL2CLM (u : TricrystalH1) ∈
            (tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ_sym j x))
              (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ_sym j))
              (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)).domain,
          ∃ x : (antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).domain,
            ι (x : symmetricL2Subspace) = tricrystalH1ToL2CLM (u : TricrystalH1) ∧
            ι (antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam x) =
              tricrystalSchrodingerOp c lam (fun j x ↦ Real.cos (φ_sym j x))
                (fun j ↦ Real.continuous_cos.comp_aestronglyMeasurable (hφ_sym j))
                (fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩)
                ⟨tricrystalH1ToL2CLM (u : TricrystalH1), hu⟩ := fun u hu ↦ by
      have hu' : tricrystalH1ToL2CLM (u : TricrystalH1) ∈
          (antiKinkSchrodingerOp c hc lam).domain := by
        rw [← hop_eq]; exact hu
      obtain ⟨x, hx1, hx2⟩ := hdom_to_sub u hu'
      refine ⟨x, hx1, hx2.trans (pmap_apply_eq_of_eq hop_eq.symm hu' hu)⟩
    have hinst := perturbed_nonlinear_instability_of_symmetric ι hι_rng hc_ne hc₀₁ hc₁₂ hlt.ne
      φ_sym hφ_sym hφ_01 hφ_12 (antiKinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam) hdom_sub hres_nl
      hdom_to_sub_nl (isSelfAdjoint_antiKinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ lam) hmorse
      hlam₀ hr₀ hmem hsub S_free hS_free
    let ⟨ε, hε, hrest⟩ := hinst
    refine ⟨ε, hε, fun δ hδ ↦ ?_⟩
    obtain ⟨z₀, T, hT, t₀, ht₀, z, hz0, hmild, hgtz⟩ := hrest δ hδ
    refine ⟨z₀, T, hT, t₀, ht₀, z, hz0, ?_, hgtz⟩
    rwa [perturbedSineGordonNonlinearity_antiKink_eq_sym c hc lam]

/-! ### 3. Erratum #4: Spectral Stability of `Φ_{λ,δ'}` for `λ ≥ 0` (`σ((J E)_ℂ) ⊆ iℝ`) -/

private lemma h1_norm_sq_le_of_antiKinkDomain {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : 0 ≤ lam) (u : TricrystalH1)
    (hu : tricrystalH1ToL2CLM u ∈ (antiKinkSchrodingerOp c hc lam).domain) :
    let cmin := min (c 0 ^ 2) (min (c 1 ^ 2) (c 2 ^ 2))
    cmin * ‖u‖ ^ 2 ≤ (cmin + 2) * ‖tricrystalH1ToL2CLM u‖ ^ 2 +
      ‖antiKinkSchrodingerOp c hc lam ⟨tricrystalH1ToL2CLM u, hu⟩‖ ^ 2 := by
  intro cmin
  have hcmin : 0 < cmin := lt_min (sq_pos_of_ne_zero (hc 0).ne')
    (lt_min (sq_pos_of_ne_zero (hc 1).ne') (sq_pos_of_ne_zero (hc 2).ne'))
  have hx_dp : tricrystalH1ToL2CLM u ∈ tricrystalDeltaPrimeDom c lam :=
    antiKinkSchrodingerOp_domain c hc lam ▸ hu
  obtain ⟨uH2, huH2, huH2_eq⟩ := (mem_tricrystalDeltaPrimeDom_iff c lam _).mp hx_dp
  have hu_eq : u = tricrystalH2ToH1CLM uH2 :=
    injective_tricrystalH1ToL2CLM (huH2_eq.symm.trans (tricrystalH1ToL2CLM_H2ToH1 uH2).symm)
  have hxm : tricrystalH2ToL2CLM uH2 ∈ (antiKinkSchrodingerOp c hc lam).domain :=
    huH2_eq.symm ▸ hu
  have hLx_eq : antiKinkSchrodingerOp c hc lam ⟨tricrystalH1ToL2CLM u, hu⟩ =
      potentialCLM (antiKinkPotential c hc lam) (aestronglyMeasurable_antiKinkPotential c hc lam)
        (antiKinkPotential_bound c hc lam) (tricrystalH1ToL2CLM u) +
        tricrystalSecondDerivCLM c uH2 := by
    rw [show (⟨tricrystalH1ToL2CLM u, hu⟩ : (antiKinkSchrodingerOp c hc lam).domain) =
      ⟨tricrystalH2ToL2CLM uH2, hxm⟩ from Subtype.ext huH2_eq.symm,
      antiKinkSchrodingerOp_apply hxm, huH2_eq]
  have hgreen := tricrystalLaplacianExt_inner_h1 c lam huH2 u
  have hbc : 0 ≤ (c 0 * halfLineH2Deriv (uH2 0) 0) * (∑ j : Fin 3, c j * halfLineEval (u j) 0) := by
    have hsum : ∑ j : Fin 3, c j * halfLineEval (u j) 0 =
        ∑ j : Fin 3, c j * halfLineH2Val (uH2 j) 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [hu_eq, tricrystalH2ToH1CLM_apply, TauCeti.Wkp.halfLineH2Val_def]
    rw [hsum, huH2.2.2]
    nlinarith [sq_nonneg (c 0 * halfLineH2Deriv (uH2 0) 0)]
  have hgrad : cmin * ‖tricrystalH1DerivCLM u‖ ^ 2 ≤
      ∑ j : Fin 3, c j ^ 2 * ‖W1p.gradient (u j)‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [tricrystalH1DerivCLM_apply]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hT_lb : cmin * ‖tricrystalH1DerivCLM u‖ ^ 2 ≤
      ⟪tricrystalSecondDerivCLM c uH2, tricrystalH1ToL2CLM u⟫_ℝ := by
    have hgr_eq : ∀ j : Fin 3,
        ⟪W1p.gradient (halfLineH2ToH1L (uH2 j)), W1p.gradient (u j)⟫_ℝ = ‖W1p.gradient (u j)‖ ^ 2 :=
      fun j ↦ by
        have hg : halfLineH2ToH1L (uH2 j) = u j := by rw [hu_eq, tricrystalH2ToH1CLM_apply]
        rw [hg, real_inner_self_eq_norm_sq]
    simp_rw [hgr_eq] at hgreen
    linarith
  have hV_lb : -(‖tricrystalH1ToL2CLM u‖ ^ 2) ≤
      ⟪potentialCLM (antiKinkPotential c hc lam) (aestronglyMeasurable_antiKinkPotential c hc lam)
        (antiKinkPotential_bound c hc lam) (tricrystalH1ToL2CLM u), tricrystalH1ToL2CLM u⟫_ℝ := by
    have h1 := (abs_le.mp (inner_potentialCLM_norm_le (antiKinkPotential c hc lam)
      (aestronglyMeasurable_antiKinkPotential c hc lam) (antiKinkPotential_bound c hc lam)
      (abs_antiKinkPotential_le_one c hc lam) (tricrystalH1ToL2CLM u))).1
    rwa [real_inner_comm]
  have hL_lb : cmin * ‖tricrystalH1DerivCLM u‖ ^ 2 - ‖tricrystalH1ToL2CLM u‖ ^ 2 ≤
      ⟪tricrystalH1ToL2CLM u, antiKinkSchrodingerOp c hc lam ⟨tricrystalH1ToL2CLM u, hu⟩⟫_ℝ := by
    rw [hLx_eq, real_inner_comm, inner_add_left]
    linarith
  have hCS : ⟪tricrystalH1ToL2CLM u, antiKinkSchrodingerOp c hc lam ⟨tricrystalH1ToL2CLM u, hu⟩⟫_ℝ ≤
      ‖tricrystalH1ToL2CLM u‖ ^ 2 +
        ‖antiKinkSchrodingerOp c hc lam ⟨tricrystalH1ToL2CLM u, hu⟩‖ ^ 2 := by
    have h1 := real_inner_le_norm (tricrystalH1ToL2CLM u)
      (antiKinkSchrodingerOp c hc lam ⟨tricrystalH1ToL2CLM u, hu⟩)
    nlinarith [sq_nonneg (‖tricrystalH1ToL2CLM u‖ -
      ‖antiKinkSchrodingerOp c hc lam ⟨tricrystalH1ToL2CLM u, hu⟩‖)]
  rw [tricrystalH1_norm_sq_eq u, mul_add]
  linarith

private lemma exists_h1Resolvent_of_nonneg {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ} (hlam : 0 ≤ lam) (z : ℂ) (hz : z.re ≠ 0) :
    let L := antiKinkSchrodingerOp c hc lam
    let ιC : WithLp 2 (Complexification TricrystalH1) →L[ℂ] TricrystalL2C :=
      tricrystalH1ToL2CLM.complexifyL2
    (-(z ^ 2) ∈ L.complexifyL2.resolventSet) ∧
      ∃ (R_H1 : TricrystalL2C →L[ℂ] WithLp 2 (Complexification TricrystalH1)),
        ∀ y : TricrystalL2C, ιC (R_H1 y) = L.complexifyL2.resolvent (-(z ^ 2)) y := by
  intro L ιC
  have hSA := isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc lam
  have hw : -(z ^ 2) ∈ L.complexifyL2.resolventSet := by
    by_cases hzim : z.im = 0
    · have hw_eq : -(z ^ 2) = -((z.re ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [sq, hzim]
      have hw_lt : 0 < z.re ^ 2 := sq_pos_of_ne_zero hz
      have hL_nn : L.complexifyL2.IsNonnegative := fun w ↦ by
        simpa only [zero_mul] using complexifyL2_hasLowerBound
          (antiKinkSchrodingerOp_isNonnegative c hc hc₀₁ hc₁₂ hlam) w
      rw [hw_eq]
      exact hSA.neg_ofReal_mem_resolventSet_of_isNonnegative hL_nn hw_lt
    · have hw_im : (-(z ^ 2)).im ≠ 0 := by
        have him : (-(z ^ 2)).im = -(2 * z.re * z.im) := by
          rw [sq]; simp [Complex.mul_im]; ring
        rw [him]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hz) hzim)
      exact hSA.mem_resolventSet_of_im_ne_zero hw_im
  let R₀ := L.complexifyL2.resolvent (-(z ^ 2))
  have hι_inj : Function.Injective ιC := fun u v h ↦ by
    apply WithLp.ofLp_injective 2; apply Complexification.ext
    · exact injective_tricrystalH1ToL2CLM (by
        simpa only [ιC, ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_re] using
          congrArg (fun w : TricrystalL2C ↦ w.ofLp.re) h)
    · exact injective_tricrystalH1ToL2CLM (by
        simpa only [ιC, ofLp_complexifyL2_apply,
          ContinuousLinearMap.complexify_apply_im] using
          congrArg (fun w : TricrystalL2C ↦ w.ofLp.im) h)
  have hdom_re : ∀ y : TricrystalL2C,
      ∃ u : TricrystalH1, tricrystalH1ToL2CLM u = (R₀ y).ofLp.re := fun y ↦ by
    have hmem := (L.mem_complexifyL2_domain _).mp (LinearPMap.resolvent_mem_domain hw y)
    obtain ⟨u, hu⟩ := antiKinkSchrodingerOp_domain_le_range_H1 c hc lam hmem.1
    exact ⟨u, hu⟩
  have hdom_im : ∀ y : TricrystalL2C,
      ∃ u : TricrystalH1, tricrystalH1ToL2CLM u = (R₀ y).ofLp.im := fun y ↦ by
    have hmem := (L.mem_complexifyL2_domain _).mp (LinearPMap.resolvent_mem_domain hw y)
    obtain ⟨u, hu⟩ := antiKinkSchrodingerOp_domain_le_range_H1 c hc lam hmem.2
    exact ⟨u, hu⟩
  let g : TricrystalL2C → WithLp 2 (Complexification TricrystalH1) := fun y ↦
    WithLp.toLp 2 ⟨Classical.choose (hdom_re y), Classical.choose (hdom_im y)⟩
  have hg_eq : ∀ y : TricrystalL2C, ιC (g y) = R₀ y := fun y ↦ by
    apply WithLp.ofLp_injective 2; apply Complexification.ext
    · simpa only [ιC, g, ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
        WithLp.ofLp_toLp] using Classical.choose_spec (hdom_re y)
    · simpa only [ιC, g, ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im,
        WithLp.ofLp_toLp] using Classical.choose_spec (hdom_im y)
  let cmin := min (c 0 ^ 2) (min (c 1 ^ 2) (c 2 ^ 2))
  have hcmin : 0 < cmin := lt_min (sq_pos_of_ne_zero (hc 0).ne')
    (lt_min (sq_pos_of_ne_zero (hc 1).ne') (sq_pos_of_ne_zero (hc 2).ne'))
  let K : ℝ := Real.sqrt (max ((cmin + 2) / cmin) (1 / cmin))
  let C : ℝ := K * (‖R₀‖ + (‖-(z ^ 2)‖ * ‖R₀‖ + 1))
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  have hC_nn : 0 ≤ C := by positivity
  have hbound : ∀ y : TricrystalL2C, ‖g y‖ ≤ C * ‖y‖ := fun y ↦ by
    have hmem := (L.mem_complexifyL2_domain _).mp (LinearPMap.resolvent_mem_domain hw y)
    have hr_dom : tricrystalH1ToL2CLM (g y).ofLp.re ∈ L.domain := by
      have hre := congrArg (fun w : TricrystalL2C ↦ w.ofLp.re) (hg_eq y)
      rw [ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re] at hre
      rw [hre]; exact hmem.1
    have hi_dom : tricrystalH1ToL2CLM (g y).ofLp.im ∈ L.domain := by
      have him := congrArg (fun w : TricrystalL2C ↦ w.ofLp.im) (hg_eq y)
      rw [ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im] at him
      rw [him]; exact hmem.2
    have hbd_re := h1_norm_sq_le_of_antiKinkDomain hc hlam (g y).ofLp.re hr_dom
    have hbd_im := h1_norm_sq_le_of_antiKinkDomain hc hlam (g y).ofLp.im hi_dom
    have hre_eq : tricrystalH1ToL2CLM (g y).ofLp.re = (R₀ y).ofLp.re := by
      have h := congrArg (fun w : TricrystalL2C ↦ w.ofLp.re) (hg_eq y)
      simpa only [ιC, ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re] using h
    have him_eq : tricrystalH1ToL2CLM (g y).ofLp.im = (R₀ y).ofLp.im := by
      have h := congrArg (fun w : TricrystalL2C ↦ w.ofLp.im) (hg_eq y)
      simpa only [ιC, ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im] using h
    have hL_re : L ⟨tricrystalH1ToL2CLM (g y).ofLp.re, hr_dom⟩ =
        (L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩).ofLp.re := by
      rw [LinearPMap.complexifyL2_apply_re]
      exact congrArg L (Subtype.ext hre_eq)
    have hL_im : L ⟨tricrystalH1ToL2CLM (g y).ofLp.im, hi_dom⟩ =
        (L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩).ofLp.im := by
      rw [LinearPMap.complexifyL2_apply_im]
      exact congrArg L (Subtype.ext him_eq)
    have hsq : ‖g y‖ ^ 2 ≤ K ^ 2 * (‖R₀ y‖ ^ 2 +
        ‖L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩‖ ^ 2) := by
      have h1 : ‖g y‖ ^ 2 = ‖(g y).ofLp.re‖ ^ 2 + ‖(g y).ofLp.im‖ ^ 2 :=
        WithLp.complexification_norm_sq_eq _
      have h2 : ‖R₀ y‖ ^ 2 = ‖(R₀ y).ofLp.re‖ ^ 2 + ‖(R₀ y).ofLp.im‖ ^ 2 :=
        WithLp.complexification_norm_sq_eq _
      have h3 : ‖L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩‖ ^ 2 =
          ‖(L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩).ofLp.re‖ ^ 2 +
          ‖(L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩).ofLp.im‖ ^ 2 :=
        WithLp.complexification_norm_sq_eq _
      have hsum : cmin * ‖g y‖ ^ 2 ≤
          (cmin + 2) * ‖R₀ y‖ ^ 2 +
          ‖L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩‖ ^ 2 := by
        have hr_norm : ‖tricrystalH1ToL2CLM (g y).ofLp.re‖ = ‖(R₀ y).ofLp.re‖ :=
          congrArg norm hre_eq
        have hi_norm : ‖tricrystalH1ToL2CLM (g y).ofLp.im‖ = ‖(R₀ y).ofLp.im‖ :=
          congrArg norm him_eq
        have hLr_norm : ‖L ⟨tricrystalH1ToL2CLM (g y).ofLp.re, hr_dom⟩‖ =
            ‖(L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩).ofLp.re‖ :=
          congrArg norm hL_re
        have hLi_norm : ‖L ⟨tricrystalH1ToL2CLM (g y).ofLp.im, hi_dom⟩‖ =
            ‖(L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩).ofLp.im‖ :=
          congrArg norm hL_im
        rw [h1, h2, h3]
        dsimp only [cmin] at hbd_re hbd_im ⊢
        rw [hr_norm, hLr_norm] at hbd_re
        rw [hi_norm, hLi_norm] at hbd_im
        linarith
      have hdiv : ‖g y‖ ^ 2 ≤ ((cmin + 2) / cmin) * ‖R₀ y‖ ^ 2 +
          (1 / cmin) * ‖L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, ← add_div, le_div_iff₀ hcmin]
        linarith
      have hKsq : K ^ 2 = max ((cmin + 2) / cmin) (1 / cmin) :=
        Real.sq_sqrt (le_max_of_le_right (by positivity))
      rw [hKsq]
      calc ‖g y‖ ^ 2
          ≤ ((cmin + 2) / cmin) * ‖R₀ y‖ ^ 2 +
              (1 / cmin) * ‖L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩‖ ^ 2 := hdiv
        _ ≤ max ((cmin + 2) / cmin) (1 / cmin) * ‖R₀ y‖ ^ 2 +
              max ((cmin + 2) / cmin) (1 / cmin) *
                ‖L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩‖ ^ 2 := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
        _ = max ((cmin + 2) / cmin) (1 / cmin) * (‖R₀ y‖ ^ 2 +
              ‖L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩‖ ^ 2) := by ring
    have hL_bd : ‖L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩‖ ≤
        (‖-(z ^ 2)‖ * ‖R₀‖ + 1) * ‖y‖ := by
      rw [LinearPMap.apply_resolvent hw y]
      calc ‖-(z ^ 2) • R₀ y - y‖
          ≤ ‖-(z ^ 2) • R₀ y‖ + ‖y‖ := norm_sub_le _ _
        _ = ‖-(z ^ 2)‖ * ‖R₀ y‖ + ‖y‖ := by rw [norm_smul]
        _ ≤ ‖-(z ^ 2)‖ * (‖R₀‖ * ‖y‖) + ‖y‖ := by gcongr; exact R₀.le_opNorm y
        _ = (‖-(z ^ 2)‖ * ‖R₀‖ + 1) * ‖y‖ := by ring
    have hsum_bd : ‖R₀ y‖ ^ 2 +
        ‖L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩‖ ^ 2 ≤
        ((‖R₀‖ + (‖-(z ^ 2)‖ * ‖R₀‖ + 1)) * ‖y‖) ^ 2 := by
      have h1 : ‖R₀ y‖ ≤ ‖R₀‖ * ‖y‖ := R₀.le_opNorm y
      have h1sq : ‖R₀ y‖ ^ 2 ≤ (‖R₀‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2sq : ‖L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩‖ ^ 2 ≤
          ((‖-(z ^ 2)‖ * ‖R₀‖ + 1) * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hL_bd 2
      have hcross : 0 ≤ 2 * (‖R₀‖ * ‖y‖) * ((‖-(z ^ 2)‖ * ‖R₀‖ + 1) * ‖y‖) := by positivity
      linarith [show ((‖R₀‖ + (‖-(z ^ 2)‖ * ‖R₀‖ + 1)) * ‖y‖) ^ 2 =
        (‖R₀‖ * ‖y‖) ^ 2 + ((‖-(z ^ 2)‖ * ‖R₀‖ + 1) * ‖y‖) ^ 2 +
          2 * (‖R₀‖ * ‖y‖) * ((‖-(z ^ 2)‖ * ‖R₀‖ + 1) * ‖y‖) by ring]
    have hsq2 : ‖g y‖ ^ 2 ≤ (C * ‖y‖) ^ 2 := by
      calc ‖g y‖ ^ 2
          ≤ K ^ 2 * (‖R₀ y‖ ^ 2 +
              ‖L.complexifyL2 ⟨R₀ y, LinearPMap.resolvent_mem_domain hw y⟩‖ ^ 2) := hsq
        _ ≤ K ^ 2 * ((‖R₀‖ + (‖-(z ^ 2)‖ * ‖R₀‖ + 1)) * ‖y‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_bd (sq_nonneg K)
        _ = (C * ‖y‖) ^ 2 := by dsimp only [C]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _))).mp hsq2
  let R_H1 : TricrystalL2C →L[ℂ] WithLp 2 (Complexification TricrystalH1) :=
    LinearMap.mkContinuous
      { toFun := g
        map_add' := fun y₁ y₂ ↦ hι_inj (by rw [map_add, hg_eq, hg_eq, hg_eq, map_add])
        map_smul' := fun a y ↦ hι_inj (by rw [map_smul, RingHom.id_apply, hg_eq, hg_eq, map_smul]) }
      C hbound
  exact ⟨hw, R_H1, fun y ↦ hg_eq y⟩

private abbrev TricrystalH1C : Type := WithLp 2 (Complexification TricrystalH1)

private abbrev TricrystalEnergySpaceC : Type := WithLp 2 (Complexification TricrystalEnergySpace)

private def energyFstCLM : TricrystalEnergySpace →L[ℝ] TricrystalH1 :=
  (ContinuousLinearMap.fst ℝ TricrystalH1 TricrystalL2).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).toContinuousLinearMap

private def energySndCLM : TricrystalEnergySpace →L[ℝ] TricrystalL2 :=
  (ContinuousLinearMap.snd ℝ TricrystalH1 TricrystalL2).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).toContinuousLinearMap

private def energyInlCLM : TricrystalH1 →L[ℝ] TricrystalEnergySpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ TricrystalH1 TricrystalL2)

private def energyInrCLM : TricrystalL2 →L[ℝ] TricrystalEnergySpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ TricrystalH1 TricrystalL2).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ TricrystalH1 TricrystalL2)

private lemma energyFstCLM_apply (v : TricrystalEnergySpace) : energyFstCLM v = v.ofLp.1 := by
  simp [energyFstCLM]

private lemma energySndCLM_apply (v : TricrystalEnergySpace) : energySndCLM v = v.ofLp.2 := by
  simp [energySndCLM]

private def energyFstC : TricrystalEnergySpaceC →L[ℂ] TricrystalH1C :=
  energyFstCLM.complexifyL2

private def energySndC : TricrystalEnergySpaceC →L[ℂ] TricrystalL2C :=
  energySndCLM.complexifyL2

private def energyInlC : TricrystalH1C →L[ℂ] TricrystalEnergySpaceC :=
  energyInlCLM.complexifyL2

private def energyInrC : TricrystalL2C →L[ℂ] TricrystalEnergySpaceC :=
  energyInrCLM.complexifyL2

private lemma energyFstC_re (w : TricrystalEnergySpaceC) :
    (energyFstC w).ofLp.re = w.ofLp.re.ofLp.1 := by
  rw [energyFstC, ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
    energyFstCLM_apply]

private lemma energyFstC_im (w : TricrystalEnergySpaceC) :
    (energyFstC w).ofLp.im = w.ofLp.im.ofLp.1 := by
  rw [energyFstC, ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im,
    energyFstCLM_apply]

private lemma energySndC_re (w : TricrystalEnergySpaceC) :
    (energySndC w).ofLp.re = w.ofLp.re.ofLp.2 := by
  rw [energySndC, ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
    energySndCLM_apply]

private lemma energySndC_im (w : TricrystalEnergySpaceC) :
    (energySndC w).ofLp.im = w.ofLp.im.ofLp.2 := by
  rw [energySndC, ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im,
    energySndCLM_apply]

private lemma energyFstC_inl : energyFstC.comp energyInlC = ContinuousLinearMap.id ℂ _ := by
  dsimp only [energyFstC, energyInlC]
  rw [← ContinuousLinearMap.complexifyL2_comp]
  convert ContinuousLinearMap.complexifyL2_id
  ext1 x; simp [energyFstCLM, energyInlCLM]

private lemma energyFstC_inr : energyFstC.comp energyInrC = 0 := by
  dsimp only [energyFstC, energyInrC]
  rw [← ContinuousLinearMap.complexifyL2_comp]
  convert ContinuousLinearMap.complexifyL2_zero
  ext1 x; simp [energyFstCLM, energyInrCLM]

private lemma energySndC_inl : energySndC.comp energyInlC = 0 := by
  dsimp only [energySndC, energyInlC]
  rw [← ContinuousLinearMap.complexifyL2_comp]
  convert ContinuousLinearMap.complexifyL2_zero
  ext1 x; simp [energySndCLM, energyInlCLM]

private lemma energySndC_inr : energySndC.comp energyInrC = ContinuousLinearMap.id ℂ _ := by
  dsimp only [energySndC, energyInrC]
  rw [← ContinuousLinearMap.complexifyL2_comp]
  convert ContinuousLinearMap.complexifyL2_id
  ext1 x; simp [energySndCLM, energyInrCLM]

private lemma energySpaceC_ext {a b : TricrystalEnergySpaceC}
    (h1 : energyFstC a = energyFstC b) (h2 : energySndC a = energySndC b) : a = b := by
  apply WithLp.ofLp_injective 2
  apply Complexification.ext
  · apply WithLp.ofLp_injective 2
    exact Prod.ext
      (by simpa only [energyFstC_re] using congrArg (fun z : TricrystalH1C ↦ z.ofLp.re) h1)
      (by simpa only [energySndC_re] using congrArg (fun z : TricrystalL2C ↦ z.ofLp.re) h2)
  · apply WithLp.ofLp_injective 2
    exact Prod.ext
      (by simpa only [energyFstC_im] using congrArg (fun z : TricrystalH1C ↦ z.ofLp.im) h1)
      (by simpa only [energySndC_im] using congrArg (fun z : TricrystalL2C ↦ z.ofLp.im) h2)

private lemma hamiltonianGenerator_real_components {L : TricrystalL2 →ₗ.[ℝ] TricrystalL2}
    {w : TricrystalEnergySpace} (hw : w ∈ (hamiltonianGenerator L).domain) :
    ∃ (hu : tricrystalH1ToL2CLM w.ofLp.1 ∈ L.domain),
      tricrystalH1ToL2CLM ((hamiltonianGenerator L ⟨w, hw⟩).ofLp.1) = w.ofLp.2 ∧
      (hamiltonianGenerator L ⟨w, hw⟩).ofLp.2 = -L ⟨tricrystalH1ToL2CLM w.ofLp.1, hu⟩ := by
  have hw' := hw
  rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff] at hw'
  rcases hw' with ⟨hu, v, hv⟩
  rw [ContinuousLinearMap.coe_coe] at hv
  let w' : TricrystalEnergySpace := WithLp.toLp 2 (w.ofLp.1, tricrystalH1ToL2CLM v)
  have hw_eq : w = w' := WithLp.ofLp_injective 2 (Prod.ext rfl hv.symm)
  have hw'_dom : w' ∈ (hamiltonianGenerator L).domain := hw_eq ▸ hw
  have hG : hamiltonianGenerator L ⟨w, hw⟩ = hamiltonianGenerator L ⟨w', hw'_dom⟩ :=
    congrArg (hamiltonianGenerator L) (Subtype.ext hw_eq)
  rw [hamiltonianGenerator_apply hu hw'_dom] at hG
  refine ⟨hu, ?_, ?_⟩
  · have h1 := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.1) hG
    rw [WithLp.ofLp_toLp] at h1
    rw [h1, hv]
  · have h2 := congrArg (fun z : TricrystalEnergySpace ↦ z.ofLp.2) hG
    rw [WithLp.ofLp_toLp] at h2
    exact h2

private lemma hamiltonianGenerator_complexifyL2_mem_L {L : TricrystalL2 →ₗ.[ℝ] TricrystalL2}
    (x : (hamiltonianGenerator L).complexifyL2.domain) :
    tricrystalH1ToL2CLM.complexifyL2 (energyFstC x.1) ∈ L.complexifyL2.domain := by
  have hx := ((hamiltonianGenerator L).mem_complexifyL2_domain _).mp x.2
  rw [hamiltonianGenerator_domain, mem_energyOpDomain_iff, mem_energyOpDomain_iff] at hx
  rw [LinearPMap.mem_complexifyL2_domain, ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
    energyFstC_re, energyFstC_im]
  exact ⟨hx.1.1, hx.2.1⟩

private lemma hamiltonianGenerator_complexifyL2_fst {L : TricrystalL2 →ₗ.[ℝ] TricrystalL2}
    (x : (hamiltonianGenerator L).complexifyL2.domain) :
    tricrystalH1ToL2CLM.complexifyL2 (energyFstC ((hamiltonianGenerator L).complexifyL2 x)) =
      energySndC x.1 := by
  have hx := ((hamiltonianGenerator L).mem_complexifyL2_domain _).mp x.2
  obtain ⟨_, hre, _⟩ := hamiltonianGenerator_real_components hx.1
  obtain ⟨_, him, _⟩ := hamiltonianGenerator_real_components hx.2
  apply WithLp.ofLp_injective 2; apply Complexification.ext
  · rw [ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re, energyFstC_re,
      energySndC_re, LinearPMap.complexifyL2_apply_re]
    exact hre
  · rw [ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im, energyFstC_im,
      energySndC_im, LinearPMap.complexifyL2_apply_im]
    exact him

private lemma hamiltonianGenerator_complexifyL2_snd {L : TricrystalL2 →ₗ.[ℝ] TricrystalL2}
    (x : (hamiltonianGenerator L).complexifyL2.domain) :
    energySndC ((hamiltonianGenerator L).complexifyL2 x) =
      -L.complexifyL2 ⟨tricrystalH1ToL2CLM.complexifyL2 (energyFstC x.1),
        hamiltonianGenerator_complexifyL2_mem_L x⟩ := by
  have hx := ((hamiltonianGenerator L).mem_complexifyL2_domain _).mp x.2
  obtain ⟨_, _, hre⟩ := hamiltonianGenerator_real_components hx.1
  obtain ⟨_, _, him⟩ := hamiltonianGenerator_real_components hx.2
  apply WithLp.ofLp_injective 2; apply Complexification.ext
  · rw [energySndC_re, LinearPMap.complexifyL2_apply_re, WithLp.ofLp_neg,
      Complexification.neg_re, LinearPMap.complexifyL2_apply_re, hre]
    congr 1; apply congrArg L; apply Subtype.ext; dsimp only
    rw [ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re, energyFstC_re]
  · rw [energySndC_im, LinearPMap.complexifyL2_apply_im, WithLp.ofLp_neg,
      Complexification.neg_im, LinearPMap.complexifyL2_apply_im, him]
    congr 1; apply congrArg L; apply Subtype.ext; dsimp only
    rw [ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im, energyFstC_im]

private lemma hamiltonianGenerator_mem_resolventSet_of_h1Resolvent
    (L : TricrystalL2 →ₗ.[ℝ] TricrystalL2) (z : ℂ)
    (hw_res : -(z ^ 2) ∈ L.complexifyL2.resolventSet)
    (R_H1 : TricrystalL2C →L[ℂ] TricrystalH1C)
    (hR_H1 : ∀ y : TricrystalL2C,
      tricrystalH1ToL2CLM.complexifyL2 (R_H1 y) = L.complexifyL2.resolvent (-(z ^ 2)) y) :
    z ∈ (hamiltonianGenerator L).complexifyL2.resolventSet := by
  let ιC : TricrystalH1C →L[ℂ] TricrystalL2C := tricrystalH1ToL2CLM.complexifyL2
  let R₀ : TricrystalL2C →L[ℂ] TricrystalL2C := L.complexifyL2.resolvent (-(z ^ 2))
  have hι_inj : Function.Injective ιC := fun u v h ↦ by
    apply WithLp.ofLp_injective 2; apply Complexification.ext
    · exact injective_tricrystalH1ToL2CLM (by
        simpa only [ιC, ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re] using
          congrArg (fun w : TricrystalL2C ↦ w.ofLp.re) h)
    · exact injective_tricrystalH1ToL2CLM (by
        simpa only [ιC, ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_im] using
          congrArg (fun w : TricrystalL2C ↦ w.ofLp.im) h)
  let rhsCLM : TricrystalEnergySpaceC →L[ℂ] TricrystalL2C :=
    -(z • (ιC.comp energyFstC) + energySndC)
  let uCLM : TricrystalEnergySpaceC →L[ℂ] TricrystalH1C := R_H1.comp rhsCLM
  let v₁CLM : TricrystalEnergySpaceC →L[ℂ] TricrystalH1C := z • uCLM - energyFstC
  let R_E : TricrystalEnergySpaceC →L[ℂ] TricrystalEnergySpaceC :=
    energyInlC.comp uCLM + energyInrC.comp (ιC.comp v₁CLM)
  have hrhs_apply : ∀ y : TricrystalEnergySpaceC,
      rhsCLM y = -(z • ιC (energyFstC y) + energySndC y) := fun y ↦ by
    simp only [rhsCLM, neg_apply, add_apply, smul_apply, comp_apply]
  have hR_E_p₁ : ∀ w, energyFstC (R_E w) = uCLM w := fun w ↦ by
    change energyFstC (energyInlC (uCLM w) + energyInrC (ιC (v₁CLM w))) = uCLM w
    rw [map_add, ← comp_apply, energyFstC_inl, id_apply, ← comp_apply, energyFstC_inr,
      zero_apply, add_zero]
  have hR_E_p₂ : ∀ w, energySndC (R_E w) = ιC (v₁CLM w) := fun w ↦ by
    change energySndC (energyInlC (uCLM w) + energyInrC (ιC (v₁CLM w))) = ιC (v₁CLM w)
    rw [map_add, ← comp_apply, energySndC_inl, zero_apply, ← comp_apply, energySndC_inr,
      id_apply, zero_add]
  have hR_E_mem : ∀ w, R_E w ∈ (hamiltonianGenerator L).complexifyL2.domain := fun w ↦ by
    rw [LinearPMap.mem_complexifyL2_domain, hamiltonianGenerator_domain,
      mem_energyOpDomain_iff, mem_energyOpDomain_iff]
    have hu_mem := (L.mem_complexifyL2_domain _).mp
      (LinearPMap.resolvent_mem_domain hw_res (rhsCLM w))
    have hre₁ : (R_E w).ofLp.re.ofLp.1 = (uCLM w).ofLp.re := by
      simpa only [energyFstC_re] using
        congrArg (fun z : TricrystalH1C ↦ z.ofLp.re) (hR_E_p₁ w)
    have him₁ : (R_E w).ofLp.im.ofLp.1 = (uCLM w).ofLp.im := by
      simpa only [energyFstC_im] using
        congrArg (fun z : TricrystalH1C ↦ z.ofLp.im) (hR_E_p₁ w)
    have hre₂ : (R_E w).ofLp.re.ofLp.2 = tricrystalH1ToL2CLM (v₁CLM w).ofLp.re := by
      simpa only [energySndC_re, ιC, ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re] using
        congrArg (fun z : TricrystalL2C ↦ z.ofLp.re) (hR_E_p₂ w)
    have him₂ : (R_E w).ofLp.im.ofLp.2 = tricrystalH1ToL2CLM (v₁CLM w).ofLp.im := by
      simpa only [energySndC_im, ιC, ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_im] using
        congrArg (fun z : TricrystalL2C ↦ z.ofLp.im) (hR_E_p₂ w)
    have hι_re : tricrystalH1ToL2CLM (uCLM w).ofLp.re = (R₀ (rhsCLM w)).ofLp.re := by
      simpa only [uCLM, comp_apply, ιC, ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_re] using
        congrArg (fun z : TricrystalL2C ↦ z.ofLp.re) (hR_H1 (rhsCLM w))
    have hι_im : tricrystalH1ToL2CLM (uCLM w).ofLp.im = (R₀ (rhsCLM w)).ofLp.im := by
      simpa only [uCLM, comp_apply, ιC, ofLp_complexifyL2_apply,
        ContinuousLinearMap.complexify_apply_im] using
        congrArg (fun z : TricrystalL2C ↦ z.ofLp.im) (hR_H1 (rhsCLM w))
    refine ⟨⟨?_, ⟨(v₁CLM w).ofLp.re, hre₂.symm⟩⟩, ⟨?_, ⟨(v₁CLM w).ofLp.im, him₂.symm⟩⟩⟩
    · rw [hre₁, hι_re]; exact hu_mem.1
    · rw [him₁, hι_im]; exact hu_mem.2
  have h_inv_left : ∀ x : (hamiltonianGenerator L).complexifyL2.domain,
      uCLM (z • (x : TricrystalEnergySpaceC) - (hamiltonianGenerator L).complexifyL2 x) =
        energyFstC (x : TricrystalEnergySpaceC) := fun x ↦ by
    set y := z • (x : TricrystalEnergySpaceC) - (hamiltonianGenerator L).complexifyL2 x
    have h1 : energyFstC y = z • energyFstC (x : TricrystalEnergySpaceC) -
        energyFstC ((hamiltonianGenerator L).complexifyL2 x) := by
      simp only [y, map_sub, map_smul]
    have h2 : energySndC y = z • energySndC (x : TricrystalEnergySpaceC) -
        energySndC ((hamiltonianGenerator L).complexifyL2 x) := by
      simp only [y, map_sub, map_smul]
    have hι1 : ιC (energyFstC y) =
        z • ιC (energyFstC (x : TricrystalEnergySpaceC)) -
          energySndC (x : TricrystalEnergySpaceC) := by
      rw [h1, map_sub, map_smul]
      dsimp only [ιC]
      rw [hamiltonianGenerator_complexifyL2_fst x]
    have hrhs_val : rhsCLM y =
        -(z ^ 2) • ιC (energyFstC (x : TricrystalEnergySpaceC)) -
          L.complexifyL2 ⟨ιC (energyFstC (x : TricrystalEnergySpaceC)),
            hamiltonianGenerator_complexifyL2_mem_L x⟩ := by
      rw [hrhs_apply, hι1, h2, hamiltonianGenerator_complexifyL2_snd x, smul_sub, smul_smul,
        ← sq, neg_smul]
      abel
    apply hι_inj
    change ιC (R_H1 (rhsCLM y)) = _
    rw [hR_H1, hrhs_val]
    exact LinearPMap.resolvent_smul_sub_apply hw_res
      ⟨ιC (energyFstC (x : TricrystalEnergySpaceC)), hamiltonianGenerator_complexifyL2_mem_L x⟩
  rw [LinearPMap.mem_resolventSet_iff]
  refine ⟨R_E, ⟨hR_E_mem, fun w ↦ energySpaceC_ext ?_ ?_, fun x ↦ energySpaceC_ext ?_ ?_⟩⟩
  · apply hι_inj
    rw [map_sub, map_smul, map_sub, map_smul, hR_E_p₁ w]
    dsimp only [ιC]
    rw [hamiltonianGenerator_complexifyL2_fst ⟨R_E w, hR_E_mem w⟩]
    change z • ιC (uCLM w) - energySndC (R_E w) = ιC (energyFstC w)
    rw [hR_E_p₂ w]
    have hv₁ : v₁CLM w = z • uCLM w - energyFstC w := by
      simp only [v₁CLM, sub_apply, smul_apply]
    rw [hv₁, map_sub, map_smul]
    abel
  · rw [map_sub, map_smul, hR_E_p₂ w, hamiltonianGenerator_complexifyL2_snd ⟨R_E w, hR_E_mem w⟩]
    have hι_u : ιC (uCLM w) = R₀ (rhsCLM w) := hR_H1 (rhsCLM w)
    have hsub_u :
        (⟨ιC (energyFstC (R_E w)),
            hamiltonianGenerator_complexifyL2_mem_L ⟨R_E w, hR_E_mem w⟩⟩ :
            L.complexifyL2.domain) =
          ⟨R₀ (rhsCLM w), LinearPMap.resolvent_mem_domain hw_res (rhsCLM w)⟩ := by
      apply Subtype.ext; dsimp only; rw [hR_E_p₁ w, hι_u]
    rw [hsub_u]
    have hres_eq := LinearPMap.apply_resolvent hw_res (rhsCLM w)
    dsimp only [R₀] at hres_eq ⊢
    rw [hres_eq]
    have hv₁ : v₁CLM w = z • uCLM w - energyFstC w := by
      simp only [v₁CLM, sub_apply, smul_apply]
    rw [hv₁, map_sub, map_smul, hι_u, hrhs_apply, smul_sub, smul_smul, ← sq, neg_smul]
    abel
  · rw [hR_E_p₁, h_inv_left x]
  · rw [hR_E_p₂]
    have hv₁ :
        v₁CLM (z • (x : TricrystalEnergySpaceC) - (hamiltonianGenerator L).complexifyL2 x) =
          z • uCLM (z • (x : TricrystalEnergySpaceC) - (hamiltonianGenerator L).complexifyL2 x) -
            energyFstC (z • (x : TricrystalEnergySpaceC) -
              (hamiltonianGenerator L).complexifyL2 x) := by
      simp only [v₁CLM, sub_apply, smul_apply]
    rw [hv₁, h_inv_left x]
    simp only [map_sub, map_smul, ιC, hamiltonianGenerator_complexifyL2_fst x]
    abel

/-- **Erratum #4 (`Theorem \ref{0antimain}` fails for `λ ≥ 0`)**: for `c₀ = c₁ = c₂ > 0` and
all `λ ≥ 0`, `σ((J E)_ℂ) ⊆ iℝ`, so `Φ_{λ,δ'}` is spectrally stable (`IsSpectrallyStable`) and not
spectrally unstable (`¬ IsSpectrallyUnstable`), contrary to the unrestricted `λ ∈ (-∞, ∞)` claim
in `Theorem \ref{0antimain}`. -/
theorem tricrystalAntiKink_spectrallyStable_of_nonneg (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsSpectrallyStable (hamiltonianGenerator (antiKinkSchrodingerOp c hc lam)) ∧
      ¬ IsSpectrallyUnstable (hamiltonianGenerator (antiKinkSchrodingerOp c hc lam)) := by
  have hstab : IsSpectrallyStable (hamiltonianGenerator (antiKinkSchrodingerOp c hc lam)) := by
    intro z hz
    by_contra hzr
    rw [LinearPMap.mem_spectrum_iff, ← mem_resolventSet_complexifyL2_iff_complexify] at hz
    obtain ⟨hw_res, R_H1, hR_H1⟩ := exists_h1Resolvent_of_nonneg hc hc₀₁ hc₁₂ hlam z hzr
    exact hz (hamiltonianGenerator_mem_resolventSet_of_h1Resolvent
      (antiKinkSchrodingerOp c hc lam) z hw_res R_H1 hR_H1)
  exact ⟨hstab, fun hu ↦ hu hstab⟩

/-- **Erratum #4 Counterexample at `λ = 0`**: for `c₀ = c₁ = c₂ = 1` and `λ = 0`, `L₀` is
nonnegative of Morse index `0`, and `(hamiltonianGenerator L₀)` is spectrally stable (`σ ⊆ iℝ`). -/
theorem antiKink_erratum_counterexample_zero :
    let c : Fin 3 → ℝ := fun _ ↦ 1
    let hc : ∀ j, 0 < c j := fun _ ↦ one_pos
    IsSpectrallyStable (hamiltonianGenerator (antiKinkSchrodingerOp c hc 0)) ∧
      ¬ IsSpectrallyUnstable (hamiltonianGenerator (antiKinkSchrodingerOp c hc 0)) ∧
      (antiKinkSchrodingerOp c hc 0).IsNonnegative ∧
      HasMorseIndex (antiKinkSchrodingerOp c hc 0).complexifyL2
        (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc 0) 0 ∧
      ¬ HasMorseIndex (antiKinkSchrodingerOp c hc 0).complexifyL2
        (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc 0) 1 := by
  have h1 := tricrystalAntiKink_spectrallyStable_of_nonneg (fun _ ↦ 1) (fun _ ↦ one_pos) rfl rfl
    (le_refl (0 : ℝ))
  have h2 := antiKinkSchrodinger_erratum_nonneg_of_nonneg (fun _ ↦ 1) (fun _ ↦ one_pos) rfl rfl
    (le_refl (0 : ℝ))
  exact ⟨h1.1, h1.2, h2.1, h2.2.2.2.1, h2.2.2.2.2⟩

/-- **Erratum #4 Counterexample at `λ = 1`**: for `c₀ = c₁ = c₂ = 1` and `λ = 1`, `L₁` is
nonnegative of Morse index `0`, and `(hamiltonianGenerator L₁)` is spectrally stable (`σ ⊆ iℝ`). -/
theorem antiKink_erratum_counterexample_one :
    let c : Fin 3 → ℝ := fun _ ↦ 1
    let hc : ∀ j, 0 < c j := fun _ ↦ one_pos
    IsSpectrallyStable (hamiltonianGenerator (antiKinkSchrodingerOp c hc 1)) ∧
      ¬ IsSpectrallyUnstable (hamiltonianGenerator (antiKinkSchrodingerOp c hc 1)) ∧
      (antiKinkSchrodingerOp c hc 1).IsNonnegative ∧
      HasMorseIndex (antiKinkSchrodingerOp c hc 1).complexifyL2
        (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc 1) 0 ∧
      ¬ HasMorseIndex (antiKinkSchrodingerOp c hc 1).complexifyL2
        (isSelfAdjoint_antiKinkSchrodingerOp_complexifyL2 c hc 1) 1 := by
  have h1 := tricrystalAntiKink_spectrallyStable_of_nonneg (fun _ ↦ 1) (fun _ ↦ one_pos) rfl rfl
    zero_le_one
  have h2 := antiKinkSchrodinger_erratum_nonneg_of_nonneg (fun _ ↦ 1) (fun _ ↦ one_pos) rfl rfl
    zero_le_one
  exact ⟨h1.1, h1.2, h2.1, h2.2.2.2.1, h2.2.2.2.2⟩

/-- **Quantified disproof of the unrestricted `λ ∈ (-∞, +∞)` spectral instability claim in
`Theorem \ref{0antimain}`**: under all standing and local equal-velocity hypotheses
(`c₀ = c₁ = c₂ > 0`), it is false that `J E` is spectrally unstable for every `λ ∈ ℝ`, witnessed
explicitly at `c = (1, 1, 1)` and `λ = 0`. -/
theorem theorem_0antimain_disproof :
    ¬ (∀ (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j), c 0 = c 1 → c 1 = c 2 →
      ∀ lam : ℝ,
        IsSpectrallyUnstable (hamiltonianGenerator (antiKinkSchrodingerOp c hc lam))) := by
  intro hfalse
  exact antiKink_erratum_counterexample_zero.2.1
    (hfalse (fun _ ↦ 1) (fun _ ↦ one_pos) rfl rfl 0)

/-- **Standing-hypothesis non-vacuity witness for `Theorem \ref{0antimain}`**: on
`c = (1, 1, 1)`, the standing equal-velocity hypotheses (`c₀ = c₁ = c₂ > 0`) hold, the `λ = -1 < 0`
regime satisfies global well-posedness and `C²` data-to-solution regularity in `H¹(Y) × L²(Y)`,
nonzero real eigenvalues `±μ`, spectral instability, and perturbed nonlinear orbital instability,
and every `λ ≥ 0` is spectrally stable (`¬ IsSpectrallyUnstable`). -/
theorem theorem_0antimain_nonempty_witness :
    let c : Fin 3 → ℝ := fun _ ↦ 1
    let hc : ∀ j, 0 < c j := fun _ ↦ one_pos
    let φ := tricrystalAntiKinkProfile c hc (-1)
    let hφ : ∀ j : Fin 3, AEStronglyMeasurable (φ j) (volume.restrict (Ioi 0)) :=
      fun j ↦ (continuous_tricrystalAntiKinkProfile c hc (-1) j).aestronglyMeasurable
    (∀ j, 0 < c j ∧ c 0 = c 1 ∧ c 1 = c 2) ∧
      ((∃ S_free : StronglyContinuousSemigroup TricrystalEnergySpace,
        S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c (-1)) ∧
        (∀ (Ψ : TricrystalEnergySpace) {T : ℝ}, 0 ≤ T →
          ∃ w : ℝ → TricrystalEnergySpace,
            FractionalEvolution.IsSemilinearMildSolutionOn S_free
              (perturbedSineGordonNonlinearity φ hφ) Ψ T w ∧
            ∀ w' : ℝ → TricrystalEnergySpace,
              FractionalEvolution.IsSemilinearMildSolutionOn S_free
                (perturbedSineGordonNonlinearity φ hφ) Ψ T w' → EqOn w' w (Icc 0 T)) ∧
        (∀ {T₀ : ℝ} (hT₀ : 0 ≤ T₀),
          ContDiff ℝ 2 (semilinearMildSolutionMap S_free zero_le_one
            (perturbedSineGordonNonlinearity_lipschitz φ hφ) hT₀))) ∧
        (∃ μ : ℝ, 0 < μ ∧
          ∃ (Ψpos Ψneg : TricrystalEnergySpace)
            (hPos : Ψpos ∈ (hamiltonianGenerator (antiKinkSchrodingerOp c hc (-1))).domain)
            (hNeg : Ψneg ∈ (hamiltonianGenerator (antiKinkSchrodingerOp c hc (-1))).domain),
            Ψpos ≠ 0 ∧ Ψneg ≠ 0 ∧
            hamiltonianGenerator (antiKinkSchrodingerOp c hc (-1)) ⟨Ψpos, hPos⟩ = μ • Ψpos ∧
            hamiltonianGenerator (antiKinkSchrodingerOp c hc (-1)) ⟨Ψneg, hNeg⟩ = (-μ) • Ψneg) ∧
        IsSpectrallyUnstable (hamiltonianGenerator (antiKinkSchrodingerOp c hc (-1))) ∧
        ∀ (S_free : StronglyContinuousSemigroup TricrystalEnergySpace),
          S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c (-1)) →
            IsPerturbedNonlinearlyUnstable S_free φ hφ) ∧
      (∀ lam : ℝ, 0 ≤ lam →
        IsSpectrallyStable (hamiltonianGenerator (antiKinkSchrodingerOp c hc lam)) ∧
          ¬ IsSpectrallyUnstable (hamiltonianGenerator (antiKinkSchrodingerOp c hc lam))) := by
  exact ⟨fun _ ↦ ⟨(one_pos : (0 : ℝ) < 1), rfl, rfl⟩,
    tricrystalAntiKink_unstable_of_neg (fun _ ↦ 1) (fun _ ↦ one_pos) rfl rfl
      (by linarith : (-1 : ℝ) < 0),
    fun _ hlam ↦ tricrystalAntiKink_spectrallyStable_of_nonneg (fun _ ↦ 1) (fun _ ↦ one_pos)
      rfl rfl hlam⟩

end Papers.arxiv_2104_09911

end
