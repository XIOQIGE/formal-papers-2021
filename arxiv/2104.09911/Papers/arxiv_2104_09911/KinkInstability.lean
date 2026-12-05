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

public import Papers.arxiv_2104_09911.KinkSymSpectral
public import Papers.arxiv_2104_09911.NonlinearInstability

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation

/-!
# Linear and Nonlinear Instability of Tricrystal Kink Profiles (`Theorem \ref{trimain}`)

Formalization of `Theorem \ref{trimain}` from Angulo Pava & Plaza (`arXiv:2104.09911`): for the
stationary kink family `Π_{λ,δ'} = (tricrystalKinkH2 hc lam, 0)` with `λ < -∑ c_j`:

1. `tricrystalKink_unstable_part1`: for `λ ∈ (-(π/2) ∑ c_j, -∑ c_j)` and arbitrary `c_j > 0`,
   `Π_{λ,δ'}` is linearly (spectrally) and nonlinearly orbitally unstable in `H¹(Y) × L²(Y)`.
2. `tricrystalKink_unstable_part2`: for `λ ∈ (-∞, -(π/2) ∑ c_j]` and `c₀ = c₁ = c₂ > 0`,
   `Π_{λ,δ'}` is linearly (spectrally) and nonlinearly orbitally unstable in `H¹(Y) × L²(Y)`
   (via the `C₁`-symmetric reduction `kinkSchrodingerC1Op`).
3. `tricrystalKink_trimain`: unified packaging of `Theorem \ref{trimain}` together with
   `sineGordon_wellPosed_and_contDiff`.
-/

public section

noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Set TauCeti.Semigroups
open scoped ComplexConjugate ENNReal InnerProductSpace Interval LinearPMap NNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (W1p Wkp)
open TauCeti.Wkp (halfLineH2SecondDeriv halfLineH2SecondDerivL halfLineH2Val)

/-! ### 1. Stationary Equation and Proof-Irrelevance Helper -/

private lemma hasMorseIndex_congr_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B : H →ₗ.[ℂ] H} (hAB : A = B) {hA : IsSelfAdjoint A}
    {hB : IsSelfAdjoint B} {k : ℕ} (hk : HasMorseIndex A hA k) : HasMorseIndex B hB k := by
  subst hAB; exact hk

private lemma tricrystalSchrodingerOp_congr_proofs (c : Fin 3 → ℝ) (lam : ℝ) (V : Fin 3 → ℝ → ℝ)
    (hVm₁ hVm₂ : ∀ j : Fin 3, AEStronglyMeasurable (V j) (volume.restrict (Ioi 0)))
    (hVb₁ hVb₂ : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V j x| ≤ C) :
    tricrystalSchrodingerOp c lam V hVm₁ hVb₁ = tricrystalSchrodingerOp c lam V hVm₂ hVb₂ := rfl

private lemma tricrystalKinkH2_stat_ae {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ)
    (j : Fin 3) :
    (tricrystalSecondDerivCLM c (tricrystalKinkH2 hc lam) j : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ -Real.sin (halfLineH2Val (tricrystalKinkH2 hc lam j) x) := by
  rw [tricrystalSecondDerivCLM_apply, tricrystalKinkH2_apply]
  filter_upwards [ae_hl.mp (Lp.coeFn_smul (-(c j ^ 2))
      (halfLineH2SecondDerivL (kinkComponentH2 (hc j) (kinkShiftB c lam j)))),
    halfLineH2SecondDeriv_kinkComponentH2_ae (hc j) (kinkShiftB c lam j),
    ae_restrict_mem measurableSet_Ioi] with x hsm h2 hx
  rw [hsm, Pi.smul_apply, smul_eq_mul]
  change -(c j ^ 2) * halfLineH2SecondDeriv (kinkComponentH2 (hc j) (kinkShiftB c lam j)) x = _
  rw [h2, halfLineH2Val_kinkComponentH2 (hc j) _ (mem_Ioi.mp hx).le]
  linarith [kinkComponent_ode (hc j).ne' (kinkShiftB c lam j) x]

private lemma tricrystalKinkH2_ae_eq {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ)
    {i j : Fin 3} (hij : c i = c j) :
    (fun x ↦ halfLineH2Val (tricrystalKinkH2 hc lam i) x) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ halfLineH2Val (tricrystalKinkH2 hc lam j) x := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [tricrystalKinkH2_apply, tricrystalKinkH2_apply,
    halfLineH2Val_kinkComponentH2 (hc i) _ (mem_Ioi.mp hx).le,
    halfLineH2Val_kinkComponentH2 (hc j) _ (mem_Ioi.mp hx).le,
    kinkShiftB_def, kinkShiftB_def, hij]

/-! ### 2. `Theorem \ref{trimain}` Parts 1 & 2 -/

/-- **Theorem `\ref{trimain}` Part 1**: for `λ ∈ (-(π/2) ∑ c_j, -∑ c_j)` and `c_j > 0`, the
stationary kink profile `Π_{λ,δ'} = (tricrystalKinkH2 hc lam, 0)` is linearly (spectrally)
unstable with explicit Hamiltonian eigenvalues `±μ = ±√(-λ₀)` and nonlinearly orbitally unstable
in `H¹(Y) × L²(Y)`. -/
theorem tricrystalKink_unstable_part1 (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hgt : -(Real.pi / 2) * ∑ j : Fin 3, c j < lam) (hlt : lam < -(∑ j : Fin 3, c j)) :
    let Υ : TricrystalEnergySpace :=
      WithLp.toLp 2 (tricrystalH2ToH1CLM (tricrystalKinkH2 hc lam), 0)
    (∃ μ : ℝ, 0 < μ ∧
      ∃ (Ψpos Ψneg : TricrystalEnergySpace)
        (hPos : Ψpos ∈ (hamiltonianGenerator (kinkSchrodingerOp c hc lam)).domain)
        (hNeg : Ψneg ∈ (hamiltonianGenerator (kinkSchrodingerOp c hc lam)).domain),
        Ψpos ≠ 0 ∧ Ψneg ≠ 0 ∧
        hamiltonianGenerator (kinkSchrodingerOp c hc lam) ⟨Ψpos, hPos⟩ = μ • Ψpos ∧
        hamiltonianGenerator (kinkSchrodingerOp c hc lam) ⟨Ψneg, hNeg⟩ = (-μ) • Ψneg) ∧
      IsSpectrallyUnstable (hamiltonianGenerator (kinkSchrodingerOp c hc lam)) ∧
      ∀ (S_free : StronglyContinuousSemigroup TricrystalEnergySpace),
        S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) →
          IsNonlinearlyUnstable S_free Υ := by
  have hc_ne : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ (hc j).ne'
  have hsum : 0 < ∑ j : Fin 3, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  have hlam_ne : lam ≠ 0 := by linarith
  obtain ⟨S_free₀, hS_free₀, _, _⟩ := sineGordon_wellPosed_and_contDiff c hc_ne lam hlam_ne
  obtain ⟨hmorse, lam₀, r₀, hlam₀, hr₀, hmem, hsub⟩ :=
    kinkSchrodinger_morseIndex_one_and_gap_of_mem_Ioo c hc hgt hlt
  obtain ⟨om, M, hb⟩ := S_free₀.existsGrowthBound
  let V : Fin 3 → ℝ → ℝ := kinkPotential c hc lam
  let hVm := aestronglyMeasurable_kinkPotential c hc lam
  let hVb := kinkPotential_bound c hc lam
  obtain ⟨S_lin, hS_lin, _⟩ :=
    S_free₀.exists_generator_eq_vadd hb (hamiltonianPotentialCLM V hVm hVb)
  have hS_lin' : S_lin.generator = hamiltonianGenerator (kinkSchrodingerOp c hc lam) := by
    rw [hS_lin, hS_free₀, ← hamiltonianGenerator_schrodinger_eq_vadd, ← kinkSchrodingerOp_def]
  let μ : ℝ := Real.sqrt (-lam₀)
  obtain ⟨hμ, Ψpos, Ψneg, hPos, hNeg, hΨpos_ne, hΨneg_ne, heigPos, heigNeg, _, _, hspec⟩ :=
    linear_instability_criterion (kinkSchrodingerOp c hc lam)
      (kinkSchrodingerOp_domain_le_range_H1 c hc lam) S_lin hS_lin'
      (isSelfAdjoint_kinkSchrodingerOp_complexifyL2 c hc lam) hmorse hlam₀ hr₀ hmem hsub
  refine ⟨⟨μ, hμ, Ψpos, Ψneg, hPos, hNeg, hΨpos_ne, hΨneg_ne, heigPos, heigNeg⟩, hspec, ?_⟩
  intro S_free hS_free
  let ΥH2 := tricrystalKinkH2 hc lam
  have hΥ_dom : tricrystalH2ToL2CLM ΥH2 ∈ (tricrystalLaplacianExt c lam).domain := by
    rw [tricrystalLaplacianExt_domain]; exact tricrystalKinkH2_mem_deltaPrimeDom hc hlt
  let V_nl : Fin 3 → ℝ → ℝ := fun j x ↦ Real.cos (halfLineH2Val (ΥH2 j) x)
  let hVm_nl := aestronglyMeasurable_cos_halfLineH2Val ΥH2
  let hVb_nl : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V_nl j x| ≤ C :=
    fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩
  have hop_eq : tricrystalSchrodingerOp c lam V_nl hVm_nl hVb_nl =
      kinkSchrodingerOp c hc lam := by
    rw [kinkSchrodingerOp_def]
    exact tricrystalSchrodingerOp_congr_proofs c lam V_nl hVm_nl
      (aestronglyMeasurable_kinkPotential c hc lam) hVb_nl (kinkPotential_bound c hc lam)
  have hSA_nl : IsSelfAdjoint (tricrystalSchrodingerOp c lam V_nl hVm_nl hVb_nl).complexifyL2 := by
    rw [hop_eq]; exact isSelfAdjoint_kinkSchrodingerOp_complexifyL2 c hc lam
  have hmorse_nl :
      HasMorseIndex (tricrystalSchrodingerOp c lam V_nl hVm_nl hVb_nl).complexifyL2 hSA_nl 1 :=
    hasMorseIndex_congr_op (congrArg LinearPMap.complexifyL2 hop_eq.symm) hmorse
  have hmem_nl : (lam₀ : ℂ) ∈
      (tricrystalSchrodingerOp c lam V_nl hVm_nl hVb_nl).complexifyL2.spectrum := by
    rwa [hop_eq]
  have hsub_nl : (tricrystalSchrodingerOp c lam V_nl hVm_nl hVb_nl).complexifyL2.spectrum ⊆
      {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀ := by
    rwa [hop_eq]
  exact nonlinear_instability_of_morseIndex_one c hc_ne hlam_ne ΥH2 hΥ_dom
    (tricrystalKinkH2_stat_ae hc lam) hSA_nl hmorse_nl hlam₀ hr₀ hmem_nl hsub_nl S_free hS_free

/-- **Theorem `\ref{trimain}` Part 2**: for `λ ∈ (-∞, -(π/2) ∑ c_j]` and `c₀ = c₁ = c₂ > 0`,
the stationary kink profile `Π_{λ,δ'} = (tricrystalKinkH2 hc lam, 0)` is linearly (spectrally)
unstable with explicit Hamiltonian eigenvalues `±μ = ±√(-λ₀)` and nonlinearly orbitally unstable
in `H¹(Y) × L²(Y)` along symmetric orbits in `R = (C₁ ∩ H¹(Y)) × C₁`. -/
theorem tricrystalKink_unstable_part2 (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j)
    (hc₀₁ : c 0 = c 1) (hc₁₂ : c 1 = c 2) {lam : ℝ}
    (hle : lam ≤ -(Real.pi / 2) * ∑ j : Fin 3, c j) :
    let Υ : TricrystalEnergySpace :=
      WithLp.toLp 2 (tricrystalH2ToH1CLM (tricrystalKinkH2 hc lam), 0)
    (∃ μ : ℝ, 0 < μ ∧
      ∃ (Ψpos Ψneg : TricrystalEnergySpace)
        (hPos : Ψpos ∈ (hamiltonianGenerator (kinkSchrodingerOp c hc lam)).domain)
        (hNeg : Ψneg ∈ (hamiltonianGenerator (kinkSchrodingerOp c hc lam)).domain),
        Ψpos ≠ 0 ∧ Ψneg ≠ 0 ∧
        hamiltonianGenerator (kinkSchrodingerOp c hc lam) ⟨Ψpos, hPos⟩ = μ • Ψpos ∧
        hamiltonianGenerator (kinkSchrodingerOp c hc lam) ⟨Ψneg, hNeg⟩ = (-μ) • Ψneg) ∧
      IsSpectrallyUnstable (hamiltonianGenerator (kinkSchrodingerOp c hc lam)) ∧
      ∀ (S_free : StronglyContinuousSemigroup TricrystalEnergySpace),
        S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) →
          IsNonlinearlyUnstable S_free Υ := by
  have _ : CompleteSpace symmetricL2Subspace := isClosed_symmetricL2Subspace.completeSpace_coe
  have hc_ne : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ (hc j).ne'
  have hsum : 0 < ∑ j : Fin 3, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  have hlt_neg_sum : lam < -(∑ j : Fin 3, c j) := by
    have h1 : -(Real.pi / 2) * ∑ j : Fin 3, c j < -(∑ j : Fin 3, c j) := by
      nlinarith [Real.pi_gt_three]
    exact hle.trans_lt h1
  have hlam_ne : lam ≠ 0 := by linarith
  obtain ⟨hmorse, lam₀, r₀, hlam₀, hr₀, hmem, hsub⟩ :=
    kinkSchrodingerC1_morseIndex_one_and_gap hc hc₀₁ hc₁₂ hle
  obtain ⟨hdom_sub, hres, hdom_to_sub⟩ := kinkSchrodingerC1Op_bridges hc hc₀₁ hc₁₂ lam
  let μ : ℝ := Real.sqrt (-lam₀)
  obtain ⟨hμ, u₀, hPos, hNeg, hu₀_ne, heigPos, heigNeg⟩ :=
    exists_hamiltonianEigenpair_of_embedding symmetricH1Subspace (kinkSchrodingerOp c hc lam)
      (kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam) hdom_sub hres
      (isSelfAdjoint_kinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ lam)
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
  have hspec : IsSpectrallyUnstable (hamiltonianGenerator (kinkSchrodingerOp c hc lam)) := by
    intro hstab
    have hmem_spec : (μ : ℂ) ∈
        (hamiltonianGenerator (kinkSchrodingerOp c hc lam)).complexify.spectrum :=
      complex_mem_spectrum_of_eigenvector hΨpos_ne heigPos
    have hre0 := hstab (μ : ℂ) hmem_spec
    rw [Complex.ofReal_re] at hre0
    linarith
  refine ⟨⟨μ, hμ, Ψpos, Ψneg, hPos, hNeg, hΨpos_ne, hΨneg_ne, heigPos, heigNeg⟩, hspec, ?_⟩
  intro S_free hS_free
  let ΥH2 := tricrystalKinkH2 hc lam
  have hΥ_dom : tricrystalH2ToL2CLM ΥH2 ∈ (tricrystalLaplacianExt c lam).domain := by
    rw [tricrystalLaplacianExt_domain]; exact tricrystalKinkH2_mem_deltaPrimeDom hc hlt_neg_sum
  let V_nl : Fin 3 → ℝ → ℝ := fun j x ↦ Real.cos (halfLineH2Val (ΥH2 j) x)
  let hVm_nl := aestronglyMeasurable_cos_halfLineH2Val ΥH2
  let hVb_nl : ∀ j : Fin 3, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Ioi 0), |V_nl j x| ≤ C :=
    fun _ ↦ ⟨1, Eventually.of_forall fun _ ↦ Real.abs_cos_le_one _⟩
  have hop_eq : tricrystalSchrodingerOp c lam V_nl hVm_nl hVb_nl =
      kinkSchrodingerOp c hc lam := by
    rw [kinkSchrodingerOp_def]
    exact tricrystalSchrodingerOp_congr_proofs c lam V_nl hVm_nl
      (aestronglyMeasurable_kinkPotential c hc lam) hVb_nl (kinkPotential_bound c hc lam)
  let ι : symmetricL2Subspace →ₗᵢ[ℝ] TricrystalL2 := symmetricL2Subspace.subtypeₗᵢ
  have hι_rng : LinearMap.range ι.toLinearMap = symmetricL2Subspace :=
    Submodule.range_subtype symmetricL2Subspace
  have hres_nl : ∀ ψ : (kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).domain,
      ∃ hL : ι (ψ : symmetricL2Subspace) ∈
          (tricrystalSchrodingerOp c lam V_nl hVm_nl hVb_nl).domain,
        tricrystalSchrodingerOp c lam V_nl hVm_nl hVb_nl ⟨ι (ψ : symmetricL2Subspace), hL⟩ =
          ι (kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam ψ) := fun ψ ↦ by
    obtain ⟨hL, hEq⟩ := hres ψ
    have hL' : ι (ψ : symmetricL2Subspace) ∈
        (tricrystalSchrodingerOp c lam V_nl hVm_nl hVb_nl).domain := by
      rw [hop_eq]; exact hL
    exact ⟨hL', (pmap_apply_eq_of_eq hop_eq hL' hL).trans hEq⟩
  have hdom_to_sub_nl : ∀ u : symmetricH1Subspace,
      ∀ hu : tricrystalH1ToL2CLM (u : TricrystalH1) ∈
          (tricrystalSchrodingerOp c lam V_nl hVm_nl hVb_nl).domain,
        ∃ x : (kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam).domain,
          ι (x : symmetricL2Subspace) = tricrystalH1ToL2CLM (u : TricrystalH1) ∧
          ι (kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam x) =
            tricrystalSchrodingerOp c lam V_nl hVm_nl hVb_nl
              ⟨tricrystalH1ToL2CLM (u : TricrystalH1), hu⟩ := fun u hu ↦ by
    have hu' : tricrystalH1ToL2CLM (u : TricrystalH1) ∈ (kinkSchrodingerOp c hc lam).domain := by
      rw [← hop_eq]; exact hu
    obtain ⟨x, hx1, hx2⟩ := hdom_to_sub u hu'
    refine ⟨x, hx1, hx2.trans (pmap_apply_eq_of_eq hop_eq.symm hu' hu)⟩
  exact nonlinear_instability_of_symmetric ι hι_rng hc_ne hc₀₁ hc₁₂ hlam_ne ΥH2 hΥ_dom
    (tricrystalKinkH2_ae_eq hc lam hc₀₁) (tricrystalKinkH2_ae_eq hc lam hc₁₂)
    (tricrystalKinkH2_stat_ae hc lam) (kinkSchrodingerC1Op hc hc₀₁ hc₁₂ lam)
    hdom_sub hres_nl hdom_to_sub_nl
    (isSelfAdjoint_kinkSchrodingerC1Op_complexifyL2 hc hc₀₁ hc₁₂ lam)
    hmorse hlam₀ hr₀ hmem hsub S_free hS_free

/-- **Theorem `\ref{trimain}`**: full statement combining the `H¹(Y) × L²(Y)` global
well-posedness and `C²` data-to-solution regularity (`sineGordon_wellPosed_and_contDiff`) with both
linear and nonlinear instability branches (Parts 1 & 2) of `Π_{λ,δ'}`. -/
theorem tricrystalKink_trimain (c : Fin 3 → ℝ) (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlt : lam < -(∑ j : Fin 3, c j)) :
    let Υ : TricrystalEnergySpace :=
      WithLp.toLp 2 (tricrystalH2ToH1CLM (tricrystalKinkH2 hc lam), 0)
    (∃ S_free : StronglyContinuousSemigroup TricrystalEnergySpace,
      S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) ∧
      (∀ (Ψ : TricrystalEnergySpace) {T : ℝ}, 0 ≤ T →
        ∃ w : ℝ → TricrystalEnergySpace,
          FractionalEvolution.IsSemilinearMildSolutionOn S_free sineGordonNonlinearity Ψ T w ∧
          ∀ w' : ℝ → TricrystalEnergySpace,
            FractionalEvolution.IsSemilinearMildSolutionOn S_free sineGordonNonlinearity Ψ T w' →
            EqOn w' w (Icc 0 T)) ∧
      (∀ {T₀ : ℝ} (hT₀ : 0 ≤ T₀),
        ContDiff ℝ 2 (semilinearMildSolutionMap S_free zero_le_one
          sineGordonNonlinearity_lipschitz hT₀))) ∧
    (-(Real.pi / 2) * ∑ j : Fin 3, c j < lam →
      IsSpectrallyUnstable (hamiltonianGenerator (kinkSchrodingerOp c hc lam)) ∧
      ∀ S_free : StronglyContinuousSemigroup TricrystalEnergySpace,
        S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) →
          IsNonlinearlyUnstable S_free Υ) ∧
    (c 0 = c 1 → c 1 = c 2 → lam ≤ -(Real.pi / 2) * ∑ j : Fin 3, c j →
      IsSpectrallyUnstable (hamiltonianGenerator (kinkSchrodingerOp c hc lam)) ∧
      ∀ S_free : StronglyContinuousSemigroup TricrystalEnergySpace,
        S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c lam) →
          IsNonlinearlyUnstable S_free Υ) := by
  have hc_ne : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ (hc j).ne'
  have hsum : 0 < ∑ j : Fin 3, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  have hlam_ne : lam ≠ 0 := by linarith
  refine ⟨sineGordon_wellPosed_and_contDiff c hc_ne lam hlam_ne,
    fun hgt ↦ (tricrystalKink_unstable_part1 c hc hgt hlt).2,
    fun hc₀₁ hc₁₂ hle ↦ (tricrystalKink_unstable_part2 c hc hc₀₁ hc₁₂ hle).2⟩

/-! ### 3. Non-Vacuity Witnesses -/

private lemma tricrystalKinkH2_ne_zero {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) :
    tricrystalKinkH2 hc lam ≠ 0 := by
  intro h0
  have hval0 : halfLineH2Val (tricrystalKinkH2 hc lam 0) 0 = 0 := by
    rw [h0, PiLp.zero_apply, TauCeti.Wkp.halfLineH2Val_zero]
  have hpos : 0 < halfLineH2Val (tricrystalKinkH2 hc lam 0) 0 := by
    rw [tricrystalKinkH2_apply, halfLineH2Val_kinkComponentH2 (hc 0) _ le_rfl]
    exact kinkComponent_pos _ _ _
  linarith

/-- Unconditional non-degenerate witness for `linear_instability_criterion` at `c = (1, 2, 3)`
and `λ = -7 ∈ (-(π/2) ∑ c_j, -∑ c_j)`, exhibiting `L := kinkSchrodingerOp c hc (-7)`, a generated
semigroup `S_lin`, Morse index `1`, isolated negative eigenvalue `λ₀ < 0`, explicit Hamiltonian
eigenpairs `±μ`, exponential orbits, and spectral instability. -/
theorem linear_instability_criterion_nonempty_witness :
    let c : Fin 3 → ℝ := ![1, 2, 3]
    let lam : ℝ := -7
    ∃ hc : ∀ j, 0 < c j,
      -(Real.pi / 2) * ∑ j : Fin 3, c j < lam ∧
      lam < -(∑ j : Fin 3, c j) ∧
      let L := kinkSchrodingerOp c hc lam
      ∃ (S_lin : StronglyContinuousSemigroup TricrystalEnergySpace)
        (hSA : IsSelfAdjoint L.complexifyL2),
        S_lin.generator = hamiltonianGenerator L ∧
        L.domain ≤ LinearMap.range tricrystalH1ToL2CLM.toLinearMap ∧
        HasMorseIndex L.complexifyL2 hSA 1 ∧
        ∃ (lam₀ r₀ : ℝ), lam₀ < 0 ∧ 0 < r₀ ∧
          (lam₀ : ℂ) ∈ L.complexifyL2.spectrum ∧
          L.complexifyL2.spectrum ⊆ {(lam₀ : ℂ)} ∪ Complex.ofReal '' Ici r₀ ∧
          let μ := Real.sqrt (-lam₀)
          0 < μ ∧
            ∃ (Ψpos Ψneg : TricrystalEnergySpace)
              (hPos : Ψpos ∈ (hamiltonianGenerator L).domain)
              (hNeg : Ψneg ∈ (hamiltonianGenerator L).domain),
              Ψpos ≠ 0 ∧ Ψneg ≠ 0 ∧
              hamiltonianGenerator L ⟨Ψpos, hPos⟩ = μ • Ψpos ∧
              hamiltonianGenerator L ⟨Ψneg, hNeg⟩ = (-μ) • Ψneg ∧
              (∀ t : ℝ, 0 ≤ t → S_lin.realOperator t Ψpos = Real.exp (μ * t) • Ψpos) ∧
              (∀ t : ℝ, 0 ≤ t → S_lin.realOperator t Ψneg = Real.exp (-μ * t) • Ψneg) ∧
              IsSpectrallyUnstable (hamiltonianGenerator L) := by
  intro c lam
  have hc0 : c 0 = 1 := rfl
  have hc1 : c 1 = 2 := rfl
  have hc2 : c 2 = 3 := rfl
  have hc : ∀ j : Fin 3, 0 < c j := fun j ↦ by
    match j with
    | 0 => rw [hc0]; exact one_pos
    | 1 => rw [hc1]; exact two_pos
    | 2 => rw [hc2]; exact three_pos
  have hc_ne : ∀ j : Fin 3, c j ≠ 0 := fun j ↦ (hc j).ne'
  have hsum : ∑ j : Fin 3, c j = 6 := by
    rw [Fin.sum_univ_three, hc0, hc1, hc2]
    norm_num
  have hgt : -(Real.pi / 2) * ∑ j : Fin 3, c j < lam := by
    rw [hsum]
    have hlam : lam = -7 := rfl
    rw [hlam]
    nlinarith [Real.pi_gt_three]
  have hlt : lam < -(∑ j : Fin 3, c j) := by
    rw [hsum]
    have hlam : lam = -7 := rfl
    rw [hlam]
    norm_num
  have hlam_ne : lam ≠ 0 := by
    have hlam : lam = -7 := rfl
    rw [hlam]
    norm_num
  obtain ⟨S_free₀, hS_free₀, _, _⟩ := sineGordon_wellPosed_and_contDiff c hc_ne lam hlam_ne
  obtain ⟨hmorse, lam₀, r₀, hlam₀, hr₀, hmem, hsub⟩ :=
    kinkSchrodinger_morseIndex_one_and_gap_of_mem_Ioo c hc hgt hlt
  obtain ⟨_, _, hb⟩ := S_free₀.existsGrowthBound
  let V : Fin 3 → ℝ → ℝ := kinkPotential c hc lam
  let hVm := aestronglyMeasurable_kinkPotential c hc lam
  let hVb := kinkPotential_bound c hc lam
  obtain ⟨S_lin, hS_lin, _⟩ :=
    S_free₀.exists_generator_eq_vadd hb (hamiltonianPotentialCLM V hVm hVb)
  have hS_lin' : S_lin.generator = hamiltonianGenerator (kinkSchrodingerOp c hc lam) := by
    rw [hS_lin, hS_free₀, ← hamiltonianGenerator_schrodinger_eq_vadd, ← kinkSchrodingerOp_def]
  obtain ⟨hμ, Ψpos, Ψneg, hPos, hNeg, hΨpos_ne, hΨneg_ne, heigPos, heigNeg,
      horbPos, horbNeg, hspec⟩ :=
    linear_instability_criterion (kinkSchrodingerOp c hc lam)
      (kinkSchrodingerOp_domain_le_range_H1 c hc lam) S_lin hS_lin'
      (isSelfAdjoint_kinkSchrodingerOp_complexifyL2 c hc lam) hmorse hlam₀ hr₀ hmem hsub
  refine ⟨hc, hgt, hlt, ?_⟩
  dsimp only
  refine ⟨S_lin, isSelfAdjoint_kinkSchrodingerOp_complexifyL2 c hc lam, hS_lin',
    kinkSchrodingerOp_domain_le_range_H1 c hc lam, hmorse, lam₀, r₀, hlam₀, hr₀, hmem, hsub, ?_⟩
  exact ⟨hμ, Ψpos, Ψneg, hPos, hNeg, hΨpos_ne, hΨneg_ne, heigPos, heigNeg,
    horbPos, horbNeg, hspec⟩

/-- Unconditional standing-hypothesis non-vacuity witness for `Theorem \ref{trimain}`
(`tricrystalKink_trimain`) covering both the distinct-velocity open-interval branch
(`c₁ = (1, 2, 3)`, `λ₁ = -7 ∈ (-(π/2) ∑ c₁, -∑ c₁)`) and the equal-velocity continuation
branch (`c₂ = (1, 1, 1)`, `λ₂ = -5 ≤ -(π/2) ∑ c₂`). -/
theorem tricrystalKink_trimain_nonempty_witness :
    let c₁ : Fin 3 → ℝ := ![1, 2, 3]
    let lam₁ : ℝ := -7
    let c₂ : Fin 3 → ℝ := fun _ ↦ 1
    let lam₂ : ℝ := -5
    (∃ hc₁ : ∀ j, 0 < c₁ j,
      -(Real.pi / 2) * ∑ j : Fin 3, c₁ j < lam₁ ∧
      lam₁ < -(∑ j : Fin 3, c₁ j) ∧
      tricrystalKinkH2 hc₁ lam₁ ≠ 0 ∧
      (∃ S₁ : StronglyContinuousSemigroup TricrystalEnergySpace,
        S₁.generator = hamiltonianGenerator (tricrystalLaplacianExt c₁ lam₁)) ∧
      IsSpectrallyUnstable (hamiltonianGenerator (kinkSchrodingerOp c₁ hc₁ lam₁)) ∧
      ∀ S_free : StronglyContinuousSemigroup TricrystalEnergySpace,
        S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c₁ lam₁) →
          IsNonlinearlyUnstable S_free
            (WithLp.toLp 2 (tricrystalH2ToH1CLM (tricrystalKinkH2 hc₁ lam₁), 0))) ∧
    (∃ hc₂ : ∀ j, 0 < c₂ j,
      c₂ 0 = c₂ 1 ∧ c₂ 1 = c₂ 2 ∧
      lam₂ ≤ -(Real.pi / 2) * ∑ j : Fin 3, c₂ j ∧
      tricrystalKinkH2 hc₂ lam₂ ≠ 0 ∧
      (∃ S₂ : StronglyContinuousSemigroup TricrystalEnergySpace,
        S₂.generator = hamiltonianGenerator (tricrystalLaplacianExt c₂ lam₂)) ∧
      IsSpectrallyUnstable (hamiltonianGenerator (kinkSchrodingerOp c₂ hc₂ lam₂)) ∧
      ∀ S_free : StronglyContinuousSemigroup TricrystalEnergySpace,
        S_free.generator = hamiltonianGenerator (tricrystalLaplacianExt c₂ lam₂) →
          IsNonlinearlyUnstable S_free
            (WithLp.toLp 2 (tricrystalH2ToH1CLM (tricrystalKinkH2 hc₂ lam₂), 0))) := by
  intro c₁ lam₁ c₂ lam₂
  refine ⟨?_, ?_⟩
  · have hc₁0 : c₁ 0 = 1 := rfl
    have hc₁1 : c₁ 1 = 2 := rfl
    have hc₁2 : c₁ 2 = 3 := rfl
    have hc₁ : ∀ j : Fin 3, 0 < c₁ j := fun j ↦ by
      match j with
      | 0 => rw [hc₁0]; exact one_pos
      | 1 => rw [hc₁1]; exact two_pos
      | 2 => rw [hc₁2]; exact three_pos
    have hsum₁ : ∑ j : Fin 3, c₁ j = 6 := by
      rw [Fin.sum_univ_three, hc₁0, hc₁1, hc₁2]
      norm_num
    have hgt₁ : -(Real.pi / 2) * ∑ j : Fin 3, c₁ j < lam₁ := by
      rw [hsum₁]
      have hlam : lam₁ = -7 := rfl
      rw [hlam]
      nlinarith [Real.pi_gt_three]
    have hlt₁ : lam₁ < -(∑ j : Fin 3, c₁ j) := by
      rw [hsum₁]
      have hlam : lam₁ = -7 := rfl
      rw [hlam]
      norm_num
    obtain ⟨⟨S₁, hS₁, _, _⟩, hbr₁, _⟩ := tricrystalKink_trimain c₁ hc₁ hlt₁
    obtain ⟨hspec₁, hnl₁⟩ := hbr₁ hgt₁
    exact ⟨hc₁, hgt₁, hlt₁, tricrystalKinkH2_ne_zero hc₁ lam₁, ⟨S₁, hS₁⟩, hspec₁, hnl₁⟩
  · have hc₂ : ∀ j : Fin 3, 0 < c₂ j := fun _ ↦ one_pos
    have hc₂01 : c₂ 0 = c₂ 1 := rfl
    have hc₂12 : c₂ 1 = c₂ 2 := rfl
    have hsum₂ : ∑ j : Fin 3, c₂ j = 3 := by
      rw [Fin.sum_univ_three]
      change (1 : ℝ) + 1 + 1 = 3
      norm_num
    have hle₂ : lam₂ ≤ -(Real.pi / 2) * ∑ j : Fin 3, c₂ j := by
      rw [hsum₂]
      have hlam : lam₂ = -5 := rfl
      rw [hlam]
      nlinarith [Real.pi_lt_d2]
    have hlt₂ : lam₂ < -(∑ j : Fin 3, c₂ j) := by
      rw [hsum₂]
      have hlam : lam₂ = -5 := rfl
      rw [hlam]
      norm_num
    obtain ⟨⟨S₂, hS₂, _, _⟩, _, hbr₂⟩ := tricrystalKink_trimain c₂ hc₂ hlt₂
    obtain ⟨hspec₂, hnl₂⟩ := hbr₂ hc₂01 hc₂12 hle₂
    exact ⟨hc₂, hc₂01, hc₂12, hle₂, tricrystalKinkH2_ne_zero hc₂ lam₂, ⟨S₂, hS₂⟩, hspec₂, hnl₂⟩

end Papers.arxiv_2104_09911

end
