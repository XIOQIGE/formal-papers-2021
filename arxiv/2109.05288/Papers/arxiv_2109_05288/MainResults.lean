module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Guillaume Salbreux, Gunnar
   Pruessner, "Scaling of Entropy Production under Coarse Graining in Active Disordered Media",
   arXiv:2109.05288 (v2), https://arxiv.org/abs/2109.05288, DOI:
   https://doi.org/10.1103/PhysRevE.105.L042601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05288.Defs
public import Papers.arxiv_2109_05288.Ring1D
public import Papers.arxiv_2109_05288.FieldTheory
public import Papers.arxiv_2109_05288.InterfaceVariance

/-!
# Main Results and Joint Non-Vacuity Realizations (`arXiv:2109.05288v2`)

Top-level packaging and concrete intended-domain instantiations for Cocconi, Salbreux, and
Pruessner, *"Scaling of Entropy Production under Coarse Graining in Active Disordered Media"*,
`arXiv:2109.05288v2` (2021), DOI `10.1103/PhysRevE.105.L042601`:

* `main_1d_ring_results`: packages the 1D ring exact Schnakenberg formula (`main.tex:319`),
  microscopic and mesoscopic weak-disorder expansions (`eq:st_st_etrprd1d`, Eq. (8), `main.tex:332`
  and `main.tex:346-352`), and Hurst scaling law (`eq:hurst_scaling`, Eq. (S5), `supp.tex:280`),
  complementing exact block-size `L`-independence in `Ring1D`
  (`integral_mesoEntropyPerState_ringBlockPartition_eq_indep_L`).
* `main_higherDim_entropy_scaling`: packages all five regimes of interface flux variance scaling
  (`eq:var_hyunif`, Eq. (17), `main.tex:415`), non-solenoidal white-noise `L^{d-1}` area scaling
  (`main.tex:418-425`), and the `eq:main_res` scaling + three-regime trichotomy (Eq. (18),
  `main.tex:433-442`) for `mesoEntropyPerStateAsymp`.
* `nonVacuity_1d_ring_witness`, `nonVacuity_higherDim_d3_witness`: concrete non-degenerate
  realizations demonstrating joint satisfiability of all hypotheses in both the 1D ring model
  (`N = 6`, `L = 2`, `K = 3`) and the 3D continuum interface model (`d = 3`, `N = 4`, `V = 27`)
  across all five `η` regimes.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_05288

open MeasureTheory Real Set Filter Metric Asymptotics ProbabilityTheory InformationTheory
open scoped BigOperators Topology

/-! ### 1. Top-Level 1D Ring and Higher-Dimensional Scaling Theorems -/

section MainPackaging

/-- **Summary of 1D ring theorems (`main.tex:310-360`, `supp.tex:253-280`)**: for `3 ≤ N` and
`0 < h`:
1. Exact Schnakenberg decomposition `markovEntropyProduction = J * A` for any positive rates.
2. Weak-disorder `O(ε³)` expansion of microscopic `markovEntropyProduction`.
3. Weak-disorder `O(ε³)` expansion of mesoscopic `mesoEntropyPerState` (`N = L * K`, `1 ≤ L`,
   `3 ≤ K`).
4. Hurst exponent scaling `c * M ^ (2 * H - 2) → 0` for `H ∈ (0, 1)`.
(See also `integral_mesoEntropyPerState_ringBlockPartition_eq_indep_L` in `Ring1D.lean` for exact
block-size `L`-independence under translation-invariant disorder.) -/
theorem main_1d_ring_results {N : ℕ} [NeZero N] (hN : 3 ≤ N) {h : ℝ} (hh : 0 < h) :
    (∀ {wFwd wBwd : ZMod N → ℝ}, (∀ n, 0 < wFwd n) → (∀ n, 0 < wBwd n) →
      markovEntropyProduction (derridaSteadyMeasure wFwd wBwd) (ringJumpRate wFwd wBwd) =
        derridaCurrent wFwd wBwd *
          cycleAffinity (ringJumpRate wFwd wBwd) (ringCycle N)) ∧
    (∀ ηFwd ηBwd : ZMod N → ℝ,
      (fun ε : ℝ ↦ markovEntropyProduction
          (derridaSteadyMeasure (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n))
          (ringJumpRate (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n)) -
        (ε ^ 2 / (h * (N : ℝ) ^ 2)) * (∑ n : ZMod N, (ηFwd n - ηBwd n)) ^ 2) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 3)) ∧
    (∀ {L K : ℕ} [NeZero K], 1 ≤ L → 3 ≤ K → N = L * K → ∀ ηFwd ηBwd : ZMod N → ℝ,
      (fun ε : ℝ ↦ mesoEntropyPerState
          (derridaSteadyMeasure (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n))
          (ringJumpRate (fun n ↦ h + ε * ηFwd n) (fun n ↦ h + ε * ηBwd n))
          (ringBlockPartition N L K) -
        (ε ^ 2 / (h * (N : ℝ) ^ 3)) * (∑ n : ZMod N, (ηFwd n - ηBwd n)) ^ 2) =O[𝓝 0]
        (fun ε : ℝ ↦ ε ^ 3)) ∧
    (∀ {H : ℝ} (c : ℝ), 0 < H → H < 1 →
      Tendsto (fun M : ℕ ↦ c * (M : ℝ) ^ (2 * H - 2)) atTop (𝓝 0)) :=
  ⟨fun hf hb ↦ ring_markovEntropyProduction_eq_current_mul_affinity hN hf hb,
   fun ηFwd ηBwd ↦ ring_entropyProduction_weakDisorder_isBigO hN hh ηFwd ηBwd,
   fun hL hK hN_eq ηFwd ηBwd ↦ mesoEntropyPerState_weakDisorder_isBigO hL hK hN_eq hh ηFwd ηBwd,
   fun c hH0 hH1 ↦ (hurst_exponent_bounds_and_tendsto hH0 hH1 c).2.2⟩

/-- **Summary of higher-dimensional interface scaling (`eq:var_hyunif`, Eq. (17) at `main.tex:415`;
`eq:main_res`, Eq. (18) at `main.tex:433`)**: for `2 ≤ d`, `0 < N`, `0 < h`, `0 < lam`, `V ≠ 0`,
`0 < β`:
1. Exact Class I (`-1 < η < 0`), Class II (`η = 0`), Class IIIa (`0 < η < 1`), Class IIIb (`η = 1`),
   and Class IIIc (`1 < η < d`) variance scaling limits, all strictly positive.
2. Non-solenoidal white-noise area scaling `L ^ (1 - d) * Var(J_white; B_L) → v_{B_1} * c > 0`.
3. The `eq:main_res` scaling laws and three-regime trichotomy for `mesoEntropyPerStateAsymp`. -/
theorem main_higherDim_entropy_scaling (d N : ℕ) (hd : 2 ≤ d) (hN : 0 < N)
    {h lam V β : ℝ} (hh : 0 < h) (hlam : 0 < lam) (hV : V ≠ 0) (hβ : 0 < β) :
    (∀ η : ℝ, -1 < η → η < 0 → ∃ cI > 0,
      Tendsto (fun L : ℝ ↦ L ^ (2 - (d : ℝ)) *
        interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L)) atTop (𝓝 cI)) ∧
    (∃ cII > 0,
      Tendsto (fun L : ℝ ↦ (L ^ ((d : ℝ) - 2) * Real.log (L / β))⁻¹ *
        interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V 0 β)
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L)) atTop (𝓝 cII)) ∧
    (∀ η : ℝ, 0 < η → η < 1 → ∃ cIIIa > 0,
      Tendsto (fun L : ℝ ↦ L ^ (2 - (d : ℝ) - η) *
        interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L)) atTop (𝓝 cIIIa)) ∧
    (∃ cIIIb > 0,
      Tendsto (fun L : ℝ ↦ L ^ (1 - (d : ℝ)) *
        interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V 1 β)
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L)) atTop (𝓝 cIIIb)) ∧
    (∀ η : ℝ, 1 < η → η < d → ∃ cIIIc > 0,
      Tendsto (fun L : ℝ ↦ L ^ (2 - (d : ℝ) - η) *
        interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L)) atTop (𝓝 cIIIc)) ∧
    (∀ c : ℝ, 0 < c →
      Tendsto (fun L : ℝ ↦ L ^ (1 - (d : ℝ)) *
        interfaceFluxVariance (nonSolenoidalWhiteNoiseCorr c β)
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
        atTop (𝓝 ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal * c)) ∧
      0 < (volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal * c) ∧
    (∀ η : ℝ, -1 < η → η < d →
      let S (L : ℝ) : ℝ := mesoEntropyPerStateAsymp d N h L
        (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
      (η < 1 → Tendsto S atTop (𝓝 0)) ∧
      (η = 1 → ∃ c_crit : ℝ, 0 < c_crit ∧ Tendsto S atTop (𝓝 c_crit)) ∧
      (1 < η → Tendsto S atTop atTop)) :=
  ⟨fun η h0 h1 ↦ ⟨_, interfaceFluxVariance_classI_limit_pos d hd hlam hV h0 h1 hβ,
    interfaceFluxVariance_classI_tendsto d hd lam V η β h0 h1 hβ⟩,
   ⟨_, interfaceFluxVariance_classII_limit_pos d hd hlam hV,
    interfaceFluxVariance_classII_tendsto d hd lam V β hβ⟩,
   fun η h0 h1 ↦ ⟨_, interfaceFluxVariance_classIIIa_limit_pos d hd hlam hV h0 h1,
    interfaceFluxVariance_classIIIa_tendsto d hd lam V η β h0 h1 hβ⟩,
   ⟨_, interfaceFluxVariance_classIIIb_limit_pos d hd hlam hV,
    interfaceFluxVariance_classIIIb_tendsto d hd lam V β hβ⟩,
   fun η h1 hd' ↦ ⟨_, interfaceFluxVariance_classIIIc_limit_pos d hd hlam hV h1 hd',
    interfaceFluxVariance_classIIIc_tendsto d hd lam V η β h1 hd' hβ⟩,
   fun _ hc ↦ nonSolenoidalWhiteNoiseCorr_variance_tendsto d hd hc hβ,
   fun _ h0 hd' ↦ mesoEntropyPerStateAsymp_regime_trichotomy d N hd hN hh hlam hV h0 hd' hβ⟩

end MainPackaging

/-! ### 2. Concrete Joint Non-Vacuity Realizations -/

section NonVacuity

/-- **1D ring non-vacuity witness (`N = 6`, `L = 2`, `K = 3`)**: asymmetric hopping rates
`wFwd n = if n = 0 then 2 else 1`, `wBwd _ = 1` define an invariant steady-state probability
measure with strictly positive steady current, strictly positive cycle affinity, strictly positive
microscopic entropy production, and strictly positive 3-block coarse-grained entropy production per
mesostate (contrasting with `K = 2` in `erratum_1d_two_block_vanishes`). -/
theorem nonVacuity_1d_ring_witness :
    let wFwd : ZMod 6 → ℝ := fun n ↦ if n = 0 then 2 else 1
    let wBwd : ZMod 6 → ℝ := fun _ ↦ 1
    let μ := derridaSteadyMeasure wFwd wBwd
    let q := ringJumpRate wFwd wBwd
    (∀ n : ZMod 6, 0 < wFwd n ∧ 0 < wBwd n) ∧
      IsProbabilityMeasure μ ∧
      IsJumpInvariant μ q ∧
      0 < derridaCurrent wFwd wBwd ∧
      0 < markovEntropyProduction μ q ∧
      0 < coarseGrainedEntropyProduction μ q (ringBlockPartition 6 2 3) ∧
      0 < mesoEntropyPerState μ q (ringBlockPartition 6 2 3) := by
  intro wFwd wBwd μ q
  have hf : ∀ n : ZMod 6, 0 < wFwd n := fun n ↦ by
    dsimp only [wFwd]; split_ifs <;> norm_num
  have hb : ∀ n : ZMod 6, 0 < wBwd n := fun _ ↦ one_pos
  have hprob : IsProbabilityMeasure μ :=
    derridaSteadyMeasure_isProbabilityMeasure hf (fun n ↦ (hb n).le)
  have hinv : IsJumpInvariant μ q :=
    derridaSteadyMeasure_isJumpInvariant hf (fun n ↦ (hb n).le)
  have hprod_bwd : ∏ m : ZMod 6, wBwd m / wFwd m = 1 / 2 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : ZMod 6))]
    have hother : ∏ m ∈ Finset.univ.erase (0 : ZMod 6), wBwd m / wFwd m = 1 :=
      Finset.prod_eq_one fun m hm ↦ by
        have hne : m ≠ 0 := (Finset.mem_erase.mp hm).1
        simp [wFwd, wBwd, hne]
    rw [hother, mul_one]
    simp [wFwd, wBwd]
  have hcurr_pos : 0 < derridaCurrent wFwd wBwd := by
    rw [derridaCurrent_def, hprod_bwd]
    exact div_pos (by norm_num) (sum_derridaR_pos hf (fun n ↦ (hb n).le))
  have hprod_fwd : ∏ m : ZMod 6, wFwd m / wBwd m = 2 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : ZMod 6))]
    have hother : ∏ m ∈ Finset.univ.erase (0 : ZMod 6), wFwd m / wBwd m = 1 :=
      Finset.prod_eq_one fun m hm ↦ by
        have hne : m ≠ 0 := (Finset.mem_erase.mp hm).1
        simp [wFwd, wBwd, hne]
    rw [hother, mul_one]
    simp [wFwd, wBwd]
  have hSi_pos : 0 < markovEntropyProduction μ q := by
    rw [ring_markovEntropyProduction_eq_current_mul_affinity (by norm_num) hf hb,
      cycleAffinity_ringJumpRate_ringCycle (by norm_num), ← Finset.prod_div_distrib, hprod_fwd]
    exact mul_pos hcurr_pos (Real.log_pos one_lt_two)
  have hcg_pos : 0 < coarseGrainedEntropyProduction μ q (ringBlockPartition 6 2 3) := by
    rw [coarseGrainedEntropyProduction_ringBlockPartition_eq (N := 6) (L := 2) (K := 3)
      (by omega) (by omega) (by norm_num) hf hb]
    refine mul_pos hcurr_pos (Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty)
    have hbc := ringBondCurrent_derridaSteadyState (fun n ↦ (hf n).ne') wBwd
      (ringBlockBoundary 6 2 3 k)
    rw [ringBondCurrent_apply] at hbc
    exact Real.log_pos ((one_lt_div (mul_pos
      (derridaSteadyState_pos hf (fun n ↦ (hb n).le) (ringBlockBoundary 6 2 3 k + 1))
      (hb (ringBlockBoundary 6 2 3 k)))).mpr (by linarith))
  have hmeso_pos : 0 < mesoEntropyPerState μ q (ringBlockPartition 6 2 3) := by
    rw [mesoEntropyPerState_apply, ZMod.card]
    exact div_pos hcg_pos (by norm_num)
  exact ⟨fun n ↦ ⟨hf n, hb n⟩, hprob, hinv, hcurr_pos, hSi_pos, hcg_pos, hmeso_pos⟩

/-- **Higher-dimensional non-vacuity witness (`d = 3`, `N = 4`, `h = 1`, `lam = 1`, `V = 27`,
`β = 1`)**: jointly realizes all continuum spectral, zero-mode, variance, and `eq:main_res` scaling
claims across the five exponents `η ∈ {-1/2, 0, 1/2, 1, 2}` plus non-solenoidal white noise. -/
theorem nonVacuity_higherDim_d3_witness :
    let d : ℕ := 3
    let N : ℕ := 4
    let h : ℝ := 1
    let lam : ℝ := 1
    let V : ℝ := 27
    let β : ℝ := 1
    let S (η L : ℝ) : ℝ := mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
    (∀ η k b, ∑ a : Fin d, k a * continuumCurrentSpectralTensor lam V η k a b = 0) ∧
    (∀ a b, Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦
      continuumCurrentSpectralTensor lam V (-1 / 2) k a b) (𝓝[≠] 0) (𝓝 0)) ∧
    ¬ Tendsto (fun k : EuclideanSpace ℝ (Fin d) ↦
      ∑ a : Fin d, continuumCurrentSpectralTensor lam V 0 k a a) (𝓝[≠] 0) (𝓝 0) ∧
    (∫ r : EuclideanSpace ℝ (Fin (d - 1)),
      regularizedInterfaceCorrIntegral lam V (-1 / 2) β r = 0) ∧
    (∫ r : EuclideanSpace ℝ (Fin (d - 1)),
      regularizedInterfaceCorrIntegral lam V 0 β r = 0) ∧
    (∫ r : EuclideanSpace ℝ (Fin (d - 1)),
      regularizedInterfaceCorrIntegral lam V (1 / 2) β r = 0) ∧
    0 < (∫ r : EuclideanSpace ℝ (Fin (d - 1)),
      regularizedInterfaceCorrIntegral lam V 1 β r) ∧
    Tendsto (S (-1 / 2)) atTop (𝓝 0) ∧
    Tendsto (S 0) atTop (𝓝 0) ∧
    Tendsto (S (1 / 2)) atTop (𝓝 0) ∧
    (∃ c_crit > 0, Tendsto (S 1) atTop (𝓝 c_crit)) ∧
    Tendsto (S 2) atTop atTop ∧
    (∃ c_w > 0, Tendsto (fun L : ℝ ↦ L ^ (1 - (d : ℝ)) *
      interfaceFluxVariance (nonSolenoidalWhiteNoiseCorr 1 β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L)) atTop (𝓝 c_w)) := by
  refine ⟨fun η k b ↦ continuumCurrentSpectralTensor_transversal 1 27 η k b,
    fun a b ↦ continuumCurrentSpectralTensor_tendsto_zero 1 27 (by norm_num) a b,
    (continuumCurrentSpectralTensor_whiteNoise_not_tendsto_zero (d := 3) (by omega) one_pos
      (by norm_num : (0 : ℝ) < 27)).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [integral_regularizedInterfaceCorrIntegral_eq 3 (by omega) 1 27 (-1 / 2) 1
      (by norm_num) (by norm_num) one_pos]
    split_ifs with h0
    · norm_num at h0
    · rfl
  · rw [integral_regularizedInterfaceCorrIntegral_eq 3 (by omega) 1 27 0 1
      (by norm_num) (by norm_num) one_pos]
    split_ifs with h0
    · norm_num at h0
    · rfl
  · rw [integral_regularizedInterfaceCorrIntegral_eq 3 (by omega) 1 27 (1 / 2) 1
      (by norm_num) (by norm_num) one_pos]
    split_ifs with h0
    · norm_num at h0
    · rfl
  · rw [integral_regularizedInterfaceCorrIntegral_eq 3 (by omega) 1 27 1 1
      (by norm_num) le_rfl one_pos]
    split_ifs with h0
    · exact interfaceSpectralDensityCoeff_pos one_pos (by norm_num) (by norm_num)
    · exact absurd rfl h0
  · exact (mesoEntropyPerStateAsymp_classI_tendsto 3 4 (by omega) (by omega)
      one_pos one_pos (by norm_num) (by norm_num) (by norm_num) one_pos).2.2
  · exact (mesoEntropyPerStateAsymp_classII_tendsto 3 4 (by omega) (by omega)
      one_pos one_pos (by norm_num) one_pos).2.2
  · exact (mesoEntropyPerStateAsymp_classIIIa_tendsto 3 4 (by omega) (by omega)
      one_pos one_pos (by norm_num) (by norm_num) (by norm_num) one_pos).2.2
  · have hres := mesoEntropyPerStateAsymp_classIIIb_tendsto 3 4 (by omega) (by omega)
      (h := 1) (lam := 1) (V := 27) (β := 1) one_pos one_pos (by norm_num) one_pos
    exact ⟨_, hres.1, hres.2⟩
  · exact (mesoEntropyPerStateAsymp_classIIIc_tendsto 3 4 (by omega) (by omega)
      one_pos one_pos (by norm_num) (by norm_num) (by norm_num) one_pos).2.2
  · have hw := nonSolenoidalWhiteNoiseCorr_variance_tendsto 3 (by omega) one_pos one_pos
    exact ⟨_, hw.2, hw.1⟩

end NonVacuity

end Papers.arxiv_2109_05288

end
