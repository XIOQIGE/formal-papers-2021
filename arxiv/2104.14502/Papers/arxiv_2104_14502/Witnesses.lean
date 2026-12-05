module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian R. La Cour, James E. Troupe, Hans M.
   Mark, "Classical Simulated Annealing Using Quantum Analogues", arXiv:2104.14502,
   https://arxiv.org/abs/2104.14502, DOI: https://doi.org/10.1007/s10955-016-1570-4. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14502.BenchmarkProblems
public import Papers.arxiv_2104_14502.BruteForce
public import Papers.arxiv_2104_14502.Defs
public import Papers.arxiv_2104_14502.MarkovChains

import Mathlib.Analysis.Real.Sqrt

/-!
# Intended-Domain Non-Vacuity and Sharpness Witnesses (`arXiv:2104.14502`)

This module provides concrete, non-degenerate intended-domain witnesses (for `n = 2` and `n = 4`
spin systems matching Section 3 of `arXiv:2104.14502`) demonstrating joint satisfiability of the
hypotheses of the main theorems and illustrating key contrasts:

* `falseMin_four_witness`: the `n = 4`, `ε = 1 / 10` false minimum instance (`paper.md:82`),
  witnessing unique global minimum `allDown 4` (`x = 0`), strict local false minimum `allUp 4`
  (`x = 15`), exact gap `ΔE = 2 / 5`, positive `T_0`, and Boltzmann reversibility of `saStep`
  and `samStep`.
* `spinGlass_four_bruteForce_witness`: a non-degenerate `n = 4` (`N = 16`) uniform `±1` spin
  glass with `T_0 = 12`, paired global minima, and exact Section 4 brute-force values
  `p_8 = 23 / 30`, `p_4 = 9 / 20`, and `1 - (1 - p_4)^2 = 279 / 400 < 23 / 30`.
* `saqStep_not_reversible_boltzmann_witness`: a concrete `n = 2` Ising instance proving that the
  SAQ quantum-like tunneling kernel (Eq. (4)) does not in general satisfy Boltzmann detailed
  balance.
* `quantum_vs_boltzmann_crossover_witness`: concrete barrier heights on `n = 2` illustrating both
  regimes of `boltzmannFactor_le_quantumTunnelingFactor_iff`.
-/

public section

namespace Papers.arxiv_2104_14502

open Cslib.Probability.MarkovChain
open scoped ENNReal

/-- Concrete non-degenerate `n = 4`, `ε = 1 / 10` false minimum witness (`paper.md:80–82`):
jointly inhabits global optimality at `x = 0`, strict local optimality at `x = 15`, energy gap
`4 * (1 / 10) = 2 / 5`, strict positivity of `T_0`, and Boltzmann reversibility of `saStep` and
`samStep`. -/
theorem falseMin_four_witness :
    let I := IsingInstance.mk (falseMinField 4 (1 / 10)) (falseMinClusterCoupling 1)
    I.IsGlobalMin (allDown 4) ∧
      (∀ s, I.IsGlobalMin s → s = allDown 4) ∧
      I.IsStrictLocalMin (allUp 4) ∧
      I.energy (allUp 4) - I.energy (allDown 4) = 2 / 5 ∧
      (spinToNat 4 (allDown 4) : ℕ) = 0 ∧
      (spinToNat 4 (allUp 4) : ℕ) = 15 ∧
      0 < I.initialTemp ∧
      (saStep I (by decide) I.initialTemp).IsReversible (I.boltzmannPMF I.initialTemp) ∧
      (samStep I (by decide) I.initialTemp).IsReversible (I.boltzmannPMF I.initialTemp) := by
  intro I
  obtain ⟨hg, hu, hl, hgap⟩ :=
    falseMinCluster_globalMin_and_falseMin (m := 1) (ε := 1 / 10) (by norm_num) (by norm_num)
  have hTpos : 0 < I.initialTemp := by
    have hnn := I.initialTemp_nonneg
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · exfalso
      have hfields := (I.initialTemp_eq_zero_iff.mp h0.symm).1
      have h0' := congrFun hfields ⟨0, by decide⟩
      simp only [I, Pi.zero_apply] at h0'
      rw [falseMinField_of_lt (by decide : ((⟨0, by decide⟩ : Fin 4) : ℕ) < 4 / 2)] at h0'
      norm_num at h0'
    · exact hpos
  refine ⟨hg, hu, hl, ?_, val_spinToNat_allDown 4, ?_, hTpos,
    isReversible_saStep I (by decide) I.initialTemp,
    isReversible_samStep I (by decide) I.initialTemp⟩
  · linarith
  · rw [val_spinToNat_allUp]
    decide

/-- Concrete `n = 4` (`N = 16`) uniform `±1` spin-glass and Section 4 brute-force witness
(`paper.md:102, 162, 190`): `J_{ij} = 1` for `i ≠ j` and `0` on the diagonal has `T_0 = 12`,
at least two global minima, `p_8 = 23 / 30`, `p_4 = 9 / 20`, and
`1 - (1 - p_4)^(8 / 4) = 279 / 400 < p_8`. -/
theorem spinGlass_four_bruteForce_witness :
    let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let I := spinGlassInstance J
    I.initialTemp = 12 ∧
      2 ≤ Nat.card {s : SpinConfig 4 // I.IsGlobalMin s} ∧
      bruteForceHitProb ({allUp 4, negSpin (allUp 4)} : Finset (SpinConfig 4)) 8 = 23 / 30 ∧
      bruteForceProb 16 4 = 9 / 20 ∧
      1 - (1 - bruteForceProb 16 4) ^ (8 / 4) < bruteForceProb 16 8 := by
  intro J I
  have hdiag : ∀ i : Fin 4, J i i = 0 := fun i ↦ by simp [J]
  have hoff : ∀ i j : Fin 4, i ≠ j → |J i j| = 1 := fun i j hij ↦ by simp [J, hij]
  have hT : I.initialTemp = 12 := by
    have := initialTemp_uniformSpinGlass hdiag hoff
    norm_num at this ⊢
    exact this
  have hcard : 2 ≤ Nat.card {s : SpinConfig 4 // I.IsGlobalMin s} :=
    two_le_ncard_globalMins_spinGlass (by decide) J
  have hp8 : bruteForceHitProb ({allUp 4, negSpin (allUp 4)} : Finset (SpinConfig 4)) 8 =
      23 / 30 := by
    rw [bruteForceHitProb_spinPair_eq (by decide) (allUp 4) (by norm_num : 8 ≤ 2 ^ 4),
      bruteForceProb_eq]
    norm_num
  have hp4 : bruteForceProb 16 4 = 9 / 20 := by
    rw [bruteForceProb_eq]
    norm_num
  have hstrict : 1 - (1 - bruteForceProb 16 4) ^ (8 / 4) < bruteForceProb 16 8 :=
    repeated_bruteForce_lt (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hT, hcard, hp8, hp4, hstrict⟩

/-- Shared energy computation on the `n = 2` unit-field zero-coupling witness instance. -/
private lemma twoSpin_unitField_energies :
    let I : IsingInstance 2 := ⟨fun _ ↦ 1, 0⟩
    let s : SpinConfig 2 := allUp 2
    let s' : SpinConfig 2 := flipSpin s 0
    I.energy s = -2 ∧ I.energy s' = 0 := by
  intro I s s'
  constructor
  · rw [IsingInstance.energy_mk]
    simp [s]
  · rw [IsingInstance.energy_mk]
    simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, one_mul,
      Fin.sum_univ_two, s', flipSpin_self, flipSpin_of_ne s (by decide : (1 : Fin 2) ≠ 0),
      s, allUp_apply, neg_spin_val, Units.val_one, Int.cast_one]
    norm_num

/-- Concrete `n = 2` witness proving that the SAQ quantum-like tunneling chain (Eq. (4)) does not
in general satisfy detailed balance with respect to the Boltzmann distribution (`paper.md:144`). -/
theorem saqStep_not_reversible_boltzmann_witness :
    let I : IsingInstance 2 := ⟨fun _ ↦ 1, 0⟩
    ¬ (saqStep I (by decide) 1).IsReversible (I.boltzmannPMF 1) := by
  intro I hrev
  let s : SpinConfig 2 := allUp 2
  let s' : SpinConfig 2 := flipSpin s 0
  have hne : s ≠ s' := by
    intro h
    have h0 := congrFun h 0
    simp only [s, s', flipSpin_self, allUp_apply] at h0
    exact neg_spin_ne_self 1 h0.symm
  obtain ⟨hEs, hEs'⟩ := twoSpin_unitField_energies
  have hd : hammingDist s' s = 1 := hammingDist_flipSpin s 0
  have hbal := hrev s s'
  rw [saqStep_apply_of_ne I (by decide) 1 hne,
    saqStep_apply_of_ne I (by decide) 1 hne.symm,
    samProposal_symm 2 (by decide) s' s] at hbal
  have hprop_pos : samProposal 2 (by decide) s s' ≠ 0 :=
    ne_of_gt (samProposal_pos_of_ne 2 (by decide) hne.symm)
  have hprop_top : samProposal 2 (by decide) s s' ≠ ⊤ := PMF.apply_ne_top _ _
  have hpi_s_pos : I.boltzmannPMF 1 s ≠ 0 := ne_of_gt (I.boltzmannPMF_pos 1 s)
  have hpi_s_top : I.boltzmannPMF 1 s ≠ ⊤ := PMF.apply_ne_top _ _
  have hq_up : quantumAcceptProb I s' s 1 = Real.exp (-Real.sqrt 2) := by
    rw [quantumAcceptProb_of_le I (by linarith : I.energy s ≤ I.energy s') (by norm_num),
      hd, hEs', hEs]
    norm_num
  have hq_dn : quantumAcceptProb I s s' 1 = 1 :=
    quantumAcceptProb_of_lt I (by linarith : I.energy s < I.energy s') 1
  rw [hq_up, hq_dn, ENNReal.ofReal_one, mul_one] at hbal
  have hbal' :
      samProposal 2 (by decide) s s' *
          (I.boltzmannPMF 1 s * ENNReal.ofReal (Real.exp (-Real.sqrt 2))) =
        samProposal 2 (by decide) s s' * I.boltzmannPMF 1 s' := by
    calc
      samProposal 2 (by decide) s s' *
          (I.boltzmannPMF 1 s * ENNReal.ofReal (Real.exp (-Real.sqrt 2)))
          = I.boltzmannPMF 1 s *
              (samProposal 2 (by decide) s s' * ENNReal.ofReal (Real.exp (-Real.sqrt 2))) := by
            ring
      _ = I.boltzmannPMF 1 s' * samProposal 2 (by decide) s s' := hbal
      _ = samProposal 2 (by decide) s s' * I.boltzmannPMF 1 s' := mul_comm _ _
  have hcancel :
      I.boltzmannPMF 1 s * ENNReal.ofReal (Real.exp (-Real.sqrt 2)) = I.boltzmannPMF 1 s' :=
    (ENNReal.mul_right_inj hprop_pos hprop_top).mp hbal'
  have hratio : ENNReal.ofReal (Real.exp (-Real.sqrt 2)) =
      I.boltzmannPMF 1 s' / I.boltzmannPMF 1 s := by
    rw [← hcancel, mul_comm, ENNReal.mul_div_cancel_right hpi_s_pos hpi_s_top]
  rw [I.boltzmannPMF_div, hEs', hEs] at hratio
  have hreal_eq : Real.exp (-Real.sqrt 2) = Real.exp (-(0 - -2) / 1) :=
    (ENNReal.ofReal_eq_ofReal_iff (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))).mp
      hratio
  have harg : -Real.sqrt 2 = -(0 - -2) / 1 := Real.exp_injective hreal_eq
  have hsqrt : Real.sqrt 2 = 2 := by linarith
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hsqrt] at hsq
  norm_num at hsq

/-- Concrete `n = 2` witness of both regimes of the Eq. (4) vs Eq. (3) comparison
(`paper.md:153`): at `T = 1` with `d = 1` and `ΔE = 2 > 1`, tunneling exceeds Boltzmann
(`p < p_Q`), whereas at `T = 4` with `d = 1` and `ΔE = 2 < 4`, Boltzmann exceeds tunneling
(`p_Q < p`). -/
theorem quantum_vs_boltzmann_crossover_witness :
    let I : IsingInstance 2 := ⟨fun _ ↦ 1, 0⟩
    let s : SpinConfig 2 := allUp 2
    let s' : SpinConfig 2 := flipSpin s 0
    boltzmannFactor I s' s 1 < quantumTunnelingFactor I s' s 1 ∧
      quantumTunnelingFactor I s' s 4 < boltzmannFactor I s' s 4 := by
  intro I s s'
  obtain ⟨hEs, hEs'⟩ := twoSpin_unitField_energies
  have hd : hammingDist s' s = 1 := hammingDist_flipSpin s 0
  constructor
  · have hle : boltzmannFactor I s' s 1 ≤ quantumTunnelingFactor I s' s 1 := by
      rw [boltzmannFactor_le_quantumTunnelingFactor_iff I (by linarith) (by norm_num),
        hd, hEs', hEs]
      right; norm_num
    refine lt_of_le_of_ne hle ?_
    intro heq
    rw [boltzmannFactor_of_ne_zero I s' s (by norm_num),
      quantumTunnelingFactor_of_ne_zero I s' s (by norm_num), hd, hEs', hEs] at heq
    have h2 := Real.exp_injective heq
    have hsqrt : Real.sqrt 2 = 2 := by
      have hnum : (0 - -2 : ℝ) / 1 = 2 := by norm_num
      have hnum2 : -(0 - -2 : ℝ) / 1 = -2 := by norm_num
      rw [hnum, hnum2] at h2
      push_cast at h2
      linarith
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hsqrt] at hsq
    norm_num at hsq
  · have hnot : ¬ boltzmannFactor I s' s 4 ≤ quantumTunnelingFactor I s' s 4 := by
      rw [boltzmannFactor_le_quantumTunnelingFactor_iff I (by linarith) (by norm_num),
        hd, hEs', hEs]
      norm_num
    exact lt_of_not_ge hnot

end Papers.arxiv_2104_14502
