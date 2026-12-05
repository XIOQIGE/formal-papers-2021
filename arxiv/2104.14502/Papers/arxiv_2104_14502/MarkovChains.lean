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

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.MarkovChain.Basic
public import CslibFrontier.Probability.MarkovChain.Metropolis
public import Papers.arxiv_2104_14502.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# SA, SAM, and SAQ Markov Chains and State-Space Traversal (`arXiv:2104.14502`)

This module formalizes the Markov-chain transition kernels of the baseline simulated annealing
(SA), multiple-spin-flip simulated annealing (SAM), and quantum-like tunneling simulated
annealing (SAQ) algorithms from Sections 2 and 3.6 of Brian R. La Cour, James E. Troupe, and
Hans M. Mark, *Classical Simulated Annealing Using Quantum Analogues* (`arXiv:2104.14502`,
`paper.md`, lines 62–76 and 141–155), built directly on
`Cslib.Probability.MarkovChain` and `Cslib.Probability.MarkovChain.metropolis`:

* The finite-state Boltzmann/Gibbs distribution `IsingInstance.boltzmannPMF` at temperature `T`.
* The symmetric single-spin-flip proposal kernel `saProposal` (`paper.md:62`) and the symmetric
  multiple-spin-flip proposal kernel `samProposal` (`paper.md:70`), with 1-step global
  positivity of `samProposal` and coincidence at `n = 1`.
* Fixed-temperature Metropolis kernels `saStep` and `samStep` agreeing with Eq. (3) and
  inheriting detailed balance (`IsReversible`) and Boltzmann stationarity (`IsStationary`)
  directly from `Cslib.Probability.MarkovChain.isReversible_metropolis`.
* Fixed-temperature quantum-like tunneling kernel `saqStep` (Eq. (4)).
* Time-inhomogeneous `K`-step annealing compositions `saAnnealing`, `samAnnealing`, and
  `saqAnnealing` along `fastSchedule I.initialTemp`.
* Exact state-space traversal (`paper.md:76`): `K < 2^n` evaluations cannot cover `SpinConfig n`,
  while a binary reflected Gray code `grayCodeSpin` traverses all `2^n` spin configurations via
  single-spin flips.
-/

public section

namespace Papers.arxiv_2104_14502

open Cslib.Probability Cslib.Probability.MarkovChain
open scoped ENNReal

/-! ### Boltzmann Distribution on `SpinConfig n` -/

namespace IsingInstance

variable {n : ℕ}

/-- The Boltzmann partition function `Z(T) = ∑_{s ∈ S} exp(-E(s) / T)`. -/
noncomputable def partitionFunction (I : IsingInstance n) (T : ℝ) : ℝ :=
  ∑ s : SpinConfig n, Real.exp (-I.energy s / T)

/-- The partition function is strictly positive for every `T : ℝ`. -/
theorem partitionFunction_pos (I : IsingInstance n) (T : ℝ) : 0 < I.partitionFunction T := by
  unfold partitionFunction
  exact Finset.sum_pos (fun s _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- The Boltzmann probability mass function `π_T(s) = exp(-E(s) / T) / Z(T)` on `SpinConfig n`. -/
noncomputable def boltzmannPMF (I : IsingInstance n) (T : ℝ) : PMF (SpinConfig n) :=
  PMF.ofFintype
    (fun s ↦ ENNReal.ofReal (Real.exp (-I.energy s / T) / I.partitionFunction T))
    (by
      have hZ : 0 < I.partitionFunction T := I.partitionFunction_pos T
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ div_nonneg (le_of_lt (Real.exp_pos _))
        (le_of_lt hZ)), ← Finset.sum_div]
      change ENNReal.ofReal (I.partitionFunction T / I.partitionFunction T) = 1
      rw [div_self (ne_of_gt hZ), ENNReal.ofReal_one])

/-- Pointwise evaluation of the Boltzmann distribution. -/
theorem boltzmannPMF_apply (I : IsingInstance n) (T : ℝ) (s : SpinConfig n) :
    I.boltzmannPMF T s = ENNReal.ofReal (Real.exp (-I.energy s / T) / I.partitionFunction T) := by
  rw [boltzmannPMF, PMF.ofFintype_apply]

/-- Every spin configuration receives strictly positive probability under `boltzmannPMF`. -/
theorem boltzmannPMF_pos (I : IsingInstance n) (T : ℝ) (s : SpinConfig n) :
    0 < I.boltzmannPMF T s := by
  rw [I.boltzmannPMF_apply]
  exact ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (I.partitionFunction_pos T))

/-- Ratio of Boltzmann weights between two spin configurations (`paper.md:66`):
`π_T(s') / π_T(s) = exp(-(E(s') - E(s)) / T)`. -/
theorem boltzmannPMF_div (I : IsingInstance n) (T : ℝ) (s' s : SpinConfig n) :
    I.boltzmannPMF T s' / I.boltzmannPMF T s =
      ENNReal.ofReal (Real.exp (-(I.energy s' - I.energy s) / T)) := by
  rw [I.boltzmannPMF_apply, I.boltzmannPMF_apply]
  have hZ : 0 < I.partitionFunction T := I.partitionFunction_pos T
  have hden : 0 < Real.exp (-I.energy s / T) / I.partitionFunction T :=
    div_pos (Real.exp_pos _) hZ
  rw [← ENNReal.ofReal_div_of_pos hden, div_div_div_cancel_right₀ (ne_of_gt hZ),
    ← Real.exp_sub]
  congr 2
  ring

end IsingInstance

/-! ### SA (Single-Spin-Flip) and SAM (Multiple-Spin-Flip) Proposal Kernels -/

/-- The baseline SA proposal kernel (`paper.md:62`): choose one of the `n` spins uniformly at
random and flip its sign. -/
noncomputable def saProposal (n : ℕ) (hn : 0 < n) : MarkovChain (SpinConfig n) where
  step s :=
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (Cslib.Probability.PMF.uniformOfFintype (Fin n)).map (flipSpin s)

/-- Exact transition probability of `saProposal`: `1 / n` if `hammingDist s s' = 1`, else `0`. -/
theorem saProposal_apply (n : ℕ) (hn : 0 < n) (s s' : SpinConfig n) :
    saProposal n hn s s' = if hammingDist s s' = 1 then (n : ℝ≥0∞)⁻¹ else 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  change ((Cslib.Probability.PMF.uniformOfFintype (Fin n)).map (flipSpin s)) s' = _
  rw [PMF.map_apply]
  by_cases hd : hammingDist s s' = 1
  · rw [ite_eq_left hd]
    have hcard : (Finset.univ.filter fun i : Fin n ↦ s i ≠ s' i).card = 1 := hd
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
    have hflip : flipSpin s i = s' := by
      rw [← flipSpinSet_singleton, ← hi]
      exact flipSpinSet_filter_ne s s'
    rw [tsum_eq_single i]
    · simp [hflip]
    · intro j hj
      have hne : s' ≠ flipSpin s j := by
        intro heq
        exact hj (flipSpin_injective s (heq.symm.trans hflip.symm))
      simp [hne]
  · rw [ite_eq_right hd]
    rw [tsum_eq_zero_iff]
    intro i
    have hne : s' ≠ flipSpin s i := by
      intro heq
      apply hd
      rw [heq, hammingDist_comm, hammingDist_flipSpin]
    simp [hne]

/-- The single-spin-flip proposal kernel `saProposal` is symmetric. -/
theorem saProposal_symm (n : ℕ) (hn : 0 < n) (s s' : SpinConfig n) :
    saProposal n hn s s' = saProposal n hn s' s := by
  rw [saProposal_apply, saProposal_apply, hammingDist_comm]

/-- `saProposal` assigns probability `0` to proposing the current state unchanged. -/
@[simp]
theorem saProposal_self (n : ℕ) (hn : 0 < n) (s : SpinConfig n) :
    saProposal n hn s s = 0 := by
  rw [saProposal_apply, hammingDist_self]
  simp

private lemma nonempty_Icc_one (n : ℕ) (hn : 0 < n) : (Finset.Icc 1 n).Nonempty :=
  ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩

/-- The SAM proposal kernel (`paper.md:70`): choose a flip count `k` uniformly from `{1, ..., n}`,
then choose a `k`-element subset of spins uniformly at random and flip all of them. -/
noncomputable def samProposal (n : ℕ) (hn : 0 < n) : MarkovChain (SpinConfig n) where
  step s :=
    (Cslib.Probability.PMF.uniformOfFinset (Finset.Icc 1 n) (nonempty_Icc_one n hn)).bind fun k ↦
      if hk : k ≤ n then
        (Cslib.Probability.PMF.uniformOfFinset
          ((Finset.univ : Finset (Fin n)).powersetCard k)
          (Finset.powersetCard_nonempty.mpr (by simpa using hk))).map (fun A ↦ flipSpinSet A s)
      else PMF.pure s

/-- Exact transition probability of `samProposal`: `0` on the diagonal, and
`1 / (n * choose n (hammingDist s s'))` for `s' ≠ s`. -/
theorem samProposal_apply (n : ℕ) (hn : 0 < n) (s s' : SpinConfig n) :
    samProposal n hn s s' =
      if s' = s then 0 else ((n : ℝ≥0∞) * (n.choose (hammingDist s s') : ℝ≥0∞))⁻¹ := by
  classical
  change ((Cslib.Probability.PMF.uniformOfFinset (Finset.Icc 1 n) (nonempty_Icc_one n hn)).bind _)
    s' = _
  rw [PMF.bind_apply]
  set A₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ s i ≠ s' i
  have hA₀_card : A₀.card = hammingDist s s' := rfl
  have hinner : ∀ k : ℕ, (hk : k ≤ n) →
      ((Cslib.Probability.PMF.uniformOfFinset
        ((Finset.univ : Finset (Fin n)).powersetCard k)
        (Finset.powersetCard_nonempty.mpr (by simpa using hk))).map
        (fun A ↦ flipSpinSet A s)) s' =
      if hammingDist s s' = k then (n.choose k : ℝ≥0∞)⁻¹ else 0 := by
    intro k hk
    rw [PMF.map_apply]
    by_cases hdk : hammingDist s s' = k
    · rw [ite_eq_left hdk, tsum_eq_single A₀]
      · have hmem : A₀ ∈ (Finset.univ : Finset (Fin n)).powersetCard k := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, hA₀_card.trans hdk⟩
        have hflip : flipSpinSet A₀ s = s' := flipSpinSet_filter_ne s s'
        rw [ite_eq_left hflip.symm, Cslib.Probability.PMF.uniformOfFinset_apply, ite_eq_left hmem,
          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      · intro A hA
        have hne : s' ≠ flipSpinSet A s := by
          intro heq
          exact hA ((flipSpinSet_eq_iff A s s').mp heq.symm)
        simp [hne]
    · rw [ite_eq_right hdk, tsum_eq_zero_iff]
      intro A
      by_cases hEq : s' = flipSpinSet A s
      · have hAA₀ : A = A₀ := (flipSpinSet_eq_iff A s s').mp hEq.symm
        rw [ite_eq_left hEq, Cslib.Probability.PMF.uniformOfFinset_apply]
        have hnotmem : A ∉ (Finset.univ : Finset (Fin n)).powersetCard k := by
          rw [Finset.mem_powersetCard, hAA₀, hA₀_card]
          intro h
          exact hdk h.2
        exact ite_eq_right hnotmem
      · simp [hEq]
  by_cases hEq : s' = s
  · rw [ite_eq_left hEq, tsum_eq_zero_iff]
    intro k
    rw [Cslib.Probability.PMF.uniformOfFinset_apply]
    by_cases hk : k ∈ Finset.Icc 1 n
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [ite_eq_left hk, dite_eq_left hkn, hinner k hkn, hEq, hammingDist_self,
        ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_right hk, zero_mul]
  · rw [ite_eq_right hEq]
    set d : ℕ := hammingDist s s'
    have hd1 : 1 ≤ d := hammingDist_pos.mpr (Ne.symm hEq)
    have hdn : d ≤ n := by
      calc
        d = A₀.card := hA₀_card.symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ A₀
        _ = n := by simp
    have hd_mem : d ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hd1, hdn⟩
    rw [tsum_eq_single d]
    · rw [Cslib.Probability.PMF.uniformOfFinset_apply, ite_eq_left hd_mem, dite_eq_left hdn,
        hinner d hdn, ite_eq_left rfl]
      have hIcc : (Finset.Icc 1 n).card = n := by simp [Nat.card_Icc]
      rw [hIcc, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
        (Or.inl (ENNReal.natCast_ne_top n))]
    · intro k hk
      rw [Cslib.Probability.PMF.uniformOfFinset_apply]
      by_cases hmem : k ∈ Finset.Icc 1 n
      · have hkn : k ≤ n := (Finset.mem_Icc.mp hmem).2
        rw [ite_eq_left hmem, dite_eq_left hkn, hinner k hkn, ite_eq_right (Ne.symm hk), mul_zero]
      · rw [ite_eq_right hmem, zero_mul]

/-- The multiple-spin-flip proposal kernel `samProposal` is symmetric. -/
theorem samProposal_symm (n : ℕ) (hn : 0 < n) (s s' : SpinConfig n) :
    samProposal n hn s s' = samProposal n hn s' s := by
  rw [samProposal_apply, samProposal_apply, hammingDist_comm]
  by_cases h : s' = s
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- `samProposal` assigns probability `0` to proposing the current state unchanged. -/
@[simp]
theorem samProposal_self (n : ℕ) (hn : 0 < n) (s : SpinConfig n) :
    samProposal n hn s s = 0 := by
  rw [samProposal_apply, ite_eq_left rfl]

/-- `samProposal` assigns strictly positive probability to every distinct configuration `s' ≠ s`
in a single step (`paper.md:37, 70`). -/
theorem samProposal_pos_of_ne (n : ℕ) (hn : 0 < n) {s s' : SpinConfig n} (hne : s' ≠ s) :
    0 < samProposal n hn s s' := by
  rw [samProposal_apply, ite_eq_right hne, ENNReal.inv_pos]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.natCast_ne_top _)

/-- For a single-spin system (`n = 1`), `samProposal` coincides with `saProposal`. -/
theorem samProposal_one_eq_saProposal :
    samProposal 1 Nat.one_pos = saProposal 1 Nat.one_pos := by
  ext s s'
  rw [samProposal_apply, saProposal_apply]
  by_cases hEq : s' = s
  · subst hEq; simp
  · have hd1 : 1 ≤ hammingDist s s' := hammingDist_pos.mpr (Ne.symm hEq)
    have hd_le : hammingDist s s' ≤ 1 := by
      have := hammingDist_le_card_fintype (x := s) (y := s')
      simpa using this
    have hd : hammingDist s s' = 1 := le_antisymm hd_le hd1
    simp [hEq, hd]

/-! ### Fixed-Temperature SA, SAM, and SAQ Metropolis Chains -/

/-- Fixed-temperature SA transition kernel at temperature `T` (`paper.md:62–69`), constructed as
the `Cslib` Metropolis chain for `saProposal` and `I.boltzmannPMF T`. -/
noncomputable def saStep {n : ℕ} (I : IsingInstance n) (hn : 0 < n) (T : ℝ) :
    MarkovChain (SpinConfig n) :=
  metropolis (saProposal n hn) (I.boltzmannPMF T)

/-- Fixed-temperature SAM transition kernel at temperature `T` (`paper.md:70`), constructed as
the `Cslib` Metropolis chain for `samProposal` and `I.boltzmannPMF T`. -/
noncomputable def samStep {n : ℕ} (I : IsingInstance n) (hn : 0 < n) (T : ℝ) :
    MarkovChain (SpinConfig n) :=
  metropolis (samProposal n hn) (I.boltzmannPMF T)

/-- Shared off-diagonal formula for any symmetric proposal under Boltzmann Metropolis acceptance. -/
private theorem metropolis_symm_boltzmann_apply_of_ne {n : ℕ} (I : IsingInstance n)
    (Ψ : MarkovChain (SpinConfig n)) (hΨ : ∀ x y, Ψ x y = Ψ y x) {T : ℝ} (hT : 0 < T)
    {s s' : SpinConfig n} (hne : s ≠ s') :
    metropolis Ψ (I.boltzmannPMF T) s s' =
      Ψ s s' * ENNReal.ofReal (boltzmannAcceptProb I s' s T) := by
  rw [metropolis_apply_of_ne Ψ (I.boltzmannPMF T) hne]
  rcases eq_or_ne (Ψ s s') 0 with h0 | hpos
  · simp [h0]
  · rw [metropolisRatio_of_symm Ψ (I.boltzmannPMF T) (hΨ s s') hpos, I.boltzmannPMF_div,
      boltzmannAcceptProb_eq_min I s' s hT]
    congr 1
    set r : ℝ := Real.exp (-(I.energy s' - I.energy s) / T)
    rcases le_total 1 r with h1r | hr1
    · rw [min_eq_left h1r, ENNReal.ofReal_one,
        min_eq_right (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1r)]
    · rw [min_eq_right hr1,
        min_eq_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr1)]

/-- Off-diagonal transition probability of `saStep` matches Eq. (3) (`paper.md:62–68`). -/
theorem saStep_apply_of_ne {n : ℕ} (I : IsingInstance n) (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {s s' : SpinConfig n} (hne : s ≠ s') :
    saStep I hn T s s' = saProposal n hn s s' * ENNReal.ofReal (boltzmannAcceptProb I s' s T) :=
  metropolis_symm_boltzmann_apply_of_ne I (saProposal n hn) (saProposal_symm n hn) hT hne

/-- Off-diagonal transition probability of `samStep` matches Eq. (3) (`paper.md:62–70`). -/
theorem samStep_apply_of_ne {n : ℕ} (I : IsingInstance n) (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {s s' : SpinConfig n} (hne : s ≠ s') :
    samStep I hn T s s' = samProposal n hn s s' * ENNReal.ofReal (boltzmannAcceptProb I s' s T) :=
  metropolis_symm_boltzmann_apply_of_ne I (samProposal n hn) (samProposal_symm n hn) hT hne

/-- `saStep` satisfies detailed balance with respect to `I.boltzmannPMF T`. -/
theorem isReversible_saStep {n : ℕ} (I : IsingInstance n) (hn : 0 < n) (T : ℝ) :
    (saStep I hn T).IsReversible (I.boltzmannPMF T) :=
  isReversible_metropolis (saProposal n hn) (I.boltzmannPMF T)

/-- `I.boltzmannPMF T` is stationary for `saStep`. -/
theorem isStationary_saStep {n : ℕ} (I : IsingInstance n) (hn : 0 < n) (T : ℝ) :
    (saStep I hn T).IsStationary (I.boltzmannPMF T) :=
  isStationary_metropolis (saProposal n hn) (I.boltzmannPMF T)

/-- `samStep` satisfies detailed balance with respect to `I.boltzmannPMF T`. -/
theorem isReversible_samStep {n : ℕ} (I : IsingInstance n) (hn : 0 < n) (T : ℝ) :
    (samStep I hn T).IsReversible (I.boltzmannPMF T) :=
  isReversible_metropolis (samProposal n hn) (I.boltzmannPMF T)

/-- `I.boltzmannPMF T` is stationary for `samStep`. -/
theorem isStationary_samStep {n : ℕ} (I : IsingInstance n) (hn : 0 < n) (T : ℝ) :
    (samStep I hn T).IsStationary (I.boltzmannPMF T) :=
  isStationary_metropolis (samProposal n hn) (I.boltzmannPMF T)

/-- Fixed-temperature SAQ transition kernel (Eq. (4), `paper.md:141–155`): propose via
`samProposal`, then accept with probability `quantumAcceptProb I s' s T`. -/
noncomputable def saqStep {n : ℕ} (I : IsingInstance n) (hn : 0 < n) (T : ℝ) :
    MarkovChain (SpinConfig n) where
  step s :=
    (samProposal n hn s).bind fun s' ↦
      (acceptCoin (ENNReal.ofReal (quantumAcceptProb I s' s T))).map
        fun b ↦ if b then s' else s

/-- Off-diagonal transition probability of `saqStep` matches Eq. (4) (`paper.md:144, 155`). -/
theorem saqStep_apply_of_ne {n : ℕ} (I : IsingInstance n) (hn : 0 < n) (T : ℝ)
    {s s' : SpinConfig n} (hne : s ≠ s') :
    saqStep I hn T s s' =
      samProposal n hn s s' * ENNReal.ofReal (quantumAcceptProb I s' s T) := by
  change ((samProposal n hn s).bind _) s' = _
  rw [PMF.bind_apply, tsum_eq_single s']
  · congr 1
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    have hle : ENNReal.ofReal (quantumAcceptProb I s' s T) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (quantumAcceptProb_mem_Ioc I s' s T).2
    simp [Ne.symm hne, min_eq_left hle]
  · intro z hz
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [Ne.symm hne, Ne.symm hz]

/-! ### Time-Inhomogeneous `K`-Step Annealing Chains (`paper.md:56–70, 155`) -/

/-- Time-inhomogeneous `K`-step annealing Markov chain composing `step (schedule 1) * ... *
step (schedule K)` (`paper.md:56–70`). -/
noncomputable def annealingChain {n : ℕ} (step : ℝ → MarkovChain (SpinConfig n))
    (schedule : ℕ → ℝ) : ℕ → MarkovChain (SpinConfig n)
  | 0 => 1
  | k + 1 => annealingChain step schedule k * step (schedule (k + 1))

/-- Base step of `annealingChain`: `0` steps is the identity kernel. -/
@[simp]
theorem annealingChain_zero {n : ℕ} (step : ℝ → MarkovChain (SpinConfig n))
    (schedule : ℕ → ℝ) : annealingChain step schedule 0 = 1 := by
  rfl

/-- Step recurrence of `annealingChain`. -/
@[simp]
theorem annealingChain_succ {n : ℕ} (step : ℝ → MarkovChain (SpinConfig n))
    (schedule : ℕ → ℝ) (k : ℕ) :
    annealingChain step schedule (k + 1) =
      annealingChain step schedule k * step (schedule (k + 1)) := by
  rfl

/-- The `K`-step baseline SA algorithm under `T(k) = T_0 / k` (`paper.md:56–69`). -/
noncomputable def saAnnealing {n : ℕ} (I : IsingInstance n) (hn : 0 < n) (K : ℕ) :
    MarkovChain (SpinConfig n) :=
  annealingChain (saStep I hn) (fastSchedule I.initialTemp) K

/-- The `K`-step SAM algorithm under `T(k) = T_0 / k` (`paper.md:70`). -/
noncomputable def samAnnealing {n : ℕ} (I : IsingInstance n) (hn : 0 < n) (K : ℕ) :
    MarkovChain (SpinConfig n) :=
  annealingChain (samStep I hn) (fastSchedule I.initialTemp) K

/-- The `K`-step SAQ algorithm under `T(k) = T_0 / k` (`paper.md:155`). -/
noncomputable def saqAnnealing {n : ℕ} (I : IsingInstance n) (hn : 0 < n) (K : ℕ) :
    MarkovChain (SpinConfig n) :=
  annealingChain (saqStep I hn) (fastSchedule I.initialTemp) K

/-! ### Exact State-Space Traversal via Single-Spin Flips (`paper.md:76`) -/

/-- Any evaluation sequence of length `K < 2^n` cannot visit every configuration in
`SpinConfig n` (`paper.md:76`). -/
theorem not_surjective_of_lt_two_pow {n K : ℕ} (hK : K < 2 ^ n)
    (f : Fin K → SpinConfig n) : ¬ Function.Surjective f := by
  intro hsurj
  have hle := Fintype.card_le_of_surjective f hsurj
  rw [Fintype.card_fin, card_spinConfig] at hle
  omega

/-- Helper bound for the reflected upper half of a Gray code. -/
private lemma grayCode_reflect_lt {n k : ℕ} (hk : ¬ k < 2 ^ n) (hklt : k < 2 ^ (n + 1)) :
    2 ^ (n + 1) - 1 - k < 2 ^ n := by
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  omega

/-- Binary reflected Gray code listing all `2^n` configurations of `SpinConfig n` so that
consecutive states differ by a single spin flip (`paper.md:76`). -/
def grayCodeSpin : (n : ℕ) → Fin (2 ^ n) → SpinConfig n
  | 0, _ => Fin.elim0
  | n + 1, k =>
    if hk : (k : ℕ) < 2 ^ n then
      Fin.cons (α := fun _ ↦ ℤˣ) (-1) (grayCodeSpin n ⟨k, hk⟩)
    else
      Fin.cons (α := fun _ ↦ ℤˣ) 1 (grayCodeSpin n ⟨2 ^ (n + 1) - 1 - k,
        grayCode_reflect_lt hk k.isLt⟩)

/-- `grayCodeSpin n` is injective for every `n : ℕ`. -/
theorem grayCodeSpin_injective (n : ℕ) : Function.Injective (grayCodeSpin n) := by
  induction n with
  | zero =>
    intro a b _
    have ha := a.isLt
    have hb := b.isLt
    exact Fin.ext (by simp only [pow_zero] at ha hb; omega)
  | succ m ih =>
    intro a b hab
    unfold grayCodeSpin at hab
    by_cases ha : (a : ℕ) < 2 ^ m <;> by_cases hb : (b : ℕ) < 2 ^ m
    · rw [dite_eq_left ha, dite_eq_left hb] at hab
      have htail : grayCodeSpin m ⟨a, ha⟩ = grayCodeSpin m ⟨b, hb⟩ := by
        funext i
        simpa using congrFun hab i.succ
      have heq := congrArg Fin.val (ih htail)
      exact Fin.ext heq
    · rw [dite_eq_left ha, dite_eq_right hb] at hab
      have h0 := congrFun hab 0
      simp only [Fin.cons_zero] at h0
      exact absurd h0 (neg_spin_ne_self 1)
    · rw [dite_eq_right ha, dite_eq_left hb] at hab
      have h0 := congrFun hab 0
      simp only [Fin.cons_zero] at h0
      exact absurd h0.symm (neg_spin_ne_self 1)
    · rw [dite_eq_right ha, dite_eq_right hb] at hab
      have htail :
          grayCodeSpin m ⟨2 ^ (m + 1) - 1 - a, grayCode_reflect_lt ha a.isLt⟩ =
          grayCodeSpin m ⟨2 ^ (m + 1) - 1 - b, grayCode_reflect_lt hb b.isLt⟩ := by
        funext i
        simpa using congrFun hab i.succ
      have heq : 2 ^ (m + 1) - 1 - (a : ℕ) = 2 ^ (m + 1) - 1 - (b : ℕ) :=
        congrArg Fin.val (ih htail)
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      exact Fin.ext (by omega)

/-- `grayCodeSpin n` is bijective onto `SpinConfig n`. -/
theorem grayCodeSpin_bijective (n : ℕ) : Function.Bijective (grayCodeSpin n) :=
  (Fintype.bijective_iff_injective_and_card (grayCodeSpin n)).mpr
    ⟨grayCodeSpin_injective n, by rw [Fintype.card_fin, card_spinConfig]⟩

/-- Helper: `hammingDist` on `Fin.cons` splits into head disagreement plus tail distance. -/
private theorem hammingDist_cons {m : ℕ} (a b : ℤˣ) (u v : SpinConfig m) :
    hammingDist (Fin.cons (α := fun _ ↦ ℤˣ) a u) (Fin.cons (α := fun _ ↦ ℤˣ) b v) =
      (if a = b then 0 else 1) + hammingDist u v := by
  simp only [hammingDist]
  rw [Fin.card_filter_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  by_cases hab : a = b <;> simp [hab, Nat.add_comm]

/-- Consecutive entries of `grayCodeSpin n` differ by exactly one spin flip (`paper.md:76`). -/
theorem hammingDist_grayCodeSpin_succ (n : ℕ) (k : ℕ) (hk : k + 1 < 2 ^ n) :
    hammingDist (grayCodeSpin n ⟨k, by omega⟩) (grayCodeSpin n ⟨k + 1, hk⟩) = 1 := by
  induction n generalizing k with
  | zero => simp at hk
  | succ m ih =>
    unfold grayCodeSpin
    by_cases h1 : k + 1 < 2 ^ m
    · have h0 : k < 2 ^ m := by omega
      rw [dite_eq_left h0, dite_eq_left h1, hammingDist_cons, ite_eq_left rfl, zero_add]
      exact ih k h1
    · by_cases h0 : k < 2 ^ m
      · have hk1_eq : 2 ^ (m + 1) - 1 - (k + 1) = k := by
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
          omega
        rw [dite_eq_left h0, dite_eq_right h1, hammingDist_cons]
        have hne : (-1 : ℤˣ) ≠ 1 := neg_spin_ne_self 1
        rw [ite_eq_right hne]
        have hidx : (⟨2 ^ (m + 1) - 1 - (k + 1),
            grayCode_reflect_lt h1 hk⟩ : Fin (2 ^ m)) = ⟨k, h0⟩ :=
          Fin.ext hk1_eq
        rw [hidx, hammingDist_self]
      · rw [dite_eq_right h0, dite_eq_right h1, hammingDist_cons, ite_eq_left rfl, zero_add]
        set r : ℕ := 2 ^ (m + 1) - 1 - (k + 1)
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have hr : r + 1 < 2 ^ m := by omega
        have hr_eq : 2 ^ (m + 1) - 1 - k = r + 1 := by omega
        have hidx : (⟨2 ^ (m + 1) - 1 - k,
            grayCode_reflect_lt h0 (by omega)⟩ : Fin (2 ^ m)) = ⟨r + 1, hr⟩ :=
          Fin.ext hr_eq
        rw [hidx, hammingDist_comm]
        exact ih r hr

/-- Existence of a single-spin-flip Hamiltonian traversal visiting all `N = 2^n` spin
configurations in `N` evaluations (`paper.md:76`). -/
theorem exists_singleFlip_traversal (n : ℕ) :
    ∃ f : Fin (2 ^ n) ≃ SpinConfig n,
      ∀ k : ℕ, (hk : k + 1 < 2 ^ n) →
        hammingDist (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩) = 1 :=
  ⟨Equiv.ofBijective (grayCodeSpin n) (grayCodeSpin_bijective n),
    fun k hk ↦ hammingDist_grayCodeSpin_succ n k hk⟩

end Papers.arxiv_2104_14502
