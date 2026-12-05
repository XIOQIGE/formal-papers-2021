module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen E. Allahverdyan, David Petrosyan,
   "Dissipative search of an unstructured database", arXiv:2106.02703,
   https://arxiv.org/abs/2106.02703, DOI: https://doi.org/10.1103/PhysRevA.105.032447. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2106_02703.SpectrumAndMasterEq

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic Spectrum: Explicit Glauber Rates, Uniform Exit-Rate Bounds, and Error Asymptotics

Formalizes the logarithmic auxiliary spectrum `η_k = a ln k`, `ε = -b ln N` (`b > a > 0`) in
Section 2 (lines 239–258, 329) and Appendix C (Eqs. 659–664, 674–679, 688–693, 700–705) of
A. E. Allahverdyan and D. Petrosyan, *Dissipative search of an unstructured database*,
arXiv:2106.02703.

## Main results

* `logSpectrum_satisfies_cond`: Eq. `eq:H1spcetcond` holds with minimal gap `Δ_N = (b - a) ln N`.
* `glauberRate_log_ell_zero_ground`, `glauberRate_log_ell_zero_excited`:
  explicit Glauber rates and detailed-balance ratios for target `ℓ = 1`
  (0-indexed `0`; App. C Eqs. 659–664).
* `glauberRate_log_ell_last_ground`, `glauberRate_log_ell_last_excited`:
  explicit Glauber rates and detailed-balance ratios for worst-case target `ℓ = N`
  (0-indexed `N - 1`; App. C Eqs. 688–693).
* `exitRate_log_uniform_bound` and `exitRate_log_unsorted_uniform_bound`: uniform `O(1)` exit-rate
  bound `γ_k ≤ v (1 + (a β)⁻¹)` independent of `N`, `k`, `ℓ`, and `b` (Eq. `eq:cri`, App. C).
* `errorProb_log_supercritical_bound`, `errorProb_log_tendsto_zero_iff`: sharp ground-state
  dominance threshold `P_err → 0 ↔ max(1, a β) < b β` and `O(N^{-(b-a)β})` error decay for
  `a β > 1`.
* `not_line329_error_exponent`: counterexample to the `a → 0` exponent `N^{-(b-1)β}` in
  `main.tex:329` (the exact exponent is `N^{-(b β - 1)}`).
-/

public section

namespace Papers.arxiv_2106_02703

open scoped BigOperators
open Filter MeasureTheory Topology

section LogSpectrumCondition

/-- The logarithmic spectrum `η_k = a ln(k + 1)` with `ε = -b ln N` (`0 < a < b`, `N ≥ 2`)
satisfies Eq. `eq:H1spcetcond` with exact minimal gap `Δ_N = (b - a) ln N > 0`. -/
theorem logSpectrum_satisfies_cond {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    Finset.univ.sup' Finset.univ_nonempty (logAuxSpectrum (N := N) a) = a * Real.log (N : ℝ) ∧
      Finset.univ.inf' Finset.univ_nonempty (logAuxSpectrum (N := N) a) = 0 ∧
      Finset.univ.sup' Finset.univ_nonempty (logAuxSpectrum (N := N) a) -
        Finset.univ.inf' Finset.univ_nonempty (logAuxSpectrum (N := N) a) <
          |logTargetShift N b| ∧
      Finset.univ.inf' Finset.univ_nonempty (logAuxSpectrum (N := N) a) -
        (Finset.univ.sup' Finset.univ_nonempty (logAuxSpectrum (N := N) a) +
          logTargetShift N b) = (b - a) * Real.log (N : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsup : Finset.univ.sup' Finset.univ_nonempty (logAuxSpectrum (N := N) a) =
      a * Real.log (N : ℝ) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ ↦ ?_
      rw [logAuxSpectrum_apply]
      have hle : (k.val + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hle) ha.le
    · have hmem : (⟨N - 1, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
      have hle := Finset.le_sup' (logAuxSpectrum (N := N) a) hmem
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
      rw [logAuxSpectrum_apply] at hle
      simpa only [hcast] using hle
  have hinf : Finset.univ.inf' Finset.univ_nonempty (logAuxSpectrum (N := N) a) = 0 := by
    apply le_antisymm
    · have hle := Finset.inf'_le (logAuxSpectrum (N := N) a)
        (Finset.mem_univ (⟨0, by omega⟩ : Fin N))
      rw [logAuxSpectrum_apply] at hle
      simpa only [Fin.val_mk, Nat.cast_zero, zero_add, Real.log_one, mul_zero] using hle
    · refine Finset.le_inf' _ _ fun k _ ↦ ?_
      rw [logAuxSpectrum_apply]
      exact mul_nonneg ha.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k.val + 1 by omega)))
  have habs : |logTargetShift N b| = b * Real.log (N : ℝ) := by
    rw [logTargetShift_eq, abs_neg, abs_of_pos (mul_pos (lt_trans ha hab) hlogN)]
  refine ⟨hsup, hinf, ?_, ?_⟩
  · rw [hsup, hinf, habs, sub_zero]
    exact mul_lt_mul_of_pos_right hab hlogN
  · rw [hsup, hinf, logTargetShift_eq]; ring

end LogSpectrumCondition

section ExplicitGlauberLogRates

private lemma exp_rpow_log {x p : ℝ} (hx : 0 < x) :
    Real.exp (p * Real.log x) = x ^ p := by
  rw [Real.rpow_def_of_pos hx, mul_comm]

/-- Explicit Glauber rates and detailed-balance ratio between the ground state and excited level
`l` (`l.val ≥ 1`, 1-based `l + 1 > 1`) for target `ℓ = 0` (1-based `ℓ = 1`; App. C Eqs. 659–661). -/
theorem glauberRate_log_ell_zero_ground {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hv : 0 < v) {l : Fin N} (hl : 1 ≤ l.val) :
    let ε := sortedLogEnergies a b ⟨0, by omega⟩
    let L : ℝ := (l.val + 1 : ℝ)
    glauberRate ε β v ⟨0, by omega⟩ l =
        v / (L * (1 + L ^ (-(a * β)) * (N : ℝ) ^ (-(b * β)))) ∧
      glauberRate ε β v l ⟨0, by omega⟩ =
        v / (L * (1 + L ^ (a * β) * (N : ℝ) ^ (b * β))) ∧
      glauberRate ε β v ⟨0, by omega⟩ l / glauberRate ε β v l ⟨0, by omega⟩ =
        L ^ (a * β) * (N : ℝ) ^ (b * β) := by
  intro ε L
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < L := by positivity
  have hne : (⟨0, by omega⟩ : Fin N) ≠ l := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hrc0 : rankCount ε ⟨0, by omega⟩ = 1 := by
    rw [rankCount_sortedLogEnergies hN ha hab]
  have hrcl : rankCount ε l = l.val + 1 :=
    rankCount_sortedLogEnergies hN ha hab ⟨0, by omega⟩ l
  have hmax0l : max (rankCount ε ⟨0, by omega⟩ : ℝ) (rankCount ε l : ℝ) = L := by
    rw [hrc0, hrcl]; push_cast
    exact max_eq_right (by linarith [show (0 : ℝ) ≤ (l.val : ℝ) by positivity])
  have hmaxl0 : max (rankCount ε l : ℝ) (rankCount ε ⟨0, by omega⟩ : ℝ) = L := by
    rw [max_comm, hmax0l]
  have hε0 : ε ⟨0, by omega⟩ = -(b * Real.log (N : ℝ)) := by
    simp [ε, sortedLogEnergies_zero (by omega : 0 < N)]
  have harg : sortedLogArg ⟨0, by omega⟩ l = l.val + 1 := by
    rw [sortedLogArg_eq]; simp [show ¬ l.val ≤ 0 by omega]
  have hεl : ε l = a * Real.log L := by
    rw [show ε l = sortedLogEnergies a b ⟨0, by omega⟩ l from rfl,
      sortedLogEnergies_of_ne_zero _ _ _ _ (by omega : l.val ≠ 0), harg]
    simp [L]
  have hexp_down : Real.exp (-(β * ε l) + β * ε ⟨0, by omega⟩) =
      L ^ (-(a * β)) * (N : ℝ) ^ (-(b * β)) := by
    rw [hε0, hεl, show -(β * (a * Real.log L)) + β * -(b * Real.log (N : ℝ)) =
      (-(a * β)) * Real.log L + (-(b * β)) * Real.log (N : ℝ) by ring,
      Real.exp_add, exp_rpow_log hLpos, exp_rpow_log hNpos]
  have hexp_up : Real.exp (-(β * ε ⟨0, by omega⟩) + β * ε l) =
      L ^ (a * β) * (N : ℝ) ^ (b * β) := by
    rw [hε0, hεl, show -(β * -(b * Real.log (N : ℝ))) + β * (a * Real.log L) =
      (a * β) * Real.log L + (b * β) * Real.log (N : ℝ) by ring,
      Real.exp_add, exp_rpow_log hLpos, exp_rpow_log hNpos]
  have hv1 : glauberRate ε β v ⟨0, by omega⟩ l =
      v / (L * (1 + L ^ (-(a * β)) * (N : ℝ) ^ (-(b * β)))) := by
    rw [glauberRate_apply_ne _ _ _ hne, hmax0l, hexp_down, div_mul_eq_div_div,
      div_eq_mul_inv (v / L)]
  have hv2 : glauberRate ε β v l ⟨0, by omega⟩ =
      v / (L * (1 + L ^ (a * β) * (N : ℝ) ^ (b * β))) := by
    rw [glauberRate_apply_ne _ _ _ (Ne.symm hne), hmaxl0, hexp_up, div_mul_eq_div_div,
      div_eq_mul_inv (v / L)]
  refine ⟨hv1, hv2, ?_⟩
  rw [hv1, hv2]
  have h1 : 0 < 1 + L ^ (-(a * β)) * (N : ℝ) ^ (-(b * β)) := by positivity
  have h2 : 0 < 1 + L ^ (a * β) * (N : ℝ) ^ (b * β) := by positivity
  have hinv : L ^ (-(a * β)) * (N : ℝ) ^ (-(b * β)) = (L ^ (a * β) * (N : ℝ) ^ (b * β))⁻¹ := by
    rw [Real.rpow_neg hLpos.le, Real.rpow_neg hNpos.le, mul_inv]
  rw [hinv]
  have hp : 0 < L ^ (a * β) * (N : ℝ) ^ (b * β) := by positivity
  field_simp [hv.ne', hLpos.ne', h1.ne', h2.ne', hp.ne']
  ring

/-- Explicit Glauber rates and detailed-balance ratio between excited levels `1 ≤ k < l` for
target `ℓ = 0` (1-based `ℓ = 1`; App. C Eqs. 662–664). -/
theorem glauberRate_log_ell_zero_excited {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hv : 0 < v) {k l : Fin N} (hk : 1 ≤ k.val) (hkl : k < l) :
    let ε := sortedLogEnergies a b ⟨0, by omega⟩
    let K : ℝ := (k.val + 1 : ℝ)
    let L : ℝ := (l.val + 1 : ℝ)
    glauberRate ε β v k l = v / (L * (1 + (K / L) ^ (a * β))) ∧
      glauberRate ε β v l k = v / (L * (1 + (L / K) ^ (a * β))) ∧
      glauberRate ε β v k l / glauberRate ε β v l k = (K / L) ^ (-(a * β)) := by
  intro ε K L
  have hKpos : 0 < K := by positivity
  have hLpos : 0 < L := by positivity
  have hne : k ≠ l := ne_of_lt hkl
  have hrck : rankCount ε k = k.val + 1 := rankCount_sortedLogEnergies hN ha hab _ k
  have hrcl : rankCount ε l = l.val + 1 := rankCount_sortedLogEnergies hN ha hab _ l
  have hmaxkl : max (rankCount ε k : ℝ) (rankCount ε l : ℝ) = L := by
    rw [hrck, hrcl]; push_cast
    exact max_eq_right (by have : (k.val : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast le_of_lt hkl
                           linarith : K ≤ L)
  have hmaxlk : max (rankCount ε l : ℝ) (rankCount ε k : ℝ) = L := by
    rw [max_comm, hmaxkl]
  have hargk : sortedLogArg ⟨0, by omega⟩ k = k.val + 1 := by
    rw [sortedLogArg_eq]; simp [show ¬ k.val ≤ 0 by omega]
  have hargl : sortedLogArg ⟨0, by omega⟩ l = l.val + 1 := by
    rw [sortedLogArg_eq]; simp [show ¬ l.val ≤ 0 by omega]
  have hεk : ε k = a * Real.log K := by
    rw [show ε k = sortedLogEnergies a b ⟨0, by omega⟩ k from rfl,
      sortedLogEnergies_of_ne_zero _ _ _ _ (by omega : k.val ≠ 0), hargk]; simp [K]
  have hεl : ε l = a * Real.log L := by
    have hl : l.val ≠ 0 := by have : k.val < l.val := hkl; omega
    rw [show ε l = sortedLogEnergies a b ⟨0, by omega⟩ l from rfl,
      sortedLogEnergies_of_ne_zero _ _ _ _ hl, hargl]; simp [L]
  have hexp_down : Real.exp (-(β * ε l) + β * ε k) = (K / L) ^ (a * β) := by
    rw [hεk, hεl, show -(β * (a * Real.log L)) + β * (a * Real.log K) =
      (a * β) * (Real.log K - Real.log L) by ring,
      ← Real.log_div hKpos.ne' hLpos.ne', exp_rpow_log (div_pos hKpos hLpos)]
  have hexp_up : Real.exp (-(β * ε k) + β * ε l) = (L / K) ^ (a * β) := by
    rw [hεk, hεl, show -(β * (a * Real.log K)) + β * (a * Real.log L) =
      (a * β) * (Real.log L - Real.log K) by ring,
      ← Real.log_div hLpos.ne' hKpos.ne', exp_rpow_log (div_pos hLpos hKpos)]
  have hv1 : glauberRate ε β v k l = v / (L * (1 + (K / L) ^ (a * β))) := by
    rw [glauberRate_apply_ne _ _ _ hne, hmaxkl, hexp_down, div_mul_eq_div_div,
      div_eq_mul_inv (v / L)]
  have hv2 : glauberRate ε β v l k = v / (L * (1 + (L / K) ^ (a * β))) := by
    rw [glauberRate_apply_ne _ _ _ (Ne.symm hne), hmaxlk, hexp_up, div_mul_eq_div_div,
      div_eq_mul_inv (v / L)]
  refine ⟨hv1, hv2, ?_⟩
  rw [hv1, hv2]
  have hinv : (L / K) ^ (a * β) = ((K / L) ^ (a * β))⁻¹ := by
    rw [← inv_div K L, Real.inv_rpow (div_nonneg hKpos.le hLpos.le)]
  have hneg : (K / L) ^ (-(a * β)) = ((K / L) ^ (a * β))⁻¹ :=
    Real.rpow_neg (div_nonneg hKpos.le hLpos.le) _
  have h1 : 0 < 1 + (K / L) ^ (a * β) := by positivity
  have h2 : 0 < 1 + (L / K) ^ (a * β) := by positivity
  have hp : 0 < (K / L) ^ (a * β) := by positivity
  rw [hinv, hneg]
  field_simp [hv.ne', hLpos.ne', h1.ne', hp.ne']
  ring

/-- Explicit Glauber rates and detailed-balance ratio between the ground state and excited level
`l` (`l.val ≥ 1`) for worst-case target `ℓ = N - 1` (1-based `ℓ = N`; App. C Eqs. 688–690). -/
theorem glauberRate_log_ell_last_ground {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hv : 0 < v) {l : Fin N} (hl : 1 ≤ l.val) :
    let ℓ : Fin N := ⟨N - 1, by omega⟩
    let ε := sortedLogEnergies a b ℓ
    let L : ℝ := (l.val + 1 : ℝ)
    let Lm1 : ℝ := (l.val : ℝ)
    glauberRate ε β v ⟨0, by omega⟩ l =
        v / (L * (1 + Lm1 ^ (-(a * β)) * (N : ℝ) ^ (-((b - a) * β)))) ∧
      glauberRate ε β v l ⟨0, by omega⟩ =
        v / (L * (1 + Lm1 ^ (a * β) * (N : ℝ) ^ ((b - a) * β))) ∧
      glauberRate ε β v ⟨0, by omega⟩ l / glauberRate ε β v l ⟨0, by omega⟩ =
        Lm1 ^ (a * β) * (N : ℝ) ^ ((b - a) * β) := by
  intro ℓ ε L Lm1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < L := by positivity
  have hLm1pos : 0 < Lm1 := by dsimp only [Lm1]; exact_mod_cast (show 0 < l.val by omega)
  have hne : (⟨0, by omega⟩ : Fin N) ≠ l := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hrc0 : rankCount ε ⟨0, by omega⟩ = 1 := by
    rw [rankCount_sortedLogEnergies hN ha hab]
  have hrcl : rankCount ε l = l.val + 1 := rankCount_sortedLogEnergies hN ha hab ℓ l
  have hmax0l : max (rankCount ε ⟨0, by omega⟩ : ℝ) (rankCount ε l : ℝ) = L := by
    rw [hrc0, hrcl]; push_cast
    exact max_eq_right (by linarith [show (0 : ℝ) ≤ (l.val : ℝ) by positivity])
  have hmaxl0 : max (rankCount ε l : ℝ) (rankCount ε ⟨0, by omega⟩ : ℝ) = L := by
    rw [max_comm, hmax0l]
  have hcastN : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  have hε0 : ε ⟨0, by omega⟩ = (a - b) * Real.log (N : ℝ) := by
    rw [show ε ⟨0, by omega⟩ = sortedLogEnergies a b ℓ ⟨0, by omega⟩ from rfl,
      sortedLogEnergies_zero (by omega : 0 < N)]
    simp only [ℓ, hcastN]; ring
  have harg : sortedLogArg ℓ l = l.val := by
    rw [sortedLogArg_eq]; simp [ℓ, show l.val ≤ N - 1 by omega]
  have hεl : ε l = a * Real.log Lm1 := by
    rw [show ε l = sortedLogEnergies a b ℓ l from rfl,
      sortedLogEnergies_of_ne_zero _ _ _ _ (by omega : l.val ≠ 0), harg]
  have hexp_down : Real.exp (-(β * ε l) + β * ε ⟨0, by omega⟩) =
      Lm1 ^ (-(a * β)) * (N : ℝ) ^ (-((b - a) * β)) := by
    rw [hε0, hεl, show -(β * (a * Real.log Lm1)) + β * ((a - b) * Real.log (N : ℝ)) =
      (-(a * β)) * Real.log Lm1 + (-((b - a) * β)) * Real.log (N : ℝ) by ring,
      Real.exp_add, exp_rpow_log hLm1pos, exp_rpow_log hNpos]
  have hexp_up : Real.exp (-(β * ε ⟨0, by omega⟩) + β * ε l) =
      Lm1 ^ (a * β) * (N : ℝ) ^ ((b - a) * β) := by
    rw [hε0, hεl, show -(β * ((a - b) * Real.log (N : ℝ))) + β * (a * Real.log Lm1) =
      (a * β) * Real.log Lm1 + ((b - a) * β) * Real.log (N : ℝ) by ring,
      Real.exp_add, exp_rpow_log hLm1pos, exp_rpow_log hNpos]
  have hv1 : glauberRate ε β v ⟨0, by omega⟩ l =
      v / (L * (1 + Lm1 ^ (-(a * β)) * (N : ℝ) ^ (-((b - a) * β)))) := by
    rw [glauberRate_apply_ne _ _ _ hne, hmax0l, hexp_down, div_mul_eq_div_div,
      div_eq_mul_inv (v / L)]
  have hv2 : glauberRate ε β v l ⟨0, by omega⟩ =
      v / (L * (1 + Lm1 ^ (a * β) * (N : ℝ) ^ ((b - a) * β))) := by
    rw [glauberRate_apply_ne _ _ _ (Ne.symm hne), hmaxl0, hexp_up, div_mul_eq_div_div,
      div_eq_mul_inv (v / L)]
  refine ⟨hv1, hv2, ?_⟩
  rw [hv1, hv2]
  have h1 : 0 < 1 + Lm1 ^ (-(a * β)) * (N : ℝ) ^ (-((b - a) * β)) := by positivity
  have h2 : 0 < 1 + Lm1 ^ (a * β) * (N : ℝ) ^ ((b - a) * β) := by positivity
  have hinv : Lm1 ^ (-(a * β)) * (N : ℝ) ^ (-((b - a) * β)) =
      (Lm1 ^ (a * β) * (N : ℝ) ^ ((b - a) * β))⁻¹ := by
    rw [Real.rpow_neg hLm1pos.le, Real.rpow_neg hNpos.le, mul_inv]
  rw [hinv]
  have hp : 0 < Lm1 ^ (a * β) * (N : ℝ) ^ ((b - a) * β) := by positivity
  field_simp [hv.ne', hLpos.ne', h1.ne', h2.ne', hp.ne']
  ring

/-- Explicit Glauber rates and detailed-balance ratio between excited levels `1 ≤ k < l` for
worst-case target `ℓ = N - 1` (1-based `ℓ = N`; App. C Eqs. 691–693). -/
theorem glauberRate_log_ell_last_excited {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hv : 0 < v) {k l : Fin N} (hk : 1 ≤ k.val) (hkl : k < l) :
    let ℓ : Fin N := ⟨N - 1, by omega⟩
    let ε := sortedLogEnergies a b ℓ
    let L : ℝ := (l.val + 1 : ℝ)
    glauberRate ε β v k l = v / (L * (1 + ((k.val : ℝ) / (l.val : ℝ)) ^ (a * β))) ∧
      glauberRate ε β v l k = v / (L * (1 + ((l.val : ℝ) / (k.val : ℝ)) ^ (a * β))) ∧
      glauberRate ε β v k l / glauberRate ε β v l k =
        ((k.val : ℝ) / (l.val : ℝ)) ^ (-(a * β)) := by
  intro ℓ ε L
  have hKpos : (0 : ℝ) < (k.val : ℝ) := by exact_mod_cast (show 0 < k.val by omega)
  have hLvalpos : (0 : ℝ) < (l.val : ℝ) := by
    have : k.val < l.val := hkl; exact_mod_cast (show 0 < l.val by omega)
  have hLpos : 0 < L := by positivity
  have hne : k ≠ l := ne_of_lt hkl
  have hrck : rankCount ε k = k.val + 1 := rankCount_sortedLogEnergies hN ha hab ℓ k
  have hrcl : rankCount ε l = l.val + 1 := rankCount_sortedLogEnergies hN ha hab ℓ l
  have hmaxkl : max (rankCount ε k : ℝ) (rankCount ε l : ℝ) = L := by
    rw [hrck, hrcl]; push_cast
    exact max_eq_right (by have : (k.val : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast le_of_lt hkl
                           linarith : (k.val : ℝ) + 1 ≤ L)
  have hmaxlk : max (rankCount ε l : ℝ) (rankCount ε k : ℝ) = L := by
    rw [max_comm, hmaxkl]
  have hargk : sortedLogArg ℓ k = k.val := by
    rw [sortedLogArg_eq]; simp [ℓ, show k.val ≤ N - 1 by omega]
  have hargl : sortedLogArg ℓ l = l.val := by
    rw [sortedLogArg_eq]; simp [ℓ, show l.val ≤ N - 1 by omega]
  have hεk : ε k = a * Real.log (k.val : ℝ) := by
    rw [show ε k = sortedLogEnergies a b ℓ k from rfl,
      sortedLogEnergies_of_ne_zero _ _ _ _ (by omega : k.val ≠ 0), hargk]
  have hεl : ε l = a * Real.log (l.val : ℝ) := by
    have hl : l.val ≠ 0 := by have : k.val < l.val := hkl; omega
    rw [show ε l = sortedLogEnergies a b ℓ l from rfl,
      sortedLogEnergies_of_ne_zero _ _ _ _ hl, hargl]
  have hexp_down : Real.exp (-(β * ε l) + β * ε k) = ((k.val : ℝ) / (l.val : ℝ)) ^ (a * β) := by
    rw [hεk, hεl, show -(β * (a * Real.log (l.val : ℝ))) + β * (a * Real.log (k.val : ℝ)) =
      (a * β) * (Real.log (k.val : ℝ) - Real.log (l.val : ℝ)) by ring,
      ← Real.log_div hKpos.ne' hLvalpos.ne', exp_rpow_log (div_pos hKpos hLvalpos)]
  have hexp_up : Real.exp (-(β * ε k) + β * ε l) = ((l.val : ℝ) / (k.val : ℝ)) ^ (a * β) := by
    rw [hεk, hεl, show -(β * (a * Real.log (k.val : ℝ))) + β * (a * Real.log (l.val : ℝ)) =
      (a * β) * (Real.log (l.val : ℝ) - Real.log (k.val : ℝ)) by ring,
      ← Real.log_div hLvalpos.ne' hKpos.ne', exp_rpow_log (div_pos hLvalpos hKpos)]
  have hv1 : glauberRate ε β v k l = v / (L * (1 + ((k.val : ℝ) / (l.val : ℝ)) ^ (a * β))) := by
    rw [glauberRate_apply_ne _ _ _ hne, hmaxkl, hexp_down, div_mul_eq_div_div,
      div_eq_mul_inv (v / L)]
  have hv2 : glauberRate ε β v l k = v / (L * (1 + ((l.val : ℝ) / (k.val : ℝ)) ^ (a * β))) := by
    rw [glauberRate_apply_ne _ _ _ (Ne.symm hne), hmaxlk, hexp_up, div_mul_eq_div_div,
      div_eq_mul_inv (v / L)]
  refine ⟨hv1, hv2, ?_⟩
  rw [hv1, hv2]
  have hinv : ((l.val : ℝ) / (k.val : ℝ)) ^ (a * β) =
      (((k.val : ℝ) / (l.val : ℝ)) ^ (a * β))⁻¹ := by
    rw [← inv_div (k.val : ℝ) (l.val : ℝ), Real.inv_rpow (div_nonneg hKpos.le hLvalpos.le)]
  have hneg : ((k.val : ℝ) / (l.val : ℝ)) ^ (-(a * β)) =
      (((k.val : ℝ) / (l.val : ℝ)) ^ (a * β))⁻¹ :=
    Real.rpow_neg (div_nonneg hKpos.le hLvalpos.le) _
  have h1 : 0 < 1 + ((k.val : ℝ) / (l.val : ℝ)) ^ (a * β) := by positivity
  have hp : 0 < ((k.val : ℝ) / (l.val : ℝ)) ^ (a * β) := by positivity
  rw [hinv, hneg]
  field_simp [hv.ne', hLpos.ne', h1.ne', hp.ne']
  ring

end ExplicitGlauberLogRates

section UniformExitRateBound

/-- Finite-interval integral bound for decreasing powers: for `1 ≤ m ≤ M` and `γ > 0`,
`∑_{j = m}^{M - 1} (j + 1)^{-(1 + γ)} ≤ m^{-γ} / γ`. -/
private lemma sum_Ico_rpow_neg_one_sub_le {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M) {γ : ℝ}
    (hγ : 0 < γ) :
    ∑ j ∈ Finset.Ico m M, ((j + 1 : ℕ) : ℝ) ^ (-(1 + γ)) ≤ (m : ℝ) ^ (-γ) / γ := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hle_int : ∑ j ∈ Finset.Ico m M, ((j + 1 : ℕ) : ℝ) ^ (-(1 + γ)) ≤
      ∫ x in (m : ℝ)..(M : ℝ), x ^ (-(1 + γ)) := by
    have hstep : ∀ j ∈ Set.Ico m M,
        ∀ x ∈ Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ),
          ((j : ℝ) + 1) ^ (-(1 + γ)) ≤ x ^ (-(1 + γ)) := by
      intro j hj x hx
      have hj_pos : (0 : ℝ) < (j : ℝ) := by
        have := hj.1
        exact_mod_cast (show 0 < j by omega)
      have hx_pos : 0 < x := lt_of_lt_of_le hj_pos hx.1
      have hx_le : x ≤ (j : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using hx.2.le
      exact Real.rpow_le_rpow_of_nonpos hx_pos hx_le (by linarith)
    have hint : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 + γ))) (Set.Ico (m : ℝ) (M : ℝ)) := by
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-(1 + γ))) (Set.Icc (m : ℝ) (M : ℝ)) := by
        refine ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_
        linarith [hx.1]
      exact (hcont.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    simpa only [Nat.cast_add, Nat.cast_one] using
      sum_Ico_le_integral_of_le (f := fun y : ℝ ↦ (y + 1) ^ (-(1 + γ))) hM hstep hint
  have hint_eval : ∫ x in (m : ℝ)..(M : ℝ), x ^ (-(1 + γ)) =
      ((m : ℝ) ^ (-γ) - (M : ℝ) ^ (-γ)) / γ := by
    have h0_not : (0 : ℝ) ∉ Set.uIcc (m : ℝ) (M : ℝ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast hM)]
      intro h0; linarith [h0.1]
    rw [integral_rpow (Or.inr ⟨by linarith, h0_not⟩)]
    have hexp : -(1 + γ) + 1 = -γ := by ring
    rw [hexp]; ring
  rw [hint_eval] at hle_int
  have hM_nn : 0 ≤ (M : ℝ) ^ (-γ) := Real.rpow_nonneg hM_pos.le _
  have hsub : ((m : ℝ) ^ (-γ) - (M : ℝ) ^ (-γ)) / γ ≤ (m : ℝ) ^ (-γ) / γ := by
    exact div_le_div_of_nonneg_right (by linarith) hγ.le
  exact le_trans hle_int hsub

/-- Ratio comparison for excited logarithmic arguments: for `1 ≤ l < s`,
`sortedLogArg ℓ s / sortedLogArg ℓ l ≥ (s.val + 1) / (l.val + 1)`. -/
private lemma sortedLogArg_ratio_ge {N : ℕ} (ℓ : Fin N) {l s : Fin N}
    (hl : 1 ≤ l.val) (hls : l < s) :
    ((s.val + 1 : ℝ) / (l.val + 1 : ℝ)) ≤
      (sortedLogArg ℓ s : ℝ) / (sortedLogArg ℓ l : ℝ) := by
  have hargl_pos : (0 : ℝ) < (sortedLogArg ℓ l : ℝ) := by
    exact_mod_cast (sortedLogArg_bounds ℓ l hl).1
  have hl1_pos : (0 : ℝ) < (l.val + 1 : ℝ) := by positivity
  rw [div_le_div_iff₀ hl1_pos hargl_pos]
  have hlt : l.val < s.val := hls
  rw [sortedLogArg_eq, sortedLogArg_eq]
  split_ifs with hl_le hs
  · have hnat : (s.val + 1) * l.val ≤ s.val * (l.val + 1) := by nlinarith
    exact_mod_cast hnat
  · have hnat : (s.val + 1) * l.val ≤ (s.val + 1) * (l.val + 1) := by nlinarith
    push_cast; exact_mod_cast hnat
  · omega
  · push_cast; exact le_rfl

/-- Uniform exit-rate bound (Eq. `eq:cri`, App. C line 681): for the sorted logarithmic spectrum
with `N ≥ 2`, `0 < a < b`, `β > 0`, `v > 0`, EVERY state `l` and EVERY target `ℓ` satisfy
`γ_l ≤ v (1 + (a β)⁻¹)`, uniformly bounded independently of `N`, `l`, `ℓ`, and `b`. -/
theorem exitRate_log_uniform_bound {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (ℓ l : Fin N) :
    exitRate (glauberRate (sortedLogEnergies a b ℓ) β v) l ≤ v * (1 + (a * β)⁻¹) := by
  let ε := sortedLogEnergies a b ℓ
  set γ : ℝ := a * β
  have hγ : 0 < γ := mul_pos ha hβ
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  rw [exitRate_eq_sum]
  by_cases hl0 : l.val = 0
  · have hl_eq : l = ⟨0, by omega⟩ := Fin.ext hl0
    rw [hl_eq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin N)),
      glauberRate_self, zero_add]
    have hterm : ∀ s ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        glauberRate ε β v s ⟨0, by omega⟩ ≤
          if s.val = 1 then v / 2 else v * (s.val : ℝ) ^ (-(1 + γ)) := by
      intro s hs
      have hsne : s ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hs
      have hs1 : 1 ≤ s.val := Nat.one_le_iff_ne_zero.mpr (fun h ↦ hsne (Fin.ext h))
      have hrc0 : rankCount ε ⟨0, by omega⟩ = 1 := by
        rw [rankCount_sortedLogEnergies hN ha hab]
      have hrcs : rankCount ε s = s.val + 1 := rankCount_sortedLogEnergies hN ha hab ℓ s
      have hmax : max (rankCount ε s : ℝ) (rankCount ε ⟨0, by omega⟩ : ℝ) = (s.val + 1 : ℝ) := by
        rw [hrc0, hrcs]; push_cast; exact max_eq_left (by linarith : (1 : ℝ) ≤ (s.val : ℝ) + 1)
      rw [glauberRate_apply_ne _ _ _ hsne, hmax]
      have hs_pos : (0 : ℝ) < (s.val : ℝ) := by exact_mod_cast (show 0 < s.val by omega)
      have hs1_pos : (0 : ℝ) < (s.val + 1 : ℝ) := by positivity
      have hden_pos : 0 < 1 + Real.exp (-(β * ε ⟨0, by omega⟩) + β * ε s) := by positivity
      split_ifs with hs_eq1
      · have hs2 : (s.val + 1 : ℝ) = 2 := by rw [hs_eq1]; norm_num
        rw [hs2]
        have hinv_le : (1 + Real.exp (-(β * ε ⟨0, by omega⟩) + β * ε s))⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]; right; linarith [Real.exp_pos (-(β * ε ⟨0, by omega⟩) + β * ε s)]
        calc v / 2 * (1 + Real.exp (-(β * ε ⟨0, by omega⟩) + β * ε s))⁻¹
            ≤ v / 2 * 1 := mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ = v / 2 := mul_one _
      · have hexp_ge : (s.val : ℝ) ^ γ ≤ Real.exp (-(β * ε ⟨0, by omega⟩) + β * ε s) := by
          have hε0 : ε ⟨0, by omega⟩ = a * Real.log (ℓ.val + 1 : ℝ) - b * Real.log (N : ℝ) :=
            sortedLogEnergies_zero (by omega : 0 < N) a b ℓ
          have hεs : ε s = a * Real.log (sortedLogArg ℓ s : ℝ) :=
            sortedLogEnergies_of_ne_zero a b ℓ s (by omega)
          have hℓ_le : Real.log (ℓ.val + 1 : ℝ) ≤ Real.log (N : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast ℓ.isLt)
          have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge1
          have harg_ge : (s.val : ℝ) ≤ (sortedLogArg ℓ s : ℝ) := by
            exact_mod_cast (sortedLogArg_bounds ℓ s hs1).2.1
          have hlog_ge : Real.log (s.val : ℝ) ≤ Real.log (sortedLogArg ℓ s : ℝ) :=
            Real.log_le_log hs_pos harg_ge
          rw [← exp_rpow_log hs_pos]
          apply Real.exp_le_exp.mpr
          rw [hε0, hεs]
          have h1 : a * Real.log (ℓ.val + 1 : ℝ) - b * Real.log (N : ℝ) ≤ 0 := by nlinarith
          have h2 : a * Real.log (s.val : ℝ) ≤ a * Real.log (sortedLogArg ℓ s : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_ge ha.le
          dsimp only [γ]
          nlinarith
        have hden_ge : (s.val : ℝ) ^ γ ≤ 1 + Real.exp (-(β * ε ⟨0, by omega⟩) + β * ε s) := by
          linarith
        have hinv_le : (1 + Real.exp (-(β * ε ⟨0, by omega⟩) + β * ε s))⁻¹ ≤
            ((s.val : ℝ) ^ γ)⁻¹ := inv_anti₀ (by positivity) hden_ge
        have hs_le : (s.val : ℝ) ≤ (s.val + 1 : ℝ) := by linarith
        have hdiv_le : v / (s.val + 1 : ℝ) ≤ v / (s.val : ℝ) :=
          div_le_div_of_nonneg_left hv.le hs_pos hs_le
        calc v / (s.val + 1 : ℝ) * (1 + Real.exp (-(β * ε ⟨0, by omega⟩) + β * ε s))⁻¹
            ≤ v / (s.val : ℝ) * ((s.val : ℝ) ^ γ)⁻¹ :=
              mul_le_mul hdiv_le hinv_le (inv_nonneg.mpr hden_pos.le) (by positivity)
          _ = v * (s.val : ℝ) ^ (-(1 + γ)) := by
              rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_neg hs_pos.le,
                ← Real.rpow_add hs_pos]
              congr 2; ring
    have hsum_le : ∑ s ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        glauberRate ε β v s ⟨0, by omega⟩ ≤
        v / 2 + v * ∑ j ∈ Finset.Ico 1 (N - 1), ((j + 1 : ℕ) : ℝ) ^ (-(1 + γ)) := by
      calc ∑ s ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), glauberRate ε β v s ⟨0, by omega⟩
          ≤ ∑ s ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
              if s.val = 1 then v / 2 else v * (s.val : ℝ) ^ (-(1 + γ)) :=
            Finset.sum_le_sum hterm
        _ = v / 2 + v * ∑ j ∈ Finset.Ico 1 (N - 1), ((j + 1 : ℕ) : ℝ) ^ (-(1 + γ)) := by
            let s1 : Fin N := ⟨1, by omega⟩
            have hs1_mem : s1 ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N) := by
              simp [s1, Fin.ext_iff]
            rw [← Finset.add_sum_erase _ _ hs1_mem]
            simp only [s1, ↓reduceIte]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun s _ ↦ s.val - 1) ?_ ?_ ?_ ?_
            · intro s hs
              have hne1 : s ≠ s1 := Finset.ne_of_mem_erase hs
              have hne0 : s ≠ ⟨0, by omega⟩ :=
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs)
              have hs_ge2 : 2 ≤ s.val := by
                have h1 : s.val ≠ 1 := fun h ↦ hne1 (Fin.ext h)
                have h0 : s.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
                omega
              exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro s₁ hs₁ s₂ hs₂ h
              have h1 : s₁.val ≠ 0 := fun h0 ↦
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs₁) (Fin.ext h0)
              have h2 : s₂.val ≠ 0 := fun h0 ↦
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs₂) (Fin.ext h0)
              exact Fin.ext (by omega)
            · intro j hj
              rw [Finset.mem_Ico] at hj
              refine ⟨⟨j + 1, by omega⟩, ?_, by simp⟩
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              constructor <;> (intro h; have := congrArg Fin.val h; dsimp [s1] at this; omega)
            · intro s hs
              have hne1 : s ≠ s1 := Finset.ne_of_mem_erase hs
              have hne0 : s ≠ ⟨0, by omega⟩ :=
                Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs)
              have h1 : s.val ≠ 1 := fun h ↦ hne1 (Fin.ext h)
              have h0 : s.val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
              have hsub : s.val - 1 + 1 = s.val := by omega
              simp [h1, hsub]
    have hint : ∑ j ∈ Finset.Ico 1 (N - 1), ((j + 1 : ℕ) : ℝ) ^ (-(1 + γ)) ≤ γ⁻¹ := by
      have hb := sum_Ico_rpow_neg_one_sub_le (m := 1) (M := N - 1) le_rfl (by omega) hγ
      simpa [Real.one_rpow, one_div] using hb
    have hmul := mul_le_mul_of_nonneg_left hint hv.le
    nlinarith
  · -- Excited state `l.val ≥ 1`: split `s < l` (`≤ v`) and `s > l` (`≤ v / (a * β)`)
    have hl1 : 1 ≤ l.val := Nat.one_le_iff_ne_zero.mpr hl0
    have hsplit : ∑ s : Fin N, glauberRate ε β v s l =
        (∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s < l), glauberRate ε β v s l) +
          ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ l < s), glauberRate ε β v s l := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), glauberRate_self, zero_add]
      have hdisj : Disjoint (Finset.univ.filter fun s : Fin N ↦ s < l)
          (Finset.univ.filter fun s : Fin N ↦ l < s) := by
        rw [Finset.disjoint_filter]
        intro s _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
      have hunion : Finset.univ.erase l =
          (Finset.univ.filter fun s : Fin N ↦ s < l) ∪
            (Finset.univ.filter fun s : Fin N ↦ l < s) := by
        ext s
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_lt_or_gt
      rw [hunion, Finset.sum_union hdisj]
    rw [hsplit]
    have hlow : ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s < l), glauberRate ε β v s l ≤ v := by
      have hterm : ∀ s ∈ Finset.univ.filter (fun s : Fin N ↦ s < l),
          glauberRate ε β v s l ≤ v / (l.val + 1 : ℝ) := by
        intro s hs
        have hsl : s < l := (Finset.mem_filter.mp hs).2
        have hne : s ≠ l := ne_of_lt hsl
        have hrcs : rankCount ε s = s.val + 1 := rankCount_sortedLogEnergies hN ha hab ℓ s
        have hrcl : rankCount ε l = l.val + 1 := rankCount_sortedLogEnergies hN ha hab ℓ l
        have hmax : max (rankCount ε s : ℝ) (rankCount ε l : ℝ) = (l.val + 1 : ℝ) := by
          rw [hrcs, hrcl]; push_cast
          exact max_eq_right (by have : (s.val : ℝ) ≤ (l.val : ℝ) := by exact_mod_cast le_of_lt hsl
                                 linarith)
        rw [glauberRate_apply_ne _ _ _ hne, hmax]
        have hinv_le : (1 + Real.exp (-(β * ε l) + β * ε s))⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]; right; linarith [Real.exp_pos (-(β * ε l) + β * ε s)]
        calc v / (l.val + 1 : ℝ) * (1 + Real.exp (-(β * ε l) + β * ε s))⁻¹
            ≤ v / (l.val + 1 : ℝ) * 1 := mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ = v / (l.val + 1 : ℝ) := mul_one _
      have hcard : (Finset.univ.filter fun s : Fin N ↦ s < l).card = l.val := by
        have hbij : (Finset.univ.filter fun s : Fin N ↦ s < l).card =
            (Finset.range l.val).card := by
          refine Finset.card_bij (fun s _ ↦ s.val) ?_ ?_ ?_
          · intro s hs; exact Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
          · intro s₁ _ s₂ _ h; exact Fin.ext h
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
        rw [hbij, Finset.card_range]
      calc ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s < l), glauberRate ε β v s l
          ≤ ∑ _s ∈ Finset.univ.filter (fun s : Fin N ↦ s < l), v / (l.val + 1 : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (l.val : ℝ) * (v / (l.val + 1 : ℝ)) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ v := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (l.val + 1 : ℝ))]
            nlinarith
    have hhigh : ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ l < s), glauberRate ε β v s l ≤
        v * γ⁻¹ := by
      have hl1_pos : (0 : ℝ) < (l.val + 1 : ℝ) := by positivity
      have hterm : ∀ s ∈ Finset.univ.filter (fun s : Fin N ↦ l < s),
          glauberRate ε β v s l ≤
            v * (l.val + 1 : ℝ) ^ γ * ((s.val + 1 : ℕ) : ℝ) ^ (-(1 + γ)) := by
        intro s hs
        have hls : l < s := (Finset.mem_filter.mp hs).2
        have hne : s ≠ l := ne_of_gt hls
        have hrcs : rankCount ε s = s.val + 1 := rankCount_sortedLogEnergies hN ha hab ℓ s
        have hrcl : rankCount ε l = l.val + 1 := rankCount_sortedLogEnergies hN ha hab ℓ l
        have hmax : max (rankCount ε s : ℝ) (rankCount ε l : ℝ) = (s.val + 1 : ℝ) := by
          rw [hrcs, hrcl]; push_cast
          exact max_eq_left (by have : (l.val : ℝ) ≤ (s.val : ℝ) := by exact_mod_cast le_of_lt hls
                                linarith)
        rw [glauberRate_apply_ne _ _ _ hne, hmax]
        have hs1_pos : (0 : ℝ) < (s.val + 1 : ℝ) := by positivity
        have hargl_pos : (0 : ℝ) < (sortedLogArg ℓ l : ℝ) := by
          exact_mod_cast (sortedLogArg_bounds ℓ l hl1).1
        have hargs_pos : (0 : ℝ) < (sortedLogArg ℓ s : ℝ) := by
          have : l.val < s.val := hls
          exact_mod_cast (sortedLogArg_bounds ℓ s (by omega)).1
        have hratio := sortedLogArg_ratio_ge ℓ hl1 hls
        have hexp_ge : ((s.val + 1 : ℝ) / (l.val + 1 : ℝ)) ^ γ ≤
            Real.exp (-(β * ε l) + β * ε s) := by
          have hs_ne0 : s.val ≠ 0 := by have : l.val < s.val := hls; omega
          have hεl : ε l = a * Real.log (sortedLogArg ℓ l : ℝ) :=
            sortedLogEnergies_of_ne_zero a b ℓ l hl0
          have hεs : ε s = a * Real.log (sortedLogArg ℓ s : ℝ) :=
            sortedLogEnergies_of_ne_zero a b ℓ s hs_ne0
          have hexp_eq : Real.exp (-(β * ε l) + β * ε s) =
              ((sortedLogArg ℓ s : ℝ) / (sortedLogArg ℓ l : ℝ)) ^ γ := by
            rw [hεl, hεs, show -(β * (a * Real.log (sortedLogArg ℓ l : ℝ))) +
                β * (a * Real.log (sortedLogArg ℓ s : ℝ)) =
              γ * (Real.log (sortedLogArg ℓ s : ℝ) - Real.log (sortedLogArg ℓ l : ℝ)) by
                dsimp only [γ]; ring,
              ← Real.log_div hargs_pos.ne' hargl_pos.ne',
              exp_rpow_log (div_pos hargs_pos hargl_pos)]
          rw [hexp_eq]
          exact Real.rpow_le_rpow (by positivity) hratio hγ.le
        have hden_ge : ((s.val + 1 : ℝ) / (l.val + 1 : ℝ)) ^ γ ≤
            1 + Real.exp (-(β * ε l) + β * ε s) := by linarith
        have hinv_le : (1 + Real.exp (-(β * ε l) + β * ε s))⁻¹ ≤
            (((s.val + 1 : ℝ) / (l.val + 1 : ℝ)) ^ γ)⁻¹ :=
          inv_anti₀ (by positivity) hden_ge
        calc v / (s.val + 1 : ℝ) * (1 + Real.exp (-(β * ε l) + β * ε s))⁻¹
            ≤ v / (s.val + 1 : ℝ) * (((s.val + 1 : ℝ) / (l.val + 1 : ℝ)) ^ γ)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ = v * (l.val + 1 : ℝ) ^ γ * ((s.val + 1 : ℕ) : ℝ) ^ (-(1 + γ)) := by
              rw [Real.div_rpow hs1_pos.le hl1_pos.le, inv_div, div_eq_mul_inv,
                div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
              rw [show (s.val + 1 : ℝ) ^ (-(1 + γ)) =
                  (s.val + 1 : ℝ)⁻¹ * ((s.val + 1 : ℝ) ^ γ)⁻¹ by
                rw [← Real.rpow_neg_one, ← Real.rpow_neg hs1_pos.le, ← Real.rpow_add hs1_pos]
                congr 1; ring]
              ring
      have hbij : ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ l < s),
          v * (l.val + 1 : ℝ) ^ γ * ((s.val + 1 : ℕ) : ℝ) ^ (-(1 + γ)) =
          v * (l.val + 1 : ℝ) ^ γ *
            ∑ j ∈ Finset.Ico (l.val + 1) N, ((j + 1 : ℕ) : ℝ) ^ (-(1 + γ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun s _ ↦ s.val) ?_ ?_ ?_ ?_
        · intro s hs
          have hls : l.val < s.val := (Finset.mem_filter.mp hs).2
          exact Finset.mem_Ico.mpr ⟨by omega, s.isLt⟩
        · intro s₁ _ s₂ _ h; exact Fin.ext h
        · intro j hj
          rw [Finset.mem_Ico] at hj
          exact ⟨⟨j, hj.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact hj.1⟩, rfl⟩
        · intro _ _; rfl
      have hint := sum_Ico_rpow_neg_one_sub_le (m := l.val + 1) (M := N)
        (by omega) (by exact l.isLt) hγ
      calc ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ l < s), glauberRate ε β v s l
          ≤ ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ l < s),
              v * (l.val + 1 : ℝ) ^ γ * ((s.val + 1 : ℕ) : ℝ) ^ (-(1 + γ)) :=
            Finset.sum_le_sum hterm
        _ = v * (l.val + 1 : ℝ) ^ γ *
              ∑ j ∈ Finset.Ico (l.val + 1) N, ((j + 1 : ℕ) : ℝ) ^ (-(1 + γ)) := hbij
        _ ≤ v * (l.val + 1 : ℝ) ^ γ * (((l.val + 1 : ℕ) : ℝ) ^ (-γ) / γ) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = v * γ⁻¹ := by
            rw [Nat.cast_add, Nat.cast_one, mul_div_assoc', mul_assoc,
              ← Real.rpow_add hl1_pos, add_neg_cancel, Real.rpow_zero, mul_one, div_eq_mul_inv]
    linarith

/-- Uniform exit-rate bound transferred to the unsorted basis energies `totalEnergies` via
`sortedLogPerm ℓ`. -/
theorem exitRate_log_unsorted_uniform_bound {N : ℕ} (hN : 2 ≤ N) {a b β v : ℝ}
    (ha : 0 < a) (hab : a < b) (hβ : 0 < β) (hv : 0 < v) (ℓ k : Fin N) :
    exitRate (glauberRate (totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ) β v) k ≤
      v * (1 + (a * β)⁻¹) := by
  let σ := sortedLogPerm ℓ
  have heq : exitRate (glauberRate (totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ) β v)
        k =
      exitRate (glauberRate (sortedLogEnergies a b ℓ) β v) (σ.symm k) := by
    rw [exitRate_eq_sum, exitRate_eq_sum]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub := congrFun (congrFun (glauberMatrix_submatrix_equiv
      (totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ) β v σ) j) (σ.symm k)
    by_cases h : j = σ.symm k
    · subst h; simp [glauberRate_self]
    · have h' : σ j ≠ k := fun he ↦ h (by rw [← he, Equiv.symm_apply_apply])
      rw [← sortedLogEnergies_eq_comp] at hsub
      simpa [glauberMatrix_eq_masterMatrix, Matrix.submatrix_apply, masterMatrix_apply_ne,
        h, h'] using hsub
  rw [heq]
  exact exitRate_log_uniform_bound hN ha hab hβ hv ℓ (σ.symm k)

end UniformExitRateBound

section ErrorProbabilityAsymptotics

/-- Partial `p`-series sum `S(N, s) = ∑_{k=1}^N k^{-s}` (0-indexed over `Finset.range N`). -/
noncomputable def pSeriesSum (N : ℕ) (s : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-s)

/-- Equation lemma for `pSeriesSum`. -/
theorem pSeriesSum_eq_sum (N : ℕ) (s : ℝ) :
    pSeriesSum N s = ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-s) := by
  rfl

/-- For `s > 1` and `N ≥ 1`, `1 ≤ S(N, s) ≤ 1 + (s - 1)⁻¹`. -/
theorem pSeriesSum_bounds_gt_one {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : 1 < s) :
    1 ≤ pSeriesSum N s ∧ pSeriesSum N s ≤ 1 + (s - 1)⁻¹ := by
  unfold pSeriesSum
  have h1 : 1 ≤ ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-s) := by
    have hmem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-s))
      (fun k _ ↦ Real.rpow_nonneg (by positivity) _) hmem
    simpa using hle
  refine ⟨h1, ?_⟩
  have hsplit : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-s) =
      1 + ∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
    simp
  rw [hsplit]
  have htail : ∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℕ) : ℝ) ^ (-s) ≤ (s - 1)⁻¹ := by
    have hrew : -s = -(1 + (s - 1)) := by ring
    simp_rw [hrew]
    have hb := sum_Ico_rpow_neg_one_sub_le (m := 1) (M := N) le_rfl hN (by linarith : 0 < s - 1)
    simpa [Real.one_rpow, one_div] using hb
  linarith

/-- For `0 < s < 1` and `N ≥ 1`,
`((N + 1)^{1 - s} - 1) / (1 - s) ≤ S(N, s) ≤ N^{1 - s} / (1 - s)`. -/
theorem pSeriesSum_bounds_lt_one {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (((N + 1 : ℝ) ^ (1 - s) - 1) / (1 - s)) ≤ pSeriesSum N s ∧
      pSeriesSum N s ≤ (N : ℝ) ^ (1 - s) / (1 - s) := by
  unfold pSeriesSum
  have h1s : 0 < 1 - s := by linarith
  have hanti : ∀ (a b : ℕ), 1 ≤ a → a ≤ b →
      ∀ j ∈ Set.Ico a b, ∀ x ∈ Set.Ico (j : ℝ) ((j + 1 : ℕ) : ℝ),
        ((j + 1 : ℕ) : ℝ) ^ (-s) ≤ x ^ (-s) ∧ x ^ (-s) ≤ (j : ℝ) ^ (-s) := by
    intro a b ha _ j hj x hx
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      have := hj.1; exact_mod_cast (show 0 < j by omega)
    have hx_pos : 0 < x := lt_of_lt_of_le hj_pos hx.1
    exact ⟨Real.rpow_le_rpow_of_nonpos hx_pos hx.2.le (by linarith),
      Real.rpow_le_rpow_of_nonpos hj_pos hx.1 (by linarith)⟩
  have hint_fn : ∀ (a b : ℕ), 1 ≤ a → a ≤ b →
      IntegrableOn (fun x : ℝ ↦ x ^ (-s)) (Set.Ico (a : ℝ) (b : ℝ)) := by
    intro a b ha _
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-s)) (Set.Icc (a : ℝ) (b : ℝ)) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by
        have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        linarith [hx.1])
    exact hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  constructor
  · have hshift : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-s) =
        ∑ j ∈ Finset.Ico 1 (N + 1), (j : ℝ) ^ (-s) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hshift]
    have hlow : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-s) ≤
        ∑ j ∈ Finset.Ico 1 (N + 1), (j : ℝ) ^ (-s) := by
      simpa only [Nat.cast_one] using
        integral_le_sum_Ico_of_le (f := fun y : ℝ ↦ y ^ (-s)) (by omega)
          (fun j hj x hx ↦ (hanti 1 (N + 1) le_rfl (by omega) j hj x hx).2)
          (hint_fn 1 (N + 1) le_rfl (by omega))
    have heval : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-s) =
        ((N + 1 : ℝ) ^ (1 - s) - 1) / (1 - s) := by
      rw [integral_rpow (Or.inl (by linarith))]
      simp [show -s + 1 = 1 - s by ring]
    linarith
  · have hsplit : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-s) =
        1 + ∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℕ) : ℝ) ^ (-s) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
      simp
    rw [hsplit]
    have hup : ∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℕ) : ℝ) ^ (-s) ≤
        ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-s) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        sum_Ico_le_integral_of_le (f := fun y : ℝ ↦ (y + 1) ^ (-s)) hN
          (fun j hj x hx ↦ by
            simpa only [Nat.cast_add, Nat.cast_one] using (hanti 1 N le_rfl hN j hj x hx).1)
          (hint_fn 1 N le_rfl hN)
    have heval : ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-s) = ((N : ℝ) ^ (1 - s) - 1) / (1 - s) := by
      rw [integral_rpow (Or.inl (by linarith))]
      simp [show -s + 1 = 1 - s by ring]
    rw [heval] at hup
    have h1le : 1 + ((N : ℝ) ^ (1 - s) - 1) / (1 - s) ≤ (N : ℝ) ^ (1 - s) / (1 - s) := by
      rw [add_div_eq_mul_add_div _ _ h1s.ne']
      exact div_le_div_of_nonneg_right (by linarith) h1s.le
    linarith

/-- For `s = 1` and `N ≥ 1`, `ln (N + 1) ≤ S(N, 1) ≤ 1 + ln N`. -/
theorem pSeriesSum_bounds_one {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N + 1 : ℝ) ≤ pSeriesSum N 1 ∧ pSeriesSum N 1 ≤ 1 + Real.log (N : ℝ) := by
  unfold pSeriesSum
  have hsimp : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) = ((k + 1 : ℕ) : ℝ)⁻¹ := fun k ↦
    Real.rpow_neg_one _
  simp_rw [hsimp]
  have hint_fn : ∀ (a b : ℕ), 1 ≤ a → a ≤ b →
      IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ico (a : ℝ) (b : ℝ)) := by
    intro a b ha _
    have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.Icc (a : ℝ) (b : ℝ)) :=
      continuousOn_inv₀.mono fun x hx ↦ by
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        have hx1 : (1 : ℝ) ≤ x := le_trans ha1 hx.1
        exact (show (0 : ℝ) < x by linarith).ne'
    exact hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  constructor
  · have hshift : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ)⁻¹ =
        ∑ j ∈ Finset.Ico 1 (N + 1), (j : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro k₁ _ k₂ _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    rw [hshift]
    have hlow : ∫ x in (1 : ℝ)..((N + 1 : ℕ) : ℝ), x⁻¹ ≤
        ∑ j ∈ Finset.Ico 1 (N + 1), (j : ℝ)⁻¹ := by
      simpa only [Nat.cast_one] using
        integral_le_sum_Ico_of_le (f := fun y : ℝ ↦ y⁻¹) (by omega)
          (fun j hj x hx ↦ by
            have hj_pos : (0 : ℝ) < (j : ℝ) := by
              have := hj.1; exact_mod_cast (show 0 < j by omega)
            exact inv_anti₀ hj_pos hx.1)
          (hint_fn 1 (N + 1) le_rfl (by omega))
    rw [integral_inv_of_pos (by norm_num) (by positivity)] at hlow
    simpa [Nat.cast_add, Nat.cast_one] using hlow
  · have hsplit : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ)⁻¹ =
        1 + ∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℕ) : ℝ)⁻¹ := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
      simp
    rw [hsplit]
    have hup : ∑ j ∈ Finset.Ico 1 N, ((j + 1 : ℕ) : ℝ)⁻¹ ≤ ∫ x in (1 : ℝ)..(N : ℝ), x⁻¹ := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        sum_Ico_le_integral_of_le (f := fun y : ℝ ↦ (y + 1)⁻¹) hN
          (fun j hj x hx ↦ by
            have hj_pos : (0 : ℝ) < (j : ℝ) := by
              have := hj.1; exact_mod_cast (show 0 < j by omega)
            have hx_le : x ≤ (j : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using hx.2.le
            exact inv_anti₀ (lt_of_lt_of_le hj_pos hx.1) hx_le)
          (hint_fn 1 N le_rfl hN)
    rw [integral_inv_of_pos (by norm_num) (by exact_mod_cast (show 0 < N by omega))] at hup
    simpa using add_le_add_left hup 1

/-- Exact formula for the worst-case equilibrium error probability `P_err(N, N - 1)` of the
logarithmic spectrum in terms of `pSeriesSum N (a * β)`. -/
theorem errorProb_log_worst_eq {N : ℕ} (hN : 1 ≤ N) {a b β : ℝ} :
    let ℓmax : Fin N := ⟨N - 1, by omega⟩
    let R : ℝ := (N : ℝ) ^ (-(b * β)) * ((N : ℝ) ^ (a * β) * pSeriesSum N (a * β) - 1)
    errorProb (totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓmax) β ℓmax =
      R / (1 + R) := by
  intro ℓmax R
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hcastN : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    rw [Nat.cast_sub hN]; push_cast; ring
  have hsum : ∑ k : Fin N, Real.exp (-(β * logAuxSpectrum a k)) = pSeriesSum N (a * β) := by
    unfold pSeriesSum
    simp_rw [logAuxSpectrum_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Real.exp (-(β * (a * Real.log (k + 1 : ℝ)))))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Nat.cast_add, Nat.cast_one, show -(β * (a * Real.log (k + 1 : ℝ))) =
      (-(a * β)) * Real.log (k + 1 : ℝ) by ring, exp_rpow_log (by positivity)]
  have hprob : gibbsProb (totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓmax) β ℓmax =
      (1 + R)⁻¹ := by
    rw [gibbsProb_target_eq_inv_one_add, hsum]
    have h1 : Real.exp (β * logTargetShift N b) = (N : ℝ) ^ (-(b * β)) := by
      rw [logTargetShift_eq, show β * -(b * Real.log (N : ℝ)) =
        (-(b * β)) * Real.log (N : ℝ) by ring, exp_rpow_log hNpos]
    have h2 : Real.exp (β * logAuxSpectrum a ℓmax) = (N : ℝ) ^ (a * β) := by
      rw [logAuxSpectrum_apply]
      simp only [ℓmax, hcastN]
      rw [show β * (a * Real.log (N : ℝ)) = (a * β) * Real.log (N : ℝ) by ring, exp_rpow_log hNpos]
    rw [h1, h2]
  have hR_nn : 0 ≤ R := by
    have hS_ge : (N : ℝ) ^ (-(a * β)) ≤ pSeriesSum N (a * β) := by
      unfold pSeriesSum
      have hmem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(a * β)))
        (fun k _ ↦ Real.rpow_nonneg (by positivity) _) hmem
      simpa [Nat.cast_add, Nat.cast_one, hcastN] using hle
    have hmul : 1 ≤ (N : ℝ) ^ (a * β) * pSeriesSum N (a * β) := by
      calc (1 : ℝ) = (N : ℝ) ^ (a * β) * (N : ℝ) ^ (-(a * β)) := by
            rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (N : ℝ) ^ (a * β) * pSeriesSum N (a * β) :=
            mul_le_mul_of_nonneg_left hS_ge (by positivity)
    exact mul_nonneg (by positivity) (by linarith)
  rw [errorProb_eq_one_sub, hprob]
  have hden : 0 < 1 + R := by linarith
  field_simp [hden.ne']
  ring

/-- For any target `ℓ : Fin N`, the equilibrium error probability is bounded above by the
worst-case target `ℓ = N - 1`. -/
theorem errorProb_log_le_worst {N : ℕ} (hN : 1 ≤ N) {a b β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (ℓ : Fin N) :
    errorProb (totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ) β ℓ ≤
      errorProb (totalEnergies (logAuxSpectrum a) (logTargetShift N b) (⟨N - 1, by omega⟩ : Fin N))
        β (⟨N - 1, by omega⟩ : Fin N) := by
  have hle : logAuxSpectrum a ℓ ≤ logAuxSpectrum a (⟨N - 1, by omega⟩ : Fin N) := by
    rw [logAuxSpectrum_apply, logAuxSpectrum_apply]
    have hcastN : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub hN]; push_cast; ring
    have hℓ_le : (ℓ.val + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast ℓ.isLt
    rw [hcastN]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hℓ_le) ha.le
  exact (gibbsProb_target_antitone_in_energy hβ hle).2

/-- Supercritical error-probability decay (`a β > 1`, `b > a`, Sec. 2 Eq. (9)):
`P_err(N, ℓ) ≤ (1 + (a β - 1)⁻¹) N^{-(b - a) β}` uniformly for all `N ≥ 1` and all targets `ℓ`. -/
theorem errorProb_log_supercritical_bound {N : ℕ} (hN : 1 ≤ N) {a b β : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hab_gt1 : 1 < a * β) (ℓ : Fin N) :
    errorProb (totalEnergies (logAuxSpectrum a) (logTargetShift N b) ℓ) β ℓ ≤
      (1 + (a * β - 1)⁻¹) * (N : ℝ) ^ (-((b - a) * β)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hworst := errorProb_log_le_worst hN (b := b) ha hβ ℓ
  rw [errorProb_log_worst_eq hN] at hworst
  set R : ℝ := (N : ℝ) ^ (-(b * β)) * ((N : ℝ) ^ (a * β) * pSeriesSum N (a * β) - 1)
  have hR_nn : 0 ≤ R := by
    have h1 : 1 ≤ pSeriesSum N (a * β) := (pSeriesSum_bounds_gt_one hN hab_gt1).1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (a * β) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
    exact mul_nonneg (by positivity) (by nlinarith)
  have hR_le : R ≤ (1 + (a * β - 1)⁻¹) * (N : ℝ) ^ (-((b - a) * β)) := by
    have hS := (pSeriesSum_bounds_gt_one hN hab_gt1).2
    have hsub : (N : ℝ) ^ (a * β) * pSeriesSum N (a * β) - 1 ≤
        (N : ℝ) ^ (a * β) * (1 + (a * β - 1)⁻¹) := by
      have := mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hNpos.le (a * β))
      linarith
    calc R ≤ (N : ℝ) ^ (-(b * β)) * ((N : ℝ) ^ (a * β) * (1 + (a * β - 1)⁻¹)) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = (1 + (a * β - 1)⁻¹) * ((N : ℝ) ^ (-(b * β)) * (N : ℝ) ^ (a * β)) := by ring
      _ = (1 + (a * β - 1)⁻¹) * (N : ℝ) ^ (-((b - a) * β)) := by
          rw [← Real.rpow_add hNpos]; congr 2; ring
  have hfrac : R / (1 + R) ≤ R := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact le_trans hworst (le_trans hfrac hR_le)

/-- Sharp ground-state dominance threshold (Sec. 2, line 250): for the logarithmic spectrum with
`a > 0`, `b > 0`, `β > 0`, the worst-case equilibrium error probability tends to `0` as `N → ∞`
if and only if `max 1 (a * β) < b * β`. -/
theorem errorProb_log_tendsto_zero_iff {a b β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦
        if h : 1 ≤ N then
          errorProb (totalEnergies (logAuxSpectrum (N := N) a) (logTargetShift N b)
              (⟨N - 1, by omega⟩ : Fin N)) β (⟨N - 1, by omega⟩ : Fin N)
        else 0) atTop (𝓝 0) ↔ max 1 (a * β) < b * β := by
  have hγ : 0 < a * β := mul_pos ha hβ
  let Rfn : ℕ → ℝ := fun N ↦
    (N : ℝ) ^ (-(b * β)) * ((N : ℝ) ^ (a * β) * pSeriesSum N (a * β) - 1)
  have hR_nn : ∀ N : ℕ, 1 ≤ N → 0 ≤ Rfn N := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hcastN : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub hN]; push_cast; ring
    have hS_ge : (N : ℝ) ^ (-(a * β)) ≤ pSeriesSum N (a * β) := by
      unfold pSeriesSum
      have hmem : N - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(a * β)))
        (fun k _ ↦ Real.rpow_nonneg (by positivity) _) hmem
      simpa [Nat.cast_add, Nat.cast_one, hcastN] using hle
    have hmul : 1 ≤ (N : ℝ) ^ (a * β) * pSeriesSum N (a * β) := by
      calc (1 : ℝ) = (N : ℝ) ^ (a * β) * (N : ℝ) ^ (-(a * β)) := by
            rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
        _ ≤ (N : ℝ) ^ (a * β) * pSeriesSum N (a * β) :=
            mul_le_mul_of_nonneg_left hS_ge (by positivity)
    exact mul_nonneg (by positivity) (by linarith)
  have hR_iff : Tendsto (fun N : ℕ ↦
        if h : 1 ≤ N then
          errorProb (totalEnergies (logAuxSpectrum (N := N) a) (logTargetShift N b)
              (⟨N - 1, by omega⟩ : Fin N)) β (⟨N - 1, by omega⟩ : Fin N)
        else 0) atTop (𝓝 0) ↔ Tendsto Rfn atTop (𝓝 0) := by
    constructor
    · intro hlim
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hlim (min (1 / 2) (ε / 2)) (by positivity)
      refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
      have h1 : 1 ≤ N := le_trans (le_max_right _ _) hN
      have h0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
      have hlt := hN₀ N h0
      simp only [h1, ↓reduceDIte] at hlt
      rw [errorProb_log_worst_eq h1, Real.dist_eq, sub_zero] at hlt
      have hnn := hR_nn N h1
      have hfrac_nn : 0 ≤ Rfn N / (1 + Rfn N) := div_nonneg hnn (by linarith)
      rw [abs_of_nonneg hfrac_nn] at hlt
      have hlt_half : Rfn N / (1 + Rfn N) < 1 / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
      have hlt_eps : Rfn N / (1 + Rfn N) < ε / 2 := lt_of_lt_of_le hlt (min_le_right _ _)
      have hR_lt1 : Rfn N < 1 := by
        rw [div_lt_iff₀ (by linarith)] at hlt_half; linarith
      have hR_lt_eps : Rfn N < ε := by
        rw [div_lt_iff₀ (by linarith)] at hlt_eps; nlinarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      exact hR_lt_eps
    · intro hlim
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hlim ε hε
      refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
      have h1 : 1 ≤ N := le_trans (le_max_right _ _) hN
      have h0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
      have hlt := hN₀ N h0
      have hnn := hR_nn N h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
      simp only [h1, ↓reduceDIte]
      rw [errorProb_log_worst_eq h1, Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg hnn (by linarith))]
      have hle : Rfn N / (1 + Rfn N) ≤ Rfn N := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      exact lt_of_le_of_lt hle hlt
  rw [hR_iff]
  have hpow_zero : ∀ p : ℝ, p < 0 → Tendsto (fun N : ℕ ↦ (N : ℝ) ^ p) atTop (𝓝 0) := fun p hp ↦
    (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp tendsto_natCast_atTop_atTop |>.congr (fun _ ↦ by
      simp [neg_neg])
  constructor
  · intro hlim
    rw [max_lt_iff]
    constructor
    · -- Show `1 < b * β`
      by_contra hle
      push Not at hle
      have hge : ∀ N : ℕ, 2 ≤ N → (1 / 2 : ℝ) ≤ Rfn N := by
        intro N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hS_triv : (N : ℝ) * (N : ℝ) ^ (-(a * β)) ≤ pSeriesSum N (a * β) := by
          unfold pSeriesSum
          calc (N : ℝ) * (N : ℝ) ^ (-(a * β))
              = ∑ _k ∈ Finset.range N, (N : ℝ) ^ (-(a * β)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (-(a * β)) := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hkle : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
                  exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
                exact Real.rpow_le_rpow_of_nonpos (by positivity) hkle (by linarith)
        have hmul : (N : ℝ) ≤ (N : ℝ) ^ (a * β) * pSeriesSum N (a * β) := by
          calc (N : ℝ) = (N : ℝ) ^ (a * β) * ((N : ℝ) * (N : ℝ) ^ (-(a * β))) := by
                rw [mul_left_comm, ← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero, mul_one]
            _ ≤ (N : ℝ) ^ (a * β) * pSeriesSum N (a * β) :=
                mul_le_mul_of_nonneg_left hS_triv (by positivity)
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hpow_ge : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (-(b * β)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        calc (1 / 2 : ℝ) = (N : ℝ) ^ (-1 : ℝ) * ((N : ℝ) / 2) := by
              rw [Real.rpow_neg_one]; field_simp [hNpos.ne']
          _ ≤ (N : ℝ) ^ (-(b * β)) * ((N : ℝ) - 1) :=
              mul_le_mul hpow_ge (by linarith) (by linarith) (by positivity)
          _ ≤ Rfn N := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨N₀, hN₀⟩ := hlim (1 / 2) (by norm_num)
      have h1 := hN₀ (max N₀ 2) (le_max_left _ _)
      have h2 := hge (max N₀ 2) (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at h1
      linarith
    · -- Show `a * β < b * β`
      by_contra hle
      push Not at hle
      have hpos2 : 0 < (2 : ℝ) ^ (-(a * β)) := by positivity
      have hge : ∀ N : ℕ, 2 ≤ N → (2 : ℝ) ^ (-(a * β)) ≤ Rfn N := by
        intro N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hS_ge1 : (1 : ℝ) + (2 : ℝ) ^ (-(a * β)) ≤ pSeriesSum N (a * β) := by
          unfold pSeriesSum
          have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range N := by
            intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          have hle_s := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(a * β))) hsub
            (fun k _ _ ↦ Real.rpow_nonneg (by positivity) _)
          rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at hle_s
          simpa using hle_s
        have hN_pow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (a * β) :=
          Real.one_le_rpow (by linarith) hγ.le
        have hsub : (N : ℝ) ^ (a * β) * (2 : ℝ) ^ (-(a * β)) ≤
            (N : ℝ) ^ (a * β) * pSeriesSum N (a * β) - 1 := by
          have := mul_le_mul_of_nonneg_left hS_ge1 (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (a * β))
          linarith
        have hpow_ge : (1 : ℝ) ≤ (N : ℝ) ^ (-(b * β)) * (N : ℝ) ^ (a * β) := by
          rw [← Real.rpow_add hNpos]
          exact Real.one_le_rpow (by linarith) (by linarith)
        calc (2 : ℝ) ^ (-(a * β))
            = 1 * (2 : ℝ) ^ (-(a * β)) := (one_mul _).symm
          _ ≤ (N : ℝ) ^ (-(b * β)) * (N : ℝ) ^ (a * β) * (2 : ℝ) ^ (-(a * β)) :=
              mul_le_mul_of_nonneg_right hpow_ge hpos2.le
          _ = (N : ℝ) ^ (-(b * β)) * ((N : ℝ) ^ (a * β) * (2 : ℝ) ^ (-(a * β))) := by ring
          _ ≤ Rfn N := mul_le_mul_of_nonneg_left hsub (by positivity)
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨N₀, hN₀⟩ := hlim ((2 : ℝ) ^ (-(a * β))) hpos2
      have h1 := hN₀ (max N₀ 2) (le_max_left _ _)
      have h2 := hge (max N₀ 2) (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at h1
      linarith
  · intro hgt
    rw [max_lt_iff] at hgt
    obtain ⟨hb1, hba⟩ := hgt
    rcases lt_trichotomy (a * β) 1 with hlt | heq | hgt1
    · -- `0 < a * β < 1`
      have hbound : ∀ N : ℕ, 1 ≤ N → Rfn N ≤ (1 - a * β)⁻¹ * (N : ℝ) ^ (1 - b * β) := by
        intro N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hS := (pSeriesSum_bounds_lt_one hN hγ hlt).2
        have hsub : (N : ℝ) ^ (a * β) * pSeriesSum N (a * β) - 1 ≤
            (N : ℝ) ^ (a * β) * ((N : ℝ) ^ (1 - a * β) / (1 - a * β)) := by
          have := mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hNpos.le (a * β))
          linarith
        calc Rfn N ≤ (N : ℝ) ^ (-(b * β)) *
              ((N : ℝ) ^ (a * β) * ((N : ℝ) ^ (1 - a * β) / (1 - a * β))) :=
              mul_le_mul_of_nonneg_left hsub (by positivity)
          _ = (1 - a * β)⁻¹ *
                ((N : ℝ) ^ (-(b * β)) * ((N : ℝ) ^ (a * β) * (N : ℝ) ^ (1 - a * β))) := by
              rw [div_eq_mul_inv]; ring
          _ = (1 - a * β)⁻¹ * (N : ℝ) ^ (1 - b * β) := by
              rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 2; ring
      have hzero : Tendsto (fun N : ℕ ↦ (1 - a * β)⁻¹ * (N : ℝ) ^ (1 - b * β)) atTop (𝓝 0) := by
        simpa [mul_zero] using (hpow_zero (1 - b * β) (by linarith)).const_mul (1 - a * β)⁻¹
      exact squeeze_zero' (eventually_atTop.mpr ⟨1, hR_nn⟩)
        (eventually_atTop.mpr ⟨1, hbound⟩) hzero
    · -- `a * β = 1`
      let δ : ℝ := (b * β - 1) / 2
      have hδ : 0 < δ := by dsimp only [δ]; linarith
      have hbound : ∀ N : ℕ, 1 ≤ N → Rfn N ≤ (1 + δ⁻¹) * (N : ℝ) ^ (-δ) := by
        intro N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hS : pSeriesSum N (a * β) ≤ 1 + Real.log (N : ℝ) := by
          rw [heq]; exact (pSeriesSum_bounds_one hN).2
        have hlog_le : Real.log (N : ℝ) ≤ δ⁻¹ * (N : ℝ) ^ δ := by
          have h1 : Real.log ((N : ℝ) ^ δ) ≤ (N : ℝ) ^ δ - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          rw [Real.log_rpow hNpos] at h1
          rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith
        have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hN) hδ.le
        have hS_le : pSeriesSum N (a * β) ≤ (1 + δ⁻¹) * (N : ℝ) ^ δ := by nlinarith
        have hsub : (N : ℝ) ^ (a * β) * pSeriesSum N (a * β) - 1 ≤
            (N : ℝ) ^ (a * β) * ((1 + δ⁻¹) * (N : ℝ) ^ δ) := by
          have := mul_le_mul_of_nonneg_left hS_le (Real.rpow_nonneg hNpos.le (a * β))
          linarith
        calc Rfn N ≤ (N : ℝ) ^ (-(b * β)) * ((N : ℝ) ^ (a * β) * ((1 + δ⁻¹) * (N : ℝ) ^ δ)) :=
              mul_le_mul_of_nonneg_left hsub (by positivity)
          _ = (1 + δ⁻¹) * ((N : ℝ) ^ (-(b * β)) * (N : ℝ) ^ (a * β) * (N : ℝ) ^ δ) := by ring
          _ = (1 + δ⁻¹) * (N : ℝ) ^ (-δ) := by
              rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
              congr 2; dsimp only [δ]; linarith
      have hzero : Tendsto (fun N : ℕ ↦ (1 + δ⁻¹) * (N : ℝ) ^ (-δ)) atTop (𝓝 0) := by
        simpa [mul_zero] using (hpow_zero (-δ) (by linarith)).const_mul (1 + δ⁻¹)
      exact squeeze_zero' (eventually_atTop.mpr ⟨1, hR_nn⟩)
        (eventually_atTop.mpr ⟨1, hbound⟩) hzero
    · -- `a * β > 1`
      have hbound : ∀ N : ℕ, 1 ≤ N → Rfn N ≤ (1 + (a * β - 1)⁻¹) * (N : ℝ) ^ (-((b - a) * β)) := by
        intro N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hS := (pSeriesSum_bounds_gt_one hN hgt1).2
        have hsub : (N : ℝ) ^ (a * β) * pSeriesSum N (a * β) - 1 ≤
            (N : ℝ) ^ (a * β) * (1 + (a * β - 1)⁻¹) := by
          have := mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg hNpos.le (a * β))
          linarith
        calc Rfn N ≤ (N : ℝ) ^ (-(b * β)) * ((N : ℝ) ^ (a * β) * (1 + (a * β - 1)⁻¹)) :=
              mul_le_mul_of_nonneg_left hsub (by positivity)
          _ = (1 + (a * β - 1)⁻¹) * ((N : ℝ) ^ (-(b * β)) * (N : ℝ) ^ (a * β)) := by ring
          _ = (1 + (a * β - 1)⁻¹) * (N : ℝ) ^ (-((b - a) * β)) := by
              rw [← Real.rpow_add hNpos]; congr 2; ring
      have hzero : Tendsto (fun N : ℕ ↦ (1 + (a * β - 1)⁻¹) * (N : ℝ) ^ (-((b - a) * β)))
          atTop (𝓝 0) := by
        simpa [mul_zero] using (hpow_zero (-((b - a) * β)) (by nlinarith)).const_mul
          (1 + (a * β - 1)⁻¹)
      exact squeeze_zero' (eventually_atTop.mpr ⟨1, hR_nn⟩)
        (eventually_atTop.mpr ⟨1, hbound⟩) hzero

/-- Formalization-note witness for `main.tex:329`: at `a = 0`, `b = 1`, `β = 2`, the printed
expression `N^{-(b - 1) β}` equals `1` for every `N ≥ 1`, whereas the actual equilibrium error
probability `P_err(N) = (N - 1) / (N^2 + N - 1)` converges to `0` (scaling as `N^{-(b β - 1)}`). -/
theorem not_line329_error_exponent :
    let b : ℝ := 1
    let β : ℝ := 2
    (∀ N : ℕ, 1 ≤ N → ((N : ℝ) ^ (-((b - 1) * β))) = 1) ∧
      Tendsto (fun N : ℕ ↦
        if h : 1 ≤ N then
          errorProb (totalEnergies (logAuxSpectrum (N := N) 0) (logTargetShift N b)
              (⟨0, by omega⟩ : Fin N)) β (⟨0, by omega⟩ : Fin N)
        else 0) atTop (𝓝 0) := by
  dsimp only
  refine ⟨fun N hN ↦ by simp, ?_⟩
  have hformula : ∀ (N : ℕ) (hN : 1 ≤ N),
      errorProb (totalEnergies (logAuxSpectrum (N := N) 0) (logTargetShift N 1)
          (⟨0, by omega⟩ : Fin N)) 2 (⟨0, by omega⟩ : Fin N) =
        ((N : ℝ) - 1) / ((N : ℝ) ^ 2 + (N : ℝ) - 1) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hprob : gibbsProb (totalEnergies (logAuxSpectrum (N := N) 0) (logTargetShift N 1)
          (⟨0, by omega⟩ : Fin N)) 2 (⟨0, by omega⟩ : Fin N) =
        (1 + (N : ℝ) ^ (-2 : ℝ) * ((N : ℝ) - 1))⁻¹ := by
      rw [gibbsProb_target_eq_inv_one_add]
      have h0 : ∀ k : Fin N, logAuxSpectrum 0 k = 0 := fun k ↦ by
        rw [logAuxSpectrum_apply, zero_mul]
      simp_rw [h0]
      have hsum : ∑ _k : Fin N, Real.exp (-(2 * (0 : ℝ))) = (N : ℝ) := by simp
      rw [hsum]
      have hexp : Real.exp (2 * logTargetShift N 1) = (N : ℝ) ^ (-2 : ℝ) := by
        rw [logTargetShift_eq, show 2 * -(1 * Real.log (N : ℝ)) = (-2 : ℝ) * Real.log (N : ℝ) by
          ring, exp_rpow_log hNpos]
      rw [hexp]; simp
    rw [errorProb_eq_one_sub, hprob]
    have hN2 : (N : ℝ) ^ (-2 : ℝ) = ((N : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNpos.le, Real.rpow_natCast]
    rw [hN2]
    have hden1 : 0 < 1 + ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) - 1) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have := mul_nonneg (inv_nonneg.mpr (sq_nonneg (N : ℝ))) (show 0 ≤ (N : ℝ) - 1 by linarith)
      linarith
    have hden2 : 0 < (N : ℝ) ^ 2 + (N : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have h1 : 1 + ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) - 1) =
        ((N : ℝ) ^ 2 + (N : ℝ) - 1) / (N : ℝ) ^ 2 := by
      field_simp [hNpos.ne']; ring
    rw [h1, inv_div, one_sub_div hden2.ne']
    congr 1; ring
  have hle : ∀ N : ℕ, 1 ≤ N →
      (if h : 1 ≤ N then
        errorProb (totalEnergies (logAuxSpectrum (N := N) 0) (logTargetShift N 1)
            (⟨0, by omega⟩ : Fin N)) 2 (⟨0, by omega⟩ : Fin N)
      else 0) ≤ (N : ℝ)⁻¹ := by
    intro N hN
    simp only [hN, ↓reduceDIte]
    rw [hformula N hN]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hden2 : 0 < (N : ℝ) ^ 2 + (N : ℝ) - 1 := by nlinarith
    rw [div_le_iff₀ hden2, inv_mul_eq_div, le_div_iff₀ (by linarith : (0 : ℝ) < (N : ℝ))]
    nlinarith
  have hnn : ∀ N : ℕ, 1 ≤ N →
      0 ≤ (if h : 1 ≤ N then
        errorProb (totalEnergies (logAuxSpectrum (N := N) 0) (logTargetShift N 1)
            (⟨0, by omega⟩ : Fin N)) 2 (⟨0, by omega⟩ : Fin N)
      else 0) := by
    intro N hN
    simp only [hN, ↓reduceDIte]
    rw [hformula N hN]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_nonneg (by linarith) (by nlinarith)
  exact squeeze_zero' (eventually_atTop.mpr ⟨1, hnn⟩) (eventually_atTop.mpr ⟨1, hle⟩)
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

end ErrorProbabilityAsymptotics

end Papers.arxiv_2106_02703
