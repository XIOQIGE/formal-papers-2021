module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akiko Fukuda, Etsuo Segawa, Sennosuke
   Watanabe, "A variant of the discrete Burgers equation derived from the correlated random walk
   and its ultradiscretization", arXiv:2104.14009 (v2), https://arxiv.org/abs/2104.14009.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14009.CellularAutomata

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlated Burgers Cellular Automata as a Traffic Flow Model

This module formalizes Section 5 of Akiko Fukuda, Etsuo Segawa, and Sennosuke Watanabe,
*A variant of the discrete Burgers equation derived from the correlated random walk and its
ultradiscretization* (`arXiv:2104.14009v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_14009.theorem_CQ`,
  `Papers.arxiv_2104_14009.theorem_CQ_time_invariant`: Theorem 4 (``),
  conservation of total cars `∑_{j=0}^{N-1} U_j^n` under spatial `N`-periodicity.
* `Papers.arxiv_2104_14009.crwBurgersFlux_eq_standard_of_le`,
  `Papers.arxiv_2104_14009.crwBurgersFluxWithTop_top`: simple random walk reduction when
  `\tilde{V}_j^{n-1} = +\infty` (`⊤` in `WithTop α`) or is non-binding.
* `Papers.arxiv_2104_14009.crwBurgersInitialInv_of_vNeg1_zero`,
  `Papers.arxiv_2104_14009.crwBurgers_v_eq_v0_sub_flux`,
  `Papers.arxiv_2104_14009.crwBurgers_v_bounds_of_vNeg1_zero`,
  `Papers.arxiv_2104_14009.crwBurgers_flux_succ_eq_sub_prev`,
  `Papers.arxiv_2104_14009.crwBurgers_vNeg1_zero_strict_pos_false`,
  `Papers.arxiv_2104_14009.crwBurgers_two_step_flux_le`: analysis of the `\tilde{V}_j^{-1} = 0`
  traffic-control regime, counterexample to the literal strict inequality `0 < \tilde{V}_j^n` in
  `main.tex:561`, sharp non-strict bound `0 ≤ \tilde{V}_j^n ≤ \tilde{V}_j^0`, inflow-limit dynamics
  `X_j^{n+1} = min(U_{j-1}^{n+1}, L - U_j^{n+1}, \tilde{V}_j^0 - X_j^n)`, and the two-step
  bottleneck inequality `X_j^n + X_j^{n+1} ≤ \tilde{V}_j^0`.
* `Papers.arxiv_2104_14009.TrafficFlowCase`,
  `Papers.arxiv_2104_14009.classifyTrafficCase`,
  `Papers.arxiv_2104_14009.table1Expected`,
  `Papers.arxiv_2104_14009.table1_verification`: exhaustive verification of all 32 binary rows
  and 6 movement cases (I--VI) of Table 1 (``).
* `Papers.arxiv_2104_14009.trafficDensity`,
  `Papers.arxiv_2104_14009.trafficFlow`,
  `Papers.arxiv_2104_14009.trafficCesaroFlow`,
  `Papers.arxiv_2104_14009.trafficVMin`,
  `Papers.arxiv_2104_14009.trafficDensity_const_in_time`,
  `Papers.arxiv_2104_14009.trafficFlow_le_density`,
  `Papers.arxiv_2104_14009.trafficFlow_le_one_sub_density`,
  `Papers.arxiv_2104_14009.trafficCesaroFlow_le_bottleneck`,
  `Papers.arxiv_2104_14009.trapezoidalFundamentalDiagram`,
  `Papers.arxiv_2104_14009.trapezoidalFundamentalDiagram_corners`,
  `Papers.arxiv_2104_14009.tendsto_trafficCesaroFlow_le_trapezoidal`,
  `Papers.arxiv_2104_14009.tendsto_trafficCesaroFlow_le_trapezoidal_vMin`: density, average and
  Cesàro time-averaged flow, minimum inflow limit `\tilde{V}_{\min}`, and rigorous trapezoidal
  upper envelope `min(ρ, 1 - ρ, \tilde{V}_{\min} / (2L))`.
* `Papers.arxiv_2104_14009.twoPhaseDensity`,
  `Papers.arxiv_2104_14009.twoPhaseFlow`,
  `Papers.arxiv_2104_14009.twoPhaseFlow_caseI`,
  `Papers.arxiv_2104_14009.twoPhaseFlow_caseII`,
  `Papers.arxiv_2104_14009.twoPhaseFlow_caseIII_literal_false`,
  `Papers.arxiv_2104_14009.twoPhaseFlow_caseIII_eq_iff`,
  `Papers.arxiv_2104_14009.twoPhaseFlow_caseIII_repaired`,
  `Papers.arxiv_2104_14009.piecewiseFundamentalDiagram`,
  `Papers.arxiv_2104_14009.trapezoidalFundamentalDiagram_eq_piecewise`,
  `Papers.arxiv_2104_14009.fundamentalDiagram_of_twoPhase_regimes`,
  `Papers.arxiv_2104_14009.exists_nontrivial_traffic_flow`: two-phase fundamental-diagram
  derivation (`\eqref{Q0}`, `\eqref{rho_J}`, `\eqref{V_J}`), Case (iii) erratum/repair, piecewise
  fundamental diagram equivalence, and non-vacuity witness.

## Source correspondence

* `main.tex`, Section 5.1 (lines 533--554): Theorem 4
  (``) and total-car conservation.
* `main.tex`, Section 5.1 (lines 557--575): simple random walk
  reduction (`\tilde{V}_j^n = +\infty`), `\tilde{V}_j^{-1} = 0` regime, and inflow-limit dynamics
  `X_j^n = \min(U_{j-1}^n, L - U_j^n, \tilde{V}_j^0 - X_j^{n-1})`.
* `main.tex`, Section 5.1 (lines 577--640): Table 1
  (``) and Cases I--VI.
* `main.tex`, Section 5.2 (lines 679--775): density `\rho`, average
  flow `Q^n`, trapezoidal upper envelope, two-phase fundamental-diagram derivation (`\eqref{Q0}`,
  `\eqref{rho_J}`, `\eqref{V_J}`), and piecewise fundamental diagram with phase-transition points
  `(\rho^*, Q^*)` and `(1 - \rho^*, Q^*)`.

## Formalization notes

* `main.tex:561`: strict positivity typo `0 < \tilde{V}_j^n ≤ \tilde{V}_j^0` under
  `\tilde{V}_j^{-1} = 0`. Even when `\tilde{V}_j^0 = 1 > 0` for all `j`, `\tilde{V}_j^n` can
  attain `0` at `n = 1` (see `crwBurgers_vNeg1_zero_strict_pos_false`); the sharp bound is
  `0 ≤ \tilde{V}_j^n ≤ \tilde{V}_j^0` (`crwBurgers_v_bounds_of_vNeg1_zero`).
* `main.tex:758`: Case (iii) writes `\rho_J (\tilde{V}_{\min} / (2L - \tilde{V}_{\min})) =
  1 - \rho_J = 1 - \rho` using the mixed-phase jam velocity from `\eqref{V_J}` instead of the
  pure-jam velocity `(1 - \rho_J) / \rho_J`; disproved away from the corner by
  `twoPhaseFlow_caseIII_literal_false`, characterized by `twoPhaseFlow_caseIII_eq_iff`, and proved
  in sharp form by `twoPhaseFlow_caseIII_repaired`.
-/

public section

namespace Papers.arxiv_2104_14009

open Filter

/-! ### Periodic summation helpers and Theorem 4 (``) -/

section ConservationLaw

variable {α : Type*} [AddCommGroup α]

/-- Telescoping sum `∑_{j=0}^{N-1} (g j - g (j + 1)) = g 0 - g N` over `ℤ`-indexed functions. -/
private lemma sum_range_sub_succ (g : ℤ → α) (N : ℕ) :
    ∑ j ∈ Finset.range N, (g (j : ℤ) - g ((j : ℤ) + 1)) = g 0 - g (N : ℤ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    abel

/-- Shifting the starting point of a length-`N` sum of an `N`-periodic function leaves the sum
unchanged. -/
theorem sum_range_shift_of_periodic {N : ℕ} {g : ℤ → α} (hg : IsSpatiallyPeriodic N g) (a : ℤ) :
    ∑ j ∈ Finset.range N, g (a + (j : ℤ)) = ∑ j ∈ Finset.range N, g (j : ℤ) := by
  have hstep : ∀ c : ℤ,
      ∑ j ∈ Finset.range N, g (c + 1 + (j : ℤ)) = ∑ j ∈ Finset.range N, g (c + (j : ℤ)) := by
    intro c
    have hdiff :
        ∑ j ∈ Finset.range N, (g (c + (j : ℤ)) - g (c + ((j : ℤ) + 1))) =
          g c - g (c + (N : ℤ)) := by
      simpa [add_zero] using sum_range_sub_succ (fun k ↦ g (c + k)) N
    rw [isSpatiallyPeriodic_iff.mp hg c, sub_self] at hdiff
    rw [Finset.sum_sub_distrib] at hdiff
    have h1 := (sub_eq_zero.mp hdiff).symm
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h1
    congr 1; omega
  induction a using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih]
    exact hstep (n : ℤ)
  | pred n ih =>
    rw [← ih]
    have h := hstep (-(n : ℤ) - 1)
    have hsimp : -(n : ℤ) - 1 + 1 = -(n : ℤ) := by omega
    rw [hsimp] at h
    exact h.symm

/-- For any spatially `N`-periodic function `g : ℤ → α`, summing over `1, …, N` equals summing
over `0, …, N - 1`. -/
theorem sum_Icc_one_eq_sum_range {N : ℕ} {g : ℤ → α} (hg : IsSpatiallyPeriodic N g) :
    ∑ j ∈ Finset.Icc 1 N, g (j : ℤ) = ∑ j ∈ Finset.range N, g (j : ℤ) := by
  have hbij : ∑ j ∈ Finset.Icc 1 N, g (j : ℤ) = ∑ j ∈ Finset.range N, g (1 + (j : ℤ)) := by
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      congr 1; omega
  rw [hbij]
  exact sum_range_shift_of_periodic hg 1

/-- Theorem 4 (``): under spatial `N`-periodicity of `U n` and `V (n - 1)`,
the total number of cars `∑_{j=0}^{N-1} U_j^n` is preserved from step `n` to step `n + 1`. -/
theorem theorem_CQ [LinearOrder α] {L : α} {U V : ℤ → ℤ → α} {N : ℕ} {n : ℕ}
    (h : IsCRWBurgersNormalized L U V)
    (hUp : IsSpatiallyPeriodic N (U n))
    (hVp : IsSpatiallyPeriodic N (V ((n : ℤ) - 1))) :
    ∑ j ∈ Finset.range N, U ((n : ℤ) + 1) (j : ℤ) =
      ∑ j ∈ Finset.range N, U n (j : ℤ) := by
  have hf := isCRWBurgersNormalized_iff_flux.mp h
  have hXp : IsSpatiallyPeriodic N (crwBurgersFlux L U V n) := by
    rw [isSpatiallyPeriodic_iff] at hUp hVp ⊢
    intro j
    rw [crwBurgersFlux_apply, crwBurgersFlux_apply]
    have hj : j + (N : ℤ) - 1 = j - 1 + (N : ℤ) := by omega
    rw [hj, hUp (j - 1), hUp j, hVp j]
  have hstep : ∑ j ∈ Finset.range N, U ((n : ℤ) + 1) (j : ℤ) =
      ∑ j ∈ Finset.range N, U n (j : ℤ) +
        ∑ j ∈ Finset.range N, (crwBurgersFlux L U V n (j : ℤ) -
          crwBurgersFlux L U V n ((j : ℤ) + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hf n (j : ℤ)).1]
    abel
  rw [hstep, sum_range_sub_succ (crwBurgersFlux L U V n) N]
  have h0N : crwBurgersFlux L U V n (N : ℤ) = crwBurgersFlux L U V n 0 := by
    simpa [zero_add] using isSpatiallyPeriodic_iff.mp hXp 0
  rw [h0N, sub_self, add_zero]

/-- Time-invariance corollary of Theorem 4 (`main.tex:554`): under `N`-periodic boundary
conditions, `∑_{j=0}^{N-1} U_j^n = ∑_{j=0}^{N-1} U_j^0` for every `n : ℕ`. -/
theorem theorem_CQ_time_invariant [LinearOrder α] {L : α} {U V : ℤ → ℤ → α} {N : ℕ}
    (h : IsCRWBurgersNormalized L U V)
    (hUp : ∀ m : ℕ, IsSpatiallyPeriodic N (U m))
    (hVp : ∀ m : ℕ, IsSpatiallyPeriodic N (V m))
    (hVm1p : IsSpatiallyPeriodic N (V (-1))) (n : ℕ) :
    ∑ j ∈ Finset.range N, U n (j : ℤ) = ∑ j ∈ Finset.range N, U 0 (j : ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    have hVprev : IsSpatiallyPeriodic N (V ((k : ℤ) - 1)) := by
      cases k with
      | zero => simpa using hVm1p
      | succ m =>
        have hm : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [hm]
        exact hVp m
    rw [theorem_CQ h (hUp k) hVprev, ih]

end ConservationLaw

/-! ### Simple random walk reduction (`\tilde{V}_j^n = +\infty`) and `\tilde{V}_j^{-1} = 0` -/

/-- Simple random walk reduction (`main.tex:557-558`): when the inflow limit `\tilde{V}_j^{n-1}`
is non-binding (`min(U_{j-1}^n, L - U_j^n) ≤ \tilde{V}_j^{n-1}`), the flux reduces to the
standard Burgers cellular automaton flux `min(U_{j-1}^n, L - U_j^n)`. -/
theorem crwBurgersFlux_eq_standard_of_le {α : Type*} [AddCommGroup α] [LinearOrder α]
    {L : α} {U V : ℤ → ℤ → α} {n j : ℤ}
    (h : min (U n (j - 1)) (L - U n j) ≤ V (n - 1) j) :
    crwBurgersFlux L U V n j = min (U n (j - 1)) (L - U n j) := by
  rw [crwBurgersFlux_apply, ← min_assoc, min_eq_left h]

/-- Adjoining `⊤` (`+\infty`) for the simple random walk limit `\tilde{V}_j^{n-1} = +\infty`
(`main.tex:557`): `min(a, min(b, ⊤)) = min(a, b)` in `WithTop α`. -/
theorem crwBurgersFluxWithTop_top {α : Type*} [LinearOrder α] (a b : α) :
    min (a : WithTop α) (min (b : WithTop α) (⊤ : WithTop α)) = ((min a b : α) : WithTop α) := by
  rw [min_top_right, ← WithTop.coe_min]

section VNegOneZeroRegime

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Under `0 ≤ U_j^0 ≤ L` and `\tilde{V}_j^{-1} = 0`, the initial flux vanishes (`X_j^0 = 0`)
and `I_j^0 = \tilde{V}_j^0` (`main.tex:560`). -/
theorem crwBurgersInitialInv_of_vNeg1_zero {L : α} {U V : ℤ → ℤ → α} {j : ℤ}
    (hU_lo : 0 ≤ U 0 (j - 1)) (hU_hi : U 0 j ≤ L) (hVm1 : V (-1) j = 0) :
    crwBurgersInitialInv L U V j = V 0 j := by
  rw [crwBurgersInitialInv_apply, hVm1]
  have h1 : min (L - U 0 j) 0 = 0 := min_eq_right (sub_nonneg.mpr hU_hi)
  have h2 : min (U 0 (j - 1)) 0 = 0 := min_eq_right hU_lo
  rw [h1, h2, zero_add]

/-- Under `0 ≤ U_j^0 ≤ L` and `\tilde{V}_j^{-1} = 0`, the inflow-limit update reduces to
`\tilde{V}_j^n = \tilde{V}_j^0 - X_j^n` for all `n : ℕ` (`main.tex:564-570`). -/
theorem crwBurgers_v_eq_v0_sub_flux {L : α} {U V : ℤ → ℤ → α}
    (h : IsCRWBurgersNormalized L U V)
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, V (-1) j = 0) (n : ℕ) (j : ℤ) :
    V n j = V 0 j - crwBurgersFlux L U V n j := by
  rw [crwBurgers_v_eq_sub_flux h n j,
    crwBurgersInitialInv_of_vNeg1_zero (hU0 (j - 1)).1 (hU0 j).2 (hVm1 j)]

/-- Sharp non-strict inflow-limit bounds under `\tilde{V}_j^{-1} = 0` (correcting the strict `<`
in `main.tex:561`): `0 ≤ \tilde{V}_j^n ≤ \tilde{V}_j^0` for all `n : ℕ` and `j : ℤ`. -/
theorem crwBurgers_v_bounds_of_vNeg1_zero {L : α} {U V : ℤ → ℤ → α}
    (h : IsCRWBurgersNormalized L U V)
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, V (-1) j = 0)
    (hV0 : ∀ j : ℤ, 0 ≤ V 0 j) (n : ℕ) (j : ℤ) :
    0 ≤ V n j ∧ V n j ≤ V 0 j := by
  have hVm1_nonneg : ∀ k : ℤ, 0 ≤ V (-1) k := fun k ↦ by rw [hVm1 k]
  rcases theorem_I h hU0 hVm1_nonneg hV0 n j with ⟨_, _, hV_lo, hV_hi⟩
  rw [crwBurgersInitialInv_of_vNeg1_zero (hU0 (j - 1)).1 (hU0 j).2 (hVm1 j)] at hV_hi
  exact ⟨hV_lo, hV_hi⟩

/-- Inflow-limit dynamics under `0 ≤ U_j^0 ≤ L` and `\tilde{V}_j^{-1} = 0` (`main.tex:573`):
for all `n : ℕ` and `j : ℤ`,
`X_j^{n+1} = min(U_{j-1}^{n+1}, L - U_j^{n+1}, \tilde{V}_j^0 - X_j^n)`. -/
theorem crwBurgers_flux_succ_eq_sub_prev {L : α} {U V : ℤ → ℤ → α}
    (h : IsCRWBurgersNormalized L U V)
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, V (-1) j = 0) (n : ℕ) (j : ℤ) :
    crwBurgersFlux L U V ((n : ℤ) + 1) j =
      min (U ((n : ℤ) + 1) (j - 1))
        (min (L - U ((n : ℤ) + 1) j) (V 0 j - crwBurgersFlux L U V n j)) := by
  rw [crwBurgersFlux_apply, show (n : ℤ) + 1 - 1 = (n : ℤ) by omega,
    crwBurgers_v_eq_v0_sub_flux h hU0 hVm1 n j]

/-- Two-step bottleneck inequality under `\tilde{V}_j^{-1} = 0`: the sum of consecutive fluxes
entering site `j` satisfies `X_j^n + X_j^{n+1} ≤ \tilde{V}_j^0` for all `n : ℕ`. -/
theorem crwBurgers_two_step_flux_le {L : α} {U V : ℤ → ℤ → α}
    (h : IsCRWBurgersNormalized L U V)
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, V (-1) j = 0) (n : ℕ) (j : ℤ) :
    crwBurgersFlux L U V n j + crwBurgersFlux L U V ((n : ℤ) + 1) j ≤ V 0 j := by
  have hsum : V n j + crwBurgersFlux L U V n j = V 0 j := by
    rw [crwBurgers_v_add_flux_eq_initialInv h n j,
      crwBurgersInitialInv_of_vNeg1_zero (hU0 (j - 1)).1 (hU0 j).2 (hVm1 j)]
  have hX_le : crwBurgersFlux L U V ((n : ℤ) + 1) j ≤ V n j := by
    rw [crwBurgersFlux_apply]
    have hn : (n : ℤ) + 1 - 1 = (n : ℤ) := by omega
    rw [hn]
    exact (min_le_right _ _).trans (min_le_right _ _)
  calc
    crwBurgersFlux L U V n j + crwBurgersFlux L U V ((n : ℤ) + 1) j
        ≤ crwBurgersFlux L U V n j + V n j := add_le_add_right hX_le _
    _ = V 0 j := by rw [add_comm, hsum]

end VNegOneZeroRegime

/-- Counterexample to the literal strict inequality `0 < \tilde{V}_j^n` in `main.tex:561`: even
when `L = 1`, `N = 2`, `\tilde{V}_j^{-1} = 0`, and `\tilde{V}_j^0 = 1 > 0` for all `j`, the
inflow limit attains `\tilde{V}_1^1 = 0`. -/
theorem crwBurgers_vNeg1_zero_strict_pos_false :
    ∃ (U V : ℤ → ℤ → ℤ),
      IsCRWBurgersNormalized (1 : ℤ) U V ∧
      (∀ n : ℕ, IsSpatiallyPeriodic 2 (U n) ∧ IsSpatiallyPeriodic 2 (V n)) ∧
      (∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ 1) ∧
      (∀ j : ℤ, V (-1) j = 0) ∧
      (∀ j : ℤ, 0 < V 0 j ∧ V 0 j ≤ 1) ∧
      V 1 1 = 0 := by
  let u0 : ℤ → ℤ := fun j ↦ if j % 2 = 0 then 1 else 0
  let vNeg1 : ℤ → ℤ := fun _ ↦ 0
  let v0 : ℤ → ℤ := fun _ ↦ 1
  let U := crwBurgersTrajU (1 : ℤ) u0 vNeg1 v0
  let V := crwBurgersTrajV (1 : ℤ) u0 vNeg1 v0
  have hu0_per : IsSpatiallyPeriodic 2 u0 := by rw [isSpatiallyPeriodic_iff]; intro j; simp [u0]
  have hvNeg1_per : IsSpatiallyPeriodic 2 vNeg1 := by rw [isSpatiallyPeriodic_iff]; intro j; rfl
  have hv0_per : IsSpatiallyPeriodic 2 v0 := by rw [isSpatiallyPeriodic_iff]; intro j; rfl
  refine ⟨U, V, isCRWBurgersNormalized_traj 1 u0 vNeg1 v0,
    fun n ↦ isSpatiallyPeriodic_traj 1 hu0_per hvNeg1_per hv0_per n, ?_, ?_, ?_, ?_⟩
  · intro j; simp only [U, crwBurgersTrajU_zero, u0]; split_ifs <;> omega
  · intro j; simp [V, vNeg1]
  · intro j; simp [V, v0]
  · dsimp only [V]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, crwBurgersTrajV_nat]
    simp [u0, vNeg1, v0]

/-! ### Exhaustive verification of Table 1 (``, `L = 1`) -/

/-- The six local traffic-movement cases I--VI in Table 1 (`main.tex:581-640`). -/
inductive TrafficFlowCase : Type
  | caseI
  | caseII
  | caseIII
  | caseIV
  | caseV
  | caseVI
  deriving DecidableEq, Repr

/-- Classification of the 5-bit binary neighborhood `(U_{j-1}^n, U_j^n, U_{j+1}^n,
\tilde{V}_j^{n-1}, \tilde{V}_{j+1}^{n-1})` into Cases I--VI of Table 1. -/
def classifyTrafficCase (uL uC uR vC vR : Bool) : TrafficFlowCase :=
  match uL, uC, uR, vC, vR with
  | false, false, _, _, _ => .caseI
  | _, true, true, _, _ => .caseII
  | true, false, _, true, _ => .caseIII
  | _, true, false, _, true => .caseIV
  | true, false, _, false, _ => .caseV
  | _, true, false, _, false => .caseVI

/-- Definitional expansion of `classifyTrafficCase`. -/
theorem classifyTrafficCase_def (uL uC uR vC vR : Bool) :
    classifyTrafficCase uL uC uR vC vR =
      match uL, uC, uR, vC, vR with
      | false, false, _, _, _ => .caseI
      | _, true, true, _, _ => .caseII
      | true, false, _, true, _ => .caseIII
      | _, true, false, _, true => .caseIV
      | true, false, _, false, _ => .caseV
      | _, true, false, _, false => .caseVI := by
  unfold classifyTrafficCase; rfl

/-- Expected triple `(X_j^n, X_{j+1}^n, U_j^{n+1})` listed in Table 1 for each case I--VI. -/
def table1Expected : TrafficFlowCase → ℤ × ℤ × ℤ
  | .caseI => (0, 0, 0)
  | .caseII => (0, 0, 1)
  | .caseIII => (1, 0, 1)
  | .caseIV => (0, 1, 0)
  | .caseV => (0, 0, 0)
  | .caseVI => (0, 0, 1)

/-- Definitional expansion of `table1Expected`. -/
theorem table1Expected_def (c : TrafficFlowCase) :
    table1Expected c =
      match c with
      | .caseI => (0, 0, 0)
      | .caseII => (0, 0, 1)
      | .caseIII => (1, 0, 1)
      | .caseIV => (0, 1, 0)
      | .caseV => (0, 0, 0)
      | .caseVI => (0, 0, 1) := by
  unfold table1Expected; rfl

/-- Exhaustive verification of all 32 rows of Table 1 (``, `L = 1`): for every
binary combination `(U_{j-1}^n, U_j^n, U_{j+1}^n, \tilde{V}_j^{n-1}, \tilde{V}_{j+1}^{n-1})`, the
exact fluxes `(X_j^n, X_{j+1}^n)` and next state `U_j^{n+1}` match `table1Expected` for the
corresponding case I--VI. -/
theorem table1_verification (uL uC uR vC vR : Bool) :
    let b2z : Bool → ℤ := fun b ↦ if b then 1 else 0
    let xC := min (b2z uL) (min (1 - b2z uC) (b2z vC))
    let xR := min (b2z uC) (min (1 - b2z uR) (b2z vR))
    let uNext := b2z uC + xC - xR
    (xC, xR, uNext) = table1Expected (classifyTrafficCase uL uC uR vC vR) := by
  rw [classifyTrafficCase_def, table1Expected_def]
  cases uL <;> cases uC <;> cases uR <;> cases vC <;> cases vR <;> decide

/-! ### Density, flow, minimum capacity, and trapezoidal upper envelope -/

/-- Traffic density `ρ = (1 / (N * L)) * ∑_{j=0}^{N-1} U_j^n` (`main.tex:682`). -/
noncomputable def trafficDensity (N : ℕ) (L : ℝ) (U : ℤ → ℤ → ℝ) (n : ℤ) : ℝ :=
  (1 / ((N : ℝ) * L)) * ∑ j ∈ Finset.range N, U n (j : ℤ)

/-- Definitional expansion of `trafficDensity`. -/
theorem trafficDensity_def (N : ℕ) (L : ℝ) (U : ℤ → ℤ → ℝ) (n : ℤ) :
    trafficDensity N L U n = (1 / ((N : ℝ) * L)) * ∑ j ∈ Finset.range N, U n (j : ℤ) := by
  unfold trafficDensity; rfl

/-- Under spatial `N`-periodicity of `U n`, `trafficDensity` equals the `1, …, N` average. -/
theorem trafficDensity_eq_Icc {N : ℕ} {L : ℝ} {U : ℤ → ℤ → ℝ} {n : ℤ}
    (hUp : IsSpatiallyPeriodic N (U n)) :
    trafficDensity N L U n = (1 / ((N : ℝ) * L)) * ∑ j ∈ Finset.Icc 1 N, U n (j : ℤ) := by
  rw [trafficDensity_def, sum_Icc_one_eq_sum_range hUp]

/-- Average traffic flow `Q^n = (1 / (N * L)) * ∑_{j=0}^{N-1} X_{j+1}^n` (`main.tex:686`). -/
noncomputable def trafficFlow (N : ℕ) (L : ℝ) (U V : ℤ → ℤ → ℝ) (n : ℤ) : ℝ :=
  (1 / ((N : ℝ) * L)) * ∑ j ∈ Finset.range N, crwBurgersFlux L U V n ((j : ℤ) + 1)

/-- Definitional expansion of `trafficFlow`. -/
theorem trafficFlow_def (N : ℕ) (L : ℝ) (U V : ℤ → ℤ → ℝ) (n : ℤ) :
    trafficFlow N L U V n =
      (1 / ((N : ℝ) * L)) * ∑ j ∈ Finset.range N, crwBurgersFlux L U V n ((j : ℤ) + 1) := by
  unfold trafficFlow; rfl

/-- Under spatial `N`-periodicity of `U n` and `V (n - 1)`, `trafficFlow` equals the
`1, …, N` average of `X_{j+1}^n`. -/
theorem trafficFlow_eq_Icc {N : ℕ} {L : ℝ} {U V : ℤ → ℤ → ℝ} {n : ℤ}
    (hUp : IsSpatiallyPeriodic N (U n)) (hVp : IsSpatiallyPeriodic N (V (n - 1))) :
    trafficFlow N L U V n =
      (1 / ((N : ℝ) * L)) * ∑ j ∈ Finset.Icc 1 N, crwBurgersFlux L U V n ((j : ℤ) + 1) := by
  have hXp : IsSpatiallyPeriodic N (fun k ↦ crwBurgersFlux L U V n (k + 1)) := by
    rw [isSpatiallyPeriodic_iff] at hUp hVp ⊢
    intro k
    rw [crwBurgersFlux_apply, crwBurgersFlux_apply]
    have hk1 : k + (N : ℤ) + 1 - 1 = k + (N : ℤ) := by omega
    have hk2 : k + 1 - 1 = k := by omega
    have hk3 : k + (N : ℤ) + 1 = k + 1 + (N : ℤ) := by omega
    rw [hk1, hk2, hk3, hUp k, hUp (k + 1), hVp (k + 1)]
  rw [trafficFlow_def, sum_Icc_one_eq_sum_range hXp]

/-- Cesàro time-averaged traffic flow over `T` time steps `m = 0, …, T - 1`. -/
noncomputable def trafficCesaroFlow (N : ℕ) (L : ℝ) (U V : ℤ → ℤ → ℝ) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ m ∈ Finset.range T, trafficFlow N L U V (m : ℤ)

/-- Definitional expansion of `trafficCesaroFlow`. -/
theorem trafficCesaroFlow_def (N : ℕ) (L : ℝ) (U V : ℤ → ℤ → ℝ) (T : ℕ) :
    trafficCesaroFlow N L U V T =
      (1 / (T : ℝ)) * ∑ m ∈ Finset.range T, trafficFlow N L U V (m : ℤ) := by
  unfold trafficCesaroFlow; rfl

/-- Minimum initial inflow limit `\tilde{V}_{\min} := \min_{j=0,\dots,N-1} \tilde{V}_j^0`
(`main.tex:691`). -/
noncomputable def trafficVMin (N : ℕ) (hN : 0 < N) (V : ℤ → ℤ → ℝ) : ℝ :=
  (Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN.ne') (fun j ↦ V 0 (j : ℤ))

/-- Definitional expansion of `trafficVMin`. -/
theorem trafficVMin_def (N : ℕ) (hN : 0 < N) (V : ℤ → ℤ → ℝ) :
    trafficVMin N hN V =
      (Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN.ne') (fun j ↦ V 0 (j : ℤ)) := by
  unfold trafficVMin; rfl

/-- `trafficVMin N hN V` is bounded above by `V 0 j` for every `j < N`. -/
theorem trafficVMin_le {N : ℕ} (hN : 0 < N) (V : ℤ → ℤ → ℝ) {j : ℕ} (hj : j < N) :
    trafficVMin N hN V ≤ V 0 (j : ℤ) := by
  rw [trafficVMin_def]
  exact Finset.inf'_le (s := Finset.range N) (fun k ↦ V 0 (k : ℤ)) (Finset.mem_range.mpr hj)

/-- There exists a site `j ∈ {0, …, N - 1}` attaining `trafficVMin N hN V`. -/
theorem exists_eq_trafficVMin {N : ℕ} (hN : 0 < N) (V : ℤ → ℤ → ℝ) :
    ∃ j ∈ Finset.range N, trafficVMin N hN V = V 0 (j : ℤ) := by
  rw [trafficVMin_def]
  exact Finset.exists_mem_eq_inf' (Finset.nonempty_range_iff.mpr hN.ne') (fun k ↦ V 0 (k : ℤ))

/-- Density is conserved in time along any spatially `N`-periodic solution of `\eqref{udpb1}`. -/
theorem trafficDensity_const_in_time {N : ℕ} {L : ℝ} {U V : ℤ → ℤ → ℝ}
    (h : IsCRWBurgersNormalized L U V)
    (hUp : ∀ m : ℕ, IsSpatiallyPeriodic N (U m))
    (hVp : ∀ m : ℕ, IsSpatiallyPeriodic N (V m))
    (hVm1p : IsSpatiallyPeriodic N (V (-1))) (n : ℕ) :
    trafficDensity N L U n = trafficDensity N L U 0 := by
  rw [trafficDensity_def, trafficDensity_def, theorem_CQ_time_invariant h hUp hVp hVm1p n]

/-- When `N > 0`, `L > 0`, and `0 ≤ U_j^n ≤ L`, the density lies in `[0, 1]`. -/
theorem trafficDensity_mem_Icc {N : ℕ} {L : ℝ} {U : ℤ → ℤ → ℝ} {n : ℤ}
    (hN : 0 < N) (hL : 0 < L) (hU : ∀ j : ℤ, 0 ≤ U n j ∧ U n j ≤ L) :
    trafficDensity N L U n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [trafficDensity_def]
  have hNL : 0 < (N : ℝ) * L := mul_pos (Nat.cast_pos.mpr hN) hL
  refine ⟨?_, ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ (hU (j : ℤ)).1)
  · have hsum : ∑ j ∈ Finset.range N, U n (j : ℤ) ≤ (N : ℝ) * L := by
      calc
        ∑ j ∈ Finset.range N, U n (j : ℤ) ≤ ∑ _j ∈ Finset.range N, L :=
          Finset.sum_le_sum fun j _ ↦ (hU (j : ℤ)).2
        _ = (N : ℝ) * L := by simp
    calc
      (1 / ((N : ℝ) * L)) * ∑ j ∈ Finset.range N, U n (j : ℤ)
          ≤ (1 / ((N : ℝ) * L)) * ((N : ℝ) * L) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel hNL.ne'

/-- Average flow is nonnegative when `N > 0`, `L > 0`, `0 ≤ U_j^n ≤ L`, and
`0 ≤ \tilde{V}_j^{n-1}`. -/
theorem trafficFlow_nonneg {N : ℕ} {L : ℝ} {U V : ℤ → ℤ → ℝ} {n : ℤ}
    (hN : 0 < N) (hL : 0 < L) (hU : ∀ j : ℤ, 0 ≤ U n j ∧ U n j ≤ L)
    (hV : ∀ j : ℤ, 0 ≤ V (n - 1) j) :
    0 ≤ trafficFlow N L U V n := by
  rw [trafficFlow_def]
  have hNL : 0 < (N : ℝ) * L := mul_pos (Nat.cast_pos.mpr hN) hL
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  rw [crwBurgersFlux_apply]
  exact le_min (hU ((j : ℤ) + 1 - 1)).1 (le_min (sub_nonneg.mpr (hU ((j : ℤ) + 1)).2)
    (hV ((j : ℤ) + 1)))

/-- Free-flow upper bound: average flow never exceeds density (`Q^n ≤ ρ`). -/
theorem trafficFlow_le_density {N : ℕ} {L : ℝ} {U V : ℤ → ℤ → ℝ} {n : ℤ}
    (hN : 0 < N) (hL : 0 < L) :
    trafficFlow N L U V n ≤ trafficDensity N L U n := by
  rw [trafficFlow_def, trafficDensity_def]
  have hNL : 0 < (N : ℝ) * L := mul_pos (Nat.cast_pos.mpr hN) hL
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  rw [crwBurgersFlux_apply]
  have hj : (j : ℤ) + 1 - 1 = (j : ℤ) := by omega
  rw [hj]
  exact min_le_left _ _

/-- Congested-flow upper bound: under spatial `N`-periodicity of `U n`, average flow never
exceeds `1 - ρ`. -/
theorem trafficFlow_le_one_sub_density {N : ℕ} {L : ℝ} {U V : ℤ → ℤ → ℝ} {n : ℤ}
    (hN : 0 < N) (hL : 0 < L) (hUp : IsSpatiallyPeriodic N (U n)) :
    trafficFlow N L U V n ≤ 1 - trafficDensity N L U n := by
  rw [trafficFlow_def, trafficDensity_def]
  have hNL : 0 < (N : ℝ) * L := mul_pos (Nat.cast_pos.mpr hN) hL
  have hshift_U : ∑ j ∈ Finset.range N, U n ((j : ℤ) + 1) =
      ∑ j ∈ Finset.range N, U n (j : ℤ) := by
    have h1 := sum_range_shift_of_periodic hUp 1
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h1
    congr 1; omega
  have hsum : ∑ j ∈ Finset.range N, crwBurgersFlux L U V n ((j : ℤ) + 1) ≤
      (N : ℝ) * L - ∑ j ∈ Finset.range N, U n (j : ℤ) := by
    calc
      ∑ j ∈ Finset.range N, crwBurgersFlux L U V n ((j : ℤ) + 1)
          ≤ ∑ j ∈ Finset.range N, (L - U n ((j : ℤ) + 1)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [crwBurgersFlux_apply]
            exact (min_le_right _ _).trans (min_le_left _ _)
      _ = ∑ _j ∈ Finset.range N, L - ∑ j ∈ Finset.range N, U n ((j : ℤ) + 1) := by
          rw [Finset.sum_sub_distrib]
      _ = (N : ℝ) * L - ∑ j ∈ Finset.range N, U n (j : ℤ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hshift_U]
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / ((N : ℝ) * L) by positivity)
  calc
    (1 / ((N : ℝ) * L)) * ∑ j ∈ Finset.range N, crwBurgersFlux L U V n ((j : ℤ) + 1)
        ≤ (1 / ((N : ℝ) * L)) * ((N : ℝ) * L - ∑ j ∈ Finset.range N, U n (j : ℤ)) := hmul
    _ = (1 / ((N : ℝ) * L)) * ((N : ℝ) * L) -
          (1 / ((N : ℝ) * L)) * ∑ j ∈ Finset.range N, U n (j : ℤ) := mul_sub _ _ _
    _ = 1 - (1 / ((N : ℝ) * L)) * ∑ j ∈ Finset.range N, U n (j : ℤ) := by
        rw [one_div_mul_cancel hNL.ne']

/-- Exact site-to-site flux difference over `T` steps obtained from the conservation identity
`U_k^{m+1} - U_k^m = X_k^m - X_{k+1}^m`. -/
private lemma sum_flux_shift_eq {L : ℝ} {U V : ℤ → ℤ → ℝ}
    (h : IsCRWBurgersNormalized L U V) (j₀ : ℤ) (d T : ℕ) :
    ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) (j₀ + (d : ℤ)) =
      ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) j₀ +
        ∑ k ∈ Finset.range d, (U 0 (j₀ + (k : ℤ)) - U (T : ℤ) (j₀ + (k : ℤ))) := by
  have hf := isCRWBurgersNormalized_iff_flux.mp h
  have h1step : ∀ i : ℤ,
      ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) (i + 1) =
        ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) i + (U 0 i - U (T : ℤ) i) := by
    intro i
    have htelescope :
        ∑ m ∈ Finset.range T,
            (crwBurgersFlux L U V (m : ℤ) i - crwBurgersFlux L U V (m : ℤ) (i + 1)) =
          U (T : ℤ) i - U 0 i := by
      have hU_eq : ∀ m : ℕ,
          crwBurgersFlux L U V (m : ℤ) i - crwBurgersFlux L U V (m : ℤ) (i + 1) =
            U ((m : ℤ) + 1) i - U (m : ℤ) i := by
        intro m
        have := (hf m i).1
        linarith
      calc
        ∑ m ∈ Finset.range T,
            (crwBurgersFlux L U V (m : ℤ) i - crwBurgersFlux L U V (m : ℤ) (i + 1))
            = ∑ m ∈ Finset.range T, (U ((m : ℤ) + 1) i - U (m : ℤ) i) :=
              Finset.sum_congr rfl fun m _ ↦ hU_eq m
        _ = -(∑ m ∈ Finset.range T, (U (m : ℤ) i - U ((m : ℤ) + 1) i)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
        _ = -(U 0 i - U (T : ℤ) i) := by rw [sum_range_sub_succ (fun m ↦ U m i) T]
        _ = U (T : ℤ) i - U 0 i := by ring
    rw [Finset.sum_sub_distrib] at htelescope
    linarith
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc, h1step (j₀ + (k : ℤ)), ih]
    ring

/-- Twice the cumulative flux through any site `j₀` over `T` steps is bounded by
`T * \tilde{V}_{j₀}^0` under `\tilde{V}_j^{-1} = 0`. -/
private lemma two_mul_sum_flux_le {L : ℝ} {U V : ℤ → ℤ → ℝ}
    (h : IsCRWBurgersNormalized L U V)
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, V (-1) j = 0)
    (hV0 : ∀ j : ℤ, 0 ≤ V 0 j) (j₀ : ℤ) (T : ℕ) :
    2 * ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) j₀ ≤ (T : ℝ) * V 0 j₀ := by
  have hX0 : crwBurgersFlux L U V 0 j₀ = 0 := by
    rw [crwBurgersFlux_apply, show (0 : ℤ) - 1 = -1 by omega, hVm1 j₀]
    rw [min_eq_right (sub_nonneg.mpr (hU0 j₀).2), min_eq_right (hU0 (j₀ - 1)).1]
  have hX_le_V0 : ∀ m : ℕ, crwBurgersFlux L U V (m : ℤ) j₀ ≤ V 0 j₀ := by
    intro m
    have hV_nonneg := (crwBurgers_v_bounds_of_vNeg1_zero h hU0 hVm1 hV0 m j₀).1
    have hV_eq := crwBurgers_v_eq_v0_sub_flux h hU0 hVm1 m j₀
    linarith
  induction T using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      simp only [Finset.sum_range_one, Nat.cast_zero, hX0, mul_zero, Nat.cast_one, one_mul]
      exact hV0 j₀
    | k + 2 =>
      have hk := ih k (by omega)
      have hpair := crwBurgers_two_step_flux_le h hU0 hVm1 k j₀
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      push_cast
      linarith

/-- Rigorous bottleneck upper bound on the Cesàro time-averaged flow: for any site `j₀` (in
particular one attaining `trafficVMin`),
`trafficCesaroFlow N L U V T ≤ \tilde{V}_{j₀}^0 / (2 * L) + (N - 1) / (2 * T)`. -/
theorem trafficCesaroFlow_le_bottleneck {N T : ℕ} {L : ℝ} {U V : ℤ → ℤ → ℝ}
    (hN : 0 < N) (hL : 0 < L) (hT : 0 < T)
    (h : IsCRWBurgersNormalized L U V)
    (hUp : ∀ m : ℕ, IsSpatiallyPeriodic N (U m))
    (hVp : ∀ m : ℕ, IsSpatiallyPeriodic N (V m))
    (hVm1p : IsSpatiallyPeriodic N (V (-1)))
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, V (-1) j = 0)
    (hV0 : ∀ j : ℤ, 0 ≤ V 0 j) (j₀ : ℤ) :
    trafficCesaroFlow N L U V T ≤ V 0 j₀ / (2 * L) + ((N : ℝ) - 1) / (2 * (T : ℝ)) := by
  have hVm1_nonneg : ∀ j : ℤ, 0 ≤ V (-1) j := fun j ↦ by rw [hVm1 j]
  have hUT : ∀ j : ℤ, 0 ≤ U (T : ℤ) j ∧ U (T : ℤ) j ≤ L := fun j ↦
    let hI := theorem_I h hU0 hVm1_nonneg hV0 T j
    ⟨hI.1, hI.2.1⟩
  have hXp : ∀ m : ℕ, IsSpatiallyPeriodic N (crwBurgersFlux L U V (m : ℤ)) := by
    intro m
    rw [isSpatiallyPeriodic_iff]
    intro j
    rw [crwBurgersFlux_apply, crwBurgersFlux_apply]
    have hj : j + (N : ℤ) - 1 = j - 1 + (N : ℤ) := by omega
    have hVprev : IsSpatiallyPeriodic N (V ((m : ℤ) - 1)) := by
      cases m with
      | zero => simpa using hVm1p
      | succ r =>
        have hr : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
        rw [hr]; exact hVp r
    rw [hj, isSpatiallyPeriodic_iff.mp (hUp m) (j - 1), isSpatiallyPeriodic_iff.mp (hUp m) j,
      isSpatiallyPeriodic_iff.mp hVprev j]
  have hsum_space : ∀ m : ℕ,
      ∑ j ∈ Finset.range N, crwBurgersFlux L U V (m : ℤ) ((j : ℤ) + 1) =
        ∑ d ∈ Finset.range N, crwBurgersFlux L U V (m : ℤ) (j₀ + (d : ℤ)) := by
    intro m
    have h1 := sum_range_shift_of_periodic (hXp m) 1
    have h2 := sum_range_shift_of_periodic (hXp m) j₀
    rw [h2]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h1
    congr 1; omega
  have hdouble_eq :
      ∑ m ∈ Finset.range T,
          ∑ j ∈ Finset.range N, crwBurgersFlux L U V (m : ℤ) ((j : ℤ) + 1) =
        ∑ d ∈ Finset.range N,
          ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) (j₀ + (d : ℤ)) := by
    calc
      ∑ m ∈ Finset.range T,
          ∑ j ∈ Finset.range N, crwBurgersFlux L U V (m : ℤ) ((j : ℤ) + 1)
          = ∑ m ∈ Finset.range T,
              ∑ d ∈ Finset.range N, crwBurgersFlux L U V (m : ℤ) (j₀ + (d : ℤ)) :=
            Finset.sum_congr rfl fun m _ ↦ hsum_space m
      _ = ∑ d ∈ Finset.range N,
            ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) (j₀ + (d : ℤ)) :=
          Finset.sum_comm
  have hsite_bound : ∀ d : ℕ,
      ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) (j₀ + (d : ℤ)) ≤
        ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) j₀ + (d : ℝ) * L := by
    intro d
    rw [sum_flux_shift_eq h j₀ d T]
    have hdiff : ∑ k ∈ Finset.range d, (U 0 (j₀ + (k : ℤ)) - U (T : ℤ) (j₀ + (k : ℤ))) ≤
        (d : ℝ) * L := by
      calc
        ∑ k ∈ Finset.range d, (U 0 (j₀ + (k : ℤ)) - U (T : ℤ) (j₀ + (k : ℤ)))
            ≤ ∑ _k ∈ Finset.range d, L := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              linarith [(hU0 (j₀ + (k : ℤ))).2, (hUT (j₀ + (k : ℤ))).1]
        _ = (d : ℝ) * L := by simp
    linarith
  have hsum_d_all : ∀ n : ℕ, 2 * ∑ d ∈ Finset.range n, (d : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hsum_d : 2 * ∑ d ∈ Finset.range N, (d : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := hsum_d_all N
  have htotal :
      2 * ∑ m ∈ Finset.range T,
          ∑ j ∈ Finset.range N, crwBurgersFlux L U V (m : ℤ) ((j : ℤ) + 1) ≤
        (N : ℝ) * (T : ℝ) * V 0 j₀ + (N : ℝ) * ((N : ℝ) - 1) * L := by
    rw [hdouble_eq]
    have hsum1 :
        ∑ d ∈ Finset.range N,
            ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) (j₀ + (d : ℤ)) ≤
          (N : ℝ) * (∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) j₀) +
            (∑ d ∈ Finset.range N, (d : ℝ)) * L := by
      calc
        ∑ d ∈ Finset.range N,
            ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) (j₀ + (d : ℤ))
            ≤ ∑ d ∈ Finset.range N,
                (∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) j₀ + (d : ℝ) * L) :=
              Finset.sum_le_sum fun d _ ↦ hsite_bound d
        _ = (N : ℝ) * (∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) j₀) +
              (∑ d ∈ Finset.range N, (d : ℝ)) * L := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.sum_mul]
    have htwo := two_mul_sum_flux_le h hU0 hVm1 hV0 j₀ T
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hNtwo : 2 * ((N : ℝ) * ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) j₀) ≤
        (N : ℝ) * ((T : ℝ) * V 0 j₀) := by
      calc
        2 * ((N : ℝ) * ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) j₀)
            = (N : ℝ) * (2 * ∑ m ∈ Finset.range T, crwBurgersFlux L U V (m : ℤ) j₀) := by ring
        _ ≤ (N : ℝ) * ((T : ℝ) * V 0 j₀) := mul_le_mul_of_nonneg_left htwo hN_nonneg
    have hLterm : 2 * ((∑ d ∈ Finset.range N, (d : ℝ)) * L) = (N : ℝ) * ((N : ℝ) - 1) * L := by
      calc
        2 * ((∑ d ∈ Finset.range N, (d : ℝ)) * L)
            = (2 * ∑ d ∈ Finset.range N, (d : ℝ)) * L := by ring
        _ = (N : ℝ) * ((N : ℝ) - 1) * L := by rw [hsum_d]
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hden : 0 < 2 * (T : ℝ) * ((N : ℝ) * L) := by positivity
  rw [trafficCesaroFlow_def]
  simp only [trafficFlow_def, ← Finset.mul_sum]
  have hrewrite :
      (1 / (T : ℝ)) * ((1 / ((N : ℝ) * L)) *
          ∑ m ∈ Finset.range T,
            ∑ j ∈ Finset.range N, crwBurgersFlux L U V (m : ℤ) ((j : ℤ) + 1)) =
        (2 * ∑ m ∈ Finset.range T,
            ∑ j ∈ Finset.range N, crwBurgersFlux L U V (m : ℤ) ((j : ℤ) + 1)) /
          (2 * (T : ℝ) * ((N : ℝ) * L)) := by
    field_simp
  rw [hrewrite]
  calc
    (2 * ∑ m ∈ Finset.range T,
        ∑ j ∈ Finset.range N, crwBurgersFlux L U V (m : ℤ) ((j : ℤ) + 1)) /
      (2 * (T : ℝ) * ((N : ℝ) * L))
        ≤ ((N : ℝ) * (T : ℝ) * V 0 j₀ + (N : ℝ) * ((N : ℝ) - 1) * L) /
            (2 * (T : ℝ) * ((N : ℝ) * L)) := div_le_div_of_nonneg_right htotal hden.le
    _ = V 0 j₀ / (2 * L) + ((N : ℝ) - 1) / (2 * (T : ℝ)) := by
        field_simp

/-- Trapezoidal fundamental-diagram envelope `q(ρ) = min(ρ, 1 - ρ, \tilde{V}_{\min} / (2 * L))`
(`main.tex:760-775`). -/
noncomputable def trapezoidalFundamentalDiagram (vMin L ρ : ℝ) : ℝ :=
  min ρ (min (1 - ρ) (vMin / (2 * L)))

/-- Definitional expansion of `trapezoidalFundamentalDiagram`. -/
theorem trapezoidalFundamentalDiagram_def (vMin L ρ : ℝ) :
    trapezoidalFundamentalDiagram vMin L ρ = min ρ (min (1 - ρ) (vMin / (2 * L))) := by
  unfold trapezoidalFundamentalDiagram; rfl

/-- The two phase-transition corner points of `trapezoidalFundamentalDiagram vMin L` occur at
`(ρ_*, q_*)` and `(1 - ρ_*, q_*)` with `ρ_* = q_* = vMin / (2 * L)` whenever `0 < L` and
`0 ≤ vMin ≤ L` (`main.tex:771-774`). -/
theorem trapezoidalFundamentalDiagram_corners {vMin L : ℝ} (hL : 0 < L)
    (hv_lo : 0 ≤ vMin) (hv_hi : vMin ≤ L) :
    let qStar := vMin / (2 * L)
    0 ≤ qStar ∧ qStar ≤ 1 / 2 ∧
      trapezoidalFundamentalDiagram vMin L qStar = qStar ∧
      trapezoidalFundamentalDiagram vMin L (1 - qStar) = qStar ∧
      (∀ ρ ∈ Set.Icc (0 : ℝ) qStar, trapezoidalFundamentalDiagram vMin L ρ = ρ) ∧
      (∀ ρ ∈ Set.Icc qStar (1 - qStar), trapezoidalFundamentalDiagram vMin L ρ = qStar) ∧
      (∀ ρ ∈ Set.Icc (1 - qStar) 1, trapezoidalFundamentalDiagram vMin L ρ = 1 - ρ) := by
  intro qStar
  have hq_lo : 0 ≤ qStar := by dsimp [qStar]; positivity
  have hq_hi : qStar ≤ 1 / 2 := by
    dsimp [qStar]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨hq_lo, hq_hi, ?_, ?_, ?_, ?_, ?_⟩
  · rw [trapezoidalFundamentalDiagram_def]
    have h1 : qStar ≤ 1 - qStar := by linarith
    rw [min_eq_right h1, min_self]
  · rw [trapezoidalFundamentalDiagram_def]
    have h1 : qStar ≤ 1 - qStar := by linarith
    rw [sub_sub_cancel, min_self, min_eq_right h1]
  · intro ρ hρ
    rw [trapezoidalFundamentalDiagram_def]
    have h1 : ρ ≤ 1 - ρ := by linarith [hρ.2]
    exact min_eq_left (le_min h1 hρ.2)
  · intro ρ hρ
    rw [trapezoidalFundamentalDiagram_def]
    have h1 : qStar ≤ 1 - ρ := by linarith [hρ.2]
    rw [min_eq_right h1, min_eq_right hρ.1]
  · intro ρ hρ
    rw [trapezoidalFundamentalDiagram_def]
    have h1 : 1 - ρ ≤ qStar := by linarith [hρ.1]
    have h2 : 1 - ρ ≤ ρ := by linarith [hρ.1]
    rw [min_eq_left h1, min_eq_right h2]

/-- Any Cesàro time-average limit `q` of the periodic traffic flow under `\tilde{V}_j^{-1} = 0`
is bounded above by `trapezoidalFundamentalDiagram (V 0 j₀) L ρ` for every site `j₀`. -/
theorem tendsto_trafficCesaroFlow_le_trapezoidal {N : ℕ} {L q : ℝ} {U V : ℤ → ℤ → ℝ}
    (hN : 0 < N) (hL : 0 < L)
    (h : IsCRWBurgersNormalized L U V)
    (hUp : ∀ m : ℕ, IsSpatiallyPeriodic N (U m))
    (hVp : ∀ m : ℕ, IsSpatiallyPeriodic N (V m))
    (hVm1p : IsSpatiallyPeriodic N (V (-1)))
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, V (-1) j = 0)
    (hV0 : ∀ j : ℤ, 0 ≤ V 0 j)
    (hq : Tendsto (trafficCesaroFlow N L U V) atTop (nhds q)) (j₀ : ℤ) :
    q ≤ trapezoidalFundamentalDiagram (V 0 j₀) L (trafficDensity N L U 0) := by
  rw [trapezoidalFundamentalDiagram_def]
  have hces_le_rho : ∀ T : ℕ, 0 < T →
      trafficCesaroFlow N L U V T ≤ trafficDensity N L U 0 := by
    intro T hT
    rw [trafficCesaroFlow_def]
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    calc
      (1 / (T : ℝ)) * ∑ m ∈ Finset.range T, trafficFlow N L U V (m : ℤ)
          ≤ (1 / (T : ℝ)) * ∑ _m ∈ Finset.range T, trafficDensity N L U 0 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
            exact (trafficFlow_le_density hN hL).trans
              (trafficDensity_const_in_time h hUp hVp hVm1p m).le
      _ = (1 / (T : ℝ)) * ((T : ℝ) * trafficDensity N L U 0) := by simp
      _ = trafficDensity N L U 0 := by field_simp
  have hces_le_one_sub : ∀ T : ℕ, 0 < T →
      trafficCesaroFlow N L U V T ≤ 1 - trafficDensity N L U 0 := by
    intro T hT
    rw [trafficCesaroFlow_def]
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    calc
      (1 / (T : ℝ)) * ∑ m ∈ Finset.range T, trafficFlow N L U V (m : ℤ)
          ≤ (1 / (T : ℝ)) * ∑ _m ∈ Finset.range T, (1 - trafficDensity N L U 0) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (by positivity)
            have h1 := trafficFlow_le_one_sub_density (V := V) hN hL (hUp m)
            rwa [trafficDensity_const_in_time h hUp hVp hVm1p m] at h1
      _ = (1 / (T : ℝ)) * ((T : ℝ) * (1 - trafficDensity N L U 0)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 1 - trafficDensity N L U 0 := by rw [one_div, inv_mul_cancel_left₀ hTpos.ne']
  have hq1 : q ≤ trafficDensity N L U 0 :=
    le_of_tendsto hq (eventually_atTop.mpr ⟨1, fun T hT ↦ hces_le_rho T (by omega)⟩)
  have hq2 : q ≤ 1 - trafficDensity N L U 0 :=
    le_of_tendsto hq (eventually_atTop.mpr ⟨1, fun T hT ↦ hces_le_one_sub T (by omega)⟩)
  have hlim_bot :
      Tendsto (fun T : ℕ ↦ V 0 j₀ / (2 * L) + ((N : ℝ) - 1) / (2 * (T : ℝ)))
        atTop (nhds (V 0 j₀ / (2 * L))) := by
    have hinv : Tendsto (fun T : ℕ ↦ ((N : ℝ) - 1) / (2 * (T : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun T : ℕ ↦ ((N : ℝ) - 1) / 2 * ((T : ℝ)⁻¹)) atTop (nhds 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          (tendsto_const_nhds (x := ((N : ℝ) - 1) / 2)).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine h1.congr fun T ↦ ?_
      ring
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hq3 : q ≤ V 0 j₀ / (2 * L) :=
    le_of_tendsto_of_tendsto hq hlim_bot
      (eventually_atTop.mpr ⟨1, fun T hT ↦
        trafficCesaroFlow_le_bottleneck hN hL (by omega) h hUp hVp hVm1p hU0 hVm1 hV0 j₀⟩)
  exact le_min hq1 (le_min hq2 hq3)

/-- Any Cesàro time-average limit `q` of the periodic traffic flow under `\tilde{V}_j^{-1} = 0`
is bounded above by `trapezoidalFundamentalDiagram (trafficVMin N hN V) L (trafficDensity N L U 0)`.
-/
theorem tendsto_trafficCesaroFlow_le_trapezoidal_vMin {N : ℕ} {L q : ℝ} {U V : ℤ → ℤ → ℝ}
    (hN : 0 < N) (hL : 0 < L)
    (h : IsCRWBurgersNormalized L U V)
    (hUp : ∀ m : ℕ, IsSpatiallyPeriodic N (U m))
    (hVp : ∀ m : ℕ, IsSpatiallyPeriodic N (V m))
    (hVm1p : IsSpatiallyPeriodic N (V (-1)))
    (hU0 : ∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ L)
    (hVm1 : ∀ j : ℤ, V (-1) j = 0)
    (hV0 : ∀ j : ℤ, 0 ≤ V 0 j)
    (hq : Tendsto (trafficCesaroFlow N L U V) atTop (nhds q)) :
    q ≤ trapezoidalFundamentalDiagram (trafficVMin N hN V) L (trafficDensity N L U 0) := by
  rcases exists_eq_trafficVMin hN V with ⟨j₀, _, hj₀⟩
  rw [hj₀]
  exact tendsto_trafficCesaroFlow_le_trapezoidal hN hL h hUp hVp hVm1p hU0 hVm1 hV0 hq (j₀ : ℤ)

/-! ### Two-phase fundamental diagram derivation and piecewise formula (`main.tex:735-775`) -/

/-- Two-phase macroscopic density `ρ = ρ_J * x + ρ_F * (1 - x)` (`main.tex:736`). -/
noncomputable def twoPhaseDensity (rhoF rhoJ x : ℝ) : ℝ :=
  rhoJ * x + rhoF * (1 - x)

/-- Definitional expansion of `twoPhaseDensity`. -/
theorem twoPhaseDensity_def (rhoF rhoJ x : ℝ) :
    twoPhaseDensity rhoF rhoJ x = rhoJ * x + rhoF * (1 - x) := by
  unfold twoPhaseDensity; rfl

/-- Two-phase macroscopic flow `Q = ρ_J * v_J * x + ρ_F * v_F * (1 - x)` (`\eqref{Q0}`,
`main.tex:737`). -/
noncomputable def twoPhaseFlow (rhoF rhoJ vF vJ x : ℝ) : ℝ :=
  rhoJ * vJ * x + rhoF * vF * (1 - x)

/-- Definitional expansion of `twoPhaseFlow`. -/
theorem twoPhaseFlow_def (rhoF rhoJ vF vJ x : ℝ) :
    twoPhaseFlow rhoF rhoJ vF vJ x = rhoJ * vJ * x + rhoF * vF * (1 - x) := by
  unfold twoPhaseFlow; rfl

/-- Case (i) free-flow regime (`x = 0`, `v_F = 1`, `main.tex:740`): `ρ = ρ_F` and `Q = ρ_F`. -/
theorem twoPhaseFlow_caseI (rhoF rhoJ vJ : ℝ) :
    twoPhaseDensity rhoF rhoJ 0 = rhoF ∧ twoPhaseFlow rhoF rhoJ 1 vJ 0 = rhoF := by
  rw [twoPhaseDensity_def, twoPhaseFlow_def]
  constructor <;> ring

/-- Mixed-phase jam density identity `\rho_J = (2L - \tilde{V}_{\min}) / (2L) = 1 - \rho_F`
(`\eqref{rho_J}`, `main.tex:745`). -/
theorem twoPhase_rhoJ_eq_one_sub_rhoF {vMin L : ℝ} (hL : L ≠ 0) :
    (2 * L - vMin) / (2 * L) = 1 - vMin / (2 * L) := by
  field_simp

/-- Free-flow velocity identity `v_F = \tilde{V}_{\min} / \tilde{V}_{\min} = 1` (`\eqref{V_J}`,
`main.tex:749`). -/
theorem twoPhase_vF_eq_one {vMin : ℝ} (hv : vMin ≠ 0) :
    vMin / vMin = 1 :=
  div_self hv

/-- Mixed-phase jam velocity identity `v_J = \tilde{V}_{\min} / (2L - \tilde{V}_{\min}) =
(\tilde{V}_{\min} / (2L)) / (1 - \tilde{V}_{\min} / (2L))` (`\eqref{V_J}`, `main.tex:750`). -/
theorem twoPhase_vJ_eq_div {vMin L : ℝ} (hL : L ≠ 0) (hv : vMin ≠ 2 * L) :
    vMin / (2 * L - vMin) = (vMin / (2 * L)) / (1 - vMin / (2 * L)) := by
  have hsub : 2 * L - vMin ≠ 0 := sub_ne_zero.mpr hv.symm
  field_simp

/-- Case (ii) mixed free/jam flow (`main.tex:752-755`): under `\eqref{rho_J}` and `\eqref{V_J}`,
the two-phase flow equals `\tilde{V}_{\min} / (2L)` independently of the jam-length fraction `x`.
-/
theorem twoPhaseFlow_caseII {vMin L : ℝ} (hL : L ≠ 0) (hv : vMin ≠ 2 * L) (x : ℝ) :
    twoPhaseFlow (vMin / (2 * L)) ((2 * L - vMin) / (2 * L)) 1 (vMin / (2 * L - vMin)) x =
      vMin / (2 * L) := by
  rw [twoPhaseFlow_def]
  have hsub : 2 * L - vMin ≠ 0 := sub_ne_zero.mpr hv.symm
  field_simp
  ring

/-- In Case (ii), when `0 < L` and `vMin < L`, the interpolated density
`twoPhaseDensity (vMin / (2 * L)) (1 - vMin / (2 * L)) x` lies in
`[vMin / (2 * L), 1 - vMin / (2 * L)]` if and only if `x ∈ [0, 1]`. -/
theorem twoPhaseDensity_caseII_mem_Icc_iff {vMin L : ℝ} (hL : 0 < L) (hv : vMin < L) (x : ℝ) :
    twoPhaseDensity (vMin / (2 * L)) (1 - vMin / (2 * L)) x ∈
        Set.Icc (vMin / (2 * L)) (1 - vMin / (2 * L)) ↔
      x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [twoPhaseDensity_def]
  have hdiff : 0 < 1 - vMin / L := by
    rw [sub_pos, div_lt_one hL]
    exact hv
  have hlin : (1 - vMin / (2 * L)) * x + vMin / (2 * L) * (1 - x) =
      vMin / (2 * L) + (1 - vMin / L) * x := by
    have hL0 : L ≠ 0 := hL.ne'
    field_simp
    ring
  rw [Set.mem_Icc, Set.mem_Icc, hlin]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · have h0 : 0 ≤ (1 - vMin / L) * x := by linarith
      exact nonneg_of_mul_nonneg_right h0 hdiff
    · have h1 : (1 - vMin / L) * x ≤ (1 - vMin / L) * 1 := by
        have hupper : 1 - vMin / (2 * L) = vMin / (2 * L) + (1 - vMin / L) := by
          have hL0 : L ≠ 0 := hL.ne'
          field_simp
          ring
        linarith
      exact le_of_mul_le_mul_left h1 hdiff
  · rintro ⟨hx0, hx1⟩
    refine ⟨?_, ?_⟩
    · have h0 : 0 ≤ (1 - vMin / L) * x := mul_nonneg hdiff.le hx0
      linarith
    · have h1 : (1 - vMin / L) * x ≤ (1 - vMin / L) * 1 := mul_le_mul_of_nonneg_left hx1 hdiff.le
      have hupper : 1 - vMin / (2 * L) = vMin / (2 * L) + (1 - vMin / L) := by
        have hL0 : L ≠ 0 := hL.ne'
        field_simp
        ring
      linarith

/-- Counterexample to the literal Case (iii) identity `rhoJ * (vMin / (2 * L - vMin)) = 1 - rhoJ`
printed in `main.tex:758`: for `L = 2`, `vMin = 1`, and pure-jam density `rhoJ = 1`, the left-hand
side is `1 / 3` whereas `1 - rhoJ = 0`. -/
theorem twoPhaseFlow_caseIII_literal_false :
    let L : ℝ := 2
    let vMin : ℝ := 1
    let rhoJ : ℝ := 1
    rhoJ * (vMin / (2 * L - vMin)) ≠ 1 - rhoJ := by
  norm_num

/-- Exact locus where the literal Case (iii) formula `main.tex:758` holds: for `0 < L` and
`vMin < 2 * L`, `rhoJ * (vMin / (2 * L - vMin)) = 1 - rhoJ` holds if and only if `rhoJ` equals
the mixed-phase corner density `(2 * L - vMin) / (2 * L)`. -/
theorem twoPhaseFlow_caseIII_eq_iff {vMin L : ℝ} (hL : 0 < L) (hv : vMin < 2 * L) (rhoJ : ℝ) :
    rhoJ * (vMin / (2 * L - vMin)) = 1 - rhoJ ↔ rhoJ = (2 * L - vMin) / (2 * L) := by
  have hden : 0 < 2 * L - vMin := sub_pos.mpr hv
  have h2L : (0 : ℝ) < 2 * L := by positivity
  have hmul : rhoJ * (vMin / (2 * L - vMin)) = 1 - rhoJ ↔ rhoJ * (2 * L) = 2 * L - vMin := by
    rw [← mul_div_assoc, div_eq_iff hden.ne']
    constructor <;> intro h <;> linarith
  rw [hmul, eq_div_iff h2L.ne']

/-- Sharp Case (iii) identity (`x = 1`): using the pure-jam velocity `v_J = (1 - ρ_J) / ρ_J`
(with `ρ_J ≠ 0`) gives `twoPhaseFlow rhoF rhoJ vF ((1 - rhoJ) / rhoJ) 1 = 1 - rhoJ`. -/
theorem twoPhaseFlow_caseIII_repaired {rhoJ : ℝ} (hρ : rhoJ ≠ 0) (rhoF vF : ℝ) :
    twoPhaseFlow rhoF rhoJ vF ((1 - rhoJ) / rhoJ) 1 = 1 - rhoJ := by
  rw [twoPhaseFlow_def]
  field_simp
  ring

/-- Piecewise fundamental diagram (`main.tex:760-770`) with phase-transition thresholds
`\tilde{V}_{\min} / (2 * L)` and `1 - \tilde{V}_{\min} / (2 * L)`. -/
noncomputable def piecewiseFundamentalDiagram (vMin L ρ : ℝ) : ℝ :=
  if ρ ≤ vMin / (2 * L) then ρ
  else if ρ ≤ 1 - vMin / (2 * L) then vMin / (2 * L)
  else 1 - ρ

/-- Definitional expansion of `piecewiseFundamentalDiagram`. -/
theorem piecewiseFundamentalDiagram_def (vMin L ρ : ℝ) :
    piecewiseFundamentalDiagram vMin L ρ =
      if ρ ≤ vMin / (2 * L) then ρ
      else if ρ ≤ 1 - vMin / (2 * L) then vMin / (2 * L)
      else 1 - ρ := by
  unfold piecewiseFundamentalDiagram; rfl

/-- Equivalence between `trapezoidalFundamentalDiagram` and `piecewiseFundamentalDiagram`
whenever `0 < L` and `0 ≤ vMin ≤ L`. -/
theorem trapezoidalFundamentalDiagram_eq_piecewise {vMin L : ℝ}
    (hL : 0 < L) (hv_lo : 0 ≤ vMin) (hv_hi : vMin ≤ L) (ρ : ℝ) :
    trapezoidalFundamentalDiagram vMin L ρ = piecewiseFundamentalDiagram vMin L ρ := by
  have hcorners := trapezoidalFundamentalDiagram_corners hL hv_lo hv_hi
  rw [piecewiseFundamentalDiagram_def]
  split_ifs with h1 h2
  · by_cases h0 : 0 ≤ ρ
    · exact hcorners.2.2.2.2.1 ρ ⟨h0, h1⟩
    · rw [trapezoidalFundamentalDiagram_def]
      have h1' : ρ ≤ 1 - ρ := by linarith
      exact min_eq_left (le_min h1' h1)
  · exact hcorners.2.2.2.2.2.1 ρ ⟨(lt_of_not_ge h1).le, h2⟩
  · by_cases h3 : ρ ≤ 1
    · exact hcorners.2.2.2.2.2.2 ρ ⟨(lt_of_not_ge h2).le, h3⟩
    · rw [trapezoidalFundamentalDiagram_def]
      have h4 : 1 - ρ ≤ vMin / (2 * L) := by linarith [hcorners.1]
      have h5 : 1 - ρ ≤ ρ := by linarith
      rw [min_eq_left h4, min_eq_right h5]

/-- Two-phase fundamental-diagram derivation (`main.tex:735-775`): for `0 < L`, `0 ≤ vMin ≤ L`,
and `0 ≤ ρ ≤ 1`, each of the three regimes (i) free flow `0 ≤ ρ ≤ vMin / (2 * L)`,
(ii) mixed flow `vMin / (2 * L) ≤ ρ ≤ 1 - vMin / (2 * L)`, and
(iii) pure jam flow `1 - vMin / (2 * L) ≤ ρ ≤ 1` realizes `trapezoidalFundamentalDiagram vMin L ρ`
and `piecewiseFundamentalDiagram vMin L ρ` via `twoPhaseDensity` and `twoPhaseFlow`. -/
theorem fundamentalDiagram_of_twoPhase_regimes {vMin L ρ : ℝ}
    (hL : 0 < L) (hv_lo : 0 ≤ vMin) (hv_hi : vMin ≤ L)
    (hρ_lo : 0 ≤ ρ) (hρ_hi : ρ ≤ 1) :
    let qStar := vMin / (2 * L)
    (ρ ≤ qStar → ∀ rhoJ vJ : ℝ,
      twoPhaseDensity ρ rhoJ 0 = ρ ∧
      twoPhaseFlow ρ rhoJ 1 vJ 0 = trapezoidalFundamentalDiagram vMin L ρ ∧
      trapezoidalFundamentalDiagram vMin L ρ = piecewiseFundamentalDiagram vMin L ρ) ∧
    (qStar ≤ ρ → ρ ≤ 1 - qStar → ∃ x ∈ Set.Icc (0 : ℝ) 1,
      twoPhaseDensity qStar (1 - qStar) x = ρ ∧
      twoPhaseFlow qStar (1 - qStar) 1 (vMin / (2 * L - vMin)) x =
        trapezoidalFundamentalDiagram vMin L ρ ∧
      trapezoidalFundamentalDiagram vMin L ρ = piecewiseFundamentalDiagram vMin L ρ) ∧
    (1 - qStar ≤ ρ → ∀ rhoF vF : ℝ,
      twoPhaseDensity rhoF ρ 1 = ρ ∧
      twoPhaseFlow rhoF ρ vF ((1 - ρ) / ρ) 1 = trapezoidalFundamentalDiagram vMin L ρ ∧
      trapezoidalFundamentalDiagram vMin L ρ = piecewiseFundamentalDiagram vMin L ρ) := by
  intro qStar
  have hcorners := trapezoidalFundamentalDiagram_corners hL hv_lo hv_hi
  have hpw : trapezoidalFundamentalDiagram vMin L ρ = piecewiseFundamentalDiagram vMin L ρ :=
    trapezoidalFundamentalDiagram_eq_piecewise hL hv_lo hv_hi ρ
  refine ⟨?_, ?_, ?_⟩
  · intro hρ rhoJ vJ
    rcases twoPhaseFlow_caseI ρ rhoJ vJ with ⟨hd, hf⟩
    have htrap : trapezoidalFundamentalDiagram vMin L ρ = ρ :=
      hcorners.2.2.2.2.1 ρ ⟨hρ_lo, hρ⟩
    exact ⟨hd, by rw [hf, htrap], hpw⟩
  · intro hlo hhi
    have htrap : trapezoidalFundamentalDiagram vMin L ρ = qStar :=
      hcorners.2.2.2.2.2.1 ρ ⟨hlo, hhi⟩
    have hv_ne : vMin ≠ 2 * L := by linarith
    have hflow : ∀ x : ℝ,
        twoPhaseFlow qStar (1 - qStar) 1 (vMin / (2 * L - vMin)) x = qStar := by
      intro x
      have hrhoJ : 1 - qStar = (2 * L - vMin) / (2 * L) :=
        (twoPhase_rhoJ_eq_one_sub_rhoF hL.ne').symm
      rw [hrhoJ]
      exact twoPhaseFlow_caseII hL.ne' hv_ne x
    by_cases hv_lt : vMin < L
    · have hden : 0 < 1 - vMin / L := by
        rw [sub_pos, div_lt_one hL]
        exact hv_lt
      refine ⟨(ρ - qStar) / (1 - vMin / L), ?_, ?_, ?_, hpw⟩
      · have hdiff : 1 - 2 * qStar = 1 - vMin / L := by
          dsimp [qStar]
          field_simp [hL.ne']
        refine ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le, (div_le_one hden).mpr ?_⟩
        linarith
      · rw [twoPhaseDensity_def]
        have hL0 : L ≠ 0 := hL.ne'
        have hden0 : 1 - vMin / L ≠ 0 := hden.ne'
        dsimp [qStar]
        field_simp
        ring
      · rw [hflow, htrap]
    · have hv_eq : vMin = L := le_antisymm hv_hi (le_of_not_gt hv_lt)
      have hq_half : qStar = 1 / 2 := by
        dsimp [qStar]
        rw [hv_eq]
        field_simp [hL.ne']
      have hρ_eq : ρ = 1 / 2 := by linarith
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, ?_, hpw⟩
      · rw [twoPhaseDensity_def, hq_half, hρ_eq]
        ring
      · rw [hflow, htrap]
  · intro hρ rhoF vF
    have hq_hi : qStar ≤ 1 / 2 := hcorners.2.1
    have hρ_ne : ρ ≠ 0 := by linarith
    have htrap : trapezoidalFundamentalDiagram vMin L ρ = 1 - ρ :=
      hcorners.2.2.2.2.2.2 ρ ⟨hρ, hρ_hi⟩
    refine ⟨?_, ?_, hpw⟩
    · rw [twoPhaseDensity_def]
      ring
    · rw [twoPhaseFlow_caseIII_repaired hρ_ne rhoF vF, htrap]

/-! ### Non-vacuity witness for Section 5 traffic flow -/

/-- Non-vacuity witness: a 4-site periodic road with capacity `L = 2`, density `ρ = 1 / 2`, and
bottleneck `trafficVMin 4 _ V = 1 < 2` satisfies all hypotheses of `theorem_CQ`,
`crwBurgers_v_bounds_of_vNeg1_zero`, and `trafficCesaroFlow_le_bottleneck`. -/
theorem exists_nontrivial_traffic_flow :
    ∃ (U V : ℤ → ℤ → ℝ),
      IsCRWBurgersNormalized (2 : ℝ) U V ∧
      (∀ n : ℕ, IsSpatiallyPeriodic 4 (U n) ∧ IsSpatiallyPeriodic 4 (V n)) ∧
      IsSpatiallyPeriodic 4 (V (-1)) ∧
      (∀ j : ℤ, 0 ≤ U 0 j ∧ U 0 j ≤ 2) ∧
      (∀ j : ℤ, V (-1) j = 0) ∧
      (∀ j : ℤ, 0 ≤ V 0 j) ∧
      V 0 0 = 1 ∧
      trafficVMin 4 (by decide) V = 1 ∧
      trafficDensity 4 2 U 0 = 1 / 2 := by
  let u0 : ℤ → ℝ := fun j ↦ if j % 4 = 0 ∨ j % 4 = 1 then 2 else 0
  let vNeg1 : ℤ → ℝ := fun _ ↦ 0
  let v0 : ℤ → ℝ := fun j ↦ if j % 4 = 0 then 1 else 2
  let U := crwBurgersTrajU (2 : ℝ) u0 vNeg1 v0
  let V := crwBurgersTrajV (2 : ℝ) u0 vNeg1 v0
  have hu0_per : IsSpatiallyPeriodic 4 u0 := by rw [isSpatiallyPeriodic_iff]; intro j; simp [u0]
  have hvNeg1_per : IsSpatiallyPeriodic 4 vNeg1 := by rw [isSpatiallyPeriodic_iff]; intro j; rfl
  have hv0_per : IsSpatiallyPeriodic 4 v0 := by rw [isSpatiallyPeriodic_iff]; intro j; simp [v0]
  refine ⟨U, V, isCRWBurgersNormalized_traj 2 u0 vNeg1 v0,
    fun n ↦ isSpatiallyPeriodic_traj 2 hu0_per hvNeg1_per hv0_per n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isSpatiallyPeriodic_iff]; intro j; simp [V, vNeg1]
  · intro j; simp only [U, crwBurgersTrajU_zero, u0]; split_ifs <;> norm_num
  · intro j; simp [V, vNeg1]
  · intro j; simp only [V, crwBurgersTrajV_zero, v0]; split_ifs <;> norm_num
  · simp [V, v0]
  · refine le_antisymm ?_ ?_
    · calc
        trafficVMin 4 (by decide) V ≤ V 0 (0 : ℕ) := trafficVMin_le (by decide) V (by decide)
        _ = 1 := by simp [V, v0]
    · rw [trafficVMin_def]
      refine (Finset.le_inf'_iff _ _).mpr fun j _ ↦ ?_
      simp only [V, crwBurgersTrajV_zero, v0]
      split_ifs <;> norm_num
  · rw [trafficDensity_def]
    simp only [U, crwBurgersTrajU_zero, u0]
    have hrange : Finset.range 4 = {0, 1, 2, 3} := by decide
    rw [hrange]
    norm_num

end Papers.arxiv_2104_14009
