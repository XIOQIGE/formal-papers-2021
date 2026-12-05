module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Guillot, El-Houssaine Aghezzaf,
   Nour-Eddin El Faouzi, Angelo Furno, "Optimal Subgraph on Disturbed Network", arXiv:2105.02600
   (v1), https://arxiv.org/abs/2105.02600. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02600.Scenario

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Source Discrepancy Counterexamples (`arXiv:2105.02600v1`)

This module provides compiling Lean counterexamples on the concrete 6-stop, 3-centroid network
`exampleNetwork` and OSDNP instance `exampleProblem` (`Scenario.lean`) verifying each typographical
and formulation discrepancy documented in `README.md#formalization-notes`:

1. `main.tex` line 108: `TWT_V` written with `Opt_{V_{sol}}` instead of `Opt_V`.
2. `main.tex` line 114: non-negative delay written with reversed sign `TWT_V - TWT_{V_{sol}} ≥ 0`.
3. `main.tex` line 127 (`\label{optVSolAss}`): minimum over `(v₁, v₂) ∈ V²` instead of `V_{sol}²`.
4. `main.tex` line 180 (`\label{PL}`): decision vector `x ∈ (ℤ⁺)^{n_t}` lacking upper bound
   `x(v) ≤ 1`.
5. `main.tex` line 391 (`\label{sec:Analysis}`): line open-stop fraction written `|V^*_{sol}| / |l|`
   instead of `|V^*_{sol} ∩ l| / |l|`.

## Main declarations

- `Papers.«arxiv-2105.02600».erratum_twt_full_vs_subset`: counterexample for `main.tex` line 108.
- `Papers.«arxiv-2105.02600».erratum_delay_sign_reversal`: counterexample for `main.tex` line 114.
- `Papers.«arxiv-2105.02600».erratum_assumption_full_domain`: counterexample for `main.tex` line
  127.
- `Papers.«arxiv-2105.02600».erratum_unbounded_integer_x`: counterexample for `main.tex` line 180.
- `Papers.«arxiv-2105.02600».erratum_line_open_fraction_numerator`: counterexample for `main.tex`
  line 391.

## Source correspondence

Compiled source `main.tex` (`arXiv:2105.02600v1`), lines 108, 114,
127, 180, and 391 (`README.md#formalization-notes`).

## Formalization notes

All five items above are recorded with full explanations and repaired statements in
`README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2105_02600

open Finset

noncomputable section

private lemma exampleNetwork_accessTime (u : Fin 3) (v : Fin 6) :
    exampleNetwork.accessTime u v = if u.val = v.val then 2 else 4 :=
  rfl

private lemma exampleNetwork_shortestPathCost (v₁ v₂ : Fin 6) :
    exampleNetwork.shortestPathCost v₁ v₂ = if v₁ = v₂ then 0 else 3 :=
  rfl

private lemma exampleNetwork_demand (u₁ u₂ : Fin 3) :
    exampleNetwork.demand u₁ u₂ = if u₁ = u₂ then 0 else 10 :=
  rfl

private lemma exampleNetwork_acc_val (u : Fin 3) : (exampleNetwork.acc u).val = u.val := by
  have hEq := exampleNetwork.accessTime_acc_eq_dAcc u
  rw [exampleNetwork_dAcc u, exampleNetwork_accessTime] at hEq
  split_ifs at hEq with hVal
  · exact hVal.symm
  · norm_num at hEq

/-- Discrepancy 1 (`main.tex` line 108): on `exampleNetwork` with `V_{sol} = {0}`,
`TWT_{V_{sol}} = 400` differs strictly from `TWT_V = 360`. -/
theorem erratum_twt_full_vs_subset :
    let vSol : Finset (Fin 6) := {0}
    let hv : vSol.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
    exampleNetwork.exactTotalWeightedTimeFull = 360 ∧
      exampleNetwork.exactTotalWeightedTime vSol hv = 400 := by
  have hv : ({0} : Finset (Fin 6)).Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  change exampleNetwork.exactTotalWeightedTimeFull = 360 ∧
    exampleNetwork.exactTotalWeightedTime {0} hv = 400
  have hFull : ∀ u₁ u₂ : Fin 3,
      exampleNetwork.exactOptTravelTime Finset.univ Finset.univ_nonempty u₁ u₂ =
        if u₁ = u₂ then 4 else 6 := by
    intro u₁ u₂
    refine le_antisymm ?_ ?_
    · let p₀ : Fin 6 × Fin 6 := (⟨u₁.val, by omega⟩, ⟨u₁.val, by omega⟩)
      have hpMem : p₀ ∈ (Finset.univ : Finset (Fin 6)) ×ˢ Finset.univ :=
        Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      have hLe := Finset.inf'_le
        (fun p : Fin 6 × Fin 6 ↦ exampleNetwork.accessTime u₁ p.1 +
          exampleNetwork.shortestPathCost p.1 p.2 + exampleNetwork.accessTime u₂ p.2) hpMem
      rw [TransitNetwork.exactOptTravelTime_def]
      refine le_trans hLe ?_
      fin_cases u₁ <;> fin_cases u₂ <;>
        simp [exampleNetwork_accessTime, exampleNetwork_shortestPathCost, p₀] <;> norm_num
    · rw [TransitNetwork.exactOptTravelTime_def, Finset.le_inf'_iff]
      intro p _
      rcases p with ⟨v₁, v₂⟩
      fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v₁ <;> fin_cases v₂ <;>
        simp [exampleNetwork_accessTime, exampleNetwork_shortestPathCost] <;> norm_num
  have hSub : ∀ u₁ u₂ : Fin 3,
      exampleNetwork.exactOptTravelTime {0} hv u₁ u₂ =
        (if u₁ = 0 then 2 else 4) + (if u₂ = 0 then 2 else 4) := by
    intro u₁ u₂
    have hProd : ({0} : Finset (Fin 6)) ×ˢ ({0} : Finset (Fin 6)) = {(0, 0)} := rfl
    simp only [TransitNetwork.exactOptTravelTime_def, hProd, Finset.inf'_singleton]
    fin_cases u₁ <;> fin_cases u₂ <;>
      simp [exampleNetwork_accessTime, exampleNetwork_shortestPathCost]
  constructor
  · rw [TransitNetwork.exactTotalWeightedTimeFull_def, TransitNetwork.exactTotalWeightedTime_def]
    simp only [Fin.sum_univ_three]
    rw [hFull 0 0, hFull 0 1, hFull 0 2, hFull 1 0, hFull 1 1, hFull 1 2,
      hFull 2 0, hFull 2 1, hFull 2 2]
    simp [exampleNetwork_demand]
    norm_num
  · rw [TransitNetwork.exactTotalWeightedTime_def]
    simp only [Fin.sum_univ_three]
    rw [hSub 0 0, hSub 0 1, hSub 0 2, hSub 1 0, hSub 1 1, hSub 1 2,
      hSub 2 0, hSub 2 1, hSub 2 2]
    simp [exampleNetwork_demand]
    norm_num

/-- Discrepancy 2 (`main.tex` line 114): on `exampleNetwork` with `V_{sol} = {0}`, the reversed
difference `TWT_V - TWT_{V_{sol}} = -40 < 0`, whereas `TWT_{V_{sol}} - TWT_V = 40 ≥ 0`. -/
theorem erratum_delay_sign_reversal :
    let vSol : Finset (Fin 6) := {0}
    let hv : vSol.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
    exampleNetwork.exactTotalWeightedTimeFull -
      exampleNetwork.exactTotalWeightedTime vSol hv < 0 := by
  obtain ⟨hFull, hSub⟩ := erratum_twt_full_vs_subset
  dsimp only at hFull hSub ⊢
  linarith

/-- Discrepancy 3 (`main.tex` line 127, `\label{optVSolAss}`): minimizing
`d(u₁, v₁) + PC[acc(u₁)][acc(u₂)] + d(u₂, v₂)` over `(v₁, v₂) ∈ V²` gives `7` for
`(u₁, u₂) = (1, 2)`, whereas `Opt_{{0}}(1, 2) = 11`. -/
theorem erratum_assumption_full_domain :
    let vSol : Finset (Fin 6) := {0}
    let hv : vSol.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
    ((Finset.univ : Finset (Fin 6)) ×ˢ Finset.univ).inf'
      (Finset.univ_nonempty.product Finset.univ_nonempty)
      (fun p ↦ exampleNetwork.accessTime 1 p.1 +
        exampleNetwork.shortestPathCost (exampleNetwork.acc 1) (exampleNetwork.acc 2) +
        exampleNetwork.accessTime 2 p.2) ≠
      exampleNetwork.optTravelTime vSol hv 1 2 := by
  have hAccNe : exampleNetwork.acc 1 ≠ exampleNetwork.acc 2 := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    rw [exampleNetwork_acc_val 1, exampleNetwork_acc_val 2] at hVal
    norm_num at hVal
  have hPcVal :
      exampleNetwork.shortestPathCost (exampleNetwork.acc 1) (exampleNetwork.acc 2) = 3 := by
    rw [exampleNetwork_shortestPathCost]
    exact ite_eq_right hAccNe
  have hFullInf :
      ((Finset.univ : Finset (Fin 6)) ×ˢ Finset.univ).inf'
        (Finset.univ_nonempty.product Finset.univ_nonempty)
        (fun p ↦ exampleNetwork.accessTime 1 p.1 +
          exampleNetwork.shortestPathCost (exampleNetwork.acc 1) (exampleNetwork.acc 2) +
          exampleNetwork.accessTime 2 p.2) = 7 := by
    rw [exampleNetwork.optTravelTime_eq_inf'_product Finset.univ Finset.univ_nonempty 1 2]
    change exampleNetwork.optTravelTimeFull 1 2 = 7
    rw [TransitNetwork.optTravelTimeFull_eq, exampleNetwork_dAcc 1, exampleNetwork_dAcc 2, hPcVal]
    norm_num
  have hSubVal :
      exampleNetwork.optTravelTime {0} ⟨0, Finset.mem_singleton_self 0⟩ 1 2 = 11 := by
    have hProd : ({0} : Finset (Fin 6)) ×ˢ ({0} : Finset (Fin 6)) = {(0, 0)} := rfl
    rw [← exampleNetwork.optTravelTime_eq_inf'_product {0} ⟨0, Finset.mem_singleton_self 0⟩ 1 2]
    simp only [hProd, Finset.inf'_singleton]
    rw [hPcVal, exampleNetwork_accessTime, exampleNetwork_accessTime]
    norm_num
  dsimp only
  rw [hFullInf, hSubVal]
  norm_num

/-- Discrepancy 4 (`main.tex` line 180, Program `(P)`): without the upper bound `x(v) ≤ 1`,
`x = (0, 0, 0, 2, 0, 0)` and `dVar = (0, 0, 0)` satisfy `dVar ≥ 0` and all constraints `(1)`–`(4)`
of `(P)` on `exampleProblem` with `M = 4`, yet `x 3 = 2 > 1`. -/
theorem erratum_unbounded_integer_x :
    let xBad : Fin 6 → ℕ := fun v ↦ if v = 3 then 2 else 0
    let dBad : Fin 3 → ℝ := fun _ ↦ 0
    (∀ u : Fin 3, 0 ≤ dBad u) ∧
    (∀ u : Fin 3, (1 : ℝ) ≤ ∑ v ∈ exampleProblem.admissibleStops u, (xBad v : ℝ)) ∧
    (∀ u : Fin 3, ∃ hDu : (exampleProblem.admissibleStops u).Nonempty,
      dBad u = (exampleProblem.admissibleStops u).inf' hDu
        (fun v ↦ exampleProblem.bigMExpr 4 xBad u v)) ∧
    (∀ u₁ u₂ : Fin 3,
      dBad u₁ + dBad u₂ +
        exampleProblem.net.shortestPathCost (exampleProblem.net.acc u₁)
          (exampleProblem.net.acc u₂) ≤
        exampleProblem.alpha * (exampleProblem.net.dAcc u₁ + exampleProblem.net.dAcc u₂ +
          exampleProblem.net.shortestPathCost (exampleProblem.net.acc u₁)
            (exampleProblem.net.acc u₂))) ∧
    (∑ v : Fin 6, (xBad v : ℝ) ≤ (1 - exampleProblem.pElim) * (Fintype.card (Fin 6) : ℝ)) ∧
    ¬ exampleProblem.IsProgramFeasible 4 xBad dBad := by
  dsimp only
  have hAdmAll : ∀ u : Fin 3, exampleProblem.admissibleStops u = Finset.univ := by
    intro u
    ext v
    have hNet : exampleProblem.net = exampleNetwork := rfl
    have hK : exampleProblem.accessFactor u = 2 := rfl
    simp only [SubgraphProblem.mem_admissibleStops_iff, Finset.mem_univ, iff_true,
      hNet, hK, exampleNetwork_dAcc u, exampleNetwork_accessTime]
    split_ifs <;> norm_num
  have hNet : exampleProblem.net = exampleNetwork := rfl
  refine ⟨fun _ ↦ le_refl 0, fun u ↦ ?_, fun u ↦ ?_, fun u₁ u₂ ↦ ?_, ?_, fun hFeas ↦ ?_⟩
  · rw [hAdmAll u, Fin.sum_univ_six]
    norm_num
  · have hDu : (exampleProblem.admissibleStops u).Nonempty := ⟨3, by simp [hAdmAll u]⟩
    refine ⟨hDu, le_antisymm ?_ ?_⟩
    · rw [Finset.le_inf'_iff]
      intro v _
      fin_cases u <;> fin_cases v <;>
        simp [SubgraphProblem.bigMExpr_def, hNet, exampleNetwork_accessTime] <;> norm_num
    · have hMem3 : (3 : Fin 6) ∈ exampleProblem.admissibleStops u := by simp [hAdmAll u]
      refine le_trans (Finset.inf'_le _ hMem3) ?_
      fin_cases u <;> simp [SubgraphProblem.bigMExpr_def, hNet, exampleNetwork_accessTime] <;>
        norm_num
  · have hAlpha : exampleProblem.alpha = 2 := rfl
    rw [hAlpha, hNet]
    fin_cases u₁ <;> fin_cases u₂ <;>
      · simp only [exampleNetwork_dAcc, ↓reduceIte, exampleNetwork_shortestPathCost]
        (try split_ifs) <;> norm_num
  · rw [Fin.sum_univ_six, Fintype.card_fin]
    have hP : exampleProblem.pElim = 1 / 2 := rfl
    rw [hP]
    norm_num
  · have h3 := hFeas.1 3
    simp at h3

/-- Discrepancy 5 (`main.tex` line 391, `\label{sec:Analysis}`): for `V^*_{sol} = {0, 1, 2}` and
line `l = {0, 3}`, the literal formula `|V^*_{sol}| / |l| = 3 / 2 > 1`, whereas the true open-stop
fraction is `|V^*_{sol} ∩ l| / |l| = 1 / 2`. -/
theorem erratum_line_open_fraction_numerator :
    let l : Finset (Fin 6) := {0, 3}
    ((exampleSolution.card : ℝ) / (l.card : ℝ) = 3 / 2) ∧
      SubgraphProblem.remainingOpenFraction exampleSolution l = 1 / 2 := by
  dsimp only
  have hSolCard : exampleSolution.card = 3 := by decide
  have hLineCard : ({0, 3} : Finset (Fin 6)).card = 2 := by decide
  have hInterCard : (exampleSolution ∩ {0, 3}).card = 1 := by decide
  constructor
  · rw [hSolCard, hLineCard]
    norm_num
  · simp only [SubgraphProblem.remainingOpenFraction_def, hLineCard, hInterCard]
    norm_num

end

end Papers.arxiv_2105_02600
