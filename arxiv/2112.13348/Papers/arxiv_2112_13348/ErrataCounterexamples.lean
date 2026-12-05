/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "Mixed Hegselmann-Krause
   Dynamics II", arXiv:2112.13348, https://arxiv.org/abs/2112.13348, DOI:
   https://doi.org/10.3934/dcdsb.2022200. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13348.EnergyAndSpectral

import Mathlib.Probability.BorelCantelli

/-!
# Source Discrepancy Counterexamples

This module provides self-contained, verified counterexamples on genuine carriers for the source
discrepancies documented under `## Formalization Notes` in `Papers/arxiv_2112_13348/README.md`
for Hsin-Lun Li, *Mixed Hegselmann-Krause Dynamics II* (`arXiv:2112.13348`,
`main.tex`):

1. **Pair-interaction active set vs. matching condition (`main.tex`, line 120 & Corollary 6)**:
   - `Papers.arxiv_2112_13348.not_isMatchingSet_or_stubborn_pairs`: on `Fin 3` with
     `α = ![0, 1, 1]`, the pair set `{(i, j) : α_i < 1 ∨ α_j < 1}` equals `{s(0, 1), s(0, 2)}`,
     whose edges share vertex `0`, so it is not a matching in `K_3`.
   - `Papers.arxiv_2112_13348.ae_frequently_not_allComponentsDeltaTrivial_of_one_stubborn`:
     even when `U_t` is restricted to i.i.d. random matchings `{s(0, 1)}` and `{s(1, 2)}` in `P_3`
     with i.i.d. stubbornness `α = ![1, 0, 1]` (`sup {α_i < 1} = 0 < 1`, every matched edge has at
     least one non-stubborn endpoint), starting from the `1`-trivial profile `x₀ = ![0, 1/2, 1]`,
     almost surely the profile fails to be `1/4`-trivial infinitely often, refuting Corollary 6
     unless both endpoints of every active matching edge satisfy `α_i(t) < 1`.
2. **Clipped quadratic energy $Z(t)$ on incomplete update graphs and time-varying energy bound
   (`main.tex`, Lemma 8 `\label{NL8}` & Equation `(2)` `\label{inq}`)**:
   - `Papers.arxiv_2112_13348.quadraticClippedEnergy_lt_step_of_connected_incomplete`: on `Fin 3`,
     `EuclideanSpace ℝ (Fin 1)`, `ε = 1`, connected path `G_tilde = P_3`, zero stubbornness
     `α = ![0, 0, 0]`, and `x₀ = ![0, 1/5, -9/10]`, one synchronous HK step strictly increases
     `Z(1, x)` from `37/10` to `4`.
   - `Papers.arxiv_2112_13348.quadraticClippedEnergy_lt_step_of_deffuant`: the same strict
     increase `37/10 < 4` occurs for a classical Deffuant (`μ = 1/2`) pair step
     `G_tilde = matchingGraph {s(0, 1)}`, `α = ![0, 0, 1]`.
   - `Papers.arxiv_2112_13348.exists_asyncHK_timeVarying_sum_norm_sub_sq_gt`: for asynchronous
     Hegselmann–Krause on `Fin 3` (`asyncHKMeasure 2`, `asyncHKStubbornness`) with `ε = 1`,
     `x₀ = ![0, 2/3, 1]`, and time-varying social graphs alternating between `{s(0, 1)}` and
     `{s(1, 2)}`, an event of strictly positive probability violates Equation `(2)`,
     `n^2 ε^2 ≥ 4 ∑_{t ≥ 0} ∑_{i, α_i(t) < 1} ‖x_i(t) - x_i(t+1)‖^2`.

## Main declarations

- `Papers.arxiv_2112_13348.orStubbornPairSet`
- `Papers.arxiv_2112_13348.not_isMatchingSet_or_stubborn_pairs`
- `Papers.arxiv_2112_13348.fairCoinMeasure`
- `Papers.arxiv_2112_13348.oneStubbornMatching`
- `Papers.arxiv_2112_13348.ae_frequently_not_allComponentsDeltaTrivial_of_one_stubborn`
- `Papers.arxiv_2112_13348.quadraticClippedEnergy_lt_step_of_connected_incomplete`
- `Papers.arxiv_2112_13348.quadraticClippedEnergy_lt_step_of_deffuant`
- `Papers.arxiv_2112_13348.exists_asyncHK_timeVarying_sum_norm_sub_sq_gt`

## Source correspondence

Counterexamples to `main.tex` (`arXiv:2112.13348`), lines 120,
160–163 (`Corollary 6`), 176–181 (`Lemma 8`), and 263
(`Equation (2)`).

## Formalization notes

Documents and formally verifies the counterexamples catalogued under `## Formalization Notes` in
`Papers/arxiv_2112_13348/README.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Papers.arxiv_2112_13348

/-! ### 1. Pair-Interaction Active Set and One-Stubborn Counterexamples -/

/-- The unordered distinct pairs `{i, j}` in `Fin 3` satisfying `α i < 1 ∨ α j < 1` for
`α = ![0, 1, 1]`. -/
def orStubbornPairSet : Finset (Sym2 (Fin 3)) :=
  {s(0, 1), s(0, 2)}

theorem orStubbornPairSet_def : orStubbornPairSet = {s(0, 1), s(0, 2)} := rfl

/-- On `Fin 3` with `α = ![0, 1, 1]`, the pair set `{(i, j) : α_i < 1 ∨ α_j < 1}` equals
`{s(0, 1), s(0, 2)}`, which is not a matching set in `⊤ : SimpleGraph (Fin 3)` because
`s(0, 1)` and `s(0, 2)` share vertex `0`. -/
theorem not_isMatchingSet_or_stubborn_pairs :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsMatchingSet (↑orStubbornPairSet : Set (Sym2 (Fin 3))) := by
  intro hM
  have h1 : s((0 : Fin 3), 1) ∈ (↑orStubbornPairSet : Set (Sym2 (Fin 3))) := by
    simp [orStubbornPairSet]
  have h2 : s((0 : Fin 3), 2) ∈ (↑orStubbornPairSet : Set (Sym2 (Fin 3))) := by
    simp [orStubbornPairSet]
  have hne : s((0 : Fin 3), 1) ≠ s((0 : Fin 3), 2) := by decide
  have hdisj := hM.2 h1 h2 hne
  exact Set.disjoint_left.mp hdisj (Sym2.mem_mk_left 0 1) (Sym2.mem_mk_left 0 2)

private noncomputable def fairBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure where
  measure_univ := by
    rw [fairBoolMeasure, smul_apply, smul_eq_mul, Measure.count_univ]
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_bool, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Infinite-product fair-coin probability measure on `ℕ → Bool`. -/
noncomputable def fairCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure Bool)

theorem fairCoinMeasure_def :
    fairCoinMeasure = Measure.infinitePi fun _ : ℕ ↦
      ((2 : ℝ≥0∞)⁻¹ • Measure.count : Measure Bool) := rfl

private lemma fairCoinMeasure_eq_infinitePi :
    fairCoinMeasure = Measure.infinitePi fun _ : ℕ ↦ fairBoolMeasure := rfl

/-- `fairCoinMeasure` is a probability measure on `ℕ → Bool`. -/
scoped instance instIsProbabilityMeasureFairCoinMeasure :
    IsProbabilityMeasure fairCoinMeasure := by
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  rw [fairCoinMeasure_eq_infinitePi]; infer_instance

/-- Random singleton matching on `Fin 3` selecting `{s(0, 1)}` when `ω t = true` and `{s(1, 2)}`
when `ω t = false`. -/
def oneStubbornMatching (t : ℕ) (ω : ℕ → Bool) : Finset (Sym2 (Fin 3)) :=
  if ω t then {s(0, 1)} else {s(1, 2)}

theorem oneStubbornMatching_def (t : ℕ) (ω : ℕ → Bool) :
    oneStubbornMatching t ω = if ω t then {s(0, 1)} else {s(1, 2)} := rfl

@[simp] theorem oneStubbornMatching_apply (t : ℕ) (ω : ℕ → Bool) :
    oneStubbornMatching t ω = if ω t then {s(0, 1)} else {s(1, 2)} := rfl

/-- **Almost-sure refutation of asymptotic `δ`-triviality when a matched edge may have one
absolutely stubborn endpoint (`α_i < 1 ∨ α_j < 1`)**: on `P_3` (`Fin 3`) with `ε = 1`, `1`-trivial
initial profile `x₀ = ![0, 1/2, 1]`, constant i.i.d. stubbornness `α = ![1, 0, 1]` (so
`maxActiveStubbornness (α t ω) = 0`), and i.i.d. random matchings `U_t ∈ {{s(0, 1)}, {s(1, 2)}}`,
every active edge has one non-stubborn endpoint, yet almost surely the profile fails to be
`1/4`-trivial for infinitely many `t`. -/
theorem ae_frequently_not_allComponentsDeltaTrivial_of_one_stubborn :
    let G₀ : SimpleGraph (Fin 3) := matchingGraph {s(0, 1), s(1, 2)}
    let α : ℕ → (ℕ → Bool) → Fin 3 → ℝ := fun _ _ ↦ ![1, 0, 1]
    let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1 / 2], WithLp.toLp 2 ![1]]
    (∀ t ω, G₀.IsMatchingSet (↑(oneStubbornMatching t ω) : Set (Sym2 (Fin 3)))) ∧
      (∀ t ω, ∀ e ∈ oneStubbornMatching t ω, ∃ i ∈ e, α t ω i < 1) ∧
      (∀ t ω i, α t ω i ∈ Set.Icc 0 1) ∧
      (∀ t ω, maxActiveStubbornness (α t ω) = 0) ∧
      iIndepFun oneStubbornMatching fairCoinMeasure ∧
      (∀ t, IdentDistrib (oneStubbornMatching t) (oneStubbornMatching 0)
        fairCoinMeasure fairCoinMeasure) ∧
      IsDeltaTrivial 1 x₀ ∧
      ∀ᵐ ω ∂fairCoinMeasure, ∃ᶠ t : ℕ in atTop,
        let x := mixedHKTrajectory 1 (fun s ↦ pairUpdateGraph (oneStubbornMatching s ω) G₀)
          (fun s ↦ α s ω) x₀
        ¬ AllComponentsDeltaTrivial (1 / 4)
          (profileGraph 1 (pairUpdateGraph (oneStubbornMatching t ω) G₀) (x t)) (x t) := by
  intro G₀ α x₀
  have : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have hG01 : G₀.Adj 0 1 := by simp [G₀, matchingGraph_adj]
  have hG12 : G₀.Adj 1 2 := by simp [G₀, matchingGraph_adj]
  have hM : ∀ t ω, G₀.IsMatchingSet (↑(oneStubbornMatching t ω) : Set (Sym2 (Fin 3))) :=
    fun t ω ↦ by
      rw [oneStubbornMatching_apply]
      split_ifs <;> rw [Finset.coe_singleton, G₀.isMatchingSet_singleton_iff,
        SimpleGraph.mem_edgeSet]
      · exact hG01
      · exact hG12
  have hor : ∀ t ω, ∀ e ∈ oneStubbornMatching t ω, ∃ i ∈ e, α t ω i < 1 := fun t ω e he ↦ by
    rw [oneStubbornMatching_apply] at he
    split_ifs at he <;> rw [Finset.mem_singleton] at he <;> subst he
    · exact ⟨1, Sym2.mem_mk_right 0 1, by simp [α]⟩
    · exact ⟨1, Sym2.mem_mk_left 1 2, by simp [α]⟩
  have hα_mem : ∀ t ω i, α t ω i ∈ Set.Icc 0 1 := fun _ _ i ↦ by fin_cases i <;> simp [α]
  have hmax0 : ∀ t ω, maxActiveStubbornness (α t ω) = 0 := fun t ω ↦ by
    have hact : activeAgents (α t ω) = {1} := by
      ext i; fin_cases i <;> simp [mem_activeAgents, α]
    rw [maxActiveStubbornness_def, hact]; simp [α]
  let ψ : Bool → Finset (Sym2 (Fin 3)) := fun b ↦ if b then {s(0, 1)} else {s(1, 2)}
  have hψ : Measurable ψ := measurable_of_countable ψ
  have hindU : iIndepFun oneStubbornMatching fairCoinMeasure := by
    rw [fairCoinMeasure_eq_infinitePi]
    exact iIndepFun_infinitePi (X := fun _ : ℕ ↦ ψ) fun _ ↦ hψ
  have hidU : ∀ t, IdentDistrib (oneStubbornMatching t) (oneStubbornMatching 0)
      fairCoinMeasure fairCoinMeasure := fun t ↦ by
    refine ⟨(hψ.comp (measurable_pi_apply t)).aemeasurable,
      (hψ.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    have ht : oneStubbornMatching t = ψ ∘ fun ω : ℕ → Bool ↦ ω t := rfl
    have h0 : oneStubbornMatching 0 = ψ ∘ fun ω : ℕ → Bool ↦ ω 0 := rfl
    rw [ht, h0, fairCoinMeasure_eq_infinitePi, ← Measure.map_map hψ (measurable_pi_apply t),
      ← Measure.map_map hψ (measurable_pi_apply 0),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hx0_triv : IsDeltaTrivial 1 x₀ := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x₀, EuclideanSpace.norm_eq] <;> norm_num
  -- Deterministic trajectory properties: agents `0` and `2` stay fixed, `x t 1 ∈ [0, 1]`.
  have htraj : ∀ (ω : ℕ → Bool) (t : ℕ),
      let x := mixedHKTrajectory 1 (fun s ↦ pairUpdateGraph (oneStubbornMatching s ω) G₀)
        (fun s ↦ α s ω) x₀
      x t 0 = WithLp.toLp 2 ![0] ∧ x t 2 = WithLp.toLp 2 ![1] ∧
        (x t 1).ofLp 0 ∈ Set.Icc (0 : ℝ) 1 := by
    intro ω t
    induction t with
    | zero =>
      refine ⟨rfl, rfl, ?_⟩
      simp [x₀]; norm_num
    | succ s ih =>
      obtain ⟨h0s, h2s, h1s⟩ := ih
      let x := mixedHKTrajectory 1 (fun r ↦ pairUpdateGraph (oneStubbornMatching r ω) G₀)
        (fun r ↦ α r ω) x₀
      have h0s' : x s 0 = WithLp.toLp 2 ![0] := h0s
      have h2s' : x s 2 = WithLp.toLp 2 ![1] := h2s
      have h0' : x (s + 1) 0 = WithLp.toLp 2 ![0] := by
        dsimp only [x]
        rw [mixedHKTrajectory_succ, mixedHKStep_of_stubborn _ _ _ (by simp [α])]; exact h0s
      have h2' : x (s + 1) 2 = WithLp.toLp 2 ![1] := by
        dsimp only [x]
        rw [mixedHKTrajectory_succ, mixedHKStep_of_stubborn _ _ _ (by simp [α])]; exact h2s
      have h1_lo : 0 ≤ (x (s + 1) 1).ofLp 0 := by
        dsimp only [x]
        rw [mixedHKTrajectory_succ]
        refine le_mixedHKStep_ofLp (hα_mem s ω) (fun j ↦ ?_) 1
        fin_cases j
        · change 0 ≤ (x s 0).ofLp 0; rw [h0s']; simp
        · exact h1s.1
        · change 0 ≤ (x s 2).ofLp 0; rw [h2s']; simp
      have h1_hi : (x (s + 1) 1).ofLp 0 ≤ 1 := by
        have htriv_s : IsDeltaTrivial 1 (x (s + 1)) :=
          hx0_triv.mixedHKTrajectory (fun r i ↦ hα_mem r ω i) (s + 1)
        have hdist : ‖x (s + 1) 1 - x (s + 1) 0‖ ≤ 1 := htriv_s 1 0
        rw [h0'] at hdist
        have hnorm : ‖x (s + 1) 1 - WithLp.toLp 2 ![0]‖ = |(x (s + 1) 1).ofLp 0| := by
          rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
        rw [hnorm, abs_of_nonneg h1_lo] at hdist
        exact hdist
      exact ⟨h0', h2', h1_lo, h1_hi⟩
  -- When `ω t = false` and `ω (t + 1) = true`, the profile at `t + 1` is not `1/4`-trivial.
  have hbad_pair : ∀ (ω : ℕ → Bool) (t : ℕ), ω t = false → ω (t + 1) = true →
      let x := mixedHKTrajectory 1 (fun s ↦ pairUpdateGraph (oneStubbornMatching s ω) G₀)
        (fun s ↦ α s ω) x₀
      ¬ AllComponentsDeltaTrivial (1 / 4)
        (profileGraph 1 (pairUpdateGraph (oneStubbornMatching (t + 1) ω) G₀) (x (t + 1)))
        (x (t + 1)) := by
    intro ω t htf ht1 x
    obtain ⟨h0t, h2t, h1t⟩ := htraj ω t
    obtain ⟨h0s, _, h1s⟩ := htraj ω (t + 1)
    have htriv_t : IsDeltaTrivial 1 (x t) :=
      hx0_triv.mixedHKTrajectory (fun r i ↦ hα_mem r ω i) t
    have hN1 : closedProfileNeighbors 1 (pairUpdateGraph (oneStubbornMatching t ω) G₀) (x t) 1 =
        {1, 2} := by
      ext j
      fin_cases j
      · simp [mem_closedProfileNeighbors, profileGraph_adj, pairUpdateGraph_adj,
          oneStubbornMatching_apply, htf]
      · simp [mem_closedProfileNeighbors]
      · have hdist12 : ‖x t 1 - x t 2‖ ≤ 1 := htriv_t 1 2
        simp [mem_closedProfileNeighbors, profileGraph_adj, pairUpdateGraph_adj,
          oneStubbornMatching_apply, htf, hG12, hdist12]
    have hx1_ge : (1 / 2 : ℝ) ≤ (x (t + 1) 1).ofLp 0 := by
      have hstep1 : x (t + 1) 1 =
          ((1 / 2 : ℝ)) • (x t 1 + x t 2) := by
        dsimp only [x]
        rw [mixedHKTrajectory_succ, mixedHKStep_apply_eq_avg, hN1,
          Finset.card_pair (by decide), Finset.sum_pair (by decide)]
        simp [α]
      have hcoord : (x (t + 1) 1).ofLp 0 = (1 / 2 : ℝ) * ((x t 1).ofLp 0 + (x t 2).ofLp 0) := by
        rw [hstep1]; simp; ring
      have h2t' : x t 2 = WithLp.toLp 2 ![1] := h2t
      rw [hcoord, h2t']; simp; linarith [h1t.1]
    have htriv_s : IsDeltaTrivial 1 (x (t + 1)) :=
      hx0_triv.mixedHKTrajectory (fun r i ↦ hα_mem r ω i) (t + 1)
    have hadj01 :
        (profileGraph 1 (pairUpdateGraph (oneStubbornMatching (t + 1) ω) G₀)
          (x (t + 1))).Adj 0 1 := by
      rw [profileGraph_adj, pairUpdateGraph_adj, oneStubbornMatching_apply, ht1]
      exact ⟨⟨by simp, hG01⟩, htriv_s 0 1⟩
    intro hall
    have hle := (allComponentsDeltaTrivial_iff_reachable.mp hall) 0 1 hadj01.reachable
    have h0s' : x (t + 1) 0 = WithLp.toLp 2 ![0] := h0s
    rw [h0s'] at hle
    have hnorm : ‖WithLp.toLp 2 ![0] - x (t + 1) 1‖ = |(x (t + 1) 1).ofLp 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_of_nonneg h1s.1] at hle
    linarith
  -- Second Borel–Cantelli on disjoint pairs `E k = {ω | ω (2*k) = false ∧ ω (2*k+1) = true}`.
  let E : ℕ → Set (ℕ → Bool) := fun k ↦ {ω | ω (2 * k) = false ∧ ω (2 * k + 1) = true}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦ by
    have heq : E k = (fun ω : ℕ → Bool ↦ ω (2 * k)) ⁻¹' {false} ∩
        (fun ω : ℕ → Bool ↦ ω (2 * k + 1)) ⁻¹' {true} := by ext ω; simp [E]
    rw [heq]
    exact (measurable_pi_apply (2 * k) (measurableSet_singleton false)).inter
      (measurable_pi_apply (2 * k + 1) (measurableSet_singleton true))
  have hE_prob : ∀ k : ℕ, fairCoinMeasure (E k) = (4 : ℝ≥0∞)⁻¹ := fun k ↦ by
    have hcyl : E k = Set.pi (({2 * k, 2 * k + 1} : Finset ℕ) : Set ℕ)
        (fun n ↦ if Even n then ({false} : Set Bool) else {true}) := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨?_, fun h ↦ ⟨?_, ?_⟩⟩
      · rintro ⟨h1, h2⟩ n (rfl | rfl)
        · simp [h1]
        · have hnot : ¬ Even (2 * k + 1) := by
            rw [Nat.even_add_one, not_not]; exact even_two_mul k
          simp [hnot, h2]
      · simpa using h (2 * k) (Or.inl rfl)
      · have hnot : ¬ Even (2 * k + 1) := by
          rw [Nat.even_add_one, not_not]; exact even_two_mul k
        simpa [hnot] using h (2 * k + 1) (Or.inr rfl)
    rw [hcyl, fairCoinMeasure_eq_infinitePi, Measure.infinitePi_pi]
    · rw [Finset.prod_pair (show 2 * k ≠ 2 * k + 1 by omega)]
      have hnot : ¬ Even (2 * k + 1) := by
        rw [Nat.even_add_one, not_not]; exact even_two_mul k
      simp only [even_two_mul, hnot, ↓reduceIte, fairBoolMeasure, smul_apply,
        Measure.count_singleton, smul_eq_mul, mul_one]
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    · intro n _; split_ifs <;> exact measurableSet_singleton _
  have hE_ind : iIndepSet E fairCoinMeasure := by
    rw [iIndepSet_iff_meas_biInter hE_meas]
    intro s
    let T : Finset ℕ := s.biUnion fun k ↦ ({2 * k, 2 * k + 1} : Finset ℕ)
    let A : ℕ → Set Bool := fun n ↦ if Even n then {false} else {true}
    have hbiInter : (⋂ k ∈ s, E k) = Set.pi (T : Set ℕ) A := by
      ext ω
      simp only [Set.mem_iInter, E, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, T,
        Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, A]
      refine ⟨?_, fun h k hk ↦ ⟨?_, ?_⟩⟩
      · rintro h n ⟨k, hk, rfl | rfl⟩
        · simp [(h k hk).1]
        · have hnot : ¬ Even (2 * k + 1) := by
            rw [Nat.even_add_one, not_not]; exact even_two_mul k
          simp [hnot, (h k hk).2]
      · simpa using h (2 * k) ⟨k, hk, Or.inl rfl⟩
      · have hnot : ¬ Even (2 * k + 1) := by
          rw [Nat.even_add_one, not_not]; exact even_two_mul k
        simpa [hnot] using h (2 * k + 1) ⟨k, hk, Or.inr rfl⟩
    have hdisj : Set.PairwiseDisjoint (s : Set ℕ) fun k ↦ ({2 * k, 2 * k + 1} : Finset ℕ) := by
      intro j _ k _ hjk
      rw [Function.onFun, Finset.disjoint_left]
      intro m hmj hmk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmj hmk
      omega
    rw [hbiInter, fairCoinMeasure_eq_infinitePi, Measure.infinitePi_pi]
    · have hval : ∀ n ∈ T, fairBoolMeasure (A n) = (2 : ℝ≥0∞)⁻¹ := fun n _ ↦ by
        dsimp only [A]; split_ifs <;> simp [fairBoolMeasure]
      rw [Finset.prod_congr rfl hval, Finset.prod_const, Finset.card_biUnion hdisj]
      have hcard : (∑ k ∈ s, ({2 * k, 2 * k + 1} : Finset ℕ).card) = 2 * s.card := by
        have h2 : ∀ k ∈ s, ({2 * k, 2 * k + 1} : Finset ℕ).card = 2 := fun k _ ↦
          Finset.card_pair (by omega)
        rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hcard, pow_mul]
      have hsq : ((2 : ℝ≥0∞)⁻¹) ^ 2 = (4 : ℝ≥0∞)⁻¹ := by
        rw [sq, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
      have hprod : ∏ k ∈ s, fairCoinMeasure (E k) = ((4 : ℝ≥0∞)⁻¹) ^ s.card := by
        rw [Finset.prod_congr rfl fun k _ ↦ hE_prob k, Finset.prod_const]
      rw [hsq, ← fairCoinMeasure_eq_infinitePi, hprod]
    · intro n _; dsimp only [A]; split_ifs <;> exact measurableSet_singleton _
  have hsum_top : (∑' k : ℕ, fairCoinMeasure (E k)) = ∞ := by
    simp_rw [hE_prob]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  have hbc : fairCoinMeasure (limsup E atTop) = 1 :=
    ProbabilityTheory.measure_limsup_eq_one hE_meas hE_ind hsum_top
  have hmeas_limsup : MeasurableSet (limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion]
    exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ hE_meas k
  have hae_freq : ∀ᵐ ω ∂fairCoinMeasure, ∃ᶠ k : ℕ in atTop, ω ∈ E k := by
    rw [ae_iff]
    have hcompl : {ω : ℕ → Bool | ¬ ∃ᶠ k : ℕ in atTop, ω ∈ E k} = (limsup E atTop)ᶜ := by
      ext ω; simp [Filter.mem_limsup_iff_frequently_mem]
    rw [hcompl, measure_compl hmeas_limsup (measure_ne_top _ _), measure_univ, hbc, tsub_self]
  refine ⟨hM, hor, hα_mem, hmax0, hindU, hidU, hx0_triv, ?_⟩
  filter_upwards [hae_freq] with ω hω
  rw [frequently_atTop] at hω ⊢
  intro N
  obtain ⟨k, hk_ge, hkf, hkt⟩ := hω N
  exact ⟨2 * k + 1, by omega, hbad_pair ω (2 * k) hkf hkt⟩

/-! ### 2. Clipped Energy and Time-Varying Bound Counterexamples -/

/-- **Strict increase of complete clipped quadratic energy on a connected incomplete graph with
zero stubbornness**: on `Fin 3`, `EuclideanSpace ℝ (Fin 1)`, `ε = 1`, connected path
`G_tilde = matchingGraph {s(0, 1), s(1, 2)}`, `α = ![0, 0, 0]`, and `x₀ = ![0, 1/5, -9/10]`, one
synchronous HK step yields `Z(1, x₀) = 37/10` and `Z(1, x₁) = 4 > 37/10`. -/
theorem quadraticClippedEnergy_lt_step_of_connected_incomplete :
    let G_tilde : SimpleGraph (Fin 3) := matchingGraph {s(0, 1), s(1, 2)}
    let α : Fin 3 → ℝ := ![0, 0, 0]
    let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1 / 5], WithLp.toLp 2 ![-(9 / 10)]]
    G_tilde.Connected ∧
      (∀ i : Fin 3, α i ∈ Set.Icc 0 1) ∧
      quadraticClippedEnergy 1 x₀ = 37 / 10 ∧
      quadraticClippedEnergy 1 (mixedHKStep 1 G_tilde α x₀) = 4 ∧
      quadraticClippedEnergy 1 x₀ < quadraticClippedEnergy 1 (mixedHKStep 1 G_tilde α x₀) := by
  intro G_tilde α x₀
  have hG01 : G_tilde.Adj 0 1 := by simp [G_tilde, matchingGraph_adj]
  have hG12 : G_tilde.Adj 1 2 := by simp [G_tilde, matchingGraph_adj]
  have hconn : G_tilde.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hto1 : ∀ w : Fin 3, G_tilde.Reachable w 1 := fun w ↦ by
      fin_cases w
      · exact hG01.reachable
      · exact SimpleGraph.Reachable.refl 1
      · exact hG12.symm.reachable
    exact (hto1 u).trans (hto1 v).symm
  have hα : ∀ i : Fin 3, α i ∈ Set.Icc 0 1 := fun i ↦ by fin_cases i <;> simp [α]
  have hN0 : closedProfileNeighbors 1 G_tilde x₀ 0 = {0, 1} := by
    ext j
    fin_cases j
    · simp [mem_closedProfileNeighbors]
    · simp [mem_closedProfileNeighbors, profileGraph_adj, G_tilde, matchingGraph_adj, x₀,
        EuclideanSpace.norm_eq]; norm_num
    · simp [mem_closedProfileNeighbors, profileGraph_adj, G_tilde, matchingGraph_adj]
  have hN1 : closedProfileNeighbors 1 G_tilde x₀ 1 = {0, 1} := by
    ext j
    fin_cases j
    · simp [mem_closedProfileNeighbors, profileGraph_adj, G_tilde, matchingGraph_adj, x₀,
        EuclideanSpace.norm_eq]; norm_num
    · simp [mem_closedProfileNeighbors]
    · simp [mem_closedProfileNeighbors, profileGraph_adj, G_tilde, matchingGraph_adj, x₀,
        EuclideanSpace.norm_eq]; norm_num
  have hN2 : closedProfileNeighbors 1 G_tilde x₀ 2 = {2} := by
    ext j
    fin_cases j
    · simp [mem_closedProfileNeighbors, profileGraph_adj, G_tilde, matchingGraph_adj]
    · simp [mem_closedProfileNeighbors, profileGraph_adj, G_tilde, matchingGraph_adj, x₀,
        EuclideanSpace.norm_eq]; norm_num
    · simp [mem_closedProfileNeighbors]
  have hstep0 : mixedHKStep 1 G_tilde α x₀ 0 = WithLp.toLp 2 ![1 / 10] := by
    rw [mixedHKStep_apply_eq_avg, hN0, Finset.card_pair (by decide), Finset.sum_pair (by decide)]
    ext k; fin_cases k; simp [α, x₀]; norm_num
  have hstep1 : mixedHKStep 1 G_tilde α x₀ 1 = WithLp.toLp 2 ![1 / 10] := by
    rw [mixedHKStep_apply_eq_avg, hN1, Finset.card_pair (by decide), Finset.sum_pair (by decide)]
    ext k; fin_cases k; simp [α, x₀]; norm_num
  have hstep2 : mixedHKStep 1 G_tilde α x₀ 2 = WithLp.toLp 2 ![-(9 / 10)] := by
    rw [mixedHKStep_apply_eq_avg, hN2, Finset.card_singleton, Finset.sum_singleton]
    ext k; fin_cases k; simp [α, x₀]
  have hZ0 : quadraticClippedEnergy 1 x₀ = 37 / 10 := by
    simp only [quadraticClippedEnergy_def, Fin.sum_univ_three]
    simp [x₀, EuclideanSpace.norm_sq_eq]; norm_num
  have hZ1 : quadraticClippedEnergy 1 (mixedHKStep 1 G_tilde α x₀) = 4 := by
    simp only [quadraticClippedEnergy_def, Fin.sum_univ_three, hstep0, hstep1, hstep2]
    simp [EuclideanSpace.norm_sq_eq]; norm_num
  exact ⟨hconn, hα, hZ0, hZ1, by linarith⟩

/-- **Strict increase of complete clipped quadratic energy in the classical Deffuant model
(`μ = 1/2`)**: on `Fin 3`, `EuclideanSpace ℝ (Fin 1)`, `ε = 1`, `G_tilde = matchingGraph {s(0, 1)}`,
`α = ![0, 0, 1]`, and `x₀ = ![0, 1/5, -9/10]`, one Deffuant pair step gives `Z(1, x₀) = 37/10`
and `Z(1, x₁) = 4 > 37/10`. -/
theorem quadraticClippedEnergy_lt_step_of_deffuant :
    let G_tilde : SimpleGraph (Fin 3) := matchingGraph {s(0, 1)}
    let α : Fin 3 → ℝ := ![0, 0, 1]
    let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1 / 5], WithLp.toLp 2 ![-(9 / 10)]]
    (∀ i : Fin 3, α i ∈ Set.Icc 0 1) ∧
      quadraticClippedEnergy 1 x₀ = 37 / 10 ∧
      quadraticClippedEnergy 1 (mixedHKStep 1 G_tilde α x₀) = 4 ∧
      quadraticClippedEnergy 1 x₀ < quadraticClippedEnergy 1 (mixedHKStep 1 G_tilde α x₀) := by
  intro G_tilde α x₀
  have hα : ∀ i : Fin 3, α i ∈ Set.Icc 0 1 := fun i ↦ by fin_cases i <;> simp [α]
  have hN0 : closedProfileNeighbors 1 G_tilde x₀ 0 = {0, 1} := by
    ext j
    fin_cases j
    · simp [mem_closedProfileNeighbors]
    · simp [mem_closedProfileNeighbors, profileGraph_adj, G_tilde, matchingGraph_adj, x₀,
        EuclideanSpace.norm_eq]; norm_num
    · simp [mem_closedProfileNeighbors, profileGraph_adj, G_tilde, matchingGraph_adj]
  have hN1 : closedProfileNeighbors 1 G_tilde x₀ 1 = {0, 1} := by
    ext j
    fin_cases j
    · simp [mem_closedProfileNeighbors, profileGraph_adj, G_tilde, matchingGraph_adj, x₀,
        EuclideanSpace.norm_eq]; norm_num
    · simp [mem_closedProfileNeighbors]
    · simp [mem_closedProfileNeighbors, profileGraph_adj, G_tilde, matchingGraph_adj]
  have hstep0 : mixedHKStep 1 G_tilde α x₀ 0 = WithLp.toLp 2 ![1 / 10] := by
    rw [mixedHKStep_apply_eq_avg, hN0, Finset.card_pair (by decide), Finset.sum_pair (by decide)]
    ext k; fin_cases k; simp [α, x₀]; norm_num
  have hstep1 : mixedHKStep 1 G_tilde α x₀ 1 = WithLp.toLp 2 ![1 / 10] := by
    rw [mixedHKStep_apply_eq_avg, hN1, Finset.card_pair (by decide), Finset.sum_pair (by decide)]
    ext k; fin_cases k; simp [α, x₀]; norm_num
  have hstep2 : mixedHKStep 1 G_tilde α x₀ 2 = WithLp.toLp 2 ![-(9 / 10)] := by
    rw [mixedHKStep_of_stubborn 1 G_tilde x₀ (by simp [α])]; rfl
  have hZ0 : quadraticClippedEnergy 1 x₀ = 37 / 10 := by
    simp only [quadraticClippedEnergy_def, Fin.sum_univ_three]
    simp [x₀, EuclideanSpace.norm_sq_eq]; norm_num
  have hZ1 : quadraticClippedEnergy 1 (mixedHKStep 1 G_tilde α x₀) = 4 := by
    simp only [quadraticClippedEnergy_def, Fin.sum_univ_three, hstep0, hstep1, hstep2]
    simp [EuclideanSpace.norm_sq_eq]; norm_num
  exact ⟨hα, hZ0, hZ1, by linarith⟩

/-- **Positive-probability failure of the unweighted total-squared-jump bound for asynchronous HK
on time-varying social graphs**: on `Fin 3` (`asyncHKMeasure 2`, `asyncHKStubbornness`) with
`ε = 1`, `x₀ = ![0, 2/3, 1]`, and `G t` alternating between `{s(0, 1)}` (even `t`) and `{s(1, 2)}`
(odd `t`), the cylinder event `{ω | ∀ t < 82, ω t = 1}` has strictly positive probability
`(1/3)^82 > 0`, and on every path in this event
`4 ∑_{t < 82} ∑_{i : α_i(t) < 1} ‖x_i(t) - x_i(t+1)‖^2 = 328/9 > 9 = 3^2 · 1^2`. -/
theorem exists_asyncHK_timeVarying_sum_norm_sub_sq_gt :
    let G : ℕ → SimpleGraph (Fin 3) :=
      fun t ↦ if Even t then matchingGraph {s(0, 1)} else matchingGraph {s(1, 2)}
    let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![2 / 3], WithLp.toLp 2 ![1]]
    let E : Set (ℕ → Fin 3) := {ω | ∀ t < 82, ω t = 1}
    0 < asyncHKMeasure 2 E ∧
      ∀ ω ∈ E,
        let x := mixedHKTrajectory 1 G (fun s ↦ asyncHKStubbornness s ω) x₀
        (3 : ℝ) ^ 2 * 1 ^ 2 <
          4 * ∑ t ∈ Finset.range 82, ∑ i : Fin 3, ‖x t i - x (t + 1) i‖ ^ 2 := by
  intro G x₀ E
  refine ⟨?_, ?_⟩
  · -- Cylinder probability equals `(1/3)^82 > 0`.
    have : IsProbabilityMeasure (((2 + 1 : ℝ≥0∞)⁻¹ • Measure.count : Measure (Fin 3))) := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul, Measure.count_univ]
      have h3 : (2 + 1 : ℝ≥0∞) = 3 := by norm_num
      rw [h3]
      simpa [Nat.card_fin] using
        ENNReal.inv_mul_cancel (a := (3 : ℝ≥0∞)) (by norm_num) (by norm_num)
    have hE_eq : E = Set.pi (Finset.range 82 : Set ℕ) (fun _ ↦ ({(1 : Fin 3)} : Set (Fin 3))) := by
      ext ω; simp [E, Set.mem_pi]
    rw [hE_eq, asyncHKMeasure_def, Measure.infinitePi_pi]
    · simp only [Finset.prod_const, Finset.card_range, smul_apply, Measure.count_singleton,
        smul_eq_mul, mul_one]
      exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) 82
    · intro _ _; exact measurableSet_singleton 1
  · intro ω hω x
    -- On `E`, `x t 0 = 0`, `x t 2 = 1`, and `x t 1` oscillates between `2/3` and `1/3`.
    have hosc : ∀ t ≤ 82,
        x t 0 = WithLp.toLp 2 ![0] ∧ x t 2 = WithLp.toLp 2 ![1] ∧
          x t 1 = if Even t then WithLp.toLp 2 ![2 / 3] else WithLp.toLp 2 ![1 / 3] := by
      intro t ht
      induction t with
      | zero => simp [x, x₀]
      | succ s ih =>
        obtain ⟨h0s, h2s, h1s⟩ := ih (Nat.le_of_succ_le ht)
        have hωs : ω s = 1 := hω s (Nat.lt_of_succ_le ht)
        have h0' : x (s + 1) 0 = WithLp.toLp 2 ![0] := by
          dsimp only [x]
          rw [mixedHKTrajectory_succ, mixedHKStep_of_stubborn _ _ _ (by simp [hωs])]; exact h0s
        have h2' : x (s + 1) 2 = WithLp.toLp 2 ![1] := by
          dsimp only [x]
          rw [mixedHKTrajectory_succ, mixedHKStep_of_stubborn _ _ _ (by simp [hωs])]; exact h2s
        have h1' : x (s + 1) 1 =
            if Even (s + 1) then WithLp.toLp 2 ![2 / 3] else WithLp.toLp 2 ![1 / 3] := by
          by_cases hev : Even s
          · have hnot : ¬ Even (s + 1) := by rwa [Nat.even_add_one, not_not]
            have hN1 : closedProfileNeighbors 1 (G s) (x s) 1 = {0, 1} := by
              ext j
              fin_cases j
              · simp [mem_closedProfileNeighbors, profileGraph_adj, G, hev, matchingGraph_adj,
                  h0s, h1s, EuclideanSpace.norm_eq]; norm_num
              · simp [mem_closedProfileNeighbors]
              · simp [mem_closedProfileNeighbors, profileGraph_adj, G, hev, matchingGraph_adj]
            simp only [hnot, ↓reduceIte]
            dsimp only [x] at h0s h1s ⊢
            rw [mixedHKTrajectory_succ, mixedHKStep_apply_eq_avg, hN1,
              Finset.card_pair (by decide), Finset.sum_pair (by decide)]
            ext k; fin_cases k
            simp [hωs, h0s, h1s, hev]; norm_num
          · have hev' : Even (s + 1) := by rwa [Nat.even_add_one]
            have hN1 : closedProfileNeighbors 1 (G s) (x s) 1 = {1, 2} := by
              ext j
              fin_cases j
              · simp [mem_closedProfileNeighbors, profileGraph_adj, G, hev, matchingGraph_adj]
              · simp [mem_closedProfileNeighbors]
              · simp [mem_closedProfileNeighbors, profileGraph_adj, G, hev, matchingGraph_adj,
                  h1s, h2s, EuclideanSpace.norm_eq]; norm_num
            simp only [hev', ↓reduceIte]
            dsimp only [x] at h2s h1s ⊢
            rw [mixedHKTrajectory_succ, mixedHKStep_apply_eq_avg, hN1,
              Finset.card_pair (by decide), Finset.sum_pair (by decide)]
            ext k; fin_cases k
            simp [hωs, h2s, h1s, hev]; norm_num
        exact ⟨h0', h2', h1'⟩
    have hstep_val : ∀ t ∈ Finset.range 82,
        ∑ i : Fin 3, ‖x t i - x (t + 1) i‖ ^ 2 = (1 / 9 : ℝ) := by
      intro t ht
      have hlt : t < 82 := Finset.mem_range.mp ht
      obtain ⟨h0t, h2t, h1t⟩ := hosc t hlt.le
      obtain ⟨h0s, h2s, h1s⟩ := hosc (t + 1) hlt
      rw [Fin.sum_univ_three, h0t, h0s, h2t, h2s, h1t, h1s]
      by_cases hev : Even t
      · have hnot : ¬ Even (t + 1) := by rwa [Nat.even_add_one, not_not]
        simp [hev, hnot, EuclideanSpace.norm_sq_eq]; norm_num
      · have hev' : Even (t + 1) := by rwa [Nat.even_add_one]
        simp [hev, hev', EuclideanSpace.norm_sq_eq]; norm_num
    rw [Finset.sum_congr rfl hstep_val, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num

end Papers.arxiv_2112_13348
