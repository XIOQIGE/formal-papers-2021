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

public import Papers.arxiv_2105_02600.MILP

import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence Between OSDNP and the Mathematical Program `(P)`

This module formalizes the main equivalence theorem of Section 4 (`\label{MILP}`, Theorem, lines
218–278) of Guillot, Aghezzaf, El Faouzi, and Furno (`arXiv:2105.02600v1`), establishing:

1. A canonical bijection (`SubgraphProblem.feasibleSubgraphEquivProgram`, part `i)`) between the
   feasible stop subsets `V_F` of the Optimal Subgraph on Disturbed Network Problem (OSDNP) and the
   feasible solutions `P_F` of the mathematical program `(P)` whenever `M` upper-bounds all
   access walking times `d(u, v)`.
2. Exact objective identity (`SubgraphProblem.totalWeightedTime_eq_programObjective_add`) relating
   `TWT_{V_{sol}}` to the objective of `(P)` up to the fixed shortest-path baseline
   `SubgraphProblem.baseTransitTime`, yielding a canonical bijection
   (`SubgraphProblem.optimalSubgraphEquivProgram`, part `ii)`) between optimal solutions of OSDNP
   and optimal solutions of `(P)`.

## Main declarations

- `Papers.«arxiv-2105.02600».SubgraphProblem.stopIndicator`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.supportStops`: indicator encoding
  `V_{sol} ↦ x_{V_{sol}}` and decoding `x ↦ {v ∈ V | x(v) = 1}`.
- `Papers.«arxiv-2105.02600».SubgraphProblem.isProgramFeasible_stopIndicator`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.feasibleSubgraphEquivProgram`: part `i)` one-to-one
  correspondence between feasible solutions of `(P)` and feasible solutions of OSDNP.
- `Papers.«arxiv-2105.02600».SubgraphProblem.baseTransitTime`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.totalWeightedTime_eq_programObjective_add`,
  `Papers.«arxiv-2105.02600».SubgraphProblem.optimalSubgraphEquivProgram`: part `ii)` one-to-one
  correspondence between optimal solutions of `(P)` and optimal solutions of OSDNP.

## Source correspondence

Compiled source `main.tex` (`arXiv:2105.02600v1`), Section 4
(`\label{MILP}`, Theorem and proof, lines 218–278):

- Lines 230–239 (`x_{V_{sol}}`) and line 259 (`V_{sol} = {v ∈ V | x(v) = 1}`): `stopIndicator`,
  `supportStops`, `supportStops_stopIndicator`, `stopIndicator_supportStops`.
- Theorem part `i)` (line 223, proof lines 230–264):
  `isProgramFeasible_stopIndicator`, `isFeasibleSubgraph_supportStops`,
  `programFeasible_dVar_eq_dAccSubset`, `feasibleSubgraphEquivProgram`.
- Theorem part `ii)` (line 224, proof lines 265–277):
  `baseTransitTime`, `totalWeightedTime_eq_programObjective_add`,
  `isOptimalSubgraph_iff_isProgramOptimal`, `optimalSubgraphEquivProgram`,
  `exists_isProgramOptimal_of_nonempty`.

## Formalization notes

Uses the binary `$0/1$` encoding `x v ≤ 1` documented in `MILP.lean` and `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2105_02600

open Finset

noncomputable section

namespace SubgraphProblem

section StopIndicatorMaps

variable {V : Type*} [DecidableEq V]

/-- Binary indicator vector `x_{V_{sol}} : V → ℕ` taking value `1` on `vSol` and `0` outside. -/
def stopIndicator (vSol : Finset V) (v : V) : ℕ :=
  if v ∈ vSol then 1 else 0

/-- Definitional equality for `stopIndicator`. -/
lemma stopIndicator_def (vSol : Finset V) (v : V) :
    stopIndicator vSol v = if v ∈ vSol then 1 else 0 :=
  rfl

/-- Evaluation of `stopIndicator` for `v ∈ vSol`. -/
@[simp, grind =]
lemma stopIndicator_of_mem {vSol : Finset V} {v : V} (hv : v ∈ vSol) :
    stopIndicator vSol v = 1 :=
  ite_eq_left hv

/-- Evaluation of `stopIndicator` for `v ∉ vSol`. -/
@[simp, grind =]
lemma stopIndicator_of_notMem {vSol : Finset V} {v : V} (hv : v ∉ vSol) :
    stopIndicator vSol v = 0 :=
  ite_eq_right hv

/-- Every coordinate of `stopIndicator vSol` is at most `1`. -/
lemma stopIndicator_le_one (vSol : Finset V) (v : V) : stopIndicator vSol v ≤ 1 := by
  dsimp only [stopIndicator]
  split_ifs <;> omega

/-- Sum of `stopIndicator vSol` over `V` equals `vSol.card`. -/
lemma sum_stopIndicator [Fintype V] (vSol : Finset V) :
    ∑ v : V, (stopIndicator vSol v : ℝ) = (vSol.card : ℝ) := by
  simp only [stopIndicator_def, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← Finset.sum_filter]
  have hFilt : Finset.univ.filter (fun v ↦ v ∈ vSol) = vSol := by
    ext v; simp
  simp [hFilt]

end StopIndicatorMaps

section SupportStopsMaps

variable {V : Type*} [Fintype V]

/-- Stop subset `V_{sol}(x) = {v ∈ V | x(v) = 1}` decoded from a binary vector `x : V → ℕ`. -/
def supportStops (x : V → ℕ) : Finset V :=
  Finset.univ.filter (fun v ↦ x v = 1)

/-- Definitional equality for `supportStops`. -/
lemma supportStops_def (x : V → ℕ) :
    supportStops x = Finset.univ.filter (fun v ↦ x v = 1) :=
  rfl

/-- Membership characterization for `supportStops`. -/
@[simp, grind =]
lemma mem_supportStops_iff {x : V → ℕ} {v : V} :
    v ∈ supportStops x ↔ x v = 1 := by
  simp [supportStops_def]

/-- Decoding `stopIndicator vSol` recovers `vSol`. -/
@[simp, grind =]
lemma supportStops_stopIndicator [DecidableEq V] (vSol : Finset V) :
    supportStops (stopIndicator vSol) = vSol := by
  ext v
  simp [stopIndicator_def]

/-- Encoding `supportStops x` recovers `x` whenever `∀ v, x v ≤ 1`. -/
lemma stopIndicator_supportStops [DecidableEq V] {x : V → ℕ} (hx : ∀ v : V, x v ≤ 1) :
    stopIndicator (supportStops x) = x := by
  ext v
  have hxv := hx v
  by_cases hv : x v = 1
  · simp [hv]
  · simp [hv]
    omega

/-- Sum of a binary vector `x : V → ℕ` over `V` equals `(supportStops x).card`. -/
lemma sum_eq_card_supportStops {x : V → ℕ} (hx : ∀ v : V, x v ≤ 1) :
    ∑ v : V, (x v : ℝ) = ((supportStops x).card : ℝ) := by
  classical
  conv_lhs => rw [← stopIndicator_supportStops hx]
  exact sum_stopIndicator (supportStops x)

end SupportStopsMaps

section FeasibleCorrespondence

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Nonempty V]

/-- For a feasible stop subset `vSol`, the minimum of `bigMExpr M (stopIndicator vSol) u` over
`admissibleStops u` equals `dAccSubset vSol hv u`. -/
lemma dAccSubset_eq_inf_bigMExpr (I : SubgraphProblem U V) {M : ℝ}
    (hM : ∀ u v, I.net.accessTime u v ≤ M) {vSol : Finset V} (hv : vSol.Nonempty)
    (hAcc : ∀ u : U, I.net.dAccSubset vSol hv u ≤ I.accessFactor u * I.net.dAcc u) (u : U) :
    ∃ hDu : (I.admissibleStops u).Nonempty,
      I.net.dAccSubset vSol hv u =
        (I.admissibleStops u).inf' hDu (fun v ↦ I.bigMExpr M (stopIndicator vSol) u v) := by
  obtain ⟨vStar, hvStarMem, hvStarEq⟩ := I.net.exists_min_dAccSubset vSol hv u
  have hvStarAdm : vStar ∈ I.admissibleStops u := by
    rw [mem_admissibleStops_iff, hvStarEq]
    exact hAcc u
  have hDu : (I.admissibleStops u).Nonempty := ⟨vStar, hvStarAdm⟩
  refine ⟨hDu, le_antisymm ?_ ?_⟩
  · rw [Finset.le_inf'_iff]
    intro v _
    simp only [bigMExpr_def]
    by_cases hvMem : v ∈ vSol
    · simp only [stopIndicator_of_mem hvMem, Nat.cast_one, sub_self, zero_mul, add_zero]
      exact I.net.dAccSubset_le hv u hvMem
    · simp only [stopIndicator_of_notMem hvMem, Nat.cast_zero, sub_zero, one_mul]
      have hNonneg : 0 ≤ I.net.accessTime u v := I.net.accessTime_nonneg u v
      have hBound : I.net.accessTime u vStar ≤ M := hM u vStar
      linarith
  · refine le_trans (Finset.inf'_le (fun v ↦ I.bigMExpr M (stopIndicator vSol) u v) hvStarAdm) ?_
    simp [bigMExpr_def, stopIndicator_of_mem hvStarMem, hvStarEq]

/-- Forward map (`\label{MILP}`, Theorem `i)`): every feasible subgraph `vSol` maps to a feasible
solution `(stopIndicator vSol, dAccSubset vSol hv)` of `(P)`. -/
theorem isProgramFeasible_stopIndicator (I : SubgraphProblem U V) {M : ℝ}
    (hM : ∀ u v, I.net.accessTime u v ≤ M) {vSol : Finset V}
    (hFeas : I.IsFeasibleSubgraph vSol) :
    I.IsProgramFeasible M (stopIndicator vSol)
      (fun u ↦ I.net.dAccSubset vSol hFeas.nonempty u) := by
  refine ⟨stopIndicator_le_one vSol, fun u ↦ I.net.dAccSubset_nonneg vSol hFeas.nonempty u,
    fun u ↦ ?_, fun u ↦ I.dAccSubset_eq_inf_bigMExpr hM hFeas.nonempty hFeas.access_le u,
    fun u₁ u₂ ↦ hFeas.travel_le u₁ u₂, ?_⟩
  · obtain ⟨vStar, hvStarMem, hvStarEq⟩ := I.net.exists_min_dAccSubset vSol hFeas.nonempty u
    have hvStarAdm : vStar ∈ I.admissibleStops u := by
      rw [mem_admissibleStops_iff, hvStarEq]
      exact hFeas.access_le u
    have hTerm : (1 : ℝ) ≤ (stopIndicator vSol vStar : ℝ) := by
      simp [stopIndicator_of_mem hvStarMem]
    exact le_trans hTerm (Finset.single_le_sum
      (fun v _ ↦ (Nat.cast_nonneg (stopIndicator vSol v) : (0 : ℝ) ≤ _)) hvStarAdm)
  · rw [sum_stopIndicator]
    exact hFeas.card_le

/-- Nonemptiness of `supportStops x` for any feasible solution `(x, dVar)` of `(P)`. -/
lemma supportStops_nonempty_of_isProgramFeasible (I : SubgraphProblem U V) {M : ℝ} {x : V → ℕ}
    {dVar : U → ℝ} (hProg : I.IsProgramFeasible M x dVar) [Nonempty U] :
    (supportStops x).Nonempty := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  rcases hProg with ⟨hxBin, _, hC1, _, _, _⟩
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hZero : ∑ v ∈ I.admissibleStops u₀, (x v : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hvNot : v ∉ supportStops x := by simp [hEmpty]
    rw [mem_supportStops_iff] at hvNot
    have hxv := hxBin v
    have hEq0 : x v = 0 := by omega
    simp [hEq0]
  have hOne := hC1 u₀
  linarith

/-- For any feasible solution `(x, dVar)` of `(P)` on a nonempty centroid set `U`, `dVar u`
coincides with `dAccSubset (supportStops x) hv u`. -/
lemma programFeasible_dVar_eq_dAccSubset (I : SubgraphProblem U V) {M : ℝ}
    (hM : ∀ u v, I.net.accessTime u v ≤ M) {x : V → ℕ} {dVar : U → ℝ}
    (hProg : I.IsProgramFeasible M x dVar) (hv : (supportStops x).Nonempty) (u : U) :
    dVar u = I.net.dAccSubset (supportStops x) hv u := by
  rcases hProg with ⟨hxBin, _, hC1, hC2, _, _⟩
  obtain ⟨hDu, hdEq⟩ := hC2 u
  have hExistsAdm : ∃ v₁ ∈ I.admissibleStops u, x v₁ = 1 := by
    by_contra hNone
    push Not at hNone
    have hSumZero : ∑ v ∈ I.admissibleStops u, (x v : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun v hvMem ↦ ?_
      have hxv := hxBin v
      have hNe := hNone v hvMem
      have hEq0 : x v = 0 := by omega
      simp [hEq0]
    have hOne := hC1 u
    linarith
  obtain ⟨v₁, hv₁Adm, hxv₁⟩ := hExistsAdm
  have hv₁Sup : v₁ ∈ supportStops x := (mem_supportStops_iff).2 hxv₁
  refine le_antisymm ?_ ?_
  · obtain ⟨vMin, hvMinSup, hvMinEq⟩ := I.net.exists_min_dAccSubset (supportStops x) hv u
    rw [← hvMinEq, hdEq]
    by_cases hvMinAdm : vMin ∈ I.admissibleStops u
    · refine le_trans (Finset.inf'_le (fun v ↦ I.bigMExpr M x u v) hvMinAdm) ?_
      have hxvMin : x vMin = 1 := (mem_supportStops_iff).1 hvMinSup
      simp [bigMExpr_def, hxvMin]
    · have hLt₁ : I.net.accessTime u v₁ ≤ I.accessFactor u * I.net.dAcc u :=
        (mem_admissibleStops_iff I).1 hv₁Adm
      have hGtMin : ¬ (I.net.accessTime u vMin ≤ I.accessFactor u * I.net.dAcc u) := by
        simpa [mem_admissibleStops_iff] using hvMinAdm
      have hLe₁ : I.net.dAccSubset (supportStops x) hv u ≤ I.net.accessTime u v₁ :=
        I.net.dAccSubset_le hv u hv₁Sup
      linarith
  · rw [hdEq, Finset.le_inf'_iff]
    intro v _
    simp only [bigMExpr_def]
    by_cases hxv : x v = 1
    · have hvSup : v ∈ supportStops x := (mem_supportStops_iff).2 hxv
      simp only [hxv, Nat.cast_one, sub_self, zero_mul, add_zero]
      exact I.net.dAccSubset_le hv u hvSup
    · have hxvLe := hxBin v
      have hxv0 : x v = 0 := by omega
      simp only [hxv0, Nat.cast_zero, sub_zero, one_mul]
      have hNonneg : 0 ≤ I.net.accessTime u v := I.net.accessTime_nonneg u v
      have hBound : I.net.accessTime u v₁ ≤ M := hM u v₁
      have hLe₁ : I.net.dAccSubset (supportStops x) hv u ≤ I.net.accessTime u v₁ :=
        I.net.dAccSubset_le hv u hv₁Sup
      linarith

/-- Inverse map (`\label{MILP}`, Theorem `i)`): for any feasible solution `(x, dVar)` of `(P)`,
`supportStops x` is a feasible subgraph of OSDNP. -/
theorem isFeasibleSubgraph_supportStops (I : SubgraphProblem U V) {M : ℝ}
    (hM : ∀ u v, I.net.accessTime u v ≤ M) {x : V → ℕ} {dVar : U → ℝ}
    (hProg : I.IsProgramFeasible M x dVar) [Nonempty U] :
    I.IsFeasibleSubgraph (supportStops x) := by
  have hv : (supportStops x).Nonempty := I.supportStops_nonempty_of_isProgramFeasible hProg
  have hdEq : ∀ u : U, dVar u = I.net.dAccSubset (supportStops x) hv u :=
    fun u ↦ I.programFeasible_dVar_eq_dAccSubset hM hProg hv u
  rcases hProg with ⟨hxBin, _, hC1, _, hC3, hC4⟩
  refine ⟨hv, fun u ↦ ?_, fun u₁ u₂ ↦ ?_, ?_⟩
  · have hExistsAdm : ∃ v₁ ∈ I.admissibleStops u, x v₁ = 1 := by
      by_contra hNone
      push Not at hNone
      have hSumZero : ∑ v ∈ I.admissibleStops u, (x v : ℝ) = 0 := by
        refine Finset.sum_eq_zero fun v hvMem ↦ ?_
        have hxv := hxBin v
        have hNe := hNone v hvMem
        have hEq0 : x v = 0 := by omega
        simp [hEq0]
      have hOne := hC1 u
      linarith
    obtain ⟨v₁, hv₁Adm, hxv₁⟩ := hExistsAdm
    have hv₁Sup : v₁ ∈ supportStops x := (mem_supportStops_iff).2 hxv₁
    exact le_trans (I.net.dAccSubset_le hv u hv₁Sup) ((mem_admissibleStops_iff I).1 hv₁Adm)
  · simp only [TransitNetwork.optTravelTime_def, ← hdEq]
    exact hC3 u₁ u₂
  · rw [← sum_eq_card_supportStops hxBin]
    exact hC4

/-- Theorem (`\label{MILP}`, part `i)`, lines 223 & 230–264): explicit bijection between the
feasible stop subsets `V_F` of OSDNP and the feasible solutions `P_F` of `(P)`. -/
def feasibleSubgraphEquivProgram (I : SubgraphProblem U V) {M : ℝ}
    (hM : ∀ u v, I.net.accessTime u v ≤ M) [Nonempty U] :
    {vSol : Finset V // I.IsFeasibleSubgraph vSol} ≃
      {p : (V → ℕ) × (U → ℝ) // I.IsProgramFeasible M p.1 p.2} where
  toFun s :=
    ⟨(stopIndicator s.1, fun u ↦ I.net.dAccSubset s.1 s.2.nonempty u),
      I.isProgramFeasible_stopIndicator hM s.2⟩
  invFun p :=
    ⟨supportStops p.1.1, I.isFeasibleSubgraph_supportStops hM p.2⟩
  left_inv s := by
    ext v
    simp
  right_inv p := by
    rcases p with ⟨⟨x, dVar⟩, hProg⟩
    have hv := I.supportStops_nonempty_of_isProgramFeasible hProg
    have hxBin := hProg.1
    apply Subtype.ext
    apply Prod.ext
    · exact stopIndicator_supportStops hxBin
    · ext u
      exact (I.programFeasible_dVar_eq_dAccSubset hM hProg hv u).symm

end FeasibleCorrespondence

section OptimalCorrespondence

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Nonempty V]

/-- Fixed origin-destination transit baseline
`∑_{(u₁, u₂) ∈ U²} OD[u₁][u₂] PC[acc(u₁)][acc(u₂)]` independent of the chosen stop subset. -/
def baseTransitTime (I : SubgraphProblem U V) : ℝ :=
  ∑ u₁ : U, ∑ u₂ : U,
    (I.net.demand u₁ u₂ : ℝ) * I.net.shortestPathCost (I.net.acc u₁) (I.net.acc u₂)

/-- Definitional equality for `baseTransitTime`. -/
lemma baseTransitTime_def (I : SubgraphProblem U V) :
    I.baseTransitTime =
      ∑ u₁ : U, ∑ u₂ : U,
        (I.net.demand u₁ u₂ : ℝ) * I.net.shortestPathCost (I.net.acc u₁) (I.net.acc u₂) :=
  rfl

/-- Exact objective relation (`\label{MILP}`, proof of `ii)`, lines 268–274):
`TWT_{V_{sol}} = programObjective (d_{acc}^{V_{sol}}) + baseTransitTime`. -/
theorem totalWeightedTime_eq_programObjective_add (I : SubgraphProblem U V) (vSol : Finset V)
    (hv : vSol.Nonempty) :
    I.net.totalWeightedTime vSol hv =
      I.programObjective (fun u ↦ I.net.dAccSubset vSol hv u) + I.baseTransitTime := by
  simp only [TransitNetwork.totalWeightedTime_def, TransitNetwork.optTravelTime_def,
    programObjective_def, baseTransitTime_def, mul_add, Finset.sum_add_distrib]

/-- Optimality of `vStar` in OSDNP is equivalent to optimality of
`(stopIndicator vStar, dAccSubset vStar hvStar)` in `(P)`. -/
theorem isOptimalSubgraph_iff_isProgramOptimal (I : SubgraphProblem U V) {M : ℝ}
    (hM : ∀ u v, I.net.accessTime u v ≤ M) [Nonempty U] {vStar : Finset V}
    (hvStar : vStar.Nonempty) :
    I.IsOptimalSubgraph vStar ↔
      I.IsProgramOptimal M (stopIndicator vStar)
        (fun u ↦ I.net.dAccSubset vStar hvStar u) := by
  constructor
  · rintro ⟨_, hFeasStar, hMinStar⟩
    refine ⟨I.isProgramFeasible_stopIndicator hM hFeasStar, fun x dVar hProg ↦ ?_⟩
    have hvSup := I.supportStops_nonempty_of_isProgramFeasible hProg
    have hSupFeas := I.isFeasibleSubgraph_supportStops hM hProg
    have hdEq : dVar = fun u ↦ I.net.dAccSubset (supportStops x) hvSup u := by
      ext u
      exact I.programFeasible_dVar_eq_dAccSubset hM hProg hvSup u
    have hTwtLe := hMinStar (supportStops x) hvSup hSupFeas
    rw [I.totalWeightedTime_eq_programObjective_add vStar hvStar,
      I.totalWeightedTime_eq_programObjective_add (supportStops x) hvSup, ← hdEq] at hTwtLe
    linarith
  · rintro ⟨hProgStar, hMinProg⟩
    have hFeasStar : I.IsFeasibleSubgraph vStar := by
      simpa using I.isFeasibleSubgraph_supportStops hM hProgStar
    refine ⟨hvStar, hFeasStar, fun vSol hv hFeasSol ↦ ?_⟩
    have hProgSol := I.isProgramFeasible_stopIndicator hM hFeasSol
    have hObjLe := hMinProg (stopIndicator vSol) (fun u ↦ I.net.dAccSubset vSol hv u) hProgSol
    rw [I.totalWeightedTime_eq_programObjective_add vStar hvStar,
      I.totalWeightedTime_eq_programObjective_add vSol hv]
    linarith

/-- Theorem (`\label{MILP}`, part `ii)`, lines 224 & 265–277): explicit bijection between the
optimal solutions of OSDNP and the optimal solutions of `(P)`. -/
def optimalSubgraphEquivProgram (I : SubgraphProblem U V) {M : ℝ}
    (hM : ∀ u v, I.net.accessTime u v ≤ M) [Nonempty U] :
    {vStar : Finset V // I.IsOptimalSubgraph vStar} ≃
      {p : (V → ℕ) × (U → ℝ) // I.IsProgramOptimal M p.1 p.2} where
  toFun s :=
    ⟨(stopIndicator s.1, fun u ↦ I.net.dAccSubset s.1 s.2.1 u),
      (I.isOptimalSubgraph_iff_isProgramOptimal hM s.2.1).1 s.2⟩
  invFun p :=
    ⟨supportStops p.1.1, by
      have hv := I.supportStops_nonempty_of_isProgramFeasible p.2.1
      rw [I.isOptimalSubgraph_iff_isProgramOptimal hM hv]
      have hxBin := p.2.1.1
      have hdEq : (fun u ↦ I.net.dAccSubset (supportStops p.1.1) hv u) = p.1.2 := by
        ext u
        exact (I.programFeasible_dVar_eq_dAccSubset hM p.2.1 hv u).symm
      rw [stopIndicator_supportStops hxBin, hdEq]
      exact p.2⟩
  left_inv s := by
    ext v
    simp
  right_inv p := by
    rcases p with ⟨⟨x, dVar⟩, hOpt⟩
    have hv := I.supportStops_nonempty_of_isProgramFeasible hOpt.1
    have hxBin := hOpt.1.1
    apply Subtype.ext
    apply Prod.ext
    · exact stopIndicator_supportStops hxBin
    · ext u
      exact (I.programFeasible_dVar_eq_dAccSubset hM hOpt.1 hv u).symm

/-- Existence of an optimal solution for `(P)` whenever OSDNP (equivalently `(P)`) is feasible. -/
theorem exists_isProgramOptimal_of_nonempty (I : SubgraphProblem U V) {M : ℝ}
    (hM : ∀ u v, I.net.accessTime u v ≤ M) [Nonempty U]
    (hne : ∃ vSol : Finset V, I.IsFeasibleSubgraph vSol) :
    ∃ (xStar : V → ℕ) (dStar : U → ℝ), I.IsProgramOptimal M xStar dStar := by
  obtain ⟨vStar, hvStarOpt⟩ := I.exists_isOptimalSubgraph_of_nonempty hne
  let s : {vStar : Finset V // I.IsOptimalSubgraph vStar} := ⟨vStar, hvStarOpt⟩
  let p := I.optimalSubgraphEquivProgram hM s
  exact ⟨p.1.1, p.1.2, p.2⟩

end OptimalCorrespondence

end SubgraphProblem

end

end Papers.arxiv_2105_02600
