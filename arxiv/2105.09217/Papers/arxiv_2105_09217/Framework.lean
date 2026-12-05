module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan K. Mishra, Gautam K. Das,
   "Approximation Algorithms For The Euclidean Dispersion Problems", arXiv:2105.09217,
   https://arxiv.org/abs/2105.09217. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2105_09217.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Common Framework for Euclidean Dispersion (`Algorithm 2`)

This module formalizes the common dispersion framework (`Algorithm 2`, lines
191–227 of `main.tex`, `arXiv:2105.09217`), parameterized over a metric space `X`, neighborhood
count `γ`, and approximation factor `λ`, instrumented in `Cslib.Algorithms.Lean.TimeM ℕ`.

In line 10, the framework chooses a point `p ∈ P \ Sᵢ` minimizing
`pointCost γ p Sᵢ` among all feasible candidates satisfying `dispersionCost γ (insert p Sᵢ) ≥ ρ`,
as used throughout the paper's proofs in Sections 4.1, 4.2, and 4.3 (see
`Papers/arxiv_2105_09217/README.md` `## Formalization Notes` and
`algorithm2_line10_unconstrained_fails` in `TwoDispLineFast.lean` for a concrete counterexample
to the
unconstrained reading).

## Main definitions

- `dispersionFactor`: line-1 factor `λ` (`1` on a line, `2√3` for `2`-dispersion in `ℝ²`, `2` for
  `1`-dispersion in `ℝ²`).
- `dispersionInnerStepM`: line-10 feasible minimum-cost selection step.
- `dispersionInnerLoopM`: lines 7–15 iterative point-addition `while` loop.
- `dispersionAlgorithm`: complete Algorithm 2 enumerating all `(γ + 1)`-subsets `S_{γ+1} ⊆ P`.

## Main results

- `dispersionInnerStepM_spec`: exact feasibility, optimality, and time bound for line 10.
- `dispersionInnerLoopM_isSome_of_invariant`: general inductive criterion guaranteeing that the
  inner loop succeeds up to size `k`.
- `dispersionAlgorithm_spec`: general soundness theorem for Algorithm 2 shared by Sections 4.1,
  4.2, and 4.3.
- `dispersionAlgorithm_time_le`: explicit polynomial running-time bound for Algorithm 2.
-/

public section

namespace Papers.arxiv_2105_09217

open Cslib.Algorithms.Lean

/-- Approximation factor `λ` assigned in line 1 of Algorithm 2:
`1` when points lie on a line, `2√3` for `2`-dispersion in `ℝ²`, and `2` for `1`-dispersion
in `ℝ²`. -/
noncomputable def dispersionFactor (γ : ℕ) (onLine : Bool) : ℝ :=
  if onLine then 1 else if γ = 2 then 2 * Real.sqrt 3 else 2

/-- On a line, Algorithm 2 sets `λ = 1`. -/
@[simp]
theorem dispersionFactor_line (γ : ℕ) : dispersionFactor γ true = 1 := by
  simp [dispersionFactor]

/-- For `2`-dispersion in `ℝ²`, Algorithm 2 sets `λ = 2√3`. -/
@[simp]
theorem dispersionFactor_two_plane : dispersionFactor 2 false = 2 * Real.sqrt 3 := by
  simp [dispersionFactor]

/-- For `1`-dispersion in `ℝ²`, Algorithm 2 sets `λ = 2`. -/
@[simp]
theorem dispersionFactor_one_plane : dispersionFactor 1 false = 2 := by
  simp [dispersionFactor]

section CommonFramework

variable {X : Type*} [PseudoMetricSpace X]

private def addTicksF {α : Type*} (c : ℕ) (m : TimeM ℕ α) : TimeM ℕ α :=
  ⟨m.ret, c + m.time⟩

/-- Timed evaluation of `dispersionCost γ S`, charging `|S|² + 1` operations. -/
noncomputable def evalDispersionCostM (γ : ℕ) (S : Finset X) : TimeM ℕ ℝ :=
  ⟨dispersionCost γ S, S.card * S.card + 1⟩

/-- Timed evaluation of `pointCost γ p S`, charging `|S| + 1` operations. -/
noncomputable def evalPointCostM (γ : ℕ) (p : X) (S : Finset X) : TimeM ℕ ℝ :=
  ⟨pointCost γ p S, S.card + 1⟩

private noncomputable def dispersionInnerScanM (γ : ℕ) (ρ : ℝ) (S : Finset X) :
    Option (X × ℝ) → List X → TimeM ℕ (Option (X × ℝ))
  | best, [] => pure best
  | best, q :: qs => by
    classical
    exact if q ∈ S then
      addTicksF 1 (dispersionInnerScanM γ ρ S best qs)
    else
      let ec := evalDispersionCostM γ (insert q S)
      if ρ ≤ ec.ret then
        let ep := evalPointCostM γ q S
        match best with
        | none =>
          addTicksF (ec.time + 1 + ep.time + 1)
            (dispersionInnerScanM γ ρ S (some (q, ep.ret)) qs)
        | some (_, bestPc) =>
          if ep.ret < bestPc then
            addTicksF (ec.time + 1 + ep.time + 1)
              (dispersionInnerScanM γ ρ S (some (q, ep.ret)) qs)
          else
            addTicksF (ec.time + 1 + ep.time + 1)
              (dispersionInnerScanM γ ρ S best qs)
      else
        addTicksF (ec.time + 1) (dispersionInnerScanM γ ρ S best qs)

/-- Line 10 of Algorithm 2: select `p ∈ P \ S` satisfying
`dispersionCost γ (insert p S) ≥ ρ` and minimizing `pointCost γ p S` among all such feasible
candidates (breaking ties by first appearance in `P`). -/
noncomputable def dispersionInnerStepM (P : List X) (γ : ℕ) (ρ : ℝ) (S : Finset X) :
    TimeM ℕ (Option X) :=
  let scan := dispersionInnerScanM γ ρ S none P
  ⟨scan.ret.map Prod.fst, scan.time⟩

/-- Lines 7–15 of Algorithm 2: iteratively add `steps` points from `P \ S` via
`dispersionInnerStepM`, returning `some S_k` if all `steps` additions succeed and `none`
otherwise. -/
noncomputable def dispersionInnerLoopM (P : List X) (γ : ℕ) (ρ : ℝ) :
    ℕ → Finset X → TimeM ℕ (Option (Finset X))
  | 0, S => pure (some S)
  | steps + 1, S => by
    classical
    let step := dispersionInnerStepM P γ ρ S
    exact match step.ret with
      | none => ⟨none, step.time⟩
      | some p => addTicksF step.time (dispersionInnerLoopM P γ ρ steps (insert p S))

/-- Lines 3–20 of Algorithm 2: loop over candidate initial `(γ + 1)`-subsets, updating `(S_k, β)`
whenever `ρ > β` and the inner loop reaches size `k`. -/
noncomputable def dispersionOuterLoopM (P : List X) (k γ : ℕ) (lam : ℝ) :
    List (Finset X) → Finset X → ℝ → TimeM ℕ (Finset X × ℝ)
  | [], bestS, bestBeta => pure (bestS, bestBeta)
  | S₀ :: rest, bestS, bestBeta =>
    let eα := evalDispersionCostM γ S₀
    let ρ := eα.ret / lam
    if bestBeta < ρ then
      let loop := dispersionInnerLoopM P γ ρ (k - (γ + 1)) S₀
      match loop.ret with
      | some Sk =>
        addTicksF (eα.time + 1 + loop.time) (dispersionOuterLoopM P k γ lam rest Sk ρ)
      | none =>
        addTicksF (eα.time + 1 + loop.time) (dispersionOuterLoopM P k γ lam rest bestS bestBeta)
    else
      addTicksF (eα.time + 1) (dispersionOuterLoopM P k γ lam rest bestS bestBeta)

/-- Algorithm 2 (`DispersionAlgorithm(P, k, γ)` with factor `lam`): iterate over
all `(γ + 1)`-element subsets `S_{γ+1} ⊆ P`, run the inner feasible-greedy loop with threshold
`ρ = cost_γ(S_{γ+1}) / lam`, and return `(S_k, β)`. -/
noncomputable def dispersionAlgorithm (P : List X) (k γ : ℕ) (lam : ℝ) :
    TimeM ℕ (Finset X × ℝ) :=
  dispersionOuterLoopM P k γ lam (chooseFinsets (γ + 1) P) ∅ 0

private theorem dispersionInnerScanM_spec [DecidableEq X] (γ : ℕ) (ρ : ℝ) (S : Finset X)
    (qs : List X) (best : Option (X × ℝ))
    (hbest : ∀ p v, best = some (p, v) →
      p ∉ S ∧ ρ ≤ dispersionCost γ (insert p S) ∧ v = pointCost γ p S) :
    let res := (dispersionInnerScanM γ ρ S best qs).ret
    (∀ p v, res = some (p, v) →
      ((best = some (p, v) ∨ p ∈ qs) ∧ p ∉ S ∧ ρ ≤ dispersionCost γ (insert p S) ∧
        v = pointCost γ p S) ∧
      (∀ p₀ v₀, best = some (p₀, v₀) → v ≤ v₀) ∧
      (∀ q ∈ qs, q ∉ S → ρ ≤ dispersionCost γ (insert q S) → v ≤ pointCost γ q S)) ∧
    (res = none → best = none ∧ ∀ q ∈ qs, q ∉ S → dispersionCost γ (insert q S) < ρ) := by
  induction qs generalizing best with
  | nil =>
    refine ⟨fun p v hres ↦ ?_, fun hnone ↦ ?_⟩
    · simp only [dispersionInnerScanM, TimeM.ret_pure] at hres
      have ⟨hpnot, hfeas, hv⟩ := hbest p v hres
      refine ⟨⟨Or.inl hres, hpnot, hfeas, hv⟩, fun p₀ v₀ hb ↦ ?_,
        fun _ hq ↦ absurd hq List.not_mem_nil⟩
      rw [hres] at hb
      cases hb
      exact le_rfl
    · simp only [dispersionInnerScanM, TimeM.ret_pure] at hnone
      exact ⟨hnone, fun _ hq ↦ absurd hq List.not_mem_nil⟩
  | cons q qs ih =>
    classical
    by_cases hqS : q ∈ S
    · have hstep : (dispersionInnerScanM γ ρ S best (q :: qs)).ret =
          (dispersionInnerScanM γ ρ S best qs).ret := by
        simp [dispersionInnerScanM, hqS, addTicksF]
      rw [hstep]
      have ⟨hsome, hnone⟩ := ih best hbest
      refine ⟨fun p v hres ↦ ?_, fun hn ↦ ?_⟩
      · have ⟨⟨hor, hpnot, hfeas, hv⟩, hb, hqs⟩ := hsome p v hres
        refine ⟨⟨hor.imp id (List.mem_cons_of_mem q), hpnot, hfeas, hv⟩, hb,
          fun x hx hxnot hxf ↦ ?_⟩
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd hqS hxnot
        · exact hqs x hx hxnot hxf
      · have ⟨hb, hqs⟩ := hnone hn
        refine ⟨hb, fun x hx hxnot ↦ ?_⟩
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact absurd hqS hxnot
        · exact hqs x hx hxnot
    · have hcost_eq :
          dispersionCost γ (@insert X (Finset X) (@Finset.instInsert X (Classical.decEq X)) q S) =
          dispersionCost γ (insert q S) := by
        congr 1; ext x; simp
      by_cases hqfeas : ρ ≤ dispersionCost γ (insert q S)
      · cases best with
        | none =>
          have hstep : (dispersionInnerScanM γ ρ S none (q :: qs)).ret =
              (dispersionInnerScanM γ ρ S (some (q, pointCost γ q S)) qs).ret := by
            simp [dispersionInnerScanM, hqS, evalDispersionCostM, evalPointCostM, addTicksF,
              hcost_eq, hqfeas]
          rw [hstep]
          have ⟨hsome, hnone⟩ := ih (some (q, pointCost γ q S)) (by
            intro p₀ v₀ heq; cases heq; exact ⟨hqS, hqfeas, rfl⟩)
          refine ⟨fun p v hres ↦ ?_, fun hn ↦ ?_⟩
          · have ⟨⟨hor, hpnot, hfeas, hv⟩, hb, hqs⟩ := hsome p v hres
            refine ⟨⟨?_, hpnot, hfeas, hv⟩, (fun _ _ hc ↦ by cases hc), fun x hx hxnot hxf ↦ ?_⟩
            · rcases hor with heq | hmem
              · cases heq; exact Or.inr (List.mem_cons_self ..)
              · exact Or.inr (List.mem_cons_of_mem q hmem)
            · rw [List.mem_cons] at hx
              rcases hx with hxq | hx
              · subst hxq
                exact hb x (pointCost γ x S) rfl
              · exact hqs x hx hxnot hxf
          · exfalso; cases (hnone hn).1
        | some pv =>
          rcases pv with ⟨p₀, v₀⟩
          by_cases hlt : pointCost γ q S < v₀
          · have hstep : (dispersionInnerScanM γ ρ S (some (p₀, v₀)) (q :: qs)).ret =
                (dispersionInnerScanM γ ρ S (some (q, pointCost γ q S)) qs).ret := by
              simp [dispersionInnerScanM, hqS, evalDispersionCostM, evalPointCostM, addTicksF,
                hcost_eq, hqfeas, hlt]
            rw [hstep]
            have ⟨hsome, hnone⟩ := ih (some (q, pointCost γ q S)) (by
              intro p' v' heq; cases heq; exact ⟨hqS, hqfeas, rfl⟩)
            refine ⟨fun p v hres ↦ ?_, fun hn ↦ ?_⟩
            · have ⟨⟨hor, hpnot, hfeas, hv⟩, hb, hqs⟩ := hsome p v hres
              refine ⟨⟨?_, hpnot, hfeas, hv⟩, fun p₁ v₁ h1 ↦ ?_, fun x hx hxnot hxf ↦ ?_⟩
              · rcases hor with heq | hmem
                · cases heq; exact Or.inr (List.mem_cons_self ..)
                · exact Or.inr (List.mem_cons_of_mem q hmem)
              · cases h1
                exact (hb q (pointCost γ q S) rfl).trans hlt.le
              · rw [List.mem_cons] at hx
                rcases hx with hxq | hx
                · subst hxq
                  exact hb x (pointCost γ x S) rfl
                · exact hqs x hx hxnot hxf
            · exfalso; cases (hnone hn).1
          · have hstep : (dispersionInnerScanM γ ρ S (some (p₀, v₀)) (q :: qs)).ret =
                (dispersionInnerScanM γ ρ S (some (p₀, v₀)) qs).ret := by
              simp [dispersionInnerScanM, hqS, evalDispersionCostM, evalPointCostM, addTicksF,
                hcost_eq, hqfeas, hlt]
            rw [hstep]
            have ⟨hsome, hnone⟩ := ih (some (p₀, v₀)) hbest
            refine ⟨fun p v hres ↦ ?_, fun hn ↦ ?_⟩
            · have ⟨⟨hor, hpnot, hfeas, hv⟩, hb, hqs⟩ := hsome p v hres
              refine ⟨⟨hor.imp id (List.mem_cons_of_mem q), hpnot, hfeas, hv⟩, hb,
                fun x hx hxnot hxf ↦ ?_⟩
              rw [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact (hb p₀ v₀ rfl).trans (not_lt.mp hlt)
              · exact hqs x hx hxnot hxf
            · exfalso; cases (hnone hn).1
      · have hstep : (dispersionInnerScanM γ ρ S best (q :: qs)).ret =
            (dispersionInnerScanM γ ρ S best qs).ret := by
          simp [dispersionInnerScanM, hqS, evalDispersionCostM, addTicksF, hcost_eq, hqfeas]
        rw [hstep]
        have ⟨hsome, hnone⟩ := ih best hbest
        refine ⟨fun p v hres ↦ ?_, fun hn ↦ ?_⟩
        · have ⟨⟨hor, hpnot, hfeas, hv⟩, hb, hqs⟩ := hsome p v hres
          refine ⟨⟨hor.imp id (List.mem_cons_of_mem q), hpnot, hfeas, hv⟩, hb,
            fun x hx hxnot hxf ↦ ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact absurd hxf hqfeas
          · exact hqs x hx hxnot hxf
        · have ⟨hb, hqs⟩ := hnone hn
          refine ⟨hb, fun x hx hxnot ↦ ?_⟩
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact not_le.mp hqfeas
          · exact hqs x hx hxnot

private theorem dispersionInnerScanM_time (γ : ℕ) (ρ : ℝ) (S : Finset X)
    (best : Option (X × ℝ)) (qs : List X) :
    (dispersionInnerScanM γ ρ S best qs).time ≤
      qs.length * ((S.card + 1) ^ 2 + S.card + 4) := by
  induction qs generalizing best with
  | nil =>
    simp [dispersionInnerScanM]
  | cons q qs ih =>
    classical
    by_cases hqS : q ∈ S
    · have htime : (dispersionInnerScanM γ ρ S best (q :: qs)).time =
          1 + (dispersionInnerScanM γ ρ S best qs).time := by
        simp [dispersionInnerScanM, hqS, addTicksF]
      rw [htime, List.length_cons]
      have hih := ih best
      nlinarith
    · have hcard : (insert q S).card = S.card + 1 := Finset.card_insert_of_notMem hqS
      by_cases hqfeas : ρ ≤ dispersionCost γ (insert q S)
      · cases best with
        | none =>
          have htime : (dispersionInnerScanM γ ρ S none (q :: qs)).time =
              ((insert q S).card * (insert q S).card + 1) + 1 + (S.card + 1) + 1 +
                (dispersionInnerScanM γ ρ S (some (q, pointCost γ q S)) qs).time := by
            simp [dispersionInnerScanM, hqS, evalDispersionCostM, evalPointCostM, addTicksF, hqfeas]
          rw [htime, hcard, List.length_cons]
          have hih := ih (some (q, pointCost γ q S))
          nlinarith
        | some pv =>
          rcases pv with ⟨p₀, v₀⟩
          by_cases hlt : pointCost γ q S < v₀
          · have htime : (dispersionInnerScanM γ ρ S (some (p₀, v₀)) (q :: qs)).time =
                ((insert q S).card * (insert q S).card + 1) + 1 + (S.card + 1) + 1 +
                  (dispersionInnerScanM γ ρ S (some (q, pointCost γ q S)) qs).time := by
              simp [dispersionInnerScanM, hqS, evalDispersionCostM, evalPointCostM, addTicksF,
                hqfeas, hlt]
            rw [htime, hcard, List.length_cons]
            have hih := ih (some (q, pointCost γ q S))
            nlinarith
          · have htime : (dispersionInnerScanM γ ρ S (some (p₀, v₀)) (q :: qs)).time =
                ((insert q S).card * (insert q S).card + 1) + 1 + (S.card + 1) + 1 +
                  (dispersionInnerScanM γ ρ S (some (p₀, v₀)) qs).time := by
              simp [dispersionInnerScanM, hqS, evalDispersionCostM, evalPointCostM, addTicksF,
                hqfeas, hlt]
            rw [htime, hcard, List.length_cons]
            have hih := ih (some (p₀, v₀))
            nlinarith
      · have htime : (dispersionInnerScanM γ ρ S best (q :: qs)).time =
            ((insert q S).card * (insert q S).card + 1) + 1 +
              (dispersionInnerScanM γ ρ S best qs).time := by
          simp [dispersionInnerScanM, hqS, evalDispersionCostM, addTicksF, hqfeas]
        rw [htime, hcard, List.length_cons]
        have hih := ih best
        nlinarith

/-- Exact specification of line 10 (`dispersionInnerStepM`): returns `some p` iff a feasible
candidate exists in `P \ S`, with `p` minimizing `pointCost γ p S` over all feasible candidates,
in at most `P.length * ((S.card + 1)² + S.card + 4)` ticks. -/
theorem dispersionInnerStepM_spec [DecidableEq X] (P : List X) (γ : ℕ) (ρ : ℝ) (S : Finset X) :
    (∀ p, (dispersionInnerStepM P γ ρ S).ret = some p →
      p ∈ P ∧ p ∉ S ∧ ρ ≤ dispersionCost γ (insert p S) ∧
        ∀ q ∈ P, q ∉ S → ρ ≤ dispersionCost γ (insert q S) →
          pointCost γ p S ≤ pointCost γ q S) ∧
    ((dispersionInnerStepM P γ ρ S).ret = none →
      ∀ q ∈ P, q ∉ S → dispersionCost γ (insert q S) < ρ) ∧
    (dispersionInnerStepM P γ ρ S).time ≤ P.length * ((S.card + 1) ^ 2 + S.card + 4) := by
  have hscan := dispersionInnerScanM_spec γ ρ S P none (fun _ _ h ↦ by cases h)
  have htime := dispersionInnerScanM_time γ ρ S none P
  refine ⟨fun p hp ↦ ?_, fun hnone ↦ ?_, ?_⟩
  · simp only [dispersionInnerStepM, Option.map_eq_some_iff] at hp
    rcases hp with ⟨⟨p', v⟩, hres, rfl⟩
    have ⟨⟨hor, hpnot, hfeas, hv⟩, _, hmin⟩ := hscan.1 p' v hres
    refine ⟨hor.resolve_left (fun h ↦ by cases h), hpnot, hfeas, fun q hq hqnot hqf ↦ ?_⟩
    rw [← hv]
    exact hmin q hq hqnot hqf
  · simp only [dispersionInnerStepM, Option.map_eq_none_iff] at hnone
    exact (hscan.2 hnone).2
  · exact htime

/-- Whenever `dispersionInnerLoopM` returns `some Sk`, `Sk` extends `S` by `m` elements of `P`,
preserves `dispersionCost γ Sk ≥ ρ` (when `dispersionCost γ S ≥ ρ`), and runs in polynomial time. -/
theorem dispersionInnerLoopM_spec (P : List X) (γ : ℕ) (ρ : ℝ) (m : ℕ) (S : Finset X) :
    (∀ Sk, (dispersionInnerLoopM P γ ρ m S).ret = some Sk →
      S ⊆ Sk ∧ (S ⊆ listToFinset P → Sk ⊆ listToFinset P) ∧
        Sk.card = S.card + m ∧ (ρ ≤ dispersionCost γ S → ρ ≤ dispersionCost γ Sk)) ∧
    (dispersionInnerLoopM P γ ρ m S).time ≤
      m * (P.length * ((S.card + m) ^ 2 + (S.card + m) + 4)) := by
  classical
  induction m generalizing S with
  | zero =>
    refine ⟨fun Sk hSk ↦ ?_, ?_⟩
    · simp only [dispersionInnerLoopM, TimeM.ret_pure, Option.some.injEq] at hSk
      subst hSk
      exact ⟨Finset.Subset.rfl, id, by simp, id⟩
    · simp [dispersionInnerLoopM]
  | succ m ih =>
    have hstep := dispersionInnerStepM_spec P γ ρ S
    cases hnext : (dispersionInnerStepM P γ ρ S).ret with
    | none =>
      refine ⟨fun Sk hSk ↦ ?_, ?_⟩
      · simp [dispersionInnerLoopM, hnext] at hSk
      · have htime : (dispersionInnerLoopM P γ ρ (m + 1) S).time =
            (dispersionInnerStepM P γ ρ S).time := by
          simp [dispersionInnerLoopM, hnext]
        rw [htime]
        have h1 : (S.card + 1) ^ 2 + S.card + 4 ≤
            (S.card + (m + 1)) ^ 2 + (S.card + (m + 1)) + 4 := by
          have hle : S.card + 1 ≤ S.card + (m + 1) := by omega
          nlinarith
        have h2 : P.length * ((S.card + 1) ^ 2 + S.card + 4) ≤
            P.length * ((S.card + (m + 1)) ^ 2 + (S.card + (m + 1)) + 4) :=
          Nat.mul_le_mul_left P.length h1
        have h3 : P.length * ((S.card + (m + 1)) ^ 2 + (S.card + (m + 1)) + 4) ≤
            (m + 1) * (P.length * ((S.card + (m + 1)) ^ 2 + (S.card + (m + 1)) + 4)) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
        exact (hstep.2.2.trans h2).trans h3
    | some p =>
      have ⟨hpP, hpnotS, hpfeas, _⟩ := hstep.1 p hnext
      have hcard_ins : (insert p S).card = S.card + 1 := Finset.card_insert_of_notMem hpnotS
      have hih := ih (insert p S)
      refine ⟨fun Sk hSk ↦ ?_, ?_⟩
      · have hret : (dispersionInnerLoopM P γ ρ (m + 1) S).ret =
            (dispersionInnerLoopM P γ ρ m (insert p S)).ret := by
          simp [dispersionInnerLoopM, hnext, addTicksF]
        rw [hret] at hSk
        have ⟨hsub1, hsubP, hcardSk, hcostSk⟩ := hih.1 Sk hSk
        refine ⟨(Finset.subset_insert p S).trans hsub1, fun hSP ↦ ?_, ?_, fun _ ↦ hcostSk hpfeas⟩
        · exact hsubP (Finset.insert_subset (mem_listToFinset.mpr hpP) hSP)
        · rw [hcardSk, hcard_ins]; omega
      · have htime : (dispersionInnerLoopM P γ ρ (m + 1) S).time =
            (dispersionInnerStepM P γ ρ S).time +
              (dispersionInnerLoopM P γ ρ m (insert p S)).time := by
          simp [dispersionInnerLoopM, hnext, addTicksF]
        rw [htime]
        have h1 : (S.card + 1) ^ 2 + S.card + 4 ≤
            (S.card + (m + 1)) ^ 2 + (S.card + (m + 1)) + 4 := by
          have hle : S.card + 1 ≤ S.card + (m + 1) := by omega
          nlinarith
        have hstep_le : (dispersionInnerStepM P γ ρ S).time ≤
            P.length * ((S.card + (m + 1)) ^ 2 + (S.card + (m + 1)) + 4) :=
          hstep.2.2.trans (Nat.mul_le_mul_left P.length h1)
        have hih_le : (dispersionInnerLoopM P γ ρ m (insert p S)).time ≤
            m * (P.length * ((S.card + (m + 1)) ^ 2 + (S.card + (m + 1)) + 4)) := by
          have := hih.2
          rw [hcard_ins] at this
          simpa [Nat.add_assoc, Nat.add_comm 1 m] using this
        rw [Nat.succ_mul]
        omega

/-- General inductive criterion guaranteeing that `dispersionInnerLoopM` completes all `m`
iterations: if an invariant `Inv` holds initially and guarantees both existence of a feasible
candidate and preservation under every minimum-`pointCost` feasible insertion, then the loop
returns `some Sk` satisfying `Inv Sk`. -/
theorem dispersionInnerLoopM_isSome_of_invariant [DecidableEq X]
    {P : List X} {γ : ℕ} {ρ : ℝ} {Inv : Finset X → Prop}
    (m : ℕ) {S₀ : Finset X} (hS₀P : S₀ ⊆ listToFinset P) (hInv₀ : Inv S₀)
    (hstep : ∀ S, Inv S → S ⊆ listToFinset P → S₀.card ≤ S.card → S.card < S₀.card + m →
      (∃ q ∈ P, q ∉ S ∧ ρ ≤ dispersionCost γ (insert q S)) ∧
      (∀ p ∈ P, p ∉ S → ρ ≤ dispersionCost γ (insert p S) →
        (∀ q ∈ P, q ∉ S → ρ ≤ dispersionCost γ (insert q S) →
          pointCost γ p S ≤ pointCost γ q S) →
        Inv (insert p S))) :
    ∃ Sk, (dispersionInnerLoopM P γ ρ m S₀).ret = some Sk ∧ Inv Sk := by
  induction m generalizing S₀ with
  | zero =>
    exact ⟨S₀, by simp [dispersionInnerLoopM], hInv₀⟩
  | succ m ih =>
    have ⟨⟨q, hqP, hqnot, hqfeas⟩, hpres⟩ :=
      hstep S₀ hInv₀ hS₀P le_rfl (by omega)
    have hsp := dispersionInnerStepM_spec P γ ρ S₀
    cases hnext : (dispersionInnerStepM P γ ρ S₀).ret with
    | none =>
      exfalso
      have hlt := hsp.2.1 hnext q hqP hqnot
      linarith
    | some p =>
      have ⟨hpP, hpnot, hpfeas, hpmin⟩ := hsp.1 p hnext
      have hInv1 : Inv (insert p S₀) := hpres p hpP hpnot hpfeas hpmin
      have hcard1 : (insert p S₀).card = S₀.card + 1 := Finset.card_insert_of_notMem hpnot
      have hsub1 : insert p S₀ ⊆ listToFinset P :=
        Finset.insert_subset (mem_listToFinset.mpr hpP) hS₀P
      obtain ⟨Sk, hSk, hInvSk⟩ := ih hsub1 hInv1 (fun S hIS hSP hlo hhi ↦
        hstep S hIS hSP (by omega) (by omega))
      refine ⟨Sk, ?_, hInvSk⟩
      have hins_eq :
          @insert X (Finset X) (@Finset.instInsert X (Classical.decEq X)) p S₀ = insert p S₀ := by
        ext x; simp
      simpa [dispersionInnerLoopM, hnext, addTicksF, hins_eq] using hSk

private theorem dispersionOuterLoopM_spec (P : List X) (k γ : ℕ) (lam : ℝ)
    (cands : List (Finset X)) (bestS : Finset X) (bestBeta : ℝ)
    (hcands : ∀ S₀ ∈ cands, S₀ ⊆ listToFinset P ∧ S₀.card = γ + 1)
    (hγk : γ + 1 ≤ k) (hlam : 1 ≤ lam)
    (hinv : 0 < bestBeta → bestS ⊆ listToFinset P ∧ bestS.card = k ∧
      bestBeta ≤ dispersionCost γ bestS) :
    let res := (dispersionOuterLoopM P k γ lam cands bestS bestBeta).ret
    bestBeta ≤ res.2 ∧
      (0 < res.2 → res.1 ⊆ listToFinset P ∧ res.1.card = k ∧ res.2 ≤ dispersionCost γ res.1) ∧
      (∀ S₀ ∈ cands,
        (dispersionInnerLoopM P γ (dispersionCost γ S₀ / lam) (k - (γ + 1)) S₀).ret.isSome →
        dispersionCost γ S₀ / lam ≤ res.2) := by
  induction cands generalizing bestS bestBeta with
  | nil =>
    exact ⟨le_rfl, hinv, fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons S₀ rest ih =>
    have hS₀ := hcands S₀ (List.mem_cons_self ..)
    have hrest : ∀ T ∈ rest, T ⊆ listToFinset P ∧ T.card = γ + 1 := fun T hT ↦
      hcands T (List.mem_cons_of_mem S₀ hT)
    set ρ := dispersionCost γ S₀ / lam
    have hρ_le : ρ ≤ dispersionCost γ S₀ := div_le_self (dispersionCost_nonneg γ S₀) hlam
    by_cases hgt : bestBeta < ρ
    · cases hloop : (dispersionInnerLoopM P γ ρ (k - (γ + 1)) S₀).ret with
      | none =>
        have hret : (dispersionOuterLoopM P k γ lam (S₀ :: rest) bestS bestBeta).ret =
            (dispersionOuterLoopM P k γ lam rest bestS bestBeta).ret := by
          simp [dispersionOuterLoopM, evalDispersionCostM, addTicksF, hgt, hloop, ρ]
        rw [hret]
        have ⟨hmono, hresInv, hresCands⟩ := ih bestS bestBeta hrest hinv
        refine ⟨hmono, hresInv, fun T hT hisSome ↦ ?_⟩
        rw [List.mem_cons] at hT
        rcases hT with rfl | hT
        · rw [hloop] at hisSome
          simp at hisSome
        · exact hresCands T hT hisSome
      | some Sk =>
        have hret : (dispersionOuterLoopM P k γ lam (S₀ :: rest) bestS bestBeta).ret =
            (dispersionOuterLoopM P k γ lam rest Sk ρ).ret := by
          simp [dispersionOuterLoopM, evalDispersionCostM, addTicksF, hgt, hloop, ρ]
        rw [hret]
        have hlspec := (dispersionInnerLoopM_spec P γ ρ (k - (γ + 1)) S₀).1 Sk hloop
        have hSkP : Sk ⊆ listToFinset P := hlspec.2.1 hS₀.1
        have hSkCard : Sk.card = k := by rw [hlspec.2.2.1, hS₀.2]; omega
        have hSkCost : ρ ≤ dispersionCost γ Sk := hlspec.2.2.2 hρ_le
        have hih := ih Sk ρ hrest (fun _ ↦ ⟨hSkP, hSkCard, hSkCost⟩)
        refine ⟨hgt.le.trans hih.1, hih.2.1, fun T hT hisSome ↦ ?_⟩
        rw [List.mem_cons] at hT
        rcases hT with rfl | hT
        · exact hih.1
        · exact hih.2.2 T hT hisSome
    · have hret : (dispersionOuterLoopM P k γ lam (S₀ :: rest) bestS bestBeta).ret =
          (dispersionOuterLoopM P k γ lam rest bestS bestBeta).ret := by
        simp [dispersionOuterLoopM, evalDispersionCostM, addTicksF, hgt, ρ]
      rw [hret]
      have ⟨hmono, hresInv, hresCands⟩ := ih bestS bestBeta hrest hinv
      refine ⟨hmono, hresInv, fun T hT hisSome ↦ ?_⟩
      rw [List.mem_cons] at hT
      rcases hT with rfl | hT
      · exact (not_lt.mp hgt).trans hmono
      · exact hresCands T hT hisSome

private theorem dispersionOuterLoopM_time (P : List X) (k γ : ℕ) (lam : ℝ)
    (cands : List (Finset X)) (bestS : Finset X) (bestBeta : ℝ)
    (hcands : ∀ S₀ ∈ cands, S₀.card = γ + 1) (hγk : γ + 1 ≤ k) :
    (dispersionOuterLoopM P k γ lam cands bestS bestBeta).time ≤
      cands.length * ((γ + 1) ^ 2 + 2 + k * (P.length * (k ^ 2 + k + 4))) := by
  induction cands generalizing bestS bestBeta with
  | nil =>
    simp [dispersionOuterLoopM]
  | cons S₀ rest ih =>
    have hS₀ : S₀.card = γ + 1 := hcands S₀ (List.mem_cons_self ..)
    have hrest : ∀ T ∈ rest, T.card = γ + 1 := fun T hT ↦
      hcands T (List.mem_cons_of_mem S₀ hT)
    set ρ := dispersionCost γ S₀ / lam
    have hloop_time :
        (dispersionInnerLoopM P γ ρ (k - (γ + 1)) S₀).time ≤
          k * (P.length * (k ^ 2 + k + 4)) := by
      have h1 := (dispersionInnerLoopM_spec P γ ρ (k - (γ + 1)) S₀).2
      rw [hS₀, Nat.add_sub_of_le hγk] at h1
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.sub_le k (γ + 1)))
    have hS₀sq : S₀.card * S₀.card + 1 + 1 = (γ + 1) ^ 2 + 2 := by rw [hS₀]; ring
    by_cases hgt : bestBeta < ρ
    · cases hloop : (dispersionInnerLoopM P γ ρ (k - (γ + 1)) S₀).ret with
      | none =>
        have ht : (dispersionOuterLoopM P k γ lam (S₀ :: rest) bestS bestBeta).time =
            (S₀.card * S₀.card + 1) + 1 + (dispersionInnerLoopM P γ ρ (k - (γ + 1)) S₀).time +
              (dispersionOuterLoopM P k γ lam rest bestS bestBeta).time := by
          simp [dispersionOuterLoopM, evalDispersionCostM, addTicksF, hgt, hloop, ρ]
        have hih := ih bestS bestBeta hrest
        rw [ht, List.length_cons, Nat.succ_mul]
        omega
      | some Sk =>
        have ht : (dispersionOuterLoopM P k γ lam (S₀ :: rest) bestS bestBeta).time =
            (S₀.card * S₀.card + 1) + 1 + (dispersionInnerLoopM P γ ρ (k - (γ + 1)) S₀).time +
              (dispersionOuterLoopM P k γ lam rest Sk ρ).time := by
          simp [dispersionOuterLoopM, evalDispersionCostM, addTicksF, hgt, hloop, ρ]
        have hih := ih Sk ρ hrest
        rw [ht, List.length_cons, Nat.succ_mul]
        omega
    · have ht : (dispersionOuterLoopM P k γ lam (S₀ :: rest) bestS bestBeta).time =
          (S₀.card * S₀.card + 1) + 1 +
            (dispersionOuterLoopM P k γ lam rest bestS bestBeta).time := by
        simp [dispersionOuterLoopM, evalDispersionCostM, addTicksF, hgt, ρ]
      have hih := ih bestS bestBeta hrest
      rw [ht, List.length_cons, Nat.succ_mul]
      omega

/-- General soundness theorem for Algorithm 2 (`dispersionAlgorithm`): if `S₀ ⊆ P` has size
`γ + 1` with `0 < dispersionCost γ S₀` and the inner loop succeeds starting from `S₀`, then
Algorithm 2 returns `(S_k, β)` with `S_k ⊆ P`, `|S_k| = k`, and
`dispersionCost γ S₀ / lam ≤ β ≤ dispersionCost γ S_k`. -/
theorem dispersionAlgorithm_spec {P : List X} (hnd : P.Nodup) {k γ : ℕ} {lam : ℝ}
    (hγk : γ + 1 ≤ k) (hlam : 1 ≤ lam)
    {S₀ : Finset X} (hS₀P : S₀ ⊆ listToFinset P) (hS₀card : S₀.card = γ + 1)
    (hS₀pos : 0 < dispersionCost γ S₀)
    (hsucc :
      (dispersionInnerLoopM P γ (dispersionCost γ S₀ / lam) (k - (γ + 1)) S₀).ret.isSome) :
    let res := (dispersionAlgorithm P k γ lam).ret
    res.1 ⊆ listToFinset P ∧ res.1.card = k ∧
      dispersionCost γ S₀ / lam ≤ res.2 ∧ res.2 ≤ dispersionCost γ res.1 := by
  have hcands : ∀ T ∈ chooseFinsets (γ + 1) P, T ⊆ listToFinset P ∧ T.card = γ + 1 := fun T hT ↦
    let ⟨hsub, hcard⟩ := mem_chooseFinsets_subset_card hnd hT
    ⟨fun y hy ↦ mem_listToFinset.mpr (hsub y hy), hcard⟩
  have houter := dispersionOuterLoopM_spec P k γ lam (chooseFinsets (γ + 1) P) ∅ 0
    hcands hγk hlam (fun h ↦ absurd h (lt_irrefl 0))
  have hS₀mem : S₀ ∈ chooseFinsets (γ + 1) P :=
    mem_chooseFinsets_of_subset_card hnd (fun y hy ↦ mem_listToFinset.mp (hS₀P hy)) hS₀card
  have hbeta_ge : dispersionCost γ S₀ / lam ≤ (dispersionAlgorithm P k γ lam).ret.2 :=
    houter.2.2 S₀ hS₀mem hsucc
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hbeta_pos : 0 < (dispersionAlgorithm P k γ lam).ret.2 :=
    lt_of_lt_of_le (div_pos hS₀pos hlam_pos) hbeta_ge
  have ⟨hsub, hcard, hcost⟩ := houter.2.1 hbeta_pos
  exact ⟨hsub, hcard, hbeta_ge, hcost⟩

/-- General polynomial running-time bound for Algorithm 2 (`dispersionAlgorithm`). -/
theorem dispersionAlgorithm_time_le {P : List X} (hnd : P.Nodup) {k γ : ℕ} {lam : ℝ}
    (hγk : γ + 1 ≤ k) :
    (dispersionAlgorithm P k γ lam).time ≤
      P.length.choose (γ + 1) * ((γ + 1) ^ 2 + 2 + k * (P.length * (k ^ 2 + k + 4))) := by
  have hcands : ∀ T ∈ chooseFinsets (γ + 1) P, T.card = γ + 1 := fun T hT ↦
    (mem_chooseFinsets_subset_card hnd hT).2
  have h := dispersionOuterLoopM_time P k γ lam (chooseFinsets (γ + 1) P) ∅ 0 hcands hγk
  rwa [length_chooseFinsets] at h

end CommonFramework

end Papers.arxiv_2105_09217
