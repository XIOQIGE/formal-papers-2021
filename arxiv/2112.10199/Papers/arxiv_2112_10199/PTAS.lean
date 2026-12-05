module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2112_10199.PTASGraph
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: PTAS for Weighted Maximum Nash Welfare with Identical Valuations

Formalizes Algorithm 1 (`alg:ptas`, `main.tex:323`) and Theorem 1 (`thm:ptas`, `main.tex:193,354`)
for `arXiv:2112.10199` via layered DAG dynamic programming over the configuration graph and
Lemma 4 allocation recovery.
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Algorithm 1 (`alg:ptas`, `main.tex:323`): Layered DAG DP + Recovery -/

/-- Decidable check for `ConfigGraphEdge s c₁ c₂` (using classical decidability of real
comparisons in the Real-RAM model). -/
private noncomputable def decideConfigEdge (s : ℕ) (c₁ c₂ : Config (2 ^ s)) : Bool :=
  let _ := Classical.dec (ConfigGraphEdge s c₁ c₂)
  decide (ConfigGraphEdge s c₁ c₂)

private theorem decideConfigEdge_eq_true_iff (s : ℕ) (c₁ c₂ : Config (2 ^ s)) :
    decideConfigEdge s c₁ c₂ = true ↔ ConfigGraphEdge s c₁ c₂ := by
  unfold decideConfigEdge
  simp only [decide_eq_true_eq]

/-- One DP layer update over the configuration graph `G` for agent weight `η_i`:
for each target principal configuration `c' ∈ verts`, selects the predecessor `(c, score, revPath)`
in `prev` maximizing `score * (max (edgeDiffVal s c c') 0) ^ η_i`. -/
private noncomputable def ptasLayerStep (s : ℕ) (ηi : ℝ) (verts : List (Config (2 ^ s)))
    (prev : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s)))) :
    StepM (List (Config (2 ^ s) × ℝ × List (Config (2 ^ s)))) :=
  let stepCost := configDim (2 ^ s) + 2
  StepM.foldlM (fun acc c' =>
    let best := StepM.foldlM (fun (cur : Option (ℝ × List (Config (2 ^ s)))) entry =>
      if decideConfigEdge s entry.1 c' then
        let candScore := entry.2.1 * (max (edgeDiffVal s entry.1 c') 0) ^ ηi
        let candPath := c' :: entry.2.2
        match cur with
        | none => StepM.tick stepCost (some (candScore, candPath))
        | some (curScore, curPath) =>
          if curScore < candScore then
            StepM.tick stepCost (some (candScore, candPath))
          else
            StepM.tick stepCost (some (curScore, curPath))
      else
        StepM.tick stepCost cur
    ) none prev
    match best.val with
    | none => ⟨acc, best.steps + 1⟩
    | some (sc, pth) => ⟨(c', sc, pth) :: acc, best.steps + 1⟩
  ) [] verts

/-- Recursive `k`-layer DP over the configuration graph `G` (`0 ≤ k ≤ n`). -/
private noncomputable def ptasDP {n : ℕ} (s : ℕ) (η : Fin n → ℝ)
    (verts : List (Config (2 ^ s))) (c0 : Config (2 ^ s)) :
    (k : ℕ) → k ≤ n → StepM (List (Config (2 ^ s) × ℝ × List (Config (2 ^ s))))
  | 0, _ => StepM.tick 1 [(c0, 1, [c0])]
  | k + 1, hk =>
    let prev := ptasDP s η verts c0 k (Nat.le_of_succ_le hk)
    let next := ptasLayerStep s (η ⟨k, hk⟩) verts prev.val
    ⟨next.val, prev.steps + next.steps + 1⟩

/-- Select the maximum-score entry matching target configuration `cT` from a DP layer. -/
private noncomputable def pickBestTarget {s : ℕ} (cT : Config (2 ^ s))
    (layer : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s)))) :
    StepM (Option (ℝ × List (Config (2 ^ s)))) :=
  StepM.foldlM (fun cur entry =>
    if entry.1 = cT then
      match cur with
      | none => StepM.tick 1 (some (entry.2.1, entry.2.2))
      | some (sc, pth) =>
        if sc < entry.2.1 then StepM.tick 1 (some (entry.2.1, entry.2.2))
        else StepM.tick 1 (some (sc, pth))
    else StepM.tick 1 cur
  ) none layer

private theorem pickBestTarget_spec {s : ℕ} (cT : Config (2 ^ s))
    (layer : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s)))) :
    let res := pickBestTarget cT layer
    res.steps ≤ 2 * layer.length + 1 ∧
    (∀ sc pth, res.val = some (sc, pth) → (cT, sc, pth) ∈ layer) ∧
    (∀ e ∈ layer, e.1 = cT → ∃ sc pth, res.val = some (sc, pth) ∧ e.2.1 ≤ sc) := by
  let fn : Option (ℝ × List (Config (2 ^ s))) →
      Config (2 ^ s) × ℝ × List (Config (2 ^ s)) →
      StepM (Option (ℝ × List (Config (2 ^ s)))) := fun cur entry =>
    if entry.1 = cT then
      match cur with
      | none => StepM.tick 1 (some (entry.2.1, entry.2.2))
      | some (sc, pth) =>
        if sc < entry.2.1 then StepM.tick 1 (some (entry.2.1, entry.2.2))
        else StepM.tick 1 (some (sc, pth))
    else StepM.tick 1 cur
  have hfn_steps : ∀ cur e, (fn cur e).steps ≤ 1 := by
    intro cur e; dsimp only [fn]
    split_ifs
    · cases cur with
      | none => simp
      | some p => rcases p with ⟨sc, pth⟩; dsimp only; split_ifs <;> simp
    · simp
  have hsteps := StepM.foldlM_steps_le fn 1 hfn_steps none layer
  have hinv : ∀ (ls : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s))))
      (init : Option (ℝ × List (Config (2 ^ s)))),
      (∀ sc pth, init = some (sc, pth) → (cT, sc, pth) ∈ layer) →
      (∀ e ∈ ls, e ∈ layer) →
      let out := (StepM.foldlM fn init ls).val
      (∀ sc pth, out = some (sc, pth) → (cT, sc, pth) ∈ layer) ∧
      (∀ sc₀ pth₀, init = some (sc₀, pth₀) → ∃ sc pth, out = some (sc, pth) ∧ sc₀ ≤ sc) ∧
      (∀ e ∈ ls, e.1 = cT → ∃ sc pth, out = some (sc, pth) ∧ e.2.1 ≤ sc) := by
    intro ls
    induction ls with
    | nil =>
      intro init hinit _
      simp only [StepM.foldlM_nil, StepM.tick_val]
      exact ⟨hinit, fun sc₀ pth₀ h => ⟨sc₀, pth₀, h, le_rfl⟩,
        fun _ h => absurd h List.not_mem_nil⟩
    | cons e rest ih =>
      intro init hinit hsub
      have he_mem : e ∈ layer := hsub e List.mem_cons_self
      have hrest_sub : ∀ x ∈ rest, x ∈ layer := fun x hx => hsub x (List.mem_cons_of_mem e hx)
      have hmid_val : ∀ sc pth, (fn init e).val = some (sc, pth) → (cT, sc, pth) ∈ layer := by
        intro sc pth hv
        dsimp only [fn] at hv
        by_cases heq : e.1 = cT
        · rw [ite_eq_left heq] at hv
          cases hinit_eq : init with
          | none =>
            rw [hinit_eq] at hv; simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hv
            rcases e with ⟨c, sc', pth'⟩; dsimp only at heq hv
            subst heq; rw [← hv.1, ← hv.2]; exact he_mem
          | some p0 =>
            rw [hinit_eq] at hv; rcases p0 with ⟨sc0, pth0⟩; dsimp only at hv
            by_cases hlt : sc0 < e.2.1
            · rw [ite_eq_left hlt] at hv
              simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hv
              rcases e with ⟨c, sc', pth'⟩; dsimp only at heq hv
              subst heq; rw [← hv.1, ← hv.2]; exact he_mem
            · rw [ite_eq_right hlt] at hv
              simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hv
              obtain ⟨rfl, rfl⟩ := hv; exact hinit sc0 pth0 hinit_eq
        · rw [ite_eq_right heq] at hv; exact hinit sc pth hv
      have hmid_init : ∀ sc₀ pth₀, init = some (sc₀, pth₀) →
          ∃ sc pth, (fn init e).val = some (sc, pth) ∧ sc₀ ≤ sc := by
        intro sc₀ pth₀ hinit_eq
        dsimp only [fn]
        by_cases heq : e.1 = cT
        · rw [ite_eq_left heq, hinit_eq]; dsimp only
          by_cases hlt : sc₀ < e.2.1
          · rw [ite_eq_left hlt]; exact ⟨_, _, rfl, hlt.le⟩
          · rw [ite_eq_right hlt]; exact ⟨sc₀, pth₀, rfl, le_rfl⟩
        · rw [ite_eq_right heq, hinit_eq]; exact ⟨sc₀, pth₀, rfl, le_rfl⟩
      have hmid_e : e.1 = cT → ∃ sc pth, (fn init e).val = some (sc, pth) ∧ e.2.1 ≤ sc := by
        intro heq
        dsimp only [fn]; rw [ite_eq_left heq]
        cases init with
        | none => exact ⟨_, _, rfl, le_rfl⟩
        | some p0 =>
          rcases p0 with ⟨sc0, pth0⟩; dsimp only
          by_cases hlt : sc0 < e.2.1
          · rw [ite_eq_left hlt]; exact ⟨_, _, rfl, le_rfl⟩
          · rw [ite_eq_right hlt]; exact ⟨sc0, pth0, rfl, not_lt.mp hlt⟩
      obtain ⟨hv, hi, he_rest⟩ := ih (fn init e).val hmid_val hrest_sub
      simp only [StepM.foldlM_cons]
      refine ⟨hv, fun sc₀ pth₀ h0 => ?_, fun x hx hxc => ?_⟩
      · obtain ⟨sc1, pth1, h1, hle1⟩ := hmid_init sc₀ pth₀ h0
        obtain ⟨sc2, pth2, h2, hle2⟩ := hi sc1 pth1 h1
        exact ⟨sc2, pth2, h2, hle1.trans hle2⟩
      · rcases List.mem_cons.mp hx with rfl | hxrest
        · obtain ⟨sc1, pth1, h1, hle1⟩ := hmid_e hxc
          obtain ⟨sc2, pth2, h2, hle2⟩ := hi sc1 pth1 h1
          exact ⟨sc2, pth2, h2, hle1.trans hle2⟩
        · exact he_rest x hxrest hxc
  obtain ⟨hv, _, hopt⟩ := hinv layer none (fun _ _ h => by cases h) (fun _ h => h)
  exact ⟨by simpa [pickBestTarget, fn, mul_comm] using hsteps, hv, hopt⟩

/-- Run the `n`-layer DP over `G` to find a maximum-product path from `α(∅)` to `α(M)`. -/
noncomputable def ptasFindPath {n m : ℕ} (s : ℕ) (u : Fin m → ℝ) (η : Fin n → ℝ) :
    StepM (Fin (n + 1) → Config (2 ^ s)) :=
  let enumRes := enumPrincipalConfigs s u
  let verts := enumRes.val
  let c0 := principalConfig (2 ^ s) u ∅
  let cT := principalConfig (2 ^ s) u Finset.univ
  let dpRes := ptasDP s η verts c0 n le_rfl
  let picked := pickBestTarget cT dpRes.val
  let pathFn : Fin (n + 1) → Config (2 ^ s) :=
    match picked.val with
    | some (_, revP) =>
      let fwd := revP.reverse
      fun k => fwd.getD k.val c0
    | none => fun _ => c0
  ⟨pathFn, enumRes.steps + dpRes.steps + picked.steps + n + 2⟩

/-! ### Correctness and step complexity of `ptasFindPath` -/

/-- Helper invariant of `ptasLayerStep`: every returned entry corresponds to a valid `k + 1`-step
path in `G`, and every valid path ending at `c'` is dominated in score by an entry for `c'`. -/
private theorem ptasLayerStep_spec {m s : ℕ} (hs : 2 ≤ s) {u : Fin m → ℝ} (hu : ∀ j, 0 < u j)
    (ηi : ℝ) (_hηi : 0 < ηi) (k : ℕ)
    (prev : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s))))
    (hprev_valid : ∀ e ∈ prev,
      IsPrincipalConfig (2 ^ s) u e.1 ∧
      e.2.2.length = k + 1 ∧
      e.2.2.head? = some e.1 ∧
      e.2.2.getLast? = some (principalConfig (2 ^ s) u ∅) ∧
      0 ≤ e.2.1 ∧
      (∀ idx : ℕ, (hidx : idx + 1 < e.2.2.length) →
        ConfigGraphEdge s (e.2.2[idx + 1]'hidx) (e.2.2[idx]'(Nat.lt_of_succ_lt hidx))))
    (_hprev_score : ∀ e ∈ prev, ∀ (f : Fin (k + 1) → Config (2 ^ s)),
      (∀ t : Fin (k + 1), e.2.2.reverse.getD t.val (principalConfig (2 ^ s) u ∅) = f t) →
      ∃ sc : ℝ, sc = e.2.1) :
    let verts := (enumPrincipalConfigs s u).val
    let res := ptasLayerStep s ηi verts prev
    -- Length & steps
    res.val.length ≤ verts.length ∧
    res.steps ≤ verts.length * (prev.length * (configDim (2 ^ s) + 3) + 3) + 1 ∧
    -- Every output entry is a valid `(k + 2)`-vertex reversed path
    (∀ e ∈ res.val,
      IsPrincipalConfig (2 ^ s) u e.1 ∧
      e.2.2.length = k + 2 ∧
      e.2.2.head? = some e.1 ∧
      e.2.2.getLast? = some (principalConfig (2 ^ s) u ∅) ∧
      0 ≤ e.2.1 ∧
      (∃ ep ∈ prev, ConfigGraphEdge s ep.1 e.1 ∧
        e.2.2 = e.1 :: ep.2.2 ∧
        e.2.1 = ep.2.1 * (max (edgeDiffVal s ep.1 e.1) 0) ^ ηi)) ∧
    -- Optimality: for every `c' ∈ verts` and every `ep ∈ prev` with an edge `ep.1 → c'`,
    -- there is an output entry for `c'` with score `≥ ep.2.1 * (max edgeDiffVal 0) ^ ηi`.
    (∀ c' ∈ verts, ∀ ep ∈ prev, ConfigGraphEdge s ep.1 c' →
      ∃ e ∈ res.val, e.1 = c' ∧
        ep.2.1 * (max (edgeDiffVal s ep.1 c') 0) ^ ηi ≤ e.2.1) := by
  let verts := (enumPrincipalConfigs s u).val
  let stepCost := configDim (2 ^ s) + 2
  let innerFn (c' : Config (2 ^ s)) :
      Option (ℝ × List (Config (2 ^ s))) →
      Config (2 ^ s) × ℝ × List (Config (2 ^ s)) →
      StepM (Option (ℝ × List (Config (2 ^ s)))) :=
    fun cur entry =>
      if decideConfigEdge s entry.1 c' then
        let candScore := entry.2.1 * (max (edgeDiffVal s entry.1 c') 0) ^ ηi
        let candPath := c' :: entry.2.2
        match cur with
        | none => StepM.tick stepCost (some (candScore, candPath))
        | some (curScore, curPath) =>
          if curScore < candScore then
            StepM.tick stepCost (some (candScore, candPath))
          else
            StepM.tick stepCost (some (curScore, curPath))
      else
        StepM.tick stepCost cur
  -- Invariant of the inner fold over `prev` for a fixed `c'`.
  have hinner : ∀ (c' : Config (2 ^ s))
      (ls : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s))))
      (init : Option (ℝ × List (Config (2 ^ s)))),
      (∀ sc pth, init = some (sc, pth) →
        ∃ ep ∈ prev, ConfigGraphEdge s ep.1 c' ∧ pth = c' :: ep.2.2 ∧
          sc = ep.2.1 * (max (edgeDiffVal s ep.1 c') 0) ^ ηi) →
      (∀ ep ∈ ls, ep ∈ prev) →
      let r := StepM.foldlM (innerFn c') init ls
      r.steps ≤ ls.length * (stepCost + 1) + 1 ∧
      (∀ sc pth, r.val = some (sc, pth) →
        ∃ ep ∈ prev, ConfigGraphEdge s ep.1 c' ∧ pth = c' :: ep.2.2 ∧
          sc = ep.2.1 * (max (edgeDiffVal s ep.1 c') 0) ^ ηi) ∧
      (∀ sc₀ pth₀, init = some (sc₀, pth₀) →
        ∃ sc pth, r.val = some (sc, pth) ∧ sc₀ ≤ sc) ∧
      (∀ ep ∈ ls, ConfigGraphEdge s ep.1 c' →
        ∃ sc pth, r.val = some (sc, pth) ∧
          ep.2.1 * (max (edgeDiffVal s ep.1 c') 0) ^ ηi ≤ sc) := by
    intro c' ls
    induction ls with
    | nil =>
      intro init hinit _
      simp only [StepM.foldlM_nil, StepM.tick_val, StepM.tick_steps, List.length_nil]
      exact ⟨by omega, hinit, fun sc₀ pth₀ h => ⟨sc₀, pth₀, h, le_rfl⟩,
        fun _ h => absurd h List.not_mem_nil⟩
    | cons ep rest ih =>
      intro init hinit hsub
      have hep_prev : ep ∈ prev := hsub ep List.mem_cons_self
      have hrest_sub : ∀ e ∈ rest, e ∈ prev := fun e he => hsub e (List.mem_cons_of_mem ep he)
      have hstep_cost : ∀ cur e, (innerFn c' cur e).steps ≤ stepCost := by
        intro cur e; dsimp only [innerFn]
        split_ifs
        · cases cur with
          | none => simp
          | some p => rcases p with ⟨sc, pth⟩; dsimp only; split_ifs <;> simp
        · simp
      have hmid_val : ∀ sc pth, (innerFn c' init ep).val = some (sc, pth) →
          ∃ ep' ∈ prev, ConfigGraphEdge s ep'.1 c' ∧ pth = c' :: ep'.2.2 ∧
            sc = ep'.2.1 * (max (edgeDiffVal s ep'.1 c') 0) ^ ηi := by
        intro sc pth hval
        dsimp only [innerFn] at hval
        by_cases hed : decideConfigEdge s ep.1 c' = true
        · rw [ite_eq_left hed] at hval
          have hed' : ConfigGraphEdge s ep.1 c' :=
            (decideConfigEdge_eq_true_iff s ep.1 c').mp hed
          cases hinit_eq : init with
          | none =>
            rw [hinit_eq] at hval
            simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hval
            exact ⟨ep, hep_prev, hed', hval.2.symm, hval.1.symm⟩
          | some p0 =>
            rw [hinit_eq] at hval
            rcases p0 with ⟨sc0, pth0⟩
            dsimp only at hval
            by_cases hlt : sc0 < ep.2.1 * (max (edgeDiffVal s ep.1 c') 0) ^ ηi
            · rw [ite_eq_left hlt] at hval
              simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hval
              exact ⟨ep, hep_prev, hed', hval.2.symm, hval.1.symm⟩
            · rw [ite_eq_right hlt] at hval
              simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hval
              obtain ⟨rfl, rfl⟩ := hval
              exact hinit sc0 pth0 hinit_eq
        · rw [ite_eq_right hed] at hval
          exact hinit sc pth hval
      have hmid_init : ∀ sc₀ pth₀, init = some (sc₀, pth₀) →
          ∃ sc pth, (innerFn c' init ep).val = some (sc, pth) ∧ sc₀ ≤ sc := by
        intro sc₀ pth₀ hinit_eq
        dsimp only [innerFn]
        by_cases hed : decideConfigEdge s ep.1 c' = true
        · rw [ite_eq_left hed, hinit_eq]
          dsimp only
          by_cases hlt : sc₀ < ep.2.1 * (max (edgeDiffVal s ep.1 c') 0) ^ ηi
          · rw [ite_eq_left hlt]; exact ⟨_, _, rfl, hlt.le⟩
          · rw [ite_eq_right hlt]; exact ⟨sc₀, pth₀, rfl, le_rfl⟩
        · rw [ite_eq_right hed, hinit_eq]; exact ⟨sc₀, pth₀, rfl, le_rfl⟩
      have hmid_ep : ConfigGraphEdge s ep.1 c' →
          ∃ sc pth, (innerFn c' init ep).val = some (sc, pth) ∧
            ep.2.1 * (max (edgeDiffVal s ep.1 c') 0) ^ ηi ≤ sc := by
        intro hed'
        have hed : decideConfigEdge s ep.1 c' = true :=
          (decideConfigEdge_eq_true_iff s ep.1 c').mpr hed'
        dsimp only [innerFn]
        rw [ite_eq_left hed]
        cases init with
        | none => exact ⟨_, _, rfl, le_rfl⟩
        | some p0 =>
          rcases p0 with ⟨sc0, pth0⟩
          dsimp only
          by_cases hlt : sc0 < ep.2.1 * (max (edgeDiffVal s ep.1 c') 0) ^ ηi
          · rw [ite_eq_left hlt]; exact ⟨_, _, rfl, le_rfl⟩
          · rw [ite_eq_right hlt]; exact ⟨sc0, pth0, rfl, not_lt.mp hlt⟩
      obtain ⟨hrest_steps, hrest_val, hrest_init, hrest_ep⟩ :=
        ih (innerFn c' init ep).val hmid_val hrest_sub
      simp only [StepM.foldlM_cons, List.length_cons]
      refine ⟨?_, hrest_val, ?_, ?_⟩
      · have := hstep_cost init ep
        have : (rest.length + 1) * (stepCost + 1) =
            rest.length * (stepCost + 1) + (stepCost + 1) := by
          ring
        omega
      · intro sc₀ pth₀ hinit_eq
        obtain ⟨sc1, pth1, h1, hle1⟩ := hmid_init sc₀ pth₀ hinit_eq
        obtain ⟨sc2, pth2, h2, hle2⟩ := hrest_init sc1 pth1 h1
        exact ⟨sc2, pth2, h2, hle1.trans hle2⟩
      · intro e he hed'
        rcases List.mem_cons.mp he with rfl | herest
        · obtain ⟨sc1, pth1, h1, hle1⟩ := hmid_ep hed'
          obtain ⟨sc2, pth2, h2, hle2⟩ := hrest_init sc1 pth1 h1
          exact ⟨sc2, pth2, h2, hle1.trans hle2⟩
        · exact hrest_ep e herest hed'
  -- Now fold over `verts` using `hinner`.
  let outerFn : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s))) → Config (2 ^ s) →
      StepM (List (Config (2 ^ s) × ℝ × List (Config (2 ^ s)))) := fun acc c' =>
    let best := StepM.foldlM (innerFn c') none prev
    match best.val with
    | none => ⟨acc, best.steps + 1⟩
    | some (sc, pth) => ⟨(c', sc, pth) :: acc, best.steps + 1⟩
  have houter_steps : ∀ acc c', (outerFn acc c').steps ≤
      prev.length * (configDim (2 ^ s) + 3) + 2 := by
    intro acc c'
    have h1 : (StepM.foldlM (innerFn c') none prev).steps ≤
        prev.length * (configDim (2 ^ s) + 3) + 1 :=
      (hinner c' prev none (fun _ _ h => by cases h) (fun _ h => h)).1
    dsimp only [outerFn]
    cases (StepM.foldlM (innerFn c') none prev).val <;> dsimp only <;> omega
  have houter_inv : ∀ (vs : List (Config (2 ^ s)))
      (acc : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s)))),
      (∀ c' ∈ vs, IsPrincipalConfig (2 ^ s) u c') →
      (∀ e ∈ acc,
        IsPrincipalConfig (2 ^ s) u e.1 ∧
        e.2.2.length = k + 2 ∧
        e.2.2.head? = some e.1 ∧
        e.2.2.getLast? = some (principalConfig (2 ^ s) u ∅) ∧
        0 ≤ e.2.1 ∧
        (∃ ep ∈ prev, ConfigGraphEdge s ep.1 e.1 ∧
          e.2.2 = e.1 :: ep.2.2 ∧
          e.2.1 = ep.2.1 * (max (edgeDiffVal s ep.1 e.1) 0) ^ ηi)) →
      let out := (StepM.foldlM outerFn acc vs).val
      out.length ≤ acc.length + vs.length ∧
      (∀ e ∈ acc, e ∈ out) ∧
      (∀ e ∈ out,
        IsPrincipalConfig (2 ^ s) u e.1 ∧
        e.2.2.length = k + 2 ∧
        e.2.2.head? = some e.1 ∧
        e.2.2.getLast? = some (principalConfig (2 ^ s) u ∅) ∧
        0 ≤ e.2.1 ∧
        (∃ ep ∈ prev, ConfigGraphEdge s ep.1 e.1 ∧
          e.2.2 = e.1 :: ep.2.2 ∧
          e.2.1 = ep.2.1 * (max (edgeDiffVal s ep.1 e.1) 0) ^ ηi)) ∧
      (∀ c' ∈ vs, ∀ ep ∈ prev, ConfigGraphEdge s ep.1 c' →
        ∃ e ∈ out, e.1 = c' ∧
          ep.2.1 * (max (edgeDiffVal s ep.1 c') 0) ^ ηi ≤ e.2.1) := by
    intro vs
    induction vs with
    | nil =>
      intro acc _ hacc
      simp only [StepM.foldlM_nil, StepM.tick_val, List.length_nil]
      exact ⟨by omega, fun _ h => h, hacc, fun _ h => absurd h List.not_mem_nil⟩
    | cons c' rest ih =>
      intro acc hvs hacc
      have hc'_prin : IsPrincipalConfig (2 ^ s) u c' := hvs c' List.mem_cons_self
      have hrest_prin : ∀ v ∈ rest, IsPrincipalConfig (2 ^ s) u v :=
        fun v hv => hvs v (List.mem_cons_of_mem c' hv)
      have hi := hinner c' prev none (fun _ _ h => by cases h) (fun _ h => h)
      have hacc1_len : (outerFn acc c').val.length ≤ acc.length + 1 := by
        dsimp only [outerFn]
        cases (StepM.foldlM (innerFn c') none prev).val <;> simp
      have hacc1_sub : ∀ e ∈ acc, e ∈ (outerFn acc c').val := by
        intro e he; dsimp only [outerFn]
        cases (StepM.foldlM (innerFn c') none prev).val
        · exact he
        · exact List.mem_cons_of_mem _ he
      have hacc1_ok : ∀ e ∈ (outerFn acc c').val,
          IsPrincipalConfig (2 ^ s) u e.1 ∧
          e.2.2.length = k + 2 ∧
          e.2.2.head? = some e.1 ∧
          e.2.2.getLast? = some (principalConfig (2 ^ s) u ∅) ∧
          0 ≤ e.2.1 ∧
          (∃ ep ∈ prev, ConfigGraphEdge s ep.1 e.1 ∧
            e.2.2 = e.1 :: ep.2.2 ∧
            e.2.1 = ep.2.1 * (max (edgeDiffVal s ep.1 e.1) 0) ^ ηi) := by
        intro e he
        dsimp only [outerFn] at he
        cases hbv : (StepM.foldlM (innerFn c') none prev).val with
        | none => rw [hbv] at he; exact hacc e he
        | some p0 =>
          rw [hbv] at he
          rcases p0 with ⟨sc, pth⟩
          rcases List.mem_cons.mp he with rfl | he_acc
          · obtain ⟨ep, hep_prev, hed, rfl, rfl⟩ := hi.2.1 sc pth hbv
            obtain ⟨_, hep_len, _, hep_last, hep_nn, _⟩ := hprev_valid ep hep_prev
            have hep_ne : ep.2.2 ≠ [] := by intro h; rw [h] at hep_len; simp at hep_len
            refine ⟨hc'_prin, by simp [hep_len], rfl, ?_,
              mul_nonneg hep_nn (Real.rpow_nonneg (le_max_right _ _) _),
              ⟨ep, hep_prev, hed, rfl, rfl⟩⟩
            rw [List.getLast?_cons, hep_last]; rfl
          · exact hacc e he_acc
      obtain ⟨hlen, hsub_out, hok_out, hopt_rest⟩ := ih (outerFn acc c').val hrest_prin hacc1_ok
      simp only [StepM.foldlM_cons, List.length_cons]
      refine ⟨by omega, fun e he => hsub_out e (hacc1_sub e he), hok_out, fun v hv ep hep hed => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv_rest
      · obtain ⟨sc, pth, hbv, hle⟩ := hi.2.2.2 ep hep hed
        have hmem1 : (v, sc, pth) ∈ (outerFn acc v).val := by
          dsimp only [outerFn]; rw [hbv]; exact List.mem_cons_self
        exact ⟨(v, sc, pth), hsub_out _ hmem1, rfl, hle⟩
      · exact hopt_rest v hv_rest ep hep hed
  have hverts_prin : ∀ c' ∈ verts, IsPrincipalConfig (2 ^ s) u c' :=
    fun c' hc' => (mem_enumPrincipalConfigs_iff hs hu c').mp hc'
  obtain ⟨hlen, _, hok, hopt⟩ :=
    houter_inv verts [] hverts_prin (fun _ h => absurd h List.not_mem_nil)
  have hsteps := StepM.foldlM_steps_le outerFn
    (prev.length * (configDim (2 ^ s) + 3) + 2) houter_steps [] verts
  change (StepM.foldlM outerFn [] verts).val.length ≤ verts.length ∧
    (StepM.foldlM outerFn [] verts).steps ≤
      verts.length * (prev.length * (configDim (2 ^ s) + 3) + 3) + 1 ∧ _ ∧ _
  exact ⟨by simpa using hlen, hsteps, hok, hopt⟩

/-- Correctness and step complexity of `ptasFindPath`: whenever a valid path `p*` in `G` exists
(in particular, whenever `0 < n`), `ptasFindPath` returns a valid path `p` in `G` with
`pathNashWelfare s η p* ≤ pathNashWelfare s η p` in `O(n * λ^2 * (m + 1)^(2 * λ^2))` steps. -/
theorem ptasFindPath_spec {n m s : ℕ} (hs : 2 ≤ s) (hn : 0 < n) {u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) (η : Fin n → ℝ) (hη : ∀ i, 0 < η i)
    (pStar : Fin (n + 1) → Config (2 ^ s)) (hpStar : IsConfigPath s u pStar) :
    let res := ptasFindPath s u η
    IsConfigPath s u res.val ∧
    pathNashWelfare s η pStar ≤ pathNashWelfare s η res.val ∧
    res.steps ≤
      (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m + 1) ^ (2 ^ s * 2 ^ s + 2) +
      (n + 1) * ((2 ^ s * 2 ^ s + 7) * (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) + 8) := by
  let verts := (enumPrincipalConfigs s u).val
  let c0 := principalConfig (2 ^ s) u ∅
  let cT := principalConfig (2 ^ s) u Finset.univ
  set P := (m + 1) ^ (2 ^ s * 2 ^ s)
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hP2 : P ≤ P * P := Nat.le_mul_of_pos_right P hP1
  have hPsq : P * P = (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) := by
    simp only [P, two_mul, pow_add]
  have hverts_len : verts.length ≤ P := length_enumPrincipalConfigs_le hs hu
  have hdim_le : configDim (2 ^ s) ≤ 2 ^ s * 2 ^ s :=
    configDim_le_sq (Nat.one_le_pow _ _ (by omega))
  -- Product of edge weights along a reversed vertex list of length `k + 1`.
  let revProd : (k : ℕ) → k ≤ n → List (Config (2 ^ s)) → ℝ := fun k _ revP =>
    let fwd := revP.reverse
    ∏ i : Fin k, (max (edgeDiffVal s (fwd.getD i.val c0) (fwd.getD (i.val + 1) c0)) 0) ^
      (η ⟨i.val, by omega⟩)
  -- Layer invariant by induction on `k ≤ n`.
  have hlayer : ∀ (k : ℕ) (hk : k ≤ n),
      let res := ptasDP s η verts c0 k hk
      res.val.length ≤ P ∧
      res.steps ≤ k * ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) + 1 ∧
      (∀ e ∈ res.val,
        IsPrincipalConfig (2 ^ s) u e.1 ∧
        e.2.2.length = k + 1 ∧
        e.2.2.head? = some e.1 ∧
        e.2.2.getLast? = some c0 ∧
        0 ≤ e.2.1 ∧
        e.2.1 = revProd k hk e.2.2 ∧
        (∀ c ∈ e.2.2, IsPrincipalConfig (2 ^ s) u c) ∧
        (∀ idx : ℕ, (hidx : idx + 1 < e.2.2.length) →
          ConfigGraphEdge s (e.2.2[idx + 1]'hidx) (e.2.2[idx]'(Nat.lt_of_succ_lt hidx)))) ∧
      (∃ e ∈ res.val, e.1 = pStar ⟨k, by omega⟩ ∧
        (∏ i : Fin k, (max (edgeDiffVal s (pStar ⟨i.val, by omega⟩)
          (pStar ⟨i.val + 1, by omega⟩)) 0) ^ (η ⟨i.val, by omega⟩)) ≤ e.2.1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [ptasDP, StepM.tick_val, StepM.tick_steps, List.length_singleton,
        List.mem_singleton]
      refine ⟨hP1, by omega, ?_, ⟨(c0, 1, [c0]), rfl, hpStar.1.symm, by simp⟩⟩
      rintro e rfl
      refine ⟨⟨∅, rfl⟩, rfl, rfl, rfl, zero_le_one, by simp [revProd],
        fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact ⟨∅, rfl⟩,
        fun idx hidx => by simp at hidx⟩
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      obtain ⟨hlen_k, hsteps_k, hvalid_k, epStar, hepStar_mem, hepStar_eq, hepStar_sc⟩ := ih hk'
      set prev := ptasDP s η verts c0 k hk'
      have hstep := ptasLayerStep_spec hs hu (η ⟨k, hk⟩) (hη ⟨k, hk⟩) k prev.val
        (fun e he =>
          let h := hvalid_k e he
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
        (fun e _ _ _ => ⟨e.2.1, rfl⟩)
      obtain ⟨hlen_s, hsteps_s, hok_s, hopt_s⟩ := hstep
      unfold ptasDP
      dsimp only
      refine ⟨hlen_s.trans hverts_len, ?_, ?_, ?_⟩
      · -- Step count induction step.
        have hcost : (ptasLayerStep s (η ⟨k, hk⟩) verts prev.val).steps ≤
            (2 ^ s * 2 ^ s + 6) * (P * P) + 1 := by
          have hsteps_s' : (ptasLayerStep s (η ⟨k, hk⟩) verts prev.val).steps ≤
              verts.length * (prev.val.length * (configDim (2 ^ s) + 3) + 3) + 1 := hsteps_s
          have h1 : prev.val.length * (configDim (2 ^ s) + 3) + 3 ≤
              P * (2 ^ s * 2 ^ s + 3) + 3 * P := by
            have := Nat.mul_le_mul hlen_k (by omega : configDim (2 ^ s) + 3 ≤ 2 ^ s * 2 ^ s + 3)
            omega
          have h2 : verts.length * (prev.val.length * (configDim (2 ^ s) + 3) + 3) ≤
              P * (P * (2 ^ s * 2 ^ s + 3) + 3 * P) := Nat.mul_le_mul hverts_len h1
          have h3 : P * (P * (2 ^ s * 2 ^ s + 3) + 3 * P) =
              (2 ^ s * 2 ^ s + 6) * (P * P) := by ring
          omega
        change prev.steps + (ptasLayerStep s (η ⟨k, hk⟩) verts prev.val).steps + 1 ≤ _
        have hmul : (k + 1) * ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) =
            k * ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) + ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) := by
          ring
        omega
      · intro e he
        obtain ⟨hprin, hlen_e, hhead_e, hlast_e, hnn_e, ep, hep_prev, hed, hpth_eq, hsc_eq⟩ :=
          hok_s e he
        have hep_v := hvalid_k ep hep_prev
        refine ⟨hprin, hlen_e, hhead_e, hlast_e, hnn_e, ?_, ?_, ?_⟩
        · rw [hsc_eq, hep_v.2.2.2.2.2.1]
          simp only [revProd, hpth_eq, List.reverse_cons, Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            have hlt1 : i.val < ep.2.2.reverse.length := by
              rw [List.length_reverse, hep_v.2.1]; omega
            have hlt2 : i.val + 1 < ep.2.2.reverse.length := by
              rw [List.length_reverse, hep_v.2.1]; omega
            have hg1 : (ep.2.2.reverse ++ [e.1]).getD i.val c0 =
                ep.2.2.reverse.getD i.val c0 := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1]
            have hg2 : (ep.2.2.reverse ++ [e.1]).getD (i.val + 1) c0 =
                ep.2.2.reverse.getD (i.val + 1) c0 := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt2]
            simp only [Fin.val_castSucc]
            rw [hg1, hg2]
          · have hlen_rev : ep.2.2.reverse.length = k + 1 := by
              rw [List.length_reverse, hep_v.2.1]
            have hg_k : (ep.2.2.reverse ++ [e.1]).getD k c0 = ep.1 := by
              have hlt : k < ep.2.2.reverse.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
              have hget : ep.2.2.reverse[k]? = ep.2.2.head? := by
                rw [List.getElem?_reverse (by omega)]
                have : ep.2.2.length - 1 - k = 0 := by omega
                rw [this, List.head?_eq_getElem?]
              rw [hget, hep_v.2.2.1]; rfl
            have hg_k1 : (ep.2.2.reverse ++ [e.1]).getD (k + 1) c0 = e.1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
              have : k + 1 - ep.2.2.reverse.length = 0 := by omega
              rw [this]; simp
            change (max (edgeDiffVal s ep.1 e.1) 0) ^ η ⟨k, hk⟩ =
              (max (edgeDiffVal s ((ep.2.2.reverse ++ [e.1]).getD k c0)
                ((ep.2.2.reverse ++ [e.1]).getD (k + 1) c0)) 0) ^ η ⟨k, hk⟩
            rw [hg_k, hg_k1]
        · intro c hc
          rw [hpth_eq] at hc
          rcases List.mem_cons.mp hc with rfl | hcep
          · exact hprin
          · exact hep_v.2.2.2.2.2.2.1 c hcep
        · intro idx hidx
          cases idx with
          | zero =>
            simp only [hpth_eq, List.getElem_cons_succ, List.getElem_cons_zero]
            have h0 : ep.2.2[0]'(by rw [hep_v.2.1]; omega) = ep.1 := by
              have h := hep_v.2.2.1
              rw [List.head?_eq_getElem?] at h
              rw [List.getElem?_eq_getElem (by rw [hep_v.2.1]; omega)] at h
              exact Option.some.inj h
            rw [h0]; exact hed
          | succ idx' =>
            simp only [hpth_eq, List.getElem_cons_succ]
            exact hep_v.2.2.2.2.2.2.2 idx' (by rw [hpth_eq, List.length_cons] at hidx; omega)
      · have hc'_mem : pStar ⟨k + 1, by omega⟩ ∈ verts :=
          (mem_enumPrincipalConfigs_iff hs hu _).mpr (hpStar.2.2.1 ⟨k + 1, by omega⟩)
        have hed_star : ConfigGraphEdge s epStar.1 (pStar ⟨k + 1, by omega⟩) := by
          rw [hepStar_eq]; exact hpStar.2.2.2 ⟨k, hk⟩
        obtain ⟨e, he_mem, he_eq, he_sc⟩ := hopt_s _ hc'_mem epStar hepStar_mem hed_star
        refine ⟨e, he_mem, he_eq, ?_⟩
        rw [Fin.prod_univ_castSucc]
        have hmul := mul_le_mul_of_nonneg_right hepStar_sc
          (Real.rpow_nonneg
            (le_max_right (edgeDiffVal s (pStar ⟨k, by omega⟩) (pStar ⟨k + 1, by omega⟩)) 0)
            (η ⟨k, hk⟩))
        rw [hepStar_eq] at he_sc
        exact hmul.trans he_sc
  -- Instantiate `hlayer` at `k = n`.
  obtain ⟨hlen_n, hsteps_n, hvalid_n, eStar, heStar_mem, heStar_eq, heStar_sc⟩ := hlayer n le_rfl
  set dpFinal := ptasDP s η verts c0 n le_rfl
  obtain ⟨hpick_steps, hpick_mem, hpick_opt⟩ := pickBestTarget_spec cT dpFinal.val
  have heStar_cT : eStar.1 = cT := heStar_eq.trans hpStar.2.1
  obtain ⟨bestSc, bestRev, hpick_eq, hbest_ge⟩ := hpick_opt eStar heStar_mem heStar_cT
  have hbest_in : (cT, bestSc, bestRev) ∈ dpFinal.val := hpick_mem bestSc bestRev hpick_eq
  obtain ⟨_, hrev_len, hrev_head, hrev_last, hrev_nn, hrev_prod, hrev_prin, hrev_edges⟩ :=
    hvalid_n (cT, bestSc, bestRev) hbest_in
  dsimp only at hrev_len hrev_head hrev_last hrev_nn hrev_prod hrev_prin hrev_edges
  have hfwd_len : bestRev.reverse.length = n + 1 := by rw [List.length_reverse, hrev_len]
  have hfwd_get : ∀ k : Fin (n + 1),
      bestRev.reverse.getD k.val c0 = bestRev.reverse[k.val]'(by omega) := fun k => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  -- Prove `IsConfigPath`, optimality, and step bound for `ptasFindPath s u η`.
  unfold ptasFindPath
  dsimp only
  change IsConfigPath s u
      (match (pickBestTarget cT dpFinal.val).val with
        | some (_, revP) => fun k => revP.reverse.getD k.val c0
        | none => fun _ => c0) ∧
    pathNashWelfare s η pStar ≤
      pathNashWelfare s η
        (match (pickBestTarget cT dpFinal.val).val with
          | some (_, revP) => fun k => revP.reverse.getD k.val c0
          | none => fun _ => c0) ∧
    (enumPrincipalConfigs s u).steps + dpFinal.steps + (pickBestTarget cT dpFinal.val).steps +
      n + 2 ≤ _
  rw [hpick_eq]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · -- (1) `IsConfigPath`
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      simp only [Fin.val_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
      have hidx : bestRev.length - 1 - 0 = bestRev.length - 1 := by omega
      rw [hidx, ← List.getLast?_eq_getElem?, hrev_last]; rfl
    · dsimp only
      simp only [Fin.val_last]
      rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
      have hidx : bestRev.length - 1 - n = 0 := by omega
      rw [hidx, ← List.head?_eq_getElem?, hrev_head]; rfl
    · intro k
      dsimp only
      rw [hfwd_get k]
      exact hrev_prin _ (List.mem_reverse.mp (List.getElem_mem _))
    · intro i
      dsimp only
      rw [hfwd_get i.castSucc, hfwd_get i.succ]
      simp only [Fin.val_castSucc, Fin.val_succ]
      rw [List.getElem_reverse, List.getElem_reverse]
      have hidx_eq : bestRev.length - 1 - i.val = (bestRev.length - 1 - (i.val + 1)) + 1 := by
        omega
      have hlt : (bestRev.length - 1 - (i.val + 1)) + 1 < bestRev.length := by omega
      have hed := hrev_edges (bestRev.length - 1 - (i.val + 1)) hlt
      convert hed using 2
  · -- (2) `pathNashWelfare s η pStar ≤ pathNashWelfare s η res.val`
    have hprod_le :
        (∏ i : Fin n, (max (edgeDiffVal s (pStar i.castSucc) (pStar i.succ)) 0) ^ (η i)) ≤
        (∏ i : Fin n, (max (edgeDiffVal s (bestRev.reverse.getD i.val c0)
          (bestRev.reverse.getD (i.val + 1) c0)) 0) ^ (η i)) := by
      have h1 := heStar_sc.trans hbest_ge
      rw [hrev_prod] at h1
      dsimp only [revProd] at h1
      exact h1
    exact pathNashWelfare_le_of_prod_le hn hη hprod_le
  · -- (3) Step count bound.
    have henum_steps := steps_enumPrincipalConfigs_le hs hu
    rw [← hPsq]
    have h1 : 2 * dpFinal.val.length + 1 ≤ 2 * (P * P) + 1 := by omega
    have h2 : n * ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) ≤
        n * ((2 ^ s * 2 ^ s + 7) * (P * P) + 8) := by
      apply Nat.mul_le_mul_left n
      have : (2 ^ s * 2 ^ s + 7) * (P * P) = (2 ^ s * 2 ^ s + 6) * (P * P) + P * P := by ring
      omega
    have h3 : 1 + (2 * (P * P) + 1) + n + 2 ≤
        (2 ^ s * 2 ^ s + 7) * (P * P) + 8 + n := by
      have h4 : 2 * (P * P) ≤ (2 ^ s * 2 ^ s + 7) * (P * P) :=
        Nat.mul_le_mul_right (P * P) (by omega)
      omega
    have h4 : (n + 1) * ((2 ^ s * 2 ^ s + 7) * (P * P) + 8) =
        n * ((2 ^ s * 2 ^ s + 7) * (P * P) + 8) + ((2 ^ s * 2 ^ s + 7) * (P * P) + 8) := by ring
    have h5 : n ≤ n * (P * P) := Nat.le_mul_of_pos_right n (by positivity)
    have h6 : n * ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) + n ≤
        n * ((2 ^ s * 2 ^ s + 7) * (P * P) + 8) := by
      have : n * ((2 ^ s * 2 ^ s + 7) * (P * P) + 8) =
          n * ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) + n * (P * P) + 6 * n := by ring
      omega
    omega

/-! ### Algorithm 1 (`alg:ptas`) & Theorem 1 (`thm:ptas`, `main.tex:193,354`) -/

/-- Power-of-two precision exponent `s = max 4 (clog 2 ⌈(16 - 8ε)/ε⌉₊)`, ensuring
`λ = 2^s ≥ max 16 ⌈(16 - 8ε)/ε⌉₊`, hence `δ ≤ 1/16 < 1/12` and `(1 - 8δ)/(1 + 8δ) ≥ 1 - ε`. -/
@[expose] noncomputable def ptasPrecisionExp (ε : ℝ) : ℕ :=
  max 4 (Nat.clog 2 ⌈(16 - 8 * ε) / ε⌉₊)

/-- `ptasPrecisionExp ε` is always at least `4`. -/
theorem ptasPrecisionExp_ge_four (ε : ℝ) : 4 ≤ ptasPrecisionExp ε := le_max_left _ _

/-- Key bounds on `ptasPrecisionExp ε` for `0 < ε < 1`:
(1) `4 ≤ s`, (2) `(1 - ε) * (1 + 8 * (2^s)⁻¹) ≤ 1 - 8 * (2^s)⁻¹`, and
(3) `2 ^ s ≤ max 16 (2 * ⌈(16 - 8 * ε) / ε⌉₊)`. -/
theorem ptasPrecisionExp_spec {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let s := ptasPrecisionExp ε
    4 ≤ s ∧
    (1 - ε) * (1 + 8 * ((2 ^ s : ℕ) : ℝ)⁻¹) ≤ 1 - 8 * ((2 ^ s : ℕ) : ℝ)⁻¹ ∧
    2 ^ s ≤ max 16 (2 * ⌈(16 - 8 * ε) / ε⌉₊) := by
  intro s
  have hs4 : 4 ≤ s := le_max_left _ _
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hlamR : (0 : ℝ) < (2 ^ s : ℕ) := Nat.cast_pos.mpr hlam
  have hge_ceil : ⌈(16 - 8 * ε) / ε⌉₊ ≤ 2 ^ s := by
    calc ⌈(16 - 8 * ε) / ε⌉₊
        ≤ 2 ^ (Nat.clog 2 ⌈(16 - 8 * ε) / ε⌉₊) := Nat.le_pow_clog (by omega) _
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hge_real : (16 - 8 * ε) / ε ≤ ((2 ^ s : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hge_ceil)
  have hmul_ε : 16 - 8 * ε ≤ ε * ((2 ^ s : ℕ) : ℝ) := by
    have := (div_le_iff₀ hε0).mp hge_real
    linarith
  have happrox : (1 - ε) * (1 + 8 * ((2 ^ s : ℕ) : ℝ)⁻¹) ≤ 1 - 8 * ((2 ^ s : ℕ) : ℝ)⁻¹ := by
    have hnum : (1 - ε) * (((2 ^ s : ℕ) : ℝ) + 8) ≤ ((2 ^ s : ℕ) : ℝ) - 8 := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum hlamR.le
    have hlhs : (1 - ε) * (((2 ^ s : ℕ) : ℝ) + 8) / ((2 ^ s : ℕ) : ℝ) =
        (1 - ε) * (1 + 8 * ((2 ^ s : ℕ) : ℝ)⁻¹) := by field_simp [hlamR.ne']
    have hrhs : (((2 ^ s : ℕ) : ℝ) - 8) / ((2 ^ s : ℕ) : ℝ) =
        1 - 8 * ((2 ^ s : ℕ) : ℝ)⁻¹ := by field_simp [hlamR.ne']
    rwa [hlhs, hrhs] at hdiv
  have hupper : 2 ^ s ≤ max 16 (2 * ⌈(16 - 8 * ε) / ε⌉₊) := by
    rcases le_total 4 (Nat.clog 2 ⌈(16 - 8 * ε) / ε⌉₊) with hle | hge
    · have hs_eq : s = Nat.clog 2 ⌈(16 - 8 * ε) / ε⌉₊ := max_eq_right hle
      rw [hs_eq]
      have hc_gt1 : 1 < ⌈(16 - 8 * ε) / ε⌉₊ := by
        have h8 : (8 : ℝ) < (16 - 8 * ε) / ε := by
          rw [lt_div_iff₀ hε0]; linarith
        have : (8 : ℝ) < (⌈(16 - 8 * ε) / ε⌉₊ : ℝ) := h8.trans_le (Nat.le_ceil _)
        exact_mod_cast (by linarith : (1 : ℝ) < (⌈(16 - 8 * ε) / ε⌉₊ : ℝ))
      have hclog_pos : 0 < Nat.clog 2 ⌈(16 - 8 * ε) / ε⌉₊ :=
        Nat.clog_pos (by omega) hc_gt1
      have hlt : 2 ^ (Nat.clog 2 ⌈(16 - 8 * ε) / ε⌉₊ - 1) < ⌈(16 - 8 * ε) / ε⌉₊ :=
        Nat.pow_pred_clog_lt_self 2 hc_gt1
      have hpow : 2 ^ Nat.clog 2 ⌈(16 - 8 * ε) / ε⌉₊ =
          2 * 2 ^ (Nat.clog 2 ⌈(16 - 8 * ε) / ε⌉₊ - 1) := by
        rw [← Nat.pow_succ']
        congr 1; omega
      exact le_max_of_le_right (by omega)
    · have hs_eq : s = 4 := max_eq_left hge
      rw [hs_eq]; exact le_max_of_le_left (by norm_num)
  exact ⟨hs4, happrox, hupper⟩

/-- Core PTAS (**Algorithm 1**, `alg:ptas`) for strictly positive item values `u > 0` and
monotone agent weights `η` (`Monotone η`, `0 < n`), parameterized by precision exponent `s ≥ 4`. -/
noncomputable def ptasSolvePos {n m : ℕ} (s : ℕ) (hs : 4 ≤ s) (hn : 0 < n)
    (u : Fin m → ℝ) (hu : ∀ j, 0 < u j) (η : Fin n → ℝ) (hη : ∀ i, 0 < η i)
    (hη_mono : Monotone η) : StepM (BundleAllocation n m) :=
  let I := WeightedInstance.ofIdentical u (fun j => (hu j).le) η hη
  let pathRes := ptasFindPath s u η
  have hex : ∃ pStar, IsConfigPath s u pStar := by
    obtain ⟨xStar, hxStar, hxMono⟩ :=
      exists_mnw_nondecreasing_values I hn (WeightedInstance.isIdentical_ofIdentical _ _ _ _)
        (fun a b hab => by simpa [I] using hη_mono hab)
    exact ⟨principalPath s u xStar,
      principalPath_isConfigPath hs hu hxStar.1 fun a b hab => by
        have h := hxMono hab
        dsimp only [I] at h
        rwa [ofIdentical_val_eq_setVal, ofIdentical_val_eq_setVal] at h⟩
  have hpath : IsConfigPath s u pathRes.val :=
    (ptasFindPath_spec (by omega) hn hu η hη hex.choose hex.choose_spec).1
  let recRes := recoverFromPath (by omega : 1 ≤ s) hu pathRes.val hpath
  let finalAlloc := WeightedInstance.completeByGiving recRes.val ⟨0, hn⟩
  ⟨finalAlloc, pathRes.steps + recRes.steps + m + 1⟩

/-- Specification of `ptasSolvePos`: returns a complete `((1 - 8δ)/(1 + 8δ))`-approximate MNW
allocation in `O(n * λ^2 * (m + 1)^(2 * λ^2) + λ^2 * (m + 1)^(λ^2 + 2))` steps. -/
theorem ptasSolvePos_spec {n m : ℕ} (s : ℕ) (hs : 4 ≤ s) (hn : 0 < n)
    (u : Fin m → ℝ) (hu : ∀ j, 0 < u j) (η : Fin n → ℝ) (hη : ∀ i, 0 < η i)
    (hη_mono : Monotone η) :
    let I := WeightedInstance.ofIdentical u (fun j => (hu j).le) η hη
    let res := ptasSolvePos s hs hn u hu η hη hη_mono
    let δ := ((2 ^ s : ℕ) : ℝ)⁻¹
    res.val.IsComplete ∧
    (∀ y : BundleAllocation n m, y.IsComplete →
      (1 - 8 * δ) * I.nashWelfare y ≤ (1 + 8 * δ) * I.nashWelfare res.val) ∧
    res.steps ≤
      (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m + 1) ^ (2 ^ s * 2 ^ s + 2) +
      (n + 1) * ((2 ^ s * 2 ^ s + 7) * (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) + 8) +
      n * ((configDim (2 ^ s) + 6) * (m + 3) + 5) + m + 2 := by
  intro I res δ
  have hs2 : 2 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hlam_ge16 : 16 ≤ 2 ^ s := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  have hδ_le : δ ≤ 1 / 16 := by
    dsimp only [δ]
    rw [inv_eq_one_div, one_div_le_one_div (Nat.cast_pos.mpr hlam) (by norm_num)]
    exact_mod_cast hlam_ge16
  obtain ⟨xStar, hxStar, hxMono⟩ :=
    exists_mnw_nondecreasing_values I hn (WeightedInstance.isIdentical_ofIdentical _ _ _ _)
      (fun a b hab => by simpa [I] using hη_mono hab)
  have hpStar : IsConfigPath s u (principalPath s u xStar) :=
    principalPath_isConfigPath hs hu hxStar.1 fun a b hab => by
      have h := hxMono hab
      dsimp only [I] at h
      rwa [ofIdentical_val_eq_setVal, ofIdentical_val_eq_setVal] at h
  have hfind := ptasFindPath_spec hs2 hn hu η hη (principalPath s u xStar) hpStar
  obtain ⟨hpath, hopt_path, hfind_steps⟩ := hfind
  set p := (ptasFindPath s u η).val
  have hrec := recoverFromPath_spec hs1 hu hpath
  obtain ⟨hrep_rec, hloop_rec, hrec_steps⟩ := hrec
  set xRec := (recoverFromPath hs1 hu p hpath).val
  -- Apply Lemma 7 to both `xStar` and `xRec`.
  have hrep_star : PathRepresents s u (principalPath s u xStar) xStar := fun k =>
    represents_principalConfig hlam hu (prefixGoods xStar k.val)
  have hloop_star : ∀ i : Fin n,
      principalPath s u xStar i.castSucc = principalPath s u xStar i.succ →
      xStar.bundle i = ∅ := by
    intro i heq
    by_contra hne
    have hxi_ne : (xStar.bundle i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    set A := prefixGoods xStar i.val
    set B := prefixGoods xStar (i.val + 1)
    have hB_eq : B = A ∪ xStar.bundle i := prefixGoods_succ xStar i
    have hB_sdiff : B \ A = xStar.bundle i := prefixGoods_succ_sdiff xStar i
    have hAB_strict : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr
      ⟨by rw [hB_eq]; exact Finset.subset_union_left, fun h => by
        have : B \ A = ∅ := by rw [h, Finset.sdiff_self]
        rw [hB_sdiff] at this; exact hne this⟩
    have hB_ne : B.Nonempty := hxi_ne.mono (by rw [hB_eq]; exact Finset.subset_union_right)
    obtain ⟨tB, htB, _, jMax, hjMax_B, hjMax_gt⟩ := principalScale_spec hu hB_ne
    have hscale_B : (principalConfig (2 ^ s) u B).scale = some tB := by
      rw [principalConfig_scale, htB]
    have hVi_gt : (2 : ℝ) ^ (tB - 1) < setVal u (B \ A) := by
      rw [hB_sdiff]
      obtain ⟨i', hi'lt, hjMax_i'⟩ := mem_prefixGoods_iff.mp hjMax_B
      have hi'_le : i' ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp hi'lt)
      have hsingle : u jMax ≤ setVal u (xStar.bundle i') :=
        Finset.single_le_sum (fun j _ => (hu j).le) hjMax_i'
      have hmono_i : setVal u (xStar.bundle i') ≤ setVal u (xStar.bundle i) := by
        have h := hxMono hi'_le
        dsimp only [I] at h
        rwa [ofIdentical_val_eq_setVal, ofIdentical_val_eq_setVal] at h
      exact lt_of_lt_of_le hjMax_gt (hsingle.trans hmono_i)
    have hrepA : Represents (2 ^ s) u ⟨some tB, (principalConfig (2 ^ s) u B).counts⟩ A := by
      have hmk : (⟨some tB, (principalConfig (2 ^ s) u B).counts⟩ : Config (2 ^ s)) =
          principalConfig (2 ^ s) u B := by
        cases h : principalConfig (2 ^ s) u B with
        | mk sc cnt => rw [h] at hscale_B; simp only at hscale_B; subst hscale_B; rfl
      rw [hmk]; change Represents (2 ^ s) u (principalPath s u xStar i.succ) A
      rw [← heq]; exact represents_principalConfig hlam hu A
    have hrepB : Represents (2 ^ s) u ⟨some tB, (principalConfig (2 ^ s) u B).counts⟩ B := by
      have hmk : (⟨some tB, (principalConfig (2 ^ s) u B).counts⟩ : Config (2 ^ s)) =
          principalConfig (2 ^ s) u B := by
        cases h : principalConfig (2 ^ s) u B with
        | mk sc cnt => rw [h] at hscale_B; simp only at hscale_B; subst hscale_B; rfl
      rw [hmk]; exact represents_principalConfig hlam hu B
    have hlem5 := (successive_error_bounds hs1 hu hAB_strict hrepA hrepB).1
    rw [configDiffValue_self, scaleVal_some] at hlem5
    have hhalf : (2 : ℝ) ^ (tB - 1) = (2 : ℝ) ^ tB / 2 := by
      rw [zpow_sub₀ two_ne_zero, zpow_one]
    have h2tB : (0 : ℝ) < (2 : ℝ) ^ tB := zpow_pos two_pos tB
    nlinarith
  have happrox_star := abs_le.mp (path_approx_nashWelfare hs hu η hη hpStar hrep_star hloop_star)
  have happrox_rec := abs_le.mp (path_approx_nashWelfare hs hu η hη hpath hrep_rec hloop_rec)
  have hcomp_mono :
      I.nashWelfare xRec ≤ I.nashWelfare (WeightedInstance.completeByGiving xRec ⟨0, hn⟩) :=
    I.nashWelfare_le_completeByGiving xRec ⟨0, hn⟩
  refine ⟨WeightedInstance.isComplete_completeByGiving _ ⟨0, hn⟩, ?_, ?_⟩
  · intro y hy
    have hy_le : I.nashWelfare y ≤ I.nashWelfare xStar := hxStar.2 y hy
    have hCstar_le :
        I.nashWelfare xStar ≤ (1 + 8 * δ) * pathNashWelfare s η (principalPath s u xStar) := by
      linarith [happrox_star.2]
    have hCrec_ge : (1 - 8 * δ) * pathNashWelfare s η p ≤ I.nashWelfare xRec := by
      linarith [happrox_rec.1]
    have h1m_nn : 0 ≤ 1 - 8 * δ := by linarith
    have h1p_nn : 0 ≤ 1 + 8 * δ := by positivity
    calc (1 - 8 * δ) * I.nashWelfare y
        ≤ (1 - 8 * δ) * I.nashWelfare xStar := mul_le_mul_of_nonneg_left hy_le h1m_nn
      _ ≤ (1 - 8 * δ) * ((1 + 8 * δ) * pathNashWelfare s η (principalPath s u xStar)) :=
          mul_le_mul_of_nonneg_left hCstar_le h1m_nn
      _ ≤ (1 - 8 * δ) * ((1 + 8 * δ) * pathNashWelfare s η p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hopt_path h1p_nn) h1m_nn
      _ = (1 + 8 * δ) * ((1 - 8 * δ) * pathNashWelfare s η p) := by ring
      _ ≤ (1 + 8 * δ) * I.nashWelfare xRec := mul_le_mul_of_nonneg_left hCrec_ge h1p_nn
      _ ≤ (1 + 8 * δ) * I.nashWelfare (WeightedInstance.completeByGiving xRec ⟨0, hn⟩) :=
          mul_le_mul_of_nonneg_left hcomp_mono h1p_nn
  · change (ptasFindPath s u η).steps + (recoverFromPath hs1 hu p hpath).steps + m + 1 ≤ _
    omega

/-- **Algorithm 1** (`alg:ptas`, `main.tex:323`): Full PTAS for any identical additive
`WeightedInstance n m` with `0 < n` and any `ε ∈ (0, 1)`. Sorts agents by weight, filters
positive-value goods, runs the configuration-graph PTAS at precision `λ = 2^(ptasPrecisionExp ε)`,
completes zero-value goods, and relabels back to the original agent order. -/
noncomputable def ptasSolve {n m : ℕ} (I : WeightedInstance n m) (hn : 0 < n)
    (ε : ℝ) : StepM (BundleAllocation n m) :=
  let u : Fin m → ℝ := fun j => I.singleVal ⟨0, hn⟩ j
  let sortRes := sortPerm I.η
  let σ := sortRes.val
  let η' : Fin n → ℝ := fun i => I.η (σ i)
  let posList : List (Fin m) := (List.finRange m).filter fun j =>
    let _ := Classical.dec (0 < u j)
    decide (0 < u j)
  let m' := posList.length
  if hm' : m' = 0 then
    ⟨BundleAllocation.ofAssignment fun _ => ⟨0, hn⟩, sortRes.steps + m + 2⟩
  else
    let u' : Fin m' → ℝ := fun idx => u (posList[idx.val]'idx.isLt)
    have hu' : ∀ idx : Fin m', 0 < u' idx := fun idx => by
      have hmem : posList[idx.val]'idx.isLt ∈ posList := List.getElem_mem _
      simp only [posList, List.mem_filter, decide_eq_true_eq] at hmem
      exact hmem.2
    have hη' : ∀ i : Fin n, 0 < η' i := fun i => I.η_pos (σ i)
    have hη'_mono : Monotone η' := (sortPerm_spec I.η).1
    let s := ptasPrecisionExp ε
    have hs4 : 4 ≤ s := le_max_left _ _
    let posRes := ptasSolvePos s hs4 hn u' hu' η' hη' hη'_mono
    have hpos_nd : posList.Nodup := (List.nodup_finRange m).filter _
    let liftBundle : Fin n → Finset (Fin m) := fun i =>
      (posRes.val.bundle i).image fun idx : Fin m' => posList[idx.val]'idx.isLt
    have hlift_disj : Pairwise fun a b : Fin n => Disjoint (liftBundle a) (liftBundle b) := by
      intro a b hab
      refine Finset.disjoint_left.mpr fun g hga hgb => ?_
      obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp hga
      obtain ⟨ib, hib, heq⟩ := Finset.mem_image.mp hgb
      have hidx_eq : ia = ib := Fin.ext
        ((List.Nodup.getElem_inj_iff hpos_nd).mp heq.symm)
      subst hidx_eq
      exact Finset.disjoint_left.mp (posRes.val.pairwiseDisjoint hab) hia hib
    let lifted : BundleAllocation n m := ⟨liftBundle, hlift_disj⟩
    let completed := WeightedInstance.completeByGiving lifted ⟨0, hn⟩
    let finalAlloc := completed.relabel σ.symm
    ⟨finalAlloc, sortRes.steps + posRes.steps + 2 * m + n + 3⟩

/-- **Theorem 1** (`thm:ptas`, `main.tex:193,354`): For asymmetric agents with identical, additive
valuations and any `ε ∈ (0, 1)`, `ptasSolve` computes a complete `(1 - ε)`-approximate MNW
allocation in `poly(n, (m + 1)^(O(1 / ε^2)))` Real-RAM operations. -/
theorem theorem_ptas {n m : ℕ} (I : WeightedInstance n m) (hn : 0 < n)
    (hid : I.IsIdentical) (hadd : I.IsAdditive) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let res := ptasSolve I hn ε
    let s := ptasPrecisionExp ε
    I.IsApproxMNW (1 - ε) res.val ∧
    2 ^ s ≤ max 16 (2 * ⌈(16 - 8 * ε) / ε⌉₊) ∧
    res.steps ≤
      (n + 1) * (n + 3) +
      (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m + 1) ^ (2 ^ s * 2 ^ s + 2) +
      (n + 1) * ((2 ^ s * 2 ^ s + 7) * (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) + 8) +
      n * ((configDim (2 ^ s) + 6) * (m + 3) + 5) + 3 * m + n + 6 := by
  classical
  intro res s
  obtain ⟨hs4, happrox_ε, hpow_bound⟩ := ptasPrecisionExp_spec hε0 hε1
  let u : Fin m → ℝ := fun j => I.singleVal ⟨0, hn⟩ j
  have hu_nn : ∀ j : Fin m, 0 ≤ u j := fun j => I.singleVal_nonneg ⟨0, hn⟩ j
  have hval_eq : ∀ (i : Fin n) (S : Finset (Fin m)), I.val.val i S = ∑ j ∈ S, u j := fun i S => by
    rw [hid i ⟨0, hn⟩ S, hadd ⟨0, hn⟩ S]
  let sortRes := sortPerm I.η
  let σ := sortRes.val
  let η' : Fin n → ℝ := fun i => I.η (σ i)
  have hsort_steps : sortRes.steps ≤ (n + 1) * (n + 3) + 1 := (sortPerm_spec I.η).2
  let posList : List (Fin m) := (List.finRange m).filter fun j =>
    let _ := Classical.dec (0 < u j)
    decide (0 < u j)
  have hm'_le : posList.length ≤ m := (List.length_filter_le _ _).trans (by simp)
  have hpos_nd : posList.Nodup := (List.nodup_finRange m).filter _
  dsimp only [res]
  unfold ptasSolve
  dsimp only
  by_cases hm' : posList.length = 0
  · rw [dite_eq_left hm']
    dsimp only
    have hall0 : ∀ j : Fin m, u j = 0 := by
      intro j
      have hnot : j ∉ posList := by
        intro hmem; have := List.length_pos_of_mem hmem; omega
      have hle0 : ¬ 0 < u j := by
        intro hpos
        apply hnot
        simp only [posList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact hpos
      exact le_antisymm (not_lt.mp hle0) (hu_nn j)
    refine ⟨⟨BundleAllocation.isComplete_ofAssignment _, fun y _ => ?_⟩, hpow_bound, ?_⟩
    · have hy0 : I.nashWelfare y = 0 := I.nashWelfare_eq_zero_of_exists_zero
        ⟨⟨0, hn⟩, by rw [hval_eq]; simp [hall0]⟩
      rw [hy0, mul_zero]
      exact I.nashWelfare_nonneg _
    · change sortRes.steps + m + 2 ≤ _
      omega
  · rw [dite_eq_right hm']
    dsimp only
    let m' := posList.length
    let u' : Fin m' → ℝ := fun idx => u (posList[idx.val]'idx.isLt)
    have hu' : ∀ idx : Fin m', 0 < u' idx := fun idx => by
      have hmem : posList[idx.val]'idx.isLt ∈ posList := List.getElem_mem _
      simp only [posList, List.mem_filter, decide_eq_true_eq] at hmem
      exact hmem.2
    have hη' : ∀ i : Fin n, 0 < η' i := fun i => I.η_pos (σ i)
    have hη'_mono : Monotone η' := (sortPerm_spec I.η).1
    let I' := WeightedInstance.ofIdentical u' (fun idx => (hu' idx).le) η' hη'
    let Iσ : WeightedInstance n m := ⟨I.val, I.val_empty, η', hη'⟩
    have hpos_spec := ptasSolvePos_spec s hs4 hn u' hu' η' hη' hη'_mono
    obtain ⟨hx'_comp, hx'_approx, hx'_steps⟩ := hpos_spec
    set posRes := ptasSolvePos s hs4 hn u' hu' η' hη' hη'_mono
    set liftBundle : Fin n → Finset (Fin m) := fun i =>
      (posRes.val.bundle i).image fun idx : Fin m' => posList[idx.val]'idx.isLt
    have hlift_inj : Function.Injective (fun idx : Fin m' => posList[idx.val]'idx.isLt) :=
      fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff hpos_nd).mp hab)
    let lifted : BundleAllocation n m := ⟨liftBundle, fun a b hab => by
      refine Finset.disjoint_left.mpr fun g hga hgb => ?_
      obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp hga
      obtain ⟨ib, hib, heq⟩ := Finset.mem_image.mp hgb
      have := hlift_inj heq.symm; subst this
      exact Finset.disjoint_left.mp (posRes.val.pairwiseDisjoint hab) hia hib⟩
    let completed := WeightedInstance.completeByGiving lifted ⟨0, hn⟩
    let finalAlloc := completed.relabel σ.symm
    have hfinal_comp : finalAlloc.IsComplete :=
      (BundleAllocation.isComplete_relabel σ.symm).mpr
        (WeightedInstance.isComplete_completeByGiving lifted ⟨0, hn⟩)
    -- Step 1: `I'.nashWelfare posRes.val ≤ I.nashWelfare finalAlloc`.
    have hnw_lifted : I'.nashWelfare posRes.val = Iσ.nashWelfare lifted := by
      rw [I'.nashWelfare_eq_of_pos hn, Iσ.nashWelfare_eq_of_pos hn]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp only [I', Iσ, WeightedInstance.ofIdentical_val, WeightedInstance.ofIdentical_η,
          lifted, liftBundle]
        congr 1
        rw [hval_eq, Finset.sum_image (fun a _ b _ h => hlift_inj h)]
      · congr 1
        exact WeightedInstance.ofIdentical_totalWeight _ _ _ _
    have hnw_final_ge : I'.nashWelfare posRes.val ≤ I.nashWelfare finalAlloc := by
      have h1 : Iσ.nashWelfare lifted ≤ Iσ.nashWelfare completed :=
        Iσ.nashWelfare_le_completeByGiving lifted ⟨0, hn⟩
      have h2 : Iσ.nashWelfare completed = I.nashWelfare finalAlloc := by
        have hr := WeightedInstance.nashWelfare_relabel_identical hid finalAlloc σ
        have hrel : finalAlloc.relabel σ = completed := by
          ext i g; simp [finalAlloc, BundleAllocation.relabel]
        rw [hrel] at hr
        exact hr
      linarith [hnw_lifted, h1, h2]
    refine ⟨⟨hfinal_comp, fun y hy => ?_⟩, hpow_bound, ?_⟩
    · -- Pull back `y.relabel σ` to a complete allocation `y'` on `Fin m'`.
      let yσ := y.relabel σ
      have hyσ_comp : yσ.IsComplete := (BundleAllocation.isComplete_relabel σ).mpr hy
      let y' : BundleAllocation n m' :=
        { bundle := fun i =>
            Finset.univ.filter fun idx : Fin m' => (posList[idx.val]'idx.isLt) ∈ yσ.bundle i
          pairwiseDisjoint := fun a b hab => by
            refine Finset.disjoint_left.mpr fun idx hia hib => ?_
            exact Finset.disjoint_left.mp (yσ.pairwiseDisjoint hab)
              (Finset.mem_filter.mp hia).2 (Finset.mem_filter.mp hib).2 }
      have hy'_comp : y'.IsComplete := fun idx => by
        obtain ⟨i, hi⟩ := hyσ_comp (posList[idx.val]'idx.isLt)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hi⟩⟩
      have hy'_nw : I'.nashWelfare y' = I.nashWelfare y := by
        have h1 : Iσ.nashWelfare yσ = I.nashWelfare y :=
          WeightedInstance.nashWelfare_relabel_identical hid y σ
        rw [← h1, I'.nashWelfare_eq_of_pos hn, Iσ.nashWelfare_eq_of_pos hn]
        congr 1
        · refine Finset.prod_congr rfl fun i _ => ?_
          simp only [I', Iσ, WeightedInstance.ofIdentical_val, WeightedInstance.ofIdentical_η, y']
          congr 1
          rw [hval_eq]
          -- Show `∑ idx with posList[idx] ∈ yσ.bundle i, u' idx = ∑ j ∈ yσ.bundle i, u j`.
          have himg : (Finset.univ.filter fun idx : Fin m' =>
              (posList[idx.val]'idx.isLt) ∈ yσ.bundle i).image
              (fun idx : Fin m' => posList[idx.val]'idx.isLt) =
              (yσ.bundle i).filter fun j => 0 < u j := by
            ext j
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨idx, hmem, rfl⟩
              exact ⟨hmem, hu' idx⟩
            · rintro ⟨hjy, hjpos⟩
              have hj_posList : j ∈ posList := by
                simp only [posList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
                exact hjpos
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hj_posList
              exact ⟨⟨idx, hidx_lt⟩, hidx_eq.symm ▸ hjy, hidx_eq⟩
          change (∑ idx ∈ Finset.univ.filter (fun idx : Fin m' =>
              (posList[idx.val]'idx.isLt) ∈ yσ.bundle i), u (posList[idx.val]'idx.isLt)) =
            ∑ j ∈ yσ.bundle i, u j
          rw [← Finset.sum_image (fun a _ b _ h => hlift_inj h), himg]
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j hj hnot
          simp only [Finset.mem_filter, not_and] at hnot
          exact le_antisymm (not_lt.mp (hnot hj)) (hu_nn j)
        · congr 1
          exact WeightedInstance.ofIdentical_totalWeight _ _ _ _
      have hδ_pos : (0 : ℝ) < 1 + 8 * ((2 ^ s : ℕ) : ℝ)⁻¹ := by positivity
      have h1 := hx'_approx y' hy'_comp
      rw [hy'_nw] at h1
      have h2 := mul_le_mul_of_nonneg_right happrox_ε (I.nashWelfare_nonneg y)
      have h3 : (1 - ε) * ((1 + 8 * ((2 ^ s : ℕ) : ℝ)⁻¹) * I.nashWelfare y) ≤
          (1 + 8 * ((2 ^ s : ℕ) : ℝ)⁻¹) * I.nashWelfare finalAlloc := by
        calc (1 - ε) * ((1 + 8 * ((2 ^ s : ℕ) : ℝ)⁻¹) * I.nashWelfare y)
            = ((1 - ε) * (1 + 8 * ((2 ^ s : ℕ) : ℝ)⁻¹)) * I.nashWelfare y := by ring
          _ ≤ (1 - 8 * ((2 ^ s : ℕ) : ℝ)⁻¹) * I.nashWelfare y := h2
          _ ≤ (1 + 8 * ((2 ^ s : ℕ) : ℝ)⁻¹) * I'.nashWelfare posRes.val := h1
          _ ≤ (1 + 8 * ((2 ^ s : ℕ) : ℝ)⁻¹) * I.nashWelfare finalAlloc :=
              mul_le_mul_of_nonneg_left hnw_final_ge hδ_pos.le
      have h4 : (1 + 8 * ((2 ^ s : ℕ) : ℝ)⁻¹) * ((1 - ε) * I.nashWelfare y) ≤
          (1 + 8 * ((2 ^ s : ℕ) : ℝ)⁻¹) * I.nashWelfare finalAlloc := by linarith
      exact le_of_mul_le_mul_left h4 hδ_pos
    · -- Step count monotonicity using `m' ≤ m`.
      have hm'_pow1 : (m' + 1) ^ (2 ^ s * 2 ^ s + 2) ≤ (m + 1) ^ (2 ^ s * 2 ^ s + 2) :=
        Nat.pow_le_pow_left (by omega) _
      have hm'_pow2 : (m' + 1) ^ (2 * (2 ^ s * 2 ^ s)) ≤ (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) :=
        Nat.pow_le_pow_left (by omega) _
      have hmul1 : (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m' + 1) ^ (2 ^ s * 2 ^ s + 2) ≤
          (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m + 1) ^ (2 ^ s * 2 ^ s + 2) :=
        Nat.mul_le_mul_left _ hm'_pow1
      have hmul2 : (n + 1) * ((2 ^ s * 2 ^ s + 7) * (m' + 1) ^ (2 * (2 ^ s * 2 ^ s)) + 8) ≤
          (n + 1) * ((2 ^ s * 2 ^ s + 7) * (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) + 8) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm'_pow2) _)
      have hmul3 : n * ((configDim (2 ^ s) + 6) * (m' + 3) + 5) ≤
          n * ((configDim (2 ^ s) + 6) * (m + 3) + 5) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
      change sortRes.steps + posRes.steps + 2 * m + n + 3 ≤ _
      omega

end Papers.arxiv_2112_10199
