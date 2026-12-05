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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3 (Part 2): Exact Polynomial-Time Algorithm for Identical `k`-ary Valuations

Formalizes **Theorem 3** (`thm:mnwkary`, `main.tex:383`) of `arXiv:2112.10199`: for asymmetric
agents with identical, `k`-ary valuations, layered dynamic programming over item-type count
vectors computes an exact Maximum Nash Welfare allocation in `poly(n, (m + 1)^k)` operations.
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Part 2: Theorem 3 (`thm:mnwkary`, `main.tex:383`) — Exact `k`-ary Algorithm -/

/-- Value `∑ t, (v₂ t - v₁ t) * valOf t` of a count-vector difference `v₂ - v₁`. -/
@[expose] def karyDiffVal {d : ℕ} (valOf : Fin d → ℝ) (v₁ v₂ : Fin d → ℕ) : ℝ :=
  ∑ t : Fin d, ((v₂ t - v₁ t : ℕ) : ℝ) * valOf t

/-- One DP layer update over the `k`-ary count-vector graph for agent weight `η_i`. -/
private noncomputable def karyLayerStep {d : ℕ} (valOf : Fin d → ℝ) (ηi : ℝ)
    (verts : List (Fin d → ℕ)) (prev : List ((Fin d → ℕ) × ℝ × List (Fin d → ℕ))) :
    StepM (List ((Fin d → ℕ) × ℝ × List (Fin d → ℕ))) :=
  let stepCost := d + 2
  StepM.foldlM (fun acc v' =>
    let best := StepM.foldlM (fun (cur : Option (ℝ × List (Fin d → ℕ))) entry =>
      if ∀ t : Fin d, entry.1 t ≤ v' t then
        let candScore := entry.2.1 * (karyDiffVal valOf entry.1 v') ^ ηi
        let candPath := v' :: entry.2.2
        match cur with
        | none => StepM.tick stepCost (some (candScore, candPath))
        | some (curScore, curPath) =>
          if curScore < candScore then StepM.tick stepCost (some (candScore, candPath))
          else StepM.tick stepCost (some (curScore, curPath))
      else StepM.tick stepCost cur
    ) none prev
    match best.val with
    | none => ⟨acc, best.steps + 1⟩
    | some (sc, pth) => ⟨(v', sc, pth) :: acc, best.steps + 1⟩
  ) [] verts

/-- Recursive `k`-layer DP over the `k`-ary count-vector graph. -/
private noncomputable def karyDP {n d : ℕ} (valOf : Fin d → ℝ) (η : Fin n → ℝ)
    (verts : List (Fin d → ℕ)) :
    (r : ℕ) → r ≤ n → StepM (List ((Fin d → ℕ) × ℝ × List (Fin d → ℕ)))
  | 0, _ => StepM.tick 1 [(fun _ => 0, 1, [fun _ => 0])]
  | r + 1, hr =>
    let prev := karyDP valOf η verts r (Nat.le_of_succ_le hr)
    let next := karyLayerStep valOf (η ⟨r, hr⟩) verts prev.val
    ⟨next.val, prev.steps + next.steps + 1⟩

/-- Select the maximum-score entry matching `target` in a `k`-ary DP layer. -/
private noncomputable def pickBestKary {d : ℕ} (target : Fin d → ℕ)
    (layer : List ((Fin d → ℕ) × ℝ × List (Fin d → ℕ))) :
    StepM (Option (ℝ × List (Fin d → ℕ))) :=
  StepM.foldlM (fun cur entry =>
    if entry.1 = target then
      match cur with
      | none => StepM.tick 1 (some (entry.2.1, entry.2.2))
      | some (sc, pth) =>
        if sc < entry.2.1 then StepM.tick 1 (some (entry.2.1, entry.2.2))
        else StepM.tick 1 (some (sc, pth))
    else StepM.tick 1 cur
  ) none layer

private theorem pickBestKary_spec {d : ℕ} (target : Fin d → ℕ)
    (layer : List ((Fin d → ℕ) × ℝ × List (Fin d → ℕ))) :
    let res := pickBestKary target layer
    res.steps ≤ 2 * layer.length + 1 ∧
    (∀ sc pth, res.val = some (sc, pth) → (target, sc, pth) ∈ layer) ∧
    (∀ e ∈ layer, e.1 = target → ∃ sc pth, res.val = some (sc, pth) ∧ e.2.1 ≤ sc) := by
  let fn : Option (ℝ × List (Fin d → ℕ)) → ((Fin d → ℕ) × ℝ × List (Fin d → ℕ)) →
      StepM (Option (ℝ × List (Fin d → ℕ))) := fun cur entry =>
    if entry.1 = target then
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
      | some q => rcases q with ⟨sc, pth⟩; dsimp only; split_ifs <;> simp
    · simp
  have hsteps := StepM.foldlM_steps_le fn 1 hfn_steps none layer
  have hinv : ∀ (ls : List ((Fin d → ℕ) × ℝ × List (Fin d → ℕ)))
      (init : Option (ℝ × List (Fin d → ℕ))),
      (∀ sc pth, init = some (sc, pth) → (target, sc, pth) ∈ layer) →
      (∀ e ∈ ls, e ∈ layer) →
      let out := (StepM.foldlM fn init ls).val
      (∀ sc pth, out = some (sc, pth) → (target, sc, pth) ∈ layer) ∧
      (∀ sc₀ pth₀, init = some (sc₀, pth₀) → ∃ sc pth, out = some (sc, pth) ∧ sc₀ ≤ sc) ∧
      (∀ e ∈ ls, e.1 = target → ∃ sc pth, out = some (sc, pth) ∧ e.2.1 ≤ sc) := by
    intro ls
    induction ls with
    | nil =>
      intro init hinit _; simp only [StepM.foldlM_nil, StepM.tick_val]
      exact ⟨hinit, fun sc₀ pth₀ h => ⟨sc₀, pth₀, h, le_rfl⟩, fun _ h => absurd h List.not_mem_nil⟩
    | cons e rest ih =>
      intro init hinit hsub
      have he_mem := hsub e List.mem_cons_self
      have hrest_sub : ∀ x ∈ rest, x ∈ layer := fun x hx => hsub x (List.mem_cons_of_mem e hx)
      have hmid_val : ∀ sc pth, (fn init e).val = some (sc, pth) → (target, sc, pth) ∈ layer := by
        intro sc pth hv; dsimp only [fn] at hv
        by_cases heq : e.1 = target
        · rw [ite_eq_left heq] at hv
          cases hinit_eq : init with
          | none =>
            rw [hinit_eq] at hv; simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hv
            rcases e with ⟨c, sc', pth'⟩; dsimp only at heq hv
            subst heq; rw [← hv.1, ← hv.2]; exact he_mem
          | some q =>
            rw [hinit_eq] at hv; rcases q with ⟨sc0, pth0⟩; dsimp only at hv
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
        intro sc₀ pth₀ hinit_eq; dsimp only [fn]
        by_cases heq : e.1 = target
        · rw [ite_eq_left heq, hinit_eq]; dsimp only
          by_cases hlt : sc₀ < e.2.1
          · rw [ite_eq_left hlt]; exact ⟨_, _, rfl, hlt.le⟩
          · rw [ite_eq_right hlt]; exact ⟨sc₀, pth₀, rfl, le_rfl⟩
        · rw [ite_eq_right heq, hinit_eq]; exact ⟨sc₀, pth₀, rfl, le_rfl⟩
      have hmid_e : e.1 = target → ∃ sc pth, (fn init e).val = some (sc, pth) ∧ e.2.1 ≤ sc := by
        intro heq; dsimp only [fn]; rw [ite_eq_left heq]
        cases init with
        | none => exact ⟨_, _, rfl, le_rfl⟩
        | some q =>
          rcases q with ⟨sc0, pth0⟩; dsimp only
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
  exact ⟨by simpa [pickBestKary, fn, mul_comm] using hsteps, hv, hopt⟩

private theorem karyLayerStep_spec {d : ℕ} {valOf : Fin d → ℝ} (hval_nn : ∀ t, 0 ≤ valOf t)
    (ηi : ℝ) (verts : List (Fin d → ℕ)) (r : ℕ)
    (prev : List ((Fin d → ℕ) × ℝ × List (Fin d → ℕ)))
    (hprev_valid : ∀ e ∈ prev,
      e.2.2.length = r + 1 ∧ e.2.2.head? = some e.1 ∧
      e.2.2.getLast? = some (fun _ => 0) ∧ 0 ≤ e.2.1) :
    let res := karyLayerStep valOf ηi verts prev
    res.val.length ≤ verts.length ∧
    res.steps ≤ verts.length * (prev.length * (d + 3) + 3) + 1 ∧
    (∀ e ∈ res.val,
      e.2.2.length = r + 2 ∧ e.2.2.head? = some e.1 ∧
      e.2.2.getLast? = some (fun _ => 0) ∧ 0 ≤ e.2.1 ∧
      (∃ ep ∈ prev, (∀ t, ep.1 t ≤ e.1 t) ∧ e.2.2 = e.1 :: ep.2.2 ∧
        e.2.1 = ep.2.1 * (karyDiffVal valOf ep.1 e.1) ^ ηi)) ∧
    (∀ v' ∈ verts, ∀ ep ∈ prev, (∀ t, ep.1 t ≤ v' t) →
      ∃ e ∈ res.val, e.1 = v' ∧ ep.2.1 * (karyDiffVal valOf ep.1 v') ^ ηi ≤ e.2.1) := by
  let stepCost := d + 2
  let innerFn (v' : Fin d → ℕ) : Option (ℝ × List (Fin d → ℕ)) →
      ((Fin d → ℕ) × ℝ × List (Fin d → ℕ)) → StepM (Option (ℝ × List (Fin d → ℕ))) :=
    fun cur entry =>
      if ∀ t : Fin d, entry.1 t ≤ v' t then
        let candScore := entry.2.1 * (karyDiffVal valOf entry.1 v') ^ ηi
        let candPath := v' :: entry.2.2
        match cur with
        | none => StepM.tick stepCost (some (candScore, candPath))
        | some (curScore, curPath) =>
          if curScore < candScore then StepM.tick stepCost (some (candScore, candPath))
          else StepM.tick stepCost (some (curScore, curPath))
      else StepM.tick stepCost cur
  have hinner : ∀ (v' : Fin d → ℕ) (ls : List ((Fin d → ℕ) × ℝ × List (Fin d → ℕ)))
      (init : Option (ℝ × List (Fin d → ℕ))),
      (∀ sc pth, init = some (sc, pth) →
        ∃ ep ∈ prev, (∀ t, ep.1 t ≤ v' t) ∧ pth = v' :: ep.2.2 ∧
          sc = ep.2.1 * (karyDiffVal valOf ep.1 v') ^ ηi) →
      (∀ ep ∈ ls, ep ∈ prev) →
      let res := StepM.foldlM (innerFn v') init ls
      res.steps ≤ ls.length * (stepCost + 1) + 1 ∧
      (∀ sc pth, res.val = some (sc, pth) →
        ∃ ep ∈ prev, (∀ t, ep.1 t ≤ v' t) ∧ pth = v' :: ep.2.2 ∧
          sc = ep.2.1 * (karyDiffVal valOf ep.1 v') ^ ηi) ∧
      (∀ sc₀ pth₀, init = some (sc₀, pth₀) → ∃ sc pth, res.val = some (sc, pth) ∧ sc₀ ≤ sc) ∧
      (∀ ep ∈ ls, (∀ t, ep.1 t ≤ v' t) →
        ∃ sc pth, res.val = some (sc, pth) ∧ ep.2.1 * (karyDiffVal valOf ep.1 v') ^ ηi ≤ sc) := by
    intro v' ls
    induction ls with
    | nil =>
      intro init hinit _
      simp only [StepM.foldlM_nil, StepM.tick_val, StepM.tick_steps, List.length_nil]
      exact ⟨by omega, hinit, fun sc₀ pth₀ h => ⟨sc₀, pth₀, h, le_rfl⟩,
        fun _ h => absurd h List.not_mem_nil⟩
    | cons ep rest ih =>
      intro init hinit hsub
      have hep_prev := hsub ep List.mem_cons_self
      have hrest_sub : ∀ e ∈ rest, e ∈ prev := fun e he => hsub e (List.mem_cons_of_mem ep he)
      have hstep_cost : ∀ cur e, (innerFn v' cur e).steps ≤ stepCost := by
        intro cur e; dsimp only [innerFn]
        split_ifs
        · cases cur with
          | none => simp
          | some q => rcases q with ⟨sc, pth⟩; dsimp only; split_ifs <;> simp
        · simp
      have hmid_val : ∀ sc pth, (innerFn v' init ep).val = some (sc, pth) →
          ∃ ep' ∈ prev, (∀ t, ep'.1 t ≤ v' t) ∧ pth = v' :: ep'.2.2 ∧
            sc = ep'.2.1 * (karyDiffVal valOf ep'.1 v') ^ ηi := by
        intro sc pth hval; dsimp only [innerFn] at hval
        by_cases hle : ∀ t : Fin d, ep.1 t ≤ v' t
        · rw [ite_eq_left hle] at hval
          cases hinit_eq : init with
          | none =>
            rw [hinit_eq] at hval
            simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hval
            exact ⟨ep, hep_prev, hle, hval.2.symm, hval.1.symm⟩
          | some q =>
            rw [hinit_eq] at hval; rcases q with ⟨sc0, pth0⟩; dsimp only at hval
            by_cases hlt : sc0 < ep.2.1 * (karyDiffVal valOf ep.1 v') ^ ηi
            · rw [ite_eq_left hlt] at hval
              simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hval
              exact ⟨ep, hep_prev, hle, hval.2.symm, hval.1.symm⟩
            · rw [ite_eq_right hlt] at hval
              simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hval
              obtain ⟨rfl, rfl⟩ := hval; exact hinit sc0 pth0 hinit_eq
        · rw [ite_eq_right hle] at hval; exact hinit sc pth hval
      have hmid_init : ∀ sc₀ pth₀, init = some (sc₀, pth₀) →
          ∃ sc pth, (innerFn v' init ep).val = some (sc, pth) ∧ sc₀ ≤ sc := by
        intro sc₀ pth₀ hinit_eq; dsimp only [innerFn]
        by_cases hle : ∀ t : Fin d, ep.1 t ≤ v' t
        · rw [ite_eq_left hle, hinit_eq]; dsimp only
          by_cases hlt : sc₀ < ep.2.1 * (karyDiffVal valOf ep.1 v') ^ ηi
          · rw [ite_eq_left hlt]; exact ⟨_, _, rfl, hlt.le⟩
          · rw [ite_eq_right hlt]; exact ⟨sc₀, pth₀, rfl, le_rfl⟩
        · rw [ite_eq_right hle, hinit_eq]; exact ⟨sc₀, pth₀, rfl, le_rfl⟩
      have hmid_ep : (∀ t, ep.1 t ≤ v' t) → ∃ sc pth, (innerFn v' init ep).val = some (sc, pth) ∧
          ep.2.1 * (karyDiffVal valOf ep.1 v') ^ ηi ≤ sc := by
        intro hle; dsimp only [innerFn]; rw [ite_eq_left hle]
        cases init with
        | none => exact ⟨_, _, rfl, le_rfl⟩
        | some q =>
          rcases q with ⟨sc0, pth0⟩; dsimp only
          by_cases hlt : sc0 < ep.2.1 * (karyDiffVal valOf ep.1 v') ^ ηi
          · rw [ite_eq_left hlt]; exact ⟨_, _, rfl, le_rfl⟩
          · rw [ite_eq_right hlt]; exact ⟨sc0, pth0, rfl, not_lt.mp hlt⟩
      obtain ⟨hrest_steps, hrest_val, hrest_init, hrest_ep⟩ :=
        ih (innerFn v' init ep).val hmid_val hrest_sub
      simp only [StepM.foldlM_cons, List.length_cons]
      refine ⟨?_, hrest_val, ?_, ?_⟩
      · have := hstep_cost init ep
        have : (rest.length + 1) * (stepCost + 1) =
            rest.length * (stepCost + 1) + (stepCost + 1) := by ring
        omega
      · intro sc₀ pth₀ h0
        obtain ⟨sc1, pth1, h1, hle1⟩ := hmid_init sc₀ pth₀ h0
        obtain ⟨sc2, pth2, h2, hle2⟩ := hrest_init sc1 pth1 h1
        exact ⟨sc2, pth2, h2, hle1.trans hle2⟩
      · intro e he hle
        rcases List.mem_cons.mp he with rfl | herest
        · obtain ⟨sc1, pth1, h1, hle1⟩ := hmid_ep hle
          obtain ⟨sc2, pth2, h2, hle2⟩ := hrest_init sc1 pth1 h1
          exact ⟨sc2, pth2, h2, hle1.trans hle2⟩
        · exact hrest_ep e herest hle
  let outerFn : List ((Fin d → ℕ) × ℝ × List (Fin d → ℕ)) → (Fin d → ℕ) →
      StepM (List ((Fin d → ℕ) × ℝ × List (Fin d → ℕ))) := fun acc v' =>
    let best := StepM.foldlM (innerFn v') none prev
    match best.val with
    | none => ⟨acc, best.steps + 1⟩
    | some (sc, pth) => ⟨(v', sc, pth) :: acc, best.steps + 1⟩
  have houter_steps : ∀ acc v', (outerFn acc v').steps ≤ prev.length * (d + 3) + 2 := by
    intro acc v'
    have h1 : (StepM.foldlM (innerFn v') none prev).steps ≤ prev.length * (d + 3) + 1 :=
      (hinner v' prev none (fun _ _ h => by cases h) (fun _ h => h)).1
    dsimp only [outerFn]
    cases (StepM.foldlM (innerFn v') none prev).val <;> dsimp only <;> omega
  have houter_inv : ∀ (vs : List (Fin d → ℕ))
      (acc : List ((Fin d → ℕ) × ℝ × List (Fin d → ℕ))),
      (∀ e ∈ acc,
        e.2.2.length = r + 2 ∧ e.2.2.head? = some e.1 ∧
        e.2.2.getLast? = some (fun _ => 0) ∧ 0 ≤ e.2.1 ∧
        (∃ ep ∈ prev, (∀ t, ep.1 t ≤ e.1 t) ∧ e.2.2 = e.1 :: ep.2.2 ∧
          e.2.1 = ep.2.1 * (karyDiffVal valOf ep.1 e.1) ^ ηi)) →
      let out := (StepM.foldlM outerFn acc vs).val
      out.length ≤ acc.length + vs.length ∧
      (∀ e ∈ acc, e ∈ out) ∧
      (∀ e ∈ out,
        e.2.2.length = r + 2 ∧ e.2.2.head? = some e.1 ∧
        e.2.2.getLast? = some (fun _ => 0) ∧ 0 ≤ e.2.1 ∧
        (∃ ep ∈ prev, (∀ t, ep.1 t ≤ e.1 t) ∧ e.2.2 = e.1 :: ep.2.2 ∧
          e.2.1 = ep.2.1 * (karyDiffVal valOf ep.1 e.1) ^ ηi)) ∧
      (∀ v' ∈ vs, ∀ ep ∈ prev, (∀ t, ep.1 t ≤ v' t) →
        ∃ e ∈ out, e.1 = v' ∧ ep.2.1 * (karyDiffVal valOf ep.1 v') ^ ηi ≤ e.2.1) := by
    intro vs
    induction vs with
    | nil =>
      intro acc hacc; simp only [StepM.foldlM_nil, StepM.tick_val, List.length_nil]
      exact ⟨by omega, fun _ h => h, hacc, fun _ h => absurd h List.not_mem_nil⟩
    | cons v' rest ih =>
      intro acc hacc
      have hi := hinner v' prev none (fun _ _ h => by cases h) (fun _ h => h)
      have hacc1_len : (outerFn acc v').val.length ≤ acc.length + 1 := by
        dsimp only [outerFn]; cases (StepM.foldlM (innerFn v') none prev).val <;> simp
      have hacc1_sub : ∀ e ∈ acc, e ∈ (outerFn acc v').val := by
        intro e he; dsimp only [outerFn]
        cases (StepM.foldlM (innerFn v') none prev).val
        · exact he
        · exact List.mem_cons_of_mem _ he
      have hacc1_ok : ∀ e ∈ (outerFn acc v').val,
          e.2.2.length = r + 2 ∧ e.2.2.head? = some e.1 ∧
          e.2.2.getLast? = some (fun _ => 0) ∧ 0 ≤ e.2.1 ∧
          (∃ ep ∈ prev, (∀ t, ep.1 t ≤ e.1 t) ∧ e.2.2 = e.1 :: ep.2.2 ∧
            e.2.1 = ep.2.1 * (karyDiffVal valOf ep.1 e.1) ^ ηi) := by
        intro e he; dsimp only [outerFn] at he
        cases hbv : (StepM.foldlM (innerFn v') none prev).val with
        | none => rw [hbv] at he; exact hacc e he
        | some q =>
          rw [hbv] at he; rcases q with ⟨sc, pth⟩
          rcases List.mem_cons.mp he with rfl | he_acc
          · obtain ⟨ep, hep_prev, hle, rfl, rfl⟩ := hi.2.1 sc pth hbv
            obtain ⟨hep_len, _, hep_last, hep_nn⟩ := hprev_valid ep hep_prev
            have hdv_nn : 0 ≤ karyDiffVal valOf ep.1 v' :=
              Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (hval_nn t)
            refine ⟨by simp [hep_len], rfl, ?_,
              mul_nonneg hep_nn (Real.rpow_nonneg hdv_nn _), ⟨ep, hep_prev, hle, rfl, rfl⟩⟩
            rw [List.getLast?_cons, hep_last]; rfl
          · exact hacc e he_acc
      obtain ⟨hlen, hsub_out, hok_out, hopt_rest⟩ := ih (outerFn acc v').val hacc1_ok
      simp only [StepM.foldlM_cons, List.length_cons]
      refine ⟨by omega, fun e he => hsub_out e (hacc1_sub e he), hok_out, fun v hv ep hep hle => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv_rest
      · obtain ⟨sc, pth, hbv, hsc⟩ := hi.2.2.2 ep hep hle
        have hmem1 : (v, sc, pth) ∈ (outerFn acc v).val := by
          dsimp only [outerFn]; rw [hbv]; exact List.mem_cons_self
        exact ⟨(v, sc, pth), hsub_out _ hmem1, rfl, hsc⟩
      · exact hopt_rest v hv_rest ep hep hle
  obtain ⟨hlen, _, hok, hopt⟩ := houter_inv verts [] (fun _ h => absurd h List.not_mem_nil)
  have hsteps := StepM.foldlM_steps_le outerFn (prev.length * (d + 3) + 2) houter_steps [] verts
  change (StepM.foldlM outerFn [] verts).val.length ≤ verts.length ∧
    (StepM.foldlM outerFn [] verts).steps ≤ verts.length * (prev.length * (d + 3) + 3) + 1 ∧ _ ∧ _
  exact ⟨by simpa using hlen, hsteps, hok, hopt⟩

/-- Build a `BundleAllocation` by slicing each value-type bucket along a monotone count path. -/
private noncomputable def karyAllocFromPath {n m d : ℕ} (u : Fin m → ℝ)
    (valOf : Fin d → ℝ) (hvalOf_inj : ∀ a b : Fin d, valOf a = valOf b → a = b)
    (bucketList : Fin d → List (Fin m))
    (hbucket_mem : ∀ t g, g ∈ bucketList t → u g = valOf t)
    (hbucket_nd : ∀ t, (bucketList t).Nodup)
    (pathFn : Fin (n + 1) → Fin d → ℕ)
    (hok : ∀ t : Fin d, pathFn 0 t = 0 ∧ pathFn (Fin.last n) t = (bucketList t).length ∧
      ∀ i : Fin n, pathFn i.castSucc t ≤ pathFn i.succ t) :
    BundleAllocation n m where
  bundle i :=
    (Finset.univ : Finset (Fin d)).biUnion fun t =>
      (((bucketList t).drop (pathFn i.castSucc t)).take
        (pathFn i.succ t - pathFn i.castSucc t)).toFinset
  pairwiseDisjoint := by
    intro a b hab
    refine Finset.disjoint_left.mpr fun g hga hgb => ?_
    obtain ⟨ta, _, hta⟩ := Finset.mem_biUnion.mp hga
    obtain ⟨tb, _, htb⟩ := Finset.mem_biUnion.mp hgb
    have hga_mem : g ∈ bucketList ta :=
      List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hta))
    have hgb_mem : g ∈ bucketList tb :=
      List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp htb))
    have htab : ta = tb :=
      hvalOf_inj ta tb ((hbucket_mem ta g hga_mem).symm.trans (hbucket_mem tb g hgb_mem))
    subst htab
    obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hta)
    obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp htb)
    rw [List.getElem_take, List.getElem_drop] at hia_eq hib_eq
    have hlen_ta := List.length_take_le (pathFn a.succ ta - pathFn a.castSucc ta)
      ((bucketList ta).drop (pathFn a.castSucc ta))
    have hlen_tb := List.length_take_le (pathFn b.succ ta - pathFn b.castSucc ta)
      ((bucketList ta).drop (pathFn b.castSucc ta))
    have hpos_eq : pathFn a.castSucc ta + ia = pathFn b.castSucc ta + ib :=
      (List.Nodup.getElem_inj_iff (hbucket_nd ta)).mp (hia_eq.trans hib_eq.symm)
    have hmono_p : ∀ r₁ r₂ : Fin (n + 1), r₁ ≤ r₂ → pathFn r₁ ta ≤ pathFn r₂ ta := by
      intro r₁ r₂ hr
      have hstep : ∀ (y : ℕ) (hy : y ≤ n) (x : ℕ) (hxy : x ≤ y),
          pathFn ⟨x, by omega⟩ ta ≤ pathFn ⟨y, by omega⟩ ta := by
        intro y
        induction y with
        | zero =>
          intro _ x hxy
          have hx0 : x = 0 := Nat.le_zero.mp hxy
          subst hx0; exact le_rfl
        | succ y ih =>
          intro hy x hxy
          rcases Nat.eq_or_lt_of_le hxy with rfl | hlt
          · exact le_rfl
          · exact (ih (by omega) x (by omega)).trans ((hok ta).2.2 ⟨y, by omega⟩)
      exact hstep r₂.val (Nat.le_of_lt_succ r₂.isLt) r₁.val hr
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle := hmono_p a.succ b.castSucc (by change a.val + 1 ≤ b.val; exact hlt)
      omega
    · have hle := hmono_p b.succ a.castSucc (by change b.val + 1 ≤ a.val; exact hgt)
      omega

/-- **Algorithm for Theorem 3** (`thm:mnwkary`, `main.tex:382-385`): Exact polynomial-time
dynamic programming algorithm for identical `k`-ary valuations. -/
noncomputable def karySolve {n m : ℕ} (I : WeightedInstance n m) (hn : 0 < n) :
    StepM (BundleAllocation n m) :=
  let u : Fin m → ℝ := fun j => I.singleVal ⟨0, hn⟩ j
  let vals : List ℝ := ((List.finRange m).map u).dedup
  let d := vals.length
  let valOf : Fin d → ℝ := fun t => vals[t.val]'t.isLt
  let bucketList : Fin d → List (Fin m) := fun t =>
    (List.finRange m).filter fun j =>
      have := Classical.dec (u j = valOf t)
      decide (u j = valOf t)
  let totalCounts : Fin d → ℕ := fun t => (bucketList t).length
  let enumRes := enumBoundedVecs d totalCounts
  let verts := enumRes.val
  let dpRes := karyDP valOf I.η verts n le_rfl
  let picked := pickBestKary totalCounts dpRes.val
  let pathFn : Fin (n + 1) → (Fin d → ℕ) :=
    match picked.val with
    | some (_, revP) =>
      let fwd := revP.reverse
      fun r => fwd.getD r.val (fun _ => 0)
    | none => fun _ => fun _ => 0
  -- Recover the exact allocation by slicing each type's bucket list along `pathFn`.
  let alloc : BundleAllocation n m :=
    if hok : (∀ t : Fin d, pathFn 0 t = 0 ∧ pathFn (Fin.last n) t = totalCounts t ∧
        ∀ i : Fin n, pathFn i.castSucc t ≤ pathFn i.succ t) then
      karyAllocFromPath u valOf
        (fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_dedup _)).mp hab))
        bucketList
        (fun t g hg => by
          simp only [bucketList, List.mem_filter, decide_eq_true_eq] at hg; exact hg.2)
        (fun t => (List.nodup_finRange m).filter _)
        pathFn hok
    else
      BundleAllocation.ofAssignment fun _ => ⟨0, hn⟩
  ⟨alloc, enumRes.steps + dpRes.steps + picked.steps + m * m + n * m + d * m + 3⟩

/-- **Theorem 3** (`thm:mnwkary`, `main.tex:383`): For asymmetric agents with identical, `k`-ary
valuations (`0 < n`), `karySolve` computes an exact Maximum Nash Welfare allocation in
`poly(n, (m + 1)^k)` operations (polynomial time for constant `k`). -/
theorem theorem_mnw_kary {n m k : ℕ} (I : WeightedInstance n m) (hn : 0 < n)
    (hid : I.IsIdentical) (hkary : I.IsKAry k) :
    let res := karySolve I hn
    I.IsMNW res.val ∧
    res.steps ≤
      4 * (k + 1) * (m + 1) ^ k +
      (n + 1) * ((k + 7) * (m + 1) ^ (2 * k) + 8) +
      m * m + n * m + k * m + 3 := by
  classical
  intro res
  obtain ⟨hadd, hcard_k⟩ := hkary
  let u : Fin m → ℝ := fun j => I.singleVal ⟨0, hn⟩ j
  have hu_nn : ∀ j : Fin m, 0 ≤ u j := fun j => I.singleVal_nonneg ⟨0, hn⟩ j
  have hval_eq : ∀ (i : Fin n) (S : Finset (Fin m)), I.val.val i S = ∑ j ∈ S, u j := fun i S => by
    rw [hid i ⟨0, hn⟩ S, hadd ⟨0, hn⟩ S]
  let vals : List ℝ := ((List.finRange m).map u).dedup
  let d := vals.length
  have hd_le_k : d ≤ k := by
    have hnd : vals.Nodup := List.nodup_dedup _
    have htoF : vals.toFinset = Finset.univ.image u := by
      ext r; simp [vals]
    have hcard : d = (Finset.univ.image u).card := by
      rw [← htoF, List.toFinset_card_of_nodup hnd]
    rw [hcard]; exact hcard_k ⟨0, hn⟩
  let valOf : Fin d → ℝ := fun t => vals[t.val]'t.isLt
  have hvalOf_nn : ∀ t : Fin d, 0 ≤ valOf t := fun t => by
    have hmem : valOf t ∈ vals := List.getElem_mem _
    simp only [vals, List.mem_dedup, List.mem_map, List.mem_finRange, true_and] at hmem
    obtain ⟨j, hju⟩ := hmem
    rw [← hju]; exact hu_nn j
  let bucketList : Fin d → List (Fin m) := fun t =>
    (List.finRange m).filter fun j =>
      have := Classical.dec (u j = valOf t)
      decide (u j = valOf t)
  let totalCounts : Fin d → ℕ := fun t => (bucketList t).length
  have htc_le : ∀ t : Fin d, totalCounts t ≤ m := fun t =>
    (List.length_filter_le _ _).trans (by simp)
  let enumRes := enumBoundedVecs d totalCounts
  let verts := enumRes.val
  set P := (m + 1) ^ k
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hP2 : P ≤ P * P := Nat.le_mul_of_pos_right P hP1
  have hPsq : P * P = (m + 1) ^ (2 * k) := by simp only [P, two_mul, pow_add]
  have hverts_len : verts.length ≤ P := by
    have h1 : verts.length = ∏ t : Fin d, (totalCounts t + 1) :=
      length_enumBoundedVecs d totalCounts
    rw [h1]
    calc ∏ t : Fin d, (totalCounts t + 1)
        ≤ ∏ _t : Fin d, (m + 1) := Finset.prod_le_prod fun t _ => Nat.add_le_add_right (htc_le t) 1
      _ = (m + 1) ^ d := by simp
      _ ≤ (m + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos m) hd_le_k
  have henum_steps : enumRes.steps ≤ 4 * (k + 1) * (m + 1) ^ k := by
    have h1 := steps_enumBoundedVecs_le m d totalCounts htc_le
    have hpow : (m + 1) ^ d ≤ (m + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos m) hd_le_k
    have hmul : 4 * (d + 1) * (m + 1) ^ d ≤ 4 * (k + 1) * (m + 1) ^ k :=
      Nat.mul_le_mul (by omega) hpow
    exact h1.trans hmul
  -- Every complete allocation `y` induces a count-vector path `p_y` with exact edge values.
  let allocPath (y : BundleAllocation n m) (r : Fin (n + 1)) (t : Fin d) : ℕ :=
    ((prefixGoods y r.val).filter fun j => u j = valOf t).card
  have hallocPath_spec : ∀ y : BundleAllocation n m, y.IsComplete →
      (∀ t, allocPath y 0 t = 0) ∧
      (∀ t, allocPath y (Fin.last n) t = totalCounts t) ∧
      (∀ r t, allocPath y r t ≤ totalCounts t) ∧
      (∀ (i : Fin n) (t : Fin d), allocPath y i.castSucc t ≤ allocPath y i.succ t) ∧
      (∀ i : Fin n, karyDiffVal valOf (allocPath y i.castSucc) (allocPath y i.succ) =
        I.val.val i (y.bundle i)) := by
    intro y hy
    have hbucket_card : ∀ t : Fin d, totalCounts t =
        (Finset.univ.filter fun j : Fin m => u j = valOf t).card := fun t => by
      have hnd : (bucketList t).Nodup := (List.nodup_finRange m).filter _
      dsimp only [totalCounts]
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext j
      simp [bucketList, decide_eq_true_eq]
    have hsub_tot : ∀ r t, allocPath y r t ≤ totalCounts t := fun r t => by
      rw [hbucket_card t]
      exact Finset.card_le_card fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
    refine ⟨fun t => by simp [allocPath, prefixGoods_zero],
      fun t => by simp [allocPath, prefixGoods_all hy, hbucket_card t],
      hsub_tot, fun i t => Finset.card_le_card (fun j hj => by
        simp only [Finset.mem_filter] at hj ⊢
        simp only [Fin.val_castSucc, Fin.val_succ] at hj ⊢
        exact ⟨by rw [prefixGoods_succ]; exact Finset.mem_union_left _ hj.1, hj.2⟩),
      fun i => ?_⟩
    -- Show `karyDiffVal = I.val.val i (y.bundle i)`.
    have hdiff_card : ∀ t : Fin d,
        allocPath y i.succ t - allocPath y i.castSucc t =
        ((y.bundle i).filter fun j => u j = valOf t).card := fun t => by
      dsimp only [allocPath, Fin.val_castSucc, Fin.val_succ]
      rw [prefixGoods_succ, Finset.filter_union,
        Finset.card_union_of_disjoint
          ((disjoint_prefixGoods_bundle y i).mono (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))]
      omega
    unfold karyDiffVal
    simp_rw [hdiff_card]
    rw [hval_eq]
    -- Partition `y.bundle i` by `t : Fin d`.
    have hpart : y.bundle i = (Finset.univ : Finset (Fin d)).biUnion
        fun t => (y.bundle i).filter fun j => u j = valOf t := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · intro hj
        have hmem : u j ∈ vals := by
          simp only [vals, List.mem_dedup, List.mem_map, List.mem_finRange, true_and]
          exact ⟨j, rfl⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
        exact ⟨⟨idx, hidx_lt⟩, hj, hidx_eq.symm⟩
      · rintro ⟨_, hj, _⟩; exact hj
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d)))
        (fun t => (y.bundle i).filter fun j => u j = valOf t) := by
      intro t₁ _ t₂ _ hne
      refine Finset.disjoint_left.mpr fun j hj₁ hj₂ => ?_
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      exact hne (Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_dedup _)).mp (h1.symm.trans h2)))
    conv_rhs => rw [hpart, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hconst : ∀ j ∈ (y.bundle i).filter (fun j => u j = valOf t), u j = valOf t :=
      fun j hj => (Finset.mem_filter.mp hj).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- DP invariant by induction on `r ≤ n`.
  let revProd : (r : ℕ) → r ≤ n → List (Fin d → ℕ) → ℝ := fun r _ revP =>
    let fwd := revP.reverse
    ∏ i : Fin r, (karyDiffVal valOf (fwd.getD i.val (fun _ => 0))
      (fwd.getD (i.val + 1) (fun _ => 0))) ^ (I.η ⟨i.val, by omega⟩)
  have hlayer : ∀ (r : ℕ) (hr : r ≤ n),
      let dp := karyDP valOf I.η verts r hr
      dp.val.length ≤ P ∧
      dp.steps ≤ r * ((k + 6) * (P * P) + 2) + 1 ∧
      (∀ e ∈ dp.val,
        e.2.2.length = r + 1 ∧
        e.2.2.head? = some e.1 ∧
        e.2.2.getLast? = some (fun _ => 0) ∧
        0 ≤ e.2.1 ∧
        e.2.1 = revProd r hr e.2.2 ∧
        (∀ idx : ℕ, (hidx : idx + 1 < e.2.2.length) →
          ∀ t, (e.2.2[idx + 1]'hidx) t ≤ (e.2.2[idx]'(Nat.lt_of_succ_lt hidx)) t)) ∧
      (∀ y : BundleAllocation n m, y.IsComplete →
        ∃ e ∈ dp.val, e.1 = allocPath y ⟨r, by omega⟩ ∧
          (∏ i : Fin r, (I.val.val ⟨i.val, by omega⟩ (y.bundle ⟨i.val, by omega⟩)) ^
            (I.η ⟨i.val, by omega⟩)) ≤ e.2.1) := by
    intro r
    induction r with
    | zero =>
      intro hr
      simp only [karyDP, StepM.tick_val, StepM.tick_steps, List.length_singleton,
        List.mem_singleton]
      refine ⟨hP1, by omega, ?_, fun y hy => ⟨(fun _ => 0, 1, [fun _ => 0]), rfl, ?_, by simp⟩⟩
      · rintro e rfl
        refine ⟨rfl, rfl, rfl, zero_le_one, by simp [revProd], fun idx hidx => by simp at hidx⟩
      · ext t; exact ((hallocPath_spec y hy).1 t).symm
    | succ r ih =>
      intro hr
      have hr' : r ≤ n := Nat.le_of_succ_le hr
      obtain ⟨hlen_r, hsteps_r, hvalid_r, hopt_r⟩ := ih hr'
      set prev := karyDP valOf I.η verts r hr'
      have hstep := karyLayerStep_spec hvalOf_nn (I.η ⟨r, hr⟩) verts r prev.val
        (fun e he => let h := hvalid_r e he; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      obtain ⟨hlen_s, hsteps_s, hok_s, hopt_s⟩ := hstep
      unfold karyDP; dsimp only
      refine ⟨hlen_s.trans hverts_len, ?_, ?_, ?_⟩
      · have hcost : (karyLayerStep valOf (I.η ⟨r, hr⟩) verts prev.val).steps ≤
            (k + 6) * (P * P) + 1 := by
          have h1 : prev.val.length * (d + 3) + 3 ≤ P * (k + 3) + 3 * P := by
            have := Nat.mul_le_mul hlen_r (by omega : d + 3 ≤ k + 3)
            omega
          have h2 : verts.length * (prev.val.length * (d + 3) + 3) ≤ P * (P * (k + 3) + 3 * P) :=
            Nat.mul_le_mul hverts_len h1
          have h3 : P * (P * (k + 3) + 3 * P) = (k + 6) * (P * P) := by ring
          omega
        change prev.steps + (karyLayerStep valOf (I.η ⟨r, hr⟩) verts prev.val).steps + 1 ≤ _
        have hmul : (r + 1) * ((k + 6) * (P * P) + 2) =
            r * ((k + 6) * (P * P) + 2) + ((k + 6) * (P * P) + 2) := by ring
        omega
      · intro e he
        obtain ⟨hlen_e, hhead_e, hlast_e, hnn_e, ep, hep_prev, hle_ep, hpth_eq, hsc_eq⟩ :=
          hok_s e he
        have hep_v := hvalid_r ep hep_prev
        refine ⟨hlen_e, hhead_e, hlast_e, hnn_e, ?_, ?_⟩
        · rw [hsc_eq, hep_v.2.2.2.2.1]
          simp only [revProd, hpth_eq, List.reverse_cons, Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun i _ => ?_
            have hlt1 : i.val < ep.2.2.reverse.length := by
              rw [List.length_reverse, hep_v.1]; omega
            have hlt2 : i.val + 1 < ep.2.2.reverse.length := by
              rw [List.length_reverse, hep_v.1]; omega
            have hg1 : (ep.2.2.reverse ++ [e.1]).getD i.val (fun _ => 0) =
                ep.2.2.reverse.getD i.val (fun _ => 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1]
            have hg2 : (ep.2.2.reverse ++ [e.1]).getD (i.val + 1) (fun _ => 0) =
                ep.2.2.reverse.getD (i.val + 1) (fun _ => 0) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt2]
            simp only [Fin.val_castSucc]; rw [hg1, hg2]
          · have hlen_rev : ep.2.2.reverse.length = r + 1 := by
              rw [List.length_reverse, hep_v.1]
            have hg_r : (ep.2.2.reverse ++ [e.1]).getD r (fun _ => 0) = ep.1 := by
              have hlt : r < ep.2.2.reverse.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
              have hget : ep.2.2.reverse[r]? = ep.2.2.head? := by
                rw [List.getElem?_reverse (by omega)]
                have : ep.2.2.length - 1 - r = 0 := by omega
                rw [this, List.head?_eq_getElem?]
              rw [hget, hep_v.2.1]; rfl
            have hg_r1 : (ep.2.2.reverse ++ [e.1]).getD (r + 1) (fun _ => 0) = e.1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
              have : r + 1 - ep.2.2.reverse.length = 0 := by omega
              rw [this]; simp
            simp only [Fin.val_last]; rw [hg_r, hg_r1]
        · intro idx hidx t
          have hget : ∀ (l : List (Fin d → ℕ)) (hl : l = e.1 :: ep.2.2) (q : ℕ) (hq : q < l.length),
              l[q]'hq = (e.1 :: ep.2.2)[q]'(hl ▸ hq) := by
            rintro _ rfl q hq; rfl
          rw [hget e.2.2 hpth_eq (idx + 1) hidx, hget e.2.2 hpth_eq idx (by omega)]
          cases idx with
          | zero =>
            simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            have h0 : ep.2.2[0]'(by rw [hep_v.1]; omega) = ep.1 := by
              have h := hep_v.2.1
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [hep_v.1]; omega)] at h
              exact Option.some.inj h
            rw [h0]; exact hle_ep t
          | succ idx' =>
            simp only [List.getElem_cons_succ]
            exact hep_v.2.2.2.2.2 idx' (by rw [hpth_eq, List.length_cons] at hidx; omega) t
      · intro y hy
        obtain ⟨ep, hep_mem, hep_eq, hep_sc⟩ := hopt_r y hy
        have hys := hallocPath_spec y hy
        have hv'_mem : allocPath y ⟨r + 1, by omega⟩ ∈ verts :=
          (mem_enumBoundedVecs_iff totalCounts _).mpr (hys.2.2.1 ⟨r + 1, by omega⟩)
        have hle_y : ∀ t, ep.1 t ≤ allocPath y ⟨r + 1, by omega⟩ t := by
          rw [hep_eq]; exact hys.2.2.2.1 ⟨r, hr⟩
        obtain ⟨e, he_mem, he_eq, he_sc⟩ := hopt_s _ hv'_mem ep hep_mem hle_y
        refine ⟨e, he_mem, he_eq, ?_⟩
        rw [Fin.prod_univ_castSucc]
        have hval_r := hys.2.2.2.2 ⟨r, hr⟩
        have hmul := mul_le_mul_of_nonneg_right hep_sc
          (Real.rpow_nonneg (I.val_nonneg ⟨r, hr⟩ (y.bundle ⟨r, hr⟩)) (I.η ⟨r, hr⟩))
        rw [hep_eq] at he_sc
        change (∏ x : Fin r, I.val.val ⟨x.val, by omega⟩ (y.bundle ⟨x.val, by omega⟩) ^
            I.η ⟨x.val, by omega⟩) *
          (I.val.val ⟨r, hr⟩ (y.bundle ⟨r, hr⟩)) ^ (I.η ⟨r, hr⟩) ≤ e.2.1
        rw [← hval_r] at hmul ⊢
        exact hmul.trans he_sc
  -- Instantiate `hlayer` at `r = n` and pick any complete allocation `y₀` to witness non-emptiness.
  obtain ⟨hlen_n, hsteps_n, hvalid_n, hopt_n⟩ := hlayer n le_rfl
  set dpFinal := karyDP valOf I.η verts n le_rfl
  obtain ⟨hpick_steps, hpick_mem, hpick_opt⟩ := pickBestKary_spec totalCounts dpFinal.val
  let y₀ : BundleAllocation n m := BundleAllocation.ofAssignment fun _ => ⟨0, hn⟩
  obtain ⟨e₀, he₀_mem, he₀_eq, _⟩ := hopt_n y₀ (BundleAllocation.isComplete_ofAssignment _)
  have he₀_tc : e₀.1 = totalCounts := by
    ext t; rw [he₀_eq]
    exact (hallocPath_spec y₀ (BundleAllocation.isComplete_ofAssignment _)).2.1 t
  obtain ⟨bestSc, bestRev, hpick_eq, _⟩ := hpick_opt e₀ he₀_mem he₀_tc
  have hbest_in := hpick_mem bestSc bestRev hpick_eq
  obtain ⟨hrev_len, hrev_head, hrev_last, hrev_nn, hrev_prod, hrev_mono⟩ :=
    hvalid_n (totalCounts, bestSc, bestRev) hbest_in
  dsimp only at hrev_len hrev_head hrev_last hrev_nn hrev_prod hrev_mono
  have hfwd_len : bestRev.reverse.length = n + 1 := by rw [List.length_reverse, hrev_len]
  have hfwd_get : ∀ r : Fin (n + 1),
      bestRev.reverse.getD r.val (fun _ => 0) = bestRev.reverse[r.val]'(by omega) := fun r => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  let pathFn : Fin (n + 1) → (Fin d → ℕ) := fun r => bestRev.reverse.getD r.val (fun _ => 0)
  have hok : ∀ t : Fin d, pathFn 0 t = 0 ∧ pathFn (Fin.last n) t = totalCounts t ∧
      ∀ i : Fin n, pathFn i.castSucc t ≤ pathFn i.succ t := by
    intro t
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [pathFn]; simp only [Fin.val_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
      have hidx : bestRev.length - 1 - 0 = bestRev.length - 1 := by omega
      rw [hidx, ← List.getLast?_eq_getElem?, hrev_last]; rfl
    · dsimp only [pathFn]; simp only [Fin.val_last]
      rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
      have hidx : bestRev.length - 1 - n = 0 := by omega
      rw [hidx, ← List.head?_eq_getElem?, hrev_head]; rfl
    · intro i; dsimp only [pathFn]
      rw [hfwd_get i.castSucc, hfwd_get i.succ]
      simp only [Fin.val_castSucc, Fin.val_succ]; rw [List.getElem_reverse, List.getElem_reverse]
      have hidx_eq : bestRev.length - 1 - i.val = (bestRev.length - 1 - (i.val + 1)) + 1 := by omega
      have hlt : (bestRev.length - 1 - (i.val + 1)) + 1 < bestRev.length := by omega
      have hle := hrev_mono (bestRev.length - 1 - (i.val + 1)) hlt t
      convert hle using 2
  -- Show the recovered allocation is complete and achieves `bestSc`.
  dsimp only [res]; unfold karySolve; dsimp only
  change I.IsMNW (if hok' : _ then _ else _) ∧
    enumRes.steps + dpFinal.steps + (pickBestKary totalCounts dpFinal.val).steps +
      m * m + n * m + d * m + 3 ≤ _
  rw [hpick_eq]
  dsimp only
  rw [dite_eq_left hok]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- Completeness: every good `g` lies in some `bucketList t`, partitioned along `pathFn`.
    intro g
    have hg_vals : u g ∈ vals := by
      simp only [vals, List.mem_dedup, List.mem_map, List.mem_finRange, true_and]
      exact ⟨g, rfl⟩
    obtain ⟨tIdx, htIdx_lt, htIdx_eq⟩ := List.getElem_of_mem hg_vals
    let t : Fin d := ⟨tIdx, htIdx_lt⟩
    have hg_mem : g ∈ bucketList t := by
      simp only [bucketList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact htIdx_eq.symm
    obtain ⟨pos, hpos_lt, hpos_eq⟩ := List.getElem_of_mem hg_mem
    -- Find the unique agent `i` with `pathFn i.castSucc t ≤ pos < pathFn i.succ t`.
    have hex_i : ∀ (r : ℕ) (hr : r ≤ n), pos < pathFn ⟨r, by omega⟩ t →
        ∃ i : Fin n, pathFn i.castSucc t ≤ pos ∧ pos < pathFn i.succ t := by
      intro r
      induction r with
      | zero => intro _ hlt; have h0 := (hok t).1; change pathFn ⟨0, _⟩ t = 0 at h0; omega
      | succ r ih =>
        intro hr hlt
        by_cases hlt' : pos < pathFn ⟨r, by omega⟩ t
        · exact ih (by omega) hlt'
        · exact ⟨⟨r, hr⟩, by change pathFn ⟨r, by omega⟩ t ≤ pos; omega, hlt⟩
    have hpos_end : pos < pathFn (Fin.last n) t := by rw [(hok t).2.1]; exact hpos_lt
    obtain ⟨i, hi_lo, hi_hi⟩ := hex_i n le_rfl hpos_end
    refine ⟨i, Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, List.mem_toFinset.mpr ?_⟩⟩
    have hidx_slice : pos - pathFn i.castSucc t <
        (((bucketList t).drop (pathFn i.castSucc t)).take
          (pathFn i.succ t - pathFn i.castSucc t)).length := by
      rw [List.length_take, List.length_drop]; omega
    have hget : (((bucketList t).drop (pathFn i.castSucc t)).take
        (pathFn i.succ t - pathFn i.castSucc t))[pos - pathFn i.castSucc t]'hidx_slice = g := by
      rw [List.getElem_take, List.getElem_drop]
      have : pathFn i.castSucc t + (pos - pathFn i.castSucc t) = pos := by omega
      convert hpos_eq using 2
    rw [← hget]; exact List.getElem_mem _
  · -- Optimality: for every complete `y`, `I.nashWelfare y ≤ I.nashWelfare alloc`.
    intro y hy
    obtain ⟨ey, hey_mem, hey_eq, hey_sc⟩ := hopt_n y hy
    have hey_tc : ey.1 = totalCounts := by
      ext t; rw [hey_eq]; exact (hallocPath_spec y hy).2.1 t
    obtain ⟨sc', pth', hpk', hge_ey⟩ := hpick_opt ey hey_mem hey_tc
    rw [hpick_eq] at hpk'; simp only [Option.some.injEq, Prod.mk.injEq] at hpk'
    have hbest_ge_y : ey.2.1 ≤ bestSc := hpk'.1 ▸ hge_ey
    -- Show each agent `i`'s utility equals `karyDiffVal valOf (pathFn i.castSucc) (pathFn i.succ)`.
    have halloc_val : ∀ i : Fin n,
        I.val.val i ((Finset.univ : Finset (Fin d)).biUnion fun t =>
          (((bucketList t).drop (pathFn i.castSucc t)).take
            (pathFn i.succ t - pathFn i.castSucc t)).toFinset) =
        karyDiffVal valOf (pathFn i.castSucc) (pathFn i.succ) := by
      intro i
      rw [hval_eq]
      have hdisj_t : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d)))
          (fun t => (((bucketList t).drop (pathFn i.castSucc t)).take
            (pathFn i.succ t - pathFn i.castSucc t)).toFinset) := by
        intro t₁ _ t₂ _ hne
        refine Finset.disjoint_left.mpr fun g hg₁ hg₂ => ?_
        have h1 := List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hg₁))
        have h2 := List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hg₂))
        simp only [bucketList, List.mem_filter, decide_eq_true_eq] at h1 h2
        exact hne (Fin.ext ((List.Nodup.getElem_inj_iff (List.nodup_dedup _)).mp
          (h1.2.symm.trans h2.2)))
      rw [Finset.sum_biUnion hdisj_t]
      unfold karyDiffVal
      refine Finset.sum_congr rfl fun t _ => ?_
      have hconst : ∀ g ∈ (((bucketList t).drop (pathFn i.castSucc t)).take
          (pathFn i.succ t - pathFn i.castSucc t)).toFinset, u g = valOf t := fun g hg => by
        have hm := List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_toFinset.mp hg))
        simp only [bucketList, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2
      have hnd_s : (((bucketList t).drop (pathFn i.castSucc t)).take
          (pathFn i.succ t - pathFn i.castSucc t)).Nodup :=
        (((List.nodup_finRange m).filter _).drop).take
      have hle_tc : pathFn i.succ t ≤ totalCounts t := by
        have hstep : ∀ (y : ℕ) (hy : y ≤ n) (x : ℕ) (hxy : x ≤ y),
            pathFn ⟨x, by omega⟩ t ≤ pathFn ⟨y, by omega⟩ t := by
          intro y
          induction y with
          | zero =>
            intro _ x hxy
            have hx0 : x = 0 := Nat.le_zero.mp hxy
            subst hx0; exact le_rfl
          | succ y ih =>
            intro hy x hxy
            rcases Nat.eq_or_lt_of_le hxy with rfl | hlt
            · exact le_rfl
            · exact (ih (by omega) x (by omega)).trans ((hok t).2.2 ⟨y, by omega⟩)
        have := hstep n le_rfl (i.val + 1) (by omega)
        rw [← (hok t).2.1]; exact this
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        List.toFinset_card_of_nodup hnd_s, List.length_take, List.length_drop]
      congr 1
      have : min (pathFn i.succ t - pathFn i.castSucc t)
          ((bucketList t).length - pathFn i.castSucc t) =
          pathFn i.succ t - pathFn i.castSucc t := Nat.min_eq_left (by
        change pathFn i.succ t - pathFn i.castSucc t ≤ totalCounts t - pathFn i.castSucc t; omega)
      rw [this]
    rw [I.nashWelfare_eq_of_pos hn, I.nashWelfare_eq_of_pos hn]
    have htw_pos := I.totalWeight_pos hn
    apply Real.rpow_le_rpow
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (I.val_nonneg i _) _) _ (by positivity)
    have hprod_alloc : (∏ i : Fin n, (I.val.val i ((Finset.univ : Finset (Fin d)).biUnion fun t =>
          (((bucketList t).drop (pathFn i.castSucc t)).take
            (pathFn i.succ t - pathFn i.castSucc t)).toFinset)) ^ (I.η i)) = bestSc := by
      simp_rw [halloc_val]
      rw [hrev_prod]; dsimp only [revProd, pathFn]; rfl
    change ∏ i : Fin n, (I.val.val i (y.bundle i)) ^ (I.η i) ≤
      ∏ i : Fin n, (I.val.val i ((Finset.univ : Finset (Fin d)).biUnion fun t =>
        (((bucketList t).drop (pathFn i.castSucc t)).take
          (pathFn i.succ t - pathFn i.castSucc t)).toFinset)) ^ (I.η i)
    rw [hprod_alloc]
    exact hey_sc.trans hbest_ge_y
  · -- Step count bound.
    rw [← hPsq]
    have henum_P : enumRes.steps ≤ 4 * (k + 1) * P := henum_steps
    have h1 : 2 * dpFinal.val.length + 1 ≤ 2 * (P * P) + 1 := by omega
    have h3 : 1 + (2 * (P * P) + 1) ≤ (k + 7) * (P * P) + 8 := by
      have : 2 * (P * P) ≤ (k + 7) * (P * P) := Nat.mul_le_mul_right (P * P) (by omega)
      omega
    have h4 : (n + 1) * ((k + 7) * (P * P) + 8) =
        n * ((k + 7) * (P * P) + 8) + ((k + 7) * (P * P) + 8) := by ring
    have h5 : n * ((k + 6) * (P * P) + 2) ≤ n * ((k + 7) * (P * P) + 8) :=
      Nat.mul_le_mul_left n (by
        have : (k + 7) * (P * P) = (k + 6) * (P * P) + P * P := by ring
        omega)
    have h6 : d * m ≤ k * m := Nat.mul_le_mul_right m hd_le_k
    omega

end Papers.arxiv_2112_10199
