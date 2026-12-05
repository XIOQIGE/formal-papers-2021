module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, Roderick Bloem,
   "Minimization and Synthesis of the Tail in Sequential Compositions of Mealy Machines",
   arXiv:2105.10292, https://arxiv.org/abs/2105.10292. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_10292.Complexity.NPAndP
public import Papers.arxiv_2105_10292.Complexity.Pfleeger
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# NP-Completeness of Tail Minimization (Theorem 2)

This module formalizes **Theorem 2** (`main.tex`, Section 4.1) of arXiv:2105.10292: deciding
whether the tail `T` in a cascade composition `T ∘ H` is `n`-replaceable is NP-hard and hence
NP-complete under fixed finite alphabets.

We formalize the paper's exact polynomial-time many-one reduction `isMealyToTailReplace` from
IS Mealy machine `n`-implementability over `(Fin kY, Fin kZ)` to tail `n`-replaceability over
`(Fin kY, Fin (kY + 1), Fin (kZ + 1))` by adjoining a sink state `*` to the head `H` and a fresh
symbol `⊥` to the intermediate and output alphabets, followed by an alphabet-padding reduction
`padTailReplace` extending hardness from `(2, 3, 4)` to every fixed triple `(kX, kY, kZ)` with
`2 ≤ kX`, `3 ≤ kY`, and `4 ≤ kZ`.

## Main definitions

* `Papers.arxiv_2105_10292.isMealyToTailReplace`: the polynomial-time reduction of Theorem 2
  from `ISMealyNImplementable kY kZ` to `TailNReplaceable kY (kY + 1) (kZ + 1)`.
* `Papers.arxiv_2105_10292.padTailReplace`: polynomial-time alphabet-padding reduction between
  tail-replaceability instances.

## Main results

* `Papers.arxiv_2105_10292.polyTimeReducible_isMealy_tailReplace`: polynomial-time reduction
  from `ISMealyNImplementable kY kZ` to `TailNReplaceable kY (kY + 1) (kZ + 1)`.
* `Papers.arxiv_2105_10292.tailNReplaceable_npHard`: **Theorem 2** (`main.tex`, Section 4.1) —
  `TailNReplaceable kX kY kZ` is NP-hard for all `2 ≤ kX`, `3 ≤ kY`, `4 ≤ kZ`.
* `Papers.arxiv_2105_10292.tailNReplaceable_npComplete`: `TailNReplaceable kX kY kZ` is
  NP-complete for all `2 ≤ kX`, `3 ≤ kY`, `4 ≤ kZ`.
-/

public section

namespace Papers.arxiv_2105_10292

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Auxiliary projection and concatenation lemmas for Mealy machines -/

private theorem mealy_evalLambdaFrom_append {X Y S : Type*} (M : MealyMachine X Y S)
    (s : S) (u v : List X) :
    M.evalLambdaFrom s (u ++ v) =
      M.evalLambdaFrom s u ++ M.evalLambdaFrom (M.evalDeltaFrom s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons x u ih =>
    simp only [List.cons_append, MealyMachine.evalLambdaFrom_cons,
      MealyMachine.evalDeltaFrom_cons, ih]

private def projectMealy {kY₀ kZ₀ kY kZ n : ℕ} (hkY : kY₀ ≤ kY) (hkZ₀ : 0 < kZ₀)
    (M : MealyMachine (Fin kY) (Fin kZ) (Fin n)) :
    MealyMachine (Fin kY₀) (Fin kZ₀) (Fin n) where
  delta s y := M.delta s (Fin.castLE hkY y)
  lambda s y :=
    let z := M.lambda s (Fin.castLE hkY y)
    if h : z.1 < kZ₀ then ⟨z.1, h⟩ else ⟨0, hkZ₀⟩
  init := M.init

private theorem projectMealy_evalLambdaFrom {kY₀ kZ₀ kY kZ n : ℕ}
    (hkY : kY₀ ≤ kY) (hkZ₀ : 0 < kZ₀) (hkZ : kZ₀ ≤ kZ)
    (M : MealyMachine (Fin kY) (Fin kZ) (Fin n))
    (s : Fin n) (u : List (Fin kY₀)) (zs : List (Fin kZ₀))
    (h : M.evalLambdaFrom s (u.map (Fin.castLE hkY)) = zs.map (Fin.castLE hkZ)) :
    (projectMealy hkY hkZ₀ M).evalLambdaFrom s u = zs := by
  induction u generalizing s zs with
  | nil =>
    cases zs with
    | nil => rfl
    | cons _ _ => simp at h
  | cons y u ih =>
    cases zs with
    | nil => simp at h
    | cons z zs =>
      simp only [List.map_cons, MealyMachine.evalLambdaFrom_cons, List.cons.injEq] at h
      obtain ⟨hz, hrest⟩ := h
      simp only [MealyMachine.evalLambdaFrom_cons, List.cons.injEq]
      refine ⟨?_, ih (M.delta s (Fin.castLE hkY y)) zs hrest⟩
      ext
      dsimp only [projectMealy]
      have hzval : (M.lambda s (Fin.castLE hkY y)).1 = z.1 := congrArg Fin.val hz
      rw [dite_eq_left (by omega : (M.lambda s (Fin.castLE hkY y)).1 < kZ₀)]
      exact hzval

/-! ### Exact paper reduction from `ISMealyNImplementable` to `TailNReplaceable` -/

/-- The polynomial-time reduction of **Theorem 2** (`main.tex`, Section 4.1): given an IS Mealy
machine `N` over `(Fin kY, Fin kZ)` and bound `n`, construct:
* a head machine `H : Fin kY → Fin (kY + 1)` with state space `S_N ∪ {*}` that mirrors `N` on
  defined transitions (echoing its input) and enters sink `*` outputting `⊥ = kY` on undefined
  transitions;
* a tail machine `T : Fin (kY + 1) → Fin (kZ + 1)` obtained by completing `N` arbitrarily and
  adding `⊥`-self-loops outputting `⊥ = kZ` at every state;
* the same state bound `n`.

Ill-formed input instances are mapped to a fixed ill-formed NO-instance. -/
def isMealyToTailReplace (kY kZ : ℕ) (inst : ISMealyInstance) : TailReplaceInstance :=
  if inst.machine.wellFormedBool kY kZ then
    let N := inst.machine
    let m := N.rows.length
    let headRows := (List.range (m + 1)).map fun s =>
      (List.range kY).map fun y =>
        if s < m then
          (N.stepAt s y).elim (m, kY) fun e => (e.1, y)
        else
          (m, kY)
    let tailRows := (List.range m).map fun s =>
      (List.range (kY + 1)).map fun y =>
        if y < kY then
          (N.stepAt s y).getD (0, 0)
        else
          (s, kZ)
    { head := { init := N.init, rows := headRows }
      tail := { init := N.init, rows := tailRows }
      bound := inst.bound }
  else
    { head := { init := 0, rows := [] }
      tail := { init := 0, rows := [] }
      bound := 0 }

private theorem isMealyToTailReplace_head_rows_len {kY kZ : ℕ} {inst : ISMealyInstance}
    (hN : inst.machine.WellFormed kY kZ) :
    (isMealyToTailReplace kY kZ inst).head.rows.length = inst.machine.rows.length + 1 := by
  have hwf : inst.machine.wellFormedBool kY kZ = true :=
    (FinISMealy.wellFormedBool_eq_true_iff kY kZ inst.machine).mpr hN
  simp [isMealyToTailReplace, hwf]

private theorem isMealyToTailReplace_tail_rows_len {kY kZ : ℕ} {inst : ISMealyInstance}
    (hN : inst.machine.WellFormed kY kZ) :
    (isMealyToTailReplace kY kZ inst).tail.rows.length = inst.machine.rows.length := by
  have hwf : inst.machine.wellFormedBool kY kZ = true :=
    (FinISMealy.wellFormedBool_eq_true_iff kY kZ inst.machine).mpr hN
  simp [isMealyToTailReplace, hwf]

private theorem isMealyToTailReplace_wellFormed {kY kZ : ℕ} {inst : ISMealyInstance}
    (hN : inst.machine.WellFormed kY kZ) :
    (isMealyToTailReplace kY kZ inst).head.WellFormed kY (kY + 1) ∧
      (isMealyToTailReplace kY kZ inst).tail.WellFormed (kY + 1) (kZ + 1) := by
  have hwf : inst.machine.wellFormedBool kY kZ = true :=
    (FinISMealy.wellFormedBool_eq_true_iff kY kZ inst.machine).mpr hN
  have hm_pos : 0 < inst.machine.rows.length := hN.1
  have hinit_lt : inst.machine.init < inst.machine.rows.length := hN.2.1
  constructor
  · refine ⟨by simp [isMealyToTailReplace, hwf],
      by simp [isMealyToTailReplace, hwf]; omega, ?_⟩
    intro row hrow
    simp only [isMealyToTailReplace, hwf, ↓reduceIte, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨s, hs, rfl⟩
    refine ⟨by simp, ?_⟩
    intro e he
    simp only [List.mem_map, List.mem_range] at he
    rcases he with ⟨y, hy, rfl⟩
    simp only [isMealyToTailReplace, hwf, ↓reduceIte, List.length_map, List.length_range]
    by_cases hsm : s < inst.machine.rows.length
    · simp only [hsm, ↓reduceIte]
      cases hst : inst.machine.stepAt s y with
      | none => simp
      | some p =>
        have hlt := FinISMealy.stepAt_lt hN hsm hy hst
        simp only [Option.elim_some]
        omega
    · simp only [hsm, ↓reduceIte]
      omega
  · refine ⟨by simp [isMealyToTailReplace, hwf, hm_pos],
      by simp [isMealyToTailReplace, hwf, hinit_lt], ?_⟩
    intro row hrow
    simp only [isMealyToTailReplace, hwf, ↓reduceIte, List.mem_map, List.mem_range] at hrow
    rcases hrow with ⟨s, hs, rfl⟩
    refine ⟨by simp, ?_⟩
    intro e he
    simp only [List.mem_map, List.mem_range] at he
    rcases he with ⟨y, hy, rfl⟩
    simp only [isMealyToTailReplace, hwf, ↓reduceIte, List.length_map, List.length_range]
    by_cases hyk : y < kY
    · simp only [hyk, ↓reduceIte]
      cases hst : inst.machine.stepAt s y with
      | none => simp; omega
      | some p =>
        have hlt := FinISMealy.stepAt_lt hN hs hyk hst
        simp only [Option.getD_some]
        omega
    · simp only [hyk, ↓reduceIte]
      omega

private theorem isMealyToTailReplace_head_stepAt {kY kZ : ℕ} {inst : ISMealyInstance}
    (hN : inst.machine.WellFormed kY kZ) {s y : ℕ}
    (hs : s < inst.machine.rows.length + 1) (hy : y < kY) :
    (isMealyToTailReplace kY kZ inst).head.stepAt s y =
      if s < inst.machine.rows.length then
        (inst.machine.stepAt s y).elim (inst.machine.rows.length, kY) fun e => (e.1, y)
      else
        (inst.machine.rows.length, kY) := by
  have hwf : inst.machine.wellFormedBool kY kZ = true :=
    (FinISMealy.wellFormedBool_eq_true_iff kY kZ inst.machine).mpr hN
  simp [FinMealy.stepAt_eq_getD, isMealyToTailReplace, hwf, List.getD_eq_getElem?_getD, hs, hy]

private theorem isMealyToTailReplace_tail_stepAt {kY kZ : ℕ} {inst : ISMealyInstance}
    (hN : inst.machine.WellFormed kY kZ) {s y : ℕ}
    (hs : s < inst.machine.rows.length) (hy : y < kY + 1) :
    (isMealyToTailReplace kY kZ inst).tail.stepAt s y =
      if y < kY then (inst.machine.stepAt s y).getD (0, 0) else (s, kZ) := by
  have hwf : inst.machine.wellFormedBool kY kZ = true :=
    (FinISMealy.wellFormedBool_eq_true_iff kY kZ inst.machine).mpr hN
  simp [FinMealy.stepAt_eq_getD, isMealyToTailReplace, hwf, List.getD_eq_getElem?_getD, hs, hy]

/-- Correctness of `isMealyToTailReplace` (`main.tex`, proof of Theorem 2): for every `0 < kZ`,
an IS Mealy machine instance `inst` is in `ISMealyNImplementable kY kZ` iff
`isMealyToTailReplace kY kZ inst` is in `TailNReplaceable kY (kY + 1) (kZ + 1)`. -/
theorem isMealyToTailReplace_mem_iff {kY kZ : ℕ} (hkZ : 0 < kZ) (inst : ISMealyInstance) :
    inst ∈ ISMealyNImplementable kY kZ ↔
      isMealyToTailReplace kY kZ inst ∈ TailNReplaceable kY (kY + 1) (kZ + 1) := by
  by_cases hN : inst.machine.WellFormed kY kZ
  · have hwf_bool : inst.machine.wellFormedBool kY kZ = true :=
      (FinISMealy.wellFormedBool_eq_true_iff kY kZ inst.machine).mpr hN
    obtain ⟨hH, hT⟩ := isMealyToTailReplace_wellFormed hN
    set Hfin := (isMealyToTailReplace kY kZ inst).head
    set Tfin := (isMealyToTailReplace kY kZ inst).tail
    set Nabs := inst.machine.toISMealyMachine kY kZ hN
    set Habs := Hfin.toMealyMachine kY (kY + 1) hH
    set Tabs := Tfin.toMealyMachine (kY + 1) (kZ + 1) hT
    have hHlen : Hfin.rows.length = inst.machine.rows.length + 1 :=
      isMealyToTailReplace_head_rows_len hN
    have hTlen : Tfin.rows.length = inst.machine.rows.length :=
      isMealyToTailReplace_tail_rows_len hN
    have hHinit : Habs.init.1 = Nabs.init.1 := by
      rw [FinMealy.toMealyMachine_init, FinISMealy.toISMealyMachine_init]
      simp [Hfin, isMealyToTailReplace, hwf_bool]
    have hTinit : Tabs.init.1 = Nabs.init.1 := by
      rw [FinMealy.toMealyMachine_init, FinISMealy.toISMealyMachine_init]
      simp [Tfin, isMealyToTailReplace, hwf_bool]
    have hbound : (isMealyToTailReplace kY kZ inst).bound = inst.bound := by
      simp [isMealyToTailReplace, hwf_bool]
    let botY : Fin (kY + 1) := ⟨kY, by omega⟩
    let botZ : Fin (kZ + 1) := ⟨kZ, by omega⟩
    let embY : Fin kY → Fin (kY + 1) := Fin.castLE (Nat.le_succ kY)
    let embZ : Fin kZ → Fin (kZ + 1) := Fin.castLE (Nat.le_succ kZ)
    have hH_sink : ∀ (w : List (Fin kY)),
        Habs.evalLambdaFrom ⟨inst.machine.rows.length, by omega⟩ w =
          List.replicate w.length botY := by
      intro w
      induction w with
      | nil => rfl
      | cons y w ih =>
        have hstep : Hfin.stepAt inst.machine.rows.length y.1 = (inst.machine.rows.length, kY) := by
          have := isMealyToTailReplace_head_stepAt hN (s := inst.machine.rows.length) (y := y.1)
            (by omega) y.2
          simpa [Hfin] using this
        have hd : Habs.delta ⟨inst.machine.rows.length, by omega⟩ y =
            ⟨inst.machine.rows.length, by omega⟩ := by
          ext; simp [Habs, FinMealy.toMealyMachine_delta, hstep]
        have hl : Habs.lambda ⟨inst.machine.rows.length, by omega⟩ y = botY := by
          ext; simp [Habs, FinMealy.toMealyMachine_lambda, hstep, botY]
        simp [MealyMachine.evalLambdaFrom_cons, hd, hl, ih, List.replicate_succ]
    have hH_defined :
        ∀ (w : List (Fin kY)) (s t : Fin inst.machine.rows.length) (zs : List (Fin kZ)),
        Nabs.evalFrom s w = some (t, zs) →
          (Habs.evalDeltaFrom ⟨s.1, by omega⟩ w).1 = t.1 ∧
            Habs.evalLambdaFrom ⟨s.1, by omega⟩ w = w.map embY := by
      intro w
      induction w with
      | nil =>
        intro s t zs h
        simp only [ISMealyMachine.evalFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      | cons y w ih =>
        intro s t zs h
        simp only [ISMealyMachine.evalFrom_cons] at h
        cases hst : Nabs.step s y with
        | none => simp [hst] at h
        | some p =>
          rcases p with ⟨s', z⟩
          simp only [hst] at h
          cases hrec : Nabs.evalFrom s' w with
          | none => simp [hrec] at h
          | some q =>
            rcases q with ⟨t', zs'⟩
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hst' : inst.machine.stepAt s.1 y.1 = some (s'.1, z.1) :=
              (FinISMealy.toISMealyMachine_step_eq_some_iff kY kZ inst.machine hN s s' y z).mp hst
            have hHstep : Hfin.stepAt s.1 y.1 = (s'.1, y.1) := by
              have := isMealyToTailReplace_head_stepAt hN (s := s.1) (y := y.1)
                (by omega) y.2
              simpa [Hfin, s.2, hst'] using this
            have hd : Habs.delta ⟨s.1, by omega⟩ y = ⟨s'.1, by omega⟩ := by
              ext; simp [Habs, FinMealy.toMealyMachine_delta, hHstep]
            have hl : Habs.lambda ⟨s.1, by omega⟩ y = embY y := by
              ext; simp [Habs, FinMealy.toMealyMachine_lambda, hHstep, embY]
            obtain ⟨ihd, ihl⟩ := ih s' t' zs' hrec
            exact ⟨by simp [MealyMachine.evalDeltaFrom_cons, hd, ihd],
              by simp [MealyMachine.evalLambdaFrom_cons, hd, hl, ihl]⟩
    have hH_decomp : ∀ (w : List (Fin kY)) (s : Fin inst.machine.rows.length),
        ∃ (u : List (Fin kY)) (t : Fin inst.machine.rows.length) (zs : List (Fin kZ)) (k : ℕ),
          Nabs.evalFrom s u = some (t, zs) ∧
            Habs.evalLambdaFrom ⟨s.1, by omega⟩ w = u.map embY ++ List.replicate k botY := by
      intro w
      induction w with
      | nil =>
        intro s
        exact ⟨[], s, [], 0, rfl, rfl⟩
      | cons y w ih =>
        intro s
        cases hst : Nabs.step s y with
        | none =>
          have hst' : inst.machine.stepAt s.1 y.1 = none :=
            (FinISMealy.toISMealyMachine_step_eq_none_iff kY kZ inst.machine hN s y).mp hst
          have hHstep : Hfin.stepAt s.1 y.1 = (inst.machine.rows.length, kY) := by
            have := isMealyToTailReplace_head_stepAt hN (s := s.1) (y := y.1)
              (by omega) y.2
            simpa [Hfin, s.2, hst'] using this
          have hd : Habs.delta ⟨s.1, by omega⟩ y = ⟨inst.machine.rows.length, by omega⟩ := by
            ext; simp [Habs, FinMealy.toMealyMachine_delta, hHstep]
          have hl : Habs.lambda ⟨s.1, by omega⟩ y = botY := by
            ext; simp [Habs, FinMealy.toMealyMachine_lambda, hHstep, botY]
          refine ⟨[], s, [], w.length + 1, rfl, ?_⟩
          simp [MealyMachine.evalLambdaFrom_cons, hd, hl, hH_sink w, List.replicate_succ]
        | some p =>
          rcases p with ⟨s', z⟩
          have hst' : inst.machine.stepAt s.1 y.1 = some (s'.1, z.1) :=
            (FinISMealy.toISMealyMachine_step_eq_some_iff kY kZ inst.machine hN s s' y z).mp hst
          have hHstep : Hfin.stepAt s.1 y.1 = (s'.1, y.1) := by
            have := isMealyToTailReplace_head_stepAt hN (s := s.1) (y := y.1)
              (by omega) y.2
            simpa [Hfin, s.2, hst'] using this
          have hd : Habs.delta ⟨s.1, by omega⟩ y = ⟨s'.1, by omega⟩ := by
            ext; simp [Habs, FinMealy.toMealyMachine_delta, hHstep]
          have hl : Habs.lambda ⟨s.1, by omega⟩ y = embY y := by
            ext; simp [Habs, FinMealy.toMealyMachine_lambda, hHstep, embY]
          obtain ⟨u, t, zs, k, hev, hout⟩ := ih s'
          refine ⟨y :: u, t, z :: zs, k, ?_, ?_⟩
          · simp [ISMealyMachine.evalFrom_cons, hst, hev]
          · simp [MealyMachine.evalLambdaFrom_cons, hd, hl, hout]
    have hT_defined :
        ∀ (u : List (Fin kY)) (s t : Fin inst.machine.rows.length) (zs : List (Fin kZ)),
        Nabs.evalFrom s u = some (t, zs) →
          (Tabs.evalDeltaFrom ⟨s.1, by omega⟩ (u.map embY)).1 = t.1 ∧
            Tabs.evalLambdaFrom ⟨s.1, by omega⟩ (u.map embY) = zs.map embZ := by
      intro u
      induction u with
      | nil =>
        intro s t zs h
        simp only [ISMealyMachine.evalFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      | cons y u ih =>
        intro s t zs h
        simp only [ISMealyMachine.evalFrom_cons] at h
        cases hst : Nabs.step s y with
        | none => simp [hst] at h
        | some p =>
          rcases p with ⟨s', z⟩
          simp only [hst] at h
          cases hrec : Nabs.evalFrom s' u with
          | none => simp [hrec] at h
          | some q =>
            rcases q with ⟨t', zs'⟩
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hst' : inst.machine.stepAt s.1 y.1 = some (s'.1, z.1) :=
              (FinISMealy.toISMealyMachine_step_eq_some_iff kY kZ inst.machine hN s s' y z).mp hst
            have hTstep : Tfin.stepAt s.1 y.1 = (s'.1, z.1) := by
              have := isMealyToTailReplace_tail_stepAt hN (s := s.1) (y := y.1) s.2 (by omega)
              simpa [Tfin, y.2, hst'] using this
            have hd : Tabs.delta ⟨s.1, by omega⟩ (embY y) = ⟨s'.1, by omega⟩ := by
              ext; simp [Tabs, FinMealy.toMealyMachine_delta, embY, hTstep]
            have hl : Tabs.lambda ⟨s.1, by omega⟩ (embY y) = embZ z := by
              ext; simp [Tabs, FinMealy.toMealyMachine_lambda, embY, embZ, hTstep]
            obtain ⟨ihd, ihl⟩ := ih s' t' zs' hrec
            exact ⟨by simp [MealyMachine.evalDeltaFrom_cons, hd, ihd],
              by simp [MealyMachine.evalLambdaFrom_cons, hd, hl, ihl]⟩
    have hT_bots : ∀ (s : Fin Tfin.rows.length) (k : ℕ),
        Tabs.evalLambdaFrom s (List.replicate k botY) = List.replicate k botZ := by
      intro s k
      induction k with
      | zero => rfl
      | succ k ih =>
        have hTstep : Tfin.stepAt s.1 kY = (s.1, kZ) := by
          have := isMealyToTailReplace_tail_stepAt hN (s := s.1) (y := kY) (by omega) (by omega)
          simpa [Tfin] using this
        have hd : Tabs.delta s botY = s := by
          ext; simp [Tabs, FinMealy.toMealyMachine_delta, botY, hTstep]
        have hl : Tabs.lambda s botY = botZ := by
          ext; simp [Tabs, FinMealy.toMealyMachine_lambda, botY, botZ, hTstep]
        simp [List.replicate_succ, MealyMachine.evalLambdaFrom_cons, hd, hl, ih]
    constructor
    · rintro ⟨_, n, M, hn_le, hM_impl⟩
      refine ⟨hH, hT, n, ?_⟩
      let T' : MealyMachine (Fin (kY + 1)) (Fin (kZ + 1)) (Fin n) :=
        { delta := fun s y => if h : y.1 < kY then M.delta s ⟨y.1, h⟩ else s
          lambda := fun s y => if h : y.1 < kY then embZ (M.lambda s ⟨y.1, h⟩) else botZ
          init := M.init }
      have hT'_emb : ∀ (u : List (Fin kY)) (s : Fin n),
          T'.evalDeltaFrom s (u.map embY) = M.evalDeltaFrom s u ∧
            T'.evalLambdaFrom s (u.map embY) = (M.evalLambdaFrom s u).map embZ := by
        intro u
        induction u with
        | nil => intro s; exact ⟨rfl, rfl⟩
        | cons y u ih =>
          intro s
          have hd : T'.delta s (embY y) = M.delta s y := by
            simp [T', embY, y.2]
          have hl : T'.lambda s (embY y) = embZ (M.lambda s y) := by
            simp [T', embY, y.2]
          obtain ⟨ihd, ihl⟩ := ih (M.delta s y)
          exact ⟨by simp [MealyMachine.evalDeltaFrom_cons, hd, ihd],
            by simp [MealyMachine.evalLambdaFrom_cons, hd, hl, ihl]⟩
      have hT'_bots : ∀ (s : Fin n) (k : ℕ),
          T'.evalLambdaFrom s (List.replicate k botY) = List.replicate k botZ := by
        intro s k
        induction k with
        | zero => rfl
        | succ k ih =>
          have hd : T'.delta s botY = s := by simp [T', botY]
          have hl : T'.lambda s botY = botZ := by simp [T', botY]
          simp [List.replicate_succ, MealyMachine.evalLambdaFrom_cons, hd, hl, ih]
      refine ⟨T', by omega, ?_⟩
      rw [MealyMachine.isReplacement_iff_outLang]
      rintro v ⟨w, rfl⟩
      have hHinit_eq : Habs.init = ⟨Nabs.init.1, by omega⟩ := Fin.ext hHinit
      have hTinit_eq : Tabs.init = ⟨Nabs.init.1, by omega⟩ := Fin.ext hTinit
      obtain ⟨u, t, zs, k, hev, hout⟩ := hH_decomp w Nabs.init
      have hHw : Habs.evalLambda w = u.map embY ++ List.replicate k botY := by
        rw [MealyMachine.evalLambda_eq_evalLambdaFrom, hHinit_eq, hout]
      change Tabs.evalLambda (Habs.evalLambda w) = T'.evalLambda (Habs.evalLambda w)
      rw [hHw]
      simp only [MealyMachine.evalLambda_eq_evalLambdaFrom, mealy_evalLambdaFrom_append]
      have h1 := hT'_emb u T'.init
      have h2 := hT_defined u Nabs.init t zs hev
      have hMz : M.evalLambda u = zs := hM_impl u t zs hev
      rw [h1.2, hT'_bots, hTinit_eq, h2.2, hT_bots]
      change zs.map embZ ++ List.replicate k botZ =
        (M.evalLambda u).map embZ ++ List.replicate k botZ
      rw [hMz]
    · rintro ⟨_, _, n, T', hn_le, hT'_repl⟩
      rw [MealyMachine.isReplacement_iff_outLang] at hT'_repl
      refine ⟨hN, n, projectMealy (Nat.le_succ kY) hkZ T', by omega, ?_⟩
      intro u t zs hev
      have hHinit_eq : Habs.init = ⟨Nabs.init.1, by omega⟩ := Fin.ext hHinit
      have hTinit_eq : Tabs.init = ⟨Nabs.init.1, by omega⟩ := Fin.ext hTinit
      have hHu : Habs.evalLambda u = u.map embY := by
        rw [MealyMachine.evalLambda_eq_evalLambdaFrom, hHinit_eq]
        exact (hH_defined u Nabs.init t zs hev).2
      have hT'_eq : T'.evalLambda (u.map embY) = Tabs.evalLambda (u.map embY) :=
        (hT'_repl (u.map embY) ⟨u, hHu⟩).symm
      have hTu : Tabs.evalLambda (u.map embY) = zs.map embZ := by
        rw [MealyMachine.evalLambda_eq_evalLambdaFrom, hTinit_eq]
        exact (hT_defined u Nabs.init t zs hev).2
      rw [hTu] at hT'_eq
      exact projectMealy_evalLambdaFrom (Nat.le_succ kY) hkZ (Nat.le_succ kZ) T' T'.init u zs hT'_eq
  · have hwf_false : inst.machine.wellFormedBool kY kZ = false := by
      cases hb : inst.machine.wellFormedBool kY kZ with
      | false => rfl
      | true =>
        exact False.elim (hN ((FinISMealy.wellFormedBool_eq_true_iff kY kZ inst.machine).mp hb))
    constructor
    · rintro ⟨hN', _⟩; exact False.elim (hN hN')
    · rintro ⟨hH, _⟩
      have hpos := hH.rows_pos
      simp [isMealyToTailReplace, hwf_false] at hpos

/-- `isMealyToTailReplace` is computable in polynomial time for every fixed `(kY, kZ)`. -/
@[fun_prop]
theorem computableInPolyTime_isMealyToTailReplace (kY kZ : ℕ) :
    ComputableInPolyTime (isMealyToTailReplace kY kZ)
      encISMealyInstance encTailReplaceInstance := by
  unfold isMealyToTailReplace
  have hcond : ComputableInPolyTime
      (fun inst : ISMealyInstance => inst.machine.wellFormedBool kY kZ)
      encISMealyInstance encBool :=
    (FinISMealy.computableInPolyTime_wellFormedBool kY kZ).comp
      (encISMealyInstance_machine_polyTime id')
  have hN0 := encISMealyInstance_machine_polyTime (id' (encIn := encISMealyInstance))
  have hB0 := encISMealyInstance_bound_polyTime (id' (encIn := encISMealyInstance))
  have hm0 : ComputableInPolyTime (fun inst : ISMealyInstance => inst.machine.rows.length)
      encISMealyInstance encUnary :=
    (length_list _).comp (encFinISMealy_rows_polyTime hN0)
  have hheadRows : ComputableInPolyTime
      (fun inst : ISMealyInstance =>
        (List.range (inst.machine.rows.length + 1)).map fun s =>
          (List.range kY).map fun y =>
            if s < inst.machine.rows.length then
              (inst.machine.stepAt s y).elim (inst.machine.rows.length, kY) fun e => (e.1, y)
            else
              (inst.machine.rows.length, kY))
      encISMealyInstance (encList (encList (encPair encUnary encUnary))) := by
    refine mapWithInput (range.comp (unary_add' hm0 (const 1))) ?_
    let enc1 := encPair encISMealyInstance encUnary
    refine mapWithInput (const (encOut := encList encUnary) (List.range kY)) ?_
    let enc2 := encPair enc1 encUnary
    have hI2 : ComputableInPolyTime (fun r : (ISMealyInstance × ℕ) × ℕ => r.1.1)
        enc2 encISMealyInstance :=
      (fst encISMealyInstance encUnary).comp (fst enc1 encUnary)
    have hs2 : ComputableInPolyTime (fun r : (ISMealyInstance × ℕ) × ℕ => r.1.2)
        enc2 encUnary :=
      (snd encISMealyInstance encUnary).comp (fst enc1 encUnary)
    have hy2 : ComputableInPolyTime (fun r : (ISMealyInstance × ℕ) × ℕ => r.2)
        enc2 encUnary := snd _ _
    have hN2 := hN0.comp hI2
    have hm2 := hm0.comp hI2
    have hfallback : ComputableInPolyTime
        (fun r : (ISMealyInstance × ℕ) × ℕ => (r.1.1.machine.rows.length, kY))
        enc2 (encPair encUnary encUnary) := hm2.prod (const kY)
    have hstep2 := FinISMealy.computableInPolyTime_stepAt hN2 hs2 hy2
    have hbody : ComputableInPolyTime
        (fun q : ((ISMealyInstance × ℕ) × ℕ) × (ℕ × ℕ) => (q.2.1, q.1.2))
        (encPair enc2 (encPair encUnary encUnary)) (encPair encUnary encUnary) :=
      ((fst encUnary encUnary).comp (snd enc2 (encPair encUnary encUnary))).prod
        (hy2.comp (fst enc2 (encPair encUnary encUnary)))
    convert ite' (unary_lt' hs2 hm2)
      (optionElimWithInput (body := fun r e => (e.1, r.2)) hstep2 hfallback hbody) hfallback using 1
    funext r; simp
  have htailRows : ComputableInPolyTime
      (fun inst : ISMealyInstance =>
        (List.range inst.machine.rows.length).map fun s =>
          (List.range (kY + 1)).map fun y =>
            if y < kY then
              (inst.machine.stepAt s y).getD (0, 0)
            else
              (s, kZ))
      encISMealyInstance (encList (encList (encPair encUnary encUnary))) := by
    refine mapWithInput (range.comp hm0) ?_
    let enc1 := encPair encISMealyInstance encUnary
    refine mapWithInput (const (encOut := encList encUnary) (List.range (kY + 1))) ?_
    let enc2 := encPair enc1 encUnary
    have hI2 : ComputableInPolyTime (fun r : (ISMealyInstance × ℕ) × ℕ => r.1.1)
        enc2 encISMealyInstance :=
      (fst encISMealyInstance encUnary).comp (fst enc1 encUnary)
    have hs2 : ComputableInPolyTime (fun r : (ISMealyInstance × ℕ) × ℕ => r.1.2)
        enc2 encUnary :=
      (snd encISMealyInstance encUnary).comp (fst enc1 encUnary)
    have hy2 : ComputableInPolyTime (fun r : (ISMealyInstance × ℕ) × ℕ => r.2)
        enc2 encUnary := snd _ _
    have hN2 := hN0.comp hI2
    have hstep2 := FinISMealy.computableInPolyTime_stepAt hN2 hs2 hy2
    convert ite' (unary_lt' hy2 (const kY))
      (optionGetDWithInput hstep2 (const (0, 0)))
      (hs2.prod (const (encOut := encUnary) kZ)) using 1
    funext r; simp
  have hmain : ComputableInPolyTime
      (fun inst : ISMealyInstance =>
        ({ head :=
            { init := inst.machine.init
              rows := (List.range (inst.machine.rows.length + 1)).map fun s =>
                (List.range kY).map fun y =>
                  if s < inst.machine.rows.length then
                    (inst.machine.stepAt s y).elim (inst.machine.rows.length, kY) fun e => (e.1, y)
                  else
                    (inst.machine.rows.length, kY) }
           tail :=
            { init := inst.machine.init
              rows := (List.range inst.machine.rows.length).map fun s =>
                (List.range (kY + 1)).map fun y =>
                  if y < kY then
                    (inst.machine.stepAt s y).getD (0, 0)
                  else
                    (s, kZ) }
           bound := inst.bound } : TailReplaceInstance))
      encISMealyInstance encTailReplaceInstance :=
    encTailReplaceInstance_mk_polyTime
      (encFinMealy_mk_polyTime (encFinISMealy_init_polyTime hN0) hheadRows)
      (encFinMealy_mk_polyTime (encFinISMealy_init_polyTime hN0) htailRows)
      hB0
  exact ite' hcond hmain (const _)

/-- Polynomial-time many-one reduction from `ISMealyNImplementable kY kZ` to
`TailNReplaceable kY (kY + 1) (kZ + 1)` (`main.tex`, Theorem 2). -/
theorem polyTimeReducible_isMealy_tailReplace {kY kZ : ℕ} (hkZ : 0 < kZ) :
    PolyTimeReducible encISMealyInstance encTailReplaceInstance
      (ISMealyNImplementable kY kZ) (TailNReplaceable kY (kY + 1) (kZ + 1)) :=
  ⟨isMealyToTailReplace kY kZ, computableInPolyTime_isMealyToTailReplace kY kZ,
    isMealyToTailReplace_mem_iff hkZ⟩

/-! ### Alphabet-padding reduction and Theorem 2 for all `(kX ≥ 2, kY ≥ 3, kZ ≥ 4)` -/

/-- Polynomial-time alphabet-padding reduction from `TailNReplaceable kX₀ kY₀ kZ₀` to
`TailNReplaceable kX kY kZ` when `0 < kX₀ ≤ kX`, `kY₀ ≤ kY`, `0 < kZ₀ ≤ kZ`: extra head inputs
`x ≥ kX₀` duplicate input `0` (preserving `Out(H)` up to embedding `Fin kY₀ ↪ Fin kY`), and
extra tail inputs `y ≥ kY₀` transition to `(0, 0)`. -/
def padTailReplace (kX₀ kY₀ kZ₀ kX kY : ℕ) (inst : TailReplaceInstance) : TailReplaceInstance :=
  if inst.head.wellFormedBool kX₀ kY₀ && inst.tail.wellFormedBool kY₀ kZ₀ then
    let headRows := (List.range inst.head.rows.length).map fun s =>
      (List.range kX).map fun x =>
        if x < kX₀ then inst.head.stepAt s x else inst.head.stepAt s 0
    let tailRows := (List.range inst.tail.rows.length).map fun s =>
      (List.range kY).map fun y =>
        if y < kY₀ then inst.tail.stepAt s y else (0, 0)
    { head := { init := inst.head.init, rows := headRows }
      tail := { init := inst.tail.init, rows := tailRows }
      bound := inst.bound }
  else
    { head := { init := 0, rows := [] }
      tail := { init := 0, rows := [] }
      bound := 0 }

private theorem padTailReplace_wellFormed {kX₀ kY₀ kZ₀ kX kY kZ : ℕ}
    (hkX₀ : 0 < kX₀) (hkZ₀ : 0 < kZ₀)
    (hkY : kY₀ ≤ kY) (hkZ : kZ₀ ≤ kZ)
    {inst : TailReplaceInstance}
    (hH : inst.head.WellFormed kX₀ kY₀) (hT : inst.tail.WellFormed kY₀ kZ₀) :
    (padTailReplace kX₀ kY₀ kZ₀ kX kY inst).head.WellFormed kX kY ∧
      (padTailReplace kX₀ kY₀ kZ₀ kX kY inst).tail.WellFormed kY kZ := by
  have hH_b : inst.head.wellFormedBool kX₀ kY₀ = true :=
    (FinMealy.wellFormedBool_eq_true_iff kX₀ kY₀ inst.head).mpr hH
  have hT_b : inst.tail.wellFormedBool kY₀ kZ₀ = true :=
    (FinMealy.wellFormedBool_eq_true_iff kY₀ kZ₀ inst.tail).mpr hT
  have hmH : 0 < inst.head.rows.length := hH.1
  have hmT : 0 < inst.tail.rows.length := hT.1
  constructor
  · refine ⟨by simp [padTailReplace, hH_b, hT_b, hmH],
      by simp [padTailReplace, hH_b, hT_b, hH.2.1], ?_⟩
    intro row hrow
    simp only [padTailReplace, hH_b, hT_b, Bool.and_self, ↓reduceIte, List.mem_map,
      List.mem_range] at hrow
    rcases hrow with ⟨s, hs, rfl⟩
    refine ⟨by simp, ?_⟩
    intro e he
    simp only [List.mem_map, List.mem_range] at he
    rcases he with ⟨x, hx, rfl⟩
    simp only [padTailReplace, hH_b, hT_b, Bool.and_self, ↓reduceIte, List.length_map,
      List.length_range]
    by_cases hx0 : x < kX₀
    · simp only [hx0, ↓reduceIte]
      have hlt := FinMealy.stepAt_lt hH hs hx0
      omega
    · simp only [hx0, ↓reduceIte]
      have hlt := FinMealy.stepAt_lt hH hs hkX₀
      omega
  · refine ⟨by simp [padTailReplace, hH_b, hT_b, hmT],
      by simp [padTailReplace, hH_b, hT_b, hT.2.1], ?_⟩
    intro row hrow
    simp only [padTailReplace, hH_b, hT_b, Bool.and_self, ↓reduceIte, List.mem_map,
      List.mem_range] at hrow
    rcases hrow with ⟨s, hs, rfl⟩
    refine ⟨by simp, ?_⟩
    intro e he
    simp only [List.mem_map, List.mem_range] at he
    rcases he with ⟨y, hy, rfl⟩
    simp only [padTailReplace, hH_b, hT_b, Bool.and_self, ↓reduceIte, List.length_map,
      List.length_range]
    by_cases hy0 : y < kY₀
    · simp only [hy0, ↓reduceIte]
      have hlt := FinMealy.stepAt_lt hT hs hy0
      omega
    · simp only [hy0, ↓reduceIte]
      omega

private theorem padTailReplace_head_stepAt {kX₀ kY₀ kZ₀ kX kY : ℕ}
    {inst : TailReplaceInstance}
    (hH : inst.head.WellFormed kX₀ kY₀) (hT : inst.tail.WellFormed kY₀ kZ₀)
    {s x : ℕ} (hs : s < inst.head.rows.length) (hx : x < kX) :
    (padTailReplace kX₀ kY₀ kZ₀ kX kY inst).head.stepAt s x =
      if x < kX₀ then inst.head.stepAt s x else inst.head.stepAt s 0 := by
  have hH_b := (FinMealy.wellFormedBool_eq_true_iff kX₀ kY₀ inst.head).mpr hH
  have hT_b := (FinMealy.wellFormedBool_eq_true_iff kY₀ kZ₀ inst.tail).mpr hT
  simp [FinMealy.stepAt_eq_getD, padTailReplace, hH_b, hT_b, List.getD_eq_getElem?_getD, hs, hx]

private theorem padTailReplace_tail_stepAt {kX₀ kY₀ kZ₀ kX kY : ℕ}
    {inst : TailReplaceInstance}
    (hH : inst.head.WellFormed kX₀ kY₀) (hT : inst.tail.WellFormed kY₀ kZ₀)
    {s y : ℕ} (hs : s < inst.tail.rows.length) (hy : y < kY) :
    (padTailReplace kX₀ kY₀ kZ₀ kX kY inst).tail.stepAt s y =
      if y < kY₀ then inst.tail.stepAt s y else (0, 0) := by
  have hH_b := (FinMealy.wellFormedBool_eq_true_iff kX₀ kY₀ inst.head).mpr hH
  have hT_b := (FinMealy.wellFormedBool_eq_true_iff kY₀ kZ₀ inst.tail).mpr hT
  simp [FinMealy.stepAt_eq_getD, padTailReplace, hH_b, hT_b, List.getD_eq_getElem?_getD, hs, hy]

/-- Correctness of `padTailReplace`: alphabet padding preserves membership in `TailNReplaceable`. -/
theorem padTailReplace_mem_iff {kX₀ kY₀ kZ₀ kX kY kZ : ℕ}
    (hkX₀ : 0 < kX₀) (hkZ₀ : 0 < kZ₀)
    (hkX : kX₀ ≤ kX) (hkY : kY₀ ≤ kY) (hkZ : kZ₀ ≤ kZ)
    (inst : TailReplaceInstance) :
    inst ∈ TailNReplaceable kX₀ kY₀ kZ₀ ↔
      padTailReplace kX₀ kY₀ kZ₀ kX kY inst ∈ TailNReplaceable kX kY kZ := by
  by_cases hHT : inst.head.WellFormed kX₀ kY₀ ∧ inst.tail.WellFormed kY₀ kZ₀
  · rcases hHT with ⟨hH, hT⟩
    have hH_b := (FinMealy.wellFormedBool_eq_true_iff kX₀ kY₀ inst.head).mpr hH
    have hT_b := (FinMealy.wellFormedBool_eq_true_iff kY₀ kZ₀ inst.tail).mpr hT
    obtain ⟨hHp, hTp⟩ := padTailReplace_wellFormed hkX₀ hkZ₀ hkY hkZ hH hT
    set Hp := (padTailReplace kX₀ kY₀ kZ₀ kX kY inst).head
    set Tp := (padTailReplace kX₀ kY₀ kZ₀ kX kY inst).tail
    set Habs := inst.head.toMealyMachine kX₀ kY₀ hH
    set Tabs := inst.tail.toMealyMachine kY₀ kZ₀ hT
    set Hpabs := Hp.toMealyMachine kX kY hHp
    set Tpabs := Tp.toMealyMachine kY kZ hTp
    have hHlen : Hp.rows.length = inst.head.rows.length := by
      simp [Hp, padTailReplace, hH_b, hT_b]
    have hTlen : Tp.rows.length = inst.tail.rows.length := by
      simp [Tp, padTailReplace, hH_b, hT_b]
    have hHinit : Hpabs.init.1 = Habs.init.1 := by
      rw [FinMealy.toMealyMachine_init, FinMealy.toMealyMachine_init]
      simp [Hp, padTailReplace, hH_b, hT_b]
    have hTinit : Tpabs.init.1 = Tabs.init.1 := by
      rw [FinMealy.toMealyMachine_init, FinMealy.toMealyMachine_init]
      simp [Tp, padTailReplace, hH_b, hT_b]
    have hbound : (padTailReplace kX₀ kY₀ kZ₀ kX kY inst).bound = inst.bound := by
      simp [padTailReplace, hH_b, hT_b]
    let projX : Fin kX → Fin kX₀ := fun x => if h : x.1 < kX₀ then ⟨x.1, h⟩ else ⟨0, hkX₀⟩
    let embX : Fin kX₀ → Fin kX := Fin.castLE hkX
    let embY : Fin kY₀ → Fin kY := Fin.castLE hkY
    let embZ : Fin kZ₀ → Fin kZ := Fin.castLE hkZ
    have hHp_eval : ∀ (w : List (Fin kX)) (s : Fin inst.head.rows.length),
        (Hpabs.evalDeltaFrom ⟨s.1, by omega⟩ w).1 = (Habs.evalDeltaFrom s (w.map projX)).1 ∧
          Hpabs.evalLambdaFrom ⟨s.1, by omega⟩ w =
            (Habs.evalLambdaFrom s (w.map projX)).map embY := by
      intro w
      induction w with
      | nil => intro s; exact ⟨rfl, rfl⟩
      | cons x w ih =>
        intro s
        have hstep := padTailReplace_head_stepAt (kX₀ := kX₀) (kY₀ := kY₀) (kZ₀ := kZ₀)
          (kX := kX) (kY := kY) hH hT s.2 x.2
        have hstep' : Hp.stepAt s.1 x.1 = inst.head.stepAt s.1 (projX x).1 := by
          by_cases hx0 : x.1 < kX₀
          · simp [Hp, hstep, projX, hx0]
          · simp [Hp, hstep, projX, hx0]
        have hd : Hpabs.delta ⟨s.1, by omega⟩ x =
            ⟨(Habs.delta s (projX x)).1, by omega⟩ := by
          ext; simp [Hpabs, Habs, FinMealy.toMealyMachine_delta, hstep']
        have hl : Hpabs.lambda ⟨s.1, by omega⟩ x = embY (Habs.lambda s (projX x)) := by
          ext; simp [Hpabs, Habs, FinMealy.toMealyMachine_lambda, embY, hstep']
        obtain ⟨ihd, ihl⟩ := ih (Habs.delta s (projX x))
        exact ⟨by simp [MealyMachine.evalDeltaFrom_cons, hd, ihd],
          by simp [MealyMachine.evalLambdaFrom_cons, hd, hl, ihl]⟩
    have hTp_eval : ∀ (v : List (Fin kY₀)) (s : Fin inst.tail.rows.length),
        (Tpabs.evalDeltaFrom ⟨s.1, by omega⟩ (v.map embY)).1 = (Tabs.evalDeltaFrom s v).1 ∧
          Tpabs.evalLambdaFrom ⟨s.1, by omega⟩ (v.map embY) =
            (Tabs.evalLambdaFrom s v).map embZ := by
      intro v
      induction v with
      | nil => intro s; exact ⟨rfl, rfl⟩
      | cons y v ih =>
        intro s
        have hstep := padTailReplace_tail_stepAt (kX₀ := kX₀) (kY₀ := kY₀) (kZ₀ := kZ₀)
          (kX := kX) (kY := kY) hH hT s.2 (by omega : y.1 < kY)
        have hstep' : Tp.stepAt s.1 (embY y).1 = inst.tail.stepAt s.1 y.1 := by
          simpa [Tp, embY, y.2] using hstep
        have hd : Tpabs.delta ⟨s.1, by omega⟩ (embY y) = ⟨(Tabs.delta s y).1, by omega⟩ := by
          ext; simp [Tpabs, Tabs, FinMealy.toMealyMachine_delta, hstep']
        have hl : Tpabs.lambda ⟨s.1, by omega⟩ (embY y) = embZ (Tabs.lambda s y) := by
          ext; simp [Tpabs, Tabs, FinMealy.toMealyMachine_lambda, embZ, hstep']
        obtain ⟨ihd, ihl⟩ := ih (Tabs.delta s y)
        exact ⟨by simp [MealyMachine.evalDeltaFrom_cons, hd, ihd],
          by simp [MealyMachine.evalLambdaFrom_cons, hd, hl, ihl]⟩
    have hHinit_eq : Hpabs.init = ⟨Habs.init.1, by omega⟩ := Fin.ext hHinit
    have hTinit_eq : Tpabs.init = ⟨Tabs.init.1, by omega⟩ := Fin.ext hTinit
    constructor
    · rintro ⟨_, _, n, T', hn_le, hT'_repl⟩
      rw [MealyMachine.isReplacement_iff_outLang] at hT'_repl
      have hn_pos : 0 < n := Fin.pos T'.init
      let T'p : MealyMachine (Fin kY) (Fin kZ) (Fin n) :=
        { delta := fun s y => if h : y.1 < kY₀ then T'.delta s ⟨y.1, h⟩ else ⟨0, hn_pos⟩
          lambda := fun s y =>
            if h : y.1 < kY₀ then embZ (T'.lambda s ⟨y.1, h⟩) else ⟨0, by omega⟩
          init := T'.init }
      have hT'p_eval : ∀ (v : List (Fin kY₀)) (s : Fin n),
          T'p.evalDeltaFrom s (v.map embY) = T'.evalDeltaFrom s v ∧
            T'p.evalLambdaFrom s (v.map embY) = (T'.evalLambdaFrom s v).map embZ := by
        intro v
        induction v with
        | nil => intro s; exact ⟨rfl, rfl⟩
        | cons y v ih =>
          intro s
          have hd : T'p.delta s (embY y) = T'.delta s y := by simp [T'p, embY, y.2]
          have hl : T'p.lambda s (embY y) = embZ (T'.lambda s y) := by simp [T'p, embY, y.2]
          obtain ⟨ihd, ihl⟩ := ih (T'.delta s y)
          exact ⟨by simp [MealyMachine.evalDeltaFrom_cons, hd, ihd],
            by simp [MealyMachine.evalLambdaFrom_cons, hd, hl, ihl]⟩
      refine ⟨hHp, hTp, n, T'p, by omega, ?_⟩
      rw [MealyMachine.isReplacement_iff_outLang]
      rintro v ⟨w, rfl⟩
      have hHv : Hpabs.evalLambda w = (Habs.evalLambda (w.map projX)).map embY := by
        rw [MealyMachine.evalLambda_eq_evalLambdaFrom, hHinit_eq]
        exact (hHp_eval w Habs.init).2
      change Tpabs.evalLambda (Hpabs.evalLambda w) = T'p.evalLambda (Hpabs.evalLambda w)
      rw [hHv]
      have h1 := (hT'p_eval (Habs.evalLambda (w.map projX)) T'p.init).2
      have h2 := (hTp_eval (Habs.evalLambda (w.map projX)) Tabs.init).2
      calc Tpabs.evalLambda (List.map embY (Habs.evalLambda (List.map projX w)))
          = Tpabs.evalLambdaFrom ⟨Tabs.init.1, by omega⟩
              (List.map embY (Habs.evalLambda (List.map projX w))) := by
            rw [MealyMachine.evalLambda_eq_evalLambdaFrom, hTinit_eq]
        _ = List.map embZ (Tabs.evalLambda (Habs.evalLambda (List.map projX w))) := h2
        _ = List.map embZ (T'.evalLambda (Habs.evalLambda (List.map projX w))) :=
            congrArg (List.map embZ) (hT'_repl _ ⟨w.map projX, rfl⟩)
        _ = T'p.evalLambda (List.map embY (Habs.evalLambda (List.map projX w))) := h1.symm
    · rintro ⟨_, _, n, T'p, hn_le, hT'p_repl⟩
      rw [MealyMachine.isReplacement_iff_outLang] at hT'p_repl
      refine ⟨hH, hT, n, projectMealy hkY hkZ₀ T'p, by omega, ?_⟩
      rw [MealyMachine.isReplacement_iff_outLang]
      rintro v ⟨w₀, rfl⟩
      have hmap_proj : (w₀.map embX).map projX = w₀ := by
        rw [List.map_map]
        have hcomp : projX ∘ embX = id := by
          funext x; ext; simp [projX, embX, x.2]
        simp [hcomp]
      have hHv : Hpabs.evalLambda (w₀.map embX) = (Habs.evalLambda w₀).map embY := by
        rw [MealyMachine.evalLambda_eq_evalLambdaFrom, hHinit_eq]
        have := (hHp_eval (w₀.map embX) Habs.init).2
        rwa [hmap_proj] at this
      have hrep := (hT'p_repl ((Habs.evalLambda w₀).map embY) ⟨w₀.map embX, hHv⟩).symm
      have hTp_eq : Tpabs.evalLambda ((Habs.evalLambda w₀).map embY) =
          (Tabs.evalLambda (Habs.evalLambda w₀)).map embZ := by
        rw [MealyMachine.evalLambda_eq_evalLambdaFrom, hTinit_eq]
        exact (hTp_eval (Habs.evalLambda w₀) Tabs.init).2
      rw [hTp_eq] at hrep
      exact (projectMealy_evalLambdaFrom hkY hkZ₀ hkZ T'p T'p.init (Habs.evalLambda w₀)
        (Tabs.evalLambda (Habs.evalLambda w₀)) hrep).symm
  · have hcond_false :
        (inst.head.wellFormedBool kX₀ kY₀ && inst.tail.wellFormedBool kY₀ kZ₀) = false := by
      cases hb : (inst.head.wellFormedBool kX₀ kY₀ && inst.tail.wellFormedBool kY₀ kZ₀) with
      | false => rfl
      | true =>
        rw [Bool.and_eq_true, FinMealy.wellFormedBool_eq_true_iff,
          FinMealy.wellFormedBool_eq_true_iff] at hb
        exact False.elim (hHT hb)
    constructor
    · rintro ⟨hH, hT, _⟩; exact False.elim (hHT ⟨hH, hT⟩)
    · rintro ⟨hHp, _⟩
      have hpos := hHp.rows_pos
      simp [padTailReplace, hcond_false] at hpos

/-- `padTailReplace` is computable in polynomial time for fixed alphabets. -/
@[fun_prop]
theorem computableInPolyTime_padTailReplace (kX₀ kY₀ kZ₀ kX kY : ℕ) :
    ComputableInPolyTime (padTailReplace kX₀ kY₀ kZ₀ kX kY)
      encTailReplaceInstance encTailReplaceInstance := by
  unfold padTailReplace
  have hH0 := encTailReplaceInstance_head_polyTime (id' (encIn := encTailReplaceInstance))
  have hT0 := encTailReplaceInstance_tail_polyTime (id' (encIn := encTailReplaceInstance))
  have hB0 := encTailReplaceInstance_bound_polyTime (id' (encIn := encTailReplaceInstance))
  have hcond := bool_and'
    ((FinMealy.computableInPolyTime_wellFormedBool kX₀ kY₀).comp hH0)
    ((FinMealy.computableInPolyTime_wellFormedBool kY₀ kZ₀).comp hT0)
  have hheadRows : ComputableInPolyTime
      (fun inst : TailReplaceInstance =>
        (List.range inst.head.rows.length).map fun s =>
          (List.range kX).map fun x =>
            if x < kX₀ then inst.head.stepAt s x else inst.head.stepAt s 0)
      encTailReplaceInstance (encList (encList (encPair encUnary encUnary))) := by
    refine mapWithInput (range.comp ((length_list _).comp (encFinMealy_rows_polyTime hH0))) ?_
    let enc1 := encPair encTailReplaceInstance encUnary
    refine mapWithInput (const (encOut := encList encUnary) (List.range kX)) ?_
    let enc2 := encPair enc1 encUnary
    have hI2 : ComputableInPolyTime (fun r : (TailReplaceInstance × ℕ) × ℕ => r.1.1)
        enc2 encTailReplaceInstance :=
      (fst encTailReplaceInstance encUnary).comp (fst enc1 encUnary)
    have hs2 : ComputableInPolyTime (fun r : (TailReplaceInstance × ℕ) × ℕ => r.1.2)
        enc2 encUnary :=
      (snd encTailReplaceInstance encUnary).comp (fst enc1 encUnary)
    have hx2 : ComputableInPolyTime (fun r : (TailReplaceInstance × ℕ) × ℕ => r.2)
        enc2 encUnary := snd _ _
    have hH2 := hH0.comp hI2
    convert ite' (unary_lt' hx2 (const kX₀))
      (FinMealy.computableInPolyTime_stepAt hH2 hs2 hx2)
      (FinMealy.computableInPolyTime_stepAt hH2 hs2 (const 0)) using 1
    funext r; simp
  have htailRows : ComputableInPolyTime
      (fun inst : TailReplaceInstance =>
        (List.range inst.tail.rows.length).map fun s =>
          (List.range kY).map fun y =>
            if y < kY₀ then inst.tail.stepAt s y else (0, 0))
      encTailReplaceInstance (encList (encList (encPair encUnary encUnary))) := by
    refine mapWithInput (range.comp ((length_list _).comp (encFinMealy_rows_polyTime hT0))) ?_
    let enc1 := encPair encTailReplaceInstance encUnary
    refine mapWithInput (const (encOut := encList encUnary) (List.range kY)) ?_
    let enc2 := encPair enc1 encUnary
    have hI2 : ComputableInPolyTime (fun r : (TailReplaceInstance × ℕ) × ℕ => r.1.1)
        enc2 encTailReplaceInstance :=
      (fst encTailReplaceInstance encUnary).comp (fst enc1 encUnary)
    have hs2 : ComputableInPolyTime (fun r : (TailReplaceInstance × ℕ) × ℕ => r.1.2)
        enc2 encUnary :=
      (snd encTailReplaceInstance encUnary).comp (fst enc1 encUnary)
    have hy2 : ComputableInPolyTime (fun r : (TailReplaceInstance × ℕ) × ℕ => r.2)
        enc2 encUnary := snd _ _
    have hT2 := hT0.comp hI2
    convert ite' (unary_lt' hy2 (const kY₀))
      (FinMealy.computableInPolyTime_stepAt hT2 hs2 hy2)
      (const (0, 0)) using 1
    funext r; simp
  have hmain : ComputableInPolyTime
      (fun inst : TailReplaceInstance =>
        ({ head :=
            { init := inst.head.init
              rows := (List.range inst.head.rows.length).map fun s =>
                (List.range kX).map fun x =>
                  if x < kX₀ then inst.head.stepAt s x else inst.head.stepAt s 0 }
           tail :=
            { init := inst.tail.init
              rows := (List.range inst.tail.rows.length).map fun s =>
                (List.range kY).map fun y =>
                  if y < kY₀ then inst.tail.stepAt s y else (0, 0) }
           bound := inst.bound } : TailReplaceInstance))
      encTailReplaceInstance encTailReplaceInstance :=
    encTailReplaceInstance_mk_polyTime
      (encFinMealy_mk_polyTime (encFinMealy_init_polyTime hH0) hheadRows)
      (encFinMealy_mk_polyTime (encFinMealy_init_polyTime hT0) htailRows)
      hB0
  exact ite' hcond hmain (const _)

/-- Polynomial-time many-one reduction padding alphabet sizes of `TailNReplaceable`. -/
theorem polyTimeReducible_padTailReplace {kX₀ kY₀ kZ₀ kX kY kZ : ℕ}
    (hkX₀ : 0 < kX₀) (hkZ₀ : 0 < kZ₀)
    (hkX : kX₀ ≤ kX) (hkY : kY₀ ≤ kY) (hkZ : kZ₀ ≤ kZ) :
    PolyTimeReducible encTailReplaceInstance encTailReplaceInstance
      (TailNReplaceable kX₀ kY₀ kZ₀) (TailNReplaceable kX kY kZ) :=
  ⟨padTailReplace kX₀ kY₀ kZ₀ kX kY,
    computableInPolyTime_padTailReplace kX₀ kY₀ kZ₀ kX kY,
    padTailReplace_mem_iff hkX₀ hkZ₀ hkX hkY hkZ⟩

/-- **Theorem 2** (`main.tex`, Section 4.1): deciding whether the tail in a cascade composition
is `n`-replaceable is NP-hard over every fixed alphabet triple `(Fin kX, Fin kY, Fin kZ)` with
`2 ≤ kX`, `3 ≤ kY`, and `4 ≤ kZ`. -/
theorem tailNReplaceable_npHard {kX kY kZ : ℕ}
    (hkX : 2 ≤ kX) (hkY : 3 ≤ kY) (hkZ : 4 ≤ kZ) :
    NPHard encTailReplaceInstance (TailNReplaceable kX kY kZ) :=
  ((isMealyNImplementable_npHard (kY := 2) (kZ := 3) le_rfl le_rfl).trans
    (polyTimeReducible_isMealy_tailReplace (kY := 2) (kZ := 3) (by omega))).trans
    (polyTimeReducible_padTailReplace (kX₀ := 2) (kY₀ := 3) (kZ₀ := 4)
      (by omega) (by omega) hkX hkY hkZ)

/-- **Theorem 2 + Observation 1** (`main.tex`, Section 4.1): deciding whether the tail in a
cascade composition is `n`-replaceable is NP-complete over every fixed alphabet triple
`(Fin kX, Fin kY, Fin kZ)` with `2 ≤ kX`, `3 ≤ kY`, and `4 ≤ kZ`. -/
theorem tailNReplaceable_npComplete {kX kY kZ : ℕ}
    (hkX : 2 ≤ kX) (hkY : 3 ≤ kY) (hkZ : 4 ≤ kZ) :
    NPComplete encTailReplaceInstance (TailNReplaceable kX kY kZ) :=
  ⟨tailNReplaceable_mem_NP kX kY kZ, tailNReplaceable_npHard hkX hkY hkZ⟩

end Papers.arxiv_2105_10292
