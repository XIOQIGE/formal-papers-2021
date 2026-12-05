module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bisping, Luisa Montanari, "A Game
   Characterization for Contrasimilarity", arXiv:2108.10492, https://arxiv.org/abs/2108.10492,
   DOI: https://doi.org/10.4204/EPTCS.339.5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10492.ContrasimGame

/-!
# Concrete Examples and Non-Degenerate Witnesses

This module formalizes the concrete transition-system examples and separation results from
Sections 2 and 3 of Bisping & Montanari, *A Game Characterization for Contrasimilarity*
(`arXiv:2108.10492`), simultaneously serving as unconditional non-degenerate witnesses for the
main theorems.

## Main definitions

- `PhilAction`, `PhilState`, `philLTS`: the Dining Hall Philosophers and Locked-out Philosophers
  transition system (Examples 1 & 2, Figures 1 & 2a).
- `IsSingleStepContrasimulation` and `IsBoundedWordContrasimulation`: single-step and
  `k`-bounded word approximations of contrasimulation (Section 2.4).
- `InstableState`, `instableLTS`: the Instable Choice LTS (Example 3, Figure 2b).
- `GenInstableState`, `genInstableLTS`: the `n`-step de-committing family generalizing
  Example 3 (Figure 2c corresponds to `n = 3`).

## Main results

- `phil_pp_weakSim_pc`, `phil_not_pc_weakSim_pp`, `phil_not_homWeakBisimilar`,
  `phil_contrasimilar`, `phil_defenderWins_pc_pp`: Example 1,
  demonstrating `P_c ~_C P_p` (and a defender winning strategy in `G_C`) while
  `P_p ⪯_WS P_c` and `¬(P_c ⪯_WS P_p)`.
- `phil_not_pc_contrasim_pl`, `phil_attackerWins_pc_pl`: Example 2, demonstrating `¬(P_c ⪯_C
  P_l)` and an attacker win.
- `instable_singleStepContrasim`, `instable_not_contrasim`: Example 3, showing single-step
  contrasimulation is unsound.
- `genInstable_boundedWordContrasim`, `genInstable_not_contrasim`: generalized Example 3,
  fooling `n`-step word contrasimulation for all `n`.
-/

public section

namespace Papers.arxiv_2108_10492

open Cslib Cslib.LTS

/-! ## Examples 1 & 2: Dining Hall and Locked-out Philosophers (Figures 1 & 2a) -/

/-- Action labels for the Dining Hall Philosophers transition systems (Examples 1–3). -/
inductive PhilAction where
  /-- Internal synchronization step `τ`. -/
  | tau
  /-- Dining hall counter opens (`op`). -/
  | op
  /-- Philosopher A eats (`aEats`). -/
  | aEats
  /-- Philosopher B eats (`bEats`). -/
  | bEats
  deriving DecidableEq

/-- Canonical `HasTau` instance on `PhilAction`. -/
instance instHasTauPhilAction : HasTau PhilAction where
  τ := .tau

/-- Visible action `op`. -/
def opAct : VisibleAction PhilAction := ⟨.op, by decide⟩

/-- Visible action `aEats`. -/
def aEatsAct : VisibleAction PhilAction := ⟨.aEats, by decide⟩

/-- Visible action `bEats`. -/
def bEatsAct : VisibleAction PhilAction := ⟨.bEats, by decide⟩

/-- States of the combined Dining Hall & Locked-out Philosophers LTS (Figures 1 & 2a). -/
inductive PhilState where
  /-- Philosophers waiting at the counter (`P_c`). -/
  | pc
  /-- Patient philosophers (`P_p`). -/
  | pp
  /-- Locked-out philosophers (`P_l`, Example 2). -/
  | pl
  /-- Philosopher A took the plate before `op` (upper left `∘`). -/
  | a1
  /-- Philosopher A after `op`, before grabbing spaghetti (middle left `∘`). -/
  | a2
  /-- Philosopher A ready to eat (`A`). -/
  | a3
  /-- Philosopher B took the plate before `op` (upper right `∘`). -/
  | b1
  /-- Philosopher B after `op`, before grabbing spaghetti (middle right `∘`). -/
  | b2
  /-- Philosopher B ready to eat (`B`). -/
  | b3
  /-- Counter opened before plate was taken (`AB`). -/
  | ab
  /-- Deadlock / terminated state (`0`). -/
  | stop
  deriving DecidableEq

/-- Transition relation for the Dining Hall & Locked-out Philosophers LTS (Figures 1 & 2a). -/
inductive PhilTr : PhilState → PhilAction → PhilState → Prop where
  | pc_a1 : PhilTr .pc .tau .a1
  | a1_a2 : PhilTr .a1 .op .a2
  | a2_a3 : PhilTr .a2 .tau .a3
  | a3_stop : PhilTr .a3 .aEats .stop
  | pc_b1 : PhilTr .pc .tau .b1
  | b1_b2 : PhilTr .b1 .op .b2
  | b2_b3 : PhilTr .b2 .tau .b3
  | b3_stop : PhilTr .b3 .bEats .stop
  | pc_ab : PhilTr .pc .op .ab
  | ab_a2 : PhilTr .ab .tau .a2
  | ab_b2 : PhilTr .ab .tau .b2
  | pp_a1 : PhilTr .pp .tau .a1
  | pp_b1 : PhilTr .pp .tau .b1
  | pl_ab : PhilTr .pl .op .ab

/-- The Dining Hall & Locked-out Philosophers LTS (Examples 1 & 2, Figures 1 & 2a). -/
def philLTS : LTS PhilState PhilAction where
  Tr := PhilTr

private theorem phil_τSTr_a1 {s : PhilState} (h : philLTS.τSTr .a1 s) : s = .a1 := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact heq.symm
  | inr hs => obtain ⟨_, htr, _⟩ := hs; cases htr

private theorem phil_τSTr_b1 {s : PhilState} (h : philLTS.τSTr .b1 s) : s = .b1 := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact heq.symm
  | inr hs => obtain ⟨_, htr, _⟩ := hs; cases htr

private theorem phil_τSTr_a3 {s : PhilState} (h : philLTS.τSTr .a3 s) : s = .a3 := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact heq.symm
  | inr hs => obtain ⟨_, htr, _⟩ := hs; cases htr

private theorem phil_τSTr_b3 {s : PhilState} (h : philLTS.τSTr .b3 s) : s = .b3 := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact heq.symm
  | inr hs => obtain ⟨_, htr, _⟩ := hs; cases htr

private theorem phil_τSTr_stop {s : PhilState} (h : philLTS.τSTr .stop s) : s = .stop := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact heq.symm
  | inr hs => obtain ⟨_, htr, _⟩ := hs; cases htr

private theorem phil_τSTr_pl {s : PhilState} (h : philLTS.τSTr .pl s) : s = .pl := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact heq.symm
  | inr hs => obtain ⟨_, htr, _⟩ := hs; cases htr

private theorem phil_τSTr_a2 {s : PhilState} (h : philLTS.τSTr .a2 s) :
    s = .a2 ∨ s = .a3 := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact Or.inl heq.symm
  | inr hs =>
    obtain ⟨_, htr, hrest⟩ := hs
    cases htr
    exact Or.inr (phil_τSTr_a3 hrest)

private theorem phil_τSTr_b2 {s : PhilState} (h : philLTS.τSTr .b2 s) :
    s = .b2 ∨ s = .b3 := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact Or.inl heq.symm
  | inr hs =>
    obtain ⟨_, htr, hrest⟩ := hs
    cases htr
    exact Or.inr (phil_τSTr_b3 hrest)

private theorem phil_τSTr_ab {s : PhilState} (h : philLTS.τSTr .ab s) :
    s = .ab ∨ s = .a2 ∨ s = .a3 ∨ s = .b2 ∨ s = .b3 := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact Or.inl heq.symm
  | inr hs =>
    obtain ⟨_, htr, hrest⟩ := hs
    cases htr with
    | ab_a2 =>
      rcases phil_τSTr_a2 hrest with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    | ab_b2 =>
      rcases phil_τSTr_b2 hrest with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem phil_τSTr_pp {s : PhilState} (h : philLTS.τSTr .pp s) :
    s = .pp ∨ s = .a1 ∨ s = .b1 := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact Or.inl heq.symm
  | inr hs =>
    obtain ⟨_, htr, hrest⟩ := hs
    cases htr with
    | pp_a1 => exact Or.inr (Or.inl (phil_τSTr_a1 hrest))
    | pp_b1 => exact Or.inr (Or.inr (phil_τSTr_b1 hrest))

private theorem phil_τSTr_pc {s : PhilState} (h : philLTS.τSTr .pc s) :
    s = .pc ∨ s = .a1 ∨ s = .b1 := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact Or.inl heq.symm
  | inr hs =>
    obtain ⟨_, htr, hrest⟩ := hs
    cases htr with
    | pc_a1 => exact Or.inr (Or.inl (phil_τSTr_a1 hrest))
    | pc_b1 => exact Or.inr (Or.inr (phil_τSTr_b1 hrest))

private theorem phil_sTr_a2_no_bEats {s : PhilState} (h : philLTS.STr .a2 .bEats s) : False := by
  cases h with
  | tr h₁ htr _ =>
    rcases phil_τSTr_a2 h₁ with rfl | rfl <;> cases htr

private theorem phil_sTr_a3_no_bEats {s : PhilState} (h : philLTS.STr .a3 .bEats s) : False := by
  cases h with
  | tr h₁ htr _ =>
    rw [phil_τSTr_a3 h₁] at htr; cases htr

private theorem phil_sTr_b2_no_aEats {s : PhilState} (h : philLTS.STr .b2 .aEats s) : False := by
  cases h with
  | tr h₁ htr _ =>
    rcases phil_τSTr_b2 h₁ with rfl | rfl <;> cases htr

private theorem phil_sTr_b3_no_aEats {s : PhilState} (h : philLTS.STr .b3 .aEats s) : False := by
  cases h with
  | tr h₁ htr _ =>
    rw [phil_τSTr_b3 h₁] at htr; cases htr

/-- Example 1 (Section 2.2): `P_p ⪯_WS P_c` via the weak simulation `{(p, p)} ∪ {(P_p, P_c)}`. -/
theorem phil_pp_weakSim_pc : WeakSimPreorder philLTS .pp .pc := by
  refine ⟨fun x y ↦ x = y ∨ (x = .pp ∧ y = .pc), Or.inr ⟨rfl, rfl⟩, ?_⟩
  rintro x y (rfl | ⟨rfl, rfl⟩) α x' htr
  · exact ⟨x', STr.single htr, Or.inl rfl⟩
  · cases htr with
    | pp_a1 => exact ⟨.a1, STr.single .pc_a1, Or.inl rfl⟩
    | pp_b1 => exact ⟨.b1, STr.single .pc_b1, Or.inl rfl⟩

/-- Example 1 (Section 2.2): `¬(P_c ⪯_WS P_p)`, because `P_c →op AB` enables both `aEats` and
`bEats` weakly, whereas no `op`-successor of `P_p` does. -/
theorem phil_not_pc_weakSim_pp : ¬WeakSimPreorder philLTS .pc .pp := by
  rintro ⟨R, hpc, hsim⟩
  obtain ⟨q', hq'op, hRab⟩ := hsim hpc .op .ab .pc_ab
  have hsat := IsSimulation.isSimulation_saturate_left hsim
  have hab_a : philLTS.STr .ab .aEats .stop :=
    .tr (Relation.ReflTransGen.head .ab_a2 (.single .a2_a3)) .a3_stop .refl
  have hab_b : philLTS.STr .ab .bEats .stop :=
    .tr (Relation.ReflTransGen.head .ab_b2 (.single .b2_b3)) .b3_stop .refl
  obtain ⟨qa, hqa, _⟩ := hsat hRab .aEats .stop hab_a
  obtain ⟨qb, hqb, _⟩ := hsat hRab .bEats .stop hab_b
  cases hq'op with
  | tr h₁ htr h₂ =>
    rcases phil_τSTr_pp h₁ with rfl | rfl | rfl
    · cases htr
    · cases htr with
      | a1_a2 =>
        rcases phil_τSTr_a2 h₂ with rfl | rfl
        · exact phil_sTr_a2_no_bEats hqb
        · exact phil_sTr_a3_no_bEats hqb
    · cases htr with
      | b1_b2 =>
        rcases phil_τSTr_b2 h₂ with rfl | rfl
        · exact phil_sTr_b2_no_aEats hqa
        · exact phil_sTr_b3_no_aEats hqa

/-- Example 1 (Section 2.2): `P_c` and `P_p` are neither weakly similar nor weakly bisimilar. -/
theorem phil_not_homWeakBisimilar : ¬HomWeakBisimilarity philLTS .pc .pp :=
  fun h ↦ phil_not_pc_weakSim_pp (homWeakBisimilarity_imp_weakSimilar h).left

/-- The contrasimulation `R_cp ∪ id` from Figure 1. -/
def philContrasimRel (x y : PhilState) : Prop :=
  x = y ∨ (x = .pc ∧ y = .pp) ∨ (x = .pp ∧ y = .pc) ∨ (x = .a2 ∧ y = .ab) ∨ (x = .b2 ∧ y = .ab)

/-- Helper: every weak word step from `P_c` is either an empty-word step to `{pc, a1, b1}`, or
`[op]` to `{ab, a2, a3, b2, b3}`, or a weak word step already matched by `P_p`. -/
private theorem phil_pc_step_match {w : List (VisibleAction PhilAction)} {p' : PhilState}
    (h : WeakWordStep philLTS .pc w p') :
    ∃ q', WeakWordStep philLTS .pp w q' ∧ philContrasimRel q' p' := by
  cases w with
  | nil =>
    rcases phil_τSTr_pc (weakWordStep_nil_iff.mp h) with rfl | rfl | rfl
    · exact ⟨.pp, WeakWordStep.refl philLTS .pp, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨.a1, weakWordStep_nil_iff.mpr (.single .pp_a1), Or.inl rfl⟩
    · exact ⟨.b1, weakWordStep_nil_iff.mpr (.single .pp_b1), Or.inl rfl⟩
  | cons a rest =>
    rcases a with ⟨a, ha⟩
    obtain ⟨p₁, hstr, hrest⟩ := weakWordStep_cons_iff.mp h
    cases hstr with
    | refl => exact absurd rfl ha
    | tr h₁ htr h₂ =>
      rcases phil_τSTr_pc h₁ with rfl | rfl | rfl
      · cases htr with
        | pc_a1 => exact absurd rfl ha
        | pc_b1 => exact absurd rfl ha
        | pc_ab =>
          -- `⟨.op, ha⟩ = opAct`, and `p₁` is reachable by `τ*` from `ab`
          have hpp_a2 : philLTS.STr .pp PhilAction.op .a2 := .tr (.single .pp_a1) .a1_a2 .refl
          have hpp_b2 : philLTS.STr .pp PhilAction.op .b2 := .tr (.single .pp_b1) .b1_b2 .refl
          cases rest with
          | nil =>
            have hτ : philLTS.τSTr .ab p' := h₂.trans (weakWordStep_nil_iff.mp hrest)
            rcases phil_τSTr_ab hτ with rfl | rfl | rfl | rfl | rfl
            · exact ⟨.a2, weakWordStep_singleton_iff.mpr hpp_a2,
                Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
            · exact ⟨.a2, weakWordStep_singleton_iff.mpr hpp_a2, Or.inl rfl⟩
            · exact ⟨.a3, weakWordStep_singleton_iff.mpr
                (.tr (.single .pp_a1) .a1_a2 (.single .a2_a3)), Or.inl rfl⟩
            · exact ⟨.b2, weakWordStep_singleton_iff.mpr hpp_b2, Or.inl rfl⟩
            · exact ⟨.b3, weakWordStep_singleton_iff.mpr
                (.tr (.single .pp_b1) .b1_b2 (.single .b2_b3)), Or.inl rfl⟩
          | cons b rest' =>
            rcases b with ⟨b, hb⟩
            obtain ⟨p₂, hstr₂, hrest₂⟩ := weakWordStep_cons_iff.mp hrest
            have hab_p₂ : philLTS.STr .ab b p₂ :=
              STr.comp ((philLTS.sTr_τSTr_iff).mpr h₂) hstr₂ .refl
            cases hab_p₂ with
            | refl => exact absurd rfl hb
            | tr hτ₁ htr₂ hτ₂ =>
              rcases phil_τSTr_ab hτ₁ with rfl | rfl | rfl | rfl | rfl
              · cases htr₂ <;> exact absurd rfl hb
              · cases htr₂; exact absurd rfl hb
              · cases htr₂ with
                | a3_stop =>
                  have ha2_p₂ : philLTS.STr .a2 PhilAction.aEats p₂ :=
                    .tr (.single .a2_a3) .a3_stop hτ₂
                  exact ⟨p', weakWordStep_cons_iff.mpr
                    ⟨.a2, hpp_a2, weakWordStep_cons_iff.mpr ⟨p₂, ha2_p₂, hrest₂⟩⟩, Or.inl rfl⟩
              · cases htr₂; exact absurd rfl hb
              · cases htr₂ with
                | b3_stop =>
                  have hb2_p₂ : philLTS.STr .b2 PhilAction.bEats p₂ :=
                    .tr (.single .b2_b3) .b3_stop hτ₂
                  exact ⟨p', weakWordStep_cons_iff.mpr
                    ⟨.b2, hpp_b2, weakWordStep_cons_iff.mpr ⟨p₂, hb2_p₂, hrest₂⟩⟩, Or.inl rfl⟩
      · exact ⟨p', weakWordStep_cons_iff.mpr
          ⟨p₁, .tr (.single .pp_a1) htr h₂, hrest⟩, Or.inl rfl⟩
      · exact ⟨p', weakWordStep_cons_iff.mpr
          ⟨p₁, .tr (.single .pp_b1) htr h₂, hrest⟩, Or.inl rfl⟩

/-- Figure 1: `philContrasimRel` (`R_cp ∪ id`) is a
contrasimulation on `philLTS`. -/
theorem philContrasimRel_isContrasimulation :
    IsContrasimulation philLTS philContrasimRel := by
  rw [isContrasimulation_iff]
  rintro p q (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) w p' hpw
  · exact ⟨p', hpw, Or.inl rfl⟩
  · exact phil_pc_step_match hpw
  · cases w with
    | nil =>
      rcases phil_τSTr_pp (weakWordStep_nil_iff.mp hpw) with rfl | rfl | rfl
      · exact ⟨.pc, WeakWordStep.refl philLTS .pc, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨.a1, weakWordStep_nil_iff.mpr (.single .pc_a1), Or.inl rfl⟩
      · exact ⟨.b1, weakWordStep_nil_iff.mpr (.single .pc_b1), Or.inl rfl⟩
    | cons a rest =>
      rcases a with ⟨a, ha⟩
      obtain ⟨p₁, hstr, hrest⟩ := weakWordStep_cons_iff.mp hpw
      cases hstr with
      | refl => exact absurd rfl ha
      | tr h₁ htr h₂ =>
        rcases phil_τSTr_pp h₁ with rfl | rfl | rfl
        · cases htr <;> exact absurd rfl ha
        · exact ⟨p', weakWordStep_cons_iff.mpr
            ⟨p₁, .tr (.single .pc_a1) htr h₂, hrest⟩, Or.inl rfl⟩
        · exact ⟨p', weakWordStep_cons_iff.mpr
            ⟨p₁, .tr (.single .pc_b1) htr h₂, hrest⟩, Or.inl rfl⟩
  · exact ⟨p', hpw.of_τSTr_left (.single .ab_a2), Or.inl rfl⟩
  · exact ⟨p', hpw.of_τSTr_left (.single .ab_b2), Or.inl rfl⟩

/-- Example 1 (Section 2.2): `P_c` and `P_p` are contrasimilar
(`P_c ~_C P_p`), even though `P_c` is not weakly simulated by `P_p`. -/
theorem phil_contrasimilar : Contrasimilar philLTS .pc .pp :=
  Contrasimilar.mk
    (ContrasimPreorder.mk philContrasimRel (Or.inr (Or.inl ⟨rfl, rfl⟩))
      philContrasimRel_isContrasimulation)
    (ContrasimPreorder.mk philContrasimRel (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      philContrasimRel_isContrasimulation)

/-- Example 4 (Section 3.2): the defender wins the contrasimulation set game
`G_C[(P_c, {P_p})_a]`. -/
theorem phil_defenderWins_pc_pp :
    (contrasimSetGame philLTS).DefenderWins (.attacker .pc {.pp}) :=
  defenderWins_contrasimSetGame_iff_contrasimPreorder.mpr phil_contrasimilar.left

/-- Example 2 (Section 2.4): `¬(P_c ⪯_C P_l)`. -/
theorem phil_not_pc_contrasim_pl : ¬ContrasimPreorder philLTS .pc .pl := by
  intro hpre
  obtain ⟨R, hpc, hR⟩ := contrasimPreorder_iff.mp hpre
  obtain ⟨q₁, hq₁, hR₁⟩ := hR.step hpc [] .a1 (weakWordStep_nil_iff.mpr (.single .pc_a1))
  have hq₁_eq : q₁ = .pl := phil_τSTr_pl (weakWordStep_nil_iff.mp hq₁)
  subst hq₁_eq
  have hpl_step : WeakWordStep philLTS .pl [opAct, bEatsAct] .stop := by
    rw [weakWordStep_cons_iff]
    refine ⟨.ab, STr.single .pl_ab, weakWordStep_singleton_iff.mpr ?_⟩
    exact .tr (Relation.ReflTransGen.head .ab_b2 (.single .b2_b3)) .b3_stop .refl
  obtain ⟨q₂, hq₂, _⟩ := hR.step hR₁ [opAct, bEatsAct] .stop hpl_step
  obtain ⟨p₁, hstr₁, hrest₁⟩ := weakWordStep_cons_iff.mp hq₂
  have hstr₂ : philLTS.STr p₁ .bEats q₂ := weakWordStep_singleton_iff.mp hrest₁
  cases hstr₁ with
  | tr h₁ htr h₂ =>
    rw [phil_τSTr_a1 h₁] at htr
    cases htr with
    | a1_a2 =>
      rcases phil_τSTr_a2 h₂ with rfl | rfl
      · exact phil_sTr_a2_no_bEats hstr₂
      · exact phil_sTr_a3_no_bEats hstr₂

/-- Example 2 via Theorem 1 & determinacy: the attacker wins `G_C[(P_c, {P_l})_a]`. -/
theorem phil_attackerWins_pc_pl :
    (contrasimSetGame philLTS).AttackerWins (.attacker .pc {.pl}) := by
  rcases (contrasimSetGame philLTS).simpleGame_determined (.attacker .pc {.pl}) with hd | ha
  · exact absurd (defenderWins_contrasimSetGame_iff_contrasimPreorder.mp hd)
      phil_not_pc_contrasim_pl
  · exact ha

/-! ## Example 3: Instable Choice and `n`-Step Generalization (Figures 2b & 2c) -/

/-- Single-step approximation of contrasimulation using weak single steps `p =α̂=> p'`
(Section 2.4, discussed in `\label{exa:instable-choice}`). -/
def IsSingleStepContrasimulation {State Label : Type*} [HasTau Label] (lts : LTS State Label)
    (R : State → State → Prop) : Prop :=
  ∀ ⦃p q⦄, R p q → ∀ α p', lts.STr p α p' → ∃ q', lts.STr q α q' ∧ R q' p'

/-- Bounded-length (`≤ k`) word contrasimulation (Section 2.4, Figure 2c). -/
def IsBoundedWordContrasimulation {State Label : Type*} [HasTau Label] (lts : LTS State Label)
    (k : ℕ) (R : State → State → Prop) : Prop :=
  ∀ ⦃p q⦄, R p q → ∀ (w : List (VisibleAction Label)) (p' : State),
    w.length ≤ k → WeakWordStep lts p w p' → ∃ q', WeakWordStep lts q w q' ∧ R q' p'

/-- States of the Instable Choice LTS (Example 3, Figure 2b). -/
inductive InstableState where
  /-- Process `P_ab = op.(aEats + τ.bEats)`. -/
  | pab
  /-- Process `P_b = op.bEats`. -/
  | pb
  /-- Instable intermediate state `aEats + τ.bEats`. -/
  | a1
  /-- Stable intermediate state `bEats`. -/
  | b1
  /-- Deadlock state `0`. -/
  | stop
  deriving DecidableEq

/-- Transitions of the Instable Choice LTS (Figure 2b). -/
inductive InstableTr : InstableState → PhilAction → InstableState → Prop where
  | pab_a1 : InstableTr .pab .op .a1
  | a1_stop : InstableTr .a1 .aEats .stop
  | pb_b1 : InstableTr .pb .op .b1
  | b1_stop : InstableTr .b1 .bEats .stop
  | a1_b1 : InstableTr .a1 .tau .b1

/-- The Instable Choice LTS (Example 3, Figure 2b). -/
def instableLTS : LTS InstableState PhilAction where
  Tr := InstableTr

private theorem instable_τSTr_cases {x y : InstableState} (h : instableLTS.τSTr x y) :
    x = y ∨ (x = .a1 ∧ y = .b1) := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact Or.inl heq
  | inr hs =>
    obtain ⟨_, htr, hrest⟩ := hs
    cases htr with
    | a1_b1 =>
      cases Relation.ReflTransGen.cases_head hrest with
      | inl heq => exact Or.inr ⟨rfl, heq.symm⟩
      | inr hs' => obtain ⟨_, htr', _⟩ := hs'; cases htr'

/-- Example 3 (Section 2.4): single-step "contrasimulation"
fails to distinguish `P_ab` and `P_b`. -/
theorem instable_singleStepContrasim :
    ∃ R, R .pab .pb ∧ R .pb .pab ∧ IsSingleStepContrasimulation instableLTS R := by
  let R : InstableState → InstableState → Prop := fun p q ↦
    p = q ∨ (p = .pab ∧ q = .pb) ∨ (p = .pb ∧ q = .pab) ∨ (p = .b1 ∧ q = .a1)
  refine ⟨R, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
  rintro p q (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) α p' hstr
  · exact ⟨p', hstr, Or.inl rfl⟩
  · cases hstr with
    | refl => exact ⟨.pb, .refl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    | tr h₁ htr h₂ =>
      rcases instable_τSTr_cases h₁ with rfl | ⟨hcontra, _⟩
      · cases htr with
        | pab_a1 =>
          rcases instable_τSTr_cases h₂ with rfl | ⟨_, rfl⟩
          · exact ⟨.b1, STr.single .pb_b1, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
          · exact ⟨.b1, STr.single .pb_b1, Or.inl rfl⟩
      · cases hcontra
  · cases hstr with
    | refl => exact ⟨.pab, .refl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    | tr h₁ htr h₂ =>
      rcases instable_τSTr_cases h₁ with rfl | ⟨hcontra, _⟩
      · cases htr with
        | pb_b1 =>
          rcases instable_τSTr_cases h₂ with rfl | ⟨hcontra, _⟩
          · exact ⟨.b1, .tr .refl .pab_a1 (.single .a1_b1), Or.inl rfl⟩
          · cases hcontra
      · cases hcontra
  · exact ⟨p', STr.comp (.single .a1_b1) hstr .refl, Or.inl rfl⟩

/-- Example 3 (Section 2.4): `P_ab` is not contrasimulated by `P_b`
(in fact they do not even share the weak trace `[op, aEats]`). -/
theorem instable_not_contrasim : ¬ContrasimPreorder instableLTS .pab .pb := by
  intro hpre
  obtain ⟨R, hpab, hR⟩ := contrasimPreorder_iff.mp hpre
  have hstep : WeakWordStep instableLTS .pab [opAct, aEatsAct] .stop :=
    weakWordStep_cons_iff.mpr
      ⟨.a1, STr.single .pab_a1, weakWordStep_singleton_iff.mpr (STr.single .a1_stop)⟩
  obtain ⟨q', hq', _⟩ := hR.step hpab [opAct, aEatsAct] .stop hstep
  obtain ⟨q₁, hstr₁, hrest₁⟩ := weakWordStep_cons_iff.mp hq'
  have hstr₂ : instableLTS.STr q₁ .aEats q' := weakWordStep_singleton_iff.mp hrest₁
  cases hstr₁ with
  | tr h₁ htr h₂ =>
    rcases instable_τSTr_cases h₁ with rfl | ⟨hcontra, _⟩
    · cases htr with
      | pb_b1 =>
        rcases instable_τSTr_cases h₂ with rfl | ⟨hcontra, _⟩
        · cases hstr₂ with
          | tr h₃ htr₂ _ =>
            rcases instable_τSTr_cases h₃ with rfl | ⟨hcontra, _⟩
            · cases htr₂
            · cases hcontra
        · cases hcontra
    · cases hcontra

/-- States of the generalized `n`-step de-committing LTS (Figure 2c is `n = 3`). -/
inductive GenInstableState (n : ℕ) where
  /-- Left chain states `0, 1, ..., n` (`0` is `P'_ab`). -/
  | aChain (k : Fin (n + 1))
  /-- Right chain states `0, 1, ..., n` (`0` is `P'_b`). -/
  | bChain (k : Fin (n + 1))
  /-- Deadlock state `0`. -/
  | stop
  deriving DecidableEq

/-- Transitions of the generalized `n`-step de-committing LTS (Figure 2c). -/
inductive GenInstableTr (n : ℕ) :
    GenInstableState n → PhilAction → GenInstableState n → Prop where
  | aStep {k : ℕ} (hk : k < n) :
      GenInstableTr n (.aChain ⟨k, by omega⟩) .op (.aChain ⟨k + 1, by omega⟩)
  | aEnd : GenInstableTr n (.aChain ⟨n, Nat.lt_succ_self n⟩) .aEats .stop
  | bStep {k : ℕ} (hk : k < n) :
      GenInstableTr n (.bChain ⟨k, by omega⟩) .op (.bChain ⟨k + 1, by omega⟩)
  | bEnd : GenInstableTr n (.bChain ⟨n, Nat.lt_succ_self n⟩) .bEats .stop
  | decommit {k : ℕ} : 0 < k → (hk : k ≤ n) →
      GenInstableTr n (.aChain ⟨k, by omega⟩) .tau (.bChain ⟨k, by omega⟩)

/-- The generalized `n`-step de-committing LTS (Figure 2c corresponds to `n = 3`). -/
def genInstableLTS (n : ℕ) : LTS (GenInstableState n) PhilAction where
  Tr := GenInstableTr n

private theorem genInstable_τSTr_cases {n : ℕ} {x y : GenInstableState n}
    (h : (genInstableLTS n).τSTr x y) :
    x = y ∨ ∃ (k : ℕ) (_ : 0 < k) (hk : k ≤ n),
      x = .aChain ⟨k, by omega⟩ ∧ y = .bChain ⟨k, by omega⟩ := by
  cases Relation.ReflTransGen.cases_head h with
  | inl heq => exact Or.inl heq
  | inr hs =>
    obtain ⟨_, htr, hrest⟩ := hs
    cases htr with
    | decommit hkpos hk =>
      cases Relation.ReflTransGen.cases_head hrest with
      | inl heq => exact Or.inr ⟨_, hkpos, hk, rfl, heq.symm⟩
      | inr hs' => obtain ⟨_, htr', _⟩ := hs'; cases htr'

private theorem genInstable_bChain_op_steps {n : ℕ} :
    ∀ (m k : ℕ) (hkm : k + m ≤ n),
      WeakWordStep (genInstableLTS n) (.bChain ⟨k, by omega⟩) (List.replicate m opAct)
        (.bChain ⟨k + m, by omega⟩) := by
  intro m
  induction m with
  | zero =>
    intro k _
    exact WeakWordStep.refl (genInstableLTS n) _
  | succ m ih =>
    intro k hkm
    rw [List.replicate_succ, weakWordStep_cons_iff]
    refine ⟨.bChain ⟨k + 1, by omega⟩, STr.single (.bStep (by omega)), ?_⟩
    have h := ih (k + 1) (by omega)
    have hidx : (⟨k + 1 + m, by omega⟩ : Fin (n + 1)) = ⟨k + (m + 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [hidx] at h

private theorem genInstable_aChain_op_steps {n : ℕ} :
    ∀ (m k : ℕ) (hkm : k + m ≤ n),
      WeakWordStep (genInstableLTS n) (.aChain ⟨k, by omega⟩) (List.replicate m opAct)
        (.aChain ⟨k + m, by omega⟩) := by
  intro m
  induction m with
  | zero =>
    intro k _
    exact WeakWordStep.refl (genInstableLTS n) _
  | succ m ih =>
    intro k hkm
    rw [List.replicate_succ, weakWordStep_cons_iff]
    refine ⟨.aChain ⟨k + 1, by omega⟩, STr.single (.aStep (by omega)), ?_⟩
    have h := ih (k + 1) (by omega)
    have hidx : (⟨k + 1 + m, by omega⟩ : Fin (n + 1)) = ⟨k + (m + 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [hidx] at h

private theorem genInstable_from_bChain {n : ℕ} {w : List (VisibleAction PhilAction)}
    {k : ℕ} {hk : k ≤ n} {y : GenInstableState n}
    (hw : WeakWordStep (genInstableLTS n) (.bChain ⟨k, by omega⟩) w y) :
    (∃ (hle : k + w.length ≤ n), w = List.replicate w.length opAct ∧
      y = .bChain ⟨k + w.length, by omega⟩) ∨
    (w = List.replicate (n - k) opAct ++ [bEatsAct] ∧ y = .stop) := by
  induction w generalizing k with
  | nil =>
    rcases genInstable_τSTr_cases (weakWordStep_nil_iff.mp hw) with heq | ⟨_, _, _, hc, _⟩
    · exact Or.inl ⟨by omega, rfl, heq.symm⟩
    · cases hc
  | cons a rest ih =>
    rcases a with ⟨a, ha⟩
    obtain ⟨mid, hstr, hrest⟩ := weakWordStep_cons_iff.mp hw
    cases hstr with
    | refl => exact absurd rfl ha
    | tr h₁ htr h₂ =>
      rcases genInstable_τSTr_cases h₁ with rfl | ⟨_, _, _, hc, _⟩
      · cases htr with
        | bStep hlt =>
          rcases genInstable_τSTr_cases h₂ with rfl | ⟨_, _, _, hc, _⟩
          · have ha_eq : (⟨.op, ha⟩ : VisibleAction PhilAction) = opAct := Subtype.ext rfl
            rcases ih (k := _ + 1) (hk := by omega) hrest with ⟨hle, hrep, hy⟩ | ⟨hrep, hy⟩
            · left
              refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
              · rw [List.length_cons, List.replicate_succ, ← hrep, ha_eq]
              · simp only [hy, List.length_cons]
                congr 1; exact Fin.ext (by dsimp only; omega)
            · right
              refine ⟨?_, hy⟩
              have hsub : n - k = (n - (k + 1)) + 1 := by omega
              rw [hsub, List.replicate_succ, List.cons_append, hrep, ha_eq]
          · cases hc
        | bEnd =>
          rcases genInstable_τSTr_cases h₂ with rfl | ⟨_, _, _, hc, _⟩
          · have ha_eq : (⟨.bEats, ha⟩ : VisibleAction PhilAction) = bEatsAct := Subtype.ext rfl
            cases rest with
            | nil =>
              rcases genInstable_τSTr_cases (weakWordStep_nil_iff.mp hrest) with
                rfl | ⟨_, _, _, hc, _⟩
              · right
                simp only [ha_eq, Nat.sub_self, List.replicate_zero, List.nil_append, and_self]
              · cases hc
            | cons b rest' =>
              rcases b with ⟨b, hb⟩
              obtain ⟨_, hstr₂, _⟩ := weakWordStep_cons_iff.mp hrest
              cases hstr₂ with
              | refl => exact absurd rfl hb
              | tr h₃ htr₂ _ =>
                rcases genInstable_τSTr_cases h₃ with rfl | ⟨_, _, _, hc, _⟩
                · cases htr₂
                · cases hc
          · cases hc
      · cases hc

private theorem genInstable_from_aChain_short {n : ℕ} {w : List (VisibleAction PhilAction)}
    {k : ℕ} {hk : k ≤ n} {y : GenInstableState n}
    (hlen : k + w.length ≤ n)
    (hw : WeakWordStep (genInstableLTS n) (.aChain ⟨k, by omega⟩) w y) :
    w = List.replicate w.length opAct ∧
      (y = .aChain ⟨k + w.length, by omega⟩ ∨
        (0 < k + w.length ∧ y = .bChain ⟨k + w.length, by omega⟩)) := by
  induction w generalizing k with
  | nil =>
    rcases genInstable_τSTr_cases (weakWordStep_nil_iff.mp hw) with heq | ⟨j, hjpos, _, hc, hy⟩
    · exact ⟨rfl, Or.inl heq.symm⟩
    · cases hc
      exact ⟨rfl, Or.inr ⟨by simpa using hjpos, by simpa using hy⟩⟩
  | cons a rest ih =>
    rcases a with ⟨a, ha⟩
    obtain ⟨mid, hstr, hrest⟩ := weakWordStep_cons_iff.mp hw
    cases hstr with
    | refl => exact absurd rfl ha
    | tr h₁ htr h₂ =>
      rcases genInstable_τSTr_cases h₁ with rfl | ⟨j, hjpos, hjle, hc, hmid₁⟩
      · cases htr with
        | decommit _ _ => exact absurd rfl ha
        | aStep hlt =>
          have ha_eq : (⟨.op, ha⟩ : VisibleAction PhilAction) = opAct := Subtype.ext rfl
          rcases genInstable_τSTr_cases h₂ with rfl | ⟨j, hjpos, hjle, hc, rfl⟩
          · obtain ⟨hrep, hy⟩ := ih (k := _ + 1) (hk := by omega)
              (by simp only [List.length_cons] at hlen; omega) hrest
            refine ⟨by rw [List.length_cons, List.replicate_succ, ← hrep, ha_eq], ?_⟩
            rcases hy with hy | ⟨hpos, hy⟩
            · left; simp only [hy, List.length_cons]; congr 1; exact Fin.ext (by dsimp only; omega)
            · right
              refine ⟨by simp only [List.length_cons]; omega, ?_⟩
              simp only [hy, List.length_cons]; congr 1; exact Fin.ext (by dsimp only; omega)
          · cases hc
            rcases genInstable_from_bChain (hk := hjle) hrest with ⟨_, hrep, hy⟩ | ⟨hrep, _⟩
            · refine ⟨by rw [List.length_cons, List.replicate_succ, ← hrep, ha_eq],
                Or.inr ⟨?_, ?_⟩⟩
              · simp only [List.length_cons]; omega
              · simp only [hy, List.length_cons]; congr 1; exact Fin.ext (by dsimp only; omega)
            · have := congrArg List.length hrep
              simp only [List.length_append, List.length_replicate, List.length_singleton] at this
              simp only [List.length_cons] at hlen
              omega
        | aEnd =>
          simp only [List.length_cons] at hlen
          omega
      · cases hc
        rw [hmid₁] at htr
        cases htr with
        | bStep hlt =>
          have ha_eq : (⟨.op, ha⟩ : VisibleAction PhilAction) = opAct := Subtype.ext rfl
          rcases genInstable_τSTr_cases h₂ with rfl | ⟨_, _, _, hc', _⟩
          · rcases genInstable_from_bChain (hk := by omega) hrest with ⟨_, hrep, hy⟩ | ⟨hrep, _⟩
            · refine ⟨by rw [List.length_cons, List.replicate_succ, ← hrep, ha_eq],
                Or.inr ⟨?_, ?_⟩⟩
              · simp only [List.length_cons]; omega
              · simp only [hy, List.length_cons]; congr 1; exact Fin.ext (by dsimp only; omega)
            · have := congrArg List.length hrep
              simp only [List.length_append, List.length_replicate, List.length_singleton] at this
              simp only [List.length_cons] at hlen
              omega
          · cases hc'
        | bEnd =>
          simp only [List.length_cons] at hlen
          omega

/-- Generalized Example 3 (Figure 2c): for every `n`,
`n`-step bounded word contrasimulation fails to distinguish `P'_ab` (`aChain 0`) and `P'_b`
(`bChain 0`). -/
theorem genInstable_boundedWordContrasim (n : ℕ) :
    ∃ R, R (.aChain ⟨0, Nat.zero_lt_succ n⟩) (.bChain ⟨0, Nat.zero_lt_succ n⟩) ∧
      IsBoundedWordContrasimulation (genInstableLTS n) n R := by
  let R : GenInstableState n → GenInstableState n → Prop := fun p q ↦
    p = q ∨
    (p = .aChain ⟨0, Nat.zero_lt_succ n⟩ ∧ q = .bChain ⟨0, Nat.zero_lt_succ n⟩) ∨
    (p = .bChain ⟨0, Nat.zero_lt_succ n⟩ ∧ q = .aChain ⟨0, Nat.zero_lt_succ n⟩) ∨
    ∃ (k : ℕ) (_ : 0 < k) (hk : k ≤ n),
      p = .bChain ⟨k, by omega⟩ ∧ q = .aChain ⟨k, by omega⟩
  refine ⟨R, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
  rintro p q (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨k, hkpos, hk, rfl, rfl⟩) w p' hlen hpw
  · exact ⟨p', hpw, Or.inl rfl⟩
  · obtain ⟨hrep, hy⟩ := genInstable_from_aChain_short (k := 0) (hk := Nat.zero_le n)
      (by simpa using hlen) hpw
    have hb_rep : WeakWordStep (genInstableLTS n) (.bChain ⟨0, Nat.zero_lt_succ n⟩)
        (List.replicate w.length opAct) (.bChain ⟨w.length, by omega⟩) := by
      simpa using genInstable_bChain_op_steps (n := n) w.length 0 (by omega)
    have hb : WeakWordStep (genInstableLTS n) (.bChain ⟨0, Nat.zero_lt_succ n⟩) w
        (.bChain ⟨w.length, by omega⟩) :=
      Eq.mpr (congrArg (fun u ↦ WeakWordStep (genInstableLTS n) _ u _) hrep) hb_rep
    rcases hy with rfl | ⟨_, rfl⟩
    · refine ⟨.bChain ⟨w.length, by omega⟩, hb, ?_⟩
      by_cases h0 : w.length = 0
      · exact Or.inr (Or.inr (Or.inl
          ⟨by congr 1; exact Fin.ext (by dsimp only; omega),
           by congr 1; exact Fin.ext (by dsimp only; omega)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨w.length, by omega, hlen, rfl,
          by congr 1; exact Fin.ext (by dsimp only; omega)⟩))
    · exact ⟨.bChain ⟨w.length, by omega⟩, hb,
        Or.inl (by congr 1; exact Fin.ext (by dsimp only; omega))⟩
  · rcases genInstable_from_bChain (hk := Nat.zero_le n) hpw with ⟨hle, hrep, rfl⟩ | ⟨hrep, rfl⟩
    · by_cases h0 : w.length = 0
      · have hwnil : w = [] := List.eq_nil_of_length_eq_zero h0
        subst hwnil
        exact ⟨.aChain ⟨0, Nat.zero_lt_succ n⟩, WeakWordStep.refl (genInstableLTS n) _,
          Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · have ha_rep : WeakWordStep (genInstableLTS n) (.aChain ⟨0, Nat.zero_lt_succ n⟩)
            (List.replicate w.length opAct) (.aChain ⟨w.length, by omega⟩) := by
          simpa using genInstable_aChain_op_steps (n := n) w.length 0 (by omega)
        have ha : WeakWordStep (genInstableLTS n) (.aChain ⟨0, Nat.zero_lt_succ n⟩) w
            (.aChain ⟨w.length, by omega⟩) :=
          Eq.mpr (congrArg (fun u ↦ WeakWordStep (genInstableLTS n) _ u _) hrep) ha_rep
        have ha_b : WeakWordStep (genInstableLTS n) (.aChain ⟨0, Nat.zero_lt_succ n⟩) w
            (.bChain ⟨w.length, by omega⟩) :=
          ha.of_τSTr_right (.single (.decommit (by omega) hlen))
        exact ⟨.bChain ⟨w.length, by omega⟩, ha_b,
          Or.inl (by congr 1; exact Fin.ext (by dsimp only; omega))⟩
    · have := congrArg List.length hrep
      simp only [List.length_append, List.length_replicate, List.length_singleton,
        Nat.sub_zero] at this
      omega
  · exact ⟨p', hpw.of_τSTr_left (.single (.decommit hkpos hk)), Or.inl rfl⟩

/-- Generalized Example 3 (Figure 2c): for every `n`,
`P'_ab` is not contrasimulated by `P'_b` (distinguished by the `(n + 1)`-letter word
`op^n · aEats`). -/
theorem genInstable_not_contrasim (n : ℕ) :
    ¬ContrasimPreorder (genInstableLTS n)
      (.aChain ⟨0, Nat.zero_lt_succ n⟩) (.bChain ⟨0, Nat.zero_lt_succ n⟩) := by
  intro hpre
  obtain ⟨R, hrel, hR⟩ := contrasimPreorder_iff.mp hpre
  have hstep : WeakWordStep (genInstableLTS n) (.aChain ⟨0, Nat.zero_lt_succ n⟩)
      (List.replicate n opAct ++ [aEatsAct]) .stop := by
    rw [weakWordStep_concat_iff]
    refine ⟨.aChain ⟨n, Nat.lt_succ_self n⟩, ?_, STr.single .aEnd⟩
    simpa using genInstable_aChain_op_steps (n := n) n 0 (by omega)
  obtain ⟨q', hq', _⟩ := hR.step hrel (List.replicate n opAct ++ [aEatsAct]) .stop hstep
  rcases genInstable_from_bChain (hk := Nat.zero_le n) hq' with ⟨hle, _, _⟩ | ⟨hrep, _⟩
  · simp only [List.length_append, List.length_replicate, List.length_singleton] at hle
    omega
  · have hlast := congrArg List.getLast? hrep
    simp only [Nat.sub_zero, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast?_singleton, Option.some.injEq] at hlast
    have hval := congrArg Subtype.val hlast
    exact absurd hval (by decide)

/-! ## Non-Degenerate `τ`-Free Branching Witness (Section 2.3) -/

/-- States of a `τ`-free branching LTS comparing `op.(aEats + bEats)` and `op.aEats + op.bEats`. -/
inductive TauFreeState where
  /-- `op.(aEats + bEats)`. -/
  | p1
  /-- `aEats + bEats`. -/
  | p2
  /-- `op.aEats + op.bEats`. -/
  | q1
  /-- `aEats`. -/
  | q2a
  /-- `bEats`. -/
  | q2b
  /-- Deadlock state `0`. -/
  | stop
  deriving DecidableEq

/-- Transitions of the `τ`-free branching witness LTS (zero `τ`-transitions). -/
inductive TauFreeTr : TauFreeState → PhilAction → TauFreeState → Prop where
  | p1_p2 : TauFreeTr .p1 .op .p2
  | p2_a : TauFreeTr .p2 .aEats .stop
  | p2_b : TauFreeTr .p2 .bEats .stop
  | q1_a : TauFreeTr .q1 .op .q2a
  | q1_b : TauFreeTr .q1 .op .q2b
  | q2a_stop : TauFreeTr .q2a .aEats .stop
  | q2b_stop : TauFreeTr .q2b .bEats .stop

/-- The `τ`-free branching LTS witnessing Lemma `\label{lem:contrasim-weakest-bisim}`. -/
def tauFreeLTS : LTS TauFreeState PhilAction where
  Tr := TauFreeTr

/-- `tauFreeLTS` has no `τ`-transitions. -/
theorem tauFreeLTS_no_tau (x y : TauFreeState) : ¬tauFreeLTS.Tr x HasTau.τ y := by
  intro h
  cases h

/-- In `tauFreeLTS`, `q1` (`op.aEats + op.bEats`) is weakly simulated by `p1`
(`op.(aEats + bEats)`), yet `¬(q1 ⪯_C p1)` because contrasimulation on `τ`-free systems
collapses to strong bisimulation (Section 2.3). -/
theorem tauFree_weakSim_but_not_contrasim :
    WeakSimPreorder tauFreeLTS .q1 .p1 ∧ ¬ContrasimPreorder tauFreeLTS .q1 .p1 := by
  constructor
  · refine ⟨fun x y ↦ x = y ∨ (x = .q1 ∧ y = .p1) ∨ (x = .q2a ∧ y = .p2) ∨ (x = .q2b ∧ y = .p2),
      Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    rintro x y (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) α x' htr
    · exact ⟨x', STr.single htr, Or.inl rfl⟩
    · cases htr with
      | q1_a => exact ⟨.p2, STr.single .p1_p2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      | q1_b => exact ⟨.p2, STr.single .p1_p2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · cases htr with
      | q2a_stop => exact ⟨.stop, STr.single .p2_a, Or.inl rfl⟩
    · cases htr with
      | q2b_stop => exact ⟨.stop, STr.single .p2_b, Or.inl rfl⟩
  · intro hpre
    rw [contrasimPreorder_eq_homBisimilarity_of_no_tau tauFreeLTS_no_tau] at hpre
    obtain ⟨R, hq1p1, hR⟩ := hpre
    obtain ⟨q', hq'tr, hRq'p2⟩ := (hR hq1p1 .op).2 .p2 .p1_p2
    cases hq'tr with
    | q1_a =>
      obtain ⟨_, htr_b, _⟩ := (hR hRq'p2 .bEats).2 .stop .p2_b
      cases htr_b
    | q1_b =>
      obtain ⟨_, htr_a, _⟩ := (hR hRq'p2 .aEats).2 .stop .p2_a
      cases htr_a

end Papers.arxiv_2108_10492
