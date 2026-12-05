module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Lapauw, Maurice Bruynooghe, Marc
   Denecker, "Justifications and a Reconstruction of Parity Game Solving Algorithms",
   arXiv:2102.01440v1, https://arxiv.org/abs/2102.01440v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01440.PriorityPromotion
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Worked Examples and Non-Vacuity Witnesses

This module formalizes Examples 1 and 2 (`ex:first`, lines 275–288; `ex:second`, lines 576–584)
of Ruben Lapauw, Maurice Bruynooghe, and Marc Denecker, *Justifications and a Reconstruction of
Parity Game Solving Algorithms* (`arXiv:2102.01440v1`), together with concrete non-degenerate
witnesses certifying that all headline structures, invariants, and solver theorems are jointly
inhabited on nontrivial multi-vertex parity games.

## Main definitions

- `Papers.arxiv_2102_01440.ExampleNode`: the six-vertex domain `{a, b, c, d, e, f}` of
  Examples 1 and 2.
- `Papers.arxiv_2102_01440.exampleGame`: the six-node parity game reconstructed from the text
  of Examples 1 and 2 (`Pr = (3, 4, 1, 2, 1, 0)`, owners `(1, 0, 1, 1, 0, 1)`).
- `Papers.arxiv_2102_01440.exampleJust`: the winning but unsafe justification of Figure 1 /
  Figure 3 (`P₀ = {d}`, `P₁ = {a}`).

## Main results

- `Papers.arxiv_2102_01440.example1_solves_ppg`: `exampleJust` is winning and solves its
  induced parametrized parity game (`ex:first`, Figure 1).
- `Papers.arxiv_2102_01440.example1_withdraw_d_solutions`: both adjusted winning justifications
  after withdrawing `d` from the parameters (Figure 2 and the line-287 alternative).
- `Papers.arxiv_2102_01440.example2_safety_necessary`: verifies `jl(b) = 3`, `jl(c) = ⊤`,
  `jl(e) = 2`, `jl(f) = 2`, `¬ exampleJust.Safe` despite winning and default hypotheses, winning
  direct justifications `{(a, b)}` and `{(d, c)}`, and that inserting `{(a, b)}` yields a
  non-winning justification via the Even-won cycle `a, b, a, b, ...` (`ex:second`).
- `Papers.arxiv_2102_01440.exampleGame_solvers_agree`: exact solution of `exampleGame`
  (`a, b` won by Even; `c, d, e, f` won by Odd) matched by all three algorithms.
- `Papers.arxiv_2102_01440.nonvacuity_witness`: non-degenerate joint witnesses for `Safe`,
  `Executable`, `ZielonkaInv`, `PromoteInv`, and `IsClosedRegion` on `exampleGame`.
-/

public section

namespace Papers.arxiv_2102_01440

/-- The six vertices `a, b, c, d, e, f` of Examples 1 and 2 (`ex:first`, `ex:second`). -/
inductive ExampleNode : Type
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

namespace ExampleNode

instance : Fintype ExampleNode where
  elems := {.a, .b, .c, .d, .e, .f}
  complete x := by cases x <;> simp

end ExampleNode

/-- Adjacency relation of the six-node parity game of Examples 1 and 2:
`a → b`, `b → a`, `c → c`, `d → c`, `e → d`, `f → {f, e}`. -/
def exampleAdj : ExampleNode → ExampleNode → Prop
  | .a, w => w = .b
  | .b, w => w = .a
  | .c, w => w = .c
  | .d, w => w = .c
  | .e, w => w = .d
  | .f, w => w = .f ∨ w = .e

/-- The six-node parity game of Examples 1 and 2 (`Pr = (3, 4, 1, 2, 1, 0)`,
`O = (1, 0, 1, 1, 0, 1)`). -/
def exampleGame : ParityGame ExampleNode where
  graph := ⟨exampleAdj⟩
  owner
    | .a => .odd
    | .b => .even
    | .c => .odd
    | .d => .odd
    | .e => .even
    | .f => .odd
  priority
    | .a => 3
    | .b => 4
    | .c => 1
    | .d => 2
    | .e => 1
    | .f => 0
  hasMove v := by
    cases v with
    | a => exact ⟨.b, rfl⟩
    | b => exact ⟨.a, rfl⟩
    | c => exact ⟨.c, rfl⟩
    | d => exact ⟨.c, rfl⟩
    | e => exact ⟨.d, rfl⟩
    | f => exact ⟨.f, Or.inl rfl⟩

/-- Justification edge relation of Figure 1 / Figure 3 top: `a` and `d` are unjustified
parameters, `b → a`, `c → c`, `e → d`, `f → {f, e}`. -/
def exampleJustAdj : ExampleNode → ExampleNode → Prop
  | .a, _ => False
  | .b, w => w = .a
  | .c, w => w = .c
  | .d, _ => False
  | .e, w => w = .d
  | .f, w => w = .f ∨ w = .e

/-- The winning but unsafe justification `J` of Example 1 (Figure 1) and Example 2 (Figure 3 top),
with `P₀ = {d}`, `P₁ = {a}`, `H(a) = H(b) = H(c) = 1`, `H(d) = H(e) = H(f) = 0`. -/
def exampleJust : Justification exampleGame where
  graph := ⟨exampleJustAdj⟩
  le_game u w h := by cases u <;> first | exact False.elim h | exact h
  hyp
    | .a => .odd
    | .b => .odd
    | .c => .odd
    | .d => .even
    | .e => .even
    | .f => .even

private theorem exampleJust_unjustified_a : exampleJust.IsUnjustified .a := by
  rw [Justification.isUnjustified_iff, Justification.isJustified_iff]
  rintro ⟨_, hw⟩; exact hw

private theorem exampleJust_unjustified_d : exampleJust.IsUnjustified .d := by
  rw [Justification.isUnjustified_iff, Justification.isJustified_iff]
  rintro ⟨_, hw⟩; exact hw

private theorem exampleJust_justified_b : exampleJust.IsJustified .b :=
  (Justification.isJustified_iff exampleJust .b).mpr ⟨.a, rfl⟩

private theorem exampleJust_justified_c : exampleJust.IsJustified .c :=
  (Justification.isJustified_iff exampleJust .c).mpr ⟨.c, rfl⟩

private theorem exampleJust_justified_e : exampleJust.IsJustified .e :=
  (Justification.isJustified_iff exampleJust .e).mpr ⟨.d, rfl⟩

private theorem exampleJust_justified_f : exampleJust.IsJustified .f :=
  (Justification.isJustified_iff exampleJust .f).mpr ⟨.f, Or.inl rfl⟩

private theorem exampleJust_reaches_c (x : ExampleNode)
    (h : exampleJust.Reaches .c x) : x = .c := by
  rw [Justification.reaches_iff] at h
  induction h with
  | refl => rfl
  | @tail _ _ _ hadj ih => subst ih; exact hadj

private theorem exampleJust_reaches_b (x : ExampleNode)
    (h : exampleJust.Reaches .b x) : x = .b ∨ x = .a := by
  rw [Justification.reaches_iff] at h
  induction h with
  | refl => exact Or.inl rfl
  | @tail _ _ _ hadj ih =>
    rcases ih with rfl | rfl
    · exact Or.inr hadj
    · exact False.elim hadj

private theorem exampleJust_reaches_e (x : ExampleNode)
    (h : exampleJust.Reaches .e x) : x = .e ∨ x = .d := by
  rw [Justification.reaches_iff] at h
  induction h with
  | refl => exact Or.inl rfl
  | @tail _ _ _ hadj ih =>
    rcases ih with rfl | rfl
    · exact Or.inr hadj
    · exact False.elim hadj

private theorem exampleJust_reaches_f (x : ExampleNode)
    (h : exampleJust.Reaches .f x) : x = .f ∨ x = .e ∨ x = .d := by
  rw [Justification.reaches_iff] at h
  induction h with
  | refl => exact Or.inl rfl
  | @tail _ _ _ hadj ih =>
    rcases ih with rfl | rfl | rfl
    · rcases hadj with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hadj)
    · exact False.elim hadj

private theorem playWinner_altAB (π : Cslib.ωSequence ExampleNode)
    (h : ∀ i : ℕ, π i = if i % 2 = 0 then .a else .b) :
    exampleGame.playWinner π = .even := by
  have hmax : exampleGame.maxInfPriority π = 4 := by
    rw [exampleGame.maxInfPriority_eq_iff]
    refine ⟨Filter.frequently_atTop.mpr fun N ↦ ⟨2 * N + 1, by omega, ?_⟩,
      Filter.eventually_atTop.mpr ⟨0, fun i _ ↦ ?_⟩⟩
    · rw [h (2 * N + 1)]
      simp [exampleGame]
    · rw [h i]
      by_cases hi : i % 2 = 0 <;> simp [hi, exampleGame]
  rw [exampleGame.playWinner_eq, hmax]; rfl

private theorem playWinner_altBA (π : Cslib.ωSequence ExampleNode)
    (h : ∀ i : ℕ, π i = if i % 2 = 0 then .b else .a) :
    exampleGame.playWinner π = .even := by
  have hmax : exampleGame.maxInfPriority π = 4 := by
    rw [exampleGame.maxInfPriority_eq_iff]
    refine ⟨Filter.frequently_atTop.mpr fun N ↦ ⟨2 * N, by omega, ?_⟩,
      Filter.eventually_atTop.mpr ⟨0, fun i _ ↦ ?_⟩⟩
    · rw [h (2 * N)]
      have hev : (2 * N) % 2 = 0 := by omega
      simp [hev, exampleGame]
    · rw [h i]
      by_cases hi : i % 2 = 0 <;> simp [hi, exampleGame]
  rw [exampleGame.playWinner_eq, hmax]; rfl

/-- `exampleJust` is weakly winning. -/
theorem exampleJust_weaklyWinning : exampleJust.WeaklyWinning := by
  rw [Justification.weaklyWinning_iff]
  intro v hv
  cases v with
  | a => exact False.elim ((Justification.isUnjustified_iff _ _).mp exampleJust_unjustified_a hv)
  | d => exact False.elim ((Justification.isUnjustified_iff _ _).mp exampleJust_unjustified_d hv)
  | b =>
    refine ⟨?_, fun w hw ↦ by
      have h : w = .a := (exampleJust.mem_outSet_iff .b w).mp hw
      subst h; rfl⟩
    have hout : exampleJust.outSet .b = { w | exampleGame.graph.Adj .b w } := by
      ext w; rw [exampleJust.mem_outSet_iff]; rfl
    rw [hout]
    exact exampleGame.isDirectJustification_of_owner_ne (by decide)
  | c =>
    refine ⟨?_, fun w hw ↦ by
      have h : w = .c := (exampleJust.mem_outSet_iff .c w).mp hw
      subst h; rfl⟩
    have hout : exampleJust.outSet .c = {.c} := by
      ext w; rw [exampleJust.mem_outSet_iff]; rfl
    rw [hout]
    exact exampleGame.isDirectJustification_of_owner_eq rfl rfl
  | e =>
    refine ⟨?_, fun w hw ↦ by
      have h : w = .d := (exampleJust.mem_outSet_iff .e w).mp hw
      subst h; rfl⟩
    have hout : exampleJust.outSet .e = {.d} := by
      ext w; rw [exampleJust.mem_outSet_iff]; rfl
    rw [hout]
    exact exampleGame.isDirectJustification_of_owner_eq rfl rfl
  | f =>
    refine ⟨?_, fun w hw ↦ by
      rcases (exampleJust.mem_outSet_iff .f w).mp hw with rfl | rfl <;> rfl⟩
    have hout : exampleJust.outSet .f = { w | exampleGame.graph.Adj .f w } := by
      ext w; rw [exampleJust.mem_outSet_iff]; rfl
    rw [hout]
    exact exampleGame.isDirectJustification_of_owner_ne (by decide)

/-- `exampleJust` is a winning justification (`ex:first`, Figure 1). -/
theorem exampleJust_winning : exampleJust.Winning := by
  refine ⟨exampleJust_weaklyWinning, fun π hinf ↦ ?_⟩
  have hadj := (Justification.isInfPath_iff exampleJust π).mp hinf
  cases h0 : π 0 with
  | a => exact False.elim (by have := hadj 0; rw [h0] at this; exact this)
  | d => exact False.elim (by have := hadj 0; rw [h0] at this; exact this)
  | b =>
    have h1 : π 1 = .a := by have := hadj 0; rw [h0] at this; exact this
    exact False.elim (by have := hadj 1; rw [h1] at this; exact this)
  | e =>
    have h1 : π 1 = .d := by have := hadj 0; rw [h0] at this; exact this
    exact False.elim (by have := hadj 1; rw [h1] at this; exact this)
  | c =>
    have hall : ∀ i : ℕ, π i = .c := by
      intro i
      induction i with
      | zero => exact h0
      | succ k ih => have := hadj k; rw [ih] at this; exact this
    have hπ : π = Cslib.ωSequence.const .c := Cslib.ωSequence.ext hall
    rw [hπ, exampleGame.playWinner_const]; rfl
  | f =>
    have hall : ∀ i : ℕ, π i = .f := by
      intro i
      induction i with
      | zero => exact h0
      | succ k ih =>
        have hstep := hadj k
        rw [ih] at hstep
        rcases hstep with hf | he
        · exact hf
        · exfalso
          have h1 : π (k + 2) = .d := by have := hadj (k + 1); rw [he] at this; exact this
          have := hadj (k + 2); rw [h1] at this; exact this
    have hπ : π = Cslib.ωSequence.const .f := Cslib.ωSequence.ext hall
    rw [hπ, exampleGame.playWinner_const]; rfl

/-- Example 1 (`ex:first`, lines 275–285): `exampleJust` induces the parametrized parity game
with `P₀ = {d}` and `P₁ = {a}`, and its induced strategies solve that PPG with winning function
`a, b, c ↦ Odd` and `d, e, f ↦ Even`. -/
theorem example1_solves_ppg :
    exampleJust.inducedPPG.param .a = some .odd ∧
    exampleJust.inducedPPG.param .d = some .even ∧
    exampleJust.inducedPPG.param .b = none ∧
    exampleJust.inducedPPG.param .c = none ∧
    exampleJust.inducedPPG.param .e = none ∧
    exampleJust.inducedPPG.param .f = none ∧
    exampleJust.inducedPPG.IsSolution exampleJust.hyp
      (exampleJust.inducedStrategy exampleJust_weaklyWinning .even)
      (exampleJust.inducedStrategy exampleJust_weaklyWinning .odd) := by
  refine ⟨exampleJust.inducedPPG_param_of_unjustified exampleJust_unjustified_a,
    exampleJust.inducedPPG_param_of_unjustified exampleJust_unjustified_d,
    (exampleJust.inducedPPG_param_eq_none_iff .b).mpr exampleJust_justified_b,
    (exampleJust.inducedPPG_param_eq_none_iff .c).mpr exampleJust_justified_c,
    (exampleJust.inducedPPG_param_eq_none_iff .e).mpr exampleJust_justified_e,
    (exampleJust.inducedPPG_param_eq_none_iff .f).mpr exampleJust_justified_f,
    exampleJust_winning.solves_inducedPPG⟩

/-- Example 1, second part (`ex:first`, lines 286–288, Figure `ex:game_para_2`): withdrawing `d`
from the parameters (`d → c`, won by Odd) admits both adjusted winning justifications described
in the paper: (1) turning `e` and `f` into parameters won by `1`, and (2) turning only `e` into a
parameter won by `0` while keeping `f` justified for `0`. -/
theorem example1_withdraw_d_solutions :
    (∃ J₂ : Justification exampleGame,
      J₂.Winning ∧ J₂.IsJustified .d ∧ J₂.hyp .d = .odd ∧
      J₂.IsUnjustified .e ∧ J₂.hyp .e = .odd ∧
      J₂.IsUnjustified .f ∧ J₂.hyp .f = .odd) ∧
    (∃ J₂' : Justification exampleGame,
      J₂'.Winning ∧ J₂'.IsJustified .d ∧ J₂'.hyp .d = .odd ∧
      J₂'.IsUnjustified .e ∧ J₂'.hyp .e = .even ∧
      J₂'.IsJustified .f ∧ J₂'.hyp .f = .even) := by
  let adj₁ : ExampleNode → ExampleNode → Prop
    | .a, _ => False
    | .b, w => w = .a
    | .c, w => w = .c
    | .d, w => w = .c
    | .e, _ => False
    | .f, _ => False
  let J₂ : Justification exampleGame :=
    { graph := ⟨adj₁⟩
      le_game := fun u w h ↦ by cases u <;> first | exact False.elim h | exact h
      hyp := fun _ ↦ .odd }
  have hJ₂_ww : J₂.WeaklyWinning := by
    rw [Justification.weaklyWinning_iff]
    intro v hv
    cases v with
    | a | e | f =>
      exact False.elim (by obtain ⟨_, hw⟩ := (J₂.isJustified_iff _).mp hv; exact hw)
    | b =>
      refine ⟨?_, fun _ _ ↦ rfl⟩
      have hout : J₂.outSet .b = { w | exampleGame.graph.Adj .b w } := by
        ext w; rw [J₂.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_ne (by decide)
    | c =>
      refine ⟨?_, fun _ _ ↦ rfl⟩
      have hout : J₂.outSet .c = {.c} := by ext w; rw [J₂.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_eq rfl rfl
    | d =>
      refine ⟨?_, fun _ _ ↦ rfl⟩
      have hout : J₂.outSet .d = {.c} := by ext w; rw [J₂.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_eq rfl rfl
  have hJ₂_win : J₂.Winning := by
    refine ⟨hJ₂_ww, fun π hinf ↦ ?_⟩
    have hadj := (Justification.isInfPath_iff J₂ π).mp hinf
    cases h0 : π 0 with
    | a | e | f => exact False.elim (by have := hadj 0; rw [h0] at this; exact this)
    | b =>
      have h1 : π 1 = .a := by have := hadj 0; rw [h0] at this; exact this
      exact False.elim (by have := hadj 1; rw [h1] at this; exact this)
    | c =>
      have hall : ∀ i : ℕ, π i = .c := by
        intro i; induction i with
        | zero => exact h0
        | succ k ih => have := hadj k; rw [ih] at this; exact this
      have hπ : π = Cslib.ωSequence.const .c := Cslib.ωSequence.ext hall
      rw [hπ, exampleGame.playWinner_const]; rfl
    | d =>
      have h1 : π 1 = .c := by have := hadj 0; rw [h0] at this; exact this
      have hall : ∀ i : ℕ, π (i + 1) = .c := by
        intro i; induction i with
        | zero => exact h1
        | succ k ih => have := hadj (k + 1); rw [ih] at this; exact this
      have hdrop : π.drop 1 = Cslib.ωSequence.const .c := Cslib.ωSequence.ext hall
      rw [← exampleGame.playWinner_drop π 1, hdrop, exampleGame.playWinner_const]; rfl
  let adj₂ : ExampleNode → ExampleNode → Prop
    | .a, _ => False
    | .b, w => w = .a
    | .c, w => w = .c
    | .d, w => w = .c
    | .e, _ => False
    | .f, w => w = .f ∨ w = .e
  let J₂' : Justification exampleGame :=
    { graph := ⟨adj₂⟩
      le_game := fun u w h ↦ by cases u <;> first | exact False.elim h | exact h
      hyp := fun | .e => .even | .f => .even | _ => .odd }
  have hJ₂'_ww : J₂'.WeaklyWinning := by
    rw [Justification.weaklyWinning_iff]
    intro v hv
    cases v with
    | a | e =>
      exact False.elim (by obtain ⟨_, hw⟩ := (J₂'.isJustified_iff _).mp hv; exact hw)
    | b =>
      refine ⟨?_, fun w hw ↦ by
        have h : w = .a := (J₂'.mem_outSet_iff .b w).mp hw
        subst h; rfl⟩
      have hout : J₂'.outSet .b = { w | exampleGame.graph.Adj .b w } := by
        ext w; rw [J₂'.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_ne (by decide)
    | c =>
      refine ⟨?_, fun w hw ↦ by
        have h : w = .c := (J₂'.mem_outSet_iff .c w).mp hw
        subst h; rfl⟩
      have hout : J₂'.outSet .c = {.c} := by ext w; rw [J₂'.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_eq rfl rfl
    | d =>
      refine ⟨?_, fun w hw ↦ by
        have h : w = .c := (J₂'.mem_outSet_iff .d w).mp hw
        subst h; rfl⟩
      have hout : J₂'.outSet .d = {.c} := by ext w; rw [J₂'.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_eq rfl rfl
    | f =>
      refine ⟨?_, fun w hw ↦ by
        rcases (J₂'.mem_outSet_iff .f w).mp hw with rfl | rfl <;> rfl⟩
      have hout : J₂'.outSet .f = { w | exampleGame.graph.Adj .f w } := by
        ext w; rw [J₂'.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_ne (by decide)
  have hJ₂'_win : J₂'.Winning := by
    refine ⟨hJ₂'_ww, fun π hinf ↦ ?_⟩
    have hadj := (Justification.isInfPath_iff J₂' π).mp hinf
    cases h0 : π 0 with
    | a | e => exact False.elim (by have := hadj 0; rw [h0] at this; exact this)
    | b =>
      have h1 : π 1 = .a := by have := hadj 0; rw [h0] at this; exact this
      exact False.elim (by have := hadj 1; rw [h1] at this; exact this)
    | c =>
      have hall : ∀ i : ℕ, π i = .c := by
        intro i; induction i with
        | zero => exact h0
        | succ k ih => have := hadj k; rw [ih] at this; exact this
      have hπ : π = Cslib.ωSequence.const .c := Cslib.ωSequence.ext hall
      rw [hπ, exampleGame.playWinner_const]; rfl
    | d =>
      have h1 : π 1 = .c := by have := hadj 0; rw [h0] at this; exact this
      have hall : ∀ i : ℕ, π (i + 1) = .c := by
        intro i; induction i with
        | zero => exact h1
        | succ k ih => have := hadj (k + 1); rw [ih] at this; exact this
      have hdrop : π.drop 1 = Cslib.ωSequence.const .c := Cslib.ωSequence.ext hall
      rw [← exampleGame.playWinner_drop π 1, hdrop, exampleGame.playWinner_const]; rfl
    | f =>
      have hall : ∀ i : ℕ, π i = .f := by
        intro i; induction i with
        | zero => exact h0
        | succ k ih =>
          have hstep := hadj k; rw [ih] at hstep
          rcases hstep with hf | he
          · exact hf
          · exact False.elim (by have := hadj (k + 1); rw [he] at this; exact this)
      have hπ : π = Cslib.ωSequence.const .f := Cslib.ωSequence.ext hall
      rw [hπ, exampleGame.playWinner_const]; rfl
  refine ⟨⟨J₂, hJ₂_win, (J₂.isJustified_iff .d).mpr ⟨.c, rfl⟩, rfl, ?_, rfl, ?_, rfl⟩,
    ⟨J₂', hJ₂'_win, (J₂'.isJustified_iff .d).mpr ⟨.c, rfl⟩, rfl, ?_, rfl,
      (J₂'.isJustified_iff .f).mpr ⟨.f, Or.inl rfl⟩, rfl⟩⟩
  · rw [Justification.isUnjustified_iff, Justification.isJustified_iff]; rintro ⟨_, hw⟩; exact hw
  · rw [Justification.isUnjustified_iff, Justification.isJustified_iff]; rintro ⟨_, hw⟩; exact hw
  · rw [Justification.isUnjustified_iff, Justification.isJustified_iff]; rintro ⟨_, hw⟩; exact hw

/-- Example 2 (`ex:second`, lines 576–584, Figure `fig:just`): computes the exact justification
levels `jl(b) = 3`, `jl(c) = ⊤`, `jl(e) = 2`, `jl(f) = 2`, verifies that `exampleJust` satisfies
conditions (i) and (ii) of safety while failing condition (iii) (`jl(b) = 3 < Pr(b) = 4`),
verifies that `{(a, b)}` and `{(d, c)}` win `a` and `d` for Odd, and proves that inserting
`{(a, b)}` yields a non-winning justification because of the infinite path `a, b, a, b, ...` won
by Even while `H'(a) = Odd`. -/
theorem example2_safety_necessary :
    exampleJust.level .b = (3 : ENat) ∧
    exampleJust.level .c = ⊤ ∧
    exampleJust.level .e = (2 : ENat) ∧
    exampleJust.level .f = (2 : ENat) ∧
    exampleJust.Winning ∧
    (∀ v : ExampleNode,
      exampleJust.IsUnjustified v → exampleJust.hyp v = exampleGame.defaultHyp v) ∧
    ¬ exampleJust.Safe ∧
    exampleGame.WinsBy exampleJust.hyp .odd .a {.b} ∧
    exampleGame.WinsBy exampleJust.hyp .odd .d {.c} ∧
    ¬ (exampleJust.update .a {.b}
        (fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw]; rfl) .odd).Winning := by
  have hb_lev : exampleJust.level .b = (3 : ENat) := by
    apply le_antisymm
    · exact Justification.level_le_of_mem_reachableParams
        ((exampleJust.mem_reachableParams_iff .b .a).mpr
          ⟨exampleJust.reaches_single rfl, exampleJust_unjustified_a⟩)
    · rw [Justification.le_level_iff]
      intro u hu
      obtain ⟨hreach, hunj⟩ := (exampleJust.mem_reachableParams_iff .b u).mp hu
      rcases exampleJust_reaches_b u hreach with rfl | rfl
      · exact False.elim ((Justification.isUnjustified_iff _ _).mp hunj exampleJust_justified_b)
      · exact le_rfl
  have hc_lev : exampleJust.level .c = ⊤ := by
    rw [Justification.level_eq_top_iff]
    ext x
    simp only [Justification.mem_reachableParams_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hreach, hunj⟩
    have hx := exampleJust_reaches_c x hreach
    subst hx
    exact (Justification.isUnjustified_iff _ _).mp hunj exampleJust_justified_c
  have he_lev : exampleJust.level .e = (2 : ENat) := by
    apply le_antisymm
    · exact Justification.level_le_of_mem_reachableParams
        ((exampleJust.mem_reachableParams_iff .e .d).mpr
          ⟨exampleJust.reaches_single rfl, exampleJust_unjustified_d⟩)
    · rw [Justification.le_level_iff]
      intro u hu
      obtain ⟨hreach, hunj⟩ := (exampleJust.mem_reachableParams_iff .e u).mp hu
      rcases exampleJust_reaches_e u hreach with rfl | rfl
      · exact False.elim ((Justification.isUnjustified_iff _ _).mp hunj exampleJust_justified_e)
      · exact le_rfl
  have hf_lev : exampleJust.level .f = (2 : ENat) := by
    apply le_antisymm
    · exact le_trans
        (Justification.level_le_of_adj (J := exampleJust) (u := ExampleNode.f)
          (v := ExampleNode.e) (Or.inr rfl))
        (le_of_eq he_lev)
    · rw [Justification.le_level_iff]
      intro u hu
      obtain ⟨hreach, hunj⟩ := (exampleJust.mem_reachableParams_iff .f u).mp hu
      rcases exampleJust_reaches_f u hreach with rfl | rfl | rfl
      · exact False.elim ((Justification.isUnjustified_iff _ _).mp hunj exampleJust_justified_f)
      · exact False.elim ((Justification.isUnjustified_iff _ _).mp hunj exampleJust_justified_e)
      · exact le_rfl
  have hdef : ∀ v : ExampleNode,
      exampleJust.IsUnjustified v → exampleJust.hyp v = exampleGame.defaultHyp v := by
    intro v hv
    cases v with
    | a => rw [exampleGame.defaultHyp_eq .a]; rfl
    | d => rw [exampleGame.defaultHyp_eq .d]; rfl
    | b => exact False.elim ((Justification.isUnjustified_iff _ _).mp hv exampleJust_justified_b)
    | c => exact False.elim ((Justification.isUnjustified_iff _ _).mp hv exampleJust_justified_c)
    | e => exact False.elim ((Justification.isUnjustified_iff _ _).mp hv exampleJust_justified_e)
    | f => exact False.elim ((Justification.isUnjustified_iff _ _).mp hv exampleJust_justified_f)
  have hnot_safe : ¬ exampleJust.Safe := by
    intro hs
    have h4 : ((4 : ℕ) : ENat) ≤ (3 : ENat) := by
      have := hs.priority_le_level .b
      rw [hb_lev] at this
      exact this
    have : 4 ≤ 3 := Nat.cast_le.mp h4
    omega
  have hwin_a : exampleGame.WinsBy exampleJust.hyp .odd .a {.b} :=
    ⟨exampleGame.isDirectJustification_of_owner_eq rfl rfl,
      fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw]; rfl⟩
  have hwin_d : exampleGame.WinsBy exampleJust.hyp .odd .d {.c} :=
    ⟨exampleGame.isDirectJustification_of_owner_eq rfl rfl,
      fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw]; rfl⟩
  have hnot_win : ¬ (exampleJust.update .a {.b}
      (fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw]; rfl) .odd).Winning := by
    intro hwin'
    let hdj : ∀ w ∈ ({ExampleNode.b} : Set ExampleNode), exampleGame.graph.Adj .a w :=
      fun w hw ↦ by rw [Set.mem_singleton_iff.mp hw]; rfl
    let J' := exampleJust.update .a {.b} hdj .odd
    let π : Cslib.ωSequence ExampleNode :=
      ⟨fun i ↦ if i % 2 = 0 then .a else .b⟩
    have hinf : J'.IsInfPath π := by
      rw [Justification.isInfPath_iff]
      intro i
      by_cases hi : i % 2 = 0
      · have hi1 : (i + 1) % 2 ≠ 0 := by omega
        change J'.graph.Adj (if i % 2 = 0 then .a else .b)
          (if (i + 1) % 2 = 0 then .a else .b)
        simp only [hi, hi1, ↓reduceIte]
        exact (Justification.update_adj_eq_iff exampleJust .a {.b} hdj .odd .b).mpr rfl
      · have hi1 : (i + 1) % 2 = 0 := by omega
        change J'.graph.Adj (if i % 2 = 0 then .a else .b)
          (if (i + 1) % 2 = 0 then .a else .b)
        simp only [hi, hi1, ↓reduceIte]
        exact (Justification.update_adj_ne_iff exampleJust .a {.b} hdj .odd
          (u := ExampleNode.b) (by decide) .a).mpr rfl
    have hpw : exampleGame.playWinner π = .even := playWinner_altAB π (fun _ ↦ rfl)
    have hhyp : J'.hyp (π 0) = .odd := by
      change J'.hyp (if 0 % 2 = 0 then .a else .b) = .odd
      simp only [Nat.zero_mod, ↓reduceIte]
      exact Justification.update_hyp_eq exampleJust .a {.b} hdj .odd
    have heq := hwin'.infPath_winner π hinf
    rw [hpw, hhyp] at heq
    cases heq
  exact ⟨hb_lev, hc_lev, he_lev, hf_lev, exampleJust_winning, hdef, hnot_safe,
    hwin_a, hwin_d, hnot_win⟩

/-- Exact winning function of the unparametrized six-node game `exampleGame`: Even wins `{a, b}`
(priority-4 cycle `a ↔ b`), and Odd wins `{c, d, e, f}` (forced into priority-1 self-loop `c`). -/
def exampleWinFn : ExampleNode → Player
  | .a => .even
  | .b => .even
  | .c => .odd
  | .d => .odd
  | .e => .odd
  | .f => .odd

/-- Exact solution of `exampleGame` confirming that `fixpointSolve`, `zielonkaSolve`, and
`promoteSolve` all produce the unique winning function `exampleWinFn` (`a, b ↦ Even`,
`c, d, e, f ↦ Odd`). -/
theorem exampleGame_solvers_agree :
    (fixpointSolve exampleGame).hyp = exampleWinFn ∧
    (zielonkaSolve exampleGame).hyp = exampleWinFn ∧
    (promoteSolve exampleGame).1.hyp = exampleWinFn := by
  let Jsol : Justification exampleGame :=
    { graph := ⟨fun
        | .a, w => w = .b
        | .b, w => w = .a
        | .c, w => w = .c
        | .d, w => w = .c
        | .e, w => w = .d
        | .f, w => w = .e⟩
      le_game := fun u w h ↦ by
        cases u with
        | f => exact Or.inr h
        | _ => exact h
      hyp := exampleWinFn }
  have hww : Jsol.WeaklyWinning := by
    rw [Justification.weaklyWinning_iff]
    intro v _
    cases v with
    | a =>
      refine ⟨?_, fun w hw ↦ by
        have h : w = .b := (Jsol.mem_outSet_iff .a w).mp hw; subst h; rfl⟩
      have hout : Jsol.outSet .a = { w | exampleGame.graph.Adj .a w } := by
        ext w; rw [Jsol.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_ne (by decide)
    | b =>
      refine ⟨?_, fun w hw ↦ by
        have h : w = .a := (Jsol.mem_outSet_iff .b w).mp hw; subst h; rfl⟩
      have hout : Jsol.outSet .b = {.a} := by ext w; rw [Jsol.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_eq rfl rfl
    | c =>
      refine ⟨?_, fun w hw ↦ by
        have h : w = .c := (Jsol.mem_outSet_iff .c w).mp hw; subst h; rfl⟩
      have hout : Jsol.outSet .c = {.c} := by ext w; rw [Jsol.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_eq rfl rfl
    | d =>
      refine ⟨?_, fun w hw ↦ by
        have h : w = .c := (Jsol.mem_outSet_iff .d w).mp hw; subst h; rfl⟩
      have hout : Jsol.outSet .d = {.c} := by ext w; rw [Jsol.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_eq rfl rfl
    | e =>
      refine ⟨?_, fun w hw ↦ by
        have h : w = .d := (Jsol.mem_outSet_iff .e w).mp hw; subst h; rfl⟩
      have hout : Jsol.outSet .e = { w | exampleGame.graph.Adj .e w } := by
        ext w; rw [Jsol.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_ne (by decide)
    | f =>
      refine ⟨?_, fun w hw ↦ by
        have h : w = .e := (Jsol.mem_outSet_iff .f w).mp hw; subst h; rfl⟩
      have hout : Jsol.outSet .f = {.e} := by ext w; rw [Jsol.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_eq rfl (Or.inr rfl)
  have hwin : Jsol.Winning := by
    refine ⟨hww, fun π hinf ↦ ?_⟩
    have hadj := (Justification.isInfPath_iff Jsol π).mp hinf
    have hconst_c : ∀ k : ℕ, π k = .c → ∀ i : ℕ, π (i + k) = .c := by
      intro k hk i
      induction i with
      | zero => simpa using hk
      | succ m ih =>
        have hstep := hadj (m + k)
        rw [ih] at hstep
        simpa [Nat.succ_add] using hstep
    have htail_c : ∀ k : ℕ, π k = .c → exampleGame.playWinner π = .odd := by
      intro k hk
      have hdrop : π.drop k = Cslib.ωSequence.const .c := Cslib.ωSequence.ext (hconst_c k hk)
      rw [← exampleGame.playWinner_drop π k, hdrop, exampleGame.playWinner_const]; rfl
    cases h0 : π 0 with
    | c => exact htail_c 0 h0
    | d =>
      have h1 : π 1 = .c := by have := hadj 0; rw [h0] at this; exact this
      exact htail_c 1 h1
    | e =>
      have h1 : π 1 = .d := by have := hadj 0; rw [h0] at this; exact this
      have h2 : π 2 = .c := by have := hadj 1; rw [h1] at this; exact this
      exact htail_c 2 h2
    | f =>
      have h1 : π 1 = .e := by have := hadj 0; rw [h0] at this; exact this
      have h2 : π 2 = .d := by have := hadj 1; rw [h1] at this; exact this
      have h3 : π 3 = .c := by have := hadj 2; rw [h2] at this; exact this
      exact htail_c 3 h3
    | a =>
      refine playWinner_altAB π fun i ↦ ?_
      induction i with
      | zero => simpa using h0
      | succ k ih =>
        have hstep := hadj k; rw [ih] at hstep
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk, ↓reduceIte] at hstep; simp only [hk1, ↓reduceIte]; exact hstep
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hk, ↓reduceIte] at hstep; simp only [hk1, ↓reduceIte]; exact hstep
    | b =>
      refine playWinner_altBA π fun i ↦ ?_
      induction i with
      | zero => simpa using h0
      | succ k ih =>
        have hstep := hadj k; rw [ih] at hstep
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk, ↓reduceIte] at hstep; simp only [hk1, ↓reduceIte]; exact hstep
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hk, ↓reduceIte] at hstep; simp only [hk1, ↓reduceIte]; exact hstep
  have htot : ∀ v : ExampleNode, Jsol.IsJustified v := fun v ↦ by
    rw [Justification.isJustified_iff]
    cases v with
    | a => exact ⟨.b, rfl⟩
    | b => exact ⟨.a, rfl⟩
    | c => exact ⟨.c, rfl⟩
    | d => exact ⟨.c, rfl⟩
    | e => exact ⟨.d, rfl⟩
    | f => exact ⟨.e, rfl⟩
  have hsol := hwin.solves_game htot
  obtain ⟨_, _, hfp⟩ := fixpointSolve_solves exampleGame
  obtain ⟨_, _, hz⟩ := zielonkaSolve_solves exampleGame
  exact ⟨ParityGame.IsSolution.winningFunction_unique exampleGame hfp hsol,
    ParityGame.IsSolution.winningFunction_unique exampleGame hz hsol,
    ParityGame.IsSolution.winningFunction_unique exampleGame (promoteSolve_solves exampleGame).2.2
      hsol⟩

/-- Joint non-vacuity witness on the nontrivial six-node parity game `exampleGame`: certifies
simultaneously that `Safe`, `Executable` (with strict `sizeLt` progress), `ZielonkaInv`,
`PromoteInv`, and `IsClosedRegion` (for the Even dominion `{a, b}` at priority 4) are jointly
inhabited on an intended-domain game with mixed owners, cycles of both parities, and both Even
and Odd winners. -/
theorem nonvacuity_witness :
    (∃ (J : Justification exampleGame) (v : ExampleNode) (dj : Set ExampleNode)
      (hEx : J.Executable v dj), J.Safe ∧ J.sizeLt (Justification.justify hEx)) ∧
    ZielonkaInv exampleGame Set.univ 4 (Justification.emptySafe exampleGame) ∧
    PromoteInv exampleGame Set.univ 4 (Justification.emptySafe exampleGame) ∧
    (∃ J : Justification exampleGame,
      J.Safe ∧ IsClosedRegion exampleGame Set.univ 4 J {.a, .b} ⊤) := by
  have hmax4 : ∀ v : ExampleNode, exampleGame.priority v ≤ 4 := fun v ↦ by
    cases v <;> decide
  have hex_step : ∃ (J : Justification exampleGame) (v : ExampleNode) (dj : Set ExampleNode)
      (hEx : J.Executable v dj), J.Safe ∧ J.sizeLt (Justification.justify hEx) := by
    have hs := Justification.emptySafe_safe exampleGame
    have hun : ∃ v : ExampleNode, (Justification.emptySafe exampleGame).IsUnjustified v :=
      ⟨.a, Justification.emptySafe_isUnjustified exampleGame .a⟩
    obtain ⟨v, dj, hEx⟩ := hs.exists_executable hun
    exact ⟨Justification.emptySafe exampleGame, v, dj, hEx, hs,
      Justification.justify_sizeLt hEx⟩
  have hzinv : ZielonkaInv exampleGame Set.univ 4 (Justification.emptySafe exampleGame) := by
    refine ⟨Justification.emptySafe_safe exampleGame, fun v _ ↦ hmax4 v, ?_, ?_, ?_⟩
    · intro w hw
      exact False.elim ((Justification.isUnjustified_iff _ _).mp
        (Justification.emptySafe_isUnjustified exampleGame w) hw)
    · intro u hu
      exact False.elim (hu (Set.mem_univ u))
    · intro _ _ _ dj hwins hlev
      obtain ⟨w, hw⟩ := hwins.isDJ.nonempty
      have hle := Justification.djLevel_le_of_mem (J := Justification.emptySafe exampleGame) hw
      rw [Justification.level_of_isUnjustified (Justification.emptySafe_isUnjustified _ w)] at hle
      have h5 : (5 : ENat) ≤ (exampleGame.priority w : ENat) := le_trans hlev hle
      have : 5 ≤ exampleGame.priority w := Nat.cast_le.mp h5
      have := hmax4 w
      omega
  have hpinv : PromoteInv exampleGame Set.univ 4 (Justification.emptySafe exampleGame) :=
    ⟨Justification.emptySafe_safe exampleGame, ⟨.b, Set.mem_univ _, rfl⟩,
      fun v _ ↦ hmax4 v, fun u hu ↦ False.elim (hu (Set.mem_univ u))⟩
  let Jdom : Justification exampleGame :=
    { graph := ⟨fun
        | .a, w => w = .b
        | .b, w => w = .a
        | _, _ => False⟩
      le_game := fun u w h ↦ by cases u <;> first | exact False.elim h | exact h
      hyp := fun
        | .a => .even
        | .b => .even
        | v => exampleGame.defaultHyp v }
  have ha_just : Jdom.IsJustified .a := (Jdom.isJustified_iff .a).mpr ⟨.b, rfl⟩
  have hb_just : Jdom.IsJustified .b := (Jdom.isJustified_iff .b).mpr ⟨.a, rfl⟩
  have hJdom_ww : Jdom.WeaklyWinning := by
    rw [Justification.weaklyWinning_iff]
    intro v hv
    cases v with
    | a =>
      refine ⟨?_, fun w hw ↦ by
        have h : w = .b := (Jdom.mem_outSet_iff .a w).mp hw; subst h; rfl⟩
      have hout : Jdom.outSet .a = { w | exampleGame.graph.Adj .a w } := by
        ext w; rw [Jdom.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_ne (by decide)
    | b =>
      refine ⟨?_, fun w hw ↦ by
        have h : w = .a := (Jdom.mem_outSet_iff .b w).mp hw; subst h; rfl⟩
      have hout : Jdom.outSet .b = {.a} := by ext w; rw [Jdom.mem_outSet_iff]; rfl
      rw [hout]; exact exampleGame.isDirectJustification_of_owner_eq rfl rfl
    | c | d | e | f =>
      exact False.elim (by obtain ⟨_, hw⟩ := (Jdom.isJustified_iff _).mp hv; exact hw)
  have hJdom_win : Jdom.Winning := by
    refine ⟨hJdom_ww, fun π hinf ↦ ?_⟩
    have hadj := (Justification.isInfPath_iff Jdom π).mp hinf
    cases h0 : π 0 with
    | c | d | e | f => exact False.elim (by have := hadj 0; rw [h0] at this; exact this)
    | a =>
      refine playWinner_altAB π fun i ↦ ?_
      induction i with
      | zero => simpa using h0
      | succ k ih =>
        have hstep := hadj k; rw [ih] at hstep
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk, ↓reduceIte] at hstep; simp only [hk1, ↓reduceIte]; exact hstep
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hk, ↓reduceIte] at hstep; simp only [hk1, ↓reduceIte]; exact hstep
    | b =>
      refine playWinner_altBA π fun i ↦ ?_
      induction i with
      | zero => simpa using h0
      | succ k ih =>
        have hstep := hadj k; rw [ih] at hstep
        by_cases hk : k % 2 = 0
        · have hk1 : (k + 1) % 2 ≠ 0 := by omega
          simp only [hk, ↓reduceIte] at hstep; simp only [hk1, ↓reduceIte]; exact hstep
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp only [hk, ↓reduceIte] at hstep; simp only [hk1, ↓reduceIte]; exact hstep
  have hab_only : ∀ v : ExampleNode, (v = .a ∨ v = .b) →
      ∀ x : ExampleNode, Jdom.Reaches v x → x = .a ∨ x = .b := by
    intro v hv x hx
    rw [Justification.reaches_iff] at hx
    induction hx with
    | refl => exact hv
    | @tail _ _ _ hadj ih =>
      rcases ih with rfl | rfl
      · exact Or.inr hadj
      · exact Or.inl hadj
  have ha_lev : Jdom.level .a = ⊤ := by
    rw [Justification.level_eq_top_iff]
    ext x
    simp only [Justification.mem_reachableParams_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hreach, hunj⟩
    rcases hab_only .a (Or.inl rfl) x hreach with rfl | rfl
    · exact (Justification.isUnjustified_iff _ _).mp hunj ha_just
    · exact (Justification.isUnjustified_iff _ _).mp hunj hb_just
  have hb_lev : Jdom.level .b = ⊤ := by
    rw [Justification.level_eq_top_iff]
    ext x
    simp only [Justification.mem_reachableParams_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hreach, hunj⟩
    rcases hab_only .b (Or.inr rfl) x hreach with rfl | rfl
    · exact (Justification.isUnjustified_iff _ _).mp hunj ha_just
    · exact (Justification.isUnjustified_iff _ _).mp hunj hb_just
  have hJdom_safe : Jdom.Safe := by
    refine ⟨hJdom_win, fun v hv ↦ ?_, fun v ↦ ?_⟩
    · cases v with
      | a => exact False.elim ((Justification.isUnjustified_iff _ _).mp hv ha_just)
      | b => exact False.elim ((Justification.isUnjustified_iff _ _).mp hv hb_just)
      | c | d | e | f => rfl
    · cases v with
      | a => rw [ha_lev]; exact le_top
      | b => rw [hb_lev]; exact le_top
      | c | d | e | f =>
        rw [Justification.level_of_isUnjustified (by
          rw [Justification.isUnjustified_iff, Justification.isJustified_iff]
          rintro ⟨_, hw⟩; exact hw)]
  have hclosed : IsClosedRegion exampleGame Set.univ 4 Jdom {.a, .b} ⊤ := by
    refine ⟨Set.subset_univ _, ⟨.a, Or.inl rfl⟩, ?_, ENat.natCast_lt_top 4, ?_, ?_⟩
    · intro v _ hpv
      cases v <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hpv
    · intro v hv
      rcases hv with rfl | rfl
      · exact ⟨ha_just, rfl, ha_lev ▸ le_rfl⟩
      · exact ⟨hb_just, rfl, hb_lev ▸ le_rfl⟩
    · intro v hv w hadj
      rcases hv with rfl | rfl
      · exact Or.inl (Or.inr hadj)
      · exact Or.inl (Or.inl hadj)
  exact ⟨hex_step, hzinv, hpinv, ⟨Jdom, hJdom_safe, hclosed⟩⟩

end Papers.arxiv_2102_01440
