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

public import Papers.arxiv_2105_10292.Machines
public import Papers.arxiv_2105_10292.Covering
public import Papers.arxiv_2105_10292.Synthesis
public import Papers.arxiv_2105_10292.LowerBound
import Mathlib.Data.Fintype.Prod

/-!
# General Feedback Compositions and Reductions to Cascade Compositions (Section 6, Appendix G)

This module formalizes Section 6 and Appendix G (`ann:reductions`) of arXiv:2105.10292:
the feedback composition `T ⊙ H` of a Moore head machine `H : MooreMachine (X × Z) Y S_H` with
a Mealy tail machine `T : MealyMachine Y Z S_T` (where `T`'s output feeds back into `H`),
together with the two polynomial-size reductions (Figures `fig:red1` and `fig:red2`, after
Wang and Brayton 1993) to cascade compositions:

* **Feedback tail minimization** (`feedbackMinHead H T`, state space `S_H × S_T`):
  `T' ⊙ H ≡ T ⊙ H ↔ T' ∘ feedbackMinHead H T ≡ T ∘ feedbackMinHead H T`.
* **Feedback tail synthesis** (`feedbackSynthHead H M`, state space `S_H × S_M`):
  `T ⊙ H ≡ M ↔ T ∘ feedbackSynthHead H M ≡ M`.

The final section provides concrete non-degenerate witnesses establishing joint satisfiability
of the main structures and hypotheses across the formalization.

## Main definitions

* `Papers.arxiv_2105_10292.MooreMachine`: deterministic Moore machine with state-only output.
* `Papers.arxiv_2105_10292.feedbackCompose`: feedback composition `T ⊙ H`.
* `Papers.arxiv_2105_10292.feedbackMinHead`: cascade head `H'` for feedback minimization.
* `Papers.arxiv_2105_10292.feedbackSynthHead`: cascade head `H'` for feedback synthesis.

## Main results

* `Papers.arxiv_2105_10292.feedback_replacement_iff_cascade`: exact equivalence for feedback
  tail replacement (Appendix G, Figure `fig:red1`), with state bound
  `card_feedbackMinHead_states`.
* `Papers.arxiv_2105_10292.feedback_nReplaceable_iff`: equivalence of `n`-replaceability under
  feedback and cascade compositions.
* `Papers.arxiv_2105_10292.feedback_synth_iff_cascade`: exact equivalence for feedback tail
  synthesis (Appendix G, Figure `fig:red2`), with state bound
  `card_feedbackSynthHead_states`.
-/

public section

namespace Papers.arxiv_2105_10292

/-! ### Moore machines and two-way feedback composition `T ⊙ H` -/

/-- A deterministic Moore machine with input alphabet `X`, output alphabet `Y`, and state space `S`:
its output depends only on the current state, preventing combinational feedback loops when
composed with a Mealy tail. -/
@[ext]
structure MooreMachine (X Y S : Type*) where
  /-- State transition function. -/
  delta : S → X → S
  /-- State-only output function. -/
  lambda : S → Y
  /-- Initial state. -/
  init : S

namespace MooreMachine

/-- View a Moore machine as a Mealy machine whose output ignores the current input. -/
def toMealyMachine {X Y S : Type*} (H : MooreMachine X Y S) : MealyMachine X Y S where
  delta := H.delta
  lambda s _ := H.lambda s
  init := H.init

end MooreMachine

/-- The feedback composition `T ⊙ H` (`main.tex`, Section 6 & Appendix G) of a Mealy tail
`T : MealyMachine Y Z S_T` with a Moore head `H : MooreMachine (X × Z) Y S_H`.
At each step in joint state `(sH, sT)` on external input `x`:
1. `H` produces `y = H.lambda sH` independently of the current feedback;
2. `T` produces the composite output `z = T.lambda sT y` and advances to `T.delta sT y`;
3. `H` receives `(x, z)` and advances to `H.delta sH (x, z)`. -/
def feedbackCompose {X Y Z S_H S_T : Type*}
    (T : MealyMachine Y Z S_T) (H : MooreMachine (X × Z) Y S_H) :
    MealyMachine X Z (S_H × S_T) where
  delta st x :=
    let y := H.lambda st.1
    (H.delta st.1 (x, T.lambda st.2 y), T.delta st.2 y)
  lambda st _ := T.lambda st.2 (H.lambda st.1)
  init := (H.init, T.init)

/-- The polynomial-size cascade head `H'` for feedback tail minimization
(`main.tex`, Appendix G, Figure `fig:red1`): runs `T ⊙ H` internally on state space `S_H × S_T`
and outputs `H`'s output `y ∈ Y`. -/
def feedbackMinHead {X Y Z S_H S_T : Type*}
    (H : MooreMachine (X × Z) Y S_H) (T : MealyMachine Y Z S_T) :
    MealyMachine X Y (S_H × S_T) where
  delta st x :=
    let y := H.lambda st.1
    (H.delta st.1 (x, T.lambda st.2 y), T.delta st.2 y)
  lambda st _ := H.lambda st.1
  init := (H.init, T.init)

/-- The polynomial-size cascade head `H'` for feedback tail synthesis
(`main.tex`, Appendix G, Figure `fig:red2`): runs `M` in parallel with `H` on state space
`S_H × S_M`, feeding `M`'s output back into `H` and outputting `H`'s output `y ∈ Y`. -/
def feedbackSynthHead {X Y Z S_H S_M : Type*}
    (H : MooreMachine (X × Z) Y S_H) (M : MealyMachine X Z S_M) :
    MealyMachine X Y (S_H × S_M) where
  delta st x := (H.delta st.1 (x, M.lambda st.2 x), M.delta st.2 x)
  lambda st _ := H.lambda st.1
  init := (H.init, M.init)

/-! ### Auxiliary right-append evaluation lemmas -/

private theorem feedbackCompose_delta {X Y Z S_H S_T : Type*}
    (T : MealyMachine Y Z S_T) (H : MooreMachine (X × Z) Y S_H) (st : S_H × S_T) (x : X) :
    (feedbackCompose T H).delta st x =
      (H.delta st.1 (x, T.lambda st.2 (H.lambda st.1)), T.delta st.2 (H.lambda st.1)) := rfl

private theorem feedbackCompose_lambda {X Y Z S_H S_T : Type*}
    (T : MealyMachine Y Z S_T) (H : MooreMachine (X × Z) Y S_H) (st : S_H × S_T) (x : X) :
    (feedbackCompose T H).lambda st x = T.lambda st.2 (H.lambda st.1) := rfl

private theorem feedbackSynthHead_delta {X Y Z S_H S_M : Type*}
    (H : MooreMachine (X × Z) Y S_H) (M : MealyMachine X Z S_M) (st : S_H × S_M) (x : X) :
    (feedbackSynthHead H M).delta st x = (H.delta st.1 (x, M.lambda st.2 x), M.delta st.2 x) := rfl

private theorem feedbackSynthHead_lambda {X Y Z S_H S_M : Type*}
    (H : MooreMachine (X × Z) Y S_H) (M : MealyMachine X Z S_M) (st : S_H × S_M) (x : X) :
    (feedbackSynthHead H M).lambda st x = H.lambda st.1 := rfl

private theorem cascade_delta_eq {X Y Z S_H S_T : Type*}
    (T : MealyMachine Y Z S_T) (H : MealyMachine X Y S_H) (st : S_H × S_T) (x : X) :
    (T.cascade H).delta st x = (H.delta st.1 x, T.delta st.2 (H.lambda st.1 x)) := rfl

private theorem cascade_lambda_eq {X Y Z S_H S_T : Type*}
    (T : MealyMachine Y Z S_T) (H : MealyMachine X Y S_H) (st : S_H × S_T) (x : X) :
    (T.cascade H).lambda st x = T.lambda st.2 (H.lambda st.1 x) := rfl

private theorem evalDelta_append_singleton {X Y S : Type*} (M : MealyMachine X Y S)
    (w : List X) (x : X) :
    M.evalDelta (w ++ [x]) = M.delta (M.evalDelta w) x := by
  rw [M.evalDelta_append]
  rfl

private theorem evalLambda_append_singleton {X Y S : Type*} (M : MealyMachine X Y S)
    (w : List X) (x : X) :
    M.evalLambda (w ++ [x]) = M.evalLambda w ++ [M.lambda (M.evalDelta w) x] := by
  rw [M.evalLambda_append]
  rfl

private theorem cascade_evalDelta_fst {X Y Z S_H S_T : Type*}
    (T : MealyMachine Y Z S_T) (H : MealyMachine X Y S_H) (w : List X) :
    ((T.cascade H).evalDelta w).1 = H.evalDelta w := by
  have hgen : ∀ (sH : S_H) (sT : S_T),
      ((T.cascade H).evalDeltaFrom (sH, sT) w).1 = H.evalDeltaFrom sH w := by
    induction w with
    | nil => intro _ _; rfl
    | cons x w ih =>
      intro sH sT
      simp only [MealyMachine.evalDeltaFrom_cons, cascade_delta_eq]
      exact ih (H.delta sH x) (T.delta sT (H.lambda sH x))
  exact hgen H.init T.init

private theorem feedbackSynthHead_evalDelta_snd {X Y Z S_H S_M : Type*}
    (H : MooreMachine (X × Z) Y S_H) (M : MealyMachine X Z S_M) (w : List X) :
    ((feedbackSynthHead H M).evalDelta w).2 = M.evalDelta w := by
  have hgen : ∀ (sH : S_H) (sM : S_M),
      ((feedbackSynthHead H M).evalDeltaFrom (sH, sM) w).2 = M.evalDeltaFrom sM w := by
    induction w with
    | nil => intro _ _; rfl
    | cons x w ih =>
      intro sH sM
      simp only [MealyMachine.evalDeltaFrom_cons, feedbackSynthHead_delta]
      exact ih (H.delta sH (x, M.lambda sM x)) (M.delta sM x)
  exact hgen H.init M.init

/-! ### Reduction of feedback synthesis to cascade synthesis (Appendix G, Figure `fig:red2`) -/

/-- **Appendix G, Figure `fig:red2`** (`main.tex`, Section 6 & `ann:reductions`):
a Mealy tail `T` satisfies `T ⊙ H ≡ M` iff `T` satisfies `T ∘ feedbackSynthHead H M ≡ M`. -/
theorem feedback_synth_iff_cascade {X Y Z S_H S_M S_T : Type*}
    (H : MooreMachine (X × Z) Y S_H) (M : MealyMachine X Z S_M)
    (T : MealyMachine Y Z S_T) :
    (feedbackCompose T H).Equiv M ↔ (T.cascade (feedbackSynthHead H M)).Equiv M := by
  constructor
  · intro hEquiv
    have hlock : ∀ w : List X,
        ((feedbackCompose T H).evalDelta w).1 = ((feedbackSynthHead H M).evalDelta w).1 ∧
          ((feedbackCompose T H).evalDelta w).2 =
            ((T.cascade (feedbackSynthHead H M)).evalDelta w).2 ∧
          (T.cascade (feedbackSynthHead H M)).evalLambda w = M.evalLambda w := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        refine ⟨rfl, rfl, rfl⟩
      | append_singleton w x ih =>
        obtain ⟨ihH, ihT, ihOut⟩ := ih
        have hMstate : ((feedbackSynthHead H M).evalDelta w).2 = M.evalDelta w :=
          feedbackSynthHead_evalDelta_snd H M w
        have hEqStep := hEquiv (w ++ [x])
        rw [evalLambda_append_singleton, evalLambda_append_singleton] at hEqStep
        have hlast : (feedbackCompose T H).lambda ((feedbackCompose T H).evalDelta w) x =
            M.lambda (M.evalDelta w) x := by
          have hlen := congrArg List.length (hEquiv w)
          have hlast' := (List.append_inj hEqStep hlen).2
          simpa using hlast'
        have hz : T.lambda ((feedbackCompose T H).evalDelta w).2
            (H.lambda ((feedbackCompose T H).evalDelta w).1) = M.lambda (M.evalDelta w) x :=
          hlast
        have hHhead : ((T.cascade (feedbackSynthHead H M)).evalDelta w).1 =
            (feedbackSynthHead H M).evalDelta w :=
          cascade_evalDelta_fst T (feedbackSynthHead H M) w
        have hCascOut : (T.cascade (feedbackSynthHead H M)).lambda
            ((T.cascade (feedbackSynthHead H M)).evalDelta w) x = M.lambda (M.evalDelta w) x := by
          rw [cascade_lambda_eq, hHhead, feedbackSynthHead_lambda, ← ihT, ← ihH]
          exact hz
        refine ⟨?_, ?_, ?_⟩
        · rw [evalDelta_append_singleton, evalDelta_append_singleton,
            feedbackCompose_delta, feedbackSynthHead_delta, hMstate, hz, ihH]
        · rw [evalDelta_append_singleton, evalDelta_append_singleton,
            feedbackCompose_delta, cascade_delta_eq, hHhead, feedbackSynthHead_lambda, ihH, ihT]
        · rw [evalLambda_append_singleton, evalLambda_append_singleton, ihOut, hCascOut]
    intro w
    exact (hlock w).2.2
  · intro hEquiv
    have hlock : ∀ w : List X,
        ((feedbackCompose T H).evalDelta w).1 = ((feedbackSynthHead H M).evalDelta w).1 ∧
          ((feedbackCompose T H).evalDelta w).2 =
            ((T.cascade (feedbackSynthHead H M)).evalDelta w).2 ∧
          (feedbackCompose T H).evalLambda w = M.evalLambda w := by
      intro w
      induction w using List.reverseRecOn with
      | nil =>
        refine ⟨rfl, rfl, rfl⟩
      | append_singleton w x ih =>
        obtain ⟨ihH, ihT, ihOut⟩ := ih
        have hMstate : ((feedbackSynthHead H M).evalDelta w).2 = M.evalDelta w :=
          feedbackSynthHead_evalDelta_snd H M w
        have hHhead : ((T.cascade (feedbackSynthHead H M)).evalDelta w).1 =
            (feedbackSynthHead H M).evalDelta w :=
          cascade_evalDelta_fst T (feedbackSynthHead H M) w
        have hEqStep := hEquiv (w ++ [x])
        rw [evalLambda_append_singleton, evalLambda_append_singleton] at hEqStep
        have hlast : (T.cascade (feedbackSynthHead H M)).lambda
            ((T.cascade (feedbackSynthHead H M)).evalDelta w) x =
            M.lambda (M.evalDelta w) x := by
          have hlen := congrArg List.length (hEquiv w)
          have hlast' := (List.append_inj hEqStep hlen).2
          simpa using hlast'
        have hz : T.lambda ((feedbackCompose T H).evalDelta w).2
            (H.lambda ((feedbackCompose T H).evalDelta w).1) = M.lambda (M.evalDelta w) x := by
          rw [cascade_lambda_eq, hHhead, feedbackSynthHead_lambda, ← ihT, ← ihH] at hlast
          exact hlast
        refine ⟨?_, ?_, ?_⟩
        · rw [evalDelta_append_singleton, evalDelta_append_singleton,
            feedbackCompose_delta, feedbackSynthHead_delta, hMstate, hz, ihH]
        · rw [evalDelta_append_singleton, evalDelta_append_singleton,
            feedbackCompose_delta, cascade_delta_eq, hHhead, feedbackSynthHead_lambda, ihH, ihT]
        · rw [evalLambda_append_singleton, evalLambda_append_singleton, ihOut,
            feedbackCompose_lambda, hz]
    intro w
    exact (hlock w).2.2

/-- Polynomial state-space size bound for `feedbackSynthHead H M`. -/
theorem card_feedbackSynthHead_states {S_H S_M : Type*} [Fintype S_H] [Fintype S_M] :
    Fintype.card (S_H × S_M) = Fintype.card S_H * Fintype.card S_M :=
  Fintype.card_prod S_H S_M

/-! ### Feedback minimization reduction (Appendix G, Figure `fig:red1`) -/

/-- `T ∘ feedbackMinHead H T` is behaviorally equivalent to `T ⊙ H`. -/
theorem cascade_feedbackMinHead_equiv {X Y Z S_H S_T : Type*}
    (H : MooreMachine (X × Z) Y S_H) (T : MealyMachine Y Z S_T) :
    (T.cascade (feedbackMinHead H T)).Equiv (feedbackCompose T H) := by
  have hgen : ∀ (w : List X) (st : S_H × S_T),
      (T.cascade (feedbackMinHead H T)).evalLambdaFrom (st, st.2) w =
        (feedbackCompose T H).evalLambdaFrom st w := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons x w ih =>
      intro st
      simp only [MealyMachine.evalLambdaFrom_cons, cascade_delta_eq, cascade_lambda_eq,
        feedbackMinHead, feedbackCompose]
      exact congrArg _ (ih _)
  intro w
  exact hgen w (H.init, T.init)

/-- `feedbackMinHead H T` produces the exact same output language as
`feedbackSynthHead H (feedbackCompose T H)`. -/
theorem feedbackMinHead_equiv_feedbackSynthHead {X Y Z S_H S_T : Type*}
    (H : MooreMachine (X × Z) Y S_H) (T : MealyMachine Y Z S_T) :
    (feedbackMinHead H T).Equiv (feedbackSynthHead H (feedbackCompose T H)) := by
  have hgen : ∀ (w : List X) (st : S_H × S_T),
      (feedbackMinHead H T).evalLambdaFrom st w =
        (feedbackSynthHead H (feedbackCompose T H)).evalLambdaFrom (st.1, st) w := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons x w ih =>
      intro st
      simp only [MealyMachine.evalLambdaFrom_cons, feedbackMinHead, feedbackSynthHead,
        feedbackCompose]
      exact congrArg _ (ih _)
  intro w
  exact hgen w (H.init, T.init)

/-- **Appendix G, Figure `fig:red1`** (`main.tex`, Section 6 & `ann:reductions`):
a Mealy machine `T'` is a valid replacement for `T` in the feedback composition `T ⊙ H` iff
`T'` is a valid replacement for `T` in the cascade composition `T ∘ feedbackMinHead H T`. -/
theorem feedback_replacement_iff_cascade {X Y Z S_H S_T S_T' : Type*}
    (H : MooreMachine (X × Z) Y S_H) (T : MealyMachine Y Z S_T)
    (T' : MealyMachine Y Z S_T') :
    (feedbackCompose T' H).Equiv (feedbackCompose T H) ↔
      T'.IsReplacement T (feedbackMinHead H T) := by
  rw [feedback_synth_iff_cascade H (feedbackCompose T H) T']
  have hhead : (feedbackMinHead H T).Equiv (feedbackSynthHead H (feedbackCompose T H)) :=
    feedbackMinHead_equiv_feedbackSynthHead H T
  have hbase : (T.cascade (feedbackMinHead H T)).Equiv (feedbackCompose T H) :=
    cascade_feedbackMinHead_equiv H T
  constructor
  · intro h w
    calc (T'.cascade (feedbackMinHead H T)).evalLambda w
        = T'.evalLambda ((feedbackMinHead H T).evalLambda w) :=
          MealyMachine.cascade_evalLambda T' _ w
      _ = T'.evalLambda ((feedbackSynthHead H (feedbackCompose T H)).evalLambda w) := by
          rw [hhead w]
      _ = (T'.cascade (feedbackSynthHead H (feedbackCompose T H))).evalLambda w :=
          (MealyMachine.cascade_evalLambda T' _ w).symm
      _ = (feedbackCompose T H).evalLambda w := h w
      _ = (T.cascade (feedbackMinHead H T)).evalLambda w := (hbase w).symm
  · intro h w
    calc (T'.cascade (feedbackSynthHead H (feedbackCompose T H))).evalLambda w
        = T'.evalLambda ((feedbackSynthHead H (feedbackCompose T H)).evalLambda w) :=
          MealyMachine.cascade_evalLambda T' _ w
      _ = T'.evalLambda ((feedbackMinHead H T).evalLambda w) := by rw [← hhead w]
      _ = (T'.cascade (feedbackMinHead H T)).evalLambda w :=
          (MealyMachine.cascade_evalLambda T' _ w).symm
      _ = (T.cascade (feedbackMinHead H T)).evalLambda w := h w
      _ = (feedbackCompose T H).evalLambda w := hbase w

/-- Existence of an `n`-state replacement for `T` in the feedback composition `T ⊙ H` is
equivalent to `n`-replaceability of `T` in the cascade composition `T ∘ feedbackMinHead H T`. -/
theorem feedback_nReplaceable_iff {X Y Z S_H S_T : Type*}
    (H : MooreMachine (X × Z) Y S_H) (T : MealyMachine Y Z S_T) (n : ℕ) :
    (∃ m ≤ n, ∃ T' : MealyMachine Y Z (Fin m),
      (feedbackCompose T' H).Equiv (feedbackCompose T H)) ↔
      T.IsNReplaceable (feedbackMinHead H T) n := by
  constructor
  · rintro ⟨m, hm, T', hrep⟩
    exact ⟨m, T', hm, (feedback_replacement_iff_cascade H T T').mp hrep⟩
  · rintro ⟨m, T', hm, hrep⟩
    exact ⟨m, hm, T', (feedback_replacement_iff_cascade H T T').mpr hrep⟩

/-- Polynomial state-space size bound for `feedbackMinHead H T`. -/
theorem card_feedbackMinHead_states {S_H S_T : Type*} [Fintype S_H] [Fintype S_T] :
    Fintype.card (S_H × S_T) = Fintype.card S_H * Fintype.card S_T :=
  Fintype.card_prod S_H S_T

/-! ### Non-degenerate joint-hypothesis witnesses -/

/-- Non-vacuity witness for `MealyMachine.IsNReplaceable` and
`MealyMachine.isReplacement_iff_outLang` on non-trivial 2-state binary machines. -/
theorem witness_cascade_replaceable :
    ∃ (H T : MealyMachine Bool Bool Bool),
      T.IsNReplaceable H 1 ∧ H.delta false true ≠ H.delta false false := by
  let H : MealyMachine Bool Bool Bool := ⟨fun s x => xor s x, fun s _ => s, false⟩
  let T : MealyMachine Bool Bool Bool := ⟨fun s y => xor s y, fun _ y => !y, false⟩
  refine ⟨H, T, ⟨1, ⟨fun s _ => s, fun _ y => !y, 0⟩, le_rfl, ?_⟩, by decide⟩
  rw [MealyMachine.isReplacement_iff_outLang]
  intro y _
  have hgen : ∀ (v : List Bool) (s : Bool) (u : Fin 1),
      T.evalLambdaFrom s v =
        (MealyMachine.mk (fun (q : Fin 1) (_ : Bool) => q) (fun _ b => !b)
          (0 : Fin 1)).evalLambdaFrom u v := by
    intro v
    induction v with
    | nil => intro _ _; rfl
    | cons b v ih =>
      intro s u
      simp only [MealyMachine.evalLambdaFrom_cons, T]
      exact congrArg (fun l => (!b) :: l) (ih _ u)
  exact hgen y T.init 0

/-- Non-vacuity witness for `TailSynthesisFeasiblePred` and Proposition 1
(`exists_tail_iff_output_determined`) on non-trivial 2-state binary machines. -/
theorem witness_tail_synthesis_feasible :
    ∃ (H : MealyMachine Bool Bool Bool) (M : MealyMachine Bool Bool (Bool × Bool)),
      TailSynthesisFeasiblePred H M ∧
        ∃ T : MealyMachine Bool Bool Bool, (T.cascade H).Equiv M := by
  let H : MealyMachine Bool Bool Bool := ⟨fun s x => xor s x, fun s _ => s, false⟩
  let T : MealyMachine Bool Bool Bool := ⟨fun s y => xor s y, fun _ y => !y, false⟩
  have hex : ∃ (S_T : Type) (_ : Fintype S_T) (T' : MealyMachine Bool Bool S_T),
      (T'.cascade H).Equiv (T.cascade H) :=
    ⟨Bool, inferInstance, T, fun _ => rfl⟩
  exact ⟨H, T.cascade H, (exists_tail_iff_output_determined H (T.cascade H)).mp hex,
    ⟨T, fun _ => rfl⟩⟩

/-- Non-vacuity witness for Theorem 1 (`ObservationMachine.isNImplementable_iff_exists_closedCover`)
and Appendix C (`ObservationMachine.closedCoverCNF_satisfiable_iff_isNImplementable`):
a non-degenerate 3-state IS Mealy machine with incompatible states (`0` and `1`) that admits a
2-state implementation, a 2-state closed cover, and a satisfiable cover CNF. -/
theorem witness_isMealy_cover_and_cnf :
    ∃ N : ISMealyMachine Bool Bool (Fin 3),
      ¬ N.toOM.Compatible ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
        N.toOM.IsNImplementable 2 ∧
        (∃ C : Finset (Set (Fin 3)), N.toOM.IsClosedCover C ∧ C.card ≤ 2) ∧
        (ObservationMachine.closedCoverCNF N.toOM 2).Satisfiable := by
  let N : ISMealyMachine Bool Bool (Fin 3) :=
    { step := fun s x =>
        match s.1, x with
        | 0, false => some (⟨1, by omega⟩, false)
        | 0, true => some (⟨2, by omega⟩, true)
        | 1, false => some (⟨0, by omega⟩, true)
        | 2, false => some (⟨1, by omega⟩, false)
        | _, _ => none
      init := ⟨0, by omega⟩ }
  have hnc : ¬ N.toOM.Compatible ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    intro hcomp
    have h0 : N.toOM.out ⟨0, by omega⟩ false = some false := rfl
    have h1 : N.toOM.out ⟨1, by omega⟩ false = some true := rfl
    have heq := hcomp.out_eq h0 h1
    cases heq
  let M : MealyMachine Bool Bool (Fin 2) :=
    { delta := fun s x =>
        if s.1 = 0 then (if x then ⟨0, by omega⟩ else ⟨1, by omega⟩)
        else ⟨0, by omega⟩
      lambda := fun s x => if s.1 = 0 then x else true
      init := ⟨0, by omega⟩ }
  let sim : Fin 3 → Fin 2 := fun s => if s.1 = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hstep : ∀ (s t : Fin 3) (x y : Bool),
      N.step s x = some (t, y) → M.delta (sim s) x = sim t ∧ M.lambda (sim s) x = y := by
    decide
  have heval : ∀ (w : List Bool) (s t : Fin 3) (ys : List Bool),
      N.evalFrom s w = some (t, ys) →
        M.evalDeltaFrom (sim s) w = sim t ∧ M.evalLambdaFrom (sim s) w = ys := by
    intro w
    induction w with
    | nil =>
      intro s t ys h
      simp only [ISMealyMachine.evalFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | cons x w ih =>
      intro s t ys h
      simp only [ISMealyMachine.evalFrom_cons] at h
      cases hst : N.step s x with
      | none => simp [hst] at h
      | some p =>
        rcases p with ⟨s', y⟩
        simp only [hst] at h
        cases hrec : N.evalFrom s' w with
        | none => simp [hrec] at h
        | some q =>
          rcases q with ⟨t', ys'⟩
          simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          obtain ⟨hd, hl⟩ := hstep s s' x y hst
          obtain ⟨ihd, ihl⟩ := ih s' t' ys' hrec
          exact ⟨by simp [MealyMachine.evalDeltaFrom_cons, hd, ihd],
            by simp [MealyMachine.evalLambdaFrom_cons, hd, hl, ihl]⟩
  have himpl : N.toOM.IsNImplementable 2 := by
    refine ⟨2, M, le_rfl, ?_⟩
    rw [ISMealyMachine.toOM_implements_iff]
    intro w t ys h
    exact (heval w N.init t ys h).2
  refine ⟨N, hnc, himpl,
    (ObservationMachine.isNImplementable_iff_exists_closedCover N.toOM 2).mp himpl,
    (ObservationMachine.closedCoverCNF_satisfiable_iff_isNImplementable N.toOM 2).mpr himpl⟩

/-- Non-vacuity witness for Section 6 & Appendix G (`feedback_replacement_iff_cascade` and
`feedback_synth_iff_cascade`) on non-trivial 2-state binary feedback machines. -/
theorem witness_feedback_reductions :
    ∃ (H : MooreMachine (Bool × Bool) Bool Bool) (T : MealyMachine Bool Bool Bool),
      H.lambda false ≠ H.lambda true ∧
        T.IsReplacement T (feedbackMinHead H T) ∧
        (T.cascade (feedbackSynthHead H (feedbackCompose T H))).Equiv (feedbackCompose T H) := by
  let H : MooreMachine (Bool × Bool) Bool Bool :=
    ⟨fun s xz => xor s (xor xz.1 xz.2), fun s => s, false⟩
  let T : MealyMachine Bool Bool Bool := ⟨fun s y => xor s y, fun _ y => !y, false⟩
  exact ⟨H, T, by decide,
    (feedback_replacement_iff_cascade H T T).mp (fun _ => rfl),
    (feedback_synth_iff_cascade H (feedbackCompose T H) T).mp (fun _ => rfl)⟩

/-- Standing-hypothesis non-vacuity witness for `not_exp_lower_bound_in_product_size` (Theorem 3
disproof): an explicit family of feasible binary cascade instances `(H_n, M_n)` with strictly
growing state counts (`|S_{H_n}| = n + 2`, `|S_{M_n}| = 2(n + 2) → ∞`) refuting the literal
product-size exponential lower bound for `c = 2`, `a = 1`. -/
theorem witness_not_exp_lower_bound_in_product_size :
    ∃ (S_H S_M : ℕ → Type) (_ : ∀ n, Fintype (S_H n)) (_ : ∀ n, Fintype (S_M n))
      (H : ∀ n, MealyMachine Bool Bool (S_H n)) (M : ∀ n, MealyMachine Bool Bool (S_M n)),
      (∀ n, TailSynthesisFeasiblePred (H n) (M n)) ∧
      Filter.Tendsto (fun n => Fintype.card (S_M n)) Filter.atTop Filter.atTop ∧
      ¬ (∀ n (m : ℕ) (T : MealyMachine Bool Bool (Fin m)),
          (T.cascade (H n)).Equiv (M n) →
          (1 : ℝ) * (2 : ℝ) ^ (Fintype.card (S_M n) * Fintype.card (S_H n)) ≤ (m : ℝ)) := by
  let H : ∀ n, MealyMachine Bool Bool (Fin (n + 2)) := fun n =>
    { delta := fun s x => if x then ⟨(s.1 + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ else s
      lambda := fun s _ => decide (s.1 = 0)
      init := ⟨0, by omega⟩ }
  let T₀ : MealyMachine Bool Bool Bool := ⟨fun s y => xor s y, fun s y => xor s y, false⟩
  let M : ∀ n, MealyMachine Bool Bool (Fin (n + 2) × Bool) := fun n => T₀.cascade (H n)
  have hfeas : ∀ n, TailSynthesisFeasiblePred (H n) (M n) := fun n =>
    (exists_tail_iff_output_determined (H n) (M n)).mp ⟨Bool, inferInstance, T₀, fun _ => rfl⟩
  have hgrow : Filter.Tendsto (fun n => Fintype.card (Fin (n + 2) × Bool))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun n hn => ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  exact ⟨fun n => Fin (n + 2), fun n => Fin (n + 2) × Bool,
    fun _ => inferInstance, fun _ => inferInstance, H, M, hfeas, hgrow,
    not_exp_lower_bound_in_product_size H M hfeas hgrow (by norm_num) (by norm_num)⟩

end Papers.arxiv_2105_10292
