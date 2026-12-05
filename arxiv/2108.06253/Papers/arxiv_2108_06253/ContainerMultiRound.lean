module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06253.ContainerAnalysis
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Round Container Construction `(C1)–(C5)` and Loop Invariants

This module formalizes the multi-round container procedure `(C1)–(C5)` from Subsection 5.4 of
Campos, Coulson, Serra, and Wötzel (`arXiv:2108.06253`), defining the threshold parameters
`\alpha_s` and `\beta_s`, the multi-round state transition, and its loop invariants and
termination bound, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».containerAlpha`, `Papers.«arxiv-2108.06253».containerBeta`:
  threshold parameters `\alpha_s` and `\beta_s`.
* `Papers.«arxiv-2108.06253».MultiRoundState`, `Papers.«arxiv-2108.06253».multiRoundStateAt`,
  `Papers.«arxiv-2108.06253».multiRoundStopStep`:
  iterated container procedure `(C1)–(C5)` and stopping step.
* `Papers.«arxiv-2108.06253».containerSig`, `Papers.«arxiv-2108.06253».containerSigFamily`,
  `Papers.«arxiv-2108.06253».containerTuple`:
  signature map `g(I)`, signature family `\mathcal{S}`, and container map `f(S)`.
* `Papers.«arxiv-2108.06253».multiRoundStateAt_invariants`,
  `Papers.«arxiv-2108.06253».shouldStopMultiRound_bound`:
  codegree, independence, edge-density, and signature invariants and `r₀ + r - 1` stopping bound.

## Source correspondence

* `main.tex:1203-1269` — Subsection 5.4 (`\label{sec:constr-container}`): definitions of
  `\alpha_s`, `\beta_s`, steps `(C1)–(C5)`, invariants `(i)–(ii)`, and stopping bound.

## Formalization notes

Step `(C3)` (`main.tex:1224`) unions up to `r₀` round signatures of size at most `b` into the
last-part signature `S_r`, yielding `#(S_i) ≤ b` for `i < r - 1` and `#(S_{r-1}) ≤ r₀ * b`
(`multiRoundStateAt_invariants`). See `ContainerAlgorithm.lean` and
`ContainerCounterexample.lean` for Theorem 2.1 and the sharpness counterexample when `r₀ ≥ 2`.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset

/-! ### Threshold parameters `α_s`, `β_s` and multi-round construction `(C1)–(C5)` -/

/-- Step factor `α_s = 2^{-s(2r₀ + r)}` (`main.tex:1208`). -/
noncomputable def containerAlpha (r r₀ s : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (s * (2 * r₀ + r))

lemma containerAlpha_def (r r₀ s : ℕ) :
    containerAlpha r r₀ s = (2 : ℝ)⁻¹ ^ (s * (2 * r₀ + r)) := by rfl

lemma containerAlpha_zero (r r₀ : ℕ) : containerAlpha r r₀ 0 = 1 := by
  simp [containerAlpha]

lemma containerAlpha_pos (r r₀ s : ℕ) : 0 < containerAlpha r r₀ s := by
  rw [containerAlpha_def]; positivity

/-- Generalized threshold factor `β_s(α) = α s * ∏_j (b / w_j)^{top_j - x_j}` for a schedule
`α : ℕ → ℝ`. -/
noncomputable def containerBetaWith (α : ℕ → ℝ) {V : Type*} {r : ℕ}
    (parts : Fin r → Finset V) (r₀ m b s : ℕ) (x : Fin r → ℕ) : ℝ :=
  α s * ∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j)

lemma containerBetaWith_def (α : ℕ → ℝ) {V : Type*} {r : ℕ} (parts : Fin r → Finset V)
    (r₀ m b s : ℕ) (x : Fin r → ℕ) :
    containerBetaWith α parts r₀ m b s x =
      α s * ∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j) := by
  rfl

lemma containerBetaWith_pos {α : ℕ → ℝ} {V : Type*} {r : ℕ} (parts : Fin r → Finset V)
    (r₀ m b s : ℕ) (hα : 0 < α s) (hb : 1 ≤ b)
    (hparts_b : ∀ j : Fin r, j.val + 1 < r → b ≤ #(parts j))
    (hbm : b ≤ m) (x : Fin r → ℕ) :
    0 < containerBetaWith α parts r₀ m b s x := by
  rw [containerBetaWith_def]
  refine mul_pos hα (Finset.prod_pos ?_)
  intro j _
  refine pow_pos (div_pos (by exact_mod_cast hb) ?_) _
  by_cases hj : j.val + 1 < r
  · rw [partWeight_of_lt parts m hj]
    exact_mod_cast hb.trans (hparts_b j hj)
  · have hjlast : j.val + 1 = r := by omega
    rw [partWeight_of_eq parts m hjlast]
    exact_mod_cast hb.trans hbm

/-- Threshold factor `β_s = α_s ∏_j (b / w_j)^{top_j - x_j}` (`main.tex:1208`). -/
noncomputable def containerBeta {V : Type*} {r : ℕ} (parts : Fin r → Finset V)
    (r₀ m b s : ℕ) (x : Fin r → ℕ) : ℝ :=
  containerBetaWith (containerAlpha r r₀) parts r₀ m b s x

lemma containerBeta_def {V : Type*} {r : ℕ} (parts : Fin r → Finset V)
    (r₀ m b s : ℕ) (x : Fin r → ℕ) :
    containerBeta parts r₀ m b s x =
      containerAlpha r r₀ s *
        ∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j) := by rfl

lemma containerBeta_pos {V : Type*} {r : ℕ} (parts : Fin r → Finset V)
    (r₀ m b s : ℕ) (hb : 1 ≤ b) (hparts_b : ∀ j : Fin r, j.val + 1 < r → b ≤ #(parts j))
    (hbm : b ≤ m) (x : Fin r → ℕ) :
    0 < containerBeta parts r₀ m b s x :=
  containerBetaWith_pos parts r₀ m b s (by rw [containerAlpha_def]; positivity) hb hparts_b hbm x

/-- State of the multi-round container construction `(C1)–(C5)` at round `s`
(`main.tex:1215-1236`). -/
structure MultiRoundState (V E : Type*) (r : ℕ) where
  /-- Current iteration counter `s`. -/
  step : ℕ
  /-- Current edge-size bound profile `x`. -/
  profile : Fin r → ℕ
  /-- Current hypergraph `\mathcal{H}^x`. -/
  hyp : MultiHypergraph V E
  /-- Accumulated signature sets `(S_0, …, S_{r-1})`. -/
  sig : Fin r → Finset V

/-- Initial state `(0, topProfile r r₀, H, fun _ ↦ ∅)` (`main.tex:1215`). -/
def initMultiRoundState {V E : Type*} (r r₀ : ℕ) (H : MultiHypergraph V E) :
    MultiRoundState V E r where
  step := 0
  profile := topProfile r r₀
  hyp := H
  sig := fun _ ↦ ∅

@[simp] lemma initMultiRoundState_step {V E : Type*} (r r₀ : ℕ) (H : MultiHypergraph V E) :
    (initMultiRoundState r r₀ H).step = 0 := by rfl
@[simp] lemma initMultiRoundState_profile {V E : Type*} (r r₀ : ℕ) (H : MultiHypergraph V E) :
    (initMultiRoundState r r₀ H).profile = topProfile r r₀ := by rfl
@[simp] lemma initMultiRoundState_hyp {V E : Type*} (r r₀ : ℕ) (H : MultiHypergraph V E) :
    (initMultiRoundState r r₀ H).hyp = H := by rfl
@[simp] lemma initMultiRoundState_sig {V E : Type*} (r r₀ : ℕ) (H : MultiHypergraph V E)
    (i : Fin r) : (initMultiRoundState r r₀ H).sig i = ∅ := by rfl

/-- Schedule-parameterized stopping predicate `(C4)` or profile exhaustion `x = 0`. -/
noncomputable def shouldStopMultiRoundWith {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (I : Finset V) (st : MultiRoundState V E r) : Prop :=
  if h : st.profile = 0 then True
  else
    let i' := minPosIndex st.profile h
    let x' := st.profile - basisVec i'
    (#(roundOut H st.hyp parts r₀ m b x' i' I).edges : ℝ) <
      containerBetaWith α parts r₀ m b (st.step + 1) x' * (#H.edges : ℝ)

/-- Stopping predicate `(C4)` (`main.tex:1227`) or profile exhaustion `x = 0`. -/
noncomputable def shouldStopMultiRound {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V)
    (st : MultiRoundState V E r) : Prop :=
  shouldStopMultiRoundWith (containerAlpha r r₀) H parts r₀ m b I st

private lemma dite_eq_then {α : Sort*} {P : Prop} [Decidable P] {t : P → α} {f : ¬ P → α}
    (h : P) : dite P t f = t h := by
  split_ifs
  rfl

private lemma dite_eq_else {α : Sort*} {P : Prop} [Decidable P] {t : P → α} {f : ¬ P → α}
    (h : ¬ P) : dite P t f = f h := by
  split_ifs
  rfl

lemma shouldStopMultiRoundWith_of_profile_eq_zero {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (I : Finset V) {st : MultiRoundState V E r} (h0 : st.profile = 0) :
    shouldStopMultiRoundWith α H parts r₀ m b I st := by
  rw [shouldStopMultiRoundWith, dite_eq_then h0]
  trivial

lemma shouldStopMultiRound_of_profile_eq_zero {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V)
    {st : MultiRoundState V E r} (h0 : st.profile = 0) :
    shouldStopMultiRound H parts r₀ m b I st :=
  shouldStopMultiRoundWith_of_profile_eq_zero (containerAlpha r r₀) H parts r₀ m b I h0

lemma shouldStopMultiRoundWith_iff_of_ne_zero {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (I : Finset V) {st : MultiRoundState V E r} (hne : st.profile ≠ 0) :
    shouldStopMultiRoundWith α H parts r₀ m b I st ↔
      (#(roundOut H st.hyp parts r₀ m b (st.profile - basisVec (minPosIndex st.profile hne))
          (minPosIndex st.profile hne) I).edges : ℝ) <
        containerBetaWith α parts r₀ m b (st.step + 1)
          (st.profile - basisVec (minPosIndex st.profile hne)) * (#H.edges : ℝ) := by
  rw [shouldStopMultiRoundWith, dite_eq_else hne]

lemma shouldStopMultiRound_iff_of_ne_zero {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V)
    {st : MultiRoundState V E r} (hne : st.profile ≠ 0) :
    shouldStopMultiRound H parts r₀ m b I st ↔
      (#(roundOut H st.hyp parts r₀ m b (st.profile - basisVec (minPosIndex st.profile hne))
          (minPosIndex st.profile hne) I).edges : ℝ) <
        containerBeta parts r₀ m b (st.step + 1)
          (st.profile - basisVec (minPosIndex st.profile hne)) * (#H.edges : ℝ) :=
  shouldStopMultiRoundWith_iff_of_ne_zero (containerAlpha r r₀) H parts r₀ m b I hne

/-- Schedule-parameterized single step `(C1)–(C5)`. -/
noncomputable def multiRoundStepWith {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (I : Finset V) (st : MultiRoundState V E r) : MultiRoundState V E r :=
  if h : st.profile = 0 then st
  else
    let i' := minPosIndex st.profile h
    let x' := st.profile - basisVec i'
    let out := roundOut H st.hyp parts r₀ m b x' i' I
    let sigVerts := roundSigVerts H st.hyp parts r₀ m b x' i' I
    let sig' : Fin r → Finset V := fun k ↦ if k = i' then st.sig k ∪ sigVerts else st.sig k
    if (#out.edges : ℝ) < containerBetaWith α parts r₀ m b (st.step + 1) x' * (#H.edges : ℝ) then
      { st with sig := sig' }
    else
      { step := st.step + 1, profile := x', hyp := out, sig := sig' }

/-- One step `(C1)–(C5)` updating `S_{i'}` on all non-zero-profile states and advancing `hyp`
and `profile` when `(C5)` holds. -/
noncomputable def multiRoundStep {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V)
    (st : MultiRoundState V E r) : MultiRoundState V E r :=
  multiRoundStepWith (containerAlpha r r₀) H parts r₀ m b I st

lemma multiRoundStepWith_of_ne_zero {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (I : Finset V) {st : MultiRoundState V E r} (hne : st.profile ≠ 0) :
    let i' := minPosIndex st.profile hne
    let x' := st.profile - basisVec i'
    let out := roundOut H st.hyp parts r₀ m b x' i' I
    let sigVerts := roundSigVerts H st.hyp parts r₀ m b x' i' I
    let sig' : Fin r → Finset V := fun k ↦ if k = i' then st.sig k ∪ sigVerts else st.sig k
    multiRoundStepWith α H parts r₀ m b I st =
      if (#out.edges : ℝ) < containerBetaWith α parts r₀ m b (st.step + 1) x' * (#H.edges : ℝ) then
        { st with sig := sig' }
      else
        { step := st.step + 1, profile := x', hyp := out, sig := sig' } := by
  dsimp only
  change dite (st.profile = 0) _ _ = _
  exact dite_eq_else hne

lemma multiRoundStep_of_ne_zero {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V)
    {st : MultiRoundState V E r} (hne : st.profile ≠ 0) :
    let i' := minPosIndex st.profile hne
    let x' := st.profile - basisVec i'
    let out := roundOut H st.hyp parts r₀ m b x' i' I
    let sigVerts := roundSigVerts H st.hyp parts r₀ m b x' i' I
    let sig' : Fin r → Finset V := fun k ↦ if k = i' then st.sig k ∪ sigVerts else st.sig k
    multiRoundStep H parts r₀ m b I st =
      if (#out.edges : ℝ) < containerBeta parts r₀ m b (st.step + 1) x' * (#H.edges : ℝ) then
        { st with sig := sig' }
      else
        { step := st.step + 1, profile := x', hyp := out, sig := sig' } :=
  multiRoundStepWith_of_ne_zero (containerAlpha r r₀) H parts r₀ m b I hne

/-- Schedule-parameterized state sequence `s ↦ MultiRoundState` of `(C1)–(C5)`. -/
noncomputable def multiRoundStateAtWith {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (I : Finset V) : ℕ → MultiRoundState V E r
  | 0 => initMultiRoundState r r₀ H
  | s + 1 =>
    let st := multiRoundStateAtWith α H parts r₀ m b I s
    @dite _ (shouldStopMultiRoundWith α H parts r₀ m b I st) (Classical.dec _) (fun _ ↦ st)
      (fun _ ↦ multiRoundStepWith α H parts r₀ m b I st)

/-- State sequence `s ↦ MultiRoundState` of the multi-round construction `(C1)–(C5)`. -/
noncomputable def multiRoundStateAt {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V) :
    ℕ → MultiRoundState V E r :=
  multiRoundStateAtWith (containerAlpha r r₀) H parts r₀ m b I

@[simp] lemma multiRoundStateAtWith_zero {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (I : Finset V) :
    multiRoundStateAtWith α H parts r₀ m b I 0 = initMultiRoundState r r₀ H := by rfl

@[simp] lemma multiRoundStateAt_zero {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V) :
    multiRoundStateAt H parts r₀ m b I 0 = initMultiRoundState r r₀ H := by rfl

lemma multiRoundStateAtWith_succ_of_stop {V E : Type*} [DecidableEq V] {r : ℕ}
    {α : ℕ → ℝ} {H : MultiHypergraph V E} {parts : Fin r → Finset V} {r₀ m b : ℕ}
    {I : Finset V} {s : ℕ}
    (h : shouldStopMultiRoundWith α H parts r₀ m b I
      (multiRoundStateAtWith α H parts r₀ m b I s)) :
    multiRoundStateAtWith α H parts r₀ m b I (s + 1) =
      multiRoundStateAtWith α H parts r₀ m b I s := by
  change @dite _ (shouldStopMultiRoundWith α H parts r₀ m b I _) (Classical.dec _) _ _ = _
  exact @dite_eq_then _ _ (Classical.dec _) _ _ h

lemma multiRoundStateAt_succ_of_stop {V E : Type*} [DecidableEq V] {r : ℕ}
    {H : MultiHypergraph V E} {parts : Fin r → Finset V} {r₀ m b : ℕ} {I : Finset V} {s : ℕ}
    (h : shouldStopMultiRound H parts r₀ m b I (multiRoundStateAt H parts r₀ m b I s)) :
    multiRoundStateAt H parts r₀ m b I (s + 1) = multiRoundStateAt H parts r₀ m b I s :=
  multiRoundStateAtWith_succ_of_stop (α := containerAlpha r r₀) h

lemma multiRoundStateAtWith_succ_of_not_stop {V E : Type*} [DecidableEq V] {r : ℕ}
    {α : ℕ → ℝ} {H : MultiHypergraph V E} {parts : Fin r → Finset V} {r₀ m b : ℕ}
    {I : Finset V} {s : ℕ}
    (h : ¬ shouldStopMultiRoundWith α H parts r₀ m b I
      (multiRoundStateAtWith α H parts r₀ m b I s)) :
    multiRoundStateAtWith α H parts r₀ m b I (s + 1) =
      multiRoundStepWith α H parts r₀ m b I (multiRoundStateAtWith α H parts r₀ m b I s) := by
  change @dite _ (shouldStopMultiRoundWith α H parts r₀ m b I _) (Classical.dec _) _ _ = _
  exact @dite_eq_else _ _ (Classical.dec _) _ _ h

lemma multiRoundStateAt_succ_of_not_stop {V E : Type*} [DecidableEq V] {r : ℕ}
    {H : MultiHypergraph V E} {parts : Fin r → Finset V} {r₀ m b : ℕ} {I : Finset V} {s : ℕ}
    (h : ¬ shouldStopMultiRound H parts r₀ m b I (multiRoundStateAt H parts r₀ m b I s)) :
    multiRoundStateAt H parts r₀ m b I (s + 1) =
      multiRoundStep H parts r₀ m b I (multiRoundStateAt H parts r₀ m b I s) :=
  multiRoundStateAtWith_succ_of_not_stop (α := containerAlpha r r₀) h

lemma profile_ne_zero_of_not_stopWith {V E : Type*} [DecidableEq V] {r : ℕ}
    {α : ℕ → ℝ} {H : MultiHypergraph V E} {parts : Fin r → Finset V} {r₀ m b : ℕ}
    {I : Finset V} {st : MultiRoundState V E r}
    (h : ¬ shouldStopMultiRoundWith α H parts r₀ m b I st) : st.profile ≠ 0 :=
  fun h0 ↦ h (shouldStopMultiRoundWith_of_profile_eq_zero α H parts r₀ m b I h0)

lemma profile_ne_zero_of_not_stop {V E : Type*} [DecidableEq V] {r : ℕ}
    {H : MultiHypergraph V E} {parts : Fin r → Finset V} {r₀ m b : ℕ} {I : Finset V}
    {st : MultiRoundState V E r} (h : ¬ shouldStopMultiRound H parts r₀ m b I st) :
    st.profile ≠ 0 :=
  profile_ne_zero_of_not_stopWith (α := containerAlpha r r₀) h

lemma minPosIndex_congr {r : ℕ} {x y : Fin r → ℕ} (hxy : x = y) (hx : x ≠ 0)
    (hy : y ≠ 0) : minPosIndex x hx = minPosIndex y hy := by
  subst hxy; rfl

/-! ### Round invariants and stopping bound -/

lemma sum_topProfile_eq {r r₀ : ℕ} (hr : 0 < r) :
    ∑ j : Fin r, topProfile r r₀ j = (r - 1) + r₀ := by
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hlast_eq : last.val + 1 = r := Nat.sub_add_cancel hr
  rw [← add_sum_erase univ (topProfile r r₀) (mem_univ last), add_comm,
    topProfile_apply_of_eq hlast_eq]
  congr 1
  have herase : univ.erase last = univ.filter (fun j : Fin r ↦ j.val + 1 < r) := by
    ext j; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and]
    exact ⟨fun hne ↦ by
      have := j.isLt; have : j.val ≠ last.val := fun h ↦ hne (Fin.ext h); omega,
      fun hjlt heq ↦ absurd (heq ▸ hjlt) (by rw [hlast_eq]; exact Nat.lt_irrefl r)⟩
  have hsum_one : ∑ j ∈ univ.erase last, topProfile r r₀ j = ∑ _ ∈ univ.erase last, 1 := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [herase, mem_filter] at hj
    exact topProfile_apply_of_lt hj.2
  rw [hsum_one, sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ last), card_fin]

private lemma sum_sub_basisVec_lt {r : ℕ} {x : Fin r → ℕ} (hx : x ≠ 0) :
    ∑ j : Fin r, (x - basisVec (minPosIndex x hx)) j + 1 = ∑ j : Fin r, x j := by
  set i' := minPosIndex x hx
  have hpos : 0 < x i' := minPosIndex_pos hx
  rw [← add_sum_erase univ (x - basisVec i') (mem_univ i')]
  conv_rhs => rw [← add_sum_erase univ x (mem_univ i')]
  have herase : ∑ j ∈ univ.erase i', (x - basisVec i') j = ∑ j ∈ univ.erase i', x j :=
    sum_congr rfl fun j hj ↦ by simp [ne_of_mem_erase hj]
  have hi'val : (x - basisVec i') i' = x i' - 1 := by simp
  rw [herase, hi'val]
  omega

private lemma roundOut_inc_nonempty_lt_last {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) {G : MultiHypergraph V E} {parts : Fin r → Finset V}
    (r₀ m b : ℕ) {x : Fin r → ℕ} (hx : x ∈ edgeProfiles r r₀) (I : Finset V)
    (hbdd : IsPartiteBounded G parts x)
    (hhit : ∀ e ∈ G.edges, ∀ j : Fin r, j.val + 1 < r → 0 < x j →
      (G.inc e ∩ parts j).Nonempty) :
    let i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    let x' := x - basisVec i'
    ∀ e ∈ (roundOut H G parts r₀ m b x' i' I).edges,
      ∀ j : Fin r, j.val + 1 < r → 0 < x' j →
        ((roundOut H G parts r₀ m b x' i' I).inc e ∩ parts j).Nonempty := by
  dsimp only
  set i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
  set x' := x - basisVec i'
  have hinv := roundStateAt_invariants H G parts r₀ m b x' i' I
    (roundStopStep H G parts r₀ m b x' i' I)
  intro e he j hj hxj'
  have he' : e ∈ (roundStateAt H G parts r₀ m b x' i' I
      (roundStopStep H G parts r₀ m b x' i' I)).out.edges := by
    rwa [← roundOut_def H G parts r₀ m b x' i' I]
  obtain ⟨heG, u, hu, _, hinc_eq⟩ := hinv.2.2.2.2.1 e he'
  have hu_part : u ∈ parts i' := (mem_inter.mp (mem_inter.mp hu).2).2
  have hjne : j ≠ i' := by
    intro heq
    have hi'_lt : i'.val + 1 < r := heq ▸ hj
    have hx'_pos : 0 < x' i' := heq ▸ hxj'
    have hx_le1 : x i' ≤ 1 := ((mem_edgeProfiles_iff.mp hx).1 i').trans_eq
      (topProfile_apply_of_lt hi'_lt)
    simp only [x', Pi.sub_apply, basisVec_self] at hx'_pos
    omega
  have hxj : 0 < x j := by
    have : x' j = x j := by simp [x', hjne]
    omega
  obtain ⟨w, hw⟩ := hhit e heG j hj hxj
  rw [mem_inter] at hw
  have hwu : w ≠ u := fun heq ↦
    Finset.disjoint_left.mp (hbdd.isPartite.disjoint hjne) hw.2 (heq ▸ hu_part)
  refine ⟨w, mem_inter.mpr ⟨?_, hw.2⟩⟩
  rw [roundOut_def, hinc_eq]
  exact mem_sdiff.mpr ⟨hw.1, Finset.notMem_singleton.mpr hwu⟩

lemma multiRoundStepWith_sig_eq {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (I : Finset V) {st : MultiRoundState V E r} (hne : st.profile ≠ 0) (k : Fin r) :
    (multiRoundStepWith α H parts r₀ m b I st).sig k =
      if k = minPosIndex st.profile hne then
        st.sig k ∪ roundSigVerts H st.hyp parts r₀ m b
          (st.profile - basisVec (minPosIndex st.profile hne)) (minPosIndex st.profile hne) I
      else st.sig k := by
  rw [multiRoundStepWith_of_ne_zero α H parts r₀ m b I hne]
  split_ifs <;> simp [*]

lemma multiRoundStep_sig_eq {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V)
    {st : MultiRoundState V E r} (hne : st.profile ≠ 0) (k : Fin r) :
    (multiRoundStep H parts r₀ m b I st).sig k =
      if k = minPosIndex st.profile hne then
        st.sig k ∪ roundSigVerts H st.hyp parts r₀ m b
          (st.profile - basisVec (minPosIndex st.profile hne)) (minPosIndex st.profile hne) I
      else st.sig k :=
  multiRoundStepWith_sig_eq (containerAlpha r r₀) H parts r₀ m b I hne k

/-- Schedule-parameterized invariants maintained at every step `s` of `(C1)–(C5)`. -/
theorem multiRoundStateAtWith_invariants {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (hα0 : α 0 = 1) (H : MultiHypergraph V E) (parts : Fin r → Finset V)
    (r₀ m b : ℕ) (hbddH : IsPartiteBounded H parts (topProfile r r₀))
    (hhitH : ∀ e ∈ H.edges, ∀ j : Fin r, j.val + 1 < r → 0 < topProfile r r₀ j →
      (H.inc e ∩ parts j).Nonempty)
    (hdegH : ∀ v ∈ codegreeProfiles (topProfile r r₀),
      (maxCodegree H parts v : ℝ) ≤ deltaBound H parts r₀ m b (topProfile r r₀) v)
    {I : Finset V} (hI : I ∈ indepSetsLastBounded H parts m)
    (hne_top : topProfile r r₀ ≠ 0) (s : ℕ) :
    let st := multiRoundStateAtWith α H parts r₀ m b I s
    st.step ≤ s ∧
      (∀ i : Fin r, st.sig i ⊆ I ∩ parts i) ∧
      (∀ i : Fin r, i.val + 1 < r → #(st.sig i) ≤ b) ∧
      (∀ i : Fin r, i.val + 1 = r → #(st.sig i) ≤ (topProfile r r₀ i - st.profile i) * b) ∧
      (st.profile ≠ 0 →
        st.profile ∈ edgeProfiles r r₀ ∧
        IsPartiteBounded st.hyp parts st.profile ∧
        st.hyp.verts = H.verts ∧
        I ∈ indepSetsLastBounded st.hyp parts m ∧
        (∀ e ∈ st.hyp.edges, ∀ j : Fin r, j.val + 1 < r → 0 < st.profile j →
          (st.hyp.inc e ∩ parts j).Nonempty) ∧
        (∀ v ∈ codegreeProfiles st.profile,
          (maxCodegree st.hyp parts v : ℝ) ≤ deltaBound H parts r₀ m b st.profile v) ∧
        (∀ i : Fin r, st.profile i = topProfile r r₀ i → st.sig i = ∅) ∧
        (∀ hne : st.profile ≠ 0, ∀ k : Fin r,
          (st.sig k).Nonempty → k ≤ minPosIndex st.profile hne) ∧
        (¬ shouldStopMultiRoundWith α H parts r₀ m b I st →
          st.step = s ∧
          containerBetaWith α parts r₀ m b s st.profile * (#H.edges : ℝ) ≤ (#st.hyp.edges : ℝ))) ∧
      (st.profile = 0 →
        (∃ _hr : 0 < r, st.step = (r - 1) + r₀) ∧
          IsPartiteBounded st.hyp parts 0 ∧ st.hyp.edges = ∅) ∧
      (∀ _hne : st.profile ≠ 0,
        ∑ j : Fin r, st.profile j + st.step = (r - 1) + r₀) := by
  have hr : 0 < r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    subst hr0'
    exact hne_top (funext fun i ↦ Fin.elim0 i)
  have htop_mem : topProfile r r₀ ∈ edgeProfiles r r₀ := by
    rw [mem_edgeProfiles_iff]
    refine ⟨fun _ ↦ le_rfl, hne_top, fun i j _ hj ↦ ?_, fun i j hi hj ↦ ?_⟩
    · have hilt : i.val + 1 < r := by omega
      rw [topProfile_apply_of_lt hilt, topProfile_apply_of_lt hj]
    · rw [topProfile_apply_of_lt hi, topProfile_apply_of_eq hj, mul_one]
  induction s with
  | zero =>
    dsimp only
    simp only [multiRoundStateAtWith_zero, initMultiRoundState_step, initMultiRoundState_profile,
      initMultiRoundState_hyp, initMultiRoundState_sig]
    refine ⟨le_rfl, fun _ ↦ empty_subset _, fun _ _ ↦ by simp, fun _ _ ↦ by simp, ?_, ?_, ?_⟩
    · intro _
      refine ⟨htop_mem, hbddH, trivial, hI, hhitH, hdegH, fun _ _ ↦ trivial,
        fun _ _ hk ↦ by simp at hk, fun _ ↦ ⟨trivial, ?_⟩⟩
      simp [containerBetaWith, hα0]
    · intro h0
      exact False.elim (hne_top h0)
    · intro _
      simp [sum_topProfile_eq hr]
  | succ s ih =>
    dsimp only at ih ⊢
    set st := multiRoundStateAtWith α H parts r₀ m b I s
    rcases ih with ⟨hstep_le, hsig_sub, hsig_lt, hsig_last, hnz, hz, hsum⟩
    by_cases hstop : shouldStopMultiRoundWith α H parts r₀ m b I st
    · have hst_eq : multiRoundStateAtWith α H parts r₀ m b I (s + 1) = st :=
        multiRoundStateAtWith_succ_of_stop hstop
      rw [hst_eq]
      refine ⟨hstep_le.trans (Nat.le_succ s), hsig_sub, hsig_lt, hsig_last, ?_, hz, hsum⟩
      intro hne
      obtain ⟨hprof, hbdd, hverts, hIst, hhit, hdegst, htop_sig, hmono_sig, _⟩ := hnz hne
      exact ⟨hprof, hbdd, hverts, hIst, hhit, hdegst, htop_sig, hmono_sig,
        fun hns ↦ False.elim (hns hstop)⟩
    · have hst_eq : multiRoundStateAtWith α H parts r₀ m b I (s + 1) =
          multiRoundStepWith α H parts r₀ m b I st :=
        multiRoundStateAtWith_succ_of_not_stop hstop
      have hne_s : st.profile ≠ 0 := profile_ne_zero_of_not_stopWith hstop
      obtain ⟨hprof_s, hbdd_s, hverts_s, hI_s, hhit_s, hdeg_s, htop_sig_s, hmono_sig_s, hns_s⟩ :=
        hnz hne_s
      obtain ⟨hstep_s, _⟩ := hns_s hstop
      set i' := minPosIndex st.profile hne_s
      set x' := st.profile - basisVec i'
      set out := roundOut H st.hyp parts r₀ m b x' i' I
      set sigVerts := roundSigVerts H st.hyp parts r₀ m b x' i' I
      have hnot_lt_stop :
          ¬ (#out.edges : ℝ) <
            containerBetaWith α parts r₀ m b (st.step + 1) x' * (#H.edges : ℝ) :=
        fun hlt ↦ hstop ((shouldStopMultiRoundWith_iff_of_ne_zero α H parts r₀ m b I hne_s).mpr hlt)
      have hstep_unfold : multiRoundStepWith α H parts r₀ m b I st =
          { step := st.step + 1
            profile := x'
            hyp := out
            sig := fun k ↦ if k = i' then st.sig k ∪ sigVerts else st.sig k } := by
        rw [multiRoundStepWith_of_ne_zero α H parts r₀ m b I hne_s]
        rw [ite_eq_right_iff.mpr fun hlt ↦ False.elim (hnot_lt_stop hlt)]
      rw [hst_eq, hstep_unfold]
      dsimp only
      have hsig_sub' : ∀ i : Fin r, (if i = i' then st.sig i ∪ sigVerts else st.sig i) ⊆
          I ∩ parts i := fun i ↦ by
        split_ifs with hi
        · rw [hi]
          exact union_subset (hsig_sub i') (roundSigVerts_subset H st.hyp parts r₀ m b x' i' I)
        · exact hsig_sub i
      have hsig_lt' : ∀ i : Fin r, i.val + 1 < r →
          #(if i = i' then st.sig i ∪ sigVerts else st.sig i) ≤ b := fun i hi ↦ by
        split_ifs with hieq
        · rw [hieq]
          have hpos : 0 < st.profile i' := minPosIndex_pos hne_s
          have hle := (mem_edgeProfiles_iff.mp hprof_s).1 i'
          have hi'_lt : i'.val + 1 < r := hieq ▸ hi
          have htop1 : topProfile r r₀ i' = 1 := topProfile_apply_of_lt hi'_lt
          have htop_eq : st.profile i' = topProfile r r₀ i' := by
            rw [htop1] at hle ⊢
            exact Nat.le_antisymm hle hpos
          have h0 : st.sig i' = ∅ := htop_sig_s i' htop_eq
          rw [h0, empty_union]
          exact card_roundSigVerts_le H st.hyp parts r₀ m b x' i' I
        · exact hsig_lt i hi
      have hsig_last' : ∀ i : Fin r, i.val + 1 = r →
          #(if i = i' then st.sig i ∪ sigVerts else st.sig i) ≤
            (topProfile r r₀ i - x' i) * b := fun i hi ↦ by
        split_ifs with hieq
        · rw [hieq]
          have hpos_i : 0 < st.profile i' := minPosIndex_pos hne_s
          have hle_i : st.profile i' ≤ topProfile r r₀ i' :=
            (mem_edgeProfiles_iff.mp hprof_s).1 i'
          have hexp_eq :
              topProfile r r₀ i' - x' i' = (topProfile r r₀ i' - st.profile i') + 1 := by
            simp only [x', Pi.sub_apply, basisVec_self]; omega
          calc #(st.sig i' ∪ sigVerts) ≤ #(st.sig i') + #sigVerts := card_union_le _ _
            _ ≤ (topProfile r r₀ i' - st.profile i') * b + b :=
                Nat.add_le_add (hsig_last i' (hieq ▸ hi))
                  (card_roundSigVerts_le H st.hyp parts r₀ m b x' i' I)
            _ = (topProfile r r₀ i' - x' i') * b := by rw [hexp_eq, Nat.succ_mul]
        · have hx'i : x' i = st.profile i := by simp [x', hieq]
          rw [hx'i]
          exact hsig_last i hi
      have hinv_out := roundStateAt_invariants H st.hyp parts r₀ m b x' i' I
        (roundStopStep H st.hyp parts r₀ m b x' i' I)
      have hout_verts : out.verts = H.verts := by
        change (roundOut H st.hyp parts r₀ m b x' i' I).verts = H.verts
        rw [roundOut_def H st.hyp parts r₀ m b x' i' I]
        exact hinv_out.2.2.1.trans hverts_s
      have hbdd_out : IsPartiteBounded out parts x' :=
        isPartiteBounded_roundOut H r₀ m b hbdd_s i' I
      have hI_out : I ∈ indepSetsLastBounded out parts m := by
        obtain ⟨hI_indep, hI_last⟩ := mem_indepSetsLastBounded_iff.mp hI_s
        rw [mem_indepSetsLastBounded_iff]
        exact ⟨obs_indep_roundOut H parts r₀ m b x' i' hI_indep, hI_last⟩
      have hsum_x' : ∑ j : Fin r, x' j + (st.step + 1) = (r - 1) + r₀ := by
        have h1 := sum_sub_basisVec_lt hne_s
        have h2 := hsum hne_s
        change ∑ j : Fin r, x' j + 1 = ∑ j : Fin r, st.profile j at h1
        omega
      refine ⟨by omega, hsig_sub', hsig_lt', hsig_last', ?_, ?_, ?_⟩
      · intro hne'
        have hprof' : x' ∈ edgeProfiles r r₀ :=
          sub_basisVec_mem_edgeProfiles_of_ne_zero hprof_s hne'
        have hhit' : ∀ e ∈ out.edges, ∀ j : Fin r, j.val + 1 < r → 0 < x' j →
            (out.inc e ∩ parts j).Nonempty :=
          roundOut_inc_nonempty_lt_last H r₀ m b hprof_s I hbdd_s hhit_s
        have hdeg' : ∀ v ∈ codegreeProfiles x',
            (maxCodegree out parts v : ℝ) ≤ deltaBound H parts r₀ m b x' v := by
          intro v hv'
          set v0 := v + basisVec i'
          have hv0_mem : v0 ∈ codegreeProfiles st.profile := by
            rw [mem_codegreeProfiles_iff]
            have hv'_le := (mem_codegreeProfiles_iff.mp hv').1
            refine ⟨fun k ↦ ?_, fun h0 ↦ by simpa [v0] using congrFun h0 i'⟩
            by_cases hk : k = i'
            · subst hk
              have hpos_i : 0 < st.profile i' := minPosIndex_pos hne_s
              have := hv'_le i'
              simp only [v0, Pi.add_apply, basisVec_self]
              simp only [x', Pi.sub_apply, basisVec_self] at this
              omega
            · simpa [v0, hk, x'] using hv'_le k
          have hv0_pos : 0 < v0 i' := by simp [v0]
          have hv0_sub : v0 - basisVec i' = v := funext fun k ↦ by
            by_cases hk : k = i'
            · subst hk; simp [v0]
            · simp [v0, hk]
          have hsub_mem : v0 - basisVec i' ∈ codegreeProfiles x' := hv0_sub.symm ▸ hv'
          have hana := lemma_alg_analysis_degrees H r₀ m b hprof_s hbdd_s I hv0_mem hv0_pos
            hsub_mem (hdeg_s v0 hv0_mem)
          dsimp only at hana
          rwa [hv0_sub] at hana
        refine ⟨hprof', hbdd_out, hout_verts, hI_out, hhit', hdeg', ?_, ?_, fun _ ↦ ?_⟩
        · intro k htop_k
          by_cases hkieq : k = i'
          · exfalso
            have hpos : 0 < st.profile i' := minPosIndex_pos hne_s
            have hle := (mem_edgeProfiles_iff.mp hprof_s).1 i'
            have hlt : x' i' < st.profile i' := by
              simp only [x', Pi.sub_apply, basisVec_self]
              exact Nat.sub_lt hpos Nat.one_pos
            have hx'k : x' i' = topProfile r r₀ i' := hkieq ▸ htop_k
            exact absurd (hx'k ▸ hlt.trans_le hle) (lt_irrefl _)
          · simp only [hkieq, ↓reduceIte]
            have htop_s : st.profile k = topProfile r r₀ k := by
              have : x' k = st.profile k := by simp [x', hkieq]
              exact this ▸ htop_k
            exact htop_sig_s k htop_s
        · intro hne_x' k hk_ne
          have hi'_le : i' ≤ minPosIndex x' hne_x' := by
            by_contra hlt
            have hlt' : minPosIndex x' hne_x' < i' := lt_of_not_ge hlt
            have hx_0 : st.profile (minPosIndex x' hne_x') = 0 :=
              eq_zero_of_lt_minPosIndex hne_s hlt'
            have hx'_0 : x' (minPosIndex x' hne_x') = 0 := by simp [x', hx_0]
            exact absurd (minPosIndex_pos hne_x') (by omega)
          by_cases hkieq : k = i'
          · exact hkieq ▸ hi'_le
          · simp only [hkieq, ↓reduceIte] at hk_ne
            exact (hmono_sig_s hne_s k hk_ne).trans hi'_le
        · refine ⟨by omega, ?_⟩
          have hge : containerBetaWith α parts r₀ m b (st.step + 1) x' * (#H.edges : ℝ) ≤
              (#out.edges : ℝ) :=
            le_of_not_gt hnot_lt_stop
          rwa [hstep_s] at hge
      · intro h0
        have hx'0 : x' = 0 := h0
        have hsum0 : ∑ j : Fin r, x' j = 0 := by simp [hx'0]
        rw [hsum0, zero_add] at hsum_x'
        refine ⟨⟨hr, hsum_x'⟩, hx'0 ▸ hbdd_out, ?_⟩
        rw [eq_empty_iff_forall_notMem]
        intro e he
        change e ∈ out.edges at he
        obtain ⟨hI_indep, _⟩ := mem_indepSetsLastBounded_iff.mp hI_out
        refine (isIndepSet_iff.mp hI_indep).2 e he fun w hw ↦ ?_
        have hwV : w ∈ univ.biUnion parts :=
          hbdd_out.isPartite.biUnion_eq.symm ▸ out.inc_subset_verts he hw
        obtain ⟨k, _, hwk⟩ := mem_biUnion.mp hwV
        have hcard0 : #(out.inc e ∩ parts k) = 0 :=
          Nat.eq_zero_of_le_zero ((hbdd_out.card_inter_le he k).trans (by simp [hx'0]))
        exact False.elim (notMem_empty w (card_eq_zero.mp hcard0 ▸ mem_inter.mpr ⟨hw, hwk⟩))
      · intro _
        exact hsum_x'

/-- Invariants maintained at every step `s` of the multi-round construction `(C1)–(C5)`. -/
theorem multiRoundStateAt_invariants {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (hbddH : IsPartiteBounded H parts (topProfile r r₀))
    (hhitH : ∀ e ∈ H.edges, ∀ j : Fin r, j.val + 1 < r → 0 < topProfile r r₀ j →
      (H.inc e ∩ parts j).Nonempty)
    (hdegH : ∀ v ∈ codegreeProfiles (topProfile r r₀),
      (maxCodegree H parts v : ℝ) ≤ deltaBound H parts r₀ m b (topProfile r r₀) v)
    {I : Finset V} (hI : I ∈ indepSetsLastBounded H parts m)
    (hne_top : topProfile r r₀ ≠ 0) (s : ℕ) :
    let st := multiRoundStateAt H parts r₀ m b I s
    st.step ≤ s ∧
      (∀ i : Fin r, st.sig i ⊆ I ∩ parts i) ∧
      (∀ i : Fin r, i.val + 1 < r → #(st.sig i) ≤ b) ∧
      (∀ i : Fin r, i.val + 1 = r → #(st.sig i) ≤ (topProfile r r₀ i - st.profile i) * b) ∧
      (st.profile ≠ 0 →
        st.profile ∈ edgeProfiles r r₀ ∧
        IsPartiteBounded st.hyp parts st.profile ∧
        st.hyp.verts = H.verts ∧
        I ∈ indepSetsLastBounded st.hyp parts m ∧
        (∀ e ∈ st.hyp.edges, ∀ j : Fin r, j.val + 1 < r → 0 < st.profile j →
          (st.hyp.inc e ∩ parts j).Nonempty) ∧
        (∀ v ∈ codegreeProfiles st.profile,
          (maxCodegree st.hyp parts v : ℝ) ≤ deltaBound H parts r₀ m b st.profile v) ∧
        (∀ i : Fin r, st.profile i = topProfile r r₀ i → st.sig i = ∅) ∧
        (∀ hne : st.profile ≠ 0, ∀ k : Fin r,
          (st.sig k).Nonempty → k ≤ minPosIndex st.profile hne) ∧
        (¬ shouldStopMultiRound H parts r₀ m b I st →
          st.step = s ∧
          containerBeta parts r₀ m b s st.profile * (#H.edges : ℝ) ≤ (#st.hyp.edges : ℝ))) ∧
      (st.profile = 0 →
        (∃ _hr : 0 < r, st.step = (r - 1) + r₀) ∧
          IsPartiteBounded st.hyp parts 0 ∧ st.hyp.edges = ∅) ∧
      (∀ _hne : st.profile ≠ 0,
        ∑ j : Fin r, st.profile j + st.step = (r - 1) + r₀) :=
  multiRoundStateAtWith_invariants (containerAlpha r r₀) (by simp [containerAlpha])
    H parts r₀ m b hbddH hhitH hdegH hI hne_top s

lemma shouldStopMultiRoundWith_bound {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (hα0 : α 0 = 1) (H : MultiHypergraph V E) (parts : Fin r → Finset V)
    (r₀ m b : ℕ) (hbddH : IsPartiteBounded H parts (topProfile r r₀))
    (hhitH : ∀ e ∈ H.edges, ∀ j : Fin r, j.val + 1 < r → 0 < topProfile r r₀ j →
      (H.inc e ∩ parts j).Nonempty)
    (hdegH : ∀ v ∈ codegreeProfiles (topProfile r r₀),
      (maxCodegree H parts v : ℝ) ≤ deltaBound H parts r₀ m b (topProfile r r₀) v)
    {I : Finset V} (hI : I ∈ indepSetsLastBounded H parts m)
    (hne_top : topProfile r r₀ ≠ 0) :
    shouldStopMultiRoundWith α H parts r₀ m b I
      (multiRoundStateAtWith α H parts r₀ m b I (r₀ + r - 1)) := by
  by_contra hnot
  have hinv := multiRoundStateAtWith_invariants α hα0 H parts r₀ m b hbddH hhitH hdegH hI
    hne_top (r₀ + r - 1)
  have hne : (multiRoundStateAtWith α H parts r₀ m b I (r₀ + r - 1)).profile ≠ 0 :=
    profile_ne_zero_of_not_stopWith hnot
  obtain ⟨_, _, _, _, _, _, _, _, hns⟩ := hinv.2.2.2.2.1 hne
  obtain ⟨hstep_eq, _⟩ := hns hnot
  have hsum_eq := hinv.2.2.2.2.2.2 hne
  have hr : 0 < r := (minPosIndex _ hne).pos
  rw [hstep_eq] at hsum_eq
  have hsum_pos :
      0 < ∑ j : Fin r, (multiRoundStateAtWith α H parts r₀ m b I (r₀ + r - 1)).profile j := by
    set i' := minPosIndex _ hne
    exact lt_of_lt_of_le (minPosIndex_pos hne)
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i'))
  omega

/-- Every run of `(C1)–(C5)` satisfies the stopping condition at or before step `r₀ + r - 1`. -/
lemma shouldStopMultiRound_bound {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (hbddH : IsPartiteBounded H parts (topProfile r r₀))
    (hhitH : ∀ e ∈ H.edges, ∀ j : Fin r, j.val + 1 < r → 0 < topProfile r r₀ j →
      (H.inc e ∩ parts j).Nonempty)
    (hdegH : ∀ v ∈ codegreeProfiles (topProfile r r₀),
      (maxCodegree H parts v : ℝ) ≤ deltaBound H parts r₀ m b (topProfile r r₀) v)
    {I : Finset V} (hI : I ∈ indepSetsLastBounded H parts m)
    (hne_top : topProfile r r₀ ≠ 0) :
    shouldStopMultiRound H parts r₀ m b I
      (multiRoundStateAt H parts r₀ m b I (r₀ + r - 1)) :=
  shouldStopMultiRoundWith_bound (containerAlpha r r₀) (by simp [containerAlpha])
    H parts r₀ m b hbddH hhitH hdegH hI hne_top

/-- Schedule-parameterized stopping step `s_* ≤ r₀ + r - 1` of `(C1)–(C5)`. -/
noncomputable def multiRoundStopStepWith {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (I : Finset V) : ℕ := by
  classical
  exact if h : ∃ s ≤ r₀ + r - 1,
      shouldStopMultiRoundWith α H parts r₀ m b I (multiRoundStateAtWith α H parts r₀ m b I s)
    then Nat.find h
    else r₀ + r - 1

/-- Stopping step `s_* ≤ r₀ + r - 1` of the multi-round container procedure `(C1)–(C5)`. -/
noncomputable def multiRoundStopStep {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V) : ℕ :=
  multiRoundStopStepWith (containerAlpha r r₀) H parts r₀ m b I

/-- Schedule-parameterized signature tuple `g(I) = (S_0, …, S_{r-1})`. -/
noncomputable def containerSigWith {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (I : Finset V) : Fin r → Finset V :=
  let s := multiRoundStopStepWith α H parts r₀ m b I
  (multiRoundStepWith α H parts r₀ m b I (multiRoundStateAtWith α H parts r₀ m b I s)).sig

/-- Signature tuple `g(I) = (S_0, …, S_{r-1})` produced at the final step of `(C1)–(C5)`
(`main.tex:1224, 1267`). -/
noncomputable def containerSig {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V) :
    Fin r → Finset V :=
  containerSigWith (containerAlpha r r₀) H parts r₀ m b I

/-- Schedule-parameterized signature family `\mathcal{S} = g(\mathcal{I}_m(\mathcal{H}))`. -/
noncomputable def containerSigFamilyWith {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) :
    Finset (Fin r → Finset V) :=
  (indepSetsLastBounded H parts m).image (containerSigWith α H parts r₀ m b)

/-- Signature family `\mathcal{S} = g(\mathcal{I}_m(\mathcal{H}))` (`main.tex:1266`). -/
noncomputable def containerSigFamily {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) :
    Finset (Fin r → Finset V) :=
  containerSigFamilyWith (containerAlpha r r₀) H parts r₀ m b

/-- Schedule-parameterized container tuple `f(S) = (A_0, …, A_{r-1})`. -/
noncomputable def containerTupleWith {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (S : Fin r → Finset V) : Fin r → Finset V :=
  @dite _ (∃ I ∈ indepSetsLastBounded H parts m, containerSigWith α H parts r₀ m b I = S)
    (Classical.dec _)
    (fun h ↦
      let I := Classical.choose h
      let s := multiRoundStopStepWith α H parts r₀ m b I
      let st := multiRoundStateAtWith α H parts r₀ m b I s
      if hp : st.profile = 0 then parts
      else
        let i' := minPosIndex st.profile hp
        let x' := st.profile - basisVec i'
        let W := roundWasteVerts H st.hyp parts r₀ m b x' i' I
        fun k ↦ if k = i' then parts k \ W else parts k)
    (fun _ ↦ parts)

/-- Container tuple `f(S) = (A_0, …, A_{r-1})` reconstructed from a signature `S ∈ \mathcal{S}`
(`main.tex:1227-1231, 1267`). -/
noncomputable def containerTuple {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (S : Fin r → Finset V) : Fin r → Finset V :=
  containerTupleWith (containerAlpha r r₀) H parts r₀ m b S

lemma multiRoundStopStepWith_eq_find {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (I : Finset V)
    (h : ∃ s ≤ r₀ + r - 1,
      shouldStopMultiRoundWith α H parts r₀ m b I (multiRoundStateAtWith α H parts r₀ m b I s))
    [DecidablePred fun s ↦ s ≤ r₀ + r - 1 ∧
      shouldStopMultiRoundWith α H parts r₀ m b I (multiRoundStateAtWith α H parts r₀ m b I s)] :
    multiRoundStopStepWith α H parts r₀ m b I = Nat.find h := by
  classical
  rw [multiRoundStopStepWith]
  split_ifs
  congr 1

/-- `multiRoundStopStep` equals `Nat.find` whenever a stopping step `≤ r₀ + r - 1` exists. -/
lemma multiRoundStopStep_eq_find {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V)
    (h : ∃ s ≤ r₀ + r - 1,
      shouldStopMultiRound H parts r₀ m b I (multiRoundStateAt H parts r₀ m b I s))
    [DecidablePred fun s ↦ s ≤ r₀ + r - 1 ∧
      shouldStopMultiRound H parts r₀ m b I (multiRoundStateAt H parts r₀ m b I s)] :
    multiRoundStopStep H parts r₀ m b I = Nat.find h := by
  classical
  exact (multiRoundStopStepWith_eq_find (containerAlpha r r₀) H parts r₀ m b I h).trans
    (by congr 1)

lemma containerSigWith_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (I : Finset V) :
    containerSigWith α H parts r₀ m b I =
      (multiRoundStepWith α H parts r₀ m b I
        (multiRoundStateAtWith α H parts r₀ m b I
          (multiRoundStopStepWith α H parts r₀ m b I))).sig := by rfl

/-- Equational specification of `containerSig`. -/
lemma containerSig_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V) :
    containerSig H parts r₀ m b I =
      (multiRoundStep H parts r₀ m b I
        (multiRoundStateAt H parts r₀ m b I (multiRoundStopStep H parts r₀ m b I))).sig := by rfl

lemma containerSigFamilyWith_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) :
    containerSigFamilyWith α H parts r₀ m b =
      (indepSetsLastBounded H parts m).image (containerSigWith α H parts r₀ m b) := by rfl

/-- Equational specification of `containerSigFamily`. -/
lemma containerSigFamily_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) :
    containerSigFamily H parts r₀ m b =
      (indepSetsLastBounded H parts m).image (containerSig H parts r₀ m b) := by rfl

lemma containerTupleWith_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (α : ℕ → ℝ) (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (S : Fin r → Finset V) :
    containerTupleWith α H parts r₀ m b S =
      @dite _ (∃ I ∈ indepSetsLastBounded H parts m, containerSigWith α H parts r₀ m b I = S)
        (Classical.dec _)
        (fun h ↦
          let I := Classical.choose h
          let s := multiRoundStopStepWith α H parts r₀ m b I
          let st := multiRoundStateAtWith α H parts r₀ m b I s
          if hp : st.profile = 0 then parts
          else
            let i' := minPosIndex st.profile hp
            let x' := st.profile - basisVec i'
            let W := roundWasteVerts H st.hyp parts r₀ m b x' i' I
            fun k ↦ if k = i' then parts k \ W else parts k)
        (fun _ ↦ parts) := by rfl

/-- Equational specification of `containerTuple`. -/
lemma containerTuple_def {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (S : Fin r → Finset V) :
    containerTuple H parts r₀ m b S =
      @dite _ (∃ I ∈ indepSetsLastBounded H parts m, containerSig H parts r₀ m b I = S)
        (Classical.dec _)
        (fun h ↦
          let I := Classical.choose h
          let s := multiRoundStopStep H parts r₀ m b I
          let st := multiRoundStateAt H parts r₀ m b I s
          if hp : st.profile = 0 then parts
          else
            let i' := minPosIndex st.profile hp
            let x' := st.profile - basisVec i'
            let W := roundWasteVerts H st.hyp parts r₀ m b x' i' I
            fun k ↦ if k = i' then parts k \ W else parts k)
        (fun _ ↦ parts) := by rfl

lemma containerBeta_eq_with {V : Type*} {r : ℕ} (parts : Fin r → Finset V)
    (r₀ m b s : ℕ) (x : Fin r → ℕ) :
    containerBeta parts r₀ m b s x =
      containerBetaWith (containerAlpha r r₀) parts r₀ m b s x := by rfl

lemma shouldStopMultiRound_eq_with {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V)
    (st : MultiRoundState V E r) :
    shouldStopMultiRound H parts r₀ m b I st =
      shouldStopMultiRoundWith (containerAlpha r r₀) H parts r₀ m b I st := by rfl

lemma multiRoundStep_eq_with {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V)
    (st : MultiRoundState V E r) :
    multiRoundStep H parts r₀ m b I st =
      multiRoundStepWith (containerAlpha r r₀) H parts r₀ m b I st := by rfl

lemma multiRoundStateAt_eq_with {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V) :
    multiRoundStateAt H parts r₀ m b I =
      multiRoundStateAtWith (containerAlpha r r₀) H parts r₀ m b I := by rfl

lemma multiRoundStopStep_eq_with {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V) :
    multiRoundStopStep H parts r₀ m b I =
      multiRoundStopStepWith (containerAlpha r r₀) H parts r₀ m b I := by rfl

lemma containerSig_eq_with {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) (I : Finset V) :
    containerSig H parts r₀ m b I =
      containerSigWith (containerAlpha r r₀) H parts r₀ m b I := by rfl

lemma containerSigFamily_eq_with {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ) :
    containerSigFamily H parts r₀ m b =
      containerSigFamilyWith (containerAlpha r r₀) H parts r₀ m b := by rfl

lemma containerTuple_eq_with {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (S : Fin r → Finset V) :
    containerTuple H parts r₀ m b S =
      containerTupleWith (containerAlpha r r₀) H parts r₀ m b S := by rfl

end Papers.arxiv_2108_06253
