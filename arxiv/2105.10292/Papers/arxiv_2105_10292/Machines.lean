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

public import Cslib.Computability.Automata.Transducers.Transducer
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Mealy Machines, Observation Machines, Image Automata, and Restrictions

This module formalizes the core automata-theoretic definitions and constructions from Sections 2–4
of Larrauri and Bloem, *Minimization and Synthesis of the Tail in Sequential Compositions of Mealy
Machines* (`arXiv:2105.10292`):

- Completely specified Mealy machines, cascade composition `T.cascade H` ($T \circ H$),
  replacements, $n$-replaceability, and **Observation 2**.
- Incompletely specified (IS) Mealy machines, defined words $\Omega_M$, implementations, and
  $n$-implementability.
- All-accepting NFAs (safety automata) bridged to `Mathlib.Computability.NFA`, and the
  **image automaton** $\mathrm{Im}(H)$ satisfying $\mathcal{L}(\mathrm{Im}(H)) = \mathrm{Out}(H)$.
- **Observation machines** (OMs), consistency, implementations, degree $d(M)$, size $|M|$,
  embedding of IS Mealy machines, and the **restriction machine** $T|_A$.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_10292

/-! ## Completely Specified Mealy Machines -/

/-- A completely specified Mealy machine from input alphabet `X` to output alphabet `Y` with state
space `S` (`main.tex`, Section 2). -/
@[ext]
structure MealyMachine (X Y S : Type*) where
  /-- The next-state transition function $\delta_M : S \to X \to S$. -/
  delta : S → X → S
  /-- The output function $\lambda_M : S \to X \to Y$. -/
  lambda : S → X → Y
  /-- The initial state $r_M \in S$. -/
  init : S

namespace MealyMachine

variable {X Y Z S S₁ S₂ S₃ : Type*}

/-- Lift of the transition function $\delta_M(s, \overline{x})$ to input words from state `s`. -/
@[expose]
def evalDeltaFrom (M : MealyMachine X Y S) : S → List X → S
  | s, [] => s
  | s, x :: xs => M.evalDeltaFrom (M.delta s x) xs

/-- Lift of the output function $\lambda_M(s, \overline{x})$ to input words from state `s`. -/
@[expose]
def evalLambdaFrom (M : MealyMachine X Y S) : S → List X → List Y
  | _, [] => []
  | s, x :: xs => M.lambda s x :: M.evalLambdaFrom (M.delta s x) xs

/-- State reached from the initial state on input word `w`: $\delta_M(\overline{x})$. -/
@[expose]
def evalDelta (M : MealyMachine X Y S) (w : List X) : S :=
  M.evalDeltaFrom M.init w

/-- Output word produced from the initial state on input word `w`: $\lambda_M(\overline{x})$. -/
@[expose]
def evalLambda (M : MealyMachine X Y S) (w : List X) : List Y :=
  M.evalLambdaFrom M.init w

/-- The set of output words $\mathrm{Out}(M) = \{ \lambda_M(\overline{x}) \mid \overline{x} \in
X^* \}$. -/
@[expose]
def outLang (M : MealyMachine X Y S) : Set (List Y) :=
  Set.range M.evalLambda

/-- Language equivalence $M_1 \equiv M_2$ of completely specified Mealy machines. -/
@[expose]
def Equiv (M₁ : MealyMachine X Y S₁) (M₂ : MealyMachine X Y S₂) : Prop :=
  ∀ w : List X, M₁.evalLambda w = M₂.evalLambda w

/-- View a completely specified Mealy machine as a `Cslib.Automata.Transducer`. -/
instance instCslibTransducer.{u, v} {X Y : Type u} {S : Type v} :
    Cslib.Automata.Transducer (MealyMachine X Y S) X Y where
  Translates M xs ys := ys = M.evalLambda xs

@[simp]
theorem evalDeltaFrom_nil (M : MealyMachine X Y S) (s : S) :
    M.evalDeltaFrom s [] = s := rfl

@[simp]
theorem evalDeltaFrom_cons (M : MealyMachine X Y S) (s : S) (x : X) (xs : List X) :
    M.evalDeltaFrom s (x :: xs) = M.evalDeltaFrom (M.delta s x) xs := rfl

@[simp]
theorem evalLambdaFrom_nil (M : MealyMachine X Y S) (s : S) :
    M.evalLambdaFrom s [] = [] := rfl

@[simp]
theorem evalLambdaFrom_cons (M : MealyMachine X Y S) (s : S) (x : X) (xs : List X) :
    M.evalLambdaFrom s (x :: xs) = M.lambda s x :: M.evalLambdaFrom (M.delta s x) xs := rfl

@[simp]
theorem evalDelta_nil (M : MealyMachine X Y S) : M.evalDelta [] = M.init := rfl

@[simp]
theorem evalLambda_nil (M : MealyMachine X Y S) : M.evalLambda [] = [] := rfl

/-- Evaluation of transitions from the initial state equals `evalDeltaFrom M.init`. -/
theorem evalDelta_eq_evalDeltaFrom (M : MealyMachine X Y S) (w : List X) :
    M.evalDelta w = M.evalDeltaFrom M.init w := rfl

/-- Evaluation of outputs from the initial state equals `evalLambdaFrom M.init`. -/
theorem evalLambda_eq_evalLambdaFrom (M : MealyMachine X Y S) (w : List X) :
    M.evalLambda w = M.evalLambdaFrom M.init w := rfl

/-- Membership in `M.outLang` characterizes output words generated from `M.init`. -/
theorem mem_outLang_iff (M : MealyMachine X Y S) (y : List Y) :
    y ∈ M.outLang ↔ ∃ x : List X, M.evalLambda x = y := Iff.rfl

/-- The output word of a Mealy machine has the same length as its input word. -/
@[simp]
theorem length_evalLambdaFrom (M : MealyMachine X Y S) (s : S) (w : List X) :
    (M.evalLambdaFrom s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- The output word from the initial state has the same length as the input word. -/
@[simp]
theorem length_evalLambda (M : MealyMachine X Y S) (w : List X) :
    (M.evalLambda w).length = w.length :=
  M.length_evalLambdaFrom M.init w

/-- Composition law for lifted state transitions over word concatenation. -/
theorem evalDeltaFrom_append (M : MealyMachine X Y S) (s : S) (u v : List X) :
    M.evalDeltaFrom s (u ++ v) = M.evalDeltaFrom (M.evalDeltaFrom s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (M.delta s x)

/-- Composition law for lifted outputs over word concatenation. -/
theorem evalLambdaFrom_append (M : MealyMachine X Y S) (s : S) (u v : List X) :
    M.evalLambdaFrom s (u ++ v) =
      M.evalLambdaFrom s u ++ M.evalLambdaFrom (M.evalDeltaFrom s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Lifted state transition on `u ++ v` from the initial state. -/
theorem evalDelta_append (M : MealyMachine X Y S) (u v : List X) :
    M.evalDelta (u ++ v) = M.evalDeltaFrom (M.evalDelta u) v :=
  M.evalDeltaFrom_append M.init u v

/-- Lifted output on `u ++ v` from the initial state. -/
theorem evalLambda_append (M : MealyMachine X Y S) (u v : List X) :
    M.evalLambda (u ++ v) = M.evalLambda u ++ M.evalLambdaFrom (M.evalDelta u) v :=
  M.evalLambdaFrom_append M.init u v

/-- Reflexivity of Mealy machine equivalence. -/
theorem Equiv.refl (M : MealyMachine X Y S) : M.Equiv M :=
  fun _ => rfl

/-- Symmetry of Mealy machine equivalence. -/
theorem Equiv.symm {M₁ : MealyMachine X Y S₁} {M₂ : MealyMachine X Y S₂}
    (h : M₁.Equiv M₂) : M₂.Equiv M₁ :=
  fun w => (h w).symm

/-- Transitivity of Mealy machine equivalence. -/
theorem Equiv.trans {M₁ : MealyMachine X Y S₁} {M₂ : MealyMachine X Y S₂}
    {M₃ : MealyMachine X Y S₃} (h₁ : M₁.Equiv M₂) (h₂ : M₂.Equiv M₃) : M₁.Equiv M₃ :=
  fun w => (h₁ w).trans (h₂ w)

/-- Reindex the state space of a Mealy machine along an equivalence `e : S₁ ≃ S₂`. -/
@[expose]
def reindex (M : MealyMachine X Y S₁) (e : S₁ ≃ S₂) : MealyMachine X Y S₂ where
  delta s x := e (M.delta (e.symm s) x)
  lambda s x := M.lambda (e.symm s) x
  init := e M.init

/-- Reindexing commutes with `evalDeltaFrom`. -/
theorem reindex_evalDeltaFrom (M : MealyMachine X Y S₁) (e : S₁ ≃ S₂) (s : S₁) (w : List X) :
    (M.reindex e).evalDeltaFrom (e s) w = e (M.evalDeltaFrom s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalDeltaFrom_cons]
    change (M.reindex e).evalDeltaFrom (e (M.delta (e.symm (e s)) x)) xs = _
    rw [Equiv.symm_apply_apply]
    exact ih (M.delta s x)

/-- Reindexing preserves `evalLambdaFrom`. -/
theorem reindex_evalLambdaFrom (M : MealyMachine X Y S₁) (e : S₁ ≃ S₂) (s : S₁) (w : List X) :
    (M.reindex e).evalLambdaFrom (e s) w = M.evalLambdaFrom s w := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalLambdaFrom_cons]
    change M.lambda (e.symm (e s)) x ::
        (M.reindex e).evalLambdaFrom (e (M.delta (e.symm (e s)) x)) xs = _
    rw [Equiv.symm_apply_apply, ih (M.delta s x)]

/-- Reindexing produces an equivalent Mealy machine. -/
theorem reindex_equiv (M : MealyMachine X Y S₁) (e : S₁ ≃ S₂) :
    (M.reindex e).Equiv M :=
  fun w => M.reindex_evalLambdaFrom e M.init w

/-- Cascade (sequential) composition $T \circ H$ of head `H` and tail `T`
(`main.tex`, Section 3). -/
@[expose]
def cascade (T : MealyMachine Y Z S₂) (H : MealyMachine X Y S₁) :
    MealyMachine X Z (S₁ × S₂) where
  delta s x := (H.delta s.1 x, T.delta s.2 (H.lambda s.1 x))
  lambda s x := T.lambda s.2 (H.lambda s.1 x)
  init := (H.init, T.init)

/-- Transition function of `T.cascade H`. -/
theorem cascade_delta (T : MealyMachine Y Z S₂) (H : MealyMachine X Y S₁)
    (s : S₁ × S₂) (x : X) :
    (T.cascade H).delta s x = (H.delta s.1 x, T.delta s.2 (H.lambda s.1 x)) := rfl

/-- Output function of `T.cascade H`. -/
theorem cascade_lambda (T : MealyMachine Y Z S₂) (H : MealyMachine X Y S₁)
    (s : S₁ × S₂) (x : X) :
    (T.cascade H).lambda s x = T.lambda s.2 (H.lambda s.1 x) := rfl

/-- Initial state of `T.cascade H`. -/
theorem cascade_init (T : MealyMachine Y Z S₂) (H : MealyMachine X Y S₁) :
    (T.cascade H).init = (H.init, T.init) := rfl

/-- State evolution of a cascade composition $T \circ H$ from `(sH, sT)`. -/
theorem cascade_evalDeltaFrom (T : MealyMachine Y Z S₂) (H : MealyMachine X Y S₁)
    (sH : S₁) (sT : S₂) (w : List X) :
    (T.cascade H).evalDeltaFrom (sH, sT) w =
      (H.evalDeltaFrom sH w, T.evalDeltaFrom sT (H.evalLambdaFrom sH w)) := by
  induction w generalizing sH sT with
  | nil => rfl
  | cons x xs ih => exact ih (H.delta sH x) (T.delta sT (H.lambda sH x))

/-- Output behavior of a cascade composition $T \circ H$ from `(sH, sT)`. -/
theorem cascade_evalLambdaFrom (T : MealyMachine Y Z S₂) (H : MealyMachine X Y S₁)
    (sH : S₁) (sT : S₂) (w : List X) :
    (T.cascade H).evalLambdaFrom (sH, sT) w =
      T.evalLambdaFrom sT (H.evalLambdaFrom sH w) := by
  induction w generalizing sH sT with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalLambdaFrom_cons]
    exact congrArg (T.lambda sT (H.lambda sH x) :: ·)
      (ih (H.delta sH x) (T.delta sT (H.lambda sH x)))

/-- Output behavior of a cascade composition $T \circ H$:
$\lambda_{T \circ H}(\overline{x}) = \lambda_T(\lambda_H(\overline{x}))$. -/
theorem cascade_evalLambda (T : MealyMachine Y Z S₂) (H : MealyMachine X Y S₁) (w : List X) :
    (T.cascade H).evalLambda w = T.evalLambda (H.evalLambda w) :=
  cascade_evalLambdaFrom T H H.init T.init w

/-- `T'` is a replacement for `T` in the cascade composition $T \circ H$ iff
$T' \circ H \equiv T \circ H$ (`main.tex`, Section 3). -/
@[expose]
def IsReplacement (T' : MealyMachine Y Z S₃) (T : MealyMachine Y Z S₂)
    (H : MealyMachine X Y S₁) : Prop :=
  (T'.cascade H).Equiv (T.cascade H)

/-- **Observation 2** (`\label{lemm:main}`, `main.tex:455-462`): a Mealy machine `T'` is a
replacement for `T` in $T \circ H$ if and only if $\lambda_T(\overline{y}) =
\lambda_{T'}(\overline{y})$ for all $\overline{y} \in \mathrm{Out}(H)$. -/
theorem isReplacement_iff_outLang (T' : MealyMachine Y Z S₃) (T : MealyMachine Y Z S₂)
    (H : MealyMachine X Y S₁) :
    T'.IsReplacement T H ↔ ∀ y ∈ H.outLang, T.evalLambda y = T'.evalLambda y := by
  constructor
  · rintro h y ⟨x, rfl⟩
    have hx := h x
    simp only [cascade_evalLambda] at hx
    exact hx.symm
  · intro h x
    simp only [cascade_evalLambda]
    exact (h (H.evalLambda x) ⟨x, rfl⟩).symm

/-- `T` is `n`-replaceable in $T \circ H$ if there exists a replacement `T'` for `T` with at most
`n` states (`main.tex`, Section 3). -/
@[expose]
def IsNReplaceable (T : MealyMachine Y Z S₂) (H : MealyMachine X Y S₁) (n : ℕ) : Prop :=
  ∃ (m : ℕ) (T' : MealyMachine Y Z (Fin m)), m ≤ n ∧ T'.IsReplacement T H

/-- Universe-polymorphic characterization of `n`-replaceability over arbitrary `[Fintype]` state
spaces. -/
theorem isNReplaceable_iff_exists_fintype.{u} (T : MealyMachine Y Z S₂)
    (H : MealyMachine X Y S₁) (n : ℕ) :
    T.IsNReplaceable H n ↔
      ∃ (S' : Type u) (_ : Fintype S') (T' : MealyMachine Y Z S'),
        Fintype.card S' ≤ n ∧ T'.IsReplacement T H := by
  constructor
  · rintro ⟨m, T', hm, hrep⟩
    let e : Fin m ≃ ULift.{u} (Fin m) := Equiv.ulift.symm
    refine ⟨ULift.{u} (Fin m), inferInstance, T'.reindex e, ?_, ?_⟩
    · simpa [Fintype.card_ulift, Fintype.card_fin] using hm
    · intro x
      simpa [cascade_evalLambda, T'.reindex_equiv e (H.evalLambda x)] using hrep x
  · rintro ⟨S', hfin, T', hcard, hrep⟩
    let e : S' ≃ Fin (Fintype.card S') := Fintype.equivFin S'
    refine ⟨Fintype.card S', T'.reindex e, hcard, ?_⟩
    intro x
    simpa [cascade_evalLambda, T'.reindex_equiv e (H.evalLambda x)] using hrep x

/-- Any tail `T` with finite state space is `|S_T|`-replaceable (by itself). -/
theorem isNReplaceable_self [Fintype S₂] (T : MealyMachine Y Z S₂)
    (H : MealyMachine X Y S₁) : T.IsNReplaceable H (Fintype.card S₂) :=
  (isNReplaceable_iff_exists_fintype T H (Fintype.card S₂)).mpr
    ⟨S₂, inferInstance, T, le_rfl, Equiv.refl _⟩

/-- Monotonicity of `n`-replaceability in `n`. -/
theorem IsNReplaceable.mono {T : MealyMachine Y Z S₂} {H : MealyMachine X Y S₁} {n m : ℕ}
    (h : T.IsNReplaceable H n) (hnm : n ≤ m) : T.IsNReplaceable H m := by
  rcases h with ⟨k, T', hk, hrep⟩
  exact ⟨k, T', hk.trans hnm, hrep⟩

end MealyMachine

/-! ## All-Accepting NFAs (Safety Automata) and Image Automaton -/

/-- A non-deterministic finite automaton over alphabet `α` with single initial state and all states
accepting (`main.tex`, Section 2). -/
@[ext]
structure SafetyNFA (α S : Type*) where
  /-- Non-deterministic transition function $\Delta_A : S \times \alpha \to 2^S$. -/
  step : S → α → Set S
  /-- Initial state $r_A \in S$. -/
  init : S

namespace SafetyNFA

variable {α S : Type*}

/-- Lift transitions to a set of states and one symbol: $\Delta_A(Q, a)$. -/
@[expose]
def stepSet (A : SafetyNFA α S) (Q : Set S) (a : α) : Set S :=
  ⋃ s ∈ Q, A.step s a

/-- Lift transitions to a set of states and a word: $\Delta_A(Q, \overline{a})$. -/
@[expose]
def evalFrom (A : SafetyNFA α S) : Set S → List α → Set S
  | Q, [] => Q
  | Q, a :: as => A.evalFrom (A.stepSet Q a) as

/-- Set of states reachable from the initial state on word `w`: $\Delta_A(\overline{a})$. -/
@[expose]
def eval (A : SafetyNFA α S) (w : List α) : Set S :=
  A.evalFrom {A.init} w

/-- Language accepted by `A` (all states accepting): $\mathcal{L}(A)$. -/
@[expose]
def accepts (A : SafetyNFA α S) : Set (List α) :=
  { w | (A.eval w).Nonempty }

/-- `A` is deterministic (a DFA) if $|\Delta_A(s, a)| \le 1$ for all `s, a`. -/
@[expose]
def IsDeterministic (A : SafetyNFA α S) : Prop :=
  ∀ s a, (A.step s a).Subsingleton

/-- Convert a `SafetyNFA` to Mathlib's `NFA` with `start = {init}` and `accept = Set.univ`. -/
@[expose]
def toMathlibNFA (A : SafetyNFA α S) : NFA α S where
  step := A.step
  start := {A.init}
  accept := Set.univ

@[simp]
theorem evalFrom_nil (A : SafetyNFA α S) (Q : Set S) :
    A.evalFrom Q [] = Q := rfl

@[simp]
theorem evalFrom_cons (A : SafetyNFA α S) (Q : Set S) (a : α) (as : List α) :
    A.evalFrom Q (a :: as) = A.evalFrom (A.stepSet Q a) as := rfl

/-- `stepSet` coincides with Mathlib's `NFA.stepSet`. -/
theorem stepSet_eq_mathlib (A : SafetyNFA α S) (Q : Set S) (a : α) :
    A.stepSet Q a = A.toMathlibNFA.stepSet Q a := by
  ext s
  simp [stepSet, toMathlibNFA, NFA.mem_stepSet]

/-- `evalFrom` coincides with Mathlib's `NFA.evalFrom`. -/
theorem evalFrom_eq_mathlib (A : SafetyNFA α S) (Q : Set S) (w : List α) :
    A.evalFrom Q w = A.toMathlibNFA.evalFrom Q w := by
  induction w generalizing Q with
  | nil => rfl
  | cons a as ih => simp [NFA.evalFrom_cons, stepSet_eq_mathlib, ih]

/-- The accepted language of `A` coincides with the language accepted by `A.toMathlibNFA`. -/
theorem accepts_eq_mathlib (A : SafetyNFA α S) :
    A.accepts = A.toMathlibNFA.accepts := by
  ext w
  change w ∈ A.accepts ↔ w ∈ (A.toMathlibNFA.accepts : Language α)
  rw [NFA.mem_accepts]
  simp only [accepts, Set.mem_ofPred_eq, eval, evalFrom_eq_mathlib, toMathlibNFA, Set.mem_univ,
    true_and]
  rfl

/-- `evalFrom` on concatenated words. -/
theorem evalFrom_append (A : SafetyNFA α S) (Q : Set S) (u v : List α) :
    A.evalFrom Q (u ++ v) = A.evalFrom (A.evalFrom Q u) v := by
  simp [evalFrom_eq_mathlib, NFA.evalFrom_append]

end SafetyNFA

/-- The **image automaton** $\mathrm{Im}(H)$ of a Mealy machine `H` (`main.tex:589-605`). -/
@[expose]
def MealyMachine.imageNFA {X Y S : Type*} (H : MealyMachine X Y S) : SafetyNFA Y S where
  step s₁ y := { s₂ | ∃ x : X, H.lambda s₁ x = y ∧ H.delta s₁ x = s₂ }
  init := H.init

/-- States reachable in $\mathrm{Im}(H)$ from `s` on word `w` are precisely the states reachable
in `H` via some input producing output `w`. -/
theorem MealyMachine.mem_imageNFA_evalFrom {X Y S : Type*} (H : MealyMachine X Y S)
    (Q : Set S) (w : List Y) (t : S) :
    t ∈ H.imageNFA.evalFrom Q w ↔
      ∃ s ∈ Q, ∃ x : List X, H.evalLambdaFrom s x = w ∧ H.evalDeltaFrom s x = t := by
  induction w generalizing Q with
  | nil =>
    simp only [SafetyNFA.evalFrom_nil]
    constructor
    · intro ht
      exact ⟨t, ht, [], rfl, rfl⟩
    · rintro ⟨s, hs, x, hx, rfl⟩
      cases x with
      | nil => exact hs
      | cons _ _ => simp at hx
  | cons y ys ih =>
    simp only [SafetyNFA.evalFrom_cons, ih, SafetyNFA.stepSet, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s', ⟨s, hs, x, hlam, hdel⟩, xs, hxs, hdt⟩
      refine ⟨s, hs, x :: xs, ?_, ?_⟩
      · simp [hlam, hdel, hxs]
      · simp [hdel, hdt]
    · rintro ⟨s, hs, xs, hlam, hdt⟩
      cases xs with
      | nil => simp at hlam
      | cons x xs' =>
        simp only [evalLambdaFrom_cons, List.cons.injEq] at hlam
        exact ⟨H.delta s x, ⟨s, hs, x, hlam.1, rfl⟩, xs', hlam.2, hdt⟩

/-- Correctness of the image automaton (`main.tex:600-601`):
$\mathcal{L}(\mathrm{Im}(H)) = \mathrm{Out}(H)$. -/
theorem MealyMachine.imageNFA_accepts {X Y S : Type*} (H : MealyMachine X Y S) :
    H.imageNFA.accepts = H.outLang := by
  ext w
  simp only [SafetyNFA.accepts, Set.mem_ofPred_eq, SafetyNFA.eval, Set.Nonempty,
    H.mem_imageNFA_evalFrom, Set.mem_singleton_iff, exists_eq_left, MealyMachine.outLang,
    Set.mem_range]
  constructor
  · rintro ⟨_, x, hlam, _⟩
    exact ⟨x, hlam⟩
  · rintro ⟨x, hlam⟩
    exact ⟨H.evalDelta x, x, hlam, rfl⟩

/-! ## Incompletely Specified Mealy Machines -/

/-- An incompletely specified (IS) Mealy machine from `X` to `Y` with state space `S`
(`main.tex`, Section 2). Partial transitions are bundled as `step : S → X → Option (S × Y)`. -/
@[ext]
structure ISMealyMachine (X Y S : Type*) where
  /-- Partial next-state and output transition `(s, x) ↦ some (δ(s, x), λ(s, x))` on $D_M$. -/
  step : S → X → Option (S × Y)
  /-- Initial state $r_M \in S$. -/
  init : S

namespace ISMealyMachine

variable {X Y S S₁ S₂ : Type*}

/-- The specification domain $D_M \subseteq S \times X$. -/
@[expose]
def dom (M : ISMealyMachine X Y S) (s : S) (x : X) : Prop :=
  (M.step s x).isSome

/-- Lift partial transitions and outputs over an input word from state `s`, returning
`some (finalState, outputWord)` iff the input word is defined at `s`. -/
@[expose]
def evalFrom (M : ISMealyMachine X Y S) : S → List X → Option (S × List Y)
  | s, [] => some (s, [])
  | s, x :: xs =>
    match M.step s x with
    | none => none
    | some (s', y) =>
      match M.evalFrom s' xs with
      | none => none
      | some (t, ys) => some (t, y :: ys)

/-- Lift partial evaluation from the initial state. -/
@[expose]
def eval (M : ISMealyMachine X Y S) (w : List X) : Option (S × List Y) :=
  M.evalFrom M.init w

/-- Evaluating an IS Mealy machine on the empty word returns the current state and empty output. -/
theorem evalFrom_nil (M : ISMealyMachine X Y S) (s : S) :
    M.evalFrom s [] = some (s, []) := rfl

/-- Evaluating an IS Mealy machine on a cons word advances one partial step and recurses. -/
theorem evalFrom_cons (M : ISMealyMachine X Y S) (s : S) (x : X) (xs : List X) :
    M.evalFrom s (x :: xs) =
      match M.step s x with
      | none => none
      | some (s', y) =>
        match M.evalFrom s' xs with
        | none => none
        | some (t, ys) => some (t, y :: ys) := rfl

/-- Partial evaluation from `M.init` equals `M.evalFrom M.init`. -/
theorem eval_eq_evalFrom (M : ISMealyMachine X Y S) (w : List X) :
    M.eval w = M.evalFrom M.init w := rfl

/-- Set of input sequences $\Omega_M(s)$ defined at state `s`. -/
@[expose]
def definedWordsFrom (M : ISMealyMachine X Y S) (s : S) : Set (List X) :=
  { w | (M.evalFrom s w).isSome }

/-- Set of input sequences $\Omega_M = \Omega_M(r_M)$ defined at the initial state. -/
@[expose]
def definedWords (M : ISMealyMachine X Y S) : Set (List X) :=
  M.definedWordsFrom M.init

/-- A completely specified Mealy machine `N` implements an IS Mealy machine `M` if
$\lambda_N(\overline{x}) = \lambda_M(\overline{x})$ for all $\overline{x} \in \Omega_M$
(`main.tex:266-272`). -/
@[expose]
def Implements (M : ISMealyMachine X Y S₁) (N : MealyMachine X Y S₂) : Prop :=
  ∀ (w : List X) (t : S₁) (z : List Y), M.eval w = some (t, z) → N.evalLambda w = z

/-- `M` is `n`-implementable if it has an implementation with at most `n` states
(`main.tex:276`). -/
@[expose]
def IsNImplementable (M : ISMealyMachine X Y S) (n : ℕ) : Prop :=
  ∃ (m : ℕ) (N : MealyMachine X Y (Fin m)), m ≤ n ∧ M.Implements N

/-- Universe-polymorphic characterization of `n`-implementability for IS Mealy machines. -/
theorem isNImplementable_iff_exists_fintype.{u} (M : ISMealyMachine X Y S) (n : ℕ) :
    M.IsNImplementable n ↔
      ∃ (S' : Type u) (_ : Fintype S') (N : MealyMachine X Y S'),
        Fintype.card S' ≤ n ∧ M.Implements N := by
  constructor
  · rintro ⟨m, N, hm, himp⟩
    let e : Fin m ≃ ULift.{u} (Fin m) := Equiv.ulift.symm
    refine ⟨ULift.{u} (Fin m), inferInstance, N.reindex e, ?_, ?_⟩
    · simpa [Fintype.card_ulift, Fintype.card_fin] using hm
    · intro w t z hw
      rw [N.reindex_equiv e w]
      exact himp w t z hw
  · rintro ⟨S', hfin, N, hcard, himp⟩
    let e : S' ≃ Fin (Fintype.card S') := Fintype.equivFin S'
    refine ⟨Fintype.card S', N.reindex e, hcard, ?_⟩
    intro w t z hw
    rw [N.reindex_equiv e w]
    exact himp w t z hw

/-- Complete an IS Mealy machine arbitrarily into a completely specified Mealy machine on the
same state space (given a default output `y₀ : Y`). -/
@[expose]
def complete (M : ISMealyMachine X Y S) (y₀ : Y) : MealyMachine X Y S where
  delta s x :=
    match M.step s x with
    | some (s', _) => s'
    | none => s
  lambda s x :=
    match M.step s x with
    | some (_, y) => y
    | none => y₀
  init := M.init

/-- Any completion of `M` implements `M`. -/
theorem complete_implements (M : ISMealyMachine X Y S) (y₀ : Y) :
    M.Implements (M.complete y₀) := by
  suffices h : ∀ (w : List X) (s t : S) (z : List Y),
      M.evalFrom s w = some (t, z) → (M.complete y₀).evalLambdaFrom s w = z from
    fun w t z hw => h w M.init t z hw
  intro w
  induction w with
  | nil =>
    intro s t z hw
    simp only [evalFrom, Option.some.injEq, Prod.mk.injEq] at hw
    simpa only [MealyMachine.evalLambdaFrom_nil] using hw.2
  | cons x xs ih =>
    intro s t z hw
    simp only [evalFrom] at hw
    cases hstep : M.step s x with
    | none => simp [hstep] at hw
    | some p =>
      rcases p with ⟨s', y⟩
      simp only [hstep] at hw
      cases hrest : M.evalFrom s' xs with
      | none => simp [hrest] at hw
      | some q =>
        rcases q with ⟨t', ys⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hw
        rcases hw with ⟨rfl, rfl⟩
        rw [MealyMachine.evalLambdaFrom_cons]
        have hlam : (M.complete y₀).lambda s x = y := by simp [complete, hstep]
        have hdel : (M.complete y₀).delta s x = s' := by simp [complete, hstep]
        rw [hlam, hdel, ih s' t' ys hrest]

/-- Every finite IS Mealy machine over a nonempty output alphabet is `|S|`-implementable. -/
theorem isNImplementable_self [Fintype S] [Nonempty Y] (M : ISMealyMachine X Y S) :
    M.IsNImplementable (Fintype.card S) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact (M.isNImplementable_iff_exists_fintype (Fintype.card S)).mpr
    ⟨S, inferInstance, M.complete y₀, le_rfl, M.complete_implements y₀⟩

/-- `evalFrom` decomposition on concatenated words. -/
theorem evalFrom_append (M : ISMealyMachine X Y S) (s : S) (u v : List X) :
    M.evalFrom s (u ++ v) =
      match M.evalFrom s u with
      | none => none
      | some (s', ys₁) =>
        match M.evalFrom s' v with
        | none => none
        | some (t, ys₂) => some (t, ys₁ ++ ys₂) := by
  induction u generalizing s with
  | nil =>
    simp only [List.nil_append, evalFrom]
    cases M.evalFrom s v <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append, evalFrom]
    cases M.step s x with
    | none => rfl
    | some p =>
      rcases p with ⟨s', y⟩
      dsimp only
      rw [ih s']
      cases M.evalFrom s' xs with
      | none => rfl
      | some q =>
        rcases q with ⟨t, ys₁⟩
        dsimp only
        cases M.evalFrom t v with
        | none => rfl
        | some r => rfl

end ISMealyMachine

/-! ## Observation Machines and Restriction Machines -/

/-- An **observation machine (OM)** from `X` to `Y` with state space `S` (`main.tex`, Section 4).
Transitions are defined iff `out s x = some y`, in which case `delta s x` is nonempty; outside the
specification domain, `delta s x = ∅`. -/
@[ext]
structure ObservationMachine (X Y S : Type*) where
  /-- Partial output function: `some y` on $D_M$, `none` outside $D_M$. -/
  out : S → X → Option Y
  /-- Universal branching transition set $\Delta_M(s, x) \subseteq S$. -/
  delta : S → X → Set S
  /-- Initial state $r_M \in S$. -/
  init : S
  /-- Nonempty branching on $D_M$. -/
  delta_nonempty : ∀ s x y, out s x = some y → (delta s x).Nonempty
  /-- No transitions outside $D_M$. -/
  delta_empty : ∀ s x, out s x = none → delta s x = ∅

namespace ObservationMachine

variable {X Y Z S S₁ S₂ : Type*}

/-- Specification domain $D_M \subseteq S \times X$ of an observation machine. -/
@[expose]
def dom (M : ObservationMachine X Y S) (s : S) (x : X) : Prop :=
  (M.out s x).isSome

/-- Lift the transition relation to a set of states and a single input symbol: $\Delta_M(Q, x)$. -/
@[expose]
def deltaSet (M : ObservationMachine X Y S) (Q : Set S) (x : X) : Set S :=
  ⋃ s ∈ Q, M.delta s x

/-- Membership in `M.deltaSet Q x`. -/
theorem mem_deltaSet_iff (M : ObservationMachine X Y S) (Q : Set S) (x : X) (t : S) :
    t ∈ M.deltaSet Q x ↔ ∃ s ∈ Q, t ∈ M.delta s x := by
  simp [deltaSet]

/-- Lift the transition relation to a set of states and a word: $\Delta_M(Q, \overline{x})$. -/
@[expose]
def deltaWordFrom (M : ObservationMachine X Y S) : Set S → List X → Set S
  | Q, [] => Q
  | Q, x :: xs => M.deltaWordFrom (M.deltaSet Q x) xs

/-- Set of states reached from `M.init` on word `w`: $\Delta_M(\overline{x})$. -/
@[expose]
def deltaWord (M : ObservationMachine X Y S) (w : List X) : Set S :=
  M.deltaWordFrom {M.init} w

/-- Inductive run predicate: `M.HasRunFrom s w z t` holds iff there is a run of `M` over input
word `w` starting at state `s`, ending at state `t`, and producing output word `z`. -/
inductive HasRunFrom (M : ObservationMachine X Y S) : S → List X → List Y → S → Prop
  | nil (s : S) : HasRunFrom M s [] [] s
  | cons {s s' t : S} {x : X} {y : Y} {xs : List X} {zs : List Y}
      (hout : M.out s x = some y) (hstep : s' ∈ M.delta s x)
      (hrest : HasRunFrom M s' xs zs t) :
      HasRunFrom M s (x :: xs) (y :: zs) t

/-- Set of input sequences $\Omega_M(s)$ defined at state `s`. -/
@[expose]
def definedWordsFrom (M : ObservationMachine X Y S) (s : S) : Set (List X) :=
  { w | ∃ z t, M.HasRunFrom s w z t }

/-- Set of input sequences $\Omega_M = \Omega_M(r_M)$ defined at the initial state. -/
@[expose]
def definedWords (M : ObservationMachine X Y S) : Set (List X) :=
  M.definedWordsFrom M.init

/-- Membership in `M.definedWords` characterizes input words admitting a run from `M.init`. -/
theorem mem_definedWords_iff (M : ObservationMachine X Y S) (w : List X) :
    w ∈ M.definedWords ↔ ∃ z t, M.HasRunFrom M.init w z t := Iff.rfl

/-- An observation machine `M` is **consistent** if all runs of `M` from `M.init` on any given
input word `w` produce the same output word (`main.tex:410-411`). -/
@[expose]
def IsConsistent (M : ObservationMachine X Y S) : Prop :=
  ∀ w z₁ z₂ t₁ t₂, M.HasRunFrom M.init w z₁ t₁ → M.HasRunFrom M.init w z₂ t₂ → z₁ = z₂

/-- A completely specified Mealy machine `N` **implements** an OM `M` if every run of `M` from
`M.init` on `w` with output `z` agrees with $\lambda_N(w) = z$ (`main.tex:423-426`). -/
@[expose]
def Implements (M : ObservationMachine X Y S₁) (N : MealyMachine X Y S₂) : Prop :=
  ∀ w z t, M.HasRunFrom M.init w z t → N.evalLambda w = z

/-- An OM `M` is `n`-implementable if it has an implementation with at most `n` states
(`main.tex:428-430`). -/
@[expose]
def IsNImplementable (M : ObservationMachine X Y S) (n : ℕ) : Prop :=
  ∃ (m : ℕ) (N : MealyMachine X Y (Fin m)), m ≤ n ∧ M.Implements N

/-- The **degree** of an OM: $d(M) = \max_{(s, x) \in D_M} |\Delta_M(s, x)|$ (`main.tex:1200`). -/
noncomputable def degree [Fintype S] [Fintype X] (M : ObservationMachine X Y S) : ℕ :=
  Finset.univ.sup fun p : S × X => Nat.card (M.delta p.1 p.2)

/-- The **size** of an OM: $|M| = |S_M| + \sum_{(s, x) \in D_M} |\Delta_M(s, x)|$
(`main.tex:420`). -/
noncomputable def size [Fintype S] [Fintype X] (M : ObservationMachine X Y S) : ℕ :=
  Fintype.card S + ∑ p : S × X, Nat.card (M.delta p.1 p.2)

/-- Any transition target in `M.delta s x` witnesses that `M.out s x` is defined. -/
theorem out_isSome_of_mem_delta (M : ObservationMachine X Y S) {s t : S} {x : X}
    (h : t ∈ M.delta s x) : ∃ y, M.out s x = some y := by
  cases ho : M.out s x with
  | none =>
    rw [M.delta_empty s x ho] at h
    exact False.elim h
  | some y => exact ⟨y, rfl⟩

/-- Every run preserves word length. -/
theorem HasRunFrom.length_eq {M : ObservationMachine X Y S} {s t : S} {w : List X} {z : List Y}
    (h : M.HasRunFrom s w z t) : z.length = w.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ ih => simp [ih]

/-- Concatenation of runs. -/
theorem HasRunFrom.append {M : ObservationMachine X Y S} {s m t : S}
    {u v : List X} {z₁ z₂ : List Y}
    (h₁ : M.HasRunFrom s u z₁ m) (h₂ : M.HasRunFrom m v z₂ t) :
    M.HasRunFrom s (u ++ v) (z₁ ++ z₂) t := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hout hstep _ ih => exact HasRunFrom.cons hout hstep (ih h₂)

/-- Splitting a run over a concatenated input word `u ++ v`. -/
theorem hasRunFrom_append_iff (M : ObservationMachine X Y S) {s t : S}
    {u v : List X} {z : List Y} :
    M.HasRunFrom s (u ++ v) z t ↔
      ∃ m z₁ z₂, z = z₁ ++ z₂ ∧ M.HasRunFrom s u z₁ m ∧ M.HasRunFrom m v z₂ t := by
  constructor
  · intro h
    induction u generalizing s z with
    | nil => exact ⟨s, [], z, rfl, HasRunFrom.nil s, h⟩
    | cons x xs ih =>
      cases h with
      | cons hout hstep hrest =>
        obtain ⟨m, z₁, z₂, rfl, h₁, h₂⟩ := ih hrest
        exact ⟨m, _ :: z₁, z₂, rfl, HasRunFrom.cons hout hstep h₁, h₂⟩
  · rintro ⟨m, z₁, z₂, rfl, h₁, h₂⟩
    exact h₁.append h₂

/-- A state `t` belongs to `M.deltaWordFrom Q w` iff there is a run from some `s ∈ Q` on `w`
ending at `t`. -/
theorem mem_deltaWordFrom_iff (M : ObservationMachine X Y S) (Q : Set S) (w : List X) (t : S) :
    t ∈ M.deltaWordFrom Q w ↔ ∃ s ∈ Q, ∃ z, M.HasRunFrom s w z t := by
  induction w generalizing Q with
  | nil =>
    simp only [deltaWordFrom]
    constructor
    · intro ht
      exact ⟨t, ht, [], HasRunFrom.nil t⟩
    · rintro ⟨s, hs, z, hrun⟩
      cases hrun
      exact hs
  | cons x xs ih =>
    simp only [deltaWordFrom, ih, deltaSet, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s', ⟨s, hs, hstep⟩, zs, hrest⟩
      obtain ⟨y, hout⟩ := M.out_isSome_of_mem_delta hstep
      exact ⟨s, hs, y :: zs, HasRunFrom.cons hout hstep hrest⟩
    · rintro ⟨s, hs, z, hrun⟩
      cases hrun with
      | cons _ hstep hrest =>
        exact ⟨_, ⟨s, hs, hstep⟩, _, hrest⟩

/-- A state `t` belongs to `M.deltaWord w` iff there is a run from `M.init` on `w` ending at `t`. -/
theorem mem_deltaWord_iff (M : ObservationMachine X Y S) (w : List X) (t : S) :
    t ∈ M.deltaWord w ↔ ∃ z, M.HasRunFrom M.init w z t := by
  simp [deltaWord, mem_deltaWordFrom_iff]

/-- Every state reachable from `M.init` in a consistent OM has unique outputs on all defined
words. -/
theorem IsConsistent.unique_from_reachable {M : ObservationMachine X Y S} (hM : M.IsConsistent)
    {u w : List X} {z₀ z₁ z₂ : List Y} {s t₁ t₂ : S}
    (hreach : M.HasRunFrom M.init u z₀ s)
    (h₁ : M.HasRunFrom s w z₁ t₁) (h₂ : M.HasRunFrom s w z₂ t₂) : z₁ = z₂ := by
  have heq := hM (u ++ w) (z₀ ++ z₁) (z₀ ++ z₂) t₁ t₂ (hreach.append h₁) (hreach.append h₂)
  exact List.append_cancel_left heq

/-- If an OM has an implementation, then it is consistent. -/
theorem isConsistent_of_implements {M : ObservationMachine X Y S₁} {N : MealyMachine X Y S₂}
    (h : M.Implements N) : M.IsConsistent :=
  fun w _ _ t₁ t₂ h₁ h₂ => (h w _ t₁ h₁).symm.trans (h w _ t₂ h₂)

/-- Universe-polymorphic characterization of `n`-implementability for observation machines. -/
theorem isNImplementable_iff_exists_fintype.{u} (M : ObservationMachine X Y S) (n : ℕ) :
    M.IsNImplementable n ↔
      ∃ (S' : Type u) (_ : Fintype S') (N : MealyMachine X Y S'),
        Fintype.card S' ≤ n ∧ M.Implements N := by
  constructor
  · rintro ⟨m, N, hm, himp⟩
    let e : Fin m ≃ ULift.{u} (Fin m) := Equiv.ulift.symm
    refine ⟨ULift.{u} (Fin m), inferInstance, N.reindex e, ?_, ?_⟩
    · simpa [Fintype.card_ulift, Fintype.card_fin] using hm
    · intro w z t hw
      rw [N.reindex_equiv e w]
      exact himp w z t hw
  · rintro ⟨S', hfin, N, hcard, himp⟩
    let e : S' ≃ Fin (Fintype.card S') := Fintype.equivFin S'
    refine ⟨Fintype.card S', N.reindex e, hcard, ?_⟩
    intro w z t hw
    rw [N.reindex_equiv e w]
    exact himp w z t hw

/-- Every transition branching size is bounded above by `M.degree`. -/
theorem natCard_delta_le_degree [Fintype S] [Fintype X] (M : ObservationMachine X Y S)
    (s : S) (x : X) : Nat.card (M.delta s x) ≤ M.degree :=
  Finset.le_sup (f := fun p : S × X => Nat.card (M.delta p.1 p.2)) (Finset.mem_univ (s, x))

/-- `M.degree ≤ k` iff every transition set has cardinality at most `k`. -/
theorem degree_le_iff [Fintype S] [Fintype X] (M : ObservationMachine X Y S) (k : ℕ) :
    M.degree ≤ k ↔ ∀ s x, Nat.card (M.delta s x) ≤ k := by
  simp [degree, Finset.sup_le_iff]

/-- Expansion of `M.size` as state count plus sum of branching cardinalities. -/
theorem size_eq [Fintype S] [Fintype X] (M : ObservationMachine X Y S) :
    M.size = Fintype.card S + ∑ p : S × X, Nat.card (M.delta p.1 p.2) := by
  rfl

end ObservationMachine

/-- Embed an incompletely specified Mealy machine as a non-branching observation machine
(`main.tex:418-419`). -/
@[expose]
def ISMealyMachine.toOM {X Y S : Type*} (M : ISMealyMachine X Y S) :
    ObservationMachine X Y S where
  out s x := (M.step s x).map Prod.snd
  delta s x :=
    match M.step s x with
    | some (s', _) => {s'}
    | none => ∅
  init := M.init
  delta_nonempty s x y h := by
    cases hstep : M.step s x with
    | none => simp [hstep] at h
    | some p => exact ⟨p.1, rfl⟩
  delta_empty s x h := by
    cases hstep : M.step s x with
    | none => rfl
    | some p => simp [hstep] at h

/-- Runs of `M.toOM` coincide with `M.evalFrom`. -/
theorem ISMealyMachine.toOM_hasRunFrom_iff {X Y S : Type*} (M : ISMealyMachine X Y S)
    (s t : S) (w : List X) (z : List Y) :
    M.toOM.HasRunFrom s w z t ↔ M.evalFrom s w = some (t, z) := by
  induction w generalizing s z with
  | nil =>
    constructor
    · intro h
      cases h
      rfl
    · intro h
      simp only [evalFrom, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ObservationMachine.HasRunFrom.nil s
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | cons hout hstep hrest =>
        simp only [toOM] at hout hstep
        cases hs : M.step s x with
        | none => simp [hs] at hout
        | some p =>
          rcases p with ⟨s₁, y₁⟩
          simp only [hs, Option.map_some, Option.some.injEq, Set.mem_singleton_iff] at hout hstep
          subst hout
          subst hstep
          have h' := (ih _ _).mp hrest
          simp [evalFrom, hs, h']
    · intro h
      simp only [evalFrom] at h
      cases hs : M.step s x with
      | none => simp [hs] at h
      | some p =>
        rcases p with ⟨s₁, y₁⟩
        simp only [hs] at h
        cases hrest : M.evalFrom s₁ xs with
        | none => simp [hrest] at h
        | some q =>
          rcases q with ⟨t', ys⟩
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ObservationMachine.HasRunFrom.cons ?_ ?_ ((ih s₁ ys).mpr hrest)
          · simp [toOM, hs]
          · simp [toOM, hs]

/-- Every IS Mealy machine embeds as a consistent observation machine. -/
theorem ISMealyMachine.toOM_isConsistent {X Y S : Type*} (M : ISMealyMachine X Y S) :
    M.toOM.IsConsistent := by
  intro w z₁ z₂ t₁ t₂ h₁ h₂
  rw [M.toOM_hasRunFrom_iff] at h₁ h₂
  have h := h₁.symm.trans h₂
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  exact h.2

/-- Implementations of an IS Mealy machine coincide with implementations of `M.toOM`. -/
theorem ISMealyMachine.toOM_implements_iff {X Y S₁ S₂ : Type*}
    (M : ISMealyMachine X Y S₁) (N : MealyMachine X Y S₂) :
    M.toOM.Implements N ↔ M.Implements N := by
  constructor
  · intro h w t z hw
    exact h w z t ((M.toOM_hasRunFrom_iff M.init t w z).mpr hw)
  · intro h w z t hw
    exact h w t z ((M.toOM_hasRunFrom_iff M.init t w z).mp hw)

/-- `n`-implementability of an IS Mealy machine coincides with `n`-implementability of `M.toOM`. -/
theorem ISMealyMachine.toOM_isNImplementable_iff {X Y S : Type*}
    (M : ISMealyMachine X Y S) (n : ℕ) :
    M.toOM.IsNImplementable n ↔ M.IsNImplementable n := by
  simp only [ObservationMachine.IsNImplementable, ISMealyMachine.IsNImplementable,
    M.toOM_implements_iff]

/-- The **restriction** $T|_A$ of a Mealy machine `T` to a safety NFA `A` (`main.tex:640-676`). -/
noncomputable def MealyMachine.restrict {Y Z S₁ S₂ : Type*}
    (T : MealyMachine Y Z S₁) (A : SafetyNFA Y S₂) :
    ObservationMachine Y Z (S₁ × S₂) where
  out s y := by
    classical
    exact if (A.step s.2 y).Nonempty then some (T.lambda s.1 y) else none
  delta s y := { p | p.1 = T.delta s.1 y ∧ p.2 ∈ A.step s.2 y }
  init := (T.init, A.init)
  delta_nonempty s y z h := by
    classical
    split_ifs at h with hne
    · obtain ⟨sA', hsA'⟩ := hne
      exact ⟨(T.delta s.1 y, sA'), rfl, hsA'⟩
  delta_empty s y h := by
    classical
    split_ifs at h with hne
    · ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hp2
      exact hne ⟨p.2, hp2⟩

/-- Characterization of runs of the restriction machine $T|_A$. -/
theorem MealyMachine.restrict_hasRunFrom_iff {Y Z S₁ S₂ : Type*}
    (T : MealyMachine Y Z S₁) (A : SafetyNFA Y S₂)
    (s : S₁ × S₂) (w : List Y) (z : List Z) (t : S₁ × S₂) :
    (T.restrict A).HasRunFrom s w z t ↔
      z = T.evalLambdaFrom s.1 w ∧ t.1 = T.evalDeltaFrom s.1 w ∧ t.2 ∈ A.evalFrom {s.2} w := by
  induction w generalizing s z with
  | nil =>
    constructor
    · intro h
      cases h
      simp
    · rintro ⟨rfl, ht1, ht2⟩
      simp only [evalDeltaFrom_nil, SafetyNFA.evalFrom_nil, Set.mem_singleton_iff] at ht1 ht2
      have hst : t = s := Prod.ext ht1 ht2
      subst hst
      exact ObservationMachine.HasRunFrom.nil t
  | cons y ys ih =>
    constructor
    · intro h
      cases h with
      | @cons _ s' _ _ z₀ _ zs hout hstep hrest =>
        classical
        simp only [restrict] at hout hstep
        by_cases hne : (A.step s.2 y).Nonempty
        · simp only [hne, ↓reduceIte, Option.some.injEq] at hout
          subst hout
          obtain ⟨hs1, hs2⟩ := hstep
          obtain ⟨hzs, ht1, ht2⟩ := (ih s' zs).mp hrest
          refine ⟨by simp [hs1, hzs], by simp [hs1, ht1], ?_⟩
          simp only [SafetyNFA.evalFrom_cons, SafetyNFA.stepSet, Set.mem_singleton_iff,
            Set.iUnion_iUnion_eq_left]
          rw [SafetyNFA.evalFrom_eq_mathlib] at ht2 ⊢
          exact NFA.mem_evalFrom_iff_exists.mpr ⟨s'.2, hs2, ht2⟩
        · simp [hne] at hout
    · rintro ⟨rfl, ht1, ht2⟩
      simp only [SafetyNFA.evalFrom_cons, SafetyNFA.stepSet, Set.mem_singleton_iff,
        Set.iUnion_iUnion_eq_left] at ht2
      rw [SafetyNFA.evalFrom_eq_mathlib] at ht2
      obtain ⟨sA', hsA', hrestA⟩ := NFA.mem_evalFrom_iff_exists.mp ht2
      rw [← SafetyNFA.evalFrom_eq_mathlib] at hrestA
      have hrest : (T.restrict A).HasRunFrom (T.delta s.1 y, sA') ys
          (T.evalLambdaFrom (T.delta s.1 y) ys) t :=
        (ih (T.delta s.1 y, sA') (T.evalLambdaFrom (T.delta s.1 y) ys)).mpr ⟨rfl, ht1, hrestA⟩
      refine ObservationMachine.HasRunFrom.cons ?_ ?_ hrest
      · classical
        simp [restrict, show (A.step s.2 y).Nonempty from ⟨sA', hsA'⟩]
      · exact ⟨rfl, hsA'⟩

/-- The restriction machine $T|_A$ is consistent (`main.tex:668-671`). -/
theorem MealyMachine.restrict_isConsistent {Y Z S₁ S₂ : Type*}
    (T : MealyMachine Y Z S₁) (A : SafetyNFA Y S₂) :
    (T.restrict A).IsConsistent := by
  intro w z₁ z₂ t₁ t₂ h₁ h₂
  rw [T.restrict_hasRunFrom_iff A] at h₁ h₂
  exact h₁.1.trans h₂.1.symm

/-- The defined input words of $T|_A$ are precisely $\mathcal{L}(A)$ (`main.tex:669`). -/
theorem MealyMachine.restrict_definedWords {Y Z S₁ S₂ : Type*}
    (T : MealyMachine Y Z S₁) (A : SafetyNFA Y S₂) :
    (T.restrict A).definedWords = A.accepts := by
  ext w
  simp only [ObservationMachine.definedWords, ObservationMachine.definedWordsFrom,
    Set.mem_ofPred_eq, SafetyNFA.accepts, SafetyNFA.eval]
  constructor
  · rintro ⟨z, t, hrun⟩
    obtain ⟨_, _, ht2⟩ := (T.restrict_hasRunFrom_iff A (T.init, A.init) w z t).mp hrun
    exact ⟨t.2, ht2⟩
  · rintro ⟨sA, hsA⟩
    refine ⟨T.evalLambda w, (T.evalDelta w, sA), ?_⟩
    exact (T.restrict_hasRunFrom_iff A (T.init, A.init) w (T.evalLambda w) (T.evalDelta w, sA)).mpr
      ⟨rfl, rfl, hsA⟩

/-- When `A` is deterministic (a DFA), the restriction $T|_A$ has no branching
(`main.tex:674-675`). -/
theorem MealyMachine.restrict_subsingleton_of_isDeterministic {Y Z S₁ S₂ : Type*}
    (T : MealyMachine Y Z S₁) {A : SafetyNFA Y S₂} (hA : A.IsDeterministic)
    (s : S₁ × S₂) (y : Y) : ((T.restrict A).delta s y).Subsingleton := by
  rintro ⟨t₁, a₁⟩ ⟨ht1, ha1⟩ ⟨t₂, a₂⟩ ⟨ht2, ha2⟩
  exact Prod.ext (ht1.trans ht2.symm) (hA s.2 y ha1 ha2)

/-- A Mealy machine `T'` implements $T|_A$ iff
$\lambda_{T'}(\overline{y}) = \lambda_T(\overline{y})$ for all $\overline{y} \in \mathcal{L}(A)$
(`main.tex:644-671`). -/
theorem MealyMachine.restrict_implements_iff {Y Z S₁ S₂ S₃ : Type*}
    (T : MealyMachine Y Z S₁) (A : SafetyNFA Y S₂) (T' : MealyMachine Y Z S₃) :
    (T.restrict A).Implements T' ↔ ∀ y ∈ A.accepts, T'.evalLambda y = T.evalLambda y := by
  constructor
  · rintro h y ⟨sA, hsA⟩
    exact h y (T.evalLambda y) (T.evalDelta y, sA)
      ((T.restrict_hasRunFrom_iff A (T.init, A.init) y (T.evalLambda y) (T.evalDelta y, sA)).mpr
        ⟨rfl, rfl, hsA⟩)
  · intro h w z t hrun
    obtain ⟨rfl, _, ht2⟩ := (T.restrict_hasRunFrom_iff A (T.init, A.init) w z t).mp hrun
    exact h w ⟨t.2, ht2⟩

/-- Core reduction of Section 4.1 (`main.tex:560-568`): a Mealy machine `T'` is a replacement for
`T` in $T \circ H$ if and only if `T'` implements $T|_{\mathrm{Im}(H)}$. -/
theorem MealyMachine.implements_restrict_imageNFA_iff_isReplacement {X Y Z S₁ S₂ S₃ : Type*}
    (T : MealyMachine Y Z S₂) (H : MealyMachine X Y S₁) (T' : MealyMachine Y Z S₃) :
    (T.restrict H.imageNFA).Implements T' ↔ T'.IsReplacement T H := by
  rw [T.restrict_implements_iff H.imageNFA T', H.imageNFA_accepts, T'.isReplacement_iff_outLang T H]
  exact ⟨fun h y hy => (h y hy).symm, fun h y hy => (h y hy).symm⟩

/-- `T` is `n`-replaceable in $T \circ H$ if and only if $T|_{\mathrm{Im}(H)}$ is
`n`-implementable (`main.tex:560-573`). -/
theorem MealyMachine.isNReplaceable_iff_restrict_imageNFA {X Y Z S₁ S₂ : Type*}
    (T : MealyMachine Y Z S₂) (H : MealyMachine X Y S₁) (n : ℕ) :
    T.IsNReplaceable H n ↔ (T.restrict H.imageNFA).IsNImplementable n := by
  simp only [MealyMachine.IsNReplaceable, ObservationMachine.IsNImplementable,
    T.implements_restrict_imageNFA_iff_isReplacement H]

end Papers.arxiv_2105_10292
