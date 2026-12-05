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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient

/-!
# Synthesis of the Tail: Feasibility Characterization and Universal Solution OM

This module formalizes Sections 5.1–5.2 and Appendix D of Larrauri and Bloem, *Minimization and
Synthesis of the Tail in Sequential Compositions of Mealy Machines* (`arXiv:2105.10292`):

- **Proposition 1** (`\label{thm:feasible}`, `main.tex:1022-1031` and Appendix D):
  characterization of feasible tail synthesis instances via output determination
  `TailSynthesisFeasiblePred`, proved via the Myhill–Nerode quotient `MealyMachine.minimize` and
  partial-function subset construction, simultaneously establishing the universal upper bound
  $|S_T| \le (|S_M| + 1)^{|S_H|}$ (`exists_tail_card_le_pow`).
- **Proposition 2** (`\label{def:env_aut}`, `main.tex:1078-1165`): explicit construction of the
  universal solution observation machine `solutionOM` of size $\le |S_H| \cdot |S_M|$ whose
  implementations are precisely the solutions $T$ of $T \circ H \equiv M$.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_10292

/-! ## Proposition 1 and Universal Upper Bound -/

/-- Output-determination condition characterizing feasible instances of the Tail Synthesis Problem
(`main.tex:1025-1027`): whenever two input words produce the same output in `H`, they produce the
same output in `M`. -/
@[expose]
def TailSynthesisFeasiblePred {X Y Z S_H S_M : Type*}
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M) : Prop :=
  ∀ x₁ x₂ : List X, H.evalLambda x₁ = H.evalLambda x₂ → M.evalLambda x₁ = M.evalLambda x₂

namespace MealyMachine

/-- Myhill–Nerode state equivalence on a completely specified Mealy machine `M`. -/
@[expose]
def stateSetoid {X Z S : Type*} (M : MealyMachine X Z S) : Setoid S where
  r s₁ s₂ := ∀ w : List X, M.evalLambdaFrom s₁ w = M.evalLambdaFrom s₂ w
  iseqv :=
    ⟨fun _ _ => rfl, fun h w => (h w).symm, fun h₁ h₂ w => (h₁ w).trans (h₂ w)⟩

/-- Myhill–Nerode quotient (minimized) Mealy machine `M.minimize`. -/
@[expose]
def minimize {X Z S : Type*} (M : MealyMachine X Z S) :
    MealyMachine X Z (Quotient M.stateSetoid) where
  delta q x := Quotient.liftOn q (fun s => Quotient.mk M.stateSetoid (M.delta s x)) fun s₁ s₂ h =>
    Quotient.sound fun w => by
      have hx := h (x :: w)
      simp only [evalLambdaFrom_cons, List.cons.injEq] at hx
      exact hx.2
  lambda q x := Quotient.liftOn q (fun s => M.lambda s x) fun s₁ s₂ h => by
    have hx := h [x]
    simp only [evalLambdaFrom_cons, evalLambdaFrom_nil, List.cons.injEq, and_true] at hx
    exact hx
  init := Quotient.mk M.stateSetoid M.init

/-- Quotient projection commutes with `evalDeltaFrom`. -/
theorem minimize_evalDeltaFrom {X Z S : Type*} (M : MealyMachine X Z S)
    (s : S) (w : List X) :
    M.minimize.evalDeltaFrom (Quotient.mk M.stateSetoid s) w =
      Quotient.mk M.stateSetoid (M.evalDeltaFrom s w) := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (M.delta s x)

/-- Quotient projection preserves `evalLambdaFrom`. -/
theorem minimize_evalLambdaFrom {X Z S : Type*} (M : MealyMachine X Z S)
    (s : S) (w : List X) :
    M.minimize.evalLambdaFrom (Quotient.mk M.stateSetoid s) w = M.evalLambdaFrom s w := by
  induction w generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalLambdaFrom_cons]
    exact congrArg (M.lambda s x :: ·) (ih (M.delta s x))

/-- `M.minimize` is language-equivalent to `M`. -/
theorem minimize_equiv {X Z S : Type*} (M : MealyMachine X Z S) :
    M.minimize.Equiv M :=
  fun w => M.minimize_evalLambdaFrom M.init w

/-- In `M.minimize`, states with identical future outputs are equal. -/
theorem minimize_state_ext {X Z S : Type*} (M : MealyMachine X Z S)
    {q₁ q₂ : Quotient M.stateSetoid}
    (h : ∀ w : List X, M.minimize.evalLambdaFrom q₁ w = M.minimize.evalLambdaFrom q₂ w) :
    q₁ = q₂ := by
  refine Quotient.inductionOn₂ q₁ q₂ (fun s₁ s₂ h => Quotient.sound fun w => ?_) h
  simpa only [minimize_evalLambdaFrom] using h w

end MealyMachine

/-- **Upper bound on tail synthesis size**: any feasible instance `(H, M)` over finite state spaces
(with nonempty output alphabet `Z`) admits a solution `T` with at most
$(|S_M| + 1)^{|S_H|}$ states, constructed by running the subset construction on `H` and the
Myhill–Nerode quotient `M.minimize`. -/
theorem exists_tail_card_le_pow {X Y Z S_H S_M : Type*} [Fintype S_H] [Fintype S_M] [Nonempty Z]
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M)
    (hfeas : TailSynthesisFeasiblePred H M) :
    ∃ (m : ℕ) (T : MealyMachine Y Z (Fin m)),
      m ≤ (Fintype.card S_M + 1) ^ Fintype.card S_H ∧ (T.cascade H).Equiv M := by
  classical
  let M' := M.minimize
  let S_M' := Quotient M.stateSetoid
  have hfeas' : TailSynthesisFeasiblePred H M' := fun x₁ x₂ hH => by
    rw [M.minimize_equiv x₁, M.minimize_equiv x₂]
    exact hfeas x₁ x₂ hH
  -- Single-valuedness: equal `H`-output and equal `H`-state imply equal `M'`-state.
  have huniq : ∀ x₁ x₂ : List X, H.evalLambda x₁ = H.evalLambda x₂ →
      H.evalDelta x₁ = H.evalDelta x₂ → M'.evalDelta x₁ = M'.evalDelta x₂ := by
    intro x₁ x₂ hlam hdel
    apply M.minimize_state_ext
    intro u
    have hH : H.evalLambda (x₁ ++ u) = H.evalLambda (x₂ ++ u) := by
      rw [H.evalLambda_append, H.evalLambda_append, hlam, hdel]
    have hM' := hfeas' (x₁ ++ u) (x₂ ++ u) hH
    rw [M'.evalLambda_append, M'.evalLambda_append, hfeas' x₁ x₂ hlam] at hM'
    exact List.append_cancel_left hM'
  -- Build the partial-function subset automaton on `S_H → Option S_M'`.
  let deltaT : (S_H → Option S_M') → Y → S_H → Option S_M' := fun f y sH' =>
    if h : ∃ p : S_H × S_M' × X,
        f p.1 = some p.2.1 ∧ H.lambda p.1 p.2.2 = y ∧ H.delta p.1 p.2.2 = sH' then
      some (M'.delta h.choose.2.1 h.choose.2.2)
    else
      none
  let lambdaT : (S_H → Option S_M') → Y → Z := fun f y =>
    if h : ∃ p : S_H × S_M' × X, f p.1 = some p.2.1 ∧ H.lambda p.1 p.2.2 = y then
      M'.lambda h.choose.2.1 h.choose.2.2
    else
      Classical.arbitrary Z
  let initT : S_H → Option S_M' := fun sH => if sH = H.init then some M'.init else none
  let T : MealyMachine Y Z (S_H → Option S_M') := ⟨deltaT, lambdaT, initT⟩
  -- Subset-construction invariant for `T.evalDelta`.
  have hinv : ∀ (w : List Y) (sH : S_H) (sM' : S_M'),
      T.evalDelta w sH = some sM' ↔
        ∃ x : List X, H.evalLambda x = w ∧ H.evalDelta x = sH ∧ M'.evalDelta x = sM' := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro sH sM'
      change initT sH = some sM' ↔ _
      constructor
      · intro h
        by_cases hsH : sH = H.init
        · simp only [initT, hsH, ↓reduceIte, Option.some.injEq] at h
          exact ⟨[], rfl, hsH.symm, h⟩
        · simp only [initT, hsH, ↓reduceIte] at h
          cases h
      · rintro ⟨x, hlam, hdelH, hdelM⟩
        cases x with
        | nil =>
          simp only [MealyMachine.evalDelta_nil] at hdelH hdelM
          simp [initT, hdelH, hdelM]
        | cons _ _ => cases hlam
    | append_singleton w y ih =>
      intro sH' sM''
      rw [T.evalDelta_append]
      change deltaT (T.evalDelta w) y sH' = some sM'' ↔ _
      constructor
      · intro h
        dsimp only [deltaT] at h
        by_cases hex : ∃ p : S_H × S_M' × X,
            T.evalDelta w p.1 = some p.2.1 ∧ H.lambda p.1 p.2.2 = y ∧ H.delta p.1 p.2.2 = sH'
        · rw [dite_eq_left hex] at h
          simp only [Option.some.injEq] at h
          have hspec := hex.choose_spec
          obtain ⟨xs, hxsLam, hxsDelH, hxsDelM⟩ := (ih hex.choose.1 hex.choose.2.1).mp hspec.1
          refine ⟨xs ++ [hex.choose.2.2], ?_, ?_, ?_⟩
          · rw [H.evalLambda_append, hxsLam, hxsDelH]
            simp [hspec.2.1]
          · rw [H.evalDelta_append, hxsDelH]
            simpa using hspec.2.2
          · rw [M'.evalDelta_append, hxsDelM]
            simpa using h
        · rw [dite_eq_right hex] at h
          cases h
      · rintro ⟨x, hlam, hdelH, hdelM⟩
        rcases List.eq_nil_or_concat x with rfl | ⟨xs, a, rfl⟩
        · simp at hlam
        rw [List.concat_eq_append] at hlam hdelH hdelM
        have hlen : (xs ++ [a]).length = (w ++ [y]).length := by
          rw [← H.length_evalLambda (xs ++ [a]), hlam]
        rw [H.evalLambda_append] at hlam
        have hxs_len : (H.evalLambda xs).length = w.length := by
          simp only [MealyMachine.length_evalLambda, List.length_append, List.length_singleton]
            at hlen ⊢
          omega
        have hsplit := List.append_inj hlam hxs_len
        have hlam_xs : H.evalLambda xs = w := hsplit.1
        have hlam_a : H.lambda (H.evalDelta xs) a = y := by simpa using hsplit.2
        have hdelH_a : H.delta (H.evalDelta xs) a = sH' := by
          rw [H.evalDelta_append] at hdelH
          simpa using hdelH
        have hdelM_a : M'.delta (M'.evalDelta xs) a = sM'' := by
          rw [M'.evalDelta_append] at hdelM
          simpa using hdelM
        have hfxs : T.evalDelta w (H.evalDelta xs) = some (M'.evalDelta xs) :=
          (ih _ _).mpr ⟨xs, hlam_xs, rfl, rfl⟩
        have hex : ∃ p : S_H × S_M' × X,
            T.evalDelta w p.1 = some p.2.1 ∧ H.lambda p.1 p.2.2 = y ∧ H.delta p.1 p.2.2 = sH' :=
          ⟨(H.evalDelta xs, M'.evalDelta xs, a), hfxs, hlam_a, hdelH_a⟩
        dsimp only [deltaT]
        rw [dite_eq_left hex]
        congr 1
        have hspec₁ := hex.choose_spec
        obtain ⟨xs₁, hxs₁Lam, hxs₁DelH, hxs₁DelM⟩ := (ih hex.choose.1 hex.choose.2.1).mp hspec₁.1
        have hlam_eq : H.evalLambda (xs₁ ++ [hex.choose.2.2]) = H.evalLambda (xs ++ [a]) := by
          rw [H.evalLambda_append, H.evalLambda_append, hxs₁Lam, hlam_xs, hxs₁DelH]
          simp [hspec₁.2.1, hlam_a]
        have hdel_eq : H.evalDelta (xs₁ ++ [hex.choose.2.2]) = H.evalDelta (xs ++ [a]) := by
          rw [H.evalDelta_append, H.evalDelta_append, hxs₁DelH]
          simpa [hdelH_a] using hspec₁.2.2
        have hM_eq := huniq (xs₁ ++ [hex.choose.2.2]) (xs ++ [a]) hlam_eq hdel_eq
        rw [M'.evalDelta_append, M'.evalDelta_append, hxs₁DelM] at hM_eq
        simpa [hdelM_a] using hM_eq
  -- Verify `T ∘ H ≡ M`.
  have hequiv : (T.cascade H).Equiv M := by
    intro x
    rw [T.cascade_evalLambda H x, ← M.minimize_equiv x]
    induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs a ih =>
      rw [H.evalLambda_append, T.evalLambda_append, M'.evalLambda_append, ih]
      congr 1
      simp only [MealyMachine.evalLambdaFrom_cons, MealyMachine.evalLambdaFrom_nil,
        List.cons.injEq, and_true]
      have hfxs : T.evalDelta (H.evalLambda xs) (H.evalDelta xs) = some (M'.evalDelta xs) :=
        (hinv (H.evalLambda xs) (H.evalDelta xs) (M'.evalDelta xs)).mpr ⟨xs, rfl, rfl, rfl⟩
      have hex : ∃ p : S_H × S_M' × X,
          T.evalDelta (H.evalLambda xs) p.1 = some p.2.1 ∧
          H.lambda p.1 p.2.2 = H.lambda (H.evalDelta xs) a :=
        ⟨(H.evalDelta xs, M'.evalDelta xs, a), hfxs, rfl⟩
      change lambdaT (T.evalDelta (H.evalLambda xs)) (H.lambda (H.evalDelta xs) a) = _
      dsimp only [lambdaT]
      rw [dite_eq_left hex]
      have hspec₁ := hex.choose_spec
      obtain ⟨xs₁, hxs₁Lam, hxs₁DelH, hxs₁DelM⟩ := (hinv _ hex.choose.1 hex.choose.2.1).mp hspec₁.1
      have hH_eq : H.evalLambda (xs₁ ++ [hex.choose.2.2]) = H.evalLambda (xs ++ [a]) := by
        rw [H.evalLambda_append, H.evalLambda_append, hxs₁Lam, hxs₁DelH]
        simp [hspec₁.2]
      have hM_eq := hfeas' (xs₁ ++ [hex.choose.2.2]) (xs ++ [a]) hH_eq
      rw [M'.evalLambda_append, M'.evalLambda_append, hfeas' xs₁ xs hxs₁Lam] at hM_eq
      have htail := List.append_cancel_left hM_eq
      rw [hxs₁DelM] at htail
      simpa using htail
  have hcard : Fintype.card (S_H → Option S_M') ≤ (Fintype.card S_M + 1) ^ Fintype.card S_H := by
    rw [Fintype.card_fun, Fintype.card_option]
    exact Nat.pow_le_pow_left
      (Nat.add_le_add_right (Fintype.card_quotient_le M.stateSetoid) 1) _
  let e : (S_H → Option S_M') ≃ Fin (Fintype.card (S_H → Option S_M')) := Fintype.equivFin _
  refine ⟨Fintype.card (S_H → Option S_M'), T.reindex e, hcard, ?_⟩
  intro x
  rw [MealyMachine.cascade_evalLambda, T.reindex_equiv e, ← MealyMachine.cascade_evalLambda]
  exact hequiv x

/-- **Proposition 1** (`\label{thm:feasible}`, `main.tex:1022-1031`, Appendix D):
there exists a finite Mealy machine `T` with $T \circ H \equiv M$ if and only if for all
$\overline{x}, \overline{x}' \in X^*$ with $\lambda_H(\overline{x}) = \lambda_H(\overline{x}')$,
we also have $\lambda_M(\overline{x}) = \lambda_M(\overline{x}')$. -/
theorem exists_tail_iff_output_determined.{u} {X Y Z S_H S_M : Type*}
    [Finite S_H] [Finite S_M] [Nonempty Z]
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M) :
    (∃ (S_T : Type u) (_ : Fintype S_T) (T : MealyMachine Y Z S_T),
      (T.cascade H).Equiv M) ↔ TailSynthesisFeasiblePred H M := by
  constructor
  · rintro ⟨S_T, _, T, heq⟩ x₁ x₂ hH
    have h₁ := heq x₁
    have h₂ := heq x₂
    rw [T.cascade_evalLambda] at h₁ h₂
    rw [← h₁, ← h₂, hH]
  · intro hfeas
    let _ : Fintype S_H := Fintype.ofFinite S_H
    let _ : Fintype S_M := Fintype.ofFinite S_M
    obtain ⟨m, T, _, heq⟩ := exists_tail_card_le_pow H M hfeas
    let e : Fin m ≃ ULift.{u} (Fin m) := Equiv.ulift.symm
    refine ⟨ULift.{u} (Fin m), inferInstance, T.reindex e, ?_⟩
    intro x
    rw [MealyMachine.cascade_evalLambda, T.reindex_equiv e, ← MealyMachine.cascade_evalLambda]
    exact heq x

/-! ## Proposition 2: Universal Solution OM -/

/-- Reachable state pairs in the synchronous product $H \times M$ (`main.tex:1115-1122`). -/
@[expose]
def ReachableProd {X Y Z S_H S_M : Type*}
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M) : Type _ :=
  { p : S_H × S_M // ∃ x : List X, H.evalDelta x = p.1 ∧ M.evalDelta x = p.2 }

/-- Cardinality of `ReachableProd H M` is at most $|S_H| \cdot |S_M|$. -/
theorem card_reachableProd_le {X Y Z S_H S_M : Type*} [Fintype S_H] [Fintype S_M]
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M) :
    Nat.card (ReachableProd H M) ≤ Fintype.card S_H * Fintype.card S_M := by
  have hle : Nat.card (ReachableProd H M) ≤ Nat.card (S_H × S_M) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod] using hle

/-- The universal solution observation machine $N$ of Section 5.2 (`main.tex:1114-1146`) for a
feasible synthesis instance `(H, M)`. -/
noncomputable def solutionOM {X Y Z S_H S_M : Type*}
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M) :
    ObservationMachine Y Z (ReachableProd H M) where
  out p y := by
    classical
    exact if h : ∃ x : X, H.lambda p.1.1 x = y then some (M.lambda p.1.2 h.choose) else none
  delta p y :=
    { q | ∃ x : X, H.lambda p.1.1 x = y ∧ H.delta p.1.1 x = q.1.1 ∧ M.delta p.1.2 x = q.1.2 }
  init := ⟨(H.init, M.init), ⟨[], rfl, rfl⟩⟩
  delta_nonempty p y z h := by
    classical
    split_ifs at h with hex
    · obtain ⟨u, huH, huM⟩ := p.2
      let a := hex.choose
      have ha : H.lambda p.1.1 a = y := hex.choose_spec
      refine ⟨⟨(H.delta p.1.1 a, M.delta p.1.2 a), ⟨u ++ [a], ?_, ?_⟩⟩, a, ha, rfl, rfl⟩
      · rw [H.evalDelta_append, huH]; rfl
      · rw [M.evalDelta_append, huM]; rfl
  delta_empty p y h := by
    classical
    split_ifs at h with hex
    · ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hlam, _, _⟩
      exact hex ⟨x, hlam⟩

/-- Initial state of `solutionOM H M`. -/
theorem solutionOM_init {X Y Z S_H S_M : Type*}
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M) :
    ((solutionOM H M).init).1 = (H.init, M.init) := by rfl

/-- Membership in the transition set `(solutionOM H M).delta p y`. -/
theorem solutionOM_mem_delta_iff {X Y Z S_H S_M : Type*}
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M)
    (p q : ReachableProd H M) (y : Y) :
    q ∈ (solutionOM H M).delta p y ↔
      ∃ x : X, H.lambda p.1.1 x = y ∧ H.delta p.1.1 x = q.1.1 ∧ M.delta p.1.2 x = q.1.2 := by
  rfl

/-- Output of `solutionOM H M` when every `x` with `H.lambda p.1.1 x = y` produces the same
`M`-output `z`. -/
theorem solutionOM_out_eq_some {X Y Z S_H S_M : Type*}
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M)
    (p : ReachableProd H M) (y : Y) (z : Z)
    (hex : ∃ x : X, H.lambda p.1.1 x = y)
    (huniq : ∀ x : X, H.lambda p.1.1 x = y → M.lambda p.1.2 x = z) :
    (solutionOM H M).out p y = some z := by
  classical
  change (if h : ∃ x : X, H.lambda p.1.1 x = y then some (M.lambda p.1.2 h.choose) else none) =
    some z
  rw [dite_eq_left hex]
  exact congrArg some (huniq hex.choose hex.choose_spec)

/-- Characterization of runs of `solutionOM H M` from a feasible instance (`main.tex:1161-1164`). -/
theorem solutionOM_hasRun_iff {X Y Z S_H S_M : Type*}
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M)
    (hfeas : TailSynthesisFeasiblePred H M)
    (w : List Y) (z : List Z) (q : ReachableProd H M) :
    (solutionOM H M).HasRunFrom (solutionOM H M).init w z q ↔
      ∃ x : List X, H.evalLambda x = w ∧ M.evalLambda x = z ∧
        H.evalDelta x = q.1.1 ∧ M.evalDelta x = q.1.2 := by
  classical
  have hdet : ∀ (p : ReachableProd H M) (x₁ x₂ : X),
      H.lambda p.1.1 x₁ = H.lambda p.1.1 x₂ → M.lambda p.1.2 x₁ = M.lambda p.1.2 x₂ := by
    intro p x₁ x₂ hlam
    obtain ⟨u, huH, huM⟩ := p.2
    have hH : H.evalLambda (u ++ [x₁]) = H.evalLambda (u ++ [x₂]) := by
      rw [H.evalLambda_append, H.evalLambda_append, huH]
      simp [hlam]
    have hM := hfeas (u ++ [x₁]) (u ++ [x₂]) hH
    rw [M.evalLambda_append, M.evalLambda_append, huM] at hM
    have htail := List.append_cancel_left hM
    simpa using htail
  induction w using List.reverseRecOn generalizing z q with
  | nil =>
    constructor
    · intro hrun
      cases hrun
      exact ⟨[], rfl, rfl, rfl, rfl⟩
    · rintro ⟨x, hlam, hz, hdelH, hdelM⟩
      cases x with
      | nil =>
        subst hz
        have hq : q = (solutionOM H M).init := Subtype.ext (Prod.ext hdelH.symm hdelM.symm)
        subst hq
        exact ObservationMachine.HasRunFrom.nil _
      | cons _ _ => cases hlam
  | append_singleton w y ih =>
    constructor
    · intro hrun
      obtain ⟨p, z₁, z₂, rfl, hpre, hlast⟩ :=
        ((solutionOM H M).hasRunFrom_append_iff).mp hrun
      cases hlast with
      | @cons _ q' _ _ o _ zs hout hstep hrest =>
        cases hrest
        obtain ⟨xs, hxsLam, hxsOut, hxsDelH, hxsDelM⟩ := (ih z₁ p).mp hpre
        rcases hstep with ⟨a, haLam, haDelH, haDelM⟩
        have hex : ∃ x : X, H.lambda p.1.1 x = y := ⟨a, haLam⟩
        simp only [solutionOM, hex, ↓reduceDIte, Option.some.injEq] at hout
        have ho_eq : M.lambda p.1.2 a = o := by
          rw [← hout]
          exact hdet p a hex.choose (haLam.trans hex.choose_spec.symm)
        refine ⟨xs ++ [a], ?_, ?_, ?_, ?_⟩
        · rw [H.evalLambda_append, hxsLam, hxsDelH]; simp [haLam]
        · rw [M.evalLambda_append, hxsOut, hxsDelM]; simp [ho_eq]
        · rw [H.evalDelta_append, hxsDelH]; simpa using haDelH
        · rw [M.evalDelta_append, hxsDelM]; simpa using haDelM
    · rintro ⟨x, hlam, hz, hdelH, hdelM⟩
      rcases List.eq_nil_or_concat x with rfl | ⟨xs, a, rfl⟩
      · simp at hlam
      rw [List.concat_eq_append] at hlam hz hdelH hdelM
      have hlen : (xs ++ [a]).length = (w ++ [y]).length := by
        rw [← H.length_evalLambda (xs ++ [a]), hlam]
      rw [H.evalLambda_append] at hlam
      have hxs_len : (H.evalLambda xs).length = w.length := by
        simp only [MealyMachine.length_evalLambda, List.length_append, List.length_singleton]
          at hlen ⊢
        omega
      have hsplit := List.append_inj hlam hxs_len
      have hlam_xs : H.evalLambda xs = w := hsplit.1
      have hlam_a : H.lambda (H.evalDelta xs) a = y := by simpa using hsplit.2
      let p : ReachableProd H M := ⟨(H.evalDelta xs, M.evalDelta xs), ⟨xs, rfl, rfl⟩⟩
      have hpre : (solutionOM H M).HasRunFrom (solutionOM H M).init w (M.evalLambda xs) p :=
        (ih (M.evalLambda xs) p).mpr ⟨xs, hlam_xs, rfl, rfl, rfl⟩
      have hex : ∃ x' : X, H.lambda p.1.1 x' = y := ⟨a, hlam_a⟩
      have hout : (solutionOM H M).out p y = some (M.lambda (M.evalDelta xs) a) := by
        simp only [solutionOM, hex, ↓reduceDIte, Option.some.injEq]
        exact hdet p hex.choose a (hex.choose_spec.trans hlam_a.symm)
      have hstep : q ∈ (solutionOM H M).delta p y := by
        refine ⟨a, hlam_a, ?_, ?_⟩
        · rw [H.evalDelta_append] at hdelH; simpa [p] using hdelH
        · rw [M.evalDelta_append] at hdelM; simpa [p] using hdelM
      have hz_eq : M.evalLambda xs ++ [M.lambda (M.evalDelta xs) a] = z := by
        rw [← hz, M.evalLambda_append]
        rfl
      rw [← hz_eq]
      exact hpre.append (ObservationMachine.HasRunFrom.cons hout hstep
        (ObservationMachine.HasRunFrom.nil q))

/-- `solutionOM H M` is consistent whenever `(H, M)` is feasible. -/
theorem solutionOM_isConsistent {X Y Z S_H S_M : Type*}
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M)
    (hfeas : TailSynthesisFeasiblePred H M) :
    (solutionOM H M).IsConsistent := by
  intro w z₁ z₂ q₁ q₂ h₁ h₂
  obtain ⟨x₁, hH₁, hM₁, _, _⟩ := (solutionOM_hasRun_iff H M hfeas w z₁ q₁).mp h₁
  obtain ⟨x₂, hH₂, hM₂, _, _⟩ := (solutionOM_hasRun_iff H M hfeas w z₂ q₂).mp h₂
  rw [← hM₁, ← hM₂]
  exact hfeas x₁ x₂ (hH₁.trans hH₂.symm)

/-- The defined words of `solutionOM H M` are precisely $\mathrm{Out}(H)$ (`main.tex:1160`). -/
theorem solutionOM_definedWords {X Y Z S_H S_M : Type*}
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M)
    (hfeas : TailSynthesisFeasiblePred H M) :
    (solutionOM H M).definedWords = H.outLang := by
  ext w
  rw [ObservationMachine.mem_definedWords_iff, MealyMachine.mem_outLang_iff]
  constructor
  · rintro ⟨z, q, hrun⟩
    obtain ⟨x, hH, _, _, _⟩ := (solutionOM_hasRun_iff H M hfeas w z q).mp hrun
    exact ⟨x, hH⟩
  · rintro ⟨x, hH⟩
    let q : ReachableProd H M := ⟨(H.evalDelta x, M.evalDelta x), ⟨x, rfl, rfl⟩⟩
    exact ⟨M.evalLambda x, q,
      (solutionOM_hasRun_iff H M hfeas w (M.evalLambda x) q).mpr ⟨x, hH, rfl, rfl, rfl⟩⟩

/-- **Proposition 2** (`main.tex:1148-1153`): for a feasible instance `(H, M)`, a Mealy machine
`T` satisfies $T \circ H \equiv M$ if and only if `T` implements `solutionOM H M`. -/
theorem solutionOM_implements_iff {X Y Z S_H S_M S_T : Type*}
    (H : MealyMachine X Y S_H) (M : MealyMachine X Z S_M)
    (hfeas : TailSynthesisFeasiblePred H M) (T : MealyMachine Y Z S_T) :
    (solutionOM H M).Implements T ↔ (T.cascade H).Equiv M := by
  constructor
  · intro himp x
    rw [T.cascade_evalLambda]
    let q : ReachableProd H M := ⟨(H.evalDelta x, M.evalDelta x), ⟨x, rfl, rfl⟩⟩
    have hrun : (solutionOM H M).HasRunFrom (solutionOM H M).init
        (H.evalLambda x) (M.evalLambda x) q :=
      (solutionOM_hasRun_iff H M hfeas _ _ q).mpr ⟨x, rfl, rfl, rfl, rfl⟩
    exact himp _ _ q hrun
  · intro heq w z q hrun
    obtain ⟨x, rfl, rfl, _, _⟩ := (solutionOM_hasRun_iff H M hfeas w z q).mp hrun
    simpa [T.cascade_evalLambda] using heq x

end Papers.arxiv_2105_10292
