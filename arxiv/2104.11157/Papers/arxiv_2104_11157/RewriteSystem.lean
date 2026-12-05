module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson,
   "Ackermann's Function in Iterative Form: A Proof Assistant Experiment", arXiv:2104.11157,
   https://arxiv.org/abs/2104.11157 (Bull. Symb. Log. 27(4), 2021, pp. 426–435,
   DOI: 10.1017/bsl.2021.47). Original paper copyright (c) 2021 Lawrence C. Paulson, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2104_11157.Defs

/-!
# Partial-Function Example and Ackermann Rewrite Systems (`arXiv:2104.11157`)

Formalization of Sections 2–3 of Lawrence C. Paulson, *Ackermann's Function in Iterative Form:
A Proof Assistant Experiment* (`Ack.tex`, `arXiv:2104.11157`), placed strictly inside
`namespace Papers.arxiv_2104_11157` and built on `Papers.arxiv_2104_11157.Defs` and
`PaperLib.Logic.ProofTheory.{Rewriting,AbstractRewriting}`.

## Main declarations

- **Non-terminating recursion and everywhere-undefined specification (`Ack.tex`, Section 2)**:
  - `Papers.arxiv_2104_11157.no_total_swap_succ`: refutation of a total function satisfying
    $f(m, n) = f(n, m) + 1$.
  - `Papers.arxiv_2104_11157.not_undefGraph`,
    `Papers.arxiv_2104_11157.undefGraph_step_fn`,
    `Papers.arxiv_2104_11157.undefGraph_set_eq_empty`,
    `Papers.arxiv_2104_11157.not_undefDom`,
    `Papers.arxiv_2104_11157.undefDom_set_eq_empty`,
    `Papers.arxiv_2104_11157.undefFun_eval`,
    `Papers.arxiv_2104_11157.undef_eval_vacuous`: emptiness of the inductive graph $G_U$ and
    domain $D_U$ for $U(x) = U(x) + 1$ and vacuous satisfaction of the conditional evaluation law.
- **Anchored iterative Ackermann rewrite system (`Ack.tex`, Section 3)**:
  - `Papers.arxiv_2104_11157.AckStep.unique`,
    `Papers.arxiv_2104_11157.ackStep_isDeterministic`,
    `Papers.arxiv_2104_11157.ackStep_isConfluent`,
    `Papers.arxiv_2104_11157.exists_ackStep_iff`,
    `Papers.arxiv_2104_11157.ackStep_isNormalForm_iff`,
    `Papers.arxiv_2104_11157.ackStep_normalForm_unique`,
    `Papers.arxiv_2104_11157.ackStep_reflTransGen_normalForm_unique`: determinism, confluence,
    normal-form characterization, and normal-form uniqueness of `AckStep`.
  - `Papers.arxiv_2104_11157.ackStep_nStep_three_two_eq_nine`,
    `Papers.arxiv_2104_11157.ackStep_reflTransGen_three_two_eq_nine`,
    `Papers.arxiv_2104_11157.ackStep_reflTransGen_three_two`: explicit 44-step execution trace
    computing $A(2, 3) = 9$ from `[3, 2]`.
- **Explicit $\Box$-anchor equivalence and unanchored non-termination (`Ack.tex`, Section 3)**:
  - `Papers.arxiv_2104_11157.ackBoxStep_encodeList_iff`,
    `Papers.arxiv_2104_11157.ackBoxStep_reflTransGen_encodeList_iff`: equivalence between
    head-only `AckStep` and interior rewriting with the explicit anchor symbol $\Box$.
  - `Papers.arxiv_2104_11157.ackStepUnanchored_nil_left`,
    `Papers.arxiv_2104_11157.ackStepUnanchored_singleton_left`,
    `Papers.arxiv_2104_11157.ackStepUnanchored_iff_append`,
    `Papers.arxiv_2104_11157.ackStepUnanchored_cycle`,
    `Papers.arxiv_2104_11157.exists_infinite_ackStepUnanchored`,
    `Papers.arxiv_2104_11157.not_wellFounded_flip_ackStepUnanchored`,
    `Papers.arxiv_2104_11157.not_isTerminating_ackStepUnanchored`: context characterization and
    non-termination of unanchored interior rewriting via `[1, 1] → [0, 1, 0] → [0, 2] → [1, 1]`.

## Source correspondence

- `Ack.tex`, Section 2 (line 103, $f(m, n) = f(n, m) + 1$): `no_total_swap_succ`.
- `Ack.tex`, Section 2 (lines 115–119, $G_U$, $D_U$, $U(x) = U(x) + 1$): `not_undefGraph`,
  `undefGraph_step_fn`, `undefGraph_set_eq_empty`, `not_undefDom`, `undefDom_set_eq_empty`,
  `undefFun_eval`, `undef_eval_vacuous`.
- `Ack.tex`, Section 3 (lines 125–132, anchored rewrite rules): `AckStep.unique`,
  `ackStep_isDeterministic`, `ackStep_isConfluent`, `exists_ackStep_iff`,
  `ackStep_isNormalForm_iff`, `ackStep_normalForm_unique`,
  `ackStep_reflTransGen_normalForm_unique`.
- `Ack.tex`, Section 3 (lines 133–180, execution trace for $A(2, 3) = 9$):
  `ackStep_nStep_three_two_eq_nine`, `ackStep_reflTransGen_three_two_eq_nine`,
  `ackStep_reflTransGen_three_two`.
- `Ack.tex`, Section 3 (lines 182–187, explicit $\Box$-prefixed rules):
  `ackBoxStep_encodeList_iff`, `ackBoxStep_reflTransGen_encodeList_iff`.
- `Ack.tex`, Section 3, footnote 2 (line 195, non-termination without anchors):
  `ackStepUnanchored_nil_left`, `ackStepUnanchored_singleton_left`,
  `ackStepUnanchored_iff_append`, `ackStepUnanchored_cycle`,
  `exists_infinite_ackStepUnanchored`, `not_wellFounded_flip_ackStepUnanchored`,
  `not_isTerminating_ackStepUnanchored`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_11157

section EverywhereUndefined

/-- No total binary function `f : ℕ → ℕ → ℕ` satisfies `f m n = f n m + 1` for all `m` and `n`,
since specializing at `(0, 0)` yields `f 0 0 = f 0 0 + 1`. -/
theorem no_total_swap_succ : ¬ ∃ f : ℕ → ℕ → ℕ, ∀ m n, f m n = f n m + 1 := by
  rintro ⟨f, hf⟩
  have h00 := hf 0 0
  omega

/-- The inductive graph `UndefGraph` contains no pairs `(x, y)`. -/
@[simp]
theorem not_undefGraph (x y : ℕ) : ¬ UndefGraph x y := by
  intro h
  induction h with
  | step _ ih => exact ih

/-- Functional form of the inductive step rule for `UndefGraph`: if `(x, h x) ∈ G_U`, then
`(x, h x + 1) ∈ G_U`. -/
theorem undefGraph_step_fn (x : ℕ) (h : ℕ → ℕ) :
    UndefGraph x (h x) → UndefGraph x (h x + 1) :=
  UndefGraph.step

/-- As a subset of `ℕ × ℕ`, the graph `UndefGraph` is empty. -/
theorem undefGraph_set_eq_empty : {p : ℕ × ℕ | UndefGraph p.1 p.2} = ∅ := by
  ext ⟨x, y⟩
  simp

/-- The inductive domain `UndefDom` contains no natural numbers. -/
@[simp]
theorem not_undefDom (x : ℕ) : ¬ UndefDom x := by
  intro h
  induction h with
  | step _ ih => exact ih

/-- As a subset of `ℕ`, the domain `UndefDom` is empty. -/
theorem undefDom_set_eq_empty : {x : ℕ | UndefDom x} = ∅ := by
  ext x
  simp

/-- The Hilbert-choice function `undefFun` vacuously satisfies `undefFun x = undefFun x + 1` on
the empty domain `UndefDom`. -/
theorem undefFun_eval (x : ℕ) (hx : UndefDom x) : undefFun x = undefFun x + 1 :=
  (not_undefDom x hx).elim

/-- Any total function `f : ℕ → ℕ` vacuously satisfies the conditional evaluation equation
`f x = f x + 1` for every `x` in the empty domain `UndefDom`. -/
theorem undef_eval_vacuous (f : ℕ → ℕ) (x : ℕ) (hx : UndefDom x) : f x = f x + 1 :=
  (not_undefDom x hx).elim

end EverywhereUndefined

section AnchoredRewriteSystem

/-- The anchored rewrite relation `AckStep` is right-unique. -/
theorem AckStep.unique {L L₁ L₂ : List ℕ} (h₁ : AckStep L L₁) (h₂ : AckStep L L₂) :
    L₁ = L₂ := by
  cases h₁ with
  | zero n L =>
    rw [ackStep_cons_zero_iff] at h₂
    exact h₂.symm
  | succZero m L =>
    rw [ackStep_zero_cons_succ_iff] at h₂
    exact h₂.symm
  | succSucc n m L =>
    rw [ackStep_succ_cons_succ_iff] at h₂
    exact h₂.symm

/-- The anchored rewrite relation `AckStep` is deterministic (`Relation.IsDeterministic`). -/
theorem ackStep_isDeterministic : Relation.IsDeterministic AckStep :=
  Relation.isDeterministic_iff.mpr fun _ _ _ h₁ h₂ ↦ h₁.unique h₂

/-- The anchored rewrite relation `AckStep` is confluent (`Relation.IsConfluent`). -/
theorem ackStep_isConfluent : Relation.IsConfluent AckStep :=
  ackStep_isDeterministic.isConfluent

/-- A list `L` admits an `AckStep` reduction if and only if it has length at least `2`. -/
theorem exists_ackStep_iff (L : List ℕ) : (∃ L', AckStep L L') ↔ 2 ≤ L.length := by
  match L with
  | [] => simp
  | [m] => simp
  | n :: 0 :: L =>
    simp only [List.length_cons, Nat.reduceLeDiff, iff_true]
    exact ⟨(n + 1) :: L, .zero n L⟩
  | 0 :: (m + 1) :: L =>
    simp only [List.length_cons, Nat.reduceLeDiff, iff_true]
    exact ⟨1 :: m :: L, .succZero m L⟩
  | (n + 1) :: (m + 1) :: L =>
    simp only [List.length_cons, Nat.reduceLeDiff, iff_true]
    exact ⟨n :: (m + 1) :: m :: L, .succSucc n m L⟩

/-- A list `L` is an `AckStep`-normal form (`Relation.IsNormalForm AckStep L`) if and only if
its length is strictly less than `2` (i.e. `L = []` or `L = [m]`). -/
theorem ackStep_isNormalForm_iff (L : List ℕ) : Relation.IsNormalForm AckStep L ↔ L.length < 2 := by
  rw [Relation.isNormalForm_iff, ← not_exists, exists_ackStep_iff, Nat.not_le]

/-- Any two `AckStep`-normal forms (`Relation.HasNormalForm`) of the same list `L` are equal. -/
theorem ackStep_normalForm_unique {L L₁ L₂ : List ℕ}
    (h₁ : Relation.HasNormalForm AckStep L L₁) (h₂ : Relation.HasNormalForm AckStep L L₂) :
    L₁ = L₂ :=
  Relation.normalForm_unique_of_isConfluent ackStep_isConfluent h₁ h₂

/-- Any two `AckStep`-normal forms reachable from the same list `L` via `Relation.ReflTransGen`
are equal. -/
theorem ackStep_reflTransGen_normalForm_unique {L L₁ L₂ : List ℕ}
    (h₁ : Relation.ReflTransGen AckStep L L₁) (hnf₁ : Relation.IsNormalForm AckStep L₁)
    (h₂ : Relation.ReflTransGen AckStep L L₂) (hnf₂ : Relation.IsNormalForm AckStep L₂) :
    L₁ = L₂ :=
  ackStep_normalForm_unique
    (Relation.hasNormalForm_iff.mpr ⟨h₁, hnf₁⟩)
    (Relation.hasNormalForm_iff.mpr ⟨h₂, hnf₂⟩)

/-- Explicit 44-step `Relation.NStep` execution trace of the anchored rewrite system computing
`A(2, 3) = 9`, reducing `[3, 2]` to `[9]`. -/
theorem ackStep_nStep_three_two_eq_nine :
    Relation.NStep AckStep 44 [3, 2] [9] := by
  refine .head (.succSucc 2 1 []) ?_
  refine .head (.succSucc 1 1 [1]) ?_
  refine .head (.succSucc 0 1 [1, 1]) ?_
  refine .head (.succZero 1 [1, 1, 1]) ?_
  refine .head (.succSucc 0 0 [1, 1, 1]) ?_
  refine .head (.succZero 0 [0, 1, 1, 1]) ?_
  refine .head (.zero 1 [0, 1, 1, 1]) ?_
  refine .head (.zero 2 [1, 1, 1]) ?_
  refine .head (.succSucc 2 0 [1, 1]) ?_
  refine .head (.succSucc 1 0 [0, 1, 1]) ?_
  refine .head (.succSucc 0 0 [0, 0, 1, 1]) ?_
  refine .head (.succZero 0 [0, 0, 0, 1, 1]) ?_
  refine .head (.zero 1 [0, 0, 0, 1, 1]) ?_
  refine .head (.zero 2 [0, 0, 1, 1]) ?_
  refine .head (.zero 3 [0, 1, 1]) ?_
  refine .head (.zero 4 [1, 1]) ?_
  refine .head (.succSucc 4 0 [1]) ?_
  refine .head (.succSucc 3 0 [0, 1]) ?_
  refine .head (.succSucc 2 0 [0, 0, 1]) ?_
  refine .head (.succSucc 1 0 [0, 0, 0, 1]) ?_
  refine .head (.succSucc 0 0 [0, 0, 0, 0, 1]) ?_
  refine .head (.succZero 0 [0, 0, 0, 0, 0, 1]) ?_
  refine .head (.zero 1 [0, 0, 0, 0, 0, 1]) ?_
  refine .head (.zero 2 [0, 0, 0, 0, 1]) ?_
  refine .head (.zero 3 [0, 0, 0, 1]) ?_
  refine .head (.zero 4 [0, 0, 1]) ?_
  refine .head (.zero 5 [0, 1]) ?_
  refine .head (.zero 6 [1]) ?_
  refine .head (.succSucc 6 0 []) ?_
  refine .head (.succSucc 5 0 [0]) ?_
  refine .head (.succSucc 4 0 [0, 0]) ?_
  refine .head (.succSucc 3 0 [0, 0, 0]) ?_
  refine .head (.succSucc 2 0 [0, 0, 0, 0]) ?_
  refine .head (.succSucc 1 0 [0, 0, 0, 0, 0]) ?_
  refine .head (.succSucc 0 0 [0, 0, 0, 0, 0, 0]) ?_
  refine .head (.succZero 0 [0, 0, 0, 0, 0, 0, 0]) ?_
  refine .head (.zero 1 [0, 0, 0, 0, 0, 0, 0]) ?_
  refine .head (.zero 2 [0, 0, 0, 0, 0, 0]) ?_
  refine .head (.zero 3 [0, 0, 0, 0, 0]) ?_
  refine .head (.zero 4 [0, 0, 0, 0]) ?_
  refine .head (.zero 5 [0, 0, 0]) ?_
  refine .head (.zero 6 [0, 0]) ?_
  refine .head (.zero 7 [0]) ?_
  exact .head (.zero 8 []) (.refl [9])

/-- Multi-step reduction `Relation.ReflTransGen AckStep [3, 2] [9]` obtained from the 44-step
trace. -/
theorem ackStep_reflTransGen_three_two_eq_nine :
    Relation.ReflTransGen AckStep [3, 2] [9] :=
  ackStep_nStep_three_two_eq_nine.to_reflTransGen

/-- The anchored rewrite system reduces `[3, 2]` to `[ack 2 3]`. -/
theorem ackStep_reflTransGen_three_two :
    Relation.ReflTransGen AckStep [3, 2] [ack 2 3] := by
  simpa using ackStep_reflTransGen_three_two_eq_nine

end AnchoredRewriteSystem

section ExplicitAnchorEquivalence

/-- A list of `.nat` symbols containing no `.anchor` cannot take an `AckBoxStep`. -/
private theorem not_ackBoxStep_map_nat : ∀ (L : List ℕ) (S' : List AckSymbol),
    ¬ AckBoxStep (L.map .nat) S'
  | [], _, h => by cases h
  | _ :: xs, _, h => by
    cases h with
    | cons _ htail => exact not_ackBoxStep_map_nat xs _ htail

private theorem map_nat_eq_cons_cons {L : List ℕ} {a b : ℕ} {tail : List AckSymbol}
    (h : L.map .nat = .nat a :: .nat b :: tail) :
    ∃ rest, L = a :: b :: rest ∧ tail = rest.map .nat := by
  match L with
  | [] | [_] => simp at h
  | x :: y :: rest =>
    simp only [List.map_cons, List.cons.injEq, AckSymbol.nat.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨rest, rfl, rfl⟩

/-- Interior rewriting with the explicit anchor symbol $\Box$ (`AckBoxStep`) on an encoded list
`encodeAckList L` is equivalent to head-only `AckStep` on `L`. -/
theorem ackBoxStep_encodeList_iff (L : List ℕ) (S' : List AckSymbol) :
    AckBoxStep (encodeAckList L) S' ↔ ∃ L', AckStep L L' ∧ S' = encodeAckList L' := by
  constructor
  · intro h
    generalize hE : encodeAckList L = E at h
    cases h with
    | zero n tail =>
      simp only [encodeAckList, List.cons.injEq, true_and] at hE
      rcases map_nat_eq_cons_cons hE with ⟨rest, rfl, rfl⟩
      exact ⟨(n + 1) :: rest, .zero n rest, rfl⟩
    | succZero m tail =>
      simp only [encodeAckList, List.cons.injEq, true_and] at hE
      rcases map_nat_eq_cons_cons hE with ⟨rest, rfl, rfl⟩
      exact ⟨1 :: m :: rest, .succZero m rest, rfl⟩
    | succSucc n m tail =>
      simp only [encodeAckList, List.cons.injEq, true_and] at hE
      rcases map_nat_eq_cons_cons hE with ⟨rest, rfl, rfl⟩
      exact ⟨n :: (m + 1) :: m :: rest, .succSucc n m rest, rfl⟩
    | cons _ htail =>
      simp only [encodeAckList, List.cons.injEq] at hE
      rcases hE with ⟨_, rfl⟩
      exact (not_ackBoxStep_map_nat L _ htail).elim
  · rintro ⟨L', hstep, rfl⟩
    cases hstep with
    | zero n rest => exact .zero n (rest.map .nat)
    | succZero m rest => exact .succZero m (rest.map .nat)
    | succSucc n m rest => exact .succSucc n m (rest.map .nat)

/-- Multi-step interior rewriting with the explicit anchor symbol $\Box$ (`AckBoxStep`) on
`encodeAckList L` coincides with multi-step head-only `AckStep` on `L`. -/
theorem ackBoxStep_reflTransGen_encodeList_iff (L : List ℕ) (S' : List AckSymbol) :
    Relation.ReflTransGen AckBoxStep (encodeAckList L) S' ↔
      ∃ L', Relation.ReflTransGen AckStep L L' ∧ S' = encodeAckList L' := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨L, .refl, rfl⟩
    | tail _ hbc ih =>
      rcases ih with ⟨L₁, hL₁, rfl⟩
      rcases (ackBoxStep_encodeList_iff L₁ _).mp hbc with ⟨L₂, hstep, rfl⟩
      exact ⟨L₂, hL₁.tail hstep, rfl⟩
  · rintro ⟨L', hL', rfl⟩
    induction hL' with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact ih.tail ((ackBoxStep_encodeList_iff _ _).mpr ⟨_, hstep, rfl⟩)

end ExplicitAnchorEquivalence

section UnanchoredRewriteSystem

/-- The empty list has no outgoing `AckStepUnanchored` reductions. -/
@[simp]
theorem ackStepUnanchored_nil_left (L : List ℕ) : ¬ AckStepUnanchored [] L := by
  intro h
  cases h with
  | head hstep => exact ackStep_nil_left L hstep

/-- A singleton list has no outgoing `AckStepUnanchored` reductions. -/
@[simp]
theorem ackStepUnanchored_singleton_left (m : ℕ) (L : List ℕ) : ¬ AckStepUnanchored [m] L := by
  intro h
  cases h with
  | head hstep => exact ackStep_singleton_left m L hstep
  | cons _ htail => exact ackStepUnanchored_nil_left _ htail

private theorem AckStep.append_right {L₁ L₂ : List ℕ} (h : AckStep L₁ L₂) (q : List ℕ) :
    AckStep (L₁ ++ q) (L₂ ++ q) := by
  cases h with
  | zero n L => exact .zero n (L ++ q)
  | succZero m L => exact .succZero m (L ++ q)
  | succSucc n m L => exact .succSucc n m (L ++ q)

private theorem AckStepUnanchored.append_left (p : List ℕ) {L₁ L₂ : List ℕ}
    (h : AckStepUnanchored L₁ L₂) : AckStepUnanchored (p ++ L₁) (p ++ L₂) := by
  induction p with
  | nil => exact h
  | cons x _ ih => exact .cons x ih

/-- Unanchored reduction `AckStepUnanchored u v` holds if and only if `u = p ++ L₁ ++ q` and
`v = p ++ L₂ ++ q` for some context `(p, q)` and head-only step `AckStep L₁ L₂`. -/
theorem ackStepUnanchored_iff_append (u v : List ℕ) :
    AckStepUnanchored u v ↔
      ∃ p L₁ L₂ q, u = p ++ L₁ ++ q ∧ v = p ++ L₂ ++ q ∧ AckStep L₁ L₂ := by
  constructor
  · intro h
    induction h with
    | head hstep => exact ⟨[], _, _, [], by simp, by simp, hstep⟩
    | cons x _ ih =>
      rcases ih with ⟨p, L₁, L₂, q, rfl, rfl, hstep⟩
      exact ⟨x :: p, L₁, L₂, q, rfl, rfl, hstep⟩
  · rintro ⟨p, L₁, L₂, q, rfl, rfl, hstep⟩
    simpa only [List.append_assoc] using
      AckStepUnanchored.append_left p (.head (AckStep.append_right hstep q))

private theorem ackStepUnanchored_step1 : AckStepUnanchored [1, 1] [0, 1, 0] :=
  .head (.succSucc 0 0 [])

private theorem ackStepUnanchored_step2 : AckStepUnanchored [0, 1, 0] [0, 2] :=
  .cons 0 (.head (.zero 1 []))

private theorem ackStepUnanchored_step3 : AckStepUnanchored [0, 2] [1, 1] :=
  .head (.succZero 1 [])

/-- Without head anchoring, the rewrite system admits the 3-step cycle
`[1, 1] → [0, 1, 0] → [0, 2] → [1, 1]`. -/
theorem ackStepUnanchored_cycle : Relation.TransGen AckStepUnanchored [1, 1] [1, 1] :=
  .head ackStepUnanchored_step1 (.head ackStepUnanchored_step2 (.single ackStepUnanchored_step3))

/-- The unanchored rewrite system admits an infinite reduction sequence starting from `[1, 1]`. -/
theorem exists_infinite_ackStepUnanchored :
    ∃ f : ℕ → List ℕ, ∀ k, AckStepUnanchored (f k) (f (k + 1)) := by
  refine ⟨fun k ↦ match k % 3 with
    | 0 => [1, 1]
    | 1 => [0, 1, 0]
    | _ => [0, 2], fun k ↦ ?_⟩
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have h' : (k + 1) % 3 = 1 := by omega
    simp only [h, h']
    exact ackStepUnanchored_step1
  · have h' : (k + 1) % 3 = 2 := by omega
    simp only [h, h']
    exact ackStepUnanchored_step2
  · have h' : (k + 1) % 3 = 0 := by omega
    simp only [h, h']
    exact ackStepUnanchored_step3

/-- The inverse of the unanchored rewrite relation is not well-founded, i.e. the unanchored
rewrite system is non-terminating. -/
theorem not_wellFounded_flip_ackStepUnanchored :
    ¬ WellFounded (fun a b ↦ AckStepUnanchored b a) := by
  intro hwf
  have hno : ∀ L, Acc (fun a b ↦ AckStepUnanchored b a) L →
      L ≠ [1, 1] ∧ L ≠ [0, 1, 0] ∧ L ≠ [0, 2] := by
    intro L hacc
    induction hacc with
    | intro L _ ih =>
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        exact (ih [0, 1, 0] ackStepUnanchored_step1).2.1 rfl
      · rintro rfl
        exact (ih [0, 2] ackStepUnanchored_step2).2.2 rfl
      · rintro rfl
        exact (ih [1, 1] ackStepUnanchored_step3).1 rfl
  exact (hno [1, 1] (hwf.apply [1, 1])).1 rfl

/-- The unanchored rewrite system is not terminating
(`¬ Relation.IsTerminating AckStepUnanchored`). -/
theorem not_isTerminating_ackStepUnanchored : ¬ Relation.IsTerminating AckStepUnanchored := by
  rw [Relation.isTerminating_iff]
  exact not_wellFounded_flip_ackStepUnanchored

end UnanchoredRewriteSystem

end Papers.arxiv_2104_11157
