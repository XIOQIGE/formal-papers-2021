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
# Iterative Ackermann Function: Domain Termination and Equivalence

Formalization of Sections 4–5 (together with the multi-step rewrite specification from Section 3)
of Lawrence C. Paulson, *Ackermann's Function in Iterative Form: A Proof Assistant Experiment*
(`Ack.tex`, `arXiv:2104.11157`), using standard Lean axioms.

Following Paulson's domain-based termination method:

1. We derive the recursion-shaped induction principle `ack_induct` for Mathlib's two-argument
   Ackermann function `ack`, and establish the equivalences `ackloopDom_iff_acc`,
   `ackloopDom_iff_isNormalizingAt`, and `ackloopDom_iff_mem_wellFoundedPart` between the
   inductive termination domain `AckloopDom` and the canonical ARS termination notions
   `Acc (fun a b ↦ AckStep b a)`, `Relation.IsNormalizingAt AckStep`, and
   `Relation.wellFoundedPart (flip AckStep)`.
2. Using `ack_induct`, we prove `ackloopDom_longer`: if `ack m n :: L` lies in `AckloopDom`, then
   `n :: m :: L` lies in `AckloopDom`.
3. We establish `acklist_induct` for the auxiliary stack-folding function `acklist`, prove
   totality of `AckloopDom` both via strong induction on list length (`ackloopDom_of_length`) and
   via `acklist_induct` (`ackloopDom`), and deduce well-foundedness `wellFounded_flip_ackStep` and
   strong termination `ackStep_isTerminating`.
4. We define the iterative function `ackloop : List ℕ → ℕ` by well-founded recursion on
   `wellFounded_flip_ackStep`, derive all five unconditional recursion equations, characterize
   its inductive graph `AckloopGraph`, and derive its custom induction principle `ackloop_induct`.
5. We prove `ackloop_eq_acklist`, the main equivalence `ack_eq_ackloop`
   (`ack m n = ackloop [n, m]`), and the full correspondence between multi-step
   `AckStep` reductions, `ackloop`, and `ack` (`[n, m] →* [ack m n]`).

## Main declarations

- `Papers.arxiv_2104_11157.ack_induct`: recursion-shaped induction principle for `ack`.
- `Papers.arxiv_2104_11157.ackloopDom_iff_acc`,
  `Papers.arxiv_2104_11157.ackloopDom_iff_isNormalizingAt`,
  `Papers.arxiv_2104_11157.ackloopDom_iff_mem_wellFoundedPart`,
  `Papers.arxiv_2104_11157.ackloopDom_longer`, `Papers.arxiv_2104_11157.ackloopDom_of_length`,
  `Papers.arxiv_2104_11157.ackloopDom`, `Papers.arxiv_2104_11157.wellFounded_flip_ackStep`,
  `Papers.arxiv_2104_11157.ackStep_isTerminating`: domain characterization, domain-lifting
  lemma, totality, and strong termination of `AckStep`.
- `Papers.arxiv_2104_11157.acklist_induct`: recursion-shaped induction principle for `acklist`.
- `Papers.arxiv_2104_11157.ackloop`, `Papers.arxiv_2104_11157.ackloop_cons_zero`,
  `Papers.arxiv_2104_11157.ackloop_zero_cons_succ`,
  `Papers.arxiv_2104_11157.ackloop_succ_cons_succ`,
  `Papers.arxiv_2104_11157.ackloop_singleton`, `Papers.arxiv_2104_11157.ackloop_nil`,
  `Papers.arxiv_2104_11157.ackloop_induct`: iterative Ackermann function, unconditional
  defining equations, and recursion-shaped induction principle.
- `Papers.arxiv_2104_11157.AckloopGraph.dom`, `Papers.arxiv_2104_11157.AckloopGraph.unique`,
  `Papers.arxiv_2104_11157.ackloopGraph_iff`, `Papers.arxiv_2104_11157.ackloopGraph_unique`:
  domain soundness, direct structural right-uniqueness, and graph characterization of `ackloop`.
- `Papers.arxiv_2104_11157.ackloop_eq_acklist`, `Papers.arxiv_2104_11157.ack_eq_ackloop`,
  `Papers.arxiv_2104_11157.ackloop_three_two`: equivalence between `ackloop`, `acklist`, and
  `ack`, plus concrete evaluation check.
- `Papers.arxiv_2104_11157.ackloop_of_ackStep`,
  `Papers.arxiv_2104_11157.ackloop_of_reflTransGen`,
  `Papers.arxiv_2104_11157.ackStep_reflTransGen_ack`,
  `Papers.arxiv_2104_11157.ackStep_reflTransGen_pair`,
  `Papers.arxiv_2104_11157.ackStep_reflTransGen_ackloop`,
  `Papers.arxiv_2104_11157.ackStep_reflTransGen_singleton_iff`,
  `Papers.arxiv_2104_11157.ackStep_reflTransGen_pair_iff`: full equivalence between multi-step
  `AckStep` reductions, `ackloop`, and `ack`.

## Source correspondence

- `Ack.tex`, Section 3 (line 132, $[n, m] \longrightarrow^* [A(m, n)]$):
  `Papers.arxiv_2104_11157.ackStep_reflTransGen_pair`,
  `Papers.arxiv_2104_11157.ackStep_reflTransGen_pair_iff`.
- `Ack.tex`, Section 4 (lines 204–210, `function (domintros) ackloop`):
  `Papers.arxiv_2104_11157.ackloop`, `Papers.arxiv_2104_11157.AckloopGraph`.
- `Ack.tex`, Section 4 (lines 212–220, `ackloop_dom`):
  `Papers.arxiv_2104_11157.AckloopDom`, `Papers.arxiv_2104_11157.ackloopDom_iff_acc`,
  `Papers.arxiv_2104_11157.ackloopDom_iff_isNormalizingAt`,
  `Papers.arxiv_2104_11157.ackloopDom_iff_mem_wellFoundedPart`.
- `Ack.tex`, Section 4 (lines 242–247, `ack.induct`): `Papers.arxiv_2104_11157.ack_induct`.
- `Ack.tex`, Section 4 (lines 251–254, `lemma ackloop_dom_longer`):
  `Papers.arxiv_2104_11157.ackloopDom_longer`.
- `Ack.tex`, Section 5 (lines 281–282, length induction):
  `Papers.arxiv_2104_11157.ackloopDom_of_length`.
- `Ack.tex`, Section 5 (lines 286–290, `fun acklist`): `Papers.arxiv_2104_11157.acklist`,
  `Papers.arxiv_2104_11157.acklist_induct`.
- `Ack.tex`, Section 5 (lines 294–296, `lemma ackloop_dom`):
  `Papers.arxiv_2104_11157.ackloopDom`, `Papers.arxiv_2104_11157.wellFounded_flip_ackStep`.
- `Ack.tex`, Section 5 (lines 299–303, `termination ackloop`):
  `Papers.arxiv_2104_11157.ackStep_isTerminating`, `Papers.arxiv_2104_11157.ackloop_cons_zero`,
  `Papers.arxiv_2104_11157.ackloop_zero_cons_succ`,
  `Papers.arxiv_2104_11157.ackloop_succ_cons_succ`,
  `Papers.arxiv_2104_11157.ackloop_singleton`, `Papers.arxiv_2104_11157.ackloop_nil`.
- `Ack.tex`, Section 5 (lines 305–309, `ackloop.induct` and `lemma ackloop_acklist`):
  `Papers.arxiv_2104_11157.ackloop_induct`, `Papers.arxiv_2104_11157.ackloop_eq_acklist`.
- `Ack.tex`, Section 5 (lines 313–315, `theorem ack`):
  `Papers.arxiv_2104_11157.ack_eq_ackloop`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_11157

section DomainAndTermination

/-- Recursion-shaped induction principle for Mathlib's two-argument Ackermann function `ack`,
mirroring its three defining equations. -/
theorem ack_induct {P : ℕ → ℕ → Prop}
    (hzero : ∀ n, P 0 n)
    (hsucc_zero : ∀ m, P m 1 → P (m + 1) 0)
    (hsucc_succ : ∀ m n, P (m + 1) n → P m (ack (m + 1) n) → P (m + 1) (n + 1))
    (m n : ℕ) : P m n := by
  induction m generalizing n with
  | zero => exact hzero n
  | succ m ihm =>
    induction n with
    | zero => exact hsucc_zero m (ihm 1)
    | succ n ihn => exact hsucc_succ m n ihn (ihm (ack (m + 1) n))

/-- A list belongs to the inductive domain `AckloopDom` if and only if it is accessible under the
inverse of the anchored rewrite relation `AckStep`. -/
theorem ackloopDom_iff_acc (L : List ℕ) : AckloopDom L ↔ Acc (fun a b ↦ AckStep b a) L := by
  constructor
  · intro h
    induction h with
    | zero n L _ ih =>
      refine Acc.intro _ fun L' hstep ↦ ?_
      rw [ackStep_cons_zero_iff] at hstep
      exact hstep ▸ ih
    | succZero m L _ ih =>
      refine Acc.intro _ fun L' hstep ↦ ?_
      rw [ackStep_zero_cons_succ_iff] at hstep
      exact hstep ▸ ih
    | succSucc n m L _ ih =>
      refine Acc.intro _ fun L' hstep ↦ ?_
      rw [ackStep_succ_cons_succ_iff] at hstep
      exact hstep ▸ ih
    | singleton m =>
      refine Acc.intro _ fun L' hstep ↦ ?_
      exact (ackStep_singleton_left m L' hstep).elim
    | nil =>
      refine Acc.intro _ fun L' hstep ↦ ?_
      exact (ackStep_nil_left L' hstep).elim
  · intro hacc
    induction hacc with
    | intro L _ ih =>
      match L with
      | [] => exact .nil
      | [m] => exact .singleton m
      | n :: 0 :: L => exact .zero n L (ih _ (.zero n L))
      | 0 :: (m + 1) :: L => exact .succZero m L (ih _ (.succZero m L))
      | (n + 1) :: (m + 1) :: L => exact .succSucc n m L (ih _ (.succSucc n m L))

/-- A list belongs to `AckloopDom` if and only if `AckStep` is normalizing at `L`. -/
theorem ackloopDom_iff_isNormalizingAt (L : List ℕ) :
    AckloopDom L ↔ Relation.IsNormalizingAt AckStep L :=
  (ackloopDom_iff_acc L).trans Relation.isNormalizingAt_iff.symm

/-- A list belongs to `AckloopDom` if and only if it lies in the well-founded part of
`flip AckStep`. -/
theorem ackloopDom_iff_mem_wellFoundedPart (L : List ℕ) :
    AckloopDom L ↔ L ∈ Relation.wellFoundedPart (flip AckStep) :=
  (ackloopDom_iff_isNormalizingAt L).trans Relation.isNormalizingAt_iff_mem_wellFoundedPart

/-- Key domain-lifting lemma: if `ack m n :: L` lies in `AckloopDom`, then `n :: m :: L` lies in
`AckloopDom`. Proved via `ack_induct`. -/
theorem ackloopDom_longer (m n : ℕ) (L : List ℕ) (h : AckloopDom (ack m n :: L)) :
    AckloopDom (n :: m :: L) := by
  revert L
  refine ack_induct (P := fun m n ↦ ∀ L, AckloopDom (ack m n :: L) → AckloopDom (n :: m :: L))
    ?_ ?_ ?_ m n
  · intro n L h
    rw [ack_zero] at h
    exact .zero n L h
  · intro m ih L h
    rw [ack_succ_zero] at h
    exact .succZero m L (ih L h)
  · intro m n ih₁ ih₂ L h
    rw [ack_succ_succ] at h
    exact .succSucc n m L (ih₁ (m :: L) (ih₂ L h))

/-- Recursion-shaped induction principle for `acklist`. -/
theorem acklist_induct {P : List ℕ → Prop}
    (hcons : ∀ n m L, P (ack m n :: L) → P (n :: m :: L))
    (hsingleton : ∀ m, P [m])
    (hnil : P [])
    (L : List ℕ) : P L := by
  match L with
  | [] => exact hnil
  | [m] => exact hsingleton m
  | n :: m :: L => exact hcons n m L (acklist_induct hcons hsingleton hnil (ack m n :: L))
termination_by L.length

/-- Every list of natural numbers lies in `AckloopDom`, proved via strong induction on `L.length`
using `ackloopDom_longer`. -/
theorem ackloopDom_of_length (L : List ℕ) : AckloopDom L := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | ind k ih =>
    match L with
    | [] => exact .nil
    | [m] => exact .singleton m
    | n :: m :: L' =>
      refine ackloopDom_longer m n L' (ih (ack m n :: L').length ?_ (ack m n :: L') rfl)
      simp [← hlen]

/-- Every list of natural numbers lies in the inductive domain `AckloopDom`, proved via
`acklist_induct` and `ackloopDom_longer`. -/
theorem ackloopDom (L : List ℕ) : AckloopDom L :=
  acklist_induct (fun n m L h ↦ ackloopDom_longer m n L h) AckloopDom.singleton AckloopDom.nil L

/-- The inverse of the anchored rewrite relation `AckStep` is well-founded. -/
theorem wellFounded_flip_ackStep : WellFounded (fun a b ↦ AckStep b a) :=
  ⟨fun L ↦ (ackloopDom_iff_acc L).mp (ackloopDom L)⟩

/-- The anchored Ackermann rewrite relation `AckStep` is strongly terminating. -/
theorem ackStep_isTerminating : Relation.IsTerminating AckStep :=
  Relation.isTerminating_iff_forall_isNormalizingAt.mpr fun L ↦
    (ackloopDom_iff_isNormalizingAt L).mp (ackloopDom L)

end DomainAndTermination

section IterativeAckermann

/-- Iterative Ackermann function on stacks `List ℕ`, defined directly by well-founded recursion on
the terminating anchored rewrite relation `AckStep` via `wellFounded_flip_ackStep.fix`. -/
def ackloop (L : List ℕ) : ℕ :=
  wellFounded_flip_ackStep.fix
    (fun L rec ↦
      match L with
      | n :: 0 :: L' => rec ((n + 1) :: L') (.zero n L')
      | 0 :: (m + 1) :: L' => rec (1 :: m :: L') (.succZero m L')
      | (n + 1) :: (m + 1) :: L' => rec (n :: (m + 1) :: m :: L') (.succSucc n m L')
      | [m] => m
      | [] => 0)
    L

/-- Unconditional recursion equation of `ackloop` for `n :: 0 :: L`. -/
@[simp]
theorem ackloop_cons_zero (n : ℕ) (L : List ℕ) :
    ackloop (n :: 0 :: L) = ackloop ((n + 1) :: L) := by
  rw [ackloop, WellFounded.fix_eq]
  rfl

/-- Unconditional recursion equation of `ackloop` for `0 :: (m + 1) :: L`. -/
@[simp]
theorem ackloop_zero_cons_succ (m : ℕ) (L : List ℕ) :
    ackloop (0 :: (m + 1) :: L) = ackloop (1 :: m :: L) := by
  rw [ackloop, WellFounded.fix_eq]
  rfl

/-- Unconditional recursion equation of `ackloop` for `(n + 1) :: (m + 1) :: L`. -/
@[simp]
theorem ackloop_succ_cons_succ (n m : ℕ) (L : List ℕ) :
    ackloop ((n + 1) :: (m + 1) :: L) = ackloop (n :: (m + 1) :: m :: L) := by
  rw [ackloop, WellFounded.fix_eq]
  rfl

/-- Unconditional base equation of `ackloop` for a singleton list `[m]`. -/
@[simp]
theorem ackloop_singleton (m : ℕ) : ackloop [m] = m := by
  rw [ackloop, WellFounded.fix_eq]

/-- Unconditional base equation of `ackloop` for the empty list `[]`. -/
@[simp]
theorem ackloop_nil : ackloop [] = 0 := by
  rw [ackloop, WellFounded.fix_eq]

/-- Recursion-shaped induction principle for `ackloop`, covering its five defining cases. -/
theorem ackloop_induct {P : List ℕ → Prop}
    (hzero : ∀ n L, P ((n + 1) :: L) → P (n :: 0 :: L))
    (hsucc_zero : ∀ m L, P (1 :: m :: L) → P (0 :: (m + 1) :: L))
    (hsucc_succ : ∀ n m L, P (n :: (m + 1) :: m :: L) → P ((n + 1) :: (m + 1) :: L))
    (hsingleton : ∀ m, P [m])
    (hnil : P [])
    (L : List ℕ) : P L := by
  induction ackloopDom L with
  | zero n L _ ih => exact hzero n L ih
  | succZero m L _ ih => exact hsucc_zero m L ih
  | succSucc n m L _ ih => exact hsucc_succ n m L ih
  | singleton m => exact hsingleton m
  | nil => exact hnil

/-- Every pair `(L, y)` in the inductive graph `AckloopGraph` has `L ∈ AckloopDom`. -/
theorem AckloopGraph.dom {L : List ℕ} {y : ℕ} (h : AckloopGraph L y) : AckloopDom L := by
  induction h with
  | zero n L _ ih => exact .zero n L ih
  | succZero m L _ ih => exact .succZero m L ih
  | succSucc n m L _ ih => exact .succSucc n m L ih
  | singleton m => exact .singleton m
  | nil => exact .nil

/-- Direct structural right-uniqueness (functionality) of the inductive graph `AckloopGraph`. -/
theorem AckloopGraph.unique {L : List ℕ} {y₁ y₂ : ℕ}
    (h₁ : AckloopGraph L y₁) (h₂ : AckloopGraph L y₂) : y₁ = y₂ := by
  induction h₁ generalizing y₂ with
  | zero n L _ ih =>
    cases h₂ with
    | zero _ _ h₂' => exact ih h₂'
  | succZero m L _ ih =>
    cases h₂ with
    | succZero _ _ h₂' => exact ih h₂'
  | succSucc n m L _ ih =>
    cases h₂ with
    | succSucc _ _ _ h₂' => exact ih h₂'
  | singleton m =>
    cases h₂
    rfl
  | nil =>
    cases h₂
    rfl

/-- The inductive graph `AckloopGraph L y` holds if and only if `y = ackloop L`. -/
theorem ackloopGraph_iff (L : List ℕ) (y : ℕ) : AckloopGraph L y ↔ y = ackloop L := by
  constructor
  · intro h
    induction h with
    | zero n L _ ih => simpa using ih
    | succZero m L _ ih => simpa using ih
    | succSucc n m L _ ih => simpa using ih
    | singleton m => simp
    | nil => simp
  · rintro rfl
    refine ackloop_induct (P := fun L ↦ AckloopGraph L (ackloop L)) ?_ ?_ ?_ ?_ ?_ L
    · intro n L ih
      rw [ackloop_cons_zero]
      exact .zero n L ih
    · intro m L ih
      rw [ackloop_zero_cons_succ]
      exact .succZero m L ih
    · intro n m L ih
      rw [ackloop_succ_cons_succ]
      exact .succSucc n m L ih
    · intro m
      rw [ackloop_singleton]
      exact .singleton m
    · rw [ackloop_nil]
      exact .nil

/-- The inductive graph `AckloopGraph` is right-unique (functional). -/
theorem ackloopGraph_unique {L : List ℕ} {y₁ y₂ : ℕ}
    (h₁ : AckloopGraph L y₁) (h₂ : AckloopGraph L y₂) : y₁ = y₂ :=
  h₁.unique h₂

/-- Equivalence between the iterative function `ackloop` and the recursive list-folding function
`acklist`, proved via `ackloop_induct`. -/
theorem ackloop_eq_acklist (L : List ℕ) : ackloop L = acklist L := by
  refine ackloop_induct (P := fun L ↦ ackloop L = acklist L) ?_ ?_ ?_ ?_ ?_ L
  · intro n L ih
    simp [ih]
  · intro m L ih
    simp [ih]
  · intro n m L ih
    simp [ih]
  · intro m
    simp
  · simp

/-- Main equivalence theorem: the two-argument recursive Ackermann function agrees with the
iterative stack algorithm `ackloop` on the two-element list `[n, m]`. -/
theorem ack_eq_ackloop (m n : ℕ) : ack m n = ackloop [n, m] := by
  rw [ackloop_eq_acklist]
  simp

/-- Concrete evaluation check for `ackloop` on `[3, 2]`, matching `A(2, 3) = 9`. -/
theorem ackloop_three_two : ackloop [3, 2] = 9 := by
  rw [← ack_eq_ackloop]
  simp

end IterativeAckermann

section RewriteCorrespondence

/-- One step of `AckStep` preserves the value of `ackloop`. -/
theorem ackloop_of_ackStep {L L' : List ℕ} (h : AckStep L L') : ackloop L = ackloop L' := by
  cases h with
  | zero n L => exact ackloop_cons_zero n L
  | succZero m L => exact ackloop_zero_cons_succ m L
  | succSucc n m L => exact ackloop_succ_cons_succ n m L

/-- Multi-step `AckStep` reduction preserves the value of `ackloop`. -/
theorem ackloop_of_reflTransGen {L L' : List ℕ}
    (h : Relation.ReflTransGen AckStep L L') : ackloop L = ackloop L' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (ackloop_of_ackStep hstep)

/-- General stack reduction theorem: `n :: m :: L` reduces under `AckStep` in finitely many steps
to `ack m n :: L`. -/
theorem ackStep_reflTransGen_ack (m n : ℕ) (L : List ℕ) :
    Relation.ReflTransGen AckStep (n :: m :: L) (ack m n :: L) := by
  revert L
  refine ack_induct
    (P := fun m n ↦ ∀ L, Relation.ReflTransGen AckStep (n :: m :: L) (ack m n :: L))
    ?_ ?_ ?_ m n
  · intro n L
    rw [ack_zero]
    exact .single (.zero n L)
  · intro m ih L
    rw [ack_succ_zero]
    exact .head (.succZero m L) (ih L)
  · intro m n ih₁ ih₂ L
    rw [ack_succ_succ]
    exact .head (.succSucc n m L) ((ih₁ (m :: L)).trans (ih₂ L))

/-- Multi-step reduction specification for Ackermann's function: `[n, m] →* [ack m n]`. -/
theorem ackStep_reflTransGen_pair (m n : ℕ) :
    Relation.ReflTransGen AckStep [n, m] [ack m n] :=
  ackStep_reflTransGen_ack m n []

/-- Every nonempty list `L` reduces under `AckStep` to the singleton list `[ackloop L]`. -/
theorem ackStep_reflTransGen_ackloop (L : List ℕ) (hL : L ≠ []) :
    Relation.ReflTransGen AckStep L [ackloop L] := by
  revert hL
  refine ackloop_induct (P := fun L ↦ L ≠ [] → Relation.ReflTransGen AckStep L [ackloop L])
    ?_ ?_ ?_ ?_ ?_ L
  · intro n L ih _
    rw [ackloop_cons_zero]
    exact .head (.zero n L) (ih (List.cons_ne_nil _ _))
  · intro m L ih _
    rw [ackloop_zero_cons_succ]
    exact .head (.succZero m L) (ih (List.cons_ne_nil _ _))
  · intro n m L ih _
    rw [ackloop_succ_cons_succ]
    exact .head (.succSucc n m L) (ih (List.cons_ne_nil _ _))
  · intro m _
    rw [ackloop_singleton]
  · intro h
    exact (h rfl).elim

/-- A nonempty list `L` reduces under `AckStep` to the singleton `[k]` if and only if
`k = ackloop L`. -/
theorem ackStep_reflTransGen_singleton_iff (L : List ℕ) (hL : L ≠ []) (k : ℕ) :
    Relation.ReflTransGen AckStep L [k] ↔ k = ackloop L := by
  constructor
  · intro h
    have hval := ackloop_of_reflTransGen h
    rw [ackloop_singleton] at hval
    exact hval.symm
  · rintro rfl
    exact ackStep_reflTransGen_ackloop L hL

/-- The two-element list `[n, m]` reduces under `AckStep` to the singleton `[k]` if and only if
`k = ack m n`. -/
theorem ackStep_reflTransGen_pair_iff (m n k : ℕ) :
    Relation.ReflTransGen AckStep [n, m] [k] ↔ k = ack m n := by
  rw [ackStep_reflTransGen_singleton_iff [n, m] (List.cons_ne_nil _ _) k, ack_eq_ackloop]

end RewriteCorrespondence

end Papers.arxiv_2104_11157
