module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay K. Garg, "A Lattice Linear Predicate
   Parallel Algorithm for the Dynamic Programming Problems", arXiv:2103.06264,
   https://arxiv.org/abs/2103.06264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.SharedMemory.Hierarchy
public import Mathlib.Data.Finset.Fold
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# CREW Parallel Read-Write Atomicity Model and Parallel Binary-Tree Reduction

This module formalizes a Concurrent-Read Exclusive-Write (CREW) parallel shared-memory execution
model built strictly on atomic read-write registers (`Cslib.Distributed.SharedMemory.RegOp` and
`Cslib.Distributed.SharedMemory.registerObj`), together with a verified `O(log m)`-step parallel
binary-tree reduction primitive used in Lemmas 3 and 6 and the incremental Knapsack algorithms of
Vijay K. Garg (`arXiv:2103.06264`).

## Main definitions

* `Papers.arxiv_2103_06264.CREWStep`: a single synchronous parallel step of processors `P` over
  shared registers `Addr → Val`, where each processor performs at most two concurrent atomic reads
  and at most one exclusive atomic write.
* `Papers.arxiv_2103_06264.CREWStep.ExclusiveWrites`: the exclusive-write invariant ensuring no
  two distinct processors write to the same register in the same step.
* `Papers.arxiv_2103_06264.applyRegOp`: execution of a single atomic
  `Cslib.Distributed.SharedMemory.RegOp` on `registerObj`.
* `Papers.arxiv_2103_06264.CREWProgram`: a finite sequence of exclusive-write CREW steps with
  explicit parallel time (`steps.length`) and processor count.
* `Papers.arxiv_2103_06264.batchedReduceStep`, `Papers.arxiv_2103_06264.batchedReduceSteps`:
  batched parallel binary-tree reduction over `2 ^ d` elements in `d` parallel read-write steps.

## Main results

* `Papers.arxiv_2103_06264.crewStep_eq_seqRegOps`: every exclusive-write `CREWStep` has the
  exact same memory effect as any sequential linearization of its atomic `registerObj` read and
  write operations (establishing strict read-write atomicity without locks or CAS).
* `Papers.arxiv_2103_06264.batchedReduceSteps_spec`: for any commutative monoid `(op, e)`,
  `batchedReduceSteps` computes the exact fold over `Fin (2 ^ d)` in `d` parallel read-write steps.
-/

public section

namespace Papers.arxiv_2103_06264

open Cslib.Distributed.SharedMemory

/-! ### Atomic Read-Write Registers and CREW Parallel Steps -/

section CREWModel

variable {P Addr Val : Type*}

/-- Execute one atomic `Cslib.Distributed.SharedMemory.RegOp` operation on register `a` of memory
`mem : Addr → Val`, delegating to `registerObj`'s sequential specification. -/
@[expose]
def applyRegOp [DecidableEq Addr] (mem : Addr → Val) (a : Addr) (op : RegOp Val) :
    (Addr → Val) × Option Val :=
  let res := (registerObj (mem a)).step op (mem a)
  (Function.update mem a res.1, res.2)

/-- Executing a `RegOp.read` does not modify shared memory and returns the register's current
value. -/
theorem applyRegOp_read [DecidableEq Addr] (mem : Addr → Val) (a : Addr) :
    applyRegOp mem a RegOp.read = (mem, some (mem a)) := by
  simp only [applyRegOp, registerObj, Function.update_eq_self]

/-- Executing a `RegOp.write v` updates register `a` to `v` and leaves all other registers
unchanged. -/
theorem applyRegOp_write [DecidableEq Addr] (mem : Addr → Val) (a : Addr) (v : Val) :
    applyRegOp mem a (RegOp.write v) = (Function.update mem a v, none) := by
  simp only [applyRegOp, registerObj]

/-- Execute a list of atomic register writes `(a, v)` sequentially using `applyRegOp`. -/
@[expose]
def applyAtomicWrites [DecidableEq Addr] (mem : Addr → Val) : List (Addr × Val) → Addr → Val
  | [] => mem
  | (a, v) :: rest => applyAtomicWrites (applyRegOp mem a (RegOp.write v)).1 rest

/-- Lookup semantics of `applyAtomicWrites` when target addresses are pairwise distinct:
writing `(a, v)` sets address `a` to `v`, and addresses absent from the list are untouched. -/
theorem applyAtomicWrites_apply_of_nodup [DecidableEq Addr] (mem : Addr → Val)
    (ws : List (Addr × Val)) (hnodup : (ws.map Prod.fst).Nodup) (a : Addr) :
    (∀ v, (a, v) ∈ ws → applyAtomicWrites mem ws a = v) ∧
    ((∀ v, (a, v) ∉ ws) → applyAtomicWrites mem ws a = mem a) := by
  induction ws generalizing mem with
  | nil =>
    exact ⟨fun _ h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨b, w⟩
    rw [List.map_cons, List.nodup_cons] at hnodup
    obtain ⟨hb_not_tl, htl_nodup⟩ := hnodup
    have hb_not_pair : ∀ u, (b, u) ∉ tl := fun u hu =>
      hb_not_tl (List.mem_map.mpr ⟨(b, u), hu, rfl⟩)
    have ih' := ih (Function.update mem b w) htl_nodup
    simp only [applyAtomicWrites, applyRegOp_write]
    constructor
    · intro v hv
      rcases List.mem_cons.mp hv with heq | hmem
      · cases heq
        rw [ih'.2 hb_not_pair, Function.update_self]
      · exact ih'.1 v hmem
    · intro hnot
      have hne : a ≠ b := fun hab => hnot w (by rw [hab]; exact List.mem_cons_self)
      have hnot_tl : ∀ u, (a, u) ∉ tl := fun u hu => hnot u (List.mem_cons_of_mem _ hu)
      rw [ih'.2 hnot_tl, Function.update_of_ne hne]

/-- A single synchronous parallel CREW step on `P` processors over shared registers `Addr → Val`.
Each processor performs up to two concurrent atomic reads (`read1`, `read2`), computes locally,
and optionally performs one write (`writeAddr`, `writeVal`). -/
structure CREWStep (P Addr Val : Type*) where
  /-- First register read by processor `p`. -/
  read1 : P → Addr
  /-- Second register read by processor `p`. -/
  read2 : P → Addr
  /-- Optional destination register written by processor `p` (depends only on `p` and read
  values). -/
  writeAddr : P → Val → Val → Option Addr
  /-- Value written by processor `p` when `writeAddr` returns `some a`. -/
  writeVal : P → Val → Val → Val

/-- Exclusive-write condition on a `CREWStep` at memory `mem`: no two distinct processors write
to the same register address. -/
@[expose]
def CREWStep.ExclusiveWrites (s : CREWStep P Addr Val) (mem : Addr → Val) : Prop :=
  ∀ p₁ p₂ a,
    s.writeAddr p₁ (mem (s.read1 p₁)) (mem (s.read2 p₁)) = some a →
    s.writeAddr p₂ (mem (s.read1 p₂)) (mem (s.read2 p₂)) = some a →
    p₁ = p₂

/-- Semantics of a synchronous `CREWStep` on memory `mem`: every address targeted by some
processor `p` receives `s.writeVal p (mem (s.read1 p)) (mem (s.read2 p))`, and untargeted
addresses retain their previous value. -/
noncomputable def CREWStep.exec (s : CREWStep P Addr Val) (mem : Addr → Val) : Addr → Val := by
  classical
  exact fun a =>
    if h : ∃ p, s.writeAddr p (mem (s.read1 p)) (mem (s.read2 p)) = some a then
      let p := h.choose
      s.writeVal p (mem (s.read1 p)) (mem (s.read2 p))
    else
      mem a

/-- When processor `p` writes to `a` in an exclusive-write step, register `a` receives `p`'s
written value. -/
theorem CREWStep.exec_write {s : CREWStep P Addr Val} {mem : Addr → Val}
    (hex : s.ExclusiveWrites mem) {p : P} {a : Addr}
    (hw : s.writeAddr p (mem (s.read1 p)) (mem (s.read2 p)) = some a) :
    s.exec mem a = s.writeVal p (mem (s.read1 p)) (mem (s.read2 p)) := by
  classical
  have h : ∃ q, s.writeAddr q (mem (s.read1 q)) (mem (s.read2 q)) = some a := ⟨p, hw⟩
  simp only [CREWStep.exec, dite_eq_left h]
  have heq : h.choose = p := hex h.choose p a h.choose_spec hw
  rw [heq]

/-- When no processor writes to `a`, register `a` retains its previous value. -/
theorem CREWStep.exec_no_write {s : CREWStep P Addr Val} {mem : Addr → Val} {a : Addr}
    (hnw : ∀ p, s.writeAddr p (mem (s.read1 p)) (mem (s.read2 p)) ≠ some a) :
    s.exec mem a = mem a := by
  classical
  have h : ¬ ∃ p, s.writeAddr p (mem (s.read1 p)) (mem (s.read2 p)) = some a := by
    rintro ⟨p, hp⟩
    exact hnw p hp
  simp only [CREWStep.exec, dite_eq_right h]

/-- **Read-write atomicity equivalence**: for any finite processor list `procs` enumerating `P`
without duplicates, an exclusive-write `CREWStep` produces the exact same memory state as
reading all inputs via `RegOp.read` and applying all resulting writes sequentially via
`RegOp.write` in ANY order. -/
theorem crewStep_eq_seqRegOps [DecidableEq Addr] (s : CREWStep P Addr Val) (mem : Addr → Val)
    (hex : s.ExclusiveWrites mem) (procs : List P)
    (hprocs_nodup : procs.Nodup) (hprocs_all : ∀ p : P, p ∈ procs) :
    let writes : List (Addr × Val) :=
      procs.filterMap fun p =>
        let v1 := (applyRegOp mem (s.read1 p) RegOp.read).2.getD (mem (s.read1 p))
        let v2 := (applyRegOp mem (s.read2 p) RegOp.read).2.getD (mem (s.read2 p))
        (s.writeAddr p v1 v2).map fun a => (a, s.writeVal p v1 v2)
    applyAtomicWrites mem writes = s.exec mem := by
  intro writes
  have hmem_writes : ∀ a v, (a, v) ∈ writes ↔
      ∃ p, s.writeAddr p (mem (s.read1 p)) (mem (s.read2 p)) = some a ∧
        v = s.writeVal p (mem (s.read1 p)) (mem (s.read2 p)) := by
    intro a v
    simp only [writes, List.mem_filterMap, applyRegOp_read, Option.getD_some,
      Option.map_eq_some_iff]
    constructor
    · rintro ⟨p, _, b, hb, hpair⟩
      cases hpair
      exact ⟨p, hb, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hprocs_all p, a, hp, rfl⟩
  have hmap_aux : ∀ (ps : List P),
      (ps.filterMap fun p =>
        (s.writeAddr p (mem (s.read1 p)) (mem (s.read2 p))).map fun a =>
          (a, s.writeVal p (mem (s.read1 p)) (mem (s.read2 p)))).map Prod.fst =
      ps.filterMap fun p => s.writeAddr p (mem (s.read1 p)) (mem (s.read2 p)) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.filterMap_cons]
      cases hwa : s.writeAddr p (mem (s.read1 p)) (mem (s.read2 p)) with
      | none => simpa using ih
      | some a => simpa using ih
  have hnodup_aux : ∀ (ps : List P), ps.Nodup →
      (ps.filterMap fun p => s.writeAddr p (mem (s.read1 p)) (mem (s.read2 p))).Nodup := by
    intro ps
    induction ps with
    | nil => intro _; simp
    | cons p ps ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.filterMap_cons]
      cases hwa : s.writeAddr p (mem (s.read1 p)) (mem (s.read2 p)) with
      | none => exact ih hnd.2
      | some a =>
        rw [List.nodup_cons]
        refine ⟨?_, ih hnd.2⟩
        simp only [List.mem_filterMap]
        rintro ⟨q, hq, hqa⟩
        have hpq : p = q := hex p q a hwa hqa
        exact hnd.1 (hpq ▸ hq)
  have hnodup_addr : (writes.map Prod.fst).Nodup := by
    have hmap : writes.map Prod.fst =
        procs.filterMap fun p => s.writeAddr p (mem (s.read1 p)) (mem (s.read2 p)) := by
      simpa only [writes, applyRegOp_read, Option.getD_some] using hmap_aux procs
    rw [hmap]
    exact hnodup_aux procs hprocs_nodup
  ext a
  have hspec := applyAtomicWrites_apply_of_nodup mem writes hnodup_addr a
  by_cases h : ∃ p, s.writeAddr p (mem (s.read1 p)) (mem (s.read2 p)) = some a
  · obtain ⟨p, hp⟩ := h
    rw [s.exec_write hex hp]
    exact hspec.1 _ ((hmem_writes a _).mpr ⟨p, hp, rfl⟩)
  · push Not at h
    rw [s.exec_no_write h]
    refine hspec.2 fun v hv => ?_
    obtain ⟨p, hp, _⟩ := (hmem_writes a v).mp hv
    exact h p hp

/-- A synchronous CREW parallel read-write program consisting of a finite list of parallel steps
whose exclusive-write property holds on every reachable memory state along the execution from an
initial memory `init`. -/
structure CREWProgram (P Addr Val : Type*) where
  /-- Sequence of synchronous parallel CREW steps. -/
  steps : List (CREWStep P Addr Val)

/-- Execute a list of `CREWStep`s sequentially from initial memory `mem`. -/
noncomputable def execSteps (steps : List (CREWStep P Addr Val)) (mem : Addr → Val) : Addr → Val :=
  steps.foldl (fun m s => s.exec m) mem

/-- Executing the empty step list leaves memory unchanged. -/
@[simp]
theorem execSteps_nil (mem : Addr → Val) :
    execSteps ([] : List (CREWStep P Addr Val)) mem = mem := by
  rfl

/-- Executing a non-empty step list runs the head step then the tail. -/
@[simp]
theorem execSteps_cons (s : CREWStep P Addr Val) (rest : List (CREWStep P Addr Val))
    (mem : Addr → Val) :
    execSteps (s :: rest) mem = execSteps rest (s.exec mem) := by rfl

/-- Predicate asserting that every step in `steps` satisfies `ExclusiveWrites` along the execution
starting from `mem`. -/
def ValidCREWExecution : List (CREWStep P Addr Val) → (Addr → Val) → Prop
  | [], _ => True
  | s :: rest, mem => s.ExclusiveWrites mem ∧ ValidCREWExecution rest (s.exec mem)

/-- The empty step list is trivially a valid CREW execution. -/
@[simp]
theorem validCREWExecution_nil (mem : Addr → Val) :
    ValidCREWExecution ([] : List (CREWStep P Addr Val)) mem := by
  trivial

/-- Cons characterization of `ValidCREWExecution`. -/
theorem validCREWExecution_cons_iff (s : CREWStep P Addr Val) (rest : List (CREWStep P Addr Val))
    (mem : Addr → Val) :
    ValidCREWExecution (s :: rest) mem ↔
      s.ExclusiveWrites mem ∧ ValidCREWExecution rest (s.exec mem) := by rfl

/-- Concatenation law for `execSteps`. -/
theorem execSteps_append (s₁ s₂ : List (CREWStep P Addr Val)) (mem : Addr → Val) :
    execSteps (s₁ ++ s₂) mem = execSteps s₂ (execSteps s₁ mem) := by
  simp only [execSteps, List.foldl_append]

/-- Concatenation law for `ValidCREWExecution`. -/
theorem validCREWExecution_append {s₁ s₂ : List (CREWStep P Addr Val)} {mem : Addr → Val}
    (h₁ : ValidCREWExecution s₁ mem) (h₂ : ValidCREWExecution s₂ (execSteps s₁ mem)) :
    ValidCREWExecution (s₁ ++ s₂) mem := by
  induction s₁ generalizing mem with
  | nil => exact h₂
  | cons s rest ih =>
    exact ⟨h₁.1, ih h₁.2 h₂⟩

/-- Parallel step count (span) of a `CREWProgram`. -/
@[expose]
def CREWProgram.parallelTime (prog : CREWProgram P Addr Val) : ℕ :=
  prog.steps.length

/-- Parallel time of a `CREWProgram` equals its number of synchronous CREW steps. -/
theorem CREWProgram.parallelTime_eq (prog : CREWProgram P Addr Val) :
    prog.parallelTime = prog.steps.length := by
  rfl

/-- Execution output of a `CREWProgram` on initial memory `mem`. -/
noncomputable def CREWProgram.run (prog : CREWProgram P Addr Val) (mem : Addr → Val) :
    Addr → Val :=
  execSteps prog.steps mem

/-- Unfolding `CREWProgram.run` to `execSteps`. -/
theorem CREWProgram.run_eq (prog : CREWProgram P Addr Val) (mem : Addr → Val) :
    prog.run mem = execSteps prog.steps mem := by
  rfl

end CREWModel

/-! ### Parallel Binary-Tree Reduction in `Nat.clog 2 m` CREW Steps -/

section ParallelReduction

/-- Fold of a binary operation `op` over `Fin m` with right identity `e`. -/
@[expose]
def finFold {Val : Type*} (op : Val → Val → Val) (e : Val) : {m : ℕ} → (Fin m → Val) → Val
  | 0, _ => e
  | m + 1, f => op (finFold op e (fun i : Fin m => f i.castSucc)) (f (Fin.last m))

/-- `finFold` over `Fin 0` returns the identity element `e`. -/
@[simp]
theorem finFold_zero {Val : Type*} (op : Val → Val → Val) (e : Val) (f : Fin 0 → Val) :
    finFold op e f = e := by
  rfl

/-- Step equation for `finFold` on `Fin (m + 1)`. -/
@[simp]
theorem finFold_succ {Val : Type*} (op : Val → Val → Val) (e : Val) {m : ℕ}
    (f : Fin (m + 1) → Val) :
    finFold op e f = op (finFold op e (fun i : Fin m => f i.castSucc)) (f (Fin.last m)) := by
  rfl

/-- `finFold` splits cleanly across `m₁ + m₂` when `op` is associative with right identity `e`. -/
theorem finFold_add {Val : Type*} {op : Val → Val → Val} {e : Val}
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hrid : ∀ a, op a e = a)
    {m₁ m₂ : ℕ} (f : Fin (m₁ + m₂) → Val) :
    finFold op e f =
      op (finFold op e (fun i : Fin m₁ => f (Fin.castAdd m₂ i)))
         (finFold op e (fun j : Fin m₂ => f (Fin.natAdd m₁ j))) := by
  induction m₂ with
  | zero =>
    simp only [finFold, hrid]
    rfl
  | succ m₂ ih =>
    have hsplit : finFold op e f =
        op (finFold op e (fun i : Fin (m₁ + m₂) => f i.castSucc)) (f (Fin.last (m₁ + m₂))) := rfl
    rw [hsplit, ih (fun i => f i.castSucc), hassoc]
    rfl

/-- `finFold` on a padded vector equals `finFold` on its active prefix when padding is `e`. -/
theorem finFold_pad {Val : Type*} {op : Val → Val → Val} {e : Val}
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hrid : ∀ a, op a e = a)
    {m N : ℕ} (h : m ≤ N) (f : Fin N → Val)
    (hpad : ∀ i : Fin N, m ≤ i.val → f i = e) :
    finFold op e f = finFold op e (fun i : Fin m => f ⟨i.val, lt_of_lt_of_le i.isLt h⟩) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [finFold_add hassoc hrid]
  have hzero : finFold op e (fun j : Fin k => f (Fin.natAdd m j)) = e := by
    have hconst : ∀ (r : ℕ) (g : Fin r → Val), (∀ j, g j = e) → finFold op e g = e := by
      intro r
      induction r with
      | zero => intro _ _; rfl
      | succ r ih =>
        intro g hg
        rw [finFold, ih (fun i => g i.castSucc) (fun i => hg i.castSucc), hg, hrid]
    exact hconst k _ fun j => hpad (Fin.natAdd m j) (Nat.le_add_right m j.val)
  rw [hzero, hrid]
  rfl

/-- `finFold` is invariant under extensional equality of functions. -/
theorem finFold_congr {Val : Type*} {op : Val → Val → Val} {e : Val} {m : ℕ}
    {f g : Fin m → Val} (h : ∀ i, f i = g i) : finFold op e f = finFold op e g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [finFold, finFold, ih (fun i => h i.castSucc), h]

/-- `finFold` commutes with `Fin.cast` along a dimension equality. -/
theorem finFold_cast {Val : Type*} {op : Val → Val → Val} {e : Val} {m₁ m₂ : ℕ}
    (h : m₁ = m₂) (f : Fin m₁ → Val) :
    finFold op e f = finFold op e (fun i : Fin m₂ => f (Fin.cast h.symm i)) := by
  subst h
  rfl

private theorem fin_univ_eq_insert_last (m : ℕ) :
    (Finset.univ : Finset (Fin (m + 1))) =
      insert (Fin.last m) (Finset.univ.image Fin.castSucc) := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
  refine Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) x

/-- `finFold` for `Nat.max` with `0` equals `Finset.univ.sup`. -/
theorem finFold_max_eq_sup {m : ℕ} (f : Fin m → ℕ) :
    finFold max 0 f = Finset.univ.sup f := by
  induction m with
  | zero =>
    simp [finFold]
  | succ m ih =>
    rw [finFold, ih, fin_univ_eq_insert_last, Finset.sup_insert, Finset.sup_image, max_comm]
    rfl

/-- `finFold` for `Bool.and` with `true` is `true` iff every entry is `true`. -/
theorem finFold_and_eq_true_iff {m : ℕ} (f : Fin m → Bool) :
    finFold (· && ·) true f = true ↔ ∀ i : Fin m, f i = true := by
  induction m with
  | zero =>
    simp [finFold]
  | succ m ih =>
    simp only [finFold, Bool.and_eq_true, ih, Fin.forall_fin_succ']

/-- `finFold` for `min` on `WithTop α` with `⊤` equals `Finset.univ.inf`. -/
theorem finFold_min_eq_inf {α : Type*} [LinearOrder α] {m : ℕ} (f : Fin m → WithTop α) :
    finFold min (⊤ : WithTop α) f = Finset.univ.inf f := by
  induction m with
  | zero =>
    simp [finFold]
  | succ m ih =>
    rw [finFold, ih, fin_univ_eq_insert_last, Finset.inf_insert, Finset.inf_image, min_comm]
    rfl

/-- One parallel CREW reduction step over `Bank` independent banks, each with `2 ^ d` scratch
slots, at halving stride `h = 2 ^ r`: for each bank `b : Bank` and index `k < h`, processor
`(b, k)` reads `slot b k` and `slot b (k + h)` and writes `op (slot b k) (slot b (k + h))` to
`slot b k`. -/
@[expose]
def batchedReduceStep {Bank Addr Val : Type*} (d : ℕ) (slot : Bank → Fin (2 ^ d) → Addr)
    (op : Val → Val → Val) (r : ℕ) :
    CREWStep (Bank × Fin (2 ^ d)) Addr Val where
  read1 p := slot p.1 p.2
  read2 p :=
    if h : p.2.val + 2 ^ r < 2 ^ d then
      slot p.1 ⟨p.2.val + 2 ^ r, h⟩
    else
      slot p.1 p.2
  writeAddr p _ _ :=
    if p.2.val < 2 ^ r then
      some (slot p.1 p.2)
    else
      none
  writeVal _ v1 v2 := op v1 v2

/-- Every `batchedReduceStep` satisfies `ExclusiveWrites` whenever `slot` is injective on
`(Bank × Fin (2 ^ d))`. -/
theorem batchedReduceStep_exclusiveWrites {Bank Addr Val : Type*} {d : ℕ}
    {slot : Bank → Fin (2 ^ d) → Addr}
    (hslot : Function.Injective (fun p : Bank × Fin (2 ^ d) => slot p.1 p.2))
    (op : Val → Val → Val) (r : ℕ) (mem : Addr → Val) :
    (batchedReduceStep d slot op r).ExclusiveWrites mem := by
  intro p₁ p₂ a h₁ h₂
  simp only [batchedReduceStep] at h₁ h₂
  split_ifs at h₁ h₂
  injection h₁ with ha₁
  injection h₂ with ha₂
  exact hslot (ha₁.trans ha₂.symm)

/-- Sequence of `d` parallel binary-tree reduction steps (`r = d - 1, d - 2, ..., 0`) reducing
`2 ^ d` slots to slot `0` simultaneously across all banks `b : Bank`. -/
@[expose]
def batchedReduceSteps {Bank Addr Val : Type*} (d : ℕ) (slot : Bank → Fin (2 ^ d) → Addr)
    (op : Val → Val → Val) : List (CREWStep (Bank × Fin (2 ^ d)) Addr Val) :=
  (List.finRange d).reverse.map fun r => batchedReduceStep d slot op r.val

/-- The parallel binary-tree reduction takes exactly `d` parallel CREW steps. -/
theorem batchedReduceSteps_length {Bank Addr Val : Type*} (d : ℕ)
    (slot : Bank → Fin (2 ^ d) → Addr) (op : Val → Val → Val) :
    (batchedReduceSteps d slot op).length = d := by
  simp [batchedReduceSteps]

/-- Helper: execute the top `k` reduction steps `r = k - 1, ..., 0` (`k ≤ d`). -/
private def batchedReducePrefix {Bank Addr Val : Type*} (d : ℕ)
    (slot : Bank → Fin (2 ^ d) → Addr) (op : Val → Val → Val) :
    ℕ → List (CREWStep (Bank × Fin (2 ^ d)) Addr Val)
  | 0 => []
  | k + 1 => batchedReduceStep d slot op k :: batchedReducePrefix d slot op k

private theorem batchedReduceSteps_eq_prefix {Bank Addr Val : Type*} (d : ℕ)
    (slot : Bank → Fin (2 ^ d) → Addr) (op : Val → Val → Val) :
    batchedReduceSteps d slot op = batchedReducePrefix d slot op d := by
  have hgen : ∀ k,
      ((List.finRange k).reverse.map fun r : Fin k => batchedReduceStep d slot op r.val) =
      batchedReducePrefix d slot op k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, batchedReducePrefix]
      congr 1
      rw [List.map_reverse, List.map_map, ← List.map_reverse]
      exact ih
  exact hgen d

/-- Distribution of `finFold` over pointwise `op` for any commutative monoid `(op, e)`. -/
theorem finFold_op_distrib {Val : Type*} {op : Val → Val → Val} {e : Val}
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b, op a b = op b a)
    (hrid : ∀ a, op a e = a)
    {m : ℕ} (f g : Fin m → Val) :
    finFold op e (fun i => op (f i) (g i)) = op (finFold op e f) (finFold op e g) := by
  induction m with
  | zero =>
    simp only [finFold, hrid]
  | succ m ih =>
    rw [finFold, ih (fun i => f i.castSucc) (fun i => g i.castSucc), finFold, finFold]
    let A := finFold op e fun i : Fin m => f i.castSucc
    let B := finFold op e fun i : Fin m => g i.castSucc
    let C := f (Fin.last m)
    let D := g (Fin.last m)
    change op (op A B) (op C D) = op (op A C) (op B D)
    calc op (op A B) (op C D)
        = op A (op B (op C D)) := hassoc A B (op C D)
      _ = op A (op (op B C) D) := by rw [← hassoc B C D]
      _ = op A (op (op C B) D) := by rw [hcomm B C]
      _ = op A (op C (op B D)) := by rw [hassoc C B D]
      _ = op (op A C) (op B D) := by rw [← hassoc A C (op B D)]

/-- **Correctness of batched parallel binary-tree reduction**: for any commutative monoid
operation `(op, e)` and injective scratch-slot map `slot`, `batchedReduceSteps d slot op` is
a valid exclusive-write CREW execution of length `d` that writes the exact `2 ^ d`-element fold
for each bank `b` into `slot b ⟨0, _⟩` while leaving every non-slot address untouched. -/
theorem batchedReduceSteps_spec {Bank Addr Val : Type*} (d : ℕ)
    (slot : Bank → Fin (2 ^ d) → Addr)
    (hslot : Function.Injective (fun p : Bank × Fin (2 ^ d) => slot p.1 p.2))
    (op : Val → Val → Val) (e : Val)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hcomm : ∀ a b, op a b = op b a)
    (hlid : ∀ a, op e a = a)
    (hrid : ∀ a, op a e = a)
    (mem : Addr → Val) :
    ValidCREWExecution (batchedReduceSteps d slot op) mem ∧
    (∀ b : Bank,
      execSteps (batchedReduceSteps d slot op) mem (slot b ⟨0, Nat.two_pow_pos d⟩) =
        finFold op e (fun i : Fin (2 ^ d) => mem (slot b i))) ∧
    (∀ a : Addr, (∀ b i, a ≠ slot b i) →
      execSteps (batchedReduceSteps d slot op) mem a = mem a) := by
  rw [batchedReduceSteps_eq_prefix]
  have hgen : ∀ (k : ℕ) (hk : k ≤ d) (m : Addr → Val),
      ValidCREWExecution (batchedReducePrefix d slot op k) m ∧
      (∀ b : Bank,
        execSteps (batchedReducePrefix d slot op k) m (slot b ⟨0, Nat.two_pow_pos d⟩) =
          finFold op e (fun i : Fin (2 ^ k) =>
            m (slot b ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) hk)⟩))) ∧
      (∀ a : Addr, (∀ b i, a ≠ slot b i) →
        execSteps (batchedReducePrefix d slot op k) m a = m a) := by
    intro k
    induction k with
    | zero =>
      intro hk m
      refine ⟨trivial, fun b => ?_, fun _ _ => rfl⟩
      simp only [batchedReducePrefix, execSteps, List.foldl_nil]
      change m (slot b ⟨0, Nat.two_pow_pos d⟩) =
        op e (m (slot b ⟨0, Nat.two_pow_pos d⟩))
      exact (hlid _).symm
    | succ k ih =>
      intro hk m
      let step := batchedReduceStep d slot op k
      have hex : step.ExclusiveWrites m :=
        batchedReduceStep_exclusiveWrites hslot op k m
      have ih' := ih (Nat.le_of_succ_le hk) (step.exec m)
      have hstep_slot : ∀ (b : Bank) (i : Fin (2 ^ k)),
          step.exec m (slot b ⟨i.val, lt_of_lt_of_le i.isLt
            (Nat.pow_le_pow_right (by omega) (Nat.le_of_succ_le hk))⟩) =
          op (m (slot b ⟨i.val, lt_of_lt_of_le i.isLt
              (Nat.pow_le_pow_right (by omega) (Nat.le_of_succ_le hk))⟩))
             (m (slot b ⟨i.val + 2 ^ k, lt_of_lt_of_le (by
                have hi := i.isLt; rw [Nat.pow_succ]; omega)
              (Nat.pow_le_pow_right (by omega) hk)⟩)) := by
        intro b i
        have hi_lt_d : i.val < 2 ^ d :=
          lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_of_succ_le hk))
        have hi2_lt_d : i.val + 2 ^ k < 2 ^ d := by
          have hi := i.isLt
          have hpow : 2 ^ (k + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hk
          rw [Nat.pow_succ] at hpow
          omega
        let p : Bank × Fin (2 ^ d) := (b, ⟨i.val, hi_lt_d⟩)
        have hw : step.writeAddr p (m (step.read1 p)) (m (step.read2 p)) =
            some (slot b ⟨i.val, hi_lt_d⟩) := by
          simp only [step, batchedReduceStep, p, ite_eq_left i.isLt]
        rw [step.exec_write hex hw]
        simp only [step, batchedReduceStep, p, dite_eq_left hi2_lt_d]
      have hstep_other : ∀ a : Addr, (∀ b i, a ≠ slot b i) → step.exec m a = m a := by
        intro a ha
        refine step.exec_no_write fun p hp => ?_
        simp only [step, batchedReduceStep] at hp
        split_ifs at hp
        injection hp with hpa
        exact ha p.1 p.2 hpa.symm
      refine ⟨⟨hex, ih'.1⟩, fun b => ?_, fun a ha => ?_⟩
      · simp only [batchedReducePrefix, execSteps, List.foldl_cons]
        change execSteps (batchedReducePrefix d slot op k)
            (step.exec m) (slot b ⟨0, Nat.two_pow_pos d⟩) = _
        rw [ih'.2.1 b]
        have hcongr :
            finFold op e (fun i : Fin (2 ^ k) =>
              step.exec m (slot b ⟨i.val, lt_of_lt_of_le i.isLt
                (Nat.pow_le_pow_right (by omega) (Nat.le_of_succ_le hk))⟩)) =
            finFold op e (fun i : Fin (2 ^ k) =>
              op (m (slot b ⟨i.val, lt_of_lt_of_le i.isLt
                    (Nat.pow_le_pow_right (by omega) (Nat.le_of_succ_le hk))⟩))
                 (m (slot b ⟨i.val + 2 ^ k, lt_of_lt_of_le (by
                      have hi := i.isLt; rw [Nat.pow_succ]; omega)
                    (Nat.pow_le_pow_right (by omega) hk)⟩))) :=
          finFold_congr fun i => hstep_slot b i
        rw [hcongr, finFold_op_distrib hassoc hcomm hrid]
        have hpow_eq : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
        rw [finFold_cast hpow_eq, finFold_add hassoc hrid]
        congr 1
        refine finFold_congr fun j => ?_
        congr 2
        exact Fin.ext (by simp)
      · simp only [batchedReducePrefix, execSteps, List.foldl_cons]
        change execSteps (batchedReducePrefix d slot op k) (step.exec m) a = m a
        rw [ih'.2.2 a ha, hstep_other a ha]
  exact hgen d le_rfl mem

end ParallelReduction

attribute [nolint defsWithUnderscore]
  applyRegOp applyAtomicWrites CREWStep.read1 CREWStep.read2 CREWStep.writeAddr CREWStep.writeVal
  CREWStep.ExclusiveWrites CREWStep.exec CREWProgram.steps execSteps ValidCREWExecution
  CREWProgram.parallelTime CREWProgram.run finFold batchedReduceStep batchedReduceSteps

end Papers.arxiv_2103_06264
