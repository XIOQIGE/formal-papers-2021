module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.SubtreeStep

/-!
# Pure BFS Sequence Tracer and Lockstep Subtree Probe Machine

This module defines the pure Ulam–Harris lattice BFS sequence tracer (`BFSSeqState`, `bfsPopStep`,
`bfsStep`, `runBFSTrace`) and the lockstep graph-and-BFS probe machine (`SubtreeProbeState`,
`hitStep`, `subtreeProbeStep`, `probeStepWith`, `runSubtreeProbe`) together with the lockstep
invariant `SubtreeLockstepInv`, fiber congruence `runSubtreeProbe_congr_of_agreesOn`, and BFS trace
equivalence `runSubtreeProbe_bfs_eq_runBFSTrace_of_not_hit`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_04112.BFSSeqState`, `Papers.arxiv_2108_04112.bfsPopStep`,
  `Papers.arxiv_2108_04112.bfsStep`, `Papers.arxiv_2108_04112.runBFSTrace`.
- `Papers.arxiv_2108_04112.SubtreeProbeState`, `Papers.arxiv_2108_04112.hitStep`,
  `Papers.arxiv_2108_04112.subtreeProbeStep`, `Papers.arxiv_2108_04112.probeStepWith`,
  `Papers.arxiv_2108_04112.runSubtreeProbe`, `Papers.arxiv_2108_04112.SubtreeLockstepInv`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal

/-! ### 1. Pure BFS Sequence Tracer -/

section BFSTrace

/-- Pure Ulam–Harris lattice BFS state over an offspring-step sequence. -/
@[ext]
structure BFSSeqState (d : ℕ) where
  /-- Active `(word, latticePos)` queue in the current generation. -/
  q_cur : List (List ℕ × (Fin d → ℤ))
  /-- Queued `(word, latticePos)` entries for the next generation. -/
  q_next : List (List ℕ × (Fin d → ℤ))
  /-- Current BFS generation. -/
  gen : ℕ
  /-- Whether target displacement `v` has been reached with `≥ 1` child at depth `T_2`. -/
  reached : Bool

namespace BFSSeqState

/-- Initial BFS queue holding root `([], 0)` at generation `0`. -/
def init (d : ℕ) : BFSSeqState d where
  q_cur := [([], 0)]
  q_next := []
  gen := 0
  reached := false

theorem init_def (d : ℕ) : init d = ⟨[([], 0)], [], 0, false⟩ := by rfl

/-- Termination flag: target reached, both queues exhausted, or generation `T_2` completed. -/
def done {d : ℕ} (T_2 : ℕ) (bfs : BFSSeqState d) : Bool :=
  bfs.reached || (bfs.q_cur.isEmpty && bfs.q_next.isEmpty) ||
    (decide (T_2 ≤ bfs.gen) && bfs.q_cur.isEmpty)

theorem done_def {d : ℕ} (T_2 : ℕ) (bfs : BFSSeqState d) :
    bfs.done T_2 = (bfs.reached || (bfs.q_cur.isEmpty && bfs.q_next.isEmpty) ||
      (decide (T_2 ≤ bfs.gen) && bfs.q_cur.isEmpty)) := by rfl

/-- Advance BFS generation when `q_cur = []` and `q_next ≠ []`. -/
def rolloverGen {d : ℕ} (bfs : BFSSeqState d) : BFSSeqState d :=
  if bfs.q_cur = [] ∧ bfs.q_next ≠ [] then
    ⟨bfs.q_next, [], bfs.gen + 1, bfs.reached⟩
  else bfs

theorem rolloverGen_def {d : ℕ} (bfs : BFSSeqState d) :
    bfs.rolloverGen = if bfs.q_cur = [] ∧ bfs.q_next ≠ [] then
      ⟨bfs.q_next, [], bfs.gen + 1, bfs.reached⟩ else bfs := by rfl

@[simp]
theorem rolloverGen_reached {d : ℕ} (bfs : BFSSeqState d) :
    bfs.rolloverGen.reached = bfs.reached := by
  rw [rolloverGen_def]; split_ifs <;> rfl

/-- Check whether the head of `bfs.q_cur` is the empty Ulam–Harris root word `[]`. -/
def isRoot {d : ℕ} (bfs : BFSSeqState d) : Bool :=
  match bfs.q_cur with
  | ([], _) :: _ => true
  | _ => false

theorem isRoot_def {d : ℕ} (bfs : BFSSeqState d) :
    bfs.isRoot = match bfs.q_cur with | ([], _) :: _ => true | _ => false := by rfl

theorem isRoot_eq_isEmpty_of_q_cur {d : ℕ} {bfs : BFSSeqState d}
    {u : List ℕ} {p : Fin d → ℤ} {rest : List (List ℕ × (Fin d → ℤ))}
    (hq : bfs.q_cur = (u, p) :: rest) :
    bfs.isRoot = u.isEmpty := by
  rw [isRoot_def, hq]; cases u <;> rfl

theorem isRoot_eq_false_of_forall {d : ℕ} {bfs : BFSSeqState d}
    (h : ∀ p ∈ bfs.q_cur, p.1 ≠ []) : bfs.isRoot = false := by
  rw [isRoot_def]
  cases hq : bfs.q_cur with
  | nil => rfl
  | cons hd _ =>
    rcases hd with ⟨u, _⟩
    cases hu : u with
    | nil => exact absurd hu (h _ (hq ▸ List.mem_cons_self))
    | cons _ _ => rfl

end BFSSeqState

/-- Pop one `(u, parentPos)` node from `bfs.q_cur`, appending `kδ.1` children at `childPos`. -/
def bfsPopStep {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (kδ : ℕ × (Fin d → ℤ))
    (bfs : BFSSeqState d) : BFSSeqState d :=
  match bfs.q_cur with
  | [] => bfs
  | (u, parentPos) :: rest =>
    let childPos : Fin d → ℤ := if u = [] then 0 else parentPos + kδ.2
    let children := (List.range kδ.1).map fun j ↦ (u ++ [j], childPos)
    let hitTarget := decide (u ≠ [] ∧ bfs.gen = T_2 ∧ childPos = v ∧ 1 ≤ kδ.1)
    ⟨rest, bfs.q_next ++ children, bfs.gen, bfs.reached || hitTarget⟩

theorem bfsPopStep_def {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (kδ : ℕ × (Fin d → ℤ))
    (bfs : BFSSeqState d) :
    bfsPopStep T_2 v kδ bfs =
      match bfs.q_cur with
      | [] => bfs
      | (u, parentPos) :: rest =>
        let childPos : Fin d → ℤ := if u = [] then 0 else parentPos + kδ.2
        let children := (List.range kδ.1).map fun j ↦ (u ++ [j], childPos)
        let hitTarget := decide (u ≠ [] ∧ bfs.gen = T_2 ∧ childPos = v ∧ 1 ≤ kδ.1)
        ⟨rest, bfs.q_next ++ children, bfs.gen, bfs.reached || hitTarget⟩ := by rfl

@[simp]
theorem bfsPopStep_gen {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (kδ : ℕ × (Fin d → ℤ))
    (bfs : BFSSeqState d) :
    (bfsPopStep T_2 v kδ bfs).gen = bfs.gen := by
  rw [bfsPopStep_def]; cases bfs.q_cur <;> rfl

/-- Single BFS sequence step (roll over if needed and pop if not done). -/
def bfsStep {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (kδ : ℕ × (Fin d → ℤ))
    (bfs : BFSSeqState d) : BFSSeqState d :=
  if bfs.done T_2 then bfs else bfsPopStep T_2 v kδ bfs.rolloverGen

theorem bfsStep_def {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (kδ : ℕ × (Fin d → ℤ))
    (bfs : BFSSeqState d) :
    bfsStep T_2 v kδ bfs =
      if bfs.done T_2 then bfs else bfsPopStep T_2 v kδ bfs.rolloverGen := by rfl

theorem bfsStep_of_done {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (kδ : ℕ × (Fin d → ℤ))
    {bfs : BFSSeqState d} (hdone : bfs.done T_2 = true) :
    bfsStep T_2 v kδ bfs = bfs := by
  rw [bfsStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hdone h]

theorem bfsStep_reached_mono {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (kδ : ℕ × (Fin d → ℤ))
    {bfs : BFSSeqState d} (hr : bfs.reached = true) :
    (bfsStep T_2 v kδ bfs).reached = true := by
  have hdone : bfs.done T_2 = true := by simp [BFSSeqState.done_def, hr]
  rwa [bfsStep_of_done _ _ _ hdone]

/-- Run `n` steps of `bfsStep` along an offspring-step stream `seq : ℕ → ℕ × (Fin d → ℤ)`. -/
def runBFSTrace {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (seq : ℕ → ℕ × (Fin d → ℤ)) :
    ℕ → BFSSeqState d
  | 0 => BFSSeqState.init d
  | t + 1 => bfsStep T_2 v (seq t) (runBFSTrace T_2 v seq t)

@[simp]
theorem runBFSTrace_zero {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (seq : ℕ → ℕ × (Fin d → ℤ)) :
    runBFSTrace T_2 v seq 0 = BFSSeqState.init d := by rfl

theorem runBFSTrace_succ {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (seq : ℕ → ℕ × (Fin d → ℤ))
    (t : ℕ) :
    runBFSTrace T_2 v seq (t + 1) = bfsStep T_2 v (seq t) (runBFSTrace T_2 v seq t) := by rfl

theorem runBFSTrace_congr {d : ℕ} (T_2 : ℕ) (v₁ v₂ : Fin d → ℤ)
    {seq₁ seq₂ : ℕ → ℕ × (Fin d → ℤ)} {n : ℕ}
    (hseq : ∀ t < n, seq₁ t = seq₂ t) (hv : v₁ = v₂ ∨ n ≤ 1) :
    runBFSTrace T_2 v₁ seq₁ n = runBFSTrace T_2 v₂ seq₂ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [runBFSTrace_succ, runBFSTrace_succ, hseq n (Nat.lt_succ_self n)]
    cases n with
    | zero =>
      simp [runBFSTrace_zero, bfsStep_def, BFSSeqState.done_def, BFSSeqState.init_def,
        BFSSeqState.rolloverGen_def, bfsPopStep_def]
    | succ m =>
      have hv12 : v₁ = v₂ := hv.resolve_right (by omega)
      subst hv12; rw [ih (fun t ht ↦ hseq t (Nat.lt_succ_of_lt ht)) (Or.inl rfl)]

theorem runBFSTrace_reached_mono {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ)
    (seq : ℕ → ℕ × (Fin d → ℤ)) {a b : ℕ} (hab : a ≤ b)
    (hr : (runBFSTrace T_2 v seq a).reached = true) :
    (runBFSTrace T_2 v seq b).reached = true := by
  induction hab with
  | refl => exact hr
  | step _ ih => rw [runBFSTrace_succ]; exact bfsStep_reached_mono _ _ _ ih

theorem runBFSTrace_gen_le {d : ℕ} (T_2 : ℕ) (v : Fin d → ℤ) (seq : ℕ → ℕ × (Fin d → ℤ))
    (n : ℕ) : (runBFSTrace T_2 v seq n).gen ≤ T_2 := by
  induction n with
  | zero => simp [BFSSeqState.init_def]
  | succ n ih =>
    rw [runBFSTrace_succ, bfsStep_def]; split_ifs with hdone
    · exact ih
    · rw [BFSSeqState.rolloverGen_def]; split_ifs with hroll
      · have hnot_end : ¬ (T_2 ≤ (runBFSTrace T_2 v seq n).gen ∧
            (runBFSTrace T_2 v seq n).q_cur.isEmpty) := fun h ↦ by
          simp [BFSSeqState.done_def, h.1, h.2] at hdone
        have hlt : (runBFSTrace T_2 v seq n).gen < T_2 := by
          by_contra! hge; exact hnot_end ⟨hge, List.isEmpty_iff.mpr hroll.1⟩
        cases hq : (runBFSTrace T_2 v seq n).q_next with
        | nil => exact absurd hq hroll.2
        | cons p rest => simp [bfsPopStep_def]; omega
      · cases hq : (runBFSTrace T_2 v seq n).q_cur with
        | nil => simp [bfsPopStep_def, hq, ih]
        | cons p rest => simp [bfsPopStep_def, hq, ih]

end BFSTrace

/-! ### 2. Lockstep Subtree Probe State, Invariant, and Congruence -/

section LockstepSubtreeProbe

/-- Combined lockstep graph-and-BFS probe state. -/
structure SubtreeProbeState {d k m : ℕ} (deg : CompartmentVertex d k m → ℕ) where
  /-- Current graph stub-explorer state. -/
  st : StubState deg
  /-- Whether an internal active-queue collision `σ h' ∈ rest ++ Q_next` has occurred. -/
  hit : Bool
  /-- Coupled pure BFS sequence state. -/
  bfs : BFSSeqState d
  /-- Anchored compartment `c₀` reached on the initial step `t = 0`. -/
  c₀ : CompartmentIdx d k
  /-- Target lattice displacement chosen deterministically from `c₀`. -/
  vTarget : Fin d → ℤ

/-- Initial probe state wrapping `st` with `c₀ = h_root.1.1`. -/
def SubtreeProbeState.init {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (h_root : SimpleGraph.HalfEdge deg) : SubtreeProbeState deg where
  st := st
  hit := false
  bfs := BFSSeqState.init d
  c₀ := h_root.1.1
  vTarget := 0

@[simp]
theorem SubtreeProbeState.init_st {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (h_root : SimpleGraph.HalfEdge deg) :
    (SubtreeProbeState.init st h_root).st = st := by rfl

@[simp]
theorem SubtreeProbeState.init_hit {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (h_root : SimpleGraph.HalfEdge deg) :
    (SubtreeProbeState.init st h_root).hit = false := by rfl

@[simp]
theorem SubtreeProbeState.init_bfs {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (h_root : SimpleGraph.HalfEdge deg) :
    (SubtreeProbeState.init st h_root).bfs = BFSSeqState.init d := by rfl

/-- Active-queue collision indicator on `st.rolloverGen` before popping its head `h'`. -/
def hitStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) : Bool :=
  match st.rolloverGen.Q_cur with
  | [] => false
  | h' :: rest => decide (σ h' ∈ rest ++ st.rolloverGen.Q_next)

theorem hitStep_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    hitStep σ st = match st.rolloverGen.Q_cur with
      | [] => false
      | h' :: rest => decide (σ h' ∈ rest ++ st.rolloverGen.Q_next) := by rfl

/-- Updated compartment anchor `c₀` when popping the BFS root, or `ps.c₀` thereafter. -/
def nextAnchorComp {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (δ : Fin d → ℤ) (ps : SubtreeProbeState deg) : CompartmentIdx d k :=
  if ps.bfs.rolloverGen.isRoot then
    match ps.st.rolloverGen.Q_cur with
    | h' :: _ => h'.1.1 + ProbabilityTheory.intToTorus (L := k) δ
    | [] => ps.c₀
  else ps.c₀

theorem nextAnchorComp_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (δ : Fin d → ℤ) (ps : SubtreeProbeState deg) :
    nextAnchorComp δ ps =
      if ps.bfs.rolloverGen.isRoot then
        match ps.st.rolloverGen.Q_cur with
        | h' :: _ => h'.1.1 + ProbabilityTheory.intToTorus (L := k) δ
        | [] => ps.c₀
      else ps.c₀ := by rfl

theorem nextAnchorComp_of_not_root {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (δ : Fin d → ℤ) {ps : SubtreeProbeState deg} (hr : ps.bfs.rolloverGen.isRoot = false) :
    nextAnchorComp δ ps = ps.c₀ := by
  rw [nextAnchorComp_def, hr]; rfl

theorem nextAnchorComp_of_root {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (δ : Fin d → ℤ) {ps : SubtreeProbeState deg} (hr : ps.bfs.rolloverGen.isRoot = true)
    {h' : SimpleGraph.HalfEdge deg} {rest : List (SimpleGraph.HalfEdge deg)}
    (hq : ps.st.rolloverGen.Q_cur = h' :: rest) :
    nextAnchorComp δ ps = h'.1.1 + ProbabilityTheory.intToTorus (L := k) δ := by
  rw [nextAnchorComp_def, hr, hq]; rfl

/-- Single lockstep transition updating `(st, hit, bfs, c₀, vTarget)` using `(k_keep, δ)`
and matching `σ`. -/
def subtreeProbeStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (kδ : ℕ × (Fin d → ℤ)) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (ps : SubtreeProbeState deg) : SubtreeProbeState deg :=
  if ps.hit || ps.bfs.done T_2 then ps
  else
    let c₀' := nextAnchorComp kδ.2 ps
    let v' := if ps.bfs.rolloverGen.isRoot then targetV c₀' else ps.vTarget
    ⟨popKeepStep kδ.1 σ ps.st.rolloverGen, hitStep σ ps.st,
      bfsPopStep T_2 v' kδ ps.bfs.rolloverGen, c₀', v'⟩

theorem subtreeProbeStep_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (kδ : ℕ × (Fin d → ℤ)) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (ps : SubtreeProbeState deg) :
    subtreeProbeStep T_2 targetV kδ σ ps =
      if ps.hit || ps.bfs.done T_2 then ps
      else
        let c₀' := nextAnchorComp kδ.2 ps
        let v' := if ps.bfs.rolloverGen.isRoot then targetV c₀' else ps.vTarget
        ⟨popKeepStep kδ.1 σ ps.st.rolloverGen, hitStep σ ps.st,
          bfsPopStep T_2 v' kδ ps.bfs.rolloverGen, c₀', v'⟩ := by rfl

/-- Probe step driven by a choice function `(ps, σ) ↦ (k_keep, δ)`. -/
def probeStepWith {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (choice : SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) → ℕ × (Fin d → ℤ))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (ps : SubtreeProbeState deg) :
    SubtreeProbeState deg :=
  subtreeProbeStep T_2 targetV (choice ps σ) σ ps

theorem probeStepWith_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (choice : SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) → ℕ × (Fin d → ℤ))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (ps : SubtreeProbeState deg) :
    probeStepWith T_2 targetV choice σ ps =
      subtreeProbeStep T_2 targetV (choice ps σ) σ ps := by rfl

/-- Run `n` steps of a subtree probe with time-indexed choice function `stepChoice t`. -/
def runSubtreeProbe {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (stepChoice : ℕ → SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) →
      ℕ × (Fin d → ℤ))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (ps₀ : SubtreeProbeState deg) :
    ℕ → SubtreeProbeState deg
  | 0 => ps₀
  | t + 1 =>
    probeStepWith T_2 targetV (stepChoice t) σ
      (runSubtreeProbe T_2 targetV stepChoice σ ps₀ t)

@[simp]
theorem runSubtreeProbe_zero {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (stepChoice : ℕ → SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) →
      ℕ × (Fin d → ℤ))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (ps₀ : SubtreeProbeState deg) :
    runSubtreeProbe T_2 targetV stepChoice σ ps₀ 0 = ps₀ := by rfl

theorem runSubtreeProbe_succ {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (stepChoice : ℕ → SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) →
      ℕ × (Fin d → ℤ))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (ps₀ : SubtreeProbeState deg) (t : ℕ) :
    runSubtreeProbe T_2 targetV stepChoice σ ps₀ (t + 1) =
      probeStepWith T_2 targetV (stepChoice t) σ
        (runSubtreeProbe T_2 targetV stepChoice σ ps₀ t) := by rfl

/-- Lockstep invariant tying `ps.st` to `ps.bfs` whenever `ps.hit = false`. -/
structure SubtreeLockstepInv {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (h_root : SimpleGraph.HalfEdge deg) (st_init : StubState deg)
    (ps : SubtreeProbeState deg) : Prop where
  gen_eq : ps.st.gen = ps.bfs.gen
  gen_le : ps.st.gen ≤ T_2
  cur_len : ps.st.Q_cur.length = ps.bfs.q_cur.length
  next_len : ps.st.Q_next.length = ps.bfs.q_next.length
  cur_comp : ∀ p ∈ ps.st.Q_cur.zip ps.bfs.q_cur,
    p.2.1 = [] ∨ p.1.1.1 = ps.c₀ + ProbabilityTheory.intToTorus (L := k) p.2.2
  next_comp : ∀ p ∈ ps.st.Q_next.zip ps.bfs.q_next,
    p.1.1.1 = ps.c₀ + ProbabilityTheory.intToTorus (L := k) p.2.2
  next_ne_nil : ∀ p ∈ ps.bfs.q_next, p.1 ≠ []
  cur_nil_only_root : ∀ p ∈ ps.bfs.q_cur,
    p.1 = [] → ps.bfs.q_cur = [([], 0)] ∧ ps.st.Q_cur = [h_root]
  root_next_nil : ∀ p ∈ ps.bfs.q_cur, p.1 = [] → ps.bfs.q_next = []
  target_sync : (∀ p ∈ ps.bfs.q_cur, p.1 ≠ []) → ps.vTarget = targetV ps.c₀
  next_notMem_V_seen : ∀ h ∈ ps.st.Q_next, h.1 ∉ st_init.V_seen
  reached_witness : ps.bfs.reached = true →
    ∃ h_w ∈ ps.st.Q_next,
      h_w.1.1 = ps.c₀ + ProbabilityTheory.intToTorus (L := k) ps.vTarget

theorem subtreeLockstepInv_init {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    {h_root : SimpleGraph.HalfEdge deg} {st : StubState deg}
    (hQc : st.Q_cur = [h_root]) (hQn : st.Q_next = []) (hg : st.gen = 0) :
    SubtreeLockstepInv T_2 targetV h_root st (SubtreeProbeState.init st h_root) where
  gen_eq := by simp [SubtreeProbeState.init, hg, BFSSeqState.init_def]
  gen_le := by simp [SubtreeProbeState.init, hg]
  cur_len := by simp [SubtreeProbeState.init, hQc, BFSSeqState.init_def]
  next_len := by simp [SubtreeProbeState.init, hQn, BFSSeqState.init_def]
  cur_comp p hp := by
    simp only [SubtreeProbeState.init, hQc, BFSSeqState.init_def, List.zip_cons_cons,
      List.zip_nil_left, List.mem_singleton] at hp
    exact .inl (by rw [hp])
  next_comp p hp := by simp [SubtreeProbeState.init, hQn, BFSSeqState.init_def] at hp
  next_ne_nil p hp := by simp [SubtreeProbeState.init, BFSSeqState.init_def] at hp
  cur_nil_only_root p _ _ := ⟨rfl, hQc⟩
  root_next_nil p _ _ := by simp [SubtreeProbeState.init, BFSSeqState.init_def]
  target_sync h := by
    exfalso
    exact h ([], 0) (by simp [SubtreeProbeState.init, BFSSeqState.init_def]) rfl
  next_notMem_V_seen h hh := by simp [SubtreeProbeState.init, hQn] at hh
  reached_witness hr := by simp [SubtreeProbeState.init, BFSSeqState.init_def] at hr

theorem subtreeProbeStep_invariant {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (T_2 B_max : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (kδ : ℕ × (Fin d → ℤ)) (hB : kδ.1 ≤ B_max)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {h_root : SimpleGraph.HalfEdge deg} {st_init : StubState deg}
    (ps : SubtreeProbeState deg)
    (hinv : StubInv ps.st) (hcinv : StubCompInv σ h_root.1 ps.st)
    (hVs_sub : st_init.V_seen ⊆ ps.st.V_seen)
    (hlock : SubtreeLockstepInv T_2 targetV h_root st_init ps)
    (hcoup : ps.hit = false → ps.bfs.done T_2 = false →
      match ps.st.rolloverGen.Q_cur with
      | [] => True
      | h' :: _ => 1 ≤ kδ.1 →
        σ h' ≠ h' ∧ (σ h').1 ∉ ps.st.rolloverGen.V_seen ∧
        kδ.1 ≤ stepOffspring deg σ ps.st.rolloverGen.A ps.st.rolloverGen.V_seen B_max h' ∧
        (σ h').1.1 = h'.1.1 + ProbabilityTheory.intToTorus (L := k) kδ.2) :
    let ps' := subtreeProbeStep T_2 targetV kδ σ ps
    StubInv ps'.st ∧ StubCompInv σ h_root.1 ps'.st ∧
      ps.st.A ⊆ ps'.st.A ∧ ps.st.V_seen ⊆ ps'.st.V_seen ∧
      #(ps'.st.A \ ps.st.A) ≤ 2 ∧ #(ps'.st.V_seen \ ps.st.V_seen) ≤ 1 ∧
      AgreesOn ps.st.A ps.st.f ps'.st.f ∧ AgreesOn ps'.st.A ps'.st.f σ ∧
      (∀ x ∈ ps'.st.V_seen \ ps.st.V_seen,
        ProbabilityTheory.torusLeeDist h_root.1.1 x.1 ≤ T_2 + 1) ∧
      (ps'.st.Q_cur.length + ps'.st.Q_next.length ≤
        ps.st.Q_cur.length + ps.st.Q_next.length + B_max) ∧
      (ps.hit = true ∨ ps.bfs.done T_2 = true → ps' = ps) ∧
      (ps'.hit = false → SubtreeLockstepInv T_2 targetV h_root st_init ps') := by
  have hσ := (isAllowedPartialMatching_iff.mp hallow).1
  dsimp only
  by_cases hstop : ps.hit = true ∨ ps.bfs.done T_2 = true
  · have hbs : (ps.hit || ps.bfs.done T_2) = true := by
      rcases hstop with h | h <;> simp [h]
    have hps' : subtreeProbeStep T_2 targetV kδ σ ps = ps := by
      rw [subtreeProbeStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hbs h]
    rw [hps']
    exact ⟨hinv, hcinv, Finset.Subset.rfl, Finset.Subset.rfl, by simp, by simp,
      agreesOn_iff.mpr (fun _ _ ↦ rfl), hcinv.agrees, fun _ h ↦ by simp at h, by omega,
      fun _ ↦ rfl, fun _ ↦ hlock⟩
  push Not at hstop
  obtain ⟨hhit_f, hdone_f⟩ := Bool.eq_false_iff.mpr hstop.1, Bool.eq_false_iff.mpr hstop.2
  have hbs : (ps.hit || ps.bfs.done T_2) = false := by simp [hhit_f, hdone_f]
  have hnot_empty : ¬ (ps.bfs.q_cur.isEmpty ∧ ps.bfs.q_next.isEmpty) := fun h ↦ by
    have := hdone_f; simp [BFSSeqState.done_def, h.1, h.2] at this
  have hnot_end : ¬ (T_2 ≤ ps.bfs.gen ∧ ps.bfs.q_cur.isEmpty) := fun h ↦ by
    have := hdone_f; simp [BFSSeqState.done_def, h.1, h.2] at this
  have hroll_iff : (ps.st.Q_cur = [] ∧ ps.st.Q_next ≠ []) ↔
      (ps.bfs.q_cur = [] ∧ ps.bfs.q_next ≠ []) := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff,
      ← List.length_pos_iff_ne_nil, ← List.length_pos_iff_ne_nil,
      hlock.cur_len, hlock.next_len]
  have hlock_r : ps.st.rolloverGen.gen = ps.bfs.rolloverGen.gen ∧
      ps.st.rolloverGen.gen ≤ T_2 ∧
      ps.st.rolloverGen.Q_cur.length = ps.bfs.rolloverGen.q_cur.length ∧
      ps.st.rolloverGen.Q_next.length = ps.bfs.rolloverGen.q_next.length ∧
      (∀ p ∈ ps.st.rolloverGen.Q_cur.zip ps.bfs.rolloverGen.q_cur,
        p.2.1 = [] ∨ p.1.1.1 = ps.c₀ + ProbabilityTheory.intToTorus (L := k) p.2.2) ∧
      (∀ p ∈ ps.st.rolloverGen.Q_next.zip ps.bfs.rolloverGen.q_next,
        p.1.1.1 = ps.c₀ + ProbabilityTheory.intToTorus (L := k) p.2.2) ∧
      (∀ p ∈ ps.bfs.rolloverGen.q_next, p.1 ≠ []) ∧
      (∀ p ∈ ps.bfs.rolloverGen.q_cur,
        p.1 = [] → ps.bfs.rolloverGen.q_cur = [([], 0)] ∧ ps.st.rolloverGen.Q_cur = [h_root]) ∧
      (∀ p ∈ ps.bfs.rolloverGen.q_cur, p.1 = [] → ps.bfs.rolloverGen.q_next = []) ∧
      ((∀ p ∈ ps.bfs.rolloverGen.q_cur, p.1 ≠ []) → ps.vTarget = targetV ps.c₀) := by
    by_cases hr : ps.st.Q_cur = [] ∧ ps.st.Q_next ≠ []
    · have hr' := hroll_iff.mp hr
      rw [StubState.rolloverGen_def, ite_eq_left_iff.mpr (absurd hr),
        BFSSeqState.rolloverGen_def, ite_eq_left_iff.mpr (absurd hr')]
      have hgen_lt : ps.st.gen < T_2 := by
        by_contra! hle
        exact hnot_end ⟨hlock.gen_eq ▸ hle, List.isEmpty_iff.mpr hr'.1⟩
      exact ⟨by simp [hlock.gen_eq], by dsimp only; omega, hlock.next_len, rfl,
        fun p hp ↦ .inr (hlock.next_comp p hp), fun _ h ↦ by simp at h,
        fun _ h ↦ by simp at h, fun p hp hp0 ↦ (hlock.next_ne_nil p hp hp0).elim,
        fun _ _ _ ↦ rfl, fun _ ↦ hlock.target_sync fun p hp ↦ by simp [hr'.1] at hp⟩
    · have hr' := mt hroll_iff.mpr hr
      rw [StubState.rolloverGen_def, ite_eq_right_iff.mpr (absurd · hr),
        BFSSeqState.rolloverGen_def, ite_eq_right_iff.mpr (absurd · hr')]
      exact ⟨hlock.gen_eq, hlock.gen_le, hlock.cur_len, hlock.next_len, hlock.cur_comp,
        hlock.next_comp, hlock.next_ne_nil, hlock.cur_nil_only_root,
        hlock.root_next_nil, hlock.target_sync⟩
  have hbfs_cur_ne : ps.bfs.rolloverGen.q_cur ≠ [] := by
    by_cases hc : ps.bfs.q_cur = []
    · have hn : ps.bfs.q_next ≠ [] := fun hn' ↦
        hnot_empty ⟨List.isEmpty_iff.mpr hc, List.isEmpty_iff.mpr hn'⟩
      rw [BFSSeqState.rolloverGen_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc, hn⟩ h]
      exact hn
    · have hr' : ¬ (ps.bfs.q_cur = [] ∧ ps.bfs.q_next ≠ []) := fun h ↦ hc h.1
      rw [BFSSeqState.rolloverGen_def, ite_eq_right_iff.mpr fun h ↦ absurd h hr']
      exact hc
  obtain ⟨⟨u, parentPos⟩, bfs_rest, hbfs_eq⟩ := List.ne_nil_iff_exists_cons.mp hbfs_cur_ne
  have hst_cur_ne : ps.st.rolloverGen.Q_cur ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, hlock_r.2.2.1, hbfs_eq]; simp
  obtain ⟨h', st_rest, hst_eq⟩ := List.ne_nil_iff_exists_cons.mp hst_cur_ne
  have hrest_len : st_rest.length = bfs_rest.length := by
    have h1 := hlock_r.2.2.1
    rw [hst_eq, hbfs_eq, List.length_cons, List.length_cons] at h1; omega
  have hcoup' := hcoup hhit_f hdone_f
  rw [hst_eq] at hcoup'
  have hinv_r : StubInv ps.st.rolloverGen := hinv.rolloverGen
  have hcinv_r : StubCompInv σ h_root.1 ps.st.rolloverGen := hcinv.rolloverGen
  have hV_r_eq : ps.st.rolloverGen.V_seen = ps.st.V_seen := by
    rw [StubState.rolloverGen_def]; split_ifs <;> rfl
  have hA_r_eq : ps.st.rolloverGen.A = ps.st.A := by simp
  have hf_r_eq : ps.st.rolloverGen.f = ps.st.f := by simp
  have hps'_eq : subtreeProbeStep T_2 targetV kδ σ ps =
      let c₀' := nextAnchorComp kδ.2 ps
      let v' := if ps.bfs.rolloverGen.isRoot then targetV c₀' else ps.vTarget
      ⟨popKeepStep kδ.1 σ ps.st.rolloverGen, hitStep σ ps.st,
        bfsPopStep T_2 v' kδ ps.bfs.rolloverGen, c₀', v'⟩ := by
    rw [subtreeProbeStep_def, hbs]; rfl
  rw [hps'_eq]
  dsimp only
  have hq_next_not : ∀ h ∈ ps.st.rolloverGen.Q_next, h.1 ∉ st_init.V_seen := by
    rw [StubState.rolloverGen_def]; split_ifs
    · intro _ hm; simp at hm
    · exact hlock.next_notMem_V_seen
  have hqueue_le : (popKeepStep kδ.1 σ ps.st.rolloverGen).Q_cur.length +
      (popKeepStep kδ.1 σ ps.st.rolloverGen).Q_next.length ≤
      ps.st.Q_cur.length + ps.st.Q_next.length + B_max := by
    have hr_sum : ps.st.rolloverGen.Q_cur.length + ps.st.rolloverGen.Q_next.length =
        ps.st.Q_cur.length + ps.st.Q_next.length := by
      simpa [StubState.totalQueue_def] using ps.st.rolloverGen_totalQueue
    rw [← hr_sum, popKeepStep_def, hst_eq]; dsimp only
    split_ifs
    · simp only [List.length_append, List.length_take, List.length_cons]
      have : min kδ.1 (vertexHalfEdgesOther deg (σ h')).length ≤ B_max :=
        (min_le_left _ _).trans hB
      omega
    · simp only [List.length_cons]
      have h1 := List.length_erase_le (l := st_rest) (a := σ h')
      have h2 := List.length_erase_le (l := ps.st.rolloverGen.Q_next) (a := σ h')
      omega
  refine ⟨hinv_r.popKeepStep kδ.1 hσ (hA_r_eq ▸ hf_r_eq ▸ hcinv.agrees),
    hcinv_r.popKeepStep kδ.1 hallow hinv_r,
    (A_subset_popKeepStep kδ.1 σ ps.st.rolloverGen).trans' (by rw [hA_r_eq]),
    (V_seen_subset_popKeepStep kδ.1 σ ps.st.rolloverGen).trans' (by rw [hV_r_eq]),
    by simpa [hA_r_eq] using card_A_sdiff_popKeepStep_le kδ.1 σ ps.st.rolloverGen,
    by simpa [hV_r_eq] using card_V_seen_sdiff_popKeepStep_le kδ.1 σ ps.st.rolloverGen,
    by simpa using agreesOn_old_popKeepStep kδ.1 hσ hinv_r (by simpa using hcinv.agrees),
    agreesOn_popKeepStep_of_agreesOn kδ.1 hσ (by simpa using hcinv.agrees),
    fun x hx ↦ ?_, hqueue_le,
    fun h ↦ False.elim (by rcases h with h | h <;> simp_all),
    fun hhit' ↦ ?_⟩
  · have hx' : x ∈ (popKeepStep kδ.1 σ ps.st.rolloverGen).V_seen \ ps.st.rolloverGen.V_seen := by
      rwa [hV_r_eq]
    exact (popKeepStep_V_seen_torusDist kδ.1 hallow hcinv_r hx').trans (by omega)
  · have hno_coll : σ h' ∉ st_rest ++ ps.st.rolloverGen.Q_next := by
      have hh' := hhit'
      rw [hitStep_def, hst_eq, decide_eq_false_iff_not] at hh'
      exact hh'
    have hno_rest : σ h' ∉ st_rest := fun hm ↦ hno_coll (List.mem_append_left _ hm)
    have hno_next : σ h' ∉ ps.st.rolloverGen.Q_next :=
      fun hm ↦ hno_coll (List.mem_append_right _ hm)
    have hgen_s : (popKeepStep kδ.1 σ ps.st.rolloverGen).gen = ps.st.rolloverGen.gen := by
      rw [popKeepStep_def, hst_eq]; dsimp only; split_ifs <;> rfl
    have hgen_b : ∀ v_any : Fin d → ℤ,
        (bfsPopStep T_2 v_any kδ ps.bfs.rolloverGen).gen = ps.bfs.rolloverGen.gen :=
      fun v_any ↦ bfsPopStep_gen T_2 v_any kδ ps.bfs.rolloverGen
    have his_root_eq : ps.bfs.rolloverGen.isRoot = u.isEmpty :=
      BFSSeqState.isRoot_eq_isEmpty_of_q_cur hbfs_eq
    have hc₀_inv : u ≠ [] → nextAnchorComp kδ.2 ps = ps.c₀ := fun hu ↦
      nextAnchorComp_of_not_root kδ.2 (by rw [his_root_eq]; simp [hu])
    have hv_inv : u ≠ [] → (if ps.bfs.rolloverGen.isRoot then
        targetV (nextAnchorComp kδ.2 ps) else ps.vTarget) = ps.vTarget := fun hu ↦ by
      rw [his_root_eq]; simp [hu]
    have hq_cur_st : (popKeepStep kδ.1 σ ps.st.rolloverGen).Q_cur = st_rest := by
      rw [popKeepStep_def, hst_eq]; dsimp only
      split_ifs
      · rfl
      · exact List.erase_of_not_mem hno_rest
    have hq_cur_bfs : ∀ v_any : Fin d → ℤ,
        (bfsPopStep T_2 v_any kδ ps.bfs.rolloverGen).q_cur = bfs_rest := fun v_any ↦ by
      rw [bfsPopStep_def, hbfs_eq]
    obtain ⟨hr_gen, hr_gle, hr_clen, hr_nlen, hr_ccomp, hr_ncomp, hr_nne, hr_nilroot,
      hr_rootnext, hr_tsync⟩ := hlock_r
    have hrest_ne_nil : ∀ p ∈ bfs_rest, p.1 ≠ [] := fun p hp hp0 ↦ by
      have hp_mem : p ∈ ps.bfs.rolloverGen.q_cur := hbfs_eq ▸ List.mem_cons_of_mem _ hp
      have hnil := (hr_nilroot p hp_mem hp0).1
      rw [hbfs_eq] at hnil
      have hnil' : bfs_rest = [] := (List.cons.inj hnil).2
      simp [hnil'] at hp
    have hv_eq_target : (if ps.bfs.rolloverGen.isRoot then
          targetV (nextAnchorComp kδ.2 ps) else ps.vTarget) =
        targetV (nextAnchorComp kδ.2 ps) := by
      by_cases hu : u = []
      · simp [his_root_eq, hu]
      · rw [hv_inv hu, hc₀_inv hu]
        refine hr_tsync fun p hp hp0 ↦ ?_
        rw [hbfs_eq, List.mem_cons] at hp
        rcases hp with rfl | hpr
        · exact hu hp0
        · exact hrest_ne_nil p hpr hp0
    have hcur_comp_rest : ∀ p ∈ st_rest.zip bfs_rest,
        p.2.1 = [] ∨ p.1.1.1 = nextAnchorComp kδ.2 ps +
          ProbabilityTheory.intToTorus (L := k) p.2.2 := by
      intro p hp
      have hp_mem : p ∈ ps.st.rolloverGen.Q_cur.zip ps.bfs.rolloverGen.q_cur := by
        rw [hst_eq, hbfs_eq, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp
      by_cases hu : u = []
      · have hnil := (hr_nilroot (u, parentPos) (hbfs_eq ▸ List.mem_cons_self) hu).1
        rw [hbfs_eq] at hnil; cases hnil; simp at hp
      · rw [hc₀_inv hu]; exact hr_ccomp p hp_mem
    have hcurnil_rest : ∀ p ∈ bfs_rest, p.1 = [] →
        bfs_rest = [([], 0)] ∧ st_rest = [h_root] := fun p hp hp0 ↦
      (hrest_ne_nil p hp hp0).elim
    have hreach_old : ps.bfs.reached = false := by
      by_contra hrt
      have h1 := hdone_f
      simp [BFSSeqState.done_def, Bool.eq_true_of_not_eq_false hrt] at h1
    by_cases hk1 : 1 ≤ kδ.1
    · obtain ⟨hne, hnotV, hstep_le, hcomp_eq⟩ := hcoup' hk1
      have hfresh : σ h' ≠ h' ∧ (σ h').1 ∉ ps.st.rolloverGen.V_seen := ⟨hne, hnotV⟩
      have hdeg_le : kδ.1 ≤ deg (σ h').1 - 1 := by
        have := hstep_le
        rw [stepOffspring_def, ite_eq_left_iff.mpr fun h ↦ absurd hfresh h] at this
        exact this.trans (min_le_left _ _)
      have htake_len : ((vertexHalfEdgesOther deg (σ h')).take kδ.1).length = kδ.1 := by
        rw [List.length_take, length_vertexHalfEdgesOther]; exact min_eq_left hdeg_le
      have hq_next_st : (popKeepStep kδ.1 σ ps.st.rolloverGen).Q_next =
          ps.st.rolloverGen.Q_next ++ (vertexHalfEdgesOther deg (σ h')).take kδ.1 := by
        rw [popKeepStep_def, hst_eq]; dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hfresh h]
      have hc_new : (σ h').1.1 = nextAnchorComp kδ.2 ps +
          ProbabilityTheory.intToTorus (L := k) (if u = [] then 0 else parentPos + kδ.2) := by
        by_cases hu : u = []
        · have hzero : ProbabilityTheory.intToTorus (L := k) (0 : Fin d → ℤ) = 0 := by
            ext r; simp
          have hr_t : ps.bfs.rolloverGen.isRoot = true := by rw [his_root_eq, hu]; rfl
          rw [nextAnchorComp_of_root kδ.2 hr_t hst_eq, ite_eq_left_iff.mpr (by simp [hu]),
            hzero, add_zero, hcomp_eq]
        · have hh'_c : h'.1.1 = ps.c₀ + ProbabilityTheory.intToTorus (L := k) parentPos := by
            have h1 := hr_ccomp (h', (u, parentPos))
              (by rw [hst_eq, hbfs_eq]; exact List.mem_cons_self)
            exact h1.resolve_left hu
          rw [hc₀_inv hu, ite_eq_right_iff.mpr (by simp [hu]), hcomp_eq, hh'_c, add_assoc]
          congr 1; ext r; simp
      refine
        { gen_eq := hgen_s.trans (hr_gen.trans (hgen_b _).symm)
          gen_le := hgen_s ▸ hr_gle
          cur_len := by rw [hq_cur_st, hq_cur_bfs, hrest_len]
          next_len := by
            rw [hq_next_st, bfsPopStep_def, hbfs_eq]; dsimp only
            rw [List.length_append, List.length_append, htake_len, List.length_map,
              List.length_range, hr_nlen]
          cur_comp := fun p hp ↦ by
            rw [hq_cur_st, hq_cur_bfs] at hp; exact hcur_comp_rest p hp
          next_comp := fun p hp ↦ by
            rw [hq_next_st, bfsPopStep_def, hbfs_eq] at hp; dsimp only at hp
            rw [List.zip_append hr_nlen, List.mem_append] at hp
            rcases hp with h_old | h_new
            · by_cases hu : u = []
              · have hn0 := hr_rootnext (u, parentPos) (hbfs_eq ▸ List.mem_cons_self) hu
                rw [hn0, List.zip_nil_right] at h_old; simp at h_old
              · rw [hc₀_inv hu]; exact hr_ncomp p h_old
            · obtain ⟨hp1, hp2⟩ := List.of_mem_zip h_new
              have hp1' := (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_take hp1)).1
              simp only [List.mem_map] at hp2
              rcases hp2 with ⟨_, _, hj⟩
              rw [← hj]
              exact (congrArg Prod.fst hp1').trans hc_new
          next_ne_nil := fun p hp ↦ by
            rw [bfsPopStep_def, hbfs_eq] at hp; dsimp only at hp
            rcases List.mem_append.mp hp with h_old | h_new
            · exact hr_nne p h_old
            · simp only [List.mem_map] at h_new
              rcases h_new with ⟨j, _, rfl⟩; simp
          cur_nil_only_root := fun p hp hp0 ↦ (hrest_ne_nil p (by rwa [hq_cur_bfs] at hp) hp0).elim
          root_next_nil := fun p hp hp0 ↦ (hrest_ne_nil p (by rwa [hq_cur_bfs] at hp) hp0).elim
          target_sync := fun _ ↦ hv_eq_target
          next_notMem_V_seen := fun h hh ↦ by
            rw [hq_next_st, List.mem_append] at hh
            rcases hh with h_old | h_new
            · exact hq_next_not h h_old
            · have hh1 := (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_take h_new)).1
              intro hV; apply hfresh.2
              rw [hV_r_eq, ← hh1]; exact hVs_sub hV
          reached_witness := fun hr ↦ by
            rw [bfsPopStep_def, hbfs_eq] at hr; dsimp only at hr
            rw [BFSSeqState.rolloverGen_reached, hreach_old, Bool.false_or,
              decide_eq_true_eq] at hr
            obtain ⟨hu, _, hpos, _⟩ := hr
            have hne_take : (vertexHalfEdgesOther deg (σ h')).take kδ.1 ≠ [] := by
              rw [← List.length_pos_iff_ne_nil, htake_len]; omega
            obtain ⟨h_w, _, h_w_eq⟩ := List.ne_nil_iff_exists_cons.mp hne_take
            have h_w_mem : h_w ∈ (popKeepStep kδ.1 σ ps.st.rolloverGen).Q_next := by
              rw [hq_next_st, List.mem_append]
              exact .inr (h_w_eq ▸ List.mem_cons_self)
            have h_w1 : h_w.1 = (σ h').1 :=
              (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_take (h_w_eq ▸ List.mem_cons_self))).1
            refine ⟨h_w, h_w_mem, ?_⟩
            rw [h_w1, hc_new, hpos] }
    · have hk0 : kδ.1 = 0 := by omega
      have hq_next_st : (popKeepStep kδ.1 σ ps.st.rolloverGen).Q_next =
          ps.st.rolloverGen.Q_next := by
        rw [popKeepStep_def, hst_eq, hk0]; dsimp only
        split_ifs
        · simp
        · exact List.erase_of_not_mem hno_next
      refine
        { gen_eq := hgen_s.trans (hr_gen.trans (hgen_b _).symm)
          gen_le := hgen_s ▸ hr_gle
          cur_len := by rw [hq_cur_st, hq_cur_bfs, hrest_len]
          next_len := by
            rw [hq_next_st, bfsPopStep_def, hbfs_eq, hk0]; dsimp only
            simp [hr_nlen]
          cur_comp := fun p hp ↦ by
            rw [hq_cur_st, hq_cur_bfs] at hp; exact hcur_comp_rest p hp
          next_comp := fun p hp ↦ by
            rw [hq_next_st, bfsPopStep_def, hbfs_eq, hk0] at hp; dsimp only at hp
            simp only [List.range_zero, List.map_nil, List.append_nil] at hp
            by_cases hu : u = []
            · have hn0 := hr_rootnext (u, parentPos) (hbfs_eq ▸ List.mem_cons_self) hu
              rw [hn0, List.zip_nil_right] at hp; simp at hp
            · rw [hc₀_inv hu]; exact hr_ncomp p hp
          next_ne_nil := fun p hp ↦ by
            rw [bfsPopStep_def, hbfs_eq, hk0] at hp; dsimp only at hp
            simp only [List.range_zero, List.map_nil, List.append_nil] at hp
            exact hr_nne p hp
          cur_nil_only_root := fun p hp hp0 ↦ (hrest_ne_nil p (by rwa [hq_cur_bfs] at hp) hp0).elim
          root_next_nil := fun p hp hp0 ↦ (hrest_ne_nil p (by rwa [hq_cur_bfs] at hp) hp0).elim
          target_sync := fun _ ↦ hv_eq_target
          next_notMem_V_seen := fun h hh ↦ hq_next_not h (hq_next_st ▸ hh)
          reached_witness := fun hr ↦ by
            rw [bfsPopStep_def, hbfs_eq, hk0] at hr; dsimp only at hr
            rw [BFSSeqState.rolloverGen_reached, hreach_old, Bool.false_or,
              decide_eq_true_eq] at hr
            exact absurd hr.2.2.2 (by decide) }

private lemma finset_card_sdiff_le_stm {α : Type*} [DecidableEq α] (X Y Z : Finset α) :
    #(Z \ X) ≤ #(Z \ Y) + #(Y \ X) :=
  (Finset.card_le_card fun a ha ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_union] at ha ⊢
    by_cases haY : a ∈ Y
    · exact .inr ⟨haY, ha.2⟩
    · exact .inl ⟨ha.1, haY⟩).trans (Finset.card_union_le _ _)

theorem runSubtreeProbe_spec {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (T_2 B_max : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (stepChoice : ℕ → SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) →
      ℕ × (Fin d → ℤ))
    (hB : ∀ t (ps : SubtreeProbeState deg) σ, (stepChoice t ps σ).1 ≤ B_max)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {h_root : SimpleGraph.HalfEdge deg} {st_init : StubState deg}
    (hinv₀ : StubInv st_init) (hagr₀ : AgreesOn st_init.A st_init.f σ)
    (hmem₀ : h_root ∈ (pauseStubState st_init).Q_abandoned)
    (hcoup : ∀ t (ps : SubtreeProbeState deg), ps.hit = false → ps.bfs.done T_2 = false →
      match ps.st.rolloverGen.Q_cur with
      | [] => True
      | h' :: _ => 1 ≤ (stepChoice t ps σ).1 →
        σ h' ≠ h' ∧ (σ h').1 ∉ ps.st.rolloverGen.V_seen ∧
        (stepChoice t ps σ).1 ≤ stepOffspring deg σ ps.st.rolloverGen.A
          ps.st.rolloverGen.V_seen B_max h' ∧
        (σ h').1.1 = h'.1.1 + ProbabilityTheory.intToTorus (L := k) (stepChoice t ps σ).2)
    (n : ℕ) :
    let st_r0 := initSubtreeRoot st_init h_root
    let ps₀ := SubtreeProbeState.init st_r0 h_root
    let ps_n := runSubtreeProbe T_2 targetV stepChoice σ ps₀ n
    StubInv ps_n.st ∧ StubCompInv σ h_root.1 ps_n.st ∧
      st_init.A ⊆ ps_n.st.A ∧ st_init.V_seen ⊆ ps_n.st.V_seen ∧
      #(ps_n.st.A \ st_init.A) ≤ 2 * n ∧ #(ps_n.st.V_seen \ st_init.V_seen) ≤ n ∧
      AgreesOn st_init.A st_init.f ps_n.st.f ∧ AgreesOn ps_n.st.A ps_n.st.f σ ∧
      (∀ x ∈ ps_n.st.V_seen \ st_init.V_seen,
        ProbabilityTheory.torusLeeDist h_root.1.1 x.1 ≤ T_2 + 1) ∧
      (ps_n.hit = false → SubtreeLockstepInv T_2 targetV h_root st_r0 ps_n) := by
  have hQ_r0 : (initSubtreeRoot st_init h_root).Q_cur = [h_root] := by
    rw [initSubtreeRoot_of_mem hmem₀]
  have hQn_r0 : (initSubtreeRoot st_init h_root).Q_next = [] := initSubtreeRoot_Q_next _ _
  have hgen_r0 : (initSubtreeRoot st_init h_root).gen = 0 := initSubtreeRoot_gen _ _
  have hinv_r0 : StubInv (initSubtreeRoot st_init h_root) := hinv₀.initSubtreeRoot h_root
  have hcinv_r0 : StubCompInv σ h_root.1 (initSubtreeRoot st_init h_root) :=
    stubCompInv_initSubtreeRoot hagr₀ hmem₀
  induction n with
  | zero =>
    dsimp only
    refine ⟨hinv_r0, hcinv_r0, by simp, by simp, by simp, by simp,
      agreesOn_iff.mpr (fun _ _ ↦ by simp), by simpa using hagr₀,
      fun _ h ↦ by simp at h,
      fun _ ↦ subtreeLockstepInv_init T_2 targetV hQ_r0 hQn_r0 hgen_r0⟩
  | succ n ih =>
    dsimp only at ih ⊢
    let ps_n := runSubtreeProbe T_2 targetV stepChoice σ
      (SubtreeProbeState.init (initSubtreeRoot st_init h_root) h_root) n
    obtain ⟨hi, hci, hA_sub, hV_sub, hAc, hVc, hA_old, hA_cur, hdist, hlock_fn⟩ := ih
    change #(ps_n.st.A \ st_init.A) ≤ 2 * n at hAc
    change #(ps_n.st.V_seen \ st_init.V_seen) ≤ n at hVc
    rw [runSubtreeProbe_succ, probeStepWith_def]
    by_cases hhit : ps_n.hit = false
    · have hlock := hlock_fn hhit
      have hsub := subtreeProbeStep_invariant T_2 B_max targetV
        (stepChoice n ps_n σ) (hB n ps_n σ) hallow ps_n hi hci (by simpa using hV_sub) hlock
        (fun h1 h2 ↦ hcoup n ps_n h1 h2)
      refine ⟨hsub.1, hsub.2.1, hA_sub.trans hsub.2.2.1, hV_sub.trans hsub.2.2.2.1, ?_, ?_,
        agreesOn_iff.mpr fun x hx ↦ (agreesOn_iff.mp hsub.2.2.2.2.2.2.1 x
          (hA_sub hx)).trans (agreesOn_iff.mp hA_old x hx),
        hsub.2.2.2.2.2.2.2.1, fun x hx ↦ ?_, hsub.2.2.2.2.2.2.2.2.2.2.2⟩
      · change #((subtreeProbeStep T_2 targetV (stepChoice n ps_n σ) σ ps_n).st.A \ st_init.A) ≤
          2 * (n + 1)
        exact (finset_card_sdiff_le_stm st_init.A ps_n.st.A _).trans
          (by have := hsub.2.2.2.2.1; omega)
      · change #((subtreeProbeStep T_2 targetV (stepChoice n ps_n σ) σ ps_n).st.V_seen \
            st_init.V_seen) ≤ n + 1
        exact (finset_card_sdiff_le_stm st_init.V_seen ps_n.st.V_seen _).trans
          (by have := hsub.2.2.2.2.2.1; omega)
      · by_cases hx_old : x ∈ ps_n.st.V_seen
        · exact hdist x (Finset.mem_sdiff.mpr ⟨hx_old, (Finset.mem_sdiff.mp hx).2⟩)
        · exact hsub.2.2.2.2.2.2.2.2.1 x
            (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx_old⟩)
    · have hht : ps_n.hit = true := Bool.eq_true_of_not_eq_false hhit
      have hfrozen : subtreeProbeStep T_2 targetV (stepChoice n ps_n σ) σ ps_n = ps_n := by
        rw [subtreeProbeStep_def, ite_eq_left_iff.mpr fun h ↦ absurd (by simp [hht]) h]
      rw [hfrozen]
      exact ⟨hi, hci, hA_sub, hV_sub, hAc.trans (by omega), hVc.trans (by omega),
        hA_old, hA_cur, hdist, fun h ↦ absurd h (by simp [hht])⟩

theorem probeStepWith_congr_of_eqOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (choice : SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) → ℕ × (Fin d → ℤ))
    {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)} {ps : SubtreeProbeState deg}
    (hchoice : ps.hit = false → ps.bfs.done T_2 = false →
      match ps.st.rolloverGen.Q_cur with
      | [] => choice ps σ' = choice ps σ
      | h' :: _ => σ' h' = σ h' → choice ps σ' = choice ps σ)
    (heq : ∀ x ∈ (probeStepWith T_2 targetV choice σ ps).st.A, σ' x = σ x) :
    probeStepWith T_2 targetV choice σ' ps = probeStepWith T_2 targetV choice σ ps := by
  by_cases hstop : ps.hit || ps.bfs.done T_2
  · simp only [probeStepWith_def, subtreeProbeStep_def, hstop, ↓reduceIte]
  have hstop_f : (ps.hit || ps.bfs.done T_2) = false := Bool.eq_false_iff.mpr hstop
  have hhit_f : ps.hit = false := (Bool.or_eq_false_iff.mp hstop_f).1
  have hdone_f : ps.bfs.done T_2 = false := (Bool.or_eq_false_iff.mp hstop_f).2
  cases hQ : ps.st.rolloverGen.Q_cur with
  | nil =>
    have hchoice_eq : choice ps σ' = choice ps σ := by
      have hc := hchoice hhit_f hdone_f
      simpa [hQ] using hc
    simp only [probeStepWith_def, subtreeProbeStep_def, hstop_f, Bool.false_eq_true, ↓reduceIte,
      hchoice_eq]
    rw [popKeepStep_eq_of_head_eq (choice ps σ).1 (σ := σ) (σ' := σ')
        (fun _ _ h ↦ absurd (hQ.symm.trans h) (by simp)),
      hitStep_def, hitStep_def, hQ]
  | cons h' rest =>
    have hh'_mem : h' ∈ (probeStepWith T_2 targetV choice σ ps).st.A := by
      rw [probeStepWith_def, subtreeProbeStep_def, ite_eq_right_iff.mpr (by simp [hstop_f])]
      dsimp only; rw [popKeepStep_def, hQ]; dsimp only
      split_ifs <;> exact Finset.mem_insert_self _ _
    have hσeq : σ' h' = σ h' := heq h' hh'_mem
    have hchoice_eq : choice ps σ' = choice ps σ := by
      have hc := hchoice hhit_f hdone_f
      rw [hQ] at hc
      exact hc hσeq
    simp only [probeStepWith_def, subtreeProbeStep_def, hstop_f, Bool.false_eq_true, ↓reduceIte,
      hchoice_eq]
    rw [popKeepStep_eq_of_head_eq (choice ps σ).1 (σ := σ) (σ' := σ') (fun _ _ h ↦ by
      rw [hQ] at h; cases h; exact hσeq), hitStep_def, hitStep_def, hQ]
    dsimp only; rw [hσeq]

theorem runSubtreeProbe_A_mono {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (stepChoice : ℕ → SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) →
      ℕ × (Fin d → ℤ))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (ps₀ : SubtreeProbeState deg)
    {a b : ℕ} (hab : a ≤ b) :
    (runSubtreeProbe T_2 targetV stepChoice σ ps₀ a).st.A ⊆
      (runSubtreeProbe T_2 targetV stepChoice σ ps₀ b).st.A := by
  induction b, hab using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k _ ih =>
    refine ih.trans ?_
    rw [runSubtreeProbe_succ, probeStepWith_def, subtreeProbeStep_def]
    by_cases hs : (runSubtreeProbe T_2 targetV stepChoice σ ps₀ k).hit ||
        (runSubtreeProbe T_2 targetV stepChoice σ ps₀ k).bfs.done T_2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      dsimp only
      exact (A_subset_popKeepStep _ σ _).trans' (by simp)

theorem runSubtreeProbe_hit_mono {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (stepChoice : ℕ → SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) →
      ℕ × (Fin d → ℤ))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (ps₀ : SubtreeProbeState deg)
    {a b : ℕ} (hab : a ≤ b)
    (h : (runSubtreeProbe T_2 targetV stepChoice σ ps₀ a).hit = true) :
    (runSubtreeProbe T_2 targetV stepChoice σ ps₀ b).hit = true := by
  induction hab with
  | refl => exact h
  | step _ ih =>
    rw [runSubtreeProbe_succ, probeStepWith_def, subtreeProbeStep_def,
      ite_eq_left_iff.mpr fun hc ↦ absurd (by simp [ih]) hc]
    exact ih

theorem runSubtreeProbe_congr_of_eqOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (stepChoice : ℕ → SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) →
      ℕ × (Fin d → ℤ))
    (hchoice : ∀ t (ps : SubtreeProbeState deg) σ σ', ps.hit = false → ps.bfs.done T_2 = false →
      match ps.st.rolloverGen.Q_cur with
      | [] => stepChoice t ps σ' = stepChoice t ps σ
      | h' :: _ => σ' h' = σ h' → stepChoice t ps σ' = stepChoice t ps σ)
    {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)} {ps₀ : SubtreeProbeState deg} (n : ℕ)
    (heq : ∀ x ∈ (runSubtreeProbe T_2 targetV stepChoice σ ps₀ n).st.A, σ' x = σ x) :
    runSubtreeProbe T_2 targetV stepChoice σ' ps₀ n =
      runSubtreeProbe T_2 targetV stepChoice σ ps₀ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have heq_n : ∀ x ∈ (runSubtreeProbe T_2 targetV stepChoice σ ps₀ n).st.A, σ' x = σ x :=
      fun x hx ↦ heq x (runSubtreeProbe_A_mono T_2 targetV stepChoice σ ps₀ (Nat.le_succ n) hx)
    rw [runSubtreeProbe_succ, runSubtreeProbe_succ, ih heq_n]
    exact probeStepWith_congr_of_eqOn T_2 targetV (stepChoice n)
      (fun h1 h2 ↦ hchoice n _ _ _ h1 h2) heq

theorem runSubtreeProbe_congr_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (stepChoice : ℕ → SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) →
      ℕ × (Fin d → ℤ))
    (hchoice : ∀ t (ps : SubtreeProbeState deg) σ σ', ps.hit = false → ps.bfs.done T_2 = false →
      match ps.st.rolloverGen.Q_cur with
      | [] => stepChoice t ps σ' = stepChoice t ps σ
      | h' :: _ => σ' h' = σ h' → stepChoice t ps σ' = stepChoice t ps σ)
    {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)} {ps₀ : SubtreeProbeState deg} (n : ℕ)
    (hagr : AgreesOn (runSubtreeProbe T_2 targetV stepChoice σ ps₀ n).st.A
      (runSubtreeProbe T_2 targetV stepChoice σ ps₀ n).st.f σ)
    (hagr' : AgreesOn (runSubtreeProbe T_2 targetV stepChoice σ ps₀ n).st.A
      (runSubtreeProbe T_2 targetV stepChoice σ ps₀ n).st.f σ') :
    runSubtreeProbe T_2 targetV stepChoice σ' ps₀ n =
      runSubtreeProbe T_2 targetV stepChoice σ ps₀ n :=
  runSubtreeProbe_congr_of_eqOn T_2 targetV stepChoice hchoice n fun x hx ↦
    (agreesOn_iff.mp hagr' x hx).trans (agreesOn_iff.mp hagr x hx).symm

theorem runSubtreeProbe_bfs_eq_runBFSTrace_of_not_hit {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (stepChoice : ℕ → SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) →
      ℕ × (Fin d → ℤ))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) {st_r0 : StubState deg}
    {h_root : SimpleGraph.HalfEdge deg} (hQc : st_r0.Q_cur = [h_root])
    (n : ℕ) (hnot : (runSubtreeProbe T_2 targetV stepChoice σ
      (SubtreeProbeState.init st_r0 h_root) n).hit = false) :
    let ps₀ := SubtreeProbeState.init st_r0 h_root
    let seq : ℕ → ℕ × (Fin d → ℤ) :=
      fun t ↦ stepChoice t (runSubtreeProbe T_2 targetV stepChoice σ ps₀ t) σ
    let v₀ := targetV (h_root.1.1 + ProbabilityTheory.intToTorus (L := k) (seq 0).2)
    (runSubtreeProbe T_2 targetV stepChoice σ ps₀ n).bfs = runBFSTrace T_2 v₀ seq n ∧
    (1 ≤ n →
      (runSubtreeProbe T_2 targetV stepChoice σ ps₀ n).c₀ =
        h_root.1.1 + ProbabilityTheory.intToTorus (L := k) (seq 0).2 ∧
      (runSubtreeProbe T_2 targetV stepChoice σ ps₀ n).vTarget = v₀ ∧
      (∀ p ∈ (runSubtreeProbe T_2 targetV stepChoice σ ps₀ n).bfs.q_cur, p.1 ≠ []) ∧
      (∀ p ∈ (runSubtreeProbe T_2 targetV stepChoice σ ps₀ n).bfs.q_next, p.1 ≠ [])) := by
  dsimp only
  let ps₀ := SubtreeProbeState.init st_r0 h_root
  let seq : ℕ → ℕ × (Fin d → ℤ) :=
    fun t ↦ stepChoice t (runSubtreeProbe T_2 targetV stepChoice σ ps₀ t) σ
  let c₀_0 := h_root.1.1 + ProbabilityTheory.intToTorus (L := k) (seq 0).2
  let v₀ := targetV c₀_0
  have hinv_t : ∀ t ≤ n,
      (runSubtreeProbe T_2 targetV stepChoice σ ps₀ t).bfs = runBFSTrace T_2 v₀ seq t ∧
      (1 ≤ t →
        (runSubtreeProbe T_2 targetV stepChoice σ ps₀ t).c₀ = c₀_0 ∧
        (runSubtreeProbe T_2 targetV stepChoice σ ps₀ t).vTarget = v₀ ∧
        (∀ p ∈ (runSubtreeProbe T_2 targetV stepChoice σ ps₀ t).bfs.q_cur, p.1 ≠ []) ∧
        (∀ p ∈ (runSubtreeProbe T_2 targetV stepChoice σ ps₀ t).bfs.q_next, p.1 ≠ [])) := by
    intro t ht
    induction t with
    | zero => exact ⟨rfl, fun h ↦ by omega⟩
    | succ t ih =>
      obtain ⟨hbfs_t, hpos_t⟩ := ih (Nat.le_of_succ_le ht)
      have hhit_t : (runSubtreeProbe T_2 targetV stepChoice σ ps₀ t).hit = false := by
        by_contra hc
        have ht' := Bool.eq_true_of_not_eq_false hc
        have hn' := runSubtreeProbe_hit_mono T_2 targetV stepChoice σ ps₀
          (Nat.le_of_succ_le ht) ht'
        simp [ps₀, hnot] at hn'
      rw [runSubtreeProbe_succ, probeStepWith_def, subtreeProbeStep_def, runBFSTrace_succ,
        bfsStep_def]
      cases hdone : (runSubtreeProbe T_2 targetV stepChoice σ ps₀ t).bfs.done T_2
      · rw [ite_eq_right_iff.mpr (by simp [hhit_t]),
          ite_eq_right_iff.mpr (by simp [← hbfs_t, hdone])]
        cases t with
        | zero =>
          have hst_r : st_r0.rolloverGen = st_r0 := by
            rw [StubState.rolloverGen_def, ite_eq_right_iff.mpr fun h ↦ by
              have h1 := h.1; simp [hQc] at h1]
          have hbfs_r : (BFSSeqState.init d).rolloverGen = BFSSeqState.init d := by
            rw [BFSSeqState.rolloverGen_def, ite_eq_right_iff.mpr fun h ↦ by
              have h1 := h.1; simp [BFSSeqState.init_def] at h1]
          have hroot_r : ps₀.bfs.rolloverGen.isRoot = true := by
            dsimp only [ps₀]; rw [SubtreeProbeState.init_bfs, hbfs_r]; rfl
          have hq_r0 : ps₀.st.rolloverGen.Q_cur = [h_root] := by
            dsimp only [ps₀]; rw [SubtreeProbeState.init_st, hst_r, hQc]
          have hc0_r : nextAnchorComp (stepChoice 0 ps₀ σ).2 ps₀ = c₀_0 := by
            rw [nextAnchorComp_of_root _ hroot_r hq_r0]; rfl
          dsimp only [seq]
          rw [runSubtreeProbe_zero, hroot_r, ite_eq_left_iff.mpr (by simp), hc0_r]
          dsimp only [ps₀]
          rw [SubtreeProbeState.init_bfs, runBFSTrace_zero, hbfs_r]
          refine ⟨rfl, fun _ ↦ ⟨rfl, rfl, fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
          · rw [bfsPopStep_def, BFSSeqState.init_def] at hp
            simp at hp
          · rw [bfsPopStep_def, BFSSeqState.init_def] at hp
            dsimp only at hp
            simp only [List.mem_append, List.not_mem_nil, List.mem_map, false_or] at hp
            rcases hp with ⟨_, _, rfl⟩; simp
        | succ m =>
          obtain ⟨hc_m, hv_m, hcur_m, hnext_m⟩ := hpos_t (Nat.succ_pos m)
          have hcur_r : ∀ p ∈ (runSubtreeProbe T_2 targetV stepChoice σ ps₀
              (m + 1)).bfs.rolloverGen.q_cur, p.1 ≠ [] := fun p hp ↦ by
            rw [BFSSeqState.rolloverGen_def] at hp; split_ifs at hp
            · exact hnext_m p hp
            · exact hcur_m p hp
          have hnext_r : ∀ p ∈ (runSubtreeProbe T_2 targetV stepChoice σ ps₀
              (m + 1)).bfs.rolloverGen.q_next, p.1 ≠ [] := fun p hp ↦ by
            rw [BFSSeqState.rolloverGen_def] at hp; split_ifs at hp
            · simp at hp
            · exact hnext_m p hp
          have his_root : (runSubtreeProbe T_2 targetV stepChoice σ ps₀
              (m + 1)).bfs.rolloverGen.isRoot = false :=
            BFSSeqState.isRoot_eq_false_of_forall hcur_r
          dsimp only
          rw [his_root, nextAnchorComp_of_not_root _ his_root, ite_eq_right_iff.mpr (by simp),
            hc_m, hv_m, ← hbfs_t]
          refine ⟨rfl, fun _ ↦ ⟨rfl, rfl, fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
          · rw [bfsPopStep_def] at hp
            cases hq : (runSubtreeProbe T_2 targetV stepChoice σ ps₀
                (m + 1)).bfs.rolloverGen.q_cur with
            | nil => simp [hq] at hp
            | cons q rest =>
              rw [hq] at hp; exact hcur_r p (hq ▸ List.mem_cons_of_mem _ hp)
          · rw [bfsPopStep_def] at hp
            cases hq : (runSubtreeProbe T_2 targetV stepChoice σ ps₀
                (m + 1)).bfs.rolloverGen.q_cur with
            | nil => rw [hq] at hp; exact hnext_r p hp
            | cons q rest =>
              rw [hq] at hp; dsimp only at hp
              rcases List.mem_append.mp hp with h_old | h_new
              · exact hnext_r p h_old
              · simp only [List.mem_map] at h_new; rcases h_new with ⟨j, _, rfl⟩; simp
      · rw [← hbfs_t, hdone, Bool.or_true, ite_eq_left_iff.mpr (by simp),
          ite_eq_left_iff.mpr (by simp)]
        refine ⟨rfl, fun _ ↦ ?_⟩
        cases t with
        | zero => simp [ps₀, BFSSeqState.done_def, BFSSeqState.init_def] at hdone
        | succ m => exact hpos_t (Nat.succ_pos m)
  exact hinv_t n le_rfl

end LockstepSubtreeProbe

end Papers.arxiv_2108_04112

