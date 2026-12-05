module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Khan, "Optimal Construction of
   Hierarchical Overlap Graphs", arXiv:2102.02873, https://arxiv.org/abs/2102.02873. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02873.WordRAMLayout
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Computability.WordRAM.Realization.WhileAbsorb
import CslibFrontier.Tactic.Realize

/-!
# Word-RAM Suffix-List Construction (`buildLListsProg`, Algorithm 1)

This module realizes and verifies Phase 2 of Algorithm 1 (`\label{alg:mainHOG}`,
`\label{thm:mainHOG}`, `main.tex:170-181, 200`): scanning all trie nodes `x < n` and tracing
Aho–Corasick failure chains from every pattern node to populate the suffix lists `ℒ_y`
(`lHead`, `lPat`, `lNext`) in at most `2 * n + 5 * ‖P‖` memory operations and `≤ ‖P‖ + 1` arena
slots.

## Main definitions

* `Papers.«arxiv-2102.02873».failChain`, `lMemList`: failure chain and descending suffix lists
  `ℒ_y` matching the memory layout.
* `Papers.«arxiv-2102.02873».WalkFailEnv`, `WalkFailState`, `WalkFailArgs`, `walkFailProg`,
  `WalkFailSafe`: inner failure-chain traversal loop.
* `Papers.«arxiv-2102.02873».BuildLEnv`, `BuildLState`, `buildLListsProg`, `BuildLListsSafe`:
  outer suffix-list builder over all trie nodes.

## Main results

* `Papers.«arxiv-2102.02873».suffixListValid_lMemList`: `lMemList T` satisfies
  `SuffixListValid T`.
* `Papers.«arxiv-2102.02873».buildLListsProg_realizes`: Word-RAM realization certificate.
* `Papers.«arxiv-2102.02873».buildLListsProg_spec`: exact `ArenaListMem` representation of
  `lMemList T` in `≤ 2 * n + 5 * ‖P‖` memory operations.
-/

public section

namespace Papers.arxiv_2102_02873

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.AhoCorasick
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Failure-chain model and descending suffix lists `lMemList` -/

/-- Exact failure-link chain starting at `y` (inclusive while `y ≠ root`, fuel-bounded by `k`). -/
def failChain {α : Type*} (T : ACTrieRep α) : ℕ → Fin T.numStates → List (Fin T.numStates)
  | 0, _ => []
  | k + 1, y => if y = T.root then [] else y :: failChain T k (T.fail y)

private theorem fail_root_eq {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) : T.fail T.root = T.root := by
  have h := hT.str_fail T.root
  rw [hT.str_root, failure_nil] at h
  exact hT.str_eq_nil_iff.mp h

private theorem failChain_of_ge {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) :
    ∀ k₁ k₂ y, T.depth y ≤ k₁ → T.depth y ≤ k₂ → failChain T k₁ y = failChain T k₂ y
  | 0, k₂, y, h1, _ => by
    have hy : y = T.root := by
      by_contra hne; have := hT.depth_pos hne; omega
    subst hy; cases k₂ <;> simp [failChain]
  | k₁ + 1, 0, y, _, h2 => by
    have hy : y = T.root := by
      by_contra hne; have := hT.depth_pos hne; omega
    subst hy; simp [failChain]
  | k₁ + 1, k₂ + 1, y, h1, h2 => by
    by_cases hy : y = T.root
    · simp [failChain, hy]
    · simp only [failChain, hy, ↓reduceIte, List.cons.injEq, true_and]
      have hdf := hT.depth_fail_lt hy
      exact failChain_of_ge hT k₁ k₂ (T.fail y) (by omega) (by omega)

private theorem failChain_eq_failPathIdx {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) :
    ∀ k x, T.depth x ≤ k + 1 → failChain T k (T.fail x) = failPathIdx T (k + 1) x
  | 0, x, hk => by
    by_cases hx : x = T.root
    · subst hx; simp [failChain, failPathIdx_succ]
    · have hdf := hT.depth_fail_lt hx
      have hfx : T.fail x = T.root := by
        by_contra hne; have := hT.depth_pos hne; omega
      simp [failChain, failPathIdx_succ, hx, hfx]
  | k + 1, x, hk => by
    by_cases hx : x = T.root
    · subst hx
      simp [failChain, failPathIdx_succ, fail_root_eq hT]
    · rw [failPathIdx_succ, ite_eq_right hx, failChain]
      by_cases hfx : T.fail x = T.root
      · simp [hfx]
      · simp only [hfx, ↓reduceIte, List.cons.injEq, true_and]
        have hdf := hT.depth_fail_lt hx
        exact failChain_eq_failPathIdx hT k (T.fail x) (by omega)

theorem failChain_eq_nodeSuffixPath {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) (x : Fin T.numStates) :
    failChain T T.numStates (T.fail x) = nodeSuffixPath T x := by
  have hpos := T.numStates_pos
  have hdx := hT.depth_lt_numStates x
  have h1 : failChain T T.numStates (T.fail x) = failChain T (T.numStates - 1) (T.fail x) := by
    have hdf : T.depth (T.fail x) ≤ T.numStates - 1 := by
      by_cases hx : x = T.root
      · subst hx
        rw [fail_root_eq hT, hT.depth_root]; omega
      · have := hT.depth_fail_lt hx; omega
    exact failChain_of_ge hT T.numStates (T.numStates - 1) (T.fail x) (by omega) hdf
  rw [h1, ← failPathIdx_eq_nodeSuffixPath hT (k := T.numStates - 1 + 1) (by omega)]
  exact failChain_eq_failPathIdx hT (T.numStates - 1) x (by omega)

private theorem failChain_dep_le {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) :
    ∀ k y z, z ∈ failChain T k y → T.depth z ≤ T.depth y
  | 0, _, _, hz => by simp [failChain] at hz
  | k + 1, y, z, hz => by
    by_cases hy : y = T.root
    · simp [failChain, hy] at hz
    · simp only [failChain, hy, ↓reduceIte, List.mem_cons] at hz
      rcases hz with rfl | htail
      · exact le_rfl
      · exact (failChain_dep_le hT k (T.fail y) z htail).trans (hT.depth_fail_lt hy).le

private theorem failChain_nodup {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) :
    ∀ k y, (failChain T k y).Nodup
  | 0, _ => by simp [failChain]
  | k + 1, y => by
    by_cases hy : y = T.root
    · simp [failChain, hy]
    · simp only [failChain, hy, ↓reduceIte, List.nodup_cons]
      refine ⟨fun hmem => ?_, failChain_nodup hT k (T.fail y)⟩
      have h1 := failChain_dep_le hT k (T.fail y) y hmem
      have h2 := hT.depth_fail_lt hy
      omega

private theorem failChain_length_le {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) :
    ∀ k y, (failChain T k y).length ≤ T.depth y
  | 0, _ => by simp [failChain]
  | k + 1, y => by
    by_cases hy : y = T.root
    · simp [failChain, hy]
    · simp only [failChain, hy, ↓reduceIte, List.length_cons]
      have h1 := failChain_length_le hT k (T.fail y)
      have h2 := hT.depth_fail_lt hy
      omega

/-- Exact descending suffix list `ℒ_y` produced by scanning `x = 0, ..., n - 1` and prepending
each pattern `x` along `nodeSuffixPath T x`. -/
def lMemList {α : Type*} (T : ACTrieRep α) (y : Fin T.numStates) : List (Fin T.numStates) :=
  ((List.finRange T.numStates).filter
    (fun x => T.isPat x && decide (y ∈ nodeSuffixPath T x))).reverse

theorem suffixListValid_lMemList {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) :
    SuffixListValid T (lMemList T) where
  nodup y := List.nodup_reverse.mpr ((List.nodup_finRange _).filter _)
  root_empty := by
    simp only [lMemList, List.reverse_eq_nil_iff, List.filter_eq_nil_iff]
    intro x _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro _ hroot
    have hspec := (mem_nodeSuffixPath_iff hT x T.root).mp hroot
    exact hspec.1 rfl
  mem_iff y x := by
    simp [lMemList, mem_nodeSuffixPath_iff hT x y]

private def lMemListUpTo {α : Type*} (T : ACTrieRep α) (k : ℕ) (y : Fin T.numStates) :
    List (Fin T.numStates) :=
  ((List.finRange T.numStates).filter
    (fun x => decide (x.val < k) && T.isPat x && decide (y ∈ nodeSuffixPath T x))).reverse

private theorem lMemListUpTo_zero {α : Type*} (T : ACTrieRep α) (y : Fin T.numStates) :
    lMemListUpTo T 0 y = [] := by
  simp [lMemListUpTo]

private theorem lMemListUpTo_all {α : Type*} (T : ACTrieRep α) (y : Fin T.numStates) :
    lMemListUpTo T T.numStates y = lMemList T y := by
  dsimp only [lMemListUpTo, lMemList]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp [x.isLt]

private theorem lMemListUpTo_succ {α : Type*} (T : ACTrieRep α) {k : ℕ} (hk : k < T.numStates)
    (y : Fin T.numStates) :
    let x₀ : Fin T.numStates := ⟨k, hk⟩
    lMemListUpTo T (k + 1) y =
      if T.isPat x₀ && decide (y ∈ nodeSuffixPath T x₀) then
        x₀ :: lMemListUpTo T k y
      else lMemListUpTo T k y := by
  dsimp only [lMemListUpTo]
  set x₀ : Fin T.numStates := ⟨k, hk⟩
  have htake : ∀ q : Fin T.numStates → Bool,
      ((List.finRange T.numStates).take k).filter (fun x => decide (x.val < k + 1) && q x) =
      ((List.finRange T.numStates).take k).filter (fun x => decide (x.val < k) && q x) := by
    intro q
    refine List.filter_congr fun c hc => ?_
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hc
    have hilt : i < k := by
      rw [List.length_take, List.length_finRange] at hi
      omega
    have hlt : c.val < k := by
      rw [← hci, List.getElem_take, List.getElem_finRange]
      exact hilt
    simp [hlt, Nat.lt_succ_of_lt hlt]
  have hdrop : ∀ m, m ≤ k + 1 →
      ((List.finRange T.numStates).drop (k + 1)).filter
        (fun x => decide (x.val < m) && T.isPat x && decide (y ∈ nodeSuffixPath T x)) = [] := by
    intro m hm
    rw [List.filter_eq_nil_iff]
    intro c hc
    obtain ⟨i, _, hci⟩ := List.mem_iff_getElem.mp hc
    have hge : k + 1 ≤ c.val := by
      have hcval : c.val = k + 1 + i := by
        rw [← hci, List.getElem_drop, List.getElem_finRange]
        simp
      omega
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  conv_lhs => rw [finRange_split hk]
  conv_rhs => rw [finRange_split hk]
  simp only [List.filter_append, List.filter_cons, hdrop (k + 1) le_rfl,
    hdrop k (Nat.le_succ k)]
  have htake' :
      ((List.finRange T.numStates).take k).filter
        (fun x => decide (x.val < k + 1) && T.isPat x && decide (y ∈ nodeSuffixPath T x)) =
      ((List.finRange T.numStates).take k).filter
        (fun x => decide (x.val < k) && T.isPat x && decide (y ∈ nodeSuffixPath T x)) := by
    simpa only [Bool.and_assoc] using htake (fun x => T.isPat x && decide (y ∈ nodeSuffixPath T x))
  rw [htake']
  by_cases hp : T.isPat x₀ = true
  · by_cases hm : y ∈ nodeSuffixPath T x₀
    · simp [x₀, hp, hm]
    · simp [x₀, hp, hm]
  · have hpf : T.isPat x₀ = false := Bool.eq_false_iff.mpr hp
    simp [x₀, hpf]

/-! ## Word-RAM suffix-list builder and `realize` certificates -/

/-- Environment for walking one failure chain (`walkFailProg`). -/
structure WalkFailEnv where
  /-- Number of trie states `n`. -/
  n : ℕ
  /-- Suffix-list arena capacity `m = totLen + 1`. -/
  m : ℕ
  /-- Pattern node index `x` being prepended. -/
  x : ℕ

/-- Faithful 3-word encoding of `WalkFailEnv`. -/
word_enc_structure encWalkFailEnv : WalkFailEnv where
  n : wordWords, m : wordWords, x : wordWords

/-- Registered `WordEncoding` for `WalkFailEnv`. -/
instance : WordEncoding WalkFailEnv := ⟨3, encWalkFailEnv⟩

/-- Loop state for walking one failure chain (`walkFailProg`). -/
structure WalkFailState where
  /-- Current node `y` on the failure chain (`0` terminates). -/
  y : ℕ
  /-- Next free arena slot `lFree`. -/
  lFree : ℕ

/-- Faithful 2-word encoding of `WalkFailState`. -/
word_enc_structure encWalkFailState : WalkFailState where
  y : wordWords, lFree : wordWords

/-- Registered `WordEncoding` for `WalkFailState`. -/
instance : WordEncoding WalkFailState := ⟨2, encWalkFailState⟩

/-- Combined argument of `walkFailProg`. -/
structure WalkFailArgs where
  /-- Number of trie states `n`. -/
  n : ℕ
  /-- Suffix-list arena capacity `m = totLen + 1`. -/
  m : ℕ
  /-- Pattern node index `x`. -/
  x : ℕ
  /-- Initial failure target `y0`. -/
  y0 : ℕ
  /-- Initial free arena slot `lFree0`. -/
  lFree0 : ℕ

/-- Faithful 5-word encoding of `WalkFailArgs`. -/
word_enc_structure encWalkFailArgs : WalkFailArgs where
  n : wordWords, m : wordWords, x : wordWords, y0 : wordWords, lFree0 : wordWords

/-- Registered `WordEncoding` for `WalkFailArgs`. -/
instance : WordEncoding WalkFailArgs := ⟨5, encWalkFailArgs⟩

/-- Environment for building all suffix lists (`buildLListsProg`). -/
structure BuildLEnv where
  /-- Number of trie states `n`. -/
  n : ℕ
  /-- Suffix-list arena capacity `m = totLen + 1`. -/
  m : ℕ

/-- Faithful 2-word encoding of `BuildLEnv`. -/
word_enc_structure encBuildLEnv : BuildLEnv where
  n : wordWords, m : wordWords

/-- Registered `WordEncoding` for `BuildLEnv`. -/
instance : WordEncoding BuildLEnv := ⟨2, encBuildLEnv⟩

/-- Outer loop state for building all suffix lists (`buildLListsProg`). -/
structure BuildLState where
  /-- Next trie node `x` to inspect. -/
  x : ℕ
  /-- Next free arena slot `lFree`. -/
  lFree : ℕ

/-- Faithful 2-word encoding of `BuildLState`. -/
word_enc_structure encBuildLState : BuildLState where
  x : wordWords, lFree : wordWords

/-- Registered `WordEncoding` for `BuildLState`. -/
instance : WordEncoding BuildLState := ⟨2, encBuildLState⟩

private def walkFailStep (arg : WalkFailEnv × WalkFailState) : Memory.Prog WalkFailState := do
  let e := arg.1
  let st := arg.2
  let h ← Memory.read (bLHead e.n + st.y)
  Memory.write (bLPat e.n + st.lFree) e.x
  Memory.write (bLNext e.n e.m + st.lFree) h
  Memory.write (bLHead e.n + st.y) st.lFree
  let y' ← Memory.read (bFail e.n + st.y)
  pure ⟨y', st.lFree + 1⟩

private abbrev WalkFailStepSafe (w : ℕ) (arg : WalkFailEnv × WalkFailState)
    (_ : Memory.State) : Prop :=
  let e := arg.1
  let st := arg.2
  Fits w 17 ∧ Fits w (bLHead e.n + st.y) ∧ Fits w (bLPat e.n + st.lFree) ∧
    Fits w (bLNext e.n e.m + st.lFree) ∧ Fits w (bFail e.n + st.y) ∧ Fits w (st.lFree + 1)

private theorem one_le_memoryCost_walkFailStep (arg : WalkFailEnv × WalkFailState)
    (s : Memory.State) : 1 ≤ memoryCost (walkFailStep arg) s := by
  unfold walkFailStep
  rw [memoryCost_bind', memoryCost_read]
  omega

private theorem walkFailStep_realizes :
    Realizes .exact walkFailStep (appendWords encWalkFailEnv encWalkFailState) encWalkFailState
      WalkFailStepSafe (fun _ _ => 0) := by
  unfold walkFailStep
  realize
  all_goals
    rcases h with ⟨h17, _, _, _, _, _⟩
    first | assumption | exact h17.of_le (by omega)

/-- Walk the failure chain from `a.y0` to root, prepending `a.x` to `lHead[y]` along the way. -/
def walkFailProg (a : WalkFailArgs) : Memory.Prog WalkFailState :=
  boundedWhile (fun _ (st : WalkFailState) => 0 < st.y) walkFailStep
    ⟨a.n, a.m, a.x⟩ a.n ⟨a.y0, a.lFree0⟩

/-- Safety predicate for `walkFailProg`. -/
def WalkFailSafe (w : ℕ) (a : WalkFailArgs) (s : Memory.State) : Prop :=
  whileSafe (fun _ (st : WalkFailState) => 0 < st.y) walkFailStep
    WalkFailStepSafe w ⟨a.n, a.m, a.x⟩ a.n ⟨a.y0, a.lFree0⟩ s

/-- `realize` certificate for `walkFailProg`. -/
theorem walkFailProg_realizes :
    Realizes .exact walkFailProg encWalkFailArgs encWalkFailState WalkFailSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact walkFailProg encWalkFailArgs encWalkFailState WalkFailSafe
      (fun a s =>
        whileWork (fun _ (st : WalkFailState) => 0 < st.y) walkFailStep (fun _ _ => 0)
          ⟨a.n, a.m, a.x⟩ a.n ⟨a.y0, a.lFree0⟩ s) := by
    unfold walkFailProg
    realize [walkFailStep_realizes]
    intro _
    refine whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl) ?_ h
    intro _ _ _ hs
    exact hs
  refine hraw.mono_mul 1 fun a s => ?_
  have hw := whileWork_zero_le (guard := fun _ (st : WalkFailState) => 0 < st.y)
    (body := walkFailStep) one_le_memoryCost_walkFailStep ⟨a.n, a.m, a.x⟩ a.n ⟨a.y0, a.lFree0⟩ s
  unfold walkFailProg
  omega

private def buildLOuterStep (arg : BuildLEnv × BuildLState) : Memory.Prog BuildLState := do
  let e := arg.1
  let st := arg.2
  let flag ← Memory.read (bIsPat e.n + st.x)
  if flag = 0 then
    pure ⟨st.x + 1, st.lFree⟩
  else do
    let y0 ← Memory.read (bFail e.n + st.x)
    let res ← walkFailProg ⟨e.n, e.m, st.x, y0, st.lFree⟩
    pure ⟨st.x + 1, res.lFree⟩

private abbrev BuildLOuterStepSafe (w : ℕ) (arg : BuildLEnv × BuildLState)
    (s : Memory.State) : Prop :=
  let e := arg.1
  let st := arg.2
  Fits w 2 ∧ Fits w (bIsPat e.n + st.x) ∧ Fits w (st.x + 1) ∧
    (s.mem (bIsPat e.n + st.x) ≠ 0 →
      Fits w (bFail e.n + st.x) ∧
        WalkFailSafe w ⟨e.n, e.m, st.x, s.mem (bFail e.n + st.x), st.lFree⟩ s)

private theorem buildLOuterStep_realizes :
    Realizes .exact buildLOuterStep (appendWords encBuildLEnv encBuildLState) encBuildLState
      BuildLOuterStepSafe (fun _ _ => 0) := by
  unfold buildLOuterStep
  realize [walkFailProg_realizes]
  all_goals
    rcases h with ⟨h2, h1, h3, h4⟩
    first | exact h2 | exact h1 | exact h3 | exact (h4 (by omega)).1 | exact (h4 (by omega)).2

/-- Algorithm 1 suffix-list construction (`main.tex:170-181`): scans all `x < e.n`, and for each
pattern node traces its failure path to populate `lHead`, `lPat`, `lNext`. -/
def buildLListsProg (e : BuildLEnv) : Memory.Prog BuildLState :=
  iterate buildLOuterStep e e.n ⟨0, 1⟩

/-- Safety predicate for `buildLListsProg`. -/
def BuildLListsSafe (w : ℕ) (e : BuildLEnv) (s : Memory.State) : Prop :=
  Fits w 1 ∧ iterationSafe buildLOuterStep BuildLOuterStepSafe w e e.n ⟨0, 1⟩ s

/-- `realize` certificate for `buildLListsProg`. -/
theorem buildLListsProg_realizes :
    Realizes .exact buildLListsProg encBuildLEnv encBuildLState BuildLListsSafe (fun _ _ => 0) := by
  unfold buildLListsProg
  realize [buildLOuterStep_realizes]
  all_goals
    rcases h with ⟨_, _⟩
    assumption

/-! ## Correctness and `O(‖P‖)` cost specification for `buildLListsProg` -/

private theorem walkFailProg_spec {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) {w m : ℕ}
    (x₀ : Fin T.numStates) (Lcur : Fin T.numStates → List (Fin T.numStates))
    (y : Fin T.numStates) (lFree : ℕ) (s₀ : Memory.State)
    (hfail : ∀ u : Fin T.numStates, s₀.mem (bFail T.numStates + u.val) = (T.fail u).val)
    (hlmem : ∀ u : Fin T.numStates,
      ArenaListMem (bLPat T.numStates) (bLNext T.numStates m) lFree s₀.mem
        (s₀.mem (bLHead T.numStates + u.val)) (Lcur u))
    (hlpos : 0 < lFree)
    (hbound : lFree + (failChain T T.numStates y).length ≤ m)
    (hfr : wsEnd T.numStates m ≤ s₀.frontier)
    (hfit : Fits w (wsEnd T.numStates m + 1)) :
    let a : WalkFailArgs := ⟨T.numStates, m, x₀.val, y.val, lFree⟩
    let p := walkFailProg a
    let s' := (Memory.spec 0).clientState s₀ p
    let path := failChain T T.numStates y
    WalkFailSafe w a s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 5 * path.length ∧
      (Memory.spec 0).clientResult s₀ p = ⟨0, lFree + path.length⟩ ∧
      s'.frontier = s₀.frontier ∧
      (∀ z, ¬((bLHead T.numStates ≤ z ∧ z < bLHead T.numStates + T.numStates) ∨
        (bLPat T.numStates + lFree ≤ z ∧ z < bLPat T.numStates + lFree + path.length) ∨
        (bLNext T.numStates m + lFree ≤ z ∧
          z < bLNext T.numStates m + lFree + path.length)) → s'.mem z = s₀.mem z) ∧
      (∀ u : Fin T.numStates,
        ArenaListMem (bLPat T.numStates) (bLNext T.numStates m) (lFree + path.length) s'.mem
          (s'.mem (bLHead T.numStates + u.val))
          (if u ∈ path then x₀ :: Lcur u else Lcur u)) := by
  have hposN : 0 < T.numStates := T.numStates_pos
  have _ := layout_node_addrs T.numStates
  have _ := layout_arena_addrs T.numStates m
  have hfr_exp : 3 + 17 * T.numStates + 4 * m ≤ s₀.frontier := hfr
  have hfit_exp : Fits w (3 + 17 * T.numStates + 4 * m + 1) := hfit
  have hprefix : ∀ (k : ℕ) (y : Fin T.numStates)
      (Lcur : Fin T.numStates → List (Fin T.numStates)) (lFree : ℕ) (s : Memory.State),
      T.depth y ≤ k →
      (∀ u : Fin T.numStates, s.mem (bFail T.numStates + u.val) = (T.fail u).val) →
      (∀ u : Fin T.numStates,
        ArenaListMem (bLPat T.numStates) (bLNext T.numStates m) lFree s.mem
          (s.mem (bLHead T.numStates + u.val)) (Lcur u)) →
      0 < lFree →
      lFree + (failChain T k y).length ≤ m →
      3 + 17 * T.numStates + 4 * m ≤ s.frontier →
      ∃ s',
        BoundedWhilePrefix (fun _ (st : WalkFailState) => 0 < st.y) walkFailStep WalkFailStepSafe
          w ⟨T.numStates, m, x₀.val⟩ (failChain T k y).length ⟨y.val, lFree⟩ s
          ⟨0, lFree + (failChain T k y).length⟩ s' (5 * (failChain T k y).length) ∧
        s'.frontier = s.frontier ∧
        (∀ z, ¬((bLHead T.numStates ≤ z ∧ z < bLHead T.numStates + T.numStates) ∨
          (bLPat T.numStates + lFree ≤ z ∧
            z < bLPat T.numStates + lFree + (failChain T k y).length) ∨
          (bLNext T.numStates m + lFree ≤ z ∧
            z < bLNext T.numStates m + lFree + (failChain T k y).length)) →
          s'.mem z = s.mem z) ∧
        (∀ u : Fin T.numStates,
          ArenaListMem (bLPat T.numStates) (bLNext T.numStates m)
            (lFree + (failChain T k y).length) s'.mem
            (s'.mem (bLHead T.numStates + u.val))
            (if u ∈ failChain T k y then x₀ :: Lcur u else Lcur u)) := by
    intro k
    induction k with
    | zero =>
      intro y Lcur lFree s hdk _ hlmem _ _ _
      have hy0 : y = T.root := by
        by_contra hne; have := hT.depth_pos hne; omega
      subst hy0
      refine ⟨s, ?_, rfl, fun _ _ => rfl, fun u => by
        simp only [failChain, List.length_nil, Nat.add_zero, List.not_mem_nil, ↓reduceIte]
        exact hlmem u⟩
      simpa only [failChain, List.length_nil, Nat.add_zero, Nat.mul_zero, ACTrieRep.root_val] using
        BoundedWhilePrefix.refl (guard := fun _ (st : WalkFailState) => 0 < st.y)
          (body := walkFailStep) (safe := WalkFailStepSafe) (w := w)
          (d := ⟨T.numStates, m, x₀.val⟩) ⟨0, lFree⟩ s
    | succ k ih =>
      intro y Lcur lFree s hdk hfail_s hlmem_s hlpos_s hbd_s hfr_s
      by_cases hy0 : y = T.root
      · subst hy0
        refine ⟨s, ?_, rfl, fun _ _ => rfl, fun u => by
          simp only [failChain, ↓reduceIte, List.length_nil, Nat.add_zero, List.not_mem_nil]
          exact hlmem_s u⟩
        simpa only [failChain, ↓reduceIte, List.length_nil, Nat.add_zero, Nat.mul_zero,
          ACTrieRep.root_val] using
          BoundedWhilePrefix.refl (guard := fun _ (st : WalkFailState) => 0 < st.y)
            (body := walkFailStep) (safe := WalkFailStepSafe) (w := w)
            (d := ⟨T.numStates, m, x₀.val⟩) ⟨0, lFree⟩ s
      · have hypos : 0 < y.val := Nat.pos_of_ne_zero (fun h0 => hy0 (Fin.ext h0))
        have hpath_eq : failChain T (k + 1) y = y :: failChain T k (T.fail y) := by
          simp [failChain, hy0]
        have hylen : (failChain T (k + 1) y).length = (failChain T k (T.fail y)).length + 1 := by
          rw [hpath_eq, List.length_cons]
        have hy_not_tail : y ∉ failChain T k (T.fail y) := by
          intro hmem
          have h1 := failChain_dep_le hT k (T.fail y) y hmem
          have h2 := hT.depth_fail_lt hy0
          omega
        have hsafe1 : WalkFailStepSafe w (⟨T.numStates, m, x₀.val⟩, ⟨y.val, lFree⟩) s := by
          dsimp only [WalkFailStepSafe]
          exact ⟨hfit_exp.of_le (by omega), hfit_exp.of_le (by have := y.isLt; omega),
            hfit_exp.of_le (by omega), hfit_exp.of_le (by omega),
            hfit_exp.of_le (by have := y.isLt; omega), hfit_exp.of_le (by omega)⟩
        have hhead_lt : s.mem (bLHead T.numStates + y.val) < lFree := (hlmem_s y).lt_bound hlpos_s
        have hv1 : (Memory.spec w).ValidHistory s
            ((Memory.spec w).clientHistory s
              (walkFailStep (⟨T.numStates, m, x₀.val⟩, ⟨y.val, lFree⟩))) := by
          unfold walkFailStep
          dsimp only
          refine validHistory_read_bind (by have := y.isLt; omega) ?_
          refine validHistory_write_bind (by omega) (hfit_exp.of_le (by have := x₀.isLt; omega)) ?_
          refine validHistory_write_bind (by dsimp only; omega)
            (hfit_exp.of_le (by omega)) ?_
          refine validHistory_write_bind (by dsimp only; have := y.isLt; omega)
            (hfit_exp.of_le (by omega)) ?_
          refine validHistory_read_bind (by dsimp only; have := y.isLt; omega) ?_
          exact validHistory_pure w _ _
        have hmc1 : memoryCost (walkFailStep (⟨T.numStates, m, x₀.val⟩, ⟨y.val, lFree⟩)) s ≤ 5 := by
          unfold walkFailStep
          exact memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
            memoryCost_write_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ =>
              memoryCost_read_bind_le fun _ _ => le_rfl
        set s₁ := (Memory.spec 0).clientState s
          (walkFailStep (⟨T.numStates, m, x₀.val⟩, ⟨y.val, lFree⟩))
        have hs₁_eq : s₁ =
            ⟨Function.update (Function.update (Function.update s.mem
              (bLPat T.numStates + lFree) x₀.val)
              (bLNext T.numStates m + lFree) (s.mem (bLHead T.numStates + y.val)))
              (bLHead T.numStates + y.val) lFree, s.frontier⟩ := rfl
        have hres₁_eq : (Memory.spec 0).clientResult s
            (walkFailStep (⟨T.numStates, m, x₀.val⟩, ⟨y.val, lFree⟩)) =
            ⟨(T.fail y).val, lFree + 1⟩ := by
          change WalkFailState.mk
            ((Function.update (Function.update (Function.update s.mem
              (bLPat T.numStates + lFree) x₀.val)
              (bLNext T.numStates m + lFree) (s.mem (bLHead T.numStates + y.val)))
              (bLHead T.numStates + y.val) lFree) (bFail T.numStates + y.val))
            (lFree + 1) = _
          have hne1 : bFail T.numStates + y.val ≠ bLHead T.numStates + y.val := by
            have := y.isLt; omega
          have hne2 : bFail T.numStates + y.val ≠ bLNext T.numStates m + lFree := by
            have := y.isLt; omega
          have hne3 : bFail T.numStates + y.val ≠ bLPat T.numStates + lFree := by
            have := y.isLt; omega
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_of_ne hne3,
            hfail_s y]
        have hp1 := BoundedWhilePrefix.step (guard := fun _ (st : WalkFailState) => 0 < st.y)
          (body := walkFailStep) (safe := WalkFailStepSafe) (w := w)
          (d := ⟨T.numStates, m, x₀.val⟩) hypos hsafe1 hv1 hmc1
        rw [hres₁_eq] at hp1
        have hfail₁ : ∀ u : Fin T.numStates,
            s₁.mem (bFail T.numStates + u.val) = (T.fail u).val := by
          intro u
          rw [hs₁_eq]
          have h1 : bFail T.numStates + u.val ≠ bLHead T.numStates + y.val := by
            have := u.isLt; have := y.isLt; omega
          have h2 : bFail T.numStates + u.val ≠ bLNext T.numStates m + lFree := by
            have := u.isLt; omega
          have h3 : bFail T.numStates + u.val ≠ bLPat T.numStates + lFree := by
            have := u.isLt; omega
          simp only [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
          exact hfail_s u
        let L₁ : Fin T.numStates → List (Fin T.numStates) :=
          Function.update Lcur y (x₀ :: Lcur y)
        have hlmem₁ : ∀ u : Fin T.numStates,
            ArenaListMem (bLPat T.numStates) (bLNext T.numStates m) (lFree + 1) s₁.mem
              (s₁.mem (bLHead T.numStates + u.val)) (L₁ u) := by
          intro u
          have hmono : ∀ (p : ℕ) (xs : List (Fin T.numStates)),
              ArenaListMem (bLPat T.numStates) (bLNext T.numStates m) lFree s.mem p xs →
              ArenaListMem (bLPat T.numStates) (bLNext T.numStates m) (lFree + 1) s₁.mem p xs :=
            fun p xs hxs =>
              hxs.mono_of_eq (Nat.le_succ lFree)
                (fun q _ hqlt => by
                  rw [hs₁_eq]
                  have h1 : bLPat T.numStates + q ≠ bLHead T.numStates + y.val := by
                    have := y.isLt; omega
                  have h2 : bLPat T.numStates + q ≠ bLNext T.numStates m + lFree := by
                    omega
                  have h3 : bLPat T.numStates + q ≠ bLPat T.numStates + lFree := by omega
                  simp only [Function.update_of_ne h1, Function.update_of_ne h2,
                    Function.update_of_ne h3])
                (fun q _ hqlt => by
                  rw [hs₁_eq]
                  have h1 : bLNext T.numStates m + q ≠ bLHead T.numStates + y.val := by
                    have := y.isLt; omega
                  have h2 : bLNext T.numStates m + q ≠ bLNext T.numStates m + lFree := by omega
                  have h3 : bLNext T.numStates m + q ≠ bLPat T.numStates + lFree := by
                    omega
                  simp only [Function.update_of_ne h1, Function.update_of_ne h2,
                    Function.update_of_ne h3])
          by_cases huy : u = y
          · subst huy
            simp only [L₁, Function.update_self]
            rw [hs₁_eq]
            simp only [Function.update_self]
            refine .cons hlpos_s (Nat.lt_succ_self lFree) ?_ ?_
            · have hne1 : bLPat T.numStates + lFree ≠ bLHead T.numStates + u.val := by
                have := u.isLt; omega
              have hne2 : bLPat T.numStates + lFree ≠ bLNext T.numStates m + lFree := by
                omega
              rw [Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_self]
            · have hne1 : bLNext T.numStates m + lFree ≠ bLHead T.numStates + u.val := by
                have := u.isLt; omega
              rw [Function.update_of_ne hne1, Function.update_self]
              have := hmono _ _ (hlmem_s u)
              rwa [hs₁_eq] at this
          · simp only [L₁, Function.update_of_ne huy]
            have hne1 : bLHead T.numStates + u.val ≠ bLHead T.numStates + y.val := by
              intro h; exact huy (Fin.ext (by omega))
            have hne2 : bLHead T.numStates + u.val ≠ bLNext T.numStates m + lFree := by
              have := u.isLt; omega
            have hne3 : bLHead T.numStates + u.val ≠ bLPat T.numStates + lFree := by
              have := u.isLt; omega
            have hmem_eq : s₁.mem (bLHead T.numStates + u.val) =
                s.mem (bLHead T.numStates + u.val) := by
              rw [hs₁_eq]
              simp only [Function.update_of_ne hne1, Function.update_of_ne hne2,
                Function.update_of_ne hne3]
            rw [hmem_eq]
            exact hmono _ _ (hlmem_s u)
        obtain ⟨s₂, hp2, hfr2, hmod2, hlmem2⟩ :=
          ih (T.fail y) L₁ (lFree + 1) s₁ (by have := hT.depth_fail_lt hy0; omega)
            hfail₁ hlmem₁ (by omega) (by omega) (by rw [hs₁_eq]; exact hfr_s)
        have hcomp := hp1.trans hp2
        have ht_eq : 1 + (failChain T k (T.fail y)).length = (failChain T (k + 1) y).length := by
          omega
        have hc_eq : 5 + 5 * (failChain T k (T.fail y)).length =
            5 * (failChain T (k + 1) y).length := by omega
        have hf_eq : lFree + 1 + (failChain T k (T.fail y)).length =
            lFree + (failChain T (k + 1) y).length := by omega
        rw [ht_eq, hc_eq, hf_eq] at hcomp
        refine ⟨s₂, hcomp, hfr2.trans (by rw [hs₁_eq]), fun z hz => ?_, fun u => ?_⟩
        · have hz2 : ¬((bLHead T.numStates ≤ z ∧ z < bLHead T.numStates + T.numStates) ∨
              (bLPat T.numStates + (lFree + 1) ≤ z ∧
                z < bLPat T.numStates + (lFree + 1) + (failChain T k (T.fail y)).length) ∨
              (bLNext T.numStates m + (lFree + 1) ≤ z ∧
                z < bLNext T.numStates m + (lFree + 1) + (failChain T k (T.fail y)).length)) := by
            omega
          rw [hmod2 z hz2, hs₁_eq]
          have h1 : z ≠ bLHead T.numStates + y.val := by have := y.isLt; omega
          have h2 : z ≠ bLNext T.numStates m + lFree := by omega
          have h3 : z ≠ bLPat T.numStates + lFree := by omega
          simp only [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
        · have hlu := hlmem2 u
          rw [hf_eq, hpath_eq] at hlu
          rw [hpath_eq]
          by_cases huy : u = y
          · subst huy
            simp only [hy_not_tail, ↓reduceIte, L₁, Function.update_self] at hlu
            simpa only [List.mem_cons_self, ↓reduceIte] using hlu
          · simp only [L₁, Function.update_of_ne huy] at hlu
            simpa only [List.mem_cons, huy, false_or] using hlu
  obtain ⟨s', hp, hfr', hmod', hlmem'⟩ :=
    hprefix T.numStates y Lcur lFree s₀ (hT.depth_lt_numStates y).le hfail hlmem hlpos hbound
      hfr_exp
  have hplen : (failChain T T.numStates y).length ≤ T.numStates := by
    have h1 := failChain_length_le hT T.numStates y
    have h2 := hT.depth_lt_numStates y
    omega
  have hfin := hp.finish (fuel := T.numStates) (by simp) hplen
  obtain ⟨hres, hst, hws, hv, hmc⟩ := hfin
  refine ⟨hws, hv, hmc, hres, ?_, ?_, ?_⟩
  · dsimp only [walkFailProg]; rw [hst]; exact hfr'
  · intro z hz; dsimp only [walkFailProg]; rw [hst]; exact hmod' z hz
  · intro u; dsimp only [walkFailProg]; rw [hst]; exact hlmem' u

/-- Full specification of `buildLListsProg`: given valid input `T` and zero-initialized `lHead`,
populates `lHead`/`lPat`/`lNext` with `lMemList T` (`SuffixListValid T (lMemList T)`) in at most
`2 * n + 5 * totalLen P` memory operations, using `1 + ∑ |ℒ_y| ≤ totalLen P + 1` arena slots. -/
theorem buildLListsProg_spec {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) {w m : ℕ} (hm : totalLen P + 1 ≤ m)
    (s₀ : Memory.State)
    (hfail : ∀ u : Fin T.numStates, s₀.mem (bFail T.numStates + u.val) = (T.fail u).val)
    (hisPat : ∀ u : Fin T.numStates,
      s₀.mem (bIsPat T.numStates + u.val) = if T.isPat u then 1 else 0)
    (hlhead0 : ∀ u : Fin T.numStates, s₀.mem (bLHead T.numStates + u.val) = 0)
    (hfr : wsEnd T.numStates m ≤ s₀.frontier)
    (hfit : Fits w (wsEnd T.numStates m + 1)) :
    let p := buildLListsProg ⟨T.numStates, m⟩
    let s' := (Memory.spec 0).clientState s₀ p
    let lFreeEnd := ((Memory.spec 0).clientResult s₀ p).lFree
    BuildLListsSafe w ⟨T.numStates, m⟩ s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 2 * T.numStates + 5 * totalLen P ∧
      s'.frontier = s₀.frontier ∧
      0 < lFreeEnd ∧ lFreeEnd ≤ m ∧
      (∀ z, ¬((bLHead T.numStates ≤ z ∧ z < bLHead T.numStates + T.numStates) ∨
        (bLPat T.numStates ≤ z ∧ z < bLPat T.numStates + m) ∨
        (bLNext T.numStates m ≤ z ∧ z < bLNext T.numStates m + m)) → s'.mem z = s₀.mem z) ∧
      (∀ y : Fin T.numStates,
        ArenaListMem (bLPat T.numStates) (bLNext T.numStates m) lFreeEnd s'.mem
          (s'.mem (bLHead T.numStates + y.val)) (lMemList T y)) := by
  have _ := layout_node_addrs T.numStates
  have _ := layout_arena_addrs T.numStates m
  have hsum_all :
      (∑ x : Fin T.numStates, if T.isPat x then (nodeSuffixPath T x).length else 0) ≤
        totalLen P := by
    have hL := suffixListValid_lMemList hT
    have hsumL := sum_length_suffixLists_le hT hL
    have hswap :
        (∑ x : Fin T.numStates, if T.isPat x then (nodeSuffixPath T x).length else 0) =
          ∑ y : Fin T.numStates, (lMemList T y).length := by
      have hnd_path : ∀ x : Fin T.numStates, (nodeSuffixPath T x).Nodup := fun x => by
        rw [← failChain_eq_nodeSuffixPath hT x]
        exact failChain_nodup hT T.numStates (T.fail x)
      have hcard_x : ∀ x : Fin T.numStates,
          (if T.isPat x then (nodeSuffixPath T x).length else 0) =
            ∑ y : Fin T.numStates,
              if T.isPat x && decide (y ∈ nodeSuffixPath T x) then 1 else 0 := by
        intro x
        by_cases hp : T.isPat x = true
        · simp only [hp, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
          rw [← Finset.card_filter, ← List.toFinset_card_of_nodup (hnd_path x)]
          congr 1; ext y; simp
        · simp [hp]
      have hcard_y : ∀ y : Fin T.numStates,
          (lMemList T y).length =
            ∑ x : Fin T.numStates,
              if T.isPat x && decide (y ∈ nodeSuffixPath T x) then 1 else 0 := by
        intro y
        rw [← List.toFinset_card_of_nodup (hL.nodup y), ← Finset.card_filter]
        congr 1; ext x; simp [lMemList]
      simp_rw [hcard_x, hcard_y]
      exact Finset.sum_comm
    rw [hswap]
    exact hsumL
  let prefixSum : ℕ → ℕ := fun k =>
    ∑ x ∈ Finset.univ.filter (fun x : Fin T.numStates => x.val < k),
      if T.isPat x then (nodeSuffixPath T x).length else 0
  have hps_zero : prefixSum 0 = 0 := by simp [prefixSum]
  have hps_succ : ∀ k (hk : k < T.numStates),
      prefixSum (k + 1) = prefixSum k +
        if T.isPat ⟨k, hk⟩ then (nodeSuffixPath T ⟨k, hk⟩).length else 0 := by
    intro k hk
    dsimp only [prefixSum]
    have hfilt : Finset.univ.filter (fun x : Fin T.numStates => x.val < k + 1) =
        insert (⟨k, hk⟩ : Fin T.numStates)
          (Finset.univ.filter (fun x : Fin T.numStates => x.val < k)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp)]
    omega
  have hps_le : ∀ k ≤ T.numStates, prefixSum k ≤ totalLen P := by
    intro k _
    calc prefixSum k
        ≤ ∑ x : Fin T.numStates, if T.isPat x then (nodeSuffixPath T x).length else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ ≤ totalLen P := hsum_all
  let mod : ℕ → Prop := fun z =>
    (bLHead T.numStates ≤ z ∧ z < bLHead T.numStates + T.numStates) ∨
      (bLPat T.numStates ≤ z ∧ z < bLPat T.numStates + m) ∨
      (bLNext T.numStates m ≤ z ∧ z < bLNext T.numStates m + m)
  let inv : ℕ → BuildLState → Memory.State → Prop := fun k st s =>
    st.x = k ∧ st.lFree = 1 + prefixSum k ∧ s.frontier = s₀.frontier ∧
      (∀ u : Fin T.numStates, s.mem (bFail T.numStates + u.val) = (T.fail u).val) ∧
      (∀ u : Fin T.numStates,
        s.mem (bIsPat T.numStates + u.val) = if T.isPat u then 1 else 0) ∧
      (∀ y : Fin T.numStates,
        ArenaListMem (bLPat T.numStates) (bLNext T.numStates m) st.lFree s.mem
          (s.mem (bLHead T.numStates + y.val)) (lMemListUpTo T k y))
  have hrec : ∀ rem, ∀ k, k + rem = T.numStates → ∀ st s, inv k st s →
      let prog := iterate buildLOuterStep ⟨T.numStates, m⟩ rem st
      let s' := (Memory.spec 0).clientState s prog
      let res := (Memory.spec 0).clientResult s prog
      iterationSafe buildLOuterStep BuildLOuterStepSafe w ⟨T.numStates, m⟩ rem st s ∧
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
        memoryCost prog s ≤ 2 * rem + 5 * (prefixSum T.numStates - prefixSum k) ∧
        s'.frontier = s.frontier ∧
        (∀ z, ¬mod z → s'.mem z = s.mem z) ∧
        inv T.numStates res s' := by
    intro rem
    induction rem with
    | zero =>
      intro k hk st s hinv
      have hkn : k = T.numStates := by omega
      subst hkn
      exact ⟨trivial, validHistory_pure w _ _, Nat.zero_le _, rfl, fun _ _ => rfl, hinv⟩
    | succ rem ih =>
      intro k hk st s ⟨hst1, hst2, hsfr, hfail_s, hpat_s, hlmem_s⟩
      have hkn : k < T.numStates := by omega
      set x₀ : Fin T.numStates := ⟨k, hkn⟩
      have hst_eq : st = ⟨k, 1 + prefixSum k⟩ := by
        cases st; simp only at hst1 hst2; subst hst1; subst hst2; rfl
      rw [hst_eq] at hlmem_s ⊢
      have hread_pat : s.mem (bIsPat T.numStates + k) = if T.isPat x₀ then 1 else 0 := hpat_s x₀
      have hstep_res :
          BuildLOuterStepSafe w (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩) s ∧
            (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s
                (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩))) ∧
            memoryCost (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩)) s ≤
              2 + 5 * (if T.isPat x₀ then (nodeSuffixPath T x₀).length else 0) ∧
            let s₁ := (Memory.spec 0).clientState s
              (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩))
            let r₁ := (Memory.spec 0).clientResult s
              (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩))
            s₁.frontier = s.frontier ∧
            (∀ z, ¬mod z → s₁.mem z = s.mem z) ∧
            inv (k + 1) r₁ s₁ := by
        by_cases hpx : T.isPat x₀ = true
        · have hflag1 : s.mem (bIsPat T.numStates + k) = 1 := by rw [hread_pat, ite_eq_left hpx]
          have hfailx : s.mem (bFail T.numStates + k) = (T.fail x₀).val := hfail_s x₀
          have hfc_eq : failChain T T.numStates (T.fail x₀) = nodeSuffixPath T x₀ :=
            failChain_eq_nodeSuffixPath hT x₀
          have hps1 := hps_succ k hkn
          have hbd_step : 1 + prefixSum k + (failChain T T.numStates (T.fail x₀)).length ≤ m := by
            have h2 := hps_le (k + 1) (by omega)
            rw [hfc_eq]
            change 1 + prefixSum k + (nodeSuffixPath T ⟨k, hkn⟩).length ≤ m
            rw [ite_eq_left hpx] at hps1
            omega
          obtain ⟨hws_w, hv_w, hmc_w, hres_w, hfr_w, hmod_w, hlmem_w⟩ :=
            walkFailProg_spec hT x₀ (lMemListUpTo T k) (T.fail x₀) (1 + prefixSum k) s
              hfail_s hlmem_s (by omega) hbd_step (by omega) hfit
          have hsafe1 : BuildLOuterStepSafe w (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩) s := by
            dsimp only [BuildLOuterStepSafe]
            have hfit_e : Fits w (3 + 17 * T.numStates + 4 * m + 1) := hfit
            refine ⟨hfit_e.of_le (by omega), hfit_e.of_le (by omega), hfit_e.of_le (by omega),
              fun _ => ?_⟩
            change Fits w (3 + T.numStates + k) ∧
              WalkFailSafe w ⟨T.numStates, m, k, s.mem (bFail T.numStates + k), 1 + prefixSum k⟩ s
            rw [hfailx]
            exact ⟨hfit_e.of_le (by omega), hws_w⟩
          have hv1 : (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s
                (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩))) := by
            unfold buildLOuterStep
            dsimp only
            have hfr_e : 3 + 17 * T.numStates + 4 * m ≤ s.frontier := by
              rw [hsfr]; exact hfr
            refine validHistory_read_bind (by omega) ?_
            rw [hflag1]
            simp only [Nat.one_ne_zero, ↓reduceIte]
            refine validHistory_read_bind (by omega) ?_
            rw [hfailx]
            exact validHistory_bind_step hv_w (validHistory_pure w _ _)
          have hmc1 : memoryCost (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩)) s ≤
              2 + 5 * (if T.isPat x₀ then (nodeSuffixPath T x₀).length else 0) := by
            unfold buildLOuterStep
            dsimp only
            rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hflag1]
            simp only [Nat.one_ne_zero, ↓reduceIte]
            rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hfailx,
              memoryCost_bind', memoryCost_pure, Nat.add_zero, ite_eq_left hpx, ← hfc_eq]
            change 1 + (1 + memoryCost
              (walkFailProg ⟨T.numStates, m, x₀.val, (T.fail x₀).val, 1 + prefixSum k⟩) s) ≤
              2 + 5 * (failChain T T.numStates (T.fail x₀)).length
            omega
          have hs₁_eq : (Memory.spec 0).clientState s
              (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩)) =
              (Memory.spec 0).clientState s
                (walkFailProg ⟨T.numStates, m, x₀.val, (T.fail x₀).val, 1 + prefixSum k⟩) := by
            unfold buildLOuterStep
            dsimp only
            rw [clientState_bind_read, hflag1]
            simp only [Nat.one_ne_zero, ↓reduceIte]
            rw [clientState_bind_read, hfailx, clientState_bind]
            rfl
          have hr₁_eq : (Memory.spec 0).clientResult s
              (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩)) =
              ⟨k + 1, 1 + prefixSum (k + 1)⟩ := by
            unfold buildLOuterStep
            dsimp only
            rw [clientResult_bind_read, hflag1]
            simp only [Nat.one_ne_zero, ↓reduceIte]
            rw [clientResult_bind_read, hfailx, clientResult_bind]
            change BuildLState.mk (k + 1) ((Memory.spec 0).clientResult s
              (walkFailProg ⟨T.numStates, m, x₀.val, (T.fail x₀).val, 1 + prefixSum k⟩)).lFree = _
            rw [hres_w, hfc_eq]
            change BuildLState.mk (k + 1) (1 + prefixSum k + (nodeSuffixPath T ⟨k, hkn⟩).length) = _
            rw [hps1, ite_eq_left hpx]
            congr 1; omega
          refine ⟨hsafe1, hv1, hmc1, by rw [hs₁_eq]; exact hfr_w, fun z hz => ?_, ?_⟩
          · rw [hs₁_eq]
            exact hmod_w z (by simp only [mod] at hz; omega)
          · rw [hs₁_eq, hr₁_eq]
            have hlen_eq : 1 + prefixSum (k + 1) =
                1 + prefixSum k + (failChain T T.numStates (T.fail x₀)).length := by
              rw [hfc_eq]
              change 1 + prefixSum (k + 1) = 1 + prefixSum k + (nodeSuffixPath T ⟨k, hkn⟩).length
              rw [hps1, ite_eq_left hpx]; omega
            refine ⟨rfl, rfl, hfr_w.trans hsfr, fun u => ?_, fun u => ?_, fun y => ?_⟩
            · rw [hmod_w (bFail T.numStates + u.val)
                (by have := u.isLt; omega)]
              exact hfail_s u
            · rw [hmod_w (bIsPat T.numStates + u.val)
                (by have := u.isLt; omega)]
              exact hpat_s u
            · rw [lMemListUpTo_succ T hkn y, hlen_eq, hfc_eq]
              have hly := hlmem_w y
              rw [hfc_eq] at hly
              change ArenaListMem (bLPat T.numStates) (bLNext T.numStates m) _ _ _
                (if T.isPat x₀ && decide (y ∈ nodeSuffixPath T x₀) then
                  x₀ :: lMemListUpTo T k y else lMemListUpTo T k y)
              simpa only [hpx, Bool.true_and, decide_eq_true_eq] using hly
        · have hpxf : T.isPat x₀ = false := Bool.eq_false_iff.mpr hpx
          have hflag0 : s.mem (bIsPat T.numStates + k) = 0 := by rw [hread_pat, hpxf]; rfl
          have hsafe1 : BuildLOuterStepSafe w (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩) s := by
            dsimp only [BuildLOuterStepSafe]
            have hfit_e : Fits w (3 + 17 * T.numStates + 4 * m + 1) := hfit
            exact ⟨hfit_e.of_le (by omega), hfit_e.of_le (by omega), hfit_e.of_le (by omega),
              fun hne => absurd hflag0 hne⟩
          have hv1 : (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s
                (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩))) := by
            unfold buildLOuterStep
            dsimp only
            have hfr_e : 3 + 17 * T.numStates + 4 * m ≤ s.frontier := by rw [hsfr]; exact hfr
            refine validHistory_read_bind (by omega) ?_
            rw [hflag0]
            simp only [↓reduceIte]
            exact validHistory_pure w _ _
          have hmc1 : memoryCost (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩)) s ≤
              2 + 5 * (if T.isPat x₀ then (nodeSuffixPath T x₀).length else 0) := by
            unfold buildLOuterStep
            dsimp only
            rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hflag0]
            simp only [↓reduceIte, memoryCost_pure]
            omega
          have hs₁_eq : (Memory.spec 0).clientState s
              (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩)) = s := by
            unfold buildLOuterStep
            dsimp only
            rw [clientState_bind_read, hflag0]
            simp only [↓reduceIte]
            rfl
          have hr₁_eq : (Memory.spec 0).clientResult s
              (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩)) =
              ⟨k + 1, 1 + prefixSum (k + 1)⟩ := by
            unfold buildLOuterStep
            dsimp only
            rw [clientResult_bind_read, hflag0]
            simp only [↓reduceIte]
            change BuildLState.mk (k + 1) (1 + prefixSum k) = _
            rw [hps_succ k hkn, hpxf]
            simp
          refine ⟨hsafe1, hv1, hmc1, by rw [hs₁_eq], fun _ _ => by rw [hs₁_eq], ?_⟩
          rw [hs₁_eq, hr₁_eq]
          have hps_eq : prefixSum (k + 1) = prefixSum k := by
            rw [hps_succ k hkn, hpxf]; simp
          refine ⟨rfl, rfl, hsfr, hfail_s, hpat_s, fun y => ?_⟩
          rw [hps_eq, lMemListUpTo_succ T hkn y, hpxf]
          simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hlmem_s y
      obtain ⟨hsafe1, hv1, hmc1, hfr1, hmod1, hinv1⟩ := hstep_res
      set r₁ := (Memory.spec 0).clientResult s
        (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩))
      set s₁ := (Memory.spec 0).clientState s
        (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩))
      obtain ⟨hsafe2, hv2, hmc2, hfr2, hmod2, hinv2⟩ := ih (k + 1) (by omega) r₁ s₁ hinv1
      have hmono_ps : prefixSum (k + 1) ≤ prefixSum T.numStates := by
        dsimp only [prefixSum]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ x, x.isLt⟩)
          (fun _ _ _ => Nat.zero_le _)
      refine ⟨⟨hsafe1, by rw [clientResult_width, clientState_width]; exact hsafe2⟩, ?_, ?_,
        ?_, fun z hz => ?_, ?_⟩
      · rw [iterate, validHistory_bind']; exact ⟨hv1, hv2⟩
      · rw [iterate, memoryCost_bind']
        change memoryCost (buildLOuterStep (⟨T.numStates, m⟩, ⟨k, 1 + prefixSum k⟩)) s +
          memoryCost (iterate buildLOuterStep ⟨T.numStates, m⟩ rem r₁) s₁ ≤ _
        have h1 : prefixSum (k + 1) = prefixSum k +
            if T.isPat x₀ then (nodeSuffixPath T x₀).length else 0 := hps_succ k hkn
        omega
      · rw [iterate, clientState_bind]
        exact hfr2.trans hfr1
      · rw [iterate, clientState_bind]
        exact (hmod2 z hz).trans (hmod1 z hz)
      · rw [iterate, clientResult_bind, clientState_bind]
        exact hinv2
  have hinv0 : inv 0 ⟨0, 1⟩ s₀ := ⟨rfl, by simp [hps_zero], rfl, hfail, hisPat, fun y => by
    rw [hlhead0 y, lMemListUpTo_zero]; exact .nil⟩
  obtain ⟨hsafe, hv, hmc, hfr', hmod', _, hres2, _, _, _, hlmem'⟩ :=
    hrec T.numStates 0 (by omega) ⟨0, 1⟩ s₀ hinv0
  simp only [hps_zero, Nat.sub_zero] at hmc
  have hps_n : prefixSum T.numStates ≤ totalLen P := hps_le T.numStates le_rfl
  have hfit_e : Fits w (3 + 17 * T.numStates + 4 * m + 1) := hfit
  unfold buildLListsProg
  dsimp only
  refine ⟨⟨hfit_e.of_le (by omega), hsafe⟩, hv, by omega, hfr', by omega, by omega, hmod',
    fun y => ?_⟩
  rw [← lMemListUpTo_all T y]
  exact hlmem' y

end Papers.arxiv_2102_02873
