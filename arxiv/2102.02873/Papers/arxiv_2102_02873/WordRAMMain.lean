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

public import Papers.arxiv_2102_02873.WordRAMMarkH
public import Papers.arxiv_2102_02873.WordRAMContract
public import Papers.arxiv_2102_02873.Counterexamples
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize

/-!
# End-to-End Uniform Word-RAM Theorems (`\label{thm:mainHOG}` and `\label{thm:HOG}`)

This module assembles the certified Word-RAM phases into uniform, width-blind
(`¬prog.ReadsWidth`), rand-free (`prog.IsRandFree`), standard-basis (`Program .standard r`)
programs executing in `O(‖P‖)` instructions and `O(‖P‖)` words of space on any word width
`w` satisfying `Fits w (hogWordBound T.numStates (totalLen P))` (`w = O(log ‖P‖)`):

1. `buildSuffixListsProg` + `contractMarkedHOGProg` (`\label{thm:mainHOG}`, `main.tex:202-205`):
   computes all suffix lists `ℒ_y` and contracts any marked vertex set `[] ∈ V ⊆ V(𝒜)` to
   `OverlapGraph.ofVertices V` in `O(‖P‖)` time and space.
2. `hogFromTrieProg` (`\label{thm:HOG}`, `main.tex:83-86, 361`): computes the full Hierarchical
   Overlap Graph `HOG P` (vertices `V`, tree edges `E₁`, suffix links `E₂`) from the serialized
   Aho–Corasick trie `encodeTrie T (totalLen P)` in `O(‖P‖)` time and space, independently of
   alphabet size.

## Main definitions

* `Papers.«arxiv-2102.02873».HOGInput`: 2-word input header `(n, totLen)`.
* `Papers.«arxiv-2102.02873».encodeMarkedTrie`: serialization of a trie with an arbitrary
  boolean vertex marking `inH`.
* `Papers.«arxiv-2102.02873».buildSuffixListsProg`, `contractMarkedHOGProg`, `hogFromTrieProg`:
  top-level `Memory.Prog ℕ` programs for Theorems `\label{thm:mainHOG}` and `\label{thm:HOG}`.

## Main results

* `Papers.«arxiv-2102.02873».thm_mainHOG_wordRAM`: Theorem `\label{thm:mainHOG}` (`main.tex:202`)
  in the uniform standard-basis Word-RAM model.
* `Papers.«arxiv-2102.02873».thm_HOG_wordRAM`: Main Theorem `\label{thm:HOG}` (`main.tex:83, 361`)
  in the uniform standard-basis Word-RAM model.
* `Papers.«arxiv-2102.02873».thm_HOG_wordRAM_fig1_witness`: concrete non-vacuity witness
  instantiating `thm_HOG_wordRAM` on the Figure 1 instance at `w = 16`.
-/

public section

namespace Papers.arxiv_2102_02873

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Input header encoding, marked-trie serialization, and decoder bridge -/

/-- Two-word Word-RAM input header `(n, totLen)` matching the prefix of `encodeTrie`. -/
structure HOGInput where
  /-- Number of Aho–Corasick trie states `n = T.numStates`. -/
  n : ℕ
  /-- Cumulative string length `‖P‖ = totalLen P`. -/
  totLen : ℕ

/-- Word encoding of `HOGInput` into 2 machine words `(n, totLen)`. -/
word_enc_structure encHOGInput : HOGInput where
  n : wordWords, totLen : wordWords

/-- Registered `WordEncoding` for `HOGInput`. -/
instance : WordEncoding HOGInput := ⟨2, encHOGInput⟩

/-- Word-RAM serialization of an `ACTrieRep α` paired with an arbitrary vertex marking `inH`,
reusing the `2 + 3 * n` layout of `encodeTrie` by storing `inH` in the `bIsPat` slot. -/
def encodeMarkedTrie {α : Type*} (T : ACTrieRep α) (totLen : ℕ)
    (inH : Fin T.numStates → Bool) : List ℕ :=
  encodeTrie { T with isPat := inH } totLen

/-! ## Workspace allocation helper and marking copy loop (`copyIsPatToInHProg`) -/

private theorem clientState_alloc_bind {α : Type} (k : ℕ) (q : ℕ → Memory.Prog α)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (Memory.alloc k >>= q) =
      (Memory.spec 0).clientState ⟨clear s.mem s.frontier k, s.frontier + k⟩ (q s.frontier) :=
  clientState_bind _ _ _

private theorem clientResult_alloc_bind {α : Type} (k : ℕ) (q : ℕ → Memory.Prog α)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (Memory.alloc k >>= q) =
      (Memory.spec 0).clientResult ⟨clear s.mem s.frontier k, s.frontier + k⟩ (q s.frontier) :=
  clientResult_bind _ _ _

private theorem validHistory_alloc_bind {α : Type} {w : ℕ} {s : Memory.State} {k : ℕ}
    {q : ℕ → Memory.Prog α} (hk : Fits w (s.frontier + k))
    (hq : (Memory.spec w).ValidHistory ⟨clear s.mem s.frontier k, s.frontier + k⟩
      ((Memory.spec w).clientHistory ⟨clear s.mem s.frontier k, s.frontier + k⟩ (q s.frontier))) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (Memory.alloc k >>= q)) :=
  validHistory_bind_step (validHistory_alloc hk) hq

private def copyIsPatStep (arg : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := arg.1
  let u := arg.2
  let v ← Memory.read (bIsPat n + u)
  Memory.write (bInH n + u) v
  pure (u + 1)

private abbrev CopyIsPatStepSafe (w : ℕ) (arg : ℕ × ℕ) (_s : Memory.State) : Prop :=
  let n := arg.1
  let u := arg.2
  Fits w 9 ∧ Fits w (bIsPat n + u) ∧ Fits w (bInH n + u) ∧ Fits w (u + 1)

private theorem copyIsPatStep_realizes :
    Realizes .exact copyIsPatStep (appendWords wordWords wordWords) wordWords
      CopyIsPatStepSafe (fun _ _ => 0) := by
  unfold copyIsPatStep
  realize
  all_goals
    rcases h with ⟨h9, h1, h2, h3⟩
    have _ := layout_node_addrs d.1
    first
    | exact h9.of_le (by omega)
    | exact h1.of_le (by omega)
    | exact h2.of_le (by omega)

/-- Copy the `n`-word marking array from `bIsPat n` into `bInH n` (`2 * n` memory ops). -/
def copyIsPatToInHProg (n : ℕ) : Memory.Prog ℕ :=
  iterate copyIsPatStep n n 0

/-- Safety predicate for `copyIsPatToInHProg`. -/
def CopyIsPatToInHSafe (w : ℕ) (n : ℕ) (s : Memory.State) : Prop :=
  iterationSafe copyIsPatStep CopyIsPatStepSafe w n n 0 s

private theorem copyIsPatToInHProg_realizes :
    Realizes .exact copyIsPatToInHProg wordWords wordWords
      CopyIsPatToInHSafe (fun _ _ => 0) := by
  unfold copyIsPatToInHProg
  realize [copyIsPatStep_realizes]
  exact h

private theorem copyIsPatToInHProg_spec {n w : ℕ} (inH : Fin n → Bool)
    (s₀ : Memory.State)
    (hin : ∀ u : Fin n, s₀.mem (bIsPat n + u.val) = if inH u then 1 else 0)
    (hfr : bInH n + n ≤ s₀.frontier)
    (hfit : Fits w (s₀.frontier + 1)) :
    let p := copyIsPatToInHProg n
    let s' := (Memory.spec 0).clientState s₀ p
    CopyIsPatToInHSafe w n s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 2 * n ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(bInH n ≤ a ∧ a < bInH n + n) → s'.mem a = s₀.mem a) ∧
      (∀ u : Fin n, s'.mem (bInH n + u.val) = if inH u then 1 else 0) := by
  have _ := layout_node_addrs n
  let mod : ℕ → Prop := fun a => bInH n ≤ a ∧ a < bInH n + n
  have hfr_e : 3 + 9 * n + n ≤ s₀.frontier := hfr
  let inv : ℕ → ℕ → Memory.State → Prop := fun k u s =>
    u = k ∧ s.frontier = s₀.frontier ∧
      (∀ v : Fin n, s.mem (bIsPat n + v.val) = if inH v then 1 else 0) ∧
      (∀ v : Fin n, v.val < k → s.mem (bInH n + v.val) = if inH v then 1 else 0)
  have hit := iterate_spec copyIsPatStep CopyIsPatStepSafe w n 2 n inv mod
    (fun k hk u s ⟨hu, hsfr, hpat_s, hinH_s⟩ => by
      subst u
      set v : Fin n := ⟨k, hk⟩
      have hread : s.mem (bIsPat n + k) = if inH v then 1 else 0 := hpat_s v
      have hsafe : CopyIsPatStepSafe w (n, k) s := by
        dsimp only [CopyIsPatStepSafe]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega)⟩
      have hv : (Memory.spec w).ValidHistory s
          ((Memory.spec w).clientHistory s (copyIsPatStep (n, k))) := by
        unfold copyIsPatStep
        dsimp only
        refine validHistory_read_bind (by omega) ?_
        refine validHistory_write_bind (by omega)
          (hfit.of_le (by rw [hread]; split_ifs <;> omega)) ?_
        exact validHistory_pure w _ _
      have hmc : memoryCost (copyIsPatStep (n, k)) s ≤ 2 := by
        unfold copyIsPatStep
        exact memoryCost_read_bind_le fun _ _ => memoryCost_write_bind_le fun _ _ => le_rfl
      have hst_eq : (Memory.spec 0).clientState s (copyIsPatStep (n, k)) =
          ⟨Function.update s.mem (bInH n + k) (s.mem (bIsPat n + k)), s.frontier⟩ := rfl
      refine ⟨hsafe, hv, hmc, by rw [hst_eq], fun a ha => ?_, ?_⟩
      · rw [hst_eq]
        simp only [mod] at ha
        exact Function.update_of_ne (by omega) _ _
      · rw [hst_eq]
        refine ⟨rfl, hsfr, fun x => ?_, fun x hx => ?_⟩
        · have hne : bIsPat n + x.val ≠ bInH n + k := by
            have := x.isLt; omega
          exact (Function.update_of_ne hne _ _).trans (hpat_s x)
        · by_cases hxk : x.val = k
          · have hxv : x = v := Fin.ext hxk
            subst hxv
            simp only [v, Function.update_self, hread]
          · have hne : bInH n + x.val ≠ bInH n + k := by omega
            exact (Function.update_of_ne hne _ _).trans (hinH_s x (by omega)))
    0 s₀ ⟨rfl, rfl, hin, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨hsafe, hv, hmc, hfr', hmod, _, _, _, hinH'⟩ := hit
  exact ⟨hsafe, hv, hmc, hfr', hmod, fun u => hinH' u u.isLt⟩

/-! ## Top-level Word-RAM programs for `\label{thm:mainHOG}` and `\label{thm:HOG}` -/

/-- Phase A (`\label{thm:mainHOG}`, part 1): allocate linear workspace and compute all suffix
lists `ℒ_y` into `(bLHead, bLPat, bLNext)`. -/
def buildSuffixListsProg (inp : HOGInput) : Memory.Prog ℕ := do
  let n := inp.n
  let m := inp.totLen + 1
  let _ ← Memory.alloc (wsAllocSize n m)
  let _ ← buildLListsProg ⟨n, m⟩
  pure 0

/-- Safety predicate for `buildSuffixListsProg`. -/
def BuildSuffixListsSafe (w : ℕ) (inp : HOGInput) (s : Memory.State) : Prop :=
  let n := inp.n
  let m := inp.totLen + 1
  let s₁ := (Memory.spec 0).clientState s (Memory.alloc (wsAllocSize n m))
  1 ≤ n ∧ Fits w (wsEnd n m + 1) ∧ BuildLListsSafe w ⟨n, m⟩ s₁

/-- `realize` certificate for `buildSuffixListsProg`. -/
theorem buildSuffixListsProg_realizes :
    Realizes .exact buildSuffixListsProg encHOGInput wordWords
      BuildSuffixListsSafe (fun _ _ => 0) := by
  unfold buildSuffixListsProg
  realize [buildLListsProg_realizes]
  all_goals
    rcases h with ⟨hn, hfit, hL⟩
    have _ := layout_arena_addrs d.n (d.totLen + 1)
    first
    | exact hfit.of_le (by omega)
    | exact hL

/-- Phase B (`\label{thm:mainHOG}`, part 2): given `encodeMarkedTrie T (totalLen P) inH`,
allocate linear workspace, copy `inH` to `bInH`, invert prefix and failure trees, and contract
both trees to compute `E₁` (`bHogPar`) and `E₂` (`bHogFail`). -/
def contractMarkedHOGProg (inp : HOGInput) : Memory.Prog ℕ := do
  let n := inp.n
  let m := inp.totLen + 1
  let _ ← Memory.alloc (wsAllocSize n m)
  let _ ← copyIsPatToInHProg n
  let _ ← buildRevAdjProg ⟨n, bParent, bCHead n, bCNext n⟩
  let _ ← contractTreeProg ⟨n, bCHead n, bCNext n, bHogPar n⟩
  let _ ← buildRevAdjProg ⟨n, bFail n, bFHead n, bFNext n⟩
  let _ ← contractTreeProg ⟨n, bFHead n, bFNext n, bHogFail n⟩
  pure 0

/-- Safety predicate for `contractMarkedHOGProg`. -/
def ContractMarkedHOGSafe (w : ℕ) (inp : HOGInput) (s : Memory.State) : Prop :=
  let n := inp.n
  let m := inp.totLen + 1
  let s₁ := (Memory.spec 0).clientState s (Memory.alloc (wsAllocSize n m))
  let s₂ := (Memory.spec 0).clientState s₁ (copyIsPatToInHProg n)
  let s₃ := (Memory.spec 0).clientState s₂ (buildRevAdjProg ⟨n, bParent, bCHead n, bCNext n⟩)
  let s₄ := (Memory.spec 0).clientState s₃ (contractTreeProg ⟨n, bCHead n, bCNext n, bHogPar n⟩)
  let s₅ := (Memory.spec 0).clientState s₄ (buildRevAdjProg ⟨n, bFail n, bFHead n, bFNext n⟩)
  1 ≤ n ∧ Fits w (wsEnd n m + 1) ∧
    CopyIsPatToInHSafe w n s₁ ∧
    BuildRevAdjSafe w ⟨n, bParent, bCHead n, bCNext n⟩ s₂ ∧
    ContractTreeSafe w ⟨n, bCHead n, bCNext n, bHogPar n⟩ s₃ ∧
    BuildRevAdjSafe w ⟨n, bFail n, bFHead n, bFNext n⟩ s₄ ∧
    ContractTreeSafe w ⟨n, bFHead n, bFNext n, bHogFail n⟩ s₅

/-- `realize` certificate for `contractMarkedHOGProg`. -/
theorem contractMarkedHOGProg_realizes :
    Realizes .exact contractMarkedHOGProg encHOGInput wordWords
      ContractMarkedHOGSafe (fun _ _ => 0) := by
  unfold contractMarkedHOGProg
  realize [copyIsPatToInHProg_realizes, buildRevAdjProg_realizes, contractTreeProg_realizes]
  all_goals
    rcases h with ⟨hn, hfit, hcopy, hrev1, hcon1, hrev2, hcon2⟩
    have _ := layout_node_addrs d.n
    have _ := layout_arena_addrs d.n (d.totLen + 1)
    first
    | exact hfit.of_le (by omega)
    | exact hcopy
    | exact hrev1
    | exact hcon1
    | exact hrev2
    | exact hcon2

/-- Complete Word-RAM HOG construction (`\label{thm:HOG}`, `main.tex:83-86, 361`):
allocates linear workspace (`14 * n + 4 * m` words), builds prefix-tree child lists, builds
suffix lists `ℒ_y`, marks `inH` via repaired Algorithm 3 (`markHOptProg`), contracts prefix-tree
edges `E₁`, builds failure-tree child lists, and contracts suffix links `E₂`. -/
def hogFromTrieProg (inp : HOGInput) : Memory.Prog ℕ := do
  let n := inp.n
  let m := inp.totLen + 1
  let _ ← Memory.alloc (wsAllocSize n m)
  let _ ← buildRevAdjProg ⟨n, bParent, bCHead n, bCNext n⟩
  let _ ← buildLListsProg ⟨n, m⟩
  let _ ← markHOptProg ⟨n, m⟩
  let _ ← contractTreeProg ⟨n, bCHead n, bCNext n, bHogPar n⟩
  let _ ← buildRevAdjProg ⟨n, bFail n, bFHead n, bFNext n⟩
  let _ ← contractTreeProg ⟨n, bFHead n, bFNext n, bHogFail n⟩
  pure 0

/-- Safety predicate for `hogFromTrieProg`. -/
def HogFromTrieSafe (w : ℕ) (inp : HOGInput) (s : Memory.State) : Prop :=
  let n := inp.n
  let m := inp.totLen + 1
  let s₁ := (Memory.spec 0).clientState s (Memory.alloc (wsAllocSize n m))
  let s₂ := (Memory.spec 0).clientState s₁ (buildRevAdjProg ⟨n, bParent, bCHead n, bCNext n⟩)
  let s₃ := (Memory.spec 0).clientState s₂ (buildLListsProg ⟨n, m⟩)
  let s₄ := (Memory.spec 0).clientState s₃ (markHOptProg ⟨n, m⟩)
  let s₅ := (Memory.spec 0).clientState s₄ (contractTreeProg ⟨n, bCHead n, bCNext n, bHogPar n⟩)
  let s₆ := (Memory.spec 0).clientState s₅ (buildRevAdjProg ⟨n, bFail n, bFHead n, bFNext n⟩)
  1 ≤ n ∧ Fits w (wsEnd n m + 1) ∧
    BuildRevAdjSafe w ⟨n, bParent, bCHead n, bCNext n⟩ s₁ ∧
    BuildLListsSafe w ⟨n, m⟩ s₂ ∧
    MarkHOptSafe w ⟨n, m⟩ s₃ ∧
    ContractTreeSafe w ⟨n, bCHead n, bCNext n, bHogPar n⟩ s₄ ∧
    BuildRevAdjSafe w ⟨n, bFail n, bFHead n, bFNext n⟩ s₅ ∧
    ContractTreeSafe w ⟨n, bFHead n, bFNext n, bHogFail n⟩ s₆

/-- `realize` certificate for `hogFromTrieProg`. -/
theorem hogFromTrieProg_realizes :
    Realizes .exact hogFromTrieProg encHOGInput wordWords
      HogFromTrieSafe (fun _ _ => 0) := by
  unfold hogFromTrieProg
  realize [buildRevAdjProg_realizes, buildLListsProg_realizes, markHOptProg_realizes,
    contractTreeProg_realizes]
  all_goals
    rcases h with ⟨hn, hfit, hrev1, hL, hmark, hcon1, hrev2, hcon2⟩
    have _ := layout_node_addrs d.n
    have _ := layout_arena_addrs d.n (d.totLen + 1)
    first
    | exact hfit.of_le (by omega)
    | exact hrev1
    | exact hL
    | exact hmark
    | exact hcon1
    | exact hrev2
    | exact hcon2

/-! ## Compositional specifications of the three top-level programs -/

private theorem depth_parent_lt {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) {u : Fin T.numStates} (hu : u ≠ T.root) :
    T.depth (T.parent u) < T.depth u := by
  rw [hT.depth_eq, hT.depth_eq, hT.str_parent u hu, List.length_dropLast]
  have := hT.depth_pos hu
  rw [hT.depth_eq] at this
  omega

private theorem allocWorkspace_init_spec {α : Type*} (T : ACTrieRep α) (totLen : ℕ) :
    let n := T.numStates
    let m := totLen + 1
    let s₀ := Memory.State.init (encodeTrie T totLen)
    let s₁ := (Memory.spec 0).clientState s₀ (Memory.alloc (wsAllocSize n m))
    s₀.frontier = 3 + 3 * n ∧
    s₁.frontier = wsEnd n m ∧
    (∀ u : Fin n, s₁.mem (bParent + u.val) = (T.parent u).val) ∧
    (∀ u : Fin n, s₁.mem (bFail n + u.val) = (T.fail u).val) ∧
    (∀ u : Fin n, s₁.mem (bIsPat n + u.val) = if T.isPat u then 1 else 0) ∧
    (∀ a, 3 + 3 * n ≤ a → a < wsEnd n m → s₁.mem a = 0) := by
  intro n m s₀ s₁
  have _ := layout_node_addrs n
  have _ := layout_arena_addrs n m
  have _ := layout_node_addrs T.numStates
  have hfr0 : s₀.frontier = 3 + 3 * n := init_frontier_encodeTrie T totLen
  have hs₁_eq : s₁ = ⟨clear s₀.mem (3 + 3 * n) (wsAllocSize n m), wsEnd n m⟩ := by
    change Memory.State.mk (clear s₀.mem s₀.frontier (wsAllocSize n m))
      (s₀.frontier + wsAllocSize n m) = _
    rw [hfr0]
    congr 1
    omega
  have hclear_in : ∀ a < 3 + 3 * n, s₁.mem a = s₀.mem a := fun a ha => by
    rw [hs₁_eq]; exact clear_of_not_owns (by dsimp only [Block.Owns]; omega)
  refine ⟨hfr0, by rw [hs₁_eq],
    fun u => (hclear_in _ (by have := u.isLt; omega)).trans (init_mem_parent T totLen u),
    fun u => (hclear_in _ (by have := u.isLt; omega)).trans (init_mem_fail T totLen u),
    fun u => (hclear_in _ (by have := u.isLt; omega)).trans (init_mem_isPat T totLen u),
    fun a h1 h2 => by
      rw [hs₁_eq]; exact clear_of_owns (by dsimp only [Block.Owns]; omega)⟩

private theorem buildSuffixListsProg_spec {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) {w : ℕ}
    (hw : Fits w (hogWordBound T.numStates (totalLen P))) :
    let words := encodeTrie T (totalLen P)
    let s₀ := Memory.State.init words
    let inp : HOGInput := ⟨T.numStates, totalLen P⟩
    let p := buildSuffixListsProg inp
    let s' := (Memory.spec 0).clientState s₀ p
    BuildSuffixListsSafe w inp s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 25 * (totalLen P + 1) ∧
      s'.frontier = wsEnd T.numStates (totalLen P + 1) ∧
      ∃ lBound, lBound ≤ totalLen P + 1 ∧
        ∀ y : Fin T.numStates,
          ArenaListMem (bLPat T.numStates) (bLNext T.numStates (totalLen P + 1)) lBound
            s'.mem (s'.mem (bLHead T.numStates + y.val)) (lMemList T y) := by
  let n := T.numStates
  let m := totalLen P + 1
  have _ := layout_node_addrs n
  have _ := layout_arena_addrs n m
  have _ := layout_bounds n (totalLen P)
  have _ := layout_bounds T.numStates (totalLen P)
  set s₀ := Memory.State.init (encodeTrie T (totalLen P))
  set s₁ := (Memory.spec 0).clientState s₀ (Memory.alloc (wsAllocSize n m))
  obtain ⟨hfr0, hfr1_eq0, _, hfail1, hpat1, hclear_ws0⟩ := allocWorkspace_init_spec T (totalLen P)
  have hfr1_eq : s₁.frontier = wsEnd n m := hfr1_eq0
  have hclear_ws : ∀ a, 3 + 3 * n ≤ a → a < wsEnd n m → s₁.mem a = 0 := hclear_ws0
  have hlhead1 : ∀ u : Fin n, s₁.mem (bLHead n + u.val) = 0 := fun u =>
    hclear_ws _ (by omega) (by have := u.isLt; omega)
  obtain ⟨hL_safe, hL_v, hL_mc, hL_fr, _, hL_bd, _, hL_mem⟩ :=
    buildLListsProg_spec hT (m := m) le_rfl s₁ hfail1 hpat1 hlhead1 (by rw [hfr1_eq]) hw
  refine ⟨⟨T.numStates_pos, hw, hL_safe⟩, ?_, ?_, ?_, _, hL_bd, ?_⟩
  · unfold buildSuffixListsProg
    dsimp only
    refine validHistory_alloc_bind (by rw [hfr0]; exact hw.of_le (by omega)) ?_
    exact validHistory_bind_step hL_v (validHistory_pure w _ _)
  · unfold buildSuffixListsProg
    dsimp only
    rw [memoryCost_bind', memoryCost_alloc, memoryCost_bind', memoryCost_pure]
    change (wsAllocSize n m + 1) + (memoryCost (buildLListsProg ⟨n, m⟩) s₁ + 0) ≤ _
    dsimp only [n, m] at hL_mc ⊢
    have := hT.numStates_le
    omega
  · unfold buildSuffixListsProg
    dsimp only
    rw [clientState_alloc_bind, clientState_bind, clientState_pure]
    change ((Memory.spec 0).clientState s₁ (buildLListsProg ⟨n, m⟩)).frontier = _
    rw [hL_fr, hfr1_eq]
  · intro y
    unfold buildSuffixListsProg
    dsimp only
    rw [clientState_alloc_bind, clientState_bind, clientState_pure]
    exact hL_mem y

private theorem contractMarkedHOGProg_spec {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) {V : Set (List α)} (hVsub : V ⊆ acVertices P)
    (hrootV : [] ∈ V) {inH : Fin T.numStates → Bool}
    (hinH : ∀ u : Fin T.numStates, inH u = true ↔ T.str u ∈ V)
    {w : ℕ} (hw : Fits w (hogWordBound T.numStates (totalLen P))) :
    let words := encodeMarkedTrie T (totalLen P) inH
    let s₀ := Memory.State.init words
    let inp : HOGInput := ⟨T.numStates, totalLen P⟩
    let p := contractMarkedHOGProg inp
    let s' := (Memory.spec 0).clientState s₀ p
    ContractMarkedHOGSafe w inp s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 80 * (totalLen P + 1) ∧
      s'.frontier = wsEnd T.numStates (totalLen P + 1) ∧
      decodeHOG T s'.mem = ⟨V, IsTreeEdge V, IsSuffixLink V⟩ := by
  let n := T.numStates
  let m := totalLen P + 1
  let Tm : ACTrieRep α := { T with isPat := inH }
  have _ := layout_node_addrs n
  have _ := layout_arena_addrs n m
  have _ := layout_bounds n (totalLen P)
  have _ := layout_node_addrs T.numStates
  have _ := layout_bounds T.numStates (totalLen P)
  have hn : 0 < n := T.numStates_pos
  have hN : n ≤ totalLen P + 1 := hT.numStates_le
  set s₀ := Memory.State.init (encodeMarkedTrie T (totalLen P) inH)
  set s₁ := (Memory.spec 0).clientState s₀ (Memory.alloc (wsAllocSize n m))
  obtain ⟨hfr00, hfr1_eq0, hpar1, hfail1, hinH1_src, hclear_ws0⟩ :=
    allocWorkspace_init_spec Tm (totalLen P)
  have hfr0 : s₀.frontier = 3 + 3 * n := hfr00
  have hfr1_eq : s₁.frontier = wsEnd n m := hfr1_eq0
  have hclear_ws : ∀ a, 3 + 3 * n ≤ a → a < wsEnd n m → s₁.mem a = 0 := hclear_ws0
  -- Step 1: copy `bIsPat` -> `bInH`
  obtain ⟨hcp_safe, hcp_v, hcp_mc, hcp_fr, hcp_mod, hcp_inH⟩ :=
    copyIsPatToInHProg_spec (w := w) inH s₁ hinH1_src
      (by rw [hfr1_eq]; omega) (by rw [hfr1_eq]; exact hw)
  set s₂ := (Memory.spec 0).clientState s₁ (copyIsPatToInHProg n)
  have hfr2_eq : s₂.frontier = wsEnd n m := hcp_fr.trans hfr1_eq
  have hpar2 : ∀ u : Fin n, s₂.mem (bParent + u.val) = (T.parent u).val := fun u =>
    (hcp_mod _ (by have := u.isLt; omega)).trans (hpar1 u)
  have hchead2 : ∀ u : Fin n, s₂.mem (bCHead n + u.val) = 0 := fun u =>
    (hcp_mod _ (by have := u.isLt; omega)).trans
      (hclear_ws _ (by omega)
        (by have := u.isLt; omega))
  -- Step 2: build prefix-tree child lists `(bCHead, bCNext)`
  obtain ⟨hr1_safe, hr1_v, hr1_mc, hr1_fr, hr1_mod, hr1_adj⟩ :=
    buildRevAdjProg_spec (w := w) (bSrc := bParent) (bHead := bCHead n) (bNext := bCNext n)
      hn T.parent s₂ hpar2 hchead2
      (Or.inl (by omega))
      (Or.inl (by omega))
      (Or.inl (by omega))
      (by rw [hfr2_eq]; omega)
      (by rw [hfr2_eq]; omega)
      (by rw [hfr2_eq]; omega)
      (by rw [hfr2_eq]; exact hw.of_le (by omega))
  set s₃ := (Memory.spec 0).clientState s₂ (buildRevAdjProg ⟨n, bParent, bCHead n, bCNext n⟩)
  have hfr3_eq : s₃.frontier = wsEnd n m := hr1_fr.trans hfr2_eq
  have hinH3 : ∀ u : Fin n, s₃.mem (bInH n + u.val) = if inH u then 1 else 0 := fun u =>
    (hr1_mod _ (by have := u.isLt; omega)).trans (hcp_inH u)
  -- Step 3: contract prefix tree into `bHogPar`
  obtain ⟨hc1_safe, hc1_v, hc1_mc, hc1_fr, hc1_mod, hc1_out⟩ :=
    contractTreeProg_spec (w := w) (bHead := bCHead n) (bNext := bCNext n) (bOut := bHogPar n)
      hn T.parent T.depth (fun u hu => depth_parent_lt hT hu)
      hT.depth_lt_numStates inH (contractParent T inH) (contractParent_root T inH)
      (fun u hu => contractParent_of_ne_root hT inH hu) s₃ hr1_adj hinH3
      ⟨Or.inl (by omega),
        Or.inl (by omega)⟩
      ⟨Or.inl (by omega),
        Or.inl (by omega)⟩
      ⟨Or.inr (by omega),
        Or.inr (by omega)⟩
      (by rw [hfr3_eq]; omega)
      (by rw [hfr3_eq]; omega)
      (by rw [hfr3_eq]; omega)
      (by rw [hfr3_eq]; omega)
      (by rw [hfr3_eq]; omega)
      (by rw [hfr3_eq]; exact hw)
  set s₄ := (Memory.spec 0).clientState s₃ (contractTreeProg ⟨n, bCHead n, bCNext n, bHogPar n⟩)
  have hfr4_eq : s₄.frontier = wsEnd n m := hc1_fr.trans hfr3_eq
  have hfail4 : ∀ u : Fin n, s₄.mem (bFail n + u.val) = (T.fail u).val := fun u =>
    (hc1_mod _ (by have := u.isLt; omega)).trans
      ((hr1_mod _ (by have := u.isLt; omega)).trans
        ((hcp_mod _ (by have := u.isLt; omega)).trans (hfail1 u)))
  have hfhead4 : ∀ u : Fin n, s₄.mem (bFHead n + u.val) = 0 := fun u =>
    (hc1_mod _ (by have := u.isLt; omega)).trans
      ((hr1_mod _ (by have := u.isLt; omega)).trans
        ((hcp_mod _ (by have := u.isLt; omega)).trans
          (hclear_ws _ (by omega)
            (by have := u.isLt; omega))))
  -- Step 4: build failure-tree child lists `(bFHead, bFNext)`
  obtain ⟨hr2_safe, hr2_v, hr2_mc, hr2_fr, hr2_mod, hr2_adj⟩ :=
    buildRevAdjProg_spec (w := w) (bSrc := bFail n) (bHead := bFHead n) (bNext := bFNext n)
      hn T.fail s₄ hfail4 hfhead4
      (Or.inl (by omega))
      (Or.inl (by omega))
      (Or.inl (by omega))
      (by rw [hfr4_eq]; omega)
      (by rw [hfr4_eq]; omega)
      (by rw [hfr4_eq]; omega)
      (by rw [hfr4_eq]; exact hw.of_le (by dsimp only [n, m]; omega))
  set s₅ := (Memory.spec 0).clientState s₄ (buildRevAdjProg ⟨n, bFail n, bFHead n, bFNext n⟩)
  have hfr5_eq : s₅.frontier = wsEnd n m := hr2_fr.trans hfr4_eq
  have hinH5 : ∀ u : Fin n, s₅.mem (bInH n + u.val) = if inH u then 1 else 0 := fun u =>
    (hr2_mod _ (by have := u.isLt; omega)).trans
      ((hc1_mod _ (by have := u.isLt; omega)).trans
        (hinH3 u))
  -- Step 5: contract failure tree into `bHogFail`
  obtain ⟨hc2_safe, hc2_v, hc2_mc, hc2_fr, hc2_mod, hc2_out⟩ :=
    contractTreeProg_spec (w := w) (bHead := bFHead n) (bNext := bFNext n) (bOut := bHogFail n)
      hn T.fail T.depth (fun u hu => hT.depth_fail_lt hu)
      hT.depth_lt_numStates inH (contractFail T inH) (contractFail_root T inH)
      (fun u hu => contractFail_of_ne_root hT inH hu) s₅ hr2_adj hinH5
      ⟨Or.inr (by omega),
        Or.inl (by omega)⟩
      ⟨Or.inr (by omega),
        Or.inl (by omega)⟩
      ⟨Or.inr (by omega),
        Or.inr (by omega)⟩
      (by rw [hfr5_eq]; omega)
      (by rw [hfr5_eq]; omega)
      (by rw [hfr5_eq]; omega)
      (by rw [hfr5_eq]; omega)
      (by rw [hfr5_eq]; omega)
      (by rw [hfr5_eq]; exact hw)
  set s₆ := (Memory.spec 0).clientState s₅ (contractTreeProg ⟨n, bFHead n, bFNext n, bHogFail n⟩)
  have hst_final :
      (Memory.spec 0).clientState s₀ (contractMarkedHOGProg ⟨n, totalLen P⟩) = s₆ := by
    unfold contractMarkedHOGProg
    dsimp only
    rw [clientState_alloc_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_pure]
    rfl
  refine ⟨⟨hn, hw, hcp_safe, hr1_safe, hc1_safe, hr2_safe, hc2_safe⟩, ?_, ?_, ?_, ?_⟩
  · unfold contractMarkedHOGProg
    dsimp only
    refine validHistory_alloc_bind
      (by rw [hfr0]; exact hw.of_le (by omega)) ?_
    exact validHistory_bind_step hcp_v
      (validHistory_bind_step hr1_v
        (validHistory_bind_step hc1_v
          (validHistory_bind_step hr2_v
            (validHistory_bind_step hc2_v (validHistory_pure w _ _)))))
  · unfold contractMarkedHOGProg
    dsimp only
    rw [memoryCost_bind', memoryCost_alloc, memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_bind', memoryCost_pure]
    change (wsAllocSize n m + 1) +
      (memoryCost (copyIsPatToInHProg n) s₁ +
        (memoryCost (buildRevAdjProg ⟨n, bParent, bCHead n, bCNext n⟩) s₂ +
          (memoryCost (contractTreeProg ⟨n, bCHead n, bCNext n, bHogPar n⟩) s₃ +
            (memoryCost (buildRevAdjProg ⟨n, bFail n, bFHead n, bFNext n⟩) s₄ +
              (memoryCost (contractTreeProg ⟨n, bFHead n, bFNext n, bHogFail n⟩) s₅ + 0))))) ≤ _
    dsimp only [n, m] at hcp_mc hr1_mc hc1_mc hr2_mc hc2_mc ⊢
    omega
  · rw [hst_final]
    exact hc2_fr.trans hfr5_eq
  · rw [hst_final]
    refine decodeHOG_eq_ofVertices hT hVsub hrootV hinH (fun u => ?_) (fun v => ?_) hc2_out
    · exact (hc2_mod _ (by
        have := u.isLt; omega)).trans (hinH5 u)
    · exact (hc2_mod _ (by
        have := v.isLt; omega)).trans
        ((hr2_mod _ (by have := v.isLt; omega)).trans
          (hc1_out v))

private theorem hogFromTrieProg_spec {α : Type*} [DecidableEq α] {P : List (List α)}
    {T : ACTrieRep α} (hT : T.Valid P) (hne : ∀ p ∈ P, p ≠ [])
    {w : ℕ} (hw : Fits w (hogWordBound T.numStates (totalLen P))) :
    let words := encodeTrie T (totalLen P)
    let s₀ := Memory.State.init words
    let inp : HOGInput := ⟨T.numStates, totalLen P⟩
    let p := hogFromTrieProg inp
    let s' := (Memory.spec 0).clientState s₀ p
    HogFromTrieSafe w inp s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 140 * (totalLen P + 1) ∧
      s'.frontier = wsEnd T.numStates (totalLen P + 1) ∧
      decodeHOG T s'.mem = HOG P := by
  let n := T.numStates
  let m := totalLen P + 1
  have _ := layout_node_addrs n
  have _ := layout_arena_addrs n m
  have _ := layout_bounds n (totalLen P)
  have _ := layout_node_addrs T.numStates
  have _ := layout_arena_addrs T.numStates m
  have _ := layout_bounds T.numStates (totalLen P)
  have hn : 0 < n := T.numStates_pos
  have hN : n ≤ totalLen P + 1 := hT.numStates_le
  set s₀ := Memory.State.init (encodeTrie T (totalLen P))
  set s₁ := (Memory.spec 0).clientState s₀ (Memory.alloc (wsAllocSize n m))
  obtain ⟨hfr00, hfr1_eq0, hpar1, hfail1, hpat1, hclear_ws0⟩ :=
    allocWorkspace_init_spec T (totalLen P)
  have hfr0 : s₀.frontier = 3 + 3 * n := hfr00
  have hfr1_eq : s₁.frontier = wsEnd n m := hfr1_eq0
  have hclear_ws : ∀ a, 3 + 3 * n ≤ a → a < wsEnd n m → s₁.mem a = 0 := hclear_ws0
  have hchead1 : ∀ u : Fin n, s₁.mem (bCHead n + u.val) = 0 := fun u =>
    hclear_ws _ (by omega) (by have := u.isLt; omega)
  -- Phase 1: build prefix-tree child lists `(bCHead, bCNext)`
  obtain ⟨hr1_safe, hr1_v, hr1_mc, hr1_fr, hr1_mod, hr1_adj⟩ :=
    buildRevAdjProg_spec (w := w) (bSrc := bParent) (bHead := bCHead n) (bNext := bCNext n)
      hn T.parent s₁ hpar1 hchead1
      (Or.inl (by omega))
      (Or.inl (by omega))
      (Or.inl (by omega))
      (by rw [hfr1_eq]; omega)
      (by rw [hfr1_eq]; omega)
      (by rw [hfr1_eq]; omega)
      (by rw [hfr1_eq]; exact hw.of_le (by omega))
  set s₂ := (Memory.spec 0).clientState s₁ (buildRevAdjProg ⟨n, bParent, bCHead n, bCNext n⟩)
  have hfr2_eq : s₂.frontier = wsEnd n m := hr1_fr.trans hfr1_eq
  have hfail2 : ∀ u : Fin n, s₂.mem (bFail n + u.val) = (T.fail u).val := fun u =>
    (hr1_mod _ (by have := u.isLt; omega)).trans (hfail1 u)
  have hpat2 : ∀ u : Fin n, s₂.mem (bIsPat n + u.val) = if T.isPat u then 1 else 0 := fun u =>
    (hr1_mod _ (by have := u.isLt; omega)).trans (hpat1 u)
  have hlhead2 : ∀ u : Fin n, s₂.mem (bLHead n + u.val) = 0 := fun u =>
    (hr1_mod _ (by have := u.isLt; omega)).trans
      (hclear_ws _ (by omega)
        (by have := u.isLt; omega))
  -- Phase 2: build suffix lists `ℒ_y` into `(bLHead, bLPat, bLNext)`
  obtain ⟨hL_safe, hL_v, hL_mc, hL_fr, _, hL_bd, hL_mod, hL_mem⟩ :=
    buildLListsProg_spec hT (w := w) (m := m) le_rfl s₂ hfail2 hpat2 hlhead2
      (by rw [hfr2_eq]) hw
  set s₃ := (Memory.spec 0).clientState s₂ (buildLListsProg ⟨n, m⟩)
  have hfr3_eq : s₃.frontier = wsEnd n m := hL_fr.trans hfr2_eq
  have hpat3 : ∀ u : Fin n, s₃.mem (bIsPat n + u.val) = if T.isPat u then 1 else 0 := fun u =>
    (hL_mod _ (by have := u.isLt; omega)).trans
      (hpat2 u)
  have hch3 : ∀ u : Fin n,
      AdjListMem (bCNext n) s₃.mem (s₃.mem (bCHead n + u.val)) (revAdjList n T.parent u) := by
    intro u
    rw [hL_mod _ (by have := u.isLt; omega)]
    exact (hr1_adj u).mono_of_eq fun y _ =>
      hL_mod _ (by have := y.isLt; omega)
  have hshead3 : ∀ u : Fin n, s₃.mem (bSHead n + u.val) = 0 := fun u =>
    (hL_mod _ (by have := u.isLt; omega)).trans
      ((hr1_mod _ (by have := u.isLt; omega)).trans
        (hclear_ws _ (by omega)
          (by have := u.isLt; omega)))
  have hinS3 : ∀ u : Fin n, s₃.mem (bInS n + u.val) = 0 := fun u =>
    (hL_mod _ (by have := u.isLt; omega)).trans
      ((hr1_mod _ (by have := u.isLt; omega)).trans
        (hclear_ws _ (by omega)
          (by have := u.isLt; omega)))
  -- Phase 3: mark HOG vertices via repaired Algorithm 3 (`markHOptProg`)
  obtain ⟨hm_safe, hm_v, hm_mc, hm_fr, hm_mod, hm_inH, hm_iff⟩ :=
    markHOptProg_spec hT hne (w := w) (m := m) le_rfl hL_bd s₃ hpat3 hch3 hL_mem hshead3 hinS3
      (by rw [hfr3_eq]) (by rw [hfr3_eq]; exact hw)
  set s₄ := (Memory.spec 0).clientState s₃ (markHOptProg ⟨n, m⟩)
  have hfr4_eq : s₄.frontier = wsEnd n m := hm_fr.trans hfr3_eq
  let inH := (markHOpt (trieWithRevChildren T) (lMemList T)).inH
  have hinH_iff : ∀ u : Fin n, inH u = true ↔ T.str u ∈ hogVertices P := fun u => by
    rw [← hm_iff u, hm_inH u]
    dsimp only [inH]
    cases (markHOpt (trieWithRevChildren T) (lMemList T)).inH u <;> simp
  have hch4 : ∀ u : Fin n,
      AdjListMem (bCNext n) s₄.mem (s₄.mem (bCHead n + u.val)) (revAdjList n T.parent u) := by
    intro u
    rw [hm_mod _ (by have := u.isLt; omega)]
    exact (hch3 u).mono_of_eq fun y _ =>
      hm_mod _ (by have := y.isLt; omega)
  -- Phase 4a: contract prefix tree into `bHogPar`
  obtain ⟨hc1_safe, hc1_v, hc1_mc, hc1_fr, hc1_mod, hc1_out⟩ :=
    contractTreeProg_spec (w := w) (bHead := bCHead n) (bNext := bCNext n) (bOut := bHogPar n)
      hn T.parent T.depth (fun u hu => depth_parent_lt hT hu)
      hT.depth_lt_numStates inH (contractParent T inH) (contractParent_root T inH)
      (fun u hu => contractParent_of_ne_root hT inH hu) s₄ hch4 hm_inH
      ⟨Or.inl (by omega),
        Or.inl (by omega)⟩
      ⟨Or.inl (by omega),
        Or.inl (by omega)⟩
      ⟨Or.inr (by omega),
        Or.inr (by omega)⟩
      (by rw [hfr4_eq]; omega)
      (by rw [hfr4_eq]; omega)
      (by rw [hfr4_eq]; omega)
      (by rw [hfr4_eq]; omega)
      (by rw [hfr4_eq]; omega)
      (by rw [hfr4_eq]; exact hw)
  set s₅ := (Memory.spec 0).clientState s₄ (contractTreeProg ⟨n, bCHead n, bCNext n, bHogPar n⟩)
  have hfr5_eq : s₅.frontier = wsEnd n m := hc1_fr.trans hfr4_eq
  have hfail5 : ∀ u : Fin n, s₅.mem (bFail n + u.val) = (T.fail u).val := fun u =>
    (hc1_mod _ (by have := u.isLt; omega)).trans
      ((hm_mod _ (by
        have := u.isLt; omega)).trans
        ((hL_mod _ (by have := u.isLt; omega)).trans
          (hfail2 u)))
  have hfhead5 : ∀ u : Fin n, s₅.mem (bFHead n + u.val) = 0 := fun u =>
    (hc1_mod _ (by have := u.isLt; omega)).trans
      ((hm_mod _ (by
        have := u.isLt; omega)).trans
        ((hL_mod _ (by have := u.isLt; omega)).trans
          ((hr1_mod _ (by have := u.isLt; omega)).trans
            (hclear_ws _ (by omega)
              (by have := u.isLt; omega)))))
  -- Phase 4b: build failure-tree child lists `(bFHead, bFNext)`
  obtain ⟨hr2_safe, hr2_v, hr2_mc, hr2_fr, hr2_mod, hr2_adj⟩ :=
    buildRevAdjProg_spec (w := w) (bSrc := bFail n) (bHead := bFHead n) (bNext := bFNext n)
      hn T.fail s₅ hfail5 hfhead5
      (Or.inl (by omega))
      (Or.inl (by omega))
      (Or.inl (by omega))
      (by rw [hfr5_eq]; omega)
      (by rw [hfr5_eq]; omega)
      (by rw [hfr5_eq]; omega)
      (by rw [hfr5_eq]; exact hw.of_le (by dsimp only [n, m]; omega))
  set s₆ := (Memory.spec 0).clientState s₅ (buildRevAdjProg ⟨n, bFail n, bFHead n, bFNext n⟩)
  have hfr6_eq : s₆.frontier = wsEnd n m := hr2_fr.trans hfr5_eq
  have hinH6 : ∀ u : Fin n, s₆.mem (bInH n + u.val) = if inH u then 1 else 0 := fun u =>
    (hr2_mod _ (by have := u.isLt; omega)).trans
      ((hc1_mod _ (by have := u.isLt; omega)).trans
        (hm_inH u))
  -- Phase 4c: contract failure tree into `bHogFail`
  obtain ⟨hc2_safe, hc2_v, hc2_mc, hc2_fr, hc2_mod, hc2_out⟩ :=
    contractTreeProg_spec (w := w) (bHead := bFHead n) (bNext := bFNext n) (bOut := bHogFail n)
      hn T.fail T.depth (fun u hu => hT.depth_fail_lt hu)
      hT.depth_lt_numStates inH (contractFail T inH) (contractFail_root T inH)
      (fun u hu => contractFail_of_ne_root hT inH hu) s₆ hr2_adj hinH6
      ⟨Or.inr (by omega),
        Or.inl (by omega)⟩
      ⟨Or.inr (by omega),
        Or.inl (by omega)⟩
      ⟨Or.inr (by omega),
        Or.inr (by omega)⟩
      (by rw [hfr6_eq]; omega)
      (by rw [hfr6_eq]; omega)
      (by rw [hfr6_eq]; omega)
      (by rw [hfr6_eq]; omega)
      (by rw [hfr6_eq]; omega)
      (by rw [hfr6_eq]; exact hw)
  set s₇ := (Memory.spec 0).clientState s₆ (contractTreeProg ⟨n, bFHead n, bFNext n, bHogFail n⟩)
  have hst_final :
      (Memory.spec 0).clientState s₀ (hogFromTrieProg ⟨n, totalLen P⟩) = s₇ := by
    unfold hogFromTrieProg
    dsimp only
    rw [clientState_alloc_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_bind, clientState_bind, clientState_bind, clientState_pure]
    rfl
  refine ⟨⟨hn, hw, hr1_safe, hL_safe, hm_safe, hc1_safe, hr2_safe, hc2_safe⟩, ?_, ?_, ?_, ?_⟩
  · unfold hogFromTrieProg
    dsimp only
    refine validHistory_alloc_bind
      (by rw [hfr0]; exact hw.of_le (by omega)) ?_
    exact validHistory_bind_step hr1_v
      (validHistory_bind_step hL_v
        (validHistory_bind_step hm_v
          (validHistory_bind_step hc1_v
            (validHistory_bind_step hr2_v
              (validHistory_bind_step hc2_v (validHistory_pure w _ _))))))
  · unfold hogFromTrieProg
    dsimp only
    rw [memoryCost_bind', memoryCost_alloc, memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure]
    change (wsAllocSize n m + 1) +
      (memoryCost (buildRevAdjProg ⟨n, bParent, bCHead n, bCNext n⟩) s₁ +
        (memoryCost (buildLListsProg ⟨n, m⟩) s₂ +
          (memoryCost (markHOptProg ⟨n, m⟩) s₃ +
            (memoryCost (contractTreeProg ⟨n, bCHead n, bCNext n, bHogPar n⟩) s₄ +
              (memoryCost (buildRevAdjProg ⟨n, bFail n, bFHead n, bFNext n⟩) s₅ +
                (memoryCost (contractTreeProg ⟨n, bFHead n, bFNext n, bHogFail n⟩) s₆ + 0)))))) ≤ _
    dsimp only [n, m] at hr1_mc hL_mc hm_mc hc1_mc hr2_mc hc2_mc ⊢
    omega
  · rw [hst_final]
    exact hc2_fr.trans hfr6_eq
  · rw [hst_final, hog_eq_ofVertices]
    refine decodeHOG_eq_ofVertices hT (hogVertices_subset_acVertices hne) (nil_mem_hogVertices P)
      hinH_iff (fun u => ?_) (fun v => ?_) hc2_out
    · exact (hc2_mod _ (by
        have := u.isLt; omega)).trans (hinH6 u)
    · exact (hc2_mod _ (by
        have := v.isLt; omega)).trans
        ((hr2_mod _ (by have := v.isLt; omega)).trans
          (hc1_out v))

/-! ## Uniform Word-RAM Main Theorems (`\label{thm:mainHOG}` and `\label{thm:HOG}`) -/

private theorem header_layout_encodeTrie {α : Type*} (T : ACTrieRep α) (totLen : ℕ)
    (j : Fin 2) :
    (encodeTrie T totLen).getD j.val 0 = encHOGInput ⟨T.numStates, totLen⟩ j := by
  fin_cases j
  · exact encodeTrie_getD_zero T totLen
  · exact encodeTrie_getD_one T totLen

private theorem untouch_zero_of_frontier {α : Type} {r w : ℕ} {frontier : Fin r}
    {words : List ℕ} {p : Memory.Prog α} {y : Data r}
    (hv : (Memory.spec w).ValidHistory (Memory.State.init words)
      ((Memory.spec w).clientHistory (Memory.State.init words) p))
    (hmem : memoryState frontier y = (Memory.spec w).clientState (Memory.State.init words) p) :
    ∀ a, y.regs frontier ≤ a → y.mem a = 0 := by
  intro a ha
  have hfr_eq :
      y.regs frontier = ((Memory.spec w).clientState (Memory.State.init words) p).frontier :=
    congrArg Memory.State.frontier hmem
  have hmem_eq : y.mem a = ((Memory.spec w).clientState (Memory.State.init words) p).mem a :=
    congrFun (congrArg Memory.State.mem hmem) a
  rw [hmem_eq, Memory.mem_clientState_of_frontier_le (Memory.State.init words) p hv
    (hfr_eq ▸ ha)]
  have hle : words.length + 1 ≤ y.regs frontier := by
    rw [hfr_eq]
    exact Memory.frontier_le_clientState (Memory.State.init words) p
  exact Data.init_mem_of_length_lt (r := 0) (by omega)

/-- **Theorem `\label{thm:mainHOG}` (`main.tex:202-205`), Word-RAM model:**
For any alphabet `α` with `[DecidableEq α]`, any finite list `P` of nonempty strings, and any
valid Aho–Corasick trie `T`, both parts of Algorithm 1 outside `Markℋ` admit uniform,
width-blind, rand-free standard-basis Word-RAM programs running in `O(‖P‖)` instructions and
`O(‖P‖)` words of space at word width `w = O(log ‖P‖)`:
1. Suffix-list construction (`progL`) computes valid arena linked lists representing `lMemList T`
   (which satisfies `SuffixListValid T (lMemList T)`).
2. Tree contraction (`progC`) maps any valid marked vertex set `[] ∈ V ⊆ V(𝒜)` (encoded via
   `encodeMarkedTrie T (totalLen P) inH`) to `OverlapGraph.ofVertices V` (in particular, `HOG P`
   when `V = hogVertices P`). -/
theorem thm_mainHOG_wordRAM :
    (∃ r C K pc : ℕ, ∃ progL : Program .standard r,
      ¬progL.ReadsWidth ∧ progL.IsRandFree ∧
      ∃ frontier : Fin r,
      ∀ {α : Type*} [DecidableEq α] (P : List (List α)) (T : ACTrieRep α),
        T.Valid P →
        ∀ w, Fits w (hogWordBound T.numStates (totalLen P)) →
          ∃ y steps lBound,
            Runs w progL (State.init (encodeTrie T (totalLen P))) ⟨pc, y⟩ steps ∧
            step w progL ⟨pc, y⟩ = .halt 0 ∧
            SuffixListValid T (lMemList T) ∧
            lBound ≤ totalLen P + 1 ∧
            (∀ u : Fin T.numStates,
              ArenaListMem (bLPat T.numStates) (bLNext T.numStates (totalLen P + 1)) lBound
                y.mem (y.mem (bLHead T.numStates + u.val)) (lMemList T u)) ∧
            steps + 1 ≤ C * (totalLen P + 1) ∧
            y.regs frontier ≤ K * (totalLen P + 1) ∧
            (∀ a, y.regs frontier ≤ a → y.mem a = 0)) ∧
    (∃ r C K pc : ℕ, ∃ progC : Program .standard r,
      ¬progC.ReadsWidth ∧ progC.IsRandFree ∧
      ∃ frontier : Fin r,
      ∀ {α : Type*} [DecidableEq α] (P : List (List α)) (T : ACTrieRep α),
        T.Valid P →
        ∀ (V : Set (List α)), V ⊆ acVertices P → [] ∈ V →
        ∀ (inH : Fin T.numStates → Bool),
          (∀ u : Fin T.numStates, inH u = true ↔ T.str u ∈ V) →
        ∀ w, Fits w (hogWordBound T.numStates (totalLen P)) →
          ∃ y steps,
            Runs w progC (State.init (encodeMarkedTrie T (totalLen P) inH)) ⟨pc, y⟩ steps ∧
            step w progC ⟨pc, y⟩ = .halt 0 ∧
            decodeHOG T y.mem = ⟨V, IsTreeEdge V, IsSuffixLink V⟩ ∧
            steps + 1 ≤ C * (totalLen P + 1) ∧
            y.regs frontier ≤ K * (totalLen P + 1) ∧
            (∀ a, y.regs frontier ≤ a → y.mem a = 0)) := by
  constructor
  · obtain ⟨r, C, pc, prog0, hnw0, frontier, _, hrun⟩ :=
      buildSuffixListsProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
    refine ⟨r, 26 * C + 1, 24, pc, stripRand prog0, not_readsWidth_stripRand hnw0,
      isRandFree_stripRand prog0, frontier, ?_⟩
    intro α _ P T hT w hw
    have _ := layout_bounds T.numStates (totalLen P)
    let words := encodeTrie T (totalLen P)
    obtain ⟨hsafe, hv, hmc, hfr, lBound, hlbd, hlmem⟩ := buildSuffixListsProg_spec hT hw
    obtain ⟨y, steps, hr, hh, hmem, _, hsteps⟩ := hrun w ⟨T.numStates, totalLen P⟩ words
      (header_layout_encodeTrie T (totalLen P))
      (by rw [encodeTrie_length]; omega)
      (hw.of_le (by rw [encodeTrie_length]; omega))
      (inputFits_encodeTrie T (totalLen P) hw) hsafe hv
    have hmem0 : memoryState frontier y =
        (Memory.spec 0).clientState (Memory.State.init words)
          (buildSuffixListsProg ⟨T.numStates, totalLen P⟩) := by
      rw [hmem, clientState_width]
    have hy_mem : y.mem =
        ((Memory.spec 0).clientState (Memory.State.init words)
          (buildSuffixListsProg ⟨T.numStates, totalLen P⟩)).mem :=
      congrArg Memory.State.mem hmem0
    have hy_fr : y.regs frontier = wsEnd T.numStates (totalLen P + 1) :=
      (congrArg Memory.State.frontier hmem0).trans hfr
    have hN : T.numStates ≤ totalLen P + 1 := hT.numStates_le
    refine ⟨y, steps, lBound, runs_stripRand hr, ?_, suffixListValid_lMemList hT, hlbd,
      fun u => by rw [hy_mem]; exact hlmem u, ?_, ?_, untouch_zero_of_frontier hv hmem⟩
    · have hh' := step_stripRand_of_halt hh
      have hres : (Memory.spec w).clientResult (Memory.State.init words)
          (buildSuffixListsProg ⟨T.numStates, totalLen P⟩) = 0 := by
        rw [clientResult_width]
        unfold buildSuffixListsProg
        dsimp only
        rw [clientResult_alloc_bind, clientResult_bind, clientResult_pure]
      rw [hres] at hh'
      exact hh'
    · have hmc' : memoryCost (buildSuffixListsProg ⟨T.numStates, totalLen P⟩)
          (Memory.State.init words) ≤ 25 * (totalLen P + 1) := hmc
      have hmul : C * (memoryCost (buildSuffixListsProg ⟨T.numStates, totalLen P⟩)
          (Memory.State.init words) + 0 + 1) ≤ C * (26 * (totalLen P + 1)) :=
        Nat.mul_le_mul_left C (by omega)
      calc steps + 1
          ≤ C * (memoryCost (buildSuffixListsProg ⟨T.numStates, totalLen P⟩)
              (Memory.State.init words) + 0 + 1) + 1 := hsteps
        _ ≤ C * (26 * (totalLen P + 1)) + 1 := Nat.add_le_add_right hmul 1
        _ ≤ (26 * C + 1) * (totalLen P + 1) := by
            rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm C 26]
            omega
    · rw [hy_fr]; omega
  · obtain ⟨r, C, pc, prog0, hnw0, frontier, _, hrun⟩ :=
      contractMarkedHOGProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
    refine ⟨r, 81 * C + 1, 24, pc, stripRand prog0, not_readsWidth_stripRand hnw0,
      isRandFree_stripRand prog0, frontier, ?_⟩
    intro α _ P T hT V hVsub hrootV inH hinH w hw
    have _ := layout_bounds T.numStates (totalLen P)
    let Tm : ACTrieRep α := { T with isPat := inH }
    let words := encodeMarkedTrie T (totalLen P) inH
    obtain ⟨hsafe, hv, hmc, hfr, hdec⟩ :=
      contractMarkedHOGProg_spec hT hVsub hrootV hinH hw
    obtain ⟨y, steps, hr, hh, hmem, _, hsteps⟩ := hrun w ⟨T.numStates, totalLen P⟩ words
      (header_layout_encodeTrie Tm (totalLen P))
      (by dsimp only [words, encodeMarkedTrie]; rw [encodeTrie_length]; omega)
      (hw.of_le (by
        dsimp only [words, encodeMarkedTrie]
        rw [encodeTrie_length]; dsimp only; omega))
      (inputFits_encodeTrie Tm (totalLen P) hw) hsafe hv
    have hmem0 : memoryState frontier y =
        (Memory.spec 0).clientState (Memory.State.init words)
          (contractMarkedHOGProg ⟨T.numStates, totalLen P⟩) := by
      rw [hmem, clientState_width]
    have hy_mem : y.mem =
        ((Memory.spec 0).clientState (Memory.State.init words)
          (contractMarkedHOGProg ⟨T.numStates, totalLen P⟩)).mem :=
      congrArg Memory.State.mem hmem0
    have hy_fr : y.regs frontier = wsEnd T.numStates (totalLen P + 1) :=
      (congrArg Memory.State.frontier hmem0).trans hfr
    have hN : T.numStates ≤ totalLen P + 1 := hT.numStates_le
    refine ⟨y, steps, runs_stripRand hr, ?_, by rw [hy_mem]; exact hdec, ?_, ?_,
      untouch_zero_of_frontier hv hmem⟩
    · have hh' := step_stripRand_of_halt hh
      have hres : (Memory.spec w).clientResult (Memory.State.init words)
          (contractMarkedHOGProg ⟨T.numStates, totalLen P⟩) = 0 := by
        rw [clientResult_width]
        unfold contractMarkedHOGProg
        dsimp only
        rw [clientResult_alloc_bind, clientResult_bind, clientResult_bind, clientResult_bind,
          clientResult_bind, clientResult_bind, clientResult_pure]
      rw [hres] at hh'
      exact hh'
    · have hmc' : memoryCost (contractMarkedHOGProg ⟨T.numStates, totalLen P⟩)
          (Memory.State.init words) ≤ 80 * (totalLen P + 1) := hmc
      have hmul : C * (memoryCost (contractMarkedHOGProg ⟨T.numStates, totalLen P⟩)
          (Memory.State.init words) + 0 + 1) ≤ C * (81 * (totalLen P + 1)) :=
        Nat.mul_le_mul_left C (by omega)
      calc steps + 1
          ≤ C * (memoryCost (contractMarkedHOGProg ⟨T.numStates, totalLen P⟩)
              (Memory.State.init words) + 0 + 1) + 1 := hsteps
        _ ≤ C * (81 * (totalLen P + 1)) + 1 := Nat.add_le_add_right hmul 1
        _ ≤ (81 * C + 1) * (totalLen P + 1) := by
            rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm C 81]
            omega
    · rw [hy_fr]; omega

/-- **Main Theorem `\label{thm:HOG}` (`main.tex:83-86, 361`), Word-RAM model:**
There exists a single uniform, width-blind (`¬prog.ReadsWidth`), rand-free (`prog.IsRandFree`),
standard-basis (`Program .standard r`) Word-RAM program that, for every alphabet `α` with
`[DecidableEq α]`, every finite list `P` of nonempty strings (not necessarily prefix-free), every
valid Aho–Corasick trie `T`, and every word width `w` satisfying
`Fits w (hogWordBound T.numStates (totalLen P))` (`w = O(log ‖P‖)`), starts from the serialized
trie `encodeTrie T (totalLen P)`, halts with `decodeHOG T y.mem = HOG P`, executes in at most
`C * (totalLen P + 1)` instructions (`O(‖P‖)` time), and uses at most `K * (totalLen P + 1)`
words of memory (`O(‖P‖)` space, leaving every cell at or above `y.regs frontier` equal to `0`). -/
theorem thm_HOG_wordRAM :
    ∃ r C K pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ frontier : Fin r,
      ∀ {α : Type*} [DecidableEq α] (P : List (List α)) (T : ACTrieRep α),
        T.Valid P → (∀ p ∈ P, p ≠ []) →
        ∀ w, Fits w (hogWordBound T.numStates (totalLen P)) →
          ∃ y steps,
            Runs w prog (State.init (encodeTrie T (totalLen P))) ⟨pc, y⟩ steps ∧
            step w prog ⟨pc, y⟩ = .halt 0 ∧
            decodeHOG T y.mem = HOG P ∧
            steps + 1 ≤ C * (totalLen P + 1) ∧
            y.regs frontier ≤ K * (totalLen P + 1) ∧
            (∀ a, y.regs frontier ≤ a → y.mem a = 0) := by
  obtain ⟨r, C, pc, prog0, hnw0, frontier, _, hrun⟩ :=
    hogFromTrieProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, 141 * C + 1, 24, pc, stripRand prog0, not_readsWidth_stripRand hnw0,
    isRandFree_stripRand prog0, frontier, ?_⟩
  intro α _ P T hT hne w hw
  have _ := layout_bounds T.numStates (totalLen P)
  let words := encodeTrie T (totalLen P)
  obtain ⟨hsafe, hv, hmc, hfr, hdec⟩ := hogFromTrieProg_spec hT hne hw
  obtain ⟨y, steps, hr, hh, hmem, _, hsteps⟩ := hrun w ⟨T.numStates, totalLen P⟩ words
    (header_layout_encodeTrie T (totalLen P))
    (by rw [encodeTrie_length]; omega)
    (hw.of_le (by rw [encodeTrie_length]; omega))
    (inputFits_encodeTrie T (totalLen P) hw) hsafe hv
  have hmem0 : memoryState frontier y =
      (Memory.spec 0).clientState (Memory.State.init words)
        (hogFromTrieProg ⟨T.numStates, totalLen P⟩) := by
    rw [hmem, clientState_width]
  have hy_mem : y.mem =
      ((Memory.spec 0).clientState (Memory.State.init words)
        (hogFromTrieProg ⟨T.numStates, totalLen P⟩)).mem :=
    congrArg Memory.State.mem hmem0
  have hy_fr : y.regs frontier = wsEnd T.numStates (totalLen P + 1) :=
    (congrArg Memory.State.frontier hmem0).trans hfr
  have hN : T.numStates ≤ totalLen P + 1 := hT.numStates_le
  refine ⟨y, steps, runs_stripRand hr, ?_, by rw [hy_mem]; exact hdec, ?_, ?_,
    untouch_zero_of_frontier hv hmem⟩
  · have hh' := step_stripRand_of_halt hh
    have hres : (Memory.spec w).clientResult (Memory.State.init words)
        (hogFromTrieProg ⟨T.numStates, totalLen P⟩) = 0 := by
      rw [clientResult_width]
      unfold hogFromTrieProg
      dsimp only
      rw [clientResult_alloc_bind, clientResult_bind, clientResult_bind, clientResult_bind,
        clientResult_bind, clientResult_bind, clientResult_bind, clientResult_pure]
    rw [hres] at hh'
    exact hh'
  · have hmc' : memoryCost (hogFromTrieProg ⟨T.numStates, totalLen P⟩)
        (Memory.State.init words) ≤ 140 * (totalLen P + 1) := hmc
    have hmul : C * (memoryCost (hogFromTrieProg ⟨T.numStates, totalLen P⟩)
        (Memory.State.init words) + 0 + 1) ≤ C * (141 * (totalLen P + 1)) :=
      Nat.mul_le_mul_left C (by omega)
    calc steps + 1
        ≤ C * (memoryCost (hogFromTrieProg ⟨T.numStates, totalLen P⟩)
            (Memory.State.init words) + 0 + 1) + 1 := hsteps
      _ ≤ C * (141 * (totalLen P + 1)) + 1 := Nat.add_le_add_right hmul 1
      _ ≤ (141 * C + 1) * (totalLen P + 1) := by
          rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm C 141]
          omega
  · rw [hy_fr]; omega

/-- Concrete non-vacuity witness instantiating `thm_HOG_wordRAM` on the Figure 1 instance
`fig1Patterns = {aabaa, aadbd, dbdaa}` and verified 14-state trie `fig1Trie` at word width
`w = 16` (`hogWordBound 14 15 = 306 < 2 ^ 16`). -/
theorem thm_HOG_wordRAM_fig1_witness :
    ∃ r C K pc : ℕ, ∃ prog : Program .standard r,
      ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      ∃ frontier : Fin r, ∃ y steps,
        Runs 16 prog (State.init (encodeTrie fig1Trie (totalLen fig1Patterns))) ⟨pc, y⟩ steps ∧
        step 16 prog ⟨pc, y⟩ = .halt 0 ∧
        decodeHOG fig1Trie y.mem = HOG fig1Patterns ∧
        steps + 1 ≤ C * (totalLen fig1Patterns + 1) ∧
        y.regs frontier ≤ K * (totalLen fig1Patterns + 1) := by
  obtain ⟨r, C, K, pc, prog, hnw, hrf, frontier, hrun⟩ := thm_HOG_wordRAM
  have hne : ∀ p ∈ fig1Patterns, p ≠ [] := by decide
  have hN : fig1Trie.numStates ≤ totalLen fig1Patterns + 1 := fig1Trie_valid.numStates_le
  have htot : totalLen fig1Patterns = 15 := totalLen_fig1Patterns
  have _ := layout_bounds fig1Trie.numStates (totalLen fig1Patterns)
  have hfit16 : Fits 16 (hogWordBound fig1Trie.numStates (totalLen fig1Patterns)) := by
    change hogWordBound fig1Trie.numStates (totalLen fig1Patterns) < 2 ^ 16
    omega
  obtain ⟨y, steps, hr, hh, hdec, hst, hsp, _⟩ :=
    hrun fig1Patterns fig1Trie fig1Trie_valid hne 16 hfit16
  exact ⟨r, C, K, pc, prog, hnw, hrf, frontier, y, steps, hr, hh, hdec, hst, hsp⟩

end Papers.arxiv_2102_02873
