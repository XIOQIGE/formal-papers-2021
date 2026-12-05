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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM Tree and Suffix-Link Contraction (`contractTreeProg`)

This module realizes and verifies Phase 4b of Algorithm 1 (`\label{alg:mainHOG}`,
`\label{thm:mainHOG}`, `main.tex:189-194, 200`): given any rooted tree `(f, dep)` on `Fin n`
represented by descending child linked lists `(bHead, bNext)` and any marking `inH` stored at
`bInH n`, `contractTreeProg` performs an iterative DFS carrying the nearest marked ancestor on an
explicit stack `(bDfsNode, bDfsCur, bDfsMark)` and writes the contracted parent/suffix-link target
of every node into `bOut[0..n)` in at most `20 * n + 5` memory operations.

Applied to the prefix tree (`bCHead`/`bCNext`) it computes `hogParent` (`E₁`, matching
`contractParent`); applied to the failure tree (`bFHead`/`bFNext`) it computes `hogFail` (`E₂`,
matching `contractFail`).

## Main definitions

* `Papers.«arxiv-2102.02873».contractTreeProg`, `ContractTreeSafe`: iterative DFS contraction
  program and Word-RAM safety predicate.

## Main results

* `Papers.«arxiv-2102.02873».contractTreeProg_realizes`: Word-RAM realization certificate.
* `Papers.«arxiv-2102.02873».contractTreeProg_spec`: exact contraction correctness and
  `≤ 20 * n + 5` memory-operation bound.
-/

public section

namespace Papers.arxiv_2102_02873

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Iterative DFS contraction program and `realize` certificate -/

/-- Parameters for iterative DFS tree contraction (`contractTreeProg`). -/
structure ContractArgs where
  /-- Number of trie nodes `n`. -/
  n : ℕ
  /-- Base address of child-list heads `head[0..n)`. -/
  bHead : ℕ
  /-- Base address of child-list next pointers `next[0..n)`. -/
  bNext : ℕ
  /-- Base address of contracted output array `out[0..n)`. -/
  bOut : ℕ

/-- Faithful 4-word encoding of `ContractArgs`. -/
word_enc_structure encContractArgs : ContractArgs where
  n : wordWords, bHead : wordWords, bNext : wordWords, bOut : wordWords

/-- Registered `WordEncoding` for `ContractArgs`. -/
instance : WordEncoding ContractArgs := ⟨4, encContractArgs⟩

private def contractStep (arg : ContractArgs × ℕ) : Memory.Prog ℕ := do
  let a := arg.1
  let sp := arg.2
  let c ← Memory.read (bDfsCur a.n + (sp - 1))
  if 0 < c then do
    let nextSib ← Memory.read (a.bNext + c)
    Memory.write (bDfsCur a.n + (sp - 1)) nextSib
    let anc ← Memory.read (bDfsMark a.n + (sp - 1))
    Memory.write (a.bOut + c) anc
    let mFlag ← Memory.read (bInH a.n + c)
    let newAnc := if mFlag = 0 then anc else c
    Memory.write (bDfsNode a.n + sp) c
    let cc ← Memory.read (a.bHead + c)
    Memory.write (bDfsCur a.n + sp) cc
    Memory.write (bDfsMark a.n + sp) newAnc
    pure (sp + 1)
  else
    pure (sp - 1)

private abbrev ContractStepSafe (w : ℕ) (arg : ContractArgs × ℕ) (s : Memory.State) : Prop :=
  let a := arg.1
  let sp := arg.2
  let c := s.mem (bDfsCur a.n + (sp - 1))
  1 ≤ sp ∧ Fits w 17 ∧ Fits w (bDfsCur a.n + (sp - 1)) ∧
    (0 < c →
      Fits w (a.bNext + c) ∧ Fits w (bDfsMark a.n + (sp - 1)) ∧ Fits w (a.bOut + c) ∧
      Fits w (bInH a.n + c) ∧ Fits w (bDfsNode a.n + sp) ∧ Fits w (a.bHead + c) ∧
      Fits w (bDfsCur a.n + sp) ∧ Fits w (bDfsMark a.n + sp) ∧ Fits w (sp + 1))

private theorem one_le_memoryCost_contractStep (arg : ContractArgs × ℕ)
    (s : Memory.State) : 1 ≤ memoryCost (contractStep arg) s := by
  unfold contractStep
  rw [memoryCost_bind', memoryCost_read]
  omega

private theorem contractStep_realizes :
    Realizes .exact contractStep (appendWords encContractArgs wordWords) wordWords
      ContractStepSafe (fun _ _ => 0) := by
  unfold contractStep
  realize
  all_goals
    rcases h with ⟨h1, h17, h3, h4⟩
    first
      | exact h1
      | exact h17.of_le (by omega)
      | exact h3
      | (have hc := h4 (by omega); rcases hc with ⟨_, _, _, _, _, _, _, _, _⟩; assumption)

/-- Iterative DFS contraction over any rooted tree `(a.bHead, a.bNext)` using marking `bInH`,
writing the nearest marked strict ancestor of every node `v < a.n` into `a.bOut[v]`. -/
def contractTreeProg (a : ContractArgs) : Memory.Prog ℕ := do
  let c0 ← Memory.read (a.bHead + 0)
  Memory.write (bDfsNode a.n + 0) 0
  Memory.write (bDfsCur a.n + 0) c0
  Memory.write (bDfsMark a.n + 0) 0
  Memory.write (a.bOut + 0) 0
  boundedWhile (fun _ (sp : ℕ) => 0 < sp) contractStep a (2 * a.n) 1

/-- Safety predicate for `contractTreeProg`. -/
def ContractTreeSafe (w : ℕ) (a : ContractArgs) (s : Memory.State) : Prop :=
  let s₁ : Memory.State :=
    ⟨Function.update (Function.update (Function.update (Function.update s.mem
      (bDfsNode a.n + 0) 0) (bDfsCur a.n + 0) (s.mem (a.bHead + 0)))
      (bDfsMark a.n + 0) 0) (a.bOut + 0) 0, s.frontier⟩
  Fits w 17 ∧ Fits w (a.bHead + 0) ∧ Fits w (bDfsNode a.n + 0) ∧ Fits w (bDfsCur a.n + 0) ∧
    Fits w (bDfsMark a.n + 0) ∧ Fits w (a.bOut + 0) ∧
    whileSafe (fun _ (sp : ℕ) => 0 < sp) contractStep ContractStepSafe w a (2 * a.n) 1 s₁

/-- `realize` certificate for `contractTreeProg`. -/
theorem contractTreeProg_realizes :
    Realizes .exact contractTreeProg encContractArgs wordWords ContractTreeSafe (fun _ _ => 0) := by
  have hraw : Realizes .exact contractTreeProg encContractArgs wordWords ContractTreeSafe
      (fun a s =>
        let s₁ : Memory.State :=
          ⟨Function.update (Function.update (Function.update (Function.update s.mem
            (bDfsNode a.n + 0) 0) (bDfsCur a.n + 0) (s.mem (a.bHead + 0)))
            (bDfsMark a.n + 0) 0) (a.bOut + 0) 0, s.frontier⟩
        whileWork (fun _ (sp : ℕ) => 0 < sp) contractStep (fun _ _ => 0) a (2 * a.n) 1 s₁) := by
    unfold contractTreeProg
    realize [contractStep_realizes]
    all_goals
      rcases h with ⟨h17, h2, h3, h4, h5, h6, h7⟩
      first
        | exact h17.of_le (by omega)
        | exact h3
        | exact h4
        | exact h5
        | (intro _
           refine whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl) ?_ h7
           intro _ _ _ hs
           exact hs)
  refine hraw.mono_mul 1 fun a s => ?_
  dsimp only
  let s₁ : Memory.State :=
    ⟨Function.update (Function.update (Function.update (Function.update s.mem
      (bDfsNode a.n + 0) 0) (bDfsCur a.n + 0) (s.mem (a.bHead + 0)))
      (bDfsMark a.n + 0) 0) (a.bOut + 0) 0, s.frontier⟩
  have hw := whileWork_zero_le (guard := fun _ (sp : ℕ) => 0 < sp) (body := contractStep)
    one_le_memoryCost_contractStep a (2 * a.n) 1 s₁
  have hmc_eq : memoryCost (contractTreeProg a) s =
      5 + memoryCost (boundedWhile (fun _ (sp : ℕ) => 0 < sp) contractStep a (2 * a.n) 1) s₁ := by
    change 1 + (1 + (1 + (1 + (1 + memoryCost
      (boundedWhile (fun _ (sp : ℕ) => 0 < sp) contractStep a (2 * a.n) 1) s₁)))) = _
    omega
  change whileWork (fun _ (sp : ℕ) => 0 < sp) contractStep (fun _ _ => 0) a (2 * a.n) 1 s₁ ≤
    1 * memoryCost (contractTreeProg a) s + 1
  omega

/-! ## Generic finite-tree subtree partition -/

private def treeReach {n : ℕ} (root : Fin n) (f : Fin n → Fin n) :
    ℕ → Fin n → Fin n → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v => decide (u = v) || (decide (v ≠ root) && treeReach root f k u (f v))

private theorem treeReach_refl {n : ℕ} (root : Fin n) (f : Fin n → Fin n) (k : ℕ) (u : Fin n) :
    treeReach root f k u u = true := by
  cases k <;> simp [treeReach]

private theorem treeReach_at_root {n : ℕ} (root : Fin n) (f : Fin n → Fin n) (k : ℕ) (u : Fin n) :
    treeReach root f k u root = decide (u = root) := by
  cases k <;> simp [treeReach]

private theorem treeReach_of_ge {n : ℕ} {root : Fin n} {f : Fin n → Fin n} {dep : Fin n → ℕ}
    (hdep_f : ∀ u, u ≠ root → dep (f u) < dep u) :
    ∀ k₁ k₂ u v, dep v ≤ k₁ → dep v ≤ k₂ →
      treeReach root f k₁ u v = treeReach root f k₂ u v
  | 0, k₂, u, v, h1, _ => by
    by_cases hv : v = root
    · subst hv; rw [treeReach_at_root, treeReach_at_root]
    · have := hdep_f v hv; omega
  | k₁ + 1, 0, u, v, _, h2 => by
    by_cases hv : v = root
    · subst hv; rw [treeReach_at_root, treeReach_at_root]
    · have := hdep_f v hv; omega
  | k₁ + 1, k₂ + 1, u, v, h1, h2 => by
    by_cases hv : v = root
    · subst hv; rw [treeReach_at_root, treeReach_at_root]
    · simp only [treeReach, hv, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
      have hdf := hdep_f v hv
      rw [treeReach_of_ge hdep_f k₁ k₂ u (f v) (by omega) (by omega)]

private theorem treeReach_dep_le {n : ℕ} {root : Fin n} {f : Fin n → Fin n} {dep : Fin n → ℕ}
    (hdep_f : ∀ u, u ≠ root → dep (f u) < dep u) :
    ∀ k u v, treeReach root f k u v = true → dep u ≤ dep v
  | 0, u, v, h => by
    simp only [treeReach, decide_eq_true_eq] at h
    subst h; exact le_rfl
  | k + 1, u, v, h => by
    simp only [treeReach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | ⟨hvne, htail⟩
    · exact le_rfl
    · exact (treeReach_dep_le hdep_f k u (f v) htail).trans (hdep_f v hvne).le

private theorem treeReach_root {n : ℕ} {root : Fin n} {f : Fin n → Fin n} {dep : Fin n → ℕ}
    (hdep_f : ∀ u, u ≠ root → dep (f u) < dep u) :
    ∀ k v, dep v ≤ k → treeReach root f k root v = true
  | 0, v, hk => by
    by_cases hv : v = root
    · subst hv; simp [treeReach]
    · have := hdep_f v hv; omega
  | k + 1, v, hk => by
    by_cases hv : v = root
    · subst hv; simp [treeReach]
    · simp only [treeReach, hv, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
        Bool.or_eq_true, decide_eq_true_eq]
      right
      exact treeReach_root hdep_f k (f v) (by have := hdep_f v hv; omega)

private theorem treeSubtree_partition {n : ℕ} (hn : 0 < n) {f : Fin n → Fin n} {dep : Fin n → ℕ}
    (hdep_f : ∀ u, u ≠ ⟨0, hn⟩ → dep (f u) < dep u)
    (hdep_lt : ∀ u, dep u < n) (u : Fin n) :
    let root : Fin n := ⟨0, hn⟩
    let sub : Fin n → Finset (Fin n) := fun x =>
      Finset.univ.filter (fun v => treeReach root f n x v = true)
    sub u = insert u ((revAdjList n f u).toFinset.biUnion sub) ∧
      Set.PairwiseDisjoint (revAdjList n f u).toFinset sub ∧
      u ∉ (revAdjList n f u).toFinset.biUnion sub := by
  let root : Fin n := ⟨0, hn⟩
  let sub : Fin n → Finset (Fin n) := fun x =>
    Finset.univ.filter (fun v => treeReach root f n x v = true)
  have hstep_eq : ∀ x v, v ≠ root →
      (treeReach root f n x v = true ↔ x = v ∨ treeReach root f n x (f v) = true) := by
    intro x v hvne
    have h1 : treeReach root f n x v = treeReach root f (n - 1 + 1) x v := by
      congr 1; omega
    rw [h1]
    simp only [treeReach, hvne, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
      Bool.or_eq_true, decide_eq_true_eq]
    have h2 := treeReach_of_ge hdep_f (n - 1) n x (f v)
      (by have := hdep_f v hvne; have := hdep_lt v; omega) (by have := hdep_lt (f v); omega)
    rw [h2]
  have hchild_reach : ∀ c v, c ∈ revAdjList n f u → treeReach root f n c v = true →
      treeReach root f n u v = true := by
    intro c v hc hcv
    have hc_spec := (mem_revAdjList_iff f u c).mp hc
    have hcne : c ≠ root := fun h => by rw [h] at hc_spec; exact Nat.lt_irrefl 0 hc_spec.1
    have hrec : ∀ k v, treeReach root f k c v = true → treeReach root f (k + 1) u v = true := by
      intro k
      induction k with
      | zero =>
        intro v hv
        simp only [treeReach, decide_eq_true_eq] at hv
        subst hv
        rw [treeReach]
        simp only [hcne, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
          Bool.or_eq_true, decide_eq_true_eq]
        right
        rw [hc_spec.2]
        exact treeReach_refl root f 0 u
      | succ k ih =>
        intro v hv
        simp only [treeReach, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
        rcases hv with rfl | ⟨hvne, htail⟩
        · rw [treeReach]
          simp only [hcne, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
            Bool.or_eq_true, decide_eq_true_eq]
          right
          rw [hc_spec.2]
          exact treeReach_refl root f (k + 1) u
        · rw [treeReach]
          simp only [hvne, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
            Bool.or_eq_true, decide_eq_true_eq]
          right
          exact ih (f v) htail
    have h1 := hrec n v hcv
    rwa [treeReach_of_ge hdep_f (n + 1) n u v (by have := hdep_lt v; omega)
      (by have := hdep_lt v; omega)] at h1
  have huniq_child : ∀ v, v ≠ u → treeReach root f n u v = true →
      ∃! c, c ∈ revAdjList n f u ∧ treeReach root f n c v = true := by
    intro v
    have hrec : ∀ d v, dep v = d → v ≠ u → treeReach root f n u v = true →
        ∃! c, c ∈ revAdjList n f u ∧ treeReach root f n c v = true := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro v hdv hvu huv
        have hvne : v ≠ root := by
          intro h0
          subst h0
          rw [treeReach_at_root, decide_eq_true_eq] at huv
          exact hvu huv.symm
        have hfv_reach : treeReach root f n u (f v) = true :=
          ((hstep_eq u v hvne).mp huv).resolve_left (Ne.symm hvu)
        by_cases hfv : f v = u
        · refine ⟨v, ⟨(mem_revAdjList_iff f u v).mpr
              ⟨Nat.pos_of_ne_zero (fun h0 => hvne (Fin.ext h0)), hfv⟩,
            treeReach_refl root f n v⟩, ?_⟩
          rintro c ⟨hc_mem, hcv⟩
          have hc_spec := (mem_revAdjList_iff f u c).mp hc_mem
          have hcne : c ≠ root := fun h => by rw [h] at hc_spec; exact Nat.lt_irrefl 0 hc_spec.1
          rcases (hstep_eq c v hvne).mp hcv with rfl | hcfv
          · rfl
          · rw [hfv] at hcfv
            have h1 := treeReach_dep_le hdep_f n c u hcfv
            have h2 := hdep_f c hcne
            rw [hc_spec.2] at h2
            omega
        · obtain ⟨c, ⟨hc_mem, hcfv⟩, huniq⟩ :=
            ih (dep (f v)) (by rw [← hdv]; exact hdep_f v hvne) (f v) rfl hfv hfv_reach
          refine ⟨c, ⟨hc_mem, (hstep_eq c v hvne).mpr (Or.inr hcfv)⟩, ?_⟩
          rintro c' ⟨hc'_mem, hc'v⟩
          have hc'_spec := (mem_revAdjList_iff f u c').mp hc'_mem
          have hc'ne : c' ≠ v := fun h => hfv (h ▸ hc'_spec.2)
          exact huniq c' ⟨hc'_mem, ((hstep_eq c' v hvne).mp hc'v).resolve_left hc'ne⟩
    exact hrec (dep v) v rfl
  have hunot : u ∉ (revAdjList n f u).toFinset.biUnion sub := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, sub]
    rintro ⟨c, hc_mem, hcu⟩
    have hc_spec := (mem_revAdjList_iff f u c).mp hc_mem
    have hcne : c ≠ root := fun h => by rw [h] at hc_spec; exact Nat.lt_irrefl 0 hc_spec.1
    have h1 := treeReach_dep_le hdep_f n c u hcu
    have h2 := hdep_f c hcne
    rw [hc_spec.2] at h2
    omega
  refine ⟨?_, ?_, hunot⟩
  · ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_biUnion, List.mem_toFinset]
    constructor
    · intro huv
      by_cases hvu : v = u
      · exact Or.inl hvu
      · right
        obtain ⟨c, ⟨hc, hcv⟩, _⟩ := huniq_child v hvu huv
        exact ⟨c, hc, hcv⟩
    · rintro (rfl | ⟨c, hc, hcv⟩)
      · exact treeReach_refl root f n _
      · exact hchild_reach c v hc hcv
  · intro c₁ hc₁ c₂ hc₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have hv₁' : treeReach root f n c₁ v = true := (Finset.mem_filter.mp hv₁).2
    have hv₂' : treeReach root f n c₂ v = true := (Finset.mem_filter.mp hv₂).2
    have hc₁_mem : c₁ ∈ revAdjList n f u := List.mem_toFinset.mp hc₁
    have hc₂_mem : c₂ ∈ revAdjList n f u := List.mem_toFinset.mp hc₂
    have huv : treeReach root f n u v = true := hchild_reach c₁ v hc₁_mem hv₁'
    have hvu : v ≠ u := fun h => by
      subst h
      exact hunot (Finset.mem_biUnion.mpr ⟨c₁, hc₁, hv₁⟩)
    obtain ⟨c, _, huniq⟩ := huniq_child v hvu huv
    exact hne ((huniq c₁ ⟨hc₁_mem, hv₁'⟩).trans (huniq c₂ ⟨hc₂_mem, hv₂'⟩).symm)

/-! ## Exact specification of `contractTreeProg` -/

/-- Exact specification of `contractTreeProg` for any rooted tree `(f, dep)` and any marking `inH`,
computing any `target : Fin n → Fin n` satisfying the nearest-marked-ancestor recurrence in at most
`20 * n + 5` memory operations. -/
theorem contractTreeProg_spec {w n bHead bNext bOut : ℕ} (hn : 0 < n)
    (f : Fin n → Fin n) (dep : Fin n → ℕ)
    (hdep_f : ∀ u : Fin n, u ≠ ⟨0, hn⟩ → dep (f u) < dep u)
    (hdep_lt : ∀ u : Fin n, dep u < n)
    (inH : Fin n → Bool) (target : Fin n → Fin n)
    (htarg0 : target ⟨0, hn⟩ = ⟨0, hn⟩)
    (htarg_step : ∀ u : Fin n, u ≠ ⟨0, hn⟩ →
      target u = if inH (f u) then f u else target (f u))
    (s₀ : Memory.State)
    (hadj : ∀ u : Fin n, AdjListMem bNext s₀.mem (s₀.mem (bHead + u.val)) (revAdjList n f u))
    (hinH : ∀ u : Fin n, s₀.mem (bInH n + u.val) = if inH u then 1 else 0)
    (hdisj_h : (bHead + n ≤ bDfsNode n ∨ bDfsMark n + n ≤ bHead) ∧
      (bHead + n ≤ bOut ∨ bOut + n ≤ bHead))
    (hdisj_n : (bNext + n ≤ bDfsNode n ∨ bDfsMark n + n ≤ bNext) ∧
      (bNext + n ≤ bOut ∨ bOut + n ≤ bNext))
    (hdisj_o : (bOut + n ≤ bInH n ∨ bInH n + n ≤ bOut) ∧
      (bOut + n ≤ bDfsNode n ∨ bDfsMark n + n ≤ bOut))
    (hfr_h : bHead + n ≤ s₀.frontier)
    (hfr_n : bNext + n ≤ s₀.frontier)
    (hfr_o : bOut + n ≤ s₀.frontier)
    (hfr_dfs : bDfsMark n + n ≤ s₀.frontier)
    (hfr_inH : bInH n + n ≤ s₀.frontier)
    (hfit : Fits w (s₀.frontier + 1)) :
    let d : ContractArgs := ⟨n, bHead, bNext, bOut⟩
    let p := contractTreeProg d
    let s' := (Memory.spec 0).clientState s₀ p
    ContractTreeSafe w d s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 20 * n + 5 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬((bDfsNode n ≤ a ∧ a < bDfsMark n + n) ∨ (bOut ≤ a ∧ a < bOut + n)) →
        s'.mem a = s₀.mem a) ∧
      (∀ v : Fin n, s'.mem (bOut + v.val) = (target v).val) := by
  let root : Fin n := ⟨0, hn⟩
  let d : ContractArgs := ⟨n, bHead, bNext, bOut⟩
  have _ := layout_node_addrs n
  have hfr_dfs_e : 3 + 12 * n + n ≤ s₀.frontier := hfr_dfs
  have hfr_inH_e : 3 + 9 * n + n ≤ s₀.frontier := hfr_inH
  have hne_h_dfs : ∀ x < n, ∀ y, bDfsNode n ≤ y → y < bDfsMark n + n → bHead + x ≠ y := by
    intro x hx y hy1 hy2
    rcases hdisj_h.1 with h | h <;> omega
  have hne_h_out : ∀ x < n, ∀ y < n, bHead + x ≠ bOut + y := by
    intro x hx y hy; rcases hdisj_h.2 with h | h <;> omega
  have hne_n_dfs : ∀ x < n, ∀ y, bDfsNode n ≤ y → y < bDfsMark n + n → bNext + x ≠ y := by
    intro x hx y hy1 hy2
    rcases hdisj_n.1 with h | h <;> omega
  have hne_n_out : ∀ x < n, ∀ y < n, bNext + x ≠ bOut + y := by
    intro x hx y hy; rcases hdisj_n.2 with h | h <;> omega
  have hne_o_inH : ∀ x < n, ∀ y < n, bOut + x ≠ bInH n + y := by
    intro x hx y hy
    rcases hdisj_o.1 with h | h <;> omega
  have hne_o_dfs : ∀ x < n, ∀ y, bDfsNode n ≤ y → y < bDfsMark n + n → bOut + x ≠ y := by
    intro x hx y hy1 hy2
    rcases hdisj_o.2 with h | h <;> omega
  clear hdisj_h hdisj_n hdisj_o hfr_dfs hfr_inH
  let sub : Fin n → Finset (Fin n) := fun x =>
    Finset.univ.filter (fun v => treeReach root f n x v = true)
  let ancOf : Fin n → Fin n := fun u => if inH u then u else target u
  have hsub_ind : ∀ k (u : Fin n) (sp₀ : ℕ) (cs : List (Fin n)) (s : Memory.State),
      n - dep u ≤ k → sp₀ ≤ dep u →
      cs.Nodup → (∀ c ∈ cs, c ∈ revAdjList n f u) →
      s.frontier = s₀.frontier →
      (∀ x : Fin n, AdjListMem bNext s.mem (s.mem (bHead + x.val)) (revAdjList n f x)) →
      (∀ x : Fin n, s.mem (bInH n + x.val) = if inH x then 1 else 0) →
      AdjListMem bNext s.mem (s.mem (bDfsCur n + sp₀)) cs →
      s.mem (bDfsMark n + sp₀) = (ancOf u).val →
      ∃ s',
        let steps := 2 * (∑ c ∈ cs.toFinset, (sub c).card) + 1
        BoundedWhilePrefix (fun _ (sp : ℕ) => 0 < sp) contractStep ContractStepSafe w d
          steps (sp₀ + 1) s sp₀ s' (10 * steps) ∧
        s'.frontier = s.frontier ∧
        (∀ a, ¬((bDfsNode n + sp₀ ≤ a ∧ a < bDfsNode n + n) ∨
          (bDfsCur n + sp₀ ≤ a ∧ a < bDfsCur n + n) ∨
          (bDfsMark n + sp₀ ≤ a ∧ a < bDfsMark n + n) ∨
          (∃ v ∈ cs.toFinset.biUnion sub, a = bOut + v.val)) → s'.mem a = s.mem a) ∧
        (∀ v ∈ cs.toFinset.biUnion sub, s'.mem (bOut + v.val) = (target v).val) := by
    intro k
    induction k with
    | zero =>
      intro u _ _ _ hku _ _ _ _ _ _ _ _
      have := hdep_lt u
      omega
    | succ k ih =>
      intro u sp₀ cs
      induction cs with
      | nil =>
        intro s _ hsp _ _ hsfr _ _ hcur _
        generalize hcur_eq : s.mem (bDfsCur n + sp₀) = ptr at hcur
        cases hcur with
        | nil =>
          have hcur0 : s.mem (bDfsCur n + sp₀) = 0 := hcur_eq
          have hsp_lt : sp₀ < n := lt_of_le_of_lt hsp (hdep_lt u)
          have hsafe1 : ContractStepSafe w (d, sp₀ + 1) s := by
            dsimp only [ContractStepSafe, d]
            simp only [Nat.add_sub_cancel, hcur0]
            exact ⟨by omega, hfit.of_le (by omega), hfit.of_le (by omega),
              fun h => absurd h (Nat.lt_irrefl 0)⟩
          have hv1 : (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s (contractStep (d, sp₀ + 1))) := by
            unfold contractStep
            dsimp only [d]
            simp only [Nat.add_sub_cancel]
            refine validHistory_read_bind (by omega) ?_
            rw [hcur0]
            simp only [Nat.lt_irrefl, ↓reduceIte]
            exact validHistory_pure w _ _
          have hmc1 : memoryCost (contractStep (d, sp₀ + 1)) s ≤ 10 := by
            unfold contractStep
            dsimp only [d]
            rw [Nat.add_sub_cancel, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read, hcur0]
            simp only [Nat.lt_irrefl, ↓reduceIte, memoryCost_pure]
            omega
          have hst1 : (Memory.spec 0).clientState s (contractStep (d, sp₀ + 1)) = s := by
            unfold contractStep
            dsimp only [d]
            rw [Nat.add_sub_cancel, clientState_bind_read, hcur0]
            simp only [Nat.lt_irrefl, ↓reduceIte]
            rfl
          have hres1 : (Memory.spec 0).clientResult s (contractStep (d, sp₀ + 1)) = sp₀ := by
            unfold contractStep
            dsimp only [d]
            rw [Nat.add_sub_cancel, clientResult_bind_read, hcur0]
            simp only [Nat.lt_irrefl, ↓reduceIte]
            rfl
          have hp1 := BoundedWhilePrefix.step (guard := fun _ (sp : ℕ) => 0 < sp)
            (body := contractStep) (safe := ContractStepSafe) (w := w) (d := d)
            (Nat.succ_pos sp₀) hsafe1 hv1 hmc1
          rw [hst1, hres1] at hp1
          refine ⟨s, ?_, rfl, fun _ _ => rfl, fun v hv => by simp at hv⟩
          simpa only [List.toFinset_nil, Finset.sum_empty, Nat.mul_zero, Nat.zero_add,
            Nat.mul_one] using hp1
      | cons c cs ihcs =>
        intro s hku hsp hnd hmem hsfr hadj_s hinH_s hcur hmark
        rw [List.nodup_cons] at hnd
        have hc_mem : c ∈ revAdjList n f u := hmem c List.mem_cons_self
        have hc_spec := (mem_revAdjList_iff f u c).mp hc_mem
        have hc_ne : c ≠ root := fun h => by rw [h] at hc_spec; exact Nat.lt_irrefl 0 hc_spec.1
        have hdep_uc : dep u < dep c := by
          have := hdep_f c hc_ne
          rwa [hc_spec.2] at this
        have hsp_lt : sp₀ < n := lt_of_le_of_lt hsp (hdep_lt u)
        have hsp1_le : sp₀ + 1 ≤ dep c := by omega
        have hsp1_lt : sp₀ + 1 < n := lt_of_le_of_lt hsp1_le (hdep_lt c)
        generalize hcur_eq : s.mem (bDfsCur n + sp₀) = ptr at hcur
        cases hcur with
        | cons hc_pos hrest =>
          have hcur_c : s.mem (bDfsCur n + sp₀) = c.val := hcur_eq
          have hnext_lt : s.mem (bNext + c.val) < n := hrest.lt_n hn
          have hhead_lt : s.mem (bHead + c.val) < n := (hadj_s c).lt_n hn
          have hsafe1 : ContractStepSafe w (d, sp₀ + 1) s := by
            dsimp only [ContractStepSafe, d]
            simp only [Nat.add_sub_cancel, hcur_c]
            exact ⟨by omega, hfit.of_le (by omega), hfit.of_le (by omega),
              fun _ => ⟨hfit.of_le (by have := c.isLt; omega),
                hfit.of_le (by omega),
                hfit.of_le (by have := c.isLt; omega),
                hfit.of_le (by have := c.isLt; omega),
                hfit.of_le (by omega),
                hfit.of_le (by have := c.isLt; omega),
                hfit.of_le (by omega),
                hfit.of_le (by omega),
                hfit.of_le (by omega)⟩⟩
          have hnewAnc_eq : (if s.mem (bInH n + c.val) = 0 then (ancOf u).val else c.val) =
              (ancOf c).val := by
            rw [hinH_s c]
            dsimp only [ancOf]
            have htarg_c : target c = ancOf u := by
              rw [htarg_step c hc_ne, hc_spec.2]
            cases hinc : inH c <;> simp [htarg_c, ancOf]
          have hnewAnc_lt : (ancOf c).val < n := (ancOf c).isLt
          have hb_cur : bDfsCur n + sp₀ < s.frontier := by omega
          have hb_next : bNext + c.val < s.frontier := by have := c.isLt; omega
          have hb_mark : bDfsMark n + sp₀ < s.frontier := by omega
          have hb_out : bOut + c.val < s.frontier := by have := c.isLt; omega
          have hb_inH : bInH n + c.val < s.frontier := by have := c.isLt; omega
          have hb_node1 : bDfsNode n + (sp₀ + 1) < s.frontier := by omega
          have hb_head : bHead + c.val < s.frontier := by have := c.isLt; omega
          have hb_cur1 : bDfsCur n + (sp₀ + 1) < s.frontier := by omega
          have hb_mark1 : bDfsMark n + (sp₀ + 1) < s.frontier := by omega
          have hne_mc : bDfsMark n + sp₀ ≠ bDfsCur n + sp₀ := by
            omega
          have hne_ic1 : bInH n + c.val ≠ bOut + c.val := (hne_o_inH c.val c.isLt c.val c.isLt).symm
          have hne_ic2 : bInH n + c.val ≠ bDfsCur n + sp₀ := by
            have := c.isLt; omega
          have hne_hc1 : bHead + c.val ≠ bDfsNode n + (sp₀ + 1) :=
            hne_h_dfs c.val c.isLt _ (by omega)
              (by omega)
          have hne_hc2 : bHead + c.val ≠ bOut + c.val := hne_h_out c.val c.isLt c.val c.isLt
          have hne_hc3 : bHead + c.val ≠ bDfsCur n + sp₀ :=
            hne_h_dfs c.val c.isLt _ (by omega)
              (by omega)
          have hv1 : (Memory.spec w).ValidHistory s
              ((Memory.spec w).clientHistory s (contractStep (d, sp₀ + 1))) := by
            unfold contractStep
            dsimp only [d]
            rw [Nat.add_sub_cancel]
            refine validHistory_read_bind hb_cur ?_
            rw [hcur_c, ite_eq_left hc_pos]
            refine validHistory_read_bind hb_next ?_
            refine validHistory_write_bind hb_cur (hfit.of_le (by omega)) ?_
            refine validHistory_read_bind hb_mark ?_
            dsimp only
            rw [Function.update_of_ne hne_mc, hmark]
            refine validHistory_write_bind hb_out (hfit.of_le (by have := (ancOf u).isLt; omega)) ?_
            refine validHistory_read_bind hb_inH ?_
            dsimp only
            simp only [Function.update_of_ne hne_ic1, Function.update_of_ne hne_ic2, hnewAnc_eq]
            refine validHistory_write_bind hb_node1 (hfit.of_le (by have := c.isLt; omega)) ?_
            refine validHistory_read_bind hb_head ?_
            dsimp only
            rw [Function.update_of_ne hne_hc1, Function.update_of_ne hne_hc2,
              Function.update_of_ne hne_hc3]
            refine validHistory_write_bind hb_cur1 (hfit.of_le (by omega)) ?_
            refine validHistory_write_bind hb_mark1 (hfit.of_le (by omega)) ?_
            exact validHistory_pure w _ _
          have hmc1 : memoryCost (contractStep (d, sp₀ + 1)) s ≤ 10 := by
            unfold contractStep
            dsimp only [d]
            rw [Nat.add_sub_cancel, memoryCost_bind', memoryCost_read, clientResult_read,
              clientState_read, hcur_c, ite_eq_left hc_pos]
            change 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 0))))))))) ≤ 10
            omega
          set s₁ := (Memory.spec 0).clientState s (contractStep (d, sp₀ + 1))
          have hres1 : (Memory.spec 0).clientResult s (contractStep (d, sp₀ + 1)) = sp₀ + 2 := by
            unfold contractStep
            dsimp only [d]
            rw [Nat.add_sub_cancel, clientResult_bind_read, hcur_c, ite_eq_left hc_pos]
            rfl
          have hs₁_eq : s₁ =
              ⟨Function.update (Function.update (Function.update (Function.update
                (Function.update s.mem (bDfsCur n + sp₀) (s.mem (bNext + c.val)))
                (bOut + c.val) (ancOf u).val)
                (bDfsNode n + (sp₀ + 1)) c.val)
                (bDfsCur n + (sp₀ + 1)) (s.mem (bHead + c.val)))
                (bDfsMark n + (sp₀ + 1)) (ancOf c).val, s.frontier⟩ := by
            unfold s₁ contractStep
            dsimp only [d]
            rw [Nat.add_sub_cancel, clientState_bind_read, hcur_c, ite_eq_left hc_pos,
              clientState_bind_read, clientState_bind_write, clientState_bind_read]
            dsimp only
            rw [Function.update_of_ne hne_mc, hmark, clientState_bind_write,
              clientState_bind_read]
            dsimp only
            simp only [Function.update_of_ne hne_ic1, Function.update_of_ne hne_ic2, hnewAnc_eq]
            rw [clientState_bind_write, clientState_bind_read]
            dsimp only
            rw [Function.update_of_ne hne_hc1, Function.update_of_ne hne_hc2,
              Function.update_of_ne hne_hc3, clientState_bind_write, clientState_bind_write]
            rfl
          have hp1 := BoundedWhilePrefix.step (guard := fun _ (sp : ℕ) => 0 < sp)
            (body := contractStep) (safe := ContractStepSafe) (w := w) (d := d)
            (Nat.succ_pos sp₀) hsafe1 hv1 hmc1
          rw [hres1] at hp1
          have hs₁_unchanged : ∀ a,
              a ≠ bDfsCur n + sp₀ → a ≠ bOut + c.val →
              a ≠ bDfsNode n + (sp₀ + 1) → a ≠ bDfsCur n + (sp₀ + 1) →
              a ≠ bDfsMark n + (sp₀ + 1) → s₁.mem a = s.mem a := by
            intro a h1 h2 h3 h4 h5
            rw [hs₁_eq]
            simp only [Function.update_of_ne h5, Function.update_of_ne h4,
              Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
          have hadj₁ : ∀ x : Fin n,
              AdjListMem bNext s₁.mem (s₁.mem (bHead + x.val)) (revAdjList n f x) := by
            intro x
            rw [hs₁_unchanged (bHead + x.val)
              (hne_h_dfs x.val x.isLt _ (by omega)
                (by omega))
              (hne_h_out x.val x.isLt c.val c.isLt)
              (hne_h_dfs x.val x.isLt _ (by omega)
                (by omega))
              (hne_h_dfs x.val x.isLt _ (by omega)
                (by omega))
              (hne_h_dfs x.val x.isLt _ (by omega)
                (by omega))]
            exact (hadj_s x).mono_of_eq fun y _ => hs₁_unchanged (bNext + y.val)
              (hne_n_dfs y.val y.isLt _ (by omega)
                (by omega))
              (hne_n_out y.val y.isLt c.val c.isLt)
              (hne_n_dfs y.val y.isLt _ (by omega)
                (by omega))
              (hne_n_dfs y.val y.isLt _ (by omega)
                (by omega))
              (hne_n_dfs y.val y.isLt _ (by omega)
                (by omega))
          have hinH₁ : ∀ x : Fin n, s₁.mem (bInH n + x.val) = if inH x then 1 else 0 := by
            intro x
            rw [hs₁_unchanged (bInH n + x.val)
              (by have := x.isLt; omega)
              ((hne_o_inH c.val c.isLt x.val x.isLt).symm)
              (by have := x.isLt; omega)
              (by have := x.isLt; omega)
              (by have := x.isLt; omega)]
            exact hinH_s x
          have hcur_c₁ : AdjListMem bNext s₁.mem (s₁.mem (bDfsCur n + (sp₀ + 1)))
              (revAdjList n f c) := by
            have hval : s₁.mem (bDfsCur n + (sp₀ + 1)) = s.mem (bHead + c.val) := by
              rw [hs₁_eq]; dsimp only
              have hne : bDfsCur n + (sp₀ + 1) ≠ bDfsMark n + (sp₀ + 1) := by
                omega
              rw [Function.update_of_ne hne, Function.update_self]
            rw [hval]
            exact (hadj_s c).mono_of_eq fun y _ => hs₁_unchanged (bNext + y.val)
              (hne_n_dfs y.val y.isLt _ (by omega)
                (by omega))
              (hne_n_out y.val y.isLt c.val c.isLt)
              (hne_n_dfs y.val y.isLt _ (by omega)
                (by omega))
              (hne_n_dfs y.val y.isLt _ (by omega)
                (by omega))
              (hne_n_dfs y.val y.isLt _ (by omega)
                (by omega))
          have hmark_c₁ : s₁.mem (bDfsMark n + (sp₀ + 1)) = (ancOf c).val := by
            rw [hs₁_eq]; dsimp only; exact Function.update_self _ _ _
          obtain ⟨s₂, hp2, hfr2, hmod2, hout2⟩ :=
            ih c (sp₀ + 1) (revAdjList n f c) s₁ (by omega) hsp1_le (revAdjList_nodup n f c)
              (fun _ h => h) (by rw [hs₁_eq]; exact hsfr) hadj₁ hinH₁ hcur_c₁ hmark_c₁
          obtain ⟨hpart_c, hdisj_c, hc_not_bi⟩ := treeSubtree_partition hn hdep_f hdep_lt c
          have hpart_c' : sub c = insert c ((revAdjList n f c).toFinset.biUnion sub) := hpart_c
          have hcard_c : (sub c).card =
              1 + ∑ x ∈ (revAdjList n f c).toFinset, (sub x).card := by
            rw [hpart_c', Finset.card_insert_of_notMem hc_not_bi, Finset.card_biUnion hdisj_c]
            exact Nat.add_comm _ 1
          have hs₂_out_c : s₂.mem (bOut + c.val) = (target c).val := by
            have hnot : ¬((bDfsNode n + (sp₀ + 1) ≤ bOut + c.val ∧
                  bOut + c.val < bDfsNode n + n) ∨
                (bDfsCur n + (sp₀ + 1) ≤ bOut + c.val ∧ bOut + c.val < bDfsCur n + n) ∨
                (bDfsMark n + (sp₀ + 1) ≤ bOut + c.val ∧ bOut + c.val < bDfsMark n + n) ∨
                (∃ v ∈ (revAdjList n f c).toFinset.biUnion sub, bOut + c.val = bOut + v.val)) := by
              rintro (h1 | h2 | h3 | ⟨v, hv, heq⟩)
              · exact hne_o_dfs c.val c.isLt (bOut + c.val)
                  (by omega)
                  (by omega) rfl
              · exact hne_o_dfs c.val c.isLt (bOut + c.val)
                  (by omega)
                  (by omega) rfl
              · exact hne_o_dfs c.val c.isLt (bOut + c.val)
                  (by omega)
                  (by omega) rfl
              · have hvc : v = c := Fin.ext (by omega)
                exact hc_not_bi (hvc ▸ hv)
            rw [hmod2 (bOut + c.val) hnot, hs₁_eq]; dsimp only
            have hne1 : bOut + c.val ≠ bDfsMark n + (sp₀ + 1) :=
              hne_o_dfs c.val c.isLt _ (by omega)
                (by omega)
            have hne2 : bOut + c.val ≠ bDfsCur n + (sp₀ + 1) :=
              hne_o_dfs c.val c.isLt _ (by omega)
                (by omega)
            have hne3 : bOut + c.val ≠ bDfsNode n + (sp₀ + 1) :=
              hne_o_dfs c.val c.isLt _ (by omega)
                (by omega)
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_of_ne hne3,
              Function.update_self, htarg_step c hc_ne, hc_spec.2]
          have hs₂_unch_low : ∀ a,
              ¬((bDfsNode n + (sp₀ + 1) ≤ a ∧ a < bDfsNode n + n) ∨
                (bDfsCur n + (sp₀ + 1) ≤ a ∧ a < bDfsCur n + n) ∨
                (bDfsMark n + (sp₀ + 1) ≤ a ∧ a < bDfsMark n + n) ∨
                (bOut ≤ a ∧ a < bOut + n)) → s₂.mem a = s₁.mem a := by
            intro a ha
            exact hmod2 a (by
              rintro (h1 | h2 | h3 | ⟨v, _, heq⟩)
              · exact ha (Or.inl h1)
              · exact ha (Or.inr (Or.inl h2))
              · exact ha (Or.inr (Or.inr (Or.inl h3)))
              · exact ha (Or.inr (Or.inr (Or.inr (by have := v.isLt; omega)))))
          have hadj₂ : ∀ x : Fin n,
              AdjListMem bNext s₂.mem (s₂.mem (bHead + x.val)) (revAdjList n f x) := by
            intro x
            rw [hs₂_unch_low (bHead + x.val) (by
              rintro (h1 | h2 | h3 | h4)
              · exact hne_h_dfs x.val x.isLt _ (by omega)
                  (by omega) rfl
              · exact hne_h_dfs x.val x.isLt _ (by omega)
                  (by omega) rfl
              · exact hne_h_dfs x.val x.isLt _ (by omega)
                  (by omega) rfl
              · exact hne_h_out x.val x.isLt (bHead + x.val - bOut) (by omega) (by omega))]
            exact (hadj₁ x).mono_of_eq fun y _ =>
              hs₂_unch_low (bNext + y.val) (by
                rintro (h1 | h2 | h3 | h4)
                · exact hne_n_dfs y.val y.isLt _ (by omega)
                    (by omega) rfl
                · exact hne_n_dfs y.val y.isLt _ (by omega)
                    (by omega) rfl
                · exact hne_n_dfs y.val y.isLt _ (by omega)
                    (by omega) rfl
                · exact hne_n_out y.val y.isLt (bNext + y.val - bOut) (by omega) (by omega))
          have hinH₂ : ∀ x : Fin n, s₂.mem (bInH n + x.val) = if inH x then 1 else 0 := by
            intro x
            rw [hs₂_unch_low (bInH n + x.val) (by
              rintro (h1 | h2 | h3 | h4)
              · have := x.isLt; omega
              · have := x.isLt; omega
              · have := x.isLt; omega
              · exact hne_o_inH (bInH n + x.val - bOut) (by omega) x.val x.isLt (by omega))]
            exact hinH₁ x
          have hcur₂ : AdjListMem bNext s₂.mem (s₂.mem (bDfsCur n + sp₀)) cs := by
            rw [hs₂_unch_low (bDfsCur n + sp₀) (by
              rintro (h1 | h2 | h3 | h4)
              · omega
              · omega
              · omega
              · exact hne_o_dfs (bDfsCur n + sp₀ - bOut) (by omega) (bDfsCur n + sp₀)
                  (by omega)
                  (by omega) (by omega)), hs₁_eq]
            dsimp only
            have h1 : bDfsCur n + sp₀ ≠ bDfsMark n + (sp₀ + 1) := by
              omega
            have h2 : bDfsCur n + sp₀ ≠ bDfsCur n + (sp₀ + 1) := by omega
            have h3 : bDfsCur n + sp₀ ≠ bDfsNode n + (sp₀ + 1) := by
              omega
            have h4 : bDfsCur n + sp₀ ≠ bOut + c.val :=
              (hne_o_dfs c.val c.isLt _ (by omega)
                (by omega)).symm
            rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
              Function.update_of_ne h4, Function.update_self]
            exact hrest.mono_of_eq fun y _ => by
              rw [hs₂_unch_low (bNext + y.val) (by
                rintro (h1 | h2 | h3 | h4)
                · exact hne_n_dfs y.val y.isLt _ (by omega)
                    (by omega) rfl
                · exact hne_n_dfs y.val y.isLt _ (by omega)
                    (by omega) rfl
                · exact hne_n_dfs y.val y.isLt _ (by omega)
                    (by omega) rfl
                · exact hne_n_out y.val y.isLt (bNext + y.val - bOut) (by omega) (by omega)),
                hs₁_unchanged (bNext + y.val)
                  (hne_n_dfs y.val y.isLt _ (by omega)
                    (by omega))
                  (hne_n_out y.val y.isLt c.val c.isLt)
                  (hne_n_dfs y.val y.isLt _ (by omega)
                    (by omega))
                  (hne_n_dfs y.val y.isLt _ (by omega)
                    (by omega))
                  (hne_n_dfs y.val y.isLt _ (by omega)
                    (by omega))]
          have hmark₂ : s₂.mem (bDfsMark n + sp₀) = (ancOf u).val := by
            rw [hs₂_unch_low (bDfsMark n + sp₀) (by
              rintro (h1 | h2 | h3 | h4)
              · omega
              · omega
              · omega
              · exact hne_o_dfs (bDfsMark n + sp₀ - bOut) (by omega) (bDfsMark n + sp₀)
                  (by omega)
                  (by omega) (by omega)),
              hs₁_unchanged (bDfsMark n + sp₀) (by omega)
                ((hne_o_dfs c.val c.isLt _ (by omega)
                  (by omega)).symm)
                (by omega)
                (by omega) (by omega), hmark]
          obtain ⟨s₃, hp3, hfr3, hmod3, hout3⟩ :=
            ihcs s₂ hku hsp hnd.2 (fun x hx => hmem x (List.mem_cons_of_mem c hx))
              (hfr2.trans (by rw [hs₁_eq]; exact hsfr)) hadj₂ hinH₂ hcur₂ hmark₂
          have hcnot : c ∉ cs.toFinset := by simpa using hnd.1
          have hcomp := (hp1.trans hp2).trans hp3
          have hsteps_eq :
              1 + (2 * (∑ x ∈ (revAdjList n f c).toFinset, (sub x).card) + 1) +
                (2 * (∑ x ∈ cs.toFinset, (sub x).card) + 1) =
              2 * (∑ x ∈ (c :: cs).toFinset, (sub x).card) + 1 := by
            rw [List.toFinset_cons, Finset.sum_insert hcnot]
            omega
          have hcost_eq :
              10 + 10 * (2 * (∑ x ∈ (revAdjList n f c).toFinset, (sub x).card) + 1) +
                10 * (2 * (∑ x ∈ cs.toFinset, (sub x).card) + 1) =
              10 * (2 * (∑ x ∈ (c :: cs).toFinset, (sub x).card) + 1) := by
            rw [List.toFinset_cons, Finset.sum_insert hcnot]
            omega
          rw [hsteps_eq, hcost_eq] at hcomp
          obtain ⟨_, hdisj_u, _⟩ := treeSubtree_partition hn hdep_f hdep_lt u
          refine ⟨s₃, hcomp, hfr3.trans (hfr2.trans (by rw [hs₁_eq])),
            fun a ha => ?_, fun v hv => ?_⟩
          · have ha3 : ¬((bDfsNode n + sp₀ ≤ a ∧ a < bDfsNode n + n) ∨
                (bDfsCur n + sp₀ ≤ a ∧ a < bDfsCur n + n) ∨
                (bDfsMark n + sp₀ ≤ a ∧ a < bDfsMark n + n) ∨
                (∃ v ∈ cs.toFinset.biUnion sub, a = bOut + v.val)) := by
              rintro (h1 | h2 | h3 | ⟨v, hv, heq⟩)
              · exact ha (Or.inl h1)
              · exact ha (Or.inr (Or.inl h2))
              · exact ha (Or.inr (Or.inr (Or.inl h3)))
              · apply ha; right; right; right
                refine ⟨v, ?_, heq⟩
                rw [List.toFinset_cons, Finset.biUnion_insert]
                exact Finset.mem_union_right _ hv
            have ha2 : ¬((bDfsNode n + (sp₀ + 1) ≤ a ∧ a < bDfsNode n + n) ∨
                (bDfsCur n + (sp₀ + 1) ≤ a ∧ a < bDfsCur n + n) ∨
                (bDfsMark n + (sp₀ + 1) ≤ a ∧ a < bDfsMark n + n) ∨
                (∃ v ∈ (revAdjList n f c).toFinset.biUnion sub, a = bOut + v.val)) := by
              rintro (h1 | h2 | h3 | ⟨v, hv, heq⟩)
              · exact ha (Or.inl (by omega))
              · exact ha (Or.inr (Or.inl (by omega)))
              · exact ha (Or.inr (Or.inr (Or.inl (by omega))))
              · apply ha; right; right; right
                refine ⟨v, ?_, heq⟩
                rw [List.toFinset_cons, Finset.biUnion_insert]
                apply Finset.mem_union_left
                rw [hpart_c']
                exact Finset.mem_insert_of_mem hv
            have hne_outc : a ≠ bOut + c.val := by
              intro heq
              apply ha; right; right; right
              refine ⟨c, ?_, heq⟩
              rw [List.toFinset_cons, Finset.biUnion_insert]
              apply Finset.mem_union_left
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, treeReach_refl root f n c⟩
            rw [hmod3 a ha3, hmod2 a ha2]
            exact hs₁_unchanged a
              (fun h => ha (Or.inr (Or.inl (by omega)))) hne_outc
              (fun h => ha (Or.inl (by omega)))
              (fun h => ha (Or.inr (Or.inl (by omega))))
              (fun h => ha (Or.inr (Or.inr (Or.inl (by omega)))))
          · rw [List.toFinset_cons, Finset.biUnion_insert, Finset.mem_union] at hv
            rcases hv with hvc | hvcs
            · have hv_not_cs : v ∉ cs.toFinset.biUnion sub := by
                intro hmem_cs
                rw [Finset.mem_biUnion] at hmem_cs
                obtain ⟨c', hc', hvc'⟩ := hmem_cs
                have hne_cc' : c ≠ c' := fun h => hcnot (h ▸ hc')
                exact Finset.disjoint_left.mp
                  (hdisj_u (List.mem_toFinset.mpr hc_mem)
                    (List.mem_toFinset.mpr (hmem c' (List.mem_cons_of_mem c
                      (List.mem_toFinset.mp hc')))) hne_cc') hvc hvc'
              have hnot3 : ¬((bDfsNode n + sp₀ ≤ bOut + v.val ∧ bOut + v.val < bDfsNode n + n) ∨
                  (bDfsCur n + sp₀ ≤ bOut + v.val ∧ bOut + v.val < bDfsCur n + n) ∨
                  (bDfsMark n + sp₀ ≤ bOut + v.val ∧ bOut + v.val < bDfsMark n + n) ∨
                  (∃ v' ∈ cs.toFinset.biUnion sub, bOut + v.val = bOut + v'.val)) := by
                rintro (h1 | h2 | h3 | ⟨v', hv', heq⟩)
                · exact hne_o_dfs v.val v.isLt (bOut + v.val)
                    (by omega)
                    (by omega) rfl
                · exact hne_o_dfs v.val v.isLt (bOut + v.val)
                    (by omega)
                    (by omega) rfl
                · exact hne_o_dfs v.val v.isLt (bOut + v.val)
                    (by omega)
                    (by omega) rfl
                · have hv'eq : v' = v := Fin.ext (by omega)
                  exact hv_not_cs (hv'eq ▸ hv')
              rw [hmod3 (bOut + v.val) hnot3]
              rw [hpart_c', Finset.mem_insert] at hvc
              rcases hvc with rfl | hvc_sub
              · exact hs₂_out_c
              · exact hout2 v hvc_sub
            · exact hout3 v hvcs
  -- Assemble prologue + root subtree call
  let s₁ : Memory.State :=
    ⟨Function.update (Function.update (Function.update (Function.update s₀.mem
      (bDfsNode n + 0) 0) (bDfsCur n + 0) (s₀.mem (bHead + 0)))
      (bDfsMark n + 0) 0) (bOut + 0) 0, s₀.frontier⟩
  have hhead0_lt : s₀.mem (bHead + 0) < n := (hadj root).lt_n hn
  have hs₁_unch : ∀ a, a ≠ bDfsNode n + 0 → a ≠ bDfsCur n + 0 →
      a ≠ bDfsMark n + 0 → a ≠ bOut + 0 → s₁.mem a = s₀.mem a := by
    intro a h1 h2 h3 h4
    simp only [s₁, Function.update_of_ne h4, Function.update_of_ne h3,
      Function.update_of_ne h2, Function.update_of_ne h1]
  have hadj₁ : ∀ x : Fin n,
      AdjListMem bNext s₁.mem (s₁.mem (bHead + x.val)) (revAdjList n f x) := by
    intro x
    rw [hs₁_unch (bHead + x.val)
      (hne_h_dfs x.val x.isLt _ (by omega)
        (by omega))
      (hne_h_dfs x.val x.isLt _ (by omega)
        (by omega))
      (hne_h_dfs x.val x.isLt _ (by omega)
        (by omega))
      (hne_h_out x.val x.isLt 0 hn)]
    exact (hadj x).mono_of_eq fun y _ =>
      hs₁_unch (bNext + y.val)
        (hne_n_dfs y.val y.isLt _ (by omega)
          (by omega))
        (hne_n_dfs y.val y.isLt _ (by omega)
          (by omega))
        (hne_n_dfs y.val y.isLt _ (by omega)
          (by omega))
        (hne_n_out y.val y.isLt 0 hn)
  have hinH₁ : ∀ x : Fin n, s₁.mem (bInH n + x.val) = if inH x then 1 else 0 := by
    intro x
    rw [hs₁_unch (bInH n + x.val) (by have := x.isLt; omega)
      (by have := x.isLt; omega)
      (by have := x.isLt; omega)
      ((hne_o_inH 0 hn x.val x.isLt).symm)]
    exact hinH x
  have hcur₁ : AdjListMem bNext s₁.mem (s₁.mem (bDfsCur n + 0)) (revAdjList n f root) := by
    have hval : s₁.mem (bDfsCur n + 0) = s₀.mem (bHead + 0) := by
      simp only [s₁]
      have h1 : bDfsCur n + 0 ≠ bOut + 0 :=
        (hne_o_dfs 0 hn _ (by omega)
          (by omega)).symm
      have h2 : bDfsCur n + 0 ≠ bDfsMark n + 0 := by omega
      rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_self]
    rw [hval]
    exact (hadj root).mono_of_eq fun y _ =>
      hs₁_unch (bNext + y.val)
        (hne_n_dfs y.val y.isLt _ (by omega)
          (by omega))
        (hne_n_dfs y.val y.isLt _ (by omega)
          (by omega))
        (hne_n_dfs y.val y.isLt _ (by omega)
          (by omega))
        (hne_n_out y.val y.isLt 0 hn)
  have hanc0 : (ancOf root).val = 0 := by
    dsimp only [ancOf]
    rw [htarg0]
    split_ifs <;> rfl
  have hmark₁ : s₁.mem (bDfsMark n + 0) = (ancOf root).val := by
    rw [hanc0]
    simp only [s₁]
    have h1 : bDfsMark n + 0 ≠ bOut + 0 :=
      (hne_o_dfs 0 hn _ (by omega)
        (by omega)).symm
    rw [Function.update_of_ne h1, Function.update_self]
  obtain ⟨s₂, hp_root, hfr2, hmod2, hout2⟩ :=
    hsub_ind n root 0 (revAdjList n f root) s₁ (by omega) (Nat.zero_le _)
      (revAdjList_nodup n f root) (fun _ h => h) rfl hadj₁ hinH₁ hcur₁ hmark₁
  obtain ⟨hpart_r, hdisj_r, hr_not_bi⟩ := treeSubtree_partition hn hdep_f hdep_lt root
  have hpart_r' : sub root = insert root ((revAdjList n f root).toFinset.biUnion sub) := hpart_r
  have hsub_root : sub root = Finset.univ := by
    ext v
    simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (treeReach_root hdep_f n v (hdep_lt v).le)
  have hsum_root : ∑ c ∈ (revAdjList n f root).toFinset, (sub c).card = n - 1 := by
    have h1 : (sub root).card = 1 + ∑ c ∈ (revAdjList n f root).toFinset, (sub c).card := by
      rw [hpart_r', Finset.card_insert_of_notMem hr_not_bi, Finset.card_biUnion hdisj_r]
      exact Nat.add_comm _ 1
    rw [hsub_root, Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hsteps_le : 2 * (∑ c ∈ (revAdjList n f root).toFinset, (sub c).card) + 1 ≤ 2 * n := by
    omega
  obtain ⟨_, hst_bw, hws_bw, hv_bw, hmc_bw⟩ := hp_root.finish (fuel := 2 * n) (by simp) hsteps_le
  have hs₁_prog : (Memory.spec 0).clientState s₀ (contractTreeProg d) = s₂ := by
    unfold contractTreeProg
    dsimp only [d]
    rw [clientState_bind_read, clientState_bind_write, clientState_bind_write,
      clientState_bind_write, clientState_bind_write]
    exact hst_bw
  have hsafe_all : ContractTreeSafe w d s₀ := by
    dsimp only [ContractTreeSafe, d]
    exact ⟨hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega),
      hfit.of_le (by omega),
      hfit.of_le (by omega),
      hfit.of_le (by omega), hws_bw⟩
  have hv_all : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (contractTreeProg d)) := by
    unfold contractTreeProg
    dsimp only [d]
    refine validHistory_read_bind (by omega) ?_
    refine validHistory_write_bind (by omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; omega) (hfit.of_le (by omega)) ?_
    refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
    refine validHistory_write_bind (by dsimp only; omega) (fits_zero w) ?_
    exact hv_bw
  have hmc_all : memoryCost (contractTreeProg d) s₀ ≤ 20 * n + 5 := by
    change 1 + (1 + (1 + (1 + (1 + memoryCost
      (boundedWhile (fun _ (sp : ℕ) => 0 < sp) contractStep d (2 * n) (0 + 1)) s₁)))) ≤ 20 * n + 5
    omega
  refine ⟨hsafe_all, hv_all, hmc_all, ?_, fun a ha => ?_, fun v => ?_⟩
  · rw [hs₁_prog]; exact hfr2
  · rw [hs₁_prog]
    have ha2 : ¬((bDfsNode n + 0 ≤ a ∧ a < bDfsNode n + n) ∨
        (bDfsCur n + 0 ≤ a ∧ a < bDfsCur n + n) ∨
        (bDfsMark n + 0 ≤ a ∧ a < bDfsMark n + n) ∨
        (∃ v ∈ (revAdjList n f root).toFinset.biUnion sub, a = bOut + v.val)) := by
      rintro (h1 | h2 | h3 | ⟨v, _, heq⟩)
      · exact ha (Or.inl (by omega))
      · exact ha (Or.inl (by omega))
      · exact ha (Or.inl (by omega))
      · exact ha (Or.inr (by have := v.isLt; omega))
    rw [hmod2 a ha2]
    exact hs₁_unch a
      (fun h => ha (Or.inl (by omega)))
      (fun h => ha (Or.inl (by omega)))
      (fun h => ha (Or.inl (by omega)))
      (fun h => ha (Or.inr (by omega)))
  · rw [hs₁_prog]
    by_cases hv0 : v = root
    · subst hv0
      have hnot2 : ¬((bDfsNode n + 0 ≤ bOut + 0 ∧ bOut + 0 < bDfsNode n + n) ∨
          (bDfsCur n + 0 ≤ bOut + 0 ∧ bOut + 0 < bDfsCur n + n) ∨
          (bDfsMark n + 0 ≤ bOut + 0 ∧ bOut + 0 < bDfsMark n + n) ∨
          (∃ v' ∈ (revAdjList n f root).toFinset.biUnion sub, bOut + 0 = bOut + v'.val)) := by
        rintro (h1 | h2 | h3 | ⟨v', hv', heq⟩)
        · exact hne_o_dfs 0 hn (bOut + 0) (by omega)
            (by omega) rfl
        · exact hne_o_dfs 0 hn (bOut + 0) (by omega)
            (by omega) rfl
        · exact hne_o_dfs 0 hn (bOut + 0) (by omega)
            (by omega) rfl
        · have hv'r : v' = root := Fin.ext (by change v'.val = 0; omega)
          exact hr_not_bi (hv'r ▸ hv')
      rw [htarg0]
      change s₂.mem (bOut + 0) = 0
      rw [hmod2 (bOut + 0) hnot2]
      simp [s₁]
    · have hv_mem : v ∈ (revAdjList n f root).toFinset.biUnion sub := by
        have h1 : v ∈ sub root := by rw [hsub_root]; exact Finset.mem_univ v
        rw [hpart_r', Finset.mem_insert] at h1
        exact h1.resolve_left hv0
      exact hout2 v hv_mem

end Papers.arxiv_2102_02873
