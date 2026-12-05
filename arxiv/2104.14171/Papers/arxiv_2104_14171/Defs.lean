module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bulteau, Michael R. Fellows,
   Christian Komusiewicz, Frances Rosamond, "Parameterized String Equations", arXiv:2104.14171,
   https://arxiv.org/abs/2104.14171. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.XP
public import PaperLib.Computability.ParameterizedComplexity.LongestCommonSubsequence.DynamicProgramming
public import PaperLib.Computability.ParameterizedComplexity.LongestCommonSubsequence.WHardness
public import PaperLib.Computability.ParameterizedComplexity.MulticoloredClique

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists

/-!
# String Equations: Core Definitions, Parameters, Variants, and `NP`-Membership

Core problem carriers, multivariate parameters (`t`, `r`, `c`, `k`, `d`), structural restrictions,
binary encodings, `NP`-membership proofs, and the Figure 1 benchmark witness for *Parameterized
String Equations* (Bulteau, Fellows, Komusiewicz, and Rosamond, `arXiv:2104.14171`, §§1–2).

## Main definitions

* `Papers.arxiv_2104_14171.StringEquation`, `StringEquationsSystem`,
  `StringEquationsWithDeletionsInstance`: equations `T → X`, equation systems `E`, and deletion
  instances `(E, d)` over alphabet `ℕ` and block variables `ℕ`.
* `Papers.arxiv_2104_14171.encStringEquation`, `encStringEquations`, `encStringEquationsDel`,
  `encRestricted`: canonical binary multi-tape Turing machine encodings.
* `Papers.arxiv_2104_14171.StringEquationsSystem.maxTargetLen`, `numEquations`, `maxEqSize`,
  `blockVars`, `numBlocks`: multivariate parameters `t`, `r`, `c`, `B`, and `k`.
* `Papers.arxiv_2104_14171.StringEquations`, `StringEquationsEmptyBlocks`,
  `StringEquationsWithDeletions`: decision languages of String Equations and its variants.
* `Papers.arxiv_2104_14171.StringEquationsSystem.IsJoker`, `HasNoJokers`, `IsDuplicateFree`,
  `HasUniqueTarget`, `HasWeakOnlyBorderBlocks`, `HasOnlyBorderBlocks`, `IsAllButOneSize2`:
  structural restrictions studied across §§2–5.

## Main results

* `Papers.arxiv_2104_14171.StringEquationsSystem.numBlocks_le_mul`: `k ≤ r * c` (§2).
* `Papers.arxiv_2104_14171.satisfiesWithDeletions_iff_exists_targets`: equivalence between
  subsequence evaluation and explicit target-letter deletions `T₁', …, T_r'` (§1).
* `Papers.arxiv_2104_14171.StringEquations_mem_NP`, `StringEquationsEmptyBlocks_mem_NP`,
  `StringEquationsWithDeletions_mem_NP`: `NP`-membership of String Equations and variants (§1).
* `Papers.arxiv_2104_14171.fig1System_mem_StringEquations`: concrete Figure 1 solution witness.
-/

public section

namespace Papers.arxiv_2104_14171

open PaperLib PaperLib.Complexity
open Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Carriers and binary encodings -/

/-- A single string equation `target → blocks`, asking for block strings whose concatenation equals
`target`. -/
@[ext]
structure StringEquation where
  /-- Target string `T` over alphabet `ℕ`. -/
  target : List ℕ
  /-- Right-hand side sequence `X` of block variables in `ℕ`. -/
  blocks : List ℕ
  deriving DecidableEq, Inhabited

/-- A system `E = {T₁ → X₁, …, T_r → X_r}` of string equations. -/
@[ext]
structure StringEquationsSystem where
  /-- List of string equations in the system. -/
  equations : List StringEquation
  deriving DecidableEq, Inhabited

/-- An instance `(E, d)` of *String Equations with Deletions*. -/
@[ext]
structure StringEquationsWithDeletionsInstance where
  /-- Underlying system of string equations. -/
  system : StringEquationsSystem
  /-- Maximum total number `d` of deleted target letters across all equations. -/
  maxDeletions : ℕ
  deriving DecidableEq, Inhabited

/-- Canonical binary encoding of `StringEquation` as `(target, blocks)`. -/
def encStringEquation : StringEquation ↪ List Bool :=
  ⟨fun eq ↦ encPair (encList encNat) (encList encNat) (eq.target, eq.blocks), fun x y h ↦ by
    have h' := (encPair (encList encNat) (encList encNat)).injective h
    cases x; cases y; simp_all⟩

@[simp]
theorem encStringEquation_apply (eq : StringEquation) :
    encStringEquation eq = encPair (encList encNat) (encList encNat) (eq.target, eq.blocks) := by
  unfold encStringEquation; rfl

/-- Canonical binary encoding of `StringEquationsSystem`. -/
def encStringEquations : StringEquationsSystem ↪ List Bool :=
  ⟨fun sys ↦ encList encStringEquation sys.equations, fun x y h ↦ by
    have h' := (encList encStringEquation).injective h
    cases x; cases y; simp_all⟩

@[simp]
theorem encStringEquations_apply (sys : StringEquationsSystem) :
    encStringEquations sys = encList encStringEquation sys.equations := by
  unfold encStringEquations; rfl

/-- Canonical binary encoding of `StringEquationsWithDeletionsInstance`. -/
def encStringEquationsDel : StringEquationsWithDeletionsInstance ↪ List Bool :=
  ⟨fun inst ↦ encPair encStringEquations encNat (inst.system, inst.maxDeletions), fun x y h ↦ by
    have h' := (encPair encStringEquations encNat).injective h
    cases x; cases y; simp_all⟩

@[simp]
theorem encStringEquationsDel_apply (inst : StringEquationsWithDeletionsInstance) :
    encStringEquationsDel inst =
      encPair encStringEquations encNat (inst.system, inst.maxDeletions) := by
  unfold encStringEquationsDel; rfl

/-- Canonical binary encoding of a restricted subtype `{x : α // P x}` induced by `enc`. -/
def encRestricted {α : Type} (enc : α ↪ List Bool) (P : α → Prop) : {x : α // P x} ↪ List Bool :=
  (Function.Embedding.subtype P).trans enc

@[simp]
theorem encRestricted_apply {α : Type} (enc : α ↪ List Bool) (P : α → Prop) (x : {x : α // P x}) :
    encRestricted enc P x = enc x.1 := by
  unfold encRestricted; rfl

private theorem computableInDegree_eqFields :
    ComputableInDegree (fun eq : StringEquation ↦ (eq.target, eq.blocks))
      encStringEquation (encPair (encList encNat) (encList encNat)) 1 1 :=
  ComputableInDegree.of_eq fun _ ↦ rfl

/-- Projecting `StringEquation.target` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_eq_target {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → StringEquation} (hf : ComputableInPolyTime f encIn encStringEquation) :
    ComputableInPolyTime (fun a ↦ (f a).target) encIn (encList encNat) :=
  (ComputableInDegree.fst' computableInDegree_eqFields).computableInPolyTime.comp hf

/-- Projecting `StringEquation.blocks` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_eq_blocks {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → StringEquation} (hf : ComputableInPolyTime f encIn encStringEquation) :
    ComputableInPolyTime (fun a ↦ (f a).blocks) encIn (encList encNat) :=
  (ComputableInDegree.snd' computableInDegree_eqFields).computableInPolyTime.comp hf

/-- Constructing a `StringEquation` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_eq_mk {γ : Type} {encIn : γ ↪ List Bool}
    {t b : γ → List ℕ}
    (ht : ComputableInPolyTime t encIn (encList encNat))
    (hb : ComputableInPolyTime b encIn (encList encNat)) :
    ComputableInPolyTime (fun a ↦ (⟨t a, b a⟩ : StringEquation)) encIn encStringEquation :=
  (ht.prod hb).of_enc_eq fun _ ↦ rfl

/-- Projecting `StringEquationsSystem.equations` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_sys_equations {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → StringEquationsSystem} (hf : ComputableInPolyTime f encIn encStringEquations) :
    ComputableInPolyTime (fun a ↦ (f a).equations) encIn (encList encStringEquation) :=
  (ComputableInDegree.of_eq (encIn := encStringEquations)
    (encMid := encList encStringEquation) fun _ ↦ rfl).computableInPolyTime.comp hf

/-- Constructing a `StringEquationsSystem` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_sys_mk {γ : Type} {encIn : γ ↪ List Bool}
    {eqs : γ → List StringEquation}
    (heqs : ComputableInPolyTime eqs encIn (encList encStringEquation)) :
    ComputableInPolyTime (fun a ↦ (⟨eqs a⟩ : StringEquationsSystem)) encIn encStringEquations :=
  heqs.of_enc_eq fun _ ↦ rfl

private theorem computableInDegree_delFields :
    ComputableInDegree (fun inst : StringEquationsWithDeletionsInstance ↦
      (inst.system, inst.maxDeletions))
      encStringEquationsDel (encPair encStringEquations encNat) 1 1 :=
  ComputableInDegree.of_eq fun _ ↦ rfl

/-- Projecting `StringEquationsWithDeletionsInstance.system` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_del_system {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → StringEquationsWithDeletionsInstance}
    (hf : ComputableInPolyTime f encIn encStringEquationsDel) :
    ComputableInPolyTime (fun a ↦ (f a).system) encIn encStringEquations :=
  (ComputableInDegree.fst' computableInDegree_delFields).computableInPolyTime.comp hf

/-- Projecting `StringEquationsWithDeletionsInstance.maxDeletions` is computable in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_del_maxDeletions {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → StringEquationsWithDeletionsInstance}
    (hf : ComputableInPolyTime f encIn encStringEquationsDel) :
    ComputableInPolyTime (fun a ↦ (f a).maxDeletions) encIn encNat :=
  (ComputableInDegree.snd' computableInDegree_delFields).computableInPolyTime.comp hf

/-- Constructing a `StringEquationsWithDeletionsInstance` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_del_mk {γ : Type} {encIn : γ ↪ List Bool}
    {s : γ → StringEquationsSystem} {d : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encStringEquations)
    (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun a ↦ (⟨s a, d a⟩ : StringEquationsWithDeletionsInstance))
      encIn encStringEquationsDel :=
  (hs.prod hd).of_enc_eq fun _ ↦ rfl

/-- Projecting `Subtype.val` from `encRestricted` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_restricted_val {α γ : Type} {enc : α ↪ List Bool} {P : α → Prop}
    {encIn : γ ↪ List Bool} {f : γ → {x : α // P x}}
    (hf : ComputableInPolyTime f encIn (encRestricted enc P)) :
    ComputableInPolyTime (fun a ↦ (f a).1) encIn enc :=
  (ComputableInDegree.of_eq (encIn := encRestricted enc P) (encMid := enc)
    fun _ ↦ rfl).computableInPolyTime.comp hf

/-- Constructing a `{x : α // P x}` under `encRestricted` is computable in polynomial time. -/
theorem computableInPolyTime_restricted_mk {α γ : Type} {enc : α ↪ List Bool} {P : α → Prop}
    {encIn : γ ↪ List Bool} {f : γ → α} (hP : ∀ a, P (f a))
    (hf : ComputableInPolyTime f encIn enc) :
    ComputableInPolyTime (fun a ↦ (⟨f a, hP a⟩ : {x : α // P x}))
      encIn (encRestricted enc P) :=
  hf.of_enc_eq fun _ ↦ rfl

/-! ### Parameters (`t`, `r`, `c`, `k`) and distinct block variables -/

/-- First-occurrence deduplication of a list of block identifiers. -/
@[expose] def distinctBlocks (l : List ℕ) : List ℕ :=
  ((List.range l.length).filter fun i ↦
    (List.range i).all fun j ↦ !(l.getD j 0 == l.getD i 0)).map fun i ↦ l.getD i 0

/-- Membership in `distinctBlocks l` coincides with membership in `l`. -/
@[simp]
theorem mem_distinctBlocks {l : List ℕ} {x : ℕ} : x ∈ distinctBlocks l ↔ x ∈ l := by
  simp only [distinctBlocks, List.mem_map, List.mem_filter, List.mem_range, List.all_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  constructor
  · rintro ⟨i, ⟨hi, -⟩, rfl⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi
  · intro hx
    classical
    have hex : ∃ i, i < l.length ∧ l.getD i 0 = x := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨i, hi, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]⟩
    let i₀ := Nat.find hex
    obtain ⟨hi₀, hval₀⟩ := Nat.find_spec hex
    refine ⟨i₀, ⟨hi₀, fun j hj ↦ ?_⟩, hval₀⟩
    intro heq
    exact Nat.find_min hex hj ⟨by omega, heq.trans hval₀⟩

/-- `distinctBlocks l` has no duplicate entries. -/
theorem nodup_distinctBlocks (l : List ℕ) : (distinctBlocks l).Nodup := by
  unfold distinctBlocks
  rw [List.nodup_map_iff_inj_on ((List.pairwise_lt_range.sublist List.filter_sublist).imp ne_of_lt)]
  intro i hi j hj heq
  simp only [List.mem_filter, List.mem_range, List.all_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne] at hi hj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd heq (hj.2 i hlt)
  · rfl
  · exact absurd heq.symm (hi.2 j hgt)

/-- Length of `distinctBlocks l` is at most `l.length`. -/
theorem length_distinctBlocks_le (l : List ℕ) : (distinctBlocks l).length ≤ l.length := by
  unfold distinctBlocks
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- `distinctBlocks` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_distinctBlocks {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List ℕ} (hf : ComputableInPolyTime f encIn (encList encNat)) :
    ComputableInPolyTime (fun a ↦ distinctBlocks (f a)) encIn (encList encNat) := by
  unfold distinctBlocks
  have hlen : ComputableInPolyTime (fun a ↦ (f a).length) encIn encUnary :=
    (ComputableInPolyTime.length_list _).comp hf
  have hfilt : ComputableInPolyTime
      (fun a ↦ (List.range (f a).length).filter fun i ↦
        (List.range i).all fun j ↦ !((f a).getD j 0 == (f a).getD i 0))
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hlen) ?_
    let encP := encPair encIn encUnary
    refine ComputableInPolyTime.allWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encIn encUnary)) ?_
    let encQ := encPair encP encUnary
    have hjVal := ComputableInPolyTime.listGetDWithInput (encA := encNat)
      (hf.comp ((ComputableInPolyTime.fst encIn encUnary).comp (.fst encP encUnary)))
      (ComputableInPolyTime.snd encP encUnary) 0
    have hiVal := ComputableInPolyTime.listGetDWithInput (encA := encNat)
      (hf.comp ((ComputableInPolyTime.fst encIn encUnary).comp (.fst encP encUnary)))
      ((ComputableInPolyTime.snd encIn encUnary).comp (.fst encP encUnary)) 0
    exact (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_eq' hjVal hiVal)).of_enc_eq fun _ ↦ by
        simp [Bool.beq_eq_decide_eq]
  exact ComputableInPolyTime.mapWithInput hfilt
    (ComputableInPolyTime.listGetDWithInput (encA := encNat)
      (hf.comp (.fst encIn encUnary)) (.snd encIn encUnary) 0)

/-- Distinct block variables `B` occurring in `sys`. -/
@[expose] def StringEquationsSystem.blockVars (sys : StringEquationsSystem) : List ℕ :=
  distinctBlocks (sys.equations.flatMap StringEquation.blocks)

theorem StringEquationsSystem.blockVars_eq (sys : StringEquationsSystem) :
    sys.blockVars = distinctBlocks (sys.equations.flatMap StringEquation.blocks) :=
  rfl

@[simp]
theorem StringEquationsSystem.mem_blockVars_iff {sys : StringEquationsSystem} {b : ℕ} :
    b ∈ sys.blockVars ↔ ∃ eq ∈ sys.equations, b ∈ eq.blocks := by
  simp [StringEquationsSystem.blockVars]

theorem StringEquationsSystem.nodup_blockVars (sys : StringEquationsSystem) :
    sys.blockVars.Nodup :=
  nodup_distinctBlocks _

/-- Parameter `t`: maximum length of any target string in `sys` (`0` when `sys.equations = []`). -/
@[expose] def StringEquationsSystem.maxTargetLen (sys : StringEquationsSystem) : ℕ :=
  (sys.equations.map fun eq ↦ eq.target.length).foldl max 0

theorem StringEquationsSystem.maxTargetLen_eq (sys : StringEquationsSystem) :
    sys.maxTargetLen = (sys.equations.map fun eq ↦ eq.target.length).foldl max 0 :=
  rfl

/-- Parameter `r`: number of equations in `sys`. -/
@[expose] def StringEquationsSystem.numEquations (sys : StringEquationsSystem) : ℕ :=
  sys.equations.length

theorem StringEquationsSystem.numEquations_eq (sys : StringEquationsSystem) :
    sys.numEquations = sys.equations.length :=
  rfl

/-- Parameter `c`: maximum number of block occurrences in the right-hand side of any equation. -/
@[expose] def StringEquationsSystem.maxEqSize (sys : StringEquationsSystem) : ℕ :=
  (sys.equations.map fun eq ↦ eq.blocks.length).foldl max 0

theorem StringEquationsSystem.maxEqSize_eq (sys : StringEquationsSystem) :
    sys.maxEqSize = (sys.equations.map fun eq ↦ eq.blocks.length).foldl max 0 :=
  rfl

/-- Parameter `k`: total number of distinct block variables in `sys`. -/
@[expose] def StringEquationsSystem.numBlocks (sys : StringEquationsSystem) : ℕ :=
  sys.blockVars.length

theorem StringEquationsSystem.numBlocks_eq (sys : StringEquationsSystem) :
    sys.numBlocks = sys.blockVars.length :=
  rfl

private theorem init_le_foldl_max (l : List ℕ) : ∀ init : ℕ, init ≤ l.foldl max init := by
  induction l with
  | nil => intro _; exact le_rfl
  | cons y ys ih => intro init; exact (Nat.le_max_left init y).trans (ih (max init y))

private theorem mem_le_foldl_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    ∀ init : ℕ, x ≤ l.foldl max init := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    intro init
    rcases List.mem_cons.1 hx with rfl | hys
    · exact (Nat.le_max_right init x).trans (init_le_foldl_max ys (max init x))
    · exact ih hys (max init y)

/-- Every equation's target length is bounded by `sys.maxTargetLen`. -/
theorem StringEquationsSystem.target_length_le_maxTargetLen {sys : StringEquationsSystem}
    {eq : StringEquation} (heq : eq ∈ sys.equations) :
    eq.target.length ≤ sys.maxTargetLen :=
  mem_le_foldl_max (List.mem_map_of_mem (f := fun e : StringEquation ↦ e.target.length) heq) 0

/-- Every equation's block-list length is bounded by `sys.maxEqSize`. -/
theorem StringEquationsSystem.blocks_length_le_maxEqSize {sys : StringEquationsSystem}
    {eq : StringEquation} (heq : eq ∈ sys.equations) :
    eq.blocks.length ≤ sys.maxEqSize :=
  mem_le_foldl_max (List.mem_map_of_mem (f := fun e : StringEquation ↦ e.blocks.length) heq) 0

/-- **Parameter inequality `k ≤ r * c`** (`arXiv:2104.14171`, §2): the total number of distinct
block variables is at most `numEquations * maxEqSize`. -/
theorem StringEquationsSystem.numBlocks_le_mul (sys : StringEquationsSystem) :
    sys.numBlocks ≤ sys.numEquations * sys.maxEqSize := by
  calc sys.numBlocks
      ≤ (sys.equations.flatMap StringEquation.blocks).length :=
        length_distinctBlocks_le _
    _ = (sys.equations.map fun eq ↦ eq.blocks.length).sum := List.length_flatMap
    _ ≤ sys.equations.length • sys.maxEqSize := by
        rw [ ← List.length_map (f := fun eq : StringEquation ↦ eq.blocks.length)]
        refine List.sum_le_length_nsmul _ _ ?_
        intro x hx
        obtain ⟨eq, heq, rfl⟩ := List.mem_map.1 hx
        exact sys.blocks_length_le_maxEqSize heq
    _ = sys.numEquations * sys.maxEqSize := by simp [StringEquationsSystem.numEquations]

private theorem foldl_max_le {l : List ℕ} {init B : ℕ} (hi : init ≤ B) (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hi
  | cons x xs ih =>
    exact ih (max_le hi (hl x List.mem_cons_self)) fun y hy ↦ hl y (List.mem_cons_of_mem x hy)

/-- `blockVars` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_blockVars {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → StringEquationsSystem} (hf : ComputableInPolyTime f encIn encStringEquations) :
    ComputableInPolyTime (fun a ↦ (f a).blockVars) encIn (encList encNat) := by
  unfold StringEquationsSystem.blockVars
  refine computableInPolyTime_distinctBlocks ?_
  exact ComputableInPolyTime.flatMapWithInput (f := fun _ eq ↦ eq.blocks)
    (computableInPolyTime_sys_equations hf)
    (computableInPolyTime_eq_blocks (.snd _ _))

private theorem computableInPolyTime_listMaxUnary {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List ℕ} (hf : ComputableInPolyTime f encIn (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).foldl max 0) encIn encUnary := by
  have heq : ∀ l : List ℕ,
      l.foldl max 0 = (((0 :: l).filter fun x ↦ (0 :: l).all fun y ↦ decide (y ≤ x)).getD 0 0) := by
    intro l
    have hmem : l.foldl max 0 ∈ 0 :: l := by
      induction l using List.reverseRecOn with
      | nil => simp
      | append_singleton xs x ih =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rcases le_total (xs.foldl max 0) x with hle | hge
        · rw [max_eq_right hle]
          exact List.mem_cons_of_mem 0 (List.mem_append_right _ List.mem_cons_self)
        · rw [max_eq_left hge]
          rcases List.mem_cons.1 ih with h0 | hxs
          · rw [h0]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem 0 (List.mem_append_left _ hxs)
    have hall : ∀ y ∈ (0 :: l), y ≤ l.foldl max 0 := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hyl
      · exact Nat.zero_le _
      · exact mem_le_foldl_max hyl 0
    set filt := (0 :: l).filter fun x ↦ (0 :: l).all fun y ↦ decide (y ≤ x)
    have hfilt_mem : l.foldl max 0 ∈ filt := by
      simp only [filt, List.mem_filter, List.all_eq_true, decide_eq_true_eq]
      exact ⟨hmem, hall⟩
    have hfilt_eq : ∀ z ∈ filt, z = l.foldl max 0 := by
      intro z hz
      simp only [filt, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at hz
      exact le_antisymm (hall z hz.1) (hz.2 _ hmem)
    rcases hfd : filt with _ | ⟨z, zs⟩
    · rw [hfd] at hfilt_mem; simp at hfilt_mem
    · simp only [List.getD_cons_zero]
      exact (hfilt_eq z (hfd ▸ List.mem_cons_self)).symm
  simp only [heq]
  have hcons := ComputableInPolyTime.cons' (ComputableInPolyTime.const 0) hf
  have hfilt : ComputableInPolyTime
      (fun a ↦ (0 :: f a).filter fun x ↦ (0 :: f a).all fun y ↦ decide (y ≤ x))
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hcons ?_
    let encP := encPair encIn encUnary
    refine ComputableInPolyTime.allWithInput (hcons.comp (.fst encIn encUnary)) ?_
    exact ComputableInPolyTime.unary_le'
      (.snd encP encUnary) ((ComputableInPolyTime.snd encIn encUnary).comp (.fst encP encUnary))
  exact ComputableInPolyTime.listGetDWithInput (encA := encUnary) hfilt
    (ComputableInPolyTime.const 0) 0

/-- `maxTargetLen` is computable in polynomial time with unary output. -/
@[fun_prop]
theorem computableInPolyTime_maxTargetLen {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → StringEquationsSystem} (hf : ComputableInPolyTime f encIn encStringEquations) :
    ComputableInPolyTime (fun a ↦ (f a).maxTargetLen) encIn encUnary := by
  unfold StringEquationsSystem.maxTargetLen
  refine computableInPolyTime_listMaxUnary ?_
  exact ComputableInPolyTime.mapWithInput (f := fun _ eq ↦ eq.target.length)
    (computableInPolyTime_sys_equations hf)
    ((ComputableInPolyTime.length_list _).comp (computableInPolyTime_eq_target (.snd _ _)))

/-- `numEquations` is computable in polynomial time with unary output. -/
@[fun_prop]
theorem computableInPolyTime_numEquations {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → StringEquationsSystem} (hf : ComputableInPolyTime f encIn encStringEquations) :
    ComputableInPolyTime (fun a ↦ (f a).numEquations) encIn encUnary :=
  (ComputableInPolyTime.length_list _).comp (computableInPolyTime_sys_equations hf)

/-- `maxEqSize` is computable in polynomial time with unary output. -/
@[fun_prop]
theorem computableInPolyTime_maxEqSize {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → StringEquationsSystem} (hf : ComputableInPolyTime f encIn encStringEquations) :
    ComputableInPolyTime (fun a ↦ (f a).maxEqSize) encIn encUnary := by
  unfold StringEquationsSystem.maxEqSize
  refine computableInPolyTime_listMaxUnary ?_
  exact ComputableInPolyTime.mapWithInput (f := fun _ eq ↦ eq.blocks.length)
    (computableInPolyTime_sys_equations hf)
    ((ComputableInPolyTime.length_list _).comp (computableInPolyTime_eq_blocks (.snd _ _)))

/-- `numBlocks` is computable in polynomial time with unary output. -/
@[fun_prop]
theorem computableInPolyTime_numBlocks {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → StringEquationsSystem} (hf : ComputableInPolyTime f encIn encStringEquations) :
    ComputableInPolyTime (fun a ↦ (f a).numBlocks) encIn encUnary :=
  (ComputableInPolyTime.length_list _).comp (computableInPolyTime_blockVars hf)

/-! ### Satisfaction semantics and problem languages -/

/-- Well-formedness of a single string equation (`T ≠ []` and `X ≠ []`, `arXiv:2104.14171`, §1). -/
@[expose] def StringEquation.WellFormed (eq : StringEquation) : Prop :=
  eq.target ≠ [] ∧ eq.blocks ≠ []

theorem StringEquation.wellFormed_iff {eq : StringEquation} :
    eq.WellFormed ↔ eq.target ≠ [] ∧ eq.blocks ≠ [] :=
  Iff.rfl

/-- Well-formedness of a system of string equations. -/
@[expose] def StringEquationsSystem.WellFormed (sys : StringEquationsSystem) : Prop :=
  ∀ eq ∈ sys.equations, eq.WellFormed

theorem StringEquationsSystem.wellFormed_iff {sys : StringEquationsSystem} :
    sys.WellFormed ↔ ∀ eq ∈ sys.equations, eq.WellFormed :=
  Iff.rfl

/-- Boolean test for `StringEquationsSystem.WellFormed`. -/
def wellFormedBool (sys : StringEquationsSystem) : Bool :=
  sys.equations.all fun eq ↦ decide (1 ≤ eq.target.length) && decide (1 ≤ eq.blocks.length)

@[simp]
theorem wellFormedBool_eq_true_iff {sys : StringEquationsSystem} :
    wellFormedBool sys = true ↔ sys.WellFormed := by
  simp only [wellFormedBool, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    StringEquationsSystem.WellFormed, StringEquation.WellFormed, ← List.length_pos_iff_ne_nil]
  rfl

@[fun_prop]
theorem computableInPolyTime_wellFormedBool {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → StringEquationsSystem} (hf : ComputableInPolyTime f encIn encStringEquations) :
    ComputableInPolyTime (fun a ↦ wellFormedBool (f a)) encIn encBool := by
  unfold wellFormedBool
  refine ComputableInPolyTime.allWithInput (computableInPolyTime_sys_equations hf) ?_
  have ht := (ComputableInPolyTime.length_list _).comp
    (computableInPolyTime_eq_target (.snd encIn encStringEquation))
  have hb := (ComputableInPolyTime.length_list _).comp
    (computableInPolyTime_eq_blocks (.snd encIn encStringEquation))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) ht)
    (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hb)

/-- Concatenation `σ(X) = ∏_{i=1}^c σ(X_i)` of assigned block strings. -/
@[expose] def evalBlocks (σ : ℕ → List ℕ) (blocks : List ℕ) : List ℕ :=
  blocks.flatMap σ

theorem evalBlocks_eq_flatMap (σ : ℕ → List ℕ) (blocks : List ℕ) :
    evalBlocks σ blocks = blocks.flatMap σ :=
  rfl

@[simp]
theorem evalBlocks_nil (σ : ℕ → List ℕ) : evalBlocks σ [] = [] := by
  unfold evalBlocks; rfl

@[simp]
theorem evalBlocks_cons (σ : ℕ → List ℕ) (b : ℕ) (bs : List ℕ) :
    evalBlocks σ (b :: bs) = σ b ++ evalBlocks σ bs := by
  unfold evalBlocks; rfl

@[simp]
theorem evalBlocks_append (σ : ℕ → List ℕ) (bs₁ bs₂ : List ℕ) :
    evalBlocks σ (bs₁ ++ bs₂) = evalBlocks σ bs₁ ++ evalBlocks σ bs₂ :=
  List.flatMap_append

/-- Satisfaction of a single string equation `T → X` by assignment `σ`: `σ(X) = T`. -/
@[expose] def SatisfiesEquation (σ : ℕ → List ℕ) (eq : StringEquation) : Prop :=
  evalBlocks σ eq.blocks = eq.target

theorem satisfiesEquation_iff {σ : ℕ → List ℕ} {eq : StringEquation} :
    SatisfiesEquation σ eq ↔ evalBlocks σ eq.blocks = eq.target :=
  Iff.rfl

/-- Satisfaction of a system of string equations by a **non-erasing** assignment `σ`
(`σ(b) ≠ []` for all `b ∈ B`). -/
@[expose] def SatisfiesSystem (σ : ℕ → List ℕ) (sys : StringEquationsSystem) : Prop :=
  (∀ b ∈ sys.blockVars, σ b ≠ []) ∧ ∀ eq ∈ sys.equations, SatisfiesEquation σ eq

/-- Satisfaction of a system of string equations allowing **empty blocks** (`σ : B → Σ*`). -/
@[expose] def SatisfiesSystemEmptyBlocks (σ : ℕ → List ℕ) (sys : StringEquationsSystem) : Prop :=
  ∀ eq ∈ sys.equations, SatisfiesEquation σ eq

/-- Satisfaction of `(E, d)` in *String Equations with Deletions* by a non-erasing assignment `σ`:
each `σ(X_i)` is a subsequence of `T_i` with at most `d` total deleted characters. -/
@[expose] def SatisfiesWithDeletions (σ : ℕ →
  List ℕ) (inst : StringEquationsWithDeletionsInstance) : Prop :=
  (∀ b ∈ inst.system.blockVars, σ b ≠ []) ∧
    (∀ eq ∈ inst.system.equations, evalBlocks σ eq.blocks <+ eq.target) ∧
    (inst.system.equations.map fun eq ↦
      eq.target.length - (evalBlocks σ eq.blocks).length).sum ≤ inst.maxDeletions

/-- **The String Equations decision problem** (`arXiv:2104.14171`, §1). -/
@[expose] def StringEquations : Set StringEquationsSystem :=
  {sys | sys.WellFormed ∧ ∃ σ, SatisfiesSystem σ sys}

/-- **String Equations allowing empty blocks** (`arXiv:2104.14171`, §1 & Theorem 7). -/
@[expose] def StringEquationsEmptyBlocks : Set StringEquationsSystem :=
  {sys | sys.WellFormed ∧ ∃ σ, SatisfiesSystemEmptyBlocks σ sys}

/-- **String Equations with Deletions** (`arXiv:2104.14171`, §1). -/
@[expose] def StringEquationsWithDeletions : Set StringEquationsWithDeletionsInstance :=
  {inst | inst.system.WellFormed ∧ ∃ σ, SatisfiesWithDeletions σ inst}

/-- Equivalence between `SatisfiesWithDeletions` and the explicit target-deletion formulation
`T₁', …, T_r'` of `arXiv:2104.14171`, §1 (`T_i' <+ T_i`, `∑ (|T_i| - |T_i'|) ≤ d`, and
`T_i' = σ(X_i)`). -/
theorem satisfiesWithDeletions_iff_exists_targets (inst : StringEquationsWithDeletionsInstance) :
    (∃ σ, SatisfiesWithDeletions σ inst) ↔
      ∃ (targets' : List (List ℕ)) (_ : targets'.length = inst.system.equations.length),
        (∀ (i : ℕ) (hi : i < inst.system.equations.length) (hi' : i < targets'.length),
          targets'[i] <+ inst.system.equations[i].target) ∧
        ((List.range inst.system.equations.length).map fun i ↦
          (inst.system.equations.getD i default).target.length -
            (targets'.getD i []).length).sum ≤ inst.maxDeletions ∧
        ∃ σ, (∀ b ∈ inst.system.blockVars, σ b ≠ []) ∧
          ∀ (i : ℕ) (hi : i < inst.system.equations.length) (hi' : i < targets'.length),
            evalBlocks σ inst.system.equations[i].blocks = targets'[i] := by
  constructor
  · rintro ⟨σ, hne, hsub, hdel⟩
    let targets' := inst.system.equations.map fun eq ↦ evalBlocks σ eq.blocks
    have hlen : targets'.length = inst.system.equations.length := by simp [targets']
    refine ⟨targets', hlen, ?_, ?_, σ, hne, ?_⟩
    · intro i hi hi'
      simp only [targets', List.getElem_map]
      exact hsub _ (List.getElem_mem hi)
    · have hmap_eq : ((List.range inst.system.equations.length).map fun i ↦
          (inst.system.equations.getD i default).target.length -
            (targets'.getD i []).length) =
          inst.system.equations.map fun eq ↦
            eq.target.length - (evalBlocks σ eq.blocks).length := by
        refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
        simp only [List.length_map, List.length_range] at h1
        simp [targets', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      rwa [hmap_eq]
    · intro i hi hi'
      simp [targets']
  · rintro ⟨targets', hlen, hsub, hdel, σ, hne, heval⟩
    refine ⟨σ, hne, ?_, ?_⟩
    · intro eq heq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heq
      have hi' : i < targets'.length := hlen ▸ hi
      rw [heval i hi hi']
      exact hsub i hi hi'
    · have hmap_eq : (inst.system.equations.map fun eq ↦
          eq.target.length - (evalBlocks σ eq.blocks).length) =
          (List.range inst.system.equations.length).map fun i ↦
            (inst.system.equations.getD i default).target.length -
              (targets'.getD i []).length := by
        refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
        simp only [List.length_map] at h1
        have hi' : i < targets'.length := hlen ▸ h1
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
          List.getElem?_eq_getElem hi', heval i h1 hi']
      rwa [hmap_eq]

/-! ### Structural restrictions (`arXiv:2104.14171`, §§1–5) -/

/-- Total number of occurrences of block variable `b` across all equations of `sys`. -/
@[expose] def StringEquationsSystem.occCount (sys : StringEquationsSystem) (b : ℕ) : ℕ :=
  (sys.equations.flatMap StringEquation.blocks).count b

theorem StringEquationsSystem.occCount_eq (sys : StringEquationsSystem) (b : ℕ) :
    sys.occCount b = (sys.equations.flatMap StringEquation.blocks).count b :=
  rfl

/-- A block variable `b` is a **joker** (`◇`) of `sys` if it occurs exactly once in `sys`. -/
@[expose] def StringEquationsSystem.IsJoker (sys : StringEquationsSystem) (b : ℕ) : Prop :=
  sys.occCount b = 1

theorem StringEquationsSystem.isJoker_iff {sys : StringEquationsSystem} {b : ℕ} :
    sys.IsJoker b ↔ sys.occCount b = 1 :=
  Iff.rfl

/-- `sys` has **no jokers** if every occurring block variable appears at least twice. -/
@[expose] def StringEquationsSystem.HasNoJokers (sys : StringEquationsSystem) : Prop :=
  ∀ b ∈ sys.blockVars, ¬sys.IsJoker b

/-- An equation is **duplicate-free** if no block variable appears twice in its right-hand side. -/
@[expose] def StringEquation.IsDuplicateFree (eq : StringEquation) : Prop :=
  eq.blocks.Nodup

theorem StringEquation.isDuplicateFree_iff {eq : StringEquation} :
    eq.IsDuplicateFree ↔ eq.blocks.Nodup :=
  Iff.rfl

/-- A system is **duplicate-free** if every equation in `sys` is duplicate-free. -/
@[expose] def StringEquationsSystem.IsDuplicateFree (sys : StringEquationsSystem) : Prop :=
  ∀ eq ∈ sys.equations, eq.IsDuplicateFree

theorem StringEquationsSystem.isDuplicateFree_iff {sys : StringEquationsSystem} :
    sys.IsDuplicateFree ↔ ∀ eq ∈ sys.equations, eq.IsDuplicateFree :=
  Iff.rfl

/-- A system has a **unique target** if all equations share the same target string. -/
@[expose] def StringEquationsSystem.HasUniqueTarget (sys : StringEquationsSystem) : Prop :=
  ∀ eq₁ ∈ sys.equations, ∀ eq₂ ∈ sys.equations, eq₁.target = eq₂.target

theorem StringEquationsSystem.hasUniqueTarget_iff {sys : StringEquationsSystem} :
    sys.HasUniqueTarget ↔
      ∀ eq₁ ∈ sys.equations, ∀ eq₂ ∈ sys.equations, eq₁.target = eq₂.target :=
  Iff.rfl

/-- `b` is a **border block** of `eq` if `b` occurs at the first or last position of `eq.blocks`. -/
@[expose] def StringEquation.IsBorderBlock (eq : StringEquation) (b : ℕ) : Prop :=
  eq.blocks.head? = some b ∨ eq.blocks.getLast? = some b

theorem StringEquation.isBorderBlock_iff {eq : StringEquation} {b : ℕ} :
    eq.IsBorderBlock b ↔ eq.blocks.head? = some b ∨ eq.blocks.getLast? = some b :=
  Iff.rfl

/-- `b` is a **system border block** of `sys` if it is a border block of at least one equation. -/
@[expose] def StringEquationsSystem.IsSystemBorderBlock (sys : StringEquationsSystem) (b : ℕ)
  : Prop :=
  ∃ eq ∈ sys.equations, eq.IsBorderBlock b

/-- Weak literal reading of `main.tex:514`: every block variable that is not a border block of at
least one equation is a joker (see `ConstantSizes.lean` and `README.md`
`## Formalization Notes`). -/
@[expose] def StringEquationsSystem.HasWeakOnlyBorderBlocks (sys : StringEquationsSystem) : Prop :=
  ∀ b ∈ sys.blockVars, ¬sys.IsSystemBorderBlock b → sys.IsJoker b

/-- **Has only border blocks** (`main.tex:279, 514, 524, 555`): every interior occurrence
`0 < q < |X_i| - 1` in every equation of `sys` is a joker block of `sys` (equivalently, non-joker
blocks occur exclusively as first or last blocks of the equations containing them). -/
@[expose] def StringEquationsSystem.HasOnlyBorderBlocks (sys : StringEquationsSystem) : Prop :=
  ∀ eq ∈ sys.equations, ∀ (q : ℕ) (hq : q < eq.blocks.length),
    0 < q → q + 1 < eq.blocks.length → sys.IsJoker eq.blocks[q]

private theorem head?_eq_some_getElem_zero {l : List ℕ} (h : 0 < l.length) :
    l.head? = some l[0] := by
  cases l with
  | nil => simp at h
  | cons x xs => rfl

private theorem getLast?_eq_some_getElem_sub_one {l : List ℕ} (h : 0 < l.length) :
    l.getLast? = some l[l.length - 1] := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos h
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]

/-- Every `HasOnlyBorderBlocks` system also satisfies `HasWeakOnlyBorderBlocks`. -/
theorem StringEquationsSystem.HasOnlyBorderBlocks.hasWeakOnlyBorderBlocks
    {sys : StringEquationsSystem} (h : sys.HasOnlyBorderBlocks) :
    sys.HasWeakOnlyBorderBlocks := by
  intro b hb hnot
  obtain ⟨eq, heq, hmem⟩ := StringEquationsSystem.mem_blockVars_iff.1 hb
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hmem
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · exfalso
      exact hnot ⟨eq, heq, Or.inl (head?_eq_some_getElem_zero hq)⟩
    · exact hpos
  have hqlast : q + 1 < eq.blocks.length := by
    by_contra hge
    have hq_eq : q = eq.blocks.length - 1 := by omega
    subst q
    exact hnot ⟨eq, heq, Or.inr (getLast?_eq_some_getElem_sub_one (by omega))⟩
  exact h eq heq q hq hq0 hqlast

/-- Any system with `maxEqSize ≤ 2` (`c ≤ 2`) automatically satisfies `HasOnlyBorderBlocks`. -/
theorem StringEquationsSystem.hasOnlyBorderBlocks_of_maxEqSize_le_two
    {sys : StringEquationsSystem} (hc : sys.maxEqSize ≤ 2) :
    sys.HasOnlyBorderBlocks := by
  intro eq heq q hq h0 h1
  have hlen := sys.blocks_length_le_maxEqSize heq
  omega

/-- Boolean test for `StringEquationsSystem.HasOnlyBorderBlocks`. -/
def hasOnlyBorderBlocksBool (sys : StringEquationsSystem) : Bool :=
  let allBlks := sys.equations.flatMap StringEquation.blocks
  sys.equations.all fun eq ↦
    (List.range eq.blocks.length).all fun q ↦
      if decide (0 < q) && decide (q + 1 < eq.blocks.length) then
        decide ((allBlks.filter (· == eq.blocks.getD q 0)).length = 1)
      else true

@[simp]
theorem hasOnlyBorderBlocksBool_eq_true_iff {sys : StringEquationsSystem} :
    hasOnlyBorderBlocksBool sys = true ↔ sys.HasOnlyBorderBlocks := by
  have hcount : ∀ (l : List ℕ) (x : ℕ), (l.filter (· == x)).length = l.count x := by
    intro l x
    rw [List.count_eq_countP, List.countP_eq_length_filter]
  simp only [hasOnlyBorderBlocksBool, List.all_eq_true, List.mem_range, hcount,
    StringEquationsSystem.HasOnlyBorderBlocks, StringEquationsSystem.IsJoker,
    StringEquationsSystem.occCount]
  constructor
  · intro h eq heq q hq h0 h1
    have hq' := h eq heq q hq
    simp only [decide_eq_true h0, decide_eq_true h1, Bool.and_self, ↓reduceIte,
      decide_eq_true_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq,
      Option.getD_some] at hq'
    exact hq'
  · intro h eq heq q hq
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp only [decide_eq_true_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq,
        Option.getD_some]
      exact h eq heq q hq hcond.1 hcond.2
    · rfl

@[fun_prop]
theorem computableInPolyTime_hasOnlyBorderBlocksBool {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → StringEquationsSystem} (hf : ComputableInPolyTime f encIn encStringEquations) :
    ComputableInPolyTime (fun a ↦ hasOnlyBorderBlocksBool (f a)) encIn encBool := by
  unfold hasOnlyBorderBlocksBool
  have hallBlks : ComputableInPolyTime
      (fun a ↦ (f a).equations.flatMap StringEquation.blocks) encIn (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput (f := fun _ eq ↦ eq.blocks)
      (computableInPolyTime_sys_equations hf) (computableInPolyTime_eq_blocks (.snd _ _))
  refine ComputableInPolyTime.allWithInput (computableInPolyTime_sys_equations hf) ?_
  let encP := encPair encIn encStringEquation
  have heqLen : ComputableInPolyTime (fun p : γ × StringEquation ↦ p.2.blocks.length)
      encP encUnary :=
    (ComputableInPolyTime.length_list _).comp (computableInPolyTime_eq_blocks (.snd _ _))
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp heqLen) ?_
  let encQ := encPair encP encUnary
  have hq : ComputableInPolyTime (fun z : (γ × StringEquation) × ℕ ↦ z.2) encQ encUnary :=
    .snd _ _
  have hlenQ := heqLen.comp (.fst encP encUnary)
  have hcond := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hq)
    (ComputableInPolyTime.unary_lt'
      (ComputableInPolyTime.unary_add' hq (ComputableInPolyTime.const 1)) hlenQ)
  have hbq := ComputableInPolyTime.listGetDWithInput (encA := encNat)
    ((computableInPolyTime_eq_blocks (.snd encIn encStringEquation)).comp (.fst encP encUnary))
    hq 0
  have hfilt : ComputableInPolyTime
      (fun z : (γ × StringEquation) × ℕ ↦
        ((f z.1.1).equations.flatMap StringEquation.blocks).filter
          (· == z.1.2.blocks.getD z.2 0))
      encQ (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput
      (hallBlks.comp ((ComputableInPolyTime.fst encIn encStringEquation).comp (.fst encP encUnary)))
      ?_
    exact (ComputableInPolyTime.decide_eq' (.snd encQ encNat)
      (hbq.comp (.fst encQ encNat))).of_enc_eq fun _ ↦ by simp [Bool.beq_eq_decide_eq]
  have hcnt1 := ComputableInPolyTime.decide_eq'
    ((ComputableInPolyTime.length_list _).comp hfilt) (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.ite' hcond hcnt1 (ComputableInPolyTime.const true)

/-- **All-but-one size-`2` duplicate-free system** (`arXiv:2104.14171`, Theorem 10): every equation
is duplicate-free and there is an index `idx < r` such that all remaining `r - 1` equations have
exact size `2`. -/
@[expose] def StringEquationsSystem.IsAllButOneSize2 (sys : StringEquationsSystem) : Prop :=
  sys.IsDuplicateFree ∧ ∃ idx < sys.equations.length,
    ∀ (i : ℕ) (hi : i < sys.equations.length), i ≠ idx → sys.equations[i].blocks.length = 2

/-! ### Subtype-to-ambient hardness transfer -/

/-- An fpt-reduction into a restricted subtype `{y : β // P y}` immediately yields fpt-reducibility
into both `{y : β | P y ∧ y ∈ L}` and `L`. -/
theorem fptReducible_ambient_of_restricted {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {L : Set β} {P : β → Prop}
    (h : FPTReducible encA (encRestricted encB P) κA (fun y ↦ κB y.1) A {y | y.1 ∈ L}) :
    FPTReducible encA encB κA κB A {y | P y ∧ y ∈ L} ∧
      FPTReducible encA encB κA κB A L := by
  have hval_res : FPTReducible (encRestricted encB P) encB (fun y ↦ κB y.1) κB
      {y | y.1 ∈ L} {y | P y ∧ y ∈ L} :=
    FPTReducible.of_computableInPolyTime
      (computableInPolyTime_restricted_val ComputableInPolyTime.id')
      (h := id) (fun _ ↦ le_rfl) fun y ↦ ⟨fun hy ↦ ⟨y.2, hy⟩, fun hy ↦ hy.2⟩
  have hval_all : FPTReducible (encRestricted encB P) encB (fun y ↦ κB y.1) κB
      {y | y.1 ∈ L} L :=
    FPTReducible.of_computableInPolyTime
      (computableInPolyTime_restricted_val ComputableInPolyTime.id')
      (h := id) (fun _ ↦ le_rfl) fun _ ↦ Iff.rfl
  exact ⟨h.trans hval_res, h.trans hval_all⟩

/-- `WHard t` on a restricted subtype `{y : β // P y}` transfers to both `{y | P y ∧ y ∈ L}` and
unrestricted `L`. -/
theorem wHard_ambient_of_restricted {t : ℕ} {β : Type} {encB : β ↪ List Bool}
    {κB : β → ℕ} {L : Set β} {P : β → Prop}
    (h : WHard t (encRestricted encB P) (fun y ↦ κB y.1) {y | y.1 ∈ L}) :
    WHard t encB κB {y | P y ∧ y ∈ L} ∧ WHard t encB κB L := by
  have hval_res : FPTReducible (encRestricted encB P) encB (fun y ↦ κB y.1) κB
      {y | y.1 ∈ L} {y | P y ∧ y ∈ L} :=
    FPTReducible.of_computableInPolyTime
      (computableInPolyTime_restricted_val ComputableInPolyTime.id')
      (h := id) (fun _ ↦ le_rfl) fun y ↦ ⟨fun hy ↦ ⟨y.2, hy⟩, fun hy ↦ hy.2⟩
  have hval_all : FPTReducible (encRestricted encB P) encB (fun y ↦ κB y.1) κB
      {y | y.1 ∈ L} L :=
    FPTReducible.of_computableInPolyTime
      (computableInPolyTime_restricted_val ComputableInPolyTime.id')
      (h := id) (fun _ ↦ le_rfl) fun _ ↦ Iff.rfl
  exact ⟨h.trans hval_res, h.trans hval_all⟩

/-- Parameter monotonicity for `WHard`: if `κ₂ y ≤ g (κ₁ y)`, then `WHard t` for `κ₁` implies
`WHard t` for `κ₂`. -/
theorem wHard_of_param_bound {t : ℕ} {β : Type} {encB : β ↪ List Bool}
    {κ₁ κ₂ : β → ℕ} {L : Set β} {g : ℕ → ℕ}
    (hle : ∀ y, κ₂ y ≤ g (κ₁ y))
    (h : WHard t encB κ₁ L) : WHard t encB κ₂ L :=
  h.trans (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id'
    (h := g) hle fun _ ↦ Iff.rfl)

/-! ### Membership in `NP` (`arXiv:2104.14171`, §1) -/

/-- Association-list lookup for encoded block assignments `cert : List (ℕ × List ℕ)`. -/
@[expose] def lookupCert (cert : List (ℕ × List ℕ)) (b : ℕ) : List ℕ :=
  ((cert.filter fun p ↦ p.1 == b).getD 0 (0, [])).2

theorem lookupCert_eq (cert : List (ℕ × List ℕ)) (b : ℕ) :
    lookupCert cert b = ((cert.filter fun p ↦ p.1 == b).getD 0 (0, [])).2 :=
  rfl

private theorem lookupCert_map_of_mem {l : List ℕ} (hnodup : l.Nodup) (σ : ℕ → List ℕ)
    {b : ℕ} (hb : b ∈ l) : lookupCert (l.map fun x ↦ (x, σ x)) b = σ b := by
  induction l with
  | nil => simp at hb
  | cons x xs ih =>
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.1 hnodup
    unfold lookupCert
    simp only [List.map_cons, List.filter_cons]
    rcases List.mem_cons.1 hb with rfl | hb_xs
    · simp
    · have hne : (x == b) = false := beq_false_of_ne (fun h ↦ hx_not (h ▸ hb_xs))
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hxs_nd hb_xs

private abbrev encAssignCert : List (ℕ × List ℕ) ↪ List Bool :=
  encList (encPair encNat (encList encNat))

@[fun_prop]
private theorem computableInPolyTime_lookupCert {γ : Type} {encIn : γ ↪ List Bool}
    {cert : γ → List (ℕ × List ℕ)} {b : γ → ℕ}
    (hc : ComputableInPolyTime cert encIn encAssignCert)
    (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun a ↦ lookupCert (cert a) (b a)) encIn (encList encNat) := by
  unfold lookupCert
  have hfilt : ComputableInPolyTime
      (fun a ↦ (cert a).filter fun p ↦ p.1 == b a) encIn encAssignCert := by
    refine ComputableInPolyTime.filterWithInput hc ?_
    let encP := encPair encIn (encPair encNat (encList encNat))
    exact (ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.fst encNat (encList encNat)).comp (.snd encIn _))
      (hb.comp (.fst encIn _))).of_enc_eq fun _ ↦ by simp [Bool.beq_eq_decide_eq]
  have hget := ComputableInPolyTime.listGetDWithInput
    (encA := encPair encNat (encList encNat)) hfilt (ComputableInPolyTime.const 0) (0, [])
  exact hget.snd'

@[fun_prop]
private theorem computableInPolyTime_evalBlocks_cert {γ : Type} {encIn : γ ↪ List Bool}
    {cert : γ → List (ℕ × List ℕ)} {blks : γ → List ℕ}
    (hc : ComputableInPolyTime cert encIn encAssignCert)
    (hb : ComputableInPolyTime blks encIn (encList encNat)) :
    ComputableInPolyTime (fun a ↦ evalBlocks (lookupCert (cert a)) (blks a))
      encIn (encList encNat) := by
  unfold evalBlocks
  exact ComputableInPolyTime.flatMapWithInput (f := fun a b ↦ lookupCert (cert a) b) hb
    (computableInPolyTime_lookupCert (hc.comp (.fst encIn encNat)) (.snd encIn encNat))

private theorem sublist_encList_length_le {α : Type*} (enc : α ↪ List Bool) {s t : List α}
    (h : s <+ t) : (encList enc s).length ≤ (encList enc t).length := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [encList_cons, List.length_append]; omega
  | cons_cons a _ ih => simp only [encList_cons, List.length_append]; omega

private theorem mem_encStringEquation_length_le {eq : StringEquation} {sys : StringEquationsSystem}
    (heq : eq ∈ sys.equations) :
    (encList encNat eq.target).length ≤ (encStringEquations sys).length ∧
      (encList encNat eq.blocks).length ≤ (encStringEquations sys).length := by
  have heq_sub : [eq] <+ sys.equations := List.singleton_sublist.2 heq
  have h1 := sublist_encList_length_le encStringEquation heq_sub
  simp only [encStringEquations_apply, encList_cons, encList_nil, List.append_nil,
    length_frame, encStringEquation_apply, length_encPair] at h1 ⊢
  omega

private theorem mem_block_encNat_length_le {b : ℕ} {eq : StringEquation}
    (hb : b ∈ eq.blocks) : (encNat b).length ≤ (encList encNat eq.blocks).length := by
  have hsub : [b] <+ eq.blocks := List.singleton_sublist.2 hb
  have h1 := sublist_encList_length_le encNat hsub
  simp only [encList_cons, encList_nil, List.append_nil, length_frame] at h1
  omega

private theorem blockVars_length_le_enc (sys : StringEquationsSystem) :
    sys.blockVars.length ≤ (encStringEquations sys).length := by
  have hsum : ∀ eqs : List StringEquation,
      (eqs.flatMap StringEquation.blocks).length ≤ (encList encStringEquation eqs).length := by
    intro eqs
    induction eqs with
    | nil => simp
    | cons eq rest ih =>
      have hblks : ∀ bs : List ℕ, bs.length ≤ (encList encNat bs).length := by
        intro bs
        induction bs with
        | nil => simp
        | cons b bs' ihb =>
          simp only [List.length_cons, encList_cons, List.length_append, length_frame]
          omega
      have := hblks eq.blocks
      simp only [List.flatMap_cons, List.length_append, encList_cons, length_frame,
        encStringEquation_apply, length_encPair]
      omega
  exact (length_distinctBlocks_le _).trans (hsum sys.equations)

private theorem cert_length_poly_bound {sys : StringEquationsSystem} {σ : ℕ → List ℕ}
    (hsub : ∀ eq ∈ sys.equations, evalBlocks σ eq.blocks <+ eq.target) :
    (encAssignCert (sys.blockVars.map fun b ↦ (b, σ b))).length ≤
      10 * ((encStringEquations sys).length + 2) ^ 2 := by
  set L := (encStringEquations sys).length
  have hσ_sub : ∀ bs : List ℕ, ∀ b ∈ bs, σ b <+ evalBlocks σ bs := by
    intro bs b hb_bs
    unfold evalBlocks
    induction bs with
    | nil => simp at hb_bs
    | cons x xs ih =>
      rw [List.flatMap_cons]
      rcases List.mem_cons.1 hb_bs with rfl | hxs
      · exact List.sublist_append_left _ _
      · exact (ih hxs).trans (List.sublist_append_right _ _)
  have hitem : ∀ b ∈ sys.blockVars,
      (encPair encNat (encList encNat) (b, σ b)).length ≤ 3 * L + 2 := by
    intro b hb
    obtain ⟨eq, heq, hb_eq⟩ := StringEquationsSystem.mem_blockVars_iff.1 hb
    obtain ⟨ht_le, hb_le⟩ := mem_encStringEquation_length_le heq
    have hb_len := (mem_block_encNat_length_le hb_eq).trans hb_le
    have hσ_len := (sublist_encList_length_le encNat
      ((hσ_sub eq.blocks b hb_eq).trans (hsub eq heq))).trans ht_le
    simp only [length_encPair]
    omega
  have hk_le : sys.blockVars.length ≤ L := blockVars_length_le_enc sys
  have hlist : ∀ (vs : List ℕ), (∀ b ∈ vs,
      (encPair encNat (encList encNat) (b, σ b)).length ≤ 3 * L + 2) →
      (encAssignCert (vs.map fun b ↦ (b, σ b))).length ≤ vs.length * (6 * L + 6) := by
    intro vs hvs
    induction vs with
    | nil => simp
    | cons v vs' ih =>
      have hv := hvs v List.mem_cons_self
      have hrec := ih fun y hy ↦ hvs y (List.mem_cons_of_mem v hy)
      simp only [List.map_cons, encList_cons, List.length_append, length_frame, List.length_cons]
      nlinarith
  calc (encAssignCert (sys.blockVars.map fun b ↦ (b, σ b))).length
      ≤ sys.blockVars.length * (6 * L + 6) := hlist sys.blockVars hitem
    _ ≤ L * (6 * L + 6) := Nat.mul_le_mul_right _ hk_le
    _ ≤ 10 * (L + 2) ^ 2 := by nlinarith

private def assignDecoder : Decoder encAssignCert :=
  Decoder.list (Decoder.pair Decoder.nat (Decoder.list Decoder.nat))

private def checkStringEquationsWitness (p : StringEquationsSystem × List (ℕ × List ℕ)) : Bool :=
  wellFormedBool p.1 &&
    (p.1.blockVars.all fun b ↦ decide (1 ≤ (lookupCert p.2 b).length)) &&
    (p.1.equations.all fun eq ↦ evalBlocks (lookupCert p.2) eq.blocks == eq.target)

private theorem computableInPolyTime_checkStringEquationsWitness :
    ComputableInPolyTime checkStringEquationsWitness
      (encPair encStringEquations encAssignCert) encBool := by
  let encP := encPair encStringEquations encAssignCert
  have hwf := computableInPolyTime_wellFormedBool (.fst encStringEquations encAssignCert)
  have hne : ComputableInPolyTime
      (fun p : StringEquationsSystem × List (ℕ × List ℕ) ↦
        p.1.blockVars.all fun b ↦ decide (1 ≤ (lookupCert p.2 b).length)) encP encBool := by
    refine ComputableInPolyTime.allWithInput
      (computableInPolyTime_blockVars (.fst encStringEquations encAssignCert)) ?_
    have hl := computableInPolyTime_lookupCert
      ((ComputableInPolyTime.snd encStringEquations encAssignCert).comp (.fst encP encNat))
      (.snd encP encNat)
    exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1)
      ((ComputableInPolyTime.length_list _).comp hl)
  have heqs : ComputableInPolyTime
      (fun p : StringEquationsSystem × List (ℕ × List ℕ) ↦
        p.1.equations.all fun eq ↦ evalBlocks (lookupCert p.2) eq.blocks == eq.target)
      encP encBool := by
    refine ComputableInPolyTime.allWithInput
      (computableInPolyTime_sys_equations (.fst encStringEquations encAssignCert)) ?_
    let encQ := encPair encP encStringEquation
    have hev := computableInPolyTime_evalBlocks_cert
      ((ComputableInPolyTime.snd encStringEquations encAssignCert).comp
        (.fst encP encStringEquation))
      (computableInPolyTime_eq_blocks (.snd encP encStringEquation))
    have htg := computableInPolyTime_eq_target (.snd encP encStringEquation)
    exact (ComputableInPolyTime.decide_eq' hev htg).of_enc_eq fun _ ↦ by
      simp [Bool.beq_eq_decide_eq]
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hwf hne) heqs

/-- **`StringEquations ∈ NP`** (`arXiv:2104.14171`, §1). -/
theorem StringEquations_mem_NP : StringEquations ∈ NP encStringEquations := by
  refine mem_NP_of_check (p := 10 * (Polynomial.X + 2) ^ 2) assignDecoder
    computableInPolyTime_checkStringEquationsWitness ?_ ?_
  · intro sys cert hchk
    simp only [checkStringEquationsWitness, Bool.and_eq_true, wellFormedBool_eq_true_iff,
      List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    exact ⟨hchk.1.1, lookupCert cert,
      fun b hb ↦ List.ne_nil_of_length_pos (hchk.1.2 b hb), hchk.2⟩
  · rintro sys ⟨hwf, σ, hne, heqs⟩
    let cert := sys.blockVars.map fun b ↦ (b, σ b)
    have hlookup : ∀ b ∈ sys.blockVars, lookupCert cert b = σ b :=
      fun b hb ↦ lookupCert_map_of_mem sys.nodup_blockVars σ hb
    have heval_eq : ∀ eq ∈ sys.equations,
        evalBlocks (lookupCert cert) eq.blocks = evalBlocks σ eq.blocks := by
      intro eq heq
      exact List.flatMap_congr fun b hb ↦
        hlookup b (StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq, hb⟩)
    refine ⟨cert, ?_, ?_⟩
    · simp only [checkStringEquationsWitness, Bool.and_eq_true, wellFormedBool_eq_true_iff,
        List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨hwf, fun b hb ↦ by rw [hlookup b hb]; exact List.length_pos_iff_ne_nil.2 (hne b hb)⟩,
        fun eq heq ↦ (heval_eq eq heq).trans (heqs eq heq)⟩
    · have hsub : ∀ eq ∈ sys.equations, evalBlocks σ eq.blocks <+ eq.target :=
        fun eq heq ↦ (heqs eq heq) ▸ List.Sublist.refl _
      simpa [cert] using cert_length_poly_bound hsub

private def checkEmptyBlocksWitness (p : StringEquationsSystem × List (ℕ × List ℕ)) : Bool :=
  wellFormedBool p.1 &&
    (p.1.equations.all fun eq ↦ evalBlocks (lookupCert p.2) eq.blocks == eq.target)

private theorem computableInPolyTime_checkEmptyBlocksWitness :
    ComputableInPolyTime checkEmptyBlocksWitness
      (encPair encStringEquations encAssignCert) encBool := by
  let encP := encPair encStringEquations encAssignCert
  have hwf := computableInPolyTime_wellFormedBool (.fst encStringEquations encAssignCert)
  have heqs : ComputableInPolyTime
      (fun p : StringEquationsSystem × List (ℕ × List ℕ) ↦
        p.1.equations.all fun eq ↦ evalBlocks (lookupCert p.2) eq.blocks == eq.target)
      encP encBool := by
    refine ComputableInPolyTime.allWithInput
      (computableInPolyTime_sys_equations (.fst encStringEquations encAssignCert)) ?_
    have hev := computableInPolyTime_evalBlocks_cert
      ((ComputableInPolyTime.snd encStringEquations encAssignCert).comp
        (.fst encP encStringEquation))
      (computableInPolyTime_eq_blocks (.snd encP encStringEquation))
    have htg := computableInPolyTime_eq_target (.snd encP encStringEquation)
    exact (ComputableInPolyTime.decide_eq' hev htg).of_enc_eq fun _ ↦ by
      simp [Bool.beq_eq_decide_eq]
  exact ComputableInPolyTime.bool_and' hwf heqs

/-- **`StringEquationsEmptyBlocks ∈ NP`** (`arXiv:2104.14171`, §1). -/
theorem StringEquationsEmptyBlocks_mem_NP :
    StringEquationsEmptyBlocks ∈ NP encStringEquations := by
  refine mem_NP_of_check (p := 10 * (Polynomial.X + 2) ^ 2) assignDecoder
    computableInPolyTime_checkEmptyBlocksWitness ?_ ?_
  · intro sys cert hchk
    simp only [checkEmptyBlocksWitness, Bool.and_eq_true, wellFormedBool_eq_true_iff,
      List.all_eq_true, beq_iff_eq] at hchk
    exact ⟨hchk.1, lookupCert cert, hchk.2⟩
  · rintro sys ⟨hwf, σ, heqs⟩
    let cert := sys.blockVars.map fun b ↦ (b, σ b)
    have hlookup : ∀ b ∈ sys.blockVars, lookupCert cert b = σ b :=
      fun b hb ↦ lookupCert_map_of_mem sys.nodup_blockVars σ hb
    have heval_eq : ∀ eq ∈ sys.equations,
        evalBlocks (lookupCert cert) eq.blocks = evalBlocks σ eq.blocks :=
      fun eq heq ↦ List.flatMap_congr fun b hb ↦
        hlookup b (StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq, hb⟩)
    refine ⟨cert, ?_, ?_⟩
    · simp only [checkEmptyBlocksWitness, Bool.and_eq_true, wellFormedBool_eq_true_iff,
        List.all_eq_true, beq_iff_eq]
      exact ⟨hwf, fun eq heq ↦ (heval_eq eq heq).trans (heqs eq heq)⟩
    · have hsub : ∀ eq ∈ sys.equations, evalBlocks σ eq.blocks <+ eq.target :=
        fun eq heq ↦ (heqs eq heq) ▸ List.Sublist.refl _
      simpa [cert] using cert_length_poly_bound hsub

private def totalDeletions (sys : StringEquationsSystem) (cert : List (ℕ × List ℕ)) : ℕ :=
  (sys.equations.map fun eq ↦
    eq.target.length - (evalBlocks (lookupCert cert) eq.blocks).length).sum

private theorem computableInPolyTime_listSumUnary {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List ℕ} (hf : ComputableInPolyTime f encIn (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).sum) encIn encUnary := by
  have heq : (fun a ↦ (f a).sum) =
      fun a ↦ ((f a).flatMap fun n ↦ List.replicate n (0 : ℕ)).length := by
    funext a
    simp [List.length_flatMap]
  rw [heq]
  refine (ComputableInPolyTime.length_list encUnary).comp ?_
  exact ComputableInPolyTime.flatMapWithInput (f := fun _ n ↦ List.replicate n (0 : ℕ)) hf
    (ComputableInPolyTime.replicate (.snd encIn encUnary) (ComputableInPolyTime.const 0))

private def checkDeletionsWitness
    (p : StringEquationsWithDeletionsInstance × List (ℕ × List ℕ)) : Bool :=
  wellFormedBool p.1.system &&
    (p.1.system.blockVars.all fun b ↦ decide (1 ≤ (lookupCert p.2 b).length)) &&
    (p.1.system.equations.all fun eq ↦
      isSubseqBool (evalBlocks (lookupCert p.2) eq.blocks) eq.target) &&
    decide (totalDeletions p.1.system p.2 ≤ p.1.maxDeletions)

private theorem computableInPolyTime_checkDeletionsWitness :
    ComputableInPolyTime checkDeletionsWitness
      (encPair encStringEquationsDel encAssignCert) encBool := by
  let encP := encPair encStringEquationsDel encAssignCert
  have hsys := computableInPolyTime_del_system (.fst encStringEquationsDel encAssignCert)
  have hd := computableInPolyTime_del_maxDeletions (.fst encStringEquationsDel encAssignCert)
  have hcert : ComputableInPolyTime
      (fun p : StringEquationsWithDeletionsInstance × List (ℕ × List ℕ) ↦ p.2)
      encP encAssignCert := .snd _ _
  have hwf := computableInPolyTime_wellFormedBool hsys
  have hne : ComputableInPolyTime
      (fun p : StringEquationsWithDeletionsInstance × List (ℕ × List ℕ) ↦
        p.1.system.blockVars.all fun b ↦ decide (1 ≤ (lookupCert p.2 b).length)) encP encBool := by
    refine ComputableInPolyTime.allWithInput (computableInPolyTime_blockVars hsys) ?_
    have hl := computableInPolyTime_lookupCert (hcert.comp (.fst encP encNat)) (.snd encP encNat)
    exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1)
      ((ComputableInPolyTime.length_list _).comp hl)
  have hsub : ComputableInPolyTime
      (fun p : StringEquationsWithDeletionsInstance × List (ℕ × List ℕ) ↦
        p.1.system.equations.all fun eq ↦
          isSubseqBool (evalBlocks (lookupCert p.2) eq.blocks) eq.target) encP encBool := by
    refine ComputableInPolyTime.allWithInput (computableInPolyTime_sys_equations hsys) ?_
    have hev := computableInPolyTime_evalBlocks_cert
      (hcert.comp (.fst encP encStringEquation))
      (computableInPolyTime_eq_blocks (.snd encP encStringEquation))
    have htg := computableInPolyTime_eq_target (.snd encP encStringEquation)
    exact computableInPolyTime_isSubseqBool hev htg
  have htot_u : ComputableInPolyTime
      (fun p : StringEquationsWithDeletionsInstance × List (ℕ × List ℕ) ↦
        totalDeletions p.1.system p.2) encP encUnary := by
    unfold totalDeletions
    refine computableInPolyTime_listSumUnary ?_
    refine ComputableInPolyTime.mapWithInput
      (f := fun p eq ↦ eq.target.length - (evalBlocks (lookupCert p.2) eq.blocks).length)
      (computableInPolyTime_sys_equations hsys) ?_
    have htlen := (ComputableInPolyTime.length_list _).comp
      (computableInPolyTime_eq_target (.snd encP encStringEquation))
    have helen := (ComputableInPolyTime.length_list _).comp
      (computableInPolyTime_evalBlocks_cert
        (hcert.comp (.fst encP encStringEquation))
        (computableInPolyTime_eq_blocks (.snd encP encStringEquation)))
    exact ComputableInPolyTime.unary_sub' htlen helen
  have htot_le : ComputableInPolyTime
      (fun p : StringEquationsWithDeletionsInstance × List (ℕ × List ℕ) ↦
        decide (totalDeletions p.1.system p.2 ≤ p.1.maxDeletions)) encP encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.binary_lt' hd
        (ComputableInPolyTime.unary_to_binary.comp htot_u))).of_enc_eq fun p ↦ by
      by_cases h : p.1.maxDeletions < totalDeletions p.1.system p.2
      · have hle : ¬totalDeletions p.1.system p.2 ≤ p.1.maxDeletions := by omega
        simp [h, hle]
      · have hle : totalDeletions p.1.system p.2 ≤ p.1.maxDeletions := by omega
        simp [h, hle]
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hwf hne) hsub) htot_le

/-- **`StringEquationsWithDeletions ∈ NP`** (`arXiv:2104.14171`, §1). -/
theorem StringEquationsWithDeletions_mem_NP :
    StringEquationsWithDeletions ∈ NP encStringEquationsDel := by
  refine mem_NP_of_check (p := 10 * (Polynomial.X + 2) ^ 2) assignDecoder
    computableInPolyTime_checkDeletionsWitness ?_ ?_
  · intro inst cert hchk
    simp only [checkDeletionsWitness, Bool.and_eq_true, wellFormedBool_eq_true_iff,
      List.all_eq_true, decide_eq_true_eq, isSubseqBool_eq_true_iff] at hchk
    exact ⟨hchk.1.1.1, lookupCert cert,
      fun b hb ↦ List.ne_nil_of_length_pos (hchk.1.1.2 b hb), hchk.1.2, hchk.2⟩
  · rintro inst ⟨hwf, σ, hne, hsub, hdel⟩
    let cert := inst.system.blockVars.map fun b ↦ (b, σ b)
    have hlookup : ∀ b ∈ inst.system.blockVars, lookupCert cert b = σ b :=
      fun b hb ↦ lookupCert_map_of_mem inst.system.nodup_blockVars σ hb
    have heval_eq : ∀ eq ∈ inst.system.equations,
        evalBlocks (lookupCert cert) eq.blocks = evalBlocks σ eq.blocks :=
      fun eq heq ↦ List.flatMap_congr fun b hb ↦
        hlookup b (StringEquationsSystem.mem_blockVars_iff.2 ⟨eq, heq, hb⟩)
    refine ⟨cert, ?_, ?_⟩
    · simp only [checkDeletionsWitness, Bool.and_eq_true, wellFormedBool_eq_true_iff,
        List.all_eq_true, decide_eq_true_eq, isSubseqBool_eq_true_iff]
      refine ⟨⟨⟨hwf, fun b hb ↦ ?_⟩, fun eq heq ↦ ?_⟩, ?_⟩
      · rw [hlookup b hb]; exact List.length_pos_iff_ne_nil.2 (hne b hb)
      · rw [heval_eq eq heq]; exact hsub eq heq
      · unfold totalDeletions
        have hmap : (inst.system.equations.map fun eq ↦
            eq.target.length - (evalBlocks (lookupCert cert) eq.blocks).length) =
            inst.system.equations.map fun eq ↦
              eq.target.length - (evalBlocks σ eq.blocks).length :=
          List.map_congr_left fun eq heq ↦ by rw [heval_eq eq heq]
        rwa [hmap]
    · have hbound := cert_length_poly_bound hsub
      have hsys_le : (encStringEquations inst.system).length ≤
          (encStringEquationsDel inst).length := by
        simp only [encStringEquationsDel_apply, length_encPair]; omega
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X]
      exact hbound.trans (by nlinarith)

/-! ### Figure 1 concrete example (`arXiv:2104.14171`, Figure 1) -/

/-- The 3-equation system from Figure 1 of `arXiv:2104.14171` (`Σ = {a=0, b=1, c=2, d=3}`,
`B = {A=0, B=1, C=2}`):
* `a b c a b → A B`,
* `a b c d a b c d → A C A C`,
* `a b d → B C`. -/
def fig1System : StringEquationsSystem :=
  ⟨[⟨[0, 1, 2, 0, 1], [0, 1]⟩,
    ⟨[0, 1, 2, 3, 0, 1, 2, 3], [0, 2, 0, 2]⟩,
    ⟨[0, 1, 3], [1, 2]⟩]⟩

/-- The satisfying assignment `σ` from Figure 1 (`σ(A) = a b c`, `σ(B) = a b`, `σ(C) = d`). -/
def fig1Assignment : ℕ → List ℕ
  | 0 => [0, 1, 2]
  | 1 => [0, 1]
  | 2 => [3]
  | _ => [0]

/-- Figure 1's system is well-formed, has `r = 3`, `k = 3`, `c = 4`, `t = 8`, and belongs to
`StringEquations` via `fig1Assignment`. -/
theorem fig1System_mem_StringEquations :
    fig1System.numEquations = 3 ∧
      fig1System.numBlocks = 3 ∧
      fig1System.maxEqSize = 4 ∧
      fig1System.maxTargetLen = 8 ∧
      SatisfiesSystem fig1Assignment fig1System ∧
      fig1System ∈ StringEquations := by
  have hwf : fig1System.WellFormed := by
    simp [fig1System, StringEquationsSystem.WellFormed, StringEquation.WellFormed]
  have hsat : SatisfiesSystem fig1Assignment fig1System := by
    refine ⟨?_, ?_⟩
    · intro b hb
      have hbv : fig1System.blockVars = [0, 1, 2] := by decide
      rw [hbv] at hb
      rcases List.mem_cons.1 hb with rfl | hb
      · simp [fig1Assignment]
      rcases List.mem_cons.1 hb with rfl | hb
      · simp [fig1Assignment]
      rcases List.mem_cons.1 hb with rfl | hb
      · simp [fig1Assignment]
      · simp at hb
    · intro eq heq
      simp only [fig1System, List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with rfl | rfl | rfl <;> rfl
  exact ⟨by decide, by decide, by decide, by decide, hsat, hwf, fig1Assignment, hsat⟩

end Papers.arxiv_2104_14171
