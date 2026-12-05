module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravanthi Chede, Anil Shukla, "Extending
   Merge Resolution to a Family of Proof Systems", arXiv:2112.11044,
   https://arxiv.org/abs/2112.11044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11044.EFrege
public import Papers.arxiv_2112_11044.MResT
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Bit Circuit Encoding of Shared-DAG `MRes-T` Strategies

This module defines the two-bit `(defined, value)` circuit encoding (`d^u_i`, `v^u_i`) of
shared-DAG `MRes-T` strategy graphs in `eFrege+∀red`, proves prefix-respecting validity
(`validQExts_buildTwoBitExts`), and proves semantic soundness (`eval_twoBit_sound`) with respect
to `lineTGraph`.

## Main definitions

- `Papers.arxiv_2112_11044.univList`: ordered list of universal variables of `Φ`.
- `Papers.arxiv_2112_11044.dAtom`, `Papers.arxiv_2112_11044.vAtom`,
  `Papers.arxiv_2112_11044.stratHyp`, `Papers.arxiv_2112_11044.lineStratHyps`: two-bit
  strategy atoms and agreement antecedents.
- `Papers.arxiv_2112_11044.buildTwoBitExts`: prefix-respecting extension list for all `T`-nodes.

## Main results

- `Papers.arxiv_2112_11044.validQExts_buildTwoBitExts`: prefix validity of `buildTwoBitExts`.
- `Papers.arxiv_2112_11044.eval_twoBit_sound`: exact semantic agreement between `(d^u_k, v^u_k)`
  and `lineTGraph`.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

universe u v

/-! ### Two-Bit Encoding and Certified Phase-1 / Phase-2 Simulation of `MRes-T` -/

section CertifiedSimulation

variable {V : Type v}

/-- Ordered list of universal variables of `Φ` (matching their left-to-right prefix order). -/
@[expose] def univList (Φ : PCNF V) : List V :=
  Φ.prefixList.filterMap fun p ↦ if !p.2 then some p.1 else none

/-- Length of `univList Φ` is at most the prefix length of `Φ`. -/
theorem univList_length_le (Φ : PCNF V) : (univList Φ).length ≤ Φ.prefixList.length :=
  List.length_filterMap_le _ _

/-- Membership in `univList`. -/
theorem mem_univList_iff {Φ : PCNF V} {u : V} : u ∈ univList Φ ↔ Φ.isUniversal u := by
  simp only [univList, List.mem_filterMap, PCNF.isUniversal_iff_mem]
  constructor
  · rintro ⟨⟨w, b⟩, hmem, hsome⟩
    cases b with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome; exact hmem
    | true => simp at hsome
  · intro h; exact ⟨(u, false), h, by simp⟩

/-- `univList Φ` has no duplicates for a well-formed QBF. -/
theorem univList_nodup {Φ : PCNF V} (hΦ : Φ.WellFormed) : (univList Φ).Nodup := by
  have hsub : (univList Φ).Sublist (Φ.prefixList.map Prod.fst) := by
    have : ∀ l : List (V × Bool),
        (l.filterMap fun p ↦ if !p.2 then some p.1 else none).Sublist (l.map Prod.fst) := by
      intro l
      induction l with
      | nil => exact .slnil
      | cons p l ih =>
        rcases p with ⟨w, b⟩
        cases b
        · simpa using ih.cons_cons w
        · simpa using ih.cons w
    exact this Φ.prefixList
  exact hΦ.nodup_prefix.sublist hsub

section DecEq

variable [DecidableEq V]

/-- `univList Φ` preserves strict prefix order `ltQ` (`j < k → ltQ (U[j]) (U[k])`). -/
theorem univList_ltQ {Φ : PCNF V} (hΦ : Φ.WellFormed) {j k : ℕ}
    (hj : j < (univList Φ).length) (hk : k < (univList Φ).length) (hjk : j < k) :
    Φ.ltQ ((univList Φ)[j]'hj) ((univList Φ)[k]'hk) := by
  have hsub : (univList Φ).Sublist Φ.prefixVars := by
    have : ∀ l : List (V × Bool),
        (l.filterMap fun p ↦ if !p.2 then some p.1 else none).Sublist (l.map Prod.fst) := by
      intro l
      induction l with
      | nil => exact .slnil
      | cons p l ih =>
        rcases p with ⟨w, b⟩
        cases b
        · simpa using ih.cons_cons w
        · simpa using ih.cons w
    exact this Φ.prefixList
  -- Any sublist of a nodup list preserves index ordering
  have hSubIdx : ∀ {l₁ l₂ : List V}, l₁.Sublist l₂ → l₂.Nodup →
      ∀ {a b : ℕ} (ha : a < l₁.length) (hb : b < l₁.length), a < b →
        l₂.idxOf (l₁[a]'ha) < l₂.idxOf (l₁[b]'hb) := by
    intro l₁ l₂ hsub
    induction hsub with
    | slnil => intro _ _ _ ha; cases ha
    | @cons l₁ l₂ x hs ih =>
      intro hnd a b ha hb hab
      obtain ⟨hxNot, hnd₂⟩ := List.nodup_cons.1 hnd
      have hneA : l₁[a]'ha ≠ x := fun h ↦ hxNot (h ▸ hs.subset (List.getElem_mem ha))
      have hneB : l₁[b]'hb ≠ x := fun h ↦ hxNot (h ▸ hs.subset (List.getElem_mem hb))
      rw [List.idxOf_cons_ne _ hneA.symm, List.idxOf_cons_ne _ hneB.symm]
      exact Nat.succ_lt_succ (ih hnd₂ ha hb hab)
    | @cons_cons l₁ l₂ x hs ih =>
      intro hnd a b ha hb hab
      obtain ⟨hxNot, hnd₂⟩ := List.nodup_cons.1 hnd
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b =>
          have hneB : l₁[b]'(Nat.lt_of_succ_lt_succ hb) ≠ x := fun h ↦
            hxNot (h ▸ hs.subset (List.getElem_mem _))
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.idxOf_cons_self,
            List.idxOf_cons_ne _ hneB.symm]
          exact Nat.zero_lt_succ _
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          have hneA : l₁[a]'(Nat.lt_of_succ_lt_succ ha) ≠ x := fun h ↦
            hxNot (h ▸ hs.subset (List.getElem_mem _))
          have hneB : l₁[b]'(Nat.lt_of_succ_lt_succ hb) ≠ x := fun h ↦
            hxNot (h ▸ hs.subset (List.getElem_mem _))
          simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hneA.symm,
            List.idxOf_cons_ne _ hneB.symm]
          exact Nat.succ_lt_succ (ih hnd₂ (Nat.lt_of_succ_lt_succ ha)
            (Nat.lt_of_succ_lt_succ hb) (Nat.lt_of_succ_lt_succ hab))
  exact hSubIdx hsub hΦ.nodup_prefix hj hk hjk

/-- Index of the definedness extension variable `d^u_i` for universal index `ui` and line `i`. -/
@[expose] def defVarIdx (r : ℕ) (ui i : ℕ) : ℕ := 2 * (i * r + ui)

/-- Index of the value extension variable `v^{u}_{i}` for universal index `ui` and line `i`. -/
@[expose] def valVarIdx (r : ℕ) (ui i : ℕ) : ℕ := 2 * (i * r + ui) + 1

/-- Arithmetic expansion of `defVarIdx`. -/
theorem defVarIdx_eq (r ui i : ℕ) : defVarIdx r ui i = 2 * (i * r + ui) := rfl

/-- Arithmetic expansion of `valVarIdx`. -/
theorem valVarIdx_eq (r ui i : ℕ) : valVarIdx r ui i = 2 * (i * r + ui) + 1 := rfl

/-- Bound on `defVarIdx` within `2 * r * m`. -/
theorem defVarIdx_lt {r ui i m : ℕ} (hui : ui < r) (hi : i < m) :
    defVarIdx r ui i < 2 * r * m := by
  simp only [defVarIdx]; nlinarith

/-- Bound on `valVarIdx` within `2 * r * m`. -/
theorem valVarIdx_lt {r ui i m : ℕ} (hui : ui < r) (hi : i < m) :
    valVarIdx r ui i < 2 * r * m := by
  simp only [valVarIdx]; nlinarith

/-- Definedness formula atom `d^u_i`. -/
@[expose] def dAtom (r ui i : ℕ) : Formula (V ⊕ ℕ) := .atom (Sum.inr (defVarIdx r ui i))

/-- Value formula atom `v^u_i`. -/
@[expose] def vAtom (r ui i : ℕ) : Formula (V ⊕ ℕ) := .atom (Sum.inr (valVarIdx r ui i))

omit [DecidableEq V] in
/-- Expansion of `dAtom` as an atom. -/
theorem dAtom_eq_atom (r ui i : ℕ) :
    (dAtom r ui i : Formula (V ⊕ ℕ)) = .atom (Sum.inr (defVarIdx r ui i)) := rfl

omit [DecidableEq V] in
/-- Expansion of `vAtom` as an atom. -/
theorem vAtom_eq_atom (r ui i : ℕ) :
    (vAtom r ui i : Formula (V ⊕ ℕ)) = .atom (Sum.inr (valVarIdx r ui i)) := rfl

omit [DecidableEq V] in
/-- Evaluation of `dAtom`. -/
@[simp] theorem eval_dAtom (σ : V ⊕ ℕ → Bool) (r ui i : ℕ) :
    (dAtom (V := V) r ui i).eval σ = σ (Sum.inr (defVarIdx r ui i)) := rfl

omit [DecidableEq V] in
/-- Evaluation of `vAtom`. -/
@[simp] theorem eval_vAtom (σ : V ⊕ ℕ → Bool) (r ui i : ℕ) :
    (vAtom (V := V) r ui i).eval σ = σ (Sum.inr (valVarIdx r ui i)) := rfl

/-- Atoms of `dAtom`. -/
@[simp] theorem propVars_dAtom (r ui i : ℕ) :
    propVars (dAtom (V := V) r ui i) = {Sum.inr (defVarIdx r ui i)} := rfl

/-- Atoms of `vAtom`. -/
@[simp] theorem propVars_vAtom (r ui i : ℕ) :
    propVars (vAtom (V := V) r ui i) = {Sum.inr (valVarIdx r ui i)} := rfl

omit [DecidableEq V] in
/-- Substitution into `dAtom`. -/
@[simp] theorem subst_dAtom {W' : Type*} (f : V ⊕ ℕ → Formula W') (r ui i : ℕ) :
    (dAtom (V := V) r ui i).subst f = f (Sum.inr (defVarIdx r ui i)) := rfl

omit [DecidableEq V] in
/-- Substitution into `vAtom`. -/
@[simp] theorem subst_vAtom {W' : Type*} (f : V ⊕ ℕ → Formula W') (r ui i : ℕ) :
    (vAtom (V := V) r ui i).subst f = f (Sum.inr (valVarIdx r ui i)) := rfl

/-- Substituting an original atom leaves `dAtom` unchanged. -/
@[simp] theorem substVar_dAtom_inl (u : V) (ψ : Formula (V ⊕ ℕ)) (r ui i : ℕ) :
    substVar (Sum.inl u) ψ (dAtom r ui i) = dAtom r ui i := by
  simp [dAtom]

/-- Substituting an original atom leaves `vAtom` unchanged. -/
@[simp] theorem substVar_vAtom_inl (u : V) (ψ : Formula (V ⊕ ℕ)) (r ui i : ℕ) :
    substVar (Sum.inl u) ψ (vAtom r ui i) = vAtom r ui i := by
  simp [vAtom]

/-- Strategy-agreement antecedent `d^u_i → (u ↔ v^u_i)` for universal `u` at line `i`. -/
@[expose] def stratHyp (r ui i : ℕ) (u : V) : Formula (V ⊕ ℕ) :=
  .imp (dAtom r ui i) (propIff (.atom (Sum.inl u)) (vAtom r ui i))

omit [DecidableEq V] in
/-- Expansion of `stratHyp`. -/
theorem stratHyp_eq (r ui i : ℕ) (u : V) :
    stratHyp r ui i u = .imp (dAtom r ui i) (propIff (.atom (Sum.inl u)) (vAtom r ui i)) := rfl

/-- Atoms of `stratHyp`. -/
@[simp] theorem propVars_stratHyp (r ui i : ℕ) (u : V) :
    propVars (stratHyp r ui i u) =
      {Sum.inr (defVarIdx r ui i), Sum.inl u, Sum.inr (valVarIdx r ui i)} := by
  ext x; simp [stratHyp]; tauto

/-- List of all universal strategy-agreement antecedents `Δ_i` at line `i` (ordered left-to-right
along `univList Φ`). -/
@[expose] def lineStratHyps (Φ : PCNF V) (i : ℕ) : List (Formula (V ⊕ ℕ)) :=
  let U := univList Φ
  (List.finRange U.length).map fun ui ↦ stratHyp U.length ui.1 i (U[ui.1]'ui.2)

omit [DecidableEq V] in
/-- Length of `lineStratHyps Φ i` equals `(univList Φ).length`. -/
@[simp] theorem lineStratHyps_length (Φ : PCNF V) (i : ℕ) :
    (lineStratHyps Φ i).length = (univList Φ).length := by
  simp [lineStratHyps]

omit [DecidableEq V] in
/-- Indexing into `lineStratHyps Φ i`. -/
@[simp] theorem lineStratHyps_getElem (Φ : PCNF V) (i k : ℕ) (hk : k < (lineStratHyps Φ i).length) :
    (lineStratHyps Φ i)[k]'hk =
      stratHyp (univList Φ).length k i ((univList Φ)[k]'(by simpa using hk)) := by
  simp [lineStratHyps]

omit [DecidableEq V] in
/-- Membership in `lineStratHyps Φ i`. -/
theorem mem_lineStratHyps_iff {Φ : PCNF V} {i : ℕ} {φ : Formula (V ⊕ ℕ)} :
    φ ∈ lineStratHyps Φ i ↔
      ∃ ui : Fin (univList Φ).length,
        φ = stratHyp (univList Φ).length ui.1 i ((univList Φ)[ui.1]'ui.2) := by
  simp [lineStratHyps, eq_comm]

/-- Two-bit `(defined, value)` defining formulas for a single shared-DAG `T`-node. -/
@[expose] def tNodeTwoBitRHS (r ui : ℕ) : TNode V → Formula (V ⊕ ℕ) × Formula (V ⊕ ℕ)
  | .leaf none => (⊥, ⊥)
  | .leaf (some false) => (⊤, ⊥)
  | .leaf (some true) => (⊤, ⊤)
  | .ite x a b =>
    let vx : Formula (V ⊕ ℕ) := .atom (Sum.inl x)
    ( .or (.and vx (dAtom r ui b)) (.and (Proposition.neg vx) (dAtom r ui a)),
      .or (.and vx (vAtom r ui b)) (.and (Proposition.neg vx) (vAtom r ui a)) )
  | .union a b =>
    ( .or (dAtom r ui a) (dAtom r ui b),
      .or (.and (dAtom r ui a) (vAtom r ui a))
          (.and (Proposition.neg (dAtom r ui a)) (vAtom r ui b)) )

omit [DecidableEq V] in
/-- `tNodeTwoBitRHS` on `*`-leaf. -/
@[simp] theorem tNodeTwoBitRHS_leaf_none (r ui : ℕ) :
    tNodeTwoBitRHS (V := V) r ui (.leaf none) = (⊥, ⊥) := rfl

omit [DecidableEq V] in
/-- `tNodeTwoBitRHS` on `0`-leaf. -/
@[simp] theorem tNodeTwoBitRHS_leaf_false (r ui : ℕ) :
    tNodeTwoBitRHS (V := V) r ui (.leaf (some false)) = (⊤, ⊥) := rfl

omit [DecidableEq V] in
/-- `tNodeTwoBitRHS` on `1`-leaf. -/
@[simp] theorem tNodeTwoBitRHS_leaf_true (r ui : ℕ) :
    tNodeTwoBitRHS (V := V) r ui (.leaf (some true)) = (⊤, ⊤) := rfl

omit [DecidableEq V] in
/-- `tNodeTwoBitRHS` on an `ite` node. -/
@[simp] theorem tNodeTwoBitRHS_ite (r ui : ℕ) (x : V) (a b : ℕ) :
    tNodeTwoBitRHS (V := V) r ui (.ite x a b) =
      ( .or (.and (.atom (Sum.inl x)) (dAtom r ui b))
            (.and (Proposition.neg (.atom (Sum.inl x))) (dAtom r ui a)),
        .or (.and (.atom (Sum.inl x)) (vAtom r ui b))
            (.and (Proposition.neg (.atom (Sum.inl x))) (vAtom r ui a)) ) := rfl

omit [DecidableEq V] in
/-- `tNodeTwoBitRHS` on a `union` node. -/
@[simp] theorem tNodeTwoBitRHS_union (r ui a b : ℕ) :
    tNodeTwoBitRHS (V := V) r ui (.union a b) =
      ( .or (dAtom r ui a) (dAtom r ui b),
        .or (.and (dAtom r ui a) (vAtom r ui a))
            (.and (Proposition.neg (dAtom r ui a)) (vAtom r ui b)) ) := rfl

/-- Construct the prefix-respecting extension list (newest first) for the first `k` lines of
`steps` across all universal variables of `Φ`. -/
def buildTwoBitExtsAux (Φ : PCNF V) (steps : List (MResStep V)) :
    (k : ℕ) → k ≤ steps.length → List (EFregeAllRed.QExtDef V)
  | 0, _ => []
  | k + 1, hk =>
    let U := univList Φ
    let r := U.length
    let prev := buildTwoBitExtsAux Φ steps k (Nat.le_of_succ_le hk)
    let st := steps[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    let layer := (List.finRange r).flatMap fun ui ↦
      let u := U[ui.1]'ui.2
      let rhs := tNodeTwoBitRHS r ui.1 (stepToTNode Φ u k st)
      [⟨valVarIdx r ui.1 k, Φ.varIndex u, rhs.2⟩, ⟨defVarIdx r ui.1 k, Φ.varIndex u, rhs.1⟩]
    layer ++ prev

/-- Full two-bit extension list for all `steps.length` lines of a shared-DAG `MRes-T` proof. -/
def buildTwoBitExts (Φ : PCNF V) (steps : List (MResStep V)) : List (EFregeAllRed.QExtDef V) :=
  buildTwoBitExtsAux Φ steps steps.length le_rfl

/-- Length of `buildTwoBitExtsAux` is `2 * r * k`. -/
theorem buildTwoBitExtsAux_length (Φ : PCNF V) (steps : List (MResStep V)) :
    ∀ k (hk : k ≤ steps.length),
      (buildTwoBitExtsAux Φ steps k hk).length = 2 * (univList Φ).length * k
  | 0, _ => by simp [buildTwoBitExtsAux]
  | k + 1, hk => by
    simp only [buildTwoBitExtsAux, List.length_append, List.length_flatMap,
      List.length_cons, List.length_nil, List.map_const', List.sum_replicate,
      List.length_finRange, buildTwoBitExtsAux_length Φ steps k _]
    simp only [nsmul_eq_mul, Nat.cast_id]
    ring

/-- Length of `buildTwoBitExts` is `2 * (univList Φ).length * steps.length`. -/
@[simp] theorem buildTwoBitExts_length (Φ : PCNF V) (steps : List (MResStep V)) :
    (buildTwoBitExts Φ steps).length = 2 * (univList Φ).length * steps.length :=
  buildTwoBitExtsAux_length Φ steps steps.length le_rfl

/-- Every `d ∈ buildTwoBitExtsAux ... k` has `d.idx < 2 * r * k`, and conversely every `(ui, i)`
with `i < k` appears in `buildTwoBitExtsAux ... k`. -/
theorem mem_buildTwoBitExtsAux_spec (Φ : PCNF V) (steps : List (MResStep V)) :
    ∀ k (hk : k ≤ steps.length),
      (∀ d ∈ buildTwoBitExtsAux Φ steps k hk, d.idx < 2 * (univList Φ).length * k) ∧
      (∀ (ui : Fin (univList Φ).length) (i : ℕ) (hi : i < k),
        let u := (univList Φ)[ui.1]'ui.2
        let rhs := tNodeTwoBitRHS (univList Φ).length ui.1
          (stepToTNode Φ u i (steps[i]'(Nat.lt_of_lt_of_le hi hk)))
        (⟨defVarIdx (univList Φ).length ui.1 i, Φ.varIndex u, rhs.1⟩ ∈
          buildTwoBitExtsAux Φ steps k hk) ∧
        (⟨valVarIdx (univList Φ).length ui.1 i, Φ.varIndex u, rhs.2⟩ ∈
          buildTwoBitExtsAux Φ steps k hk)) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨fun _ h ↦ (by cases h), fun _ _ hi ↦ (by cases hi)⟩
  | succ k ih =>
    intro hk
    obtain ⟨hbd, hmem⟩ := ih (Nat.le_of_succ_le hk)
    constructor
    · intro d hd
      simp only [buildTwoBitExtsAux, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with ⟨ui, rfl | rfl⟩ | hprev
      · simp only [valVarIdx]; have := ui.2; nlinarith
      · simp only [defVarIdx]; have := ui.2; nlinarith
      · have := hbd d hprev; nlinarith
    · intro ui i hi
      by_cases hik : i = k
      · subst hik
        simp only [buildTwoBitExtsAux, List.mem_append, List.mem_flatMap, List.mem_finRange,
          true_and, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨Or.inl ⟨ui, Or.inr rfl⟩, Or.inl ⟨ui, Or.inl rfl⟩⟩
      · have hilt : i < k := by omega
        obtain ⟨h1, h2⟩ := hmem ui i hilt
        simp only [buildTwoBitExtsAux, List.mem_append]
        exact ⟨Or.inr h1, Or.inr h2⟩

/-- Every `d ∈ buildTwoBitExts Φ steps` has `d.idx < 2 * r * steps.length`, and conversely every
`(ui, i)` with `i < steps.length` has its `d`/`v` extension definitions in `buildTwoBitExts`. -/
theorem mem_buildTwoBitExts_spec (Φ : PCNF V) (steps : List (MResStep V)) :
    (∀ d ∈ buildTwoBitExts Φ steps, d.idx < 2 * (univList Φ).length * steps.length) ∧
    (∀ (ui : Fin (univList Φ).length) (i : ℕ) (hi : i < steps.length),
      let u := (univList Φ)[ui.1]'ui.2
      let rhs := tNodeTwoBitRHS (univList Φ).length ui.1 (stepToTNode Φ u i (steps[i]'hi))
      (⟨defVarIdx (univList Φ).length ui.1 i, Φ.varIndex u, rhs.1⟩ ∈
        buildTwoBitExts Φ steps) ∧
      (⟨valVarIdx (univList Φ).length ui.1 i, Φ.varIndex u, rhs.2⟩ ∈
        buildTwoBitExts Φ steps)) :=
  mem_buildTwoBitExtsAux_spec Φ steps steps.length le_rfl

/-- Every extension definition in `buildTwoBitExts Φ steps` is either the `d` or `v` definition
for some universal index `ui` and step `k < steps.length`. -/
theorem mem_buildTwoBitExts_elim {Φ : PCNF V} {steps : List (MResStep V)}
    {d : EFregeAllRed.QExtDef V} (hd : d ∈ buildTwoBitExts Φ steps) :
    ∃ (ui : Fin (univList Φ).length) (k : ℕ) (hk : k < steps.length),
      let u := (univList Φ)[ui.1]'ui.2
      let rhs := tNodeTwoBitRHS (univList Φ).length ui.1 (stepToTNode Φ u k (steps[k]'hk))
      d = ⟨defVarIdx (univList Φ).length ui.1 k, Φ.varIndex u, rhs.1⟩ ∨
      d = ⟨valVarIdx (univList Φ).length ui.1 k, Φ.varIndex u, rhs.2⟩ := by
  have hAux : ∀ k (hk : k ≤ steps.length), d ∈ buildTwoBitExtsAux Φ steps k hk →
      ∃ (ui : Fin (univList Φ).length) (j : ℕ) (hj : j < steps.length),
        let u := (univList Φ)[ui.1]'ui.2
        let rhs := tNodeTwoBitRHS (univList Φ).length ui.1 (stepToTNode Φ u j (steps[j]'hj))
        d = ⟨defVarIdx (univList Φ).length ui.1 j, Φ.varIndex u, rhs.1⟩ ∨
        d = ⟨valVarIdx (univList Φ).length ui.1 j, Φ.varIndex u, rhs.2⟩ := by
    intro k
    induction k with
    | zero => intro _ h; cases h
    | succ k ih =>
      intro hk hmem
      simp only [buildTwoBitExtsAux, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨ui, rfl | rfl⟩ | hprev
      · exact ⟨ui, k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk, Or.inr rfl⟩
      · exact ⟨ui, k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk, Or.inl rfl⟩
      · exact ih (Nat.le_of_succ_le hk) hprev
  exact hAux steps.length le_rfl hd

/-- Helper: prepending a pairwise-fresh layer whose `rhs` references only original vars left of
`level` and extensions in `prev` preserves `ValidQExts`. -/
private theorem validQExts_append_layer {Φ : PCNF V}
    {prev : List (EFregeAllRed.QExtDef V)} (hprev : EFregeAllRed.ValidQExts Φ prev)
    {layer : List (EFregeAllRed.QExtDef V)}
    (hnd : (layer.map EFregeAllRed.QExtDef.idx).Nodup)
    (hfresh : ∀ d ∈ layer, ∀ d' ∈ prev, d.idx ≠ d'.idx)
    (hlevel : ∀ d ∈ layer, d.level ≤ Φ.prefixList.length)
    (hOrig : ∀ d ∈ layer, ∀ v, Sum.inl v ∈ propVars d.rhs →
      v ∈ Φ.prefixVars ∧ Φ.varIndex v < d.level)
    (hExt : ∀ d ∈ layer, ∀ k, Sum.inr k ∈ propVars d.rhs →
      ∃ d' ∈ prev, d'.idx = k ∧ d'.level ≤ d.level) :
    EFregeAllRed.ValidQExts Φ (layer ++ prev) := by
  induction layer with
  | nil => exact hprev
  | cons d rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hrest := ih hnd.2 (fun x hx ↦ hfresh x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hlevel x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hOrig x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hExt x (List.mem_cons_of_mem _ hx))
    refine .cons hrest (hlevel d List.mem_cons_self) ?_
      (hOrig d List.mem_cons_self) fun k hk ↦ ?_
    · intro d' hd'
      rcases List.mem_append.1 hd' with hr | hp
      · intro heq; exact hnd.1 (heq ▸ List.mem_map_of_mem hr)
      · exact hfresh d List.mem_cons_self d' hp
    · obtain ⟨d', hd', rfl, hle⟩ := hExt d List.mem_cons_self k hk
      exact ⟨d', List.mem_append_right _ hd', rfl, hle⟩

/-- `buildTwoBitExts` always satisfies `EFregeAllRed.ValidQExts` for any QBF `Φ` and
step list whose resolution pivots belong to `Φ.prefixVars`. -/
theorem validQExts_buildTwoBitExts {Φ : PCNF V}
    {steps : List (MResStep V)}
    (hpiv : ∀ i (hi : i < steps.length) a b x, steps[i]'hi = .resStep a b x → x ∈ Φ.prefixVars) :
    EFregeAllRed.ValidQExts Φ (buildTwoBitExts Φ steps) := by
  have hAux : ∀ k (hk : k ≤ steps.length),
      EFregeAllRed.ValidQExts Φ (buildTwoBitExtsAux Φ steps k hk) := by
    intro k
    induction k with
    | zero => intro _; exact .nil
    | succ k ih =>
      intro hk
      set U := univList Φ
      set r := U.length
      set st := steps[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
      have hprev := ih (Nat.le_of_succ_le hk)
      obtain ⟨hprevBd, hprevMem⟩ := mem_buildTwoBitExtsAux_spec Φ steps k (Nat.le_of_succ_le hk)
      apply validQExts_append_layer hprev
      · -- Nodup indices in layer
        have hmap : (((List.finRange r).flatMap fun ui ↦
            let u := U[ui.1]'ui.2
            let rhs := tNodeTwoBitRHS r ui.1 (stepToTNode Φ u k st)
            [EFregeAllRed.QExtDef.mk (valVarIdx r ui.1 k) (Φ.varIndex u) rhs.2,
             EFregeAllRed.QExtDef.mk (defVarIdx r ui.1 k) (Φ.varIndex u) rhs.1]).map
            EFregeAllRed.QExtDef.idx) =
            (List.finRange r).flatMap fun ui ↦ [valVarIdx r ui.1 k, defVarIdx r ui.1 k] := by
          simp [List.map_flatMap]
        rw [hmap, List.nodup_flatMap]
        refine ⟨fun ui _ ↦ by simp [valVarIdx, defVarIdx], ?_⟩
        exact (List.nodup_finRange r).pairwise_of_forall_ne fun ui _ uj _ hne idx h1 h2 ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          have hvalne : ui.1 ≠ uj.1 := fun h ↦ hne (Fin.ext h)
          rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
            simp only [valVarIdx, defVarIdx] at h <;> omega
      · -- Fresh wrt `prev`
        intro d hd d' hd'
        have hlt := hprevBd d' hd'
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
          or_false] at hd
        obtain ⟨ui, rfl | rfl⟩ := hd <;> simp only [valVarIdx, defVarIdx] <;> nlinarith [ui.2]
      · -- Level bound
        intro d hd
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
          or_false] at hd
        obtain ⟨ui, rfl | rfl⟩ := hd <;>
          exact le_of_lt (PCNF.varIndex_lt_length (PCNF.mem_prefixVars_iff.2
            (Or.inr (mem_univList_iff.1 (List.getElem_mem ui.2)))))
      · -- Original variables in `rhs` strictly left of `u`
        intro d hd v hv
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
          or_false] at hd
        obtain ⟨ui, rfl | rfl⟩ := hd <;>
          (rcases hst : steps[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk) with c | ⟨a, b, x⟩
           · simp only [hst, stepToTNode_axiomStep] at hv
             cases hfl : PCNF.falsifyingLit c ((univList Φ)[ui.1]'ui.2) with
             | none => simp [hfl, tNodeTwoBitRHS] at hv
             | some pol => cases pol <;> simp [hfl, tNodeTwoBitRHS] at hv
           · simp only [hst, stepToTNode_resStep] at hv
             split_ifs at hv with hlt hq
             · simp only [tNodeTwoBitRHS, propVars_or, propVars_and, propVars_neg, propVars_atom,
                 propVars_dAtom, propVars_vAtom, Finset.mem_union, Finset.mem_singleton,
                 or_false, reduceCtorEq] at hv
               have hveq : v = x := by rcases hv with h | h <;> cases h <;> rfl
               subst hveq
               exact ⟨hpiv k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk) a b v hst, hq⟩
             · simp [tNodeTwoBitRHS] at hv
             · simp [tNodeTwoBitRHS] at hv)
      · -- Extension variables in `rhs` are earlier lines `a, b < k` at same `u`
        intro d hd m hm
        simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
          or_false] at hd
        obtain ⟨ui, rfl | rfl⟩ := hd
        · rcases hst : steps[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk) with c | ⟨a, b, x⟩
          · simp only [hst, stepToTNode_axiomStep] at hm
            cases hfl : PCNF.falsifyingLit c ((univList Φ)[ui.1]'ui.2) with
            | none => simp [hfl, tNodeTwoBitRHS] at hm
            | some pol =>
              cases pol <;> simp [hfl, tNodeTwoBitRHS] at hm
          · simp only [hst, stepToTNode_resStep] at hm
            split_ifs at hm with hlt hq
            · simp only [tNodeTwoBitRHS, propVars_or, propVars_and, propVars_neg, propVars_atom,
                propVars_vAtom, Finset.mem_union, Finset.mem_singleton,
                reduceCtorEq, false_or, Sum.inr.injEq] at hm
              rcases hm with rfl | rfl
              · exact ⟨_, (hprevMem ui b hlt.2).2, rfl, le_rfl⟩
              · exact ⟨_, (hprevMem ui a hlt.1).2, rfl, le_rfl⟩
            · simp only [tNodeTwoBitRHS, propVars_or, propVars_and, propVars_neg, propVars_dAtom,
                propVars_vAtom, Finset.mem_union, Finset.mem_singleton,
                Sum.inr.injEq] at hm
              rcases hm with (rfl | rfl) | (rfl | rfl)
              · exact ⟨_, (hprevMem ui a hlt.1).1, rfl, le_rfl⟩
              · exact ⟨_, (hprevMem ui a hlt.1).2, rfl, le_rfl⟩
              · exact ⟨_, (hprevMem ui a hlt.1).1, rfl, le_rfl⟩
              · exact ⟨_, (hprevMem ui b hlt.2).2, rfl, le_rfl⟩
            · simp [tNodeTwoBitRHS] at hm
        · rcases hst : steps[k]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk) with c | ⟨a, b, x⟩
          · simp only [hst, stepToTNode_axiomStep] at hm
            cases hfl : PCNF.falsifyingLit c ((univList Φ)[ui.1]'ui.2) with
            | none => simp [hfl, tNodeTwoBitRHS] at hm
            | some pol =>
              cases pol <;> simp [hfl, tNodeTwoBitRHS] at hm
          · simp only [hst, stepToTNode_resStep] at hm
            split_ifs at hm with hlt hq
            · simp only [tNodeTwoBitRHS, propVars_or, propVars_and, propVars_neg, propVars_atom,
                propVars_dAtom, Finset.mem_union, Finset.mem_singleton,
                reduceCtorEq, false_or, Sum.inr.injEq] at hm
              rcases hm with rfl | rfl
              · exact ⟨_, (hprevMem ui b hlt.2).1, rfl, le_rfl⟩
              · exact ⟨_, (hprevMem ui a hlt.1).1, rfl, le_rfl⟩
            · simp only [tNodeTwoBitRHS, propVars_or, propVars_dAtom, Finset.mem_union,
                Finset.mem_singleton, Sum.inr.injEq] at hm
              rcases hm with rfl | rfl
              · exact ⟨_, (hprevMem ui a hlt.1).1, rfl, le_rfl⟩
              · exact ⟨_, (hprevMem ui b hlt.2).1, rfl, le_rfl⟩
            · simp [tNodeTwoBitRHS] at hm
  exact hAux steps.length le_rfl

/-! ### Semantic Evaluation of the Two-Bit Encoding and Unconditional Completeness -/

/-- Under any assignment `σ` satisfying all extension axioms of `buildTwoBitExts Φ steps`, the
two-bit atoms `(d^u_k, v^u_k)` compute the exact `Option Bool` value of `lineTGraph Φ steps u k`. -/
theorem eval_twoBit_sound {Φ : PCNF V} (hΦ : Φ.WellFormed)
    {lines : List (MResRLine V (tGraphRepr V))} (hproof : MResTProof Φ lines)
    {σ : V ⊕ ℕ → Bool}
    (hExt : ∀ d ∈ buildTwoBitExts Φ (lines.map MResRLine.step), d.formula.eval σ = true) :
    let steps := lines.map MResRLine.step
    let U := univList Φ
    ∀ k (hk : k < lines.length) (ui : Fin U.length),
      let res := (lineTGraph Φ steps (U[ui.1]'ui.2) k (by simpa [steps] using hk)).eval
        (fun x ↦ σ (Sum.inl x))
      match res with
      | none => σ (Sum.inr (defVarIdx U.length ui.1 k)) = false
      | some b => σ (Sum.inr (defVarIdx U.length ui.1 k)) = true ∧
                  σ (Sum.inr (valVarIdx U.length ui.1 k)) = b := by
  intro steps U k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk ui
    set u := U[ui.1]'ui.2
    have hkS : k < steps.length := by simpa [steps] using hk
    have hmemExt := (mem_buildTwoBitExtsAux_spec Φ steps steps.length le_rfl).2 ui k hkS
    have hdEval : σ (Sum.inr (defVarIdx U.length ui.1 k)) =
        (tNodeTwoBitRHS U.length ui.1 (stepToTNode Φ u k (steps[k]'hkS))).1.eval σ := by
      have h1 := hExt _ hmemExt.1
      rw [EFregeAllRed.QExtDef.eval_formula] at h1
      exact of_decide_eq_true h1
    have hvEval : σ (Sum.inr (valVarIdx U.length ui.1 k)) =
        (tNodeTwoBitRHS U.length ui.1 (stepToTNode Φ u k (steps[k]'hkS))).2.eval σ := by
      have h1 := hExt _ hmemExt.2
      rw [EFregeAllRed.QExtDef.eval_formula] at h1
      exact of_decide_eq_true h1
    have hstepsK : steps[k]'hkS = (lines[k]'hk).step := by simp [steps]
    have hv := hproof k hk
    rcases hst : (lines[k]'hk).step with c | ⟨a, b, x⟩
    · have hnd : stepToTNode Φ u k (steps[k]'hkS) = .leaf (PCNF.falsifyingLit c u) := by
        simp [hstepsK, hst]
      have hTval : (lineTGraph Φ steps u k hkS).eval (fun x ↦ σ (Sum.inl x)) =
          PCNF.falsifyingLit c u :=
        congrFun (lineTGraph_eval_axiom hkS (hstepsK.trans hst)) _
      rw [hTval]
      rw [hnd] at hdEval hvEval
      cases hfl : PCNF.falsifyingLit c u with
      | none => simpa [hfl, tNodeTwoBitRHS] using hdEval
      | some pol =>
        cases pol with
        | false =>
          exact ⟨by simpa [hfl, tNodeTwoBitRHS] using hdEval,
            by simpa [hfl, tNodeTwoBitRHS] using hvEval⟩
        | true =>
          exact ⟨by simpa [hfl, tNodeTwoBitRHS] using hdEval,
            by simpa [hfl, tNodeTwoBitRHS] using hvEval⟩
    · rw [mresRLineValid_resStep_iff hst] at hv
      obtain ⟨ha, hb, hxEx, -, -, -, -⟩ := hv.2.2
      have iha := ih a ha (Nat.lt_trans ha hk) ui
      have ihb := ih b hb (Nat.lt_trans hb hk) ui
      have huUn : Φ.isUniversal u := mem_univList_iff.1 (List.getElem_mem ui.2)
      rcases hΦ.ltQ_or_gtQ_of_ex_univ hxEx huUn with hlt | hgt
      · have hnd : stepToTNode Φ u k (steps[k]'hkS) = .ite x a b := by
          rw [hstepsK, hst]; exact stepToTNode_resStep_ite ⟨ha, hb⟩ hlt
        have hTval : (lineTGraph Φ steps u k hkS).eval (fun y ↦ σ (Sum.inl y)) =
            if σ (Sum.inl x) then
              (lineTGraph Φ steps u b (Nat.lt_trans hb hkS)).eval
                (fun y ↦ σ (Sum.inl y))
            else
              (lineTGraph Φ steps u a (Nat.lt_trans ha hkS)).eval
                (fun y ↦ σ (Sum.inl y)) :=
          congrFun (lineTGraph_eval_res_ltQ hkS (hstepsK.trans hst) ha hb hlt) _
        rw [hTval]
        rw [hnd] at hdEval hvEval
        simp only [tNodeTwoBitRHS, dAtom, vAtom, Proposition.eval_or_bool,
          Proposition.eval_and_bool, Proposition.eval_atom_bool, eval_neg_bool] at hdEval hvEval
        cases hσx : σ (Sum.inl x) <;> simp only [hσx, Bool.false_eq_true, ↓reduceIte,
          Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
          Bool.not_true, Bool.or_false] at hdEval hvEval ⊢
        · cases hr : (lineTGraph Φ steps u a (Nat.lt_trans ha hkS)).eval
              (fun y ↦ σ (Sum.inl y)) with
          | none => rw [hr] at iha; rw [hdEval, iha]
          | some pol => rw [hr] at iha; exact ⟨hdEval.trans iha.1, hvEval.trans iha.2⟩
        · cases hr : (lineTGraph Φ steps u b (Nat.lt_trans hb hkS)).eval
              (fun y ↦ σ (Sum.inl y)) with
          | none => rw [hr] at ihb; rw [hdEval, ihb]
          | some pol => rw [hr] at ihb; exact ⟨hdEval.trans ihb.1, hvEval.trans ihb.2⟩
      · have hnotlt : ¬ Φ.ltQ x u := Nat.not_lt_of_gt hgt
        have hnd : stepToTNode Φ u k (steps[k]'hkS) = .union a b := by
          rw [hstepsK, hst]; exact stepToTNode_resStep_union ⟨ha, hb⟩ hnotlt
        have hTval : (lineTGraph Φ steps u k hkS).eval (fun y ↦ σ (Sum.inl y)) =
            optUnion
              ((lineTGraph Φ steps u a (Nat.lt_trans ha hkS)).eval
                (fun y ↦ σ (Sum.inl y)))
              ((lineTGraph Φ steps u b (Nat.lt_trans hb hkS)).eval
                (fun y ↦ σ (Sum.inl y))) :=
          congrFun (lineTGraph_eval_res_not_ltQ hkS (hstepsK.trans hst) ha hb hnotlt) _
        rw [hTval]
        rw [hnd] at hdEval hvEval
        simp only [tNodeTwoBitRHS, dAtom, vAtom, Proposition.eval_or_bool,
          Proposition.eval_and_bool, Proposition.eval_atom_bool, eval_neg_bool] at hdEval hvEval
        cases hra : (lineTGraph Φ steps u a (Nat.lt_trans ha hkS)).eval
            (fun y ↦ σ (Sum.inl y)) with
        | none =>
          rw [hra] at iha
          cases hrb : (lineTGraph Φ steps u b (Nat.lt_trans hb hkS)).eval
              (fun y ↦ σ (Sum.inl y)) with
          | none =>
            rw [hrb] at ihb
            simp [hdEval, iha, ihb]
          | some pol =>
            rw [hrb] at ihb
            simp [hdEval, hvEval, iha, ihb.1, ihb.2]
        | some pol =>
          rw [hra] at iha
          simp [hdEval, hvEval, iha.1, iha.2]

end DecEq

end CertifiedSimulation

end Papers.arxiv_2112_11044
