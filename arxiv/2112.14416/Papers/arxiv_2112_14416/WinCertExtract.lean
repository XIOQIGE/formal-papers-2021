module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14416.WinCert

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Topology.Compactness.Compact
import TauCeti.Computability.RE

/-!
# Finite Winning-Strategy Certificate Validation, Soundness, and Extraction

Defines flat `[Primcodable]` finite rational open-box winning certificates (`WinNode`, `WinCert`),
proves recursive enumerability of certificate validation (`rePred_validWinCert`), and establishes
soundness (`classCatchWins_of_validWinCert`) and compactness extraction
(`exists_winCert_of_classCatchWins`) relative to `ClassCatchWins`.

## Main declarations

- `Papers.arxiv_2112_14416.WinNode`, `Papers.arxiv_2112_14416.WinCert`,
  `Papers.arxiv_2112_14416.ValidWinBranch`, `Papers.arxiv_2112_14416.ValidWinNode`,
  `Papers.arxiv_2112_14416.ValidWinCert`, `Papers.arxiv_2112_14416.rePred_validWinCert`.
- `Papers.arxiv_2112_14416.classCatchWins_of_validWinCert`,
  `Papers.arxiv_2112_14416.exists_winCert_of_classCatchWins`.

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `generalizebetting3combine.tex` (Footnote `\label{singfootnote0}` and Claim
  `\label{singeqgen1}`, lines 71–131): `ValidWinCert`, `rePred_validWinCert`,
  `classCatchWins_of_validWinCert`, `exists_winCert_of_classCatchWins`.
- `singlesidedcombine.tex` (Proof of Theorem `\label{singth3}`, lines 156–200): finite
  winning-tree certification via compactness and backward induction.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability
open scoped Topology

/-! ### 1. Flat `[Primcodable]` Winning Certificates and Validation -/

/-- A node in a finite rational open-box winning-strategy certificate DAG. -/
@[ext]
structure WinNode where
  /-- Strings enumerated along the branch to this node. -/
  strings : List (List Bool)
  /-- Inherited closed rational guard box constraining past coordinates. -/
  guardBox : RatBox (ℕ × ℕ × List Bool)
  /-- Open rational boxes witnessing `BadOrWonBox` on this node's horizon. -/
  badBoxes : List (RatBox (ℕ × ℕ × List Bool))
  /-- Continuation branches `(branchBox, nextString, childIndex)`. -/
  branches : List (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ)

/-- A finite winning-strategy certificate as a flat `[Primcodable]` list rooted at index `0`. -/
abbrev WinCert : Type := List WinNode

/-- Tuple representation underlying `Primcodable WinNode`. -/
abbrev WinNodeTuple : Type := List (List Bool) × RatBox (ℕ × ℕ × List Bool) ×
  List (RatBox (ℕ × ℕ × List Bool)) × List (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ)

/-- Equivalence between `WinNode` and `WinNodeTuple`. -/
def WinNode.equivTuple : WinNode ≃ WinNodeTuple :=
  ⟨fun u ↦ (u.strings, u.guardBox, u.badBoxes, u.branches),
   fun t ↦ ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem WinNode.equivTuple_apply (u : WinNode) :
    WinNode.equivTuple u = (u.strings, u.guardBox, u.badBoxes, u.branches) := by rfl

/-- `Primcodable` encoding of `WinNode` via `WinNode.equivTuple`. -/
instance instPrimcodableWinNode : Primcodable WinNode :=
  Primcodable.ofEquiv WinNodeTuple WinNode.equivTuple

/-- Validity of a single continuation branch `br` from node `u` inside `cert`. -/
def ValidWinBranch (n : ℕ) (ε : ℚ) (cert : WinCert) (u : WinNode)
    (br : RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ) : Prop :=
  br.1.all (fun b ↦ decide (b.1.1 < u.strings.length)) = true ∧ br.2.1.length = n ∧
  br.2.1 ∉ u.strings ∧ ((br.2.1 :: u.strings).dedup.length : ℚ) * (2 : ℚ)⁻¹ ^ n ≤ ε ∧
  ∃ child, cert[br.2.2]? = some child ∧ child.strings = u.strings ++ [br.2.1] ∧
    child.guardBox = br.1

theorem validWinBranch_def (n : ℕ) (ε : ℚ) (cert : WinCert) (u : WinNode)
    (br : RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ) : ValidWinBranch n ε cert u br =
      (br.1.all (fun b ↦ decide (b.1.1 < u.strings.length)) = true ∧ br.2.1.length = n ∧
      br.2.1 ∉ u.strings ∧ ((br.2.1 :: u.strings).dedup.length : ℚ) * (2 : ℚ)⁻¹ ^ n ≤ ε ∧
      ∃ child, cert[br.2.2]? = some child ∧ child.strings = u.strings ++ [br.2.1] ∧
        child.guardBox = br.1) := by rfl

@[grind =]
theorem validWinBranch_iff {n : ℕ} {ε : ℚ} {cert : WinCert} {u : WinNode}
    {br : RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ} : ValidWinBranch n ε cert u br ↔
      br.1.all (fun b ↦ decide (b.1.1 < u.strings.length)) = true ∧ br.2.1.length = n ∧
      br.2.1 ∉ u.strings ∧ ((br.2.1 :: u.strings).dedup.length : ℚ) * (2 : ℚ)⁻¹ ^ n ≤ ε ∧
      ∃ child, cert[br.2.2]? = some child ∧ child.strings = u.strings ++ [br.2.1] ∧
        child.guardBox = br.1 := by rfl

/-- Local validity of a certificate node `u` inside `cert`. -/
def ValidWinNode (R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop)
    (lvl k : ℕ) (c_box d : ℚ) (n : ℕ) (ε : ℚ) (cert : WinCert) (u : WinNode) : Prop :=
  u.guardBox.all (fun b ↦ decide (b.1.1 < u.strings.length)) = true ∧
  (∀ B ∈ u.badBoxes, BadOrWonBox R lvl k c_box d u.strings B) ∧
  (∀ br ∈ u.branches, ValidWinBranch n ε cert u br) ∧
  coversCompactCube (boundRoot c_box)
    (complBoxes u.guardBox ++ u.badBoxes ++ u.branches.map Prod.fst) = true

theorem validWinNode_def (R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop) (lvl k : ℕ)
    (c_box d : ℚ) (n : ℕ) (ε : ℚ) (cert : WinCert) (u : WinNode) :
    ValidWinNode R lvl k c_box d n ε cert u =
      (u.guardBox.all (fun b ↦ decide (b.1.1 < u.strings.length)) = true ∧
      (∀ B ∈ u.badBoxes, BadOrWonBox R lvl k c_box d u.strings B) ∧
      (∀ br ∈ u.branches, ValidWinBranch n ε cert u br) ∧ coversCompactCube (boundRoot c_box)
        (complBoxes u.guardBox ++ u.badBoxes ++ u.branches.map Prod.fst) = true) := by rfl

@[grind =]
theorem validWinNode_iff {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} {lvl k : ℕ}
    {c_box d : ℚ} {n : ℕ} {ε : ℚ} {cert : WinCert} {u : WinNode} :
    ValidWinNode R lvl k c_box d n ε cert u ↔
      u.guardBox.all (fun b ↦ decide (b.1.1 < u.strings.length)) = true ∧
      (∀ B ∈ u.badBoxes, BadOrWonBox R lvl k c_box d u.strings B) ∧
      (∀ br ∈ u.branches, ValidWinBranch n ε cert u br) ∧ coversCompactCube (boundRoot c_box)
        (complBoxes u.guardBox ++ u.badBoxes ++ u.branches.map Prod.fst) = true := by rfl

/-- Validity of a complete finite winning-strategy certificate `cert : WinCert`. -/
def ValidWinCert (R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop)
    (lvl k : ℕ) (c_box d : ℚ) (n : ℕ) (ε : ℚ) (cert : WinCert) : Prop :=
  (∃ root, cert[0]? = some root ∧ root.strings = [] ∧ root.guardBox = []) ∧
  ∀ u ∈ cert, ValidWinNode R lvl k c_box d n ε cert u

theorem validWinCert_def (R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop) (lvl k : ℕ)
    (c_box d : ℚ) (n : ℕ) (ε : ℚ) (cert : WinCert) : ValidWinCert R lvl k c_box d n ε cert =
      ((∃ root, cert[0]? = some root ∧ root.strings = [] ∧ root.guardBox = []) ∧
      ∀ u ∈ cert, ValidWinNode R lvl k c_box d n ε cert u) := by rfl

@[grind =]
theorem validWinCert_iff {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} {lvl k : ℕ}
    {c_box d : ℚ} {n : ℕ} {ε : ℚ} {cert : WinCert} : ValidWinCert R lvl k c_box d n ε cert ↔
      (∃ root, cert[0]? = some root ∧ root.strings = [] ∧ root.guardBox = []) ∧
      ∀ u ∈ cert, ValidWinNode R lvl k c_box d n ε cert u := by rfl

/-! ### 2. `REPred` Validation of Winning Certificates -/

private lemma rePred_comp_iff {α β : Type*} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (q : α → Prop) (hp : REPred p) (hf : Computable f)
    (heq : ∀ a, q a ↔ p (f a)) : REPred q :=
  REPred.of_eq (Partrec.comp hp hf : REPred fun a ↦ p (f a)) fun a ↦ (heq a).symm

/-- Computability of `WinNode.strings`. -/
theorem computable_winNodeStrings : Computable WinNode.strings :=
  (Computable.fst.comp (Primrec.of_equiv (e := WinNode.equivTuple)).to_comp).of_eq fun _ ↦ rfl

/-- Computability of `WinNode.guardBox`. -/
theorem computable_winNodeGuardBox : Computable WinNode.guardBox :=
  (Computable.fst.comp
    (Computable.snd.comp (Primrec.of_equiv (e := WinNode.equivTuple)).to_comp)).of_eq fun _ ↦ rfl

/-- Computability of `WinNode.badBoxes`. -/
theorem computable_winNodeBadBoxes : Computable WinNode.badBoxes :=
  (Computable.fst.comp (Computable.snd.comp
    (Computable.snd.comp (Primrec.of_equiv (e := WinNode.equivTuple)).to_comp))).of_eq fun _ ↦ rfl

/-- Computability of `WinNode.branches`. -/
theorem computable_winNodeBranches : Computable WinNode.branches :=
  (Computable.snd.comp (Computable.snd.comp
    (Computable.snd.comp (Primrec.of_equiv (e := WinNode.equivTuple)).to_comp))).of_eq fun _ ↦ rfl

private def dedupListAux (l : List (List Bool)) : List (List Bool) :=
  l.foldr (fun a acc ↦ bif acc.any (fun y ↦ decide (y = a)) then acc else a :: acc) []

private lemma mem_dedupListAux {x : List Bool} {l : List (List Bool)} :
    x ∈ dedupListAux l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupListAux]
  | cons a as ih =>
    change x ∈ (bif (dedupListAux as).any (fun y ↦ decide (y = a))
      then dedupListAux as else a :: dedupListAux as) ↔ x ∈ a :: as
    cases h : (dedupListAux as).any (fun y ↦ decide (y = a))
    · simp [ih]
    · obtain ⟨_, hy, hyx⟩ := List.any_eq_true.mp h; simp only [Bool.cond_true, ih, List.mem_cons]
      exact ⟨Or.inr, fun hx ↦ hx.elim (fun e ↦
        ih.mp ((e.trans (decide_eq_true_eq.mp hyx).symm) ▸ hy)) id⟩

private lemma dedupListAux_length_eq (l : List (List Bool)) :
    (dedupListAux l).length = l.dedup.length := by
  induction l with
  | nil => simp [dedupListAux]
  | cons a as ih =>
    change (bif (dedupListAux as).any (fun y ↦ decide (y = a))
      then dedupListAux as else a :: dedupListAux as).length = (a :: as).dedup.length
    cases h : (dedupListAux as).any (fun y ↦ decide (y = a))
    · have ha : a ∉ as := fun hin ↦ absurd (h.symm.trans (List.any_eq_true.mpr
        ⟨a, mem_dedupListAux.mpr hin, by simp⟩)) (by decide)
      simp [List.dedup_cons_of_notMem ha, ih]
    · obtain ⟨_, hy, hyx⟩ := List.any_eq_true.mp h
      simp [List.dedup_cons_of_mem ((decide_eq_true_eq.mp hyx) ▸ mem_dedupListAux.mp hy), ih]

private lemma computable_dedupListAux : Computable dedupListAux := by
  let Q := List (List Bool) × List Bool × List (List Bool)
  have hmem : Computable fun q : Q ↦ q.2.2.any (fun y ↦ decide (y = q.2.1)) :=
    (computable_list_any (Computable.snd.comp Computable.snd) ((computable_eq_bool Computable.snd
      (Computable.fst.comp (Computable.snd.comp Computable.fst))).of_eq fun _ ↦ rfl)).of_eq
      fun _ ↦ rfl
  have hcons : Computable fun q : Q ↦ q.2.1 :: q.2.2 :=
    (Primrec.list_cons.to_comp.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).of_eq fun _ ↦ rfl
  exact (computable_list_foldr Computable.id (Computable.const []) ((Computable.cond hmem
    (Computable.snd.comp Computable.snd) hcons).of_eq fun _ ↦ rfl)).of_eq fun _ ↦ rfl

private def winRootOk (cert : WinCert) : Bool :=
  cert[0]?.elim false fun root ↦ decide (root.strings = []) && decide (root.guardBox = [])

private lemma winRootOk_eq_true_iff {cert : WinCert} : winRootOk cert = true ↔
    ∃ root, cert[0]? = some root ∧ root.strings = [] ∧ root.guardBox = [] := by
  rw [winRootOk]; cases cert[0]? <;> simp [Bool.and_eq_true]

private lemma computable_winRootOk : Computable winRootOk := by
  have hchk : Computable fun p : WinCert × WinNode ↦
      decide (p.2.strings = []) && decide (p.2.guardBox = []) := Primrec.and.to_comp.comp
    (computable_eq_bool (computable_winNodeStrings.comp Computable.snd) (Computable.const []))
    (computable_eq_bool (computable_winNodeGuardBox.comp Computable.snd) (Computable.const []))
  exact (Computable.option_casesOn
    (Computable.list_getElem?.comp (Computable.id (α := WinCert)) (Computable.const 0))
    (Computable.const false) hchk.to₂).of_eq fun c ↦ by dsimp; rw [winRootOk]; cases c[0]? <;> rfl

private def winGuardOk (σs : List (List Bool)) (B : RatBox (ℕ × ℕ × List Bool)) : Bool :=
  B.all fun b ↦ decide (b.1.1 < σs.length)

private lemma computable₂_winGuardOk : Computable₂ winGuardOk := by
  have hlt : Computable fun q : (List (List Bool) × RatBox (ℕ × ℕ × List Bool)) ×
      RatBound (ℕ × ℕ × List Bool) ↦ decide (q.2.1.1 < q.1.1.length) :=
    (Primrec.nat_lt.decide.to_comp.comp (Computable.fst.comp (Computable.fst.comp Computable.snd))
      (Computable.list_length.comp (Computable.fst.comp Computable.fst))).of_eq fun _ ↦ rfl
  exact Computable₂.mk <| (computable_list_all Computable.snd hlt).of_eq fun _ ↦ rfl

private def winBranchOk (n : ℕ) (ε : ℚ) (cert : WinCert) (u : WinNode)
    (br : RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ) : Bool :=
  winGuardOk u.strings br.1 && decide (br.2.1.length = n) &&
  !u.strings.any (fun τ ↦ decide (τ = br.2.1)) &&
  decide (((dedupListAux (br.2.1 :: u.strings)).length : ℚ) * (2 : ℚ)⁻¹ ^ n ≤ ε) &&
  (cert[br.2.2]?.elim false fun child ↦
    decide (child.strings = u.strings ++ [br.2.1]) && decide (child.guardBox = br.1))

private lemma winBranchOk_eq_true_iff {n : ℕ} {ε : ℚ} {cert : WinCert} {u : WinNode}
    {br : RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ} :
    winBranchOk n ε cert u br = true ↔ ValidWinBranch n ε cert u br := by
  rw [validWinBranch_iff]; simp only [winBranchOk, winGuardOk, Bool.and_eq_true,
    Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq, dedupListAux_length_eq, and_assoc]
  cases hget : cert[br.2.2]? with
  | none => simp
  | some child =>
    simp only [Option.elim_some, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨hg, hl, hm, hc, hs, hgd⟩ ↦
        ⟨hg, hl, fun hin ↦ hm _ hin rfl, hc, child, rfl, hs, hgd⟩,
      fun ⟨hg, hl, hn, hc, _, h, hs, hgd⟩ ↦ ⟨hg, hl, fun _ hτ heq ↦ hn (heq ▸ hτ), hc,
        (Option.some.inj h) ▸ hs, (Option.some.inj h) ▸ hgd⟩⟩

private lemma computable_winBranchOk : Computable fun q : (ℕ × ℚ × WinCert × WinNode) ×
    (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ) ↦
    winBranchOk q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 := by
  let Q := (ℕ × ℚ × WinCert × WinNode) × (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ)
  have hn : Computable fun q : Q ↦ q.1.1 := Computable.fst.comp Computable.fst
  have hcert : Computable fun q : Q ↦ q.1.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hσs : Computable fun q : Q ↦ q.1.2.2.2.strings := computable_winNodeStrings.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have hbrBox : Computable fun q : Q ↦ q.2.1 := Computable.fst.comp Computable.snd
  have hbrStr : Computable fun q : Q ↦ q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have h1 : Computable fun q : Q ↦ winGuardOk q.1.2.2.2.strings q.2.1 :=
    (computable₂_winGuardOk.comp hσs hbrBox).of_eq fun _ ↦ rfl
  have h2 : Computable fun q : Q ↦ decide (q.2.2.1.length = q.1.1) :=
    (computable_eq_bool (Computable.list_length.comp hbrStr) hn).of_eq fun _ ↦ rfl
  have h3 : Computable fun q : Q ↦ !q.1.2.2.2.strings.any (fun τ ↦ decide (τ = q.2.2.1)) :=
    (Primrec.not.to_comp.comp (computable_list_any hσs
      ((computable_eq_bool Computable.snd (hbrStr.comp Computable.fst)).of_eq fun _ ↦ rfl))).of_eq
      fun _ ↦ rfl
  have h4 : Computable fun q : Q ↦ decide (((dedupListAux (q.2.2.1 :: q.1.2.2.2.strings)).length
      : ℚ) * (2 : ℚ)⁻¹ ^ q.1.1 ≤ q.1.2.1) := (computablePred_rat_le.decide.comp
    ((computable_rat_mul.comp (computable_rat_ofNat.comp (Computable.list_length.comp
      (computable_dedupListAux.comp (Primrec.list_cons.to_comp.comp hbrStr hσs))))
      (computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) hn)).pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst)))).of_eq fun _ ↦ rfl
  have hget : Computable fun q : Q ↦ q.1.2.2.1[q.2.2.2]? := (Computable.list_getElem?.comp hcert
    (Computable.snd.comp (Computable.snd.comp Computable.snd))).of_eq fun _ ↦ rfl
  have hchildChk : Computable fun z : Q × WinNode ↦ decide (z.2.strings =
      z.1.1.2.2.2.strings ++ [z.1.2.2.1]) && decide (z.2.guardBox = z.1.2.1) :=
    (Primrec.and.to_comp.comp (computable_eq_bool (computable_winNodeStrings.comp Computable.snd)
      (Primrec.list_append.to_comp.comp (hσs.comp Computable.fst) (Primrec.list_cons.to_comp.comp
        (hbrStr.comp Computable.fst) (Computable.const []))))
      (computable_eq_bool (computable_winNodeGuardBox.comp Computable.snd)
        (hbrBox.comp Computable.fst))).of_eq fun _ ↦ rfl
  have h5 : Computable fun q : Q ↦ q.1.2.2.1[q.2.2.2]?.elim false fun child ↦
      decide (child.strings = q.1.2.2.2.strings ++ [q.2.2.1]) &&
      decide (child.guardBox = q.2.1) :=
    (Computable.option_casesOn hget (Computable.const false) hchildChk.to₂).of_eq fun q ↦ by
      cases q.1.2.2.1[q.2.2.2]? <;> rfl
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp h1 h2) h3) h4) h5).of_eq fun _ ↦ rfl

private def winNodeBoolOk (c_box : ℚ) (n : ℕ) (ε : ℚ) (cert : WinCert) (u : WinNode) : Bool :=
  winGuardOk u.strings u.guardBox && u.branches.all (winBranchOk n ε cert u) &&
  coversCompactCube (boundRoot c_box)
    (complBoxes u.guardBox ++ u.badBoxes ++ u.branches.map Prod.fst)

private lemma computable_winNodeBoolOk : Computable fun q : (ℚ × ℕ × ℚ × WinCert) × WinNode ↦
    winNodeBoolOk q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 := by
  let Q := (ℚ × ℕ × ℚ × WinCert) × WinNode
  have hu : Computable fun q : Q ↦ q.2 := Computable.snd
  have h1 : Computable fun q : Q ↦ winGuardOk q.2.strings q.2.guardBox :=
    (computable₂_winGuardOk.comp
      (computable_winNodeStrings.comp hu) (computable_winNodeGuardBox.comp hu)).of_eq fun _ ↦ rfl
  have hbrs : Computable fun q : Q ↦ q.2.branches := computable_winNodeBranches.comp hu
  have hbrArg : Computable fun z : Q × (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ) ↦
      ((z.1.1.2.1, z.1.1.2.2.1, z.1.1.2.2.2, z.1.2), z.2) :=
    ((Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
      ((Computable.fst.comp (Computable.snd.comp
        (Computable.snd.comp (Computable.fst.comp Computable.fst)))).pair
        ((Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
          (Computable.fst.comp Computable.fst)))).pair (hu.comp Computable.fst)))).pair
      Computable.snd
  have hbrChk : Computable fun z : Q × (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ) ↦
      winBranchOk z.1.1.2.1 z.1.1.2.2.1 z.1.1.2.2.2 z.1.2 z.2 :=
    (computable_winBranchOk.comp hbrArg).of_eq fun _ ↦ rfl
  have h2 : Computable fun q : Q ↦
      q.2.branches.all (winBranchOk q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) :=
    (computable_list_all hbrs hbrChk).of_eq fun _ ↦ rfl
  have hboxes : Computable fun q : Q ↦
      complBoxes q.2.guardBox ++ q.2.badBoxes ++ q.2.branches.map Prod.fst :=
    Primrec.list_append.to_comp.comp (Primrec.list_append.to_comp.comp
      (computable_complBoxes.comp (computable_winNodeGuardBox.comp hu))
      (computable_winNodeBadBoxes.comp hu))
      (computable_list_map' hbrs (Computable.fst.comp Computable.snd))
  have h3 : Computable fun q : Q ↦ coversCompactCube (boundRoot q.1.1)
      (complBoxes q.2.guardBox ++ q.2.badBoxes ++ q.2.branches.map Prod.fst) :=
    ((computable_coversCompactCube_param computable₂_boundRoot).comp
      ((Computable.fst.comp Computable.fst).pair hboxes)).of_eq fun _ ↦ rfl
  exact (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp h1 h2) h3).of_eq fun _ ↦ rfl

private lemma validWinCert_iff_bool_and_bad {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    {lvl k : ℕ} {c_box d : ℚ} {n : ℕ} {ε : ℚ} {cert : WinCert} :
    ValidWinCert R lvl k c_box d n ε cert ↔
      ((winRootOk cert && cert.all (winNodeBoolOk c_box n ε cert)) = true) ∧
      ∀ u ∈ cert, ∀ B ∈ u.badBoxes, BadOrWonBox R lvl k c_box d u.strings B := by
  rw [validWinCert_iff, ← winRootOk_eq_true_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, winNodeBoolOk,
    validWinNode_iff, validWinBranch_iff, winBranchOk_eq_true_iff, winGuardOk]
  exact ⟨fun ⟨hr, ha⟩ ↦ ⟨⟨hr, fun u hu ↦ ⟨⟨(ha u hu).1, (ha u hu).2.2.1⟩, (ha u hu).2.2.2⟩⟩,
      fun u hu ↦ (ha u hu).2.1⟩,
    fun ⟨⟨hr, hb⟩, hbad⟩ ↦
      ⟨hr, fun u hu ↦ ⟨(hb u hu).1.1, hbad u hu, (hb u hu).1.2, (hb u hu).2⟩⟩⟩

/-- Uniform `REPred` decidability of `ValidWinCert R` whenever `R` is `REPred`. -/
theorem rePred_validWinCert {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} (hR : REPred R) :
    REPred fun p : (ℕ × ℕ × ℚ × ℚ × ℕ × ℚ) × WinCert ↦
      ValidWinCert R p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2 := by
  let P := (ℕ × ℕ × ℚ × ℚ × ℕ × ℚ) × WinCert
  have hp2 : Computable fun p : P ↦ p.2 := Computable.snd
  have hc : Computable fun p : P ↦ p.1.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
  have hd : Computable fun p : P ↦ p.1.2.2.2.1 := Computable.fst.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have hnePair : Computable fun p : P ↦ p.1.2.2.2.2 := Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have hargBool : Computable fun z : P × WinNode ↦
      ((z.1.1.2.2.1, z.1.1.2.2.2.2.1, z.1.1.2.2.2.2.2, z.1.2), z.2) :=
    ((hc.comp Computable.fst).pair ((Computable.fst.comp (hnePair.comp Computable.fst)).pair
      ((Computable.snd.comp (hnePair.comp Computable.fst)).pair
        (hp2.comp Computable.fst)))).pair Computable.snd
  have hnodeBool : Computable fun z : P × WinNode ↦
      winNodeBoolOk z.1.1.2.2.1 z.1.1.2.2.2.2.1 z.1.1.2.2.2.2.2 z.1.2 z.2 :=
    (computable_winNodeBoolOk.comp hargBool).of_eq fun _ ↦ rfl
  have hall : Computable fun p : P ↦
      p.2.all (winNodeBoolOk p.1.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2) :=
    (computable_list_all hp2 hnodeBool).of_eq fun _ ↦ rfl
  have hboolFun : Computable fun p : P ↦
      winRootOk p.2 && p.2.all (winNodeBoolOk p.1.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2) :=
    (Primrec.and.to_comp.comp (computable_winRootOk.comp hp2) hall).of_eq fun _ ↦ rfl
  have hbool : REPred fun p : P ↦ (winRootOk p.2 &&
      p.2.all (winNodeBoolOk p.1.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2)) = true :=
    (computablePred_eq hboolFun (Computable.const true)).to_re
  let Q := (ℕ × ℕ × ℚ × ℚ) × WinNode
  have hfNode : Computable fun q : Q ↦
      ((q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2.strings), q.2.badBoxes) :=
    ((Computable.fst.comp Computable.fst).pair ((Computable.fst.comp (Computable.snd.comp
      Computable.fst)).pair ((Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
      Computable.fst))).pair ((Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      Computable.fst))).pair (computable_winNodeStrings.comp Computable.snd))))).pair
      (computable_winNodeBadBoxes.comp Computable.snd)
  have hbadNode := rePred_comp_iff _ (rePred_forall_mem_list (rePred_badOrWonBox hR)) hfNode
    fun _ ↦ Iff.rfl
  have hargBad : Computable fun p : P ↦ ((p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1), p.2) :=
    ((Computable.fst.comp Computable.fst).pair
      ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair (hc.pair hd))).pair hp2
  have hbad := rePred_comp_iff (fun p : P ↦ ∀ u ∈ p.2, ∀ B ∈ u.badBoxes,
      BadOrWonBox R p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 u.strings B)
    (rePred_forall_mem_list hbadNode) hargBad fun _ ↦ Iff.rfl
  exact rePred_comp_iff _ (rePred_and hbool hbad) Computable.id fun _ ↦
    validWinCert_iff_bool_and_bad

/-! ### 3. Soundness (`classCatchWins_of_validWinCert`) -/

private lemma length_le_two_pow_of_nodup {n : ℕ} {A : List (List Bool)}
    (hnodup : A.Nodup) (hA : ∀ σ ∈ A, σ.length = n) : A.length ≤ 2 ^ n := by
  have h1 := wordListMeasure_le_one_of_subset hA; rw [wordListMeasure_def, hnodup.dedup] at h1
  have : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n = 1 := by simp [Nat.cast_pow]
  exact_mod_cast (by nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ n by positivity] :
    (A.length : ℝ) ≤ ((2 ^ n : ℕ) : ℝ))

private lemma step_nodup_lt {n : ℕ} {σs : List (List Bool)} {σ : List Bool}
    (hnodup : σs.Nodup) (hlen : ∀ τ ∈ σs, τ.length = n) (hσ_len : σ.length = n)
    (hσ_notin : σ ∉ σs) : (σs ++ [σ]).Nodup ∧ (∀ τ ∈ σs ++ [σ], τ.length = n) ∧
      2 ^ n - (σs ++ [σ]).length < 2 ^ n - σs.length := by
  have hn : (σs ++ [σ]).Nodup := List.nodup_append.mpr ⟨hnodup, List.nodup_singleton _,
    fun _ ha _ hb heq ↦ hσ_notin ((heq.trans (List.mem_singleton.mp hb)) ▸ ha)⟩
  have hl : ∀ τ ∈ σs ++ [σ], τ.length = n := List.forall_mem_append.mpr ⟨hlen, by simp [hσ_len]⟩
  have hle := length_le_two_pow_of_nodup hn hl
  rw [List.length_append, List.length_singleton] at hle ⊢; exact ⟨hn, hl, by omega⟩

private noncomputable def historyToFun {k : ℕ} (h : GameHistory k) : (ℕ × ℕ × List Bool) → ℝ :=
  fun p ↦ if hi : p.1 < h.length then
    if hj : p.2.1 < k then h[p.1].2 ⟨p.2.1, hj⟩ p.2.2 else 0 else 0

private lemma historyToFun_eq {k : ℕ} (h : GameHistory k) {i : ℕ} (hi : i < h.length)
    (j : Fin k) (τ : List Bool) : historyToFun h (i, j.1, τ) = h[i].2 j τ := by
  simp [historyToFun, hi, j.isLt]

private lemma histCoord_getElem {k : ℕ} (h : GameHistory k) (M : Fin k → List Bool → ℝ)
    (j : Fin k) {i : ℕ} (hi : i < (histCoord h M j).length) :
    (histCoord h M j)[i] = if hil : i < h.length then h[i].2 j else M j := by
  rw [← Option.some_inj, ← List.getElem?_eq_getElem hi, histCoord_def]
  by_cases hil : i < h.length
  · simp [hil, List.getElem?_append_left]
  · obtain rfl : i = h.length := by simp at hi; omega
    simp

private lemma list_ofFn_eq_histCoord {k : ℕ} (h : GameHistory k) (M : Fin k → List Bool → ℝ)
    {F : (ℕ × ℕ × List Bool) → ℝ}
    (hF : ∀ (i : ℕ) (hi : i < h.length), ∀ (j : Fin k) τ, F (i, j.1, τ) = h[i].2 j τ)
    (hM : ∀ (j : Fin k) τ, F (h.length, j.1, τ) = M j τ) {m : ℕ} (hm : m = h.length + 1)
    (j : Fin k) : (List.ofFn fun r : Fin m ↦ fun τ ↦ F (r.1, j.1, τ)) = histCoord h M j := by
  refine List.ext_getElem (by simp [histCoord_length, hm]) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_ofFn, histCoord_getElem h M j hi₂]; funext τ; split_ifs with hil
  · exact hF i hil j τ
  · simp only [List.length_ofFn] at hi₁; obtain rfl : i = h.length := by omega
    simpa using hM j τ

private lemma hist_isSM {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) {h : GameHistory k} {r : ℕ} (hr : r < h.length)
    (hm : ∀ j, histCoord (h.take r) h[r].2 j ∈ 𝓜 j) (j : Fin k) :
    IsSupermartingale (h[r].2 j) :=
  (hsm j).isSupermartingale (hm j) (M := h[r].2 j) (by simp [histCoord_def])

private lemma historyToFun_mem_compactCube {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (c_box : ℚ) (h : GameHistory k)
    (hvalid_m : ∀ (i : ℕ) (hi : i < h.length) (j : Fin k), histCoord (h.take i) h[i].2 j ∈ 𝓜 j)
    (hsum : ∀ i < h.length, ∑ j : Fin k, historyToFun h (i, j.1, []) ≤ (c_box : ℝ)) :
    historyToFun h ∈ compactCube (boundRoot c_box) := by
  rw [mem_compactCube_iff]; rintro ⟨i, j, τ⟩; dsimp only [historyToFun]
  split_ifs with hi hj
  · have hM_sm := hist_isSM hsm hi (hvalid_m i hi) ⟨j, hj⟩
    have hj_le : h[i].2 ⟨j, hj⟩ [] ≤ ∑ j' : Fin k, historyToFun h (i, j'.1, []) :=
      historyToFun_eq h hi ⟨j, hj⟩ [] ▸ Finset.single_le_sum (fun j' _ ↦ historyToFun_eq h hi
        j' [] ▸ (hist_isSM hsm hi (hvalid_m i hi) j').nonneg []) (Finset.mem_univ _)
    refine ⟨hM_sm.nonneg τ, ?_⟩
    simpa [boundRoot_apply] using (hM_sm.le_two_pow_mul_nil τ).trans (mul_le_mul_of_nonneg_left
      ((hj_le.trans (hsum i hi)).trans (Rat.cast_le.mpr (le_max_left c_box 1))) (by positivity))
  all_goals exact ⟨le_rfl, Rat.cast_nonneg.mpr (boundRoot_nonneg c_box (i, j, τ))⟩

/-- **Soundness of `ValidWinCert`**: any valid finite rational open-box certificate `cert`
witnesses a winning Alice strategy for `ClassCatchWins 𝓜 (c_box : ℝ) (d : ℝ) n (ε : ℝ)`. -/
theorem classCatchWins_of_validWinCert {k lvl n : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hnd : ∀ j, IsNondecreasingClass (𝓜 j))
    {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    (hR_spec : ∀ (j : Fin k) (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
      (L ∉ 𝓜 j ↔ ∃ B : RatBox (ℕ × List Bool), R (lvl, j.1, t, B) ∧ evalRatBox (approxAt L) B))
    {c_box d : ℚ} {ε : ℚ} {cert : WinCert} (hcert : ValidWinCert R lvl k c_box d n ε cert) :
    ClassCatchWins 𝓜 (c_box : ℝ) (d : ℝ) n (ε : ℝ) := by
  obtain ⟨⟨root, hroot_get, hroot_str, hroot_guard⟩, hnodes⟩ := validWinCert_iff.mp hcert
  rw [classCatchWins_iff]
  suffices hind : ∀ m : ℕ, ∀ u ∈ cert, ∀ h : GameHistory k, 2 ^ n - u.strings.length = m →
      playedStrings h = u.strings → u.strings.Nodup → (∀ τ ∈ u.strings, τ.length = n) →
      evalClosedRatBox (historyToFun h) u.guardBox →
      (∀ (r : ℕ) (hr : r < h.length), (∀ j, histCoord (h.take r) h[r].2 j ∈ 𝓜 j) ∧
        ∀ τ ∈ h[r].1 :: playedStrings (h.take r),
          ∃ τ', τ' <+: τ ∧ (d : ℝ) ≤ vecL1Norm (fun j ↦ h[r].2 j τ')) →
      (h ≠ [] → wordListMeasure n (playedStrings h) ≤ (ε : ℝ)) →
      CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A) (fun h' σ M ↦ (∀ j, histCoord h' M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h', ∃ τ', τ' <+: τ ∧ (d : ℝ) ≤ vecL1Norm (fun j ↦ M j τ'))
        (fun h' ↦ ∃ hne : h' ≠ [], (c_box : ℝ) ≤ vecL1Norm (fun j ↦ (h'.getLast hne).2 j []))
        (fun A ↦ wordListMeasure n A ≤ (ε : ℝ)) h by
    exact hind (2 ^ n) root (List.mem_of_getElem? hroot_get) [] (by simp [hroot_str])
      (by simp [hroot_str]) (by simp [hroot_str]) (by simp [hroot_str]) (by simp [hroot_guard])
      (fun _ hr ↦ nomatch hr) (fun h0 ↦ absurd rfl h0)
  intro m; refine Nat.strongRecOn m fun m ih u hu h hm hps hnodup hlen hguard hvalid hcost ↦ ?_
  have hu_valid := validWinNode_iff.mp (hnodes u hu)
  have hlen_eq : h.length = u.strings.length := by rw [← hps, playedStrings_def, List.length_map]
  by_cases hvpc : ValidPlayClosed 𝓜 (c_box : ℝ) (d : ℝ) u.strings (historyToFun h)
  · have hcube := historyToFun_mem_compactCube hsm c_box h (fun i hi ↦ (hvalid i hi).1)
      fun i hi ↦ (validPlayClosed_iff.mp hvpc).2.2 i (hlen_eq ▸ hi)
    obtain ⟨B, hB_mem, hB_eval⟩ := Set.mem_iUnion₂.mp
      ((coversCompactCube_eq_true_iff (boundRoot_nonneg c_box) _).mp hu_valid.2.2.2 hcube)
    simp only [List.mem_append, List.mem_map] at hB_mem
    rcases hB_mem with (hcompl | hbad) | ⟨br, hbr_mem, rfl⟩
    · exact absurd (not_evalClosedRatBox_iff.mpr ⟨B, hcompl, hB_eval⟩) (fun hn ↦ hn hguard)
    · exact absurd hvpc ((not_validPlayClosed_iff_exists_badOrWonBox hR_spec c_box d
        u.strings (historyToFun h)).mpr ⟨B, hu_valid.2.1 B hbad, hB_eval⟩)
    · obtain ⟨hbr_gd, hbr_len, hbr_nin, hbr_cost, child, hc_get, hc_str, hc_gd⟩ :=
        validWinBranch_iff.mp (hu_valid.2.2.1 br hbr_mem)
      have hcost_step : wordListMeasure n (br.2.1 :: playedStrings h) ≤ (ε : ℝ) := by
        rw [hps, wordListMeasure_def]; simpa using (Rat.cast_le (K := ℝ)).mpr hbr_cost
      refine CanWinFrom.step br.2.1 ⟨hbr_len, hps ▸ hbr_nin⟩ hcost_step fun M hM_valid ↦ ?_
      obtain ⟨hcn, hcl, hm_lt⟩ := step_nodup_lt hnodup hlen hbr_len hbr_nin
      rw [← hc_str] at hcn hcl hm_lt
      have hgd_child : evalClosedRatBox (historyToFun (h ++ [(br.2.1, M)])) child.guardBox :=
        hc_gd ▸ evalRatBox.to_closed (evalRatBox_iff.mpr fun b hb ↦ by
          have hblt : b.1.1 < h.length := by
            rw [List.all_eq_true] at hbr_gd; simpa [hlen_eq] using hbr_gd b hb
          have hbh := evalRatBox_iff.mp hB_eval b hb
          have hfun : historyToFun (h ++ [(br.2.1, M)]) b.1 = historyToFun h b.1 := by
            simp [historyToFun, hblt, hblt.le, List.getElem_append_left]
          rw [evalRatBound_iff] at hbh ⊢; simpa [hfun] using hbh)
      refine ih (2 ^ n - child.strings.length) (hm ▸ hm_lt) child (List.mem_of_getElem? hc_get)
        (h ++ [(br.2.1, M)]) rfl (by simp [hps, hc_str]) hcn hcl hgd_child (fun r hr ↦ ?_)
        fun _ ↦ by simpa [wordListMeasure_append_singleton] using hcost_step
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hr)) with hrl | rfl
      · simpa [List.take_append_of_le_length hrl.le, hrl] using hvalid r hrl
      · simpa using hM_valid
  · rw [validPlayClosed_iff] at hvpc
    have h1 : u.strings ≠ [] → ∀ j : Fin k, List.ofFn (fun r : Fin u.strings.length ↦
        fun τ ↦ historyToFun h (r.1, j.1, τ)) ∈ 𝓜 j := fun hne j ↦ by
      have hne_h : h ≠ [] := fun h0 ↦ hne (by simp [← hps, h0])
      have hlt := Nat.sub_lt (List.length_pos_of_ne_nil hne_h) Nat.one_pos
      have := List.getLast_eq_getElem hne_h ▸ (hvalid (h.length - 1) hlt).1 j
      rwa [list_ofFn_eq_histCoord (h.take (h.length - 1)) (h.getLast hne_h).2
        (fun i hi j' τ ↦ by rw [List.getElem_take, historyToFun_eq h (by simp at hi; omega)])
        (fun j' τ ↦ by simp [List.getLast_eq_getElem, historyToFun_eq h hlt])
        (by simp only [List.length_take]; omega) j]
    have h2 : ∀ (r : ℕ) (hr : r < u.strings.length) (i : ℕ) (hi : i ≤ r),
        ∃ τ : List Bool, τ <+: u.strings[i]'(Nat.lt_of_le_of_lt hi hr) ∧
          (d : ℝ) ≤ ∑ j : Fin k, historyToFun h (r, j.1, τ) := fun r hr i hi ↦ by
      have hrh : r < h.length := hlen_eq ▸ hr
      obtain ⟨τ', hpref, hnorm⟩ := (hvalid r hrh).2 h[i].1 <| hi.eq_or_lt.elim
        (fun e ↦ by subst e; exact List.mem_cons_self) fun hlt ↦ List.mem_cons_of_mem _
          (mem_playedStrings.mpr ⟨h[i].2, by
            simpa [List.getElem_take] using
              List.getElem_mem (show i < (h.take r).length by simp [hrh.le, hlt])⟩)
      rw [vecL1Norm_eq_sum_of_nonneg fun j ↦
        (hist_isSM hsm hrh (hvalid r hrh).1 j).nonneg _] at hnorm
      exact ⟨τ', by simpa [← hps, playedStrings_def] using hpref,
        by simpa only [historyToFun_eq h hrh _ τ'] using hnorm⟩
    have h3_fail : ¬ ∀ r < u.strings.length,
        ∑ j : Fin k, historyToFun h (r, j.1, []) ≤ (c_box : ℝ) := fun h3 ↦ hvpc ⟨h1, h2, h3⟩
    push Not at h3_fail; obtain ⟨r, hr, hlt⟩ := h3_fail
    have hrh : r < h.length := hlen_eq ▸ hr
    have hne_h : h ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le r) hrh)
    have hlast := Nat.sub_lt (List.length_pos_of_ne_nil hne_h) Nat.one_pos
    refine CanWinFrom.win ⟨hne_h, hlt.le.trans ?_⟩ (hcost hne_h)
    rw [vecL1Norm_eq_sum_of_nonneg fun j ↦ List.getLast_eq_getElem hne_h ▸
      (hist_isSM hsm hlast (hvalid (h.length - 1) hlast).1 j).nonneg []]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [historyToFun_eq h hrh j [], List.getLast_eq_getElem]
    rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hrh) with hrlast | rfl
    · have hle := ((hnd j).isNondecreasingList ((hvalid _ hlast).1 j)).mem_le_getLast
        (histCoord_ne_nil _ _ _) (histCoord_def _ _ _ ▸ List.mem_append_left _ (List.mem_map.mpr
          ⟨h[r], by
            simpa [List.getElem_take] using List.getElem_mem
              (show r < (h.take (h.length - 1)).length by simp [hrlast]), rfl⟩)) []
      rw [List.getLast_eq_getElem, histCoord_getElem] at hle
      simpa [histCoord_length] using hle
    · exact le_rfl

/-! ### 4. Cube-Indexed Winning Judgment and Compactness Extraction -/

private inductive CanWinBox {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (c_box d : ℚ) (n : ℕ) (ε : ℚ) : List (List Bool) → ((ℕ × ℕ × List Bool) → ℝ) → Prop
  | bad (σs : List (List Bool)) (F : (ℕ × ℕ × List Bool) → ℝ) :
      ¬ ValidPlayClosed 𝓜 (c_box : ℝ) (d : ℝ) σs F → CanWinBox 𝓜 c_box d n ε σs F
  | step (σs : List (List Bool)) (F : (ℕ × ℕ × List Bool) → ℝ) (σ : List Bool) :
      σ.length = n → σ ∉ σs → ((σ :: σs).dedup.length : ℚ) * (2 : ℚ)⁻¹ ^ n ≤ ε →
      (∀ F' : (ℕ × ℕ × List Bool) → ℝ, (∀ i < σs.length, ∀ j τ, F' (i, j, τ) = F (i, j, τ)) →
        F' ∈ compactCube (boundRoot c_box) → CanWinBox 𝓜 c_box d n ε (σs ++ [σ]) F') →
      CanWinBox 𝓜 c_box d n ε σs F

private lemma canWinBox_of_canWinFrom {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    {c c_box d : ℚ} (hc_lt : (c_box : ℝ) < c) {n : ℕ} {ε_game : ℝ} {ε : ℚ}
    (hε_le : ε_game ≤ (ε : ℝ)) {h : GameHistory k}
    (hwin : CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
      (fun h' σ M ↦ (∀ j, histCoord h' M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h', ∃ τ', τ' <+: τ ∧ (d : ℝ) ≤ vecL1Norm (fun j ↦ M j τ'))
      (fun h' ↦ ∃ hne : h' ≠ [], (c : ℝ) ≤ vecL1Norm (fun j ↦ (h'.getLast hne).2 j []))
      (fun A ↦ wordListMeasure n A ≤ ε_game) h) :
    ∀ F ∈ compactCube (boundRoot c_box),
      (∀ (i : ℕ) (hi : i < h.length), ∀ (j : Fin k) τ, F (i, j.1, τ) = h[i].2 j τ) →
      CanWinBox 𝓜 c_box d n ε (playedStrings h) F := by
  induction hwin with
  | @win h' hw _ =>
    intro F hF_cube hmatch
    by_cases hvpc : ValidPlayClosed 𝓜 (c_box : ℝ) (d : ℝ) (playedStrings h') F
    · obtain ⟨hne, hnorm⟩ := hw
      have hlt := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
      rw [show (fun j ↦ (h'.getLast hne).2 j []) = fun j ↦ F (h'.length - 1, j.1, []) from
        funext fun j ↦ by rw [List.getLast_eq_getElem, hmatch _ hlt j []],
        vecL1Norm_eq_sum_of_nonneg fun j ↦ (mem_compactCube_iff.mp hF_cube _).1] at hnorm
      linarith [(validPlayClosed_iff.mp hvpc).2.2 (h'.length - 1)
        (by simpa [playedStrings_def] using hlt)]
    · exact CanWinBox.bad _ _ hvpc
  | @step h' σ ha hc _ ih =>
    intro F hF_cube hmatch
    by_cases hvpc : ValidPlayClosed 𝓜 (c_box : ℝ) (d : ℝ) (playedStrings h') F
    · have hcost_q : ((σ :: playedStrings h').dedup.length : ℚ) * (2 : ℚ)⁻¹ ^ n ≤ ε :=
        (Rat.cast_le (K := ℝ)).mp (by push_cast; simpa [wordListMeasure_def] using hc.trans hε_le)
      refine CanWinBox.step (playedStrings h') F σ ha.1 ha.2 hcost_q fun F' hF'_eq hF'_cube ↦ ?_
      by_cases hvpc' : ValidPlayClosed 𝓜 (c_box : ℝ) (d : ℝ) (playedStrings h' ++ [σ]) F'
      · let M : Fin k → List Bool → ℝ := fun j τ ↦ F' (h'.length, j.1, τ)
        have hlen_ps : (playedStrings h').length = h'.length := by simp [playedStrings_def]
        have h𝓜 : ∀ j, histCoord h' M j ∈ 𝓜 j := fun j ↦ by
          have := (validPlayClosed_iff.mp hvpc').1 (by simp) j
          rwa [← list_ofFn_eq_histCoord h' M (m := (playedStrings h' ++ [σ]).length)
            (fun i hi j' τ ↦ by rw [hF'_eq i (hlen_ps ▸ hi) j'.1 τ, hmatch i hi j' τ])
            (fun _ _ ↦ rfl) (by simp [playedStrings_def]) j]
        refine (show playedStrings (h' ++ [(σ, M)]) = playedStrings h' ++ [σ] by simp) ▸
          ih M ⟨h𝓜, fun τ hτ ↦ ?_⟩ F' hF'_cube fun i hi j τ ↦ ?_
        · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp
            (show τ ∈ playedStrings h' ++ [σ] by simpa [or_comm] using hτ)
          obtain ⟨τ', hpref, hsum⟩ := (validPlayClosed_iff.mp hvpc').2.1 h'.length
            (by simp [playedStrings_def]) i
            (by simp only [List.length_append, List.length_singleton, hlen_ps] at hi; omega)
          exact ⟨τ', hpref, by simpa [vecL1Norm_eq_sum_of_nonneg fun j ↦
            (mem_compactCube_iff.mp hF'_cube _).1, M] using hsum⟩
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi)) with hil | rfl
          · rw [List.getElem_append_left hil, hF'_eq i (hlen_ps ▸ hil) j.1 τ, hmatch i hil j τ]
          · simp [M]
      · exact CanWinBox.bad _ _ hvpc'
    · exact CanWinBox.bad _ _ hvpc

private abbrev PastIdx (r : ℕ) := {z : ℕ × ℕ × List Bool // z.1 < r}
private abbrev FutureIdx (r : ℕ) := {z : ℕ × ℕ × List Bool // r ≤ z.1}

private def joinPastFuture (r : ℕ) (p : PastIdx r → ℝ) (q : FutureIdx r → ℝ) :
    (ℕ × ℕ × List Bool) → ℝ := fun z ↦ if hz : z.1 < r then p ⟨z, hz⟩ else q ⟨z, not_lt.mp hz⟩

private lemma continuous_joinPastFuture (r : ℕ) :
    Continuous fun pq : (PastIdx r → ℝ) × (FutureIdx r → ℝ) ↦ joinPastFuture r pq.1 pq.2 :=
  continuous_pi fun z ↦ by
    by_cases hz : z.1 < r
    · exact ((continuous_apply (⟨z, hz⟩ : PastIdx r)).comp continuous_fst).congr fun _ ↦ by
        simp [joinPastFuture, hz]
    · exact ((continuous_apply (⟨z, not_lt.mp hz⟩ : FutureIdx r)).comp continuous_snd).congr fun _ ↦
        by simp [joinPastFuture, hz]

private lemma exists_branchBox_of_canWinBox_step {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))} {c_box d : ℚ} {n : ℕ} {ε : ℚ}
    {σs : List (List Bool)} {F : (ℕ × ℕ × List Bool) → ℝ} {σ : List Bool}
    (hF_cube : F ∈ compactCube (boundRoot c_box))
    (hcont : ∀ F' : (ℕ × ℕ × List Bool) → ℝ,
      (∀ i < σs.length, ∀ j τ, F' (i, j, τ) = F (i, j, τ)) →
      F' ∈ compactCube (boundRoot c_box) → CanWinBox 𝓜 c_box d n ε (σs ++ [σ]) F')
    (hopen_next : ∀ F' ∈ compactCube (boundRoot c_box), CanWinBox 𝓜 c_box d n ε (σs ++ [σ]) F' →
      ∃ B : RatBox (ℕ × ℕ × List Bool), evalRatBox F' B ∧ ∀ F'' ∈ compactCube (boundRoot c_box),
        evalRatBox F'' B → CanWinBox 𝓜 c_box d n ε (σs ++ [σ]) F'') :
    ∃ C : RatBox (ℕ × ℕ × List Bool), winGuardOk σs C = true ∧ evalRatBox F C ∧
      ∀ F' ∈ compactCube (boundRoot c_box), evalClosedRatBox F' C →
        CanWinBox 𝓜 c_box d n ε (σs ++ [σ]) F' := by
  classical
  let r := σs.length; let x₀ : PastIdx r → ℝ := fun z ↦ F z.1
  let K_fut : Set (FutureIdx r → ℝ) := compactCube (fun z : FutureIdx r ↦ boundRoot c_box z.1)
  have hslice : ∀ y ∈ K_fut, ∃ B : RatBox (ℕ × ℕ × List Bool),
      evalRatBox (joinPastFuture r x₀ y) B ∧ ∀ F'' ∈ compactCube (boundRoot c_box),
        evalRatBox F'' B → CanWinBox 𝓜 c_box d n ε (σs ++ [σ]) F'' := fun y hy ↦
    have hFy : joinPastFuture r x₀ y ∈ compactCube (boundRoot c_box) :=
      mem_compactCube_iff.mpr fun z ↦ by
        by_cases hz : z.1 < r
        · simpa [joinPastFuture, hz] using mem_compactCube_iff.mp hF_cube z
        · simpa [joinPastFuture, hz] using mem_compactCube_iff.mp hy ⟨z, not_lt.mp hz⟩
    hopen_next _ hFy (hcont _ (fun i hi _ _ ↦ by
      simp [joinPastFuture, show i < r from hi, x₀]) hFy)
  let U : Set ((ℕ × ℕ × List Bool) → ℝ) :=
    ⋃ y : {y // y ∈ K_fut}, {G | evalRatBox G (Classical.choose (hslice y.1 y.2))}
  have hV_sub : {x₀} ×ˢ K_fut ⊆ (fun pq ↦ joinPastFuture r pq.1 pq.2) ⁻¹' U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [Set.mem_singleton_iff] at hx; subst hx
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, (Classical.choose_spec (hslice y hy)).1⟩
  obtain ⟨W, V', hW_open, _, hx₀W, hKV', hWV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_compactCube _) ((isOpen_iUnion fun y : {y // y ∈ K_fut} ↦
      isOpen_setOf_evalRatBox (Classical.choose (hslice y.1 y.2))).preimage
        (continuous_joinPastFuture r)) hV_sub
  obtain ⟨C_past, hC_open, hC_closed⟩ := exists_ratBox_closed_subset_of_isOpen hW_open (hx₀W rfl)
  let C : RatBox (ℕ × ℕ × List Bool) := mapCoordRatBox Subtype.val C_past
  refine ⟨C, ?_, (evalRatBox_mapCoordRatBox _ _ _).mpr hC_open, fun F' hF'_cube hF'_closed ↦ ?_⟩
  · rw [winGuardOk, List.all_eq_true]; intro b hb
    dsimp only [C] at hb; rw [mapCoordRatBox_def, List.mem_map] at hb
    obtain ⟨b₀, _, rfl⟩ := hb; simpa using b₀.1.2
  · have hx'_closed : evalClosedRatBox (fun z : PastIdx r ↦ F' z.1) C_past :=
      evalClosedRatBox_iff.mpr fun b₀ hb₀ ↦ by
        have hcb := evalClosedRatBox_iff.mp hF'_closed (b₀.1.1, b₀.2)
          (by dsimp only [C]; rw [mapCoordRatBox_def]; exact List.mem_map.mpr ⟨b₀, hb₀, rfl⟩)
        rw [evalClosedRatBound_iff] at hcb ⊢; exact hcb
    have hjoin_mem : joinPastFuture r (fun z ↦ F' z.1) (fun z ↦ F' z.1) ∈ U := hWV
      (Set.mk_mem_prod (hC_closed hx'_closed) (hKV' (mem_compactCube_iff.mpr fun z ↦
        mem_compactCube_iff.mp hF'_cube z.1)))
    rw [show joinPastFuture r (fun z ↦ F' z.1) (fun z ↦ F' z.1) = F' from funext fun z ↦ by
      by_cases hz : z.1 < r <;> simp [joinPastFuture, hz]] at hjoin_mem
    obtain ⟨y, hyG⟩ := Set.mem_iUnion.mp hjoin_mem
    exact (Classical.choose_spec (hslice y.1 y.2)).2 F' hF'_cube hyG

private lemma exists_open_ratBox_canWinBox {k lvl n : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))} {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    (hR_spec : ∀ (j : Fin k) (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
      (L ∉ 𝓜 j ↔ ∃ B : RatBox (ℕ × List Bool), R (lvl, j.1, t, B) ∧ evalRatBox (approxAt L) B))
    {c_box d : ℚ} {ε : ℚ} : ∀ m : ℕ, ∀ σs : List (List Bool), 2 ^ n - σs.length = m →
      σs.Nodup → (∀ τ ∈ σs, τ.length = n) → ∀ F ∈ compactCube (boundRoot c_box),
      CanWinBox 𝓜 c_box d n ε σs F → ∃ B : RatBox (ℕ × ℕ × List Bool), evalRatBox F B ∧
        ∀ F' ∈ compactCube (boundRoot c_box),
          evalRatBox F' B → CanWinBox 𝓜 c_box d n ε σs F' := by
  intro m; refine Nat.strongRecOn m fun m ih σs hm hnodup hlen F hF_cube hcan ↦ ?_
  cases hcan with
  | bad _ _ hnot =>
    obtain ⟨B, hBad, heval⟩ :=
      (not_validPlayClosed_iff_exists_badOrWonBox hR_spec c_box d σs F).mp hnot
    exact ⟨B, heval, fun F' _ heval' ↦ CanWinBox.bad _ _
      ((not_validPlayClosed_iff_exists_badOrWonBox hR_spec c_box d σs F').mpr ⟨B, hBad, heval'⟩)⟩
  | step _ _ σ hσ_len hσ_notin hσ_cost hcont =>
    obtain ⟨hnodup', hlen', hm_lt⟩ := step_nodup_lt hnodup hlen hσ_len hσ_notin
    obtain ⟨C, hC_guard, hC_open, hC_closed⟩ := exists_branchBox_of_canWinBox_step hF_cube hcont
      (ih (2 ^ n - (σs ++ [σ]).length) (hm ▸ hm_lt) (σs ++ [σ]) rfl hnodup' hlen')
    refine ⟨C, hC_open, fun F' _ hF'_open ↦
      CanWinBox.step σs F' σ hσ_len hσ_notin hσ_cost fun F'' hF''_eq hF''_cube ↦
        hC_closed F'' hF''_cube (evalRatBox.to_closed (evalRatBox_iff.mpr fun b hb ↦ ?_))⟩
    have hblt : b.1.1 < σs.length := by
      rw [winGuardOk, List.all_eq_true] at hC_guard; simpa using hC_guard b hb
    rw [evalRatBound_iff, hF''_eq b.1.1 hblt b.1.2.1 b.1.2.2, ← evalRatBound_iff]
    exact evalRatBox_iff.mp hF'_open b hb

private def dummyWinNode : WinNode := ⟨[], [], [], []⟩
private def shiftWinNode (off : ℕ) (u : WinNode) : WinNode :=
  ⟨u.strings, u.guardBox, u.badBoxes, u.branches.map fun br ↦ (br.1, br.2.1, br.2.2 + off)⟩

private lemma validWinBranch_cons_mono {n : ℕ} {ε : ℚ} {t₁ t₂ : WinCert} (u₀ u : WinNode)
    (hpref : t₁ <+: t₂) {br : RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ}
    (hbr : ValidWinBranch n ε (dummyWinNode :: t₁) u br) :
    ValidWinBranch n ε (u₀ :: t₂) u br := by
  obtain ⟨h1, h2, h3, h4, child, hget, hs, hgd⟩ := validWinBranch_iff.mp hbr
  rcases hidx : br.2.2 with _ | m
  · simp [hidx] at hget; simp [← hget, dummyWinNode] at hs
  · obtain ⟨_, rfl⟩ := hpref; rw [hidx, List.getElem?_cons_succ] at hget
    refine validWinBranch_iff.mpr ⟨h1, h2, h3, h4, child, ?_, hs, hgd⟩
    simpa [hidx, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hget).1] using hget

private lemma validWinNode_cons_mono {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} {lvl k : ℕ}
    {c_box d : ℚ} {n : ℕ} {ε : ℚ} {t₁ t₂ : WinCert} (u₀ : WinNode) (hpref : t₁ <+: t₂)
    {u : WinNode} (hu : ValidWinNode R lvl k c_box d n ε (dummyWinNode :: t₁) u) :
    ValidWinNode R lvl k c_box d n ε (u₀ :: t₂) u :=
  let ⟨hg, hbad, hbrs, hcov⟩ := validWinNode_iff.mp hu
  validWinNode_iff.mpr
    ⟨hg, hbad, fun br hbr ↦ validWinBranch_cons_mono u₀ u hpref (hbrs br hbr), hcov⟩

private lemma validWinNode_shift_cons {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} {lvl k : ℕ}
    {c_box d : ℚ} {n : ℕ} {ε : ℚ} (pref ccert : WinCert)
    (hvalid : ∀ u ∈ ccert, ValidWinNode R lvl k c_box d n ε ccert u) {u : WinNode}
    (hu : u ∈ ccert) : ValidWinNode R lvl k c_box d n ε
      (dummyWinNode :: (pref ++ ccert.map (shiftWinNode (1 + pref.length))))
      (shiftWinNode (1 + pref.length) u) := by
  obtain ⟨hg, hbad, hbrs, hcov⟩ := validWinNode_iff.mp (hvalid u hu)
  refine validWinNode_iff.mpr ⟨hg, hbad, fun br' hbr' ↦ ?_,
    by simpa [shiftWinNode, List.map_map, Function.comp_def] using hcov⟩
  obtain ⟨br, hbr, rfl⟩ := List.mem_map.mp (show br' ∈ _ from hbr')
  obtain ⟨h1, h2, h3, h4, child, hget, hs, hgd⟩ := validWinBranch_iff.mp (hbrs br hbr)
  refine validWinBranch_iff.mpr ⟨h1, h2, h3, h4, shiftWinNode (1 + pref.length) child, ?_, hs, hgd⟩
  dsimp only; rw [show br.2.2 + (1 + pref.length) = (pref.length + br.2.2) + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_map, hget]; rfl

private def mergeChildCertsAux :
    List ((RatBox (ℕ × ℕ × List Bool) × List Bool) × WinCert) →
    WinCert → List (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ) →
    WinCert × List (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ)
  | [], accNodes, accBranches => (accNodes, accBranches)
  | ((C, σ), ccert) :: rest, accNodes, accBranches =>
    let off := 1 + accNodes.length
    mergeChildCertsAux rest (accNodes ++ ccert.map (shiftWinNode off))
      ((C, σ, off) :: accBranches)

private lemma mergeChildCertsAux_spec {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop} {lvl k : ℕ}
    {c_box d : ℚ} {n : ℕ} {ε : ℚ} {σs : List (List Bool)}
    (pairs : List ((RatBox (ℕ × ℕ × List Bool) × List Bool) × WinCert)) (accNodes : WinCert)
    (accBranches : List (RatBox (ℕ × ℕ × List Bool) × List Bool × ℕ))
    (hpairs : ∀ p ∈ pairs, winGuardOk σs p.1.1 = true ∧ p.1.2.length = n ∧ p.1.2 ∉ σs ∧
      ((p.1.2 :: σs).dedup.length : ℚ) * (2 : ℚ)⁻¹ ^ n ≤ ε ∧
      (∃ croot, p.2[0]? = some croot ∧ croot.strings = σs ++ [p.1.2] ∧ croot.guardBox = p.1.1) ∧
      ∀ u ∈ p.2, ValidWinNode R lvl k c_box d n ε p.2 u)
    (hacc_nodes : ∀ u ∈ accNodes, ValidWinNode R lvl k c_box d n ε (dummyWinNode :: accNodes) u)
    (hacc_brs : ∀ br ∈ accBranches,
      ValidWinBranch n ε (dummyWinNode :: accNodes) ⟨σs, [], [], []⟩ br) :
    let res := mergeChildCertsAux pairs accNodes accBranches
    accNodes <+: res.1 ∧
    (∀ u ∈ res.1, ValidWinNode R lvl k c_box d n ε (dummyWinNode :: res.1) u) ∧
    (∀ br ∈ res.2, ValidWinBranch n ε (dummyWinNode :: res.1) ⟨σs, [], [], []⟩ br) ∧
    (∀ B, B ∈ res.2.map Prod.fst ↔
      B ∈ pairs.map (fun x ↦ x.1.1) ∨ B ∈ accBranches.map Prod.fst) := by
  induction pairs generalizing accNodes accBranches with
  | nil => exact ⟨List.prefix_refl _, hacc_nodes, hacc_brs, by simp [mergeChildCertsAux]⟩
  | cons hd rest ih =>
    rcases hd with ⟨⟨C, σ⟩, ccert⟩
    obtain ⟨hgd, hlen, hnin, hcost, ⟨croot, hcget, hcstr, hcgd⟩, hcvalid⟩ :=
      hpairs ((C, σ), ccert) List.mem_cons_self
    let off := 1 + accNodes.length; let accNodes' := accNodes ++ ccert.map (shiftWinNode off)
    have hpref_step : accNodes <+: accNodes' := List.prefix_append _ _
    have hnodes' : ∀ u ∈ accNodes',
        ValidWinNode R lvl k c_box d n ε (dummyWinNode :: accNodes') u := fun u hu ↦
      (List.mem_append.mp hu).elim (fun h ↦ validWinNode_cons_mono _ hpref_step (hacc_nodes u h))
        fun h ↦ let ⟨v, hv, he⟩ := List.mem_map.mp h
          he ▸ validWinNode_shift_cons accNodes ccert hcvalid hv
    have hbrs' : ∀ br ∈ (C, σ, off) :: accBranches,
        ValidWinBranch n ε (dummyWinNode :: accNodes') ⟨σs, [], [], []⟩ br := fun br hbr ↦ by
      rcases List.mem_cons.mp hbr with rfl | hbr_old
      · refine validWinBranch_iff.mpr ⟨by simpa [winGuardOk] using hgd, hlen, hnin, hcost,
          shiftWinNode off croot, ?_, hcstr, hcgd⟩
        rw [show off = accNodes.length + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_map, hcget]
        simp [off, Nat.add_comm]
      · exact validWinBranch_cons_mono _ _ hpref_step (hacc_brs br hbr_old)
    obtain ⟨hpref_rest, hnodes_f, hbrs_f, hcov_f⟩ := ih accNodes' ((C, σ, off) :: accBranches)
      (fun p hp ↦ hpairs p (List.mem_cons_of_mem _ hp)) hnodes' hbrs'
    refine ⟨hpref_step.trans hpref_rest, hnodes_f, hbrs_f, fun B ↦ by
      dsimp only [mergeChildCertsAux]; rw [hcov_f]; simp only [List.map_cons, List.mem_cons]; tauto⟩

private lemma exists_cert_of_canWinBox {k lvl n : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))} {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    (hR_spec : ∀ (j : Fin k) (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
      (L ∉ 𝓜 j ↔ ∃ B : RatBox (ℕ × List Bool), R (lvl, j.1, t, B) ∧ evalRatBox (approxAt L) B))
    {c_box d : ℚ} {ε : ℚ} :
    ∀ m : ℕ, ∀ σs : List (List Bool), ∀ guardBox : RatBox (ℕ × ℕ × List Bool),
      2 ^ n - σs.length = m → σs.Nodup → (∀ τ ∈ σs, τ.length = n) →
      winGuardOk σs guardBox = true → (∀ F ∈ compactCube (boundRoot c_box),
        evalClosedRatBox F guardBox → CanWinBox 𝓜 c_box d n ε σs F) →
      ∃ cert : WinCert, ∃ root : WinNode, cert[0]? = some root ∧ root.strings = σs ∧
        root.guardBox = guardBox ∧ ∀ u ∈ cert, ValidWinNode R lvl k c_box d n ε cert u := by
  classical
  intro m; refine Nat.strongRecOn m fun m ih σs guardBox hm hnodup hlen hguard_ok hcan ↦ ?_
  let IsGoodBranch (C : RatBox (ℕ × ℕ × List Bool)) (σ : List Bool) : Prop :=
    winGuardOk σs C = true ∧ σ.length = n ∧ σ ∉ σs ∧
    ((σ :: σs).dedup.length : ℚ) * (2 : ℚ)⁻¹ ^ n ≤ ε ∧ ∀ F' ∈ compactCube (boundRoot c_box),
      evalClosedRatBox F' C → CanWinBox 𝓜 c_box d n ε (σs ++ [σ]) F'
  let GoodBox (B : RatBox (ℕ × ℕ × List Bool)) : Prop :=
    B ∈ complBoxes guardBox ∨ BadOrWonBox R lvl k c_box d σs B ∨ ∃ σ, IsGoodBranch B σ
  have hcov_all : compactCube (boundRoot c_box) ⊆
      ⋃ (i : {B // GoodBox B}), {F | evalRatBox F i.1} := by
    intro F hF_cube
    by_cases hgd : evalClosedRatBox F guardBox
    · cases hcan F hF_cube hgd with
      | bad _ _ hnot =>
        obtain ⟨B, hBad, heval⟩ :=
          (not_validPlayClosed_iff_exists_badOrWonBox hR_spec c_box d σs F).mp hnot
        exact Set.mem_iUnion.mpr ⟨⟨B, Or.inr (Or.inl hBad)⟩, heval⟩
      | step _ _ σ hσ_len hσ_notin hσ_cost hcont =>
        obtain ⟨hnodup', hlen', _⟩ := step_nodup_lt hnodup hlen hσ_len hσ_notin
        obtain ⟨C, hC_guard, hC_open, hC_closed⟩ := exists_branchBox_of_canWinBox_step hF_cube
          hcont (exists_open_ratBox_canWinBox hR_spec _ (σs ++ [σ]) rfl hnodup' hlen')
        exact Set.mem_iUnion.mpr
          ⟨⟨C, Or.inr (Or.inr ⟨σ, hC_guard, hσ_len, hσ_notin, hσ_cost, hC_closed⟩)⟩, hC_open⟩
    · obtain ⟨B, hBc, heval⟩ := not_evalClosedRatBox_iff.mp hgd
      exact Set.mem_iUnion.mpr ⟨⟨B, Or.inl hBc⟩, heval⟩
  obtain ⟨s, hs⟩ := (isCompact_compactCube (boundRoot c_box)).elim_finite_subcover
    (fun i : {B // GoodBox B} ↦ {F : (ℕ × ℕ × List Bool) → ℝ | evalRatBox F i.1})
    (fun i ↦ isOpen_setOf_evalRatBox i.1) hcov_all
  let badList := (s.toList.filter fun i ↦ decide (BadOrWonBox R lvl k c_box d σs i.1)).map
    Subtype.val
  have hbad_spec : ∀ B ∈ badList, BadOrWonBox R lvl k c_box d σs B := fun B hB ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB; simpa using (List.mem_filter.mp hi).2
  have hchild : ∀ C σ, IsGoodBranch C σ → ∃ ccert : WinCert, ∃ croot : WinNode,
      ccert[0]? = some croot ∧ croot.strings = σs ++ [σ] ∧ croot.guardBox = C ∧
      ∀ u ∈ ccert, ValidWinNode R lvl k c_box d n ε ccert u :=
    fun C σ ⟨hgd, hlen_σ, hnin, _, hcan'⟩ ↦ by
      obtain ⟨hn', hl', hm_lt⟩ := step_nodup_lt hnodup hlen hlen_σ hnin
      have hgd' : winGuardOk (σs ++ [σ]) C = true := by
        simp only [winGuardOk, List.all_eq_true, decide_eq_true_eq, List.length_append] at hgd ⊢
        exact fun b hb ↦ Nat.lt_of_lt_of_le (hgd b hb) (Nat.le_add_right _ _)
      exact ih _ (hm ▸ hm_lt) (σs ++ [σ]) C rfl hn' hl' hgd' hcan'
  let pairs := s.toList.flatMap fun i ↦ if h : ∃ σ, IsGoodBranch i.1 σ then
    [((i.1, Classical.choose h), Classical.choose (hchild i.1 _ (Classical.choose_spec h)))] else []
  have hpairs_ok : ∀ q ∈ pairs, winGuardOk σs q.1.1 = true ∧ q.1.2.length = n ∧ q.1.2 ∉ σs ∧
      ((q.1.2 :: σs).dedup.length : ℚ) * (2 : ℚ)⁻¹ ^ n ≤ ε ∧
      (∃ croot, q.2[0]? = some croot ∧ croot.strings = σs ++ [q.1.2] ∧ croot.guardBox = q.1.1) ∧
      ∀ u ∈ q.2, ValidWinNode R lvl k c_box d n ε q.2 u := fun q hq ↦ by
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hq; split_ifs at hi with h
    · rw [List.mem_singleton] at hi; subst hi
      obtain ⟨h1, h2, h3, h4, -⟩ := Classical.choose_spec h
      obtain ⟨croot, hget, hstr, hgd, hcvalid⟩ :=
        Classical.choose_spec (hchild i.1 _ (Classical.choose_spec h))
      exact ⟨h1, h2, h3, h4, ⟨croot, hget, hstr, hgd⟩, hcvalid⟩
    · simp at hi
  obtain ⟨_, hnodes_tail, hbrs_tail, hcov_brs⟩ := mergeChildCertsAux_spec pairs [] [] hpairs_ok
    (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
  let res := mergeChildCertsAux pairs [] []; let u₀ : WinNode := ⟨σs, guardBox, badList, res.2⟩
  have hcov_cube : coversCompactCube (boundRoot c_box)
      (complBoxes guardBox ++ badList ++ res.2.map Prod.fst) = true := by
    rw [coversCompactCube_eq_true_iff (boundRoot_nonneg c_box)]; intro F hF_cube
    obtain ⟨i, his, hiF⟩ := Set.mem_iUnion₂.mp (hs hF_cube)
    have his' : i ∈ s.toList := Finset.mem_toList.mpr his
    rcases i.2 with hcompl | hbad | hbr
    · exact Set.mem_iUnion₂.mpr
        ⟨i.1, List.mem_append_left _ (List.mem_append_left _ hcompl), hiF⟩
    · exact Set.mem_iUnion₂.mpr ⟨i.1, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨his', by simpa using hbad⟩, rfl⟩)), hiF⟩
    · refine Set.mem_iUnion₂.mpr ⟨i.1, List.mem_append_right _ ?_, hiF⟩
      rw [hcov_brs]; exact Or.inl <| List.mem_map.mpr
        ⟨((i.1, Classical.choose hbr),
          Classical.choose (hchild i.1 (Classical.choose hbr) (Classical.choose_spec hbr))),
          List.mem_flatMap.mpr ⟨i, his', by simp [hbr]⟩, rfl⟩
  refine ⟨u₀ :: res.1, u₀, rfl, rfl, rfl, fun u hu ↦ ?_⟩
  rcases List.mem_cons.mp hu with rfl | hu_tail
  · exact validWinNode_iff.mpr ⟨by simpa [winGuardOk, u₀] using hguard_ok, hbad_spec,
      fun br hbr ↦ validWinBranch_cons_mono u₀ u₀ (List.prefix_refl _) (hbrs_tail br hbr),
      hcov_cube⟩
  · exact validWinNode_cons_mono u₀ (List.prefix_refl _) (hnodes_tail u hu_tail)

/-- **Effective compactness extraction (`exists_winCert_of_classCatchWins`)**: from any abstract
winning strategy for `ClassCatchWins 𝓜 c (d : ℝ) n ε_game`, with rational approximations
`(c_box : ℝ) < c` and `ε_game ≤ (ε : ℝ)`, there exists a valid finite rational open-box
certificate `cert : WinCert`. -/
theorem exists_winCert_of_classCatchWins {k lvl n : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))} {R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop}
    (hR_spec : ∀ (j : Fin k) (t : ℕ) (L : List (List Bool → ℝ)), L.length = t + 1 →
      (L ∉ 𝓜 j ↔ ∃ B : RatBox (ℕ × List Bool), R (lvl, j.1, t, B) ∧ evalRatBox (approxAt L) B))
    {c c_box d : ℚ} (hc_box_lt : (c_box : ℝ) < c) {ε_game : ℝ} {ε : ℚ} (hε_le : ε_game ≤ (ε : ℝ))
    (hwin : ClassCatchWins 𝓜 (c : ℝ) (d : ℝ) n ε_game) :
    ∃ cert : WinCert, ValidWinCert R lvl k c_box d n ε cert := by
  rw [classCatchWins_iff] at hwin
  obtain ⟨cert, root, hget, hstr, hguard, hvalid⟩ :=
    exists_cert_of_canWinBox (n := n) hR_spec (2 ^ n) [] [] (by simp) List.nodup_nil
      (fun _ h ↦ nomatch h) (by simp [winGuardOk]) fun F hF _ ↦ by
        simpa [playedStrings_def] using canWinBox_of_canWinFrom hc_box_lt hε_le hwin F hF
          (fun _ h ↦ nomatch h)
  exact ⟨cert, validWinCert_iff.mpr ⟨⟨root, hget, hstr, hguard⟩, hvalid⟩⟩

end Papers.arxiv_2112_14416
