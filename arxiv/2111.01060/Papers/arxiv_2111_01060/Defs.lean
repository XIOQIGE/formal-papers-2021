module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Core Definitions for Insdel Locally Decodable and Correctable Codes

This module formalizes the foundational definitions and structural properties of locally decodable
codes (LDCs) and locally correctable codes (LCCs) for insertion and deletion errors from
Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu, *Exponential Lower Bounds for Locally Decodable and
Correctable Codes for Insertions and Deletions* (`arXiv:2111.01060`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_01060.QueryTree`: Deterministic adaptive query decision tree of depth at
  most $q$ over a word of length $m'$.
* `Papers.arxiv_2111_01060.NonAdaptiveRule`, `Papers.arxiv_2111_01060.ExactQueryRule`:
  Deterministic non-adaptive local decoding rules querying at most $q$ (resp. exactly $q$)
  positions, with exact-$q$ query padding (`NonAdaptiveRule.toExactQueryRule`).
* `Papers.arxiv_2111_01060.IsInsdelLDC`, `Papers.arxiv_2111_01060.IsNonAdaptiveInsdelLDC`,
  `Papers.arxiv_2111_01060.IsFieldInsdelLDC`,
  `Papers.arxiv_2111_01060.IsNonAdaptiveFieldInsdelLDC`:
  $(q, \delta, \varepsilon)$-locally decodable insdel codes (adaptive and non-adaptive), along with
  automatic injectivity and the bound $\delta < 1/2$ for non-trivial codes.
* `Papers.arxiv_2111_01060.IsInsdelLCC`, `Papers.arxiv_2111_01060.IsNonAdaptiveInsdelLCC`,
  `Papers.arxiv_2111_01060.IsSetInsdelLCC`, `Papers.arxiv_2111_01060.IsNonAdaptiveSetInsdelLCC`:
  $(q, \delta, \varepsilon)$-locally correctable insdel codes.
* `Papers.arxiv_2111_01060.BoolChannel`, `Papers.arxiv_2111_01060.IsChannelLDCOnAverage`,
  `Papers.arxiv_2111_01060.IsNonAdaptiveChannelLDCOnAverage`: $m$-bit Markov channels and
  channel local decoding on average.
* `Papers.arxiv_2111_01060.PrivKeyScheme`, `Papers.arxiv_2111_01060.NonAdaptivePrivKeyScheme`,
  `Papers.arxiv_2111_01060.IsPrivKeyInsdelLDCAtError`,
  `Papers.arxiv_2111_01060.IsNonAdaptivePrivKeyInsdelLDCAtError`,
  `Papers.arxiv_2111_01060.IsNegligible`: Private-key insdel LDCs against oblivious channels.
* `Papers.arxiv_2111_01060.boolEquivZMod2`, `Papers.arxiv_2111_01060.IsLinearEncoding`,
  `Papers.arxiv_2111_01060.IsAffineEncoding`: Linear and affine binary codes over $\mathbb{F}_2$.
* `Papers.arxiv_2111_01060.binEntropy2`: Base-$2$ binary Shannon entropy $\mathcal{H}(p)$.
* `Papers.arxiv_2111_01060.GapTuple`, `Papers.arxiv_2111_01060.gapTupleEquivFinset`: The
  bijection $\psi_{M, q}$ between gap-represented $q$-tuples and $q$-element index subsets.

## Source correspondence

* Definition 1 (`\label{def:InsdelLDC}`, `intro.tex:34-44`) ↔ `IsInsdelLDC`,
  `IsNonAdaptiveInsdelLDC`.
* Linear and affine binary codes (`intro.tex:62`, `2querylb.tex:123`) ↔ `IsLinearEncoding`,
  `IsAffineEncoding`.
* Definition 2 (`\label{def:InsdelLCC}`, `intro.tex:169-179`) ↔ `IsInsdelLCC`,
  `IsNonAdaptiveInsdelLCC`, `IsSetInsdelLCC`, `IsNonAdaptiveSetInsdelLCC`.
* Channel & channel decoding on average (`intro.tex:209-225`) ↔ `BoolChannel`,
  `IsChannelLDCOnAverage`, `IsNonAdaptiveChannelLDCOnAverage`.
* Exact-$q$ query padding & gap-tuple bijection $\psi_{m, q}$ (`prelim.tex:11-14`) ↔
  `NonAdaptiveRule.toExactQueryRule`, `GapTuple`, `gapTupleEquivFinset`.
* Base-$2$ binary entropy $\mathcal{H}$ (`prelim.tex:17`) ↔ `binEntropy2`.
* Private-key insdel LDCs (`\label{subsec:privkeyinsdel}`, `appendix.tex:16-20`) ↔
  `PrivKeyScheme`, `NonAdaptivePrivKeyScheme`, `IsPrivKeyInsdelLDCAtError`,
  `IsNonAdaptivePrivKeyInsdelLDCAtError`, `IsNegligible`.

-/

public section

namespace Papers.arxiv_2111_01060

open Finset
open scoped List

/-! ### Uniform discrete distributions and insertion-deletion word distance -/

/-- Uniform probability mass function on a nonempty finite type, reusing
`Cslib.Probability.PMF.uniformOfFintype`. -/
noncomputable abbrev uniformFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  Cslib.Probability.PMF.uniformOfFintype α

theorem uniformFintype_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformFintype α a = (Fintype.card α : ENNReal)⁻¹ :=
  Cslib.Probability.PMF.uniformOfFintype_apply a

/-- A single-character pure insertion or deletion step (without substitution) transforming one
finite word over `α` into another. -/
inductive SingleInsdelStep {α : Type*} : List α → List α → Prop
  /-- Delete the head character `a` from `a :: u`. -/
  | delete (a : α) (u : List α) : SingleInsdelStep (a :: u) u
  /-- Insert a character `a` at the head of `u`. -/
  | insert (a : α) (u : List α) : SingleInsdelStep u (a :: u)
  /-- Perform a single insertion or deletion step inside the tail of `a :: u`. -/
  | cons (a : α) {u v : List α} (h : SingleInsdelStep u v) : SingleInsdelStep (a :: u) (a :: v)

/-- Reversing a single insertion or deletion step yields a single deletion or insertion step. -/
theorem SingleInsdelStep.symm {α : Type*} {u v : List α} (h : SingleInsdelStep u v) :
    SingleInsdelStep v u := by
  induction h with
  | delete a u => exact .insert a u
  | insert a u => exact .delete a u
  | cons a _ ih => exact .cons a ih

/-- Every single insertion or deletion step satisfies `v.length ≤ u.length + 1`. -/
theorem SingleInsdelStep.length_le_succ {α : Type*} {u v : List α} (h : SingleInsdelStep u v) :
    v.length ≤ u.length + 1 := by
  induction h with
  | delete _ _ => simp only [List.length_cons]; omega
  | insert _ _ => simp
  | cons _ _ ih => simpa using Nat.succ_le_succ ih

/-- Every single insertion or deletion step changes word length by at most `1`. -/
theorem SingleInsdelStep.length_sub_le {α : Type*} {u v : List α} (h : SingleInsdelStep u v) :
    u.length ≤ v.length + 1 ∧ v.length ≤ u.length + 1 :=
  ⟨h.symm.length_le_succ, h.length_le_succ⟩

/-- Predicate asserting that word `u` transforms into word `v` via `k` pure insertion and deletion
steps. -/
inductive HasInsdelSeq {α : Type*} : List α → List α → ℕ → Prop
  | refl (u : List α) : HasInsdelSeq u u 0
  | step {u v w : List α} {k : ℕ} (hstep : SingleInsdelStep u v) (hrest : HasInsdelSeq v w k) :
      HasInsdelSeq u w (k + 1)

@[simp, grind =]
theorem hasInsdelSeq_zero_iff {α : Type*} {u v : List α} : HasInsdelSeq u v 0 ↔ u = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ HasInsdelSeq.refl u⟩

@[grind =]
theorem hasInsdelSeq_succ_iff {α : Type*} {u w : List α} {k : ℕ} :
    HasInsdelSeq u w (k + 1) ↔ ∃ v : List α, SingleInsdelStep u v ∧ HasInsdelSeq v w k :=
  ⟨fun h ↦ by cases h with | step hs hr => exact ⟨_, hs, hr⟩,
    fun ⟨_, hs, hr⟩ ↦ HasInsdelSeq.step hs hr⟩

theorem HasInsdelSeq.cons {α : Type*} (a : α) {u v : List α} {k : ℕ} (h : HasInsdelSeq u v k) :
    HasInsdelSeq (a :: u) (a :: v) k := by
  induction h with | refl _ => exact .refl _ | step hs _ ih => exact .step (.cons a hs) ih

theorem HasInsdelSeq.snoc {α : Type*} {u v w : List α} {k : ℕ} (h : HasInsdelSeq u v k)
    (hstep : SingleInsdelStep v w) : HasInsdelSeq u w (k + 1) := by
  induction h with
  | refl _ => exact .step hstep (.refl w)
  | step hf _ ih => exact .step hf (ih hstep)

theorem HasInsdelSeq.trans {α : Type*} {u v w : List α} {k₁ k₂ : ℕ} (h₁ : HasInsdelSeq u v k₁)
    (h₂ : HasInsdelSeq v w k₂) : HasInsdelSeq u w (k₁ + k₂) := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hstep _ ih => rw [Nat.succ_add]; exact .step hstep (ih h₂)

theorem HasInsdelSeq.symm {α : Type*} {u v : List α} {k : ℕ} (h : HasInsdelSeq u v k) :
    HasInsdelSeq v u k := by
  induction h with | refl u => exact .refl u | step hs _ ih => exact ih.snoc hs.symm

/-- Every subsequence `w <+ u` is obtained from `u` by `u.length - w.length` deletions. -/
theorem HasInsdelSeq.of_sublist {α : Type*} {w u : List α} (h : w <+ u) :
    HasInsdelSeq u w (u.length - w.length) := by
  induction h with
  | slnil => exact .refl []
  | @cons w' u' a h' ih =>
    have hlen : w'.length ≤ u'.length := h'.length_le
    rw [show (a :: u').length - w'.length = (u'.length - w'.length) + 1 by simp; omega]
    exact .step (.delete a u') ih
  | @cons_cons w' u' a _ ih =>
    simpa only [List.length_cons, Nat.succ_sub_succ_eq_sub] using ih.cons a

/-- Any `k`-step insdel sequence from `u` to `v` changes length by at most `k`. -/
theorem HasInsdelSeq.length_sub_le {α : Type*} {u v : List α} {k : ℕ} (h : HasInsdelSeq u v k) :
    u.length ≤ v.length + k ∧ v.length ≤ u.length + k := by
  induction h with | refl _ => simp | step hs _ ih => have := hs.length_sub_le; omega

private lemma SingleInsdelStep.cases_sublist {α : Type*} {u v : List α}
    (h : SingleInsdelStep u v) :
    (v <+ u ∧ u.length = v.length + 1) ∨ (u <+ v ∧ v.length = u.length + 1) := by
  induction h with
  | delete a u => exact Or.inl ⟨List.sublist_cons_self a u, by simp⟩
  | insert a u => exact Or.inr ⟨List.sublist_cons_self a u, by simp⟩
  | cons a _ ih =>
    rcases ih with ⟨hs, hl⟩ | ⟨hs, hl⟩ <;>
      [exact Or.inl ⟨hs.cons_cons a, by simp [hl]⟩; exact Or.inr ⟨hs.cons_cons a, by simp [hl]⟩]

private lemma SingleInsdelStep.exists_sublist_of_sublist {α : Type*} {u v s : List α}
    (hstep : SingleInsdelStep u v) (hs : s <+ v) :
    ∃ s' : List α, s' <+ u ∧ s' <+ s ∧ s.length ≤ s'.length + 1 := by
  induction hstep generalizing s with
  | delete a u => exact ⟨s, hs.trans (List.sublist_cons_self a u), List.Sublist.refl s, by omega⟩
  | insert a u =>
    rcases List.sublist_cons_iff.mp hs with hsu | ⟨r, rfl, hru⟩
    · exact ⟨s, hsu, List.Sublist.refl s, by omega⟩
    · exact ⟨r, hru, List.sublist_cons_self a r, by simp⟩
  | cons a _ ih =>
    rcases List.sublist_cons_iff.mp hs with hsv | ⟨r, rfl, hrv⟩
    · obtain ⟨s', hs'u, hs's, hlen⟩ := ih hsv
      exact ⟨s', hs'u.trans (List.sublist_cons_self a _), hs's, hlen⟩
    · obtain ⟨r', hr'u, hr'r, hlen⟩ := ih hrv
      exact ⟨a :: r', hr'u.cons_cons a, hr'r.cons_cons a, by simpa using Nat.succ_le_succ hlen⟩

/-- Length of a longest common subsequence of two words (`Cslib.Algorithms.Lean.EditDistance`). -/
abbrev lcsLength {α : Type*} [DecidableEq α] (u v : List α) : ℕ :=
  Cslib.Algorithms.Lean.EditDistance.lcsLength u v

/-- Pure insertion-deletion distance between two words (`editDist Costs.indel`). -/
abbrev insdelDist {α : Type*} [DecidableEq α] (u v : List α) : ℕ :=
  Cslib.Algorithms.Lean.EditDistance.editDist Cslib.Algorithms.Lean.EditDistance.Costs.indel u v

/-- Unit-cost Levenshtein edit distance between two words (`editDist Costs.unit`). -/
abbrev editDist {α : Type*} [DecidableEq α] (u v : List α) : ℕ :=
  Cslib.Algorithms.Lean.EditDistance.editDist Cslib.Algorithms.Lean.EditDistance.Costs.unit u v

theorem length_le_lcsLength_of_sublist {α : Type*} [DecidableEq α] {u v w : List α}
    (hwu : w <+ u) (hwv : w <+ v) : w.length ≤ lcsLength u v :=
  Cslib.Algorithms.Lean.EditDistance.length_le_lcsLength hwu hwv

theorem insdelDist_add_two_mul_lcsLength {α : Type*} [DecidableEq α] (u v : List α) :
    insdelDist u v + 2 * lcsLength u v = u.length + v.length :=
  Cslib.Algorithms.Lean.EditDistance.editDist_indel_add_two_mul u v

theorem insdelDist_nil_right {α : Type*} [DecidableEq α] (u : List α) :
    insdelDist u [] = u.length :=
  Cslib.Algorithms.Lean.EditDistance.editDist_indel_nil_right u

theorem insdelDist_self {α : Type*} [DecidableEq α] (u : List α) :
    insdelDist u u = 0 := by
  have h1 := insdelDist_add_two_mul_lcsLength u u
  have h2 := length_le_lcsLength_of_sublist (List.Sublist.refl u) (List.Sublist.refl u)
  omega

theorem lcsLength_comm {α : Type*} [DecidableEq α] (u v : List α) :
    lcsLength u v = lcsLength v u := by
  obtain ⟨h1, h2, h3⟩ := Cslib.Algorithms.Lean.EditDistance.lcs_spec u v
  obtain ⟨h4, h5, h6⟩ := Cslib.Algorithms.Lean.EditDistance.lcs_spec v u
  have hle1 := length_le_lcsLength_of_sublist h2 h1
  have hle2 := length_le_lcsLength_of_sublist h5 h4
  dsimp only [lcsLength] at *
  omega

theorem insdelDist_comm {α : Type*} [DecidableEq α] (u v : List α) :
    insdelDist u v = insdelDist v u := by
  have h1 := insdelDist_add_two_mul_lcsLength u v
  have h2 := insdelDist_add_two_mul_lcsLength v u
  have h3 := lcsLength_comm u v
  omega

/-- Every pair of words `(u, v)` admits an insdel sequence of length `insdelDist u v`. -/
theorem hasInsdelSeq_insdelDist {α : Type*} [DecidableEq α] (u v : List α) :
    HasInsdelSeq u v (insdelDist u v) := by
  obtain ⟨hwu, hwv, hlen⟩ := Cslib.Algorithms.Lean.EditDistance.lcs_spec u v
  have h12 := (HasInsdelSeq.of_sublist hwu).trans (HasInsdelSeq.of_sublist hwv).symm
  have := hwu.length_le; have := hwv.length_le
  have hid := insdelDist_add_two_mul_lcsLength u v
  dsimp only [lcsLength] at hid
  rwa [show u.length - (Cslib.Algorithms.Lean.EditDistance.lcs u v).length +
    (v.length - (Cslib.Algorithms.Lean.EditDistance.lcs u v).length) = insdelDist u v by omega]
    at h12

private lemma SingleInsdelStep.insdelDist_le_add_one {α : Type*} [DecidableEq α] {u v : List α}
    (hstep : SingleInsdelStep u v) (w : List α) : insdelDist u w ≤ insdelDist v w + 1 := by
  have hu := insdelDist_add_two_mul_lcsLength u w
  have hv := insdelDist_add_two_mul_lcsLength v w
  dsimp only [lcsLength] at hu hv
  obtain ⟨hsv, hsw, hlen_s⟩ := Cslib.Algorithms.Lean.EditDistance.lcs_spec v w
  rcases hstep.cases_sublist with ⟨hvu, hlen⟩ | ⟨_, hlen⟩
  · have hlcs := length_le_lcsLength_of_sublist (hsv.trans hvu) hsw
    dsimp only [lcsLength] at hlcs; omega
  · obtain ⟨s', hs'u, hs's, hslen⟩ := hstep.exists_sublist_of_sublist hsv
    have hlcs := length_le_lcsLength_of_sublist hs'u (hs's.trans hsw)
    dsimp only [lcsLength] at hlcs; omega

/-- Every `k`-step insdel sequence from `u` to `v` satisfies `insdelDist u v ≤ k`. -/
theorem HasInsdelSeq.insdelDist_le {α : Type*} [DecidableEq α] {u v : List α} {k : ℕ}
    (h : HasInsdelSeq u v k) : insdelDist u v ≤ k := by
  induction h with
  | refl u => simp [insdelDist_self]
  | @step _ _ w _ hstep _ ih => have := hstep.insdelDist_le_add_one w; omega

/-- Unit-cost Levenshtein edit distance is bounded above by pure insertion-deletion distance. -/
theorem editDist_le_insdelDist {α : Type*} [DecidableEq α] (u v : List α) :
    editDist u v ≤ insdelDist u v := by
  let s := Cslib.Algorithms.Lean.EditDistance.optScript
    Cslib.Algorithms.Lean.EditDistance.Costs.indel u v
  have hle1 : editDist s.src s.tgt ≤
      s.cost Cslib.Algorithms.Lean.EditDistance.Costs.unit :=
    Cslib.Algorithms.Lean.EditDistance.editDist_le_cost _ s
  rw [Cslib.Algorithms.Lean.EditDistance.src_optScript,
    Cslib.Algorithms.Lean.EditDistance.tgt_optScript] at hle1
  have hle2 : ∀ t : Cslib.Algorithms.Lean.EditDistance.EditScript α,
      t.cost Cslib.Algorithms.Lean.EditDistance.Costs.unit ≤
        t.cost Cslib.Algorithms.Lean.EditDistance.Costs.indel := fun t ↦ by
    induction t with
    | nil => simp
    | cons op t ih =>
      cases op <;> simp only [Cslib.Algorithms.Lean.EditDistance.EditScript.cost_cons,
        Cslib.Algorithms.Lean.EditDistance.EditOp.cost,
        Cslib.Algorithms.Lean.EditDistance.Costs.unit_del,
        Cslib.Algorithms.Lean.EditDistance.Costs.indel_del,
        Cslib.Algorithms.Lean.EditDistance.Costs.unit_ins,
        Cslib.Algorithms.Lean.EditDistance.Costs.indel_ins,
        Cslib.Algorithms.Lean.EditDistance.Costs.unit_sub,
        Cslib.Algorithms.Lean.EditDistance.Costs.indel_sub] <;> (try split_ifs) <;> omega
  exact hle1.trans ((hle2 s).trans (Cslib.Algorithms.Lean.EditDistance.cost_optScript _ u v).le)

/-! ### Query decision trees and non-adaptive query rules -/

/-- A deterministic adaptive decision tree making at most `q` queries to a word of length `m'`
over alphabet `α` and outputting a value in `β`. -/
inductive QueryTree (α β : Type*) (m' : ℕ) : ℕ → Type _
  /-- Immediate output without further queries. -/
  | leaf {q : ℕ} (out : β) : QueryTree α β m' q
  /-- Query coordinate `idx : Fin m'` and branch on the observed symbol in `α`. -/
  | query {q : ℕ} (idx : Fin m') (next : α → QueryTree α β m' q) : QueryTree α β m' (q + 1)

/-- Evaluate an adaptive query decision tree `t` on a word `y : Fin m' → α`. -/
def QueryTree.eval {α β : Type*} {m' q : ℕ} : QueryTree α β m' q → (Fin m' → α) → β
  | .leaf out, _ => out
  | .query idx next, y => (next (y idx)).eval y

@[simp, grind =]
theorem QueryTree.eval_leaf {α β : Type*} {m' q : ℕ} (out : β) (y : Fin m' → α) :
    (QueryTree.leaf (q := q) out).eval y = out := by
  rfl

@[simp, grind =]
theorem QueryTree.eval_query {α β : Type*} {m' q : ℕ} (idx : Fin m')
    (next : α → QueryTree α β m' q) (y : Fin m' → α) :
    (QueryTree.query idx next).eval y = (next (y idx)).eval y := by
  rfl

/-- Set of coordinates queried by `t` along its execution on `y`. -/
def QueryTree.queriedSet {α β : Type*} {m' : ℕ} :
    {q : ℕ} → QueryTree α β m' q → (Fin m' → α) → Finset (Fin m')
  | _, .leaf _, _ => ∅
  | _, .query idx next, y => insert idx ((next (y idx)).queriedSet y)

/-- Every `QueryTree α β m' q` reads at most `q` distinct coordinates on every input word `y`. -/
theorem QueryTree.card_queriedSet_le {α β : Type*} {m' : ℕ} :
    ∀ {q : ℕ} (t : QueryTree α β m' q) (y : Fin m' → α), (t.queriedSet y).card ≤ q
  | _, .leaf _, _ => by simp [QueryTree.queriedSet]
  | q + 1, .query idx next, y => by
    calc
      (insert idx ((next (y idx)).queriedSet y)).card
        ≤ ((next (y idx)).queriedSet y).card + 1 := Finset.card_insert_le _ _
      _ ≤ q + 1 := Nat.add_le_add_right (QueryTree.card_queriedSet_le (next (y idx)) y) 1

/-- Increase the query budget of a `QueryTree` from `q` to `q' ≥ q`. -/
def QueryTree.weaken {α β : Type*} {m' : ℕ} :
    {q q' : ℕ} → (h : q ≤ q') → QueryTree α β m' q → QueryTree α β m' q'
  | _, _, _, .leaf out => .leaf out
  | _ + 1, _ + 1, h, .query idx next =>
    .query idx (fun a ↦ (next a).weaken (Nat.le_of_succ_le_succ h))

@[simp]
theorem QueryTree.eval_weaken {α β : Type*} {m' : ℕ} :
    ∀ {q q' : ℕ} (h : q ≤ q') (t : QueryTree α β m' q) (y : Fin m' → α),
      (t.weaken h).eval y = t.eval y
  | _, 0, _, .leaf _, _ => by rfl
  | _, _ + 1, _, .leaf _, _ => by rfl
  | _ + 1, _ + 1, h, .query idx next, y =>
    QueryTree.eval_weaken (Nat.le_of_succ_le_succ h) (next (y idx)) y

/-- Post-compose the output of a `QueryTree` with `f : β → γ`. -/
def QueryTree.mapOut {α β γ : Type*} {m' : ℕ} (f : β → γ) :
    {q : ℕ} → QueryTree α β m' q → QueryTree α γ m' q
  | _, .leaf out => .leaf (f out)
  | _, .query idx next => .query idx (fun a ↦ (next a).mapOut f)

@[simp]
theorem QueryTree.eval_mapOut {α β γ : Type*} {m' : ℕ} (f : β → γ) :
    ∀ {q : ℕ} (t : QueryTree α β m' q) (y : Fin m' → α),
      (t.mapOut f).eval y = f (t.eval y)
  | _, .leaf _, _ => by rfl
  | _, .query idx next, y => QueryTree.eval_mapOut f (next (y idx)) y

/-- A deterministic non-adaptive query rule on a word of length `m'` reading at most `q`
coordinates: specifies `queries : Finset (Fin m')` with `queries.card ≤ q` and a combiner
`(queries → α) → β`. -/
structure NonAdaptiveRule (α β : Type*) (m' q : ℕ) where
  /-- Fixed subset of queried positions, independent of the input word. -/
  queries : Finset (Fin m')
  /-- Upper bound on the number of queried positions. -/
  card_le : queries.card ≤ q
  /-- Output function applied to the restricted view on `queries`. -/
  combine : (queries → α) → β

/-- Evaluate a `NonAdaptiveRule` on a word `y : Fin m' → α`. -/
def NonAdaptiveRule.eval {α β : Type*} {m' q : ℕ} (r : NonAdaptiveRule α β m' q)
    (y : Fin m' → α) : β :=
  r.combine (fun j ↦ y j.1)

theorem NonAdaptiveRule.eval_def {α β : Type*} {m' q : ℕ} (r : NonAdaptiveRule α β m' q)
    (y : Fin m' → α) :
    r.eval y = r.combine (fun j ↦ y j.1) := by
  rfl

@[simp, grind =]
theorem NonAdaptiveRule.eval_mk {α β : Type*} {m' q : ℕ} (Q : Finset (Fin m')) (hQ : Q.card ≤ q)
    (g : (Q → α) → β) (y : Fin m' → α) :
    (NonAdaptiveRule.mk Q hQ g).eval y = g (fun j ↦ y j.1) := by
  rfl

/-- Post-compose the output of a `NonAdaptiveRule` with `f : β → γ`. -/
def NonAdaptiveRule.mapOut {α β γ : Type*} {m' q : ℕ} (f : β → γ)
    (r : NonAdaptiveRule α β m' q) : NonAdaptiveRule α γ m' q where
  queries := r.queries
  card_le := r.card_le
  combine v := f (r.combine v)

@[simp]
theorem NonAdaptiveRule.eval_mapOut {α β γ : Type*} {m' q : ℕ} (f : β → γ)
    (r : NonAdaptiveRule α β m' q) (y : Fin m' → α) :
    (r.mapOut f).eval y = f (r.eval y) := by
  rfl

private def buildTreeFromList {α β : Type*} {m' : ℕ} :
    (L : List (Fin m')) → ((∀ idx ∈ L, α) → β) → QueryTree α β m' L.length
  | [], k => .leaf (k (fun _ h ↦ nomatch h))
  | idx :: rest, k =>
    .query idx (fun a ↦ buildTreeFromList rest (fun f ↦
      k (fun j hj ↦ if hjeq : j = idx then a else f j (List.mem_of_ne_of_mem hjeq hj))))

private theorem eval_buildTreeFromList {α β : Type*} {m' : ℕ} :
    ∀ (L : List (Fin m')) (k : (∀ idx ∈ L, α) → β) (y : Fin m' → α),
      (buildTreeFromList L k).eval y = k (fun j _ ↦ y j)
  | [], k, _ => by
    simp only [buildTreeFromList, QueryTree.eval_leaf]
    congr
    funext j hj
    nomatch hj
  | idx :: rest, k, y => by
    simp only [buildTreeFromList, QueryTree.eval_query, eval_buildTreeFromList]
    congr
    funext j hj
    split_ifs with hjeq
    · subst hjeq; rfl
    · rfl

/-- Embed a `NonAdaptiveRule` into an adaptive `QueryTree` of the same query budget `q`. -/
def NonAdaptiveRule.toQueryTree {α β : Type*} {m' q : ℕ}
    (r : NonAdaptiveRule α β m' q) : QueryTree α β m' q :=
  let L := r.queries.sort (· ≤ ·)
  have hlen : L.length ≤ q := by
    rw [Finset.length_sort]
    exact r.card_le
  (buildTreeFromList L (fun f ↦ r.combine (fun j ↦ f j.1 ((Finset.mem_sort _).mpr j.2)))).weaken
    hlen

@[simp, grind =]
theorem NonAdaptiveRule.eval_toQueryTree {α β : Type*} {m' q : ℕ}
    (r : NonAdaptiveRule α β m' q) (y : Fin m' → α) :
    r.toQueryTree.eval y = r.eval y := by
  dsimp only [NonAdaptiveRule.toQueryTree]
  rw [QueryTree.eval_weaken, eval_buildTreeFromList]
  rfl

/-- A deterministic non-adaptive query rule on `Fin m'` reading *exactly* `q` coordinates. -/
structure ExactQueryRule (α β : Type*) (m' q : ℕ) where
  /-- Fixed subset of exactly `q` queried positions. -/
  queries : Finset (Fin m')
  /-- Exact cardinality `queries.card = q`. -/
  card_eq : queries.card = q
  /-- Output function applied to the restricted view on `queries`. -/
  combine : (queries → α) → β

/-- Evaluate an `ExactQueryRule` on `y : Fin m' → α`. -/
def ExactQueryRule.eval {α β : Type*} {m' q : ℕ} (r : ExactQueryRule α β m' q)
    (y : Fin m' → α) : β :=
  r.combine (fun j ↦ y j.1)

theorem ExactQueryRule.eval_def {α β : Type*} {m' q : ℕ} (r : ExactQueryRule α β m' q)
    (y : Fin m' → α) :
    r.eval y = r.combine (fun j ↦ y j.1) := by
  rfl

@[simp, grind =]
theorem ExactQueryRule.eval_mk {α β : Type*} {m' q : ℕ} (Q : Finset (Fin m')) (hQ : Q.card = q)
    (g : (Q → α) → β) (y : Fin m' → α) :
    (ExactQueryRule.mk Q hQ g).eval y = g (fun j ↦ y j.1) := by
  rfl

/-- Pad a `NonAdaptiveRule` reading at most `q` positions to an `ExactQueryRule` reading
exactly `q` positions whenever `q ≤ m'`, ignoring the extra positions in the combiner. -/
noncomputable def NonAdaptiveRule.toExactQueryRule {α β : Type*} {m' q : ℕ} (hqm : q ≤ m')
    (r : NonAdaptiveRule α β m' q) : ExactQueryRule α β m' q := by
  classical
  have hex : ∃ Q' : Finset (Fin m'), r.queries ⊆ Q' ∧ Q'.card = q :=
    Finset.exists_superset_card_eq r.card_le (by simpa using hqm)
  let Q' := Classical.choose hex
  have hQ' := Classical.choose_spec hex
  exact
    { queries := Q'
      card_eq := hQ'.2
      combine := fun v ↦ r.combine (fun j ↦ v ⟨j.1, hQ'.1 j.2⟩) }

@[simp]
theorem NonAdaptiveRule.eval_toExactQueryRule {α β : Type*} {m' q : ℕ} (hqm : q ≤ m')
    (r : NonAdaptiveRule α β m' q) (y : Fin m' → α) :
    (r.toExactQueryRule hqm).eval y = r.eval y := by
  rfl

/-! ### Probabilistic decoders, Insdel LDCs, and Insdel LCCs -/

/-- A probabilistic (possibly adaptive) `q`-query local decoder over input alphabet `α` with output
type `β` for `k` target coordinates. -/
abbrev AdaptiveDecoder (α β : Type*) (k q : ℕ) :=
  ∀ m' : ℕ, Fin k → PMF (QueryTree α β m' q)

/-- A probabilistic non-adaptive `q`-query local decoder over input alphabet `α` with output
type `β` for `k` target coordinates. -/
abbrev NonAdaptiveDecoder (α β : Type*) (k q : ℕ) :=
  ∀ m' : ℕ, Fin k → PMF (NonAdaptiveRule α β m' q)

/-- View a `NonAdaptiveDecoder` as an `AdaptiveDecoder`. -/
noncomputable def NonAdaptiveDecoder.toAdaptive {α β : Type*} {k q : ℕ}
    (Dec : NonAdaptiveDecoder α β k q) : AdaptiveDecoder α β k q :=
  fun m' i ↦ (Dec m' i).map NonAdaptiveRule.toQueryTree

/-- Probability (in `ℝ`) that a `PMF γ` places on the event `{z | f z = target}`. -/
noncomputable def pmfEventProb {γ β : Type*} (μ : PMF γ) (f : γ → β) (target : β) : ℝ := by
  classical
  exact ((μ.map (fun z ↦ decide (f z = target))) true).toReal

theorem pmfEventProb_eq_toReal_tsum {γ β : Type*} [DecidableEq β] (μ : PMF γ) (f : γ → β)
    (target : β) :
    pmfEventProb μ f target = (∑' z : γ, if f z = target then μ z else 0).toReal := by
  classical
  dsimp only [pmfEventProb]
  rw [PMF.map_apply]
  congr 1
  refine tsum_congr fun z ↦ ?_
  by_cases h : f z = target <;> simp [h]

theorem pmfEventProb_map {γ₁ γ₂ β : Type*} (μ : PMF γ₁) (g : γ₁ → γ₂) (f : γ₂ → β)
    (target : β) :
    pmfEventProb (μ.map g) f target = pmfEventProb μ (fun z ↦ f (g z)) target := by
  classical
  dsimp only [pmfEventProb]
  rw [PMF.map_comp]
  rfl

theorem pmf_bool_add_eq_one (p : PMF Bool) :
    (p false).toReal + (p true).toReal = 1 := by
  have hsum : ∑ b : Bool, p b = 1 := by
    rw [← p.tsum_coe, tsum_fintype]
  have h0 : p false ≠ ⊤ := p.apply_ne_top false
  have h1 : p true ≠ ⊤ := p.apply_ne_top true
  have hsum' : p false + p true = 1 := by
    simpa [Fintype.sum_bool, add_comm] using hsum
  rw [← ENNReal.toReal_add h0 h1, hsum', ENNReal.toReal_one]

theorem pmfEventProb_nonneg {γ β : Type*} (μ : PMF γ) (f : γ → β) (target : β) :
    0 ≤ pmfEventProb μ f target := by
  classical
  exact ENNReal.toReal_nonneg

theorem pmfEventProb_le_one {γ β : Type*} (μ : PMF γ) (f : γ → β) (target : β) :
    pmfEventProb μ f target ≤ 1 := by
  classical
  dsimp only [pmfEventProb]
  have h := pmf_bool_add_eq_one (μ.map (fun z ↦ decide (f z = target)))
  have h0 : 0 ≤ ((μ.map (fun z ↦ decide (f z = target))) false).toReal := ENNReal.toReal_nonneg
  linarith

theorem pmfEventProb_add_le_one_of_ne {γ β : Type*} (μ : PMF γ) (f : γ → β)
    {b₁ b₂ : β} (hne : b₁ ≠ b₂) :
    pmfEventProb μ f b₁ + pmfEventProb μ f b₂ ≤ 1 := by
  classical
  rw [pmfEventProb_eq_toReal_tsum, pmfEventProb_eq_toReal_tsum]
  let s₁ : ENNReal := ∑' z : γ, if f z = b₁ then μ z else 0
  let s₂ : ENNReal := ∑' z : γ, if f z = b₂ then μ z else 0
  have hle : s₁ + s₂ ≤ 1 := by
    dsimp only [s₁, s₂]
    rw [← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    calc
      (∑' z : γ, ((if f z = b₁ then μ z else 0) + (if f z = b₂ then μ z else 0)))
        ≤ ∑' z : γ, μ z := by
          refine tsum_le_tsum fun z ↦ ?_
          by_cases h1 : f z = b₁
          · simp [h1, hne]
          · by_cases h2 : f z = b₂
            · simp [h2, hne.symm]
            · simp [h1, h2]
      _ = 1 := μ.tsum_coe
  have hs₁ : s₁ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hle)
  have hs₂ : s₂ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hle)
  change s₁.toReal + s₂.toReal ≤ 1
  rw [← ENNReal.toReal_add hs₁ hs₂]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hle

theorem pmfEventProb_false_add_true {γ : Type*} (μ : PMF γ) (f : γ → Bool) :
    pmfEventProb μ f false + pmfEventProb μ f true = 1 := by
  rw [pmfEventProb_eq_toReal_tsum, pmfEventProb_eq_toReal_tsum]
  have hf : (∑' z : γ, if f z = false then μ z else 0) = (μ.map f) false := by
    rw [PMF.map_apply]
    refine tsum_congr fun z ↦ ?_
    cases f z <;> simp
  have ht : (∑' z : γ, if f z = true then μ z else 0) = (μ.map f) true := by
    rw [PMF.map_apply]
    refine tsum_congr fun z ↦ ?_
    cases f z <;> simp
  rw [hf, ht]
  exact pmf_bool_add_eq_one (μ.map f)

/-- Probability (in `ℝ`) that an adaptive decoder distribution `μ` outputs `target` on `y`. -/
noncomputable def treeDecProb {α β : Type*} {m' q : ℕ} (μ : PMF (QueryTree α β m' q))
    (y : Fin m' → α) (target : β) : ℝ :=
  pmfEventProb μ (fun t ↦ t.eval y) target

/-- Probability (in `ℝ`) that a non-adaptive decoder distribution `μ` outputs `target` on `y`. -/
noncomputable def nonAdaptiveDecProb {α β : Type*} {m' q : ℕ}
    (μ : PMF (NonAdaptiveRule α β m' q)) (y : Fin m' → α) (target : β) : ℝ :=
  pmfEventProb μ (fun r ↦ r.eval y) target

/-- Probability (in `ℝ`) that an exact-`q` decoder distribution `μ` outputs `target` on `y`. -/
noncomputable def exactDecProb {α β : Type*} {m' q : ℕ}
    (μ : PMF (ExactQueryRule α β m' q)) (y : Fin m' → α) (target : β) : ℝ :=
  pmfEventProb μ (fun r ↦ r.eval y) target

theorem treeDecProb_def {α β : Type*} {m' q : ℕ} (μ : PMF (QueryTree α β m' q))
    (y : Fin m' → α) (target : β) :
    treeDecProb μ y target = pmfEventProb μ (fun t ↦ t.eval y) target := by
  rfl

theorem nonAdaptiveDecProb_def {α β : Type*} {m' q : ℕ}
    (μ : PMF (NonAdaptiveRule α β m' q)) (y : Fin m' → α) (target : β) :
    nonAdaptiveDecProb μ y target = pmfEventProb μ (fun r ↦ r.eval y) target := by
  rfl

theorem exactDecProb_def {α β : Type*} {m' q : ℕ}
    (μ : PMF (ExactQueryRule α β m' q)) (y : Fin m' → α) (target : β) :
    exactDecProb μ y target = pmfEventProb μ (fun r ↦ r.eval y) target := by
  rfl

@[simp]
theorem treeDecProb_toAdaptive {α β : Type*} {k q m' : ℕ} (Dec : NonAdaptiveDecoder α β k q)
    (i : Fin k) (y : Fin m' → α) (target : β) :
    treeDecProb (Dec.toAdaptive m' i) y target = nonAdaptiveDecProb (Dec m' i) y target := by
  dsimp only [treeDecProb, nonAdaptiveDecProb, NonAdaptiveDecoder.toAdaptive]
  rw [pmfEventProb_map]
  simp only [NonAdaptiveRule.eval_toQueryTree]

@[simp]
theorem exactDecProb_map_toExactQueryRule {α β : Type*} {m' q : ℕ} (hqm : q ≤ m')
    (μ : PMF (NonAdaptiveRule α β m' q)) (y : Fin m' → α) (target : β) :
    exactDecProb (μ.map (NonAdaptiveRule.toExactQueryRule hqm)) y target =
      nonAdaptiveDecProb μ y target := by
  dsimp only [exactDecProb, nonAdaptiveDecProb]
  rw [pmfEventProb_map]
  simp only [NonAdaptiveRule.eval_toExactQueryRule]

theorem treeDecProb_nonneg {α β : Type*} {m' q : ℕ} (μ : PMF (QueryTree α β m' q))
    (y : Fin m' → α) (target : β) :
    0 ≤ treeDecProb μ y target :=
  pmfEventProb_nonneg μ _ target

theorem treeDecProb_le_one {α β : Type*} {m' q : ℕ} (μ : PMF (QueryTree α β m' q))
    (y : Fin m' → α) (target : β) :
    treeDecProb μ y target ≤ 1 :=
  pmfEventProb_le_one μ _ target

theorem nonAdaptiveDecProb_nonneg {α β : Type*} {m' q : ℕ}
    (μ : PMF (NonAdaptiveRule α β m' q)) (y : Fin m' → α) (target : β) :
    0 ≤ nonAdaptiveDecProb μ y target :=
  pmfEventProb_nonneg μ _ target

theorem nonAdaptiveDecProb_le_one {α β : Type*} {m' q : ℕ}
    (μ : PMF (NonAdaptiveRule α β m' q)) (y : Fin m' → α) (target : β) :
    nonAdaptiveDecProb μ y target ≤ 1 :=
  pmfEventProb_le_one μ _ target

/-- For any two distinct target values `b₁ ≠ b₂`, the probabilities that `μ` outputs `b₁` and `b₂`
on the same input word `y` sum to at most `1`. -/
theorem treeDecProb_add_le_one_of_ne {α β : Type*} {m' q : ℕ} (μ : PMF (QueryTree α β m' q))
    (y : Fin m' → α) {b₁ b₂ : β} (hne : b₁ ≠ b₂) :
    treeDecProb μ y b₁ + treeDecProb μ y b₂ ≤ 1 :=
  pmfEventProb_add_le_one_of_ne μ _ hne

theorem treeDecProb_false_add_true {α : Type*} {m' q : ℕ} (μ : PMF (QueryTree α Bool m' q))
    (y : Fin m' → α) :
    treeDecProb μ y false + treeDecProb μ y true = 1 :=
  pmfEventProb_false_add_true μ _

theorem nonAdaptiveDecProb_false_add_true {α : Type*} {m' q : ℕ}
    (μ : PMF (NonAdaptiveRule α Bool m' q)) (y : Fin m' → α) :
    nonAdaptiveDecProb μ y false + nonAdaptiveDecProb μ y true = 1 :=
  pmfEventProb_false_add_true μ _

/-- A code `C : (Fin n → Bool) → (Fin m → α)` is a `(q, δ, ε)`-locally decodable insdel code
(allowing adaptive queries) if there exists a randomized `q`-query decoder recovering every message
bit `x i` with probability at least `1/2 + ε` from any word `y` within insdel distance `2 δ m` of
`C x`. -/
def IsInsdelLDC (q : ℕ) (δ ε : ℝ) {n m : ℕ} {α : Type*} [DecidableEq α]
    (C : (Fin n → Bool) → (Fin m → α)) : Prop :=
  ∃ Dec : AdaptiveDecoder α Bool n q,
    ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → α),
      (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin n, treeDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε

/-- A code `C : (Fin n → Bool) → (Fin m → α)` is a non-adaptive `(q, δ, ε)`-locally decodable
insdel code if there exists a randomized non-adaptive `q`-query decoder recovering every message bit
`x i` with probability at least `1/2 + ε` from any word `y` within insdel distance `2 δ m` of
`C x`. -/
def IsNonAdaptiveInsdelLDC (q : ℕ) (δ ε : ℝ) {n m : ℕ} {α : Type*} [DecidableEq α]
    (C : (Fin n → Bool) → (Fin m → α)) : Prop :=
  ∃ Dec : NonAdaptiveDecoder α Bool n q,
    ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → α),
      (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin n, nonAdaptiveDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε

/-- General-alphabet `(q, δ, ε)`-locally decodable insdel code `C : (Fin n → F) → (Fin m → F)`
(used for systematic linear and affine codes over an arbitrary finite field `F`). -/
def IsFieldInsdelLDC (q : ℕ) (δ ε : ℝ) {n m : ℕ} {F : Type*} [DecidableEq F]
    (C : (Fin n → F) → (Fin m → F)) : Prop :=
  ∃ Dec : AdaptiveDecoder F F n q,
    ∀ (x : Fin n → F) {m' : ℕ} (y : Fin m' → F),
      (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin n, treeDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε

/-- Non-adaptive general-alphabet `(q, δ, ε)`-locally decodable insdel code
`C : (Fin n → F) → (Fin m → F)`. -/
def IsNonAdaptiveFieldInsdelLDC (q : ℕ) (δ ε : ℝ) {n m : ℕ} {F : Type*} [DecidableEq F]
    (C : (Fin n → F) → (Fin m → F)) : Prop :=
  ∃ Dec : NonAdaptiveDecoder F F n q,
    ∀ (x : Fin n → F) {m' : ℕ} (y : Fin m' → F),
      (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin n, nonAdaptiveDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε

theorem isInsdelLDC_def (q : ℕ) (δ ε : ℝ) {n m : ℕ} {α : Type*} [DecidableEq α]
    (C : (Fin n → Bool) → (Fin m → α)) :
    IsInsdelLDC q δ ε C ↔
      ∃ Dec : AdaptiveDecoder α Bool n q,
        ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → α),
          (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
          ∀ i : Fin n, treeDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε := by
  rfl

theorem isNonAdaptiveInsdelLDC_def (q : ℕ) (δ ε : ℝ) {n m : ℕ} {α : Type*} [DecidableEq α]
    (C : (Fin n → Bool) → (Fin m → α)) :
    IsNonAdaptiveInsdelLDC q δ ε C ↔
      ∃ Dec : NonAdaptiveDecoder α Bool n q,
        ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → α),
          (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
          ∀ i : Fin n, nonAdaptiveDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε := by
  rfl

/-- Every non-adaptive `(q, δ, ε)`-insdel LDC is in particular a `(q, δ, ε)`-insdel LDC. -/
theorem IsNonAdaptiveInsdelLDC.isInsdelLDC {q : ℕ} {δ ε : ℝ} {n m : ℕ} {α : Type*} [DecidableEq α]
    {C : (Fin n → Bool) → (Fin m → α)} (h : IsNonAdaptiveInsdelLDC q δ ε C) :
    IsInsdelLDC q δ ε C := by
  obtain ⟨Dec, hDec⟩ := h
  refine ⟨Dec.toAdaptive, fun x {m'} y hy i ↦ ?_⟩
  rw [treeDecProb_toAdaptive]
  exact hDec x y hy i

/-- Every `(q, δ, ε)`-insdel LDC with `0 ≤ δ` and `0 < ε` is injective on messages. -/
theorem IsInsdelLDC.injective {q : ℕ} {δ ε : ℝ} {n m : ℕ} {α : Type*} [DecidableEq α]
    {C : (Fin n → Bool) → (Fin m → α)} (hδ : 0 ≤ δ) (hε : 0 < ε) (hC : IsInsdelLDC q δ ε C) :
    Function.Injective C := by
  obtain ⟨Dec, hDec⟩ := hC
  intro x₁ x₂ hEq
  ext i
  by_contra hne
  have hd₁ : (insdelDist (List.ofFn (C x₁)) (List.ofFn (C x₁)) : ℝ) ≤ δ * (2 * (m : ℝ)) := by
    rw [insdelDist_self, Nat.cast_zero]
    positivity
  have hd₂ : (insdelDist (List.ofFn (C x₂)) (List.ofFn (C x₁)) : ℝ) ≤ δ * (2 * (m : ℝ)) := by
    rw [← hEq]
    exact hd₁
  have hp₁ := hDec x₁ (C x₁) hd₁ i
  have hp₂ := hDec x₂ (C x₁) hd₂ i
  have hsum := treeDecProb_add_le_one_of_ne (Dec m i) (C x₁) hne
  linarith

/-- For any binary `(q, δ, ε)`-insdel LDC with `0 ≤ δ` and `0 < ε`, the message length `n` is at
most the codeword length `m`. -/
theorem IsInsdelLDC.le_length {q : ℕ} {δ ε : ℝ} {n m : ℕ}
    {C : (Fin n → Bool) → (Fin m → Bool)} (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hC : IsInsdelLDC q δ ε C) :
    n ≤ m := by
  have hcard := Fintype.card_le_of_injective C (hC.injective hδ hε)
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

/-- Any `(q, δ, ε)`-insdel LDC with `1 ≤ n` and `0 < ε` necessarily has `δ < 1 / 2`: at
`δ ≥ 1 / 2`, the empty word of length `0` lies within insdel distance `m ≤ 2 δ m` of every
codeword simultaneously. -/
theorem IsInsdelLDC.delta_lt_half {q : ℕ} {δ ε : ℝ} {n m : ℕ} {α : Type*} [DecidableEq α]
    {C : (Fin n → Bool) → (Fin m → α)} (hn : 1 ≤ n) (hε : 0 < ε)
    (hC : IsInsdelLDC q δ ε C) :
    δ < 1 / 2 := by
  obtain ⟨Dec, hDec⟩ := hC
  by_contra hge
  have hδ : 1 / 2 ≤ δ := le_of_not_gt hge
  let i₀ : Fin n := ⟨0, hn⟩
  let y₀ : Fin 0 → α := Fin.elim0
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun _ ↦ true
  have hd (x : Fin n → Bool) :
      (insdelDist (List.ofFn (C x)) (List.ofFn y₀) : ℝ) ≤ δ * (2 * (m : ℝ)) := by
    have hnil : List.ofFn y₀ = ([] : List α) := List.ofFn_zero
    rw [hnil, insdelDist_nil_right, List.length_ofFn]
    nlinarith
  have hp₀ := hDec x₀ y₀ (hd x₀) i₀
  have hp₁ := hDec x₁ y₀ (hd x₁) i₀
  have hsum := treeDecProb_add_le_one_of_ne (Dec 0 i₀) y₀ (by decide : false ≠ true)
  dsimp only [x₀, x₁] at hp₀ hp₁
  linarith

/-- Any `(q, δ, ε)`-insdel LDC with `1 ≤ n` and `0 ≤ δ` satisfies `ε ≤ 1 / 2`. -/
theorem IsInsdelLDC.eps_le_half {q : ℕ} {δ ε : ℝ} {n m : ℕ} {α : Type*} [DecidableEq α]
    {C : (Fin n → Bool) → (Fin m → α)} (hn : 1 ≤ n) (hδ : 0 ≤ δ)
    (hC : IsInsdelLDC q δ ε C) :
    ε ≤ 1 / 2 := by
  obtain ⟨Dec, hDec⟩ := hC
  let x₀ : Fin n → Bool := fun _ ↦ false
  have hd : (insdelDist (List.ofFn (C x₀)) (List.ofFn (C x₀)) : ℝ) ≤ δ * (2 * (m : ℝ)) := by
    rw [insdelDist_self, Nat.cast_zero]
    positivity
  have hp := hDec x₀ (C x₀) hd ⟨0, hn⟩
  have hle := treeDecProb_le_one (Dec m ⟨0, hn⟩) (C x₀) (x₀ ⟨0, hn⟩)
  linarith

/-- A code `C : (Fin n → Bool) → (Fin m → α)` is a `(q, δ, ε)`-locally correctable insdel code
(allowing adaptive queries) if there exists a randomized `q`-query decoder recovering every
codeword symbol `C x i` (`i : Fin m`) with probability at least `1/2 + ε` whenever `y` is within
insdel distance `2 δ m` of `C x`. -/
def IsInsdelLCC (q : ℕ) (δ ε : ℝ) {n m : ℕ} {α : Type*} [DecidableEq α]
    (C : (Fin n → Bool) → (Fin m → α)) : Prop :=
  ∃ Dec : AdaptiveDecoder α α m q,
    ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → α),
      (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin m, treeDecProb (Dec m' i) y (C x i) ≥ 1 / 2 + ε

/-- Non-adaptive `(q, δ, ε)`-locally correctable insdel code `C : (Fin n → Bool) → (Fin m → α)`. -/
def IsNonAdaptiveInsdelLCC (q : ℕ) (δ ε : ℝ) {n m : ℕ} {α : Type*} [DecidableEq α]
    (C : (Fin n → Bool) → (Fin m → α)) : Prop :=
  ∃ Dec : NonAdaptiveDecoder α α m q,
    ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → α),
      (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin m, nonAdaptiveDecProb (Dec m' i) y (C x i) ≥ 1 / 2 + ε

/-- Subset-based `(q, δ, ε)`-locally correctable insdel code `S ⊆ (Fin m → α)`: every codeword
`c ∈ S` has each coordinate `c i` (`i : Fin m`) locally recoverable with probability at least
`1/2 + ε` from `≤ q` queries to any `y` within insdel distance `2 δ m` of `c`. -/
def IsSetInsdelLCC (q : ℕ) (δ ε : ℝ) {m : ℕ} {α : Type*} [DecidableEq α]
    (S : Set (Fin m → α)) : Prop :=
  ∃ Dec : AdaptiveDecoder α α m q,
    ∀ c ∈ S, ∀ {m' : ℕ} (y : Fin m' → α),
      (insdelDist (List.ofFn c) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin m, treeDecProb (Dec m' i) y (c i) ≥ 1 / 2 + ε

/-- Subset-based non-adaptive `(q, δ, ε)`-locally correctable insdel code `S ⊆ (Fin m → α)`. -/
def IsNonAdaptiveSetInsdelLCC (q : ℕ) (δ ε : ℝ) {m : ℕ} {α : Type*} [DecidableEq α]
    (S : Set (Fin m → α)) : Prop :=
  ∃ Dec : NonAdaptiveDecoder α α m q,
    ∀ c ∈ S, ∀ {m' : ℕ} (y : Fin m' → α),
      (insdelDist (List.ofFn c) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
      ∀ i : Fin m, nonAdaptiveDecProb (Dec m' i) y (c i) ≥ 1 / 2 + ε

theorem isInsdelLCC_def (q : ℕ) (δ ε : ℝ) {n m : ℕ} {α : Type*} [DecidableEq α]
    (C : (Fin n → Bool) → (Fin m → α)) :
    IsInsdelLCC q δ ε C ↔
      ∃ Dec : AdaptiveDecoder α α m q,
        ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → α),
          (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
          ∀ i : Fin m, treeDecProb (Dec m' i) y (C x i) ≥ 1 / 2 + ε := by
  rfl

theorem isNonAdaptiveInsdelLCC_def (q : ℕ) (δ ε : ℝ) {n m : ℕ} {α : Type*} [DecidableEq α]
    (C : (Fin n → Bool) → (Fin m → α)) :
    IsNonAdaptiveInsdelLCC q δ ε C ↔
      ∃ Dec : NonAdaptiveDecoder α α m q,
        ∀ (x : Fin n → Bool) {m' : ℕ} (y : Fin m' → α),
          (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
          ∀ i : Fin m, nonAdaptiveDecProb (Dec m' i) y (C x i) ≥ 1 / 2 + ε := by
  rfl

theorem isSetInsdelLCC_def (q : ℕ) (δ ε : ℝ) {m : ℕ} {α : Type*} [DecidableEq α]
    (S : Set (Fin m → α)) :
    IsSetInsdelLCC q δ ε S ↔
      ∃ Dec : AdaptiveDecoder α α m q,
        ∀ c ∈ S, ∀ {m' : ℕ} (y : Fin m' → α),
          (insdelDist (List.ofFn c) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
          ∀ i : Fin m, treeDecProb (Dec m' i) y (c i) ≥ 1 / 2 + ε := by
  rfl

theorem IsNonAdaptiveInsdelLCC.isInsdelLCC {q : ℕ} {δ ε : ℝ} {n m : ℕ} {α : Type*} [DecidableEq α]
    {C : (Fin n → Bool) → (Fin m → α)} (h : IsNonAdaptiveInsdelLCC q δ ε C) :
    IsInsdelLCC q δ ε C := by
  obtain ⟨Dec, hDec⟩ := h
  refine ⟨Dec.toAdaptive, fun x {m'} y hy i ↦ ?_⟩
  rw [treeDecProb_toAdaptive]
  exact hDec x y hy i

@[simp]
theorem isSetInsdelLCC_range_iff {q : ℕ} {δ ε : ℝ} {n m : ℕ} {α : Type*} [DecidableEq α]
    (C : (Fin n → Bool) → (Fin m → α)) :
    IsSetInsdelLCC q δ ε (Set.range C) ↔ IsInsdelLCC q δ ε C := by
  constructor
  · rintro ⟨Dec, hDec⟩
    exact ⟨Dec, fun x {m'} y hy i ↦ hDec (C x) ⟨x, rfl⟩ y hy i⟩
  · rintro ⟨Dec, hDec⟩
    refine ⟨Dec, ?_⟩
    rintro _ ⟨x, rfl⟩
    intro m' y hy i
    exact hDec x y hy i

@[simp]
theorem isNonAdaptiveSetInsdelLCC_range_iff {q : ℕ} {δ ε : ℝ} {n m : ℕ} {α : Type*} [DecidableEq α]
    (C : (Fin n → Bool) → (Fin m → α)) :
    IsNonAdaptiveSetInsdelLCC q δ ε (Set.range C) ↔ IsNonAdaptiveInsdelLCC q δ ε C := by
  constructor
  · rintro ⟨Dec, hDec⟩
    exact ⟨Dec, fun x {m'} y hy i ↦ hDec (C x) ⟨x, rfl⟩ y hy i⟩
  · rintro ⟨Dec, hDec⟩
    refine ⟨Dec, ?_⟩
    rintro _ ⟨x, rfl⟩
    intro m' y hy i
    exact hDec x y hy i

/-! ### Channels and channel decoding on average -/

/-- A channel on `m`-bit strings: a Markov kernel assigning to each input word
`s : Fin m → Bool` an output distribution `PMF (Fin m → Bool)`. -/
abbrev BoolChannel (m : ℕ) :=
  (Fin m → Bool) → PMF (Fin m → Bool)

/-- A binary code `C : (Fin n → Bool) → (Fin m → Bool)` is `(q, ε)`-locally decodable on
average for channel `Ch` (allowing adaptive `q`-query decoders) if for every `i : Fin n`,
averaging uniformly over `x ∈ {0, 1}^n` and over `y ~ Ch (C x)`, the decoder recovers `x i`
with probability at least `1/2 + ε`. -/
def IsChannelLDCOnAverage (q : ℕ) (ε : ℝ) {n m : ℕ} (Ch : BoolChannel m)
    (C : (Fin n → Bool) → (Fin m → Bool)) : Prop :=
  ∃ Dec : AdaptiveDecoder Bool Bool n q,
    ∀ i : Fin n,
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
          (Ch (C x) y).toReal * treeDecProb (Dec m i) y (x i) ≥ 1 / 2 + ε

/-- Non-adaptive `(q, ε)`-local decodability on average for channel `Ch`. -/
def IsNonAdaptiveChannelLDCOnAverage (q : ℕ) (ε : ℝ) {n m : ℕ} (Ch : BoolChannel m)
    (C : (Fin n → Bool) → (Fin m → Bool)) : Prop :=
  ∃ Dec : NonAdaptiveDecoder Bool Bool n q,
    ∀ i : Fin n,
      ((2 : ℝ) ^ n)⁻¹ *
        ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
          (Ch (C x) y).toReal * nonAdaptiveDecProb (Dec m i) y (x i) ≥ 1 / 2 + ε

theorem isChannelLDCOnAverage_def (q : ℕ) (ε : ℝ) {n m : ℕ} (Ch : BoolChannel m)
    (C : (Fin n → Bool) → (Fin m → Bool)) :
    IsChannelLDCOnAverage q ε Ch C ↔
      ∃ Dec : AdaptiveDecoder Bool Bool n q,
        ∀ i : Fin n,
          ((2 : ℝ) ^ n)⁻¹ *
            ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
              (Ch (C x) y).toReal * treeDecProb (Dec m i) y (x i) ≥ 1 / 2 + ε := by
  rfl

theorem isNonAdaptiveChannelLDCOnAverage_def (q : ℕ) (ε : ℝ) {n m : ℕ} (Ch : BoolChannel m)
    (C : (Fin n → Bool) → (Fin m → Bool)) :
    IsNonAdaptiveChannelLDCOnAverage q ε Ch C ↔
      ∃ Dec : NonAdaptiveDecoder Bool Bool n q,
        ∀ i : Fin n,
          ((2 : ℝ) ^ n)⁻¹ *
            ∑ x : Fin n → Bool, ∑ y : Fin m → Bool,
              (Ch (C x) y).toReal * nonAdaptiveDecProb (Dec m i) y (x i) ≥ 1 / 2 + ε := by
  rfl

theorem IsNonAdaptiveChannelLDCOnAverage.isChannelLDCOnAverage {q : ℕ} {ε : ℝ} {n m : ℕ}
    {Ch : BoolChannel m} {C : (Fin n → Bool) → (Fin m → Bool)}
    (h : IsNonAdaptiveChannelLDCOnAverage q ε Ch C) :
    IsChannelLDCOnAverage q ε Ch C := by
  obtain ⟨Dec, hDec⟩ := h
  refine ⟨Dec.toAdaptive, fun i ↦ ?_⟩
  simpa using hDec i

/-! ### Private-key Insdel LDCs -/

/-- A negligible-rate predicate: `μ : ℕ → ℝ` decays faster than every inverse polynomial. -/
def IsNegligible (μ : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → |μ n| ≤ ((n : ℝ) ^ c)⁻¹

/-- A private-key `q`-query coding scheme with shared secret randomness drawn from `keyDist`. -/
structure PrivKeyScheme (Key α : Type*) (n m q : ℕ) where
  /-- Distribution of the shared secret key `R`. -/
  keyDist : PMF Key
  /-- Keyed encoder `C(x; R)`. -/
  enc : Key → (Fin n → Bool) → (Fin m → α)
  /-- Keyed adaptive `q`-query decoder `Dec(y, m', i; R)`. -/
  dec : Key → AdaptiveDecoder α Bool n q

/-- A non-adaptive private-key `q`-query coding scheme with shared secret randomness. -/
structure NonAdaptivePrivKeyScheme (Key α : Type*) (n m q : ℕ) where
  /-- Distribution of the shared secret key `R`. -/
  keyDist : PMF Key
  /-- Keyed encoder `C(x; R)`. -/
  enc : Key → (Fin n → Bool) → (Fin m → α)
  /-- Keyed non-adaptive `q`-query decoder `Dec(y, m', i; R)`. -/
  dec : Key → NonAdaptiveDecoder α Bool n q

/-- View a `NonAdaptivePrivKeyScheme` as a `PrivKeyScheme`. -/
noncomputable def NonAdaptivePrivKeyScheme.toPrivKeyScheme {Key α : Type*} {n m q : ℕ}
    (S : NonAdaptivePrivKeyScheme Key α n m q) : PrivKeyScheme Key α n m q where
  keyDist := S.keyDist
  enc := S.enc
  dec R := (S.dec R).toAdaptive

@[simp]
theorem NonAdaptivePrivKeyScheme.toPrivKeyScheme_keyDist {Key α : Type*} {n m q : ℕ}
    (S : NonAdaptivePrivKeyScheme Key α n m q) :
    S.toPrivKeyScheme.keyDist = S.keyDist := by
  rfl

@[simp]
theorem NonAdaptivePrivKeyScheme.toPrivKeyScheme_enc {Key α : Type*} {n m q : ℕ}
    (S : NonAdaptivePrivKeyScheme Key α n m q) :
    S.toPrivKeyScheme.enc = S.enc := by
  rfl

@[simp]
theorem NonAdaptivePrivKeyScheme.toPrivKeyScheme_dec {Key α : Type*} {n m q : ℕ}
    (S : NonAdaptivePrivKeyScheme Key α n m q) (R : Key) :
    S.toPrivKeyScheme.dec R = (S.dec R).toAdaptive := by
  rfl

/-- An adversarial channel oblivious to the secret key `R`: takes `(x, C(x; R))` and outputs a
distribution over corrupted words `(m', y)` of arbitrary length `m'`. -/
abbrev PrivKeyAdversary (α : Type*) (n m : ℕ) :=
  (Fin n → Bool) → (Fin m → α) → PMF (Σ m' : ℕ, Fin m' → α)

/-- Event `FoolED` for fixed `(x, R)` and corrupted word `w = ⟨m', y⟩`: `y` is within insdel
distance `2 δ m` of `C(x; R)` and `ε`-fools `Dec(·; R)` on at least one message coordinate `i`. -/
def IsFoolingWord {Key α : Type*} [DecidableEq α] {n m q : ℕ} (S : PrivKeyScheme Key α n m q)
    (δ ε : ℝ) (x : Fin n → Bool) (R : Key) (w : Σ m' : ℕ, Fin m' → α) : Prop :=
  (insdelDist (List.ofFn (S.enc R x)) (List.ofFn w.2) : ℝ) ≤ δ * (2 * (m : ℝ)) ∧
    ∃ i : Fin n, treeDecProb (S.dec R w.1 i) w.2 (x i) < 1 / 2 + ε

theorem isFoolingWord_def {Key α : Type*} [DecidableEq α] {n m q : ℕ}
    (S : PrivKeyScheme Key α n m q) (δ ε : ℝ) (x : Fin n → Bool) (R : Key)
    (w : Σ m' : ℕ, Fin m' → α) :
    IsFoolingWord S δ ε x R w ↔
      (insdelDist (List.ofFn (S.enc R x)) (List.ofFn w.2) : ℝ) ≤ δ * (2 * (m : ℝ)) ∧
        ∃ i : Fin n, treeDecProb (S.dec R w.1 i) w.2 (x i) < 1 / 2 + ε := by
  rfl

/-- Probability (over secret key `R ~ S.keyDist` and channel randomness `w ~ A x (S.enc R x)`) of
the `FoolED(A, x, R)` event. -/
noncomputable def privKeyFoolProb {Key α : Type*} [DecidableEq α] {n m q : ℕ}
    (S : PrivKeyScheme Key α n m q) (δ ε : ℝ) (A : PrivKeyAdversary α n m)
    (x : Fin n → Bool) : ℝ := by
  classical
  exact (((S.keyDist.bind fun R ↦
    (A x (S.enc R x)).map fun w ↦ decide (IsFoolingWord S δ ε x R w))) true).toReal

theorem privKeyFoolProb_def {Key α : Type*} [DecidableEq α] {n m q : ℕ}
    (S : PrivKeyScheme Key α n m q) (δ ε : ℝ) (A : PrivKeyAdversary α n m)
    (x : Fin n → Bool) :
    privKeyFoolProb S δ ε A x = by
      classical
      exact (((S.keyDist.bind fun R ↦
        (A x (S.enc R x)).map fun w ↦ decide (IsFoolingWord S δ ε x R w))) true).toReal := by
  rfl

/-- Quantitative `(q, δ, ε)`-private-key insdel LDC security with fooling-probability bound `μ_err`:
for every key-oblivious channel `A` and message `x`, `privKeyFoolProb S δ ε A x ≤ μ_err`. -/
def IsPrivKeyInsdelLDCAtError {Key α : Type*} [DecidableEq α] {n m q : ℕ}
    (S : PrivKeyScheme Key α n m q) (δ ε μ_err : ℝ) : Prop :=
  ∀ (A : PrivKeyAdversary α n m) (x : Fin n → Bool), privKeyFoolProb S δ ε A x ≤ μ_err

/-- Quantitative non-adaptive `(q, δ, ε)`-private-key insdel LDC security with fooling bound
`μ_err`. -/
def IsNonAdaptivePrivKeyInsdelLDCAtError {Key α : Type*} [DecidableEq α] {n m q : ℕ}
    (S : NonAdaptivePrivKeyScheme Key α n m q) (δ ε μ_err : ℝ) : Prop :=
  IsPrivKeyInsdelLDCAtError S.toPrivKeyScheme δ ε μ_err

theorem isPrivKeyInsdelLDCAtError_def {Key α : Type*} [DecidableEq α] {n m q : ℕ}
    (S : PrivKeyScheme Key α n m q) (δ ε μ_err : ℝ) :
    IsPrivKeyInsdelLDCAtError S δ ε μ_err ↔
      ∀ (A : PrivKeyAdversary α n m) (x : Fin n → Bool), privKeyFoolProb S δ ε A x ≤ μ_err := by
  rfl

theorem isNonAdaptivePrivKeyInsdelLDCAtError_def {Key α : Type*} [DecidableEq α] {n m q : ℕ}
    (S : NonAdaptivePrivKeyScheme Key α n m q) (δ ε μ_err : ℝ) :
    IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err ↔
      IsPrivKeyInsdelLDCAtError S.toPrivKeyScheme δ ε μ_err := by
  rfl

/-! ### Linear and affine binary encodings over $\mathbb{F}_2$ -/

/-- Canonical equivalence between `Bool` (`false`, `true`, XOR `^^`) and `ZMod 2`
(`0`, `1`, `+`). -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := z.val == 1
  left_inv b := by cases b <;> decide
  right_inv z := by fin_cases z <;> rfl

@[simp, grind =]
theorem boolEquivZMod2_false : boolEquivZMod2 false = 0 := by rfl

@[simp, grind =]
theorem boolEquivZMod2_true : boolEquivZMod2 true = 1 := by rfl

theorem boolEquivZMod2_xor (a b : Bool) :
    boolEquivZMod2 (a ^^ b) = boolEquivZMod2 a + boolEquivZMod2 b := by
  cases a <;> cases b <;> decide

@[simp, grind =]
theorem boolEquivZMod2_symm_add (u v : ZMod 2) :
    boolEquivZMod2.symm (u + v) = (boolEquivZMod2.symm u ^^ boolEquivZMod2.symm v) := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Convert a Boolean vector `Fin k → Bool` to `Fin k → ZMod 2`. -/
def vecToZMod2 {k : ℕ} (x : Fin k → Bool) : Fin k → ZMod 2 :=
  fun i ↦ boolEquivZMod2 (x i)

/-- Convert a `ZMod 2` vector `Fin k → ZMod 2` to `Fin k → Bool`. -/
def vecOfZMod2 {k : ℕ} (z : Fin k → ZMod 2) : Fin k → Bool :=
  fun i ↦ boolEquivZMod2.symm (z i)

@[simp, grind =]
theorem vecToZMod2_apply {k : ℕ} (x : Fin k → Bool) (i : Fin k) :
    vecToZMod2 x i = boolEquivZMod2 (x i) := by
  rfl

@[simp, grind =]
theorem vecOfZMod2_apply {k : ℕ} (z : Fin k → ZMod 2) (i : Fin k) :
    vecOfZMod2 z i = boolEquivZMod2.symm (z i) := by
  rfl

@[simp]
theorem vecOfZMod2_vecToZMod2 {k : ℕ} (x : Fin k → Bool) :
    vecOfZMod2 (vecToZMod2 x) = x := by
  ext i; simp [vecOfZMod2, vecToZMod2]

@[simp]
theorem vecToZMod2_vecOfZMod2 {k : ℕ} (z : Fin k → ZMod 2) :
    vecToZMod2 (vecOfZMod2 z) = z := by
  ext i; simp [vecOfZMod2, vecToZMod2]

/-- A binary code `C : (Fin n → Bool) → (Fin m → Bool)` is a *linear* encoding if, under
`Bool ≃ ZMod 2`, it is given by a `ZMod 2`-linear map
`(Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)`. -/
def IsLinearEncoding {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) : Prop :=
  ∃ L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2),
    ∀ x : Fin n → Bool, vecToZMod2 (C x) = L (vecToZMod2 x)

/-- A binary code `C : (Fin n → Bool) → (Fin m → Bool)` is an *affine* encoding if, under
`Bool ≃ ZMod 2`, it is given by an affine map `x ↦ L x + b` over `ZMod 2`. -/
def IsAffineEncoding {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) : Prop :=
  ∃ (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (b : Fin m → ZMod 2),
    ∀ x : Fin n → Bool, vecToZMod2 (C x) = L (vecToZMod2 x) + b

theorem isLinearEncoding_def {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) :
    IsLinearEncoding C ↔
      ∃ L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2),
        ∀ x : Fin n → Bool, vecToZMod2 (C x) = L (vecToZMod2 x) := by
  rfl

theorem isAffineEncoding_def {n m : ℕ} (C : (Fin n → Bool) → (Fin m → Bool)) :
    IsAffineEncoding C ↔
      ∃ (L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) (b : Fin m → ZMod 2),
        ∀ x : Fin n → Bool, vecToZMod2 (C x) = L (vecToZMod2 x) + b := by
  rfl

/-- Every linear binary encoding is in particular an affine binary encoding. -/
theorem IsLinearEncoding.isAffineEncoding {n m : ℕ} {C : (Fin n → Bool) → (Fin m → Bool)}
    (h : IsLinearEncoding C) : IsAffineEncoding C := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, 0, fun x ↦ by simp [hL x]⟩

/-! ### Base-2 binary entropy and gap-tuple representation $\psi_{M, q}$ -/

/-- Base-$2$ binary Shannon entropy $\mathcal{H}(p) = -p \log_2 p - (1 - p) \log_2(1 - p)$,
defined via `Real.binEntropy p / Real.log 2`. -/
noncomputable def binEntropy2 (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

theorem binEntropy2_def (p : ℝ) :
    binEntropy2 p = Real.binEntropy p / Real.log 2 := by
  rfl

@[simp]
theorem binEntropy2_inv_two : binEntropy2 2⁻¹ = 1 := by
  rw [binEntropy2, Real.binEntropy_eq_log_two.mpr rfl,
    div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

theorem binEntropy2_half : binEntropy2 (1 / 2) = 1 := by
  simp

theorem binEntropy2_one_sub (p : ℝ) : binEntropy2 (1 - p) = binEntropy2 p := by
  rw [binEntropy2, Real.binEntropy_one_sub, ← binEntropy2]

/-- Gap-tuple representation `(k₀, d₁, …, d_{q-1})` of a `q`-element subset of `Fin M` with
0-indexed initial coordinate `k₀` and positive inter-element gaps `d j ≥ 1` satisfying
`k₀ + ∑ j, d j < M`. -/
@[ext]
structure GapTuple (M q : ℕ) where
  /-- Initial coordinate `k₀ < M`. -/
  start : ℕ
  /-- Positive consecutive index differences `d₁, …, d_{q-1}`. -/
  gaps : Fin (q - 1) → ℕ
  /-- Every gap is at least `1`. -/
  gaps_pos : ∀ j : Fin (q - 1), 1 ≤ gaps j
  /-- The largest index `start + ∑ j, gaps j` lies in `Fin M`. -/
  last_lt : start + ∑ j : Fin (q - 1), gaps j < M

instance instDecidableEqGapTuple {M q : ℕ} : DecidableEq (GapTuple M q) :=
  fun a b ↦
    if hs : a.start = b.start then
      if hg : a.gaps = b.gaps then
        isTrue (GapTuple.ext hs hg)
      else
        isFalse (fun h ↦ hg (congrArg GapTuple.gaps h))
    else
      isFalse (fun h ↦ hs (congrArg GapTuple.start h))

noncomputable instance instFintypeGapTuple (M q : ℕ) : Fintype (GapTuple M q) :=
  Fintype.ofInjective
    (fun T : GapTuple M q ↦
      (⟨T.start, lt_of_le_of_lt (Nat.le_add_right _ _) T.last_lt⟩,
       fun j : Fin (q - 1) ↦
         ⟨T.gaps j, lt_of_le_of_lt
           (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
             (Nat.le_add_left _ _))
           T.last_lt⟩) : GapTuple M q → Fin M × (Fin (q - 1) → Fin M))
    (fun a b h ↦ by
      have h1 := congrArg (fun p ↦ p.1.1) h
      have h2 : a.gaps = b.gaps := by
        ext j
        exact congrArg (fun p ↦ (p.2 j).1) h
      exact GapTuple.ext h1 h2)

/-- Partial-sum coordinate `k_r = start + ∑_{j < r} gaps j` of a `GapTuple M q` (`r : Fin q`). -/
def GapTuple.coord {M q : ℕ} (T : GapTuple M q) (r : Fin q) : Fin M :=
  ⟨T.start + ∑ j : Fin (q - 1), if j.1 < r.1 then T.gaps j else 0, by
    have hle : (∑ j : Fin (q - 1), if j.1 < r.1 then T.gaps j else 0) ≤
        ∑ j : Fin (q - 1), T.gaps j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> omega
    exact lt_of_le_of_lt (Nat.add_le_add_left hle T.start) T.last_lt⟩

theorem GapTuple.coord_def {M q : ℕ} (T : GapTuple M q) (r : Fin q) :
    (T.coord r).1 = T.start + ∑ j : Fin (q - 1), if j.1 < r.1 then T.gaps j else 0 := by
  rfl

theorem GapTuple.coord_strictMono {M q : ℕ} (T : GapTuple M q) :
    StrictMono T.coord := by
  intro r₁ r₂ hr
  rw [Fin.lt_def] at hr ⊢
  rw [GapTuple.coord_def, GapTuple.coord_def]
  have hr₁_lt : r₁.1 < q - 1 := by omega
  let j₀ : Fin (q - 1) := ⟨r₁.1, hr₁_lt⟩
  have hsub : (∑ j : Fin (q - 1), if j.1 < r₁.1 then T.gaps j else 0) + T.gaps j₀ ≤
      ∑ j : Fin (q - 1), if j.1 < r₂.1 then T.gaps j else 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin (q - 1) ↦ if j.1 < r₂.1 then T.gaps j else 0) (Finset.mem_univ j₀)
    have hj₀ : (if j₀.1 < r₂.1 then T.gaps j₀ else 0) = T.gaps j₀ := by
      split_ifs with h
      · rfl
      · exfalso; exact h hr
    have herase : (∑ j ∈ Finset.univ.erase j₀, if j.1 < r₁.1 then T.gaps j else 0) =
        ∑ j : Fin (q - 1), if j.1 < r₁.1 then T.gaps j else 0 := by
      have h0 : (if j₀.1 < r₁.1 then T.gaps j₀ else 0) = 0 := by
        split_ifs with h
        · exfalso; exact Nat.lt_irrefl _ h
        · rfl
      have hsp := Finset.add_sum_erase Finset.univ
        (fun j : Fin (q - 1) ↦ if j.1 < r₁.1 then T.gaps j else 0) (Finset.mem_univ j₀)
      omega
    have hle_er : (∑ j ∈ Finset.univ.erase j₀, if j.1 < r₁.1 then T.gaps j else 0) ≤
        ∑ j ∈ Finset.univ.erase j₀, if j.1 < r₂.1 then T.gaps j else 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (lt_trans h1 hr)
      · exact Nat.zero_le _
      · exact le_rfl
    omega
  have hpos := T.gaps_pos j₀
  omega

/-- Underlying `q`-element subset `ψ_{M, q}(T) ⊆ Fin M` of a `GapTuple M q`. -/
def GapTuple.toFinset {M q : ℕ} (T : GapTuple M q) : Finset (Fin M) :=
  Finset.univ.image T.coord

theorem GapTuple.mem_toFinset_iff {M q : ℕ} (T : GapTuple M q) (x : Fin M) :
    x ∈ T.toFinset ↔ ∃ r : Fin q, T.coord r = x := by
  simp [GapTuple.toFinset]

@[simp]
theorem GapTuple.card_toFinset {M q : ℕ} (T : GapTuple M q) :
    T.toFinset.card = q := by
  rw [GapTuple.toFinset, Finset.card_image_of_injective _ T.coord_strictMono.injective,
    Finset.card_univ, Fintype.card_fin]

private theorem sum_succ_sub_eq {M d : ℕ} (f : Fin (d + 1) ↪o Fin M) :
    (f ⟨0, Nat.succ_pos d⟩).1 + ∑ j : Fin d,
      ((f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).1 - (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1) =
      (f ⟨d, Nat.lt_succ_self d⟩).1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    let f' : Fin (d + 1) ↪o Fin M :=
      (Fin.castLEOrderEmb (Nat.le_succ (d + 1))).trans f
    have ih' := ih f'
    rw [Fin.sum_univ_castSucc]
    have hmono : (f ⟨d, by omega⟩).1 ≤ (f ⟨d + 1, by omega⟩).1 :=
      Fin.le_iff_val_le_val.mp (f.monotone (Fin.mk_le_mk.mpr (Nat.le_succ d)))
    have hsum_eq : (∑ i : Fin d, ((f ⟨(Fin.castSucc i).1 + 1, by omega⟩).1 -
        (f ⟨(Fin.castSucc i).1, by omega⟩).1)) =
        ∑ j : Fin d, ((f' ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).1 -
          (f' ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1) := rfl
    rw [hsum_eq]
    have hf0 : (f ⟨0, Nat.succ_pos (d + 1)⟩).1 = (f' ⟨0, Nat.succ_pos d⟩).1 := rfl
    have hfd : (f' ⟨d, Nat.lt_succ_self d⟩).1 = (f ⟨d, by omega⟩).1 := rfl
    have hlast1 : (f ⟨(Fin.last d).1 + 1, by omega⟩).1 = (f ⟨d + 1, by omega⟩).1 := rfl
    have hlast0 : (f ⟨(Fin.last d).1, by omega⟩).1 = (f ⟨d, by omega⟩).1 := rfl
    omega

/-- Inverse map of $\psi_{M, q}$ sending a `q`-element subset `Q ⊆ Fin M` (`1 ≤ q`) to its
`GapTuple M q`. -/
def GapTuple.ofFinset {M q : ℕ} (hq : 1 ≤ q) (Q : Finset (Fin M)) (hQ : Q.card = q) :
    GapTuple M q :=
  let e : Fin q ↪o Fin M := Q.orderEmbOfFin hQ
  { start := (e ⟨0, hq⟩).1
    gaps := fun j ↦ (e ⟨j.1 + 1, by omega⟩).1 - (e ⟨j.1, by omega⟩).1
    gaps_pos := fun j ↦ by
      have hlt : (e ⟨j.1, by omega⟩).1 < (e ⟨j.1 + 1, by omega⟩).1 :=
        Fin.lt_def.mp (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1)))
      omega
    last_lt := by
      obtain ⟨d, rfl⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
      have hsum := sum_succ_sub_eq e
      change (e ⟨0, hq⟩).1 + ∑ j : Fin d,
        ((e ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).1 - (e ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1) < M
      rw [hsum]
      exact (e ⟨d, Nat.lt_succ_self d⟩).2 }

theorem GapTuple.coord_ofFinset {M q : ℕ} (hq : 1 ≤ q) (Q : Finset (Fin M)) (hQ : Q.card = q)
    (r : Fin q) :
    (GapTuple.ofFinset hq Q hQ).coord r = Q.orderEmbOfFin hQ r := by
  ext
  rw [GapTuple.coord_def]
  dsimp only [GapTuple.ofFinset]
  obtain ⟨rv, hrv⟩ := r
  induction rv with
  | zero => simp
  | succ rv ih =>
    have hrv' : rv < q := Nat.lt_of_succ_lt hrv
    have ih' := ih hrv'
    dsimp only at ih' ⊢
    let e := Q.orderEmbOfFin hQ
    change (e ⟨0, hq⟩).1 + (∑ j : Fin (q - 1),
        if j.1 < rv then (e ⟨j.1 + 1, by omega⟩).1 - (e ⟨j.1, by omega⟩).1 else 0) =
      (e ⟨rv, hrv'⟩).1 at ih'
    change (e ⟨0, hq⟩).1 + (∑ j : Fin (q - 1),
        if j.1 < rv + 1 then (e ⟨j.1 + 1, by omega⟩).1 - (e ⟨j.1, by omega⟩).1 else 0) =
      (e ⟨rv + 1, hrv⟩).1
    let j₀ : Fin (q - 1) := ⟨rv, by omega⟩
    have hsum : (∑ j : Fin (q - 1),
        if j.1 < rv + 1 then (e ⟨j.1 + 1, by omega⟩).1 - (e ⟨j.1, by omega⟩).1 else 0) =
        (∑ j : Fin (q - 1),
          if j.1 < rv then (e ⟨j.1 + 1, by omega⟩).1 - (e ⟨j.1, by omega⟩).1 else 0) +
        ((e ⟨rv + 1, hrv⟩).1 - (e ⟨rv, hrv'⟩).1) := by
      have h1 := Finset.add_sum_erase Finset.univ
        (fun j : Fin (q - 1) ↦
          if j.1 < rv + 1 then (e ⟨j.1 + 1, by omega⟩).1 - (e ⟨j.1, by omega⟩).1 else 0)
        (Finset.mem_univ j₀)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun j : Fin (q - 1) ↦
          if j.1 < rv then (e ⟨j.1 + 1, by omega⟩).1 - (e ⟨j.1, by omega⟩).1 else 0)
        (Finset.mem_univ j₀)
      have heq_er : (∑ j ∈ Finset.univ.erase j₀,
          if j.1 < rv + 1 then (e ⟨j.1 + 1, by omega⟩).1 - (e ⟨j.1, by omega⟩).1 else 0) =
          ∑ j ∈ Finset.univ.erase j₀,
            if j.1 < rv then (e ⟨j.1 + 1, by omega⟩).1 - (e ⟨j.1, by omega⟩).1 else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j.1 ≠ rv := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        have hiff : j.1 < rv + 1 ↔ j.1 < rv := by omega
        simp [hiff]
      have hj1 : (if j₀.1 < rv + 1 then (e ⟨j₀.1 + 1, by omega⟩).1 - (e ⟨j₀.1, by omega⟩).1
          else 0) = (e ⟨rv + 1, hrv⟩).1 - (e ⟨rv, hrv'⟩).1 := by
        split_ifs with h
        · rfl
        · exfalso; exact h (Nat.lt_succ_self _)
      have hj0 : (if j₀.1 < rv then (e ⟨j₀.1 + 1, by omega⟩).1 - (e ⟨j₀.1, by omega⟩).1
          else 0) = 0 := by
        split_ifs with h
        · exfalso; exact Nat.lt_irrefl _ h
        · rfl
      omega
    have hmono : (e ⟨rv, hrv'⟩).1 ≤ (e ⟨rv + 1, hrv⟩).1 :=
      Fin.le_iff_val_le_val.mp (e.monotone (Fin.mk_le_mk.mpr (Nat.le_succ rv)))
    omega

/-- Bijection $\psi_{M, q}$ between `GapTuple M q` and `q`-element subsets
`{Q : Finset (Fin M) // Q.card = q}` when `1 ≤ q`. -/
def gapTupleEquivFinset {M q : ℕ} (hq : 1 ≤ q) :
    GapTuple M q ≃ {Q : Finset (Fin M) // Q.card = q} where
  toFun T := ⟨T.toFinset, T.card_toFinset⟩
  invFun Q := GapTuple.ofFinset hq Q.1 Q.2
  left_inv T := by
    have heq_fn : ∀ r : Fin q, T.toFinset.orderEmbOfFin T.card_toFinset r = T.coord r := by
      have hrange : Set.range (T.toFinset.orderEmbOfFin T.card_toFinset) =
          Set.range (OrderEmbedding.ofStrictMono T.coord T.coord_strictMono) := by
        rw [Finset.range_orderEmbOfFin]
        ext x
        simp [GapTuple.toFinset]
      have hemb := OrderEmbedding.eq_of_range_eq hrange
      exact fun r ↦ congrArg (fun g : Fin q ↪o Fin M ↦ g r) hemb
    ext
    · dsimp only [GapTuple.ofFinset]
      rw [heq_fn ⟨0, hq⟩, GapTuple.coord_def]
      simp
    · rename_i j
      dsimp only [GapTuple.ofFinset]
      rw [heq_fn ⟨j.1 + 1, by omega⟩, heq_fn ⟨j.1, by omega⟩,
        GapTuple.coord_def, GapTuple.coord_def]
      dsimp only
      have h1 := Finset.add_sum_erase Finset.univ
        (fun i : Fin (q - 1) ↦ if i.1 < j.1 + 1 then T.gaps i else 0) (Finset.mem_univ j)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun i : Fin (q - 1) ↦ if i.1 < j.1 then T.gaps i else 0) (Finset.mem_univ j)
      have heq_er : (∑ i ∈ Finset.univ.erase j, if i.1 < j.1 + 1 then T.gaps i else 0) =
          ∑ i ∈ Finset.univ.erase j, if i.1 < j.1 then T.gaps i else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hiff : i.1 < j.1 + 1 ↔ i.1 < j.1 := by omega
        simp [hiff]
      have hj1 : (if j.1 < j.1 + 1 then T.gaps j else 0) = T.gaps j := by
        split_ifs with h
        · rfl
        · exfalso; exact h (Nat.lt_succ_self _)
      have hj0 : (if j.1 < j.1 then T.gaps j else 0) = 0 := by
        split_ifs with h
        · exfalso; exact Nat.lt_irrefl _ h
        · rfl
      omega
  right_inv Q := by
    ext x
    rw [Subtype.coe_mk, GapTuple.mem_toFinset_iff]
    constructor
    · rintro ⟨r, rfl⟩
      rw [GapTuple.coord_ofFinset]
      exact Finset.orderEmbOfFin_mem Q.1 Q.2 r
    · intro hx
      have hmem : x ∈ Set.range (Q.1.orderEmbOfFin Q.2) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      rcases hmem with ⟨r, hr⟩
      exact ⟨r, (GapTuple.coord_ofFinset hq Q.1 Q.2 r).trans hr⟩

@[simp]
theorem gapTupleEquivFinset_apply {M q : ℕ} (hq : 1 ≤ q) (T : GapTuple M q) :
    ((gapTupleEquivFinset hq T) : Finset (Fin M)) = T.toFinset := by
  rfl

@[simp]
theorem gapTupleEquivFinset_symm_apply {M q : ℕ} (hq : 1 ≤ q)
    (Q : {Q : Finset (Fin M) // Q.card = q}) :
    (gapTupleEquivFinset hq).symm Q = GapTuple.ofFinset hq Q.1 Q.2 := by
  rfl

end Papers.arxiv_2111_01060
