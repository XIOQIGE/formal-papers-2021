module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Franceschino, David Pichardie,
   Jean-Pierre Talpin, "Verified Functional Programming of an Abstract Interpreter",
   arXiv:2107.09472, https://arxiv.org/abs/2107.09472, DOI:
   https://doi.org/10.1007/978-3-030-88806-0_6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09472.Language

/-!
# Abstract Domains, Specialized Domains, and Fixpoint Iterators

Formalizes Sections 4 and 6 and the generic fixpoint iterators of Sections 7 and 8 of
Lucas Franceschino, David Pichardie, and Jean-Pierre Talpin,
*Verified Functional Programming of an Abstract Interpreter* (`arXiv:2107.09472`,
`main.tex:509-711, 1101-1224, 1420-1444, 1557-1561`).

## Main definitions

* `Papers.arxiv_2107_09472.OrderMeasure`: Strictly monotone bounded natural-number measure
  for terminating fixpoint iteration (`measure`, `main.tex:1420-1422`).
* `Papers.arxiv_2107_09472.AbsLattice`: Under-specified weak lattice (`lattice`,
  `main.tex:577-581`).
* `Papers.arxiv_2107_09472.Adom`: Concretization-based abstract domain with widening and
  order measure (`adom`, `main.tex:620-627`).
* `Papers.arxiv_2107_09472.IsSoundBackwardOp`: Soundness specification for backward binary
  operators (`sound_backward_op`, `main.tex:1007-1011, 1125-1129`).
* `Papers.arxiv_2107_09472.NumAdom` and `MemAdom`: Numerical and memory abstract domain
  typeclasses (`num_adom`, `mem_adom`, `main.tex:1164-1171, 1218-1223`).
* `Papers.arxiv_2107_09472.prefixpoint` and `postfixpoint`: Terminating fixpoint iterators
  (`main.tex:1440-1444, 1557-1561`).

## Main results

* `Papers.arxiv_2107_09472.Adom.top_lemma`, `Adom.bot_lemma`, `Adom.meet_lemma`,
  `Adom.join_lemma`: Concretization laws (`main.tex:660-664, 703-709`).
* `Papers.arxiv_2107_09472.prefixpoint_rel`, `prefixpoint_fix`, `prefixpoint_le`:
  Soundness, fixpoint, and decreasingness of `prefixpoint` (`main.tex:1440-1444`).
* `Papers.arxiv_2107_09472.postfixpoint_fix`, `postfixpoint_le`:
  Fixpoint and increasingness of `postfixpoint` (`main.tex:1557-1561`).
-/

public section

namespace Papers.arxiv_2107_09472

universe u v

/-- Strictly monotone bounded measure ensuring finite chain lengths for fixpoint termination
(`measure`, `main.tex:1420-1422`). -/
@[ext]
structure OrderMeasure (α : Type u) [PartialOrder α] where
  /-- Natural-number rank assigned to each element. -/
  rank : α → ℕ
  /-- Strict upper bound on `rank`. -/
  maxRank : ℕ
  /-- Strict monotonicity of `rank` on distinct ordered elements. -/
  rank_strictMono : ∀ ⦃x y : α⦄, x ≤ y → x ≠ y → rank x < rank y
  /-- Every element has rank strictly below `maxRank`. -/
  rank_lt_max : ∀ x : α, rank x < maxRank

/-- Under-specified weak lattice typeclass (`lattice`, `main.tex:571-581`). -/
class AbsLattice (α : Type u) [PartialOrder α] where
  /-- Upper bound operator (`join`). -/
  join : α → α → α
  /-- Lower bound operator (`meet`). -/
  meet : α → α → α
  /-- Bottom element (`bottom`). -/
  bot : α
  /-- Top element (`top`). -/
  top : α
  /-- Left argument is below `join`. -/
  le_join_left : ∀ x y : α, x ≤ join x y
  /-- Right argument is below `join`. -/
  le_join_right : ∀ x y : α, y ≤ join x y
  /-- `meet` is below its left argument. -/
  meet_le_left : ∀ x y : α, meet x y ≤ x
  /-- `meet` is below its right argument. -/
  meet_le_right : ∀ x y : α, meet x y ≤ y
  /-- `bot` is below every element. -/
  bot_le : ∀ x : α, bot ≤ x
  /-- Every element is below `top`. -/
  le_top : ∀ x : α, x ≤ top

theorem AbsLattice.eq_bot_of_le_bot {α : Type u} [PartialOrder α] [AbsLattice α]
    {x : α} (hx : x ≤ AbsLattice.bot) : x = AbsLattice.bot :=
  le_antisymm hx (AbsLattice.bot_le x)

/-- Concretization-based abstract domain (`adom`, `main.tex:620-627`). -/
class Adom (α : Type u) (C : outParam (Type v)) [PartialOrder α] [AbsLattice α] where
  /-- Concretization map `γ : α → Set C`. -/
  gamma : α → Set C
  /-- Monotonicity of `gamma`. -/
  gamma_mono : ∀ ⦃x y : α⦄, x ≤ y → gamma x ⊆ gamma y
  /-- Widening operator (`widen`). -/
  widen : α → α → α
  /-- Left argument is below `widen`. -/
  le_widen_left : ∀ x y : α, x ≤ widen x y
  /-- Right argument is below `widen`. -/
  le_widen_right : ∀ x y : α, y ≤ widen x y
  /-- Termination measure for fixpoint iterations (`order_measure`). -/
  orderMeasure : OrderMeasure α
  /-- Soundness of `meet` wrt set intersection (`meet_law`). -/
  meet_law : ∀ x y : α, gamma x ∩ gamma y ⊆ gamma (AbsLattice.meet x y)
  /-- Empty concretization of `bot` (`bot_law`). -/
  bot_law : ∀ x : C, x ∉ gamma AbsLattice.bot
  /-- Universal concretization of `top` (`top_law`). -/
  top_law : ∀ x : C, x ∈ gamma AbsLattice.top

namespace Adom

variable {α : Type u} {C : Type v} [PartialOrder α] [AbsLattice α] [Adom α C]

/-- Every concrete value belongs to `gamma top` (`top_lemma`, `main.tex:703-705`). -/
theorem top_lemma (x : C) : x ∈ Adom.gamma (AbsLattice.top : α) :=
  Adom.top_law x

/-- No concrete value belongs to `gamma bot` (`bot_lemma`, `main.tex:703`). -/
theorem bot_lemma (x : C) : x ∉ Adom.gamma (AbsLattice.bot : α) :=
  Adom.bot_law x

/-- Concretization of `bot` is empty. -/
@[simp]
theorem gamma_bot : Adom.gamma (AbsLattice.bot : α) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr Adom.bot_law

/-- Concretization of `top` is `Set.univ`. -/
@[simp]
theorem gamma_top : Adom.gamma (AbsLattice.top : α) = Set.univ :=
  Set.eq_univ_iff_forall.mpr Adom.top_law

/-- Intersection of concretizations is contained in the concretization of `meet`
(`meet_lemma`, `main.tex:662-664, 703`). -/
theorem meet_lemma (x y : α) :
    Adom.gamma (C := C) x ∩ Adom.gamma y ⊆ Adom.gamma (AbsLattice.meet x y) :=
  Adom.meet_law x y

/-- Union of concretizations is contained in the concretization of `join`
(`join_lemma`, `main.tex:660-661, 706-709`). -/
theorem join_lemma (x y : α) :
    Adom.gamma (C := C) x ∪ Adom.gamma y ⊆ Adom.gamma (AbsLattice.join x y) :=
  Set.union_subset
    (Adom.gamma_mono (AbsLattice.le_join_left x y))
    (Adom.gamma_mono (AbsLattice.le_join_right x y))

/-- Union of concretizations is contained in the concretization of `widen`. -/
theorem widen_lemma (x y : α) :
    Adom.gamma (C := C) x ∪ Adom.gamma y ⊆ Adom.gamma (Adom.widen x y) :=
  Set.union_subset
    (Adom.gamma_mono (Adom.le_widen_left x y))
    (Adom.gamma_mono (Adom.le_widen_right x y))

/-- Any element `≤ bot` has empty concretization. -/
theorem not_mem_gamma_of_le_bot {x : α} {c : C} (hx : x ≤ AbsLattice.bot) :
    c ∉ Adom.gamma x :=
  fun hc ↦ Adom.bot_law c (Adom.gamma_mono hx hc)

end Adom

/-- Soundness predicate for a backward binary abstract operator (`sound_backward_op`,
`main.tex:1007-1011, 1125-1129`). -/
def IsSoundBackwardOp {α : Type u} {C : Type v} [PartialOrder α] [AbsLattice α] [Adom α C]
    (op : C → C → C) (bop : α → α → α → α × α) : Prop :=
  ∀ (xAbs yAbs rAbs : α) (x y : C),
    x ∈ Adom.gamma xAbs → y ∈ Adom.gamma yAbs → op x y ∈ Adom.gamma rAbs →
    x ∈ Adom.gamma (bop xAbs yAbs rAbs).1 ∧ y ∈ Adom.gamma (bop xAbs yAbs rAbs).2

theorem isSoundBackwardOp_iff {α : Type u} {C : Type v} [PartialOrder α] [AbsLattice α]
    [Adom α C] {op : C → C → C} {bop : α → α → α → α × α} :
    IsSoundBackwardOp op bop ↔
      ∀ (xAbs yAbs rAbs : α) (x y : C),
        x ∈ Adom.gamma xAbs → y ∈ Adom.gamma yAbs → op x y ∈ Adom.gamma rAbs →
        x ∈ Adom.gamma (bop xAbs yAbs rAbs).1 ∧ y ∈ Adom.gamma (bop xAbs yAbs rAbs).2 := by
  rfl

/-- Specialized numerical abstract domain concretizing to `IntM M` (`num_adom`,
`main.tex:1164-1171`). -/
class NumAdom (M : ℕ) [NeZero M] (α : Type u) [PartialOrder α] [AbsLattice α]
    [Adom α (IntM M)] where
  /-- Computable membership test for `gamma` (`cgamma`). -/
  cgamma : α → IntM M → Bool
  /-- Soundness and completeness of `cgamma`. -/
  cgamma_iff : ∀ (xAbs : α) (x : IntM M), cgamma xAbs x = true ↔ x ∈ Adom.gamma xAbs
  /-- Forward abstract binary operator (`abstract_binop`). -/
  abstractBinOp : BinOp → α → α → α
  /-- Soundness of `abstractBinOp`. -/
  abstractBinOp_sound :
    ∀ (op : BinOp) (i j : α),
      liftOp op (Adom.gamma i) (Adom.gamma j) ⊆ Adom.gamma (abstractBinOp op i j)
  /-- Backward abstract binary operator (`backward_abstract_binop`). -/
  backwardAbstractBinOp : BinOp → α → α → α → α × α
  /-- Soundness of `backwardAbstractBinOp`. -/
  backwardAbstractBinOp_sound :
    ∀ op : BinOp, IsSoundBackwardOp (concreteBinOp (M := M) op) (backwardAbstractBinOp op)
  /-- Abstraction of strictly positive machine integers (`gt0`). -/
  gt0 : α
  /-- Soundness of `gt0`. -/
  gt0_sound : ∀ x : IntM M, 0 < x → x ∈ Adom.gamma gt0
  /-- Abstraction of strictly negative machine integers (`lt0`). -/
  lt0 : α
  /-- Soundness of `lt0`. -/
  lt0_sound : ∀ x : IntM M, x < 0 → x ∈ Adom.gamma lt0
  /-- Abstraction of a single machine integer (`beta`). -/
  beta : IntM M → α
  /-- Soundness of `beta`. -/
  beta_sound : ∀ x : IntM M, x ∈ Adom.gamma (beta x)

/-- Specialized memory abstract domain concretizing to `Mem (IntM M)` (`mem_adom`,
`main.tex:1218-1223`). -/
class MemAdom (M : ℕ) [NeZero M] (μ : Type u) [PartialOrder μ] [AbsLattice μ]
    [Adom μ (Mem (IntM M))] where
  /-- Abstract transfer function for `Assume` (`assume_`). -/
  assumeOp : μ → Expr M → μ
  /-- Soundness of `assumeOp`. -/
  assumeOp_sound :
    ∀ (mAbs : μ) (e : Expr M) (m0 : Mem (IntM M)),
      m0 ∈ Adom.gamma mAbs → osemStmt (.assume e) m0 ⊆ Adom.gamma (assumeOp mAbs e)
  /-- Abstract transfer function for `Assign` (`assign`). -/
  assignOp : μ → VarName → Expr M → μ
  /-- Soundness of `assignOp`. -/
  assignOp_sound :
    ∀ (mAbs : μ) (v : VarName) (e : Expr M) (m0 : Mem (IntM M)),
      m0 ∈ Adom.gamma mAbs → osemStmt (.assign v e) m0 ⊆ Adom.gamma (assignOp mAbs v e)

/-- Terminating pre-fixpoint iteration for a decreasing endomorphism (`prefixpoint`,
`main.tex:1440-1444`). -/
def prefixpoint {α : Type u} [PartialOrder α] [DecidableLE α]
    (m : OrderMeasure α) (f : α → α) (hf : ∀ e, f e ≤ e) (x : α) : α :=
  if x ≤ f x then x else prefixpoint m f hf (f x)
termination_by m.rank x
decreasing_by
  exact m.rank_strictMono (hf x) (fun heq ↦ ‹¬ x ≤ f x› (by rw [heq]))

/-- Unfolding equation for `prefixpoint`. -/
theorem prefixpoint_eq {α : Type u} [PartialOrder α] [DecidableLE α]
    (m : OrderMeasure α) (f : α → α) (hf : ∀ e, f e ≤ e) (x : α) :
    prefixpoint m f hf x = if x ≤ f x then x else prefixpoint m f hf (f x) := by
  conv_lhs => unfold prefixpoint

/-- `prefixpoint` returns an element below its starting value (`main.tex:1442`). -/
theorem prefixpoint_le {α : Type u} [PartialOrder α] [DecidableLE α]
    (m : OrderMeasure α) (f : α → α) (hf : ∀ e, f e ≤ e) (x : α) :
    prefixpoint m f hf x ≤ x := by
  induction hn : m.rank x using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    rw [prefixpoint_eq]
    split_ifs with h
    · exact le_rfl
    · have hlt : m.rank (f x) < k :=
        hn ▸ m.rank_strictMono (hf x) (fun heq ↦ h (by rw [heq]))
      exact (ih (m.rank (f x)) hlt (f x) rfl).trans (hf x)

/-- `prefixpoint` returns a fixpoint of `f` (`main.tex:1442`). -/
theorem prefixpoint_fix {α : Type u} [PartialOrder α] [DecidableLE α]
    (m : OrderMeasure α) (f : α → α) (hf : ∀ e, f e ≤ e) (x : α) :
    f (prefixpoint m f hf x) = prefixpoint m f hf x := by
  induction hn : m.rank x using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    rw [prefixpoint_eq]
    split_ifs with h
    · exact le_antisymm (hf x) h
    · have hlt : m.rank (f x) < k :=
        hn ▸ m.rank_strictMono (hf x) (fun heq ↦ h (by rw [heq]))
      exact ih (m.rank (f x)) hlt (f x) rfl

/-- `prefixpoint` preserves any transitive invariant `r` satisfied by every step `(e, f e)`
(`main.tex:1440-1444`). -/
theorem prefixpoint_rel {α : Type u} [PartialOrder α] [DecidableLE α]
    (m : OrderMeasure α) (r : α → α → Prop)
    (htrans : ∀ ⦃a b c : α⦄, r a b → r b c → r a c)
    (f : α → α) (hf : ∀ e, f e ≤ e) (hr : ∀ e, r e (f e)) (x : α) :
    r x (prefixpoint m f hf x) := by
  induction hn : m.rank x using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    rw [prefixpoint_eq]
    split_ifs with h
    · have hfx : f x = x := le_antisymm (hf x) h
      have hrx := hr x
      rwa [hfx] at hrx
    · have hlt : m.rank (f x) < k :=
        hn ▸ m.rank_strictMono (hf x) (fun heq ↦ h (by rw [heq]))
      exact htrans (hr x) (ih (m.rank (f x)) hlt (f x) rfl)

/-- Terminating post-fixpoint iteration for an increasing endomorphism (`postfixpoint`,
`main.tex:1557-1561`). -/
def postfixpoint {α : Type u} [PartialOrder α] [DecidableLE α]
    (m : OrderMeasure α) (f : α → α) (hf : ∀ e, e ≤ f e) (x : α) : α :=
  if f x ≤ x then x else postfixpoint m f hf (f x)
termination_by m.maxRank - m.rank x
decreasing_by
  have hlt : m.rank x < m.rank (f x) :=
    m.rank_strictMono (hf x) (fun heq ↦ ‹¬ f x ≤ x› (by rw [← heq]))
  have hmax : m.rank (f x) < m.maxRank := m.rank_lt_max (f x)
  omega

/-- Unfolding equation for `postfixpoint`. -/
theorem postfixpoint_eq {α : Type u} [PartialOrder α] [DecidableLE α]
    (m : OrderMeasure α) (f : α → α) (hf : ∀ e, e ≤ f e) (x : α) :
    postfixpoint m f hf x = if f x ≤ x then x else postfixpoint m f hf (f x) := by
  conv_lhs => unfold postfixpoint

/-- `postfixpoint` returns an element above its starting value (`main.tex:1559`). -/
theorem postfixpoint_le {α : Type u} [PartialOrder α] [DecidableLE α]
    (m : OrderMeasure α) (f : α → α) (hf : ∀ e, e ≤ f e) (x : α) :
    x ≤ postfixpoint m f hf x := by
  induction hn : m.maxRank - m.rank x using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    rw [postfixpoint_eq]
    split_ifs with h
    · exact le_rfl
    · have hlt : m.rank x < m.rank (f x) :=
        m.rank_strictMono (hf x) (fun heq ↦ h (by rw [← heq]))
      have hmax : m.rank (f x) < m.maxRank := m.rank_lt_max (f x)
      have hdec : m.maxRank - m.rank (f x) < k := by omega
      exact (hf x).trans (ih (m.maxRank - m.rank (f x)) hdec (f x) rfl)

/-- `postfixpoint` returns a fixpoint of `f` (`main.tex:1559`). -/
theorem postfixpoint_fix {α : Type u} [PartialOrder α] [DecidableLE α]
    (m : OrderMeasure α) (f : α → α) (hf : ∀ e, e ≤ f e) (x : α) :
    f (postfixpoint m f hf x) = postfixpoint m f hf x := by
  induction hn : m.maxRank - m.rank x using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    rw [postfixpoint_eq]
    split_ifs with h
    · exact le_antisymm h (hf x)
    · have hlt : m.rank x < m.rank (f x) :=
        m.rank_strictMono (hf x) (fun heq ↦ h (by rw [← heq]))
      have hmax : m.rank (f x) < m.maxRank := m.rank_lt_max (f x)
      have hdec : m.maxRank - m.rank (f x) < k := by omega
      exact ih (m.maxRank - m.rank (f x)) hdec (f x) rfl

end Papers.arxiv_2107_09472
