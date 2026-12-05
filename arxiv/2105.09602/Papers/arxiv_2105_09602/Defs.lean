module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyong Hu, Vijay K. Garg,
   "Characterization of Super-stable Matchings", arXiv:2105.09602,
   https://arxiv.org/abs/2105.09602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.PEquiv
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.RelClasses

/-!
# Core Definitions for Super-Stable and Strongly Stable Matchings

This module defines the bipartite matching instances with incomplete preference lists and ties
(`SMTIInstance`) and with partial order preference lists (`SMPOInstance`), together with partial
matchings (`A ≃. B`), super-stability, strong stability, the man-dominance preorder, optimality
notions, and basic swap duality, following Section 1 and Section 2 of
Changyong Hu and Vijay K. Garg, *Characterization of Super-stable Matchings* (`arXiv:2105.09602`).

## Main definitions

* `Papers.arxiv_2105_09602.SMTIInstance`: bipartite graph with incomplete preference lists and
  ties represented by integer ranks (smaller rank means strictly more preferred).
* `Papers.arxiv_2105_09602.SMPOInstance`: bipartite graph with incomplete partial-order
  preference lists.
* `Papers.arxiv_2105_09602.SMTIInstance.IsValidMatching`,
  `Papers.arxiv_2105_09602.SMTIInstance.IsSuperBlocking`,
  `Papers.arxiv_2105_09602.SMTIInstance.IsSuperStable`,
  `Papers.arxiv_2105_09602.SMTIInstance.IsStrongBlocking`,
  `Papers.arxiv_2105_09602.SMTIInstance.IsStronglyStable`.
* `Papers.arxiv_2105_09602.SMTIInstance.Dominates`,
  `Papers.arxiv_2105_09602.SMTIInstance.StrictDominates`,
  `Papers.arxiv_2105_09602.SMTIInstance.IsStrictSuccessor`,
  `Papers.arxiv_2105_09602.SMTIInstance.IsManOptimal`,
  `Papers.arxiv_2105_09602.SMTIInstance.IsWomanOptimal`.
* `Papers.arxiv_2105_09602.SMTIInstance.swap`: dual instance swapping men and women.

## Main results

* `Papers.arxiv_2105_09602.SMTIInstance.isSuperStable_swap_iff`: swap duality for
  super-stability.
* `Papers.arxiv_2105_09602.SMTIInstance.isStronglyStable_swap_iff`: swap duality for strong
  stability.
* `Papers.arxiv_2105_09602.SMTIInstance.isSuperStable_toSMPO_iff`: compatibility between tie
  instances and partial-order instances.
-/

public section

namespace Papers.arxiv_2105_09602

/-- An instance of the stable matching problem with incomplete lists and ties (SMTI) on bipartite
vertex sets `A` (men) and `B` (women). The relation `adj m w` records edges `(m, w) ∈ E`. Lower
`manRank m w` (resp. `womanRank w m`) denotes strictly higher preference; equal ranks denote a
tie. -/
@[ext]
structure SMTIInstance (A B : Type*) where
  /-- Adjacency relation `E ⊆ A × B` of acceptable pairs. -/
  adj : A → B → Prop
  /-- Decidability of adjacency. -/
  decAdj : DecidableRel adj := by infer_instance
  /-- Preference rank of woman `w` on man `m`'s list (smaller is better; equal is tied). -/
  manRank : A → B → ℕ
  /-- Preference rank of man `m` on woman `w`'s list (smaller is better; equal is tied). -/
  womanRank : B → A → ℕ

attribute [instance] SMTIInstance.decAdj

/-- An instance of the super-stable matching problem with incomplete partial-order preference
lists on bipartite vertex sets `A` and `B`. Here `manLt m w₁ w₂` means man `m` strictly prefers
`w₁` to `w₂` (`w₁ >_m w₂`), and `womanLt w m₁ m₂` means woman `w` strictly prefers `m₁` to `m₂`
(`m₁ >_w m₂`). -/
@[ext]
structure SMPOInstance (A B : Type*) where
  /-- Adjacency relation `E ⊆ A × B` of acceptable pairs. -/
  adj : A → B → Prop
  /-- Strict preference order of each man `m` (`manLt m w₁ w₂` means `w₁ >_m w₂`). -/
  manLt : A → B → B → Prop
  /-- Strict preference order of each woman `w` (`womanLt w m₁ m₂` means `m₁ >_w m₂`). -/
  womanLt : B → A → A → Prop
  /-- Each man's strict preference is a strict partial order. -/
  manLt_strict : ∀ m, IsStrictOrder B (manLt m)
  /-- Each woman's strict preference is a strict partial order. -/
  womanLt_strict : ∀ w, IsStrictOrder A (womanLt w)

namespace SMTIInstance

variable {A B : Type*} (I : SMTIInstance A B)

/-- Man `m` strictly prefers `w₁` to `w₂` (`w₁ ≻_m w₂`). -/
@[expose] def ManPref (m : A) (w₁ w₂ : B) : Prop :=
  I.manRank m w₁ < I.manRank m w₂

/-- Man `m` is indifferent between `w₁` and `w₂` (`w₁ =_m w₂`). -/
@[expose] def ManIndiff (m : A) (w₁ w₂ : B) : Prop :=
  I.manRank m w₁ = I.manRank m w₂

/-- Man `m` weakly prefers `w₁` to `w₂` (`w₁ ⪰_m w₂`). -/
@[expose] def ManWeakPref (m : A) (w₁ w₂ : B) : Prop :=
  I.manRank m w₁ ≤ I.manRank m w₂

/-- Woman `w` strictly prefers `m₁` to `m₂` (`m₁ ≻_w m₂`). -/
@[expose] def WomanPref (w : B) (m₁ m₂ : A) : Prop :=
  I.womanRank w m₁ < I.womanRank w m₂

/-- Woman `w` is indifferent between `m₁` and `m₂` (`m₁ =_w m₂`). -/
@[expose] def WomanIndiff (w : B) (m₁ m₂ : A) : Prop :=
  I.womanRank w m₁ = I.womanRank w m₂

/-- Woman `w` weakly prefers `m₁` to `m₂` (`m₁ ⪰_w m₂`). -/
@[expose] def WomanWeakPref (w : B) (m₁ m₂ : A) : Prop :=
  I.womanRank w m₁ ≤ I.womanRank w m₂

/-- Man `m` weakly prefers woman `w` to his outcome `o : Option B` (always true if unmatched). -/
@[expose] def ManWeakPrefOpt (m : A) (w : B) (o : Option B) : Prop :=
  match o with
  | none => True
  | some w' => I.ManWeakPref m w w'

/-- Man `m` strictly prefers woman `w` to his outcome `o : Option B` (always true if unmatched). -/
@[expose] def ManPrefOpt (m : A) (w : B) (o : Option B) : Prop :=
  match o with
  | none => True
  | some w' => I.ManPref m w w'

/-- Woman `w` weakly prefers man `m` to her outcome `o : Option A` (always true if unmatched). -/
@[expose] def WomanWeakPrefOpt (w : B) (m : A) (o : Option A) : Prop :=
  match o with
  | none => True
  | some m' => I.WomanWeakPref w m m'

/-- Woman `w` strictly prefers man `m` to her outcome `o : Option A` (always true if unmatched). -/
@[expose] def WomanPrefOpt (w : B) (m : A) (o : Option A) : Prop :=
  match o with
  | none => True
  | some m' => I.WomanPref w m m'

/-- Man `m` weakly prefers outcome `o₁` to outcome `o₂` (every partner beats being unmatched). -/
@[expose] def ManOptWeakPref (m : A) (o₁ o₂ : Option B) : Prop :=
  match o₁, o₂ with
  | _, none => True
  | none, some _ => False
  | some w₁, some w₂ => I.ManWeakPref m w₁ w₂

/-- Man `m` strictly prefers outcome `o₁` to outcome `o₂`. -/
@[expose] def ManOptPref (m : A) (o₁ o₂ : Option B) : Prop :=
  match o₁, o₂ with
  | none, _ => False
  | some _, none => True
  | some w₁, some w₂ => I.ManPref m w₁ w₂

/-- Woman `w` weakly prefers outcome `o₁` to outcome `o₂`. -/
@[expose] def WomanOptWeakPref (w : B) (o₁ o₂ : Option A) : Prop :=
  match o₁, o₂ with
  | _, none => True
  | none, some _ => False
  | some m₁, some m₂ => I.WomanWeakPref w m₁ m₂

/-- Woman `w` strictly prefers outcome `o₁` to outcome `o₂`. -/
@[expose] def WomanOptPref (w : B) (o₁ o₂ : Option A) : Prop :=
  match o₁, o₂ with
  | none, _ => False
  | some _, none => True
  | some m₁, some m₂ => I.WomanPref w m₁ m₂

/-- Characterization of strict man preference via `manRank`. -/
theorem manPref_iff (m : A) (w₁ w₂ : B) :
    I.ManPref m w₁ w₂ ↔ I.manRank m w₁ < I.manRank m w₂ := Iff.rfl

/-- Characterization of man indifference via `manRank`. -/
theorem manIndiff_iff (m : A) (w₁ w₂ : B) :
    I.ManIndiff m w₁ w₂ ↔ I.manRank m w₁ = I.manRank m w₂ := Iff.rfl

/-- Characterization of weak man preference via `manRank`. -/
theorem manWeakPref_iff (m : A) (w₁ w₂ : B) :
    I.ManWeakPref m w₁ w₂ ↔ I.manRank m w₁ ≤ I.manRank m w₂ := Iff.rfl

/-- Characterization of strict woman preference via `womanRank`. -/
theorem womanPref_iff (w : B) (m₁ m₂ : A) :
    I.WomanPref w m₁ m₂ ↔ I.womanRank w m₁ < I.womanRank w m₂ := Iff.rfl

/-- Characterization of woman indifference via `womanRank`. -/
theorem womanIndiff_iff (w : B) (m₁ m₂ : A) :
    I.WomanIndiff w m₁ m₂ ↔ I.womanRank w m₁ = I.womanRank w m₂ := Iff.rfl

/-- Characterization of weak woman preference via `womanRank`. -/
theorem womanWeakPref_iff (w : B) (m₁ m₂ : A) :
    I.WomanWeakPref w m₁ m₂ ↔ I.womanRank w m₁ ≤ I.womanRank w m₂ := Iff.rfl

/-- An unmatched man weakly prefers any acceptable woman. -/
theorem manWeakPrefOpt_none (m : A) (w : B) : I.ManWeakPrefOpt m w none ↔ True := Iff.rfl

/-- Weak preference against a matched partner `some w'`. -/
theorem manWeakPrefOpt_some (m : A) (w w' : B) :
    I.ManWeakPrefOpt m w (some w') ↔ I.manRank m w ≤ I.manRank m w' := Iff.rfl

/-- An unmatched man strictly prefers any acceptable woman. -/
theorem manPrefOpt_none (m : A) (w : B) : I.ManPrefOpt m w none ↔ True := Iff.rfl

/-- Strict preference against a matched partner `some w'`. -/
theorem manPrefOpt_some (m : A) (w w' : B) :
    I.ManPrefOpt m w (some w') ↔ I.manRank m w < I.manRank m w' := Iff.rfl

/-- An unmatched woman weakly prefers any acceptable man. -/
theorem womanWeakPrefOpt_none (w : B) (m : A) : I.WomanWeakPrefOpt w m none ↔ True := Iff.rfl

/-- Weak woman preference against a matched partner `some m'`. -/
theorem womanWeakPrefOpt_some (w : B) (m m' : A) :
    I.WomanWeakPrefOpt w m (some m') ↔ I.womanRank w m ≤ I.womanRank w m' := Iff.rfl

/-- An unmatched woman strictly prefers any acceptable man. -/
theorem womanPrefOpt_none (w : B) (m : A) : I.WomanPrefOpt w m none ↔ True := Iff.rfl

/-- Strict woman preference against a matched partner `some m'`. -/
theorem womanPrefOpt_some (w : B) (m m' : A) :
    I.WomanPrefOpt w m (some m') ↔ I.womanRank w m < I.womanRank w m' := Iff.rfl

/-- Every outcome weakly beats being unmatched for a man. -/
theorem manOptWeakPref_none_right (m : A) (o : Option B) :
    I.ManOptWeakPref m o none ↔ True := by cases o <;> exact Iff.rfl

/-- Being unmatched does not weakly beat a matched partner for a man. -/
theorem manOptWeakPref_none_some (m : A) (w : B) :
    I.ManOptWeakPref m none (some w) ↔ False := Iff.rfl

/-- Weak man outcome comparison between two matched partners. -/
theorem manOptWeakPref_some_some (m : A) (w₁ w₂ : B) :
    I.ManOptWeakPref m (some w₁) (some w₂) ↔ I.manRank m w₁ ≤ I.manRank m w₂ := Iff.rfl

/-- Being unmatched does not strictly beat any outcome for a man. -/
theorem manOptPref_none_left (m : A) (o : Option B) :
    I.ManOptPref m none o ↔ False := Iff.rfl

/-- Any matched partner strictly beats being unmatched for a man. -/
theorem manOptPref_some_none (m : A) (w : B) :
    I.ManOptPref m (some w) none ↔ True := Iff.rfl

/-- Strict man outcome comparison between two matched partners. -/
theorem manOptPref_some_some (m : A) (w₁ w₂ : B) :
    I.ManOptPref m (some w₁) (some w₂) ↔ I.manRank m w₁ < I.manRank m w₂ := Iff.rfl

/-- Every outcome weakly beats being unmatched for a woman. -/
theorem womanOptWeakPref_none_right (w : B) (o : Option A) :
    I.WomanOptWeakPref w o none ↔ True := by cases o <;> exact Iff.rfl

/-- Being unmatched does not weakly beat a matched partner for a woman. -/
theorem womanOptWeakPref_none_some (w : B) (m : A) :
    I.WomanOptWeakPref w none (some m) ↔ False := Iff.rfl

/-- Weak woman outcome comparison between two matched partners. -/
theorem womanOptWeakPref_some_some (w : B) (m₁ m₂ : A) :
    I.WomanOptWeakPref w (some m₁) (some m₂) ↔ I.womanRank w m₁ ≤ I.womanRank w m₂ := Iff.rfl

/-- Being unmatched does not strictly beat any outcome for a woman. -/
theorem womanOptPref_none_left (w : B) (o : Option A) :
    I.WomanOptPref w none o ↔ False := Iff.rfl

/-- Any matched partner strictly beats being unmatched for a woman. -/
theorem womanOptPref_some_none (w : B) (m : A) :
    I.WomanOptPref w (some m) none ↔ True := Iff.rfl

/-- Strict woman outcome comparison between two matched partners. -/
theorem womanOptPref_some_some (w : B) (m₁ m₂ : A) :
    I.WomanOptPref w (some m₁) (some m₂) ↔ I.womanRank w m₁ < I.womanRank w m₂ := Iff.rfl

instance instDecidableManPref (m : A) (w₁ w₂ : B) : Decidable (I.ManPref m w₁ w₂) :=
  inferInstanceAs (Decidable (_ < _))

instance instDecidableManIndiff (m : A) (w₁ w₂ : B) : Decidable (I.ManIndiff m w₁ w₂) :=
  inferInstanceAs (Decidable (_ = _))

instance instDecidableManWeakPref (m : A) (w₁ w₂ : B) : Decidable (I.ManWeakPref m w₁ w₂) :=
  inferInstanceAs (Decidable (_ ≤ _))

instance instDecidableWomanPref (w : B) (m₁ m₂ : A) : Decidable (I.WomanPref w m₁ m₂) :=
  inferInstanceAs (Decidable (_ < _))

instance instDecidableWomanIndiff (w : B) (m₁ m₂ : A) : Decidable (I.WomanIndiff w m₁ m₂) :=
  inferInstanceAs (Decidable (_ = _))

instance instDecidableWomanWeakPref (w : B) (m₁ m₂ : A) : Decidable (I.WomanWeakPref w m₁ m₂) :=
  inferInstanceAs (Decidable (_ ≤ _))

instance instDecidableManWeakPrefOpt (m : A) (w : B) (o : Option B) :
    Decidable (I.ManWeakPrefOpt m w o) := by
  cases o with
  | none => exact isTrue trivial
  | some w' => exact I.instDecidableManWeakPref m w w'

instance instDecidableWomanWeakPrefOpt (w : B) (m : A) (o : Option A) :
    Decidable (I.WomanWeakPrefOpt w m o) := by
  cases o with
  | none => exact isTrue trivial
  | some m' => exact I.instDecidableWomanWeakPref w m m'

/-- A partial equivalence `M : A ≃. B` is a valid matching in `I` when every matched pair is an
edge of `I`. -/
@[expose] def IsValidMatching (M : A ≃. B) : Prop :=
  ∀ m w, M m = some w → I.adj m w

/-- Edge `(m, w)` is a super-blocking edge for matching `M` if `(m, w) ∈ E \ M` and neither `m`
nor `w` becomes worse off by matching with each other. -/
@[expose] def IsSuperBlocking (M : A ≃. B) (m : A) (w : B) : Prop :=
  I.adj m w ∧ M m ≠ some w ∧ I.ManWeakPrefOpt m w (M m) ∧ I.WomanWeakPrefOpt w m (M.symm w)

/-- A matching `M` is super-stable in `I` if it is valid and admits no super-blocking edge. -/
@[expose] def IsSuperStable (M : A ≃. B) : Prop :=
  I.IsValidMatching M ∧ ∀ m w, ¬ I.IsSuperBlocking M m w

/-- Edge `(m, w)` is a strong-blocking edge for `M` if `(m, w) ∈ E \ M`, neither endpoint becomes
worse off, and at least one endpoint strictly improves. -/
@[expose] def IsStrongBlocking (M : A ≃. B) (m : A) (w : B) : Prop :=
  I.adj m w ∧ M m ≠ some w ∧
    ((I.ManPrefOpt m w (M m) ∧ I.WomanWeakPrefOpt w m (M.symm w)) ∨
     (I.ManWeakPrefOpt m w (M m) ∧ I.WomanPrefOpt w m (M.symm w)))

/-- A matching `M` is strongly stable in `I` if it is valid and admits no strong-blocking edge. -/
@[expose] def IsStronglyStable (M : A ≃. B) : Prop :=
  I.IsValidMatching M ∧ ∀ m w, ¬ I.IsStrongBlocking M m w

/-- Every super-stable matching is strongly stable. -/
theorem IsSuperStable.isStronglyStable {M : A ≃. B} (hM : I.IsSuperStable M) :
    I.IsStronglyStable M := by
  refine ⟨hM.1, fun m w ⟨hadj, hne, hblk⟩ => hM.2 m w ⟨hadj, hne, ?_⟩⟩
  rcases hblk with ⟨hm, hw⟩ | ⟨hm, hw⟩
  · refine ⟨?_, hw⟩
    cases h : M m with
    | none => trivial
    | some w' =>
      rw [h] at hm
      exact le_of_lt hm
  · refine ⟨hm, ?_⟩
    cases h : M.symm w with
    | none => trivial
    | some m' =>
      rw [h] at hw
      exact le_of_lt hw

/-- Matching `M` dominates `N` (`M ⪰ N`) if every man weakly prefers `M m` to `N m`. -/
@[expose] def Dominates (M N : A ≃. B) : Prop :=
  ∀ m : A, I.ManOptWeakPref m (M m) (N m)

/-- Matching `M` strictly dominates `N` (`M ≻ N`), i.e., `N` is a successor of `M`, if `M`
dominates `N` and some man strictly prefers `M m` to `N m`. -/
@[expose] def StrictDominates (M N : A ≃. B) : Prop :=
  I.Dominates M N ∧ ∃ m : A, I.ManOptPref m (M m) (N m)

/-- Matching `N` is a strict successor (immediate successor) of `M` in `ℳ_G` if `M` and `N` are
super-stable, `M ≻ N`, and no super-stable matching lies strictly between `M` and `N`. -/
@[expose] def IsStrictSuccessor (M N : A ≃. B) : Prop :=
  I.IsSuperStable M ∧ I.IsSuperStable N ∧ I.StrictDominates M N ∧
    ∀ K : A ≃. B, I.IsSuperStable K → I.StrictDominates M K → I.StrictDominates K N → False

/-- Matching `M` is man-optimal super-stable if it is super-stable and dominates every super-stable
matching. -/
@[expose] def IsManOptimal (M : A ≃. B) : Prop :=
  I.IsSuperStable M ∧ ∀ N : A ≃. B, I.IsSuperStable N → I.Dominates M N

/-- Matching `M` is woman-optimal super-stable if it is super-stable and every woman weakly prefers
`M.symm w` to `N.symm w` for every super-stable matching `N`. -/
@[expose] def IsWomanOptimal (M : A ≃. B) : Prop :=
  I.IsSuperStable M ∧ ∀ N : A ≃. B, I.IsSuperStable N →
    ∀ w : B, I.WomanOptWeakPref w (M.symm w) (N.symm w)

/-- Matching `M` is a man-optimal super-stable `(m, w)`-matching if it is super-stable, contains
`(m, w)`, and dominates every super-stable `(m, w)`-matching. -/
@[expose] def IsManOptimalEdgeMatching (m : A) (w : B) (M : A ≃. B) : Prop :=
  I.IsSuperStable M ∧ M m = some w ∧
    ∀ N : A ≃. B, I.IsSuperStable N → N m = some w → I.Dominates M N

/-- The dual instance obtained by exchanging the roles of men and women. -/
@[expose, simps]
def swap : SMTIInstance B A where
  adj w m := I.adj m w
  decAdj w m := I.decAdj m w
  manRank := I.womanRank
  womanRank := I.manRank

/-- Swap is involutive. -/
@[simp] theorem swap_swap : I.swap.swap = I := rfl

/-- Woman weak outcome preference in `I.swap` coincides with man weak outcome preference in `I`. -/
theorem womanOptWeakPref_swap_iff (m : A) (o₁ o₂ : Option B) :
    I.swap.WomanOptWeakPref m o₁ o₂ ↔ I.ManOptWeakPref m o₁ o₂ := by
  cases o₁ <;> cases o₂ <;> exact Iff.rfl

/-- Man weak outcome preference in `I.swap` coincides with woman weak outcome preference in `I`. -/
theorem manOptWeakPref_swap_iff (w : B) (o₁ o₂ : Option A) :
    I.swap.ManOptWeakPref w o₁ o₂ ↔ I.WomanOptWeakPref w o₁ o₂ := by
  cases o₁ <;> cases o₂ <;> exact Iff.rfl

/-- Strict man preference in `I.swap` coincides with strict woman preference in `I`. -/
theorem manPref_swap_iff (w : B) (m₁ m₂ : A) :
    I.swap.ManPref w m₁ m₂ ↔ I.WomanPref w m₁ m₂ := Iff.rfl

/-- Strict woman preference in `I.swap` coincides with strict man preference in `I`. -/
theorem womanPref_swap_iff (m : A) (w₁ w₂ : B) :
    I.swap.WomanPref m w₁ w₂ ↔ I.ManPref m w₁ w₂ := Iff.rfl

/-- Man indifference in `I.swap` coincides with woman indifference in `I`. -/
theorem manIndiff_swap_iff (w : B) (m₁ m₂ : A) :
    I.swap.ManIndiff w m₁ m₂ ↔ I.WomanIndiff w m₁ m₂ := Iff.rfl

/-- Woman indifference in `I.swap` coincides with man indifference in `I`. -/
theorem womanIndiff_swap_iff (m : A) (w₁ w₂ : B) :
    I.swap.WomanIndiff m w₁ w₂ ↔ I.ManIndiff m w₁ w₂ := Iff.rfl

/-- Validity is preserved by swapping men and women. -/
theorem isValidMatching_swap_iff (M : A ≃. B) :
    I.swap.IsValidMatching M.symm ↔ I.IsValidMatching M := by
  constructor
  · intro h m w hm
    exact h w m (M.eq_some_iff.2 hm)
  · intro h w m hw
    exact h m w (M.eq_some_iff.1 hw)

/-- Super-blocking is preserved by swapping men and women. -/
theorem isSuperBlocking_swap_iff (M : A ≃. B) (m : A) (w : B) :
    I.swap.IsSuperBlocking M.symm w m ↔ I.IsSuperBlocking M m w := by
  simp only [IsSuperBlocking, swap_adj, ManWeakPrefOpt, WomanWeakPrefOpt,
    ManWeakPref, WomanWeakPref, swap_manRank, swap_womanRank, PEquiv.symm_symm,
    ne_eq, M.eq_some_iff]
  tauto

/-- Super-stability is preserved by swapping men and women. -/
theorem isSuperStable_swap_iff (M : A ≃. B) :
    I.swap.IsSuperStable M.symm ↔ I.IsSuperStable M := by
  constructor
  · intro ⟨hv, hnb⟩
    exact ⟨(I.isValidMatching_swap_iff M).1 hv, fun m w hb =>
      hnb w m ((I.isSuperBlocking_swap_iff M m w).2 hb)⟩
  · intro ⟨hv, hnb⟩
    exact ⟨(I.isValidMatching_swap_iff M).2 hv, fun w m hb =>
      hnb m w ((I.isSuperBlocking_swap_iff M m w).1 hb)⟩

/-- Strong blocking is preserved by swapping men and women. -/
theorem isStrongBlocking_swap_iff (M : A ≃. B) (m : A) (w : B) :
    I.swap.IsStrongBlocking M.symm w m ↔ I.IsStrongBlocking M m w := by
  simp only [IsStrongBlocking, swap_adj, ManPrefOpt, WomanPrefOpt, ManWeakPrefOpt,
    WomanWeakPrefOpt, ManPref, WomanPref, ManWeakPref, WomanWeakPref,
    swap_manRank, swap_womanRank, PEquiv.symm_symm, ne_eq, M.eq_some_iff]
  tauto

/-- Strong stability is preserved by swapping men and women. -/
theorem isStronglyStable_swap_iff (M : A ≃. B) :
    I.swap.IsStronglyStable M.symm ↔ I.IsStronglyStable M := by
  constructor
  · intro ⟨hv, hnb⟩
    exact ⟨(I.isValidMatching_swap_iff M).1 hv, fun m w hb =>
      hnb w m ((I.isStrongBlocking_swap_iff M m w).2 hb)⟩
  · intro ⟨hv, hnb⟩
    exact ⟨(I.isValidMatching_swap_iff M).2 hv, fun w m hb =>
      hnb m w ((I.isStrongBlocking_swap_iff M m w).1 hb)⟩

/-- Woman-optimality in `I` is equivalent to man-optimality in `I.swap`. -/
theorem isWomanOptimal_iff_isManOptimal_swap (M : A ≃. B) :
    I.IsWomanOptimal M ↔ I.swap.IsManOptimal M.symm := by
  constructor
  · intro ⟨hM, hopt⟩
    refine ⟨(I.isSuperStable_swap_iff M).2 hM, fun N hN w => ?_⟩
    have hN' : I.IsSuperStable N.symm := by
      rw [← I.isSuperStable_swap_iff N.symm, PEquiv.symm_symm]
      exact hN
    simpa [ManOptWeakPref, WomanOptWeakPref, ManWeakPref, WomanWeakPref, swap] using
      hopt N.symm hN' w
  · intro ⟨hM, hopt⟩
    refine ⟨(I.isSuperStable_swap_iff M).1 hM, fun N hN w => ?_⟩
    simpa [ManOptWeakPref, WomanOptWeakPref, ManWeakPref, WomanWeakPref, swap] using
      hopt N.symm ((I.isSuperStable_swap_iff N).2 hN) w

/-- View an SMTI instance as a partial-order preference instance (`SMPOInstance`). -/
@[expose, simps]
def toSMPO : SMPOInstance A B where
  adj := I.adj
  manLt m w₁ w₂ := I.ManPref m w₁ w₂
  womanLt w m₁ m₂ := I.WomanPref w m₁ m₂
  manLt_strict _ :=
    { irrefl := fun _ => Nat.lt_irrefl _
      trans := fun _ _ _ => Nat.lt_trans }
  womanLt_strict _ :=
    { irrefl := fun _ => Nat.lt_irrefl _
      trans := fun _ _ _ => Nat.lt_trans }

/-- The finite set of all edges `(m, w) ∈ E` of `I`. -/
def edgeFinset [Fintype A] [Fintype B] : Finset (A × B) :=
  Finset.univ.filter fun e => I.adj e.1 e.2

/-- Membership in `edgeFinset`. -/
@[simp] theorem mem_edgeFinset [Fintype A] [Fintype B] {e : A × B} :
    e ∈ I.edgeFinset ↔ I.adj e.1 e.2 := by
  simp [edgeFinset]

/-- Number of edges `m = |E|` of `I`. -/
@[expose] def numEdges [Fintype A] [Fintype B] : ℕ := I.edgeFinset.card

/-- Equation lemma for `numEdges`. -/
theorem numEdges_eq_card_edgeFinset [Fintype A] [Fintype B] :
    I.numEdges = I.edgeFinset.card := rfl

/-- Number of vertices `n = |A| + |B|` of `I`. -/
@[expose] def numVertices [Fintype A] [Fintype B] : ℕ := Fintype.card A + Fintype.card B

/-- Equation lemma for `numVertices`. -/
theorem numVertices_eq_add_card [Fintype A] [Fintype B] :
    numVertices (A := A) (B := B) = Fintype.card A + Fintype.card B := rfl

/-- Men matched by `M`. -/
def matchedMen [Fintype A] (M : A ≃. B) : Finset A :=
  Finset.univ.filter fun m => (M m).isSome

/-- Women matched by `M`. -/
def matchedWomen [Fintype B] (M : A ≃. B) : Finset B :=
  Finset.univ.filter fun w => (M.symm w).isSome

/-- Membership in `matchedMen`. -/
@[simp] theorem mem_matchedMen [Fintype A] {M : A ≃. B} {m : A} :
    m ∈ matchedMen M ↔ (M m).isSome := by
  simp [matchedMen]

/-- Membership in `matchedWomen`. -/
@[simp] theorem mem_matchedWomen [Fintype B] {M : A ≃. B} {w : B} :
    w ∈ matchedWomen M ↔ (M.symm w).isSome := by
  simp [matchedWomen]

/-- Any partial matching matches equally many men and women. -/
theorem card_matchedWomen_eq_card_matchedMen [Fintype A] [Fintype B] (M : A ≃. B) :
    (matchedWomen M).card = (matchedMen M).card := by
  classical
  refine Finset.card_bij (fun w hw => (M.symm w).get (mem_matchedWomen.1 hw)) ?_ ?_ ?_
  · intro w hw
    have hsome : M.symm w = some ((M.symm w).get (mem_matchedWomen.1 hw)) :=
      (Option.some_get _).symm
    have hfw : M ((M.symm w).get (mem_matchedWomen.1 hw)) = some w := M.eq_some_iff.1 hsome
    simp [hfw]
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1 : M ((M.symm w₁).get (mem_matchedWomen.1 hw₁)) = some w₁ :=
      M.eq_some_iff.1 (Option.some_get _).symm
    have h2 : M ((M.symm w₂).get (mem_matchedWomen.1 hw₂)) = some w₂ :=
      M.eq_some_iff.1 (Option.some_get _).symm
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  · intro m hm
    let w := (M m).get (mem_matchedMen.1 hm)
    have hfw : M m = some w := (Option.some_get _).symm
    have hbw : M.symm w = some m := M.eq_some_iff.2 hfw
    refine ⟨w, mem_matchedWomen.2 (by simp [hbw]), ?_⟩
    simp [hbw]

/-- Dominance is reflexive. -/
theorem dominates_refl (M : A ≃. B) : I.Dominates M M := by
  intro m
  cases M m with
  | none => trivial
  | some w => exact le_rfl

/-- Dominance is transitive. -/
theorem dominates_trans {M N K : A ≃. B} (h₁ : I.Dominates M N) (h₂ : I.Dominates N K) :
    I.Dominates M K := by
  intro m
  have hm₁ := h₁ m
  have hm₂ := h₂ m
  cases hM : M m <;> cases hN : N m <;> cases hK : K m <;>
    simp only [hM, hN, hK, ManOptWeakPref, ManWeakPref] at hm₁ hm₂ ⊢
  exact le_trans hm₁ hm₂

/-- Construct a partial equivalence `A ≃. B` from a partial map `f : A → Option B` that is
injective on its domain (noncomputable via `Classical.choose` on arbitrary types). -/
noncomputable def pequivOfInjOn {A B : Type*} (f : A → Option B)
    (hf : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) : A ≃. B where
  toFun := f
  invFun b := by
    classical
    exact if h : ∃ a, f a = some b then some h.choose else none
  inv a b := by
    classical
    constructor
    · intro h
      split_ifs at h with hex
      have heq : hex.choose = a := Option.some.inj h
      rw [← heq]
      exact hex.choose_spec
    · intro h
      have hex : ∃ a', f a' = some b := ⟨a, h⟩
      simp only [dite_eq_left hex, Option.some.injEq]
      exact hf hex.choose a b hex.choose_spec h

/-- Evaluating `pequivOfInjOn f hf` at `a` gives `f a`. -/
@[simp] theorem pequivOfInjOn_apply {A B : Type*} (f : A → Option B)
    (hf : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) (a : A) :
    pequivOfInjOn f hf a = f a := by
  unfold pequivOfInjOn
  rfl

/-- Strict dominance is irreflexive. -/
theorem not_strictDominates_self (M : A ≃. B) : ¬ I.StrictDominates M M := by
  rintro ⟨-, m, hm⟩
  cases hM : M m with
  | none => simp [hM, ManOptPref] at hm
  | some w =>
    simp only [hM, ManOptPref, ManPref] at hm
    exact Nat.lt_irrefl _ hm

/-- Strict dominance is transitive. -/
theorem strictDominates_trans {M N K : A ≃. B}
    (h₁ : I.StrictDominates M N) (h₂ : I.StrictDominates N K) :
    I.StrictDominates M K := by
  refine ⟨I.dominates_trans h₁.1 h₂.1, ?_⟩
  obtain ⟨m, hm⟩ := h₁.2
  refine ⟨m, ?_⟩
  have hm₂ := h₂.1 m
  cases hM : M m <;> cases hN : N m <;> cases hK : K m <;>
    simp only [hM, hN, hK, ManOptPref, ManOptWeakPref, ManPref, ManWeakPref] at hm hm₂ ⊢
  exact lt_of_lt_of_le hm hm₂

end SMTIInstance

namespace SMPOInstance

variable {A B : Type*} (I : SMPOInstance A B)

/-- Edge `(m, w)` is a super-blocking edge in a partial-order instance `I` if `(m, w) ∈ E \ M`,
`m` is either unmatched or does not strictly prefer `M m` to `w`, and `w` is either unmatched or
does not strictly prefer `M.symm w` to `m`. -/
@[expose] def IsSuperBlocking (M : A ≃. B) (m : A) (w : B) : Prop :=
  I.adj m w ∧ M m ≠ some w ∧
    (∀ w', M m = some w' → ¬ I.manLt m w' w) ∧
    (∀ m', M.symm w = some m' → ¬ I.womanLt w m' m)

/-- Characterization of `SMPOInstance.IsSuperBlocking`. -/
theorem isSuperBlocking_iff (M : A ≃. B) (m : A) (w : B) :
    I.IsSuperBlocking M m w ↔
      I.adj m w ∧ M m ≠ some w ∧
        (∀ w', M m = some w' → ¬ I.manLt m w' w) ∧
        (∀ m', M.symm w = some m' → ¬ I.womanLt w m' m) := Iff.rfl

/-- Validity of a matching in `SMPOInstance`. -/
@[expose] def IsValidMatching (M : A ≃. B) : Prop :=
  ∀ m w, M m = some w → I.adj m w

/-- A matching is super-stable in a partial-order instance if it is valid and has no super-blocking
edge. -/
@[expose] def IsSuperStable (M : A ≃. B) : Prop :=
  I.IsValidMatching M ∧ ∀ m w, ¬ I.IsSuperBlocking M m w

end SMPOInstance

/-- Super-stability in `I : SMTIInstance A B` coincides with super-stability in `I.toSMPO`. -/
theorem SMTIInstance.isSuperStable_toSMPO_iff {A B : Type*} (I : SMTIInstance A B) (M : A ≃. B) :
    I.toSMPO.IsSuperStable M ↔ I.IsSuperStable M := by
  constructor
  · intro ⟨hv, hnb⟩
    refine ⟨hv, fun m w ⟨hadj, hne, hm, hw⟩ => hnb m w ⟨hadj, hne, ?_, ?_⟩⟩
    · intro w' hw'
      rw [hw'] at hm
      exact Nat.not_lt.mpr hm
    · intro m' hm'
      rw [hm'] at hw
      exact Nat.not_lt.mpr hw
  · intro ⟨hv, hnb⟩
    refine ⟨hv, fun m w ⟨hadj, hne, hm, hw⟩ => hnb m w ⟨hadj, hne, ?_, ?_⟩⟩
    · cases h : M m with
      | none => trivial
      | some w' => exact Nat.le_of_not_lt (hm w' h)
    · cases h : M.symm w with
      | none => trivial
      | some m' => exact Nat.le_of_not_lt (hw m' h)

end Papers.arxiv_2105_09602
