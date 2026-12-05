module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Magaud, "Integrating an Automated
   Prover for Projective Geometry as a New Tactic in the Coq Proof Assistant", arXiv:2107.05493,
   https://arxiv.org/abs/2107.05493, DOI: https://doi.org/10.4204/EPTCS.336.4. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Intersection
public import PaperLib.Combinatorics.Matroid.Representable
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Data.List.Dedup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank-Based Axiomatization of 3D Projective Incidence Geometry

This module formalizes the list-based matroid rank axiomatization of 3-dimensional projective
incidence geometry from Appendix A (``, `main.tex:404-451`) and Section 2
(`main.tex:116-180`) of Nicolas Magaud, *Integrating an Automated Prover for Projective Geometry
as a New Tactic in the Coq Proof Assistant* (`arXiv:2107.05493`, PxTP 2021).

## Main definitions

- `Papers.arxiv_2107_05493.EquivList`: set-extensional equivalence of point lists (`equivlist`,
  `main.tex:416-417`).
- `Papers.arxiv_2107_05493.listInter`: decidable list intersection (`list_inter`, `main.tex:430`).
- `Papers.arxiv_2107_05493.ListMatroid`: list-based matroid rank axioms (`rk`, `rk_compat`,
  `matroid1_b`, `matroid2`, `matroid3`; `main.tex:419-430`).
- `Papers.arxiv_2107_05493.ProjectiveRankSpace3D`: 3D projective incidence rank space axioms
  (`rk_singleton_ge`, `rk_couple_ge`, `rk_three_points_on_lines`, `rk_inter`, `rk_lower_dim`,
  `rk_upper_dim`; `main.tex:432-450`).
- `Papers.arxiv_2107_05493.ListMatroid.ofMatroid` and `ListMatroid.toMatroidOn`: canonical
  bridges between `ListMatroid` and Mathlib/PaperLib `Matroid` (`Matroid.rk`,
  `Matroid.ofSubmodularRank`).
- `Papers.arxiv_2107_05493.projMatroid`, `projSpace3D`: canonical projective geometry matroid
  and 3D projective rank space on `ℙ K (Fin 4 → K)` over any division ring `K`, built from
  `PaperLib`'s `Matroid.vectorMatroid`.

## Main results

- `Papers.arxiv_2107_05493.ListMatroid.isMatroidRankOn_setRkOn`: every `ListMatroid` satisfies
  `Matroid.IsMatroidRankOn` on every finite point configuration `E`.
- `Papers.arxiv_2107_05493.ProjectiveRankSpace3D.rk_singleton_eq_one`,
  `rk_pair_eq_two_iff`, `rk_three_points_on_lines_of_rk_two`, `rk_ge_one_le_four_of_ne_nil`:
  core geometric rank properties from Section 2 (`main.tex:135, 174-191`).
- `Papers.arxiv_2107_05493.projMatroid_fin_rank_eq`: in dimension `n`, the projective
  geometry matroid on `ℙ K (Fin (n + 1) → K)` has maximum rank `n + 1` (`main.tex:177-179`).
-/

public section

open Set Submodule
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2107_05493

/-! ### 1. List Equivalence and Intersection (`main.tex:416-430`) -/

section ListOps

variable {Point : Type*}

/-- Set-extensional equivalence of point lists (`equivlist`, `main.tex:416-417`):
two lists are equivalent iff they contain the same elements. -/
def EquivList (l l' : List Point) : Prop :=
  ∀ x : Point, x ∈ l ↔ x ∈ l'

/-- Membership characterization of `EquivList`. -/
lemma equivList_iff {l l' : List Point} : EquivList l l' ↔ ∀ x : Point, x ∈ l ↔ x ∈ l' :=
  Iff.rfl

/-- `EquivList` is reflexive. -/
lemma equivList_refl (l : List Point) : EquivList l l :=
  fun _ ↦ Iff.rfl

/-- `EquivList` is symmetric. -/
lemma EquivList.symm {l l' : List Point} (h : EquivList l l') : EquivList l' l :=
  fun x ↦ (h x).symm

/-- `EquivList` is transitive. -/
lemma EquivList.trans {l₁ l₂ l₃ : List Point} (h₁₂ : EquivList l₁ l₂)
    (h₂₃ : EquivList l₂ l₃) : EquivList l₁ l₃ :=
  fun x ↦ (h₁₂ x).trans (h₂₃ x)

/-- Two lists satisfy `EquivList` iff their underlying sets of elements coincide. -/
lemma equivList_iff_set_eq {l l' : List Point} :
    EquivList l l' ↔ ({x : Point | x ∈ l} : Set Point) = {x : Point | x ∈ l'} := by
  simp only [equivList_iff, Set.ext_iff, Set.mem_ofPred_eq]

/-- Two lists satisfy `EquivList` iff their `Finset` images coincide. -/
lemma equivList_iff_toFinset_eq [DecidableEq Point] {l l' : List Point} :
    EquivList l l' ↔ l.toFinset = l'.toFinset := by
  simp only [equivList_iff, Finset.ext_iff, List.mem_toFinset]

/-- Computable list intersection (`list_inter`, `main.tex:430`) keeping elements of `l₁` that
also appear in `l₂`. -/
def listInter [DecidableEq Point] (l₁ l₂ : List Point) : List Point :=
  l₁.filter (fun x ↦ decide (x ∈ l₂))

/-- Membership characterization of `listInter`. -/
@[simp]
lemma mem_listInter [DecidableEq Point] {l₁ l₂ : List Point} {x : Point} :
    x ∈ listInter l₁ l₂ ↔ x ∈ l₁ ∧ x ∈ l₂ := by
  simp [listInter]

/-- The `Finset` image of `listInter l₁ l₂` is the intersection `l₁.toFinset ∩ l₂.toFinset`. -/
@[simp]
lemma listInter_toFinset [DecidableEq Point] (l₁ l₂ : List Point) :
    (listInter l₁ l₂).toFinset = l₁.toFinset ∩ l₂.toFinset := by
  ext x
  simp

end ListOps

/-! ### 2. List-Based Matroid Rank Axioms (`main.tex:412-430`) -/

/-- List-based matroid rank structure from Appendix A (`basic_matroid_list.v`,
`main.tex:412-430`): a rank function `rk : List Point → ℕ` invariant under `EquivList`,
bounded by list length, monotone under list inclusion, and submodular on unions and
intersections. -/
@[ext]
structure ListMatroid (Point : Type*) where
  /-- Rank of a finite list of points (`rk`, `main.tex:419`). -/
  rk : List Point → ℕ
  /-- Invariance of `rk` under set-extensional list equivalence (`rk_compat`,
  `main.tex:420-421`). -/
  rk_compat : ∀ x x' : List Point, EquivList x x' → rk x = rk x'
  /-- Upper bound by list length (`matroid1_b`, `main.tex:426`). -/
  matroid1_b : ∀ X : List Point, rk X ≤ X.length
  /-- Monotonicity under list inclusion (`matroid2`, `main.tex:427-428`). -/
  matroid2 : ∀ X Y : List Point, X ⊆ Y → rk X ≤ rk Y
  /-- Submodularity (`matroid3`, `main.tex:429-430`), stated without requiring a global
  `DecidableEq Point` instance; see `ListMatroid.matroid3_listInter` for the computable
  `listInter` form. -/
  matroid3 : ∀ X Y Z : List Point, (∀ a : Point, a ∈ Z ↔ a ∈ X ∧ a ∈ Y) →
    rk (X ++ Y) + rk Z ≤ rk X + rk Y

namespace ListMatroid

variable {Point : Type*} (M : ListMatroid Point)

/-- Nonnegativity of rank (`matroid1_a`, `main.tex:425`). -/
theorem matroid1_a (X : List Point) : 0 ≤ M.rk X :=
  Nat.zero_le _

/-- The empty list has rank `0`. -/
@[simp]
theorem rk_nil : M.rk [] = 0 :=
  Nat.le_zero.mp (M.matroid1_b [])

/-- Decidable `listInter` form of submodularity (`matroid3`, `main.tex:429-430`). -/
theorem matroid3_listInter [DecidableEq Point] (X Y : List Point) :
    M.rk (X ++ Y) + M.rk (listInter X Y) ≤ M.rk X + M.rk Y :=
  M.matroid3 X Y (listInter X Y) (fun _ ↦ mem_listInter)

/-- Lists with identical membership have equal rank. -/
theorem rk_eq_of_mem_iff {X Y : List Point} (h : ∀ x : Point, x ∈ X ↔ x ∈ Y) :
    M.rk X = M.rk Y :=
  M.rk_compat X Y (equivList_iff.mpr h)

/-- Combined monotonicity and submodularity helper: if `U ⊆ X ++ Y` and every element of `I`
belongs to both `X` and `Y`, then `M.rk U + M.rk I ≤ M.rk X + M.rk Y`. -/
theorem rk_add_rk_le_of_subset {U I X Y : List Point}
    (hU : ∀ x ∈ U, x ∈ X ∨ x ∈ Y) (hI : ∀ x ∈ I, x ∈ X ∧ x ∈ Y) :
    M.rk U + M.rk I ≤ M.rk X + M.rk Y := by
  classical
  have hsub := M.matroid3_listInter X Y
  have hleU : M.rk U ≤ M.rk (X ++ Y) :=
    M.matroid2 U (X ++ Y) fun x hx ↦ List.mem_append.mpr (hU x hx)
  have hleI : M.rk I ≤ M.rk (listInter X Y) :=
    M.matroid2 I (listInter X Y) fun x hx ↦ mem_listInter.mpr (hI x hx)
  omega

/-- Equivalent `Finset` images yield equal ranks. -/
theorem rk_eq_of_toFinset_eq [DecidableEq Point] {X Y : List Point}
    (h : X.toFinset = Y.toFinset) : M.rk X = M.rk Y :=
  M.rk_compat X Y (equivList_iff_toFinset_eq.mpr h)

/-- Monotonicity via `Finset` inclusion. -/
theorem rk_le_of_toFinset_subset [DecidableEq Point] {X Y : List Point}
    (h : X.toFinset ⊆ Y.toFinset) : M.rk X ≤ M.rk Y :=
  M.matroid2 X Y fun _ ha ↦ List.mem_toFinset.mp (h (List.mem_toFinset.mpr ha))

/-- Adding one point increases rank by at most `1`. -/
theorem rk_cons_le (a : Point) (X : List Point) : M.rk (a :: X) ≤ M.rk X + 1 := by
  classical
  have hsub := M.matroid3_listInter [a] X
  have h1 : M.rk [a] ≤ 1 := M.matroid1_b [a]
  have hcons : [a] ++ X = a :: X := rfl
  rw [hcons] at hsub
  omega

/-- Adding one point does not decrease rank. -/
theorem rk_le_cons (a : Point) (X : List Point) : M.rk X ≤ M.rk (a :: X) :=
  M.matroid2 X (a :: X) (List.subset_cons_self a X)

/-- Rank is bounded by the number of distinct elements in the list. -/
theorem rk_le_card_toFinset [DecidableEq Point] (X : List Point) :
    M.rk X ≤ X.toFinset.card := by
  have hcompat : M.rk X = M.rk X.dedup :=
    M.rk_compat X X.dedup (fun _ ↦ List.mem_dedup.symm)
  have hcard : X.toFinset.card = X.dedup.length := by
    have hfs : X.toFinset = X.dedup.toFinset := by ext a; simp
    rw [hfs, List.toFinset_card_of_nodup (List.nodup_dedup X)]
  rw [hcompat, hcard]
  exact M.matroid1_b X.dedup

/-- Submodularity in terms of `Finset` rank `M.finsetRk`. -/
noncomputable def finsetRk (s : Finset Point) : ℕ :=
  M.rk s.toList

/-- `finsetRk` agrees with `M.rk` on every list `l` with `l.toFinset = s`. -/
theorem finsetRk_toFinset [DecidableEq Point] (l : List Point) :
    M.finsetRk l.toFinset = M.rk l := by
  unfold finsetRk
  exact M.rk_compat l.toFinset.toList l fun x ↦ by simp

/-- `finsetRk` of the empty finset is `0`. -/
@[simp]
theorem finsetRk_empty : M.finsetRk ∅ = 0 := by
  unfold finsetRk
  simp

/-- `finsetRk` is bounded by `Finset.card`. -/
theorem finsetRk_le_card (s : Finset Point) : M.finsetRk s ≤ s.card := by
  unfold finsetRk
  exact (M.matroid1_b s.toList).trans (by simp)

/-- `finsetRk` is monotone on `Finset Point`. -/
theorem finsetRk_mono {s t : Finset Point} (h : s ⊆ t) : M.finsetRk s ≤ M.finsetRk t := by
  unfold finsetRk
  exact M.matroid2 s.toList t.toList fun x hx ↦
    Finset.mem_toList.mpr (h (Finset.mem_toList.mp hx))

/-- `finsetRk` is submodular on `Finset Point`. -/
theorem finsetRk_submod [DecidableEq Point] (s t : Finset Point) :
    M.finsetRk (s ∪ t) + M.finsetRk (s ∩ t) ≤ M.finsetRk s + M.finsetRk t := by
  unfold finsetRk
  have h1 : M.rk (s ∪ t).toList = M.rk (s.toList ++ t.toList) :=
    M.rk_compat _ _ fun x ↦ by simp
  have h2 : M.rk (s ∩ t).toList = M.rk (listInter s.toList t.toList) :=
    M.rk_compat _ _ fun x ↦ by simp
  rw [h1, h2]
  exact M.matroid3_listInter s.toList t.toList

/-- Set-level rank function on a finite configuration `E : Finset Point`, mapping `X : Set Point`
to `M.finsetRk (E.filter (· ∈ X))`. -/
noncomputable def setRkOn (E : Finset Point) (X : Set Point) : ℕ := by
  classical
  exact M.finsetRk (E.filter (· ∈ X))

private lemma setRkOn_eq_finsetRk (E : Finset Point) (X : Set Point)
    [DecidablePred (· ∈ X)] :
    M.setRkOn E X = M.finsetRk (E.filter (· ∈ X)) := by
  unfold setRkOn
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- On any finite configuration `E : Finset Point`, `M.setRkOn E` satisfies the canonical
`PaperLib` matroid rank predicate `Matroid.IsMatroidRankOn (E : Set Point)`. -/
theorem isMatroidRankOn_setRkOn (E : Finset Point) :
    Matroid.IsMatroidRankOn (E : Set Point) (M.setRkOn E) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [M.setRkOn_eq_finsetRk]
    have h0 : E.filter (· ∈ (∅ : Set Point)) = ∅ := by ext x; simp
    rw [h0, finsetRk_empty]
  · intro X _ e _
    rw [M.setRkOn_eq_finsetRk, M.setRkOn_eq_finsetRk]
    have hsub : E.filter (· ∈ X) ⊆ E.filter (· ∈ insert e X) := by
      intro x hx
      simp only [Finset.mem_filter, Set.mem_insert_iff] at hx ⊢
      exact ⟨hx.1, Or.inr hx.2⟩
    refine ⟨M.finsetRk_mono hsub, ?_⟩
    have hins : M.finsetRk (E.filter (· ∈ insert e X)) ≤
        M.finsetRk (insert e (E.filter (· ∈ X))) := by
      refine M.finsetRk_mono ?_
      intro x hx
      simp only [Finset.mem_filter, Set.mem_insert_iff, Finset.mem_insert] at hx ⊢
      rcases hx.2 with rfl | hxX
      · exact Or.inl rfl
      · exact Or.inr ⟨hx.1, hxX⟩
    have hstep : M.finsetRk (insert e (E.filter (· ∈ X))) ≤
        M.finsetRk (E.filter (· ∈ X)) + 1 := by
      unfold finsetRk
      have heq : M.rk (insert e (E.filter (· ∈ X))).toList =
          M.rk (e :: (E.filter (· ∈ X)).toList) :=
        M.rk_compat _ _ fun x ↦ by simp
      rw [heq]
      exact M.rk_cons_le e _
    exact hins.trans hstep
  · intro X _ Y _
    rw [M.setRkOn_eq_finsetRk, M.setRkOn_eq_finsetRk, M.setRkOn_eq_finsetRk, M.setRkOn_eq_finsetRk]
    have hun : E.filter (· ∈ X ∪ Y) = E.filter (· ∈ X) ∪ E.filter (· ∈ Y) := by
      ext x; simp [and_or_left]
    have hin : E.filter (· ∈ X ∩ Y) = E.filter (· ∈ X) ∩ E.filter (· ∈ Y) := by
      ext x; simp; tauto
    rw [hun, hin, add_comm]
    exact M.finsetRk_submod (E.filter (· ∈ X)) (E.filter (· ∈ Y))

/-- Canonical Mathlib/PaperLib `Matroid Point` induced by `M : ListMatroid Point` on a finite
point configuration `E : Finset Point`, via `Matroid.ofSubmodularRank`. -/
noncomputable def toMatroidOn (E : Finset Point) : Matroid Point :=
  Matroid.ofSubmodularRank E.finite_toSet (M.setRkOn E) (M.isMatroidRankOn_setRkOn E)

/-- The ground set of `M.toMatroidOn E` is `(E : Set Point)`. -/
@[simp]
theorem toMatroidOn_ground (E : Finset Point) : (M.toMatroidOn E).E = (E : Set Point) :=
  Matroid.ofSubmodularRank_ground E.finite_toSet (M.setRkOn E) (M.isMatroidRankOn_setRkOn E)

/-- On any list `l` whose elements lie in `E`, the `Matroid.rk` of `{x | x ∈ l}` in
`M.toMatroidOn E` equals `M.rk l`. -/
theorem toMatroidOn_rk_eq (E : Finset Point) {l : List Point} (hl : ∀ x ∈ l, x ∈ E) :
    (M.toMatroidOn E).rk {x | x ∈ l} = M.rk l := by
  classical
  have hsub : ({x | x ∈ l} : Set Point) ⊆ (E : Set Point) := fun x hx ↦ hl x hx
  unfold toMatroidOn
  rw [Matroid.ofSubmodularRank_rk_eq hsub, M.setRkOn_eq_finsetRk]
  have hfeq : E.filter (· ∈ ({x | x ∈ l} : Set Point)) = l.toFinset := by
    ext x
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, List.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hl x h, h⟩⟩
  rw [hfeq, M.finsetRk_toFinset]

/-- Canonical `ListMatroid Point` obtained from any finite-rank Mathlib `Matroid Point` whose
ground set is `Set.univ`, using `PaperLib`'s `Matroid.rk`. -/
noncomputable def ofMatroid (N : Matroid Point) [N.RankFinite] : ListMatroid Point where
  rk l := N.rk {x | x ∈ l}
  rk_compat _ _ h := by rw [equivList_iff_set_eq.mp h]
  matroid1_b X := by
    classical
    have hfin : ({x | x ∈ X} : Set Point).Finite := by
      have : ({x | x ∈ X} : Set Point) = (X.toFinset : Set Point) := by ext x; simp
      rw [this]
      exact X.toFinset.finite_toSet
    calc
      N.rk {x | x ∈ X} ≤ ({x | x ∈ X} : Set Point).ncard := Matroid.rk_le_ncard hfin
      _ = X.toFinset.card := by
        have : ({x | x ∈ X} : Set Point) = (X.toFinset : Set Point) := by ext x; simp
        rw [this, Set.ncard_coe_finset]
      _ ≤ X.length := List.toFinset_card_le X
  matroid2 X Y hXY := N.rk_mono fun _ ha ↦ hXY ha
  matroid3 X Y Z hZ := by
    have hun : ({a | a ∈ X ++ Y} : Set Point) = {a | a ∈ X} ∪ {a | a ∈ Y} := by
      ext a; simp
    have hin : ({a | a ∈ Z} : Set Point) = {a | a ∈ X} ∩ {a | a ∈ Y} := by
      ext a; exact hZ a
    rw [hun, hin, add_comm]
    exact N.rk_submod {a | a ∈ X} {a | a ∈ Y}

/-- Evaluation formula for `(ListMatroid.ofMatroid N).rk`. -/
@[simp]
theorem ofMatroid_rk (N : Matroid Point) [N.RankFinite] (l : List Point) :
    (ofMatroid N).rk l = N.rk {x | x ∈ l} := by
  rfl

end ListMatroid

/-! ### 3. 3D Projective Incidence Rank Spaces (`main.tex:432-450`) -/

/-- Axiomatic 3-dimensional projective incidence rank space from Appendix A
(`basic_rank_space_list.v`, `main.tex:432-450`), extending `ListMatroid` with simplicity
(`rk_singleton_ge`, `rk_couple_ge`), three points per line (`rk_three_points_on_lines`),
coplanar line intersection (`rk_inter`), and 3D dimension bounds (`rk_lower_dim`,
`rk_upper_dim`). -/
@[ext]
structure ProjectiveRankSpace3D (Point : Type*) extends ListMatroid Point where
  /-- Every singleton has rank at least `1` (`rk_singleton_ge`, `main.tex:432-433`). -/
  rk_singleton_ge : ∀ A : Point, 1 ≤ rk [A]
  /-- Any two distinct points have rank at least `2` (`rk_couple_ge`, `main.tex:434-435`). -/
  rk_couple_ge : ∀ A B : Point, A ≠ B → 2 ≤ rk [A, B]
  /-- Every line contains at least three points (`rk_three_points_on_lines`,
  `main.tex:437-440`). -/
  rk_three_points_on_lines : ∀ A B : Point,
    ∃ C : Point, rk [A, B, C] = 2 ∧ rk [B, C] = 2 ∧ rk [A, C] = 2
  /-- Pasch / coplanar line intersection axiom (`rk_inter`, `main.tex:442-445`). -/
  rk_inter : ∀ A B C D : Point, rk [A, B, C, D] ≤ 3 →
    ∃ J : Point, rk [A, B, J] = 2 ∧ rk [C, D, J] = 2
  /-- Lower dimension bound: there exist 4 points of rank 4 (`rk_lower_dim`,
  `main.tex:447-448`). -/
  rk_lower_dim : ∃ A0 A1 A2 A3 : Point, rk [A0, A1, A2, A3] = 4
  /-- Upper dimension bound: every point list has rank at most 4 (`rk_upper_dim`,
  `main.tex:449-450`). -/
  rk_upper_dim : ∀ e : List Point, rk e ≤ 4

namespace ProjectiveRankSpace3D

variable {Point : Type*} (S : ProjectiveRankSpace3D Point)

/-- Every singleton list `[A]` has exact rank `1`. -/
@[simp]
theorem rk_singleton_eq_one (A : Point) : S.rk [A] = 1 :=
  le_antisymm (S.matroid1_b [A]) (S.rk_singleton_ge A)

/-- Two distinct points have exact rank `2` (`main.tex:174-175`). -/
theorem rk_pair_eq_two_of_ne {A B : Point} (h : A ≠ B) : S.rk [A, B] = 2 :=
  le_antisymm (S.matroid1_b [A, B]) (S.rk_couple_ge A B h)

/-- Repeated point `[A, A]` has rank `1`. -/
@[simp]
theorem rk_pair_self (A : Point) : S.rk [A, A] = 1 := by
  have h : EquivList [A, A] [A] := fun x ↦ by simp
  rw [S.rk_compat [A, A] [A] h, S.rk_singleton_eq_one]

/-- Two points have rank `2` iff they are distinct (`main.tex:174-175`). -/
theorem rk_pair_eq_two_iff (A B : Point) : S.rk [A, B] = 2 ↔ A ≠ B := by
  refine ⟨fun h hab ↦ ?_, S.rk_pair_eq_two_of_ne⟩
  subst hab
  rw [S.rk_pair_self] at h
  omega

/-- Two points have rank `1` iff they are equal. -/
theorem rk_pair_eq_one_iff (A B : Point) : S.rk [A, B] = 1 ↔ A = B := by
  by_cases h : A = B
  · subst h; simp
  · have h2 := S.rk_pair_eq_two_of_ne h
    exact ⟨fun h1 ↦ by omega, fun heq ↦ (h heq).elim⟩

/-- Section 2 (`main.tex:135`) three-points-on-a-line statement: whenever `rk [A, B] = 2`, there
exists a third point `C` distinct from `A` and `B` with `rk [A, B, C] = rk [B, C] = rk [A, C] = 2`
and `A ≠ B`. -/
theorem rk_three_points_on_lines_of_rk_two (A B : Point) (hAB : S.rk [A, B] = 2) :
    ∃ C : Point, A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
      S.rk [A, B, C] = 2 ∧ S.rk [B, C] = 2 ∧ S.rk [A, C] = 2 := by
  obtain ⟨C, hABC, hBC, hAC⟩ := S.rk_three_points_on_lines A B
  exact ⟨C, (S.rk_pair_eq_two_iff A B).mp hAB, (S.rk_pair_eq_two_iff B C).mp hBC,
    (S.rk_pair_eq_two_iff A C).mp hAC, hABC, hBC, hAC⟩

/-- Every nonempty list of points has rank at least `1` (`main.tex:190`). -/
theorem rk_pos_of_ne_nil {X : List Point} (hX : X ≠ []) : 1 ≤ S.rk X := by
  cases X with
  | nil => exact (hX rfl).elim
  | cons a t =>
    exact (S.rk_singleton_ge a).trans (S.matroid2 [a] (a :: t) (by simp))

/-- Every nonempty list of points has rank in the interval `[1, 4]` (`main.tex:189-191`). -/
theorem rk_ge_one_le_four_of_ne_nil {X : List Point} (hX : X ≠ []) :
    1 ≤ S.rk X ∧ S.rk X ≤ 4 :=
  ⟨S.rk_pos_of_ne_nil hX, S.rk_upper_dim X⟩

/-- Every point in a `ProjectiveRankSpace3D` admits a distinct point. -/
theorem exists_ne_point (S : ProjectiveRankSpace3D Point) (A : Point) : ∃ B : Point, B ≠ A := by
  obtain ⟨C, _, _, hAC⟩ := S.rk_three_points_on_lines A A
  exact ⟨C, ((S.rk_pair_eq_two_iff A C).mp hAC).symm⟩

end ProjectiveRankSpace3D

/-! ### 4. Canonical Geometric Model `PG(3, K)` via `Matroid.vectorMatroid` -/

section CanonicalModel

variable (K : Type*) [DivisionRing K]

/-- Projective geometry matroid on `ℙ K V` over any division ring `K`, realized as
`PaperLib`'s `Matroid.vectorMatroid` on `Projectivization.rep`. -/
noncomputable def projMatroid (V : Type*) [AddCommGroup V] [Module K V] : Matroid (ℙ K V) :=
  Matroid.vectorMatroid K (fun p : ℙ K V ↦ p.rep) Set.univ

/-- Rank-finiteness of `projMatroid K V` whenever `V` is finite-dimensional over `K`. -/
instance instRankFiniteProjMatroid (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : (projMatroid K V).RankFinite := by
  unfold projMatroid
  infer_instance

/-- Subset rank in `projMatroid K V` equals `Module.finrank` of the representative span. -/
theorem projMatroid_rk_eq_finrank (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (X : Set (ℙ K V)) :
    (projMatroid K V).rk X = Module.finrank K ↥(span K (Projectivization.rep '' X)) := by
  unfold projMatroid
  have h := Matroid.vectorMatroid_rk_eq_finrank K (fun p : ℙ K V ↦ p.rep) Set.univ X
  rw [Set.inter_univ] at h
  exact h

private lemma span_rep_univ_eq_top (V : Type*) [AddCommGroup V] [Module K V] :
    span K (Projectivization.rep '' (Set.univ : Set (ℙ K V))) = ⊤ :=
  eq_top_iff.mpr fun v _ ↦ by
    by_cases hv : v = 0
    · subst hv; exact zero_mem _
    · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
      rw [show v = (c⁻¹ : Kˣ) • (Projectivization.mk K v hv).rep by rw [← hc, inv_smul_smul]]
      exact Submodule.smul_mem _ (c⁻¹ : Kˣ).val (Submodule.subset_span ⟨_, Set.mem_univ _, rfl⟩)

/-- In dimension `n`, the projective geometry matroid `projMatroid K (Fin (n + 1) → K)`
has rank `n + 1`, and every subset of points has rank at most `n + 1` (`main.tex:177-179`). -/
theorem projMatroid_fin_rank_eq (n : ℕ) :
    (projMatroid K (Fin (n + 1) → K)).rank = n + 1 := by
  unfold projMatroid
  rw [Matroid.vectorMatroid_rank_eq_finrank, span_rep_univ_eq_top, finrank_top,
    Module.finrank_fin_fun]

/-- Every set of points in `ℙ K (Fin (n + 1) → K)` has rank at most `n + 1` (`main.tex:177-179`). -/
theorem projMatroid_fin_rk_le (n : ℕ) (X : Set (ℙ K (Fin (n + 1) → K))) :
    (projMatroid K (Fin (n + 1) → K)).rk X ≤ n + 1 :=
  (Matroid.rk_le_rank _ X).trans_eq (projMatroid_fin_rank_eq K n)

private lemma projGeom_rk_singleton {V : Type*} [AddCommGroup V] [Module K V] (A : ℙ K V) :
    (projMatroid K V).rk {A} = 1 := by
  have hind : (projMatroid K V).Indep {A} := by
    unfold projMatroid
    rw [Matroid.vectorMatroid_indep_iff]
    exact ⟨Set.subset_univ _, LinearIndepOn.singleton A.rep_ne_zero⟩
  rw [hind.rk_eq_ncard, Set.ncard_singleton]

private lemma projGeom_rk_pair {V : Type*} [AddCommGroup V] [Module K V]
    {A B : ℙ K V} (hAB : A ≠ B) :
    (projMatroid K V).rk {A, B} = 2 := by
  have hind : (projMatroid K V).Indep {A, B} := by
    unfold projMatroid
    rw [Matroid.vectorMatroid_indep_iff_linearIndepOn]
    refine ⟨Set.subset_univ _, ?_⟩
    rw [linearIndepOn_insert (Set.mem_singleton_iff.not.mpr hAB)]
    refine ⟨LinearIndepOn.singleton B.rep_ne_zero, fun hmem ↦ hAB ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Set.image_singleton ▸ hmem)
    simpa only [Projectivization.mk_rep] using
      (Projectivization.mk_eq_mk_iff' K A.rep B.rep A.rep_ne_zero B.rep_ne_zero).mpr ⟨c, hc⟩
  rw [hind.rk_eq_ncard, Set.ncard_pair hAB]

private lemma projGeom_rep_add_ne_zero {V : Type*} [AddCommGroup V] [Module K V]
    {A B : ℙ K V} (hAB : A ≠ B) : A.rep + B.rep ≠ 0 := by
  intro hsum
  have hA : (-1 : K) • B.rep = A.rep := by
    rw [neg_one_smul]
    exact (eq_neg_of_add_eq_zero_left hsum).symm
  have hmk := (Projectivization.mk_eq_mk_iff' K A.rep B.rep A.rep_ne_zero B.rep_ne_zero).mpr
    ⟨(-1 : K), hA⟩
  simp only [Projectivization.mk_rep] at hmk
  exact hAB hmk

private lemma projGeom_mk_add_ne_left {V : Type*} [AddCommGroup V] [Module K V]
    {A B : ℙ K V} (hAB : A ≠ B) :
    Projectivization.mk K (A.rep + B.rep) (projGeom_rep_add_ne_zero K hAB) ≠ A := by
  intro heq
  have heq' : Projectivization.mk K (A.rep + B.rep) (projGeom_rep_add_ne_zero K hAB) =
      Projectivization.mk K A.rep A.rep_ne_zero := heq.trans (Projectivization.mk_rep A).symm
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff' K (A.rep + B.rep) A.rep
      (projGeom_rep_add_ne_zero K hAB) A.rep_ne_zero).mp heq'
  have hB : (c - 1) • A.rep = B.rep := by
    rw [sub_smul, one_smul]
    exact (eq_sub_of_add_eq' hc.symm).symm
  have hmk := (Projectivization.mk_eq_mk_iff' K B.rep A.rep B.rep_ne_zero A.rep_ne_zero).mpr
    ⟨c - 1, hB⟩
  simp only [Projectivization.mk_rep] at hmk
  exact hAB hmk.symm

private lemma projGeom_mk_add_ne_right {V : Type*} [AddCommGroup V] [Module K V]
    {A B : ℙ K V} (hAB : A ≠ B) :
    Projectivization.mk K (A.rep + B.rep) (projGeom_rep_add_ne_zero K hAB) ≠ B := by
  intro heq
  have heq' : Projectivization.mk K (A.rep + B.rep) (projGeom_rep_add_ne_zero K hAB) =
      Projectivization.mk K B.rep B.rep_ne_zero := heq.trans (Projectivization.mk_rep B).symm
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff' K (A.rep + B.rep) B.rep
      (projGeom_rep_add_ne_zero K hAB) B.rep_ne_zero).mp heq'
  have hA : (c - 1) • B.rep = A.rep := by
    rw [sub_smul, one_smul]
    exact (eq_sub_of_add_eq hc.symm).symm
  have hmk := (Projectivization.mk_eq_mk_iff' K A.rep B.rep A.rep_ne_zero B.rep_ne_zero).mpr
    ⟨c - 1, hA⟩
  simp only [Projectivization.mk_rep] at hmk
  exact hAB hmk

private lemma projGeom_rk_insert_of_mem_span {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (X : Set (ℙ K V)) {J : ℙ K V}
    (hJ : J.rep ∈ span K (Projectivization.rep '' X)) :
    (projMatroid K V).rk (insert J X) = (projMatroid K V).rk X := by
  rw [projMatroid_rk_eq_finrank, projMatroid_rk_eq_finrank]
  have hspan : span K (Projectivization.rep '' insert J X) =
      span K (Projectivization.rep '' X) := by
    rw [Set.image_insert_eq]
    exact Submodule.span_insert_eq_span hJ
  rw [hspan]

private lemma stdBasisPoint_ne_zero (i : Fin 4) : (Pi.single i (1 : K) : Fin 4 → K) ≠ 0 := by
  intro h
  have := congr_fun h i
  simp at this

private noncomputable def stdBasisPoint (i : Fin 4) : ℙ K (Fin 4 → K) :=
  Projectivization.mk K (Pi.single i (1 : K)) (stdBasisPoint_ne_zero K i)

private lemma exists_ne_proj3 (A : ℙ K (Fin 4 → K)) : ∃ C : ℙ K (Fin 4 → K), C ≠ A := by
  by_cases h : stdBasisPoint K 0 = A
  · refine ⟨stdBasisPoint K 1, fun h1 ↦ ?_⟩
    have h01 : stdBasisPoint K 0 = stdBasisPoint K 1 := h.trans h1.symm
    obtain ⟨c, hc⟩ :=
      (Projectivization.mk_eq_mk_iff' K _ _
        (stdBasisPoint_ne_zero K 0) (stdBasisPoint_ne_zero K 1)).mp h01
    have hval := congr_fun hc 0
    simp at hval
  · exact ⟨stdBasisPoint K 0, h⟩

private lemma projSpace3D_three_points (A B : ℙ K (Fin 4 → K)) :
    let M := projMatroid K (Fin 4 → K)
    ∃ C : ℙ K (Fin 4 → K),
      M.rk {x | x ∈ [A, B, C]} = 2 ∧ M.rk {x | x ∈ [B, C]} = 2 ∧ M.rk {x | x ∈ [A, C]} = 2 := by
  intro M
  by_cases hAB : A = B
  · subst hAB
    obtain ⟨C, hCA⟩ := exists_ne_proj3 K A
    refine ⟨C, ?_, ?_, ?_⟩
    · have hset : ({x | x ∈ [A, A, C]} : Set (ℙ K (Fin 4 → K))) = {A, C} := by ext x; simp
      rw [hset]
      exact projGeom_rk_pair K hCA.symm
    · have hset : ({x | x ∈ [A, C]} : Set (ℙ K (Fin 4 → K))) = {A, C} := by ext x; simp
      rw [hset]
      exact projGeom_rk_pair K hCA.symm
    · have hset : ({x | x ∈ [A, C]} : Set (ℙ K (Fin 4 → K))) = {A, C} := by ext x; simp
      rw [hset]
      exact projGeom_rk_pair K hCA.symm
  · let C := Projectivization.mk K (A.rep + B.rep) (projGeom_rep_add_ne_zero K hAB)
    have hCA : C ≠ A := projGeom_mk_add_ne_left K hAB
    have hCB : C ≠ B := projGeom_mk_add_ne_right K hAB
    obtain ⟨c, hc⟩ :=
      Projectivization.exists_smul_eq_mk_rep K (A.rep + B.rep) (projGeom_rep_add_ne_zero K hAB)
    have hCspan : C.rep ∈ span K (Projectivization.rep '' ({A, B} : Set (ℙ K (Fin 4 → K)))) := by
      rw [show C.rep = (c : K) • (A.rep + B.rep) from hc.symm]
      refine Submodule.smul_mem _ (c : K) (Submodule.add_mem _ ?_ ?_)
      · exact Submodule.subset_span ⟨A, by simp, rfl⟩
      · exact Submodule.subset_span ⟨B, by simp, rfl⟩
    refine ⟨C, ?_, ?_, ?_⟩
    · have hset : ({x | x ∈ [A, B, C]} : Set (ℙ K (Fin 4 → K))) = insert C {A, B} := by
        ext x; simp; tauto
      rw [hset, projGeom_rk_insert_of_mem_span K {A, B} hCspan]
      exact projGeom_rk_pair K hAB
    · have hset : ({x | x ∈ [B, C]} : Set (ℙ K (Fin 4 → K))) = {B, C} := by ext x; simp
      rw [hset]
      exact projGeom_rk_pair K hCB.symm
    · have hset : ({x | x ∈ [A, C]} : Set (ℙ K (Fin 4 → K))) = {A, C} := by ext x; simp
      rw [hset]
      exact projGeom_rk_pair K hCA.symm

private lemma projSpace3D_rk_inter (A B C D : ℙ K (Fin 4 → K))
    (h4 : (projMatroid K (Fin 4 → K)).rk {x | x ∈ [A, B, C, D]} ≤ 3) :
    let M := projMatroid K (Fin 4 → K)
    ∃ J : ℙ K (Fin 4 → K),
      M.rk {x | x ∈ [A, B, J]} = 2 ∧ M.rk {x | x ∈ [C, D, J]} = 2 := by
  intro M
  by_cases hAB : A = B
  · subst hAB
    by_cases hCD : C = D
    · subst hCD
      obtain ⟨J, _, hCJ, hAJ⟩ := projSpace3D_three_points K A C
      refine ⟨J, ?_, ?_⟩
      · have h1 : ({x | x ∈ [A, A, J]} : Set (ℙ K (Fin 4 → K))) = {x | x ∈ [A, J]} := by
          ext x; simp
        rw [h1]; exact hAJ
      · have h2 : ({x | x ∈ [C, C, J]} : Set (ℙ K (Fin 4 → K))) = {x | x ∈ [C, J]} := by
          ext x; simp
        rw [h2]; exact hCJ
    · by_cases hAC : A = C
      · refine ⟨D, ?_, ?_⟩
        · have h1 : ({x | x ∈ [A, A, D]} : Set (ℙ K (Fin 4 → K))) = {A, D} := by ext x; simp
          rw [h1]; exact projGeom_rk_pair K (hAC ▸ hCD)
        · have h2 : ({x | x ∈ [C, D, D]} : Set (ℙ K (Fin 4 → K))) = {C, D} := by ext x; simp
          rw [h2]; exact projGeom_rk_pair K hCD
      · refine ⟨C, ?_, ?_⟩
        · have h1 : ({x | x ∈ [A, A, C]} : Set (ℙ K (Fin 4 → K))) = {A, C} := by ext x; simp
          rw [h1]; exact projGeom_rk_pair K hAC
        · have h2 : ({x | x ∈ [C, D, C]} : Set (ℙ K (Fin 4 → K))) = {C, D} := by
            ext x; simp; tauto
          rw [h2]; exact projGeom_rk_pair K hCD
  · by_cases hCD : C = D
    · subst hCD
      by_cases hCA : C = A
      · refine ⟨B, ?_, ?_⟩
        · have h1 : ({x | x ∈ [A, B, B]} : Set (ℙ K (Fin 4 → K))) = {A, B} := by ext x; simp
          rw [h1]; exact projGeom_rk_pair K hAB
        · have h2 : ({x | x ∈ [C, C, B]} : Set (ℙ K (Fin 4 → K))) = {C, B} := by ext x; simp
          rw [h2]; exact projGeom_rk_pair K (hCA ▸ hAB)
      · refine ⟨A, ?_, ?_⟩
        · have h1 : ({x | x ∈ [A, B, A]} : Set (ℙ K (Fin 4 → K))) = {A, B} := by
            ext x; simp; tauto
          rw [h1]; exact projGeom_rk_pair K hAB
        · have h2 : ({x | x ∈ [C, C, A]} : Set (ℙ K (Fin 4 → K))) = {C, A} := by ext x; simp
          rw [h2]; exact projGeom_rk_pair K hCA
    · let U : Submodule K (Fin 4 → K) := span K (Projectivization.rep '' ({A, B} : Set _))
      let W : Submodule K (Fin 4 → K) := span K (Projectivization.rep '' ({C, D} : Set _))
      have hU : Module.finrank K U = 2 := by
        rw [← projMatroid_rk_eq_finrank]
        exact projGeom_rk_pair K hAB
      have hW : Module.finrank K W = 2 := by
        rw [← projMatroid_rk_eq_finrank]
        exact projGeom_rk_pair K hCD
      have hsup_eq : U ⊔ W =
          span K (Projectivization.rep '' ({x | x ∈ [A, B, C, D]} : Set _)) := by
        rw [← Submodule.span_union, ← Set.image_union]
        congr 2
        ext x
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          List.mem_cons, List.not_mem_nil, or_false]
        tauto
      have hsup_le : Module.finrank K ↥(U ⊔ W) ≤ 3 := by
        rw [hsup_eq, ← projMatroid_rk_eq_finrank]
        exact h4
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U W
      have hinf_pos : 0 < Module.finrank K ↥(U ⊓ W) := by omega
      have hinf_ne_bot : U ⊓ W ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hinf_pos
        omega
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne_bot
      let J := Projectivization.mk K v hv_ne
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv_ne
      have hJ_U : J.rep ∈ U := by
        rw [show J.rep = (c : K) • v from hc.symm]
        exact Submodule.smul_mem U (c : K) hv_mem.1
      have hJ_W : J.rep ∈ W := by
        rw [show J.rep = (c : K) • v from hc.symm]
        exact Submodule.smul_mem W (c : K) hv_mem.2
      refine ⟨J, ?_, ?_⟩
      · have hset : ({x | x ∈ [A, B, J]} : Set (ℙ K (Fin 4 → K))) = insert J {A, B} := by
          ext x; simp; tauto
        rw [hset, projGeom_rk_insert_of_mem_span K {A, B} hJ_U]
        exact projGeom_rk_pair K hAB
      · have hset : ({x | x ∈ [C, D, J]} : Set (ℙ K (Fin 4 → K))) = insert J {C, D} := by
          ext x; simp; tauto
        rw [hset, projGeom_rk_insert_of_mem_span K {C, D} hJ_W]
        exact projGeom_rk_pair K hCD

private lemma projSpace3D_lower_dim :
    (projMatroid K (Fin 4 → K)).rk
      {x | x ∈ [stdBasisPoint K 0, stdBasisPoint K 1, stdBasisPoint K 2, stdBasisPoint K 3]} =
      4 := by
  rw [projMatroid_rk_eq_finrank]
  have htop :
      span K (Projectivization.rep ''
        ({x | x ∈ [stdBasisPoint K 0, stdBasisPoint K 1, stdBasisPoint K 2,
          stdBasisPoint K 3]} : Set _)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hbasis : v = ∑ i : Fin 4, v i • (Pi.single i (1 : K) : Fin 4 → K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hbasis]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    obtain ⟨c, hc⟩ :=
      Projectivization.exists_smul_eq_mk_rep K (Pi.single i (1 : K) : Fin 4 → K)
        (stdBasisPoint_ne_zero K i)
    have hpi : (Pi.single i (1 : K) : Fin 4 → K) = (c⁻¹ : Kˣ) • (stdBasisPoint K i).rep := by
      change (Pi.single i (1 : K) : Fin 4 → K) =
        (c⁻¹ : Kˣ) • (Projectivization.mk K _ (stdBasisPoint_ne_zero K i)).rep
      rw [← hc, inv_smul_smul]
    rw [hpi]
    refine Submodule.smul_mem _ (v i) (Submodule.smul_mem _ (c⁻¹ : Kˣ).val ?_)
    refine Submodule.subset_span ⟨stdBasisPoint K i, ?_, rfl⟩
    fin_cases i <;> simp
  rw [htop, finrank_top, Module.finrank_fin_fun]

/-- Canonical 3-dimensional projective incidence rank space `PG(3, K)` on `ℙ K (Fin 4 → K)` over
any division ring `K`, built directly from `PaperLib`'s `Matroid.vectorMatroid`. -/
noncomputable def projSpace3D : ProjectiveRankSpace3D (ℙ K (Fin 4 → K)) where
  toListMatroid := ListMatroid.ofMatroid (projMatroid K (Fin 4 → K))
  rk_singleton_ge A := by
    change 1 ≤ (projMatroid K (Fin 4 → K)).rk {x | x ∈ [A]}
    have hset : ({x | x ∈ [A]} : Set (ℙ K (Fin 4 → K))) = {A} := by ext x; simp
    rw [hset, projGeom_rk_singleton]
  rk_couple_ge A B hAB := by
    change 2 ≤ (projMatroid K (Fin 4 → K)).rk {x | x ∈ [A, B]}
    have hset : ({x | x ∈ [A, B]} : Set (ℙ K (Fin 4 → K))) = {A, B} := by ext x; simp
    rw [hset, projGeom_rk_pair K hAB]
  rk_three_points_on_lines A B := projSpace3D_three_points K A B
  rk_inter A B C D h4 := projSpace3D_rk_inter K A B C D h4
  rk_lower_dim :=
    ⟨stdBasisPoint K 0, stdBasisPoint K 1, stdBasisPoint K 2, stdBasisPoint K 3,
      projSpace3D_lower_dim K⟩
  rk_upper_dim e := projMatroid_fin_rk_le K 3 {x | x ∈ e}

/-- Evaluation formula for `(projSpace3D K).rk`. -/
@[simp]
theorem projSpace3D_rk (l : List (ℙ K (Fin 4 → K))) :
    (projSpace3D K).rk l = (projMatroid K (Fin 4 → K)).rk {x | x ∈ l} := by
  rfl

/-- `projSpace3D K` evaluates rank as `Module.finrank` of the linear span of point
representatives. -/
theorem projSpace3D_rk_eq_finrank (l : List (ℙ K (Fin 4 → K))) :
    (projSpace3D K).rk l =
      Module.finrank K ↥(span K (Projectivization.rep '' {x | x ∈ l})) :=
  projMatroid_rk_eq_finrank K (Fin 4 → K) {x | x ∈ l}

end CanonicalModel

end Papers.arxiv_2107_05493
