module

/- Source paper attribution (adapted work):
   Adapted from: Mosarof Sarkar and Shubh N. Singh, "On certain semigroups of transformations with
   an invariant set", Asian-European Journal of Mathematics 2022, arXiv:2107.00726
   (publication date 2021-07-01), https://arxiv.org/abs/2107.00726.
   Copyright (c) 2021-2022 Mosarof Sarkar and Shubh N. Singh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2107_00726.GreenDichotomy

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Ideals and Kernel of $\overline{\Omega}(X, Y)$ (`arXiv:2107.00726`, Section 5)

Formalization of Section 5 of Mosarof Sarkar and Shubh N. Singh, *On certain semigroups of
transformations with an invariant set* (*Asian-European Journal of Mathematics* 2022,
`arXiv:2107.00726`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2107_00726.nonFullFiberCard_bounds`,
  `Papers.arxiv_2107_00726.nonFullFiberCard_comp_le_min_thm`: cardinal bounds and
  sub-multiplicativity of the non-full fiber count $n(\alpha)$ (Lemma 5.1).
- `Papers.arxiv_2107_00726.idealCard`,
  `Papers.arxiv_2107_00726.mem_idealCard_iff`,
  `Papers.arxiv_2107_00726.idealCard_nonempty_and_isTwoSidedIdeal`,
  `Papers.arxiv_2107_00726.iUnion_greenJ_idealCard_eq`: cardinal ideals $J(s, t)$,
  two-sided idealness, nonemptiness when $Y$ is infinite, and $\mathcal{J}$-class saturation
  (Lemmas 5.2 and 5.3).
- `Papers.arxiv_2107_00726.idealGen`,
  `Papers.arxiv_2107_00726.mem_idealGen_iff`,
  `Papers.arxiv_2107_00726.subset_idealGen`,
  `Papers.arxiv_2107_00726.idealGen_eq_greenJLE`,
  `Papers.arxiv_2107_00726.idealGen_nonempty_and_isTwoSidedIdeal`,
  `Papers.arxiv_2107_00726.idealGen_eq_of_isTwoSidedIdeal_thm`,
  `Papers.arxiv_2107_00726.isTwoSidedIdeal_surjectiveInvariantEndOp_iff`,
  `Papers.arxiv_2107_00726.isTwoSidedIdeal_surjectiveEndOp_iff`: partition-generated ideals
  $J(F)$ and full two-sided ideal classifications for $\overline{\Omega}(X, Y)$ and $\Omega(X)$
  (Lemmas 5.4 and 5.5, Theorem 5.6, Corollary 5.7).
- `Papers.arxiv_2107_00726.kernel_surjectiveInvariantEndOp_eq`,
  `Papers.arxiv_2107_00726.kernel_surjectiveEndOp_eq`: minimal ideal and kernel theorems for
  $\overline{\Omega}(X, Y)$ ($J(0, 0)$ when $Y$ is infinite) and $\Omega(X)$
  ($\{\alpha \mid n(\alpha) = 0\}$ when $X$ is infinite) (Theorem 5.8, Corollary 5.9).
- `Papers.arxiv_2107_00726.intendedDomain_natPos_kernel_proper`: concrete nonemptiness and
  properness check for the kernel on $\mathbb{N}$ with $Y = \{n \in \mathbb{N} \mid 0 < n\}$.

## Source correspondence

- `main.tex` (`arXiv:2107.00726`):
  - Notation (lines 753–754): `Semigroup.nonFullFiberSet`, `Semigroup.nonFullFiberCard`,
    `nonFullFiberCard_bounds`
  - Lemma 5.1 (``, lines 757–765): `nonFullFiberCard_comp_le_min_thm`
  - Definition & Lemma 5.2 (``, lines 769–786):
    `idealCard`, `mem_idealCard_iff`, `idealCard_nonempty_and_isTwoSidedIdeal`
  - Lemma 5.3 (unlabelled, lines 789–805): `iUnion_greenJ_idealCard_eq`
  - Definition (lines 811–823): `idealGen`, `mem_idealGen_iff`, `subset_idealGen`
  - Lemma 5.4 (``, lines 827–850): `idealGen_nonempty_and_isTwoSidedIdeal`
  - Lemma 5.5 (``, lines 856–862): `idealGen_eq_of_isTwoSidedIdeal_thm`
  - Theorem 5.6 (``, lines 869–871):
    `isTwoSidedIdeal_surjectiveInvariantEndOp_iff`
  - Corollary 5.7 (``, lines 877–888):
    `isTwoSidedIdeal_surjectiveEndOp_iff`
  - Theorem 5.8 (``, lines 895–905): `kernel_surjectiveInvariantEndOp_eq`
  - Corollary 5.9 (unlabelled, lines 915–918): `kernel_surjectiveEndOp_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_00726

open Semigroup

section NonFullFibers

/-- For any `α : surjectiveEndOp A`, the non-full fiber count satisfies
`0 ≤ nonFullFiberCard α.1.unop ≤ Cardinal.mk A`. -/
theorem nonFullFiberCard_bounds (A : Type*) (α : surjectiveEndOp A) :
    0 ≤ nonFullFiberCard α.1.unop ∧ nonFullFiberCard α.1.unop ≤ Cardinal.mk A :=
  ⟨zero_le, nonFullFiberCard_le α.1.unop⟩

/-- Lemma 5.1: sub-multiplicativity of the non-full fiber count under composition in
`surjectiveEndOp A`: `n(α * β) ≤ min (n α) (n β)`. -/
theorem nonFullFiberCard_comp_le_min_thm {A : Type*} (α β : surjectiveEndOp A) :
    nonFullFiberCard (α * β : surjectiveEndOp A).1.unop ≤
      min (nonFullFiberCard α.1.unop) (nonFullFiberCard β.1.unop) := by
  refine le_min ?_ ?_
  · have hsub : nonFullFiberSet (α * β : surjectiveEndOp A).1.unop ⊆
        β.1.unop '' nonFullFiberSet α.1.unop := fun y hy ↦ by
      obtain ⟨x, hx⟩ := β.2 y
      refine ⟨x, ?_, hx⟩
      have hsub_pre : α.1.unop ⁻¹' {x} ⊆ (α * β : surjectiveEndOp A).1.unop ⁻¹' {y} :=
        fun z hz ↦ by
          change β.1.unop (α.1.unop z) = y
          rw [hz, hx]
      exact (Cardinal.mk_le_mk_of_subset hsub_pre).trans_lt hy
    exact (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_image_le
  · have hsub : nonFullFiberSet (α * β : surjectiveEndOp A).1.unop ⊆
        nonFullFiberSet β.1.unop := fun y hy ↦ by
      have hcard_le : Cardinal.mk ↑(β.1.unop ⁻¹' {y}) ≤
          Cardinal.mk ↑((α * β : surjectiveEndOp A).1.unop ⁻¹' {y}) := by
        let φ : ↑((α * β : surjectiveEndOp A).1.unop ⁻¹' {y}) → ↑(β.1.unop ⁻¹' {y}) :=
          fun ⟨z, hz⟩ ↦ ⟨α.1.unop z, hz⟩
        refine Cardinal.mk_le_of_surjective (f := φ) fun ⟨w, hw⟩ ↦ ?_
        obtain ⟨z, rfl⟩ := α.2 w
        exact ⟨⟨z, hw⟩, rfl⟩
      exact hcard_le.trans_lt hy
    exact Cardinal.mk_le_mk_of_subset hsub

end NonFullFibers

section IdealClassification

private lemma image_eq_self_of_surjectiveEndOp_ideals {X : Type*} {Y : Set X}
    (γ : surjectiveEndOp Y) {h : X → X}
    (hh : ∀ x : X, ∀ hx : x ∈ Y, h x = (γ.1.unop ⟨x, hx⟩).1) : h '' Y = Y := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hh x hx]
    exact (γ.1.unop ⟨x, hx⟩).2
  · obtain ⟨⟨x, hx⟩, hxy⟩ := γ.2 ⟨y, hy⟩
    exact ⟨x, hx, (hh x hx).trans (congrArg Subtype.val hxy)⟩

/-- The cardinal subset $J(s, t) = \{\alpha \in \overline{\Omega}(X, Y) \mid
n(\alpha_{\upharpoonright_Y}) \le s \wedge \lvert \mathrm{range}(\alpha) \setminus Y \rvert
\le t\}$. -/
@[expose] def idealCard (X : Type*) (Y : Set X) (s t : Cardinal) :
    Set (surjectiveInvariantEndOp X Y) :=
  {α : surjectiveInvariantEndOp X Y |
    nonFullFiberCard (surjectiveInvariantEndOp.restrictHom α).1.unop ≤ s ∧
      Cardinal.mk ↥(Set.range α.1.unop \ Y) ≤ t}

/-- Definitional unfolding of `Papers.arxiv_2107_00726.idealCard`. -/
lemma idealCard_def (X : Type*) (Y : Set X) (s t : Cardinal) :
    idealCard X Y s t =
      {α : surjectiveInvariantEndOp X Y |
        nonFullFiberCard (surjectiveInvariantEndOp.restrictHom α).1.unop ≤ s ∧
          Cardinal.mk ↥(Set.range α.1.unop \ Y) ≤ t} := rfl

/-- Membership characterization for `Papers.arxiv_2107_00726.idealCard`. -/
@[grind =] theorem mem_idealCard_iff {X : Type*} {Y : Set X} {s t : Cardinal}
    {α : surjectiveInvariantEndOp X Y} :
    α ∈ idealCard X Y s t ↔
      nonFullFiberCard (surjectiveInvariantEndOp.restrictHom α).1.unop ≤ s ∧
        Cardinal.mk ↥(Set.range α.1.unop \ Y) ≤ t := Iff.rfl

/-- Lemma 5.2: when `Y` is infinite, `idealCard X Y s t` ($J(s, t)$) is a nonempty two-sided
ideal of `surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$) for all cardinals `s, t`. -/
theorem idealCard_nonempty_and_isTwoSidedIdeal {X : Type*} {Y : Set X} (hY : Y.Infinite)
    (s t : Cardinal) :
    (idealCard X Y s t).Nonempty ∧ IsTwoSidedIdeal (idealCard X Y s t) := by
  classical
  refine ⟨?_, ⟨fun u α ⟨hn, hcard⟩ ↦ ⟨?_, ?_⟩, fun α v ⟨hn, hcard⟩ ↦ ⟨?_, ?_⟩⟩⟩
  · have : Infinite Y := Set.infinite_coe_iff.mpr hY
    obtain ⟨γ, hγ⟩ := exists_surjectiveEndOp_forall_mk_fiber_eq (X := Y)
    let y₀ : Y := Classical.arbitrary Y
    let f : X → X := fun x ↦ if hx : x ∈ Y then (γ.1.unop ⟨x, hx⟩).1 else y₀.1
    have hf_img : f '' Y = Y :=
      image_eq_self_of_surjectiveEndOp_ideals γ fun x hx ↦ by simp only [f, dite_eq_left hx]
    let α : surjectiveInvariantEndOp X Y := mkSurjectiveInvariantEndOp f hf_img
    refine ⟨α, mem_idealCard_iff.mpr ⟨?_, ?_⟩⟩
    · have hres : surjectiveInvariantEndOp.restrictHom α = γ :=
        surjectiveEndOp_ext fun ⟨x, hx⟩ ↦ Subtype.ext (by
          simp only [surjectiveInvariantEndOp.restrictHom_apply_unop, α,
            mkSurjectiveInvariantEndOp_unop, f, dite_eq_left hx])
      rw [hres, nonFullFiberCard_def]
      have hemp : nonFullFiberSet γ.1.unop = ∅ := by
        ext y
        simp only [mem_nonFullFiberSet_iff, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hγ y).ge
      rw [hemp, Cardinal.mk_eq_zero]
      exact zero_le
    · have hemp : Set.range α.1.unop \ Y = ∅ := Set.sdiff_eq_empty.mpr (by
        rintro _ ⟨x, rfl⟩
        by_cases hx : x ∈ Y
        · simp only [α, mkSurjectiveInvariantEndOp_unop, f, dite_eq_left hx]
          exact (γ.1.unop ⟨x, hx⟩).2
        · simp only [α, mkSurjectiveInvariantEndOp_unop, f, hx, ↓reduceDIte]
          exact y₀.2)
      rw [hemp, Cardinal.mk_eq_zero]
      exact zero_le
  · change nonFullFiberCard (surjectiveInvariantEndOp.restrictHom (u * α)).1.unop ≤ s
    rw [map_mul]
    exact (nonFullFiberCard_comp_le_min_thm _ _).trans ((min_le_right _ _).trans hn)
  · have hsub : Set.range (u * α : surjectiveInvariantEndOp X Y).1.unop \ Y ⊆
        Set.range α.1.unop \ Y := fun z ⟨⟨x, hx⟩, hzY⟩ ↦ ⟨⟨u.1.unop x, hx⟩, hzY⟩
    exact (Cardinal.mk_le_mk_of_subset hsub).trans hcard
  · change nonFullFiberCard (surjectiveInvariantEndOp.restrictHom (α * v)).1.unop ≤ s
    rw [map_mul]
    exact (nonFullFiberCard_comp_le_min_thm _ _).trans ((min_le_left _ _).trans hn)
  · have hsub : Set.range (α * v : surjectiveInvariantEndOp X Y).1.unop \ Y ⊆
        v.1.unop '' (Set.range α.1.unop \ Y) := fun z ⟨⟨x, hx⟩, hzY⟩ ↦ by
      have hαx : α.1.unop x ∉ Y := fun hmem ↦ hzY (by
        have hv_mem := (surjectiveInvariantEndOp_le_invariantEndOp X Y v.2) hmem
        exact hx ▸ hv_mem)
      exact ⟨α.1.unop x, ⟨⟨x, rfl⟩, hαx⟩, hx⟩
    exact ((Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_image_le).trans hcard

/-- Lemma 5.3: each cardinal ideal `idealCard X Y s t` ($J(s, t)$) is a union of
$\mathcal{J}$-classes in `surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$). -/
theorem iUnion_greenJ_idealCard_eq (X : Type*) (Y : Set X) (s t : Cardinal) :
    (⋃ α ∈ idealCard X Y s t, {β : surjectiveInvariantEndOp X Y | GreenJ α β}) =
      idealCard X Y s t := by
  classical
  ext β
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  refine ⟨fun ⟨α, hα, hJ⟩ ↦ mem_idealCard_iff.mpr ⟨?_, ?_⟩,
    fun hβ ↦ ⟨β, hβ, GreenJ.refl β⟩⟩
  · obtain ⟨_, ⟨P, hP, hsumP⟩, ⟨Q, hQ, hsumQ⟩⟩ := greenJ_surjectiveInvariantEndOp_iff.mp hJ
    let rα := (surjectiveInvariantEndOp.restrictHom α).1.unop
    let rβ := (surjectiveInvariantEndOp.restrictHom β).1.unop
    have hle : ∀ {f g : Function.End Y} {R : Y → Set Y}, IsIndexedPartition R →
        (∀ y : Y, Cardinal.sum (fun w : R y ↦ Cardinal.mk ↑(g ⁻¹' {w.1})) ≤
          Cardinal.mk ↑(f ⁻¹' {y})) →
        nonFullFiberCard f ≤ nonFullFiberCard g := by
      intro f g R hR hsumR
      have hsub : ∀ x ∈ nonFullFiberSet f, R x ⊆ nonFullFiberSet g := fun x hx w hw ↦ by
        rw [mem_nonFullFiberSet_iff] at hx ⊢
        have hw_le : Cardinal.mk ↑(g ⁻¹' {w}) ≤
            Cardinal.sum (fun u : R x ↦ Cardinal.mk ↑(g ⁻¹' {u.1})) :=
          Cardinal.le_sum (fun u : R x ↦ Cardinal.mk ↑(g ⁻¹' {u.1})) ⟨w, hw⟩
        exact (hw_le.trans (hsumR x)).trans_lt hx
      let φ : nonFullFiberSet f → nonFullFiberSet g := fun ⟨x, hx⟩ ↦
        ⟨(hR.1 x).some, hsub x hx (hR.1 x).some_mem⟩
      refine Cardinal.mk_le_of_injective (f := φ) fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq ↦ ?_
      have hw_eq : (hR.1 x₁).some = (hR.1 x₂).some := congrArg Subtype.val heq
      apply Subtype.ext
      by_contra hne
      exact Set.disjoint_left.mp (hR.2.1 hne) (hR.1 x₁).some_mem (hw_eq ▸ (hR.1 x₂).some_mem)
    have hcard_eq : nonFullFiberCard rβ = nonFullFiberCard rα :=
      le_antisymm (hle hQ hsumQ) (hle hP hsumP)
    exact hcard_eq ▸ (mem_idealCard_iff.mp hα).1
  · have hcard := (greenJ_surjectiveInvariantEndOp_iff.mp hJ).1
    exact hcard ▸ (mem_idealCard_iff.mp hα).2

/-- The subset $J(F)$ of `surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$) defined by
the partition-cardinal dominance condition over $F$. -/
@[expose] def idealGen {X : Type*} {Y : Set X} (F : Set (surjectiveInvariantEndOp X Y)) :
    Set (surjectiveInvariantEndOp X Y) :=
  {α : surjectiveInvariantEndOp X Y |
    ∃ β ∈ F,
      Cardinal.mk ↥(Set.range α.1.unop \ Y) ≤ Cardinal.mk ↥(Set.range β.1.unop \ Y) ∧
        ∃ P : Y → Set Y, IsIndexedPartition P ∧
          ∀ y : Y,
            Cardinal.sum (fun w : P y ↦
              Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {w.1})) ≤
              Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {y})}

/-- Definitional unfolding of `Papers.arxiv_2107_00726.idealGen`. -/
lemma idealGen_def {X : Type*} {Y : Set X} (F : Set (surjectiveInvariantEndOp X Y)) :
    idealGen F =
      {α : surjectiveInvariantEndOp X Y |
        ∃ β ∈ F,
          Cardinal.mk ↥(Set.range α.1.unop \ Y) ≤ Cardinal.mk ↥(Set.range β.1.unop \ Y) ∧
            ∃ P : Y → Set Y, IsIndexedPartition P ∧
              ∀ y : Y,
                Cardinal.sum (fun w : P y ↦
                  Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {w.1})) ≤
                  Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {y})} := rfl

/-- Membership characterization for `Papers.arxiv_2107_00726.idealGen`. -/
@[grind =] theorem mem_idealGen_iff {X : Type*} {Y : Set X}
    {F : Set (surjectiveInvariantEndOp X Y)} {α : surjectiveInvariantEndOp X Y} :
    α ∈ idealGen F ↔
      ∃ β ∈ F,
        Cardinal.mk ↥(Set.range α.1.unop \ Y) ≤ Cardinal.mk ↥(Set.range β.1.unop \ Y) ∧
          ∃ P : Y → Set Y, IsIndexedPartition P ∧
            ∀ y : Y,
              Cardinal.sum (fun w : P y ↦
                Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {w.1})) ≤
                Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {y}) := Iff.rfl

private lemma cardinal_sum_singleton_ideals.{u} {A : Type u} (f : A → Cardinal.{u}) (y : A) :
    Cardinal.sum (fun w : ({y} : Set A) ↦ f w.1) = f y := by
  have heq : Cardinal.sum (fun w : ({y} : Set A) ↦ f w.1) =
      Cardinal.mk (Σ w : ({y} : Set A), Quotient.out (f w.1)) := by
    rw [Cardinal.mk_sigma]
    exact congrArg Cardinal.sum (funext fun w ↦ (Cardinal.mk_out _).symm)
  let eqv : (Σ w : ({y} : Set A), Quotient.out (f w.1)) ≃ Quotient.out (f y) :=
    { toFun := fun ⟨⟨_, hw⟩, z⟩ ↦ (Set.mem_singleton_iff.mp hw) ▸ z
      invFun := fun z ↦ ⟨⟨y, rfl⟩, z⟩
      left_inv := fun ⟨⟨_, hw⟩, _⟩ ↦ by obtain rfl := Set.mem_singleton_iff.mp hw; rfl
      right_inv := fun _ ↦ rfl }
  rw [heq, Cardinal.mk_congr eqv, Cardinal.mk_out]

/-- Every subset `F` of `surjectiveInvariantEndOp X Y` is contained in `idealGen F` ($J(F)$). -/
theorem subset_idealGen {X : Type*} {Y : Set X} (F : Set (surjectiveInvariantEndOp X Y)) :
    F ⊆ idealGen F := fun α hα ↦
  ⟨α, hα, le_rfl, fun y ↦ {y}, isIndexedPartition_singleton Y, fun y ↦ by
    let fα : Y → Cardinal := fun w ↦
      Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {w})
    change Cardinal.sum (fun w : ({y} : Set Y) ↦ fα w.1) ≤ fα y
    rw [cardinal_sum_singleton_ideals fα y]⟩

/-- Equivalence between `idealGen F` and the $\le_{\mathcal{J}}$-downward closure of `F`. -/
theorem idealGen_eq_greenJLE {X : Type*} {Y : Set X}
    (F : Set (surjectiveInvariantEndOp X Y)) :
    idealGen F = {α : surjectiveInvariantEndOp X Y | ∃ β ∈ F, GreenJLE α β} := by
  ext α
  exact exists_congr fun β ↦ and_congr_right fun _ ↦
    exists_mul_mul_eq_surjectiveInvariantEndOp_iff.symm.trans greenJLE_monoid_iff.symm

private lemma isIndexedPartition_iUnion_fiber {Y : Type*} {P : Y → Set Y}
    (hP : IsIndexedPartition P) {g : Y → Y} (hg : Function.Surjective g) :
    IsIndexedPartition (fun y : Y ↦ ⋃ x ∈ g ⁻¹' {y}, P x) := by
  refine isIndexedPartition_iff.mpr
    ⟨fun y ↦ ?_, fun y₁ y₂ hne ↦ ?_, Set.eq_univ_of_forall fun w ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hg y
    obtain ⟨w, hw⟩ := hP.1 x
    exact ⟨w, Set.mem_iUnion₂.mpr ⟨x, hx, hw⟩⟩
  · refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    obtain ⟨x₁, hx₁, hw₁'⟩ := Set.mem_iUnion₂.mp hw₁
    obtain ⟨x₂, hx₂, hw₂'⟩ := Set.mem_iUnion₂.mp hw₂
    have hxe : x₁ ≠ x₂ := fun h ↦ hne ((hx₁ : g x₁ = y₁).symm.trans (h ▸ (hx₂ : g x₂ = y₂)))
    exact Set.disjoint_left.mp (hP.2.1 hxe) hw₁' hw₂'
  · obtain ⟨x, hx, -⟩ := hP.existsUnique w
    exact Set.mem_iUnion.mpr ⟨g x, Set.mem_iUnion₂.mpr ⟨x, rfl, hx⟩⟩

private lemma cardinal_sum_iUnion_fiber.{u} {Y : Type u} {P : Y → Set Y}
    (hP : IsIndexedPartition P) (g : Y → Y) (y : Y) (f : Y → Cardinal.{u}) :
    Cardinal.sum (fun w : ↑(⋃ x ∈ g ⁻¹' {y}, P x) ↦ f w.1) =
      Cardinal.sum (fun x : ↑(g ⁻¹' {y}) ↦ Cardinal.sum (fun w : P x.1 ↦ f w.1)) := by
  classical
  let Qy : Set Y := ⋃ x ∈ g ⁻¹' {y}, P x
  have h1 : Cardinal.sum (fun w : Qy ↦ f w.1) =
      Cardinal.mk (Σ w : Qy, Quotient.out (f w.1)) := by
    rw [Cardinal.mk_sigma]
    exact congrArg Cardinal.sum (funext fun w ↦ (Cardinal.mk_out _).symm)
  have h2 : Cardinal.sum (fun x : ↑(g ⁻¹' {y}) ↦ Cardinal.sum (fun w : P x.1 ↦ f w.1)) =
      Cardinal.mk (Σ x : ↑(g ⁻¹' {y}), Σ w : P x.1, Quotient.out (f w.1)) := by
    rw [Cardinal.mk_sigma]
    refine congrArg Cardinal.sum (funext fun x ↦ ?_)
    rw [Cardinal.mk_sigma]
    exact congrArg Cardinal.sum (funext fun w ↦ (Cardinal.mk_out _).symm)
  let toFun : (Σ w : Qy, Quotient.out (f w.1)) →
      (Σ x : ↑(g ⁻¹' {y}), Σ w : P x.1, Quotient.out (f w.1)) := fun ⟨⟨w, hw⟩, z⟩ ↦
    let hex := Set.mem_iUnion₂.mp hw
    let x := Classical.choose hex
    have hx : x ∈ g ⁻¹' {y} := Classical.choose (Classical.choose_spec hex)
    have hPx : w ∈ P x := Classical.choose_spec (Classical.choose_spec hex)
    ⟨⟨x, hx⟩, ⟨w, hPx⟩, z⟩
  let invFun : (Σ x : ↑(g ⁻¹' {y}), Σ w : P x.1, Quotient.out (f w.1)) →
      (Σ w : Qy, Quotient.out (f w.1)) := fun ⟨⟨x, hx⟩, ⟨w, hPx⟩, z⟩ ↦
    ⟨⟨w, Set.mem_iUnion₂.mpr ⟨x, hx, hPx⟩⟩, z⟩
  have hleft : ∀ p : Σ w : Qy, Quotient.out (f w.1), invFun (toFun p) = p := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  have hright : ∀ q : Σ x : ↑(g ⁻¹' {y}), Σ w : P x.1, Quotient.out (f w.1),
      toFun (invFun q) = q := by
    rintro ⟨⟨x, hx⟩, ⟨w, hPx⟩, z⟩
    have hmem : w ∈ Qy := Set.mem_iUnion₂.mpr ⟨x, hx, hPx⟩
    have hex := Set.mem_iUnion₂.mp hmem
    let x' := Classical.choose hex
    have hPx' : w ∈ P x' := Classical.choose_spec (Classical.choose_spec hex)
    have hxx : x' = x := (hP.existsUnique w).unique hPx' hPx
    have heq_sigma : ∀ {a₁ a₂ : ↑(g ⁻¹' {y})} (ha : a₁ = a₂) {b₁ : P a₁.1} {b₂ : P a₂.1}
        (hb : b₁.1 = b₂.1) {z₁ : Quotient.out (f b₁.1)} {z₂ : Quotient.out (f b₂.1)}
        (hz : z₁ ≍ z₂),
        (⟨a₁, b₁, z₁⟩ : Σ a : ↑(g ⁻¹' {y}), Σ b : P a.1, Quotient.out (f b.1)) =
        ⟨a₂, b₂, z₂⟩ := by
      rintro a₁ _ rfl b₁ _ hb z₁ z₂ hz
      obtain rfl := Subtype.ext hb
      obtain rfl := eq_of_heq hz
      rfl
    have hfst : (⟨x', Classical.choose (Classical.choose_spec hex)⟩ : ↑(g ⁻¹' {y})) = ⟨x, hx⟩ :=
      Subtype.ext hxx
    exact heq_sigma hfst rfl HEq.rfl
  rw [h1, h2]
  exact Cardinal.mk_congr ⟨toFun, invFun, hleft, hright⟩

private lemma cardinal_mk_preimage_comp.{u} {Y : Type u} (f g : Y → Y) (y : Y) :
    Cardinal.mk ↑((g ∘ f) ⁻¹' {y}) =
      Cardinal.sum (fun x : ↑(g ⁻¹' {y}) ↦ Cardinal.mk ↑(f ⁻¹' {x.1})) := by
  have hdisj : Pairwise fun x₁ x₂ : ↑(g ⁻¹' {y}) ↦ Disjoint (f ⁻¹' {x₁.1}) (f ⁻¹' {x₂.1}) :=
    fun x₁ x₂ hne ↦ Set.disjoint_left.mpr fun z h₁ h₂ ↦ hne (Subtype.ext (h₁.symm.trans h₂))
  have hunion : (⋃ x : ↑(g ⁻¹' {y}), f ⁻¹' {x.1}) = (g ∘ f) ⁻¹' {y} := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply,
      Subtype.exists]
    exact ⟨fun ⟨_, hx, hfz⟩ ↦ hfz.symm ▸ hx, fun hgf ↦ ⟨f z, hgf, rfl⟩⟩
  rw [← hunion, Cardinal.mk_iUnion_eq_sum_mk hdisj]

/-- Lemma 5.4: for every nonempty subset `F` of `surjectiveInvariantEndOp X Y`, `idealGen F`
($J(F)$) is a nonempty two-sided ideal of `surjectiveInvariantEndOp X Y`. -/
theorem idealGen_nonempty_and_isTwoSidedIdeal {X : Type*} {Y : Set X}
    {F : Set (surjectiveInvariantEndOp X Y)} (hF : F.Nonempty) :
    (idealGen F).Nonempty ∧ IsTwoSidedIdeal (idealGen F) := by
  refine ⟨hF.mono (subset_idealGen F), ⟨?_, ?_⟩⟩
  · rintro u α ⟨β, hβ, hcard, P, hP, hsum⟩
    refine ⟨β, hβ, ?_, P, hP, fun y ↦ ?_⟩
    · have hsub : Set.range (u * α : surjectiveInvariantEndOp X Y).1.unop \ Y ⊆
          Set.range α.1.unop \ Y := fun z ⟨⟨x, hx⟩, hzY⟩ ↦ ⟨⟨u.1.unop x, hx⟩, hzY⟩
      exact (Cardinal.mk_le_mk_of_subset hsub).trans hcard
    · let ru := (surjectiveInvariantEndOp.restrictHom u).1.unop
      let rα := (surjectiveInvariantEndOp.restrictHom α).1.unop
      have hcomp : (surjectiveInvariantEndOp.restrictHom (u * α)).1.unop = rα ∘ ru := by
        rw [map_mul]
        rfl
      have hcard_le : Cardinal.mk ↑(rα ⁻¹' {y}) ≤
          Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom (u * α)).1.unop ⁻¹' {y}) := by
        rw [hcomp]
        let φ : ↑((rα ∘ ru) ⁻¹' {y}) → ↑(rα ⁻¹' {y}) := fun ⟨z, hz⟩ ↦ ⟨ru z, hz⟩
        refine Cardinal.mk_le_of_surjective (f := φ) fun ⟨w, hw⟩ ↦ ?_
        obtain ⟨z, rfl⟩ := (surjectiveInvariantEndOp.restrictHom u).2 w
        exact ⟨⟨z, hw⟩, rfl⟩
      exact (hsum y).trans hcard_le
  · rintro α v ⟨β, hβ, hcard, P, hP, hsum⟩
    let rα := (surjectiveInvariantEndOp.restrictHom α).1.unop
    let rβ := (surjectiveInvariantEndOp.restrictHom β).1.unop
    let rv := (surjectiveInvariantEndOp.restrictHom v).1.unop
    let Q : Y → Set Y := fun y ↦ ⋃ x ∈ rv ⁻¹' {y}, P x
    refine ⟨β, hβ, ?_, Q,
      isIndexedPartition_iUnion_fiber hP (surjectiveInvariantEndOp.restrictHom v).2,
      fun y ↦ ?_⟩
    · have hsub : Set.range (α * v : surjectiveInvariantEndOp X Y).1.unop \ Y ⊆
          v.1.unop '' (Set.range α.1.unop \ Y) := fun z ⟨⟨x, hx⟩, hzY⟩ ↦ by
        have hαx : α.1.unop x ∉ Y := fun hmem ↦ hzY (by
          have hv_mem := (surjectiveInvariantEndOp_le_invariantEndOp X Y v.2) hmem
          exact hx ▸ hv_mem)
        exact ⟨α.1.unop x, ⟨⟨x, rfl⟩, hαx⟩, hx⟩
      exact ((Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_image_le).trans hcard
    · have hcomp : (surjectiveInvariantEndOp.restrictHom (α * v)).1.unop = rv ∘ rα := by
        rw [map_mul]
        rfl
      have hsumQ : Cardinal.sum (fun w : Q y ↦ Cardinal.mk ↑(rβ ⁻¹' {w.1})) =
          Cardinal.sum (fun x : ↑(rv ⁻¹' {y}) ↦
            Cardinal.sum (fun w : P x.1 ↦ Cardinal.mk ↑(rβ ⁻¹' {w.1}))) :=
        cardinal_sum_iUnion_fiber hP rv y (fun w ↦ Cardinal.mk ↑(rβ ⁻¹' {w}))
      have hle_sum : Cardinal.sum (fun x : ↑(rv ⁻¹' {y}) ↦
            Cardinal.sum (fun w : P x.1 ↦ Cardinal.mk ↑(rβ ⁻¹' {w.1}))) ≤
          Cardinal.sum (fun x : ↑(rv ⁻¹' {y}) ↦ Cardinal.mk ↑(rα ⁻¹' {x.1})) :=
        Cardinal.sum_le_sum _ _ fun x ↦ hsum x.1
      rw [hsumQ, hcomp, cardinal_mk_preimage_comp rα rv y]
      exact hle_sum

/-- Lemma 5.5: every two-sided ideal `F` of `surjectiveInvariantEndOp X Y` satisfies
`F = idealGen F`. -/
theorem idealGen_eq_of_isTwoSidedIdeal_thm {X : Type*} {Y : Set X}
    {F : Set (surjectiveInvariantEndOp X Y)} (hF : IsTwoSidedIdeal F) :
    F = idealGen F := by
  refine Set.Subset.antisymm (subset_idealGen F) (fun α ⟨β, hβ, hcard, hP⟩ ↦ ?_)
  obtain ⟨u, v, huv⟩ := exists_mul_mul_eq_surjectiveInvariantEndOp_iff.mpr ⟨hcard, hP⟩
  exact huv ▸ hF.mul_right (hF.mul_left u hβ) v

/-- Theorem 5.6: a subset `I` of `surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$) is a
nonempty two-sided ideal if and only if `I = idealGen F` for some nonempty subset `F`. -/
theorem isTwoSidedIdeal_surjectiveInvariantEndOp_iff {X : Type*} {Y : Set X}
    {I : Set (surjectiveInvariantEndOp X Y)} :
    I.Nonempty ∧ IsTwoSidedIdeal I ↔
      ∃ F : Set (surjectiveInvariantEndOp X Y), F.Nonempty ∧ I = idealGen F := by
  refine ⟨fun ⟨hI_ne, hI⟩ ↦ ⟨I, hI_ne, idealGen_eq_of_isTwoSidedIdeal_thm hI⟩, ?_⟩
  rintro ⟨F, hF_ne, rfl⟩
  exact idealGen_nonempty_and_isTwoSidedIdeal hF_ne

private lemma isTwoSidedIdeal_preimage_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (I : Set T) : IsTwoSidedIdeal (e ⁻¹' I) ↔ IsTwoSidedIdeal I := by
  refine ⟨fun h ↦ ?_, fun hI ↦ hI.preimage e.toMulHom⟩
  have hpre : e.symm ⁻¹' (e ⁻¹' I) = I := by
    ext x
    simp only [Set.mem_preimage, e.apply_symm_apply]
  exact hpre ▸ h.preimage e.symm.toMulHom

private lemma isIndexedPartition_congr_equiv {A B : Type*} (φ : A ≃ B) (P : A → Set A) :
    IsIndexedPartition P ↔ IsIndexedPartition (fun b : B ↦ φ '' P (φ.symm b)) := by
  refine ⟨fun hP ↦ isIndexedPartition_iff.mpr ⟨fun b ↦ ?_, fun b₁ b₂ hne ↦ ?_, ?_⟩,
    fun hQ ↦ isIndexedPartition_iff.mpr ⟨fun a ↦ ?_, fun a₁ a₂ hne ↦ ?_, ?_⟩⟩
  · exact (hP.1 (φ.symm b)).image φ
  · refine Set.disjoint_left.mpr fun _ ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩ ↦ ?_
    exact Set.disjoint_left.mp (hP.2.1 (fun h ↦ hne (φ.symm.injective h)))
      ha₁ ((φ.injective (h₁.trans h₂.symm)) ▸ ha₂)
  · refine Set.eq_univ_of_forall fun b ↦ ?_
    obtain ⟨a, ha, -⟩ := hP.existsUnique (φ.symm b)
    rw [← φ.symm_apply_apply a] at ha
    exact Set.mem_iUnion.mpr ⟨φ a, φ.symm b, ha, φ.apply_symm_apply b⟩
  · obtain ⟨y, x, hx, _⟩ := hQ.1 (φ a)
    rw [φ.symm_apply_apply] at hx
    exact ⟨x, hx⟩
  · refine Set.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
    have hdisj := hQ.2.1 (show φ a₁ ≠ φ a₂ from fun h ↦ hne (φ.injective h))
    have hm₁ : φ a ∈ φ '' P (φ.symm (φ a₁)) :=
      ⟨a, by simpa only [φ.symm_apply_apply] using ha₁, rfl⟩
    have hm₂ : φ a ∈ φ '' P (φ.symm (φ a₂)) :=
      ⟨a, by simpa only [φ.symm_apply_apply] using ha₂, rfl⟩
    exact Set.disjoint_left.mp hdisj hm₁ hm₂
  · refine Set.eq_univ_of_forall fun a ↦ ?_
    have ha : φ a ∈ ⋃ b : B, φ '' P (φ.symm b) := hQ.2.2 ▸ Set.mem_univ (φ a)
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp ha
    obtain ⟨a', ha', hfa⟩ := hb
    exact Set.mem_iUnion.mpr ⟨φ.symm b, (φ.injective hfa) ▸ ha'⟩

private def restrictHom_univ_fiber_equiv {X : Type*} (α' : surjectiveInvariantEndOp X Set.univ)
    (y : X) :
    ↥((surjectiveInvariantEndOp.restrictHom α').1.unop ⁻¹' {(Equiv.Set.univ X).symm y}) ≃
      ↥((surjectiveInvariantEndOpUnivMulEquiv X α').1.unop ⁻¹' {y}) :=
  { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩
    invFun := fun ⟨x, hx⟩ ↦ ⟨⟨x, Set.mem_univ x⟩, Subtype.ext hx⟩
    left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
    right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma cardinal_sum_image_restrictHom_univ {X : Type*}
    (β' : surjectiveInvariantEndOp X Set.univ) (S : Set ↥(Set.univ : Set X)) :
    Cardinal.sum (fun w : ↥((Equiv.Set.univ X) '' S) ↦
        Cardinal.mk ↑((surjectiveInvariantEndOpUnivMulEquiv X β').1.unop ⁻¹' {w.1})) =
      Cardinal.sum (fun w : S ↦
        Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β').1.unop ⁻¹' {w.1})) := by
  let φ : ↥(Set.univ : Set X) ≃ X := Equiv.Set.univ X
  let eqvS : ↥(φ '' S) ≃ ↥S :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨φ.symm z, by simpa only [φ, Set.mem_image_equiv] using hz⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨φ w, w, hw, rfl⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (φ.apply_symm_apply z)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (φ.symm_apply_apply w) }
  have h1 := (Cardinal.mk_sigma (fun w : ↥(φ '' S) ↦
    ↑((surjectiveInvariantEndOpUnivMulEquiv X β').1.unop ⁻¹' {w.1}))).symm
  have h2 := (Cardinal.mk_sigma (fun w : S ↦
    ↑((surjectiveInvariantEndOp.restrictHom β').1.unop ⁻¹' {w.1}))).symm
  rw [h1, h2]
  exact Cardinal.mk_congr (Equiv.sigmaCongr eqvS fun w ↦
    (restrictHom_univ_fiber_equiv β' w.1).symm)

/-- Corollary 5.7: a subset `I` of `surjectiveEndOp X` ($\Omega(X)$) is a nonempty two-sided ideal
if and only if it has the partition-sum form generated by some nonempty subset `F` of
`surjectiveEndOp X`, derived from Theorem 5.6 via `Y = Set.univ`. -/
theorem isTwoSidedIdeal_surjectiveEndOp_iff {X : Type*} {I : Set (surjectiveEndOp X)} :
    I.Nonempty ∧ IsTwoSidedIdeal I ↔
      ∃ F : Set (surjectiveEndOp X), F.Nonempty ∧
        I = {α : surjectiveEndOp X |
          ∃ β ∈ F, ∃ P : X → Set X, IsIndexedPartition P ∧
            ∀ x : X, Cardinal.sum (fun w : P x ↦ Cardinal.mk ↑(β.1.unop ⁻¹' {w.1})) ≤
              Cardinal.mk ↑(α.1.unop ⁻¹' {x})} := by
  classical
  let e := surjectiveInvariantEndOpUnivMulEquiv X
  let φ : ↥(Set.univ : Set X) ≃ X := Equiv.Set.univ X
  have hchar : ∀ (F : Set (surjectiveEndOp X)) (α' : surjectiveInvariantEndOp X Set.univ),
      α' ∈ idealGen (e ⁻¹' F) ↔
        ∃ β ∈ F, ∃ P : X → Set X, IsIndexedPartition P ∧
          ∀ x : X, Cardinal.sum (fun w : P x ↦ Cardinal.mk ↑(β.1.unop ⁻¹' {w.1})) ≤
            Cardinal.mk ↑((e α').1.unop ⁻¹' {x}) := by
    intro F α'
    rw [mem_idealGen_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨β', hβ', _, P', hP', hsum'⟩
      refine ⟨e β', hβ', fun x ↦ φ '' P' (φ.symm x),
        (isIndexedPartition_congr_equiv φ P').mp hP', fun x ↦ ?_⟩
      rw [cardinal_sum_image_restrictHom_univ β' (P' (φ.symm x)),
        ← Cardinal.mk_congr (restrictHom_univ_fiber_equiv α' x)]
      exact hsum' (φ.symm x)
    · rintro ⟨β, hβ, P, hP, hsum⟩
      have hempα : Set.range α'.1.unop \ Set.univ = ∅ := Set.sdiff_univ _
      have hempβ : Set.range (e.symm β).1.unop \ Set.univ = ∅ := Set.sdiff_univ _
      let P' : ↥(Set.univ : Set X) → Set ↥(Set.univ : Set X) :=
        fun y ↦ φ.symm '' P (φ y)
      refine ⟨e.symm β, by simpa only [Set.mem_preimage, e.apply_symm_apply] using hβ,
        by rw [hempα, hempβ], P', (isIndexedPartition_congr_equiv φ.symm P).mp hP, fun y ↦ ?_⟩
      have hImg : φ '' P' y = P (φ y) := by
        ext z
        simp only [P', Set.mem_image, exists_exists_and_eq_and, φ.apply_symm_apply]
        exact ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hz ↦ ⟨z, hz, rfl⟩⟩
      have hsum_eq := cardinal_sum_image_restrictHom_univ (e.symm β) (P' y)
      rw [hImg, e.apply_symm_apply] at hsum_eq
      have hα_eq := Cardinal.mk_congr (restrictHom_univ_fiber_equiv α' (φ y))
      rw [φ.symm_apply_apply] at hα_eq
      rw [← hsum_eq, hα_eq]
      exact hsum (φ y)
  have hne_pre : (e ⁻¹' I).Nonempty ↔ I.Nonempty :=
    ⟨fun ⟨α', hα'⟩ ↦ ⟨e α', hα'⟩, fun ⟨α, hα⟩ ↦ ⟨e.symm α, by simpa using hα⟩⟩
  rw [← hne_pre, ← isTwoSidedIdeal_preimage_mulEquiv e I,
    isTwoSidedIdeal_surjectiveInvariantEndOp_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨F', hF'_ne, hEq⟩
    refine ⟨e '' F', hF'_ne.image e, Set.ext fun α ↦ ?_⟩
    have hmem : α ∈ I ↔ e.symm α ∈ e ⁻¹' I := by simp
    rw [hmem, hEq]
    have hpre : e ⁻¹' (e '' F') = F' := by
      ext β'
      simp
    have hchar' := hchar (e '' F') (e.symm α)
    rw [hpre, e.apply_symm_apply] at hchar'
    exact hchar'
  · rintro ⟨F, hF_ne, rfl⟩
    refine ⟨e ⁻¹' F, ?_, Set.ext fun α' ↦ ?_⟩
    · obtain ⟨β, hβ⟩ := hF_ne
      exact ⟨e.symm β, by simpa using hβ⟩
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      exact (hchar F α').symm

end IdealClassification

section KernelTheorems

/-- Theorem 5.8: when `Y` is infinite, `idealCard X Y 0 0` ($J(0, 0)$) is the unique minimal
ideal of `surjectiveInvariantEndOp X Y` ($\overline{\Omega}(X, Y)$), and hence
`kernel (surjectiveInvariantEndOp X Y) = idealCard X Y 0 0`. -/
theorem kernel_surjectiveInvariantEndOp_eq (X : Type*) (Y : Set X) (hY : Y.Infinite) :
    IsMinimalIdeal (surjectiveInvariantEndOp X Y) (idealCard X Y 0 0) ∧
      kernel (surjectiveInvariantEndOp X Y) = idealCard X Y 0 0 := by
  have hJ_ideal := idealCard_nonempty_and_isTwoSidedIdeal hY 0 0
  have hmin : IsMinimalIdeal (surjectiveInvariantEndOp X Y) (idealCard X Y 0 0) := by
    refine isMinimalIdeal_iff_forall_subset.mpr ⟨hJ_ideal.1, hJ_ideal.2, fun I hI_ne hI ↦ ?_⟩
    intro α hα
    obtain ⟨β, hβ⟩ := hI_ne
    obtain ⟨hα_n, hα_card⟩ := mem_idealCard_iff.mp hα
    have hα_zero : Cardinal.mk ↥(Set.range α.1.unop \ Y) = 0 := le_antisymm hα_card zero_le
    have hα_full : ∀ y : Y,
        Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {y}) =
          Cardinal.mk Y := fun y ↦ by
      refine le_antisymm (Cardinal.mk_subtype_le _) ?_
      by_contra hlt
      push Not at hlt
      have heq0 : nonFullFiberCard (surjectiveInvariantEndOp.restrictHom α).1.unop = 0 :=
        le_antisymm hα_n zero_le
      rw [nonFullFiberCard_def, Cardinal.mk_eq_zero_iff] at heq0
      exact heq0.false ⟨y, hlt⟩
    have hsum : ∀ y : Y,
        Cardinal.sum (fun w : ({y} : Set Y) ↦
          Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {w.1})) ≤
          Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {y}) := fun y ↦ by
      let fβ : Y → Cardinal := fun w ↦
        Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom β).1.unop ⁻¹' {w})
      change Cardinal.sum (fun w : ({y} : Set Y) ↦ fβ w.1) ≤
        Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {y})
      rw [cardinal_sum_singleton_ideals fβ y, hα_full y]
      exact Cardinal.mk_subtype_le _
    have hmem_gen : α ∈ idealGen I :=
      mem_idealGen_iff.mpr ⟨β, hβ, hα_zero.symm ▸ zero_le, fun y ↦ {y},
        isIndexedPartition_singleton Y, hsum⟩
    rw [idealGen_eq_of_isTwoSidedIdeal_thm hI]
    exact hmem_gen
  exact ⟨hmin, kernel_eq_of_isMinimalIdeal hmin⟩

private lemma restrictHom_univ_nonFullFiberCard_eq {X : Type*}
    (α' : surjectiveInvariantEndOp X Set.univ) :
    nonFullFiberCard (surjectiveInvariantEndOp.restrictHom α').1.unop =
      nonFullFiberCard (surjectiveInvariantEndOpUnivMulEquiv X α').1.unop := by
  let φ : ↥(Set.univ : Set X) ≃ X := Equiv.Set.univ X
  have hcard_univ : Cardinal.mk ↥(Set.univ : Set X) = Cardinal.mk X := Cardinal.mk_congr φ
  refine Cardinal.mk_congr
    { toFun := fun ⟨y, hy⟩ ↦ ⟨φ y, by
        have hcongr := Cardinal.mk_congr (restrictHom_univ_fiber_equiv α' (φ y))
        rw [φ.symm_apply_apply] at hcongr
        rw [mem_nonFullFiberSet_iff] at hy ⊢
        rwa [← hcard_univ, ← hcongr]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, by
        have hcongr := Cardinal.mk_congr (restrictHom_univ_fiber_equiv α' y)
        rw [mem_nonFullFiberSet_iff] at hy ⊢
        rwa [hcard_univ, hcongr]⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.symm_apply_apply y)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y) }

/-- Corollary 5.9: when `X` is infinite, `{α : surjectiveEndOp X | nonFullFiberCard α.1.unop = 0}`
is the unique minimal ideal of `surjectiveEndOp X` ($\Omega(X)$), and hence equals
`kernel (surjectiveEndOp X)`, derived from Theorem 5.8 via `Y = Set.univ`. -/
theorem kernel_surjectiveEndOp_eq (X : Type*) [Infinite X] :
    IsMinimalIdeal (surjectiveEndOp X) {α : surjectiveEndOp X | nonFullFiberCard α.1.unop = 0} ∧
      kernel (surjectiveEndOp X) = {α : surjectiveEndOp X | nonFullFiberCard α.1.unop = 0} := by
  let e := surjectiveInvariantEndOpUnivMulEquiv X
  have hThm := kernel_surjectiveInvariantEndOp_eq X Set.univ Set.infinite_univ
  have himg : e '' idealCard X Set.univ 0 0 =
      {α : surjectiveEndOp X | nonFullFiberCard α.1.unop = 0} := by
    ext α
    refine ⟨?_, fun hα ↦ ⟨e.symm α, ?_, e.apply_symm_apply α⟩⟩
    · rintro ⟨α', hα', rfl⟩
      change nonFullFiberCard (e α').1.unop = 0
      rw [← restrictHom_univ_nonFullFiberCard_eq α']
      exact le_antisymm (mem_idealCard_iff.mp hα').1 zero_le
    · rw [mem_idealCard_iff]
      have hemp : Set.range (e.symm α).1.unop \ Set.univ = ∅ := Set.sdiff_univ _
      refine ⟨?_, by rw [hemp, Cardinal.mk_eq_zero]⟩
      rw [restrictHom_univ_nonFullFiberCard_eq (e.symm α), e.apply_symm_apply]
      exact hα.le
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact e.isMinimalIdeal_image_iff.mpr hThm.1
  · rw [← himg, ← e.image_kernel, hThm.2]

/-- Intended-domain non-vacuity and properness check on `ℕ` with invariant subset
`Y = {n : ℕ | 0 < n}`: the kernel of `surjectiveInvariantEndOp ℕ Y` is nonempty and omits the
identity element `1`. -/
theorem intendedDomain_natPos_kernel_proper :
    let Y : Set ℕ := {n : ℕ | 0 < n}
    (kernel (surjectiveInvariantEndOp ℕ Y)).Nonempty ∧
      (1 : surjectiveInvariantEndOp ℕ Y) ∉ kernel (surjectiveInvariantEndOp ℕ Y) := by
  let Y : Set ℕ := {n : ℕ | 0 < n}
  have hY_inf : Y.Infinite := Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ n + 1) (fun _ _ h ↦ Nat.succ.inj h) fun n ↦ by simp [Y]
  have : Infinite Y := Set.infinite_coe_iff.mpr hY_inf
  let f : ℕ → ℕ := fun n ↦ if n = 0 then 1 else (Nat.unpair (n - 1)).1 + 1
  have hf_img : f '' Y = Y := by
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, _, rfl⟩
      by_cases hx : x = 0 <;> simp [f, Y, hx]
    · have hypos : 0 < y := hy
      refine ⟨Nat.pair (y - 1) 0 + 1, show 0 < Nat.pair (y - 1) 0 + 1 by omega, ?_⟩
      simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.unpair_pair]
      omega
  let α : surjectiveInvariantEndOp ℕ Y := mkSurjectiveInvariantEndOp f hf_img
  have hα_ker : α ∈ kernel (surjectiveInvariantEndOp ℕ Y) := by
    rw [(kernel_surjectiveInvariantEndOp_eq ℕ Y hY_inf).2, mem_idealCard_iff]
    refine ⟨?_, ?_⟩
    · have hzero : nonFullFiberCard (surjectiveInvariantEndOp.restrictHom α).1.unop = 0 := by
        rw [nonFullFiberCard_def, Cardinal.mk_eq_zero_iff]
        refine ⟨fun ⟨⟨y, hy⟩, hy_mem⟩ ↦ ?_⟩
        rw [mem_nonFullFiberSet_iff] at hy_mem
        have hcard_eq : Cardinal.mk ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹'
            {⟨y, hy⟩}) = Cardinal.mk Y := by
          refine le_antisymm (Cardinal.mk_subtype_le _) ?_
          let ι : ℕ → ↑((surjectiveInvariantEndOp.restrictHom α).1.unop ⁻¹' {⟨y, hy⟩}) :=
            fun k ↦ ⟨⟨Nat.pair (y - 1) k + 1, by simp only [Y, Set.mem_ofPred_eq]; omega⟩,
              Subtype.ext (by
                change f (Nat.pair (y - 1) k + 1) = y
                have hypos : 0 < y := hy
                simp only [f, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  Nat.add_sub_cancel, Nat.unpair_pair]
                omega)⟩
          have hinj : Function.Injective ι := fun k₁ k₂ hk ↦ by
            have hval := congrArg (fun z ↦ z.1.1) hk
            dsimp only [ι] at hval
            have hp : Nat.pair (y - 1) k₁ = Nat.pair (y - 1) k₂ := by omega
            exact congrArg Prod.snd (by simpa only [Nat.unpair_pair] using congrArg Nat.unpair hp)
          have hnatY : Cardinal.mk Y = Cardinal.aleph0 := by
            refine le_antisymm
              (Cardinal.mk_le_of_injective Subtype.coe_injective |>.trans (by simp)) ?_
            simpa only [Cardinal.mk_nat] using Cardinal.mk_le_of_injective (f := fun k : ℕ ↦
              (⟨k + 1, by simp [Y]⟩ : Y)) (fun _ _ h ↦ by simpa using congrArg Subtype.val h)
          rw [hnatY]
          simpa only [Cardinal.mk_nat] using Cardinal.mk_le_of_injective hinj
        rw [hcard_eq] at hy_mem
        exact lt_irrefl _ hy_mem
      exact hzero.le
    · have hemp : Set.range α.1.unop \ Y = ∅ := Set.sdiff_eq_empty.mpr (by
        rintro _ ⟨x, rfl⟩
        by_cases hx0 : x = 0 <;> simp [α, f, Y, hx0])
      rw [hemp, Cardinal.mk_eq_zero]
  refine ⟨⟨α, hα_ker⟩, fun hmem ↦ ?_⟩
  rw [(kernel_surjectiveInvariantEndOp_eq ℕ Y hY_inf).2, mem_idealCard_iff] at hmem
  have hzero : nonFullFiberCard (surjectiveInvariantEndOp.restrictHom
      (1 : surjectiveInvariantEndOp ℕ Y)).1.unop = 0 := le_antisymm hmem.1 zero_le
  rw [nonFullFiberCard_def, Cardinal.mk_eq_zero_iff] at hzero
  have h1_mem : (⟨1, by decide⟩ : Y) ∈
      nonFullFiberSet (surjectiveInvariantEndOp.restrictHom
        (1 : surjectiveInvariantEndOp ℕ Y)).1.unop := by
    rw [mem_nonFullFiberSet_iff]
    have hpre : (surjectiveInvariantEndOp.restrictHom
        (1 : surjectiveInvariantEndOp ℕ Y)).1.unop ⁻¹' {⟨1, by decide⟩} = {⟨1, by decide⟩} := by
      ext y
      rw [map_one]
      change ((1 : surjectiveEndOp Y) : (Function.End Y)ᵐᵒᵖ).unop y = ⟨1, by decide⟩ ↔
        y = ⟨1, by decide⟩
      rw [surjectiveEndOp_unop_one]
    rw [hpre, Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk Y)
  exact hzero.false ⟨⟨1, by decide⟩, h1_mem⟩

end KernelTheorems

end Papers.arxiv_2107_00726
