module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Order.Cover
public import Mathlib.Order.SupIndep
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.LinearAlgebra.Projection

/-!
# Poset Filtrations, Almost Gradations, and Well-Ordered Flags

This module formalizes under standard Lean axioms the order-theoretic and module-theoretic
foundations of poset filtrations, gradations, almost gradations, intersection filtrations, and
well-ordered $I$-flags from Nathaniel Gallup, *Well-Ordered Flag Spaces as Functors of Points*
(`arXiv:2112.00327v1`, Sections 2.11, 2.14, 4, and 5).

## Main declarations

- **Poset successors, predecessors, and limit elements (`Order`)**: `Order.IsSuccessorElem`,
  `Order.SuccessorSet`, `Order.SuccessorSubtype`, `Order.IsPredecessorElem`,
  `Order.IsUpperLimitElem`, `Order.IsLowerLimitElem`, `Order.existsUnique_covBy_of_exists_gt`,
  `Order.exists_minimal_of_nonempty_prod`, `Order.withTopNatSuccessorOrderIso`.
- **Direct summands and relative complements (`Submodule`)**: `Submodule.IsSummand`,
  `Submodule.isSummand_iff_projective_quotient`,
  `Submodule.projective_quotient_of_le_of_projective_quotient`,
  `Submodule.exists_compl_of_le_of_projective_quotient`.
- **Poset filtrations, gradations, and intersections (`Submodule.PosetFiltration`)**:
  `Submodule.PosetFiltration`, `Submodule.PosetFiltration.ltSup`,
  `Submodule.PosetFiltration.IsEmbedded`, `Submodule.PosetFiltration.finsuppWithTopNat`,
  `Submodule.PosetFiltration.finsuppWithBotNatDual`, `Submodule.PosetFiltration.piWithBotNatDual`,
  `Submodule.PosetFiltration.IsGradation`, `Submodule.PosetFiltration.IsAlmostGradation`,
  `Submodule.PosetFiltration.Spans`, `Submodule.PosetFiltration.inter`,
  `Submodule.PosetFiltration.not_exists_isGradation_piWithBotNatDual`,
  `Submodule.PosetFiltration.finsuppDiffAlmostGradation`,
  `Submodule.PosetFiltration.finsuppStdGradation`,
  `Submodule.PosetFiltration.isAlmostGradation_iff_isGradation`,
  `Submodule.PosetFiltration.inter_isAlmostGradation_iff_isGradation`.
- **Well-ordered $I$-flags (`Module.IFlag`)**: `Module.IFlag`, `Module.IFlag.canonicalGradation`,
  `Module.IFlag.exists_isGradation`, `Module.IFlag.isEmbedded`,
  `Module.IFlag.exists_least_and_greatest`, `Module.IFlag.isEmpty_nat`,
  `Module.IFlag.finsuppWithTopNat`.

## Source correspondence

- Sections 2.11, 2.14 & 4.1: `Order.IsSuccessorElem`, `Order.SuccessorSet`,
  `Order.SuccessorSubtype`, `Order.IsPredecessorElem`, `Order.IsUpperLimitElem`,
  `Order.IsLowerLimitElem`, `Order.IsSuccessorElem.existsUnique_covBy`,
  `Order.IsPredecessorElem.existsUnique_covBy`, `Order.existsUnique_covBy_of_exists_gt`,
  `Order.withTopNatSuccessorOrderIso`, `Submodule.IsSummand`, `Submodule.PosetFiltration`,
  `Submodule.PosetFiltration.isEmbedded_iff_injective`,
  `Submodule.PosetFiltration.finsuppWithTopNat`, `Submodule.PosetFiltration.finsuppWithBotNatDual`,
  `Submodule.PosetFiltration.piWithBotNatDual`.
- `\label{lem:less than direct sum gradation}` & `\label{prop: gradation implies almost gradation}`:
  `Submodule.PosetFiltration.IsGradation.ltSup_directSum`,
  `Submodule.PosetFiltration.IsGradation.isAlmostGradation`.
- `\label{thm:ag of a linear filt is ind}`, Section 4.4
  unlabelled lemma & `\label{thm:ag of the intersection of two linear filts is ind}`:
  `Submodule.PosetFiltration.IsAlmostGradation.iSupIndep`,
  `Submodule.PosetFiltration.coe_sSup_image_eq_biUnion`, `Submodule.PosetFiltration.inter_ltSup`,
  `Submodule.PosetFiltration.IsAlmostGradation.iSupIndep_inter`.
- Section 4.5 Examples 8 & 9,
  `\label{lem: product of well-founded posets is well-founded}` & well-ordered gradation corollary:
  `Submodule.PosetFiltration.not_exists_isGradation_piWithBotNatDual`,
  `Submodule.PosetFiltration.isAlmostGradation_finsuppDiffAlmostGradation`,
  `Submodule.PosetFiltration.not_isGradation_finsuppDiffAlmostGradation`,
  `Submodule.PosetFiltration.isGradation_finsuppStdGradation`,
  `Submodule.PosetFiltration.IsAlmostGradation.spans_of_wellFoundedLT`,
  `Order.exists_minimal_of_nonempty_prod`,
  `Submodule.PosetFiltration.isAlmostGradation_iff_isGradation`,
  `Submodule.PosetFiltration.inter_isAlmostGradation_iff_isGradation`.
- `\label{prop: embedded linear filtrations have least and greatest elements}`, `\label{lem:
  flags are embedded}` &
  `\label{cor: top and bottom elements of a flag}`:
  `Submodule.PosetFiltration.IsEmbedded.exists_least_and_greatest`,
  `Submodule.exists_compl_of_le_of_projective_quotient`, `Module.IFlag.exists_isGradation`,
  `Module.IFlag.isEmbedded`, `Module.IFlag.exists_least_and_greatest`, `Module.IFlag.isEmpty_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00327
namespace Order
open _root_.Order

section PartialOrder

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- An element `q` of a poset `P` is a successor element (`q ∈ P_s`) if `∃ p : P, p ⋖ q`. -/
def IsSuccessorElem (q : P) : Prop := ∃ p : P, p ⋖ q
theorem isSuccessorElem_def {q : P} : IsSuccessorElem q ↔ ∃ p : P, p ⋖ q := Iff.rfl

/-- Any covering relation `p ⋖ q` witnesses that `q` is a successor element. -/
theorem IsSuccessorElem.of_covBy {p q : P} (h : p ⋖ q) : IsSuccessorElem q := ⟨p, h⟩

variable (P) in
/-- The set `P_s` of successor elements of a poset `P`. -/
def SuccessorSet : Set P := { q : P | IsSuccessorElem q }
variable (P) in
theorem successorSet_def : SuccessorSet P = { q : P | IsSuccessorElem q } := rfl
@[simp, grind =]
theorem mem_successorSet_iff {q : P} : q ∈ SuccessorSet P ↔ IsSuccessorElem q := Iff.rfl

variable (P) in
/-- The subtype `P_s` of successor elements of a poset `P`, inheriting its induced order. -/
abbrev SuccessorSubtype : Type _ := { q : P // IsSuccessorElem q }

/-- An element `p` of a poset `P` is a predecessor element (`p ∈ P_p`) if `∃ q : P, p ⋖ q`. -/
def IsPredecessorElem (p : P) : Prop := ∃ q : P, p ⋖ q
theorem isPredecessorElem_def {p : P} : IsPredecessorElem p ↔ ∃ q : P, p ⋖ q := Iff.rfl

/-- Any covering relation `p ⋖ q` witnesses that `p` is a predecessor element. -/
theorem IsPredecessorElem.of_covBy {p q : P} (h : p ⋖ q) : IsPredecessorElem p := ⟨q, h⟩

/-- An element `q` of a poset `P` is an upper limit element if it has no immediate predecessor. -/
def IsUpperLimitElem (q : P) : Prop := ¬ IsSuccessorElem q
theorem isUpperLimitElem_def {q : P} : IsUpperLimitElem q ↔ ¬ IsSuccessorElem q := Iff.rfl

@[grind =] theorem isUpperLimitElem_iff_forall_not_covBy {q : P} :
    IsUpperLimitElem q ↔ ∀ p : P, ¬ p ⋖ q := by simp [IsUpperLimitElem, IsSuccessorElem]

/-- An element `p` of a poset `P` is a lower limit element if it has no immediate successor. -/
def IsLowerLimitElem (p : P) : Prop := ¬ IsPredecessorElem p
theorem isLowerLimitElem_def {p : P} : IsLowerLimitElem p ↔ ¬ IsPredecessorElem p := Iff.rfl

@[grind =] theorem isLowerLimitElem_iff_forall_not_covBy {p : P} :
    IsLowerLimitElem p ↔ ∀ q : P, ¬ p ⋖ q := by simp [IsLowerLimitElem, IsPredecessorElem]

theorem not_isSuccessorElem_of_isMin {q : P} (hq : IsMin q) : ¬ IsSuccessorElem q :=
  fun ⟨_, hpq⟩ ↦ hq.not_lt hpq.lt

theorem isUpperLimitElem_of_isMin {q : P} (hq : IsMin q) : IsUpperLimitElem q :=
  not_isSuccessorElem_of_isMin hq

theorem not_isPredecessorElem_of_isMax {p : P} (hp : IsMax p) : ¬ IsPredecessorElem p :=
  fun ⟨_, hpq⟩ ↦ hp.not_lt hpq.lt

theorem isLowerLimitElem_of_isMax {p : P} (hp : IsMax p) : IsLowerLimitElem p :=
  not_isPredecessorElem_of_isMax hp

@[simp] theorem not_isSuccessorElem_bot [OrderBot P] : ¬ IsSuccessorElem (⊥ : P) :=
  not_isSuccessorElem_of_isMin isMin_bot
@[simp] theorem isUpperLimitElem_bot [OrderBot P] : IsUpperLimitElem (⊥ : P) :=
  isUpperLimitElem_of_isMin isMin_bot
@[simp] theorem not_isPredecessorElem_top [OrderTop P] : ¬ IsPredecessorElem (⊤ : P) :=
  not_isPredecessorElem_of_isMax isMax_top
@[simp] theorem isLowerLimitElem_top [OrderTop P] : IsLowerLimitElem (⊤ : P) :=
  isLowerLimitElem_of_isMax isMax_top

/-- Every nonempty subset of the product `P × Q` of two well-founded posets has a minimal
element. -/
theorem exists_minimal_of_nonempty_prod [WellFoundedLT P] [WellFoundedLT Q]
    {S : Set (P × Q)} (hS : S.Nonempty) : ∃ x ∈ S, Minimal (· ∈ S) x := by
  have hwf : WellFounded ((· < ·) : P × Q → P × Q → Prop) := wellFounded_lt
  refine ⟨hwf.min S hS, hwf.min_mem S hS, hwf.min_mem S hS, fun y hy hyx ↦ ?_⟩
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · exact le_rfl
  · exact (hwf.not_lt_min S hy hlt).elim

end PartialOrder

section LinearOrder

variable {I : Type*} [LinearOrder I]

/-- In a linearly ordered set, the immediate predecessor of a successor element is unique. -/
theorem IsSuccessorElem.existsUnique_covBy {q : I} (hq : IsSuccessorElem q) : ∃! p : I, p ⋖ q :=
  let ⟨p, hp⟩ := hq; ⟨p, hp, fun _ hp' ↦ hp'.unique_left hp⟩

/-- The unique immediate predecessor of a successor element in a linearly ordered set. -/
noncomputable def IsSuccessorElem.pred {q : I} (hq : IsSuccessorElem q) : I := hq.choose
theorem IsSuccessorElem.pred_covBy {q : I} (hq : IsSuccessorElem q) : hq.pred ⋖ q := hq.choose_spec
theorem IsSuccessorElem.pred_eq_of_covBy {p q : I} (hq : IsSuccessorElem q) (hp : p ⋖ q) :
    hq.pred = p := hq.pred_covBy.unique_left hp

/-- In a linearly ordered set, the immediate successor of a predecessor element is unique. -/
theorem IsPredecessorElem.existsUnique_covBy {p : I} (hp : IsPredecessorElem p) :
    ∃! q : I, p ⋖ q := let ⟨q, hq⟩ := hp; ⟨q, hq, fun _ hq' ↦ hq'.unique_right hq⟩

end LinearOrder

section WellOrdered

variable {I : Type*} [LinearOrder I] [WellFoundedLT I]

/-- In a well-ordered set, every non-maximal element `i` has a unique immediate successor `k`. -/
theorem existsUnique_covBy_of_exists_gt {i : I} (hi : ∃ j : I, i < j) : ∃! k : I, i ⋖ k := by
  let S : Set I := { j : I | i < j }
  have hk : i ⋖ wellFounded_lt.min S hi :=
    ⟨wellFounded_lt.min_mem S hi, fun _ hir hrk ↦ wellFounded_lt.not_lt_min S hir hrk⟩
  exact ⟨wellFounded_lt.min S hi, hk, fun _ hk' ↦ hk'.unique_right hk⟩

/-- If `i < j` in a well-ordered set, there exists `k` with `i ⋖ k` and `k ≤ j`. -/
theorem exists_covBy_le_of_lt {i j : I} (hij : i < j) : ∃ k : I, i ⋖ k ∧ k ≤ j := by
  obtain ⟨k, hk, -⟩ := existsUnique_covBy_of_exists_gt ⟨j, hij⟩
  exact ⟨k, hk, hk.lt_iff_le_right.mp hij⟩

@[simp] theorem isPredecessorElem_iff_exists_gt {i : I} : IsPredecessorElem i ↔ ∃ j : I, i < j := by
  refine ⟨fun ⟨j, hij⟩ ↦ ⟨j, hij.lt⟩, fun hi ↦ ?_⟩
  obtain ⟨k, hk, -⟩ := existsUnique_covBy_of_exists_gt hi; exact ⟨k, hk⟩

end WellOrdered

section WithTopNatSuccessors

private lemma nat_covBy_iff {a b : ℕ} : a ⋖ b ↔ a + 1 = b :=
  ⟨fun ⟨_, h2⟩ ↦ by by_contra hne; exact h2 (by omega : a < a + 1) (by omega : a + 1 < b),
    by rintro rfl; exact ⟨by omega, fun _ _ _ ↦ by omega⟩⟩

@[simp] theorem not_isSuccessorElem_top_withTop_nat : ¬ IsSuccessorElem (⊤ : WithTop ℕ) :=
  fun ⟨_, hp⟩ ↦ WithTop.not_covBy_top hp
@[simp] theorem isUpperLimitElem_top_withTop_nat : IsUpperLimitElem (⊤ : WithTop ℕ) :=
  not_isSuccessorElem_top_withTop_nat
@[simp] theorem not_isSuccessorElem_zero_withTop_nat : ¬ IsSuccessorElem (0 : WithTop ℕ) :=
  not_isSuccessorElem_of_isMin fun x _ ↦ by cases x <;> simp
@[simp] theorem isUpperLimitElem_zero_withTop_nat : IsUpperLimitElem (0 : WithTop ℕ) :=
  not_isSuccessorElem_zero_withTop_nat

theorem isSuccessorElem_succ_withTop_nat (n : ℕ) :
    IsSuccessorElem (((n + 1 : ℕ) : WithTop ℕ)) :=
  ⟨(n : WithTop ℕ), WithTop.coe_covBy_coe.mpr (nat_covBy_iff.mpr rfl)⟩

@[simp, grind .] theorem isSuccessorElem_add_one_withTop_nat (n : ℕ) :
    IsSuccessorElem ((n : WithTop ℕ) + 1) := by
  simpa using isSuccessorElem_succ_withTop_nat n

theorem isSuccessorElem_withTop_nat_iff {x : WithTop ℕ} :
    IsSuccessorElem x ↔ ∃ n : ℕ, x = ((n + 1 : ℕ) : WithTop ℕ) := by
  cases x with
  | top =>
    exact ⟨fun h ↦ (not_isSuccessorElem_top_withTop_nat h).elim,
      fun ⟨n, h⟩ ↦ (WithTop.coe_ne_top (a := n + 1) h.symm).elim⟩
  | coe m =>
    cases m with
    | zero =>
      refine ⟨fun h ↦ (not_isSuccessorElem_zero_withTop_nat h).elim, fun ⟨n, h⟩ ↦ ?_⟩
      have h' : 0 = n + 1 := WithTop.coe_inj.mp h; omega
    | succ n => exact ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ↦ isSuccessorElem_succ_withTop_nat n⟩

theorem isUpperLimitElem_withTop_nat_iff {x : WithTop ℕ} :
    IsUpperLimitElem x ↔ x = (0 : WithTop ℕ) ∨ x = ⊤ := by
  rw [IsUpperLimitElem, isSuccessorElem_withTop_nat_iff]
  cases x with
  | top => exact ⟨fun _ ↦ Or.inr rfl, fun _ ⟨n, h⟩ ↦ (WithTop.coe_ne_top (a := n + 1) h.symm).elim⟩
  | coe m =>
    cases m with
    | zero =>
      refine ⟨fun _ ↦ Or.inl rfl, fun _ ⟨n, h⟩ ↦ ?_⟩
      have h' : 0 = n + 1 := WithTop.coe_inj.mp h; omega
    | succ n =>
      refine ⟨fun h ↦ (h ⟨n, rfl⟩).elim, fun h ↦ ?_⟩
      rcases h with h | h
      · have h' : n + 1 = 0 := WithTop.coe_inj.mp h; omega
      · exact (WithTop.coe_ne_top (a := n + 1) h).elim

/-- The explicit order isomorphism `(ω + 1)_s ≃o ℕ` sending `n + 1` in `WithTop ℕ` to `n : ℕ`. -/
def withTopNatSuccessorOrderIso : SuccessorSubtype (WithTop ℕ) ≃o ℕ where
  toFun
    | ⟨⊤, h⟩ => (not_isSuccessorElem_top_withTop_nat h).elim
    | ⟨((0 : ℕ) : WithTop ℕ), h⟩ => (not_isSuccessorElem_zero_withTop_nat h).elim
    | ⟨((n + 1 : ℕ) : WithTop ℕ), _⟩ => n
  invFun n := ⟨((n + 1 : ℕ) : WithTop ℕ), isSuccessorElem_succ_withTop_nat n⟩
  left_inv
    | ⟨⊤, h⟩ => (not_isSuccessorElem_top_withTop_nat h).elim
    | ⟨((0 : ℕ) : WithTop ℕ), h⟩ => (not_isSuccessorElem_zero_withTop_nat h).elim
    | ⟨((_ + 1 : ℕ) : WithTop ℕ), _⟩ => rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨m, rfl⟩ := isSuccessorElem_withTop_nat_iff.mp hx
    obtain ⟨n, rfl⟩ := isSuccessorElem_withTop_nat_iff.mp hy
    change m ≤ n ↔ (((m + 1 : ℕ) : WithTop ℕ) ≤ ((n + 1 : ℕ) : WithTop ℕ))
    constructor <;> intro h <;> norm_cast at h ⊢ <;> omega

@[simp] theorem withTopNatSuccessorOrderIso_apply_succ (n : ℕ)
    (hn : IsSuccessorElem (((n + 1 : ℕ) : WithTop ℕ))) :
    withTopNatSuccessorOrderIso ⟨((n + 1 : ℕ) : WithTop ℕ), hn⟩ = n := rfl

@[simp] theorem withTopNatSuccessorOrderIso_symm_apply (n : ℕ) :
    withTopNatSuccessorOrderIso.symm n =
      ⟨((n + 1 : ℕ) : WithTop ℕ), isSuccessorElem_succ_withTop_nat n⟩ := rfl

theorem coe_eq_succ_withTopNatSuccessorOrderIso (q : SuccessorSubtype (WithTop ℕ)) :
    (q : WithTop ℕ) = ((withTopNatSuccessorOrderIso q + 1 : ℕ) : WithTop ℕ) := by
  conv_lhs => rw [← withTopNatSuccessorOrderIso.symm_apply_apply q]
  rfl

end WithTopNatSuccessors
end Order

namespace Submodule
open _root_.Submodule

section DirectSummandSemiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- A submodule `N` of `M` is a direct summand (`N ∈ Sum(M)`) if `∃ N', IsCompl N N'`. -/
def IsSummand (N : Submodule R M) : Prop := ∃ N' : Submodule R M, IsCompl N N'
theorem isSummand_def {N : Submodule R M} :
    IsSummand N ↔ ∃ N' : Submodule R M, IsCompl N N' := Iff.rfl
@[simp] theorem isSummand_bot : IsSummand (⊥ : Submodule R M) := ⟨⊤, isCompl_bot_top⟩
@[simp] theorem isSummand_top : IsSummand (⊤ : Submodule R M) := ⟨⊥, isCompl_top_bot⟩
theorem IsSummand.of_isCompl_left {N N' : Submodule R M} (h : IsCompl N N') : IsSummand N := ⟨N', h⟩
theorem IsSummand.of_isCompl_right {N N' : Submodule R M} (h : IsCompl N N') : IsSummand N' :=
  ⟨N, h.symm⟩

end DirectSummandSemiring

section DirectSummandRing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- If the quotient `M ⧸ N` is projective, then `N` is a direct summand of `M`. -/
theorem isSummand_of_projective_quotient (N : Submodule R M) [Module.Projective R (M ⧸ N)] :
    IsSummand N := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  refine ⟨LinearMap.range s, ⟨disjoint_def.mpr ?_, codisjoint_iff_le_sup.mpr fun m _ ↦ ?_⟩⟩
  · rintro x hxN ⟨q, rfl⟩
    have hq0 : q = 0 := by
      simpa [LinearMap.comp_apply, (Submodule.Quotient.mk_eq_zero N).mpr hxN] using
        congr($hs q).symm
    simp [hq0]
  · have hsub : m - s (N.mkQ m) ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← mkQ_apply, map_sub]
      simpa using sub_eq_zero.mpr congr($hs (N.mkQ m)).symm
    simpa only [sub_add_cancel] using add_mem_sup hsub (LinearMap.mem_range_self s (N.mkQ m))

/-- A direct summand of a projective module is projective. -/
theorem IsSummand.projective [Module.Projective R M] {N : Submodule R M} (hN : IsSummand N) :
    Module.Projective R N :=
  let ⟨N', hNN'⟩ := hN
  Module.Projective.of_split N.subtype (N.projectionOnto N' hNN')
    (N.projectionOnto_comp_subtype hNN')

/-- The quotient by a direct summand of a projective module is projective. -/
theorem IsSummand.projective_quotient [Module.Projective R M] {N : Submodule R M}
    (hN : IsSummand N) : Module.Projective R (M ⧸ N) := by
  obtain ⟨N', hNN'⟩ := hN
  have _ : Module.Projective R N' := (IsSummand.of_isCompl_left hNN'.symm).projective
  exact Module.Projective.of_equiv' (N.quotientEquivOfIsCompl N' hNN').symm

/-- In a projective module `M`, `N` is a direct summand if and only if `M ⧸ N` is projective. -/
theorem isSummand_iff_projective_quotient [Module.Projective R M] (N : Submodule R M) :
    IsSummand N ↔ Module.Projective R (M ⧸ N) :=
  ⟨fun hN ↦ hN.projective_quotient, fun _ ↦ isSummand_of_projective_quotient N⟩

/-- Lift a complement `C'` of `N.comap L.subtype` inside `↥L` to a submodule `C'.map L.subtype`
of `M` satisfying `C ≤ L`, `N ⊔ C = L`, `Disjoint N C`, and `C ≃ₗ[R] L ⧸ N`. -/
theorem map_subtype_of_isCompl_comap {N L : Submodule R M} (hNL : N ≤ L)
    {C' : Submodule R ↥L} (hC' : IsCompl (N.comap L.subtype) C') :
    C'.map L.subtype ≤ L ∧ N ⊔ C'.map L.subtype = L ∧ Disjoint N (C'.map L.subtype) ∧
      Nonempty (↥(C'.map L.subtype) ≃ₗ[R] ↥L ⧸ N.comap L.subtype) := by
  have hCL : C'.map L.subtype ≤ L := by rintro _ ⟨y, -, rfl⟩; exact y.2
  refine ⟨hCL, le_antisymm (sup_le hNL hCL) fun x hx ↦ ?_, disjoint_def.mpr ?_, ?_⟩
  · have htop : (⟨x, hx⟩ : ↥L) ∈ N.comap L.subtype ⊔ C' := by rw [hC'.sup_eq_top]; trivial
    rcases mem_sup.mp htop with ⟨a, ha, b, hb, hab⟩
    have hx_eq : x = (a : M) + (b : M) := (congrArg Subtype.val hab).symm
    rw [hx_eq]; exact add_mem_sup ha (mem_map_of_mem hb)
  · rintro _ hxN ⟨y, hyC', rfl⟩; have hy0 : y = 0 := hC'.disjoint.le_bot ⟨hxN, hyC'⟩; simp [hy0]
  · exact ⟨(C'.equivMapOfInjective L.subtype Subtype.val_injective).symm ≪≫ₗ
      ((N.comap L.subtype).quotientEquivOfIsCompl C' hC').symm⟩

/-- If `N ≤ L` are submodules of `M` with `M ⧸ N` and `M ⧸ L` projective, then `L ⧸ N` is
projective. -/
theorem projective_quotient_of_le_of_projective_quotient {N L : Submodule R M} (hNL : N ≤ L)
    [Module.Projective R (M ⧸ N)] [Module.Projective R (M ⧸ L)] :
    Module.Projective R (↥L ⧸ N.comap L.subtype) := by
  obtain ⟨K, hLK⟩ := isSummand_of_projective_quotient L
  let N_L : Submodule R ↥L := N.comap L.subtype
  let incl : (↥L ⧸ N_L) →ₗ[R] M ⧸ N := N_L.liftQ (N.mkQ ∘ₗ L.subtype) fun _ hx ↦ by
    simpa [N_L, mkQ_apply, Submodule.Quotient.mk_eq_zero] using hx
  let retr : (M ⧸ N) →ₗ[R] ↥L ⧸ N_L := N.liftQ (N_L.mkQ ∘ₗ L.projectionOnto K hLK) fun x hx ↦ by
    simp [L.projectionOnto_apply_of_mem_left hLK (hNL hx), N_L, mkQ_apply,
      Submodule.Quotient.mk_eq_zero, hx]
  refine Module.Projective.of_split incl retr (LinearMap.ext fun q ↦ ?_)
  exact Submodule.Quotient.induction_on _ q fun x ↦ by
    simp [incl, retr, L.projectionOnto_apply_left hLK x]

/-- Nested complemented submodules are locally complemented: if `N ≤ L` are submodules of `M`
with `M ⧸ N` and `M ⧸ L` projective, then `L ⧸ N` is projective, `N` is a direct summand inside
`L`, and `∃ C ≤ L, N ⊔ C = L ∧ Disjoint N C ∧ Module.Projective R C`. -/
theorem exists_compl_of_le_of_projective_quotient {N L : Submodule R M} (hNL : N ≤ L)
    [Module.Projective R (M ⧸ N)] [Module.Projective R (M ⧸ L)] :
    Module.Projective R (↥L ⧸ N.comap L.subtype) ∧ IsSummand (N.comap L.subtype) ∧
      ∃ C : Submodule R M, C ≤ L ∧ N ⊔ C = L ∧ Disjoint N C ∧ Module.Projective R C := by
  have hproj : Module.Projective R (↥L ⧸ N.comap L.subtype) :=
    projective_quotient_of_le_of_projective_quotient hNL
  obtain ⟨C', hC'⟩ := isSummand_of_projective_quotient (N.comap L.subtype)
  obtain ⟨hCL, hsup, hdisj, ⟨e⟩⟩ := map_subtype_of_isCompl_comap hNL hC'
  exact ⟨hproj, ⟨C', hC'⟩, ⟨C'.map L.subtype, hCL, hsup, hdisj, Module.Projective.of_equiv' e.symm⟩⟩

/-- In a projective module `M`, if `N ≤ L` are direct summands of `M`, then `L ⧸ N` is projective
and `N` is complemented inside `L` by a projective submodule `C ≤ L`. -/
theorem exists_compl_of_le_of_isSummand [Module.Projective R M] {N L : Submodule R M}
    (hNL : N ≤ L) (hN : IsSummand N) (hL : IsSummand L) :
    Module.Projective R (↥L ⧸ N.comap L.subtype) ∧
      ∃ C : Submodule R M, C ≤ L ∧ N ⊔ C = L ∧ Disjoint N C ∧ Module.Projective R C := by
  have _ : Module.Projective R (M ⧸ N) := hN.projective_quotient
  have _ : Module.Projective R (M ⧸ L) := hL.projective_quotient
  obtain ⟨hproj, -, hC⟩ := exists_compl_of_le_of_projective_quotient hNL; exact ⟨hproj, hC⟩

end DirectSummandRing

/-- A poset filtration of an `R`-module `M` indexed by a poset `P` is a monotone family
`F : P → Submodule R M` attaining `⊥` (`(F1)`) and `⊤` (`(F2)`). -/
structure PosetFiltration (R M P : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [PartialOrder P] where
  /-- The underlying submodule-valued function `p ↦ F_p`. -/
  toFun : P → Submodule R M
  /-- `(F1)`: there exists `p : P` with `F_p = ⊥`. -/
  exists_bot : ∃ p : P, toFun p = ⊥
  /-- `(F2)`: there exists `q : P` with `F_q = ⊤`. -/
  exists_top : ∃ q : P, toFun q = ⊤
  /-- `(F3)`: `F` is order-preserving (`p ≤ q → F_p ≤ F_q`). -/
  mono' : Monotone toFun

namespace PosetFiltration

section GeneralPoset

variable {R M P : Type*} [Ring R] [AddCommGroup M] [Module R M] [PartialOrder P]

/-- Coercion of a poset filtration to its underlying submodule family `P → Submodule R M`. -/
instance instFunLike : FunLike (PosetFiltration R M P) P (Submodule R M) where
  coe F := F.toFun
  coe_injective F G h := by cases F; cases G; congr

@[simp] theorem toFun_eq_coe (F : PosetFiltration R M P) : F.toFun = F := rfl
@[simp] theorem coe_mk (f : P → Submodule R M) (hb : ∃ p, f p = ⊥) (ht : ∃ q, f q = ⊤)
    (hm : Monotone f) : ⇑(mk f hb ht hm) = f := rfl
@[ext] theorem ext {F G : PosetFiltration R M P} (h : ∀ p, F p = G p) : F = G := DFunLike.ext F G h

/-- Every poset filtration is monotone (`p ≤ q → F p ≤ F q`). -/
theorem mono (F : PosetFiltration R M P) : Monotone F := F.mono'

/-- The index poset of any poset filtration is nonempty. -/
theorem nonempty_index (F : PosetFiltration R M P) : Nonempty P := ⟨F.exists_bot.choose⟩

@[simp] theorem apply_bot [OrderBot P] (F : PosetFiltration R M P) : F ⊥ = ⊥ :=
  let ⟨_, hp⟩ := F.exists_bot; le_bot_iff.mp (hp ▸ F.mono bot_le)
@[simp] theorem apply_top [OrderTop P] (F : PosetFiltration R M P) : F ⊤ = ⊤ :=
  let ⟨_, hq⟩ := F.exists_top; top_le_iff.mp (hq ▸ F.mono le_top)

/-- Strict-predecessor supremum `F_{< p} = ∑_{q < p} F_q` of a poset filtration at `p : P`. -/
def ltSup (F : PosetFiltration R M P) (p : P) : Submodule R M := ⨆ q < p, F q
theorem ltSup_def (F : PosetFiltration R M P) (p : P) : F.ltSup p = ⨆ q < p, F q := rfl
theorem ltSup_le (F : PosetFiltration R M P) (p : P) : F.ltSup p ≤ F p :=
  iSup₂_le fun _ hq ↦ F.mono hq.le
theorem le_ltSup_of_lt (F : PosetFiltration R M P) {q p : P} (h : q < p) : F q ≤ F.ltSup p :=
  le_iSup₂_of_le q h le_rfl
theorem ltSup_mono (F : PosetFiltration R M P) : Monotone F.ltSup :=
  fun _ _ hpq ↦ iSup₂_le fun _ hq ↦ F.le_ltSup_of_lt (lt_of_lt_of_le hq hpq)
theorem ltSup_eq_bot_of_isMin (F : PosetFiltration R M P) {p : P} (hp : IsMin p) :
    F.ltSup p = ⊥ := by simp only [ltSup, iSup_eq_bot]; exact fun _ hqp ↦ (hp.not_lt hqp).elim
@[simp] theorem ltSup_bot [OrderBot P] (F : PosetFiltration R M P) : F.ltSup ⊥ = ⊥ :=
  F.ltSup_eq_bot_of_isMin isMin_bot

/-- A poset filtration `(F, P)` is embedded if `F p ≤ F q ↔ p ≤ q` for all `p, q : P`. -/
def IsEmbedded (F : PosetFiltration R M P) : Prop := ∀ ⦃p q : P⦄, F p ≤ F q ↔ p ≤ q
theorem isEmbedded_def (F : PosetFiltration R M P) :
    F.IsEmbedded ↔ ∀ ⦃p q : P⦄, F p ≤ F q ↔ p ≤ q := Iff.rfl

/-- An embedded poset filtration bundled as an `OrderEmbedding` into `Submodule R M`. -/
def IsEmbedded.orderEmbedding {F : PosetFiltration R M P} (hF : F.IsEmbedded) :
    P ↪o Submodule R M := OrderEmbedding.ofMapLEIff F fun p q ↦ @hF p q
theorem IsEmbedded.injective {F : PosetFiltration R M P} (hF : F.IsEmbedded) :
    Function.Injective F := hF.orderEmbedding.injective
theorem IsEmbedded.lt_iff_lt {F : PosetFiltration R M P} (hF : F.IsEmbedded) {p q : P} :
    F p < F q ↔ p < q := hF.orderEmbedding.lt_iff_lt

end GeneralPoset

section LinearPoset

variable {R M I : Type*} [Ring R] [AddCommGroup M] [Module R M] [LinearOrder I]

/-- In a linearly ordered index set, if `i ⋖ j`, then `F_{< j} = F_i`. -/
theorem ltSup_eq_of_covBy (F : PosetFiltration R M I) {i j : I} (hij : i ⋖ j) :
    F.ltSup j = F i :=
  le_antisymm (iSup₂_le fun _ hk ↦ F.mono (hij.le_of_lt hk)) (F.le_ltSup_of_lt hij.lt)

/-- A linear poset filtration is an order embedding if and only if it is injective. -/
theorem isEmbedded_iff_injective (F : PosetFiltration R M I) :
    F.IsEmbedded ↔ Function.Injective F := by
  refine ⟨IsEmbedded.injective, fun hinj p q ↦ ⟨fun hle ↦ ?_, fun hpq ↦ F.mono hpq⟩⟩
  rcases le_total p q with hpq | hqp; · exact hpq
  · exact (hinj (le_antisymm hle (F.mono hqp))).le

theorem isEmbedded_of_strictMono {F : PosetFiltration R M I} (hF : StrictMono F) : F.IsEmbedded :=
  (isEmbedded_iff_injective F).mpr hF.injective

/-- Every embedded linear filtration has a least index realizing `⊥` and a greatest index
realizing `⊤`. -/
theorem IsEmbedded.exists_least_and_greatest {F : PosetFiltration R M I} (hF : F.IsEmbedded) :
    (∃ i₀ : I, (∀ i : I, i₀ ≤ i) ∧ F i₀ = ⊥) ∧
      (∃ i_top : I, (∀ i : I, i ≤ i_top) ∧ F i_top = ⊤) := by
  constructor
  · obtain ⟨i₀, hi₀⟩ := F.exists_bot; have hi₀' : F i₀ = ⊥ := hi₀
    exact ⟨i₀, fun i ↦ hF.mp (by simp [hi₀']), hi₀'⟩
  · obtain ⟨i_top, hi_top⟩ := F.exists_top; have hi_top' : F i_top = ⊤ := hi_top
    exact ⟨i_top, fun i ↦ hF.mp (by simp [hi_top']), hi_top'⟩
theorem IsEmbedded.exists_least_eq_bot {F : PosetFiltration R M I} (hF : F.IsEmbedded) :
    ∃ i₀ : I, (∀ i : I, i₀ ≤ i) ∧ F i₀ = ⊥ := hF.exists_least_and_greatest.1
theorem IsEmbedded.exists_greatest_eq_top {F : PosetFiltration R M I} (hF : F.IsEmbedded) :
    ∃ i_top : I, (∀ i : I, i ≤ i_top) ∧ F i_top = ⊤ := hF.exists_least_and_greatest.2

end LinearPoset

section SequenceExamples

/-- Submodule of `ℕ →₀ R` consisting of sequences supported on indices `< k`. -/
def finsuppPrefixSubmodule (R : Type*) [Semiring R] (k : ℕ) : Submodule R (ℕ →₀ R) where
  carrier := { f : ℕ →₀ R | ∀ n : ℕ, k ≤ n → f n = 0 }
  zero_mem' _ _ := rfl
  add_mem' hf hg n hn := by simp [hf n hn, hg n hn]
  smul_mem' _ f hf n hn := by simp [hf n hn]

@[simp, grind =] theorem mem_finsuppPrefixSubmodule_iff {R : Type*} [Semiring R] {k : ℕ}
    {f : ℕ →₀ R} : f ∈ finsuppPrefixSubmodule R k ↔ ∀ n : ℕ, k ≤ n → f n = 0 := Iff.rfl
@[simp] theorem finsuppPrefixSubmodule_zero (R : Type*) [Semiring R] :
    finsuppPrefixSubmodule R 0 = ⊥ := by ext f; simp [Finsupp.ext_iff]

/-- Standard `(ω + 1)`-filtration `E` on `ℕ →₀ R` (`WithTop ℕ`). -/
noncomputable def finsuppWithTopNat (R : Type*) [Ring R] :
    PosetFiltration R (ℕ →₀ R) (WithTop ℕ) where
  toFun | ⊤ => ⊤ | (k : ℕ) => finsuppPrefixSubmodule R k
  exists_bot := ⟨((0 : ℕ) : WithTop ℕ), finsuppPrefixSubmodule_zero R⟩
  exists_top := ⟨⊤, rfl⟩
  mono'
    | _, ⊤, _ => le_top
    | ⊤, (l : ℕ), hij => (WithTop.not_top_le_coe l hij).elim
    | (k : ℕ), (l : ℕ), hij => fun _ hf n hn ↦ hf n ((WithTop.coe_le_coe.mp hij).trans hn)

@[simp] theorem finsuppWithTopNat_top (R : Type*) [Ring R] : finsuppWithTopNat R ⊤ = ⊤ := rfl
@[simp] theorem finsuppWithTopNat_coe (R : Type*) [Ring R] (k : ℕ) :
    finsuppWithTopNat R (k : WithTop ℕ) = finsuppPrefixSubmodule R k := rfl

/-- Over any nontrivial ring `R`, the standard `(ω + 1)`-filtration on `ℕ →₀ R` is embedded. -/
theorem isEmbedded_finsuppWithTopNat (R : Type*) [Ring R] [Nontrivial R] :
    (finsuppWithTopNat R).IsEmbedded := by
  refine isEmbedded_of_strictMono fun i j hlt ↦
    lt_of_le_of_ne ((finsuppWithTopNat R).mono hlt.le) ?_
  cases i with
  | top => exact (not_top_lt hlt).elim
  | coe k =>
    intro heq
    have hmem : Finsupp.single k (1 : R) ∈ finsuppWithTopNat R j := by
      cases j with
      | top => trivial
      | coe l =>
        have := WithTop.coe_lt_coe.mp hlt; exact fun _ _ ↦ Finsupp.single_eq_of_ne (by omega)
    have h0 : (Finsupp.single k (1 : R)) k = 0 := (heq ▸ hmem) k le_rfl; simp at h0

/-- The linear order `WithBot ℕᵒᵈ` (`{-∞} ∪ ℤ_{≤ 0}`) is not well-founded. -/
theorem not_wellFoundedLT_withBot_natOrderDual : ¬ WellFoundedLT (WithBot ℕᵒᵈ) := by
  intro hwf
  let S : Set (WithBot ℕᵒᵈ) := Set.range fun k : ℕ ↦ ((OrderDual.toDual k : ℕᵒᵈ) : WithBot ℕᵒᵈ)
  have hS : S.Nonempty := ⟨((OrderDual.toDual 0 : ℕᵒᵈ) : WithBot ℕᵒᵈ), 0, rfl⟩
  obtain ⟨k, hk⟩ := (wellFounded_lt.min_mem S hS : wellFounded_lt.min S hS ∈ S)
  have hlt : ((OrderDual.toDual (k + 1) : ℕᵒᵈ) : WithBot ℕᵒᵈ) < wellFounded_lt.min S hS :=
    hk ▸ WithBot.coe_lt_coe.mpr (OrderDual.toDual_lt_toDual.mpr (Nat.lt_succ_self k))
  exact wellFounded_lt.not_lt_min S ⟨k + 1, rfl⟩ hlt

/-- Tail submodule of `ℕ →₀ R` consisting of sequences whose first `k` coordinates vanish. -/
def finsuppTailSubmodule (R : Type*) [Semiring R] (k : ℕ) : Submodule R (ℕ →₀ R) where
  carrier := { f : ℕ →₀ R | ∀ n : ℕ, n < k → f n = 0 }
  zero_mem' _ _ := rfl
  add_mem' hf hg n hn := by simp [hf n hn, hg n hn]
  smul_mem' _ f hf n hn := by simp [hf n hn]

@[simp, grind =] theorem mem_finsuppTailSubmodule_iff {R : Type*} [Semiring R] {k : ℕ}
    {f : ℕ →₀ R} : f ∈ finsuppTailSubmodule R k ↔ ∀ n : ℕ, n < k → f n = 0 := Iff.rfl
@[simp] theorem finsuppTailSubmodule_zero (R : Type*) [Semiring R] :
    finsuppTailSubmodule R 0 = ⊤ := by ext f; simp

/-- Linear `(WithBot ℕᵒᵈ)`-filtration `F` (`{-∞} ∪ ℤ_{≤ 0}`) on `ℕ →₀ R`. -/
noncomputable def finsuppWithBotNatDual (R : Type*) [Ring R] :
    PosetFiltration R (ℕ →₀ R) (WithBot ℕᵒᵈ) where
  toFun | ⊥ => ⊥ | (k : ℕᵒᵈ) => finsuppTailSubmodule R (OrderDual.ofDual k)
  exists_bot := ⟨⊥, rfl⟩
  exists_top := ⟨((OrderDual.toDual 0 : ℕᵒᵈ) : WithBot ℕᵒᵈ), finsuppTailSubmodule_zero R⟩
  mono'
    | ⊥, _, _ => bot_le
    | (k : ℕᵒᵈ), ⊥, hij => (WithBot.not_coe_le_bot k hij).elim
    | (k : ℕᵒᵈ), (l : ℕᵒᵈ), hij => fun _ hf n hn ↦
      hf n (lt_of_lt_of_le hn (OrderDual.ofDual_le_ofDual.mpr (WithBot.coe_le_coe.mp hij)))

@[simp] theorem finsuppWithBotNatDual_bot (R : Type*) [Ring R] :
    finsuppWithBotNatDual R ⊥ = ⊥ := rfl
@[simp] theorem finsuppWithBotNatDual_coe (R : Type*) [Ring R] (k : ℕ) :
    finsuppWithBotNatDual R ((OrderDual.toDual k : ℕᵒᵈ) : WithBot ℕᵒᵈ) =
      finsuppTailSubmodule R k := rfl

/-- Over any nontrivial ring `R`, `finsuppWithBotNatDual R` on `ℕ →₀ R` is embedded. -/
theorem isEmbedded_finsuppWithBotNatDual (R : Type*) [Ring R] [Nontrivial R] :
    (finsuppWithBotNatDual R).IsEmbedded := by
  refine isEmbedded_of_strictMono fun i j hlt ↦
    lt_of_le_of_ne ((finsuppWithBotNatDual R).mono hlt.le) ?_
  cases j with
  | bot => exact (not_lt_bot hlt).elim
  | coe l =>
    intro heq
    have hmem_i : Finsupp.single (OrderDual.ofDual l) (1 : R) ∈ finsuppWithBotNatDual R i :=
      heq ▸ fun _ hn ↦ Finsupp.single_eq_of_ne hn.ne
    cases i with
    | bot => simp at hmem_i
    | coe k =>
      have h0 := hmem_i (OrderDual.ofDual l)
        (OrderDual.ofDual_lt_ofDual.mpr (WithBot.coe_lt_coe.mp hlt))
      simp at h0

/-- Tail submodule of `ℕ → R` consisting of sequences whose first `k` coordinates vanish. -/
def piTailSubmodule (R : Type*) [Semiring R] (k : ℕ) : Submodule R (ℕ → R) where
  carrier := { f : ℕ → R | ∀ n : ℕ, n < k → f n = 0 }
  zero_mem' _ _ := rfl
  add_mem' hf hg n hn := by simp [hf n hn, hg n hn]
  smul_mem' _ f hf n hn := by simp [hf n hn]

@[simp, grind =] theorem mem_piTailSubmodule_iff {R : Type*} [Semiring R] {k : ℕ} {f : ℕ → R} :
    f ∈ piTailSubmodule R k ↔ ∀ n : ℕ, n < k → f n = 0 := Iff.rfl
@[simp] theorem piTailSubmodule_zero (R : Type*) [Semiring R] : piTailSubmodule R 0 = ⊤ := by
  ext f; simp

/-- Linear `(WithBot ℕᵒᵈ)`-filtration `G` (`{-∞} ∪ ℤ_{≤ 0}`) on `ℕ → R`. -/
def piWithBotNatDual (R : Type*) [Ring R] : PosetFiltration R (ℕ → R) (WithBot ℕᵒᵈ) where
  toFun | ⊥ => ⊥ | (k : ℕᵒᵈ) => piTailSubmodule R (OrderDual.ofDual k)
  exists_bot := ⟨⊥, rfl⟩
  exists_top := ⟨((OrderDual.toDual 0 : ℕᵒᵈ) : WithBot ℕᵒᵈ), piTailSubmodule_zero R⟩
  mono'
    | ⊥, _, _ => bot_le
    | (k : ℕᵒᵈ), ⊥, hij => (WithBot.not_coe_le_bot k hij).elim
    | (k : ℕᵒᵈ), (l : ℕᵒᵈ), hij => fun _ hf n hn ↦
      hf n (lt_of_lt_of_le hn (OrderDual.ofDual_le_ofDual.mpr (WithBot.coe_le_coe.mp hij)))

@[simp] theorem piWithBotNatDual_bot (R : Type*) [Ring R] : piWithBotNatDual R ⊥ = ⊥ := rfl
@[simp] theorem piWithBotNatDual_coe (R : Type*) [Ring R] (k : ℕ) :
    piWithBotNatDual R ((OrderDual.toDual k : ℕᵒᵈ) : WithBot ℕᵒᵈ) = piTailSubmodule R k := rfl

/-- Over any nontrivial ring `R`, `piWithBotNatDual R` on `ℕ → R` is embedded. -/
theorem isEmbedded_piWithBotNatDual (R : Type*) [Ring R] [Nontrivial R] :
    (piWithBotNatDual R).IsEmbedded := by
  refine isEmbedded_of_strictMono fun i j hlt ↦
    lt_of_le_of_ne ((piWithBotNatDual R).mono hlt.le) ?_
  cases j with
  | bot => exact (not_lt_bot hlt).elim
  | coe l =>
    intro heq
    have hmem_j : Pi.single (OrderDual.ofDual l) (1 : R) ∈
        piWithBotNatDual R (l : WithBot ℕᵒᵈ) := fun _ hn ↦ by simp [hn.ne]
    have hmem_i : Pi.single (OrderDual.ofDual l) (1 : R) ∈ piWithBotNatDual R i := heq ▸ hmem_j
    cases i with
    | bot => have h0 := congrFun hmem_i (OrderDual.ofDual l); simp at h0
    | coe k =>
      have hmk : OrderDual.ofDual l < OrderDual.ofDual k :=
        OrderDual.ofDual_lt_ofDual.mpr (WithBot.coe_lt_coe.mp hlt)
      have h0 := hmem_i (OrderDual.ofDual l) hmk; simp at h0

end SequenceExamples

section GradationsAndAlmostGradations

variable {R M P : Type*} [Ring R] [AddCommGroup M] [Module R M] [PartialOrder P]

/-- A family `C : P → Submodule R M` is a gradation of `(F, P)` (`(G1)`) if for every `p : P`,
`F_p = ⨁_{q ≤ p} C_q`. -/
def IsGradation (F : PosetFiltration R M P) (C : P → Submodule R M) : Prop :=
  ∀ p : P, (⨆ q ≤ p, C q) = F p ∧ _root_.iSupIndep (fun q : { q : P // q ≤ p } ↦ C q.1)

theorem isGradation_def (F : PosetFiltration R M P) (C : P → Submodule R M) :
    F.IsGradation C ↔
      ∀ p : P, (⨆ q ≤ p, C q) = F p ∧ _root_.iSupIndep (fun q : { q : P // q ≤ p } ↦ C q.1) :=
  Iff.rfl

/-- A family `C : P → Submodule R M` is an almost gradation of `(F, P)` (`(AG1)`) if for every
`p : P`, `F_p = F_{< p} ⊕ C_p`. -/
def IsAlmostGradation (F : PosetFiltration R M P) (C : P → Submodule R M) : Prop :=
  ∀ p : P, F.ltSup p ⊔ C p = F p ∧ Disjoint (F.ltSup p) (C p)
theorem isAlmostGradation_def (F : PosetFiltration R M P) (C : P → Submodule R M) :
    F.IsAlmostGradation C ↔ ∀ p : P, F.ltSup p ⊔ C p = F p ∧ Disjoint (F.ltSup p) (C p) := Iff.rfl

/-- A family `C : P → Submodule R M` spans `(F, P)` if `F_p = ∑_{q ≤ p} C_q` for all `p : P`. -/
def Spans (F : PosetFiltration R M P) (C : P → Submodule R M) : Prop :=
  ∀ p : P, (⨆ q ≤ p, C q) = F p
theorem spans_def (F : PosetFiltration R M P) (C : P → Submodule R M) :
    F.Spans C ↔ ∀ p : P, (⨆ q ≤ p, C q) = F p := Iff.rfl

theorem IsAlmostGradation.le_apply {F : PosetFiltration R M P} {C : P → Submodule R M}
    (hC : F.IsAlmostGradation C) (p : P) : C p ≤ F p := le_sup_right.trans_eq (hC p).1
theorem IsGradation.spans {F : PosetFiltration R M P} {C : P → Submodule R M}
    (hC : F.IsGradation C) : F.Spans C := fun p ↦ (hC p).1

theorem IsGradation.biSup_lt_eq_ltSup {F : PosetFiltration R M P} {C : P → Submodule R M}
    (hC : F.IsGradation C) (p : P) : (⨆ q < p, C q) = F.ltSup p := by
  refine le_antisymm (iSup₂_le fun q hqp ↦ ?_) (iSup₂_le fun q hqp ↦ ?_)
  · calc C q ≤ ⨆ r ≤ q, C r := le_iSup₂_of_le q le_rfl le_rfl
      _ = F q := (hC q).1
      _ ≤ F.ltSup p := F.le_ltSup_of_lt hqp
  · rw [← (hC q).1]; exact iSup₂_le fun r hrq ↦ le_iSup₂_of_le r (lt_of_le_of_lt hrq hqp) le_rfl

theorem IsGradation.iSupIndep_lt {F : PosetFiltration R M P} {C : P → Submodule R M}
    (hC : F.IsGradation C) (p : P) : _root_.iSupIndep (fun q : { q : P // q < p } ↦ C q.1) := by
  let ι : { q : P // q < p } → { q : P // q ≤ p } := fun q ↦ ⟨q.1, q.2.le⟩
  have hι : Function.Injective ι := by rintro ⟨x, _⟩ ⟨y, _⟩ h; cases h; rfl
  exact ((hC p).2).comp hι

/-- If `C` is a gradation of `(F, P)`, then `F_{< p} = ⨁_{q < p} C_q` for every `p : P`. -/
theorem IsGradation.ltSup_directSum {F : PosetFiltration R M P} {C : P → Submodule R M}
    (hC : F.IsGradation C) (p : P) :
    (⨆ q < p, C q) = F.ltSup p ∧ _root_.iSupIndep (fun q : { q : P // q < p } ↦ C q.1) :=
  ⟨hC.biSup_lt_eq_ltSup p, hC.iSupIndep_lt p⟩

/-- Every gradation of a poset filtration `(F, P)` is an almost gradation of `(F, P)`. -/
theorem IsGradation.isAlmostGradation {F : PosetFiltration R M P} {C : P → Submodule R M}
    (hC : F.IsGradation C) : F.IsAlmostGradation C := fun p ↦ by
  constructor
  · rw [← hC.biSup_lt_eq_ltSup p, ← (hC p).1]
    refine le_antisymm (sup_le (iSup₂_le fun q hqp ↦ le_iSup₂_of_le q hqp.le le_rfl)
      (le_iSup₂_of_le p le_rfl le_rfl)) (iSup₂_le fun q hqp ↦ ?_)
    rcases lt_or_eq_of_le hqp with hlt | rfl
    · refine le_trans ?_ le_sup_left; exact le_iSup₂_of_le q hlt le_rfl
    · exact le_sup_right
  · have hdisj := (iSupIndep_def.mp (hC p).2 ⟨p, le_rfl⟩).symm
    have heq : (⨆ (q : { q : P // q ≤ p }) (_ : q ≠ ⟨p, le_rfl⟩), C q.1) = F.ltSup p := by
      rw [← hC.biSup_lt_eq_ltSup p]
      refine le_antisymm (iSup₂_le fun q hqne ↦ ?_) (iSup₂_le fun q hlt ↦ ?_)
      · exact le_iSup₂_of_le q.1 (lt_of_le_of_ne q.2 fun he ↦ hqne (Subtype.ext he)) le_rfl
      · exact le_iSup₂_of_le ⟨q, hlt.le⟩ (fun h ↦ hlt.ne (congrArg Subtype.val h)) le_rfl
    rwa [heq] at hdisj

/-- Characterization of gradations via almost gradations, spanning, and principal-ideal
independence. -/
theorem isGradation_iff_isAlmostGradation_and_spans_and_forall_iSupIndep
    (F : PosetFiltration R M P) (C : P → Submodule R M) :
    F.IsGradation C ↔ F.IsAlmostGradation C ∧ F.Spans C ∧
        ∀ p : P, _root_.iSupIndep (fun q : { q : P // q ≤ p } ↦ C q.1) :=
  ⟨fun hC ↦ ⟨hC.isAlmostGradation, hC.spans, fun p ↦ (hC p).2⟩,
    fun ⟨_, hsp, hind⟩ p ↦ ⟨hsp p, hind p⟩⟩

/-- Any spanning globally independent family `C : P → Submodule R M` is a gradation of `(F, P)`. -/
theorem isGradation_of_spans_of_iSupIndep {F : PosetFiltration R M P} {C : P → Submodule R M}
    (hsp : F.Spans C) (hind : _root_.iSupIndep C) : F.IsGradation C :=
  fun p ↦ ⟨hsp p, hind.comp Subtype.val_injective⟩

/-- On a directed poset `P`, any gradation `C` of `(F, P)` is globally `iSupIndep` on `P`. -/
theorem IsGradation.iSupIndep_of_isDirected [IsDirectedOrder P] {F : PosetFiltration R M P}
    {C : P → Submodule R M} (hC : F.IsGradation C) : _root_.iSupIndep C := by
  have _ : Nonempty P := F.nonempty_index
  rw [iSupIndep_iff_supIndep]; intro s; obtain ⟨p, hp⟩ := s.exists_le
  rw [← iSupIndep_comp_coe_iff_supIndep]
  let ι : s → { q : P // q ≤ p } := fun x ↦ ⟨x.1, hp x.1 x.2⟩
  have hι : Function.Injective ι := by rintro ⟨x, _⟩ ⟨y, _⟩ h; cases h; rfl
  exact ((hC p).2).comp hι

/-- On a directed poset `P`, gradations coincide with spanning globally independent almost
gradations. -/
theorem isGradation_iff_isAlmostGradation_and_spans_and_iSupIndep [IsDirectedOrder P]
    (F : PosetFiltration R M P) (C : P → Submodule R M) :
    F.IsGradation C ↔ F.IsAlmostGradation C ∧ F.Spans C ∧ _root_.iSupIndep C :=
  ⟨fun hC ↦ ⟨hC.isAlmostGradation, hC.spans, hC.iSupIndep_of_isDirected⟩,
    fun ⟨_, hsp, hind⟩ ↦ isGradation_of_spans_of_iSupIndep hsp hind⟩

end GradationsAndAlmostGradations

section LinearIndependenceAndIntersections

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every almost gradation of a linear filtration `(F, I)` is independent (`iSupIndep`). -/
theorem IsAlmostGradation.iSupIndep {I : Type*} [LinearOrder I] {F : PosetFiltration R M I}
    {C : I → Submodule R M} (hC : F.IsAlmostGradation C) : _root_.iSupIndep C := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v hv hsum
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact fun i hi ↦ (Finset.notMem_empty i hi).elim
    · let m : I := s.max' hs; have hm : m ∈ s := s.max'_mem hs
      have herase_mem : ∑ j ∈ s.erase m, v j ∈ F.ltSup m := Submodule.sum_mem _ fun j hj ↦
        F.le_ltSup_of_lt (lt_of_le_of_ne (s.le_max' j (Finset.mem_of_mem_erase hj))
          (Finset.ne_of_mem_erase hj)) (hC.le_apply j (hv j (Finset.mem_of_mem_erase hj)))
      have hadd : v m + ∑ j ∈ s.erase m, v j = 0 := by rwa [← Finset.add_sum_erase _ _ hm] at hsum
      have hneg_eq : -v m = ∑ j ∈ s.erase m, v j := by
        calc -v m = -v m + (v m + ∑ j ∈ s.erase m, v j) := by rw [hadd, add_zero]
          _ = ∑ j ∈ s.erase m, v j := neg_add_cancel_left (v m) _
      have hvm : v m = 0 := neg_eq_zero.mp <|
        (hC m).2.le_bot ⟨hneg_eq ▸ herase_mem, Submodule.neg_mem _ (hv m hm)⟩
      have herase_zero : ∀ j ∈ s.erase m, v j = 0 :=
        ih (s.erase m) (Finset.erase_ssubset hm) v
          (fun j hj ↦ hv j (Finset.mem_of_mem_erase hj)) (by simpa [hvm] using hadd)
      intro i hi; rcases eq_or_ne i m with rfl | hne; · exact hvm
      · exact herase_zero i (Finset.mem_erase.mpr ⟨hne, hi⟩)

/-- The intersection filtration `E ∩ F` indexed by `P × Q`, sending `(p, q)` to `E p ⊓ F q`. -/
def inter {P Q : Type*} [PartialOrder P] [PartialOrder Q] (E : PosetFiltration R M P)
    (F : PosetFiltration R M Q) : PosetFiltration R M (P × Q) where
  toFun pq := E pq.1 ⊓ F pq.2
  exists_bot := by
    obtain ⟨p, hp⟩ := E.exists_bot; obtain ⟨q, hq⟩ := F.exists_bot
    have hp' : E p = ⊥ := hp; have hq' : F q = ⊥ := hq; exact ⟨(p, q), by simp [hp', hq']⟩
  exists_top := by
    obtain ⟨p, hp⟩ := E.exists_top; obtain ⟨q, hq⟩ := F.exists_top
    have hp' : E p = ⊤ := hp; have hq' : F q = ⊤ := hq; exact ⟨(p, q), by simp [hp', hq']⟩
  mono' _ _ h := inf_le_inf (E.mono h.1) (F.mono h.2)

theorem inter_def {P Q : Type*} [PartialOrder P] [PartialOrder Q] (E : PosetFiltration R M P)
    (F : PosetFiltration R M Q) : ⇑(E.inter F) = fun pq : P × Q ↦ E pq.1 ⊓ F pq.2 := rfl
@[simp, grind =] theorem inter_apply {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (E : PosetFiltration R M P) (F : PosetFiltration R M Q) (pq : P × Q) :
    E.inter F pq = E pq.1 ⊓ F pq.2 := rfl

/-- For a linear filtration `(F, I)` and any nonempty `J ⊆ I`, the submodule sum `sSup (F '' J)`
has underlying set equal to `⋃ j ∈ J, F_j`. -/
theorem coe_sSup_image_eq_biUnion {I : Type*} [LinearOrder I] (F : PosetFiltration R M I)
    {J : Set I} (hJ : J.Nonempty) :
    ((sSup (F '' J) : Submodule R M) : Set M) = ⋃ j ∈ J, (F j : Set M) := by
  let U : Submodule R M :=
    { carrier := ⋃ j ∈ J, (F j : Set M)
      zero_mem' := let ⟨j₀, hj₀⟩ := hJ; Set.mem_biUnion hj₀ (zero_mem (F j₀))
      add_mem' := fun hx hy ↦ by
        obtain ⟨j₁, hj₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨j₂, hj₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
        rcases le_total j₁ j₂ with h | h
        · exact Set.mem_biUnion hj₂ (add_mem (F.mono h hx₁) hy₂)
        · exact Set.mem_biUnion hj₁ (add_mem hx₁ (F.mono h hy₂))
      smul_mem' := fun r _ hx ↦
        let ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx; Set.mem_biUnion hj (Submodule.smul_mem _ r hxj) }
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun j hj _ hx ↦
    le_sSup (Set.mem_image_of_mem F hj) hx)
  change sSup (F '' J) ≤ U
  rw [sSup_image]; exact iSup₂_le fun j hj _ hx ↦ Set.mem_biUnion hj hx

theorem mem_ltSup_iff_of_exists_lt {I : Type*} [LinearOrder I] (F : PosetFiltration R M I)
    {i : I} (hi : ∃ k : I, k < i) {x : M} : x ∈ F.ltSup i ↔ ∃ k < i, x ∈ F k := by
  have hne : ({ k : I | k < i } : Set I).Nonempty := hi
  have heq : F.ltSup i = sSup (F '' { k : I | k < i }) := by rw [ltSup, sSup_image]; rfl
  rw [heq, ← SetLike.mem_coe, coe_sSup_image_eq_biUnion F hne, Set.mem_iUnion₂]
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, exists_prop]

/-- For linear filtrations `(E, I)` and `(F, J)`,
`[E ∩ F]_{<(i, j)} = (E_i ∩ F_{< j}) + (E_{< i} ∩ F_j)`. -/
theorem inter_ltSup {I J : Type*} [LinearOrder I] [LinearOrder J] (E : PosetFiltration R M I)
    (F : PosetFiltration R M J) (i : I) (j : J) :
    (E.inter F).ltSup (i, j) = (E i ⊓ F.ltSup j) ⊔ (E.ltSup i ⊓ F j) := by
  refine le_antisymm (iSup₂_le fun pq hpq ↦ ?_) (sup_le ?_ ?_)
  · rcases Prod.lt_iff.mp hpq with ⟨hki, hlj⟩ | ⟨hki, hlj⟩
    · exact (inf_le_inf (E.le_ltSup_of_lt hki) (F.mono hlj)).trans le_sup_right
    · exact (inf_le_inf (E.mono hki) (F.le_ltSup_of_lt hlj)).trans le_sup_left
  · by_cases hj : ∃ l : J, l < j
    · intro x ⟨hxE, hxF⟩
      obtain ⟨l, hlj, hxl⟩ := (F.mem_ltSup_iff_of_exists_lt hj).mp hxF
      exact (E.inter F).le_ltSup_of_lt (Prod.mk_lt_mk_iff_right.mpr hlj) ⟨hxE, hxl⟩
    · push Not at hj
      rw [F.ltSup_eq_bot_of_isMin (fun l _ ↦ hj l)]; simp
  · by_cases hi : ∃ k : I, k < i
    · intro x ⟨hxE, hxF⟩
      obtain ⟨k, hki, hxk⟩ := (E.mem_ltSup_iff_of_exists_lt hi).mp hxE
      exact (E.inter F).le_ltSup_of_lt (Prod.mk_lt_mk_iff_left.mpr hki) ⟨hxk, hxF⟩
    · push Not at hi
      rw [E.ltSup_eq_bot_of_isMin (fun k _ ↦ hi k)]; simp

/-- Every almost gradation of the intersection `(E ∩ F, I × J)` of two linear filtrations is
independent (`iSupIndep`). -/
theorem IsAlmostGradation.iSupIndep_inter {I J : Type*} [LinearOrder I] [LinearOrder J]
    {E : PosetFiltration R M I} {F : PosetFiltration R M J} {C : I × J → Submodule R M}
    (hC : (E.inter F).IsAlmostGradation C) : _root_.iSupIndep C := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v hv hsum
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact fun pq hpq ↦ (Finset.notMem_empty pq hpq).elim
    · let im : I := (s.image Prod.fst).max' (hs.image _)
      let fiber : Finset (I × J) := s.filter fun pq ↦ pq.1 = im
      have hfiber : fiber.Nonempty := by
        obtain ⟨pq, hpq, hpq1⟩ := Finset.mem_image.mp ((s.image Prod.fst).max'_mem (hs.image _))
        exact ⟨pq, Finset.mem_filter.mpr ⟨hpq, hpq1⟩⟩
      let jp : J := (fiber.image Prod.snd).max' (hfiber.image _)
      let pq₀ : I × J := (im, jp)
      have hpq₀ : pq₀ ∈ s := by
        obtain ⟨pq, hpq_f, hpq2⟩ :=
          Finset.mem_image.mp ((fiber.image Prod.snd).max'_mem (hfiber.image _))
        obtain ⟨hpq_s, hpq1⟩ := Finset.mem_filter.mp hpq_f
        have heq : pq = pq₀ := Prod.ext hpq1 hpq2; exact heq ▸ hpq_s
      let rem : Finset (I × J) := s.erase pq₀
      let A : Finset (I × J) := rem.filter fun pq ↦ pq.1 < im
      let B : Finset (I × J) := rem.filter fun pq ↦ ¬ pq.1 < im
      have hrem_split : ∑ pq ∈ rem, v pq = (∑ pq ∈ A, v pq) + ∑ pq ∈ B, v pq :=
        (Finset.sum_filter_add_sum_filter_not rem (fun pq ↦ pq.1 < im) v).symm
      have hB_props : ∀ pq ∈ B, pq.1 = im ∧ pq.2 < jp := fun pq hpqB ↦ by
        obtain ⟨hpq_rem, hnot_lt⟩ := Finset.mem_filter.mp hpqB
        have hpq_s : pq ∈ s := Finset.mem_of_mem_erase hpq_rem
        have hpq1_eq : pq.1 = im := le_antisymm
          ((s.image Prod.fst).le_max' pq.1 (Finset.mem_image_of_mem Prod.fst hpq_s))
          (not_lt.mp hnot_lt)
        have hpq2_le : pq.2 ≤ jp := (fiber.image Prod.snd).le_max' pq.2
          (Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hpq_s, hpq1_eq⟩))
        exact ⟨hpq1_eq, lt_of_le_of_ne hpq2_le fun h2 ↦
          Finset.ne_of_mem_erase hpq_rem (Prod.ext hpq1_eq h2)⟩
      have hA_ltSupE : ∑ pq ∈ A, v pq ∈ E.ltSup im := Submodule.sum_mem _ fun pq hpqA ↦ by
        obtain ⟨hpq_rem, hlt1⟩ := Finset.mem_filter.mp hpqA
        exact E.le_ltSup_of_lt hlt1 (hC.le_apply pq (hv pq (Finset.mem_of_mem_erase hpq_rem))).1
      have hB_ltSupInter : ∑ pq ∈ B, v pq ∈ (E.inter F).ltSup pq₀ :=
        Submodule.sum_mem _ fun pq hpqB ↦ by
          obtain ⟨hpq1_eq, hpq2_lt⟩ := hB_props pq hpqB
          have hpq_s : pq ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_filter pq hpqB)
          have hlt : pq < pq₀ := by
            change pq < (im, jp); rw [← Prod.eta pq, hpq1_eq]
            exact Prod.mk_lt_mk_iff_right.mpr hpq2_lt
          exact (E.inter F).le_ltSup_of_lt hlt (hC.le_apply pq (hv pq hpq_s))
      have hB_Fjp : ∑ pq ∈ B, v pq ∈ F jp := Submodule.sum_mem _ fun pq hpqB ↦ by
        obtain ⟨-, hpq2_lt⟩ := hB_props pq hpqB
        have hpq_s : pq ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_filter pq hpqB)
        exact F.mono hpq2_lt.le (hC.le_apply pq (hv pq hpq_s)).2
      have hadd0 : v pq₀ + ∑ pq ∈ rem, v pq = 0 := by rwa [← Finset.add_sum_erase _ _ hpq₀] at hsum
      have htotal : v pq₀ + ((∑ pq ∈ A, v pq) + ∑ pq ∈ B, v pq) = 0 := hrem_split ▸ hadd0
      have hA_eq : ∑ pq ∈ A, v pq = -(v pq₀ + ∑ pq ∈ B, v pq) := by
        calc ∑ pq ∈ A, v pq = -(v pq₀ + ∑ pq ∈ B, v pq) +
            (v pq₀ + ((∑ pq ∈ A, v pq) + ∑ pq ∈ B, v pq)) := by abel
          _ = -(v pq₀ + ∑ pq ∈ B, v pq) := by rw [htotal, add_zero]
      have hA_Fjp : ∑ pq ∈ A, v pq ∈ F jp :=
        hA_eq ▸ Submodule.neg_mem _ (add_mem (hC.le_apply pq₀ (hv pq₀ hpq₀)).2 hB_Fjp)
      have hA_ltSupInter : ∑ pq ∈ A, v pq ∈ (E.inter F).ltSup pq₀ := by
        change ∑ pq ∈ A, v pq ∈ (E.inter F).ltSup (im, jp); rw [inter_ltSup]
        exact Submodule.mem_sup_right ⟨hA_ltSupE, hA_Fjp⟩
      have hneg_eq : -v pq₀ = ∑ pq ∈ rem, v pq := by
        calc -v pq₀ = -v pq₀ + (v pq₀ + ∑ pq ∈ rem, v pq) := by rw [hadd0, add_zero]
          _ = ∑ pq ∈ rem, v pq := neg_add_cancel_left (v pq₀) _
      have hvpq₀ : v pq₀ = 0 := neg_eq_zero.mp <| (hC pq₀).2.le_bot
        ⟨hneg_eq ▸ hrem_split ▸ add_mem hA_ltSupInter hB_ltSupInter,
          Submodule.neg_mem _ (hv pq₀ hpq₀)⟩
      have hrem_zero : ∀ pq ∈ rem, v pq = 0 :=
        ih rem (Finset.erase_ssubset hpq₀) v
          (fun pq hpq ↦ hv pq (Finset.mem_of_mem_erase hpq)) (by simpa [hvpq₀] using hadd0)
      intro pq hpq; rcases eq_or_ne pq pq₀ with rfl | hne; · exact hvpq₀
      · exact hrem_zero pq (Finset.mem_erase.mpr ⟨hne, hpq⟩)

end LinearIndependenceAndIntersections

section FieldSequenceCounterexamples

open Cardinal

private lemma covBy_withBot_natOrderDual (k : ℕ) :
    ((OrderDual.toDual (k + 1) : ℕᵒᵈ) : WithBot ℕᵒᵈ) ⋖
      ((OrderDual.toDual k : ℕᵒᵈ) : WithBot ℕᵒᵈ) := by
  refine ⟨WithBot.coe_lt_coe.mpr (OrderDual.toDual_lt_toDual.mpr (Nat.lt_succ_self k)),
    fun c h1 h2 ↦ ?_⟩
  cases c with
  | bot => exact not_lt_bot h1
  | coe m =>
    have hm1 : OrderDual.ofDual m < k + 1 :=
      OrderDual.ofDual_lt_ofDual.mpr (WithBot.coe_lt_coe.mp h1)
    have hm2 : k < OrderDual.ofDual m := OrderDual.ofDual_lt_ofDual.mpr (WithBot.coe_lt_coe.mp h2)
    omega

/-- Over any field `K`, no almost gradation of `piWithBotNatDual K` on `ℕ → K` spans. -/
theorem IsAlmostGradation.not_spans_piWithBotNatDual {K : Type*} [Field K]
    {C : WithBot ℕᵒᵈ → Submodule K (ℕ → K)} (hC : (piWithBotNatDual K).IsAlmostGradation C) :
    ¬ (piWithBotNatDual K).Spans C := by
  classical
  intro hsp
  have hsingle : ∀ q : WithBot ℕᵒᵈ, ∃ v : ℕ → K, C q ≤ K ∙ v := fun q ↦ by
    cases q with
    | bot => exact ⟨0, (hC.le_apply ⊥).trans (by simp)⟩
    | coe l =>
      let k : ℕ := OrderDual.ofDual l
      let qk : WithBot ℕᵒᵈ := ((OrderDual.toDual k : ℕᵒᵈ) : WithBot ℕᵒᵈ)
      let qsucc : WithBot ℕᵒᵈ := ((OrderDual.toDual (k + 1) : ℕᵒᵈ) : WithBot ℕᵒᵈ)
      have hlt : qsucc < qk :=
        WithBot.coe_lt_coe.mpr (OrderDual.toDual_lt_toDual.mpr (Nat.lt_succ_self k))
      have hinj : ∀ x ∈ C qk, x k = 0 → x = 0 := fun x hxC hxk ↦ by
        have hx_tail : x ∈ piTailSubmodule K k := hC.le_apply qk hxC
        have hx_next : x ∈ piWithBotNatDual K qsucc := fun n hn ↦ by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hnk | hnk
          · exact hx_tail n hnk
          · exact hnk ▸ hxk
        exact (hC qk).2.le_bot ⟨(piWithBotNatDual K).le_ltSup_of_lt hlt hx_next, hxC⟩
      by_cases hbot : C qk = ⊥
      · exact ⟨0, by change C qk ≤ _; simp [hbot]⟩
      · obtain ⟨v, hvC, hv0⟩ := (Submodule.ne_bot_iff (C qk)).mp hbot
        have hvk : v k ≠ 0 := fun h0 ↦ hv0 (hinj v hvC h0)
        refine ⟨v, fun x hxC ↦ Submodule.mem_span_singleton.mpr ⟨(x k) * (v k)⁻¹, ?_⟩⟩
        have hdiff_mem : x - ((x k) * (v k)⁻¹) • v ∈ C qk :=
          sub_mem hxC (Submodule.smul_mem _ _ hvC)
        have hdiff_k : (x - ((x k) * (v k)⁻¹) • v) k = 0 := by simp [mul_assoc, inv_mul_cancel₀ hvk]
        exact (sub_eq_zero.mp (hinj _ hdiff_mem hdiff_k)).symm
  choose v hv using hsingle
  let topIdx : WithBot ℕᵒᵈ := ((OrderDual.toDual 0 : ℕᵒᵈ) : WithBot ℕᵒᵈ)
  have htop_eq : (⨆ q ≤ topIdx, C q) = ⊤ := by
    simpa only [topIdx, piWithBotNatDual_coe, piTailSubmodule_zero] using hsp topIdx
  have hsurj : Function.Surjective (Finsupp.linearCombination K v) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, ← top_le_iff, ← htop_eq]
    exact iSup₂_le fun q _ ↦
      (hv q).trans (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨q, rfl⟩))
  have _ : Infinite (WithBot ℕᵒᵈ) :=
    Infinite.of_injective (fun n : ℕ ↦ ((OrderDual.toDual n : ℕᵒᵈ) : WithBot ℕᵒᵈ)) fun _ _ h ↦
      OrderDual.toDual.injective (WithBot.coe_inj.mp h)
  have hcard_idx : #(WithBot ℕᵒᵈ) = ℵ₀ := Cardinal.mk_eq_aleph0 (WithBot ℕᵒᵈ)
  have hle_aleph0 : Module.rank K (ℕ → K) ≤ ℵ₀ := by
    calc Module.rank K (ℕ → K) ≤ Module.rank K (WithBot ℕᵒᵈ →₀ K) :=
          LinearMap.rank_le_of_surjective _ hsurj
      _ = Cardinal.lift #(WithBot ℕᵒᵈ) := rank_finsupp_self K (WithBot ℕᵒᵈ)
      _ = ℵ₀ := by rw [hcard_idx, Cardinal.lift_aleph0]
  let indicator : (ℕ → Bool) → (ℕ → K) := fun b n ↦ if b n then 1 else 0
  have hind_inj : Function.Injective indicator := fun b₁ b₂ h ↦ funext fun n ↦ by
    have hn := congrFun h n; cases hb₁ : b₁ n <;> cases hb₂ : b₂ n <;> simp_all [indicator]
  have hle_fun : Cardinal.lift #(ℕ → Bool) ≤ #(ℕ → K) := by
    simpa using Cardinal.lift_mk_le_lift_mk_of_injective hind_inj
  have hcantor0 : (ℵ₀ : Cardinal.{0}) < #(ℕ → Bool) := by
    rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_bool]
    simpa only [Cardinal.lift_id] using Cardinal.cantor ℵ₀
  have hlt_cantor : (ℵ₀ : Cardinal) < #(ℕ → K) :=
    (by simpa using Cardinal.lift_lt.mpr hcantor0 : (ℵ₀ : Cardinal) < Cardinal.lift #(ℕ → Bool))
      |>.trans_le hle_fun
  have hrank_inf : Module.rank K (ℕ → K) = #(ℕ → K) := rank_fun_infinite
  exact hlt_cantor.not_ge (hrank_inf ▸ hle_aleph0)

/-- Over any field `K`, `piWithBotNatDual K` on `ℕ → K` admits no gradation. -/
theorem not_exists_isGradation_piWithBotNatDual (K : Type*) [Field K] :
    ¬ ∃ C : WithBot ℕᵒᵈ → Submodule K (ℕ → K), (piWithBotNatDual K).IsGradation C :=
  fun ⟨_, hC⟩ ↦ hC.isAlmostGradation.not_spans_piWithBotNatDual hC.spans

private lemma isAlmostGradation_of_tail_vec {K : Type*} [Ring K] (u : ℕ → (ℕ →₀ K))
    (hu_mem : ∀ k : ℕ, u k ∈ finsuppTailSubmodule K k) (hu_diag : ∀ k : ℕ, u k k = 1) :
    (finsuppWithBotNatDual K).IsAlmostGradation
      (fun | ⊥ => ⊥ | (l : ℕᵒᵈ) => K ∙ u (OrderDual.ofDual l)) := fun j ↦ by
  cases j with
  | bot => simp
  | coe l =>
    let k : ℕ := OrderDual.ofDual l
    have hltSup : (finsuppWithBotNatDual K).ltSup ((OrderDual.toDual k : ℕᵒᵈ) : WithBot ℕᵒᵈ) =
        finsuppTailSubmodule K (k + 1) :=
      ((finsuppWithBotNatDual K).ltSup_eq_of_covBy (covBy_withBot_natOrderDual k)).trans rfl
    change (finsuppWithBotNatDual K).ltSup ((OrderDual.toDual k : ℕᵒᵈ) : WithBot ℕᵒᵈ) ⊔
        (K ∙ u k) = finsuppTailSubmodule K k ∧
      Disjoint ((finsuppWithBotNatDual K).ltSup ((OrderDual.toDual k : ℕᵒᵈ) : WithBot ℕᵒᵈ))
        (K ∙ u k)
    rw [hltSup]
    have hspan_le : (K ∙ u k) ≤ finsuppTailSubmodule K k := by
      rw [Submodule.span_singleton_le_iff_mem]; exact hu_mem k
    refine ⟨le_antisymm (sup_le (fun x hx n hn ↦ hx n (Nat.lt_succ_of_lt hn)) hspan_le)
      fun x hx ↦ ?_, disjoint_def.mpr fun _ hx1 hx2 ↦ ?_⟩
    · let y : ℕ →₀ K := x - (x k) • u k
      have hy : y ∈ finsuppTailSubmodule K (k + 1) := fun n hn ↦ by
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hnk | hnk
        · simp [y, hx n hnk, hu_mem k n hnk]
        · rw [hnk, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hu_diag k, mul_one, sub_self]
      have hz : (x k) • u k ∈ (K ∙ u k) := Submodule.mem_span_singleton.mpr ⟨x k, rfl⟩
      exact (sub_add_cancel x ((x k) • u k)) ▸ add_mem_sup hy hz
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx2
      have hc0 : c = 0 := by simpa [Finsupp.smul_apply, hu_diag k] using hx1 k (Nat.lt_succ_self k)
      simp [hc0]

/-- Difference-vector almost gradation `C` on `finsuppWithBotNatDual K` (`ℕ →₀ K`), sending `⊥` to
`⊥` and `-k` (`toDual k`) to `span {e_k - e_{k+1}}`. -/
noncomputable def finsuppDiffAlmostGradation (K : Type*) [Ring K] :
    WithBot ℕᵒᵈ → Submodule K (ℕ →₀ K)
  | ⊥ => ⊥
  | (k : ℕᵒᵈ) => K ∙ (Finsupp.single (OrderDual.ofDual k) (1 : K) -
      Finsupp.single (OrderDual.ofDual k + 1) (1 : K))

@[simp] theorem finsuppDiffAlmostGradation_bot (K : Type*) [Ring K] :
    finsuppDiffAlmostGradation K ⊥ = ⊥ := rfl
@[simp] theorem finsuppDiffAlmostGradation_coe (K : Type*) [Ring K] (k : ℕ) :
    finsuppDiffAlmostGradation K ((OrderDual.toDual k : ℕᵒᵈ) : WithBot ℕᵒᵈ) =
      K ∙ (Finsupp.single k (1 : K) - Finsupp.single (k + 1) (1 : K)) := rfl

/-- `finsuppDiffAlmostGradation K` is an almost gradation of `finsuppWithBotNatDual K`. -/
theorem isAlmostGradation_finsuppDiffAlmostGradation (K : Type*) [Ring K] :
    (finsuppWithBotNatDual K).IsAlmostGradation (finsuppDiffAlmostGradation K) :=
  isAlmostGradation_of_tail_vec
    (fun k ↦ Finsupp.single k (1 : K) - Finsupp.single (k + 1) (1 : K))
    (fun _ _ hn ↦ by
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hn.ne,
        Finsupp.single_eq_of_ne (Nat.lt_succ_of_lt hn).ne, sub_zero])
    (fun _ ↦ by simp)

/-- Over a nontrivial ring `K`, `finsuppDiffAlmostGradation K` does not span
`finsuppWithBotNatDual K`. -/
theorem not_spans_finsuppDiffAlmostGradation (K : Type*) [Ring K] [Nontrivial K] :
    ¬ (finsuppWithBotNatDual K).Spans (finsuppDiffAlmostGradation K) := by
  intro hsp
  let φ : (ℕ →₀ K) →ₗ[K] K := Finsupp.lsum ℕ fun _ ↦ LinearMap.id
  have hker : ∀ q : WithBot ℕᵒᵈ, finsuppDiffAlmostGradation K q ≤ LinearMap.ker φ := fun q ↦ by
    cases q with
    | bot => simp
    | coe l =>
      change finsuppDiffAlmostGradation K
        ((OrderDual.toDual (OrderDual.ofDual l) : ℕᵒᵈ) : WithBot ℕᵒᵈ) ≤ LinearMap.ker φ
      rw [finsuppDiffAlmostGradation_coe, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
        map_sub]; simp [φ]
  let topIdx : WithBot ℕᵒᵈ := ((OrderDual.toDual 0 : ℕᵒᵈ) : WithBot ℕᵒᵈ)
  have htop_eq : (⨆ q ≤ topIdx, finsuppDiffAlmostGradation K q) = ⊤ := by
    simpa only [topIdx, finsuppWithBotNatDual_coe, finsuppTailSubmodule_zero] using hsp topIdx
  have htop_le : (⊤ : Submodule K (ℕ →₀ K)) ≤ LinearMap.ker φ :=
    htop_eq ▸ iSup₂_le fun q _ ↦ hker q
  have h10 : (1 : K) = 0 := by
    simpa [φ] using LinearMap.mem_ker.mp (htop_le (Submodule.mem_top (x := Finsupp.single 0 1)))
  exact one_ne_zero h10

/-- Over any field `K`, `finsuppDiffAlmostGradation K` is not a gradation of
`finsuppWithBotNatDual K`. -/
theorem not_isGradation_finsuppDiffAlmostGradation (K : Type*) [Field K] :
    ¬ (finsuppWithBotNatDual K).IsGradation (finsuppDiffAlmostGradation K) :=
  fun hC ↦ not_spans_finsuppDiffAlmostGradation K hC.spans

/-- Standard-basis gradation `C'` on `finsuppWithBotNatDual K` (`ℕ →₀ K`), sending `⊥` to `⊥` and
`-k` (`toDual k`) to `span {e_k}`. -/
noncomputable def finsuppStdGradation (K : Type*) [Ring K] :
    WithBot ℕᵒᵈ → Submodule K (ℕ →₀ K)
  | ⊥ => ⊥ | (k : ℕᵒᵈ) => K ∙ Finsupp.single (OrderDual.ofDual k) (1 : K)

@[simp] theorem finsuppStdGradation_bot (K : Type*) [Ring K] : finsuppStdGradation K ⊥ = ⊥ := rfl
@[simp] theorem finsuppStdGradation_coe (K : Type*) [Ring K] (k : ℕ) :
    finsuppStdGradation K ((OrderDual.toDual k : ℕᵒᵈ) : WithBot ℕᵒᵈ) =
      K ∙ Finsupp.single k (1 : K) := rfl

/-- `finsuppStdGradation K` is a gradation of `finsuppWithBotNatDual K` on `ℕ →₀ K`. -/
theorem isGradation_finsuppStdGradation (K : Type*) [Ring K] :
    (finsuppWithBotNatDual K).IsGradation (finsuppStdGradation K) := by
  have hag : (finsuppWithBotNatDual K).IsAlmostGradation (finsuppStdGradation K) :=
    isAlmostGradation_of_tail_vec (fun k ↦ Finsupp.single k (1 : K))
      (fun k _ hn ↦ Finsupp.single_eq_of_ne hn.ne) (fun _ ↦ by simp)
  refine isGradation_of_spans_of_iSupIndep (fun p ↦ ?_) hag.iSupIndep
  cases p with
  | bot => refine le_antisymm (iSup₂_le fun q hq ↦ ?_) bot_le; rw [le_bot_iff.mp hq]; simp
  | coe l =>
    let k : ℕ := OrderDual.ofDual l
    let pk : WithBot ℕᵒᵈ := ((OrderDual.toDual k : ℕᵒᵈ) : WithBot ℕᵒᵈ)
    change (⨆ q ≤ pk, finsuppStdGradation K q) = finsuppTailSubmodule K k
    refine le_antisymm (iSup₂_le fun q hq ↦ ?_) fun x hx ↦ ?_
    · cases q with
      | bot => simp
      | coe m =>
        have hkm : k ≤ OrderDual.ofDual m :=
          OrderDual.ofDual_le_ofDual.mpr (WithBot.coe_le_coe.mp hq)
        change finsuppStdGradation K
          ((OrderDual.toDual (OrderDual.ofDual m) : ℕᵒᵈ) : WithBot ℕᵒᵈ) ≤ finsuppTailSubmodule K k
        rw [finsuppStdGradation_coe, Submodule.span_singleton_le_iff_mem]
        exact fun _ hn ↦ Finsupp.single_eq_of_ne (lt_of_lt_of_le hn hkm).ne
    · rw [← Finsupp.sum_single x, Finsupp.sum]
      refine Submodule.sum_mem _ fun m hm ↦ ?_
      have hkm : k ≤ m := not_lt.mp fun hmk ↦ (Finsupp.mem_support_iff.mp hm) (hx m hmk)
      let qm : WithBot ℕᵒᵈ := ((OrderDual.toDual m : ℕᵒᵈ) : WithBot ℕᵒᵈ)
      have hle : finsuppStdGradation K qm ≤ ⨆ q ≤ pk, finsuppStdGradation K q :=
        le_iSup₂_of_le qm (WithBot.coe_le_coe.mpr (OrderDual.toDual_le_toDual.mpr hkm)) le_rfl
      exact hle (by
        rw [finsuppStdGradation_coe, Submodule.mem_span_singleton]; exact ⟨x m, by simp⟩)

end FieldSequenceCounterexamples

section WellFoundedSpanning

variable {R M P : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Every almost gradation of a well-founded poset filtration `(F, P)` spans `(F, P)`. -/
theorem IsAlmostGradation.spans_of_wellFoundedLT [PartialOrder P] [WellFoundedLT P]
    {F : PosetFiltration R M P} {C : P → Submodule R M} (hC : F.IsAlmostGradation C) :
    F.Spans C := fun p ↦ by
  induction p using WellFoundedLT.induction with
  | ind n ih =>
    rw [← (hC n).1]
    have hlt_eq : F.ltSup n = ⨆ q < n, C q := by
      rw [ltSup]
      refine le_antisymm (iSup₂_le fun m hmn ↦ ?_) (iSup₂_le fun q hqn ↦ ?_)
      · rw [← ih m hmn]; exact iSup₂_le fun q hqm ↦ le_iSup₂_of_le q (lt_of_le_of_lt hqm hmn) le_rfl
      · refine le_iSup₂_of_le q hqn ?_; rw [← ih q hqn]; exact le_iSup₂_of_le q le_rfl le_rfl
    rw [hlt_eq]
    refine le_antisymm (iSup₂_le fun q hqn ↦ ?_)
      (sup_le (iSup₂_le fun q hqn ↦ le_iSup₂_of_le q hqn.le le_rfl)
        (le_iSup₂_of_le n le_rfl le_rfl))
    rcases lt_or_eq_of_le hqn with hlt | rfl
    · refine le_trans ?_ le_sup_left; exact le_iSup₂_of_le q hlt le_rfl
    · exact le_sup_right

/-- For a well-ordered linear filtration `(F, I)`, every almost gradation is a gradation. -/
theorem IsAlmostGradation.isGradation {I : Type*} [LinearOrder I] [WellFoundedLT I]
    {F : PosetFiltration R M I} {C : I → Submodule R M} (hC : F.IsAlmostGradation C) :
    F.IsGradation C := isGradation_of_spans_of_iSupIndep hC.spans_of_wellFoundedLT hC.iSupIndep

/-- For a well-ordered linear filtration `(F, I)`, almost gradations and gradations coincide. -/
theorem isAlmostGradation_iff_isGradation {I : Type*} [LinearOrder I] [WellFoundedLT I]
    (F : PosetFiltration R M I) (C : I → Submodule R M) :
    F.IsAlmostGradation C ↔ F.IsGradation C :=
  ⟨IsAlmostGradation.isGradation, IsGradation.isAlmostGradation⟩

/-- For well-ordered linear filtrations `(E, I)` and `(F, J)`, every almost gradation of their
intersection `(E ∩ F, I × J)` is a gradation. -/
theorem IsAlmostGradation.isGradation_inter {I J : Type*} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder J] [WellFoundedLT J] {E : PosetFiltration R M I} {F : PosetFiltration R M J}
    {C : I × J → Submodule R M} (hC : (E.inter F).IsAlmostGradation C) :
    (E.inter F).IsGradation C :=
  isGradation_of_spans_of_iSupIndep hC.spans_of_wellFoundedLT (IsAlmostGradation.iSupIndep_inter hC)

/-- For well-ordered linear filtrations `(E, I)` and `(F, J)`, almost gradations and gradations of
`E ∩ F` coincide. -/
theorem inter_isAlmostGradation_iff_isGradation {I J : Type*} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder J] [WellFoundedLT J] (E : PosetFiltration R M I) (F : PosetFiltration R M J)
    (C : I × J → Submodule R M) :
    (E.inter F).IsAlmostGradation C ↔ (E.inter F).IsGradation C :=
  ⟨IsAlmostGradation.isGradation_inter, IsGradation.isAlmostGradation⟩

end WellFoundedSpanning

end PosetFiltration

end Submodule

namespace Module

open _root_.Module

/-- An `I`-flag in an `R`-module `M` indexed by a well-ordered set `I` is a well-ordered linear
filtration `F : I → Submodule R M` satisfying `(FL1)` direct-summand pieces, `(FL2)` finitely
generated projective rank-`1` covering quotients, and `(FL3)` upper-limit continuity. -/
structure IFlag (R M I : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    [LinearOrder I] [WellFoundedLT I] extends Submodule.PosetFiltration R M I where
  /-- `(FL1)`: every filtration piece `F i` is a direct summand of `M`. -/
  isSummand (i : I) : Submodule.IsSummand (toPosetFiltration i)
  /-- `(FL2)` (finite generation): each covering quotient `F j ⧸ F i` is finitely generated. -/
  step_finite {i j : I} (hij : i ⋖ j) :
    Module.Finite R
      (↥(toPosetFiltration j) ⧸ (toPosetFiltration i).comap (toPosetFiltration j).subtype)
  /-- `(FL2)` (projectivity): each covering quotient `F j ⧸ F i` is projective. -/
  step_projective {i j : I} (hij : i ⋖ j) :
    Module.Projective R
      (↥(toPosetFiltration j) ⧸ (toPosetFiltration i).comap (toPosetFiltration j).subtype)
  /-- `(FL2)` (rank `1`): each covering quotient `F j ⧸ F i` has stalk rank `1` at every prime. -/
  step_rankAtStalk {i j : I} (hij : i ⋖ j) (p : PrimeSpectrum R) :
    Module.rankAtStalk
      (↥(toPosetFiltration j) ⧸ (toPosetFiltration i).comap (toPosetFiltration j).subtype) p = 1
  /-- `(FL3)`: at every upper limit index `i`, `F_{< i} = F i`. -/
  ltSup_eq_of_isUpperLimit {i : I} (hi : Order.IsUpperLimitElem i) :
    toPosetFiltration.ltSup i = toPosetFiltration i

namespace IFlag

section General

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
  [WellFoundedLT I]

/-- Coercion of an `I`-flag to its underlying submodule family `I → Submodule R M`. -/
instance instFunLike : FunLike (IFlag R M I) I (Submodule R M) where
  coe F := F.toPosetFiltration
  coe_injective F G h := by
    cases F; cases G; congr; exact Submodule.PosetFiltration.ext (congrFun h)

@[simp] theorem coe_toPosetFiltration (F : IFlag R M I) : ⇑F.toPosetFiltration = ⇑F := rfl
@[ext] theorem ext {F G : IFlag R M I} (h : ∀ i, F i = G i) : F = G := DFunLike.ext F G h
theorem toPosetFiltration_injective :
    Function.Injective (IFlag.toPosetFiltration (R := R) (M := M) (I := I)) :=
  fun _ _ h ↦ ext fun i ↦ congr($h i)

/-- Every `I`-flag is monotone (`i ≤ j → F i ≤ F j`). -/
theorem mono (F : IFlag R M I) : Monotone F := F.toPosetFiltration.mono
@[simp] theorem apply_bot [OrderBot I] (F : IFlag R M I) : F ⊥ = ⊥ := F.toPosetFiltration.apply_bot
@[simp] theorem apply_top [OrderTop I] (F : IFlag R M I) : F ⊤ = ⊤ := F.toPosetFiltration.apply_top

/-- Smart constructor for an `I`-flag in a projective (in particular, free) module `M`, deriving
`step_projective` automatically from `(FL1)`. -/
def mkOfProjective [Module.Projective R M] (F : Submodule.PosetFiltration R M I)
    (hsum : ∀ i : I, Submodule.IsSummand (F i))
    (hfin : ∀ ⦃i j : I⦄, i ⋖ j → Module.Finite R (↥(F j) ⧸ (F i).comap (F j).subtype))
    (hrank : ∀ ⦃i j : I⦄, i ⋖ j → ∀ p : PrimeSpectrum R,
      Module.rankAtStalk (↥(F j) ⧸ (F i).comap (F j).subtype) p = 1)
    (hlim : ∀ ⦃i : I⦄, Order.IsUpperLimitElem i → F.ltSup i = F i) : IFlag R M I where
  toPosetFiltration := F
  isSummand := hsum
  step_finite hij := hfin hij
  step_projective hij :=
    (Submodule.exists_compl_of_le_of_isSummand (F.mono hij.le) (hsum _) (hsum _)).1
  step_rankAtStalk hij p := hrank hij p
  ltSup_eq_of_isUpperLimit hi := hlim hi

@[simp] theorem mkOfProjective_apply [Module.Projective R M] (F : Submodule.PosetFiltration R M I)
    (hsum hfin hrank hlim) (i : I) : mkOfProjective F hsum hfin hrank hlim i = F i := rfl

/-- For every covering step `j ⋖ i` of an `I`-flag `F`, `F_j` is a direct summand inside `F_i`. -/
theorem step_isSummand (F : IFlag R M I) {j i : I} (hji : j ⋖ i) :
    Submodule.IsSummand ((F j).comap (F i).subtype) := by
  have _ : Module.Projective R (↥(F i) ⧸ (F j).comap (F i).subtype) := F.step_projective hji
  exact Submodule.isSummand_of_projective_quotient ((F j).comap (F i).subtype)

/-- Chosen gradation of an `I`-flag `F`, equal to `⊥` at upper limit elements and to a direct
complement of `F_j` inside `F_i` whenever `j ⋖ i`. -/
noncomputable def canonicalGradation (F : IFlag R M I) (i : I) : Submodule R M := by
  classical
  exact if hi : Order.IsSuccessorElem i then
    ((F.step_isSummand hi.pred_covBy).choose).map (F i).subtype
  else ⊥

@[simp] theorem canonicalGradation_of_isUpperLimit (F : IFlag R M I) {i : I}
    (hi : Order.IsUpperLimitElem i) : F.canonicalGradation i = ⊥ := by
  have hnot : ¬ Order.IsSuccessorElem i := hi; simp [canonicalGradation, hnot]

/-- For any covering pair `j ⋖ i`, `F_j` and `F.canonicalGradation i` form an internal direct sum
of `F_i`, with `F.canonicalGradation i ≃ₗ[R] F_i ⧸ F_j`. -/
theorem canonicalGradation_spec_of_covBy (F : IFlag R M I) {j i : I} (hji : j ⋖ i) :
    F j ⊔ F.canonicalGradation i = F i ∧ Disjoint (F j) (F.canonicalGradation i) ∧
      Nonempty (↥(F.canonicalGradation i) ≃ₗ[R] ↥(F i) ⧸ (F j).comap (F i).subtype) := by
  have hi : Order.IsSuccessorElem i := Order.IsSuccessorElem.of_covBy hji
  have hpred : hi.pred = j := hi.pred_eq_of_covBy hji
  have hc_def : F.canonicalGradation i =
      ((F.step_isSummand hi.pred_covBy).choose).map (F i).subtype := by
    simp [canonicalGradation, hi]
  obtain ⟨-, hsup, hdisj, hequiv⟩ :=
    Submodule.map_subtype_of_isCompl_comap (F.mono hi.pred_covBy.le)
      (F.step_isSummand hi.pred_covBy).choose_spec
  subst hpred; rw [hc_def]; exact ⟨hsup, hdisj, hequiv⟩

theorem isAlmostGradation_canonicalGradation (F : IFlag R M I) :
    F.toPosetFiltration.IsAlmostGradation F.canonicalGradation := fun i ↦ by
  by_cases hi : Order.IsSuccessorElem i
  · obtain ⟨hsup, hdisj, -⟩ := F.canonicalGradation_spec_of_covBy hi.pred_covBy
    rw [F.toPosetFiltration.ltSup_eq_of_covBy hi.pred_covBy]; exact ⟨hsup, hdisj⟩
  · have hlim : Order.IsUpperLimitElem i := hi
    rw [F.canonicalGradation_of_isUpperLimit hlim, F.ltSup_eq_of_isUpperLimit hlim]
    exact ⟨sup_bot_eq (F i), disjoint_bot_right⟩

/-- `F.canonicalGradation` is a gradation of the underlying poset filtration of `F`. -/
theorem isGradation_canonicalGradation (F : IFlag R M I) :
    F.toPosetFiltration.IsGradation F.canonicalGradation :=
  F.isAlmostGradation_canonicalGradation.isGradation

/-- Every `I`-flag admits a gradation. -/
theorem exists_isGradation (F : IFlag R M I) :
    ∃ C : I → Submodule R M, F.toPosetFiltration.IsGradation C :=
  ⟨F.canonicalGradation, F.isGradation_canonicalGradation⟩

/-- Over a nontrivial commutative ring `R`, every `I`-flag is strictly monotone. -/
theorem strictMono [Nontrivial R] (F : IFlag R M I) : StrictMono F := by
  intro i j hij
  obtain ⟨k, hik, hkj⟩ := Order.exists_covBy_le_of_lt hij
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have hrank : Module.rankAtStalk (↥(F k) ⧸ (F i).comap (F k).subtype) p = 1 :=
    F.step_rankAtStalk hik p
  have _ : Nontrivial (↥(F k) ⧸ (F i).comap (F k).subtype) := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    have h0 : Module.rankAtStalk (↥(F k) ⧸ (F i).comap (F k).subtype) p = 0 :=
      congrFun (Module.rankAtStalk_eq_zero_of_subsingleton (R := R)) p
    omega
  refine lt_of_lt_of_le (lt_of_le_of_ne (F.mono hik.le) fun heq ↦ ?_) (F.mono hkj)
  have _ : Subsingleton (↥(F k) ⧸ (F i).comap (F k).subtype) :=
    Submodule.Quotient.subsingleton_iff.mpr (by ext x; simp [heq])
  exact false_of_nontrivial_of_subsingleton (↥(F k) ⧸ (F i).comap (F k).subtype)

/-- Over a nontrivial commutative ring `R`, every `I`-flag is an embedded filtration. -/
theorem isEmbedded [Nontrivial R] (F : IFlag R M I) : F.toPosetFiltration.IsEmbedded :=
  Submodule.PosetFiltration.isEmbedded_of_strictMono F.strictMono

/-- Over a nontrivial commutative ring `R`, if `M` admits an `I`-flag `F`, then `I` has a least
element `i₀` with `F i₀ = ⊥` and a greatest element `i_top` with `F i_top = ⊤`. -/
theorem exists_least_and_greatest [Nontrivial R] (F : IFlag R M I) :
    (∃ i₀ : I, (∀ i : I, i₀ ≤ i) ∧ F i₀ = ⊥) ∧
      (∃ i_top : I, (∀ i : I, i ≤ i_top) ∧ F i_top = ⊤) := F.isEmbedded.exists_least_and_greatest
theorem exists_least_eq_bot [Nontrivial R] (F : IFlag R M I) :
    ∃ i₀ : I, (∀ i : I, i₀ ≤ i) ∧ F i₀ = ⊥ := F.exists_least_and_greatest.1
theorem exists_greatest_eq_top [Nontrivial R] (F : IFlag R M I) :
    ∃ i_top : I, (∀ i : I, i ≤ i_top) ∧ F i_top = ⊤ := F.exists_least_and_greatest.2

/-- Over a nontrivial commutative ring `R`, no `R`-module admits an `ℕ`-indexed flag. -/
instance instIsEmptyNat [Nontrivial R] : IsEmpty (IFlag R M ℕ) where
  false F := by
    obtain ⟨n, hn, -⟩ := F.exists_greatest_eq_top; exact Nat.not_succ_le_self n (hn (n + 1))

theorem isEmpty_nat [Nontrivial R] : IsEmpty (IFlag R M ℕ) := inferInstance

end General

section StandardWithTopNatFlag

private noncomputable def finsuppStepQuotEquiv (R : Type*) [CommRing R] (k : ℕ) :
    (↥(Submodule.PosetFiltration.finsuppPrefixSubmodule R (k + 1)) ⧸
        (Submodule.PosetFiltration.finsuppPrefixSubmodule R k).comap
          (Submodule.PosetFiltration.finsuppPrefixSubmodule R (k + 1)).subtype) ≃ₗ[R] R := by
  let Pk := Submodule.PosetFiltration.finsuppPrefixSubmodule R k
  let Pk1 := Submodule.PosetFiltration.finsuppPrefixSubmodule R (k + 1)
  let ev : ↥Pk1 →ₗ[R] R := (Finsupp.lapply k).comp Pk1.subtype
  have hsurj : Function.Surjective ev := fun r ↦
    ⟨⟨Finsupp.single k r, fun _ hn ↦ Finsupp.single_eq_of_ne (by omega)⟩, by simp [ev]⟩
  have hker : Pk.comap Pk1.subtype = LinearMap.ker ev := by
    ext x
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker, ev,
      LinearMap.coe_comp, Function.comp_apply, Finsupp.lapply_apply]
    refine ⟨fun h ↦ h k le_rfl, fun hxk n hn ↦ ?_⟩
    rcases eq_or_lt_of_le hn with rfl | _
    · exact hxk
    · exact x.2 n (by omega)
  exact Submodule.quotEquivOfEq _ _ hker ≪≫ₗ ev.quotKerEquivOfSurjective hsurj

private lemma withTop_nat_covBy_exists {i j : WithTop ℕ} (hij : i ⋖ j) :
    ∃ k : ℕ, i = (k : WithTop ℕ) ∧ j = ((k + 1 : ℕ) : WithTop ℕ) := by
  cases i with
  | top => exact (WithTop.not_top_covBy hij).elim
  | coe k =>
    cases j with
    | top => exact (WithTop.not_covBy_top hij).elim
    | coe l =>
      have hcov : k ⋖ l := WithTop.coe_covBy_coe.mp hij
      refine ⟨k, rfl, congrArg Nat.cast ?_⟩
      by_contra hne; have hlt := hcov.lt; exact hcov.2 (Nat.lt_succ_self k) (by omega)

/-- The standard `(ω + 1)`-flag on the infinite-rank free module `ℕ →₀ R` over any commutative
ring `R`. -/
noncomputable def finsuppWithTopNat (R : Type*) [CommRing R] : IFlag R (ℕ →₀ R) (WithTop ℕ) :=
  mkOfProjective (Submodule.PosetFiltration.finsuppWithTopNat R)
    (fun i ↦ by
      cases i with
      | top => simp
      | coe k =>
        refine ⟨Submodule.PosetFiltration.finsuppTailSubmodule R k,
          ⟨Submodule.disjoint_def.mpr fun f hf1 hf2 ↦ ?_, codisjoint_iff_le_sup.mpr fun f _ ↦ ?_⟩⟩
        · ext n; simp only [Finsupp.coe_zero, Pi.zero_apply]
          exact (le_or_gt k n).elim (hf1 n) (hf2 n)
        · classical
          have hpre : f.filter (· < k) ∈ Submodule.PosetFiltration.finsuppPrefixSubmodule R k :=
            fun _ hn ↦ by simp [not_lt.mpr hn]
          have htail : f.filter (k ≤ ·) ∈ Submodule.PosetFiltration.finsuppTailSubmodule R k :=
            fun _ hn ↦ by simp [not_le.mpr hn]
          have hsum : f.filter (· < k) + f.filter (k ≤ ·) = f := by
            ext n; by_cases hnk : n < k <;> simp [hnk, not_le.mpr, not_lt.mp]
          exact hsum ▸ Submodule.add_mem_sup hpre htail)
    (fun _ _ hij ↦ by
      obtain ⟨k, rfl, rfl⟩ := withTop_nat_covBy_exists hij
      exact Module.Finite.equiv (finsuppStepQuotEquiv R k).symm)
    (fun _ _ hij p ↦ by
      obtain ⟨k, rfl, rfl⟩ := withTop_nat_covBy_exists hij
      have _ : Nontrivial R := ⟨⟨0, 1, fun h01 ↦ p.isPrime.ne_top <|
        (Ideal.eq_top_iff_one _).mpr (h01 ▸ p.asIdeal.zero_mem)⟩⟩
      change Module.rankAtStalk
        (↥(Submodule.PosetFiltration.finsuppPrefixSubmodule R (k + 1)) ⧸
          (Submodule.PosetFiltration.finsuppPrefixSubmodule R k).comap
            (Submodule.PosetFiltration.finsuppPrefixSubmodule R (k + 1)).subtype) p = 1
      rw [congrFun (Module.rankAtStalk_eq_of_equiv (finsuppStepQuotEquiv R k)) p]
      exact congrFun (Module.rankAtStalk_self (R := R)) p)
    (fun i hi ↦ by
      rcases Order.isUpperLimitElem_withTop_nat_iff.mp hi with rfl | rfl
      · have h0 : (0 : WithTop ℕ) = ⊥ := rfl
        rw [h0, (Submodule.PosetFiltration.finsuppWithTopNat R).ltSup_bot,
          (Submodule.PosetFiltration.finsuppWithTopNat R).apply_bot]
      · refine le_antisymm le_top fun f _ ↦ ?_
        classical
        let b : ℕ := f.support.sup id + 1
        have hfb : f ∈ Submodule.PosetFiltration.finsuppWithTopNat R (b : WithTop ℕ) := by
          intro n hn; change f.support.sup id + 1 ≤ n at hn; by_contra hfn
          have hle : n ≤ f.support.sup id :=
            Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hfn)
          omega
        exact (Submodule.PosetFiltration.finsuppWithTopNat R).le_ltSup_of_lt
          (WithTop.coe_lt_top b) hfb)

@[simp] theorem finsuppWithTopNat_toPosetFiltration (R : Type*) [CommRing R] :
    (finsuppWithTopNat R).toPosetFiltration = Submodule.PosetFiltration.finsuppWithTopNat R := rfl
@[simp] theorem finsuppWithTopNat_top (R : Type*) [CommRing R] : finsuppWithTopNat R ⊤ = ⊤ := rfl
@[simp] theorem finsuppWithTopNat_coe (R : Type*) [CommRing R] (k : ℕ) :
    finsuppWithTopNat R (k : WithTop ℕ) =
      Submodule.PosetFiltration.finsuppPrefixSubmodule R k := rfl

end StandardWithTopNatFlag
end IFlag
end Module
end Papers.arxiv_2112_00327
end
