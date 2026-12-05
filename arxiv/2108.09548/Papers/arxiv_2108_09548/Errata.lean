module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda and Helmut Länger,
   "Implication in finite posets with pseudocomplemented sections", arXiv:2108.09548v1,
   https://arxiv.org/abs/2108.09548v1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_2108_09548.Examples

/-!
# Counterexamples for Source Statement Discrepancies

This module formalizes concrete counterexamples on genuine carriers for the four statement
discrepancies documented in `README.md#formalization-notes` for Ivan Chajda and Helmut Länger,
*Implication in finite posets with pseudocomplemented sections* (`arXiv:2108.09548`):

## Main declarations

- `Order.Errata.fig1_pentagon_imp_a_zero`: on `PentagonN5` (Figure 1), `a → 0 = {b} ≠ {c}`.
- `Order.Errata.boolCoreAlgebra` and `Order.Errata.boolCoreAlgebra_imp_not_subsingleton`: on
  `Bool`, `(I1)–(I5)` hold without `(I6)` while `true → false = Set.univ` is not a singleton.
- `Order.Errata.TenPoset`, `Order.Errata.tenCoreAlgebra`, and
  `Order.Errata.tenCoreAlgebra_not_secPseudocompl`: a 10-element `IAlgebraCore` satisfying
  `(I1)–(I5)` whose induced poset `[0, 1]` lacks a pseudocomplement for `x`, showing that
  Remark 3.4 fails without `(I6)` (or the explicit singleton condition on `y ≤ x`).
- `Order.Errata.sec4_rawSetConj_not_assoc` and `Order.Errata.sec4_elemUnionConj_not_assoc`: on
  `SevenPoset` (Figure 3), `(d ⊙ e) ⊙ b ≠ d ⊙ (e ⊙ b)` under both `rawSetConj` (`{0} ≠ {b}`) and
  elementwise union (`{0, b} ≠ {b}`).
- `Order.Errata.sec4_literal_mono_fails_sevenPoset`, `Order.Errata.SevenStrictPoset`, and
  `Order.Errata.sec4_literal_mono_fails_strict`: counterexamples showing the literal monotonicity
  condition `∃ t ∈ y ⊙ z, ∀ s ∈ x ⊙ z, s ≤ t` of Definition 4.1(ii) fails on `SevenPoset`
  (`d ≤ d`, `z = e`) and even with strict `d < f` on a bounded 7-element poset with
  pseudocomplemented sections.

## Source correspondence

From `main.tex` (`arXiv:2108.09548`):
- Section 1, Figure 1 (line 118): `a → 0` entry in the `→` table.
- Section 3, Remark 3.4 (lines 456–458): sufficiency of `(I1)–(I5)` without `(I6)` for Theorem 3.3.
- Section 4, Definition 4.1(i) and Theorem 4.2 (lines 563, 573, 597–601): subset associativity
  under `A ⊙ B := Max L(A, B)`.
- Section 4, Definition 4.1(ii) and Theorem 4.2 (lines 574, 602–606): literal monotonicity
  quantifier `∃ t ∈ y ⊙ z, x ⊙ z ≤ t`.
-/

@[expose] public section

namespace Papers.arxiv_2108_09548

namespace Order

namespace Errata

/-! ### Discrepancy 1: Figure 1 `a → 0` entry (Section 1, line 118) -/

/-- In the pentagon lattice `PentagonN5`, `a → 0 = (a ∨ 0)^0 = a^0 = {b}` differs from `{c}`. -/
theorem fig1_pentagon_imp_a_zero :
    secImp Examples.PentagonN5.a Examples.PentagonN5.zero = {Examples.PentagonN5.b} ∧
      secImp Examples.PentagonN5.a Examples.PentagonN5.zero ≠ {Examples.PentagonN5.c} := by
  have htab : secImp Examples.PentagonN5.a Examples.PentagonN5.zero = {Examples.PentagonN5.b} :=
    Examples.PentagonN5.secImp_eq_table .a .zero
  refine ⟨htab, fun heq ↦ ?_⟩
  rw [htab, Set.singleton_eq_singleton_iff] at heq
  exact Examples.PentagonN5.noConfusion heq

/-! ### Discrepancy 2: Remark 3.4 without `(I6)` (Section 3, lines 456–458) -/

/-- Two-element core implication algebra on `Bool` (`false < true`) satisfying `(I1)–(I5)` with
`imp true false = Set.univ`. -/
def boolCoreAlgebra : IAlgebraCore Bool where
  imp x y := if x = true ∧ y = false then Set.univ else {true}
  imp_nonempty x y := by
    by_cases h : x = true ∧ y = false
    · simp only [h, and_self, ↓reduceIte]
      exact ⟨true, Set.mem_univ _⟩
    · simp only [h, ↓reduceIte]
      exact ⟨true, Set.mem_singleton _⟩
  top := true
  imp_self x := by cases x <;> simp
  imp_top x := by cases x <;> simp
  eq_of_imp x y h1 h2 := by
    cases x <;> cases y <;> simp_all [Set.ext_iff]
  imp_trans x y z h1 h2 := by
    cases x <;> cases y <;> cases z <;> simp_all [Set.ext_iff]
  imp_section_disjoint x y z h1 h2 h3 := by
    cases x <;> cases y <;> cases z <;> simp_all [Set.ext_iff]
  imp_section_le x y u h1 h2 h3 w hw := by
    cases x <;> cases y <;> cases u <;> cases w <;> simp_all [Set.ext_iff]

/-- In `boolCoreAlgebra`, `imp true false = Set.univ` is not a singleton, so `x^y := x → y` for
`y ≤ x` does not produce a well-defined element of `Bool` without `(I6)`. -/
theorem boolCoreAlgebra_imp_not_subsingleton :
    ¬ (boolCoreAlgebra.imp true false).Subsingleton := by
  intro hsub
  have htf : (true : Bool) = false := hsub (by simp [boolCoreAlgebra]) (by simp [boolCoreAlgebra])
  exact Bool.noConfusion htf

/-- Ten-element poset `{0, z₁, z₂, x, u₀, u₁, u₂, w₁, w₂, 1}` witnessing that `(I1)–(I5)` alone
do not force the induced poset `(A, ≤, 1)` to have pseudocomplemented sections. -/
inductive TenPoset : Type
  | zero
  | z₁
  | z₂
  | x
  | u₀
  | u₁
  | u₂
  | w₁
  | w₂
  | one
  deriving DecidableEq, Repr

namespace TenPoset

/-- Fintype instance listing all ten elements of `TenPoset`. -/
instance : Fintype TenPoset where
  elems := {.zero, .z₁, .z₂, .x, .u₀, .u₁, .u₂, .w₁, .w₂, .one}
  complete a := by cases a <;> simp

/-- Order relation on `TenPoset`: `0 < z₁, z₂ < x < 1`, `0 < u₀ < u₁, u₂ < w₁, w₂ < 1`,
`z₁ < w₁`, `z₂ < w₂`. -/
def le : TenPoset → TenPoset → Bool
  | .zero, _ => true
  | _, .one => true
  | .z₁, .z₁ => true
  | .z₁, .x => true
  | .z₁, .w₁ => true
  | .z₂, .z₂ => true
  | .z₂, .x => true
  | .z₂, .w₂ => true
  | .x, .x => true
  | .u₀, .u₀ => true
  | .u₀, .u₁ => true
  | .u₀, .u₂ => true
  | .u₀, .w₁ => true
  | .u₀, .w₂ => true
  | .u₁, .u₁ => true
  | .u₁, .w₁ => true
  | .u₁, .w₂ => true
  | .u₂, .u₂ => true
  | .u₂, .w₁ => true
  | .u₂, .w₂ => true
  | .w₁, .w₁ => true
  | .w₂, .w₂ => true
  | _, _ => false

/-- Partial order instance on `TenPoset`. -/
instance : PartialOrder TenPoset where
  le a b := le a b = true
  le_refl := by decide
  le_trans a b c := by cases a <;> revert b c <;> decide
  le_antisymm := by decide

/-- Decidable order relation instance on `TenPoset`. -/
instance : DecidableLE TenPoset :=
  fun a b ↦ inferInstanceAs (Decidable (le a b = true))

/-- Bounded order instance on `TenPoset` with bottom `.zero` and top `.one`. -/
instance : BoundedOrder TenPoset where
  top := .one
  le_top := by decide
  bot := .zero
  bot_le := by decide

/-- Sectional pseudocomplement values for every pair `(a, b)` with `b ≤ a` and
`(a, b) ≠ (.x, .zero)`. -/
def scomplVal : TenPoset → TenPoset → TenPoset
  | a, b =>
    if a == b then .one
    else if a == .one then b
    else match b, a with
    | .zero, .z₁ => .w₂
    | .zero, .z₂ => .w₁
    | .zero, .u₀ => .x
    | .zero, .u₁ => .x
    | .zero, .u₂ => .x
    | .zero, .w₁ => .z₂
    | .zero, .w₂ => .z₁
    | .z₁, .x => .w₁
    | .z₁, .w₁ => .x
    | .z₂, .x => .w₂
    | .z₂, .w₂ => .x
    | .u₀, .u₁ => .u₂
    | .u₀, .u₂ => .u₁
    | .u₀, .w₁ => .u₀
    | .u₀, .w₂ => .u₀
    | .u₁, .w₁ => .w₂
    | .u₁, .w₂ => .w₁
    | .u₂, .w₁ => .w₂
    | .u₂, .w₂ => .w₁
    | _, _ => .one

private theorem scomplVal_ne_one_of_lt {a b : TenPoset} (hba : b ≤ a) (hne : a ≠ b)
    (hx0 : ¬ (a = .x ∧ b = .zero)) : scomplVal a b ≠ .one := by
  revert hba hne hx0 a b; decide

private theorem ne_one_of_not_le {a b : TenPoset} (h : ¬ a ≤ b) : b ≠ .one := by
  revert h a b; decide

/-- Unsharp implication on `TenPoset` satisfying `(I1)–(I5)` while assigning
`x → 0 = {w₁, w₂}`. -/
def coreImp (a b : TenPoset) : Set TenPoset :=
  if a ≤ b then {.one}
  else if a = .x ∧ b = .zero then {.w₁, .w₂}
  else if b ≤ a then {scomplVal a b}
  else {b}

/-- Characterization of `coreImp a b = {.one}` via `a ≤ b`. -/
theorem coreImp_eq_singleton_one_iff {a b : TenPoset} : coreImp a b = {.one} ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
  · by_contra hnab
    by_cases hx0 : a = .x ∧ b = .zero
    · rcases hx0 with ⟨rfl, rfl⟩
      have hne : coreImp .x .zero ≠ {.one} := by
        intro heq
        have hw : (TenPoset.w₁ : TenPoset) ∈ ({.one} : Set TenPoset) := by
          rw [← heq]
          simp [coreImp, show ¬ (TenPoset.x ≤ .zero) by decide]
        have h1 : TenPoset.w₁ = .one := Set.mem_singleton_iff.mp hw
        exact TenPoset.noConfusion h1
      exact hne h
    · by_cases hba : b ≤ a
      · have hne_ab : a ≠ b := fun heq ↦ hnab (heq ▸ le_rfl)
        have hval : coreImp a b = {scomplVal a b} := by
          simp only [coreImp, hnab, ↓reduceIte, hx0, hba]
        rw [hval, Set.singleton_eq_singleton_iff] at h
        exact scomplVal_ne_one_of_lt hba hne_ab hx0 h
      · have hval : coreImp a b = {b} := by
          simp only [coreImp, hnab, ↓reduceIte, hx0, hba]
        rw [hval, Set.singleton_eq_singleton_iff] at h
        exact ne_one_of_not_le hnab h
  · simp [coreImp, hab]

private def allElems : List TenPoset :=
  [.zero, .z₁, .z₂, .x, .u₀, .u₁, .u₂, .w₁, .w₂, .one]

private def isSectionMin (y a u : TenPoset) : Bool :=
  allElems.all fun z ↦ !(le y z && le z a && le z u) || (z == y)

private theorem isSectionMin_of_forall {y a u : TenPoset}
    (hmin : ∀ z : TenPoset, y ≤ z → z ≤ a → z ≤ u → z = y) :
    isSectionMin y a u = true := by
  rw [isSectionMin, List.all_eq_true]
  intro z _
  cases hyz : le y z <;> cases hza : le z a <;> cases hzu : le z u
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq]
    exact hmin z hyz hza hzu

private theorem scomplVal_disjoint (a y z : TenPoset) (hyz : y ≤ z) (hza : z ≤ a)
    (hna : ¬ a ≤ y) (hx0 : ¬ (a = .x ∧ y = .zero)) (hzs : z ≤ scomplVal a y) : z = y := by
  revert hyz hza hna hx0 hzs z
  cases a <;> cases y <;> decide

private theorem scomplVal_le_of_min (a y u : TenPoset) (hya : y ≤ a) (hyu : y ≤ u)
    (hmin : ∀ z : TenPoset, y ≤ z → z ≤ a → z ≤ u → z = y)
    (hx0 : ¬ (a = .x ∧ y = .zero)) : u ≤ scomplVal a y := by
  have hm := isSectionMin_of_forall hmin
  have hnotx0 : !(a == .x && y == .zero) = true := by
    by_cases ha : a = .x <;> by_cases hy : y = .zero <;> simp_all
  have hcheck : ∀ y u : TenPoset, le y a = true → le y u = true →
      isSectionMin y a u = true → !(a == .x && y == .zero) = true →
      le u (scomplVal a y) = true := by
    cases a <;> decide
  exact hcheck y u hya hyu hm hnotx0

private theorem x_zero_le_of_min (u : TenPoset)
    (hmin : ∀ z : TenPoset, .zero ≤ z → z ≤ .x → z ≤ u → z = .zero) :
    u ≤ .w₁ ∧ u ≤ .w₂ := by
  have hm := isSectionMin_of_forall hmin
  have hcheck : ∀ u : TenPoset, isSectionMin .zero .x u = true →
      le u .w₁ = true ∧ le u .w₂ = true := by decide
  exact hcheck u hm

private theorem u1_u2_upper :
    ∀ v : TenPoset, .u₁ ≤ v → .u₂ ≤ v → v = .w₁ ∨ v = .w₂ ∨ v = .one := by
  decide

end TenPoset

/-- Ten-element core implication algebra satisfying axioms `(I1)–(I5)` without `(I6)`. -/
def tenCoreAlgebra : IAlgebraCore TenPoset where
  imp := TenPoset.coreImp
  imp_nonempty a b := by
    rw [TenPoset.coreImp]
    split_ifs
    · exact ⟨.one, rfl⟩
    · exact ⟨.w₁, Set.mem_insert _ _⟩
    · exact ⟨TenPoset.scomplVal a b, rfl⟩
    · exact ⟨b, rfl⟩
  top := .one
  imp_self a := TenPoset.coreImp_eq_singleton_one_iff.mpr le_rfl
  imp_top a := TenPoset.coreImp_eq_singleton_one_iff.mpr le_top
  eq_of_imp a b h1 h2 := by
    rw [TenPoset.coreImp_eq_singleton_one_iff] at h1 h2
    exact le_antisymm h1 h2
  imp_trans a b c h1 h2 := by
    rw [TenPoset.coreImp_eq_singleton_one_iff] at h1 h2 ⊢
    exact h1.trans h2
  imp_section_disjoint a y z h1 h2 h3 := by
    rw [TenPoset.coreImp_eq_singleton_one_iff] at h1 h2
    by_cases hay : a ≤ y
    · exact le_antisymm (h2.trans hay) h1
    · by_cases hx0 : a = .x ∧ y = .zero
      · rcases hx0 with ⟨rfl, rfl⟩
        have hw1 : TenPoset.coreImp z .w₁ = {.one} :=
          h3 .w₁ (by simp [TenPoset.coreImp, show ¬ (TenPoset.x ≤ .zero) by decide])
        have hw2 : TenPoset.coreImp z .w₂ = {.one} :=
          h3 .w₂ (by simp [TenPoset.coreImp, show ¬ (TenPoset.x ≤ .zero) by decide])
        rw [TenPoset.coreImp_eq_singleton_one_iff] at hw1 hw2
        have hcheck : ∀ z : TenPoset, z ≤ .x → z ≤ .w₁ → z ≤ .w₂ → z = .zero := by decide
        exact hcheck z h2 hw1 hw2
      · have hya : y ≤ a := h1.trans h2
        have hmem : TenPoset.scomplVal a y ∈ TenPoset.coreImp a y := by
          simp [TenPoset.coreImp, hay, hx0, hya]
        have hzs : z ≤ TenPoset.scomplVal a y :=
          TenPoset.coreImp_eq_singleton_one_iff.mp (h3 _ hmem)
        exact TenPoset.scomplVal_disjoint a y z h1 h2 hay hx0 hzs
  imp_section_le a y u h1 h2 h3 w hw := by
    rw [TenPoset.coreImp_eq_singleton_one_iff] at h1 h2 ⊢
    by_cases hay : a ≤ y
    · have hay_eq : a = y := le_antisymm hay h1
      subst hay_eq
      rw [TenPoset.coreImp_eq_singleton_one_iff.mpr le_rfl, Set.mem_singleton_iff] at hw
      rw [hw]
      exact le_top
    · have hmin : ∀ z : TenPoset, y ≤ z → z ≤ a → z ≤ u → z = y := fun z h1' h2' h3' ↦
        h3 z (TenPoset.coreImp_eq_singleton_one_iff.mpr h1')
          (TenPoset.coreImp_eq_singleton_one_iff.mpr h2')
          (TenPoset.coreImp_eq_singleton_one_iff.mpr h3')
      by_cases hx0 : a = .x ∧ y = .zero
      · rcases hx0 with ⟨rfl, rfl⟩
        have hw' : w = .w₁ ∨ w = .w₂ := by
          simpa [TenPoset.coreImp, show ¬ (TenPoset.x ≤ .zero) by decide] using hw
        have hwu := TenPoset.x_zero_le_of_min u hmin
        rcases hw' with rfl | rfl
        · exact hwu.1
        · exact hwu.2
      · have hval : TenPoset.coreImp a y = {TenPoset.scomplVal a y} := by
          simp [TenPoset.coreImp, hay, hx0, h1]
        rw [hval, Set.mem_singleton_iff] at hw
        subst hw
        exact TenPoset.scomplVal_le_of_min a y u h1 h2 hmin hx0

/-- The induced order on `tenCoreAlgebra` coincides with `TenPoset`'s `≤`. -/
theorem tenCoreAlgebra_le_iff (a b : TenPoset) :
    @LE.le TenPoset tenCoreAlgebra.partialOrder.toLE a b ↔ a ≤ b :=
  TenPoset.coreImp_eq_singleton_one_iff

/-- `tenCoreAlgebra` satisfies `(I1)–(I5)`, yet the induced poset `(TenPoset, ≤, 1)` admits no
`SecPseudocomplPoset` structure because `x` has no pseudocomplement in `[0, 1]`. -/
theorem tenCoreAlgebra_not_secPseudocompl :
    ¬ Nonempty
      (@SecPseudocomplPoset TenPoset tenCoreAlgebra.partialOrder tenCoreAlgebra.orderTop) := by
  rintro ⟨inst⟩
  have hzx : @LE.le TenPoset tenCoreAlgebra.partialOrder.toLE .zero .x :=
    (tenCoreAlgebra_le_iff .zero .x).mpr (by decide)
  let m : TenPoset :=
    @secCompl TenPoset tenCoreAlgebra.partialOrder tenCoreAlgebra.orderTop inst .x .zero hzx
  have hm_greatest :=
    @isGreatest_secCompl TenPoset tenCoreAlgebra.partialOrder tenCoreAlgebra.orderTop inst
      .x .zero hzx
  have hu1_mem : (TenPoset.u₁ : TenPoset) ∈
      {v : TenPoset | @lowerBounds TenPoset tenCoreAlgebra.partialOrder.toLE {TenPoset.x, v} ∩
        @Set.Ici TenPoset tenCoreAlgebra.partialOrder.toPreorder TenPoset.zero =
          {TenPoset.zero}} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ici, tenCoreAlgebra_le_iff]
    refine ⟨fun ⟨hz, _⟩ ↦ ?_, fun h ↦ by
      rw [h]
      refine ⟨fun w hw ↦ ?_, le_rfl⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact (tenCoreAlgebra_le_iff .zero .x).mpr (by decide)
      · rw [Set.mem_singleton_iff.mp hw]
        exact (tenCoreAlgebra_le_iff .zero .u₁).mpr (by decide)⟩
    · have hzx' : z ≤ .x := (tenCoreAlgebra_le_iff z .x).mp (hz (Set.mem_insert _ _))
      have hzu' : z ≤ .u₁ := (tenCoreAlgebra_le_iff z .u₁).mp
        (hz (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hcheck : ∀ z : TenPoset, z ≤ .x → z ≤ .u₁ → z = .zero := by decide
      exact hcheck z hzx' hzu'
  have hu2_mem : (TenPoset.u₂ : TenPoset) ∈
      {v : TenPoset | @lowerBounds TenPoset tenCoreAlgebra.partialOrder.toLE {TenPoset.x, v} ∩
        @Set.Ici TenPoset tenCoreAlgebra.partialOrder.toPreorder TenPoset.zero =
          {TenPoset.zero}} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ici, tenCoreAlgebra_le_iff]
    refine ⟨fun ⟨hz, _⟩ ↦ ?_, fun h ↦ by
      rw [h]
      refine ⟨fun w hw ↦ ?_, le_rfl⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact (tenCoreAlgebra_le_iff .zero .x).mpr (by decide)
      · rw [Set.mem_singleton_iff.mp hw]
        exact (tenCoreAlgebra_le_iff .zero .u₂).mpr (by decide)⟩
    · have hzx' : z ≤ .x := (tenCoreAlgebra_le_iff z .x).mp (hz (Set.mem_insert _ _))
      have hzu' : z ≤ .u₂ := (tenCoreAlgebra_le_iff z .u₂).mp
        (hz (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hcheck : ∀ z : TenPoset, z ≤ .x → z ≤ .u₂ → z = .zero := by decide
      exact hcheck z hzx' hzu'
  have hu1_le : @LE.le TenPoset tenCoreAlgebra.partialOrder.toLE .u₁ m := hm_greatest.2 hu1_mem
  have hu2_le : @LE.le TenPoset tenCoreAlgebra.partialOrder.toLE .u₂ m := hm_greatest.2 hu2_mem
  have hu1_le' : TenPoset.u₁ ≤ m := (tenCoreAlgebra_le_iff .u₁ m).mp hu1_le
  have hu2_le' : TenPoset.u₂ ≤ m := (tenCoreAlgebra_le_iff .u₂ m).mp hu2_le
  have hm_top : m = .w₁ ∨ m = .w₂ ∨ m = .one := TenPoset.u1_u2_upper m hu1_le' hu2_le'
  have hm_prop : @lowerBounds TenPoset tenCoreAlgebra.partialOrder.toLE {TenPoset.x, m} ∩
      @Set.Ici TenPoset tenCoreAlgebra.partialOrder.toPreorder TenPoset.zero =
        {TenPoset.zero} := hm_greatest.1
  rcases hm_top with hm_eq | hm_eq | hm_eq
  · have hz1 : (TenPoset.z₁ : TenPoset) ∈
        @lowerBounds TenPoset tenCoreAlgebra.partialOrder.toLE {TenPoset.x, m} ∩
          @Set.Ici TenPoset tenCoreAlgebra.partialOrder.toPreorder TenPoset.zero := by
      refine ⟨fun w hw ↦ ?_, (tenCoreAlgebra_le_iff .zero .z₁).mpr (by decide)⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact (tenCoreAlgebra_le_iff .z₁ .x).mpr (by decide)
      · rw [Set.mem_singleton_iff.mp hw, hm_eq]
        exact (tenCoreAlgebra_le_iff .z₁ .w₁).mpr (by decide)
    rw [hm_prop, Set.mem_singleton_iff] at hz1
    exact TenPoset.noConfusion hz1
  · have hz2 : (TenPoset.z₂ : TenPoset) ∈
        @lowerBounds TenPoset tenCoreAlgebra.partialOrder.toLE {TenPoset.x, m} ∩
          @Set.Ici TenPoset tenCoreAlgebra.partialOrder.toPreorder TenPoset.zero := by
      refine ⟨fun w hw ↦ ?_, (tenCoreAlgebra_le_iff .zero .z₂).mpr (by decide)⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact (tenCoreAlgebra_le_iff .z₂ .x).mpr (by decide)
      · rw [Set.mem_singleton_iff.mp hw, hm_eq]
        exact (tenCoreAlgebra_le_iff .z₂ .w₂).mpr (by decide)
    rw [hm_prop, Set.mem_singleton_iff] at hz2
    exact TenPoset.noConfusion hz2
  · have hz1 : (TenPoset.z₁ : TenPoset) ∈
        @lowerBounds TenPoset tenCoreAlgebra.partialOrder.toLE {TenPoset.x, m} ∩
          @Set.Ici TenPoset tenCoreAlgebra.partialOrder.toPreorder TenPoset.zero := by
      refine ⟨fun w hw ↦ ?_, (tenCoreAlgebra_le_iff .zero .z₁).mpr (by decide)⟩
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact (tenCoreAlgebra_le_iff .z₁ .x).mpr (by decide)
      · rw [Set.mem_singleton_iff.mp hw, hm_eq]
        exact (tenCoreAlgebra_le_iff .z₁ .one).mpr (by decide)
    rw [hm_prop, Set.mem_singleton_iff] at hz1
    exact TenPoset.noConfusion hz1

/-!
### Discrepancy 3: Subset lifting and associativity of `⊙` (Section 4, lines 563, 573, 597–601)
-/

/-- Under the literal subset formula `A ⊙_raw B := Max L(A ∪ B)`, associativity fails on
`SevenPoset`: `(d ⊙ e) ⊙_raw b = {0} ≠ {b} = d ⊙_raw (e ⊙ b)`. -/
theorem sec4_rawSetConj_not_assoc :
    rawSetConj (secConj Examples.SevenPoset.d Examples.SevenPoset.e) {Examples.SevenPoset.b} =
        {Examples.SevenPoset.zero} ∧
      rawSetConj {Examples.SevenPoset.d} (secConj Examples.SevenPoset.e Examples.SevenPoset.b) =
        {Examples.SevenPoset.b} ∧
      rawSetConj (secConj Examples.SevenPoset.d Examples.SevenPoset.e) {Examples.SevenPoset.b} ≠
        rawSetConj {Examples.SevenPoset.d}
          (secConj Examples.SevenPoset.e Examples.SevenPoset.b) := by
  have hde : secConj Examples.SevenPoset.d Examples.SevenPoset.e =
      {Examples.SevenPoset.b, Examples.SevenPoset.c} :=
    Examples.SevenPoset.secConj_eq_table .d .e
  have heb : secConj Examples.SevenPoset.e Examples.SevenPoset.b = {Examples.SevenPoset.b} :=
    Examples.SevenPoset.secConj_eq_table .e .b
  have hL : rawSetConj (secConj Examples.SevenPoset.d Examples.SevenPoset.e)
      {Examples.SevenPoset.b} = {Examples.SevenPoset.zero} := by
    rw [hde, rawSetConj_def]
    ext w
    simp only [mem_maxElts_iff, mem_lowerBounds, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    revert w; decide
  have hR : rawSetConj {Examples.SevenPoset.d}
      (secConj Examples.SevenPoset.e Examples.SevenPoset.b) = {Examples.SevenPoset.b} := by
    rw [heb, rawSetConj_def]
    ext w
    simp only [mem_maxElts_iff, mem_lowerBounds, Set.mem_union, Set.mem_singleton_iff]
    revert w; decide
  refine ⟨hL, hR, fun heq ↦ ?_⟩
  rw [hL, hR, Set.singleton_eq_singleton_iff] at heq
  exact Examples.SevenPoset.noConfusion heq

/-- Under elementwise union lifting `⋃ u ∈ A, ⋃ v ∈ B, u ⊙ v` (without taking `Max`),
associativity also fails on `SevenPoset`: `(d ⊙ e) ⊙ b = {0, b} ≠ {b} = d ⊙ (e ⊙ b)`. -/
theorem sec4_elemUnionConj_not_assoc :
    (⋃ u ∈ secConj Examples.SevenPoset.d Examples.SevenPoset.e,
        ⋃ v ∈ ({Examples.SevenPoset.b} : Set Examples.SevenPoset), secConj u v) =
        {Examples.SevenPoset.zero, Examples.SevenPoset.b} ∧
      (⋃ u ∈ ({Examples.SevenPoset.d} : Set Examples.SevenPoset),
        ⋃ v ∈ secConj Examples.SevenPoset.e Examples.SevenPoset.b, secConj u v) =
        {Examples.SevenPoset.b} ∧
      (⋃ u ∈ secConj Examples.SevenPoset.d Examples.SevenPoset.e,
        ⋃ v ∈ ({Examples.SevenPoset.b} : Set Examples.SevenPoset), secConj u v) ≠
      (⋃ u ∈ ({Examples.SevenPoset.d} : Set Examples.SevenPoset),
        ⋃ v ∈ secConj Examples.SevenPoset.e Examples.SevenPoset.b, secConj u v) := by
  have hde : secConj Examples.SevenPoset.d Examples.SevenPoset.e =
      {Examples.SevenPoset.b, Examples.SevenPoset.c} :=
    Examples.SevenPoset.secConj_eq_table .d .e
  have heb : secConj Examples.SevenPoset.e Examples.SevenPoset.b = {Examples.SevenPoset.b} :=
    Examples.SevenPoset.secConj_eq_table .e .b
  have hbb : secConj Examples.SevenPoset.b Examples.SevenPoset.b = {Examples.SevenPoset.b} :=
    Examples.SevenPoset.secConj_eq_table .b .b
  have hcb : secConj Examples.SevenPoset.c Examples.SevenPoset.b = {Examples.SevenPoset.zero} :=
    Examples.SevenPoset.secConj_eq_table .c .b
  have hdb : secConj Examples.SevenPoset.d Examples.SevenPoset.b = {Examples.SevenPoset.b} :=
    Examples.SevenPoset.secConj_eq_table .d .b
  have hL : (⋃ u ∈ secConj Examples.SevenPoset.d Examples.SevenPoset.e,
      ⋃ v ∈ ({Examples.SevenPoset.b} : Set Examples.SevenPoset), secConj u v) =
      {Examples.SevenPoset.zero, Examples.SevenPoset.b} := by
    rw [hde]
    ext w
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨u, rfl | rfl, v, rfl, hw⟩
      · rw [hbb, Set.mem_singleton_iff] at hw; exact Or.inr hw
      · rw [hcb, Set.mem_singleton_iff] at hw; exact Or.inl hw
    · rintro (rfl | rfl)
      · exact ⟨.c, Or.inr rfl, .b, rfl, by rw [hcb]; rfl⟩
      · exact ⟨.b, Or.inl rfl, .b, rfl, by rw [hbb]; rfl⟩
  have hR : (⋃ u ∈ ({Examples.SevenPoset.d} : Set Examples.SevenPoset),
      ⋃ v ∈ secConj Examples.SevenPoset.e Examples.SevenPoset.b, secConj u v) =
      {Examples.SevenPoset.b} := by
    rw [heb]
    ext w
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨u, rfl, v, rfl, hw⟩
      rwa [hdb, Set.mem_singleton_iff] at hw
    · rintro rfl
      exact ⟨.d, rfl, .b, rfl, by rw [hdb]; rfl⟩
  refine ⟨hL, hR, ?_⟩
  rw [hL, hR]
  intro heq
  have hmem : (Examples.SevenPoset.zero : Examples.SevenPoset) ∈
      ({Examples.SevenPoset.b} : Set Examples.SevenPoset) := by
    rw [← heq]
    exact Set.mem_insert _ _
  have h0b : Examples.SevenPoset.zero = .b := Set.mem_singleton_iff.mp hmem
  exact Examples.SevenPoset.noConfusion h0b

/-! ### Discrepancy 4: Literal monotonicity condition of Definition 4.1(ii) (lines 574, 602–606) -/

/-- On `SevenPoset`, `d ≤ d`, yet no single `t ∈ d ⊙ e = {b, c}` dominates every
`s ∈ d ⊙ e = {b, c}`. -/
theorem sec4_literal_mono_fails_sevenPoset :
    (Examples.SevenPoset.d : Examples.SevenPoset) ≤ .d ∧
      ¬ ∃ t ∈ secConj Examples.SevenPoset.d Examples.SevenPoset.e,
        ∀ s ∈ secConj Examples.SevenPoset.d Examples.SevenPoset.e, s ≤ t := by
  refine ⟨le_rfl, ?_⟩
  rintro ⟨t, ht, hdom⟩
  have hde : secConj Examples.SevenPoset.d Examples.SevenPoset.e =
      {Examples.SevenPoset.b, Examples.SevenPoset.c} :=
    Examples.SevenPoset.secConj_eq_table .d .e
  rw [hde] at ht hdom
  have hb_le : Examples.SevenPoset.b ≤ t := hdom .b (Set.mem_insert _ _)
  have hc_le : Examples.SevenPoset.c ≤ t := hdom .c (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · exact (show ¬ (Examples.SevenPoset.c ≤ .b) by decide) hc_le
  · rw [Set.mem_singleton_iff.mp ht] at hb_le
    exact (show ¬ (Examples.SevenPoset.b ≤ .c) by decide) hb_le

/-- Bounded 7-element poset `{0, b, c, d, e, f, 1}` (`0 < b, c < d < f < 1`, `0 < b, c < e < 1`)
with pseudocomplemented sections providing a strict `d < f` counterexample to the literal
monotonicity condition `∃ t ∈ y ⊙ z, x ⊙ z ≤ t`. -/
inductive SevenStrictPoset : Type
  | zero
  | b
  | c
  | d
  | e
  | f
  | one
  deriving DecidableEq, Repr

namespace SevenStrictPoset

/-- Fintype instance listing all seven elements of `SevenStrictPoset`. -/
instance : Fintype SevenStrictPoset where
  elems := {.zero, .b, .c, .d, .e, .f, .one}
  complete a := by cases a <;> simp

/-- Order relation on `SevenStrictPoset`. -/
def le : SevenStrictPoset → SevenStrictPoset → Bool
  | .zero, _ => true
  | _, .one => true
  | .b, .b => true
  | .b, .d => true
  | .b, .f => true
  | .b, .e => true
  | .c, .c => true
  | .c, .d => true
  | .c, .f => true
  | .c, .e => true
  | .d, .d => true
  | .d, .f => true
  | .f, .f => true
  | .e, .e => true
  | _, _ => false

/-- Partial order instance on `SevenStrictPoset`. -/
instance : PartialOrder SevenStrictPoset where
  le p q := le p q = true
  le_refl := by decide
  le_trans p q r := by cases p <;> revert q r <;> decide
  le_antisymm := by decide

/-- Decidable order relation instance on `SevenStrictPoset`. -/
instance : DecidableLE SevenStrictPoset :=
  fun p q ↦ inferInstanceAs (Decidable (le p q = true))

/-- Decidable strict order relation instance on `SevenStrictPoset`. -/
instance : DecidableLT SevenStrictPoset :=
  fun p q ↦ decidable_of_iff (p ≤ q ∧ ¬ q ≤ p) lt_iff_le_not_ge.symm

/-- Bounded order instance on `SevenStrictPoset` with bottom `.zero` and top `.one`. -/
instance : BoundedOrder SevenStrictPoset where
  top := .one
  le_top := by decide
  bot := .zero
  bot_le := by decide

/-- Sectional pseudocomplement operation `(x, y) ↦ x^y` on `SevenStrictPoset`. -/
def scomplVal : SevenStrictPoset → SevenStrictPoset → SevenStrictPoset
  | .zero, .zero => .one
  | .b, .zero => .c
  | .c, .zero => .b
  | .d, .zero => .zero
  | .e, .zero => .zero
  | .f, .zero => .zero
  | .one, .zero => .zero
  | .b, .b => .one
  | .d, .b => .e
  | .f, .b => .e
  | .e, .b => .f
  | .one, .b => .b
  | .c, .c => .one
  | .d, .c => .e
  | .f, .c => .e
  | .e, .c => .f
  | .one, .c => .c
  | .d, .d => .one
  | .f, .d => .d
  | .one, .d => .d
  | .e, .e => .one
  | .one, .e => .e
  | .f, .f => .one
  | .one, .f => .f
  | .one, .one => .one
  | _, y => y

/-- Bound check for `SevenStrictPoset.scomplVal`. -/
theorem scomplVal_ge {y x : SevenStrictPoset} (hyx : y ≤ x) : y ≤ scomplVal x y := by
  revert hyx y x; decide

private def allElems : List SevenStrictPoset :=
  [.zero, .b, .c, .d, .e, .f, .one]

private def isSectionMin (y x u : SevenStrictPoset) : Bool :=
  allElems.all fun z ↦ !(le y z && le z x && le z u) || (z == y)

private theorem isSectionMin_of_forall {y x u : SevenStrictPoset}
    (hmin : ∀ z : SevenStrictPoset, y ≤ z → z ≤ x → z ≤ u → z = y) :
    isSectionMin y x u = true := by
  rw [isSectionMin, List.all_eq_true]
  intro z _
  cases hyz : le y z <;> cases hzx : le z x <;> cases hzu : le z u
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq]
    exact hmin z hyz hzx hzu

private theorem scomplVal_disjoint (y x z : SevenStrictPoset) :
    y ≤ z → z ≤ x → z ≤ scomplVal x y → z = y := by
  revert x z
  cases y <;> decide

private theorem scomplVal_isGreatest_helper : ∀ (y : SevenStrictPoset) (x : Set.Ici y),
    IsGreatest {z : Set.Ici y | lowerBounds {x, z} = {⊥}} ⟨scomplVal x.1 y, scomplVal_ge x.2⟩ := by
  intro y x
  refine ⟨?_, fun u hu ↦ ?_⟩
  · ext ⟨z, hyz⟩
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.Ici.coe_bot]
    refine ⟨fun hz ↦ ?_, fun h w hw ↦ ?_⟩
    · have hzx : z ≤ x.1 := hz (Set.mem_insert _ _)
      have hzs : z ≤ scomplVal x.1 y := hz (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      exact scomplVal_disjoint y x.1 z hyz hzx hzs
    · rcases Set.mem_insert_iff.mp hw with hwx | hw
      · rw [hwx]; exact (le_of_eq h).trans x.2
      · rw [Set.mem_singleton_iff.mp hw]; exact (le_of_eq h).trans (scomplVal_ge x.2)
  · have hyx' : y ≤ x.1 := x.2
    have hyu' : y ≤ u.1 := u.2
    have hmem : ∀ z : SevenStrictPoset, y ≤ z → z ≤ x.1 → z ≤ u.1 → z = y :=
      fun z hyz hzx hzu ↦ by
        have hz_mem : (⟨z, hyz⟩ : Set.Ici y) ∈ lowerBounds {x, u} := fun w hw ↦ by
          rcases Set.mem_insert_iff.mp hw with rfl | hw
          · exact hzx
          · rw [Set.mem_singleton_iff.mp hw]; exact hzu
        rw [hu, Set.mem_singleton_iff, Subtype.ext_iff, Set.Ici.coe_bot] at hz_mem
        exact hz_mem
    have hm := isSectionMin_of_forall hmem
    have hcheck : ∀ y x u : SevenStrictPoset,
        le y x = true → le y u = true → isSectionMin y x u = true →
        le u (scomplVal x y) = true := by
      cases y <;> decide
    exact hcheck y x.1 u.1 hyx' hyu' hm

/-- Verification that `scomplVal` gives the greatest sectional pseudocomplement on
`SevenStrictPoset`. -/
theorem isGreatest_scomplVal : ∀ (y : SevenStrictPoset) (x : Set.Ici y),
    IsGreatest {z : Set.Ici y | lowerBounds {x, z} = {⊥}} ⟨scomplVal x.1 y, scomplVal_ge x.2⟩ :=
  scomplVal_isGreatest_helper

/-- Sectional pseudocomplemented poset instance on `SevenStrictPoset`. -/
instance : SecPseudocomplPoset SevenStrictPoset where
  scompl y x := ⟨scomplVal x.1 y, scomplVal_ge x.2⟩
  isGreatest_scompl := isGreatest_scomplVal

/-- `d ⊙ e = {b, c}` in `SevenStrictPoset`. -/
theorem secConj_d_e_eq :
    secConj SevenStrictPoset.d SevenStrictPoset.e = {SevenStrictPoset.b, SevenStrictPoset.c} := by
  ext w
  rw [mem_secConj_iff]
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  revert w; decide

/-- `f ⊙ e = {b, c}` in `SevenStrictPoset`. -/
theorem secConj_f_e_eq :
    secConj SevenStrictPoset.f SevenStrictPoset.e = {SevenStrictPoset.b, SevenStrictPoset.c} := by
  ext w
  rw [mem_secConj_iff]
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  revert w; decide

end SevenStrictPoset

/-- Strict `d < f` counterexample to the uniform monotonicity condition
`∃ t ∈ y ⊙ z, ∀ s ∈ x ⊙ z, s ≤ t` in a bounded finite poset with pseudocomplemented sections. -/
theorem sec4_literal_mono_fails_strict :
    (SevenStrictPoset.d : SevenStrictPoset) < .f ∧
      ¬ ∃ t ∈ secConj SevenStrictPoset.f SevenStrictPoset.e,
        ∀ s ∈ secConj SevenStrictPoset.d SevenStrictPoset.e, s ≤ t := by
  refine ⟨by decide, ?_⟩
  rintro ⟨t, ht, hdom⟩
  rw [SevenStrictPoset.secConj_f_e_eq] at ht
  rw [SevenStrictPoset.secConj_d_e_eq] at hdom
  have hb_le : SevenStrictPoset.b ≤ t := hdom .b (Set.mem_insert _ _)
  have hc_le : SevenStrictPoset.c ≤ t := hdom .c (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · exact (show ¬ (SevenStrictPoset.c ≤ .b) by decide) hc_le
  · rw [Set.mem_singleton_iff.mp ht] at hb_le
    exact (show ¬ (SevenStrictPoset.b ≤ .c) by decide) hb_le

end Errata

end Order

end Papers.arxiv_2108_09548
