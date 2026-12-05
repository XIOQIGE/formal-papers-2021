module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Algebras
   describing pseudocomplemented, relatively pseudocomplemented and sectionally
   pseudocomplemented posets", arXiv:2103.12582, https://arxiv.org/abs/2103.12582. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Heyting.SectionalPseudocomplement
public import PaperLib.Order.Lattice.LambdaLattice
public import Mathlib.Data.Fintype.Defs

/-!
# Finite Poset Examples 1–3 (`arXiv:2103.12582v1`, Sections 3 and 4)

Formalization of Figures 1–3 and the Section 4 implication example on Figure 1:

1. `Fig1Poset` (Figure 1, `ex1`): six-element bounded bowtie poset with pseudocomplementation
   `fig1Star` failing Stone's identity (`not_isStonePoset_fig1Star`) and relative
   pseudocomplementation `fig1Imp` (`isRelPseudocomplementedPoset_fig1Imp`), plus assigned
   $\lambda$-lattice `(fig1Sup, fig1Inf)`.
2. `Fig2Poset` (Figure 2): eight-element non-lattice Stone poset (`isStonePoset_fig2Star`) with
   assigned $\lambda$-lattice `(fig2Sup, fig2Inf)`.
3. `Fig3Poset` (Figure 3, accompanying `th6`): twelve-element distributive non-lattice Stone poset
   realized inside $\mathcal{P}(\mathrm{Fin}\,4)$ (`isDistribPoset_fig3`,
   `isStonePoset_fig3Star`, `upperBounds_fig3Star_eq_singleton_top`).
-/

public section

namespace Papers.arxiv_2103_12582

open Order

private lemma not_exists_isLUB_pair {P : Type*} [Preorder P] {x₁ x₂ : P}
    (h : ∀ u : P, x₁ ≤ u → x₂ ≤ u → ∃ v : P, x₁ ≤ v ∧ x₂ ≤ v ∧ ¬ u ≤ v) :
    ¬ ∃ u : P, IsLUB {x₁, x₂} u := by
  rintro ⟨u, hub, hleast⟩
  obtain ⟨v, h1v, h2v, hnuv⟩ := h u (hub (Set.mem_insert x₁ {x₂}))
    (hub (Set.mem_insert_of_mem x₁ (Set.mem_singleton x₂)))
  refine hnuv (hleast fun x hx ↦ ?_)
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact h1v
  · exact (Set.mem_singleton_iff.mp hx) ▸ h2v

private lemma isAssignedMeetDirectoid_of_forall {P : Type*} [PartialOrder P] {inf : P → P → P}
    (hcomm : ∀ x y : P, inf x y = inf y x) (hle : ∀ x y : P, x ≤ y → inf x y = x)
    (hlb : ∀ x y : P, inf x y ≤ x ∧ inf x y ≤ y) : IsAssignedMeetDirectoid inf := by
  rw [isAssignedMeetDirectoid_iff_prescription]
  refine ⟨hcomm, hle, fun x y ↦ ?_⟩
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact hlb x y

private lemma isAssignedJoinDirectoid_of_forall {P : Type*} [PartialOrder P] {sup : P → P → P}
    (hcomm : ∀ x y : P, sup x y = sup y x) (hle : ∀ x y : P, x ≤ y → sup x y = y)
    (hub : ∀ x y : P, x ≤ sup x y ∧ y ≤ sup x y) : IsAssignedJoinDirectoid sup := by
  rw [isAssignedJoinDirectoid_iff_prescription]
  refine ⟨hcomm, hle, fun x y ↦ ?_⟩
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact hub x y

private lemma isAssignedLambdaLattice_of_forall {P : Type*} [PartialOrder P] {sup inf : P → P → P}
    (hsup_comm : ∀ x y : P, sup x y = sup y x) (hsup_le : ∀ x y : P, x ≤ y → sup x y = y)
    (hub : ∀ x y : P, x ≤ sup x y ∧ y ≤ sup x y) (hinf_comm : ∀ x y : P, inf x y = inf y x)
    (hinf_le : ∀ x y : P, x ≤ y → inf x y = x) (hlb : ∀ x y : P, inf x y ≤ x ∧ inf x y ≤ y) :
    IsAssignedLambdaLattice sup inf := by
  rw [isAssignedLambdaLattice_iff]
  exact ⟨isAssignedJoinDirectoid_of_forall hsup_comm hsup_le hub,
    isAssignedMeetDirectoid_of_forall hinf_comm hinf_le hlb⟩

private lemma isPseudocomplementedPoset_of_forall {P : Type*} [PartialOrder P] [OrderBot P]
    {star : P → P} (hdisj : ∀ x w : P, w ≤ x → w ≤ star x → w ≤ ⊥)
    (hmax : ∀ x y : P, (∀ w : P, w ≤ x → w ≤ y → w ≤ ⊥) → y ≤ star x) :
    IsPseudocomplementedPoset P star := by
  rw [isPseudocomplementedPoset_iff_two]
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ hmax x y fun w hwx hwy ↦ ?_⟩
  · ext w
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun ⟨hwx, hws⟩ ↦ le_bot_iff.mp (hdisj x w hwx hws),
      fun hw ↦ hw.symm ▸ ⟨bot_le, bot_le⟩⟩
  · have hw : w ∈ lowerBounds ({x, y} : Set P) := by
      simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨hwx, hwy⟩
    rw [hxy, Set.mem_singleton_iff] at hw
    exact hw.le

private lemma isStonePoset_of_forall {P : Type*} [PartialOrder P] [BoundedOrder P] {star : P → P}
    (hp : IsPseudocomplementedPoset P star) (hbot : star ⊥ = ⊤)
    (hstone : ∀ x u : P, star x ≤ u → star (star x) ≤ u → ⊤ ≤ u) : IsStonePoset P star := by
  rw [isStonePoset_iff]
  refine ⟨hp, fun x ↦ ?_⟩
  rw [hbot]
  ext u
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ top_unique (hstone x u h1 h2), fun hu ↦ hu.symm ▸ ⟨le_top, le_top⟩⟩

private lemma isRelPseudocomplementedPoset_of_forall {P : Type*} [PartialOrder P] [OrderTop P]
    {imp : P → P → P} (hmp : ∀ x y w : P, w ≤ x → w ≤ imp x y → w ≤ y)
    (hmax : ∀ x y z : P, (∀ w : P, w ≤ x → w ≤ z → w ≤ y) → z ≤ imp x y) :
    IsRelPseudocomplementedPoset P imp := by
  rw [isRelPseudocomplementedPoset_iff_two]
  refine ⟨fun x y w hw ↦ ?_, fun x y z hsub ↦ hmax x y z fun w hwx hwz ↦ ?_⟩
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq] at hw ⊢
    exact hmp x y w hw.1 hw.2
  · have hw : w ∈ lowerBounds ({x, z} : Set P) := by
      simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq]
      exact ⟨hwx, hwz⟩
    simpa only [mem_lowerBounds, Set.mem_singleton_iff, forall_eq] using hsub hw

/-! ### 1. Six-Element Bowtie Poset (`Fig1Poset`, Figure 1, Sections 3–4) -/

/-- Six-element bounded bowtie poset $\{0, a, b, c, d, 1\}$ with $0 < \{a, b\} < \{c, d\} < 1$ and
every lower atom below both upper coatoms (Figure 1). -/
inductive Fig1Poset : Type
  /-- Bottom element $0$. -/ | zero
  /-- Lower atom $a$. -/ | a
  /-- Lower atom $b$. -/ | b
  /-- Upper coatom $c$. -/ | c
  /-- Upper coatom $d$. -/ | d
  /-- Top element $1$. -/ | one
  deriving DecidableEq

namespace Fig1Poset

/-- Finite enumeration of `Fig1Poset`. -/
instance instFintype : Fintype Fig1Poset where
  elems := ⟨↑([.zero, .a, .b, .c, .d, .one] : List Fig1Poset), by decide⟩
  complete x := by cases x <;> decide

/-- Boolean order relation on `Fig1Poset` encoding $0 < \{a, b\} < \{c, d\} < 1$. -/
@[expose] def leBool : Fig1Poset → Fig1Poset → Bool
  | .zero, _ | _, .one => true
  | .a, .a | .a, .c | .a, .d => true
  | .b, .b | .b, .c | .b, .d => true
  | .c, .c | .d, .d => true
  | _, _ => false

/-- Partial order on `Fig1Poset`. -/
instance instPartialOrder : PartialOrder Fig1Poset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by revert y z; cases x <;> decide
  le_antisymm x y := by revert y; cases x <;> decide

/-- Decidable `≤` relation on `Fig1Poset`. -/
instance instDecidableLE : DecidableLE Fig1Poset :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order structure on `Fig1Poset` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder Fig1Poset where
  bot := .zero
  bot_le x := by cases x <;> rfl
  top := .one
  le_top x := by cases x <;> rfl

/-- `Fig1Poset` is nontrivial. -/
instance instNontrivial : Nontrivial Fig1Poset := ⟨⟨.zero, .one, by decide⟩⟩

end Fig1Poset

/-- The incomparable atoms `a` and `b` in `Fig1Poset` have no least upper bound. -/
theorem not_exists_isLUB_fig1_a_b : ¬ ∃ u : Fig1Poset, IsLUB {.a, .b} u :=
  not_exists_isLUB_pair (by decide)

/-- Unary pseudocomplementation on `Fig1Poset` (Example 3.2 `ex1`). -/
@[expose] def fig1Star : Fig1Poset → Fig1Poset
  | .zero => .one | .a => .b | .b => .a | .c | .d | .one => .zero

/-- `(Fig1Poset, fig1Star)` is a pseudocomplemented poset (Example 3.2 `ex1`). -/
theorem isPseudocomplementedPoset_fig1Star : IsPseudocomplementedPoset Fig1Poset fig1Star :=
  isPseudocomplementedPoset_of_forall (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide)

/-- In `Fig1Poset`, `upperBounds {a*, a**} = {c, d, 1}`. -/
theorem upperBounds_fig1Star_a :
    upperBounds {fig1Star .a, fig1Star (fig1Star .a)} = ({.c, .d, .one} : Set Fig1Poset) := by
  ext u
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  cases u <;> decide

/-- `(Fig1Poset, fig1Star)` is not a Stone poset because `upperBounds {a*, a**} ≠ {1}`. -/
theorem not_isStonePoset_fig1Star : ¬ IsStonePoset Fig1Poset fig1Star := by
  intro h
  have ha := (isStonePoset_iff.mp h).2 .a
  rw [upperBounds_fig1Star_a] at ha
  have hc : Fig1Poset.c ∈ ({fig1Star ⊥} : Set Fig1Poset) := ha ▸ Set.mem_insert Fig1Poset.c _
  exact absurd (Set.mem_singleton_iff.mp hc) (by decide)

/-- Relative pseudocomplementation operation on `Fig1Poset` (Section 4 example). -/
@[expose] def fig1Imp : Fig1Poset → Fig1Poset → Fig1Poset
  | .zero, _ => .one
  | .a, .zero | .a, .b => .b
  | .a, _ => .one
  | .b, .zero | .b, .a => .a
  | .b, _ => .one
  | .c, .zero => .zero | .c, .a => .a | .c, .b => .b | .c, .d => .d | .c, _ => .one
  | .d, .zero => .zero | .d, .a => .a | .d, .b => .b | .d, .c => .c | .d, _ => .one
  | .one, y => y

/-- `(Fig1Poset, fig1Imp)` is a relatively pseudocomplemented poset (Section 4 example). -/
theorem isRelPseudocomplementedPoset_fig1Imp : IsRelPseudocomplementedPoset Fig1Poset fig1Imp :=
  isRelPseudocomplementedPoset_of_forall (by intro x; cases x <;> decide)
    (by intro x y; cases x <;> cases y <;> decide)

/-- Assigned join-directoid operation on `Fig1Poset` choosing `c` on `{a, b}`. -/
def fig1Sup (x y : Fig1Poset) : Fig1Poset :=
  if Fig1Poset.leBool x y then y else if Fig1Poset.leBool y x then x else match x, y with
    | .a, .b | .b, .a => .c | _, _ => .one

/-- Assigned meet-directoid operation on `Fig1Poset` choosing `a` on `{c, d}`. -/
def fig1Inf (x y : Fig1Poset) : Fig1Poset :=
  if Fig1Poset.leBool x y then x else if Fig1Poset.leBool y x then y else match x, y with
    | .c, .d | .d, .c => .a | _, _ => .zero

/-- `fig1Inf` is an assigned commutative meet-directoid on `Fig1Poset`. -/
theorem isAssignedMeetDirectoid_fig1Inf : IsAssignedMeetDirectoid fig1Inf :=
  isAssignedMeetDirectoid_of_forall (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)

/-- `(fig1Sup, fig1Inf)` is an assigned $\lambda$-lattice on `Fig1Poset`. -/
theorem isAssignedLambdaLattice_fig1 : IsAssignedLambdaLattice fig1Sup fig1Inf :=
  isAssignedLambdaLattice_of_forall (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide)

/-! ### 2. Eight-Element Non-Lattice Stone Poset (`Fig2Poset`, Figure 2) -/

/-- Eight-element bounded poset $\{0, a, b, c, d, e, f, 1\}$ with $0 < a < \{c, d, e\} < 1$ and
$0 < b < \{d, e, f\} < 1$ (Figure 2). -/
inductive Fig2Poset : Type
  /-- Bottom element $0$. -/ | zero
  /-- Element $a$. -/ | a
  /-- Element $b$. -/ | b
  /-- Element $c$. -/ | c
  /-- Element $d$. -/ | d
  /-- Element $e$. -/ | e
  /-- Element $f$. -/ | f
  /-- Top element $1$. -/ | one
  deriving DecidableEq

namespace Fig2Poset

/-- Finite enumeration of `Fig2Poset`. -/
instance instFintype : Fintype Fig2Poset where
  elems := ⟨↑([.zero, .a, .b, .c, .d, .e, .f, .one] : List Fig2Poset), by decide⟩
  complete x := by cases x <;> decide

/-- Boolean order relation on `Fig2Poset`. -/
@[expose] def leBool : Fig2Poset → Fig2Poset → Bool
  | .zero, _ | _, .one => true
  | .a, .a | .a, .c | .a, .d | .a, .e => true
  | .b, .b | .b, .d | .b, .e | .b, .f => true
  | .c, .c | .d, .d | .e, .e | .f, .f => true
  | _, _ => false

/-- Partial order on `Fig2Poset`. -/
instance instPartialOrder : PartialOrder Fig2Poset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by revert y z; cases x <;> decide
  le_antisymm x y := by revert y; cases x <;> decide

/-- Decidable `≤` relation on `Fig2Poset`. -/
instance instDecidableLE : DecidableLE Fig2Poset :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order structure on `Fig2Poset` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder Fig2Poset where
  bot := .zero
  bot_le x := by cases x <;> rfl
  top := .one
  le_top x := by cases x <;> rfl

/-- `Fig2Poset` is nontrivial. -/
instance instNontrivial : Nontrivial Fig2Poset := ⟨⟨.zero, .one, by decide⟩⟩

end Fig2Poset

/-- The atoms `a` and `b` in `Fig2Poset` have no least upper bound. -/
theorem not_exists_isLUB_fig2_a_b : ¬ ∃ u : Fig2Poset, IsLUB {.a, .b} u :=
  not_exists_isLUB_pair (by decide)

/-- Unary pseudocomplementation on `Fig2Poset` (Section 3, Example 2). -/
@[expose] def fig2Star : Fig2Poset → Fig2Poset
  | .zero => .one | .a | .c => .f | .b | .f => .c | .d | .e | .one => .zero

/-- `(Fig2Poset, fig2Star)` is a pseudocomplemented poset. -/
theorem isPseudocomplementedPoset_fig2Star : IsPseudocomplementedPoset Fig2Poset fig2Star :=
  isPseudocomplementedPoset_of_forall (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide)

/-- `(Fig2Poset, fig2Star)` is a non-lattice Stone poset (Section 3, Example 2). -/
theorem isStonePoset_fig2Star : IsStonePoset Fig2Poset fig2Star :=
  isStonePoset_of_forall isPseudocomplementedPoset_fig2Star rfl (by intro x; cases x <;> decide)

/-- Assigned join-directoid operation on `Fig2Poset`. -/
def fig2Sup (x y : Fig2Poset) : Fig2Poset :=
  if Fig2Poset.leBool x y then y else if Fig2Poset.leBool y x then x else match x, y with
    | .a, .b | .b, .a => .d | _, _ => .one

/-- Assigned meet-directoid operation on `Fig2Poset`. -/
def fig2Inf (x y : Fig2Poset) : Fig2Poset :=
  if Fig2Poset.leBool x y then x else if Fig2Poset.leBool y x then y else match x, y with
    | .d, .e | .e, .d => .a | _, _ => .zero

/-- `(fig2Sup, fig2Inf)` is an assigned $\lambda$-lattice on `Fig2Poset`. -/
theorem isAssignedLambdaLattice_fig2 : IsAssignedLambdaLattice fig2Sup fig2Inf :=
  isAssignedLambdaLattice_of_forall (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide)

/-! ### 3. Twelve-Element Distributive Non-Lattice Stone Poset (`Fig3Poset`, Figure 3) -/

/-- Twelve-element bounded poset $\{0, a, b, c, d, e, f, g, h, i, j, 1\}$ realized by twelve subsets
of $\mathrm{Fin}\,4$ ordered by inclusion (Figure 3, accompanying `th6`). -/
inductive Fig3Poset : Type
  /-- Bottom element $\emptyset$. -/ | zero
  /-- Atom $\{0\}$. -/ | a
  /-- Atom $\{1\}$. -/ | b
  /-- Atom $\{2\}$. -/ | c
  /-- Atom $\{3\}$. -/ | d
  /-- Element $\{0, 1\}$. -/ | e
  /-- Element $\{2, 3\}$. -/ | f
  /-- Coatom $\{0, 1, 2\}$. -/ | g
  /-- Coatom $\{0, 1, 3\}$. -/ | h
  /-- Coatom $\{0, 2, 3\}$. -/ | i
  /-- Coatom $\{1, 2, 3\}$. -/ | j
  /-- Top element $\{0, 1, 2, 3\}$. -/ | one
  deriving DecidableEq

namespace Fig3Poset

/-- Finite enumeration of `Fig3Poset`. -/
instance instFintype : Fintype Fig3Poset where
  elems :=
    ⟨↑([.zero, .a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .one] : List Fig3Poset), by decide⟩
  complete x := by cases x <;> decide

/-- Bit-membership predicate realizing `Fig3Poset` as subsets of `Fin 4`. -/
@[expose] def memBit : Fig3Poset → Fin 4 → Bool
  | .zero, _ => false
  | .a, k => k == 0 | .b, k => k == 1 | .c, k => k == 2 | .d, k => k == 3
  | .e, k => k == 0 || k == 1 | .f, k => k == 2 || k == 3
  | .g, k => k != 3 | .h, k => k != 2 | .i, k => k != 1 | .j, k => k != 0
  | .one, _ => true

/-- Boolean inclusion order on `Fig3Poset` matching Figure 3. -/
@[expose] def leBool (x y : Fig3Poset) : Bool :=
  (!memBit x 0 || memBit y 0) && (!memBit x 1 || memBit y 1) &&
    (!memBit x 2 || memBit y 2) && (!memBit x 3 || memBit y 3)

/-- Underlying subset of `Fin 4` corresponding to an element of `Fig3Poset`. -/
@[expose] def toSet (x : Fig3Poset) : Set (Fin 4) := {k | memBit x k = true}

/-- Equivalence between Boolean ordering `leBool` and subset inclusion on `Fig3Poset.toSet`. -/
theorem leBool_iff_subset {x y : Fig3Poset} : leBool x y = true ↔ toSet x ⊆ toSet y := by
  change leBool x y = true ↔ ∀ k : Fin 4, memBit x k = true → memBit y k = true
  cases x <;> cases y <;> decide

/-- Partial order on `Fig3Poset`. -/
instance instPartialOrder : PartialOrder Fig3Poset where
  le x y := leBool x y = true
  le_refl _ := leBool_iff_subset.mpr Set.Subset.rfl
  le_trans _ _ _ hxy hyz := leBool_iff_subset.mpr
    ((leBool_iff_subset.mp hxy).trans (leBool_iff_subset.mp hyz))
  le_antisymm x y hxy hyx := by
    revert hxy hyx
    change leBool x y = true → leBool y x = true → x = y
    cases x <;> cases y <;> decide

/-- Decidable `≤` relation on `Fig3Poset`. -/
instance instDecidableLE : DecidableLE Fig3Poset :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order structure on `Fig3Poset` with bottom `zero` and top `one`. -/
instance instBoundedOrder : BoundedOrder Fig3Poset where
  bot := .zero
  bot_le x := by cases x <;> decide
  top := .one
  le_top x := by cases x <;> decide

/-- `Fig3Poset` is nontrivial. -/
instance instNontrivial : Nontrivial Fig3Poset := ⟨⟨.zero, .one, by decide⟩⟩

private lemma le_iff_toSet_subset {x y : Fig3Poset} : x ≤ y ↔ toSet x ⊆ toSet y :=
  leBool_iff_subset

private def atomOf : Fin 4 → Fig3Poset
  | 0 => .a | 1 => .b | 2 => .c | 3 => .d

private def coatomOf : Fin 4 → Fig3Poset
  | 0 => .j | 1 => .i | 2 => .h | 3 => .g

private lemma mem_toSet_atomOf (k m : Fin 4) : m ∈ toSet (atomOf k) ↔ m = k := by
  change memBit (atomOf k) m = true ↔ m = k
  revert k m; decide

private lemma mem_toSet_coatomOf (k m : Fin 4) : m ∈ toSet (coatomOf k) ↔ m ≠ k := by
  change memBit (coatomOf k) m = true ↔ m ≠ k
  revert k m; decide

private lemma upperBounds_setOf_subset_eq (A : Set (Fin 4)) (u : Fig3Poset) :
    u ∈ upperBounds {t : Fig3Poset | toSet t ⊆ A} ↔ A ⊆ toSet u := by
  simp only [mem_upperBounds, Set.mem_ofPred_eq, le_iff_toSet_subset]
  refine ⟨fun h k hk ↦ ?_, fun h t ht ↦ ht.trans h⟩
  have hatom : toSet (atomOf k) ⊆ A := fun m hm ↦ (mem_toSet_atomOf k m).mp hm ▸ hk
  exact h (atomOf k) hatom ((mem_toSet_atomOf k k).mpr rfl)

private lemma lowerBounds_setOf_superset_eq (A : Set (Fin 4)) (w : Fig3Poset) :
    w ∈ lowerBounds {v : Fig3Poset | A ⊆ toSet v} ↔ toSet w ⊆ A := by
  simp only [mem_lowerBounds, Set.mem_ofPred_eq, le_iff_toSet_subset]
  refine ⟨fun h k hkw ↦ by_contra fun hkA ↦ ?_, fun h v hv ↦ h.trans hv⟩
  have hco : A ⊆ toSet (coatomOf k) := fun m hmA ↦
    (mem_toSet_coatomOf k m).mpr fun hmk ↦ hkA (hmk ▸ hmA)
  exact ((mem_toSet_coatomOf k k).mp (h (coatomOf k) hco hkw)) rfl

end Fig3Poset

/-- In `Fig3Poset`, the atoms `a` and `c` have no least upper bound. -/
theorem not_exists_isLUB_fig3_a_c : ¬ ∃ u : Fig3Poset, IsLUB {.a, .c} u :=
  not_exists_isLUB_pair (by decide)

/-- `Fig3Poset` is a Larmerová–Rachůnek distributive poset. -/
theorem isDistribPoset_fig3 : IsDistribPoset Fig3Poset := by
  rw [isDistribPoset_iff]
  intro x y z
  have hL : lowerBounds ({x, y} : Set Fig3Poset) =
      {t : Fig3Poset | Fig3Poset.toSet t ⊆ Fig3Poset.toSet x ∩ Fig3Poset.toSet y} := by
    ext t
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Fig3Poset.le_iff_toSet_subset, Set.subset_inter_iff, Set.mem_ofPred_eq]
  have hU : ∀ x₁ x₂ : Fig3Poset, upperBounds ({x₁, x₂} : Set Fig3Poset) =
      {v : Fig3Poset | Fig3Poset.toSet x₁ ∪ Fig3Poset.toSet x₂ ⊆ Fig3Poset.toSet v} := by
    intro x₁ x₂; ext v
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Fig3Poset.le_iff_toSet_subset, Set.union_subset_iff, Set.mem_ofPred_eq]
  have hLU : lowerBounds (upperBounds ({x, z} : Set Fig3Poset) ∪ upperBounds {y, z}) =
      {t : Fig3Poset | Fig3Poset.toSet t ⊆
        (Fig3Poset.toSet x ∪ Fig3Poset.toSet z) ∩ (Fig3Poset.toSet y ∪ Fig3Poset.toSet z)} := by
    ext t
    rw [lowerBounds_union, Set.mem_inter_iff, hU x z, hU y z,
      Fig3Poset.lowerBounds_setOf_superset_eq, Fig3Poset.lowerBounds_setOf_superset_eq,
      ← Set.subset_inter_iff, Set.mem_ofPred_eq]
  ext u
  rw [upperBounds_insert, Set.mem_inter_iff, hL, Fig3Poset.upperBounds_setOf_subset_eq, hLU,
    Fig3Poset.upperBounds_setOf_subset_eq, Set.mem_Ici, Fig3Poset.le_iff_toSet_subset,
    ← Set.union_subset_iff]
  rw [Set.union_comm (Fig3Poset.toSet x), Set.union_comm (Fig3Poset.toSet y),
    ← Set.union_inter_distrib_left]

/-- Involution `fig3Star` on `Fig3Poset` corresponding to set complementation in `Fin 4`. -/
@[expose] def fig3Star : Fig3Poset → Fig3Poset
  | .zero => .one | .a => .j | .b => .i | .c => .h | .d => .g | .e => .f
  | .f => .e | .g => .d | .h => .c | .i => .b | .j => .a | .one => .zero

/-- `fig3Star` is an involution on `Fig3Poset`. -/
@[simp, grind =] theorem fig3Star_fig3Star (x : Fig3Poset) : fig3Star (fig3Star x) = x := by
  cases x <;> rfl

/-- Every element $x \in \mathrm{Fig3Poset}$ satisfies `upperBounds {x, fig3Star x} = {⊤}`. -/
theorem upperBounds_fig3Star_eq_singleton_top (x : Fig3Poset) :
    upperBounds {x, fig3Star x} = ({⊤} : Set Fig3Poset) := by
  have htop : ∀ u : Fig3Poset, x ≤ u → fig3Star x ≤ u → (⊤ : Fig3Poset) ≤ u := by
    cases x <;> decide
  ext u
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ top_unique (htop u h1 h2), fun hu ↦ hu.symm ▸ ⟨le_top, le_top⟩⟩

/-- `(Fig3Poset, fig3Star)` is a pseudocomplemented poset. -/
theorem isPseudocomplementedPoset_fig3Star : IsPseudocomplementedPoset Fig3Poset fig3Star := by
  have htoSet : ∀ x : Fig3Poset, Fig3Poset.toSet (fig3Star x) = (Fig3Poset.toSet x)ᶜ := by
    intro x; ext k
    change Fig3Poset.memBit (fig3Star x) k = true ↔ ¬ (Fig3Poset.memBit x k = true)
    cases x <;> revert k <;> decide
  refine isPseudocomplementedPoset_of_forall (fun x w hwx hws ↦ ?_) (fun x y hxy ↦ ?_)
  · rw [Fig3Poset.le_iff_toSet_subset] at hwx hws ⊢
    intro k hkw
    exact absurd (hws hkw) (by rw [htoSet x]; exact not_not.mpr (hwx hkw))
  · rw [Fig3Poset.le_iff_toSet_subset, htoSet x]
    intro k hky hkx
    have hatom_x : Fig3Poset.atomOf k ≤ x := Fig3Poset.le_iff_toSet_subset.mpr fun m hm ↦
      (Fig3Poset.mem_toSet_atomOf k m).mp hm ▸ hkx
    have hatom_y : Fig3Poset.atomOf k ≤ y := Fig3Poset.le_iff_toSet_subset.mpr fun m hm ↦
      (Fig3Poset.mem_toSet_atomOf k m).mp hm ▸ hky
    have hbot := hxy (Fig3Poset.atomOf k) hatom_x hatom_y
    exact nomatch (Fig3Poset.le_iff_toSet_subset.mp hbot
      ((Fig3Poset.mem_toSet_atomOf k k).mpr rfl))

/-- `(Fig3Poset, fig3Star)` is a distributive non-lattice Stone poset (Figure 3). -/
theorem isStonePoset_fig3Star : IsStonePoset Fig3Poset fig3Star := by
  rw [isStonePoset_iff]
  refine ⟨isPseudocomplementedPoset_fig3Star, fun x ↦ ?_⟩
  have hbot : fig3Star (⊥ : Fig3Poset) = ⊤ := rfl
  rw [hbot]
  simpa only [fig3Star_fig3Star] using upperBounds_fig3Star_eq_singleton_top (fig3Star x)

/-- Assigned join-directoid operation on `Fig3Poset`. -/
def fig3Sup (x y : Fig3Poset) : Fig3Poset :=
  if Fig3Poset.leBool x y then y else if Fig3Poset.leBool y x then x else match x, y with
    | .a, .c | .c, .a => .g | _, _ => .one

/-- Assigned meet-directoid operation on `Fig3Poset`. -/
def fig3Inf (x y : Fig3Poset) : Fig3Poset :=
  if Fig3Poset.leBool x y then x else if Fig3Poset.leBool y x then y else match x, y with
    | .g, .i | .i, .g => .a | _, _ => .zero

/-- `(fig3Sup, fig3Inf)` is an assigned $\lambda$-lattice on `Fig3Poset`. -/
theorem isAssignedLambdaLattice_fig3 : IsAssignedLambdaLattice fig3Sup fig3Inf :=
  isAssignedLambdaLattice_of_forall (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide) (by intro x; cases x <;> decide)
    (by intro x; cases x <;> decide)

end Papers.arxiv_2103_12582
