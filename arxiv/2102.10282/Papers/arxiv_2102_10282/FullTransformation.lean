module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mosarof Sarkar, Shubh N. Singh, "On
   unit-regular elements in various monoids of transformations", arXiv:2102.10282,
   https://arxiv.org/abs/2102.10282. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.TransformationSemigroup
public import PaperLib.GroupTheory.Semigroup.UnitRegular
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card

import PaperLib.GroupTheory.Semigroup.TransformationGreen
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm

/-!
# Unit-Regular Elements in the Full Transformation Monoid and Its Classic Submonoids

This module formalizes under standard Lean axioms the foundational unit-regularity and regularity
theory on general monoids, kernel cross-sections, collapse and defect cardinals, the full right
transformation monoid `Semigroup.EndRight X` ($T(X)$), and its permutation, injective, and
surjective submonoids $S(X)$, $\Omega(X)$, and $\Gamma(X)$:

1. **Unit inner inverses and submonoid transfer**: the set `unitInnerInverses x` ($U(x)$) of unit
   inner inverses of an element $x$ in a monoid $M$, its equivalence `unitInnerInversesEquivUnits x`
   with `{u : Mˣ // x * (u : M) * x = x}`, upward preservation of unit-regularity along submonoid
   inclusions (`isUnitRegularElem_of_submonoid`, `isUnitRegularElem_submonoid_mono`), and downward
   reflection into submonoids containing `IsUnit.submonoid M`
   (`isUnitRegularElem_submonoid_of_isUnit_le`, `isUnitRegular_submonoid_of_isUnit_le`).
2. **Kernel cross-sections, collapse, defect, and semi-balanced transformations**: cardinality
   equality `Cardinal.mk T = Cardinal.mk (Set.range f)` for any transversal $T$ of `Setoid.ker f`
   (`cardinal_eq_range_of_isTransversal_ker`), the cross-section property of $\mathrm{im}(f g)$
   whenever $f g f = f$ (`isTransversal_ker_range_comp`, `isTransversal_ker_range_mul`), the
   two-type bijection criterion `collapseCard_eq_deficitCard_iff_exists_equiv` and equipotence
   consequence `cardinal_eq_of_collapseCard_eq_deficitCard`, semi-balanced self-maps
   (`IsSemiBalanced`), the characterization `Monoid.IsUnitRegularElem f ↔ IsSemiBalanced f`
   (`isUnitRegularElem_endRight_iff_isSemiBalanced`), injectivity and surjectivity via vanishing
   collapse and defect (`injective_iff_collapseCard_eq_zero`,
   `surjective_iff_deficitCard_eq_zero`), and the finiteness criteria
   `forall_isSemiBalanced_iff_finite` and `isUnitRegular_endRight_iff_finite`.
3. **Counting unit inner inverses on finite sets**: the exact formula
   `(unitInnerInverses f).ncard = (Set.range f.unop)ᶜ.ncard.factorial * ∏ᶠ y ∈ Set.range f.unop,
   (f.unop ⁻¹' {y}).ncard` (`ncard_unitInnerInverses_endRight`).
4. **Permutation, injective, and surjective submonoids**: `permMonoid X` ($S(X)$),
   `injectiveMonoid X` ($\Omega(X)$), and `surjectiveMonoid X` ($\Gamma(X)$), their unit groups and
   finiteness characterizations, elementwise regularity criteria
   (`isVonNeumannRegularElem_injectiveMonoid_iff_bijective`,
   `isVonNeumannRegularElem_surjectiveMonoid_iff_bijective`), regularity characterizations
   `Semigroup.IsRegular (injectiveMonoid X) ↔ injectiveMonoid X = permMonoid X`
   (`isRegular_injectiveMonoid_iff_eq_permMonoid`) and
   `Semigroup.IsRegular (surjectiveMonoid X) ↔ surjectiveMonoid X = permMonoid X`
   (`isRegular_surjectiveMonoid_iff_eq_permMonoid`), and unit-regularity of $\Omega(X)$ and
   $\Gamma(X)$ whenever regular (`isUnitRegular_injectiveMonoid_of_isRegular`,
   `isUnitRegular_surjectiveMonoid_of_isRegular`).

## Main declarations

- `Papers.arxiv_2102_10282.unitInnerInverses`,
  `Papers.arxiv_2102_10282.unitInnerInverses_def`,
  `Papers.arxiv_2102_10282.mem_unitInnerInverses_iff`,
  `Papers.arxiv_2102_10282.unitInnerInversesEquivUnits`,
  `Papers.arxiv_2102_10282.unitInnerInversesEquivUnits_apply`,
  `Papers.arxiv_2102_10282.unitInnerInversesEquivUnits_symm_apply`.
- `Papers.arxiv_2102_10282.isUnitRegularElem_of_submonoid`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_submonoid_mono`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_submonoid_of_isUnit_le`,
  `Papers.arxiv_2102_10282.isUnitRegular_submonoid_of_isUnit_le`.
- `Papers.arxiv_2102_10282.cardinal_eq_range_of_isTransversal_ker`,
  `Papers.arxiv_2102_10282.isTransversal_ker_range_comp`,
  `Papers.arxiv_2102_10282.isTransversal_ker_range_mul`,
  `Papers.arxiv_2102_10282.collapseCard_eq_deficitCard_iff_exists_equiv`,
  `Papers.arxiv_2102_10282.cardinal_eq_of_collapseCard_eq_deficitCard`.
- `Papers.arxiv_2102_10282.IsSemiBalanced`,
  `Papers.arxiv_2102_10282.isSemiBalanced_def`,
  `Papers.arxiv_2102_10282.isSemiBalanced_iff`,
  `Papers.arxiv_2102_10282.isUnitRegularElem_endRight_iff_isSemiBalanced`,
  `Papers.arxiv_2102_10282.injective_iff_collapseCard_eq_zero`,
  `Papers.arxiv_2102_10282.surjective_iff_deficitCard_eq_zero`,
  `Papers.arxiv_2102_10282.forall_isSemiBalanced_iff_finite`,
  `Papers.arxiv_2102_10282.isUnitRegular_endRight_iff_finite`,
  `Papers.arxiv_2102_10282.ncard_unitInnerInverses_endRight`.
- `Papers.arxiv_2102_10282.permMonoid`, `Papers.arxiv_2102_10282.permMonoid_def`,
  `Papers.arxiv_2102_10282.mem_permMonoid_iff`,
  `Papers.arxiv_2102_10282.injectiveMonoid`, `Papers.arxiv_2102_10282.injectiveMonoid_def`,
  `Papers.arxiv_2102_10282.mem_injectiveMonoid_iff`,
  `Papers.arxiv_2102_10282.surjectiveMonoid`, `Papers.arxiv_2102_10282.surjectiveMonoid_def`,
  `Papers.arxiv_2102_10282.mem_surjectiveMonoid_iff`,
  `Papers.arxiv_2102_10282.permMonoid_le_injectiveMonoid`,
  `Papers.arxiv_2102_10282.permMonoid_le_surjectiveMonoid`,
  `Papers.arxiv_2102_10282.isUnit_injectiveMonoid_iff_bijective`,
  `Papers.arxiv_2102_10282.isUnit_surjectiveMonoid_iff_bijective`,
  `Papers.arxiv_2102_10282.injectiveMonoid_eq_permMonoid_iff_finite`,
  `Papers.arxiv_2102_10282.surjectiveMonoid_eq_permMonoid_iff_finite`,
  `Papers.arxiv_2102_10282.isVonNeumannRegularElem_injectiveMonoid_iff_bijective`,
  `Papers.arxiv_2102_10282.isVonNeumannRegularElem_surjectiveMonoid_iff_bijective`,
  `Papers.arxiv_2102_10282.isRegular_injectiveMonoid_iff_eq_permMonoid`,
  `Papers.arxiv_2102_10282.isRegular_surjectiveMonoid_iff_eq_permMonoid`,
  `Papers.arxiv_2102_10282.isUnitRegular_injectiveMonoid_of_isRegular`,
  `Papers.arxiv_2102_10282.isUnitRegular_surjectiveMonoid_of_isRegular`.

## Source correspondence

From `main.tex` (`arXiv:2102.10282`):
- Section 2, Preliminaries and Notation:
  - Cross-section cardinality $|T_f| = |\mathrm{im}(f)|$ (line 135):
    `cardinal_eq_range_of_isTransversal_ker`.
  - Unit inner inverses $U(x) = \{y \in U(M) \mid x = x y x\}$ and submonoids containing $U(M)$
    (line 143): `unitInnerInverses`, `unitInnerInversesEquivUnits`,
    `isUnitRegular_submonoid_of_isUnit_le`.
  - Submonoids $S(X)$, $\Omega(X)$, and $\Gamma(X)$, their unit groups, and finiteness criteria
    (line 151): `permMonoid`, `injectiveMonoid`, `surjectiveMonoid`,
    `permMonoid_le_injectiveMonoid`, `permMonoid_le_surjectiveMonoid`,
    `isUnit_injectiveMonoid_iff_bijective`, `isUnit_surjectiveMonoid_iff_bijective`,
    `injectiveMonoid_eq_permMonoid_iff_finite`, `surjectiveMonoid_eq_permMonoid_iff_finite`.
- Section 3, Unit-regular elements in $T(X)$:
  - Lemma 3.1 (``): `isTransversal_ker_range_comp`.
  - Corollary 3.2 (``): `isTransversal_ker_range_mul`.
  - Definition 3.3 (lines 196–198): `IsSemiBalanced`,
    `collapseCard_eq_deficitCard_iff_exists_equiv`, `cardinal_eq_of_collapseCard_eq_deficitCard`.
  - Theorem 3.4 (``): `isUnitRegularElem_endRight_iff_isSemiBalanced`.
  - Lemma 3.5 (``): `injective_iff_collapseCard_eq_zero`,
    `surjective_iff_deficitCard_eq_zero`.
  - Lemma 3.6 (``): `forall_isSemiBalanced_iff_finite`.
  - Corollary 3.7 (``): `isUnitRegular_endRight_iff_finite`.
  - Proposition 3.8 (lines 282–299): `ncard_unitInnerInverses_endRight`.
  - Proposition 3.9 (``): `isVonNeumannRegularElem_injectiveMonoid_iff_bijective`,
    `isRegular_injectiveMonoid_iff_eq_permMonoid`.
  - Proposition 3.10 (``): `isVonNeumannRegularElem_surjectiveMonoid_iff_bijective`,
    `isRegular_surjectiveMonoid_iff_eq_permMonoid`.
  - Corollary 3.11 (lines 344–346): `isUnitRegular_injectiveMonoid_of_isRegular`,
    `isUnitRegular_surjectiveMonoid_of_isRegular`.
- Section 5, Remark 5.3 (``, lines 520–526):
  `isUnitRegularElem_of_submonoid`, `isUnitRegularElem_submonoid_mono`,
  `isUnitRegularElem_submonoid_of_isUnit_le`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_10282

universe u v

/-! ### 1. Unit Inner Inverses and Submonoid Unit-Regularity -/

section UnitInnerInverses

/-- The set $U(x) = \{y \in M \mid y \text{ is a unit and } x y x = x\}$ of unit inner inverses of
an element $x$ in a monoid $M$. -/
def unitInnerInverses {M : Type*} [Monoid M] (x : M) : Set M :=
  {y : M | IsUnit y ∧ x * y * x = x}

/-- Definitional unfolding of `unitInnerInverses`. -/
lemma unitInnerInverses_def {M : Type*} [Monoid M] (x : M) :
    unitInnerInverses x = {y : M | IsUnit y ∧ x * y * x = x} := rfl

@[simp, grind =]
theorem mem_unitInnerInverses_iff {M : Type*} [Monoid M] {x y : M} :
    y ∈ unitInnerInverses x ↔ IsUnit y ∧ x * y * x = x := Iff.rfl

/-- Canonical bijection between `{u : Mˣ // x * (u : M) * x = x}` and `unitInnerInverses x`. -/
noncomputable def unitInnerInversesEquivUnits {M : Type*} [Monoid M] (x : M) :
    {u : Mˣ // x * (u : M) * x = x} ≃ unitInnerInverses x where
  toFun u := ⟨(u.1 : M), u.1.isUnit, u.2⟩
  invFun y := ⟨y.2.1.unit, by rw [IsUnit.unit_spec]; exact y.2.2⟩
  left_inv u := Subtype.ext (Units.ext (IsUnit.unit_spec u.1.isUnit))
  right_inv y := Subtype.ext (IsUnit.unit_spec y.2.1)

@[simp, grind =]
theorem unitInnerInversesEquivUnits_apply {M : Type*} [Monoid M] (x : M)
    (u : {u : Mˣ // x * (u : M) * x = x}) :
    (unitInnerInversesEquivUnits x u : M) = (u.1 : M) := rfl

@[simp, grind =]
theorem unitInnerInversesEquivUnits_symm_apply {M : Type*} [Monoid M] (x : M)
    (y : unitInnerInverses x) :
    ((unitInnerInversesEquivUnits x).symm y : Mˣ) = y.2.1.unit := rfl

/-- Any unit-regular element of a submonoid $N \le M$ remains unit-regular in the ambient monoid
$M$. -/
theorem isUnitRegularElem_of_submonoid {M : Type*} [Monoid M] {N : Submonoid M} {x : N}
    (hx : Monoid.IsUnitRegularElem x) : Monoid.IsUnitRegularElem (x : M) :=
  hx.map N.subtype

/-- Inclusion of submonoids $N \le K$ preserves unit-regularity of elements. -/
theorem isUnitRegularElem_submonoid_mono {M : Type*} [Monoid M] {N K : Submonoid M} (hNK : N ≤ K)
    {x : N} (hx : Monoid.IsUnitRegularElem x) :
    Monoid.IsUnitRegularElem (Submonoid.inclusion hNK x) :=
  hx.map (Submonoid.inclusion hNK)

/-- If a submonoid $N \le M$ contains every unit of $M$, then any $x \in N$ that is unit-regular in
$M$ is also unit-regular in $N$. -/
theorem isUnitRegularElem_submonoid_of_isUnit_le {M : Type*} [Monoid M] {N : Submonoid M}
    (hU : IsUnit.submonoid M ≤ N) {x : M} (hxN : x ∈ N) (hx : Monoid.IsUnitRegularElem x) :
    Monoid.IsUnitRegularElem (⟨x, hxN⟩ : N) := by
  obtain ⟨u, hu⟩ := hx
  have huN : (u : M) ∈ N := hU ((IsUnit.mem_submonoid_iff (u : M)).mpr u.isUnit)
  have hinvN : (↑u⁻¹ : M) ∈ N := hU ((IsUnit.mem_submonoid_iff (↑u⁻¹ : M)).mpr u⁻¹.isUnit)
  refine ⟨⟨⟨(u : M), huN⟩, ⟨(↑u⁻¹ : M), hinvN⟩, Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩, ?_⟩
  exact Subtype.ext hu

/-- Every submonoid $N \le M$ of a unit-regular monoid $M$ that contains `IsUnit.submonoid M` is
itself unit-regular. -/
theorem isUnitRegular_submonoid_of_isUnit_le {M : Type*} [Monoid M] {N : Submonoid M}
    (hM : Monoid.IsUnitRegular M) (hU : IsUnit.submonoid M ≤ N) :
    Monoid.IsUnitRegular N :=
  fun x ↦ isUnitRegularElem_submonoid_of_isUnit_le hU x.2 (hM x.1)

end UnitInnerInverses

/-! ### 2. Cross-Sections, Collapse, Defect, and Semi-Balanced Transformations -/

section SemiBalanced

/-- Every transversal $T \subseteq X$ of the kernel equivalence relation `Setoid.ker f` has the
same cardinality as $\mathrm{im}(f)$. -/
theorem cardinal_eq_range_of_isTransversal_ker {X Y : Type u} {f : X → Y} {T : Set X}
    (hT : (Setoid.ker f).IsTransversal T) :
    Cardinal.mk T = Cardinal.mk (Set.range f) := by
  have hbij : Set.BijOn (Quotient.mk (Setoid.ker f)) T Set.univ :=
    Setoid.isTransversal_iff_bijOn_mk.mp hT
  exact Cardinal.mk_congr
    ((hbij.equiv.trans (Equiv.Set.univ _)).trans (Setoid.quotientKerEquivRange f))

/-- If $f : X \to Y$ and $g : Y \to X$ satisfy $f(g(f(x))) = f(x)$ for every $x \in X$, then
`Set.range (g ∘ f)` is a transversal of `Setoid.ker f`. -/
theorem isTransversal_ker_range_comp {X : Type u} {Y : Type v} {f : X → Y} {g : Y → X}
    (hfgf : ∀ x : X, f (g (f x)) = f x) :
    (Setoid.ker f).IsTransversal (Set.range (g ∘ f)) :=
  Function.range_comp_isTransversal_ker hfgf

/-- In `Semigroup.EndRight X`, if $f g f = f$, then $\mathrm{im}(f g)$ is a transversal of
`Setoid.ker f.unop`. -/
theorem isTransversal_ker_range_mul {X : Type*} {f g : Semigroup.EndRight X}
    (hfgf : f * g * f = f) :
    (Setoid.ker f.unop).IsTransversal (Set.range (f * g).unop) :=
  isTransversal_ker_range_comp fun x ↦
    congrArg (fun h : Semigroup.EndRight X ↦ h.unop x) hfgf

/-- For a map $f : X \to Y$ between types in the same universe, the collapse cardinal equals the
defect cardinal if and only if there exists a bijection $e : Y \simeq X$ satisfying
$f(e(f(x))) = f(x)$ for all $x \in X$. -/
theorem collapseCard_eq_deficitCard_iff_exists_equiv {X Y : Type u} {f : X → Y} :
    Function.collapseCard f = Function.deficitCard f ↔
      ∃ e : Y ≃ X, ∀ x : X, f (e (f x)) = f x := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · let T : Set X := Set.range (Quotient.out : Quotient (Setoid.ker f) → X)
    obtain ⟨eCompl⟩ := Cardinal.eq.mp h.symm
    let eRange : ↑(Set.range f) ≃ ↑T :=
      (Setoid.quotientKerEquivRange f).symm.trans
        (Equiv.ofInjective (Quotient.out : Quotient (Setoid.ker f) → X) Quotient.out_injective)
    let e : Y ≃ X :=
      (Equiv.Set.sumCompl (Set.range f)).symm.trans
        ((Equiv.sumCongr eRange eCompl).trans (Equiv.Set.sumCompl T))
    refine ⟨e, fun x ↦ ?_⟩
    have hfx : f x ∈ Set.range f := ⟨x, rfl⟩
    have hsum : (Equiv.Set.sumCompl (Set.range f)).symm (f x) = Sum.inl ⟨f x, hfx⟩ :=
      Equiv.Set.sumCompl_symm_apply_of_mem hfx
    have he_apply : e (f x) = (eRange ⟨f x, hfx⟩).1 := by
      simp only [e, Equiv.trans_apply, hsum, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.Set.sumCompl_apply_inl]
    have hq : (Setoid.quotientKerEquivRange f).symm ⟨f x, hfx⟩ = Quotient.mk (Setoid.ker f) x :=
      (Setoid.quotientKerEquivRange f).symm_apply_eq.mpr rfl
    have heRange : (eRange ⟨f x, hfx⟩).1 = (Quotient.mk (Setoid.ker f) x).out := by
      simp only [eRange, Equiv.trans_apply, hq]
      rfl
    rw [he_apply, heRange]
    exact Setoid.ker_apply_mk_out x
  · have hT : (Setoid.ker f).IsTransversal (Set.range (e ∘ f)) :=
      isTransversal_ker_range_comp he
    rw [Function.collapseCard_eq_cardinal_compl hT, Function.deficitCard_def]
    symm
    refine Cardinal.mk_congr
      { toFun := fun y ↦ ⟨e y.1, fun ⟨x, hx⟩ ↦ y.2 ⟨x, e.injective hx⟩⟩
        invFun := fun z ↦ ⟨e.symm z.1, fun ⟨x, hx⟩ ↦ z.2 ⟨x, e.eq_symm_apply.mp hx⟩⟩
        left_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1)
        right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.1) }

/-- If $f : X \to Y$ has equal collapse and defect cardinals, then $X$ and $Y$ have equal
cardinality. -/
theorem cardinal_eq_of_collapseCard_eq_deficitCard {X Y : Type u} {f : X → Y}
    (h : Function.collapseCard f = Function.deficitCard f) :
    Cardinal.mk X = Cardinal.mk Y :=
  let ⟨e, _⟩ := collapseCard_eq_deficitCard_iff_exists_equiv.mp h
  Cardinal.mk_congr e.symm

/-- An element $f \in T(X)$ (`Semigroup.EndRight X`) is *semi-balanced* if its collapse cardinal
equals its defect cardinal. -/
def IsSemiBalanced {X : Type*} (f : Semigroup.EndRight X) : Prop :=
  Function.collapseCard f.unop = Function.deficitCard f.unop

/-- Definitional unfolding of `IsSemiBalanced`. -/
lemma isSemiBalanced_def {X : Type*} (f : Semigroup.EndRight X) :
    IsSemiBalanced f = (Function.collapseCard f.unop = Function.deficitCard f.unop) := rfl

@[simp, grind =]
theorem isSemiBalanced_iff {X : Type*} {f : Semigroup.EndRight X} :
    IsSemiBalanced f ↔ Function.collapseCard f.unop = Function.deficitCard f.unop := Iff.rfl

/-- An element $f$ of `Semigroup.EndRight X` is unit-regular if and only if $f$ is
semi-balanced. -/
theorem isUnitRegularElem_endRight_iff_isSemiBalanced {X : Type*} {f : Semigroup.EndRight X} :
    Monoid.IsUnitRegularElem f ↔ IsSemiBalanced f := by
  simpa only [MulOpposite.op_unop, isSemiBalanced_iff] using
    Semigroup.isUnitRegularElem_endOp_iff_collapseCard_eq_deficitCard (α := f.unop)

/-- A map $f : X \to Y$ is injective if and only if its collapse cardinal is zero. -/
theorem injective_iff_collapseCard_eq_zero {X : Type u} {Y : Type v} {f : X → Y} :
    Function.Injective f ↔ Function.collapseCard f = 0 := by
  refine ⟨fun hf ↦ ?_, fun h x₁ x₂ hfx ↦ ?_⟩
  · have hT : (Setoid.ker f).IsTransversal Set.univ :=
      Setoid.isTransversal_iff_existsUnique_rel.mpr fun y ↦
        ⟨y, ⟨rfl, Set.mem_univ y⟩, fun z ⟨hz, _⟩ ↦ hf hz⟩
    rw [Function.collapseCard_eq_cardinal_compl hT, Set.compl_univ, Cardinal.mk_eq_zero]
  · let T : Set X := Set.range (Quotient.out : Quotient (Setoid.ker f) → X)
    have hempty : IsEmpty ↑(Tᶜ : Set X) := Cardinal.mk_eq_zero_iff.mp h
    have hmem : ∀ x : X, x ∈ T := fun x ↦ by
      by_contra hx
      exact IsEmpty.false (⟨x, hx⟩ : ↑(Tᶜ : Set X))
    have hT := Setoid.isTransversal_iff_existsUnique_rel.mp
      (Setoid.isTransversal_range_out (Setoid.ker f))
    exact (hT x₂).unique ⟨hfx, hmem x₁⟩ ⟨rfl, hmem x₂⟩

/-- A map $f : X \to Y$ is surjective if and only if its defect cardinal is zero. -/
theorem surjective_iff_deficitCard_eq_zero {X : Type u} {Y : Type v} {f : X → Y} :
    Function.Surjective f ↔ Function.deficitCard f = 0 := by
  rw [Function.deficitCard_def, Cardinal.mk_eq_zero_iff]
  refine ⟨fun hf ↦ ⟨fun ⟨y, hy⟩ ↦ hy (hf y)⟩, fun h y ↦ ?_⟩
  by_contra hy
  exact IsEmpty.false (⟨y, hy⟩ : ↑((Set.range f)ᶜ : Set Y))

/-- Every element of `Semigroup.EndRight X` is semi-balanced if and only if $X$ is finite. -/
theorem forall_isSemiBalanced_iff_finite {X : Type*} :
    (∀ f : Semigroup.EndRight X, IsSemiBalanced f) ↔ Finite X := by
  refine ⟨fun h ↦ ?_, fun _ f ↦ ?_⟩
  · by_contra hnotfin
    have hinf : Infinite X := not_finite_iff_infinite.mp hnotfin
    obtain ⟨g, hne⟩ := Function.exists_collapseCard_ne_deficitCard (X := X) (Y := X)
      (Or.inr (Or.inl hinf))
    exact hne (h (Semigroup.EndRight.of X g))
  · exact Function.collapseCard_eq_deficitCard_of_finite (rfl : Cardinal.mk X = Cardinal.mk X)
      f.unop

/-- The full right transformation monoid `Semigroup.EndRight X` is unit-regular if and only if $X$
is finite. -/
theorem isUnitRegular_endRight_iff_finite {X : Type*} :
    Monoid.IsUnitRegular (Semigroup.EndRight X) ↔ Finite X := by
  simp only [Monoid.isUnitRegular_iff, isUnitRegularElem_endRight_iff_isSemiBalanced]
  exact forall_isSemiBalanced_iff_finite

end SemiBalanced

/-! ### 3. Counting Unit Inner Inverses on Finite Sets -/

section CountingUnitInnerInverses

/-- On a finite type $X$, the number of unit inner inverses of $f \in T(X)$ equals
$|\mathrm{im}(f)^c|! \cdot \prod_{y \in \mathrm{im}(f)} |f^{-1}(\{y\})|$. -/
theorem ncard_unitInnerInverses_endRight {X : Type*} [Finite X] (f : Semigroup.EndRight X) :
    (unitInnerInverses f).ncard =
      (Set.range f.unop)ᶜ.ncard.factorial *
        ∏ᶠ y ∈ Set.range f.unop, (f.unop ⁻¹' {y}).ncard := by
  classical
  cases nonempty_fintype X
  let α : X → X := f.unop
  let R : Set X := Set.range α
  let A : Type _ := {g : Equiv.Perm X // ∀ x : X, α (g (α x)) = α x}
  let Sec : Type _ := ∀ y : R, ↑(α ⁻¹' {y.1})
  let emb (s : Sec) : R → X := fun y ↦ (s y).1
  let T (s : Sec) : Set X := Set.range (emb s)
  let eUnit : unitInnerInverses f ≃ A :=
    { toFun := fun u ↦
        have hbij : Function.Bijective u.1.unop :=
          Semigroup.isUnit_endOp_iff_bijective.mp
            (by simpa only [MulOpposite.op_unop] using u.2.1)
        ⟨Equiv.ofBijective u.1.unop hbij, fun x ↦
          congrArg (fun h : Semigroup.EndRight X ↦ h.unop x) u.2.2⟩
      invFun := fun g ↦
        ⟨Semigroup.EndRight.of X g.1,
          Semigroup.isUnit_endOp_iff_bijective.mpr g.1.bijective,
          Semigroup.EndRight.ext g.2⟩
      left_inv := fun u ↦ Subtype.ext (Semigroup.EndRight.ext fun _ ↦ rfl)
      right_inv := fun g ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl) }
  let π : A → Sec := fun g y ↦
    ⟨g.1 y.1, by
      obtain ⟨x, hx⟩ := y.2
      change α (g.1 y.1) = y.1
      rw [← hx]
      exact g.2 x⟩
  have hemb_spec : ∀ (s : Sec) (y : R), α (emb s y) = y.1 := fun s y ↦ (s y).2
  have heRange : ∀ s : Sec, R ≃ T s := fun s ↦
    { toFun := fun y ↦ ⟨emb s y, y, rfl⟩
      invFun := fun w ↦ ⟨α w.1, w.1, rfl⟩
      left_inv := fun y ↦ Subtype.ext (hemb_spec s y)
      right_inv := fun w ↦ by
        obtain ⟨y, hw⟩ := w.2
        have hαw : (⟨α w.1, w.1, rfl⟩ : R) = y := by
          apply Subtype.ext
          change α w.1 = y.1
          rw [← hw]
          exact hemb_spec s y
        exact Subtype.ext ((congrArg (emb s) hαw).trans hw) }
  let fiberEquiv (s : Sec) : {g : A // π g = s} ≃ (↑(Rᶜ) ≃ ↑((T s)ᶜ)) :=
    { toFun := fun g ↦
        have hgs : ∀ y : R, g.1.1 y.1 = emb s y := fun y ↦
          congrArg (fun t : Sec ↦ (t y).1) g.2
        { toFun := fun z ↦
            ⟨g.1.1 z.1, by
              rintro ⟨y, hy⟩
              rw [← hgs y] at hy
              exact z.2 (g.1.1.injective hy ▸ y.2)⟩
          invFun := fun w ↦
            ⟨g.1.1.symm w.1, fun hy ↦ w.2 ⟨⟨g.1.1.symm w.1, hy⟩, by
              rw [← hgs ⟨g.1.1.symm w.1, hy⟩, g.1.1.apply_symm_apply]⟩⟩
          left_inv := fun z ↦ Subtype.ext (g.1.1.symm_apply_apply z.1)
          right_inv := fun w ↦ Subtype.ext (g.1.1.apply_symm_apply w.1) }
      invFun := fun e ↦
        let gPerm : Equiv.Perm X :=
          { toFun := fun z ↦ if hz : z ∈ R then emb s ⟨z, hz⟩ else (e ⟨z, hz⟩).1
            invFun := fun w ↦ if hw : w ∈ T s then α w else (e.symm ⟨w, hw⟩).1
            left_inv := fun z ↦ by
              by_cases hz : z ∈ R
              · have hmem : emb s ⟨z, hz⟩ ∈ T s := ⟨⟨z, hz⟩, rfl⟩
                simp only [hz, ↓reduceDIte, hmem]
                exact hemb_spec s ⟨z, hz⟩
              · have hnot : (e ⟨z, hz⟩).1 ∉ T s := (e ⟨z, hz⟩).2
                simp only [hz, ↓reduceDIte, hnot, Subtype.eta, Equiv.symm_apply_apply]
            right_inv := fun w ↦ by
              by_cases hw : w ∈ T s
              · have ⟨y, hy⟩ := hw
                have hαw : α w = y.1 := by rw [← hy]; exact hemb_spec s y
                have hmem : α w ∈ R := hαw ▸ y.2
                have hyEq : (⟨α w, hmem⟩ : R) = y := Subtype.ext hαw
                simp only [hw, ↓reduceDIte, hmem]
                exact (congrArg (emb s) hyEq).trans hy
              · have hnot : (e.symm ⟨w, hw⟩).1 ∉ R := (e.symm ⟨w, hw⟩).2
                simp only [hw, ↓reduceDIte, hnot, Subtype.eta, Equiv.apply_symm_apply] }
        have hgα : ∀ x : X, α (gPerm (α x)) = α x := fun x ↦ by
          have hx : α x ∈ R := ⟨x, rfl⟩
          change α (if hz : α x ∈ R then emb s ⟨α x, hz⟩ else (e ⟨α x, hz⟩).1) = α x
          rw [dite_eq_left hx]
          exact hemb_spec s ⟨α x, hx⟩
        ⟨⟨gPerm, hgα⟩, funext fun y ↦ Subtype.ext (by
          change (if hz : y.1 ∈ R then emb s ⟨y.1, hz⟩ else (e ⟨y.1, hz⟩).1) = emb s y
          rw [dite_eq_left y.2])⟩
      left_inv := fun g ↦ by
        apply Subtype.ext
        apply Subtype.ext
        apply Equiv.ext
        intro z
        change (if hz : z ∈ R then emb s ⟨z, hz⟩ else g.1.1 z) = g.1.1 z
        split_ifs with hz
        · exact (congrArg (fun t : Sec ↦ (t ⟨z, hz⟩).1) g.2).symm
        · rfl
      right_inv := fun e ↦ by
        apply Equiv.ext
        intro z
        apply Subtype.ext
        change (if hz : z.1 ∈ R then emb s ⟨z.1, hz⟩ else (e ⟨z.1, hz⟩).1) = (e z).1
        have hnot : ¬ z.1 ∈ R := z.2
        simp only [hnot, ↓reduceDIte, Subtype.eta] }
  have hcard_fiber : ∀ s : Sec, Fintype.card {g : A // π g = s} = Rᶜ.ncard.factorial := fun s ↦ by
    rw [Fintype.card_congr (fiberEquiv s)]
    have hcardT : Fintype.card (T s) = Fintype.card R := Fintype.card_congr (heRange s).symm
    have hcardCompl : Fintype.card ↑((T s)ᶜ) = Fintype.card ↑(Rᶜ) := by
      rw [Fintype.card_compl_set, Fintype.card_compl_set, hcardT]
    let φ : ↑((T s)ᶜ) ≃ ↑(Rᶜ) := Fintype.equivOfCardEq hcardCompl
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl ↑(Rᶜ)) φ), Fintype.card_perm,
      Set.fintypeCard_eq_ncard]
  have hcard_sec : Fintype.card Sec = ∏ᶠ y ∈ R, (α ⁻¹' {y}).ncard := by
    rw [Fintype.card_pi]
    simp_rw [Set.fintypeCard_eq_ncard]
    rw [← finprod_eq_prod_of_fintype]
    exact finprod_set_coe_eq_finprod_mem R (f := fun y : X ↦ (α ⁻¹' {y}).ncard)
  calc
    (unitInnerInverses f).ncard = Nat.card ↑(unitInnerInverses f) :=
      (Nat.card_coe_set_eq (unitInnerInverses f)).symm
    _ = Nat.card A := Nat.card_congr eUnit
    _ = Fintype.card A := Nat.card_eq_fintype_card
    _ = Fintype.card (Σ s : Sec, {g : A // π g = s}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv π)).symm
    _ = ∑ s : Sec, Fintype.card {g : A // π g = s} := Fintype.card_sigma
    _ = ∑ _s : Sec, Rᶜ.ncard.factorial := Finset.sum_congr rfl fun s _ ↦ hcard_fiber s
    _ = Fintype.card Sec * Rᶜ.ncard.factorial := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = Rᶜ.ncard.factorial * ∏ᶠ y ∈ R, (α ⁻¹' {y}).ncard := by
      rw [mul_comm, hcard_sec]

end CountingUnitInnerInverses

/-! ### 4. Permutation, Injective, and Surjective Submonoids of `EndRight X` -/

section ClassicSubmonoids

/-- The symmetric group $S(X)$ viewed as the unit submonoid `IsUnit.submonoid (EndRight X)` of the
full right transformation monoid. -/
def permMonoid (X : Type*) : Submonoid (Semigroup.EndRight X) :=
  IsUnit.submonoid (Semigroup.EndRight X)

/-- Definitional unfolding of `permMonoid`. -/
lemma permMonoid_def (X : Type*) :
    permMonoid X = IsUnit.submonoid (Semigroup.EndRight X) := rfl

@[simp, grind =]
theorem mem_permMonoid_iff {X : Type*} {f : Semigroup.EndRight X} :
    f ∈ permMonoid X ↔ Function.Bijective f.unop := by
  rw [permMonoid_def, IsUnit.mem_submonoid_iff]
  simpa only [MulOpposite.op_unop] using Semigroup.isUnit_endOp_iff_bijective (α := f.unop)

/-- The submonoid $\Omega(X) \le T(X)$ of all injective self-maps on $X$. -/
def injectiveMonoid (X : Type*) : Submonoid (Semigroup.EndRight X) where
  carrier := {f : Semigroup.EndRight X | Function.Injective f.unop}
  one_mem' := Function.injective_id
  mul_mem' hf hg := hg.comp hf

/-- Definitional unfolding of the carrier of `injectiveMonoid`. -/
lemma injectiveMonoid_def (X : Type*) :
    (injectiveMonoid X : Set (Semigroup.EndRight X)) =
      {f : Semigroup.EndRight X | Function.Injective f.unop} := rfl

@[simp, grind =]
theorem mem_injectiveMonoid_iff {X : Type*} {f : Semigroup.EndRight X} :
    f ∈ injectiveMonoid X ↔ Function.Injective f.unop := Iff.rfl

/-- The submonoid $\Gamma(X) \le T(X)$ of all surjective self-maps on $X$. -/
def surjectiveMonoid (X : Type*) : Submonoid (Semigroup.EndRight X) where
  carrier := {f : Semigroup.EndRight X | Function.Surjective f.unop}
  one_mem' := Function.surjective_id
  mul_mem' hf hg := hg.comp hf

/-- Definitional unfolding of the carrier of `surjectiveMonoid`. -/
lemma surjectiveMonoid_def (X : Type*) :
    (surjectiveMonoid X : Set (Semigroup.EndRight X)) =
      {f : Semigroup.EndRight X | Function.Surjective f.unop} := rfl

@[simp, grind =]
theorem mem_surjectiveMonoid_iff {X : Type*} {f : Semigroup.EndRight X} :
    f ∈ surjectiveMonoid X ↔ Function.Surjective f.unop := Iff.rfl

/-- Every permutation in $S(X)$ belongs to the injective submonoid $\Omega(X)$. -/
theorem permMonoid_le_injectiveMonoid {X : Type*} :
    permMonoid X ≤ injectiveMonoid X :=
  fun _ hf ↦ (mem_permMonoid_iff.mp hf).1

/-- Every permutation in $S(X)$ belongs to the surjective submonoid $\Gamma(X)$. -/
theorem permMonoid_le_surjectiveMonoid {X : Type*} :
    permMonoid X ≤ surjectiveMonoid X :=
  fun _ hf ↦ (mem_permMonoid_iff.mp hf).2

/-- An element $f \in \Omega(X)$ is a unit of `injectiveMonoid X` if and only if $f$ is
bijective. -/
theorem isUnit_injectiveMonoid_iff_bijective {X : Type*} {f : injectiveMonoid X} :
    IsUnit f ↔ Function.Bijective f.1.unop := by
  refine ⟨fun hf ↦ ?_, fun hbij ↦ ?_⟩
  · exact mem_permMonoid_iff.mp
      ((IsUnit.mem_submonoid_iff f.1).mpr (hf.map (injectiveMonoid X).subtype))
  · let e : X ≃ X := Equiv.ofBijective f.1.unop hbij
    refine ⟨⟨f, ⟨Semigroup.EndRight.of X e.symm, e.symm.injective⟩,
      Subtype.ext (Semigroup.EndRight.ext e.symm_apply_apply),
      Subtype.ext (Semigroup.EndRight.ext e.apply_symm_apply)⟩, rfl⟩

/-- An element $f \in \Gamma(X)$ is a unit of `surjectiveMonoid X` if and only if $f$ is
bijective. -/
theorem isUnit_surjectiveMonoid_iff_bijective {X : Type*} {f : surjectiveMonoid X} :
    IsUnit f ↔ Function.Bijective f.1.unop := by
  refine ⟨fun hf ↦ ?_, fun hbij ↦ ?_⟩
  · exact mem_permMonoid_iff.mp
      ((IsUnit.mem_submonoid_iff f.1).mpr (hf.map (surjectiveMonoid X).subtype))
  · let e : X ≃ X := Equiv.ofBijective f.1.unop hbij
    refine ⟨⟨f, ⟨Semigroup.EndRight.of X e.symm, e.symm.surjective⟩,
      Subtype.ext (Semigroup.EndRight.ext e.symm_apply_apply),
      Subtype.ext (Semigroup.EndRight.ext e.apply_symm_apply)⟩, rfl⟩

private lemma exists_injective_not_surjective_of_infinite (X : Type*) [Infinite X] :
    ∃ s : X → X, Function.Injective s ∧ ¬ Function.Surjective s := by
  classical
  let g : ℕ ↪ X := Infinite.natEmbedding X
  let s : X → X := fun x ↦ if hx : ∃ n : ℕ, g n = x then g (Classical.choose hx + 1) else x
  have hs_on : ∀ n : ℕ, s (g n) = g (n + 1) := fun n ↦ by
    have hex : ∃ m : ℕ, g m = g n := ⟨n, rfl⟩
    have hch : Classical.choose hex = n := g.injective (Classical.choose_spec hex)
    simp only [s, hex, ↓reduceDIte, hch]
  have hs_off : ∀ x : X, (¬ ∃ n : ℕ, g n = x) → s x = x := fun x hx ↦ by
    simp only [s, hx, ↓reduceDIte]
  have hs_inj : Function.Injective s := fun x₁ x₂ heq ↦ by
    by_cases h₁ : ∃ n : ℕ, g n = x₁ <;> by_cases h₂ : ∃ m : ℕ, g m = x₂
    · obtain ⟨n, rfl⟩ := h₁
      obtain ⟨m, rfl⟩ := h₂
      rw [hs_on, hs_on] at heq
      exact congrArg g (Nat.succ_injective (g.injective heq))
    · obtain ⟨n, rfl⟩ := h₁
      rw [hs_on, hs_off x₂ h₂] at heq
      exact (h₂ ⟨n + 1, heq⟩).elim
    · obtain ⟨m, rfl⟩ := h₂
      rw [hs_off x₁ h₁, hs_on] at heq
      exact (h₁ ⟨m + 1, heq.symm⟩).elim
    · rwa [hs_off x₁ h₁, hs_off x₂ h₂] at heq
  refine ⟨s, hs_inj, fun hsurj ↦ ?_⟩
  obtain ⟨x, hx⟩ := hsurj (g 0)
  by_cases h₁ : ∃ n : ℕ, g n = x
  · obtain ⟨n, rfl⟩ := h₁
    rw [hs_on] at hx
    exact Nat.succ_ne_zero n (g.injective hx)
  · rw [hs_off x h₁] at hx
    exact h₁ ⟨0, hx.symm⟩

private lemma exists_surjective_not_injective_of_infinite (X : Type*) [Infinite X] :
    ∃ r : X → X, Function.Surjective r ∧ ¬ Function.Injective r := by
  classical
  obtain ⟨s, hs_inj, hs_nsurj⟩ := exists_injective_not_surjective_of_infinite X
  have hex : ∃ y₀ : X, y₀ ∉ Set.range s := by
    by_contra h
    push Not at h
    exact hs_nsurj fun y ↦ h y
  obtain ⟨y₀, hy₀⟩ := hex
  let r : X → X := fun y ↦ if hy : y ∈ Set.range s then Classical.choose hy else y₀
  have hrs : ∀ x : X, r (s x) = x := fun x ↦ by
    have hmem : s x ∈ Set.range s := ⟨x, rfl⟩
    simp only [r, hmem, ↓reduceDIte]
    exact hs_inj (Classical.choose_spec hmem)
  refine ⟨r, fun x ↦ ⟨s x, hrs x⟩, fun hr_inj ↦ ?_⟩
  have hry₀ : r y₀ = y₀ := by simp only [r, hy₀, ↓reduceDIte]
  have heq : r y₀ = r (s y₀) := hry₀.trans (hrs y₀).symm
  exact hy₀ ⟨y₀, (hr_inj heq).symm⟩

/-- The injective submonoid $\Omega(X)$ coincides with $S(X)$ if and only if $X$ is finite. -/
theorem injectiveMonoid_eq_permMonoid_iff_finite {X : Type*} :
    injectiveMonoid X = permMonoid X ↔ Finite X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hnotfin
    let : Infinite X := not_finite_iff_infinite.mp hnotfin
    obtain ⟨s, hs_inj, hs_nsurj⟩ := exists_injective_not_surjective_of_infinite X
    have hmem : Semigroup.EndRight.of X s ∈ permMonoid X := h ▸ hs_inj
    exact hs_nsurj (mem_permMonoid_iff.mp hmem).2
  · exact le_antisymm
      (fun _ hf ↦ mem_permMonoid_iff.mpr (Finite.injective_iff_bijective.mp hf))
      permMonoid_le_injectiveMonoid

/-- The surjective submonoid $\Gamma(X)$ coincides with $S(X)$ if and only if $X$ is finite. -/
theorem surjectiveMonoid_eq_permMonoid_iff_finite {X : Type*} :
    surjectiveMonoid X = permMonoid X ↔ Finite X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · by_contra hnotfin
    let : Infinite X := not_finite_iff_infinite.mp hnotfin
    obtain ⟨r, hr_surj, hr_ninj⟩ := exists_surjective_not_injective_of_infinite X
    have hmem : Semigroup.EndRight.of X r ∈ permMonoid X := h ▸ hr_surj
    exact hr_ninj (mem_permMonoid_iff.mp hmem).1
  · exact le_antisymm
      (fun _ hf ↦ mem_permMonoid_iff.mpr (Finite.surjective_iff_bijective.mp hf))
      permMonoid_le_surjectiveMonoid

/-- An element $f \in \Omega(X)$ is von Neumann regular in `injectiveMonoid X` if and only if $f$
is bijective. -/
theorem isVonNeumannRegularElem_injectiveMonoid_iff_bijective {X : Type*}
    {f : injectiveMonoid X} :
    IsVonNeumannRegularElem f ↔ Function.Bijective f.1.unop := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨f.2, fun y ↦ ?_⟩,
    fun hbij ↦ (isUnit_injectiveMonoid_iff_bijective.mpr hbij).isVonNeumannRegularElem⟩
  have hfgf : ∀ x : X, f.1.unop (g.1.unop (f.1.unop x)) = f.1.unop x := fun x ↦
    congrArg (fun h : injectiveMonoid X ↦ h.1.unop x) hg.eq
  have hgf : ∀ x : X, g.1.unop (f.1.unop x) = x := fun x ↦ f.2 (hfgf x)
  exact ⟨g.1.unop y, g.2 (hgf (g.1.unop y))⟩

/-- An element $f \in \Gamma(X)$ is von Neumann regular in `surjectiveMonoid X` if and only if $f$
is bijective. -/
theorem isVonNeumannRegularElem_surjectiveMonoid_iff_bijective {X : Type*}
    {f : surjectiveMonoid X} :
    IsVonNeumannRegularElem f ↔ Function.Bijective f.1.unop := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨fun x₁ x₂ hfx ↦ ?_, f.2⟩,
    fun hbij ↦ (isUnit_surjectiveMonoid_iff_bijective.mpr hbij).isVonNeumannRegularElem⟩
  have hfgf : ∀ x : X, f.1.unop (g.1.unop (f.1.unop x)) = f.1.unop x := fun x ↦
    congrArg (fun h : surjectiveMonoid X ↦ h.1.unop x) hg.eq
  have hfg : ∀ y : X, f.1.unop (g.1.unop y) = y := fun y ↦ by
    obtain ⟨x, rfl⟩ := f.2 y
    exact hfgf x
  obtain ⟨y₁, rfl⟩ := g.2 x₁
  obtain ⟨y₂, rfl⟩ := g.2 x₂
  have hy : y₁ = y₂ := (hfg y₁).symm.trans (hfx.trans (hfg y₂))
  rw [hy]

/-- The injective transformation submonoid $\Omega(X)$ is regular if and only if
$\Omega(X) = S(X)$. -/
theorem isRegular_injectiveMonoid_iff_eq_permMonoid {X : Type*} :
    Semigroup.IsRegular (injectiveMonoid X) ↔ injectiveMonoid X = permMonoid X := by
  refine ⟨fun h ↦ le_antisymm (fun f hf ↦ ?_) permMonoid_le_injectiveMonoid, fun h f ↦ ?_⟩
  · exact mem_permMonoid_iff.mpr
      (isVonNeumannRegularElem_injectiveMonoid_iff_bijective.mp (h ⟨f, hf⟩))
  · have hf : f.1 ∈ permMonoid X := h ▸ f.2
    exact isVonNeumannRegularElem_injectiveMonoid_iff_bijective.mpr (mem_permMonoid_iff.mp hf)

/-- The surjective transformation submonoid $\Gamma(X)$ is regular if and only if
$\Gamma(X) = S(X)$. -/
theorem isRegular_surjectiveMonoid_iff_eq_permMonoid {X : Type*} :
    Semigroup.IsRegular (surjectiveMonoid X) ↔ surjectiveMonoid X = permMonoid X := by
  refine ⟨fun h ↦ le_antisymm (fun f hf ↦ ?_) permMonoid_le_surjectiveMonoid, fun h f ↦ ?_⟩
  · exact mem_permMonoid_iff.mpr
      (isVonNeumannRegularElem_surjectiveMonoid_iff_bijective.mp (h ⟨f, hf⟩))
  · have hf : f.1 ∈ permMonoid X := h ▸ f.2
    exact isVonNeumannRegularElem_surjectiveMonoid_iff_bijective.mpr (mem_permMonoid_iff.mp hf)

/-- If the injective submonoid $\Omega(X)$ is regular, then it is unit-regular. -/
theorem isUnitRegular_injectiveMonoid_of_isRegular {X : Type*}
    (h : Semigroup.IsRegular (injectiveMonoid X)) :
    Monoid.IsUnitRegular (injectiveMonoid X) := by
  have heq : injectiveMonoid X = permMonoid X := isRegular_injectiveMonoid_iff_eq_permMonoid.mp h
  intro f
  have hf : f.1 ∈ permMonoid X := heq ▸ f.2
  exact (isUnit_injectiveMonoid_iff_bijective.mpr (mem_permMonoid_iff.mp hf)).isUnitRegularElem

/-- If the surjective submonoid $\Gamma(X)$ is regular, then it is unit-regular. -/
theorem isUnitRegular_surjectiveMonoid_of_isRegular {X : Type*}
    (h : Semigroup.IsRegular (surjectiveMonoid X)) :
    Monoid.IsUnitRegular (surjectiveMonoid X) := by
  have heq : surjectiveMonoid X = permMonoid X :=
    isRegular_surjectiveMonoid_iff_eq_permMonoid.mp h
  intro f
  have hf : f.1 ∈ permMonoid X := heq ▸ f.2
  exact (isUnit_surjectiveMonoid_iff_bijective.mpr (mem_permMonoid_iff.mp hf)).isUnitRegularElem

end ClassicSubmonoids

end Papers.arxiv_2102_10282
