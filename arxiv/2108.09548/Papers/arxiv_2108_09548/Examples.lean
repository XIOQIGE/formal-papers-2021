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

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2108_09548.ImplicationAlgebra
public import Papers.arxiv_2108_09548.UnsharpResiduation

/-!
# Concrete Finite Posets, Operation Tables, and Intended-Domain Non-Vacuity Witnesses

This module instantiates `Order.SecPseudocomplPoset`, `Order.SecPseudocomplOrder`,
`Order.PseudocomplementedPoset`, `Order.IAlgebra`, and `Order.IsDivisibleUnsharplyResiduated` on
all concrete finite examples from Sections 1–4 of Ivan Chajda and Helmut Länger, *Implication in
finite posets with pseudocomplemented sections*:

## Main declarations

- `Order.Examples.PentagonN5`: the 5-element pentagon lattice (Figure 1), verifying it is
  non-distributive (`pentagonN5_not_distrib`), not relatively pseudocomplemented
  (`pentagonN5_not_relPseudocompl`), relatively residuated
  (`pentagonN5_isRelativelyResiduated`), and computing its `scompl` and `secImp` tables (noting
  `secImp .a .zero = {.b}` rather than `{.c}`).
- `Order.Examples.CrownSix`: the 6-element non-lattice poset (Figure 2, `\label{ex2}`),
  verifying it has pseudocomplemented sections, is simultaneously relatively pseudocomplemented
  (`crownSix_isRelativelyPseudocomplemented`), satisfies `a ∘ b = b`
  (`crownSix_sectionalPseudocompl_a_b`) while `a → b = {c, d}` (`crownSix_secImp_a_b`), and
  matches the full `scompl`, `secImp`, and relative-pseudocomplement tables.
- `Order.Examples.SevenPoset` and `Order.Examples.FourDiamondM2`: the 7-element poset (Figure 3,
  `\label{ex1}`, Example 4.3) and 4-element complemented subposet (Figure 4, Example 3.8),
  verifying `¬ IsRelativelyPseudocomplemented SevenPoset`, the full `scompl`, `secImp`, and
  `secConj` tables, the Glivenko order isomorphism `sevenPosetRegularEquivM2`, and joint
  intended-domain non-vacuity of `Order.secPseudocomplOrderEquivIAlgebra` and
  `Order.IsDivisibleUnsharplyResiduated`.

## Source correspondence

From `main.tex` (`arXiv:2108.09548`):
- Section 1: Figure 1 (`PentagonN5` and its `x^y`, `→` tables).
- Section 2: `\label{ex2}` (Figure 2, `CrownSix`) and `\label{ex1}` (Figure 3, `SevenPoset`).
- Section 3: Example 3.8 (Figure 4, `FourDiamondM2` and `sevenPosetRegularEquivM2`).
- Section 4: Example 4.3 (`SevenPoset` `⊙` table and unsharp adjointness checks).

## Formalization notes

See `README.md#formalization-notes` for the Figure 1 table entry discrepancy
(`PentagonN5.a → PentagonN5.zero = PentagonN5.b`, printed as `c` in the source table).
-/

@[expose] public section

namespace Papers.arxiv_2108_09548

namespace Order

namespace Examples

section Helpers

private lemma isGreatest_scompl_of_forall {P : Type*} [PartialOrder P]
    (sc : (y : P) → Set.Ici y → Set.Ici y)
    (h1 : ∀ (y : P) (x : Set.Ici y) (z : P), y ≤ z → ((z ≤ x.1 ∧ z ≤ (sc y x).1) ↔ z = y))
    (h2 : ∀ (y : P) (x u : Set.Ici y),
      (∀ z : P, y ≤ z → ((z ≤ x.1 ∧ z ≤ u.1) ↔ z = y)) → u.1 ≤ (sc y x).1) :
    ∀ (y : P) (x : Set.Ici y),
      IsGreatest {z : Set.Ici y | lowerBounds {x, z} = {⊥}} (sc y x) := by
  intro y x
  refine ⟨?_, fun u hu ↦ ?_⟩
  · ext ⟨z, hyz⟩
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.Ici.coe_bot]
    refine ⟨fun hz ↦ (h1 y x z hyz).mp ⟨hz (by simp), hz (by simp)⟩, fun h w hw ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hw with hwx | hw
    · rw [hwx]
      exact (le_of_eq h).trans x.2
    · rw [Set.mem_singleton_iff.mp hw]
      exact (le_of_eq h).trans (sc y x).2
  · refine h2 y x u (fun z hyz ↦ ?_)
    refine ⟨fun ⟨hzx, hzu⟩ ↦ ?_, fun h ↦ ⟨(le_of_eq h).trans x.2, (le_of_eq h).trans u.2⟩⟩
    have hz : (⟨z, hyz⟩ : Set.Ici y) ∈ lowerBounds {x, u} := fun w hw ↦ by
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact hzx
      · rw [Set.mem_singleton_iff.mp hw]; exact hzu
    rw [hu, Set.mem_singleton_iff, Subtype.ext_iff, Set.Ici.coe_bot] at hz
    exact hz

private lemma secImp_eq_of_forall {P : Type*} [PartialOrder P] [OrderTop P]
    [SecPseudocomplPoset P] (scVal : P → P → P)
    (hsc : ∀ (y : P) (x : Set.Ici y), (SecPseudocomplPoset.scompl y x : P) = scVal x.1 y)
    {a b : P} {S : Set P}
    (h : ∀ w : P, w ∈ S ↔ ∃ u : P, (a ≤ u ∧ b ≤ u ∧
      ∀ v : P, a ≤ v → b ≤ v → v ≤ u → u = v) ∧ scVal u b = w) :
    secImp a b = S := by
  ext w
  rw [h w, mem_secImp_iff]
  simp only [mem_minElts_iff, mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨u, ⟨⟨hau, hbu⟩, hmin⟩, hbu', hsu⟩
    refine ⟨u, ⟨hau, hbu, fun v hav hbv hvu ↦ hmin ⟨hav, hbv⟩ hvu⟩, ?_⟩
    rw [← hsu, secCompl_def, hsc b ⟨u, hbu'⟩]
  · rintro ⟨u, ⟨hau, hbu, hmin⟩, hsu⟩
    refine ⟨u, ⟨⟨hau, hbu⟩, fun v ⟨hav, hbv⟩ hvu ↦ hmin v hav hbv hvu⟩, hbu, ?_⟩
    rw [secCompl_def, hsc b ⟨u, hbu⟩, hsu]

private lemma secConj_eq_of_forall {P : Type*} [PartialOrder P] {a b : P} {S : Set P}
    (h : ∀ w : P, w ∈ S ↔ (w ≤ a ∧ w ≤ b ∧ ∀ v : P, v ≤ a → v ≤ b → w ≤ v → w = v)) :
    secConj a b = S := by
  ext w
  rw [h w, mem_secConj_iff]
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  exact ⟨fun ⟨⟨hwa, hwb⟩, hmax⟩ ↦ ⟨hwa, hwb, fun v hva hvb hwv ↦ hmax ⟨hva, hvb⟩ hwv⟩,
    fun ⟨hwa, hwb, hmax⟩ ↦ ⟨⟨hwa, hwb⟩, fun v ⟨hva, hvb⟩ hwv ↦ hmax v hva hvb hwv⟩⟩

end Helpers

/-! ### Section 1: The Pentagon Lattice $N_5$ (Figure 1) -/

/-- The 5-element pentagon lattice `N_5 = {0, a, b, c, 1}` (`0 < a < c < 1`, `0 < b < 1`). -/
inductive PentagonN5 : Type
  | zero
  | a
  | b
  | c
  | one
  deriving DecidableEq, Repr

namespace PentagonN5

/-- Fintype instance listing all five elements of `PentagonN5`. -/
instance : Fintype PentagonN5 where
  elems := {.zero, .a, .b, .c, .one}
  complete x := by cases x <;> simp

/-- Order relation on `PentagonN5`: `0 < a < c < 1` and `0 < b < 1`. -/
def le : PentagonN5 → PentagonN5 → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a => true
  | .a, .c => true
  | .b, .b => true
  | .c, .c => true
  | _, _ => false

/-- Join operation on `PentagonN5`. -/
def supOp : PentagonN5 → PentagonN5 → PentagonN5
  | .zero, y => y
  | x, .zero => x
  | .one, _ => .one
  | _, .one => .one
  | .a, .a => .a
  | .a, .c => .c
  | .c, .a => .c
  | .c, .c => .c
  | .b, .b => .b
  | .a, .b => .one
  | .b, .a => .one
  | .c, .b => .one
  | .b, .c => .one

/-- Meet operation on `PentagonN5`. -/
def infOp : PentagonN5 → PentagonN5 → PentagonN5
  | .one, y => y
  | x, .one => x
  | .zero, _ => .zero
  | _, .zero => .zero
  | .a, .a => .a
  | .a, .c => .a
  | .c, .a => .a
  | .c, .c => .c
  | .b, .b => .b
  | .a, .b => .zero
  | .b, .a => .zero
  | .c, .b => .zero
  | .b, .c => .zero

/-- Lattice instance on `PentagonN5`. -/
instance : Lattice PentagonN5 where
  le x y := le x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := supOp
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := infOp
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- Decidable order relation instance on `PentagonN5`. -/
instance : DecidableLE PentagonN5 :=
  fun x y ↦ inferInstanceAs (Decidable (le x y = true))

/-- Bounded order instance on `PentagonN5` with bottom `.zero` and top `.one`. -/
instance : BoundedOrder PentagonN5 where
  top := .one
  le_top := by decide
  bot := .zero
  bot_le := by decide

/-- Sectional pseudocomplement operation `(x, y) ↦ x^y` on `PentagonN5`. -/
def scomplVal : PentagonN5 → PentagonN5 → PentagonN5
  | .zero, .zero => .one
  | .a, .zero => .b
  | .b, .zero => .c
  | .c, .zero => .b
  | .one, .zero => .zero
  | .a, .a => .one
  | .c, .a => .a
  | .one, .a => .a
  | .b, .b => .one
  | .one, .b => .b
  | .c, .c => .one
  | .one, .c => .c
  | .one, .one => .one
  | _, y => y

/-- Verification that `scomplVal` gives the greatest sectional pseudocomplement on `PentagonN5`. -/
theorem isGreatest_scomplVal : ∀ (y : PentagonN5) (x : Set.Ici y),
    IsGreatest {z : Set.Ici y | lowerBounds {x, z} = {⊥}}
      ⟨scomplVal x.1 y, by rcases x with ⟨x, hyx⟩; revert y x hyx; decide⟩ :=
  isGreatest_scompl_of_forall
    (fun y x ↦ ⟨scomplVal x.1 y, by rcases x with ⟨x, hyx⟩; revert y x hyx; decide⟩)
    (fun y x z hyz ↦ by rcases x with ⟨x, hyx⟩; revert z x hyx hyz; cases y <;> decide)
    (fun y x u h ↦ by
      rcases x with ⟨x, hyx⟩; rcases u with ⟨u, hyu⟩; revert u x hyu hyx; cases y <;> decide)

/-- Bounded order check on `scomplVal` for `PentagonN5`. -/
theorem scomplVal_ge {y x : PentagonN5} (hyx : y ≤ x) : y ≤ scomplVal x y := by
  revert hyx y x; decide

/-- Sectional pseudocomplemented poset instance on `PentagonN5`. -/
instance : SecPseudocomplPoset PentagonN5 where
  scompl y x := ⟨scomplVal x.1 y, scomplVal_ge x.2⟩
  isGreatest_scompl := isGreatest_scomplVal

/-- `PentagonN5` is not distributive: `c ⊓ (a ⊔ b) = c ≠ a = (c ⊓ a) ⊔ (c ⊓ b)`. -/
theorem not_distrib : ¬ (∀ x y z : PentagonN5, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) := by
  intro h
  have h0 : PentagonN5.c ⊓ (PentagonN5.a ⊔ PentagonN5.b) =
      (PentagonN5.c ⊓ PentagonN5.a) ⊔ (PentagonN5.c ⊓ PentagonN5.b) := h .c .a .b
  have hne : PentagonN5.c ⊓ (PentagonN5.a ⊔ PentagonN5.b) ≠
      (PentagonN5.c ⊓ PentagonN5.a) ⊔ (PentagonN5.c ⊓ PentagonN5.b) := by decide
  exact hne h0

/-- The relative pseudocomplement of `c` with respect to `a` does not exist in `PentagonN5`. -/
theorem not_exists_relPseudocompl_c_a : ¬ ∃ x : PentagonN5, IsRelativePseudocompl .c .a x := by
  rintro ⟨x, hx1, hx2⟩
  have hcb : ∀ w : PentagonN5, w ≤ .c → w ≤ .b → w = .zero := by decide
  have ha : (PentagonN5.a : PentagonN5) ≤ x := hx2 (fun w hw ↦ by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hw (by simp))
  have hb : (PentagonN5.b : PentagonN5) ≤ x := hx2 (fun w hw ↦ by
    have hw0 := hcb w (hw (by simp)) (hw (by simp))
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, hw0]
    exact bot_le)
  have h1 : ∀ u : PentagonN5, .a ≤ u → .b ≤ u → u = .one := by decide
  have hx_one := h1 x ha hb
  subst hx_one
  have hc_mem : (PentagonN5.c : PentagonN5) ∈ lowerBounds {PentagonN5.c, PentagonN5.one} := by
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact le_rfl
    · rw [Set.mem_singleton_iff.mp hz]; exact le_top
  have hc_le : (PentagonN5.c : PentagonN5) ≤ .a := hx1 hc_mem (Set.mem_singleton _)
  have hnot : ¬ (PentagonN5.c : PentagonN5) ≤ .a := by decide
  exact hnot hc_le

/-- `PentagonN5` is not relatively pseudocomplemented. -/
theorem not_relPseudocompl : ¬ IsRelativelyPseudocomplemented PentagonN5 :=
  fun h ↦ not_exists_relPseudocompl_c_a (h .c .a)

/-- Expected implication table on `PentagonN5` given by `x → y = (x ∨ y)^y`. -/
def impTable : PentagonN5 → PentagonN5 → PentagonN5
  | .zero, _ => .one
  | .a, .zero => .b
  | .a, .a => .one
  | .a, .b => .b
  | .a, .c => .one
  | .a, .one => .one
  | .b, .zero => .c
  | .b, .a => .a
  | .b, .b => .one
  | .b, .c => .c
  | .b, .one => .one
  | .c, .zero => .b
  | .c, .a => .a
  | .c, .b => .b
  | .c, .c => .one
  | .c, .one => .one
  | .one, y => y

/-- Complete verification of the `secImp` operation table on `PentagonN5`. -/
theorem secImp_eq_table (x y : PentagonN5) : secImp x y = {impTable x y} := by
  refine secImp_eq_of_forall scomplVal (fun _ _ ↦ rfl) (fun w ↦ ?_)
  revert w y x; decide

/-- `PentagonN5` is a relatively residuated lattice under `(· ⊓ ·)` and `(x ⊔ y)^y`. -/
theorem isRelativelyResiduated :
    IsRelativelyResiduated PentagonN5 (· ⊓ ·) (fun x y ↦ secCompl (x ⊔ y) y le_sup_right) :=
  SecPseudocomplPoset.isRelativelyResiduated_of_lattice PentagonN5

end PentagonN5

/-! ### Section 2: Example `\label{ex2}` (Figure 2, 6-Element Crown Poset) -/

/-- The 6-element crown poset `{0, a, b, c, d, 1}` (`0 < a, b < c, d < 1`). -/
inductive CrownSix : Type
  | zero
  | a
  | b
  | c
  | d
  | one
  deriving DecidableEq, Repr

namespace CrownSix

/-- Fintype instance listing all six elements of `CrownSix`. -/
instance : Fintype CrownSix where
  elems := {.zero, .a, .b, .c, .d, .one}
  complete x := by cases x <;> simp

/-- Order relation on `CrownSix`. -/
def le : CrownSix → CrownSix → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a => true
  | .a, .c => true
  | .a, .d => true
  | .b, .b => true
  | .b, .c => true
  | .b, .d => true
  | .c, .c => true
  | .d, .d => true
  | _, _ => false

/-- Partial order instance on `CrownSix`. -/
instance : PartialOrder CrownSix where
  le x y := le x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

/-- Decidable order relation instance on `CrownSix`. -/
instance : DecidableLE CrownSix :=
  fun x y ↦ inferInstanceAs (Decidable (le x y = true))

/-- Bounded order instance on `CrownSix` with bottom `.zero` and top `.one`. -/
instance : BoundedOrder CrownSix where
  top := .one
  le_top := by decide
  bot := .zero
  bot_le := by decide

/-- `CrownSix` is not a lattice (`a` and `b` have no join). -/
theorem not_lattice_a_b : ¬ ∃ s : CrownSix, IsLUB {CrownSix.a, CrownSix.b} s := by
  rintro ⟨s, hs1, hs2⟩
  have hsc : s ≤ .c := hs2 (fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · decide
    · rw [Set.mem_singleton_iff.mp hz]; decide)
  have hsd : s ≤ .d := hs2 (fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · decide
    · rw [Set.mem_singleton_iff.mp hz]; decide)
  have hsa : (.a : CrownSix) ≤ s := hs1 (by simp)
  have hsb : (.b : CrownSix) ≤ s := hs1 (by simp)
  have hno : ¬ ∃ t : CrownSix, .a ≤ t ∧ .b ≤ t ∧ t ≤ .c ∧ t ≤ .d := by decide
  exact hno ⟨s, hsa, hsb, hsc, hsd⟩

/-- Sectional pseudocomplement operation `(x, y) ↦ x^y` on `CrownSix`. -/
def scomplVal : CrownSix → CrownSix → CrownSix
  | .zero, .zero => .one
  | .a, .zero => .b
  | .b, .zero => .a
  | .c, .zero => .zero
  | .d, .zero => .zero
  | .one, .zero => .zero
  | .a, .a => .one
  | .c, .a => .d
  | .d, .a => .c
  | .one, .a => .a
  | .b, .b => .one
  | .c, .b => .d
  | .d, .b => .c
  | .one, .b => .b
  | .c, .c => .one
  | .one, .c => .c
  | .d, .d => .one
  | .one, .d => .d
  | .one, .one => .one
  | _, y => y

/-- Bound check for `CrownSix.scomplVal`. -/
theorem scomplVal_ge {y x : CrownSix} (hyx : y ≤ x) : y ≤ scomplVal x y := by
  revert hyx y x; decide

/-- Verification that `scomplVal` gives the greatest sectional pseudocomplement on `CrownSix`. -/
theorem isGreatest_scomplVal : ∀ (y : CrownSix) (x : Set.Ici y),
    IsGreatest {z : Set.Ici y | lowerBounds {x, z} = {⊥}} ⟨scomplVal x.1 y, scomplVal_ge x.2⟩ :=
  isGreatest_scompl_of_forall
    (fun y x ↦ ⟨scomplVal x.1 y, scomplVal_ge x.2⟩)
    (fun y x z hyz ↦ by rcases x with ⟨x, hyx⟩; revert z x hyx hyz; cases y <;> decide)
    (fun y x u h ↦ by
      rcases x with ⟨x, hyx⟩; rcases u with ⟨u, hyu⟩; revert u x hyu hyx; cases y <;> decide)

/-- Sectional pseudocomplemented poset instance on `CrownSix`. -/
instance : SecPseudocomplPoset CrownSix where
  scompl y x := ⟨scomplVal x.1 y, scomplVal_ge x.2⟩
  isGreatest_scompl := isGreatest_scomplVal

/-- Relative pseudocomplement table `x * y` on `CrownSix`. -/
def relTable : CrownSix → CrownSix → CrownSix
  | .zero, _ => .one
  | .a, .zero => .b
  | .a, .a => .one
  | .a, .b => .b
  | .a, _ => .one
  | .b, .zero => .a
  | .b, .a => .a
  | .b, .b => .one
  | .b, _ => .one
  | .c, .zero => .zero
  | .c, .a => .a
  | .c, .b => .b
  | .c, .c => .one
  | .c, .d => .d
  | .c, .one => .one
  | .d, .zero => .zero
  | .d, .a => .a
  | .d, .b => .b
  | .d, .c => .c
  | .d, .d => .one
  | .d, .one => .one
  | .one, y => y

/-- Every pair in `CrownSix` has relative pseudocomplement `relTable x y`. -/
theorem isRelativePseudocompl_relTable (x y : CrownSix) :
    IsRelativePseudocompl x y (relTable x y) := by
  refine ⟨?_, ?_⟩
  · intro w hw
    have hwx : w ≤ x := hw (by simp)
    have hwr : w ≤ relTable x y := hw (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hrel : ∀ x y w : CrownSix, w ≤ x → w ≤ relTable x y → w ≤ y := by decide
    have hwy : w ≤ y := hrel x y w hwx hwr
    intro z hz
    rwa [Set.mem_singleton_iff.mp hz]
  · intro u hu
    have hsub : ∀ w : CrownSix, w ≤ x → w ≤ u → w ≤ y :=
      fun w hwx hwu ↦ hu (fun z hz ↦ by
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact hwx
        · rw [Set.mem_singleton_iff.mp hz]; exact hwu) (Set.mem_singleton y)
    have hmax : ∀ x y u : CrownSix, (∀ w : CrownSix, w ≤ x → w ≤ u → w ≤ y) → u ≤ relTable x y := by
      decide
    exact hmax x y u hsub

/-- `CrownSix` is relatively pseudocomplemented. -/
theorem isRelativelyPseudocomplemented : IsRelativelyPseudocomplemented CrownSix :=
  fun x y ↦ ⟨relTable x y, isRelativePseudocompl_relTable x y⟩

/-- The sectional pseudocomplement `a ∘ b` of `a` with respect to `b` in `CrownSix` is `b`. -/
theorem sectionalPseudocompl_a_b : IsSectionalPseudocompl CrownSix.a CrownSix.b CrownSix.b := by
  refine ⟨?_, ?_⟩
  · ext w
    simp only [mem_lowerBounds, Set.mem_insert_iff, mem_upperBounds, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq]
    refine ⟨fun ⟨hwb, _⟩ ↦ hwb, fun hwb ↦ ⟨hwb, fun u ⟨_, hbu⟩ ↦ hwb.trans hbu⟩⟩
  · intro u hu
    have hau_elim : CrownSix.a ≤ u → False := fun hau ↦ by
      have ha_mem : (CrownSix.a : CrownSix) ∈ lowerBounds (insert u (upperBounds {.a, .b})) := by
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact hau
        · exact hw (by simp)
      rw [hu] at ha_mem
      have hab : (CrownSix.a : CrownSix) ≤ .b := ha_mem (Set.mem_singleton _)
      have hnot : ¬ (CrownSix.a : CrownSix) ≤ .b := by decide
      exact hnot hab
    cases u
    · decide
    · exact False.elim (hau_elim (by decide))
    · decide
    · exact False.elim (hau_elim (by decide))
    · exact False.elim (hau_elim (by decide))
    · exact False.elim (hau_elim (by decide))

/-- Unsharp implication table `x → y` on `CrownSix`. -/
def secImpTable : CrownSix → CrownSix → Set CrownSix
  | .zero, _ => {.one}
  | .a, .zero => {.b}
  | .a, .a => {.one}
  | .a, .b => {.c, .d}
  | .a, _ => {.one}
  | .b, .zero => {.a}
  | .b, .a => {.c, .d}
  | .b, .b => {.one}
  | .b, _ => {.one}
  | .c, .zero => {.zero}
  | .c, .a => {.d}
  | .c, .b => {.d}
  | .c, .c => {.one}
  | .c, .d => {.d}
  | .c, .one => {.one}
  | .d, .zero => {.zero}
  | .d, .a => {.c}
  | .d, .b => {.c}
  | .d, .c => {.c}
  | .d, .d => {.one}
  | .d, .one => {.one}
  | .one, y => {y}

/-- Complete verification of the `secImp` operation table on `CrownSix`. -/
theorem secImp_eq_table (x y : CrownSix) : secImp x y = secImpTable x y := by
  refine secImp_eq_of_forall scomplVal (fun _ _ ↦ rfl) (fun w ↦ ?_)
  revert w
  cases x <;> cases y <;> simp only [secImpTable, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    decide

/-- On `CrownSix`, `a → b = {c, d}` (strictly above `a * b = b`). -/
theorem secImp_a_b : secImp CrownSix.a CrownSix.b = {CrownSix.c, CrownSix.d} :=
  secImp_eq_table .a .b

/-- Joint intended-domain non-vacuity witness on `CrownSix`: `SecPseudocomplOrder`, `IAlgebra`,
round-trip correspondence, and divisible unsharp residuation all hold on `CrownSix`. -/
theorem nonvacuity_witness :
    let ps : SecPseudocomplOrder CrownSix := ⟨inferInstance, inferInstance, inferInstance⟩
    ps.toIAlgebra.toSecPseudocomplOrder = ps ∧
      IsDivisibleUnsharplyResiduated CrownSix secConj secImp :=
  ⟨secPseudocomplOrder_toIAlgebra_toSecPseudocomplOrder _,
   SecPseudocomplPoset.isDivisibleUnsharplyResiduated CrownSix⟩

end CrownSix

/-! ### Section 2 & 3 & 4: Example `\label{ex1}` (Figure 3), Figure 4, and Example 4.3 -/

/-- The 7-element poset `{0, a, b, c, d, e, 1}` (`0 < a < b < d, e < 1` and
`0 < c < d, e < 1`). -/
inductive SevenPoset : Type
  | zero
  | a
  | b
  | c
  | d
  | e
  | one
  deriving DecidableEq, Repr

namespace SevenPoset

/-- Fintype instance listing all seven elements of `SevenPoset`. -/
instance : Fintype SevenPoset where
  elems := {.zero, .a, .b, .c, .d, .e, .one}
  complete x := by cases x <;> simp

/-- Order relation on `SevenPoset`. -/
def le : SevenPoset → SevenPoset → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a => true
  | .a, .b => true
  | .a, .d => true
  | .a, .e => true
  | .b, .b => true
  | .b, .d => true
  | .b, .e => true
  | .c, .c => true
  | .c, .d => true
  | .c, .e => true
  | .d, .d => true
  | .e, .e => true
  | _, _ => false

/-- Partial order instance on `SevenPoset`. -/
instance : PartialOrder SevenPoset where
  le x y := le x y = true
  le_refl := by decide
  le_trans p q r := by cases p <;> revert q r <;> decide
  le_antisymm := by decide

/-- Decidable order relation instance on `SevenPoset`. -/
instance : DecidableLE SevenPoset :=
  fun x y ↦ inferInstanceAs (Decidable (le x y = true))

/-- Bounded order instance on `SevenPoset` with bottom `.zero` and top `.one`. -/
instance : BoundedOrder SevenPoset where
  top := .one
  le_top := by decide
  bot := .zero
  bot_le := by decide

/-- Sectional pseudocomplement operation `(x, y) ↦ x^y` on `SevenPoset`. -/
def scomplVal : SevenPoset → SevenPoset → SevenPoset
  | .zero, .zero => .one
  | .a, .zero => .c
  | .b, .zero => .c
  | .c, .zero => .b
  | .d, .zero => .zero
  | .e, .zero => .zero
  | .one, .zero => .zero
  | .a, .a => .one
  | .b, .a => .a
  | .d, .a => .a
  | .e, .a => .a
  | .one, .a => .a
  | .b, .b => .one
  | .d, .b => .e
  | .e, .b => .d
  | .one, .b => .b
  | .c, .c => .one
  | .d, .c => .e
  | .e, .c => .d
  | .one, .c => .c
  | .d, .d => .one
  | .one, .d => .d
  | .e, .e => .one
  | .one, .e => .e
  | .one, .one => .one
  | _, y => y

/-- Bound check for `SevenPoset.scomplVal`. -/
theorem scomplVal_ge {y x : SevenPoset} (hyx : y ≤ x) : y ≤ scomplVal x y := by
  revert hyx y x; decide

/-- Verification that `scomplVal` gives the greatest sectional pseudocomplement on `SevenPoset`. -/
theorem isGreatest_scomplVal : ∀ (y : SevenPoset) (x : Set.Ici y),
    IsGreatest {z : Set.Ici y | lowerBounds {x, z} = {⊥}} ⟨scomplVal x.1 y, scomplVal_ge x.2⟩ :=
  isGreatest_scompl_of_forall
    (fun y x ↦ ⟨scomplVal x.1 y, scomplVal_ge x.2⟩)
    (fun y x z hyz ↦ by rcases x with ⟨x, hyx⟩; revert z x hyx hyz; cases y <;> decide)
    (fun y x u h ↦ by
      rcases x with ⟨x, hyx⟩; rcases u with ⟨u, hyu⟩; revert u x hyu hyx; cases y <;> decide)

/-- Sectional pseudocomplemented poset instance on `SevenPoset`. -/
instance : SecPseudocomplPoset SevenPoset where
  scompl y x := ⟨scomplVal x.1 y, scomplVal_ge x.2⟩
  isGreatest_scompl := isGreatest_scomplVal

/-- Bounded pseudocomplemented poset instance on `SevenPoset` induced by `x ↦ x^0`. -/
instance : PseudocomplementedPoset SevenPoset :=
  toPseudocomplementedPoset

/-- In `SevenPoset`, the relative pseudocomplement of `b` with respect to `a` does not exist. -/
theorem not_exists_relPseudocompl_b_a : ¬ ∃ x : SevenPoset, IsRelativePseudocompl .b .a x := by
  rintro ⟨x, hx1, hx2⟩
  have ha : (SevenPoset.a : SevenPoset) ≤ x := hx2 (fun w hw ↦ by
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hw (by simp))
  have hbc : ∀ w : SevenPoset, w ≤ .b → w ≤ .c → w = .zero := by decide
  have hc : (SevenPoset.c : SevenPoset) ≤ x := hx2 (fun w hw ↦ by
    have hw0 := hbc w (hw (by simp)) (hw (by simp))
    intro z hz
    rw [Set.mem_singleton_iff.mp hz, hw0]
    exact bot_le)
  have hde : ∀ u : SevenPoset, .a ≤ u → .c ≤ u → u = .d ∨ u = .e ∨ u = .one := by decide
  have hbm_d : (SevenPoset.b : SevenPoset) ∈ lowerBounds {SevenPoset.b, SevenPoset.d} := by
    intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact le_rfl
    · rw [Set.mem_singleton_iff.mp hz]; decide
  have hbm_e : (SevenPoset.b : SevenPoset) ∈ lowerBounds {SevenPoset.b, SevenPoset.e} := by
    intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact le_rfl
    · rw [Set.mem_singleton_iff.mp hz]; decide
  have hbm_one : (SevenPoset.b : SevenPoset) ∈ lowerBounds {SevenPoset.b, SevenPoset.one} := by
    intro z hz; rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact le_rfl
    · rw [Set.mem_singleton_iff.mp hz]; exact le_top
  have hnot : ¬ (SevenPoset.b : SevenPoset) ≤ .a := by decide
  rcases hde x ha hc with rfl | rfl | rfl
  · exact hnot (hx1 hbm_d (Set.mem_singleton _))
  · exact hnot (hx1 hbm_e (Set.mem_singleton _))
  · exact hnot (hx1 hbm_one (Set.mem_singleton _))

/-- `SevenPoset` is not relatively pseudocomplemented. -/
theorem not_relPseudocompl : ¬ IsRelativelyPseudocomplemented SevenPoset :=
  fun h ↦ not_exists_relPseudocompl_b_a (h .b .a)

/-- Expected implication table `x → y` on `SevenPoset`. -/
def secImpTable : SevenPoset → SevenPoset → Set SevenPoset
  | .zero, _ => {.one}
  | .a, .zero => {.c}
  | .a, .a => {.one}
  | .a, .b => {.one}
  | .a, .c => {.d, .e}
  | .a, _ => {.one}
  | .b, .zero => {.c}
  | .b, .a => {.a}
  | .b, .b => {.one}
  | .b, .c => {.d, .e}
  | .b, _ => {.one}
  | .c, .zero => {.b}
  | .c, .a => {.a}
  | .c, .b => {.d, .e}
  | .c, _ => {.one}
  | .d, .zero => {.zero}
  | .d, .a => {.a}
  | .d, .b => {.e}
  | .d, .c => {.e}
  | .d, .d => {.one}
  | .d, .e => {.e}
  | .d, .one => {.one}
  | .e, .zero => {.zero}
  | .e, .a => {.a}
  | .e, .b => {.d}
  | .e, .c => {.d}
  | .e, .d => {.d}
  | .e, .e => {.one}
  | .e, .one => {.one}
  | .one, y => {y}

/-- Complete verification of the `secImp` operation table on `SevenPoset`. -/
theorem secImp_eq_table (x y : SevenPoset) : secImp x y = secImpTable x y := by
  refine secImp_eq_of_forall scomplVal (fun _ _ ↦ rfl) (fun w ↦ ?_)
  revert w
  cases x <;> cases y <;> simp only [secImpTable, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    decide

/-- Expected conjunction table `x ⊙ y` on `SevenPoset`. -/
def secConjTable : SevenPoset → SevenPoset → Set SevenPoset
  | .zero, _ => {.zero}
  | _, .zero => {.zero}
  | .one, y => {y}
  | x, .one => {x}
  | .a, .c => {.zero}
  | .c, .a => {.zero}
  | .a, _ => {.a}
  | _, .a => {.a}
  | .b, .c => {.zero}
  | .c, .b => {.zero}
  | .b, _ => {.b}
  | _, .b => {.b}
  | .c, _ => {.c}
  | _, .c => {.c}
  | .d, .d => {.d}
  | .e, .e => {.e}
  | .d, .e => {.b, .c}
  | .e, .d => {.b, .c}

/-- Complete verification of the `secConj` operation table on `SevenPoset`. -/
theorem secConj_eq_table (x y : SevenPoset) : secConj x y = secConjTable x y := by
  refine secConj_eq_of_forall (fun w ↦ ?_)
  revert w
  cases x <;> cases y <;> simp only [secConjTable, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    decide

/-- In `SevenPoset`, `d ⊙ e = {b, c}` is not a singleton, and the unsharp adjointness checks for
`b ∈ d ⊙ e` and `c ∈ e ⊙ d` hold. -/
theorem example_4_3_checks :
    secConj SevenPoset.d SevenPoset.e = {SevenPoset.b, SevenPoset.c} ∧
      SevenPoset.b ∈ secConj SevenPoset.d SevenPoset.e ∧
      (SevenPoset.b : SevenPoset) ≤ .d ∧ (SevenPoset.b : SevenPoset) ≤ .e ∧
      secImp SevenPoset.e SevenPoset.b = {SevenPoset.d} ∧
      SevenPoset.c ∈ secConj SevenPoset.e SevenPoset.d ∧
      (SevenPoset.c : SevenPoset) ≤ .e ∧ (SevenPoset.c : SevenPoset) ≤ .d ∧
      secImp SevenPoset.d SevenPoset.c = {SevenPoset.e} := by
  refine ⟨secConj_eq_table .d .e, ?_, by decide, by decide, secImp_eq_table .e .b, ?_,
    by decide, by decide, secImp_eq_table .d .c⟩
  · rw [secConj_eq_table .d .e]; simp [secConjTable]
  · rw [secConj_eq_table .e .d]; simp [secConjTable]

/-- Joint intended-domain non-vacuity witness on `SevenPoset`. -/
theorem nonvacuity_witness :
    let ps : SecPseudocomplOrder SevenPoset := ⟨inferInstance, inferInstance, inferInstance⟩
    ps.toIAlgebra.toSecPseudocomplOrder = ps ∧
      IsDivisibleUnsharplyResiduated SevenPoset secConj secImp :=
  ⟨secPseudocomplOrder_toIAlgebra_toSecPseudocomplOrder _,
   SecPseudocomplPoset.isDivisibleUnsharplyResiduated SevenPoset⟩

end SevenPoset

/-- The 4-element complemented diamond poset `M₂ = {0, b, c, 1}` (`0 < b, c < 1`). -/
inductive FourDiamondM2 : Type
  | zero
  | b
  | c
  | one
  deriving DecidableEq, Repr

namespace FourDiamondM2

/-- Fintype instance listing all four elements of `FourDiamondM2`. -/
instance : Fintype FourDiamondM2 where
  elems := {.zero, .b, .c, .one}
  complete x := by cases x <;> simp

/-- Order relation on `FourDiamondM2`. -/
def le : FourDiamondM2 → FourDiamondM2 → Bool
  | .zero, _ => true
  | _, .one => true
  | .b, .b => true
  | .c, .c => true
  | _, _ => false

/-- Partial order instance on `FourDiamondM2`. -/
instance : PartialOrder FourDiamondM2 where
  le x y := le x y = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

/-- Decidable order relation instance on `FourDiamondM2`. -/
instance : DecidableLE FourDiamondM2 :=
  fun x y ↦ inferInstanceAs (Decidable (le x y = true))

/-- Bounded order instance on `FourDiamondM2` with bottom `.zero` and top `.one`. -/
instance : BoundedOrder FourDiamondM2 where
  top := .one
  le_top := by decide
  bot := .zero
  bot_le := by decide

/-- Complement operation on `FourDiamondM2`. -/
def complOp : FourDiamondM2 → FourDiamondM2
  | .zero => .one
  | .b => .c
  | .c => .b
  | .one => .zero

/-- `FourDiamondM2` is a complemented poset under `complOp`. -/
theorem isComplementedPoset : IsComplementedPoset FourDiamondM2 complOp := by
  intro a
  constructor
  · ext w
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    revert w a; decide
  · ext w
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    revert w a; decide

/-- Projection map from `SevenPoset` to `FourDiamondM2` on regular elements. -/
def toM2Val : SevenPoset → FourDiamondM2
  | .zero => .zero
  | .b => .b
  | .c => .c
  | .one => .one
  | _ => .zero

/-- Embedding of `FourDiamondM2` into `SevenPoset`. -/
def ofM2Val : FourDiamondM2 → SevenPoset
  | .zero => .zero
  | .b => .b
  | .c => .c
  | .one => .one

/-- Embedding of `FourDiamondM2` into `Order.RegularSubposet SevenPoset`. -/
def ofM2 (y : FourDiamondM2) : RegularSubposet SevenPoset :=
  match y with
  | .zero => ⟨.zero, .one, rfl⟩
  | .b => ⟨.b, .c, rfl⟩
  | .c => ⟨.c, .b, rfl⟩
  | .one => ⟨.one, .zero, rfl⟩

@[simp, grind =]
lemma coe_ofM2 (y : FourDiamondM2) :
    ((ofM2 y : RegularSubposet SevenPoset) : SevenPoset) = ofM2Val y := by
  cases y <;> rfl

@[simp, grind =]
lemma toM2Val_ofM2Val (y : FourDiamondM2) : toM2Val (ofM2Val y) = y := by
  cases y <;> rfl

@[simp, grind =]
lemma ofM2_toM2Val (x : RegularSubposet SevenPoset) : ofM2 (toM2Val (x : SevenPoset)) = x := by
  rcases x with ⟨x, u, rfl⟩
  cases u <;> rfl

@[simp, grind =]
lemma compl_ofM2 (y : FourDiamondM2) :
    RegularSubposet.compl (ofM2 y) = ofM2 (complOp y) := by
  cases y <;> rfl

@[simp, grind =]
lemma complOp_zero : complOp .zero = .one := rfl

@[simp, grind =]
lemma complOp_b : complOp .b = .c := rfl

@[simp, grind =]
lemma complOp_c : complOp .c = .b := rfl

@[simp, grind =]
lemma complOp_one : complOp .one = .zero := rfl

/-- Explicit order isomorphism between the Glivenko regular subposet `RegularSubposet SevenPoset`
and `FourDiamondM2`, preserving complementation. -/
def sevenPosetRegularEquivM2 : RegularSubposet SevenPoset ≃o FourDiamondM2 where
  toFun x := toM2Val (x : SevenPoset)
  invFun := ofM2
  left_inv x := ofM2_toM2Val x
  right_inv y := by cases y <;> rfl
  map_rel_iff' := by
    rintro ⟨x, u, rfl⟩ ⟨y, v, rfl⟩
    change _ ≤ _ ↔ (PseudocomplementedPoset.pcompl u : SevenPoset) ≤
      PseudocomplementedPoset.pcompl v
    cases u <;> cases v <;> decide

@[simp, grind =]
lemma sevenPosetRegularEquivM2_apply (x : RegularSubposet SevenPoset) :
    sevenPosetRegularEquivM2 x = toM2Val (x : SevenPoset) := rfl

@[simp, grind =]
lemma sevenPosetRegularEquivM2_symm_apply (y : FourDiamondM2) :
    sevenPosetRegularEquivM2.symm y = ofM2 y := rfl

/-- `sevenPosetRegularEquivM2` commutes with complementation (`compl` vs `complOp`). -/
theorem sevenPosetRegularEquivM2_compl (x : RegularSubposet SevenPoset) :
    sevenPosetRegularEquivM2 (RegularSubposet.compl x) = complOp (sevenPosetRegularEquivM2 x) := by
  rcases x with ⟨x, u, rfl⟩
  cases u <;> rfl

end FourDiamondM2

end Examples

end Order

end Papers.arxiv_2108_09548
