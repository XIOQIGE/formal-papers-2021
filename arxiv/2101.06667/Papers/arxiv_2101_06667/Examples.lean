module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Sarode, Vinayak Joshi,
   "$\mathfrak{X}$-elements in multiplicative lattices -- A generalization of $J$-ideals,
   $n$-ideals and $r$-ideals in rings", arXiv:2101.06667, https://arxiv.org/abs/2101.06667.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2101_06667.XElements

/-!
# Concrete Finite Lattice and Ring-Ideal Examples & Counterexamples

This module formalizes all concrete examples and remark counterexamples in Section 2 of Sachin
Sarode and Vinayak Joshi, *$\mathfrak{X}$-elements in multiplicative lattices — A generalization of
$J$-ideals, $n$-ideals and $r$-ideals in rings* (`arXiv:2101.06667`):

* `Example 2.2` (``, Figure 1 ``): The 6-element non-reduced
  pentagon-topped multiplicative lattice `Example22Lattice = {0, a, b, c, d, 1}` with trivial
  multiplication (`x * y = 0` for `x, y ≠ 1`, `x * 1 = 1 * x = x`), where every proper element is
  an `example22X`-element for `example22X = {0, a, b, c, d}`.
* `Remark 2.5` (``): Non-converse of Lemma 2.4 (``) in the non-reduced
  ideal lattice `Ideal (ZMod 12)` with `zmod12X = {(0), (6)}`.
* `Remark 2.10` (``): Failure of join-closure of `X`-elements in `Ideal (ZMod 15)`
  with `zmod15X = {(0), (3), (5)}`, where `(3)` and `(5)` are `zmod15X`-elements whose join `(1)`
  is not.
* `Remark 2.23` (``): Mutual independence of `IsXMultiplicativelyClosed` and
  `IsMultiplicativelyClosed` on `Example22Lattice` (`A = {1, c, d}`) and `Ideal (ZMod 12)`
  (`A = {(1)}`).
-/

@[expose] public section

namespace Papers.arxiv_2101_06667

/-!
## Example 2.2 (``) and Remark 2.23 (``), Part 1
-/

/-- `Example 2.2` (``, Figure 1 ``): Carrier of the 6-element lattice
`K = {0, a, b, c, d, 1}` with chains `0 < a < b < d < 1` and `0 < c < d < 1` (`c` incomparable to
`a` and `b`). -/
inductive Example22Lattice : Type
  | zero
  | a
  | b
  | c
  | d
  | one
  deriving DecidableEq, Repr

namespace Example22Lattice

instance : Fintype Example22Lattice where
  elems := {.zero, .a, .b, .c, .d, .one}
  complete x := by cases x <;> decide

instance : Nontrivial Example22Lattice :=
  ⟨.zero, .one, by decide⟩

/-- Rank-respecting decidable ordering of Figure 1 (``). -/
def leBool : Example22Lattice → Example22Lattice → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a | .a, .b | .a, .d => true
  | .b, .b | .b, .d => true
  | .c, .c | .c, .d => true
  | .d, .d => true
  | _, _ => false

/-- Join operation on `Example22Lattice`. -/
def supOp : Example22Lattice → Example22Lattice → Example22Lattice
  | .zero, y => y
  | x, .zero => x
  | .one, _ => .one
  | _, .one => .one
  | .a, .a => .a
  | .a, .b | .b, .a | .b, .b => .b
  | .c, .c => .c
  | _, _ => .d

/-- Meet operation on `Example22Lattice`. -/
def infOp : Example22Lattice → Example22Lattice → Example22Lattice
  | .one, y => y
  | x, .one => x
  | .zero, _ => .zero
  | _, .zero => .zero
  | .d, y => y
  | x, .d => x
  | .a, .a | .a, .b | .b, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | _, _ => .zero

instance : Lattice Example22Lattice where
  le x y := leBool x y = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := supOp
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := infOp
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance : DecidableRel ((· ≤ ·) : Example22Lattice → Example22Lattice → Prop) :=
  fun x y => inferInstanceAs (Decidable (leBool x y = true))

instance : BoundedOrder Example22Lattice where
  top := .one
  le_top x := by cases x <;> decide
  bot := .zero
  bot_le x := by cases x <;> decide

noncomputable instance : CompleteLattice Example22Lattice where
  sSup s := by classical exact (Finset.univ.filter (· ∈ s)).sup id
  isLUB_sSup s :=
    ⟨fun x hx => by
      classical
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩),
     fun x hx => by
      classical
      exact Finset.sup_le fun y hy => hx (Finset.mem_filter.mp hy).2⟩
  sInf s := by classical exact (Finset.univ.filter (· ∈ s)).inf id
  isGLB_sInf s :=
    ⟨fun x hx => by
      classical
      exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩),
     fun x hx => by
      classical
      exact Finset.le_inf fun y hy => hx (Finset.mem_filter.mp hy).2⟩

@[simp]
theorem bot_eq_zero : (⊥ : Example22Lattice) = .zero :=
  rfl

@[simp]
theorem top_eq_one : (⊤ : Example22Lattice) = .one :=
  rfl

/-- `Example 2.2` (``): Trivial multiplication `x * y = 0` for `x, y ≠ 1` and
`x * 1 = 1 * x = x`. -/
def mulOp (x y : Example22Lattice) : Example22Lattice :=
  match x, y with
  | .one, z => z
  | z, .one => z
  | _, _ => .zero

instance : CommMonoid Example22Lattice where
  mul := mulOp
  one := .one
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> decide
  one_mul x := by cases x <;> decide
  mul_one x := by cases x <;> decide
  mul_comm x y := by cases x <;> cases y <;> decide

private lemma sSup_eq_one_iff (s : Set Example22Lattice) :
    sSup s = .one ↔ Example22Lattice.one ∈ s := by
  constructor
  · intro h
    by_contra hone
    have hle_d : sSup s ≤ .d := by
      refine sSup_le fun y hy => ?_
      cases y with
      | one => exact (hone hy).elim
      | zero | a | b | c | d => decide
    rw [h] at hle_d
    exact absurd hle_d (by decide)
  · intro hone
    exact top_le_iff.mp (le_sSup hone)

/-- `Example 2.2` (``): `Example22Lattice` is a Ward–Dilworth multiplicative lattice. -/
instance : IsMultiplicativeLattice Example22Lattice where
  one_eq_top := rfl
  mul_sSup_distrib x s := by
    cases x with
    | one =>
      change mulOp .one (sSup s) = ⨆ y ∈ s, mulOp .one y
      have hmul : ∀ y, mulOp .one y = y := fun y => by cases y <;> rfl
      simp_rw [hmul, ← sSup_eq_iSup]
    | zero =>
      have hmul : ∀ y, mulOp .zero y = .zero := fun y => by cases y <;> rfl
      change mulOp .zero (sSup s) = ⨆ y ∈ s, mulOp .zero y
      simp_rw [hmul]
      exact le_antisymm bot_le (iSup₂_le fun _ _ => le_rfl)
    | a =>
      by_cases h1 : Example22Lattice.one ∈ s
      · have hsup : sSup s = .one := (sSup_eq_one_iff s).mpr h1
        rw [hsup]
        refine le_antisymm ?_ ?_
        · exact le_iSup₂_of_le .one h1 le_rfl
        · refine iSup₂_le fun y _ => ?_
          cases y <;> decide
      · have hne : sSup s ≠ .one := fun h => h1 ((sSup_eq_one_iff s).mp h)
        have hleft : Example22Lattice.a * sSup s = ⊥ := by
          rcases h : sSup s with _ | _ | _ | _ | _ | _ <;> try rfl
          exact (hne h).elim
        rw [hleft, eq_comm, iSup_eq_bot]
        intro y
        rw [iSup_eq_bot]
        intro hys
        cases y with
        | one => exact (h1 hys).elim
        | zero | a | b | c | d => rfl
    | b =>
      by_cases h1 : Example22Lattice.one ∈ s
      · rw [(sSup_eq_one_iff s).mpr h1]
        refine le_antisymm (le_iSup₂_of_le .one h1 le_rfl) ?_
        exact iSup₂_le fun y _ => by cases y <;> decide
      · have hne : sSup s ≠ .one := fun h => h1 ((sSup_eq_one_iff s).mp h)
        have hleft : Example22Lattice.b * sSup s = ⊥ := by
          rcases h : sSup s with _ | _ | _ | _ | _ | _ <;> try rfl
          exact (hne h).elim
        rw [hleft, eq_comm, iSup_eq_bot]
        intro y
        rw [iSup_eq_bot]
        intro hys
        cases y with
        | one => exact (h1 hys).elim
        | zero | a | b | c | d => rfl
    | c =>
      by_cases h1 : Example22Lattice.one ∈ s
      · rw [(sSup_eq_one_iff s).mpr h1]
        refine le_antisymm (le_iSup₂_of_le .one h1 le_rfl) ?_
        exact iSup₂_le fun y _ => by cases y <;> decide
      · have hne : sSup s ≠ .one := fun h => h1 ((sSup_eq_one_iff s).mp h)
        have hleft : Example22Lattice.c * sSup s = ⊥ := by
          rcases h : sSup s with _ | _ | _ | _ | _ | _ <;> try rfl
          exact (hne h).elim
        rw [hleft, eq_comm, iSup_eq_bot]
        intro y
        rw [iSup_eq_bot]
        intro hys
        cases y with
        | one => exact (h1 hys).elim
        | zero | a | b | c | d => rfl
    | d =>
      by_cases h1 : Example22Lattice.one ∈ s
      · rw [(sSup_eq_one_iff s).mpr h1]
        refine le_antisymm (le_iSup₂_of_le .one h1 le_rfl) ?_
        exact iSup₂_le fun y _ => by cases y <;> decide
      · have hne : sSup s ≠ .one := fun h => h1 ((sSup_eq_one_iff s).mp h)
        have hleft : Example22Lattice.d * sSup s = ⊥ := by
          rcases h : sSup s with _ | _ | _ | _ | _ | _ <;> try rfl
          exact (hne h).elim
        rw [hleft, eq_comm, iSup_eq_bot]
        intro y
        rw [iSup_eq_bot]
        intro hys
        cases y with
        | one => exact (h1 hys).elim
        | zero | a | b | c | d => rfl

instance : IsCompactLattice Example22Lattice where
  isCompactElement_all x := IsCompactElement.of_wellFoundedGT x

instance : IsCLattice Example22Lattice :=
  IsCompactLattice.toIsCLattice

end Example22Lattice

/-- `Example 2.2` (``): The subset `X = {0, a, b, c, d}` of all proper elements of
`Example22Lattice`. -/
def example22X : Set Example22Lattice :=
  {.zero, .a, .b, .c, .d}

/-- `Example 2.2` (``): `Example22Lattice` is non-reduced
(`d ≠ 0` while `d ^ 2 = 0`). -/
theorem not_isReducedLattice_example22Lattice : ¬ IsReducedLattice Example22Lattice := by
  intro hred
  have hd : IsNilpotentElement Example22Lattice.d := ⟨2, by omega, rfl⟩
  exact absurd (hred .d hd) (by decide)

/-- `Example 2.2` (``): `example22X = {0, a, b, c, d}` is $M$-closed in
`Example22Lattice`. -/
theorem isMClosed_example22X : IsMClosed example22X := by
  refine ⟨⟨.zero, by simp [example22X]⟩, ?_⟩
  intro x y hx hy
  have hx1 : x ≠ .one := by
    rintro rfl
    simp [example22X] at hx
  have hy1 : y ≠ .one := by
    rintro rfl
    simp [example22X] at hy
  have hmul : x * y = .zero := by
    cases x <;> cases y <;> first | contradiction | rfl
  rw [hmul]
  simp [example22X]

/-- `Example 2.2` (``): Every proper element of `Example22Lattice` is an
`example22X`-element. -/
theorem isXElement_example22X_of_ne_top {i : Example22Lattice} (hi : i ≠ ⊤) :
    IsXElement example22X i := by
  refine ⟨hi, fun x y hxy hx => ?_⟩
  have hx1 : x = .one := by
    cases x <;> simp [example22X] at hx ⊢
  rw [hx1] at hxy
  exact hxy

/-- `Remark 2.23` (``), Part 1: The subset `A = {1, c, d}` of `Example22Lattice`. -/
def example22SetA : Set Example22Lattice :=
  {.one, .c, .d}

/-- `Remark 2.23` (``), Part 1: `A = {1, c, d}` is an `example22X`-multiplicatively
closed subset of `Example22Lattice`, yet `A` is NOT a multiplicatively closed subset of
`Example22Lattice` because `c, d ∈ A` and `c * d = 0 ∉ A`. -/
theorem isXMultiplicativelyClosed_and_not_isMultiplicativelyClosed_example22SetA :
    IsXMultiplicativelyClosed example22X example22SetA ∧
      ¬ IsMultiplicativelyClosed example22SetA := by
  constructor
  · refine ⟨⟨.one, by simp [example22SetA]⟩, ?_, ?_, ?_⟩
    · rw [compactElements_eq_univ_of_isCompactLattice]
      exact Set.subset_univ _
    · intro x ⟨_, hx⟩
      have hx1 : x = .one := by cases x <;> simp [example22X] at hx ⊢
      rw [hx1]
      simp [example22SetA]
    · intro x y ⟨_, hx⟩ hy
      have hx1 : x = .one := by cases x <;> simp [example22X] at hx ⊢
      rwa [hx1, show Example22Lattice.one * y = y by cases y <;> rfl]
  · intro hmc
    have hc : Example22Lattice.c ∈ example22SetA := by simp [example22SetA]
    have hd : Example22Lattice.d ∈ example22SetA := by simp [example22SetA]
    have hcd := hmc.2.2 hc hd
    change Example22Lattice.zero ∈ example22SetA at hcd
    simp [example22SetA] at hcd

/-!
## Remark 2.5 (``) and Remark 2.23 (``), Part 2 on `Ideal (ZMod 12)`
-/

/-- `Remark 2.5` (``): The subset `X = {(0), (6)}` of `Ideal (ZMod 12)`. -/
def zmod12X : Set (Ideal (ZMod 12)) :=
  {⊥, Ideal.span {(6 : ZMod 12)}}

/-- `Remark 2.5` (``): `Ideal (ZMod 12)` is a non-reduced $c$-lattice (`(6) ≠ ⊥` while
`(6) ^ 2 = ⊥`). -/
theorem not_isReducedLattice_ideal_zmod12 : ¬ IsReducedLattice (Ideal (ZMod 12)) := by
  intro hred
  have hnil : IsNilpotentElement (Ideal.span {(6 : ZMod 12)}) := by
    refine ⟨2, by omega, ?_⟩
    rw [Ideal.span_singleton_pow, show (6 : ZMod 12) ^ 2 = 0 by decide, Ideal.span_singleton_eq_bot]
  have hbot := hred _ hnil
  have hmem : (6 : ZMod 12) ∈ (⊥ : Ideal (ZMod 12)) := hbot ▸ Ideal.mem_span_singleton_self 6
  rw [Ideal.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- `Remark 2.5` (``): `zmod12X = {(0), (6)}` is $M$-closed in `Ideal (ZMod 12)`. -/
theorem isMClosed_zmod12X : IsMClosed zmod12X := by
  refine ⟨⟨⊥, Or.inl rfl⟩, ?_⟩
  rintro A B (rfl | rfl) (rfl | rfl)
  · simp [zmod12X]
  · simp [zmod12X]
  · simp [zmod12X]
  · left
    rw [Ideal.span_singleton_mul_span_singleton, show (6 : ZMod 12) * 6 = 0 by decide,
      Ideal.span_singleton_eq_bot]

private lemma span_two_notMem_zmod12X : Ideal.span {(2 : ZMod 12)} ∉ zmod12X := by
  rintro (hbot | hsix)
  · have h2 : (2 : ZMod 12) = 0 :=
      Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self (2 : ZMod 12))
    exact absurd h2 (by decide)
  · have h26 : (2 : ZMod 12) ∈ Ideal.span {(6 : ZMod 12)} :=
      hsix ▸ Ideal.mem_span_singleton_self (2 : ZMod 12)
    rw [Ideal.mem_span_singleton] at h26
    obtain ⟨c, hc⟩ := h26
    revert c
    decide

/-- `Remark 2.5` (``): Both `(0)` and `(6)` belong to `zmod12X`, yet neither `(0)` nor
`(6)` is a `zmod12X`-element of `Ideal (ZMod 12)` (showing the converse of Lemma 2.4 fails). -/
theorem zmod12_mem_and_not_isXElement :
    (⊥ : Ideal (ZMod 12)) ∈ zmod12X ∧
      Ideal.span {(6 : ZMod 12)} ∈ zmod12X ∧
      ¬ IsXElement zmod12X (⊥ : Ideal (ZMod 12)) ∧
      ¬ IsXElement zmod12X (Ideal.span {(6 : ZMod 12)}) := by
  refine ⟨Or.inl rfl, Or.inr rfl, ?_, ?_⟩
  · intro h0
    have hmul : Ideal.span {(2 : ZMod 12)} * Ideal.span {(6 : ZMod 12)} ≤ ⊥ := by
      rw [Ideal.span_singleton_mul_span_singleton, show (2 : ZMod 12) * 6 = 0 by decide,
        Ideal.span_singleton_zero]
    have hle := h0.le_of_mul_le hmul span_two_notMem_zmod12X
    have h6 : (6 : ZMod 12) = 0 :=
      Ideal.mem_bot.mp (hle (Ideal.mem_span_singleton_self 6))
    exact absurd h6 (by decide)
  · intro h6
    have hmul :
        Ideal.span {(2 : ZMod 12)} * Ideal.span {(3 : ZMod 12)} ≤
          Ideal.span {(6 : ZMod 12)} := by
      rw [Ideal.span_singleton_mul_span_singleton, show (2 : ZMod 12) * 3 = 6 by decide]
    have hle := h6.le_of_mul_le hmul span_two_notMem_zmod12X
    have h3 : (3 : ZMod 12) ∈ Ideal.span {(6 : ZMod 12)} :=
      hle (Ideal.mem_span_singleton_self 3)
    rw [Ideal.mem_span_singleton] at h3
    obtain ⟨c, hc⟩ := h3
    revert c
    decide

/-- `Remark 2.23` (``), Part 2: `{(1)}` is a multiplicatively closed subset of
`Ideal (ZMod 12)`, but is NOT `zmod12X`-multiplicatively closed for `zmod12X = {(0), (6)}`. -/
theorem isMultiplicativelyClosed_and_not_isXMultiplicativelyClosed_singleton_top_zmod12 :
    IsMultiplicativelyClosed ({(⊤ : Ideal (ZMod 12))} : Set (Ideal (ZMod 12))) ∧
      ¬ IsXMultiplicativelyClosed zmod12X ({(⊤ : Ideal (ZMod 12))} : Set (Ideal (ZMod 12))) := by
  constructor
  · refine ⟨⟨⊤, rfl⟩, ?_, ?_⟩
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact IsCLattice.isCompactElement_top
    · intro x y hx hy
      rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, mul_top]
      rfl
  · intro hXmc
    have h2_comp : Ideal.span {(2 : ZMod 12)} ∈ compactElements (Ideal (ZMod 12)) :=
      (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton (2 : ZMod 12))
    have htop : Ideal.span {(2 : ZMod 12)} = ⊤ :=
      Set.mem_singleton_iff.mp (hXmc.2.2.1 ⟨h2_comp, span_two_notMem_zmod12X⟩)
    have h1 : (1 : ZMod 12) ∈ Ideal.span {(2 : ZMod 12)} := htop.symm ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    revert c
    decide

/-!
## Remark 2.10 (``) on `Ideal (ZMod 15)`
-/

/-- `Remark 2.10` (``): The subset `X = {(0), (3), (5)}` of `Ideal (ZMod 15)`. -/
def zmod15X : Set (Ideal (ZMod 15)) :=
  {⊥, Ideal.span {(3 : ZMod 15)}, Ideal.span {(5 : ZMod 15)}}

private lemma span_nine_eq_span_three_zmod15 :
    Ideal.span {(9 : ZMod 15)} = Ideal.span {(3 : ZMod 15)} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨3, by decide⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨2, by decide⟩

private lemma span_twentyfive_eq_span_five_zmod15 :
    Ideal.span {(25 : ZMod 15)} = Ideal.span {(5 : ZMod 15)} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨5, by decide⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨2, by decide⟩

/-- `Remark 2.10` (``): `zmod15X = {(0), (3), (5)}` is $M$-closed in
`Ideal (ZMod 15)`. -/
theorem isMClosed_zmod15X : IsMClosed zmod15X := by
  refine ⟨⟨⊥, Or.inl rfl⟩, ?_⟩
  rintro A B (rfl | rfl | rfl) (rfl | rfl | rfl)
  · simp [zmod15X]
  · simp [zmod15X]
  · simp [zmod15X]
  · simp [zmod15X]
  · right; left
    rw [Ideal.span_singleton_mul_span_singleton, show (3 : ZMod 15) * 3 = 9 by decide,
      span_nine_eq_span_three_zmod15]
  · left
    rw [Ideal.span_singleton_mul_span_singleton, show (3 : ZMod 15) * 5 = 0 by decide,
      Ideal.span_singleton_eq_bot]
  · simp [zmod15X]
  · left
    rw [Ideal.span_singleton_mul_span_singleton, show (5 : ZMod 15) * 3 = 0 by decide,
      Ideal.span_singleton_eq_bot]
  · right; right
    rw [Ideal.span_singleton_mul_span_singleton, show (5 : ZMod 15) * 5 = 25 by decide,
      span_twentyfive_eq_span_five_zmod15]
    rfl

/-- Every element `x : ZMod 15` is associate in `ZMod 15` to `0`, `1`, `3`, or `5`. -/
private lemma zmod15_unit_or_three_or_five (x : ZMod 15) :
    x = 0 ∨ (∃ u : ZMod 15, u * x = 1) ∨
      ((∃ u : ZMod 15, u * x = 3) ∧ ∃ k : ZMod 15, 3 * k = x) ∨
      ((∃ u : ZMod 15, u * x = 5) ∧ ∃ k : ZMod 15, 5 * k = x) := by
  revert x
  decide

/-- Classification of all proper ideals of `ZMod 15`: every ideal `I ≠ ⊤` belongs to `zmod15X`. -/
private lemma eq_top_of_notMem_zmod15X {I : Ideal (ZMod 15)} (hI : I ∉ zmod15X) : I = ⊤ := by
  by_contra hne
  have h1 : (1 : ZMod 15) ∉ I := fun h => hne ((Ideal.eq_top_iff_one I).mpr h)
  by_cases h3 : (3 : ZMod 15) ∈ I
  · by_cases h5 : (5 : ZMod 15) ∈ I
    · have h1_mem : (1 : ZMod 15) ∈ I := by
        have hsub : (2 : ZMod 15) * 3 - 5 = 1 := by decide
        rw [← hsub]
        exact I.sub_mem (I.mul_mem_left 2 h3) h5
      exact h1 h1_mem
    · apply hI
      right; left
      refine le_antisymm (fun x hx => ?_) (Ideal.span_singleton_le_iff_mem I |>.mpr h3)
      rcases zmod15_unit_or_three_or_five x with
        rfl | ⟨u, hu⟩ | ⟨_, k, hk⟩ | ⟨⟨u, hu⟩, _⟩
      · exact Ideal.zero_mem _
      · exact (h1 (hu ▸ I.mul_mem_left u hx)).elim
      · exact Ideal.mem_span_singleton.mpr ⟨k, hk.symm⟩
      · exact (h5 (hu ▸ I.mul_mem_left u hx)).elim
  · by_cases h5 : (5 : ZMod 15) ∈ I
    · apply hI
      right; right
      refine le_antisymm (fun x hx => ?_) (Ideal.span_singleton_le_iff_mem I |>.mpr h5)
      rcases zmod15_unit_or_three_or_five x with
        rfl | ⟨u, hu⟩ | ⟨⟨u, hu⟩, _⟩ | ⟨_, k, hk⟩
      · exact Ideal.zero_mem _
      · exact (h1 (hu ▸ I.mul_mem_left u hx)).elim
      · exact (h3 (hu ▸ I.mul_mem_left u hx)).elim
      · exact Ideal.mem_span_singleton.mpr ⟨k, hk.symm⟩
    · apply hI
      left
      refine le_antisymm (fun x hx => ?_) bot_le
      rcases zmod15_unit_or_three_or_five x with
        rfl | ⟨u, hu⟩ | ⟨⟨u, hu⟩, _⟩ | ⟨⟨u, hu⟩, _⟩
      · exact Ideal.zero_mem _
      · exact (h1 (hu ▸ I.mul_mem_left u hx)).elim
      · exact (h3 (hu ▸ I.mul_mem_left u hx)).elim
      · exact (h5 (hu ▸ I.mul_mem_left u hx)).elim

/-- `Remark 2.10` (``): In `Ideal (ZMod 15)` with `zmod15X = {(0), (3), (5)}`, both
`(3)` and `(5)` are `zmod15X`-elements, whereas their join `(3) ⊔ (5) = ⊤` is not. -/
theorem zmod15_span_three_and_five_isXElement_and_sup_not_isXElement :
    IsXElement zmod15X (Ideal.span {(3 : ZMod 15)}) ∧
      IsXElement zmod15X (Ideal.span {(5 : ZMod 15)}) ∧
      Ideal.span {(3 : ZMod 15)} ⊔ Ideal.span {(5 : ZMod 15)} = ⊤ ∧
      ¬ IsXElement zmod15X (Ideal.span {(3 : ZMod 15)} ⊔ Ideal.span {(5 : ZMod 15)}) := by
  have h3_ne_top : Ideal.span {(3 : ZMod 15)} ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 15) ∈ Ideal.span {(3 : ZMod 15)} := htop.symm ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    revert c
    decide
  have h5_ne_top : Ideal.span {(5 : ZMod 15)} ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 15) ∈ Ideal.span {(5 : ZMod 15)} := htop.symm ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    revert c
    decide
  have hsup : Ideal.span {(3 : ZMod 15)} ⊔ Ideal.span {(5 : ZMod 15)} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : (2 : ZMod 15) * 3 - 5 = 1 := by decide
    rw [← h1]
    exact Submodule.sub_mem _
      (Ideal.mem_sup_left (Ideal.mul_mem_left _ 2 (Ideal.mem_span_singleton_self 3)))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self 5))
  refine ⟨⟨h3_ne_top, fun A B hAB hA => ?_⟩, ⟨h5_ne_top, fun A B hAB hA => ?_⟩, hsup, ?_⟩
  · rwa [eq_top_of_notMem_zmod15X hA, top_mul] at hAB
  · rwa [eq_top_of_notMem_zmod15X hA, top_mul] at hAB
  · rw [hsup]
    exact fun h => h.ne_top rfl

end Papers.arxiv_2101_06667
