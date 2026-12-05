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

public import Papers.arxiv_2108_09548.Basic

/-!
# Unsharp Conjunction, Unsharp Residuation, Divisibility, and Lattice Compatibility

This module formalizes Section 4 of Ivan Chajda and Helmut Länger, *Implication in finite posets
with pseudocomplemented sections*:

## Main declarations

- `Order.IsRelativelyResiduated` and `Order.isRelativelyResiduated_iff_equational`: relatively
  residuated lattices and their equational characterization `(i)–(iii) ↔ (i), (iv)–(vi)`.
- `Order.secConj`: unsharp conjunction `x ⊙ y := Max L(x, y)` on a partial order, together with
  `Order.rawSetConj` (`Max L(A, B)`) and the repaired downward-closed set extension
  `Order.downSetConj` (`Max (⋃ x ∈ A, ⋃ y ∈ B, conj x y)`), proving full associativity for
  arbitrary subsets in finite posets (`Order.downSetConj_secConj_assoc`).
- `Order.IsUnsharplyResiduated` and `Order.IsDivisibleUnsharplyResiduated`: repaired unsharp
  residuation and divisibility (`\label{def2}`), proving that every finite poset with
  pseudocomplemented sections is unsharply residuated and divisible (`\label{th3}`,
  `Order.SecPseudocomplPoset.isDivisibleUnsharplyResiduated`).
- `Order.secConj_eq_singleton_inf`, `Order.secImp_eq_singleton_sup_secCompl`, and
  `Order.SecPseudocomplPoset.isRelativelyResiduated_of_lattice`: compatibility with relatively
  residuated lattices when the underlying poset is a lattice.

## Source correspondence

From `main.tex` (`arXiv:2108.09548`):
- Section 4: relatively residuated lattices (`\cite{CKL}`), `x ⊙ y := Max L(x, y)`, `\label{def2}`,
  `\label{th3}`, and the lattice compatibility derivation.

## Formalization notes

See `README.md#formalization-notes` for the two Section 4 discrepancies and concrete
counterexamples on Figure 3: (1) associativity of `⊙` fails under `A ⊙ B := Max L(A, B)` (and
under elementwise union) and is repaired using `Order.downSetConj`; (2) literal condition `(ii)`
(`∃ t ∈ y ⊙ z, x ⊙ z ≤ t`) fails when `x ⊙ z` has incomparable maximal elements and is repaired
elementwise (`∀ s ∈ x ⊙ z, ∃ t ∈ y ⊙ z, s ≤ t`).
-/

@[expose] public section

namespace Papers.arxiv_2108_09548

namespace Order

section RelativelyResiduatedLattice

/-- A lattice `(L, ∨, ∧, mul, imp, ⊤)` with top element `⊤` is relatively residuated if
`(L, mul, ⊤)` is a commutative groupoid with identity `⊤`, `mul` is monotone in its first
argument, and `(x ⊔ z) * (y ⊔ z) ≤ z ↔ x ⊔ z ≤ imp y z`. -/
structure IsRelativelyResiduated (L : Type*) [Lattice L] [OrderTop L]
    (mul imp : L → L → L) : Prop where
  /-- Commutativity of `mul`. -/
  comm : ∀ x y : L, mul x y = mul y x
  /-- Right unit `x * ⊤ = x`. -/
  mul_top : ∀ x : L, mul x ⊤ = x
  /-- Monotonicity of `mul` in the first argument. -/
  mono_left : ∀ ⦃x y z : L⦄, x ≤ y → mul x z ≤ mul y z
  /-- Relative adjointness law `(x ⊔ z) * (y ⊔ z) ≤ z ↔ x ⊔ z ≤ imp y z`. -/
  rel_adj : ∀ x y z : L, mul (x ⊔ z) (y ⊔ z) ≤ z ↔ x ⊔ z ≤ imp y z

/-- Under `(i)` (`comm` and `mul_top`), conditions `(ii)` and `(iii)` of a relatively residuated
lattice are equivalent to the three identities `(iv)–(vi)`. -/
theorem isRelativelyResiduated_iff_equational {L : Type*} [Lattice L] [OrderTop L]
    (mul imp : L → L → L) (hcomm : ∀ x y : L, mul x y = mul y x)
    (hmul_top : ∀ x : L, mul x ⊤ = x) :
    IsRelativelyResiduated L mul imp ↔
      (∀ x y z : L, mul x z ≤ mul (x ⊔ y) z) ∧
      (∀ x y z : L, z ⊔ y ≤ imp x (mul (x ⊔ y) (z ⊔ y) ⊔ y)) ∧
      (∀ x y : L, mul (imp x y) (x ⊔ y) ≤ y) := by
  refine ⟨fun h ↦ ?_, fun ⟨hiv, hv, hvi⟩ ↦ ?_⟩
  · refine ⟨fun x y z ↦ h.mono_left le_sup_left, fun x y z ↦ ?_, fun x y ↦ ?_⟩
    · have hle_zy : mul (x ⊔ y) (z ⊔ y) ≤ z ⊔ y := by
        calc mul (x ⊔ y) (z ⊔ y) ≤ mul ⊤ (z ⊔ y) := h.mono_left le_top
          _ = mul (z ⊔ y) ⊤ := hcomm _ _
          _ = z ⊔ y := hmul_top _
      have hle_xy : mul (x ⊔ y) (z ⊔ y) ≤ x ⊔ y := by
        calc mul (x ⊔ y) (z ⊔ y) ≤ mul (x ⊔ y) ⊤ := by
              rw [hcomm, hcomm (x ⊔ y) ⊤]
              exact h.mono_left le_top
          _ = x ⊔ y := hmul_top _
      let c := mul (x ⊔ y) (z ⊔ y) ⊔ y
      have hc_le_zy : c ≤ z ⊔ y := sup_le hle_zy le_sup_right
      have hc_le_xy : c ≤ x ⊔ y := sup_le hle_xy le_sup_right
      have hsup1 : (z ⊔ y) ⊔ c = z ⊔ y := sup_eq_left.mpr hc_le_zy
      have hsup2 : x ⊔ c = x ⊔ y := by
        apply le_antisymm
        · exact sup_le le_sup_left hc_le_xy
        · exact sup_le le_sup_left (le_sup_right.trans le_sup_right)
      have hadj := (h.rel_adj (z ⊔ y) x c).mp (by
        rw [hsup1, hsup2, hcomm]
        exact le_sup_left)
      rwa [hsup1] at hadj
    · have hy_le_imp : y ≤ imp x y := by
        have hle : mul (y ⊔ y) (x ⊔ y) ≤ y := by
          rw [sup_idem]
          calc mul y (x ⊔ y) ≤ mul y ⊤ := by
                rw [hcomm, hcomm y ⊤]
                exact h.mono_left le_top
            _ = y := hmul_top y
        simpa only [sup_idem] using (h.rel_adj y x y).mp hle
      have hadj := (h.rel_adj (imp x y) x y).mpr (sup_le le_rfl hy_le_imp)
      exact (h.mono_left le_sup_left).trans hadj
  · have hmono : ∀ ⦃x y z : L⦄, x ≤ y → mul x z ≤ mul y z := by
      intro x y z hxy
      simpa only [sup_eq_right.mpr hxy] using hiv x y z
    refine ⟨hcomm, hmul_top, hmono, fun x y z ↦ ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩⟩
    · have h1 := hv y z x
      rw [hcomm (y ⊔ z) (x ⊔ z), sup_eq_right.mpr hle] at h1
      exact h1
    · exact (hmono hle).trans (hvi y z)

end RelativelyResiduatedLattice

section UnsharpConjunction

/-- Unsharp conjunction `x ⊙ y := Max L(x, y)` on a partial order `P`. -/
def secConj {P : Type*} [PartialOrder P] (x y : P) : Set P :=
  maxElts (lowerBounds {x, y})

/-- Definitional unfolding of `Order.secConj`. -/
theorem secConj_def {P : Type*} [PartialOrder P] (x y : P) :
    secConj x y = maxElts (lowerBounds {x, y}) := rfl

@[simp, grind =]
lemma mem_secConj_iff {P : Type*} [PartialOrder P] {x y z : P} :
    z ∈ secConj x y ↔
      z ∈ lowerBounds {x, y} ∧ ∀ ⦃w : P⦄, w ∈ lowerBounds {x, y} → z ≤ w → z = w :=
  mem_maxElts_iff

/-- Idempotence of `Order.secConj`: `x ⊙ x = {x}`. -/
@[simp, grind =]
theorem secConj_self {P : Type*} [PartialOrder P] (x : P) : secConj x x = {x} := by
  rw [secConj_def, Set.pair_eq_singleton, lowerBounds_singleton, maxElts_Iic]

/-- Commutativity of `Order.secConj`: `x ⊙ y = y ⊙ x`. -/
theorem secConj_comm {P : Type*} [PartialOrder P] (x y : P) : secConj x y = secConj y x := by
  rw [secConj_def, secConj_def, Set.pair_comm]

/-- Right identity `x ⊙ ⊤ = {x}` in a poset with top element `⊤`. -/
@[simp, grind =]
theorem secConj_top {P : Type*} [PartialOrder P] [OrderTop P] (x : P) : secConj x ⊤ = {x} := by
  rw [secConj_def, maxElts_lowerBounds_pair_of_le le_top]

/-- Subset conjunction `A ⊙_raw B := Max L(A ∪ B)` maximizing the common lower bounds. -/
def rawSetConj {P : Type*} [PartialOrder P] (A B : Set P) : Set P :=
  maxElts (lowerBounds (A ∪ B))

/-- Definitional unfolding of `Order.rawSetConj`. -/
theorem rawSetConj_def {P : Type*} [PartialOrder P] (A B : Set P) :
    rawSetConj A B = maxElts (lowerBounds (A ∪ B)) := rfl

@[simp, grind =]
lemma mem_rawSetConj_iff {P : Type*} [PartialOrder P] {A B : Set P} {z : P} :
    z ∈ rawSetConj A B ↔
      z ∈ lowerBounds (A ∪ B) ∧ ∀ ⦃w : P⦄, w ∈ lowerBounds (A ∪ B) → z ≤ w → z = w :=
  mem_maxElts_iff

/-- Downward-closed set lifting `A ⊙ B := Max (⋃ x ∈ A, ⋃ y ∈ B, conj x y)`. -/
def downSetConj {P : Type*} [PartialOrder P] (conj : P → P → Set P) (A B : Set P) : Set P :=
  maxElts (⋃ x ∈ A, ⋃ y ∈ B, conj x y)

/-- Definitional unfolding of `Order.downSetConj`. -/
theorem downSetConj_def {P : Type*} [PartialOrder P] (conj : P → P → Set P) (A B : Set P) :
    downSetConj conj A B = maxElts (⋃ x ∈ A, ⋃ y ∈ B, conj x y) := rfl

@[simp, grind =]
lemma mem_downSetConj_iff {P : Type*} [PartialOrder P] {conj : P → P → Set P}
    {A B : Set P} {z : P} :
    z ∈ downSetConj conj A B ↔
      (∃ x ∈ A, ∃ y ∈ B, z ∈ conj x y) ∧
        ∀ ⦃w : P⦄, (∃ x ∈ A, ∃ y ∈ B, w ∈ conj x y) → z ≤ w → z = w := by
  rw [downSetConj_def, mem_maxElts_iff]
  simp only [Set.mem_iUnion, exists_prop]

@[simp, grind =]
lemma downSetConj_secConj_singleton {P : Type*} [PartialOrder P] (x y : P) :
    downSetConj secConj {x} {y} = secConj x y := by
  have hU : (⋃ a ∈ ({x} : Set P), ⋃ b ∈ ({y} : Set P), secConj a b) = secConj x y := by
    ext w
    simp
  rw [downSetConj_def, hU, secConj_def, maxElts_idem]

private theorem maxElts_eq_of_subset_cofinal {P : Type*} [PartialOrder P] {S T : Set P}
    (hST : S ⊆ T) (hcov : ∀ w ∈ T, ∃ m ∈ S, w ≤ m) : maxElts S = maxElts T := by
  ext z
  simp only [mem_maxElts_iff]
  refine ⟨fun ⟨hzS, hmax⟩ ↦ ⟨hST hzS, fun w hwT hzw ↦ ?_⟩,
    fun ⟨hzT, hmax⟩ ↦ ⟨?_, fun w hwS hzw ↦ hmax (hST hwS) hzw⟩⟩
  · obtain ⟨m, hmS, hwm⟩ := hcov w hwT
    have hzm : z = m := hmax hmS (hzw.trans hwm)
    exact le_antisymm (hzm ▸ hwm) hzw |>.symm
  · obtain ⟨m, hmS, hzm⟩ := hcov z hzT
    have hzm' : z = m := hmax (hST hmS) hzm
    exact hzm' ▸ hmS

/-- Downward-closed membership characterization of `downSetConj secConj A B` in a finite
partial order: it equals `Max {w | ∃ x ∈ A, ∃ y ∈ B, w ∈ L(x, y)}`. -/
theorem downSetConj_secConj_eq_maxElts_biUnion {P : Type*} [PartialOrder P] [Finite P]
    (A B : Set P) :
    downSetConj secConj A B = maxElts (⋃ x ∈ A, ⋃ y ∈ B, lowerBounds {x, y}) := by
  refine maxElts_eq_of_subset_cofinal ?_ ?_
  · intro w hw
    simp only [Set.mem_iUnion, exists_prop] at hw ⊢
    obtain ⟨x, hx, y, hy, hwc⟩ := hw
    exact ⟨x, hx, y, hy, (mem_secConj_iff.mp hwc).1⟩
  · intro w hw
    simp only [Set.mem_iUnion, exists_prop] at hw
    obtain ⟨x, hx, y, hy, hwl⟩ := hw
    obtain ⟨m, hm, hwm⟩ := exists_le_mem_maxElts_of_finite (s := lowerBounds {x, y}) hwl
    exact ⟨m, Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx,
      Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, hm⟩⟩⟩⟩, hwm⟩

/-- General associativity of `Order.downSetConj Order.secConj` on finite posets for arbitrary
subsets `A, B, C`. -/
theorem downSetConj_secConj_assoc {P : Type*} [PartialOrder P] [Finite P] (A B C : Set P) :
    downSetConj secConj (downSetConj secConj A B) C =
      downSetConj secConj A (downSetConj secConj B C) := by
  rw [downSetConj_secConj_eq_maxElts_biUnion (downSetConj secConj A B) C,
    downSetConj_secConj_eq_maxElts_biUnion A (downSetConj secConj B C)]
  let L₃ : Set P := {w : P | ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, w ≤ a ∧ w ≤ b ∧ w ≤ c}
  have hLeft :
      maxElts (⋃ u ∈ downSetConj secConj A B, ⋃ c ∈ C, lowerBounds {u, c}) = maxElts L₃ := by
    refine maxElts_eq_of_subset_cofinal ?_ ?_
    · intro w hw
      simp only [Set.mem_iUnion, exists_prop] at hw
      obtain ⟨u, hu, c, hc, hwl⟩ := hw
      have hwu : w ≤ u := hwl (by simp)
      have hwc : w ≤ c := hwl (by simp)
      rw [downSetConj_secConj_eq_maxElts_biUnion, mem_maxElts_iff] at hu
      simp only [Set.mem_iUnion, exists_prop] at hu
      obtain ⟨⟨a, ha, b, hb, hub⟩, _⟩ := hu
      exact ⟨a, ha, b, hb, c, hc, hwu.trans (hub (by simp)), hwu.trans (hub (by simp)), hwc⟩
    · intro w ⟨a, ha, b, hb, c, hc, hwa, hwb, hwc⟩
      have hw_mem : w ∈ ⋃ x ∈ A, ⋃ y ∈ B, lowerBounds {x, y} := by
        refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha,
          Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb, ?_⟩⟩⟩⟩
        intro t ht
        rcases Set.mem_insert_iff.mp ht with rfl | ht
        · exact hwa
        · rw [Set.mem_singleton_iff.mp ht]; exact hwb
      obtain ⟨u, hu, hwu⟩ := exists_le_mem_maxElts_of_finite hw_mem
      rw [← downSetConj_secConj_eq_maxElts_biUnion] at hu
      refine ⟨w, Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu,
        Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, ?_⟩⟩⟩⟩, le_rfl⟩
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · exact hwu
      · rw [Set.mem_singleton_iff.mp ht]; exact hwc
  have hRight :
      maxElts (⋃ a ∈ A, ⋃ v ∈ downSetConj secConj B C, lowerBounds {a, v}) = maxElts L₃ := by
    refine maxElts_eq_of_subset_cofinal ?_ ?_
    · intro w hw
      simp only [Set.mem_iUnion, exists_prop] at hw
      obtain ⟨a, ha, v, hv, hwl⟩ := hw
      have hwa : w ≤ a := hwl (by simp)
      have hwv : w ≤ v := hwl (by simp)
      rw [downSetConj_secConj_eq_maxElts_biUnion, mem_maxElts_iff] at hv
      simp only [Set.mem_iUnion, exists_prop] at hv
      obtain ⟨⟨b, hb, c, hc, hvb⟩, _⟩ := hv
      exact ⟨a, ha, b, hb, c, hc, hwa, hwv.trans (hvb (by simp)), hwv.trans (hvb (by simp))⟩
    · intro w ⟨a, ha, b, hb, c, hc, hwa, hwb, hwc⟩
      have hw_mem : w ∈ ⋃ y ∈ B, ⋃ z ∈ C, lowerBounds {y, z} := by
        refine Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hb,
          Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨hc, ?_⟩⟩⟩⟩
        intro t ht
        rcases Set.mem_insert_iff.mp ht with rfl | ht
        · exact hwb
        · rw [Set.mem_singleton_iff.mp ht]; exact hwc
      obtain ⟨v, hv, hwv⟩ := exists_le_mem_maxElts_of_finite hw_mem
      rw [← downSetConj_secConj_eq_maxElts_biUnion] at hv
      refine ⟨w, Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha,
        Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hv, ?_⟩⟩⟩⟩, le_rfl⟩
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · exact hwa
      · rw [Set.mem_singleton_iff.mp ht]; exact hwv
  exact hLeft.trans hRight.symm

end UnsharpConjunction

section UnsharpResiduation

/-- An unsharply residuated poset `(P, ≤, ⊙, →, 1)` (with downward-closed set extension
`Order.downSetConj` for associativity and elementwise monotonicity). -/
structure IsUnsharplyResiduated (P : Type*) [PartialOrder P] [OrderTop P]
    (conj imp : P → P → Set P) : Prop where
  /-- Commutativity of `⊙`. -/
  comm : ∀ x y : P, conj x y = conj y x
  /-- Associativity of `⊙` under the downward-closed set extension `Order.downSetConj`. -/
  assoc : ∀ x y z : P, downSetConj conj (conj x y) {z} = downSetConj conj {x} (conj y z)
  /-- Right identity `x ⊙ ⊤ = {x}`. -/
  conj_top : ∀ x : P, conj x ⊤ = {x}
  /-- Elementwise monotonicity: `x ≤ y` implies every `s ∈ x ⊙ z` lies below some `t ∈ y ⊙ z`. -/
  mono_left : ∀ ⦃x y z : P⦄, x ≤ y → ∀ s ∈ conj x z, ∃ t ∈ conj y z, s ≤ t
  /-- Unsharp adjointness: `z ∈ x ⊙ y ↔ z ≤ x ∧ z ≤ y ∧ x ≤ (y → z)`. -/
  unsharp_adj : ∀ x y z : P, z ∈ conj x y ↔ z ≤ x ∧ z ≤ y ∧ ∀ w ∈ imp y z, x ≤ w

/-- A divisible unsharply residuated poset satisfies `x → y` is a singleton and
`(x ⊙ (x → y)) ∩ [y, ⊤] = {y}` whenever `y ≤ x`. -/
structure IsDivisibleUnsharplyResiduated (P : Type*) [PartialOrder P] [OrderTop P]
    (conj imp : P → P → Set P) : Prop extends IsUnsharplyResiduated P conj imp where
  /-- Whenever `y ≤ x`, `x → y` is a singleton. -/
  imp_singleton_of_le : ∀ ⦃x y : P⦄, y ≤ x → ∃ w : P, imp x y = {w}
  /-- Divisibility law `(x ⊙ (x → y)) ∩ [y, ⊤] = {y}` for `y ≤ x`. -/
  divisible : ∀ ⦃x y : P⦄, y ≤ x → downSetConj conj {x} (imp x y) ∩ Set.Ici y = {y}

/-- Elementwise monotonicity for `secConj` in a finite partial order (`x ≤ y` implies every
`s ∈ x ⊙ z` lies below some `t ∈ y ⊙ z`). -/
theorem secConj_mono_left {P : Type*} [PartialOrder P] [Finite P] {x y z : P} (hxy : x ≤ y) :
    ∀ s ∈ secConj x z, ∃ t ∈ secConj y z, s ≤ t := by
  intro s hs
  have hsl : s ∈ lowerBounds {y, z} := by
    have hs' := (mem_secConj_iff.mp hs).1
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact (hs' (by simp)).trans hxy
    · rw [Set.mem_singleton_iff.mp hw]
      exact hs' (by simp)
  exact exists_le_mem_maxElts_of_finite hsl

/-- Unsharp adjointness in a poset with pseudocomplemented sections:
`z ∈ x ⊙ y ↔ z ≤ x ∧ z ≤ y ∧ ∀ w ∈ (y → z), x ≤ w`. -/
theorem mem_secConj_iff_unsharpAdj {P : Type*} [PartialOrder P] [OrderTop P]
    [SecPseudocomplPoset P] (x y z : P) :
    z ∈ secConj x y ↔ z ≤ x ∧ z ≤ y ∧ ∀ w ∈ secImp y z, x ≤ w := by
  refine ⟨fun hz ↦ ?_, fun ⟨hzx, hzy, hx⟩ ↦ ?_⟩
  · have hzl := (mem_secConj_iff.mp hz).1
    have hzx : z ≤ x := hzl (by simp)
    have hzy : z ≤ y := hzl (by simp)
    refine ⟨hzx, hzy, fun w hw ↦ ?_⟩
    rw [secImp_eq_of_le hzy, Set.mem_singleton_iff] at hw
    subst hw
    refine (le_secCompl_iff hzy hzx).mpr ?_
    ext u
    refine ⟨fun ⟨hu, hzu⟩ ↦ ?_, fun hu ↦ ?_⟩
    · have huy : u ≤ y := hu (by simp)
      have hux : u ≤ x := hu (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hul : u ∈ lowerBounds {x, y} := by
        intro v hv
        rcases Set.mem_insert_iff.mp hv with rfl | hv
        · exact hux
        · rw [Set.mem_singleton_iff.mp hv]; exact huy
      exact Set.mem_singleton_iff.mpr ((mem_secConj_iff.mp hz).2 hul hzu).symm
    · rw [Set.mem_singleton_iff.mp hu]
      exact ⟨fun v hv ↦ by
        rcases Set.mem_insert_iff.mp hv with rfl | hv
        · exact hzy
        · rw [Set.mem_singleton_iff.mp hv]; exact hzx, le_rfl⟩
  · have hzl : z ∈ lowerBounds {x, y} := fun v hv ↦ by
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact hzx
      · rw [Set.mem_singleton_iff.mp hv]; exact hzy
    refine mem_secConj_iff.mpr ⟨hzl, fun w hwl hzw ↦ ?_⟩
    have hwx : w ≤ x := hwl (by simp)
    have hwy : w ≤ y := hwl (by simp)
    have hx_le : x ≤ secCompl y z hzy := hx (secCompl y z hzy) (by rw [secImp_eq_of_le hzy]; rfl)
    have hw_mem : w ∈ lowerBounds {y, secCompl y z hzy} ∩ Set.Ici z := by
      refine ⟨fun v hv ↦ ?_, hzw⟩
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact hwy
      · rw [Set.mem_singleton_iff.mp hv]; exact hwx.trans hx_le
    rw [lowerBounds_pair_secCompl_inter_Ici y z hzy] at hw_mem
    exact (Set.mem_singleton_iff.mp hw_mem).symm

/-- Divisibility identity `(x ⊙ (x → y)) ∩ [y, ⊤] = {y}` for `y ≤ x` in a poset with
pseudocomplemented sections. -/
theorem downSetConj_secConj_secImp_inter_Ici {P : Type*} [PartialOrder P] [OrderTop P]
    [SecPseudocomplPoset P] {x y : P} (hyx : y ≤ x) :
    downSetConj secConj {x} (secImp x y) ∩ Set.Ici y = {y} := by
  rw [secImp_eq_of_le hyx, downSetConj_secConj_singleton]
  ext z
  refine ⟨fun ⟨hz, hyz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · have hzl := (mem_secConj_iff.mp hz).1
    have hmem : z ∈ lowerBounds {x, secCompl x y hyx} ∩ Set.Ici y := ⟨hzl, hyz⟩
    rw [lowerBounds_pair_secCompl_inter_Ici x y hyx] at hmem
    exact hmem
  · rw [Set.mem_singleton_iff.mp hz]
    refine ⟨mem_secConj_iff.mpr ⟨?_, fun w hwl hyw ↦ ?_⟩, le_rfl⟩
    · intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact hyx
      · rw [Set.mem_singleton_iff.mp hv]; exact le_secCompl x y hyx
    · have hw_mem : w ∈ lowerBounds {x, secCompl x y hyx} ∩ Set.Ici y := ⟨hwl, hyw⟩
      rw [lowerBounds_pair_secCompl_inter_Ici x y hyx] at hw_mem
      exact (Set.mem_singleton_iff.mp hw_mem).symm

/-- Every finite poset with pseudocomplemented sections, equipped with `x ⊙ y := Max L(x, y)`
and `x → y := (Min U(x, y))^y`, is a divisible unsharply residuated poset. -/
theorem SecPseudocomplPoset.isDivisibleUnsharplyResiduated (P : Type*) [PartialOrder P]
    [OrderTop P] [SecPseudocomplPoset P] [Finite P] :
    IsDivisibleUnsharplyResiduated P secConj secImp where
  comm := secConj_comm
  assoc x y z := by
    have ha := downSetConj_secConj_assoc {x} {y} {z}
    simpa only [downSetConj_secConj_singleton] using ha
  conj_top := secConj_top
  mono_left _ _ _ hxy := secConj_mono_left hxy
  unsharp_adj := mem_secConj_iff_unsharpAdj
  imp_singleton_of_le _ _ hyx := ⟨secCompl _ _ hyx, secImp_eq_of_le hyx⟩
  divisible _ _ hyx := downSetConj_secConj_secImp_inter_Ici hyx

end UnsharpResiduation

section LatticeCompatibility

/-- In any lattice `L`, `x ⊙ y = {x ⊓ y}`. -/
theorem secConj_eq_singleton_inf {L : Type*} [Lattice L] (x y : L) :
    secConj x y = {x ⊓ y} := by
  rw [secConj_def]
  exact isGLB_maxElts_lowerBounds_eq isGLB_pair

/-- In a lattice with pseudocomplemented sections, `x → y = {(x ⊔ y)^y}`. -/
theorem secImp_eq_singleton_sup_secCompl {L : Type*} [Lattice L] [OrderTop L]
    [SecPseudocomplPoset L] (x y : L) :
    secImp x y = {secCompl (x ⊔ y) y le_sup_right} :=
  secImp_eq_of_isLUB isLUB_pair

/-- Compatibility of unsharp adjointness with relative adjointness when the poset is a lattice:
`(∀ s ∈ (x ⊔ z) ⊙ (y ⊔ z), s ≤ z) ↔ ∀ w ∈ (y → z), x ⊔ z ≤ w`. -/
theorem secConj_sup_le_iff_le_secImp {L : Type*} [Lattice L] [OrderTop L]
    [SecPseudocomplPoset L] (x y z : L) :
    (∀ s ∈ secConj (x ⊔ z) (y ⊔ z), s ≤ z) ↔ ∀ w ∈ secImp y z, x ⊔ z ≤ w := by
  rw [secConj_eq_singleton_inf, (secImp_sup_eq_of_isLUB (isLUB_pair (a := y) (b := z))).symm]
  have h1 : (∀ s ∈ ({(x ⊔ z) ⊓ (y ⊔ z)} : Set L), s ≤ z) ↔ (x ⊔ z) ⊓ (y ⊔ z) ≤ z := by
    simp
  rw [h1]
  refine ⟨fun hle w hw ↦ ?_, fun hle ↦ ?_⟩
  · have hz_mem : z ∈ secConj (x ⊔ z) (y ⊔ z) := by
      rw [secConj_eq_singleton_inf, Set.mem_singleton_iff]
      exact le_antisymm (le_inf le_sup_right le_sup_right) hle
    exact ((mem_secConj_iff_unsharpAdj (x ⊔ z) (y ⊔ z) z).mp hz_mem).2.2 w hw
  · have hz_mem : z ∈ secConj (x ⊔ z) (y ⊔ z) :=
      (mem_secConj_iff_unsharpAdj (x ⊔ z) (y ⊔ z) z).mpr ⟨le_sup_right, le_sup_right, hle⟩
    rw [secConj_eq_singleton_inf, Set.mem_singleton_iff] at hz_mem
    exact hz_mem.symm.le

/-- Any lattice with pseudocomplemented sections (equipped with `x * y := x ⊓ y` and
`x → y := (x ⊔ y)^y`) is a relatively residuated lattice in the sense of Chajda–Kühr–Länger. -/
theorem SecPseudocomplPoset.isRelativelyResiduated_of_lattice (L : Type*) [Lattice L]
    [OrderTop L] [SecPseudocomplPoset L] :
    IsRelativelyResiduated L (· ⊓ ·) (fun x y ↦ secCompl (x ⊔ y) y le_sup_right) where
  comm := inf_comm
  mul_top := inf_top_eq
  mono_left _ _ z hxy := inf_le_inf_right z hxy
  rel_adj x y z := by
    have h := secConj_sup_le_iff_le_secImp x y z
    rw [secConj_eq_singleton_inf, secImp_eq_singleton_sup_secCompl] at h
    simpa only [Set.mem_singleton_iff, forall_eq] using h

end LatticeCompatibility

end Order

end Papers.arxiv_2108_09548
