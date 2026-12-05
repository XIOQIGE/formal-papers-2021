module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Bravo, Florencia Cubría, Marcelo
   Fiori, Vilmar Trevisan, "Characterization of digraphs with three complementarity
   eigenvalues", arXiv:2112.04097 (v2), https://arxiv.org/abs/2112.04097, DOI:
   https://doi.org/10.1007/s10801-023-01218-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import Papers.arxiv_2112_04097.InftyDigraph
public import Papers.arxiv_2112_04097.ThetaDigraph
public import Papers.arxiv_2112_04097.ThetaSpectrum

/-!
# Definitions of Modified Families (`Type 1`–`Type 5`) and Isomorphism Classes

Canonical definitions, `@[simp]` adjacency characterizations, and isomorphism-invariant predicates
for the modified strongly connected digraph families of Sections 3.2, 3.3, and 4 of Diego Bravo,
Florencia Cubría, Marcelo Fiori, and Vilmar Trevisan, *Characterization of digraphs with three
complementarity eigenvalues* (`arXiv:2112.04097v2`):

- `type1Digraph r s`, `type2Digraph r s`, `IsType1Digraph`, `IsType2Digraph`, `IsInInftyFamily`
  (Sections 3.2 and 4).
- `type3Digraph n i j`, `type4Digraph n x y`, `type5Digraph n i j`, `IsType3Digraph`,
  `IsType4Digraph`, `IsStrictType4Digraph`, `IsType5Digraph`, `IsInThetaFamily`,
  `IsInStrictThetaFamily`, `IsInSevenFamilies` (Sections 3.3 and 4).

Note: `IsValidType4Chords` / `IsType4Digraph` relax the strict bound `1 < y_1` of Section 3.3 to
`1 ≤ y_1`, while `IsStrictType4Digraph` / `IsInStrictThetaFamily` preserve the literal strict
predicate for comparison (see `README.md#formalization-notes`).

## Main declarations

- `Papers.arxiv_2112_04097.type1Digraph`, `Papers.arxiv_2112_04097.type2Digraph`,
  `Papers.arxiv_2112_04097.IsType1Digraph`, `Papers.arxiv_2112_04097.IsType2Digraph`,
  `Papers.arxiv_2112_04097.IsInInftyFamily`
- `Papers.arxiv_2112_04097.type3Digraph`, `Papers.arxiv_2112_04097.type4Digraph`,
  `Papers.arxiv_2112_04097.type5Digraph`, `Papers.arxiv_2112_04097.IsValidType4Chords`,
  `Papers.arxiv_2112_04097.IsType3Digraph`, `Papers.arxiv_2112_04097.IsType4Digraph`,
  `Papers.arxiv_2112_04097.IsStrictType4Digraph`, `Papers.arxiv_2112_04097.IsType5Digraph`,
  `Papers.arxiv_2112_04097.IsInThetaFamily`, `Papers.arxiv_2112_04097.IsInStrictThetaFamily`,
  `Papers.arxiv_2112_04097.IsInSevenFamilies`

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Sections 3.2–3.3 and Section 4).
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Function

section InftyFamilyDefs

variable {V W : Type*}

/-- **Type 1 digraph** `D_1(r, s) = ∞(r, s) ∪ {(r, 2')}` on `Fin (r + s - 1)`: obtained from
`inftyDigraph r s` (`2 ≤ r`, `2 ≤ s`) by adding the arc from the last vertex `r - 1` of `\vec{C}_r`
to the second vertex `r` (`2'`) of `\vec{C}_s`. -/
def type1Digraph (r s : ℕ) : Digraph (Fin (r + s - 1)) where
  Adj u v := (inftyDigraph r s).Adj u v ∨ (2 ≤ r ∧ 2 ≤ s ∧ u.val = r - 1 ∧ v.val = r)

lemma type1Digraph_def (r s : ℕ) :
    type1Digraph r s =
      ⟨fun u v ↦ (inftyDigraph r s).Adj u v ∨ (2 ≤ r ∧ 2 ≤ s ∧ u.val = r - 1 ∧ v.val = r)⟩ := by
  rfl

@[simp, grind =] theorem type1Digraph_adj (r s : ℕ) (u v : Fin (r + s - 1)) :
    (type1Digraph r s).Adj u v ↔
      (inftyDigraph r s).Adj u v ∨ (2 ≤ r ∧ 2 ≤ s ∧ u.val = r - 1 ∧ v.val = r) := by rfl

/-- `IsType1Digraph D` holds when `D` is isomorphic to `type1Digraph r s` for some `2 ≤ r` and
`2 ≤ s`. -/
def IsType1Digraph (D : Digraph V) : Prop :=
  ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ Nonempty (D.Iso (type1Digraph r s))

lemma isType1Digraph_def (D : Digraph V) :
    IsType1Digraph D =
      ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ Nonempty (D.Iso (type1Digraph r s)) := by rfl

@[simp, grind =] theorem isType1Digraph_iff {D : Digraph V} :
    IsType1Digraph D ↔
      ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ Nonempty (D.Iso (type1Digraph r s)) := by rfl

/-- `IsType1Digraph` is invariant under digraph isomorphism. -/
theorem Iso_isType1Digraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsType1Digraph D ↔ IsType1Digraph E := by
  constructor <;> rintro ⟨r, s, hr, hs, ⟨ψ⟩⟩
  · exact ⟨r, s, hr, hs, ⟨φ.symm.trans ψ⟩⟩
  · exact ⟨r, s, hr, hs, ⟨φ.trans ψ⟩⟩

/-- **Type 2 digraph** `D_2(r, s) = ∞(r, s) ∪ {(r, 2'), (s', 2)}` on `Fin (r + s - 1)`: obtained
from `inftyDigraph r s` (`2 ≤ r`, `2 ≤ s`) by adding both `(r - 1, r)` and `(r + s - 2, 1)`. -/
def type2Digraph (r s : ℕ) : Digraph (Fin (r + s - 1)) where
  Adj u v :=
    (inftyDigraph r s).Adj u v ∨
      (2 ≤ r ∧ 2 ≤ s ∧ ((u.val = r - 1 ∧ v.val = r) ∨ (u.val = r + s - 2 ∧ v.val = 1)))

lemma type2Digraph_def (r s : ℕ) :
    type2Digraph r s =
      ⟨fun u v ↦
        (inftyDigraph r s).Adj u v ∨
          (2 ≤ r ∧ 2 ≤ s ∧
            ((u.val = r - 1 ∧ v.val = r) ∨ (u.val = r + s - 2 ∧ v.val = 1)))⟩ := by rfl

@[simp, grind =] theorem type2Digraph_adj (r s : ℕ) (u v : Fin (r + s - 1)) :
    (type2Digraph r s).Adj u v ↔
      (inftyDigraph r s).Adj u v ∨
        (2 ≤ r ∧ 2 ≤ s ∧
          ((u.val = r - 1 ∧ v.val = r) ∨ (u.val = r + s - 2 ∧ v.val = 1))) := by rfl

/-- `IsType2Digraph D` holds when `D` is isomorphic to `type2Digraph r s` for some `2 ≤ r` and
`2 ≤ s`. -/
def IsType2Digraph (D : Digraph V) : Prop :=
  ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ Nonempty (D.Iso (type2Digraph r s))

lemma isType2Digraph_def (D : Digraph V) :
    IsType2Digraph D =
      ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ Nonempty (D.Iso (type2Digraph r s)) := by rfl

@[simp, grind =] theorem isType2Digraph_iff {D : Digraph V} :
    IsType2Digraph D ↔
      ∃ r s : ℕ, 2 ≤ r ∧ 2 ≤ s ∧ Nonempty (D.Iso (type2Digraph r s)) := by rfl

/-- `IsType2Digraph` is invariant under digraph isomorphism. -/
theorem Iso_isType2Digraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsType2Digraph D ↔ IsType2Digraph E := by
  constructor <;> rintro ⟨r, s, hr, hs, ⟨ψ⟩⟩
  · exact ⟨r, s, hr, hs, ⟨φ.symm.trans ψ⟩⟩
  · exact ⟨r, s, hr, hs, ⟨φ.trans ψ⟩⟩

/-- Membership in the `∞`-Family: `D` is an `∞`-digraph, a Type 1 digraph, or a Type 2 digraph. -/
def IsInInftyFamily (D : Digraph V) : Prop :=
  IsInftyDigraph D ∨ IsType1Digraph D ∨ IsType2Digraph D

lemma isInInftyFamily_def (D : Digraph V) :
    IsInInftyFamily D = (IsInftyDigraph D ∨ IsType1Digraph D ∨ IsType2Digraph D) := by rfl

@[simp, grind =] theorem isInInftyFamily_iff {D : Digraph V} :
    IsInInftyFamily D ↔ IsInftyDigraph D ∨ IsType1Digraph D ∨ IsType2Digraph D := by rfl

/-- `IsInInftyFamily` is invariant under digraph isomorphism. -/
theorem Iso_isInInftyFamily_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsInInftyFamily D ↔ IsInInftyFamily E := by
  simp only [isInInftyFamily_iff, Iso_isInftyDigraph_iff φ, Iso_isType1Digraph_iff φ,
    Iso_isType2Digraph_iff φ]

end InftyFamilyDefs

section ThetaFamilyDefs

variable {V W : Type*}

/-- **Type 3 digraph** `D_3 = \vec{C}_n ∪ {(1, i), (i - 1, j)}` (`2 < i < j ≤ n`) represented
0-indexed on `Fin n` as `directedCycle n` together with `(0, i - 1)` and `(i - 2, j - 1)`. -/
def type3Digraph (n i j : ℕ) : Digraph (Fin n) where
  Adj u v :=
    (directedCycle n).Adj u v ∨
      (2 < i ∧ i < j ∧ j ≤ n ∧
        ((u.val = 0 ∧ v.val = i - 1) ∨ (u.val = i - 2 ∧ v.val = j - 1)))

lemma type3Digraph_def (n i j : ℕ) :
    type3Digraph n i j =
      ⟨fun u v ↦
        (directedCycle n).Adj u v ∨
          (2 < i ∧ i < j ∧ j ≤ n ∧
            ((u.val = 0 ∧ v.val = i - 1) ∨ (u.val = i - 2 ∧ v.val = j - 1)))⟩ := by rfl

@[simp, grind =] theorem type3Digraph_adj (n i j : ℕ) (u v : Fin n) :
    (type3Digraph n i j).Adj u v ↔
      (directedCycle n).Adj u v ∨
        (2 < i ∧ i < j ∧ j ≤ n ∧
          ((u.val = 0 ∧ v.val = i - 1) ∨ (u.val = i - 2 ∧ v.val = j - 1))) := by rfl

/-- `IsType3Digraph D` holds when `D` is isomorphic to `type3Digraph n i j` for some
`2 < i < j ≤ n`. -/
def IsType3Digraph (D : Digraph V) : Prop :=
  ∃ n i j : ℕ, 2 < i ∧ i < j ∧ j ≤ n ∧ Nonempty (D.Iso (type3Digraph n i j))

lemma isType3Digraph_def (D : Digraph V) :
    IsType3Digraph D =
      ∃ n i j : ℕ, 2 < i ∧ i < j ∧ j ≤ n ∧ Nonempty (D.Iso (type3Digraph n i j)) := by rfl

@[simp, grind =] theorem isType3Digraph_iff {D : Digraph V} :
    IsType3Digraph D ↔
      ∃ n i j : ℕ, 2 < i ∧ i < j ∧ j ≤ n ∧ Nonempty (D.Iso (type3Digraph n i j)) := by rfl

/-- `IsType3Digraph` is invariant under digraph isomorphism. -/
theorem Iso_isType3Digraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsType3Digraph D ↔ IsType3Digraph E := by
  constructor <;> rintro ⟨n, i, j, hi, hij, hjn, ⟨ψ⟩⟩
  · exact ⟨n, i, j, hi, hij, hjn, ⟨φ.symm.trans ψ⟩⟩
  · exact ⟨n, i, j, hi, hij, hjn, ⟨φ.trans ψ⟩⟩

/-- **Type 4 digraph** `D_4 = \vec{C}_n ∪ {(x_0, y_0), ..., (x_{k-1}, y_{k-1})}` on `Fin n` for
backward chords `(x r, y r)`. -/
def type4Digraph (n : ℕ) {k : ℕ} (x y : Fin k → Fin n) : Digraph (Fin n) where
  Adj u v := (directedCycle n).Adj u v ∨ ∃ r : Fin k, u = x r ∧ v = y r

lemma type4Digraph_def (n : ℕ) {k : ℕ} (x y : Fin k → Fin n) :
    type4Digraph n x y =
      ⟨fun u v ↦ (directedCycle n).Adj u v ∨ ∃ r : Fin k, u = x r ∧ v = y r⟩ := by rfl

@[simp, grind =] theorem type4Digraph_adj (n : ℕ) {k : ℕ} (x y : Fin k → Fin n) (u v : Fin n) :
    (type4Digraph n x y).Adj u v ↔
      (directedCycle n).Adj u v ∨ ∃ r : Fin k, u = x r ∧ v = y r := by rfl

/-- Validity condition on the `k ≥ 2` backward chords `(x r, y r)` of a Type 4 digraph on `Fin n`:
`y_0 < x_0 < y_1 < x_1 < ... < y_{k-1} < x_{k-1}` (corresponding 1-indexed to
`1 ≤ y_1 < x_1 < y_2 < x_2 < ... < y_k < x_k ≤ n`). -/
def IsValidType4Chords {n k : ℕ} (x y : Fin k → Fin n) : Prop :=
  2 ≤ k ∧ (∀ r : Fin k, y r < x r) ∧ ∀ ⦃r₁ r₂ : Fin k⦄, r₁ < r₂ → x r₁ < y r₂

lemma isValidType4Chords_def {n k : ℕ} (x y : Fin k → Fin n) :
    IsValidType4Chords x y =
      (2 ≤ k ∧ (∀ r : Fin k, y r < x r) ∧ ∀ ⦃r₁ r₂ : Fin k⦄, r₁ < r₂ → x r₁ < y r₂) := by rfl

@[simp, grind =] theorem isValidType4Chords_iff {n k : ℕ} {x y : Fin k → Fin n} :
    IsValidType4Chords x y ↔
      2 ≤ k ∧ (∀ r : Fin k, y r < x r) ∧ ∀ ⦃r₁ r₂ : Fin k⦄, r₁ < r₂ → x r₁ < y r₂ := by rfl

/-- Equivalence between `IsValidType4Chords` and consecutive-index inequalities
`x_i < y_{i+1}` (`0 ≤ i < k - 1`). -/
theorem isValidType4Chords_iff_succ {n k : ℕ} {x y : Fin k → Fin n} :
    IsValidType4Chords x y ↔
      2 ≤ k ∧ (∀ r : Fin k, y r < x r) ∧
        ∀ (i : ℕ) (hi : i + 1 < k), x ⟨i, by omega⟩ < y ⟨i + 1, hi⟩ := by
  rw [isValidType4Chords_iff]
  refine ⟨fun ⟨hk, hyx, hsep⟩ ↦ ⟨hk, hyx, fun i hi ↦ hsep (Fin.mk_lt_mk.mpr (by omega))⟩,
    fun ⟨hk, hyx, hsucc⟩ ↦ ⟨hk, hyx, fun r₁ r₂ hlt ↦ ?_⟩⟩
  have haux : ∀ d : ℕ, ∀ (a b : Fin k), a.val + d + 1 = b.val → x a < y b := by
    intro d
    induction d with
    | zero =>
      intro a b hab
      have hb_eq : b = ⟨a.val + 1, by have := b.isLt; omega⟩ := Fin.ext (by dsimp; omega)
      rw [hb_eq]
      exact hsucc a.val (by have := b.isLt; omega)
    | succ d ih =>
      intro a b hab
      let mid : Fin k := ⟨a.val + 1, by have := b.isLt; omega⟩
      have h1 : x a < y mid := hsucc a.val (by have := b.isLt; omega)
      have h2 : y mid < x mid := hyx mid
      have h3 : x mid < y b := ih mid b (by dsimp [mid]; omega)
      exact (h1.trans h2).trans h3
  exact haux (r₂.val - r₁.val - 1) r₁ r₂ (by have := Fin.lt_def.mp hlt; omega)

/-- `IsType4Digraph D` holds when `D` is isomorphic to `type4Digraph n x y` for valid `k ≥ 2`
disjoint backward chords (`1 ≤ y_1 < x_1 < ... < y_k < x_k ≤ n` in 1-based indexing). -/
def IsType4Digraph (D : Digraph V) : Prop :=
  ∃ (n k : ℕ) (x y : Fin k → Fin n),
    IsValidType4Chords x y ∧ Nonempty (D.Iso (type4Digraph n x y))

lemma isType4Digraph_def (D : Digraph V) :
    IsType4Digraph D =
      ∃ (n k : ℕ) (x y : Fin k → Fin n),
        IsValidType4Chords x y ∧ Nonempty (D.Iso (type4Digraph n x y)) := by rfl

@[simp, grind =] theorem isType4Digraph_iff {D : Digraph V} :
    IsType4Digraph D ↔
      ∃ (n k : ℕ) (x y : Fin k → Fin n),
        IsValidType4Chords x y ∧ Nonempty (D.Iso (type4Digraph n x y)) := by rfl

/-- `IsType4Digraph` is invariant under digraph isomorphism. -/
theorem Iso_isType4Digraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsType4Digraph D ↔ IsType4Digraph E := by
  constructor <;> rintro ⟨n, k, x, y, hv, ⟨ψ⟩⟩
  · exact ⟨n, k, x, y, hv, ⟨φ.symm.trans ψ⟩⟩
  · exact ⟨n, k, x, y, hv, ⟨φ.trans ψ⟩⟩

/-- Literal strict-bound variant `1 < y_i` (`0 < (y r).val` in `Fin n`) from Section 3.3, line 354.
-/
def IsStrictType4Digraph (D : Digraph V) : Prop :=
  ∃ (n k : ℕ) (x y : Fin k → Fin n),
    IsValidType4Chords x y ∧ (∀ r : Fin k, 0 < (y r).val) ∧
      Nonempty (D.Iso (type4Digraph n x y))

lemma isStrictType4Digraph_def (D : Digraph V) :
    IsStrictType4Digraph D =
      ∃ (n k : ℕ) (x y : Fin k → Fin n),
        IsValidType4Chords x y ∧ (∀ r : Fin k, 0 < (y r).val) ∧
          Nonempty (D.Iso (type4Digraph n x y)) := by rfl

@[simp, grind =] theorem isStrictType4Digraph_iff {D : Digraph V} :
    IsStrictType4Digraph D ↔
      ∃ (n k : ℕ) (x y : Fin k → Fin n),
        IsValidType4Chords x y ∧ (∀ r : Fin k, 0 < (y r).val) ∧
          Nonempty (D.Iso (type4Digraph n x y)) := by rfl

/-- Every `IsStrictType4Digraph` is in particular an `IsType4Digraph`. -/
theorem IsStrictType4Digraph.isType4Digraph {D : Digraph V} (hD : IsStrictType4Digraph D) :
    IsType4Digraph D := by
  obtain ⟨n, k, x, y, hv, _, hiso⟩ := hD
  exact ⟨n, k, x, y, hv, hiso⟩

/-- **Type 5 digraph** `D_5 = \vec{C}_n ∪ {(1, i), (i - 1, j), (j - 1, 2)}`
(`3 < i < i + 1 < j ≤ n`) represented 0-indexed on `Fin n` as `directedCycle n` together with
`(0, i - 1)`, `(i - 2, j - 1)`, and `(j - 2, 1)`. -/
def type5Digraph (n i j : ℕ) : Digraph (Fin n) where
  Adj u v :=
    (directedCycle n).Adj u v ∨
      (3 < i ∧ i + 1 < j ∧ j ≤ n ∧
        ((u.val = 0 ∧ v.val = i - 1) ∨
          (u.val = i - 2 ∧ v.val = j - 1) ∨
          (u.val = j - 2 ∧ v.val = 1)))

lemma type5Digraph_def (n i j : ℕ) :
    type5Digraph n i j =
      ⟨fun u v ↦
        (directedCycle n).Adj u v ∨
          (3 < i ∧ i + 1 < j ∧ j ≤ n ∧
            ((u.val = 0 ∧ v.val = i - 1) ∨
              (u.val = i - 2 ∧ v.val = j - 1) ∨
              (u.val = j - 2 ∧ v.val = 1)))⟩ := by rfl

@[simp, grind =] theorem type5Digraph_adj (n i j : ℕ) (u v : Fin n) :
    (type5Digraph n i j).Adj u v ↔
      (directedCycle n).Adj u v ∨
        (3 < i ∧ i + 1 < j ∧ j ≤ n ∧
          ((u.val = 0 ∧ v.val = i - 1) ∨
            (u.val = i - 2 ∧ v.val = j - 1) ∨
            (u.val = j - 2 ∧ v.val = 1))) := by rfl

/-- `IsType5Digraph D` holds when `D` is isomorphic to `type5Digraph n i j` for some
`3 < i < i + 1 < j ≤ n`. -/
def IsType5Digraph (D : Digraph V) : Prop :=
  ∃ n i j : ℕ, 3 < i ∧ i + 1 < j ∧ j ≤ n ∧ Nonempty (D.Iso (type5Digraph n i j))

lemma isType5Digraph_def (D : Digraph V) :
    IsType5Digraph D =
      ∃ n i j : ℕ, 3 < i ∧ i + 1 < j ∧ j ≤ n ∧ Nonempty (D.Iso (type5Digraph n i j)) := by rfl

@[simp, grind =] theorem isType5Digraph_iff {D : Digraph V} :
    IsType5Digraph D ↔
      ∃ n i j : ℕ, 3 < i ∧ i + 1 < j ∧ j ≤ n ∧ Nonempty (D.Iso (type5Digraph n i j)) := by rfl

/-- `IsType5Digraph` is invariant under digraph isomorphism. -/
theorem Iso_isType5Digraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsType5Digraph D ↔ IsType5Digraph E := by
  constructor <;> rintro ⟨n, i, j, hi, hij, hjn, ⟨ψ⟩⟩
  · exact ⟨n, i, j, hi, hij, hjn, ⟨φ.symm.trans ψ⟩⟩
  · exact ⟨n, i, j, hi, hij, hjn, ⟨φ.trans ψ⟩⟩

/-- Membership in the `θ`-Family: `D` is a `θ`-digraph, Type 3, Type 4, or Type 5 digraph. -/
def IsInThetaFamily (D : Digraph V) : Prop :=
  IsThetaDigraph D ∨ IsType3Digraph D ∨ IsType4Digraph D ∨ IsType5Digraph D

lemma isInThetaFamily_def (D : Digraph V) :
    IsInThetaFamily D =
      (IsThetaDigraph D ∨ IsType3Digraph D ∨ IsType4Digraph D ∨ IsType5Digraph D) := by rfl

@[simp, grind =] theorem isInThetaFamily_iff {D : Digraph V} :
    IsInThetaFamily D ↔
      IsThetaDigraph D ∨ IsType3Digraph D ∨ IsType4Digraph D ∨ IsType5Digraph D := by rfl

/-- `IsInThetaFamily` is invariant under digraph isomorphism. -/
theorem Iso_isInThetaFamily_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsInThetaFamily D ↔ IsInThetaFamily E := by
  simp only [isInThetaFamily_iff, Iso_isThetaDigraph_iff φ, Iso_isType3Digraph_iff φ,
    Iso_isType4Digraph_iff φ, Iso_isType5Digraph_iff φ]

/-- Strict-Type-4 version of `IsInThetaFamily` corresponding to literal `1 < y_1` in line 354. -/
def IsInStrictThetaFamily (D : Digraph V) : Prop :=
  IsThetaDigraph D ∨ IsType3Digraph D ∨ IsStrictType4Digraph D ∨ IsType5Digraph D

lemma isInStrictThetaFamily_def (D : Digraph V) :
    IsInStrictThetaFamily D =
      (IsThetaDigraph D ∨ IsType3Digraph D ∨ IsStrictType4Digraph D ∨ IsType5Digraph D) := by rfl

@[simp, grind =] theorem isInStrictThetaFamily_iff {D : Digraph V} :
    IsInStrictThetaFamily D ↔
      IsThetaDigraph D ∨ IsType3Digraph D ∨ IsStrictType4Digraph D ∨ IsType5Digraph D := by rfl

/-- Membership in one of the seven strongly connected three-complementarity-eigenvalue families
(`∞`-Family or `θ`-Family). -/
def IsInSevenFamilies (D : Digraph V) : Prop :=
  IsInInftyFamily D ∨ IsInThetaFamily D

lemma isInSevenFamilies_def (D : Digraph V) :
    IsInSevenFamilies D = (IsInInftyFamily D ∨ IsInThetaFamily D) := by rfl

@[simp, grind =] theorem isInSevenFamilies_iff {D : Digraph V} :
    IsInSevenFamilies D ↔ IsInInftyFamily D ∨ IsInThetaFamily D := by rfl

/-- `IsInSevenFamilies` is invariant under digraph isomorphism. -/
theorem Iso_isInSevenFamilies_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsInSevenFamilies D ↔ IsInSevenFamilies E := by
  simp only [isInSevenFamilies_iff, Iso_isInInftyFamily_iff φ, Iso_isInThetaFamily_iff φ]

end ThetaFamilyDefs

end Papers.arxiv_2112_04097
