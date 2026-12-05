module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeid Alikhani, Mohammad Hadi Shekarriz,
   "The number of distinguishing colorings of a Cartesian product graph", arXiv:2108.00635,
   https://arxiv.org/abs/2108.00635, DOI: https://doi.org/10.2989/16073606.2023.2274580.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2108_00635.CartesianPrime
public import Papers.arxiv_2108_00635.Defs

/-!
# Distinguishing Coloring Orbit Counts for Rectangular and Square Grids

This module formalizes the enumeration of non-equivalent distinguishing vertex colorings and exact
distinguishing vertex colorings for rectangular grids $P_m \square P_n$ ($m \ne n$) and square
grids $P_n^2 = P_n \square P_n$ under standard Lean axioms.

## Main declarations

- **Automorphism-invariant coloring counts and rectangular grid automorphisms**:
  `natCard_colorings_comp_aut_eq_pow_autCycleCount`, `rectGridReflLeft`, `rectGridReflRight`,
  `rectGridRot180`, `rectGridAut`, `rectGridAut_injective`, `aut_rectGrid_classification`,
  `card_aut_rectGrid`.
- **Dihedral automorphism group $D_8$ of square grids**:
  `squareGridRot90`, `squareGridRot180`, `squareGridRot270`, `squareGridReflVert`,
  `squareGridReflHoriz`, `squareGridReflDiag`, `squareGridReflAntiDiag`, `squareGridAut`,
  `squareGridAut_injective`, `squareGridAut_pairwise_ne`, `aut_squareGrid_classification`,
  `card_aut_squareGrid_boxProd`, `card_aut_squareGrid`.
- **Reflection-composition principles and $4 \times 4$ witnesses**:
  `comp_squareGridRot180_of_rot90_or_rot270`, `comp_squareGridRot180_of_reflVert_reflHoriz`,
  `comp_squareGridRot180_of_reflDiag_reflAntiDiag`,
  `comp_squareGridRot90_and_rot180_of_reflVert_reflDiag`,
  `preservedBy_rotation_of_two_reflections`, `fig4LeftColoring`, `fig4MiddleColoring`,
  `fig4RightColoring`, `fig4LeftColoring_symmetries`, `fig4MiddleColoring_symmetries`,
  `fig4RightColoring_symmetries`.
- **Orbit counts $\Phi_k(P_m \square P_n)$ and $\Phi_k(P_n^2)$**:
  `even_mul_succ`, `four_mul_distColoringOrbitCount_rectGrid_int`,
  `distColoringOrbitCount_rectGrid`, `eight_mul_distColoringOrbitCount_squareGrid_boxProd_int`,
  `eight_mul_distColoringOrbitCount_squareGrid_int`, `distColoringOrbitCount_squareGrid_boxProd`,
  `distColoringOrbitCount_squareGrid`.
- **Grid distinguishing numbers, exact orbit recursion $\varphi_k$, and concrete evaluations**:
  `distinguishingNumber_rectGrid`, `distinguishingNumber_squareGrid_boxProd`,
  `distinguishingNumber_squareGrid`, `distinguishingNumber_squareGrid_two_boxProd`,
  `distinguishingNumber_squareGrid_two`, `exactDistColoringOrbitCount_rectGrid_eq_sub_sum`,
  `exactDistColoringOrbitCount_squareGrid_boxProd_eq_sub_sum`,
  `exactDistColoringOrbitCount_squareGrid_eq_sub_sum`,
  `distColoringOrbitCount_pathGraph_two_three_two`,
  `distColoringOrbitCount_boxPower_two_pathGraph_three_two`.

## Source correspondence

Corresponds to `arXiv:2108.00635` (`main.tex`, Section 5, lines 407–487):
- Rectangular grid formula (lines 411–419): `aut_rectGrid_classification`, `card_aut_rectGrid`,
  `four_mul_distColoringOrbitCount_rectGrid_int`, `distColoringOrbitCount_rectGrid`.
- Square grid formula (lines 423–435): `aut_squareGrid_classification`, `card_aut_squareGrid`,
  `eight_mul_distColoringOrbitCount_squareGrid_int`, `distColoringOrbitCount_squareGrid`,
  `distColoringOrbitCount_squareGrid_boxProd`.
- Reflection-pair illustration (`\label{reflection-edge}`, lines 434, 437–480):
  `comp_squareGridRot180_of_rot90_or_rot270`, `preservedBy_rotation_of_two_reflections`,
  `comp_squareGridRot180_of_reflVert_reflHoriz`,
  `comp_squareGridRot180_of_reflDiag_reflAntiDiag`,
  `comp_squareGridRot90_and_rot180_of_reflVert_reflDiag`, `fig4LeftColoring`,
  `fig4MiddleColoring`, `fig4RightColoring`.
- Recursive formula for $\varphi_k$ on grids (lines 482–487): `distinguishingNumber_rectGrid`,
  `distinguishingNumber_squareGrid`, `exactDistColoringOrbitCount_rectGrid_eq_sub_sum`,
  `exactDistColoringOrbitCount_squareGrid_eq_sub_sum`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2108_00635

/-! ### 1. Automorphism-Preserved Colorings and Rectangular Grid Automorphisms -/

section RectangularGridAut

/-- For any automorphism `α : G ≃g G` on a finite vertex set `V` and any palette size `k`, the
number of `Fin k`-colorings preserved by `α` equals $k^{|\alpha|}$, where `autCycleCount α` is
the number of cycles of `α` on `V`. -/
theorem natCard_colorings_comp_aut_eq_pow_autCycleCount {V : Type*} [Finite V]
    {G : SimpleGraph V} (α : G ≃g G) (k : ℕ) :
    Nat.card {c : V → Fin k // c ∘ α = c} = k ^ autCycleCount α := by
  let S := Equiv.Perm.SameCycle.setoid α.toEquiv
  let e : {c : V → Fin k // c ∘ α = c} ≃ (Quotient S → Fin k) :=
    { toFun := fun c ↦ Quotient.lift c.1 ((comp_aut_eq_self_iff_sameCycle α c.1).mp c.2)
      invFun := fun f ↦ ⟨fun v ↦ f (Quotient.mk S v),
        (comp_aut_eq_self_iff_sameCycle α _).mpr fun _ _ h ↦ congrArg f (Quotient.sound h)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ funext (Quotient.ind fun _ ↦ rfl) }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, autCycleCount_def]

/-- Reflection of `SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n` reversing the first path
factor $P_m$ and fixing the second factor $P_n$. -/
def rectGridReflLeft (m n : ℕ) :
    SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n :=
  Iso.boxProdCongr (TauCeti.pathGraphRevIso m) (.refl)

/-- Definitional unfolding of `rectGridReflLeft`. -/
lemma rectGridReflLeft_def (m n : ℕ) :
    rectGridReflLeft m n = Iso.boxProdCongr (TauCeti.pathGraphRevIso m) (.refl) := by rfl

/-- Evaluation of `rectGridReflLeft` on `p : Fin m × Fin n`. -/
@[simp, grind =]
theorem rectGridReflLeft_apply (m n : ℕ) (p : Fin m × Fin n) :
    rectGridReflLeft m n p = (p.1.rev, p.2) := by simp [rectGridReflLeft_def]

/-- Reflection of `SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n` fixing the first path
factor $P_m$ and reversing the second factor $P_n$. -/
def rectGridReflRight (m n : ℕ) :
    SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n :=
  Iso.boxProdCongr (.refl) (TauCeti.pathGraphRevIso n)

/-- Definitional unfolding of `rectGridReflRight`. -/
lemma rectGridReflRight_def (m n : ℕ) :
    rectGridReflRight m n = Iso.boxProdCongr (.refl) (TauCeti.pathGraphRevIso n) := by rfl

/-- Evaluation of `rectGridReflRight` on `p : Fin m × Fin n`. -/
@[simp, grind =]
theorem rectGridReflRight_apply (m n : ℕ) (p : Fin m × Fin n) :
    rectGridReflRight m n p = (p.1, p.2.rev) := by simp [rectGridReflRight_def]

/-- Half-turn ($180^\circ$ rotation) automorphism of
`SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n`, reversing both path coordinates. -/
def rectGridRot180 (m n : ℕ) :
    SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n :=
  Iso.boxProdCongr (TauCeti.pathGraphRevIso m) (TauCeti.pathGraphRevIso n)

/-- Definitional unfolding of `rectGridRot180`. -/
lemma rectGridRot180_def (m n : ℕ) :
    rectGridRot180 m n =
      Iso.boxProdCongr (TauCeti.pathGraphRevIso m) (TauCeti.pathGraphRevIso n) := by rfl

/-- Evaluation of `rectGridRot180` on `p : Fin m × Fin n`. -/
@[simp, grind =]
theorem rectGridRot180_apply (m n : ℕ) (p : Fin m × Fin n) :
    rectGridRot180 m n p = (p.1.rev, p.2.rev) := by simp [rectGridRot180_def]

/-- Enumeration of the four automorphisms of `SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n`
indexed by `Fin 4`. -/
def rectGridAut (m n : ℕ) :
    Fin 4 → (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n)
  | 0 => 1 | 1 => rectGridReflLeft m n | 2 => rectGridReflRight m n | 3 => rectGridRot180 m n

/-- For `2 ≤ m` and `2 ≤ n`, the four automorphisms `1`, `rectGridReflLeft m n`,
`rectGridReflRight m n`, and `rectGridRot180 m n` are pairwise distinct. -/
theorem rectGridAut_injective {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Function.Injective (rectGridAut m n) := by
  let v₀ : Fin m × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let sig : (pathGraph m □ pathGraph n ≃g pathGraph m □ pathGraph n) → Bool × Bool :=
    fun α ↦ (decide ((α v₀).1.val = 0), decide ((α v₀).2.val = 0))
  have hsig : ∀ i : Fin 4, sig (rectGridAut m n i) =
      ![(true, true), (false, true), (true, false), (false, false)] i := fun i ↦ by
    fin_cases i
    · simp [sig, rectGridAut, v₀]
    · simp only [sig, rectGridAut, rectGridReflLeft_apply, Fin.val_rev, v₀]
      exact Prod.ext (by simp; omega) (by simp)
    · simp only [sig, rectGridAut, rectGridReflRight_apply, Fin.val_rev, v₀]
      exact Prod.ext (by simp) (by simp; omega)
    · simp only [sig, rectGridAut, rectGridRot180_apply, Fin.val_rev, v₀]
      exact Prod.ext (by simp; omega) (by simp; omega)
  intro i j hij
  have heq := (hsig i).symm.trans ((congrArg sig hij).trans (hsig j))
  revert heq; fin_cases i <;> fin_cases j <;> decide

/-- Complete 4-element classification of the automorphism group of a rectangular grid
`SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n` with `2 ≤ m`, `2 ≤ n`, and `m ≠ n`. -/
theorem aut_rectGrid_classification {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ≠ n)
    (φ : SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) :
    φ = 1 ∨ φ = rectGridReflLeft m n ∨ φ = rectGridReflRight m n ∨ φ = rectGridRot180 m n := by
  obtain ⟨α, β, rfl⟩ := aut_boxProd_of_isEmpty_iso (connected_pathGraph.mpr (by omega))
    (isCartesianPrime_pathGraph hm) (connected_pathGraph.mpr (by omega))
    (isCartesianPrime_pathGraph hn) (isEmpty_iso_pathGraph_of_ne hmn) φ
  rcases aut_pathGraph_eq_one_or_rev hm α with rfl | rfl <;>
    rcases aut_pathGraph_eq_one_or_rev hn β with rfl | rfl
  · exact Or.inl (RelIso.ext fun _ ↦ rfl)
  · exact Or.inr (Or.inr (Or.inl (RelIso.ext fun _ ↦ rfl)))
  · exact Or.inr (Or.inl (RelIso.ext fun _ ↦ rfl))
  · exact Or.inr (Or.inr (Or.inr (RelIso.ext fun _ ↦ rfl)))

/-- For `2 ≤ m`, `2 ≤ n`, and `m ≠ n`, the automorphism group of the rectangular grid
`SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n` has cardinality `4`. -/
theorem card_aut_rectGrid {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ≠ n) :
    Nat.card (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) = 4 := by
  have hbij : Function.Bijective (rectGridAut m n) :=
    ⟨rectGridAut_injective hm hn, fun φ ↦ by
      rcases aut_rectGrid_classification hm hn hmn φ with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective (rectGridAut m n) hbij), Nat.card_fin]

end RectangularGridAut

/-! ### 2. Dihedral Automorphism Group $D_8$ of Square Grids -/

section SquareGridAut

/-- Counterclockwise $90^\circ$ rotation `(i, j) ↦ (j.rev, i)` of
`SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n`. -/
def squareGridRot90 (n : ℕ) :
    SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n :=
  (boxProdComm (pathGraph n) (pathGraph n)).trans
    (Iso.boxProdCongr (TauCeti.pathGraphRevIso n) (.refl))

/-- Definitional unfolding of `squareGridRot90`. -/
lemma squareGridRot90_def (n : ℕ) :
    squareGridRot90 n = (boxProdComm (pathGraph n) (pathGraph n)).trans
      (Iso.boxProdCongr (TauCeti.pathGraphRevIso n) (.refl)) := by rfl

/-- Evaluation of `squareGridRot90` on `p : Fin n × Fin n`. -/
@[simp, grind =]
theorem squareGridRot90_apply (n : ℕ) (p : Fin n × Fin n) :
    squareGridRot90 n p = (p.2.rev, p.1) := by simp [squareGridRot90_def]

/-- Half-turn ($180^\circ$ rotation) `(i, j) ↦ (i.rev, j.rev)` of
`SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n`. -/
def squareGridRot180 (n : ℕ) :
    SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n :=
  Iso.boxProdCongr (TauCeti.pathGraphRevIso n) (TauCeti.pathGraphRevIso n)

/-- Definitional unfolding of `squareGridRot180`. -/
lemma squareGridRot180_def (n : ℕ) :
    squareGridRot180 n =
      Iso.boxProdCongr (TauCeti.pathGraphRevIso n) (TauCeti.pathGraphRevIso n) := by rfl

/-- Evaluation of `squareGridRot180` on `p : Fin n × Fin n`. -/
@[simp, grind =]
theorem squareGridRot180_apply (n : ℕ) (p : Fin n × Fin n) :
    squareGridRot180 n p = (p.1.rev, p.2.rev) := by simp [squareGridRot180_def]

/-- Counterclockwise $270^\circ$ rotation `(i, j) ↦ (j, i.rev)` of
`SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n`. -/
def squareGridRot270 (n : ℕ) :
    SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n :=
  (boxProdComm (pathGraph n) (pathGraph n)).trans
    (Iso.boxProdCongr (.refl) (TauCeti.pathGraphRevIso n))

/-- Definitional unfolding of `squareGridRot270`. -/
lemma squareGridRot270_def (n : ℕ) :
    squareGridRot270 n = (boxProdComm (pathGraph n) (pathGraph n)).trans
      (Iso.boxProdCongr (.refl) (TauCeti.pathGraphRevIso n)) := by rfl

/-- Evaluation of `squareGridRot270` on `p : Fin n × Fin n`. -/
@[simp, grind =]
theorem squareGridRot270_apply (n : ℕ) (p : Fin n × Fin n) :
    squareGridRot270 n p = (p.2, p.1.rev) := by simp [squareGridRot270_def]

/-- Reflection `(i, j) ↦ (i.rev, j)` of `SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` across
the vertical symmetry axis. -/
def squareGridReflVert (n : ℕ) :
    SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n :=
  Iso.boxProdCongr (TauCeti.pathGraphRevIso n) (.refl)

/-- Definitional unfolding of `squareGridReflVert`. -/
lemma squareGridReflVert_def (n : ℕ) :
    squareGridReflVert n = Iso.boxProdCongr (TauCeti.pathGraphRevIso n) (.refl) := by rfl

/-- Evaluation of `squareGridReflVert` on `p : Fin n × Fin n`. -/
@[simp, grind =]
theorem squareGridReflVert_apply (n : ℕ) (p : Fin n × Fin n) :
    squareGridReflVert n p = (p.1.rev, p.2) := by simp [squareGridReflVert_def]

/-- Reflection `(i, j) ↦ (i, j.rev)` of `SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` across
the horizontal symmetry axis. -/
def squareGridReflHoriz (n : ℕ) :
    SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n :=
  Iso.boxProdCongr (.refl) (TauCeti.pathGraphRevIso n)

/-- Definitional unfolding of `squareGridReflHoriz`. -/
lemma squareGridReflHoriz_def (n : ℕ) :
    squareGridReflHoriz n = Iso.boxProdCongr (.refl) (TauCeti.pathGraphRevIso n) := by rfl

/-- Evaluation of `squareGridReflHoriz` on `p : Fin n × Fin n`. -/
@[simp, grind =]
theorem squareGridReflHoriz_apply (n : ℕ) (p : Fin n × Fin n) :
    squareGridReflHoriz n p = (p.1, p.2.rev) := by simp [squareGridReflHoriz_def]

/-- Main-diagonal reflection `(i, j) ↦ (j, i)` of
`SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n`, fixing `(0, 0)` and `(n - 1, n - 1)`. -/
def squareGridReflDiag (n : ℕ) :
    SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n :=
  boxProdComm (pathGraph n) (pathGraph n)

/-- Definitional unfolding of `squareGridReflDiag`. -/
lemma squareGridReflDiag_def (n : ℕ) :
    squareGridReflDiag n = boxProdComm (pathGraph n) (pathGraph n) := by rfl

/-- Evaluation of `squareGridReflDiag` on `p : Fin n × Fin n`. -/
@[simp, grind =]
theorem squareGridReflDiag_apply (n : ℕ) (p : Fin n × Fin n) :
    squareGridReflDiag n p = (p.2, p.1) := by simp [squareGridReflDiag_def, Prod.swap]

/-- Anti-diagonal reflection `(i, j) ↦ (j.rev, i.rev)` of
`SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n`, fixing `(0, n - 1)` and `(n - 1, 0)`. -/
def squareGridReflAntiDiag (n : ℕ) :
    SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n :=
  (boxProdComm (pathGraph n) (pathGraph n)).trans
    (Iso.boxProdCongr (TauCeti.pathGraphRevIso n) (TauCeti.pathGraphRevIso n))

/-- Definitional unfolding of `squareGridReflAntiDiag`. -/
lemma squareGridReflAntiDiag_def (n : ℕ) :
    squareGridReflAntiDiag n = (boxProdComm (pathGraph n) (pathGraph n)).trans
      (Iso.boxProdCongr (TauCeti.pathGraphRevIso n) (TauCeti.pathGraphRevIso n)) := by rfl

/-- Evaluation of `squareGridReflAntiDiag` on `p : Fin n × Fin n`. -/
@[simp, grind =]
theorem squareGridReflAntiDiag_apply (n : ℕ) (p : Fin n × Fin n) :
    squareGridReflAntiDiag n p = (p.2.rev, p.1.rev) := by simp [squareGridReflAntiDiag_def]

/-- Enumeration of the eight dihedral automorphisms of
`SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` indexed by `Fin 8`. -/
def squareGridAut (n : ℕ) :
    Fin 8 → (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n)
  | 0 => 1 | 1 => squareGridRot90 n | 2 => squareGridRot180 n | 3 => squareGridRot270 n
  | 4 => squareGridReflVert n | 5 => squareGridReflHoriz n
  | 6 => squareGridReflDiag n | 7 => squareGridReflAntiDiag n

/-- For `2 ≤ n`, the eight dihedral automorphisms enumerated by `squareGridAut n` are injective. -/
theorem squareGridAut_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (squareGridAut n) := by
  let v₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let v₁ : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let sig : (pathGraph n □ pathGraph n ≃g pathGraph n □ pathGraph n) → Bool × Bool × Bool :=
    fun α ↦ (decide ((α v₀).1.val = 0), decide ((α v₀).2.val = 0),
      decide ((α v₁).2.val = (α v₀).2.val))
  let table : Fin 8 → Bool × Bool × Bool :=
    ![(true, true, true), (false, true, false), (false, false, true), (true, false, false),
      (false, true, true), (true, false, true), (true, true, false), (false, false, false)]
  have hsig : ∀ i : Fin 8, sig (squareGridAut n i) = table i := fun i ↦ by
    fin_cases i
    · simp [sig, squareGridAut, table, v₀, v₁]
    · simp only [sig, squareGridAut, table, squareGridRot90_apply, Fin.val_rev, v₀, v₁]
      exact Prod.ext (by simp; omega) (Prod.ext (by simp) (by simp))
    · simp only [sig, squareGridAut, table, squareGridRot180_apply, Fin.val_rev, v₀, v₁]
      exact Prod.ext (by simp; omega) (Prod.ext (by simp; omega) (by simp))
    · simp only [sig, squareGridAut, table, squareGridRot270_apply, Fin.val_rev, v₀, v₁]
      exact Prod.ext (by simp) (Prod.ext (by simp; omega) (by simp; omega))
    · simp only [sig, squareGridAut, table, squareGridReflVert_apply, Fin.val_rev, v₀, v₁]
      exact Prod.ext (by simp; omega) (Prod.ext (by simp) (by simp))
    · simp only [sig, squareGridAut, table, squareGridReflHoriz_apply, Fin.val_rev, v₀, v₁]
      exact Prod.ext (by simp) (Prod.ext (by simp; omega) (by simp))
    · simp [sig, squareGridAut, table, v₀, v₁]
    · simp only [sig, squareGridAut, table, squareGridReflAntiDiag_apply, Fin.val_rev, v₀, v₁]
      exact Prod.ext (by simp; omega) (Prod.ext (by simp; omega) (by simp; omega))
  intro i j hij
  have heq := (hsig i).symm.trans ((congrArg sig hij).trans (hsig j))
  revert heq; fin_cases i <;> fin_cases j <;> decide

/-- Pairwise distinctness of the eight dihedral automorphisms of
`SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` for `2 ≤ n`. -/
theorem squareGridAut_pairwise_ne {n : ℕ} (hn : 2 ≤ n) :
    Pairwise fun i j : Fin 8 ↦ squareGridAut n i ≠ squareGridAut n j :=
  fun _ _ hij h ↦ hij (squareGridAut_injective hn h)

/-- Complete 8-element dihedral classification of the automorphism group of the square grid
`SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` for `2 ≤ n`. -/
theorem aut_squareGrid_classification {n : ℕ} (hn : 2 ≤ n)
    (φ : SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n) :
    φ = 1 ∨ φ = squareGridRot90 n ∨ φ = squareGridRot180 n ∨ φ = squareGridRot270 n ∨
      φ = squareGridReflVert n ∨ φ = squareGridReflHoriz n ∨
      φ = squareGridReflDiag n ∨ φ = squareGridReflAntiDiag n := by
  rcases aut_boxProd_self (connected_pathGraph.mpr (by omega)) (isCartesianPrime_pathGraph hn) φ
    with ⟨α, β, rfl⟩ | ⟨α, β, rfl⟩
  · rcases aut_pathGraph_eq_one_or_rev hn α with rfl | rfl <;>
      rcases aut_pathGraph_eq_one_or_rev hn β with rfl | rfl
    · exact Or.inl (RelIso.ext fun _ ↦ rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (RelIso.ext fun _ ↦ rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (RelIso.ext fun _ ↦ rfl)))))
    · exact Or.inr (Or.inr (Or.inl (RelIso.ext fun _ ↦ rfl)))
  · rcases aut_pathGraph_eq_one_or_rev hn α with rfl | rfl <;>
      rcases aut_pathGraph_eq_one_or_rev hn β with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (RelIso.ext fun _ ↦ rfl)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (RelIso.ext fun _ ↦ rfl))))
    · exact Or.inr (Or.inl (RelIso.ext fun _ ↦ rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (RelIso.ext fun _ ↦ rfl)))))))

/-- For `2 ≤ n`, the automorphism group of `SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n`
has cardinality `8`. -/
theorem card_aut_squareGrid_boxProd {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n) = 8 := by
  have hbij : Function.Bijective (squareGridAut n) :=
    ⟨squareGridAut_injective hn, fun φ ↦ by
      rcases aut_squareGrid_classification hn φ with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ |
        exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective (squareGridAut n) hbij), Nat.card_fin]

/-- For `2 ≤ n`, the automorphism group of `SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)`
has cardinality `8`. -/
theorem card_aut_squareGrid {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n) ≃g
      SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)) = 8 := by
  rw [natCard_aut_boxPower (connected_pathGraph.mpr (by omega)) (isCartesianPrime_pathGraph hn),
    card_aut_pathGraph hn]
  rfl

end SquareGridAut

/-! ### 3. Reflection-Composition Lemmas and Explicit $4 \times 4$ Grid Witnesses -/

section ReflectionCompositionsAndWitnesses

private lemma comp_eq_self_of_apply_eq {V K : Type*} {c : V → K} {f g h : V → V}
    (hf : c ∘ f = c) (hg : c ∘ g = c) (hfg : ∀ x : V, h x = f (g x)) : c ∘ h = c :=
  funext fun x ↦ (congrArg c (hfg x)).trans ((congrFun hf (g x)).trans (congrFun hg x))

/-- Any vertex coloring of `SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` preserved by either
`squareGridRot90 n` or `squareGridRot270 n` is also preserved by `squareGridRot180 n`. -/
theorem comp_squareGridRot180_of_rot90_or_rot270 {n : ℕ} {K : Type*} {c : Fin n × Fin n → K}
    (h : c ∘ squareGridRot90 n = c ∨ c ∘ squareGridRot270 n = c) :
    c ∘ squareGridRot180 n = c :=
  h.elim (fun h90 ↦ comp_eq_self_of_apply_eq h90 h90 fun p ↦ by simp)
    (fun h270 ↦ comp_eq_self_of_apply_eq h270 h270 fun p ↦ by simp)

/-- Any vertex coloring of `SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` preserved by both
axis reflections `squareGridReflVert n` and `squareGridReflHoriz n` is also preserved by
`squareGridRot180 n`. -/
theorem comp_squareGridRot180_of_reflVert_reflHoriz {n : ℕ} {K : Type*} {c : Fin n × Fin n → K}
    (hv : c ∘ squareGridReflVert n = c) (hh : c ∘ squareGridReflHoriz n = c) :
    c ∘ squareGridRot180 n = c :=
  comp_eq_self_of_apply_eq hv hh fun p ↦ by simp

/-- Any vertex coloring of `SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` preserved by both
diagonal reflections `squareGridReflDiag n` and `squareGridReflAntiDiag n` is also preserved by
`squareGridRot180 n`. -/
theorem comp_squareGridRot180_of_reflDiag_reflAntiDiag {n : ℕ} {K : Type*} {c : Fin n × Fin n → K}
    (hd : c ∘ squareGridReflDiag n = c) (ha : c ∘ squareGridReflAntiDiag n = c) :
    c ∘ squareGridRot180 n = c :=
  comp_eq_self_of_apply_eq hd ha fun p ↦ by simp

/-- Any vertex coloring of `SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` preserved by both
`squareGridReflVert n` and `squareGridReflDiag n` is preserved by `squareGridRot90 n`,
`squareGridRot270 n`, and `squareGridRot180 n`. -/
theorem comp_squareGridRot90_and_rot180_of_reflVert_reflDiag {n : ℕ} {K : Type*}
    {c : Fin n × Fin n → K} (hv : c ∘ squareGridReflVert n = c)
    (hd : c ∘ squareGridReflDiag n = c) :
    c ∘ squareGridRot90 n = c ∧ c ∘ squareGridRot270 n = c ∧ c ∘ squareGridRot180 n = c := by
  have h90 : c ∘ squareGridRot90 n = c := comp_eq_self_of_apply_eq hv hd fun p ↦ by simp
  have h270 : c ∘ squareGridRot270 n = c := comp_eq_self_of_apply_eq hd hv fun p ↦ by simp
  exact ⟨h90, h270, comp_squareGridRot180_of_rot90_or_rot270 (Or.inl h90)⟩

/-- General reflection-pair principle for square grids: if a vertex coloring `c` of
`SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` is preserved by any two distinct reflections
among `{squareGridReflVert n, squareGridReflHoriz n, squareGridReflDiag n,
squareGridReflAntiDiag n}`, then `c` is preserved by a non-identity rotation (`squareGridRot90 n`,
`squareGridRot180 n`, or `squareGridRot270 n`) and in particular by `squareGridRot180 n`. -/
theorem preservedBy_rotation_of_two_reflections {n : ℕ} {K : Type*} {c : Fin n × Fin n → K}
    {σ₁ σ₂ : SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n ≃g
      SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n}
    (hσ₁ : σ₁ = squareGridReflVert n ∨ σ₁ = squareGridReflHoriz n ∨
      σ₁ = squareGridReflDiag n ∨ σ₁ = squareGridReflAntiDiag n)
    (hσ₂ : σ₂ = squareGridReflVert n ∨ σ₂ = squareGridReflHoriz n ∨
      σ₂ = squareGridReflDiag n ∨ σ₂ = squareGridReflAntiDiag n)
    (hne : σ₁ ≠ σ₂) (hc₁ : c ∘ σ₁ = c) (hc₂ : c ∘ σ₂ = c) :
    (c ∘ squareGridRot90 n = c ∨ c ∘ squareGridRot180 n = c ∨ c ∘ squareGridRot270 n = c) ∧
      c ∘ squareGridRot180 n = c := by
  suffices hrot : c ∘ squareGridRot90 n = c ∨ c ∘ squareGridRot180 n = c ∨
      c ∘ squareGridRot270 n = c from
    ⟨hrot, hrot.elim (fun h ↦ comp_squareGridRot180_of_rot90_or_rot270 (Or.inl h))
      (fun h ↦ h.elim id fun h' ↦ comp_squareGridRot180_of_rot90_or_rot270 (Or.inr h'))⟩
  rcases hσ₁ with rfl | rfl | rfl | rfl <;> rcases hσ₂ with rfl | rfl | rfl | rfl
  all_goals first
    | exact False.elim (hne rfl)
    | (apply Or.inl; refine comp_eq_self_of_apply_eq hc₁ hc₂ fun p ↦ ?_; simp; done)
    | (apply Or.inl; refine comp_eq_self_of_apply_eq hc₂ hc₁ fun p ↦ ?_; simp; done)
    | (apply Or.inr; apply Or.inl; exact comp_eq_self_of_apply_eq hc₁ hc₂ fun p ↦ by simp)

/-- Explicit 4-coloring of $P_4 \square P_4$ (`0` = black, `1` = blue, `2` = green, `3` = red)
whose stabilizer in $\mathrm{Aut}(P_4 \square P_4)$ consists precisely of `1`,
`squareGridReflVert 4`, `squareGridReflHoriz 4`, and `squareGridRot180 4`. -/
def fig4LeftColoring (p : Fin 4 × Fin 4) : Fin 4 :=
  ![![0, 2, 2, 0], ![1, 3, 3, 1], ![1, 3, 3, 1], ![0, 2, 2, 0]] p.1 p.2

/-- Definitional unfolding of `fig4LeftColoring`. -/
lemma fig4LeftColoring_def (p : Fin 4 × Fin 4) :
    fig4LeftColoring p =
      ![![0, 2, 2, 0], ![1, 3, 3, 1], ![1, 3, 3, 1], ![0, 2, 2, 0]] p.1 p.2 := by rfl

/-- Exact symmetry profile of `fig4LeftColoring` on $P_4 \square P_4$: preserved by both axis
reflections and the half-turn rotation, and broken by both diagonal reflections and both
quarter-turn rotations. -/
theorem fig4LeftColoring_symmetries :
    Function.Surjective fig4LeftColoring ∧
      fig4LeftColoring ∘ squareGridReflVert 4 = fig4LeftColoring ∧
      fig4LeftColoring ∘ squareGridReflHoriz 4 = fig4LeftColoring ∧
      fig4LeftColoring ∘ squareGridRot180 4 = fig4LeftColoring ∧
      fig4LeftColoring ∘ squareGridReflDiag 4 ≠ fig4LeftColoring ∧
      fig4LeftColoring ∘ squareGridReflAntiDiag 4 ≠ fig4LeftColoring ∧
      fig4LeftColoring ∘ squareGridRot90 4 ≠ fig4LeftColoring ∧
      fig4LeftColoring ∘ squareGridRot270 4 ≠ fig4LeftColoring := by
  have hv : fig4LeftColoring ∘ squareGridReflVert 4 = fig4LeftColoring := by
    ext ⟨i, j⟩; rw [Function.comp_apply, squareGridReflVert_apply]
    fin_cases i <;> fin_cases j <;> simp [fig4LeftColoring_def]
  have hh : fig4LeftColoring ∘ squareGridReflHoriz 4 = fig4LeftColoring := by
    ext ⟨i, j⟩; rw [Function.comp_apply, squareGridReflHoriz_apply]
    fin_cases i <;> fin_cases j <;> simp [fig4LeftColoring_def]
  refine ⟨?_, hv, hh, comp_squareGridRot180_of_reflVert_reflHoriz hv hh, ?_, ?_, ?_, ?_⟩
  · unfold Function.Surjective; simp only [fig4LeftColoring_def]; decide
  all_goals intro h; have hp := congrFun h (1, 0); simp [fig4LeftColoring_def] at hp

/-- Explicit 6-coloring of $P_4 \square P_4$ (`0` = black, `1` = blue, `2` = green, `3` = red,
`4` = magenta, `5` = orange) whose stabilizer in $\mathrm{Aut}(P_4 \square P_4)$ consists precisely
of `1`, `squareGridReflDiag 4`, `squareGridReflAntiDiag 4`, and `squareGridRot180 4`. -/
def fig4MiddleColoring (p : Fin 4 × Fin 4) : Fin 6 :=
  ![![4, 2, 1, 0], ![2, 5, 3, 1], ![1, 3, 5, 2], ![0, 1, 2, 4]] p.1 p.2

/-- Definitional unfolding of `fig4MiddleColoring`. -/
lemma fig4MiddleColoring_def (p : Fin 4 × Fin 4) :
    fig4MiddleColoring p =
      ![![4, 2, 1, 0], ![2, 5, 3, 1], ![1, 3, 5, 2], ![0, 1, 2, 4]] p.1 p.2 := by rfl

/-- Exact symmetry profile of `fig4MiddleColoring` on $P_4 \square P_4$: preserved by both
corner-diagonal reflections and the half-turn rotation, and broken by both axis reflections and
both quarter-turn rotations. -/
theorem fig4MiddleColoring_symmetries :
    Function.Surjective fig4MiddleColoring ∧
      fig4MiddleColoring ∘ squareGridReflDiag 4 = fig4MiddleColoring ∧
      fig4MiddleColoring ∘ squareGridReflAntiDiag 4 = fig4MiddleColoring ∧
      fig4MiddleColoring ∘ squareGridRot180 4 = fig4MiddleColoring ∧
      fig4MiddleColoring ∘ squareGridReflVert 4 ≠ fig4MiddleColoring ∧
      fig4MiddleColoring ∘ squareGridReflHoriz 4 ≠ fig4MiddleColoring ∧
      fig4MiddleColoring ∘ squareGridRot90 4 ≠ fig4MiddleColoring ∧
      fig4MiddleColoring ∘ squareGridRot270 4 ≠ fig4MiddleColoring := by
  have hd : fig4MiddleColoring ∘ squareGridReflDiag 4 = fig4MiddleColoring := by
    ext ⟨i, j⟩; rw [Function.comp_apply, squareGridReflDiag_apply]
    fin_cases i <;> fin_cases j <;> simp [fig4MiddleColoring_def]
  have ha : fig4MiddleColoring ∘ squareGridReflAntiDiag 4 = fig4MiddleColoring := by
    ext ⟨i, j⟩; rw [Function.comp_apply, squareGridReflAntiDiag_apply]
    fin_cases i <;> fin_cases j <;> simp [fig4MiddleColoring_def]
  refine ⟨?_, hd, ha, comp_squareGridRot180_of_reflDiag_reflAntiDiag hd ha, ?_, ?_, ?_, ?_⟩
  · unfold Function.Surjective; simp only [fig4MiddleColoring_def]; decide
  all_goals intro h; have hp := congrFun h (0, 0); simp [fig4MiddleColoring_def] at hp

/-- Explicit 3-coloring of $P_4 \square P_4$ (`0` = black, `1` = blue, `2` = red) preserved by
`squareGridReflVert 4` and `squareGridReflDiag 4`, and therefore invariant under the entire
dihedral group $\mathrm{Aut}(P_4 \square P_4) \cong D_8$. -/
def fig4RightColoring (p : Fin 4 × Fin 4) : Fin 3 :=
  ![![0, 1, 1, 0], ![1, 2, 2, 1], ![1, 2, 2, 1], ![0, 1, 1, 0]] p.1 p.2

/-- Definitional unfolding of `fig4RightColoring`. -/
lemma fig4RightColoring_def (p : Fin 4 × Fin 4) :
    fig4RightColoring p =
      ![![0, 1, 1, 0], ![1, 2, 2, 1], ![1, 2, 2, 1], ![0, 1, 1, 0]] p.1 p.2 := by rfl

/-- Exact symmetry profile of `fig4RightColoring` on $P_4 \square P_4$: preserved by
`squareGridReflVert 4` and `squareGridReflDiag 4` (which generate $D_8$), and hence preserved by
`squareGridRot90 4`, `squareGridRot180 4`, `squareGridRot270 4`, and every automorphism of
$P_4 \square P_4$. -/
theorem fig4RightColoring_symmetries :
    Function.Surjective fig4RightColoring ∧
      fig4RightColoring ∘ squareGridReflVert 4 = fig4RightColoring ∧
      fig4RightColoring ∘ squareGridReflDiag 4 = fig4RightColoring ∧
      fig4RightColoring ∘ squareGridRot90 4 = fig4RightColoring ∧
      fig4RightColoring ∘ squareGridRot180 4 = fig4RightColoring ∧
      fig4RightColoring ∘ squareGridRot270 4 = fig4RightColoring ∧
      ∀ φ : SimpleGraph.pathGraph 4 □ SimpleGraph.pathGraph 4 ≃g
          SimpleGraph.pathGraph 4 □ SimpleGraph.pathGraph 4,
        fig4RightColoring ∘ φ = fig4RightColoring := by
  have hv : fig4RightColoring ∘ squareGridReflVert 4 = fig4RightColoring := by
    ext ⟨i, j⟩; rw [Function.comp_apply, squareGridReflVert_apply]
    fin_cases i <;> fin_cases j <;> simp [fig4RightColoring_def]
  have hd : fig4RightColoring ∘ squareGridReflDiag 4 = fig4RightColoring := by
    ext ⟨i, j⟩; rw [Function.comp_apply, squareGridReflDiag_apply]
    fin_cases i <;> fin_cases j <;> simp [fig4RightColoring_def]
  obtain ⟨h90, h270, h180⟩ := comp_squareGridRot90_and_rot180_of_reflVert_reflDiag hv hd
  have hh : fig4RightColoring ∘ squareGridReflHoriz 4 = fig4RightColoring :=
    comp_eq_self_of_apply_eq h180 hv fun p ↦ by simp
  have ha : fig4RightColoring ∘ squareGridReflAntiDiag 4 = fig4RightColoring :=
    comp_eq_self_of_apply_eq h180 hd fun p ↦ by simp
  refine ⟨?_, hv, hd, h90, h180, h270, fun φ ↦ ?_⟩
  · unfold Function.Surjective; simp only [fig4RightColoring_def]; decide
  · rcases aut_squareGrid_classification (by decide : 2 ≤ 4) φ with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | assumption

end ReflectionCompositionsAndWitnesses

/-! ### 4. Orbit Counts $\Phi_k(P_m \square P_n)$ and $\Phi_k(P_n^2)$ -/

section GridOrbitFormulas

/-- The product of any consecutive pair of natural numbers `n * (n + 1)` is divisible by `2`. -/
theorem even_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
  · exact ⟨q * (2 * q + 1), by ring⟩
  · exact ⟨(2 * q + 1) * (q + 1), by ring⟩

private lemma natCeil_natCast_div_two (a : ℕ) : ⌈(a : ℚ) / 2⌉₊ = (a + 1) / 2 := by
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℚ) < 2)]
    exact_mod_cast (by omega : a ≤ ((a + 1) / 2) * 2)
  · have hle : (a : ℚ) ≤ (⌈(a : ℚ) / 2⌉₊ : ℚ) * 2 :=
      (div_le_iff₀ (by norm_num : (0 : ℚ) < 2)).mp (Nat.le_ceil _)
    have hnat : a ≤ ⌈(a : ℚ) / 2⌉₊ * 2 := by exact_mod_cast hle
    omega

private lemma sameCycle_iff_of_involutive {V : Type*} {G : SimpleGraph V} {α : G ≃g G}
    (hinv : ∀ v : V, α (α v) = v) (u v : V) :
    Equiv.Perm.SameCycle α.toEquiv u v ↔ u = v ∨ α u = v := by
  have hpow : ∀ (m : ℕ) (x : V), (α.toEquiv ^ m) x = x ∨ (α.toEquiv ^ m) x = α x := by
    intro m; induction m with
    | zero => exact fun _ ↦ Or.inl rfl
    | succ m ih =>
      intro x; rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih x).elim (fun hx ↦ Or.inr (congrArg α hx))
        (fun hx ↦ Or.inl ((congrArg α hx).trans (hinv x)))
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ h.elim (fun huv ↦ huv ▸ .rfl) (fun huv ↦ ⟨1, by simpa⟩)⟩
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast] at hz
    exact (hpow m u).elim (fun h1 ↦ Or.inl (h1.symm.trans hz))
      (fun h2 ↦ Or.inr (h2.symm.trans hz))
  · have hrev : (α.toEquiv ^ m) v = u := by
      rw [← hz, zpow_neg, zpow_natCast]; exact (α.toEquiv ^ m).apply_symm_apply u
    exact (hpow m v).elim (fun h1 ↦ Or.inl (hrev.symm.trans h1))
      (fun h2 ↦ Or.inr ((congrArg α (hrev.symm.trans h2)).trans (hinv v)))

private lemma autCycleCount_eq_of_involutive_surjective {V W : Type*} {G : SimpleGraph V}
    {α : G ≃g G} (hinv : ∀ v : V, α (α v) = v) {f : V → W} (hf : Function.Surjective f)
    (hker : ∀ u v : V, f u = f v ↔ u = v ∨ α u = v) : autCycleCount α = Nat.card W := by
  have hsetoid : Equiv.Perm.SameCycle.setoid α.toEquiv = Setoid.ker f := by
    ext u v; exact (sameCycle_iff_of_involutive hinv u v).trans (hker u v).symm
  rw [autCycleCount_def, hsetoid, Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf)]

private lemma natCard_colorings_of_surjective_factor {V W : Type*} [Finite W] {f : V → W}
    (hf : Function.Surjective f) (k : ℕ) {P : (V → Fin k) → Prop}
    (hP : ∀ c : V → Fin k, P c ↔ ∀ u v : V, f u = f v → c u = c v) :
    Nat.card {c : V → Fin k // P c} = k ^ Nat.card W := by
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  let e : (W → Fin k) ≃ {c : V → Fin k // P c} :=
    { toFun := fun g ↦ ⟨g ∘ f, (hP (g ∘ f)).mpr fun _ _ huv ↦ congrArg g huv⟩
      invFun := fun c w ↦ c.1 (s w)
      left_inv := fun g ↦ funext fun w ↦ congrArg g (hs w)
      right_inv := fun c ↦ Subtype.ext (funext fun v ↦
        ((hP c.1).mp c.2) (s (f v)) v (hs (f v))) }
  rw [← Nat.card_congr e, Nat.card_fun, Nat.card_fin]

private def foldFin (n : ℕ) (i : Fin n) : Fin ((n + 1) / 2) :=
  ⟨min i.val (n - 1 - i.val), by omega⟩

private lemma foldFin_surjective (n : ℕ) : Function.Surjective (foldFin n) := fun r ↦
  ⟨⟨r.val, by omega⟩, Fin.ext (by simp [foldFin]; omega)⟩

private lemma foldFin_eq_iff (n : ℕ) (i j : Fin n) :
    foldFin n i = foldFin n j ↔ i = j ∨ i.rev = j := by
  simp only [foldFin, Fin.ext_iff, Fin.val_rev]; omega

private def linProdFin (m n : ℕ) (p : Fin m × Fin n) : Fin (m * n) :=
  ⟨p.1.val * n + p.2.val, by
    calc p.1.val * n + p.2.val < (p.1.val + 1) * n := by ring_nf; omega
      _ ≤ m * n := Nat.mul_le_mul_right n p.1.isLt⟩

private lemma linProdFin_surjective (m n : ℕ) : Function.Surjective (linProdFin m n) := fun r ↦ by
  have hn_pos : 0 < n := by
    by_contra h0
    exact Nat.not_lt_zero r.val ((by simp [Nat.eq_zero_of_not_pos h0] : m * n = 0) ▸ r.isLt)
  refine ⟨(⟨r.val / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr r.isLt⟩,
    ⟨r.val % n, Nat.mod_lt r.val hn_pos⟩), Fin.ext ?_⟩
  simp only [linProdFin]; have := Nat.div_add_mod r.val n; linarith

private lemma linProdFin_injective (m n : ℕ) : Function.Injective (linProdFin m n) :=
  ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨linProdFin_surjective m n, by simp⟩).injective

private lemma linProdFin_rev (m n : ℕ) (p : Fin m × Fin n) :
    (linProdFin m n p).rev = linProdFin m n (p.1.rev, p.2.rev) := by
  apply Fin.ext; simp only [linProdFin, Fin.val_rev]
  have hi : p.1.val + 1 ≤ m := p.1.isLt
  have hj : p.2.val + 1 ≤ n := p.2.isLt
  have hmn : p.1.val * n + p.2.val + 1 ≤ m * n := (linProdFin m n p).isLt
  zify [hi, hj, hmn]; ring

private lemma autCycleCount_rectGridReflLeft (m n : ℕ) :
    autCycleCount (rectGridReflLeft m n) = n * ((m + 1) / 2) := by
  let f : Fin m × Fin n → Fin ((m + 1) / 2) × Fin n := fun p ↦ (foldFin m p.1, p.2)
  have hf : Function.Surjective f := fun q ↦
    let ⟨i, hi⟩ := foldFin_surjective m q.1; ⟨(i, q.2), Prod.ext hi rfl⟩
  rw [autCycleCount_eq_of_involutive_surjective (fun p ↦ by simp) hf]
  · rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, mul_comm]
  · intro u v; simp only [f, Prod.ext_iff, rectGridReflLeft_apply, foldFin_eq_iff]; tauto

private lemma autCycleCount_rectGridReflRight (m n : ℕ) :
    autCycleCount (rectGridReflRight m n) = m * ((n + 1) / 2) := by
  let f : Fin m × Fin n → Fin m × Fin ((n + 1) / 2) := fun p ↦ (p.1, foldFin n p.2)
  have hf : Function.Surjective f := fun q ↦
    let ⟨j, hj⟩ := foldFin_surjective n q.2; ⟨(q.1, j), Prod.ext rfl hj⟩
  rw [autCycleCount_eq_of_involutive_surjective (fun p ↦ by simp) hf]
  · rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
  · intro u v; simp only [f, Prod.ext_iff, rectGridReflRight_apply, foldFin_eq_iff]; tauto

private lemma autCycleCount_rectGridRot180 (m n : ℕ) :
    autCycleCount (rectGridRot180 m n) = (m * n + 1) / 2 := by
  let f : Fin m × Fin n → Fin ((m * n + 1) / 2) := fun p ↦ foldFin (m * n) (linProdFin m n p)
  have hf : Function.Surjective f := (foldFin_surjective (m * n)).comp (linProdFin_surjective m n)
  rw [autCycleCount_eq_of_involutive_surjective (fun p ↦ by simp) hf]
  · exact Nat.card_fin _
  · intro u v
    simp only [f, foldFin_eq_iff, linProdFin_rev, (linProdFin_injective m n).eq_iff,
      rectGridRot180_apply]

private lemma two_mul_natCard_upperTriangle (n : ℕ) :
    2 * Nat.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) := by
  have hpart : Nat.card {p : Fin n × Fin n // p.1 ≤ p.2} +
      Nat.card {p : Fin n × Fin n // ¬ p.1 ≤ p.2} = n * n := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)),
      Nat.card_prod, Nat.card_fin]
  let splitUpper : {p : Fin n × Fin n // p.1 ≤ p.2} ≃
      Fin n ⊕ {p : Fin n × Fin n // ¬ p.1 ≤ p.2} :=
    { toFun := fun ⟨p, hp⟩ ↦ if heq : p.1 = p.2 then Sum.inl p.1
        else Sum.inr ⟨(p.2, p.1), not_le.mpr (lt_of_le_of_ne hp heq)⟩
      invFun := Sum.elim (fun i ↦ ⟨(i, i), le_rfl⟩) (fun ⟨p, hp⟩ ↦ ⟨(p.2, p.1), le_of_not_ge hp⟩)
      left_inv := fun ⟨p, _⟩ ↦ by
        dsimp only; split_ifs with heq
        · exact Subtype.ext (Prod.ext rfl heq)
        · rfl
      right_inv := by
        rintro (i | ⟨p, hp⟩)
        · simp
        · dsimp only [Sum.elim]; split_ifs with heq
          · exact False.elim (hp (heq ▸ le_rfl))
          · rfl }
  have hsplit : Nat.card {p : Fin n × Fin n // p.1 ≤ p.2} =
      n + Nat.card {p : Fin n × Fin n // ¬ p.1 ≤ p.2} := by
    rw [Nat.card_congr splitUpper, Nat.card_sum, Nat.card_fin]
  linarith

private lemma autCycleCount_squareGridReflDiag (n : ℕ) :
    autCycleCount (squareGridReflDiag n) = n * (n + 1) / 2 := by
  let f : Fin n × Fin n → {p : Fin n × Fin n // p.1 ≤ p.2} := fun p ↦
    if h : p.1 ≤ p.2 then ⟨p, h⟩ else ⟨(p.2, p.1), le_of_not_ge h⟩
  have hf : Function.Surjective f := fun ⟨p, hp⟩ ↦
    ⟨p, Subtype.ext (by dsimp [f]; rw [dite_eq_left hp])⟩
  rw [autCycleCount_eq_of_involutive_surjective (fun p ↦ by simp) hf]
  · have := two_mul_natCard_upperTriangle n; omega
  · intro u v
    simp only [f, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.le_def, squareGridReflDiag_apply]
    split_ifs <;> simp only <;> omega

private lemma autCycleCount_squareGridReflAntiDiag (n : ℕ) :
    autCycleCount (squareGridReflAntiDiag n) = n * (n + 1) / 2 := by
  let f : Fin n × Fin n → {p : Fin n × Fin n // p.1 ≤ p.2} := fun p ↦
    if h : p.1 ≤ p.2.rev then ⟨(p.1, p.2.rev), h⟩ else ⟨(p.2.rev, p.1), le_of_not_ge h⟩
  have hf : Function.Surjective f := fun ⟨p, hp⟩ ↦
    ⟨(p.1, p.2.rev), Subtype.ext (by dsimp [f]; simp only [Fin.rev_rev]; rw [dite_eq_left hp])⟩
  rw [autCycleCount_eq_of_involutive_surjective (fun p ↦ by simp) hf]
  · have := two_mul_natCard_upperTriangle n; omega
  · intro u v
    have := u.1.isLt; have := u.2.isLt; have := v.1.isLt; have := v.2.isLt
    simp only [f, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.le_def,
      squareGridReflAntiDiag_apply]
    simp only [Fin.val_rev]
    split_ifs <;> simp only [Fin.val_rev] <;> omega

private lemma natCard_colorings_both_rectRefl (m n k : ℕ) :
    Nat.card {c : Fin m × Fin n → Fin k //
        c ∘ rectGridReflLeft m n = c ∧ c ∘ rectGridReflRight m n = c} =
      k ^ (((m + 1) / 2) * ((n + 1) / 2)) := by
  let f : Fin m × Fin n → Fin ((m + 1) / 2) × Fin ((n + 1) / 2) :=
    fun p ↦ (foldFin m p.1, foldFin n p.2)
  have hf : Function.Surjective f := fun q ↦
    let ⟨i, hi⟩ := foldFin_surjective m q.1
    let ⟨j, hj⟩ := foldFin_surjective n q.2
    ⟨(i, j), Prod.ext hi hj⟩
  rw [natCard_colorings_of_surjective_factor hf k]
  · rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
  · intro c
    refine ⟨fun ⟨hL, hR⟩ u v huv ↦ ?_, fun h ↦ ⟨funext fun p ↦ ?_, funext fun p ↦ ?_⟩⟩
    · simp only [f, Prod.ext_iff, foldFin_eq_iff] at huv
      have h1 : c (u.1, u.2) = c (v.1, u.2) := huv.1.elim (fun hi ↦ by rw [hi])
        (fun hi ↦ by rw [← hi]; simpa using (congrFun hL u).symm)
      have h2 : c (v.1, u.2) = c (v.1, v.2) := huv.2.elim (fun hj ↦ by rw [hj])
        (fun hj ↦ by rw [← hj]; simpa using (congrFun hR (v.1, u.2)).symm)
      exact h1.trans h2
    · exact h (rectGridReflLeft m n p) p (by simp [f, foldFin_eq_iff])
    · exact h (rectGridReflRight m n p) p (by simp [f, foldFin_eq_iff])

private def diagWedgeEquiv (n : ℕ) :
    {p : Fin n × Fin n // p.1.val ≤ p.2.val ∧ p.1.val + p.2.val ≤ n - 1} ≃
      Fin ((n + 1) / 2) × Fin ((n + 2) / 2) where
  toFun p :=
    if h : p.1.2.val < (n + 2) / 2 then
      (⟨p.1.1.val, by have := p.2; omega⟩, ⟨p.1.2.val, h⟩)
    else
      (⟨n - p.1.2.val, by have := p.1.2.isLt; omega⟩,
        ⟨p.1.1.val, by have := p.1.2.isLt; have := p.2; omega⟩)
  invFun q :=
    if h : q.1.val ≤ q.2.val then
      ⟨(⟨q.1.val, by have := q.1.isLt; omega⟩,
        ⟨q.2.val, by have := q.1.isLt; have := q.2.isLt; omega⟩),
        by have := q.1.isLt; have := q.2.isLt; simp; omega⟩
    else
      ⟨(⟨q.2.val, by have := q.1.isLt; omega⟩, ⟨n - q.1.val, by have := q.1.isLt; omega⟩),
        by have := q.1.isLt; have := q.2.isLt; simp; omega⟩
  left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
    have := i.isLt; have := j.isLt; dsimp only at hij ⊢
    by_cases h1 : j.val < (n + 2) / 2 <;> simp only [h1, dite_true, dite_false]
    · rw [dite_eq_left hij.1]
    · rw [dite_eq_right (by simp; omega)]
      exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by simp; omega)))
  right_inv := fun ⟨r, s⟩ ↦ by
    have := r.isLt; have := s.isLt; dsimp only
    by_cases h1 : r.val ≤ s.val <;> simp only [h1, dite_true, dite_false]
    · rw [dite_eq_left s.isLt]
    · rw [dite_eq_right (by simp; omega)]
      exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext rfl)

private def sortPair {n : ℕ} (p : Fin n × Fin n) : Fin n × Fin n :=
  if p.1.val ≤ p.2.val then p else (p.2, p.1)

private lemma sortPair_le {n : ℕ} (p : Fin n × Fin n) :
    (sortPair p).1.val ≤ (sortPair p).2.val := by
  dsimp [sortPair]; split_ifs with h <;> simp <;> omega

private lemma natCard_colorings_reflDiag_and_rot180 (n k : ℕ) :
    Nat.card {c : Fin n × Fin n → Fin k //
        c ∘ squareGridReflDiag n = c ∧ c ∘ squareGridRot180 n = c} =
      k ^ (((n + 1) / 2) * ((n + 2) / 2)) := by
  let W := {p : Fin n × Fin n // p.1.val ≤ p.2.val ∧ p.1.val + p.2.val ≤ n - 1}
  let toW : Fin n × Fin n → W := fun p ↦
    if hq : (sortPair p).1.val + (sortPair p).2.val ≤ n - 1 then
      ⟨sortPair p, ⟨sortPair_le p, hq⟩⟩
    else
      ⟨((sortPair p).2.rev, (sortPair p).1.rev), by
        have := (sortPair p).1.isLt; have := (sortPair p).2.isLt; have := sortPair_le p
        simp only [Fin.val_rev]; omega⟩
  have htoW_surj : Function.Surjective toW := fun ⟨p, hp⟩ ↦ by
    have hsp : sortPair p = p := ite_eq_left hp.1
    refine ⟨p, ?_⟩; dsimp only [toW]; split_ifs with hq
    · exact Subtype.ext hsp
    · exfalso; rw [hsp] at hq; exact hq hp.2
  have htoW_orbit : ∀ p : Fin n × Fin n,
      (toW p).1 = p ∨ (toW p).1 = squareGridReflDiag n p ∨
        (toW p).1 = squareGridReflAntiDiag n p ∨ (toW p).1 = squareGridRot180 n p := fun p ↦ by
    dsimp only [toW, sortPair]
    by_cases h1 : p.1.val ≤ p.2.val <;> simp only [h1, ite_true, ite_false] <;> split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inr (Or.inr (Or.inr (by simp)))
  have hw_uniq : ∀ {a b p : Fin n × Fin n},
      (a = p ∨ a = squareGridReflDiag n p ∨ a = squareGridReflAntiDiag n p ∨
        a = squareGridRot180 n p) →
      (b = p ∨ b = squareGridReflDiag n p ∨ b = squareGridReflAntiDiag n p ∨
        b = squareGridRot180 n p) →
      (a.1.val ≤ a.2.val ∧ a.1.val + a.2.val ≤ n - 1) →
      (b.1.val ≤ b.2.val ∧ b.1.val + b.2.val ≤ n - 1) → a = b := by
    intro a b p ha hb hwa hwb
    have := a.1.isLt; have := a.2.isLt; have := b.1.isLt; have := b.2.isLt
    have := p.1.isLt; have := p.2.isLt
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [squareGridReflDiag_apply, squareGridReflAntiDiag_apply, squareGridRot180_apply,
        Prod.ext_iff, Fin.ext_iff, Fin.val_rev] at hwa hwb ⊢ <;> omega
  have htoW_diag : ∀ p : Fin n × Fin n, toW (squareGridReflDiag n p) = toW p := fun p ↦ by
    refine Subtype.ext (hw_uniq (p := p) ?_ (htoW_orbit p) (toW _).2 (toW p).2)
    rcases htoW_orbit (squareGridReflDiag n p) with h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr (Or.inr (by simp)))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
  have htoW_rot : ∀ p : Fin n × Fin n, toW (squareGridRot180 n p) = toW p := fun p ↦ by
    refine Subtype.ext (hw_uniq (p := p) ?_ (htoW_orbit p) (toW _).2 (toW p).2)
    rcases htoW_orbit (squareGridRot180 n p) with h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (by simp)))
    · exact Or.inr (Or.inl (by simp))
    · exact Or.inl (by simp)
  rw [natCard_colorings_of_surjective_factor htoW_surj k]
  · rw [Nat.card_congr (diagWedgeEquiv n), Nat.card_prod, Nat.card_fin, Nat.card_fin]
  · intro c
    refine ⟨fun ⟨hd, hr⟩ u v huv ↦ ?_,
      fun h ↦ ⟨funext fun p ↦ h _ p (htoW_diag p), funext fun p ↦ h _ p (htoW_rot p)⟩⟩
    have ha : c ∘ squareGridReflAntiDiag n = c := comp_eq_self_of_apply_eq hd hr fun p ↦ by simp
    have hval : ∀ p : Fin n × Fin n, c (toW p).1 = c p := fun p ↦ by
      rcases htoW_orbit p with hp | hp | hp | hp
      · rw [hp]
      · rw [hp]; exact congrFun hd p
      · rw [hp]; exact congrFun ha p
      · rw [hp]; exact congrFun hr p
    rw [← hval u, ← hval v, huv]

private lemma natCard_colorings_reflAntiDiag_and_rot180 (n k : ℕ) :
    Nat.card {c : Fin n × Fin n → Fin k //
        c ∘ squareGridReflAntiDiag n = c ∧ c ∘ squareGridRot180 n = c} =
      k ^ (((n + 1) / 2) * ((n + 2) / 2)) := by
  let τ : Fin n × Fin n → Fin n × Fin n := squareGridReflHoriz n
  let e : {c : Fin n × Fin n → Fin k //
      c ∘ squareGridReflAntiDiag n = c ∧ c ∘ squareGridRot180 n = c} ≃
    {c : Fin n × Fin n → Fin k //
      c ∘ squareGridReflDiag n = c ∧ c ∘ squareGridRot180 n = c} :=
    { toFun := fun ⟨c, ha, hr⟩ ↦ ⟨c ∘ τ,
        funext fun p ↦ by simpa [τ, Function.comp_apply] using congrFun ha (p.1, p.2.rev),
        funext fun p ↦ by simpa [τ, Function.comp_apply] using congrFun hr (p.1, p.2.rev)⟩
      invFun := fun ⟨c, hd, hr⟩ ↦ ⟨c ∘ τ,
        funext fun p ↦ by simpa [τ, Function.comp_apply] using congrFun hd (p.1, p.2.rev),
        funext fun p ↦ by simpa [τ, Function.comp_apply] using congrFun hr (p.1, p.2.rev)⟩
      left_inv := fun ⟨c, _, _⟩ ↦ Subtype.ext (funext fun p ↦ by simp [τ])
      right_inv := fun ⟨c, _, _⟩ ↦ Subtype.ext (funext fun p ↦ by simp [τ]) }
  rw [Nat.card_congr e, natCard_colorings_reflDiag_and_rot180]

private lemma natCard_compl_add {T : Type*} [Finite T] (P : T → Prop) :
    Nat.card {x : T // P x} + Nat.card {x : T // ¬ P x} = Nat.card T := by
  classical
  rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl P)]

private lemma natCard_and_not_add {T : Type*} [Finite T] (P Q : T → Prop) :
    Nat.card {x : T // P x ∧ ¬ Q x} + Nat.card {x : T // P x ∧ Q x} =
      Nat.card {x : T // P x} := by
  classical
  let e : {x : T // P x ∧ ¬ Q x} ⊕ {x : T // P x ∧ Q x} ≃ {x : T // P x} :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
      invFun := fun x ↦ if hq : Q x.1 then Sum.inr ⟨x.1, x.2, hq⟩ else Sum.inl ⟨x.1, x.2, hq⟩
      left_inv := by
        rintro (⟨x, _, hnq⟩ | ⟨x, _, hq⟩)
        · simp [hnq]
        · simp [hq]
      right_inv := fun ⟨x, _⟩ ↦ by dsimp only; split_ifs <;> rfl }
  rw [← Nat.card_sum, Nat.card_congr e]

private lemma natCard_or_of_disjoint {T : Type*} [Finite T] (P Q : T → Prop)
    (hdisj : ∀ x : T, ¬ (P x ∧ Q x)) :
    Nat.card {x : T // P x ∨ Q x} = Nat.card {x : T // P x} + Nat.card {x : T // Q x} := by
  classical
  let e : {x : T // P x} ⊕ {x : T // Q x} ≃ {x : T // P x ∨ Q x} :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun x ↦ ⟨x.1, Or.inr x.2⟩)
      invFun := fun ⟨x, h⟩ ↦ if hp : P x then Sum.inl ⟨x, hp⟩ else Sum.inr ⟨x, h.resolve_left hp⟩
      left_inv := by
        rintro (⟨x, hp⟩ | ⟨x, hq⟩)
        · simp [hp]
        · simp [show ¬ P x from fun hp ↦ hdisj x ⟨hp, hq⟩]
      right_inv := fun ⟨x, _⟩ ↦ by dsimp only; split_ifs <;> rfl }
  rw [← Nat.card_congr e, Nat.card_sum]

private lemma four_mul_distColoringOrbitCount_rectGrid_nat {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : m ≠ n) (k : ℕ) :
    4 * distColoringOrbitCount (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) k +
        k ^ (m * ((n + 1) / 2)) + k ^ (n * ((m + 1) / 2)) + k ^ ((m * n + 1) / 2) =
      k ^ (m * n) + 2 * k ^ (((m + 1) / 2) * ((n + 1) / 2)) := by
  let G := SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n
  let PL : (Fin m × Fin n → Fin k) → Prop := fun c ↦ c ∘ rectGridReflLeft m n = c
  let PR : (Fin m × Fin n → Fin k) → Prop := fun c ↦ c ∘ rectGridReflRight m n = c
  let PRot : (Fin m × Fin n → Fin k) → Prop := fun c ↦ c ∘ rectGridRot180 m n = c
  let B : (Fin m × Fin n → Fin k) → Prop := fun c ↦ PL c ∧ PR c
  have hB_rot : ∀ c, B c → PRot c := fun c ⟨hL, hR⟩ ↦
    comp_eq_self_of_apply_eq hL hR fun p ↦ by simp
  have hL_rot : ∀ c, PL c → PRot c → B c := fun c hL hRot ↦
    ⟨hL, comp_eq_self_of_apply_eq hL hRot fun p ↦ by simp⟩
  have hR_rot : ∀ c, PR c → PRot c → B c := fun c hR hRot ↦
    ⟨comp_eq_self_of_apply_eq hR hRot fun p ↦ by simp, hR⟩
  have hnot_dist : ∀ c : Fin m × Fin n → Fin k,
      ¬ G.IsDistinguishingVertexColoring c ↔
        B c ∨ ((PL c ∧ ¬ B c) ∨ ((PR c ∧ ¬ B c) ∨ (PRot c ∧ ¬ B c))) := fun c ↦ by
    rw [isDistinguishingVertexColoring_def]; push Not
    refine ⟨fun ⟨φ, hcφ, hne⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases aut_rectGrid_classification hm hn hmn φ with rfl | rfl | rfl | rfl
      · exact False.elim (hne rfl)
      · exact by_cases Or.inl (fun hnB ↦ Or.inr (Or.inl ⟨hcφ, hnB⟩))
      · exact by_cases Or.inl (fun hnB ↦ Or.inr (Or.inr (Or.inl ⟨hcφ, hnB⟩)))
      · exact by_cases Or.inl (fun hnB ↦ Or.inr (Or.inr (Or.inr ⟨hcφ, hnB⟩)))
    · rcases h with ⟨hL, _⟩ | ⟨hL, _⟩ | ⟨hR, _⟩ | ⟨hRot, _⟩
      · exact ⟨rectGridReflLeft m n, hL,
          (rectGridAut_injective hm hn).ne (by decide : (1 : Fin 4) ≠ 0)⟩
      · exact ⟨rectGridReflLeft m n, hL,
          (rectGridAut_injective hm hn).ne (by decide : (1 : Fin 4) ≠ 0)⟩
      · exact ⟨rectGridReflRight m n, hR,
          (rectGridAut_injective hm hn).ne (by decide : (2 : Fin 4) ≠ 0)⟩
      · exact ⟨rectGridRot180 m n, hRot,
          (rectGridAut_injective hm hn).ne (by decide : (3 : Fin 4) ≠ 0)⟩
  have hpart := natCard_compl_add (fun c : Fin m × Fin n → Fin k ↦
    G.IsDistinguishingVertexColoring c)
  have htot : Nat.card (Fin m × Fin n → Fin k) = k ^ (m * n) := by simp
  have hnd_eq : Nat.card {c : Fin m × Fin n → Fin k // ¬ G.IsDistinguishingVertexColoring c} =
      Nat.card {c // B c} + (Nat.card {c // PL c ∧ ¬ B c} +
        (Nat.card {c // PR c ∧ ¬ B c} + Nat.card {c // PRot c ∧ ¬ B c})) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hnot_dist),
      natCard_or_of_disjoint B _ (fun c ⟨hB, hrest⟩ ↦ by
        rcases hrest with ⟨_, hnB⟩ | ⟨_, hnB⟩ | ⟨_, hnB⟩ <;> exact hnB hB),
      natCard_or_of_disjoint (fun c ↦ PL c ∧ ¬ B c) _ (fun c ⟨⟨hL, hnB⟩, hrest⟩ ↦ by
        rcases hrest with ⟨hR, _⟩ | ⟨hRot, _⟩
        · exact hnB ⟨hL, hR⟩
        · exact hnB (hL_rot c hL hRot)),
      natCard_or_of_disjoint (fun c ↦ PR c ∧ ¬ B c) (fun c ↦ PRot c ∧ ¬ B c)
        (fun c ⟨⟨hR, hnB⟩, ⟨hRot, _⟩⟩ ↦ hnB (hR_rot c hR hRot))]
  have hPL_add : Nat.card {c // PL c ∧ ¬ B c} + Nat.card {c // B c} = Nat.card {c // PL c} := by
    rw [← Nat.card_congr (Equiv.subtypeEquivRight
      fun c ↦ (⟨And.right, fun hB ↦ ⟨hB.1, hB⟩⟩ : PL c ∧ B c ↔ B c)), natCard_and_not_add]
  have hPR_add : Nat.card {c // PR c ∧ ¬ B c} + Nat.card {c // B c} = Nat.card {c // PR c} := by
    rw [← Nat.card_congr (Equiv.subtypeEquivRight
      fun c ↦ (⟨And.right, fun hB ↦ ⟨hB.2, hB⟩⟩ : PR c ∧ B c ↔ B c)), natCard_and_not_add]
  have hPRot_add : Nat.card {c // PRot c ∧ ¬ B c} + Nat.card {c // B c} =
      Nat.card {c // PRot c} := by
    rw [← Nat.card_congr (Equiv.subtypeEquivRight
      fun c ↦ (⟨And.right, fun hB ↦ ⟨hB_rot c hB, hB⟩⟩ : PRot c ∧ B c ↔ B c)), natCard_and_not_add]
  have h4 := card_aut_mul_distColoringOrbitCount G k
  rw [card_aut_rectGrid hm hn hmn] at h4
  have cPL : Nat.card {c // PL c} = k ^ (n * ((m + 1) / 2)) := by
    rw [natCard_colorings_comp_aut_eq_pow_autCycleCount, autCycleCount_rectGridReflLeft]
  have cPR : Nat.card {c // PR c} = k ^ (m * ((n + 1) / 2)) := by
    rw [natCard_colorings_comp_aut_eq_pow_autCycleCount, autCycleCount_rectGridReflRight]
  have cPRot : Nat.card {c // PRot c} = k ^ ((m * n + 1) / 2) := by
    rw [natCard_colorings_comp_aut_eq_pow_autCycleCount, autCycleCount_rectGridRot180]
  have cB := natCard_colorings_both_rectRefl m n k
  linarith

/-- Integer formula for four times the number $\Phi_k(P_m \square P_n)$ of non-equivalent
distinguishing `Fin k`-colorings of a rectangular grid (`2 ≤ m`, `2 ≤ n`, `m ≠ n`). -/
theorem four_mul_distColoringOrbitCount_rectGrid_int {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : m ≠ n) (k : ℕ) :
    4 * (distColoringOrbitCount (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) k : ℤ) =
      (k : ℤ) ^ (m * n) - (k : ℤ) ^ (m * ((n + 1) / 2)) -
        (k : ℤ) ^ (n * ((m + 1) / 2)) - (k : ℤ) ^ ((m * n + 1) / 2) +
        2 * (k : ℤ) ^ (((m + 1) / 2) * ((n + 1) / 2)) := by
  have hnat :
      (4 * distColoringOrbitCount (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) k +
        k ^ (m * ((n + 1) / 2)) + k ^ (n * ((m + 1) / 2)) + k ^ ((m * n + 1) / 2) : ℤ) =
      (k ^ (m * n) + 2 * k ^ (((m + 1) / 2) * ((n + 1) / 2)) : ℤ) := by
    exact_mod_cast four_mul_distColoringOrbitCount_rectGrid_nat hm hn hmn k
  linarith

/-- Exact rational formula for the number $\Phi_k(P_m \square P_n)$ of non-equivalent
distinguishing `Fin k`-colorings of a rectangular grid (`2 ≤ m`, `2 ≤ n`, `m ≠ n`):
$\Phi_k(P_m \square P_n) = \frac{1}{4}(k^{mn} - k^{m \lceil n/2 \rceil} -
k^{n \lceil m/2 \rceil} - k^{\lceil mn/2 \rceil} +
2 k^{\lceil m/2 \rceil \lceil n/2 \rceil})$. -/
theorem distColoringOrbitCount_rectGrid {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ≠ n)
    (k : ℕ) :
    (distColoringOrbitCount (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) k : ℚ) =
      (1 / 4 : ℚ) * ((k : ℚ) ^ (m * n) - (k : ℚ) ^ (m * ⌈(n : ℚ) / 2⌉₊) -
        (k : ℚ) ^ (n * ⌈(m : ℚ) / 2⌉₊) - (k : ℚ) ^ ⌈(m * n : ℚ) / 2⌉₊ +
        2 * (k : ℚ) ^ (⌈(m : ℚ) / 2⌉₊ * ⌈(n : ℚ) / 2⌉₊)) := by
  have hmn_cast : (m * n : ℚ) = ((m * n : ℕ) : ℚ) := by push_cast; rfl
  rw [hmn_cast, natCeil_natCast_div_two n, natCeil_natCast_div_two m,
    natCeil_natCast_div_two (m * n)]
  have hint :
      (4 * (distColoringOrbitCount (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) k : ℤ) :
        ℚ) =
      ((k : ℤ) ^ (m * n) - (k : ℤ) ^ (m * ((n + 1) / 2)) -
        (k : ℤ) ^ (n * ((m + 1) / 2)) - (k : ℤ) ^ ((m * n + 1) / 2) +
        2 * (k : ℤ) ^ (((m + 1) / 2) * ((n + 1) / 2)) : ℚ) := by
    exact_mod_cast four_mul_distColoringOrbitCount_rectGrid_int hm hn hmn k
  push_cast at hint; linarith

private lemma eight_mul_distColoringOrbitCount_squareGrid_nat {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    8 * distColoringOrbitCount (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n) k +
        k ^ ((n ^ 2 + 1) / 2) + 2 * k ^ (n * ((n + 1) / 2)) + 2 * k ^ (n * (n + 1) / 2) =
      k ^ (n ^ 2) + 2 * k ^ (((n + 1) / 2) ^ 2) +
        2 * k ^ (((n + 1) / 2) * ((n + 2) / 2)) := by
  let G := SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n
  let R : (Fin n × Fin n → Fin k) → Prop := fun c ↦ c ∘ squareGridRot180 n = c
  let PV : (Fin n × Fin n → Fin k) → Prop := fun c ↦ c ∘ squareGridReflVert n = c
  let PH : (Fin n × Fin n → Fin k) → Prop := fun c ↦ c ∘ squareGridReflHoriz n = c
  let PD : (Fin n × Fin n → Fin k) → Prop := fun c ↦ c ∘ squareGridReflDiag n = c
  let PA : (Fin n × Fin n → Fin k) → Prop := fun c ↦ c ∘ squareGridReflAntiDiag n = c
  have hinj := squareGridAut_injective hn
  have hnot_dist : ∀ c : Fin n × Fin n → Fin k,
      ¬ G.IsDistinguishingVertexColoring c ↔
        R c ∨ ((PV c ∧ ¬ R c) ∨ ((PH c ∧ ¬ R c) ∨ ((PD c ∧ ¬ R c) ∨ (PA c ∧ ¬ R c)))) :=
    fun c ↦ by
      rw [isDistinguishingVertexColoring_def]; push Not
      refine ⟨fun ⟨φ, hcφ, hne⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases aut_squareGrid_classification hn φ with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hne rfl)
        · exact Or.inl (comp_squareGridRot180_of_rot90_or_rot270 (Or.inl hcφ))
        · exact Or.inl hcφ
        · exact Or.inl (comp_squareGridRot180_of_rot90_or_rot270 (Or.inr hcφ))
        · exact by_cases Or.inl (fun hnR ↦ Or.inr (Or.inl ⟨hcφ, hnR⟩))
        · exact by_cases Or.inl (fun hnR ↦ Or.inr (Or.inr (Or.inl ⟨hcφ, hnR⟩)))
        · exact by_cases Or.inl (fun hnR ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨hcφ, hnR⟩))))
        · exact by_cases Or.inl (fun hnR ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨hcφ, hnR⟩))))
      · rcases h with hR | ⟨hV, _⟩ | ⟨hH, _⟩ | ⟨hD, _⟩ | ⟨hA, _⟩
        · exact ⟨squareGridRot180 n, hR, hinj.ne (by decide : (2 : Fin 8) ≠ 0)⟩
        · exact ⟨squareGridReflVert n, hV, hinj.ne (by decide : (4 : Fin 8) ≠ 0)⟩
        · exact ⟨squareGridReflHoriz n, hH, hinj.ne (by decide : (5 : Fin 8) ≠ 0)⟩
        · exact ⟨squareGridReflDiag n, hD, hinj.ne (by decide : (6 : Fin 8) ≠ 0)⟩
        · exact ⟨squareGridReflAntiDiag n, hA, hinj.ne (by decide : (7 : Fin 8) ≠ 0)⟩
  have htwo_refl : ∀ {c} {i j : Fin 8} (hi : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7)
      (hj : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7), i ≠ j →
      c ∘ squareGridAut n i = c → c ∘ squareGridAut n j = c → R c := by
    intro c i j hi hj hij hci hcj
    have hmem : ∀ {idx : Fin 8}, (idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7) →
        squareGridAut n idx = squareGridReflVert n ∨
          squareGridAut n idx = squareGridReflHoriz n ∨
          squareGridAut n idx = squareGridReflDiag n ∨
          squareGridAut n idx = squareGridReflAntiDiag n := by
      rintro idx (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    exact (preservedBy_rotation_of_two_reflections (hmem hi) (hmem hj)
      (hinj.ne hij) hci hcj).2
  have hpart := natCard_compl_add (fun c : Fin n × Fin n → Fin k ↦
    G.IsDistinguishingVertexColoring c)
  have htot : Nat.card (Fin n × Fin n → Fin k) = k ^ (n ^ 2) := by simp [sq]
  have hnd_eq : Nat.card {c : Fin n × Fin n → Fin k // ¬ G.IsDistinguishingVertexColoring c} =
      Nat.card {c // R c} + (Nat.card {c // PV c ∧ ¬ R c} +
        (Nat.card {c // PH c ∧ ¬ R c} +
          (Nat.card {c // PD c ∧ ¬ R c} + Nat.card {c // PA c ∧ ¬ R c}))) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hnot_dist),
      natCard_or_of_disjoint R _ (fun c ⟨hR, hrest⟩ ↦ by
        rcases hrest with ⟨_, hnR⟩ | ⟨_, hnR⟩ | ⟨_, hnR⟩ | ⟨_, hnR⟩ <;> exact hnR hR),
      natCard_or_of_disjoint (fun c ↦ PV c ∧ ¬ R c) _ (fun c ⟨⟨hV, hnR⟩, hrest⟩ ↦ by
        rcases hrest with ⟨hH, _⟩ | ⟨hD, _⟩ | ⟨hA, _⟩
        · exact hnR (htwo_refl (i := 4) (j := 5) (by decide) (by decide) (by decide) hV hH)
        · exact hnR (htwo_refl (i := 4) (j := 6) (by decide) (by decide) (by decide) hV hD)
        · exact hnR (htwo_refl (i := 4) (j := 7) (by decide) (by decide) (by decide) hV hA)),
      natCard_or_of_disjoint (fun c ↦ PH c ∧ ¬ R c) _ (fun c ⟨⟨hH, hnR⟩, hrest⟩ ↦ by
        rcases hrest with ⟨hD, _⟩ | ⟨hA, _⟩
        · exact hnR (htwo_refl (i := 5) (j := 6) (by decide) (by decide) (by decide) hH hD)
        · exact hnR (htwo_refl (i := 5) (j := 7) (by decide) (by decide) (by decide) hH hA)),
      natCard_or_of_disjoint (fun c ↦ PD c ∧ ¬ R c) (fun c ↦ PA c ∧ ¬ R c)
        (fun c ⟨⟨hD, hnR⟩, ⟨hA, _⟩⟩ ↦
          hnR (htwo_refl (i := 6) (j := 7) (by decide) (by decide) (by decide) hD hA))]
  have hPV_add := natCard_and_not_add PV R
  have hPH_add := natCard_and_not_add PH R
  have hPD_add := natCard_and_not_add PD R
  have hPA_add := natCard_and_not_add PA R
  have h8 := card_aut_mul_distColoringOrbitCount G k
  rw [card_aut_squareGrid_boxProd hn] at h8
  have heqRot : squareGridRot180 n = rectGridRot180 n n := by
    rw [squareGridRot180_def, rectGridRot180_def]
  have heqL : squareGridReflVert n = rectGridReflLeft n n := by
    rw [squareGridReflVert_def, rectGridReflLeft_def]
  have heqR : squareGridReflHoriz n = rectGridReflRight n n := by
    rw [squareGridReflHoriz_def, rectGridReflRight_def]
  have cR : Nat.card {c // R c} = k ^ ((n ^ 2 + 1) / 2) := by
    rw [natCard_colorings_comp_aut_eq_pow_autCycleCount, heqRot, autCycleCount_rectGridRot180, sq]
  have cPV : Nat.card {c // PV c} = k ^ (n * ((n + 1) / 2)) := by
    rw [natCard_colorings_comp_aut_eq_pow_autCycleCount, heqL, autCycleCount_rectGridReflLeft]
  have cPH : Nat.card {c // PH c} = k ^ (n * ((n + 1) / 2)) := by
    rw [natCard_colorings_comp_aut_eq_pow_autCycleCount, heqR, autCycleCount_rectGridReflRight]
  have cPD : Nat.card {c // PD c} = k ^ (n * (n + 1) / 2) := by
    rw [natCard_colorings_comp_aut_eq_pow_autCycleCount, autCycleCount_squareGridReflDiag]
  have cPA : Nat.card {c // PA c} = k ^ (n * (n + 1) / 2) := by
    rw [natCard_colorings_comp_aut_eq_pow_autCycleCount, autCycleCount_squareGridReflAntiDiag]
  have cPVR : Nat.card {c // PV c ∧ R c} = k ^ (((n + 1) / 2) ^ 2) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun c ↦
      (⟨fun ⟨hV, hR⟩ ↦ ⟨by simpa [PV, heqL] using hV,
          by simpa [heqR] using (comp_eq_self_of_apply_eq hV hR
            (h := squareGridReflHoriz n) fun p ↦ by simp)⟩,
        fun ⟨hL, hRn⟩ ↦ ⟨by simpa [PV, heqL] using hL,
          comp_eq_self_of_apply_eq hL hRn (h := squareGridRot180 n) fun p ↦ by simp⟩⟩ :
        (PV c ∧ R c) ↔ c ∘ rectGridReflLeft n n = c ∧ c ∘ rectGridReflRight n n = c)),
      natCard_colorings_both_rectRefl, sq]
  have cPHR : Nat.card {c // PH c ∧ R c} = k ^ (((n + 1) / 2) ^ 2) := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun c ↦
      (⟨fun ⟨hH, hR⟩ ↦ ⟨by simpa [heqL] using (comp_eq_self_of_apply_eq hH hR
            (h := squareGridReflVert n) fun p ↦ by simp),
          by simpa [PH, heqR] using hH⟩,
        fun ⟨hL, hRn⟩ ↦ ⟨by simpa [PH, heqR] using hRn,
          comp_eq_self_of_apply_eq hL hRn (h := squareGridRot180 n) fun p ↦ by simp⟩⟩ :
        (PH c ∧ R c) ↔ c ∘ rectGridReflLeft n n = c ∧ c ∘ rectGridReflRight n n = c)),
      natCard_colorings_both_rectRefl, sq]
  have cPDR := natCard_colorings_reflDiag_and_rot180 n k
  have cPAR := natCard_colorings_reflAntiDiag_and_rot180 n k
  linarith

/-- Integer formula for eight times the number $\Phi_k(P_n \square P_n)$ of non-equivalent
distinguishing `Fin k`-colorings of `SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n`
(`2 ≤ n`). -/
theorem eight_mul_distColoringOrbitCount_squareGrid_boxProd_int {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    8 * (distColoringOrbitCount (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n) k : ℤ) =
      (k : ℤ) ^ (n ^ 2) - (k : ℤ) ^ ((n ^ 2 + 1) / 2) -
        2 * (k : ℤ) ^ (n * ((n + 1) / 2)) - 2 * (k : ℤ) ^ (n * (n + 1) / 2) +
        2 * (k : ℤ) ^ (((n + 1) / 2) ^ 2) +
        2 * (k : ℤ) ^ (((n + 1) / 2) * ((n + 2) / 2)) := by
  have hnat :
      (8 * distColoringOrbitCount (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n) k +
        k ^ ((n ^ 2 + 1) / 2) + 2 * k ^ (n * ((n + 1) / 2)) +
        2 * k ^ (n * (n + 1) / 2) : ℤ) =
      (k ^ (n ^ 2) + 2 * k ^ (((n + 1) / 2) ^ 2) +
        2 * k ^ (((n + 1) / 2) * ((n + 2) / 2)) : ℤ) := by
    exact_mod_cast eight_mul_distColoringOrbitCount_squareGrid_nat hn k
  linarith

/-- Integer formula for eight times the number $\Phi_k(P_n^2)$ of non-equivalent distinguishing
`Fin k`-colorings of `SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)` (`2 ≤ n`). -/
theorem eight_mul_distColoringOrbitCount_squareGrid_int {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    8 * (distColoringOrbitCount (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)) k : ℤ) =
      (k : ℤ) ^ (n ^ 2) - (k : ℤ) ^ ((n ^ 2 + 1) / 2) -
        2 * (k : ℤ) ^ (n * ((n + 1) / 2)) - 2 * (k : ℤ) ^ (n * (n + 1) / 2) +
        2 * (k : ℤ) ^ (((n + 1) / 2) ^ 2) +
        2 * (k : ℤ) ^ (((n + 1) / 2) * ((n + 2) / 2)) := by
  rw [Iso.distColoringOrbitCount_eq (boxPowerTwoIso (pathGraph n)) k]
  exact eight_mul_distColoringOrbitCount_squareGrid_boxProd_int hn k

/-- Exact rational formula for the number $\Phi_k(P_n \square P_n)$ of non-equivalent
distinguishing `Fin k`-colorings of `SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n`
(`2 ≤ n`):
$\Phi_k(P_n \square P_n) = \frac{1}{8}(k^{n^2} - k^{\lceil n^2/2 \rceil} -
2 k^{n \lceil n/2 \rceil} - 2 k^{n(n+1)/2} + 2 k^{\lceil n/2 \rceil^2} +
2 k^{\lceil n/2 \rceil \lceil (n+1)/2 \rceil})$. -/
theorem distColoringOrbitCount_squareGrid_boxProd {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (distColoringOrbitCount (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n) k : ℚ) =
      (1 / 8 : ℚ) * ((k : ℚ) ^ (n ^ 2) - (k : ℚ) ^ ⌈(n ^ 2 : ℚ) / 2⌉₊ -
        2 * (k : ℚ) ^ (n * ⌈(n : ℚ) / 2⌉₊) - 2 * (k : ℚ) ^ (n * (n + 1) / 2) +
        2 * (k : ℚ) ^ (⌈(n : ℚ) / 2⌉₊ ^ 2) +
        2 * (k : ℚ) ^ (⌈(n : ℚ) / 2⌉₊ * ⌈((n : ℚ) + 1) / 2⌉₊)) := by
  have hn2 : (n ^ 2 : ℚ) = ((n ^ 2 : ℕ) : ℚ) := by push_cast; rfl
  have hn1 : (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) := by push_cast; rfl
  rw [hn2, hn1, natCeil_natCast_div_two (n ^ 2), natCeil_natCast_div_two n,
    natCeil_natCast_div_two (n + 1)]
  have hint :
      (8 * (distColoringOrbitCount (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n) k : ℤ) :
        ℚ) =
      ((k : ℤ) ^ (n ^ 2) - (k : ℤ) ^ ((n ^ 2 + 1) / 2) -
        2 * (k : ℤ) ^ (n * ((n + 1) / 2)) - 2 * (k : ℤ) ^ (n * (n + 1) / 2) +
        2 * (k : ℤ) ^ (((n + 1) / 2) ^ 2) +
        2 * (k : ℤ) ^ (((n + 1) / 2) * ((n + 2) / 2)) : ℚ) := by
    exact_mod_cast eight_mul_distColoringOrbitCount_squareGrid_boxProd_int hn k
  push_cast at hint; linarith

/-- Exact rational formula for the number $\Phi_k(P_n^2)$ of non-equivalent distinguishing
`Fin k`-colorings of `SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)` (`2 ≤ n`):
$\Phi_k(P_n^2) = \frac{1}{8}(k^{n^2} - k^{\lceil n^2/2 \rceil} -
2 k^{n \lceil n/2 \rceil} - 2 k^{n(n+1)/2} + 2 k^{\lceil n/2 \rceil^2} +
2 k^{\lceil n/2 \rceil \lceil (n+1)/2 \rceil})$. -/
theorem distColoringOrbitCount_squareGrid {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (distColoringOrbitCount (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)) k : ℚ) =
      (1 / 8 : ℚ) * ((k : ℚ) ^ (n ^ 2) - (k : ℚ) ^ ⌈(n ^ 2 : ℚ) / 2⌉₊ -
        2 * (k : ℚ) ^ (n * ⌈(n : ℚ) / 2⌉₊) - 2 * (k : ℚ) ^ (n * (n + 1) / 2) +
        2 * (k : ℚ) ^ (⌈(n : ℚ) / 2⌉₊ ^ 2) +
        2 * (k : ℚ) ^ (⌈(n : ℚ) / 2⌉₊ * ⌈((n : ℚ) + 1) / 2⌉₊)) := by
  rw [Iso.distColoringOrbitCount_eq (boxPowerTwoIso (pathGraph n)) k]
  exact distColoringOrbitCount_squareGrid_boxProd hn k

end GridOrbitFormulas

/-! ### 5. Distinguishing Numbers of Grids, Recursive $\varphi_k$ Specialization, and Benchmarks -/

section GridDistinguishingAndBenchmarks

/-- Every rectangular grid `SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n` with `2 ≤ m`,
`2 ≤ n`, and `m ≠ n` has distinguishing number `2`: coloring the single corner `(0, 0)` with
color `1` and all other vertices with color `0` breaks all three non-identity automorphisms. -/
theorem distinguishingNumber_rectGrid {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ≠ n) :
    distinguishingNumber (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) = 2 := by
  have hne : Nonempty (Fin m × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  refine le_antisymm ?_ ?_
  · rw [distinguishingNumber_le_iff, isDistinguishable_iff]
    let c : Fin m × Fin n → Fin 2 := fun p ↦ if p.1.val = 0 ∧ p.2.val = 0 then 1 else 0
    refine ⟨c, ?_⟩; rw [isDistinguishingVertexColoring_def]; intro φ hφ
    have h00 := congrArg Fin.val (congrFun hφ (⟨0, by omega⟩, ⟨0, by omega⟩))
    rcases aut_rectGrid_classification hm hn hmn φ with rfl | rfl | rfl | rfl
    · rfl
    · simp only [Function.comp_apply, rectGridReflLeft_apply, c, Fin.val_rev] at h00
      split_ifs at h00 <;> simp_all; omega
    · simp only [Function.comp_apply, rectGridReflRight_apply, c, Fin.val_rev] at h00
      split_ifs at h00 <;> simp_all; omega
    · simp only [Function.comp_apply, rectGridRot180_apply, c, Fin.val_rev] at h00
      split_ifs at h00 <;> simp_all; omega
  · have hge1 := one_le_distinguishingNumber (pathGraph m □ pathGraph n)
    have hne1 : distinguishingNumber (pathGraph m □ pathGraph n) ≠ 1 := by
      rw [ne_eq, distinguishingNumber_eq_one_iff,
        (pathGraph m □ pathGraph n).isAsymmetric_iff_forall_eq_one]
      exact fun hall ↦ (rectGridAut_injective hm hn).ne (by decide : (1 : Fin 4) ≠ 0)
        (hall (rectGridReflLeft m n))
    omega

/-- Every square grid `SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` with `3 ≤ n` has
distinguishing number `2`: coloring `{(0, 0), (1, 2)}` with `1` and all remaining vertices with
`0` fixes `(0, 0)` as the unique colored corner and breaks the diagonal reflection via `(1, 2)`. -/
theorem distinguishingNumber_squareGrid_boxProd {n : ℕ} (hn : 3 ≤ n) :
    distinguishingNumber (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n) = 2 := by
  have hn2 : 2 ≤ n := by omega
  have hne : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  refine le_antisymm ?_ ?_
  · rw [distinguishingNumber_le_iff, isDistinguishable_iff]
    let c : Fin n × Fin n → Fin 2 := fun p ↦
      if (p.1.val = 0 ∧ p.2.val = 0) ∨ (p.1.val = 1 ∧ p.2.val = 2) then 1 else 0
    refine ⟨c, ?_⟩; rw [isDistinguishingVertexColoring_def]; intro φ hφ
    have h00 := congrArg Fin.val (congrFun hφ (⟨0, by omega⟩, ⟨0, by omega⟩))
    have h12 := congrArg Fin.val (congrFun hφ (⟨1, by omega⟩, ⟨2, by omega⟩))
    rcases aut_squareGrid_classification hn2 φ with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · simp only [Function.comp_apply, squareGridRot90_apply, c, Fin.val_rev] at h00
      split_ifs at h00 <;> simp_all; omega
    · simp only [Function.comp_apply, squareGridRot180_apply, c, Fin.val_rev] at h00
      split_ifs at h00 <;> simp_all; omega
    · simp only [Function.comp_apply, squareGridRot270_apply, c, Fin.val_rev] at h00
      split_ifs at h00 <;> simp_all; omega
    · simp only [Function.comp_apply, squareGridReflVert_apply, c, Fin.val_rev] at h00
      split_ifs at h00 <;> simp_all; omega
    · simp only [Function.comp_apply, squareGridReflHoriz_apply, c, Fin.val_rev] at h00
      split_ifs at h00 <;> simp_all; omega
    · simp only [Function.comp_apply, squareGridReflDiag_apply, c] at h12
      split_ifs at h12 <;> simp_all
    · simp only [Function.comp_apply, squareGridReflAntiDiag_apply, c, Fin.val_rev] at h00
      split_ifs at h00 <;> simp_all; omega
  · have hge1 := one_le_distinguishingNumber (pathGraph n □ pathGraph n)
    have hne1 : distinguishingNumber (pathGraph n □ pathGraph n) ≠ 1 := by
      rw [ne_eq, distinguishingNumber_eq_one_iff,
        (pathGraph n □ pathGraph n).isAsymmetric_iff_forall_eq_one]
      exact fun hall ↦ (squareGridAut_injective hn2).ne (by decide : (4 : Fin 8) ≠ 0)
        (hall (squareGridReflVert n))
    omega

/-- Every square grid `SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)` with `3 ≤ n` has
distinguishing number `2`. -/
theorem distinguishingNumber_squareGrid {n : ℕ} (hn : 3 ≤ n) :
    distinguishingNumber (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)) = 2 := by
  rw [Iso.distinguishingNumber_eq (boxPowerTwoIso (pathGraph n))]
  exact distinguishingNumber_squareGrid_boxProd hn

/-- The $2 \times 2$ square grid `SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 2` ($C_4$) has
distinguishing number `3`. -/
theorem distinguishingNumber_squareGrid_two_boxProd :
    distinguishingNumber (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 2) = 3 := by
  have hphi2 : distColoringOrbitCount (pathGraph 2 □ pathGraph 2) 2 = 0 := by
    have h8 := eight_mul_distColoringOrbitCount_squareGrid_boxProd_int (by decide : 2 ≤ 2) 2
    norm_num at h8; exact Nat.cast_eq_zero.mp h8
  have hphi3 : distColoringOrbitCount (pathGraph 2 □ pathGraph 2) 3 = 3 := by
    have h8 := eight_mul_distColoringOrbitCount_squareGrid_boxProd_int (by decide : 2 ≤ 2) 3
    have h3 : (distColoringOrbitCount (pathGraph 2 □ pathGraph 2) 3 : ℤ) = 3 := by
      norm_num at h8; linarith
    exact_mod_cast h3
  have hle3 : distinguishingNumber (pathGraph 2 □ pathGraph 2) ≤ 3 := by
    rw [distinguishingNumber_le_iff, isDistinguishable_iff]
    have hcard : 0 < Nat.card {c : Fin 2 × Fin 2 → Fin 3 //
        (pathGraph 2 □ pathGraph 2).IsDistinguishingVertexColoring c} := by
      rw [← card_aut_mul_distColoringOrbitCount, card_aut_squareGrid_boxProd (by decide), hphi3]
      decide
    by_contra hnone
    have hE : IsEmpty {c : Fin 2 × Fin 2 → Fin 3 //
        (pathGraph 2 □ pathGraph 2).IsDistinguishingVertexColoring c} :=
      ⟨fun x ↦ hnone ⟨x.1, x.2⟩⟩
    rw [@Nat.card_of_isEmpty _ hE] at hcard
    exact lt_irrefl 0 hcard
  have hnot2 : ¬ distinguishingNumber (pathGraph 2 □ pathGraph 2) ≤ 2 := by
    rw [distinguishingNumber_le_iff, isDistinguishable_iff]
    rintro ⟨c, hc⟩
    have hpos : 0 < Nat.card {c : Fin 2 × Fin 2 → Fin 2 //
        (pathGraph 2 □ pathGraph 2).IsDistinguishingVertexColoring c} :=
      @Nat.card_pos _ ⟨⟨c, hc⟩⟩ inferInstance
    rw [← card_aut_mul_distColoringOrbitCount, hphi2, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  omega

/-- The $2 \times 2$ square grid `SimpleGraph.boxPower 2 (SimpleGraph.pathGraph 2)` has
distinguishing number `3`. -/
theorem distinguishingNumber_squareGrid_two :
    distinguishingNumber (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph 2)) = 3 := by
  rw [Iso.distinguishingNumber_eq (boxPowerTwoIso (pathGraph 2))]
  exact distinguishingNumber_squareGrid_two_boxProd

/-- Specialization of the exact distinguishing coloring orbit recursion to rectangular grids
`SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n` (`2 ≤ m`, `2 ≤ n`, `m ≠ n`, `2 ≤ k`), with
summation starting at $D(P_m \square P_n) = 2$:
$\varphi_k(P_m \square P_n) = \Phi_k(P_m \square P_n) -
\sum_{i = 2}^{k - 1} \binom{k}{i} \varphi_i(P_m \square P_n)$. -/
theorem exactDistColoringOrbitCount_rectGrid_eq_sub_sum {m n k : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ≠ n) (hk : 2 ≤ k) :
    exactDistColoringOrbitCount (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) k =
      distColoringOrbitCount (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) k -
        ∑ i ∈ Finset.Ico 2 k, k.choose i *
          exactDistColoringOrbitCount (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) i := by
  have hD := distinguishingNumber_rectGrid hm hn hmn
  have hrec := exactDistColoringOrbitCount_eq_sub_sum
    (SimpleGraph.pathGraph m □ SimpleGraph.pathGraph n) (hD.symm ▸ hk)
  rwa [hD] at hrec

/-- Specialization of the exact distinguishing coloring orbit recursion to binary square grids
`SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n` (`3 ≤ n`, `2 ≤ k`), with summation starting
at $D(P_n \square P_n) = 2$:
$\varphi_k(P_n \square P_n) = \Phi_k(P_n \square P_n) -
\sum_{i = 2}^{k - 1} \binom{k}{i} \varphi_i(P_n \square P_n)$. -/
theorem exactDistColoringOrbitCount_squareGrid_boxProd_eq_sub_sum {n k : ℕ}
    (hn : 3 ≤ n) (hk : 2 ≤ k) :
    exactDistColoringOrbitCount (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n) k =
      distColoringOrbitCount (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n) k -
        ∑ i ∈ Finset.Ico 2 k, k.choose i *
          exactDistColoringOrbitCount (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n) i := by
  have hD := distinguishingNumber_squareGrid_boxProd hn
  have hrec := exactDistColoringOrbitCount_eq_sub_sum
    (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph n) (hD.symm ▸ hk)
  rwa [hD] at hrec

/-- Specialization of the exact distinguishing coloring orbit recursion to square grids
`SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)` (`3 ≤ n`, `2 ≤ k`), with summation starting
at $D(P_n^2) = 2$:
$\varphi_k(P_n^2) = \Phi_k(P_n^2) - \sum_{i = 2}^{k - 1} \binom{k}{i} \varphi_i(P_n^2)$. -/
theorem exactDistColoringOrbitCount_squareGrid_eq_sub_sum {n k : ℕ}
    (hn : 3 ≤ n) (hk : 2 ≤ k) :
    exactDistColoringOrbitCount (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)) k =
      distColoringOrbitCount (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)) k -
        ∑ i ∈ Finset.Ico 2 k, k.choose i *
          exactDistColoringOrbitCount (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)) i := by
  have hD := distinguishingNumber_squareGrid hn
  have hrec := exactDistColoringOrbitCount_eq_sub_sum
    (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph n)) (hD.symm ▸ hk)
  rwa [hD] at hrec

/-- Concrete evaluation $\Phi_2(P_2 \square P_3) = 10$ on the smallest non-square grid. -/
theorem distColoringOrbitCount_pathGraph_two_three_two :
    distColoringOrbitCount (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 3) 2 = 10 := by
  have h := four_mul_distColoringOrbitCount_rectGrid_int (m := 2) (n := 3)
    (by decide) (by decide) (by decide) 2
  exact_mod_cast (by norm_num at h; linarith :
    (distColoringOrbitCount (pathGraph 2 □ pathGraph 3) 2 : ℤ) = 10)

/-- Concrete evaluation $\varphi_2(P_2 \square P_3) = 10$ via the rectangular-grid recursion. -/
theorem exactDistColoringOrbitCount_pathGraph_two_three_two :
    exactDistColoringOrbitCount (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 3) 2 = 10 := by
  rw [exactDistColoringOrbitCount_rectGrid_eq_sub_sum (by decide) (by decide) (by decide)
    (by decide), distColoringOrbitCount_pathGraph_two_three_two]; simp

/-- Concrete evaluation $\varphi_3(P_2 \square P_3) = 123$ via the rectangular-grid recursion. -/
theorem exactDistColoringOrbitCount_pathGraph_two_three_three :
    exactDistColoringOrbitCount (SimpleGraph.pathGraph 2 □ SimpleGraph.pathGraph 3) 3 = 123 := by
  have h := four_mul_distColoringOrbitCount_rectGrid_int (m := 2) (n := 3)
    (by decide) (by decide) (by decide) 3
  have hphi3 : distColoringOrbitCount (pathGraph 2 □ pathGraph 3) 3 = 153 :=
    by exact_mod_cast (by norm_num at h; linarith :
      (distColoringOrbitCount (pathGraph 2 □ pathGraph 3) 3 : ℤ) = 153)
  rw [exactDistColoringOrbitCount_rectGrid_eq_sub_sum (by decide) (by decide) (by decide)
    (by decide), hphi3, show Finset.Ico 2 3 = {2} by decide, Finset.sum_singleton,
    exactDistColoringOrbitCount_pathGraph_two_three_two]; decide

/-- Concrete evaluation $\Phi_2(P_3^2) = 36$ on the $3 \times 3$ square grid. -/
theorem distColoringOrbitCount_boxPower_two_pathGraph_three_two :
    distColoringOrbitCount (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph 3)) 2 = 36 := by
  have h := eight_mul_distColoringOrbitCount_squareGrid_int (by decide : 2 ≤ 3) 2
  exact_mod_cast (by norm_num at h; linarith :
    (distColoringOrbitCount (boxPower 2 (pathGraph 3)) 2 : ℤ) = 36)

/-- Concrete evaluation $\varphi_2(P_3^2) = 36$ via the square-grid exact orbit recursion. -/
theorem exactDistColoringOrbitCount_boxPower_two_pathGraph_three_two :
    exactDistColoringOrbitCount (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph 3)) 2 = 36 := by
  rw [exactDistColoringOrbitCount_squareGrid_eq_sub_sum (by decide) (by decide),
    distColoringOrbitCount_boxPower_two_pathGraph_three_two]; simp

/-- Concrete evaluation $\varphi_3(P_3^2) = 1998$ via the square-grid exact orbit recursion. -/
theorem exactDistColoringOrbitCount_boxPower_two_pathGraph_three_three :
    exactDistColoringOrbitCount (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph 3)) 3 = 1998 := by
  have h := eight_mul_distColoringOrbitCount_squareGrid_int (by decide : 2 ≤ 3) 3
  have hphi3 : distColoringOrbitCount (boxPower 2 (pathGraph 3)) 3 = 2106 :=
    by exact_mod_cast (by norm_num at h; linarith :
      (distColoringOrbitCount (boxPower 2 (pathGraph 3)) 3 : ℤ) = 2106)
  rw [exactDistColoringOrbitCount_squareGrid_eq_sub_sum (by decide) (by decide), hphi3,
    show Finset.Ico 2 3 = {2} by decide, Finset.sum_singleton,
    exactDistColoringOrbitCount_boxPower_two_pathGraph_three_two]; decide

end GridDistinguishingAndBenchmarks

end Papers.arxiv_2108_00635
