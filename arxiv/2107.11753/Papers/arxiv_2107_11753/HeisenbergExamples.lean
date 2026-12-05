module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P G Romeo, Arjun S N, "On category of Lie
   algebras", arXiv:2107.11753, https://arxiv.org/abs/2107.11753. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Plesken
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2107_11753.CategoriesAndFunctors
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import TauCeti.Topology.Algebra.Group.Heisenberg

import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Heisenberg Group Subgroups, Topological Non-Isomorphism, and Matrix Evaluation

This module formalizes **Example 6** and **Example 7** of Section 4 (`CATEGORY OF LIE ALGEBRAS`,
lines 286–332) of Romeo and Arjun (`arXiv:2107.11753v1`), using the canonical `TauCeti`
Heisenberg group and Heisenberg Lie algebra carriers:

* **Subgroups `H₁ ≤ H₂ ≤ H₃ ≤ H₄` of `H(ℝ)`**:
  Realized on `TauCeti.HeisenbergGroup ℝ`, where paper coordinates `(a, b, c)` correspond to
  `(g.x, g.z, g.y)` in `TauCeti.HeisenbergGroup.toMatrix g = !![1, g.x, g.z; 0, 1, g.y; 0, 0, 1]`:
  `heisH1 = ⊥`, `heisH2 = TauCeti.HeisenbergGroup.zAxis`, `heisH3 = {g | g.x = 0}`, and
  `heisH4 = ⊤`.
* **Topological pairwise non-isomorphism vs. abstract `H₂ ≃* H₃` erratum**:
  We prove `IsEmpty (↥Hᵢ ≃ₜ* ↥Hⱼ)` for all `i ≠ j` (distinguishing `H₁` by triviality, `H₄` by
  non-commutativity, and `H₂ ≃ₜ ℝ` from `H₃ ≃ₜ ℝ × ℝ` by connectedness after removing a point),
  and exhibit the abstract group isomorphism `Nonempty (↥heisH2 ≃* ↥heisH3)` via
  `Module.rank ℚ ℝ = 𝔠 = Module.rank ℚ (ℝ × ℝ)`.
* **Matrix evaluation images and erratum counterexamples**:
  Over any field `F` with `[Algebra ℝ F]` (such as `ℝ` or `ℂ`), we define the canonical
  evaluation `F`-Lie homomorphisms `subgroupMatrixLieEval F H : MonoidAlgebra F H →ₗ⁅F⁆ M₃(F)`
  and `subgroupPleskenMatrixLieEval F H : pleskenLieAlgebra F H →ₗ⁅F⁆ M₃(F)`, compute their
  exact ranges and dimensions (`1, 2, 3, 4` for Example 6; `0, 1, 2, 3` for Example 7, with the
  Plesken evaluation image of `H₄` equal to `TauCeti.heisenberg F`), and prove that for `H₂ ≤ H`
  both maps have nontrivial kernels and map infinite-dimensional spaces onto finite-dimensional
  matrix Lie subalgebras.
* **Subgroup categorical objects**:
  Objects `heisLieObj1..4` in `SubgroupLieAlgObj F (TauCeti.HeisenbergGroup ℝ)` and
  `heisPleskenObj1..4` in `SubgroupPleskenInducedLieCat F (TauCeti.HeisenbergGroup ℝ)`.

## Source correspondence

- `Category_of_Lie_algebras_24th_July.tex:286-311` (Example 6):
  `heisH1`, `heisH2`, `heisH3`, `heisH4`, `heisH1_le_heisH2`, `heisH2_le_heisH3`,
  `heisH3_le_heisH4`, `heisH2MulEquiv`, `heisH3MulEquiv`, `heisH2Homeomorph`, `heisH3Homeomorph`,
  `real_not_homeomorph_prod_real`, `heisH2_not_continuousMulEquiv_heisH3`,
  `heis_topological_pairwise_nonIso`, `nonempty_heisH2_mulEquiv_heisH3`, `heisMatrixHom`,
  `subgroupMatrixAlgEval`, `subgroupMatrixLieEval`, `range_subgroupMatrixLieEval_heisH1`,
  `range_subgroupMatrixLieEval_heisH2`, `range_subgroupMatrixLieEval_heisH3`,
  `range_subgroupMatrixLieEval_heisH4`, `finrank_range_subgroupMatrixLieEval_heisH1`,
  `finrank_range_subgroupMatrixLieEval_heisH2`, `finrank_range_subgroupMatrixLieEval_heisH3`,
  `finrank_range_subgroupMatrixLieEval_heisH4`, `heisLieObj1`–`heisLieObj4`.
- `Category_of_Lie_algebras_24th_July.tex:313-332` (Example 7):
  `toMatrix_sub_inv`, `subgroupPleskenMatrixLieEval`,
  `range_subgroupPleskenMatrixLieEval_heisH1`, `range_subgroupPleskenMatrixLieEval_heisH2`,
  `range_subgroupPleskenMatrixLieEval_heisH3`, `map_subgroupPleskenMatrixLieEval_heisH4`,
  `range_subgroupPleskenMatrixLieEval_heisH4`, `finrank_range_subgroupPleskenMatrixLieEval_heisH1`,
  `finrank_range_subgroupPleskenMatrixLieEval_heisH2`,
  `finrank_range_subgroupPleskenMatrixLieEval_heisH3`,
  `finrank_range_subgroupPleskenMatrixLieEval_heisH4`, `heisPleskenObj1`–`heisPleskenObj4`,
  `subgroupMatrixLieEval_not_injective`, `subgroupPleskenMatrixLieEval_not_injective`,
  `not_finiteDimensional_pleskenLieAlgebra`, `not_finiteDimensional_monoidAlgebra`.

## Formalization Notes

- Examples 6 and 7 call `H₁, H₂, H₃, H₄` "non-isomorphic subgroups" without specifying
  topological/Lie group isomorphism: while pairwise non-isomorphic as topological groups, `H₂`
  and `H₃` are isomorphic as abstract groups (`nonempty_heisH2_mulEquiv_heisH3`).
- Examples 6 and 7 equate `L_{𝔽H_i}` and `L(H_i)` directly with `3 × 3` matrix Lie algebras
  over `F` (requiring `Algebra ℝ F`). For `H₂, H₃, H₄`, the evaluation map into `M₃(F)` has a
  nontrivial kernel (`subgroupMatrixLieEval_not_injective`,
  `subgroupPleskenMatrixLieEval_not_injective`) and maps an infinite-dimensional Lie algebra onto
  a finite-dimensional matrix subalgebra (`not_finiteDimensional_pleskenLieAlgebra`,
  `not_finiteDimensional_monoidAlgebra`).
-/

public section

namespace Papers.arxiv_2107_11753

open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Subgroups `H₁ ≤ H₂ ≤ H₃ ≤ H₄` of `H(ℝ)` -/

section Subgroups

/-- The trivial subgroup `H₁ = {I}` of `TauCeti.HeisenbergGroup ℝ`. -/
def heisH1 : Subgroup (TauCeti.HeisenbergGroup ℝ) := ⊥

/-- Membership characterization for `heisH1`. -/
@[simp] theorem mem_heisH1_iff {g : TauCeti.HeisenbergGroup ℝ} : g ∈ heisH1 ↔ g = 1 :=
  Subgroup.mem_bot

/-- Coordinate characterization of `heisH1`. -/
theorem mem_heisH1_coords {g : TauCeti.HeisenbergGroup ℝ} :
    g ∈ heisH1 ↔ g.x = 0 ∧ g.y = 0 ∧ g.z = 0 := by
  rw [mem_heisH1_iff]
  refine ⟨fun h ↦ by simp [h], fun ⟨hx, hy, hz⟩ ↦ ?_⟩
  ext <;> simp [hx, hy, hz]

/-- The central subgroup `H₂ = {(0, 0, b)}` of `TauCeti.HeisenbergGroup ℝ`, equal to `zAxis`. -/
def heisH2 : Subgroup (TauCeti.HeisenbergGroup ℝ) :=
  TauCeti.HeisenbergGroup.zAxis

/-- Membership characterization for `heisH2`. -/
@[simp] theorem mem_heisH2_iff {g : TauCeti.HeisenbergGroup ℝ} :
    g ∈ heisH2 ↔ g.x = 0 ∧ g.y = 0 :=
  TauCeti.HeisenbergGroup.mem_zAxis_iff

/-- The abelian subgroup `H₃ = {(0, c, b)}` of `TauCeti.HeisenbergGroup ℝ` consisting of
matrices with vanishing `(0, 1)` entry. -/
def heisH3 : Subgroup (TauCeti.HeisenbergGroup ℝ) where
  carrier := {g | g.x = 0}
  one_mem' := TauCeti.HeisenbergGroup.one_x
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, TauCeti.HeisenbergGroup.mul_x] at *
    linarith
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, TauCeti.HeisenbergGroup.inv_x] at *
    linarith

/-- Membership characterization for `heisH3`. -/
@[simp] theorem mem_heisH3_iff {g : TauCeti.HeisenbergGroup ℝ} : g ∈ heisH3 ↔ g.x = 0 :=
  Iff.rfl

/-- The full Heisenberg group `H₄ = H(ℝ)`. -/
def heisH4 : Subgroup (TauCeti.HeisenbergGroup ℝ) := ⊤

/-- Membership characterization for `heisH4`. -/
@[simp] theorem mem_heisH4_iff {g : TauCeti.HeisenbergGroup ℝ} : g ∈ heisH4 :=
  Subgroup.mem_top g

/-- `H₁ ≤ H₂`. -/
theorem heisH1_le_heisH2 : heisH1 ≤ heisH2 :=
  bot_le

/-- `H₂ ≤ H₃`. -/
theorem heisH2_le_heisH3 : heisH2 ≤ heisH3 := fun _ hg ↦ (mem_heisH2_iff.mp hg).1

/-- `H₃ ≤ H₄`. -/
theorem heisH3_le_heisH4 : heisH3 ≤ heisH4 :=
  le_top

/-- Strict inclusion `H₁ < H₂`. -/
theorem heisH1_lt_heisH2 : heisH1 < heisH2 := by
  refine lt_of_le_not_ge heisH1_le_heisH2 fun h ↦ ?_
  have hmem : (⟨0, 0, 1⟩ : TauCeti.HeisenbergGroup ℝ) ∈ heisH2 :=
    mem_heisH2_iff.mpr ⟨rfl, rfl⟩
  have hbot := (mem_heisH1_coords.mp (h hmem)).2.2
  norm_num at hbot

/-- Strict inclusion `H₂ < H₃`. -/
theorem heisH2_lt_heisH3 : heisH2 < heisH3 := by
  refine lt_of_le_not_ge heisH2_le_heisH3 fun h ↦ ?_
  have hmem : (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℝ) ∈ heisH3 := mem_heisH3_iff.mpr rfl
  have hy := (mem_heisH2_iff.mp (h hmem)).2
  norm_num at hy

/-- Strict inclusion `H₃ < H₄`. -/
theorem heisH3_lt_heisH4 : heisH3 < heisH4 := by
  refine lt_of_le_not_ge heisH3_le_heisH4 fun h ↦ ?_
  have hx := mem_heisH3_iff.mp (h (mem_heisH4_iff (g := ⟨1, 0, 0⟩)))
  norm_num at hx

/-- Entrywise expansion of `TauCeti.HeisenbergGroup.toMatrix g` in matrix units. -/
theorem toMatrix_eq_one_add_single {R : Type*} [CommRing R] (g : TauCeti.HeisenbergGroup R) :
    TauCeti.HeisenbergGroup.toMatrix g =
      1 + g.x • Matrix.single 0 1 1 + g.y • Matrix.single 1 2 1 +
        g.z • Matrix.single 0 2 1 := by
  ext i j
  rw [TauCeti.HeisenbergGroup.toMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- **Example 7 matrix difference formula**: for `g = (a, c, b)` in `HeisenbergGroup R`,
`toMatrix g - toMatrix g⁻¹` equals `[[0, 2a, 2b - ac], [0, 0, 2c], [0, 0, 0]]`. -/
theorem toMatrix_sub_inv {R : Type*} [CommRing R] (g : TauCeti.HeisenbergGroup R) :
    TauCeti.HeisenbergGroup.toMatrix g - TauCeti.HeisenbergGroup.toMatrix g⁻¹ =
      (2 * g.x) • Matrix.single 0 1 1 + (2 * g.z - g.x * g.y) • Matrix.single 0 2 1 +
        (2 * g.y) • Matrix.single 1 2 1 := by
  ext i j
  rw [Matrix.sub_apply, TauCeti.HeisenbergGroup.toMatrix_apply,
    TauCeti.HeisenbergGroup.toMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y,
      TauCeti.HeisenbergGroup.inv_z] <;>
    ring

end Subgroups

/-! ### Topological Pairwise Non-Isomorphism vs. Abstract `H₂ ≃* H₃` Erratum -/

section NonIsomorphism

/-- `heisH1` is a subsingleton group. -/
theorem subsingleton_heisH1 : Subsingleton ↥heisH1 := by
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  rw [mem_heisH1_iff.mp a.2, mem_heisH1_iff.mp b.2]

/-- `heisH2` is not a subsingleton. -/
theorem not_subsingleton_heisH2 : ¬ Subsingleton ↥heisH2 := by
  intro h
  have heq : (1 : ↥heisH2) = ⟨⟨0, 0, 1⟩, mem_heisH2_iff.mpr ⟨rfl, rfl⟩⟩ := h.elim _ _
  have hz := congrArg (fun g : ↥heisH2 ↦ g.1.z) heq
  norm_num at hz

/-- `heisH3` is not a subsingleton. -/
theorem not_subsingleton_heisH3 : ¬ Subsingleton ↥heisH3 := by
  intro h
  have heq : (1 : ↥heisH3) = ⟨⟨0, 0, 1⟩, mem_heisH3_iff.mpr rfl⟩ := h.elim _ _
  have hz := congrArg (fun g : ↥heisH3 ↦ g.1.z) heq
  norm_num at hz

/-- `heisH4` is not a subsingleton. -/
theorem not_subsingleton_heisH4 : ¬ Subsingleton ↥heisH4 := by
  intro h
  have heq : (1 : ↥heisH4) = ⟨⟨0, 0, 1⟩, mem_heisH4_iff⟩ := h.elim _ _
  have hz := congrArg (fun g : ↥heisH4 ↦ g.1.z) heq
  norm_num at hz

/-- `heisH2` is commutative. -/
theorem heisH2_mul_comm (a b : ↥heisH2) : a * b = b * a := by
  ext
  · simp [add_comm]
  · simp [add_comm]
  · simp [(mem_heisH2_iff.mp a.2).1, (mem_heisH2_iff.mp b.2).1, add_comm]

/-- `heisH3` is commutative. -/
theorem heisH3_mul_comm (a b : ↥heisH3) : a * b = b * a := by
  ext
  · simp [add_comm]
  · simp [add_comm]
  · simp [mem_heisH3_iff.mp a.2, mem_heisH3_iff.mp b.2, add_comm]

/-- `heisH4 = H(ℝ)` is non-abelian. -/
theorem exists_heisH4_not_comm : ∃ a b : ↥heisH4, a * b ≠ b * a := by
  refine ⟨⟨⟨1, 0, 0⟩, mem_heisH4_iff⟩, ⟨⟨0, 1, 0⟩, mem_heisH4_iff⟩, fun h ↦ ?_⟩
  have hz := congrArg (fun g : ↥heisH4 ↦ g.1.z) h
  norm_num at hz

/-- Algebraic group isomorphism `H₂ ≃* Multiplicative ℝ` sending `(0, 0, b)` to `b`. -/
def heisH2MulEquiv : ↥heisH2 ≃* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd g.1.z
  invFun r := ⟨⟨0, 0, Multiplicative.toAdd r⟩, mem_heisH2_iff.mpr ⟨rfl, rfl⟩⟩
  left_inv g := by
    obtain ⟨⟨gx, gy, gz⟩, hg⟩ := g
    obtain ⟨rfl, rfl⟩ : gx = 0 ∧ gy = 0 := mem_heisH2_iff.mp hg
    rfl
  right_inv _ := rfl
  map_mul' a b := by
    have hax := (mem_heisH2_iff.mp a.2).1
    apply Multiplicative.toAdd.injective
    simp [TauCeti.HeisenbergGroup.mul_z, hax]

/-- Algebraic group isomorphism `H₃ ≃* Multiplicative (ℝ × ℝ)` sending `(0, c, b)` to `(b, c)`. -/
def heisH3MulEquiv : ↥heisH3 ≃* Multiplicative (ℝ × ℝ) where
  toFun g := Multiplicative.ofAdd (g.1.z, g.1.y)
  invFun p := ⟨⟨0, (Multiplicative.toAdd p).2, (Multiplicative.toAdd p).1⟩, mem_heisH3_iff.mpr rfl⟩
  left_inv g := by
    obtain ⟨⟨gx, gy, gz⟩, hg⟩ := g
    obtain rfl : gx = 0 := mem_heisH3_iff.mp hg
    rfl
  right_inv _ := rfl
  map_mul' a b := by
    have hax := mem_heisH3_iff.mp a.2
    apply Multiplicative.toAdd.injective
    ext <;> simp [TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.mul_y, hax]

/-- Homeomorphism `H₂ ≃ₜ ℝ`. -/
def heisH2Homeomorph : ↥heisH2 ≃ₜ ℝ where
  toEquiv :=
    { toFun := fun g ↦ g.1.z
      invFun := fun r ↦ ⟨⟨0, 0, r⟩, mem_heisH2_iff.mpr ⟨rfl, rfl⟩⟩
      left_inv := fun g ↦ by
        obtain ⟨⟨gx, gy, gz⟩, hg⟩ := g
        obtain ⟨rfl, rfl⟩ : gx = 0 ∧ gy = 0 := mem_heisH2_iff.mp hg
        rfl
      right_inv := fun _ ↦ rfl }
  continuous_toFun := TauCeti.HeisenbergGroup.continuous_z.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [TauCeti.HeisenbergGroup.continuous_iff]
    exact ⟨continuous_const, continuous_const, continuous_id⟩

/-- Homeomorphism `H₃ ≃ₜ ℝ × ℝ`. -/
def heisH3Homeomorph : ↥heisH3 ≃ₜ ℝ × ℝ where
  toEquiv :=
    { toFun := fun g ↦ (g.1.z, g.1.y)
      invFun := fun p ↦ ⟨⟨0, p.2, p.1⟩, mem_heisH3_iff.mpr rfl⟩
      left_inv := fun g ↦ by
        obtain ⟨⟨gx, gy, gz⟩, hg⟩ := g
        obtain rfl : gx = 0 := mem_heisH3_iff.mp hg
        rfl
      right_inv := fun _ ↦ rfl }
  continuous_toFun :=
    (TauCeti.HeisenbergGroup.continuous_z.comp continuous_subtype_val).prodMk
      (TauCeti.HeisenbergGroup.continuous_y.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [TauCeti.HeisenbergGroup.continuous_iff]
    exact ⟨continuous_const, continuous_snd, continuous_fst⟩

/-- `ℝ` is not homeomorphic to `ℝ × ℝ`: removing any point disconnects `ℝ` whereas `(ℝ × ℝ) \ {p}`
remains connected. -/
theorem real_not_homeomorph_prod_real : IsEmpty (ℝ ≃ₜ ℝ × ℝ) := by
  refine ⟨fun e ↦ ?_⟩
  let x0 : ℝ := (e 0).1
  let y0 : ℝ := (e 0).2
  let p : ℝ × ℝ := e 0
  let S : Set (ℝ × ℝ) := Set.univ \ {p}
  let L : Set (ℝ × ℝ) := Set.Iio x0 ×ˢ Set.univ
  let B : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iio y0
  let R : Set (ℝ × ℝ) := Set.Ioi x0 ×ˢ Set.univ
  let T : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi y0
  have hUniv : IsConnected (Set.univ : Set ℝ) :=
    ⟨⟨0, trivial⟩, Set.ordConnected_univ.isPreconnected⟩
  have hL : IsConnected L := isConnected_Iio.prod hUniv
  have hB : IsConnected B := hUniv.prod isConnected_Iio
  have hR : IsConnected R := isConnected_Ioi.prod hUniv
  have hT : IsConnected T := hUniv.prod isConnected_Ioi
  have hLB : (L ∩ B).Nonempty := ⟨(x0 - 1, y0 - 1), by simp [L, B]⟩
  have hLBR : ((L ∪ B) ∩ R).Nonempty :=
    ⟨(x0 + 1, y0 - 1), Or.inr (by simp [B]), by simp [R]⟩
  have hLBRT : (((L ∪ B) ∪ R) ∩ T).Nonempty :=
    ⟨(x0 + 1, y0 + 1), Or.inr (by simp [R]), by simp [T]⟩
  have hUnionConn : IsConnected (((L ∪ B) ∪ R) ∪ T) :=
    ((hL.union hLB hB).union hLBR hR).union hLBRT hT
  have hSeq : ((L ∪ B) ∪ R) ∪ T = S := by
    ext ⟨x, y⟩
    simp only [L, B, R, T, S, Set.mem_union, Set.mem_prod, Set.mem_univ, Set.mem_Iio,
      Set.mem_Ioi, Set.mem_sdiff, Set.mem_singleton_iff, true_and, and_true, Prod.ext_iff]
    constructor
    · rintro (((hx | hy) | hx) | hy) ⟨hx0, hy0⟩ <;> linarith
    · intro hne
      rcases ne_or_eq x x0 with hx | rfl
      · rcases lt_or_gt_of_ne hx with hlt | hgt
        · exact Or.inl (Or.inl (Or.inl hlt))
        · exact Or.inl (Or.inr hgt)
      · have hy : y ≠ y0 := fun h ↦ hne ⟨rfl, h⟩
        rcases lt_or_gt_of_ne hy with hlt | hgt
        · exact Or.inl (Or.inl (Or.inr hlt))
        · exact Or.inr hgt
  have hSconn : IsConnected S := hSeq ▸ hUnionConn
  have hSub : S ⊆ e '' Set.Iio 0 ∪ e '' Set.Ioi 0 := by
    intro q hq
    have hqe : q ≠ e 0 := by simpa [S, p] using hq
    have hpre : e.symm q ≠ 0 := fun h ↦ hqe (by rw [← h, e.apply_symm_apply])
    rcases lt_or_gt_of_ne hpre with hlt | hgt
    · exact Or.inl ⟨e.symm q, hlt, e.apply_symm_apply q⟩
    · exact Or.inr ⟨e.symm q, hgt, e.apply_symm_apply q⟩
  have hdisj : Disjoint (e '' Set.Iio 0) (e '' Set.Ioi 0) := by
    rw [Set.disjoint_iff]
    rintro q ⟨⟨u, hu, rfl⟩, ⟨v, hv, hev⟩⟩
    have huv : u = v := e.injective hev.symm
    linarith [Set.mem_Iio.mp hu, Set.mem_Ioi.mp hv]
  have hor := hSconn.isPreconnected.subset_or_subset (e.isOpenMap _ isOpen_Iio)
    (e.isOpenMap _ isOpen_Ioi) hdisj hSub
  rcases hor with hleft | hright
  · have h1S : e 1 ∈ S := by
      simp only [S, p, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      intro h
      have h10 : (1 : ℝ) = 0 := e.injective h
      norm_num at h10
    rcases hleft h1S with ⟨t, ht, hte⟩
    have ht1 : t = 1 := e.injective hte
    linarith [Set.mem_Iio.mp ht]
  · have hm1S : e (-1) ∈ S := by
      simp only [S, p, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      intro h
      have hm10 : (-1 : ℝ) = 0 := e.injective h
      norm_num at hm10
    rcases hright hm1S with ⟨t, ht, hte⟩
    have htm1 : t = -1 := e.injective hte
    linarith [Set.mem_Ioi.mp ht]

/-- `H₂` and `H₃` are not isomorphic as topological groups (`IsEmpty (↥heisH2 ≃ₜ* ↥heisH3)`). -/
theorem heisH2_not_continuousMulEquiv_heisH3 : IsEmpty (↥heisH2 ≃ₜ* ↥heisH3) :=
  ⟨fun φ ↦ real_not_homeomorph_prod_real.elim
    ((heisH2Homeomorph.symm.trans φ.toHomeomorph).trans heisH3Homeomorph)⟩

private theorem isEmpty_continuousMulEquiv_of_subsingleton {G H : Type*} [TopologicalSpace G]
    [TopologicalSpace H] [Mul G] [Mul H] (hG : Subsingleton G) (hH : ¬ Subsingleton H) :
    IsEmpty (G ≃ₜ* H) :=
  ⟨fun φ ↦ hH ⟨fun x y ↦ by
    have hpre : φ.symm x = φ.symm y := hG.elim _ _
    simpa using congrArg φ hpre⟩⟩

private theorem isEmpty_mulEquiv_of_comm {G H : Type*} [Mul G] [Mul H]
    (hG : ∀ a b : G, a * b = b * a) (hH : ∃ a b : H, a * b ≠ b * a) :
    IsEmpty (G ≃* H) :=
  ⟨fun φ ↦ by
    rcases hH with ⟨a, b, hab⟩
    apply hab
    have hcomm : φ (φ.symm a * φ.symm b) = φ (φ.symm b * φ.symm a) :=
      congrArg φ (hG (φ.symm a) (φ.symm b))
    simpa [map_mul] using hcomm⟩

/-- **Examples 6 & 7 topological non-isomorphism**: the four subgroups `H₁, H₂, H₃, H₄` of
`TauCeti.HeisenbergGroup ℝ` are pairwise non-isomorphic as topological groups. -/
theorem heis_topological_pairwise_nonIso :
    let H : Fin 4 → Subgroup (TauCeti.HeisenbergGroup ℝ) := ![heisH1, heisH2, heisH3, heisH4]
    ∀ i j : Fin 4, i ≠ j → IsEmpty (↥(H i) ≃ₜ* ↥(H j)) := by
  intro H i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact isEmpty_continuousMulEquiv_of_subsingleton subsingleton_heisH1 not_subsingleton_heisH2
  · exact isEmpty_continuousMulEquiv_of_subsingleton subsingleton_heisH1 not_subsingleton_heisH3
  · exact isEmpty_continuousMulEquiv_of_subsingleton subsingleton_heisH1 not_subsingleton_heisH4
  · exact ⟨fun φ ↦ (isEmpty_continuousMulEquiv_of_subsingleton subsingleton_heisH1
      not_subsingleton_heisH2).elim φ.symm⟩
  · exact absurd rfl hij
  · exact heisH2_not_continuousMulEquiv_heisH3
  · exact ⟨fun φ ↦ (isEmpty_mulEquiv_of_comm heisH2_mul_comm exists_heisH4_not_comm).elim
      φ.toMulEquiv⟩
  · exact ⟨fun φ ↦ (isEmpty_continuousMulEquiv_of_subsingleton subsingleton_heisH1
      not_subsingleton_heisH3).elim φ.symm⟩
  · exact ⟨fun φ ↦ heisH2_not_continuousMulEquiv_heisH3.elim φ.symm⟩
  · exact absurd rfl hij
  · exact ⟨fun φ ↦ (isEmpty_mulEquiv_of_comm heisH3_mul_comm exists_heisH4_not_comm).elim
      φ.toMulEquiv⟩
  · exact ⟨fun φ ↦ (isEmpty_continuousMulEquiv_of_subsingleton subsingleton_heisH1
      not_subsingleton_heisH4).elim φ.symm⟩
  · exact ⟨fun φ ↦ (isEmpty_mulEquiv_of_comm heisH2_mul_comm exists_heisH4_not_comm).elim
      φ.symm.toMulEquiv⟩
  · exact ⟨fun φ ↦ (isEmpty_mulEquiv_of_comm heisH3_mul_comm exists_heisH4_not_comm).elim
      φ.symm.toMulEquiv⟩
  · exact absurd rfl hij

/-- **Examples 6 & 7 erratum witness**: as abstract groups (forgetting topology), `H₂` and `H₃`
are isomorphic, since both are `ℚ`-vector spaces of dimension continuum (`#ℝ = 𝔠`). -/
theorem nonempty_heisH2_mulEquiv_heisH3 : Nonempty (↥heisH2 ≃* ↥heisH3) := by
  have hrank : Module.rank ℚ ℝ = Module.rank ℚ (ℝ × ℝ) := by
    rw [rank_prod', Real.rank_rat_real,
      Cardinal.add_eq_self Cardinal.aleph0_le_continuum]
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_iff_rank_eq.mpr hrank
  exact ⟨(heisH2MulEquiv.trans e.toAddEquiv.toMultiplicative).trans heisH3MulEquiv.symm⟩

end NonIsomorphism

/-! ### Matrix Evaluation Maps for Examples 6 & 7 -/

section MatrixEvaluation

variable (F : Type*) [Field F] [Algebra ℝ F]

/-- The group homomorphism embedding `TauCeti.HeisenbergGroup ℝ` into `3 × 3` matrices over `F`. -/
def heisMatrixHom : TauCeti.HeisenbergGroup ℝ →* Matrix (Fin 3) (Fin 3) F :=
  (RingHom.mapMatrix (algebraMap ℝ F)).toMonoidHom.comp TauCeti.HeisenbergGroup.toMatrix

@[simp] theorem heisMatrixHom_apply (g : TauCeti.HeisenbergGroup ℝ) :
    heisMatrixHom F g = (TauCeti.HeisenbergGroup.toMatrix g).map (algebraMap ℝ F) := by
  rfl

/-- The `F`-algebra evaluation homomorphism `MonoidAlgebra F H →ₐ[F] Matrix (Fin 3) (Fin 3) F`
for any subgroup `H ≤ TauCeti.HeisenbergGroup ℝ`. -/
noncomputable def subgroupMatrixAlgEval (H : Subgroup (TauCeti.HeisenbergGroup ℝ)) :
    MonoidAlgebra F H →ₐ[F] Matrix (Fin 3) (Fin 3) F :=
  MonoidAlgebra.lift F (Matrix (Fin 3) (Fin 3) F) H ((heisMatrixHom F).comp H.subtype)

/-- The `F`-Lie algebra evaluation homomorphism
`MonoidAlgebra F H →ₗ⁅F⁆ Matrix (Fin 3) (Fin 3) F` for **Example 6**. -/
noncomputable def subgroupMatrixLieEval (H : Subgroup (TauCeti.HeisenbergGroup ℝ)) :
    MonoidAlgebra F H →ₗ⁅F⁆ Matrix (Fin 3) (Fin 3) F :=
  (subgroupMatrixAlgEval F H).toLieHom

@[simp] theorem subgroupMatrixLieEval_single (H : Subgroup (TauCeti.HeisenbergGroup ℝ))
    (g : H) (c : F) :
    subgroupMatrixLieEval F H (MonoidAlgebra.single g c) = c • heisMatrixHom F g.1 := by
  change (subgroupMatrixAlgEval F H) (MonoidAlgebra.single g c) = _
  rw [subgroupMatrixAlgEval, MonoidAlgebra.lift_single]
  rfl

/-- Evaluation formula for `subgroupMatrixLieEval` on an element `g : H`. -/
theorem subgroupMatrixLieEval_single_expansion (H : Subgroup (TauCeti.HeisenbergGroup ℝ))
    (g : H) (c : F) :
    subgroupMatrixLieEval F H (MonoidAlgebra.single g c) =
      c • (1 + algebraMap ℝ F g.1.x • Matrix.single 0 1 1 +
        algebraMap ℝ F g.1.y • Matrix.single 1 2 1 +
        algebraMap ℝ F g.1.z • Matrix.single 0 2 1) := by
  rw [subgroupMatrixLieEval_single, heisMatrixHom_apply, toMatrix_eq_one_add_single]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

/-- The `F`-Lie algebra evaluation homomorphism restricted to the Plesken Lie algebra
`MonoidAlgebra.pleskenLieAlgebra F H →ₗ⁅F⁆ Matrix (Fin 3) (Fin 3) F` for **Example 7**. -/
noncomputable def subgroupPleskenMatrixLieEval (H : Subgroup (TauCeti.HeisenbergGroup ℝ)) :
    MonoidAlgebra.pleskenLieAlgebra F H →ₗ⁅F⁆ Matrix (Fin 3) (Fin 3) F :=
  (subgroupMatrixLieEval F H).comp (MonoidAlgebra.pleskenLieAlgebra F H).incl

@[simp] theorem subgroupPleskenMatrixLieEval_gen (H : Subgroup (TauCeti.HeisenbergGroup ℝ))
    (g : H) :
    subgroupPleskenMatrixLieEval F H
        ⟨MonoidAlgebra.pleskenGen F H g, MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g⟩ =
      algebraMap ℝ F (2 * g.1.x) • Matrix.single 0 1 1 +
        algebraMap ℝ F (2 * g.1.z - g.1.x * g.1.y) • Matrix.single 0 2 1 +
        algebraMap ℝ F (2 * g.1.y) • Matrix.single 1 2 1 := by
  change subgroupMatrixLieEval F H (MonoidAlgebra.pleskenGen F H g) = _
  rw [MonoidAlgebra.pleskenGen_def, map_sub, subgroupMatrixLieEval_single,
    subgroupMatrixLieEval_single, one_smul, one_smul, heisMatrixHom_apply, heisMatrixHom_apply,
    Subgroup.coe_inv]
  ext i j
  have hsub := congrFun (congrFun (toMatrix_sub_inv g.1) i) j
  rw [Matrix.sub_apply] at hsub
  simp only [Matrix.sub_apply, Matrix.map_apply, ← map_sub]
  rw [hsub]
  fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]

end MatrixEvaluation

private theorem finrank_eq_of_coord_retract (F : Type*) [Field F] {n : ℕ}
    (T : Set (Matrix (Fin 3) (Fin 3) F))
    (proj : Matrix (Fin 3) (Fin 3) F →ₗ[F] (Fin n → F))
    (emb : (Fin n → F) →ₗ[F] Matrix (Fin 3) (Fin 3) F)
    (hemb_mem : ∀ v : Fin n → F, emb v ∈ Submodule.span F T)
    (hleft_gen : ∀ u ∈ T, emb (proj u) = u)
    (hright : ∀ v : Fin n → F, proj (emb v) = v) :
    Module.finrank F (Submodule.span F T) = n := by
  let S : Submodule F (Matrix (Fin 3) (Fin 3) F) := Submodule.span F T
  have hleft_all : ∀ M ∈ S, emb (proj M) = M := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem u hu => exact hleft_gen u hu
    | zero => simp
    | add a b _ _ iha ihb => simp [iha, ihb]
    | smul r a _ iha => simp [iha]
  let e : S ≃ₗ[F] (Fin n → F) :=
    { toFun := fun M ↦ proj M.1
      map_add' := fun A B ↦ map_add proj A.1 B.1
      map_smul' := fun r A ↦ map_smul proj r A.1
      invFun := fun v ↦ ⟨emb v, hemb_mem v⟩
      left_inv := fun ⟨M, hM⟩ ↦ Subtype.ext (hleft_all M hM)
      right_inv := hright }
  exact e.finrank_eq.trans (Module.finrank_fin_fun F)

/-! ### Exact Matrix Ranges and Dimensions for Example 6 -/

section ExampleSix

variable (F : Type*) [Field F] [Algebra ℝ F]

/-- **Example 6 (`H₁`)**: the matrix evaluation range of `L_{𝔽H₁}` is the span of `1`,
corresponding to scalar `3 × 3` matrices `{λ • I}`. -/
theorem range_subgroupMatrixLieEval_heisH1 :
    LinearMap.range (subgroupMatrixLieEval F heisH1).toLinearMap =
      Submodule.span F {(1 : Matrix (Fin 3) (Fin 3) F)} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    change subgroupMatrixLieEval F heisH1 x ∈ _
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | single g c =>
      have hg1 : g.1 = 1 := mem_heisH1_iff.mp g.2
      rw [subgroupMatrixLieEval_single_expansion, hg1]
      simp only [TauCeti.HeisenbergGroup.one_x, TauCeti.HeisenbergGroup.one_y,
        TauCeti.HeisenbergGroup.one_z, map_zero, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le]
    rintro _ rfl
    refine ⟨MonoidAlgebra.single 1 1, ?_⟩
    change subgroupMatrixLieEval F heisH1 (MonoidAlgebra.single 1 1) = 1
    rw [subgroupMatrixLieEval_single_expansion]
    simp

/-- **Example 6 (`H₂`)**: the matrix evaluation range of `L_{𝔽H₂}` equals the `2`-dimensional
subspace spanned by `I` and `E₀₂`. -/
theorem range_subgroupMatrixLieEval_heisH2 :
    LinearMap.range (subgroupMatrixLieEval F heisH2).toLinearMap =
      Submodule.span F {(1 : Matrix (Fin 3) (Fin 3) F), Matrix.single 0 2 1} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    change subgroupMatrixLieEval F heisH2 x ∈ _
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | single g c =>
      obtain ⟨hx, hy⟩ := mem_heisH2_iff.mp g.2
      rw [subgroupMatrixLieEval_single_expansion, hx, hy]
      simp only [map_zero, zero_smul, add_zero, smul_add]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  · rw [Submodule.span_le]
    rintro M (rfl | rfl)
    · refine ⟨MonoidAlgebra.single 1 1, ?_⟩
      change subgroupMatrixLieEval F heisH2 (MonoidAlgebra.single 1 1) = 1
      rw [subgroupMatrixLieEval_single_expansion]
      simp
    · let g1 : ↥heisH2 := ⟨⟨0, 0, 1⟩, mem_heisH2_iff.mpr ⟨rfl, rfl⟩⟩
      refine ⟨MonoidAlgebra.single g1 1 - MonoidAlgebra.single 1 1, ?_⟩
      change subgroupMatrixLieEval F heisH2 (MonoidAlgebra.single g1 1 - MonoidAlgebra.single 1 1) =
        Matrix.single 0 2 1
      rw [map_sub, subgroupMatrixLieEval_single_expansion, subgroupMatrixLieEval_single_expansion]
      simp [g1]

/-- **Example 6 (`H₃`)**: the matrix evaluation range of `L_{𝔽H₃}` equals the `3`-dimensional
subspace spanned by `I`, `E₀₂`, and `E₁₂`. -/
theorem range_subgroupMatrixLieEval_heisH3 :
    LinearMap.range (subgroupMatrixLieEval F heisH3).toLinearMap =
      Submodule.span F
        {(1 : Matrix (Fin 3) (Fin 3) F), Matrix.single 0 2 1, Matrix.single 1 2 1} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    change subgroupMatrixLieEval F heisH3 x ∈ _
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | single g c =>
      have hx := mem_heisH3_iff.mp g.2
      rw [subgroupMatrixLieEval_single_expansion, hx]
      simp only [map_zero, zero_smul, add_zero, smul_add]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro M (rfl | rfl | rfl)
    · refine ⟨MonoidAlgebra.single 1 1, ?_⟩
      change subgroupMatrixLieEval F heisH3 (MonoidAlgebra.single 1 1) = 1
      rw [subgroupMatrixLieEval_single_expansion]
      simp
    · let g02 : ↥heisH3 := ⟨⟨0, 0, 1⟩, mem_heisH3_iff.mpr rfl⟩
      refine ⟨MonoidAlgebra.single g02 1 - MonoidAlgebra.single 1 1, ?_⟩
      change subgroupMatrixLieEval F heisH3
        (MonoidAlgebra.single g02 1 - MonoidAlgebra.single 1 1) = Matrix.single 0 2 1
      rw [map_sub, subgroupMatrixLieEval_single_expansion, subgroupMatrixLieEval_single_expansion]
      simp [g02]
    · let g12 : ↥heisH3 := ⟨⟨0, 1, 0⟩, mem_heisH3_iff.mpr rfl⟩
      refine ⟨MonoidAlgebra.single g12 1 - MonoidAlgebra.single 1 1, ?_⟩
      change subgroupMatrixLieEval F heisH3
        (MonoidAlgebra.single g12 1 - MonoidAlgebra.single 1 1) = Matrix.single 1 2 1
      rw [map_sub, subgroupMatrixLieEval_single_expansion, subgroupMatrixLieEval_single_expansion]
      simp [g12]

/-- **Example 6 (`H₄`)**: the matrix evaluation range of `L_{𝔽H₄}` equals the `4`-dimensional
subspace spanned by `I`, `E₀₁`, `E₀₂`, and `E₁₂` (upper-triangular matrices with equal diagonal
entries). -/
theorem range_subgroupMatrixLieEval_heisH4 :
    LinearMap.range (subgroupMatrixLieEval F heisH4).toLinearMap =
      Submodule.span F
        {(1 : Matrix (Fin 3) (Fin 3) F), Matrix.single 0 1 1, Matrix.single 0 2 1,
          Matrix.single 1 2 1} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    change subgroupMatrixLieEval F heisH4 x ∈ _
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | single g c =>
      rw [subgroupMatrixLieEval_single_expansion]
      simp only [smul_add]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro M (rfl | rfl | rfl | rfl)
    · refine ⟨MonoidAlgebra.single 1 1, ?_⟩
      change subgroupMatrixLieEval F heisH4 (MonoidAlgebra.single 1 1) = 1
      rw [subgroupMatrixLieEval_single_expansion]
      simp
    · let g01 : ↥heisH4 := ⟨⟨1, 0, 0⟩, mem_heisH4_iff⟩
      refine ⟨MonoidAlgebra.single g01 1 - MonoidAlgebra.single 1 1, ?_⟩
      change subgroupMatrixLieEval F heisH4
        (MonoidAlgebra.single g01 1 - MonoidAlgebra.single 1 1) = Matrix.single 0 1 1
      rw [map_sub, subgroupMatrixLieEval_single_expansion, subgroupMatrixLieEval_single_expansion]
      simp [g01]
    · let g02 : ↥heisH4 := ⟨⟨0, 0, 1⟩, mem_heisH4_iff⟩
      refine ⟨MonoidAlgebra.single g02 1 - MonoidAlgebra.single 1 1, ?_⟩
      change subgroupMatrixLieEval F heisH4
        (MonoidAlgebra.single g02 1 - MonoidAlgebra.single 1 1) = Matrix.single 0 2 1
      rw [map_sub, subgroupMatrixLieEval_single_expansion, subgroupMatrixLieEval_single_expansion]
      simp [g02]
    · let g12 : ↥heisH4 := ⟨⟨0, 1, 0⟩, mem_heisH4_iff⟩
      refine ⟨MonoidAlgebra.single g12 1 - MonoidAlgebra.single 1 1, ?_⟩
      change subgroupMatrixLieEval F heisH4
        (MonoidAlgebra.single g12 1 - MonoidAlgebra.single 1 1) = Matrix.single 1 2 1
      rw [map_sub, subgroupMatrixLieEval_single_expansion, subgroupMatrixLieEval_single_expansion]
      simp [g12]

/-- Dimension `1` of the **Example 6 (`H₁`)** matrix evaluation image. -/
theorem finrank_range_subgroupMatrixLieEval_heisH1 :
    Module.finrank F (LinearMap.range (subgroupMatrixLieEval F heisH1).toLinearMap) = 1 := by
  rw [range_subgroupMatrixLieEval_heisH1]
  exact finrank_span_singleton (one_ne_zero : (1 : Matrix (Fin 3) (Fin 3) F) ≠ 0)

/-- Dimension `2` of the **Example 6 (`H₂`)** matrix evaluation image. -/
theorem finrank_range_subgroupMatrixLieEval_heisH2 :
    Module.finrank F (LinearMap.range (subgroupMatrixLieEval F heisH2).toLinearMap) = 2 := by
  rw [range_subgroupMatrixLieEval_heisH2]
  refine finrank_eq_of_coord_retract F
    {(1 : Matrix (Fin 3) (Fin 3) F), Matrix.single (0 : Fin 3) 2 1}
    { toFun := fun M ↦ ![M 0 0, M 0 2]
      map_add' := fun A B ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun r A ↦ by ext k; fin_cases k <;> simp }
    { toFun := fun v ↦ v 0 • 1 + v 1 • Matrix.single 0 2 1
      map_add' := fun u v ↦ by simp [add_smul]; abel
      map_smul' := fun r v ↦ by simp [smul_add, mul_smul] }
    (fun v ↦ Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (by rintro u (rfl | rfl) <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp)
    (fun v ↦ by ext k; fin_cases k <;> simp)

/-- Dimension `3` of the **Example 6 (`H₃`)** matrix evaluation image. -/
theorem finrank_range_subgroupMatrixLieEval_heisH3 :
    Module.finrank F (LinearMap.range (subgroupMatrixLieEval F heisH3).toLinearMap) = 3 := by
  rw [range_subgroupMatrixLieEval_heisH3]
  refine finrank_eq_of_coord_retract F
    {(1 : Matrix (Fin 3) (Fin 3) F), Matrix.single (0 : Fin 3) 2 1, Matrix.single 1 2 1}
    { toFun := fun M ↦ ![M 0 0, M 0 2, M 1 2]
      map_add' := fun A B ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun r A ↦ by ext k; fin_cases k <;> simp }
    { toFun := fun v ↦ v 0 • 1 + v 1 • Matrix.single 0 2 1 + v 2 • Matrix.single 1 2 1
      map_add' := fun u v ↦ by simp [add_smul]; abel
      map_smul' := fun r v ↦ by simp [smul_add, mul_smul] }
    (fun v ↦ Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (by rintro u (rfl | rfl | rfl) <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp)
    (fun v ↦ by ext k; fin_cases k <;> simp)

/-- Dimension `4` of the **Example 6 (`H₄`)** matrix evaluation image. -/
theorem finrank_range_subgroupMatrixLieEval_heisH4 :
    Module.finrank F (LinearMap.range (subgroupMatrixLieEval F heisH4).toLinearMap) = 4 := by
  rw [range_subgroupMatrixLieEval_heisH4]
  refine finrank_eq_of_coord_retract F
    {(1 : Matrix (Fin 3) (Fin 3) F), Matrix.single (0 : Fin 3) 1 1, Matrix.single 0 2 1,
      Matrix.single 1 2 1}
    { toFun := fun M ↦ ![M 0 0, M 0 1, M 0 2, M 1 2]
      map_add' := fun A B ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun r A ↦ by ext k; fin_cases k <;> simp }
    { toFun := fun v ↦ v 0 • 1 + v 1 • Matrix.single 0 1 1 + v 2 • Matrix.single 0 2 1 +
        v 3 • Matrix.single 1 2 1
      map_add' := fun u v ↦ by simp [add_smul]; abel
      map_smul' := fun r v ↦ by simp [smul_add, mul_smul] }
    (fun v ↦ Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (by rintro u (rfl | rfl | rfl | rfl) <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp)
    (fun v ↦ by ext k; fin_cases k <;> simp)

/-- First object (`H₁`) in the **Example 6** subgroup category
`SubgroupLieAlgObj F (TauCeti.HeisenbergGroup ℝ)`. -/
def heisLieObj1 : SubgroupLieAlgObj F (TauCeti.HeisenbergGroup ℝ) := ⟨heisH1⟩

/-- Second object (`H₂`) in the **Example 6** subgroup category. -/
def heisLieObj2 : SubgroupLieAlgObj F (TauCeti.HeisenbergGroup ℝ) := ⟨heisH2⟩

/-- Third object (`H₃`) in the **Example 6** subgroup category. -/
def heisLieObj3 : SubgroupLieAlgObj F (TauCeti.HeisenbergGroup ℝ) := ⟨heisH3⟩

/-- Fourth object (`H₄`) in the **Example 6** subgroup category. -/
def heisLieObj4 : SubgroupLieAlgObj F (TauCeti.HeisenbergGroup ℝ) := ⟨heisH4⟩

end ExampleSix

/-! ### Exact Matrix Ranges and Dimensions for Example 7 -/

section ExampleSeven

variable (F : Type*) [Field F]

section WithRealAlgebra

variable [Algebra ℝ F]

private theorem two_ne_zero_of_algebra_real : (2 : F) ≠ 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
  exact two_ne_zero

/-- **Example 7 (`H₁`)**: the matrix evaluation range of `L(H₁)` is `{0}`. -/
theorem range_subgroupPleskenMatrixLieEval_heisH1 :
    LinearMap.range (subgroupPleskenMatrixLieEval F heisH1).toLinearMap = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  change subgroupMatrixLieEval F heisH1 x = 0
  rw [MonoidAlgebra.mem_pleskenLieAlgebra_iff] at hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨g, rfl⟩
    have hg : subgroupPleskenMatrixLieEval F heisH1
        ⟨MonoidAlgebra.pleskenGen F heisH1 g, MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g⟩ =
        subgroupMatrixLieEval F heisH1 (MonoidAlgebra.pleskenGen F heisH1 g) := rfl
    rw [← hg, subgroupPleskenMatrixLieEval_gen]
    obtain ⟨h1, h2, h3⟩ := mem_heisH1_coords.mp g.2
    simp [h1, h2, h3]
  | zero => simp
  | add _ _ _ _ iha ihb => rw [map_add, iha, ihb, add_zero]
  | smul c _ _ iha => rw [map_smul, iha, smul_zero]

/-- **Example 7 (`H₂`)**: the matrix evaluation range of `L(H₂)` is `F ∙ E₀₂`. -/
theorem range_subgroupPleskenMatrixLieEval_heisH2 :
    LinearMap.range (subgroupPleskenMatrixLieEval F heisH2).toLinearMap =
      F ∙ (Matrix.single (0 : Fin 3) 2 (1 : F)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    change subgroupMatrixLieEval F heisH2 x ∈ _
    rw [MonoidAlgebra.mem_pleskenLieAlgebra_iff] at hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨g, rfl⟩
      have hg : subgroupPleskenMatrixLieEval F heisH2
          ⟨MonoidAlgebra.pleskenGen F heisH2 g, MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g⟩ =
          subgroupMatrixLieEval F heisH2 (MonoidAlgebra.pleskenGen F heisH2 g) := rfl
      rw [← hg, subgroupPleskenMatrixLieEval_gen]
      obtain ⟨hx0, hy0⟩ := mem_heisH2_iff.mp g.2
      rw [hx0, hy0]
      simp only [mul_zero, sub_zero, map_zero, zero_smul, zero_add, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | smul c _ _ iha => rw [map_smul]; exact Submodule.smul_mem _ c iha
  · rw [Submodule.span_singleton_le_iff_mem]
    let g1 : ↥heisH2 := ⟨⟨0, 0, 1⟩, mem_heisH2_iff.mpr ⟨rfl, rfl⟩⟩
    refine ⟨(2 : F)⁻¹ • ⟨MonoidAlgebra.pleskenGen F heisH2 g1,
      MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g1⟩, ?_⟩
    rw [LieHom.coe_toLinearMap, map_smul, subgroupPleskenMatrixLieEval_gen]
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_algebra_real F
    simp [g1, map_ofNat, inv_mul_cancel₀ h2]

/-- **Example 7 (`H₃`)**: the matrix evaluation range of `L(H₃)` is `span {E₀₂, E₁₂}`. -/
theorem range_subgroupPleskenMatrixLieEval_heisH3 :
    LinearMap.range (subgroupPleskenMatrixLieEval F heisH3).toLinearMap =
      Submodule.span F {(Matrix.single (0 : Fin 3) 2 (1 : F)), Matrix.single 1 2 1} := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    change subgroupMatrixLieEval F heisH3 x ∈ _
    rw [MonoidAlgebra.mem_pleskenLieAlgebra_iff] at hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨g, rfl⟩
      have hg : subgroupPleskenMatrixLieEval F heisH3
          ⟨MonoidAlgebra.pleskenGen F heisH3 g, MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g⟩ =
          subgroupMatrixLieEval F heisH3 (MonoidAlgebra.pleskenGen F heisH3 g) := rfl
      rw [← hg, subgroupPleskenMatrixLieEval_gen]
      have hx0 := mem_heisH3_iff.mp g.2
      rw [hx0]
      simp only [mul_zero, zero_mul, sub_zero, map_zero, zero_smul, zero_add]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | smul c _ _ iha => rw [map_smul]; exact Submodule.smul_mem _ c iha
  · have h2 : (2 : F) ≠ 0 := two_ne_zero_of_algebra_real F
    rw [Submodule.span_le]
    rintro M (rfl | rfl)
    · let g02 : ↥heisH3 := ⟨⟨0, 0, 1⟩, mem_heisH3_iff.mpr rfl⟩
      refine ⟨(2 : F)⁻¹ • ⟨MonoidAlgebra.pleskenGen F heisH3 g02,
        MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g02⟩, ?_⟩
      rw [LieHom.coe_toLinearMap, map_smul, subgroupPleskenMatrixLieEval_gen]
      simp [g02, map_ofNat, inv_mul_cancel₀ h2]
    · let g12 : ↥heisH3 := ⟨⟨0, 1, 0⟩, mem_heisH3_iff.mpr rfl⟩
      refine ⟨(2 : F)⁻¹ • ⟨MonoidAlgebra.pleskenGen F heisH3 g12,
        MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g12⟩, ?_⟩
      rw [LieHom.coe_toLinearMap, map_smul, subgroupPleskenMatrixLieEval_gen]
      simp [g12, map_ofNat, inv_mul_cancel₀ h2]

/-- **Example 7 (`H₄`)** submodule range characterization. -/
theorem range_subgroupPleskenMatrixLieEval_heisH4 :
    LinearMap.range (subgroupPleskenMatrixLieEval F heisH4).toLinearMap =
      (TauCeti.heisenberg F).toSubmodule := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    change subgroupMatrixLieEval F heisH4 x ∈ (TauCeti.heisenberg F).toSubmodule
    rw [MonoidAlgebra.mem_pleskenLieAlgebra_iff] at hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨g, rfl⟩
      have hg : subgroupPleskenMatrixLieEval F heisH4
          ⟨MonoidAlgebra.pleskenGen F heisH4 g,
            MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g⟩ =
          subgroupMatrixLieEval F heisH4 (MonoidAlgebra.pleskenGen F heisH4 g) := rfl
      rw [← hg, subgroupPleskenMatrixLieEval_gen]
      have hX : Matrix.single (0 : Fin 3) 1 (1 : F) ∈ (TauCeti.heisenberg F).toSubmodule := by
        rw [← TauCeti.coe_heisenbergX]; exact (TauCeti.heisenbergX F).2
      have hY : Matrix.single (1 : Fin 3) 2 (1 : F) ∈ (TauCeti.heisenberg F).toSubmodule := by
        rw [← TauCeti.coe_heisenbergY]; exact (TauCeti.heisenbergY F).2
      have hZ : Matrix.single (0 : Fin 3) 2 (1 : F) ∈ (TauCeti.heisenberg F).toSubmodule := by
        rw [← TauCeti.coe_heisenbergZ]; exact (TauCeti.heisenbergZ F).2
      exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ hX) (Submodule.smul_mem _ _ hZ))
        (Submodule.smul_mem _ _ hY)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ iha ihb => rw [map_add]; exact Submodule.add_mem _ iha ihb
    | smul c _ _ iha => rw [map_smul]; exact Submodule.smul_mem _ c iha
  · intro M hM
    have hM' : (⟨M, hM⟩ : TauCeti.heisenberg F) =
        M 0 1 • TauCeti.heisenbergX F + M 1 2 • TauCeti.heisenbergY F +
          M 0 2 • TauCeti.heisenbergZ F :=
      TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ ⟨M, hM⟩
    have hMval : M = M 0 1 • Matrix.single 0 1 1 + M 1 2 • Matrix.single 1 2 1 +
        M 0 2 • Matrix.single 0 2 1 := by
      have hc := congrArg (fun u : TauCeti.heisenberg F ↦ (u : Matrix (Fin 3) (Fin 3) F)) hM'
      simpa only [AddMemClass.coe_add, SetLike.val_smul, TauCeti.coe_heisenbergX,
        TauCeti.coe_heisenbergY, TauCeti.coe_heisenbergZ] using hc
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_algebra_real F
    let g01 : ↥heisH4 := ⟨⟨1, 0, 0⟩, mem_heisH4_iff⟩
    let g12 : ↥heisH4 := ⟨⟨0, 1, 0⟩, mem_heisH4_iff⟩
    let g02 : ↥heisH4 := ⟨⟨0, 0, 1⟩, mem_heisH4_iff⟩
    have h01 : Matrix.single (0 : Fin 3) 1 (1 : F) ∈
        LinearMap.range (subgroupPleskenMatrixLieEval F heisH4).toLinearMap := by
      refine ⟨(2 : F)⁻¹ • ⟨MonoidAlgebra.pleskenGen F heisH4 g01,
        MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g01⟩, ?_⟩
      rw [LieHom.coe_toLinearMap, map_smul, subgroupPleskenMatrixLieEval_gen]
      simp [g01, map_ofNat, inv_mul_cancel₀ h2]
    have h12 : Matrix.single (1 : Fin 3) 2 (1 : F) ∈
        LinearMap.range (subgroupPleskenMatrixLieEval F heisH4).toLinearMap := by
      refine ⟨(2 : F)⁻¹ • ⟨MonoidAlgebra.pleskenGen F heisH4 g12,
        MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g12⟩, ?_⟩
      rw [LieHom.coe_toLinearMap, map_smul, subgroupPleskenMatrixLieEval_gen]
      simp [g12, map_ofNat, inv_mul_cancel₀ h2]
    have h02 : Matrix.single (0 : Fin 3) 2 (1 : F) ∈
        LinearMap.range (subgroupPleskenMatrixLieEval F heisH4).toLinearMap := by
      refine ⟨(2 : F)⁻¹ • ⟨MonoidAlgebra.pleskenGen F heisH4 g02,
        MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g02⟩, ?_⟩
      rw [LieHom.coe_toLinearMap, map_smul, subgroupPleskenMatrixLieEval_gen]
      simp [g02, map_ofNat, inv_mul_cancel₀ h2]
    rw [hMval]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ h01) (Submodule.smul_mem _ _ h12))
      (Submodule.smul_mem _ _ h02)

/-- **Example 7 (`H₄`)**: as a Lie subalgebra of `Matrix (Fin 3) (Fin 3) F`, the matrix
evaluation image of `L(H₄)` equals the canonical three-dimensional Heisenberg Lie algebra
`TauCeti.heisenberg F`. -/
theorem map_subgroupPleskenMatrixLieEval_heisH4 :
    (⊤ : LieSubalgebra F (MonoidAlgebra.pleskenLieAlgebra F heisH4)).map
        (subgroupPleskenMatrixLieEval F heisH4) = TauCeti.heisenberg F := by
  ext M
  rw [LieSubalgebra.mem_map]
  refine ⟨fun ⟨x, _, hx⟩ ↦ ?_, fun hM ↦ ?_⟩
  · have hmem : M ∈ LinearMap.range (subgroupPleskenMatrixLieEval F heisH4).toLinearMap :=
      ⟨x, hx⟩
    rw [range_subgroupPleskenMatrixLieEval_heisH4] at hmem
    exact hmem
  · have hmem : M ∈ LinearMap.range (subgroupPleskenMatrixLieEval F heisH4).toLinearMap := by
      rw [range_subgroupPleskenMatrixLieEval_heisH4]
      exact hM
    rcases hmem with ⟨x, hx⟩
    exact ⟨x, trivial, hx⟩

/-- Dimension `0` of the **Example 7 (`H₁`)** Plesken matrix evaluation image. -/
theorem finrank_range_subgroupPleskenMatrixLieEval_heisH1 :
    Module.finrank F (LinearMap.range (subgroupPleskenMatrixLieEval F heisH1).toLinearMap) = 0 := by
  rw [range_subgroupPleskenMatrixLieEval_heisH1, finrank_bot]

/-- Dimension `1` of the **Example 7 (`H₂`)** Plesken matrix evaluation image. -/
theorem finrank_range_subgroupPleskenMatrixLieEval_heisH2 :
    Module.finrank F (LinearMap.range (subgroupPleskenMatrixLieEval F heisH2).toLinearMap) = 1 := by
  rw [range_subgroupPleskenMatrixLieEval_heisH2]
  have hne : Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : F) ≠ 0 := by
    intro h
    have hc := congrFun (congrFun h 0) 2
    simp at hc
  exact finrank_span_singleton hne

/-- Dimension `2` of the **Example 7 (`H₃`)** Plesken matrix evaluation image. -/
theorem finrank_range_subgroupPleskenMatrixLieEval_heisH3 :
    Module.finrank F (LinearMap.range (subgroupPleskenMatrixLieEval F heisH3).toLinearMap) = 2 := by
  rw [range_subgroupPleskenMatrixLieEval_heisH3]
  refine finrank_eq_of_coord_retract F
    {(Matrix.single (0 : Fin 3) 2 (1 : F)), Matrix.single 1 2 1}
    { toFun := fun M ↦ ![M 0 2, M 1 2]
      map_add' := fun A B ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun r A ↦ by ext k; fin_cases k <;> simp }
    { toFun := fun v ↦ v 0 • Matrix.single 0 2 1 + v 1 • Matrix.single 1 2 1
      map_add' := fun u v ↦ by simp [add_smul]; abel
      map_smul' := fun r v ↦ by simp [smul_add, mul_smul] }
    (fun v ↦ Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (by rintro u (rfl | rfl) <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp)
    (fun v ↦ by ext k; fin_cases k <;> simp)

/-- Dimension `3` of the **Example 7 (`H₄`)** Plesken matrix evaluation image, matching
`TauCeti.finrank_heisenberg`. -/
theorem finrank_range_subgroupPleskenMatrixLieEval_heisH4 :
    Module.finrank F (LinearMap.range (subgroupPleskenMatrixLieEval F heisH4).toLinearMap) = 3 := by
  rw [range_subgroupPleskenMatrixLieEval_heisH4]
  exact TauCeti.finrank_heisenberg (R := F)

end WithRealAlgebra

/-- First object (`H₁`) in the **Example 7** subgroup Plesken category
`SubgroupPleskenInducedLieCat F (TauCeti.HeisenbergGroup ℝ)`. -/
def heisPleskenObj1 : SubgroupPleskenInducedLieCat F (TauCeti.HeisenbergGroup ℝ) :=
  ⟨⟨heisH1⟩⟩

/-- Second object (`H₂`) in the **Example 7** subgroup Plesken category. -/
def heisPleskenObj2 : SubgroupPleskenInducedLieCat F (TauCeti.HeisenbergGroup ℝ) :=
  ⟨⟨heisH2⟩⟩

/-- Third object (`H₃`) in the **Example 7** subgroup Plesken category. -/
def heisPleskenObj3 : SubgroupPleskenInducedLieCat F (TauCeti.HeisenbergGroup ℝ) :=
  ⟨⟨heisH3⟩⟩

/-- Fourth object (`H₄`) in the **Example 7** subgroup Plesken category. -/
def heisPleskenObj4 : SubgroupPleskenInducedLieCat F (TauCeti.HeisenbergGroup ℝ) :=
  ⟨⟨heisH4⟩⟩

/-- On the Heisenberg subgroups `Hᵢ` (`i = 1..4`), `subgroupPleskenInducedFunctor` maps
`heisLieObjᵢ` to `heisPleskenObjᵢ`. -/
theorem subgroupPleskenInducedFunctor_obj_heis :
    let T := subgroupPleskenInducedFunctor F (TauCeti.HeisenbergGroup ℝ)
    T.obj (heisLieObj1 F) = heisPleskenObj1 F ∧
      T.obj (heisLieObj2 F) = heisPleskenObj2 F ∧
      T.obj (heisLieObj3 F) = heisPleskenObj3 F ∧
      T.obj (heisLieObj4 F) = heisPleskenObj4 F :=
  ⟨rfl, rfl, rfl, rfl⟩

end ExampleSeven

/-! ### Erratum Counterexamples: Matrix Evaluation Kernels and Infinite Dimensionality -/

section MatrixIdentificationErrata

variable (F : Type*) [Field F]

section EvalKernels

variable [Algebra ℝ F]

/-- **Example 6 matrix-identification erratum**: for every subgroup `H` containing `H₂` (so for
`H₂, H₃, H₄`), the evaluation map `subgroupMatrixLieEval F H : L_{𝔽H} →ₗ⁅F⁆ M₃(F)` is **not**
injective: `B₂ - 2 • B₁ + B₀ ≠ 0` lies in its kernel. -/
theorem subgroupMatrixLieEval_not_injective {H : Subgroup (TauCeti.HeisenbergGroup ℝ)}
    (hH : heisH2 ≤ H) :
    ∃ x : MonoidAlgebra F H, x ≠ 0 ∧ subgroupMatrixLieEval F H x = 0 := by
  let g0 : ↥H := ⟨⟨0, 0, 0⟩, hH (mem_heisH2_iff.mpr ⟨rfl, rfl⟩)⟩
  let g1 : ↥H := ⟨⟨0, 0, 1⟩, hH (mem_heisH2_iff.mpr ⟨rfl, rfl⟩)⟩
  let g2 : ↥H := ⟨⟨0, 0, 2⟩, hH (mem_heisH2_iff.mpr ⟨rfl, rfl⟩)⟩
  let x : MonoidAlgebra F H :=
    MonoidAlgebra.single g2 1 - (2 : F) • MonoidAlgebra.single g1 1 + MonoidAlgebra.single g0 1
  refine ⟨x, ?_, ?_⟩
  · intro hx
    have hc := congrArg (fun u : MonoidAlgebra F H ↦ u.coeff g2) hx
    have h21 : g1 ≠ g2 := fun h ↦ by
      have hz := congrArg (fun g : ↥H ↦ g.1.z) h
      norm_num [g1, g2] at hz
    have h20 : g0 ≠ g2 := fun h ↦ by
      have hz := congrArg (fun g : ↥H ↦ g.1.z) h
      norm_num [g0, g2] at hz
    simp [x, MonoidAlgebra.coeff_single, h21, h20] at hc
  · rw [map_add, map_sub, map_smul, subgroupMatrixLieEval_single_expansion,
      subgroupMatrixLieEval_single_expansion, subgroupMatrixLieEval_single_expansion]
    simp only [one_smul, g0, g1, g2, map_zero, zero_smul, add_zero, map_one, map_ofNat]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Example 7 matrix-identification erratum**: for every subgroup `H` containing `H₂` (so for
`H₂, H₃, H₄`), the Plesken matrix evaluation `subgroupPleskenMatrixLieEval F H` is **not**
injective: `B̂₂ - 2 • B̂₁ ≠ 0` lies in its kernel. -/
theorem subgroupPleskenMatrixLieEval_not_injective {H : Subgroup (TauCeti.HeisenbergGroup ℝ)}
    (hH : heisH2 ≤ H) :
    ∃ x : MonoidAlgebra.pleskenLieAlgebra F H,
      x ≠ 0 ∧ subgroupPleskenMatrixLieEval F H x = 0 := by
  let g1 : ↥H := ⟨⟨0, 0, 1⟩, hH (mem_heisH2_iff.mpr ⟨rfl, rfl⟩)⟩
  let g2 : ↥H := ⟨⟨0, 0, 2⟩, hH (mem_heisH2_iff.mpr ⟨rfl, rfl⟩)⟩
  let p1 : MonoidAlgebra.pleskenLieAlgebra F H :=
    ⟨MonoidAlgebra.pleskenGen F H g1, MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g1⟩
  let p2 : MonoidAlgebra.pleskenLieAlgebra F H :=
    ⟨MonoidAlgebra.pleskenGen F H g2, MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra g2⟩
  refine ⟨p2 - (2 : F) • p1, ?_, ?_⟩
  · intro hx
    classical
    have hval := congrArg (fun u : MonoidAlgebra.pleskenLieAlgebra F H ↦ u.1.coeff g2) hx
    have h2inv : g2⁻¹ ≠ g2 := fun h ↦ by
      have hz := congrArg (fun g : ↥H ↦ g.1.z) h
      norm_num [g2] at hz
    have h12 : g1 ≠ g2 := fun h ↦ by
      have hz := congrArg (fun g : ↥H ↦ g.1.z) h
      norm_num [g1, g2] at hz
    have h1inv2 : g1⁻¹ ≠ g2 := fun h ↦ by
      have hz := congrArg (fun g : ↥H ↦ g.1.z) h
      norm_num [g1, g2] at hz
    change (MonoidAlgebra.pleskenGen F H g2 -
        (2 : F) • MonoidAlgebra.pleskenGen F H g1).coeff g2 = 0 at hval
    rw [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, MonoidAlgebra.coeff_smul,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_pleskenGen,
      MonoidAlgebra.coeff_pleskenGen] at hval
    simp only [ite_true, h2inv, h12, h1inv2, ite_false, sub_zero, mul_zero] at hval
    exact one_ne_zero hval
  · rw [map_sub, map_smul, subgroupPleskenMatrixLieEval_gen, subgroupPleskenMatrixLieEval_gen]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g1, g2, map_ofNat]

end EvalKernels

/-- For every subgroup `H` containing `H₂`, the Plesken Lie algebra `L(H)` is infinite-dimensional
over `F` (so it cannot be linearly isomorphic to its `≤ 3`-dimensional matrix evaluation image). -/
theorem not_finiteDimensional_pleskenLieAlgebra {H : Subgroup (TauCeti.HeisenbergGroup ℝ)}
    (hH : heisH2 ≤ H) :
    ¬ FiniteDimensional F (MonoidAlgebra.pleskenLieAlgebra F H) := by
  let b : ℕ → ↥H := fun n ↦ ⟨⟨0, 0, (n : ℝ) + 1⟩, hH (mem_heisH2_iff.mpr ⟨rfl, rfl⟩)⟩
  let v : ℕ → MonoidAlgebra.pleskenLieAlgebra F H := fun n ↦
    ⟨MonoidAlgebra.pleskenGen F H (b n), MonoidAlgebra.pleskenGen_mem_pleskenLieAlgebra (b n)⟩
  have hli : LinearIndependent F v := by
    rw [linearIndependent_iff]
    intro l hl
    ext k
    classical
    have hc := congrArg
      (fun u : MonoidAlgebra.pleskenLieAlgebra F H ↦ (u : MonoidAlgebra F H).coeff (b k)) hl
    have hsum : ((Finsupp.linearCombination F v l : MonoidAlgebra.pleskenLieAlgebra F H) :
          MonoidAlgebra F H) =
        ∑ n ∈ l.support, l n • MonoidAlgebra.pleskenGen F H (b n) := by
      rw [Finsupp.linearCombination_apply]
      change ((l.sum fun i a ↦ a • v i : MonoidAlgebra.pleskenLieAlgebra F H) :
        MonoidAlgebra F H) = _
      simp [Finsupp.sum, v]
    have hcsum : (∑ n ∈ l.support, l n • MonoidAlgebra.pleskenGen F H (b n)).coeff (b k) =
        ∑ n ∈ l.support, (l n • MonoidAlgebra.pleskenGen F H (b n)).coeff (b k) := by
      rw [MonoidAlgebra.coeff_sum]
      exact map_sum (Finsupp.applyAddHom (b k)) _ l.support
    rw [hsum, ZeroMemClass.coe_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      hcsum] at hc
    have hdiag : (∑ n ∈ l.support, (l n • MonoidAlgebra.pleskenGen F H (b n)).coeff (b k)) =
        ∑ n ∈ l.support, if n = k then l n else 0 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        MonoidAlgebra.coeff_pleskenGen]
      have hne_inv : (b n)⁻¹ ≠ b k := fun heq ↦ by
        have hz := congrArg (fun g : ↥H ↦ g.1.z) heq
        simp only [Subgroup.coe_inv, TauCeti.HeisenbergGroup.inv_z, b] at hz
        linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
      by_cases hnk : n = k
      · subst hnk
        simp [hne_inv]
      · have hne : b n ≠ b k := fun heq ↦ by
          have hz := congrArg (fun g : ↥H ↦ g.1.z) heq
          simp only [b] at hz
          have hreal : (n : ℝ) = (k : ℝ) := by linarith
          exact hnk (Nat.cast_injective hreal)
        simp [hnk, hne, hne_inv]
    rw [hdiag, Finset.sum_ite_eq'] at hc
    change l k = 0
    by_cases hk : k ∈ l.support
    · simpa [hk] using hc
    · exact Finsupp.notMem_support_iff.mp hk
  intro hfin
  have hrank : Cardinal.aleph0 ≤ Module.rank F (MonoidAlgebra.pleskenLieAlgebra F H) :=
    hli.aleph0_le_rank
  exact hrank.not_gt (Module.rank_lt_aleph0_iff.mpr hfin)

/-- For every subgroup `H` containing `H₂`, the group algebra `L_{𝔽H}` is infinite-dimensional
over `F` (so it cannot be linearly isomorphic to its `≤ 4`-dimensional matrix evaluation image). -/
theorem not_finiteDimensional_monoidAlgebra {H : Subgroup (TauCeti.HeisenbergGroup ℝ)}
    (hH : heisH2 ≤ H) :
    ¬ FiniteDimensional F (MonoidAlgebra F H) := by
  intro hfin
  exact not_finiteDimensional_pleskenLieAlgebra F hH
    (FiniteDimensional.of_injective
      (MonoidAlgebra.pleskenLieAlgebra F H).incl.toLinearMap
      Subtype.coe_injective)

end MatrixIdentificationErrata

end Papers.arxiv_2107_11753
