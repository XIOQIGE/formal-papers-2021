module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Grätzer, "Atom-generated planar
   lattices", arXiv:2104.13532, https://arxiv.org/abs/2104.13532. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2104_13532.BoundaryChains
public import Papers.arxiv_2104_13532.LargeAGPOrder
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order

/-!
# Large Atom-Generated Planar Lattices, the Family `K_n`, and Boundary Sharpness

This module completes Section 4 (``) and proves Theorem 2 (``) of
G. Grätzer, *Atom-generated planar lattices*, `arXiv:2104.13532v1`
(`atomgen.tex`), together with exact boundary-chain sharpness for
Theorem 1 (``), under standard Lean axioms:

1. **Base lattice `BaseK1` (`\mathsf{K}_1`, Figure ``)**:
   the 11-element 4-atom planar lattice `BaseK1` (`natCard_baseK1 : Nat.card BaseK1 = 11`,
   repairing the `"ten-element lattice"` prose slip at `atomgen.tex:331`), its injective
   2-realizer `(baseK1L1, baseK1L2)`, straight-line planar diagram `baseK1PlanarDiagram`,
   atom-generation `isAtomGenerated_baseK1`, meet expressions `baseK1_b1_eq` and `baseK1_b2_eq`,
   and the characterization `baseK1_join_of_atoms_iff` showing that every element except `b1` and
   `b2` is a join of atoms.
2. **Embedding `\mathsf{K}_1 \hookrightarrow \mathsf{K}_2` (`embedK1`)**:
   the order-embedding and meet-subsemilattice homomorphism `embedK1 : BaseK1 → AGPElem 0 0`
   (`embedK1_le_iff`, `embedK1_inf`), the changed joins into `\alpha_1` and `\beta_1`
   (`embedK1_a1_sup_c`, `embedK1_d1_sup_c`, `embedK1_a4_sup_c`, `embedK1_d2_sup_c`, and the
   complete pair characterization `embedK1_sup_eq_iff`), the 4-atom join identity
   `agpElem_top_eq_sup_four_atoms`, and `not_delta_lt_phi_agpElem`.
3. **Planar diagrams on `AGPElem m extra`, shell embeddings `embedShell`, and `\mathsf{K}_n`**:
   `agpPlanarDiagram`, `isPlanarOrder_agpElem`, `isAtomGenerated_agpElem`,
   `natCard_atoms_agpElem`, the inductive meet-subsemilattice shell embedding
   `embedShell m extra : AGPElem m extra → AGPElem (m + 1) extra` adding the 6-element outer shell
   `{.alpha 0, .beta 0, .gamma 0, .delta 0, .eps 0, .phi 0}`, and the 4-atom inductive family
   `AGPK n` (`Nat.card (AGPK n) = 6 * n + 5` for `1 ≤ n`).
4. **Arbitrarily large AGP planar lattices (``) and boundary sharpness**:
   `exists_planar_agp_lattice` (over `ℤ`, matching `"For every pair of integers k, n with k > 1
   and n > 3"`), `exists_planar_agp_lattice_nat` (over `ℕ`), and `card_boundaries_agpElem_zero`
   proving that every planar order diagram of `AGPElem m 0` (`\mathsf{K}_{m+2}`) has left and
   right boundaries of exact size `5 = 4 + 1`.

## Main declarations

- `Papers.arxiv_2104_13532.BaseK1`, `Papers.arxiv_2104_13532.natCard_baseK1`,
  `Papers.arxiv_2104_13532.baseK1PlanarDiagram`, `Papers.arxiv_2104_13532.isPlanarOrder_baseK1`,
  `Papers.arxiv_2104_13532.isAtomGenerated_baseK1`,
  `Papers.arxiv_2104_13532.baseK1_join_of_atoms_iff`.
- `Papers.arxiv_2104_13532.embedK1`, `Papers.arxiv_2104_13532.embedK1_le_iff`,
  `Papers.arxiv_2104_13532.embedK1_inf`, `Papers.arxiv_2104_13532.embedK1_sup_eq_iff`,
  `Papers.arxiv_2104_13532.agpElem_top_eq_sup_four_atoms`,
  `Papers.arxiv_2104_13532.not_delta_lt_phi_agpElem`.
- `Papers.arxiv_2104_13532.agpPlanarDiagram`, `Papers.arxiv_2104_13532.isPlanarOrder_agpElem`,
  `Papers.arxiv_2104_13532.isAtomGenerated_agpElem`,
  `Papers.arxiv_2104_13532.natCard_atoms_agpElem`, `Papers.arxiv_2104_13532.embedShell`,
  `Papers.arxiv_2104_13532.embedShell_le_iff`, `Papers.arxiv_2104_13532.embedShell_inf`,
  `Papers.arxiv_2104_13532.AGPK`, `Papers.arxiv_2104_13532.natCard_agpK`.
- `Papers.arxiv_2104_13532.exists_planar_agp_lattice`,
  `Papers.arxiv_2104_13532.exists_planar_agp_lattice_nat`,
  `Papers.arxiv_2104_13532.card_boundaries_agpElem_zero`.

## Source correspondence & errata

Citing `arXiv:2104.13532v1` (`atomgen.tex`):
- `` & `atomgen.tex:331–337`: `BaseK1` (`Nat.card BaseK1 = 11 ≠ 10`, whereas
  line 331 writes `"ten-element lattice"`), `baseK1_b1_eq`, `baseK1_b2_eq`,
  `baseK1_join_of_atoms_iff`, `eleven_le_natCard_baseK1`.
- `` & `atomgen.tex:344–375`: `embedK1`, `embedK1_inf`, `embedK1_a1_sup_c`,
  `embedK1_d1_sup_c`, `embedK1_a4_sup_c`, `embedK1_d2_sup_c`, `embedK1_sup_eq_iff`,
  `agpElem_top_eq_sup_four_atoms`, `not_delta_lt_phi_agpElem`.
- `` & `atomgen.tex:339–387`: `agpPlanarDiagram`, `embedShell`, `AGPK`,
  `natCard_agpK`.
- `` (`atomgen.tex:87–95`): `exists_planar_agp_lattice`,
  `exists_planar_agp_lattice_nat`.
- Sharpness of `` (`atomgen.tex:79–85`): `card_boundaries_agpElem_zero`.
-/

public section

namespace Papers.arxiv_2104_13532

open PaperLib PaperLib.Order

/-! ### 1. Base Lattice `BaseK1` (`\mathsf{K}_1`) -/

/-- Elements of the 11-element 4-atom base lattice `K_1`. -/
inductive BaseK1 : Type
  | bot | a1 | a2 | a3 | a4 | b1 | b2 | c | d1 | d2 | top
  deriving DecidableEq

/-- Explicit equivalence between `BaseK1` and `Fin 11`. -/
def baseK1EquivFin : BaseK1 ≃ Fin 11 where
  toFun
    | .bot => 0 | .a1 => 1 | .a2 => 2 | .a3 => 3 | .a4 => 4
    | .b1 => 5 | .b2 => 6 | .c => 7 | .d1 => 8 | .d2 => 9 | .top => 10
  invFun k := match k.1 with
    | 0 => .bot | 1 => .a1 | 2 => .a2 | 3 => .a3 | 4 => .a4
    | 5 => .b1 | 6 => .b2 | 7 => .c | 8 => .d1 | 9 => .d2 | _ => .top
  left_inv x := by cases x <;> rfl
  right_inv := by
    rintro ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega

/-- Finite enumeration of `BaseK1`. -/
instance instFintypeBaseK1 : Fintype BaseK1 :=
  Fintype.ofEquiv _ baseK1EquivFin.symm

/-- `BaseK1` has `Fintype.card` equal to `11`. -/
theorem fintypeCard_baseK1 : Fintype.card BaseK1 = 11 := by
  rw [Fintype.card_congr baseK1EquivFin, Fintype.card_fin]

/-- `BaseK1` has `11` elements. -/
theorem natCard_baseK1 : Nat.card BaseK1 = 11 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_baseK1]

/-- `BaseK1` does not have `10` elements. -/
theorem natCard_baseK1_ne_ten : Nat.card BaseK1 ≠ 10 := by
  rw [natCard_baseK1]; decide

/-- First linear-extension coordinate `L₁ : BaseK1 → ℕ` of the two-realizer of `BaseK1`. -/
def baseK1L1 : BaseK1 → ℕ
  | .bot => 0 | .a1 => 1 | .a2 => 2 | .b1 => 3 | .d1 => 4
  | .a3 => 5 | .b2 => 6 | .c => 7 | .a4 => 8 | .d2 => 9 | .top => 10

@[simp] theorem baseK1L1_bot : baseK1L1 .bot = 0 := by rfl
@[simp] theorem baseK1L1_a1 : baseK1L1 .a1 = 1 := by rfl
@[simp] theorem baseK1L1_a2 : baseK1L1 .a2 = 2 := by rfl
@[simp] theorem baseK1L1_b1 : baseK1L1 .b1 = 3 := by rfl
@[simp] theorem baseK1L1_d1 : baseK1L1 .d1 = 4 := by rfl
@[simp] theorem baseK1L1_a3 : baseK1L1 .a3 = 5 := by rfl
@[simp] theorem baseK1L1_b2 : baseK1L1 .b2 = 6 := by rfl
@[simp] theorem baseK1L1_c : baseK1L1 .c = 7 := by rfl
@[simp] theorem baseK1L1_a4 : baseK1L1 .a4 = 8 := by rfl
@[simp] theorem baseK1L1_d2 : baseK1L1 .d2 = 9 := by rfl
@[simp] theorem baseK1L1_top : baseK1L1 .top = 10 := by rfl

/-- Second linear-extension coordinate `L₂ : BaseK1 → ℕ` of the two-realizer of `BaseK1`. -/
def baseK1L2 : BaseK1 → ℕ
  | .bot => 0 | .a4 => 1 | .a3 => 2 | .b2 => 3 | .d2 => 4
  | .a2 => 5 | .b1 => 6 | .c => 7 | .a1 => 8 | .d1 => 9 | .top => 10

@[simp] theorem baseK1L2_bot : baseK1L2 .bot = 0 := by rfl
@[simp] theorem baseK1L2_a4 : baseK1L2 .a4 = 1 := by rfl
@[simp] theorem baseK1L2_a3 : baseK1L2 .a3 = 2 := by rfl
@[simp] theorem baseK1L2_b2 : baseK1L2 .b2 = 3 := by rfl
@[simp] theorem baseK1L2_d2 : baseK1L2 .d2 = 4 := by rfl
@[simp] theorem baseK1L2_a2 : baseK1L2 .a2 = 5 := by rfl
@[simp] theorem baseK1L2_b1 : baseK1L2 .b1 = 6 := by rfl
@[simp] theorem baseK1L2_c : baseK1L2 .c = 7 := by rfl
@[simp] theorem baseK1L2_a1 : baseK1L2 .a1 = 8 := by rfl
@[simp] theorem baseK1L2_d1 : baseK1L2 .d1 = 9 := by rfl
@[simp] theorem baseK1L2_top : baseK1L2 .top = 10 := by rfl

/-- `baseK1L1` is injective. -/
theorem baseK1L1_inj : Function.Injective baseK1L1 := by
  intro x y; revert x y; decide

/-- `baseK1L2` is injective. -/
theorem baseK1L2_inj : Function.Injective baseK1L2 := by
  intro x y; revert x y; decide

/-- Partial order on `BaseK1` induced by the coordinate pair `(baseK1L1, baseK1L2)`. -/
instance instPartialOrderBaseK1 : PartialOrder BaseK1 :=
  PartialOrder.lift (fun x ↦ (baseK1L1 x, baseK1L2 x))
    (fun _ _ h ↦ baseK1L1_inj (Prod.ext_iff.mp h).1)

/-- Definitional characterization of `≤` on `BaseK1`. -/
theorem baseK1_le_def {x y : BaseK1} :
    x ≤ y ↔ baseK1L1 x ≤ baseK1L1 y ∧ baseK1L2 x ≤ baseK1L2 y := Iff.rfl

/-- Decidable order relation on `BaseK1`. -/
instance instDecidableLEBaseK1 : DecidableRel (α := BaseK1) (· ≤ ·) :=
  fun x y ↦ decidable_of_iff (baseK1L1 x ≤ baseK1L1 y ∧ baseK1L2 x ≤ baseK1L2 y) baseK1_le_def.symm

/-- Decidable strict order relation on `BaseK1`. -/
instance instDecidableLTBaseK1 : DecidableRel (α := BaseK1) (· < ·) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

private def baseK1IncompSup (x y : BaseK1) : BaseK1 :=
  match x, y with
  | .a1, .a2 | .a1, .b1 => .d1
  | .a2, .a3 | .a2, .b2 | .b1, .a3 | .b1, .b2 => .c
  | .a3, .a4 | .b2, .a4 => .d2
  | _, _ => .top

private def baseK1IncompInf (x y : BaseK1) : BaseK1 :=
  match x, y with
  | .d1, .c => .b1
  | .c, .d2 => .b2
  | _, _ => .bot

/-- Explicit binary join operation on `BaseK1`. -/
def baseK1Sup (x y : BaseK1) : BaseK1 :=
  if x ≤ y then y else if y ≤ x then x
  else if baseK1L1 x ≤ baseK1L1 y then baseK1IncompSup x y else baseK1IncompSup y x

/-- Explicit binary meet operation on `BaseK1`. -/
def baseK1Inf (x y : BaseK1) : BaseK1 :=
  if x ≤ y then x else if y ≤ x then y
  else if baseK1L1 x ≤ baseK1L1 y then baseK1IncompInf x y else baseK1IncompInf y x

private lemma baseK1Sup_le_left (x : BaseK1) : ∀ y : BaseK1, x ≤ baseK1Sup x y := by
  cases x <;> decide

private lemma baseK1Sup_le_right (x : BaseK1) : ∀ y : BaseK1, y ≤ baseK1Sup x y := by
  cases x <;> decide

private lemma baseK1Sup_least (x : BaseK1) :
    ∀ y z : BaseK1, x ≤ z → y ≤ z → baseK1Sup x y ≤ z := by
  cases x <;> decide

private lemma baseK1Inf_le_left (x : BaseK1) : ∀ y : BaseK1, baseK1Inf x y ≤ x := by
  cases x <;> decide

private lemma baseK1Inf_le_right (x : BaseK1) : ∀ y : BaseK1, baseK1Inf x y ≤ y := by
  cases x <;> decide

private lemma baseK1Inf_greatest (x : BaseK1) :
    ∀ y z : BaseK1, z ≤ x → z ≤ y → z ≤ baseK1Inf x y := by
  cases x <;> decide

/-- Lattice structure on `BaseK1` with join `baseK1Sup` and meet `baseK1Inf`. -/
instance instLatticeBaseK1 : Lattice BaseK1 where
  sup := baseK1Sup
  inf := baseK1Inf
  le_sup_left x y := by exact baseK1Sup_le_left x y
  le_sup_right x y := by exact baseK1Sup_le_right x y
  sup_le x y z := by exact baseK1Sup_least x y z
  inf_le_left x y := by exact baseK1Inf_le_left x y
  inf_le_right x y := by exact baseK1Inf_le_right x y
  le_inf x y z := by exact baseK1Inf_greatest y z x

/-- Bounded order on `BaseK1` with `⊥ = BaseK1.bot` and `⊤ = BaseK1.top`. -/
instance instBoundedOrderBaseK1 : BoundedOrder BaseK1 where
  bot := .bot
  top := .top
  bot_le x := by cases x <;> decide
  le_top x := by cases x <;> decide

@[simp] theorem baseK1_bot_eq : (⊥ : BaseK1) = .bot := by rfl
@[simp] theorem baseK1_top_eq : (⊤ : BaseK1) = .top := by rfl

/-- Definitional equation for `⊔` on `BaseK1`. -/
theorem baseK1_sup_def (x y : BaseK1) : x ⊔ y = baseK1Sup x y := by rfl

/-- Definitional equation for `⊓` on `BaseK1`. -/
theorem baseK1_inf_def (x y : BaseK1) : x ⊓ y = baseK1Inf x y := by rfl

/-- Straight-line planar order diagram on `BaseK1` induced by `(baseK1L1, baseK1L2)`. -/
noncomputable def baseK1PlanarDiagram : Order.PlanarOrderDiagram BaseK1 :=
  planarDiagramOfTwoRealizer (fun x ↦ (baseK1L1 x : ℝ)) (fun x ↦ (baseK1L2 x : ℝ))
    (Nat.cast_injective.comp baseK1L1_inj)
    (Nat.cast_injective.comp baseK1L2_inj)
    (fun x y ↦ by simp [baseK1_le_def])

@[simp, grind =]
theorem baseK1PlanarDiagram_x (a : BaseK1) :
    baseK1PlanarDiagram.x a = (baseK1L1 a : ℝ) - (baseK1L2 a : ℝ) := by
  unfold baseK1PlanarDiagram
  exact planarDiagramOfTwoRealizer_x _ _ _ _ _ a

@[simp, grind =]
theorem baseK1PlanarDiagram_y (a : BaseK1) :
    baseK1PlanarDiagram.y a = (baseK1L1 a : ℝ) + (baseK1L2 a : ℝ) := by
  unfold baseK1PlanarDiagram
  exact planarDiagramOfTwoRealizer_y _ _ _ _ _ a

/-- `BaseK1` is a planar lattice. -/
theorem isPlanarOrder_baseK1 : Order.IsPlanarOrder BaseK1 :=
  ⟨baseK1PlanarDiagram⟩

private lemma not_isAtom_baseK1_of_lt {a x : BaseK1} (ha : a ≠ .bot) (hax : a < x) :
    ¬ IsAtom x :=
  fun hx ↦ ha (hx.2 a hax)

/-- Exact characterization of the atoms of `BaseK1`. -/
theorem isAtom_baseK1_iff (x : BaseK1) :
    IsAtom x ↔ x = .a1 ∨ x = .a2 ∨ x = .a3 ∨ x = .a4 := by
  constructor
  · intro hx
    cases x with
    | bot => exact (hx.1 rfl).elim
    | a1 => exact Or.inl rfl
    | a2 => exact Or.inr (Or.inl rfl)
    | a3 => exact Or.inr (Or.inr (Or.inl rfl))
    | a4 => exact Or.inr (Or.inr (Or.inr rfl))
    | b1 => exact absurd hx (not_isAtom_baseK1_of_lt (a := .a2) (by decide) (by decide))
    | d1 => exact absurd hx (not_isAtom_baseK1_of_lt (a := .a2) (by decide) (by decide))
    | c => exact absurd hx (not_isAtom_baseK1_of_lt (a := .a2) (by decide) (by decide))
    | top => exact absurd hx (not_isAtom_baseK1_of_lt (a := .a2) (by decide) (by decide))
    | b2 => exact absurd hx (not_isAtom_baseK1_of_lt (a := .a3) (by decide) (by decide))
    | d2 => exact absurd hx (not_isAtom_baseK1_of_lt (a := .a3) (by decide) (by decide))
  · rintro (rfl | rfl | rfl | rfl) <;>
      refine ⟨by decide, fun b hb ↦ ?_⟩ <;>
      (cases b <;> first | rfl | exact absurd hb (by decide))

/-- `BaseK1` has exactly `4` atoms. -/
theorem card_atoms_baseK1 : Nat.card (atoms BaseK1) = 4 := by
  let e : Fin 4 ≃ atoms BaseK1 :=
    { toFun
        | 0 => ⟨.a1, mem_atoms_iff.mpr ((isAtom_baseK1_iff .a1).mpr (by simp))⟩
        | 1 => ⟨.a2, mem_atoms_iff.mpr ((isAtom_baseK1_iff .a2).mpr (by simp))⟩
        | 2 => ⟨.a3, mem_atoms_iff.mpr ((isAtom_baseK1_iff .a3).mpr (by simp))⟩
        | 3 => ⟨.a4, mem_atoms_iff.mpr ((isAtom_baseK1_iff .a4).mpr (by simp))⟩
      invFun a := match a.1 with
        | .a1 => 0 | .a2 => 1 | .a3 => 2 | _ => 3
      left_inv i := by fin_cases i <;> rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        rcases (isAtom_baseK1_iff x).mp (mem_atoms_iff.mp hx) with rfl | rfl | rfl | rfl <;> rfl }
  rw [Nat.card_congr e.symm, Nat.card_fin]

/-- In `BaseK1`, `b1` equals `(a1 ⊔ a2) ⊓ (a2 ⊔ a3)`. -/
theorem baseK1_b1_eq : (BaseK1.b1 : BaseK1) = (.a1 ⊔ .a2) ⊓ (.a2 ⊔ .a3) := by decide

/-- In `BaseK1`, `b2` equals `(a2 ⊔ a3) ⊓ (a3 ⊔ a4)`. -/
theorem baseK1_b2_eq : (BaseK1.b2 : BaseK1) = (.a2 ⊔ .a3) ⊓ (.a3 ⊔ .a4) := by decide

/-- `BaseK1` is generated as a lattice by its four atoms. -/
theorem isAtomGenerated_baseK1 : IsAtomGenerated BaseK1 := by
  rw [isAtomGenerated_iff, Order.sublatticeClosure_eq_top_iff_forall_mem]
  let C := Order.sublatticeClosure (atoms BaseK1)
  have ha1 : (.a1 : BaseK1) ∈ C :=
    Order.subset_sublatticeClosure _ (mem_atoms_iff.mpr ((isAtom_baseK1_iff .a1).mpr (by simp)))
  have ha2 : (.a2 : BaseK1) ∈ C :=
    Order.subset_sublatticeClosure _ (mem_atoms_iff.mpr ((isAtom_baseK1_iff .a2).mpr (by simp)))
  have ha3 : (.a3 : BaseK1) ∈ C :=
    Order.subset_sublatticeClosure _ (mem_atoms_iff.mpr ((isAtom_baseK1_iff .a3).mpr (by simp)))
  have ha4 : (.a4 : BaseK1) ∈ C :=
    Order.subset_sublatticeClosure _ (mem_atoms_iff.mpr ((isAtom_baseK1_iff .a4).mpr (by simp)))
  have hd1 : (.d1 : BaseK1) ∈ C :=
    (show (.d1 : BaseK1) = .a1 ⊔ .a2 by decide) ▸ C.sup_mem ha1 ha2
  have hc : (.c : BaseK1) ∈ C :=
    (show (.c : BaseK1) = .a2 ⊔ .a3 by decide) ▸ C.sup_mem ha2 ha3
  have hd2 : (.d2 : BaseK1) ∈ C :=
    (show (.d2 : BaseK1) = .a3 ⊔ .a4 by decide) ▸ C.sup_mem ha3 ha4
  intro x
  cases x with
  | bot => exact (show (.bot : BaseK1) = .a1 ⊓ .a4 by decide) ▸ C.inf_mem ha1 ha4
  | a1 => exact ha1 | a2 => exact ha2 | a3 => exact ha3 | a4 => exact ha4
  | b1 => exact baseK1_b1_eq ▸ C.inf_mem hd1 hc
  | b2 => exact baseK1_b2_eq ▸ C.inf_mem hc hd2
  | c => exact hc | d1 => exact hd1 | d2 => exact hd2
  | top => exact (show (.top : BaseK1) = .a1 ⊔ .a4 by decide) ▸ C.sup_mem ha1 ha4

/-- An element of `BaseK1` is the supremum of a finite set of atoms if and only if it is neither
`b1` nor `b2`. -/
theorem baseK1_join_of_atoms_iff (x : BaseK1) :
    (∃ s : Finset BaseK1, (∀ a ∈ s, IsAtom a) ∧ x = s.sup id) ↔ x ≠ .b1 ∧ x ≠ .b2 := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨fun hb1 ↦ ?_, fun hb2 ↦ ?_⟩
    · have hle : s.sup id ≤ (.a2 : BaseK1) := Finset.sup_le fun a ha ↦ by
        have hal : a ≤ (.b1 : BaseK1) := hb1 ▸ Finset.le_sup (f := id) ha
        rcases (isAtom_baseK1_iff a).mp (hs a ha) with rfl | rfl | rfl | rfl
        · exact absurd hal (by decide)
        · exact le_rfl
        · exact absurd hal (by decide)
        · exact absurd hal (by decide)
      rw [hb1] at hle
      exact absurd hle (by decide)
    · have hle : s.sup id ≤ (.a3 : BaseK1) := Finset.sup_le fun a ha ↦ by
        have hal : a ≤ (.b2 : BaseK1) := hb2 ▸ Finset.le_sup (f := id) ha
        rcases (isAtom_baseK1_iff a).mp (hs a ha) with rfl | rfl | rfl | rfl
        · exact absurd hal (by decide)
        · exact absurd hal (by decide)
        · exact le_rfl
        · exact absurd hal (by decide)
      rw [hb2] at hle
      exact absurd hle (by decide)
  · intro ⟨hnb1, hnb2⟩
    have ha1 : IsAtom (BaseK1.a1 : BaseK1) := (isAtom_baseK1_iff .a1).mpr (by simp)
    have ha2 : IsAtom (BaseK1.a2 : BaseK1) := (isAtom_baseK1_iff .a2).mpr (by simp)
    have ha3 : IsAtom (BaseK1.a3 : BaseK1) := (isAtom_baseK1_iff .a3).mpr (by simp)
    have ha4 : IsAtom (BaseK1.a4 : BaseK1) := (isAtom_baseK1_iff .a4).mpr (by simp)
    cases x with
    | bot => exact ⟨∅, by simp, rfl⟩
    | a1 => exact ⟨{.a1}, by simp [ha1], by simp⟩
    | a2 => exact ⟨{.a2}, by simp [ha2], by simp⟩
    | a3 => exact ⟨{.a3}, by simp [ha3], by simp⟩
    | a4 => exact ⟨{.a4}, by simp [ha4], by simp⟩
    | b1 => exact (hnb1 rfl).elim
    | b2 => exact (hnb2 rfl).elim
    | d1 => exact ⟨{.a1, .a2}, by simp [ha1, ha2], by decide⟩
    | c => exact ⟨{.a2, .a3}, by simp [ha2, ha3], by decide⟩
    | d2 => exact ⟨{.a3, .a4}, by simp [ha3, ha4], by decide⟩
    | top => exact ⟨{.a1, .a2, .a3, .a4}, by simp [ha1, ha2, ha3, ha4], by decide⟩

/-- Concrete instantiation of `four_atom_nonjoin_min_card` on `BaseK1`, witnessing independently of
the explicit enumeration that any lattice with the atom-join pattern of `BaseK1` has at least `11`
elements. -/
theorem eleven_le_natCard_baseK1 : 11 ≤ Nat.card BaseK1 := by
  refine four_atom_nonjoin_min_card (a₁ := .a1) (a₂ := .a2) (a₃ := .a3) (a₄ := .a4)
    ((isAtom_baseK1_iff .a1).mpr (by simp))
    ((isAtom_baseK1_iff .a2).mpr (by simp))
    ((isAtom_baseK1_iff .a3).mpr (by simp))
    ((isAtom_baseK1_iff .a4).mpr (by simp))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) ?_ ?_
  · intro s _ hs hsup
    have hb1 : (∃ t : Finset BaseK1, (∀ a ∈ t, IsAtom a) ∧ BaseK1.b1 = t.sup id) :=
      ⟨s, fun a ha ↦ (isAtom_baseK1_iff a).mpr (hs a ha), baseK1_b1_eq.trans hsup⟩
    exact ((baseK1_join_of_atoms_iff .b1).mp hb1).1 rfl
  · intro s _ hs hsup
    have hb2 : (∃ t : Finset BaseK1, (∀ a ∈ t, IsAtom a) ∧ BaseK1.b2 = t.sup id) :=
      ⟨s, fun a ha ↦ (isAtom_baseK1_iff a).mpr (hs a ha), baseK1_b2_eq.trans hsup⟩
    exact ((baseK1_join_of_atoms_iff .b2).mp hb2).2 rfl

/-! ### 2. Embedding `BaseK1 ↪ AGPElem 0 0` (`\mathsf{K}_1 \hookrightarrow \mathsf{K}_2`) -/

/-- Canonical embedding of the 11-element base lattice `BaseK1` (`K_1`) into the 17-element
one-shell lattice `AGPElem 0 0` (`K_2`). -/
def embedK1 : BaseK1 → AGPElem 0 0
  | .bot => .bot | .a1 => .a1 | .a2 => .a2 | .a3 => .a3 | .a4 => .a4
  | .b1 => .b1 | .b2 => .b2 | .c => .c | .d1 => .d1 | .d2 => .d2 | .top => .top

@[simp] theorem embedK1_bot : embedK1 .bot = .bot := by rfl
@[simp] theorem embedK1_a1 : embedK1 .a1 = .a1 := by rfl
@[simp] theorem embedK1_a2 : embedK1 .a2 = .a2 := by rfl
@[simp] theorem embedK1_a3 : embedK1 .a3 = .a3 := by rfl
@[simp] theorem embedK1_a4 : embedK1 .a4 = .a4 := by rfl
@[simp] theorem embedK1_b1 : embedK1 .b1 = .b1 := by rfl
@[simp] theorem embedK1_b2 : embedK1 .b2 = .b2 := by rfl
@[simp] theorem embedK1_c : embedK1 .c = .c := by rfl
@[simp] theorem embedK1_d1 : embedK1 .d1 = .d1 := by rfl
@[simp] theorem embedK1_d2 : embedK1 .d2 = .d2 := by rfl
@[simp] theorem embedK1_top : embedK1 .top = .top := by rfl

/-- `embedK1` is injective. -/
theorem embedK1_injective : Function.Injective embedK1 := by
  intro x y h; cases x <;> cases y <;> cases h <;> rfl

@[simp, grind =]
theorem embedK1_inj {x y : BaseK1} : embedK1 x = embedK1 y ↔ x = y :=
  embedK1_injective.eq_iff

/-- `embedK1` is an order embedding: `embedK1 x ≤ embedK1 y ↔ x ≤ y`. -/
@[simp, grind =]
theorem embedK1_le_iff {x y : BaseK1} : embedK1 x ≤ embedK1 y ↔ x ≤ y := by
  rw [le_def, baseK1_le_def]
  cases x <;> cases y <;> simp

/-- Every element of `AGPElem 0 0` either belongs to `Set.range embedK1` or is one of the six shell
elements `{.alpha 0, .beta 0, .gamma 0, .delta 0, .eps 0, .phi 0}`. -/
theorem range_embedK1_compl :
    (Set.range embedK1)ᶜ =
      ({.alpha ⟨0, Nat.zero_lt_one⟩, .beta ⟨0, Nat.zero_lt_one⟩, .gamma ⟨0, Nat.zero_lt_one⟩,
        .delta ⟨0, Nat.zero_lt_one⟩, .eps ⟨0, Nat.zero_lt_one⟩,
        .phi ⟨0, Nat.zero_lt_one⟩} : Set (AGPElem 0 0)) := by
  ext z
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases z with
  | extra r => exact r.elim0
  | alpha j | beta j | gamma j | delta j | eps j | phi j =>
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hj
    exact ⟨fun _ ↦ by simp, fun _ ⟨x, hx⟩ ↦ by cases x <;> cases hx⟩
  | bot => exact ⟨fun h ↦ (h ⟨.bot, rfl⟩).elim, by simp⟩
  | a1 => exact ⟨fun h ↦ (h ⟨.a1, rfl⟩).elim, by simp⟩
  | a2 => exact ⟨fun h ↦ (h ⟨.a2, rfl⟩).elim, by simp⟩
  | a3 => exact ⟨fun h ↦ (h ⟨.a3, rfl⟩).elim, by simp⟩
  | a4 => exact ⟨fun h ↦ (h ⟨.a4, rfl⟩).elim, by simp⟩
  | b1 => exact ⟨fun h ↦ (h ⟨.b1, rfl⟩).elim, by simp⟩
  | b2 => exact ⟨fun h ↦ (h ⟨.b2, rfl⟩).elim, by simp⟩
  | c => exact ⟨fun h ↦ (h ⟨.c, rfl⟩).elim, by simp⟩
  | d1 => exact ⟨fun h ↦ (h ⟨.d1, rfl⟩).elim, by simp⟩
  | d2 => exact ⟨fun h ↦ (h ⟨.d2, rfl⟩).elim, by simp⟩
  | top => exact ⟨fun h ↦ (h ⟨.top, rfl⟩).elim, by simp⟩

private lemma exists_gt_embedK1_of_not_mem_range {w : AGPElem 0 0} (hw : w ∉ Set.range embedK1) :
    ∃ z : BaseK1, w < embedK1 z ∧ ∀ u : BaseK1, w ≤ embedK1 u → embedK1 z ≤ embedK1 u := by
  have hmem : w ∈ (Set.range embedK1)ᶜ := hw
  rw [range_embedK1_compl] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨.top, by simp [lt_iff_agpL], fun u hu ↦ ?_⟩
    cases u <;> simp [le_def] at hu ⊢
  · refine ⟨.top, by simp [lt_iff_agpL], fun u hu ↦ ?_⟩
    cases u <;> simp [le_def] at hu ⊢
  · refine ⟨.top, by simp [lt_iff_agpL], fun u hu ↦ ?_⟩
    cases u <;> simp [le_def] at hu ⊢
  · refine ⟨.top, by simp [lt_iff_agpL], fun u hu ↦ ?_⟩
    cases u <;> simp [le_def] at hu ⊢
  · refine ⟨.d1, by simp [lt_iff_agpL], fun u hu ↦ ?_⟩
    cases u <;> simp [le_def] at hu ⊢
  · refine ⟨.d2, by simp [lt_iff_agpL], fun u hu ↦ ?_⟩
    cases u <;> simp [le_def] at hu ⊢

/-- `embedK1` preserves binary meets, exhibiting `BaseK1` as a meet-subsemilattice of
`AGPElem 0 0`. -/
@[simp]
theorem embedK1_inf (x y : BaseK1) : embedK1 (x ⊓ y) = embedK1 x ⊓ embedK1 y := by
  refine le_antisymm
    (le_inf (embedK1_le_iff.mpr inf_le_left) (embedK1_le_iff.mpr inf_le_right)) ?_
  by_cases hmem : embedK1 x ⊓ embedK1 y ∈ Set.range embedK1
  · obtain ⟨z, hz⟩ := hmem
    rw [← hz, embedK1_le_iff]
    exact le_inf (embedK1_le_iff.mp (hz ▸ inf_le_left)) (embedK1_le_iff.mp (hz ▸ inf_le_right))
  · obtain ⟨z, hlt, hmin⟩ := exists_gt_embedK1_of_not_mem_range hmem
    exact (hlt.not_ge (le_inf (hmin x inf_le_left) (hmin y inf_le_right))).elim

/-- In `AGPElem 0 0`, `embedK1 .a1 ⊔ embedK1 .c = .alpha 0`, whereas `.a1 ⊔ .c = .top` in
`BaseK1`. -/
theorem embedK1_a1_sup_c :
    embedK1 .a1 ⊔ embedK1 .c = .alpha ⟨0, Nat.zero_lt_one⟩ ∧
      ((BaseK1.a1 : BaseK1) ⊔ .c) = .top :=
  ⟨a1_sup_c_eq_alpha_last 0 0, by decide⟩

/-- In `AGPElem 0 0`, `embedK1 .d1 ⊔ embedK1 .c = .alpha 0`, whereas `.d1 ⊔ .c = .top` in
`BaseK1`. -/
theorem embedK1_d1_sup_c :
    embedK1 .d1 ⊔ embedK1 .c = .alpha ⟨0, Nat.zero_lt_one⟩ ∧
      ((BaseK1.d1 : BaseK1) ⊔ .c) = .top :=
  ⟨(alpha_last_eq_d1_sup_c 0 0).symm, by decide⟩

/-- In `AGPElem 0 0`, `embedK1 .a4 ⊔ embedK1 .c = .beta 0`, whereas `.a4 ⊔ .c = .top` in
`BaseK1`. -/
theorem embedK1_a4_sup_c :
    embedK1 .a4 ⊔ embedK1 .c = .beta ⟨0, Nat.zero_lt_one⟩ ∧
      ((BaseK1.a4 : BaseK1) ⊔ .c) = .top :=
  ⟨a4_sup_c_eq_beta_last 0 0, by decide⟩

/-- In `AGPElem 0 0`, `embedK1 .d2 ⊔ embedK1 .c = .beta 0`, whereas `.d2 ⊔ .c = .top` in
`BaseK1`. -/
theorem embedK1_d2_sup_c :
    embedK1 .d2 ⊔ embedK1 .c = .beta ⟨0, Nat.zero_lt_one⟩ ∧
      ((BaseK1.d2 : BaseK1) ⊔ .c) = .top :=
  ⟨(beta_last_eq_d2_sup_c 0 0).symm, by decide⟩

/-- Predicate identifying unordered pairs `{x, y}` in `BaseK1` whose join in `AGPElem 0 0` is
`.alpha 0` instead of `.top`. -/
def IsAlphaChangedPair (x y : BaseK1) : Prop :=
  ((x = .a1 ∨ x = .d1) ∧ (y = .a3 ∨ y = .b2 ∨ y = .c)) ∨
    ((y = .a1 ∨ y = .d1) ∧ (x = .a3 ∨ x = .b2 ∨ x = .c))

/-- Definitional unfolding of `IsAlphaChangedPair`. -/
theorem isAlphaChangedPair_def (x y : BaseK1) :
    IsAlphaChangedPair x y =
      (((x = .a1 ∨ x = .d1) ∧ (y = .a3 ∨ y = .b2 ∨ y = .c)) ∨
        ((y = .a1 ∨ y = .d1) ∧ (x = .a3 ∨ x = .b2 ∨ x = .c))) := by rfl

@[simp, grind =]
theorem isAlphaChangedPair_iff (x y : BaseK1) :
    IsAlphaChangedPair x y ↔
      ((x = .a1 ∨ x = .d1) ∧ (y = .a3 ∨ y = .b2 ∨ y = .c)) ∨
        ((y = .a1 ∨ y = .d1) ∧ (x = .a3 ∨ x = .b2 ∨ x = .c)) := by rfl

instance instDecidableIsAlphaChangedPair (x y : BaseK1) : Decidable (IsAlphaChangedPair x y) :=
  decidable_of_iff _ (isAlphaChangedPair_iff x y).symm

/-- Predicate identifying unordered pairs `{x, y}` in `BaseK1` whose join in `AGPElem 0 0` is
`.beta 0` instead of `.top`. -/
def IsBetaChangedPair (x y : BaseK1) : Prop :=
  ((x = .a4 ∨ x = .d2) ∧ (y = .a2 ∨ y = .b1 ∨ y = .c)) ∨
    ((y = .a4 ∨ y = .d2) ∧ (x = .a2 ∨ x = .b1 ∨ x = .c))

/-- Definitional unfolding of `IsBetaChangedPair`. -/
theorem isBetaChangedPair_def (x y : BaseK1) :
    IsBetaChangedPair x y =
      (((x = .a4 ∨ x = .d2) ∧ (y = .a2 ∨ y = .b1 ∨ y = .c)) ∨
        ((y = .a4 ∨ y = .d2) ∧ (x = .a2 ∨ x = .b1 ∨ x = .c))) := by rfl

@[simp, grind =]
theorem isBetaChangedPair_iff (x y : BaseK1) :
    IsBetaChangedPair x y ↔
      ((x = .a4 ∨ x = .d2) ∧ (y = .a2 ∨ y = .b1 ∨ y = .c)) ∨
        ((y = .a4 ∨ y = .d2) ∧ (x = .a2 ∨ x = .b1 ∨ x = .c)) := by rfl

instance instDecidableIsBetaChangedPair (x y : BaseK1) : Decidable (IsBetaChangedPair x y) :=
  decidable_of_iff _ (isBetaChangedPair_iff x y).symm

private lemma agp00_alpha_least {z : AGPElem 0 0}
    (h1 : (AGPElem.a1 : AGPElem 0 0) ≤ z) (h3 : (AGPElem.a3 : AGPElem 0 0) ≤ z) :
    (AGPElem.alpha ⟨0, Nat.zero_lt_one⟩ : AGPElem 0 0) ≤ z := by
  rw [le_def] at h1 h3 ⊢
  cases z with
  | extra r => exact r.elim0
  | alpha j | beta j | gamma j | delta j | eps j | phi j =>
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hj; simp at h1 h3 ⊢
  | _ => simp at h1 h3 ⊢

private lemma agp00_beta_least {z : AGPElem 0 0}
    (h4 : (AGPElem.a4 : AGPElem 0 0) ≤ z) (h2 : (AGPElem.a2 : AGPElem 0 0) ≤ z) :
    (AGPElem.beta ⟨0, Nat.zero_lt_one⟩ : AGPElem 0 0) ≤ z := by
  rw [le_def] at h4 h2 ⊢
  cases z with
  | extra r => exact r.elim0
  | alpha j | beta j | gamma j | delta j | eps j | phi j =>
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hj; simp at h4 h2 ⊢
  | _ => simp at h4 h2 ⊢

private lemma embedK1_le_shell_cases {u : BaseK1} :
    (embedK1 u ≤ .eps ⟨0, Nat.zero_lt_one⟩ → u ≤ .b1) ∧
      (embedK1 u ≤ .phi ⟨0, Nat.zero_lt_one⟩ → u ≤ .b2) ∧
      (embedK1 u ≤ .delta ⟨0, Nat.zero_lt_one⟩ → u ≤ .c) ∧
      (embedK1 u ≤ .gamma ⟨0, Nat.zero_lt_one⟩ → u ≤ .c) ∧
      (embedK1 u ≤ .alpha ⟨0, Nat.zero_lt_one⟩ → u ≤ .d1 ∨ u ≤ .c) ∧
      (embedK1 u ≤ .beta ⟨0, Nat.zero_lt_one⟩ → u ≤ .d2 ∨ u ≤ .c) := by
  cases u <;> simp [le_def, baseK1_le_def]

private lemma baseK1_alpha_not_changed (x : BaseK1) :
    ∀ y : BaseK1, (x ≤ .d1 ∨ x ≤ .c) → (y ≤ .d1 ∨ y ≤ .c) → ¬ IsAlphaChangedPair x y →
      (x ≤ .d1 ∧ y ≤ .d1) ∨ (x ≤ .c ∧ y ≤ .c) := by
  cases x <;> decide

private lemma baseK1_beta_not_changed (x : BaseK1) :
    ∀ y : BaseK1, (x ≤ .d2 ∨ x ≤ .c) → (y ≤ .d2 ∨ y ≤ .c) → ¬ IsBetaChangedPair x y →
      (x ≤ .d2 ∧ y ≤ .d2) ∨ (x ≤ .c ∧ y ≤ .c) := by
  cases x <;> decide

private lemma embedK1_sup_formula (x y : BaseK1) :
    embedK1 x ⊔ embedK1 y =
      if IsAlphaChangedPair x y then .alpha ⟨0, Nat.zero_lt_one⟩
      else if IsBetaChangedPair x y then .beta ⟨0, Nat.zero_lt_one⟩
      else embedK1 (x ⊔ y) := by
  split_ifs with ha hb
  · refine le_antisymm ?_ ?_
    · rcases (isAlphaChangedPair_iff x y).mp ha with
          ⟨rfl | rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl | rfl⟩ <;>
        exact sup_le (by simp [le_def]) (by simp [le_def])
    · rcases (isAlphaChangedPair_iff x y).mp ha with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · have h1 : (.a1 : AGPElem 0 0) ≤ embedK1 x := by rcases hx with rfl | rfl <;> simp [le_def]
        have h3 : (.a3 : AGPElem 0 0) ≤ embedK1 y := by
          rcases hy with rfl | rfl | rfl <;> simp [le_def]
        exact agp00_alpha_least (h1.trans le_sup_left) (h3.trans le_sup_right)
      · have h1 : (.a1 : AGPElem 0 0) ≤ embedK1 y := by rcases hy with rfl | rfl <;> simp [le_def]
        have h3 : (.a3 : AGPElem 0 0) ≤ embedK1 x := by
          rcases hx with rfl | rfl | rfl <;> simp [le_def]
        exact agp00_alpha_least (h1.trans le_sup_right) (h3.trans le_sup_left)
  · refine le_antisymm ?_ ?_
    · rcases (isBetaChangedPair_iff x y).mp hb with
          ⟨rfl | rfl, rfl | rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl | rfl⟩ <;>
        exact sup_le (by simp [le_def]) (by simp [le_def])
    · rcases (isBetaChangedPair_iff x y).mp hb with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · have h4 : (.a4 : AGPElem 0 0) ≤ embedK1 x := by rcases hx with rfl | rfl <;> simp [le_def]
        have h2 : (.a2 : AGPElem 0 0) ≤ embedK1 y := by
          rcases hy with rfl | rfl | rfl <;> simp [le_def]
        exact agp00_beta_least (h4.trans le_sup_left) (h2.trans le_sup_right)
      · have h4 : (.a4 : AGPElem 0 0) ≤ embedK1 y := by rcases hy with rfl | rfl <;> simp [le_def]
        have h2 : (.a2 : AGPElem 0 0) ≤ embedK1 x := by
          rcases hx with rfl | rfl | rfl <;> simp [le_def]
        exact agp00_beta_least (h4.trans le_sup_right) (h2.trans le_sup_left)
  · refine le_antisymm
      (sup_le (embedK1_le_iff.mpr le_sup_left) (embedK1_le_iff.mpr le_sup_right)) ?_
    set z := embedK1 x ⊔ embedK1 y
    have hxz : embedK1 x ≤ z := le_sup_left
    have hyz : embedK1 y ≤ z := le_sup_right
    by_cases hmem : z ∈ Set.range embedK1
    · obtain ⟨u, hu⟩ := hmem
      rw [← hu] at hxz hyz ⊢
      exact embedK1_le_iff.mpr (sup_le (embedK1_le_iff.mp hxz) (embedK1_le_iff.mp hyz))
    · have hcompl : z ∈ (Set.range embedK1)ᶜ := hmem
      rw [range_embedK1_compl] at hcompl
      rcases hcompl with hz | hz | hz | hz | hz | hz <;> rw [hz] at hxz hyz ⊢
      · rcases baseK1_alpha_not_changed x y (embedK1_le_shell_cases.2.2.2.2.1 hxz)
            (embedK1_le_shell_cases.2.2.2.2.1 hyz) ha with ⟨hxd, hyd⟩ | ⟨hxc, hyc⟩
        · exact (embedK1_le_iff.mpr (sup_le hxd hyd)).trans (by simp [le_def])
        · exact (embedK1_le_iff.mpr (sup_le hxc hyc)).trans (by simp [le_def])
      · rcases baseK1_beta_not_changed x y (embedK1_le_shell_cases.2.2.2.2.2 hxz)
            (embedK1_le_shell_cases.2.2.2.2.2 hyz) hb with ⟨hxd, hyd⟩ | ⟨hxc, hyc⟩
        · exact (embedK1_le_iff.mpr (sup_le hxd hyd)).trans (by simp [le_def])
        · exact (embedK1_le_iff.mpr (sup_le hxc hyc)).trans (by simp [le_def])
      · exact (embedK1_le_iff.mpr (sup_le (embedK1_le_shell_cases.2.2.2.1 hxz)
          (embedK1_le_shell_cases.2.2.2.1 hyz))).trans (by simp [le_def])
      · exact (embedK1_le_iff.mpr (sup_le (embedK1_le_shell_cases.2.2.1 hxz)
          (embedK1_le_shell_cases.2.2.1 hyz))).trans (by simp [le_def])
      · exact (embedK1_le_iff.mpr (sup_le (embedK1_le_shell_cases.1 hxz)
          (embedK1_le_shell_cases.1 hyz))).trans (by simp [le_def])
      · exact (embedK1_le_iff.mpr (sup_le (embedK1_le_shell_cases.2.1 hxz)
          (embedK1_le_shell_cases.2.1 hyz))).trans (by simp [le_def])

/-- Exact characterization of all pairs `(x, y)` in `BaseK1` where `embedK1` preserves the join vs
where `embedK1 x ⊔ embedK1 y` lands in `{.alpha 0, .beta 0}`:
- `embedK1 x ⊔ embedK1 y = .alpha 0 ↔ IsAlphaChangedPair x y`,
- `embedK1 x ⊔ embedK1 y = .beta 0 ↔ IsBetaChangedPair x y`, and
- `embedK1 (x ⊔ y) = embedK1 x ⊔ embedK1 y ↔ ¬ IsAlphaChangedPair x y ∧ ¬ IsBetaChangedPair x y`. -/
theorem embedK1_sup_eq_iff (x y : BaseK1) :
    (embedK1 x ⊔ embedK1 y = .alpha ⟨0, Nat.zero_lt_one⟩ ↔ IsAlphaChangedPair x y) ∧
      (embedK1 x ⊔ embedK1 y = .beta ⟨0, Nat.zero_lt_one⟩ ↔ IsBetaChangedPair x y) ∧
      (embedK1 (x ⊔ y) = embedK1 x ⊔ embedK1 y ↔
        ¬ IsAlphaChangedPair x y ∧ ¬ IsBetaChangedPair x y) := by
  rw [embedK1_sup_formula x y]
  have hdisj : ¬ (IsAlphaChangedPair x y ∧ IsBetaChangedPair x y) := by
    cases x <;> cases y <;> decide
  have hna : ∀ u : BaseK1, embedK1 u ≠ .alpha ⟨0, Nat.zero_lt_one⟩ := fun u h ↦ by
    cases u <;> cases h
  have hnb : ∀ u : BaseK1, embedK1 u ≠ .beta ⟨0, Nat.zero_lt_one⟩ := fun u h ↦ by
    cases u <;> cases h
  split_ifs with ha hb
  · have hnb_pair : ¬ IsBetaChangedPair x y := fun hb' ↦ hdisj ⟨ha, hb'⟩
    exact ⟨iff_of_true rfl ha, ⟨fun h ↦ (by cases h), fun h ↦ absurd h hnb_pair⟩,
      ⟨fun h ↦ absurd h (hna _), fun h ↦ absurd ha h.1⟩⟩
  · exact ⟨⟨fun h ↦ (by cases h), fun h ↦ absurd h ha⟩, iff_of_true rfl hb,
      ⟨fun h ↦ absurd h (hnb _), fun h ↦ absurd hb h.2⟩⟩
  · exact ⟨⟨fun h ↦ absurd h (hna _), fun h ↦ absurd h ha⟩,
      ⟨fun h ↦ absurd h (hnb _), fun h ↦ absurd h hb⟩, iff_of_true rfl ⟨ha, hb⟩⟩

/-- Top element of `AGPElem m 0` expressed as the join `a1 ⊔ a2 ⊔ a3 ⊔ a4` of all four atoms. -/
theorem agpElem_top_eq_sup_four_atoms (m : ℕ) :
    (⊤ : AGPElem m 0) = .a1 ⊔ .a2 ⊔ .a3 ⊔ .a4 := by
  refine le_antisymm ?_ le_top
  rw [top_eq, top_eq_a1_sup_a4 m 0]
  exact sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left)) le_sup_right

/-- On `AGPElem m extra`, `delta j` is never strictly below `phi j` (in fact `phi j < delta j`). -/
theorem not_delta_lt_phi_agpElem (m extra : ℕ) (j : Fin (m + 1)) :
    ¬ ((AGPElem.delta j : AGPElem m extra) < .phi j) :=
  not_lt_of_gt (eps_lt_delta_and_phi_lt_delta m extra j).2

/-! ### 3. Planarity of `AGPElem m extra`, Inductive Shell Embedding, and Family `AGPK n` -/

/-- Straight-line planar order diagram on `AGPElem m extra` induced by the injective two-realizer
`(agpL1 m extra, agpL2 m extra)`. -/
noncomputable def agpPlanarDiagram (m extra : ℕ) :
    Order.PlanarOrderDiagram (AGPElem m extra) :=
  planarDiagramOfTwoRealizer (fun x ↦ (agpL1 m extra x : ℝ)) (fun x ↦ (agpL2 m extra x : ℝ))
    (Nat.cast_injective.comp (agpL1_inj m extra))
    (Nat.cast_injective.comp (agpL2_inj m extra))
    (fun x y ↦ by simp [le_def])

@[simp, grind =]
theorem agpPlanarDiagram_x (m extra : ℕ) (a : AGPElem m extra) :
    (agpPlanarDiagram m extra).x a = (agpL1 m extra a : ℝ) - (agpL2 m extra a : ℝ) := by
  unfold agpPlanarDiagram
  exact planarDiagramOfTwoRealizer_x _ _ _ _ _ a

@[simp, grind =]
theorem agpPlanarDiagram_y (m extra : ℕ) (a : AGPElem m extra) :
    (agpPlanarDiagram m extra).y a = (agpL1 m extra a : ℝ) + (agpL2 m extra a : ℝ) := by
  unfold agpPlanarDiagram
  exact planarDiagramOfTwoRealizer_y _ _ _ _ _ a

/-- Every `AGPElem m extra` is a planar lattice. -/
theorem isPlanarOrder_agpElem (m extra : ℕ) : Order.IsPlanarOrder (AGPElem m extra) :=
  ⟨agpPlanarDiagram m extra⟩

/-- Every `AGPElem m extra` is atom-generated. -/
theorem isAtomGenerated_agpElem (m extra : ℕ) : IsAtomGenerated (AGPElem m extra) := by
  rw [isAtomGenerated_iff, Order.sublatticeClosure_def, atoms_def]
  exact sublattice_closure_atoms_eq_top m extra

/-- The atom set `atoms (AGPElem m extra)` has cardinality `4 + extra`. -/
theorem natCard_atoms_agpElem (m extra : ℕ) :
    Nat.card (atoms (AGPElem m extra)) = 4 + extra := by
  rw [atoms_def]
  exact card_atoms_agpElem m extra

/-- Inductive shell-extension map `AGPElem m extra → AGPElem (m + 1) extra` shifting each shell
index `j : Fin (m + 1)` to `j.succ : Fin (m + 2)` while fixing all core, bound, and `extra`
elements, leaving the new innermost shell `{.alpha 0, .beta 0, .gamma 0, .delta 0, .eps 0, .phi 0}`
as its 6-element complement. -/
def embedShell (m extra : ℕ) : AGPElem m extra → AGPElem (m + 1) extra
  | .bot => .bot | .a1 => .a1 | .a2 => .a2 | .a3 => .a3 | .a4 => .a4
  | .b1 => .b1 | .b2 => .b2 | .c => .c | .d1 => .d1 | .d2 => .d2
  | .alpha j => .alpha j.succ | .beta j => .beta j.succ | .gamma j => .gamma j.succ
  | .delta j => .delta j.succ | .eps j => .eps j.succ | .phi j => .phi j.succ
  | .top => .top | .extra r => .extra r

@[simp] theorem embedShell_bot (m extra : ℕ) : embedShell m extra .bot = .bot := by rfl
@[simp] theorem embedShell_a1 (m extra : ℕ) : embedShell m extra .a1 = .a1 := by rfl
@[simp] theorem embedShell_a2 (m extra : ℕ) : embedShell m extra .a2 = .a2 := by rfl
@[simp] theorem embedShell_a3 (m extra : ℕ) : embedShell m extra .a3 = .a3 := by rfl
@[simp] theorem embedShell_a4 (m extra : ℕ) : embedShell m extra .a4 = .a4 := by rfl
@[simp] theorem embedShell_b1 (m extra : ℕ) : embedShell m extra .b1 = .b1 := by rfl
@[simp] theorem embedShell_b2 (m extra : ℕ) : embedShell m extra .b2 = .b2 := by rfl
@[simp] theorem embedShell_c (m extra : ℕ) : embedShell m extra .c = .c := by rfl
@[simp] theorem embedShell_d1 (m extra : ℕ) : embedShell m extra .d1 = .d1 := by rfl
@[simp] theorem embedShell_d2 (m extra : ℕ) : embedShell m extra .d2 = .d2 := by rfl
@[simp] theorem embedShell_alpha (m extra : ℕ) (j : Fin (m + 1)) :
    embedShell m extra (.alpha j) = .alpha j.succ := by rfl
@[simp] theorem embedShell_beta (m extra : ℕ) (j : Fin (m + 1)) :
    embedShell m extra (.beta j) = .beta j.succ := by rfl
@[simp] theorem embedShell_gamma (m extra : ℕ) (j : Fin (m + 1)) :
    embedShell m extra (.gamma j) = .gamma j.succ := by rfl
@[simp] theorem embedShell_delta (m extra : ℕ) (j : Fin (m + 1)) :
    embedShell m extra (.delta j) = .delta j.succ := by rfl
@[simp] theorem embedShell_eps (m extra : ℕ) (j : Fin (m + 1)) :
    embedShell m extra (.eps j) = .eps j.succ := by rfl
@[simp] theorem embedShell_phi (m extra : ℕ) (j : Fin (m + 1)) :
    embedShell m extra (.phi j) = .phi j.succ := by rfl
@[simp] theorem embedShell_top (m extra : ℕ) : embedShell m extra .top = .top := by rfl
@[simp] theorem embedShell_extra (m extra : ℕ) (r : Fin extra) :
    embedShell m extra (.extra r) = .extra r := by rfl

private def shiftL1 (m v : ℕ) : ℕ :=
  if v ≤ 3 then v else if v ≤ m + 8 then v + 1 else if v = m + 9 then m + 14 else v + 6

private def shiftL2 (m extra v : ℕ) : ℕ :=
  if v ≤ extra then v else extra + shiftL1 m (v - extra)

private lemma strictMono_shiftL1 (m : ℕ) : StrictMono (shiftL1 m) := by
  intro a b hab
  dsimp only [shiftL1]
  split_ifs <;> omega

private lemma strictMono_shiftL2 (m extra : ℕ) : StrictMono (shiftL2 m extra) := by
  intro a b hab
  dsimp only [shiftL2]
  split_ifs with ha hb
  · exact hab
  · have hpos : 1 ≤ shiftL1 m (b - extra) := by
      have h1 : 1 ≤ b - extra := by omega
      calc 1 = shiftL1 m 1 := by simp [shiftL1]
        _ ≤ shiftL1 m (b - extra) := (strictMono_shiftL1 m).monotone h1
    omega
  · omega
  · exact Nat.add_lt_add_left (strictMono_shiftL1 m (by omega)) extra

private lemma agpL1_embedShell (m extra : ℕ) (x : AGPElem m extra) :
    agpL1 (m + 1) extra (embedShell m extra x) = shiftL1 m (agpL1 m extra x) := by
  cases x <;> (try have := ‹Fin _›.isLt) <;>
    simp only [embedShell_bot, embedShell_a1, embedShell_a2, embedShell_a3, embedShell_a4,
      embedShell_b1, embedShell_b2, embedShell_c, embedShell_d1, embedShell_d2, embedShell_alpha,
      embedShell_beta, embedShell_gamma, embedShell_delta, embedShell_eps, embedShell_phi,
      embedShell_top, embedShell_extra, agpL1_bot, agpL1_a1, agpL1_a2, agpL1_a3, agpL1_a4,
      agpL1_b1, agpL1_b2, agpL1_c, agpL1_d1, agpL1_d2, agpL1_alpha, agpL1_beta_def, agpL1_gamma,
      agpL1_delta, agpL1_eps, agpL1_phi_def, agpL1_top, agpL1_extra, Fin.val_succ, shiftL1] <;>
    (repeat split_ifs at *) <;> omega

private lemma agpL2_embedShell (m extra : ℕ) (x : AGPElem m extra) :
    agpL2 (m + 1) extra (embedShell m extra x) = shiftL2 m extra (agpL2 m extra x) := by
  cases x <;> (try have := ‹Fin _›.isLt) <;>
    simp only [embedShell_bot, embedShell_a1, embedShell_a2, embedShell_a3, embedShell_a4,
      embedShell_b1, embedShell_b2, embedShell_c, embedShell_d1, embedShell_d2, embedShell_alpha,
      embedShell_beta, embedShell_gamma, embedShell_delta, embedShell_eps, embedShell_phi,
      embedShell_top, embedShell_extra, agpL2_bot, agpL2_a1, agpL2_a2, agpL2_a3, agpL2_a4,
      agpL2_b1, agpL2_b2, agpL2_c, agpL2_d1, agpL2_d2, agpL2_alpha_def, agpL2_beta, agpL2_gamma,
      agpL2_delta, agpL2_eps_def, agpL2_phi, agpL2_top, agpL2_extra, Fin.val_succ, shiftL2,
      shiftL1, Nat.add_sub_cancel_left] <;>
    (repeat split_ifs at *) <;> omega

/-- `embedShell m extra` is injective. -/
theorem embedShell_injective (m extra : ℕ) : Function.Injective (embedShell m extra) := by
  intro x y h
  have h1 := congrArg (agpL1 (m + 1) extra) h
  rw [agpL1_embedShell, agpL1_embedShell] at h1
  exact agpL1_inj m extra ((strictMono_shiftL1 m).injective h1)

@[simp, grind =]
theorem embedShell_inj (m extra : ℕ) {x y : AGPElem m extra} :
    embedShell m extra x = embedShell m extra y ↔ x = y :=
  (embedShell_injective m extra).eq_iff

/-- `embedShell m extra` is an order embedding:
`embedShell m extra x ≤ embedShell m extra y ↔ x ≤ y`. -/
@[simp, grind =]
theorem embedShell_le_iff (m extra : ℕ) {x y : AGPElem m extra} :
    embedShell m extra x ≤ embedShell m extra y ↔ x ≤ y := by
  rw [le_def, le_def, agpL1_embedShell, agpL1_embedShell, agpL2_embedShell, agpL2_embedShell,
    (strictMono_shiftL1 m).le_iff_le, (strictMono_shiftL2 m extra).le_iff_le]

/-- The complement of `Set.range (embedShell m extra)` in `AGPElem (m + 1) extra` is precisely the
6-element innermost shell `{.alpha 0, .beta 0, .gamma 0, .delta 0, .eps 0, .phi 0}`. -/
theorem range_embedShell_compl (m extra : ℕ) :
    (Set.range (embedShell m extra))ᶜ =
      ({.alpha 0, .beta 0, .gamma 0, .delta 0, .eps 0, .phi 0} : Set (AGPElem (m + 1) extra)) := by
  ext z
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases z with
  | bot => exact ⟨fun h ↦ (h ⟨.bot, rfl⟩).elim, by simp⟩
  | a1 => exact ⟨fun h ↦ (h ⟨.a1, rfl⟩).elim, by simp⟩
  | a2 => exact ⟨fun h ↦ (h ⟨.a2, rfl⟩).elim, by simp⟩
  | a3 => exact ⟨fun h ↦ (h ⟨.a3, rfl⟩).elim, by simp⟩
  | a4 => exact ⟨fun h ↦ (h ⟨.a4, rfl⟩).elim, by simp⟩
  | b1 => exact ⟨fun h ↦ (h ⟨.b1, rfl⟩).elim, by simp⟩
  | b2 => exact ⟨fun h ↦ (h ⟨.b2, rfl⟩).elim, by simp⟩
  | c => exact ⟨fun h ↦ (h ⟨.c, rfl⟩).elim, by simp⟩
  | d1 => exact ⟨fun h ↦ (h ⟨.d1, rfl⟩).elim, by simp⟩
  | d2 => exact ⟨fun h ↦ (h ⟨.d2, rfl⟩).elim, by simp⟩
  | top => exact ⟨fun h ↦ (h ⟨.top, rfl⟩).elim, by simp⟩
  | extra r => exact ⟨fun h ↦ (h ⟨.extra r, rfl⟩).elim, by simp⟩
  | alpha j =>
    refine Fin.cases ⟨fun h ↦ by simp, fun _ ⟨x, hx⟩ ↦ by cases x <;> simp at hx⟩
      (fun i ↦ ⟨fun h ↦ (h ⟨.alpha i, rfl⟩).elim, by simp [Fin.succ_ne_zero]⟩) j
  | beta j =>
    refine Fin.cases ⟨fun h ↦ by simp, fun _ ⟨x, hx⟩ ↦ by cases x <;> simp at hx⟩
      (fun i ↦ ⟨fun h ↦ (h ⟨.beta i, rfl⟩).elim, by simp [Fin.succ_ne_zero]⟩) j
  | gamma j =>
    refine Fin.cases ⟨fun h ↦ by simp, fun _ ⟨x, hx⟩ ↦ by cases x <;> simp at hx⟩
      (fun i ↦ ⟨fun h ↦ (h ⟨.gamma i, rfl⟩).elim, by simp [Fin.succ_ne_zero]⟩) j
  | delta j =>
    refine Fin.cases ⟨fun h ↦ by simp, fun _ ⟨x, hx⟩ ↦ by cases x <;> simp at hx⟩
      (fun i ↦ ⟨fun h ↦ (h ⟨.delta i, rfl⟩).elim, by simp [Fin.succ_ne_zero]⟩) j
  | eps j =>
    refine Fin.cases ⟨fun h ↦ by simp, fun _ ⟨x, hx⟩ ↦ by cases x <;> simp at hx⟩
      (fun i ↦ ⟨fun h ↦ (h ⟨.eps i, rfl⟩).elim, by simp [Fin.succ_ne_zero]⟩) j
  | phi j =>
    refine Fin.cases ⟨fun h ↦ by simp, fun _ ⟨x, hx⟩ ↦ by cases x <;> simp at hx⟩
      (fun i ↦ ⟨fun h ↦ (h ⟨.phi i, rfl⟩).elim, by simp [Fin.succ_ne_zero]⟩) j

/-- The complement of `Set.range (embedShell m extra)` has cardinality `6`. -/
theorem natCard_range_embedShell_compl (m extra : ℕ) :
    Nat.card ↥(Set.range (embedShell m extra))ᶜ = 6 := by
  rw [range_embedShell_compl]
  let s : Finset (AGPElem (m + 1) extra) :=
    {.alpha 0, .beta 0, .gamma 0, .delta 0, .eps 0, .phi 0}
  have hs : (s : Set (AGPElem (m + 1) extra)) =
      {.alpha 0, .beta 0, .gamma 0, .delta 0, .eps 0, .phi 0} := by
    ext x; simp [s]
  rw [← hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  simp [s]

private lemma shiftL1_ge_of_ge {m v : ℕ} :
    (4 ≤ shiftL1 m v → 5 ≤ shiftL1 m v) ∧
      (m + 10 ≤ shiftL1 m v → m + 14 ≤ shiftL1 m v) ∧
      (m + 15 ≤ shiftL1 m v → m + 16 ≤ shiftL1 m v) := by
  dsimp only [shiftL1]
  refine ⟨?_, ?_, ?_⟩ <;> (split_ifs <;> omega)

private lemma exists_gt_embedShell_of_not_mem_range (m extra : ℕ) {w : AGPElem (m + 1) extra}
    (hw : w ∉ Set.range (embedShell m extra)) :
    ∃ z : AGPElem m extra, w < embedShell m extra z ∧
      ∀ u : AGPElem m extra, w ≤ embedShell m extra u →
        embedShell m extra z ≤ embedShell m extra u := by
  have hmem : w ∈ (Set.range (embedShell m extra))ᶜ := hw
  rw [range_embedShell_compl] at hmem
  have h0_lt : (0 : Fin (m + 2)).1 < m + 1 := Nat.zero_lt_succ m
  have h0_val : (0 : Fin (m + 2)).1 = 0 := rfl
  let j0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
  have hj0_succ_ne : j0.succ.1 ≠ 0 := by simp
  have hel1 : ∀ u : AGPElem m extra,
      agpL1 (m + 1) extra (embedShell m extra u) = m + 14 → u = .phi j0 := by
    intro u hu
    rw [agpL1_embedShell] at hu
    have hv : agpL1 m extra u = m + 9 := by dsimp only [shiftL1] at hu; split_ifs at hu <;> omega
    exact agpL1_inj m extra (hv.trans (agpL1_phi_of_zero (j := j0) rfl).symm)
  have hel2 : ∀ u : AGPElem m extra,
      agpL2 (m + 1) extra (embedShell m extra u) = extra + (m + 14) → u = .eps j0 := by
    intro u hu
    rw [agpL2_embedShell] at hu
    have hv : agpL2 m extra u = extra + (m + 9) := by
      dsimp only [shiftL2, shiftL1] at hu; split_ifs at hu <;> omega
    exact agpL2_inj m extra (hv.trans (agpL2_eps_of_zero (j := j0) rfl).symm)
  have hdelta_min : ∀ u : AGPElem m extra,
      (.delta 0 : AGPElem (m + 1) extra) ≤ embedShell m extra u →
        embedShell m extra (.delta j0) ≤ embedShell m extra u := by
    intro u hu
    rw [le_def] at hu ⊢
    simp only [agpL1_delta, agpL2_delta, h0_val, embedShell_delta, Fin.val_succ] at hu ⊢
    obtain ⟨hu1, hu2⟩ := hu
    have h1_14 : m + 14 ≤ agpL1 (m + 1) extra (embedShell m extra u) := by
      rw [agpL1_embedShell] at hu1 ⊢
      exact (shiftL1_ge_of_ge (m := m)).2.1 (by omega)
    have h2_14 : extra + (m + 14) ≤ agpL2 (m + 1) extra (embedShell m extra u) := by
      rw [agpL2_embedShell] at hu2 ⊢
      dsimp only [shiftL2, shiftL1] at hu2 ⊢; split_ifs at hu2 ⊢ <;> omega
    rcases eq_or_lt_of_le h1_14 with heq | hlt
    · have hu_eq := hel1 u heq.symm; subst hu_eq
      simp only [embedShell_phi, agpL2_phi, Fin.val_succ] at h2_14; omega
    · have h1' : m + 16 ≤ agpL1 (m + 1) extra (embedShell m extra u) := by
        rw [agpL1_embedShell] at hlt ⊢
        exact (shiftL1_ge_of_ge (m := m)).2.2 (by omega)
      rcases eq_or_lt_of_le h2_14 with heq2 | hlt2
      · have hu_eq := hel2 u heq2.symm; subst hu_eq
        simp only [embedShell_eps, agpL1_eps, Fin.val_succ] at h1'; omega
      · have h2' : extra + (m + 16) ≤ agpL2 (m + 1) extra (embedShell m extra u) := by
          rw [agpL2_embedShell] at hlt2 ⊢
          dsimp only [shiftL2, shiftL1] at hlt2 ⊢; split_ifs at hlt2 ⊢ <;> omega
        exact ⟨by omega, by omega⟩
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨.delta j0, ?_, fun u hu ↦ hdelta_min u (le_trans ?_ hu)⟩
    · simp only [lt_iff_agpL, embedShell_delta, agpL1_alpha, agpL1_delta, agpL2_alpha_of_lt h0_lt,
        agpL2_delta, Fin.val_succ, h0_val]; omega
    · simp only [le_def, agpL1_delta, agpL1_alpha, agpL2_delta, agpL2_alpha_of_lt h0_lt, h0_val]
      omega
  · refine ⟨.delta j0, ?_, fun u hu ↦ hdelta_min u (le_trans ?_ hu)⟩
    · simp only [lt_iff_agpL, embedShell_delta, agpL1_beta_of_lt h0_lt, agpL1_delta, agpL2_beta,
        agpL2_delta, Fin.val_succ, h0_val]; omega
    · simp only [le_def, agpL1_delta, agpL1_beta_of_lt h0_lt, agpL2_delta, agpL2_beta, h0_val]
      omega
  · refine ⟨.delta j0, ?_, fun u hu ↦ hdelta_min u (le_trans ?_ hu)⟩
    · simp only [lt_iff_agpL, embedShell_delta, agpL1_gamma, agpL1_delta, agpL2_gamma,
        agpL2_delta, Fin.val_succ, h0_val]; omega
    · simp only [le_def, agpL1_delta, agpL1_gamma, agpL2_delta, agpL2_gamma, h0_val]; omega
  · refine ⟨.delta j0, ?_, hdelta_min⟩
    simp only [lt_iff_agpL, embedShell_delta, agpL1_delta, agpL2_delta, Fin.val_succ, h0_val]
    omega
  · refine ⟨.eps j0, ?_, fun u hu ↦ ?_⟩
    · simp only [lt_iff_agpL, embedShell_eps, agpL1_eps, agpL2_eps_of_zero h0_val,
        agpL2_eps_of_ne_zero hj0_succ_ne, Fin.val_succ, h0_val]; omega
    · rw [le_def] at hu ⊢
      simp only [agpL1_eps, agpL2_eps_of_zero h0_val, h0_val, embedShell_eps,
        agpL2_eps_of_ne_zero hj0_succ_ne, Fin.val_succ] at hu ⊢
      obtain ⟨hu1, hu2⟩ := hu
      have h1' : 5 ≤ agpL1 (m + 1) extra (embedShell m extra u) := by
        rw [agpL1_embedShell] at hu1 ⊢
        exact (shiftL1_ge_of_ge (m := m)).1 hu1
      have h2' : extra + (m + 14) ≤ agpL2 (m + 1) extra (embedShell m extra u) := by
        rw [agpL2_embedShell] at hu2 ⊢
        dsimp only [shiftL2, shiftL1] at hu2 ⊢; split_ifs at hu2 ⊢ <;> omega
      exact ⟨by omega, by omega⟩
  · refine ⟨.phi j0, ?_, fun u hu ↦ ?_⟩
    · simp only [lt_iff_agpL, embedShell_phi, agpL1_phi_of_zero h0_val,
        agpL1_phi_of_ne_zero hj0_succ_ne, agpL2_phi, Fin.val_succ, h0_val]
      omega
    · rw [le_def] at hu ⊢
      simp only [agpL1_phi_of_zero h0_val, agpL2_phi, h0_val, embedShell_phi,
        agpL1_phi_of_ne_zero hj0_succ_ne, Fin.val_succ] at hu ⊢
      obtain ⟨hu1, hu2⟩ := hu
      have h1' : m + 14 ≤ agpL1 (m + 1) extra (embedShell m extra u) := by
        rw [agpL1_embedShell] at hu1 ⊢
        exact (shiftL1_ge_of_ge (m := m)).2.1 (by omega)
      have h2' : extra + 5 ≤ agpL2 (m + 1) extra (embedShell m extra u) := by
        rw [agpL2_embedShell] at hu2 ⊢
        dsimp only [shiftL2, shiftL1] at hu2 ⊢; split_ifs at hu2 ⊢ <;> omega
      exact ⟨by omega, by omega⟩

/-- `embedShell m extra` preserves binary meets, exhibiting `AGPElem m extra` as a
meet-subsemilattice of `AGPElem (m + 1) extra`. -/
@[simp]
theorem embedShell_inf (m extra : ℕ) (x y : AGPElem m extra) :
    embedShell m extra (x ⊓ y) = embedShell m extra x ⊓ embedShell m extra y := by
  refine le_antisymm
    (le_inf ((embedShell_le_iff m extra).mpr inf_le_left)
      ((embedShell_le_iff m extra).mpr inf_le_right)) ?_
  by_cases hmem : embedShell m extra x ⊓ embedShell m extra y ∈ Set.range (embedShell m extra)
  · obtain ⟨z, hz⟩ := hmem
    rw [← hz, embedShell_le_iff]
    exact le_inf ((embedShell_le_iff m extra).mp (hz ▸ inf_le_left))
      ((embedShell_le_iff m extra).mp (hz ▸ inf_le_right))
  · obtain ⟨z, hlt, hmin⟩ := exists_gt_embedShell_of_not_mem_range m extra hmem
    exact (hlt.not_ge (le_inf (hmin x inf_le_left) (hmin y inf_le_right))).elim

/-- The inductive sequence `K_n` (`n ≥ 1`, totalized at `n = 0` as `BaseK1`) of 4-atom planar
lattices: `AGPK 1 = BaseK1` (`11` elements) and `AGPK (m + 2) = AGPElem m 0` (`6 * m + 17`
elements). -/
@[expose]
def AGPK : ℕ → Type
  | 0 | 1 => BaseK1
  | m + 2 => AGPElem m 0

/-- Decidable equality on `AGPK n`. -/
instance instDecidableEqAGPK : (n : ℕ) → DecidableEq (AGPK n)
  | 0 | 1 => inferInstanceAs (DecidableEq BaseK1)
  | m + 2 => inferInstanceAs (DecidableEq (AGPElem m 0))

/-- Finite enumeration on `AGPK n`. -/
instance instFintypeAGPK : (n : ℕ) → Fintype (AGPK n)
  | 0 | 1 => inferInstanceAs (Fintype BaseK1)
  | m + 2 => inferInstanceAs (Fintype (AGPElem m 0))

/-- Lattice structure on `AGPK n`. -/
instance instLatticeAGPK : (n : ℕ) → Lattice (AGPK n)
  | 0 | 1 => inferInstanceAs (Lattice BaseK1)
  | m + 2 => inferInstanceAs (Lattice (AGPElem m 0))

/-- Bounded order on `AGPK n`. -/
instance instBoundedOrderAGPK : (n : ℕ) → BoundedOrder (AGPK n)
  | 0 | 1 => inferInstanceAs (BoundedOrder BaseK1)
  | m + 2 => inferInstanceAs (BoundedOrder (AGPElem m 0))

/-- Canonical straight-line planar order diagram on `AGPK n`. -/
noncomputable def agpKPlanarDiagram : (n : ℕ) → Order.PlanarOrderDiagram (AGPK n)
  | 0 | 1 => baseK1PlanarDiagram
  | m + 2 => agpPlanarDiagram m 0

/-- Every `AGPK n` is a planar lattice. -/
theorem isPlanarOrder_agpK (n : ℕ) : Order.IsPlanarOrder (AGPK n) :=
  ⟨agpKPlanarDiagram n⟩

/-- Every `AGPK n` is atom-generated. -/
theorem isAtomGenerated_agpK : (n : ℕ) → IsAtomGenerated (AGPK n)
  | 0 | 1 => isAtomGenerated_baseK1
  | m + 2 => isAtomGenerated_agpElem m 0

/-- Every `AGPK n` has exactly `4` atoms. -/
theorem card_atoms_agpK : (n : ℕ) → Nat.card (atoms (AGPK n)) = 4
  | 0 | 1 => card_atoms_baseK1
  | m + 2 => natCard_atoms_agpElem m 0

/-- For every `n ≥ 1`, `AGPK n` has `6 * n + 5` elements (`11, 17, 23, …`). -/
theorem natCard_agpK {n : ℕ} (hn : 1 ≤ n) : Nat.card (AGPK n) = 6 * n + 5 := by
  rcases n with _ | _ | m
  · omega
  · exact natCard_baseK1
  · change Nat.card (AGPElem m 0) = 6 * (m + 2) + 5
    rw [natCard_agpElem]
    omega

/-- Each inductive step from `AGPK n` to `AGPK (n + 1)` (`n ≥ 1`) adds exactly `6` elements. -/
theorem natCard_agpK_succ {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (AGPK (n + 1)) = Nat.card (AGPK n) + 6 := by
  rw [natCard_agpK (by omega), natCard_agpK hn]
  omega

/-- Inductive meet-subsemilattice transition embedding `AGPK (n + 1) → AGPK (n + 2)` (`embedK1` at
`n = 0`, `embedShell m 0` at `n = m + 1`). -/
def embedAGPKSucc : (n : ℕ) → AGPK (n + 1) → AGPK (n + 2)
  | 0 => embedK1
  | m + 1 => embedShell m 0

/-- Every step `embedAGPKSucc n` in the `AGPK` tower is an order embedding and meet-subsemilattice
homomorphism whose complement has cardinality `6`. -/
theorem embedAGPKSucc_spec (n : ℕ) :
    Function.Injective (embedAGPKSucc n) ∧
      (∀ x y : AGPK (n + 1), embedAGPKSucc n x ≤ embedAGPKSucc n y ↔ x ≤ y) ∧
      (∀ x y : AGPK (n + 1),
        embedAGPKSucc n (x ⊓ y) = embedAGPKSucc n x ⊓ embedAGPKSucc n y) ∧
      Nat.card ↥(Set.range (embedAGPKSucc n))ᶜ = 6 := by
  rcases n with _ | m
  · refine ⟨embedK1_injective, fun x y ↦ embedK1_le_iff, embedK1_inf, ?_⟩
    change Nat.card ↥(Set.range embedK1)ᶜ = 6
    rw [range_embedK1_compl]
    let s : Finset (AGPElem 0 0) :=
      {.alpha ⟨0, Nat.zero_lt_one⟩, .beta ⟨0, Nat.zero_lt_one⟩, .gamma ⟨0, Nat.zero_lt_one⟩,
        .delta ⟨0, Nat.zero_lt_one⟩, .eps ⟨0, Nat.zero_lt_one⟩, .phi ⟨0, Nat.zero_lt_one⟩}
    have hs : (s : Set (AGPElem 0 0)) =
        {.alpha ⟨0, Nat.zero_lt_one⟩, .beta ⟨0, Nat.zero_lt_one⟩, .gamma ⟨0, Nat.zero_lt_one⟩,
          .delta ⟨0, Nat.zero_lt_one⟩, .eps ⟨0, Nat.zero_lt_one⟩, .phi ⟨0, Nat.zero_lt_one⟩} := by
      ext z; simp [s]
    rw [← hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    simp [s]
  · exact ⟨embedShell_injective m 0, fun x y ↦ embedShell_le_iff m 0, embedShell_inf m 0,
      natCard_range_embedShell_compl m 0⟩

/-! ### 4. Arbitrarily Large AGP Planar Lattices (``) and Boundary Sharpness -/

/-- **Existence of arbitrarily large atom-generated planar lattices**: for every pair of integers
`k, n` with `1 < k` and `3 < n`, there exists a finite bounded planar lattice `L` generated by its
`n` atoms and having strictly more than `k` elements. -/
theorem exists_planar_agp_lattice {k n : ℤ} (hk : 1 < k) (hn : 3 < n) :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Finite L),
      Order.IsPlanarOrder L ∧ IsAtomGenerated L ∧
        (Nat.card (atoms L) : ℤ) = n ∧ k < (Nat.card L : ℤ) := by
  let m : ℕ := (k - 2).toNat
  let extra : ℕ := (n - 4).toNat
  have hm : (m : ℤ) = k - 2 := Int.toNat_of_nonneg (by omega)
  have hextra : (extra : ℤ) = n - 4 := Int.toNat_of_nonneg (by omega)
  refine ⟨AGPElem m extra, inferInstance, inferInstance, inferInstance,
    isPlanarOrder_agpElem m extra, isAtomGenerated_agpElem m extra, ?_, ?_⟩
  · rw [natCard_atoms_agpElem]
    push_cast
    omega
  · rw [natCard_agpElem]
    push_cast
    omega

/-- Natural-number companion to `exists_planar_agp_lattice`: for every `k, n : ℕ` with `1 < k` and
`3 < n`, there exists a finite bounded planar lattice `L` generated by its `n` atoms with
`k < Nat.card L`. -/
theorem exists_planar_agp_lattice_nat {k n : ℕ} (hk : 1 < k) (hn : 3 < n) :
    ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (_ : Finite L),
      Order.IsPlanarOrder L ∧ IsAtomGenerated L ∧
        Nat.card (atoms L) = n ∧ k < Nat.card L := by
  let m : ℕ := k - 2
  let extra : ℕ := n - 4
  have hm : m + 2 = k := Nat.sub_add_cancel (by omega)
  have hextra : 4 + extra = n := Nat.add_sub_of_le (by omega)
  refine ⟨AGPElem m extra, inferInstance, inferInstance, inferInstance,
    isPlanarOrder_agpElem m extra, isAtomGenerated_agpElem m extra, ?_, ?_⟩
  · rw [natCard_atoms_agpElem, hextra]
  · rw [natCard_agpElem]
    omega

private lemma adj_fin4_of_ordConnected {i j : Fin 4} (hij : i ≠ j)
    (hbt : ∀ k : Fin 4, (i ≤ k ∧ k ≤ j) ∨ (j ≤ k ∧ k ≤ i) → k = i ∨ k = j) :
    i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  by_contra hnot
  rcases lt_or_gt_of_ne hij_val with hlt | hgt
  · let mid : Fin 4 := ⟨i.1 + 1, by omega⟩
    have hmid := hbt mid (Or.inl ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩)
    rcases hmid with h1 | h2
    · have := congrArg Fin.val h1; dsimp [mid] at this; omega
    · have := congrArg Fin.val h2; dsimp [mid] at this; omega
  · let mid : Fin 4 := ⟨j.1 + 1, by omega⟩
    have hmid := hbt mid (Or.inr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩)
    rcases hmid with h1 | h2
    · have := congrArg Fin.val h1; dsimp [mid] at this; omega
    · have := congrArg Fin.val h2; dsimp [mid] at this; omega

private lemma fin4_path_cases {i₁ i₂ i₃ i₄ : Fin 4}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (hadj12 : i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1)
    (hadj23 : i₂.1 + 1 = i₃.1 ∨ i₃.1 + 1 = i₂.1)
    (hadj34 : i₃.1 + 1 = i₄.1 ∨ i₄.1 + 1 = i₃.1) :
    (i₁ = 0 ∧ i₂ = 1 ∧ i₃ = 2 ∧ i₄ = 3) ∨ (i₁ = 3 ∧ i₂ = 2 ∧ i₃ = 1 ∧ i₄ = 0) := by
  have v12 : i₁.1 ≠ i₂.1 := fun h ↦ h12 (Fin.ext h)
  have v13 : i₁.1 ≠ i₃.1 := fun h ↦ h13 (Fin.ext h)
  have v14 : i₁.1 ≠ i₄.1 := fun h ↦ h14 (Fin.ext h)
  have v23 : i₂.1 ≠ i₃.1 := fun h ↦ h23 (Fin.ext h)
  have v24 : i₂.1 ≠ i₄.1 := fun h ↦ h24 (Fin.ext h)
  have v34 : i₃.1 ≠ i₄.1 := fun h ↦ h34 (Fin.ext h)
  have hval : (i₁.1 = 0 ∧ i₂.1 = 1 ∧ i₃.1 = 2 ∧ i₄.1 = 3) ∨
      (i₁.1 = 3 ∧ i₂.1 = 2 ∧ i₃.1 = 1 ∧ i₄.1 = 0) := by omega
  rcases hval with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · exact Or.inl ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩
  · exact Or.inr ⟨Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4⟩

private lemma atom_le_d1_iff (m : ℕ) {a : AGPElem m 0} (ha : IsAtom a) :
    a ≤ .d1 ↔ a = .a1 ∨ a = .a2 := by
  rcases (isAtom_agpElem_iff a).mp ha with rfl | rfl | rfl | rfl | ⟨r, _⟩
  · exact iff_of_true (le_def.mpr ⟨by simp, by simp⟩) (by simp)
  · exact iff_of_true (le_def.mpr ⟨by simp, by simp; omega⟩) (by simp)
  · exact iff_of_false (fun h ↦ by have := (le_def.mp h).1; simp at this) (by simp)
  · exact iff_of_false (fun h ↦ by have := (le_def.mp h).1; simp at this; omega) (by simp)
  · exact r.elim0

private lemma atom_le_c_iff (m : ℕ) {a : AGPElem m 0} (ha : IsAtom a) :
    a ≤ .c ↔ a = .a2 ∨ a = .a3 := by
  rcases (isAtom_agpElem_iff a).mp ha with rfl | rfl | rfl | rfl | ⟨r, _⟩
  · exact iff_of_false (fun h ↦ by have := (le_def.mp h).2; simp at this; omega) (by simp)
  · exact iff_of_true (le_def.mpr ⟨by simp, by simp⟩) (by simp)
  · exact iff_of_true (le_def.mpr ⟨by simp, by simp⟩) (by simp)
  · exact iff_of_false (fun h ↦ by have := (le_def.mp h).1; simp at this; omega) (by simp)
  · exact r.elim0

private lemma atom_le_d2_iff (m : ℕ) {a : AGPElem m 0} (ha : IsAtom a) :
    a ≤ .d2 ↔ a = .a3 ∨ a = .a4 := by
  rcases (isAtom_agpElem_iff a).mp ha with rfl | rfl | rfl | rfl | ⟨r, _⟩
  · exact iff_of_false (fun h ↦ by have := (le_def.mp h).2; simp at this; omega) (by simp)
  · exact iff_of_false (fun h ↦ by have := (le_def.mp h).2; simp at this) (by simp)
  · exact iff_of_true (le_def.mpr ⟨by simp; omega, by simp⟩) (by simp)
  · exact iff_of_true (le_def.mpr ⟨by simp, by simp⟩) (by simp)
  · exact r.elim0

/-- In every planar order diagram `D` of `AGPElem m 0` (`K_{m+2}`), the left boundary chain
`Order.leftBoundary D` has exact cardinality `5 = 4 + 1`. -/
theorem card_leftBoundary_agpElem_zero (m : ℕ) (D : Order.PlanarOrderDiagram (AGPElem m 0)) :
    Nat.card (Order.leftBoundary D) = 5 := by
  rw [← leftBoundaryAtomChain_eq_leftBoundary D (isAtomGenerated_agpElem m 0)]
  have hcard : Nat.card (atoms (AGPElem m 0)) = 4 := natCard_atoms_agpElem m 0
  let castF : Fin 4 → Fin (Nat.card (atoms (AGPElem m 0))) := Fin.cast hcard.symm
  let enum4 : Fin 4 → AGPElem m 0 := fun i ↦ atomEnum D (castF i)
  have henum_inj : Function.Injective enum4 :=
    (atomEnum_injective D).comp (Fin.cast_injective hcard.symm)
  have hex4 : ∀ a : AGPElem m 0, IsAtom a → ∃ i : Fin 4, enum4 i = a := fun a ha ↦ by
    obtain ⟨k, rfl⟩ := exists_atomEnum_eq D ha
    exact ⟨Fin.cast hcard k, congrArg (atomEnum D) (Fin.ext rfl)⟩
  obtain ⟨i₁, hi₁⟩ := hex4 .a1 ((isAtom_agpElem_iff .a1).mpr (by simp))
  obtain ⟨i₂, hi₂⟩ := hex4 .a2 ((isAtom_agpElem_iff .a2).mpr (by simp))
  obtain ⟨i₃, hi₃⟩ := hex4 .a3 ((isAtom_agpElem_iff .a3).mpr (by simp))
  obtain ⟨i₄, hi₄⟩ := hex4 .a4 ((isAtom_agpElem_iff .a4).mpr (by simp))
  have h12 : i₁ ≠ i₂ := fun h ↦ by have := hi₁.symm.trans (h ▸ hi₂); cases this
  have h13 : i₁ ≠ i₃ := fun h ↦ by have := hi₁.symm.trans (h ▸ hi₃); cases this
  have h14 : i₁ ≠ i₄ := fun h ↦ by have := hi₁.symm.trans (h ▸ hi₄); cases this
  have h23 : i₂ ≠ i₃ := fun h ↦ by have := hi₂.symm.trans (h ▸ hi₃); cases this
  have h24 : i₂ ≠ i₄ := fun h ↦ by have := hi₂.symm.trans (h ▸ hi₄); cases this
  have h34 : i₃ ≠ i₄ := fun h ↦ by have := hi₃.symm.trans (h ▸ hi₄); cases this
  have hord : ∀ (u : AGPElem m 0) {p q : Fin 4}, enum4 p ≤ u → enum4 q ≤ u →
      ∀ k : Fin 4, (p ≤ k ∧ k ≤ q) ∨ (q ≤ k ∧ k ≤ p) → enum4 k ≤ u := by
    intro u p q hp hq k hbet
    have hp' : castF p ∈ atomIndexSet D u := (mem_atomIndexSet_iff D u).mpr hp
    have hq' : castF q ∈ atomIndexSet D u := (mem_atomIndexSet_iff D u).mpr hq
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (mem_atomIndexSet_iff D u).mp ((ordConnected_atomIndexSet D u).out hp' hq'
        ⟨Fin.cast_le_cast hcard.symm |>.mpr h1, Fin.cast_le_cast hcard.symm |>.mpr h2⟩)
    · exact (mem_atomIndexSet_iff D u).mp ((ordConnected_atomIndexSet D u).out hq' hp'
        ⟨Fin.cast_le_cast hcard.symm |>.mpr h1, Fin.cast_le_cast hcard.symm |>.mpr h2⟩)
  have hadj12 : i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1 :=
    adj_fin4_of_ordConnected h12 fun k hk ↦ by
      have hku := hord .d1 (hi₁.symm ▸ le_def.mpr ⟨by simp, by simp⟩)
        (hi₂.symm ▸ le_def.mpr ⟨by simp, by simp; omega⟩) k hk
      rcases (atom_le_d1_iff m (isAtom_atomEnum D (castF k))).mp hku with he | he
      · exact Or.inl (henum_inj (he.trans hi₁.symm))
      · exact Or.inr (henum_inj (he.trans hi₂.symm))
  have hadj23 : i₂.1 + 1 = i₃.1 ∨ i₃.1 + 1 = i₂.1 :=
    adj_fin4_of_ordConnected h23 fun k hk ↦ by
      have hku := hord .c (hi₂.symm ▸ le_def.mpr ⟨by simp, by simp⟩)
        (hi₃.symm ▸ le_def.mpr ⟨by simp, by simp⟩) k hk
      rcases (atom_le_c_iff m (isAtom_atomEnum D (castF k))).mp hku with he | he
      · exact Or.inl (henum_inj (he.trans hi₂.symm))
      · exact Or.inr (henum_inj (he.trans hi₃.symm))
  have hadj34 : i₃.1 + 1 = i₄.1 ∨ i₄.1 + 1 = i₃.1 :=
    adj_fin4_of_ordConnected h34 fun k hk ↦ by
      have hku := hord .d2 (hi₃.symm ▸ le_def.mpr ⟨by simp; omega, by simp⟩)
        (hi₄.symm ▸ le_def.mpr ⟨by simp, by simp⟩) k hk
      rcases (atom_le_d2_iff m (isAtom_atomEnum D (castF k))).mp hku with he | he
      · exact Or.inl (henum_inj (he.trans hi₃.symm))
      · exact Or.inr (henum_inj (he.trans hi₄.symm))
  have hlem : ∀ k : Fin 4, leftBoundaryAtomElem D (castF k) = enum4 0 ⊔ enum4 k := fun k ↦ by
    rw [leftBoundaryAtomElem_def]
    exact congrArg (· ⊔ enum4 k) (congrArg (atomEnum D) (Fin.ext rfl))
  rcases fin4_path_cases h12 h13 h14 h23 h24 h34 hadj12 hadj23 hadj34 with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have ha2_lt : (.a2 : AGPElem m 0) < .a1 ⊔ .a3 := by
      rw [← hi₁, ← hi₂, ← hi₃]
      exact leftRight_inequality D
        ((leftOf_atomEnum_iff D).mpr (Fin.mk_lt_mk.mpr (by decide : 0 < 1)))
        ((leftOf_atomEnum_iff D).mpr (Fin.mk_lt_mk.mpr (by decide : 1 < 2)))
    have ha1_a3 : (.a1 : AGPElem m 0) ⊔ .a3 = .alpha ⟨m, Nat.lt_succ_self m⟩ := by
      have heq : (.a1 : AGPElem m 0) ⊔ .a3 = .a1 ⊔ (.a2 ⊔ .a3) :=
        le_antisymm (sup_le le_sup_left (le_sup_right.trans le_sup_right))
          (sup_le le_sup_left (sup_le ha2_lt.le le_sup_right))
      rw [heq, ← c_eq_a2_sup_a3 m 0, a1_sup_c_eq_alpha_last m 0]
    let s : Finset (AGPElem m 0) := {.bot, .a1, .d1, .alpha ⟨m, Nat.lt_succ_self m⟩, .top}
    have hs : leftBoundaryAtomChain D = (s : Set (AGPElem m 0)) := by
      ext z
      simp only [mem_leftBoundaryAtomChain_iff, bot_eq, s, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact Or.inl rfl
        · obtain ⟨k, rfl⟩ : ∃ k : Fin 4, castF k = i := ⟨Fin.cast hcard i, Fin.ext rfl⟩
          rw [hlem k, hi₁]
          have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
          rcases hk4 with rfl | rfl | rfl | rfl
          · rw [hi₁, sup_idem]; simp
          · rw [hi₂, ← d1_eq_a1_sup_a2 m 0]; simp
          · rw [hi₃, ha1_a3]; simp
          · rw [hi₄, ← top_eq_a1_sup_a4 m 0]; simp
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨castF 0, by rw [hlem 0, hi₁, sup_idem]⟩
        · exact Or.inr ⟨castF 1, by rw [hlem 1, hi₁, hi₂, ← d1_eq_a1_sup_a2 m 0]⟩
        · exact Or.inr ⟨castF 2, by rw [hlem 2, hi₁, hi₃, ha1_a3]⟩
        · exact Or.inr ⟨castF 3, by rw [hlem 3, hi₁, hi₄, ← top_eq_a1_sup_a4 m 0]⟩
    rw [hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    simp [s]
  · have ha3_lt : (.a3 : AGPElem m 0) < .a4 ⊔ .a2 := by
      rw [← hi₄, ← hi₃, ← hi₂]
      exact leftRight_inequality D
        ((leftOf_atomEnum_iff D).mpr (Fin.mk_lt_mk.mpr (by decide : 0 < 1)))
        ((leftOf_atomEnum_iff D).mpr (Fin.mk_lt_mk.mpr (by decide : 1 < 2)))
    have ha4_a2 : (.a4 : AGPElem m 0) ⊔ .a2 = .beta ⟨m, Nat.lt_succ_self m⟩ := by
      have heq : (.a4 : AGPElem m 0) ⊔ .a2 = .a4 ⊔ (.a2 ⊔ .a3) :=
        le_antisymm (sup_le le_sup_left (le_sup_left.trans le_sup_right))
          (sup_le le_sup_left (sup_le le_sup_right ha3_lt.le))
      rw [heq, ← c_eq_a2_sup_a3 m 0, a4_sup_c_eq_beta_last m 0]
    let s : Finset (AGPElem m 0) := {.bot, .a4, .d2, .beta ⟨m, Nat.lt_succ_self m⟩, .top}
    have hs : leftBoundaryAtomChain D = (s : Set (AGPElem m 0)) := by
      ext z
      simp only [mem_leftBoundaryAtomChain_iff, bot_eq, s, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨i, rfl⟩)
        · exact Or.inl rfl
        · obtain ⟨k, rfl⟩ : ∃ k : Fin 4, castF k = i := ⟨Fin.cast hcard i, Fin.ext rfl⟩
          rw [hlem k, hi₄]
          have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
          rcases hk4 with rfl | rfl | rfl | rfl
          · rw [hi₄, sup_idem]; simp
          · rw [hi₃, sup_comm, ← d2_eq_a3_sup_a4 m 0]; simp
          · rw [hi₂, ha4_a2]; simp
          · rw [hi₁, sup_comm, ← top_eq_a1_sup_a4 m 0]; simp
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr ⟨castF 0, by rw [hlem 0, hi₄, sup_idem]⟩
        · exact Or.inr ⟨castF 1, by rw [hlem 1, hi₄, hi₃, sup_comm, ← d2_eq_a3_sup_a4 m 0]⟩
        · exact Or.inr ⟨castF 2, by rw [hlem 2, hi₄, hi₂, ha4_a2]⟩
        · exact Or.inr ⟨castF 3, by rw [hlem 3, hi₄, hi₁, sup_comm, ← top_eq_a1_sup_a4 m 0]⟩
    rw [hs, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    simp [s]

/-- In every planar order diagram `D` of `AGPElem m 0` (`K_{m+2}`), the right boundary chain
`Order.rightBoundary D` has exact cardinality `5 = 4 + 1`. -/
theorem card_rightBoundary_agpElem_zero (m : ℕ) (D : Order.PlanarOrderDiagram (AGPElem m 0)) :
    Nat.card (Order.rightBoundary D) = 5 := by
  rw [← Order.leftBoundary_reflect D]
  exact card_leftBoundary_agpElem_zero m D.reflect

/-- **Sharpness of the boundary-size bound**: on every planar order diagram `D` of the 4-atom AGP
lattice `AGPElem m 0` (`K_{m+2}`), both the left and right boundaries achieve the upper bound
`4 + 1 = 5`. -/
theorem card_boundaries_agpElem_zero (m : ℕ) (D : Order.PlanarOrderDiagram (AGPElem m 0)) :
    Nat.card (Order.leftBoundary D) = 5 ∧ Nat.card (Order.rightBoundary D) = 5 :=
  ⟨card_leftBoundary_agpElem_zero m D, card_rightBoundary_agpElem_zero m D⟩

end Papers.arxiv_2104_13532
end
