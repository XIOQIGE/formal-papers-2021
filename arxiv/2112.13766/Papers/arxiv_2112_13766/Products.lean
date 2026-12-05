module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Besfort Shala, "The Probabilistic Zeta
   Function of a Finite Lattice", arXiv:2112.13766, https://arxiv.org/abs/2112.13766, DOI:
   https://doi.org/10.1216/rmj.2024.54.1511. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import PaperLib.Order.MobiusInversion.Inversion
public import PaperLib.Order.MobiusInversion.ZetaPolynomial
public import Mathlib.GroupTheory.Goursat
public import Mathlib.Order.WithBot
public import Papers.arxiv_2112_13766.ProbabilisticZeta

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Products of Finite Lattices, Lower Reduced Products, and Coprime Groups

Formalization of Section 6 of Besfort Shala, *"The Probabilistic Zeta Function of a Finite
Lattice"* (Rocky Mountain J. Math. 54 (5), 1511–1526, 2024; `arXiv:2112.13766`):

* Multiplicativity of the Möbius function on Cartesian products of locally finite posets
  (`mu_prod_eq_mul`, `mu_prod_top_eq_mul`, Proposition ).
* The lower reduced product `LowerReducedProd L K` adjoining `⊥` below `(L \ {⊥}) × (K \ {⊥})`,
  with componentwise join/meet formulas (`coe_sup_coe`, `coe_inf_coe`), `Lattice`, `BoundedOrder`,
  `LocallyFiniteOrder`, `Fintype`, `DecidableEq`, `Nontrivial`, and upper Möbius identity
  (`mu_lowerReducedProd_top`).
* Multiplicativity of join-irreducibles and `probZeta` on `LowerReducedProd L K` when `L` is
  atomistic (`supIrred_lowerReducedProd_iff`, `card_joinIrredsBelow_lowerReducedProd`,
  `card_joinIrreds_lowerReducedProd`, `indexJoinIrreds_lowerReducedProd`,
  `probZeta_lowerReducedProd`).
* Coprime finite groups (`AreCoprimeGroups`, `GroupSubgroupsFactor`), Goursat subgroup
  factorization (`groupSubgroupsFactor_of_coprime`), coset lattice isomorphism
  `cosetLattice_prod_orderIso`, and Brown's product identities
  (`groupProbZeta_prod_of_coprime`, `groupProbGen_prod_of_coprime`).
* Non-vacuity witnesses on `LowerReducedProd (Finset (Fin 2)) (Fin 3)` (with non-atomistic
  second factor) and `Multiplicative (ZMod 2) × Multiplicative (ZMod 3)`.

## Main declarations

- `mu_prod_eq_mul`, `mu_prod_top_eq_mul`
- `LowerReducedProd`, `LowerReducedProd.ofPair`, `LowerReducedProd.pair`,
  `LowerReducedProd.coe_sup_coe`, `LowerReducedProd.coe_inf_coe`, `mu_lowerReducedProd_top`
- `supIrred_lowerReducedProd_iff`, `card_joinIrredsBelow_lowerReducedProd`,
  `card_joinIrreds_lowerReducedProd`, `indexJoinIrreds_lowerReducedProd`,
  `probZeta_lowerReducedProd`
- `AreCoprimeGroups`, `areCoprimeGroups_of_coprime`, `GroupSubgroupsFactor`,
  `groupSubgroupsFactor_of_coprime`, `cosetLattice_prod_orderIso`,
  `groupProbZeta_prod_of_groupSubgroupsFactor`, `groupProbZeta_prod_of_coprime`,
  `groupProbGen_prod_of_coprime`, `groupProbGen_prod_of_areCoprimeGroups`
- `lowerReducedProd_finset_fin3_witness`, `cosetLattice_zmod2_zmod3_witness`

## Source correspondence

- `paper.tex`, Section 6 (`lines 319–348`):
  - Coprime groups & Brown's product formula (`paper.tex:321`): `AreCoprimeGroups`,
    `groupProbGen_prod_of_areCoprimeGroups`, `groupProbZeta_prod_of_coprime`
  - Proposition (`paper.tex:325–326`): `mu_prod_eq_mul`, `mu_prod_top_eq_mul`
  - Lower reduced product & coset lattice factorization (`paper.tex:331`): `LowerReducedProd`,
    `LowerReducedProd.coe_sup_coe`, `LowerReducedProd.coe_inf_coe`, `GroupSubgroupsFactor`,
    `groupSubgroupsFactor_of_coprime`, `cosetLattice_prod_orderIso`
  - Proposition (`paper.tex:333–347`): `mu_lowerReducedProd_top`,
    `supIrred_lowerReducedProd_iff`, `card_joinIrredsBelow_lowerReducedProd`,
    `card_joinIrreds_lowerReducedProd`, `indexJoinIrreds_lowerReducedProd`,
    `probZeta_lowerReducedProd`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2112_13766

open Finset
open scoped Pointwise

public section

/-! ### 1. Multiplicativity of the Möbius Function on Product Posets -/

section ProductMobius

private def prodFinTwoCarrier.{u, v} (P : Type u) (Q : Type v) : Fin 2 → Type (max u v)
  | 0 => ULift.{v, u} P
  | 1 => ULift.{u, v} Q

private instance instPartialOrderProdFinTwo.{u, v} (P : Type u) (Q : Type v)
    [PartialOrder P] [PartialOrder Q] : (i : Fin 2) → PartialOrder (prodFinTwoCarrier P Q i)
  | 0 => inferInstanceAs (PartialOrder (ULift.{v, u} P))
  | 1 => inferInstanceAs (PartialOrder (ULift.{u, v} Q))

private instance instDecidableEqProdFinTwo.{u, v} (P : Type u) (Q : Type v)
    [DecidableEq P] [DecidableEq Q] : (i : Fin 2) → DecidableEq (prodFinTwoCarrier P Q i)
  | 0 => inferInstanceAs (DecidableEq (ULift.{v, u} P))
  | 1 => inferInstanceAs (DecidableEq (ULift.{u, v} Q))

private noncomputable instance instLocallyFiniteOrderProdFinTwo.{u, v} (P : Type u) (Q : Type v)
    [PartialOrder P] [PartialOrder Q] [LocallyFiniteOrder P] [LocallyFiniteOrder Q] :
    (i : Fin 2) → LocallyFiniteOrder (prodFinTwoCarrier P Q i)
  | 0 => (ULift.orderIso.{v, u} (α := P)).locallyFiniteOrder
  | 1 => (ULift.orderIso.{u, v} (α := Q)).locallyFiniteOrder

private def prodOrderIsoPiFinTwo.{u, v} (P : Type u) (Q : Type v)
    [PartialOrder P] [PartialOrder Q] :
    P × Q ≃o (∀ i : Fin 2, prodFinTwoCarrier P Q i) where
  toFun p i := match i with | 0 => ULift.up p.1 | 1 => ULift.up p.2
  invFun f := ((f 0).down, (f 1).down)
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl
  map_rel_iff' := fun {a b} ↦
    ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h1, h2⟩ i ↦ by fin_cases i; exacts [h1, h2]⟩

/-- Multiplicativity of the Möbius function on a Cartesian product of locally finite partial
orders (Proposition , `paper.tex:325–326`). -/
theorem mu_prod_eq_mul.{w, u, v} {𝕜 : Type w} {P : Type u} {Q : Type v} [CommRing 𝕜]
    [PartialOrder P] [PartialOrder Q] [LocallyFiniteOrder P] [LocallyFiniteOrder Q]
    [LocallyFiniteOrder (P × Q)] [DecidableEq P] [DecidableEq Q] (x z : P) (y w : Q) :
    IncidenceAlgebra.mu 𝕜 (x, y) (z, w) =
      IncidenceAlgebra.mu 𝕜 x z * IncidenceAlgebra.mu 𝕜 y w := by
  let e := prodOrderIsoPiFinTwo P Q
  rw [← OrderIso.mu_map (𝕜 := 𝕜) e (x, y) (z, w), IncidenceAlgebra.mu_pi_apply, Fin.prod_univ_two]
  let e0 : prodFinTwoCarrier.{u, v} P Q 0 ≃o P := ULift.orderIso.{v, u}
  let e1 : prodFinTwoCarrier.{u, v} P Q 1 ≃o Q := ULift.orderIso.{u, v}
  rw [(OrderIso.mu_map (𝕜 := 𝕜) e0 (e (x, y) 0) (e (z, w) 0)).symm,
    (OrderIso.mu_map (𝕜 := 𝕜) e1 (e (x, y) 1) (e (z, w) 1)).symm]
  rfl

/-- Specialization of `mu_prod_eq_mul` at the top element `(⊤, ⊤)` (`paper.tex:326`). -/
theorem mu_prod_top_eq_mul {𝕜 P Q : Type*} [CommRing 𝕜] [PartialOrder P] [PartialOrder Q]
    [OrderTop P] [OrderTop Q] [LocallyFiniteOrder P] [LocallyFiniteOrder Q]
    [LocallyFiniteOrder (P × Q)] [DecidableEq P] [DecidableEq Q] (x : P) (y : Q) :
    IncidenceAlgebra.mu 𝕜 (x, y) (⊤, ⊤) =
      IncidenceAlgebra.mu 𝕜 x ⊤ * IncidenceAlgebra.mu 𝕜 y ⊤ :=
  mu_prod_eq_mul x ⊤ y ⊤

end ProductMobius

/-! ### 2. Lower Reduced Product `LowerReducedProd L K` -/

section LowerReducedProduct

/-- The lower reduced product $L \star K = (L \setminus \{\bot\}) \times (K \setminus \{\bot\})
\cup \{\bot\}$ of two lattices/posets with bottom elements, obtained by adjoining a new bottom
element below `(L \ {⊥}) × (K \ {⊥})` (`paper.tex:331`). -/
@[ext]
structure LowerReducedProd (L K : Type*) [Bot L] [Bot K] where
  /-- Underlying element of `WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥})`. -/
  val : WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥})

namespace LowerReducedProd

/-- Embed a pair of nonzero elements into `LowerReducedProd L K`. -/
@[coe]
def ofPair {L K : Type*} [Bot L] [Bot K]
    (p : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) : LowerReducedProd L K :=
  ⟨(p : WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}))⟩

/-- Coercion from `(L \ {⊥}) × (K \ {⊥})` into `LowerReducedProd L K`. -/
instance instCoePairLowerReducedProd {L K : Type*} [Bot L] [Bot K] :
    Coe ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) (LowerReducedProd L K) where
  coe := ofPair

/-- Construct a nonzero element of `LowerReducedProd L K` from `x ≠ ⊥` and `y ≠ ⊥`. -/
def pair {L K : Type*} [Bot L] [Bot K] {x : L} (hx : x ≠ ⊥) {y : K} (hy : y ≠ ⊥) :
    LowerReducedProd L K :=
  ofPair (⟨x, hx⟩, ⟨y, hy⟩)

/-- Definitional unfolding of `LowerReducedProd.ofPair`. -/
theorem ofPair_def {L K : Type*} [Bot L] [Bot K] (p : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) :
    ofPair p = ⟨(p : WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}))⟩ := by rfl

/-- Definitional unfolding of `LowerReducedProd.pair`. -/
theorem pair_def {L K : Type*} [Bot L] [Bot K] {x : L} (hx : x ≠ ⊥) {y : K} (hy : y ≠ ⊥) :
    pair hx hy = ofPair (⟨x, hx⟩, ⟨y, hy⟩) := by rfl

@[simp]
theorem pair_eq_coe {L K : Type*} [Bot L] [Bot K] {x : L} (hx : x ≠ ⊥) {y : K} (hy : y ≠ ⊥) :
    pair hx hy = ↑((⟨x, hx⟩, ⟨y, hy⟩) : {a : L // a ≠ ⊥} × {b : K // b ≠ ⊥}) := by rfl

@[simp]
theorem val_coe {L K : Type*} [Bot L] [Bot K] (p : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) :
    (p : LowerReducedProd L K).val = (p : WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥})) := by rfl

theorem val_pair {L K : Type*} [Bot L] [Bot K] {x : L} (hx : x ≠ ⊥) {y : K} (hy : y ≠ ⊥) :
    (pair hx hy).val =
      (((⟨x, hx⟩, ⟨y, hy⟩) : {a : L // a ≠ ⊥} × {b : K // b ≠ ⊥}) :
        WithBot ({a : L // a ≠ ⊥} × {b : K // b ≠ ⊥})) := by rfl

/-- Injectivity of `LowerReducedProd.val`. -/
theorem val_injective (L K : Type*) [Bot L] [Bot K] :
    Function.Injective (LowerReducedProd.val : LowerReducedProd L K → _) :=
  fun _ _ h ↦ LowerReducedProd.ext h

@[simp, norm_cast]
theorem coe_inj {L K : Type*} [Bot L] [Bot K] {p q : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}} :
    (p : LowerReducedProd L K) = (q : LowerReducedProd L K) ↔ p = q := by
  simp only [← (val_injective L K).eq_iff, val_coe, WithBot.coe_inj]

theorem pair_inj {L K : Type*} [Bot L] [Bot K] {x₁ x₂ : L} (hx₁ : x₁ ≠ ⊥) (hx₂ : x₂ ≠ ⊥)
    {y₁ y₂ : K} (hy₁ : y₁ ≠ ⊥) (hy₂ : y₂ ≠ ⊥) :
    pair hx₁ hy₁ = pair hx₂ hy₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  simp only [pair_eq_coe, coe_inj, Prod.mk.injEq, Subtype.mk.injEq]

/-- Underlying equivalence between `LowerReducedProd L K` and
`WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥})`. -/
def valEquiv (L K : Type*) [Bot L] [Bot K] :
    LowerReducedProd L K ≃ WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) where
  toFun z := z.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem valEquiv_apply {L K : Type*} [Bot L] [Bot K] (z : LowerReducedProd L K) :
    valEquiv L K z = z.val := by rfl

@[simp]
theorem valEquiv_symm_apply {L K : Type*} [Bot L] [Bot K]
    (v : WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥})) :
    (valEquiv L K).symm v = ⟨v⟩ := by rfl

/-- Decidable equality on `LowerReducedProd L K`. -/
instance instDecidableEq {L K : Type*} [Bot L] [Bot K] [DecidableEq L] [DecidableEq K] :
    DecidableEq (LowerReducedProd L K) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) LowerReducedProd.ext_iff.symm

/-- Canonical `Fintype` instance on `LowerReducedProd L K`. -/
noncomputable instance instFintype {L K : Type*} [Bot L] [Bot K] [Fintype L] [Fintype K] :
    Fintype (LowerReducedProd L K) := by
  classical
  let e : LowerReducedProd L K ≃ Option ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) := valEquiv L K
  exact Fintype.ofEquiv _ e.symm

/-- Partial order on `LowerReducedProd L K` lifted from `WithBot`. -/
instance instPartialOrder {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K] :
    PartialOrder (LowerReducedProd L K) :=
  PartialOrder.lift LowerReducedProd.val (val_injective L K)

/-- Canonical `OrderBot` instance on `LowerReducedProd L K` with `⊥ = ⟨⊥⟩`. -/
instance instOrderBot {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K] :
    OrderBot (LowerReducedProd L K) where
  bot := ⟨⊥⟩
  bot_le z := by change (⊥ : WithBot _) ≤ z.val; exact bot_le

/-- Definitional unfolding of `⊥` in `LowerReducedProd L K`. -/
theorem bot_def (L K : Type*) [Bot L] [Bot K] [PartialOrder L] [PartialOrder K] :
    (⊥ : LowerReducedProd L K) = ⟨⊥⟩ := by rfl

@[simp]
theorem val_bot {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K] :
    (⊥ : LowerReducedProd L K).val = ⊥ := by rfl

@[simp]
theorem mk_bot {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K] :
    (⟨⊥⟩ : LowerReducedProd L K) = ⊥ := by rfl

@[simp]
theorem bot_ne_coe {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K]
    (p : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) :
    (⊥ : LowerReducedProd L K) ≠ p :=
  fun h ↦ WithBot.bot_ne_coe (val_bot.symm.trans ((congrArg LowerReducedProd.val h).trans
    (val_coe p)))

@[simp]
theorem coe_ne_bot {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K]
    (p : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) :
    (p : LowerReducedProd L K) ≠ ⊥ := (bot_ne_coe p).symm

theorem pair_ne_bot {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K]
    {x : L} (hx : x ≠ ⊥) {y : K} (hy : y ≠ ⊥) : pair hx hy ≠ ⊥ := coe_ne_bot _

@[simp, norm_cast]
theorem coe_le_coe {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K]
    {p q : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}} : (p : LowerReducedProd L K) ≤ q ↔ p ≤ q :=
  WithBot.coe_le_coe

theorem pair_le_pair {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K]
    {x₁ x₂ : L} (hx₁ : x₁ ≠ ⊥) (hx₂ : x₂ ≠ ⊥) {y₁ y₂ : K} (hy₁ : y₁ ≠ ⊥) (hy₂ : y₂ ≠ ⊥) :
    pair hx₁ hy₁ ≤ pair hx₂ hy₂ ↔ x₁ ≤ x₂ ∧ y₁ ≤ y₂ := by
  simp only [pair_eq_coe, coe_le_coe, Prod.le_def]; rfl

@[simp, norm_cast]
theorem coe_lt_coe {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K]
    {p q : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}} : (p : LowerReducedProd L K) < q ↔ p < q :=
  WithBot.coe_lt_coe

/-- Every element of `LowerReducedProd L K` is either `⊥` or `↑p` for a nonzero pair `p`. -/
theorem eq_bot_or_exists_coe {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K]
    (z : LowerReducedProd L K) :
    z = ⊥ ∨ ∃ p : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}, z = ↑p := by
  rcases z with ⟨v⟩; cases v with | bot => exact Or.inl rfl | coe p => exact Or.inr ⟨p, rfl⟩

/-- Every element of `LowerReducedProd L K` is either `⊥` or `pair hx hy`. -/
theorem eq_bot_or_exists_pair {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K]
    (z : LowerReducedProd L K) :
    z = ⊥ ∨ ∃ (x : L) (y : K) (hx : x ≠ ⊥) (hy : y ≠ ⊥), z = pair hx hy := by
  rcases eq_bot_or_exists_coe z with rfl | ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨x, y, hx, hy, rfl⟩

/-- Order isomorphism identifying `LowerReducedProd L K` with
`WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥})`. -/
def valOrderIso (L K : Type*) [Bot L] [Bot K] [PartialOrder L] [PartialOrder K] :
    LowerReducedProd L K ≃o WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) where
  toEquiv := valEquiv L K
  map_rel_iff' := Iff.rfl

@[simp]
theorem valOrderIso_apply {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K]
    (z : LowerReducedProd L K) : valOrderIso L K z = z.val := by rfl

@[simp]
theorem valOrderIso_symm_apply {L K : Type*} [Bot L] [Bot K] [PartialOrder L] [PartialOrder K]
    (v : WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥})) : (valOrderIso L K).symm v = ⟨v⟩ := by rfl

/-- Componentwise join and truncated componentwise meet making `LowerReducedProd L K` a lattice
(`paper.tex:331`). -/
noncomputable instance instLattice {L K : Type*} [Lattice L] [OrderBot L]
    [Lattice K] [OrderBot K] : Lattice (LowerReducedProd L K) where
  __ := instPartialOrder
  sup a b :=
    ⟨match a.val, b.val with
      | ⊥, y => y
      | x, ⊥ => x
      | (p : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}),
        (q : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) =>
        (((⟨p.1.1 ⊔ q.1.1, ne_bot_of_le_ne_bot p.1.2 le_sup_left⟩,
          ⟨p.2.1 ⊔ q.2.1, ne_bot_of_le_ne_bot p.2.2 le_sup_left⟩) :
            {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) :
          WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}))⟩
  le_sup_left a b := by
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩
    cases va with
    | bot => exact bot_le
    | coe p => cases vb with
      | bot => exact le_rfl
      | coe q => exact WithBot.coe_le_coe.mpr ⟨le_sup_left, le_sup_left⟩
  le_sup_right a b := by
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩
    cases va with
    | bot => exact le_rfl
    | coe p => cases vb with
      | bot => exact WithBot.LE.bot_le _
      | coe q => exact WithBot.coe_le_coe.mpr ⟨le_sup_right, le_sup_right⟩
  sup_le a b c hac hbc := by
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩; rcases c with ⟨vc⟩
    cases va with
    | bot => exact hbc
    | coe p => cases vb with
      | bot => exact hac
      | coe q => cases vc with
        | bot => exact (WithBot.not_coe_le_bot p hac).elim
        | coe r =>
          have hp := WithBot.coe_le_coe.mp hac; have hq := WithBot.coe_le_coe.mp hbc
          exact WithBot.coe_le_coe.mpr ⟨sup_le hp.1 hq.1, sup_le hp.2 hq.2⟩
  inf a b := by
    classical
    exact ⟨match a.val, b.val with
      | ⊥, _ => ⊥
      | _, ⊥ => ⊥
      | (p : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}),
        (q : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) =>
        if h : p.1.1 ⊓ q.1.1 ≠ ⊥ ∧ p.2.1 ⊓ q.2.1 ≠ ⊥ then
          (((⟨p.1.1 ⊓ q.1.1, h.1⟩, ⟨p.2.1 ⊓ q.2.1, h.2⟩) :
              {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) :
            WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}))
        else ⊥⟩
  inf_le_left a b := by
    classical
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩
    cases va with
    | bot => exact bot_le
    | coe p => cases vb with
      | bot => exact bot_le
      | coe q =>
        dsimp only; split_ifs
        · exact WithBot.coe_le_coe.mpr ⟨inf_le_left, inf_le_left⟩
        · exact bot_le
  inf_le_right a b := by
    classical
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩
    cases va with
    | bot => exact bot_le
    | coe p => cases vb with
      | bot => exact bot_le
      | coe q =>
        dsimp only; split_ifs
        · exact WithBot.coe_le_coe.mpr ⟨inf_le_right, inf_le_right⟩
        · exact bot_le
  le_inf a b c hab hac := by
    classical
    rcases a with ⟨va⟩; rcases b with ⟨vb⟩; rcases c with ⟨vc⟩
    cases va with
    | bot => exact bot_le
    | coe p => cases vb with
      | bot => exact (WithBot.not_coe_le_bot p hab).elim
      | coe q => cases vc with
        | bot => exact (WithBot.not_coe_le_bot p hac).elim
        | coe r =>
          have hpq := WithBot.coe_le_coe.mp hab; have hpr := WithBot.coe_le_coe.mp hac
          have hx : q.1.1 ⊓ r.1.1 ≠ ⊥ := ne_bot_of_le_ne_bot p.1.2 (le_inf hpq.1 hpr.1)
          have hy : q.2.1 ⊓ r.2.1 ≠ ⊥ := ne_bot_of_le_ne_bot p.2.2 (le_inf hpq.2 hpr.2)
          dsimp only; split_ifs with h
          · exact WithBot.coe_le_coe.mpr ⟨le_inf hpq.1 hpr.1, le_inf hpq.2 hpr.2⟩
          · exact (h ⟨hx, hy⟩).elim

/-- Componentwise join formula on nonzero pairs in `LowerReducedProd L K`. -/
theorem coe_sup_coe {L K : Type*} [Lattice L] [OrderBot L] [Lattice K] [OrderBot K]
    (a₁ a₂ : {x : L // x ≠ ⊥}) (b₁ b₂ : {y : K // y ≠ ⊥}) :
    ((↑(a₁, b₁) : LowerReducedProd L K) ⊔ ↑(a₂, b₂)) =
      pair (x := a₁.1 ⊔ a₂.1) (ne_bot_of_le_ne_bot a₁.2 le_sup_left)
        (y := b₁.1 ⊔ b₂.1) (ne_bot_of_le_ne_bot b₁.2 le_sup_left) := by rfl

/-- Componentwise join formula on `LowerReducedProd.pair`. -/
theorem pair_sup_pair {L K : Type*} [Lattice L] [OrderBot L] [Lattice K] [OrderBot K]
    {x₁ x₂ : L} (hx₁ : x₁ ≠ ⊥) (hx₂ : x₂ ≠ ⊥) {y₁ y₂ : K} (hy₁ : y₁ ≠ ⊥) (hy₂ : y₂ ≠ ⊥) :
    pair hx₁ hy₁ ⊔ pair hx₂ hy₂ =
      pair (x := x₁ ⊔ x₂) (ne_bot_of_le_ne_bot hx₁ le_sup_left)
        (y := y₁ ⊔ y₂) (ne_bot_of_le_ne_bot hy₁ le_sup_left) := by rfl

/-- Componentwise meet formula on nonzero pairs when both coordinate meets are nonzero. -/
theorem coe_inf_coe_of_ne {L K : Type*} [Lattice L] [OrderBot L] [Lattice K] [OrderBot K]
    {a₁ a₂ : {x : L // x ≠ ⊥}} {b₁ b₂ : {y : K // y ≠ ⊥}}
    (ha : a₁.1 ⊓ a₂.1 ≠ ⊥) (hb : b₁.1 ⊓ b₂.1 ≠ ⊥) :
    ((↑(a₁, b₁) : LowerReducedProd L K) ⊓ ↑(a₂, b₂)) = pair ha hb := by
  classical
  ext
  change (if h : a₁.1 ⊓ a₂.1 ≠ ⊥ ∧ b₁.1 ⊓ b₂.1 ≠ ⊥ then
    (((⟨a₁.1 ⊓ a₂.1, h.1⟩, ⟨b₁.1 ⊓ b₂.1, h.2⟩) : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) :
      WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥})) else ⊥) = _
  split_ifs with h
  · rfl
  · exact (h ⟨ha, hb⟩).elim

/-- Componentwise meet formula on nonzero pairs when the first coordinate meet is `⊥`. -/
theorem coe_inf_coe_of_eq_left {L K : Type*} [Lattice L] [OrderBot L] [Lattice K] [OrderBot K]
    {a₁ a₂ : {x : L // x ≠ ⊥}} (b₁ b₂ : {y : K // y ≠ ⊥}) (ha : a₁.1 ⊓ a₂.1 = ⊥) :
    ((↑(a₁, b₁) : LowerReducedProd L K) ⊓ ↑(a₂, b₂)) = ⊥ := by
  classical
  ext
  change (if h : a₁.1 ⊓ a₂.1 ≠ ⊥ ∧ b₁.1 ⊓ b₂.1 ≠ ⊥ then
    (((⟨a₁.1 ⊓ a₂.1, h.1⟩, ⟨b₁.1 ⊓ b₂.1, h.2⟩) : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) :
      WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥})) else ⊥) = ⊥
  exact dite_eq_right_iff.mpr fun h ↦ False.elim (h.1 ha)

/-- Componentwise meet formula on nonzero pairs when the second coordinate meet is `⊥`. -/
theorem coe_inf_coe_of_eq_right {L K : Type*} [Lattice L] [OrderBot L] [Lattice K] [OrderBot K]
    (a₁ a₂ : {x : L // x ≠ ⊥}) {b₁ b₂ : {y : K // y ≠ ⊥}} (hb : b₁.1 ⊓ b₂.1 = ⊥) :
    ((↑(a₁, b₁) : LowerReducedProd L K) ⊓ ↑(a₂, b₂)) = ⊥ := by
  classical
  ext
  change (if h : a₁.1 ⊓ a₂.1 ≠ ⊥ ∧ b₁.1 ⊓ b₂.1 ≠ ⊥ then
    (((⟨a₁.1 ⊓ a₂.1, h.1⟩, ⟨b₁.1 ⊓ b₂.1, h.2⟩) : {x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) :
      WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥})) else ⊥) = ⊥
  exact dite_eq_right_iff.mpr fun h ↦ False.elim (h.2 hb)

/-- Componentwise meet formula on nonzero pairs in `LowerReducedProd L K`. -/
theorem coe_inf_coe {L K : Type*} [Lattice L] [OrderBot L] [DecidableEq L]
    [Lattice K] [OrderBot K] [DecidableEq K]
    (a₁ a₂ : {x : L // x ≠ ⊥}) (b₁ b₂ : {y : K // y ≠ ⊥}) :
    ((↑(a₁, b₁) : LowerReducedProd L K) ⊓ ↑(a₂, b₂)) =
      if h : a₁.1 ⊓ a₂.1 ≠ ⊥ ∧ b₁.1 ⊓ b₂.1 ≠ ⊥ then pair h.1 h.2 else ⊥ := by
  split_ifs with h
  · exact coe_inf_coe_of_ne h.1 h.2
  · rw [not_and_or, not_not, not_not] at h
    rcases h with ha | hb
    · exact coe_inf_coe_of_eq_left b₁ b₂ ha
    · exact coe_inf_coe_of_eq_right a₁ a₂ hb

/-- Canonical `OrderTop` on `LowerReducedProd L K` when `L` and `K` are nontrivial bounded
orders. -/
instance instOrderTop {L K : Type*} [PartialOrder L] [BoundedOrder L] [Nontrivial L]
    [PartialOrder K] [BoundedOrder K] [Nontrivial K] :
    OrderTop (LowerReducedProd L K) where
  top := pair (top_ne_bot (α := L)) (top_ne_bot (α := K))
  le_top z := by
    rcases eq_bot_or_exists_pair z with rfl | ⟨x, y, hx, hy, rfl⟩
    · exact bot_le
    · exact (pair_le_pair hx top_ne_bot hy top_ne_bot).mpr ⟨le_top, le_top⟩

/-- Canonical `BoundedOrder` on `LowerReducedProd L K` when `L` and `K` are nontrivial bounded
orders. -/
instance instBoundedOrder {L K : Type*} [PartialOrder L] [BoundedOrder L] [Nontrivial L]
    [PartialOrder K] [BoundedOrder K] [Nontrivial K] :
    BoundedOrder (LowerReducedProd L K) where
  __ := instOrderTop
  __ := instOrderBot

/-- Definitional unfolding of `⊤` in `LowerReducedProd L K`. -/
theorem top_def (L K : Type*) [PartialOrder L] [BoundedOrder L] [Nontrivial L]
    [PartialOrder K] [BoundedOrder K] [Nontrivial K] :
    (⊤ : LowerReducedProd L K) = pair (top_ne_bot (α := L)) (top_ne_bot (α := K)) := by rfl

theorem pair_top_top {L K : Type*} [PartialOrder L] [BoundedOrder L] [Nontrivial L]
    [PartialOrder K] [BoundedOrder K] [Nontrivial K] :
    pair (top_ne_bot (α := L)) (top_ne_bot (α := K)) = ⊤ := by rfl

/-- `LowerReducedProd L K` is nontrivial whenever `L` and `K` are nontrivial. -/
instance instNontrivial {L K : Type*} [Bot L] [Bot K] [Nontrivial L] [Nontrivial K] :
    Nontrivial (LowerReducedProd L K) := by
  obtain ⟨x, hx⟩ := exists_ne (⊥ : L)
  obtain ⟨y, hy⟩ := exists_ne (⊥ : K)
  exact ⟨⟨⟨⊥⟩, pair hx hy, fun h ↦ WithBot.bot_ne_coe (congrArg LowerReducedProd.val h)⟩⟩

/-- Canonical `LocallyFiniteOrder` on `LowerReducedProd L K` built via
`WithBot.instLocallyFiniteOrderOfLocallyFiniteOrderBot`. -/
noncomputable instance instLocallyFiniteOrder {L K : Type*} [PartialOrder L] [OrderBot L]
    [LocallyFiniteOrder L] [PartialOrder K] [OrderBot K] [LocallyFiniteOrder K] :
    LocallyFiniteOrder (LowerReducedProd L K) := by
  classical
  let _ : DecidablePred (· ≠ (⊥ : L)) := Classical.decPred _
  let _ : DecidablePred (· ≠ (⊥ : K)) := Classical.decPred _
  let _ : DecidableLE ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) := Classical.decRel _
  let _ : LocallyFiniteOrderBot {x : L // x ≠ ⊥} :=
    LocallyFiniteOrderBot.ofIic' {x : L // x ≠ ⊥}
      (fun a ↦ (Finset.Ioc (⊥ : L) a.1).subtype (· ≠ ⊥))
      (fun a x ↦ by simp [Finset.mem_Ioc, Subtype.coe_le_coe, bot_lt_iff_ne_bot, x.2])
  let _ : LocallyFiniteOrderBot {y : K // y ≠ ⊥} :=
    LocallyFiniteOrderBot.ofIic' {y : K // y ≠ ⊥}
      (fun b ↦ (Finset.Ioc (⊥ : K) b.1).subtype (· ≠ ⊥))
      (fun b y ↦ by simp [Finset.mem_Ioc, Subtype.coe_le_coe, bot_lt_iff_ne_bot, y.2])
  let _ : LocallyFiniteOrder (WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥})) :=
    WithBot.instLocallyFiniteOrderOfLocallyFiniteOrderBot
  exact (valOrderIso L K).locallyFiniteOrder

/-- Cardinality of `LowerReducedProd L K` for finite orders with bottom:
`1 + (|L| - 1) * (|K| - 1)`. -/
theorem card_lowerReducedProd (L K : Type*) [PartialOrder L] [OrderBot L] [Fintype L]
    [PartialOrder K] [OrderBot K] [Fintype K] :
    Fintype.card (LowerReducedProd L K) = 1 + (Fintype.card L - 1) * (Fintype.card K - 1) := by
  classical
  let eOpt : WithBot ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) ≃
      Option ({x : L // x ≠ ⊥} × {y : K // y ≠ ⊥}) := Equiv.refl _
  rw [Fintype.card_congr ((valEquiv L K).trans eOpt), Fintype.card_option, Fintype.card_prod,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq (⊥ : L),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq (⊥ : K), add_comm]

end LowerReducedProd

private def iciLowerReducedProdOrderIso {L K : Type*} [PartialOrder L] [OrderBot L]
    [PartialOrder K] [OrderBot K] {x : L} (hx : x ≠ ⊥) {y : K} (hy : y ≠ ⊥) :
    Set.Ici x × Set.Ici y ≃o Set.Ici (LowerReducedProd.pair hx hy) where
  toFun p :=
    ⟨LowerReducedProd.pair (ne_bot_of_le_ne_bot hx p.1.2) (ne_bot_of_le_ne_bot hy p.2.2),
      (LowerReducedProd.pair_le_pair hx _ hy _).mpr ⟨p.1.2, p.2.2⟩⟩
  invFun w := by
    classical
    have hne : w.1.val ≠ ⊥ := fun hbot ↦ by
      have hle : LowerReducedProd.pair hx hy ≤ w.1 := w.2
      change (((⟨x, hx⟩, ⟨y, hy⟩) : {a : L // a ≠ ⊥} × {b : K // b ≠ ⊥}) :
          WithBot ({a : L // a ≠ ⊥} × {b : K // b ≠ ⊥})) ≤ w.1.val at hle
      rw [hbot] at hle
      exact WithBot.not_coe_le_bot _ hle
    let p := w.1.val.unbot hne
    have hle : (((⟨x, hx⟩, ⟨y, hy⟩) : {a : L // a ≠ ⊥} × {b : K // b ≠ ⊥}) :
        WithBot ({a : L // a ≠ ⊥} × {b : K // b ≠ ⊥})) ≤
        (p : WithBot ({a : L // a ≠ ⊥} × {b : K // b ≠ ⊥})) := by
      have h := w.2; change _ ≤ w.1.val at h; simpa [p, WithBot.coe_unbot] using h
    have hp := WithBot.coe_le_coe.mp hle
    exact (⟨p.1.1, hp.1⟩, ⟨p.2.1, hp.2⟩)
  left_inv p := by ext <;> simp [WithBot.unbot_coe]
  right_inv w := by
    apply Subtype.ext; apply LowerReducedProd.ext
    rw [LowerReducedProd.val_pair]; exact WithBot.coe_unbot _ _
  map_rel_iff' := by
    intro a b
    change LowerReducedProd.pair (ne_bot_of_le_ne_bot hx a.1.2) (ne_bot_of_le_ne_bot hy a.2.2) ≤
      LowerReducedProd.pair (ne_bot_of_le_ne_bot hx b.1.2) (ne_bot_of_le_ne_bot hy b.2.2) ↔ a ≤ b
    rw [LowerReducedProd.pair_le_pair]; rfl

/-- Upper-interval Möbius multiplicativity on `LowerReducedProd L K`: for `x ≠ ⊥` and `y ≠ ⊥`,
`μ((x, y), ⊤) = μ(x, ⊤) * μ(y, ⊤)` (`paper.tex:338`). -/
theorem mu_lowerReducedProd_top {L K : Type*} [PartialOrder L] [BoundedOrder L] [Nontrivial L]
    [LocallyFiniteOrder L] [DecidableEq L] [PartialOrder K] [BoundedOrder K] [Nontrivial K]
    [LocallyFiniteOrder K] [DecidableEq K] {x : L} (hx : x ≠ ⊥) {y : K} (hy : y ≠ ⊥) :
    IncidenceAlgebra.mu ℤ (LowerReducedProd.pair hx hy) ⊤ =
      IncidenceAlgebra.mu ℤ x ⊤ * IncidenceAlgebra.mu ℤ y ⊤ := by
  classical
  let _ : DecidableLE L := Classical.decRel _
  let _ : DecidableLE K := Classical.decRel _
  let _ : DecidableLE (LowerReducedProd L K) := Classical.decRel _
  let _ : DecidablePred (· ∈ Set.Ici x) := Classical.decPred _
  let _ : DecidablePred (· ∈ Set.Ici y) := Classical.decPred _
  let _ : DecidablePred (· ∈ Set.Ici (LowerReducedProd.pair hx hy)) := Classical.decPred _
  let e := iciLowerReducedProdOrderIso hx hy
  have he_bot : e (⟨x, le_rfl⟩, ⟨y, le_rfl⟩) =
      (⟨LowerReducedProd.pair hx hy, (le_rfl : LowerReducedProd.pair hx hy ≤ _)⟩ :
        Set.Ici (LowerReducedProd.pair hx hy)) := by ext; rfl
  have he_top : e (⟨⊤, le_top⟩, ⟨⊤, le_top⟩) =
      (⟨⊤, (le_top : LowerReducedProd.pair hx hy ≤ ⊤)⟩ :
        Set.Ici (LowerReducedProd.pair hx hy)) := Subtype.ext LowerReducedProd.pair_top_top
  have hmap := OrderIso.mu_map (𝕜 := ℤ) e (⟨x, le_rfl⟩, ⟨y, le_rfl⟩) (⟨⊤, le_top⟩, ⟨⊤, le_top⟩)
  rw [he_bot, he_top, IncidenceAlgebra.mu_subtype_Ici] at hmap
  dsimp only at hmap
  rw [hmap, mu_prod_eq_mul, IncidenceAlgebra.mu_subtype_Ici, IncidenceAlgebra.mu_subtype_Ici]

end LowerReducedProduct

/-! ### 3. Join-Irreducibles and `probZeta` of `LowerReducedProd` (`paper.tex:333–347`) -/

section LowerReducedProdZeta

/-- Characterization of join-irreducible elements of `LowerReducedProd L K` when `L` is finite and
atomistic (`paper.tex:338–343`): `(x, y)` is join-irreducible iff both `x` and `y` are
join-irreducible. -/
theorem supIrred_lowerReducedProd_iff {L K : Type*} [Lattice L] [OrderBot L] [Finite L]
    [IsAtomistic L] [Lattice K] [OrderBot K] (z : LowerReducedProd L K) :
    SupIrred z ↔
      ∃ (x : L) (y : K) (hx : x ≠ ⊥) (hy : y ≠ ⊥),
        z = LowerReducedProd.pair hx hy ∧ SupIrred x ∧ SupIrred y := by
  constructor
  · intro hz
    rcases LowerReducedProd.eq_bot_or_exists_pair z with rfl | ⟨x, y, hx, hy, rfl⟩
    · exact (hz.ne_bot rfl).elim
    · refine ⟨x, y, hx, hy, rfl, ?_, ?_⟩
      · rw [supIrred_iff_ne_bot_and_forall]
        refine ⟨hx, fun {a c} hac ↦ ?_⟩
        by_cases ha : a = ⊥
        · right; rwa [ha, bot_sup_eq] at hac
        · by_cases hc : c = ⊥
          · left; rwa [hc, sup_bot_eq] at hac
          · have hsup : LowerReducedProd.pair ha hy ⊔ LowerReducedProd.pair hc hy =
                LowerReducedProd.pair hx hy := by rw [LowerReducedProd.pair_sup_pair]; simp [hac]
            exact (hz.2 hsup).imp (fun h1 ↦ (LowerReducedProd.pair_inj _ _ _ _).mp h1 |>.1)
              (fun h2 ↦ (LowerReducedProd.pair_inj _ _ _ _).mp h2 |>.1)
      · rw [supIrred_iff_ne_bot_and_forall]
        refine ⟨hy, fun {b d} hbd ↦ ?_⟩
        by_cases hb : b = ⊥
        · right; rwa [hb, bot_sup_eq] at hbd
        · by_cases hd : d = ⊥
          · left; rwa [hd, sup_bot_eq] at hbd
          · have hsup : LowerReducedProd.pair hx hb ⊔ LowerReducedProd.pair hx hd =
                LowerReducedProd.pair hx hy := by rw [LowerReducedProd.pair_sup_pair]; simp [hbd]
            exact (hz.2 hsup).imp (fun h1 ↦ (LowerReducedProd.pair_inj _ _ _ _).mp h1 |>.2)
              (fun h2 ↦ (LowerReducedProd.pair_inj _ _ _ _).mp h2 |>.2)
  · rintro ⟨x, y, hx, hy, rfl, hxs, hys⟩
    have hx_atom : IsAtom x :=
      ((isAtomistic_iff_forall_supIrred_iff_isAtom L).mp ‹IsAtomistic L› x).mp hxs
    rw [supIrred_iff_ne_bot_and_forall]
    refine ⟨LowerReducedProd.pair_ne_bot hx hy, fun {u v} huv ↦ ?_⟩
    rcases LowerReducedProd.eq_bot_or_exists_pair u with rfl | ⟨a, b, ha, hb, rfl⟩
    · right; rwa [bot_sup_eq] at huv
    · rcases LowerReducedProd.eq_bot_or_exists_pair v with rfl | ⟨c, d, hc, hd, rfl⟩
      · left; rwa [sup_bot_eq] at huv
      · rw [LowerReducedProd.pair_sup_pair, LowerReducedProd.pair_inj] at huv
        obtain ⟨hac, hbd⟩ := huv
        have hax : a = x := (hx_atom.le_iff_eq ha).mp (hac ▸ le_sup_left)
        have hcx : c = x := (hx_atom.le_iff_eq hc).mp (hac ▸ le_sup_right)
        rcases hys.2 hbd with rfl | rfl
        · left; subst hax; rfl
        · right; subst hcx; rfl

/-- Cardinality of `J_{(x, y)}` in `LowerReducedProd L K` equals `|J_x| * |J_y|` when `L` is
finite and atomistic (`paper.tex:340`). -/
theorem card_joinIrredsBelow_lowerReducedProd {L K : Type*} [Lattice L] [OrderBot L] [Fintype L]
    [IsAtomistic L] [Lattice K] [OrderBot K] [Fintype K] {x : L} (hx : x ≠ ⊥)
    {y : K} (hy : y ≠ ⊥) :
    #(joinIrredsBelow (LowerReducedProd L K) (LowerReducedProd.pair hx hy)) =
      #(joinIrredsBelow L x) * #(joinIrredsBelow K y) := by
  symm; rw [← Finset.card_product]
  refine Finset.card_bij
    (fun p hp ↦ LowerReducedProd.pair
      (mem_joinIrredsBelow.mp (Finset.mem_product.mp hp).1).1.ne_bot
      (mem_joinIrredsBelow.mp (Finset.mem_product.mp hp).2).1.ne_bot) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨h1_irr, h1_le⟩ := mem_joinIrredsBelow.mp h1
    obtain ⟨h2_irr, h2_le⟩ := mem_joinIrredsBelow.mp h2
    rw [mem_joinIrredsBelow, supIrred_lowerReducedProd_iff, LowerReducedProd.pair_le_pair]
    exact ⟨⟨p.1, p.2, h1_irr.ne_bot, h2_irr.ne_bot, rfl, h1_irr, h2_irr⟩, ⟨h1_le, h2_le⟩⟩
  · intro p₁ _ p₂ _ h
    rw [LowerReducedProd.pair_inj] at h; exact Prod.ext h.1 h.2
  · intro z hz
    obtain ⟨hz_irr, hz_le⟩ := mem_joinIrredsBelow.mp hz
    obtain ⟨a, b, ha, hb, rfl, ha_irr, hb_irr⟩ := (supIrred_lowerReducedProd_iff z).mp hz_irr
    rw [LowerReducedProd.pair_le_pair] at hz_le
    exact ⟨(a, b), Finset.mem_product.mpr ⟨mem_joinIrredsBelow.mpr ⟨ha_irr, hz_le.1⟩,
      mem_joinIrredsBelow.mpr ⟨hb_irr, hz_le.2⟩⟩, rfl⟩

/-- Total number of join-irreducibles of `LowerReducedProd L K` equals `|J(L)| * |J(K)|` when
`L` is finite and atomistic. -/
theorem card_joinIrreds_lowerReducedProd {L K : Type*} [Lattice L] [BoundedOrder L] [Nontrivial L]
    [Fintype L] [IsAtomistic L] [Lattice K] [BoundedOrder K] [Nontrivial K] [Fintype K] :
    #(joinIrreds (LowerReducedProd L K)) = #(joinIrreds L) * #(joinIrreds K) := by
  have h := card_joinIrredsBelow_lowerReducedProd (L := L) (K := K)
    (top_ne_bot (α := L)) (top_ne_bot (α := K))
  simpa only [LowerReducedProd.pair_top_top, joinIrredsBelow_top] using h

/-- Multiplicativity of join-irreducible ratios `[J : J_{(x, y)}] = [J(L) : J_x] * [J(K) : J_y]`
(`paper.tex:345`). -/
theorem indexJoinIrreds_lowerReducedProd {L K : Type*} [Lattice L] [BoundedOrder L] [Nontrivial L]
    [Fintype L] [IsAtomistic L] [Lattice K] [BoundedOrder K] [Nontrivial K] [Fintype K]
    {x : L} (hx : x ≠ ⊥) {y : K} (hy : y ≠ ⊥) :
    indexJoinIrreds (LowerReducedProd L K) (LowerReducedProd.pair hx hy) =
      indexJoinIrreds L x * indexJoinIrreds K y := by
  rw [indexJoinIrreds_def, indexJoinIrreds_def, indexJoinIrreds_def,
    card_joinIrreds_lowerReducedProd, card_joinIrredsBelow_lowerReducedProd]
  push_cast; ring

/-- Multiplicativity of the probabilistic zeta function under the lower reduced product when `L`
is atomistic (`paper.tex:333–347`): `P(L ⋆ K, s) = P(L, s) P(K, s)`. -/
theorem probZeta_lowerReducedProd {L K : Type*} [Lattice L] [BoundedOrder L] [Nontrivial L]
    [Fintype L] [LocallyFiniteOrder L] [DecidableEq L] [IsAtomistic L]
    [Lattice K] [BoundedOrder K] [Nontrivial K] [Fintype K] [LocallyFiniteOrder K]
    [DecidableEq K] (s : ℂ) :
    probZeta (LowerReducedProd L K) s = probZeta L s * probZeta K s := by
  classical
  rw [probZeta_def, probZeta_def, probZeta_def, Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_bij
    (fun p hp ↦ LowerReducedProd.pair
      (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
      (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1) ?_ ?_ ?_ ?_
  · intro p _; exact Finset.mem_erase.mpr ⟨LowerReducedProd.pair_ne_bot _ _, Finset.mem_univ _⟩
  · intro p₁ _ p₂ _ h; rw [LowerReducedProd.pair_inj] at h; exact Prod.ext h.1 h.2
  · intro z hz
    have hz_ne : z ≠ ⊥ := (Finset.mem_erase.mp hz).1
    rcases LowerReducedProd.eq_bot_or_exists_pair z with rfl | ⟨x, y, hx, hy, rfl⟩
    · exact (hz_ne rfl).elim
    · exact ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩,
        Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩⟩, rfl⟩
  · intro p hp
    have hx := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
    have hy := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
    rw [mu_lowerReducedProd_top hx hy, indexJoinIrreds_lowerReducedProd hx hy]
    have hx_nn : (0 : ℝ) ≤ (indexJoinIrreds L p.1 : ℝ) :=
      Rat.cast_nonneg.mpr (indexJoinIrreds_pos hx).le
    have hy_nn : (0 : ℝ) ≤ (indexJoinIrreds K p.2 : ℝ) :=
      Rat.cast_nonneg.mpr (indexJoinIrreds_pos hy).le
    have hpow : ((indexJoinIrreds L p.1 * indexJoinIrreds K p.2 : ℚ) : ℂ) ^ (-s) =
        (indexJoinIrreds L p.1 : ℂ) ^ (-s) * (indexJoinIrreds K p.2 : ℂ) ^ (-s) := by
      have hcast : ((indexJoinIrreds L p.1 * indexJoinIrreds K p.2 : ℚ) : ℂ) =
          (((indexJoinIrreds L p.1 : ℚ) : ℝ) : ℂ) * (((indexJoinIrreds K p.2 : ℚ) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.mul_cpow_ofReal_nonneg hx_nn hy_nn]; push_cast; rfl
    rw [Int.cast_mul, hpow]; ring

end LowerReducedProdZeta

/-! ### 4. Coprime Finite Groups, Coset Lattices, and Brown's Formula (`paper.tex:321, 331`) -/

section CoprimeGroupsAndCosets

/-- Two groups `G` and `H` are **coprime** in Brown's sense (`paper.tex:321`) if no proper
subgroup of `G × H` surjects onto both factors. -/
def AreCoprimeGroups (G H : Type*) [Group G] [Group H] : Prop :=
  ∀ I : Subgroup (G × H),
    Function.Surjective (Prod.fst ∘ I.subtype) →
    Function.Surjective (Prod.snd ∘ I.subtype) → I = ⊤

/-- Definitional unfolding of `AreCoprimeGroups`. -/
theorem areCoprimeGroups_def (G H : Type*) [Group G] [Group H] :
    AreCoprimeGroups G H =
      (∀ I : Subgroup (G × H), Function.Surjective (Prod.fst ∘ I.subtype) →
        Function.Surjective (Prod.snd ∘ I.subtype) → I = ⊤) := by rfl

/-- Characterization of `AreCoprimeGroups`. -/
theorem areCoprimeGroups_iff (G H : Type*) [Group G] [Group H] :
    AreCoprimeGroups G H ↔
      ∀ I : Subgroup (G × H), Function.Surjective (Prod.fst ∘ I.subtype) →
        Function.Surjective (Prod.snd ∘ I.subtype) → I = ⊤ := Iff.rfl

/-- Finite groups of coprime orders are coprime in Brown's sense via Goursat's lemma
(`paper.tex:321, 331`). -/
theorem areCoprimeGroups_of_coprime {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) : AreCoprimeGroups G H := by
  intro I hI₁ hI₂
  have := Subgroup.normal_goursatFst hI₁; have := Subgroup.normal_goursatSnd hI₂
  let e := Subgroup.goursatMulEquiv hI₁ hI₂
  have hdvdG : Nat.card (G ⧸ I.goursatFst) ∣ Fintype.card G := by
    rw [← Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]; exact I.goursatFst.index_dvd_card
  have hdvdH : Nat.card (H ⧸ I.goursatSnd) ∣ Fintype.card H := by
    rw [← Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]; exact I.goursatSnd.index_dvd_card
  have hcard_eq : Nat.card (G ⧸ I.goursatFst) = Nat.card (H ⧸ I.goursatSnd) :=
    Nat.card_congr e.toEquiv
  have htop1 : I.goursatFst = ⊤ := Subgroup.index_eq_one.mp <| by
    rw [Subgroup.index_eq_card]
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvdG (hcard_eq ▸ hdvdH))
  have htop2 : I.goursatSnd = ⊤ := Subgroup.index_eq_one.mp <| by
    rw [Subgroup.index_eq_card, ← hcard_eq]
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvdG (hcard_eq ▸ hdvdH))
  refine top_unique ?_
  rw [← Subgroup.top_prod_top, ← htop1, ← htop2]
  exact Subgroup.goursatFst_prod_goursatSnd_le I

/-- Every subgroup of `G × H` factors as `S.prod T` for subgroups `S ≤ G` and `T ≤ H`
(`paper.tex:331`). -/
def GroupSubgroupsFactor (G H : Type*) [Group G] [Group H] : Prop :=
  ∀ I : Subgroup (G × H), ∃ (S : Subgroup G) (T : Subgroup H), I = S.prod T

/-- Definitional unfolding of `GroupSubgroupsFactor`. -/
theorem groupSubgroupsFactor_def (G H : Type*) [Group G] [Group H] :
    GroupSubgroupsFactor G H =
      (∀ I : Subgroup (G × H), ∃ (S : Subgroup G) (T : Subgroup H), I = S.prod T) := by rfl

/-- Characterization of `GroupSubgroupsFactor`. -/
theorem groupSubgroupsFactor_iff (G H : Type*) [Group G] [Group H] :
    GroupSubgroupsFactor G H ↔
      ∀ I : Subgroup (G × H), ∃ (S : Subgroup G) (T : Subgroup H), I = S.prod T := Iff.rfl

/-- Subgroup factorization implies coprimality in Brown's sense (`paper.tex:321, 331`). -/
theorem groupSubgroupsFactor_imp_areCoprimeGroups {G H : Type*} [Group G] [Group H]
    (hfac : GroupSubgroupsFactor G H) : AreCoprimeGroups G H := by
  intro I hI₁ hI₂
  obtain ⟨S, T, rfl⟩ := hfac I
  have hS : S = ⊤ := top_unique fun g _ ↦ by
    obtain ⟨⟨⟨g', h'⟩, hg', _⟩, hg⟩ := hI₁ g; exact (hg : g' = g) ▸ hg'
  have hT : T = ⊤ := top_unique fun h _ ↦ by
    obtain ⟨⟨⟨g', h'⟩, _, hh'⟩, hh⟩ := hI₂ h; exact (hh : h' = h) ▸ hh'
  rw [hS, hT, Subgroup.top_prod_top]

/-- Every subgroup of `G × H` factors as `S.prod T` whenever `|G|` and `|H|` are coprime
(`paper.tex:331`). -/
theorem groupSubgroupsFactor_of_coprime {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) :
    GroupSubgroupsFactor G H := by
  classical
  intro I
  let S : Subgroup G := I.map (MonoidHom.fst G H)
  let T : Subgroup H := I.map (MonoidHom.snd G H)
  refine ⟨S, T, le_antisymm (fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩) ?_⟩
  let _ : Fintype S := Fintype.ofFinite S; let _ : Fintype T := Fintype.ofFinite T
  have hdvdS : Fintype.card S ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact S.card_subgroup_dvd_card
  have hdvdT : Fintype.card T ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact T.card_subgroup_dvd_card
  let I' : Subgroup (S × T) := I.comap (S.subtype.prodMap T.subtype)
  have hI'1 : Function.Surjective (Prod.fst ∘ I'.subtype) := by
    rintro ⟨g, ⟨⟨g₀, h₀⟩, hmem, hg0⟩⟩
    change g₀ = g at hg0; subst hg0
    exact ⟨⟨(⟨g₀, ⟨(g₀, h₀), hmem, rfl⟩⟩, ⟨h₀, ⟨(g₀, h₀), hmem, rfl⟩⟩), hmem⟩, rfl⟩
  have hI'2 : Function.Surjective (Prod.snd ∘ I'.subtype) := by
    rintro ⟨h, ⟨⟨g₀, h₀⟩, hmem, hh0⟩⟩
    change h₀ = h at hh0; subst hh0
    exact ⟨⟨(⟨g₀, ⟨(g₀, h₀), hmem, rfl⟩⟩, ⟨h₀, ⟨(g₀, h₀), hmem, rfl⟩⟩), hmem⟩, rfl⟩
  have htop : I' = ⊤ :=
    areCoprimeGroups_of_coprime ((hcop.coprime_dvd_left hdvdS).coprime_dvd_right hdvdT)
      I' hI'1 hI'2
  rintro ⟨g, h⟩ ⟨hg, hh⟩
  have hmem : (⟨g, hg⟩, ⟨h, hh⟩) ∈ I' := htop ▸ Subgroup.mem_top _
  exact hmem

/-- A left coset `AffineMulCoset.ofLeftCoset g H` is never empty (`≠ ⊥`). -/
@[simp]
theorem ofLeftCoset_ne_bot {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    AffineMulCoset.ofLeftCoset g H ≠ ⊥ := fun hbot ↦
  AffineMulCoset.notMem_bot g (hbot ▸ (⟨1, H.one_mem, mul_one g⟩ : g ∈ g • (H : Set G)))

private lemma coset_ne_bot_of_nonempty {G : Type*} [Group G] (C : AffineMulCoset G)
    (h : (C : Set G).Nonempty) : C ≠ ⊥ := fun hbot ↦
  let ⟨x, hx⟩ := h; AffineMulCoset.notMem_bot x (hbot ▸ hx)

private lemma coset_nonempty_of_ne_bot {G : Type*} [Group G] {C : AffineMulCoset G}
    (h : C ≠ ⊥) : (C : Set G).Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun he ↦ h (SetLike.coe_injective he)

private lemma fst_image_coset_eq_of_prod {G H : Type*} [Group G] [Group H] (g : G) (h : H)
    (S : Subgroup G) (T : Subgroup H) :
    Prod.fst '' (AffineMulCoset.ofLeftCoset (g, h) (S.prod T) : Set (G × H)) =
      (AffineMulCoset.ofLeftCoset g S : Set G) := by
  ext x
  simp only [Set.mem_image, AffineMulCoset.coe_ofLeftCoset, mem_leftCoset_iff, SetLike.mem_coe,
    Prod.exists, Prod.inv_mk, Prod.mk_mul_mk, Subgroup.mem_prod]
  exact ⟨fun ⟨a, b, ⟨ha, _⟩, hx⟩ ↦ hx ▸ ha, fun hx ↦ ⟨x, h, ⟨hx, by simp⟩, rfl⟩⟩

private lemma snd_image_coset_eq_of_prod {G H : Type*} [Group G] [Group H] (g : G) (h : H)
    (S : Subgroup G) (T : Subgroup H) :
    Prod.snd '' (AffineMulCoset.ofLeftCoset (g, h) (S.prod T) : Set (G × H)) =
      (AffineMulCoset.ofLeftCoset h T : Set H) := by
  ext y
  simp only [Set.mem_image, AffineMulCoset.coe_ofLeftCoset, mem_leftCoset_iff, SetLike.mem_coe,
    Prod.exists, Prod.inv_mk, Prod.mk_mul_mk, Subgroup.mem_prod]
  exact ⟨fun ⟨a, b, ⟨_, hb⟩, hy⟩ ↦ hy ▸ hb, fun hy ↦ ⟨g, y, ⟨by simp, hy⟩, rfl⟩⟩

private lemma coe_ofLeftCoset_prod {G H : Type*} [Group G] [Group H] (g : G) (h : H)
    (S : Subgroup G) (T : Subgroup H) :
    (AffineMulCoset.ofLeftCoset (g, h) (S.prod T) : Set (G × H)) =
      (AffineMulCoset.ofLeftCoset g S : Set G) ×ˢ (AffineMulCoset.ofLeftCoset h T : Set H) := by
  ext ⟨x, y⟩; simp [mem_leftCoset_iff, Subgroup.mem_prod]

private lemma isMulTernaryClosed_prod {G H : Type*} [Group G] [Group H]
    {S : Set G} {T : Set H} (hS : Subgroup.IsMulTernaryClosed S)
    (hT : Subgroup.IsMulTernaryClosed T) : Subgroup.IsMulTernaryClosed (S ×ˢ T) :=
  fun _ h1 _ h2 _ h3 ↦ ⟨hS h1.1 h2.1 h3.1, hT h1.2 h2.2 h3.2⟩

private noncomputable def cosetProdTo {G H : Type*} [Group G] [Group H]
    (C : AffineMulCoset (G × H)) : LowerReducedProd (AffineMulCoset G) (AffineMulCoset H) := by
  classical
  exact if hC : C = ⊥ then ⊥ else
    let hne := coset_nonempty_of_ne_bot hC
    let C₁ : AffineMulCoset G :=
      ⟨Prod.fst '' (C : Set (G × H)), C.isMulTernaryClosed_coe.image (MonoidHom.fst G H)⟩
    let C₂ : AffineMulCoset H :=
      ⟨Prod.snd '' (C : Set (G × H)), C.isMulTernaryClosed_coe.image (MonoidHom.snd G H)⟩
    LowerReducedProd.pair (coset_ne_bot_of_nonempty C₁ (hne.image Prod.fst))
      (coset_ne_bot_of_nonempty C₂ (hne.image Prod.snd))

private def cosetProdInv {G H : Type*} [Group G] [Group H]
    (z : LowerReducedProd (AffineMulCoset G) (AffineMulCoset H)) : AffineMulCoset (G × H) :=
  WithBot.recBotCoe ⊥
    (fun p : {A : AffineMulCoset G // A ≠ ⊥} × {B : AffineMulCoset H // B ≠ ⊥} ↦
      ⟨(p.1.1 : Set G) ×ˢ (p.2.1 : Set H),
        isMulTernaryClosed_prod p.1.1.isMulTernaryClosed_coe p.2.1.isMulTernaryClosed_coe⟩)
    z.val

private lemma cosetProdTo_of_ne_bot {G H : Type*} [Group G] [Group H]
    {C : AffineMulCoset (G × H)} (hC : C ≠ ⊥) :
    cosetProdTo C =
      let hne := coset_nonempty_of_ne_bot hC
      let C₁ : AffineMulCoset G :=
        ⟨Prod.fst '' (C : Set (G × H)), C.isMulTernaryClosed_coe.image (MonoidHom.fst G H)⟩
      let C₂ : AffineMulCoset H :=
        ⟨Prod.snd '' (C : Set (G × H)), C.isMulTernaryClosed_coe.image (MonoidHom.snd G H)⟩
      LowerReducedProd.pair (coset_ne_bot_of_nonempty C₁ (hne.image Prod.fst))
        (coset_ne_bot_of_nonempty C₂ (hne.image Prod.snd)) := by
  classical
  simp only [cosetProdTo]
  split_ifs with h
  · exact (hC h).elim
  · rfl

private lemma cosetProdInv_cosetProdTo {G H : Type*} [Group G] [Group H]
    (hfac : GroupSubgroupsFactor G H) (C : AffineMulCoset (G × H)) :
    cosetProdInv (cosetProdTo C) = C := by
  classical
  by_cases hC : C = ⊥
  · subst hC; simp [cosetProdTo, cosetProdInv]
  · simp only [cosetProdTo_of_ne_bot hC, cosetProdInv, LowerReducedProd.val_pair,
      WithBot.recBotCoe_coe]
    rcases eq_bot_or_exists_ofLeftCoset C with rfl | ⟨⟨g, h⟩, I, rfl⟩
    · exact (hC rfl).elim
    · obtain ⟨S, T, rfl⟩ := hfac I
      refine SetLike.coe_injective ?_
      change (Prod.fst '' (AffineMulCoset.ofLeftCoset (g, h) (S.prod T) : Set (G × H))) ×ˢ
          (Prod.snd '' (AffineMulCoset.ofLeftCoset (g, h) (S.prod T) : Set (G × H))) =
        (AffineMulCoset.ofLeftCoset (g, h) (S.prod T) : Set (G × H))
      rw [fst_image_coset_eq_of_prod, snd_image_coset_eq_of_prod, coe_ofLeftCoset_prod]

private lemma cosetProdInv_le_iff {G H : Type*} [Group G] [Group H]
    (z₁ z₂ : LowerReducedProd (AffineMulCoset G) (AffineMulCoset H)) :
    cosetProdInv z₁ ≤ cosetProdInv z₂ ↔ z₁ ≤ z₂ := by
  rcases LowerReducedProd.eq_bot_or_exists_pair z₁ with rfl | ⟨A₁, B₁, hA₁, hB₁, rfl⟩
  · simp [cosetProdInv]
  · rcases LowerReducedProd.eq_bot_or_exists_pair z₂ with rfl | ⟨A₂, B₂, hA₂, hB₂, rfl⟩
    · have hne := (coset_nonempty_of_ne_bot hA₁).prod (coset_nonempty_of_ne_bot hB₁)
      simp only [cosetProdInv, LowerReducedProd.val_pair, WithBot.recBotCoe_coe]
      exact ⟨fun hle ↦ let ⟨p, hp⟩ := hne; (AffineMulCoset.notMem_bot p (hle hp)).elim,
        fun hle ↦ (LowerReducedProd.pair_ne_bot hA₁ hB₁ (le_bot_iff.mp hle)).elim⟩
    · simp only [cosetProdInv, LowerReducedProd.val_pair, WithBot.recBotCoe_coe,
        LowerReducedProd.pair_le_pair]
      change (A₁ : Set G) ×ˢ (B₁ : Set H) ⊆ (A₂ : Set G) ×ˢ (B₂ : Set H) ↔ A₁ ≤ A₂ ∧ B₁ ≤ B₂
      rw [Set.prod_subset_prod_iff]
      have hA₁ne := coset_nonempty_of_ne_bot hA₁; have hB₁ne := coset_nonempty_of_ne_bot hB₁
      exact ⟨fun h ↦ h.elim id fun h' ↦ h'.elim (fun h1 ↦ (hA₁ne.ne_empty h1).elim)
        (fun h2 ↦ (hB₁ne.ne_empty h2).elim), fun h ↦ Or.inl h⟩

/-- Order isomorphism `𝒞(G × H) ≃o 𝒞(G) ⋆ 𝒞(H)` whenever every subgroup of `G × H` factors as
`S × T` (`paper.tex:331`). -/
noncomputable def cosetLattice_prod_orderIso {G H : Type*} [Group G] [Group H]
    (hfac : GroupSubgroupsFactor G H) :
    AffineMulCoset (G × H) ≃o LowerReducedProd (AffineMulCoset G) (AffineMulCoset H) where
  toFun := cosetProdTo
  invFun := cosetProdInv
  left_inv := cosetProdInv_cosetProdTo hfac
  right_inv z := by
    classical
    rcases LowerReducedProd.eq_bot_or_exists_pair z with rfl | ⟨A, B, hA, hB, rfl⟩
    · simp [cosetProdTo, cosetProdInv]
    · have hAne := coset_nonempty_of_ne_bot hA; have hBne := coset_nonempty_of_ne_bot hB
      let AB : AffineMulCoset (G × H) :=
        ⟨(A : Set G) ×ˢ (B : Set H),
          isMulTernaryClosed_prod A.isMulTernaryClosed_coe B.isMulTernaryClosed_coe⟩
      have hAB_ne : AB ≠ ⊥ := coset_ne_bot_of_nonempty AB (hAne.prod hBne)
      change cosetProdTo AB = LowerReducedProd.pair hA hB
      rw [cosetProdTo_of_ne_bot hAB_ne, LowerReducedProd.pair_inj]
      constructor <;> apply SetLike.coe_injective
      · change Prod.fst '' ((A : Set G) ×ˢ (B : Set H)) = (A : Set G)
        exact Set.fst_image_prod _ hBne
      · change Prod.snd '' ((A : Set G) ×ˢ (B : Set H)) = (B : Set H)
        exact Set.snd_image_prod hAne (B : Set H)
  map_rel_iff' := by
    intro C₁ C₂
    have hspec := cosetProdInv_le_iff (cosetProdTo C₁) (cosetProdTo C₂)
    rw [cosetProdInv_cosetProdTo hfac C₁, cosetProdInv_cosetProdTo hfac C₂] at hspec
    exact hspec.symm

theorem cosetLattice_prod_orderIso_bot {G H : Type*} [Group G] [Group H]
    (hfac : GroupSubgroupsFactor G H) : cosetLattice_prod_orderIso hfac ⊥ = ⊥ :=
  (cosetLattice_prod_orderIso hfac).map_bot

theorem cosetLattice_prod_orderIso_symm_bot {G H : Type*} [Group G] [Group H]
    (hfac : GroupSubgroupsFactor G H) : (cosetLattice_prod_orderIso hfac).symm ⊥ = ⊥ :=
  (cosetLattice_prod_orderIso hfac).symm.map_bot

@[simp]
theorem cosetLattice_prod_orderIso_symm_coe {G H : Type*} [Group G] [Group H]
    (hfac : GroupSubgroupsFactor G H)
    (A : {C : AffineMulCoset G // C ≠ ⊥}) (B : {D : AffineMulCoset H // D ≠ ⊥}) :
    ((cosetLattice_prod_orderIso hfac).symm ↑(A, B) : Set (G × H)) =
      (A.1 : Set G) ×ˢ (B.1 : Set H) := by rfl

/-- Explicit image of a product coset `(g, h)(S × T)` under `cosetLattice_prod_orderIso`. -/
@[simp]
theorem cosetLattice_prod_orderIso_ofLeftCoset {G H : Type*} [Group G] [Group H]
    (hfac : GroupSubgroupsFactor G H) (g : G) (h : H) (S : Subgroup G) (T : Subgroup H) :
    cosetLattice_prod_orderIso hfac (AffineMulCoset.ofLeftCoset (g, h) (S.prod T)) =
      LowerReducedProd.pair (ofLeftCoset_ne_bot g S) (ofLeftCoset_ne_bot h T) := by
  apply (cosetLattice_prod_orderIso hfac).symm.injective
  rw [OrderIso.symm_apply_apply]
  refine SetLike.coe_injective ?_
  rw [LowerReducedProd.pair_eq_coe, cosetLattice_prod_orderIso_symm_coe, coe_ofLeftCoset_prod]

/-- Multiplicativity of Hall's group probabilistic zeta function when every subgroup of `G × H`
factors as `S.prod T`, deduced via `probZeta_cosetLattice_succ`,
`cosetLattice_prod_orderIso`, and `probZeta_lowerReducedProd` (`paper.tex:321, 331`). -/
theorem groupProbZeta_prod_of_groupSubgroupsFactor {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] (hfac : GroupSubgroupsFactor G H) (s : ℂ) :
    groupProbZeta (G × H) s = groupProbZeta G s * groupProbZeta H s := by
  have : IsAtomistic (AffineMulCoset G) := isAtomistic_cosetLattice G
  have hiso : probZeta (AffineMulCoset (G × H)) (s + 1) =
      probZeta (LowerReducedProd (AffineMulCoset G) (AffineMulCoset H)) (s + 1) :=
    OrderIso.probZeta_eq (cosetLattice_prod_orderIso hfac) (s + 1)
  rw [← probZeta_cosetLattice_succ (G × H) s, hiso,
    probZeta_lowerReducedProd, probZeta_cosetLattice_succ G s, probZeta_cosetLattice_succ H s]

/-- **Brown's coprime product formula** (`paper.tex:321, 331`): for finite groups `G` and `H` of
coprime orders, `P(G × H, s) = P(G, s) P(H, s)` for all `s : ℂ`. -/
theorem groupProbZeta_prod_of_coprime {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) (s : ℂ) :
    groupProbZeta (G × H) s = groupProbZeta G s * groupProbZeta H s :=
  groupProbZeta_prod_of_groupSubgroupsFactor (groupSubgroupsFactor_of_coprime hcop) s

/-- Combinatorial Brown product formula for generation probabilities `P(G × H, s) = P(G, s) P(H, s)`
at non-negative integers `s : ℕ` for finite groups of coprime orders. -/
theorem groupProbGen_prod_of_coprime {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) (s : ℕ) :
    groupProbGen (G × H) s = groupProbGen G s * groupProbGen H s := by
  apply Rat.cast_injective (α := ℂ)
  rw [groupProbGen_eq_groupProbZeta, Rat.cast_mul, groupProbGen_eq_groupProbZeta,
    groupProbGen_eq_groupProbZeta, groupProbZeta_prod_of_coprime hcop]

/-- Combinatorial Brown product formula `P(G × H, s) = P(G, s) P(H, s)` for all coprime finite
groups in Brown's sense (`AreCoprimeGroups G H`, `paper.tex:321`). -/
theorem groupProbGen_prod_of_areCoprimeGroups {G H : Type*} [Group G] [Fintype G]
    [Group H] [Fintype H] (hcop : AreCoprimeGroups G H) (s : ℕ) :
    groupProbGen (G × H) s = groupProbGen G s * groupProbGen H s := by
  classical
  have hcount : groupGenCount (G × H) ⊤ s = groupGenCount G ⊤ s * groupGenCount H ⊤ s := by
    rw [groupGenCount_def, groupGenCount_def, groupGenCount_def, ← Finset.card_product]
    refine Finset.card_bij (fun f _ ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) ?_ ?_ ?_
    · intro f hf
      have htop : Subgroup.closure (Set.range f) = ⊤ := (Finset.mem_filter.mp hf).2
      have hfst : Subgroup.closure (Set.range fun i ↦ (f i).1) = ⊤ := by
        rw [show (fun i ↦ (f i).1) = Prod.fst ∘ f from rfl, Set.range_comp,
          ← MonoidHom.coe_fst, ← MonoidHom.map_closure, htop,
          Subgroup.map_top_of_surjective _ Prod.fst_surjective]
      have hsnd : Subgroup.closure (Set.range fun i ↦ (f i).2) = ⊤ := by
        rw [show (fun i ↦ (f i).2) = Prod.snd ∘ f from rfl, Set.range_comp,
          ← MonoidHom.coe_snd, ← MonoidHom.map_closure, htop,
          Subgroup.map_top_of_surjective _ Prod.snd_surjective]
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfst⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsnd⟩⟩
    · intro f₁ _ f₂ _ h; ext i; exacts [congrFun (Prod.mk.inj h).1 i, congrFun (Prod.mk.inj h).2 i]
    · rintro ⟨f₁, f₂⟩ hp
      obtain ⟨hf₁, hf₂⟩ := Finset.mem_product.mp hp
      have hf₁' : Subgroup.closure (Set.range f₁) = ⊤ := (Finset.mem_filter.mp hf₁).2
      have hf₂' : Subgroup.closure (Set.range f₂) = ⊤ := (Finset.mem_filter.mp hf₂).2
      let f : Fin s → G × H := fun i ↦ (f₁ i, f₂ i)
      let I : Subgroup (G × H) := Subgroup.closure (Set.range f)
      have hsurj₁ : Function.Surjective (Prod.fst ∘ I.subtype) := fun g ↦ by
        have hg : g ∈ I.map (MonoidHom.fst G H) := by
          rw [MonoidHom.map_closure]; change g ∈ Subgroup.closure (Prod.fst '' Set.range f)
          rw [← Set.range_comp, show Prod.fst ∘ f = f₁ from rfl, hf₁']; exact Subgroup.mem_top g
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Subgroup.mem_map.mp hg; exact ⟨⟨(x, y), hxy⟩, rfl⟩
      have hsurj₂ : Function.Surjective (Prod.snd ∘ I.subtype) := fun h ↦ by
        have hh : h ∈ I.map (MonoidHom.snd G H) := by
          rw [MonoidHom.map_closure]; change h ∈ Subgroup.closure (Prod.snd '' Set.range f)
          rw [← Set.range_comp, show Prod.snd ∘ f = f₂ from rfl, hf₂']; exact Subgroup.mem_top h
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Subgroup.mem_map.mp hh; exact ⟨⟨(x, y), hxy⟩, rfl⟩
      exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop I hsurj₁ hsurj₂⟩, rfl⟩
  rw [groupProbGen_def, groupProbGen_def, groupProbGen_def, hcount, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]

end CoprimeGroupsAndCosets

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

private lemma isAtomistic_finset_fin2 : IsAtomistic (Finset (Fin 2)) := by
  rw [isAtomistic_iff_forall_supIrred_iff_isAtom]
  intro s
  refine ⟨fun hs ↦ ?_, IsAtom.supIrred⟩
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs.ne_bot
  have hs_eq : ({a} : Finset (Fin 2)) ⊔ (s.erase a) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    exact ⟨by rintro (rfl | ⟨_, hx⟩); exacts [ha, hx],
      fun hx ↦ if hxa : x = a then Or.inl hxa else Or.inr ⟨hxa, hx⟩⟩
  rcases hs.2 hs_eq with h1 | h2
  · rw [← h1]
    exact ⟨by simp, fun t ht ↦ by rw [Finset.ssubset_singleton_iff] at ht; exact ht⟩
  · exfalso; rw [← h2] at ha; exact (Finset.notMem_erase a s) ha

private lemma supIrred_finset_fin2_iff (s : Finset (Fin 2)) :
    SupIrred s ↔ s = {0} ∨ s = {1} := by
  rw [(isAtomistic_iff_forall_supIrred_iff_isAtom (Finset (Fin 2))).mp isAtomistic_finset_fin2 s]
  constructor
  · intro hs; fin_cases s
    · exact (hs.1 rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ((by decide : ({0} : Finset (Fin 2)) ≠ ⊥)
        (hs.lt_iff.mp (by decide : ({0} : Finset (Fin 2)) < {0, 1}))).elim
  · rintro (rfl | rfl) <;> refine ⟨by decide, fun t ht ↦ ?_⟩ <;>
      · rw [Finset.ssubset_singleton_iff] at ht; exact ht

private lemma cpow_two_neg_two : (2 : ℂ) ^ (-2 : ℂ) = 1 / 4 := by
  rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  norm_num

private lemma probZeta_finset_fin2_two : probZeta (Finset (Fin 2)) 2 = 1 / 2 := by
  have hJ : joinIrreds (Finset (Fin 2)) = ({{0}, {1}} : Finset (Finset (Fin 2))) := by
    ext s; rw [mem_joinIrreds, supIrred_finset_fin2_iff]; fin_cases s <;> decide
  have hJ0 : joinIrredsBelow (Finset (Fin 2)) {0} = ({{0}} : Finset (Finset (Fin 2))) := by
    ext s; rw [mem_joinIrredsBelow, supIrred_finset_fin2_iff]; fin_cases s <;> decide
  have hJ1 : joinIrredsBelow (Finset (Fin 2)) {1} = ({{1}} : Finset (Finset (Fin 2))) := by
    ext s; rw [mem_joinIrredsBelow, supIrred_finset_fin2_iff]; fin_cases s <;> decide
  have hJ01 : joinIrredsBelow (Finset (Fin 2)) {0, 1} = ({{0}, {1}} : Finset (Finset (Fin 2))) := by
    ext s; rw [mem_joinIrredsBelow, supIrred_finset_fin2_iff]; fin_cases s <;> decide
  have hmu0 : IncidenceAlgebra.mu ℤ ({0} : Finset (Fin 2)) ⊤ = -1 :=
    mu_top_of_isCoatom ⟨by decide, fun c hc ↦ by
      rw [Finset.top_eq_univ]; fin_cases c <;> revert hc <;> decide⟩
  have hmu1 : IncidenceAlgebra.mu ℤ ({1} : Finset (Fin 2)) ⊤ = -1 :=
    mu_top_of_isCoatom ⟨by decide, fun c hc ↦ by
      rw [Finset.top_eq_univ]; fin_cases c <;> revert hc <;> decide⟩
  have hmu01 : IncidenceAlgebra.mu ℤ ({0, 1} : Finset (Fin 2)) ⊤ = 1 :=
    IncidenceAlgebra.mu_self ({0, 1} : Finset (Fin 2))
  have huniv : (Finset.univ.erase (⊥ : Finset (Fin 2)) : Finset (Finset (Fin 2))) =
      {{0}, {1}, {0, 1}} := by decide
  rw [probZeta_def, huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hidx0 : indexJoinIrreds (Finset (Fin 2)) {0} = 2 := by
    rw [indexJoinIrreds_def, hJ, hJ0]; norm_num
  have hidx1 : indexJoinIrreds (Finset (Fin 2)) {1} = 2 := by
    rw [indexJoinIrreds_def, hJ, hJ1]; norm_num
  have hidx01 : indexJoinIrreds (Finset (Fin 2)) {0, 1} = 1 := by
    rw [indexJoinIrreds_def, hJ, hJ01]; norm_num
  rw [hmu0, hmu1, hmu01, hidx0, hidx1, hidx01]; norm_num [cpow_two_neg_two]

private lemma supIrred_fin3_iff (x : Fin 3) : SupIrred x ↔ x ≠ 0 := by
  refine ⟨fun h ↦ h.ne_bot, fun hx ↦ ?_⟩
  rw [supIrred_iff_ne_bot_and_forall]
  refine ⟨hx, fun {a b} hab ↦ (le_total b a).imp
    (fun h ↦ by rwa [sup_eq_left.mpr h] at hab) (fun h ↦ by rwa [sup_eq_right.mpr h] at hab)⟩

private lemma probZeta_fin3_two : probZeta (Fin 3) 2 = 3 / 4 := by
  have hJ : joinIrreds (Fin 3) = ({1, 2} : Finset (Fin 3)) := by
    ext x; rw [mem_joinIrreds, supIrred_fin3_iff]; fin_cases x <;> decide
  have hJ1 : joinIrredsBelow (Fin 3) 1 = ({1} : Finset (Fin 3)) := by
    ext x; rw [mem_joinIrredsBelow, supIrred_fin3_iff]; fin_cases x <;> decide
  have hJ2 : joinIrredsBelow (Fin 3) 2 = ({1, 2} : Finset (Fin 3)) := by
    ext x; rw [mem_joinIrredsBelow, supIrred_fin3_iff]; fin_cases x <;> decide
  have hmu1 : IncidenceAlgebra.mu ℤ (1 : Fin 3) ⊤ = -1 :=
    mu_top_of_isCoatom ⟨by decide, fun c hc ↦ by fin_cases c <;> revert hc <;> decide⟩
  have hmu2 : IncidenceAlgebra.mu ℤ (2 : Fin 3) ⊤ = 1 := IncidenceAlgebra.mu_self (2 : Fin 3)
  have huniv : (Finset.univ.erase (⊥ : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
  rw [probZeta_def, huniv, Finset.sum_pair (by decide)]
  have hidx1 : indexJoinIrreds (Fin 3) 1 = 2 := by rw [indexJoinIrreds_def, hJ, hJ1]; norm_num
  have hidx2 : indexJoinIrreds (Fin 3) 2 = 1 := by rw [indexJoinIrreds_def, hJ, hJ2]; norm_num
  rw [hmu1, hmu2, hidx1, hidx2]; norm_num [cpow_two_neg_two]

/-- Non-vacuity witness for `LowerReducedProd` and `probZeta_lowerReducedProd` on an atomistic
Boolean lattice `Finset (Fin 2)` and a non-atomistic chain `Fin 3`, verifying
`P(ℬ_2 ⋆ Fin 3, 2) = P(ℬ_2, 2) * P(Fin 3, 2) = 3 / 8` and `|ℬ_2 ⋆ Fin 3| = 7`. -/
theorem lowerReducedProd_finset_fin3_witness :
    IsAtomistic (Finset (Fin 2)) ∧ ¬ IsAtomistic (Fin 3) ∧
      Fintype.card (LowerReducedProd (Finset (Fin 2)) (Fin 3)) = 7 ∧
      probZeta (LowerReducedProd (Finset (Fin 2)) (Fin 3)) 2 = 3 / 8 := by
  have : IsAtomistic (Finset (Fin 2)) := isAtomistic_finset_fin2
  have hnot : ¬ IsAtomistic (Fin 3) := fun hatom ↦ by
    have ha := ((isAtomistic_iff_forall_supIrred_iff_isAtom (Fin 3)).mp hatom 2).mp
      ((supIrred_fin3_iff 2).mpr (by decide))
    exact absurd (ha.lt_iff.mp (show (1 : Fin 3) < 2 by decide)) (by decide)
  have hcard : Fintype.card (LowerReducedProd (Finset (Fin 2)) (Fin 3)) = 7 := by
    rw [LowerReducedProd.card_lowerReducedProd,
      show Fintype.card (Finset (Fin 2)) = 4 by decide, show Fintype.card (Fin 3) = 3 by decide]
  refine ⟨isAtomistic_finset_fin2, hnot, hcard, ?_⟩
  rw [probZeta_lowerReducedProd, probZeta_finset_fin2_two, probZeta_fin3_two]; norm_num

private lemma groupProbGen_zmod2_one : groupProbGen (Multiplicative (ZMod 2)) 1 = 1 / 2 := by
  have hcount : groupGenCount (Multiplicative (ZMod 2)) ⊤ 1 = 1 := by
    rw [groupGenCount_def]
    refine Finset.card_eq_one.mpr ⟨fun _ ↦ Multiplicative.ofAdd 1, ?_⟩
    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro htop; funext i; fin_cases i
      obtain ⟨a, ha⟩ : ∃ a : ZMod 2, f 0 = Multiplicative.ofAdd a :=
        ⟨Multiplicative.toAdd (f 0), rfl⟩
      fin_cases a
      · have hsub : Subgroup.closure (Set.range f) = ⊥ :=
          Subgroup.closure_eq_bot_iff.mpr (by rintro _ ⟨j, rfl⟩; fin_cases j; exact ha)
        have hm := Subgroup.mem_bot.mp
          (hsub ▸ htop ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 2)))
        exact ((by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd hm)).elim
      · exact ha
    · rintro rfl; refine top_unique fun g _ ↦ ?_
      obtain ⟨b, hb⟩ : ∃ b : ZMod 2, g = Multiplicative.ofAdd b := ⟨Multiplicative.toAdd g, rfl⟩
      rw [hb]; fin_cases b
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure ⟨0, rfl⟩
  rw [groupProbGen_def, hcount, show Fintype.card (Multiplicative (ZMod 2)) = 2 by decide]; norm_num

private lemma groupProbGen_zmod3_one : groupProbGen (Multiplicative (ZMod 3)) 1 = 2 / 3 := by
  have hcount : groupGenCount (Multiplicative (ZMod 3)) ⊤ 1 = 2 := by
    rw [groupGenCount_def]
    let f₁ : Fin 1 → Multiplicative (ZMod 3) := fun _ ↦ Multiplicative.ofAdd 1
    let f₂ : Fin 1 → Multiplicative (ZMod 3) := fun _ ↦ Multiplicative.ofAdd 2
    have hne12 : f₁ ≠ f₂ := fun h ↦
      (by decide : (1 : ZMod 3) ≠ 2) (congrArg (fun g ↦ Multiplicative.toAdd (g 0)) h)
    have hgen (a : ZMod 3) (ha : a = 1 ∨ a = 2) :
        Subgroup.closure ({Multiplicative.ofAdd a} : Set (Multiplicative (ZMod 3))) = ⊤ := by
      refine top_unique fun g _ ↦ ?_
      have hma : Multiplicative.ofAdd a ∈
          Subgroup.closure ({Multiplicative.ofAdd a} : Set (Multiplicative (ZMod 3))) :=
        Subgroup.subset_closure rfl
      have hmn : Multiplicative.ofAdd (-a) ∈
          Subgroup.closure ({Multiplicative.ofAdd a} : Set (Multiplicative (ZMod 3))) := by simp
      obtain ⟨b, hb⟩ : ∃ b : ZMod 3, g = Multiplicative.ofAdd b := ⟨Multiplicative.toAdd g, rfl⟩
      rw [hb]; rcases ha with rfl | rfl <;> fin_cases b
      · exact Subgroup.one_mem _
      · exact hma
      · change Multiplicative.ofAdd (2 : ZMod 3) ∈ _
        exact (show (-1 : ZMod 3) = 2 by decide) ▸ hmn
      · exact Subgroup.one_mem _
      · change Multiplicative.ofAdd (1 : ZMod 3) ∈ _
        exact (show (-2 : ZMod 3) = 1 by decide) ▸ hmn
      · exact hma
    have hsub : (Finset.univ.filter fun f : Fin 1 → Multiplicative (ZMod 3) ↦
        Subgroup.closure (Set.range f) = ⊤) = {f₁, f₂} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro htop
        obtain ⟨a, ha⟩ : ∃ a : ZMod 3, f 0 = Multiplicative.ofAdd a :=
          ⟨Multiplicative.toAdd (f 0), rfl⟩
        fin_cases a
        · have hs : Subgroup.closure (Set.range f) = ⊥ :=
            Subgroup.closure_eq_bot_iff.mpr (by rintro _ ⟨j, rfl⟩; fin_cases j; exact ha)
          have hm := Subgroup.mem_bot.mp
            (hs ▸ htop ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 3)))
          exact ((by decide : (1 : ZMod 3) ≠ 0) (congrArg Multiplicative.toAdd hm)).elim
        · left; funext i; fin_cases i; exact ha
        · right; funext i; fin_cases i; exact ha
      · rintro (rfl | rfl)
        · rw [show Set.range f₁ = {Multiplicative.ofAdd (1 : ZMod 3)} by ext x; simp [f₁]]
          exact hgen 1 (Or.inl rfl)
        · rw [show Set.range f₂ = {Multiplicative.ofAdd (2 : ZMod 3)} by ext x; simp [f₂]]
          exact hgen 2 (Or.inr rfl)
    rw [hsub, Finset.card_pair hne12]
  rw [groupProbGen_def, hcount, show Fintype.card (Multiplicative (ZMod 3)) = 3 by decide]; norm_num

/-- Non-vacuity witness verifying `groupSubgroupsFactor_of_coprime`,
`cosetLattice_prod_orderIso`, `groupProbZeta_prod_of_coprime`, and
`probZeta (LowerReducedProd (AffineMulCoset G) (AffineMulCoset H))` on
`G = Multiplicative (ZMod 2)` and `H = Multiplicative (ZMod 3)`. -/
theorem cosetLattice_zmod2_zmod3_witness :
    let G := Multiplicative (ZMod 2)
    let H := Multiplicative (ZMod 3)
    Nat.Coprime (Fintype.card G) (Fintype.card H) ∧ GroupSubgroupsFactor G H ∧
      Nonempty (AffineMulCoset (G × H) ≃o
        LowerReducedProd (AffineMulCoset G) (AffineMulCoset H)) ∧
      groupProbZeta (G × H) 1 = 1 / 3 ∧
      probZeta (LowerReducedProd (AffineMulCoset G) (AffineMulCoset H)) 2 = 1 / 3 := by
  intro G H
  have hcop : Nat.Coprime (Fintype.card G) (Fintype.card H) := by
    rw [show Fintype.card G = 2 by decide, show Fintype.card H = 3 by decide]; decide
  have hfac := groupSubgroupsFactor_of_coprime hcop
  have hpz1 : groupProbZeta G 1 = 1 / 2 := by
    have h := groupProbGen_eq_groupProbZeta G 1
    rw [groupProbGen_zmod2_one] at h; push_cast at h; exact h.symm
  have hpz2 : groupProbZeta H 1 = 2 / 3 := by
    have h := groupProbGen_eq_groupProbZeta H 1
    rw [groupProbGen_zmod3_one] at h; push_cast at h; exact h.symm
  have hpz_prod : groupProbZeta (G × H) 1 = 1 / 3 := by
    rw [groupProbZeta_prod_of_coprime hcop 1, hpz1, hpz2]; norm_num
  have : IsAtomistic (AffineMulCoset G) := isAtomistic_cosetLattice G
  have hpz_lrp : probZeta (LowerReducedProd (AffineMulCoset G) (AffineMulCoset H)) 2 = 1 / 3 := by
    rw [probZeta_lowerReducedProd, show (2 : ℂ) = (1 : ℂ) + 1 by norm_num,
      probZeta_cosetLattice_succ G 1, probZeta_cosetLattice_succ H 1, hpz1, hpz2]; norm_num
  exact ⟨hcop, hfac, ⟨cosetLattice_prod_orderIso hfac⟩, hpz_prod, hpz_lrp⟩

end Witnesses

end

end Papers.arxiv_2112_13766
