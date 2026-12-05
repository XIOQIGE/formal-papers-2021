module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Alahmadi, Krishna Gopal Benerjee,
   Sourav Deb, Manish K Gupta, "DNA Codes over the Ring $\mathbb{Z}_4 + w\mathbb{Z}_4$",
   arXiv:2110.09089 (v1), https://arxiv.org/abs/2110.09089. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Rings $\mathcal{R}_\theta = \mathbb{Z}_4 + w\mathbb{Z}_4$ and Standard-Form Linear Codes

Formalization of the 16 finite commutative rings
$\mathcal{R}_\theta = \mathbb{Z}_4[w]/(w^2 - \theta)$ (`arXiv:2110.09089v1`), their classification
into 8 principal local chain rings across three families and 8 non-chain rings, explicit
zero-divisor, unit, and ideal-chain characterizations, and standard-form generator matrices with
exact codeword counts.

## Main declarations

* `Papers.arxiv_2110_09089.RingTheta`: canonical carrier `QuadraticAlgebra (ZMod 4) θ.1 θ.2`.
* `Papers.arxiv_2110_09089.IsChainRing`, `Papers.arxiv_2110_09089.HasPrincipalIdealChain`,
  `Papers.arxiv_2110_09089.isChainRing_iff_hasPrincipalIdealChain`: chain-ring predicate.
* `Papers.arxiv_2110_09089.chainRingParams`, `Papers.arxiv_2110_09089.nonChainRingParams`,
  `Papers.arxiv_2110_09089.isChainRing_iff_mem_chainRingParams`,
  `Papers.arxiv_2110_09089.not_isChainRing_of_mem_nonChainRingParams`: exact 8-vs-8 partition.
* `Papers.arxiv_2110_09089.zeroDivisorSet`, `Papers.arxiv_2110_09089.unitSet`,
  `Papers.arxiv_2110_09089.zeroDivisorSet_chainFamilyA`,
  `Papers.arxiv_2110_09089.zeroDivisorSet_chainFamilyB`,
  `Papers.arxiv_2110_09089.zeroDivisorSet_chainFamilyC`,
  `Papers.arxiv_2110_09089.unitSet_chainFamilyA`,
  `Papers.arxiv_2110_09089.unitSet_chainFamilyB`,
  `Papers.arxiv_2110_09089.unitSet_chainFamilyC`,
  `Papers.arxiv_2110_09089.idealChain_chainFamilyA`,
  `Papers.arxiv_2110_09089.idealChain_chainFamilyB`,
  `Papers.arxiv_2110_09089.idealChain_chainFamilyC`,
  `Papers.arxiv_2110_09089.natCard_ideal_chainFamilyA`,
  `Papers.arxiv_2110_09089.natCard_ideal_chainFamilyB`,
  `Papers.arxiv_2110_09089.natCard_ideal_chainFamilyC`: ideal structure across the three
  chain-ring families.
* `Papers.arxiv_2110_09089.rowSpanCode`, `Papers.arxiv_2110_09089.stdGenMatrixA`,
  `Papers.arxiv_2110_09089.stdGenMatrix4`, `Papers.arxiv_2110_09089.stdGenMatrixB`,
  `Papers.arxiv_2110_09089.stdGenMatrixC`, `Papers.arxiv_2110_09089.natCard_stdCodeA`,
  `Papers.arxiv_2110_09089.natCard_rowSpanCode_stdGenMatrix4`,
  `Papers.arxiv_2110_09089.natCard_stdCodeB`, `Papers.arxiv_2110_09089.natCard_stdCodeC`:
  standard-form generator matrices and exact codeword cardinalities.

## Source correspondence

* `main.tex` (Section 2, Table 1, Eqs. (1)–(3), lines 152–249).
-/

public section

namespace Papers.arxiv_2110_09089

open Matrix TauCeti
open scoped QuadraticAlgebra

/-- The finite commutative ring $\mathcal{R}_\theta = \mathbb{Z}_4 + w\mathbb{Z}_4$ with
$w^2 = \theta$, parameterized by
$\theta = (\theta_0, \theta_1) \in \mathbb{Z}_4 \times \mathbb{Z}_4$. -/
abbrev RingTheta (θ : ZMod 4 × ZMod 4) : Type :=
  QuadraticAlgebra (ZMod 4) θ.1 θ.2

/-- Scoped `Fintype` instance on `RingTheta θ` via `QuadraticAlgebra.equivProd`. -/
scoped instance instFintypeRingTheta (θ : ZMod 4 × ZMod 4) : Fintype (RingTheta θ) :=
  Fintype.ofEquiv (ZMod 4 × ZMod 4) (QuadraticAlgebra.equivProd θ.1 θ.2).symm

/-- Canonical generator $w = (0, 1) \in \mathcal{R}_\theta$. -/
@[expose] def wElem (θ : ZMod 4 × ZMod 4) : RingTheta θ :=
  QuadraticAlgebra.omega

/-- Definitional unfolding of `wElem`. -/
theorem wElem_def (θ : ZMod 4 × ZMod 4) :
    wElem θ = (QuadraticAlgebra.omega : RingTheta θ) :=
  rfl

/-- Constructor `a + b * w` in `RingTheta θ`. -/
@[expose] def mkR (θ : ZMod 4 × ZMod 4) (a b : ZMod 4) : RingTheta θ :=
  ⟨a, b⟩

/-- Definitional unfolding of `mkR`. -/
theorem mkR_def (θ : ZMod 4 × ZMod 4) (a b : ZMod 4) : mkR θ a b = ⟨a, b⟩ := rfl

@[simp, grind =]
theorem mkR_re (θ : ZMod 4 × ZMod 4) (a b : ZMod 4) : (mkR θ a b).re = a := rfl

@[simp, grind =]
theorem mkR_im (θ : ZMod 4 × ZMod 4) (a b : ZMod 4) : (mkR θ a b).im = b := rfl

/-- `wElem θ` satisfies `w^2 = ⟨θ.1, θ.2⟩`. -/
@[simp, grind =]
theorem wElem_sq (θ : ZMod 4 × ZMod 4) : wElem θ ^ 2 = mkR θ θ.1 θ.2 := by
  ext <;> simp [wElem_def, sq, mkR_def]

/-- Exact cardinality `|RingTheta θ| = 16`. -/
theorem card_ringTheta (θ : ZMod 4 × ZMod 4) : Fintype.card (RingTheta θ) = 16 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd θ.1 θ.2), Fintype.card_prod,
    ZMod.card]

/-- `Nat.card (RingTheta θ) = 16`. -/
theorem natCard_ringTheta (θ : ZMod 4 × ZMod 4) : Nat.card (RingTheta θ) = 16 := by
  rw [Nat.card_eq_fintype_card, card_ringTheta]

/-- A ring `R` is a chain ring if its ideals form a chain under inclusion
(`∀ I J : Ideal R, I ≤ J ∨ J ≤ I`). -/
def IsChainRing (R : Type*) [CommRing R] : Prop :=
  ∀ I J : Ideal R, I ≤ J ∨ J ≤ I

/-- Definitional unfolding of `IsChainRing`. -/
theorem isChainRing_def (R : Type*) [CommRing R] :
    IsChainRing R ↔ ∀ I J : Ideal R, I ≤ J ∨ J ≤ I := Iff.rfl

/-- Principal-ideal chain condition on `RingTheta θ`: every pair of principal ideals is
comparable under inclusion. -/
def HasPrincipalIdealChain (θ : ZMod 4 × ZMod 4) : Prop :=
  ∀ x y : RingTheta θ,
    (Ideal.span {x} ≤ Ideal.span {y} : Prop) ∨ Ideal.span {y} ≤ Ideal.span {x}

private lemma ideal_le_span_iff_exists_mul {R : Type*} [CommRing R] (x y : R) :
    Ideal.span {x} ≤ Ideal.span {y} ↔ ∃ c : R, x = c * y := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by simpa [mul_comm] using hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, by simpa [mul_comm] using hc⟩⟩

/-- In `RingTheta θ`, if every pair of principal ideals is comparable under inclusion,
then every ideal is principal and all ideals are totally ordered (`IsChainRing`). -/
theorem isChainRing_iff_hasPrincipalIdealChain (θ : ZMod 4 × ZMod 4) :
    IsChainRing (RingTheta θ) ↔ HasPrincipalIdealChain θ := by
  constructor
  · intro h x y
    exact h (Ideal.span {x}) (Ideal.span {y})
  · intro h I J
    classical
    have hprinc : ∀ K : Ideal (RingTheta θ), ∃ g : RingTheta θ, K = Ideal.span {g} := by
      intro K
      let S : Finset (RingTheta θ) := Finset.univ.filter fun x ↦ x ∈ K
      have h0 : (0 : RingTheta θ) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, K.zero_mem⟩
      suffices ∀ T : Finset (RingTheta θ), T.Nonempty →
          ∃ g ∈ T, ∀ x ∈ T, Ideal.span {x} ≤ Ideal.span {g} by
        obtain ⟨g, hgS, hgmax⟩ := this S ⟨0, h0⟩
        refine ⟨g, le_antisymm ?_
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hgS).2))⟩
        intro x hx
        exact hgmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) (Ideal.subset_span rfl)
      intro T hT
      induction T using Finset.induction with
      | empty => exact absurd rfl (Finset.Nonempty.ne_empty hT)
      | @insert a T ha ih =>
        by_cases hTe : T = ∅
        · subst hTe
          exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ by
            rw [Finset.mem_singleton.mp hx]⟩
        · obtain ⟨g, hgT, hgmax⟩ := ih (Finset.nonempty_iff_ne_empty.mpr hTe)
          rcases h a g with hag | hga
          · refine ⟨g, Finset.mem_insert_of_mem hgT, fun x hx ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact hag
            · exact hgmax x hxT
          · refine ⟨a, Finset.mem_insert_self a T, fun x hx ↦ ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact le_rfl
            · exact (hgmax x hxT).trans hga
    obtain ⟨a, rfl⟩ := hprinc I
    obtain ⟨b, rfl⟩ := hprinc J
    exact h a b

/-- Family (a) of chain parameters `{1+w, 3+w, 1+3w, 3+3w}`. -/
@[expose] def chainFamilyA : Finset (ZMod 4 × ZMod 4) :=
  {(1, 1), (3, 1), (1, 3), (3, 3)}

/-- Family (b) of chain parameters `{2, 2+2w}`. -/
@[expose] def chainFamilyB : Finset (ZMod 4 × ZMod 4) :=
  {(2, 0), (2, 2)}

/-- Family (c) of chain parameters `{3, 1+2w}`. -/
@[expose] def chainFamilyC : Finset (ZMod 4 × ZMod 4) :=
  {(3, 0), (1, 2)}

/-- The 8 parameter pairs producing principal local chain rings `RingTheta θ`. -/
@[expose] def chainRingParams : Finset (ZMod 4 × ZMod 4) :=
  chainFamilyA ∪ chainFamilyB ∪ chainFamilyC

/-- The 8 parameter pairs `{0, 1, w, 2w, 3w, 2+w, 3+2w, 2+3w}` producing non-chain rings. -/
@[expose] def nonChainRingParams : Finset (ZMod 4 × ZMod 4) :=
  {(0, 0), (1, 0), (0, 1), (0, 2), (0, 3), (2, 1), (3, 2), (2, 3)}

/-- `chainRingParams` has cardinality `8`. -/
@[simp]
theorem card_chainRingParams : chainRingParams.card = 8 := by decide

/-- `nonChainRingParams` has cardinality `8`. -/
@[simp]
theorem card_nonChainRingParams : nonChainRingParams.card = 8 := by decide

/-- `chainRingParams` and `nonChainRingParams` partition `ZMod 4 × ZMod 4`. -/
theorem chainRingParams_disjoint_nonChainRingParams :
    Disjoint chainRingParams nonChainRingParams ∧
      chainRingParams ∪ nonChainRingParams = Finset.univ := by
  decide

/-- Coordinate multiplication on `ZMod 4 × ZMod 4` matching `RingTheta θ`. -/
@[expose] def mulTable (θ : ZMod 4 × ZMod 4) (x y : ZMod 4 × ZMod 4) : ZMod 4 × ZMod 4 :=
  (x.1 * y.1 + θ.1 * x.2 * y.2, x.1 * y.2 + x.2 * y.1 + θ.2 * x.2 * y.2)

private lemma hasPrincipalIdealChain_iff_decidable (θ : ZMod 4 × ZMod 4) :
    HasPrincipalIdealChain θ ↔
      ∀ x y : ZMod 4 × ZMod 4,
        (∃ c : ZMod 4 × ZMod 4, x = mulTable θ c y) ∨
        (∃ c : ZMod 4 × ZMod 4, y = mulTable θ c x) := by
  simp only [HasPrincipalIdealChain, ideal_le_span_iff_exists_mul]
  constructor
  · intro h x y
    rcases h ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ with ⟨c, hc⟩ | ⟨c, hc⟩
    · left; exact ⟨(c.re, c.im), Prod.ext (congrArg QuadraticAlgebra.re hc)
        (congrArg QuadraticAlgebra.im hc)⟩
    · right; exact ⟨(c.re, c.im), Prod.ext (congrArg QuadraticAlgebra.re hc)
        (congrArg QuadraticAlgebra.im hc)⟩
  · intro h x y
    rcases h (x.re, x.im) (y.re, y.im) with ⟨c, hc⟩ | ⟨c, hc⟩
    · left; exact ⟨⟨c.1, c.2⟩, QuadraticAlgebra.ext (congrArg Prod.fst hc)
        (congrArg Prod.snd hc)⟩
    · right; exact ⟨⟨c.1, c.2⟩, QuadraticAlgebra.ext (congrArg Prod.fst hc)
        (congrArg Prod.snd hc)⟩

/-- Among the 16 parameter pairs $\theta$, `RingTheta θ` is a chain ring if and only if
$\theta \in \mathrm{chainRingParams}$ (partitioning into 8 chain and 8 non-chain rings). -/
theorem isChainRing_iff_mem_chainRingParams (θ : ZMod 4 × ZMod 4) :
    IsChainRing (RingTheta θ) ↔ θ ∈ chainRingParams := by
  rw [isChainRing_iff_hasPrincipalIdealChain, hasPrincipalIdealChain_iff_decidable]
  revert θ
  decide

/-- The non-chain parameters fail `IsChainRing`. -/
theorem not_isChainRing_of_mem_nonChainRingParams {θ : ZMod 4 × ZMod 4}
    (hθ : θ ∈ nonChainRingParams) : ¬ IsChainRing (RingTheta θ) := by
  rw [isChainRing_iff_mem_chainRingParams]
  revert θ hθ
  decide

/-- Set of zero divisors of `RingTheta θ`: `{x | ∃ y ≠ 0, x * y = 0}`. -/
def zeroDivisorSet (θ : ZMod 4 × ZMod 4) : Set (RingTheta θ) :=
  {x | ∃ y : RingTheta θ, y ≠ 0 ∧ x * y = 0}

/-- Set of units of `RingTheta θ`: `{x | IsUnit x}`. -/
def unitSet (θ : ZMod 4 × ZMod 4) : Set (RingTheta θ) :=
  {x | IsUnit x}

@[simp, grind =]
theorem mem_zeroDivisorSet_iff {θ : ZMod 4 × ZMod 4} {x : RingTheta θ} :
    x ∈ zeroDivisorSet θ ↔ ∃ y : RingTheta θ, y ≠ 0 ∧ x * y = 0 := Iff.rfl

@[simp, grind =]
theorem mem_unitSet_iff {θ : ZMod 4 × ZMod 4} {x : RingTheta θ} :
    x ∈ unitSet θ ↔ IsUnit x := Iff.rfl

private lemma isUnit_iff_exists_mul_one {θ : ZMod 4 × ZMod 4} (x : RingTheta θ) :
    IsUnit x ↔ ∃ y : ZMod 4 × ZMod 4, mulTable θ (x.re, x.im) y = (1, 0) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨((u⁻¹ : (RingTheta θ)ˣ).val.re, (u⁻¹ : (RingTheta θ)ˣ).val.im), ?_⟩
    have hre : (u.val * (u⁻¹ : (RingTheta θ)ˣ).val).re = 1 :=
      congrArg QuadraticAlgebra.re u.mul_inv
    have him : (u.val * (u⁻¹ : (RingTheta θ)ˣ).val).im = 0 :=
      congrArg QuadraticAlgebra.im u.mul_inv
    exact Prod.ext hre him
  · rintro ⟨y, hy⟩
    refine isUnit_iff_exists_inv.mpr ⟨⟨y.1, y.2⟩, QuadraticAlgebra.ext ?_ ?_⟩
    · simpa [mulTable] using congrArg Prod.fst hy
    · simpa [mulTable] using congrArg Prod.snd hy

private lemma mem_zeroDivisorSet_iff_coord {θ : ZMod 4 × ZMod 4} (x : RingTheta θ) :
    x ∈ zeroDivisorSet θ ↔
      ∃ y : ZMod 4 × ZMod 4, y ≠ (0, 0) ∧ mulTable θ (x.re, x.im) y = (0, 0) := by
  constructor
  · rintro ⟨y, hy0, hxy⟩
    refine ⟨(y.re, y.im), fun h ↦ hy0 (QuadraticAlgebra.ext (congrArg Prod.fst h)
      (congrArg Prod.snd h)), Prod.ext (congrArg QuadraticAlgebra.re hxy)
      (congrArg QuadraticAlgebra.im hxy)⟩
  · rintro ⟨y, hy0, hxy⟩
    refine ⟨⟨y.1, y.2⟩, fun h ↦ hy0 (Prod.ext (congrArg QuadraticAlgebra.re h)
      (congrArg QuadraticAlgebra.im h)), QuadraticAlgebra.ext
      (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)⟩

/-- In every finite ring `RingTheta θ`, every element is either a unit or a zero divisor. -/
theorem unitSet_union_zeroDivisorSet (θ : ZMod 4 × ZMod 4) :
    unitSet θ ∪ zeroDivisorSet θ = Set.univ ∧ Disjoint (unitSet θ) (zeroDivisorSet θ) := by
  refine ⟨Set.eq_univ_iff_forall.mpr fun x ↦ ?_, Set.disjoint_left.mpr fun x hxU hxZ ↦ ?_⟩
  · by_cases hu : IsUnit x
    · exact Or.inl hu
    · right
      rw [mem_zeroDivisorSet_iff_coord]
      rw [isUnit_iff_exists_mul_one] at hu
      have hcoord : ∀ (θ x₀ : ZMod 4 × ZMod 4),
          (¬ ∃ y : ZMod 4 × ZMod 4, mulTable θ x₀ y = (1, 0)) →
          ∃ y : ZMod 4 × ZMod 4, y ≠ (0, 0) ∧ mulTable θ x₀ y = (0, 0) := by
        decide
      exact hcoord θ (x.re, x.im) hu
  · obtain ⟨u, rfl⟩ := hxU
    obtain ⟨y, hy0, hy⟩ := hxZ
    have := congrArg ((u⁻¹ : (RingTheta θ)ˣ).val * ·) hy
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at this
    exact hy0 this

private lemma card_ideal_span_eq {θ : ZMod 4 × ZMod 4} (g : RingTheta θ) (k : ℕ)
    (hk : (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
      ∃ c : ZMod 4 × ZMod 4, p = mulTable θ c (g.re, g.im)).card = k) :
    Nat.card (Ideal.span ({g} : Set (RingTheta θ))) = k := by
  let S : Finset (ZMod 4 × ZMod 4) := Finset.univ.filter fun p ↦
    ∃ c : ZMod 4 × ZMod 4, p = mulTable θ c (g.re, g.im)
  have heq : Ideal.span ({g} : Set (RingTheta θ)) ≃ S :=
    { toFun := fun x ↦ ⟨(x.1.re, x.1.im), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp x.2
        have hmul : x.1 = c * g := hc.trans (mul_comm g c)
        exact ⟨(c.re, c.im), Prod.ext (congrArg QuadraticAlgebra.re hmul)
          (congrArg QuadraticAlgebra.im hmul)⟩⟩⟩
      invFun := fun p ↦ ⟨⟨p.1.1, p.1.2⟩, Ideal.mem_span_singleton.mpr (by
        obtain ⟨c, hc⟩ := (Finset.mem_filter.mp p.2).2
        refine ⟨⟨c.1, c.2⟩, (QuadraticAlgebra.ext ?_ ?_).trans (mul_comm ⟨c.1, c.2⟩ g)⟩
        · simpa [mulTable] using congrArg Prod.fst hc
        · simpa [mulTable] using congrArg Prod.snd hc)⟩
      left_inv := fun x ↦ Subtype.ext (QuadraticAlgebra.ext rfl rfl)
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl rfl) }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact hk

private lemma ideal_span_eq_iff_coord {θ : ZMod 4 × ZMod 4} (a b : RingTheta θ) :
    Ideal.span ({a} : Set (RingTheta θ)) = Ideal.span ({b} : Set (RingTheta θ)) ↔
      (∃ c : ZMod 4 × ZMod 4, (a.re, a.im) = mulTable θ c (b.re, b.im)) ∧
      (∃ c : ZMod 4 × ZMod 4, (b.re, b.im) = mulTable θ c (a.re, a.im)) := by
  rw [le_antisymm_iff, ideal_le_span_iff_exists_mul, ideal_le_span_iff_exists_mul]
  refine and_congr ?_ ?_ <;> exact
    ⟨fun ⟨c, hc⟩ ↦ ⟨(c.re, c.im), Prod.ext (congrArg QuadraticAlgebra.re hc)
      (congrArg QuadraticAlgebra.im hc)⟩,
     fun ⟨c, hc⟩ ↦ ⟨⟨c.1, c.2⟩, QuadraticAlgebra.ext (congrArg Prod.fst hc)
      (congrArg Prod.snd hc)⟩⟩

private lemma ideal_span_lt_iff_coord {θ : ZMod 4 × ZMod 4} (a b : RingTheta θ) :
    Ideal.span ({a} : Set (RingTheta θ)) < Ideal.span ({b} : Set (RingTheta θ)) ↔
      (∃ c : ZMod 4 × ZMod 4, (a.re, a.im) = mulTable θ c (b.re, b.im)) ∧
      ¬ (∃ c : ZMod 4 × ZMod 4, (b.re, b.im) = mulTable θ c (a.re, a.im)) := by
  rw [lt_iff_le_not_ge, ideal_le_span_iff_exists_mul, ideal_le_span_iff_exists_mul]
  refine and_congr ?_ (not_congr ?_) <;> exact
    ⟨fun ⟨c, hc⟩ ↦ ⟨(c.re, c.im), Prod.ext (congrArg QuadraticAlgebra.re hc)
      (congrArg QuadraticAlgebra.im hc)⟩,
     fun ⟨c, hc⟩ ↦ ⟨⟨c.1, c.2⟩, QuadraticAlgebra.ext (congrArg Prod.fst hc)
      (congrArg Prod.snd hc)⟩⟩

private lemma natCard_unitSet_of_chain {θ : ZMod 4 × ZMod 4} {k : ℕ}
    (hzd : (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
      ∃ y : ZMod 4 × ZMod 4, y ≠ (0, 0) ∧ mulTable θ p y = (0, 0)).card = k) :
    Nat.card (unitSet θ) = 16 - k := by
  classical
  let P : ZMod 4 × ZMod 4 → Prop := fun p ↦
    ∃ y : ZMod 4 × ZMod 4, y ≠ (0, 0) ∧ mulTable θ p y = (0, 0)
  let eU : unitSet θ ≃ (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦ ¬ P p) :=
    { toFun := fun x ↦ ⟨(x.1.re, x.1.im), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        intro hy
        have hxzd : x.1 ∈ zeroDivisorSet θ := (mem_zeroDivisorSet_iff_coord x.1).mpr hy
        exact Set.disjoint_left.mp (unitSet_union_zeroDivisorSet θ).2 x.2 hxzd⟩⟩
      invFun := fun p ↦ ⟨⟨p.1.1, p.1.2⟩, by
        have hnotzd : (⟨p.1.1, p.1.2⟩ : RingTheta θ) ∉ zeroDivisorSet θ := by
          intro hzd'
          exact (Finset.mem_filter.mp p.2).2 ((mem_zeroDivisorSet_iff_coord _).mp hzd')
        exact ((unitSet_union_zeroDivisorSet θ).1.ge (Set.mem_univ _)).resolve_right hnotzd⟩
      left_inv := fun _ ↦ Subtype.ext (QuadraticAlgebra.ext rfl rfl)
      right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl) }
  have hdisj : Disjoint (Finset.univ.filter P) (Finset.univ.filter fun p ↦ ¬ P p) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp
  have hunion : (Finset.univ.filter P) ∪ (Finset.univ.filter fun p ↦ ¬ P p) = Finset.univ := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (em (P p))
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, hzd] at hsum
  have huniv : (Finset.univ : Finset (ZMod 4 × ZMod 4)).card = 16 := by decide
  rw [Nat.card_congr eU, Nat.card_eq_fintype_card, Fintype.card_coe]
  omega

private lemma ideal_eq_span_of_mem_chain {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainRingParams)
    (I : Ideal (RingTheta θ)) : ∃ g : RingTheta θ, I = Ideal.span {g} := by
  classical
  have h := (isChainRing_iff_mem_chainRingParams θ).mpr hθ
  let S : Finset (RingTheta θ) := Finset.univ.filter fun x ↦ x ∈ I
  have h0 : (0 : RingTheta θ) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.zero_mem⟩
  suffices ∀ T : Finset (RingTheta θ), T.Nonempty →
      ∃ g ∈ T, ∀ x ∈ T, Ideal.span {x} ≤ Ideal.span {g} by
    obtain ⟨g, hgS, hgmax⟩ := this S ⟨0, h0⟩
    refine ⟨g, le_antisymm ?_
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hgS).2))⟩
    intro x hx
    exact hgmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩) (Ideal.subset_span rfl)
  intro T hT
  induction T using Finset.induction with
  | empty => exact absurd rfl (Finset.Nonempty.ne_empty hT)
  | @insert a T _ ih =>
    by_cases hTe : T = ∅
    · subst hTe
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦ by rw [Finset.mem_singleton.mp hx]⟩
    · obtain ⟨g, hgT, hgmax⟩ := ih (Finset.nonempty_iff_ne_empty.mpr hTe)
      rcases h (Ideal.span {a}) (Ideal.span {g}) with hag | hga
      · exact ⟨g, Finset.mem_insert_of_mem hgT, fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact hag
          · exact hgmax x hxT⟩
      · exact ⟨a, Finset.mem_insert_self a T, fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hxT
          · exact le_rfl
          · exact (hgmax x hxT).trans hga⟩

private lemma natCard_ideal_eq_image_span {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainRingParams) :
    Nat.card (Ideal (RingTheta θ)) =
      (Finset.univ.image fun p : ZMod 4 × ZMod 4 ↦
        Finset.univ.filter fun q : ZMod 4 × ZMod 4 ↦
          ∃ c : ZMod 4 × ZMod 4, q = mulTable θ c p).card := by
  classical
  let spanSet : ZMod 4 × ZMod 4 → Finset (ZMod 4 × ZMod 4) := fun p ↦
    Finset.univ.filter fun q : ZMod 4 × ZMod 4 ↦ ∃ c : ZMod 4 × ZMod 4, q = mulTable θ c p
  have hmem : ∀ I : Ideal (RingTheta θ),
      (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦ (⟨p.1, p.2⟩ : RingTheta θ) ∈ I) ∈
        Finset.univ.image spanSet := by
    intro I
    obtain ⟨g, rfl⟩ := ideal_eq_span_of_mem_chain hθ I
    refine Finset.mem_image.mpr ⟨(g.re, g.im), Finset.mem_univ _, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, spanSet, Ideal.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨⟨c.1, c.2⟩, (QuadraticAlgebra.ext (congrArg Prod.fst hc)
        (congrArg Prod.snd hc)).trans (mul_comm ⟨c.1, c.2⟩ g)⟩,
      fun ⟨c, hc⟩ ↦ ⟨(c.re, c.im), Prod.ext
        (congrArg QuadraticAlgebra.re (hc.trans (mul_comm g c)))
        (congrArg QuadraticAlgebra.im (hc.trans (mul_comm g c)))⟩⟩
  let e : Ideal (RingTheta θ) ≃ Finset.univ.image spanSet :=
    { toFun := fun I ↦ ⟨Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
          (⟨p.1, p.2⟩ : RingTheta θ) ∈ I, hmem I⟩
      invFun := fun S ↦ Ideal.span
        {x : RingTheta θ | (x.re, x.im) ∈ S.1}
      left_inv := fun I ↦ by
        obtain ⟨g, rfl⟩ := ideal_eq_span_of_mem_chain hθ I
        apply le_antisymm
        · rw [Ideal.span_le]
          intro x hx
          change (x.re, x.im) ∈ Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
            (⟨p.1, p.2⟩ : RingTheta θ) ∈ Ideal.span ({g} : Set (RingTheta θ)) at hx
          exact (Finset.mem_filter.mp hx).2
        · rw [Ideal.span_le, Set.singleton_subset_iff]
          refine Ideal.subset_span ?_
          change (g.re, g.im) ∈ Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
            (⟨p.1, p.2⟩ : RingTheta θ) ∈ Ideal.span ({g} : Set (RingTheta θ))
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ideal.subset_span rfl⟩
      right_inv := fun S ↦ Subtype.ext <| by
        obtain ⟨p, _, hpS⟩ := Finset.mem_image.mp S.2
        have hspan : Ideal.span {x : RingTheta θ | (x.re, x.im) ∈ S.1} =
            Ideal.span ({(⟨p.1, p.2⟩ : RingTheta θ)} : Set (RingTheta θ)) := by
          rw [← hpS]
          apply le_antisymm
          · rw [Ideal.span_le]
            intro x hx
            change (x.re, x.im) ∈ spanSet p at hx
            obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hx).2
            exact Ideal.mem_span_singleton.mpr ⟨(⟨c.1, c.2⟩ : RingTheta θ),
              (QuadraticAlgebra.ext (congrArg Prod.fst hc) (congrArg Prod.snd hc)).trans
                (mul_comm (⟨c.1, c.2⟩ : RingTheta θ) (⟨p.1, p.2⟩ : RingTheta θ))⟩
          · rw [Ideal.span_le, Set.singleton_subset_iff]
            refine Ideal.subset_span ?_
            change p ∈ spanSet p
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(1, 0), by
              ext <;> simp [mulTable]⟩⟩
        ext q
        dsimp only
        rw [Finset.mem_filter, hspan, Ideal.mem_span_singleton, ← hpS]
        dsimp only [spanSet]
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and]
        exact ⟨fun ⟨c, hc⟩ ↦ ⟨(c.re, c.im), Prod.ext
            (congrArg QuadraticAlgebra.re (hc.trans (mul_comm (⟨p.1, p.2⟩ : RingTheta θ) c)))
            (congrArg QuadraticAlgebra.im (hc.trans (mul_comm (⟨p.1, p.2⟩ : RingTheta θ) c)))⟩,
          fun ⟨c, hc⟩ ↦ ⟨(⟨c.1, c.2⟩ : RingTheta θ),
            (QuadraticAlgebra.ext (congrArg Prod.fst hc) (congrArg Prod.snd hc)).trans
              (mul_comm (⟨c.1, c.2⟩ : RingTheta θ) (⟨p.1, p.2⟩ : RingTheta θ))⟩⟩ }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- For $\theta \in \{1+w, 3+w, 1+3w, 3+3w\}$, the zero divisors are `{a + bw : a, b ∈ 2ℤ₄}`. -/
theorem zeroDivisorSet_chainFamilyA {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA)
    (x : RingTheta θ) :
    x ∈ zeroDivisorSet θ ↔ (x.re = 0 ∨ x.re = 2) ∧ (x.im = 0 ∨ x.im = 2) := by
  rw [mem_zeroDivisorSet_iff_coord]
  have hdec : ∀ θ ∈ chainFamilyA, ∀ p : ZMod 4 × ZMod 4,
      (∃ y : ZMod 4 × ZMod 4, y ≠ (0, 0) ∧ mulTable θ p y = (0, 0)) ↔
        (p.1 = 0 ∨ p.1 = 2) ∧ (p.2 = 0 ∨ p.2 = 2) := by decide
  exact hdec θ hθ (x.re, x.im)

/-- For $\theta \in \{1+w, 3+w, 1+3w, 3+3w\}$, the units are elements where `a + b` is odd or
both `a, b` are odd with `a + b` even, and there are 12 units. -/
theorem unitSet_chainFamilyA {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA) (x : RingTheta θ) :
    (x ∈ unitSet θ ↔ (x.re + x.im = 1 ∨ x.re + x.im = 3) ∨
      ((x.re = 1 ∨ x.re = 3) ∧ (x.im = 1 ∨ x.im = 3) ∧
        (x.re + x.im = 0 ∨ x.re + x.im = 2))) ∧
    Nat.card (unitSet θ) = 12 := by
  refine ⟨?_, natCard_unitSet_of_chain ((by decide : ∀ θ ∈ chainFamilyA,
      (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
        ∃ y : ZMod 4 × ZMod 4, y ≠ (0, 0) ∧ mulTable θ p y = (0, 0)).card = 4) θ hθ)⟩
  rw [mem_unitSet_iff, isUnit_iff_exists_mul_one]
  exact (by decide : ∀ θ ∈ chainFamilyA, ∀ p : ZMod 4 × ZMod 4,
    (∃ y : ZMod 4 × ZMod 4, mulTable θ p y = (1, 0)) ↔
      (p.1 + p.2 = 1 ∨ p.1 + p.2 = 3) ∨
        ((p.1 = 1 ∨ p.1 = 3) ∧ (p.2 = 1 ∨ p.2 = 3) ∧ (p.1 + p.2 = 0 ∨ p.1 + p.2 = 2)))
    θ hθ (x.re, x.im)

/-- Ideal chain for $\theta \in \mathrm{chainFamilyA}$:
$\langle 0 \rangle \subset \langle 2 \rangle = \langle 2w \rangle = \langle 2+2w \rangle
\subset \mathcal{R}_\theta$, with zero-divisor ideal of cardinality 4. -/
theorem idealChain_chainFamilyA {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA) :
    Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ)) =
      Ideal.span ({2 * wElem θ} : Set (RingTheta θ)) ∧
    Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ)) =
      Ideal.span ({2 + 2 * wElem θ} : Set (RingTheta θ)) ∧
    (Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ)) : Set (RingTheta θ)) =
      zeroDivisorSet θ ∧
    Nat.card (Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ))) = 4 := by
  have h2coord : ((2 : RingTheta θ).re, (2 : RingTheta θ).im) = (2, 0) := by
    simp
  have h2wcoord : ((2 * wElem θ).re, (2 * wElem θ).im) = (0, 2) := by
    simp [wElem_def]
  have h22wcoord : ((2 + 2 * wElem θ).re, (2 + 2 * wElem θ).im) = (2, 2) := by
    simp [wElem_def]
  have heq12 : Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ)) =
      Ideal.span ({2 * wElem θ} : Set (RingTheta θ)) := by
    rw [ideal_span_eq_iff_coord, h2coord, h2wcoord]
    have hd : ∀ θ ∈ chainFamilyA,
        (∃ c : ZMod 4 × ZMod 4, (2, 0) = mulTable θ c (0, 2)) ∧
        (∃ c : ZMod 4 × ZMod 4, (0, 2) = mulTable θ c (2, 0)) := by decide
    exact hd θ hθ
  have heq13 : Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ)) =
      Ideal.span ({2 + 2 * wElem θ} : Set (RingTheta θ)) := by
    rw [ideal_span_eq_iff_coord, h2coord, h22wcoord]
    have hd : ∀ θ ∈ chainFamilyA,
        (∃ c : ZMod 4 × ZMod 4, (2, 0) = mulTable θ c (2, 2)) ∧
        (∃ c : ZMod 4 × ZMod 4, (2, 2) = mulTable θ c (2, 0)) := by decide
    exact hd θ hθ
  have hzd : (Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ)) : Set (RingTheta θ)) =
      zeroDivisorSet θ := by
    ext x
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, zeroDivisorSet_chainFamilyA hθ]
    have hd : ∀ θ ∈ chainFamilyA, ∀ p : ZMod 4 × ZMod 4,
        (∃ c : ZMod 4 × ZMod 4, p = mulTable θ (2, 0) c) ↔
          (p.1 = 0 ∨ p.1 = 2) ∧ (p.2 = 0 ∨ p.2 = 2) := by decide
    constructor
    · rintro ⟨c, rfl⟩
      have hc : (((2 : RingTheta θ) * c).re, ((2 : RingTheta θ) * c).im) =
          mulTable θ (2, 0) (c.re, c.im) := by simp [mulTable]
      exact (hd θ hθ (((2 : RingTheta θ) * c).re, ((2 : RingTheta θ) * c).im)).mp
        ⟨(c.re, c.im), hc⟩
    · intro hp
      obtain ⟨c, hc⟩ := (hd θ hθ (x.re, x.im)).mpr hp
      refine ⟨⟨c.1, c.2⟩, QuadraticAlgebra.ext ?_ ?_⟩
      · simpa [mulTable] using congrArg Prod.fst hc
      · simpa [mulTable] using congrArg Prod.snd hc
  have hcard : Nat.card (Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ))) = 4 := by
    refine card_ideal_span_eq 2 4 ?_
    rw [h2coord]
    have hd : ∀ θ ∈ chainFamilyA, (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
        ∃ c : ZMod 4 × ZMod 4, p = mulTable θ c (2, 0)).card = 4 := by decide
    exact hd θ hθ
  exact ⟨heq12, heq13, hzd, hcard⟩

/-- For $\theta \in \{1+w, 3+w, 1+3w, 3+3w\}$, `RingTheta θ` has exactly 3 distinct ideals. -/
theorem natCard_ideal_chainFamilyA {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA) :
    Nat.card (Ideal (RingTheta θ)) = 3 := by
  rw [natCard_ideal_eq_image_span (by
    rw [chainRingParams]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hθ))]
  exact (by decide : ∀ θ ∈ chainFamilyA,
    (Finset.univ.image fun p : ZMod 4 × ZMod 4 ↦
      Finset.univ.filter fun q : ZMod 4 × ZMod 4 ↦
        ∃ c : ZMod 4 × ZMod 4, q = mulTable θ c p).card = 3) θ hθ

/-- For $\theta \in \{2, 2+2w\}$, the zero divisors are `{a + bw : a ∈ 2ℤ₄}`. -/
theorem zeroDivisorSet_chainFamilyB {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB)
    (x : RingTheta θ) :
    x ∈ zeroDivisorSet θ ↔ x.re = 0 ∨ x.re = 2 := by
  rw [mem_zeroDivisorSet_iff_coord]
  have hdec : ∀ θ ∈ chainFamilyB, ∀ p : ZMod 4 × ZMod 4,
      (∃ y : ZMod 4 × ZMod 4, y ≠ (0, 0) ∧ mulTable θ p y = (0, 0)) ↔
        p.1 = 0 ∨ p.1 = 2 := by decide
  exact hdec θ hθ (x.re, x.im)

/-- For $\theta \in \{2, 2+2w\}$, the units are `{a + bw : a ∈ 2ℤ₄ + 1}`, of cardinality 8. -/
theorem unitSet_chainFamilyB {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB) (x : RingTheta θ) :
    (x ∈ unitSet θ ↔ x.re = 1 ∨ x.re = 3) ∧ Nat.card (unitSet θ) = 8 := by
  refine ⟨?_, natCard_unitSet_of_chain ((by decide : ∀ θ ∈ chainFamilyB,
      (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
        ∃ y : ZMod 4 × ZMod 4, y ≠ (0, 0) ∧ mulTable θ p y = (0, 0)).card = 8) θ hθ)⟩
  rw [mem_unitSet_iff, isUnit_iff_exists_mul_one]
  exact (by decide : ∀ θ ∈ chainFamilyB, ∀ p : ZMod 4 × ZMod 4,
    (∃ y : ZMod 4 × ZMod 4, mulTable θ p y = (1, 0)) ↔ p.1 = 1 ∨ p.1 = 3) θ hθ (x.re, x.im)

/-- Ideal chain for $\theta \in \{2, 2+2w\}$:
$\langle 0 \rangle \subset \langle 2w \rangle \subset \langle 2 \rangle = \langle 2+2w \rangle
\subset \langle w \rangle = \langle 3w \rangle = \langle 2+w \rangle = \langle 2+3w \rangle
\subset \mathcal{R}_\theta$, of sizes `1, 2, 4, 8, 16`. -/
theorem idealChain_chainFamilyB {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB) :
    Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ)) =
      Ideal.span ({2 + 2 * wElem θ} : Set (RingTheta θ)) ∧
    Ideal.span ({wElem θ} : Set (RingTheta θ)) =
      Ideal.span ({3 * wElem θ} : Set (RingTheta θ)) ∧
    Ideal.span ({wElem θ} : Set (RingTheta θ)) =
      Ideal.span ({2 + wElem θ} : Set (RingTheta θ)) ∧
    Ideal.span ({wElem θ} : Set (RingTheta θ)) =
      Ideal.span ({2 + 3 * wElem θ} : Set (RingTheta θ)) ∧
    Ideal.span ({2 * wElem θ} : Set (RingTheta θ)) <
      Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ)) ∧
    Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ)) <
      Ideal.span ({wElem θ} : Set (RingTheta θ)) ∧
    Nat.card (Ideal.span ({2 * wElem θ} : Set (RingTheta θ))) = 2 ∧
    Nat.card (Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ))) = 4 ∧
    Nat.card (Ideal.span ({wElem θ} : Set (RingTheta θ))) = 8 := by
  have c2 : ((2 : RingTheta θ).re, (2 : RingTheta θ).im) = (2, 0) := by simp
  have c22w : ((2 + 2 * wElem θ).re, (2 + 2 * wElem θ).im) = (2, 2) := by simp [wElem_def]
  have cw : ((wElem θ).re, (wElem θ).im) = (0, 1) := by simp [wElem_def]
  have c3w : ((3 * wElem θ).re, (3 * wElem θ).im) = (0, 3) := by simp [wElem_def]
  have c2w1 : ((2 + wElem θ).re, (2 + wElem θ).im) = (2, 1) := by simp [wElem_def]
  have c2w3 : ((2 + 3 * wElem θ).re, (2 + 3 * wElem θ).im) = (2, 3) := by simp [wElem_def]
  have c2w : ((2 * wElem θ).re, (2 * wElem θ).im) = (0, 2) := by simp [wElem_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ideal_span_eq_iff_coord, c2, c22w]
    exact (by decide : ∀ θ ∈ chainFamilyB,
      (∃ c, (2, 0) = mulTable θ c (2, 2)) ∧ (∃ c, (2, 2) = mulTable θ c (2, 0))) θ hθ
  · rw [ideal_span_eq_iff_coord, cw, c3w]
    exact (by decide : ∀ θ ∈ chainFamilyB,
      (∃ c, (0, 1) = mulTable θ c (0, 3)) ∧ (∃ c, (0, 3) = mulTable θ c (0, 1))) θ hθ
  · rw [ideal_span_eq_iff_coord, cw, c2w1]
    exact (by decide : ∀ θ ∈ chainFamilyB,
      (∃ c, (0, 1) = mulTable θ c (2, 1)) ∧ (∃ c, (2, 1) = mulTable θ c (0, 1))) θ hθ
  · rw [ideal_span_eq_iff_coord, cw, c2w3]
    exact (by decide : ∀ θ ∈ chainFamilyB,
      (∃ c, (0, 1) = mulTable θ c (2, 3)) ∧ (∃ c, (2, 3) = mulTable θ c (0, 1))) θ hθ
  · rw [ideal_span_lt_iff_coord, c2w, c2]
    exact (by decide : ∀ θ ∈ chainFamilyB,
      (∃ c, (0, 2) = mulTable θ c (2, 0)) ∧ ¬ ∃ c, (2, 0) = mulTable θ c (0, 2)) θ hθ
  · rw [ideal_span_lt_iff_coord, c2, cw]
    exact (by decide : ∀ θ ∈ chainFamilyB,
      (∃ c, (2, 0) = mulTable θ c (0, 1)) ∧ ¬ ∃ c, (0, 1) = mulTable θ c (2, 0)) θ hθ
  · refine card_ideal_span_eq (2 * wElem θ) 2 ?_
    rw [c2w]
    exact (by decide : ∀ θ ∈ chainFamilyB, (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
      ∃ c, p = mulTable θ c (0, 2)).card = 2) θ hθ
  · refine card_ideal_span_eq 2 4 ?_
    rw [c2]
    exact (by decide : ∀ θ ∈ chainFamilyB, (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
      ∃ c, p = mulTable θ c (2, 0)).card = 4) θ hθ
  · refine card_ideal_span_eq (wElem θ) 8 ?_
    rw [cw]
    exact (by decide : ∀ θ ∈ chainFamilyB, (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
      ∃ c, p = mulTable θ c (0, 1)).card = 8) θ hθ

/-- For $\theta \in \{2, 2+2w\}$, `RingTheta θ` has exactly 5 distinct ideals. -/
theorem natCard_ideal_chainFamilyB {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB) :
    Nat.card (Ideal (RingTheta θ)) = 5 := by
  rw [natCard_ideal_eq_image_span (by
    rw [chainRingParams]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hθ))]
  exact (by decide : ∀ θ ∈ chainFamilyB,
    (Finset.univ.image fun p : ZMod 4 × ZMod 4 ↦
      Finset.univ.filter fun q : ZMod 4 × ZMod 4 ↦
        ∃ c : ZMod 4 × ZMod 4, q = mulTable θ c p).card = 5) θ hθ

/-- For $\theta \in \{3, 1+2w\}$, the zero divisors are `{a + bw : a - b ∈ 2ℤ₄}`. -/
theorem zeroDivisorSet_chainFamilyC {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyC)
    (x : RingTheta θ) :
    x ∈ zeroDivisorSet θ ↔ x.re - x.im = 0 ∨ x.re - x.im = 2 := by
  rw [mem_zeroDivisorSet_iff_coord]
  have hdec : ∀ θ ∈ chainFamilyC, ∀ p : ZMod 4 × ZMod 4,
      (∃ y : ZMod 4 × ZMod 4, y ≠ (0, 0) ∧ mulTable θ p y = (0, 0)) ↔
        p.1 - p.2 = 0 ∨ p.1 - p.2 = 2 := by decide
  exact hdec θ hθ (x.re, x.im)

/-- For $\theta \in \{3, 1+2w\}$, the units are `{a + bw : a - b ∈ 2ℤ₄ + 1}`, of cardinality 8. -/
theorem unitSet_chainFamilyC {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyC) (x : RingTheta θ) :
    (x ∈ unitSet θ ↔ x.re - x.im = 1 ∨ x.re - x.im = 3) ∧ Nat.card (unitSet θ) = 8 := by
  refine ⟨?_, natCard_unitSet_of_chain ((by decide : ∀ θ ∈ chainFamilyC,
      (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
        ∃ y : ZMod 4 × ZMod 4, y ≠ (0, 0) ∧ mulTable θ p y = (0, 0)).card = 8) θ hθ)⟩
  rw [mem_unitSet_iff, isUnit_iff_exists_mul_one]
  exact (by decide : ∀ θ ∈ chainFamilyC, ∀ p : ZMod 4 × ZMod 4,
    (∃ y : ZMod 4 × ZMod 4, mulTable θ p y = (1, 0)) ↔ p.1 - p.2 = 1 ∨ p.1 - p.2 = 3)
    θ hθ (x.re, x.im)

/-- Ideal chain for $\theta \in \{3, 1+2w\}$:
$\langle 0 \rangle \subset \langle 2+2w \rangle \subset \langle 2 \rangle = \langle 2w \rangle
\subset \langle 1+w \rangle = \langle 3+w \rangle = \langle 1+3w \rangle = \langle 3+3w \rangle
\subset \mathcal{R}_\theta$, of sizes `1, 2, 4, 8, 16`. -/
theorem idealChain_chainFamilyC {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyC) :
    Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ)) =
      Ideal.span ({2 * wElem θ} : Set (RingTheta θ)) ∧
    Ideal.span ({1 + wElem θ} : Set (RingTheta θ)) =
      Ideal.span ({3 + wElem θ} : Set (RingTheta θ)) ∧
    Ideal.span ({1 + wElem θ} : Set (RingTheta θ)) =
      Ideal.span ({1 + 3 * wElem θ} : Set (RingTheta θ)) ∧
    Ideal.span ({1 + wElem θ} : Set (RingTheta θ)) =
      Ideal.span ({3 + 3 * wElem θ} : Set (RingTheta θ)) ∧
    Ideal.span ({2 + 2 * wElem θ} : Set (RingTheta θ)) <
      Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ)) ∧
    Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ)) <
      Ideal.span ({1 + wElem θ} : Set (RingTheta θ)) ∧
    Nat.card (Ideal.span ({2 + 2 * wElem θ} : Set (RingTheta θ))) = 2 ∧
    Nat.card (Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ))) = 4 ∧
    Nat.card (Ideal.span ({1 + wElem θ} : Set (RingTheta θ))) = 8 := by
  have c2 : ((2 : RingTheta θ).re, (2 : RingTheta θ).im) = (2, 0) := by simp
  have c2w : ((2 * wElem θ).re, (2 * wElem θ).im) = (0, 2) := by simp [wElem_def]
  have c22w : ((2 + 2 * wElem θ).re, (2 + 2 * wElem θ).im) = (2, 2) := by simp [wElem_def]
  have c1w : ((1 + wElem θ).re, (1 + wElem θ).im) = (1, 1) := by simp [wElem_def]
  have c3w : ((3 + wElem θ).re, (3 + wElem θ).im) = (3, 1) := by simp [wElem_def]
  have c13w : ((1 + 3 * wElem θ).re, (1 + 3 * wElem θ).im) = (1, 3) := by simp [wElem_def]
  have c33w : ((3 + 3 * wElem θ).re, (3 + 3 * wElem θ).im) = (3, 3) := by simp [wElem_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ideal_span_eq_iff_coord, c2, c2w]
    exact (by decide : ∀ θ ∈ chainFamilyC,
      (∃ c, (2, 0) = mulTable θ c (0, 2)) ∧ (∃ c, (0, 2) = mulTable θ c (2, 0))) θ hθ
  · rw [ideal_span_eq_iff_coord, c1w, c3w]
    exact (by decide : ∀ θ ∈ chainFamilyC,
      (∃ c, (1, 1) = mulTable θ c (3, 1)) ∧ (∃ c, (3, 1) = mulTable θ c (1, 1))) θ hθ
  · rw [ideal_span_eq_iff_coord, c1w, c13w]
    exact (by decide : ∀ θ ∈ chainFamilyC,
      (∃ c, (1, 1) = mulTable θ c (1, 3)) ∧ (∃ c, (1, 3) = mulTable θ c (1, 1))) θ hθ
  · rw [ideal_span_eq_iff_coord, c1w, c33w]
    exact (by decide : ∀ θ ∈ chainFamilyC,
      (∃ c, (1, 1) = mulTable θ c (3, 3)) ∧ (∃ c, (3, 3) = mulTable θ c (1, 1))) θ hθ
  · rw [ideal_span_lt_iff_coord, c22w, c2]
    exact (by decide : ∀ θ ∈ chainFamilyC,
      (∃ c, (2, 2) = mulTable θ c (2, 0)) ∧ ¬ ∃ c, (2, 0) = mulTable θ c (2, 2)) θ hθ
  · rw [ideal_span_lt_iff_coord, c2, c1w]
    exact (by decide : ∀ θ ∈ chainFamilyC,
      (∃ c, (2, 0) = mulTable θ c (1, 1)) ∧ ¬ ∃ c, (1, 1) = mulTable θ c (2, 0)) θ hθ
  · refine card_ideal_span_eq (2 + 2 * wElem θ) 2 ?_
    rw [c22w]
    exact (by decide : ∀ θ ∈ chainFamilyC, (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
      ∃ c, p = mulTable θ c (2, 2)).card = 2) θ hθ
  · refine card_ideal_span_eq 2 4 ?_
    rw [c2]
    exact (by decide : ∀ θ ∈ chainFamilyC, (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
      ∃ c, p = mulTable θ c (2, 0)).card = 4) θ hθ
  · refine card_ideal_span_eq (1 + wElem θ) 8 ?_
    rw [c1w]
    exact (by decide : ∀ θ ∈ chainFamilyC, (Finset.univ.filter fun p : ZMod 4 × ZMod 4 ↦
      ∃ c, p = mulTable θ c (1, 1)).card = 8) θ hθ

/-- For $\theta \in \{3, 1+2w\}$, `RingTheta θ` has exactly 5 distinct ideals. -/
theorem natCard_ideal_chainFamilyC {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyC) :
    Nat.card (Ideal (RingTheta θ)) = 5 := by
  rw [natCard_ideal_eq_image_span (by
    rw [chainRingParams]; exact Finset.mem_union_right _ hθ)]
  exact (by decide : ∀ θ ∈ chainFamilyC,
    (Finset.univ.image fun p : ZMod 4 × ZMod 4 ↦
      Finset.univ.filter fun q : ZMod 4 × ZMod 4 ↦
        ∃ c : ZMod 4 × ZMod 4, q = mulTable θ c p).card = 5) θ hθ

/-! ### Row-Generated Linear Codes over Commutative Rings -/

/-- The `R`-linear code generated by the rows of a matrix `G` over a commutative semiring `R`. -/
@[expose] def rowSpanCode {R ρ ι : Type*} [CommSemiring R] [Fintype ρ] (G : Matrix ρ ι R) :
    LinearCode R ι :=
  LinearMap.range G.vecMulLinear

/-- Definitional unfolding of `rowSpanCode`. -/
theorem rowSpanCode_def {R ρ ι : Type*} [CommSemiring R] [Fintype ρ] (G : Matrix ρ ι R) :
    rowSpanCode G = LinearMap.range G.vecMulLinear := rfl

@[simp, grind =]
theorem mem_rowSpanCode_iff {R ρ ι : Type*} [CommSemiring R] [Fintype ρ]
    {G : Matrix ρ ι R} {x : ι → R} :
    x ∈ rowSpanCode G ↔ ∃ a : ρ → R, a ᵥ* G = x := by
  simp [rowSpanCode_def, LinearMap.mem_range]

theorem row_mem_rowSpanCode {R ρ ι : Type*} [CommSemiring R] [Fintype ρ]
    (G : Matrix ρ ι R) (r : ρ) : G.row r ∈ rowSpanCode G := by
  classical
  rw [mem_rowSpanCode_iff]
  exact ⟨Pi.single r 1, by ext c; simp [Matrix.vecMul_apply, dotProduct, Pi.single_apply]⟩

theorem rowSpanCode_eq_span_rows {R ρ ι : Type*} [CommSemiring R] [Fintype ρ]
    (G : Matrix ρ ι R) :
    rowSpanCode G = Submodule.span R (Set.range G.row) := by
  apply le_antisymm
  · rintro x hx
    obtain ⟨a, rfl⟩ := mem_rowSpanCode_iff.mp hx
    have hsum : a ᵥ* G = ∑ r : ρ, a r • G.row r := by
      ext c; simp [Matrix.vecMul_apply, dotProduct, Finset.sum_apply, Matrix.row_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · rw [Submodule.span_le]
    rintro x ⟨r, rfl⟩
    exact row_mem_rowSpanCode G r

/-! ### Standard-Form Generator Matrices and Codeword Counts -/

/-- Block-matrix constructor for standard-form generator matrices of type `{k₀, k₁}` over
`RingTheta θ` ($\theta \in \mathrm{chainFamilyA}$):
`[[I_{k₀}, A₀₁, A₀₂], [0, 2 I_{k₁}, 2 A₁₂]]` on `Fin k₀ ⊕ Fin k₁ ⊕ Fin g₁`. -/
@[expose] def stdGenMatrixA {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) :
    Matrix (Fin k₀ ⊕ Fin k₁) (Fin k₀ ⊕ Fin k₁ ⊕ Fin g₁) (RingTheta θ) :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => (1 : Matrix (Fin k₀) (Fin k₀) (RingTheta θ)) i j
    | Sum.inl i, Sum.inr (Sum.inl j) => A₀₁ i j
    | Sum.inl i, Sum.inr (Sum.inr j) => A₀₂ i j
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr i, Sum.inr (Sum.inl j) =>
        (2 : RingTheta θ) * (1 : Matrix (Fin k₁) (Fin k₁) (RingTheta θ)) i j
    | Sum.inr i, Sum.inr (Sum.inr j) => (2 : RingTheta θ) * A₁₂ i j

/-- Standard-form code of type `{k₀, k₁}` generated by `stdGenMatrixA`. -/
@[expose] def stdCodeA {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) :
    LinearCode (RingTheta θ) (Fin k₀ ⊕ Fin k₁ ⊕ Fin g₁) :=
  rowSpanCode (stdGenMatrixA A₀₁ A₀₂ A₁₂)

theorem stdGenMatrixA_apply_inl_inl {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) (i j : Fin k₀) :
    stdGenMatrixA A₀₁ A₀₂ A₁₂ (Sum.inl i) (Sum.inl j) =
      (1 : Matrix (Fin k₀) (Fin k₀) (RingTheta θ)) i j := rfl

theorem stdGenMatrixA_apply_inl_inr_inl {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) (i : Fin k₀) (j : Fin k₁) :
    stdGenMatrixA A₀₁ A₀₂ A₁₂ (Sum.inl i) (Sum.inr (Sum.inl j)) = A₀₁ i j := rfl

theorem stdGenMatrixA_apply_inl_inr_inr {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) (i : Fin k₀) (j : Fin g₁) :
    stdGenMatrixA A₀₁ A₀₂ A₁₂ (Sum.inl i) (Sum.inr (Sum.inr j)) = A₀₂ i j := rfl

theorem stdGenMatrixA_apply_inr_inl {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) (i : Fin k₁) (j : Fin k₀) :
    stdGenMatrixA A₀₁ A₀₂ A₁₂ (Sum.inr i) (Sum.inl j) = 0 := rfl

theorem stdGenMatrixA_apply_inr_inr_inl {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) (i j : Fin k₁) :
    stdGenMatrixA A₀₁ A₀₂ A₁₂ (Sum.inr i) (Sum.inr (Sum.inl j)) =
      (2 : RingTheta θ) * (1 : Matrix (Fin k₁) (Fin k₁) (RingTheta θ)) i j := rfl

theorem stdGenMatrixA_apply_inr_inr_inr {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) (i : Fin k₁) (j : Fin g₁) :
    stdGenMatrixA A₀₁ A₀₂ A₁₂ (Sum.inr i) (Sum.inr (Sum.inr j)) = (2 : RingTheta θ) * A₁₂ i j :=
  rfl

theorem vecMul_stdGenMatrixA_eq {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ))
    (u₀ : Fin k₀ → RingTheta θ) (u₁ : Fin k₁ → RingTheta θ) :
    Sum.elim u₀ u₁ ᵥ* stdGenMatrixA A₀₁ A₀₂ A₁₂ =
      Sum.elim u₀ (Sum.elim (u₀ ᵥ* A₀₁ + (2 : RingTheta θ) • u₁)
        (u₀ ᵥ* A₀₂ + ((2 : RingTheta θ) • u₁) ᵥ* A₁₂)) := by
  classical
  refine funext fun x ↦ ?_
  rcases x with j | j | l
  · simp [stdGenMatrixA, Matrix.vecMul_apply, dotProduct, Matrix.one_apply]
  · simp [stdGenMatrixA, Matrix.vecMul_apply, dotProduct, Matrix.one_apply, mul_comm]
  · simp only [stdGenMatrixA, Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma vecMul_stdGenMatrixA_full {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ))
    (w : Fin k₀ ⊕ Fin k₁ → RingTheta θ) :
    w ᵥ* stdGenMatrixA A₀₁ A₀₂ A₁₂ =
      Sum.elim (fun i ↦ w (Sum.inl i))
        (Sum.elim ((fun i ↦ w (Sum.inl i)) ᵥ* A₀₁ + (2 : RingTheta θ) • fun i ↦ w (Sum.inr i))
          ((fun i ↦ w (Sum.inl i)) ᵥ* A₀₂ +
            ((2 : RingTheta θ) • fun i ↦ w (Sum.inr i)) ᵥ* A₁₂)) := by
  have hw_eq : Sum.elim (fun i ↦ w (Sum.inl i)) (fun i ↦ w (Sum.inr i)) = w :=
    funext fun r ↦ by rcases r with i | i <;> rfl
  simpa [hw_eq] using
    vecMul_stdGenMatrixA_eq A₀₁ A₀₂ A₁₂ (fun i ↦ w (Sum.inl i)) (fun i ↦ w (Sum.inr i))

/-- A linear code of type `{k₀, k₁}` over `RingTheta θ` has exact cardinality `16 ^ k₀ * 4 ^ k₁`
when $\theta \in \mathrm{chainFamilyA}$. -/
theorem natCard_stdCodeA {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyA) {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) :
    Nat.card (stdCodeA A₀₁ A₀₂ A₁₂) = 16 ^ k₀ * 4 ^ k₁ := by
  classical
  let I2 := Ideal.span ({(2 : RingTheta θ)} : Set (RingTheta θ))
  have hcard2 : Nat.card I2 = 4 := (idealChain_chainFamilyA hθ).2.2.2
  have hmem : ∀ u₀ u₁, Sum.elim u₀ (Sum.elim (u₀ ᵥ* A₀₁ + u₁)
      (u₀ ᵥ* A₀₂ + u₁ ᵥ* A₁₂)) ∈ stdCodeA A₀₁ A₀₂ A₁₂ ↔ ∀ j, u₁ j ∈ I2 := by
    intro u₀ u₁
    rw [stdCodeA, mem_rowSpanCode_iff]
    constructor
    · rintro ⟨w, hw⟩ j
      have hw' := hw.symm.trans (vecMul_stdGenMatrixA_full A₀₁ A₀₂ A₁₂ w)
      have h0 : (fun i ↦ w (Sum.inl i)) = u₀ := funext fun i ↦ by
        simpa using (congrFun hw' (Sum.inl i)).symm
      have hj' := congrFun hw' (Sum.inr (Sum.inl j))
      simp only [Sum.elim_inr, Sum.elim_inl, h0, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj'
      have hu₁ : u₁ j = 2 * w (Sum.inr j) := add_left_cancel hj'
      rw [hu₁]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · intro hu₁
      choose c hc using fun j ↦ Ideal.mem_span_singleton.mp (hu₁ j)
      refine ⟨Sum.elim u₀ c, ?_⟩
      rw [vecMul_stdGenMatrixA_eq]
      have hc' : (2 : RingTheta θ) • c = u₁ := funext fun j ↦ by
        simpa [Pi.smul_apply, smul_eq_mul] using (hc j).symm
      rw [hc']
  let e : stdCodeA A₀₁ A₀₂ A₁₂ ≃ (Fin k₀ → RingTheta θ) × (Fin k₁ → I2) :=
    { toFun := fun x ↦
        (fun i ↦ x.1 (Sum.inl i),
         fun j ↦ ⟨x.1 (Sum.inr (Sum.inl j)) - ((fun i ↦ x.1 (Sum.inl i)) ᵥ* A₀₁) j, by
           obtain ⟨w, hw⟩ := mem_rowSpanCode_iff.mp x.2
           have hw' := hw.symm.trans (vecMul_stdGenMatrixA_full A₀₁ A₀₂ A₁₂ w)
           have h0 : (fun i ↦ x.1 (Sum.inl i)) = fun i ↦ w (Sum.inl i) := funext fun i ↦
             congrFun hw' (Sum.inl i)
           have h1 := congrFun hw' (Sum.inr (Sum.inl j))
           simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
           rw [h0, h1, add_sub_cancel_left]
           exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩)
      invFun := fun ⟨u₀, v₁⟩ ↦
        ⟨Sum.elim u₀ (Sum.elim (u₀ ᵥ* A₀₁ + fun j ↦ (v₁ j).1)
            (u₀ ᵥ* A₀₂ + (fun j ↦ (v₁ j).1) ᵥ* A₁₂)),
         (hmem u₀ (fun j ↦ (v₁ j).1)).mpr fun j ↦ (v₁ j).2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        obtain ⟨w, hw⟩ := mem_rowSpanCode_iff.mp x.2
        have hw' := hw.symm.trans (vecMul_stdGenMatrixA_full A₀₁ A₀₂ A₁₂ w)
        refine funext fun y ↦ ?_
        rcases y with i | j | l
        · rfl
        · simp [add_sub_cancel]
        · have h0 : (fun i ↦ x.1 (Sum.inl i)) = fun i ↦ w (Sum.inl i) := funext fun i ↦
            congrFun hw' (Sum.inl i)
          have h1 : (fun j ↦ x.1 (Sum.inr (Sum.inl j)) -
              ((fun i ↦ x.1 (Sum.inl i)) ᵥ* A₀₁) j) =
              (2 : RingTheta θ) • fun j ↦ w (Sum.inr j) := by
            refine funext fun j ↦ ?_
            have hj := congrFun hw' (Sum.inr (Sum.inl j))
            simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply] at hj
            rw [h0, hj, add_sub_cancel_left]
          have h2 := congrFun hw' (Sum.inr (Sum.inr l))
          simp only [Sum.elim_inr, Pi.add_apply] at h2 ⊢
          rw [h1, h0, h2]
      right_inv := fun ⟨u₀, v₁⟩ ↦ Prod.ext (funext fun i ↦ rfl)
        (funext fun j ↦ Subtype.ext (by simp)) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fun, natCard_ringTheta, hcard2,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]

/-- Generic 4-tier standard-form generator matrix over `RingTheta θ` with tier multipliers
`s₁, s₂, s₃ : RingTheta θ`. -/
@[expose] def stdGenMatrix4 {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ) {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Matrix (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃)
      (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) (RingTheta θ) :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl i, Sum.inl j => (1 : Matrix (Fin k₀) (Fin k₀) (RingTheta θ)) i j
    | Sum.inl i, Sum.inr (Sum.inl j) => A₀₁ i j
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inl j)) => A₀₂ i j
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => A₀₃ i j
    | Sum.inl i, Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => A₀₄ i j
    | Sum.inr (Sum.inl _), Sum.inl _ => 0
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) =>
        s₁ * (1 : Matrix (Fin k₁) (Fin k₁) (RingTheta θ)) i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl j)) => s₁ * A₁₂ i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => s₁ * A₁₃ i j
    | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => s₁ * A₁₄ i j
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j)) =>
        s₂ * (1 : Matrix (Fin k₂) (Fin k₂) (RingTheta θ)) i j
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => s₂ * A₂₃ i j
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => s₂ * A₂₄ i j
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
        s₃ * (1 : Matrix (Fin k₃) (Fin k₃) (RingTheta θ)) i j
    | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => s₃ * A₃₄ i j

/-- Standard-form generator matrix of type `{k₀, k₁, k₂, k₃}` for Family (b) `{2, 2+2w}`. -/
@[expose] def stdGenMatrixB {θ : ZMod 4 × ZMod 4} {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Matrix (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃)
      (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) (RingTheta θ) :=
  stdGenMatrix4 (wElem θ) 2 (2 * wElem θ) A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄

/-- Standard-form generator matrix of type `{k₀, k₁, k₂, k₃}` for Family (c) `{3, 1+2w}`. -/
@[expose] def stdGenMatrixC {θ : ZMod 4 × ZMod 4} {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Matrix (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃)
      (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) (RingTheta θ) :=
  stdGenMatrix4 (1 + wElem θ) 2 (2 + 2 * wElem θ) A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄

@[simp] theorem stdGenMatrix4_inl_inl {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    {k₀ k₁ k₂ k₃ g : ℕ} (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) (i j : Fin k₀) :
    stdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄
        (Sum.inl i) (Sum.inl j) =
      (1 : Matrix (Fin k₀) (Fin k₀) (RingTheta θ)) i j := rfl

@[simp] theorem stdGenMatrix4_inl_inr_inl {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    {k₀ k₁ k₂ k₃ g : ℕ} (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) (i : Fin k₀) (j : Fin k₁) :
    stdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄
      (Sum.inl i) (Sum.inr (Sum.inl j)) = A₀₁ i j := rfl

@[simp] theorem stdGenMatrix4_inl_inr_inr_inl {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    {k₀ k₁ k₂ k₃ g : ℕ} (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) (i : Fin k₀) (j : Fin k₂) :
    stdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄
      (Sum.inl i) (Sum.inr (Sum.inr (Sum.inl j))) = A₀₂ i j := rfl

@[simp] theorem stdGenMatrix4_inl_inr_inr_inr_inl {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    {k₀ k₁ k₂ k₃ g : ℕ} (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) (i : Fin k₀) (j : Fin k₃) :
    stdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄
      (Sum.inl i) (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = A₀₃ i j := rfl

@[simp] theorem stdGenMatrix4_inl_inr_inr_inr_inr {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    {k₀ k₁ k₂ k₃ g : ℕ} (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) (i : Fin k₀) (j : Fin g) :
    stdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄
      (Sum.inl i) (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) = A₀₄ i j := rfl

theorem stdGenMatrix4_def {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ) {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) (r : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃)
    (c : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g) :
    stdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄ r c =
      match r, c with
      | Sum.inl i, Sum.inl j => (1 : Matrix (Fin k₀) (Fin k₀) (RingTheta θ)) i j
      | Sum.inl i, Sum.inr (Sum.inl j) => A₀₁ i j
      | Sum.inl i, Sum.inr (Sum.inr (Sum.inl j)) => A₀₂ i j
      | Sum.inl i, Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => A₀₃ i j
      | Sum.inl i, Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => A₀₄ i j
      | Sum.inr (Sum.inl _), Sum.inl _ => 0
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) =>
          s₁ * (1 : Matrix (Fin k₁) (Fin k₁) (RingTheta θ)) i j
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inl j)) => s₁ * A₁₂ i j
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => s₁ * A₁₃ i j
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => s₁ * A₁₄ i j
      | Sum.inr (Sum.inr (Sum.inl _)), Sum.inl _ => 0
      | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j)) =>
          s₂ * (1 : Matrix (Fin k₂) (Fin k₂) (RingTheta θ)) i j
      | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => s₂ * A₂₃ i j
      | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) => s₂ * A₂₄ i j
      | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl _ => 0
      | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inr (Sum.inl _)) => 0
      | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) =>
          s₃ * (1 : Matrix (Fin k₃) (Fin k₃) (RingTheta θ)) i j
      | Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr (Sum.inr j))) =>
          s₃ * A₃₄ i j := rfl

theorem stdGenMatrixA_def {θ : ZMod 4 × ZMod 4} {k₀ k₁ g₁ : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin g₁) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin g₁) (RingTheta θ)) (r : Fin k₀ ⊕ Fin k₁)
    (c : Fin k₀ ⊕ Fin k₁ ⊕ Fin g₁) :
    stdGenMatrixA A₀₁ A₀₂ A₁₂ r c =
      match r, c with
      | Sum.inl i, Sum.inl j => (1 : Matrix (Fin k₀) (Fin k₀) (RingTheta θ)) i j
      | Sum.inl i, Sum.inr (Sum.inl j) => A₀₁ i j
      | Sum.inl i, Sum.inr (Sum.inr j) => A₀₂ i j
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr i, Sum.inr (Sum.inl j) =>
          (2 : RingTheta θ) * (1 : Matrix (Fin k₁) (Fin k₁) (RingTheta θ)) i j
      | Sum.inr i, Sum.inr (Sum.inr j) => (2 : RingTheta θ) * A₁₂ i j := rfl

theorem vecMul_stdGenMatrix4_eq {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ))
    (u₀ : Fin k₀ → RingTheta θ) (u₁ : Fin k₁ → RingTheta θ)
    (u₂ : Fin k₂ → RingTheta θ) (u₃ : Fin k₃ → RingTheta θ) :
    Sum.elim u₀ (Sum.elim u₁ (Sum.elim u₂ u₃)) ᵥ*
        stdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄ =
      Sum.elim u₀
        (Sum.elim (u₀ ᵥ* A₀₁ + s₁ • u₁)
          (Sum.elim (u₀ ᵥ* A₀₂ + (s₁ • u₁) ᵥ* A₁₂ + s₂ • u₂)
            (Sum.elim (u₀ ᵥ* A₀₃ + (s₁ • u₁) ᵥ* A₁₃ + (s₂ • u₂) ᵥ* A₂₃ + s₃ • u₃)
              (u₀ ᵥ* A₀₄ + (s₁ • u₁) ᵥ* A₁₄ + (s₂ • u₂) ᵥ* A₂₄ + (s₃ • u₃) ᵥ* A₃₄)))) := by
  classical
  refine funext fun c ↦ ?_
  rcases c with j | j | j | j | j
  · simp [stdGenMatrix4, Matrix.vecMul_apply, dotProduct, Matrix.one_apply]
  · simp [stdGenMatrix4, Matrix.vecMul_apply, dotProduct, Matrix.one_apply, mul_comm]
  · simp only [stdGenMatrix4, Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero]
    rw [add_assoc]
    congr 1
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring) (mul_comm _ _)
  · simp only [stdGenMatrix4, Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [add_assoc, add_assoc]
    congr 1
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
      (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring) (mul_comm _ _))
  · simp only [stdGenMatrix4, Matrix.vecMul_apply, dotProduct, Matrix.col_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [add_assoc, add_assoc]
    congr 1
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
      (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
        (Finset.sum_congr rfl fun i _ ↦ by ring))

/-- Exact cardinality of any 4-tier standard-form linear code generated by `stdGenMatrix4`. -/
theorem natCard_rowSpanCode_stdGenMatrix4 {θ : ZMod 4 × ZMod 4} (s₁ s₂ s₃ : RingTheta θ)
    {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Nat.card (rowSpanCode (stdGenMatrix4 s₁ s₂ s₃
        A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)) =
      16 ^ k₀ *
        Nat.card (Ideal.span ({s₁} : Set (RingTheta θ))) ^ k₁ *
        Nat.card (Ideal.span ({s₂} : Set (RingTheta θ))) ^ k₂ *
        Nat.card (Ideal.span ({s₃} : Set (RingTheta θ))) ^ k₃ := by
  classical
  let I₁ := Ideal.span ({s₁} : Set (RingTheta θ))
  let I₂ := Ideal.span ({s₂} : Set (RingTheta θ))
  let I₃ := Ideal.span ({s₃} : Set (RingTheta θ))
  let G := stdGenMatrix4 s₁ s₂ s₃ A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄
  let pack : (Fin k₀ → RingTheta θ) × (Fin k₁ → I₁) × (Fin k₂ → I₂) × (Fin k₃ → I₃) →
      Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ ⊕ Fin k₃ ⊕ Fin g → RingTheta θ :=
    fun ⟨u₀, v₁, v₂, v₃⟩ ↦
      let f₁ := fun j ↦ (v₁ j).1
      let f₂ := fun j ↦ (v₂ j).1
      let f₃ := fun j ↦ (v₃ j).1
      Sum.elim u₀
        (Sum.elim (u₀ ᵥ* A₀₁ + f₁)
          (Sum.elim (u₀ ᵥ* A₀₂ + f₁ ᵥ* A₁₂ + f₂)
            (Sum.elim (u₀ ᵥ* A₀₃ + f₁ ᵥ* A₁₃ + f₂ ᵥ* A₂₃ + f₃)
              (u₀ ᵥ* A₀₄ + f₁ ᵥ* A₁₄ + f₂ ᵥ* A₂₄ + f₃ ᵥ* A₃₄))))
  have hpack_mem : ∀ p, pack p ∈ rowSpanCode G := by
    rintro ⟨u₀, v₁, v₂, v₃⟩
    rw [mem_rowSpanCode_iff]
    choose c₁ hc₁ using fun j ↦ Ideal.mem_span_singleton.mp (v₁ j).2
    choose c₂ hc₂ using fun j ↦ Ideal.mem_span_singleton.mp (v₂ j).2
    choose c₃ hc₃ using fun j ↦ Ideal.mem_span_singleton.mp (v₃ j).2
    refine ⟨Sum.elim u₀ (Sum.elim c₁ (Sum.elim c₂ c₃)), ?_⟩
    rw [vecMul_stdGenMatrix4_eq]
    have h1 : s₁ • c₁ = fun j ↦ (v₁ j).1 := funext fun j ↦ by
      simpa [Pi.smul_apply, smul_eq_mul] using (hc₁ j).symm
    have h2 : s₂ • c₂ = fun j ↦ (v₂ j).1 := funext fun j ↦ by
      simpa [Pi.smul_apply, smul_eq_mul] using (hc₂ j).symm
    have h3 : s₃ • c₃ = fun j ↦ (v₃ j).1 := funext fun j ↦ by
      simpa [Pi.smul_apply, smul_eq_mul] using (hc₃ j).symm
    simp only [pack, h1, h2, h3]
  have hsurj : ∀ x ∈ rowSpanCode G, ∃ p, pack p = x := by
    intro x hx
    obtain ⟨w, hw⟩ := mem_rowSpanCode_iff.mp hx
    let u₀ := fun i ↦ w (Sum.inl i)
    let c₁ := fun i ↦ w (Sum.inr (Sum.inl i))
    let c₂ := fun i ↦ w (Sum.inr (Sum.inr (Sum.inl i)))
    let c₃ := fun i ↦ w (Sum.inr (Sum.inr (Sum.inr i)))
    refine ⟨⟨u₀,
      fun j ↦ ⟨s₁ * c₁ j, Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩,
      fun j ↦ ⟨s₂ * c₂ j, Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩,
      fun j ↦ ⟨s₃ * c₃ j, Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩⟩, ?_⟩
    have hw_eq : Sum.elim u₀ (Sum.elim c₁ (Sum.elim c₂ c₃)) = w :=
      funext fun r ↦ by rcases r with i | i | i | i <;> rfl
    rw [← hw, ← hw_eq, vecMul_stdGenMatrix4_eq]
    rfl
  have hinj : Function.Injective pack := by
    intro ⟨u₀, v₁, v₂, v₃⟩ ⟨u₀', v₁', v₂', v₃'⟩ hp
    have hu₀ : u₀ = u₀' := funext fun i ↦ by
      simpa [pack] using congrFun hp (Sum.inl i)
    subst hu₀
    have hv₁ : v₁ = v₁' := funext fun j ↦ Subtype.ext <| by
      have h := congrFun hp (Sum.inr (Sum.inl j))
      simp only [pack, Sum.elim_inr, Sum.elim_inl, Pi.add_apply] at h
      exact add_left_cancel h
    have hv₁' : (fun j ↦ (v₁ j).1) = fun j ↦ (v₁' j).1 := funext fun j ↦
      congrArg Subtype.val (congrFun hv₁ j)
    have hv₂ : v₂ = v₂' := funext fun j ↦ Subtype.ext <| by
      have h := congrFun hp (Sum.inr (Sum.inr (Sum.inl j)))
      simp only [pack, Sum.elim_inr, Sum.elim_inl, Pi.add_apply, hv₁'] at h
      exact add_left_cancel h
    have hv₂' : (fun j ↦ (v₂ j).1) = fun j ↦ (v₂' j).1 := funext fun j ↦
      congrArg Subtype.val (congrFun hv₂ j)
    have hv₃ : v₃ = v₃' := funext fun j ↦ Subtype.ext <| by
      have h := congrFun hp (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
      simp only [pack, Sum.elim_inr, Sum.elim_inl, Pi.add_apply, hv₁', hv₂'] at h
      exact add_left_cancel h
    exact Prod.ext rfl (Prod.ext hv₁ (Prod.ext hv₂ hv₃))
  let e : (Fin k₀ → RingTheta θ) × (Fin k₁ → I₁) × (Fin k₂ → I₂) × (Fin k₃ → I₃) ≃
      rowSpanCode G :=
    Equiv.ofBijective (fun p ↦ ⟨pack p, hpack_mem p⟩)
      ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
        obtain ⟨p, hp⟩ := hsurj x hx
        exact ⟨p, Subtype.ext hp⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_fun, Nat.card_fun, Nat.card_fun, Nat.card_fun,
    natCard_ringTheta, Nat.card_eq_fintype_card (α := Fin k₀),
    Nat.card_eq_fintype_card (α := Fin k₁), Nat.card_eq_fintype_card (α := Fin k₂),
    Nat.card_eq_fintype_card (α := Fin k₃),
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- A linear code of type `{k₀, k₁, k₂, k₃}` over `RingTheta θ` with $\theta \in \{2, 2+2w\}$ has
exact cardinality `16 ^ k₀ * 8 ^ k₁ * 4 ^ k₂ * 2 ^ k₃`. -/
theorem natCard_stdCodeB {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyB) {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Nat.card (rowSpanCode (stdGenMatrixB A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)) =
      16 ^ k₀ * 8 ^ k₁ * 4 ^ k₂ * 2 ^ k₃ := by
  have hc := idealChain_chainFamilyB hθ
  rw [stdGenMatrixB, natCard_rowSpanCode_stdGenMatrix4, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2]

/-- A linear code of type `{k₀, k₁, k₂, k₃}` over `RingTheta θ` with $\theta \in \{3, 1+2w\}$ has
exact cardinality `16 ^ k₀ * 8 ^ k₁ * 4 ^ k₂ * 2 ^ k₃`. -/
theorem natCard_stdCodeC {θ : ZMod 4 × ZMod 4} (hθ : θ ∈ chainFamilyC) {k₀ k₁ k₂ k₃ g : ℕ}
    (A₀₁ : Matrix (Fin k₀) (Fin k₁) (RingTheta θ))
    (A₀₂ : Matrix (Fin k₀) (Fin k₂) (RingTheta θ))
    (A₀₃ : Matrix (Fin k₀) (Fin k₃) (RingTheta θ))
    (A₀₄ : Matrix (Fin k₀) (Fin g) (RingTheta θ))
    (A₁₂ : Matrix (Fin k₁) (Fin k₂) (RingTheta θ))
    (A₁₃ : Matrix (Fin k₁) (Fin k₃) (RingTheta θ))
    (A₁₄ : Matrix (Fin k₁) (Fin g) (RingTheta θ))
    (A₂₃ : Matrix (Fin k₂) (Fin k₃) (RingTheta θ))
    (A₂₄ : Matrix (Fin k₂) (Fin g) (RingTheta θ))
    (A₃₄ : Matrix (Fin k₃) (Fin g) (RingTheta θ)) :
    Nat.card (rowSpanCode (stdGenMatrixC A₀₁ A₀₂ A₀₃ A₀₄ A₁₂ A₁₃ A₁₄ A₂₃ A₂₄ A₃₄)) =
      16 ^ k₀ * 8 ^ k₁ * 4 ^ k₂ * 2 ^ k₃ := by
  have hc := idealChain_chainFamilyC hθ
  rw [stdGenMatrixC, natCard_rowSpanCode_stdGenMatrix4, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2]

end Papers.arxiv_2110_09089
