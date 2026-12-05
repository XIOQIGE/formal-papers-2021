module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João N. Esteves, "A Quantization of the
   Loday-Ronco Hopf Algebra", arXiv:2109.09680 (v2), https://arxiv.org/abs/2109.09680, DOI:
   https://doi.org/10.1007/s10468-024-10253-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.HopfAlgebra.Antipode
public import Papers.arxiv_2109_09680.LoopGraphDefs

import Mathlib.Tactic.Abel

/-!
# Quantization of the Loday-Ronco Hopf Algebra

This module formalizes Section 4 (*A quantization of Loday-Ronco Hopf algebra*) of João N. Esteves,
*A Quantization of the Loday-Ronco Hopf Algebra* (`arXiv:2109.09680v2`), proved under standard Lean
axioms on canonical `Mathlib` and `PaperLib` algebra, bialgebra, and Hopf algebra carriers.

From the carrier `BinaryTree Bool` of planar binary loop graphs (`LoopGraphDefs`), we construct the
free $R$-module `QuantumLodayRonco R` ($k[Y^\infty]_h$), define the recursive quantum product
$\ast_h$ and coproduct $\Delta_h$, prove associativity, bialgebra compatibility, coassociativity,
and connected $\mathbb{N}$-grading by total order $\|t^g\| = n + g$, and obtain the Hopf algebra
structure and antipode action on the primitive generators $\tree$ and $\oneloop$.

## Main declarations

- **Carrier and homogeneous submodules**: `QuantumLodayRonco`, `QuantumLodayRonco.of`,
  `QuantumLodayRonco.coeff`, `QuantumLodayRonco.liftLinear`, `QuantumLodayRonco.supportedSubmodule`,
  `QuantumLodayRonco.bidegreeSubmodule`, `QuantumLodayRonco.orderSubmodule`,
  `QuantumLodayRonco.totalOrderSubmodule`, `QuantumLodayRonco.wordSubmodule`,
  `QuantumLodayRonco.irregularSubmodule`.
- **Quantum product and algebra**: `QuantumLodayRonco.graftMap`, `QuantumLodayRonco.plainGraftLin`,
  `QuantumLodayRonco.bridgeGraftLin`, `QuantumLodayRonco.qmulGraph`,
  `QuantumLodayRonco.instSemiring`, `QuantumLodayRonco.instAlgebra`, `QuantumLodayRonco.instRing`,
  `QuantumLodayRonco.eq_associative_bridge_plain_plain`, `QuantumLodayRonco.underlyingAlgHom`,
  `QuantumLodayRonco.recolorLinear`, `QuantumLodayRonco.of_oneLoop_mul_of_oneLoop`,
  `QuantumLodayRonco.of_twoOneLoopOne_mul_of_oneLoop`,
  `QuantumLodayRonco.of_twoOneLoopOne_mul_of_twoOneLoopTwo`,
  `QuantumLodayRonco.of_twoOneLoopTwo_mul_of_oneLoop`.
- **Quantum coproduct, bialgebra, grading, and Hopf algebra**: `QuantumLodayRonco.graftTensor`,
  `QuantumLodayRonco.comulGraph`, `QuantumLodayRonco.graftTensor3`,
  `QuantumLodayRonco.coassoc_graftTensor_eq`, `QuantumLodayRonco.instCoalgebra`,
  `QuantumLodayRonco.instBialgebra`, `QuantumLodayRonco.isPrimitiveElem_of_elementaryTree`,
  `QuantumLodayRonco.isPrimitiveElem_of_oneLoop`, `QuantumLodayRonco.comul_of_twoOneLoopOne`,
  `QuantumLodayRonco.comul_of_twoOneLoopOneIrreg`, `QuantumLodayRonco.instGradedAlgebraTotalOrder`,
  `QuantumLodayRonco.instIsConnectedGradedTotalOrder`, `QuantumLodayRonco.instHopfAlgebra`,
  `QuantumLodayRonco.antipode_of_elementaryTree`, `QuantumLodayRonco.antipode_of_oneLoop`.

## Source correspondence

* `Loday-Ronco-quantum-revised-arxiv.tex`, Section 4 (lines 409–411):
  bigraded module $k[Y^\infty]_h$ (`QuantumLodayRonco`, `bidegreeSubmodule`).
* Definition 4 (lines 433–448), Examples 3–5 (lines 449–482), and
  Theorem 2 (lines 483–506): recursive product $\ast_h$, explicit
  evaluations, and associativity (`qmulGraph`, `of_graftPlain_mul_of_graftPlain`,
  `of_graftBridge_mul_of_graftPlain`, `of_graftPlain_mul_of_graftBridge`,
  `of_graftBridge_mul_of_graftBridge`, `instSemiring`, `eq_associative_bridge_plain_plain`).
* Definition 5 (Examples 6–7, lines 514–546) and Theorem 3
  (lines 548–750): quantum coproduct $\Delta_h$,
  bialgebra compatibility, coassociativity, connected grading, and antipode (`comul_of_graftPlain`,
  `comul_of_graftBridge`, `instCoalgebra`, `instBialgebra`, `instIsConnectedGradedTotalOrder`,
  `instHopfAlgebra`, `antipode_of_elementaryTree`, `antipode_of_oneLoop`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_09680

open scoped TensorProduct
open BinaryTree

universe u v

/-- The quantized Loday-Ronco module $k[Y^\infty]_h$ over a commutative semiring `R`, realized as
finitely supported `R`-linear combinations of planar binary loop graphs (`BinaryTree Bool`). -/
structure QuantumLodayRonco (R : Type u) [CommSemiring R] : Type u where
  /-- Underlying finitely supported coefficient function on planar binary loop graphs. -/
  toFinsupp : BinaryTree Bool →₀ R

namespace QuantumLodayRonco

/-! ### 1. Module structure, basis, universal lift, and homogeneous submodules -/

section Module
variable {R : Type u} [CommSemiring R]

noncomputable instance instAddCommMonoid : AddCommMonoid (QuantumLodayRonco R) :=
  { zero := ⟨0⟩, add x y := ⟨x.1 + y.1⟩, nsmul n x := ⟨n • x.1⟩
    add_assoc x y z := congrArg mk (add_assoc x.1 y.1 z.1)
    zero_add x := congrArg mk (zero_add x.1), add_zero x := congrArg mk (add_zero x.1)
    nsmul_zero x := congrArg mk (zero_nsmul x.1)
    nsmul_succ n x := congrArg mk (succ_nsmul x.1 n)
    add_comm x y := congrArg mk (add_comm x.1 y.1) }

noncomputable instance instModule : Module R (QuantumLodayRonco R) :=
  { smul r x := ⟨r • x.1⟩, one_smul x := congrArg mk (one_smul R x.1)
    mul_smul r s x := congrArg mk (mul_smul r s x.1), smul_zero r := congrArg mk (smul_zero r)
    smul_add r x y := congrArg mk (smul_add r x.1 y.1)
    add_smul r s x := congrArg mk (add_smul r s x.1)
    zero_smul x := congrArg mk (zero_smul R x.1) }

variable (R) in
/-- Canonical `R`-linear isomorphism between `QuantumLodayRonco R` and `BinaryTree Bool →₀ R`. -/
def toFinsuppLinearEquiv : QuantumLodayRonco R ≃ₗ[R] (BinaryTree Bool →₀ R) :=
  { toFun := toFinsupp, invFun := mk, left_inv _ := rfl, right_inv _ := rfl
    map_add' _ _ := rfl, map_smul' _ _ := rfl }

@[simp, grind =] theorem toFinsuppLinearEquiv_apply (x : QuantumLodayRonco R) :
    toFinsuppLinearEquiv R x = x.toFinsupp := by rfl
@[simp, grind =] theorem toFinsuppLinearEquiv_symm_apply (f : BinaryTree Bool →₀ R) :
    (toFinsuppLinearEquiv R).symm f = ⟨f⟩ := by rfl

/-- Basis element in `QuantumLodayRonco R` associated to a planar binary loop graph `g`. -/
noncomputable def of (g : BinaryTree Bool) : QuantumLodayRonco R := ⟨Finsupp.single g 1⟩
theorem of_def (g : BinaryTree Bool) : of (R := R) g = ⟨Finsupp.single g 1⟩ := by rfl

/-- Coordinate `R`-linear functional extracting the coefficient of a loop graph `g`. -/
def coeff (g : BinaryTree Bool) : QuantumLodayRonco R →ₗ[R] R :=
  { toFun x := x.toFinsupp g, map_add' _ _ := rfl, map_smul' _ _ := rfl }
theorem coeff_apply (g : BinaryTree Bool) (x : QuantumLodayRonco R) :
    coeff g x = x.toFinsupp g := by rfl

@[ext] theorem ext {x y : QuantumLodayRonco R}
    (h : ∀ g : BinaryTree Bool, coeff g x = coeff g y) : x = y := by
  cases x; cases y; congr 1; ext g; exact h g

@[simp, grind =] theorem coeff_of (g h : BinaryTree Bool) :
    coeff (R := R) g (of h) = if h = g then 1 else 0 := by
  rw [coeff_apply, of_def, Finsupp.single_apply]

theorem coeff_of_self (g : BinaryTree Bool) : coeff (R := R) g (of g) = 1 := by simp
theorem coeff_of_ne {g h : BinaryTree Bool} (hne : h ≠ g) :
    coeff (R := R) g (of h) = 0 := by simp [hne]

instance instNontrivial [Nontrivial R] : Nontrivial (QuantumLodayRonco R) :=
  ⟨⟨of .nil, 0, fun h ↦ one_ne_zero (α := R) <| by
    have hc := congrArg (coeff (R := R) .nil) h; rwa [coeff_of_self, map_zero] at hc⟩⟩

/-- Finite support of an element of `QuantumLodayRonco R` as a `Finset` of loop graphs. -/
def support (x : QuantumLodayRonco R) : Finset (BinaryTree Bool) := x.toFinsupp.support
theorem support_def (x : QuantumLodayRonco R) : x.support = x.toFinsupp.support := by rfl

@[simp, grind =] theorem mem_support_iff {x : QuantumLodayRonco R} {g : BinaryTree Bool} :
    g ∈ x.support ↔ coeff g x ≠ 0 := by rw [support_def, coeff_apply, Finsupp.mem_support_iff]

/-- Every element of `QuantumLodayRonco R` expands over its finite support in the `of` basis. -/
theorem sum_support_coeff_smul_of (x : QuantumLodayRonco R) :
    ∑ g ∈ x.support, coeff g x • of g = x := by
  ext h; rw [map_sum]
  by_cases hh : h ∈ x.support
  · rw [Finset.sum_eq_single h (fun g _ hgh ↦ by simp [hgh]) (fun hnot ↦ (hnot hh).elim)]; simp
  · refine (Finset.sum_eq_zero fun g hg ↦ ?_).trans (not_not.mp (mem_support_iff.not.mp hh)).symm
    simp [show g ≠ h from fun heq ↦ hh (heq ▸ hg)]

/-- Linear induction principle for `QuantumLodayRonco R`. -/
@[elab_as_elim] theorem induction_on {motive : QuantumLodayRonco R → Prop}
    (x : QuantumLodayRonco R) (zero : motive 0)
    (smul_of : ∀ (g : BinaryTree Bool) (r : R), motive (r • of g))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  rcases x with ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero => exact zero
  | add f₁ f₂ hf₁ hf₂ => exact add ⟨f₁⟩ ⟨f₂⟩ hf₁ hf₂
  | single g r =>
    exact (show (⟨Finsupp.single g r⟩ : QuantumLodayRonco R) = r • of g by
      ext h; simp [coeff_apply, of_def, Finsupp.single_apply]) ▸ smul_of g r

variable (R) in
private def funToRingLmapEquiv {M : Type v} [AddCommMonoid M] [Module R M] :
    (BinaryTree Bool → M) ≃ₗ[R] (BinaryTree Bool → R →ₗ[R] M) :=
  { toFun f g := (LinearMap.ringLmapEquivSelf R R M).symm (f g)
    invFun φ g := LinearMap.ringLmapEquivSelf R R M (φ g)
    left_inv f := by ext g; simp
    right_inv φ := by ext g; simp
    map_add' f₁ f₂ := by ext g; simp
    map_smul' r f := by ext g; simp }

variable (R) in
/-- Universal property of `QuantumLodayRonco R` as the free `R`-module on `BinaryTree Bool`. -/
noncomputable def liftLinear {M : Type v} [AddCommMonoid M] [Module R M] :
    (BinaryTree Bool → M) ≃ₗ[R] (QuantumLodayRonco R →ₗ[R] M) :=
  (funToRingLmapEquiv R).trans <| (Finsupp.lsum R).trans <|
    LinearEquiv.arrowCongr (toFinsuppLinearEquiv R).symm (LinearEquiv.refl R M)

@[simp, grind =] theorem liftLinear_of {M : Type v} [AddCommMonoid M] [Module R M]
    (f : BinaryTree Bool → M) (g : BinaryTree Bool) : liftLinear R f (of g) = f g := by
  simp [liftLinear, funToRingLmapEquiv, toFinsuppLinearEquiv, of]

theorem linearMap_ext {M : Type v} [AddCommMonoid M] [Module R M]
    {f₁ f₂ : QuantumLodayRonco R →ₗ[R] M}
    (h : ∀ g : BinaryTree Bool, f₁ (of g) = f₂ (of g)) : f₁ = f₂ :=
  (liftLinear R).symm.injective (funext h)

theorem linearMap_ext₂ {M : Type v} [AddCommMonoid M] [Module R M]
    {f₁ f₂ : QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R →ₗ[R] M}
    (h : ∀ g₁ g₂ : BinaryTree Bool, f₁ (of g₁) (of g₂) = f₂ (of g₁) (of g₂)) : f₁ = f₂ :=
  linearMap_ext fun g₁ ↦ linearMap_ext fun g₂ ↦ h g₁ g₂

variable (R) in
/-- Submodule of `QuantumLodayRonco R` supported on loop graphs satisfying predicate `P`. -/
def supportedSubmodule (P : BinaryTree Bool → Prop) : Submodule R (QuantumLodayRonco R) :=
  { carrier := {x | ∀ g : BinaryTree Bool, ¬ P g → coeff g x = 0}
    zero_mem' _ _ := map_zero _
    add_mem' hx hy g hg := by rw [map_add, hx g hg, hy g hg, add_zero]
    smul_mem' r x hx g hg := by rw [map_smul, hx g hg, smul_eq_mul, mul_zero] }

@[simp, grind =] theorem mem_supportedSubmodule {P : BinaryTree Bool → Prop}
    {x : QuantumLodayRonco R} :
    x ∈ supportedSubmodule R P ↔ ∀ g : BinaryTree Bool, ¬ P g → coeff g x = 0 := Iff.rfl

theorem of_mem_supportedSubmodule {P : BinaryTree Bool → Prop} {g : BinaryTree Bool} (hg : P g) :
    of (R := R) g ∈ supportedSubmodule R P := fun _ hh ↦ coeff_of_ne fun heq ↦ hh (heq ▸ hg)

theorem supportedSubmodule_mono {P Q : BinaryTree Bool → Prop} (hPQ : ∀ g, P g → Q g) :
    supportedSubmodule R P ≤ supportedSubmodule R Q :=
  fun _ hx g hQ ↦ hx g fun hP ↦ hQ (hPQ g hP)

/-- Linear induction principle on elements of `supportedSubmodule R P`. -/
@[elab_as_elim] theorem supportedSubmodule_induction_on {P : BinaryTree Bool → Prop}
    {motive : QuantumLodayRonco R → Prop} {x : QuantumLodayRonco R}
    (hx : x ∈ supportedSubmodule R P) (zero : motive 0)
    (smul_of : ∀ (g : BinaryTree Bool), P g → ∀ r : R, motive (r • of g))
    (add : ∀ x y, x ∈ supportedSubmodule R P → y ∈ supportedSubmodule R P →
      motive x → motive y → motive (x + y)) : motive x := by
  classical
  have hmem : ∀ g ∈ x.support, P g := fun g hg ↦ by
    by_contra hnot; exact mem_support_iff.mp hg (hx g hnot)
  rw [← sum_support_coeff_smul_of x]; revert hmem
  induction x.support using Finset.induction_on with
  | empty => intro _; simpa using zero
  | insert a s ha ih =>
    intro hmem
    have haP : P a := hmem a (Finset.mem_insert_self a s)
    have hsP : ∀ g ∈ s, P g := fun g hg ↦ hmem g (Finset.mem_insert_of_mem hg)
    rw [Finset.sum_insert ha]
    exact add _ _ (Submodule.smul_mem _ _ (of_mem_supportedSubmodule haP))
      (Submodule.sum_mem _ fun g hg ↦ Submodule.smul_mem _ _ (of_mem_supportedSubmodule (hsP g hg)))
      (smul_of a haP _) (ih hsP)

private lemma bilinear_mem_supportedSubmodule
    (B : QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R)
    {P₁ P₂ Q : BinaryTree Bool → Prop}
    (hB : ∀ g₁ g₂, P₁ g₁ → P₂ g₂ → B (of g₁) (of g₂) ∈ supportedSubmodule R Q)
    {x y : QuantumLodayRonco R} (hx : x ∈ supportedSubmodule R P₁)
    (hy : y ∈ supportedSubmodule R P₂) : B x y ∈ supportedSubmodule R Q := by
  refine supportedSubmodule_induction_on (motive := fun u ↦ B u y ∈ supportedSubmodule R Q)
    hx (by simp) (fun g₁ hg₁ r ↦ ?_) (fun _ _ _ _ ih₁ ih₂ ↦ by simpa using add_mem ih₁ ih₂)
  simp only [map_smul, LinearMap.smul_apply]; refine Submodule.smul_mem _ r ?_
  refine supportedSubmodule_induction_on (motive := fun v ↦ B (of g₁) v ∈ supportedSubmodule R Q)
    hy (by simp) (fun g₂ hg₂ s ↦ ?_) (fun _ _ _ _ ih₁ ih₂ ↦ by simpa using add_mem ih₁ ih₂)
  simp only [map_smul]; exact Submodule.smul_mem _ s (hB g₁ g₂ hg₁ hg₂)

variable (R) in
/-- Homogeneous bidegree `(n, g)` submodule $k[(Y^n)^g]$ of `QuantumLodayRonco R`. -/
def bidegreeSubmodule (n g : ℕ) : Submodule R (QuantumLodayRonco R) :=
  supportedSubmodule R fun x ↦ x.numNodes = n ∧ loopGenus x = g
theorem bidegreeSubmodule_def (n g : ℕ) :
    bidegreeSubmodule R n g = supportedSubmodule R fun x ↦ x.numNodes = n ∧ loopGenus x = g := by
  rfl
@[simp, grind =] theorem mem_bidegreeSubmodule {n g : ℕ} {x : QuantumLodayRonco R} :
    x ∈ bidegreeSubmodule R n g ↔
      ∀ h : BinaryTree Bool, ¬(h.numNodes = n ∧ loopGenus h = g) → coeff h x = 0 := Iff.rfl
theorem of_mem_bidegreeSubmodule (x : BinaryTree Bool) :
    of (R := R) x ∈ bidegreeSubmodule R x.numNodes (loopGenus x) :=
  of_mem_supportedSubmodule ⟨rfl, rfl⟩

variable (R) in
/-- Homogeneous tree-order `n` submodule of `QuantumLodayRonco R` across all genera. -/
def orderSubmodule (n : ℕ) : Submodule R (QuantumLodayRonco R) :=
  supportedSubmodule R fun x ↦ x.numNodes = n
theorem orderSubmodule_def (n : ℕ) :
    orderSubmodule R n = supportedSubmodule R fun x ↦ x.numNodes = n := by rfl
@[simp, grind =] theorem mem_orderSubmodule {n : ℕ} {x : QuantumLodayRonco R} :
    x ∈ orderSubmodule R n ↔ ∀ h : BinaryTree Bool, h.numNodes ≠ n → coeff h x = 0 := Iff.rfl
theorem of_mem_orderSubmodule (x : BinaryTree Bool) :
    of (R := R) x ∈ orderSubmodule R x.numNodes := of_mem_supportedSubmodule rfl

variable (R) in
/-- Homogeneous total-order `m` submodule (`totalOrder x = x.numNodes + loopGenus x = m`). -/
def totalOrderSubmodule (m : ℕ) : Submodule R (QuantumLodayRonco R) :=
  supportedSubmodule R fun x ↦ totalOrder x = m
theorem totalOrderSubmodule_def (m : ℕ) :
    totalOrderSubmodule R m = supportedSubmodule R fun x ↦ totalOrder x = m := by rfl
@[simp, grind =] theorem mem_totalOrderSubmodule {m : ℕ} {x : QuantumLodayRonco R} :
    x ∈ totalOrderSubmodule R m ↔ ∀ h : BinaryTree Bool, totalOrder h ≠ m → coeff h x = 0 := Iff.rfl
theorem of_mem_totalOrderSubmodule (x : BinaryTree Bool) :
    of (R := R) x ∈ totalOrderSubmodule R (totalOrder x) := of_mem_supportedSubmodule rfl
theorem of_nil_mem_totalOrderSubmodule_zero : of (R := R) .nil ∈ totalOrderSubmodule R 0 :=
  of_mem_supportedSubmodule totalOrder_nil

variable (R) in
/-- Homogeneous loop-word submodule of `QuantumLodayRonco R` indexed by `w : List Bool`. -/
def wordSubmodule (w : List Bool) : Submodule R (QuantumLodayRonco R) :=
  supportedSubmodule R fun x ↦ inOrderLoops x = w
theorem wordSubmodule_def (w : List Bool) :
    wordSubmodule R w = supportedSubmodule R fun x ↦ inOrderLoops x = w := by rfl
@[simp, grind =] theorem mem_wordSubmodule {w : List Bool} {x : QuantumLodayRonco R} :
    x ∈ wordSubmodule R w ↔ ∀ h : BinaryTree Bool, inOrderLoops h ≠ w → coeff h x = 0 := Iff.rfl
theorem of_mem_wordSubmodule (x : BinaryTree Bool) :
    of (R := R) x ∈ wordSubmodule R (inOrderLoops x) := of_mem_supportedSubmodule rfl

theorem wordSubmodule_le_bidegreeSubmodule (w : List Bool) :
    wordSubmodule R w ≤ bidegreeSubmodule R w.length (w.count true) :=
  supportedSubmodule_mono fun x hx ↦
    ⟨by rw [← length_inOrderLoops, hx], by rw [loopGenus_def, hx]⟩
theorem bidegreeSubmodule_le_orderSubmodule (n g : ℕ) :
    bidegreeSubmodule R n g ≤ orderSubmodule R n := supportedSubmodule_mono fun _ hx ↦ hx.1
theorem bidegreeSubmodule_le_totalOrderSubmodule (n g : ℕ) :
    bidegreeSubmodule R n g ≤ totalOrderSubmodule R (n + g) :=
  supportedSubmodule_mono fun x ⟨hn, hg⟩ ↦ by rw [totalOrder_def, hn, hg]

variable (R) in
/-- Submodule of `QuantumLodayRonco R` spanned by irregular loop graphs (`¬ IsRegularGraph x`). -/
def irregularSubmodule : Submodule R (QuantumLodayRonco R) :=
  supportedSubmodule R fun x ↦ ¬ IsRegularGraph x
theorem irregularSubmodule_def :
    irregularSubmodule R = supportedSubmodule R fun x ↦ ¬ IsRegularGraph x := by rfl
@[simp, grind =] theorem mem_irregularSubmodule {x : QuantumLodayRonco R} :
    x ∈ irregularSubmodule R ↔ ∀ h : BinaryTree Bool, IsRegularGraph h → coeff h x = 0 := by
  simp [irregularSubmodule_def]
theorem of_mem_irregularSubmodule {x : BinaryTree Bool} (hx : ¬ IsRegularGraph x) :
    of (R := R) x ∈ irregularSubmodule R := of_mem_supportedSubmodule hx

end Module

/-! ### 2. Recursive quantum product, associativity, and examples -/

section Algebra
variable {R : Type u} [CommSemiring R]

/-- Bilinear grafting operator extending `(l, r) ↦ of (.node b l r)` to `QuantumLodayRonco R`. -/
noncomputable def graftMap (b : Bool) :
    QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R :=
  liftLinear R fun l ↦ liftLinear R fun r ↦ of (.node b l r)

/-- Bilinear plain-grafting operator $\vee$ on `QuantumLodayRonco R`. -/
noncomputable def plainGraftLin :
    QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R := graftMap false

/-- Bilinear bridge-grafting operator $\overset{\frown}{\vee}$ on `QuantumLodayRonco R`. -/
noncomputable def bridgeGraftLin :
    QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R := graftMap true

theorem plainGraftLin_def : plainGraftLin (R := R) = graftMap false := by rfl
theorem bridgeGraftLin_def : bridgeGraftLin (R := R) = graftMap true := by rfl

@[simp, grind =] theorem graftMap_of (b : Bool) (l r : BinaryTree Bool) :
    graftMap (R := R) b (of l) (of r) = of (.node b l r) := by simp [graftMap]
@[simp, grind =] theorem plainGraftLin_of (l r : BinaryTree Bool) :
    plainGraftLin (R := R) (of l) (of r) = of (graftPlain l r) := by
  simp [plainGraftLin_def, graftPlain_eq]
@[simp, grind =] theorem bridgeGraftLin_of (l r : BinaryTree Bool) :
    bridgeGraftLin (R := R) (of l) (of r) = of (graftBridge l r) := by
  simp [bridgeGraftLin_def, graftBridge_eq]

theorem graftMap_mem_wordSubmodule (b : Bool) {w₁ w₂ : List Bool}
    {x y : QuantumLodayRonco R} (hx : x ∈ wordSubmodule R w₁) (hy : y ∈ wordSubmodule R w₂) :
    graftMap b x y ∈ wordSubmodule R (w₁ ++ [b] ++ w₂) :=
  bilinear_mem_supportedSubmodule (graftMap b)
    (fun l m hl hm ↦ by
      rw [graftMap_of]; exact of_mem_supportedSubmodule (by rw [inOrderLoops_node, hl, hm])) hx hy

/-- Recursive quantum product $\ast_h$ of two planar binary loop graphs. -/
noncomputable def qmulGraph : BinaryTree Bool → BinaryTree Bool → QuantumLodayRonco R
  | .nil, g₂ => of g₂
  | .node b₁ l₁ r₁, .nil => of (.node b₁ l₁ r₁)
  | .node b₁ l₁ r₁, .node b₂ l₂ r₂ =>
      graftMap b₂ (qmulGraph (.node b₁ l₁ r₁) l₂) (of r₂) +
        graftMap b₁ (of l₁) (qmulGraph r₁ (.node b₂ l₂ r₂))
termination_by g₁ g₂ => g₁.numNodes + g₂.numNodes
decreasing_by all_goals simp only [BinaryTree.numNodes]; omega

@[simp] private lemma qmulGraph_nil_left (g₂ : BinaryTree Bool) :
    qmulGraph (R := R) .nil g₂ = of g₂ := by rw [qmulGraph]
@[simp] private lemma qmulGraph_nil_right (g₁ : BinaryTree Bool) :
    qmulGraph (R := R) g₁ .nil = of g₁ := by cases g₁ <;> rw [qmulGraph]
private lemma qmulGraph_node_node (b₁ b₂ : Bool) (l₁ r₁ l₂ r₂ : BinaryTree Bool) :
    qmulGraph (R := R) (.node b₁ l₁ r₁) (.node b₂ l₂ r₂) =
      graftMap b₂ (qmulGraph (.node b₁ l₁ r₁) l₂) (of r₂) +
        graftMap b₁ (of l₁) (qmulGraph r₁ (.node b₂ l₂ r₂)) := by rw [qmulGraph]

/-- Bilinear quantum multiplication map extending `qmulGraph` to `QuantumLodayRonco R`. -/
noncomputable def mulLinear :
    QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R :=
  liftLinear R fun g₁ ↦ liftLinear R fun g₂ ↦ qmulGraph g₁ g₂

@[simp] theorem mulLinear_of (g₁ g₂ : BinaryTree Bool) :
    mulLinear (R := R) (of g₁) (of g₂) = qmulGraph g₁ g₂ := by simp [mulLinear]
theorem mulLinear_of_nil_left (x : QuantumLodayRonco R) :
    mulLinear (R := R) (of .nil) x = x := by induction x using induction_on <;> simp_all
theorem mulLinear_of_nil_right (x : QuantumLodayRonco R) :
    mulLinear (R := R) x (of .nil) = x := by induction x using induction_on <;> simp_all

private lemma mulLinear_graftMap_graftMap (b₁ b₂ : Bool) (x₁ y₁ x₂ y₂ : QuantumLodayRonco R) :
    mulLinear (graftMap b₁ x₁ y₁) (graftMap b₂ x₂ y₂) =
      graftMap b₂ (mulLinear (graftMap b₁ x₁ y₁) x₂) y₂ +
        graftMap b₁ x₁ (mulLinear y₁ (graftMap b₂ x₂ y₂)) := by
  induction x₁ using induction_on with
  | zero => simp
  | add u v ihu ihv => simp only [map_add, LinearMap.add_apply, ihu, ihv]; abel
  | smul_of l₁ r₁' =>
    induction y₁ using induction_on with
    | zero => simp
    | add u v ihu ihv => simp only [map_add, LinearMap.add_apply, ihu, ihv]; abel
    | smul_of m₁ s₁ =>
      induction x₂ using induction_on with
      | zero => simp
      | add u v ihu ihv => simp only [map_add, LinearMap.add_apply, ihu, ihv]; abel
      | smul_of l₂ r₂' =>
        induction y₂ using induction_on with
        | zero => simp
        | add u v ihu ihv => simp only [map_add, ihu, ihv]; abel
        | smul_of m₂ s₂ => simp [qmulGraph_node_node, smul_add]

/-- Associativity of `mulLinear` on `QuantumLodayRonco R`. -/
theorem mulLinear_assoc (x y z : QuantumLodayRonco R) :
    mulLinear (mulLinear x y) z = mulLinear x (mulLinear y z) := by
  have hof : ∀ g₁ g₂ g₃ : BinaryTree Bool,
      mulLinear (R := R) (mulLinear (of g₁) (of g₂)) (of g₃) =
        mulLinear (of g₁) (mulLinear (of g₂) (of g₃)) := by
    intro g₁ g₂ g₃
    induction hn : g₁.numNodes + g₂.numNodes + g₃.numNodes using Nat.strong_induction_on
        generalizing g₁ g₂ g₃ with
    | ind k ih =>
      cases g₁ with
      | nil => rw [mulLinear_of_nil_left, mulLinear_of_nil_left]
      | node b₁ l₁ r₁ =>
        cases g₂ with
        | nil => rw [mulLinear_of_nil_right, mulLinear_of_nil_left]
        | node b₂ l₂ r₂ =>
          cases g₃ with
          | nil => rw [mulLinear_of_nil_right, mulLinear_of_nil_right]
          | node b₃ l₃ r₃ =>
            have ih_l₃ := ih _ (by subst hn; simp only [BinaryTree.numNodes]; omega)
              (.node b₁ l₁ r₁) (.node b₂ l₂ r₂) l₃ rfl
            have ih_r₁ := ih _ (by subst hn; simp only [BinaryTree.numNodes]; omega)
              r₁ (.node b₂ l₂ r₂) (.node b₃ l₃ r₃) rfl
            rw [← graftMap_of b₁ l₁ r₁, ← graftMap_of b₂ l₂ r₂] at ih_l₃
            rw [← graftMap_of b₂ l₂ r₂, ← graftMap_of b₃ l₃ r₃] at ih_r₁
            rw [← graftMap_of b₁ l₁ r₁, ← graftMap_of b₂ l₂ r₂, ← graftMap_of b₃ l₃ r₃]
            let G₁ := graftMap (R := R) b₁ (of l₁) (of r₁)
            let G₂ := graftMap (R := R) b₂ (of l₂) (of r₂)
            let G₃ := graftMap (R := R) b₃ (of l₃) (of r₃)
            have hLHS : mulLinear (mulLinear G₁ G₂) G₃ =
                graftMap b₃ (mulLinear (mulLinear G₁ G₂) (of l₃)) (of r₃) +
                  graftMap b₂ (mulLinear G₁ (of l₂)) (mulLinear (of r₂) G₃) +
                  graftMap b₁ (of l₁) (mulLinear (mulLinear (of r₁) G₂) G₃) := by
              dsimp only [G₁, G₂, G₃]
              conv_lhs => rw [mulLinear_graftMap_graftMap b₁ b₂, map_add, LinearMap.add_apply,
                mulLinear_graftMap_graftMap b₂ b₃, mulLinear_graftMap_graftMap b₁ b₃]
              conv_rhs => rw [mulLinear_graftMap_graftMap b₁ b₂, map_add, LinearMap.add_apply,
                map_add, LinearMap.add_apply]
              abel
            have hRHS : mulLinear G₁ (mulLinear G₂ G₃) =
                graftMap b₃ (mulLinear G₁ (mulLinear G₂ (of l₃))) (of r₃) +
                  graftMap b₂ (mulLinear G₁ (of l₂)) (mulLinear (of r₂) G₃) +
                  graftMap b₁ (of l₁) (mulLinear (of r₁) (mulLinear G₂ G₃)) := by
              dsimp only [G₁, G₂, G₃]
              conv_lhs => rw [mulLinear_graftMap_graftMap b₂ b₃, map_add,
                mulLinear_graftMap_graftMap b₁ b₃, mulLinear_graftMap_graftMap b₁ b₂]
              conv_rhs => rw [mulLinear_graftMap_graftMap b₂ b₃, map_add, map_add]
              abel
            change mulLinear (mulLinear G₁ G₂) G₃ = mulLinear G₁ (mulLinear G₂ G₃)
            rw [hLHS, hRHS, ih_l₃, ih_r₁]
  induction x using induction_on with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | smul_of g₁ r₁ =>
    simp only [map_smul, LinearMap.smul_apply]; congr 1
    induction y using induction_on with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | smul_of g₂ r₂ =>
      simp only [map_smul, LinearMap.smul_apply]; congr 1
      induction z using induction_on with
      | zero => simp
      | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | smul_of g₃ r₃ => simp only [map_smul]; exact congrArg (r₃ • ·) (hof g₁ g₂ g₃)

/-- Associative `Semiring` structure on `QuantumLodayRonco R` with quantum product $\ast_h$. -/
noncomputable instance instSemiring : Semiring (QuantumLodayRonco R) :=
  { instAddCommMonoid with
    one := of .nil, mul x y := mulLinear x y, mul_assoc := mulLinear_assoc
    one_mul := mulLinear_of_nil_left, mul_one := mulLinear_of_nil_right
    zero_mul x := by change mulLinear 0 x = 0; simp
    mul_zero x := by change mulLinear x 0 = 0; simp
    left_distrib x y z := map_add (mulLinear x) y z
    right_distrib x y z := LinearMap.congr_fun (map_add mulLinear x y) z }

theorem one_def : (1 : QuantumLodayRonco R) = of .nil := by rfl
@[simp, grind =] theorem of_nil_mul (x : QuantumLodayRonco R) :
    of (R := R) .nil * x = x := one_mul x
@[simp, grind =] theorem mul_of_nil (x : QuantumLodayRonco R) :
    x * of (R := R) .nil = x := mul_one x
theorem of_mul_assoc (g₁ g₂ g₃ : BinaryTree Bool) :
    (of (R := R) g₁ * of g₂) * of g₃ = of g₁ * (of g₂ * of g₃) := mul_assoc _ _ _

noncomputable instance instAlgebra : Algebra R (QuantumLodayRonco R) :=
  Algebra.ofModule (fun r x y ↦ by change mulLinear (r • x) y = r • mulLinear x y; simp)
    (fun r x y ↦ by change mulLinear x (r • y) = r • mulLinear x y; simp)

@[simp, grind =] theorem algebraMap_apply (r : R) :
    algebraMap R (QuantumLodayRonco R) r = r • of .nil := by
  rw [Algebra.algebraMap_eq_smul_one, one_def]

private lemma map_mul_of_basis {B : Type v} [Semiring B] [Module R B] [SMulCommClass R B B]
    [IsScalarTower R B B] (f : QuantumLodayRonco R →ₗ[R] B)
    (hf : ∀ g₁ g₂, f (of g₁ * of g₂) = f (of g₁) * f (of g₂)) (x y : QuantumLodayRonco R) :
    f (x * y) = f x * f y := by
  induction x using induction_on with
  | zero => simp
  | add u v ihu ihv => simp only [add_mul, map_add, ihu, ihv]
  | smul_of g₁ r₁ =>
    simp only [smul_mul_assoc, map_smul]; congr 1
    induction y using induction_on with
    | zero => simp
    | add u v ihu ihv => simp only [mul_add, map_add, ihu, ihv]
    | smul_of g₂ r₂ => simp only [mul_smul_comm, map_smul, hf g₁ g₂]

theorem mul_graftMap_graftMap (b₁ b₂ : Bool) (x₁ y₁ x₂ y₂ : QuantumLodayRonco R) :
    graftMap b₁ x₁ y₁ * graftMap b₂ x₂ y₂ =
      graftMap b₂ (graftMap b₁ x₁ y₁ * x₂) y₂ + graftMap b₁ x₁ (y₁ * graftMap b₂ x₂ y₂) :=
  mulLinear_graftMap_graftMap b₁ b₂ x₁ y₁ x₂ y₂

theorem of_node_mul_of_node (b₁ b₂ : Bool) (l₁ r₁ l₂ r₂ : BinaryTree Bool) :
    of (R := R) (.node b₁ l₁ r₁) * of (.node b₂ l₂ r₂) =
      graftMap b₂ (of (.node b₁ l₁ r₁) * of l₂) (of r₂) +
        graftMap b₁ (of l₁) (of r₁ * of (.node b₂ l₂ r₂)) := by
  change mulLinear (of _) (of _) =
    graftMap b₂ (mulLinear (of _) (of _)) (of r₂) + graftMap b₁ (of l₁) (mulLinear (of _) (of _))
  simp [qmulGraph_node_node]

/-- Quantum product recursion for $(l_1 \vee r_1) \ast_h (l_2 \vee r_2)$. -/
@[simp, grind =] theorem of_graftPlain_mul_of_graftPlain (l₁ r₁ l₂ r₂ : BinaryTree Bool) :
    of (R := R) (graftPlain l₁ r₁) * of (graftPlain l₂ r₂) =
      plainGraftLin (of (graftPlain l₁ r₁) * of l₂) (of r₂) +
        plainGraftLin (of l₁) (of r₁ * of (graftPlain l₂ r₂)) := by
  rw [graftPlain_eq, graftPlain_eq, of_node_mul_of_node, plainGraftLin_def]

/-- Quantum product recursion for $(l_1 \overset{\frown}{\vee} r_1) \ast_h (l_2 \vee r_2)$. -/
@[simp, grind =] theorem of_graftBridge_mul_of_graftPlain (l₁ r₁ l₂ r₂ : BinaryTree Bool) :
    of (R := R) (graftBridge l₁ r₁) * of (graftPlain l₂ r₂) =
      plainGraftLin (of (graftBridge l₁ r₁) * of l₂) (of r₂) +
        bridgeGraftLin (of l₁) (of r₁ * of (graftPlain l₂ r₂)) := by
  rw [graftBridge_eq, graftPlain_eq, of_node_mul_of_node, plainGraftLin_def, bridgeGraftLin_def]

/-- Quantum product recursion for $(l_1 \vee r_1) \ast_h (l_2 \overset{\frown}{\vee} r_2)$. -/
@[simp, grind =] theorem of_graftPlain_mul_of_graftBridge (l₁ r₁ l₂ r₂ : BinaryTree Bool) :
    of (R := R) (graftPlain l₁ r₁) * of (graftBridge l₂ r₂) =
      bridgeGraftLin (of (graftPlain l₁ r₁) * of l₂) (of r₂) +
        plainGraftLin (of l₁) (of r₁ * of (graftBridge l₂ r₂)) := by
  rw [graftPlain_eq, graftBridge_eq, of_node_mul_of_node, plainGraftLin_def, bridgeGraftLin_def]

/-- Quantum product recursion for $(l_1 \overset{\frown}{\vee} r_1) \ast_h
(l_2 \overset{\frown}{\vee} r_2)$. -/
@[simp, grind =] theorem of_graftBridge_mul_of_graftBridge (l₁ r₁ l₂ r₂ : BinaryTree Bool) :
    of (R := R) (graftBridge l₁ r₁) * of (graftBridge l₂ r₂) =
      bridgeGraftLin (of (graftBridge l₁ r₁) * of l₂) (of r₂) +
        bridgeGraftLin (of l₁) (of r₁ * of (graftBridge l₂ r₂)) := by
  rw [graftBridge_eq, graftBridge_eq, of_node_mul_of_node, bridgeGraftLin_def]

/-- Explicit four-term expansion of $(l_1 \overset{\frown}{\vee} r_1) \ast_h ((l_2 \vee r_2)
\ast_h (l_3 \vee r_3))$ matching the associativity calculation in Section 4. -/
theorem eq_associative_bridge_plain_plain (l₁ r₁ l₂ r₂ l₃ r₃ : BinaryTree Bool) :
    of (R := R) (graftBridge l₁ r₁) * (of (graftPlain l₂ r₂) * of (graftPlain l₃ r₃)) =
      bridgeGraftLin (of l₁) (of r₁ * plainGraftLin (of l₂) (of r₂ * of (graftPlain l₃ r₃))) +
        plainGraftLin (of (graftBridge l₁ r₁) * of l₂) (of r₂ * of (graftPlain l₃ r₃)) +
        bridgeGraftLin (of l₁) (of r₁ * plainGraftLin (of (graftPlain l₂ r₂) * of l₃) (of r₃)) +
        plainGraftLin ((of (graftBridge l₁ r₁) * of (graftPlain l₂ r₂)) * of l₃) (of r₃) := by
  rw [of_graftPlain_mul_of_graftPlain l₂ r₂ l₃ r₃, mul_add, ← bridgeGraftLin_of l₁ r₁,
    plainGraftLin_def, bridgeGraftLin_def, mul_graftMap_graftMap, mul_graftMap_graftMap,
    graftMap_of, node_true_eq_graftBridge, ← mul_assoc]; abel

/-- Every summand in `of g₁ * of g₂` has in-order loop word `inOrderLoops g₁ ++ inOrderLoops g₂`. -/
theorem of_mul_of_mem_wordSubmodule (g₁ g₂ : BinaryTree Bool) :
    of (R := R) g₁ * of g₂ ∈ wordSubmodule R (inOrderLoops g₁ ++ inOrderLoops g₂) := by
  induction hn : g₁.numNodes + g₂.numNodes using Nat.strong_induction_on
      generalizing g₁ g₂ with
  | ind k ih =>
    cases g₁ with
    | nil => simpa using of_mem_wordSubmodule g₂
    | node b₁ l₁ r₁ =>
      cases g₂ with
      | nil => simpa using of_mem_wordSubmodule (.node b₁ l₁ r₁)
      | node b₂ l₂ r₂ =>
        rw [of_node_mul_of_node]
        have ih₁ := ih _ (by subst hn; simp only [BinaryTree.numNodes]; omega)
          (.node b₁ l₁ r₁) l₂ rfl
        have ih₂ := ih _ (by subst hn; simp only [BinaryTree.numNodes]; omega)
          r₁ (.node b₂ l₂ r₂) rfl
        have h₁ := graftMap_mem_wordSubmodule b₂ ih₁ (of_mem_wordSubmodule r₂)
        have h₂ := graftMap_mem_wordSubmodule b₁ (of_mem_wordSubmodule l₁) ih₂
        simp only [inOrderLoops_node, List.append_assoc] at h₁ h₂ ⊢
        exact add_mem h₁ h₂

theorem mul_mem_wordSubmodule {w₁ w₂ : List Bool} {x y : QuantumLodayRonco R}
    (hx : x ∈ wordSubmodule R w₁) (hy : y ∈ wordSubmodule R w₂) :
    x * y ∈ wordSubmodule R (w₁ ++ w₂) :=
  bilinear_mem_supportedSubmodule mulLinear
    (fun g₁ g₂ hg₁ hg₂ ↦ hg₁ ▸ hg₂ ▸ of_mul_of_mem_wordSubmodule g₁ g₂) hx hy

theorem of_mul_of_mem_bidegreeSubmodule (g₁ g₂ : BinaryTree Bool) :
    of (R := R) g₁ * of g₂ ∈
      bidegreeSubmodule R (g₁.numNodes + g₂.numNodes) (loopGenus g₁ + loopGenus g₂) := by
  simpa [length_inOrderLoops, loopGenus_def] using wordSubmodule_le_bidegreeSubmodule (R := R)
    (inOrderLoops g₁ ++ inOrderLoops g₂) (of_mul_of_mem_wordSubmodule g₁ g₂)

theorem mul_mem_bidegreeSubmodule {n₁ g₁ n₂ g₂ : ℕ} {x y : QuantumLodayRonco R}
    (hx : x ∈ bidegreeSubmodule R n₁ g₁) (hy : y ∈ bidegreeSubmodule R n₂ g₂) :
    x * y ∈ bidegreeSubmodule R (n₁ + n₂) (g₁ + g₂) :=
  bilinear_mem_supportedSubmodule mulLinear
    (fun a b ⟨hna, hga⟩ ⟨hnb, hgb⟩ ↦ hna ▸ hnb ▸ hga ▸ hgb ▸ of_mul_of_mem_bidegreeSubmodule a b)
    hx hy

theorem of_mul_of_mem_orderSubmodule (g₁ g₂ : BinaryTree Bool) :
    of (R := R) g₁ * of g₂ ∈ orderSubmodule R (g₁.numNodes + g₂.numNodes) :=
  bidegreeSubmodule_le_orderSubmodule _ _ (of_mul_of_mem_bidegreeSubmodule g₁ g₂)

theorem mul_mem_orderSubmodule {n₁ n₂ : ℕ} {x y : QuantumLodayRonco R}
    (hx : x ∈ orderSubmodule R n₁) (hy : y ∈ orderSubmodule R n₂) :
    x * y ∈ orderSubmodule R (n₁ + n₂) :=
  bilinear_mem_supportedSubmodule mulLinear
    (fun a b ha hb ↦ ha ▸ hb ▸ of_mul_of_mem_orderSubmodule a b) hx hy

theorem of_mul_of_mem_totalOrderSubmodule (g₁ g₂ : BinaryTree Bool) :
    of (R := R) g₁ * of g₂ ∈ totalOrderSubmodule R (totalOrder g₁ + totalOrder g₂) := by
  have hmem := bidegreeSubmodule_le_totalOrderSubmodule (R := R)
    (g₁.numNodes + g₂.numNodes) (loopGenus g₁ + loopGenus g₂)
    (of_mul_of_mem_bidegreeSubmodule g₁ g₂)
  rwa [show (g₁.numNodes + g₂.numNodes) + (loopGenus g₁ + loopGenus g₂) =
    totalOrder g₁ + totalOrder g₂ by simp [totalOrder_def]; omega] at hmem

theorem mul_mem_totalOrderSubmodule {m₁ m₂ : ℕ} {x y : QuantumLodayRonco R}
    (hx : x ∈ totalOrderSubmodule R m₁) (hy : y ∈ totalOrderSubmodule R m₂) :
    x * y ∈ totalOrderSubmodule R (m₁ + m₂) :=
  bilinear_mem_supportedSubmodule mulLinear
    (fun a b ha hb ↦ ha ▸ hb ▸ of_mul_of_mem_totalOrderSubmodule a b) hx hy

theorem graftMap_mem_totalOrderSubmodule (b : Bool) {m₁ m₂ : ℕ} {x y : QuantumLodayRonco R}
    (hx : x ∈ totalOrderSubmodule R m₁) (hy : y ∈ totalOrderSubmodule R m₂) :
    graftMap b x y ∈ totalOrderSubmodule R (m₁ + m₂ + if b then 2 else 1) :=
  bilinear_mem_supportedSubmodule (graftMap b)
    (fun l g hl hg ↦ by
      rw [graftMap_of]; refine of_mem_supportedSubmodule ?_; cases b
      · rw [node_false_eq_graftPlain, totalOrder_graftPlain, hl, hg]; rfl
      · rw [node_true_eq_graftBridge, totalOrder_graftBridge, hl, hg]; rfl) hx hy

theorem inOrderLoops_of_coeff_of_mul_of_ne_zero {g₁ g₂ h : BinaryTree Bool}
    (hne : coeff (R := R) h (of g₁ * of g₂) ≠ 0) :
    inOrderLoops h = inOrderLoops g₁ ++ inOrderLoops g₂ := by
  by_contra hne_w; exact hne (of_mul_of_mem_wordSubmodule (R := R) g₁ g₂ h hne_w)

theorem isRegularGraph_of_coeff_of_mul_of_ne_zero {g₁ g₂ h : BinaryTree Bool}
    (hne : coeff (R := R) h (of g₁ * of g₂) ≠ 0) :
    IsRegularGraph h ↔ IsRegularGraph g₁ ∧ IsRegularGraph g₂ ∧
      ¬(hasRightLoop g₁ = true ∧ hasLeftLoop g₂ = true) := by
  rw [isRegularGraph_def, inOrderLoops_of_coeff_of_mul_of_ne_zero hne, isRegularWord_append,
    ← isRegularGraph_def, ← isRegularGraph_def, ← hasRightLoop_eq_true_iff,
    ← hasLeftLoop_eq_true_iff]

theorem mul_mem_irregularSubmodule_left (x : QuantumLodayRonco R)
    {y : QuantumLodayRonco R} (hy : y ∈ irregularSubmodule R) : x * y ∈ irregularSubmodule R :=
  bilinear_mem_supportedSubmodule (P₁ := fun _ ↦ True) mulLinear
    (fun _ _ _ hg₂ ↦ mem_irregularSubmodule.mpr fun _ hreg ↦ by
      by_contra hne; exact hg₂ ((isRegularGraph_of_coeff_of_mul_of_ne_zero hne).mp hreg).2.1)
    (fun _ h ↦ (h trivial).elim) hy

theorem mul_mem_irregularSubmodule_right {x : QuantumLodayRonco R}
    (hx : x ∈ irregularSubmodule R) (y : QuantumLodayRonco R) : x * y ∈ irregularSubmodule R :=
  bilinear_mem_supportedSubmodule (P₂ := fun _ ↦ True) mulLinear
    (fun _ _ hg₁ _ ↦ mem_irregularSubmodule.mpr fun _ hreg ↦ by
      by_contra hne; exact hg₁ ((isRegularGraph_of_coeff_of_mul_of_ne_zero hne).mp hreg).1)
    hx (fun _ h ↦ (h trivial).elim)

variable (R) in
/-- Classical genus-$0$ projection `QuantumLodayRonco R →ₐ[R] QuantumLodayRonco R` forgetting all
contracted leaf loops via `of g ↦ of (embedTree (underlyingTree g))`. -/
noncomputable def underlyingAlgHom : QuantumLodayRonco R →ₐ[R] QuantumLodayRonco R :=
  let f : QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R :=
    liftLinear R fun g ↦ of (embedTree (underlyingTree g))
  have hf_graft : ∀ (b : Bool) (x y : QuantumLodayRonco R),
      f (graftMap b x y) = plainGraftLin (f x) (f y) := fun b x y ↦ by
    induction x using induction_on with
    | zero => simp
    | add u v ihu ihv => simp [ihu, ihv]
    | smul_of l r =>
      simp only [map_smul, LinearMap.smul_apply]; congr 1
      induction y using induction_on with
      | zero => simp
      | add u v ihu ihv => simp only [map_add, ihu, ihv]
      | smul_of m s => simp [f]
  AlgHom.ofLinearMap f (by simp [f, one_def]) <| map_mul_of_basis f fun g₁ g₂ ↦ by
    induction hn : g₁.numNodes + g₂.numNodes using Nat.strong_induction_on
        generalizing g₁ g₂ with
    | ind k ih =>
      cases g₁ with
      | nil => simp [f]
      | node b₁ l₁ r₁ =>
        cases g₂ with
        | nil => simp [f]
        | node b₂ l₂ r₂ =>
          have ih₁ := ih _ (by subst hn; simp only [BinaryTree.numNodes]; omega)
            (.node b₁ l₁ r₁) l₂ rfl
          have ih₂ := ih _ (by subst hn; simp only [BinaryTree.numNodes]; omega)
            r₁ (.node b₂ l₂ r₂) rfl
          rw [of_node_mul_of_node, map_add, hf_graft, hf_graft, ih₁, ih₂]; simp [f]

@[simp, grind =] theorem underlyingAlgHom_of (g : BinaryTree Bool) :
    underlyingAlgHom R (of g) = of (embedTree (underlyingTree g)) := liftLinear_of _ g

variable (R) in
/-- Linear recoloring operator sending `of g ↦ of (colorTree (underlyingTree g) w)`. -/
noncomputable def recolorLinear (w : List Bool) :
    QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R :=
  liftLinear R fun g ↦ of (colorTree (underlyingTree g) w)

@[simp, grind =] theorem recolorLinear_of (w : List Bool) (g : BinaryTree Bool) :
    recolorLinear R w (of g) = of (colorTree (underlyingTree g) w) := liftLinear_of _ g

theorem recolorLinear_underlyingAlgHom_of_mem_wordSubmodule {w : List Bool}
    {x : QuantumLodayRonco R} (hx : x ∈ wordSubmodule R w) :
    recolorLinear R w (underlyingAlgHom R x) = x :=
  supportedSubmodule_induction_on
    (motive := fun u ↦ recolorLinear R w (underlyingAlgHom R u) = u) hx
    (by simp) (fun g hg r ↦ by subst hg; simp) (fun _ _ _ _ ih₁ ih₂ ↦ by simp [ih₁, ih₂])

theorem of_mul_of_eq_recolorLinear (g₁ g₂ : BinaryTree Bool) :
    of (R := R) g₁ * of g₂ =
      recolorLinear R (inOrderLoops g₁ ++ inOrderLoops g₂)
        (of (embedTree (underlyingTree g₁)) * of (embedTree (underlyingTree g₂))) := by
  simpa [map_mul] using (recolorLinear_underlyingAlgHom_of_mem_wordSubmodule
    (of_mul_of_mem_wordSubmodule (R := R) g₁ g₂)).symm

/-- Quantum square $\oneloop \ast_h \oneloop = \twoonelooponeirreg + \onetwolooponeirreg$. -/
theorem of_oneLoop_mul_of_oneLoop :
    of (R := R) oneLoop * of oneLoop = of twoOneLoopOneIrreg + of oneTwoLoopOneIrreg := by
  simp only [oneLoop_def, twoOneLoopOneIrreg_def, oneTwoLoopOneIrreg_def,
    of_graftBridge_mul_of_graftBridge, mul_of_nil, of_nil_mul, bridgeGraftLin_of]
  exact add_comm _ _

theorem of_elementaryTree_mul_of_elementaryTree :
    of (R := R) elementaryTree * of elementaryTree = of treeTwoOne + of treeOneTwo := by
  simp only [elementaryTree_def, treeTwoOne_def, treeOneTwo_def,
    of_graftPlain_mul_of_graftPlain, mul_of_nil, of_nil_mul, plainGraftLin_of]
  exact add_comm _ _

theorem of_elementaryTree_mul_of_oneLoop :
    of (R := R) elementaryTree * of oneLoop = of oneTwoLoopTwo + of twoOneLoopTwo := by
  simp [elementaryTree_def, oneLoop_def, oneTwoLoopTwo_def, twoOneLoopTwo_def]

theorem of_oneLoop_mul_of_elementaryTree :
    of (R := R) oneLoop * of elementaryTree = of oneTwoLoopOne + of twoOneLoopOne := by
  simp [elementaryTree_def, oneLoop_def, oneTwoLoopOne_def, twoOneLoopOne_def]

/-- Evaluation of $\twooneloopone \ast_h \oneloop = \threetwolooptwo + \threetwoloopthree +
\threetwoloopone$. -/
theorem of_twoOneLoopOne_mul_of_oneLoop :
    of (R := R) twoOneLoopOne * of oneLoop =
      of threeTwoLoopTwo + of threeTwoLoopThree + of threeTwoLoopOne := by
  rw [twoOneLoopOne_def, oneLoop_def, of_graftBridge_mul_of_graftBridge, mul_of_nil, ← oneLoop_def,
    of_elementaryTree_mul_of_oneLoop, map_add, bridgeGraftLin_of, bridgeGraftLin_of,
    bridgeGraftLin_of, ← twoOneLoopOne_def, ← threeTwoLoopTwo_def, ← threeTwoLoopOne_def,
    ← threeTwoLoopThree_def]; abel

/-- Evaluation of $\twooneloopone \ast_h \twoonelooptwo = \fourtwooloopone + \fourtwooloopthree +
\fourtwooloopfour$. -/
theorem of_twoOneLoopOne_mul_of_twoOneLoopTwo :
    of (R := R) twoOneLoopOne * of twoOneLoopTwo =
      of fourTwoLoopOne + of fourTwoLoopThree + of fourTwoLoopFour := by
  rw [twoOneLoopOne_def, twoOneLoopTwo_def, of_graftBridge_mul_of_graftPlain, mul_of_nil,
    elementaryTree_def, of_graftPlain_mul_of_graftPlain, mul_of_nil, of_nil_mul, plainGraftLin_of,
    plainGraftLin_of, plainGraftLin_of, map_add, bridgeGraftLin_of, bridgeGraftLin_of,
    ← elementaryTree_def, ← twoOneLoopOne_def, ← threeOneLoopTwo_def, ← threeOneLoopOne_def,
    ← fourTwoLoopOne_def, ← fourTwoLoopThree_def, ← fourTwoLoopFour_def]; abel

/-- Evaluation of $\twoonelooptwo \ast_h \oneloop = \threetwoonetwoloopirreg +
\threeonetwotwoloopirreg + \twothreeonetwoloopirreg$. -/
theorem of_twoOneLoopTwo_mul_of_oneLoop :
    of (R := R) twoOneLoopTwo * of oneLoop =
      of threeTwoOneTwoLoopIrreg + of threeOneTwoTwoLoopIrreg + of twoThreeOneTwoLoopIrreg := by
  rw [twoOneLoopTwo_def, oneLoop_def, of_graftPlain_mul_of_graftBridge, mul_of_nil, ← oneLoop_def,
    of_oneLoop_mul_of_oneLoop, map_add, plainGraftLin_of, plainGraftLin_of, bridgeGraftLin_of,
    ← twoOneLoopTwo_def, ← twoThreeOneTwoLoopIrreg_def, ← threeTwoOneTwoLoopIrreg_def,
    ← threeOneTwoTwoLoopIrreg_def]; abel

/-- Over any nontrivial commutative semiring `R`, `QuantumLodayRonco R` is noncommutative. -/
theorem not_comm_of_nontrivial [Nontrivial R] : ∃ x y : QuantumLodayRonco R, x * y ≠ y * x := by
  refine ⟨of oneLoop, of elementaryTree, fun h ↦ one_ne_zero (α := R) ?_⟩
  have hc := congrArg (coeff (R := R) oneTwoLoopOne) h
  rwa [of_oneLoop_mul_of_elementaryTree, of_elementaryTree_mul_of_oneLoop, map_add, map_add,
    coeff_of_self, coeff_of_ne (by simp [twoOneLoopOne_def, oneTwoLoopOne_def]),
    coeff_of_ne (by simp [oneTwoLoopTwo_def, oneTwoLoopOne_def]),
    coeff_of_ne (by simp [twoOneLoopTwo_def, oneTwoLoopOne_def, oneLoop_def]),
    add_zero, add_zero] at hc

end Algebra

/-! ### 3. Quantum coproduct, counit, bialgebra structure, and connected grading -/

section Bialgebra
variable {R : Type u} [CommSemiring R]

/-- Bilinear grafting operator on `QuantumLodayRonco R ⊗[R] QuantumLodayRonco R` sending pure
tensors `(u₁ ⊗ₜ u₂)` and `(v₁ ⊗ₜ v₂)` to `(u₁ * v₁) ⊗ₜ graftMap b u₂ v₂`. -/
noncomputable def graftTensor (b : Bool) :
    (QuantumLodayRonco R ⊗[R] QuantumLodayRonco R) →ₗ[R]
      (QuantumLodayRonco R ⊗[R] QuantumLodayRonco R) →ₗ[R]
        (QuantumLodayRonco R ⊗[R] QuantumLodayRonco R) :=
  TensorProduct.curry <|
    TensorProduct.map (LinearMap.mul' R (QuantumLodayRonco R)) (TensorProduct.lift (graftMap b)) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R _ _ _ _).toLinearMap

@[simp, grind =] theorem graftTensor_tmul (b : Bool) (u₁ u₂ v₁ v₂ : QuantumLodayRonco R) :
    graftTensor b (u₁ ⊗ₜ[R] u₂) (v₁ ⊗ₜ[R] v₂) = (u₁ * v₁) ⊗ₜ[R] graftMap b u₂ v₂ := by rfl

/-- Recursive quantum coproduct $\Delta_h$ on basis planar binary loop graphs. -/
noncomputable def comulGraph : BinaryTree Bool → QuantumLodayRonco R ⊗[R] QuantumLodayRonco R
  | .nil => 1 ⊗ₜ[R] 1
  | .node b l r => graftTensor b (comulGraph l) (comulGraph r) + of (.node b l r) ⊗ₜ[R] 1

/-- `R`-linear quantum coproduct $\Delta_h$ on `QuantumLodayRonco R`. -/
noncomputable def comulLinear :
    QuantumLodayRonco R →ₗ[R] QuantumLodayRonco R ⊗[R] QuantumLodayRonco R :=
  liftLinear R comulGraph

/-- `R`-linear counit $\varepsilon$ on `QuantumLodayRonco R`, extracting `coeff .nil`. -/
def counitLinear : QuantumLodayRonco R →ₗ[R] R := coeff .nil

noncomputable instance instCoalgebraStruct : CoalgebraStruct R (QuantumLodayRonco R) :=
  { comul := comulLinear, counit := counitLinear }

theorem comul_def : Coalgebra.comul (R := R) (A := QuantumLodayRonco R) = comulLinear := by rfl
theorem counit_def : Coalgebra.counit (R := R) (A := QuantumLodayRonco R) = counitLinear := by rfl

@[simp, grind =] theorem comul_of_nil :
    Coalgebra.comul (R := R) (of (R := R) .nil) = 1 ⊗ₜ[R] 1 := liftLinear_of _ .nil

theorem comul_of_node (b : Bool) (l r : BinaryTree Bool) :
    Coalgebra.comul (R := R) (of (R := R) (.node b l r)) =
      graftTensor b (Coalgebra.comul (of l)) (Coalgebra.comul (of r)) +
        of (.node b l r) ⊗ₜ[R] 1 := by
  simp only [comul_def, comulLinear, liftLinear_of, comulGraph]

/-- Quantum coproduct recursion on plain-grafted loop graphs $l \vee r$. -/
@[simp, grind =] theorem comul_of_graftPlain (l r : BinaryTree Bool) :
    Coalgebra.comul (R := R) (of (R := R) (graftPlain l r)) =
      graftTensor false (Coalgebra.comul (of l)) (Coalgebra.comul (of r)) +
        of (graftPlain l r) ⊗ₜ[R] 1 := by rw [graftPlain_eq, comul_of_node]

/-- Quantum coproduct recursion on bridge-grafted loop graphs $l \overset{\frown}{\vee} r$. -/
@[simp, grind =] theorem comul_of_graftBridge (l r : BinaryTree Bool) :
    Coalgebra.comul (R := R) (of (R := R) (graftBridge l r)) =
      graftTensor true (Coalgebra.comul (of l)) (Coalgebra.comul (of r)) +
        of (graftBridge l r) ⊗ₜ[R] 1 := by rw [graftBridge_eq, comul_of_node]

theorem comul_graftMap (b : Bool) (x y : QuantumLodayRonco R) :
    Coalgebra.comul (R := R) (graftMap b x y) =
      graftTensor b (Coalgebra.comul x) (Coalgebra.comul y) + graftMap b x y ⊗ₜ[R] 1 := by
  induction x using induction_on with
  | zero => simp
  | add u v ihu ihv =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ihu, ihv]; abel
  | smul_of l r₁ =>
    induction y using induction_on with
    | zero => simp
    | add u v ihu ihv => simp only [map_add, TensorProduct.add_tmul, ihu, ihv]; abel
    | smul_of m r₂ => simp [comul_of_node, TensorProduct.smul_tmul', smul_add]

@[simp, grind =] theorem counit_of (g : BinaryTree Bool) :
    Coalgebra.counit (R := R) (of (R := R) g) = if g = .nil then 1 else 0 := coeff_of .nil g

@[simp, grind =] theorem counit_graftMap (b : Bool) (x y : QuantumLodayRonco R) :
    Coalgebra.counit (R := R) (graftMap b x y) = 0 := by
  induction x using induction_on with
  | zero => simp
  | add u v ihu ihv => simp only [map_add, LinearMap.add_apply, ihu, ihv, add_zero]
  | smul_of l r₁ =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    suffices Coalgebra.counit (R := R) (graftMap b (of l) y) = 0 by rw [this, mul_zero]
    induction y using induction_on <;> simp_all

@[simp, grind =] theorem counit_plainGraftLin (x y : QuantumLodayRonco R) :
    Coalgebra.counit (R := R) (plainGraftLin x y) = 0 := counit_graftMap false x y
@[simp, grind =] theorem counit_bridgeGraftLin (x y : QuantumLodayRonco R) :
    Coalgebra.counit (R := R) (bridgeGraftLin x y) = 0 := counit_graftMap true x y

private lemma graftTensor_tmul_one_mul (b : Bool) (a : QuantumLodayRonco R)
    (z w : QuantumLodayRonco R ⊗[R] QuantumLodayRonco R) :
    graftTensor b ((a ⊗ₜ[R] (1 : QuantumLodayRonco R)) * z) w =
      (a ⊗ₜ[R] (1 : QuantumLodayRonco R)) * graftTensor b z w := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ ih₁ ih₂ => simp only [mul_add, map_add, LinearMap.add_apply, ih₁, ih₂]
  | tmul z₁ z₂ =>
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]
    | tmul w₁ w₂ => simp [mul_assoc]

private lemma graftTensor_mul_tmul_one (b : Bool) (a : QuantumLodayRonco R)
    (z w : QuantumLodayRonco R ⊗[R] QuantumLodayRonco R) :
    graftTensor b z (w * (a ⊗ₜ[R] (1 : QuantumLodayRonco R))) =
      graftTensor b z w * (a ⊗ₜ[R] (1 : QuantumLodayRonco R)) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ ih₁ ih₂ => simp only [add_mul, map_add, LinearMap.add_apply, ih₁, ih₂]
  | tmul z₁ z₂ =>
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]
    | tmul w₁ w₂ => simp [mul_assoc]

private lemma graftTensor_mul_graftTensor (b₁ b₂ : Bool)
    (X₁ Y₁ X₂ Y₂ : QuantumLodayRonco R ⊗[R] QuantumLodayRonco R) :
    graftTensor b₂ (graftTensor b₁ X₁ Y₁ * X₂) Y₂ +
        graftTensor b₁ X₁ (Y₁ * graftTensor b₂ X₂ Y₂) =
      graftTensor b₁ X₁ Y₁ * graftTensor b₂ X₂ Y₂ := by
  induction X₁ using TensorProduct.inductionOn with
  | add u v ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, add_mul, ← ih₁, ← ih₂]; abel
  | tmul x₁₁ x₁₂ =>
    induction Y₁ using TensorProduct.inductionOn with
    | add u v ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, add_mul, ← ih₁, ← ih₂]; abel
    | tmul y₁₁ y₁₂ =>
      induction X₂ using TensorProduct.inductionOn with
      | add u v ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, mul_add, ← ih₁, ← ih₂]; abel
      | tmul x₂₁ x₂₂ =>
        induction Y₂ using TensorProduct.inductionOn with
        | add u v ih₁ ih₂ => simp only [map_add, mul_add, ← ih₁, ← ih₂]; abel
        | tmul y₂₁ y₂₂ =>
          simp only [graftTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc,
            ← TensorProduct.tmul_add, ← mul_graftMap_graftMap]

/-- Multiplicativity of the quantum coproduct: $\Delta_h(x \ast_h y) = \Delta_h(x)\Delta_h(y)$. -/
theorem comul_mul_apply (x y : QuantumLodayRonco R) :
    Coalgebra.comul (R := R) (x * y) = Coalgebra.comul x * Coalgebra.comul y := by
  refine map_mul_of_basis (Coalgebra.comul (R := R)) (fun g₁ g₂ ↦ ?_) x y
  induction hn : g₁.numNodes + g₂.numNodes using Nat.strong_induction_on
      generalizing g₁ g₂ with
  | ind k ih =>
    cases g₁ with
    | nil => rw [of_nil_mul, comul_of_nil, ← Algebra.TensorProduct.one_def, one_mul]
    | node b₁ l₁ r₁ =>
      cases g₂ with
      | nil => rw [mul_of_nil, comul_of_nil, ← Algebra.TensorProduct.one_def, mul_one]
      | node b₂ l₂ r₂ =>
        have ih₁ := ih _ (by subst hn; simp only [BinaryTree.numNodes]; omega)
          (.node b₁ l₁ r₁) l₂ rfl
        have ih₂ := ih _ (by subst hn; simp only [BinaryTree.numNodes]; omega)
          r₁ (.node b₂ l₂ r₂) rfl
        rw [of_node_mul_of_node, map_add, comul_graftMap, comul_graftMap, ih₁, ih₂]
        set G₁ : QuantumLodayRonco R := of (.node b₁ l₁ r₁)
        set G₂ : QuantumLodayRonco R := of (.node b₂ l₂ r₂)
        set X₁ := Coalgebra.comul (R := R) (of (R := R) l₁)
        set Y₁ := Coalgebra.comul (R := R) (of (R := R) r₁)
        set X₂ := Coalgebra.comul (R := R) (of (R := R) l₂)
        set Y₂ := Coalgebra.comul (R := R) (of (R := R) r₂)
        rw [comul_of_node b₁ l₁ r₁, comul_of_node b₂ l₂ r₂,
          add_mul (graftTensor b₁ X₁ Y₁) (G₁ ⊗ₜ[R] 1) X₂,
          mul_add Y₁ (graftTensor b₂ X₂ Y₂) (G₂ ⊗ₜ[R] 1),
          map_add, LinearMap.add_apply, map_add, graftTensor_tmul_one_mul,
          graftTensor_mul_tmul_one, add_mul (graftTensor b₁ X₁ Y₁) (G₁ ⊗ₜ[R] 1),
          mul_add, mul_add, ← graftTensor_mul_graftTensor]
        have h11 : (G₁ ⊗ₜ[R] (1 : QuantumLodayRonco R)) * (G₂ ⊗ₜ[R] 1) =
            (graftMap b₂ (G₁ * of l₂) (of r₂)) ⊗ₜ[R] 1 +
              (graftMap b₁ (of l₁) (of r₁ * G₂)) ⊗ₜ[R] 1 := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.add_tmul]
          exact congrArg (· ⊗ₜ[R] (1 : QuantumLodayRonco R))
            (of_node_mul_of_node b₁ b₂ l₁ r₁ l₂ r₂)
        rw [h11]; abel

theorem counit_mul_apply (x y : QuantumLodayRonco R) :
    Coalgebra.counit (R := R) (x * y) = Coalgebra.counit x * Coalgebra.counit y :=
  map_mul_of_basis (Coalgebra.counit (R := R))
    (fun g₁ g₂ ↦ by cases g₁ <;> cases g₂ <;> simp [of_node_mul_of_node]) x y

/-- Trilinear-style grafting operator on `A ⊗[R] (A ⊗[R] A)` sending `(x₁ ⊗ₜ X₂₃)` and
`(y₁ ⊗ₜ Y₂₃)` to `(x₁ * y₁) ⊗ₜ graftTensor b X₂₃ Y₂₃`. -/
noncomputable def graftTensor3 (b : Bool) :
    (QuantumLodayRonco R ⊗[R] (QuantumLodayRonco R ⊗[R] QuantumLodayRonco R)) →ₗ[R]
      (QuantumLodayRonco R ⊗[R] (QuantumLodayRonco R ⊗[R] QuantumLodayRonco R)) →ₗ[R]
        (QuantumLodayRonco R ⊗[R] (QuantumLodayRonco R ⊗[R] QuantumLodayRonco R)) :=
  TensorProduct.curry <|
    TensorProduct.map (LinearMap.mul' R (QuantumLodayRonco R))
      (TensorProduct.lift (graftTensor b)) ∘ₗ
        (TensorProduct.tensorTensorTensorComm R _ _ _ _).toLinearMap

@[simp, grind =] theorem graftTensor3_tmul (b : Bool) (x₁ y₁ : QuantumLodayRonco R)
    (X₂₃ Y₂₃ : QuantumLodayRonco R ⊗[R] QuantumLodayRonco R) :
    graftTensor3 b (x₁ ⊗ₜ[R] X₂₃) (y₁ ⊗ₜ[R] Y₂₃) = (x₁ * y₁) ⊗ₜ[R] graftTensor b X₂₃ Y₂₃ := by
  rfl

private lemma assoc_rTensor_comul_graftTensor (b : Bool)
    (U V : QuantumLodayRonco R ⊗[R] QuantumLodayRonco R) :
    TensorProduct.assoc R (QuantumLodayRonco R) (QuantumLodayRonco R) (QuantumLodayRonco R)
        ((Coalgebra.comul (R := R)).rTensor (QuantumLodayRonco R) (graftTensor b U V)) =
      graftTensor3 b (TensorProduct.assoc R _ _ _ ((Coalgebra.comul (R := R)).rTensor _ U))
        (TensorProduct.assoc R _ _ _ ((Coalgebra.comul (R := R)).rTensor _ V)) := by
  have hZ : ∀ (Z₁ Z₂ : QuantumLodayRonco R ⊗[R] QuantumLodayRonco R)
      (u₂ v₂ : QuantumLodayRonco R),
      TensorProduct.assoc R (QuantumLodayRonco R) (QuantumLodayRonco R) (QuantumLodayRonco R)
          ((Z₁ * Z₂) ⊗ₜ[R] graftMap b u₂ v₂) =
        graftTensor3 b (TensorProduct.assoc R _ _ _ (Z₁ ⊗ₜ[R] u₂))
          (TensorProduct.assoc R _ _ _ (Z₂ ⊗ₜ[R] v₂)) := fun Z₁ Z₂ u₂ v₂ ↦ by
    induction Z₁ using TensorProduct.inductionOn with
    | add a₁ a₂ ih₁ ih₂ => simp [add_mul, TensorProduct.add_tmul, map_add, ih₁, ih₂]
    | tmul z₁₁ z₁₂ =>
      induction Z₂ using TensorProduct.inductionOn with
      | add a₁ a₂ ih₁ ih₂ => simp [mul_add, TensorProduct.add_tmul, map_add, ih₁, ih₂]
      | tmul z₂₁ z₂₂ => simp
  induction U using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ => simp [map_add, LinearMap.add_apply, ih₁, ih₂]
  | tmul u₁ u₂ =>
    induction V using TensorProduct.inductionOn with
    | add v₁ v₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | tmul v₁ v₂ =>
      simp only [graftTensor_tmul, LinearMap.rTensor_tmul, comul_mul_apply]; exact hZ _ _ u₂ v₂

private lemma lTensor_comul_graftTensor (b : Bool)
    (U V : QuantumLodayRonco R ⊗[R] QuantumLodayRonco R) :
    (Coalgebra.comul (R := R)).lTensor (QuantumLodayRonco R) (graftTensor b U V) =
      graftTensor3 b ((Coalgebra.comul (R := R)).lTensor _ U)
          ((Coalgebra.comul (R := R)).lTensor _ V) +
        TensorProduct.assoc R (QuantumLodayRonco R) (QuantumLodayRonco R) (QuantumLodayRonco R)
          (graftTensor b U V ⊗ₜ[R] 1) := by
  induction U using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ih₁, ih₂]; abel
  | tmul u₁ u₂ =>
    induction V using TensorProduct.inductionOn with
    | add v₁ v₂ ih₁ ih₂ => simp only [map_add, TensorProduct.add_tmul, ih₁, ih₂]; abel
    | tmul v₁ v₂ =>
      simp [graftTensor_tmul, LinearMap.lTensor_tmul, comul_graftMap, TensorProduct.tmul_add]

/-- Condensed coassociativity identity on `graftTensor b U V` for coassociative `U, V`. -/
theorem coassoc_graftTensor_eq (b : Bool)
    {U V : QuantumLodayRonco R ⊗[R] QuantumLodayRonco R}
    (hU : TensorProduct.assoc R (QuantumLodayRonco R) (QuantumLodayRonco R) (QuantumLodayRonco R)
        ((Coalgebra.comul (R := R)).rTensor _ U) = (Coalgebra.comul (R := R)).lTensor _ U)
    (hV : TensorProduct.assoc R (QuantumLodayRonco R) (QuantumLodayRonco R) (QuantumLodayRonco R)
        ((Coalgebra.comul (R := R)).rTensor _ V) = (Coalgebra.comul (R := R)).lTensor _ V) :
    TensorProduct.assoc R (QuantumLodayRonco R) (QuantumLodayRonco R) (QuantumLodayRonco R)
        ((Coalgebra.comul (R := R)).rTensor _ (graftTensor b U V)) =
      graftTensor3 b ((Coalgebra.comul (R := R)).lTensor _ U)
        ((Coalgebra.comul (R := R)).lTensor _ V) := by
  rw [assoc_rTensor_comul_graftTensor, hU, hV]

/-- Coassociativity of the quantum coproduct $\Delta_h$ on basis loop graphs. -/
theorem coassoc_of (g : BinaryTree Bool) :
    TensorProduct.assoc R (QuantumLodayRonco R) (QuantumLodayRonco R) (QuantumLodayRonco R)
        ((Coalgebra.comul (R := R)).rTensor _ (Coalgebra.comul (of (R := R) g))) =
      (Coalgebra.comul (R := R)).lTensor _ (Coalgebra.comul (of (R := R) g)) := by
  induction g with
  | nil => simp [one_def]
  | node b l r ihl ihr =>
    rw [comul_of_node, map_add, map_add, map_add, coassoc_graftTensor_eq b ihl ihr,
      lTensor_comul_graftTensor]
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, one_def, comul_of_nil,
      comul_of_node, TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul]; abel

private lemma rTensor_counit_graftTensor (b : Bool)
    (U V : QuantumLodayRonco R ⊗[R] QuantumLodayRonco R) :
    (Coalgebra.counit (R := R)).rTensor (QuantumLodayRonco R) (graftTensor b U V) =
      (1 : R) ⊗ₜ[R] graftMap b
        (TensorProduct.lid R (QuantumLodayRonco R) ((Coalgebra.counit (R := R)).rTensor _ U))
        (TensorProduct.lid R (QuantumLodayRonco R) ((Coalgebra.counit (R := R)).rTensor _ V)) := by
  induction U using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ => simp [map_add, LinearMap.add_apply, TensorProduct.tmul_add, ih₁, ih₂]
  | tmul u₁ u₂ =>
    induction V using TensorProduct.inductionOn with
    | add v₁ v₂ ih₁ ih₂ => simp [map_add, TensorProduct.tmul_add, ih₁, ih₂]
    | tmul v₁ v₂ =>
      simp only [graftTensor_tmul, LinearMap.rTensor_tmul, counit_mul_apply,
        TensorProduct.lid_tmul, map_smul, LinearMap.smul_apply, smul_smul]
      rw [← TensorProduct.smul_tmul, smul_eq_mul, mul_one, mul_comm]

private lemma lTensor_counit_graftTensor (b : Bool)
    (U V : QuantumLodayRonco R ⊗[R] QuantumLodayRonco R) :
    (Coalgebra.counit (R := R)).lTensor (QuantumLodayRonco R) (graftTensor b U V) = 0 := by
  induction U using TensorProduct.inductionOn with
  | add u₁ u₂ ih₁ ih₂ => simp [map_add, LinearMap.add_apply, ih₁, ih₂]
  | tmul u₁ u₂ =>
    induction V using TensorProduct.inductionOn with
    | add v₁ v₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | tmul v₁ v₂ => simp

noncomputable instance instCoalgebra : Coalgebra R (QuantumLodayRonco R) where
  coassoc := linearMap_ext fun g ↦ coassoc_of g
  rTensor_counit_comp_comul := linearMap_ext fun g ↦ by
    induction g with
    | nil => simp [one_def]
    | node b l r ihl ihr =>
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at ihl ihr ⊢
      rw [comul_of_node, map_add, rTensor_counit_graftTensor, ihl, ihr]; simp [one_def]
  lTensor_counit_comp_comul := linearMap_ext fun g ↦ by
    cases g <;> simp [comul_of_node, lTensor_counit_graftTensor, one_def]

noncomputable instance instBialgebra : Bialgebra R (QuantumLodayRonco R) :=
  Bialgebra.mk' R (QuantumLodayRonco R) (by simp [one_def]) (fun {x y} ↦ counit_mul_apply x y)
    (by simp [one_def, Algebra.TensorProduct.one_def]) (fun {x y} ↦ comul_mul_apply x y)

theorem comul_of_elementaryTree :
    Coalgebra.comul (R := R) (of (R := R) elementaryTree) =
      1 ⊗ₜ[R] of elementaryTree + of elementaryTree ⊗ₜ[R] 1 := by
  simp [elementaryTree_def, one_def, node_false_eq_graftPlain]

/-- `of elementaryTree` is primitive in `QuantumLodayRonco R`. -/
theorem isPrimitiveElem_of_elementaryTree :
    Bialgebra.IsPrimitiveElem R (of (R := R) elementaryTree) :=
  ⟨by simp [elementaryTree_def], comul_of_elementaryTree⟩

/-- Primitivity of `of oneLoop`: $\Delta_h(\oneloop) = 1 \otimes \oneloop + \oneloop \otimes 1$. -/
theorem comul_of_oneLoop :
    Coalgebra.comul (R := R) (of (R := R) oneLoop) =
      1 ⊗ₜ[R] of oneLoop + of oneLoop ⊗ₜ[R] 1 := by
  simp [oneLoop_def, one_def, node_true_eq_graftBridge]

theorem isPrimitiveElem_of_oneLoop : Bialgebra.IsPrimitiveElem R (of (R := R) oneLoop) :=
  ⟨by simp [oneLoop_def], comul_of_oneLoop⟩

/-- Evaluation of $\Delta_h(\twooneloopone) = 1 \otimes \twooneloopone + \twooneloopone \otimes 1
+ \tree \otimes \oneloop$. -/
theorem comul_of_twoOneLoopOne :
    Coalgebra.comul (R := R) (of (R := R) twoOneLoopOne) =
      1 ⊗ₜ[R] of twoOneLoopOne + of twoOneLoopOne ⊗ₜ[R] 1 +
        of elementaryTree ⊗ₜ[R] of oneLoop := by
  rw [twoOneLoopOne_def, comul_of_graftBridge, comul_of_nil, comul_of_elementaryTree, map_add,
    graftTensor_tmul, graftTensor_tmul, one_mul, one_mul, one_def, graftMap_of, graftMap_of,
    node_true_eq_graftBridge, node_true_eq_graftBridge, ← twoOneLoopOne_def, ← oneLoop_def]; abel

/-- Evaluation of $\Delta_h(\twoonelooponeirreg) = 1 \otimes \twoonelooponeirreg +
\twoonelooponeirreg \otimes 1 + \oneloop \otimes \oneloop$. -/
theorem comul_of_twoOneLoopOneIrreg :
    Coalgebra.comul (R := R) (of (R := R) twoOneLoopOneIrreg) =
      1 ⊗ₜ[R] of twoOneLoopOneIrreg + of twoOneLoopOneIrreg ⊗ₜ[R] 1 +
        of oneLoop ⊗ₜ[R] of oneLoop := by
  rw [twoOneLoopOneIrreg_def, comul_of_graftBridge, comul_of_nil, comul_of_oneLoop, map_add,
    graftTensor_tmul, graftTensor_tmul, one_mul, one_mul, one_def, graftMap_of, graftMap_of,
    node_true_eq_graftBridge, node_true_eq_graftBridge, ← twoOneLoopOneIrreg_def, ← oneLoop_def]
  abel

/-- Over any nontrivial commutative semiring `R`, `QuantumLodayRonco R` is not cocommutative. -/
theorem not_isCocomm_of_nontrivial [Nontrivial R] :
    ¬ Coalgebra.IsCocomm R (QuantumLodayRonco R) := by
  intro hcomm
  let φ : QuantumLodayRonco R ⊗[R] QuantumLodayRonco R →ₗ[R] R :=
    TensorProduct.lift ((LinearMap.mul R R).comp (coeff elementaryTree) |>.compl₂ (coeff oneLoop))
  have hc := congrArg φ (Coalgebra.comm_comul R (of (R := R) twoOneLoopOne))
  have hne1 : oneLoop ≠ elementaryTree := by simp [oneLoop_def, elementaryTree_def]
  have hne2 : twoOneLoopOne ≠ oneLoop := by
    simp [twoOneLoopOne_def, oneLoop_def, elementaryTree_def]
  have hne4 : elementaryTree ≠ .nil := by simp [elementaryTree_def]
  have hne5 : oneLoop ≠ .nil := by simp [oneLoop_def]
  have h1 : φ (TensorProduct.comm R _ _ (Coalgebra.comul (of (R := R) twoOneLoopOne))) = 0 := by
    rw [comul_of_twoOneLoopOne, map_add, map_add, map_add, map_add]
    simp [φ, one_def, hne1, hne4.symm, hne5.symm]
  have h2 : φ (Coalgebra.comul (of (R := R) twoOneLoopOne)) = 1 := by
    rw [comul_of_twoOneLoopOne, map_add, map_add]
    simp [φ, one_def, hne2, hne4.symm, hne5.symm]
  rw [h1, h2] at hc; exact zero_ne_one hc

instance instGradedMonoidTotalOrder : SetLike.GradedMonoid (totalOrderSubmodule R) where
  one_mem := of_nil_mem_totalOrderSubmodule_zero
  mul_mem {_ _ _ _} hx hy := mul_mem_totalOrderSubmodule hx hy

variable (R) in
/-- Direct-sum decomposition map of `QuantumLodayRonco R` into `totalOrderSubmodule R` pieces. -/
noncomputable def totalOrderDecompose :
    QuantumLodayRonco R →ₗ[R] DirectSum ℕ fun m ↦ ↥(totalOrderSubmodule R m) :=
  liftLinear R fun g ↦ DirectSum.lof R ℕ (fun m ↦ ↥(totalOrderSubmodule R m)) (totalOrder g)
    ⟨of g, of_mem_totalOrderSubmodule g⟩

@[simp, grind =] theorem totalOrderDecompose_of (g : BinaryTree Bool) :
    totalOrderDecompose R (of g) =
      DirectSum.lof R ℕ (fun m ↦ ↥(totalOrderSubmodule R m)) (totalOrder g)
        ⟨of g, of_mem_totalOrderSubmodule g⟩ := liftLinear_of _ g

noncomputable instance instGradedAlgebraTotalOrder : GradedAlgebra (totalOrderSubmodule R) where
  __ := instGradedMonoidTotalOrder
  decompose' := totalOrderDecompose R
  left_inv x := LinearMap.congr_fun
    (linearMap_ext (f₁ := DirectSum.coeLinearMap (totalOrderSubmodule R) ∘ₗ totalOrderDecompose R)
      (f₂ := LinearMap.id) fun g ↦ by simp) x
  right_inv d := by
    have hcomp : totalOrderDecompose R ∘ₗ DirectSum.coeLinearMap (totalOrderSubmodule R) =
        LinearMap.id := DirectSum.linearMap_ext R fun m ↦ LinearMap.ext fun u ↦ by
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of,
        LinearMap.id_apply]
      rw [← DirectSum.lof_eq_of R]
      exact supportedSubmodule_induction_on
        (motive := fun v ↦ ∀ hv : v ∈ totalOrderSubmodule R m,
          totalOrderDecompose R v =
            DirectSum.lof R ℕ (fun k ↦ ↥(totalOrderSubmodule R k)) m ⟨v, hv⟩) u.2
        (fun _ ↦ (map_zero _).trans
          (map_zero (DirectSum.lof R ℕ (fun k ↦ ↥(totalOrderSubmodule R k)) m)).symm)
        (fun g hg r _ ↦ by subst hg; rw [map_smul, totalOrderDecompose_of, ← map_smul]; rfl)
        (fun v₁ v₂ hv₁ hv₂ ih₁ ih₂ _ ↦ by
          have hv₁' : v₁ ∈ totalOrderSubmodule R m := hv₁
          have hv₂' : v₂ ∈ totalOrderSubmodule R m := hv₂
          rw [map_add, ih₁ hv₁', ih₂ hv₂', ← map_add]; rfl) u.2
    exact LinearMap.congr_fun hcomp d

end Bialgebra

/-! ### 4. Ring structure, connected graded Hopf algebra, and antipode -/

section HopfAlgebra
variable {R : Type u} [CommRing R]

noncomputable instance instAddCommGroup : AddCommGroup (QuantumLodayRonco R) :=
  { instAddCommMonoid with
    neg x := ⟨-x.1⟩, sub x y := ⟨x.1 - y.1⟩, zsmul z x := ⟨z • x.1⟩
    sub_eq_add_neg x y := congrArg mk (sub_eq_add_neg x.1 y.1)
    zsmul_zero' x := congrArg mk (zero_zsmul x.1)
    zsmul_succ' n x := congrArg mk (SubNegMonoid.zsmul_succ' n x.1)
    zsmul_neg' n x := congrArg mk (SubNegMonoid.zsmul_neg' n x.1)
    neg_add_cancel x := congrArg mk (neg_add_cancel x.1) }

noncomputable instance instRing : Ring (QuantumLodayRonco R) :=
  { instSemiring, instAddCommGroup with }

private lemma tmul_mem_totalOrder_antidiagonal {i j m : ℕ} (hij : i + j = m)
    {u v : QuantumLodayRonco R} (hu : u ∈ totalOrderSubmodule R i)
    (hv : v ∈ totalOrderSubmodule R j) :
    u ⊗ₜ[R] v ∈ ∑ kl ∈ Finset.antidiagonal m,
      LinearMap.range (TensorProduct.map (totalOrderSubmodule R kl.1).subtype
        (totalOrderSubmodule R kl.2).subtype) := by
  refine IsConcreteLE.le_iff.mp
    (Finset.single_le_sum (f := fun kl : ℕ × ℕ ↦
      LinearMap.range (TensorProduct.map (totalOrderSubmodule R kl.1).subtype
        (totalOrderSubmodule R kl.2).subtype)) (fun _ _ ↦ bot_le)
      ((Finset.mem_antidiagonal (a := (i, j))).mpr hij)) ?_
  exact ⟨⟨u, hu⟩ ⊗ₜ[R] ⟨v, hv⟩, rfl⟩

private lemma finset_sum_le_comap {α M N : Type*}
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (s : Finset α) (F : α → Submodule R M) (S : Submodule R N) (f : M →ₗ[R] N)
    (hF : ∀ a ∈ s, F a ≤ S.comap f) : (∑ a ∈ s, F a) ≤ S.comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Submodule.add_eq_sup]
    exact sup_le (hF a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

private lemma graftTensor_mem_totalOrder_antidiagonal (b : Bool) {m₁ m₂ : ℕ}
    {U V : QuantumLodayRonco R ⊗[R] QuantumLodayRonco R}
    (hU : U ∈ ∑ kl ∈ Finset.antidiagonal m₁,
      LinearMap.range (TensorProduct.map (totalOrderSubmodule R kl.1).subtype
        (totalOrderSubmodule R kl.2).subtype))
    (hV : V ∈ ∑ kl ∈ Finset.antidiagonal m₂,
      LinearMap.range (TensorProduct.map (totalOrderSubmodule R kl.1).subtype
        (totalOrderSubmodule R kl.2).subtype)) :
    graftTensor b U V ∈ ∑ kl ∈ Finset.antidiagonal (m₁ + m₂ + if b then 2 else 1),
      LinearMap.range (TensorProduct.map (totalOrderSubmodule R kl.1).subtype
        (totalOrderSubmodule R kl.2).subtype) := by
  let Target := ∑ kl ∈ Finset.antidiagonal (m₁ + m₂ + if b then 2 else 1),
    LinearMap.range (TensorProduct.map (totalOrderSubmodule R kl.1).subtype
      (totalOrderSubmodule R kl.2).subtype)
  refine IsConcreteLE.le_iff.mp
    (finset_sum_le_comap (Finset.antidiagonal m₁) _ Target ((graftTensor b).flip V)
      fun ij₁ hij₁ ↦ ?_) hU
  rintro _ ⟨t₁, rfl⟩
  refine IsConcreteLE.le_iff.mp
    (finset_sum_le_comap (Finset.antidiagonal m₂) _ Target
      (graftTensor b (TensorProduct.map (totalOrderSubmodule R ij₁.1).subtype
        (totalOrderSubmodule R ij₁.2).subtype t₁)) fun ij₂ hij₂ ↦ ?_) hV
  rintro _ ⟨t₂, rfl⟩
  rw [Finset.mem_antidiagonal] at hij₁ hij₂; rw [Submodule.mem_comap]
  induction t₁ using TensorProduct.inductionOn with
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply]; exact add_mem ih₁ ih₂
  | tmul u₁ u₂ =>
    induction t₂ using TensorProduct.inductionOn with
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add]; exact add_mem ih₁ ih₂
    | tmul v₁ v₂ =>
      simp only [TensorProduct.map_tmul, Submodule.subtype_apply, graftTensor_tmul]
      exact tmul_mem_totalOrder_antidiagonal (by omega)
        (mul_mem_totalOrderSubmodule u₁.2 v₁.2) (graftMap_mem_totalOrderSubmodule b u₂.2 v₂.2)

private lemma comul_of_mem_totalOrder_antidiagonal (g : BinaryTree Bool) :
    Coalgebra.comul (R := R) (of (R := R) g) ∈
      ∑ kl ∈ Finset.antidiagonal (totalOrder g),
        LinearMap.range (TensorProduct.map (totalOrderSubmodule R kl.1).subtype
          (totalOrderSubmodule R kl.2).subtype) := by
  induction g with
  | nil =>
    rw [totalOrder_nil, comul_of_nil, one_def]
    exact tmul_mem_totalOrder_antidiagonal rfl
      of_nil_mem_totalOrderSubmodule_zero of_nil_mem_totalOrderSubmodule_zero
  | node b l r ihl ihr =>
    rw [comul_of_node, one_def]
    refine add_mem ?_ (tmul_mem_totalOrder_antidiagonal (Nat.add_zero _)
      (of_mem_totalOrderSubmodule (.node b l r)) of_nil_mem_totalOrderSubmodule_zero)
    have htot : totalOrder (.node b l r) = totalOrder l + totalOrder r + if b then 2 else 1 := by
      cases b
      · rw [node_false_eq_graftPlain, totalOrder_graftPlain]; rfl
      · rw [node_true_eq_graftBridge, totalOrder_graftBridge]; rfl
    exact htot ▸ graftTensor_mem_totalOrder_antidiagonal b ihl ihr

instance instIsConnectedGradedTotalOrder :
    Bialgebra.IsConnectedGraded R (totalOrderSubmodule R) where
  grade_zero_le_range x hx := ⟨coeff .nil x, by
    ext g; by_cases hg : g = .nil
    · subst hg; simp
    · simp [hx g (totalOrder_eq_zero_iff.not.mpr hg), Ne.symm hg]⟩
  counit_eq_zero_of_mem_pos m hm x hx := hx .nil (by simp; omega)
  comul_mem_antidiagonal m x hx :=
    supportedSubmodule_induction_on
      (motive := fun u ↦ Coalgebra.comul (R := R) u ∈
        ∑ kl ∈ Finset.antidiagonal m,
          LinearMap.range (TensorProduct.map (totalOrderSubmodule R kl.1).subtype
            (totalOrderSubmodule R kl.2).subtype)) hx (by simp)
      (fun g hg r ↦ by
        subst hg; rw [map_smul]
        exact Submodule.smul_mem _ r (comul_of_mem_totalOrder_antidiagonal g))
      (fun _ _ _ _ ih₁ ih₂ ↦ by simpa [map_add] using add_mem ih₁ ih₂)

instance instIsTakeuchiConilpotent :
    Bialgebra.IsTakeuchiConilpotent R (QuantumLodayRonco R) :=
  Bialgebra.IsConnectedGraded.isTakeuchiConilpotent (totalOrderSubmodule R)

/-- Quantum Hopf algebra structure on `QuantumLodayRonco R` induced by its connected total-order
grading. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (QuantumLodayRonco R) :=
  Bialgebra.hopfAlgebraOfConnectedGraded (totalOrderSubmodule R)

/-- Every primitive element of `QuantumLodayRonco R` is negated by `HopfAlgebra.antipode R`. -/
theorem antipode_eq_neg_of_isPrimitiveElem {x : QuantumLodayRonco R}
    (hx : Bialgebra.IsPrimitiveElem R x) : HopfAlgebra.antipode R x = -x := by
  have hconv := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) x
  rw [hx.comul_eq_tmul_add_tmul, hx.counit_eq_zero, map_zero, map_add,
    LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, HopfAlgebra.antipode_one,
    map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, one_mul, mul_one, add_comm] at hconv
  exact eq_neg_of_add_eq_zero_left hconv

/-- Action of the antipode on the elementary genus-$0$ corolla: $S(\tree) = -\tree$. -/
@[grind =] theorem antipode_of_elementaryTree :
    HopfAlgebra.antipode R (of (R := R) elementaryTree) = -of elementaryTree :=
  antipode_eq_neg_of_isPrimitiveElem isPrimitiveElem_of_elementaryTree

@[simp, grind =] theorem takeuchiAntipode_of_elementaryTree :
    Bialgebra.takeuchiAntipode R (QuantumLodayRonco R) (of (R := R) elementaryTree) =
      -of elementaryTree :=
  antipode_of_elementaryTree

/-- Action of the antipode on the one-loop corolla: $S(\oneloop) = -\oneloop$. -/
@[grind =] theorem antipode_of_oneLoop :
    HopfAlgebra.antipode R (of (R := R) oneLoop) = -of oneLoop :=
  antipode_eq_neg_of_isPrimitiveElem isPrimitiveElem_of_oneLoop

@[simp, grind =] theorem takeuchiAntipode_of_oneLoop :
    Bialgebra.takeuchiAntipode R (QuantumLodayRonco R) (of (R := R) oneLoop) = -of oneLoop :=
  antipode_of_oneLoop

end HopfAlgebra
end QuantumLodayRonco
end Papers.arxiv_2109_09680
