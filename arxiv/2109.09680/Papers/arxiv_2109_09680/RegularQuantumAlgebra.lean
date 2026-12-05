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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Papers.arxiv_2109_09680.QuantumHopf

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.Tactic.Abel

/-!
# The Regular Quotient Algebra and Genus-0 Hopf Subalgebra

This module formalizes the regular quotient algebra $\mathcal{A}_{\mathrm{Reg}}^h$, Lemma 1
(nilpotency of $\oneloop$), the failure of the quantum coproduct $\Delta_h$ to descend to
$\mathcal{A}_{\mathrm{Reg}}^h$, the exact word-to-sum theorem for products of $\tree$ and
$\oneloop$, and the commutative genus-$0$ Hopf subalgebra $\mathcal{H}^0_{\mathrm{TopRec}} \cong
R[X]$ from Section 4.1 (*The sub-algebra of topological recursion*) of João N. Esteves,
*A Quantization of the Loday-Ronco Hopf Algebra* (`arXiv:2109.09680v2`), proved under standard Lean
axioms on canonical `Mathlib` and `PaperLib` algebra, quotient, ideal, and polynomial carriers.

## Main declarations

- **Support invariants and regular quotient**: `inOrderLoops_of_mem_support_of_mul_of`,
  `irregularIdeal`, `RegularQuantumAlgebra`, `toRegular`, `ofReg`, `treeReg`, `oneLoopReg`,
  `regularEquivFinsupp`, `regularCoeff`, `regularBasis`, `regularQuantumAlgebra_ext`.
- **Lemma 1 and coproduct obstruction on $\mathcal{A}_{\mathrm{Reg}}^h$**:
  `oneLoopReg_mul_self`, `isNilpotent_oneLoopReg`, `map_toRegular_comul_of_twoOneLoopOneIrreg`,
  `irregularIdeal_not_coideal`, `map_toRegular_comul_of_oneLoop_mul_self`,
  `not_exists_comul_algHom_on_regular`.
- **Word-to-sum theorem and genus-$0$ Hopf subalgebra**:
  `wordProduct`, `of_elementaryTree_pow`, `wordProduct_eq_sum`, `genusZeroHopfSubalgebra`,
  `polyToQuantum`, `polynomialEquivGenusZeroHopfSubalgebra`, `comul_mem_genusZeroHopfSubalgebra`,
  `antipode_of_elementaryTree_pow`, `antipode_mem_genusZeroHopfSubalgebra`,
  `genusZeroTopRecSubalgebra`, `polyToRegular`, `polynomialEquivGenusZeroTopRecSubalgebra`,
  `genusZeroTopRecSubalgebra_mul_comm`.

## Source correspondence

* `Loday-Ronco-quantum-revised-arxiv.tex`, Section 4.1 (lines 762–766):
  regular quotient algebra $\mathcal{A}_{\mathrm{Reg}}^h = k[Y^\infty]_h / \{\text{irreg.} \sim 0\}$
  (`irregularIdeal`, `RegularQuantumAlgebra`, `toRegular`, `regularEquivFinsupp`).
* Lemma 1 (lines 767–772): nilpotency of $\oneloop$ in $\mathcal{A}_{\mathrm{Reg}}^h$
  (`oneLoopReg_mul_self`, `isNilpotent_oneLoopReg`).
* Line 773: failure of $\Delta_h$ to define an algebra homomorphism on
  $\mathcal{A}_{\mathrm{Reg}}^h$
  (`map_toRegular_comul_of_twoOneLoopOneIrreg`, `map_toRegular_comul_of_oneLoop_mul_self`,
  `not_exists_comul_algHom_on_regular`).
* Lines 775–780: commutative genus-$0$ Hopf subalgebra $\mathcal{H}^0_{\mathrm{TopRec}} \cong k[X]$
  (`of_elementaryTree_pow`, `wordProduct_eq_sum`, `genusZeroHopfSubalgebra`,
  `genusZeroTopRecSubalgebra`, `polynomialEquivGenusZeroHopfSubalgebra`,
  `polynomialEquivGenusZeroTopRecSubalgebra`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_09680

open scoped TensorProduct
open BinaryTree QuantumLodayRonco

universe u

/-! ### 1. Support invariants, two-sided irregular ideal, and regular quotient algebra -/

section IrregularIdeal
variable {R : Type u} [CommSemiring R]

/-- Every loop graph in the support of `of g₁ * of g₂` has in-order loop word
`inOrderLoops g₁ ++ inOrderLoops g₂`. -/
theorem inOrderLoops_of_mem_support_of_mul_of {g₁ g₂ h : BinaryTree Bool}
    (hh : h ∈ (of (R := R) g₁ * of g₂).support) :
    inOrderLoops h = inOrderLoops g₁ ++ inOrderLoops g₂ :=
  inOrderLoops_of_coeff_of_mul_of_ne_zero (mem_support_iff.mp hh)

/-- Every loop graph in the support of `of g₁ * of g₂` has order `g₁.numNodes + g₂.numNodes`. -/
theorem numNodes_of_mem_support_of_mul_of {g₁ g₂ h : BinaryTree Bool}
    (hh : h ∈ (of (R := R) g₁ * of g₂).support) :
    h.numNodes = g₁.numNodes + g₂.numNodes := by
  have hw := inOrderLoops_of_mem_support_of_mul_of hh
  rw [← length_inOrderLoops, hw, List.length_append, length_inOrderLoops, length_inOrderLoops]

/-- Every loop graph in the support of `of g₁ * of g₂` has genus `loopGenus g₁ + loopGenus g₂`. -/
theorem loopGenus_of_mem_support_of_mul_of {g₁ g₂ h : BinaryTree Bool}
    (hh : h ∈ (of (R := R) g₁ * of g₂).support) :
    loopGenus h = loopGenus g₁ + loopGenus g₂ := by
  have hw := inOrderLoops_of_mem_support_of_mul_of hh
  rw [loopGenus_def, hw, List.count_append, ← loopGenus_def, ← loopGenus_def]

/-- If `g₁` is irregular, every graph in the support of `of g₁ * of g₂` is irregular. -/
theorem not_isRegularGraph_of_mem_support_of_mul_of_left {g₁ g₂ h : BinaryTree Bool}
    (hg₁ : ¬ IsRegularGraph g₁) (hh : h ∈ (of (R := R) g₁ * of g₂).support) :
    ¬ IsRegularGraph h := fun hreg ↦
  hg₁ ((isRegularGraph_of_coeff_of_mul_of_ne_zero (mem_support_iff.mp hh)).mp hreg).1

/-- If `g₂` is irregular, every graph in the support of `of g₁ * of g₂` is irregular. -/
theorem not_isRegularGraph_of_mem_support_of_mul_of_right {g₁ g₂ h : BinaryTree Bool}
    (hg₂ : ¬ IsRegularGraph g₂) (hh : h ∈ (of (R := R) g₁ * of g₂).support) :
    ¬ IsRegularGraph h := fun hreg ↦
  hg₂ ((isRegularGraph_of_coeff_of_mul_of_ne_zero (mem_support_iff.mp hh)).mp hreg).2.1

end IrregularIdeal

section RegularAlgebra
variable {R : Type u} [CommRing R]

variable (R) in
/-- The two-sided ideal of `QuantumLodayRonco R` spanned by all irregular loop graphs. -/
noncomputable def irregularIdeal : TwoSidedIdeal (QuantumLodayRonco R) :=
  TwoSidedIdeal.mk' (irregularSubmodule R : Set (QuantumLodayRonco R))
    (Submodule.zero_mem _)
    (fun hx hy ↦ Submodule.add_mem _ hx hy)
    (fun hx ↦ Submodule.neg_mem _ hx)
    (fun hy ↦ mul_mem_irregularSubmodule_left _ hy)
    (fun hx ↦ mul_mem_irregularSubmodule_right hx _)

@[simp, grind =] theorem mem_irregularIdeal_iff {x : QuantumLodayRonco R} :
    x ∈ irregularIdeal R ↔ x ∈ irregularSubmodule R :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ x

theorem mem_irregularIdeal_iff_coeff {x : QuantumLodayRonco R} :
    x ∈ irregularIdeal R ↔ ∀ g : BinaryTree Bool, IsRegularGraph g → coeff g x = 0 := by
  rw [mem_irregularIdeal_iff, mem_irregularSubmodule]

theorem of_mem_irregularIdeal {g : BinaryTree Bool} (hg : ¬ IsRegularGraph g) :
    of (R := R) g ∈ irregularIdeal R :=
  mem_irregularIdeal_iff.mpr (of_mem_irregularSubmodule hg)

variable (R) in
/-- The regular quotient algebra $\mathcal{A}_{\mathrm{Reg}}^h = k[Y^\infty]_h /
\{\text{irregular graphs}\}$. -/
abbrev RegularQuantumAlgebra : Type u := (irregularIdeal R).ringCon.Quotient

variable (R) in
/-- Canonical quotient `R`-algebra homomorphism `QuantumLodayRonco R →ₐ[R] RegularQuantumAlgebra R`
annihilating all irregular loop graphs. -/
noncomputable def toRegular : QuantumLodayRonco R →ₐ[R] RegularQuantumAlgebra R :=
  (irregularIdeal R).ringCon.mkₐ R

theorem toRegular_def : toRegular R = (irregularIdeal R).ringCon.mkₐ R := by rfl

theorem toRegular_surjective : Function.Surjective (toRegular R) :=
  (irregularIdeal R).ringCon.mkₐ_surjective

theorem toRegular_eq_iff {x y : QuantumLodayRonco R} :
    toRegular R x = toRegular R y ↔ x - y ∈ irregularIdeal R := by
  change (x : RegularQuantumAlgebra R) = (y : RegularQuantumAlgebra R) ↔ _
  rw [RingCon.eq, TwoSidedIdeal.rel_iff]

@[simp, grind =] theorem toRegular_eq_zero_iff {x : QuantumLodayRonco R} :
    toRegular R x = 0 ↔ x ∈ irregularIdeal R := by
  simpa using (toRegular_eq_iff (R := R) (x := x) (y := 0))

/-- Image of a basis loop graph `g` in the regular quotient algebra `RegularQuantumAlgebra R`. -/
noncomputable def ofReg (g : BinaryTree Bool) : RegularQuantumAlgebra R := toRegular R (of g)

theorem ofReg_def (g : BinaryTree Bool) : ofReg (R := R) g = toRegular R (of g) := by rfl

@[simp, grind =] theorem ofReg_nil : ofReg (R := R) .nil = 1 := by
  rw [ofReg_def, ← one_def, map_one]

/-- The image of the elementary genus-$0$ corolla $\tree$ in `RegularQuantumAlgebra R`. -/
noncomputable def treeReg : RegularQuantumAlgebra R := ofReg elementaryTree

/-- The image of the one-loop corolla $\oneloop$ in `RegularQuantumAlgebra R`. -/
noncomputable def oneLoopReg : RegularQuantumAlgebra R := ofReg oneLoop

theorem treeReg_def : treeReg (R := R) = ofReg elementaryTree := by rfl
theorem oneLoopReg_def : oneLoopReg (R := R) = ofReg oneLoop := by rfl

theorem ofReg_eq_zero_of_not_isRegular {g : BinaryTree Bool} (hg : ¬ IsRegularGraph g) :
    ofReg (R := R) g = 0 :=
  toRegular_eq_zero_iff.mpr (of_mem_irregularIdeal hg)

variable (R) in
private noncomputable def regularProjLinear :
    QuantumLodayRonco R →ₗ[R] ({g : BinaryTree Bool // IsRegularGraph g} →₀ R) :=
  liftLinear R fun g ↦
    if hg : IsRegularGraph g then Finsupp.single ⟨g, hg⟩ (1 : R) else 0

private lemma regularProjLinear_apply (x : QuantumLodayRonco R)
    (g : {g : BinaryTree Bool // IsRegularGraph g}) :
    regularProjLinear R x g = coeff g.1 x := by
  have h : (Finsupp.lapply g).comp (regularProjLinear R) = coeff g.1 := by
    refine linearMap_ext fun h ↦ ?_
    simp only [LinearMap.comp_apply, Finsupp.lapply_apply, regularProjLinear, liftLinear_of,
      coeff_of]
    split_ifs with hreg heq heq
    · rw [Finsupp.single_apply, ite_eq_left_iff.mpr (fun hne ↦ absurd (Subtype.ext heq) hne)]
    · rw [Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun heq' ↦ absurd (congrArg Subtype.val heq') heq)]
    · exact absurd (heq ▸ g.2) hreg
    · rfl
  exact LinearMap.congr_fun h x

private lemma regularProjLinear_eq_of_rel {x y : QuantumLodayRonco R}
    (hxy : (irregularIdeal R).ringCon x y) :
    regularProjLinear R x = regularProjLinear R y := by
  have hmem : x - y ∈ irregularIdeal R := (TwoSidedIdeal.rel_iff _ _ _).mp hxy
  ext g
  rw [regularProjLinear_apply, regularProjLinear_apply]
  have hzero : coeff g.1 (x - y) = 0 := mem_irregularIdeal_iff_coeff.mp hmem g.1 g.2
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

variable (R) in
/-- Canonical `R`-linear projection from `RegularQuantumAlgebra R` to finitely supported functions
on regular loop graphs. -/
noncomputable def toRegularFinsupp :
    RegularQuantumAlgebra R →ₗ[R] ({g : BinaryTree Bool // IsRegularGraph g} →₀ R) :=
  { toFun := fun q ↦ Quot.liftOn q (regularProjLinear R) (fun _ _ h ↦ regularProjLinear_eq_of_rel h)
    map_add' := fun q₁ q₂ ↦ Quot.inductionOn q₁ fun x ↦ Quot.inductionOn q₂ fun y ↦ by
      change regularProjLinear R (x + y) = regularProjLinear R x + regularProjLinear R y
      exact map_add (regularProjLinear R) x y
    map_smul' := fun r q ↦ Quot.inductionOn q fun x ↦ by
      change regularProjLinear R (r • x) = r • regularProjLinear R x
      exact map_smul (regularProjLinear R) r x }

variable (R) in
/-- Canonical `R`-linear section sending finitely supported functions on regular loop graphs into
`RegularQuantumAlgebra R`. -/
noncomputable def fromRegularFinsupp :
    ({g : BinaryTree Bool // IsRegularGraph g} →₀ R) →ₗ[R] RegularQuantumAlgebra R :=
  Finsupp.linearCombination R fun g : {g : BinaryTree Bool // IsRegularGraph g} ↦ ofReg g.1

private lemma toRegularFinsupp_toRegular (x : QuantumLodayRonco R) :
    toRegularFinsupp R (toRegular R x) = regularProjLinear R x := by rfl

@[simp, grind =] theorem fromRegularFinsupp_single
    (g : {g : BinaryTree Bool // IsRegularGraph g}) (r : R) :
    fromRegularFinsupp R (Finsupp.single g r) = r • ofReg g.1 := by
  simp [fromRegularFinsupp]

variable (R) in
/-- Canonical `R`-linear isomorphism between `RegularQuantumAlgebra R` and finitely supported
functions on regular loop graphs, establishing linear independence of all regular loop graphs. -/
noncomputable def regularEquivFinsupp :
    RegularQuantumAlgebra R ≃ₗ[R] ({g : BinaryTree Bool // IsRegularGraph g} →₀ R) :=
  LinearEquiv.ofLinearMap (toRegularFinsupp R) (fromRegularFinsupp R)
    (by
      refine Finsupp.lhom_ext' fun g ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
        fromRegularFinsupp_single, one_smul, ofReg_def, toRegularFinsupp_toRegular]
      ext h
      rw [regularProjLinear_apply, coeff_of, Finsupp.single_apply]
      by_cases hgh : g = h
      · subst hgh; simp
      · have hval : g.1 ≠ h.1 := fun hv ↦ hgh (Subtype.ext hv)
        simp [hgh, hval])
    (by
      apply LinearMap.ext
      intro q
      rcases toRegular_surjective (R := R) q with ⟨x, rfl⟩
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      induction x using QuantumLodayRonco.induction_on with
      | zero => simp
      | add u v ihu ihv => simp only [map_add, ihu, ihv]
      | smul_of g r =>
        simp only [map_smul, toRegularFinsupp_toRegular]
        congr 1
        simp only [regularProjLinear, liftLinear_of]
        split_ifs with hg
        · simp [ofReg_def]
        · rw [map_zero, ← ofReg_def, ofReg_eq_zero_of_not_isRegular hg])

@[simp, grind =] theorem regularEquivFinsupp_apply (q : RegularQuantumAlgebra R) :
    regularEquivFinsupp R q = toRegularFinsupp R q := by rfl

@[simp, grind =] theorem regularEquivFinsupp_symm_apply
    (f : {g : BinaryTree Bool // IsRegularGraph g} →₀ R) :
    (regularEquivFinsupp R).symm f = fromRegularFinsupp R f := by rfl

/-- Regular coordinate linear functional extracting the coefficient of a regular loop graph `g`
in `RegularQuantumAlgebra R`. -/
noncomputable def regularCoeff (g : BinaryTree Bool) (hg : IsRegularGraph g) :
    RegularQuantumAlgebra R →ₗ[R] R :=
  (Finsupp.lapply ⟨g, hg⟩).comp (toRegularFinsupp R)

@[simp, grind =] theorem regularCoeff_toRegular (g : BinaryTree Bool) (hg : IsRegularGraph g)
    (x : QuantumLodayRonco R) :
    regularCoeff g hg (toRegular R x) = coeff g x :=
  regularProjLinear_apply x ⟨g, hg⟩

@[simp, grind =] theorem regularCoeff_ofReg (g : BinaryTree Bool) (hg : IsRegularGraph g)
    (h : BinaryTree Bool) :
    regularCoeff (R := R) g hg (ofReg h) = if h = g then 1 else 0 := by
  rw [ofReg_def, regularCoeff_toRegular, coeff_of]

theorem regularCoeff_ofReg_self (g : BinaryTree Bool) (hg : IsRegularGraph g) :
    regularCoeff (R := R) g hg (ofReg g) = 1 := by simp

theorem regularCoeff_ofReg_ne {g h : BinaryTree Bool} (hg : IsRegularGraph g) (hne : h ≠ g) :
    regularCoeff (R := R) g hg (ofReg h) = 0 := by simp [hne]

/-- Extensionality for `RegularQuantumAlgebra R` via regular loop graph coordinates. -/
theorem regularQuantumAlgebra_ext {x y : RegularQuantumAlgebra R}
    (h : ∀ (g : BinaryTree Bool) (hg : IsRegularGraph g),
      regularCoeff g hg x = regularCoeff g hg y) : x = y := by
  apply (regularEquivFinsupp R).injective
  ext ⟨g, hg⟩
  exact h g hg

variable (R) in
/-- Canonical `R`-basis of `RegularQuantumAlgebra R` indexed by regular loop graphs. -/
noncomputable def regularBasis :
    Module.Basis {g : BinaryTree Bool // IsRegularGraph g} R (RegularQuantumAlgebra R) :=
  Module.Basis.ofRepr (regularEquivFinsupp R)

@[simp, grind =] theorem regularBasis_apply (g : {g : BinaryTree Bool // IsRegularGraph g}) :
    regularBasis R g = ofReg g.1 := by
  simp [regularBasis]

theorem ofReg_ne_zero [Nontrivial R] {g : BinaryTree Bool} (hg : IsRegularGraph g) :
    ofReg (R := R) g ≠ 0 := fun h ↦ one_ne_zero (α := R) <| by
  have hc := congrArg (regularCoeff g hg) h
  rwa [regularCoeff_ofReg_self, map_zero] at hc

theorem treeReg_ne_zero [Nontrivial R] : treeReg (R := R) ≠ 0 :=
  ofReg_ne_zero isRegularGraph_elementaryTree

theorem oneLoopReg_ne_zero [Nontrivial R] : oneLoopReg (R := R) ≠ 0 :=
  ofReg_ne_zero isRegularGraph_oneLoop

/-- `RegularQuantumAlgebra R` is nontrivial whenever `R` is nontrivial. -/
theorem regularQuantumAlgebra_nontrivial [Nontrivial R] : Nontrivial (RegularQuantumAlgebra R) :=
  ⟨⟨treeReg, 0, treeReg_ne_zero⟩⟩

/-! ### 2. Lemma 1 (nilpotency of `oneLoopReg`) and non-descent of the coproduct -/

/-- The square of $\oneloop$ vanishes in $\mathcal{A}_{\mathrm{Reg}}^h$:
$\oneloop \ast_h \oneloop = 0$. -/
@[simp, grind =] theorem oneLoopReg_mul_self :
    oneLoopReg (R := R) * oneLoopReg = 0 := by
  rw [oneLoopReg_def, ofReg_def, ← map_mul, of_oneLoop_mul_of_oneLoop, map_add, ← ofReg_def,
    ← ofReg_def, ofReg_eq_zero_of_not_isRegular not_isRegularGraph_twoOneLoopOneIrreg,
    ofReg_eq_zero_of_not_isRegular not_isRegularGraph_oneTwoLoopOneIrreg, add_zero]

@[simp, grind =] theorem oneLoopReg_sq : oneLoopReg (R := R) ^ 2 = 0 := by
  rw [sq, oneLoopReg_mul_self]

/-- Nilpotency of $\oneloop$ in $\mathcal{A}_{\mathrm{Reg}}^h$. -/
theorem isNilpotent_oneLoopReg : IsNilpotent (oneLoopReg (R := R)) :=
  ⟨2, oneLoopReg_sq⟩

/-- Image of $\Delta_h(\twoonelooponeirreg)$ in
$\mathcal{A}_{\mathrm{Reg}}^h \otimes_R \mathcal{A}_{\mathrm{Reg}}^h$ equals
$\oneloop \otimes \oneloop$, demonstrating that `irregularIdeal R` is not a coideal. -/
theorem map_toRegular_comul_of_twoOneLoopOneIrreg :
    (TensorProduct.map (toRegular R).toLinearMap (toRegular R).toLinearMap)
        (Coalgebra.comul (R := R) (of twoOneLoopOneIrreg)) =
      oneLoopReg ⊗ₜ[R] oneLoopReg := by
  rw [comul_of_twoOneLoopOneIrreg, map_add, map_add, TensorProduct.map_tmul,
    TensorProduct.map_tmul, TensorProduct.map_tmul]
  have hzero : (toRegular R).toLinearMap (of twoOneLoopOneIrreg) = 0 := by
    change ofReg twoOneLoopOneIrreg = 0
    exact ofReg_eq_zero_of_not_isRegular not_isRegularGraph_twoOneLoopOneIrreg
  simp [hzero, oneLoopReg_def, ofReg_def]

/-- Over any nontrivial commutative ring `R`, $\oneloop \otimes \oneloop \neq 0$ in
$\mathcal{A}_{\mathrm{Reg}}^h \otimes_R \mathcal{A}_{\mathrm{Reg}}^h$. -/
theorem oneLoopReg_tmul_oneLoopReg_ne_zero [Nontrivial R] :
    oneLoopReg (R := R) ⊗ₜ[R] oneLoopReg (R := R) ≠ 0 := by
  intro h
  let φ : RegularQuantumAlgebra R ⊗[R] RegularQuantumAlgebra R →ₗ[R] R :=
    TensorProduct.lift
      ((LinearMap.mul R R).comp (regularCoeff (R := R) oneLoop isRegularGraph_oneLoop) |>.compl₂
        (regularCoeff (R := R) oneLoop isRegularGraph_oneLoop))
  have hc := congrArg φ h
  simp only [φ, TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.mul_apply', oneLoopReg_def, regularCoeff_ofReg_self, mul_one, map_zero] at hc
  exact one_ne_zero hc

/-- The irregular ideal is not a coideal of `QuantumLodayRonco R` over any nontrivial `R`:
`of twoOneLoopOneIrreg ∈ irregularIdeal R`, yet its coproduct projects to the nonzero tensor
`oneLoopReg ⊗ₜ oneLoopReg`. -/
theorem irregularIdeal_not_coideal [Nontrivial R] :
    ∃ x ∈ irregularIdeal R,
      (TensorProduct.map (toRegular R).toLinearMap (toRegular R).toLinearMap)
          (Coalgebra.comul (R := R) x) ≠ 0 :=
  ⟨of twoOneLoopOneIrreg, of_mem_irregularIdeal not_isRegularGraph_twoOneLoopOneIrreg, by
    rw [map_toRegular_comul_of_twoOneLoopOneIrreg]
    exact oneLoopReg_tmul_oneLoopReg_ne_zero⟩

/-- Projection of $\Delta_h(\oneloop \ast_h \oneloop)$ into
$\mathcal{A}_{\mathrm{Reg}}^h \otimes_R \mathcal{A}_{\mathrm{Reg}}^h$ equals
$2 (\oneloop \otimes \oneloop)$. -/
theorem map_toRegular_comul_of_oneLoop_mul_self :
    (TensorProduct.map (toRegular R).toLinearMap (toRegular R).toLinearMap)
        (Coalgebra.comul (R := R) (of oneLoop * of oneLoop)) =
      (2 : R) • (oneLoopReg ⊗ₜ[R] oneLoopReg) := by
  rw [comul_mul_apply, comul_of_oneLoop, add_mul, mul_add, mul_add]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, map_add,
    TensorProduct.map_tmul]
  have hsq : (toRegular R).toLinearMap (of oneLoop * of oneLoop) = 0 := by
    change toRegular R (of oneLoop * of oneLoop) = 0
    rw [map_mul, ← ofReg_def, ← oneLoopReg_def, oneLoopReg_mul_self]
  simp only [hsq, TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]
  change oneLoopReg ⊗ₜ[R] oneLoopReg + oneLoopReg ⊗ₜ[R] oneLoopReg =
    (2 : R) • (oneLoopReg ⊗ₜ[R] oneLoopReg)
  rw [two_smul]

/-- Whenever `(2 : R) ≠ 0`, `2 • (oneLoopReg ⊗ₜ oneLoopReg) ≠ 0`. -/
theorem two_smul_oneLoopReg_tmul_ne_zero (h2 : (2 : R) ≠ 0) :
    (2 : R) • (oneLoopReg (R := R) ⊗ₜ[R] oneLoopReg (R := R)) ≠ 0 := by
  intro h
  let φ : RegularQuantumAlgebra R ⊗[R] RegularQuantumAlgebra R →ₗ[R] R :=
    TensorProduct.lift
      ((LinearMap.mul R R).comp (regularCoeff (R := R) oneLoop isRegularGraph_oneLoop) |>.compl₂
        (regularCoeff (R := R) oneLoop isRegularGraph_oneLoop))
  have hc := congrArg φ h
  simp only [φ, map_smul, TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.mul_apply', oneLoopReg_def, regularCoeff_ofReg_self, mul_one, smul_eq_mul,
    map_zero] at hc
  exact h2 hc

/-- Whenever `(2 : R) ≠ 0`, there is no `R`-algebra homomorphism
$\bar{\Delta} : \mathcal{A}_{\mathrm{Reg}}^h \to \mathcal{A}_{\mathrm{Reg}}^h \otimes_R
\mathcal{A}_{\mathrm{Reg}}^h$ on which $\oneloop$ remains primitive. -/
theorem not_exists_comul_algHom_on_regular (h2 : (2 : R) ≠ 0) :
    ¬ ∃ Δ : RegularQuantumAlgebra R →ₐ[R]
        RegularQuantumAlgebra R ⊗[R] RegularQuantumAlgebra R,
      Δ oneLoopReg = 1 ⊗ₜ[R] oneLoopReg + oneLoopReg ⊗ₜ[R] 1 := by
  rintro ⟨Δ, hΔ⟩
  have hzero : Δ (oneLoopReg * oneLoopReg) = 0 := by rw [oneLoopReg_mul_self, map_zero]
  rw [map_mul, hΔ, add_mul, mul_add, mul_add] at hzero
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, oneLoopReg_mul_self,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero] at hzero
  rw [← two_smul R] at hzero
  exact two_smul_oneLoopReg_tmul_ne_zero h2 hzero

end RegularAlgebra

/-! ### 3. Word-to-sum theorem and the genus-$0$ Hopf subalgebra
$\mathcal{H}^0_{\mathrm{TopRec}}$ -/

section WordToSum
variable {R : Type u} [CommSemiring R]

/-- Quantum product in `QuantumLodayRonco R` associated to a boolean word `w`, multiplying
`of elementaryTree` for `false` and `of oneLoop` for `true`. -/
noncomputable def wordProduct (w : List Bool) : QuantumLodayRonco R :=
  (w.map fun b ↦ of (R := R) (if b then oneLoop else elementaryTree)).prod

theorem wordProduct_def (w : List Bool) :
    wordProduct (R := R) w =
      (w.map fun b ↦ of (R := R) (if b then oneLoop else elementaryTree)).prod := by rfl

@[simp, grind =] theorem wordProduct_nil : wordProduct (R := R) [] = 1 := by
  simp [wordProduct_def]

@[grind =] theorem wordProduct_singleton_false :
    wordProduct (R := R) [false] = of elementaryTree := by
  simp [wordProduct_def]

@[grind =] theorem wordProduct_singleton_true :
    wordProduct (R := R) [true] = of oneLoop := by
  simp [wordProduct_def]

@[simp, grind =] theorem wordProduct_cons (b : Bool) (w : List Bool) :
    wordProduct (R := R) (b :: w) =
      of (if b then oneLoop else elementaryTree) * wordProduct w := by
  simp [wordProduct_def]

@[simp, grind =] theorem wordProduct_append (w₁ w₂ : List Bool) :
    wordProduct (R := R) (w₁ ++ w₂) = wordProduct w₁ * wordProduct w₂ := by
  simp [wordProduct_def]

@[simp, grind =] theorem wordProduct_replicate_false (n : ℕ) :
    wordProduct (R := R) (List.replicate n false) = of elementaryTree ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, pow_succ']

/-- `wordProduct w` lies in the homogeneous loop-word submodule `wordSubmodule R w`. -/
theorem wordProduct_mem_wordSubmodule (w : List Bool) :
    wordProduct (R := R) w ∈ wordSubmodule R w := by
  induction w with
  | nil =>
    rw [wordProduct_nil, one_def, ← inOrderLoops_nil]
    exact of_mem_wordSubmodule (R := R) .nil
  | cons b rest ih =>
    rw [wordProduct_cons]
    have hb : inOrderLoops (if b then oneLoop else elementaryTree) = [b] := by
      cases b <;> simp [oneLoop_def, elementaryTree_def, graftBridge_eq, graftPlain_eq]
    have hmem : of (R := R) (if b then oneLoop else elementaryTree) ∈ wordSubmodule R [b] := by
      rw [← hb]; exact of_mem_wordSubmodule _
    simpa using mul_mem_wordSubmodule hmem ih

@[simp, grind =] theorem underlyingAlgHom_wordProduct (w : List Bool) :
    underlyingAlgHom R (wordProduct w) = of elementaryTree ^ w.length := by
  induction w with
  | nil => simp
  | cons b rest ih =>
    rw [wordProduct_cons, map_mul, ih, List.length_cons, pow_succ']
    congr 1
    cases b <;> simp [oneLoop_def, elementaryTree_def]

private lemma sum_treesOfNumNodesEq_succ {M : Type*} [AddCommMonoid M]
    (n : ℕ) (f : BinaryTree Unit → M) :
    ∑ t ∈ BinaryTree.treesOfNumNodesEq (n + 1), f t =
      ∑ ij ∈ Finset.antidiagonal n,
        ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
          ∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, f (l △ r) := by
  rw [BinaryTree.treesOfNumNodesEq_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [BinaryTree.pairwiseNode, Finset.sum_map, Finset.sum_product]
    rfl
  · intro ij₁ _ ij₂ _ hne
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
    simp only [BinaryTree.pairwiseNode, Finset.mem_map, Finset.mem_product,
      BinaryTree.mem_treesOfNumNodesEq, Prod.exists] at ht₁ ht₂
    rcases ht₁ with ⟨l₁, r₁, ⟨hl₁, hr₁⟩, rfl⟩
    rcases ht₂ with ⟨l₂, r₂, ⟨hl₂, hr₂⟩, hEq⟩
    rcases BinaryTree.node.inj hEq with ⟨_, rfl, rfl⟩
    exact hne (Prod.ext (hl₁.symm.trans hl₂) (hr₁.symm.trans hr₂))

private lemma sum_embedTree_mul_elementaryTree (n : ℕ) :
    (∑ t ∈ BinaryTree.treesOfNumNodesEq n, of (R := R) (embedTree t)) * of elementaryTree =
      ∑ t ∈ BinaryTree.treesOfNumNodesEq (n + 1), of (R := R) (embedTree t) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      have h1 : BinaryTree.treesOfNumNodesEq 1 = {BinaryTree.corolla} := by
        ext t
        rw [BinaryTree.mem_treesOfNumNodesEq, Finset.mem_singleton]
        cases t with
        | nil => simp [BinaryTree.corolla_def]
        | node u l r =>
          cases u
          cases l <;> cases r <;> simp [BinaryTree.corolla_def]
      rw [BinaryTree.treesOfNumNodesEq_zero, h1, Finset.sum_singleton, Finset.sum_singleton,
        embedTree_nil, embedTree_corolla, of_nil_mul]
    | succ m =>
      have hnode : ∀ l r : BinaryTree Unit,
          of (R := R) (embedTree (l △ r)) * of elementaryTree =
            of (embedTree ((l △ r) △ .nil)) +
              plainGraftLin (of (embedTree l)) (of (embedTree r) * of elementaryTree) := by
        intro l r
        rw [embedTree_node, elementaryTree_def,
          of_graftPlain_mul_of_graftPlain (embedTree l) (embedTree r) .nil .nil, mul_of_nil,
          plainGraftLin_of, ← elementaryTree_def, ← embedTree_nil, ← embedTree_node,
          ← embedTree_node]
      rw [Finset.sum_mul]
      have hsplit : ∑ t ∈ BinaryTree.treesOfNumNodesEq (m + 1),
          of (R := R) (embedTree t) * of elementaryTree =
          (∑ t ∈ BinaryTree.treesOfNumNodesEq (m + 1),
            of (R := R) (embedTree (t △ .nil))) +
          ∑ ij ∈ Finset.antidiagonal m,
            ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
              plainGraftLin (of (R := R) (embedTree l))
                ((∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, of (R := R) (embedTree r)) *
                  of elementaryTree) := by
        rw [sum_treesOfNumNodesEq_succ m]
        simp_rw [hnode, Finset.sum_add_distrib]
        congr 1
        · exact (sum_treesOfNumNodesEq_succ m fun t ↦ of (R := R) (embedTree (t △ .nil))).symm
        · refine Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul, map_sum]
      rw [hsplit]
      have hih : ∑ ij ∈ Finset.antidiagonal m,
          ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
            plainGraftLin (of (R := R) (embedTree l))
              ((∑ r ∈ BinaryTree.treesOfNumNodesEq ij.2, of (R := R) (embedTree r)) *
                of elementaryTree) =
          ∑ ij ∈ Finset.antidiagonal m,
            ∑ l ∈ BinaryTree.treesOfNumNodesEq ij.1,
              ∑ r ∈ BinaryTree.treesOfNumNodesEq (ij.2 + 1),
                of (R := R) (embedTree (l △ r)) := by
        refine Finset.sum_congr rfl fun ij hij ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        have hlt : ij.2 < m + 1 := by
          have := Finset.mem_antidiagonal.mp hij
          omega
        rw [ih ij.2 hlt, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [plainGraftLin_of, ← embedTree_node]
      rw [hih, sum_treesOfNumNodesEq_succ (m + 1)]
      have hanti : Finset.antidiagonal (m + 1) =
          insert (m + 1, 0) ((Finset.antidiagonal m).image fun ij ↦ (ij.1, ij.2 + 1)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq,
          Prod.exists]
        constructor
        · intro h
          cases b with
          | zero => left; exact ⟨by omega, rfl⟩
          | succ b' => right; exact ⟨a, b', by omega, rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨a', b', h', rfl, rfl⟩) <;> omega
      rw [hanti, Finset.sum_insert]
      · congr 1
        · simp [BinaryTree.treesOfNumNodesEq_zero]
        · rw [Finset.sum_image]
          intro ij₁ _ ij₂ _ h
          exact Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)
      · simp

/-- Genus-$0$ power formula: $\tree^n$ in `QuantumLodayRonco R` is the sum of all planar binary
trees with `n` internal vertices. -/
theorem of_elementaryTree_pow (n : ℕ) :
    of (R := R) elementaryTree ^ n =
      ∑ t ∈ BinaryTree.treesOfNumNodesEq n, of (R := R) (embedTree t) := by
  induction n with
  | zero => simp [BinaryTree.treesOfNumNodesEq_zero, one_def]
  | succ n ih => rw [pow_succ, ih, sum_embedTree_mul_elementaryTree]

/-- Exact word-to-sum theorem in `QuantumLodayRonco R`: the quantum product `wordProduct w` equals
the sum of all planar binary trees of order `w.length` colored by the loop word `w`. -/
theorem wordProduct_eq_sum (w : List Bool) :
    wordProduct (R := R) w =
      ∑ t ∈ BinaryTree.treesOfNumNodesEq w.length, of (R := R) (colorTree t w) := by
  have hrec := recolorLinear_underlyingAlgHom_of_mem_wordSubmodule
    (wordProduct_mem_wordSubmodule (R := R) w)
  rw [← hrec, underlyingAlgHom_wordProduct, of_elementaryTree_pow, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [recolorLinear_of, underlyingTree_embedTree]

variable (R) in
/-- The genus-$0$ Hopf subalgebra $\mathcal{H}^0_{\mathrm{TopRec}}$ inside `QuantumLodayRonco R`,
generated by the elementary corolla $\tree$. -/
noncomputable def genusZeroHopfSubalgebra :
    Subalgebra R (QuantumLodayRonco R) :=
  Algebra.adjoin R {of (R := R) elementaryTree}

theorem genusZeroHopfSubalgebra_def :
    genusZeroHopfSubalgebra R = Algebra.adjoin R {of (R := R) elementaryTree} := by rfl

variable (R) in
/-- Evaluation homomorphism `R[X] →ₐ[R] QuantumLodayRonco R` sending `X ↦ of elementaryTree`. -/
noncomputable def polyToQuantum :
    Polynomial R →ₐ[R] QuantumLodayRonco R :=
  Polynomial.aeval (of (R := R) elementaryTree)

theorem polyToQuantum_X : polyToQuantum R Polynomial.X = of elementaryTree :=
  Polynomial.aeval_X _

theorem coeff_embedTree_leftComb_polyToQuantum (p : Polynomial R) (n : ℕ) :
    coeff (embedTree (BinaryTree.leftComb n)) (polyToQuantum R p) = p.coeff n := by
  rw [polyToQuantum, Polynomial.aeval_eq_sum_range, map_sum]
  by_cases hn : n < p.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · rw [map_smul, of_elementaryTree_pow, map_sum, Finset.sum_eq_single (BinaryTree.leftComb n)]
      · simp
      · intro t _ hne
        exact coeff_of_ne (fun h ↦ hne (embedTree_injective h))
      · intro hnot
        exact (hnot (BinaryTree.mem_treesOfNumNodesEq.mpr (BinaryTree.numNodes_leftComb n))).elim
    · intro k _ hkn
      rw [map_smul, of_elementaryTree_pow, map_sum, Finset.sum_eq_zero, smul_zero]
      intro t ht
      refine coeff_of_ne fun heq ↦ hkn ?_
      have hnodes := congrArg BinaryTree.numNodes heq
      rw [numNodes_embedTree, numNodes_embedTree, BinaryTree.mem_treesOfNumNodesEq.mp ht,
        BinaryTree.numNodes_leftComb] at hnodes
      exact hnodes
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hn)).elim
  · rw [Finset.sum_eq_zero]
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_of_succ_le (Nat.le_of_not_lt hn))).symm
    · intro k hk
      rw [map_smul, of_elementaryTree_pow, map_sum, Finset.sum_eq_zero, smul_zero]
      intro t ht
      refine coeff_of_ne fun heq ↦ ?_
      have hnodes := congrArg BinaryTree.numNodes heq
      rw [numNodes_embedTree, numNodes_embedTree, BinaryTree.mem_treesOfNumNodesEq.mp ht,
        BinaryTree.numNodes_leftComb] at hnodes
      have hklt : k < p.natDegree + 1 := Finset.mem_range.mp hk
      omega

theorem polyToQuantum_injective : Function.Injective (polyToQuantum R) := by
  intro p q hpq
  ext n
  rw [← coeff_embedTree_leftComb_polyToQuantum p n, ← coeff_embedTree_leftComb_polyToQuantum q n,
    hpq]

theorem polyToQuantum_range : (polyToQuantum R).range = genusZeroHopfSubalgebra R := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    change Polynomial.aeval (of (R := R) elementaryTree) p ∈ genusZeroHopfSubalgebra R
    rw [Polynomial.aeval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun k _ ↦
      Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) k) _
  · rw [genusZeroHopfSubalgebra_def, Algebra.adjoin_le_iff]
    rintro _ rfl
    exact ⟨Polynomial.X, polyToQuantum_X⟩

variable (R) in
/-- Canonical `R`-algebra isomorphism $R[X] \cong \mathcal{H}^0_{\mathrm{TopRec}} \subset
k[Y^\infty]_h$ sending $X \mapsto \tree$. -/
noncomputable def polynomialEquivGenusZeroHopfSubalgebra :
    Polynomial R ≃ₐ[R] genusZeroHopfSubalgebra R :=
  AlgEquiv.ofBijective
    ((polyToQuantum R).codRestrict (genusZeroHopfSubalgebra R) fun p ↦ by
      rw [← polyToQuantum_range]; exact ⟨p, rfl⟩)
    ⟨fun p q h ↦ polyToQuantum_injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      rw [← polyToQuantum_range] at hy
      rcases hy with ⟨p, rfl⟩
      exact ⟨p, rfl⟩⟩

@[simp, grind =] theorem polynomialEquivGenusZeroHopfSubalgebra_apply (p : Polynomial R) :
    (polynomialEquivGenusZeroHopfSubalgebra R p : QuantumLodayRonco R) =
      polyToQuantum R p := by rfl

@[grind =] theorem polynomialEquivGenusZeroHopfSubalgebra_X :
    (polynomialEquivGenusZeroHopfSubalgebra R Polynomial.X : QuantumLodayRonco R) =
      of elementaryTree :=
  polyToQuantum_X

/-- The genus-$0$ subalgebra $\mathcal{H}^0_{\mathrm{TopRec}}$ in `QuantumLodayRonco R` is
closed under the quantum coproduct $\Delta_h$. -/
theorem comul_mem_genusZeroHopfSubalgebra {x : QuantumLodayRonco R}
    (hx : x ∈ genusZeroHopfSubalgebra R) :
    Coalgebra.comul (R := R) x ∈
      LinearMap.range (TensorProduct.map (genusZeroHopfSubalgebra R).val.toLinearMap
        (genusZeroHopfSubalgebra R).val.toLinearMap) := by
  let ι := (genusZeroHopfSubalgebra R).val
  let Φ : (genusZeroHopfSubalgebra R ⊗[R] genusZeroHopfSubalgebra R) →ₐ[R]
      (QuantumLodayRonco R ⊗[R] QuantumLodayRonco R) :=
    Algebra.TensorProduct.map ι ι
  have hle : Algebra.adjoin R {of (R := R) elementaryTree} ≤
      Φ.range.comap (Bialgebra.comulAlgHom R _) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ rfl
    change Coalgebra.comul (R := R) (of (R := R) elementaryTree) ∈ Φ.range
    rw [comul_of_elementaryTree]
    refine ⟨1 ⊗ₜ[R] ⟨of elementaryTree, Algebra.subset_adjoin rfl⟩ +
      ⟨of elementaryTree, Algebra.subset_adjoin rfl⟩ ⊗ₜ[R] 1, ?_⟩
    simp [Φ, ι]
  have hx' : x ∈ Algebra.adjoin R {of (R := R) elementaryTree} := by
    rwa [← genusZeroHopfSubalgebra_def]
  rcases hle hx' with ⟨t, ht⟩
  exact ⟨t, ht⟩

end WordToSum

section GenusZeroRing
variable {R : Type u} [CommRing R]

/-- Action of the Hopf algebra antipode on powers of the elementary corolla:
$S(\tree^n) = (-\tree)^n$. -/
theorem antipode_of_elementaryTree_pow (n : ℕ) :
    HopfAlgebra.antipode R (of (R := R) elementaryTree ^ n) = (-of elementaryTree) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, HopfAlgebra.antipode_one]
  | succ n ih =>
    rw [pow_succ, HopfAlgebra.antipode_mul_antidistrib, antipode_of_elementaryTree, ih, pow_succ']

/-- The genus-$0$ subalgebra $\mathcal{H}^0_{\mathrm{TopRec}}$ in `QuantumLodayRonco R` is
closed under the Hopf algebra antipode. -/
theorem antipode_mem_genusZeroHopfSubalgebra {x : QuantumLodayRonco R}
    (hx : x ∈ genusZeroHopfSubalgebra R) :
    HopfAlgebra.antipode R x ∈ genusZeroHopfSubalgebra R := by
  rw [← polyToQuantum_range] at hx
  rcases hx with ⟨p, rfl⟩
  change HopfAlgebra.antipode R (Polynomial.aeval (of (R := R) elementaryTree) p) ∈
    genusZeroHopfSubalgebra R
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  refine Subalgebra.sum_mem _ fun k _ ↦ ?_
  rw [map_smul, antipode_of_elementaryTree_pow]
  refine Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ ?_) k) _
  exact Algebra.subset_adjoin rfl

variable (R) in
/-- The genus-$0$ subalgebra $\mathcal{H}^0_{\mathrm{TopRec}} \subset \mathcal{A}_{\mathrm{Reg}}^h$
generated by `treeReg`. -/
noncomputable def genusZeroTopRecSubalgebra :
    Subalgebra R (RegularQuantumAlgebra R) :=
  Algebra.adjoin R {treeReg (R := R)}

theorem genusZeroTopRecSubalgebra_def :
    genusZeroTopRecSubalgebra R = Algebra.adjoin R {treeReg (R := R)} := by rfl

variable (R) in
/-- Evaluation homomorphism `R[X] →ₐ[R] RegularQuantumAlgebra R` sending `X ↦ treeReg`. -/
noncomputable def polyToRegular :
    Polynomial R →ₐ[R] RegularQuantumAlgebra R :=
  Polynomial.aeval (treeReg (R := R))

theorem polyToRegular_eq_comp :
    polyToRegular R = (toRegular R).comp (polyToQuantum R) := by
  ext
  simp [polyToRegular, polyToQuantum, treeReg_def, ofReg_def]

theorem polyToRegular_X : polyToRegular R Polynomial.X = treeReg :=
  Polynomial.aeval_X _

theorem regularCoeff_embedTree_leftComb_polyToRegular (p : Polynomial R) (n : ℕ) :
    regularCoeff (embedTree (BinaryTree.leftComb n)) (isRegularGraph_embedTree _)
        (polyToRegular R p) = p.coeff n := by
  rw [polyToRegular_eq_comp, AlgHom.comp_apply, regularCoeff_toRegular,
    coeff_embedTree_leftComb_polyToQuantum]

theorem polyToRegular_injective : Function.Injective (polyToRegular R) := by
  intro p q hpq
  ext n
  rw [← regularCoeff_embedTree_leftComb_polyToRegular p n,
    ← regularCoeff_embedTree_leftComb_polyToRegular q n, hpq]

theorem polyToRegular_range : (polyToRegular R).range = genusZeroTopRecSubalgebra R := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    change Polynomial.aeval (treeReg (R := R)) p ∈ genusZeroTopRecSubalgebra R
    rw [Polynomial.aeval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun k _ ↦
      Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) k) _
  · rw [genusZeroTopRecSubalgebra_def, Algebra.adjoin_le_iff]
    rintro _ rfl
    exact ⟨Polynomial.X, polyToRegular_X⟩

variable (R) in
/-- Canonical `R`-algebra isomorphism $R[X] \cong \mathcal{H}^0_{\mathrm{TopRec}} \subset
\mathcal{A}_{\mathrm{Reg}}^h$ sending $X \mapsto \tree$. -/
noncomputable def polynomialEquivGenusZeroTopRecSubalgebra :
    Polynomial R ≃ₐ[R] genusZeroTopRecSubalgebra R :=
  AlgEquiv.ofBijective
    ((polyToRegular R).codRestrict (genusZeroTopRecSubalgebra R) fun p ↦ by
      rw [← polyToRegular_range]; exact ⟨p, rfl⟩)
    ⟨fun p q h ↦ polyToRegular_injective (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      rw [← polyToRegular_range] at hy
      rcases hy with ⟨p, rfl⟩
      exact ⟨p, rfl⟩⟩

@[simp, grind =] theorem polynomialEquivGenusZeroTopRecSubalgebra_apply (p : Polynomial R) :
    (polynomialEquivGenusZeroTopRecSubalgebra R p : RegularQuantumAlgebra R) =
      polyToRegular R p := by rfl

@[grind =] theorem polynomialEquivGenusZeroTopRecSubalgebra_X :
    (polynomialEquivGenusZeroTopRecSubalgebra R Polynomial.X : RegularQuantumAlgebra R) =
      treeReg :=
  polyToRegular_X

/-- The genus-$0$ subalgebra $\mathcal{H}^0_{\mathrm{TopRec}} \subset \mathcal{A}_{\mathrm{Reg}}^h$
is commutative. -/
theorem genusZeroTopRecSubalgebra_mul_comm (x y : genusZeroTopRecSubalgebra R) :
    x * y = y * x := by
  obtain ⟨p, rfl⟩ := (polynomialEquivGenusZeroTopRecSubalgebra R).surjective x
  obtain ⟨q, rfl⟩ := (polynomialEquivGenusZeroTopRecSubalgebra R).surjective y
  rw [← map_mul, mul_comm, map_mul]

end GenusZeroRing

end Papers.arxiv_2109_09680
