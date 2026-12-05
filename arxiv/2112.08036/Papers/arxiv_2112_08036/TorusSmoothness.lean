module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarjick Bakshi, "Smooth torus quotients of
   Richardson varieties in the Grassmannian", arXiv:2112.08036,
   https://arxiv.org/abs/2112.08036, DOI: https://doi.org/10.1142/s0219498825501245. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_08036.TorusAction
public import PaperLib.AlgebraicGeometry.RegularLocus.Morphism
public import PaperLib.AlgebraicGeometry.RegularLocus.Smooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper

import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Smoothness Criterion for Torus Quotients in Coprime Grassmannians

Smoothness criterion for projective GIT quotients by `T = SLDiagTorus K n ≤ SL_n(K)` acting on any
torus-weight-homogeneous closed subscheme `X = Proj (K[p_I] ⧸ J)` of `Gr(k, n)` when `1 ≤ k < n`
and `Nat.Coprime k n`: Plücker-exchange support-graph connectedness, Tucker-theorem invariant
monomial and Laurent chart trivialization, finite presentation and smoothness of the GIT quotient
map, and `Smooth (Y ⟶ Spec K) ↔ X^{ss} ⊆ X_{reg}`.

## Main declarations

- `torusQuotientToSpec`, `awayι_torusQuotientToSpec`, `partialMap_torusQuotientToSpec`
- `pluckerSupportAtPoint`, `swapPluckerElem`, `bipartiteExchangeGraph`, `pluckerRootVec`
- `exists_tInvariant_monomial_of_semistable_point`, `locallyOfFinitePresentation_torusQuotient`
- `smooth_torusQuotient_partialMap`, `smooth_and_surjective_torusQuotient_map`
- `smooth_torusQuotient_iff_semistable_subset_regularLocus`,
  `smooth_torusQuotient_iff_gitSemistableOpens_subset_regularLocus`

## Source correspondence

- Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the Grassmannian*
  (`arXiv:2112.08036`), Section 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08036

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u

/-! ### Section 1: Structural morphism of the torus GIT quotient -/

section StructureMorphism

/-- Canonical structural morphism `Proj ((torusInvariantsSubalgebra hJ).grading
(pluckerTotalGrading K k n J)) ⟶ Spec (.of K)` to the base spectrum. -/
@[expose]
noncomputable def torusQuotientToSpec {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    Proj ((torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J)) ⟶ Spec (.of K) :=
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  Proj.toSpecCoeff ((torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J))

/-- Definitional factorization of `torusQuotientToSpec` through `Proj.toSpecZero`. -/
theorem torusQuotientToSpec_def {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    torusQuotientToSpec hk hJ =
      Proj.toSpecZero ((torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K
          (((torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J)) 0))) :=
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  Proj.toSpecCoeff_def _

/-- Restriction of `torusQuotientToSpec` to a standard affine chart `D_+(h)` is `Spec.map` of
`algebraMap K (Away (AT.grading 𝒜) h)`. -/
@[reassoc (attr := simp)]
theorem awayι_torusQuotientToSpec {K : Type u} [CommRing K] {k n d : ℕ} (hk : 0 < k)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (h : torusInvariantsSubalgebra hJ)
    (hh_deg : h ∈ (torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J) d)
    (hd : 0 < d) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    Proj.awayι ((torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J)) h hh_deg hd ≫
        torusQuotientToSpec hk hJ =
      Spec.map (CommRingCat.ofHom (algebraMap K
        (Away ((torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J)) h))) :=
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  Proj.awayι_toSpecCoeff _ hh_deg hd

/-- `Proj.partialMap` of the invariant subalgebra inclusion commutes with structural morphisms to
`Spec (.of K)`. -/
@[reassoc (attr := simp)]
theorem partialMap_torusQuotientToSpec {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    let F := ((torusInvariantsSubalgebra hJ).gradedVal
      (pluckerTotalGrading K k n J)).toGradedRingHom
    Proj.partialMap F ≫ torusQuotientToSpec hk hJ =
      (Proj.domainOpen F).ι ≫ Proj.toSpecCoeff (pluckerTotalGrading K k n J) := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  rw [torusQuotientToSpec_def, Proj.partialMap_toSpecZero_assoc, Proj.toSpecCoeff_def,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 3
  ext r
  have hcoe := congrFun
    (Subalgebra.coe_gradedVal (torusInvariantsSubalgebra hJ) (pluckerTotalGrading K k n J))
    (algebraMap K ((torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J) 0) r).1
  change ((((torusInvariantsSubalgebra hJ).gradedVal
      (pluckerTotalGrading K k n J)).toGradedRingHom.gradedZeroRingHom
        (algebraMap K ((torusInvariantsSubalgebra hJ).grading
          (pluckerTotalGrading K k n J) 0) r)) :
      MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) =
    (algebraMap K (pluckerTotalGrading K k n J 0) r :
      MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
  have hlhs : ((((torusInvariantsSubalgebra hJ).gradedVal
      (pluckerTotalGrading K k n J)).toGradedRingHom.gradedZeroRingHom
        (algebraMap K ((torusInvariantsSubalgebra hJ).grading
          (pluckerTotalGrading K k n J) 0) r)) :
      MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) =
      ((torusInvariantsSubalgebra hJ).gradedVal (pluckerTotalGrading K k n J))
        (algebraMap K ((torusInvariantsSubalgebra hJ).grading
          (pluckerTotalGrading K k n J) 0) r).1 := rfl
  rw [hlhs, hcoe, SetLike.GradeZero.coe_algebraMap, SetLike.GradeZero.coe_algebraMap]
  rfl

end StructureMorphism

/-! ### Section 2: Support set, Plücker exchange, and bipartite support graph -/

section SupportAndExchange

/-- The finset of Plücker indices `I : Set.powersetCard (Fin n) k` whose Plücker coordinate
`Ideal.Quotient.mk J (MvPolynomial.X I)` does not vanish at
`x : Proj (pluckerTotalGrading K k n J)`. -/
noncomputable def pluckerSupportAtPoint {K : Type u} [CommRing K] {k n : ℕ}
    (J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K))
    [GradedAlgebra (pluckerTotalGrading K k n J)]
    (x : Proj (pluckerTotalGrading K k n J)) :
    Finset (Set.powersetCard (Fin n) k) := by
  classical
  exact Finset.univ.filter fun I ↦ Ideal.Quotient.mk J (MvPolynomial.X I) ∉ x.asHomogeneousIdeal

@[simp, grind =]
theorem mem_pluckerSupportAtPoint_iff {K : Type u} [CommRing K] {k n : ℕ}
    (J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K))
    [GradedAlgebra (pluckerTotalGrading K k n J)]
    (x : Proj (pluckerTotalGrading K k n J))
    (I : Set.powersetCard (Fin n) k) :
    I ∈ pluckerSupportAtPoint J x ↔
      Ideal.Quotient.mk J (MvPolynomial.X I) ∉ x.asHomogeneousIdeal := by
  classical
  simp [pluckerSupportAtPoint]

/-- Replace `p ∈ I` by `q ∉ I` in `I : Set.powersetCard (Fin n) k`. -/
@[expose]
def swapPluckerElem {k n : ℕ} (I : Set.powersetCard (Fin n) k) {p q : Fin n}
    (hp : p ∈ (I : Finset (Fin n))) (hq : q ∉ (I : Finset (Fin n))) :
    Set.powersetCard (Fin n) k :=
  ⟨insert q ((I : Finset (Fin n)).erase p), by
    rw [Set.powersetCard.mem_iff,
      Finset.card_insert_of_notMem (fun h ↦ hq (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hp, Set.powersetCard.card_eq I]
    have hpos : 0 < (I : Finset (Fin n)).card := Finset.card_pos.mpr ⟨p, hp⟩
    rw [Set.powersetCard.card_eq I] at hpos
    omega⟩

@[simp, grind =]
theorem coe_swapPluckerElem {k n : ℕ} (I : Set.powersetCard (Fin n) k) {p q : Fin n}
    (hp : p ∈ (I : Finset (Fin n))) (hq : q ∉ (I : Finset (Fin n))) :
    ((swapPluckerElem I hp hq : Set.powersetCard (Fin n) k) : Finset (Fin n)) =
      insert q ((I : Finset (Fin n)).erase p) := rfl

/-- Weight shift under `swapPluckerElem`: replacing `p` by `q` changes `pluckerVarWeight` by
`rootEdge p q`. -/
theorem pluckerVarWeight_swapPluckerElem {k n : ℕ} (I : Set.powersetCard (Fin n) k) {p q : Fin n}
    (hp : p ∈ (I : Finset (Fin n))) (hq : q ∉ (I : Finset (Fin n))) (j : Fin n) :
    (pluckerVarWeight (swapPluckerElem I hp hq) j : ℤ) - (pluckerVarWeight I j : ℤ) =
      (rootEdge p q).1 j := by
  have hpq : p ≠ q := fun h ↦ hq (h ▸ hp)
  rw [pluckerVarWeight_def, pluckerVarWeight_def, coe_swapPluckerElem, rootEdge_val]
  by_cases hjq : j = q
  · subst hjq; simp [hq, hpq.symm]
  · by_cases hjp : j = p
    · subst hjp; simp [hp, hjq]
    · simp [hjq, hjp, Finset.mem_insert, Finset.mem_erase]

/-- Bipartite single-exchange graph on `Fin n` associated to a family `E` of `k`-element subsets
and a base subset `I₀`: vertices `a` and `b` are adjacent iff one lies in `I₀`, the other outside
`I₀`, and swapping them in `I₀` produces a member of `E`. -/
@[expose]
def bipartiteExchangeGraph {k n : ℕ} (E : Finset (Set.powersetCard (Fin n) k))
    (I₀ : Set.powersetCard (Fin n) k) : SimpleGraph (Fin n) where
  Adj a b :=
    (∃ (ha : a ∈ (I₀ : Finset (Fin n))) (hb : b ∉ (I₀ : Finset (Fin n))),
      swapPluckerElem I₀ ha hb ∈ E) ∨
    (∃ (hb : b ∈ (I₀ : Finset (Fin n))) (ha : a ∉ (I₀ : Finset (Fin n))),
      swapPluckerElem I₀ hb ha ∈ E)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun a h ↦ by rcases h with ⟨ha, hna, -⟩ | ⟨ha, hna, -⟩ <;> exact hna ha⟩

@[simp, grind =]
theorem bipartiteExchangeGraph_adj {k n : ℕ} (E : Finset (Set.powersetCard (Fin n) k))
    (I₀ : Set.powersetCard (Fin n) k) (a b : Fin n) :
    (bipartiteExchangeGraph E I₀).Adj a b ↔
      (∃ (ha : a ∈ (I₀ : Finset (Fin n))) (hb : b ∉ (I₀ : Finset (Fin n))),
        swapPluckerElem I₀ ha hb ∈ E) ∨
      (∃ (hb : b ∈ (I₀ : Finset (Fin n))) (ha : a ∉ (I₀ : Finset (Fin n))),
        swapPluckerElem I₀ hb ha ∈ E) := Iff.rfl

/-- Centered Plücker weight vector `(j ↦ n * pluckerVarWeight I j - k)` in `RootLattice n`. -/
@[expose]
def pluckerRootVec {k n : ℕ} (I : Set.powersetCard (Fin n) k) : RootLattice n :=
  ⟨fun j : Fin n ↦ (n : ℤ) * (pluckerVarWeight I j : ℤ) - (k : ℤ), by
    have hsum : ∑ j : Fin n, (pluckerVarWeight I j : ℤ) = (k : ℤ) := by
      exact_mod_cast sum_pluckerVarWeight I
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_comm]⟩

@[simp, grind =]
theorem pluckerRootVec_apply {k n : ℕ} (I : Set.powersetCard (Fin n) k) (j : Fin n) :
    (pluckerRootVec I).1 j = (n : ℤ) * (pluckerVarWeight I j : ℤ) - (k : ℤ) := rfl

theorem pluckerRootVec_swapPluckerElem {k n : ℕ} (I : Set.powersetCard (Fin n) k) {p q : Fin n}
    (hp : p ∈ (I : Finset (Fin n))) (hq : q ∉ (I : Finset (Fin n))) :
    pluckerRootVec (swapPluckerElem I hp hq) = pluckerRootVec I + (n : ℤ) • rootEdge p q := by
  ext j
  simp only [pluckerRootVec_apply, rootLattice_add_val, rootLattice_zsmul_val]
  have h := congrArg ((n : ℤ) * ·) (pluckerVarWeight_swapPluckerElem I hp hq j)
  rw [mul_sub] at h
  linarith

/-- Helper: injectivity of `Fin.snoc` when the appended element is outside the range. -/
private theorem snoc_injective_of_notMem {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    {x : Fin n} (hx : x ∉ Set.range f) :
    Function.Injective (Fin.snoc (α := fun _ ↦ Fin n) f x) := by
  intro i j hij
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · simp only [Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (hf hij)
  · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij; exact absurd ⟨i', hij⟩ hx
  · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij; exact absurd ⟨j', hij.symm⟩ hx
  · rfl

/-- Helper: if `g : Fin k → Fin n` is injective and `Ideal.Quotient.mk J (signedPluckerVar K g) ∉ P`
for an ideal `P`, then `Ideal.Quotient.mk J (X I) ∉ P` where `I` has underlying finset `range g`. -/
private theorem mk_X_notMem_of_signedPluckerVar_notMem {K : Type u} [CommRing K] {m n : ℕ}
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) (m + 1)) K)}
    {P : Ideal (MvPolynomial (Set.powersetCard (Fin n) (m + 1)) K ⧸ J)}
    {g : Fin (m + 1) → Fin n} (hg : Function.Injective g)
    {I : Set.powersetCard (Fin n) (m + 1)}
    (hI : ∀ x : Fin n, x ∈ (I : Finset (Fin n)) ↔ x ∈ Set.range g)
    (hnot : Ideal.Quotient.mk J (Module.Grassmannian.signedPluckerVar K g) ∉ P) :
    Ideal.Quotient.mk J (MvPolynomial.X I) ∉ P := by
  intro hmem
  apply hnot
  have hI_eq : Set.powersetCard.ofFinEmb (m + 1) (Fin n) ⟨g, hg⟩ = I :=
    SetLike.ext fun x ↦ by
      rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range, ← Set.powersetCard.mem_coe_iff, hI]
      rfl
  rw [Module.Grassmannian.signedPluckerVar_def, dite_eq_left_of_eq_true (eq_true hg), hI_eq,
    map_zsmul]
  exact P.toAddSubgroup.zsmul_mem hmem _

/-- **Plücker exchange property of `pluckerSupportAtPoint`.** Whenever `pluckerIdealNat K n k ≤ J`,
`I₁, I₂ ∈ pluckerSupportAtPoint J x`, and `p ∈ I₁ \ I₂`, there exists `q ∈ I₂ \ I₁` such that both
`swapPluckerElem I₁ hp hq` and `swapPluckerElem I₂ hq' hp'` belong to `pluckerSupportAtPoint J x`.
-/
private theorem exists_swap_mem_pluckerSupportAtPoint {K : Type u} [CommRing K] {k n : ℕ}
    (hk : 0 < k) {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    [GradedAlgebra (pluckerTotalGrading K k n J)]
    (hPluck : pluckerIdealNat K n k ≤ J)
    (x : Proj (pluckerTotalGrading K k n J))
    {I₁ I₂ : Set.powersetCard (Fin n) k}
    (hI₁ : I₁ ∈ pluckerSupportAtPoint J x)
    (hI₂ : I₂ ∈ pluckerSupportAtPoint J x)
    {p : Fin n} (hp₁ : p ∈ (I₁ : Finset (Fin n))) (hp₂ : p ∉ (I₂ : Finset (Fin n))) :
    ∃ (q : Fin n) (hq₂ : q ∈ (I₂ : Finset (Fin n))) (hq₁ : q ∉ (I₁ : Finset (Fin n))),
      swapPluckerElem I₁ hp₁ hq₁ ∈ pluckerSupportAtPoint J x ∧
      swapPluckerElem I₂ hq₂ hp₂ ∈ pluckerSupportAtPoint J x := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let P : Ideal (MvPolynomial (Set.powersetCard (Fin n) (m + 1)) K ⧸ J) :=
    x.asHomogeneousIdeal.toIdeal
  have hP_prime : P.IsPrime := x.isPrime
  have hI₁' : Ideal.Quotient.mk J (MvPolynomial.X I₁) ∉ P :=
    (mem_pluckerSupportAtPoint_iff J x I₁).mp hI₁
  have hI₂' : Ideal.Quotient.mk J (MvPolynomial.X I₂) ∉ P :=
    (mem_pluckerSupportAtPoint_iff J x I₂).mp hI₂
  let E₁ : Finset (Fin n) := (I₁ : Finset (Fin n)).erase p
  have hE₁_card : E₁.card = m := by
    rw [Finset.card_erase_of_mem hp₁, Set.powersetCard.card_eq I₁]; omega
  let I_erase : Set.powersetCard (Fin n) m := Set.powersetCard.ofCard hE₁_card
  let A_tup : Fin m → Fin n := ⇑(Set.powersetCard.ofFinEmbEquiv.symm I_erase)
  have hA_inj : Function.Injective A_tup :=
    (Set.powersetCard.ofFinEmbEquiv.symm I_erase).injective
  have hA_mem : ∀ z, z ∈ Set.range A_tup ↔ z ∈ E₁ := fun z ↦
    Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I_erase z
  let τ₂ : Fin (m + 1) → Fin n := ⇑(Set.powersetCard.ofFinEmbEquiv.symm I₂)
  have hτ₂_inj : Function.Injective τ₂ := (Set.powersetCard.ofFinEmbEquiv.symm I₂).injective
  have hτ₂_mem : ∀ z, z ∈ Set.range τ₂ ↔ z ∈ (I₂ : Finset (Fin n)) := fun z ↦
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I₂ z).trans
      Set.powersetCard.mem_coe_iff.symm
  let B_tup : Fin (m + 2) → Fin n := Fin.snoc (α := fun _ ↦ Fin n) τ₂ p
  have hB_inj : Function.Injective B_tup :=
    snoc_injective_of_notMem hτ₂_inj fun hmem ↦ hp₂ ((hτ₂_mem p).mp hmem)
  have hQ_mem : Module.Grassmannian.pluckerQuadric K A_tup B_tup ∈ J := by
    apply hPluck
    rw [pluckerIdealNat_succ, Module.Grassmannian.pluckerIdeal_def]
    exact Ideal.subset_span ⟨A_tup, B_tup, rfl⟩
  have hQ_zero : Ideal.Quotient.mk J (Module.Grassmannian.pluckerQuadric K A_tup B_tup) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hQ_mem
  rw [Module.Grassmannian.pluckerQuadric_def, map_sum, Fin.sum_univ_castSucc] at hQ_zero
  have hlast_notMem : Ideal.Quotient.mk J
      ((-1) ^ (Fin.last (m + 1) : ℕ) *
        Module.Grassmannian.signedPluckerVar K (Fin.snoc A_tup (B_tup (Fin.last (m + 1)))) *
        Module.Grassmannian.signedPluckerVar K (B_tup ∘ (Fin.last (m + 1)).succAbove)) ∉ P := by
    have hBlast : B_tup (Fin.last (m + 1)) = p := Fin.snoc_last _ _
    have hBsucc : B_tup ∘ (Fin.last (m + 1)).succAbove = τ₂ := by
      ext j; simp [B_tup, Fin.succAbove_last]
    have hAp_inj : Function.Injective (Fin.snoc (α := fun _ ↦ Fin n) A_tup p) :=
      snoc_injective_of_notMem hA_inj fun hmem ↦
        Finset.notMem_erase p (I₁ : Finset (Fin n)) ((hA_mem p).mp hmem)
    have hAp_set : Set.powersetCard.ofFinEmb (m + 1) (Fin n) ⟨Fin.snoc A_tup p, hAp_inj⟩ = I₁ :=
      SetLike.ext fun z ↦ by
        rw [Set.powersetCard.mem_ofFinEmb_iff_mem_range]
        change (∃ j : Fin (m + 1), Fin.snoc (α := fun _ ↦ Fin n) A_tup p j = z) ↔ z ∈ I₁
        rw [Fin.exists_fin_succ']
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        change (z ∈ Set.range A_tup ∨ p = z) ↔ z ∈ I₁
        rw [hA_mem, eq_comm (a := p)]
        simp only [E₁, Finset.mem_erase, ← Set.powersetCard.mem_coe_iff]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h'.2) (fun h' ↦ h' ▸ hp₁),
          fun hz ↦ if hzp : z = p then Or.inr hzp else Or.inl ⟨hzp, hz⟩⟩
    rw [hBlast, hBsucc, Module.Grassmannian.signedPluckerVar_ofFinEmbEquiv_symm,
      Module.Grassmannian.signedPluckerVar_def, dite_eq_left_of_eq_true (eq_true hAp_inj),
      hAp_set, Fin.val_last, map_mul, map_mul]
    intro hprod
    rcases hP_prime.mem_or_mem hprod with hleft | hright
    · rcases hP_prime.mem_or_mem hleft with hsign | hvar₁
      · have hunit : IsUnit (Ideal.Quotient.mk J
            ((-1 : MvPolynomial (Set.powersetCard (Fin n) (m + 1)) K) ^ (m + 1))) :=
          IsUnit.map _ (IsUnit.pow _ isUnit_one.neg)
        exact hP_prime.ne_top (Ideal.eq_top_of_isUnit_mem P hsign hunit)
      · rw [map_zsmul] at hvar₁
        let u : ℤˣ := Equiv.Perm.sign (Module.Grassmannian.pluckerSortingPerm hAp_inj)
        have hX_eq : Ideal.Quotient.mk J (MvPolynomial.X I₁) =
            ((u⁻¹ : ℤˣ) : ℤ) • ((u : ℤ) • Ideal.Quotient.mk J (MvPolynomial.X I₁)) := by
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        exact hI₁' (hX_eq ▸ P.toAddSubgroup.zsmul_mem hvar₁ ((u⁻¹ : ℤˣ) : ℤ))
    · exact hI₂' hright
  have hsum_notMem : (∑ s : Fin (m + 1), Ideal.Quotient.mk J
      ((-1) ^ (s.castSucc : ℕ) *
        Module.Grassmannian.signedPluckerVar K (Fin.snoc A_tup (B_tup s.castSucc)) *
        Module.Grassmannian.signedPluckerVar K (B_tup ∘ s.castSucc.succAbove))) ∉ P := by
    intro hsum_mem
    apply hlast_notMem
    have heq := eq_neg_of_add_eq_zero_right hQ_zero
    rw [heq]
    exact P.neg_mem hsum_mem
  obtain ⟨s, -, hs_notMem⟩ : ∃ s ∈ (Finset.univ : Finset (Fin (m + 1))), Ideal.Quotient.mk J
      ((-1) ^ (s.castSucc : ℕ) *
        Module.Grassmannian.signedPluckerVar K (Fin.snoc A_tup (B_tup s.castSucc)) *
        Module.Grassmannian.signedPluckerVar K (B_tup ∘ s.castSucc.succAbove)) ∉ P := by
    by_contra! hall
    exact hsum_notMem (Submodule.sum_mem P hall)
  have hBs : B_tup s.castSucc = τ₂ s := Fin.snoc_castSucc _ _ _
  let q : Fin n := τ₂ s
  have hq₂ : q ∈ (I₂ : Finset (Fin n)) := (hτ₂_mem q).mp ⟨s, rfl⟩
  have hqp : q ≠ p := fun h ↦ hp₂ (h ▸ hq₂)
  have hAq_inj : Function.Injective (Fin.snoc (α := fun _ ↦ Fin n) A_tup q) := by
    by_contra hnot_inj
    apply hs_notMem
    rw [hBs, Module.Grassmannian.signedPluckerVar_of_not_injective K hnot_inj,
      mul_zero, zero_mul, map_zero]
    exact P.zero_mem
  have hq₁ : q ∉ (I₁ : Finset (Fin n)) := by
    intro hqI₁
    have hqE₁ : q ∈ E₁ := Finset.mem_erase.mpr ⟨hqp, hqI₁⟩
    obtain ⟨t, ht⟩ := (hA_mem q).mpr hqE₁
    have heq : Fin.snoc (α := fun _ ↦ Fin n) A_tup q t.castSucc =
        Fin.snoc (α := fun _ ↦ Fin n) A_tup q (Fin.last m) := by simp [ht, q]
    exact Fin.castSucc_ne_last t (hAq_inj heq)
  rw [hBs, map_mul] at hs_notMem
  have hs1_notMem : Ideal.Quotient.mk J
      (Module.Grassmannian.signedPluckerVar K (Fin.snoc A_tup q)) ∉ P :=
    fun hmem ↦ hs_notMem (P.mul_mem_right _ (by rw [map_mul]; exact P.mul_mem_left _ hmem))
  have hs2_notMem : Ideal.Quotient.mk J
      (Module.Grassmannian.signedPluckerVar K (B_tup ∘ s.castSucc.succAbove)) ∉ P :=
    fun hmem ↦ hs_notMem (P.mul_mem_left _ hmem)
  refine ⟨q, hq₂, hq₁, ?_, ?_⟩
  · rw [mem_pluckerSupportAtPoint_iff]
    refine mk_X_notMem_of_signedPluckerVar_notMem hAq_inj (fun z ↦ ?_) hs1_notMem
    rw [coe_swapPluckerElem, Finset.mem_insert]
    change z = q ∨ z ∈ E₁ ↔ ∃ j : Fin (m + 1), Fin.snoc (α := fun _ ↦ Fin n) A_tup q j = z
    rw [Fin.exists_fin_succ']
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    change z = q ∨ z ∈ E₁ ↔ (z ∈ Set.range A_tup ∨ q = z)
    rw [hA_mem, eq_comm (a := q), or_comm]
  · rw [mem_pluckerSupportAtPoint_iff]
    have hBsucc_inj : Function.Injective (B_tup ∘ s.castSucc.succAbove) :=
      hB_inj.comp (Fin.succAbove_right_injective)
    refine mk_X_notMem_of_signedPluckerVar_notMem hBsucc_inj (fun z ↦ ?_) hs2_notMem
    rw [coe_swapPluckerElem, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hzq, hzI₂⟩)
      · refine ⟨Fin.last m, ?_⟩
        have hlast_succ : s.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (Nat.le_of_lt_succ s.2)),
            Fin.succ_last]
        simp [B_tup, hlast_succ]
      · obtain ⟨t, rfl⟩ := (hτ₂_mem z).mpr hzI₂
        have hts : t ≠ s := fun h ↦ hzq (h ▸ rfl)
        rcases lt_or_gt_of_ne hts with hlt | hgt
        · refine ⟨⟨t.val, by omega⟩, ?_⟩
          have hlt' : (⟨t.val, by omega⟩ : Fin (m + 1)).castSucc < s.castSucc :=
            Fin.lt_def.mpr hlt
          rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ hlt']
          simp [B_tup]
        · have ht_pos : 0 < t.val := Nat.zero_lt_of_lt hgt
          refine ⟨⟨t.val - 1, by omega⟩, ?_⟩
          have hle' : s.castSucc ≤ (⟨t.val - 1, by omega⟩ : Fin (m + 1)).castSucc :=
            Fin.le_def.mpr (by dsimp; omega)
          rw [Function.comp_apply, Fin.succAbove_of_le_castSucc _ _ hle']
          have hsucc : (⟨t.val - 1, by omega⟩ : Fin (m + 1)).succ = t.castSucc :=
            Fin.ext (by dsimp; omega)
          rw [hsucc]
          simp [B_tup]
    · rintro ⟨j, rfl⟩
      rw [Function.comp_apply]
      rcases Fin.eq_castSucc_or_eq_last (s.castSucc.succAbove j) with ⟨t, ht⟩ | hlast
      · rw [ht]
        have hts : t ≠ s := fun h ↦ Fin.succAbove_ne s.castSucc j (ht.trans (h ▸ rfl))
        have hBq : τ₂ t ≠ q := fun h ↦ hts (hτ₂_inj h)
        simp only [B_tup, Fin.snoc_castSucc]
        exact Or.inr ⟨hBq, (hτ₂_mem (τ₂ t)).mp ⟨t, rfl⟩⟩
      · rw [hlast]
        simp [B_tup]

/-- **Connectedness of the bipartite exchange graph of any exchange-closed balanced family.**
Let `E ⊆ Set.powersetCard (Fin n) k` be closed under single-element Plücker exchange and admit a
balanced monomial `e` (`e.support ⊆ E`, `monomialTorusWeight e = fun _ ↦ k * q` with `0 < q`).
If `0 < k`, `k < n`, and `Nat.Coprime k n`, then `bipartiteExchangeGraph E I₀` is connected for
every `I₀ ∈ E`. -/
private theorem connected_bipartiteExchangeGraph_of_exchange_closed {k n : ℕ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {E : Finset (Set.powersetCard (Fin n) k)}
    (hexch : ∀ I₁ ∈ E, ∀ I₂ ∈ E, ∀ (p : Fin n) (hp₁ : p ∈ (I₁ : Finset (Fin n)))
      (hp₂ : p ∉ (I₂ : Finset (Fin n))),
      ∃ (q : Fin n) (hq₂ : q ∈ (I₂ : Finset (Fin n))) (hq₁ : q ∉ (I₁ : Finset (Fin n))),
        swapPluckerElem I₁ hp₁ hq₁ ∈ E ∧ swapPluckerElem I₂ hq₂ hp₂ ∈ E)
    {e : Set.powersetCard (Fin n) k →₀ ℕ} (he_supp : ∀ I ∈ e.support, I ∈ E)
    {q₀ : ℕ} (hq₀ : 0 < q₀) (he_wt : monomialTorusWeight e = fun _ ↦ k * q₀)
    {I₀ : Set.powersetCard (Fin n) k} (hI₀ : I₀ ∈ E) :
    (bipartiteExchangeGraph E I₀).Connected := by
  classical
  let G := bipartiteExchangeGraph E I₀
  have hn_pos : 0 < n := lt_trans hk hkn
  let v₀ : Fin n := ⟨0, hn_pos⟩
  have _ : Nonempty (Fin n) := ⟨v₀⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨v₀, ?_⟩
  by_contra hnot_all
  push Not at hnot_all
  obtain ⟨u_out, hu_out⟩ := hnot_all
  let C : Finset (Fin n) := Finset.univ.filter (G.Reachable v₀)
  have hv₀C : v₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v₀⟩
  have hu_notC : u_out ∉ C := fun h ↦ hu_out (Finset.mem_filter.mp h).2
  have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨v₀, hv₀C⟩
  have hC_lt : C.card < n := by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ C, fun heq ↦ hu_notC (heq ▸ Finset.mem_univ u_out)⟩)
    simpa using hlt
  have hadj_iff : ∀ {a b : Fin n}, G.Adj a b → (a ∈ C ↔ b ∈ C) := fun {a b} hab ↦ by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.symm.reachable⟩
  have hcard_inter : ∀ d : ℕ, ∀ I ∈ E, ((I : Finset (Fin n)) \ (I₀ : Finset (Fin n))).card = d →
      ((I : Finset (Fin n)) ∩ C).card = ((I₀ : Finset (Fin n)) ∩ C).card := by
    intro d
    induction d with
    | zero =>
      intro I _ hd0
      have hsub : (I : Finset (Fin n)) ⊆ (I₀ : Finset (Fin n)) :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hd0)
      have hI_eq : (I : Finset (Fin n)) = (I₀ : Finset (Fin n)) :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [Set.powersetCard.card_eq, Set.powersetCard.card_eq])
      rw [hI_eq]
    | succ d ih =>
      intro I hIE hd_succ
      have hsdiff_I₀ : ((I₀ : Finset (Fin n)) \ (I : Finset (Fin n))).Nonempty := by
        apply Finset.card_pos.mp
        have h1 := Finset.card_sdiff_add_card_inter (I₀ : Finset (Fin n)) (I : Finset (Fin n))
        have h2 := Finset.card_sdiff_add_card_inter (I : Finset (Fin n)) (I₀ : Finset (Fin n))
        rw [Finset.inter_comm] at h1
        have hc1 := Set.powersetCard.card_eq I₀
        have hc2 := Set.powersetCard.card_eq I
        omega
      obtain ⟨p, hp_mem⟩ := hsdiff_I₀
      obtain ⟨hpI₀, hp_notI⟩ := Finset.mem_sdiff.mp hp_mem
      obtain ⟨q, hqI, hq_notI₀, hswap₁, hswap₂⟩ := hexch I₀ hI₀ I hIE p hpI₀ hp_notI
      have hadj_pq : G.Adj p q := Or.inl ⟨hpI₀, hq_notI₀, hswap₁⟩
      let I' := swapPluckerElem I hqI hp_notI
      have hI'_sdiff : ((I' : Finset (Fin n)) \ (I₀ : Finset (Fin n))) =
          ((I : Finset (Fin n)) \ (I₀ : Finset (Fin n))).erase q := by
        ext z
        simp only [I', coe_swapPluckerElem, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | ⟨hzq, hzI⟩, hzI₀⟩
          · exact absurd hpI₀ hzI₀
          · exact ⟨hzq, hzI, hzI₀⟩
        · rintro ⟨hzq, hzI, hzI₀⟩
          exact ⟨Or.inr ⟨hzq, hzI⟩, hzI₀⟩
      have hI'_card : ((I' : Finset (Fin n)) \ (I₀ : Finset (Fin n))).card = d := by
        rw [hI'_sdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hqI, hq_notI₀⟩), hd_succ]
        omega
      have hih := ih I' hswap₂ hI'_card
      have hinter_eq : ((I' : Finset (Fin n)) ∩ C).card = ((I : Finset (Fin n)) ∩ C).card := by
        by_cases hpC : p ∈ C
        · have hqC : q ∈ C := (hadj_iff hadj_pq).mp hpC
          have h_ins : (I' : Finset (Fin n)) ∩ C =
              insert p (((I : Finset (Fin n)).erase q) ∩ C) := by
            ext z; simp only [I', coe_swapPluckerElem, Finset.mem_inter, Finset.mem_insert,
              Finset.mem_erase]
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨h, h2⟩),
              fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hpC⟩) (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩)⟩
          have h_er : ((I : Finset (Fin n)).erase q) ∩ C = ((I : Finset (Fin n)) ∩ C).erase q := by
            ext z; simp [Finset.mem_inter, Finset.mem_erase]
          rw [h_ins, h_er, Finset.card_insert_of_notMem (fun h ↦ hp_notI
            (Finset.mem_of_mem_inter_left (Finset.mem_of_mem_erase h))),
            Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hqI, hqC⟩)]
          have : 0 < ((I : Finset (Fin n)) ∩ C).card :=
            Finset.card_pos.mpr ⟨q, Finset.mem_inter.mpr ⟨hqI, hqC⟩⟩
          omega
        · have hq_notC : q ∉ C := fun hqC ↦ hpC ((hadj_iff hadj_pq).mpr hqC)
          have h_eq : (I' : Finset (Fin n)) ∩ C = (I : Finset (Fin n)) ∩ C := by
            ext z
            simp only [I', coe_swapPluckerElem, Finset.mem_inter, Finset.mem_insert,
              Finset.mem_erase]
            constructor
            · rintro ⟨rfl | ⟨_, hzI⟩, hzC⟩
              · exact absurd hzC hpC
              · exact ⟨hzI, hzC⟩
            · rintro ⟨hzI, hzC⟩
              refine ⟨Or.inr ⟨?_, hzI⟩, hzC⟩
              rintro rfl; exact hq_notC hzC
          rw [h_eq]
      exact hinter_eq.symm.trans hih
  have hsum_e : e.sum (fun _ t ↦ t) = n * q₀ := by
    have h := sum_monomialTorusWeight e
    rw [he_wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      ← mul_assoc, mul_comm n k, mul_assoc] at h
    exact (Nat.eq_of_mul_eq_mul_left hk h).symm
  have hsum_C_lhs : ∑ j ∈ C, monomialTorusWeight e j = C.card * (k * q₀) := by
    simp [he_wt]
  have hsum_C_rhs : ∑ j ∈ C, monomialTorusWeight e j =
      (n * q₀) * ((I₀ : Finset (Fin n)) ∩ C).card := by
    simp_rw [monomialTorusWeight_def]
    rw [Finset.sum_comm]
    have hinter_wt : ∀ I ∈ e.support, ∑ j ∈ C, e I * pluckerVarWeight I j =
        e I * ((I : Finset (Fin n)) ∩ C).card := fun I _ ↦ by
      rw [← Finset.mul_sum]
      congr 1
      simp only [pluckerVarWeight_def, Finset.sum_boole, Nat.cast_id]
      congr 1; ext j; simp [Finset.mem_inter, and_comm]
    rw [Finset.sum_congr rfl hinter_wt]
    have hconst : ∀ I ∈ e.support, e I * ((I : Finset (Fin n)) ∩ C).card =
        e I * ((I₀ : Finset (Fin n)) ∩ C).card := fun I hI ↦ by
      rw [hcard_inter _ I (he_supp I hI) rfl]
    rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]
    change (e.sum fun _ t ↦ t) * ((I₀ : Finset (Fin n)) ∩ C).card = _
    rw [hsum_e]
  have hmul_eq : (C.card * k) * q₀ = (n * ((I₀ : Finset (Fin n)) ∩ C).card) * q₀ := by
    linarith
  have hdvd_prod : n ∣ C.card * k :=
    ⟨((I₀ : Finset (Fin n)) ∩ C).card, (Nat.eq_of_mul_eq_mul_right hq₀ hmul_eq)⟩
  have hdvd_card : n ∣ C.card := by
    rw [mul_comm] at hdvd_prod
    exact hcop.symm.dvd_of_dvd_mul_left hdvd_prod
  exact absurd (Nat.le_of_dvd hC_pos hdvd_card) (not_le.mpr hC_lt)

/-- Extracting a balanced Plücker monomial witness supported in `pluckerSupportAtPoint` from
membership in `Proj.domainOpen`. -/
private theorem exists_balanced_monomial_of_mem_domainOpen {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hcop : Nat.Coprime k n)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    {x : let _ := gradedAlgebraPluckerTotalGrading hk hJ
      Proj (pluckerTotalGrading K k n J)}
    (hx : let _ := gradedAlgebraPluckerTotalGrading hk hJ
      let _ := gradedAlgebraTorusInvariants hk hJ
      x ∈ Proj.domainOpen
        ((torusInvariantsSubalgebra hJ).gradedVal (pluckerTotalGrading K k n J)).toGradedRingHom) :
    ∃ (e : Set.powersetCard (Fin n) k →₀ ℕ) (q₀ : ℕ),
      let _ := gradedAlgebraPluckerTotalGrading hk hJ
      e.support.Nonempty ∧
      (∀ I ∈ e.support, I ∈ pluckerSupportAtPoint J x) ∧
      0 < q₀ ∧
      monomialTorusWeight e = fun _ ↦ k * q₀ := by
  classical
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  let _ := smulCommClassSLDiagTorusQuotient hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  let 𝒜 := pluckerTotalGrading K k n J
  let 𝒲 := TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J
  let AT := torusInvariantsSubalgebra hJ
  let F := (AT.gradedVal 𝒜).toGradedRingHom
  obtain ⟨d, hd, g, hg_deg, hg_notMem⟩ := (Proj.mem_domainOpen_iff_exists F x).mp hx
  have hg_coe : F g = g.1 := congrFun (Subalgebra.coe_gradedVal AT 𝒜) g
  have hg1_notMem : g.1 ∉ x.asHomogeneousIdeal := hg_coe ▸ hg_notMem
  have hg1_ne0 : g.1 ≠ 0 := fun h0 ↦ hg1_notMem (h0 ▸ x.asHomogeneousIdeal.zero_mem)
  have hg1_deg : g.1 ∈ 𝒜 d := (Subalgebra.mem_grading_iff AT 𝒜).mp hg_deg
  have hndvd : n ∣ d := dvd_degree_of_mem_fixedPoints_subalgebra hcop hJ hg1_ne0 hg1_deg g.2
  let q₀ := d / n
  have hdn : n * q₀ = d := Nat.mul_div_cancel' hndvd
  have hq₀_pos : 0 < q₀ := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hdn; exact hd.ne hdn
  have hn_pos : 0 < n := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_mul] at hdn; exact hd.ne hdn
  -- Express `g.1` as a sum of torus-weight pieces; only `(fun _ ↦ k * q₀)` can be nonzero.
  have hg1_wt : g.1 ∈ 𝒲 (fun _ ↦ k * q₀) := by
    rw [← DirectSum.sum_support_decompose 𝒲 g.1]
    refine Submodule.sum_mem _ fun w hw ↦ ?_
    have hw_ne : ((DirectSum.decompose 𝒲 g.1 w : _) :
        MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) ≠ 0 := by
      intro h0; rw [DFinsupp.mem_support_toFun] at hw; exact hw (Subtype.ext h0)
    obtain ⟨c, hc⟩ := (mem_fixedPoints_subalgebra_iff_const_weight hJ g.1).mp g.2 w hw_ne
    obtain ⟨p, hp_deg, hp_eq⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hg1_deg
    have hw_ne' := hw_ne
    rw [← hp_eq, decompose_quotientPiece_mk hJ p w] at hw_ne'
    have hcomp_ne0 : MvPolynomial.weightedHomogeneousComponent pluckerVarWeight w p ≠ 0 := by
      intro h0; rw [h0, map_zero] at hw_ne'; exact hw_ne' rfl
    obtain ⟨e, he_supp⟩ := MvPolynomial.support_nonempty.mpr hcomp_ne0
    have he_coeff := MvPolynomial.mem_support_iff.mp he_supp
    rw [MvPolynomial.coeff_weightedHomogeneousComponent] at he_coeff
    split_ifs at he_coeff with hew
    · have hdeg_e : e.sum (fun _ t ↦ t) = d := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using hp_deg he_coeff
      have hsum_w : ∑ j : Fin n, w j = k * d := by
        rw [← show monomialTorusWeight e = w from hew, sum_monomialTorusWeight, hdeg_e]
      have hsum_c : ∑ j : Fin n, w j = n * c := by simp [hc]
      have hcq : c = k * q₀ :=
        Nat.eq_of_mul_eq_mul_left hn_pos (by rw [← hsum_c, hsum_w, ← hdn]; ring)
      rw [← show w = fun _ ↦ k * q₀ from funext fun j ↦ (hc j).trans hcq]
      exact SetLike.coe_mem _
    · exact absurd rfl he_coeff
  obtain ⟨P, hP_wt, hP_eq⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hg1_wt
  have hmkP_notMem : Ideal.Quotient.mk J P ∉ x.asHomogeneousIdeal := hP_eq ▸ hg1_notMem
  rw [P.as_sum, map_sum] at hmkP_notMem
  obtain ⟨e, he_suppP, he_notMem⟩ : ∃ e ∈ P.support,
      Ideal.Quotient.mk J ((MvPolynomial.monomial e) (P.coeff e)) ∉ x.asHomogeneousIdeal := by
    by_contra! hall
    exact hmkP_notMem (Submodule.sum_mem x.asHomogeneousIdeal.toIdeal hall)
  have he_wt : monomialTorusWeight e = fun _ ↦ k * q₀ :=
    (mem_torusWeightSubmodule_iff.mp hP_wt) (MvPolynomial.mem_support_iff.mp he_suppP)
  have he_nonempty : e.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro he0
    rw [he0, monomialTorusWeight_zero] at he_wt
    have := congrFun he_wt ⟨0, hn_pos⟩
    dsimp at this
    exact (Nat.mul_pos hk hq₀_pos).ne this
  refine ⟨e, q₀, he_nonempty, fun I hI ↦ ?_, hq₀_pos, he_wt⟩
  rw [mem_pluckerSupportAtPoint_iff]
  intro hXI_mem
  apply he_notMem
  rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod]
  refine x.asHomogeneousIdeal.toIdeal.mul_mem_left _ ?_
  have hpow_mem : (Ideal.Quotient.mk J (MvPolynomial.X I)) ^ (e I) ∈
      x.asHomogeneousIdeal.toIdeal := by
    have heI_pos : 0 < e I := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hI)
    exact Ideal.pow_mem_of_mem _ hXI_mem _ heI_pos
  have hdvd : (Ideal.Quotient.mk J (MvPolynomial.X I)) ^ (e I) ∣
      ∏ I' ∈ e.support, Ideal.Quotient.mk J (MvPolynomial.X I' ^ e I') := by
    simpa only [map_pow] using
      Finset.dvd_prod_of_mem (fun I' ↦ (Ideal.Quotient.mk J (MvPolynomial.X I')) ^ e I') hI
  obtain ⟨q_dvd, hq_dvd⟩ := hdvd
  rw [hq_dvd]
  exact x.asHomogeneousIdeal.toIdeal.mul_mem_right q_dvd hpow_mem

/-- Tucker's theorem over `ℤ` combined with connectedness of the zero-locus submatroid produces
strictly positive exponents `c : ↥S → ℕ` (`1 ≤ c I`) with `∑ I, c I • pluckerRootVec I.1 = 0`. -/
private theorem exists_positive_balanced_exponents_of_exchange_closed {k n : ℕ}
    (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {S : Finset (Set.powersetCard (Fin n) k)}
    (hS_exch : ∀ I₁ ∈ S, ∀ I₂ ∈ S, ∀ (p : Fin n) (hp₁ : p ∈ (I₁ : Finset (Fin n)))
      (hp₂ : p ∉ (I₂ : Finset (Fin n))),
      ∃ (q : Fin n) (hq₂ : q ∈ (I₂ : Finset (Fin n))) (hq₁ : q ∉ (I₁ : Finset (Fin n))),
        swapPluckerElem I₁ hp₁ hq₁ ∈ S ∧ swapPluckerElem I₂ hq₂ hp₂ ∈ S)
    {e₀ : Set.powersetCard (Fin n) k →₀ ℕ} (he₀_ne : e₀.support.Nonempty)
    (he₀_supp : ∀ I ∈ e₀.support, I ∈ S)
    {q₀ : ℕ} (hq₀_pos : 0 < q₀) (he₀_wt : monomialTorusWeight e₀ = fun _ ↦ k * q₀) :
    ∃ c : ↥S → ℕ, (∀ I : ↥S, 1 ≤ c I) ∧ ∑ I : ↥S, c I • pluckerRootVec I.1 = 0 := by
  classical
  have hn_pos : 0 < n := lt_trans hk hkn
  obtain ⟨I₀, hI₀_e₀⟩ := he₀_ne
  obtain ⟨c, mDual, hc_rel, hm_nonneg, hc_pos_sum⟩ :=
    TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos
      (fun I : ↥S ↦ pluckerRootVec I.1)
  have hm_eq_zero : ∀ γ : RootLattice n, mDual γ = 0 := by
    let E₀ : Finset (Set.powersetCard (Fin n) k) := S.filter fun I ↦ mDual (pluckerRootVec I) = 0
    have he₀_rel : ∑ I ∈ e₀.support, e₀ I • pluckerRootVec I = 0 := by
      ext j
      have hsum_val : (∑ I ∈ e₀.support, e₀ I • pluckerRootVec I).1 j =
          ∑ I ∈ e₀.support, (e₀ I : ℤ) * ((n : ℤ) * (pluckerVarWeight I j : ℤ) - (k : ℤ)) := by
        have : ∀ s : Finset (Set.powersetCard (Fin n) k),
            (∑ I ∈ s, e₀ I • pluckerRootVec I).1 j =
              ∑ I ∈ s, (e₀ I : ℤ) * (pluckerRootVec I).1 j := by
          intro s; induction s using Finset.induction_on with
          | empty => rfl
          | @insert I s hIs ih =>
            rw [Finset.sum_insert hIs, Finset.sum_insert hIs, rootLattice_add_val, ← ih]
            change ((e₀ I : ℤ) • pluckerRootVec I).1 j + _ = _
            rw [rootLattice_zsmul_val]
        exact this _
      rw [hsum_val, rootLattice_zero_val]
      have hwt_j : ∑ I ∈ e₀.support, e₀ I * pluckerVarWeight I j = k * q₀ := by
        rw [← monomialTorusWeight_def, he₀_wt]
      have hsum_deg : ∑ I ∈ e₀.support, e₀ I = n * q₀ := by
        have h := sum_monomialTorusWeight e₀
        rw [he₀_wt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          ← mul_assoc, mul_comm n k, mul_assoc] at h
        exact (Nat.eq_of_mul_eq_mul_left hk h).symm
      have hwt_z : ∑ I ∈ e₀.support, (e₀ I : ℤ) * (pluckerVarWeight I j : ℤ) =
          (k : ℤ) * (q₀ : ℤ) := by exact_mod_cast hwt_j
      have hdeg_z : ∑ I ∈ e₀.support, (e₀ I : ℤ) = (n : ℤ) * (q₀ : ℤ) := by
        exact_mod_cast hsum_deg
      calc ∑ I ∈ e₀.support, (e₀ I : ℤ) * ((n : ℤ) * (pluckerVarWeight I j : ℤ) - (k : ℤ))
          = ∑ I ∈ e₀.support,
              ((n : ℤ) * ((e₀ I : ℤ) * (pluckerVarWeight I j : ℤ)) - (k : ℤ) * (e₀ I : ℤ)) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (n : ℤ) * (∑ I ∈ e₀.support, (e₀ I : ℤ) * (pluckerVarWeight I j : ℤ)) -
              (k : ℤ) * (∑ I ∈ e₀.support, (e₀ I : ℤ)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = (n : ℤ) * ((k : ℤ) * (q₀ : ℤ)) - (k : ℤ) * ((n : ℤ) * (q₀ : ℤ)) := by
            rw [hwt_z, hdeg_z]
        _ = 0 := by ring
    have he₀_E₀ : ∀ I ∈ e₀.support, I ∈ E₀ := by
      intro I hI
      rw [Finset.mem_filter]
      refine ⟨he₀_supp I hI, ?_⟩
      have hm_sum : ∑ I' ∈ e₀.support, (e₀ I' : ℤ) * mDual (pluckerRootVec I') = 0 := by
        have := congrArg mDual he₀_rel
        rw [map_sum, map_zero] at this
        simpa only [map_nsmul, nsmul_eq_mul] using this
      have hterm_nonneg : ∀ I' ∈ e₀.support,
          0 ≤ (e₀ I' : ℤ) * mDual (pluckerRootVec I') := fun I' hI' ↦
        mul_nonneg (Nat.cast_nonneg _) (hm_nonneg ⟨I', he₀_supp I' hI'⟩)
      have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hm_sum I hI
      exact (mul_eq_zero.mp hterm_zero).resolve_left
        (Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp hI))
    have hE₀_exch : ∀ I₁ ∈ E₀, ∀ I₂ ∈ E₀, ∀ (p : Fin n) (hp₁ : p ∈ (I₁ : Finset (Fin n)))
        (hp₂ : p ∉ (I₂ : Finset (Fin n))),
        ∃ (q : Fin n) (hq₂ : q ∈ (I₂ : Finset (Fin n))) (hq₁ : q ∉ (I₁ : Finset (Fin n))),
          swapPluckerElem I₁ hp₁ hq₁ ∈ E₀ ∧ swapPluckerElem I₂ hq₂ hp₂ ∈ E₀ := by
      intro I₁ hI₁E₀ I₂ hI₂E₀ p hp₁ hp₂
      obtain ⟨hI₁S, hm₁⟩ := Finset.mem_filter.mp hI₁E₀
      obtain ⟨hI₂S, hm₂⟩ := Finset.mem_filter.mp hI₂E₀
      obtain ⟨q, hq₂, hq₁, hs₁, hs₂⟩ := hS_exch I₁ hI₁S I₂ hI₂S p hp₁ hp₂
      have hvec_sum : pluckerRootVec (swapPluckerElem I₁ hp₁ hq₁) +
          pluckerRootVec (swapPluckerElem I₂ hq₂ hp₂) =
          pluckerRootVec I₁ + pluckerRootVec I₂ := by
        rw [pluckerRootVec_swapPluckerElem, pluckerRootVec_swapPluckerElem]
        ext j
        simp only [rootLattice_add_val, rootLattice_zsmul_val, rootEdge_val]
        ring
      have hm_sum : mDual (pluckerRootVec (swapPluckerElem I₁ hp₁ hq₁)) +
          mDual (pluckerRootVec (swapPluckerElem I₂ hq₂ hp₂)) = 0 := by
        rw [← map_add, hvec_sum, map_add, hm₁, hm₂, add_zero]
      have hge1 := hm_nonneg ⟨_, hs₁⟩
      have hge2 := hm_nonneg ⟨_, hs₂⟩
      refine ⟨q, hq₂, hq₁, Finset.mem_filter.mpr ⟨hs₁, by linarith⟩,
        Finset.mem_filter.mpr ⟨hs₂, by linarith⟩⟩
    have hG₀_conn : (bipartiteExchangeGraph E₀ I₀).Connected :=
      connected_bipartiteExchangeGraph_of_exchange_closed hk hkn hcop hE₀_exch he₀_E₀ hq₀_pos
        he₀_wt (he₀_E₀ I₀ hI₀_e₀)
    obtain ⟨edges₀, hadj₀, b₀, hb₀⟩ :=
      exists_spanning_tree_edges_of_connected hn_pos (bipartiteExchangeGraph E₀ I₀) hG₀_conn
    have hm_edge : ∀ r : Fin (n - 1), mDual (b₀ r) = 0 := fun r ↦ by
      rw [hb₀ r]
      have hadj := hadj₀ r
      rw [bipartiteExchangeGraph_adj] at hadj
      have hmI₀ : mDual (pluckerRootVec I₀) = 0 := (Finset.mem_filter.mp (he₀_E₀ I₀ hI₀_e₀)).2
      rcases hadj with ⟨ha, hb, hswap⟩ | ⟨hb, ha, hswap⟩
      · have hmswap : mDual (pluckerRootVec (swapPluckerElem I₀ ha hb)) = 0 :=
          (Finset.mem_filter.mp hswap).2
        rw [pluckerRootVec_swapPluckerElem, map_add, hmI₀, zero_add, map_zsmul, smul_eq_mul]
          at hmswap
        exact (mul_eq_zero.mp hmswap).resolve_left (Nat.cast_ne_zero.mpr hn_pos.ne')
      · have hmswap : mDual (pluckerRootVec (swapPluckerElem I₀ hb ha)) = 0 :=
          (Finset.mem_filter.mp hswap).2
        rw [pluckerRootVec_swapPluckerElem, map_add, hmI₀, zero_add, map_zsmul, smul_eq_mul]
          at hmswap
        have hba : mDual (rootEdge (edges₀ r).2 (edges₀ r).1) = 0 :=
          (mul_eq_zero.mp hmswap).resolve_left (Nat.cast_ne_zero.mpr hn_pos.ne')
        have hneg : rootEdge (edges₀ r).1 (edges₀ r).2 = -rootEdge (edges₀ r).2 (edges₀ r).1 := by
          ext j; simp [rootEdge_val]
        rw [hneg, map_neg, hba, neg_zero]
    intro γ
    have hmγ := congrArg mDual (b₀.sum_repr γ).symm
    rw [map_sum] at hmγ; rw [hmγ]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [map_zsmul, hm_edge r, smul_zero]
  refine ⟨c, fun I ↦ ?_, hc_rel⟩
  have h := hc_pos_sum I; rw [hm_eq_zero] at h; omega

/-- From strictly positive balanced exponents `c : ↥S → ℕ` on `S = pluckerSupportAtPoint J x`,
construct the `T`-invariant monomial `h ∈ AT.grading 𝒜 d` (`0 < d`) nonvanishing at `x` together
with homogeneous ratio units in `Away 𝒜 (F h)` for every pair `(I_num, I_den)` in `S`. -/
private theorem exists_positive_monomial_and_ratios {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (x : let _ := gradedAlgebraPluckerTotalGrading hk hJ
      Proj (pluckerTotalGrading K k n J))
    {I₀ : Set.powersetCard (Fin n) k}
    (hI₀_S : let _ := gradedAlgebraPluckerTotalGrading hk hJ; I₀ ∈ pluckerSupportAtPoint J x)
    (c : let _ := gradedAlgebraPluckerTotalGrading hk hJ; ↥(pluckerSupportAtPoint J x) → ℕ)
    (hc_pos : let _ := gradedAlgebraPluckerTotalGrading hk hJ
      ∀ I : ↥(pluckerSupportAtPoint J x), 1 ≤ c I)
    (hc_rel : let _ := gradedAlgebraPluckerTotalGrading hk hJ
      ∑ I : ↥(pluckerSupportAtPoint J x), c I • pluckerRootVec I.1 = 0) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    let 𝒜 := pluckerTotalGrading K k n J
    let AT := torusInvariantsSubalgebra hJ
    let F := (AT.gradedVal 𝒜).toGradedRingHom
    let S := pluckerSupportAtPoint J x
    ∃ (d : ℕ) (hd : 0 < d) (h : AT) (hh_deg : h ∈ AT.grading 𝒜 d),
      F h ∉ x.asHomogeneousIdeal ∧
      ∀ (I_num I_den : ↥S),
        ∃ u : (Away 𝒜 (F h))ˣ,
          ∀ γ : RootLattice n,
            (∀ j : Fin n, (pluckerVarWeight I_num.1 j : ℤ) -
              (pluckerVarWeight I_den.1 j : ℤ) = γ.1 j) →
            (u : Away 𝒜 (F h)) ∈ awayRootPiece hk hcop hJ hd h hh_deg γ := by
  classical
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  let _ := smulCommClassSLDiagTorusQuotient hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  let A := MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J
  let 𝒜 := pluckerTotalGrading K k n J
  let 𝒲 := TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J
  let AT := torusInvariantsSubalgebra hJ
  let F := (AT.gradedVal 𝒜).toGradedRingHom
  let S := pluckerSupportAtPoint J x
  have hn_pos : 0 < n := lt_trans hk hkn
  let d : ℕ := ∑ I : ↥S, c I
  have hd_pos : 0 < d :=
    Finset.sum_pos' (fun I _ ↦ Nat.zero_le (c I)) ⟨⟨I₀, hI₀_S⟩, Finset.mem_univ _, hc_pos _⟩
  let P_h : MvPolynomial (Set.powersetCard (Fin n) k) K :=
    ∏ I : ↥S, (MvPolynomial.X I.1) ^ (c I)
  let w_h : Fin n → ℕ := ∑ I : ↥S, c I • pluckerVarWeight I.1
  have hPh_wt : P_h ∈ torusWeightSubmodule K k n w_h := by
    have hprod : ∀ s : Finset ↥S,
        (∏ I ∈ s, (MvPolynomial.X I.1 : MvPolynomial (Set.powersetCard (Fin n) k) K) ^ c I) ∈
          torusWeightSubmodule K k n (∑ I ∈ s, c I • pluckerVarWeight I.1) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty]
        exact SetLike.GradedOne.one_mem (A := torusWeightSubmodule K k n)
      | @insert I s hIs ih =>
        rw [Finset.prod_insert hIs, Finset.sum_insert hIs]
        exact SetLike.mul_mem_graded
          (SetLike.pow_mem_graded (c I) (X_mem_torusWeightSubmodule K I.1)) ih
    exact hprod Finset.univ
  have hw_h_eq : ∀ j : Fin n, n * w_h j = k * d := fun j ↦ by
    have hrel_j : (∑ I : ↥S, c I • pluckerRootVec I.1).1 j = 0 := by
      rw [hc_rel, rootLattice_zero_val]
    have hval_sum : (∑ I : ↥S, c I • pluckerRootVec I.1).1 j =
        ∑ I : ↥S, (c I : ℤ) * ((n : ℤ) * (pluckerVarWeight I.1 j : ℤ) - (k : ℤ)) := by
      have : ∀ s : Finset ↥S, (∑ I ∈ s, c I • pluckerRootVec I.1).1 j =
          ∑ I ∈ s, (c I : ℤ) * (pluckerRootVec I.1).1 j := by
        intro s; induction s using Finset.induction_on with
        | empty => rfl
        | @insert I s hIs ih =>
          rw [Finset.sum_insert hIs, Finset.sum_insert hIs, rootLattice_add_val, ← ih]
          change ((c I : ℤ) • pluckerRootVec I.1).1 j + _ = _
          rw [rootLattice_zsmul_val]
      exact this Finset.univ
    rw [hval_sum] at hrel_j
    have hwh_j : w_h j = ∑ I : ↥S, c I * pluckerVarWeight I.1 j := by
      simp [w_h, Finset.sum_apply]
    have hwh_z : (n : ℤ) * (w_h j : ℤ) - (k : ℤ) * (d : ℤ) = 0 := by
      rw [hwh_j]
      simp only [d, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← hrel_j]
      refine Finset.sum_congr rfl fun I _ ↦ by ring
    exact_mod_cast sub_eq_zero.mp hwh_z
  have hndvd_d : n ∣ d :=
    hcop.symm.dvd_of_dvd_mul_right ⟨w_h ⟨0, hn_pos⟩, by rw [mul_comm d k, hw_h_eq]⟩
  let q_h := d / n
  have hdn_h : n * q_h = d := Nat.mul_div_cancel' hndvd_d
  have hw_h_const : w_h = fun _ ↦ k * q_h := funext fun j ↦ by
    apply Nat.eq_of_mul_eq_mul_left hn_pos; rw [hw_h_eq j, ← hdn_h]; ring
  rw [hw_h_const] at hPh_wt
  have hPh_deg : P_h ∈ MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K d := by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    refine isHomogeneous_of_mem_torusWeightSubmodule hk ?_ hPh_wt
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← hdn_h]; ring
  let h_val : A := Ideal.Quotient.mk J P_h
  have hh_val_deg : h_val ∈ 𝒜 d := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hPh_deg
  have hh_val_wt : h_val ∈ 𝒲 (fun _ ↦ k * q_h) :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hPh_wt
  have hh_val_inv : h_val ∈ AT := fun t ↦ by
    rw [quotient_smul_of_mem_quotientPiece hJ t hh_val_wt, SLDiagTorus.weightChar_const, one_smul]
  let h : AT := ⟨h_val, hh_val_inv⟩
  have hh_deg : h ∈ AT.grading 𝒜 d := (Subalgebra.mem_grading_iff AT 𝒜).mpr hh_val_deg
  have hFh_eq : F h = h_val := congrFun (Subalgebra.coe_gradedVal AT 𝒜) h
  have hFh_notMem : F h ∉ x.asHomogeneousIdeal := by
    rw [hFh_eq]
    change Ideal.Quotient.mk J (∏ I : ↥S, MvPolynomial.X I.1 ^ c I) ∉
      x.asHomogeneousIdeal.toIdeal
    rw [map_prod]
    by_contra hprod_mem
    have hprime := x.isPrime
    have hexists : ∀ s : Finset ↥S,
        (∏ I ∈ s, Ideal.Quotient.mk J (MvPolynomial.X I.1 ^ c I)) ∈
          x.asHomogeneousIdeal.toIdeal →
        ∃ I ∈ s, Ideal.Quotient.mk J (MvPolynomial.X I.1 ^ c I) ∈
          x.asHomogeneousIdeal.toIdeal := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        intro h1; rw [Finset.prod_empty] at h1
        exact absurd (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one) hprime.ne_top
      | @insert I s hIs ih =>
        intro hmem; rw [Finset.prod_insert hIs] at hmem
        rcases hprime.mem_or_mem hmem with hhead | htail
        · exact ⟨I, Finset.mem_insert_self _ _, hhead⟩
        · obtain ⟨I', hI's, hI'mem⟩ := ih htail
          exact ⟨I', Finset.mem_insert_of_mem hI's, hI'mem⟩
    obtain ⟨I, -, hpow_mem⟩ := hexists Finset.univ hprod_mem
    rw [map_pow] at hpow_mem
    exact (mem_pluckerSupportAtPoint_iff J x I.1).mp I.2 (hprime.mem_of_pow_mem _ hpow_mem)
  let P_rest (I₁ : ↥S) : MvPolynomial (Set.powersetCard (Fin n) k) K :=
    ∏ I : ↥S, (MvPolynomial.X I.1) ^ (c I - if I = I₁ then 1 else 0)
  have hX_mul_rest : ∀ I₁ : ↥S, MvPolynomial.X I₁.1 * P_rest I₁ = P_h := fun I₁ ↦ by
    have hsplit1 : P_rest I₁ = MvPolynomial.X I₁.1 ^ (c I₁ - 1) *
        ∏ I ∈ Finset.univ.erase I₁, MvPolynomial.X I.1 ^ c I := by
      dsimp only [P_rest]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ I₁)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun I hI ↦ ?_
        simp [(Finset.mem_erase.mp hI).1]
    have hsplit2 : P_h = MvPolynomial.X I₁.1 ^ c I₁ *
        ∏ I ∈ Finset.univ.erase I₁, MvPolynomial.X I.1 ^ c I := by
      dsimp only [P_h]
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ I₁)).symm
    rw [hsplit1, hsplit2, ← mul_assoc]
    congr 1
    have hc1 := hc_pos I₁
    conv_rhs => rw [← Nat.sub_add_cancel hc1, pow_succ, mul_comm]
  have hrest_wt : ∀ I₁ : ↥S,
      P_rest I₁ ∈ torusWeightSubmodule K k n
        (∑ I : ↥S, (c I - if I = I₁ then 1 else 0) • pluckerVarWeight I.1) := fun I₁ ↦ by
    have hprod : ∀ s : Finset ↥S,
        (∏ I ∈ s, (MvPolynomial.X I.1 : MvPolynomial (Set.powersetCard (Fin n) k) K) ^
          (c I - if I = I₁ then 1 else 0)) ∈
          torusWeightSubmodule K k n
            (∑ I ∈ s, (c I - if I = I₁ then 1 else 0) • pluckerVarWeight I.1) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty]
        exact SetLike.GradedOne.one_mem (A := torusWeightSubmodule K k n)
      | @insert I s hIs ih =>
        rw [Finset.prod_insert hIs, Finset.sum_insert hIs]
        exact SetLike.mul_mem_graded
          (SetLike.pow_mem_graded _ (X_mem_torusWeightSubmodule K I.1)) ih
    exact hprod Finset.univ
  have hw_rest_add : ∀ I₁ : ↥S,
      pluckerVarWeight I₁.1 +
        (∑ I : ↥S, (c I - if I = I₁ then 1 else 0) • pluckerVarWeight I.1) =
        fun _ ↦ k * q_h := fun I₁ ↦ by
    rw [← hw_h_const]
    ext j
    simp only [w_h, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ I₁)]
    conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ I₁)]
    simp only [↓reduceIte, ← add_assoc]
    congr 1
    · have hc1 := hc_pos I₁
      calc pluckerVarWeight I₁.1 j + (c I₁ - 1) * pluckerVarWeight I₁.1 j
          = (1 + (c I₁ - 1)) * pluckerVarWeight I₁.1 j := by ring
        _ = c I₁ * pluckerVarWeight I₁.1 j := by rw [Nat.add_sub_of_le hc1]
    · refine Finset.sum_congr rfl fun I hI ↦ ?_
      simp [(Finset.mem_erase.mp hI).1]
  refine ⟨d, hd_pos, h, hh_deg, hFh_notMem, fun I_num I_den ↦ ?_⟩
  let P_a := MvPolynomial.X I_num.1 * P_rest I_den
  let P_b := MvPolynomial.X I_den.1 * P_rest I_num
  let w_a := pluckerVarWeight I_num.1 +
    ∑ I : ↥S, (c I - if I = I_den then 1 else 0) • pluckerVarWeight I.1
  let w_b := pluckerVarWeight I_den.1 +
    ∑ I : ↥S, (c I - if I = I_num then 1 else 0) • pluckerVarWeight I.1
  have hPa_wt : P_a ∈ torusWeightSubmodule K k n w_a :=
    SetLike.mul_mem_graded (X_mem_torusWeightSubmodule K I_num.1) (hrest_wt I_den)
  have hPb_wt : P_b ∈ torusWeightSubmodule K k n w_b :=
    SetLike.mul_mem_graded (X_mem_torusWeightSubmodule K I_den.1) (hrest_wt I_num)
  have hwa_sum : ∑ j : Fin n, w_a j = k * d := by
    have h1 : ∀ j, w_a j + pluckerVarWeight I_den.1 j = pluckerVarWeight I_num.1 j + k * q_h :=
      fun j ↦ by
        have := congrFun (hw_rest_add I_den) j
        simp only [w_a, Pi.add_apply] at this ⊢; linarith
    have hsum1 : ∑ j : Fin n, (w_a j + pluckerVarWeight I_den.1 j) =
        ∑ j : Fin n, (pluckerVarWeight I_num.1 j + k * q_h) :=
      Finset.sum_congr rfl fun j _ ↦ h1 j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_pluckerVarWeight,
      sum_pluckerVarWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum1
    have : ∑ j : Fin n, w_a j = n * (k * q_h) := by linarith
    rw [this, ← mul_assoc, mul_comm n k, mul_assoc, hdn_h]
  have hwb_sum : ∑ j : Fin n, w_b j = k * d := by
    have h1 : ∀ j, w_b j + pluckerVarWeight I_num.1 j = pluckerVarWeight I_den.1 j + k * q_h :=
      fun j ↦ by
        have := congrFun (hw_rest_add I_num) j
        simp only [w_b, Pi.add_apply] at this ⊢; linarith
    have hsum1 : ∑ j : Fin n, (w_b j + pluckerVarWeight I_num.1 j) =
        ∑ j : Fin n, (pluckerVarWeight I_den.1 j + k * q_h) :=
      Finset.sum_congr rfl fun j _ ↦ h1 j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_pluckerVarWeight,
      sum_pluckerVarWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum1
    have : ∑ j : Fin n, w_b j = n * (k * q_h) := by linarith
    rw [this, ← mul_assoc, mul_comm n k, mul_assoc, hdn_h]
  have hPa_deg : P_a ∈ MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K
      (1 • d) := by
    rw [one_smul, MvPolynomial.mem_homogeneousSubmodule]
    exact isHomogeneous_of_mem_torusWeightSubmodule hk hwa_sum hPa_wt
  have hPb_deg : P_b ∈ MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K
      (1 • d) := by
    rw [one_smul, MvPolynomial.mem_homogeneousSubmodule]
    exact isHomogeneous_of_mem_torusWeightSubmodule hk hwb_sum hPb_wt
  let a_q : A := Ideal.Quotient.mk J P_a
  let b_q : A := Ideal.Quotient.mk J P_b
  have ha_deg : a_q ∈ 𝒜 (1 • d) := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hPa_deg
  have hb_deg : b_q ∈ 𝒜 (1 • d) := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hPb_deg
  have ha_wt : a_q ∈ 𝒲 w_a := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hPa_wt
  let u_val : Away 𝒜 (F h) := Away.mk 𝒜 (Graded.map_mem F hh_deg) 1 a_q ha_deg
  let v_val : Away 𝒜 (F h) := Away.mk 𝒜 (Graded.map_mem F hh_deg) 1 b_q hb_deg
  have huv : u_val * v_val = 1 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one,
      Away.val_mk, Away.val_mk, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one, Submonoid.coe_mul, pow_one]
    have hprod_P : P_a * P_b = P_h * P_h :=
      calc (MvPolynomial.X I_num.1 * P_rest I_den) * (MvPolynomial.X I_den.1 * P_rest I_num)
          = (MvPolynomial.X I_num.1 * P_rest I_num) *
              (MvPolynomial.X I_den.1 * P_rest I_den) := by ring
        _ = P_h * P_h := by rw [hX_mul_rest, hX_mul_rest]
    rw [hFh_eq]
    change Ideal.Quotient.mk J P_a * Ideal.Quotient.mk J P_b = _
    rw [← map_mul, hprod_P, map_mul]
  refine ⟨⟨u_val, v_val, huv, mul_comm u_val v_val ▸ huv⟩, fun γ hγ ↦ ?_⟩
  refine mk_mem_awayRootPiece hk hcop hJ hd_pos h hh_deg γ 1 a_q ha_deg w_a ha_wt fun j ↦ ?_
  have h1 : w_a j + pluckerVarWeight I_den.1 j = pluckerVarWeight I_num.1 j + k * q_h := by
    have := congrFun (hw_rest_add I_den) j
    simp only [w_a, Pi.add_apply] at this ⊢
    linarith
  have hwa_j : (w_a j : ℤ) + (pluckerVarWeight I_den.1 j : ℤ) =
      (pluckerVarWeight I_num.1 j : ℤ) + ((k * q_h : ℕ) : ℤ) := by exact_mod_cast h1
  have hhj := hγ j
  simp only [one_mul, q_h] at hwa_j ⊢
  push_cast at hwa_j ⊢
  linarith

/-- **Existence of a `T`-invariant monomial with Laurent chart trivialization at every semistable
point.** Assume `1 ≤ k`, `k < n`, `Nat.Coprime k n`, `[Field K]`, `[Infinite K]`, and
`pluckerIdealNat K n k ≤ J`. For every `x ∈ Proj.domainOpen F`:
1. There exists `I₀ ∈ pluckerSupportAtPoint J x` such that the bipartite support graph
   `bipartiteExchangeGraph (pluckerSupportAtPoint J x) I₀` on `Fin n` is connected;
2. There exist `d > 0`, `h : torusInvariantsSubalgebra hJ`, and `h ∈ AT.grading 𝒜 d` with
   `F h ∉ x.asHomogeneousIdeal` such that `Away 𝒜 (F h)` (with its `Away (AT.grading 𝒜) h`-algebra
   structure via `Away.map F h`) is isomorphic as an `Away (AT.grading 𝒜) h`-algebra to the Laurent
   polynomial ring `Localization.Away (∏ i : Fin (n - 1), MvPolynomial.X i)`. -/
theorem exists_tInvariant_monomial_of_semistable_point {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (hPluck : pluckerIdealNat K n k ≤ J)
    {x : let _ := gradedAlgebraPluckerTotalGrading hk hJ
      Proj (pluckerTotalGrading K k n J)}
    (hx : let _ := gradedAlgebraPluckerTotalGrading hk hJ
      let _ := gradedAlgebraTorusInvariants hk hJ
      x ∈ Proj.domainOpen
        ((torusInvariantsSubalgebra hJ).gradedVal (pluckerTotalGrading K k n J)).toGradedRingHom) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    let 𝒜 := pluckerTotalGrading K k n J
    let AT := torusInvariantsSubalgebra hJ
    let F := (AT.gradedVal 𝒜).toGradedRingHom
    (∃ I₀ ∈ pluckerSupportAtPoint J x,
      (bipartiteExchangeGraph (pluckerSupportAtPoint J x) I₀).Connected) ∧
    ∃ (d : ℕ) (_ : 0 < d) (h : AT) (_ : h ∈ AT.grading 𝒜 d),
      F h ∉ x.asHomogeneousIdeal ∧
      Nonempty (let _ : Algebra (Away (AT.grading 𝒜) h) (Away 𝒜 (F h)) := (Away.map F h).toAlgebra
        Away 𝒜 (F h) ≃ₐ[Away (AT.grading 𝒜) h]
          Localization.Away (∏ i : Fin (n - 1), MvPolynomial.X i :
            MvPolynomial (Fin (n - 1)) (Away (AT.grading 𝒜) h))) := by
  classical
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  let 𝒜 := pluckerTotalGrading K k n J
  let AT := torusInvariantsSubalgebra hJ
  let F := (AT.gradedVal 𝒜).toGradedRingHom
  let S := pluckerSupportAtPoint J x
  have hn1 : 1 ≤ n := lt_trans hk hkn
  obtain ⟨e₀, q₀, he₀_ne, he₀_supp, hq₀_pos, he₀_wt⟩ :=
    exists_balanced_monomial_of_mem_domainOpen hk hcop hJ hx
  obtain ⟨I₀, hI₀_e₀⟩ := he₀_ne
  have hI₀_S : I₀ ∈ S := he₀_supp I₀ hI₀_e₀
  have hS_exch : ∀ I₁ ∈ S, ∀ I₂ ∈ S, ∀ (p : Fin n) (hp₁ : p ∈ (I₁ : Finset (Fin n)))
      (hp₂ : p ∉ (I₂ : Finset (Fin n))),
      ∃ (q : Fin n) (hq₂ : q ∈ (I₂ : Finset (Fin n))) (hq₁ : q ∉ (I₁ : Finset (Fin n))),
        swapPluckerElem I₁ hp₁ hq₁ ∈ S ∧ swapPluckerElem I₂ hq₂ hp₂ ∈ S :=
    fun _ h1 _ h2 _ hp1 hp2 ↦ exists_swap_mem_pluckerSupportAtPoint hk hPluck x h1 h2 hp1 hp2
  have hG_conn : (bipartiteExchangeGraph S I₀).Connected :=
    connected_bipartiteExchangeGraph_of_exchange_closed hk hkn hcop hS_exch he₀_supp hq₀_pos
      he₀_wt hI₀_S
  refine ⟨⟨I₀, hI₀_S, hG_conn⟩, ?_⟩
  obtain ⟨c, hc_pos, hc_rel⟩ :=
    exists_positive_balanced_exponents_of_exchange_closed hk hkn hcop hS_exch ⟨I₀, hI₀_e₀⟩
      he₀_supp hq₀_pos he₀_wt
  obtain ⟨d, hd_pos, h, hh_deg, hFh_notMem, hmk_ratio_unit⟩ :=
    exists_positive_monomial_and_ratios hk hkn hcop hJ x hI₀_S c hc_pos hc_rel
  obtain ⟨edges, hadj, b, hb⟩ :=
    exists_spanning_tree_edges_of_connected hn1 (bipartiteExchangeGraph S I₀) hG_conn
  have hexists_u : ∀ r : Fin (n - 1), ∃ u : (Away 𝒜 (F h))ˣ,
      (u : Away 𝒜 (F h)) ∈ awayRootPiece hk hcop hJ hd_pos h hh_deg (b r) := fun r ↦ by
    have hadj_r := hadj r
    rw [bipartiteExchangeGraph_adj] at hadj_r
    rcases hadj_r with ⟨ha, hb_out, hswap⟩ | ⟨hb_in, ha_out, hswap⟩
    · obtain ⟨u, hu⟩ := hmk_ratio_unit ⟨swapPluckerElem I₀ ha hb_out, hswap⟩ ⟨I₀, hI₀_S⟩
      refine ⟨u, hu (b r) fun j ↦ ?_⟩
      rw [hb r, pluckerVarWeight_swapPluckerElem]
    · obtain ⟨u, hu⟩ := hmk_ratio_unit ⟨I₀, hI₀_S⟩ ⟨swapPluckerElem I₀ hb_in ha_out, hswap⟩
      refine ⟨u, hu (b r) fun j ↦ ?_⟩
      rw [hb r]
      have hsh := pluckerVarWeight_swapPluckerElem I₀ hb_in ha_out j
      simp only [rootEdge_val] at hsh ⊢
      linarith
  choose u hu using hexists_u
  let φ := Away.map F h
  let _ : Algebra (Away (AT.grading 𝒜) h) (Away 𝒜 (F h)) := φ.toAlgebra
  obtain ⟨hInt, hGM, hInj, hSurj0, hMap0⟩ :=
    gradedAlgebra_awayRootPiece hk hcop hJ hd_pos h hh_deg
  let ℬ (γ : RootLattice n) : Submodule (Away (AT.grading 𝒜) h) (Away 𝒜 (F h)) :=
    { carrier := awayRootPiece hk hcop hJ hd_pos h hh_deg γ
      zero_mem' := Submodule.zero_mem _
      add_mem' := Submodule.add_mem _
      smul_mem' := fun r z hz ↦ by
        change φ r * z ∈ _
        simpa [zero_add] using hGM.mul_mem (hMap0 r) hz }
  let _ : SetLike.GradedMonoid ℬ :=
    { one_mem := hGM.one_mem
      mul_mem := fun _ _ _ _ ha hb ↦ hGM.mul_mem ha hb }
  let _ : GradedAlgebra ℬ := DirectSum.IsInternal.gradedAlgebra
    (show DirectSum.IsInternal ℬ from hInt)
  obtain ⟨iso⟩ := laurent_trivialization_of_spanning_units ℬ hSurj0 hInj u b hu
  exact ⟨d, hd_pos, h, hh_deg, hFh_notMem, ⟨iso⟩⟩

end SupportAndExchange

/-! ### Section 3: Finite presentation, smooth quotient morphism, and smoothness equivalence -/

section SmoothnessEquivalence

/-- Local-at-source criterion via open immersions covering every point of the source scheme. -/
private theorem morphismProperty_of_forall_openImmersion (P : MorphismProperty Scheme.{u})
    {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop} [HasRingHomProperty P Q]
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hc : ∀ x : X, ∃ (Z : Scheme.{u}) (g : Z ⟶ X) (_ : IsOpenImmersion g),
      x ∈ Set.range g ∧ P (g ≫ f)) : P f := by
  classical
  choose Z g hg hx hp using hc
  have hcov : ⨆ x : X, (g x).opensRange = ⊤ := eq_top_iff.mpr fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  refine IsZariskiLocalAtSource.of_iSup_eq_top (fun x : X ↦ (g x).opensRange) hcov fun x ↦ ?_
  have heq : (IsOpenImmersion.isoOfRangeEq (g x) (g x).opensRange.ι
      (by simp)).inv ≫ g x = (g x).opensRange.ι :=
    IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  rw [← heq, Category.assoc, P.cancel_left_of_respectsIso]
  exact hp x

/-- Compatibility of `K`-algebra structures along `Away.map ((AT.gradedVal 𝒜).toGradedRingHom) h`.
-/
private theorem awayMap_gradedVal_algebraMap {K : Type u} [CommRing K] {k n d : ℕ}
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    [GradedAlgebra (pluckerTotalGrading K k n J)]
    [GradedAlgebra ((torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J))]
    (h : torusInvariantsSubalgebra hJ)
    (hh_deg : h ∈ (torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J) d)
    (r : K) :
    Away.map ((torusInvariantsSubalgebra hJ).gradedVal
        (pluckerTotalGrading K k n J)).toGradedRingHom h
        (algebraMap K
          (Away ((torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J)) h) r) =
      algebraMap K (Away (pluckerTotalGrading K k n J)
        (((torusInvariantsSubalgebra hJ).gradedVal (pluckerTotalGrading K k n J)).toGradedRingHom
          h)) r := by
  have hr_mem : algebraMap K (torusInvariantsSubalgebra hJ) r ∈
      (torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J) (0 • d) :=
    (zero_smul ℕ d).symm ▸ SetLike.algebraMap_mem_graded _ r
  have halg_eq : algebraMap K
      (Away ((torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J)) h) r =
      Away.mk _ hh_deg 0 (algebraMap K (torusInvariantsSubalgebra hJ) r) hr_mem := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_algebraMap, Away.val_mk,
      show (⟨h ^ 0, 0, rfl⟩ : Submonoid.powers h) = 1 from Subtype.ext (pow_zero h),
      IsScalarTower.algebraMap_apply K (torusInvariantsSubalgebra hJ) (Localization (.powers h)),
      Localization.mk_one_eq_algebraMap]
  rw [halg_eq, Away.map_mk]
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, HomogeneousLocalization.val_algebraMap,
    show (⟨(((torusInvariantsSubalgebra hJ).gradedVal
      (pluckerTotalGrading K k n J)).toGradedRingHom h) ^ 0, 0, rfl⟩ : Submonoid.powers _) = 1
      from Subtype.ext (pow_zero _),
    Localization.mk_one_eq_algebraMap,
    IsScalarTower.algebraMap_apply K (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
      (Localization _)]
  have hcoe := congrFun
    (Subalgebra.coe_gradedVal (torusInvariantsSubalgebra hJ) (pluckerTotalGrading K k n J))
    (algebraMap K (torusInvariantsSubalgebra hJ) r)
  change (algebraMap _ _) (((torusInvariantsSubalgebra hJ).gradedVal (pluckerTotalGrading K k n J))
    (algebraMap K (torusInvariantsSubalgebra hJ) r)) = _
  rw [hcoe]; rfl

/-- Auxiliary finiteness step: if `Away 𝒜 (F h)` has finite type over `K` and is isomorphic as an
`Away (AT.grading 𝒜) h`-algebra to a Laurent polynomial ring, then `Away (AT.grading 𝒜) h` is
finitely generated over `K`. -/
private theorem finiteType_away_of_laurent_equiv {K R B : Type*} [CommRing K] [CommRing R]
    [CommRing B] [Algebra K R] [Algebra K B] (φ : R →+* B)
    (hcomm : ∀ r : K, φ (algebraMap K R r) = algebraMap K B r)
    [Algebra.FiniteType K B] {m : ℕ}
    (iso : let _ : Algebra R B := φ.toAlgebra
      B ≃ₐ[R] Localization.Away (∏ i : Fin m, MvPolynomial.X i : MvPolynomial (Fin m) R)) :
    Algebra.FiniteType K R := by
  let _ : Algebra R B := φ.toAlgebra
  have _ : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq fun r ↦ (hcomm r).symm
  let retr : B →ₐ[K] R := ((laurentRetraction R m).comp iso.toAlgHom).restrictScalars K
  have hretr_surj : Function.Surjective retr :=
    (laurentRetraction_surjective R m).comp iso.surjective
  exact Algebra.FiniteType.of_surjective retr hretr_surj

/-- **The torus GIT quotient `Proj (AT.grading 𝒜)` is locally of finite presentation over
`Spec K`.** -/
theorem locallyOfFinitePresentation_torusQuotient {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (hPluck : pluckerIdealNat K n k ≤ J) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    LocallyOfFinitePresentation (torusQuotientToSpec hk hJ) := by
  classical
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  let F := ((torusInvariantsSubalgebra hJ).gradedVal
    (pluckerTotalGrading K k n J)).toGradedRingHom
  have _ : Surjective (Proj.partialMap F) := surjective_partialMap_torusQuotient hk hcop hJ
  refine morphismProperty_of_forall_openImmersion @LocallyOfFinitePresentation
      (torusQuotientToSpec hk hJ) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := (Proj.partialMap F).surjective y
  obtain ⟨-, d, hd, h, hh_deg, hFh_notMem, ⟨iso⟩⟩ :=
    exists_tInvariant_monomial_of_semistable_point hk hkn hcop hJ hPluck x.2
  refine ⟨Spec (.of (Away ((torusInvariantsSubalgebra hJ).grading
      (pluckerTotalGrading K k n J)) h)),
    Proj.awayι _ h hh_deg hd, inferInstance, ?_, ?_⟩
  · rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]
    change (Proj.partialMap F).base x ∈ ProjectiveSpectrum.basicOpen _ h
    rw [Proj.partialMap_base_apply]
    exact hFh_notMem
  · rw [awayι_torusQuotientToSpec, LocallyOfFinitePresentation.SpecMap_iff,
      CommRingCat.hom_ofHom, RingHom.finitePresentation_algebraMap,
      ← Algebra.FinitePresentation.of_finiteType]
    have hLFT_chart : LocallyOfFiniteType
        (Proj.awayι (pluckerTotalGrading K k n J) (F h) (Graded.map_mem F hh_deg) hd ≫
          Proj.toSpecCoeff (pluckerTotalGrading K k n J)) := inferInstance
    rw [Proj.awayι_toSpecCoeff, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),
      CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap] at hLFT_chart
    exact finiteType_away_of_laurent_equiv (Away.map F h)
      (awayMap_gradedVal_algebraMap hJ h hh_deg) iso

/-- **Smoothness of the torus GIT quotient morphism `π : X^{ss} ⟶ Proj (AT.grading 𝒜)`.** -/
theorem smooth_torusQuotient_partialMap {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (hPluck : pluckerIdealNat K n k ≤ J) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    Smooth (Proj.partialMap
      ((torusInvariantsSubalgebra hJ).gradedVal
        (pluckerTotalGrading K k n J)).toGradedRingHom) := by
  classical
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  let 𝒜 := pluckerTotalGrading K k n J
  let AT := torusInvariantsSubalgebra hJ
  let F := (AT.gradedVal 𝒜).toGradedRingHom
  refine morphismProperty_of_forall_openImmersion @Smooth (Proj.partialMap F) fun x ↦ ?_
  obtain ⟨-, d, hd, h, hh_deg, hFh_notMem, ⟨iso⟩⟩ :=
    exists_tInvariant_monomial_of_semistable_point hk hkn hcop hJ hPluck x.2
  refine ⟨Spec (.of (Away 𝒜 (F h))), Proj.domainAwayι F hd h hh_deg, inferInstance, ?_, ?_⟩
  · have hx_away : x.1 ∈ Set.range (Proj.awayι 𝒜 (F h) (Graded.map_mem F hh_deg) hd) := by
      rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι]; exact hFh_notMem
    obtain ⟨q, hq⟩ := hx_away
    refine ⟨q, (Proj.domainOpen F).ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, Proj.domainAwayι_ι, hq]; rfl
  · rw [Proj.domainAwayι_partialMap]
    let φ := Away.map F h
    let _ : Algebra (Away (AT.grading 𝒜) h) (Away 𝒜 (F h)) := φ.toAlgebra
    have _ : Algebra.IsStandardSmooth (Away (AT.grading 𝒜) h)
        (Localization.Away (∏ i : Fin (n - 1), MvPolynomial.X i :
          MvPolynomial (Fin (n - 1)) (Away (AT.grading 𝒜) h))) :=
      (isStandardSmoothOfRelativeDimension_laurent (Away (AT.grading 𝒜) h) (n - 1)).isStandardSmooth
    have hφ_ss : φ.IsStandardSmooth :=
      RingHom.isStandardSmooth_algebraMap.mpr (Algebra.IsStandardSmooth.of_algEquiv iso.symm)
    have _ : Smooth (Spec.map (CommRingCat.ofHom φ)) :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr hφ_ss.smooth
    exact smooth_comp _ _

/-- Combined smoothness and surjectivity of the torus GIT quotient morphism
`π : X^{ss} ⟶ Proj (AT.grading 𝒜)`. -/
theorem smooth_and_surjective_torusQuotient_map {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (hPluck : pluckerIdealNat K n k ≤ J) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    let F := ((torusInvariantsSubalgebra hJ).gradedVal
      (pluckerTotalGrading K k n J)).toGradedRingHom
    Smooth (Proj.partialMap F) ∧ Surjective (Proj.partialMap F) :=
  ⟨smooth_torusQuotient_partialMap hk hkn hcop hJ hPluck,
    surjective_partialMap_torusQuotient hk hcop hJ⟩

/-- **Smoothness criterion for torus GIT quotients in coprime Grassmannians.**
Over an infinite perfect field `K`, for `0 < k < n` with `Nat.Coprime k n` and any
torus-weight-homogeneous ideal `J` containing `pluckerIdealNat K n k`, the projective GIT quotient
`Y = Proj ((torusInvariantsSubalgebra hJ).grading (pluckerTotalGrading K k n J))` is smooth over
`Spec K` if and only if every semistable point of `X = Proj (pluckerTotalGrading K k n J)` lies in
the regular locus `X.regularLocus`. -/
theorem smooth_torusQuotient_iff_semistable_subset_regularLocus
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (hPluck : pluckerIdealNat K n k ≤ J) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    let 𝒜 := pluckerTotalGrading K k n J
    let AT := torusInvariantsSubalgebra hJ
    Smooth (torusQuotientToSpec hk hJ) ↔
      (Proj.domainOpen (AT.gradedVal 𝒜).toGradedRingHom : Set (Proj 𝒜)) ⊆
        (Proj 𝒜).regularLocus := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  let F := ((torusInvariantsSubalgebra hJ).gradedVal
    (pluckerTotalGrading K k n J)).toGradedRingHom
  let π := Proj.partialMap F
  have _ : LocallyOfFinitePresentation (torusQuotientToSpec hk hJ) :=
    locallyOfFinitePresentation_torusQuotient hk hkn hcop hJ hPluck
  have _ : Smooth π := smooth_torusQuotient_partialMap hk hkn hcop hJ hPluck
  have _ : Surjective π := surjective_partialMap_torusQuotient hk hcop hJ
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
    Scheme.Hom.smoothLocus_eq_regularLocus_of_perfectField (torusQuotientToSpec hk hJ)]
  constructor
  · intro hY_reg x hx
    let pt : (Proj.domainOpen F).toScheme := ⟨x, hx⟩
    have hxU : pt ∈ (Proj.domainOpen F).toScheme.regularLocus := by
      rw [← Scheme.Hom.preimage_regularLocus_of_smooth π, hY_reg]
      exact Set.mem_univ _
    rw [Scheme.regularLocus_opens, Set.mem_preimage, Scheme.Opens.ι_apply] at hxU
    exact hxU
  · intro hsub
    have hU_reg : (Proj.domainOpen F).toScheme.regularLocus = Set.univ := by
      ext z
      simp only [Set.mem_univ, iff_true]
      rw [Scheme.regularLocus_opens, Set.mem_preimage]
      have hz_eq : (Proj.domainOpen F).ι z = z.1 := rfl
      rw [hz_eq]
      exact hsub z.2
    rw [← Scheme.Hom.image_regularLocus_of_smooth_of_surjective π, hU_reg, Set.image_univ]
    exact Set.range_eq_univ.mpr π.surjective

/-- Equivalent formulation of `smooth_torusQuotient_iff_semistable_subset_regularLocus` in terms of
`AlgebraicGeometry.gitSemistableOpens`. -/
theorem smooth_torusQuotient_iff_gitSemistableOpens_subset_regularLocus
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (hPluck : pluckerIdealNat K n k ≤ J) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    let _ := mulSemiringActionSLDiagTorusQuotient hJ
    let _ := smulCommClassSLDiagTorusQuotient hJ
    let _ := isGradedMulSemiringAction_quotient_totalDegree hJ
    let _ := gradedAlgebraTorusInvariants hk hJ
    Smooth (torusQuotientToSpec hk hJ) ↔
      (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus K n)
        (pluckerTotalGrading K k n J) : Set (Proj (pluckerTotalGrading K k n J))) ⊆
        (Proj (pluckerTotalGrading K k n J)).regularLocus := by
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  let _ := smulCommClassSLDiagTorusQuotient hJ
  let _ := isGradedMulSemiringAction_quotient_totalDegree hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  rw [← domainOpen_gradedVal_eq_gitSemistableOpens hk hJ]
  exact smooth_torusQuotient_iff_semistable_subset_regularLocus hk hkn hcop hJ hPluck

end SmoothnessEquivalence

end Papers.arxiv_2112_08036
