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

public import PaperLib.AlgebraicGeometry.FlagVarieties.PluckerIdeal
public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.PartialMap
public import PaperLib.AlgebraicGeometry.Stability.HilbertMumford
public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.RingTheory.GradedAlgebra.Subalgebra

import Mathlib.Algebra.Polynomial.Roots

/-!
# Torus-Weight Grading, Diagonal Torus Action, and Invariant Subrings of Plücker Quotients

This module develops the multidegree (torus weight) grading on Plücker polynomial rings
`MvPolynomial (Set.powersetCard (Fin n) k) R`, proves homogeneity of the universal Plücker ideal
and its coordinate-vanishing extensions, constructs the diagonal maximal torus
`SLDiagTorus K n ≤ SL_n(K)` together with its graded action on any torus-weight-homogeneous
quotient `A = K[p_I] ⧸ J`, and characterizes the invariant subalgebra `A^T` over infinite fields.

## Main declarations

- `pluckerVarWeight`, `monomialTorusWeight`, `torusWeightSubmodule`,
  `gradedAlgebraTorusWeightSubmodule`: multidegree `(Fin n → ℕ)` grading on Plücker polynomial
  rings.
- `pluckerQuadric_mem_torusWeightSubmodule`, `pluckerIdealNat`,
  `isHomogeneous_pluckerIdealNat_totalDegree`, `isHomogeneous_pluckerIdealNat_torusWeight`,
  `isHomogeneous_pluckerIdealNat_sup_span_X`, `isHomogeneous_totalDegree_of_torusWeight`:
  homogeneity of the Plücker ideal and variable-span extensions for both total degree and torus
  weight.
- `SLDiagTorus`, `SLDiagTorus.toSL`, `SLDiagTorus.weightChar`, `SLDiagTorus.pairElem`,
  `instMulSemiringActionSLDiagTorusMvPoly`, `mulSemiringActionSLDiagTorusQuotient`,
  `isGradedMulSemiringAction_quotient_totalDegree`: diagonal torus group and graded actions on
  Plücker polynomial rings and torus-weight-homogeneous quotients.
- `mem_fixedPoints_subalgebra_iff_const_weight`, `isHomogeneous_fixedPoints_subalgebra`,
  `dvd_degree_of_mem_fixedPoints_subalgebra`, `domainOpen_gradedVal_eq_gitSemistableOpens`:
  exact characterization of `A^T` over infinite fields, `n ∣ m` divisibility when
  `Nat.Coprime k n`, and equality of the partial-map domain with `gitSemistableOpens`.

## Source correspondence

- Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the Grassmannian*
  (`arXiv:2112.08036`), Sections 1 and 5: diagonal torus action, Plücker multidegree, invariant
  subring, and semistable locus for `ℒ = ℳ^n`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08036

open AlgebraicGeometry DirectSum MvPolynomial Module.Grassmannian
open scoped BigOperators

/-! ### 1. Multidegree (Torus Weight) Grading on Plücker Polynomial Rings -/

section TorusWeight

/-- The torus weight vector `pluckerVarWeight I : Fin n → ℕ` of a Plücker index
`I : Set.powersetCard (Fin n) k`, equal to `1` on coordinates `j ∈ I` and `0` elsewhere. -/
@[expose]
def pluckerVarWeight {k n : ℕ} (I : Set.powersetCard (Fin n) k) : Fin n → ℕ :=
  fun j ↦ if j ∈ (I : Finset (Fin n)) then 1 else 0

/-- Definitional unfolding of `pluckerVarWeight`. -/
theorem pluckerVarWeight_def {k n : ℕ} (I : Set.powersetCard (Fin n) k) (j : Fin n) :
    pluckerVarWeight I j = if j ∈ (I : Finset (Fin n)) then 1 else 0 := rfl

/-- Sum of entries of `pluckerVarWeight I` equals `k`. -/
@[simp, grind =]
theorem sum_pluckerVarWeight {k n : ℕ} (I : Set.powersetCard (Fin n) k) :
    ∑ j : Fin n, pluckerVarWeight I j = k := by
  classical
  simp only [pluckerVarWeight_def, Finset.sum_boole, Nat.cast_id]
  have h : Finset.filter (fun j : Fin n ↦ j ∈ (I : Finset (Fin n))) Finset.univ =
      (I : Finset (Fin n)) := by
    ext j
    simp
  rw [h, Set.powersetCard.card_eq]

/-- The multidegree (torus weight) of a monomial exponent `d : Set.powersetCard (Fin n) k →₀ ℕ`,
defined as `Finsupp.weight pluckerVarWeight d`. -/
@[expose]
noncomputable def monomialTorusWeight {k n : ℕ} (d : Set.powersetCard (Fin n) k →₀ ℕ) :
    Fin n → ℕ :=
  Finsupp.weight pluckerVarWeight d

/-- Definitional expansion of `monomialTorusWeight` as a finite sum over `d.support`. -/
theorem monomialTorusWeight_def {k n : ℕ} (d : Set.powersetCard (Fin n) k →₀ ℕ) (j : Fin n) :
    monomialTorusWeight d j = ∑ I ∈ d.support, d I * pluckerVarWeight I j := by
  simp [monomialTorusWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]

/-- `monomialTorusWeight` of `0` is `0`. -/
@[simp, grind =]
theorem monomialTorusWeight_zero {k n : ℕ} :
    monomialTorusWeight (0 : Set.powersetCard (Fin n) k →₀ ℕ) = 0 :=
  map_zero _

/-- `monomialTorusWeight` is additive in the monomial exponent. -/
@[simp, grind =]
theorem monomialTorusWeight_add {k n : ℕ} (d₁ d₂ : Set.powersetCard (Fin n) k →₀ ℕ) :
    monomialTorusWeight (d₁ + d₂) = monomialTorusWeight d₁ + monomialTorusWeight d₂ :=
  map_add _ d₁ d₂

/-- `monomialTorusWeight` of a single variable power `Finsupp.single I e`. -/
@[simp, grind =]
theorem monomialTorusWeight_single {k n : ℕ} (I : Set.powersetCard (Fin n) k) (e : ℕ) :
    monomialTorusWeight (Finsupp.single I e) = e • pluckerVarWeight I := by
  ext j
  simp [monomialTorusWeight, Finsupp.weight_apply]

/-- The sum of the coordinates of `monomialTorusWeight d` equals `k` times the total degree of
`d`. -/
@[simp, grind =]
theorem sum_monomialTorusWeight {k n : ℕ} (d : Set.powersetCard (Fin n) k →₀ ℕ) :
    ∑ j : Fin n, monomialTorusWeight d j = k * d.sum fun _ e ↦ e := by
  simp only [monomialTorusWeight_def, Finsupp.sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_pluckerVarWeight, mul_comm _ k, ← Finset.mul_sum]

/-- The submodule of polynomials in `MvPolynomial (Set.powersetCard (Fin n) k) R` that are
weighted homogeneous of torus weight `w : Fin n → ℕ`. -/
@[expose]
noncomputable def torusWeightSubmodule (R : Type*) [CommSemiring R] (k n : ℕ) (w : Fin n → ℕ) :
    Submodule R (MvPolynomial (Set.powersetCard (Fin n) k) R) :=
  MvPolynomial.weightedHomogeneousSubmodule R (pluckerVarWeight (k := k) (n := n)) w

/-- Definitional unfolding of `torusWeightSubmodule`. -/
theorem torusWeightSubmodule_def (R : Type*) [CommSemiring R] (k n : ℕ) (w : Fin n → ℕ) :
    torusWeightSubmodule R k n w =
      MvPolynomial.weightedHomogeneousSubmodule R (pluckerVarWeight (k := k) (n := n)) w := rfl

/-- Membership characterization for `torusWeightSubmodule`. -/
@[simp, grind =]
theorem mem_torusWeightSubmodule_iff {R : Type*} [CommSemiring R] {k n : ℕ} {w : Fin n → ℕ}
    {p : MvPolynomial (Set.powersetCard (Fin n) k) R} :
    p ∈ torusWeightSubmodule R k n w ↔
      ∀ ⦃d⦄, p.coeff d ≠ 0 → monomialTorusWeight d = w := Iff.rfl

/-- The `(Fin n → ℕ)`-graded algebra structure on `MvPolynomial (Set.powersetCard (Fin n) k) R`
induced by `torusWeightSubmodule R k n`. -/
@[instance_reducible, expose]
noncomputable def gradedAlgebraTorusWeightSubmodule (R : Type*) [CommSemiring R] (k n : ℕ) :
    GradedAlgebra (torusWeightSubmodule R k n) :=
  MvPolynomial.weightedGradedAlgebra R (pluckerVarWeight (k := k) (n := n))

/-- Every Plücker variable `MvPolynomial.X I` is torus-weight-homogeneous of weight
`pluckerVarWeight I`. -/
theorem X_mem_torusWeightSubmodule (R : Type*) [CommRing R] {k n : ℕ}
    (I : Set.powersetCard (Fin n) k) :
    (MvPolynomial.X I : MvPolynomial (Set.powersetCard (Fin n) k) R) ∈
      torusWeightSubmodule R k n (pluckerVarWeight I) :=
  MvPolynomial.isWeightedHomogeneous_X R pluckerVarWeight I

/-- Every torus-weight-homogeneous polynomial of weight `w` with `∑ j, w j = k * m` and `0 < k`
is total-degree homogeneous of degree `m`. -/
theorem isHomogeneous_of_mem_torusWeightSubmodule {R : Type*} [CommSemiring R] {k n m : ℕ}
    (hk : 0 < k) {w : Fin n → ℕ} (hw : ∑ j : Fin n, w j = k * m)
    {p : MvPolynomial (Set.powersetCard (Fin n) k) R}
    (hp : p ∈ torusWeightSubmodule R k n w) :
    p.IsHomogeneous m := by
  intro d hd
  have hwd : monomialTorusWeight d = w := hp hd
  have hsum := sum_monomialTorusWeight d
  rw [hwd, hw] at hsum
  have hdeg : d.sum (fun _ e ↦ e) = m := Nat.eq_of_mul_eq_mul_left hk hsum.symm
  simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg

/-- For `k > 0`, any torus-weight-homogeneous polynomial is total-degree homogeneous. -/
theorem exists_isHomogeneous_of_mem_torusWeightSubmodule {R : Type*} [CommSemiring R] {k n : ℕ}
    (hk : 0 < k) {w : Fin n → ℕ} {p : MvPolynomial (Set.powersetCard (Fin n) k) R}
    (hp : p ∈ torusWeightSubmodule R k n w) :
    ∃ m : ℕ, p.IsHomogeneous m := by
  by_cases hp0 : p = 0
  · exact ⟨0, hp0 ▸ MvPolynomial.isHomogeneous_zero _ R 0⟩
  · obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hp0
    have hcoeff : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    refine ⟨d.sum fun _ e ↦ e, isHomogeneous_of_mem_torusWeightSubmodule hk ?_ hp⟩
    have hwd : monomialTorusWeight d = w := hp hcoeff
    rw [← hwd, sum_monomialTorusWeight]

/-- For a tuple `σ : Fin k → Fin n`, the tuple weight counts occurrences of each `j : Fin n`. -/
private def tupleWeight {k n : ℕ} (σ : Fin k → Fin n) : Fin n → ℕ :=
  fun j ↦ (Finset.univ.filter fun t : Fin k ↦ σ t = j).card

private theorem tupleWeight_eq_pluckerVarWeight_of_injective {k n : ℕ} {σ : Fin k → Fin n}
    (hσ : Function.Injective σ) :
    tupleWeight σ = pluckerVarWeight (Set.powersetCard.ofFinEmb k (Fin n) ⟨σ, hσ⟩) := by
  classical
  ext j
  rw [tupleWeight, pluckerVarWeight_def]
  have hmem : j ∈ (Set.powersetCard.ofFinEmb k (Fin n) ⟨σ, hσ⟩ : Finset (Fin n)) ↔
      j ∈ Set.range σ := by
    rw [Set.powersetCard.mem_coe_iff, Set.powersetCard.mem_ofFinEmb_iff_mem_range]
    rfl
  split_ifs with hj
  · obtain ⟨t, rfl⟩ := hmem.mp hj
    have hfilt : Finset.univ.filter (fun s : Fin k ↦ σ s = σ t) = {t} := by
      ext s
      simp [hσ.eq_iff]
    rw [hfilt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ ht
    exact hj (hmem.mpr ⟨t, ht⟩)

private theorem signedPluckerVar_mem_torusWeightSubmodule (R : Type*) [CommRing R] {k n : ℕ}
    (σ : Fin k → Fin n) :
    signedPluckerVar R σ ∈ torusWeightSubmodule R k n (tupleWeight σ) := by
  classical
  rw [signedPluckerVar_def]
  split_ifs with h
  · rw [tupleWeight_eq_pluckerVarWeight_of_injective h]
    exact (torusWeightSubmodule R k n _).toAddSubgroup.zsmul_mem (X_mem_torusWeightSubmodule R _) _
  · exact Submodule.zero_mem _

private theorem tupleWeight_snoc_add_succAbove {m n : ℕ} (A : Fin m → Fin n)
    (B : Fin (m + 2) → Fin n) (r : Fin (m + 2)) :
    tupleWeight (Fin.snoc (α := fun _ ↦ Fin n) A (B r)) + tupleWeight (B ∘ r.succAbove) =
      tupleWeight A + tupleWeight B := by
  classical
  ext j
  simp only [Pi.add_apply, tupleWeight]
  have hsnoc : (Finset.univ.filter fun t : Fin (m + 1) ↦
      Fin.snoc (α := fun _ ↦ Fin n) A (B r) t = j).card =
      (Finset.univ.filter fun t : Fin m ↦ A t = j).card + (if B r = j then 1 else 0) := by
    have h1 := Fin.sum_univ_castSucc
      (f := fun t : Fin (m + 1) ↦ if Fin.snoc (α := fun _ ↦ Fin n) A (B r) t = j then 1 else 0)
    simpa [Finset.sum_boole, Nat.cast_id] using h1
  have hB : (Finset.univ.filter fun t : Fin (m + 2) ↦ B t = j).card =
      (Finset.univ.filter fun t : Fin (m + 1) ↦ B (r.succAbove t) = j).card +
        (if B r = j then 1 else 0) := by
    have hsplit := Fin.sum_univ_succAbove (f := fun t : Fin (m + 2) ↦ if B t = j then 1 else 0) r
    simpa [Finset.sum_boole, Nat.cast_id, add_comm] using hsplit
  simp only [Function.comp_apply]
  omega

/-- Every quadratic Plücker polynomial `pluckerQuadric R A B` is torus-weight-homogeneous of weight
`fun j ↦ #{t | A t = j} + #{t | B t = j}`. -/
theorem pluckerQuadric_mem_torusWeightSubmodule (R : Type*) [CommRing R] {m n : ℕ}
    (A : Fin m → Fin n) (B : Fin (m + 2) → Fin n) :
    pluckerQuadric R A B ∈ torusWeightSubmodule R (m + 1) n
      (fun j ↦ (Finset.univ.filter fun t : Fin m ↦ A t = j).card +
        (Finset.univ.filter fun t : Fin (m + 2) ↦ B t = j).card) := by
  rw [pluckerQuadric_def]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  have h1 := signedPluckerVar_mem_torusWeightSubmodule R (Fin.snoc (α := fun _ ↦ Fin n) A (B r))
  have h2 := signedPluckerVar_mem_torusWeightSubmodule R (B ∘ r.succAbove)
  have hmul : signedPluckerVar R (Fin.snoc A (B r)) * signedPluckerVar R (B ∘ r.succAbove) ∈
      torusWeightSubmodule R (m + 1) n (tupleWeight A + tupleWeight B) := by
    rw [← tupleWeight_snoc_add_succAbove A B r]
    exact MvPolynomial.weightedHomogeneousSubmodule_mul pluckerVarWeight _ _
      (Submodule.mul_mem_mul h1 h2)
  have hsign : (-1 : MvPolynomial (Set.powersetCard (Fin n) (m + 1)) R) ^ (r : ℕ) =
      MvPolynomial.C ((-1 : R) ^ (r : ℕ)) := by
    simp
  rw [mul_assoc, hsign, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ hmul

/-- The universal Plücker ideal `pluckerIdealNat R n k` for all `k : ℕ`: `⊥` when `k = 0`, and
`Module.Grassmannian.pluckerIdeal R (Fin n) m` when `k = m + 1`. -/
@[expose]
noncomputable def pluckerIdealNat (R : Type*) [CommRing R] (n : ℕ) :
    (k : ℕ) → Ideal (MvPolynomial (Set.powersetCard (Fin n) k) R)
  | 0 => ⊥
  | m + 1 => Module.Grassmannian.pluckerIdeal R (Fin n) m

/-- Definitional formula for `pluckerIdealNat` at `0`. -/
@[simp]
theorem pluckerIdealNat_zero (R : Type*) [CommRing R] (n : ℕ) :
    pluckerIdealNat R n 0 = ⊥ := rfl

/-- Definitional formula for `pluckerIdealNat` at `m + 1`. -/
@[simp]
theorem pluckerIdealNat_succ (R : Type*) [CommRing R] (n m : ℕ) :
    pluckerIdealNat R n (m + 1) = Module.Grassmannian.pluckerIdeal R (Fin n) m := rfl

/-- `pluckerIdealNat R n k` is homogeneous with respect to the total-degree grading. -/
theorem isHomogeneous_pluckerIdealNat_totalDegree (R : Type*) [CommRing R] (n k : ℕ) :
    let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := R)
    (pluckerIdealNat R n k).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) R) := by
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := R)
  cases k with
  | zero =>
    rw [pluckerIdealNat_zero]
    intro m p hp
    rw [Ideal.mem_bot] at hp ⊢
    simp [hp]
  | succ m =>
    rw [pluckerIdealNat_succ, pluckerIdeal_def]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨A, B, rfl⟩
    exact ⟨2, isHomogeneous_pluckerQuadric R A B⟩

/-- `pluckerIdealNat R n k` is homogeneous with respect to the torus-weight grading
`torusWeightSubmodule R k n`. -/
theorem isHomogeneous_pluckerIdealNat_torusWeight (R : Type*) [CommRing R] (n k : ℕ) :
    let _ := gradedAlgebraTorusWeightSubmodule R k n
    (pluckerIdealNat R n k).IsHomogeneous (torusWeightSubmodule R k n) := by
  dsimp only
  let _ := gradedAlgebraTorusWeightSubmodule R k n
  cases k with
  | zero =>
    rw [pluckerIdealNat_zero]
    intro w p hp
    rw [Ideal.mem_bot] at hp ⊢
    simp [hp]
  | succ m =>
    rw [pluckerIdealNat_succ, pluckerIdeal_def]
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨A, B, rfl⟩
    exact ⟨_, pluckerQuadric_mem_torusWeightSubmodule R A B⟩

/-- For any subset `S` of Plücker variables, the ideal `pluckerIdealNat R n k ⊔ ⟨X_I : I ∈ S⟩` is
homogeneous with respect to both total degree and torus weight. -/
theorem isHomogeneous_pluckerIdealNat_sup_span_X (R : Type*) [CommRing R] (n k : ℕ)
    (S : Set (Set.powersetCard (Fin n) k)) :
    (let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := R);
      (pluckerIdealNat R n k ⊔ Ideal.span (MvPolynomial.X '' S)).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) R)) ∧
    (let _ := gradedAlgebraTorusWeightSubmodule R k n;
      (pluckerIdealNat R n k ⊔ Ideal.span (MvPolynomial.X '' S)).IsHomogeneous
        (torusWeightSubmodule R k n)) := by
  constructor
  · dsimp only
    let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := R)
    refine Ideal.IsHomogeneous.sup (isHomogeneous_pluckerIdealNat_totalDegree R n k) ?_
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨I, -, rfl⟩
    exact ⟨1, MvPolynomial.isHomogeneous_X R I⟩
  · dsimp only
    let _ := gradedAlgebraTorusWeightSubmodule R k n
    refine Ideal.IsHomogeneous.sup (isHomogeneous_pluckerIdealNat_torusWeight R n k) ?_
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ ⟨I, -, rfl⟩
    exact ⟨pluckerVarWeight I, X_mem_torusWeightSubmodule R I⟩

/-- Any torus-weight-homogeneous ideal `J` of `MvPolynomial (Set.powersetCard (Fin n) k) R` with
`0 < k` is also homogeneous for the total-degree grading. -/
theorem isHomogeneous_totalDegree_of_torusWeight {R : Type*} [CommRing R] {k n : ℕ} (hk : 0 < k)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) R)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule R k n
      J.IsHomogeneous (torusWeightSubmodule R k n)) :
    let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := R)
    J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) R) := by
  classical
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := R)
  intro m p hp
  have hcomp : ∀ w : Fin n → ℕ,
      MvPolynomial.weightedHomogeneousComponent (pluckerVarWeight (k := k) (n := n)) w p ∈ J :=
    fun w ↦ MvPolynomial.weightedHomogeneousComponent_mem_of_mem R pluckerVarWeight hJ hp w
  have hdeg_eq : (DirectSum.decompose
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) R) p m :
      MvPolynomial (Set.powersetCard (Fin n) k) R) =
      ∑ w ∈ (Finset.image (monomialTorusWeight (k := k) (n := n)) p.support).filter
        (fun w ↦ ∑ j, w j = k * m),
        MvPolynomial.weightedHomogeneousComponent (pluckerVarWeight (k := k) (n := n)) w p := by
    ext d
    rw [show (DirectSum.decompose
        (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) R) p m :
        MvPolynomial (Set.powersetCard (Fin n) k) R) = MvPolynomial.homogeneousComponent m p from
      MvPolynomial.weightedDecomposition.decompose'_apply R (1 : Set.powersetCard (Fin n) k → ℕ)
        p m,
      MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    by_cases hpd : p.coeff d = 0
    · simp [hpd]
    · have hd_supp : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hpd
      by_cases hdm : d.sum (fun _ e ↦ e) = m
      · have hdeg1 : d.degree = m := by
          rw [Finsupp.degree_eq_weight_one]
          simpa [Finsupp.weight_apply, Finsupp.sum] using hdm
        have hmem_filt : monomialTorusWeight d ∈
            (Finset.image (monomialTorusWeight (k := k) (n := n)) p.support).filter
              (fun w ↦ ∑ j, w j = k * m) := by
          rw [Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨d, hd_supp, rfl⟩, by rw [sum_monomialTorusWeight, hdm]⟩
        simp only [hdeg1, ↓reduceIte]
        rw [Finset.sum_eq_single (monomialTorusWeight d)]
        · simp [monomialTorusWeight]
        · intro w _ hw
          have hw' : (Finsupp.weight pluckerVarWeight) d ≠ w := Ne.symm hw
          simp [hw']
        · intro hnot
          exact absurd hmem_filt hnot
      · have hdeg1 : d.degree ≠ m := by
          rw [Finsupp.degree_eq_weight_one]
          simpa [Finsupp.weight_apply, Finsupp.sum] using hdm
        simp only [hdeg1, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        rw [Finset.mem_filter] at hw
        have hne : (Finsupp.weight pluckerVarWeight) d ≠ w := by
          intro hwd
          apply hdm
          have hsum := sum_monomialTorusWeight d
          rw [show monomialTorusWeight d = w from hwd, hw.2] at hsum
          exact Nat.eq_of_mul_eq_mul_left hk hsum.symm
        simp [hne]
  rw [hdeg_eq]
  exact J.sum_mem fun w _ ↦ hcomp w

end TorusWeight

/-! ### 2. Diagonal Torus `SLDiagTorus K n` Action and Exact Invariant Subring -/

section DiagonalTorus

/-- The diagonal maximal torus `T = SLDiagTorus K n` in `SL_n(K)`: tuples `t : Fin n → Kˣ` with
product `∏ i, t i = 1`. -/
@[ext]
structure SLDiagTorus (K : Type*) [CommRing K] (n : ℕ) where
  /-- The diagonal entries of the torus element. -/
  val : Fin n → Kˣ
  /-- The determinant-one condition `∏ i, val i = 1`. -/
  prod_eq_one : ∏ i : Fin n, val i = 1

namespace SLDiagTorus

variable {K : Type*} [CommRing K] {n : ℕ}

/-- `SLDiagTorus K n` forms a commutative group under componentwise multiplication. -/
instance instCommGroup : CommGroup (SLDiagTorus K n) where
  mul t₁ t₂ := ⟨t₁.val * t₂.val, by
    simp [Finset.prod_mul_distrib, t₁.prod_eq_one, t₂.prod_eq_one]⟩
  one := ⟨1, by simp⟩
  inv t := ⟨t.val⁻¹, by simp [Finset.prod_inv_distrib, t.prod_eq_one]⟩
  mul_assoc a b c := by ext i; exact congrArg Units.val (mul_assoc (a.val i) (b.val i) (c.val i))
  one_mul a := by ext i; exact congrArg Units.val (one_mul (a.val i))
  mul_one a := by ext i; exact congrArg Units.val (mul_one (a.val i))
  inv_mul_cancel a := by ext i; exact congrArg Units.val (inv_mul_cancel (a.val i))
  mul_comm a b := by ext i; exact congrArg Units.val (mul_comm (a.val i) (b.val i))

@[simp, grind =] theorem one_val (i : Fin n) : (1 : SLDiagTorus K n).val i = 1 := rfl
@[simp, grind =] theorem mul_val (t₁ t₂ : SLDiagTorus K n) (i : Fin n) :
    (t₁ * t₂).val i = t₁.val i * t₂.val i := rfl
@[simp, grind =] theorem inv_val (t : SLDiagTorus K n) (i : Fin n) :
    t⁻¹.val i = (t.val i)⁻¹ := rfl

/-- The canonical group homomorphism embedding `SLDiagTorus K n` as diagonal matrices in
`SL(n, K)`. -/
def toSL : SLDiagTorus K n →* Matrix.SpecialLinearGroup (Fin n) K where
  toFun t := ⟨Matrix.diagonal fun i ↦ (t.val i : K), by
    rw [Matrix.det_diagonal]
    have h := congrArg (Units.val : Kˣ → K) t.prod_eq_one
    simpa [Units.coe_prod] using h⟩
  map_one' := by
    ext i j
    change Matrix.diagonal (fun k ↦ ((1 : SLDiagTorus K n).val k : K)) i j =
      (1 : Matrix (Fin n) (Fin n) K) i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  map_mul' t₁ t₂ := by
    ext i j
    change Matrix.diagonal (fun k ↦ ((t₁ * t₂).val k : K)) i j =
      (Matrix.diagonal (fun k ↦ (t₁.val k : K)) * Matrix.diagonal (fun k ↦ (t₂.val k : K))) i j
    rw [Matrix.diagonal_mul_diagonal]
    simp [Matrix.diagonal_apply]

/-- Evaluation of `SLDiagTorus.toSL` at matrix entries. -/
@[simp, grind =]
theorem toSL_apply (t : SLDiagTorus K n) (i j : Fin n) :
    (t.toSL : Matrix (Fin n) (Fin n) K) i j = if i = j then (t.val i : K) else 0 := by
  change Matrix.diagonal (fun k ↦ (t.val k : K)) i j = _
  simp [Matrix.diagonal_apply]

/-- `SLDiagTorus.toSL` is injective. -/
theorem toSL_injective : Function.Injective (toSL (K := K) (n := n)) := by
  intro t₁ t₂ h
  ext i
  have hij := congrArg (fun M : Matrix.SpecialLinearGroup (Fin n) K ↦ M.1 i i) h
  simpa [toSL_apply] using hij

/-- The character `weightChar t w = ∏ j, (t.val j : K) ^ w j` evaluated on a weight
`w : Fin n → ℕ`. -/
@[expose]
def weightChar (t : SLDiagTorus K n) (w : Fin n → ℕ) : K :=
  ∏ j : Fin n, (t.val j : K) ^ w j

/-- Definitional unfolding of `SLDiagTorus.weightChar`. -/
theorem weightChar_def (t : SLDiagTorus K n) (w : Fin n → ℕ) :
    t.weightChar w = ∏ j : Fin n, (t.val j : K) ^ w j := rfl

@[simp, grind =]
theorem weightChar_one (w : Fin n → ℕ) : (1 : SLDiagTorus K n).weightChar w = 1 := by
  simp [weightChar_def]

@[simp, grind =]
theorem weightChar_mul (t₁ t₂ : SLDiagTorus K n) (w : Fin n → ℕ) :
    (t₁ * t₂).weightChar w = t₁.weightChar w * t₂.weightChar w := by
  simp [weightChar_def, mul_pow, Finset.prod_mul_distrib]

@[simp, grind =]
theorem weightChar_zero (t : SLDiagTorus K n) : t.weightChar 0 = 1 := by
  simp [weightChar_def]

@[simp, grind =]
theorem weightChar_add (t : SLDiagTorus K n) (w₁ w₂ : Fin n → ℕ) :
    t.weightChar (w₁ + w₂) = t.weightChar w₁ * t.weightChar w₂ := by
  simp [weightChar_def, pow_add, Finset.prod_mul_distrib]

/-- For a constant weight `fun _ ↦ d`, `t.weightChar (fun _ ↦ d) = 1`. -/
@[simp]
theorem weightChar_const (t : SLDiagTorus K n) (d : ℕ) :
    t.weightChar (fun _ ↦ d) = 1 := by
  rw [weightChar_def, Finset.prod_pow]
  have h2 := congrArg (Units.val : Kˣ → K) t.prod_eq_one
  rw [Units.coe_prod, Units.val_one] at h2
  rw [h2, one_pow]

/-- The character on `pluckerVarWeight I` equals `∏ j ∈ I, t.val j`. -/
theorem weightChar_pluckerVarWeight {k : ℕ} (t : SLDiagTorus K n)
    (I : Set.powersetCard (Fin n) k) :
    t.weightChar (pluckerVarWeight I) = ∏ j ∈ (I : Finset (Fin n)), (t.val j : K) := by
  classical
  rw [weightChar_def]
  trans ∏ j : Fin n, if j ∈ (I : Finset (Fin n)) then (t.val j : K) else 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [pluckerVarWeight_def]
    split_ifs <;> simp
  · rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    ext j
    simp

/-- The one-parameter torus element `pairElem hab c` with `c` at coordinate `a`, `c⁻¹` at
coordinate `b` (`a ≠ b`), and `1` elsewhere. -/
def pairElem {a b : Fin n} (hab : a ≠ b) (c : Kˣ) : SLDiagTorus K n where
  val i := if i = a then c else if i = b then c⁻¹ else 1
  prod_eq_one := by
    classical
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb]
    have hrest : ∏ i ∈ (Finset.univ.erase a).erase b,
        (if i = a then c else if i = b then c⁻¹ else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hne1 : i ≠ b := (Finset.mem_erase.mp hi).1
      have hne2 : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hne2, hne1]
    simp [hrest, hab.symm]

/-- Evaluating `weightChar` on `pairElem hab c` yields `(c : K) ^ w a * ((c⁻¹ : Kˣ) : K) ^ w b`. -/
theorem weightChar_pairElem {a b : Fin n} (hab : a ≠ b) (c : Kˣ) (w : Fin n → ℕ) :
    (pairElem hab c).weightChar w = (c : K) ^ w a * ((c⁻¹ : Kˣ) : K) ^ w b := by
  classical
  rw [weightChar_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb]
  simp only [pairElem, ↓reduceIte, hab.symm]
  have hrest : ∏ i ∈ (Finset.univ.erase a).erase b,
      (((if i = a then c else if i = b then c⁻¹ else 1 : Kˣ) : K) ^ w i) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne1 : i ≠ b := (Finset.mem_erase.mp hi).1
    have hne2 : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp [hne2, hne1]
  rw [hrest, mul_one]

/-- The `K`-algebra endomorphism of `MvPolynomial (Set.powersetCard (Fin n) k) K` induced by a
diagonal torus element `t : SLDiagTorus K n`. -/
noncomputable def mvPolyAlgHom {k : ℕ} (t : SLDiagTorus K n) :
    MvPolynomial (Set.powersetCard (Fin n) k) K →ₐ[K]
      MvPolynomial (Set.powersetCard (Fin n) k) K :=
  MvPolynomial.aeval fun I ↦ (t.weightChar (pluckerVarWeight I)) • MvPolynomial.X I

@[simp, grind =]
theorem mvPolyAlgHom_X {k : ℕ} (t : SLDiagTorus K n) (I : Set.powersetCard (Fin n) k) :
    t.mvPolyAlgHom (MvPolynomial.X I) = (t.weightChar (pluckerVarWeight I)) • MvPolynomial.X I :=
  MvPolynomial.aeval_X _ I

theorem mvPolyAlgHom_one {k : ℕ} :
    (1 : SLDiagTorus K n).mvPolyAlgHom (k := k) = AlgHom.id K _ := by
  refine MvPolynomial.algHom_ext fun I ↦ ?_
  simp

theorem mvPolyAlgHom_mul {k : ℕ} (t₁ t₂ : SLDiagTorus K n) :
    (t₁ * t₂).mvPolyAlgHom (k := k) = t₁.mvPolyAlgHom.comp t₂.mvPolyAlgHom := by
  refine MvPolynomial.algHom_ext fun I ↦ ?_
  simp [smul_smul, mul_comm]

/-- On a monomial, `t.mvPolyAlgHom` scales by `t.weightChar (monomialTorusWeight d)`. -/
theorem mvPolyAlgHom_monomial {k : ℕ} (t : SLDiagTorus K n)
    (d : Set.powersetCard (Fin n) k →₀ ℕ) (r : K) :
    t.mvPolyAlgHom (MvPolynomial.monomial d r) =
      t.weightChar (monomialTorusWeight d) • MvPolynomial.monomial d r := by
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, map_finsuppProd]
  simp_rw [map_pow, mvPolyAlgHom_X, smul_pow, smul_eq_C_mul]
  rw [Finsupp.prod_mul]
  have hprod : (d.prod fun I e ↦
      (MvPolynomial.C (t.weightChar (pluckerVarWeight I) ^ e) :
        MvPolynomial (Set.powersetCard (Fin n) k) K)) =
      MvPolynomial.C (t.weightChar (monomialTorusWeight d)) := by
    rw [← map_finsuppProd]
    congr 1
    simp only [Finsupp.prod, weightChar_def, ← Finset.prod_pow]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [monomialTorusWeight_def]
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
    refine congrArg ((t.val j : K) ^ ·) ?_
    refine Finset.sum_congr rfl fun I _ ↦ mul_comm _ _
  rw [hprod]
  ring

end SLDiagTorus

/-- The multiplicative semiring action of `SLDiagTorus K n` on the Plücker polynomial ring
`MvPolynomial (Set.powersetCard (Fin n) k) K`. -/
noncomputable instance instMulSemiringActionSLDiagTorusMvPoly {K : Type*} [CommRing K]
    {k n : ℕ} :
    MulSemiringAction (SLDiagTorus K n) (MvPolynomial (Set.powersetCard (Fin n) k) K) where
  smul t p := t.mvPolyAlgHom p
  one_smul p := by
    change (1 : SLDiagTorus K n).mvPolyAlgHom p = p
    simp [SLDiagTorus.mvPolyAlgHom_one]
  mul_smul t₁ t₂ p := by
    change (t₁ * t₂).mvPolyAlgHom p = t₁.mvPolyAlgHom (t₂.mvPolyAlgHom p)
    rw [SLDiagTorus.mvPolyAlgHom_mul]; rfl
  smul_zero t := map_zero _
  smul_add t p q := map_add _ p q
  smul_one t := map_one _
  smul_mul t p q := map_mul _ p q

/-- The action of `SLDiagTorus K n` commutes with `K`-scalar multiplication on Plücker
polynomials. -/
instance instSMulCommClassSLDiagTorusMvPoly {K : Type*} [CommRing K] {k n : ℕ} :
    SMulCommClass (SLDiagTorus K n) K (MvPolynomial (Set.powersetCard (Fin n) k) K) where
  smul_comm t r p := by
    change t.mvPolyAlgHom (r • p) = r • t.mvPolyAlgHom p
    exact map_smul _ r p

/-- Action of `SLDiagTorus K n` on a Plücker variable `MvPolynomial.X I`. -/
@[simp, grind =]
theorem slDiagTorus_smul_X {K : Type*} [CommRing K] {k n : ℕ} (t : SLDiagTorus K n)
    (I : Set.powersetCard (Fin n) k) :
    t • (MvPolynomial.X I : MvPolynomial (Set.powersetCard (Fin n) k) K) =
      (∏ j ∈ (I : Finset (Fin n)), (t.val j : K)) • MvPolynomial.X I := by
  change t.mvPolyAlgHom (MvPolynomial.X I) = _
  rw [SLDiagTorus.mvPolyAlgHom_X, SLDiagTorus.weightChar_pluckerVarWeight]

/-- On any torus-weight-homogeneous polynomial `p` of weight `w`, `t • p = t.weightChar w • p`. -/
theorem slDiagTorus_smul_of_mem_torusWeightSubmodule {K : Type*} [CommRing K] {k n : ℕ}
    (t : SLDiagTorus K n) {w : Fin n → ℕ} {p : MvPolynomial (Set.powersetCard (Fin n) k) K}
    (hp : p ∈ torusWeightSubmodule K k n w) :
    t • p = t.weightChar w • p := by
  change t.mvPolyAlgHom p = _
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hwd : monomialTorusWeight d = w := hp (MvPolynomial.mem_support_iff.mp hd)
  rw [SLDiagTorus.mvPolyAlgHom_monomial, hwd]

/-- The diagonal torus action preserves total-degree homogeneous submodules. -/
instance instIsGradedMulSemiringActionSLDiagTorusMvPoly {K : Type*} [CommRing K] {k n : ℕ} :
    IsGradedMulSemiringAction (SLDiagTorus K n)
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) where
  smul_mem t m p hp := by
    change t.mvPolyAlgHom p ∈ _
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
    rw [SLDiagTorus.mvPolyAlgHom_monomial]
    have hd_deg : d.degree = m := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (MvPolynomial.mem_support_iff.mp hd)
    exact (MvPolynomial.homogeneousSubmodule _ K m).smul_mem _
      (MvPolynomial.isHomogeneous_monomial _ hd_deg)

/-- Any torus-weight-homogeneous ideal `J` is invariant under the diagonal torus action. -/
theorem slDiagTorus_smul_mem_of_isHomogeneous {K : Type*} [CommRing K] {k n : ℕ}
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (t : SLDiagTorus K n) {p : MvPolynomial (Set.powersetCard (Fin n) k) K} (hp : p ∈ J) :
    t • p ∈ J := by
  classical
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  have hsum : p = ∑ w ∈ (DirectSum.decompose (torusWeightSubmodule K k n) p).support,
      (DirectSum.decompose (torusWeightSubmodule K k n) p w :
        MvPolynomial (Set.powersetCard (Fin n) k) K) := by
    simpa [DirectSum.sum_support_of] using
      (DirectSum.sum_support_decompose (torusWeightSubmodule K k n) p).symm
  rw [hsum, Finset.smul_sum]
  refine J.sum_mem fun w _ ↦ ?_
  have hw_mem : (DirectSum.decompose (torusWeightSubmodule K k n) p w :
      MvPolynomial (Set.powersetCard (Fin n) k) K) ∈ torusWeightSubmodule K k n w :=
    SetLike.coe_mem _
  rw [slDiagTorus_smul_of_mem_torusWeightSubmodule t hw_mem, MvPolynomial.smul_eq_C_mul]
  exact J.mul_mem_left _ (hJ w hp)

/-- The descended `K`-algebra endomorphism on `MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J`
induced by `t : SLDiagTorus K n` for a torus-weight-homogeneous ideal `J`. -/
@[expose]
noncomputable def quotientTorusAlgHom {K : Type*} [CommRing K] {k n : ℕ}
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (t : SLDiagTorus K n) :
    (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) →ₐ[K]
      (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) :=
  Ideal.Quotient.liftₐ J ((Ideal.Quotient.mkₐ K J).comp t.mvPolyAlgHom) fun p hp ↦ by
    change Ideal.Quotient.mk J (t • p) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (slDiagTorus_smul_mem_of_isHomogeneous hJ t hp)

@[simp]
theorem quotientTorusAlgHom_mk {K : Type*} [CommRing K] {k n : ℕ}
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (t : SLDiagTorus K n) (p : MvPolynomial (Set.powersetCard (Fin n) k) K) :
    quotientTorusAlgHom hJ t (Ideal.Quotient.mk J p) = Ideal.Quotient.mk J (t • p) := rfl

/-- The descended multiplicative semiring action of `SLDiagTorus K n` on the quotient ring
`MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J` for any torus-weight-homogeneous ideal `J`. -/
@[instance_reducible, expose]
noncomputable def mulSemiringActionSLDiagTorusQuotient {K : Type*} [CommRing K] {k n : ℕ}
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    MulSemiringAction (SLDiagTorus K n) (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) where
  smul t x := quotientTorusAlgHom hJ t x
  one_smul x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J ((1 : SLDiagTorus K n) • p) = _
    rw [one_smul]
  mul_smul t₁ t₂ x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J ((t₁ * t₂) • p) = Ideal.Quotient.mk J (t₁ • (t₂ • p))
    rw [mul_smul]
  smul_zero t := map_zero _
  smul_add t x y := map_add _ x y
  smul_one t := map_one _
  smul_mul t x y := map_mul _ x y

/-- `SLDiagTorus K n` commutes with `K`-scalars on the quotient by a torus-weight-homogeneous
ideal `J`. -/
theorem smulCommClassSLDiagTorusQuotient {K : Type*} [CommRing K] {k n : ℕ}
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    let _ := mulSemiringActionSLDiagTorusQuotient hJ
    SMulCommClass (SLDiagTorus K n) K (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) := by
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  exact ⟨fun t r x ↦ map_smul (quotientTorusAlgHom hJ t) r x⟩

/-- The descended diagonal torus action scales every torus-weight-`w` piece of the quotient by
`t.weightChar w`. -/
theorem quotient_smul_of_mem_quotientPiece {K : Type*} [CommRing K] {k n : ℕ}
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (t : SLDiagTorus K n) {w : Fin n → ℕ}
    {x : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J}
    (hx : x ∈ TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J w) :
    let _ := mulSemiringActionSLDiagTorusQuotient hJ
    t • x = t.weightChar w • x := by
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  change Ideal.Quotient.mk J (t • p) = t.weightChar w • Ideal.Quotient.mk J p
  rw [slDiagTorus_smul_of_mem_torusWeightSubmodule t hp]
  exact map_smul (Ideal.Quotient.mkₐ K J) _ p

/-- The descended diagonal torus action is graded with respect to the total-degree quotient
grading. -/
theorem isGradedMulSemiringAction_quotient_totalDegree {K : Type*} [CommRing K] {k n : ℕ}
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    let _ := mulSemiringActionSLDiagTorusQuotient hJ
    IsGradedMulSemiringAction (SLDiagTorus K n)
      (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J) := by
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  refine ⟨fun t m x hx ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
  exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
    (IsGradedMulSemiringAction.smul_mem t m hp)

/-! ### 3. Exact Characterization of the Torus-Invariant Subalgebra over Infinite Fields -/

private theorem eq_of_pow_eq_one_infinite {K : Type*} [Field K] [Infinite K] {a b : ℕ}
    (h : ∀ c : Kˣ, (c : K) ^ a * ((c⁻¹ : Kˣ) : K) ^ b = 1) : a = b := by
  classical
  by_contra hne
  wlog hlt : b < a generalizing a b
  · have hlt' : a < b := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne
    refine this (fun c ↦ ?_) (Ne.symm hne) hlt'
    have hc := h c⁻¹
    simpa [inv_inv, mul_comm] using hc
  let d := a - b
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hroot : ∀ c : Kˣ, (c : K) ^ d = 1 := fun c ↦ by
    have hc := h c
    have hpow : (c : K) ^ a = (c : K) ^ d * (c : K) ^ b := by
      rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hpow, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one] at hc
    exact hc
  let p : Polynomial K := Polynomial.X ^ d - 1
  have hp_deg : p.natDegree = d := by
    change (Polynomial.X ^ d - (1 : Polynomial K)).natDegree = d
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simp [hd]
  have hp0 : p ≠ 0 := by
    intro hp
    rw [hp, Polynomial.natDegree_zero] at hp_deg
    omega
  have hfin : {x : K | Polynomial.eval x p = 0}.Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
    exact hx
  have huniv : ({0}ᶜ : Set K) ⊆ {x : K | Polynomial.eval x p = 0} := by
    intro x hx
    have hx0 : x ≠ 0 := hx
    have hpow : x ^ d = 1 := hroot (Units.mk0 x hx0)
    change Polynomial.eval x (Polynomial.X ^ d - 1) = 0
    simp [hpow]
  have hinf : ({0}ᶜ : Set K).Infinite := by
    have heq : ({0}ᶜ : Set K) = Set.univ \ {0} := by ext x; simp
    rw [heq]
    exact Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))
  exact hinf (hfin.subset huniv)

/-- Over an infinite field `K`, an element `x` of the quotient
`A = MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J` (for a torus-weight-homogeneous ideal `J`)
is invariant under `SLDiagTorus K n` if and only if every nonzero torus-weight component `x_w` has
constant weight `∃ d, ∀ j, w j = d`. -/
theorem mem_fixedPoints_subalgebra_iff_const_weight {K : Type*} [Field K] [Infinite K]
    {k n : ℕ} {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (x : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) :
    let _ := gradedAlgebraTorusWeightSubmodule K k n
    let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
    let _ := mulSemiringActionSLDiagTorusQuotient hJ
    let _ := smulCommClassSLDiagTorusQuotient hJ
    x ∈ FixedPoints.subalgebra K (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
        (SLDiagTorus K n) ↔
      ∀ w : Fin n → ℕ,
        (DirectSum.decompose
          (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x w :
          MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) ≠ 0 →
        ∃ d : ℕ, ∀ j : Fin n, w j = d := by
  classical
  dsimp only
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  let _ := smulCommClassSLDiagTorusQuotient hJ
  have hdecomp_smul : ∀ (t : SLDiagTorus K n) (w : Fin n → ℕ),
      (DirectSum.decompose (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J)
        (t • x) w : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) =
        t.weightChar w • (DirectSum.decompose
          (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x w : _) := by
    intro t w
    have hsum : x = ∑ v ∈ (DirectSum.decompose
        (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x).support,
        (DirectSum.decompose
          (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x v : _) := by
      simpa [DirectSum.sum_support_of] using
        (DirectSum.sum_support_decompose
          (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x).symm
    have htsum : t • x = ∑ v ∈ (DirectSum.decompose
        (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x).support,
        t.weightChar v • ((DirectSum.decompose
          (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x v : _) :
          MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) := by
      conv_lhs => rw [hsum]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact quotient_smul_of_mem_quotientPiece hJ t (SetLike.coe_mem _)
    have hcomp : ∀ v, t.weightChar v •
        ((DirectSum.decompose
          (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x v : _) :
          MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) ∈
          TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J v :=
      fun v ↦ (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J v).smul_mem _
        (SetLike.coe_mem _)
    rw [htsum, ← DirectSum.decomposeAddEquiv_apply, map_sum, DirectSum.sum_apply,
      Submodule.coe_sum]
    trans ∑ v ∈ (DirectSum.decompose
        (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x).support,
        ((DirectSum.of (fun i ↦ ↥(TauCeti.GradedAlgebra.quotientPiece
          (torusWeightSubmodule K k n) J i)) v ⟨_, hcomp v⟩) w :
          MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [DirectSum.decomposeAddEquiv_apply, DirectSum.decompose_of_mem _ (hcomp v)]
    by_cases hw : w ∈ (DirectSum.decompose
        (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x).support
    · rw [Finset.sum_eq_single w]
      · rw [DirectSum.of_eq_same]
      · intro v _ hvw
        rw [DirectSum.of_eq_of_ne _ _ _ hvw.symm, Submodule.coe_zero]
      · intro hnot
        exact absurd hw hnot
    · have hzw : (DirectSum.decompose
          (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x w : _) = 0 := by
        simp only [DFinsupp.mem_support_toFun, ne_eq, not_not] at hw
        simp [hw]
      rw [hzw, Submodule.coe_zero, smul_zero]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvw : v ≠ w := fun h ↦ hw (h ▸ hv)
      rw [DirectSum.of_eq_of_ne _ _ _ hvw.symm, Submodule.coe_zero]
  constructor
  · intro hx w hw_ne
    cases n with
    | zero => exact ⟨0, fun j ↦ Fin.elim0 j⟩
    | succ m =>
      refine ⟨w 0, fun j ↦ ?_⟩
      by_cases hj : j = 0
      · rw [hj]
      · refine eq_of_pow_eq_one_infinite (K := K) fun c ↦ ?_
        let t := SLDiagTorus.pairElem hj c
        have htx : t • x = x := hx t
        have hcomp := hdecomp_smul t w
        rw [htx] at hcomp
        have hdiff : (t.weightChar w - 1) • ((DirectSum.decompose
            (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k (m + 1)) J) x w : _) :
            MvPolynomial (Set.powersetCard (Fin (m + 1)) k) K ⧸ J) = 0 := by
          rw [sub_smul, one_smul, ← hcomp, sub_self]
        have hchar : t.weightChar w = 1 := by
          by_contra hne1
          have hinv := congrArg ((t.weightChar w - 1)⁻¹ • ·) hdiff
          rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne1), one_smul, smul_zero] at hinv
          exact hw_ne hinv
        simpa [t, SLDiagTorus.weightChar_pairElem] using hchar
  · intro hconst t
    have hsum : x = ∑ w ∈ (DirectSum.decompose
        (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x).support,
        (DirectSum.decompose
          (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x w : _) := by
      simpa [DirectSum.sum_support_of] using
        (DirectSum.sum_support_decompose
          (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x).symm
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw_ne : ((DirectSum.decompose
        (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x w : _) :
        MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) ≠ 0 := by
      intro h0
      rw [DFinsupp.mem_support_toFun] at hw
      exact hw (Subtype.ext h0)
    obtain ⟨d, hd⟩ := hconst w hw_ne
    have hw_eq : w = fun _ ↦ d := funext hd
    rw [quotient_smul_of_mem_quotientPiece hJ t (SetLike.coe_mem _), hw_eq,
      SLDiagTorus.weightChar_const, one_smul]

/-- The `SLDiagTorus K n`-invariant subalgebra of the quotient `A = K[p_I] ⧸ J` is homogeneous with
respect to the total-degree grading `𝒜`. -/
theorem isHomogeneous_fixedPoints_subalgebra {K : Type*} [CommRing K] {k n : ℕ} (hk : 0 < k)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
    let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J
      (isHomogeneous_totalDegree_of_torusWeight hk hJ)
    let _ := mulSemiringActionSLDiagTorusQuotient hJ
    let _ := smulCommClassSLDiagTorusQuotient hJ
    DirectSum.SetLike.IsHomogeneous
      (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J)
      (FixedPoints.subalgebra K (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
        (SLDiagTorus K n)) := by
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J
    (isHomogeneous_totalDegree_of_torusWeight hk hJ)
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  let _ := smulCommClassSLDiagTorusQuotient hJ
  let _ := isGradedMulSemiringAction_quotient_totalDegree hJ
  intro m x hx t
  let f : (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J) →+*ᵍ
      (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J) :=
    ⟨(quotientTorusAlgHom hJ t).toRingHom,
      fun {d} {a} ha ↦ IsGradedMulSemiringAction.smul_mem t d ha⟩
  have hf : f (DirectSum.decompose (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J) x m : _) =
      (DirectSum.decompose (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J) (f x) m : _) :=
    f.map_directSumDecompose
  have hfx : f x = x := hx t
  rw [hfx] at hf
  exact hf

/-- A torus-weight component of `Ideal.Quotient.mk J p` equals the quotient class of the
corresponding `weightedHomogeneousComponent` of `p`. -/
theorem decompose_quotientPiece_mk {K : Type*} [CommRing K] {k n : ℕ}
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (p : MvPolynomial (Set.powersetCard (Fin n) k) K) (w : Fin n → ℕ) :
    let _ := gradedAlgebraTorusWeightSubmodule K k n
    let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
    (DirectSum.decompose (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J)
      (Ideal.Quotient.mk J p) w : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) =
      Ideal.Quotient.mk J (MvPolynomial.weightedHomogeneousComponent pluckerVarWeight w p) := by
  classical
  dsimp only
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
  have hsum_p : p = ∑ v ∈ (DirectSum.decompose (torusWeightSubmodule K k n) p).support,
      (DirectSum.decompose (torusWeightSubmodule K k n) p v : _) := by
    simpa [DirectSum.sum_support_of] using
      (DirectSum.sum_support_decompose (torusWeightSubmodule K k n) p).symm
  have hmk : Ideal.Quotient.mk J p =
      ∑ v ∈ (DirectSum.decompose (torusWeightSubmodule K k n) p).support,
        Ideal.Quotient.mk J (DirectSum.decompose (torusWeightSubmodule K k n) p v : _) := by
    conv_lhs => rw [hsum_p]
    rw [map_sum]
  have hmem : ∀ v, Ideal.Quotient.mk J
      (DirectSum.decompose (torusWeightSubmodule K k n) p v : _) ∈
      TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J v :=
    fun v ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ (SetLike.coe_mem _)
  rw [hmk, ← DirectSum.decomposeAddEquiv_apply, map_sum, DirectSum.sum_apply,
    Submodule.coe_sum]
  simp_rw [DirectSum.decomposeAddEquiv_apply,
    DirectSum.decompose_of_mem
      (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) (hmem _)]
  have hdec_p : (DirectSum.decompose (torusWeightSubmodule K k n) p w :
      MvPolynomial (Set.powersetCard (Fin n) k) K) =
      MvPolynomial.weightedHomogeneousComponent pluckerVarWeight w p :=
    MvPolynomial.weightedDecomposition.decompose'_apply K pluckerVarWeight p w
  by_cases hwp : w ∈ (DirectSum.decompose (torusWeightSubmodule K k n) p).support
  · rw [Finset.sum_eq_single w]
    · simp [hdec_p]
    · intro v _ hvw
      rw [DirectSum.of_eq_of_ne _ _ _ hvw.symm, Submodule.coe_zero]
    · intro hnot
      exact absurd hwp hnot
  · have hp0 : MvPolynomial.weightedHomogeneousComponent pluckerVarWeight w p = 0 := by
      rw [DFinsupp.mem_support_toFun, not_not] at hwp
      rw [← hdec_p, hwp, Submodule.coe_zero]
    rw [hp0, map_zero]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvw : v ≠ w := fun h ↦ hwp (h ▸ hv)
    rw [DirectSum.of_eq_of_ne _ _ _ hvw.symm, Submodule.coe_zero]

/-- When `Nat.Coprime k n` and `K` is an infinite field, every nonzero total-degree homogeneous
`SLDiagTorus K n`-invariant element of degree `m` in `K[p_I] ⧸ J` has `n ∣ m`. -/
theorem dvd_degree_of_mem_fixedPoints_subalgebra {K : Type*} [Field K] [Infinite K]
    {k n m : ℕ} (hcop : Nat.Coprime k n)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    {x : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J}
    (hx_ne : x ≠ 0)
    (hx_deg : x ∈ TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J m)
    (hx_inv : let _ := mulSemiringActionSLDiagTorusQuotient hJ
      let _ := smulCommClassSLDiagTorusQuotient hJ
      x ∈ FixedPoints.subalgebra K (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
        (SLDiagTorus K n)) :
    n ∣ m := by
  classical
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  let _ := smulCommClassSLDiagTorusQuotient hJ
  have hsupp_ne : (DirectSum.decompose
      (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : x = 0 := by
      have := (DirectSum.sum_support_decompose
        (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x).symm
      rw [hemp, Finset.sum_empty] at this
      exact this
    exact hx_ne h0
  obtain ⟨w, hw⟩ := hsupp_ne
  have hw_ne : ((DirectSum.decompose
      (TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J) x w : _) :
      MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J) ≠ 0 := by
    intro h0
    rw [DFinsupp.mem_support_toFun] at hw
    exact hw (Subtype.ext h0)
  obtain ⟨d, hd⟩ := (mem_fixedPoints_subalgebra_iff_const_weight hJ x).mp hx_inv w hw_ne
  obtain ⟨p, hp_deg, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx_deg
  rw [decompose_quotientPiece_mk hJ p w] at hw_ne
  have hcomp_ne0 : MvPolynomial.weightedHomogeneousComponent pluckerVarWeight w p ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw_ne; exact hw_ne rfl
  obtain ⟨e, he_supp⟩ := MvPolynomial.support_nonempty.mpr hcomp_ne0
  have he_coeff := MvPolynomial.mem_support_iff.mp he_supp
  rw [MvPolynomial.coeff_weightedHomogeneousComponent] at he_coeff
  split_ifs at he_coeff with hew
  · have hdeg_e : e.sum (fun _ c ↦ c) = m := by
      have := hp_deg he_coeff
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    have hsum_w : ∑ j : Fin n, w j = k * m := by
      rw [← show monomialTorusWeight e = w from hew, sum_monomialTorusWeight, hdeg_e]
    have hsum_d : ∑ j : Fin n, w j = n * d := by
      simp [hd]
    have hndvd : n ∣ k * m := ⟨d, by omega⟩
    exact hcop.symm.dvd_of_dvd_mul_left hndvd
  · exact absurd rfl he_coeff

/-- The GIT semistable locus `Proj.domainOpen (Subalgebra.gradedVal ...)` for the inclusion of the
`SLDiagTorus K n`-invariant subalgebra equals `AlgebraicGeometry.gitSemistableOpens`. -/
theorem domainOpen_gradedVal_eq_gitSemistableOpens {K : Type*} [CommRing K] {k n : ℕ}
    (hk : 0 < k) {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n)) :
    let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
    let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J
      (isHomogeneous_totalDegree_of_torusWeight hk hJ)
    let _ := mulSemiringActionSLDiagTorusQuotient hJ
    let _ := smulCommClassSLDiagTorusQuotient hJ
    let 𝒜 := TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J
    let AT := FixedPoints.subalgebra K (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
      (SLDiagTorus K n)
    let _ := Subalgebra.gradedAlgebra (isHomogeneous_fixedPoints_subalgebra hk hJ)
    Proj.domainOpen ((AT.gradedVal 𝒜).toGradedRingHom) =
      gitSemistableOpens (SLDiagTorus K n) 𝒜 := by
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J
    (isHomogeneous_totalDegree_of_torusWeight hk hJ)
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  let _ := smulCommClassSLDiagTorusQuotient hJ
  let 𝒜 := TauCeti.GradedAlgebra.quotientPiece
    (MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K) J
  let AT := FixedPoints.subalgebra K (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ J)
    (SLDiagTorus K n)
  let _ := Subalgebra.gradedAlgebra (isHomogeneous_fixedPoints_subalgebra hk hJ)
  ext x
  simp only [SetLike.mem_coe, Proj.mem_domainOpen_iff_exists, mem_gitSemistableOpens_iff_exists,
    mem_posHomogeneousInvariants_iff, Proj.mem_basicOpen, Subtype.exists,
    Subalgebra.mem_grading_iff, FixedPoints.mem_subalgebra]
  constructor
  · rintro ⟨d, hd, a, ha_inv, ha_deg, ha_notMem⟩
    have hval : ((AT.gradedVal 𝒜).toGradedRingHom ⟨a, ha_inv⟩) = a :=
      congrFun (Subalgebra.coe_gradedVal AT 𝒜) ⟨a, ha_inv⟩
    rw [hval] at ha_notMem
    exact ⟨a, ⟨d, hd, ha_deg, ha_inv⟩, ha_notMem⟩
  · rintro ⟨a, ⟨d, hd, ha_deg, ha_inv⟩, ha_notMem⟩
    refine ⟨d, hd, a, ha_inv, ha_deg, ?_⟩
    have hval : ((AT.gradedVal 𝒜).toGradedRingHom ⟨a, ha_inv⟩) = a :=
      congrFun (Subalgebra.coe_gradedVal AT 𝒜) ⟨a, ha_inv⟩
    rwa [hval]

end DiagonalTorus

end Papers.arxiv_2112_08036
