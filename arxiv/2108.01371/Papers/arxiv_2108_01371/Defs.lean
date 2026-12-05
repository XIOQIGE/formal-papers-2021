module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Coordinate-free
   exponentials of general multivector (MV) in Cl(p,q) algebras for p+q=3", arXiv:2108.01371
   (v1), https://arxiv.org/abs/2108.01371. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Normed

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import TauCeti.Topology.Algebra.CliffordAlgebra.Basic

/-!
# Three-Dimensional Real Clifford Algebras, Grade Decompositions, and Functions

Canonical carriers, basis elements, grade projections, dot/wedge products, determinant,
Banach-algebra trigonometric/hyperbolic functions, and Horner partial sums for
`arXiv:2108.01371v1` (`exp3Brno.tex`).

## Main declarations

* `e₁`, `e₂`, `e₃`, `e₁₂`, `e₁₃`, `e₂₃`, `psI`, `e₁₂_def`, `e₁₃_def`, `e₂₃_def`: standard
  basis vectors, bivectors, and pseudoscalar in `CliffordAlgebra (TauCeti.realCliffordForm p q)`
  when `p + q = 3`.
* `scalarCoeff`, `vecCoeff`, `vecPart`, `bivecCoord₁₂`, `bivecCoord₁₃`, `bivecCoord₂₃`,
  `bivecPart`, `trivecCoeff`, `vecBivecPart`, `decompose_eq`: scalar, vector, bivector, and
  pseudoscalar decomposition of a general 3D multivector.
* `dotScalar`, `wedgeBV`, `mvDet`, `vecBivecPart_mul_self`, `mvDet_vecBivecPart`: inner/outer
  products, determinant, and quadratic identities for `ba + 𝒜`.
* `co`, `si`, `clCosh`, `clSinh`, `clCos`, `clSin`, `clCosSqrt`, `clSincSq`, `hornerExp`:
  scalar trigonometric/hyperbolic helpers, Banach-algebra trig/hyperbolic maps, and Horner
  nested partial sums of the exponential series.

## Source correspondence

* `exp3Brno.tex`, Sec. 2 (`sec:notations`) and Sec. 5 (`\mathrm{co}`, `\mathrm{si}`).

## Formalization Notes

None in this definitions module.
-/

public section

open CliffordAlgebra TauCeti
open scoped Nat Topology

namespace Papers.arxiv_2108_01371

section BasisAndDecomposition

variable {p q : ℕ}

/-- Standard coordinate index embedding `Fin 3 → Fin (p + q)` given `p + q = 3`. -/
def idx3 (hpq : p + q = 3) (k : Fin 3) : Fin (p + q) :=
  k.cast hpq.symm

theorem idx3_def (hpq : p + q = 3) (k : Fin 3) : idx3 hpq k = k.cast hpq.symm := (rfl)

@[simp]
theorem idx3_injective (hpq : p + q = 3) : Function.Injective (idx3 hpq) := by
  intro j k h
  rw [idx3_def, idx3_def] at h
  exact Fin.ext (by simpa [Fin.ext_iff] using h)

@[simp]
theorem idx3_lt_iff (hpq : p + q = 3) {j k : Fin 3} : idx3 hpq j < idx3 hpq k ↔ j < k := by
  rw [idx3_def, idx3_def]
  exact Iff.rfl

/-- Standard orthonormal basis vector `e_{k+1}` in `Cl(p, q)` for `p + q = 3`. -/
noncomputable def basisVec (hpq : p + q = 3) (k : Fin 3) :
    CliffordAlgebra (realCliffordForm p q) :=
  ι (realCliffordForm p q) (Pi.single (idx3 hpq k) 1)

theorem basisVec_def (hpq : p + q = 3) (k : Fin 3) :
    basisVec hpq k = ι (realCliffordForm p q) (Pi.single (idx3 hpq k) 1) := (rfl)

/-- First basis vector `e₁`. -/
noncomputable def e₁ (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  basisVec hpq 0

/-- Second basis vector `e₂`. -/
noncomputable def e₂ (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  basisVec hpq 1

/-- Third basis vector `e₃`. -/
noncomputable def e₃ (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  basisVec hpq 2

/-- Basis bivector `e₁₂ = e₁ * e₂`. -/
noncomputable def e₁₂ (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  e₁ hpq * e₂ hpq

/-- Basis bivector `e₁₃ = e₁ * e₃`. -/
noncomputable def e₁₃ (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  e₁ hpq * e₃ hpq

/-- Basis bivector `e₂₃ = e₂ * e₃`. -/
noncomputable def e₂₃ (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  e₂ hpq * e₃ hpq

/-- Pseudoscalar (volume element) `I = e₁ * e₂ * e₃` in `Cl(p, q)` for `p + q = 3`. -/
noncomputable def psI (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  e₁ hpq * e₂ hpq * e₃ hpq

theorem e₁_def (hpq : p + q = 3) : e₁ hpq = basisVec hpq 0 := (rfl)
theorem e₂_def (hpq : p + q = 3) : e₂ hpq = basisVec hpq 1 := (rfl)
theorem e₃_def (hpq : p + q = 3) : e₃ hpq = basisVec hpq 2 := (rfl)
theorem e₁₂_def (hpq : p + q = 3) : e₁₂ hpq = e₁ hpq * e₂ hpq := (rfl)
theorem e₁₃_def (hpq : p + q = 3) : e₁₃ hpq = e₁ hpq * e₃ hpq := (rfl)
theorem e₂₃_def (hpq : p + q = 3) : e₂₃ hpq = e₂ hpq * e₃ hpq := (rfl)
theorem psI_def (hpq : p + q = 3) : psI hpq = e₁ hpq * e₂ hpq * e₃ hpq := (rfl)

private noncomputable def clBasis (p q : ℕ) :
    Module.Basis (Finset (Fin (p + q))) ℝ (CliffordAlgebra (realCliffordForm p q)) :=
  CliffordAlgebra.basis (realCliffordForm p q) (Pi.basisFun ℝ (Fin (p + q)))

private theorem clBasis_isOrtho (p q : ℕ) :
    (QuadraticMap.associated (realCliffordForm p q)).IsOrthoᵢ
      (Pi.basisFun ℝ (Fin (p + q))) :=
  isOrthoᵢ_associated_realCliffordForm p q

private theorem clBasis_empty (p q : ℕ) : clBasis p q ∅ = 1 := by simp [clBasis]

private theorem clBasis_singleton (hpq : p + q = 3) (k : Fin 3) :
    clBasis p q {idx3 hpq k} = basisVec hpq k := by simp [clBasis, basisVec]

private theorem clBasis_pair {p q : ℕ} {i j : Fin (p + q)} (hij : i < j) :
    clBasis p q {i, j} = ι (realCliffordForm p q) (Pi.single i 1) *
      ι (realCliffordForm p q) (Pi.single j 1) := by
  have h1 : clBasis p q {i, j} = clBasis p q (insert i {j}) := rfl
  rw [h1, clBasis, basis_insert_of_forall_lt (clBasis_isOrtho p q)
    (fun x hx ↦ by simpa [Finset.mem_singleton.mp hx] using hij)]
  simp

private theorem clBasis_01 (hpq : p + q = 3) :
    clBasis p q {idx3 hpq 0, idx3 hpq 1} = e₁₂ hpq :=
  clBasis_pair (i := idx3 hpq 0) (j := idx3 hpq 1) (by simp [idx3])

private theorem clBasis_02 (hpq : p + q = 3) :
    clBasis p q {idx3 hpq 0, idx3 hpq 2} = e₁₃ hpq :=
  clBasis_pair (i := idx3 hpq 0) (j := idx3 hpq 2) (by simp [idx3])

private theorem clBasis_12 (hpq : p + q = 3) :
    clBasis p q {idx3 hpq 1, idx3 hpq 2} = e₂₃ hpq :=
  clBasis_pair (i := idx3 hpq 1) (j := idx3 hpq 2) (by simp [idx3])

private theorem finset_univ_three (hpq : p + q = 3) :
    (Finset.univ : Finset (Fin (p + q))) = {idx3 hpq 0, idx3 hpq 1, idx3 hpq 2} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
  rcases hx with h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext h
  · right; right; exact Fin.ext h

private theorem clBasis_univ (hpq : p + q = 3) :
    clBasis p q Finset.univ = psI hpq := by
  rw [finset_univ_three hpq]
  have h1 : clBasis p q {idx3 hpq 0, idx3 hpq 1, idx3 hpq 2} =
      clBasis p q (insert (idx3 hpq 0) {idx3 hpq 1, idx3 hpq 2}) := rfl
  rw [h1, clBasis, basis_insert_of_forall_lt (clBasis_isOrtho p q) (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [idx3])]
  rw [← clBasis, clBasis_12 hpq, e₂₃_def, ← mul_assoc, psI_def]
  simp [e₁, basisVec]

/-- Basis generator square `(basisVec hpq k) ^ 2 = w_k • 1`. -/
@[simp]
theorem basisVec_mul_self (hpq : p + q = 3) (k : Fin 3) :
    basisVec hpq k * basisVec hpq k =
      algebraMap ℝ (CliffordAlgebra (realCliffordForm p q))
        (realCliffordWeight p q (idx3 hpq k)) := by
  rw [basisVec_def, ι_sq_scalar, realCliffordForm_apply_single, one_pow, mul_one]

/-- Anticommutation of distinct basis vectors `basisVec hpq j` and `basisVec hpq k`. -/
theorem basisVec_mul_comm_neg (hpq : p + q = 3) {j k : Fin 3} (hjk : j ≠ k) :
    basisVec hpq j * basisVec hpq k = -(basisVec hpq k * basisVec hpq j) := by
  rw [basisVec_def, basisVec_def]
  exact ι_mul_ι_comm_of_isOrtho
    (isOrtho_realCliffordForm_single (fun h ↦ hjk (idx3_injective hpq h)) 1 1)

/-- The pseudoscalar `psI hpq` is central in `Cl(p, q)` when `p + q = 3`. -/
theorem commute_psI (hpq : p + q = 3) (x : CliffordAlgebra (realCliffordForm p q)) :
    Commute (psI hpq) x := by
  rw [← clBasis_univ hpq, clBasis]
  exact (Subalgebra.mem_center_iff.mp
    (basis_univ_mem_center_of_odd_card (clBasis_isOrtho p q)
      (by rw [Fintype.card_fin, hpq]; exact ⟨1, rfl⟩)) x).symm

/-- Scalar square of the pseudoscalar `psI hpq`. -/
@[simp]
theorem psI_mul_self (hpq : p + q = 3) :
    psI hpq * psI hpq =
      algebraMap ℝ (CliffordAlgebra (realCliffordForm p q))
        (-(realCliffordWeight p q (idx3 hpq 0) * realCliffordWeight p q (idx3 hpq 1) *
          realCliffordWeight p q (idx3 hpq 2))) := by
  have h12 : e₁ hpq * e₂ hpq = -(e₂ hpq * e₁ hpq) := basisVec_mul_comm_neg hpq (by decide)
  have h13 : e₁ hpq * e₃ hpq = -(e₃ hpq * e₁ hpq) := basisVec_mul_comm_neg hpq (by decide)
  have h23 : e₂ hpq * e₃ hpq = -(e₃ hpq * e₂ hpq) := basisVec_mul_comm_neg hpq (by decide)
  have he1 : e₁ hpq * e₁ hpq = algebraMap ℝ _ (realCliffordWeight p q (idx3 hpq 0)) :=
    basisVec_mul_self hpq 0
  have he2 : e₂ hpq * e₂ hpq = algebraMap ℝ _ (realCliffordWeight p q (idx3 hpq 1)) :=
    basisVec_mul_self hpq 1
  have he3 : e₃ hpq * e₃ hpq = algebraMap ℝ _ (realCliffordWeight p q (idx3 hpq 2)) :=
    basisVec_mul_self hpq 2
  rw [psI_def]
  calc (e₁ hpq * e₂ hpq * e₃ hpq) * (e₁ hpq * e₂ hpq * e₃ hpq)
      = e₁ hpq * e₂ hpq * (e₃ hpq * e₁ hpq) * (e₂ hpq * e₃ hpq) := by noncomm_ring
    _ = -(e₁ hpq * (e₂ hpq * e₁ hpq) * (e₃ hpq * e₂ hpq) * e₃ hpq) := by
          rw [← neg_eq_iff_eq_neg.mpr h13]; noncomm_ring
    _ = -((e₁ hpq * e₁ hpq) * (e₂ hpq * e₂ hpq) * (e₃ hpq * e₃ hpq)) := by
          rw [← neg_eq_iff_eq_neg.mpr h12, ← neg_eq_iff_eq_neg.mpr h23]; noncomm_ring
    _ = _ := by rw [he1, he2, he3, ← map_mul, ← map_mul, ← map_neg]

/-- Scalar coordinate `a₀` of a multivector in `Cl(p, q)` (equals `scalarTrace`). -/
noncomputable def scalarCoeff (p q : ℕ) : CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  scalarTrace (realCliffordForm p q)

theorem scalarCoeff_def (p q : ℕ) :
    scalarCoeff p q = scalarTrace (realCliffordForm p q) := (rfl)

@[simp]
theorem scalarCoeff_algebraMap (r : ℝ) :
    scalarCoeff p q (algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) r) = r := by
  simp [scalarCoeff]

@[simp]
theorem scalarCoeff_one :
    scalarCoeff p q (1 : CliffordAlgebra (realCliffordForm p q)) = 1 := by simp [scalarCoeff]

theorem scalarCoeff_smul_one (r : ℝ) :
    scalarCoeff p q (r • (1 : CliffordAlgebra (realCliffordForm p q))) = r := by
  simp [scalarCoeff]

private noncomputable def coordSet (p q : ℕ) (s : Finset (Fin (p + q))) :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  (clBasis p q).coord s

private theorem scalarCoeff_eq_coord_empty (A : CliffordAlgebra (realCliffordForm p q)) :
    scalarCoeff p q A = (clBasis p q).repr A ∅ := by
  rw [scalarCoeff_def, clBasis, basis_repr_empty]

/-- Vector coordinate `a_{k+1}` (`k : Fin 3`) of a multivector in `Cl(p, q)` with `p + q = 3`. -/
noncomputable def vecCoeff (hpq : p + q = 3) (k : Fin 3) :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  coordSet p q {idx3 hpq k}

/-- Bivector coordinate `a₁₂` of a multivector in `Cl(p, q)` with `p + q = 3`. -/
noncomputable def bivecCoord₁₂ (hpq : p + q = 3) :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  coordSet p q {idx3 hpq 0, idx3 hpq 1}

/-- Bivector coordinate `a₁₃` of a multivector in `Cl(p, q)` with `p + q = 3`. -/
noncomputable def bivecCoord₁₃ (hpq : p + q = 3) :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  coordSet p q {idx3 hpq 0, idx3 hpq 2}

/-- Bivector coordinate `a₂₃` of a multivector in `Cl(p, q)` with `p + q = 3`. -/
noncomputable def bivecCoord₂₃ (hpq : p + q = 3) :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  coordSet p q {idx3 hpq 1, idx3 hpq 2}

/-- Pseudoscalar coordinate `a₁₂₃` of a multivector in `Cl(p, q)` with `p + q = 3`. -/
noncomputable def trivecCoeff (_hpq : p + q = 3) :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] ℝ :=
  coordSet p q Finset.univ

/-- Grade-1 (vector) projection `ba = a₁ e₁ + a₂ e₂ + a₃ e₃`. -/
noncomputable def vecPart (hpq : p + q = 3) :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q) where
  toFun A := vecCoeff hpq 0 A • e₁ hpq + vecCoeff hpq 1 A • e₂ hpq +
    vecCoeff hpq 2 A • e₃ hpq
  map_add' A B := by simp only [map_add, add_smul]; abel
  map_smul' r A := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

/-- Grade-2 (bivector) projection `𝒜 = a₁₂ e₁₂ + a₁₃ e₁₃ + a₂₃ e₂₃`. -/
noncomputable def bivecPart (hpq : p + q = 3) :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q) where
  toFun A := bivecCoord₁₂ hpq A • e₁₂ hpq + bivecCoord₁₃ hpq A • e₁₃ hpq +
    bivecCoord₂₃ hpq A • e₂₃ hpq
  map_add' A B := by simp only [map_add, add_smul]; abel
  map_smul' r A := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]

/-- Combined grade-1 and grade-2 projection `A₁₂ = ba + 𝒜`. -/
noncomputable def vecBivecPart (hpq : p + q = 3) :
    CliffordAlgebra (realCliffordForm p q) →ₗ[ℝ] CliffordAlgebra (realCliffordForm p q) :=
  vecPart hpq + bivecPart hpq

theorem vecPart_def (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    vecPart hpq A = vecCoeff hpq 0 A • e₁ hpq + vecCoeff hpq 1 A • e₂ hpq +
      vecCoeff hpq 2 A • e₃ hpq := (rfl)

theorem bivecPart_def (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    bivecPart hpq A = bivecCoord₁₂ hpq A • e₁₂ hpq + bivecCoord₁₃ hpq A • e₁₃ hpq +
      bivecCoord₂₃ hpq A • e₂₃ hpq := (rfl)

theorem vecBivecPart_def (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    vecBivecPart hpq A = vecPart hpq A + bivecPart hpq A := (rfl)

private theorem coordSet_clBasis (s t : Finset (Fin (p + q))) :
    coordSet p q s (clBasis p q t) = if s = t then 1 else 0 := by
  rw [coordSet, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

private theorem coordSet_clBasis_ne {s t : Finset (Fin (p + q))} (hst : s ≠ t) :
    coordSet p q s (clBasis p q t) = 0 := by
  rw [coordSet_clBasis, ite_eq_right hst]

private theorem pair_ne_singleton (hpq : p + q = 3) {a b c : Fin 3} (hab : a ≠ b) :
    ({idx3 hpq a, idx3 hpq b} : Finset (Fin (p + q))) ≠ {idx3 hpq c} := by
  intro h
  have := congrArg Finset.card h
  rw [Finset.card_pair (fun h' ↦ hab (idx3_injective hpq h')), Finset.card_singleton] at this
  omega

private theorem pair_ne_empty (hpq : p + q = 3) (a b : Fin 3) :
    ({idx3 hpq a, idx3 hpq b} : Finset (Fin (p + q))) ≠ ∅ := by
  simp

private theorem pair_ne_univ (hpq : p + q = 3) {a b : Fin 3} (hab : a ≠ b) :
    ({idx3 hpq a, idx3 hpq b} : Finset (Fin (p + q))) ≠ Finset.univ := by
  intro h
  have := congrArg Finset.card h
  rw [Finset.card_pair (fun h' ↦ hab (idx3_injective hpq h')), Finset.card_univ,
    Fintype.card_fin, hpq] at this
  omega

private theorem pair_ne_pair (hpq : p + q = 3) {a b c d : Fin 3}
    (h : (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d)) :
    ({idx3 hpq a, idx3 hpq b} : Finset (Fin (p + q))) ≠ {idx3 hpq c, idx3 hpq d} := by
  intro heq
  rcases h with ⟨hac, had⟩ | ⟨hbc, hbd⟩
  · have hm : idx3 hpq a ∈ ({idx3 hpq c, idx3 hpq d} : Finset _) :=
      heq ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, (idx3_injective hpq).eq_iff] at hm
    rcases hm with rfl | rfl
    · exact hac rfl
    · exact had rfl
  · have hm : idx3 hpq b ∈ ({idx3 hpq c, idx3 hpq d} : Finset _) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, (idx3_injective hpq).eq_iff] at hm
    rcases hm with rfl | rfl
    · exact hbc rfl
    · exact hbd rfl

@[simp] theorem scalarCoeff_basisVec (hpq : p + q = 3) (k : Fin 3) :
    scalarCoeff p q (basisVec hpq k) = 0 := by
  rw [scalarCoeff_eq_coord_empty, ← clBasis_singleton hpq k]
  exact coordSet_clBasis_ne (Ne.symm (Finset.singleton_ne_empty _))
@[simp] theorem scalarCoeff_e₁ (hpq : p + q = 3) : scalarCoeff p q (e₁ hpq) = 0 :=
  scalarCoeff_basisVec hpq 0
@[simp] theorem scalarCoeff_e₂ (hpq : p + q = 3) : scalarCoeff p q (e₂ hpq) = 0 :=
  scalarCoeff_basisVec hpq 1
@[simp] theorem scalarCoeff_e₃ (hpq : p + q = 3) : scalarCoeff p q (e₃ hpq) = 0 :=
  scalarCoeff_basisVec hpq 2
@[simp] theorem scalarCoeff_e₁₂ (hpq : p + q = 3) : scalarCoeff p q (e₁₂ hpq) = 0 := by
  rw [scalarCoeff_eq_coord_empty, ← clBasis_01 hpq]
  exact coordSet_clBasis_ne (pair_ne_empty hpq 0 1).symm
@[simp] theorem scalarCoeff_e₁₃ (hpq : p + q = 3) : scalarCoeff p q (e₁₃ hpq) = 0 := by
  rw [scalarCoeff_eq_coord_empty, ← clBasis_02 hpq]
  exact coordSet_clBasis_ne (pair_ne_empty hpq 0 2).symm
@[simp] theorem scalarCoeff_e₂₃ (hpq : p + q = 3) : scalarCoeff p q (e₂₃ hpq) = 0 := by
  rw [scalarCoeff_eq_coord_empty, ← clBasis_12 hpq]
  exact coordSet_clBasis_ne (pair_ne_empty hpq 1 2).symm
@[simp] theorem scalarCoeff_psI (hpq : p + q = 3) : scalarCoeff p q (psI hpq) = 0 := by
  rw [scalarCoeff_eq_coord_empty, ← clBasis_univ hpq]
  refine coordSet_clBasis_ne fun h ↦ ?_
  have := congrArg Finset.card h; simp [hpq] at this

@[simp] theorem vecCoeff_algebraMap (hpq : p + q = 3) (k : Fin 3) (r : ℝ) :
    vecCoeff hpq k (algebraMap ℝ _ r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← clBasis_empty p q, vecCoeff,
    coordSet_clBasis_ne (Finset.singleton_ne_empty _), smul_zero]
@[simp] theorem vecCoeff_one (hpq : p + q = 3) (k : Fin 3) : vecCoeff hpq k 1 = 0 := by
  simpa using vecCoeff_algebraMap hpq k 1
@[simp] theorem vecCoeff_basisVec (hpq : p + q = 3) (j k : Fin 3) :
    vecCoeff hpq j (basisVec hpq k) = if j = k then 1 else 0 := by
  rw [vecCoeff, ← clBasis_singleton hpq k, coordSet_clBasis]
  simp [Finset.singleton_inj, (idx3_injective hpq).eq_iff]
@[simp] theorem vecCoeff_e₁ (hpq : p + q = 3) (j : Fin 3) :
    vecCoeff hpq j (e₁ hpq) = if j = 0 then 1 else 0 := vecCoeff_basisVec hpq j 0
@[simp] theorem vecCoeff_e₂ (hpq : p + q = 3) (j : Fin 3) :
    vecCoeff hpq j (e₂ hpq) = if j = 1 then 1 else 0 := vecCoeff_basisVec hpq j 1
@[simp] theorem vecCoeff_e₃ (hpq : p + q = 3) (j : Fin 3) :
    vecCoeff hpq j (e₃ hpq) = if j = 2 then 1 else 0 := vecCoeff_basisVec hpq j 2
@[simp] theorem vecCoeff_e₁₂ (hpq : p + q = 3) (j : Fin 3) :
    vecCoeff hpq j (e₁₂ hpq) = 0 := by
  rw [vecCoeff, ← clBasis_01 hpq]
  exact coordSet_clBasis_ne (pair_ne_singleton hpq (by decide)).symm
@[simp] theorem vecCoeff_e₁₃ (hpq : p + q = 3) (j : Fin 3) :
    vecCoeff hpq j (e₁₃ hpq) = 0 := by
  rw [vecCoeff, ← clBasis_02 hpq]
  exact coordSet_clBasis_ne (pair_ne_singleton hpq (by decide)).symm
@[simp] theorem vecCoeff_e₂₃ (hpq : p + q = 3) (j : Fin 3) :
    vecCoeff hpq j (e₂₃ hpq) = 0 := by
  rw [vecCoeff, ← clBasis_12 hpq]
  exact coordSet_clBasis_ne (pair_ne_singleton hpq (by decide)).symm
@[simp] theorem vecCoeff_psI (hpq : p + q = 3) (j : Fin 3) :
    vecCoeff hpq j (psI hpq) = 0 := by
  rw [vecCoeff, ← clBasis_univ hpq]
  refine coordSet_clBasis_ne fun h ↦ ?_
  have := congrArg Finset.card h; simp [hpq] at this

@[simp] theorem bivecCoord₁₂_algebraMap (hpq : p + q = 3) (r : ℝ) :
    bivecCoord₁₂ hpq (algebraMap ℝ _ r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← clBasis_empty p q, bivecCoord₁₂,
    coordSet_clBasis_ne (pair_ne_empty hpq 0 1), smul_zero]
@[simp] theorem bivecCoord₁₂_one (hpq : p + q = 3) : bivecCoord₁₂ hpq 1 = 0 := by
  simpa using bivecCoord₁₂_algebraMap hpq 1
@[simp] theorem bivecCoord₁₂_basisVec (hpq : p + q = 3) (k : Fin 3) :
    bivecCoord₁₂ hpq (basisVec hpq k) = 0 := by
  rw [bivecCoord₁₂, ← clBasis_singleton hpq k]
  exact coordSet_clBasis_ne (pair_ne_singleton hpq (by decide))
@[simp] theorem bivecCoord₁₂_e₁ (hpq : p + q = 3) : bivecCoord₁₂ hpq (e₁ hpq) = 0 :=
  bivecCoord₁₂_basisVec hpq 0
@[simp] theorem bivecCoord₁₂_e₂ (hpq : p + q = 3) : bivecCoord₁₂ hpq (e₂ hpq) = 0 :=
  bivecCoord₁₂_basisVec hpq 1
@[simp] theorem bivecCoord₁₂_e₃ (hpq : p + q = 3) : bivecCoord₁₂ hpq (e₃ hpq) = 0 :=
  bivecCoord₁₂_basisVec hpq 2
@[simp] theorem bivecCoord₁₂_e₁₂ (hpq : p + q = 3) : bivecCoord₁₂ hpq (e₁₂ hpq) = 1 := by
  rw [bivecCoord₁₂, ← clBasis_01 hpq, coordSet_clBasis, ite_eq_left rfl]
@[simp] theorem bivecCoord₁₂_e₁₃ (hpq : p + q = 3) : bivecCoord₁₂ hpq (e₁₃ hpq) = 0 := by
  rw [bivecCoord₁₂, ← clBasis_02 hpq]
  exact coordSet_clBasis_ne (pair_ne_pair hpq (Or.inr ⟨by decide, by decide⟩))
@[simp] theorem bivecCoord₁₂_e₂₃ (hpq : p + q = 3) : bivecCoord₁₂ hpq (e₂₃ hpq) = 0 := by
  rw [bivecCoord₁₂, ← clBasis_12 hpq]
  exact coordSet_clBasis_ne (pair_ne_pair hpq (Or.inl ⟨by decide, by decide⟩))
@[simp] theorem bivecCoord₁₂_psI (hpq : p + q = 3) : bivecCoord₁₂ hpq (psI hpq) = 0 := by
  rw [bivecCoord₁₂, ← clBasis_univ hpq]
  exact coordSet_clBasis_ne (pair_ne_univ hpq (by decide))

@[simp] theorem bivecCoord₁₃_algebraMap (hpq : p + q = 3) (r : ℝ) :
    bivecCoord₁₃ hpq (algebraMap ℝ _ r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← clBasis_empty p q, bivecCoord₁₃,
    coordSet_clBasis_ne (pair_ne_empty hpq 0 2), smul_zero]
@[simp] theorem bivecCoord₁₃_one (hpq : p + q = 3) : bivecCoord₁₃ hpq 1 = 0 := by
  simpa using bivecCoord₁₃_algebraMap hpq 1
@[simp] theorem bivecCoord₁₃_basisVec (hpq : p + q = 3) (k : Fin 3) :
    bivecCoord₁₃ hpq (basisVec hpq k) = 0 := by
  rw [bivecCoord₁₃, ← clBasis_singleton hpq k]
  exact coordSet_clBasis_ne (pair_ne_singleton hpq (by decide))
@[simp] theorem bivecCoord₁₃_e₁ (hpq : p + q = 3) : bivecCoord₁₃ hpq (e₁ hpq) = 0 :=
  bivecCoord₁₃_basisVec hpq 0
@[simp] theorem bivecCoord₁₃_e₂ (hpq : p + q = 3) : bivecCoord₁₃ hpq (e₂ hpq) = 0 :=
  bivecCoord₁₃_basisVec hpq 1
@[simp] theorem bivecCoord₁₃_e₃ (hpq : p + q = 3) : bivecCoord₁₃ hpq (e₃ hpq) = 0 :=
  bivecCoord₁₃_basisVec hpq 2
@[simp] theorem bivecCoord₁₃_e₁₂ (hpq : p + q = 3) : bivecCoord₁₃ hpq (e₁₂ hpq) = 0 := by
  rw [bivecCoord₁₃, ← clBasis_01 hpq]
  exact coordSet_clBasis_ne (pair_ne_pair hpq (Or.inr ⟨by decide, by decide⟩))
@[simp] theorem bivecCoord₁₃_e₁₃ (hpq : p + q = 3) : bivecCoord₁₃ hpq (e₁₃ hpq) = 1 := by
  rw [bivecCoord₁₃, ← clBasis_02 hpq, coordSet_clBasis, ite_eq_left rfl]
@[simp] theorem bivecCoord₁₃_e₂₃ (hpq : p + q = 3) : bivecCoord₁₃ hpq (e₂₃ hpq) = 0 := by
  rw [bivecCoord₁₃, ← clBasis_12 hpq]
  exact coordSet_clBasis_ne (pair_ne_pair hpq (Or.inl ⟨by decide, by decide⟩))
@[simp] theorem bivecCoord₁₃_psI (hpq : p + q = 3) : bivecCoord₁₃ hpq (psI hpq) = 0 := by
  rw [bivecCoord₁₃, ← clBasis_univ hpq]
  exact coordSet_clBasis_ne (pair_ne_univ hpq (by decide))

@[simp] theorem bivecCoord₂₃_algebraMap (hpq : p + q = 3) (r : ℝ) :
    bivecCoord₂₃ hpq (algebraMap ℝ _ r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← clBasis_empty p q, bivecCoord₂₃,
    coordSet_clBasis_ne (pair_ne_empty hpq 1 2), smul_zero]
@[simp] theorem bivecCoord₂₃_one (hpq : p + q = 3) : bivecCoord₂₃ hpq 1 = 0 := by
  simpa using bivecCoord₂₃_algebraMap hpq 1
@[simp] theorem bivecCoord₂₃_basisVec (hpq : p + q = 3) (k : Fin 3) :
    bivecCoord₂₃ hpq (basisVec hpq k) = 0 := by
  rw [bivecCoord₂₃, ← clBasis_singleton hpq k]
  exact coordSet_clBasis_ne (pair_ne_singleton hpq (by decide))
@[simp] theorem bivecCoord₂₃_e₁ (hpq : p + q = 3) : bivecCoord₂₃ hpq (e₁ hpq) = 0 :=
  bivecCoord₂₃_basisVec hpq 0
@[simp] theorem bivecCoord₂₃_e₂ (hpq : p + q = 3) : bivecCoord₂₃ hpq (e₂ hpq) = 0 :=
  bivecCoord₂₃_basisVec hpq 1
@[simp] theorem bivecCoord₂₃_e₃ (hpq : p + q = 3) : bivecCoord₂₃ hpq (e₃ hpq) = 0 :=
  bivecCoord₂₃_basisVec hpq 2
@[simp] theorem bivecCoord₂₃_e₁₂ (hpq : p + q = 3) : bivecCoord₂₃ hpq (e₁₂ hpq) = 0 := by
  rw [bivecCoord₂₃, ← clBasis_01 hpq]
  exact coordSet_clBasis_ne (pair_ne_pair hpq (Or.inl ⟨by decide, by decide⟩)).symm
@[simp] theorem bivecCoord₂₃_e₁₃ (hpq : p + q = 3) : bivecCoord₂₃ hpq (e₁₃ hpq) = 0 := by
  rw [bivecCoord₂₃, ← clBasis_02 hpq]
  exact coordSet_clBasis_ne (pair_ne_pair hpq (Or.inl ⟨by decide, by decide⟩)).symm
@[simp] theorem bivecCoord₂₃_e₂₃ (hpq : p + q = 3) : bivecCoord₂₃ hpq (e₂₃ hpq) = 1 := by
  rw [bivecCoord₂₃, ← clBasis_12 hpq, coordSet_clBasis, ite_eq_left rfl]
@[simp] theorem bivecCoord₂₃_psI (hpq : p + q = 3) : bivecCoord₂₃ hpq (psI hpq) = 0 := by
  rw [bivecCoord₂₃, ← clBasis_univ hpq]
  exact coordSet_clBasis_ne (pair_ne_univ hpq (by decide))

@[simp] theorem trivecCoeff_algebraMap (hpq : p + q = 3) (r : ℝ) :
    trivecCoeff hpq (algebraMap ℝ _ r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, ← clBasis_empty p q, trivecCoeff]
  refine (mul_zero r ▸ ?_)
  rw [smul_eq_mul]; congr 1
  refine coordSet_clBasis_ne fun h ↦ ?_
  have := congrArg Finset.card h; simp [hpq] at this
@[simp] theorem trivecCoeff_one (hpq : p + q = 3) : trivecCoeff hpq 1 = 0 := by
  simpa using trivecCoeff_algebraMap hpq 1
@[simp] theorem trivecCoeff_basisVec (hpq : p + q = 3) (k : Fin 3) :
    trivecCoeff hpq (basisVec hpq k) = 0 := by
  rw [trivecCoeff, ← clBasis_singleton hpq k]
  refine coordSet_clBasis_ne fun h ↦ ?_
  have := congrArg Finset.card h; simp [hpq] at this
@[simp] theorem trivecCoeff_e₁ (hpq : p + q = 3) : trivecCoeff hpq (e₁ hpq) = 0 :=
  trivecCoeff_basisVec hpq 0
@[simp] theorem trivecCoeff_e₂ (hpq : p + q = 3) : trivecCoeff hpq (e₂ hpq) = 0 :=
  trivecCoeff_basisVec hpq 1
@[simp] theorem trivecCoeff_e₃ (hpq : p + q = 3) : trivecCoeff hpq (e₃ hpq) = 0 :=
  trivecCoeff_basisVec hpq 2
@[simp] theorem trivecCoeff_e₁₂ (hpq : p + q = 3) : trivecCoeff hpq (e₁₂ hpq) = 0 := by
  rw [trivecCoeff, ← clBasis_01 hpq]
  exact coordSet_clBasis_ne (pair_ne_univ hpq (by decide)).symm
@[simp] theorem trivecCoeff_e₁₃ (hpq : p + q = 3) : trivecCoeff hpq (e₁₃ hpq) = 0 := by
  rw [trivecCoeff, ← clBasis_02 hpq]
  exact coordSet_clBasis_ne (pair_ne_univ hpq (by decide)).symm
@[simp] theorem trivecCoeff_e₂₃ (hpq : p + q = 3) : trivecCoeff hpq (e₂₃ hpq) = 0 := by
  rw [trivecCoeff, ← clBasis_12 hpq]
  exact coordSet_clBasis_ne (pair_ne_univ hpq (by decide)).symm
@[simp] theorem trivecCoeff_psI (hpq : p + q = 3) : trivecCoeff hpq (psI hpq) = 1 := by
  rw [trivecCoeff, ← clBasis_univ hpq, coordSet_clBasis, ite_eq_left rfl]

private theorem finset_ext_three (hpq : p + q = 3) {s t : Finset (Fin (p + q))}
    (h0 : idx3 hpq 0 ∈ s ↔ idx3 hpq 0 ∈ t)
    (h1 : idx3 hpq 1 ∈ s ↔ idx3 hpq 1 ∈ t)
    (h2 : idx3 hpq 2 ∈ s ↔ idx3 hpq 2 ∈ t) : s = t := by
  ext x
  have hx : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
  rcases hx with hx | hx | hx
  · rwa [show x = idx3 hpq 0 from Fin.ext hx]
  · rwa [show x = idx3 hpq 1 from Fin.ext hx]
  · rwa [show x = idx3 hpq 2 from Fin.ext hx]

/-- Every multivector `A : Cl(p, q)` (`p + q = 3`) decomposes canonically as
`a₀ + ba + 𝒜 + a₁₂₃ I`. -/
theorem decompose_eq (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    A = algebraMap ℝ _ (scalarCoeff p q A) + vecPart hpq A + bivecPart hpq A +
      trivecCoeff hpq A • psI hpq := by
  let b := clBasis p q
  let s0 : Finset (Fin (p + q)) := ∅
  let s1 : Finset (Fin (p + q)) := {idx3 hpq 0}
  let s2 : Finset (Fin (p + q)) := {idx3 hpq 1}
  let s3 : Finset (Fin (p + q)) := {idx3 hpq 2}
  let s12 : Finset (Fin (p + q)) := {idx3 hpq 0, idx3 hpq 1}
  let s13 : Finset (Fin (p + q)) := {idx3 hpq 0, idx3 hpq 2}
  let s23 : Finset (Fin (p + q)) := {idx3 hpq 1, idx3 hpq 2}
  let s123 : Finset (Fin (p + q)) := Finset.univ
  have huniv : (Finset.univ : Finset (Finset (Fin (p + q)))) =
      {s0, s1, s2, s3, s12, s13, s23, s123} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : idx3 hpq 0 ∈ t <;> by_cases h1 : idx3 hpq 1 ∈ t <;>
      by_cases h2 : idx3 hpq 2 ∈ t
    · right; right; right; right; right; right; right
      exact finset_ext_three hpq (by simp [s123, h0]) (by simp [s123, h1]) (by simp [s123, h2])
    · right; right; right; right; left
      exact finset_ext_three hpq (by simp [s12, h0]) (by simp [s12, h1])
        (by simp [s12, h2, (idx3_injective hpq).eq_iff])
    · right; right; right; right; right; left
      exact finset_ext_three hpq (by simp [s13, h0])
        (by simp [s13, h1, (idx3_injective hpq).eq_iff]) (by simp [s13, h2])
    · right; left
      exact finset_ext_three hpq (by simp [s1, h0])
        (by simp [s1, h1, (idx3_injective hpq).eq_iff])
        (by simp [s1, h2, (idx3_injective hpq).eq_iff])
    · right; right; right; right; right; right; left
      exact finset_ext_three hpq (by simp [s23, h0, (idx3_injective hpq).eq_iff])
        (by simp [s23, h1]) (by simp [s23, h2])
    · right; right; left
      exact finset_ext_three hpq (by simp [s2, h0, (idx3_injective hpq).eq_iff])
        (by simp [s2, h1]) (by simp [s2, h2, (idx3_injective hpq).eq_iff])
    · right; right; right; left
      exact finset_ext_three hpq (by simp [s3, h0, (idx3_injective hpq).eq_iff])
        (by simp [s3, h1, (idx3_injective hpq).eq_iff]) (by simp [s3, h2])
    · left
      exact finset_ext_three hpq (by simp [s0, h0]) (by simp [s0, h1]) (by simp [s0, h2])
  have hsum' : A = ∑ t ∈ ({s0, s1, s2, s3, s12, s13, s23, s123} : Finset _),
      b.repr A t • b t := by rw [← huniv, b.sum_repr A]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hsum'
  · have hb0 : b s0 = 1 := clBasis_empty p q
    have hb1 : b s1 = e₁ hpq := clBasis_singleton hpq 0
    have hb2 : b s2 = e₂ hpq := clBasis_singleton hpq 1
    have hb3 : b s3 = e₃ hpq := clBasis_singleton hpq 2
    have hb12 : b s12 = e₁₂ hpq := clBasis_01 hpq
    have hb13 : b s13 = e₁₃ hpq := clBasis_02 hpq
    have hb23 : b s23 = e₂₃ hpq := clBasis_12 hpq
    have hb123 : b s123 = psI hpq := clBasis_univ hpq
    have hc0 : b.repr A s0 = scalarCoeff p q A := (scalarCoeff_eq_coord_empty A).symm
    have hc1 : b.repr A s1 = vecCoeff hpq 0 A := rfl
    have hc2 : b.repr A s2 = vecCoeff hpq 1 A := rfl
    have hc3 : b.repr A s3 = vecCoeff hpq 2 A := rfl
    have hc12 : b.repr A s12 = bivecCoord₁₂ hpq A := rfl
    have hc13 : b.repr A s13 = bivecCoord₁₃ hpq A := rfl
    have hc23 : b.repr A s23 = bivecCoord₂₃ hpq A := rfl
    have hc123 : b.repr A s123 = trivecCoeff hpq A := rfl
    conv_lhs =>
      rw [hsum', hb0, hb1, hb2, hb3, hb12, hb13, hb23, hb123,
        hc0, hc1, hc2, hc3, hc12, hc13, hc23, hc123]
    rw [Algebra.algebraMap_eq_smul_one, vecPart_def, bivecPart_def]
    abel
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    repeat' constructor
    all_goals
      intro h
      have h0 := congrArg (idx3 hpq 0 ∈ ·) h
      have h1 := congrArg (idx3 hpq 1 ∈ ·) h
      have h2 := congrArg (idx3 hpq 2 ∈ ·) h
      simp [s0, s1, s2, s3, s12, s13, s23, s123, (idx3_injective hpq).eq_iff] at h0 h1 h2

/-- Scalar inner product `x · y` extracted via `scalarTrace` of `(1/2)(xy + yx)`. -/
noncomputable def dotScalar (p q : ℕ) (x y : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  scalarTrace (realCliffordForm p q) ((1 / 2 : ℝ) • (x * y + y * x))

/-- Grade-3 outer product `ba ∧ 𝒜` of a vector `ba` and a bivector `𝒜`:
`(1 / 2) • (ba * 𝒜 + 𝒜 * ba)`. -/
noncomputable def wedgeBV {p q : ℕ} (ba 𝒜 : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  (1 / 2 : ℝ) • (ba * 𝒜 + 𝒜 * ba)

/-- Determinant of a 3D multivector: `A * star A * involute A * reverse A`. -/
noncomputable def mvDet {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  A * star A * involute A * reverse A

theorem dotScalar_def (p q : ℕ) (x y : CliffordAlgebra (realCliffordForm p q)) :
    dotScalar p q x y =
      scalarTrace (realCliffordForm p q) ((1 / 2 : ℝ) • (x * y + y * x)) := (rfl)

theorem wedgeBV_def {p q : ℕ} (ba 𝒜 : CliffordAlgebra (realCliffordForm p q)) :
    wedgeBV ba 𝒜 = (1 / 2 : ℝ) • (ba * 𝒜 + 𝒜 * ba) := (rfl)

theorem mvDet_def {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    mvDet A = A * star A * involute A * reverse A := (rfl)

end BasisAndDecomposition

section AlgebraicIdentities

variable {p q : ℕ}

private theorem bivector_basis_sq (hpq : p + q = 3) (j k : Fin 3) (hjk : j ≠ k) :
    (basisVec hpq j * basisVec hpq k) * (basisVec hpq j * basisVec hpq k) =
      algebraMap ℝ _ (-(realCliffordWeight p q (idx3 hpq j) *
        realCliffordWeight p q (idx3 hpq k))) := by
  have hcomm := basisVec_mul_comm_neg hpq hjk
  calc (basisVec hpq j * basisVec hpq k) * (basisVec hpq j * basisVec hpq k)
      = basisVec hpq j * (basisVec hpq k * basisVec hpq j) * basisVec hpq k := by noncomm_ring
    _ = -((basisVec hpq j * basisVec hpq j) * (basisVec hpq k * basisVec hpq k)) := by
          rw [← neg_eq_iff_eq_neg.mpr hcomm]; noncomm_ring
    _ = _ := by rw [basisVec_mul_self, basisVec_mul_self, ← map_mul, ← map_neg]

@[simp] theorem e₁₂_mul_self (hpq : p + q = 3) :
    e₁₂ hpq * e₁₂ hpq = algebraMap ℝ _
      (-(realCliffordWeight p q (idx3 hpq 0) * realCliffordWeight p q (idx3 hpq 1))) :=
  bivector_basis_sq hpq 0 1 (by decide)

@[simp] theorem e₁₃_mul_self (hpq : p + q = 3) :
    e₁₃ hpq * e₁₃ hpq = algebraMap ℝ _
      (-(realCliffordWeight p q (idx3 hpq 0) * realCliffordWeight p q (idx3 hpq 2))) :=
  bivector_basis_sq hpq 0 2 (by decide)

@[simp] theorem e₂₃_mul_self (hpq : p + q = 3) :
    e₂₃ hpq * e₂₃ hpq = algebraMap ℝ _
      (-(realCliffordWeight p q (idx3 hpq 1) * realCliffordWeight p q (idx3 hpq 2))) :=
  bivector_basis_sq hpq 1 2 (by decide)

/-- Square of the vector part `ba = vecPart hpq A` is a scalar. -/
theorem vecPart_mul_self (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    vecPart hpq A * vecPart hpq A =
      algebraMap ℝ _ (realCliffordWeight p q (idx3 hpq 0) * (vecCoeff hpq 0 A) ^ 2 +
        realCliffordWeight p q (idx3 hpq 1) * (vecCoeff hpq 1 A) ^ 2 +
        realCliffordWeight p q (idx3 hpq 2) * (vecCoeff hpq 2 A) ^ 2) := by
  have h12 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 1)
  have h13 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 2)
  have h23 := basisVec_mul_comm_neg hpq (by decide : (1 : Fin 3) ≠ 2)
  have he1 := basisVec_mul_self hpq 0
  have he2 := basisVec_mul_self hpq 1
  have he3 := basisVec_mul_self hpq 2
  rw [vecPart_def]
  simp only [e₁_def, e₂_def, e₃_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [he1, he2, he3, h12, h13, h23]
  simp only [Algebra.algebraMap_eq_smul_one, smul_add, smul_neg, smul_smul]
  module

private theorem bivec_anticomm_12_13 (hpq : p + q = 3) :
    e₁₂ hpq * e₁₃ hpq + e₁₃ hpq * e₁₂ hpq = 0 := by
  have h12 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 1)
  have h13 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 2)
  have h23 := basisVec_mul_comm_neg hpq (by decide : (1 : Fin 3) ≠ 2)
  rw [e₁₂_def, e₁₃_def, e₁_def, e₂_def, e₃_def]
  calc basisVec hpq 0 * basisVec hpq 1 * (basisVec hpq 0 * basisVec hpq 2) +
        basisVec hpq 0 * basisVec hpq 2 * (basisVec hpq 0 * basisVec hpq 1)
      = basisVec hpq 0 * (basisVec hpq 1 * basisVec hpq 0) * basisVec hpq 2 +
        basisVec hpq 0 * (basisVec hpq 2 * basisVec hpq 0) * basisVec hpq 1 := by noncomm_ring
    _ = -(basisVec hpq 0 * basisVec hpq 0 * (basisVec hpq 1 * basisVec hpq 2 +
          basisVec hpq 2 * basisVec hpq 1)) := by
        rw [← neg_eq_iff_eq_neg.mpr h12, ← neg_eq_iff_eq_neg.mpr h13]; noncomm_ring
    _ = 0 := by rw [h23, neg_add_cancel, mul_zero, neg_zero]

private theorem bivec_anticomm_12_23 (hpq : p + q = 3) :
    e₁₂ hpq * e₂₃ hpq + e₂₃ hpq * e₁₂ hpq = 0 := by
  have h12 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 1)
  have h13 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 2)
  have h23 := basisVec_mul_comm_neg hpq (by decide : (1 : Fin 3) ≠ 2)
  have he2 := basisVec_mul_self hpq 1
  rw [e₁₂_def, e₂₃_def, e₁_def, e₂_def, e₃_def]
  have hL : basisVec hpq 0 * basisVec hpq 1 * (basisVec hpq 1 * basisVec hpq 2) =
      realCliffordWeight p q (idx3 hpq 1) • (basisVec hpq 0 * basisVec hpq 2) := by
    calc basisVec hpq 0 * basisVec hpq 1 * (basisVec hpq 1 * basisVec hpq 2)
        = basisVec hpq 0 * (basisVec hpq 1 * basisVec hpq 1) * basisVec hpq 2 := by noncomm_ring
      _ = basisVec hpq 0 * algebraMap ℝ _ (realCliffordWeight p q (idx3 hpq 1)) *
            basisVec hpq 2 := by rw [he2]
      _ = realCliffordWeight p q (idx3 hpq 1) • (basisVec hpq 0 * basisVec hpq 2) := by
            rw [← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc]
  have hR : basisVec hpq 1 * basisVec hpq 2 * (basisVec hpq 0 * basisVec hpq 1) =
      -(realCliffordWeight p q (idx3 hpq 1) • (basisVec hpq 0 * basisVec hpq 2)) := by
    calc basisVec hpq 1 * basisVec hpq 2 * (basisVec hpq 0 * basisVec hpq 1)
        = basisVec hpq 1 * (basisVec hpq 2 * basisVec hpq 0) * basisVec hpq 1 := by noncomm_ring
      _ = -(basisVec hpq 1 * (basisVec hpq 0 * basisVec hpq 2) * basisVec hpq 1) := by
            rw [← neg_eq_iff_eq_neg.mpr h13]; noncomm_ring
      _ = -((basisVec hpq 1 * basisVec hpq 0) * (basisVec hpq 2 * basisVec hpq 1)) := by
            noncomm_ring
      _ = -((-(basisVec hpq 0 * basisVec hpq 1)) * (-(basisVec hpq 1 * basisVec hpq 2))) := by
            rw [← neg_eq_iff_eq_neg.mpr h12, ← neg_eq_iff_eq_neg.mpr h23]
      _ = -(basisVec hpq 0 * basisVec hpq 1 * (basisVec hpq 1 * basisVec hpq 2)) := by
            noncomm_ring
      _ = _ := by rw [hL]
  rw [hL, hR, add_neg_cancel]

private theorem bivec_anticomm_13_23 (hpq : p + q = 3) :
    e₁₃ hpq * e₂₃ hpq + e₂₃ hpq * e₁₃ hpq = 0 := by
  have h12 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 1)
  have h13 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 2)
  have h23 := basisVec_mul_comm_neg hpq (by decide : (1 : Fin 3) ≠ 2)
  have he3 := basisVec_mul_self hpq 2
  rw [e₁₃_def, e₂₃_def, e₁_def, e₂_def, e₃_def]
  have hL : basisVec hpq 0 * basisVec hpq 2 * (basisVec hpq 1 * basisVec hpq 2) =
      -(realCliffordWeight p q (idx3 hpq 2) • (basisVec hpq 0 * basisVec hpq 1)) := by
    calc basisVec hpq 0 * basisVec hpq 2 * (basisVec hpq 1 * basisVec hpq 2)
        = basisVec hpq 0 * (basisVec hpq 2 * basisVec hpq 1) * basisVec hpq 2 := by noncomm_ring
      _ = -(basisVec hpq 0 * (basisVec hpq 1 * basisVec hpq 2) * basisVec hpq 2) := by
            rw [← neg_eq_iff_eq_neg.mpr h23]; noncomm_ring
      _ = -(basisVec hpq 0 * basisVec hpq 1 * (basisVec hpq 2 * basisVec hpq 2)) := by
            noncomm_ring
      _ = -(basisVec hpq 0 * basisVec hpq 1 *
            algebraMap ℝ _ (realCliffordWeight p q (idx3 hpq 2))) := by rw [he3]
      _ = -(realCliffordWeight p q (idx3 hpq 2) • (basisVec hpq 0 * basisVec hpq 1)) := by
            rw [← Algebra.commutes, ← Algebra.smul_def]
  have hR : basisVec hpq 1 * basisVec hpq 2 * (basisVec hpq 0 * basisVec hpq 2) =
      realCliffordWeight p q (idx3 hpq 2) • (basisVec hpq 0 * basisVec hpq 1) := by
    calc basisVec hpq 1 * basisVec hpq 2 * (basisVec hpq 0 * basisVec hpq 2)
        = basisVec hpq 1 * (basisVec hpq 2 * basisVec hpq 0) * basisVec hpq 2 := by noncomm_ring
      _ = -(basisVec hpq 1 * (basisVec hpq 0 * basisVec hpq 2) * basisVec hpq 2) := by
            rw [← neg_eq_iff_eq_neg.mpr h13]; noncomm_ring
      _ = -((basisVec hpq 1 * basisVec hpq 0) * (basisVec hpq 2 * basisVec hpq 2)) := by
            noncomm_ring
      _ = (basisVec hpq 0 * basisVec hpq 1) * (basisVec hpq 2 * basisVec hpq 2) := by
            rw [← neg_eq_iff_eq_neg.mpr h12]; noncomm_ring
      _ = realCliffordWeight p q (idx3 hpq 2) • (basisVec hpq 0 * basisVec hpq 1) := by
            rw [he3, ← Algebra.commutes, ← Algebra.smul_def]
  rw [hL, hR, neg_add_cancel]

/-- Square of the bivector part `𝒜 = bivecPart hpq A` is a scalar. -/
theorem bivecPart_mul_self (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    bivecPart hpq A * bivecPart hpq A =
      algebraMap ℝ _ (-(realCliffordWeight p q (idx3 hpq 0) *
          realCliffordWeight p q (idx3 hpq 1) * (bivecCoord₁₂ hpq A) ^ 2 +
        realCliffordWeight p q (idx3 hpq 0) *
          realCliffordWeight p q (idx3 hpq 2) * (bivecCoord₁₃ hpq A) ^ 2 +
        realCliffordWeight p q (idx3 hpq 1) *
          realCliffordWeight p q (idx3 hpq 2) * (bivecCoord₂₃ hpq A) ^ 2)) := by
  have hcross1 : e₁₃ hpq * e₁₂ hpq = -(e₁₂ hpq * e₁₃ hpq) :=
    eq_neg_of_add_eq_zero_right (bivec_anticomm_12_13 hpq)
  have hcross2 : e₂₃ hpq * e₁₂ hpq = -(e₁₂ hpq * e₂₃ hpq) :=
    eq_neg_of_add_eq_zero_right (bivec_anticomm_12_23 hpq)
  have hcross3 : e₂₃ hpq * e₁₃ hpq = -(e₁₃ hpq * e₂₃ hpq) :=
    eq_neg_of_add_eq_zero_right (bivec_anticomm_13_23 hpq)
  rw [bivecPart_def]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [e₁₂_mul_self, e₁₃_mul_self, e₂₃_mul_self, hcross1, hcross2, hcross3]
  simp only [Algebra.algebraMap_eq_smul_one, smul_add, smul_neg, smul_smul]
  module

private theorem vec_bivec_anticomm (hpq : p + q = 3) :
    (e₁ hpq * e₁₂ hpq + e₁₂ hpq * e₁ hpq = 0) ∧
    (e₁ hpq * e₁₃ hpq + e₁₃ hpq * e₁ hpq = 0) ∧
    (e₁ hpq * e₂₃ hpq + e₂₃ hpq * e₁ hpq = (2 : ℝ) • psI hpq) ∧
    (e₂ hpq * e₁₂ hpq + e₁₂ hpq * e₂ hpq = 0) ∧
    (e₂ hpq * e₁₃ hpq + e₁₃ hpq * e₂ hpq = (-2 : ℝ) • psI hpq) ∧
    (e₂ hpq * e₂₃ hpq + e₂₃ hpq * e₂ hpq = 0) ∧
    (e₃ hpq * e₁₂ hpq + e₁₂ hpq * e₃ hpq = (2 : ℝ) • psI hpq) ∧
    (e₃ hpq * e₁₃ hpq + e₁₃ hpq * e₃ hpq = 0) ∧
    (e₃ hpq * e₂₃ hpq + e₂₃ hpq * e₃ hpq = 0) := by
  have h12 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 1)
  have h13 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 2)
  have h23 := basisVec_mul_comm_neg hpq (by decide : (1 : Fin 3) ≠ 2)
  rw [e₁₂_def, e₁₃_def, e₂₃_def, psI_def, e₁_def, e₂_def, e₃_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc basisVec hpq 0 * (basisVec hpq 0 * basisVec hpq 1) +
          basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 0
        = basisVec hpq 0 * basisVec hpq 0 * basisVec hpq 1 +
            basisVec hpq 0 * (basisVec hpq 1 * basisVec hpq 0) := by noncomm_ring
      _ = 0 := by rw [← neg_eq_iff_eq_neg.mpr h12]; noncomm_ring
  · calc basisVec hpq 0 * (basisVec hpq 0 * basisVec hpq 2) +
          basisVec hpq 0 * basisVec hpq 2 * basisVec hpq 0
        = basisVec hpq 0 * basisVec hpq 0 * basisVec hpq 2 +
            basisVec hpq 0 * (basisVec hpq 2 * basisVec hpq 0) := by noncomm_ring
      _ = 0 := by rw [← neg_eq_iff_eq_neg.mpr h13]; noncomm_ring
  · calc basisVec hpq 0 * (basisVec hpq 1 * basisVec hpq 2) +
          basisVec hpq 1 * basisVec hpq 2 * basisVec hpq 0
        = basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 2 +
            basisVec hpq 1 * (basisVec hpq 2 * basisVec hpq 0) := by noncomm_ring
      _ = basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 2 +
            basisVec hpq 1 * (-(basisVec hpq 0 * basisVec hpq 2)) := by
            rw [← neg_eq_iff_eq_neg.mpr h13]
      _ = basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 2 +
            (-(basisVec hpq 1 * basisVec hpq 0)) * basisVec hpq 2 := by noncomm_ring
      _ = (2 : ℝ) • (basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 2) := by
            rw [← neg_eq_iff_eq_neg.mpr h12, neg_neg, two_smul]
  · rw [← mul_assoc, h12]; noncomm_ring
  · calc basisVec hpq 1 * (basisVec hpq 0 * basisVec hpq 2) +
          basisVec hpq 0 * basisVec hpq 2 * basisVec hpq 1
        = (basisVec hpq 1 * basisVec hpq 0) * basisVec hpq 2 +
            basisVec hpq 0 * (basisVec hpq 2 * basisVec hpq 1) := by noncomm_ring
      _ = (-(basisVec hpq 0 * basisVec hpq 1)) * basisVec hpq 2 +
            basisVec hpq 0 * (-(basisVec hpq 1 * basisVec hpq 2)) := by
            rw [← neg_eq_iff_eq_neg.mpr h12, ← neg_eq_iff_eq_neg.mpr h23]
      _ = (-2 : ℝ) • (basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 2) := by
            rw [show (-2 : ℝ) • (basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 2) =
                -((2 : ℝ) • (basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 2)) by module,
              two_smul]
            noncomm_ring
  · calc basisVec hpq 1 * (basisVec hpq 1 * basisVec hpq 2) +
          basisVec hpq 1 * basisVec hpq 2 * basisVec hpq 1
        = basisVec hpq 1 * basisVec hpq 1 * basisVec hpq 2 +
            basisVec hpq 1 * (basisVec hpq 2 * basisVec hpq 1) := by noncomm_ring
      _ = 0 := by rw [← neg_eq_iff_eq_neg.mpr h23]; noncomm_ring
  · calc basisVec hpq 2 * (basisVec hpq 0 * basisVec hpq 1) +
          basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 2
        = (basisVec hpq 2 * basisVec hpq 0) * basisVec hpq 1 +
            basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 2 := by noncomm_ring
      _ = (-(basisVec hpq 0 * basisVec hpq 2)) * basisVec hpq 1 +
            basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 2 := by
            rw [← neg_eq_iff_eq_neg.mpr h13]
      _ = -(basisVec hpq 0 * (basisVec hpq 2 * basisVec hpq 1)) +
            basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 2 := by noncomm_ring
      _ = (2 : ℝ) • (basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 2) := by
            rw [← neg_eq_iff_eq_neg.mpr h23, mul_neg, neg_neg, ← mul_assoc, two_smul]
  · rw [← mul_assoc, h13]; noncomm_ring
  · rw [← mul_assoc, h23]; noncomm_ring

/-- Explicit pseudoscalar formula for the wedge product `ba ∧ 𝒜` of the vector and bivector
parts of a multivector `A`. -/
theorem wedgeBV_vecPart_bivecPart (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    wedgeBV (vecPart hpq A) (bivecPart hpq A) =
      (vecCoeff hpq 0 A * bivecCoord₂₃ hpq A - vecCoeff hpq 1 A * bivecCoord₁₃ hpq A +
        vecCoeff hpq 2 A * bivecCoord₁₂ hpq A) • psI hpq := by
  obtain ⟨h1_12, h1_13, h1_23, h2_12, h2_13, h2_23, h3_12, h3_13, h3_23⟩ :=
    vec_bivec_anticomm hpq
  have r12_1 : e₁₂ hpq * e₁ hpq = -(e₁ hpq * e₁₂ hpq) := eq_neg_of_add_eq_zero_right h1_12
  have r13_1 : e₁₃ hpq * e₁ hpq = -(e₁ hpq * e₁₃ hpq) := eq_neg_of_add_eq_zero_right h1_13
  have r23_1 : e₂₃ hpq * e₁ hpq = (2 : ℝ) • psI hpq - e₁ hpq * e₂₃ hpq :=
    eq_sub_of_add_eq' h1_23
  have r12_2 : e₁₂ hpq * e₂ hpq = -(e₂ hpq * e₁₂ hpq) := eq_neg_of_add_eq_zero_right h2_12
  have r13_2 : e₁₃ hpq * e₂ hpq = (-2 : ℝ) • psI hpq - e₂ hpq * e₁₃ hpq :=
    eq_sub_of_add_eq' h2_13
  have r23_2 : e₂₃ hpq * e₂ hpq = -(e₂ hpq * e₂₃ hpq) := eq_neg_of_add_eq_zero_right h2_23
  have r12_3 : e₁₂ hpq * e₃ hpq = (2 : ℝ) • psI hpq - e₃ hpq * e₁₂ hpq :=
    eq_sub_of_add_eq' h3_12
  have r13_3 : e₁₃ hpq * e₃ hpq = -(e₃ hpq * e₁₃ hpq) := eq_neg_of_add_eq_zero_right h3_13
  have r23_3 : e₂₃ hpq * e₃ hpq = -(e₃ hpq * e₂₃ hpq) := eq_neg_of_add_eq_zero_right h3_23
  rw [wedgeBV_def, vecPart_def, bivecPart_def]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [r12_1, r13_1, r23_1, r12_2, r13_2, r23_2, r12_3, r13_3, r23_3]
  simp only [smul_sub, smul_neg, smul_smul]
  module

/-- Vector inner product `ba · ba` matches `vecPart * vecPart`. -/
theorem vecPart_mul_self_eq_dotScalar (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    vecPart hpq A * vecPart hpq A =
      algebraMap ℝ _ (dotScalar p q (vecPart hpq A) (vecPart hpq A)) := by
  rw [dotScalar_def, vecPart_mul_self hpq A, ← two_smul ℝ (algebraMap ℝ _ _), smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, scalarTrace_algebraMap]

/-- Bivector inner product `𝒜 · 𝒜` matches `bivecPart * bivecPart`. -/
theorem bivecPart_mul_self_eq_dotScalar (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    bivecPart hpq A * bivecPart hpq A =
      algebraMap ℝ _ (dotScalar p q (bivecPart hpq A) (bivecPart hpq A)) := by
  rw [dotScalar_def, bivecPart_mul_self hpq A, ← two_smul ℝ (algebraMap ℝ _ _), smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, scalarTrace_algebraMap]

/-- Coordinate expression for `ba · ba`. -/
@[simp]
theorem dotScalar_vecPart (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    dotScalar p q (vecPart hpq A) (vecPart hpq A) =
      realCliffordWeight p q (idx3 hpq 0) * (vecCoeff hpq 0 A) ^ 2 +
        realCliffordWeight p q (idx3 hpq 1) * (vecCoeff hpq 1 A) ^ 2 +
        realCliffordWeight p q (idx3 hpq 2) * (vecCoeff hpq 2 A) ^ 2 := by
  apply algebraMap_injective (realCliffordForm p q)
  rw [← vecPart_mul_self_eq_dotScalar hpq A, vecPart_mul_self]

/-- Coordinate expression for `𝒜 · 𝒜`. -/
@[simp]
theorem dotScalar_bivecPart (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    dotScalar p q (bivecPart hpq A) (bivecPart hpq A) =
      -(realCliffordWeight p q (idx3 hpq 0) *
          realCliffordWeight p q (idx3 hpq 1) * (bivecCoord₁₂ hpq A) ^ 2 +
        realCliffordWeight p q (idx3 hpq 0) *
          realCliffordWeight p q (idx3 hpq 2) * (bivecCoord₁₃ hpq A) ^ 2 +
        realCliffordWeight p q (idx3 hpq 1) *
          realCliffordWeight p q (idx3 hpq 2) * (bivecCoord₂₃ hpq A) ^ 2) := by
  apply algebraMap_injective (realCliffordForm p q)
  rw [← bivecPart_mul_self_eq_dotScalar hpq A, bivecPart_mul_self]

/-- Fundamental quadratic identity `(ba + 𝒜)² = (ba · ba + 𝒜 · 𝒜) + 2 (ba ∧ 𝒜)`. -/
theorem vecBivecPart_mul_self (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    vecBivecPart hpq A * vecBivecPart hpq A =
      algebraMap ℝ _ (dotScalar p q (vecPart hpq A) (vecPart hpq A) +
        dotScalar p q (bivecPart hpq A) (bivecPart hpq A)) +
        (2 : ℝ) • wedgeBV (vecPart hpq A) (bivecPart hpq A) := by
  rw [vecBivecPart_def]
  simp only [add_mul, mul_add]
  rw [vecPart_mul_self_eq_dotScalar, bivecPart_mul_self_eq_dotScalar, wedgeBV_def, map_add]
  rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
  abel

@[simp] theorem involute_basisVec (hpq : p + q = 3) (k : Fin 3) :
    involute (basisVec hpq k) = -basisVec hpq k := involute_ι _
@[simp] theorem reverse_basisVec (hpq : p + q = 3) (k : Fin 3) :
    reverse (basisVec hpq k) = basisVec hpq k := reverse_ι _
@[simp] theorem star_basisVec (hpq : p + q = 3) (k : Fin 3) :
    star (basisVec hpq k) = -basisVec hpq k := star_ι _

@[simp] theorem involute_e₁ (hpq : p + q = 3) : involute (e₁ hpq) = -e₁ hpq :=
  involute_basisVec hpq 0
@[simp] theorem involute_e₂ (hpq : p + q = 3) : involute (e₂ hpq) = -e₂ hpq :=
  involute_basisVec hpq 1
@[simp] theorem involute_e₃ (hpq : p + q = 3) : involute (e₃ hpq) = -e₃ hpq :=
  involute_basisVec hpq 2
@[simp] theorem reverse_e₁ (hpq : p + q = 3) : reverse (e₁ hpq) = e₁ hpq :=
  reverse_basisVec hpq 0
@[simp] theorem reverse_e₂ (hpq : p + q = 3) : reverse (e₂ hpq) = e₂ hpq :=
  reverse_basisVec hpq 1
@[simp] theorem reverse_e₃ (hpq : p + q = 3) : reverse (e₃ hpq) = e₃ hpq :=
  reverse_basisVec hpq 2
@[simp] theorem star_e₁ (hpq : p + q = 3) : star (e₁ hpq) = -e₁ hpq :=
  star_basisVec hpq 0
@[simp] theorem star_e₂ (hpq : p + q = 3) : star (e₂ hpq) = -e₂ hpq :=
  star_basisVec hpq 1
@[simp] theorem star_e₃ (hpq : p + q = 3) : star (e₃ hpq) = -e₃ hpq :=
  star_basisVec hpq 2

@[simp] theorem involute_e₁₂ (hpq : p + q = 3) : involute (e₁₂ hpq) = e₁₂ hpq := by
  rw [e₁₂_def, map_mul, involute_e₁, involute_e₂, neg_mul_neg]
@[simp] theorem involute_e₁₃ (hpq : p + q = 3) : involute (e₁₃ hpq) = e₁₃ hpq := by
  rw [e₁₃_def, map_mul, involute_e₁, involute_e₃, neg_mul_neg]
@[simp] theorem involute_e₂₃ (hpq : p + q = 3) : involute (e₂₃ hpq) = e₂₃ hpq := by
  rw [e₂₃_def, map_mul, involute_e₂, involute_e₃, neg_mul_neg]

@[simp] theorem reverse_e₁₂ (hpq : p + q = 3) : reverse (e₁₂ hpq) = -e₁₂ hpq := by
  rw [e₁₂_def, reverse.map_mul, reverse_e₁, reverse_e₂, e₁_def, e₂_def]
  exact basisVec_mul_comm_neg hpq (by decide : (1 : Fin 3) ≠ 0)
@[simp] theorem reverse_e₁₃ (hpq : p + q = 3) : reverse (e₁₃ hpq) = -e₁₃ hpq := by
  rw [e₁₃_def, reverse.map_mul, reverse_e₁, reverse_e₃, e₁_def, e₃_def]
  exact basisVec_mul_comm_neg hpq (by decide : (2 : Fin 3) ≠ 0)
@[simp] theorem reverse_e₂₃ (hpq : p + q = 3) : reverse (e₂₃ hpq) = -e₂₃ hpq := by
  rw [e₂₃_def, reverse.map_mul, reverse_e₂, reverse_e₃, e₂_def, e₃_def]
  exact basisVec_mul_comm_neg hpq (by decide : (2 : Fin 3) ≠ 1)

@[simp] theorem star_e₁₂ (hpq : p + q = 3) : star (e₁₂ hpq) = -e₁₂ hpq := by
  rw [star_def, involute_e₁₂, reverse_e₁₂]
@[simp] theorem star_e₁₃ (hpq : p + q = 3) : star (e₁₃ hpq) = -e₁₃ hpq := by
  rw [star_def, involute_e₁₃, reverse_e₁₃]
@[simp] theorem star_e₂₃ (hpq : p + q = 3) : star (e₂₃ hpq) = -e₂₃ hpq := by
  rw [star_def, involute_e₂₃, reverse_e₂₃]

@[simp] theorem involute_psI (hpq : p + q = 3) : involute (psI hpq) = -psI hpq := by
  rw [psI_def, map_mul, map_mul, involute_e₁, involute_e₂, involute_e₃]; noncomm_ring
@[simp] theorem reverse_psI (hpq : p + q = 3) : reverse (psI hpq) = -psI hpq := by
  rw [psI_def, reverse.map_mul, reverse.map_mul, reverse_e₁, reverse_e₂, reverse_e₃]
  have h12 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 1)
  have h13 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 2)
  have h23 := basisVec_mul_comm_neg hpq (by decide : (1 : Fin 3) ≠ 2)
  change e₃ hpq * (e₂ hpq * e₁ hpq) = -(e₁ hpq * e₂ hpq * e₃ hpq)
  rw [e₁_def, e₂_def, e₃_def, ← neg_eq_iff_eq_neg.mpr h12, mul_neg, ← mul_assoc,
    ← neg_eq_iff_eq_neg.mpr h13, neg_mul, neg_neg, mul_assoc, ← neg_eq_iff_eq_neg.mpr h23,
    mul_neg, ← mul_assoc]
@[simp] theorem star_psI (hpq : p + q = 3) : star (psI hpq) = psI hpq := by
  rw [star_def, involute_psI, map_neg, reverse_psI, neg_neg]

@[simp] theorem involute_vecPart (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    involute (vecPart hpq A) = -vecPart hpq A := by
  rw [vecPart_def]; simp; abel
@[simp] theorem reverse_vecPart (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    reverse (vecPart hpq A) = vecPart hpq A := by
  rw [vecPart_def]; simp
@[simp] theorem star_vecPart (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    star (vecPart hpq A) = -vecPart hpq A := by
  rw [star_def, involute_vecPart, map_neg, reverse_vecPart]

@[simp] theorem involute_bivecPart (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    involute (bivecPart hpq A) = bivecPart hpq A := by
  rw [bivecPart_def]; simp
@[simp] theorem reverse_bivecPart (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    reverse (bivecPart hpq A) = -bivecPart hpq A := by
  rw [bivecPart_def]; simp; abel
@[simp] theorem star_bivecPart (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    star (bivecPart hpq A) = -bivecPart hpq A := by
  rw [star_def, involute_bivecPart, reverse_bivecPart]

/-- Coordinate-free determinant formula for `ba + 𝒜`:
`\Det(ba + 𝒜) = (ba · ba + 𝒜 · 𝒜)² - (2 (ba ∧ 𝒜))²`. -/
theorem mvDet_vecBivecPart (hpq : p + q = 3) (A : CliffordAlgebra (realCliffordForm p q)) :
    mvDet (vecBivecPart hpq A) =
      (algebraMap ℝ _ (dotScalar p q (vecPart hpq A) (vecPart hpq A) +
        dotScalar p q (bivecPart hpq A) (bivecPart hpq A))) ^ 2 -
        ((2 : ℝ) • wedgeBV (vecPart hpq A) (bivecPart hpq A)) ^ 2 := by
  set ba := vecPart hpq A
  set 𝒜 := bivecPart hpq A
  set u := dotScalar p q ba ba + dotScalar p q 𝒜 𝒜
  set W := (2 : ℝ) • wedgeBV ba 𝒜
  have h1 : (ba + 𝒜) * star (ba + 𝒜) = -(algebraMap ℝ _ u + W) := by
    rw [star_add, star_vecPart, star_bivecPart, ← neg_add, mul_neg,
      show (ba + 𝒜) * (ba + 𝒜) = vecBivecPart hpq A * vecBivecPart hpq A by
        rw [vecBivecPart_def],
      vecBivecPart_mul_self]
  have h2 : involute (ba + 𝒜) * reverse (ba + 𝒜) = -(algebraMap ℝ _ u) + W := by
    rw [map_add, map_add, involute_vecPart, involute_bivecPart, reverse_vecPart,
      reverse_bivecPart, ← sub_eq_add_neg]
    calc (-ba + 𝒜) * (ba - 𝒜)
        = -(ba * ba + 𝒜 * 𝒜) + (ba * 𝒜 + 𝒜 * ba) := by noncomm_ring
      _ = -(algebraMap ℝ _ u) + W := by
            dsimp only [ba, 𝒜, u, W]
            rw [vecPart_mul_self_eq_dotScalar, bivecPart_mul_self_eq_dotScalar, ← map_add,
              wedgeBV_def, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul]
  have hcomm : Commute (algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) u) W :=
    Algebra.commutes u W
  rw [mvDet_def, vecBivecPart_def, mul_assoc]
  change (ba + 𝒜) * star (ba + 𝒜) * (involute (ba + 𝒜) * reverse (ba + 𝒜)) = _
  rw [h1, h2]
  calc (-(algebraMap ℝ _ u + W)) * (-(algebraMap ℝ _ u) + W)
      = (algebraMap ℝ _ u + W) * (algebraMap ℝ _ u - W) := by noncomm_ring
    _ = algebraMap ℝ _ u ^ 2 - W ^ 2 := by
          rw [sq, sq]
          calc (algebraMap ℝ _ u + W) * (algebraMap ℝ _ u - W)
              = algebraMap ℝ _ u * algebraMap ℝ _ u - algebraMap ℝ _ u * W +
                  W * algebraMap ℝ _ u - W * W := by noncomm_ring
            _ = algebraMap ℝ _ u * algebraMap ℝ _ u - W * W := by rw [hcomm.eq]; abel

end AlgebraicIdentities

section ScalarAndBanachFunctions

/-- Piecewise trigonometric/hyperbolic cosine helper `\mathrm{co}(c)` (Section 5). -/
noncomputable def co (c : ℝ) : ℝ :=
  if 0 < c then Real.cos (Real.sqrt c) else if c < 0 then Real.cosh (Real.sqrt (-c)) else 1

/-- Piecewise trigonometric/hyperbolic sinc helper `\mathrm{si}(c)` (Section 5). -/
noncomputable def si (c : ℝ) : ℝ :=
  if 0 < c then Real.sin (Real.sqrt c) / Real.sqrt c
  else if c < 0 then Real.sinh (Real.sqrt (-c)) / Real.sqrt (-c)
  else 1

theorem co_def (c : ℝ) :
    co c = if 0 < c then Real.cos (Real.sqrt c)
      else if c < 0 then Real.cosh (Real.sqrt (-c)) else 1 := (rfl)

theorem si_def (c : ℝ) :
    si c = if 0 < c then Real.sin (Real.sqrt c) / Real.sqrt c
      else if c < 0 then Real.sinh (Real.sqrt (-c)) / Real.sqrt (-c) else 1 := (rfl)

@[simp] theorem co_zero : co 0 = 1 := by simp [co_def]
@[simp] theorem si_zero : si 0 = 1 := by simp [si_def]

theorem co_of_pos {c : ℝ} (hc : 0 < c) : co c = Real.cos (Real.sqrt c) := by
  simp [co_def, hc]

theorem co_of_neg {c : ℝ} (hc : c < 0) : co c = Real.cosh (Real.sqrt (-c)) := by
  simp [co_def, hc.not_gt, hc]

theorem si_of_pos {c : ℝ} (hc : 0 < c) : si c = Real.sin (Real.sqrt c) / Real.sqrt c := by
  simp [si_def, hc]

theorem si_of_neg {c : ℝ} (hc : c < 0) :
    si c = Real.sinh (Real.sqrt (-c)) / Real.sqrt (-c) := by
  simp [si_def, hc.not_gt, hc]

@[simp]
theorem co_sq (a : ℝ) : co (a ^ 2) = Real.cos a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hpos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    rw [co_of_pos hpos, Real.sqrt_sq_eq_abs, Real.cos_abs]

@[simp]
theorem si_sq (a : ℝ) : si (a ^ 2) = Real.sinc a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hpos : 0 < a ^ 2 := sq_pos_of_ne_zero ha
    rw [si_of_pos hpos, Real.sqrt_sq_eq_abs, Real.sinc_of_ne_zero ha]
    rcases le_or_gt 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, div_neg, ← neg_div, Real.sin_neg, neg_neg]

@[simp]
theorem co_neg_sq (a : ℝ) : co (-(a ^ 2)) = Real.cosh a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hneg : -(a ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero ha)
    rw [co_of_neg hneg, neg_neg, Real.sqrt_sq_eq_abs, Real.cosh_abs]

theorem si_neg_sq (a : ℝ) : si (-(a ^ 2)) = if a = 0 then 1 else Real.sinh a / a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hneg : -(a ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero ha)
    rw [si_of_neg hneg, neg_neg, Real.sqrt_sq_eq_abs, ite_eq_right ha]
    rcases le_or_gt 0 a with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, div_neg, ← neg_div, Real.sinh_neg, neg_neg]

theorem hasSum_co (c : ℝ) :
    HasSum (fun n : ℕ ↦ (-c) ^ n / ((2 * n).factorial : ℝ)) (co c) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [co_of_neg hc]
    have hsq : Real.sqrt (-c) ^ 2 = -c := Real.sq_sqrt (neg_pos.mpr hc).le
    simpa [pow_mul, hsq] using Real.hasSum_cosh (Real.sqrt (-c))
  · have h0 : ∀ b : ℕ, b ≠ 0 → (-0 : ℝ) ^ b / ((2 * b).factorial : ℝ) = 0 :=
      fun b hb ↦ by simp [zero_pow hb]
    simpa [co_zero] using hasSum_single (0 : ℕ) h0
  · rw [co_of_pos hc]
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    convert Real.hasSum_cos (Real.sqrt c) using 1
    ext n
    rw [pow_mul, hsq, ← mul_pow, neg_one_mul]

theorem hasSum_si (c : ℝ) :
    HasSum (fun n : ℕ ↦ (-c) ^ n / ((2 * n + 1).factorial : ℝ)) (si c) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [si_of_neg hc]
    have hr : Real.sqrt (-c) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hc)).ne'
    have hsq : Real.sqrt (-c) ^ 2 = -c := Real.sq_sqrt (neg_pos.mpr hc).le
    have h := (Real.hasSum_sinh (Real.sqrt (-c))).div_const (Real.sqrt (-c))
    convert h using 1
    ext n
    rw [pow_add, pow_one, pow_mul, hsq, div_div, mul_comm ((2 * n + 1).factorial : ℝ),
      ← div_div, mul_div_cancel_right₀ _ hr]
  · have h0 : ∀ b : ℕ, b ≠ 0 → (-0 : ℝ) ^ b / ((2 * b + 1).factorial : ℝ) = 0 :=
      fun b hb ↦ by simp [zero_pow hb]
    simpa [si_zero] using hasSum_single (0 : ℕ) h0
  · rw [si_of_pos hc]
    have hr : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have h := (Real.hasSum_sin (Real.sqrt c)).div_const (Real.sqrt c)
    convert h using 1
    ext n
    rw [pow_add, pow_one, pow_mul, hsq, show (-c : ℝ) = -1 * c by ring, mul_pow]
    field_simp

/-- Hyperbolic cosine on a topological/normed algebra over `ℝ`: `(exp A + exp (-A)) / 2`. -/
noncomputable def clCosh {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] (A : 𝔸) : 𝔸 :=
  (1 / 2 : ℝ) • (NormedSpace.exp A + NormedSpace.exp (-A))

/-- Hyperbolic sine on a topological/normed algebra over `ℝ`: `(exp A - exp (-A)) / 2`. -/
noncomputable def clSinh {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] (A : 𝔸) : 𝔸 :=
  (1 / 2 : ℝ) • (NormedSpace.exp A - NormedSpace.exp (-A))

/-- Cosine series on a real normed algebra: `∑' n, ((-1)^n / (2n)!) • A^(2n)`. -/
noncomputable def clCos {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (A : 𝔸) : 𝔸 :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • A ^ (2 * n)

/-- Sine series on a real normed algebra: `∑' n, ((-1)^n / (2n+1)!) • A^(2n+1)`. -/
noncomputable def clSin {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (A : 𝔸) : 𝔸 :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • A ^ (2 * n + 1)

/-- Series `cos(√A)` defined without extracting a square root: `∑' n, ((-1)^n / (2n)!) • A^n`. -/
noncomputable def clCosSqrt {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (A : 𝔸) : 𝔸 :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • A ^ n

/-- Series `(√A)⁻¹ sin(√A)` defined without extracting or inverting `√A`:
`∑' n, ((-1)^n / (2n+1)!) • A^n`. -/
noncomputable def clSincSq {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (A : 𝔸) : 𝔸 :=
  ∑' n : ℕ, ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • A ^ n

theorem clCosh_def {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] (A : 𝔸) :
    clCosh A = (1 / 2 : ℝ) • (NormedSpace.exp A + NormedSpace.exp (-A)) := (rfl)

theorem clSinh_def {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] (A : 𝔸) :
    clSinh A = (1 / 2 : ℝ) • (NormedSpace.exp A - NormedSpace.exp (-A)) := (rfl)

theorem clCos_def {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (A : 𝔸) :
    clCos A = ∑' n : ℕ, ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • A ^ (2 * n) := (rfl)

theorem clSin_def {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (A : 𝔸) :
    clSin A = ∑' n : ℕ, ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • A ^ (2 * n + 1) := (rfl)

theorem clCosSqrt_def {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (A : 𝔸) :
    clCosSqrt A = ∑' n : ℕ, ((-1 : ℝ) ^ n / ((2 * n).factorial : ℝ)) • A ^ n := (rfl)

theorem clSincSq_def {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (A : 𝔸) :
    clSincSq A = ∑' n : ℕ, ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • A ^ n := (rfl)

@[simp]
theorem clCosh_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] :
    clCosh (0 : 𝔸) = 1 := by
  rw [clCosh_def, neg_zero, NormedSpace.exp_zero, ← two_smul ℝ (1 : 𝔸), smul_smul]
  norm_num

@[simp]
theorem clSinh_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsTopologicalRing 𝔸] :
    clSinh (0 : 𝔸) = 0 := by
  rw [clSinh_def, neg_zero, NormedSpace.exp_zero, sub_self, smul_zero]

@[simp]
theorem clCos_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] :
    clCos (0 : 𝔸) = 1 := by
  rw [clCos_def, tsum_eq_single 0]
  · simp
  · intro n hn
    have h0 : 2 * n ≠ 0 := by omega
    rw [zero_pow h0, smul_zero]

@[simp]
theorem clSin_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] :
    clSin (0 : 𝔸) = 0 := by
  rw [clSin_def, tsum_eq_single 0 (fun n _ ↦ by rw [zero_pow (Nat.succ_ne_zero _), smul_zero])]
  rw [zero_pow (Nat.succ_ne_zero _), smul_zero]

@[simp]
theorem clCosSqrt_sq {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [TopologicalSpace 𝔸] (A : 𝔸) :
    clCosSqrt (A ^ 2) = clCos A := by
  rw [clCosSqrt_def, clCos_def]
  simp_rw [← pow_mul]

@[simp]
theorem mul_clSincSq_sq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    A * clSincSq (A ^ 2) = clSin A := by
  have hs : Summable (fun n : ℕ ↦
      ((-1 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ)) • (A ^ 2) ^ n) := by
    let C : ℝ := max ‖(1 : 𝔸)‖ 1
    have hC1 : 1 ≤ C := le_max_right _ _
    have hC0 : 0 ≤ C := zero_le_one.trans hC1
    refine Summable.of_norm_bounded
      (g := fun n ↦ C * ((‖A‖ ^ 2) ^ n / ((2 * n + 1).factorial : ℝ))) ?_ (fun n ↦ ?_)
    · have hcosh := ((Real.hasSum_cosh ‖A‖).summable).mul_left C
      refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hcosh
      rw [← pow_mul]
      gcongr
      omega
    · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        Nat.abs_cast, one_div_mul_eq_div, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      cases n with
      | zero => simp [C]
      | succ m =>
          have hsq : ‖A ^ 2‖ ≤ ‖A‖ ^ 2 := norm_pow_le' A (by omega)
          calc ‖(A ^ 2) ^ (m + 1)‖
              ≤ ‖A ^ 2‖ ^ (m + 1) := norm_pow_le' _ m.succ_pos
            _ ≤ (‖A‖ ^ 2) ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) hsq _
            _ = 1 * (‖A‖ ^ 2) ^ (m + 1) := (one_mul _).symm
            _ ≤ C * (‖A‖ ^ 2) ^ (m + 1) := mul_le_mul_of_nonneg_right hC1 (by positivity)
  rw [clSincSq_def, clSin_def, ← hs.tsum_mul_left A]
  congr 1
  ext n
  rw [mul_smul_comm, ← pow_mul, ← pow_succ']

/-- Auxiliary recursive step for nested Horner evaluation of the exponential series:
`hornerAux A k m = ∑ j ∈ range (m + 1), (k! / (k + j)!) • A^j`. -/
noncomputable def hornerAux {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (A : 𝔸) : ℕ → ℕ → 𝔸
  | _, 0 => 1
  | k, m + 1 => 1 + (((k + 1 : ℝ)⁻¹) • A) * hornerAux A (k + 1) m

/-- Nested Horner approximation `hornerExp A n = 1 + A/1 * (1 + A/2 * (... (1 + A/n)))`
(Eq. `expHorner`). -/
noncomputable def hornerExp {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (A : 𝔸) (n : ℕ) : 𝔸 :=
  hornerAux A 0 n

theorem hornerExp_def {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (A : 𝔸) (n : ℕ) :
    hornerExp A n = hornerAux A 0 n := (rfl)

@[simp]
theorem hornerExp_zero {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (A : 𝔸) :
    hornerExp A 0 = 1 := (rfl)

private theorem hornerAux_eq_sum {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (A : 𝔸) :
    ∀ (m k : ℕ), hornerAux A k m =
      ∑ j ∈ Finset.range (m + 1), (((k.factorial : ℝ) / ((k + j).factorial : ℝ)) • A ^ j)
  | 0, k => by
      simp [hornerAux, div_self (by positivity : (k.factorial : ℝ) ≠ 0)]
  | m + 1, k => by
      rw [hornerAux, hornerAux_eq_sum A m (k + 1), Finset.mul_sum,
        Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.add_zero, div_self (by positivity : (k.factorial : ℝ) ≠ 0),
        one_smul, pow_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ',
        show j + (k + 1) = k + (j + 1) by omega, Nat.factorial_succ k]
      congr 1
      push_cast
      field_simp

/-- Closed form of the `n`-step nested Horner sum as the `(n + 1)`-st Taylor partial sum. -/
theorem hornerExp_eq_sum {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] (A : 𝔸) (n : ℕ) :
    hornerExp A n = ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹) • A ^ j := by
  rw [hornerExp_def, hornerAux_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Nat.factorial_zero, one_div]

/-- Convergence of the nested Horner iteration to `NormedSpace.exp A`. -/
theorem tendsto_hornerExp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (A : 𝔸) :
    Filter.Tendsto (hornerExp A) Filter.atTop (𝓝 (NormedSpace.exp A)) := by
  have hs : HasSum (fun j : ℕ ↦ ((j.factorial : ℝ)⁻¹) • A ^ j) (NormedSpace.exp A) := by
    let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    exact NormedSpace.exp_series_hasSum_exp' A
  convert hs.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1) using 1
  ext n
  exact hornerExp_eq_sum A n

end ScalarAndBanachFunctions

end Papers.arxiv_2108_01371
