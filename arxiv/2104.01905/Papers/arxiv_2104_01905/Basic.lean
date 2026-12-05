module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolfas Dargys, Arturas Acus, "Exponentials
   of general multivector (MV) in 3D Clifford algebras", arXiv:2104.01905,
   https://arxiv.org/abs/2104.01905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.ScalarTrace.Basic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Normed

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Foundations for 3D Real Clifford Algebras and Multivector Exponentials

This module establishes the canonical inverse-degree lexicographic basis, coordinate projections,
involutions, multivector adjugate and determinant, scalar-part comparison with
`CliffordAlgebra.scalarTrace`, and ODE characterization of `NormedSpace.exp` on the 3D real
Clifford algebras `CliffordAlgebra (TauCeti.realCliffordForm p q)` (`p + q = 3`).

## Main declarations

- `Papers.arxiv_2104_01905.e₁`, `e₂`, `e₃`, `e₁₂`, `e₁₃`, `e₂₃`, `pseudoscalarI`: canonical basis
  elements of `CliffordAlgebra (TauCeti.realCliffordForm p q)` (`p + q = 3`), with
  `basisVec_anticommute`, `basisVec_sq`, `basisVec_mul_swap`, `e₁_mul_e₂`, `e₂_mul_e₁`,
  `e₁_mul_e₃`, `e₃_mul_e₁`, `e₂_mul_e₃`, and `e₃_mul_e₂`.
- `Papers.arxiv_2104_01905.mkMV` and `coeff₀`..`coeff₁₂₃`: coordinate constructor and projections,
  with `coeff₀_eq_scalarTrace` and extensionality `ext_mv`.
- `Papers.arxiv_2104_01905.gradeInvolution`, `reversion`, `cliffordConjugate`, `mvAdj`, `mvDet`:
  involutions, adjugate, and determinant in 3D Clifford algebras.
- `Papers.arxiv_2104_01905.eq_exp_of_hasDerivAt`, `hasDerivAt_exp_smul_clifford`,
  `map_exp_algHom`: ODE uniqueness, differentiation, and morphism compatibility for `exp`.
- `Papers.arxiv_2104_01905.sinhc`, `hasDerivAt_id_mul_sinc`, `hasDerivAt_cos_mul`,
  `hasDerivAt_id_mul_sinhc`, `hasDerivAt_cosh_mul`: calculus helpers for `Real.sinc` and `sinhc`.

## Source correspondence

Formalizes Section 2 (`sec:notations`, Eqs. `\ref{anticom}`–`\ref{mvB}`), the defining ODE
property Eq. `\ref{definingProperty}` of Section 3, and Eqs. `\ref{invDef}`–`\ref{det3}` of
Section 7 in `expdim3D.tex` (`arXiv:2104.01905`). Source discrepancies and repairs across the
package are catalogued in `Papers/arxiv_2104_01905/README.md` (`## Formalization Notes`).
-/

public section

open CliffordAlgebra TauCeti

namespace Papers.arxiv_2104_01905

/-! ### 1. Basis Elements and Coordinate Representation in 3D Clifford Algebras -/

/-- Canonical basis vector `e_i` (`i ∈ {0, 1, 2}`) in `CliffordAlgebra (realCliffordForm p q)`
when `p + q = 3`. -/
noncomputable def basisVec (p q : ℕ) (hpq : p + q = 3) (i : Fin 3) :
    CliffordAlgebra (realCliffordForm p q) :=
  ι (realCliffordForm p q) (Pi.single (i.cast hpq.symm) 1)

theorem basisVec_def (p q : ℕ) (hpq : p + q = 3) (i : Fin 3) :
    basisVec p q hpq i = ι (realCliffordForm p q) (Pi.single (i.cast hpq.symm) 1) := by
  unfold basisVec; rfl

/-- Basis vector `e₁` in `CliffordAlgebra (realCliffordForm p q)` (`p + q = 3`). -/
noncomputable def e₁ (p q : ℕ) (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  basisVec p q hpq 0

theorem e₁_def (p q : ℕ) (hpq : p + q = 3) : e₁ p q hpq = basisVec p q hpq 0 := by
  unfold e₁; rfl

/-- Basis vector `e₂` in `CliffordAlgebra (realCliffordForm p q)` (`p + q = 3`). -/
noncomputable def e₂ (p q : ℕ) (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  basisVec p q hpq 1

theorem e₂_def (p q : ℕ) (hpq : p + q = 3) : e₂ p q hpq = basisVec p q hpq 1 := by
  unfold e₂; rfl

/-- Basis vector `e₃` in `CliffordAlgebra (realCliffordForm p q)` (`p + q = 3`). -/
noncomputable def e₃ (p q : ℕ) (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  basisVec p q hpq 2

theorem e₃_def (p q : ℕ) (hpq : p + q = 3) : e₃ p q hpq = basisVec p q hpq 2 := by
  unfold e₃; rfl

/-- Basis bivector `e₁₂ = e₁ * e₂`. -/
noncomputable def e₁₂ (p q : ℕ) (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  e₁ p q hpq * e₂ p q hpq

theorem e₁₂_def (p q : ℕ) (hpq : p + q = 3) : e₁₂ p q hpq = e₁ p q hpq * e₂ p q hpq := by
  unfold e₁₂; rfl

/-- Basis bivector `e₁₃ = e₁ * e₃`. -/
noncomputable def e₁₃ (p q : ℕ) (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  e₁ p q hpq * e₃ p q hpq

theorem e₁₃_def (p q : ℕ) (hpq : p + q = 3) : e₁₃ p q hpq = e₁ p q hpq * e₃ p q hpq := by
  unfold e₁₃; rfl

/-- Basis bivector `e₂₃ = e₂ * e₃`. -/
noncomputable def e₂₃ (p q : ℕ) (hpq : p + q = 3) : CliffordAlgebra (realCliffordForm p q) :=
  e₂ p q hpq * e₃ p q hpq

theorem e₂₃_def (p q : ℕ) (hpq : p + q = 3) : e₂₃ p q hpq = e₂ p q hpq * e₃ p q hpq := by
  unfold e₂₃; rfl

/-- Pseudoscalar `I = e₁₂₃ = e₁ * e₂ * e₃`. -/
noncomputable def pseudoscalarI (p q : ℕ) (hpq : p + q = 3) :
    CliffordAlgebra (realCliffordForm p q) :=
  e₁ p q hpq * e₂ p q hpq * e₃ p q hpq

theorem pseudoscalarI_def (p q : ℕ) (hpq : p + q = 3) :
    pseudoscalarI p q hpq = e₁ p q hpq * e₂ p q hpq * e₃ p q hpq := by
  unfold pseudoscalarI; rfl

/-- Construct a general multivector in `CliffordAlgebra (realCliffordForm p q)` (`p + q = 3`) from
its 8 real coordinates in the inverse degree lexicographic basis
`{1, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, I}`. -/
noncomputable def mkMV (p q : ℕ) (hpq : p + q = 3)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) : CliffordAlgebra (realCliffordForm p q) :=
  algebraMap ℝ _ a₀ + a₁ • e₁ p q hpq + a₂ • e₂ p q hpq + a₃ • e₃ p q hpq +
    a₁₂ • e₁₂ p q hpq + a₁₃ • e₁₃ p q hpq + a₂₃ • e₂₃ p q hpq + a₁₂₃ • pseudoscalarI p q hpq

theorem mkMV_def (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ =
      algebraMap ℝ _ a₀ + a₁ • e₁ p q hpq + a₂ • e₂ p q hpq + a₃ • e₃ p q hpq +
        a₁₂ • e₁₂ p q hpq + a₁₃ • e₁₃ p q hpq + a₂₃ • e₂₃ p q hpq +
        a₁₂₃ • pseudoscalarI p q hpq := by
  unfold mkMV; rfl

/-- Canonical `Module.Basis` of `CliffordAlgebra (realCliffordForm p q)` indexed by subsets of
`Fin (p + q)`. -/
noncomputable def cliffordBasis (p q : ℕ) :
    Module.Basis (Finset (Fin (p + q))) ℝ (CliffordAlgebra (realCliffordForm p q)) :=
  CliffordAlgebra.basis (realCliffordForm p q) (Pi.basisFun ℝ (Fin (p + q)))

private noncomputable def idx0 (p q : ℕ) (hpq : p + q = 3) : Fin (p + q) :=
  (0 : Fin 3).cast hpq.symm

private noncomputable def idx1 (p q : ℕ) (hpq : p + q = 3) : Fin (p + q) :=
  (1 : Fin 3).cast hpq.symm

private noncomputable def idx2 (p q : ℕ) (hpq : p + q = 3) : Fin (p + q) :=
  (2 : Fin 3).cast hpq.symm

private lemma idx0_lt_idx1 (p q : ℕ) (hpq : p + q = 3) : idx0 p q hpq < idx1 p q hpq := by
  simp [idx0, idx1, Fin.lt_def]

private lemma idx0_lt_idx2 (p q : ℕ) (hpq : p + q = 3) : idx0 p q hpq < idx2 p q hpq := by
  simp [idx0, idx2, Fin.lt_def]

private lemma idx1_lt_idx2 (p q : ℕ) (hpq : p + q = 3) : idx1 p q hpq < idx2 p q hpq := by
  simp [idx1, idx2, Fin.lt_def]

/-- Scalar (`grade-0`) coordinate projection. -/
noncomputable def coeff₀ (p q : ℕ) (x : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (cliffordBasis p q).repr x ∅

/-- `e₁` coordinate projection. -/
noncomputable def coeff₁ (p q : ℕ) (hpq : p + q = 3)
    (x : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (cliffordBasis p q).repr x {idx0 p q hpq}

/-- `e₂` coordinate projection. -/
noncomputable def coeff₂ (p q : ℕ) (hpq : p + q = 3)
    (x : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (cliffordBasis p q).repr x {idx1 p q hpq}

/-- `e₃` coordinate projection. -/
noncomputable def coeff₃ (p q : ℕ) (hpq : p + q = 3)
    (x : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (cliffordBasis p q).repr x {idx2 p q hpq}

/-- `e₁₂` coordinate projection. -/
noncomputable def coeff₁₂ (p q : ℕ) (hpq : p + q = 3)
    (x : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (cliffordBasis p q).repr x {idx0 p q hpq, idx1 p q hpq}

/-- `e₁₃` coordinate projection. -/
noncomputable def coeff₁₃ (p q : ℕ) (hpq : p + q = 3)
    (x : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (cliffordBasis p q).repr x {idx0 p q hpq, idx2 p q hpq}

/-- `e₂₃` coordinate projection. -/
noncomputable def coeff₂₃ (p q : ℕ) (hpq : p + q = 3)
    (x : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (cliffordBasis p q).repr x {idx1 p q hpq, idx2 p q hpq}

/-- Pseudoscalar `I = e₁₂₃` coordinate projection. -/
noncomputable def coeff₁₂₃ (p q : ℕ) (hpq : p + q = 3)
    (x : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  (cliffordBasis p q).repr x {idx0 p q hpq, idx1 p q hpq, idx2 p q hpq}

private lemma cliffordBasis_empty (p q : ℕ) : cliffordBasis p q ∅ = 1 :=
  CliffordAlgebra.basis_empty (Pi.basisFun ℝ (Fin (p + q)))

private lemma cliffordBasis_singleton (p q : ℕ) (i : Fin (p + q)) :
    cliffordBasis p q {i} = ι (realCliffordForm p q) (Pi.single i 1) := by
  simp [cliffordBasis]

private lemma cliffordBasis_pair (p q : ℕ) {i j : Fin (p + q)} (hij : i < j) :
    cliffordBasis p q {i, j} =
      ι (realCliffordForm p q) (Pi.single i 1) * ι (realCliffordForm p q) (Pi.single j 1) := by
  apply (equivExterior (realCliffordForm p q)).injective
  rw [cliffordBasis, CliffordAlgebra.equivExterior_basis]
  have hpw : ([Pi.single i 1, Pi.single j 1] : List (Fin (p + q) → ℝ)).Pairwise
      (realCliffordForm p q).IsOrtho :=
    List.pairwise_pair.mpr (isOrtho_realCliffordForm_single hij.ne 1 1)
  have hprod :=
    CliffordAlgebra.equivExterior_prod_map_ι_of_pairwise_isOrtho (realCliffordForm p q) hpw
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
  rw [hprod]
  simpa [Pi.basisFun_apply] using
    TauCeti.ExteriorAlgebra.basis_pair (Pi.basisFun ℝ (Fin (p + q))) hij

private lemma cliffordBasis_triple (p q : ℕ) (hpq : p + q = 3) :
    cliffordBasis p q {idx0 p q hpq, idx1 p q hpq, idx2 p q hpq} = pseudoscalarI p q hpq := by
  have h01 := idx0_lt_idx1 p q hpq
  have h02 := idx0_lt_idx2 p q hpq
  have h12 := idx1_lt_idx2 p q hpq
  apply (equivExterior (realCliffordForm p q)).injective
  rw [cliffordBasis, CliffordAlgebra.equivExterior_basis]
  let s : Finset (Fin (p + q)) := {idx0 p q hpq, idx1 p q hpq, idx2 p q hpq}
  have herase : s.erase (idx0 p q hpq) = {idx1 p q hpq, idx2 p q hpq} := by
    ext x; simp only [s, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx0, rfl | rfl | rfl⟩
      · exact False.elim (hx0 rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h01.ne.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨h02.ne.symm, Or.inr (Or.inr rfl)⟩
  have hfilt : s.filter (fun j => j < idx0 p q hpq) = ∅ := by
    ext x
    simp only [s, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | rfl | rfl) <;> [exact lt_irrefl _; exact not_lt_of_gt h01; exact not_lt_of_gt h02]
  have hsign : TauCeti.ExteriorAlgebra.basisEraseSign (idx0 p q hpq) s = 1 := by
    rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hfilt]; simp
  have hmul := TauCeti.ExteriorAlgebra.basis_singleton_mul_basis_erase
    (Pi.basisFun ℝ (Fin (p + q))) (idx0 p q hpq) s (by simp [s])
  rw [herase, hsign, one_smul, TauCeti.ExteriorAlgebra.basis_singleton,
    TauCeti.ExteriorAlgebra.basis_pair _ h12, Pi.basisFun_apply, Pi.basisFun_apply,
    Pi.basisFun_apply] at hmul
  rw [← hmul]
  have hpw : ([Pi.single (idx0 p q hpq) 1, Pi.single (idx1 p q hpq) 1,
      Pi.single (idx2 p q hpq) 1] : List (Fin (p + q) → ℝ)).Pairwise
      (realCliffordForm p q).IsOrtho := by
    refine List.Pairwise.cons ?_
      (List.pairwise_pair.mpr (isOrtho_realCliffordForm_single h12.ne 1 1))
    intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact isOrtho_realCliffordForm_single h01.ne 1 1
    · exact isOrtho_realCliffordForm_single h02.ne 1 1
  have hprod :=
    CliffordAlgebra.equivExterior_prod_map_ι_of_pairwise_isOrtho (realCliffordForm p q) hpw
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
    at hprod
  rw [pseudoscalarI, e₁, e₂, e₃, basisVec, basisVec, basisVec, ← mul_assoc]
  exact hprod.symm

private lemma mkMV_eq_basis_sum (p q : ℕ) (hpq : p + q = 3)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ =
      a₀ • cliffordBasis p q ∅ +
      a₁ • cliffordBasis p q {idx0 p q hpq} +
      a₂ • cliffordBasis p q {idx1 p q hpq} +
      a₃ • cliffordBasis p q {idx2 p q hpq} +
      a₁₂ • cliffordBasis p q {idx0 p q hpq, idx1 p q hpq} +
      a₁₃ • cliffordBasis p q {idx0 p q hpq, idx2 p q hpq} +
      a₂₃ • cliffordBasis p q {idx1 p q hpq, idx2 p q hpq} +
      a₁₂₃ • cliffordBasis p q {idx0 p q hpq, idx1 p q hpq, idx2 p q hpq} := by
  rw [mkMV_def, cliffordBasis_empty, Algebra.algebraMap_eq_smul_one,
    cliffordBasis_singleton, cliffordBasis_singleton, cliffordBasis_singleton,
    cliffordBasis_pair p q (idx0_lt_idx1 p q hpq),
    cliffordBasis_pair p q (idx0_lt_idx2 p q hpq),
    cliffordBasis_pair p q (idx1_lt_idx2 p q hpq),
    cliffordBasis_triple p q hpq]
  rfl

private lemma repr_mkMV_apply (p q : ℕ) (hpq : p + q = 3)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) (s : Finset (Fin (p + q))) :
    (cliffordBasis p q).repr (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) s =
      (if s = ∅ then a₀ else 0) +
      (if s = {idx0 p q hpq} then a₁ else 0) +
      (if s = {idx1 p q hpq} then a₂ else 0) +
      (if s = {idx2 p q hpq} then a₃ else 0) +
      (if s = {idx0 p q hpq, idx1 p q hpq} then a₁₂ else 0) +
      (if s = {idx0 p q hpq, idx2 p q hpq} then a₁₃ else 0) +
      (if s = {idx1 p q hpq, idx2 p q hpq} then a₂₃ else 0) +
      (if s = {idx0 p q hpq, idx1 p q hpq, idx2 p q hpq} then a₁₂₃ else 0) := by
  rw [mkMV_eq_basis_sum]
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    @eq_comm _ s]

private noncomputable def castFinset (p q : ℕ) (hpq : p + q = 3)
    (s : Finset (Fin 3)) : Finset (Fin (p + q)) :=
  s.map (Fin.castOrderIso hpq.symm).toEquiv.toEmbedding

private lemma castFinset_eq_iff (p q : ℕ) (hpq : p + q = 3) (s t : Finset (Fin 3)) :
    castFinset p q hpq s = castFinset p q hpq t ↔ s = t :=
  (Finset.map_injective (Fin.castOrderIso hpq.symm).toEquiv.toEmbedding).eq_iff

private lemma repr_mkMV_castFinset (p q : ℕ) (hpq : p + q = 3)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) (s : Finset (Fin 3)) :
    (cliffordBasis p q).repr (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃)
        (castFinset p q hpq s) =
      (if s = ∅ then a₀ else 0) + (if s = {0} then a₁ else 0) +
      (if s = {1} then a₂ else 0) + (if s = {2} then a₃ else 0) +
      (if s = {0, 1} then a₁₂ else 0) + (if s = {0, 2} then a₁₃ else 0) +
      (if s = {1, 2} then a₂₃ else 0) + (if s = {0, 1, 2} then a₁₂₃ else 0) := by
  have h0 : (∅ : Finset (Fin (p + q))) = castFinset p q hpq ∅ := rfl
  have h1 : ({idx0 p q hpq} : Finset (Fin (p + q))) = castFinset p q hpq {0} := by
    simp [castFinset, idx0]
  have h2 : ({idx1 p q hpq} : Finset (Fin (p + q))) = castFinset p q hpq {1} := by
    simp [castFinset, idx1]
  have h3 : ({idx2 p q hpq} : Finset (Fin (p + q))) = castFinset p q hpq {2} := by
    simp [castFinset, idx2]
  have h12 : ({idx0 p q hpq, idx1 p q hpq} : Finset (Fin (p + q))) =
      castFinset p q hpq {0, 1} := by simp [castFinset, idx0, idx1]
  have h13 : ({idx0 p q hpq, idx2 p q hpq} : Finset (Fin (p + q))) =
      castFinset p q hpq {0, 2} := by simp [castFinset, idx0, idx2]
  have h23 : ({idx1 p q hpq, idx2 p q hpq} : Finset (Fin (p + q))) =
      castFinset p q hpq {1, 2} := by simp [castFinset, idx1, idx2]
  have h123 : ({idx0 p q hpq, idx1 p q hpq, idx2 p q hpq} : Finset (Fin (p + q))) =
      castFinset p q hpq {0, 1, 2} := by simp [castFinset, idx0, idx1, idx2]
  rw [repr_mkMV_apply, h123, h23, h13, h12, h3, h2, h1, h0]
  simp only [castFinset_eq_iff]

@[simp]
theorem coeff₀_mkMV (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    coeff₀ p q (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) = a₀ := by
  change (cliffordBasis p q).repr _ (castFinset p q hpq ∅) = a₀
  rw [repr_mkMV_castFinset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

@[simp]
theorem coeff₁_mkMV (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    coeff₁ p q hpq (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) = a₁ := by
  have hs : ({idx0 p q hpq} : Finset (Fin (p + q))) = castFinset p q hpq {0} := by
    simp [castFinset, idx0]
  rw [coeff₁, hs, repr_mkMV_castFinset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

@[simp]
theorem coeff₂_mkMV (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    coeff₂ p q hpq (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) = a₂ := by
  have hs : ({idx1 p q hpq} : Finset (Fin (p + q))) = castFinset p q hpq {1} := by
    simp [castFinset, idx1]
  rw [coeff₂, hs, repr_mkMV_castFinset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

@[simp]
theorem coeff₃_mkMV (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    coeff₃ p q hpq (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) = a₃ := by
  have hs : ({idx2 p q hpq} : Finset (Fin (p + q))) = castFinset p q hpq {2} := by
    simp [castFinset, idx2]
  rw [coeff₃, hs, repr_mkMV_castFinset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

@[simp]
theorem coeff₁₂_mkMV (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    coeff₁₂ p q hpq (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) = a₁₂ := by
  have hs : ({idx0 p q hpq, idx1 p q hpq} : Finset (Fin (p + q))) =
      castFinset p q hpq {0, 1} := by simp [castFinset, idx0, idx1]
  rw [coeff₁₂, hs, repr_mkMV_castFinset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

@[simp]
theorem coeff₁₃_mkMV (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    coeff₁₃ p q hpq (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) = a₁₃ := by
  have hs : ({idx0 p q hpq, idx2 p q hpq} : Finset (Fin (p + q))) =
      castFinset p q hpq {0, 2} := by simp [castFinset, idx0, idx2]
  rw [coeff₁₃, hs, repr_mkMV_castFinset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

@[simp]
theorem coeff₂₃_mkMV (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    coeff₂₃ p q hpq (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) = a₂₃ := by
  have hs : ({idx1 p q hpq, idx2 p q hpq} : Finset (Fin (p + q))) =
      castFinset p q hpq {1, 2} := by simp [castFinset, idx1, idx2]
  rw [coeff₂₃, hs, repr_mkMV_castFinset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

@[simp]
theorem coeff₁₂₃_mkMV (p q : ℕ) (hpq : p + q = 3) (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    coeff₁₂₃ p q hpq (mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃) = a₁₂₃ := by
  have hs : ({idx0 p q hpq, idx1 p q hpq, idx2 p q hpq} : Finset (Fin (p + q))) =
      castFinset p q hpq {0, 1, 2} := by simp [castFinset, idx0, idx1, idx2]
  rw [coeff₁₂₃, hs, repr_mkMV_castFinset]; simp [Finset.ext_iff, Fin.forall_fin_succ]

/-- The scalar coordinate `coeff₀` agrees with the canonical Clifford scalar trace
`CliffordAlgebra.scalarTrace (realCliffordForm p q)`. -/
theorem coeff₀_eq_scalarTrace (p q : ℕ) (x : CliffordAlgebra (realCliffordForm p q)) :
    coeff₀ p q x = CliffordAlgebra.scalarTrace (realCliffordForm p q) x := by
  have hlin : (cliffordBasis p q).coord ∅ = CliffordAlgebra.scalarTrace (realCliffordForm p q) := by
    apply (cliffordBasis p q).ext; intro s
    rw [Module.Basis.coord_apply, Module.Basis.repr_self]
    by_cases hs : s = ∅
    · subst hs; rw [Finsupp.single_eq_same, cliffordBasis_empty, CliffordAlgebra.scalarTrace_one]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hs), CliffordAlgebra.scalarTrace_apply, cliffordBasis,
        CliffordAlgebra.equivExterior_basis]
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hrepr := TauCeti.ExteriorAlgebra.basis_singleton_mul_basis_erase
        (Pi.basisFun ℝ (Fin (p + q))) i s hi
      rw [TauCeti.ExteriorAlgebra.basis_singleton, Pi.basisFun_apply] at hrepr
      have hzero : ExteriorAlgebra.algebraMapInv
          (TauCeti.ExteriorAlgebra.basisEraseSign i s •
            (Pi.basisFun ℝ (Fin (p + q))).ExteriorAlgebra s) = 0 := by
        rw [← hrepr, map_mul, ExteriorAlgebra.algebraMapInv_ι, zero_mul]
      rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign i s) with hsign | hsign
      · simp only [hsign, one_smul] at hzero; exact hzero.symm
      · simp only [hsign, Units.neg_smul, one_smul, map_neg, neg_eq_zero] at hzero; exact hzero.symm
  exact DFunLike.congr_fun hlin x

/-- Every element of `CliffordAlgebra (realCliffordForm p q)` (`p + q = 3`) equals `mkMV` of its
8 coordinate projections. -/
theorem eq_mkMV (p q : ℕ) (hpq : p + q = 3) (x : CliffordAlgebra (realCliffordForm p q)) :
    x = mkMV p q hpq (coeff₀ p q x) (coeff₁ p q hpq x) (coeff₂ p q hpq x) (coeff₃ p q hpq x)
      (coeff₁₂ p q hpq x) (coeff₁₃ p q hpq x) (coeff₂₃ p q hpq x) (coeff₁₂₃ p q hpq x) := by
  apply (cliffordBasis p q).repr.injective; ext s
  have n01 : idx0 p q hpq ≠ idx1 p q hpq := (idx0_lt_idx1 p q hpq).ne
  have n02 : idx0 p q hpq ≠ idx2 p q hpq := (idx0_lt_idx2 p q hpq).ne
  have n12 : idx1 p q hpq ≠ idx2 p q hpq := (idx1_lt_idx2 p q hpq).ne
  have hmem : ∀ i : Fin (p + q), i = idx0 p q hpq ∨ i = idx1 p q hpq ∨ i = idx2 p q hpq := by
    rintro ⟨k, hk⟩
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  by_cases m0 : idx0 p q hpq ∈ s <;> by_cases m1 : idx1 p q hpq ∈ s <;>
      by_cases m2 : idx2 p q hpq ∈ s
  · have hs : s = {idx0 p q hpq, idx1 p q hpq, idx2 p q hpq} := by
      ext i; rcases hmem i with rfl | rfl | rfl <;> simp [m0, m1, m2]
    subst hs; exact (coeff₁₂₃_mkMV p q hpq _ _ _ _ _ _ _ _).symm
  · have hs : s = {idx0 p q hpq, idx1 p q hpq} := by
      ext i; rcases hmem i with rfl | rfl | rfl <;> simp [m0, m1, m2, n02.symm, n12.symm]
    subst hs; exact (coeff₁₂_mkMV p q hpq _ _ _ _ _ _ _ _).symm
  · have hs : s = {idx0 p q hpq, idx2 p q hpq} := by
      ext i; rcases hmem i with rfl | rfl | rfl <;> simp [m0, m1, m2, n01.symm, n12]
    subst hs; exact (coeff₁₃_mkMV p q hpq _ _ _ _ _ _ _ _).symm
  · have hs : s = {idx0 p q hpq} := by
      ext i; rcases hmem i with rfl | rfl | rfl <;> simp [m0, m1, m2, n01.symm, n02.symm]
    subst hs; exact (coeff₁_mkMV p q hpq _ _ _ _ _ _ _ _).symm
  · have hs : s = {idx1 p q hpq, idx2 p q hpq} := by
      ext i; rcases hmem i with rfl | rfl | rfl <;> simp [m0, m1, m2, n01, n02]
    subst hs; exact (coeff₂₃_mkMV p q hpq _ _ _ _ _ _ _ _).symm
  · have hs : s = {idx1 p q hpq} := by
      ext i; rcases hmem i with rfl | rfl | rfl <;> simp [m0, m1, m2, n01, n12.symm]
    subst hs; exact (coeff₂_mkMV p q hpq _ _ _ _ _ _ _ _).symm
  · have hs : s = {idx2 p q hpq} := by
      ext i; rcases hmem i with rfl | rfl | rfl <;> simp [m0, m1, m2, n02, n12]
    subst hs; exact (coeff₃_mkMV p q hpq _ _ _ _ _ _ _ _).symm
  · have hs : s = ∅ := by ext i; rcases hmem i with rfl | rfl | rfl <;> simp [m0, m1, m2]
    subst hs; exact (coeff₀_mkMV p q hpq _ _ _ _ _ _ _ _).symm

/-- Extensionality for multivectors in `CliffordAlgebra (realCliffordForm p q)` (`p + q = 3`). -/
theorem ext_mv (p q : ℕ) (hpq : p + q = 3) {x y : CliffordAlgebra (realCliffordForm p q)}
    (h₀ : coeff₀ p q x = coeff₀ p q y)
    (h₁ : coeff₁ p q hpq x = coeff₁ p q hpq y)
    (h₂ : coeff₂ p q hpq x = coeff₂ p q hpq y)
    (h₃ : coeff₃ p q hpq x = coeff₃ p q hpq y)
    (h₁₂ : coeff₁₂ p q hpq x = coeff₁₂ p q hpq y)
    (h₁₃ : coeff₁₃ p q hpq x = coeff₁₃ p q hpq y)
    (h₂₃ : coeff₂₃ p q hpq x = coeff₂₃ p q hpq y)
    (h₁₂₃ : coeff₁₂₃ p q hpq x = coeff₁₂₃ p q hpq y) : x = y := by
  rw [eq_mkMV p q hpq x, eq_mkMV p q hpq y, h₀, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃, h₁₂₃]

@[simp]
theorem mkMV_zero (p q : ℕ) (hpq : p + q = 3) :
    mkMV p q hpq 0 0 0 0 0 0 0 0 = 0 := by
  simp [mkMV_def]

@[simp]
theorem mkMV_one (p q : ℕ) (hpq : p + q = 3) :
    mkMV p q hpq 1 0 0 0 0 0 0 0 = 1 := by
  simp [mkMV_def]

theorem mkMV_add (p q : ℕ) (hpq : p + q = 3)
    (a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ b₀ b₁ b₂ b₃ b₁₂ b₁₃ b₂₃ b₁₂₃ : ℝ) :
    mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ +
      mkMV p q hpq b₀ b₁ b₂ b₃ b₁₂ b₁₃ b₂₃ b₁₂₃ =
    mkMV p q hpq (a₀ + b₀) (a₁ + b₁) (a₂ + b₂) (a₃ + b₃)
      (a₁₂ + b₁₂) (a₁₃ + b₁₃) (a₂₃ + b₂₃) (a₁₂₃ + b₁₂₃) := by
  simp only [mkMV_def, map_add, add_smul]
  abel

theorem mkMV_smul (p q : ℕ) (hpq : p + q = 3)
    (c a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ) :
    c • mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ =
      mkMV p q hpq (c * a₀) (c * a₁) (c * a₂) (c * a₃)
        (c * a₁₂) (c * a₁₃) (c * a₂₃) (c * a₁₂₃) := by
  simp only [mkMV_def, smul_add, smul_smul]
  rw [map_mul, Algebra.smul_def]

/-! ### 2. Basis Generator Relations in `CliffordAlgebra (realCliffordForm p q)` -/

theorem basisVec_sq (p q : ℕ) (hpq : p + q = 3) (i : Fin 3) :
    basisVec p q hpq i * basisVec p q hpq i =
      algebraMap ℝ _ (realCliffordWeight p q (i.cast hpq.symm)) := by
  rw [basisVec, ι_sq_scalar, realCliffordForm_apply_single, one_pow, mul_one]

theorem basisVec_mul_swap (p q : ℕ) (hpq : p + q = 3) {i j : Fin 3} (hij : i ≠ j) :
    basisVec p q hpq i * basisVec p q hpq j = -(basisVec p q hpq j * basisVec p q hpq i) := by
  have hcast : i.cast hpq.symm ≠ j.cast hpq.symm := fun h => hij (Fin.cast_injective _ h)
  have hortho := isOrtho_realCliffordForm_single (p := p) (q := q) hcast 1 1
  have hsum := ι_mul_ι_add_swap (Q := realCliffordForm p q)
    (Pi.single (i.cast hpq.symm) (1 : ℝ)) (Pi.single (j.cast hpq.symm) (1 : ℝ))
  rw [hortho.polar_eq_zero, map_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Orthonormal basis anticommutation relation `e_i e_j + e_j e_i = 2 δ_{ij} e_i^2`
(`Eq. (2.1)`). -/
theorem basisVec_anticommute (p q : ℕ) (hpq : p + q = 3) (i j : Fin 3) :
    basisVec p q hpq i * basisVec p q hpq j + basisVec p q hpq j * basisVec p q hpq i =
      algebraMap ℝ _ (if i = j then 2 * realCliffordWeight p q (i.cast hpq.symm) else 0) := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, basisVec_sq, ← two_mul, map_mul, map_ofNat]
  · simp only [hij, ↓reduceIte, basisVec_mul_swap p q hpq hij, neg_add_cancel, map_zero]

theorem e₁_mul_e₂ (p q : ℕ) (hpq : p + q = 3) : e₁ p q hpq * e₂ p q hpq = e₁₂ p q hpq := by
  rw [e₁₂]

theorem e₂_mul_e₁ (p q : ℕ) (hpq : p + q = 3) : e₂ p q hpq * e₁ p q hpq = -e₁₂ p q hpq := by
  rw [e₁₂, e₁, e₂, basisVec_mul_swap p q hpq (by decide)]

theorem e₁_mul_e₃ (p q : ℕ) (hpq : p + q = 3) : e₁ p q hpq * e₃ p q hpq = e₁₃ p q hpq := by
  rw [e₁₃]

theorem e₃_mul_e₁ (p q : ℕ) (hpq : p + q = 3) : e₃ p q hpq * e₁ p q hpq = -e₁₃ p q hpq := by
  rw [e₁₃, e₁, e₃, basisVec_mul_swap p q hpq (by decide)]

theorem e₂_mul_e₃ (p q : ℕ) (hpq : p + q = 3) : e₂ p q hpq * e₃ p q hpq = e₂₃ p q hpq := by
  rw [e₂₃]

theorem e₃_mul_e₂ (p q : ℕ) (hpq : p + q = 3) : e₃ p q hpq * e₂ p q hpq = -e₂₃ p q hpq := by
  rw [e₂₃, e₂, e₃, basisVec_mul_swap p q hpq (by decide)]

/-! ### 3. Involutions, Adjugate, and Determinant in 3D Clifford Algebras -/

/-- Grade involution `Â` (`CliffordAlgebra.involute`), negating odd-grade elements. -/
noncomputable def gradeInvolution {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  CliffordAlgebra.involute x

theorem gradeInvolution_def {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    gradeInvolution x = CliffordAlgebra.involute x := by unfold gradeInvolution; rfl

/-- Reversion `Ã` (`CliffordAlgebra.reverse`), reversing products of vectors. -/
noncomputable def reversion {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  CliffordAlgebra.reverse x

theorem reversion_def {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    reversion x = CliffordAlgebra.reverse x := by unfold reversion; rfl

/-- Clifford conjugation `Ã̂` (`reverse ∘ involute`). -/
noncomputable def cliffordConjugate {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  CliffordAlgebra.reverse (CliffordAlgebra.involute x)

theorem cliffordConjugate_def {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    cliffordConjugate x = CliffordAlgebra.reverse (CliffordAlgebra.involute x) := by
  unfold cliffordConjugate; rfl

/-- Multivector adjugate `Adj(A) = Ã Â Ã̂` in 3D Clifford algebras (`Eq. (7.6)`). -/
noncomputable def mvAdj {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  reversion x * gradeInvolution x * cliffordConjugate x

theorem mvAdj_def {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    mvAdj x = reversion x * gradeInvolution x * cliffordConjugate x := by unfold mvAdj; rfl

/-- Multivector determinant `Det(A) = A Ã Â Ã̂` in 3D Clifford algebras (`Eq. (7.7)`). -/
noncomputable def mvDet {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    CliffordAlgebra (realCliffordForm p q) :=
  x * mvAdj x

theorem mvDet_def {p q : ℕ} (x : CliffordAlgebra (realCliffordForm p q)) :
    mvDet x = x * reversion x * gradeInvolution x * cliffordConjugate x := by
  simp only [mvDet, mvAdj, mul_assoc]

/-! ### 4. Exponential ODE Uniqueness, Differentiation, and Algebra Morphisms -/

/-- Derivative of `t ↦ NormedSpace.exp (t • A)` in any real Clifford algebra. -/
theorem hasDerivAt_exp_smul_clifford {p q : ℕ}
    (A : CliffordAlgebra (realCliffordForm p q)) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t := by
  have _ : NormedAlgebra ℚ (CliffordAlgebra (realCliffordForm p q)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have _ : CompleteSpace (CliffordAlgebra (realCliffordForm p q)) :=
    FiniteDimensional.completeSpace ℝ _
  exact hasDerivAt_exp_smul_const' A t

/-- Exponential of a sum of commuting multivectors in `Cl(p, q)`. -/
theorem exp_add_of_commute_clifford {p q : ℕ}
    {x y : CliffordAlgebra (realCliffordForm p q)} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
  have _ : NormedAlgebra ℚ (CliffordAlgebra (realCliffordForm p q)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have _ : CompleteSpace (CliffordAlgebra (realCliffordForm p q)) :=
    FiniteDimensional.completeSpace ℝ _
  exact NormedSpace.exp_add_of_commute hxy

/-- Right inverse `exp A * exp (-A) = 1` in `Cl(p, q)`. -/
theorem exp_mul_exp_neg_clifford {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    NormedSpace.exp A * NormedSpace.exp (-A) = 1 := by
  rw [← exp_add_of_commute_clifford (Commute.refl A).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

/-- Left inverse `exp (-A) * exp A = 1` in `Cl(p, q)`. -/
theorem exp_neg_mul_exp_clifford {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q)) :
    NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
  rw [← exp_add_of_commute_clifford (Commute.refl A).neg_left, neg_add_cancel,
    NormedSpace.exp_zero]

/-- Any `ℝ`-algebra homomorphism `φ` from `Cl(p₁, q₁)` to a finite-dimensional real normed algebra
commutes with `NormedSpace.exp`. -/
theorem map_exp_algHom {p q : ℕ} {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    [NormedAlgebra ℝ B]
    (φ : CliffordAlgebra (realCliffordForm p q) →ₐ[ℝ] B)
    (x : CliffordAlgebra (realCliffordForm p q)) :
    φ (NormedSpace.exp x) = NormedSpace.exp (φ x) := by
  have _ : NormedAlgebra ℚ (CliffordAlgebra (realCliffordForm p q)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have _ : CompleteSpace (CliffordAlgebra (realCliffordForm p q)) :=
    FiniteDimensional.completeSpace ℝ _
  exact NormedSpace.map_exp φ (LinearMap.continuous_of_finiteDimensional φ.toLinearMap) x

/-- **ODE characterization of `NormedSpace.exp` (`Eq. (3.2)`)**: if `γ : ℝ → Cl(p, q)` satisfies
`γ 0 = 1` and `HasDerivAt γ (A * γ t) t` for all `t : ℝ`, then `γ t = NormedSpace.exp (t • A)` for
all `t : ℝ`, and in particular `γ 1 = NormedSpace.exp A`. -/
theorem eq_exp_of_hasDerivAt {p q : ℕ} (A : CliffordAlgebra (realCliffordForm p q))
    (γ : ℝ → CliffordAlgebra (realCliffordForm p q))
    (h0 : γ 0 = 1)
    (hderiv : ∀ t : ℝ, HasDerivAt γ (A * γ t) t) :
    (∀ t : ℝ, γ t = NormedSpace.exp (t • A)) ∧ γ 1 = NormedSpace.exp A := by
  let g : ℝ → CliffordAlgebra (realCliffordForm p q) :=
    fun t => NormedSpace.exp ((-t) • A) * γ t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hneg : HasDerivAt (fun u : ℝ => -u) (-1 : ℝ) t := HasDerivAt.neg (hasDerivAt_id t)
    have hexp1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A))
        (A * NormedSpace.exp ((-t) • A)) (-t) :=
      hasDerivAt_exp_smul_clifford A (-t)
    have hexp : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • A))
        ((-1 : ℝ) • (A * NormedSpace.exp ((-t) • A))) t :=
      HasDerivAt.scomp t hexp1 hneg
    have hmul := hexp.mul (hderiv t)
    have hcommA : A * NormedSpace.exp (-(t • A)) = NormedSpace.exp (-(t • A)) * A := by
      simpa [neg_smul] using ((Commute.refl A).smul_right (-t)).exp_right.eq
    convert hmul using 1
    simp only [neg_smul, one_smul, neg_mul, mul_assoc, hcommA, neg_add_cancel]
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t => is_const_of_deriv_eq_zero
    (fun u => (hg_deriv u).differentiableAt)
    (fun u => (hg_deriv u).deriv) t 0
  have hg0 : g 0 = 1 := by
    simp [g, h0]
  have hall : ∀ t : ℝ, γ t = NormedSpace.exp (t • A) := by
    intro t
    have hgt : NormedSpace.exp ((-t) • A) * γ t = 1 := (hg_const t).trans hg0
    have hcomm : Commute (t • A) ((-t) • A) := (Commute.refl A).smul_left t |>.smul_right (-t)
    have hmul_exp : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
      rw [← exp_add_of_commute_clifford hcomm, neg_smul, add_neg_cancel, NormedSpace.exp_zero]
    calc
      γ t = 1 * γ t := (one_mul _).symm
      _ = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) * γ t := by rw [hmul_exp]
      _ = NormedSpace.exp (t • A) * (NormedSpace.exp ((-t) • A) * γ t) := mul_assoc _ _ _
      _ = NormedSpace.exp (t • A) * 1 := by rw [hgt]
      _ = NormedSpace.exp (t • A) := mul_one _
  refine ⟨hall, ?_⟩
  have h1 := hall (1 : ℝ)
  rwa [one_smul ℝ] at h1

/-- Componentwise `HasDerivAt` for a curve `t ↦ mkMV p q hpq (c₀ t) ... (c₁₂₃ t)`. -/
theorem hasDerivAt_mkMV (p q : ℕ) (hpq : p + q = 3)
    {c₀ c₁ c₂ c₃ c₁₂ c₁₃ c₂₃ c₁₂₃ : ℝ → ℝ}
    {c₀' c₁' c₂' c₃' c₁₂' c₁₃' c₂₃' c₁₂₃' t : ℝ}
    (h₀ : HasDerivAt c₀ c₀' t) (h₁ : HasDerivAt c₁ c₁' t)
    (h₂ : HasDerivAt c₂ c₂' t) (h₃ : HasDerivAt c₃ c₃' t)
    (h₁₂ : HasDerivAt c₁₂ c₁₂' t) (h₁₃ : HasDerivAt c₁₃ c₁₃' t)
    (h₂₃ : HasDerivAt c₂₃ c₂₃' t) (h₁₂₃ : HasDerivAt c₁₂₃ c₁₂₃' t) :
    HasDerivAt (fun u => mkMV p q hpq (c₀ u) (c₁ u) (c₂ u) (c₃ u)
        (c₁₂ u) (c₁₃ u) (c₂₃ u) (c₁₂₃ u))
      (mkMV p q hpq c₀' c₁' c₂' c₃' c₁₂' c₁₃' c₂₃' c₁₂₃') t := by
  simp only [mkMV_def, Algebra.algebraMap_eq_smul_one]
  exact (((((((h₀.smul_const (1 : CliffordAlgebra (realCliffordForm p q))).add
    (h₁.smul_const (e₁ p q hpq))).add
    (h₂.smul_const (e₂ p q hpq))).add
    (h₃.smul_const (e₃ p q hpq))).add
    (h₁₂.smul_const (e₁₂ p q hpq))).add
    (h₁₃.smul_const (e₁₃ p q hpq))).add
    (h₂₃.smul_const (e₂₃ p q hpq))).add
    (h₁₂₃.smul_const (pseudoscalarI p q hpq))

/-! ### 5. Calculus Helpers for `Real.sinc` and `sinhc` -/

theorem mul_real_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

theorem hasDerivAt_id_mul_sinc (ω t : ℝ) :
    HasDerivAt (fun u : ℝ => u * Real.sinc (u * ω)) (Real.cos (t * ω)) t := by
  by_cases hω : ω = 0
  · subst hω
    have hid : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    simpa using hid
  · have heq : (fun u : ℝ => u * Real.sinc (u * ω)) = (fun u : ℝ => Real.sin (u * ω) / ω) := by
      ext u
      have h1 : (u * ω) * Real.sinc (u * ω) = Real.sin (u * ω) := mul_real_sinc (u * ω)
      calc
        u * Real.sinc (u * ω) = ((u * ω) * Real.sinc (u * ω)) / ω := by
          rw [mul_assoc, mul_comm ω, ← mul_assoc, mul_div_cancel_right₀ _ hω]
        _ = Real.sin (u * ω) / ω := by rw [h1]
    rw [heq]
    have hmul : HasDerivAt (fun u : ℝ => u * ω) (1 * ω) t := (hasDerivAt_id t).mul_const ω
    have hsin : HasDerivAt (fun u : ℝ => Real.sin (u * ω)) (Real.cos (t * ω) * (1 * ω)) t :=
      show HasDerivAt (Real.sin ∘ fun u : ℝ => u * ω) (Real.cos (t * ω) * (1 * ω)) t from
        (Real.hasDerivAt_sin (t * ω)).comp t hmul
    convert hsin.div_const ω using 1
    field_simp [hω]

theorem hasDerivAt_cos_mul (ω t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cos (u * ω)) (-(ω ^ 2) * (t * Real.sinc (t * ω))) t := by
  have hmul : HasDerivAt (fun u : ℝ => u * ω) (1 * ω) t := (hasDerivAt_id t).mul_const ω
  have hcos : HasDerivAt (fun u : ℝ => Real.cos (u * ω)) (-Real.sin (t * ω) * (1 * ω)) t :=
    show HasDerivAt (Real.cos ∘ fun u : ℝ => u * ω) (-Real.sin (t * ω) * (1 * ω)) t from
      (Real.hasDerivAt_cos (t * ω)).comp t hmul
  convert hcos using 1
  have h1 : (t * ω) * Real.sinc (t * ω) = Real.sin (t * ω) := mul_real_sinc (t * ω)
  rw [← h1]
  ring

/-- Hyperbolic cardinal sine `sinh(x) / x` continuously extended by `1` at `x = 0`. -/
noncomputable def sinhc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sinh x / x

theorem sinhc_def (x : ℝ) : sinhc x = if x = 0 then 1 else Real.sinh x / x := by
  unfold sinhc; rfl

@[simp]
theorem sinhc_zero : sinhc 0 = 1 := by
  simp [sinhc_def]

theorem sinhc_of_ne_zero {x : ℝ} (hx : x ≠ 0) : sinhc x = Real.sinh x / x := by
  simp [sinhc_def, hx]

@[simp]
theorem sinhc_neg (x : ℝ) : sinhc (-x) = sinhc x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp [sinhc_of_ne_zero hx, sinhc_of_ne_zero (neg_ne_zero.mpr hx)]

@[simp]
theorem mul_sinhc (x : ℝ) : x * sinhc x = Real.sinh x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [sinhc_of_ne_zero hx, mul_div_cancel₀ _ hx]

theorem hasDerivAt_id_mul_sinhc (ω t : ℝ) :
    HasDerivAt (fun u : ℝ => u * sinhc (u * ω)) (Real.cosh (t * ω)) t := by
  by_cases hω : ω = 0
  · subst hω
    have hid : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    simpa using hid
  · have heq : (fun u : ℝ => u * sinhc (u * ω)) = (fun u : ℝ => Real.sinh (u * ω) / ω) := by
      ext u
      have h1 : (u * ω) * sinhc (u * ω) = Real.sinh (u * ω) := mul_sinhc (u * ω)
      calc
        u * sinhc (u * ω) = ((u * ω) * sinhc (u * ω)) / ω := by
          rw [mul_assoc, mul_comm ω, ← mul_assoc, mul_div_cancel_right₀ _ hω]
        _ = Real.sinh (u * ω) / ω := by rw [h1]
    rw [heq]
    have hmul : HasDerivAt (fun u : ℝ => u * ω) (1 * ω) t := (hasDerivAt_id t).mul_const ω
    have hsinh : HasDerivAt (fun u : ℝ => Real.sinh (u * ω)) (Real.cosh (t * ω) * (1 * ω)) t :=
      show HasDerivAt (Real.sinh ∘ fun u : ℝ => u * ω) (Real.cosh (t * ω) * (1 * ω)) t from
        (Real.hasDerivAt_sinh (t * ω)).comp t hmul
    convert hsinh.div_const ω using 1
    field_simp [hω]

theorem hasDerivAt_cosh_mul (ω t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cosh (u * ω)) ((ω ^ 2) * (t * sinhc (t * ω))) t := by
  have hmul : HasDerivAt (fun u : ℝ => u * ω) (1 * ω) t := (hasDerivAt_id t).mul_const ω
  have hcosh : HasDerivAt (fun u : ℝ => Real.cosh (u * ω)) (Real.sinh (t * ω) * (1 * ω)) t :=
    show HasDerivAt (Real.cosh ∘ fun u : ℝ => u * ω) (Real.sinh (t * ω) * (1 * ω)) t from
      (Real.hasDerivAt_cosh (t * ω)).comp t hmul
  convert hcosh using 1
  have h1 : (t * ω) * sinhc (t * ω) = Real.sinh (t * ω) := mul_sinhc (t * ω)
  rw [← h1]
  ring

end Papers.arxiv_2104_01905
