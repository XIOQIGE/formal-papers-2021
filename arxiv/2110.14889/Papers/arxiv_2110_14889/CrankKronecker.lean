module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, "The Kakeya Set Conjecture for
   $\mathbb{Z}/N\mathbb{Z}$ for general $N$", arXiv:2110.14889,
   https://arxiv.org/abs/2110.14889, DOI: https://doi.org/10.19086/aic.2024.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Ideal.Quotient.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Rank, `crank`, Coefficient Matrices, and Kronecker Products

Formalizes Section 2 (`\label{sec:PreDD}`) of Manik Dhar, *"The Kakeya Set Conjecture for
$\mathbb{Z}/N\mathbb{Z}$ for general $N$"* (`arXiv:2110.14889v3`):

- Quotient polynomial rings $\mathbb{F}[z]/\langle f(z) \rangle$ (`PolyQuot F f`) and their unique
  degree-$< \deg f$ polynomial remainder representation (`polyRem`, `polyOfVec`, `polyEquivVec`).
- The $\mathbb{F}$-rank `polyRank` of matrices over $\mathbb{F}[z]/\langle f(z) \rangle$ and
  column-concatenation rank `crank` of finite matrix families.
- Monotonicity of `crank` under left matrix multiplication (`crank_left_mul_le`).
- The coefficient matrix $\mathrm{Coeff}(A)$ over $\mathbb{F}$ (`coeffMatrix`) and equality of
  $\mathbb{F}$-rank (`polyRank_coeffMatrix`, `crank_coeffMatrix`).
- Kronecker product `crank` lower bounds over $\mathbb{F}$ (`crank_kronecker_field`,
  `crank_blockTriangular_kronecker_field`) and over $\mathbb{F}[z]/\langle f(z) \rangle$
  (`crank_kronecker_polyQuot`).

## Main declarations

- `PolyQuot`, `polyRem`, `polyOfVec`, `polyEquivVec`
- `polyRank`, `polyRank_eq_finrank_colSpan`, `le_polyRank_iff_exists_linearIndependent_cols`,
  `concatCols`, `crank`, `crank_left_mul_le`, `crank_left_mul_const_le`
- `coeffMatrix`, `polyRank_coeffMatrix`, `crank_coeffMatrix`
- `crank_kronecker_field`, `crank_blockTriangular_kronecker_field`, `crank_kronecker_polyQuot`

## Source correspondence

- Definition 2.1 (`body.tex:132-134`): `polyRank`, `polyRank_eq_finrank_colSpan`,
  `le_polyRank_iff_exists_linearIndependent_cols`
- Definition 2.2 (`body.tex:139-142`): `concatCols`, `crank`
- Lemma 2.3 (`\label{lem:crankMatMult}`, `body.tex:147-153`): `crank_left_mul_le`,
  `crank_left_mul_const_le`
- Lemma 2.4 (`body.tex:157-159`): `polyRem`, `polyOfVec`, `polyEquivVec`
- Definition 2.5 (`body.tex:163-165`): `coeffMatrix`
- Lemma 2.6 (`\label{lem:coeffR}`, `body.tex:169-173`): `linearIndependent_cols_iff_coeffMatrix`,
  `polyRank_coeffMatrix`
- Definition 2.7 & Lemma 2.8 (`\label{fact:multOfKronecker}`, `body.tex:177-188`):
  `Matrix.kronecker`, `Matrix.mul_kronecker_mul`
- Lemma 2.9 (`\label{lem:crankTensor}`, `body.tex:193-200`): `crank_kronecker_field`
- Lemma 2.10 (`\label{lem:crankTensorProduct}`, `body.tex:204-211`): `crank_kronecker_polyQuot`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_14889

open Finset Matrix Polynomial
open scoped Kronecker

/-- The quotient ring $R[z]/\langle f(z) \rangle$. -/
abbrev PolyQuot (R : Type*) [CommRing R] (f : R[X]) :=
  R[X] ⧸ Ideal.span ({f} : Set R[X])

section PolyRemainder

variable {F : Type*} [Field F]

/-- Normalized monic associate $f \cdot (\mathrm{lc}(f))^{-1}$ of $f \in \mathbb{F}[z]$. -/
noncomputable def normMonic (f : F[X]) : F[X] :=
  f * Polynomial.C f.leadingCoeff⁻¹

theorem normMonic_def (f : F[X]) :
    normMonic f = f * Polynomial.C f.leadingCoeff⁻¹ := by
  rfl

theorem normMonic_monic {f : F[X]} (hf : f ≠ 0) : (normMonic f).Monic := by
  exact Polynomial.monic_mul_leadingCoeff_inv hf

@[simp]
theorem normMonic_of_monic {f : F[X]} (hf : f.Monic) : normMonic f = f := by
  simp [normMonic, hf.leadingCoeff]

@[simp]
theorem natDegree_normMonic (f : F[X]) : (normMonic f).natDegree = f.natDegree := by
  by_cases hf : f = 0
  · simp [normMonic, hf]
  · have hlc : Polynomial.C f.leadingCoeff⁻¹ ≠ 0 :=
      Polynomial.C_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf))
    rw [normMonic, Polynomial.natDegree_mul hf hlc, Polynomial.natDegree_C, add_zero]

/-- Canonical remainder coefficient vector in $\mathbb{F}^{\deg f}$ of an element in
$\mathbb{F}[z]/\langle f(z) \rangle$ (Lemma 2.4). -/
noncomputable def polyRem (f : F[X]) : PolyQuot F f →ₗ[F] (Fin f.natDegree → F) :=
  ((Ideal.span ({f} : Set F[X])).restrictScalars F).liftQ
    ({ toFun := fun q : F[X] ↦ fun i : Fin f.natDegree ↦ q.coeff i.1
       map_add' := fun p q ↦ by ext i; simp
       map_smul' := fun a p ↦ by ext i; simp } ∘ₗ Polynomial.modByMonicHom (normMonic f))
    (by
      intro p hp
      rw [LinearMap.mem_ker]
      change p ∈ Ideal.span ({f} : Set F[X]) at hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨c, rfl⟩ := hp
      ext i
      by_cases hf : f = 0
      · exact Fin.elim0 (by simpa [hf] using i)
      · have hm : (normMonic f).Monic := normMonic_monic hf
        have hdvd : normMonic f ∣ f * c := by
          refine ⟨Polynomial.C f.leadingCoeff * c, ?_⟩
          rw [normMonic]
          calc
            f * c = f * (Polynomial.C f.leadingCoeff⁻¹ * Polynomial.C f.leadingCoeff) * c := by
              rw [← Polynomial.C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf),
                Polynomial.C_1, mul_one]
            _ = f * Polynomial.C f.leadingCoeff⁻¹ * (Polynomial.C f.leadingCoeff * c) := by ring
        have hzero : (f * c) %ₘ normMonic f = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hdvd
        change ((f * c) %ₘ normMonic f).coeff i.1 = 0
        rw [hzero, Polynomial.coeff_zero])

@[simp]
theorem polyRem_mk (f p : F[X]) (i : Fin f.natDegree) :
    polyRem f (Ideal.Quotient.mk _ p) i = (p %ₘ normMonic f).coeff i.1 := by
  rfl

/-- When $f$ is monic, `polyRem f` reads the coefficients of `p %ₘ f` directly. -/
theorem polyRem_mk_of_monic {f : F[X]} (hf : f.Monic) (p : F[X]) (i : Fin f.natDegree) :
    polyRem f (Ideal.Quotient.mk _ p) i = (p %ₘ f).coeff i.1 := by
  rw [polyRem_mk, normMonic_of_monic hf]

/-- `polyRem` on a scalar `algebraMap F (PolyQuot F f) c` extracts `c` in degree `0`. -/
@[simp]
theorem polyRem_algebraMap_const {f : F[X]} (hf : 0 < f.natDegree)
    (c : F) (d : Fin f.natDegree) :
    polyRem f (algebraMap F (PolyQuot F f) c) d = if d.1 = 0 then c else 0 := by
  have hf0 : f ≠ 0 := by
    intro h0
    simp [h0] at hf
  have hm : (normMonic f).Monic := normMonic_monic hf0
  have hdeg : (Polynomial.C c).degree < (normMonic f).degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, natDegree_normMonic]
    exact (Polynomial.degree_C_le).trans_lt (WithBot.coe_lt_coe.mpr hf)
  have hmod : Polynomial.C c %ₘ normMonic f = Polynomial.C c :=
    (Polynomial.modByMonic_eq_self_iff hm).mpr hdeg
  change polyRem f (Ideal.Quotient.mk _ (Polynomial.C c)) d = _
  rw [polyRem_mk, hmod, Polynomial.coeff_C]

/-- Lift a coefficient vector in $\mathbb{F}^{\deg f}$ to $\mathbb{F}[z]/\langle f(z) \rangle$. -/
noncomputable def polyOfVec (f : F[X]) : (Fin f.natDegree → F) →ₗ[F] PolyQuot F f where
  toFun v := Ideal.Quotient.mkₐ F (Ideal.span ({f} : Set F[X]))
    (∑ i : Fin f.natDegree, Polynomial.monomial i.1 (v i))
  map_add' u v := by
    have hsum : (∑ i : Fin f.natDegree, Polynomial.monomial i.1 ((u + v) i)) =
        (∑ i : Fin f.natDegree, Polynomial.monomial i.1 (u i)) +
          (∑ i : Fin f.natDegree, Polynomial.monomial i.1 (v i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ map_add (Polynomial.monomial i.1) (u i) (v i)
    rw [hsum, map_add]
  map_smul' a v := by
    have hsum : (∑ i : Fin f.natDegree, Polynomial.monomial i.1 ((a • v) i)) =
        a • (∑ i : Fin f.natDegree, Polynomial.monomial i.1 (v i)) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (Polynomial.smul_monomial a i.1 (v i)).symm
    change Ideal.Quotient.mkₐ F _ _ = a • Ideal.Quotient.mkₐ F _ _
    rw [hsum, map_smul]

theorem polyOfVec_apply (f : F[X]) (v : Fin f.natDegree → F) :
    polyOfVec f v =
      Ideal.Quotient.mk _ (∑ i : Fin f.natDegree, Polynomial.monomial i.1 (v i)) := by
  rfl

@[simp]
theorem polyRem_polyOfVec {f : F[X]} (hd : 0 < f.natDegree) (v : Fin f.natDegree → F) :
    polyRem f (polyOfVec f v) = v := by
  have hf0 : f ≠ 0 := by
    intro h0
    simp [h0] at hd
  have hm : (normMonic f).Monic := normMonic_monic hf0
  let P : F[X] := ∑ i : Fin f.natDegree, Polynomial.monomial i.1 (v i)
  have hdeg : P.degree < (normMonic f).degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, natDegree_normMonic]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    exact (Polynomial.degree_monomial_le i.1 (v i)).trans_lt (WithBot.coe_lt_coe.mpr i.2)
  have hmod : P %ₘ normMonic f = P := Polynomial.modByMonic_eq_self_iff hm |>.mpr hdeg
  ext i
  rw [polyOfVec_apply, polyRem_mk, hmod]
  change Polynomial.lcoeff F i.1 (∑ j : Fin f.natDegree, Polynomial.monomial j.1 (v j)) = v i
  rw [map_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    exact ite_eq_right hne
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp]
theorem polyOfVec_polyRem {f : F[X]} (hd : 0 < f.natDegree) (x : PolyQuot F f) :
    polyOfVec f (polyRem f x) = x := by
  refine Submodule.Quotient.induction_on _ x fun p ↦ ?_
  have hf0 : f ≠ 0 := by
    intro h0
    simp [h0] at hd
  have hm : (normMonic f).Monic := normMonic_monic hf0
  let R := p %ₘ normMonic f
  have hsum : (∑ i : Fin f.natDegree, Polynomial.monomial i.1 (R.coeff i.1)) = R := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.monomial k (R.coeff k)) f.natDegree]
    by_cases hR : R = 0
    · simp [hR]
    · have hlt : R.natDegree < f.natDegree := by
        have hdeg := Polynomial.degree_modByMonic_lt p hm
        rw [Polynomial.degree_eq_natDegree hm.ne_zero, natDegree_normMonic,
          Polynomial.degree_eq_natDegree hR] at hdeg
        exact WithBot.coe_lt_coe.mp hdeg
      have hsub : R.support ⊆ Finset.range f.natDegree := by
        intro k hk
        rw [Finset.mem_range]
        exact (Polynomial.le_natDegree_of_mem_supp _ hk).trans_lt hlt
      calc
        ∑ k ∈ Finset.range f.natDegree, Polynomial.monomial k (R.coeff k)
          = ∑ k ∈ R.support, Polynomial.monomial k (R.coeff k) := by
              symm
              refine Finset.sum_subset hsub fun k _ hk ↦ ?_
              rw [Polynomial.notMem_support_iff] at hk
              simp [hk]
        _ = R := Polynomial.sum_monomial_eq R
  change polyOfVec f (polyRem f (Ideal.Quotient.mk _ p)) = Ideal.Quotient.mk _ p
  rw [polyOfVec_apply]
  have hfn : (∑ i : Fin f.natDegree,
      Polynomial.monomial i.1 (polyRem f (Ideal.Quotient.mk _ p) i)) = R := by
    simpa [polyRem_mk, R] using hsum
  rw [hfn, Ideal.Quotient.eq, Submodule.mem_span_singleton]
  refine ⟨-(Polynomial.C f.leadingCoeff⁻¹ * (p /ₘ normMonic f)), ?_⟩
  have hdiv := Polynomial.modByMonic_add_div p (normMonic f)
  change -(Polynomial.C f.leadingCoeff⁻¹ * (p /ₘ normMonic f)) * f = R - p
  calc
    -(Polynomial.C f.leadingCoeff⁻¹ * (p /ₘ normMonic f)) * f
      = -(normMonic f * (p /ₘ normMonic f)) := by rw [normMonic]; ring
    _ = R - (R + normMonic f * (p /ₘ normMonic f)) := by ring
    _ = R - p := by rw [hdiv]

/-- $\mathbb{F}$-linear equivalence $\mathbb{F}[z]/\langle f(z) \rangle \simeq_{\mathbb{F}}
\mathbb{F}^{\deg f}$ for $\deg f > 0$ (Lemma 2.4). -/
noncomputable def polyEquivVec (f : F[X]) (hd : 0 < f.natDegree) :
    PolyQuot F f ≃ₗ[F] (Fin f.natDegree → F) where
  toFun := polyRem f
  map_add' := (polyRem f).map_add
  map_smul' := (polyRem f).map_smul
  invFun := polyOfVec f
  left_inv := polyOfVec_polyRem hd
  right_inv := polyRem_polyOfVec hd

@[simp]
theorem polyEquivVec_apply (f : F[X]) (hd : 0 < f.natDegree) (x : PolyQuot F f) :
    polyEquivVec f hd x = polyRem f x := by
  rfl

@[simp]
theorem polyEquivVec_symm_apply (f : F[X]) (hd : 0 < f.natDegree) (v : Fin f.natDegree → F) :
    (polyEquivVec f hd).symm v = polyOfVec f v := by
  rfl

end PolyRemainder

section RankAndCrank

variable {F : Type*} [Field F]

/-- The coefficient matrix $\mathrm{Coeff}(A)$ of a matrix $A$ over
$\mathbb{F}[z]/\langle f(z) \rangle$, with rows indexed by $\mathrm{Fin}(\deg f) \times m$
(Definition 2.5). -/
noncomputable def coeffMatrix (f : F[X]) {m k : Type*} (M : Matrix m k (PolyQuot F f)) :
    Matrix (Fin f.natDegree × m) k F :=
  Matrix.of fun (d, i) j ↦ polyRem f (M i j) d

@[simp]
theorem coeffMatrix_apply (f : F[X]) {m k : Type*} (M : Matrix m k (PolyQuot F f))
    (d : Fin f.natDegree) (i : m) (j : k) :
    coeffMatrix f M (d, i) j = polyRem f (M i j) d := by
  rfl

/-- An $\mathbb{F}$-linear combination of columns of $M$ vanishes if and only if the same
combination of columns of $\mathrm{Coeff}(M)$ vanishes (Lemma 2.6). -/
theorem col_linearComb_eq_zero_iff {f : F[X]} (hd : 0 < f.natDegree) {m k : Type*}
    (M : Matrix m k (PolyQuot F f)) (s : Finset k) (c : k → F) :
    (∑ j ∈ s, c j • M.col j) = 0 ↔
      (∑ j ∈ s, c j • (coeffMatrix f M).col j) = 0 := by
  constructor
  · intro h
    ext ⟨d, i⟩
    have hi : ∑ j ∈ s, c j • M i j = 0 := by
      simpa [Matrix.col_apply] using congrFun h i
    have hrem : polyRem f (∑ j ∈ s, c j • M i j) d = 0 := by
      rw [hi, map_zero, Pi.zero_apply]
    simpa [map_sum, map_smul, coeffMatrix_apply, Matrix.col_apply] using hrem
  · intro h
    ext i
    have hvec : polyRem f (∑ j ∈ s, c j • M i j) = 0 := by
      ext d
      have hdi : ∑ j ∈ s, c j • coeffMatrix f M (d, i) j = 0 := by
        simpa [Matrix.col_apply] using congrFun h (d, i)
      simpa [map_sum, map_smul, coeffMatrix_apply] using hdi
    have h0 : polyOfVec f (polyRem f (∑ j ∈ s, c j • M i j)) = polyOfVec f 0 :=
      congrArg (polyOfVec f) hvec
    rw [polyOfVec_polyRem hd, map_zero] at h0
    simpa [Matrix.col_apply] using h0

/-- Column linear independence of $M$ over $\mathbb{F}$ is equivalent to column linear
independence of $\mathrm{Coeff}(M)$ over $\mathbb{F}$ (Lemma 2.6). -/
theorem linearIndependent_cols_iff_coeffMatrix {f : F[X]} (hd : 0 < f.natDegree) {m k : Type*}
    (M : Matrix m k (PolyQuot F f)) :
    LinearIndependent F M.col ↔ LinearIndependent F (coeffMatrix f M).col := by
  rw [linearIndependent_iff', linearIndependent_iff']
  refine forall_congr' fun s ↦ forall_congr' fun g ↦ ?_
  exact imp_congr_left (col_linearComb_eq_zero_iff hd M s g)

/-- The $\mathbb{F}$-rank $\mathrm{rank}_{\mathbb{F}}(M)$ of a matrix $M$ with entries in
$\mathbb{F}[z]/\langle f(z) \rangle$ (Definition 2.1). -/
noncomputable def polyRank (f : F[X]) {m k : Type*} [Fintype k]
    (M : Matrix m k (PolyQuot F f)) : ℕ :=
  (coeffMatrix f M).rank

/-- Lemma 2.6 (`\label{lem:coeffR}`): the $\mathbb{F}$-rank of $M$ equals the $\mathbb{F}$-rank
of $\mathrm{Coeff}(M)$. -/
@[simp]
theorem polyRank_coeffMatrix (f : F[X]) {m k : Type*} [Fintype k]
    (M : Matrix m k (PolyQuot F f)) :
    polyRank f M = (coeffMatrix f M).rank := by
  rfl

/-- Definition 2.1: `polyRank f M` equals the $\mathbb{F}$-dimension of the column space of $M$
(equivalently, the maximum size of an $\mathbb{F}$-linearly independent subset of columns of
$M$). -/
theorem polyRank_eq_finrank_colSpan {f : F[X]} (hd : 0 < f.natDegree) {m k : Type*}
    [Fintype k] (M : Matrix m k (PolyQuot F f)) :
    polyRank f M =
      Module.finrank F (Submodule.span F (Set.range M.col)) := by
  let e : (m → PolyQuot F f) ≃ₗ[F] (Fin f.natDegree × m → F) :=
    { toFun := fun g p ↦ polyRem f (g p.2) p.1
      map_add' := fun g₁ g₂ ↦ by ext p; simp
      map_smul' := fun a g ↦ by ext p; simp
      invFun := fun h i ↦ polyOfVec f fun d ↦ h (d, i)
      left_inv := fun g ↦ by ext i; exact polyOfVec_polyRem hd (g i)
      right_inv := fun h ↦ by
        ext ⟨d, i⟩
        exact congrFun (polyRem_polyOfVec hd fun d' ↦ h (d', i)) d }
  have hspan : Submodule.map e.toLinearMap (Submodule.span F (Set.range M.col)) =
      Submodule.span F (Set.range (coeffMatrix f M).col) := by
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [polyRank_coeffMatrix, Matrix.rank_eq_finrank_span_cols]
  have hfin := e.finrank_map_eq (Submodule.span F (Set.range M.col))
  rw [hspan] at hfin
  exact hfin

/-- Definition 2.1 equivalence: `r ≤ polyRank f M` if and only if `M` has `r`
$\mathbb{F}$-linearly independent columns. -/
theorem le_polyRank_iff_exists_linearIndependent_cols {f : F[X]} (hd : 0 < f.natDegree)
    {m k : Type*} [Fintype k] (M : Matrix m k (PolyQuot F f)) (r : ℕ) :
    r ≤ polyRank f M ↔
      ∃ s : Finset k, s.card = r ∧ LinearIndependent F (fun j : s ↦ M.col j.1) := by
  classical
  rw [polyRank_eq_finrank_colSpan hd M]
  constructor
  · intro hr
    obtain ⟨κ, a, ha_inj, hsp, hli⟩ := exists_linearIndependent' F M.col
    have : Finite κ := Finite.of_injective a ha_inj
    cases nonempty_fintype κ
    have hcard : Fintype.card κ = Module.finrank F (Submodule.span F (Set.range M.col)) := by
      rw [← hsp, finrank_span_eq_card hli]
    have hr' : r ≤ (Finset.univ : Finset κ).card := by
      rw [Finset.card_univ, hcard]
      exact hr
    obtain ⟨t, -, ht_card⟩ := Finset.exists_subset_card_eq hr'
    let s : Finset k := t.image a
    refine ⟨s, ?_, ?_⟩
    · rw [Finset.card_image_of_injective t ha_inj, ht_card]
    · let g : s → κ := fun j ↦ (Finset.mem_image.mp j.2).choose
      have hg_spec : ∀ j : s, a (g j) = j.1 :=
        fun j ↦ (Finset.mem_image.mp j.2).choose_spec.2
      have hg_inj : Function.Injective g := by
        intro j₁ j₂ hj
        apply Subtype.ext
        rw [← hg_spec j₁, ← hg_spec j₂, hj]
      have hfn : (fun j : s ↦ M.col j.1) = (M.col ∘ a) ∘ g := by
        ext j i
        simp [hg_spec j]
      rw [hfn]
      exact hli.comp g hg_inj
  · rintro ⟨s, rfl, hs⟩
    have : Module.Finite F (Submodule.span F (Set.range M.col)) :=
      Module.Finite.span_of_finite F (Set.finite_range M.col)
    have hsub : Submodule.span F (Set.range (fun j : s ↦ M.col j.1)) ≤
        Submodule.span F (Set.range M.col) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨j.1, rfl⟩
    calc
      s.card = Fintype.card s := (Fintype.card_coe s).symm
      _ = Module.finrank F (Submodule.span F (Set.range (fun j : s ↦ M.col j.1))) :=
        (finrank_span_eq_card hs).symm
      _ ≤ Module.finrank F (Submodule.span F (Set.range M.col)) :=
        Submodule.finrank_mono hsub

/-- Concatenation of a finite family of matrices along their columns (row-block stacking). -/
def concatCols {ι m k R : Type*} (T : ι → Matrix m k R) : Matrix (ι × m) k R :=
  Matrix.of fun (t, i) j ↦ T t i j

@[simp]
theorem concatCols_apply {ι m k R : Type*} (T : ι → Matrix m k R) (t : ι) (i : m) (j : k) :
    concatCols T (t, i) j = T t i j := by
  rfl

/-- The `crank` of a finite family of matrices over $\mathbb{F}[z]/\langle f(z) \rangle$ having the
same number of columns (Definition 2.2). -/
noncomputable def crank (f : F[X]) {ι m k : Type*} [Fintype k]
    (T : ι → Matrix m k (PolyQuot F f)) : ℕ :=
  polyRank f (concatCols T)

theorem crank_def (f : F[X]) {ι m k : Type*} [Fintype k]
    (T : ι → Matrix m k (PolyQuot F f)) :
    crank f T = polyRank f (concatCols T) := by
  rfl

/-- Lemma 2.6 for `crank`: `crank` over $\mathbb{F}[z]/\langle f(z) \rangle$ equals the matrix rank
of the concatenated `coeffMatrix` family. -/
theorem crank_coeffMatrix (f : F[X]) {ι m k : Type*} [Fintype k]
    (T : ι → Matrix m k (PolyQuot F f)) :
    crank f T = (concatCols fun t : ι ↦ coeffMatrix f (T t)).rank := by
  let eA : (Fin f.natDegree × (ι × m)) ≃ (ι × (Fin f.natDegree × m)) :=
    { toFun := fun (d, (t, i)) ↦ (t, (d, i))
      invFun := fun (t, (d, i)) ↦ (d, (t, i))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmatA : Matrix.reindex eA (Equiv.refl k) (coeffMatrix f (concatCols T)) =
      concatCols fun t : ι ↦ coeffMatrix f (T t) := by
    ext ⟨t, ⟨d, i⟩⟩ j
    rfl
  rw [crank_def, polyRank_coeffMatrix, ← Matrix.rank_reindex eA (Equiv.refl k), hmatA]

/-- Lemma 2.3 (`\label{lem:crankMatMult}`): left-multiplying each matrix $A_t$ by a matrix $H_t$
cannot increase `crank`. -/
theorem crank_left_mul_le {f : F[X]} (hd : 0 < f.natDegree) {ι r m k : Type*}
    [Fintype m] [Fintype k]
    (H : ι → Matrix r m (PolyQuot F f)) (A : ι → Matrix m k (PolyQuot F f)) :
    crank f (fun t ↦ H t * A t) ≤ crank f A := by
  rw [crank_def, crank_def, polyRank_eq_finrank_colSpan hd, polyRank_eq_finrank_colSpan hd]
  let φA : (k → F) →ₗ[F] (ι × m → PolyQuot F f) :=
    Fintype.linearCombination F (concatCols A).col
  let φHA : (k → F) →ₗ[F] (ι × r → PolyQuot F f) :=
    Fintype.linearCombination F (concatCols fun t ↦ H t * A t).col
  have hker : LinearMap.ker φA ≤ LinearMap.ker φHA := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    ext ⟨t, i⟩
    have hAt : ∀ u : m, ∑ j : k, c j • A t u j = 0 := by
      intro u
      simpa [φA, Fintype.linearCombination_apply, Matrix.col_apply] using congrFun hc (t, u)
    have hmul : ∑ j : k, c j • (H t * A t) i j = 0 := by
      calc
        ∑ j : k, c j • (H t * A t) i j
          = ∑ j : k, (algebraMap F (PolyQuot F f) (c j)) * ∑ u : m, H t i u * A t u j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Algebra.smul_def, Matrix.mul_apply]
        _ = ∑ u : m, H t i u * ∑ j : k, (algebraMap F (PolyQuot F f) (c j)) * A t u j := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ u : m, H t i u * ∑ j : k, c j • A t u j := by
              simp only [Algebra.smul_def]
        _ = 0 := by simp [hAt]
    simpa [φHA, Fintype.linearCombination_apply, Matrix.col_apply] using hmul
  have hrA : LinearMap.range φA = Submodule.span F (Set.range (concatCols A).col) :=
    Fintype.range_linearCombination F _
  have hrHA : LinearMap.range φHA =
      Submodule.span F (Set.range (concatCols fun t ↦ H t * A t).col) :=
    Fintype.range_linearCombination F _
  rw [← hrA, ← hrHA]
  have h1 := LinearMap.finrank_range_add_finrank_ker φA
  have h2 := LinearMap.finrank_range_add_finrank_ker φHA
  have hk_le : Module.finrank F (LinearMap.ker φA) ≤ Module.finrank F (LinearMap.ker φHA) :=
    Submodule.finrank_mono hker
  omega

/-- Literal constant-left-multiplier specialization of Lemma 2.3 (`\label{lem:crankMatMult}`,
`body.tex:134`): $\mathrm{crank}_{\mathbb{F}}\{H_1 \cdot A_i\} \le
\mathrm{crank}_{\mathbb{F}}\{A_i\}$. -/
theorem crank_left_mul_const_le {f : F[X]} (hd : 0 < f.natDegree) {ι r m k : Type*}
    [Fintype m] [Fintype k]
    (H₁ : Matrix r m (PolyQuot F f)) (A : ι → Matrix m k (PolyQuot F f)) :
    crank f (fun t ↦ H₁ * A t) ≤ crank f A :=
  crank_left_mul_le hd (fun _ ↦ H₁) A

/-- Extract a linearly independent subset of rows of a matrix over a field of size equal to its
rank. -/
theorem exists_finset_linearIndependent_rows {m k : Type*} [Finite m] [Fintype k]
    (M : Matrix m k F) :
    ∃ s : Finset m, s.card = M.rank ∧ LinearIndependent F (fun i : s ↦ M.row i.1) := by
  classical
  cases nonempty_fintype m
  rw [Matrix.rank_eq_finrank_span_row]
  obtain ⟨κ, a, ha_inj, hsp, hli⟩ := exists_linearIndependent' F M.row
  have : Finite κ := Finite.of_injective a ha_inj
  cases nonempty_fintype κ
  let s : Finset m := Finset.univ.image a
  let e : κ ≃ s :=
    { toFun := fun x ↦ ⟨a x, Finset.mem_image_of_mem a (Finset.mem_univ x)⟩
      invFun := fun y ↦ (Finset.mem_image.mp y.2).choose
      left_inv := fun x ↦ ha_inj (Finset.mem_image.mp
        (Finset.mem_image_of_mem a (Finset.mem_univ x))).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }
  have hs_li : LinearIndependent F (fun i : s ↦ M.row i.1) := by
    have hfn : (fun i : s ↦ M.row i.1) = (M.row ∘ a) ∘ e.symm := by
      ext y j
      change M.row y.1 j = M.row (a (e.symm y)) j
      exact congrArg (fun z : s ↦ M.row z.1 j) (e.apply_symm_apply y).symm
    rw [hfn]
    exact hli.comp e.symm e.symm.injective
  have hs_sp : Submodule.span F (Set.range fun i : s ↦ M.row i.1) =
      Submodule.span F (Set.range M.row) := by
    rw [← hsp]
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp y.2
      exact ⟨x, by simpa [Function.comp_apply] using congrArg M.row hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨a x, Finset.mem_image_of_mem a (Finset.mem_univ x)⟩, rfl⟩
  refine ⟨s, ?_, hs_li⟩
  rw [← hs_sp, finrank_span_eq_card hs_li, Fintype.card_coe]

/-- Lemma 2.9 (`\label{lem:crankTensor}`, Dhar--Dvir Lemma 4.8): `crank` bound for Kronecker
products over a field $\mathbb{F}$. -/
theorem crank_kronecker_field {ι κ m₁ k₁ m₂ k₂ : Type*}
    [Finite ι] [Finite κ] [Finite m₁] [Fintype k₁] [Finite m₂] [Fintype k₂]
    (A : ι → Matrix m₁ k₁ F) (B : ι → κ → Matrix m₂ k₂ F) (r₁ r₂ : ℕ)
    (hA : r₁ ≤ (concatCols A).rank) (hB : ∀ t : ι, r₂ ≤ (concatCols (B t)).rank) :
    r₁ * r₂ ≤ (concatCols fun p : ι × κ ↦ A p.1 ⊗ₖ B p.1 p.2).rank := by
  classical
  obtain ⟨S₁, hS₁_card, hS₁_li⟩ := exists_finset_linearIndependent_rows (concatCols A)
  have hS₂_ex : ∀ t : ι, ∃ S₂ : Finset (κ × m₂),
      S₂.card = (concatCols (B t)).rank ∧
        LinearIndependent F (fun q : S₂ ↦ (concatCols (B t)).row q.1) :=
    fun t ↦ exists_finset_linearIndependent_rows (concatCols (B t))
  choose S₂ hS₂_card hS₂_li using hS₂_ex
  let idx := Σ p : S₁, S₂ p.1.1
  let M := concatCols fun u : ι × κ ↦ A u.1 ⊗ₖ B u.1 u.2
  let rows : idx → (k₁ × k₂ → F) := fun ⟨p, q⟩ ↦
    M.row ((p.1.1, q.1.1), (p.1.2, q.1.2))
  have hrows_li : LinearIndependent F rows := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcoeff : ∀ p : S₁, ∀ j₂ : k₂,
        (∑ q : S₂ p.1.1, c ⟨p, q⟩ * (concatCols (B p.1.1)).row q.1 j₂) = 0 := by
      intro p j₂
      let w : S₁ → F := fun p' ↦ ∑ q : S₂ p'.1.1, c ⟨p', q⟩ * (concatCols (B p'.1.1)).row q.1 j₂
      have hw_sum : (∑ p' : S₁, w p' • (concatCols A).row p'.1) = 0 := by
        ext j₁
        have hcj := congrFun hc (j₁, j₂)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj ⊢
        rw [Fintype.sum_sigma] at hcj
        calc
          ∑ p' : S₁, w p' * (concatCols A).row p'.1 j₁
            = ∑ p' : S₁, ∑ q : S₂ p'.1.1,
                c ⟨p', q⟩ * ((concatCols A).row p'.1 j₁ * (concatCols (B p'.1.1)).row q.1 j₂) := by
                refine Finset.sum_congr rfl fun p' _ ↦ ?_
                simp only [w, Finset.sum_mul]
                refine Finset.sum_congr rfl fun q _ ↦ by ring
          _ = ∑ p' : S₁, ∑ q : S₂ p'.1.1, c ⟨p', q⟩ * rows ⟨p', q⟩ (j₁, j₂) := rfl
          _ = 0 := hcj
      exact Fintype.linearIndependent_iff.mp hS₁_li w hw_sum p
    rintro ⟨p, q⟩
    have hq_sum : (∑ q' : S₂ p.1.1, c ⟨p, q'⟩ • (concatCols (B p.1.1)).row q'.1) = 0 := by
      ext j₂
      simpa using hcoeff p j₂
    exact Fintype.linearIndependent_iff.mp (hS₂_li p.1.1) (fun q' ↦ c ⟨p, q'⟩) hq_sum q
  have hsub : Submodule.span F (Set.range rows) ≤ Submodule.span F (Set.range M.row) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    exact Submodule.subset_span ⟨((p.1.1, q.1.1), (p.1.2, q.1.2)), rfl⟩
  rw [Matrix.rank_eq_finrank_span_row]
  have hcard_idx : r₁ * r₂ ≤ Fintype.card idx := by
    simp only [idx, Fintype.card_sigma, Fintype.card_coe]
    calc
      r₁ * r₂ ≤ S₁.card * r₂ := Nat.mul_le_mul_right r₂ (hA.trans_eq hS₁_card.symm)
      _ = ∑ _ : S₁, r₂ := by simp
      _ ≤ ∑ p : S₁, (S₂ p.1.1).card :=
            Finset.sum_le_sum fun p _ ↦ (hB p.1.1).trans_eq (hS₂_card p.1.1).symm
  calc
    r₁ * r₂ ≤ Fintype.card idx := hcard_idx
    _ = Module.finrank F (Submodule.span F (Set.range rows)) := (finrank_span_eq_card hrows_li).symm
    _ ≤ Module.finrank F (Submodule.span F (Set.range M.row)) := Submodule.finrank_mono hsub

/-- Block-upper-triangular extension of `crank_kronecker_field`: when rows and columns are graded
by `Fin D` so that block `d` vanishes on column blocks `d' < d` and equals `A d t ⊗ₖ B t s` on the
diagonal block `d' = d`, the total rank is at least `(∑ d, (concatCols (A d)).rank) * r₂`. -/
theorem crank_blockTriangular_kronecker_field {D : ℕ} {ι κ : Type*}
    {m₁ : Fin D → Type*} {k₁ : Fin D → Type*} {m₂ k₂ : Type*}
    [Finite ι] [Finite κ] [∀ d, Finite (m₁ d)] [∀ d, Fintype (k₁ d)]
    [Finite m₂] [Fintype k₂]
    (M : ι × κ → Matrix ((Σ d : Fin D, m₁ d) × m₂) ((Σ d : Fin D, k₁ d) × k₂) F)
    (A : ∀ d : Fin D, ι → Matrix (m₁ d) (k₁ d) F)
    (B : ι → κ → Matrix m₂ k₂ F) (r₂ : ℕ)
    (hzero : ∀ (t : ι) (s : κ) (d d' : Fin D), d' < d →
      ∀ (i : m₁ d) (u : m₂) (j : k₁ d') (v : k₂), M (t, s) (⟨d, i⟩, u) (⟨d', j⟩, v) = 0)
    (hdiag : ∀ (t : ι) (s : κ) (d : Fin D) (i : m₁ d) (u : m₂) (j : k₁ d) (v : k₂),
      M (t, s) (⟨d, i⟩, u) (⟨d, j⟩, v) = A d t i j * B t s u v)
    (hB : ∀ t : ι, r₂ ≤ (concatCols (B t)).rank) :
    (∑ d : Fin D, (concatCols (A d)).rank) * r₂ ≤ (concatCols M).rank := by
  classical
  have hS₁_ex : ∀ d : Fin D, ∃ S₁ : Finset (ι × m₁ d),
      S₁.card = (concatCols (A d)).rank ∧
        LinearIndependent F (fun p : S₁ ↦ (concatCols (A d)).row p.1) :=
    fun d ↦ exists_finset_linearIndependent_rows (concatCols (A d))
  choose S₁ hS₁_card hS₁_li using hS₁_ex
  have hS₂_ex : ∀ t : ι, ∃ S₂ : Finset (κ × m₂),
      S₂.card = (concatCols (B t)).rank ∧
        LinearIndependent F (fun q : S₂ ↦ (concatCols (B t)).row q.1) :=
    fun t ↦ exists_finset_linearIndependent_rows (concatCols (B t))
  choose S₂ hS₂_card hS₂_li using hS₂_ex
  let idx := Σ d : Fin D, Σ p : S₁ d, S₂ p.1.1
  let MC := concatCols M
  let rows : idx → ((Σ d' : Fin D, k₁ d') × k₂ → F) := fun ⟨d, p, q⟩ ↦
    MC.row ((p.1.1, q.1.1), (⟨d, p.1.2⟩, q.1.2))
  have hrows_li : LinearIndependent F rows := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hd_zero : ∀ (n : ℕ) (hn : n < D), ∀ (p : S₁ ⟨n, hn⟩) (q : S₂ p.1.1),
        c ⟨⟨n, hn⟩, p, q⟩ = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        let d : Fin D := ⟨n, hn⟩
        have hdiag_sum : ∀ (j₁ : k₁ d) (j₂ : k₂),
            ∑ p : S₁ d, ∑ q : S₂ p.1.1,
              c ⟨d, p, q⟩ * (A d p.1.1 p.1.2 j₁ * B p.1.1 q.1.1 q.1.2 j₂) = 0 := by
          intro j₁ j₂
          have hcj := congrFun hc (⟨d, j₁⟩, j₂)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcj
          rw [Fintype.sum_sigma] at hcj
          have hsplit : ∑ d' : Fin D, ∑ pq : (Σ p : S₁ d', S₂ p.1.1),
              c ⟨d', pq.1, pq.2⟩ * rows ⟨d', pq.1, pq.2⟩ (⟨d, j₁⟩, j₂) =
              ∑ pq : (Σ p : S₁ d, S₂ p.1.1),
                c ⟨d, pq.1, pq.2⟩ * rows ⟨d, pq.1, pq.2⟩ (⟨d, j₁⟩, j₂) := by
            refine Finset.sum_eq_single d ?_ (fun hd ↦ absurd (Finset.mem_univ d) hd)
            intro d' _ hne
            refine Finset.sum_eq_zero fun ⟨p', q'⟩ _ ↦ ?_
            rcases lt_trichotomy d'.1 d.1 with hlt | heq | hgt
            · rw [ih d'.1 hlt d'.2 p' q', zero_mul]
            · exact absurd (Fin.ext heq) hne
            · change c ⟨d', p', q'⟩ *
                M (p'.1.1, q'.1.1) (⟨d', p'.1.2⟩, q'.1.2) (⟨d, j₁⟩, j₂) = 0
              rw [hzero p'.1.1 q'.1.1 d' d hgt, mul_zero]
          rw [hsplit, Fintype.sum_sigma] at hcj
          simpa [rows, MC, hdiag] using hcj
        have hcoeff : ∀ (p : S₁ d) (j₂ : k₂),
            ∑ q : S₂ p.1.1, c ⟨d, p, q⟩ * (concatCols (B p.1.1)).row q.1 j₂ = 0 := by
          intro p j₂
          let w : S₁ d → F := fun p' ↦
            ∑ q : S₂ p'.1.1, c ⟨d, p', q⟩ * (concatCols (B p'.1.1)).row q.1 j₂
          have hw_sum : (∑ p' : S₁ d, w p' • (concatCols (A d)).row p'.1) = 0 := by
            ext j₁
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
            calc
              ∑ p' : S₁ d, w p' * (concatCols (A d)).row p'.1 j₁
                = ∑ p' : S₁ d, ∑ q : S₂ p'.1.1,
                    c ⟨d, p', q⟩ * (A d p'.1.1 p'.1.2 j₁ * B p'.1.1 q.1.1 q.1.2 j₂) := by
                    refine Finset.sum_congr rfl fun p' _ ↦ ?_
                    simp only [w, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun q _ ↦ ?_
                    change c ⟨d, p', q⟩ * B p'.1.1 q.1.1 q.1.2 j₂ * A d p'.1.1 p'.1.2 j₁ =
                      c ⟨d, p', q⟩ * (A d p'.1.1 p'.1.2 j₁ * B p'.1.1 q.1.1 q.1.2 j₂)
                    ring
              _ = 0 := hdiag_sum j₁ j₂
          exact Fintype.linearIndependent_iff.mp (hS₁_li d) w hw_sum p
        intro p q
        have hq_sum :
            (∑ q' : S₂ p.1.1, c ⟨d, p, q'⟩ • (concatCols (B p.1.1)).row q'.1) = 0 := by
          ext j₂
          simpa using hcoeff p j₂
        exact Fintype.linearIndependent_iff.mp (hS₂_li p.1.1) (fun q' ↦ c ⟨d, p, q'⟩) hq_sum q
    rintro ⟨d, p, q⟩
    exact hd_zero d.1 d.2 p q
  have hsub : Submodule.span F (Set.range rows) ≤ Submodule.span F (Set.range MC.row) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨d, p, q⟩, rfl⟩
    exact Submodule.subset_span ⟨((p.1.1, q.1.1), (⟨d, p.1.2⟩, q.1.2)), rfl⟩
  rw [Matrix.rank_eq_finrank_span_row]
  have hcard_idx : (∑ d : Fin D, (concatCols (A d)).rank) * r₂ ≤ Fintype.card idx := by
    simp only [idx, Fintype.card_sigma, Fintype.card_coe]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    calc
      (concatCols (A d)).rank * r₂ = (S₁ d).card * r₂ := by rw [hS₁_card d]
      _ = ∑ _ : S₁ d, r₂ := by simp
      _ ≤ ∑ p : S₁ d, (S₂ p.1.1).card :=
            Finset.sum_le_sum fun p _ ↦ (hB p.1.1).trans_eq (hS₂_card p.1.1).symm
  calc
    (∑ d : Fin D, (concatCols (A d)).rank) * r₂ ≤ Fintype.card idx := hcard_idx
    _ = Module.finrank F (Submodule.span F (Set.range rows)) := (finrank_span_eq_card hrows_li).symm
    _ ≤ Module.finrank F (Submodule.span F (Set.range MC.row)) := Submodule.finrank_mono hsub

/-- Lemma 2.10 (`\label{lem:crankTensorProduct}`): `crank` bound for Kronecker products
$A_i \otimes B_{i,j}$ where $A_i$ has entries in $\mathbb{F}[z]/\langle f(z) \rangle$ and $B_{i,j}$
has scalar entries in $\mathbb{F}$ (embedded via `algebraMap F (PolyQuot F f)`). -/
theorem crank_kronecker_polyQuot {f : F[X]} {ι κ m₁ k₁ m₂ k₂ : Type*}
    [Finite ι] [Finite κ] [Finite m₁] [Fintype k₁] [Finite m₂] [Fintype k₂]
    (A : ι → Matrix m₁ k₁ (PolyQuot F f)) (B : ι → κ → Matrix m₂ k₂ F) (r₁ r₂ : ℕ)
    (hA : r₁ ≤ crank f A) (hB : ∀ t : ι, r₂ ≤ (concatCols (B t)).rank) :
    r₁ * r₂ ≤ crank f (fun p : ι × κ ↦
      (A p.1) ⊗ₖ ((B p.1 p.2).map (algebraMap F (PolyQuot F f)))) := by
  have hA' : r₁ ≤ (concatCols fun t : ι ↦ coeffMatrix f (A t)).rank := by
    rwa [crank_coeffMatrix] at hA
  have hK := crank_kronecker_field (fun t : ι ↦ coeffMatrix f (A t)) B r₁ r₂ hA' hB
  let eK : ((ι × κ) × ((Fin f.natDegree × m₁) × m₂)) ≃
      (Fin f.natDegree × ((ι × κ) × (m₁ × m₂))) :=
    { toFun := fun ((t, s), ((d, i), u)) ↦ (d, ((t, s), (i, u)))
      invFun := fun (d, ((t, s), (i, u))) ↦ ((t, s), ((d, i), u))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmatK : Matrix.reindex eK (Equiv.refl (k₁ × k₂))
      (concatCols fun p : ι × κ ↦ coeffMatrix f (A p.1) ⊗ₖ B p.1 p.2) =
      coeffMatrix f (concatCols fun p : ι × κ ↦
        A p.1 ⊗ₖ (B p.1 p.2).map (algebraMap F (PolyQuot F f))) := by
    ext ⟨d, ⟨⟨t, s⟩, ⟨i, u⟩⟩⟩ ⟨j₁, j₂⟩
    change (coeffMatrix f (A t) ⊗ₖ B t s) (⟨d, i⟩, u) (j₁, j₂) =
      polyRem f ((A t ⊗ₖ (B t s).map (algebraMap F (PolyQuot F f))) (i, u) (j₁, j₂)) d
    simp only [Matrix.kroneckerMap_apply, coeffMatrix_apply, Matrix.map_apply]
    have hsmul : A t i j₁ * algebraMap F (PolyQuot F f) (B t s u j₂) =
        B t s u j₂ • A t i j₁ := by
      rw [Algebra.smul_def, mul_comm]
    rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [crank_def, polyRank_coeffMatrix, ← hmatK, Matrix.rank_reindex]
  exact hK

end RankAndCrank

end Papers.arxiv_2110_14889
