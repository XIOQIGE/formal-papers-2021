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

public import Papers.arxiv_2112_08036.Combinatorics
public import Papers.arxiv_2112_08036.TorusGrading
public import Papers.arxiv_2112_08036.TorusAction
public import Papers.arxiv_2112_08036.TorusSmoothness
public import Papers.arxiv_2112_08036.RichardsonIdeals

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.GradedAlgebra.Quotient

/-!
# Non-Emptiness of the Semistable Locus and Smoothness Criterion for Richardson Varieties

This module establishes the combinatorial criterion for non-emptiness of the GIT semistable locus
for the diagonal torus `T = SLDiagTorus K n` acting on Grassmannian Schubert, opposite Schubert,
and Richardson varieties in the coprime case `0 < k < n`, `Nat.Coprime k n`, and specializes the
torus-quotient smoothness criterion to Richardson, Schubert, and opposite Schubert varieties.

## Main declarations

- `semistableBandedMatrix`, `plucker_semistableBandedMatrix_ne_zero`,
  `richardsonIdeal_le_ker_semistableBandedMatrix`: generic banded matrix for a Bruhat interval
  `[v₀, w₀]` and non-vanishing of its Plücker minors on `[v₀, w₀]`.
- `exists_richardson_semistable_point_vanishing_outside_min_interval`: explicit semistable point of
  `X_v^w` supported on `[v_{k,n}, w_{k,n}]` whenever `v ≤ v_{k,n}` and `w_{k,n} ≤ w`.
- `nonempty_richardsonSemistable_iff`, `nonempty_richardson_gitSemistableOpens_iff`:
  non-emptiness criterion `(X_v^w)^{ss}_T ≠ ∅ ↔ v ≤ v_{k,n} ∧ w_{k,n} ≤ w`.
- `nonempty_schubertSemistable_iff`, `nonempty_schubert_gitSemistableOpens_iff`,
  `nonempty_oppSchubertSemistable_iff`, `nonempty_oppSchubert_gitSemistableOpens_iff`:
  specializations to Schubert varieties `X(w)` and opposite Schubert varieties `X^v`.
- `exists_richardson_semistable_with_subvariety_iff`,
  `exists_schubert_semistable_with_subvariety_iff`,
  `exists_oppSchubert_semistable_with_subvariety_iff` (and `gitSemistableOpens` counterparts):
  criterion for a Richardson, Schubert, or opposite Schubert subvariety to meet the semistable
  locus of the ambient variety.
- `smooth_richardsonTorusQuotient_iff_semistable_subset_regularLocus`,
  `smooth_schubertTorusQuotient_iff_semistable_subset_regularLocus`,
  `smooth_oppSchubertTorusQuotient_iff_semistable_subset_regularLocus` (and `gitSemistableOpens`
  counterparts): smoothness criterion for torus GIT quotients of Richardson, Schubert, and
  opposite Schubert varieties.

## Source correspondence

- Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the Grassmannian*
  (`arXiv:2112.08036`):
  - Section 4 (): `nonempty_schubertSemistable_iff`,
    `nonempty_richardsonSemistable_iff`, `nonempty_oppSchubertSemistable_iff`.
  - Section 5:
    `smooth_richardsonTorusQuotient_iff_semistable_subset_regularLocus`,
    `smooth_schubertTorusQuotient_iff_semistable_subset_regularLocus`,
    `smooth_oppSchubertTorusQuotient_iff_semistable_subset_regularLocus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08036

open AlgebraicGeometry CategoryTheory DirectSum MvPolynomial Module.Grassmannian
open scoped BigOperators

universe u

/-! ### 1. Generic Banded Matrix and Plücker Non-Vanishing -/

section BandedMatrix

/-- Generic `k × n` banded matrix over `MvPolynomial (Fin k × Fin n) K` whose `(s, q)` entry is
`MvPolynomial.X (s, q)` when `idxFin v₀ s ≤ q ∧ q ≤ idxFin w₀ s` and `0` otherwise. -/
noncomputable def semistableBandedMatrix (K : Type u) [CommRing K] {k n : ℕ}
    (v₀ w₀ : Set.powersetCard (Fin n) k) :
    Matrix (Fin k) (Fin n) (MvPolynomial (Fin k × Fin n) K) :=
  Matrix.of fun s q ↦
    if idxFin v₀ s ≤ q ∧ q ≤ idxFin w₀ s then MvPolynomial.X (s, q) else 0

/-- Definitional formula for `semistableBandedMatrix`. -/
theorem semistableBandedMatrix_def (K : Type u) [CommRing K] {k n : ℕ}
    (v₀ w₀ : Set.powersetCard (Fin n) k) :
    semistableBandedMatrix K v₀ w₀ = Matrix.of fun s q ↦
      if idxFin v₀ s ≤ q ∧ q ≤ idxFin w₀ s then MvPolynomial.X (s, q) else 0 := by
  rw [semistableBandedMatrix]

/-- Entrywise evaluation of `semistableBandedMatrix`. -/
@[simp, grind =]
theorem semistableBandedMatrix_apply (K : Type u) [CommRing K] {k n : ℕ}
    (v₀ w₀ : Set.powersetCard (Fin n) k) (s : Fin k) (q : Fin n) :
    semistableBandedMatrix K v₀ w₀ s q =
      if idxFin v₀ s ≤ q ∧ q ≤ idxFin w₀ s then MvPolynomial.X (s, q) else 0 := by
  rw [semistableBandedMatrix_def, Matrix.of_apply]

/-- Every Plücker minor of `semistableBandedMatrix K v₀ w₀` indexed by `I ∈ [v₀, w₀]` is nonzero
over any nontrivial commutative ring `K`. -/
theorem plucker_semistableBandedMatrix_ne_zero {K : Type u} [CommRing K] [Nontrivial K]
    {k n : ℕ} {v₀ w₀ I : Set.powersetCard (Fin n) k}
    (hv : bruhatLE v₀ I) (hw : bruhatLE I w₀) :
    TauCeti.plucker (semistableBandedMatrix K v₀ w₀).row I ≠ 0 := by
  let ev : MvPolynomial (Fin k × Fin n) K →ₐ[K] K :=
    MvPolynomial.aeval fun p ↦ if idxFin I p.1 = p.2 then (1 : K) else 0
  have hev_entry : ∀ (s : Fin k) (q : Fin n),
      ev (semistableBandedMatrix K v₀ w₀ s q) = selectorMat I K s q := by
    intro s q
    rw [semistableBandedMatrix_apply, selectorMat_def, ← idxFin_def]
    by_cases hq : idxFin I s = q
    · subst hq
      have hband : idxFin v₀ s ≤ idxFin I s ∧ idxFin I s ≤ idxFin w₀ s :=
        ⟨(bruhatLE_def v₀ I).mp hv s, (bruhatLE_def I w₀).mp hw s⟩
      simp [ev, hband]
    · split_ifs <;> simp [ev, hq]
  have hev_plucker :
      ev (TauCeti.plucker (semistableBandedMatrix K v₀ w₀).row I) = 1 := by
    rw [TauCeti.plucker_apply, map_det_of_algHom ev]
    have hmat : (Matrix.of fun r c : Fin k ↦
        (semistableBandedMatrix K v₀ w₀).row r (Set.powersetCard.ofFinEmbEquiv.symm I c)).map ev =
        Matrix.of fun r c : Fin k ↦
          (selectorMat I K).row r (Set.powersetCard.ofFinEmbEquiv.symm I c) := by
      ext r c
      simp only [Matrix.map_apply, Matrix.of_apply, Matrix.row_apply]
      exact hev_entry r _
    rw [hmat, ← TauCeti.plucker_apply, plucker_selectorMat]
    simp
  intro hzero
  rw [hzero, map_zero] at hev_plucker
  exact zero_ne_one hev_plucker

/-- For any Bruhat subinterval `[v₀, w₀] ⊆ [v, w]`, the Richardson ideal `richardsonIdeal K v w`
vanishes on the Plücker coordinates of `semistableBandedMatrix K v₀ w₀`. -/
theorem richardsonIdeal_le_ker_semistableBandedMatrix (K : Type u) [CommRing K] {k n : ℕ}
    {v v₀ w₀ w : Set.powersetCard (Fin n) k} (hv : bruhatLE v v₀) (hw : bruhatLE w₀ w) :
    richardsonIdeal K v w ≤
      RingHom.ker (MvPolynomial.aeval
        (TauCeti.plucker (semistableBandedMatrix K v₀ w₀).row)).toRingHom := by
  rw [richardsonIdeal_def, sup_le_iff, Ideal.span_le]
  refine ⟨?_, ?_⟩
  · cases k with
    | zero => rw [pluckerIdealNat_zero]; exact bot_le
    | succ m =>
      rw [pluckerIdealNat_succ]
      exact Module.Grassmannian.pluckerIdeal_le_ker_aeval_plucker
        (semistableBandedMatrix K v₀ w₀).row
  · rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_X]
    rcases not_and_or.mp hI with hvI | hIw
    · refine plucker_eq_zero_of_lower_zero_band (semistableBandedMatrix K v₀ w₀) v₀ ?_ I
        (fun h ↦ hvI (bruhatLE_trans hv h))
      intro s q hq
      rw [semistableBandedMatrix_apply]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge h.1 hq)
    · refine plucker_eq_zero_of_upper_zero_band (semistableBandedMatrix K v₀ w₀) w₀ ?_ I
        (fun h ↦ hIw (bruhatLE_trans h hw))
      intro s q hq
      rw [semistableBandedMatrix_apply]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge h.2 hq)

/-- Auxiliary homogenized banded matrix over `Polynomial (MvPolynomial (Fin k × Fin n) K)` obtained
by multiplying row `0` by `Polynomial.X`. -/
private noncomputable def semistableBandedHomogMat (K : Type u) [CommRing K] {k n : ℕ}
    (hk : 0 < k) (v₀ w₀ : Set.powersetCard (Fin n) k) :
    Matrix (Fin k) (Fin n) (Polynomial (MvPolynomial (Fin k × Fin n) K)) :=
  Matrix.diagonal (fun s : Fin k ↦ if s = ⟨0, hk⟩ then Polynomial.X else 1) *
    (semistableBandedMatrix K v₀ w₀).map Polynomial.C

private theorem plucker_semistableBandedHomogMat (K : Type u) [CommRing K] {k n : ℕ}
    (hk : 0 < k) (v₀ w₀ I : Set.powersetCard (Fin n) k) :
    TauCeti.plucker (semistableBandedHomogMat K hk v₀ w₀).row I =
      Polynomial.C (TauCeti.plucker (semistableBandedMatrix K v₀ w₀).row I) * Polynomial.X := by
  have hrow : (semistableBandedHomogMat K hk v₀ w₀).row =
      fun i ↦ ∑ s : Fin k,
        (Matrix.diagonal (fun r : Fin k ↦ if r = ⟨0, hk⟩ then Polynomial.X
          else (1 : Polynomial (MvPolynomial (Fin k × Fin n) K))) i s) •
          ((semistableBandedMatrix K v₀ w₀).map Polynomial.C).row s := by
    ext i j
    simp [semistableBandedHomogMat, Matrix.mul_apply, Matrix.row_apply]
  have hmap : TauCeti.plucker ((semistableBandedMatrix K v₀ w₀).map Polynomial.C).row I =
      Polynomial.C (TauCeti.plucker (semistableBandedMatrix K v₀ w₀).row I) := by
    rw [TauCeti.plucker_apply, TauCeti.plucker_apply, RingHom.map_det]
    congr 1
  have hprod : (∏ s : Fin k, if s = ⟨0, hk⟩ then Polynomial.X
      else (1 : Polynomial (MvPolynomial (Fin k × Fin n) K))) = Polynomial.X := by
    rw [Finset.prod_eq_single (⟨0, hk⟩ : Fin k)]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrow, TauCeti.plucker_sum_smul, Matrix.det_diagonal, hprod, hmap, mul_comm]

/-- Given `v ≤ v_{k,n}` and `w_{k,n} ≤ w` (`0 < k < n`, `Nat.Coprime k n`), the generic banded
matrix on `[v_{k,n}, w_{k,n}]` produces a point in the semistable locus of `X_v^w` at which every
Plücker coordinate outside `[v_{k,n}, w_{k,n}]` vanishes. -/
theorem exists_richardson_semistable_point_vanishing_outside_min_interval
    {K : Type u} [Field K] {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {v w : Set.powersetCard (Fin n) k}
    (hv : bruhatLE v (minSemistableLower k n (by omega) hkn))
    (hw : bruhatLE (minSemistableUpper k n (by omega) hkn) w) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
    ∃ x ∈ (Proj.domainOpen
        (((torusInvariantsSubalgebra (isHomogeneous_richardsonIdeal K v w)).gradedVal
          (pluckerTotalGrading K k n (richardsonIdeal K v w))).toGradedRingHom) :
        Set (Proj (pluckerTotalGrading K k n (richardsonIdeal K v w)))),
      ∀ I : Set.powersetCard (Fin n) k,
        ¬ (bruhatLE (minSemistableLower k n (by omega) hkn) I ∧
            bruhatLE I (minSemistableUpper k n (by omega) hkn)) →
          Ideal.Quotient.mk (richardsonIdeal K v w) (MvPolynomial.X I) ∈ x.asHomogeneousIdeal := by
  classical
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (torusWeightSubmodule K k n) (richardsonIdeal K v w) (isHomogeneous_richardsonIdeal K v w)
  let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_richardsonIdeal K v w)
  let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_richardsonIdeal K v w)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
  let R := MvPolynomial (Set.powersetCard (Fin n) k) K
  let S := MvPolynomial (Fin k × Fin n) K
  let J := richardsonIdeal K v w
  let hJ := isHomogeneous_richardsonIdeal K v w
  let 𝒜 := pluckerTotalGrading K k n J
  let AT := torusInvariantsSubalgebra hJ
  let v₀ := minSemistableLower k n (by omega) hkn
  let w₀ := minSemistableUpper k n (by omega) hkn
  let B := semistableBandedMatrix K v₀ w₀
  let ev₀ : R →ₐ[K] S := MvPolynomial.aeval (TauCeti.plucker B.row)
  let ψ : R →ₐ[K] Polynomial S :=
    MvPolynomial.aeval (TauCeti.plucker (semistableBandedHomogMat K hk v₀ w₀).row)
  have hB_van : ∀ I : Set.powersetCard (Fin n) k,
      ¬ (bruhatLE v₀ I ∧ bruhatLE I w₀) → TauCeti.plucker B.row I = 0 := by
    intro I hI
    rcases not_and_or.mp hI with hvI | hIw
    · refine plucker_eq_zero_of_lower_zero_band B v₀ (fun s q hq ↦ ?_) I hvI
      dsimp only [B]
      rw [semistableBandedMatrix_apply]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge h.1 hq)
    · refine plucker_eq_zero_of_upper_zero_band B w₀ (fun s q hq ↦ ?_) I hIw
      dsimp only [B]
      rw [semistableBandedMatrix_apply]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt_of_ge h.2 hq)
  have hJ_le : J ≤ RingHom.ker ψ.toRingHom := by
    dsimp only [J]
    rw [richardsonIdeal_def, sup_le_iff, Ideal.span_le]
    refine ⟨?_, ?_⟩
    · cases k with
      | zero => omega
      | succ m =>
        rw [pluckerIdealNat_succ]
        exact Module.Grassmannian.pluckerIdeal_le_ker_aeval_plucker
          (semistableBandedHomogMat K hk v₀ w₀).row
    · rintro _ ⟨I, hI, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change ψ (MvPolynomial.X I) = 0
      have hI₀ : ¬ (bruhatLE v₀ I ∧ bruhatLE I w₀) :=
        fun ⟨h1, h2⟩ ↦ hI ⟨bruhatLE_trans hv h1, bruhatLE_trans h2 hw⟩
      rw [MvPolynomial.aeval_X, plucker_semistableBandedHomogMat, hB_van I hI₀,
        map_zero, zero_mul]
  let φ : (R ⧸ J) →+* Polynomial S := Ideal.Quotient.lift J ψ.toRingHom hJ_le
  have hψ_hom : ∀ (m : ℕ) (p : R), p ∈ MvPolynomial.homogeneousSubmodule _ K m →
      ψ p = Polynomial.C (ev₀ p) * Polynomial.X ^ m := by
    intro m p hp
    rw [p.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdeg : ∑ I ∈ d.support, d I = m := by
      have := hp (MvPolynomial.mem_support_iff.mp hd)
      simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum] using this
    dsimp only [ψ, ev₀, R, S]
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, map_finsuppProd, map_finsuppProd,
      map_finsuppProd]
    have hC1 : MvPolynomial.aeval (TauCeti.plucker (semistableBandedHomogMat K hk v₀ w₀).row)
        (MvPolynomial.C (p.coeff d)) = Polynomial.C (algebraMap K S (p.coeff d)) := by
      rw [MvPolynomial.aeval_C]; rfl
    have hC2 : MvPolynomial.aeval (TauCeti.plucker B.row) (MvPolynomial.C (p.coeff d)) =
        algebraMap K S (p.coeff d) := MvPolynomial.aeval_C _ _
    rw [hC1, hC2, Finsupp.prod, Finsupp.prod]
    simp_rw [map_pow, MvPolynomial.aeval_X, plucker_semistableBandedHomogMat, mul_pow,
      Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum, hdeg]
    rw [← mul_assoc]
  have hφ_hom : ∀ (m : ℕ) (a : R ⧸ J), a ∈ 𝒜 m →
      ∃ c : S, φ a = Polynomial.C c * Polynomial.X ^ m := by
    intro m a ha
    obtain ⟨y, hy, rfl⟩ :=
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff
        (MvPolynomial.homogeneousSubmodule _ K) J).mp ha
    exact ⟨ev₀ y, hψ_hom m y hy⟩
  have hker_hom : (RingHom.ker φ).IsHomogeneous 𝒜 := by
    intro m a ha
    rw [RingHom.mem_ker] at ha ⊢
    have hsum : φ a = ∑ i ∈ (DirectSum.decompose 𝒜 a).support,
        φ (DirectSum.decompose 𝒜 a i : R ⧸ J) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a, map_sum]
    have hcoeff : (φ a).coeff m = (φ (DirectSum.decompose 𝒜 a m : R ⧸ J)).coeff m := by
      rw [hsum, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      by_cases hm : m ∈ (DirectSum.decompose 𝒜 a).support
      · rw [Finset.sum_eq_single m]
        · intro i _ him
          obtain ⟨c, hc⟩ := hφ_hom i _ (SetLike.coe_mem _)
          rw [hc, Polynomial.coeff_C_mul_X_pow]
          simp [him.symm]
        · intro hnot; exact absurd hm hnot
      · have hzm : (DirectSum.decompose 𝒜 a m : R ⧸ J) = 0 := by
          rw [DFinsupp.mem_support_toFun, not_not] at hm
          rw [hm, Submodule.coe_zero]
        rw [hzm, map_zero, Polynomial.coeff_zero]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have him : i ≠ m := fun h ↦ hm (h ▸ hi)
        obtain ⟨c, hc⟩ := hφ_hom i _ (SetLike.coe_mem _)
        rw [hc, Polynomial.coeff_C_mul_X_pow]
        simp [him.symm]
    rw [ha, Polynomial.coeff_zero] at hcoeff
    obtain ⟨c, hc⟩ := hφ_hom m _ (SetLike.coe_mem _)
    rw [hc, Polynomial.coeff_C_mul_X_pow] at hcoeff
    simp only [↓reduceIte] at hcoeff
    rw [hc, ← hcoeff, map_zero, zero_mul]
  let h_poly : R := ∏ r : Fin n, MvPolynomial.X (semistableChain k n (by omega) hkn r)
  have hh_deg_poly : h_poly ∈ MvPolynomial.homogeneousSubmodule _ K n := by
    have hsub : ∀ s : Finset (Fin n),
        (∏ r ∈ s, (MvPolynomial.X (semistableChain k n (by omega) hkn r) : R)) ∈
          MvPolynomial.homogeneousSubmodule _ K s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.card_empty]
        exact MvPolynomial.isHomogeneous_one (Set.powersetCard (Fin n) k) K
      | @insert r s hrs ih =>
        rw [Finset.prod_insert hrs, Finset.card_insert_of_notMem hrs, add_comm]
        exact SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X K _) ih
    have h := hsub Finset.univ
    rwa [Finset.card_univ, Fintype.card_fin] at h
  have hh_wt_poly : h_poly ∈ torusWeightSubmodule K k n (fun _ ↦ k) := by
    have hsub : ∀ s : Finset (Fin n),
        (∏ r ∈ s, (MvPolynomial.X (semistableChain k n (by omega) hkn r) : R)) ∈
          torusWeightSubmodule K k n
            (∑ r ∈ s, pluckerVarWeight (semistableChain k n (by omega) hkn r)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty]
        exact SetLike.GradedOne.one_mem
      | @insert r s hrs ih =>
        rw [Finset.prod_insert hrs, Finset.sum_insert hrs]
        exact SetLike.mul_mem_graded (X_mem_torusWeightSubmodule K _) ih
    have hsum_wt :
        (∑ r : Fin n, pluckerVarWeight (semistableChain k n (by omega) hkn r)) = fun _ ↦ k := by
      ext j
      simp only [Finset.sum_apply, pluckerVarWeight_def, Finset.sum_boole, Nat.cast_id]
      exact card_filter_mem_semistableChain_eq_k k n (by omega) hkn j
    rw [← hsum_wt]
    exact hsub Finset.univ
  let h_quot : R ⧸ J := Ideal.Quotient.mk J h_poly
  have hh_deg : h_quot ∈ 𝒜 n :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ J hh_deg_poly
  have hh_wt : h_quot ∈ TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J
      (fun _ ↦ k) :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece _ J hh_wt_poly
  have hh_inv : h_quot ∈ AT := fun t ↦ by
    rw [quotient_smul_of_mem_quotientPiece hJ t hh_wt, SLDiagTorus.weightChar_const, one_smul]
  have hh_notKer : h_quot ∉ RingHom.ker φ := by
    rw [RingHom.mem_ker]
    change ψ h_poly ≠ 0
    rw [hψ_hom n h_poly hh_deg_poly]
    have hev_ne : ev₀ h_poly ≠ 0 := by
      dsimp only [ev₀, h_poly]
      rw [map_prod, Finset.prod_ne_zero_iff]
      intro r _
      rw [MvPolynomial.aeval_X]
      have hint := semistableChain_mem_interval k n (by omega) hkn hcop r
      exact plucker_semistableBandedMatrix_ne_zero hint.1 hint.2
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hev_ne) (pow_ne_zero n Polynomial.X_ne_zero)
  have hnot_irrel : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ ⟨RingHom.ker φ, hker_hom⟩ := by
    intro hle
    have hh_irrel : h_quot ∈ HomogeneousIdeal.irrelevant 𝒜 := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne 𝒜 hh_deg (by omega : n ≠ 0)]
    exact hh_notKer (hle hh_irrel)
  let x : Proj 𝒜 := ⟨⟨RingHom.ker φ, hker_hom⟩, RingHom.ker_isPrime φ, hnot_irrel⟩
  refine ⟨x, ?_, ?_⟩
  · rw [SetLike.mem_coe, Proj.mem_domainOpen_iff_exists]
    refine ⟨n, by omega, ⟨h_quot, hh_inv⟩, (Subalgebra.mem_grading_iff AT 𝒜).mpr hh_deg, ?_⟩
    have hval : ((AT.gradedVal 𝒜).toGradedRingHom ⟨h_quot, hh_inv⟩) = h_quot :=
      congrFun (Subalgebra.coe_gradedVal AT 𝒜) ⟨h_quot, hh_inv⟩
    rw [hval]
    exact hh_notKer
  · intro I hI
    change φ (Ideal.Quotient.mk J (MvPolynomial.X I : R)) = 0
    change ψ (MvPolynomial.X I : R) = 0
    rw [MvPolynomial.aeval_X, plucker_semistableBandedHomogMat, hB_van I hI, map_zero, zero_mul]

end BandedMatrix

/-! ### 2. Balanced Monomial Necessity and Theorems 4.1, 4.2, and Remark 4.4 -/

section SemistableNonEmptiness

/-- Over an infinite field `K` (`0 < k < n`, `Nat.Coprime k n`), any semistable point `x` of
`Proj (K[p_I] / J)` (for a torus-weight-homogeneous ideal `J`) supports a balanced family
`f : Fin (m * n) → Set.powersetCard (Fin n) k` (`1 ≤ m`) of nonvanishing Plücker coordinates. -/
private theorem exists_balanced_family_of_mem_domainOpen {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {J : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)}
    (hJ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J.IsHomogeneous (torusWeightSubmodule K k n))
    (x : let _ := gradedAlgebraPluckerTotalGrading hk hJ
      Proj (pluckerTotalGrading K k n J))
    (hx : let _ := gradedAlgebraPluckerTotalGrading hk hJ
      let _ := gradedAlgebraTorusInvariants hk hJ
      x ∈ (Proj.domainOpen (((torusInvariantsSubalgebra hJ).gradedVal
        (pluckerTotalGrading K k n J)).toGradedRingHom) :
        Set (Proj (pluckerTotalGrading K k n J)))) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ
    ∃ (m : ℕ) (_hm : 1 ≤ m) (f : Fin (m * n) → Set.powersetCard (Fin n) k),
      (∀ y : Fin n, (Finset.univ.filter fun r : Fin (m * n) ↦
        y ∈ (f r : Finset (Fin n))).card = m * k) ∧
      (∀ r : Fin (m * n), Ideal.Quotient.mk J (MvPolynomial.X (f r)) ∉ x.asHomogeneousIdeal) := by
  classical
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraTorusWeightSubmodule K k n
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece (torusWeightSubmodule K k n) J hJ
  let _ := mulSemiringActionSLDiagTorusQuotient hJ
  let _ := smulCommClassSLDiagTorusQuotient hJ
  let _ := gradedAlgebraPluckerTotalGrading hk hJ
  let _ := gradedAlgebraTorusInvariants hk hJ
  let R := MvPolynomial (Set.powersetCard (Fin n) k) K
  let 𝒜 := pluckerTotalGrading K k n J
  let 𝒲 := TauCeti.GradedAlgebra.quotientPiece (torusWeightSubmodule K k n) J
  let AT := torusInvariantsSubalgebra hJ
  rw [SetLike.mem_coe, Proj.mem_domainOpen_iff_exists] at hx
  obtain ⟨d, hd, a, ha_deg, ha_notMem⟩ := hx
  have hval : ((AT.gradedVal 𝒜).toGradedRingHom a) = a.1 :=
    congrFun (Subalgebra.coe_gradedVal AT 𝒜) a
  rw [hval] at ha_notMem
  have ha_deg' : a.1 ∈ 𝒜 d := (Subalgebra.mem_grading_iff AT 𝒜).mp ha_deg
  have ⟨w', hw'_supp, hw'_notMem⟩ :
      ∃ w' ∈ (DirectSum.decompose 𝒲 a.1).support,
        (DirectSum.decompose 𝒲 a.1 w' : R ⧸ J) ∉ x.asHomogeneousIdeal := by
    by_contra hall
    push Not at hall
    have hsum : a.1 = ∑ w' ∈ (DirectSum.decompose 𝒲 a.1).support,
        (DirectSum.decompose 𝒲 a.1 w' : R ⧸ J) := by
      simpa [DirectSum.sum_support_of] using (DirectSum.sum_support_decompose 𝒲 a.1).symm
    exact ha_notMem (hsum ▸ x.asHomogeneousIdeal.toIdeal.sum_mem hall)
  have hw'_ne : (DirectSum.decompose 𝒲 a.1 w' : R ⧸ J) ≠ 0 := by
    intro h0
    exact hw'_notMem (h0 ▸ x.asHomogeneousIdeal.toIdeal.zero_mem)
  obtain ⟨c, hc⟩ := (mem_fixedPoints_subalgebra_iff_const_weight hJ a.1).mp a.2 w' hw'_ne
  obtain ⟨p, hp_deg, hp_eq⟩ :=
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff
      (MvPolynomial.homogeneousSubmodule _ K) J).mp ha_deg'
  rw [← hp_eq, decompose_quotientPiece_mk hJ p w'] at hw'_notMem
  let q : R := MvPolynomial.weightedHomogeneousComponent pluckerVarWeight w' p
  have ⟨M, hM_supp, hM_notMem⟩ :
      ∃ M ∈ q.support,
        Ideal.Quotient.mk J (MvPolynomial.monomial M (q.coeff M)) ∉ x.asHomogeneousIdeal := by
    by_contra hall
    push Not at hall
    have hq_sum : Ideal.Quotient.mk J q =
        ∑ M ∈ q.support, Ideal.Quotient.mk J (MvPolynomial.monomial M (q.coeff M)) := by
      conv_lhs => rw [q.as_sum, map_sum]
    exact hw'_notMem (hq_sum ▸ x.asHomogeneousIdeal.toIdeal.sum_mem hall)
  have hM_coeff : q.coeff M ≠ 0 := MvPolynomial.mem_support_iff.mp hM_supp
  rw [MvPolynomial.coeff_weightedHomogeneousComponent] at hM_coeff
  split_ifs at hM_coeff with hMw'
  · have hM_wt : ∀ j : Fin n, monomialTorusWeight M j = c := fun j ↦ by
      have h := congrFun hMw' j
      exact h.trans (hc j)
    have hM_deg : M.sum (fun _ e ↦ e) = d := by
      have := hp_deg hM_coeff
      simpa [Finsupp.weight_apply, Finsupp.sum] using this
    have hkd_nc : k * d = n * c := by
      have h1 := sum_monomialTorusWeight M
      rw [hM_deg] at h1
      have h2 : ∑ j : Fin n, monomialTorusWeight M j = n * c := by simp [hM_wt]
      omega
    have hndvd : n ∣ d := hcop.symm.dvd_of_dvd_mul_left ⟨c, hkd_nc⟩
    obtain ⟨m, hm_eq⟩ := hndvd
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_zero : m = 0 := by omega
      rw [hm_zero, mul_zero] at hm_eq
      omega
    have hc_eq : c = m * k := by
      have hmul : n * c = n * (m * k) := by
        calc n * c = k * d := hkd_nc.symm
          _ = k * (n * m) := by rw [hm_eq]
          _ = n * (m * k) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) hmul
    have hM_X_notMem : ∀ I ∈ M.support,
        Ideal.Quotient.mk J (MvPolynomial.X I : R) ∉ x.asHomogeneousIdeal := by
      intro I hI hmem
      obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hI)
      have hmon : MvPolynomial.monomial M (q.coeff M) =
          MvPolynomial.C (q.coeff M) *
            ((∏ I' ∈ M.support.erase I, (MvPolynomial.X I' : R) ^ M I') *
              (MvPolynomial.X I : R) ^ e) * (MvPolynomial.X I : R) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod, ← Finset.mul_prod_erase M.support _ hI, he,
          pow_succ]
        ring
      rw [hmon, map_mul] at hM_notMem
      exact hM_notMem (x.asHomogeneousIdeal.toIdeal.mul_mem_left _ hmem)
    have hcard : Fintype.card (Σ I : M.support, Fin (M I.1)) = m * n := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [Finset.sum_coe_sort M.support (fun I ↦ M I)]
      change M.sum (fun _ e ↦ e) = m * n
      rw [hM_deg, hm_eq, mul_comm]
    let e : Fin (m * n) ≃ Σ I : M.support, Fin (M I.1) := (Fintype.equivFinOfCardEq hcard).symm
    let f : Fin (m * n) → Set.powersetCard (Fin n) k := fun r ↦ (e r).1.1
    refine ⟨m, hm_pos, f, ?_, fun r ↦ hM_X_notMem (f r) (e r).1.2⟩
    intro y
    calc (Finset.univ.filter fun r : Fin (m * n) ↦ y ∈ (f r : Finset (Fin n))).card
        = ∑ r : Fin (m * n), if y ∈ (f r : Finset (Fin n)) then 1 else 0 := by
            simp [Finset.sum_boole]
      _ = ∑ p : (Σ I : M.support, Fin (M I.1)),
            if y ∈ (p.1.1 : Finset (Fin n)) then 1 else 0 :=
            Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = ∑ I : M.support, ∑ _t : Fin (M I.1),
            if y ∈ (I.1 : Finset (Fin n)) then 1 else 0 :=
            Fintype.sum_sigma _
      _ = ∑ I : M.support, M I.1 * pluckerVarWeight I.1 y := by
            refine Finset.sum_congr rfl fun I _ ↦ ?_
            simp [pluckerVarWeight_def]
      _ = ∑ I ∈ M.support, M I * pluckerVarWeight I y :=
            Finset.sum_coe_sort M.support (fun I ↦ M I * pluckerVarWeight I y)
      _ = monomialTorusWeight M y := (monomialTorusWeight_def M y).symm
      _ = m * k := (hM_wt y).trans hc_eq
  · exact absurd rfl hM_coeff

/-- Congruence for non-emptiness of `Proj.domainOpen` under equality of torus-weight-homogeneous
ideals. -/
private theorem nonempty_domainOpen_congr {K : Type u} [CommRing K] {k n : ℕ} (hk : 0 < k)
    {J₁ J₂ : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)} (hEq : J₁ = J₂)
    (hJ₁ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J₁.IsHomogeneous (torusWeightSubmodule K k n))
    (hJ₂ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J₂.IsHomogeneous (torusWeightSubmodule K k n)) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ₁
    let _ := gradedAlgebraTorusInvariants hk hJ₁
    let _ := gradedAlgebraPluckerTotalGrading hk hJ₂
    let _ := gradedAlgebraTorusInvariants hk hJ₂
    (Proj.domainOpen (((torusInvariantsSubalgebra hJ₁).gradedVal
        (pluckerTotalGrading K k n J₁)).toGradedRingHom) :
        Set (Proj (pluckerTotalGrading K k n J₁))).Nonempty ↔
      (Proj.domainOpen (((torusInvariantsSubalgebra hJ₂).gradedVal
        (pluckerTotalGrading K k n J₂)).toGradedRingHom) :
        Set (Proj (pluckerTotalGrading K k n J₂))).Nonempty := by
  subst hEq; rfl

/-- Congruence for existence of a semistable point vanishing on a fixed set of Plücker coordinates
under equality of torus-weight-homogeneous ideals. -/
private theorem exists_domainOpen_vanishing_congr {K : Type u} [CommRing K] {k n : ℕ}
    (hk : 0 < k) {J₁ J₂ : Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K)} (hEq : J₁ = J₂)
    (hJ₁ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J₁.IsHomogeneous (torusWeightSubmodule K k n))
    (hJ₂ : let _ := gradedAlgebraTorusWeightSubmodule K k n
      J₂.IsHomogeneous (torusWeightSubmodule K k n))
    (P : Set.powersetCard (Fin n) k → Prop) :
    let _ := gradedAlgebraPluckerTotalGrading hk hJ₁
    let _ := gradedAlgebraTorusInvariants hk hJ₁
    let _ := gradedAlgebraPluckerTotalGrading hk hJ₂
    let _ := gradedAlgebraTorusInvariants hk hJ₂
    (∃ x ∈ (Proj.domainOpen (((torusInvariantsSubalgebra hJ₁).gradedVal
          (pluckerTotalGrading K k n J₁)).toGradedRingHom) :
          Set (Proj (pluckerTotalGrading K k n J₁))),
        ∀ I, P I → Ideal.Quotient.mk J₁ (MvPolynomial.X I) ∈ x.asHomogeneousIdeal) ↔
      (∃ x ∈ (Proj.domainOpen (((torusInvariantsSubalgebra hJ₂).gradedVal
          (pluckerTotalGrading K k n J₂)).toGradedRingHom) :
          Set (Proj (pluckerTotalGrading K k n J₂))),
        ∀ I, P I → Ideal.Quotient.mk J₂ (MvPolynomial.X I) ∈ x.asHomogeneousIdeal) := by
  subst hEq; rfl

/-- **Non-emptiness criterion for the semistable locus of a Richardson variety.**
Over an infinite field `K` (`0 < k < n`, `Nat.Coprime k n`), the semistable locus of `X_v^w` is
nonempty if and only if `bruhatLE v v_{k,n}` and `bruhatLE w_{k,n} w`. -/
theorem nonempty_richardsonSemistable_iff {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (v w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
    (Proj.domainOpen
        (((torusInvariantsSubalgebra (isHomogeneous_richardsonIdeal K v w)).gradedVal
          (pluckerTotalGrading K k n (richardsonIdeal K v w))).toGradedRingHom) :
        Set (Proj (pluckerTotalGrading K k n (richardsonIdeal K v w)))).Nonempty ↔
      bruhatLE v (minSemistableLower k n (by omega) hkn) ∧
        bruhatLE (minSemistableUpper k n (by omega) hkn) w := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨m, hm, f, hbal, hnotMem⟩ :=
      exists_balanced_family_of_mem_domainOpen hk hkn hcop
        (isHomogeneous_richardsonIdeal K v w) x hx
    refine bruhatLE_of_balanced_family (by omega) hkn hcop hm f hbal fun r ↦ ?_
    by_contra hnot
    have hX_mem : (MvPolynomial.X (f r) : MvPolynomial (Set.powersetCard (Fin n) k) K) ∈
        richardsonIdeal K v w := by
      rw [richardsonIdeal_def]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨f r, hnot, rfl⟩)
    have h0 : Ideal.Quotient.mk (richardsonIdeal K v w) (MvPolynomial.X (f r)) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hX_mem
    exact hnotMem r (h0 ▸ x.asHomogeneousIdeal.toIdeal.zero_mem)
  · rintro ⟨hv, hw⟩
    obtain ⟨x, hx, -⟩ :=
      exists_richardson_semistable_point_vanishing_outside_min_interval (K := K) hk hkn hcop hv hw
    exact ⟨x, hx⟩

/-- Equivalent formulation of `nonempty_richardsonSemistable_iff` in terms of
`AlgebraicGeometry.gitSemistableOpens`. -/
theorem nonempty_richardson_gitSemistableOpens_iff {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (v w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_richardsonIdeal K v w)
    let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_richardsonIdeal K v w)
    let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_richardsonIdeal K v w)
    (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus K n)
        (pluckerTotalGrading K k n (richardsonIdeal K v w)) :
        Set (Proj (pluckerTotalGrading K k n (richardsonIdeal K v w)))).Nonempty ↔
      bruhatLE v (minSemistableLower k n (by omega) hkn) ∧
        bruhatLE (minSemistableUpper k n (by omega) hkn) w := by
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
  let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_richardsonIdeal K v w)
  let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_richardsonIdeal K v w)
  let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_richardsonIdeal K v w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
  rw [← domainOpen_gradedVal_eq_gitSemistableOpens hk (isHomogeneous_richardsonIdeal K v w)]
  exact nonempty_richardsonSemistable_iff hk hkn hcop v w

/-- **Non-emptiness criterion for the semistable locus of a Schubert variety.**
Over an infinite field `K` (`0 < k < n`, `Nat.Coprime k n`), the semistable locus of `X(w)` is
nonempty if and only if `bruhatLE w_{k,n} w`. -/
theorem nonempty_schubertSemistable_iff {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w)
    (Proj.domainOpen
        (((torusInvariantsSubalgebra (isHomogeneous_schubertIdeal K w)).gradedVal
          (pluckerTotalGrading K k n (schubertIdeal K w))).toGradedRingHom) :
        Set (Proj (pluckerTotalGrading K k n (schubertIdeal K w)))).Nonempty ↔
      bruhatLE (minSemistableUpper k n (by omega) hkn) w := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w)
  have hcongr := nonempty_domainOpen_congr hk (richardsonIdeal_bot_left K (le_of_lt hkn) w)
    (isHomogeneous_richardsonIdeal K (bruhatBot k n (le_of_lt hkn)) w)
    (isHomogeneous_schubertIdeal K w)
  have hrich := nonempty_richardsonSemistable_iff (K := K) hk hkn hcop
    (bruhatBot k n (le_of_lt hkn)) w
  dsimp only at hcongr hrich
  rw [← hcongr, hrich]
  simp [bruhatBot_le (le_of_lt hkn)]

/-- Equivalent formulation of `nonempty_schubertSemistable_iff` in terms of
`AlgebraicGeometry.gitSemistableOpens`. -/
theorem nonempty_schubert_gitSemistableOpens_iff {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_schubertIdeal K w)
    let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_schubertIdeal K w)
    let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_schubertIdeal K w)
    (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus K n)
        (pluckerTotalGrading K k n (schubertIdeal K w)) :
        Set (Proj (pluckerTotalGrading K k n (schubertIdeal K w)))).Nonempty ↔
      bruhatLE (minSemistableUpper k n (by omega) hkn) w := by
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
  let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_schubertIdeal K w)
  let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_schubertIdeal K w)
  let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_schubertIdeal K w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w)
  rw [← domainOpen_gradedVal_eq_gitSemistableOpens hk (isHomogeneous_schubertIdeal K w)]
  exact nonempty_schubertSemistable_iff hk hkn hcop w

/-- **Non-emptiness criterion for the semistable locus of an opposite Schubert variety.**
Over an infinite field `K` (`0 < k < n`, `Nat.Coprime k n`), the semistable locus of `X^v` is
nonempty if and only if `bruhatLE v v_{k,n}`. -/
theorem nonempty_oppSchubertSemistable_iff {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (v : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_oppSchubertIdeal K v)
    (Proj.domainOpen
        (((torusInvariantsSubalgebra (isHomogeneous_oppSchubertIdeal K v)).gradedVal
          (pluckerTotalGrading K k n (oppSchubertIdeal K v))).toGradedRingHom) :
        Set (Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v)))).Nonempty ↔
      bruhatLE v (minSemistableLower k n (by omega) hkn) := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_oppSchubertIdeal K v)
  have hcongr := nonempty_domainOpen_congr hk (richardsonIdeal_top_right K (le_of_lt hkn) v)
    (isHomogeneous_richardsonIdeal K v (bruhatTop k n (le_of_lt hkn)))
    (isHomogeneous_oppSchubertIdeal K v)
  have hrich := nonempty_richardsonSemistable_iff (K := K) hk hkn hcop v
    (bruhatTop k n (le_of_lt hkn))
  dsimp only at hcongr hrich
  rw [← hcongr, hrich]
  simp [le_bruhatTop (le_of_lt hkn)]

/-- Equivalent formulation of `nonempty_oppSchubertSemistable_iff` in terms of
`AlgebraicGeometry.gitSemistableOpens`. -/
theorem nonempty_oppSchubert_gitSemistableOpens_iff {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (v : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_oppSchubertIdeal K v)
    let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_oppSchubertIdeal K v)
    let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_oppSchubertIdeal K v)
    (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus K n)
        (pluckerTotalGrading K k n (oppSchubertIdeal K v)) :
        Set (Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v)))).Nonempty ↔
      bruhatLE v (minSemistableLower k n (by omega) hkn) := by
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_oppSchubertIdeal K v)
  let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_oppSchubertIdeal K v)
  let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_oppSchubertIdeal K v)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_oppSchubertIdeal K v)
  rw [← domainOpen_gradedVal_eq_gitSemistableOpens hk (isHomogeneous_oppSchubertIdeal K v)]
  exact nonempty_oppSchubertSemistable_iff hk hkn hcop v

/-- Criterion for a Richardson subvariety `X_{v'}^{w'} ⊆ X_v^w` (`v ≤ v'`, `w' ≤ w`) to intersect
the semistable locus of `X_v^w`. -/
theorem exists_richardson_semistable_with_subvariety_iff {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {v v' w' w : Set.powersetCard (Fin n) k} (hv : bruhatLE v v') (hw : bruhatLE w' w) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
    (∃ x ∈ (Proj.domainOpen
          (((torusInvariantsSubalgebra (isHomogeneous_richardsonIdeal K v w)).gradedVal
            (pluckerTotalGrading K k n (richardsonIdeal K v w))).toGradedRingHom) :
          Set (Proj (pluckerTotalGrading K k n (richardsonIdeal K v w)))),
        ∀ I : Set.powersetCard (Fin n) k, ¬ (bruhatLE v' I ∧ bruhatLE I w') →
          Ideal.Quotient.mk (richardsonIdeal K v w) (MvPolynomial.X I) ∈
            x.asHomogeneousIdeal) ↔
      bruhatLE v' (minSemistableLower k n (by omega) hkn) ∧
        bruhatLE (minSemistableUpper k n (by omega) hkn) w' := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
  constructor
  · rintro ⟨x, hx, hvan⟩
    obtain ⟨m, hm, f, hbal, hnotMem⟩ :=
      exists_balanced_family_of_mem_domainOpen hk hkn hcop
        (isHomogeneous_richardsonIdeal K v w) x hx
    refine bruhatLE_of_balanced_family (by omega) hkn hcop hm f hbal fun r ↦ ?_
    by_contra hnot
    exact hnotMem r (hvan (f r) hnot)
  · rintro ⟨hv', hw'⟩
    obtain ⟨x, hx, hvan⟩ := exists_richardson_semistable_point_vanishing_outside_min_interval
      (K := K) hk hkn hcop (bruhatLE_trans hv hv') (bruhatLE_trans hw' hw)
    refine ⟨x, hx, fun I hI ↦ hvan I fun ⟨h1, h2⟩ ↦
      hI ⟨bruhatLE_trans hv' h1, bruhatLE_trans h2 hw'⟩⟩

/-- Equivalent formulation of `exists_richardson_semistable_with_subvariety_iff` in terms of
`AlgebraicGeometry.gitSemistableOpens`. -/
theorem exists_richardson_gitSemistable_with_subvariety_iff {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {v v' w' w : Set.powersetCard (Fin n) k} (hv : bruhatLE v v') (hw : bruhatLE w' w) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_richardsonIdeal K v w)
    let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_richardsonIdeal K v w)
    let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_richardsonIdeal K v w)
    (∃ x ∈ (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus K n)
          (pluckerTotalGrading K k n (richardsonIdeal K v w)) :
          Set (Proj (pluckerTotalGrading K k n (richardsonIdeal K v w)))),
        ∀ I : Set.powersetCard (Fin n) k, ¬ (bruhatLE v' I ∧ bruhatLE I w') →
          Ideal.Quotient.mk (richardsonIdeal K v w) (MvPolynomial.X I) ∈
            x.asHomogeneousIdeal) ↔
      bruhatLE v' (minSemistableLower k n (by omega) hkn) ∧
        bruhatLE (minSemistableUpper k n (by omega) hkn) w' := by
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
  let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_richardsonIdeal K v w)
  let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_richardsonIdeal K v w)
  let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_richardsonIdeal K v w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
  rw [← domainOpen_gradedVal_eq_gitSemistableOpens hk (isHomogeneous_richardsonIdeal K v w)]
  exact exists_richardson_semistable_with_subvariety_iff hk hkn hcop hv hw

/-- Criterion for a Schubert subvariety `X(w') ⊆ X(w)` (`w' ≤ w`) to intersect the semistable
locus of `X(w)`. -/
theorem exists_schubert_semistable_with_subvariety_iff {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {w' w : Set.powersetCard (Fin n) k} (hw : bruhatLE w' w) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w)
    (∃ x ∈ (Proj.domainOpen
          (((torusInvariantsSubalgebra (isHomogeneous_schubertIdeal K w)).gradedVal
            (pluckerTotalGrading K k n (schubertIdeal K w))).toGradedRingHom) :
          Set (Proj (pluckerTotalGrading K k n (schubertIdeal K w)))),
        ∀ I : Set.powersetCard (Fin n) k, ¬ bruhatLE I w' →
          Ideal.Quotient.mk (schubertIdeal K w) (MvPolynomial.X I) ∈ x.asHomogeneousIdeal) ↔
      bruhatLE (minSemistableUpper k n (by omega) hkn) w' := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w)
  have hcongr := exists_domainOpen_vanishing_congr hk (richardsonIdeal_bot_left K (le_of_lt hkn) w)
    (isHomogeneous_richardsonIdeal K (bruhatBot k n (le_of_lt hkn)) w)
    (isHomogeneous_schubertIdeal K w) (fun I ↦ ¬ bruhatLE I w')
  have hrich := exists_richardson_semistable_with_subvariety_iff (K := K) hk hkn hcop
    (bruhatLE_refl (bruhatBot k n (le_of_lt hkn))) hw
  dsimp only at hcongr hrich
  refine hcongr.symm.trans (Iff.trans ?_ (hrich.trans (by simp [bruhatBot_le (le_of_lt hkn)])))
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ forall_congr' fun I ↦
    imp_congr_left ?_
  simp [bruhatBot_le (le_of_lt hkn)]

/-- Equivalent formulation of `exists_schubert_semistable_with_subvariety_iff` in terms of
`AlgebraicGeometry.gitSemistableOpens`. -/
theorem exists_schubert_gitSemistable_with_subvariety_iff {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {w' w : Set.powersetCard (Fin n) k} (hw : bruhatLE w' w) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_schubertIdeal K w)
    let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_schubertIdeal K w)
    let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_schubertIdeal K w)
    (∃ x ∈ (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus K n)
          (pluckerTotalGrading K k n (schubertIdeal K w)) :
          Set (Proj (pluckerTotalGrading K k n (schubertIdeal K w)))),
        ∀ I : Set.powersetCard (Fin n) k, ¬ bruhatLE I w' →
          Ideal.Quotient.mk (schubertIdeal K w) (MvPolynomial.X I) ∈ x.asHomogeneousIdeal) ↔
      bruhatLE (minSemistableUpper k n (by omega) hkn) w' := by
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
  let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_schubertIdeal K w)
  let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_schubertIdeal K w)
  let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_schubertIdeal K w)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w)
  rw [← domainOpen_gradedVal_eq_gitSemistableOpens hk (isHomogeneous_schubertIdeal K w)]
  exact exists_schubert_semistable_with_subvariety_iff hk hkn hcop hw

/-- Criterion for an opposite Schubert subvariety `X^{v'} ⊆ X^v` (`v ≤ v'`) to intersect the
semistable locus of `X^v`. -/
theorem exists_oppSchubert_semistable_with_subvariety_iff {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {v v' : Set.powersetCard (Fin n) k} (hv : bruhatLE v v') :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_oppSchubertIdeal K v)
    (∃ x ∈ (Proj.domainOpen
          (((torusInvariantsSubalgebra (isHomogeneous_oppSchubertIdeal K v)).gradedVal
            (pluckerTotalGrading K k n (oppSchubertIdeal K v))).toGradedRingHom) :
          Set (Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v)))),
        ∀ I : Set.powersetCard (Fin n) k, ¬ bruhatLE v' I →
          Ideal.Quotient.mk (oppSchubertIdeal K v) (MvPolynomial.X I) ∈ x.asHomogeneousIdeal) ↔
      bruhatLE v' (minSemistableLower k n (by omega) hkn) := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_oppSchubertIdeal K v)
  have hcongr := exists_domainOpen_vanishing_congr hk (richardsonIdeal_top_right K (le_of_lt hkn) v)
    (isHomogeneous_richardsonIdeal K v (bruhatTop k n (le_of_lt hkn)))
    (isHomogeneous_oppSchubertIdeal K v) (fun I ↦ ¬ bruhatLE v' I)
  have hrich := exists_richardson_semistable_with_subvariety_iff (K := K) hk hkn hcop hv
    (bruhatLE_refl (bruhatTop k n (le_of_lt hkn)))
  dsimp only at hcongr hrich
  refine hcongr.symm.trans (Iff.trans ?_ (hrich.trans (by simp [le_bruhatTop (le_of_lt hkn)])))
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ forall_congr' fun I ↦
    imp_congr_left ?_
  simp [le_bruhatTop (le_of_lt hkn)]

/-- Equivalent formulation of `exists_oppSchubert_semistable_with_subvariety_iff` in terms of
`AlgebraicGeometry.gitSemistableOpens`. -/
theorem exists_oppSchubert_gitSemistable_with_subvariety_iff {K : Type u} [Field K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    {v v' : Set.powersetCard (Fin n) k} (hv : bruhatLE v v') :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_oppSchubertIdeal K v)
    let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_oppSchubertIdeal K v)
    let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_oppSchubertIdeal K v)
    (∃ x ∈ (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus K n)
          (pluckerTotalGrading K k n (oppSchubertIdeal K v)) :
          Set (Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v)))),
        ∀ I : Set.powersetCard (Fin n) k, ¬ bruhatLE v' I →
          Ideal.Quotient.mk (oppSchubertIdeal K v) (MvPolynomial.X I) ∈ x.asHomogeneousIdeal) ↔
      bruhatLE v' (minSemistableLower k n (by omega) hkn) := by
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_oppSchubertIdeal K v)
  let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_oppSchubertIdeal K v)
  let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_oppSchubertIdeal K v)
  let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_oppSchubertIdeal K v)
  rw [← domainOpen_gradedVal_eq_gitSemistableOpens hk (isHomogeneous_oppSchubertIdeal K v)]
  exact exists_oppSchubert_semistable_with_subvariety_iff hk hkn hcop hv

end SemistableNonEmptiness

/-! ### 3. Torus-Quotient Smoothness Criterion for Richardson and Schubert Varieties -/

section SmoothnessSpecializations

/-- **Smoothness criterion for the torus GIT quotient of a Richardson variety.**
Over an infinite perfect field `K` (`0 < k < n`, `Nat.Coprime k n`), the torus GIT quotient of
`X_v^w` is smooth over `Spec K` iff every semistable point of `X_v^w` lies in its regular locus. -/
theorem smooth_richardsonTorusQuotient_iff_semistable_subset_regularLocus
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (v w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
    let 𝒜 := pluckerTotalGrading K k n (richardsonIdeal K v w)
    let AT := torusInvariantsSubalgebra (isHomogeneous_richardsonIdeal K v w)
    Smooth (torusQuotientToSpec hk (isHomogeneous_richardsonIdeal K v w)) ↔
      (Proj.domainOpen (AT.gradedVal 𝒜).toGradedRingHom : Set (Proj 𝒜)) ⊆
        (Proj 𝒜).regularLocus :=
  smooth_torusQuotient_iff_semistable_subset_regularLocus hk hkn hcop
    (isHomogeneous_richardsonIdeal K v w) (pluckerIdealNat_le_richardsonIdeal K v w)

/-- Equivalent formulation of `smooth_richardsonTorusQuotient_iff_semistable_subset_regularLocus`
in terms of `AlgebraicGeometry.gitSemistableOpens`. -/
theorem smooth_richardsonTorusQuotient_iff_gitSemistableOpens_subset_regularLocus
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (v w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_richardsonIdeal K v w)
    let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_richardsonIdeal K v w)
    let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_richardsonIdeal K v w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_richardsonIdeal K v w)
    Smooth (torusQuotientToSpec hk (isHomogeneous_richardsonIdeal K v w)) ↔
      (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus K n)
          (pluckerTotalGrading K k n (richardsonIdeal K v w)) :
          Set (Proj (pluckerTotalGrading K k n (richardsonIdeal K v w)))) ⊆
        (Proj (pluckerTotalGrading K k n (richardsonIdeal K v w))).regularLocus :=
  smooth_torusQuotient_iff_gitSemistableOpens_subset_regularLocus hk hkn hcop
    (isHomogeneous_richardsonIdeal K v w) (pluckerIdealNat_le_richardsonIdeal K v w)

/-- **Smoothness criterion for the torus GIT quotient of a Schubert variety.**
Over an infinite perfect field `K` (`0 < k < n`, `Nat.Coprime k n`), the torus GIT quotient of
`X(w)` is smooth over `Spec K` iff every semistable point of `X(w)` lies in its regular locus. -/
theorem smooth_schubertTorusQuotient_iff_semistable_subset_regularLocus
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w)
    let 𝒜 := pluckerTotalGrading K k n (schubertIdeal K w)
    let AT := torusInvariantsSubalgebra (isHomogeneous_schubertIdeal K w)
    Smooth (torusQuotientToSpec hk (isHomogeneous_schubertIdeal K w)) ↔
      (Proj.domainOpen (AT.gradedVal 𝒜).toGradedRingHom : Set (Proj 𝒜)) ⊆
        (Proj 𝒜).regularLocus :=
  smooth_torusQuotient_iff_semistable_subset_regularLocus hk hkn hcop
    (isHomogeneous_schubertIdeal K w) (pluckerIdealNat_le_schubertIdeal K w)

/-- Equivalent formulation of `smooth_schubertTorusQuotient_iff_semistable_subset_regularLocus` in
terms of `AlgebraicGeometry.gitSemistableOpens`. -/
theorem smooth_schubertTorusQuotient_iff_gitSemistableOpens_subset_regularLocus
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K w)
    let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_schubertIdeal K w)
    let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_schubertIdeal K w)
    let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_schubertIdeal K w)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_schubertIdeal K w)
    Smooth (torusQuotientToSpec hk (isHomogeneous_schubertIdeal K w)) ↔
      (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus K n)
          (pluckerTotalGrading K k n (schubertIdeal K w)) :
          Set (Proj (pluckerTotalGrading K k n (schubertIdeal K w)))) ⊆
        (Proj (pluckerTotalGrading K k n (schubertIdeal K w))).regularLocus :=
  smooth_torusQuotient_iff_gitSemistableOpens_subset_regularLocus hk hkn hcop
    (isHomogeneous_schubertIdeal K w) (pluckerIdealNat_le_schubertIdeal K w)

/-- **Smoothness criterion for the torus GIT quotient of an opposite Schubert variety.**
Over an infinite perfect field `K` (`0 < k < n`, `Nat.Coprime k n`), the torus GIT quotient of
`X^v` is smooth over `Spec K` iff every semistable point of `X^v` lies in its regular locus. -/
theorem smooth_oppSchubertTorusQuotient_iff_semistable_subset_regularLocus
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (v : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_oppSchubertIdeal K v)
    let 𝒜 := pluckerTotalGrading K k n (oppSchubertIdeal K v)
    let AT := torusInvariantsSubalgebra (isHomogeneous_oppSchubertIdeal K v)
    Smooth (torusQuotientToSpec hk (isHomogeneous_oppSchubertIdeal K v)) ↔
      (Proj.domainOpen (AT.gradedVal 𝒜).toGradedRingHom : Set (Proj 𝒜)) ⊆
        (Proj 𝒜).regularLocus :=
  smooth_torusQuotient_iff_semistable_subset_regularLocus hk hkn hcop
    (isHomogeneous_oppSchubertIdeal K v) (pluckerIdealNat_le_oppSchubertIdeal K v)

/-- Equivalent formulation of `smooth_oppSchubertTorusQuotient_iff_semistable_subset_regularLocus`
in terms of `AlgebraicGeometry.gitSemistableOpens`. -/
theorem smooth_oppSchubertTorusQuotient_iff_gitSemistableOpens_subset_regularLocus
    {K : Type u} [Field K] [PerfectField K] [Infinite K]
    {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hcop : Nat.Coprime k n)
    (v : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    let _ := mulSemiringActionSLDiagTorusQuotient (isHomogeneous_oppSchubertIdeal K v)
    let _ := smulCommClassSLDiagTorusQuotient (isHomogeneous_oppSchubertIdeal K v)
    let _ := isGradedMulSemiringAction_quotient_totalDegree (isHomogeneous_oppSchubertIdeal K v)
    let _ := gradedAlgebraTorusInvariants hk (isHomogeneous_oppSchubertIdeal K v)
    Smooth (torusQuotientToSpec hk (isHomogeneous_oppSchubertIdeal K v)) ↔
      (AlgebraicGeometry.gitSemistableOpens (SLDiagTorus K n)
          (pluckerTotalGrading K k n (oppSchubertIdeal K v)) :
          Set (Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v)))) ⊆
        (Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v))).regularLocus :=
  smooth_torusQuotient_iff_gitSemistableOpens_subset_regularLocus hk hkn hcop
    (isHomogeneous_oppSchubertIdeal K v) (pluckerIdealNat_le_oppSchubertIdeal K v)

end SmoothnessSpecializations

end Papers.arxiv_2112_08036
