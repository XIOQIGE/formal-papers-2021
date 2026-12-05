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
public import Papers.arxiv_2112_08036.ChartMatrices
public import Papers.arxiv_2112_08036.TorusAction
public import PaperLib.AlgebraicGeometry.RegularLocus.Morphism
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.GradedAlgebra.Quotient

/-!
# Homogeneous Ideals of Schubert, Opposite Schubert, and Richardson Varieties

Homogeneous defining ideals in the Plücker polynomial ring `K[p_I]` for Grassmannian Schubert
varieties `X(w)`, opposite Schubert varieties `X^v`, and Richardson varieties `X_v^w`, together
with banded-matrix Plücker vanishing, `T`-fixed point ideals, the `Proj` non-emptiness and Bruhat
inclusion criteria, and longest-element duality `dualIdx` on Plücker coordinate rings and `Proj`.

## Main declarations

- `schubertIdeal`, `oppSchubertIdeal`, `richardsonIdeal`: homogeneous defining ideals of `X(w)`,
  `X^v`, and `X_v^w` inside `MvPolynomial (Set.powersetCard (Fin n) k) K`, their lattice and
  homogeneity properties (`richardsonIdeal_eq_sup`, `isHomogeneous_richardsonIdeal`,
  `schubertIdeal_anti`, `oppSchubertIdeal_mono`, `richardsonIdeal_le_of_bruhatLE`).
- `plucker_eq_zero_of_upper_zero_band`, `plucker_eq_zero_of_lower_zero_band`: combinatorial
  determinant vanishing for banded matrices.
- `plucker_selectorMat`, `tFixedPointIdeal`, `X_mem_tFixedPointIdeal_iff`,
  `richardsonIdeal_le_tFixedPointIdeal_iff`, `nonempty_proj_richardsonIdeal_iff`,
  `richardsonIdeal_le_richardsonIdeal_iff`: `T`-fixed point ideals, `Proj` non-emptiness iff
  `bruhatLE v w`, and ideal inclusion criterion.
- `dualPluckerAlgEquiv`, `map_pluckerIdealNat_dualPluckerAlgEquiv`,
  `map_oppSchubertIdeal_dualPluckerAlgEquiv`, `map_schubertIdeal_dualPluckerAlgEquiv`,
  `map_richardsonIdeal_dualPluckerAlgEquiv`, `dualOppSchubertGradedEquiv`,
  `oppSchubertProjIsoSchubert`: longest-element duality on Plücker rings and `Proj`, preserving
  `Scheme.regularLocus` and transferring Schubert/opposite-Schubert vanishing loci.

## Source correspondence

- Sarjick Bakshi, *Smooth torus quotients of Richardson varieties in the Grassmannian*
  (`arXiv:2112.08036`): homogeneous Plücker ideals of Schubert, opposite Schubert, and Richardson
  varieties, `T`-fixed points, Bruhat order containment, and longest-element duality `X^v ≅ X(v')`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08036

open AlgebraicGeometry CategoryTheory MvPolynomial Module.Grassmannian
open scoped BigOperators

universe u

/-! ### 1. Homogeneous Ideals of Schubert, Opposite Schubert, and Richardson Varieties -/

section HomogeneousIdeals

variable (K : Type u) [CommRing K] {k n : ℕ}

/-- Homogeneous defining ideal of the Schubert variety `X(w)` in the Plücker ring `K[p_I]`. -/
noncomputable def schubertIdeal (w : Set.powersetCard (Fin n) k) :
    Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K) :=
  pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' {I | ¬ bruhatLE I w})

/-- Definitional formula for `schubertIdeal`. -/
theorem schubertIdeal_def (w : Set.powersetCard (Fin n) k) :
    schubertIdeal K w =
      pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' {I | ¬ bruhatLE I w}) := by
  rw [schubertIdeal]

/-- Homogeneous defining ideal of the opposite Schubert variety `X^v` in `K[p_I]`. -/
noncomputable def oppSchubertIdeal (v : Set.powersetCard (Fin n) k) :
    Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K) :=
  pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' {I | ¬ bruhatLE v I})

/-- Definitional formula for `oppSchubertIdeal`. -/
theorem oppSchubertIdeal_def (v : Set.powersetCard (Fin n) k) :
    oppSchubertIdeal K v =
      pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' {I | ¬ bruhatLE v I}) := by
  rw [oppSchubertIdeal]

/-- Homogeneous defining ideal of the Richardson variety `X_v^w = X(w) ∩ X^v` in `K[p_I]`. -/
noncomputable def richardsonIdeal (v w : Set.powersetCard (Fin n) k) :
    Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K) :=
  pluckerIdealNat K n k ⊔ Ideal.span (MvPolynomial.X '' {I | ¬ (bruhatLE v I ∧ bruhatLE I w)})

/-- Definitional formula for `richardsonIdeal`. -/
theorem richardsonIdeal_def (v w : Set.powersetCard (Fin n) k) :
    richardsonIdeal K v w =
      pluckerIdealNat K n k ⊔
        Ideal.span (MvPolynomial.X '' {I | ¬ (bruhatLE v I ∧ bruhatLE I w)}) := by
  rw [richardsonIdeal]

/-- The Richardson ideal is the join of the Schubert and opposite Schubert ideals. -/
theorem richardsonIdeal_eq_sup (v w : Set.powersetCard (Fin n) k) :
    richardsonIdeal K v w = schubertIdeal K w ⊔ oppSchubertIdeal K v := by
  have hset : {I : Set.powersetCard (Fin n) k | ¬ (bruhatLE v I ∧ bruhatLE I w)} =
      {I | ¬ bruhatLE I w} ∪ {I | ¬ bruhatLE v I} := by
    ext I; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
  rw [richardsonIdeal_def, schubertIdeal_def, oppSchubertIdeal_def, hset, Set.image_union,
    Ideal.span_union, sup_sup_sup_comm, sup_idem]

/-- At the Bruhat minimum `bruhatBot`, `richardsonIdeal` reduces to `schubertIdeal`. -/
theorem richardsonIdeal_bot_left (hkn : k ≤ n) (w : Set.powersetCard (Fin n) k) :
    richardsonIdeal K (bruhatBot k n hkn) w = schubertIdeal K w := by
  rw [richardsonIdeal_def, schubertIdeal_def]
  congr 3
  ext I
  simp [bruhatBot_le hkn I]

/-- At the Bruhat maximum `bruhatTop`, `richardsonIdeal` reduces to `oppSchubertIdeal`. -/
theorem richardsonIdeal_top_right (hkn : k ≤ n) (v : Set.powersetCard (Fin n) k) :
    richardsonIdeal K v (bruhatTop k n hkn) = oppSchubertIdeal K v := by
  rw [richardsonIdeal_def, oppSchubertIdeal_def]
  congr 3
  ext I
  simp [le_bruhatTop hkn I]

/-- The universal Plücker ideal is contained in `schubertIdeal K w`. -/
theorem pluckerIdealNat_le_schubertIdeal (w : Set.powersetCard (Fin n) k) :
    pluckerIdealNat K n k ≤ schubertIdeal K w := by
  rw [schubertIdeal_def]; exact le_sup_left

/-- The universal Plücker ideal is contained in `oppSchubertIdeal K v`. -/
theorem pluckerIdealNat_le_oppSchubertIdeal (v : Set.powersetCard (Fin n) k) :
    pluckerIdealNat K n k ≤ oppSchubertIdeal K v := by
  rw [oppSchubertIdeal_def]; exact le_sup_left

/-- The universal Plücker ideal is contained in `richardsonIdeal K v w`. -/
theorem pluckerIdealNat_le_richardsonIdeal (v w : Set.powersetCard (Fin n) k) :
    pluckerIdealNat K n k ≤ richardsonIdeal K v w := by
  rw [richardsonIdeal_def]; exact le_sup_left

/-- `schubertIdeal K w` is homogeneous with respect to the torus-weight grading. -/
theorem isHomogeneous_schubertIdeal (w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraTorusWeightSubmodule K k n
    (schubertIdeal K w).IsHomogeneous (torusWeightSubmodule K k n) := by
  rw [schubertIdeal_def]
  exact (isHomogeneous_pluckerIdealNat_sup_span_X K n k _).2

/-- `oppSchubertIdeal K v` is homogeneous with respect to the torus-weight grading. -/
theorem isHomogeneous_oppSchubertIdeal (v : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraTorusWeightSubmodule K k n
    (oppSchubertIdeal K v).IsHomogeneous (torusWeightSubmodule K k n) := by
  rw [oppSchubertIdeal_def]
  exact (isHomogeneous_pluckerIdealNat_sup_span_X K n k _).2

/-- `richardsonIdeal K v w` is homogeneous with respect to the torus-weight grading. -/
theorem isHomogeneous_richardsonIdeal (v w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraTorusWeightSubmodule K k n
    (richardsonIdeal K v w).IsHomogeneous (torusWeightSubmodule K k n) := by
  rw [richardsonIdeal_def]
  exact (isHomogeneous_pluckerIdealNat_sup_span_X K n k _).2

/-- `schubertIdeal` is antitone in Bruhat order:
`w₁ ≤ w₂ → schubertIdeal K w₂ ≤ schubertIdeal K w₁`. -/
theorem schubertIdeal_anti {w₁ w₂ : Set.powersetCard (Fin n) k} (h : bruhatLE w₁ w₂) :
    schubertIdeal K w₂ ≤ schubertIdeal K w₁ := by
  rw [schubertIdeal_def, schubertIdeal_def]
  have hsub : {I : Set.powersetCard (Fin n) k | ¬ bruhatLE I w₂} ⊆ {I | ¬ bruhatLE I w₁} :=
    fun _ hI hIw₁ ↦ hI (bruhatLE_trans hIw₁ h)
  exact sup_le_sup_left (Ideal.span_mono (Set.image_mono hsub)) _

/-- `oppSchubertIdeal` is monotone in Bruhat order:
`v₁ ≤ v₂ → oppSchubertIdeal K v₁ ≤ oppSchubertIdeal K v₂`. -/
theorem oppSchubertIdeal_mono {v₁ v₂ : Set.powersetCard (Fin n) k} (h : bruhatLE v₁ v₂) :
    oppSchubertIdeal K v₁ ≤ oppSchubertIdeal K v₂ := by
  rw [oppSchubertIdeal_def, oppSchubertIdeal_def]
  have hsub : {I : Set.powersetCard (Fin n) k | ¬ bruhatLE v₁ I} ⊆ {I | ¬ bruhatLE v₂ I} :=
    fun _ hI hv₂I ↦ hI (bruhatLE_trans h hv₂I)
  exact sup_le_sup_left (Ideal.span_mono (Set.image_mono hsub)) _

/-- `richardsonIdeal` reverses interval inclusion: if `[v₁, w₁] ⊆ [v₂, w₂]`, then
`richardsonIdeal K v₂ w₂ ≤ richardsonIdeal K v₁ w₁`. -/
theorem richardsonIdeal_le_of_bruhatLE {v₁ v₂ w₁ w₂ : Set.powersetCard (Fin n) k}
    (hv : bruhatLE v₂ v₁) (hw : bruhatLE w₁ w₂) :
    richardsonIdeal K v₂ w₂ ≤ richardsonIdeal K v₁ w₁ := by
  rw [richardsonIdeal_eq_sup, richardsonIdeal_eq_sup]
  exact sup_le_sup (schubertIdeal_anti K hw) (oppSchubertIdeal_mono K hv)

end HomogeneousIdeals

/-! ### 2. Banded-Matrix Plücker Vanishing -/

section BandedVanishing

/-- Pigeonhole lemma on `Fin k`: for any permutation `τ` and index `t`, there exists `s ≤ t`
with `t ≤ τ s`. -/
private theorem exists_le_le_perm {k : ℕ} (τ : Equiv.Perm (Fin k)) (t : Fin k) :
    ∃ s : Fin k, s ≤ t ∧ t ≤ τ s := by
  by_contra hall
  push Not at hall
  have hsub : (Finset.Iic t).image τ ⊆ Finset.Iio t := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
    exact Finset.mem_Iio.mpr (hall s (Finset.mem_Iic.mp hs))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ τ.injective, Fin.card_Iic, Fin.card_Iio] at hcard
  omega

/-- Upper-band vanishing: if `M s q = 0` whenever `idxFin w s < q`, then every Plücker minor
`TauCeti.plucker M.row I` with `¬ bruhatLE I w` vanishes. -/
theorem plucker_eq_zero_of_upper_zero_band {R : Type*} [CommRing R] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) R) (w : Set.powersetCard (Fin n) k)
    (hM : ∀ (s : Fin k) (q : Fin n), idxFin w s < q → M s q = 0)
    (I : Set.powersetCard (Fin n) k) (hI : ¬ bruhatLE I w) :
    TauCeti.plucker M.row I = 0 := by
  have ⟨t, ht⟩ : ∃ t : Fin k, idxFin w t < idxFin I t := by
    by_contra hall
    push Not at hall
    exact hI ((bruhatLE_def I w).mpr hall)
  rw [TauCeti.plucker_apply, Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  obtain ⟨s, hst, htσ⟩ := exists_le_le_perm σ.symm t
  have hlt : idxFin w s < idxFin I (σ.symm s) :=
    lt_of_le_of_lt ((idxFin_le_idxFin_iff w s t).mpr hst)
      (lt_of_lt_of_le ht ((idxFin_le_idxFin_iff I t (σ.symm s)).mpr htσ))
  have hzero : ∏ i : Fin k,
      (Matrix.of fun r c ↦ M.row r (Set.powersetCard.ofFinEmbEquiv.symm I c)) (σ i) i = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm s)) ?_
    simp only [Matrix.of_apply, Matrix.row_apply, Equiv.apply_symm_apply, ← idxFin_def]
    exact hM s (idxFin I (σ.symm s)) hlt
  rw [hzero, mul_zero]

/-- Lower-band vanishing: if `M s q = 0` whenever `q < idxFin v s`, then every Plücker minor
`TauCeti.plucker M.row I` with `¬ bruhatLE v I` vanishes. -/
theorem plucker_eq_zero_of_lower_zero_band {R : Type*} [CommRing R] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) R) (v : Set.powersetCard (Fin n) k)
    (hM : ∀ (s : Fin k) (q : Fin n), q < idxFin v s → M s q = 0)
    (I : Set.powersetCard (Fin n) k) (hI : ¬ bruhatLE v I) :
    TauCeti.plucker M.row I = 0 := by
  have ⟨t, ht⟩ : ∃ t : Fin k, idxFin I t < idxFin v t := by
    by_contra hall
    push Not at hall
    exact hI ((bruhatLE_def v I).mpr hall)
  rw [TauCeti.plucker_apply, Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  obtain ⟨s, hst, htσ⟩ := exists_le_le_perm σ t
  have hlt : idxFin I s < idxFin v (σ s) :=
    lt_of_le_of_lt ((idxFin_le_idxFin_iff I s t).mpr hst)
      (lt_of_lt_of_le ht ((idxFin_le_idxFin_iff v t (σ s)).mpr htσ))
  have hzero : ∏ i : Fin k,
      (Matrix.of fun r c ↦ M.row r (Set.powersetCard.ofFinEmbEquiv.symm I c)) (σ i) i = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
    simp only [Matrix.of_apply, Matrix.row_apply, ← idxFin_def]
    exact hM (σ s) (idxFin I s) hlt
  rw [hzero, mul_zero]

end BandedVanishing

/-! ### 3. `T`-Fixed Points, Non-Emptiness, and Inclusion Criterion -/

section TFixedPoints

/-- Plücker coordinates of the selector matrix `selectorMat I R`: `1` at `I` and `0` elsewhere. -/
theorem plucker_selectorMat (R : Type*) [CommRing R] {k n : ℕ}
    (I J : Set.powersetCard (Fin n) k) :
    TauCeti.plucker (selectorMat I R).row J = if J = I then 1 else 0 := by
  rw [TauCeti.plucker_apply]
  split_ifs with hJI
  · rcases hJI with rfl
    have hmat : Matrix.of (fun i j : Fin k ↦
        (selectorMat J R).row i (Set.powersetCard.ofFinEmbEquiv.symm J j)) = 1 := by
      ext i j
      simp [Matrix.of_apply, Matrix.row_apply, selectorMat_def, Matrix.one_apply,
        (Set.powersetCard.ofFinEmbEquiv.symm J).injective.eq_iff]
    rw [hmat, Matrix.det_one]
  · have ⟨t, ht⟩ : ∃ t : Fin k, idxFin J t ∉ (I : Finset (Fin n)) := by
      by_contra hall
      push Not at hall
      have hsub : (J : Finset (Fin n)) ⊆ (I : Finset (Fin n)) := fun x hx ↦ by
        obtain ⟨t, rfl⟩ := (mem_iff_exists_idxFin J x).mp hx
        exact hall t
      have heq : (J : Finset (Fin n)) = (I : Finset (Fin n)) :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [Set.powersetCard.card_eq J, Set.powersetCard.card_eq I])
      exact hJI (Subtype.ext heq)
    refine Matrix.det_eq_zero_of_column_eq_zero t fun s ↦ ?_
    simp only [Matrix.of_apply, Matrix.row_apply, selectorMat_def, ← idxFin_def]
    have hne : idxFin I s ≠ idxFin J t := fun h ↦ ht (h ▸ idxFin_mem I s)
    simp [hne]

/-- The affine ideal of the `T`-fixed point `e_I` in the Plücker polynomial ring, defined as the
kernel of evaluation at the Plücker coordinates of `selectorMat I K`. -/
noncomputable def tFixedPointIdeal (K : Type u) [CommRing K] {k n : ℕ}
    (I : Set.powersetCard (Fin n) k) :
    Ideal (MvPolynomial (Set.powersetCard (Fin n) k) K) :=
  RingHom.ker (MvPolynomial.aeval (TauCeti.plucker (selectorMat I K).row)).toRingHom

/-- Definitional formula for `tFixedPointIdeal`. -/
theorem tFixedPointIdeal_def (K : Type u) [CommRing K] {k n : ℕ}
    (I : Set.powersetCard (Fin n) k) :
    tFixedPointIdeal K I =
      RingHom.ker (MvPolynomial.aeval (TauCeti.plucker (selectorMat I K).row)).toRingHom := by
  rw [tFixedPointIdeal]

/-- Membership of a Plücker variable in `tFixedPointIdeal K I`: `X J ∈ tFixedPointIdeal K I` iff
`J ≠ I`. -/
@[simp, grind =]
theorem X_mem_tFixedPointIdeal_iff (K : Type u) [CommRing K] [Nontrivial K] {k n : ℕ}
    (I J : Set.powersetCard (Fin n) k) :
    (MvPolynomial.X J : MvPolynomial (Set.powersetCard (Fin n) k) K) ∈ tFixedPointIdeal K I ↔
      J ≠ I := by
  rw [tFixedPointIdeal_def, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X, plucker_selectorMat]
  split_ifs with h <;> simp [h]

/-- The universal Plücker ideal vanishes at every `T`-fixed point `e_I`. -/
theorem pluckerIdealNat_le_tFixedPointIdeal (K : Type u) [CommRing K] {k n : ℕ}
    (I : Set.powersetCard (Fin n) k) :
    pluckerIdealNat K n k ≤ tFixedPointIdeal K I := by
  rw [tFixedPointIdeal_def]
  cases k with
  | zero => rw [pluckerIdealNat_zero]; exact bot_le
  | succ m =>
    rw [pluckerIdealNat_succ]
    exact Module.Grassmannian.pluckerIdeal_le_ker_aeval_plucker (selectorMat I K).row

/-- A `T`-fixed point `e_I` lies in `X_v^w` iff `v ≤ I ≤ w` in Bruhat order. -/
theorem richardsonIdeal_le_tFixedPointIdeal_iff (K : Type u) [CommRing K] [Nontrivial K] {k n : ℕ}
    (v w I : Set.powersetCard (Fin n) k) :
    richardsonIdeal K v w ≤ tFixedPointIdeal K I ↔ bruhatLE v I ∧ bruhatLE I w := by
  rw [richardsonIdeal_def, sup_le_iff, Ideal.span_le]
  constructor
  · rintro ⟨-, hspan⟩
    by_contra hnot
    have hmem : (MvPolynomial.X I : MvPolynomial (Set.powersetCard (Fin n) k) K) ∈
        tFixedPointIdeal K I := hspan ⟨I, hnot, rfl⟩
    exact ((X_mem_tFixedPointIdeal_iff K I I).mp hmem) rfl
  · rintro hvw
    refine ⟨pluckerIdealNat_le_tFixedPointIdeal K I, ?_⟩
    rintro _ ⟨J, hJ, rfl⟩
    exact (X_mem_tFixedPointIdeal_iff K I J).mpr fun hJI ↦ hJ (hJI ▸ hvw)

/-- Helper matrix for constructing the homogeneous prime ideal of the `T`-fixed point `e_I` in
`Proj` over `Polynomial K`: row `0` of `selectorMat I (Polynomial K)` scaled by `Polynomial.X`. -/
private noncomputable def tFixedPointHomogMat (K : Type u) [CommRing K] {k n : ℕ} (hk : 0 < k)
    (I : Set.powersetCard (Fin n) k) : Matrix (Fin k) (Fin n) (Polynomial K) :=
  Matrix.diagonal (fun s : Fin k ↦ if s = ⟨0, hk⟩ then Polynomial.X else 1) *
    selectorMat I (Polynomial K)

private theorem plucker_tFixedPointHomogMat (K : Type u) [CommRing K] {k n : ℕ} (hk : 0 < k)
    (I J : Set.powersetCard (Fin n) k) :
    TauCeti.plucker (tFixedPointHomogMat K hk I).row J =
      if J = I then Polynomial.X else 0 := by
  have hrow : (tFixedPointHomogMat K hk I).row =
      fun i ↦ ∑ s : Fin k,
        (Matrix.diagonal (fun r : Fin k ↦ if r = ⟨0, hk⟩ then Polynomial.X else (1 : Polynomial K))
          i s) • (selectorMat I (Polynomial K)).row s := by
    ext i j
    simp [tFixedPointHomogMat, Matrix.mul_apply, Matrix.row_apply]
  rw [hrow, TauCeti.plucker_sum_smul, Matrix.det_diagonal, plucker_selectorMat]
  have hprod : (∏ s : Fin k, if s = ⟨0, hk⟩ then Polynomial.X else (1 : Polynomial K)) =
      Polynomial.X := by
    rw [Finset.prod_eq_single (⟨0, hk⟩ : Fin k)]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hprod]
  split_ifs <;> simp

/-- `Proj` of a Richardson variety `X_v^w` over a field `K` (`0 < k`) is nonempty iff
`bruhatLE v w`. -/
theorem nonempty_proj_richardsonIdeal_iff {K : Type u} [Field K] {k n : ℕ} (hk : 0 < k)
    (v w : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
    Nonempty (Proj (pluckerTotalGrading K k n (richardsonIdeal K v w))) ↔ bruhatLE v w := by
  classical
  dsimp only
  let _ := MvPolynomial.gradedAlgebra (σ := Set.powersetCard (Fin n) k) (R := K)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_richardsonIdeal K v w)
  let R := MvPolynomial (Set.powersetCard (Fin n) k) K
  let J := richardsonIdeal K v w
  let 𝒜 := pluckerTotalGrading K k n J
  constructor
  · rintro ⟨x⟩
    by_contra hvw
    have hX_mem : ∀ I : Set.powersetCard (Fin n) k, (MvPolynomial.X I : R) ∈ J := fun I ↦ by
      dsimp only [J]; rw [richardsonIdeal_def]
      exact Ideal.mem_sup_right
        (Ideal.subset_span ⟨I, fun ⟨h1, h2⟩ ↦ hvw (bruhatLE_trans h1 h2), rfl⟩)
    refine x.not_irrelevant_le fun a ha ↦ ?_
    have ha_zero : a = 0 := by
      rw [← DirectSum.sum_support_decompose 𝒜 a]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hm : m = 0
      · subst hm
        have h0 : (DirectSum.decompose 𝒜 a 0 : R ⧸ J) = 0 := by
          simpa [GradedRing.proj_apply] using (HomogeneousIdeal.mem_irrelevant_iff 𝒜 a).mp ha
        exact h0
      · obtain ⟨y, hy, hy_eq⟩ :=
          (TauCeti.GradedAlgebra.mem_quotientPiece_iff
            (MvPolynomial.homogeneousSubmodule _ K) J).mp
            (SetLike.coe_mem (DirectSum.decompose 𝒜 a m))
        rw [← hy_eq, Ideal.Quotient.eq_zero_iff_mem, y.as_sum]
        refine Ideal.sum_mem J fun d hd ↦ ?_
        have hdeg : Finsupp.weight 1 d = m := hy (MvPolynomial.mem_support_iff.mp hd)
        have hsupp : d.support.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
          rw [hemp, map_zero] at hdeg
          exact hm hdeg.symm
        obtain ⟨I, hI⟩ := hsupp
        obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hI)
        rw [MvPolynomial.monomial_eq, Finsupp.prod, ← Finset.mul_prod_erase d.support _ hI, he,
          pow_succ]
        exact J.mul_mem_left _ (J.mul_mem_right _ (J.mul_mem_left _ (hX_mem I)))
    rw [ha_zero]
    exact x.asHomogeneousIdeal.toIdeal.zero_mem
  · intro hvw
    let ψ : MvPolynomial (Set.powersetCard (Fin n) k) K →ₐ[K] Polynomial K :=
      MvPolynomial.aeval (TauCeti.plucker (tFixedPointHomogMat K hk v).row)
    have hJ_le : J ≤ RingHom.ker ψ.toRingHom := by
      dsimp only [J]; rw [richardsonIdeal_def, sup_le_iff, Ideal.span_le]
      refine ⟨?_, ?_⟩
      · cases k with
        | zero => omega
        | succ m =>
          rw [pluckerIdealNat_succ]
          exact Module.Grassmannian.pluckerIdeal_le_ker_aeval_plucker
            (tFixedPointHomogMat K hk v).row
      · rintro _ ⟨I, hI, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        change ψ (MvPolynomial.X I) = 0
        have hne : I ≠ v := fun hIv ↦ by subst hIv; exact hI ⟨bruhatLE_refl I, hvw⟩
        simp only [ψ, MvPolynomial.aeval_X, plucker_tFixedPointHomogMat, hne, ↓reduceIte]
    let φ : (R ⧸ J) →+* Polynomial K := Ideal.Quotient.lift J ψ.toRingHom hJ_le
    have hψ_hom : ∀ (m : ℕ) (p : MvPolynomial (Set.powersetCard (Fin n) k) K),
        p ∈ MvPolynomial.homogeneousSubmodule _ K m →
        ∃ c : K, ψ p = Polynomial.C c * Polynomial.X ^ m := by
      intro m p hp
      refine ⟨MvPolynomial.aeval (TauCeti.plucker (selectorMat v K).row) p, ?_⟩
      rw [p.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdeg : ∑ I ∈ d.support, d I = m := by
        have := hp (MvPolynomial.mem_support_iff.mp hd)
        simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum] using this
      simp only [ψ, MvPolynomial.monomial_eq, map_mul, map_finsuppProd, map_pow,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, plucker_tFixedPointHomogMat,
        plucker_selectorMat, Algebra.algebraMap_self, RingHom.id_apply, Polynomial.algebraMap_eq]
      by_cases hsupp : ∀ I ∈ d.support, I = v
      · have hprod1 : (d.prod fun I e ↦ (if I = v then Polynomial.X else (0 : Polynomial K)) ^ e) =
            Polynomial.X ^ m := by
          rw [Finsupp.prod,
            Finset.prod_congr rfl (g := fun I ↦ Polynomial.X ^ d I)
              (fun I hI ↦ by simp only [hsupp I hI, ↓reduceIte]),
            Finset.prod_pow_eq_pow_sum, hdeg]
        have hprod2 : (d.prod fun I e ↦ Polynomial.C (if I = v then (1 : K) else 0) ^ e) = 1 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_one fun I hI ↦ by simp [hsupp I hI]
        rw [hprod1, hprod2, mul_one]
      · push Not at hsupp
        obtain ⟨I, hI, hIv⟩ := hsupp
        have hdI : d I ≠ 0 := Finsupp.mem_support_iff.mp hI
        have hprod1 : (d.prod fun I e ↦ (if I = v then Polynomial.X else (0 : Polynomial K)) ^ e) =
            0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero hI (by simp [hIv, zero_pow hdI])
        have hprod2 : (d.prod fun I e ↦ Polynomial.C (if I = v then (1 : K) else 0) ^ e) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero hI (by simp [hIv, zero_pow hdI])
        rw [hprod1, hprod2, mul_zero, zero_mul]
    have hφ_hom : ∀ (m : ℕ) (a : R ⧸ J), a ∈ 𝒜 m →
        ∃ c : K, φ a = Polynomial.C c * Polynomial.X ^ m := by
      intro m a ha
      obtain ⟨y, hy, rfl⟩ :=
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff
          (MvPolynomial.homogeneousSubmodule _ K) J).mp ha
      simpa [φ] using hψ_hom m y hy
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
    have hnot_irrel : ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ ⟨RingHom.ker φ, hker_hom⟩ := by
      intro hle
      have hXv_mem : Ideal.Quotient.mk J (MvPolynomial.X v : R) ∈
          HomogeneousIdeal.irrelevant 𝒜 := by
        rw [HomogeneousIdeal.mem_irrelevant_iff]
        have h1 : Ideal.Quotient.mk J (MvPolynomial.X v : R) ∈ 𝒜 1 :=
          TauCeti.GradedAlgebra.mk_mem_quotientPiece
            (MvPolynomial.homogeneousSubmodule _ K) J (MvPolynomial.isHomogeneous_X K v)
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 h1 (by omega : (1 : ℕ) ≠ 0)]
      have h0 : φ (Ideal.Quotient.mk J (MvPolynomial.X v : R)) = 0 := hle hXv_mem
      have hX : φ (Ideal.Quotient.mk J (MvPolynomial.X v : R)) = Polynomial.X := by
        change ψ (MvPolynomial.X v) = Polynomial.X
        simp only [ψ, MvPolynomial.aeval_X, plucker_tFixedPointHomogMat, ↓reduceIte]
      exact Polynomial.X_ne_zero (hX.symm.trans h0)
    exact ⟨⟨⟨RingHom.ker φ, hker_hom⟩, RingHom.ker_isPrime φ, hnot_irrel⟩⟩

/-- Ideal inclusion criterion for nonempty Richardson varieties: if `bruhatLE v₁ w₁`, then
`richardsonIdeal K v₂ w₂ ≤ richardsonIdeal K v₁ w₁ ↔ bruhatLE v₂ v₁ ∧ bruhatLE w₁ w₂`. -/
theorem richardsonIdeal_le_richardsonIdeal_iff (K : Type u) [CommRing K] [Nontrivial K] {k n : ℕ}
    {v₁ v₂ w₁ w₂ : Set.powersetCard (Fin n) k} (hvw₁ : bruhatLE v₁ w₁) :
    richardsonIdeal K v₂ w₂ ≤ richardsonIdeal K v₁ w₁ ↔ bruhatLE v₂ v₁ ∧ bruhatLE w₁ w₂ := by
  refine ⟨fun hle ↦ ?_, fun ⟨hv, hw⟩ ↦ richardsonIdeal_le_of_bruhatLE K hv hw⟩
  have hv₁ : richardsonIdeal K v₁ w₁ ≤ tFixedPointIdeal K v₁ :=
    (richardsonIdeal_le_tFixedPointIdeal_iff K v₁ w₁ v₁).mpr ⟨bruhatLE_refl v₁, hvw₁⟩
  have hw₁ : richardsonIdeal K v₁ w₁ ≤ tFixedPointIdeal K w₁ :=
    (richardsonIdeal_le_tFixedPointIdeal_iff K v₁ w₁ w₁).mpr ⟨hvw₁, bruhatLE_refl w₁⟩
  exact ⟨((richardsonIdeal_le_tFixedPointIdeal_iff K v₂ w₂ v₁).mp (hle.trans hv₁)).1,
    ((richardsonIdeal_le_tFixedPointIdeal_iff K v₂ w₂ w₁).mp (hle.trans hw₁)).2⟩

end TFixedPoints

/-! ### 4. Longest-Element Duality `dualIdx` on Plücker Rings and `Proj` -/

section LongestElementDuality

variable (K : Type u) [CommRing K]

private def dualIdxEquiv (k n : ℕ) :
    Set.powersetCard (Fin n) k ≃ Set.powersetCard (Fin n) k where
  toFun := dualIdx
  invFun := dualIdx
  left_inv := dualIdx_dualIdx
  right_inv := dualIdx_dualIdx

/-- The involutive `K`-algebra automorphism of `K[p_I]` induced by `I ↦ dualIdx I`. -/
noncomputable def dualPluckerAlgEquiv (k n : ℕ) :
    MvPolynomial (Set.powersetCard (Fin n) k) K ≃ₐ[K]
      MvPolynomial (Set.powersetCard (Fin n) k) K :=
  MvPolynomial.renameEquiv K (dualIdxEquiv k n)

/-- Action of `dualPluckerAlgEquiv` on Plücker generators `X I`. -/
@[simp, grind =]
theorem dualPluckerAlgEquiv_X {k n : ℕ} (I : Set.powersetCard (Fin n) k) :
    dualPluckerAlgEquiv K k n (MvPolynomial.X I) = MvPolynomial.X (dualIdx I) := by
  rw [dualPluckerAlgEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]; rfl

/-- `dualPluckerAlgEquiv` is its own inverse. -/
@[simp]
theorem dualPluckerAlgEquiv_symm_eq_self (k n : ℕ) :
    (dualPluckerAlgEquiv K k n).symm = dualPluckerAlgEquiv K k n := by
  ext I
  simp [dualPluckerAlgEquiv, dualIdxEquiv]

/-- Applying `dualPluckerAlgEquiv` twice is the identity. -/
@[simp, grind =]
theorem dualPluckerAlgEquiv_apply_apply {k n : ℕ}
    (f : MvPolynomial (Set.powersetCard (Fin n) k) K) :
    dualPluckerAlgEquiv K k n (dualPluckerAlgEquiv K k n f) = f := by
  have h := (dualPluckerAlgEquiv K k n).symm_apply_apply f
  rwa [dualPluckerAlgEquiv_symm_eq_self] at h

/-- Action of `dualPluckerAlgEquiv` on `signedPluckerVar`. -/
private theorem dualPluckerAlgEquiv_signedPluckerVar {k n : ℕ} (σ : Fin k → Fin n) :
    dualPluckerAlgEquiv K k n (signedPluckerVar K σ) =
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) •
        signedPluckerVar K (Fin.rev ∘ σ) := by
  by_cases hσ : Function.Injective σ
  · let I : Set.powersetCard (Fin n) k := Set.powersetCard.ofFinEmb k (Fin n) ⟨σ, hσ⟩
    have hrange : ∀ j : Fin k, ∃ i : Fin k, idxFin I i = σ j := fun j ↦ by
      rw [← mem_iff_exists_idxFin, Set.powersetCard.mem_coe_iff,
        Set.powersetCard.mem_ofFinEmb_iff_mem_range]
      exact ⟨j, rfl⟩
    let f : Fin k → Fin k := fun j ↦ (hrange j).choose
    have hf_spec : ∀ j : Fin k, idxFin I (f j) = σ j := fun j ↦ (hrange j).choose_spec
    have hf_inj : Function.Injective f := fun a b hab ↦
      hσ ((hf_spec a).symm.trans (congrArg (idxFin I) hab |>.trans (hf_spec b)))
    let π : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    let ρ : Equiv.Perm (Fin k) := (Fin.revPerm : Equiv.Perm (Fin k)) * π
    have hσ_eq : σ = ⇑(Set.powersetCard.ofFinEmbEquiv.symm I) ∘ ⇑π :=
      funext fun j ↦ by
        simp only [Function.comp_apply, ← idxFin_def]
        exact (hf_spec j).symm
    have hrev_eq : Fin.rev ∘ σ =
        ⇑(Set.powersetCard.ofFinEmbEquiv.symm (dualIdx I)) ∘ ⇑ρ := by
      funext j
      simp only [Function.comp_apply, ← idxFin_def, idxFin_dualIdx, ρ, Equiv.Perm.mul_apply,
        Fin.revPerm_apply, Fin.rev_rev]
      exact congrArg Fin.rev (hf_spec j).symm
    rw [signedPluckerVar_eq_sign_smul_X K hσ_eq, signedPluckerVar_eq_sign_smul_X K hrev_eq,
      map_zsmul, dualPluckerAlgEquiv_X, smul_smul, show ρ = Fin.revPerm * π from rfl,
      map_mul, Units.val_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_mul]
  · have hrev : ¬ Function.Injective (Fin.rev ∘ σ) := fun h ↦
      hσ fun a b hab ↦ h (by simp [hab])
    rw [signedPluckerVar_of_not_injective K hσ, signedPluckerVar_of_not_injective K hrev,
      map_zero, smul_zero]

private theorem dualPluckerAlgEquiv_pluckerQuadric {m n : ℕ}
    (A : Fin m → Fin n) (B : Fin (m + 2) → Fin n) :
    dualPluckerAlgEquiv K (m + 1) n (pluckerQuadric K A B) =
      pluckerQuadric K (Fin.rev ∘ A) (Fin.rev ∘ B) := by
  rw [pluckerQuadric_def, pluckerQuadric_def, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one,
    dualPluckerAlgEquiv_signedPluckerVar, dualPluckerAlgEquiv_signedPluckerVar]
  have hsnoc : Fin.rev ∘ Fin.snoc (α := fun _ ↦ Fin n) A (B r) =
      Fin.snoc (α := fun _ ↦ Fin n) (Fin.rev ∘ A) ((Fin.rev ∘ B) r) := by
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  rw [hsnoc]
  have hcomp : Fin.rev ∘ (B ∘ r.succAbove) = (Fin.rev ∘ B) ∘ r.succAbove := rfl
  rw [hcomp, mul_assoc, smul_mul_smul_comm, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    one_zsmul, mul_assoc]

/-- The universal Plücker ideal is preserved by `dualPluckerAlgEquiv`. -/
theorem map_pluckerIdealNat_dualPluckerAlgEquiv (k n : ℕ) :
    Ideal.map (dualPluckerAlgEquiv K k n).toRingHom (pluckerIdealNat K n k) =
      pluckerIdealNat K n k := by
  have hle : Ideal.map (dualPluckerAlgEquiv K k n).toRingHom (pluckerIdealNat K n k) ≤
      pluckerIdealNat K n k := by
    cases k with
    | zero => rw [pluckerIdealNat_zero, Ideal.map_bot]
    | succ m =>
      rw [pluckerIdealNat_succ, Ideal.map_le_iff_le_comap, pluckerIdeal_le_iff]
      intro A B
      change dualPluckerAlgEquiv K (m + 1) n (pluckerQuadric K A B) ∈ pluckerIdeal K (Fin n) m
      rw [dualPluckerAlgEquiv_pluckerQuadric]
      exact pluckerQuadric_mem_pluckerIdeal (Fin.rev ∘ A) (Fin.rev ∘ B)
  refine le_antisymm hle ?_
  have hcomp : (dualPluckerAlgEquiv K k n).toRingHom.comp (dualPluckerAlgEquiv K k n).toRingHom =
      RingHom.id _ :=
    RingHom.ext fun f ↦ dualPluckerAlgEquiv_apply_apply K f
  calc pluckerIdealNat K n k
      = Ideal.map (RingHom.id _) (pluckerIdealNat K n k) := (Ideal.map_id _).symm
    _ = Ideal.map (dualPluckerAlgEquiv K k n).toRingHom
          (Ideal.map (dualPluckerAlgEquiv K k n).toRingHom (pluckerIdealNat K n k)) := by
        rw [Ideal.map_map, hcomp]
    _ ≤ Ideal.map (dualPluckerAlgEquiv K k n).toRingHom (pluckerIdealNat K n k) :=
        Ideal.map_mono hle

/-- `dualPluckerAlgEquiv` maps `oppSchubertIdeal K v` onto `schubertIdeal K (dualIdx v)`. -/
theorem map_oppSchubertIdeal_dualPluckerAlgEquiv {k n : ℕ} (v : Set.powersetCard (Fin n) k) :
    Ideal.map (dualPluckerAlgEquiv K k n).toRingHom (oppSchubertIdeal K v) =
      schubertIdeal K (dualIdx v) := by
  rw [oppSchubertIdeal_def, schubertIdeal_def, Ideal.map_sup,
    map_pluckerIdealNat_dualPluckerAlgEquiv, Ideal.map_span]
  congr 2
  ext f
  constructor
  · rintro ⟨_, ⟨I, hI, rfl⟩, rfl⟩
    refine ⟨dualIdx I, ?_, (dualPluckerAlgEquiv_X K I).symm⟩
    change ¬ bruhatLE (dualIdx I) (dualIdx v)
    rwa [bruhatLE_dualIdx_iff]
  · rintro ⟨J, hJ, rfl⟩
    refine ⟨MvPolynomial.X (dualIdx J), ⟨dualIdx J, ?_, rfl⟩, ?_⟩
    · intro h
      exact hJ (by simpa [dualIdx_dualIdx] using (bruhatLE_dualIdx_iff v (dualIdx J)).mpr h)
    · exact (dualPluckerAlgEquiv_X K (dualIdx J)).trans (by rw [dualIdx_dualIdx])

/-- `dualPluckerAlgEquiv` maps `schubertIdeal K w` onto `oppSchubertIdeal K (dualIdx w)`. -/
theorem map_schubertIdeal_dualPluckerAlgEquiv {k n : ℕ} (w : Set.powersetCard (Fin n) k) :
    Ideal.map (dualPluckerAlgEquiv K k n).toRingHom (schubertIdeal K w) =
      oppSchubertIdeal K (dualIdx w) := by
  have h := map_oppSchubertIdeal_dualPluckerAlgEquiv K (dualIdx w)
  rw [dualIdx_dualIdx] at h
  rw [← h, Ideal.map_map]
  have hcomp : (dualPluckerAlgEquiv K k n).toRingHom.comp (dualPluckerAlgEquiv K k n).toRingHom =
      RingHom.id _ :=
    RingHom.ext fun f ↦ dualPluckerAlgEquiv_apply_apply K f
  rw [hcomp, Ideal.map_id]

/-- `dualPluckerAlgEquiv` maps `richardsonIdeal K v w` onto
`richardsonIdeal K (dualIdx w) (dualIdx v)`. -/
theorem map_richardsonIdeal_dualPluckerAlgEquiv {k n : ℕ} (v w : Set.powersetCard (Fin n) k) :
    Ideal.map (dualPluckerAlgEquiv K k n).toRingHom (richardsonIdeal K v w) =
      richardsonIdeal K (dualIdx w) (dualIdx v) := by
  rw [richardsonIdeal_eq_sup, richardsonIdeal_eq_sup, Ideal.map_sup,
    map_schubertIdeal_dualPluckerAlgEquiv, map_oppSchubertIdeal_dualPluckerAlgEquiv, sup_comm]

private theorem dualPluckerAlgEquiv_mem_homogeneousSubmodule {k n m : ℕ}
    {f : MvPolynomial (Set.powersetCard (Fin n) k) K}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K m) :
    dualPluckerAlgEquiv K k n f ∈
      MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K m := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hdeg : ∑ I ∈ d.support, d I = m := by
    have := hf (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum] using this
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
    MvPolynomial.algebraMap_eq, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [map_finsuppProd, Finsupp.prod]
  have hprod : ∀ s : Finset (Set.powersetCard (Fin n) k),
      (∏ I ∈ s, dualPluckerAlgEquiv K k n (MvPolynomial.X I ^ d I)) ∈
        MvPolynomial.homogeneousSubmodule (Set.powersetCard (Fin n) k) K (∑ I ∈ s, d I) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      exact MvPolynomial.isHomogeneous_one (Set.powersetCard (Fin n) k) K
    | @insert I s hIs ih =>
      rw [Finset.prod_insert hIs, Finset.sum_insert hIs, map_pow, dualPluckerAlgEquiv_X]
      have hpow : (MvPolynomial.X (dualIdx I) :
          MvPolynomial (Set.powersetCard (Fin n) k) K) ^ d I ∈
          MvPolynomial.homogeneousSubmodule _ K (d I) := by
        simpa [one_mul] using (MvPolynomial.isHomogeneous_X K (dualIdx I)).pow (d I)
      exact MvPolynomial.IsHomogeneous.mul hpow ih
  rw [← hdeg]
  exact hprod d.support

/-- Graded ring homomorphism from the homogeneous coordinate ring of `X^v` to that of
`X(dualIdx v)` induced by `dualPluckerAlgEquiv`. -/
noncomputable def dualOppToSchubertGradedHom {k n : ℕ} (v : Set.powersetCard (Fin n) k) :
    pluckerTotalGrading K k n (oppSchubertIdeal K v) →+*ᵍ
      pluckerTotalGrading K k n (schubertIdeal K (dualIdx v)) where
  toRingHom :=
    Ideal.quotientMap (schubertIdeal K (dualIdx v)) (dualPluckerAlgEquiv K k n).toRingHom
      (Ideal.map_le_iff_le_comap.mp (map_oppSchubertIdeal_dualPluckerAlgEquiv K v).le)
  map_mem {m x} hx := by
    obtain ⟨y, hy, rfl⟩ :=
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff
        (MvPolynomial.homogeneousSubmodule _ K) (oppSchubertIdeal K v)).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece
      (MvPolynomial.homogeneousSubmodule _ K) (schubertIdeal K (dualIdx v))
      (dualPluckerAlgEquiv_mem_homogeneousSubmodule K hy)

/-- Graded ring homomorphism from the homogeneous coordinate ring of `X(dualIdx v)` to that of
`X^v` induced by `dualPluckerAlgEquiv`. -/
noncomputable def dualSchubertToOppGradedHom {k n : ℕ} (v : Set.powersetCard (Fin n) k) :
    pluckerTotalGrading K k n (schubertIdeal K (dualIdx v)) →+*ᵍ
      pluckerTotalGrading K k n (oppSchubertIdeal K v) where
  toRingHom :=
    Ideal.quotientMap (oppSchubertIdeal K v) (dualPluckerAlgEquiv K k n).toRingHom
      (Ideal.map_le_iff_le_comap.mp (by
        rw [map_schubertIdeal_dualPluckerAlgEquiv, dualIdx_dualIdx]))
  map_mem {m x} hx := by
    obtain ⟨y, hy, rfl⟩ :=
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff
        (MvPolynomial.homogeneousSubmodule _ K) (schubertIdeal K (dualIdx v))).mp hx
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece
      (MvPolynomial.homogeneousSubmodule _ K) (oppSchubertIdeal K v)
      (dualPluckerAlgEquiv_mem_homogeneousSubmodule K hy)

@[simp]
theorem dualOppToSchubertGradedHom_mk {k n : ℕ} (v : Set.powersetCard (Fin n) k)
    (p : MvPolynomial (Set.powersetCard (Fin n) k) K) :
    dualOppToSchubertGradedHom K v (Ideal.Quotient.mk (oppSchubertIdeal K v) p) =
      Ideal.Quotient.mk (schubertIdeal K (dualIdx v)) (dualPluckerAlgEquiv K k n p) := by
  rw [dualOppToSchubertGradedHom]
  exact Ideal.quotientMap_mk (H := Ideal.map_le_iff_le_comap.mp
    (map_oppSchubertIdeal_dualPluckerAlgEquiv K v).le)

@[simp]
theorem dualSchubertToOppGradedHom_mk {k n : ℕ} (v : Set.powersetCard (Fin n) k)
    (p : MvPolynomial (Set.powersetCard (Fin n) k) K) :
    dualSchubertToOppGradedHom K v (Ideal.Quotient.mk (schubertIdeal K (dualIdx v)) p) =
      Ideal.Quotient.mk (oppSchubertIdeal K v) (dualPluckerAlgEquiv K k n p) := by
  rw [dualSchubertToOppGradedHom]
  exact Ideal.quotientMap_mk (H := Ideal.map_le_iff_le_comap.mp (by
    rw [map_schubertIdeal_dualPluckerAlgEquiv, dualIdx_dualIdx]))

/-- Ring equivalence between the homogeneous coordinate rings of `X^v` and `X(dualIdx v)` induced
by `dualPluckerAlgEquiv`, preserving the total-degree grading. -/
noncomputable def dualOppSchubertGradedEquiv {k n : ℕ} (v : Set.powersetCard (Fin n) k) :
    (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ oppSchubertIdeal K v) ≃+*
      (MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ schubertIdeal K (dualIdx v)) where
  toFun := dualOppToSchubertGradedHom K v
  invFun := dualSchubertToOppGradedHom K v
  left_inv x := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [dualOppToSchubertGradedHom_mk, dualSchubertToOppGradedHom_mk,
      dualPluckerAlgEquiv_apply_apply]
  right_inv y := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [dualSchubertToOppGradedHom_mk, dualOppToSchubertGradedHom_mk,
      dualPluckerAlgEquiv_apply_apply]
  map_mul' := map_mul (dualOppToSchubertGradedHom K v).toRingHom
  map_add' := map_add (dualOppToSchubertGradedHom K v).toRingHom

@[simp]
theorem dualOppSchubertGradedEquiv_mk {k n : ℕ} (v : Set.powersetCard (Fin n) k)
    (p : MvPolynomial (Set.powersetCard (Fin n) k) K) :
    dualOppSchubertGradedEquiv K v (Ideal.Quotient.mk (oppSchubertIdeal K v) p) =
      Ideal.Quotient.mk (schubertIdeal K (dualIdx v)) (dualPluckerAlgEquiv K k n p) := by
  rw [dualOppSchubertGradedEquiv]; exact dualOppToSchubertGradedHom_mk K v p

@[simp]
theorem dualOppSchubertGradedEquiv_symm_mk {k n : ℕ} (v : Set.powersetCard (Fin n) k)
    (p : MvPolynomial (Set.powersetCard (Fin n) k) K) :
    (dualOppSchubertGradedEquiv K v).symm (Ideal.Quotient.mk (schubertIdeal K (dualIdx v)) p) =
      Ideal.Quotient.mk (oppSchubertIdeal K v) (dualPluckerAlgEquiv K k n p) := by
  rw [dualOppSchubertGradedEquiv]; exact dualSchubertToOppGradedHom_mk K v p

/-- `dualOppSchubertGradedEquiv` preserves each homogeneous piece of `pluckerTotalGrading`. -/
theorem dualOppSchubertGradedEquiv_map_mem {k n m : ℕ} (v : Set.powersetCard (Fin n) k)
    {x : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ oppSchubertIdeal K v}
    (hx : x ∈ pluckerTotalGrading K k n (oppSchubertIdeal K v) m) :
    dualOppSchubertGradedEquiv K v x ∈
      pluckerTotalGrading K k n (schubertIdeal K (dualIdx v)) m :=
  (dualOppToSchubertGradedHom K v).map_mem hx

/-- `(dualOppSchubertGradedEquiv K v).symm` preserves each homogeneous piece of
`pluckerTotalGrading`. -/
theorem dualOppSchubertGradedEquiv_symm_map_mem {k n m : ℕ} (v : Set.powersetCard (Fin n) k)
    {y : MvPolynomial (Set.powersetCard (Fin n) k) K ⧸ schubertIdeal K (dualIdx v)}
    (hy : y ∈ pluckerTotalGrading K k n (schubertIdeal K (dualIdx v)) m) :
    (dualOppSchubertGradedEquiv K v).symm y ∈
      pluckerTotalGrading K k n (oppSchubertIdeal K v) m :=
  (dualSchubertToOppGradedHom K v).map_mem hy

/-- Scheme isomorphism `Proj(K[p_I] / oppSchubertIdeal K v) ≅`
`Proj(K[p_I] / schubertIdeal K (dualIdx v))` induced by `dualOppSchubertGradedEquiv`. -/
noncomputable def oppSchubertProjIsoSchubert {k n : ℕ} (hk : 0 < k)
    (v : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
    Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v)) ≅
      Proj (pluckerTotalGrading K k n (schubertIdeal K (dualIdx v))) :=
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
  Proj.mapIso (dualSchubertToOppGradedHom K v) (dualOppToSchubertGradedHom K v)
    (fun x ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [dualOppToSchubertGradedHom_mk, dualSchubertToOppGradedHom_mk,
        dualPluckerAlgEquiv_apply_apply])
    (fun y ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [dualSchubertToOppGradedHom_mk, dualOppToSchubertGradedHom_mk,
        dualPluckerAlgEquiv_apply_apply])

/-- `oppSchubertProjIsoSchubert` preserves `Scheme.regularLocus` pointwise. -/
theorem oppSchubertProjIsoSchubert_mem_regularLocus_iff {k n : ℕ} (hk : 0 < k)
    (v : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
      Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
    (oppSchubertProjIsoSchubert K hk v).hom x ∈
        (Proj (pluckerTotalGrading K k n (schubertIdeal K (dualIdx v)))).regularLocus ↔
      x ∈ (Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v))).regularLocus := by
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
  have h := AlgebraicGeometry.Scheme.Hom.preimage_regularLocus_of_isIso
    (oppSchubertProjIsoSchubert K hk v).hom
  exact Set.ext_iff.mp h x

/-- `oppSchubertProjIsoSchubert` maps the regular locus of `X^v` onto that of `X(dualIdx v)`. -/
theorem oppSchubertProjIsoSchubert_image_regularLocus {k n : ℕ} (hk : 0 < k)
    (v : Set.powersetCard (Fin n) k) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
    (oppSchubertProjIsoSchubert K hk v).hom ''
        (Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v))).regularLocus =
      (Proj (pluckerTotalGrading K k n (schubertIdeal K (dualIdx v)))).regularLocus := by
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
  exact AlgebraicGeometry.Scheme.Iso.image_regularLocus (oppSchubertProjIsoSchubert K hk v)

/-- Pointwise membership on homogeneous ideals under `oppSchubertProjIsoSchubert.hom`. -/
theorem mem_oppSchubertProjIsoSchubert_hom_iff {k n : ℕ} (hk : 0 < k)
    (v : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
      Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v)))
    (p : MvPolynomial (Set.powersetCard (Fin n) k) K) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
    Ideal.Quotient.mk (schubertIdeal K (dualIdx v)) p ∈
        ((oppSchubertProjIsoSchubert K hk v).hom x).asHomogeneousIdeal ↔
      Ideal.Quotient.mk (oppSchubertIdeal K v) (dualPluckerAlgEquiv K k n p) ∈
        x.asHomogeneousIdeal := by
  dsimp only
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
  rw [oppSchubertProjIsoSchubert, Proj.mapIso_hom]
  change dualSchubertToOppGradedHom K v
      (Ideal.Quotient.mk (schubertIdeal K (dualIdx v)) p) ∈ x.asHomogeneousIdeal ↔ _
  rw [dualSchubertToOppGradedHom_mk]

/-- Under `oppSchubertProjIsoSchubert`, vanishing of `schubertIdeal K w'` at the image point is
equivalent to vanishing of `oppSchubertIdeal K (dualIdx w')` at the source point. -/
theorem oppSchubertProjIsoSchubert_schubertIdeal_le_iff {k n : ℕ} (hk : 0 < k)
    (v w' : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
      Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
    Ideal.map (Ideal.Quotient.mk (schubertIdeal K (dualIdx v))) (schubertIdeal K w') ≤
        ((oppSchubertProjIsoSchubert K hk v).hom x).asHomogeneousIdeal.toIdeal ↔
      Ideal.map (Ideal.Quotient.mk (oppSchubertIdeal K v)) (oppSchubertIdeal K (dualIdx w')) ≤
        x.asHomogeneousIdeal.toIdeal := by
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
  constructor
  · intro hle
    rw [Ideal.map_le_iff_le_comap, ← map_schubertIdeal_dualPluckerAlgEquiv K w',
      Ideal.map_le_iff_le_comap]
    intro p hp
    have hmem : Ideal.Quotient.mk (schubertIdeal K (dualIdx v)) p ∈
        ((oppSchubertProjIsoSchubert K hk v).hom x).asHomogeneousIdeal :=
      hle (Ideal.mem_map_of_mem _ hp)
    exact (mem_oppSchubertProjIsoSchubert_hom_iff K hk v x p).mp hmem
  · intro hle
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    have hdp : dualPluckerAlgEquiv K k n p ∈ oppSchubertIdeal K (dualIdx w') := by
      rw [← map_schubertIdeal_dualPluckerAlgEquiv K w']
      exact Ideal.mem_map_of_mem _ hp
    exact (mem_oppSchubertProjIsoSchubert_hom_iff K hk v x p).mpr (hle (Ideal.mem_map_of_mem _ hdp))

/-- Under `oppSchubertProjIsoSchubert`, vanishing of the Schubert coordinate generators `X I`
(`¬ bruhatLE I w'`) at the image point is equivalent to vanishing of the opposite Schubert
generators `X J` (`¬ bruhatLE (dualIdx w') J`) at the source point. -/
theorem oppSchubertProjIsoSchubert_schubert_vanishing_iff {k n : ℕ} (hk : 0 < k)
    (v w' : Set.powersetCard (Fin n) k)
    (x : let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
      Proj (pluckerTotalGrading K k n (oppSchubertIdeal K v))) :
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
    let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
    (∀ I : Set.powersetCard (Fin n) k, ¬ bruhatLE I w' →
        Ideal.Quotient.mk (schubertIdeal K (dualIdx v)) (MvPolynomial.X I) ∈
          ((oppSchubertProjIsoSchubert K hk v).hom x).asHomogeneousIdeal) ↔
      (∀ J : Set.powersetCard (Fin n) k, ¬ bruhatLE (dualIdx w') J →
        Ideal.Quotient.mk (oppSchubertIdeal K v) (MvPolynomial.X J) ∈
          x.asHomogeneousIdeal) := by
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_oppSchubertIdeal K v)
  let _ := gradedAlgebraPluckerTotalGrading hk (isHomogeneous_schubertIdeal K (dualIdx v))
  constructor
  · intro h J hJ
    have h' := h (dualIdx J) (fun hle ↦ hJ ((bruhatLE_dualIdx_iff (dualIdx w') J).mp
      (by simpa [dualIdx_dualIdx] using hle)))
    have h'' := (mem_oppSchubertProjIsoSchubert_hom_iff K hk v x (MvPolynomial.X (dualIdx J))).mp h'
    simpa [dualPluckerAlgEquiv_X, dualIdx_dualIdx] using h''
  · intro h I hI
    refine (mem_oppSchubertProjIsoSchubert_hom_iff K hk v x (MvPolynomial.X I)).mpr ?_
    rw [dualPluckerAlgEquiv_X]
    exact h (dualIdx I) (by rwa [bruhatLE_dualIdx_iff])

end LongestElementDuality

end Papers.arxiv_2112_08036
