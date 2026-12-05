module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.GaussianJLT
public import TauCeti.Probability.Distributions.Uniform.Finite

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Hashing Matrices, Deterministic Norm Bounds, and Without-Replacement MGF

Formalization of the `$s$-hashing` matrix construction of Section 2.4.2
(``) of Cartis and Roberts, *Scalable Subspace Methods for
Derivative-Free Nonlinear Least-Squares Optimization* (`arXiv:2102.12016`): the `IsHashingMatrix`
predicate, deterministic `‖S‖ ≤ √n` and `‖Sᵀ‖ ≤ √n` bounds, finite witness checks, coordinate
support enumeration (`hashingSubsets`), explicit matrix construction (`hashingMatrixOf`), the
concrete random `$s$-hashing` probability measure (`hashingMatrixMeasure`), and the symmetric
without-replacement MGF bound on `hashingSubsets p s`.

## Main declarations

* `IsHashingMatrix`, `isHashingMatrix_def`, `isHashingMatrix_iff`,
  `IsHashingMatrix.col_norm_sq_eq_one`, `IsHashingMatrix.frobenius_norm_sq_le`,
  `IsHashingMatrix.opNorm_le_sqrt`, `IsHashingMatrix.opNorm_transpose_le_sqrt`
* `exists_isHashingMatrix_fin_two`, `exists_not_isHashingMatrix_fin_two`
* `hashingSubsets`, `hashingSubsets_def`, `mem_hashingSubsets`, `card_hashingSubsets`,
  `card_hashingSubsets_pos`, `hashingMatrixOf`, `hashingMatrixOf_def`,
  `isHashingMatrix_hashingMatrixOf`
* `hashingMatrixMeasure`, `hashingMatrixMeasure_def`,
  `isProbabilityMeasure_hashingMatrixMeasure`,
  `ae_isHashingMatrix_and_opNorm_le_hashingMatrixMeasure`
* `sum_powersetCard_prod_div_choose_le`, `integral_uniformOn_hashingSubsets_exp_le`

## Source correspondence

* `dfbgn.tex` (`arXiv:2102.12016`), Section 2.4.2
  (``, lines 959–967).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_12016

section HashingMatrices

/-- Predicate characterizing an `s`-hashing matrix `S ∈ ℝ^{p × n}`: every column of `S` has
exactly `s` nonzero entries, and every nonzero entry belongs to `{1 / √s, -1 / √s}`. -/
def IsHashingMatrix {p n : ℕ} (s : ℕ) (S : Matrix (Fin p) (Fin n) ℝ) : Prop :=
  (∀ j : Fin n, (Finset.univ.filter fun i : Fin p ↦ S i j ≠ 0).card = s) ∧
    (∀ i : Fin p, ∀ j : Fin n, S i j = 0 ∨ S i j = 1 / √(s : ℝ) ∨ S i j = -(1 / √(s : ℝ)))

/-- Definitional unfolding of `IsHashingMatrix`. -/
theorem isHashingMatrix_def {p n : ℕ} (s : ℕ) (S : Matrix (Fin p) (Fin n) ℝ) :
    IsHashingMatrix s S ↔
      (∀ j : Fin n, (Finset.univ.filter fun i : Fin p ↦ S i j ≠ 0).card = s) ∧
        (∀ i : Fin p, ∀ j : Fin n,
          S i j = 0 ∨ S i j = 1 / √(s : ℝ) ∨ S i j = -(1 / √(s : ℝ))) := Iff.rfl

/-- Simplification characterization of `IsHashingMatrix`. -/
@[simp, grind =]
theorem isHashingMatrix_iff {p n : ℕ} {s : ℕ} {S : Matrix (Fin p) (Fin n) ℝ} :
    IsHashingMatrix s S ↔
      (∀ j : Fin n, (Finset.univ.filter fun i : Fin p ↦ S i j ≠ 0).card = s) ∧
        (∀ i : Fin p, ∀ j : Fin n,
          S i j = 0 ∨ S i j = 1 / √(s : ℝ) ∨ S i j = -(1 / √(s : ℝ))) := Iff.rfl

/-- Each column of an `s`-hashing matrix (`1 ≤ s`) has squared Euclidean norm equal to `1`. -/
theorem IsHashingMatrix.col_norm_sq_eq_one {p n s : ℕ} {S : Matrix (Fin p) (Fin n) ℝ}
    (hS : IsHashingMatrix s S) (hs : 1 ≤ s) (j : Fin n) : ∑ i : Fin p, S i j ^ 2 = 1 := by
  rw [isHashingMatrix_iff] at hS
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  let supp : Finset (Fin p) := Finset.univ.filter fun i : Fin p ↦ S i j ≠ 0
  have hsum_supp : ∑ i : Fin p, S i j ^ 2 = ∑ i ∈ supp, S i j ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin p ↦ S i j ≠ 0)
      (fun i ↦ S i j ^ 2)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬ S i j ≠ 0), S i j ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]
    rw [hzero, add_zero]
  have hterm : ∀ i ∈ supp, S i j ^ 2 = (1 : ℝ) / s := fun i hi ↦ by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hS.2 i j with h0 | hpos | hneg
    · exact absurd h0 hi
    · rw [hpos, div_pow, one_pow, Real.sq_sqrt hs_pos.le]
    · rw [hneg, neg_sq, div_pow, one_pow, Real.sq_sqrt hs_pos.le]
  rw [hsum_supp, Finset.sum_congr rfl hterm, Finset.sum_const, hS.1 j, nsmul_eq_mul]
  field_simp [hs_pos.ne']

/-- The squared Frobenius norm of any `s`-hashing matrix `S ∈ ℝ^{p × n}` is at most `n`. -/
theorem IsHashingMatrix.frobenius_norm_sq_le {p n s : ℕ} {S : Matrix (Fin p) (Fin n) ℝ}
    (hS : IsHashingMatrix s S) : ∑ i : Fin p, ∑ j : Fin n, S i j ^ 2 ≤ n := by
  by_cases hs : s = 0
  · subst hs
    have hzero : ∀ i j, S i j = 0 := fun i j ↦ by
      have hcard := (isHashingMatrix_iff.mp hS).1 j
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      exact not_not.mp (hcard (Finset.mem_univ i))
    simp [hzero]
  · rw [Finset.sum_comm]; simp_rw [hS.col_norm_sq_eq_one (Nat.pos_of_ne_zero hs)]; simp

/-- Deterministic operator-norm bound for an `s`-hashing matrix: `‖S‖ ≤ √n`. -/
theorem IsHashingMatrix.opNorm_le_sqrt {p n s : ℕ} {S : Matrix (Fin p) (Fin n) ℝ}
    (hS : IsHashingMatrix s S) : ‖S‖ ≤ √(n : ℝ) :=
  (l2_opNorm_le_frobenius S).trans (Real.sqrt_le_sqrt hS.frobenius_norm_sq_le)

/-- The transpose `Q = Sᵀ` of any `s`-hashing matrix satisfies `‖Q‖ ≤ √n`. -/
theorem IsHashingMatrix.opNorm_transpose_le_sqrt {p n s : ℕ} {S : Matrix (Fin p) (Fin n) ℝ}
    (hS : IsHashingMatrix s S) : ‖Sᵀ‖ ≤ √(n : ℝ) := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  exact hS.opNorm_le_sqrt

/-- Positive witness for `IsHashingMatrix`: the `2 × 2` identity matrix is a `1`-hashing matrix. -/
theorem exists_isHashingMatrix_fin_two :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ, IsHashingMatrix 1 S ∧ ‖S‖ ≤ √(2 : ℝ) := by
  refine ⟨1, ?_, (Matrix.l2_opNorm_one_le).trans (Real.le_sqrt_of_sq_le (by norm_num))⟩
  rw [isHashingMatrix_iff, Fin.forall_fin_two]; refine ⟨⟨?_, ?_⟩, fun i j ↦ ?_⟩
  · have h0 : (Finset.univ.filter fun i : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i 0 ≠ 0) =
        {0} := by ext i; fin_cases i <;> simp
    rw [h0, Finset.card_singleton]
  · have h1 : (Finset.univ.filter fun i : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i 1 ≠ 0) =
        {1} := by ext i; fin_cases i <;> simp
    rw [h1, Finset.card_singleton]
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Negative witness for `IsHashingMatrix`: the zero matrix is not a `1`-hashing matrix. -/
theorem exists_not_isHashingMatrix_fin_two :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsHashingMatrix 1 S :=
  ⟨0, fun h ↦ by have hc := (isHashingMatrix_iff.mp h).1 0; simp at hc⟩

/-- Finset of all `s`-element coordinate subsets of `Fin p`. -/
def hashingSubsets (p s : ℕ) : Finset (Finset (Fin p)) :=
  (Finset.univ : Finset (Fin p)).powersetCard s

/-- Definitional unfolding of `hashingSubsets`. -/
theorem hashingSubsets_def (p s : ℕ) :
    hashingSubsets p s = (Finset.univ : Finset (Fin p)).powersetCard s := rfl

/-- Membership characterization for `hashingSubsets p s`. -/
@[simp, grind =]
theorem mem_hashingSubsets {p s : ℕ} {I : Finset (Fin p)} :
    I ∈ hashingSubsets p s ↔ I.card = s := by
  rw [hashingSubsets_def, Finset.mem_powersetCard]; simp

/-- Cardinality of `hashingSubsets p s`. -/
@[simp, grind =]
theorem card_hashingSubsets (p s : ℕ) : (hashingSubsets p s).card = p.choose s := by
  rw [hashingSubsets_def, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Positivity of `(hashingSubsets p s).card` whenever `s ≤ p`. -/
theorem card_hashingSubsets_pos {p s : ℕ} (hsp : s ≤ p) : 0 < (hashingSubsets p s).card := by
  rw [card_hashingSubsets]; exact Nat.choose_pos hsp

/-- Construct an `s`-hashing matrix `p × n` from columnwise support index and sign choices. -/
def hashingMatrixOf {p n s : ℕ} (_hsp : s ≤ p)
    (c : Fin n → Fin (hashingSubsets p s).card × (Fin p → Bool)) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    let supp : Finset (Fin p) := ((hashingSubsets p s).equivFin.symm (c j).1).1
    if i ∈ supp then (if (c j).2 i then 1 / √(s : ℝ) else -(1 / √(s : ℝ))) else 0

/-- Definitional unfolding of `hashingMatrixOf`. -/
theorem hashingMatrixOf_def {p n s : ℕ} (hsp : s ≤ p)
    (c : Fin n → Fin (hashingSubsets p s).card × (Fin p → Bool)) :
    hashingMatrixOf hsp c =
      Matrix.of fun i j ↦
        let supp : Finset (Fin p) := ((hashingSubsets p s).equivFin.symm (c j).1).1
        if i ∈ supp then (if (c j).2 i then 1 / √(s : ℝ) else -(1 / √(s : ℝ))) else 0 := rfl

/-- Every matrix constructed by `hashingMatrixOf` is an `s`-hashing matrix. -/
theorem isHashingMatrix_hashingMatrixOf {p n s : ℕ} (hsp : s ≤ p)
    (c : Fin n → Fin (hashingSubsets p s).card × (Fin p → Bool)) :
    IsHashingMatrix s (hashingMatrixOf hsp c) := by
  rw [isHashingMatrix_iff]; refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
  · let supp : Finset (Fin p) := ((hashingSubsets p s).equivFin.symm (c j).1).1
    have hsupp_card : supp.card = s := by
      have hmem := ((hashingSubsets p s).equivFin.symm (c j).1).2
      change supp ∈ hashingSubsets p s at hmem
      exact mem_hashingSubsets.mp hmem
    by_cases hs : s = 0
    · subst hs
      have hfilt : (Finset.univ.filter fun i : Fin p ↦ hashingMatrixOf hsp c i j ≠ 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _; simp [hashingMatrixOf_def]
      rw [hfilt, Finset.card_empty]
    · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
      have hne0 : (√(s : ℝ))⁻¹ ≠ 0 := by positivity
      have hfilt : (Finset.univ.filter fun i : Fin p ↦ hashingMatrixOf hsp c i j ≠ 0) = supp := by
        ext i; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and, hashingMatrixOf_def,
          Matrix.of_apply]
        by_cases hi : i ∈ supp
        · cases (c j).2 i <;> simp [supp, hi, hne0]
        · simp [supp, hi]
      rw [hfilt, hsupp_card]
  · simp only [hashingMatrixOf_def, Matrix.of_apply]; split_ifs <;> simp

/-- Concrete probability measure of random `s`-hashing matrices on `Matrix (Fin p) (Fin n) ℝ`
(`s ≤ p`), generated from independent uniform column supports of cardinality `s` and independent
uniform `± 1 / √s` signs. -/
def hashingMatrixMeasure (p n s : ℕ) (hsp : s ≤ p) : Measure (Matrix (Fin p) (Fin n) ℝ) :=
  (Measure.pi fun _ : Fin n ↦
      uniformOn (Set.univ : Set (Fin (hashingSubsets p s).card × (Fin p → Bool)))).map
    (hashingMatrixOf hsp)

/-- Definitional unfolding of `hashingMatrixMeasure`. -/
theorem hashingMatrixMeasure_def (p n s : ℕ) (hsp : s ≤ p) :
    hashingMatrixMeasure p n s hsp =
      (Measure.pi fun _ : Fin n ↦
          uniformOn (Set.univ : Set (Fin (hashingSubsets p s).card × (Fin p → Bool)))).map
        (hashingMatrixOf hsp) := rfl

/-- For `s ≤ p`, `hashingMatrixMeasure p n s hsp` is a probability measure. -/
theorem isProbabilityMeasure_hashingMatrixMeasure (p n s : ℕ) (hsp : s ≤ p) :
    IsProbabilityMeasure (hashingMatrixMeasure p n s hsp) := by
  let _ : Nonempty (Fin (hashingSubsets p s).card) := ⟨⟨0, card_hashingSubsets_pos hsp⟩⟩
  let _ : IsProbabilityMeasure
      (uniformOn (Set.univ : Set (Fin (hashingSubsets p s).card × (Fin p → Bool)))) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [hashingMatrixMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2
    inferInstance

private lemma measurableSet_isHashingMatrix {p n s : ℕ} :
    MeasurableSet {S : Matrix (Fin p) (Fin n) ℝ | IsHashingMatrix s S} := by
  have hcard_meas (j : Fin n) : MeasurableSet
      {S : Matrix (Fin p) (Fin n) ℝ |
        (Finset.univ.filter fun i : Fin p ↦ S i j ≠ 0).card = s} := by
    let cnt : Matrix (Fin p) (Fin n) ℝ → ℕ := fun S ↦ ∑ i : Fin p, if S i j = 0 then 0 else 1
    have hcnt_eq (S : Matrix (Fin p) (Fin n) ℝ) :
        (Finset.univ.filter fun i : Fin p ↦ S i j ≠ 0).card = cnt S := by
      simp [cnt, Finset.card_filter]
    have hcnt_meas : Measurable cnt := Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite
      ((measurableSet_singleton 0).preimage (Matrix.measurable_apply (i := i) (j := j)))
      measurable_const measurable_const
    simp_rw [hcnt_eq]; exact (measurableSet_singleton s).preimage hcnt_meas
  have hentry_meas (i : Fin p) (j : Fin n) : MeasurableSet
      {S : Matrix (Fin p) (Fin n) ℝ |
        S i j = 0 ∨ S i j = 1 / √(s : ℝ) ∨ S i j = -(1 / √(s : ℝ))} :=
    ((measurableSet_singleton 0).preimage (Matrix.measurable_apply (i := i) (j := j))).union
      (((measurableSet_singleton _).preimage (Matrix.measurable_apply (i := i) (j := j))).union
        ((measurableSet_singleton _).preimage (Matrix.measurable_apply (i := i) (j := j))))
  have hset : {S : Matrix (Fin p) (Fin n) ℝ | IsHashingMatrix s S} =
      (⋂ j : Fin n, {S | (Finset.univ.filter fun i : Fin p ↦ S i j ≠ 0).card = s}) ∩
        (⋂ i : Fin p, ⋂ j : Fin n,
          {S | S i j = 0 ∨ S i j = 1 / √(s : ℝ) ∨ S i j = -(1 / √(s : ℝ))}) := by
    ext S; simp [isHashingMatrix_iff]
  rw [hset]
  exact (MeasurableSet.iInter hcard_meas).inter
    (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter (hentry_meas i))

/-- Under `hashingMatrixMeasure p n s hsp`, almost every matrix is an `s`-hashing matrix and hence
satisfies `‖Sᵀ‖ ≤ √n` (`Qmax = √n`). -/
theorem ae_isHashingMatrix_and_opNorm_le_hashingMatrixMeasure (p n s : ℕ) (hsp : s ≤ p) :
    (∀ᵐ S ∂hashingMatrixMeasure p n s hsp, IsHashingMatrix s S) ∧
      (∀ᵐ S ∂hashingMatrixMeasure p n s hsp, ‖Sᵀ‖ ≤ √(n : ℝ)) := by
  have hae : ∀ᵐ S ∂hashingMatrixMeasure p n s hsp, IsHashingMatrix s S := by
    rw [hashingMatrixMeasure_def, ae_map_iff (measurable_of_finite _).aemeasurable
      measurableSet_isHashingMatrix]
    exact ae_of_all _ fun c ↦ isHashingMatrix_hashingMatrixOf hsp c
  exact ⟨hae, hae.mono fun S hS ↦ hS.opNorm_transpose_le_sqrt⟩

end HashingMatrices

section WithoutReplacementMGF

private lemma chebyshev_sum_nonpos {p : ℕ} (f g : Fin p → ℝ)
    (h : ∀ u v : Fin p, (f u - f v) * (g u - g v) ≤ 0) :
    (p : ℝ) * ∑ i : Fin p, f i * g i ≤ (∑ i : Fin p, f i) * ∑ i : Fin p, g i := by
  have hsum : ∑ u : Fin p, ∑ v : Fin p, (f u - f v) * (g u - g v) ≤ 0 :=
    Finset.sum_nonpos fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ h _ _
  have hexpand : ∑ u : Fin p, ∑ v : Fin p, (f u - f v) * (g u - g v) =
      2 * ((p : ℝ) * ∑ i : Fin p, f i * g i - (∑ i : Fin p, f i) * ∑ i : Fin p, g i) := by
    have h1 : (∑ u : Fin p, ∑ v : Fin p, f u * g u) = (p : ℝ) * ∑ u : Fin p, f u * g u := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h2 : (∑ u : Fin p, ∑ v : Fin p, f v * g u) = (∑ v : Fin p, f v) * ∑ u : Fin p, g u := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h3 : (∑ u : Fin p, ∑ v : Fin p, f u * g v) = (∑ u : Fin p, f u) * ∑ v : Fin p, g v := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h4 : (∑ u : Fin p, ∑ v : Fin p, f v * g v) = (p : ℝ) * ∑ v : Fin p, f v * g v := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, h1, h2, h3, h4]
    ring
  linarith

private lemma powersetCard_erase_eq_filter {p k : ℕ} (i : Fin p) :
    ((Finset.univ : Finset (Fin p)).erase i).powersetCard k =
      ((Finset.univ : Finset (Fin p)).powersetCard k).filter (fun I ↦ i ∉ I) := by
  ext I; simp [Finset.mem_powersetCard, Finset.subset_erase, and_comm]

private lemma sum_mul_powersetCard_erase {p k : ℕ} (a : Fin p → ℝ) :
    ∑ i : Fin p, a i *
        ∑ I ∈ ((Finset.univ : Finset (Fin p)).erase i).powersetCard k, ∏ r ∈ I, a r =
      ((k + 1 : ℕ) : ℝ) *
        ∑ J ∈ (Finset.univ : Finset (Fin p)).powersetCard (k + 1), ∏ r ∈ J, a r := by
  have hlhs :
      ∑ i : Fin p, a i *
          ∑ I ∈ ((Finset.univ : Finset (Fin p)).erase i).powersetCard k, ∏ r ∈ I, a r =
        ∑ x ∈ (Finset.univ : Finset (Fin p)).sigma
            (fun i ↦ ((Finset.univ : Finset (Fin p)).erase i).powersetCard k),
          a x.1 * ∏ r ∈ x.2, a r := by
    rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hrhs :
      ((k + 1 : ℕ) : ℝ) *
          ∑ J ∈ (Finset.univ : Finset (Fin p)).powersetCard (k + 1), ∏ r ∈ J, a r =
        ∑ y ∈ ((Finset.univ : Finset (Fin p)).powersetCard (k + 1)).sigma (fun J ↦ J),
          ∏ r ∈ y.1, a r := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    rw [Finset.mem_powersetCard] at hJ
    dsimp only
    rw [Finset.sum_const, hJ.2, nsmul_eq_mul]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun x _ ↦ ⟨insert x.1 x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, I⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_erase] at hx ⊢
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hx.1.2, hx.2]⟩,
      Finset.mem_insert_self i I⟩
  · rintro ⟨i₁, I₁⟩ hx₁ ⟨i₂, I₂⟩ hx₂ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_erase] at hx₁ hx₂
    have hi : i₁ = i₂ := congrArg Sigma.snd h
    subst hi
    have heq := congrArg (fun S : Finset (Fin p) ↦ S.erase i₁) (congrArg Sigma.fst h)
    rw [Finset.erase_insert hx₁.1.2, Finset.erase_insert hx₂.1.2] at heq
    exact congrArg (Sigma.mk i₁) heq
  · rintro ⟨J, i⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hy
    refine ⟨⟨i, J.erase i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.subset_erase]
      exact ⟨⟨Finset.subset_univ _, Finset.notMem_erase i J⟩,
        by rw [Finset.card_erase_of_mem hy.2, hy.1.2]; omega⟩
    · ext <;> simp [Finset.insert_erase hy.2]
  · rintro ⟨i, I⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_erase] at hx
    exact (Finset.prod_insert hx.1.2).symm

private lemma sum_powersetCard_erase {p k : ℕ} (a : Fin p → ℝ) :
    ∑ i : Fin p, ∑ I ∈ ((Finset.univ : Finset (Fin p)).erase i).powersetCard k, ∏ r ∈ I, a r =
      ((p - k : ℕ) : ℝ) *
        ∑ I ∈ (Finset.univ : Finset (Fin p)).powersetCard k, ∏ r ∈ I, a r := by
  simp_rw [powersetCard_erase_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  rw [Finset.mem_powersetCard] at hI
  have hfilt : (Finset.univ.filter fun i : Fin p ↦ i ∉ I) = Finset.univ \ I := by ext; simp
  have hcard : (Finset.univ.filter fun i : Fin p ↦ i ∉ I).card = p - k := by
    rw [hfilt, Finset.card_sdiff_of_subset hI.1, Finset.card_univ, Fintype.card_fin, hI.2]
  simp [Finset.sum_ite, hcard, Finset.sum_const, nsmul_eq_mul]

private lemma powersetCard_erase_sub_le {p k : ℕ} {a : Fin p → ℝ} (ha : ∀ i, 0 ≤ a i)
    (u v : Fin p) :
    let g := fun i : Fin p ↦
      ∑ I ∈ ((Finset.univ : Finset (Fin p)).erase i).powersetCard k, ∏ r ∈ I, a r
    (a u - a v) * (g u - g v) ≤ 0 := by
  classical
  intro g
  by_cases huv : u = v
  · subst huv; simp
  cases k with
  | zero =>
    have hconst (i : Fin p) : g i = 1 := by simp [g, Finset.powersetCard_zero]
    rw [hconst u, hconst v]; simp
  | succ m =>
    let Uuv : Finset (Fin p) := (Finset.univ.erase u).erase v
    let C : ℝ := ∑ I ∈ Uuv.powersetCard (m + 1), ∏ r ∈ I, a r
    let R : ℝ := ∑ J ∈ Uuv.powersetCard m, ∏ r ∈ J, a r
    have hR_nonneg : 0 ≤ R :=
      Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun r _ ↦ ha r
    have hsplit (x y : Fin p) (hxy : x ≠ y) :
        (∑ I ∈ ((Finset.univ : Finset (Fin p)).erase x).powersetCard (m + 1), ∏ r ∈ I, a r) =
          (∑ I ∈ ((Finset.univ.erase x).erase y).powersetCard (m + 1), ∏ r ∈ I, a r) +
            a y * ∑ J ∈ ((Finset.univ.erase x).erase y).powersetCard m, ∏ r ∈ J, a r := by
      have hsub : ((Finset.univ.erase x).erase y).powersetCard (m + 1) =
          ((Finset.univ.erase x).powersetCard (m + 1)).filter (fun I ↦ y ∉ I) := by
        ext I; simp [Finset.mem_powersetCard, Finset.subset_erase]; tauto
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ.erase x).powersetCard (m + 1))
        (fun I ↦ y ∉ I) (fun I ↦ ∏ r ∈ I, a r), hsub]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun I _ ↦ I.erase y) ?_ ?_ ?_ ?_
      · intro I hI
        simp only [Finset.mem_filter, not_not, Finset.mem_powersetCard,
          Finset.subset_erase] at hI ⊢
        exact ⟨⟨⟨Finset.subset_univ _, fun hm ↦ hI.1.1.2 (Finset.erase_subset y I hm)⟩,
          Finset.notMem_erase y I⟩, by rw [Finset.card_erase_of_mem hI.2, hI.1.2]; simp⟩
      · intro I₁ hI₁ I₂ hI₂ h
        simp only [Finset.mem_filter, not_not] at hI₁ hI₂
        have := congrArg (insert y) h
        rwa [Finset.insert_erase hI₁.2, Finset.insert_erase hI₂.2] at this
      · intro J hJ
        simp only [Finset.mem_powersetCard, Finset.subset_erase] at hJ
        refine ⟨insert y J, ?_, Finset.erase_insert hJ.1.2⟩
        simp only [Finset.mem_filter, not_not, Finset.mem_powersetCard, Finset.subset_erase]
        exact ⟨⟨⟨Finset.subset_univ _, by simp [hxy, hJ.1.1.2]⟩,
          by rw [Finset.card_insert_of_notMem hJ.1.2, hJ.2]⟩, Finset.mem_insert_self y J⟩
      · intro I hI
        simp only [Finset.mem_filter, not_not] at hI
        exact (Finset.mul_prod_erase I a hI.2).symm
    have hgu : g u = C + a v * R := hsplit u v huv
    have hcomm : (Finset.univ.erase v).erase u = Uuv := by ext; simp [Uuv, and_comm]
    have hgv : g v = C + a u * R := by
      have hc := hsplit v u (Ne.symm huv)
      rwa [hcomm] at hc
    rw [hgu, hgv]
    nlinarith [sq_nonneg (a u - a v)]

/-- **Symmetric without-replacement MGF/Maclaurin step**: for `a : Fin p → ℝ` nonnegative and
`s ≤ p`, the average of `∏ i ∈ I, a i` over `s`-element subsets of `Fin p` is at most
`((∑ i : Fin p, a i) / p) ^ s`. -/
theorem sum_powersetCard_prod_div_choose_le {p s : ℕ} (hsp : s ≤ p)
    (a : Fin p → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (((Finset.univ : Finset (Fin p)).powersetCard s).sum fun I ↦ ∏ i ∈ I, a i) /
        (p.choose s : ℝ) ≤
      ((∑ i : Fin p, a i) / p) ^ s := by
  induction s with
  | zero => simp [Finset.powersetCard_zero]
  | succ k ih =>
    have hk : k ≤ p := Nat.le_of_succ_le hsp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.succ_pos k) hsp)
    have hck_pos : (0 : ℝ) < p.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hck1_pos : (0 : ℝ) < p.choose (k + 1) := Nat.cast_pos.mpr (Nat.choose_pos hsp)
    let g : Fin p → ℝ :=
      fun i ↦ ∑ I ∈ ((Finset.univ : Finset (Fin p)).erase i).powersetCard k, ∏ r ∈ I, a r
    have hcheb := chebyshev_sum_nonpos a g (powersetCard_erase_sub_le ha)
    rw [sum_mul_powersetCard_erase, sum_powersetCard_erase] at hcheb
    let S : ℕ → ℝ :=
      fun m ↦ ((Finset.univ : Finset (Fin p)).powersetCard m).sum fun I ↦ ∏ i ∈ I, a i
    let A : ℝ := ∑ i : Fin p, a i
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ ha i
    have hmul_eq : (p.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (p.choose k : ℝ) * ((p - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq p k
    have hstep : S (k + 1) / (p.choose (k + 1) : ℝ) ≤ (A / p) * (S k / (p.choose k : ℝ)) := by
      have hle : (p : ℝ) * (((k + 1 : ℕ) : ℝ) * S (k + 1)) ≤ A * (((p - k : ℕ) : ℝ) * S k) := hcheb
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [div_le_iff₀ hck1_pos]
      calc S (k + 1) = (p : ℝ) * (((k + 1 : ℕ) : ℝ) * S (k + 1)) /
            ((p : ℝ) * ((k + 1 : ℕ) : ℝ)) := by field_simp [hp_pos.ne', hk1_ne]
        _ ≤ (A * (((p - k : ℕ) : ℝ) * S k)) / ((p : ℝ) * ((k + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hle (by positivity)
        _ = (A / p) * (S k / (p.choose k : ℝ)) * (p.choose (k + 1) : ℝ) := by
            have hchoose_eq : ((p - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) =
                (p.choose (k + 1) : ℝ) / (p.choose k : ℝ) := by
              rw [div_eq_div_iff hk1_ne hck_pos.ne']; linarith
            calc (A * (((p - k : ℕ) : ℝ) * S k)) / ((p : ℝ) * ((k + 1 : ℕ) : ℝ))
                = (A / p) * (((p - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * S k := by ring
              _ = (A / p) * ((p.choose (k + 1) : ℝ) / (p.choose k : ℝ)) * S k := by
                  rw [hchoose_eq]
              _ = (A / p) * (S k / (p.choose k : ℝ)) * (p.choose (k + 1) : ℝ) := by ring
    calc S (k + 1) / (p.choose (k + 1) : ℝ)
        ≤ (A / p) * (S k / (p.choose k : ℝ)) := hstep
      _ ≤ (A / p) * ((A / p) ^ k) :=
          mul_le_mul_of_nonneg_left (ih hk) (div_nonneg hA_nonneg hp_pos.le)
      _ = (A / p) ^ (k + 1) := by ring

private lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by linarith : (0 : ℝ) ≤ 1 - x) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  nlinarith [Real.exp_one_lt_d9]

/-- **Without-replacement exponential MGF bound**: for `s ≤ p`, `0 ≤ η ≤ 1`, and weights
`w : Fin p → ℝ` with `0 ≤ w i ≤ 1` and `∑ i, w i ≤ s`,
`E_{I ~ powersetCard s}[exp (η * ∑ i ∈ I, w i)] ≤ exp (2 * η * s^2 / p)`. -/
theorem integral_uniformOn_hashingSubsets_exp_le {p s : ℕ} (hsp : s ≤ p)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {w : Fin p → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsum : ∑ i : Fin p, w i ≤ s) :
    ∫ I, Real.exp (η * ∑ i ∈ I, w i)
        ∂uniformOn (hashingSubsets p s : Set (Finset (Fin p))) ≤
      Real.exp (2 * η * (s : ℝ) ^ 2 / p) := by
  by_cases hs : s = 0
  · subst hs
    have hunif : IsProbabilityMeasure
        (uniformOn (hashingSubsets p 0 : Set (Finset (Fin p)))) :=
      isProbabilityMeasure_uniformOn (hashingSubsets p 0).finite_toSet (by
        rw [Finset.coe_nonempty, ← Finset.card_pos, card_hashingSubsets]
        exact Nat.choose_pos hsp)
    have hae : ∀ᵐ I ∂uniformOn (hashingSubsets p 0 : Set (Finset (Fin p))),
        I ∈ hashingSubsets p 0 := by
      have hempty : (hashingSubsets p 0 : Set (Finset (Fin p))) ∩
          {a | a ∉ hashingSubsets p 0} = ∅ := by ext; simp
      rw [ae_iff, uniformOn, cond_apply (hashingSubsets p 0).finite_toSet.measurableSet,
        hempty, measure_empty, mul_zero]
    have hconst : (fun I : Finset (Fin p) ↦ Real.exp (η * ∑ i ∈ I, w i)) =ᵐ[
        uniformOn (hashingSubsets p 0 : Set (Finset (Fin p)))] fun _ ↦ (1 : ℝ) :=
      hae.mono fun I hI ↦ by simp [Finset.card_eq_zero.mp (mem_hashingSubsets.mp hI)]
    rw [integral_congr_ae hconst, integral_const, probReal_univ, one_smul]; simp
  · have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (hs_pos.trans hsp)
    rw [Finset.integral_uniformOn_finset, smul_eq_mul, inv_mul_eq_div, card_hashingSubsets,
      hashingSubsets_def]
    have hprod_eq (I : Finset (Fin p)) :
        Real.exp (η * ∑ i ∈ I, w i) = ∏ i ∈ I, Real.exp (η * w i) := by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod_eq]
    refine (sum_powersetCard_prod_div_choose_le hsp (fun i ↦ Real.exp (η * w i))
      fun i ↦ (Real.exp_pos _).le).trans ?_
    have hsum_exp : ∑ i : Fin p, Real.exp (η * w i) ≤ (p : ℝ) + 2 * η * s := by
      have hpt (i : Fin p) : Real.exp (η * w i) ≤ 1 + 2 * (η * w i) :=
        exp_le_one_add_two_mul (mul_nonneg hη0 (hw i).1)
          ((mul_le_mul hη1 (hw i).2 (hw i).1 zero_le_one).trans_eq (mul_one _))
      calc ∑ i : Fin p, Real.exp (η * w i)
          ≤ ∑ i : Fin p, (1 + 2 * (η * w i)) := Finset.sum_le_sum fun i _ ↦ hpt i
        _ = (p : ℝ) + 2 * η * ∑ i : Fin p, w i := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        _ ≤ (p : ℝ) + 2 * η * s := by gcongr
    have hdiv_le : (∑ i : Fin p, Real.exp (η * w i)) / p ≤ Real.exp (2 * η * s / p) := calc
      (∑ i : Fin p, Real.exp (η * w i)) / p ≤ ((p : ℝ) + 2 * η * s) / p :=
          div_le_div_of_nonneg_right hsum_exp hp_pos.le
      _ = 1 + 2 * η * s / p := by field_simp [hp_pos.ne']
      _ ≤ Real.exp (2 * η * s / p) := by linarith [Real.add_one_le_exp (2 * η * s / p)]
    calc ((∑ i : Fin p, Real.exp (η * w i)) / p) ^ s
        ≤ (Real.exp (2 * η * s / p)) ^ s :=
          pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le)
            hp_pos.le) hdiv_le s
      _ = Real.exp ((s : ℝ) * (2 * η * s / p)) := (Real.exp_nat_mul _ s).symm
      _ = Real.exp (2 * η * (s : ℝ) ^ 2 / p) := by congr 1; ring

end WithoutReplacementMGF

end Papers.arxiv_2102_12016
