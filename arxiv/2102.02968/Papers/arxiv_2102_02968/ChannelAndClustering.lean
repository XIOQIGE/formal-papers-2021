module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein A. Ammar, Raviraj Adve, Shahram
   Shahbazpanahi, Gary Boudreau, Kothapalli Srinivas, "Resource Allocation and Scheduling in
   Non-coherent User-centric Cell-free MIMO", arXiv:2102.02968 (v1),
   https://arxiv.org/abs/2102.02968. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02968.Defs
public import PaperLib.Statistics.Hierarchical.Basic
public import PaperLib.Analysis.Convex.IntervalJensen.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LMMSE Channel Estimation, HAC Pilot Assignment, and Rate Jensen Bound (`arXiv:2102.02968v1`)

This module formalizes Sections II-B, II-C (Proposition 1), and III-A (Footnote 1) of
`main.tex` (`arXiv:2102.02968v1`) under standard Lean axioms:

1. **LMMSE channel estimation and covariance structure** (Section II-B):
   Hermiticity, positive semidefiniteness, and positive definiteness of `largeScaleMat` and
   `pilotCovMat`; closed-form diagonal expressions for `lmmseEstCov` and `lmmseErrCov` with
   Loewner ordering bounds; and the exact orthogonal-group LMMSE identity
   `pilotCrossCov_mul_pilotCovMat_inv_mul_conjTranspose`.
2. **HAC tree-cut pilot assignment and Ward linkage** (Section II-C, Proposition 1):
   `hacCutClusters` backtracking from a `ProbabilityTheory.LinkageTree`, partition validity
   (`isClusterPartition_hacCutClusters`), cluster-size bound `C.card ≤ τp`, existence of an
   intra-cluster injective pilot assignment (`exists_pilotAssignment_of_hacCutClusters`), and
   Ward's exact merge variance-increase identity (`ward_merge_wcss_eq`).
3. **Jensen rate lower bound** (Section III-A, Footnote 1):
   strict convexity of `t ↦ Real.log (1 + t⁻¹)` on `(0, ∞)` (`strictConvexOn_log_one_add_inv`),
   the probability-measure rate lower bound (`rate_jensen_lower_bound`), and its exact a.e.
   equality characterization (`rate_jensen_eq_iff`).

## Source correspondence

Corresponds to Sections II-B, II-C (`prop:clustering`), and III-A (Footnote 1) of
`main.tex` (`arXiv:2102.02968v1`).
-/

public section

namespace Papers.arxiv_2102_02968

open PaperLib
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder

section ChannelEstimationProperties

/-- `largeScaleMat M β` is Hermitian for every `β : ℝ`. -/
theorem isHermitian_largeScaleMat (M : ℕ) (β : ℝ) : (largeScaleMat M β).IsHermitian := by
  rw [largeScaleMat_eq_smul_one]
  exact IsSelfAdjoint.smul (Complex.conj_ofReal β) Matrix.isHermitian_one

/-- `largeScaleMat M β` is positive semidefinite whenever `0 ≤ β`. -/
theorem posSemidef_largeScaleMat (M : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (largeScaleMat M β).PosSemidef := by
  rw [largeScaleMat_def]
  exact Matrix.PosSemidef.diagonal fun _ ↦ Complex.zero_le_real.mpr hβ

/-- `largeScaleMat M β` is positive definite whenever `0 < β`. -/
theorem posDef_largeScaleMat (M : ℕ) {β : ℝ} (hβ : 0 < β) :
    (largeScaleMat M β).PosDef := by
  rw [largeScaleMat_def]
  exact Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr hβ

private lemma isHermitian_vecMulVec_kronecker_one {M τp : ℕ} (v : Fin τp → ℂ) :
    (Matrix.kronecker (Matrix.vecMulVec v (star v))
      (1 : Matrix (Fin M) (Fin M) ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.kronecker, Matrix.conjTranspose_kronecker,
    (Matrix.isHermitian_vecMulVec_self_star v).eq, Matrix.conjTranspose_one]

private lemma dotProduct_mulVec_vecMulVec_kronecker_one {M τp : ℕ} (v : Fin τp → ℂ)
    (x : Fin τp × Fin M → ℂ) :
    star x ⬝ᵥ ((Matrix.kronecker (Matrix.vecMulVec v (star v))
      (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ x) =
      ∑ i : Fin M, ((‖∑ t : Fin τp, star (v t) * x (t, i)‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply]
  have hterm : ∀ t : Fin τp, ∀ i : Fin M,
      star (x (t, i)) * ∑ t' : Fin τp, ∑ j : Fin M,
        v t * star (v t') * (1 : Matrix (Fin M) (Fin M) ℂ) i j * x (t', j) =
        (star (x (t, i)) * v t) * ∑ t' : Fin τp, star (v t') * x (t', i) := by
    intro t i
    have hinner : ∀ t' : Fin τp,
        (∑ j : Fin M, v t * star (v t') * (1 : Matrix (Fin M) (Fin M) ℂ) i j * x (t', j)) =
          v t * (star (v t') * x (t', i)) := by
      intro t'
      have h1 : ∀ j : Fin M,
          v t * star (v t') * (1 : Matrix (Fin M) (Fin M) ℂ) i j * x (t', j) =
            if i = j then v t * (star (v t') * x (t', j)) else 0 := by
        intro j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij, mul_assoc]
      simp_rw [h1, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hinner, ← Finset.mul_sum]
    ring
  calc ∑ t : Fin τp, ∑ i : Fin M,
        star (x (t, i)) * ∑ t' : Fin τp, ∑ j : Fin M,
          v t * star (v t') * (1 : Matrix (Fin M) (Fin M) ℂ) i j * x (t', j)
      = ∑ t : Fin τp, ∑ i : Fin M,
          (star (x (t, i)) * v t) * ∑ t' : Fin τp, star (v t') * x (t', i) := by
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ hterm t i
    _ = ∑ i : Fin M,
          (∑ t : Fin τp, star (x (t, i)) * v t) * ∑ t' : Fin τp, star (v t') * x (t', i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_mul]
    _ = ∑ i : Fin M, ((‖∑ t : Fin τp, star (v t) * x (t, i)‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hconj : star (∑ t : Fin τp, star (v t) * x (t, i)) =
            ∑ t : Fin τp, star (x (t, i)) * v t := by
          simp only [star_sum, star_mul, star_star]
        rw [← hconj, Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]

private lemma posSemidef_vecMulVec_kronecker_one {M τp : ℕ} (v : Fin τp → ℂ) :
    (Matrix.kronecker (Matrix.vecMulVec v (star v))
      (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_vecMulVec_kronecker_one v) fun x ↦ ?_
  rw [dotProduct_mulVec_vecMulVec_kronecker_one]
  exact Finset.sum_nonneg fun _ _ ↦ Complex.zero_le_real.mpr (sq_nonneg _)

/-- The received pilot covariance matrix `pilotCovMat` is Hermitian. -/
theorem isHermitian_pilotCovMat {B U : Type*} [Fintype U] (M τp : ℕ) (pPilot : U → ℝ)
    (β : B → U → ℝ) (Φ : U → EuclideanSpace ℂ (Fin τp)) (σZSq : ℝ) (r : B) :
    (pilotCovMat M τp pPilot β Φ σZSq r).IsHermitian := by
  rw [pilotCovMat_def]
  refine Matrix.IsHermitian.add ?_ ?_
  · refine isSelfAdjoint_sum Finset.univ fun u _ ↦ ?_
    exact IsSelfAdjoint.smul (Complex.conj_ofReal (pPilot u * β r u))
      (isHermitian_vecMulVec_kronecker_one (Φ u).ofLp)
  · exact IsSelfAdjoint.smul (Complex.conj_ofReal σZSq) Matrix.isHermitian_one

/-- `pilotCovMat` is positive semidefinite when transmit powers, large-scale fading gains, and
noise variance are nonnegative. -/
theorem posSemidef_pilotCovMat {B U : Type*} [Fintype U] (M τp : ℕ) {pPilot : U → ℝ}
    {β : B → U → ℝ} (Φ : U → EuclideanSpace ℂ (Fin τp)) {σZSq : ℝ} (r : B)
    (hp : ∀ u, 0 ≤ pPilot u) (hβ : ∀ u, 0 ≤ β r u) (hσ : 0 ≤ σZSq) :
    (pilotCovMat M τp pPilot β Φ σZSq r).PosSemidef := by
  rw [pilotCovMat_def]
  refine Matrix.PosSemidef.add ?_ ?_
  · refine Matrix.posSemidef_sum Finset.univ fun u _ ↦ ?_
    exact (posSemidef_vecMulVec_kronecker_one (Φ u).ofLp).smul
      (Complex.zero_le_real.mpr (mul_nonneg (hp u) (hβ u)))
  · exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hσ)

/-- `pilotCovMat` is positive definite when transmit powers and large-scale fading gains are
nonnegative and noise variance is strictly positive. -/
theorem posDef_pilotCovMat {B U : Type*} [Fintype U] (M τp : ℕ) {pPilot : U → ℝ}
    {β : B → U → ℝ} (Φ : U → EuclideanSpace ℂ (Fin τp)) {σZSq : ℝ} (r : B)
    (hp : ∀ u, 0 ≤ pPilot u) (hβ : ∀ u, 0 ≤ β r u) (hσ : 0 < σZSq) :
    (pilotCovMat M τp pPilot β Φ σZSq r).PosDef := by
  rw [pilotCovMat_def]
  refine Matrix.PosDef.posSemidef_add ?_ ?_
  · refine Matrix.posSemidef_sum Finset.univ fun u _ ↦ ?_
    exact (posSemidef_vecMulVec_kronecker_one (Φ u).ofLp).smul
      (Complex.zero_le_real.mpr (mul_nonneg (hp u) (hβ u)))
  · have hdiag : ((σZSq : ℝ) : ℂ) • (1 : Matrix (Fin τp × Fin M) (Fin τp × Fin M) ℂ) =
        Matrix.diagonal fun _ ↦ (σZSq : ℂ) := by
      ext p q
      by_cases hpq : p = q <;> simp [hpq]
    rw [hdiag]
    exact Matrix.PosDef.diagonal fun _ ↦ Complex.zero_lt_real.mpr hσ

private lemma inv_ofReal_smul_one {M : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (((c : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)))⁻¹ = (c⁻¹ : ℂ) • 1 := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hc, Complex.ofReal_one, one_smul]

/-- Closed-form diagonal expression for the LMMSE channel estimate covariance `lmmseEstCov` when
`D r u = largeScaleMat M (β r u)`. -/
theorem lmmseEstCov_largeScale {B U : Type*} (M : ℕ) (β : B → U → ℝ)
    (coPilot : U → Finset U) {pPilot σZSq : ℝ} (hp : 0 < pPilot) (hσ : 0 < σZSq)
    (r : B) (u : U) (hβ : ∀ u', 0 ≤ β r u') :
    lmmseEstCov (fun r' u' ↦ largeScaleMat M (β r' u')) coPilot pPilot σZSq r u =
      largeScaleMat M (β r u ^ 2 / ((∑ u' ∈ coPilot u, β r u') + σZSq / pPilot)) := by
  let denom : ℝ := (∑ u' ∈ coPilot u, β r u') + σZSq / pPilot
  have hsum_nn : 0 ≤ ∑ u' ∈ coPilot u, β r u' := Finset.sum_nonneg fun u' _ ↦ hβ u'
  have hdenom_pos : 0 < denom := by positivity
  rw [lmmseEstCov_def]
  simp only [largeScaleMat_eq_smul_one]
  have hsum : (∑ u' ∈ coPilot u, (β r u' : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) +
      ((σZSq / pPilot : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
      (denom : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, ← add_smul, ← Complex.ofReal_add]
  rw [hsum, inv_ofReal_smul_one hdenom_pos.ne']
  simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
  congr 1
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [div_eq_mul_inv]
  ring

/-- Closed-form diagonal expression for the LMMSE channel estimation error covariance
`lmmseErrCov` when `D r u = largeScaleMat M (β r u)`. -/
theorem lmmseErrCov_largeScale {B U : Type*} (M : ℕ) (β : B → U → ℝ)
    (coPilot : U → Finset U) {pPilot σZSq : ℝ} (hp : 0 < pPilot) (hσ : 0 < σZSq)
    (r : B) (u : U) (hβ : ∀ u', 0 ≤ β r u') :
    lmmseErrCov (fun r' u' ↦ largeScaleMat M (β r' u')) coPilot pPilot σZSq r u =
      largeScaleMat M
        (β r u - β r u ^ 2 / ((∑ u' ∈ coPilot u, β r u') + σZSq / pPilot)) := by
  rw [lmmseErrCov_def, lmmseEstCov_largeScale M β coPilot hp hσ r u hβ]
  simp only [largeScaleMat_eq_smul_one, ← sub_smul, Complex.ofReal_sub]

/-- `lmmseEstCov` on diagonal large-scale covariances is positive semidefinite. -/
theorem posSemidef_lmmseEstCov_largeScale {B U : Type*} (M : ℕ) (β : B → U → ℝ)
    (coPilot : U → Finset U) {pPilot σZSq : ℝ} (hp : 0 < pPilot) (hσ : 0 < σZSq)
    (r : B) (u : U) (hβ : ∀ u', 0 ≤ β r u') :
    (lmmseEstCov (fun r' u' ↦ largeScaleMat M (β r' u')) coPilot pPilot σZSq r u).PosSemidef := by
  rw [lmmseEstCov_largeScale M β coPilot hp hσ r u hβ]
  have hsum_nn : 0 ≤ ∑ u' ∈ coPilot u, β r u' := Finset.sum_nonneg fun u' _ ↦ hβ u'
  exact posSemidef_largeScaleMat M (by positivity)

private lemma beta_sub_estGain_nonneg {B U : Type*} (β : B → U → ℝ) (coPilot : U → Finset U)
    {pPilot σZSq : ℝ} (hp : 0 < pPilot) (hσ : 0 < σZSq) (r : B) (u : U)
    (hu : u ∈ coPilot u) (hβ : ∀ u', 0 ≤ β r u') :
    0 ≤ β r u - β r u ^ 2 / ((∑ u' ∈ coPilot u, β r u') + σZSq / pPilot) := by
  let denom : ℝ := (∑ u' ∈ coPilot u, β r u') + σZSq / pPilot
  have hle : β r u ≤ ∑ u' ∈ coPilot u, β r u' := Finset.single_le_sum (fun u' _ ↦ hβ u') hu
  have hdiff : 0 < denom - β r u := by
    have : 0 < σZSq / pPilot := div_pos hσ hp
    linarith
  have hdenom : 0 < denom := by linarith [hβ u]
  have heq : β r u - β r u ^ 2 / denom = β r u * (denom - β r u) / denom := by
    field_simp [hdenom.ne']
  rw [heq]
  have hβu : 0 ≤ β r u := hβ u
  positivity

/-- `lmmseErrCov` on diagonal large-scale covariances is positive semidefinite when
`u ∈ coPilot u`. -/
theorem posSemidef_lmmseErrCov_largeScale {B U : Type*} (M : ℕ) (β : B → U → ℝ)
    (coPilot : U → Finset U) {pPilot σZSq : ℝ} (hp : 0 < pPilot) (hσ : 0 < σZSq)
    (r : B) (u : U) (hu : u ∈ coPilot u) (hβ : ∀ u', 0 ≤ β r u') :
    (lmmseErrCov (fun r' u' ↦ largeScaleMat M (β r' u')) coPilot pPilot σZSq r u).PosSemidef := by
  rw [lmmseErrCov_largeScale M β coPilot hp hσ r u hβ]
  exact posSemidef_largeScaleMat M (beta_sub_estGain_nonneg β coPilot hp hσ r u hu hβ)

/-- `lmmseErrCov` on diagonal large-scale covariances is positive definite when `u ∈ coPilot u`
and `0 < β r u`. -/
theorem posDef_lmmseErrCov_largeScale {B U : Type*} (M : ℕ) (β : B → U → ℝ)
    (coPilot : U → Finset U) {pPilot σZSq : ℝ} (hp : 0 < pPilot) (hσ : 0 < σZSq)
    (r : B) (u : U) (hu : u ∈ coPilot u) (hβ : ∀ u', 0 ≤ β r u') (hβu : 0 < β r u) :
    (lmmseErrCov (fun r' u' ↦ largeScaleMat M (β r' u')) coPilot pPilot σZSq r u).PosDef := by
  rw [lmmseErrCov_largeScale M β coPilot hp hσ r u hβ]
  refine posDef_largeScaleMat M ?_
  let denom : ℝ := (∑ u' ∈ coPilot u, β r u') + σZSq / pPilot
  have hle : β r u ≤ ∑ u' ∈ coPilot u, β r u' := Finset.single_le_sum (fun u' _ ↦ hβ u') hu
  have hdiff : 0 < denom - β r u := by
    have : 0 < σZSq / pPilot := div_pos hσ hp
    linarith
  have hdenom : 0 < denom := by linarith
  have heq : β r u - β r u ^ 2 / denom = β r u * (denom - β r u) / denom := by
    field_simp [hdenom.ne']
  rw [heq]
  positivity

/-- Loewner upper bound `{\bm \Psi}_{ru} \le {\bf D}_{ru}` for diagonal large-scale covariances.
-/
theorem lmmseEstCov_le_largeScaleMat {B U : Type*} (M : ℕ) (β : B → U → ℝ)
    (coPilot : U → Finset U) {pPilot σZSq : ℝ} (hp : 0 < pPilot) (hσ : 0 < σZSq)
    (r : B) (u : U) (hu : u ∈ coPilot u) (hβ : ∀ u', 0 ≤ β r u') :
    lmmseEstCov (fun r' u' ↦ largeScaleMat M (β r' u')) coPilot pPilot σZSq r u ≤
      largeScaleMat M (β r u) := by
  rw [Matrix.le_iff, ← lmmseErrCov_def (fun r' u' ↦ largeScaleMat M (β r' u'))]
  exact posSemidef_lmmseErrCov_largeScale M β coPilot hp hσ r u hu hβ

/-- Loewner upper bound `{\bm \Theta}_{ru} \le {\bf D}_{ru}` for diagonal large-scale covariances.
-/
theorem lmmseErrCov_le_largeScaleMat {B U : Type*} (M : ℕ) (β : B → U → ℝ)
    (coPilot : U → Finset U) {pPilot σZSq : ℝ} (hp : 0 < pPilot) (hσ : 0 < σZSq)
    (r : B) (u : U) (hβ : ∀ u', 0 ≤ β r u') :
    lmmseErrCov (fun r' u' ↦ largeScaleMat M (β r' u')) coPilot pPilot σZSq r u ≤
      largeScaleMat M (β r u) := by
  rw [Matrix.le_iff, lmmseErrCov_def (fun r' u' ↦ largeScaleMat M (β r' u')), sub_sub_cancel]
  exact posSemidef_lmmseEstCov_largeScale M β coPilot hp hσ r u hβ

private lemma dotProduct_self_eq_one_of_norm_eq_one {τp : ℕ} {v : EuclideanSpace ℂ (Fin τp)}
    (hv : ‖v‖ = 1) : star v.ofLp ⬝ᵥ v.ofLp = 1 := by
  have hsq : ∑ t : Fin τp, ‖v t‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq v, hv, one_pow]
  have hsum : star v.ofLp ⬝ᵥ v.ofLp =
      ∑ t : Fin τp, ((‖v t‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  rw [hsum, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]

private lemma crossBasis_mul_kronecker {M τp : ℕ} (ϕ ψ : Fin τp → ℂ) :
    (Matrix.of fun i : Fin M ↦ fun p : Fin τp × Fin M ↦
        star (ϕ p.1) * if i = p.2 then 1 else 0) *
      Matrix.kronecker (Matrix.vecMulVec ψ (star ψ)) (1 : Matrix (Fin M) (Fin M) ℂ) =
      (star ϕ ⬝ᵥ ψ) • Matrix.of fun i : Fin M ↦ fun p : Fin τp × Fin M ↦
        star (ψ p.1) * if i = p.2 then 1 else 0 := by
  ext i p
  rcases p with ⟨t₂, j₂⟩
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.of_apply, Matrix.kronecker, Matrix.kronecker_apply, Matrix.vecMulVec_apply,
    Matrix.one_apply]
  have hinner : ∀ t₁ : Fin τp,
      (∑ j₁ : Fin M,
        (star (ϕ t₁) * if i = j₁ then (1 : ℂ) else 0) *
          (ψ t₁ * star (ψ t₂) * if j₁ = j₂ then (1 : ℂ) else 0)) =
        (star (ϕ t₁) * ψ t₁) * (star (ψ t₂) * if i = j₂ then (1 : ℂ) else 0) := by
    intro t₁
    have hterm : ∀ j₁ : Fin M,
        (star (ϕ t₁) * if i = j₁ then (1 : ℂ) else 0) *
          (ψ t₁ * star (ψ t₂) * if j₁ = j₂ then (1 : ℂ) else 0) =
          if i = j₁ then
            (star (ϕ t₁) * ψ t₁) * (star (ψ t₂) * if i = j₂ then (1 : ℂ) else 0)
          else 0 := by
      intro j₁
      by_cases hij : i = j₁
      · subst hij; simp [mul_left_comm, mul_comm]
      · simp [hij]
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine (Finset.sum_congr rfl fun t₁ _ ↦ hinner t₁).trans ?_
  rw [← Finset.sum_mul]

private lemma crossBasis_mul_conjTranspose {M τp : ℕ} {ϕ : EuclideanSpace ℂ (Fin τp)}
    (hϕ : ‖ϕ‖ = 1) :
    (Matrix.of fun i : Fin M ↦
        fun p : Fin τp × Fin M ↦ star (ϕ p.1) * if i = p.2 then 1 else 0) *
      (Matrix.of fun i : Fin M ↦
        fun p : Fin τp × Fin M ↦ star (ϕ p.1) * if i = p.2 then 1 else 0)ᴴ =
      (1 : Matrix (Fin M) (Fin M) ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, star_mul, star_star, Matrix.one_apply]
  have hterm : ∀ t : Fin τp,
      (∑ k : Fin M,
        (star (ϕ t) * if i = k then (1 : ℂ) else 0) *
          (star (if j = k then (1 : ℂ) else 0) * ϕ t)) =
        if i = j then star (ϕ t) * ϕ t else 0 := by
    intro t
    have hinner : ∀ k : Fin M,
        (star (ϕ t) * if i = k then (1 : ℂ) else 0) *
          (star (if j = k then (1 : ℂ) else 0) * ϕ t) =
          if i = k then (if i = j then star (ϕ t) * ϕ t else 0) else 0 := by
      intro k
      by_cases hik : i = k <;> by_cases hjk : j = k <;> by_cases hij : i = j
      · simp [hik, hjk]
      · exact absurd (hik.trans hjk.symm) hij
      · exact absurd (hij.symm.trans hik) hjk
      · have hkj : k ≠ j := fun h ↦ hjk h.symm
        simp [hik, hjk, hkj]
      · simp [hik]
      · simp [hik]
      · simp [hik]
      · simp [hik]
    simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hterm]
  by_cases hij : i = j
  · simp only [hij, ite_true]
    simpa [dotProduct] using dotProduct_self_eq_one_of_norm_eq_one hϕ
  · simp [hij]

/-- Exact LMMSE covariance identity for orthogonal pilot groups: when co-pilot users share the
same unit-norm pilot sequence and transmit power while non-co-pilot users have orthogonal pilots,
`{\bf R}_{ru} {\bf R}_r^{-1} {\bf R}_{ru}^H = {\bm \Psi}_{ru}`. -/
theorem pilotCrossCov_mul_pilotCovMat_inv_mul_conjTranspose {B U P : Type*} [Fintype U]
    [DecidableEq P] (M τp : ℕ) (pilotOf : U → P) (pPilot : U → ℝ) (β : B → U → ℝ)
    (Φ : U → EuclideanSpace ℂ (Fin τp)) (σZSq : ℝ) (r : B) (u : U)
    (hSame : ∀ u' ∈ coPilotUsers pilotOf u, Φ u' = Φ u ∧ pPilot u' = pPilot u)
    (hOrth : ∀ u' ∉ coPilotUsers pilotOf u, star (Φ u').ofLp ⬝ᵥ (Φ u).ofLp = 0)
    (hNorm : ‖Φ u‖ = 1) (hNonneg : ∀ u', 0 ≤ pPilot u' ∧ 0 ≤ β r u')
    (hp : 0 < pPilot u) (hσ : 0 < σZSq) :
    pilotCrossCov M τp (pPilot u) (β r u) (Φ u) *
        (pilotCovMat M τp pPilot β Φ σZSq r)⁻¹ *
        (pilotCrossCov M τp (pPilot u) (β r u) (Φ u))ᴴ =
      lmmseEstCov (fun r' u' ↦ largeScaleMat M (β r' u'))
        (coPilotUsers pilotOf) (pPilot u) σZSq r u := by
  classical
  let K : Matrix (Fin M) (Fin τp × Fin M) ℂ :=
    Matrix.of fun i p ↦ star (Φ u p.1) * if i = p.2 then 1 else 0
  let Rru := pilotCrossCov M τp (pPilot u) (β r u) (Φ u)
  let Rr := pilotCovMat M τp pPilot β Φ σZSq r
  let S : ℝ := (∑ u' ∈ coPilotUsers pilotOf u, β r u') + σZSq / pPilot u
  have hS_pos : 0 < S := by
    have hsum_nn : 0 ≤ ∑ u' ∈ coPilotUsers pilotOf u, β r u' :=
      Finset.sum_nonneg fun u' _ ↦ (hNonneg u').2
    have hdiv : 0 < σZSq / pPilot u := div_pos hσ hp
    linarith
  have hK_mul_term : ∀ u' : U,
      ((pPilot u' * β r u' : ℝ) : ℂ) •
        (K * Matrix.kronecker (Matrix.vecMulVec (Φ u').ofLp (star (Φ u').ofLp))
          (1 : Matrix (Fin M) (Fin M) ℂ)) =
        if u' ∈ coPilotUsers pilotOf u then ((pPilot u * β r u' : ℝ) : ℂ) • K else 0 := by
    intro u'
    rw [crossBasis_mul_kronecker]
    by_cases hu' : u' ∈ coPilotUsers pilotOf u
    · obtain ⟨hΦ, hp'⟩ := hSame u' hu'
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu' h), hΦ, hp',
        dotProduct_self_eq_one_of_norm_eq_one hNorm, one_smul]
    · have hdot : star (Φ u).ofLp ⬝ᵥ (Φ u').ofLp = 0 := by
        have h0 := congrArg star (hOrth u' hu')
        simpa [dotProduct, star_sum, star_mul, mul_comm] using h0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu'), hdot, zero_smul, smul_zero]
  have hK_mul_Rr : K * Rr = ((pPilot u * S : ℝ) : ℂ) • K := by
    have hsum_eq : (∑ u' : U,
        ((pPilot u' * β r u' : ℝ) : ℂ) •
          (K * Matrix.kronecker (Matrix.vecMulVec (Φ u').ofLp (star (Φ u').ofLp))
            (1 : Matrix (Fin M) (Fin M) ℂ))) =
        ((pPilot u * ∑ u' ∈ coPilotUsers pilotOf u, β r u' : ℝ) : ℂ) • K := by
      simp_rw [hK_mul_term, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_smul,
        ← Complex.ofReal_sum, ← Finset.mul_sum]
    calc K * Rr
        = K * ((∑ u' : U, ((pPilot u' * β r u' : ℝ) : ℂ) •
            Matrix.kronecker (Matrix.vecMulVec (Φ u').ofLp (star (Φ u').ofLp))
              (1 : Matrix (Fin M) (Fin M) ℂ)) +
            ((σZSq : ℝ) : ℂ) • (1 : Matrix (Fin τp × Fin M) (Fin τp × Fin M) ℂ)) := by
          simp only [Rr, pilotCovMat_def]
      _ = (∑ u' : U, ((pPilot u' * β r u' : ℝ) : ℂ) •
            (K * Matrix.kronecker (Matrix.vecMulVec (Φ u').ofLp (star (Φ u').ofLp))
              (1 : Matrix (Fin M) (Fin M) ℂ))) +
            ((σZSq : ℝ) : ℂ) • K := by
          simp only [Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_one]
      _ = ((pPilot u * ∑ u' ∈ coPilotUsers pilotOf u, β r u' : ℝ) : ℂ) • K +
            ((σZSq : ℝ) : ℂ) • K := by rw [hsum_eq]
      _ = ((pPilot u * S : ℝ) : ℂ) • K := by
          rw [← add_smul, ← Complex.ofReal_add]
          congr 2
          dsimp only [S]
          field_simp [hp.ne']
  have hRru_def : Rru = ((Real.sqrt (pPilot u) * β r u : ℝ) : ℂ) • K := by
    simpa [Rru, K] using pilotCrossCov_def M τp (pPilot u) (β r u) (Φ u)
  have hRru_mul_Rr : Rru * Rr = ((pPilot u * S : ℝ) : ℂ) • Rru := by
    rw [hRru_def, Matrix.smul_mul, hK_mul_Rr, smul_comm]
  have hRr_pd : Rr.PosDef :=
    posDef_pilotCovMat M τp Φ r (fun u' ↦ (hNonneg u').1) (fun u' ↦ (hNonneg u').2) hσ
  let _ : Invertible Rr := hRr_pd.isUnit.invertible
  have hpS_pos : 0 < pPilot u * S := mul_pos hp hS_pos
  have hRru_inv : Rru * Rr⁻¹ = (((pPilot u * S)⁻¹ : ℝ) : ℂ) • Rru := by
    have hmul : Rru = ((pPilot u * S : ℝ) : ℂ) • (Rru * Rr⁻¹) := by
      calc Rru = Rru * (Rr * Rr⁻¹) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
        _ = (Rru * Rr) * Rr⁻¹ := by rw [Matrix.mul_assoc]
        _ = ((pPilot u * S : ℝ) : ℂ) • (Rru * Rr⁻¹) := by rw [hRru_mul_Rr, Matrix.smul_mul]
    calc Rru * Rr⁻¹
        = (((pPilot u * S : ℝ) : ℂ)⁻¹ * ((pPilot u * S : ℝ) : ℂ)) • (Rru * Rr⁻¹) := by
          rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpS_pos.ne'), one_smul]
      _ = ((pPilot u * S : ℝ) : ℂ)⁻¹ • (((pPilot u * S : ℝ) : ℂ) • (Rru * Rr⁻¹)) := by
          rw [smul_smul]
      _ = (((pPilot u * S)⁻¹ : ℝ) : ℂ) • Rru := by rw [← hmul, ← Complex.ofReal_inv]
  have hRru_ct : Rruᴴ = ((Real.sqrt (pPilot u) * β r u : ℝ) : ℂ) • Kᴴ := by
    rw [hRru_def, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  calc Rru * Rr⁻¹ * Rruᴴ
      = (((pPilot u * S)⁻¹ : ℝ) : ℂ) • (Rru * Rruᴴ) := by
        rw [hRru_inv, Matrix.smul_mul]
    _ = (((pPilot u * S)⁻¹ * ((Real.sqrt (pPilot u) * β r u) *
          (Real.sqrt (pPilot u) * β r u)) : ℝ) : ℂ) • (K * Kᴴ) := by
        conv_lhs => rw [hRru_ct, hRru_def]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
        congr 1
        push_cast
        ring
    _ = ((β r u ^ 2 / S : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
        rw [crossBasis_mul_conjTranspose hNorm]
        congr 2
        have hsqrt : Real.sqrt (pPilot u) * Real.sqrt (pPilot u) = pPilot u :=
          Real.mul_self_sqrt hp.le
        calc (pPilot u * S)⁻¹ * ((Real.sqrt (pPilot u) * β r u) * (Real.sqrt (pPilot u) * β r u))
            = (pPilot u * S)⁻¹ * ((Real.sqrt (pPilot u) * Real.sqrt (pPilot u)) * β r u ^ 2) := by
              ring
          _ = (pPilot u * S)⁻¹ * (pPilot u * β r u ^ 2) := by rw [hsqrt]
          _ = β r u ^ 2 / S := by field_simp [hp.ne', hS_pos.ne']
    _ = largeScaleMat M (β r u ^ 2 / S) := (largeScaleMat_eq_smul_one M (β r u ^ 2 / S)).symm
    _ = lmmseEstCov (fun r' u' ↦ largeScaleMat M (β r' u'))
          (coPilotUsers pilotOf) (pPilot u) σZSq r u :=
        (lmmseEstCov_largeScale M β (coPilotUsers pilotOf) hp hσ r u
          (fun u' ↦ (hNonneg u').2)).symm

end ChannelEstimationProperties

section HierarchicalClusteringProp1

/-- Backtracking tree-cut clusters of size at most `τp` from a `LinkageTree` (Proposition 1,
Step 4 in `main.tex`). -/
def hacCutClusters {U : Type*} [DecidableEq U] :
    ProbabilityTheory.LinkageTree U → ℕ → List (Finset U)
  | .leaf x, _ => [{x}]
  | .merge _ l r, τp =>
      if (l.leaves ∪ r.leaves).card ≤ τp then [l.leaves ∪ r.leaves]
      else hacCutClusters l τp ++ hacCutClusters r τp

/-- Evaluation of `hacCutClusters` on a leaf node. -/
@[simp, grind =]
theorem hacCutClusters_leaf {U : Type*} [DecidableEq U] (x : U) (τp : ℕ) :
    hacCutClusters (.leaf x) τp = [{x}] := by
  rw [hacCutClusters]

/-- Evaluation of `hacCutClusters` on a merge node. -/
theorem hacCutClusters_merge {U : Type*} [DecidableEq U] (h : ℝ)
    (l r : ProbabilityTheory.LinkageTree U) (τp : ℕ) :
    hacCutClusters (.merge h l r) τp =
      if (l.leaves ∪ r.leaves).card ≤ τp then [l.leaves ∪ r.leaves]
      else hacCutClusters l τp ++ hacCutClusters r τp := by
  rw [hacCutClusters]

/-- Unfolding lemma for `hacCutClusters`. -/
theorem hacCutClusters_def {U : Type*} [DecidableEq U]
    (t : ProbabilityTheory.LinkageTree U) (τp : ℕ) :
    hacCutClusters t τp =
      if t.leaves.card ≤ τp then [t.leaves]
      else
        match t with
        | .leaf x => [{x}]
        | .merge _ l r => hacCutClusters l τp ++ hacCutClusters r τp := by
  cases t with
  | leaf x =>
    by_cases h : (1 : ℕ) ≤ τp
    · simp [hacCutClusters_leaf, h]
    · simp [hacCutClusters_leaf, h]
  | merge h l r =>
    by_cases hle : (l.leaves ∪ r.leaves).card ≤ τp
    · simp [hacCutClusters_merge, hle]
    · simp [hacCutClusters_merge, hle]

/-- Every `hacCutClusters` list is nonempty. -/
theorem hacCutClusters_ne_nil {U : Type*} [DecidableEq U]
    (t : ProbabilityTheory.LinkageTree U) (τp : ℕ) : hacCutClusters t τp ≠ [] := by
  induction t with
  | leaf x => simp
  | merge h l r ihl _ =>
    rw [hacCutClusters_merge]
    split_ifs
    · simp
    · exact List.append_ne_nil_of_left_ne_nil ihl _

/-- Every cluster returned by `hacCutClusters t τp` is nonempty. -/
theorem mem_hacCutClusters_nonempty {U : Type*} [DecidableEq U]
    (t : ProbabilityTheory.LinkageTree U) (τp : ℕ) {C : Finset U}
    (hC : C ∈ hacCutClusters t τp) : C.Nonempty := by
  induction t with
  | leaf x =>
    rw [hacCutClusters_leaf, List.mem_singleton] at hC
    rw [hC]
    exact Finset.singleton_nonempty x
  | merge h l r ihl ihr =>
    rw [hacCutClusters_merge] at hC
    split_ifs at hC
    · rw [List.mem_singleton] at hC
      rw [hC]
      exact (ProbabilityTheory.LinkageTree.merge h l r).leaves_nonempty
    · rw [List.mem_append] at hC
      exact hC.elim ihl ihr

/-- Whenever `1 ≤ τp`, every cluster returned by `hacCutClusters t τp` has cardinality at most
`τp`. -/
theorem mem_hacCutClusters_card_le {U : Type*} [DecidableEq U]
    (t : ProbabilityTheory.LinkageTree U) {τp : ℕ} (hτp : 1 ≤ τp) {C : Finset U}
    (hC : C ∈ hacCutClusters t τp) : C.card ≤ τp := by
  induction t with
  | leaf x =>
    rw [hacCutClusters_leaf, List.mem_singleton] at hC
    simpa [hC] using hτp
  | merge h l r ihl ihr =>
    rw [hacCutClusters_merge] at hC
    split_ifs at hC with hcard
    · rw [List.mem_singleton] at hC
      simpa [hC] using hcard
    · rw [List.mem_append] at hC
      exact hC.elim ihl ihr

private lemma subset_leaves_of_mem_hacCutClusters {U : Type*} [DecidableEq U]
    (t : ProbabilityTheory.LinkageTree U) (τp : ℕ) {C : Finset U}
    (hC : C ∈ hacCutClusters t τp) : C ⊆ t.leaves := by
  induction t with
  | leaf x =>
    rw [hacCutClusters_leaf, List.mem_singleton] at hC
    rw [hC]; rfl
  | merge h l r ihl ihr =>
    rw [hacCutClusters_merge] at hC
    split_ifs at hC
    · rw [List.mem_singleton] at hC
      rw [hC]; rfl
    · rw [List.mem_append] at hC
      rw [ProbabilityTheory.LinkageTree.leaves_merge]
      exact hC.elim (fun hCl ↦ (ihl hCl).trans Finset.subset_union_left)
        (fun hCr ↦ (ihr hCr).trans Finset.subset_union_right)

private lemma mem_leaves_iff_exists_mem_hacCutClusters {U : Type*} [DecidableEq U]
    (t : ProbabilityTheory.LinkageTree U) (τp : ℕ) (x : U) :
    x ∈ t.leaves ↔ ∃ C ∈ hacCutClusters t τp, x ∈ C := by
  induction t with
  | leaf a => simp
  | merge h l r ihl ihr =>
    rw [hacCutClusters_merge]
    split_ifs
    · simp
    · simp only [ProbabilityTheory.LinkageTree.leaves_merge, Finset.mem_union, List.mem_append]
      rw [ihl, ihr]
      exact ⟨fun hmem ↦ hmem.elim (fun ⟨C, hC, hx⟩ ↦ ⟨C, Or.inl hC, hx⟩)
          (fun ⟨C, hC, hx⟩ ↦ ⟨C, Or.inr hC, hx⟩),
        fun ⟨C, hC, hx⟩ ↦ hC.elim (fun hCl ↦ Or.inl ⟨C, hCl, hx⟩)
          (fun hCr ↦ Or.inr ⟨C, hCr, hx⟩)⟩

private lemma pairwise_disjoint_hacCutClusters {U : Type*} [DecidableEq U]
    {t : ProbabilityTheory.LinkageTree U} (ht : t.IsDendrogram) (τp : ℕ) :
    (hacCutClusters t τp).Pairwise Disjoint := by
  induction t with
  | leaf a => simp
  | merge h l r ihl ihr =>
    rw [ProbabilityTheory.LinkageTree.isDendrogram_merge_iff] at ht
    rcases ht with ⟨hdisj, _, _, _, hl, hr⟩
    rw [hacCutClusters_merge]
    split_ifs
    · simp
    · rw [List.pairwise_append]
      refine ⟨ihl hl, ihr hr, fun A hA B hB ↦ ?_⟩
      exact hdisj.mono (subset_leaves_of_mem_hacCutClusters l τp hA)
        (subset_leaves_of_mem_hacCutClusters r τp hB)

private lemma disjoint_hacCutClusters_get {U : Type*} [DecidableEq U]
    {t : ProbabilityTheory.LinkageTree U} (ht : t.IsDendrogram) (τp : ℕ)
    {i j : Fin (hacCutClusters t τp).length} (hij : i ≠ j) :
    Disjoint ((hacCutClusters t τp).get i) ((hacCutClusters t τp).get j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (pairwise_disjoint_hacCutClusters ht τp).rel_get_of_lt hlt
  · exact ((pairwise_disjoint_hacCutClusters ht τp).rel_get_of_lt hgt).symm

/-- For any dendrogram `t` and cutoff `τp`, `hacCutClusters t τp` forms a valid
`ProbabilityTheory.IsClusterPartition` of `t.leaves`. -/
theorem isClusterPartition_hacCutClusters {U : Type*} [DecidableEq U]
    {t : ProbabilityTheory.LinkageTree U} (ht : t.IsDendrogram) (τp : ℕ) :
    ProbabilityTheory.IsClusterPartition t.leaves Finset.univ
      (fun i : Fin (hacCutClusters t τp).length ↦ (hacCutClusters t τp).get i) := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨Finset.ext fun x ↦ ?_, fun i _ j _ hij ↦ disjoint_hacCutClusters_get ht τp hij⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [mem_leaves_iff_exists_mem_hacCutClusters t τp x]
  constructor
  · rintro ⟨i, hx⟩
    exact ⟨(hacCutClusters t τp).get i, List.get_mem _ i, hx⟩
  · rintro ⟨C, hC, hx⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hC
    exact ⟨i, hx⟩

/-- Proposition 1 (`prop:clustering`, Step 5): given a dendrogram `t`, `1 ≤ τp`, and a finite
pilot alphabet `P` with `τp ≤ Fintype.card P`, there exists a pilot assignment `pilotOf : U → P`
that is injective on every cluster `C ∈ hacCutClusters t τp`. -/
theorem exists_pilotAssignment_of_hacCutClusters {U P : Type*} [DecidableEq U] [Fintype P]
    {t : ProbabilityTheory.LinkageTree U} (ht : t.IsDendrogram) {τp : ℕ} (hτp : 1 ≤ τp)
    (hP : τp ≤ Fintype.card P) :
    ∃ pilotOf : U → P, ∀ C ∈ hacCutClusters t τp, Set.InjOn pilotOf C := by
  classical
  have hcardP : 0 < Fintype.card P := Nat.lt_of_lt_of_le Nat.zero_lt_one (hτp.trans hP)
  obtain ⟨p₀⟩ := Fintype.card_pos_iff.mp hcardP
  let L := hacCutClusters t τp
  let clusterMap (i : Fin L.length) (x : {u : U // u ∈ L.get i}) : P :=
    (Fintype.equivFin P).symm
      (Fin.castLE ((mem_hacCutClusters_card_le t hτp (List.get_mem L i)).trans hP)
        ((L.get i).equivFin x))
  have hclusterMap_inj : ∀ i : Fin L.length, Function.Injective (clusterMap i) := by
    intro i
    refine (Fintype.equivFin P).symm.injective.comp ?_
    refine (Fin.castLE_injective _).comp (L.get i).equivFin.injective
  have hpart := isClusterPartition_hacCutClusters ht τp
  let pilotOf : U → P := fun u ↦
    if hu : u ∈ t.leaves then
      let i := Classical.choose (hpart.exists_mem_of_mem hu)
      clusterMap i ⟨u, (Classical.choose_spec (hpart.exists_mem_of_mem hu)).2⟩
    else p₀
  refine ⟨pilotOf, fun C hC u₁ hu₁ u₂ hu₂ heq ↦ ?_⟩
  obtain ⟨i₀, rfl⟩ := List.mem_iff_get.mp hC
  have hu₁_leaves : u₁ ∈ t.leaves := subset_leaves_of_mem_hacCutClusters t τp hC hu₁
  have hu₂_leaves : u₂ ∈ t.leaves := subset_leaves_of_mem_hacCutClusters t τp hC hu₂
  have hspec₁ := Classical.choose_spec (hpart.exists_mem_of_mem hu₁_leaves)
  have hspec₂ := Classical.choose_spec (hpart.exists_mem_of_mem hu₂_leaves)
  have hi₁ : Classical.choose (hpart.exists_mem_of_mem hu₁_leaves) = i₀ := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (hpart.disjoint (Finset.mem_univ _) (Finset.mem_univ _) hne) hspec₁.2 hu₁
  have hi₂ : Classical.choose (hpart.exists_mem_of_mem hu₂_leaves) = i₀ := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (hpart.disjoint (Finset.mem_univ _) (Finset.mem_univ _) hne) hspec₂.2 hu₂
  have hval₁ : pilotOf u₁ = clusterMap i₀ ⟨u₁, hu₁⟩ := by
    have hidx : ∀ {i : Fin L.length} {hi : u₁ ∈ L.get i}, i = i₀ →
        clusterMap i ⟨u₁, hi⟩ = clusterMap i₀ ⟨u₁, hu₁⟩ := by
      rintro i hi rfl
      rfl
    dsimp only [pilotOf]
    split_ifs
    exact hidx hi₁
  have hval₂ : pilotOf u₂ = clusterMap i₀ ⟨u₂, hu₂⟩ := by
    have hidx : ∀ {i : Fin L.length} {hi : u₂ ∈ L.get i}, i = i₀ →
        clusterMap i ⟨u₂, hi⟩ = clusterMap i₀ ⟨u₂, hu₂⟩ := by
      rintro i hi rfl
      rfl
    dsimp only [pilotOf]
    split_ifs
    exact hidx hi₂
  rw [hval₁, hval₂] at heq
  exact congrArg Subtype.val (hclusterMap_inj i₀ heq)

/-- If `pilotOf` is injective on `C`, any two users in `C` sharing the same pilot are identical.
-/
theorem eq_of_mem_coPilotUsers_of_injOn {U P : Type*} [Fintype U] [DecidableEq P]
    {pilotOf : U → P} {C : Finset U} (hinj : Set.InjOn pilotOf C) {u u' : U}
    (hu : u ∈ C) (hu' : u' ∈ C) (hco : u' ∈ coPilotUsers pilotOf u) : u' = u :=
  hinj hu' hu ((mem_coPilotUsers_iff pilotOf u u').mp hco)

private lemma sum_eq_card_smul_centroid {U E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : Finset U} (hs : s.Nonempty) (f : U → E) :
    ∑ u ∈ s, f u = (s.card : ℝ) • s.centroid ℝ f := by
  have h0 : ∑ u ∈ s, (f u - s.centroid ℝ f) = 0 := s.sum_sub_centroid ℝ hs f
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ s.card,
    sub_eq_zero] at h0
  exact h0

/-- Ward's minimum-variance merge identity (Proposition 1, Step 2): for disjoint nonempty clusters
`A` and `B` of planar user locations `loc : U → EuclideanSpace ℝ (Fin 2)`, merging `A` and `B`
increases the within-cluster sum of squares by `(|A| * |B| / (|A| + |B|)) * ‖μ_A - μ_B‖^2`. -/
theorem ward_merge_wcss_eq {U : Type*} [DecidableEq U] {A B : Finset U}
    (hdisj : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (loc : U → EuclideanSpace ℝ (Fin 2)) :
    ProbabilityTheory.clusterWCSS (A ∪ B) loc ((A ∪ B).centroid ℝ loc) -
        (ProbabilityTheory.clusterWCSS A loc (A.centroid ℝ loc) +
          ProbabilityTheory.clusterWCSS B loc (B.centroid ℝ loc)) =
      ((A.card : ℝ) * (B.card : ℝ) / ((A.card : ℝ) + (B.card : ℝ))) *
        ‖A.centroid ℝ loc - B.centroid ℝ loc‖ ^ 2 := by
  let μA := A.centroid ℝ loc
  let μB := B.centroid ℝ loc
  let μ := (A ∪ B).centroid ℝ loc
  let a : ℝ := (A.card : ℝ)
  let b : ℝ := (B.card : ℝ)
  have ha : 0 < a := Nat.cast_pos.mpr hA.card_pos
  have hb : 0 < b := Nat.cast_pos.mpr hB.card_pos
  have hab_pos : 0 < a + b := add_pos ha hb
  have hAB : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have hsplit : ProbabilityTheory.clusterWCSS (A ∪ B) loc μ =
      ProbabilityTheory.clusterWCSS A loc μ + ProbabilityTheory.clusterWCSS B loc μ := by
    simp only [ProbabilityTheory.clusterWCSS_apply, Finset.sum_union hdisj]
  have hA_eq := ProbabilityTheory.clusterWCSS_eq_centroid_add hA loc μ
  have hB_eq := ProbabilityTheory.clusterWCSS_eq_centroid_add hB loc μ
  have hsum_rel : (a + b) • μ = a • μA + b • μB := by
    have hAB_sum := sum_eq_card_smul_centroid hAB loc
    have hA_sum := sum_eq_card_smul_centroid hA loc
    have hB_sum := sum_eq_card_smul_centroid hB loc
    rw [Finset.sum_union hdisj, hA_sum, hB_sum, Finset.card_union_of_disjoint hdisj,
      Nat.cast_add] at hAB_sum
    exact hAB_sum.symm
  have hdA : μA - μ = (b / (a + b)) • (μA - μB) := by
    have hscaled : (a + b) • (μA - μ) = b • (μA - μB) := by
      rw [smul_sub, hsum_rel, add_smul, smul_sub]
      abel
    calc μA - μ
        = (a + b)⁻¹ • ((a + b) • (μA - μ)) := by
          rw [smul_smul, inv_mul_cancel₀ hab_pos.ne', one_smul]
      _ = (a + b)⁻¹ • (b • (μA - μB)) := by rw [hscaled]
      _ = (b / (a + b)) • (μA - μB) := by rw [smul_smul, div_eq_inv_mul]
  have hdB : μB - μ = -(a / (a + b)) • (μA - μB) := by
    have hscaled : (a + b) • (μB - μ) = (-a) • (μA - μB) := by
      rw [smul_sub, hsum_rel, add_smul, neg_smul, smul_sub]
      abel
    calc μB - μ
        = (a + b)⁻¹ • ((a + b) • (μB - μ)) := by
          rw [smul_smul, inv_mul_cancel₀ hab_pos.ne', one_smul]
      _ = (a + b)⁻¹ • ((-a) • (μA - μB)) := by rw [hscaled]
      _ = (-(a / (a + b))) • (μA - μB) := by
          rw [smul_smul]
          congr 1
          ring
  have hnormA : ‖μA - μ‖ ^ 2 = (b / (a + b)) ^ 2 * ‖μA - μB‖ ^ 2 := by
    rw [hdA, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnormB : ‖μB - μ‖ ^ 2 = (a / (a + b)) ^ 2 * ‖μA - μB‖ ^ 2 := by
    rw [hdB, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  calc ProbabilityTheory.clusterWCSS (A ∪ B) loc μ -
        (ProbabilityTheory.clusterWCSS A loc μA + ProbabilityTheory.clusterWCSS B loc μB)
      = a * ‖μA - μ‖ ^ 2 + b * ‖μB - μ‖ ^ 2 := by linarith [hsplit, hA_eq, hB_eq]
    _ = (a * (b / (a + b)) ^ 2 + b * (a / (a + b)) ^ 2) * ‖μA - μB‖ ^ 2 := by
        rw [hnormA, hnormB]; ring
    _ = (a * b / (a + b)) * ‖μA - μB‖ ^ 2 := by
        congr 1
        field_simp [hab_pos.ne']
        ring

end HierarchicalClusteringProp1

section RateJensenBound

/-- Strict convexity of `t ↦ Real.log (1 + t⁻¹)` on `(0, ∞)`. -/
theorem strictConvexOn_log_one_add_inv :
    StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ Real.log (1 + t⁻¹)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t⁻¹)) (Set.Ioi (0 : ℝ)) := by
    refine ContinuousOn.log ?_ ?_
    · exact continuousOn_const.add (continuousOn_id.inv₀ fun _ ht ↦ ne_of_gt ht)
    · intro t ht
      have ht' : 0 < t := ht
      positivity
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv (fun x : ℝ ↦ Real.log (1 + x⁻¹)) t = -(1 / (t * (t + 1))) := by
    intro t ht
    have ht' : 0 < t := ht
    have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x⁻¹) (-(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht'.ne').const_add 1
    have hpos : 0 < 1 + t⁻¹ := by positivity
    have hlog := hadd.log hpos.ne'
    have hval : (-(t ^ 2)⁻¹) / (1 + t⁻¹) = -(1 / (t * (t + 1))) := by
      field_simp [ht'.ne']
    rw [hval] at hlog
    exact hlog.deriv
  have hmono : StrictMonoOn (deriv (fun x : ℝ ↦ Real.log (1 + x⁻¹)))
      (interior (Set.Ioi (0 : ℝ))) := by
    rw [interior_Ioi]
    intro a ha b hb hab
    rw [hderiv a ha, hderiv b hb, neg_lt_neg_iff]
    have ha' : 0 < a := ha
    have hb' : 0 < b := hb
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  exact hmono.strictConvexOn_of_deriv (convex_Ioi 0) hcont

/-- Jensen rate lower bound (Section III-A, Footnote 1): on any probability space, for a
positive-a.e. random SINR `γTilde` with integrable `γTilde⁻¹` and `Real.log (1 + γTilde)`,
`Real.log (1 + 1 / E[γTilde⁻¹]) ≤ E[Real.log (1 + γTilde)]`. -/
theorem rate_jensen_lower_bound {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {γTilde : Ω → ℝ} (hpos : ∀ᵐ ω ∂μ, 0 < γTilde ω)
    (hint_inv : MeasureTheory.Integrable (fun ω ↦ (γTilde ω)⁻¹) μ)
    (hint_log : MeasureTheory.Integrable (fun ω ↦ Real.log (1 + γTilde ω)) μ) :
    Real.log (1 + 1 / ∫ ω, (γTilde ω)⁻¹ ∂μ) ≤ ∫ ω, Real.log (1 + γTilde ω) ∂μ := by
  have hmem : ∀ᵐ ω ∂μ, (γTilde ω)⁻¹ ∈ Set.Ioi (0 : ℝ) := hpos.mono fun _ h ↦ inv_pos.mpr h
  have hcomp_ae : (fun ω ↦ Real.log (1 + ((γTilde ω)⁻¹)⁻¹)) =ᵐ[μ]
      fun ω ↦ Real.log (1 + γTilde ω) :=
    Filter.Eventually.of_forall fun ω ↦ by simp only [inv_inv]
  have hcomp_int : MeasureTheory.Integrable (fun ω ↦ Real.log (1 + ((γTilde ω)⁻¹)⁻¹)) μ :=
    hint_log.congr hcomp_ae.symm
  have hjen :=
    strictConvexOn_log_one_add_inv.convexOn.map_integral_le_real hmem hint_inv hcomp_int
  simpa only [one_div, MeasureTheory.integral_congr_ae hcomp_ae] using hjen

/-- Exact equality characterization for `rate_jensen_lower_bound`: equality holds if and only if
`γTilde` is `μ`-a.e. constant equal to `(E[γTilde⁻¹])⁻¹`. -/
theorem rate_jensen_eq_iff {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {γTilde : Ω → ℝ} (hpos : ∀ᵐ ω ∂μ, 0 < γTilde ω)
    (hint_inv : MeasureTheory.Integrable (fun ω ↦ (γTilde ω)⁻¹) μ)
    (hint_log : MeasureTheory.Integrable (fun ω ↦ Real.log (1 + γTilde ω)) μ) :
    Real.log (1 + 1 / ∫ ω, (γTilde ω)⁻¹ ∂μ) = ∫ ω, Real.log (1 + γTilde ω) ∂μ ↔
      γTilde =ᵐ[μ] Function.const Ω ((∫ ω, (γTilde ω)⁻¹ ∂μ)⁻¹) := by
  have hmem : ∀ᵐ ω ∂μ, (γTilde ω)⁻¹ ∈ Set.Ioi (0 : ℝ) := hpos.mono fun _ h ↦ inv_pos.mpr h
  have hcomp_ae : (fun ω ↦ Real.log (1 + ((γTilde ω)⁻¹)⁻¹)) =ᵐ[μ]
      fun ω ↦ Real.log (1 + γTilde ω) :=
    Filter.Eventually.of_forall fun ω ↦ by simp only [inv_inv]
  have hcomp_int : MeasureTheory.Integrable (fun ω ↦ Real.log (1 + ((γTilde ω)⁻¹)⁻¹)) μ :=
    hint_log.congr hcomp_ae.symm
  have heq := strictConvexOn_log_one_add_inv.map_integral_eq_iff_real hmem hint_inv hcomp_int
  rw [MeasureTheory.integral_congr_ae hcomp_ae, eq_comm, ← one_div] at heq
  refine heq.trans ⟨fun h ↦ h.mono fun ω hω ↦ ?_, fun h ↦ h.mono fun ω hω ↦ ?_⟩
  · simpa only [Function.const_apply, inv_inv] using congrArg Inv.inv hω
  · simpa only [Function.const_apply, inv_inv] using congrArg Inv.inv hω

end RateJensenBound

end Papers.arxiv_2102_02968
