module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyun Li, Ping Li, "C-MinHash:
   Practically Reducing Two Permutations to Just One", arXiv:2109.04595,
   https://arxiv.org/abs/2109.04595. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04595.Defs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Classical MinHash Mean and Variance (Section 2, Algorithm 1)

This module formalizes the classical MinHash collision probability, unbiasedness, and variance
identity (Algorithm 1, Eq. `\ref{MH-estimator}` and Eq. `\ref{MH-var}`) of
Xiaoyun Li and Ping Li, *C-MinHash: Practically Reducing Two Permutations to Just One*
(`arXiv:2109.04595`), reusing Broder's theorem `Cslib.Probability.collisionProb_minHash`.

## Main results

* `Papers.arxiv_2109_04595.minHash_collisionProb`:
  single-hash collision probability equals `jaccardVec v w`.
* `Papers.arxiv_2109_04595.minHashEstimator_expect`:
  unbiasedness `\mathbb{E}[\hat J_{MH}] = J` (Eq. `\ref{MH-var}`).
* `Papers.arxiv_2109_04595.minHashEstimator_variance`:
  variance `\mathrm{Var}[\hat J_{MH}] = J(1 - J) / K` (Eq. `\ref{MH-var}`).
-/

public section

namespace Papers.arxiv_2109_04595

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

section MinHashResults

variable {D : ℕ}

/-- Under a single uniformly random permutation, the MinHash collision indicator has expectation
equal to the Jaccard similarity `jaccardVec v w`, by `Cslib.Probability.collisionProb_minHash`. -/
theorem minHash_collisionProb (v w : Fin D → Bool) :
    ∫ π, collisionInd (minHashVal π v) (minHashVal π w) ∂(onePermMeasure D) =
      jaccardVec v w := by
  have hbroder := Cslib.Probability.collisionProb_minHash (support v) (support w)
  rw [Cslib.Probability.collisionProb,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hbroder
  rw [onePermMeasure_eq_discreteUniform]
  simp_rw [collisionInd_eq_ite]
  rw [integral_discreteUniform_ite, jaccardVec_eq_ratCast]
  simpa [minHashVal_eq_minHash] using hbroder

/-- Helper: expectation of a function of one coordinate under `discreteUniform (Fin K → α)`. -/
private theorem sum_pi_single_coord {K : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (k : Fin K) (g : α → ℝ) :
    (Fintype.card (Fin K → α) : ℝ)⁻¹ * ∑ f : Fin K → α, g (f k) =
      (Fintype.card α : ℝ)⁻¹ * ∑ a : α, g a := by
  classical
  let e : (Fin K → α) ≃ α × ({j : Fin K // j ≠ k} → α) :=
    Equiv.piSplitAt k (fun _ : Fin K ↦ α)
  have hsum : ∑ f : Fin K → α, g (f k) =
      ∑ p : α × ({j : Fin K // j ≠ k} → α), g p.1 := by
    refine Fintype.sum_equiv e _ _ fun f ↦ ?_
    rfl
  have hcard : Fintype.card (Fin K → α) =
      Fintype.card α * Fintype.card ({j : Fin K // j ≠ k} → α) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  rw [hsum, Fintype.sum_prod_type, hcard]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hne : (Fintype.card ({j : Fin K // j ≠ k} → α) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp [hne]

/-- Helper: expectation of a product of two distinct coordinates under `discreteUniform`. -/
private theorem sum_pi_two_coords {K : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) (g₁ g₂ : α → ℝ) :
    (Fintype.card (Fin K → α) : ℝ)⁻¹ * ∑ f : Fin K → α, g₁ (f k₁) * g₂ (f k₂) =
      ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, g₁ a) * ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, g₂ a) := by
  classical
  let e₁ : (Fin K → α) ≃ α × ({j : Fin K // j ≠ k₁} → α) :=
    Equiv.piSplitAt k₁ (fun _ : Fin K ↦ α)
  let k₂' : {j : Fin K // j ≠ k₁} := ⟨k₂, hne.symm⟩
  let e₂ : ({j : Fin K // j ≠ k₁} → α) ≃ α × ({j : {j : Fin K // j ≠ k₁} // j ≠ k₂'} → α) :=
    Equiv.piSplitAt k₂' (fun _ ↦ α)
  let e : (Fin K → α) ≃ α × (α × ({j : {j : Fin K // j ≠ k₁} // j ≠ k₂'} → α)) :=
    e₁.trans (Equiv.prodCongr (Equiv.refl α) e₂)
  have hsum : ∑ f : Fin K → α, g₁ (f k₁) * g₂ (f k₂) =
      ∑ p : α × (α × ({j : {j : Fin K // j ≠ k₁} // j ≠ k₂'} → α)), g₁ p.1 * g₂ p.2.1 := by
    refine Fintype.sum_equiv e _ _ fun f ↦ ?_
    rfl
  have hcard : Fintype.card (Fin K → α) =
      Fintype.card α * (Fintype.card α *
        Fintype.card ({j : {j : Fin K // j ≠ k₁} // j ≠ k₂'} → α)) := by
    rw [← Fintype.card_prod, ← Fintype.card_prod]
    exact Fintype.card_congr e
  rw [hsum, Fintype.sum_prod_type, hcard]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum]
  have hrest : (Fintype.card ({j : {j : Fin K // j ≠ k₁} // j ≠ k₂'} → α) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hα : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  push_cast
  field_simp [hrest, hα]

/-- Unbiasedness of the classical MinHash estimator: `\mathbb{E}[\hat J_{MH}] = J`
(Eq. `\ref{MH-var}`). -/
theorem minHashEstimator_expect {K : ℕ} (hK : 0 < K) (v w : Fin D → Bool) :
    ∫ πs, minHashEstimator K v w πs ∂(minHashMeasure D K) = jaccardVec v w := by
  rw [minHashMeasure_eq_discreteUniform, integral_discreteUniform]
  simp_rw [minHashEstimator_apply]
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_assoc, mul_comm _ (1 / (K : ℝ)), mul_assoc,
    Finset.mul_sum]
  have hcoord : ∀ k : Fin K,
      (Fintype.card (Fin K → Equiv.Perm (Fin D)) : ℝ)⁻¹ *
          ∑ πs : Fin K → Equiv.Perm (Fin D),
            collisionInd (minHashVal (πs k) v) (minHashVal (πs k) w) =
        jaccardVec v w := by
    intro k
    rw [sum_pi_single_coord k (fun π ↦ collisionInd (minHashVal π v) (minHashVal π w))]
    simpa [onePermMeasure_eq_discreteUniform, integral_discreteUniform] using
      minHash_collisionProb v w
  simp_rw [hcoord]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp [hKR]

/-- Variance of the classical MinHash estimator:
`\mathrm{Var}[\hat J_{MH}] = J(1 - J) / K` (Eq. `\ref{MH-var}`). -/
theorem minHashEstimator_variance {K : ℕ} (hK : 0 < K) (v w : Fin D → Bool) :
    variance (mΩ := ⊤) (minHashEstimator K v w) (minHashMeasure D K) =
      jaccardVec v w * (1 - jaccardVec v w) / (K : ℝ) := by
  let _ : MeasurableSpace (Fin K → Equiv.Perm (Fin D)) := ⊤
  rw [minHashMeasure_eq_discreteUniform]
  have _ : IsProbabilityMeasure (discreteUniform (Fin K → Equiv.Perm (Fin D))) :=
    isProbabilityMeasure_discreteUniform _
  let X : Fin K → (Fin K → Equiv.Perm (Fin D)) → ℝ :=
    fun k πs ↦ collisionInd (minHashVal (πs k) v) (minHashVal (πs k) w)
  have hfun : minHashEstimator K v w = fun πs ↦ (1 / (K : ℝ)) * ∑ k : Fin K, X k πs := by
    funext πs
    exact minHashEstimator_apply K v w πs
  rw [hfun, variance_const_mul,
    variance_fun_sum (fun k ↦ memLp_discreteUniform (X k))]
  have hmean : ∀ k : Fin K,
      ∫ πs, X k πs ∂(discreteUniform (Fin K → Equiv.Perm (Fin D))) = jaccardVec v w := by
    intro k
    rw [integral_discreteUniform,
      sum_pi_single_coord k (fun π ↦ collisionInd (minHashVal π v) (minHashVal π w))]
    simpa [onePermMeasure_eq_discreteUniform, integral_discreteUniform] using
      minHash_collisionProb v w
  have hcov : ∀ k₁ k₂ : Fin K,
      covariance (mΩ := ⊤) (X k₁) (X k₂) (discreteUniform (Fin K → Equiv.Perm (Fin D))) =
        if k₁ = k₂ then jaccardVec v w * (1 - jaccardVec v w) else 0 := by
    intro k₁ k₂
    rw [covariance_discreteUniform, hmean k₁, hmean k₂]
    by_cases h : k₁ = k₂
    · subst h
      simp only [↓reduceIte]
      have hsq : (fun πs ↦ X k₁ πs * X k₁ πs) = X k₁ := by
        funext πs
        simpa [sq] using collisionInd_sq (minHashVal (πs k₁) v) (minHashVal (πs k₁) w)
      rw [hsq, hmean k₁]
      ring
    · simp only [h, ↓reduceIte]
      rw [integral_discreteUniform,
        sum_pi_two_coords h
          (fun π ↦ collisionInd (minHashVal π v) (minHashVal π w))
          (fun π ↦ collisionInd (minHashVal π v) (minHashVal π w))]
      have hsingle : (Fintype.card (Equiv.Perm (Fin D)) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin D),
            collisionInd (minHashVal π v) (minHashVal π w) = jaccardVec v w := by
        simpa [onePermMeasure_eq_discreteUniform, integral_discreteUniform] using
          minHash_collisionProb v w
      rw [hsingle, sub_self]
  simp_rw [hcov]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp [hKR]

end MinHashResults

end Papers.arxiv_2109_04595
