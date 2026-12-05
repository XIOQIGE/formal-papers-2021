module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Kindyl King, Uli Walther,
   "The shape of a Gaussian mixture is characterized by the probability density of the distance
   between two samples", arXiv:2111.10834, https://arxiv.org/abs/2111.10834. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Kindyl King, Uli Walther,
"The shape of a Gaussian mixture is characterized by the probability density of the distance
between two samples", arXiv:2111.10834, https://arxiv.org/abs/2111.10834. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10834.DistanceMGF
public import Papers.arxiv_2111_10834.WeightedPowerSums
public import TauCeti.Analysis.InnerProductSpace.Gram.Rigidity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identifiability of Euclidean Isotropic Gaussian Mixtures from Distance Distributions

This module formalizes the Euclidean mixture identifiability theorems of Boutin, King, and
Walther (`arXiv:2111.10834`, Sections 3 and 4):

- **Pairwise distance multisets & Euclidean reconstructibility**: `strictPairs`,
  `pairwiseDistanceMultiset`, `HasDistinctPairwiseDistances`, `IsDistanceReconstructible`, and
  unconditional Euclidean reconstructibility for $k \le 3$ points
  (`isDistanceReconstructible_of_le_three`).
- **Rigid motion equivariance of isotropic Gaussian mixtures**:
  `multivariateGaussian_map_affineIsometryEquiv`,
  `multivariateGaussianMixtureMeasure_map_affineIsometryEquiv`, and
  `multivariateGaussianMixturePDFReal_affineIsometryEquiv`.
- **Theorem 3.1 (``) & Remark 3.2**:
  `thm_equal_weight_gaussian_mixture` and `thm_equal_weight_gaussian_mixture_of_le_three`.
- **Theorem 4.1**: `thm_weighted_gaussian_mixture` and `thm_weighted_gaussian_mixture_params`.
-/

@[expose] public section

noncomputable section

open Convexity MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2111_10834

section DistanceReconstructibility

/-- The finite set of ordered index pairs `(i, j) : Fin k × Fin k` with `i < j`. -/
def strictPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun ij : Fin k × Fin k ↦ ij.1 < ij.2

/-- Defining formula for `strictPairs`. -/
theorem strictPairs_def (k : ℕ) :
    strictPairs k = Finset.univ.filter fun ij : Fin k × Fin k ↦ ij.1 < ij.2 := rfl

/-- Membership in `strictPairs k` is equivalent to `ij.1 < ij.2`. -/
@[simp]
theorem mem_strictPairs {k : ℕ} {ij : Fin k × Fin k} :
    ij ∈ strictPairs k ↔ ij.1 < ij.2 := by
  simp [strictPairs]

/-- The multiset of unordered pairwise Euclidean distances `‖m i - m j‖` (`i < j`) of a finite
point configuration `m : Fin k → EuclideanSpace ℝ (Fin d)`. -/
def pairwiseDistanceMultiset {k d : ℕ} (m : Fin k → EuclideanSpace ℝ (Fin d)) : Multiset ℝ :=
  (strictPairs k).val.map fun ij : Fin k × Fin k ↦ ‖m ij.1 - m ij.2‖

/-- Defining formula for `pairwiseDistanceMultiset`. -/
theorem pairwiseDistanceMultiset_def {k d : ℕ} (m : Fin k → EuclideanSpace ℝ (Fin d)) :
    pairwiseDistanceMultiset m =
      (strictPairs k).val.map fun ij : Fin k × Fin k ↦ ‖m ij.1 - m ij.2‖ := rfl

/-- A point configuration `m : Fin k → EuclideanSpace ℝ (Fin d)` has pairwise distinct distances
if the map `(i, j) ↦ ‖m i - m j‖` is injective on `i < j`. -/
def HasDistinctPairwiseDistances {k d : ℕ} (m : Fin k → EuclideanSpace ℝ (Fin d)) : Prop :=
  Set.InjOn (fun ij : Fin k × Fin k ↦ ‖m ij.1 - m ij.2‖) (strictPairs k : Set (Fin k × Fin k))

/-- Defining formula for `HasDistinctPairwiseDistances`. -/
theorem hasDistinctPairwiseDistances_def {k d : ℕ} (m : Fin k → EuclideanSpace ℝ (Fin d)) :
    HasDistinctPairwiseDistances m ↔
      Set.InjOn (fun ij : Fin k × Fin k ↦ ‖m ij.1 - m ij.2‖)
        (strictPairs k : Set (Fin k × Fin k)) :=
  Iff.rfl

/-- A point configuration `m : Fin k → EuclideanSpace ℝ (Fin d)` is reconstructible from its
multiset of pairwise distances if any configuration `m'` with the same multiset of pairwise
distances is related to `m` by a rigid motion `g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] ...` and a
permutation `σ : Equiv.Perm (Fin k)`, i.e. `g (m i) = m' (σ i)` for all `i`. -/
def IsDistanceReconstructible {k d : ℕ} (m : Fin k → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ m' : Fin k → EuclideanSpace ℝ (Fin d),
    pairwiseDistanceMultiset m = pairwiseDistanceMultiset m' →
      ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin k)),
        ∀ i : Fin k, g (m i) = m' (σ i)

/-- Defining formula for `IsDistanceReconstructible`. -/
theorem isDistanceReconstructible_def {k d : ℕ} (m : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsDistanceReconstructible m ↔
      ∀ m' : Fin k → EuclideanSpace ℝ (Fin d),
        pairwiseDistanceMultiset m = pairwiseDistanceMultiset m' →
          ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin k)),
            ∀ i : Fin k, g (m i) = m' (σ i) :=
  Iff.rfl

/-- Construct a Euclidean rigid motion
`g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)` mapping `m i` to `m' (σ i)`
from pairwise distance equality `‖m i - m j‖ = ‖m' (σ i) - m' (σ j)‖` via Gram rigidity
around anchor `m i₀`. -/
def affineIsometryOfGram {k d : ℕ} (m m' : Fin k → EuclideanSpace ℝ (Fin d))
    (i₀ : Fin k) (σ : Equiv.Perm (Fin k))
    (hdist : ∀ i j : Fin k, ‖m i - m j‖ = ‖m' (σ i) - m' (σ j)‖) :
    EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) := by
  let v : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ m i - m i₀
  let w : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ m' (σ i) - m' (σ i₀)
  have hinner : ∀ i j : Fin k, ⟪v i, v j⟫ = ⟪w i, w j⟫ := by
    intro i j
    have hvi : ‖v i‖ = ‖w i‖ := hdist i i₀
    have hvj : ‖v j‖ = ‖w j‖ := hdist j i₀
    have hvij : ‖v i - v j‖ = ‖w i - w j‖ := by
      have hv_sub : v i - v j = m i - m j := sub_sub_sub_cancel_right (m i) (m j) (m i₀)
      have hw_sub : w i - w j = m' (σ i) - m' (σ j) :=
        sub_sub_sub_cancel_right (m' (σ i)) (m' (σ j)) (m' (σ i₀))
      rw [hv_sub, hw_sub]
      exact hdist i j
    have hpol : ∀ x y : EuclideanSpace ℝ (Fin d),
        ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) / 2 := by
      intro x y
      have hsq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
      linarith
    rw [hpol (v i) (v j), hpol (w i) (w j), hvi, hvj, hvij]
  let L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    Classical.choose (TauCeti.exists_linearIsometryEquiv_of_inner_eq hinner)
  exact (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-m i₀)).trans
    (L.toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (m' (σ i₀))))

/-- `affineIsometryOfGram` sends each `m i` to `m' (σ i)`. -/
theorem affineIsometryOfGram_apply {k d : ℕ} (m m' : Fin k → EuclideanSpace ℝ (Fin d))
    (i₀ : Fin k) (σ : Equiv.Perm (Fin k))
    (hdist : ∀ i j : Fin k, ‖m i - m j‖ = ‖m' (σ i) - m' (σ j)‖) (i : Fin k) :
    affineIsometryOfGram m m' i₀ σ hdist (m i) = m' (σ i) := by
  let v : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ m i - m i₀
  let w : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ m' (σ i) - m' (σ i₀)
  have hinner : ∀ a b : Fin k, ⟪v a, v b⟫ = ⟪w a, w b⟫ := by
    intro a b
    have hva : ‖v a‖ = ‖w a‖ := hdist a i₀
    have hvb : ‖v b‖ = ‖w b‖ := hdist b i₀
    have hvab : ‖v a - v b‖ = ‖w a - w b‖ := by
      have hv_sub : v a - v b = m a - m b := sub_sub_sub_cancel_right (m a) (m b) (m i₀)
      have hw_sub : w a - w b = m' (σ a) - m' (σ b) :=
        sub_sub_sub_cancel_right (m' (σ a)) (m' (σ b)) (m' (σ i₀))
      rw [hv_sub, hw_sub]
      exact hdist a b
    have hpol : ∀ x y : EuclideanSpace ℝ (Fin d),
        ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2) / 2 := by
      intro x y
      have hsq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real x y
      linarith
    rw [hpol (v a) (v b), hpol (w a) (w b), hva, hvb, hvab]
  have hL : (Classical.choose (TauCeti.exists_linearIsometryEquiv_of_inner_eq hinner)) (v i) =
      w i :=
    Classical.choose_spec (TauCeti.exists_linearIsometryEquiv_of_inner_eq hinner) i
  simp only [affineIsometryOfGram, AffineIsometryEquiv.coe_trans,
    AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    Function.comp_apply, vadd_eq_add]
  have hsub : -m i₀ + m i = v i := by
    dsimp only [v]
    abel
  rw [hsub, hL]
  dsimp only [w]
  abel

private def perm3 (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.Perm (Fin 3) where
  toFun := ![a, b, c]
  invFun x := if x = a then 0 else if x = b then 1 else 2
  left_inv x := by fin_cases x <;> simp [hab, hac, hbc, eq_comm]
  right_inv x := by
    fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- Unconditional Euclidean distance reconstructibility for $k \le 3$ points (Remark 3.2):
every configuration of at most $3$ points in $\mathbb{R}^d$ is uniquely determined up to a rigid
motion by its multiset of pairwise distances. -/
theorem isDistanceReconstructible_of_le_three {k d : ℕ} (hk : k ≤ 3)
    (m : Fin k → EuclideanSpace ℝ (Fin d)) :
    IsDistanceReconstructible m := by
  intro m' hmult
  interval_cases k
  · exact ⟨AffineIsometryEquiv.refl ℝ _, 1, fun i ↦ Fin.elim0 i⟩
  · refine ⟨AffineIsometryEquiv.constVAdd ℝ _ (m' 0 - m 0), 1, fun i ↦ ?_⟩
    fin_cases i
    simp [vadd_eq_add]
  · have hstrict2 : strictPairs 2 = {(0, 1)} := by decide
    rw [pairwiseDistanceMultiset_def, pairwiseDistanceMultiset_def, hstrict2] at hmult
    simp only [Finset.singleton_val, Multiset.map_singleton] at hmult
    have h01 : ‖m 0 - m 1‖ = ‖m' 0 - m' 1‖ := Multiset.singleton_inj.mp hmult
    have hdist : ∀ i j : Fin 2, ‖m i - m j‖ = ‖m' ((1 : Equiv.Perm (Fin 2)) i) -
        m' ((1 : Equiv.Perm (Fin 2)) j)‖ := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [h01, norm_sub_rev]
    exact ⟨affineIsometryOfGram m m' 0 1 hdist, 1, affineIsometryOfGram_apply m m' 0 1 hdist⟩
  · have hstrict3 : strictPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide
    rw [pairwiseDistanceMultiset_def, pairwiseDistanceMultiset_def, hstrict3] at hmult
    have hval3 : ({(0, 1), (0, 2), (1, 2)} : Finset (Fin 3 × Fin 3)).val =
        (0, 1) ::ₘ (0, 2) ::ₘ {(1, 2)} := by decide
    rw [hval3, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton] at hmult
    set d01 := ‖m 0 - m 1‖
    set d02 := ‖m 0 - m 2‖
    set d12 := ‖m 1 - m 2‖
    set e01 := ‖m' 0 - m' 1‖
    set e02 := ‖m' 0 - m' 2‖
    set e12 := ‖m' 1 - m' 2‖
    have hmem01 : d01 ∈ e01 ::ₘ e02 ::ₘ {e12} := by
      rw [← hmult]
      simp
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem01
    have hcase : ∀ (σ : Equiv.Perm (Fin 3)),
        ‖m' (σ 0) - m' (σ 1)‖ = d01 →
        ‖m' (σ 0) - m' (σ 2)‖ = d02 →
        ‖m' (σ 1) - m' (σ 2)‖ = d12 →
        ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
          (τ : Equiv.Perm (Fin 3)), ∀ i : Fin 3, g (m i) = m' (τ i) := by
      intro σ h01 h02 h12
      have hdist : ∀ i j : Fin 3, ‖m i - m j‖ = ‖m' (σ i) - m' (σ j)‖ := by
        intro i j
        fin_cases i <;> fin_cases j
        · simp
        · exact h01.symm
        · exact h02.symm
        · rw [norm_sub_rev (m _) (m _), norm_sub_rev (m' _) (m' _)]; exact h01.symm
        · simp
        · exact h12.symm
        · rw [norm_sub_rev (m _) (m _), norm_sub_rev (m' _) (m' _)]; exact h02.symm
        · rw [norm_sub_rev (m _) (m _), norm_sub_rev (m' _) (m' _)]; exact h12.symm
        · simp
      exact ⟨affineIsometryOfGram m m' 0 σ hdist, σ, affineIsometryOfGram_apply m m' 0 σ hdist⟩
    rcases hmem01 with h1 | h2 | h3
    · have hmult' := hmult
      rw [h1] at hmult'
      have hrem : d02 ::ₘ {d12} = e02 ::ₘ {e12} := (Multiset.cons_inj_right e01).mp hmult'
      have hmem02 : d02 ∈ e02 ::ₘ {e12} := by rw [← hrem]; simp
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem02
      rcases hmem02 with h2a | h2b
      · have hrem' := hrem
        rw [h2a] at hrem'
        have h12a : d12 = e12 := Multiset.singleton_inj.mp ((Multiset.cons_inj_right e02).mp hrem')
        exact hcase (perm3 0 1 2 (by decide) (by decide) (by decide))
          (by simp [perm3, e01, h1]) (by simp [perm3, e02, h2a]) (by simp [perm3, e12, h12a])
      · have hrem' : d02 ::ₘ {d12} = e12 ::ₘ {e02} :=
          hrem.trans (Multiset.cons_swap e02 e12 0)
        rw [h2b] at hrem'
        have h12b : d12 = e02 := Multiset.singleton_inj.mp ((Multiset.cons_inj_right e12).mp hrem')
        exact hcase (perm3 1 0 2 (by decide) (by decide) (by decide))
          (by simp [perm3, e01, h1, norm_sub_rev])
          (by simp [perm3, e12, h2b]) (by simp [perm3, e02, h12b])
    · have hmult' : d01 ::ₘ d02 ::ₘ {d12} = e02 ::ₘ e01 ::ₘ {e12} :=
        hmult.trans (Multiset.cons_swap e01 e02 {e12})
      rw [h2] at hmult'
      have hrem : d02 ::ₘ {d12} = e01 ::ₘ {e12} := (Multiset.cons_inj_right e02).mp hmult'
      have hmem02 : d02 ∈ e01 ::ₘ {e12} := by rw [← hrem]; simp
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem02
      rcases hmem02 with h2a | h2b
      · have hrem' := hrem
        rw [h2a] at hrem'
        have h12a : d12 = e12 := Multiset.singleton_inj.mp ((Multiset.cons_inj_right e01).mp hrem')
        exact hcase (perm3 0 2 1 (by decide) (by decide) (by decide))
          (by simp [perm3, e02, h2]) (by simp [perm3, e01, h2a])
          (by simp [perm3, e12, h12a, norm_sub_rev])
      · have hrem' : d02 ::ₘ {d12} = e12 ::ₘ {e01} :=
          hrem.trans (Multiset.cons_swap e01 e12 0)
        rw [h2b] at hrem'
        have h12b : d12 = e01 := Multiset.singleton_inj.mp ((Multiset.cons_inj_right e12).mp hrem')
        exact hcase (perm3 2 0 1 (by decide) (by decide) (by decide))
          (by simp [perm3, e02, h2, norm_sub_rev])
          (by simp [perm3, e12, h2b, norm_sub_rev]) (by simp [perm3, e01, h12b])
    · have hswap2 : e01 ::ₘ e02 ::ₘ {e12} = e12 ::ₘ e01 ::ₘ {e02} :=
        (congrArg (Multiset.cons e01) (Multiset.cons_swap e02 e12 0)).trans
          (Multiset.cons_swap e01 e12 {e02})
      have hmult' : d01 ::ₘ d02 ::ₘ {d12} = e12 ::ₘ e01 ::ₘ {e02} := hmult.trans hswap2
      rw [h3] at hmult'
      have hrem : d02 ::ₘ {d12} = e01 ::ₘ {e02} := (Multiset.cons_inj_right e12).mp hmult'
      have hmem02 : d02 ∈ e01 ::ₘ {e02} := by rw [← hrem]; simp
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hmem02
      rcases hmem02 with h2a | h2b
      · have hrem' := hrem
        rw [h2a] at hrem'
        have h12a : d12 = e02 := Multiset.singleton_inj.mp ((Multiset.cons_inj_right e01).mp hrem')
        exact hcase (perm3 1 2 0 (by decide) (by decide) (by decide))
          (by simp [perm3, e12, h3]) (by simp [perm3, e01, h2a, norm_sub_rev])
          (by simp [perm3, e02, h12a, norm_sub_rev])
      · have hrem' : d02 ::ₘ {d12} = e02 ::ₘ {e01} :=
          hrem.trans (Multiset.cons_swap e01 e02 0)
        rw [h2b] at hrem'
        have h12b : d12 = e01 := Multiset.singleton_inj.mp ((Multiset.cons_inj_right e02).mp hrem')
        exact hcase (perm3 2 1 0 (by decide) (by decide) (by decide))
          (by simp [perm3, e12, h3, norm_sub_rev])
          (by simp [perm3, e02, h2b, norm_sub_rev]) (by simp [perm3, e01, h12b, norm_sub_rev])

end DistanceReconstructibility

section RigidMotionInvariance

/-- Pushforward of an isotropic multivariate Gaussian `𝒩(μ, I_d)` along a Euclidean rigid motion
`g` is `𝒩(g μ, I_d)`. -/
theorem multivariateGaussian_map_affineIsometryEquiv {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)).map g =
      multivariateGaussian (g μ) (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hchar_eq : ∀ ν : EuclideanSpace ℝ (Fin d),
      multivariateGaussian ν (1 : Matrix (Fin d) (Fin d) ℝ) =
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ν + z) := by
    intro ν
    have h1 : multivariateGaussian ν (1 : Matrix (Fin d) (Fin d) ℝ) =
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun z ↦ ν + z) := by
      refine Measure.ext_of_charFun ?_
      ext ξ
      rw [charFun_map_const_add, charFun_multivariateGaussian Matrix.PosSemidef.one,
        charFun_multivariateGaussian Matrix.PosSemidef.one]
      simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add,
        real_inner_comm ν ξ]
      congr 1
      ring
    rw [h1, multivariateGaussian_zero_one]
  let L : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := g.linearIsometryEquiv
  have hg_formula : ∀ z : EuclideanSpace ℝ (Fin d), g (μ + z) = g μ + L z := by
    intro z
    rw [add_comm μ z, ← vadd_eq_add, AffineIsometryEquiv.map_vadd, vadd_eq_add, add_comm]
  have hstd_L : (stdGaussian (EuclideanSpace ℝ (Fin d))).map L =
      stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    stdGaussian_map L
  rw [hchar_eq μ, hchar_eq (g μ), Measure.map_map g.continuous.measurable (by fun_prop)]
  have hcomp : ((fun x ↦ g x) ∘ fun z ↦ μ + z) = ((fun w ↦ g μ + w) ∘ L) :=
    funext hg_formula
  rw [hcomp, ← Measure.map_map (by fun_prop) L.continuous.measurable, hstd_L]

/-- Pushforward of an isotropic Gaussian mixture under a rigid motion `g` satisfying
`p'.weights (σ i) = p.weights i` and `g (m i) = m' (σ i)`. -/
theorem multivariateGaussianMixtureMeasure_map_affineIsometryEquiv {k d : ℕ}
    {p p' : StdSimplex ℝ≥0 (Fin k)} {m m' : Fin k → EuclideanSpace ℝ (Fin d)}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin k))
    (hp : ∀ i : Fin k, p'.weights (σ i) = p.weights i)
    (hm : ∀ i : Fin k, g (m i) = m' (σ i)) :
    (TauCeti.Probability.multivariateGaussianMixtureMeasure p m (fun _ ↦ 1)).map g =
      TauCeti.Probability.multivariateGaussianMixtureMeasure p' m' (fun _ ↦ 1) := by
  rw [TauCeti.Probability.multivariateGaussianMixtureMeasure_def,
    TauCeti.Probability.multivariateGaussianMixtureMeasure_def]
  have hmap_sum : ∀ s : Finset (Fin k),
      (∑ i ∈ s, (p.weights i : ℝ≥0∞) •
        multivariateGaussian (m i) (1 : Matrix (Fin d) (Fin d) ℝ)).map g =
        ∑ i ∈ s, (p.weights i : ℝ≥0∞) •
          ((multivariateGaussian (m i) (1 : Matrix (Fin d) (Fin d) ℝ)).map g) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      ext E hE
      rw [Measure.map_apply g.continuous.measurable hE, add_apply, add_apply,
        smul_apply, smul_apply, ← Measure.map_apply g.continuous.measurable hE,
        ← Measure.map_apply g.continuous.measurable hE, ih]
  rw [hmap_sum]
  simp_rw [multivariateGaussian_map_affineIsometryEquiv, hm, ← hp]
  exact Fintype.sum_equiv σ
    (fun i ↦ (p'.weights (σ i) : ℝ≥0∞) • multivariateGaussian (m' (σ i)) 1)
    (fun j ↦ (p'.weights j : ℝ≥0∞) • multivariateGaussian (m' j) 1)
    (fun _ ↦ rfl)

private theorem multivariateGaussianPDFReal_one_affineIsometryEquiv {d : ℕ}
    (μ x : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal μ 1 x =
      TauCeti.Probability.multivariateGaussianPDFReal (g μ) 1 (g x) := by
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, Matrix.det_one]
  congr 2
  have h1 : ∀ u : EuclideanSpace ℝ (Fin d),
      ⟪u, ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹).toEuclideanLin u⟫ = ‖u‖ ^ 2 := by
    intro u
    simp
  rw [h1 (x - μ), h1 (g x - g μ)]
  have hnorm : ‖g x - g μ‖ = ‖x - μ‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, g.isometry.dist_eq]
  rw [hnorm]

/-- Pointwise density identity $\rho(x) = \bar{\rho}(g \cdot x)$ for isotropic Gaussian mixtures
related by a rigid motion `g` and permutation `σ`. -/
theorem multivariateGaussianMixturePDFReal_affineIsometryEquiv {k d : ℕ}
    {p p' : StdSimplex ℝ≥0 (Fin k)} {m m' : Fin k → EuclideanSpace ℝ (Fin d)}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (σ : Equiv.Perm (Fin k))
    (hp : ∀ i : Fin k, p'.weights (σ i) = p.weights i)
    (hm : ∀ i : Fin k, g (m i) = m' (σ i))
    (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianMixturePDFReal p m (fun _ ↦ 1) x =
      TauCeti.Probability.multivariateGaussianMixturePDFReal p' m' (fun _ ↦ 1) (g x) := by
  have hpos1 : ∀ _ : Fin k, (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := fun _ ↦ Matrix.PosDef.one
  rw [TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun i _ ↦ hpos1 i),
    TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef (fun i _ ↦ hpos1 i)]
  have hcomp : ∀ i : Fin k,
      (p.weights i : ℝ) * TauCeti.Probability.multivariateGaussianPDFReal (m i) 1 x =
        (p'.weights (σ i) : ℝ) *
          TauCeti.Probability.multivariateGaussianPDFReal (m' (σ i)) 1 (g x) := by
    intro i
    rw [hp i, ← hm i, multivariateGaussianPDFReal_one_affineIsometryEquiv (m i) x g]
  simp_rw [hcomp]
  exact Fintype.sum_equiv σ
    (fun i ↦ (p'.weights (σ i) : ℝ) *
      TauCeti.Probability.multivariateGaussianPDFReal (m' (σ i)) 1 (g x))
    (fun j ↦ (p'.weights j : ℝ) *
      TauCeti.Probability.multivariateGaussianPDFReal (m' j) 1 (g x))
    (fun _ ↦ rfl)

end RigidMotionInvariance

section EqualWeightIdentifiability

/-- The uniform simplex weight vector $(1/k, \dots, 1/k)$ on `Fin k` for `0 < k`. -/
def equalSimplexWeights (k : ℕ) (hk : 0 < k) : StdSimplex ℝ≥0 (Fin k) where
  weights := Finsupp.onFinset Finset.univ (fun _ : Fin k ↦ (k : ℝ≥0)⁻¹)
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg _ := NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply Subtype.ext
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk))

/-- Defining formula for `equalSimplexWeights`. -/
theorem equalSimplexWeights_apply (k : ℕ) (hk : 0 < k) (i : Fin k) :
    ((equalSimplexWeights k hk).weights i : ℝ) = (k : ℝ)⁻¹ := by
  simp [equalSimplexWeights]

private theorem sum_allPairs_eq_two_mul_strictPairs {k : ℕ} (f : Fin k → Fin k → ℝ)
    (hsymm : ∀ i j : Fin k, f i j = f j i) (hdiag : ∀ i : Fin k, f i i = 0) :
    ∑ i : Fin k, ∑ j : Fin k, f i j = 2 * ∑ ij ∈ strictPairs k, f ij.1 ij.2 := by
  rw [← Fintype.sum_prod_type (f := fun ij : Fin k × Fin k ↦ f ij.1 ij.2)]
  have hpart : (Finset.univ : Finset (Fin k × Fin k)) =
      strictPairs k ∪ (strictPairs k).image Prod.swap ∪
        Finset.univ.image (fun i : Fin k ↦ (i, i)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, mem_strictPairs, Finset.mem_image,
      Prod.mk.injEq, true_and, true_iff]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (Or.inl hij)
    · exact Or.inr ⟨i, rfl, rfl⟩
    · exact Or.inl (Or.inr ⟨(j, i), hji, rfl⟩)
  have hdisj1 : Disjoint (strictPairs k) ((strictPairs k).image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    rw [mem_strictPairs, Fin.lt_def] at h1
    rcases Finset.mem_image.mp h2 with ⟨ab, hab, hswap⟩
    rw [mem_strictPairs, Fin.lt_def] at hab
    simp only [Prod.swap, Prod.mk.injEq, Fin.ext_iff] at hswap
    dsimp only at h1 hab
    omega
  have hdisj2 : Disjoint (strictPairs k ∪ (strictPairs k).image Prod.swap)
      (Finset.univ.image (fun i : Fin k ↦ (i, i))) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    rcases Finset.mem_image.mp h2 with ⟨a, _, ha⟩
    simp only [Prod.mk.injEq, Fin.ext_iff] at ha
    rcases Finset.mem_union.mp h1 with hlt | hgt
    · rw [mem_strictPairs, Fin.lt_def] at hlt
      dsimp only at hlt
      omega
    · rcases Finset.mem_image.mp hgt with ⟨uv, huv, hswap⟩
      rw [mem_strictPairs, Fin.lt_def] at huv
      simp only [Prod.swap, Prod.mk.injEq, Fin.ext_iff] at hswap
      omega
  rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hswap_sum : ∑ ij ∈ (strictPairs k).image Prod.swap, f ij.1 ij.2 =
      ∑ ij ∈ strictPairs k, f ij.1 ij.2 := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ij _ ↦ hsymm ij.2 ij.1
    · intro a _ b _ hab
      exact Prod.swap_injective hab
  have hdiag_sum : ∑ ij ∈ Finset.univ.image (fun i : Fin k ↦ (i, i)), f ij.1 ij.2 = 0 := by
    rw [Finset.sum_image]
    · simp [hdiag]
    · intro a _ b _ hab
      exact (Prod.mk.injEq a a b b).mp hab |>.1
  rw [hswap_sum, hdiag_sum, add_zero, two_mul]

/-- **Theorem 3.1** (`` of Boutin–King–Walther): if two mixtures of $k$
equally weighted standard normal distributions $\mathcal{N}(\mu_i, I_d)$ and
$\mathcal{N}(\bar{\mu}_i, I_d)$ induce the same squared-distance law, and the configuration of
means $(\mu_1, \dots, \mu_k)$ is reconstructible from its multiset of pairwise distances, then
there exist a rigid motion $g \in E(d)$ and a permutation $\sigma \in S_k$ such that
$g(\mu_i) = \bar{\mu}_{\sigma(i)}$, $\rho(x) = \bar{\rho}(g \cdot x)$, and
$g_* \mu = \bar{\mu}$. -/
theorem thm_equal_weight_gaussian_mixture {k d : ℕ} (hk : 0 < k)
    {m m' : Fin k → EuclideanSpace ℝ (Fin d)}
    (hm : IsDistanceReconstructible m)
    (hlaw : squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure
          (equalSimplexWeights k hk) m (fun _ ↦ 1)) =
      squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure
          (equalSimplexWeights k hk) m' (fun _ ↦ 1))) :
    ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin k)),
      (∀ i : Fin k, g (m i) = m' (σ i)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        TauCeti.Probability.multivariateGaussianMixturePDFReal
          (equalSimplexWeights k hk) m (fun _ ↦ 1) x =
        TauCeti.Probability.multivariateGaussianMixturePDFReal
          (equalSimplexWeights k hk) m' (fun _ ↦ 1) (g x)) ∧
      (TauCeti.Probability.multivariateGaussianMixtureMeasure
        (equalSimplexWeights k hk) m (fun _ ↦ 1)).map g =
        TauCeti.Probability.multivariateGaussianMixtureMeasure
          (equalSimplexWeights k hk) m' (fun _ ↦ 1) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hpow_strict : ∀ n : ℕ, 1 ≤ n →
      ∑ ij ∈ strictPairs k, (‖m ij.1 - m ij.2‖ ^ 2) ^ n =
        ∑ ij ∈ strictPairs k, (‖m' ij.1 - m' ij.2‖ ^ 2) ^ n := by
    intro n hn
    have hmom := sum_mul_norm_sq_pow_eq_of_squaredDistanceLaw_eq hlaw n
    simp only [equalSimplexWeights_apply, ← Finset.mul_sum] at hmom
    have hscale : ((k : ℝ)⁻¹ * (k : ℝ)⁻¹) ≠ 0 := mul_ne_zero (inv_ne_zero hk_ne) (inv_ne_zero hk_ne)
    have hall := mul_left_cancel₀ hscale hmom
    have h0 : 0 ^ n = (0 : ℝ) := zero_pow (Nat.ne_of_gt hn)
    rw [sum_allPairs_eq_two_mul_strictPairs (fun i j ↦ (‖m i - m j‖ ^ 2) ^ n)
        (fun i j ↦ by rw [norm_sub_rev]) (fun i ↦ by simp [h0]),
      sum_allPairs_eq_two_mul_strictPairs (fun i j ↦ (‖m' i - m' j‖ ^ 2) ^ n)
        (fun i j ↦ by rw [norm_sub_rev]) (fun i ↦ by simp [h0])] at hall
    linarith
  have hpow0 : ∀ n : ℕ,
      ∑ ij ∈ strictPairs k, (‖m ij.1 - m ij.2‖ ^ 2) ^ n =
        ∑ ij ∈ strictPairs k, (‖m' ij.1 - m' ij.2‖ ^ 2) ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact hpow_strict n hn
  let e : Fin (strictPairs k).card ≃ strictPairs k := (strictPairs k).equivFin.symm
  have hsq_mult :
      (strictPairs k).val.map (fun ij : Fin k × Fin k ↦ ‖m ij.1 - m ij.2‖ ^ 2) =
        (strictPairs k).val.map (fun ij : Fin k × Fin k ↦ ‖m' ij.1 - m' ij.2‖ ^ 2) := by
    have hfin := multiset_eq_of_powerSum_eq
      (x := fun u : Fin (strictPairs k).card ↦ ‖m (e u).1.1 - m (e u).1.2‖ ^ 2)
      (x' := fun u : Fin (strictPairs k).card ↦ ‖m' (e u).1.1 - m' (e u).1.2‖ ^ 2)
      (fun n _ ↦ by
        rw [e.sum_comp (fun x : strictPairs k ↦ (‖m x.1.1 - m x.1.2‖ ^ 2) ^ n),
          e.sum_comp (fun x : strictPairs k ↦ (‖m' x.1.1 - m' x.1.2‖ ^ 2) ^ n),
          Finset.sum_coe_sort (strictPairs k) (fun ij ↦ (‖m ij.1 - m ij.2‖ ^ 2) ^ n),
          Finset.sum_coe_sort (strictPairs k) (fun ij ↦ (‖m' ij.1 - m' ij.2‖ ^ 2) ^ n)]
        exact hpow0 n)
    have huniv_val : Finset.univ.val.map (fun u : Fin (strictPairs k).card ↦ (e u).1) =
        (strictPairs k).val := by
      have heq : (Finset.univ.image (fun u : Fin (strictPairs k).card ↦ (e u).1)).val =
          (strictPairs k).val := by
        congr 1
        ext ij
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e u).2, fun hij ↦ ⟨e.symm ⟨ij, hij⟩, by simp⟩⟩
      rw [← heq]
      exact (Finset.image_val_of_injOn fun u _ v _ huv ↦ e.injective (Subtype.ext huv)).symm
    have h1 : Finset.univ.val.map
        (fun u : Fin (strictPairs k).card ↦ ‖m (e u).1.1 - m (e u).1.2‖ ^ 2) =
        (strictPairs k).val.map (fun ij : Fin k × Fin k ↦ ‖m ij.1 - m ij.2‖ ^ 2) := by
      rw [← huniv_val, Multiset.map_map]
      rfl
    have h2 : Finset.univ.val.map
        (fun u : Fin (strictPairs k).card ↦ ‖m' (e u).1.1 - m' (e u).1.2‖ ^ 2) =
        (strictPairs k).val.map (fun ij : Fin k × Fin k ↦ ‖m' ij.1 - m' ij.2‖ ^ 2) := by
      rw [← huniv_val, Multiset.map_map]
      rfl
    rw [← h1, ← h2]
    exact hfin
  have hdist_mult : pairwiseDistanceMultiset m = pairwiseDistanceMultiset m' := by
    have hsqrt := congrArg (Multiset.map Real.sqrt) hsq_mult
    simp only [Multiset.map_map, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  obtain ⟨g, σ, hσ⟩ := hm m' hdist_mult
  have hweights_eq : ∀ i : Fin k,
      (equalSimplexWeights k hk).weights (σ i) = (equalSimplexWeights k hk).weights i :=
    fun _ ↦ rfl
  exact ⟨g, σ, hσ,
    multivariateGaussianMixturePDFReal_affineIsometryEquiv g σ hweights_eq hσ,
    multivariateGaussianMixtureMeasure_map_affineIsometryEquiv g σ hweights_eq hσ⟩

/-- **Remark 3.2**: for $1 \le k \le 3$, equal-weight standard normal mixtures are uniquely
reconstructible up to a rigid motion without any geometric assumption on the positions of the
means. -/
theorem thm_equal_weight_gaussian_mixture_of_le_three {k d : ℕ} (hk0 : 1 ≤ k) (hk3 : k ≤ 3)
    {m m' : Fin k → EuclideanSpace ℝ (Fin d)}
    (hlaw : squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure
          (equalSimplexWeights k hk0) m (fun _ ↦ 1)) =
      squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure
          (equalSimplexWeights k hk0) m' (fun _ ↦ 1))) :
    ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin k)),
      (∀ i : Fin k, g (m i) = m' (σ i)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        TauCeti.Probability.multivariateGaussianMixturePDFReal
          (equalSimplexWeights k hk0) m (fun _ ↦ 1) x =
        TauCeti.Probability.multivariateGaussianMixturePDFReal
          (equalSimplexWeights k hk0) m' (fun _ ↦ 1) (g x)) ∧
      (TauCeti.Probability.multivariateGaussianMixtureMeasure
        (equalSimplexWeights k hk0) m (fun _ ↦ 1)).map g =
        TauCeti.Probability.multivariateGaussianMixtureMeasure
          (equalSimplexWeights k hk0) m' (fun _ ↦ 1) :=
  thm_equal_weight_gaussian_mixture hk0 (isDistanceReconstructible_of_le_three hk3 m) hlaw

end EqualWeightIdentifiability

section WeightedIdentifiability

private theorem stdSimplex_sum_weights_eq_one {k : ℕ} (p : StdSimplex ℝ≥0 (Fin k)) :
    ∑ i : Fin k, p.weights i = 1 := by
  have h := p.total
  rw [Finsupp.sum_fintype] at h
  · exact h
  · intro _
    rfl

private theorem injective_of_hasDistinctPairwiseDistances_three_le {k d : ℕ} (hk : 3 ≤ k)
    {m : Fin k → EuclideanSpace ℝ (Fin d)} (hdist : HasDistinctPairwiseDistances m) :
    Function.Injective m := by
  intro i j hij
  by_contra hne
  have hex : ∃ r : Fin k, r ≠ i ∧ r ≠ j := by
    have hcard : ({i, j} : Finset (Fin k)).card ≤ 2 := Finset.card_insert_le _ _
    have hlt : ({i, j} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact ⟨r, hr.1, hr.2⟩
  obtain ⟨r, hri, hrj⟩ := hex
  let p1 : Fin k × Fin k := if i < r then (i, r) else (r, i)
  let p2 : Fin k × Fin k := if j < r then (j, r) else (r, j)
  have hp1 : p1 ∈ strictPairs k := by
    dsimp only [p1]
    split_ifs with h
    · exact mem_strictPairs.mpr h
    · exact mem_strictPairs.mpr (lt_of_le_of_ne (not_lt.mp h) hri)
  have hp2 : p2 ∈ strictPairs k := by
    dsimp only [p2]
    split_ifs with h
    · exact mem_strictPairs.mpr h
    · exact mem_strictPairs.mpr (lt_of_le_of_ne (not_lt.mp h) hrj)
  have hnorm_eq : ‖m p1.1 - m p1.2‖ = ‖m p2.1 - m p2.2‖ := by
    have hn1 : ‖m p1.1 - m p1.2‖ = ‖m i - m r‖ := by
      dsimp only [p1]
      split_ifs
      · rfl
      · exact norm_sub_rev _ _
    have hn2 : ‖m p2.1 - m p2.2‖ = ‖m j - m r‖ := by
      dsimp only [p2]
      split_ifs
      · rfl
      · exact norm_sub_rev _ _
    rw [hn1, hn2, hij]
  have hp_eq : p1 = p2 := hdist hp1 hp2 hnorm_eq
  dsimp only [p1, p2] at hp_eq
  split_ifs at hp_eq with h1 h2 h2
  · exact hne (Prod.mk.injEq i r j r |>.mp hp_eq).1
  · exact hrj (Prod.mk.injEq i r r j |>.mp hp_eq).2
  · exact hri (Prod.mk.injEq r i j r |>.mp hp_eq).2.symm
  · exact hne (Prod.mk.injEq r i r j |>.mp hp_eq).2

private theorem strictPairs_weighted_recovery {k d : ℕ} (hk : 3 ≤ k)
    {p p' : StdSimplex ℝ≥0 (Fin k)} {m m' : Fin k → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ i : Fin k, 0 < p.weights i)
    (hdist : HasDistinctPairwiseDistances m)
    (hm : IsDistanceReconstructible m)
    (hlaw : squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure p m (fun _ ↦ 1)) =
      squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure p' m' (fun _ ↦ 1))) :
    ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin k)),
      (∀ i : Fin k, p'.weights (σ i) = p.weights i) ∧
      (∀ i : Fin k, g (m i) = m' (σ i)) := by
  have hm_inj : Function.Injective m := injective_of_hasDistinctPairwiseDistances_three_le hk hdist
  let e : Fin (strictPairs k).card ≃ strictPairs k := (strictPairs k).equivFin.symm
  let x : Fin (strictPairs k).card → ℝ := fun u ↦ ‖m (e u).1.1 - m (e u).1.2‖ ^ 2
  let x' : Fin (strictPairs k).card → ℝ := fun u ↦ ‖m' (e u).1.1 - m' (e u).1.2‖ ^ 2
  let a : Fin (strictPairs k).card → ℝ := fun u ↦
    (p.weights (e u).1.1 : ℝ) * (p.weights (e u).1.2 : ℝ)
  let a' : Fin (strictPairs k).card → ℝ := fun u ↦
    (p'.weights (e u).1.1 : ℝ) * (p'.weights (e u).1.2 : ℝ)
  let b : Fin (strictPairs k).card → ℝ := fun u ↦ a u * x u
  let b' : Fin (strictPairs k).card → ℝ := fun u ↦ a' u * x' u
  have hx_pos : ∀ u : Fin (strictPairs k).card, 0 < x u := by
    intro u
    have hlt : (e u).1.1 < (e u).1.2 := mem_strictPairs.mp (e u).2
    have hne : m (e u).1.1 ≠ m (e u).1.2 := fun h ↦ (ne_of_lt hlt) (hm_inj h)
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hb_ne : ∀ u : Fin (strictPairs k).card, b u ≠ 0 := by
    intro u
    have ha_pos : 0 < a u :=
      mul_pos (NNReal.coe_pos.mpr (hp _)) (NNReal.coe_pos.mpr (hp _))
    exact mul_ne_zero (ne_of_gt ha_pos) (ne_of_gt (hx_pos u))
  have hx_inj : Function.Injective x := by
    intro u v huv
    have hsq : ‖m (e u).1.1 - m (e u).1.2‖ = ‖m (e v).1.1 - m (e v).1.2‖ := by
      have h1 : Real.sqrt (x u) = Real.sqrt (x v) := congrArg Real.sqrt huv
      simpa only [x, Real.sqrt_sq (norm_nonneg _)] using h1
    exact e.injective (Subtype.ext (hdist (e u).2 (e v).2 hsq))
  have hpow_b : ∀ n : ℕ, weightedPowerSum b x n = weightedPowerSum b' x' n := by
    intro n
    have hmom := sum_mul_norm_sq_pow_eq_of_squaredDistanceLaw_eq hlaw (n + 1)
    have h0 : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
    rw [sum_allPairs_eq_two_mul_strictPairs
        (fun i j ↦ (p.weights i : ℝ) * (p.weights j : ℝ) * (‖m i - m j‖ ^ 2) ^ (n + 1))
        (fun i j ↦ by rw [norm_sub_rev]; ring) (fun i ↦ by simp [h0]),
      sum_allPairs_eq_two_mul_strictPairs
        (fun i j ↦ (p'.weights i : ℝ) * (p'.weights j : ℝ) * (‖m' i - m' j‖ ^ 2) ^ (n + 1))
        (fun i j ↦ by rw [norm_sub_rev]; ring) (fun i ↦ by simp [h0])] at hmom
    have hstrict_eq :
        ∑ ij ∈ strictPairs k,
          (p.weights ij.1 : ℝ) * (p.weights ij.2 : ℝ) * (‖m ij.1 - m ij.2‖ ^ 2) ^ (n + 1) =
        ∑ ij ∈ strictPairs k,
          (p'.weights ij.1 : ℝ) * (p'.weights ij.2 : ℝ) * (‖m' ij.1 - m' ij.2‖ ^ 2) ^ (n + 1) := by
      linarith
    rw [← Finset.sum_coe_sort (strictPairs k) (fun ij ↦
        (p.weights ij.1 : ℝ) * (p.weights ij.2 : ℝ) * (‖m ij.1 - m ij.2‖ ^ 2) ^ (n + 1)),
      ← Finset.sum_coe_sort (strictPairs k) (fun ij ↦
        (p'.weights ij.1 : ℝ) * (p'.weights ij.2 : ℝ) * (‖m' ij.1 - m' ij.2‖ ^ 2) ^ (n + 1)),
      ← e.sum_comp (fun z : strictPairs k ↦
        (p.weights z.1.1 : ℝ) * (p.weights z.1.2 : ℝ) *
          (‖m z.1.1 - m z.1.2‖ ^ 2) ^ (n + 1)),
      ← e.sum_comp (fun z : strictPairs k ↦
        (p'.weights z.1.1 : ℝ) * (p'.weights z.1.2 : ℝ) *
          (‖m' z.1.1 - m' z.1.2‖ ^ 2) ^ (n + 1))] at hstrict_eq
    rw [weightedPowerSum_def, weightedPowerSum_def]
    convert hstrict_eq using 2 <;>
      · dsimp only [b, b', a, a', x, x']
        rw [pow_succ']
        ring
  obtain ⟨τ, hτ, _⟩ := existsUnique_perm_of_weightedPowerSum_eq hb_ne hx_inj fun n _ ↦ hpow_b n
  have ha_eq : ∀ u : Fin (strictPairs k).card, a' u = a (τ u) ∧ x' u = x (τ u) := by
    intro u
    obtain ⟨hb_u, hx_u⟩ := hτ u
    refine ⟨?_, hx_u⟩
    dsimp only [b, b'] at hb_u
    rw [hx_u] at hb_u
    exact mul_right_cancel₀ (ne_of_gt (hx_pos (τ u))) hb_u
  have huniv_val : Finset.univ.val.map (fun u : Fin (strictPairs k).card ↦ (e u).1) =
      (strictPairs k).val := by
    have heq : (Finset.univ.image (fun u : Fin (strictPairs k).card ↦ (e u).1)).val =
        (strictPairs k).val := by
      congr 1
      ext ij
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (e u).2, fun hij ↦ ⟨e.symm ⟨ij, hij⟩, by simp⟩⟩
    rw [← heq]
    exact (Finset.image_val_of_injOn fun u _ v _ huv ↦ e.injective (Subtype.ext huv)).symm
  have hdist_mult : pairwiseDistanceMultiset m = pairwiseDistanceMultiset m' := by
    have hx_mult : Finset.univ.val.map x = Finset.univ.val.map x' := by
      have hfun : x' = x ∘ τ := funext fun u ↦ (ha_eq u).2
      have hperm : Finset.univ.val.map τ = Finset.univ.val := by
        simpa only [Finset.map_val, Equiv.coe_toEmbedding] using
          congrArg Finset.val (Finset.map_univ_equiv τ)
      rw [hfun, ← Multiset.map_map, hperm]
    have hsqrt := congrArg (Multiset.map Real.sqrt) hx_mult
    have h1 : (Finset.univ.val.map x).map Real.sqrt = pairwiseDistanceMultiset m := by
      rw [pairwiseDistanceMultiset_def, ← huniv_val, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun u _ ↦ ?_
      simp [x, Real.sqrt_sq (norm_nonneg _)]
    have h2 : (Finset.univ.val.map x').map Real.sqrt = pairwiseDistanceMultiset m' := by
      rw [pairwiseDistanceMultiset_def, ← huniv_val, Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun u _ ↦ ?_
      simp [x', Real.sqrt_sq (norm_nonneg _)]
    rw [← h1, ← h2]
    exact hsqrt
  obtain ⟨g, σ, hσ⟩ := hm m' hdist_mult
  have hprod_eq : ∀ i j : Fin k, i ≠ j →
      (p'.weights (σ i) : ℝ) * (p'.weights (σ j) : ℝ) =
        (p.weights i : ℝ) * (p.weights j : ℝ) := by
    intro i j hij
    let p_ij : Fin k × Fin k := if i < j then (i, j) else (j, i)
    let p_σ : Fin k × Fin k := if σ i < σ j then (σ i, σ j) else (σ j, σ i)
    have hp_ij : p_ij ∈ strictPairs k := by
      dsimp only [p_ij]
      split_ifs with h
      · exact mem_strictPairs.mpr h
      · exact mem_strictPairs.mpr (lt_of_le_of_ne (not_lt.mp h) hij.symm)
    have hp_σ : p_σ ∈ strictPairs k := by
      dsimp only [p_σ]
      split_ifs with h
      · exact mem_strictPairs.mpr h
      · exact mem_strictPairs.mpr (lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne hij.symm))
    let u : Fin (strictPairs k).card := e.symm ⟨p_ij, hp_ij⟩
    let u' : Fin (strictPairs k).card := e.symm ⟨p_σ, hp_σ⟩
    have hx_match : x (τ u') = x u := by
      rw [← (ha_eq u').2]
      have hnorm_u' : ‖m' (e u').1.1 - m' (e u').1.2‖ = ‖m' (σ i) - m' (σ j)‖ := by
        have heu' : (e u').1 = p_σ := congrArg Subtype.val (e.apply_symm_apply ⟨p_σ, hp_σ⟩)
        rw [heu']
        dsimp only [p_σ]
        split_ifs
        · rfl
        · exact norm_sub_rev _ _
      have hnorm_u : ‖m (e u).1.1 - m (e u).1.2‖ = ‖m i - m j‖ := by
        have heu : (e u).1 = p_ij := congrArg Subtype.val (e.apply_symm_apply ⟨p_ij, hp_ij⟩)
        rw [heu]
        dsimp only [p_ij]
        split_ifs
        · rfl
        · exact norm_sub_rev _ _
      dsimp only [x', x]
      rw [hnorm_u', hnorm_u, ← hσ i, ← hσ j, ← dist_eq_norm, ← dist_eq_norm, g.isometry.dist_eq]
    have hτu' : τ u' = u := hx_inj hx_match
    have ha_match : a' u' = a u := by
      rw [(ha_eq u').1, hτu']
    have ha_u' : a' u' = (p'.weights (σ i) : ℝ) * (p'.weights (σ j) : ℝ) := by
      have heu' : (e u').1 = p_σ := congrArg Subtype.val (e.apply_symm_apply ⟨p_σ, hp_σ⟩)
      dsimp only [a']
      rw [heu']
      dsimp only [p_σ]
      split_ifs
      · rfl
      · exact mul_comm _ _
    have ha_u : a u = (p.weights i : ℝ) * (p.weights j : ℝ) := by
      have heu : (e u).1 = p_ij := congrArg Subtype.val (e.apply_symm_apply ⟨p_ij, hp_ij⟩)
      dsimp only [a]
      rw [heu]
      dsimp only [p_ij]
      split_ifs
      · rfl
      · exact mul_comm _ _
    rw [← ha_u', ← ha_u]
    exact ha_match
  refine ⟨g, σ, fun i ↦ ?_, hσ⟩
  have hex_j : ∃ j : Fin k, j ≠ i := by
    have hlt : ({i} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
      simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨j, Finset.notMem_singleton.mp hj⟩
  obtain ⟨j, hji⟩ := hex_j
  have hex_l : ∃ l : Fin k, l ≠ i ∧ l ≠ j := by
    have hcard : ({i, j} : Finset (Fin k)).card ≤ 2 := Finset.card_insert_le _ _
    have hlt : ({i, j} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact ⟨l, hl.1, hl.2⟩
  obtain ⟨l, hli, hlj⟩ := hex_l
  have hij_eq := hprod_eq i j hji.symm
  have hil_eq := hprod_eq i l hli.symm
  have hjl_eq := hprod_eq j l hlj.symm
  have hpj_pos : (0 : ℝ) < p.weights j := NNReal.coe_pos.mpr (hp j)
  have hpl_pos : (0 : ℝ) < p.weights l := NNReal.coe_pos.mpr (hp l)
  have hsq_eq : ((p'.weights (σ i) : ℝ)) ^ 2 = ((p.weights i : ℝ)) ^ 2 := by
    have hmul :
        ((p'.weights (σ i) : ℝ) * (p'.weights (σ j) : ℝ)) *
          ((p'.weights (σ i) : ℝ) * (p'.weights (σ l) : ℝ)) =
        ((p.weights i : ℝ) * (p.weights j : ℝ)) *
          ((p.weights i : ℝ) * (p.weights l : ℝ)) := by
      rw [hij_eq, hil_eq]
    have hrearr :
        ((p'.weights (σ i) : ℝ)) ^ 2 * ((p.weights j : ℝ) * (p.weights l : ℝ)) =
        ((p.weights i : ℝ)) ^ 2 * ((p.weights j : ℝ) * (p.weights l : ℝ)) := by
      calc
        ((p'.weights (σ i) : ℝ)) ^ 2 * ((p.weights j : ℝ) * (p.weights l : ℝ)) =
            ((p'.weights (σ i) : ℝ)) ^ 2 *
              ((p'.weights (σ j) : ℝ) * (p'.weights (σ l) : ℝ)) := by rw [hjl_eq]
        _ = ((p'.weights (σ i) : ℝ) * (p'.weights (σ j) : ℝ)) *
              ((p'.weights (σ i) : ℝ) * (p'.weights (σ l) : ℝ)) := by ring
        _ = ((p.weights i : ℝ) * (p.weights j : ℝ)) *
              ((p.weights i : ℝ) * (p.weights l : ℝ)) := hmul
        _ = ((p.weights i : ℝ)) ^ 2 * ((p.weights j : ℝ) * (p.weights l : ℝ)) := by ring
    exact mul_right_cancel₀ (mul_ne_zero (ne_of_gt hpj_pos) (ne_of_gt hpl_pos)) hrearr
  ext
  have habs := congrArg Real.sqrt hsq_eq
  simpa only [Real.sqrt_sq (NNReal.coe_nonneg _)] using habs

/-- **Theorem 4.1** (Boutin–King–Walther): let
$\rho(x) = \sum_{i=1}^k \pi_i \mathcal{N}(\mu_i, I_d)$
and $\bar{\rho}(x) = \sum_{i=1}^k \bar{\pi}_i \mathcal{N}(\bar{\mu}_i, I_d)$ be mixtures of $k$
isotropic normal distributions with strictly positive weights. Suppose that the means
$\mu_1, \dots, \mu_k$ have pairwise distinct distances $\|\mu_i - \mu_j\|$ (`i < j`) and are
reconstructible from their multiset of pairwise distances. If $\rho$ and $\bar{\rho}$ induce the
same squared-distance distribution, then there exists a rigid motion $g \in E(d)$ such that
$\rho(x) = \bar{\rho}(g \cdot x)$ and $g_* \mu = \bar{\mu}$. -/
theorem thm_weighted_gaussian_mixture {k d : ℕ}
    {p p' : StdSimplex ℝ≥0 (Fin k)} {m m' : Fin k → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ i : Fin k, 0 < p.weights i)
    (hp' : ∀ i : Fin k, 0 < p'.weights i)
    (hdist : HasDistinctPairwiseDistances m)
    (hm : IsDistanceReconstructible m)
    (hlaw : squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure p m (fun _ ↦ 1)) =
      squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure p' m' (fun _ ↦ 1))) :
    ∃ g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ x : EuclideanSpace ℝ (Fin d),
        TauCeti.Probability.multivariateGaussianMixturePDFReal p m (fun _ ↦ 1) x =
        TauCeti.Probability.multivariateGaussianMixturePDFReal p' m' (fun _ ↦ 1) (g x)) ∧
      (TauCeti.Probability.multivariateGaussianMixtureMeasure p m (fun _ ↦ 1)).map g =
        TauCeti.Probability.multivariateGaussianMixtureMeasure p' m' (fun _ ↦ 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hsum := stdSimplex_sum_weights_eq_one p
    simp at hsum
  by_cases hk1 : k = 1
  · subst hk1
    have hp0 : p.weights 0 = 1 := by
      have hs := stdSimplex_sum_weights_eq_one p
      rwa [Fin.sum_univ_one] at hs
    have hp'0 : p'.weights 0 = 1 := by
      have hs := stdSimplex_sum_weights_eq_one p'
      rwa [Fin.sum_univ_one] at hs
    let g := AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (m' 0 - m 0)
    have hm0 : ∀ i : Fin 1, g (m i) = m' ((1 : Equiv.Perm (Fin 1)) i) := by
      intro i
      fin_cases i
      simp [g, vadd_eq_add]
    have hp0_eq : ∀ i : Fin 1, p'.weights ((1 : Equiv.Perm (Fin 1)) i) = p.weights i := by
      intro i
      fin_cases i
      simp [hp0, hp'0]
    exact ⟨g,
      multivariateGaussianMixturePDFReal_affineIsometryEquiv g 1 hp0_eq hm0,
      multivariateGaussianMixtureMeasure_map_affineIsometryEquiv g 1 hp0_eq hm0⟩
  by_cases hk2 : k = 2
  · subst hk2
    have hstrict2 : strictPairs 2 = {(0, 1)} := by decide
    have hmom1 := sum_mul_norm_sq_pow_eq_of_squaredDistanceLaw_eq hlaw 1
    have hmom2 := sum_mul_norm_sq_pow_eq_of_squaredDistanceLaw_eq hlaw 2
    rw [sum_allPairs_eq_two_mul_strictPairs
        (fun i j ↦ (p.weights i : ℝ) * (p.weights j : ℝ) * (‖m i - m j‖ ^ 2) ^ 1)
        (fun i j ↦ by rw [norm_sub_rev]; ring) (fun i ↦ by simp),
      sum_allPairs_eq_two_mul_strictPairs
        (fun i j ↦ (p'.weights i : ℝ) * (p'.weights j : ℝ) * (‖m' i - m' j‖ ^ 2) ^ 1)
        (fun i j ↦ by rw [norm_sub_rev]; ring) (fun i ↦ by simp),
      hstrict2] at hmom1
    rw [sum_allPairs_eq_two_mul_strictPairs
        (fun i j ↦ (p.weights i : ℝ) * (p.weights j : ℝ) * (‖m i - m j‖ ^ 2) ^ 2)
        (fun i j ↦ by rw [norm_sub_rev]; ring) (fun i ↦ by simp),
      sum_allPairs_eq_two_mul_strictPairs
        (fun i j ↦ (p'.weights i : ℝ) * (p'.weights j : ℝ) * (‖m' i - m' j‖ ^ 2) ^ 2)
        (fun i j ↦ by rw [norm_sub_rev]; ring) (fun i ↦ by simp),
      hstrict2] at hmom2
    simp only [Finset.sum_singleton, pow_one] at hmom1 hmom2
    set w := (p.weights 0 : ℝ) * (p.weights 1 : ℝ)
    set w' := (p'.weights 0 : ℝ) * (p'.weights 1 : ℝ)
    set d2 := ‖m 0 - m 1‖ ^ 2
    set d'2 := ‖m' 0 - m' 1‖ ^ 2
    have hw_pos : 0 < w := mul_pos (NNReal.coe_pos.mpr (hp 0)) (NNReal.coe_pos.mpr (hp 1))
    have hw'_pos : 0 < w' := mul_pos (NNReal.coe_pos.mpr (hp' 0)) (NNReal.coe_pos.mpr (hp' 1))
    have hd2_eq : d2 = d'2 := by
      rcases eq_or_ne d2 0 with hd0 | hd_ne
      · have heq1 : w' * d'2 = 0 := by
          rw [hd0, mul_zero] at hmom1
          linarith
        have hd'0 : d'2 = 0 := (mul_eq_zero.mp heq1).resolve_left (ne_of_gt hw'_pos)
        exact hd0.trans hd'0.symm
      · have heq1 : w * d2 = w' * d'2 := by linarith
        have heq2 : w * d2 ^ 2 = w' * d'2 ^ 2 := by linarith
        have hd'2_ne : d'2 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at heq1
          exact mul_ne_zero (ne_of_gt hw_pos) hd_ne heq1
        calc
          d2 = (w * d2 ^ 2) / (w * d2) := by
            field_simp [ne_of_gt hw_pos, hd_ne]
          _ = (w' * d'2 ^ 2) / (w' * d'2) := by rw [heq1, heq2]
          _ = d'2 := by field_simp [ne_of_gt hw'_pos, hd'2_ne]
    rcases eq_or_ne d2 0 with hd0 | hd_ne
    · have hm01 : m 1 = m 0 := by
        have hsq0 : ‖m 0 - m 1‖ = 0 := sq_eq_zero_iff.mp hd0
        exact (sub_eq_zero.mp (norm_eq_zero.mp hsq0)).symm
      have hm'01 : m' 1 = m' 0 := by
        have hsq0 : ‖m' 0 - m' 1‖ = 0 := sq_eq_zero_iff.mp (hd2_eq.symm.trans hd0)
        exact (sub_eq_zero.mp (norm_eq_zero.mp hsq0)).symm
      have hm_const : m = fun _ ↦ m 0 := by
        ext i
        fin_cases i <;> simp [hm01]
      have hm'_const : m' = fun _ ↦ m' 0 := by
        ext i
        fin_cases i <;> simp [hm'01]
      let g := AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (m' 0 - m 0)
      have hg0 : g (m 0) = m' 0 := by simp [g, vadd_eq_add]
      refine ⟨g, fun x ↦ ?_, ?_⟩
      · have hpos1 : ∀ _ : Fin 2, (1 : Matrix (Fin d) (Fin d) ℝ).PosDef :=
          fun _ ↦ Matrix.PosDef.one
        rw [TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef
            (fun i _ ↦ hpos1 i),
          TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef
            (fun i _ ↦ hpos1 i),
          hm_const, hm'_const, ← Finset.sum_mul, ← Finset.sum_mul]
        have hsum_p : (∑ i : Fin 2, (p.weights i : ℝ)) = 1 := by
          exact_mod_cast stdSimplex_sum_weights_eq_one p
        have hsum_p' : (∑ i : Fin 2, (p'.weights i : ℝ)) = 1 := by
          exact_mod_cast stdSimplex_sum_weights_eq_one p'
        rw [hsum_p, hsum_p', one_mul, one_mul, ← hg0,
          multivariateGaussianPDFReal_one_affineIsometryEquiv (m 0) x g]
      · rw [hm_const, hm'_const, TauCeti.Probability.multivariateGaussianMixtureMeasure_const,
          TauCeti.Probability.multivariateGaussianMixtureMeasure_const,
          multivariateGaussian_map_affineIsometryEquiv, hg0]
    · have heq1 : w * d2 = w' * d'2 := by linarith
      rw [← hd2_eq] at heq1
      have hw_eq : w = w' := mul_right_cancel₀ hd_ne heq1
      have hsum_p : (p.weights 0 : ℝ) + (p.weights 1 : ℝ) = 1 := by
        have hs := stdSimplex_sum_weights_eq_one p
        rw [Fin.sum_univ_two] at hs
        exact_mod_cast hs
      have hsum_p' : (p'.weights 0 : ℝ) + (p'.weights 1 : ℝ) = 1 := by
        have hs := stdSimplex_sum_weights_eq_one p'
        rw [Fin.sum_univ_two] at hs
        exact_mod_cast hs
      have hquad : ((p'.weights 0 : ℝ) - (p.weights 0 : ℝ)) *
          ((p'.weights 0 : ℝ) - (p.weights 1 : ℝ)) = 0 := by
        dsimp only [w, w'] at hw_eq
        linear_combination (p'.weights 0 : ℝ) * (hsum_p' - hsum_p) + hw_eq
      have hnorm_eq : ‖m 0 - m 1‖ = ‖m' 0 - m' 1‖ := by
        have h1 := congrArg Real.sqrt hd2_eq
        simpa only [d2, d'2, Real.sqrt_sq (norm_nonneg _)] using h1
      rcases mul_eq_zero.mp hquad with h0 | h1
      · have hp0_eq : p'.weights 0 = p.weights 0 := NNReal.coe_injective (sub_eq_zero.mp h0)
        have hp1_eq : p'.weights 1 = p.weights 1 := by
          ext
          linarith [show (p'.weights 0 : ℝ) = (p.weights 0 : ℝ) from sub_eq_zero.mp h0]
        have hdist1 : ∀ i j : Fin 2, ‖m i - m j‖ = ‖m' ((1 : Equiv.Perm (Fin 2)) i) -
            m' ((1 : Equiv.Perm (Fin 2)) j)‖ := by
          intro i j
          fin_cases i <;> fin_cases j <;> simp [hnorm_eq, norm_sub_rev]
        let g := affineIsometryOfGram m m' 0 1 hdist1
        have hp_perm : ∀ i : Fin 2, p'.weights ((1 : Equiv.Perm (Fin 2)) i) = p.weights i := by
          intro i
          fin_cases i <;> simp [hp0_eq, hp1_eq]
        exact ⟨g,
          multivariateGaussianMixturePDFReal_affineIsometryEquiv g 1 hp_perm
            (affineIsometryOfGram_apply m m' 0 1 hdist1),
          multivariateGaussianMixtureMeasure_map_affineIsometryEquiv g 1 hp_perm
            (affineIsometryOfGram_apply m m' 0 1 hdist1)⟩
      · have hp0_eq : p'.weights 0 = p.weights 1 := NNReal.coe_injective (sub_eq_zero.mp h1)
        have hp1_eq : p'.weights 1 = p.weights 0 := by
          ext
          linarith [show (p'.weights 0 : ℝ) = (p.weights 1 : ℝ) from sub_eq_zero.mp h1]
        let swap2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
        have hdist_swap : ∀ i j : Fin 2, ‖m i - m j‖ = ‖m' (swap2 i) - m' (swap2 j)‖ := by
          intro i j
          fin_cases i <;> fin_cases j <;> simp [swap2, hnorm_eq, norm_sub_rev]
        let g := affineIsometryOfGram m m' 0 swap2 hdist_swap
        have hp_perm : ∀ i : Fin 2, p'.weights (swap2 i) = p.weights i := by
          intro i
          fin_cases i <;> simp [swap2, hp0_eq, hp1_eq]
        exact ⟨g,
          multivariateGaussianMixturePDFReal_affineIsometryEquiv g swap2 hp_perm
            (affineIsometryOfGram_apply m m' 0 swap2 hdist_swap),
          multivariateGaussianMixtureMeasure_map_affineIsometryEquiv g swap2 hp_perm
            (affineIsometryOfGram_apply m m' 0 swap2 hdist_swap)⟩
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨g, σ, hp_perm, hm_perm⟩ := strictPairs_weighted_recovery hk3 hp hdist hm hlaw
    exact ⟨g,
      multivariateGaussianMixturePDFReal_affineIsometryEquiv g σ hp_perm hm_perm,
      multivariateGaussianMixtureMeasure_map_affineIsometryEquiv g σ hp_perm hm_perm⟩

/-- Parameter-level recovery in **Theorem 4.1** for $k \ge 3$ components: both the mixture
weights and the component means are uniquely determined up to a rigid motion $g \in E(d)$ and a
common permutation $\sigma \in S_k$. -/
theorem thm_weighted_gaussian_mixture_params {k d : ℕ} (hk : 3 ≤ k)
    {p p' : StdSimplex ℝ≥0 (Fin k)} {m m' : Fin k → EuclideanSpace ℝ (Fin d)}
    (hp : ∀ i : Fin k, 0 < p.weights i)
    (hdist : HasDistinctPairwiseDistances m)
    (hm : IsDistanceReconstructible m)
    (hlaw : squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure p m (fun _ ↦ 1)) =
      squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure p' m' (fun _ ↦ 1))) :
    ∃ (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin k)),
      (∀ i : Fin k, p'.weights (σ i) = p.weights i) ∧
      (∀ i : Fin k, g (m i) = m' (σ i)) :=
  strictPairs_weighted_recovery hk hp hdist hm hlaw

end WeightedIdentifiability

end Papers.arxiv_2111_10834
