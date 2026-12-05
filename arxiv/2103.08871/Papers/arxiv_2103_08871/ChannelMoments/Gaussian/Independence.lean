module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08871.ChannelMoments.Gaussian.Measures
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Complex.Order
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Canonical Scattering Sub-Laws and Column Independence

This module establishes the joint and marginal laws, column independence, and unitary
phase-twist invariance for the standard proper complex Gaussian measures `stdVecMeasure`,
`stdMatMeasure`, and `stdUsersMeasure` (`arXiv:2103.08871v2`, Section III).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix

/-- Joint product law of independent BS-to-RIS and RIS-to-user scattering channels. -/
lemma hasLaw_scatteringPair {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Gtilde : Ω → Matrix (Fin N) (Fin M) ℂ} {htilde : Ω → Fin K → Fin N → ℂ}
    (hG : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)) P)
    (hh : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (1 : Matrix (Fin N) (Fin N) ℂ)) P)
    (hindGH : IndepFun Gtilde htilde P)
    (hindh : iIndepFun (fun k ω ↦ htilde ω k) P) :
    HasLaw (fun ω ↦ ((fun p : Fin N × Fin M ↦ Gtilde ω p.1 p.2), htilde ω))
      ((stdMatMeasure N M).prod (stdUsersMeasure N K)) P := by
  have hG' : HasLaw (fun ω (p : Fin N × Fin M) ↦ Gtilde ω p.1 p.2) (stdMatMeasure N M) P := hG
  have hh' : ∀ k : Fin K, HasLaw (fun ω ↦ htilde ω k) (stdVecMeasure N) P := hh
  have hpi : HasLaw htilde (stdUsersMeasure N K) P := hindh.hasLaw_pi hh'
  have hG_meas :
      Measurable (fun G : Matrix (Fin N) (Fin M) ℂ ↦ fun p : Fin N × Fin M ↦ G p.1 p.2) :=
    Measurable.of_eval fun p ↦ Matrix.measurable_apply
  exact (hindGH.comp hG_meas measurable_id).hasLaw_prod hG' hpi

/-- Marginal coordinate law of a single user channel vector under `stdUsersMeasure`. -/
lemma hasLaw_eval_stdUsersMeasure (N K : ℕ) (k : Fin K) :
    HasLaw (fun h : Fin K → Fin N → ℂ ↦ h k) (stdVecMeasure N) (stdUsersMeasure N K) :=
  (measurePreserving_eval (fun _ : Fin K ↦ stdVecMeasure N) k).hasLaw

/-- Pairwise independence of distinct user channel vectors under `stdUsersMeasure`. -/
lemma indepFun_eval_stdUsersMeasure (N K : ℕ) {i k : Fin K} (hik : i ≠ k) :
    IndepFun (fun h : Fin K → Fin N → ℂ ↦ h k) (fun h : Fin K → Fin N → ℂ ↦ h i)
      (stdUsersMeasure N K) := by
  rw [stdUsersMeasure_def]
  exact (iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun hik.symm

/-- Joint marginal law of two distinct user channel vectors under `stdUsersMeasure`. -/
lemma hasLaw_pair_stdUsersMeasure (N K : ℕ) {i k : Fin K} (hik : i ≠ k) :
    HasLaw (fun h : Fin K → Fin N → ℂ ↦ (h k, h i))
      ((stdVecMeasure N).prod (stdVecMeasure N)) (stdUsersMeasure N K) :=
  (indepFun_eval_stdUsersMeasure N K hik).hasLaw_prod
    (hasLaw_eval_stdUsersMeasure N K k) (hasLaw_eval_stdUsersMeasure N K i)

/-- Marginal column law of the BS-to-RIS matrix under `stdMatMeasure`. -/
lemma hasLaw_col_stdMatMeasure (N M : ℕ) (m : Fin M) :
    HasLaw (fun g : Fin N × Fin M → ℂ ↦ fun n : Fin N ↦ g (n, m))
      (stdVecMeasure N) (stdMatMeasure N M) := by
  rw [stdVecMeasure_def, stdMatMeasure_def]
  have h := (HasLaw.id (μ := TauCeti.Probability.properComplexGaussianMeasure 0
    (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ))).comp_properComplexGaussianMeasure
    Matrix.PosSemidef.one (fun n : Fin N ↦ (n, m))
  have hsub :
      (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ).submatrix
        (fun n : Fin N ↦ (n, m)) (fun n : Fin N ↦ (n, m)) = 1 := by
    ext n₁ n₂; simp [Matrix.one_apply]
  have hzero : ((0 : Fin N × Fin M → ℂ) ∘ fun n : Fin N ↦ (n, m)) = 0 := rfl
  rw [hsub, hzero] at h
  exact h

private lemma iIndepFun_col_stdMatMeasure (N M : ℕ) :
    iIndepFun (fun (m : Fin M) (g : Fin N × Fin M → ℂ) (n : Fin N) ↦ g (n, m))
      (stdMatMeasure N M) := by
  rw [stdMatMeasure_def]
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N × Fin M → ℂ)
    (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
  have hreal := (HasLaw.id (μ := μ)).complexToRealEuclidean_properComplexGaussianMeasure
  dsimp only [id_eq] at hreal
  have hgauss :
      HasGaussianLaw (fun g : Fin N × Fin M → ℂ ↦
        TauCeti.complexToRealEuclidean (Fin N × Fin M) g) μ :=
    hreal.hasGaussianLaw
  let X : Fin M → Fin N × Bool → (Fin N × Fin M → ℂ) → ℝ :=
    fun m nb g ↦ if nb.2 then (g (nb.1, m)).im else (g (nb.1, m)).re
  let idx : Fin M → Fin N × Bool → (Fin N × Fin M) ⊕ (Fin N × Fin M) :=
    fun m nb ↦ if nb.2 then Sum.inr (nb.1, m) else Sum.inl (nb.1, m)
  let φ : EuclideanSpace ℝ ((Fin N × Fin M) ⊕ (Fin N × Fin M)) →L[ℝ]
      (Fin M → Fin N × Bool → ℝ) :=
    ContinuousLinearMap.pi fun m ↦ ContinuousLinearMap.pi fun nb ↦
      EuclideanSpace.proj (idx m nb)
  have hXeq :
      (fun g m nb ↦ X m nb g) =
        φ ∘ fun g ↦ TauCeti.complexToRealEuclidean (Fin N × Fin M) g := by
    ext g m ⟨n, b⟩; cases b <;> simp [X, φ, idx, TauCeti.complexToRealEuclidean_apply]
  have hXgauss : HasGaussianLaw (fun g m nb ↦ X m nb g) μ := by rw [hXeq]; exact hgauss.map φ
  have hcov : ∀ m₁ m₂, m₁ ≠ m₂ → ∀ nb₁ nb₂, cov[X m₁ nb₁, X m₂ nb₂; μ] = 0 := by
    intro m₁ m₂ hm nb₁ nb₂
    have hX1 :
        X m₁ nb₁ =
          fun g ↦ (TauCeti.complexToRealEuclidean (Fin N × Fin M) g).ofLp (idx m₁ nb₁) := by
      ext g; rcases nb₁ with ⟨n₁, b₁⟩
      cases b₁ <;> simp [X, idx, TauCeti.complexToRealEuclidean_apply]
    have hX2 :
        X m₂ nb₂ =
          fun g ↦ (TauCeti.complexToRealEuclidean (Fin N × Fin M) g).ofLp (idx m₂ nb₂) := by
      ext g; rcases nb₂ with ⟨n₂, b₂⟩
      cases b₂ <;> simp [X, idx, TauCeti.complexToRealEuclidean_apply]
    rw [hX1, hX2,
      hreal.covariance_fun_comp
        (f := fun x : EuclideanSpace ℝ ((Fin N × Fin M) ⊕ (Fin N × Fin M)) ↦
          x.ofLp (idx m₁ nb₁))
        (g := fun x : EuclideanSpace ℝ ((Fin N × Fin M) ⊕ (Fin N × Fin M)) ↦
          x.ofLp (idx m₂ nb₂))
        (EuclideanSpace.proj (idx m₁ nb₁)).continuous.measurable.aemeasurable
        (EuclideanSpace.proj (idx m₂ nb₂)).continuous.measurable.aemeasurable,
      covariance_eval_multivariateGaussian
        ((TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).2
          Matrix.PosSemidef.one)]
    rcases nb₁ with ⟨n₁, b₁⟩; rcases nb₂ with ⟨n₂, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [idx, hm]
  have hind := hXgauss.iIndepFun_of_covariance_eval hcov
  let recon : (Fin N × Bool → ℝ) → (Fin N → ℂ) :=
    fun f n ↦ (f (n, false) : ℂ) + (f (n, true) : ℂ) * Complex.I
  have hZeq :
      (fun (m : Fin M) (g : Fin N × Fin M → ℂ) (n : Fin N) ↦ g (n, m)) =
        fun m g ↦ recon (fun nb ↦ X m nb g) := by
    ext m g n; simp [recon, X, Complex.re_add_im]
  rw [hZeq]
  exact hind.comp (fun _ ↦ recon) (fun _ ↦ by fun_prop)

/-- Pairwise independence of distinct columns of `stdMatMeasure`. -/
lemma indepFun_col_stdMatMeasure (N M : ℕ) {m₁ m₂ : Fin M} (hm : m₁ ≠ m₂) :
    IndepFun (fun g : Fin N × Fin M → ℂ ↦ fun n : Fin N ↦ g (n, m₁))
      (fun g : Fin N × Fin M → ℂ ↦ fun n : Fin N ↦ g (n, m₂)) (stdMatMeasure N M) :=
  (iIndepFun_col_stdMatMeasure N M).indepFun hm

/-- Unitary phase-twist invariance of `stdVecMeasure`. -/
lemma hasLaw_phaseTwist_stdVecMeasure (N : ℕ) (w : Fin N → ℂ) (hw : ∀ n, ‖w n‖ = 1) :
    HasLaw (fun z : Fin N → ℂ ↦ fun n ↦ w n * z n) (stdVecMeasure N) (stdVecMeasure N) := by
  rw [stdVecMeasure_def]
  let L : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal w
  have hL : (fun z : Fin N → ℂ ↦ fun n ↦ w n * z n) = fun z ↦ L *ᵥ z + 0 := by
    ext z n; simp [L, Matrix.mulVec_diagonal]
  have hcov : L * (1 : Matrix (Fin N) (Fin N) ℂ) * Lᴴ = 1 := by
    ext i j
    rw [Matrix.mul_one, Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [L, Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply, Matrix.one_apply_eq]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw i, one_pow,
          Complex.ofReal_one]
      · intro r _ hri; simp [L, hri.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.sum_eq_zero]
      · simp [Matrix.one_apply_ne hij]
      · intro r _
        by_cases hri : i = r
        · subst hri; simp [L, Matrix.conjTranspose_apply, Ne.symm hij]
        · simp [L, hri]
  have h := (HasLaw.id (μ := TauCeti.Probability.properComplexGaussianMeasure 0
    (1 : Matrix (Fin N) (Fin N) ℂ))).affine_properComplexGaussianMeasure Matrix.PosSemidef.one L 0
  dsimp only [id_eq] at h
  rw [hL]
  simpa only [Matrix.mulVec_zero, zero_add, hcov] using h

end Papers.arxiv_2103_08871
