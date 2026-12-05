module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schönlein, "Feedback equivalence
   and uniform ensemble reachability", arXiv:2106.00658, https://arxiv.org/abs/2106.00658, DOI:
   https://doi.org/10.1016/j.laa.2022.03.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00658.Brunovsky
public import PaperLib.Optimization.Control.EnsembleReachability.DirrSchonlein
public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix

import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Feedback Equivalence and Uniform Ensemble Reachability (Theorems 2 and 3)

Section 4 (first half) of `main.tex` (``,
lines 980–1167, `arXiv:2106.00658`):

1. **Theorem 2 (``)**: `eigArc`,
   `ackermann_ensemble_vec_of_homeomorph_unitInterval`,
   `ackermann_ensemble_of_homeomorph_unitInterval`, `ackermann_ensemble_vec_of_isJordanArc`,
   `ackermann_ensemble_of_isJordanArc`, `thm2_proof_eigenvalue_overlap_counterexample`.
2. **Theorem 3 (``)**:
   `multi_uer_restrictedFeedback_of_homeomorph_unitInterval`,
   `multi_uer_restrictedFeedback_of_isJordanArc`, `thm3_proof_Btilde_kappa_zero_counterexample`,
   `thm3_proof_Btilde_order_counterexample`.

Controllability indices, Remark 1, and Example 1 (``, lines 1168–1342)
are formalized in `Papers/arxiv_2106_00658/ControllabilityIndices.lean`.

## Formalization Notes

* Line 1005 defines `\lambda_l(\theta) = (l + 1) - \gamma^{-1}(\theta)` whose adjacent arcs
  overlap (`\lambda_1(0) = \lambda_2(1) = 2`); `eigArc` uses disjoint intervals
  `[2j + 1, 2j + 3/2]`. Line 1021 writes `A - bf` in place of `A + bf`.
* Line 1077 omits zero-index masking and places `b_1 = e_1` first, failing when `\kappa_1 = 0` or
  when later columns wrap through the companion's last row early (`\kappa = (3, 1)`). Placing a
  maximizing index `jLast` at `n - \kappa_{jLast}` repairs both flaws.
-/

public section

namespace Papers.arxiv_2106_00658

open Matrix Polynomial
open PaperLib.Matrix
open scoped unitInterval

/-! ### 1. Disjoint spectral arcs and Theorem 2 (``) -/

section TheoremTwo

/-- Disjoint real spectral arcs `j ↦ [2j + 1, 2j + 3/2] ⊂ (0, ∞) ⊂ ℂ` parameterized by `I`. -/
@[expose] noncomputable def eigArc (n : ℕ) (j : Fin n) (t : unitInterval) : ℂ :=
  (((2 * (j : ℕ) : ℝ) + (t : ℝ) / 2 + 1 : ℝ) : ℂ)

/-- Definitional unfolding of `eigArc`. -/
theorem eigArc_def (n : ℕ) (j : Fin n) (t : unitInterval) :
    eigArc n j t = (((2 * (j : ℕ) : ℝ) + (t : ℝ) / 2 + 1 : ℝ) : ℂ) := rfl

/-- Evaluation of `eigArc` as a real-valued complex number. -/
@[simp, grind =] theorem eigArc_apply (n : ℕ) (j : Fin n) (t : unitInterval) :
    eigArc n j t = ((2 * (j : ℕ) : ℝ) + (t : ℝ) / 2 + 1 : ℂ) := by rw [eigArc_def]; push_cast; rfl

/-- Continuity of `t ↦ eigArc n j t` on `unitInterval`. -/
theorem continuous_eigArc (n : ℕ) (j : Fin n) : Continuous (eigArc n j) := by
  unfold eigArc; exact Complex.continuous_ofReal.comp
    ((continuous_const.add (continuous_subtype_val.div_const 2)).add continuous_const)

/-- Injectivity and pairwise disjointness of the spectral arcs `eigArc n j`. -/
theorem eigArc_eq_iff (n : ℕ) {j₁ j₂ : Fin n} {t₁ t₂ : unitInterval} :
    eigArc n j₁ t₁ = eigArc n j₂ t₂ ↔ j₁ = j₂ ∧ t₁ = t₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [eigArc_def, eigArc_def, Complex.ofReal_inj] at h
  have hj : j₁ = j₂ := by
    rcases lt_trichotomy (j₁ : ℕ) (j₂ : ℕ) with hlt | heq | hgt
    · have : ((j₁ : ℕ) : ℝ) + 1 ≤ (j₂ : ℕ) := by exact_mod_cast hlt
      linarith [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2]
    · exact Fin.ext heq
    · have : ((j₂ : ℕ) : ℝ) + 1 ≤ (j₁ : ℕ) := by exact_mod_cast hgt
      linarith [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2]
  subst hj; exact ⟨rfl, Subtype.ext (by linarith [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2])⟩

/-- Every value `eigArc n j t` is strictly positive, hence nonzero. -/
theorem eigArc_ne_zero (n : ℕ) (j : Fin n) (t : unitInterval) : eigArc n j t ≠ 0 := by
  rw [eigArc_def, ne_eq, Complex.ofReal_eq_zero]
  have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _; have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1; linarith

private noncomputable def arcPoly (n : ℕ) (t : unitInterval) : ℂ[X] :=
  ∏ k : Fin n, (X - C (eigArc n k t))

private lemma arcPoly_monic (n : ℕ) (t : unitInterval) : (arcPoly n t).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

private lemma arcPoly_natDegree (n : ℕ) (t : unitInterval) : (arcPoly n t).natDegree = n := by
  rw [arcPoly, natDegree_prod_of_monic Finset.univ (fun k : Fin n ↦ X - C (eigArc n k t))
    fun _ _ ↦ monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]

private lemma arcPoly_degree (n : ℕ) (t : unitInterval) : (arcPoly n t).degree = n := by
  rw [degree_eq_natDegree (arcPoly_monic n t).ne_zero, arcPoly_natDegree]

private lemma arcPoly_separable (n : ℕ) (t : unitInterval) : (arcPoly n t).Separable :=
  separable_prod_X_sub_C_iff.mpr fun _ _ h ↦ ((eigArc_eq_iff n).mp h).1

private lemma arcPoly_isRoot_iff (n : ℕ) (t : unitInterval) (z : ℂ) :
    (arcPoly n t).IsRoot z ↔ ∃ k : Fin n, eigArc n k t = z := by
  simp only [arcPoly, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    eval_sub, eval_X, eval_C, sub_eq_zero]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private lemma arcPoly_coeff_zero_ne_zero (n : ℕ) (t : unitInterval) :
    (arcPoly n t).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero, arcPoly, eval_prod, Finset.prod_ne_zero_iff]
  intro k _; rw [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]; exact eigArc_ne_zero n k t

private lemma continuous_coeff_arcPoly {P : Type*} [TopologicalSpace P] (e : unitInterval ≃ₜ P)
    (n k : ℕ) : Continuous fun θ ↦ (arcPoly n (e.symm θ)).coeff k :=
  continuous_coeff_prod_X_sub_C Finset.univ
    (fun j _ ↦ (continuous_eigArc n j).comp e.symm.continuous) k

/-- **Single-input state-feedback uniform ensemble reachability (vector form on `unitInterval`
homeomorphs)**: if `(A, b)` is pointwise controllable over `P ≃ₜ unitInterval`, there exists
continuous `f : C(P, Fin n → ℂ)` such that `(A + b fᵀ, replicateCol (Fin 1) b)` satisfies all four
uniform ensemble reachability properties. -/
theorem ackermann_ensemble_vec_of_homeomorph_unitInterval
    {P : Type*} [TopologicalSpace P] (e : unitInterval ≃ₜ P) {n : ℕ}
    (A : C(P, Matrix (Fin n) (Fin n) ℂ)) (b : C(P, Fin n → ℂ))
    (hctrl : ∀ θ, IsControllable (A θ) (replicateCol (Fin 1) (b θ))) :
    ∃ f : C(P, Fin n → ℂ),
      IsPolynomialEnsembleReachable (fun θ ↦ A θ + vecMulVec (b θ) (f θ))
        (fun θ ↦ replicateCol (Fin 1) (b θ)) ∧
      IsDiscreteUniformEnsembleReachable (fun θ ↦ A θ + vecMulVec (b θ) (f θ))
        (fun θ ↦ replicateCol (Fin 1) (b θ)) ∧
      IsContinuousUniformEnsembleReachable (fun θ ↦ A θ + vecMulVec (b θ) (f θ))
        (fun θ ↦ replicateCol (Fin 1) (b θ)) ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T
        (fun θ ↦ A θ + vecMulVec (b θ) (f θ)) (fun θ ↦ replicateCol (Fin 1) (b θ)) := by
  let p : P → ℂ[X] := fun θ ↦ arcPoly n (e.symm θ)
  have hf_cont : Continuous fun θ ↦ -ackermannFeedback (A θ) (b θ) (p θ) :=
    (continuous_ackermannFeedback A.continuous b.continuous
      (fun θ ↦ (arcPoly_natDegree n (e.symm θ)).le)
      (fun k _ ↦ continuous_coeff_arcPoly e n k) hctrl).neg
  let f : C(P, Fin n → ℂ) := ⟨fun θ ↦ -ackermannFeedback (A θ) (b θ) (p θ), hf_cont⟩
  let Acl : P → Matrix (Fin n) (Fin n) ℂ := fun θ ↦ A θ + vecMulVec (b θ) (f θ)
  let B : P → Matrix (Fin n) (Fin 1) ℂ := fun θ ↦ replicateCol (Fin 1) (b θ)
  have hAcl_cont : Continuous Acl := A.continuous.add (continuous_matrix fun i j ↦
    ((continuous_apply i).comp b.continuous).mul ((continuous_apply j).comp f.continuous))
  have hB_cont : Continuous B := continuous_matrix fun i _ ↦ (continuous_apply i).comp b.continuous
  have hAcl_ctrl : ∀ θ, IsControllable (Acl θ) (B θ) := fun θ ↦
    (isControllable_add_vecMulVec_iff (A θ) (b θ) (f θ)).mpr (hctrl θ)
  have hAcl_char : ∀ θ, (Acl θ).charpoly = p θ := fun θ ↦
    charpoly_add_vecMulVec_neg_ackermannFeedback_of_isControllable (hctrl θ)
      (arcPoly_monic n (e.symm θ)) (arcPoly_natDegree n (e.symm θ))
  have hAcl_disj : ∀ θ₁ θ₂, θ₁ ≠ θ₂ → Disjoint (spectrum ℂ (Acl θ₁)) (spectrum ℂ (Acl θ₂)) := by
    intro θ₁ θ₂ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
    rw [mem_spectrum_iff_isRoot_charpoly, hAcl_char θ₁, arcPoly_isRoot_iff] at hz₁
    rw [mem_spectrum_iff_isRoot_charpoly, hAcl_char θ₂, arcPoly_isRoot_iff] at hz₂
    rcases hz₁ with ⟨k₁, hk₁⟩; rcases hz₂ with ⟨k₂, hk₂⟩
    exact hne (e.symm.injective ((eigArc_eq_iff n).mp (hk₁.trans hk₂.symm)).2)
  have hAcl_herm : ∀ θ₁ θ₂, hermiteIndices (Acl θ₁) (B θ₁) = hermiteIndices (Acl θ₂) (B θ₂) :=
    fun θ₁ θ₂ ↦ by rw [hermiteIndices_fin_one, hermiteIndices_fin_one,
      (controllabilityRank_eq_card_iff_isControllable (Acl θ₁) (B θ₁)).mpr (hAcl_ctrl θ₁),
      (controllabilityRank_eq_card_iff_isControllable (Acl θ₂) (B θ₂)).mpr (hAcl_ctrl θ₂)]
  exact ⟨f, dirrSchonlein_of_homeomorph_unitInterval e hAcl_cont hB_cont hAcl_ctrl hAcl_disj
    (fun θ ↦ by rw [hAcl_char θ]; exact arcPoly_separable n (e.symm θ)) hAcl_herm⟩

/-- **Single-input state-feedback uniform ensemble reachability (matrix form on `unitInterval`
homeomorphs)**: given `e : unitInterval ≃ₜ P` and a pointwise controllable pair `(A, b)`, there
exists `f : C(P, Matrix (Fin 1) (Fin n) ℂ)` such that
`(A + replicateCol (Fin 1) b * f, replicateCol (Fin 1) b)` satisfies all four uniform ensemble
reachability properties. -/
theorem ackermann_ensemble_of_homeomorph_unitInterval
    {P : Type*} [TopologicalSpace P] (e : unitInterval ≃ₜ P) {n : ℕ}
    (A : C(P, Matrix (Fin n) (Fin n) ℂ)) (b : C(P, Fin n → ℂ))
    (hctrl : ∀ θ, IsControllable (A θ) (replicateCol (Fin 1) (b θ))) :
    ∃ f : C(P, Matrix (Fin 1) (Fin n) ℂ),
      IsPolynomialEnsembleReachable (fun θ ↦ A θ + replicateCol (Fin 1) (b θ) * f θ)
        (fun θ ↦ replicateCol (Fin 1) (b θ)) ∧
      IsDiscreteUniformEnsembleReachable (fun θ ↦ A θ + replicateCol (Fin 1) (b θ) * f θ)
        (fun θ ↦ replicateCol (Fin 1) (b θ)) ∧
      IsContinuousUniformEnsembleReachable (fun θ ↦ A θ + replicateCol (Fin 1) (b θ) * f θ)
        (fun θ ↦ replicateCol (Fin 1) (b θ)) ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T
        (fun θ ↦ A θ + replicateCol (Fin 1) (b θ) * f θ) (fun θ ↦ replicateCol (Fin 1) (b θ)) := by
  obtain ⟨fVec, hfVec⟩ := ackermann_ensemble_vec_of_homeomorph_unitInterval e A b hctrl
  let f : C(P, Matrix (Fin 1) (Fin n) ℂ) := ⟨fun θ ↦ replicateRow (Fin 1) (fVec θ),
    continuous_matrix fun _ j ↦ (continuous_apply j).comp fVec.continuous⟩
  have hmul (θ : P) : replicateCol (Fin 1) (b θ) * f θ = vecMulVec (b θ) (fVec θ) := by
    ext i j; simp [f, Matrix.mul_apply, vecMulVec_apply]
  refine ⟨f, ?_⟩; simpa only [hmul] using hfVec

/-- **Single-input state-feedback uniform ensemble reachability (vector form)** on a planar Jordan
arc `K ⊆ ℂ`. -/
theorem ackermann_ensemble_vec_of_isJordanArc
    {K : Set ℂ} (hK : Complex.IsJordanArc K) {n : ℕ}
    (A : C(K, Matrix (Fin n) (Fin n) ℂ)) (b : C(K, Fin n → ℂ))
    (hctrl : ∀ θ, IsControllable (A θ) (replicateCol (Fin 1) (b θ))) :
    ∃ f : C(K, Fin n → ℂ),
      IsPolynomialEnsembleReachable (fun θ ↦ A θ + vecMulVec (b θ) (f θ))
        (fun θ ↦ replicateCol (Fin 1) (b θ)) ∧
      IsDiscreteUniformEnsembleReachable (fun θ ↦ A θ + vecMulVec (b θ) (f θ))
        (fun θ ↦ replicateCol (Fin 1) (b θ)) ∧
      IsContinuousUniformEnsembleReachable (fun θ ↦ A θ + vecMulVec (b θ) (f θ))
        (fun θ ↦ replicateCol (Fin 1) (b θ)) ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T
        (fun θ ↦ A θ + vecMulVec (b θ) (f θ)) (fun θ ↦ replicateCol (Fin 1) (b θ)) := by
  obtain ⟨e⟩ := hK.exists_homeomorph_unitInterval
  exact ackermann_ensemble_vec_of_homeomorph_unitInterval e A b hctrl

/-- **Single-input state-feedback uniform ensemble reachability** on a planar Jordan arc `K ⊆ ℂ`:
for every pointwise controllable `(A, b) ∈ C_{n,n}(K) × C_n(K)`, there exists `f ∈ C_{1,n}(K)` such
that `(A + b f, b)` satisfies all four uniform ensemble reachability properties. -/
theorem ackermann_ensemble_of_isJordanArc
    {K : Set ℂ} (hK : Complex.IsJordanArc K) {n : ℕ}
    (A : C(K, Matrix (Fin n) (Fin n) ℂ)) (b : C(K, Fin n → ℂ))
    (hctrl : ∀ θ, IsControllable (A θ) (replicateCol (Fin 1) (b θ))) :
    ∃ f : C(K, Matrix (Fin 1) (Fin n) ℂ),
      IsPolynomialEnsembleReachable (fun θ ↦ A θ + replicateCol (Fin 1) (b θ) * f θ)
        (fun θ ↦ replicateCol (Fin 1) (b θ)) ∧
      IsDiscreteUniformEnsembleReachable (fun θ ↦ A θ + replicateCol (Fin 1) (b θ) * f θ)
        (fun θ ↦ replicateCol (Fin 1) (b θ)) ∧
      IsContinuousUniformEnsembleReachable (fun θ ↦ A θ + replicateCol (Fin 1) (b θ) * f θ)
        (fun θ ↦ replicateCol (Fin 1) (b θ)) ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T
        (fun θ ↦ A θ + replicateCol (Fin 1) (b θ) * f θ) (fun θ ↦ replicateCol (Fin 1) (b θ)) := by
  obtain ⟨e⟩ := hK.exists_homeomorph_unitInterval
  exact ackermann_ensemble_of_homeomorph_unitInterval e A b hctrl

/-- **Unit-spacing eigenvalue-arc overlap counterexample**: the unit-spaced arcs
`λ_l(t) = (l + 2 : ℂ) - t` (`l : Fin 2`, i.e., `2 - t` and `3 - t`) overlap at `t = 0` vs `t = 1`
(`2 - 0 = 3 - 1 = 2`), so the corresponding companion-matrix spectra are not pairwise disjoint. -/
theorem thm2_proof_eigenvalue_overlap_counterexample :
    let lam : Fin 2 → unitInterval → ℂ := fun l t ↦ (((l : ℕ) + 2 : ℕ) : ℂ) - (t : ℂ)
    let A : unitInterval → Matrix (Fin 2) (Fin 2) ℂ :=
      fun t ↦ PaperLib.Matrix.companion 2 (∏ l : Fin 2, (X - C (lam l t)))
    lam 0 0 = (2 : ℂ) ∧ lam 1 1 = (2 : ℂ) ∧
      (0 : unitInterval) ≠ 1 ∧ ¬ Disjoint (spectrum ℂ (A 0)) (spectrum ℂ (A 1)) := by
  intro lam A
  have h0 : lam 0 0 = (2 : ℂ) := by simp [lam]
  have h1 : lam 1 1 = (2 : ℂ) := by norm_num [lam]
  have hdeg : ∀ a b : ℂ, ((X - C a) * (X - C b)).degree = 2 := fun a b ↦ by
    rw [degree_mul, degree_X_sub_C, degree_X_sub_C]; rfl
  have hcp0 : (A 0).charpoly = (X - C 2) * (X - C 3) := by
    dsimp [A]; rw [Fin.prod_univ_two, h0]; norm_num [lam]
    exact charpoly_companion ((monic_X_sub_C _).mul (monic_X_sub_C _)) (hdeg 2 3)
  have hcp1 : (A 1).charpoly = (X - C 1) * (X - C 2) := by
    dsimp [A]; rw [Fin.prod_univ_two, h1]; norm_num [lam]
    exact charpoly_companion ((monic_X_sub_C _).mul (monic_X_sub_C _)) (hdeg 1 2)
  refine ⟨h0, h1, zero_ne_one, ?_⟩; rw [Set.not_disjoint_iff]
  exact ⟨(2 : ℂ), by rw [mem_spectrum_iff_isRoot_charpoly, hcp0, IsRoot.def]; simp,
    by rw [mem_spectrum_iff_isRoot_charpoly, hcp1, IsRoot.def]; simp⟩

end TheoremTwo

/-! ### 2. Multi-input uniform ensemble reachability (``) -/

section TheoremThree

private lemma companion_pow_mulVec_single {R : Type*} [Ring R] (d : ℕ) (p : R[X])
    (s r : ℕ) (hsr : s + r < d + 1) :
    (companion (d + 1) p ^ r) *ᵥ Pi.single ⟨s, by omega⟩ (1 : R) = Pi.single ⟨s + r, hsr⟩ 1 := by
  induction r with
  | zero => rw [pow_zero, one_mulVec]; congr 1
  | succ r ih =>
    have hcast : (⟨s + r, by omega⟩ : Fin (d + 1)) = (⟨s + r, by omega⟩ : Fin d).castSucc := rfl
    rw [pow_succ', ← mulVec_mulVec, ih (by omega), hcast, companion_mulVec_single_castSucc]; rfl

private lemma aeval_mulVec_mem_reachableSubmodule {K : Type*} [Field K] {n m : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) {y : Fin n → K}
    (hy : y ∈ reachableSubmodule M B) (q : K[X]) :
    Polynomial.aeval M q *ᵥ y ∈ reachableSubmodule M B := by
  have hpow : ∀ k : ℕ, M ^ k *ᵥ y ∈ reachableSubmodule M B := fun k ↦ by
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]; exact map_mulVecLin_reachableSubmodule_le M B ⟨_, ih, rfl⟩
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self q.natDegree), sum_mulVec]
  exact Submodule.sum_mem _ fun k _ ↦ by rw [smul_mulVec]; exact Submodule.smul_mem _ _ (hpow k)

private lemma isControllable_companion_single {K : Type*} [Field K] {d : ℕ} {p : K[X]}
    (hp : p.Monic) (hdeg : p.degree = ((d + 1 : ℕ) : WithBot ℕ)) (hp0 : p.coeff 0 ≠ 0)
    (s : Fin (d + 1)) :
    IsControllable (companion (d + 1) p) (replicateCol (Fin 1) (Pi.single s (1 : K))) := by
  let M := companion (d + 1) p; let B := replicateCol (Fin 1) (Pi.single s (1 : K))
  let u : Kˣ := Units.mk0 (p.coeff 0) hp0
  have hchar : Polynomial.aeval M p = 0 :=
    (charpoly_companion hp hdeg) ▸ Matrix.aeval_self_charpoly M
  have hdiv : M * (-(p.coeff 0)⁻¹ • Polynomial.aeval M p.divX) = 1 := by
    have hxp := congrArg (Polynomial.aeval M) (Polynomial.X_mul_divX_add p)
    rw [map_add, map_mul, aeval_X, aeval_C, hchar, Algebra.algebraMap_eq_smul_one] at hxp
    rw [Matrix.mul_smul, eq_neg_of_add_eq_zero_left hxp, smul_neg, ← neg_smul, smul_smul,
      neg_neg, inv_mul_cancel₀ hp0, one_smul]
  have hinv_eq : companionInv d p u = -(p.coeff 0)⁻¹ • Polynomial.aeval M p.divX := by
    rw [← Matrix.mul_one (companionInv d p u), ← hdiv, ← Matrix.mul_assoc,
      companionInv_mul_companion (u := u) rfl, Matrix.one_mul]
  have hinv_mem : ∀ y ∈ reachableSubmodule M B,
      companionInv d p u *ᵥ y ∈ reachableSubmodule M B := fun y hy ↦ by
    rw [hinv_eq, smul_mulVec]
    exact Submodule.smul_mem _ _ (aeval_mulVec_mem_reachableSubmodule M B hy p.divX)
  have hs_mem : Pi.single s (1 : K) ∈ reachableSubmodule M B :=
    (show B *ᵥ Pi.single 0 (1 : K) = Pi.single s 1 by ext i; simp [B, Matrix.mulVec, dotProduct]) ▸
      mulVec_mem_reachableSubmodule M B (Pi.single 0 1)
  have hdown : ∀ k ≤ (s : ℕ),
      Pi.single ⟨(s : ℕ) - k, by omega⟩ (1 : K) ∈ reachableSubmodule M B := fun k ↦ by
    induction k with
    | zero => intro _; simpa using hs_mem
    | succ k ih =>
      intro hk; let j : Fin d := ⟨(s : ℕ) - (k + 1), by omega⟩
      have hj : j.succ = ⟨(s : ℕ) - k, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [← show j.castSucc = ⟨(s : ℕ) - (k + 1), by omega⟩ from rfl,
        ← companionInv_mulVec_single_succ d p u j, hj]
      exact hinv_mem _ (ih (by omega))
  rw [isControllable_iff, eq_top_iff]; intro x _
  rw [show x = ∑ i : Fin (d + 1), x i • Pi.single i (1 : K) by ext j; simp [Pi.single_apply]]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [← companion_pow_mulVec_single_zero d p i.isLt]
  have hmem := aeval_mulVec_mem_reachableSubmodule M B (by simpa using hdown (s : ℕ) le_rfl)
    (X ^ (i : ℕ))
  rwa [map_pow, aeval_X] at hmem

private lemma hermiteIndices_eq_single_of_isControllable_col {K : Type*} [Field K] {d m : ℕ}
    (M : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (B : Matrix (Fin (d + 1)) (Fin m) K)
    (j₀ : Fin m) (hzero : ∀ j < j₀, B.col j = 0)
    (hctrl : IsControllable M (replicateCol (Fin 1) (B.col j₀))) :
    hermiteIndices M B = Pi.single j₀ (d + 1) := by
  have hBne : B.col j₀ ≠ 0 := fun h0 ↦ by
    have hbot : reachableSubmodule M (replicateCol (Fin 1) (B.col j₀)) = ⊥ := by
      rw [reachableSubmodule_def]; refine iSup_eq_bot.mpr fun k ↦ eq_bot_iff.mpr ?_
      rintro _ ⟨v, rfl⟩; have hcol : replicateCol (Fin 1) (B.col j₀) = 0 := by ext i _; simp [h0]
      simp [hcol]
    have htop := isControllable_iff.mp hctrl; rw [hbot] at htop
    simpa using congrFun ((Submodule.eq_bot_iff _).mp htop.symm (Pi.single 0 1) trivial) 0
  have hlt : ∀ j < j₀, hermiteIndices M B j = 0 := fun j hj ↦ by
    by_contra hpos
    exact ((isHermitePivot_iff_val_lt M B j 0).mpr (Nat.pos_of_ne_zero hpos)) (by simp [hzero j hj])
  have hj₀ : hermiteIndices M B j₀ = d + 1 := by
    by_contra hne
    have hle : hermiteIndices M B j₀ < d + 1 := lt_of_le_of_ne (hermiteIndices_le M B j₀) hne
    let h₀ := hermiteIndices M B j₀
    let S₀ : Submodule K (Fin (d + 1) → K) :=
      Submodule.span K (Set.range fun k : Fin h₀ ↦ M ^ (k : ℕ) *ᵥ B.col j₀)
    have hBmem : B.col j₀ ∈ S₀ := by
      rcases Nat.eq_zero_or_pos h₀ with hz | hp
      · exfalso
        have hnp : ¬ IsHermitePivot M B j₀ 0 := by
          rw [isHermitePivot_iff_val_lt]; change ¬ (0 < h₀); omega
        rw [isHermitePivot_def, Submodule.isGreedyPivot_def, not_not] at hnp
        dsimp only [ofLex_toLex, Fin.val_zero] at hnp; rw [pow_zero, one_mulVec] at hnp
        have hspan0 : ∀ w ∈ Submodule.span K ((fun p : Lex (Fin m × Fin (d + 1)) ↦
            M ^ ((ofLex p).2 : ℕ) *ᵥ B.col (ofLex p).1) '' {q | q < toLex (j₀, 0)}),
            w = 0 := fun w hw ↦ Submodule.span_induction (by
              rintro _ ⟨q, hq, rfl⟩; rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff] at hq
              rcases hq with hlt_j | ⟨_, hlt_k⟩
              · simp [hzero _ hlt_j]
              · exact absurd hlt_k (Fin.not_lt_zero _)) rfl
              (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun c _ _ ha ↦ by simp [ha]) hw
        exact hBne (hspan0 _ hnp)
      · exact Submodule.subset_span ⟨⟨0, hp⟩, by simp⟩
    have hMmem : ∀ r : ℕ, M ^ r *ᵥ B.col j₀ ∈ S₀ := fun r ↦ by
      induction r with
      | zero => simpa using hBmem
      | succ r ih =>
        rw [pow_succ', ← mulVec_mulVec]
        have hmap := Submodule.mem_map_of_mem (f := M.mulVecLin) ih
        rw [Submodule.map_span] at hmap; refine Submodule.span_le.mpr ?_ hmap
        rintro _ ⟨_, ⟨⟨k, hk⟩, rfl⟩, rfl⟩; rw [mulVecLin_apply, mulVec_mulVec, ← pow_succ']
        by_cases hk1 : k + 1 < h₀
        · exact Submodule.subset_span ⟨⟨k + 1, hk1⟩, rfl⟩
        · rw [show k + 1 = h₀ by omega]
          have hnp : ¬ IsHermitePivot M B j₀ ⟨h₀, hle⟩ := by
            rw [isHermitePivot_iff_val_lt]; exact lt_irrefl h₀
          rw [isHermitePivot_def, Submodule.isGreedyPivot_def, not_not] at hnp
          dsimp only [ofLex_toLex, Fin.val_mk] at hnp
          exact Submodule.span_le.mpr (by
            rintro _ ⟨q, hq, rfl⟩; rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff] at hq
            dsimp only [ofLex_toLex] at hq
            rcases hq with hlt_j | ⟨heq_j, hlt_k⟩
            · simp [hzero _ hlt_j]
            · exact Submodule.subset_span ⟨⟨((ofLex q).2 : ℕ), hlt_k⟩, by dsimp only; rw [heq_j]⟩)
            hnp
    have hreach : reachableSubmodule M (replicateCol (Fin 1) (B.col j₀)) ≤ S₀ := by
      rw [reachableSubmodule_def]; refine iSup_le fun r ↦ ?_; rintro _ ⟨v, rfl⟩
      change (M ^ r * replicateCol (Fin 1) (B.col j₀)) *ᵥ v ∈ S₀
      have hvec : (M ^ r * replicateCol (Fin 1) (B.col j₀)) *ᵥ v =
          v 0 • (M ^ r *ᵥ B.col j₀) := by
        ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      rw [hvec]; exact Submodule.smul_mem _ _ (hMmem r)
    rw [isControllable_iff.mp hctrl] at hreach
    have hfin := Submodule.finrank_mono hreach; rw [finrank_top, Module.finrank_fin_fun] at hfin
    have hle_rank : Module.finrank K S₀ ≤ h₀ :=
      (finrank_range_le_card _).trans_eq (Fintype.card_fin h₀)
    omega
  have hsum_le : ∑ j : Fin m, hermiteIndices M B j ≤ d + 1 := by
    rw [sum_hermiteIndices_eq_controllabilityRank]; simpa using controllabilityRank_le M B
  ext j; by_cases hj : j = j₀
  · subst hj; simp [hj₀]
  · simp only [Pi.single_apply, hj, ↓reduceIte]
    have hsum2 := Finset.sum_le_sum_of_subset (f := hermiteIndices M B)
      (Finset.subset_univ ({j, j₀} : Finset (Fin m)))
    rw [Finset.sum_pair hj] at hsum2; omega

private lemma start_lt_and_disjoint {m n : ℕ} (κ : Fin m → ℕ) (hsum : ∑ j, κ j = n)
    (jLast : Fin m) (hmax : ∀ j, κ j ≤ κ jLast) :
    let start : Fin m → ℕ := fun j ↦
      if j = jLast then n - κ jLast
      else ∑ i ∈ Finset.univ.filter (fun i ↦ i < j ∧ i ≠ jLast), κ i
    (∀ j, ∀ r < κ j, start j + r < n) ∧ (∀ j ≠ jLast, start j + κ j ≤ n - κ jLast) ∧
    (∀ j₁ j₂ r₁ r₂, 0 < κ j₁ → 0 < κ j₂ → r₁ < κ j₁ → r₂ ≤ r₁ →
      (r₂ < r₁ ∨ j₂ < j₁) → start j₂ + r₂ ≠ start j₁ + r₁) := by
  intro start
  have hlast_le : κ jLast ≤ n :=
    hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ jLast)
  have hother : ∀ j ≠ jLast, start j + κ j ≤ n - κ jLast := by
    intro j hj
    have hsub : insert j (Finset.univ.filter (fun i ↦ i < j ∧ i ≠ jLast)) ⊆
        Finset.univ.filter (fun i ↦ i ≠ jLast) := by
      intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi').2.2⟩
    have hle := Finset.sum_le_sum_of_subset (f := κ) hsub
    rw [Finset.sum_insert (by simp), add_comm] at hle
    have hsplit : ∑ i ∈ Finset.univ.filter (fun i ↦ i ≠ jLast), κ i + κ jLast = n := by
      rw [← hsum, ← Finset.sum_erase_add _ _ (Finset.mem_univ jLast)]
      congr 1; apply Finset.sum_congr (by ext i; simp [eq_comm]) (fun _ _ ↦ rfl)
    have hst : start j = ∑ i ∈ Finset.univ.filter (fun i ↦ i < j ∧ i ≠ jLast), κ i :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hj
    rw [← hst] at hle; omega
  have horder : ∀ {j₁ j₂ : Fin m}, j₁ ≠ jLast → j₂ ≠ jLast → j₁ < j₂ →
      start j₁ + κ j₁ ≤ start j₂ := by
    intro j₁ j₂ hj₁ hj₂ hlt
    have hsub : insert j₁ (Finset.univ.filter (fun i ↦ i < j₁ ∧ i ≠ jLast)) ⊆
        Finset.univ.filter (fun i ↦ i < j₂ ∧ i ≠ jLast) := by
      intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hj₁⟩
      · have hm := (Finset.mem_filter.mp hi').2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hm.1 hlt, hm.2⟩
    have hle := Finset.sum_le_sum_of_subset (f := κ) hsub
    rw [Finset.sum_insert (by simp), add_comm] at hle
    change start j₁ + κ j₁ ≤ start j₂; simpa [start, hj₁, hj₂] using hle
  refine ⟨fun j r hr ↦ ?_, hother, fun j₁ j₂ r₁ r₂ hj₁ hj₂ hr₁ hr₂₁ hlex ↦ ?_⟩
  · by_cases hj : j = jLast
    · subst hj; dsimp [start]; simp only [↓reduceIte]; omega
    · have := hother j hj; have := hmax j; omega
  · by_cases h1 : j₁ = jLast <;> by_cases h2 : j₂ = jLast
    · subst j₁ j₂; exact hlex.elim (fun hr ↦ by omega) (fun hj ↦ absurd hj (lt_irrefl _))
    · subst j₁; have := hother j₂ h2; simp only [start, ↓reduceIte] at *; omega
    · subst j₂; have := hother j₁ h1; simp only [start, ↓reduceIte] at *; omega
    · rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
      · have := horder h1 h2 hj; omega
      · exact hlex.elim (fun hr ↦ by omega) (fun hj ↦ absurd hj (lt_irrefl _))
      · have := horder h2 h1 hj; omega

private lemma multi_uer_of_pos_homeomorph_unitInterval
    {P : Type*} [TopologicalSpace P] (e : unitInterval ≃ₜ P) {d m : ℕ}
    (A : C(P, Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ))
    (B : C(P, Matrix (Fin (d + 1)) (Fin m) ℂ))
    (hctrl : ∀ θ, IsControllable (A θ) (B θ))
    (hconst : ∀ θ₁ θ₂, kroneckerIndices (A θ₁) (B θ₁) = kroneckerIndices (A θ₂) (B θ₂)) :
    ∃ g : RestrictedFeedback P (d + 1) m ℂ,
      IsPolynomialEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ) (fun θ ↦ (g • (A, B)).2 θ) ∧
      IsDiscreteUniformEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ)
        (fun θ ↦ (g • (A, B)).2 θ) ∧
      IsContinuousUniformEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ)
        (fun θ ↦ (g • (A, B)).2 θ) ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T
        (fun θ ↦ (g • (A, B)).1 θ) (fun θ ↦ (g • (A, B)).2 θ) := by
  let θ₀ : P := e 0
  let κ : Fin m → ℕ := kroneckerIndices (A θ₀) (B θ₀)
  have hsum : ∑ j : Fin m, κ j = d + 1 :=
    (sum_kroneckerIndices_eq_iff_isControllable (A θ₀) (B θ₀)).mpr (hctrl θ₀)
  have hm : Nonempty (Fin m) := by
    by_contra hm0; let _ : IsEmpty (Fin m) := not_nonempty_iff.mp hm0; simp at hsum
  obtain ⟨jLast, _, hjLast⟩ := Finset.exists_max_image Finset.univ κ Finset.univ_nonempty
  have hjLast_pos : 0 < κ jLast := by
    by_contra h0
    have hκ0 : ∀ j, κ j = 0 := fun j ↦
      Nat.eq_zero_of_le_zero (by have := hjLast j (Finset.mem_univ j); omega)
    simp [hκ0] at hsum
  let start : Fin m → ℕ := fun j ↦
    if j = jLast then d + 1 - κ jLast
    else ∑ i ∈ Finset.univ.filter (fun i ↦ i < j ∧ i ≠ jLast), κ i
  obtain ⟨hlt_n, hother, hdisj_idx⟩ :=
    start_lt_and_disjoint κ hsum jLast (fun j ↦ hjLast j (Finset.mem_univ j))
  let A0 : C(P, Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) :=
    ⟨fun θ ↦ PaperLib.Matrix.companion (d + 1) (arcPoly (d + 1) (e.symm θ)),
      continuous_matrix fun i j ↦ by
        dsimp [PaperLib.Matrix.companion_def]; split_ifs
        · exact continuous_const
        · exact continuous_const
        · exact Continuous.neg (continuous_coeff_arcPoly e (d + 1) i.1)⟩
  let B0mat : Matrix (Fin (d + 1)) (Fin m) ℂ :=
    Matrix.of fun i j ↦ if 0 < κ j ∧ (i : ℕ) = start j then 1 else 0
  let B0 : C(P, Matrix (Fin (d + 1)) (Fin m) ℂ) := ContinuousMap.const P B0mat
  have hB0_pos : ∀ (j : Fin m) (hj : 0 < κ j),
      B0mat.col j = Pi.single ⟨start j, hlt_n j 0 hj⟩ (1 : ℂ) := fun j hj ↦ by
    ext i; simp [B0mat, hj, Pi.single_apply, Fin.ext_iff]
  have hB0_zero : ∀ (j : Fin m), κ j = 0 → B0mat.col j = 0 := fun j hj ↦ by
    ext i; simp [B0mat, hj]
  have hA0_kron : ∀ θ, kroneckerIndices (A0 θ) (B0 θ) = κ := fun θ ↦ by
    have hge : ∀ j, κ j ≤ kroneckerIndices (A0 θ) B0mat j := fun j ↦ by
      by_cases hj : 0 < κ j
      · by_contra hlt
        have hlt' : kroneckerIndices (A0 θ) B0mat j < κ j := not_le.mp hlt
        let k : Fin (d + 1) := ⟨kroneckerIndices (A0 θ) B0mat j, lt_of_lt_of_le hlt'
          (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))⟩
        apply (isKroneckerPivot_iff_val_lt (A0 θ) B0mat k j).not.mpr (lt_irrefl _)
        rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def]
        dsimp only [ofLex_toLex]; have hklt : (k : ℕ) < κ j := hlt'
        rw [show (A0 θ) ^ (k : ℕ) *ᵥ B0mat.col j = Pi.single ⟨start j + k, hlt_n j k hklt⟩ 1 by
          rw [hB0_pos j hj]; exact companion_pow_mulVec_single d _ (start j) k (hlt_n j k hklt)]
        intro hmem
        have hcoord : ∀ w ∈ Submodule.span ℂ ((fun p : Lex (Fin (d + 1) × Fin m) ↦
            (A0 θ) ^ ((ofLex p).1 : ℕ) *ᵥ B0mat.col (ofLex p).2) '' {q | q < toLex (k, j)}),
            (w : Fin (d + 1) → ℂ) ⟨start j + k, hlt_n j k hklt⟩ = 0 := fun w hw ↦
          Submodule.span_induction (by
            rintro _ ⟨q, hq, rfl⟩; rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff] at hq
            dsimp only [ofLex_toLex] at hq ⊢
            let r' := ((ofLex q).1 : ℕ); let j' := (ofLex q).2
            by_cases hj' : 0 < κ j'
            · have hr'le : r' ≤ (k : ℕ) :=
                hq.elim le_of_lt fun ⟨h, _⟩ ↦ le_of_eq (congrArg Fin.val h)
              have hbound : start j' + r' < d + 1 := by
                have hr'lt : r' < κ jLast :=
                  lt_of_le_of_lt hr'le (lt_of_lt_of_le hklt (hjLast j (Finset.mem_univ j)))
                by_cases hjj : j' = jLast
                · subst hjj; dsimp [start]; simp only [↓reduceIte]; omega
                · have ho : start j' + κ j' ≤ d + 1 - κ jLast := hother j' hjj
                  have hst' : start j' =
                      ∑ i ∈ Finset.univ.filter (fun i ↦ i < j' ∧ i ≠ jLast), κ i :=
                    ite_eq_right_iff.mpr fun h ↦ absurd h hjj
                  rw [hst'] at ho; omega
              rw [show (A0 θ) ^ r' *ᵥ B0mat.col j' = Pi.single ⟨start j' + r', hbound⟩ 1 by
                rw [hB0_pos j' hj']; exact companion_pow_mulVec_single d _ (start j') r' hbound,
                Pi.single_eq_of_ne]
              intro heq; have hval := congrArg Fin.val heq; dsimp only [start] at hval
              exact hdisj_idx j j' (k : ℕ) r' hj hj' hklt hr'le (hq.imp_right And.right) hval.symm
            · rw [hB0_zero j' (Nat.eq_zero_of_not_pos hj'), mulVec_zero, Pi.zero_apply])
            rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun c _ _ ha ↦ by simp [ha]) hw
        have h1 := hcoord (Pi.single ⟨start j + k, hlt_n j k hklt⟩ 1) hmem; simp at h1
      · simp [Nat.eq_zero_of_not_pos hj]
    have hsum_le : ∑ j : Fin m, kroneckerIndices (A0 θ) B0mat j ≤ d + 1 := by
      rw [sum_kroneckerIndices_eq_controllabilityRank]
      simpa using controllabilityRank_le (A0 θ) B0mat
    ext j; by_contra hne
    have hsum_lt := Finset.sum_lt_sum (fun i _ ↦ hge i)
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hge j) (Ne.symm hne)⟩
    change ∑ i : Fin m, κ i < ∑ i : Fin m, kroneckerIndices (A0 θ) B0mat i at hsum_lt; omega
  have hA0_char : ∀ θ, (A0 θ).charpoly = arcPoly (d + 1) (e.symm θ) := fun θ ↦
    charpoly_companion (arcPoly_monic (d + 1) (e.symm θ)) (arcPoly_degree (d + 1) (e.symm θ))
  have hA0_disj : ∀ θ₁ θ₂, θ₁ ≠ θ₂ → Disjoint (spectrum ℂ (A0 θ₁)) (spectrum ℂ (A0 θ₂)) := by
    intro θ₁ θ₂ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
    rw [mem_spectrum_iff_isRoot_charpoly, hA0_char θ₁, arcPoly_isRoot_iff] at hz₁
    rw [mem_spectrum_iff_isRoot_charpoly, hA0_char θ₂, arcPoly_isRoot_iff] at hz₂
    rcases hz₁ with ⟨k₁, hk₁⟩; rcases hz₂ with ⟨k₂, hk₂⟩
    exact hne (e.symm.injective ((eigArc_eq_iff (d + 1)).mp (hk₁.trans hk₂.symm)).2)
  let posCols : Finset (Fin m) := Finset.univ.filter fun j ↦ 0 < κ j
  let j₀ : Fin m := posCols.min' ⟨jLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjLast_pos⟩⟩
  have hj₀_pos : 0 < κ j₀ := (Finset.mem_filter.mp (Finset.min'_mem posCols _)).2
  have hj₀_zero : ∀ j < j₀, B0mat.col j = 0 := fun j hj ↦ hB0_zero j (Nat.eq_zero_of_not_pos
    fun hpos ↦ absurd (Finset.min'_le posCols j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
      (not_le_of_gt hj))
  have hall : ∀ θ, hermiteIndices (A0 θ) (B0 θ) = Pi.single j₀ (d + 1) := fun θ ↦ by
    refine hermiteIndices_eq_single_of_isControllable_col (A0 θ) B0mat j₀ hj₀_zero ?_
    rw [hB0_pos j₀ hj₀_pos]
    exact isControllable_companion_single (arcPoly_monic (d + 1) (e.symm θ))
      (arcPoly_degree (d + 1) (e.symm θ)) (arcPoly_coeff_zero_ne_zero (d + 1) (e.symm θ))
      ⟨start j₀, hlt_n j₀ 0 hj₀_pos⟩
  have huer := dirrSchonlein_of_homeomorph_unitInterval e A0.continuous B0.continuous
    (fun θ ↦ (sum_kroneckerIndices_eq_iff_isControllable (A0 θ) (B0 θ)).mp (hA0_kron θ ▸ hsum))
    hA0_disj (fun θ ↦ by rw [hA0_char θ]; exact arcPoly_separable (d + 1) (e.symm θ))
    (fun θ₁ θ₂ ↦ (hall θ₁).trans (hall θ₂).symm)
  obtain ⟨g, hg⟩ := restrictedFeedbackEquiv_trans
    (restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq A B (fun θ ↦ hconst θ θ₀) hsum)
    (restrictedFeedbackEquiv_symm
      (restrictedFeedbackEquiv_brunovskyBlock_of_kroneckerIndices_eq A0 B0 hA0_kron hsum))
  refine ⟨g, ?_⟩
  have hg1 : (fun θ ↦ (g • (A, B)).1 θ) = A0 := funext fun θ ↦
    congrArg (fun p : C(P, Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) ↦ p θ) (congrArg Prod.fst hg)
  have hg2 : (fun θ ↦ (g • (A, B)).2 θ) = B0 := funext fun θ ↦
    congrArg (fun p : C(P, Matrix (Fin (d + 1)) (Fin m) ℂ) ↦ p θ) (congrArg Prod.snd hg)
  simpa only [hg1, hg2] using huer

/-- **Multi-input restricted-feedback uniform ensemble reachability (on `unitInterval`
homeomorphs)**: if `(A, B)` is pointwise controllable and has constant Kronecker indices over
`P ≃ₜ unitInterval`, then there exists `g : RestrictedFeedback P n m ℂ` such that `g • (A, B)`
satisfies all four uniform ensemble reachability properties. -/
theorem multi_uer_restrictedFeedback_of_homeomorph_unitInterval
    {P : Type*} [TopologicalSpace P] (e : unitInterval ≃ₜ P) {n m : ℕ}
    (A : C(P, Matrix (Fin n) (Fin n) ℂ)) (B : C(P, Matrix (Fin n) (Fin m) ℂ))
    (hctrl : ∀ θ, IsControllable (A θ) (B θ))
    (hconst : ∀ θ₁ θ₂, kroneckerIndices (A θ₁) (B θ₁) = kroneckerIndices (A θ₂) (B θ₂)) :
    ∃ g : RestrictedFeedback P n m ℂ,
      IsPolynomialEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ) (fun θ ↦ (g • (A, B)).2 θ) ∧
      IsDiscreteUniformEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ)
        (fun θ ↦ (g • (A, B)).2 θ) ∧
      IsContinuousUniformEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ)
        (fun θ ↦ (g • (A, B)).2 θ) ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T
        (fun θ ↦ (g • (A, B)).1 θ) (fun θ ↦ (g • (A, B)).2 θ) := by
  cases n with
  | zero =>
    have : CompactSpace P := e.compactSpace
    have hpoly : IsPolynomialEnsembleReachable A B := fun f _ hε ↦
      ⟨0, 0, hε, fun θ ↦ by
        have hsub : polyForcedResponse (A θ) (B θ) 0 - f θ = 0 := Subsingleton.elim _ _
        rw [hsub, norm_zero]⟩
    refine ⟨1, ?_⟩
    simpa only [one_smul] using ⟨hpoly, isDiscreteUniformEnsembleReachable_of_poly hpoly,
      isContinuousUniformEnsembleReachable_of_poly A.continuous B.continuous hpoly,
      fun T hT ↦ isContinuousUniformEnsembleReachableAt_of_poly A.continuous B.continuous hpoly
        T hT⟩
  | succ d => exact multi_uer_of_pos_homeomorph_unitInterval e A B hctrl hconst

/-- **Multi-input restricted-feedback uniform ensemble reachability** on a planar Jordan arc
`K ⊆ ℂ`: if `(A, B) ∈ C_{n,n}(K) × C_{n,m}(K)` is pointwise controllable with constant Kronecker
indices, then there exists `g : RestrictedFeedback K n m ℂ` such that `g • (A, B)` satisfies all
four uniform ensemble reachability properties. -/
theorem multi_uer_restrictedFeedback_of_isJordanArc
    {K : Set ℂ} (hK : Complex.IsJordanArc K) {n m : ℕ}
    (A : C(K, Matrix (Fin n) (Fin n) ℂ)) (B : C(K, Matrix (Fin n) (Fin m) ℂ))
    (hctrl : ∀ θ, IsControllable (A θ) (B θ))
    (hconst : ∀ θ₁ θ₂, kroneckerIndices (A θ₁) (B θ₁) = kroneckerIndices (A θ₂) (B θ₂)) :
    ∃ g : RestrictedFeedback K n m ℂ,
      IsPolynomialEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ) (fun θ ↦ (g • (A, B)).2 θ) ∧
      IsDiscreteUniformEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ)
        (fun θ ↦ (g • (A, B)).2 θ) ∧
      IsContinuousUniformEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ)
        (fun θ ↦ (g • (A, B)).2 θ) ∧
      ∀ T : ℝ, 0 < T → IsContinuousUniformEnsembleReachableAt T
        (fun θ ↦ (g • (A, B)).1 θ) (fun θ ↦ (g • (A, B)).2 θ) := by
  obtain ⟨e⟩ := hK.exists_homeomorph_unitInterval
  exact multi_uer_restrictedFeedback_of_homeomorph_unitInterval e A B hctrl hconst

private lemma lex_lt_one_zero_fst {n m : ℕ} [NeZero n] [NeZero m]
    {q : Lex (Fin n × Fin m)} (hq : q < toLex (1, 0)) : (ofLex q).1 = 0 := by
  rw [Prod.Lex.lt_iff] at hq
  exact hq.elim (fun h ↦ Fin.ext (Nat.lt_one_iff.mp
      (lt_of_lt_of_le (Fin.lt_def.mp h) (Nat.mod_le 1 n))))
    (fun ⟨_, h⟩ ↦ absurd h (Fin.not_lt_zero _))

private lemma isKroneckerPivot_of_single_vec {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) {k : Fin n} {j : Fin m}
    (r : Fin n) (hvec : A ^ (k : ℕ) *ᵥ B.col j = Pi.single r 1)
    (hzero : ∀ q < toLex (k, j), (A ^ ((ofLex q).1 : ℕ) *ᵥ B.col (ofLex q).2) r = 0) :
    IsKroneckerPivot A B k j := by
  rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def]; dsimp only [ofLex_toLex]; rw [hvec]
  intro hmem
  have h1 : ∀ w ∈ Submodule.span K ((fun p : Lex (Fin n × Fin m) ↦
      A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2) '' {q | q < toLex (k, j)}),
      (w : Fin n → K) r = 0 := fun w hw ↦ by
    induction hw using Submodule.span_induction with
    | mem _ h => rcases h with ⟨q, hq, rfl⟩; exact hzero q hq
    | zero => simp
    | add _ _ _ _ ha hb => simp [ha, hb]
    | smul c _ _ hx => simp [hx]
  have h2 := h1 (Pi.single r 1) hmem; simp at h2

/-- **Unmasked zero-Kronecker-index companion-column counterexample (`κ = ![0, 2]`)**: placing
`e_0` in column `0` when `κ 0 = 0` produces Kronecker indices `![2, 0] ≠ ![0, 2]`. -/
theorem thm3_proof_Btilde_kappa_zero_counterexample :
    let p : ℂ[X] := (X - C 1) * (X - C 2)
    let A0 : Matrix (Fin 2) (Fin 2) ℂ := PaperLib.Matrix.companion 2 p
    let B0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0
    kroneckerIndices A0 B0 = ![2, 0] ∧ kroneckerIndices A0 B0 ≠ ![0, 2] := by
  intro p A0 B0
  have hpiv : IsKroneckerPivot A0 B0 1 0 := by
    refine isKroneckerPivot_of_single_vec A0 B0 1 ?_ fun q hq ↦ ?_
    · have hcol : B0.col 0 = Pi.single 0 (1 : ℂ) := by ext i; fin_cases i <;> simp [B0]
      rw [Fin.val_one, hcol]; exact companion_pow_mulVec_single 1 p 0 1 (by decide)
    · rw [lex_lt_one_zero_fst hq, Fin.val_zero, pow_zero, one_mulVec]; simp [B0]
  have hk0 := (isKroneckerPivot_iff_val_lt A0 B0 1 0).mp hpiv
  have hsum_le : kroneckerIndices A0 B0 0 + kroneckerIndices A0 B0 1 ≤ 2 := by
    have h := (sum_kroneckerIndices_eq_controllabilityRank A0 B0).trans_le
      (controllabilityRank_le A0 B0)
    rw [Fin.sum_univ_two, Fintype.card_fin] at h; exact h
  have heq : kroneckerIndices A0 B0 = ![2, 0] := by ext j; fin_cases j <;> simp <;> omega
  exact ⟨heq, fun hne ↦ by have h00 := congrFun (heq.symm.trans hne) 0; norm_num at h00⟩

/-- **Sequential companion-column wrap-around counterexample (`κ = ![3, 1]`)**: even with all
`κ_j > 0`, placing `e_0` in column `0` and `e_3` in column `1` for
`p = (X - 1)(X - 2)(X - 3)(X - 4)` causes column `1` to wrap through the companion matrix's last
row at degree `1`, yielding Kronecker indices `![2, 2] ≠ ![3, 1]`. -/
theorem thm3_proof_Btilde_order_counterexample :
    let p : ℂ[X] := (X - C 1) * (X - C 2) * (X - C 3) * (X - C 4)
    let A0 : Matrix (Fin 4) (Fin 4) ℂ := PaperLib.Matrix.companion 4 p
    let B0 : Matrix (Fin 4) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then (1 : ℂ) else 0
    kroneckerIndices A0 B0 = ![2, 2] ∧ kroneckerIndices A0 B0 ≠ ![3, 1] := by
  intro p A0 B0
  have hp_eq : p = X ^ 4 - 10 * X ^ 3 + 35 * X ^ 2 - 50 * X + 24 := by
    dsimp [p]; simp only [map_ofNat, map_one]; ring
  have hc2 : p.coeff 2 = (35 : ℂ) := by rw [hp_eq]; simp [coeff_X_pow, coeff_X]
  have hb0 : B0.col 0 = Pi.single 0 (1 : ℂ) := by ext i; fin_cases i <;> simp [B0]
  have hb1 : B0.col 1 = Pi.single 3 (1 : ℂ) := by ext i; fin_cases i <;> simp [B0]
  have hpiv10 : IsKroneckerPivot A0 B0 1 0 := by
    refine isKroneckerPivot_of_single_vec A0 B0 1 ?_ fun q hq ↦ ?_
    · rw [Fin.val_one, hb0]; exact companion_pow_mulVec_single 3 p 0 1 (by decide)
    · rw [lex_lt_one_zero_fst hq, Fin.val_zero, pow_zero, one_mulVec]
      generalize (ofLex q).2 = j; fin_cases j <;> simp [B0]
  have hpiv11 : IsKroneckerPivot A0 B0 1 1 := by
    rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def]; dsimp only [ofLex_toLex, Fin.val_one]
    rw [show A0 ^ 1 *ᵥ B0.col 1 = fun i ↦ -p.coeff i.1 by
      rw [pow_one, hb1]; exact companion_mulVec_single_last 3 p]
    intro hmem
    have h2 : ∀ w ∈ Submodule.span ℂ ((fun q : Lex (Fin 4 × Fin 2) ↦
        A0 ^ ((ofLex q).1 : ℕ) *ᵥ B0.col (ofLex q).2) '' {q | q < toLex (1, 1)}),
        (w : Fin 4 → ℂ) 2 = 0 := fun w hw ↦
      Submodule.span_induction (by
        rintro _ ⟨q, hq, rfl⟩; rw [Set.mem_ofPred_eq, Prod.Lex.lt_iff] at hq
        dsimp only [ofLex_toLex]; rcases hq with h | ⟨h1, h2⟩
        · have hq0 : (ofLex q).1 = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp h))
          rw [hq0, Fin.val_zero, pow_zero, one_mulVec]; generalize (ofLex q).2 = j
          fin_cases j <;> simp [B0]
        · have hq2 : (ofLex q).2 = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp h2))
          rw [h1, hq2, hb0]; dsimp only [ofLex_toLex, Fin.val_one]
          change (companion 4 p ^ 1 *ᵥ Pi.single ⟨0, by omega⟩ 1) 2 = 0
          rw [companion_pow_mulVec_single 3 p 0 1 (by decide)]; simp)
        rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun c _ _ ha ↦ by simp [ha]) hw
    have hneg := h2 _ hmem; rw [Fin.val_two, hc2] at hneg; norm_num at hneg
  have hk0 := (isKroneckerPivot_iff_val_lt A0 B0 1 0).mp hpiv10
  have hk1 := (isKroneckerPivot_iff_val_lt A0 B0 1 1).mp hpiv11
  have hsum_le : kroneckerIndices A0 B0 0 + kroneckerIndices A0 B0 1 ≤ 4 := by
    have h := (sum_kroneckerIndices_eq_controllabilityRank A0 B0).trans_le
      (controllabilityRank_le A0 B0)
    rw [Fin.sum_univ_two, Fintype.card_fin] at h; exact h
  have heq : kroneckerIndices A0 B0 = ![2, 2] := by ext j; fin_cases j <;> simp <;> omega
  exact ⟨heq, fun hne ↦ by have h00 := congrFun (heq.symm.trans hne) 0; norm_num at h00⟩

end TheoremThree

end Papers.arxiv_2106_00658
