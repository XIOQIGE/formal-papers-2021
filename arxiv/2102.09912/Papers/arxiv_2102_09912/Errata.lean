/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan O. Bauer, "Correlation Based Principal
   Loading Analysis", arXiv:2102.09912 (v1), https://arxiv.org/abs/2102.09912. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09912.CovarianceScaling
public import Papers.arxiv_2102_09912.PerturbationThreshold

/-!
# Genuine-Carrier Counterexamples to Source Discrepancies in Sections 4 and 7

Provides explicit, strictly positive-definite sample-covariance counterexamples refuting the
erroneous claims in `CorrPLA.tex` (`arXiv:2102.09912v1`) under all
standing assumptions of the paper:

1. **Theorem 4.1 (``, L203–210) sign omission in `2 × 2`**: even at the
   strictly dominant simple eigenpair of `A = !![2, 1; 1, 2]`, choosing the valid unit eigenvector
   `(-1/√2, -1/√2)ᵀ` yields `deriv (fun t ↦ w t 0) 0 < 0` (`erratum_th_derivative_sign_finTwo`).
2. **Non-dominant failure in `2 × 2` (`erratum_th_derivative_nonDominant_finTwo`)**: on
   `A = !![2, 1; 1, 2]` with `D = {0}` and `Delta = {1}` (the trailing eigenindex), both
   inequalities of Theorem 4.1 and Corollary 4.1 have reversed signs, and Corollary 4.2 fails at
   `i = 0 ≠ 1`.
3. **Universal failure of Theorem 4.1 (``) and Corollary 4.1
   (``) across all `δ : Fin 3` (`erratum_th_and_co_derivative_finThree`)**: on
   the `3 × 3` positive-definite sample covariance `A₁ = V diag(10, 9, 1) Vᵀ` with rational
   orthogonal `V` having all entries in `{±1/3, ±2/3}`, no choice of `δ ∈ {0, 1, 2}` (including
   the dominant index `δ = 0`) satisfies either Theorem 4.1 or Corollary 4.1 for `D = {0}`.
4. **Universal failure of Corollary 4.2 (``) across all `δ : Fin 3`
   (`erratum_co_derivative2_finThree`)**: on `A₂ = V diag(10, 4, 3) Vᵀ`, both `k = 0` and `k = 1`
   have strictly positive derivatives `0 < deriv (fun t ↦ |w k t 0|) 0`, so every `δ : Fin 3`
   admits `i ≠ δ` violating Corollary 4.2.
5. **Case II derivative formula (``, L256–265;
   `erratum_caseTwo_vanishing_deriv_finThree`)**: on the `3 × 3` two-block positive-definite
   sample covariance `[[1/2, 0, 0], [0, 5, 3], [0, 3, 5]]`, `p_{0,0} = 0` forces `V 0 0 = 0`,
   giving zero quotient `|V 0 0| / |λ_0| = 0` and zero derivatives for all coordinates rather than
   nonzero strict inequalities.
6. **Theorem 7.1 (``, L410–413) omitted eigenvector sign alignment
   (`erratum_th_kahan_sign_alignment_finTwo`)**: on `Sigma = diag(4, 1)` with `Eps = Eta = 0` and
   `VtildeHat = diag(-1, 1)`, the spectral gap bound holds strictly (`0 < 1/2`) while
   `‖eigVecEps V V 0 + eigVecEta V VtildeHat 0‖ = 2 ≥ 1/2`.

## Main declarations

* `Papers.arxiv_2102_09912.erratum_th_derivative_sign_finTwo`
* `Papers.arxiv_2102_09912.erratum_th_derivative_nonDominant_finTwo`
* `Papers.arxiv_2102_09912.erratum_th_and_co_derivative_finThree`
* `Papers.arxiv_2102_09912.erratum_co_derivative2_finThree`
* `Papers.arxiv_2102_09912.erratum_caseTwo_vanishing_deriv_finThree`
* `Papers.arxiv_2102_09912.erratum_th_kahan_sign_alignment_finTwo`

## Source correspondence

Counterexamples to `CorrPLA.tex` (`arXiv:2102.09912v1`):
* `` (L203–210), `` (L279–282),
  `` (L295–298), and Case II proof (L256–265).
* `` (L410–413).

## Formalization Notes

All compiled-source discrepancies verified by these counterexamples are documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_09912

open Matrix Filter

open scoped Topology InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. General Branch-Derivative Uniqueness Helpers -/

section BranchHelpers

private lemma orthonormalBasis_of_isSortedEigenDecomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Preorder ι] [Nonempty ι] {A : Matrix ι ι ℝ} {lam : ι → ℝ} {V : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp A lam V) :
    ∃ b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι),
      (∀ k i, b k i = V i k) ∧ (∀ k, A.toEuclideanLin (b k) = lam k • b k) := by
  let v : ι → EuclideanSpace ℝ ι := fun k ↦ WithLp.toLp 2 (eigCol V k)
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro j k
    have hdot := eigCol_dot_eigCol heig j k
    rw [PiLp.inner_apply]
    simpa [v, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using hdot
  let bas := basisOfOrthonormalOfCardEqFinrank hon finrank_euclideanSpace.symm
  have hon_bas : Orthonormal ℝ bas := by rwa [coe_basisOfOrthonormalOfCardEqFinrank]
  let b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := bas.toOrthonormalBasis hon_bas
  have hb_eq : ∀ k, b k = WithLp.toLp 2 (eigCol V k) := fun k ↦ by simp [b, bas, v]
  refine ⟨b, fun k i ↦ by simp [hb_eq], fun k ↦ ?_⟩
  ext i
  simpa [hb_eq, Matrix.toLpLin_apply] using congrFun (mulVec_eigCol heig k) i

private lemma single_one_inner_toLpLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι) (u v : EuclideanSpace ℝ ι) :
    ⟪u, (Matrix.single d d (1 : ℝ)).toEuclideanLin v⟫_ℝ = u d * v d := by
  rw [PiLp.inner_apply]
  trans ∑ i : ι, (if i = d then v d else 0) * u i
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hid : i = d
    · subst hid
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.single, RCLike.inner_apply,
        conj_trivial]
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.single, hid, Ne.symm hid,
        RCLike.inner_apply, conj_trivial]
  · simp [mul_comm]

private lemma deriv_coord_eq_of_diagEntryPerturb {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) (lam₀ : ι → ℝ) (i₀ d : ι)
    (hAb : ∀ k, A.toEuclideanLin (b k) = lam₀ k • b k)
    (hsimple : ∀ k ≠ i₀, lam₀ k ≠ lam₀ i₀)
    {w : ℝ → EuclideanSpace ℝ ι} {lam : ℝ → ℝ}
    (hw0 : w 0 = b i₀)
    (h_ev : ∀ᶠ t in 𝓝 0,
      (diagEntryPerturb A d t).toEuclideanLin (w t) = lam t • w t ∧ ‖w t‖ = 1)
    (hw_diff : DifferentiableAt ℝ w 0) (hlam_diff : DifferentiableAt ℝ lam 0) :
    (∀ i, HasDerivAt (fun t ↦ w t i)
      (b i₀ d * ∑ k ∈ Finset.univ.erase i₀, b k d * b k i / (lam₀ i₀ - lam₀ k)) 0) ∧
    HasDerivAt lam ((b i₀ d) ^ 2) 0 := by
  have h0_ev : (diagEntryPerturb A d 0).toEuclideanLin (w 0) = lam 0 • w 0 :=
    (h_ev.self_of_nhds).1
  rw [diagEntryPerturb_zero, hw0, hAb i₀] at h0_ev
  have hlam0 : lam 0 = lam₀ i₀ := smul_left_injective ℝ (b.orthonormal.ne_zero i₀) h0_ev.symm
  let toCLM : Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).toLinearMap).toContinuousLinearMap
  have hT := toCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_diagEntryPerturb A d 0)
  have hlhs := hT.clm_apply hw_diff.hasDerivAt
  have hrhs := hlam_diff.hasDerivAt.smul hw_diff.hasDerivAt
  have hev_eq : (lam • w) =ᶠ[𝓝 0] fun t ↦ toCLM (diagEntryPerturb A d t) (w t) :=
    h_ev.mono fun t ht ↦ ht.1.symm
  have heig_deriv_raw := (hlhs.congr_of_eventuallyEq hev_eq).unique hrhs
  have heig_deriv : (Matrix.single d d (1 : ℝ)).toEuclideanLin (b i₀) +
      A.toEuclideanLin (deriv w 0) = lam₀ i₀ • deriv w 0 + deriv lam 0 • b i₀ := by
    have hraw : (Matrix.single d d (1 : ℝ)).toEuclideanLin (w 0) +
        (diagEntryPerturb A d 0).toEuclideanLin (deriv w 0) =
        lam 0 • deriv w 0 + deriv lam 0 • w 0 := heig_deriv_raw
    rwa [diagEntryPerturb_zero, hw0, hlam0] at hraw
  have horth_self : ⟪b i₀, deriv w 0⟫_ℝ = 0 := by
    have hinner_ev : (fun t ↦ ⟪w t, w t⟫_ℝ) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) := by
      filter_upwards [h_ev] with t ht
      rw [real_inner_self_eq_norm_sq, ht.2, one_pow]
    have hinner_d : HasDerivAt (fun t ↦ ⟪w t, w t⟫_ℝ)
        (⟪b i₀, deriv w 0⟫_ℝ + ⟪deriv w 0, b i₀⟫_ℝ) 0 := by
      simpa [hw0] using hw_diff.hasDerivAt.inner ℝ hw_diff.hasDerivAt
    have h0 : ⟪b i₀, deriv w 0⟫_ℝ + ⟪deriv w 0, b i₀⟫_ℝ = 0 :=
      (hinner_d.congr_of_eventuallyEq hinner_ev.symm).unique (hasDerivAt_const 0 1)
    have hcomm : ⟪deriv w 0, b i₀⟫_ℝ = ⟪b i₀, deriv w 0⟫_ℝ := real_inner_comm (b i₀) (deriv w 0)
    linarith
  have hsymm : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hh0_self : ⟪b i₀, b i₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.norm_eq_one i₀, one_pow]
  have hlam'_eq : deriv lam 0 = (b i₀ d) ^ 2 := by
    have h1 := congrArg (fun x ↦ ⟪b i₀, x⟫_ℝ) heig_deriv
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      single_one_inner_toLpLin, ← hsymm (b i₀) (deriv w 0), hAb i₀, real_inner_smul_left,
      horth_self, hh0_self] at h1
    nlinarith
  have hw'_eq : deriv w 0 =
      ∑ k ∈ Finset.univ.erase i₀,
        (b k d * b i₀ d / (lam₀ i₀ - lam₀ k)) • b k := by
    have hinner_k : ∀ k ∈ Finset.univ.erase i₀,
        ⟪b k, deriv w 0⟫_ℝ = b k d * b i₀ d / (lam₀ i₀ - lam₀ k) := fun k hk ↦ by
      have hki : k ≠ i₀ := (Finset.mem_erase.1 hk).1
      have h1 := congrArg (fun x ↦ ⟪b k, x⟫_ℝ) heig_deriv
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        single_one_inner_toLpLin, ← hsymm (b k) (deriv w 0), hAb k, real_inner_smul_left,
        b.inner_eq_zero hki] at h1
      have hne : lam₀ i₀ - lam₀ k ≠ 0 := sub_ne_zero.mpr (Ne.symm (hsimple k hki))
      exact eq_div_of_mul_eq hne (by linarith)
    have hrep := (b.sum_repr' (deriv w 0)).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), horth_self, zero_smul, zero_add] at hrep
    rw [hrep]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hinner_k k hk]
  refine ⟨fun i ↦ ?_, ?_⟩
  · let proj_i : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    have hp := (proj_i.hasFDerivAt (x := w 0)).comp_hasDerivAt 0 hw_diff.hasDerivAt
    have hp' : HasDerivAt (fun t ↦ w t i) (proj_i (deriv w 0)) 0 := hp
    rw [hw'_eq, map_sum] at hp'
    convert hp' using 1
    simp only [map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change b i₀ d * (b k d * b k i / (lam₀ i₀ - lam₀ k)) =
      b k d * b i₀ d / (lam₀ i₀ - lam₀ k) * b k i
    ring
  · simpa [hlam'_eq] using hlam_diff.hasDerivAt

private lemma hasDerivAt_abs_zero_of_hasDerivAt_zero {f : ℝ → ℝ} {t₀ : ℝ}
    (hf0 : f t₀ = 0) (hf : HasDerivAt f 0 t₀) :
    HasDerivAt (fun t ↦ |f t|) 0 t₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  rw [tendsto_zero_iff_norm_tendsto_zero] at hf ⊢
  refine hf.congr fun s ↦ ?_
  simp [hf0]

end BranchHelpers

/-! ### 2. `2 × 2` Counterexamples to Theorem 4.1, Corollary 4.1, and Corollary 4.2 -/

section TwoByTwoErrata

private lemma posDef_twoByTwo_symmetric :
    (!![(2 : ℝ), 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h0
      exact hx (by ext k; fin_cases k <;> simp [h0])
    have hq : star x ⬝ᵥ (A *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
      simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    rcases hx_ne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 0 + x 1), sq_nonneg (x 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1), sq_nonneg (x 0)]

/-- **Counterexample to the un-absolute-valued derivative in Theorem 4.1 (``,
L206–207)**: on the `2 × 2` positive-definite sample covariance `A = !![2, 1; 1, 2]` with valid
sorted eigendecomposition `V = !![-s, s; -s, -s]` (`s = (√2)⁻¹`) and `Delta = {0}`, any
differentiable eigenpair branch at `δ = 0` satisfies `deriv (fun t ↦ w t 0) 0 < 0`, refuting
`∂ v_δ^{(d)} / ∂ Var(X_d) > 0` even at the strictly dominant eigenvalue. -/
theorem erratum_th_derivative_sign_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let s : ℝ := (Real.sqrt 2)⁻¹
    let lam₀ : Fin 2 → ℝ := ![3, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![-s, s; -s, -s]
    A.PosDef ∧
    (∃ X : Matrix (Fin 2) (Fin 2) ℝ, Matrix.sampleCovariance X = A) ∧
    IsSortedEigenDecomp A lam₀ V ∧
    IsDiscardIndexPair ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) ∧
    lam₀ 0 ≠ 0 ∧ |V 0 0| ≠ 1 ∧ |V 1 0| ≠ 0 ∧
    ∀ {w : ℝ → EuclideanSpace ℝ (Fin 2)} {lam : ℝ → ℝ},
      w 0 = WithLp.toLp 2 (eigCol V 0) →
      (∀ᶠ t in 𝓝 0,
        (diagEntryPerturb A 0 t).toEuclideanLin (w t) = lam t • w t ∧ ‖w t‖ = 1) →
      DifferentiableAt ℝ w 0 → DifferentiableAt ℝ lam 0 →
      deriv (fun t ↦ w t 0) 0 < 0 := by
  intro A s lam₀ V
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hs_sq : s * s = (2 : ℝ)⁻¹ := by
    dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hs_sq]
  have hanti : Antitone lam₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam₀] at hij ⊢
  have hdecomp : A = V * diagonal lam₀ * Vᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, V, lam₀, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;>
      linarith [hs_sq]
  have heig : IsSortedEigenDecomp A lam₀ V :=
    (isSortedEigenDecomp_iff).2 ⟨hV_orth, hanti, hdecomp⟩
  have hpd := posDef_twoByTwo_symmetric
  have hpair : IsDiscardIndexPair ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) := by
    rw [isDiscardIndexPair_iff]
    refine ⟨Finset.singleton_nonempty 0, ?_, rfl⟩
    intro huniv
    have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by rw [huniv]; exact Finset.mem_univ 1
    simp at h1
  have hV00_lt : |V 0 0| < 1 := by
    have hs_lt : s < 1 := by
      dsimp [s]
      rw [inv_lt_one_iff₀]
      right
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa [V, abs_neg, abs_of_pos hs_pos] using hs_lt
  have hV10_ne : |V 1 0| ≠ 0 := by simp [V, abs_of_pos hs_pos, hs_pos.ne']
  obtain ⟨b, hb_coord, hAb⟩ := orthonormalBasis_of_isSortedEigenDecomp heig
  have hsimple : ∀ k ≠ (0 : Fin 2), lam₀ k ≠ lam₀ 0 := fun k hk ↦ by
    fin_cases k
    · exact absurd rfl hk
    · norm_num [lam₀]
  refine ⟨hpd, posDef_eq_sampleCovariance (by decide) hpd, heig, hpair, by norm_num [lam₀],
    hV00_lt.ne, hV10_ne, fun {w lam} hw0 h_ev hw_diff hlam_diff ↦ ?_⟩
  have hw0' : w 0 = b 0 := by
    rw [hw0]; ext i; simp [hb_coord 0 i]
  have hcoord := (deriv_coord_eq_of_diagEntryPerturb (isHermitian_of_isSortedEigenDecomp heig)
    b lam₀ 0 0 hAb hsimple hw0' h_ev hw_diff hlam_diff).1 0
  rw [hcoord.deriv]
  have herase : Finset.univ.erase (0 : Fin 2) = ({1} : Finset (Fin 2)) := by decide
  rw [herase, Finset.sum_singleton, hb_coord 0 0, hb_coord 1 0]
  simp only [V, lam₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hval : -s * (s * s / (3 - 1)) = -(s * (s * s / 2)) := by ring
  rw [hval, hs_sq]
  nlinarith

/-- **Counterexample to Theorem 4.1, Corollary 4.1, and Corollary 4.2 at a non-dominant
eigenvalue (``, ``, ``)**: on the
`2 × 2` positive-definite sample covariance `A = !![2, 1; 1, 2]` with `D = {0}` and `Delta = {1}`
(the trailing eigenindex), every differentiable unit-eigenpair branch at `δ = 1` satisfies
`deriv (fun t ↦ |w₁ t 0|) 0 < 0` and `0 < deriv (fun t ↦ |w₁ t 1|) 0` (exact opposites of
Theorem 4.1 and Corollary 4.1), and any branch at `k = 0 ≠ 1` satisfies
`0 < deriv (fun t ↦ |w₀ t 0|) 0` (violating Corollary 4.2). -/
theorem erratum_th_derivative_nonDominant_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let s : ℝ := (Real.sqrt 2)⁻¹
    let lam₀ : Fin 2 → ℝ := ![3, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![s, s; s, -s]
    A.PosDef ∧
    (∃ X : Matrix (Fin 2) (Fin 2) ℝ, Matrix.sampleCovariance X = A) ∧
    IsSortedEigenDecomp A lam₀ V ∧
    IsDiscardIndexPair ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) ∧
    lam₀ 1 ≠ 0 ∧ |V 0 1| ≠ 1 ∧ |V 1 1| ≠ 0 ∧
    (∀ {w₁ : ℝ → EuclideanSpace ℝ (Fin 2)} {lam₁ : ℝ → ℝ},
      w₁ 0 = WithLp.toLp 2 (eigCol V 1) →
      (∀ᶠ t in 𝓝 0,
        (diagEntryPerturb A 0 t).toEuclideanLin (w₁ t) = lam₁ t • w₁ t ∧ ‖w₁ t‖ = 1) →
      DifferentiableAt ℝ w₁ 0 → DifferentiableAt ℝ lam₁ 0 →
      deriv (fun t ↦ |w₁ t 0|) 0 < 0 ∧
      deriv (fun t ↦ w₁ t 0) 0 < 0 ∧
      0 < deriv (fun t ↦ |w₁ t 1|) 0) ∧
    (∀ {w₀ : ℝ → EuclideanSpace ℝ (Fin 2)} {lam₀b : ℝ → ℝ},
      w₀ 0 = WithLp.toLp 2 (eigCol V 0) →
      (∀ᶠ t in 𝓝 0,
        (diagEntryPerturb A 0 t).toEuclideanLin (w₀ t) = lam₀b t • w₀ t ∧ ‖w₀ t‖ = 1) →
      DifferentiableAt ℝ w₀ 0 → DifferentiableAt ℝ lam₀b 0 →
      0 < deriv (fun t ↦ |w₀ t 0|) 0) := by
  intro A s lam₀ V
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hs_sq : s * s = (2 : ℝ)⁻¹ := by
    dsimp [s]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hs_sq]
  have hanti : Antitone lam₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam₀] at hij ⊢
  have hdecomp : A = V * diagonal lam₀ * Vᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, V, lam₀, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;>
      linarith [hs_sq]
  have heig : IsSortedEigenDecomp A lam₀ V :=
    (isSortedEigenDecomp_iff).2 ⟨hV_orth, hanti, hdecomp⟩
  have hpd := posDef_twoByTwo_symmetric
  have hpair : IsDiscardIndexPair ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) := by
    rw [isDiscardIndexPair_iff]
    refine ⟨Finset.singleton_nonempty 0, ?_, rfl⟩
    intro huniv
    have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by rw [huniv]; exact Finset.mem_univ 1
    simp at h1
  have hV01_lt : |V 0 1| < 1 := by
    have hs_lt : s < 1 := by
      dsimp [s]
      rw [inv_lt_one_iff₀]
      right
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa [V, abs_of_pos hs_pos] using hs_lt
  have hV11_ne : |V 1 1| ≠ 0 := by simp [V, abs_neg, abs_of_pos hs_pos, hs_pos.ne']
  obtain ⟨b, hb_coord, hAb⟩ := orthonormalBasis_of_isSortedEigenDecomp heig
  have hA := isHermitian_of_isSortedEigenDecomp heig
  have hsimple1 : ∀ k ≠ (1 : Fin 2), lam₀ k ≠ lam₀ 1 := fun k hk ↦ by
    fin_cases k
    · norm_num [lam₀]
    · exact absurd rfl hk
  have hsimple0 : ∀ k ≠ (0 : Fin 2), lam₀ k ≠ lam₀ 0 := fun k hk ↦ by
    fin_cases k
    · exact absurd rfl hk
    · norm_num [lam₀]
  refine ⟨hpd, posDef_eq_sampleCovariance (by decide) hpd, heig, hpair, by norm_num [lam₀],
    hV01_lt.ne, hV11_ne, ?_, ?_⟩
  · intro w₁ lam₁ hw₁0 h_ev hw₁_diff hlam₁_diff
    have hw₁0' : w₁ 0 = b 1 := by rw [hw₁0]; ext i; simp [hb_coord 1 i]
    have hd := (deriv_coord_eq_of_diagEntryPerturb hA b lam₀ 1 0 hAb hsimple1 hw₁0' h_ev
      hw₁_diff hlam₁_diff).1
    have herase1 : Finset.univ.erase (1 : Fin 2) = ({0} : Finset (Fin 2)) := by decide
    have hd0 := hd 0
    have hd1 := hd 1
    rw [herase1, Finset.sum_singleton, hb_coord 1 0, hb_coord 0 0] at hd0 hd1
    rw [hb_coord 0 1] at hd1
    have hdw0 : deriv (fun t ↦ w₁ t 0) 0 < 0 := by
      rw [hd0.deriv]
      simp only [V, lam₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hval : s * (s * s / (1 - 3)) = -(s * (s * s / 2)) := by ring
      rw [hval, hs_sq]
      nlinarith
    have hw₁0_val : w₁ 0 0 = s := by rw [hw₁0]; simp [V]
    have hw₁1_val : w₁ 0 1 = -s := by rw [hw₁0]; simp [V]
    have habs0 : deriv (fun t ↦ |w₁ t 0|) 0 < 0 := by
      have ha := hasDerivAt_abs_of_ne_zero hd0 (by rw [hw₁0_val]; exact hs_pos.ne')
      rw [ha.deriv, hw₁0_val, Real.sign_of_pos hs_pos, one_mul, ← hd0.deriv]
      exact hdw0
    have hdw1 : deriv (fun t ↦ w₁ t 1) 0 < 0 := by
      rw [hd1.deriv]
      simp only [V, lam₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hval : s * (s * s / (1 - 3)) = -(s * (s * s / 2)) := by ring
      rw [hval, hs_sq]
      nlinarith
    have habs1 : 0 < deriv (fun t ↦ |w₁ t 1|) 0 := by
      have ha := hasDerivAt_abs_of_ne_zero hd1 (by rw [hw₁1_val]; exact neg_ne_zero.mpr hs_pos.ne')
      rw [ha.deriv, hw₁1_val, Real.sign_of_neg (neg_lt_zero.mpr hs_pos), neg_one_mul, ← hd1.deriv]
      linarith
    exact ⟨habs0, hdw0, habs1⟩
  · intro w₀ lam₀b hw₀0 h_ev hw₀_diff hlam₀_diff
    have hw₀0' : w₀ 0 = b 0 := by rw [hw₀0]; ext i; simp [hb_coord 0 i]
    have hd0 := (deriv_coord_eq_of_diagEntryPerturb hA b lam₀ 0 0 hAb hsimple0 hw₀0' h_ev
      hw₀_diff hlam₀_diff).1 0
    have herase0 : Finset.univ.erase (0 : Fin 2) = ({1} : Finset (Fin 2)) := by decide
    rw [herase0, Finset.sum_singleton, hb_coord 0 0, hb_coord 1 0] at hd0
    have hw₀0_val : w₀ 0 0 = s := by rw [hw₀0]; simp [V]
    have ha := hasDerivAt_abs_of_ne_zero hd0 (by rw [hw₀0_val]; exact hs_pos.ne')
    rw [ha.deriv, hw₀0_val, Real.sign_of_pos hs_pos, one_mul]
    simp only [V, lam₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hval : s * (s * s / (3 - 1)) = s * (s * s / 2) := by ring
    rw [hval, hs_sq]
    nlinarith

end TwoByTwoErrata

/-! ### 3. `3 × 3` Universal Counterexamples Across All Eigenindices -/

section ThreeByThreeErrata

private noncomputable def rationalOrth3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2 / 3, 1 / 3, 2 / 3], ![1 / 3, 2 / 3, -(2 / 3)], ![2 / 3, -(2 / 3), -(1 / 3)]]

private lemma rationalOrth3_mem_orthogonal :
    rationalOrth3 ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [mem_orthogonalGroup_iff']
  ext j k
  rw [Matrix.mul_apply]
  fin_cases j <;> fin_cases k <;>
    simp [rationalOrth3, Fin.sum_univ_three] <;> norm_num

private lemma posDef_of_diag_mul_orthogonal {M : ℕ} {V : Matrix (Fin M) (Fin M) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin M) ℝ) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) :
    (V * Matrix.diagonal lam * Vᵀ).PosDef := by
  let A := V * Matrix.diagonal lam * Vᵀ
  have hA_herm : A.IsHermitian := by
    ext i j
    simp only [A, conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA_herm, fun x hx ↦ ?_⟩
  have hVx : Vᵀ *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have hVVt : V * Vᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hV
    calc x = (1 : Matrix (Fin M) (Fin M) ℝ) *ᵥ x := (one_mulVec x).symm
      _ = (V * Vᵀ) *ᵥ x := by rw [hVVt]
      _ = V *ᵥ (Vᵀ *ᵥ x) := by rw [mulVec_mulVec]
      _ = V *ᵥ 0 := by rw [h0]
      _ = 0 := mulVec_zero V
  have hquad : star x ⬝ᵥ (A *ᵥ x) = ∑ k, lam k * (Vᵀ *ᵥ x) k ^ 2 := by
    have h1 : A *ᵥ x = V *ᵥ (Matrix.diagonal lam *ᵥ (Vᵀ *ᵥ x)) := by
      simp only [A, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    rw [h1, dotProduct_mulVec]
    simp only [star_trivial, ← mulVec_transpose V x, dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad]
  have hne_coord : ∃ k, (Vᵀ *ᵥ x) k ≠ 0 := by
    by_contra! h0
    exact hVx (funext h0)
  rcases hne_coord with ⟨k₀, hk₀⟩
  have hpos_k0 : 0 < lam k₀ * (Vᵀ *ᵥ x) k₀ ^ 2 :=
    mul_pos (hlam k₀) (sq_pos_of_ne_zero hk₀)
  exact lt_of_lt_of_le hpos_k0
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hlam k).le (sq_nonneg _)) (Finset.mem_univ k₀))

/-- **Universal `3 × 3` counterexample to Theorem 4.1 (``) and Corollary 4.1
(``)**: on the strictly positive-definite sample covariance
`A₁ = V diag(10, 9, 1) Vᵀ` with `V = rationalOrth3` and `D = {0}`, **every** eigenindex
`δ ∈ {0, 1, 2}` (including the dominant eigenindex `δ = 0`) violates both Theorem 4.1 and
Corollary 4.1 along every differentiable unit-eigenpair branch:
- at `δ = 0`, `deriv (fun t ↦ |w t 1|) 0 = 28 / 243 > 0` (violating `< 0` for `1 ∉ D`);
- at `δ = 1`, `deriv (fun t ↦ |w t 0|) 0 = -7 / 54 < 0` and `0 < deriv (fun t ↦ |w t 2|) 0`;
- at `δ = 2`, `deriv (fun t ↦ |w t 0|) 0 = -41 / 972 < 0` and `0 < deriv (fun t ↦ |w t 1|) 0`. -/
theorem erratum_th_and_co_derivative_finThree :
    let V : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![2 / 3, 1 / 3, 2 / 3], ![1 / 3, 2 / 3, -(2 / 3)], ![2 / 3, -(2 / 3), -(1 / 3)]]
    let lam₀ : Fin 3 → ℝ := ![10, 9, 1]
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := V * Matrix.diagonal lam₀ * Vᵀ
    A₁.PosDef ∧
    (∃ X : Matrix (Fin 3) (Fin 3) ℝ, Matrix.sampleCovariance X = A₁) ∧
    IsSortedEigenDecomp A₁ lam₀ V ∧
    (∀ k, lam₀ k ≠ 0) ∧
    (∀ i k, |V i k| ≠ 0 ∧ |V i k| ≠ 1) ∧
    (∀ (Delta : Finset (Fin 3)), Delta.card = 1 →
      IsDiscardIndexPair ({0} : Finset (Fin 3)) Delta) ∧
    ∀ δ : Fin 3, ∀ {w : ℝ → EuclideanSpace ℝ (Fin 3)} {lam : ℝ → ℝ},
      w 0 = WithLp.toLp 2 (eigCol V δ) →
      (∀ᶠ t in 𝓝 0,
        (diagEntryPerturb A₁ 0 t).toEuclideanLin (w t) = lam t • w t ∧ ‖w t‖ = 1) →
      DifferentiableAt ℝ w 0 → DifferentiableAt ℝ lam 0 →
      ¬ ((∀ dc ∉ ({0} : Finset (Fin 3)), deriv (fun t ↦ |w t dc|) 0 < 0) ∧
          0 < deriv (fun t ↦ |w t 0|) 0) ∧
      ∃ dc ∉ ({0} : Finset (Fin 3)), 0 ≤ deriv (fun t ↦ |w t dc|) 0 := by
  intro V lam₀ A₁
  have hV_eq : V = rationalOrth3 := rfl
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [hV_eq]; exact rationalOrth3_mem_orthogonal
  have hanti : Antitone lam₀ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam₀] at hij ⊢ ; norm_num
  have heig : IsSortedEigenDecomp A₁ lam₀ V :=
    (isSortedEigenDecomp_iff).2 ⟨hV_orth, hanti, rfl⟩
  have hpd : A₁.PosDef := posDef_of_diag_mul_orthogonal hV_orth fun k ↦ by
    fin_cases k <;> norm_num [lam₀]
  have hlam_ne : ∀ k, lam₀ k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [lam₀]
  have hV_nontriv : ∀ i k, |V i k| ≠ 0 ∧ |V i k| ≠ 1 := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> simp [V] <;> norm_num
  have hpair : ∀ (Delta : Finset (Fin 3)), Delta.card = 1 →
      IsDiscardIndexPair ({0} : Finset (Fin 3)) Delta := fun Delta hcard ↦ by
    rw [isDiscardIndexPair_iff]
    refine ⟨Finset.singleton_nonempty 0, ?_, by simp [hcard]⟩
    intro huniv
    have h1 : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := by rw [huniv]; exact Finset.mem_univ 1
    simp at h1
  obtain ⟨b, hb_coord, hAb⟩ := orthonormalBasis_of_isSortedEigenDecomp heig
  have hA := isHermitian_of_isSortedEigenDecomp heig
  have hdistinct : Pairwise fun j k ↦ lam₀ j ≠ lam₀ k := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | norm_num [lam₀]
  refine ⟨hpd, posDef_eq_sampleCovariance (by decide) hpd, heig, hlam_ne, hV_nontriv, hpair, ?_⟩
  intro δ w lam hw0 h_ev hw_diff hlam_diff
  have hb_eval : ∀ k i, b k i = V i k := hb_coord
  have hl0 : lam₀ 0 = 10 := rfl
  have hl1 : lam₀ 1 = 9 := rfl
  have hl2 : lam₀ 2 = 1 := rfl
  have hV00 : V 0 0 = 2 / 3 := by simp [V]
  have hV01 : V 0 1 = 1 / 3 := by simp [V]
  have hV02 : V 0 2 = 2 / 3 := by simp [V]
  have hV10 : V 1 0 = 1 / 3 := by simp [V]
  have hV11 : V 1 1 = 2 / 3 := by simp [V]
  have hV12 : V 1 2 = -(2 / 3) := by simp [V]
  have hV20 : V 2 0 = 2 / 3 := by simp [V]
  have hV21 : V 2 1 = -(2 / 3) := by simp [V]
  have hV22 : V 2 2 = -(1 / 3) := by simp [V]
  obtain rfl | rfl | rfl : δ = 0 ∨ δ = 1 ∨ δ = 2 := by fin_cases δ <;> simp
  · have hw0' : w 0 = b 0 := by rw [hw0]; ext i; simp [hb_coord 0 i]
    have hd := (deriv_coord_eq_of_diagEntryPerturb hA b lam₀ 0 0 hAb (fun k hk ↦ hdistinct hk)
      hw0' h_ev hw_diff hlam_diff).1
    have hd1 := hd 1
    have hsum : b 0 0 * ∑ k ∈ Finset.univ.erase (0 : Fin 3),
        b k 0 * b k 1 / (lam₀ 0 - lam₀ k) = (28 / 243 : ℝ) := by
      have her : Finset.univ.erase (0 : Fin 3) = ({1, 2} : Finset (Fin 3)) := by decide
      rw [her, Finset.sum_pair (by decide), hb_eval, hb_eval, hb_eval, hb_eval, hb_eval,
        hV00, hV01, hV02, hV11, hV12, hl0, hl1, hl2]
      norm_num
    have hw01 : w 0 1 = 1 / 3 := by rw [hw0]; simp [eigCol_apply, hV10]
    have ha1 := hasDerivAt_abs_of_ne_zero hd1 (by rw [hw01]; norm_num)
    have hpos1 : 0 < deriv (fun t ↦ |w t 1|) 0 := by
      rw [ha1.deriv, hw01, Real.sign_of_pos (by norm_num), one_mul, hsum]
      norm_num
    have hnot1 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by simp
    refine ⟨fun ⟨hco, _⟩ ↦ lt_asymm (hco 1 hnot1) hpos1, ⟨1, hnot1, hpos1.le⟩⟩
  · have hw0' : w 0 = b 1 := by rw [hw0]; ext i; simp [hb_coord 1 i]
    have hd := (deriv_coord_eq_of_diagEntryPerturb hA b lam₀ 1 0 hAb (fun k hk ↦ hdistinct hk)
      hw0' h_ev hw_diff hlam_diff).1
    have hd0 := hd 0
    have hd2 := hd 2
    have hsum0 : b 1 0 * ∑ k ∈ Finset.univ.erase (1 : Fin 3),
        b k 0 * b k 0 / (lam₀ 1 - lam₀ k) = -(7 / 54 : ℝ) := by
      have her : Finset.univ.erase (1 : Fin 3) = ({0, 2} : Finset (Fin 3)) := by decide
      rw [her, Finset.sum_pair (by decide), hb_eval, hb_eval, hb_eval,
        hV01, hV00, hV02, hl0, hl1, hl2]
      norm_num
    have hsum2 : b 1 0 * ∑ k ∈ Finset.univ.erase (1 : Fin 3),
        b k 0 * b k 2 / (lam₀ 1 - lam₀ k) = -(17 / 108 : ℝ) := by
      have her : Finset.univ.erase (1 : Fin 3) = ({0, 2} : Finset (Fin 3)) := by decide
      rw [her, Finset.sum_pair (by decide), hb_eval, hb_eval, hb_eval, hb_eval, hb_eval,
        hV01, hV00, hV02, hV20, hV22, hl0, hl1, hl2]
      norm_num
    have hw00 : w 0 0 = 1 / 3 := by rw [hw0]; simp [eigCol_apply, hV01]
    have hw02 : w 0 2 = -(2 / 3) := by rw [hw0]; simp [eigCol_apply, hV21]
    have ha0 := hasDerivAt_abs_of_ne_zero hd0 (by rw [hw00]; norm_num)
    have ha2 := hasDerivAt_abs_of_ne_zero hd2 (by rw [hw02]; norm_num)
    have hneg0 : deriv (fun t ↦ |w t 0|) 0 < 0 := by
      rw [ha0.deriv, hw00, Real.sign_of_pos (by norm_num), one_mul, hsum0]
      norm_num
    have hpos2 : 0 < deriv (fun t ↦ |w t 2|) 0 := by
      rw [ha2.deriv, hw02, Real.sign_of_neg (by norm_num), neg_one_mul, hsum2]
      norm_num
    have hnot2 : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by simp
    refine ⟨fun ⟨_, h0⟩ ↦ lt_asymm h0 hneg0, ⟨2, hnot2, hpos2.le⟩⟩
  · have hw0' : w 0 = b 2 := by rw [hw0]; ext i; simp [hb_coord 2 i]
    have hd := (deriv_coord_eq_of_diagEntryPerturb hA b lam₀ 2 0 hAb (fun k hk ↦ hdistinct hk)
      hw0' h_ev hw_diff hlam_diff).1
    have hd0 := hd 0
    have hd1 := hd 1
    have hsum0 : b 2 0 * ∑ k ∈ Finset.univ.erase (2 : Fin 3),
        b k 0 * b k 0 / (lam₀ 2 - lam₀ k) = -(41 / 972 : ℝ) := by
      have her : Finset.univ.erase (2 : Fin 3) = ({0, 1} : Finset (Fin 3)) := by decide
      rw [her, Finset.sum_pair (by decide), hb_eval, hb_eval, hb_eval,
        hV02, hV00, hV01, hl0, hl1, hl2]
      norm_num
    have hsum1 : b 2 0 * ∑ k ∈ Finset.univ.erase (2 : Fin 3),
        b k 0 * b k 1 / (lam₀ 2 - lam₀ k) = -(17 / 486 : ℝ) := by
      have her : Finset.univ.erase (2 : Fin 3) = ({0, 1} : Finset (Fin 3)) := by decide
      rw [her, Finset.sum_pair (by decide), hb_eval, hb_eval, hb_eval, hb_eval, hb_eval,
        hV02, hV00, hV01, hV10, hV11, hl0, hl1, hl2]
      norm_num
    have hw00 : w 0 0 = 2 / 3 := by rw [hw0]; simp [eigCol_apply, hV02]
    have hw01 : w 0 1 = -(2 / 3) := by rw [hw0]; simp [eigCol_apply, hV12]
    have ha0 := hasDerivAt_abs_of_ne_zero hd0 (by rw [hw00]; norm_num)
    have ha1 := hasDerivAt_abs_of_ne_zero hd1 (by rw [hw01]; norm_num)
    have hneg0 : deriv (fun t ↦ |w t 0|) 0 < 0 := by
      rw [ha0.deriv, hw00, Real.sign_of_pos (by norm_num), one_mul, hsum0]
      norm_num
    have hpos1 : 0 < deriv (fun t ↦ |w t 1|) 0 := by
      rw [ha1.deriv, hw01, Real.sign_of_neg (by norm_num), neg_one_mul, hsum1]
      norm_num
    have hnot1 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by simp
    refine ⟨fun ⟨_, h0⟩ ↦ lt_asymm h0 hneg0, ⟨1, hnot1, hpos1.le⟩⟩

/-- **Universal `3 × 3` counterexample to Corollary 4.2 (``)**: on the
strictly positive-definite sample covariance `A₂ = V diag(10, 4, 3) Vᵀ` with `V = rationalOrth3`
and `D = {0}`, **both** `k = 0` and `k = 1` have strictly positive derivatives
`0 < deriv (fun t ↦ |w k t 0|) 0`, so for **every** `δ : Fin 3` there exists `i ≠ δ` violating
Corollary 4.2. -/
theorem erratum_co_derivative2_finThree :
    let V : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![2 / 3, 1 / 3, 2 / 3], ![1 / 3, 2 / 3, -(2 / 3)], ![2 / 3, -(2 / 3), -(1 / 3)]]
    let lam₂ : Fin 3 → ℝ := ![10, 4, 3]
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := V * Matrix.diagonal lam₂ * Vᵀ
    A₂.PosDef ∧
    (∃ X : Matrix (Fin 3) (Fin 3) ℝ, Matrix.sampleCovariance X = A₂) ∧
    IsSortedEigenDecomp A₂ lam₂ V ∧
    (∀ k, lam₂ k ≠ 0) ∧
    ∀ {w : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)} {lam : Fin 3 → ℝ → ℝ},
      (∀ k, w k 0 = WithLp.toLp 2 (eigCol V k)) →
      (∀ k, ∀ᶠ t in 𝓝 0,
        (diagEntryPerturb A₂ 0 t).toEuclideanLin (w k t) = lam k t • w k t ∧ ‖w k t‖ = 1) →
      (∀ k, DifferentiableAt ℝ (w k) 0) → (∀ k, DifferentiableAt ℝ (lam k) 0) →
      0 < deriv (fun t ↦ |w 0 t 0|) 0 ∧
      0 < deriv (fun t ↦ |w 1 t 0|) 0 ∧
      ∀ δ : Fin 3, ∃ i ≠ δ, 0 < deriv (fun t ↦ |w i t 0|) 0 := by
  intro V lam₂ A₂
  have hV_eq : V = rationalOrth3 := rfl
  have hV_orth : V ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [hV_eq]; exact rationalOrth3_mem_orthogonal
  have hanti : Antitone lam₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam₂] at hij ⊢ <;> norm_num
  have heig : IsSortedEigenDecomp A₂ lam₂ V :=
    (isSortedEigenDecomp_iff).2 ⟨hV_orth, hanti, rfl⟩
  have hpd : A₂.PosDef := posDef_of_diag_mul_orthogonal hV_orth fun k ↦ by
    fin_cases k <;> norm_num [lam₂]
  have hlam_ne : ∀ k, lam₂ k ≠ 0 := fun k ↦ by fin_cases k <;> norm_num [lam₂]
  obtain ⟨b, hb_coord, hAb⟩ := orthonormalBasis_of_isSortedEigenDecomp heig
  have hA := isHermitian_of_isSortedEigenDecomp heig
  have hdistinct : Pairwise fun j k ↦ lam₂ j ≠ lam₂ k := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | norm_num [lam₂]
  refine ⟨hpd, posDef_eq_sampleCovariance (by decide) hpd, heig, hlam_ne, ?_⟩
  intro w lam hw0 h_ev hw_diff hlam_diff
  have hw0_0 : w 0 0 = b 0 := by rw [hw0 0]; ext i; simp [hb_coord 0 i]
  have hw0_1 : w 1 0 = b 1 := by rw [hw0 1]; ext i; simp [hb_coord 1 i]
  have hd0 := (deriv_coord_eq_of_diagEntryPerturb hA b lam₂ 0 0 hAb (fun k hk ↦ hdistinct hk)
    hw0_0 (h_ev 0) (hw_diff 0) (hlam_diff 0)).1 0
  have hd1 := (deriv_coord_eq_of_diagEntryPerturb hA b lam₂ 1 0 hAb (fun k hk ↦ hdistinct hk)
    hw0_1 (h_ev 1) (hw_diff 1) (hlam_diff 1)).1 0
  have hb_eval : ∀ k i, b k i = V i k := hb_coord
  have hl0 : lam₂ 0 = 10 := rfl
  have hl1 : lam₂ 1 = 4 := rfl
  have hl2 : lam₂ 2 = 3 := rfl
  have hV00 : V 0 0 = 2 / 3 := by simp [V]
  have hV01 : V 0 1 = 1 / 3 := by simp [V]
  have hV02 : V 0 2 = 2 / 3 := by simp [V]
  have hsum0 : b 0 0 * ∑ k ∈ Finset.univ.erase (0 : Fin 3),
      b k 0 * b k 0 / (lam₂ 0 - lam₂ k) = (31 / 567 : ℝ) := by
    have her : Finset.univ.erase (0 : Fin 3) = ({1, 2} : Finset (Fin 3)) := by decide
    rw [her, Finset.sum_pair (by decide), hb_eval, hb_eval, hb_eval,
      hV00, hV01, hV02, hl0, hl1, hl2]
    norm_num
  have hsum1 : b 1 0 * ∑ k ∈ Finset.univ.erase (1 : Fin 3),
      b k 0 * b k 0 / (lam₂ 1 - lam₂ k) = (10 / 81 : ℝ) := by
    have her : Finset.univ.erase (1 : Fin 3) = ({0, 2} : Finset (Fin 3)) := by decide
    rw [her, Finset.sum_pair (by decide), hb_eval, hb_eval, hb_eval,
      hV01, hV00, hV02, hl0, hl1, hl2]
    norm_num
  have hw00 : w 0 0 0 = 2 / 3 := by rw [hw0 0]; simp [eigCol_apply, hV00]
  have hw10 : w 1 0 0 = 1 / 3 := by rw [hw0 1]; simp [eigCol_apply, hV01]
  have hpos0 : 0 < deriv (fun t ↦ |w 0 t 0|) 0 := by
    have ha := hasDerivAt_abs_of_ne_zero hd0 (by rw [hw00]; norm_num)
    rw [ha.deriv, hw00, Real.sign_of_pos (by norm_num), one_mul, hsum0]
    norm_num
  have hpos1 : 0 < deriv (fun t ↦ |w 1 t 0|) 0 := by
    have ha := hasDerivAt_abs_of_ne_zero hd1 (by rw [hw10]; norm_num)
    rw [ha.deriv, hw10, Real.sign_of_pos (by norm_num), one_mul, hsum1]
    norm_num
  refine ⟨hpos0, hpos1, fun δ ↦ ?_⟩
  by_cases hδ : δ = 0
  · subst hδ; exact ⟨1, by decide, hpos1⟩
  · exact ⟨0, Ne.symm hδ, hpos0⟩

/-- **Counterexample to Case II of the proof of Theorem 4.1 (``, L256–265)**:
on the `3 × 3` positive-definite two-block sample covariance
`A₃ = !![1/2, 0, 0; 0, 5, 3; 0, 3, 5]`, at `d = 0` and dominant eigenindex `δ = 0` (`λ_0 = 8`),
every standing assumption holds (`A₃.PosDef`, `lam₃ 0 ≠ 0`, `|V₃ 0 0| = 0 ≠ 1`,
`|V₃ 1 0| = 1/√2 ≠ 0`), and `p_{0,0} = deriv lam 0 = 0`, yet `|V₃ 0 0| / |lam₃ 0| = 0` (not
`> 0`), `eigCol V₃ 0` is an exact constant eigenvector of `diagEntryPerturb A₃ 0 t`, and all
coordinate derivatives vanish. -/
theorem erratum_caseTwo_vanishing_deriv_finThree :
    let A₃ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(1 : ℝ) / 2, 0, 0], ![0, 5, 3], ![0, 3, 5]]
    let lam₃ : Fin 3 → ℝ := ![8, 2, (1 : ℝ) / 2]
    let V₃ : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 0, 1], ![1 / √2, 1 / √2, 0], ![1 / √2, -(1 / √2), 0]]
    A₃.PosDef ∧
    (∃ X : Matrix (Fin 3) (Fin 3) ℝ, Matrix.sampleCovariance X = A₃) ∧
    IsBlockDiagMatrix A₃ (fun i : Fin 3 ↦ i == 0) ∧
    IsSortedEigenDecomp A₃ lam₃ V₃ ∧
    lam₃ 0 ≠ 0 ∧ |V₃ 0 0| ≠ 1 ∧ |V₃ 1 0| ≠ 0 ∧
    |V₃ 0 0| / |lam₃ 0| = 0 ∧
    (∀ t, diagEntryPerturb A₃ 0 t *ᵥ eigCol V₃ 0 = lam₃ 0 • eigCol V₃ 0) ∧
    ∀ {w : ℝ → EuclideanSpace ℝ (Fin 3)} {lam : ℝ → ℝ},
      w 0 = WithLp.toLp 2 (eigCol V₃ 0) →
      (∀ᶠ t in 𝓝 0,
        (diagEntryPerturb A₃ 0 t).toEuclideanLin (w t) = lam t • w t ∧ ‖w t‖ = 1) →
      DifferentiableAt ℝ w 0 → DifferentiableAt ℝ lam 0 →
      deriv lam 0 = 0 ∧
      deriv (fun t ↦ w t 0) 0 = 0 ∧
      deriv (fun t ↦ |w t 0|) 0 = 0 ∧
      deriv (fun t ↦ |w t 1|) 0 = 0 := by
  intro A₃ lam₃ V₃
  have hsq2 : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hV_orth : V₃ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [V₃, Fin.sum_univ_three, hsq2] <;> ring
  have hanti : Antitone lam₃ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam₃] at hij ⊢ <;> norm_num
  have hdecomp : A₃ = V₃ * Matrix.diagonal lam₃ * V₃ᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero]
    fin_cases i <;> fin_cases j <;>
      simp [A₃, V₃, lam₃, Fin.sum_univ_three] <;> ring_nf <;>
      simp [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
  have heig : IsSortedEigenDecomp A₃ lam₃ V₃ :=
    (isSortedEigenDecomp_iff).2 ⟨hV_orth, hanti, hdecomp⟩
  have hpd : A₃.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hA_herm : A₃.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₃]
    refine ⟨hA_herm, fun x hx ↦ ?_⟩
    have hsos : star x ⬝ᵥ (A₃ *ᵥ x) =
        (1 / 2 : ℝ) * x 0 ^ 2 + 4 * (x 1 + x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
      simp [A₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsos]
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1 + x 2), sq_nonneg (x 1 - x 2)]
    have hsum0 : x 1 + x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 2)]
    have hdiff0 : x 1 - x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 + x 2)]
    have hx1 : x 1 = 0 := by linarith
    have hx2 : x 2 = 0 := by linarith
    apply hx
    ext k; fin_cases k <;> assumption
  have hblk : IsBlockDiagMatrix A₃ (fun i : Fin 3 ↦ i == 0) := by
    rw [isBlockDiagMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [A₃]
  have hV00 : V₃ 0 0 = 0 := by simp [V₃]
  have hV10 : |V₃ 1 0| ≠ 0 := by simp [V₃]
  have hconst : ∀ t, diagEntryPerturb A₃ 0 t *ᵥ eigCol V₃ 0 = lam₃ 0 • eigCol V₃ 0 :=
    diagEntryPerturb_mulVec_eq_of_coord_zero (mulVec_eigCol heig 0) (by simp [V₃])
  obtain ⟨b, hb_coord, hAb⟩ := orthonormalBasis_of_isSortedEigenDecomp heig
  have hA := isHermitian_of_isSortedEigenDecomp heig
  have hsimple : ∀ k ≠ (0 : Fin 3), lam₃ k ≠ lam₃ 0 := fun k hk ↦ by
    fin_cases k
    · exact absurd rfl hk
    · norm_num [lam₃]
    · norm_num [lam₃]
  refine ⟨hpd, posDef_eq_sampleCovariance (by decide) hpd, hblk, heig, by norm_num [lam₃],
    by simp [hV00], hV10, by simp [hV00], hconst, ?_⟩
  intro w lam hw0 h_ev hw_diff hlam_diff
  have hw0' : w 0 = b 0 := by rw [hw0]; ext i; simp [hb_coord 0 i]
  have hboth := deriv_coord_eq_of_diagEntryPerturb hA b lam₃ 0 0 hAb hsimple hw0' h_ev
    hw_diff hlam_diff
  have hb00 : b 0 0 = 0 := by rw [hb_coord]; exact hV00
  have hlam0 : deriv lam 0 = 0 := by rw [hboth.2.deriv, hb00]; simp
  have hd0 : HasDerivAt (fun t ↦ w t 0) 0 0 := by
    simpa [hb00] using hboth.1 0
  have hd1 : HasDerivAt (fun t ↦ w t 1) 0 0 := by
    simpa [hb00] using hboth.1 1
  have habs0 : HasDerivAt (fun t ↦ |w t 0|) 0 0 :=
    hasDerivAt_abs_zero_of_hasDerivAt_zero (by rw [hw0]; simp [V₃]) hd0
  have hw01_ne : w 0 1 ≠ 0 := by rw [hw0]; simp [V₃]
  have habs1 : HasDerivAt (fun t ↦ |w t 1|) (Real.sign (w 0 1) * 0) 0 :=
    hasDerivAt_abs_of_ne_zero hd1 hw01_ne
  rw [mul_zero] at habs1
  exact ⟨hlam0, hd0.deriv, habs0.deriv, habs1.deriv⟩

end ThreeByThreeErrata

/-! ### 4. Section 7 Counterexample: Theorem 7.1 Sign Alignment -/

section TheoremSevenErrata

/-- **Counterexample to un-aligned Theorem 7.1 (``, L410–413)**: on
`Sigma = diagonal ![4, 1]` (`Sigma.PosDef`, realized as a `Matrix.sampleCovariance`, with
`Eps = 0`, `Eta = 0`, `V = 1`, and `VtildeHat = !![-1, 0; 0, 1]`), both `V` and `VtildeHat` give
valid sorted eigendecompositions and `0 < eigenNeighborGap lam 0`, the Davis–Kahan gap threshold
holds strictly (`0 < 1 / 2`), yet `‖eigVecEps V V 0 + eigVecEta V VtildeHat 0‖ = 2 ≥ 1 / 2`
because Theorem 7.1 omits the sign-alignment condition `0 ≤ VtildeHat.col j ⬝ᵥ V.col j` (or the
sign choice `∃ s ∈ {1, -1}`). -/
theorem erratum_th_kahan_sign_alignment_finTwo :
    let Sigma : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let Eps : Matrix (Fin 2) (Fin 2) ℝ := 0
    let Eta : Matrix (Fin 2) (Fin 2) ℝ := 0
    let lam : Fin 2 → ℝ := ![4, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let VtildeHat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, 1]]
    Sigma.PosDef ∧
    (∃ X : Matrix (Fin 2) (Fin 2) ℝ, Matrix.sampleCovariance X = Sigma) ∧
    IsSortedEigenDecomp Sigma lam V ∧
    IsSortedEigenDecomp (samplePerturbedCov Sigma Eps Eta) lam VtildeHat ∧
    0 < eigenNeighborGap lam 0 ∧
    ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Eps + Eta‖) / eigenNeighborGap lam 0 <
      ENNReal.ofReal (1 / 2) ∧
    ‖eigVecEps V V 0 + eigVecEta V VtildeHat 0‖ = 2 ∧
    ¬ (‖eigVecEps V V 0 + eigVecEta V VtildeHat 0‖ < (1 / 2 : ℝ)) := by
  intro Sigma Eps Eta lam V VtildeHat
  have hSigma_pd : Sigma.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hanti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  have heig : IsSortedEigenDecomp Sigma lam V :=
    (isSortedEigenDecomp_iff).2 ⟨Submonoid.one_mem _, hanti, by simp [Sigma, V, lam]⟩
  have hVth_orth : VtildeHat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [VtildeHat, Matrix.mul_apply, Fin.sum_univ_two]
  have hdecompHat :
      samplePerturbedCov Sigma Eps Eta = VtildeHat * Matrix.diagonal lam * VtildeHatᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Sigma, Eps, Eta, VtildeHat, lam, Matrix.mul_apply,
        Matrix.vecMul_diagonal, Fin.sum_univ_two]
  have heigHat : IsSortedEigenDecomp (samplePerturbedCov Sigma Eps Eta) lam VtildeHat :=
    (isSortedEigenDecomp_iff).2 ⟨hVth_orth, hanti, hdecompHat⟩
  have hgap_eq : eigenNeighborGap lam 0 = ENNReal.ofReal 3 := by
    rw [eigenNeighborGap_def]
    have h0 : ¬ (0 : ℕ) < (0 : Fin 2).1 := by decide
    have h1 : (0 : Fin 2).1 + 1 < 2 := by decide
    simp only [h0, ↓reduceDIte, h1]
    have hval : lam 0 - lam ⟨(0 : Fin 2).1 + 1, h1⟩ = 3 := by norm_num [lam]
    change min ⊤ (ENNReal.ofReal (lam 0 - lam ⟨(0 : Fin 2).1 + 1, h1⟩)) = ENNReal.ofReal 3
    rw [hval, min_top_left]
  have hgap_pos : 0 < eigenNeighborGap lam 0 := by
    rw [hgap_eq]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hlt :
      ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Eps + Eta‖) / eigenNeighborGap lam 0 <
        ENNReal.ofReal (1 / 2) := by
    simp only [Eps, Eta, add_zero, norm_zero, mul_zero, ENNReal.ofReal_zero, ENNReal.zero_div]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hnorm_eq : ‖eigVecEps V V 0 + eigVecEta V VtildeHat 0‖ = 2 := by
    rw [eigVecEps_add_eigVecEta]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i <;> simp [V, VtildeHat, Real.norm_eq_abs] ; norm_num
    · have h0 := norm_le_pi_norm (eigCol VtildeHat 0 - eigCol V 0) 0
      rw [← show |eigCol VtildeHat 0 0 - eigCol V 0 0| = (2 : ℝ) by
        simp [V, VtildeHat]; norm_num]
      simpa [Real.norm_eq_abs] using h0
  refine ⟨hSigma_pd, posDef_eq_sampleCovariance (by decide) hSigma_pd, heig, heigHat, hgap_pos,
    hlt, hnorm_eq, ?_⟩
  rw [hnorm_eq]
  norm_num

end TheoremSevenErrata

end Papers.arxiv_2102_09912
