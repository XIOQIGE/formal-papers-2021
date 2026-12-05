module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semyon Yakubovich, "Discrete orthogonal
   polynomials associated with Macdonald function", arXiv:2107.00943,
   https://arxiv.org/abs/2107.00943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_00943.MacdonaldOrthoBasic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# $\lambda$-Differential-Difference Equations and Classical Toda System

Formalization of Section 3 (`lines 541–618`, Eqs. `(3.1)`–`(3.12)`) of Semyon Yakubovich,
*Discrete orthogonal polynomials associated with Macdonald function*
(`main.tex`, `arXiv:2107.00943`), establishing:

1. **$\lambda$-differential-difference equations & classical Toda system `(3.1)`–`(3.9)`**:
   lower-order $\lambda$-derivative orthogonality `(3.1)`, first-order differential-difference
   equations `(3.2)`–`(3.5)`, and the classical Toda lattice equations `(3.6)`–`(3.9)`.
2. **Source discrepancy counterexamples for Eqs. `(3.10)`–`(3.12)`**:
   explicit disproofs on the genuine Macdonald-weight orthogonal polynomial carriers at
   $n = 1, \nu = 0, t = 0, \lambda = 1/4$ (`erratum_eq_3_10_counterexample`,
   `erratum_eq_3_11_counterexample`, `erratum_eq_3_12_counterexample`).

## Formalization notes

- Eqs. `(3.10)`–`(3.12)` (`lines 595–617` of `main.tex`):
  Differentiating $\langle P_n, P_{n-1} \rangle_\omega = 0$ wrt $\lambda$ gives
  $-A_n / \lambda + A_n / \lambda = 0$, whereas the source writes $(b_n / (2 a_n)) B_n$ for the
  first term, yielding false identities `(3.10)`–`(3.12)` (disproved at $n = 1, \nu = 0, t = 0,
  \lambda = 1/4$ in `erratum_eq_3_10_counterexample`–`erratum_eq_3_12_counterexample`).
-/

public section

open Filter Finset Polynomial Real Set
open scoped Polynomial Topology ContDiff

namespace Papers.arxiv_2107_00943

/-! ### $C^1$ regularity in $\lambda$ and $\lambda$-difference equations `(3.1)`–`(3.5)` -/
private lemma leadCoeff_ne_zero {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) : macdonaldLeadCoeff ν t lam n ≠ 0 :=
  (macdonaldLeadCoeff_pos hν ht hlam0 hlam1 n).ne'
private lemma summable_macdonald_poly_congr {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (P : ℝ[X]) {f : ℕ → ℝ}
    (hf : ∀ k : ℕ, P.eval (k : ℝ) * macdonaldWeight ν t lam k = f k) : Summable f :=
  (summable_eval_mul_weight (isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1) P).congr
    hf
private lemma contDiffAt_tsum_pow_mul_macdonaldWeight_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) (m : ℕ) :
    ContDiffAt ℝ 1 (fun lam ↦ ∑' k : ℕ, (k : ℝ) ^ m * macdonaldWeight ν t lam k) lam₀ := by
  let a : ℝ := lam₀ / 2; let r : ℝ := (1 + lam₀) / 2
  have ha0 : 0 < a := by dsimp only [a]; linarith
  have ha_lt : a < lam₀ := by dsimp only [a]; linarith
  have hr_gt : lam₀ < r := by dsimp only [r]; linarith
  have hr0 : 0 < r := lt_trans hlam0 hr_gt
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let g : ℕ → ℝ → ℝ := fun k lam ↦ (k : ℝ) ^ m * macdonaldWeight ν t lam k
  let g' : ℕ → ℝ → ℝ := fun k lam ↦ (k : ℝ) ^ m *
    (macdonaldKernel ((k : ℝ) + ν + 1) t * ((k : ℝ) * lam ^ (k - 1)) / (k.factorial : ℝ))
  let u : ℕ → ℝ := fun k ↦
    r⁻¹ * ((k : ℝ) ^ (m + 1) * (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ)))
  have hu : Summable u :=
    (summable_pow_mul_gamma_div_factorial hν hr0.le hr1 (m + 1)).mul_left r⁻¹
  have hg' : ∀ k : ℕ, ∀ lam ∈ Ioo a r, ‖g' k lam‖ ≤ u k := by
    intro k lam hlam; have hlam_pos : 0 < lam := lt_trans ha0 hlam.1; dsimp only [g', u]
    cases k with
    | zero => simp [zero_pow (Nat.succ_ne_zero m)]
    | succ j =>
      simp only [Nat.add_sub_cancel]
      have hord : 0 < ((j + 1 : ℕ) : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)]
      have hker_le := macdonaldKernel_le_gamma hord ht
      have hker_pos := macdonaldKernel_pos hord ht
      have hpow_le : lam ^ j ≤ r ^ j := pow_le_pow_left₀ hlam_pos.le hlam.2.le j
      rw [Real.norm_of_nonneg (by positivity)]
      have hfac : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
      calc (((j + 1 : ℕ) : ℝ) ^ m *
            (macdonaldKernel (((j + 1 : ℕ) : ℝ) + ν + 1) t * (((j + 1 : ℕ) : ℝ) * lam ^ j) /
              ((j + 1).factorial : ℝ)))
          ≤ (((j + 1 : ℕ) : ℝ) ^ m *
              (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * (((j + 1 : ℕ) : ℝ) * r ^ j) /
                ((j + 1).factorial : ℝ))) := by gcongr
        _ = r⁻¹ * (((j + 1 : ℕ) : ℝ) ^ (m + 1) *
              (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * r ^ (j + 1) / ((j + 1).factorial : ℝ))) := by
            rw [pow_succ r j, pow_succ (((j + 1 : ℕ) : ℝ)) m]; field_simp [hr0.ne', hfac]
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun lam ↦ L (∑' k : ℕ, g' k lam),
    ⟨Ioo a r, isOpen_Ioo.mem_nhds ⟨ha_lt, hr_gt⟩, fun lam hlam ↦
      (hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
        (fun k lam _ ↦ (hasDerivAt_macdonaldWeight_lam ν t lam k).const_mul _) hg' hlam
        (summable_pow_mul_macdonaldWeight hν ht (lt_trans ha0 hlam.1).le (lt_trans hlam.2 hr1) m)
        hlam).hasFDerivAt⟩,
    L.contDiff.contDiffAt.comp lam₀ (contDiffAt_zero.mpr ⟨Ioo a r,
      isOpen_Ioo.mem_nhds ⟨ha_lt, hr_gt⟩,
      continuousOn_tsum (fun k ↦ by dsimp only [g']; fun_prop) hu hg'⟩)⟩
private lemma contDiffAt_sqrt_of_pos {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 1 f x₀)
    (hpos : 0 < f x₀) : ContDiffAt ℝ 1 (fun x ↦ √(f x)) x₀ := by
  have hnhds : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x ∧ 0 < f x := by
    filter_upwards [hf.eventually (by simp : (1 : WithTop ℕ∞) ≠ ∞),
      continuousAt_const.eventually_lt hf.continuousAt hpos] with x h1 h2
    exact ⟨h1.differentiableAt_one, h2⟩
  obtain ⟨a, b, hmem, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun x ↦ L (deriv f x / (2 * √(f x))),
    ⟨Ioo a b, isOpen_Ioo.mem_nhds hmem, fun x hx ↦
      ((hab hx).1.hasDerivAt.sqrt (hab hx).2.ne').hasFDerivAt⟩,
    L.contDiff.contDiffAt.comp x₀
      ((hf.derivWithin (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).div
        (contDiffAt_const.mul ((Real.contDiffAt_sqrt hpos.ne').comp x₀ (hf.of_le (by norm_num))))
        (by positivity))⟩
private lemma contDiffAt_discreteInner_of_coeff_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) {P Q : ℝ → ℝ[X]} {d e : ℕ}
    (hP_deg : ∀ᶠ lam in 𝓝 lam₀, (P lam).natDegree ≤ d)
    (hQ_deg : ∀ᶠ lam in 𝓝 lam₀, (Q lam).natDegree ≤ e)
    (hP_c1 : ∀ i ≤ d, ContDiffAt ℝ 1 (fun lam ↦ (P lam).coeff i) lam₀)
    (hQ_c1 : ∀ j ≤ e, ContDiffAt ℝ 1 (fun lam ↦ (Q lam).coeff j) lam₀) :
    ContDiffAt ℝ 1 (fun lam ↦ discreteInner (macdonaldWeight ν t lam) (P lam) (Q lam)) lam₀ := by
  have hev : (fun lam ↦ discreteInner (macdonaldWeight ν t lam) (P lam) (Q lam)) =ᶠ[𝓝 lam₀]
      fun lam ↦ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (e + 1),
        (P lam).coeff i * (Q lam).coeff j *
          ∑' k : ℕ, (k : ℝ) ^ (i + j) * macdonaldWeight ν t lam k := by
    filter_upwards [eventually_isAdmissibleDiscreteWeight_macdonaldWeight_lam hν ht hlam0 hlam1,
      hP_deg, hQ_deg] with lam hws hPd hQe
    exact discreteInner_eq_sum_moments_of_natDegree_le hws hPd hQe
  refine (ContDiffAt.sum fun i hi ↦ ContDiffAt.sum fun j hj ↦ ?_).congr_of_eventuallyEq hev
  exact ((hP_c1 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).mul
    (hQ_c1 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).mul
      (contDiffAt_tsum_pow_mul_macdonaldWeight_lam hν ht hlam0 hlam1 (i + j))
private lemma contDiffAt_coeff_discreteMonicOrthoPoly_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) (n j : ℕ) :
    ContDiffAt ℝ 1 (fun lam ↦ (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n).coeff j)
      lam₀ := by
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    have hw0 := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
    rw [show (fun lam ↦ (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n).coeff j) =
        fun lam ↦ (X ^ n : ℝ[X]).coeff j - ∑ r ∈ (Finset.range n).attach,
          (discreteInner (macdonaldWeight ν t lam) (X ^ n)
              (discreteMonicOrthoPoly (macdonaldWeight ν t lam) r.1) /
            discreteInner (macdonaldWeight ν t lam)
              (discreteMonicOrthoPoly (macdonaldWeight ν t lam) r.1)
              (discreteMonicOrthoPoly (macdonaldWeight ν t lam) r.1)) *
          (discreteMonicOrthoPoly (macdonaldWeight ν t lam) r.1).coeff j by
      ext lam; rw [discreteMonicOrthoPoly_def, coeff_sub, ← Finset.sum_attach (Finset.range n)]
      simp_rw [← lcoeff_apply, map_sum, lcoeff_apply, coeff_C_mul]]
    refine contDiffAt_const.sub (ContDiffAt.sum fun r _ ↦ ?_)
    have hr : r.1 < n := Finset.mem_range.mp r.2
    have hdeg_r : ∀ᶠ lam in 𝓝 lam₀,
        (discreteMonicOrthoPoly (macdonaldWeight ν t lam) r.1).natDegree ≤ r.1 :=
      Eventually.of_forall fun lam ↦ le_of_eq (natDegree_discreteMonicOrthoPoly _ r.1)
    have hnum := contDiffAt_discreteInner_of_coeff_lam (d := n) (e := r.1) hν ht hlam0 hlam1
      (Eventually.of_forall fun _ ↦ natDegree_X_pow_le n) hdeg_r
      (fun _ _ ↦ contDiffAt_const) (fun k _ ↦ ih r.1 hr k)
    have hden := contDiffAt_discreteInner_of_coeff_lam (d := r.1) (e := r.1) hν ht hlam0 hlam1
      hdeg_r hdeg_r (fun k _ ↦ ih r.1 hr k) (fun k _ ↦ ih r.1 hr k)
    exact (hnum.div hden (discreteInner_discreteMonicOrthoPoly_self_pos hw0 r.1).ne').mul
      (ih r.1 hr j)
private lemma contDiffAt_coeff_macdonaldOrthoPoly_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) (n j : ℕ) :
    ContDiffAt ℝ 1 (fun lam ↦ (macdonaldOrthoPoly ν t lam n).coeff j) lam₀ := by
  have hw0 := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  have hpos0 := discreteInner_discreteMonicOrthoPoly_self_pos hw0 n
  have hdeg_n : ∀ᶠ lam in 𝓝 lam₀,
      (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n).natDegree ≤ n :=
    Eventually.of_forall fun lam ↦ le_of_eq (natDegree_discreteMonicOrthoPoly _ n)
  have hnorm_c1 := contDiffAt_discreteInner_of_coeff_lam (d := n) (e := n) hν ht hlam0 hlam1
    hdeg_n hdeg_n
    (fun i _ ↦ contDiffAt_coeff_discreteMonicOrthoPoly_lam hν ht hlam0 hlam1 n i)
    (fun i _ ↦ contDiffAt_coeff_discreteMonicOrthoPoly_lam hν ht hlam0 hlam1 n i)
  rw [show (fun lam ↦ (macdonaldOrthoPoly ν t lam n).coeff j) =
      fun lam ↦ (1 / √(discreteInner (macdonaldWeight ν t lam)
        (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n)
        (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n))) *
          (discreteMonicOrthoPoly (macdonaldWeight ν t lam) n).coeff j by
    ext lam; rw [macdonaldOrthoPoly_def, discreteOrthoPoly_def, coeff_C_mul]]
  exact (contDiffAt_const.div (contDiffAt_sqrt_of_pos hnorm_c1 hpos0)
    (Real.sqrt_pos.mpr hpos0).ne').mul
    (contDiffAt_coeff_discreteMonicOrthoPoly_lam hν ht hlam0 hlam1 n j)
private noncomputable def polyLamDeriv (ν t lam : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), C (deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).coeff j) lam) * X ^ j
private lemma natDegree_polyLamDeriv_le (ν t lam : ℝ) (n : ℕ) :
    (polyLamDeriv ν t lam n).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun _ hj ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
private lemma coeff_polyLamDeriv (ν t lam : ℝ) (n j : ℕ) :
    (polyLamDeriv ν t lam n).coeff j =
      if j ≤ n then deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).coeff j) lam else 0 := by
  dsimp only [polyLamDeriv]; rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
private lemma eval_polyLamDeriv_eq_deriv {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) (x : ℝ) :
    (polyLamDeriv ν t lam n).eval x =
      deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).eval x) lam := by
  rw [(hasDerivAt_eval_macdonaldOrthoPoly_lam hν ht hlam0 hlam1 n x).deriv]
  dsimp only [polyLamDeriv]; simp only [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_X_pow]
private lemma hasDerivAt_eval_poly_lam {P : ℝ → ℝ[X]} {D : ℕ} {lam x : ℝ}
    (hdeg : ∀ u : ℝ, (P u).natDegree ≤ D)
    (hcoeff : ∀ r ≤ D, ContDiffAt ℝ 1 (fun u ↦ (P u).coeff r) lam) :
    HasDerivAt (fun u ↦ (P u).eval x)
      (∑ r ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff r) lam * x ^ r) lam :=
  (HasDerivAt.fun_sum fun r hr ↦
    ((hcoeff r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))).differentiableAt one_ne_zero
      |>.hasDerivAt).mul_const _).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (P u).eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg u)) x)
private lemma discreteInner_orthoPoly_eq_div_of_natDegree_le {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} {Q : ℝ[X]} (hQ : Q.natDegree ≤ n) :
    discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n) Q =
      Q.coeff n / macdonaldLeadCoeff ν t lam n := by
  have hadm := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  have ha_ne := leadCoeff_ne_zero hν ht hlam0 hlam1 n
  let D : ℝ[X] := Q - C (Q.coeff n / macdonaldLeadCoeff ν t lam n) * macdonaldOrthoPoly ν t lam n
  have hD_orth : discreteInner (macdonaldWeight ν t lam) (macdonaldOrthoPoly ν t lam n) D = 0 := by
    rw [macdonaldOrthoPoly_def]; by_cases hD0 : D = 0
    · simp [hD0]
    · refine discreteInner_discreteOrthoPoly_of_natDegree_lt hadm ?_
      by_contra hge; push Not at hge; refine absurd (leadingCoeff_eq_zero.mp ?_) hD0
      change D.coeff D.natDegree = 0; dsimp only [D]; simp only [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq, macdonaldOrthoPoly_def, ← discreteLeadCoeff_def, ← macdonaldLeadCoeff_def,
          div_mul_cancel₀ _ ha_ne, sub_self]
      · have hD_deg : D.natDegree ≤ n := (natDegree_sub_le _ _).trans
            (max_le hQ ((natDegree_C_mul_le _ _).trans
              (by rw [natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 n])))
        omega
  dsimp only [D] at hD_orth
  rw [discreteInner_sub_right hadm, discreteInner_C_mul_right, macdonaldOrthoPoly_def,
    discreteInner_discreteOrthoPoly_self hadm n, ← macdonaldOrthoPoly_def, mul_one,
    sub_eq_zero] at hD_orth
  exact hD_orth
private lemma deriv_macdonaldOrthoPoly_mul_pow_eq_zero {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j < n) :
    ∑' k : ℕ, (deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).eval (k : ℝ)) lam * (k : ℝ) ^ j *
          macdonaldWeight ν t lam k +
        (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) ^ j *
          deriv (fun u ↦ macdonaldWeight ν t u k) lam) = 0 := by
  let P : ℝ → ℝ[X] := fun u ↦ macdonaldOrthoPoly ν t u n * X ^ j
  have hdeg : ∀ u : ℝ, (P u).natDegree ≤ n + j := fun u ↦ by
    dsimp only [P]; rw [macdonaldOrthoPoly_def]
    exact natDegree_mul_le.trans (add_le_add (natDegree_discreteOrthoPoly_le _ n)
      (natDegree_X_pow_le j))
  have hcoeff : ∀ r ≤ n + j, ContDiffAt ℝ 1 (fun u ↦ (P u).coeff r) lam := by
    intro r _
    rw [show (fun u ↦ (P u).coeff r) =
        fun u ↦ if j ≤ r then (macdonaldOrthoPoly ν t u n).coeff (r - j) else 0 by
      ext u; dsimp only [P]; rw [coeff_mul_X_pow']]
    split_ifs with hjr
    · exact contDiffAt_coeff_macdonaldOrthoPoly_lam hν ht hlam0 hlam1 n (r - j)
    · exact contDiffAt_const
  have hd := hasDerivAt_tsum_eval_mul_macdonaldWeight_lam hν ht hlam0 hlam1
    (P := P) (D := n + j) (Eventually.of_forall hdeg) hcoeff
  have hev_zero : (fun u ↦ ∑' k : ℕ, (P u).eval (k : ℝ) * macdonaldWeight ν t u k) =ᶠ[𝓝 lam]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_gt_nhds hlam0, eventually_lt_nhds hlam1] with u hu0 hu1
    have hadm := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hu0 hu1
    rw [← tsum_eval_discreteOrthoPoly_mul_weight_mul_pow_eq_zero hadm (n := n) hj]
    exact tsum_congr fun k ↦ by dsimp only [P]; simp [macdonaldOrthoPoly_def]; ring
  have hdz : ∑' k : ℕ, ((∑ j ∈ Finset.range (n + j + 1),
      deriv (fun u ↦ (P u).coeff j) lam * (k : ℝ) ^ j) * macdonaldWeight ν t lam k +
      (P lam).eval (k : ℝ) * (macdonaldKernel ((k : ℝ) + ν + 1) t *
        ((k : ℝ) * lam ^ (k - 1)) / (k.factorial : ℝ))) = 0 := by
    rw [← hd.deriv, hev_zero.deriv_eq, deriv_const]
  refine (tsum_congr fun k ↦ ?_).trans hdz
  have hd2 : HasDerivAt (fun u ↦ (P u).eval (k : ℝ))
      (deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).eval (k : ℝ)) lam * (k : ℝ) ^ j) lam := by
    rw [show (fun u ↦ (P u).eval (k : ℝ)) =
        fun u ↦ (macdonaldOrthoPoly ν t u n).eval (k : ℝ) * (k : ℝ) ^ j by
      ext u; dsimp only [P]; simp]
    exact ((hasDerivAt_eval_macdonaldOrthoPoly_lam hν ht hlam0 hlam1 n (k : ℝ)).differentiableAt
      |>.hasDerivAt).mul_const _
  rw [(hasDerivAt_eval_poly_lam hdeg hcoeff).unique hd2,
    (hasDerivAt_macdonaldWeight_lam ν t lam k).deriv]
  dsimp only [P]; simp only [eval_mul, eval_X_pow]
/-- Eq. `(3.1)`: `∑' k, (λ ∂_λ P_n(k) + A_n P_{n-1}(k)) ω_k k^j = 0` (`1 ≤ n`, `j < n`). -/
theorem tsum_lam_mul_deriv_macdonaldOrthoPoly_add_mul_pow_eq_zero {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hn : 1 ≤ n) (hj : j < n) :
    ∑' k : ℕ, (lam * deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).eval (k : ℝ)) lam +
        macdonaldRecA ν t lam n * (macdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ)) *
      macdonaldWeight ν t lam k * (k : ℝ) ^ j = 0 := by
  have hadm := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  have hmul_lam := congrArg (lam * ·)
    (deriv_macdonaldOrthoPoly_mul_pow_eq_zero hν ht hlam0 hlam1 hj)
  rw [mul_zero, ← tsum_mul_left,
    show (fun k : ℕ ↦ lam * (deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).eval (k : ℝ)) lam *
        (k : ℝ) ^ j * macdonaldWeight ν t lam k +
      (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) ^ j *
        deriv (fun u ↦ macdonaldWeight ν t u k) lam)) =
      fun k : ℕ ↦ (lam * deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).eval (k : ℝ)) lam *
          macdonaldWeight ν t lam k * (k : ℝ) ^ j) +
        ((macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) ^ (j + 1) *
          macdonaldWeight ν t lam k) by
      ext k; have hlam_w := lam_mul_deriv_macdonaldWeight_lam ν t lam k
      linear_combination (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) ^ j * hlam_w +
        (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldWeight ν t lam k *
          (pow_succ (k : ℝ) j).symm] at hmul_lam
  have hs1 : Summable (fun k : ℕ ↦ lam * deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).eval (k : ℝ))
      lam * macdonaldWeight ν t lam k * (k : ℝ) ^ j) :=
    summable_macdonald_poly_congr hν ht hlam0 hlam1 (C lam * polyLamDeriv ν t lam n * X ^ j)
      fun k ↦ by simp only [eval_mul, eval_C, eval_X_pow,
        eval_polyLamDeriv_eq_deriv hν ht hlam0 hlam1 n (k : ℝ)]; ring
  have hs2 : Summable (fun k : ℕ ↦ (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      (k : ℝ) ^ (j + 1) * macdonaldWeight ν t lam k) :=
    summable_macdonald_poly_congr hν ht hlam0 hlam1 (macdonaldOrthoPoly ν t lam n * X ^ (j + 1))
      fun k ↦ by simp only [eval_mul, eval_X_pow]
  have hs3 : Summable (fun k : ℕ ↦ macdonaldRecA ν t lam n *
      (macdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) * macdonaldWeight ν t lam k *
        (k : ℝ) ^ j) :=
    summable_macdonald_poly_congr hν ht hlam0 hlam1
      (C (macdonaldRecA ν t lam n) * macdonaldOrthoPoly ν t lam (n - 1) * X ^ j)
      fun k ↦ by simp only [eval_mul, eval_C, eval_X_pow]; ring
  rw [hs1.tsum_add hs2] at hmul_lam
  have hmom_rel : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      (k : ℝ) ^ (j + 1) * macdonaldWeight ν t lam k =
      ∑' k : ℕ, macdonaldRecA ν t lam n * (macdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
        macdonaldWeight ν t lam k * (k : ℝ) ^ j := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj1 | hj1
    · have h1 : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) ^ (j + 1) *
          macdonaldWeight ν t lam k = 0 := by
        simpa [macdonaldOrthoPoly_def, mul_right_comm] using
          tsum_eval_discreteOrthoPoly_mul_weight_mul_pow_eq_zero hadm hj1
      have h2 : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
          macdonaldWeight ν t lam k * (k : ℝ) ^ j = 0 := by
        simpa [macdonaldOrthoPoly_def] using
          tsum_eval_discreteOrthoPoly_mul_weight_mul_pow_eq_zero hadm (by omega : j < n - 1)
      rw [h1, show (fun k : ℕ ↦ macdonaldRecA ν t lam n *
          (macdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) * macdonaldWeight ν t lam k *
            (k : ℝ) ^ j) = fun k : ℕ ↦ macdonaldRecA ν t lam n *
          ((macdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) * macdonaldWeight ν t lam k *
            (k : ℝ) ^ j) by ext k; ring, tsum_mul_left, h2, mul_zero]
    · subst hj1
      have h2 : ∑' k : ℕ, (macdonaldOrthoPoly ν t lam j).eval (k : ℝ) *
          macdonaldWeight ν t lam k * (k : ℝ) ^ j = 1 / macdonaldLeadCoeff ν t lam j := by
        simpa [mul_right_comm] using tsum_eval_macdonaldOrthoPoly_mul_pow_self hν ht hlam0 hlam1 j
      rw [tsum_eval_macdonaldOrthoPoly_mul_pow_self hν ht hlam0 hlam1 (j + 1),
        show (fun k : ℕ ↦ macdonaldRecA ν t lam (j + 1) *
          (macdonaldOrthoPoly ν t lam (j + 1 - 1)).eval (k : ℝ) *
            macdonaldWeight ν t lam k * (k : ℝ) ^ j) =
          fun k : ℕ ↦ macdonaldRecA ν t lam (j + 1) * ((macdonaldOrthoPoly ν t lam j).eval (k : ℝ) *
            macdonaldWeight ν t lam k * (k : ℝ) ^ j) by ext k; rw [Nat.add_sub_cancel]; ring,
        tsum_mul_left, h2, macdonaldRecA_def, discreteRecA_succ, ← macdonaldLeadCoeff_def,
        ← macdonaldLeadCoeff_def]
      field_simp [leadCoeff_ne_zero hν ht hlam0 hlam1 j]
  rw [hmom_rel, ← hs1.tsum_add hs3] at hmul_lam
  rw [← hmul_lam]; exact tsum_congr fun k ↦ by ring
private lemma polyLamDeriv_rel {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    C lam * polyLamDeriv ν t lam n +
      C (macdonaldRecA ν t lam n) * macdonaldOrthoPoly ν t lam (n - 1) =
      C (lam * deriv (fun u ↦ macdonaldLeadCoeff ν t u n) lam / macdonaldLeadCoeff ν t lam n) *
        macdonaldOrthoPoly ν t lam n := by
  have hadm := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  let R : ℝ[X] := C lam * polyLamDeriv ν t lam n +
    C (macdonaldRecA ν t lam n) * macdonaldOrthoPoly ν t lam (n - 1)
  have hR_deg : R.natDegree ≤ n := (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_polyLamDeriv_le ν t lam n))
    ((natDegree_C_mul_le _ _).trans
      (by rw [natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 (n - 1)]; omega)))
  have hR_eq := eq_C_mul_discreteOrthoPoly_of_tsum_pow_eq_zero hadm hR_deg fun j hj ↦ by
    rw [← tsum_lam_mul_deriv_macdonaldOrthoPoly_add_mul_pow_eq_zero hν ht hlam0 hlam1 hn hj]
    exact tsum_congr fun k ↦ by
      dsimp only [R]; simp only [eval_add, eval_mul, eval_C,
        eval_polyLamDeriv_eq_deriv hν ht hlam0 hlam1 n (k : ℝ)]; ring
  have hR_coeff : R.coeff n = lam * deriv (fun u ↦ macdonaldLeadCoeff ν t u n) lam := by
    dsimp only [R]
    have h0 : (macdonaldOrthoPoly ν t lam (n - 1)).coeff n = 0 := coeff_eq_zero_of_natDegree_lt
      (by rw [natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 (n - 1)]; omega)
    simp only [coeff_add, coeff_C_mul, coeff_polyLamDeriv, le_refl, ↓reduceIte, h0, mul_zero,
      add_zero]
    congr 2; ext u; rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]
  rw [hR_coeff, ← macdonaldLeadCoeff_def, ← macdonaldOrthoPoly_def] at hR_eq; exact hR_eq
/-- Equation `(3.2)`: first-order $\lambda$-differential-difference equation
`λ ∂_λ P_n(x; t, λ) + A_n P_{n-1}(x; t, λ) = C_n P_n(x; t, λ)` for `1 ≤ n`. -/
theorem lam_mul_deriv_eval_macdonaldOrthoPoly_lam_add_eq_const_mul {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Cₙ : ℝ, ∀ x : ℝ, lam * deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).eval x) lam +
        macdonaldRecA ν t lam n * (macdonaldOrthoPoly ν t lam (n - 1)).eval x =
        Cₙ * (macdonaldOrthoPoly ν t lam n).eval x := by
  refine ⟨lam * deriv (fun u ↦ macdonaldLeadCoeff ν t u n) lam / macdonaldLeadCoeff ν t lam n,
    fun x ↦ ?_⟩
  have hev := congrArg (Polynomial.eval x) (polyLamDeriv_rel hν ht hlam0 hlam1 hn)
  simpa only [eval_add, eval_mul, eval_C, eval_polyLamDeriv_eq_deriv hν ht hlam0 hlam1 n x]
    using hev
/-- Equation `(3.3)`: differential-difference equation with leading coefficients
`λ a_n ∂_λ P_n(x; t, λ) + a_{n-1} P_{n-1}(x; t, λ) = λ (∂_λ a_n) P_n(x; t, λ)` for `1 ≤ n`. -/
theorem lam_mul_leadCoeff_mul_deriv_eval_lam_add {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    lam * macdonaldLeadCoeff ν t lam n * deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).eval x) lam +
      macdonaldLeadCoeff ν t lam (n - 1) * (macdonaldOrthoPoly ν t lam (n - 1)).eval x =
      lam * deriv (fun u ↦ macdonaldLeadCoeff ν t u n) lam *
        (macdonaldOrthoPoly ν t lam n).eval x := by
  have hev := congrArg (Polynomial.eval x) (polyLamDeriv_rel hν ht hlam0 hlam1 hn)
  simp only [eval_add, eval_mul, eval_C, eval_polyLamDeriv_eq_deriv hν ht hlam0 hlam1 n x,
    macdonaldRecA_def, discreteRecA_def, Nat.ne_of_gt hn, ↓reduceIte,
    ← macdonaldLeadCoeff_def] at hev
  field_simp [leadCoeff_ne_zero hν ht hlam0 hlam1 n] at hev ⊢; linarith
/-- Equation `(3.4)`: logarithmic $\lambda$-derivative representation of the diagonal recurrence
coefficient `B_n = -2 (λ / a_n) ∂_λ a_n`. -/
theorem macdonaldRecB_eq_neg_two_mul_lam_div_leadCoeff {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    macdonaldRecB ν t lam n = -2 * (lam / macdonaldLeadCoeff ν t lam n) *
        deriv (fun u ↦ macdonaldLeadCoeff ν t u n) lam := by
  have hadm := isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1
  let P : ℝ → ℝ[X] := fun u ↦ macdonaldOrthoPoly ν t u n * macdonaldOrthoPoly ν t u n
  have hdeg : ∀ u : ℝ, (P u).natDegree ≤ 2 * n := fun u ↦ by
    dsimp only [P]; rw [macdonaldOrthoPoly_def]
    exact natDegree_mul_le.trans (by
      have h := natDegree_discreteOrthoPoly_le (macdonaldWeight ν t u) n; omega)
  have hcoeff : ∀ r ≤ 2 * n, ContDiffAt ℝ 1 (fun u ↦ (P u).coeff r) lam := by
    intro r _
    rw [show (fun u ↦ (P u).coeff r) = fun u ↦ ∑ ij ∈ Finset.antidiagonal r,
        (macdonaldOrthoPoly ν t u n).coeff ij.1 * (macdonaldOrthoPoly ν t u n).coeff ij.2 by
      ext u; dsimp only [P]; rw [coeff_mul]]
    exact ContDiffAt.sum fun ij _ ↦
      (contDiffAt_coeff_macdonaldOrthoPoly_lam hν ht hlam0 hlam1 n ij.1).mul
        (contDiffAt_coeff_macdonaldOrthoPoly_lam hν ht hlam0 hlam1 n ij.2)
  have hd := hasDerivAt_tsum_eval_mul_macdonaldWeight_lam hν ht hlam0 hlam1
    (P := P) (D := 2 * n) (Eventually.of_forall hdeg) hcoeff
  have hev_one : (fun u ↦ ∑' k : ℕ, (P u).eval (k : ℝ) * macdonaldWeight ν t u k) =ᶠ[𝓝 lam]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_gt_nhds hlam0, eventually_lt_nhds hlam1] with u hu0 hu1
    have h1 := discreteInner_macdonaldOrthoPoly hν ht hu0 hu1 n n
    simp only [↓reduceIte, discreteInner_def] at h1
    rw [← h1]; exact tsum_congr fun k ↦ by dsimp only [P]; simp
  have hd_zero := hd.deriv
  rw [hev_one.deriv_eq, deriv_const] at hd_zero
  have hmul_lam := congrArg (lam * ·) hd_zero
  rw [mul_zero, ← tsum_mul_left, show (fun k : ℕ ↦
      lam * ((∑ j ∈ Finset.range (2 * n + 1), deriv (fun u ↦ (P u).coeff j) lam * (k : ℝ) ^ j) *
          macdonaldWeight ν t lam k +
        (P lam).eval (k : ℝ) * (macdonaldKernel ((k : ℝ) + ν + 1) t * ((k : ℝ) * lam ^ (k - 1)) /
            (k.factorial : ℝ)))) =
      fun k : ℕ ↦ (2 * lam * (polyLamDeriv ν t lam n).eval (k : ℝ) *
            (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldWeight ν t lam k) +
        ((k : ℝ) * ((macdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
            macdonaldWeight ν t lam k) by
      ext k
      have hd_eval := (hasDerivAt_eval_macdonaldOrthoPoly_lam hν ht hlam0 hlam1 n
        (k : ℝ)).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun u ↦ (P u).eval (k : ℝ))
          (2 * deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).eval (k : ℝ)) lam *
            (macdonaldOrthoPoly ν t lam n).eval (k : ℝ)) lam := by
        rw [show (fun u ↦ (P u).eval (k : ℝ)) = fun u ↦ (macdonaldOrthoPoly ν t u n).eval (k : ℝ) *
            (macdonaldOrthoPoly ν t u n).eval (k : ℝ) by ext u; dsimp only [P]; simp]
        exact (hd_eval.mul hd_eval).congr_deriv (by ring)
      rw [(hasDerivAt_eval_poly_lam hdeg hcoeff).unique hd2,
        eval_polyLamDeriv_eq_deriv hν ht hlam0 hlam1 n (k : ℝ)]
      have hw_deriv := lam_mul_deriv_macdonaldWeight_lam ν t lam k
      rw [(hasDerivAt_macdonaldWeight_lam ν t lam k).deriv] at hw_deriv
      dsimp only [P]; simp only [eval_mul]
      linear_combination ((macdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 * hw_deriv] at hmul_lam
  have hs1 : Summable (fun k : ℕ ↦ 2 * lam * (polyLamDeriv ν t lam n).eval (k : ℝ) *
      (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldWeight ν t lam k) :=
    summable_macdonald_poly_congr hν ht hlam0 hlam1
      (C (2 * lam) * polyLamDeriv ν t lam n * macdonaldOrthoPoly ν t lam n)
      fun k ↦ by simp only [eval_mul, eval_C]
  have hs2 : Summable (fun k : ℕ ↦ (k : ℝ) * ((macdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
      macdonaldWeight ν t lam k) :=
    summable_macdonald_poly_congr hν ht hlam0 hlam1
      (X * macdonaldOrthoPoly ν t lam n * macdonaldOrthoPoly ν t lam n)
      fun k ↦ by simp only [eval_mul, eval_X, sq]; ring
  have hinner_dP := discreteInner_orthoPoly_eq_div_of_natDegree_le hν ht hlam0 hlam1
    (natDegree_polyLamDeriv_le ν t lam n)
  rw [show (polyLamDeriv ν t lam n).coeff n = deriv (fun u ↦ macdonaldLeadCoeff ν t u n) lam by
      simp only [coeff_polyLamDeriv, le_refl, ↓reduceIte]
      congr 1; ext u; rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def]]
    at hinner_dP
  rw [hs1.tsum_add hs2, show ∑' k : ℕ, 2 * lam * (polyLamDeriv ν t lam n).eval (k : ℝ) *
        (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldWeight ν t lam k =
      2 * lam * (deriv (fun u ↦ macdonaldLeadCoeff ν t u n) lam / macdonaldLeadCoeff ν t lam n) by
      rw [show (fun k : ℕ ↦ 2 * lam * (polyLamDeriv ν t lam n).eval (k : ℝ) *
          (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * macdonaldWeight ν t lam k) =
          fun k : ℕ ↦ (2 * lam) * ((macdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
            (polyLamDeriv ν t lam n).eval (k : ℝ) * macdonaldWeight ν t lam k) by ext k; ring,
        tsum_mul_left, ← discreteInner_def, hinner_dP],
    show ∑' k : ℕ, (k : ℝ) * ((macdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
        macdonaldWeight ν t lam k = macdonaldRecB ν t lam n by
      rw [macdonaldRecB_def, macdonaldOrthoPoly_def]
      exact tsum_mul_sq_eval_discreteOrthoPoly hadm n] at hmul_lam
  field_simp [leadCoeff_ne_zero hν ht hlam0 hlam1 n] at hmul_lam ⊢; linarith
private lemma polyLamDeriv_eq_rec {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    C lam * polyLamDeriv ν t lam n +
      C (macdonaldRecA ν t lam n) * macdonaldOrthoPoly ν t lam (n - 1) =
      C (-(macdonaldRecB ν t lam n / 2)) * macdonaldOrthoPoly ν t lam n := by
  have ha_ne := leadCoeff_ne_zero hν ht hlam0 hlam1 n
  have hcoef : -(macdonaldRecB ν t lam n / 2) =
      lam * deriv (fun u ↦ macdonaldLeadCoeff ν t u n) lam / macdonaldLeadCoeff ν t lam n := by
    rw [macdonaldRecB_eq_neg_two_mul_lam_div_leadCoeff hν ht hlam0 hlam1 n]; field_simp [ha_ne]
  cases n with
  | zero =>
    rw [macdonaldRecA_def, discreteRecA_zero, map_zero, zero_mul, add_zero, hcoef]
    ext j; simp only [coeff_C_mul, coeff_polyLamDeriv, nonpos_iff_eq_zero]
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [↓reduceIte]
      rw [show deriv (fun u ↦ (macdonaldOrthoPoly ν t u 0).coeff 0) lam =
          deriv (fun u ↦ macdonaldLeadCoeff ν t u 0) lam by
            congr 1; ext u; rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def,
              ← macdonaldOrthoPoly_def],
        show (macdonaldOrthoPoly ν t lam 0).coeff 0 = macdonaldLeadCoeff ν t lam 0 by
            rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def, ← macdonaldOrthoPoly_def]]
      field_simp [ha_ne]
    · simp only [hj, ↓reduceIte, coeff_eq_zero_of_natDegree_lt
        (by rw [natDegree_macdonaldOrthoPoly hν ht hlam0 hlam1 0]; exact Nat.pos_of_ne_zero hj),
        mul_zero]
  | succ m => rw [hcoef]; exact polyLamDeriv_rel hν ht hlam0 hlam1 (Nat.succ_pos m)
/-- Eq. `(3.5)`: `λ ∂_λ P_n(x; t, λ) + A_n P_{n-1}(x; t, λ) = -(B_n / 2) P_n(x; t, λ)`. -/
theorem lam_mul_deriv_eval_macdonaldOrthoPoly_lam_add {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) (x : ℝ) :
    lam * deriv (fun u ↦ (macdonaldOrthoPoly ν t u n).eval x) lam +
      macdonaldRecA ν t lam n * (macdonaldOrthoPoly ν t lam (n - 1)).eval x =
      -(macdonaldRecB ν t lam n / 2) * (macdonaldOrthoPoly ν t lam n).eval x := by
  have hev := congrArg (Polynomial.eval x) (polyLamDeriv_eq_rec hν ht hlam0 hlam1 n)
  simpa only [eval_add, eval_mul, eval_C, eval_polyLamDeriv_eq_deriv hν ht hlam0 hlam1 n x]
    using hev

/-! ### Classical Toda system in $\lambda$ `(3.6)`–`(3.9)` and Source Discrepancies
`(3.10)`–`(3.12)` -/
/-- Equation `(3.7)`: `A_n^2 + λ ∂_λ (b_n / a_n) = 0`. -/
theorem macdonaldRecA_sq_add_lam_mul_deriv_sublead_div_lead {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    macdonaldRecA ν t lam n ^ 2 +
      lam * deriv (fun u ↦ macdonaldSubleadCoeff ν t u n / macdonaldLeadCoeff ν t u n) lam = 0 := by
  have ha_ne := leadCoeff_ne_zero hν ht hlam0 hlam1 n
  rw [show (fun u ↦ macdonaldSubleadCoeff ν t u n / macdonaldLeadCoeff ν t u n) =
        (fun u ↦ macdonaldSubleadCoeff ν t u n) / (fun u ↦ macdonaldLeadCoeff ν t u n) from rfl,
    ((differentiableAt_macdonaldSubleadCoeff_lam hν ht hlam0 hlam1 n).hasDerivAt.div
      (differentiableAt_macdonaldLeadCoeff_lam hν ht hlam0 hlam1 n).hasDerivAt ha_ne).deriv]
  cases n with
  | zero =>
    rw [macdonaldRecA_def, discreteRecA_zero, macdonaldSubleadCoeff_def,
      discreteSubleadCoeff_zero, show deriv (fun u ↦ macdonaldSubleadCoeff ν t u 0) lam = 0 by
        rw [show (fun u ↦ macdonaldSubleadCoeff ν t u 0) = fun _ ↦ (0 : ℝ) by
          ext u; rw [macdonaldSubleadCoeff_def, discreteSubleadCoeff_zero], deriv_const]]; ring
  | succ m =>
    have hc := congrArg (fun R : ℝ[X] ↦ R.coeff m) (polyLamDeriv_eq_rec hν ht hlam0 hlam1 (m + 1))
    simp only [coeff_add, coeff_C_mul, coeff_polyLamDeriv, Nat.le_succ m, ↓reduceIte,
      Nat.add_sub_cancel, macdonaldRecA_def, discreteRecA_succ] at hc
    rw [show (macdonaldOrthoPoly ν t lam (m + 1)).coeff m = macdonaldSubleadCoeff ν t lam (m + 1) by
          rw [macdonaldSubleadCoeff_def, discreteSubleadCoeff_succ, macdonaldOrthoPoly_def],
        show (macdonaldOrthoPoly ν t lam m).coeff m = macdonaldLeadCoeff ν t lam m by
          rw [macdonaldLeadCoeff_def, discreteLeadCoeff_def, macdonaldOrthoPoly_def],
        show deriv (fun u ↦ (macdonaldOrthoPoly ν t u (m + 1)).coeff m) lam =
          deriv (fun u ↦ macdonaldSubleadCoeff ν t u (m + 1)) lam by
          congr 1; ext u; rw [macdonaldSubleadCoeff_def, discreteSubleadCoeff_succ,
            macdonaldOrthoPoly_def],
        macdonaldRecB_eq_neg_two_mul_lam_div_leadCoeff hν ht hlam0 hlam1 (m + 1)] at hc
    rw [macdonaldRecA_def, discreteRecA_succ]
    rw [← macdonaldLeadCoeff_def, ← macdonaldLeadCoeff_def] at hc ⊢
    field_simp [ha_ne] at hc ⊢; linarith
/-- Equation `(3.6)`: `A_{n+1}^2 + A_n^2 + λ ∂_λ (b_n / a_n + b_{n+1} / a_{n+1}) = 0`. -/
theorem macdonaldRecA_succ_sq_add_sq_add_lam_mul_deriv {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    macdonaldRecA ν t lam (n + 1) ^ 2 + macdonaldRecA ν t lam n ^ 2 +
      lam * deriv (fun u ↦ macdonaldSubleadCoeff ν t u n / macdonaldLeadCoeff ν t u n +
        macdonaldSubleadCoeff ν t u (n + 1) / macdonaldLeadCoeff ν t u (n + 1)) lam = 0 := by
  have hd : ∀ k, DifferentiableAt ℝ
      (fun u ↦ macdonaldSubleadCoeff ν t u k / macdonaldLeadCoeff ν t u k) lam := fun k ↦
    (differentiableAt_macdonaldSubleadCoeff_lam hν ht hlam0 hlam1 k).div
      (differentiableAt_macdonaldLeadCoeff_lam hν ht hlam0 hlam1 k)
      (leadCoeff_ne_zero hν ht hlam0 hlam1 k)
  rw [deriv_fun_add (hd n) (hd (n + 1))]
  linear_combination macdonaldRecA_sq_add_lam_mul_deriv_sublead_div_lead hν ht hlam0 hlam1 n +
    macdonaldRecA_sq_add_lam_mul_deriv_sublead_div_lead hν ht hlam0 hlam1 (n + 1)
/-- Equation `(3.8)`: Toda diagonal evolution `λ ∂_λ B_n = A_{n+1}^2 - A_n^2`. -/
theorem lam_mul_deriv_macdonaldRecB_lam {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    lam * deriv (fun u ↦ macdonaldRecB ν t u n) lam =
      macdonaldRecA ν t lam (n + 1) ^ 2 - macdonaldRecA ν t lam n ^ 2 := by
  have hd : ∀ k, DifferentiableAt ℝ
      (fun u ↦ macdonaldSubleadCoeff ν t u k / macdonaldLeadCoeff ν t u k) lam := fun k ↦
    (differentiableAt_macdonaldSubleadCoeff_lam hν ht hlam0 hlam1 k).div
      (differentiableAt_macdonaldLeadCoeff_lam hν ht hlam0 hlam1 k)
      (leadCoeff_ne_zero hν ht hlam0 hlam1 k)
  rw [show (fun u ↦ macdonaldRecB ν t u n) =
      fun u ↦ macdonaldSubleadCoeff ν t u n / macdonaldLeadCoeff ν t u n -
        macdonaldSubleadCoeff ν t u (n + 1) / macdonaldLeadCoeff ν t u (n + 1) by
    ext u; rw [macdonaldRecB_def, discreteRecB_def, macdonaldSubleadCoeff_def,
      macdonaldLeadCoeff_def, macdonaldSubleadCoeff_def, macdonaldLeadCoeff_def],
    deriv_fun_sub (hd n) (hd (n + 1))]
  linear_combination macdonaldRecA_sq_add_lam_mul_deriv_sublead_div_lead hν ht hlam0 hlam1 n -
    macdonaldRecA_sq_add_lam_mul_deriv_sublead_div_lead hν ht hlam0 hlam1 (n + 1)
/-- Eq. `(3.9)`: Toda off-diagonal evolution `λ ∂_λ (A_n^2) = A_n^2 (B_n - B_{n-1})` (`1 ≤ n`). -/
theorem lam_mul_deriv_macdonaldRecA_sq_lam {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    lam * deriv (fun u ↦ macdonaldRecA ν t u n ^ 2) lam = macdonaldRecA ν t lam n ^ 2 *
        (macdonaldRecB ν t lam n - macdonaldRecB ν t lam (n - 1)) := by
  have ha0_ne := leadCoeff_ne_zero hν ht hlam0 hlam1 (n - 1)
  have ha1_ne := leadCoeff_ne_zero hν ht hlam0 hlam1 n
  have hd_sq := (((differentiableAt_macdonaldLeadCoeff_lam hν ht hlam0 hlam1 (n - 1)).hasDerivAt.div
    (differentiableAt_macdonaldLeadCoeff_lam hν ht hlam0 hlam1 n).hasDerivAt ha1_ne).pow 2).deriv
  dsimp [Pi.pow_apply, Pi.div_apply] at hd_sq
  rw [show (fun u ↦ macdonaldRecA ν t u n ^ 2) =
      ((fun u ↦ macdonaldLeadCoeff ν t u (n - 1)) / (fun u ↦ macdonaldLeadCoeff ν t u n)) ^ 2 by
    ext u; rw [Pi.pow_apply, Pi.div_apply, macdonaldRecA_def, discreteRecA_def,
      ite_eq_right (Nat.ne_of_gt hn), macdonaldLeadCoeff_def, macdonaldLeadCoeff_def], hd_sq,
    macdonaldRecB_eq_neg_two_mul_lam_div_leadCoeff hν ht hlam0 hlam1 n,
    macdonaldRecB_eq_neg_two_mul_lam_div_leadCoeff hν ht hlam0 hlam1 (n - 1),
    macdonaldRecA_def, discreteRecA_def, ite_eq_right (Nat.ne_of_gt hn),
    ← macdonaldLeadCoeff_def, ← macdonaldLeadCoeff_def]
  simp only [pow_one]; field_simp [ha0_ne, ha1_ne]; ring

/-! ### Source discrepancy disproofs for Eqs. `(3.10)`–`(3.12)` -/

section Errata310To312
private lemma geom_quarter_weight_eq (k : ℕ) : macdonaldWeight 0 0 (1 / 4) k = (1 / 4 : ℝ) ^ k := by
  rw [macdonaldWeight_zero_time (by norm_num : (-1 : ℝ) < 0),
    show Gamma ((k : ℝ) + 0 + 1) = (k.factorial : ℝ) by
      rw [add_zero, add_comm, show (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring, Gamma_nat_eq_factorial]]
  field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
private lemma geom_quarter_moment_succ (m : ℕ) :
    ∑' k : ℕ, (k : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ k = (1 / 3 : ℝ) * ∑ j ∈ Finset.range (m + 1),
        ((m + 1).choose j : ℝ) * ∑' k : ℕ, (k : ℝ) ^ j * (1 / 4 : ℝ) ^ k := by
  have hs : ∀ j : ℕ, Summable (fun k : ℕ ↦ (k : ℝ) ^ j * (1 / 4 : ℝ) ^ k) := fun j ↦ by
    simpa only [geom_quarter_weight_eq] using summable_pow_mul_macdonaldWeight
      (by norm_num : (-1 : ℝ) < 0) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1) j
  have hshift := (hs (m + 1)).tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), zero_mul, zero_add] at hshift
  have htot : ∑' k : ℕ, (k : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ k =
      (1 / 4 : ℝ) * ((∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ℝ) *
        ∑' k : ℕ, (k : ℝ) ^ j * (1 / 4 : ℝ) ^ k) +
      ∑' k : ℕ, (k : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ k) := by
    calc ∑' k : ℕ, (k : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ k
        = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ (k + 1) := hshift
      _ = (1 / 4 : ℝ) * ∑' k : ℕ, ∑ j ∈ Finset.range (m + 2),
            ((m + 1).choose j : ℝ) * ((k : ℝ) ^ j * (1 / 4 : ℝ) ^ k) := by
          rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
          push_cast; rw [add_pow, pow_succ', Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one]; ring
      _ = _ := by
          rw [Summable.tsum_finsetSum fun j _ ↦ (hs j).mul_left _,
            Finset.sum_range_succ, Nat.choose_self, Nat.cast_one]
          simp only [tsum_mul_left, one_mul]
  have hmul4 : 4 * ∑' k : ℕ, (k : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ k =
      (∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ℝ) *
        ∑' k : ℕ, (k : ℝ) ^ j * (1 / 4 : ℝ) ^ k) +
      ∑' k : ℕ, (k : ℝ) ^ (m + 1) * (1 / 4 : ℝ) ^ k := by
    have h4 := congrArg (4 * ·) htot; linarith
  linarith
private lemma geom_quarter_moments_0_to_5 :
    (∑' k : ℕ, (1 / 4 : ℝ) ^ k = 4 / 3) ∧
    (∑' k : ℕ, (k : ℝ) * (1 / 4 : ℝ) ^ k = 4 / 9) ∧
    (∑' k : ℕ, (k : ℝ) ^ 2 * (1 / 4 : ℝ) ^ k = 20 / 27) ∧
    (∑' k : ℕ, (k : ℝ) ^ 3 * (1 / 4 : ℝ) ^ k = 44 / 27) ∧
    (∑' k : ℕ, (k : ℝ) ^ 4 * (1 / 4 : ℝ) ^ k = 380 / 81) ∧
    (∑' k : ℕ, (k : ℝ) ^ 5 * (1 / 4 : ℝ) ^ k = 4108 / 243) := by
  have hm0 : ∑' k : ℕ, (1 / 4 : ℝ) ^ k = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hm0' : ∑' k : ℕ, (k : ℝ) ^ 0 * (1 / 4 : ℝ) ^ k = 4 / 3 := by simpa using hm0
  have hm1 : ∑' k : ℕ, (k : ℝ) * (1 / 4 : ℝ) ^ k = 4 / 9 := by
    have h := geom_quarter_moment_succ 0
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hm0'] at h; norm_num at h
    exact h
  have hm1' : ∑' k : ℕ, (k : ℝ) ^ 1 * (1 / 4 : ℝ) ^ k = 4 / 9 := by simpa using hm1
  have hm2 : ∑' k : ℕ, (k : ℝ) ^ 2 * (1 / 4 : ℝ) ^ k = 20 / 27 := by
    have h := geom_quarter_moment_succ 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hm0', hm1'] at h
    norm_num at h; exact h
  have hm3 : ∑' k : ℕ, (k : ℝ) ^ 3 * (1 / 4 : ℝ) ^ k = 44 / 27 := by
    have h := geom_quarter_moment_succ 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hm0', hm1', hm2] at h
    norm_num at h; exact h
  have hm4 : ∑' k : ℕ, (k : ℝ) ^ 4 * (1 / 4 : ℝ) ^ k = 380 / 81 := by
    have h := geom_quarter_moment_succ 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hm0', hm1', hm2, hm3,
      show Nat.choose 4 2 = 6 by decide] at h; norm_num at h; exact h
  have hm5 : ∑' k : ℕ, (k : ℝ) ^ 5 * (1 / 4 : ℝ) ^ k = 4108 / 243 := by
    have h := geom_quarter_moment_succ 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hm0', hm1', hm2, hm3, hm4,
      show Nat.choose 5 2 = 10 by decide, show Nat.choose 5 3 = 10 by decide] at h
    norm_num at h; exact h
  exact ⟨hm0, hm1, hm2, hm3, hm4, hm5⟩
private lemma geom_quarter_inner_mul (P Q : ℝ[X]) (hP : P.natDegree ≤ 3) (hQ : Q.natDegree ≤ 2) :
    discreteInner (macdonaldWeight 0 0 (1 / 4)) P Q =
      (P * Q).coeff 0 * (4 / 3) + (P * Q).coeff 1 * (4 / 9) +
      (P * Q).coeff 2 * (20 / 27) + (P * Q).coeff 3 * (44 / 27) +
      (P * Q).coeff 4 * (380 / 81) + (P * Q).coeff 5 * (4108 / 243) := by
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5⟩ := geom_quarter_moments_0_to_5
  have hPQ : (P * Q).natDegree ≤ 5 := natDegree_mul_le.trans (by omega)
  rw [show discreteInner (macdonaldWeight 0 0 (1 / 4)) P Q =
      ∑' k : ℕ, (P * Q).eval (k : ℝ) * (1 / 4 : ℝ) ^ k by
    rw [discreteInner_def]; exact tsum_congr fun k ↦ by rw [geom_quarter_weight_eq, eval_mul]]
  simp_rw [(P * Q).eval_eq_sum_range' (Nat.lt_succ_of_le hPQ), Finset.sum_mul, mul_assoc]
  rw [Summable.tsum_finsetSum fun i _ ↦ by
    have hs := summable_pow_mul_macdonaldWeight (by norm_num : (-1 : ℝ) < 0) le_rfl
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1) i
    simp_rw [geom_quarter_weight_eq] at hs; exact hs.mul_left _]
  simp only [tsum_mul_left, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show (∑' k : ℕ, (k : ℝ) ^ 0 * (1 / 4 : ℝ) ^ k) = 4 / 3 by simpa using hm0,
    show (∑' k : ℕ, (k : ℝ) ^ 1 * (1 / 4 : ℝ) ^ k) = 4 / 9 by simpa using hm1,
    hm2, hm3, hm4, hm5]
private lemma geom_quarter_data :
    macdonaldLeadCoeff 0 0 (1 / 4) 0 ^ 2 = 3 / 4 ∧
    macdonaldLeadCoeff 0 0 (1 / 4) 1 ^ 2 = 27 / 16 ∧
    macdonaldSubleadCoeff 0 0 (1 / 4) 1 / macdonaldLeadCoeff 0 0 (1 / 4) 1 = -1 / 3 ∧
    macdonaldRecA 0 0 (1 / 4) 1 ^ 2 = 4 / 9 ∧
    macdonaldRecA 0 0 (1 / 4) 2 ^ 2 = 16 / 9 ∧
    macdonaldRecB 0 0 (1 / 4) 0 = 1 / 3 ∧
    macdonaldRecB 0 0 (1 / 4) 1 = 2 ∧
    macdonaldRecB 0 0 (1 / 4) 2 = 11 / 3 := by
  have hadm := isAdmissibleDiscreteWeight_macdonaldWeight (by norm_num : (-1 : ℝ) < 0)
    le_rfl (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
  let w : ℕ → ℝ := macdonaldWeight 0 0 (1 / 4)
  let M : ℕ → ℝ[X] := discreteMonicOrthoPoly w
  have hM0_norm : discreteInner w (M 0) (M 0) = 4 / 3 := by
    dsimp only [M]; rw [discreteMonicOrthoPoly_zero, geom_quarter_inner_mul 1 1 (by simp) (by simp)]
    simp only [mul_one, coeff_one]; norm_num
  have ha0_sq : macdonaldLeadCoeff 0 0 (1 / 4) 0 ^ 2 = 3 / 4 := by
    rw [macdonaldLeadCoeff_def, discreteLeadCoeff_eq_one_div_sqrt, hM0_norm, div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hM1_eq : M 1 = X - C (1 / 3 : ℝ) := by
    dsimp only [M]; rw [discreteMonicOrthoPoly_def, Finset.sum_range_one, hM0_norm,
      discreteMonicOrthoPoly_zero, geom_quarter_inner_mul (X ^ 1) 1 (by simp) (by simp)]
    simp only [mul_one, pow_one, coeff_X]; norm_num
  have hM1_norm : discreteInner w (M 1) (M 1) = 16 / 27 := by
    have h1 : M 1 * M 1 = X ^ 2 - C (2 / 3 : ℝ) * X + C (1 / 9 : ℝ) := by
      have hc1 : C (2 / 3 : ℝ) = C 2 * C (1 / 3 : ℝ) := by rw [← C_mul]; norm_num
      have hc2 : C (1 / 9 : ℝ) = C (1 / 3 : ℝ) * C (1 / 3 : ℝ) := by rw [← C_mul]; norm_num
      rw [hM1_eq, hc1, hc2]; simp only [C_ofNat]; ring
    have hd1 : (M 1).natDegree ≤ 3 := by rw [hM1_eq]; compute_degree!
    have hd1' : (M 1).natDegree ≤ 2 := by rw [hM1_eq]; compute_degree!
    rw [geom_quarter_inner_mul _ _ hd1 hd1', h1]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have ha1_sq : macdonaldLeadCoeff 0 0 (1 / 4) 1 ^ 2 = 27 / 16 := by
    rw [macdonaldLeadCoeff_def, discreteLeadCoeff_eq_one_div_sqrt, hM1_norm, div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hb1_div_a1 :
      macdonaldSubleadCoeff 0 0 (1 / 4) 1 / macdonaldLeadCoeff 0 0 (1 / 4) 1 = -1 / 3 := by
    rw [show macdonaldSubleadCoeff 0 0 (1 / 4) 1 = macdonaldLeadCoeff 0 0 (1 / 4) 1 * (-1 / 3) by
          rw [macdonaldSubleadCoeff_def, discreteSubleadCoeff_succ,
            discreteOrthoPoly_eq_C_leadCoeff_mul, ← macdonaldLeadCoeff_def,
            show discreteMonicOrthoPoly w 1 = M 1 from rfl, hM1_eq]; simp; ring,
        mul_div_cancel_left₀ _
          (leadCoeff_ne_zero (by norm_num) le_rfl (by norm_num) (by norm_num) 1)]
  have hB0 : macdonaldRecB 0 0 (1 / 4) 0 = 1 / 3 := by
    rw [macdonaldRecB_def, discreteRecB_def, discreteSubleadCoeff_zero, zero_div, zero_sub,
      ← macdonaldSubleadCoeff_def, ← macdonaldLeadCoeff_def, hb1_div_a1]; norm_num
  have hA1_sq : macdonaldRecA 0 0 (1 / 4) 1 ^ 2 = 4 / 9 := by
    rw [macdonaldRecA_def, discreteRecA_succ, ← macdonaldLeadCoeff_def, ← macdonaldLeadCoeff_def,
      div_pow, ha0_sq, ha1_sq]; norm_num
  have hM2_eq : M 2 = X ^ 2 - C (7 / 3 : ℝ) * X + C (2 / 9 : ℝ) := by
    dsimp only [M]; rw [discreteMonicOrthoPoly_def, Finset.sum_range_succ, Finset.sum_range_one]
    rw [show discreteMonicOrthoPoly w 0 = M 0 from rfl,
      show discreteMonicOrthoPoly w 1 = M 1 from rfl, hM0_norm, hM1_norm, hM1_eq]
    have hp1 : (X : ℝ[X]) ^ 2 * (X - C (1 / 3 : ℝ)) = X ^ 3 - C (1 / 3 : ℝ) * X ^ 2 := by ring
    dsimp only [M]; rw [discreteMonicOrthoPoly_zero,
      geom_quarter_inner_mul (X ^ 2) 1 (by simp) (by simp),
      geom_quarter_inner_mul (X ^ 2) (X - C (1 / 3 : ℝ)) (by simp) (by compute_degree!), hp1]
    have hc59 : C (7 / 9 : ℝ) = C (5 / 9 : ℝ) + C (2 / 9 : ℝ) := by rw [← C_add]; norm_num
    simp only [mul_one, coeff_sub, coeff_C_mul, coeff_X_pow]; norm_num
    rw [mul_sub, ← C_mul]; norm_num; rw [hc59]; ring
  have hM2_norm : discreteInner w (M 2) (M 2) = 256 / 243 := by
    have h2 : M 2 * M 2 = X ^ 4 - C (14 / 3 : ℝ) * X ^ 3 + C (53 / 9 : ℝ) * X ^ 2 -
        C (28 / 27 : ℝ) * X + C (4 / 81 : ℝ) := by
      have hc1 : C (14 / 3 : ℝ) = C 2 * C (7 / 3 : ℝ) := by rw [← C_mul]; norm_num
      have hc2 : C (53 / 9 : ℝ) = C (7 / 3 : ℝ) * C (7 / 3 : ℝ) + C 2 * C (2 / 9 : ℝ) := by
        rw [← C_mul, ← C_mul, ← C_add]; norm_num
      have hc3 : C (28 / 27 : ℝ) = C 2 * C (7 / 3 : ℝ) * C (2 / 9 : ℝ) := by
        rw [← C_mul, ← C_mul]; norm_num
      have hc4 : C (4 / 81 : ℝ) = C (2 / 9 : ℝ) * C (2 / 9 : ℝ) := by rw [← C_mul]; norm_num
      rw [hM2_eq, hc1, hc2, hc3, hc4]; simp only [C_ofNat]; ring
    have hd2 : (M 2).natDegree ≤ 3 := by rw [hM2_eq]; compute_degree!
    have hd2' : (M 2).natDegree ≤ 2 := by rw [hM2_eq]; compute_degree!
    rw [geom_quarter_inner_mul _ _ hd2 hd2', h2]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have ha2_sq : macdonaldLeadCoeff 0 0 (1 / 4) 2 ^ 2 = 243 / 256 := by
    rw [macdonaldLeadCoeff_def, discreteLeadCoeff_eq_one_div_sqrt, hM2_norm, div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  have hA2_sq : macdonaldRecA 0 0 (1 / 4) 2 ^ 2 = 16 / 9 := by
    rw [macdonaldRecA_def, discreteRecA_succ, ← macdonaldLeadCoeff_def, ← macdonaldLeadCoeff_def,
      div_pow, ha1_sq, ha2_sq]; norm_num
  have hb2_div_a2 :
      macdonaldSubleadCoeff 0 0 (1 / 4) 2 / macdonaldLeadCoeff 0 0 (1 / 4) 2 = -7 / 3 := by
    rw [show macdonaldSubleadCoeff 0 0 (1 / 4) 2 = macdonaldLeadCoeff 0 0 (1 / 4) 2 * (-7 / 3) by
          rw [macdonaldSubleadCoeff_def, discreteSubleadCoeff_succ,
            discreteOrthoPoly_eq_C_leadCoeff_mul, ← macdonaldLeadCoeff_def,
            show discreteMonicOrthoPoly w 2 = M 2 from rfl, hM2_eq]; simp; ring,
        mul_div_cancel_left₀ _
          (leadCoeff_ne_zero (by norm_num) le_rfl (by norm_num) (by norm_num) 2)]
  have hB1 : macdonaldRecB 0 0 (1 / 4) 1 = 2 := by
    rw [macdonaldRecB_def, discreteRecB_def, ← macdonaldSubleadCoeff_def, ← macdonaldLeadCoeff_def,
      ← macdonaldSubleadCoeff_def, ← macdonaldLeadCoeff_def, hb1_div_a1, hb2_div_a2]; norm_num
  have hB2 : macdonaldRecB 0 0 (1 / 4) 2 = 11 / 3 := by
    have h3 : (X * M 2) * M 2 = X ^ 5 - C (14 / 3 : ℝ) * X ^ 4 + C (53 / 9 : ℝ) * X ^ 3 -
        C (28 / 27 : ℝ) * X ^ 2 + C (4 / 81 : ℝ) * X := by
      have hc1 : C (14 / 3 : ℝ) = C 2 * C (7 / 3 : ℝ) := by rw [← C_mul]; norm_num
      have hc2 : C (53 / 9 : ℝ) = C (7 / 3 : ℝ) * C (7 / 3 : ℝ) + C 2 * C (2 / 9 : ℝ) := by
        rw [← C_mul, ← C_mul, ← C_add]; norm_num
      have hc3 : C (28 / 27 : ℝ) = C 2 * C (7 / 3 : ℝ) * C (2 / 9 : ℝ) := by
        rw [← C_mul, ← C_mul]; norm_num
      have hc4 : C (4 / 81 : ℝ) = C (2 / 9 : ℝ) * C (2 / 9 : ℝ) := by rw [← C_mul]; norm_num
      rw [hM2_eq, hc1, hc2, hc3, hc4]; simp only [C_ofNat]; ring
    have hd3 : (X * M 2).natDegree ≤ 3 := by rw [hM2_eq]; compute_degree!
    have hd2' : (M 2).natDegree ≤ 2 := by rw [hM2_eq]; compute_degree!
    rw [macdonaldRecB_def, ← discreteInner_X_mul_self hadm 2,
      discreteOrthoPoly_eq_C_leadCoeff_mul _ 2, mul_left_comm X, discreteInner_C_mul_left,
      discreteInner_C_mul_right, ← macdonaldLeadCoeff_def,
      show discreteMonicOrthoPoly w 2 = M 2 from rfl, geom_quarter_inner_mul _ _ hd3 hd2', h3]
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X]
    rw [← mul_assoc, ← sq, ha2_sq]; norm_num
  exact ⟨ha0_sq, ha1_sq, hb1_div_a1, hA1_sq, hA2_sq, hB0, hB1, hB2⟩
/-- Counterexample disproving Eq. `(3.10)` at `ν = 0, t = 0, lam = 1 / 4, n = 1` (`3 / 8 ≠ 0`). -/
theorem erratum_eq_3_10_counterexample :
    macdonaldLeadCoeff 0 0 (1 / 4) 1 * macdonaldSubleadCoeff 0 0 (1 / 4) 1 *
        macdonaldRecB 0 0 (1 / 4) 1 +
      2 * macdonaldLeadCoeff 0 0 (1 / 4) 0 ^ 2 ≠ 0 := by
  obtain ⟨ha0_sq, ha1_sq, hb1_div_a1, _, _, _, hB1, _⟩ := geom_quarter_data
  have hb1 : macdonaldSubleadCoeff 0 0 (1 / 4) 1 =
      -(1 / 3) * macdonaldLeadCoeff 0 0 (1 / 4) 1 := by
    rw [div_eq_iff (leadCoeff_ne_zero (by norm_num) le_rfl (by norm_num) (by norm_num) 1)]
      at hb1_div_a1; linarith
  rw [hb1, hB1, show macdonaldLeadCoeff 0 0 (1 / 4) 1 *
    (-(1 / 3) * macdonaldLeadCoeff 0 0 (1 / 4) 1) * 2 + 2 * macdonaldLeadCoeff 0 0 (1 / 4) 0 ^ 2 =
    -(2 / 3) * (macdonaldLeadCoeff 0 0 (1 / 4) 1 ^ 2) +
      2 * (macdonaldLeadCoeff 0 0 (1 / 4) 0 ^ 2) by ring, ha1_sq, ha0_sq]; norm_num
/-- Counterexample disproving Eq. `(3.11)` at `ν = 0, t = 0, lam = 1/4, n = 1` (`22/9 ≠ -80/27`). -/
theorem erratum_eq_3_11_counterexample :
    macdonaldRecB 0 0 (1 / 4) 0 * macdonaldRecB 0 0 (1 / 4) 1 * macdonaldRecB 0 0 (1 / 4) 2 ≠
      macdonaldRecA 0 0 (1 / 4) 2 ^ 2 *
        (macdonaldRecB 0 0 (1 / 4) 1 - macdonaldRecB 0 0 (1 / 4) 2) := by
  obtain ⟨_, _, _, _, hA2_sq, hB0, hB1, hB2⟩ := geom_quarter_data
  rw [hB0, hB1, hB2, hA2_sq]; norm_num
/-- Counterexample disproving Eq. `(3.12)` at `ν = 0, t = 0, lam = 1 / 4, n = 1` (`2 / 9 ≠ 0`). -/
theorem erratum_eq_3_12_counterexample :
    (macdonaldSubleadCoeff 0 0 (1 / 4) 1 / macdonaldLeadCoeff 0 0 (1 / 4) 1) *
        macdonaldRecB 0 0 (1 / 4) 1 +
      2 * macdonaldRecA 0 0 (1 / 4) 1 ^ 2 ≠ 0 := by
  obtain ⟨_, _, hb1_div_a1, hA1_sq, _, _, hB1, _⟩ := geom_quarter_data
  rw [hb1_div_a1, hB1, hA1_sq]; norm_num

end Errata310To312

end Papers.arxiv_2107_00943

end
