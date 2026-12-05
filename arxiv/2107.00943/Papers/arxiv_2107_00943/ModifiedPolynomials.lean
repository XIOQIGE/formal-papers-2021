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

public import Papers.arxiv_2107_00943.ModifiedWeight

/-!
# Transport Differential-Difference Equations and Toda System for $Q_n^\nu(x; t, \lambda)$

Formalization of Section 4 (`lines 768–833`, Eqs. `(4.6)`–`(4.13)`) of Semyon Yakubovich,
*Discrete orthogonal polynomials associated with Macdonald function*
(`main.tex`), building on the modified weight
$\tilde{\omega}_k^\nu(t, \lambda)$ and orthonormal polynomial sequence
$\{Q_n^\nu(x; t, \lambda)\}_{n \ge 0}$ in `Papers.«arxiv-2107.00943».ModifiedWeight`.

We establish:
1. **Differential-difference transport equations `(4.6)`–`(4.11)`**:
   $t$- and $\lambda$-differentiation of lower-order orthogonality `(4.6)`–`(4.7)`, lower-order
   orthogonality of $t \partial_t Q_n^\nu - \lambda \partial_\lambda Q_n^\nu - q_n^\nu Q_{n-1}^\nu$
   `(4.8)`, projection onto $Q_n^\nu$ `(4.9)`, the logarithmic leading-coefficient transport
   identity $(t \partial_t \alpha_n^\nu - \lambda \partial_\lambda \alpha_n^\nu)/\alpha_n^\nu =
   h_n^\nu / 2$ `(4.10)`, and the closed transport equation
   $t \partial_t Q_n^\nu - \lambda \partial_\lambda Q_n^\nu - q_n^\nu Q_{n-1}^\nu
   = (h_n^\nu / 2) Q_n^\nu$ `(4.11)`.
2. **Nonlinear Toda-type PDE system `(4.12)`–`(4.13)`**:
   $t \partial_t h_n^\nu - \lambda \partial_\lambda h_n^\nu + (q_{n+1}^\nu)^2 - (q_n^\nu)^2 = 0$
   `(4.12)` and
   $t \partial_t (q_n^\nu)^2 - \lambda \partial_\lambda (q_n^\nu)^2
   = (q_n^\nu)^2 (h_{n-1}^\nu - h_n^\nu)$ `(4.13)`.
3. **Source erratum disproof for Eq. `(4.14)` and non-vacuity witnesses**:
   explicit counterexample at $n = 1$, $\nu = 0$, $t = 0$, $\lambda = 1/3$ showing
   $2 (q_1^0)^2 + h_1^0 \beta_1^0 / \alpha_1^0 = 1/4 \ne 0$, and non-vacuity witnesses at the
   interior parameter point $(\nu, t, \lambda) = (1/2, 1, 1/2)$.

## Main declarations

- **Transport differential-difference equations `(4.6)`–`(4.11)`**:
  `tsum_deriv_time_modifiedMacdonaldOrthoPoly_sub_eq_zero`,
  `tsum_deriv_lam_modifiedMacdonaldOrthoPoly_sub_add_eq_zero`,
  `tsum_transport_modifiedMacdonaldOrthoPoly_mul_pow_eq_zero`,
  `transport_eval_modifiedMacdonaldOrthoPoly_eq_leadCoeff_ratio`,
  `transport_modifiedLeadCoeff_div_eq_half_recH`,
  `transport_eval_modifiedMacdonaldOrthoPoly`.
- **Toda-type PDE system `(4.12)`–`(4.13)`**:
  `transport_modifiedRecH_add_recQ_sq_sub_eq_zero`,
  `transport_modifiedRecQ_sq_eq`.
- **Source erratum disproof & non-vacuity witnesses**:
  `erratum_eq_4_14_counterexample`,
  `isAdmissibleDiscreteWeight_modifiedMacdonaldWeight_half_one_half`,
  `modified_coeffs_pos_half_one_half`,
  `transport_modifiedMacdonaldOrthoPoly_half_one_half`,
  `toda_modifiedRecH_half_one_half`.

## Source correspondence

`main.tex` (`arXiv:2107.00943`), Section 4 (`lines 768–833`):
- Eq. `(4.6)` (`line 771`): `tsum_deriv_time_modifiedMacdonaldOrthoPoly_sub_eq_zero`.
- Eq. `(4.7)` (`line 775`): `tsum_deriv_lam_modifiedMacdonaldOrthoPoly_sub_add_eq_zero`.
- Eq. `(4.8)` (`line 786`): `tsum_transport_modifiedMacdonaldOrthoPoly_mul_pow_eq_zero`.
- Eq. `(4.9)` (`line 791`): `transport_eval_modifiedMacdonaldOrthoPoly_eq_leadCoeff_ratio`.
- Eq. `(4.10)` (`line 801`): `transport_modifiedLeadCoeff_div_eq_half_recH`.
- Eq. `(4.11)` (`line 805`): `transport_eval_modifiedMacdonaldOrthoPoly`.
- Eq. `(4.12)` (`line 817`): `transport_modifiedRecH_add_recQ_sq_sub_eq_zero`.
- Eq. `(4.13)` (`line 822`): `transport_modifiedRecQ_sq_eq`.
- Eq. `(4.14)` (`line 830`): disproved in `erratum_eq_4_14_counterexample`.

## Formalization notes

- **Eq. `(4.14)` (`main.tex`, line 830)**:
  The paper claims $2 (q_n^\nu)^2 + h_n^\nu \beta_n^\nu / \alpha_n^\nu = 0$. At $n = 1$, $\nu = 0$,
  $t = 0$, $\lambda = 1/3$, the modified weight reduces to the geometric weight $(1/3)^k$, for
  which $Q_0^0(x) = \sqrt{2/3}$, $Q_1^0(x) = \sqrt{8/9}(x - 1/2)$,
  $Q_2^0(x) = \alpha_2^0(x^2 - 3x + 1/2)$, giving $(q_1^0)^2 = 3/4$, $\beta_1^0/\alpha_1^0 = -1/2$,
  $h_1^0 = -1/2 - (-3) = 5/2$, and
  $2 (q_1^0)^2 + h_1^0 \beta_1^0 / \alpha_1^0 = 3/2 - 5/4 = 1/4 \ne 0$. Formalized in
  `erratum_eq_4_14_counterexample`.
-/

public section

open Filter Finset Polynomial Real Set
open scoped Polynomial Topology ContDiff

namespace Papers.arxiv_2107_00943

/-! ### Transport equations `(4.6)`–`(4.11)` and Toda system `(4.12)`–`(4.13)`
-/

private noncomputable def modPolyTimeDeriv (ν t lam : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    C (deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).coeff j) t) * X ^ j

private noncomputable def modPolyLamDeriv (ν t lam : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1),
    C (deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν t u n).coeff j) lam) * X ^ j

private lemma natDegree_modPolyTimeDeriv_le (ν t lam : ℝ) (n : ℕ) :
    (modPolyTimeDeriv ν t lam n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk; dsimp only [modPolyTimeDeriv]
  rw [← lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [lcoeff_apply, coeff_C_mul_X_pow]
  split_ifs with heq
  · have := Finset.mem_range.mp hj; omega
  · rfl

private lemma natDegree_modPolyLamDeriv_le (ν t lam : ℝ) (n : ℕ) :
    (modPolyLamDeriv ν t lam n).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk; dsimp only [modPolyLamDeriv]
  rw [← lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [lcoeff_apply, coeff_C_mul_X_pow]
  split_ifs with heq
  · have := Finset.mem_range.mp hj; omega
  · rfl

private lemma coeff_modPolyTimeDeriv (ν t lam : ℝ) (n j : ℕ) :
    (modPolyTimeDeriv ν t lam n).coeff j =
      if j ≤ n then deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).coeff j) t else 0 := by
  dsimp only [modPolyTimeDeriv]; rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private lemma coeff_modPolyLamDeriv (ν t lam : ℝ) (n j : ℕ) :
    (modPolyLamDeriv ν t lam n).coeff j =
      if j ≤ n then deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν t u n).coeff j) lam else 0 := by
  dsimp only [modPolyLamDeriv]; rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private lemma eval_modPolyTimeDeriv_eq_deriv {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) (x : ℝ) :
    (modPolyTimeDeriv ν t lam n).eval x =
      deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval x) t := by
  rw [(hasDerivAt_eval_modifiedMacdonaldOrthoPoly_time hν ht hlam0 hlam1 n x).deriv]
  dsimp only [modPolyTimeDeriv]
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_X_pow]

private lemma eval_modPolyLamDeriv_eq_deriv {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) (x : ℝ) :
    (modPolyLamDeriv ν t lam n).eval x =
      deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν t u n).eval x) lam := by
  rw [(hasDerivAt_eval_modifiedMacdonaldOrthoPoly_lam hν ht hlam0 hlam1 n x).deriv]
  dsimp only [modPolyLamDeriv]
  rw [← coe_evalRingHom, map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_X_pow]

private lemma summable_modified_poly_congr {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (P : ℝ[X]) {f : ℕ → ℝ}
    (hf : ∀ k : ℕ, P.eval (k : ℝ) * modifiedMacdonaldWeight ν t lam k = f k) : Summable f :=
  (summable_eval_mul_weight
    (isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht hlam0 hlam1) P).congr hf

private lemma gamma_le_inv_mul_gamma_add_one_of_succ_mp {ν : ℝ} (hν : -1 < ν) (j : ℕ) :
    Gamma (((j + 1 : ℕ) : ℝ) + ν) ≤ (1 + ν)⁻¹ * Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) := by
  have hj_one : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hord : 0 < ((j + 1 : ℕ) : ℝ) + ν := by linarith
  have h1ν : 0 < 1 + ν := by linarith
  have hrec := Gamma_add_one hord.ne'
  have hmul : (1 + ν) * Gamma (((j + 1 : ℕ) : ℝ) + ν) ≤ Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) := by
    rw [hrec]
    exact mul_le_mul_of_nonneg_right (by linarith) (Gamma_pos_of_pos hord).le
  calc Gamma (((j + 1 : ℕ) : ℝ) + ν)
      = (1 + ν)⁻¹ * ((1 + ν) * Gamma (((j + 1 : ℕ) : ℝ) + ν)) := by field_simp [h1ν.ne']
    _ ≤ (1 + ν)⁻¹ * Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1ν.le)

private lemma summable_modified_shifted_kernel {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (P : ℝ[X]) (j : ℕ) :
    Summable (fun k : ℕ ↦ P.eval (k : ℝ) * macdonaldKernel ((k : ℝ) + ν) (lam * t) *
      (lam ^ k * (k : ℝ) ^ j / (k.factorial : ℝ))) := by
  rw [← summable_nat_add_iff 1]
  have h1ν : 0 < 1 + ν := by linarith
  have hdom : Summable (fun m : ℕ ↦
      (1 + ν)⁻¹ *
        ((∑ r ∈ Finset.range (P.natDegree + 1), |P.coeff r| * ((m + 1 : ℕ) : ℝ) ^ r) *
          (Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) * lam ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            ((m + 1 : ℕ) : ℝ) ^ j)) := by
    have heq : (fun m : ℕ ↦
        (1 + ν)⁻¹ *
          ((∑ r ∈ Finset.range (P.natDegree + 1), |P.coeff r| * ((m + 1 : ℕ) : ℝ) ^ r) *
            (Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) * lam ^ (m + 1) / ((m + 1).factorial : ℝ)) *
              ((m + 1 : ℕ) : ℝ) ^ j)) =
        fun m : ℕ ↦ ∑ r ∈ Finset.range (P.natDegree + 1), ((1 + ν)⁻¹ * |P.coeff r|) *
          (((m + 1 : ℕ) : ℝ) ^ (r + j) *
            (Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) * lam ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
      ext m; rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [pow_add]; ring
    rw [heq]
    refine summable_sum fun r _ ↦ ?_
    exact ((summable_nat_add_iff 1).mpr
      (summable_pow_mul_gamma_div_factorial hν hlam0.le hlam1 (r + j))).mul_left _
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  have hj_one : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hord : 0 < ((m + 1 : ℕ) : ℝ) + ν := by linarith
  have hker_pos := macdonaldKernel_pos hord (mul_nonneg hlam0.le ht.le)
  have hker_bd := (macdonaldKernel_le_gamma hord (mul_nonneg hlam0.le ht.le)).trans
    (gamma_le_inv_mul_gamma_add_one_of_succ_mp hν m)
  have hP_bd : ‖P.eval ((m + 1 : ℕ) : ℝ)‖ ≤
      ∑ r ∈ Finset.range (P.natDegree + 1), |P.coeff r| * ((m + 1 : ℕ) : ℝ) ^ r := by
    rw [P.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) r)]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hker_pos.le,
    Real.norm_of_nonneg (div_nonneg
      (mul_nonneg (pow_nonneg hlam0.le _) (pow_nonneg (Nat.cast_nonneg _) j))
      (Nat.cast_nonneg _))]
  have hdiv_eq : lam ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ j / ((m + 1).factorial : ℝ) =
      (lam ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ j := by ring
  rw [hdiv_eq]
  have h1 : ‖P.eval ((m + 1 : ℕ) : ℝ)‖ * macdonaldKernel (((m + 1 : ℕ) : ℝ) + ν) (lam * t) ≤
      (∑ r ∈ Finset.range (P.natDegree + 1), |P.coeff r| * ((m + 1 : ℕ) : ℝ) ^ r) *
        ((1 + ν)⁻¹ * Gamma (((m + 1 : ℕ) : ℝ) + ν + 1)) :=
    mul_le_mul hP_bd hker_bd hker_pos.le
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (Nat.cast_nonneg _) r))
  calc ‖P.eval ((m + 1 : ℕ) : ℝ)‖ * macdonaldKernel (((m + 1 : ℕ) : ℝ) + ν) (lam * t) *
        ((lam ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ j)
      ≤ ((∑ r ∈ Finset.range (P.natDegree + 1), |P.coeff r| * ((m + 1 : ℕ) : ℝ) ^ r) *
          ((1 + ν)⁻¹ * Gamma (((m + 1 : ℕ) : ℝ) + ν + 1))) *
          ((lam ^ (m + 1) / ((m + 1).factorial : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 + ν)⁻¹ *
          ((∑ r ∈ Finset.range (P.natDegree + 1), |P.coeff r| * ((m + 1 : ℕ) : ℝ) ^ r) *
            (Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) * lam ^ (m + 1) / ((m + 1).factorial : ℝ)) *
            ((m + 1 : ℕ) : ℝ) ^ j) := by ring

private lemma discreteInner_modOrthoPoly_eq_div_of_natDegree_le {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} {Q : ℝ[X]} (hQ : Q.natDegree ≤ n) :
    discreteInner (modifiedMacdonaldWeight ν t lam) (modifiedMacdonaldOrthoPoly ν t lam n) Q =
      Q.coeff n / modifiedLeadCoeff ν t lam n := by
  have hadm := isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht hlam0 hlam1
  have ha_ne : modifiedLeadCoeff ν t lam n ≠ 0 := (modifiedLeadCoeff_pos hν ht hlam0 hlam1 n).ne'
  let D : ℝ[X] :=
    Q - C (Q.coeff n / modifiedLeadCoeff ν t lam n) * modifiedMacdonaldOrthoPoly ν t lam n
  have hD_orth :
      discreteInner (modifiedMacdonaldWeight ν t lam)
        (modifiedMacdonaldOrthoPoly ν t lam n) D = 0 := by
    by_cases hD0 : D = 0
    · simp [hD0]
    · rw [modifiedMacdonaldOrthoPoly_def]
      refine discreteInner_discreteOrthoPoly_of_natDegree_lt hadm ?_
      by_contra hge; push Not at hge
      have hc : ∀ r ≥ n, D.coeff r = 0 := fun r hr ↦ by
        dsimp only [D]; simp only [coeff_sub, coeff_C_mul]
        rcases eq_or_lt_of_le hr with rfl | hgt
        · rw [coeff_modifiedMacdonaldOrthoPoly_self, div_mul_cancel₀ _ ha_ne, sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ hgt),
            coeff_eq_zero_of_natDegree_lt (p := modifiedMacdonaldOrthoPoly ν t lam n) (n := r)
              (by rw [natDegree_modifiedMacdonaldOrthoPoly hν ht hlam0 hlam1 n]; exact hgt)]
          simp
      exact leadingCoeff_ne_zero.mpr hD0 (hc D.natDegree hge)
  dsimp only [D] at hD_orth
  rw [discreteInner_sub_right hadm, discreteInner_C_mul_right, modifiedMacdonaldOrthoPoly_def,
    discreteInner_discreteOrthoPoly_self hadm n, mul_one, sub_eq_zero,
    ← modifiedMacdonaldOrthoPoly_def] at hD_orth
  exact hD_orth

/-- Equation `(4.6)`: $t$-differentiation of lower-order monomial orthogonality for `j < n`. -/
theorem tsum_deriv_time_modifiedMacdonaldOrthoPoly_sub_eq_zero {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j < n) :
    ∑' k : ℕ,
      deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ)) t *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j -
      lam * ∑' k : ℕ,
        (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          macdonaldKernel ((k : ℝ) + ν) (lam * t) *
          (lam ^ k * (k : ℝ) ^ j / (k.factorial : ℝ)) = 0 := by
  let P : ℝ → ℝ[X] := fun u ↦ modifiedMacdonaldOrthoPoly ν u lam n * X ^ j
  have hdeg : ∀ u : ℝ, (P u).natDegree ≤ n + j := fun u ↦ by
    dsimp only [P]; rw [modifiedMacdonaldOrthoPoly_def]
    exact natDegree_mul_le.trans (add_le_add (natDegree_discreteOrthoPoly_le _ n)
      (natDegree_X_pow_le j))
  have hcoeff : ∀ r ≤ n + j, ContDiffAt ℝ 1 (fun u ↦ (P u).coeff r) t := by
    intro r _
    have heq : (fun u ↦ (P u).coeff r) =
        fun u ↦ if j ≤ r then (modifiedMacdonaldOrthoPoly ν u lam n).coeff (r - j) else 0 := by
      ext u; dsimp only [P]; rw [coeff_mul_X_pow']
    rw [heq]; split_ifs with hjr
    · exact contDiffAt_coeff_modifiedMacdonaldOrthoPoly_time hν ht hlam0 hlam1 n (r - j)
    · exact contDiffAt_const
  have hd := hasDerivAt_tsum_eval_mul_modifiedMacdonaldWeight_time hν ht hlam0 hlam1
    (P := P) (D := n + j) (Eventually.of_forall hdeg) hcoeff
  have hev_zero :
      (fun u ↦ ∑' k : ℕ, (P u).eval (k : ℝ) * modifiedMacdonaldWeight ν u lam k) =ᶠ[𝓝 t]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    rw [← tsum_eval_modifiedMacdonaldOrthoPoly_mul_pow_eq_zero hν hu.le hlam0 hlam1 hj]
    refine tsum_congr fun k ↦ ?_; dsimp only [P]; simp; ring
  have hd0 :
      deriv (fun u ↦ ∑' k : ℕ, (P u).eval (k : ℝ) * modifiedMacdonaldWeight ν u lam k) t =
      0 := by rw [hev_zero.deriv_eq, deriv_const]
  rw [hd.deriv] at hd0
  have hs1 : Summable (fun k : ℕ ↦
      deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ)) t *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) :=
    summable_modified_poly_congr hν ht.le hlam0 hlam1 (modPolyTimeDeriv ν t lam n * X ^ j)
      fun k ↦ by
        simp only [eval_mul, eval_X_pow,
          eval_modPolyTimeDeriv_eq_deriv hν ht hlam0 hlam1 n (k : ℝ)]; ring
  have hs2 : Summable (fun k : ℕ ↦
      (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
        macdonaldKernel ((k : ℝ) + ν) (lam * t) *
        (lam ^ k * (k : ℝ) ^ j / (k.factorial : ℝ))) :=
    summable_modified_shifted_kernel hν ht hlam0 hlam1 (modifiedMacdonaldOrthoPoly ν t lam n) j
  have hterm : (fun k : ℕ ↦
      deriv (fun u ↦ (P u).eval (k : ℝ)) t * modifiedMacdonaldWeight ν t lam k +
        (P t).eval (k : ℝ) * deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t) =
      fun k : ℕ ↦
        (deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ)) t *
          modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) -
        (lam * ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          macdonaldKernel ((k : ℝ) + ν) (lam * t) *
          (lam ^ k * (k : ℝ) ^ j / (k.factorial : ℝ)))) := by
    ext k
    have hdeval : HasDerivAt (fun u ↦ (P u).eval (k : ℝ))
        (deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ)) t * (k : ℝ) ^ j)
        t := by
      have heq2 : (fun u ↦ (P u).eval (k : ℝ)) =
          fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ) * (k : ℝ) ^ j := by
        ext u; dsimp only [P]; simp
      rw [heq2]
      have hd_ev := hasDerivAt_eval_modifiedMacdonaldOrthoPoly_time hν ht hlam0 hlam1 n (k : ℝ)
      exact (HasDerivAt.mul_const hd_ev _).congr_deriv (by rw [← hd_ev.deriv])
    rw [hdeval.deriv, deriv_modifiedMacdonaldWeight_time ν lam ht hlam0 k]
    dsimp only [P]; simp only [eval_mul, eval_X_pow]; ring
  rw [hterm, hs1.tsum_sub (hs2.mul_left lam), tsum_mul_left] at hd0
  exact hd0

/-- Equation `(4.7)`: $\lambda$-differentiation of lower-order monomial orthogonality for `j < n`.
-/
theorem tsum_deriv_lam_modifiedMacdonaldOrthoPoly_sub_add_eq_zero {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j < n) :
    ∑' k : ℕ,
      deriv (fun s ↦ (modifiedMacdonaldOrthoPoly ν t s n).eval (k : ℝ)) lam *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j -
      t * ∑' k : ℕ,
        (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          macdonaldKernel ((k : ℝ) + ν) (lam * t) *
          (lam ^ k * (k : ℝ) ^ j / (k.factorial : ℝ)) +
      (1 / lam) * ∑' k : ℕ,
        (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j = 0 := by
  let P : ℝ → ℝ[X] := fun s ↦ modifiedMacdonaldOrthoPoly ν t s n * X ^ j
  have hdeg : ∀ s : ℝ, (P s).natDegree ≤ n + j := fun s ↦ by
    dsimp only [P]; rw [modifiedMacdonaldOrthoPoly_def]
    exact natDegree_mul_le.trans (add_le_add (natDegree_discreteOrthoPoly_le _ n)
      (natDegree_X_pow_le j))
  have hcoeff : ∀ r ≤ n + j, ContDiffAt ℝ 1 (fun s ↦ (P s).coeff r) lam := by
    intro r _
    have heq : (fun s ↦ (P s).coeff r) =
        fun s ↦ if j ≤ r then (modifiedMacdonaldOrthoPoly ν t s n).coeff (r - j) else 0 := by
      ext s; dsimp only [P]; rw [coeff_mul_X_pow']
    rw [heq]; split_ifs with hjr
    · exact contDiffAt_coeff_modifiedMacdonaldOrthoPoly_lam hν ht hlam0 hlam1 n (r - j)
    · exact contDiffAt_const
  have hd := hasDerivAt_tsum_eval_mul_modifiedMacdonaldWeight_lam hν ht hlam0 hlam1
    (P := P) (D := n + j) (Eventually.of_forall hdeg) hcoeff
  have hev_zero :
      (fun s ↦ ∑' k : ℕ, (P s).eval (k : ℝ) * modifiedMacdonaldWeight ν t s k) =ᶠ[𝓝 lam]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [eventually_gt_nhds hlam0, eventually_lt_nhds hlam1] with s hs0 hs1
    rw [← tsum_eval_modifiedMacdonaldOrthoPoly_mul_pow_eq_zero hν ht.le hs0 hs1 hj]
    refine tsum_congr fun k ↦ ?_; dsimp only [P]; simp; ring
  have hd0 :
      deriv (fun s ↦ ∑' k : ℕ, (P s).eval (k : ℝ) * modifiedMacdonaldWeight ν t s k) lam =
      0 := by rw [hev_zero.deriv_eq, deriv_const]
  rw [hd.deriv] at hd0
  have hs1 : Summable (fun k : ℕ ↦
      deriv (fun s ↦ (modifiedMacdonaldOrthoPoly ν t s n).eval (k : ℝ)) lam *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) :=
    summable_modified_poly_congr hν ht.le hlam0 hlam1 (modPolyLamDeriv ν t lam n * X ^ j)
      fun k ↦ by
        simp only [eval_mul, eval_X_pow,
          eval_modPolyLamDeriv_eq_deriv hν ht hlam0 hlam1 n (k : ℝ)]; ring
  have hs2 : Summable (fun k : ℕ ↦
      (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
        macdonaldKernel ((k : ℝ) + ν) (lam * t) *
        (lam ^ k * (k : ℝ) ^ j / (k.factorial : ℝ))) :=
    summable_modified_shifted_kernel hν ht hlam0 hlam1 (modifiedMacdonaldOrthoPoly ν t lam n) j
  have hs3 : Summable (fun k : ℕ ↦
      (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) :=
    summable_modified_poly_congr hν ht.le hlam0 hlam1
      (modifiedMacdonaldOrthoPoly ν t lam n * X ^ (j + 1))
      fun k ↦ by simp only [eval_mul, eval_X, eval_X_pow, pow_succ]; ring
  have hterm : (fun k : ℕ ↦
      (∑ r ∈ Finset.range (n + j + 1), deriv (fun u ↦ (P u).coeff r) lam * (k : ℝ) ^ r) *
          modifiedMacdonaldWeight ν t lam k +
        (P lam).eval (k : ℝ) * deriv (fun u ↦ modifiedMacdonaldWeight ν t u k) lam) =
      fun k : ℕ ↦
        ((deriv (fun s ↦ (modifiedMacdonaldOrthoPoly ν t s n).eval (k : ℝ)) lam *
            modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) -
          (t * ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
            macdonaldKernel ((k : ℝ) + ν) (lam * t) *
            (lam ^ k * (k : ℝ) ^ j / (k.factorial : ℝ))))) +
        ((1 / lam) * ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j)) := by
    ext k
    have hev_eval : (fun u ↦ (P u).eval (k : ℝ)) =ᶠ[𝓝 lam]
        fun u ↦ ∑ r ∈ Finset.range (n + j + 1), (P u).coeff r * (k : ℝ) ^ r :=
      Eventually.of_forall fun u ↦
        (P u).eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg u)) (k : ℝ)
    have hd1 : HasDerivAt (fun u ↦ (P u).eval (k : ℝ))
        (∑ r ∈ Finset.range (n + j + 1), deriv (fun u ↦ (P u).coeff r) lam * (k : ℝ) ^ r)
        lam :=
      (HasDerivAt.fun_sum fun r _ ↦
        HasDerivAt.mul_const
          (DifferentiableAt.hasDerivAt
            ((hcoeff r (Nat.le_of_lt_succ (Finset.mem_range.mp ‹_›))).differentiableAt_one))
          _).congr_of_eventuallyEq hev_eval
    have hd2 : HasDerivAt (fun u ↦ (P u).eval (k : ℝ))
        (deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν t u n).eval (k : ℝ)) lam * (k : ℝ) ^ j)
        lam := by
      have heq2 : (fun u ↦ (P u).eval (k : ℝ)) =
          fun u ↦ (modifiedMacdonaldOrthoPoly ν t u n).eval (k : ℝ) * (k : ℝ) ^ j := by
        ext u; dsimp only [P]; simp
      rw [heq2]
      have hd_ev := hasDerivAt_eval_modifiedMacdonaldOrthoPoly_lam hν ht hlam0 hlam1 n (k : ℝ)
      exact (HasDerivAt.mul_const hd_ev _).congr_deriv (by rw [← hd_ev.deriv])
    rw [hd1.unique hd2, deriv_modifiedMacdonaldWeight_lam ν ht hlam0 k,
      modifiedMacdonaldWeight_eq_kernel]
    dsimp only [P]; simp only [eval_mul, eval_X_pow]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rcases k with _ | m
    · simp only [Nat.cast_zero, pow_zero, mul_one, zero_mul]
      field_simp [hfac, hlam0.ne']; ring
    · simp only [Nat.add_sub_cancel]; rw [pow_succ lam m]
      field_simp [hfac, hlam0.ne']; ring
  rw [hterm, (hs1.sub (hs2.mul_left t)).tsum_add (hs3.mul_left (1 / lam)),
    hs1.tsum_sub (hs2.mul_left t), tsum_mul_left, tsum_mul_left] at hd0
  exact hd0

/-- Equation `(4.8)`: lower-order orthogonality of the transport-derivative combination
`t ∂_t Q_n - lam ∂_lam Q_n - q_n Q_{n-1}` for `j < n`. -/
theorem tsum_transport_modifiedMacdonaldOrthoPoly_mul_pow_eq_zero {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) {n j : ℕ} (hj : j < n) :
    ∑' k : ℕ,
      (t * deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ)) t -
        lam * deriv (fun s ↦ (modifiedMacdonaldOrthoPoly ν t s n).eval (k : ℝ)) lam -
        modifiedRecQ ν t lam n * (modifiedMacdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ)) *
      modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j = 0 := by
  have heq46 := tsum_deriv_time_modifiedMacdonaldOrthoPoly_sub_eq_zero hν ht hlam0 hlam1 hj
  have heq47 := tsum_deriv_lam_modifiedMacdonaldOrthoPoly_sub_add_eq_zero hν ht hlam0 hlam1 hj
  have hmom := tsum_eval_modifiedMacdonaldOrthoPoly_mul_X_mul_pow hν ht.le hlam0 hlam1 hj
  have hs_t : Summable (fun k : ℕ ↦
      deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ)) t *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) :=
    summable_modified_poly_congr hν ht.le hlam0 hlam1 (modPolyTimeDeriv ν t lam n * X ^ j)
      fun k ↦ by
        simp only [eval_mul, eval_X_pow,
          eval_modPolyTimeDeriv_eq_deriv hν ht hlam0 hlam1 n (k : ℝ)]; ring
  have hs_l : Summable (fun k : ℕ ↦
      deriv (fun s ↦ (modifiedMacdonaldOrthoPoly ν t s n).eval (k : ℝ)) lam *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) :=
    summable_modified_poly_congr hν ht.le hlam0 hlam1 (modPolyLamDeriv ν t lam n * X ^ j)
      fun k ↦ by
        simp only [eval_mul, eval_X_pow,
          eval_modPolyLamDeriv_eq_deriv hν ht hlam0 hlam1 n (k : ℝ)]; ring
  have hs_q : Summable (fun k : ℕ ↦
      modifiedRecQ ν t lam n * (modifiedMacdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) :=
    summable_modified_poly_congr hν ht.le hlam0 hlam1
      (C (modifiedRecQ ν t lam n) * modifiedMacdonaldOrthoPoly ν t lam (n - 1) * X ^ j)
      fun k ↦ by simp only [eval_mul, eval_C, eval_X_pow]; ring
  have hsplit : (fun k : ℕ ↦
      (t * deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ)) t -
        lam * deriv (fun s ↦ (modifiedMacdonaldOrthoPoly ν t s n).eval (k : ℝ)) lam -
        modifiedRecQ ν t lam n * (modifiedMacdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ)) *
      modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) =
      fun k : ℕ ↦
        (t * (deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ)) t *
            modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) -
          lam * (deriv (fun s ↦ (modifiedMacdonaldOrthoPoly ν t s n).eval (k : ℝ)) lam *
            modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j)) -
        (modifiedRecQ ν t lam n * (modifiedMacdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) := by
    ext k; ring
  have hq_tsum : ∑' k : ℕ,
      modifiedRecQ ν t lam n * (modifiedMacdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j =
      modifiedRecQ ν t lam n * ∑' k : ℕ,
        (modifiedMacdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j := by
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ by ring
  rw [hsplit, ((hs_t.mul_left t).sub (hs_l.mul_left lam)).tsum_sub hs_q,
    (hs_t.mul_left t).tsum_sub (hs_l.mul_left lam), tsum_mul_left, tsum_mul_left, hq_tsum, ← hmom]
  have hcomb : t * (∑' k : ℕ,
      deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ)) t *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j -
      lam * ∑' k : ℕ,
        (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          macdonaldKernel ((k : ℝ) + ν) (lam * t) *
          (lam ^ k * (k : ℝ) ^ j / (k.factorial : ℝ))) -
    lam * (∑' k : ℕ,
      deriv (fun s ↦ (modifiedMacdonaldOrthoPoly ν t s n).eval (k : ℝ)) lam *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j -
      t * ∑' k : ℕ,
        (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          macdonaldKernel ((k : ℝ) + ν) (lam * t) *
          (lam ^ k * (k : ℝ) ^ j / (k.factorial : ℝ)) +
      (1 / lam) * ∑' k : ℕ,
        (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) = 0 := by
    rw [heq46, heq47]; ring
  have hlam_cancel : lam * ((1 / lam) * ∑' k : ℕ,
      (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) =
      ∑' k : ℕ, (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j := by
    field_simp [hlam0.ne']
  linarith

private noncomputable def modPolyTransport (ν t lam : ℝ) (n : ℕ) : ℝ[X] :=
  C t * modPolyTimeDeriv ν t lam n - C lam * modPolyLamDeriv ν t lam n -
    C (modifiedRecQ ν t lam n) * modifiedMacdonaldOrthoPoly ν t lam (n - 1)

private lemma modPolyTransport_eq_leadCoeff_ratio {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    modPolyTransport ν t lam n =
      C ((1 / modifiedLeadCoeff ν t lam n) *
        (t * deriv (fun u ↦ modifiedLeadCoeff ν u lam n) t -
          lam * deriv (fun s ↦ modifiedLeadCoeff ν t s n) lam)) *
        modifiedMacdonaldOrthoPoly ν t lam n := by
  have hadm := isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht.le hlam0 hlam1
  have hR_deg : (modPolyTransport ν t lam n).natDegree ≤ n := by
    dsimp only [modPolyTransport]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_modPolyTimeDeriv_le ν t lam n)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_modPolyLamDeriv_le ν t lam n)
    · cases n with
      | zero => simp
      | succ m =>
        exact (natDegree_C_mul_le _ _).trans
          (by rw [Nat.add_sub_cancel, natDegree_modifiedMacdonaldOrthoPoly hν ht.le hlam0 hlam1 m]
              exact Nat.le_succ m)
  have hR_orth : ∀ j < n,
      ∑' k : ℕ, (modPolyTransport ν t lam n).eval (k : ℝ) * (k : ℝ) ^ j *
        modifiedMacdonaldWeight ν t lam k = 0 := by
    intro j hj
    rw [← tsum_transport_modifiedMacdonaldOrthoPoly_mul_pow_eq_zero hν ht hlam0 hlam1 hj]
    refine tsum_congr fun k ↦ ?_
    dsimp only [modPolyTransport]
    simp only [eval_sub, eval_mul, eval_C,
      eval_modPolyTimeDeriv_eq_deriv hν ht hlam0 hlam1 n (k : ℝ),
      eval_modPolyLamDeriv_eq_deriv hν ht hlam0 hlam1 n (k : ℝ)]
    ring
  have hR_eq := eq_C_mul_discreteOrthoPoly_of_tsum_pow_eq_zero hadm hR_deg hR_orth
  have hR_coeff : (modPolyTransport ν t lam n).coeff n =
      t * deriv (fun u ↦ modifiedLeadCoeff ν u lam n) t -
        lam * deriv (fun s ↦ modifiedLeadCoeff ν t s n) lam := by
    dsimp only [modPolyTransport]
    have h0 :
        (C (modifiedRecQ ν t lam n) * modifiedMacdonaldOrthoPoly ν t lam (n - 1)).coeff n = 0 := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, coeff_C_mul]
        rw [coeff_eq_zero_of_natDegree_lt
          (by rw [natDegree_modifiedMacdonaldOrthoPoly hν ht.le hlam0 hlam1 m]
              exact Nat.lt_succ_self m),
          mul_zero]
    simp only [coeff_sub, coeff_C_mul, coeff_modPolyTimeDeriv, coeff_modPolyLamDeriv,
      le_refl, ↓reduceIte, h0, sub_zero]
    have hdt : deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).coeff n) t =
        deriv (fun u ↦ modifiedLeadCoeff ν u lam n) t := by
      congr 1; ext u; exact coeff_modifiedMacdonaldOrthoPoly_self ν u lam n
    have hdl : deriv (fun s ↦ (modifiedMacdonaldOrthoPoly ν t s n).coeff n) lam =
        deriv (fun s ↦ modifiedLeadCoeff ν t s n) lam := by
      congr 1; ext s; exact coeff_modifiedMacdonaldOrthoPoly_self ν t s n
    rw [hdt, hdl]
  rw [hR_coeff, ← modifiedLeadCoeff_def, ← modifiedMacdonaldOrthoPoly_def] at hR_eq
  rw [one_div_mul_eq_div]
  exact hR_eq

/-- Equation `(4.9)`: partial differential-difference equation for `Q_n^\nu` in terms of
`\alpha_n^\nu`. -/
theorem transport_eval_modifiedMacdonaldOrthoPoly_eq_leadCoeff_ratio {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) (x : ℝ) :
    t * deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval x) t -
      lam * deriv (fun s ↦ (modifiedMacdonaldOrthoPoly ν t s n).eval x) lam -
      modifiedRecQ ν t lam n * (modifiedMacdonaldOrthoPoly ν t lam (n - 1)).eval x =
      (1 / modifiedLeadCoeff ν t lam n) *
        (t * deriv (fun u ↦ modifiedLeadCoeff ν u lam n) t -
          lam * deriv (fun s ↦ modifiedLeadCoeff ν t s n) lam) *
        (modifiedMacdonaldOrthoPoly ν t lam n).eval x := by
  have hev := congrArg (Polynomial.eval x)
    (modPolyTransport_eq_leadCoeff_ratio hν ht hlam0 hlam1 n)
  dsimp only [modPolyTransport] at hev
  simpa only [eval_sub, eval_mul, eval_C,
    eval_modPolyTimeDeriv_eq_deriv hν ht hlam0 hlam1 n x,
    eval_modPolyLamDeriv_eq_deriv hν ht hlam0 hlam1 n x] using hev

private lemma tsum_deriv_time_sq_modifiedMacdonaldOrthoPoly {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    2 * (deriv (fun u ↦ modifiedLeadCoeff ν u lam n) t / modifiedLeadCoeff ν t lam n) +
      ∑' k : ℕ, ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
        deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t = 0 := by
  let Pt : ℝ → ℝ[X] := fun u ↦ modifiedMacdonaldOrthoPoly ν u lam n *
    modifiedMacdonaldOrthoPoly ν u lam n
  have hdeg_t : ∀ u : ℝ, (Pt u).natDegree ≤ 2 * n := fun u ↦ by
    dsimp only [Pt]; rw [modifiedMacdonaldOrthoPoly_def]
    exact natDegree_mul_le.trans (by
      have h := natDegree_discreteOrthoPoly_le (modifiedMacdonaldWeight ν u lam) n; omega)
  have hcoeff_t : ∀ r ≤ 2 * n, ContDiffAt ℝ 1 (fun u ↦ (Pt u).coeff r) t := by
    intro r _
    have heq : (fun u ↦ (Pt u).coeff r) = fun u ↦ ∑ ij ∈ Finset.antidiagonal r,
        (modifiedMacdonaldOrthoPoly ν u lam n).coeff ij.1 *
          (modifiedMacdonaldOrthoPoly ν u lam n).coeff ij.2 := by
      ext u; dsimp only [Pt]; rw [coeff_mul]
    rw [heq]; exact ContDiffAt.sum fun ij _ ↦
      (contDiffAt_coeff_modifiedMacdonaldOrthoPoly_time hν ht hlam0 hlam1 n ij.1).mul
        (contDiffAt_coeff_modifiedMacdonaldOrthoPoly_time hν ht hlam0 hlam1 n ij.2)
  have hdt := hasDerivAt_tsum_eval_mul_modifiedMacdonaldWeight_time hν ht hlam0 hlam1
    (P := Pt) (D := 2 * n) (Eventually.of_forall hdeg_t) hcoeff_t
  have hev_t1 :
      (fun u ↦ ∑' k : ℕ, (Pt u).eval (k : ℝ) * modifiedMacdonaldWeight ν u lam k) =ᶠ[𝓝 t]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    have h1 := discreteInner_modifiedMacdonaldOrthoPoly hν hu.le hlam0 hlam1 n n
    simp only [↓reduceIte, discreteInner_def] at h1
    rw [← h1]; refine tsum_congr fun k ↦ ?_; dsimp only [Pt]; simp
  have hd0_t : deriv (fun u ↦ ∑' k : ℕ, (Pt u).eval (k : ℝ) * modifiedMacdonaldWeight ν u lam k)
      t = 0 := by rw [hev_t1.deriv_eq, deriv_const]
  rw [hdt.deriv] at hd0_t
  have hterm_t : (fun k : ℕ ↦
      deriv (fun u ↦ (Pt u).eval (k : ℝ)) t * modifiedMacdonaldWeight ν t lam k +
        (Pt t).eval (k : ℝ) * deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t) =
      fun k : ℕ ↦
        2 * (modPolyTimeDeriv ν t lam n).eval (k : ℝ) *
          (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k +
        ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
          deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t := by
    ext k
    have hd_ev := hasDerivAt_eval_modifiedMacdonaldOrthoPoly_time hν ht hlam0 hlam1 n (k : ℝ)
    have hd_Pt : HasDerivAt (fun u ↦ (Pt u).eval (k : ℝ))
        (2 * deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ)) t *
          (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) t := by
      have heq2 : (fun u ↦ (Pt u).eval (k : ℝ)) =
          fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ) *
            (modifiedMacdonaldOrthoPoly ν u lam n).eval (k : ℝ) := by
        ext u; dsimp only [Pt]; simp
      rw [heq2]
      exact (hd_ev.mul hd_ev).congr_deriv (by rw [← hd_ev.deriv]; ring)
    rw [hd_Pt.deriv, eval_modPolyTimeDeriv_eq_deriv hν ht hlam0 hlam1 n (k : ℝ)]
    dsimp only [Pt]; simp only [eval_mul, sq]
  have hs_t1 : Summable (fun k : ℕ ↦
      2 * (modPolyTimeDeriv ν t lam n).eval (k : ℝ) *
        (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k) :=
    summable_modified_poly_congr hν ht.le hlam0 hlam1
      (C 2 * modPolyTimeDeriv ν t lam n * modifiedMacdonaldOrthoPoly ν t lam n)
      fun k ↦ by simp only [eval_mul, eval_C]
  have hs_wt : Summable (fun k : ℕ ↦
      ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
        deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t) := by
    have heq : (fun k : ℕ ↦
        ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
          deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t) =
        fun k : ℕ ↦ -lam * ((modifiedMacdonaldOrthoPoly ν t lam n *
          modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          macdonaldKernel ((k : ℝ) + ν) (lam * t) *
          (lam ^ k * (k : ℝ) ^ 0 / (k.factorial : ℝ))) := by
      ext k; rw [deriv_modifiedMacdonaldWeight_time ν lam ht hlam0 k]
      simp only [eval_mul, pow_zero, mul_one, sq]; ring
    rw [heq]
    exact Summable.mul_left _ (summable_modified_shifted_kernel hν ht hlam0 hlam1
      (modifiedMacdonaldOrthoPoly ν t lam n * modifiedMacdonaldOrthoPoly ν t lam n) 0)
  have hinner_t := discreteInner_modOrthoPoly_eq_div_of_natDegree_le hν ht.le hlam0 hlam1
    (natDegree_modPolyTimeDeriv_le ν t lam n)
  have hcnt : (modPolyTimeDeriv ν t lam n).coeff n =
      deriv (fun u ↦ modifiedLeadCoeff ν u lam n) t := by
    simp only [coeff_modPolyTimeDeriv, le_refl, ↓reduceIte]
    congr 1; ext u; exact coeff_modifiedMacdonaldOrthoPoly_self ν u lam n
  rw [hcnt] at hinner_t
  have hsum_t : ∑' k : ℕ, 2 * (modPolyTimeDeriv ν t lam n).eval (k : ℝ) *
      (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      modifiedMacdonaldWeight ν t lam k =
      2 * (deriv (fun u ↦ modifiedLeadCoeff ν u lam n) t / modifiedLeadCoeff ν t lam n) := by
    have heq : (fun k : ℕ ↦ 2 * (modPolyTimeDeriv ν t lam n).eval (k : ℝ) *
        (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k) =
        fun k : ℕ ↦ 2 * ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          (modPolyTimeDeriv ν t lam n).eval (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k) := by ext k; ring
    rw [heq, tsum_mul_left, ← discreteInner_def, hinner_t]
  rw [hterm_t, hs_t1.tsum_add hs_wt, hsum_t] at hd0_t
  exact hd0_t

private lemma tsum_deriv_lam_sq_modifiedMacdonaldOrthoPoly {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    2 * (deriv (fun s ↦ modifiedLeadCoeff ν t s n) lam / modifiedLeadCoeff ν t lam n) +
      ∑' k : ℕ, ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
        deriv (fun u ↦ modifiedMacdonaldWeight ν t u k) lam = 0 := by
  have hadm := isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht.le hlam0 hlam1
  let Pl : ℝ → ℝ[X] := fun s ↦ modifiedMacdonaldOrthoPoly ν t s n *
    modifiedMacdonaldOrthoPoly ν t s n
  have hdeg_l : ∀ s : ℝ, (Pl s).natDegree ≤ 2 * n := fun s ↦ by
    dsimp only [Pl]; rw [modifiedMacdonaldOrthoPoly_def]
    exact natDegree_mul_le.trans (by
      have h := natDegree_discreteOrthoPoly_le (modifiedMacdonaldWeight ν t s) n; omega)
  have hcoeff_l : ∀ r ≤ 2 * n, ContDiffAt ℝ 1 (fun s ↦ (Pl s).coeff r) lam := by
    intro r _
    have heq : (fun s ↦ (Pl s).coeff r) = fun s ↦ ∑ ij ∈ Finset.antidiagonal r,
        (modifiedMacdonaldOrthoPoly ν t s n).coeff ij.1 *
          (modifiedMacdonaldOrthoPoly ν t s n).coeff ij.2 := by
      ext s; dsimp only [Pl]; rw [coeff_mul]
    rw [heq]; exact ContDiffAt.sum fun ij _ ↦
      (contDiffAt_coeff_modifiedMacdonaldOrthoPoly_lam hν ht hlam0 hlam1 n ij.1).mul
        (contDiffAt_coeff_modifiedMacdonaldOrthoPoly_lam hν ht hlam0 hlam1 n ij.2)
  have hdl := hasDerivAt_tsum_eval_mul_modifiedMacdonaldWeight_lam hν ht hlam0 hlam1
    (P := Pl) (D := 2 * n) (Eventually.of_forall hdeg_l) hcoeff_l
  have hev_l1 :
      (fun s ↦ ∑' k : ℕ, (Pl s).eval (k : ℝ) * modifiedMacdonaldWeight ν t s k) =ᶠ[𝓝 lam]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_gt_nhds hlam0, eventually_lt_nhds hlam1] with s hs0 hs1
    have h1 := discreteInner_modifiedMacdonaldOrthoPoly hν ht.le hs0 hs1 n n
    simp only [↓reduceIte, discreteInner_def] at h1
    rw [← h1]; refine tsum_congr fun k ↦ ?_; dsimp only [Pl]; simp
  have hd0_l : deriv (fun s ↦ ∑' k : ℕ, (Pl s).eval (k : ℝ) * modifiedMacdonaldWeight ν t s k)
      lam = 0 := by rw [hev_l1.deriv_eq, deriv_const]
  rw [hdl.deriv] at hd0_l
  have hterm_l : (fun k : ℕ ↦
      (∑ r ∈ Finset.range (2 * n + 1), deriv (fun u ↦ (Pl u).coeff r) lam * (k : ℝ) ^ r) *
          modifiedMacdonaldWeight ν t lam k +
        (Pl lam).eval (k : ℝ) * deriv (fun u ↦ modifiedMacdonaldWeight ν t u k) lam) =
      fun k : ℕ ↦
        2 * (modPolyLamDeriv ν t lam n).eval (k : ℝ) *
          (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k +
        ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
          deriv (fun u ↦ modifiedMacdonaldWeight ν t u k) lam := by
    ext k
    have hev_eval : (fun u ↦ (Pl u).eval (k : ℝ)) =ᶠ[𝓝 lam]
        fun u ↦ ∑ r ∈ Finset.range (2 * n + 1), (Pl u).coeff r * (k : ℝ) ^ r :=
      Eventually.of_forall fun u ↦
        (Pl u).eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg_l u)) (k : ℝ)
    have hd1 : HasDerivAt (fun u ↦ (Pl u).eval (k : ℝ))
        (∑ r ∈ Finset.range (2 * n + 1), deriv (fun u ↦ (Pl u).coeff r) lam * (k : ℝ) ^ r)
        lam :=
      (HasDerivAt.fun_sum fun r _ ↦
        HasDerivAt.mul_const
          (DifferentiableAt.hasDerivAt
            ((hcoeff_l r (Nat.le_of_lt_succ (Finset.mem_range.mp ‹_›))).differentiableAt_one))
          _).congr_of_eventuallyEq hev_eval
    have hd_ev := hasDerivAt_eval_modifiedMacdonaldOrthoPoly_lam hν ht hlam0 hlam1 n (k : ℝ)
    have hd2 : HasDerivAt (fun u ↦ (Pl u).eval (k : ℝ))
        (2 * deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν t u n).eval (k : ℝ)) lam *
          (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) lam := by
      have heq2 : (fun u ↦ (Pl u).eval (k : ℝ)) =
          fun u ↦ (modifiedMacdonaldOrthoPoly ν t u n).eval (k : ℝ) *
            (modifiedMacdonaldOrthoPoly ν t u n).eval (k : ℝ) := by
        ext u; dsimp only [Pl]; simp
      rw [heq2]
      exact (hd_ev.mul hd_ev).congr_deriv (by rw [← hd_ev.deriv]; ring)
    rw [hd1.unique hd2, eval_modPolyLamDeriv_eq_deriv hν ht hlam0 hlam1 n (k : ℝ)]
    dsimp only [Pl]; simp only [eval_mul, sq]
  have hs_l1 : Summable (fun k : ℕ ↦
      2 * (modPolyLamDeriv ν t lam n).eval (k : ℝ) *
        (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k) :=
    summable_modified_poly_congr hν ht.le hlam0 hlam1
      (C 2 * modPolyLamDeriv ν t lam n * modifiedMacdonaldOrthoPoly ν t lam n)
      fun k ↦ by simp only [eval_mul, eval_C]
  have hs_wl : Summable (fun k : ℕ ↦
      ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
        deriv (fun u ↦ modifiedMacdonaldWeight ν t u k) lam) := by
    have heq : (fun k : ℕ ↦
        ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
          deriv (fun u ↦ modifiedMacdonaldWeight ν t u k) lam) =
        fun k : ℕ ↦
          (-t * ((modifiedMacdonaldOrthoPoly ν t lam n *
            modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
            macdonaldKernel ((k : ℝ) + ν) (lam * t) *
            (lam ^ k * (k : ℝ) ^ 0 / (k.factorial : ℝ)))) +
          ((1 / lam) * ((X * modifiedMacdonaldOrthoPoly ν t lam n *
            modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
            modifiedMacdonaldWeight ν t lam k)) := by
      ext k
      rw [deriv_modifiedMacdonaldWeight_lam ν ht hlam0 k, modifiedMacdonaldWeight_eq_kernel]
      simp only [eval_mul, eval_X, pow_zero, mul_one, sq]
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rcases k with _ | m
      · simp only [Nat.cast_zero, pow_zero, mul_one, zero_mul]
        field_simp [hfac, hlam0.ne']; ring
      · simp only [Nat.add_sub_cancel]; rw [pow_succ lam m]
        field_simp [hfac, hlam0.ne']
    rw [heq]
    exact (Summable.mul_left (-t) (summable_modified_shifted_kernel hν ht hlam0 hlam1
        (modifiedMacdonaldOrthoPoly ν t lam n * modifiedMacdonaldOrthoPoly ν t lam n) 0)).add
      (Summable.mul_left (1 / lam) (summable_eval_mul_weight hadm
        (X * modifiedMacdonaldOrthoPoly ν t lam n *
          modifiedMacdonaldOrthoPoly ν t lam n)))
  have hinner_l := discreteInner_modOrthoPoly_eq_div_of_natDegree_le hν ht.le hlam0 hlam1
    (natDegree_modPolyLamDeriv_le ν t lam n)
  have hcnl : (modPolyLamDeriv ν t lam n).coeff n =
      deriv (fun s ↦ modifiedLeadCoeff ν t s n) lam := by
    simp only [coeff_modPolyLamDeriv, le_refl, ↓reduceIte]
    congr 1; ext s; exact coeff_modifiedMacdonaldOrthoPoly_self ν t s n
  rw [hcnl] at hinner_l
  have hsum_l : ∑' k : ℕ, 2 * (modPolyLamDeriv ν t lam n).eval (k : ℝ) *
      (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      modifiedMacdonaldWeight ν t lam k =
      2 * (deriv (fun s ↦ modifiedLeadCoeff ν t s n) lam / modifiedLeadCoeff ν t lam n) := by
    have heq : (fun k : ℕ ↦ 2 * (modPolyLamDeriv ν t lam n).eval (k : ℝ) *
        (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k) =
        fun k : ℕ ↦ 2 * ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          (modPolyLamDeriv ν t lam n).eval (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k) := by ext k; ring
    rw [heq, tsum_mul_left, ← discreteInner_def, hinner_l]
  rw [hterm_l, hs_l1.tsum_add hs_wl, hsum_l] at hd0_l
  exact hd0_l

/-- Equation `(4.10)`: logarithmic transport derivative of the leading coefficient
`(1 / \alpha_n^\nu) (t ∂_t \alpha_n^\nu - lam ∂_lam \alpha_n^\nu) = h_n^\nu / 2`. -/
theorem transport_modifiedLeadCoeff_div_eq_half_recH {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    (1 / modifiedLeadCoeff ν t lam n) *
      (t * deriv (fun u ↦ modifiedLeadCoeff ν u lam n) t -
        lam * deriv (fun s ↦ modifiedLeadCoeff ν t s n) lam) =
      modifiedRecH ν t lam n / 2 := by
  have hadm := isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht.le hlam0 hlam1
  have hdt := tsum_deriv_time_sq_modifiedMacdonaldOrthoPoly hν ht hlam0 hlam1 n
  have hdl := tsum_deriv_lam_sq_modifiedMacdonaldOrthoPoly hν ht hlam0 hlam1 n
  have hs_wt : Summable (fun k : ℕ ↦
      ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
        deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t) := by
    have heq : (fun k : ℕ ↦
        ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
          deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t) =
        fun k : ℕ ↦ -lam * ((modifiedMacdonaldOrthoPoly ν t lam n *
          modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
          macdonaldKernel ((k : ℝ) + ν) (lam * t) *
          (lam ^ k * (k : ℝ) ^ 0 / (k.factorial : ℝ))) := by
      ext k; rw [deriv_modifiedMacdonaldWeight_time ν lam ht hlam0 k]
      simp only [eval_mul, pow_zero, mul_one, sq]; ring
    rw [heq]
    exact Summable.mul_left _ (summable_modified_shifted_kernel hν ht hlam0 hlam1
      (modifiedMacdonaldOrthoPoly ν t lam n * modifiedMacdonaldOrthoPoly ν t lam n) 0)
  have hs_wl : Summable (fun k : ℕ ↦
      ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
        deriv (fun u ↦ modifiedMacdonaldWeight ν t u k) lam) := by
    have heq : (fun k : ℕ ↦
        ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
          deriv (fun u ↦ modifiedMacdonaldWeight ν t u k) lam) =
        fun k : ℕ ↦
          (-t * ((modifiedMacdonaldOrthoPoly ν t lam n *
            modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
            macdonaldKernel ((k : ℝ) + ν) (lam * t) *
            (lam ^ k * (k : ℝ) ^ 0 / (k.factorial : ℝ)))) +
          ((1 / lam) * ((X * modifiedMacdonaldOrthoPoly ν t lam n *
            modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
            modifiedMacdonaldWeight ν t lam k)) := by
      ext k
      rw [deriv_modifiedMacdonaldWeight_lam ν ht hlam0 k, modifiedMacdonaldWeight_eq_kernel]
      simp only [eval_mul, eval_X, pow_zero, mul_one, sq]
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      rcases k with _ | m
      · simp only [Nat.cast_zero, pow_zero, mul_one, zero_mul]
        field_simp [hfac, hlam0.ne']; ring
      · simp only [Nat.add_sub_cancel]; rw [pow_succ lam m]
        field_simp [hfac, hlam0.ne']
    rw [heq]
    exact (Summable.mul_left (-t) (summable_modified_shifted_kernel hν ht hlam0 hlam1
        (modifiedMacdonaldOrthoPoly ν t lam n * modifiedMacdonaldOrthoPoly ν t lam n) 0)).add
      (Summable.mul_left (1 / lam) (summable_eval_mul_weight hadm
        (X * modifiedMacdonaldOrthoPoly ν t lam n *
          modifiedMacdonaldOrthoPoly ν t lam n)))
  have hw_comb : t * ∑' k : ℕ, ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
        deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t -
      lam * ∑' k : ℕ, ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
        deriv (fun u ↦ modifiedMacdonaldWeight ν t u k) lam =
      -modifiedRecH ν t lam n := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs_wt.mul_left t).tsum_sub (hs_wl.mul_left lam)]
    have heq : (fun k : ℕ ↦
        t * (((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
          deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t) -
        lam * (((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
          deriv (fun u ↦ modifiedMacdonaldWeight ν t u k) lam)) =
        fun k : ℕ ↦ -((k : ℝ) * ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 *
          modifiedMacdonaldWeight ν t lam k) := by
      ext k
      have htr := transport_modifiedMacdonaldWeight ν ht hlam0 k
      linear_combination ((modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ)) ^ 2 * htr
    rw [heq, tsum_neg, neg_inj, modifiedRecH_def, modifiedMacdonaldOrthoPoly_def]
    exact tsum_mul_sq_eval_discreteOrthoPoly hadm n
  have hlin : t * (2 * (deriv (fun u ↦ modifiedLeadCoeff ν u lam n) t /
        modifiedLeadCoeff ν t lam n)) -
      lam * (2 * (deriv (fun s ↦ modifiedLeadCoeff ν t s n) lam /
        modifiedLeadCoeff ν t lam n)) - modifiedRecH ν t lam n = 0 := by
    linear_combination t * hdt - lam * hdl - hw_comb
  have ha_ne : modifiedLeadCoeff ν t lam n ≠ 0 :=
    (modifiedLeadCoeff_pos hν ht.le hlam0 hlam1 n).ne'
  field_simp [ha_ne] at hlin ⊢; linarith

private lemma modPolyTransport_eq_half_recH {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    modPolyTransport ν t lam n =
      C (modifiedRecH ν t lam n / 2) * modifiedMacdonaldOrthoPoly ν t lam n := by
  rw [modPolyTransport_eq_leadCoeff_ratio hν ht hlam0 hlam1 n,
    transport_modifiedLeadCoeff_div_eq_half_recH hν ht hlam0 hlam1 n]

/-- Equation `(4.11)`: transport differential-difference equation
`t ∂_t Q_n(x; t, λ) - λ ∂_λ Q_n(x; t, λ) - q_n Q_{n-1}(x; t, λ) = (h_n / 2) Q_n(x; t, λ)`. -/
theorem transport_eval_modifiedMacdonaldOrthoPoly {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) (x : ℝ) :
    t * deriv (fun u ↦ (modifiedMacdonaldOrthoPoly ν u lam n).eval x) t -
      lam * deriv (fun s ↦ (modifiedMacdonaldOrthoPoly ν t s n).eval x) lam -
      modifiedRecQ ν t lam n * (modifiedMacdonaldOrthoPoly ν t lam (n - 1)).eval x =
      (modifiedRecH ν t lam n / 2) * (modifiedMacdonaldOrthoPoly ν t lam n).eval x := by
  rw [transport_eval_modifiedMacdonaldOrthoPoly_eq_leadCoeff_ratio hν ht hlam0 hlam1 n x,
    transport_modifiedLeadCoeff_div_eq_half_recH hν ht hlam0 hlam1 n]

private lemma transport_sublead_div_lead_eq_recQ_sq {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    t * deriv (fun u ↦ modifiedSubleadCoeff ν u lam n / modifiedLeadCoeff ν u lam n) t -
      lam * deriv (fun s ↦ modifiedSubleadCoeff ν t s n / modifiedLeadCoeff ν t s n) lam =
      modifiedRecQ ν t lam n ^ 2 := by
  have ha_ne : modifiedLeadCoeff ν t lam n ≠ 0 :=
    (modifiedLeadCoeff_pos hν ht.le hlam0 hlam1 n).ne'
  have hdt : deriv (fun u ↦ modifiedSubleadCoeff ν u lam n / modifiedLeadCoeff ν u lam n) t =
      (deriv (fun u ↦ modifiedSubleadCoeff ν u lam n) t * modifiedLeadCoeff ν t lam n -
        modifiedSubleadCoeff ν t lam n * deriv (fun u ↦ modifiedLeadCoeff ν u lam n) t) /
        modifiedLeadCoeff ν t lam n ^ 2 :=
    ((differentiableAt_modifiedSubleadCoeff_time hν ht hlam0 hlam1 n).hasDerivAt.div
      (differentiableAt_modifiedLeadCoeff_time hν ht hlam0 hlam1 n).hasDerivAt ha_ne).deriv
  have hdl : deriv (fun s ↦ modifiedSubleadCoeff ν t s n / modifiedLeadCoeff ν t s n) lam =
      (deriv (fun s ↦ modifiedSubleadCoeff ν t s n) lam * modifiedLeadCoeff ν t lam n -
        modifiedSubleadCoeff ν t lam n * deriv (fun s ↦ modifiedLeadCoeff ν t s n) lam) /
        modifiedLeadCoeff ν t lam n ^ 2 :=
    ((differentiableAt_modifiedSubleadCoeff_lam hν ht hlam0 hlam1 n).hasDerivAt.div
      (differentiableAt_modifiedLeadCoeff_lam hν ht hlam0 hlam1 n).hasDerivAt ha_ne).deriv
  rw [hdt, hdl]
  cases n with
  | zero =>
    rw [modifiedRecQ_zero, modifiedSubleadCoeff_def, discreteSubleadCoeff_zero]
    have h0t : deriv (fun u ↦ modifiedSubleadCoeff ν u lam 0) t = 0 := by
      have heq : (fun u ↦ modifiedSubleadCoeff ν u lam 0) = fun _ ↦ (0 : ℝ) := by
        ext u; rw [modifiedSubleadCoeff_def, discreteSubleadCoeff_zero]
      rw [heq, deriv_const]
    have h0l : deriv (fun s ↦ modifiedSubleadCoeff ν t s 0) lam = 0 := by
      have heq : (fun s ↦ modifiedSubleadCoeff ν t s 0) = fun _ ↦ (0 : ℝ) := by
        ext s; rw [modifiedSubleadCoeff_def, discreteSubleadCoeff_zero]
      rw [heq, deriv_const]
    rw [h0t, h0l]; ring
  | succ m =>
    have hc := congrArg (fun R : ℝ[X] ↦ R.coeff m)
      (modPolyTransport_eq_half_recH hν ht hlam0 hlam1 (m + 1))
    dsimp only [modPolyTransport] at hc
    simp only [coeff_sub, coeff_C_mul, coeff_modPolyTimeDeriv, coeff_modPolyLamDeriv,
      Nat.le_succ m, ↓reduceIte, Nat.add_sub_cancel,
      coeff_modifiedMacdonaldOrthoPoly_self, coeff_modifiedMacdonaldOrthoPoly_sub_one,
      modifiedRecQ_succ] at hc
    have h10 := transport_modifiedLeadCoeff_div_eq_half_recH hν ht hlam0 hlam1 (m + 1)
    rw [modifiedRecQ_succ]
    field_simp [ha_ne] at hc h10 ⊢
    have h2 : 2 * ((t * deriv (fun u ↦ modifiedSubleadCoeff ν u lam (m + 1)) t -
          lam * deriv (fun s ↦ modifiedSubleadCoeff ν t s (m + 1)) lam) *
            modifiedLeadCoeff ν t lam (m + 1) -
          modifiedSubleadCoeff ν t lam (m + 1) *
            (t * deriv (fun u ↦ modifiedLeadCoeff ν u lam (m + 1)) t -
              lam * deriv (fun s ↦ modifiedLeadCoeff ν t s (m + 1)) lam) -
          modifiedLeadCoeff ν t lam m ^ 2) = 0 := by
      linear_combination hc - modifiedSubleadCoeff ν t lam (m + 1) * h10
    linarith

/-- Equation `(4.12)`: Toda-type PDE for the diagonal recurrence coefficient
`t ∂_t h_n - λ ∂_λ h_n + q_{n+1}^2 - q_n^2 = 0`. -/
theorem transport_modifiedRecH_add_recQ_sq_sub_eq_zero {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    t * deriv (fun u ↦ modifiedRecH ν u lam n) t -
      lam * deriv (fun s ↦ modifiedRecH ν t s n) lam +
      modifiedRecQ ν t lam (n + 1) ^ 2 - modifiedRecQ ν t lam n ^ 2 = 0 := by
  have ha0_ne : modifiedLeadCoeff ν t lam n ≠ 0 :=
    (modifiedLeadCoeff_pos hν ht.le hlam0 hlam1 n).ne'
  have ha1_ne : modifiedLeadCoeff ν t lam (n + 1) ≠ 0 :=
    (modifiedLeadCoeff_pos hν ht.le hlam0 hlam1 (n + 1)).ne'
  have hdt0 := (differentiableAt_modifiedSubleadCoeff_time hν ht hlam0 hlam1 n).div
    (differentiableAt_modifiedLeadCoeff_time hν ht hlam0 hlam1 n) ha0_ne
  have hdt1 := (differentiableAt_modifiedSubleadCoeff_time hν ht hlam0 hlam1 (n + 1)).div
    (differentiableAt_modifiedLeadCoeff_time hν ht hlam0 hlam1 (n + 1)) ha1_ne
  have hdl0 := (differentiableAt_modifiedSubleadCoeff_lam hν ht hlam0 hlam1 n).div
    (differentiableAt_modifiedLeadCoeff_lam hν ht hlam0 hlam1 n) ha0_ne
  have hdl1 := (differentiableAt_modifiedSubleadCoeff_lam hν ht hlam0 hlam1 (n + 1)).div
    (differentiableAt_modifiedLeadCoeff_lam hν ht hlam0 hlam1 (n + 1)) ha1_ne
  have hHt : (fun u ↦ modifiedRecH ν u lam n) =
      fun u ↦ modifiedSubleadCoeff ν u lam n / modifiedLeadCoeff ν u lam n -
        modifiedSubleadCoeff ν u lam (n + 1) / modifiedLeadCoeff ν u lam (n + 1) := by
    ext u; exact modifiedRecH_eq_sub ν u lam n
  have hHl : (fun s ↦ modifiedRecH ν t s n) =
      fun s ↦ modifiedSubleadCoeff ν t s n / modifiedLeadCoeff ν t s n -
        modifiedSubleadCoeff ν t s (n + 1) / modifiedLeadCoeff ν t s (n + 1) := by
    ext s; exact modifiedRecH_eq_sub ν t s n
  have hd_sub_t :
      deriv (fun u ↦ modifiedSubleadCoeff ν u lam n / modifiedLeadCoeff ν u lam n -
        modifiedSubleadCoeff ν u lam (n + 1) / modifiedLeadCoeff ν u lam (n + 1)) t =
      deriv (fun u ↦ modifiedSubleadCoeff ν u lam n / modifiedLeadCoeff ν u lam n) t -
        deriv (fun u ↦ modifiedSubleadCoeff ν u lam (n + 1) /
          modifiedLeadCoeff ν u lam (n + 1)) t :=
    (hdt0.hasDerivAt.sub hdt1.hasDerivAt).deriv
  have hd_sub_l :
      deriv (fun s ↦ modifiedSubleadCoeff ν t s n / modifiedLeadCoeff ν t s n -
        modifiedSubleadCoeff ν t s (n + 1) / modifiedLeadCoeff ν t s (n + 1)) lam =
      deriv (fun s ↦ modifiedSubleadCoeff ν t s n / modifiedLeadCoeff ν t s n) lam -
        deriv (fun s ↦ modifiedSubleadCoeff ν t s (n + 1) /
          modifiedLeadCoeff ν t s (n + 1)) lam :=
    (hdl0.hasDerivAt.sub hdl1.hasDerivAt).deriv
  rw [hHt, hHl, hd_sub_t, hd_sub_l]
  linear_combination transport_sublead_div_lead_eq_recQ_sq hν ht hlam0 hlam1 n -
    transport_sublead_div_lead_eq_recQ_sq hν ht hlam0 hlam1 (n + 1)

/-- Equation `(4.13)`: Toda-type PDE for the squared off-diagonal recurrence coefficient
`t ∂_t (q_n^2) - λ ∂_λ (q_n^2) = q_n^2 (h_{n-1} - h_n)` for `1 ≤ n`. -/
theorem transport_modifiedRecQ_sq_eq {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 < t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {n : ℕ} (hn : 1 ≤ n) :
    t * deriv (fun u ↦ modifiedRecQ ν u lam n ^ 2) t -
      lam * deriv (fun s ↦ modifiedRecQ ν t s n ^ 2) lam =
      modifiedRecQ ν t lam n ^ 2 *
        (modifiedRecH ν t lam (n - 1) - modifiedRecH ν t lam n) := by
  have ha0_ne : modifiedLeadCoeff ν t lam (n - 1) ≠ 0 :=
    (modifiedLeadCoeff_pos hν ht.le hlam0 hlam1 (n - 1)).ne'
  have ha1_ne : modifiedLeadCoeff ν t lam n ≠ 0 :=
    (modifiedLeadCoeff_pos hν ht.le hlam0 hlam1 n).ne'
  have hne0 : n ≠ 0 := Nat.ne_of_gt hn
  have hqt : (fun u ↦ modifiedRecQ ν u lam n ^ 2) =
      fun u ↦ (modifiedLeadCoeff ν u lam (n - 1) / modifiedLeadCoeff ν u lam n) ^ 2 := by
    ext u
    rw [modifiedRecQ_def, discreteRecA_def, ite_eq_right hne0,
      ← modifiedLeadCoeff_def, ← modifiedLeadCoeff_def]
  have hql : (fun s ↦ modifiedRecQ ν t s n ^ 2) =
      fun s ↦ (modifiedLeadCoeff ν t s (n - 1) / modifiedLeadCoeff ν t s n) ^ 2 := by
    ext s
    rw [modifiedRecQ_def, discreteRecA_def, ite_eq_right hne0,
      ← modifiedLeadCoeff_def, ← modifiedLeadCoeff_def]
  have hd_rt := ((differentiableAt_modifiedLeadCoeff_time hν ht hlam0 hlam1 (n - 1)).hasDerivAt.div
    (differentiableAt_modifiedLeadCoeff_time hν ht hlam0 hlam1 n).hasDerivAt ha1_ne).pow 2
  have hd_rl := ((differentiableAt_modifiedLeadCoeff_lam hν ht hlam0 hlam1 (n - 1)).hasDerivAt.div
    (differentiableAt_modifiedLeadCoeff_lam hν ht hlam0 hlam1 n).hasDerivAt ha1_ne).pow 2
  have hdt : deriv (fun u ↦ (modifiedLeadCoeff ν u lam (n - 1) / modifiedLeadCoeff ν u lam n) ^ 2)
      t =
      ↑(2 : ℕ) * (modifiedLeadCoeff ν t lam (n - 1) / modifiedLeadCoeff ν t lam n) ^ (2 - 1) *
        ((deriv (fun u ↦ modifiedLeadCoeff ν u lam (n - 1)) t * modifiedLeadCoeff ν t lam n -
          modifiedLeadCoeff ν t lam (n - 1) * deriv (fun u ↦ modifiedLeadCoeff ν u lam n) t) /
          modifiedLeadCoeff ν t lam n ^ 2) := hd_rt.deriv
  have hdl : deriv (fun s ↦ (modifiedLeadCoeff ν t s (n - 1) / modifiedLeadCoeff ν t s n) ^ 2)
      lam =
      ↑(2 : ℕ) * (modifiedLeadCoeff ν t lam (n - 1) / modifiedLeadCoeff ν t lam n) ^ (2 - 1) *
        ((deriv (fun s ↦ modifiedLeadCoeff ν t s (n - 1)) lam * modifiedLeadCoeff ν t lam n -
          modifiedLeadCoeff ν t lam (n - 1) * deriv (fun s ↦ modifiedLeadCoeff ν t s n) lam) /
          modifiedLeadCoeff ν t lam n ^ 2) := hd_rl.deriv
  have h10_0 := transport_modifiedLeadCoeff_div_eq_half_recH hν ht hlam0 hlam1 (n - 1)
  have h10_1 := transport_modifiedLeadCoeff_div_eq_half_recH hν ht hlam0 hlam1 n
  rw [hqt, hql, hdt, hdl, modifiedRecQ_def, discreteRecA_def, ite_eq_right hne0,
    ← modifiedLeadCoeff_def, ← modifiedLeadCoeff_def]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [ha0_ne, ha1_ne] at h10_0 h10_1 ⊢
  linear_combination
    modifiedLeadCoeff ν t lam n * h10_0 - modifiedLeadCoeff ν t lam (n - 1) * h10_1

/-! ### Source erratum disproof for Eq. `(4.14)` and non-vacuity witnesses -/

section Erratum414

private lemma geom_third_weight_eq (k : ℕ) :
    modifiedMacdonaldWeight 0 0 (1 / 3) k = (1 / 3 : ℝ) ^ k := by
  rw [modifiedMacdonaldWeight_def, mul_zero,
    macdonaldWeight_zero_time (by norm_num : (-1 : ℝ) < 0)]
  have hG : Gamma ((k : ℝ) + 0 + 1) = (k.factorial : ℝ) := by
    rw [add_zero, add_comm, show (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring,
      Gamma_nat_eq_factorial]
  rw [hG]; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]

private lemma geom_third_moment_succ (m : ℕ) :
    ∑' k : ℕ, (k : ℝ) ^ (m + 1) * (1 / 3 : ℝ) ^ k =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (m + 1),
        ((m + 1).choose j : ℝ) * ∑' k : ℕ, (k : ℝ) ^ j * (1 / 3 : ℝ) ^ k := by
  have hs : ∀ j : ℕ, Summable (fun k : ℕ ↦ (k : ℝ) ^ j * (1 / 3 : ℝ) ^ k) := fun j ↦ by
    have hw : (fun k : ℕ ↦ (k : ℝ) ^ j * (1 / 3 : ℝ) ^ k) =
        fun k : ℕ ↦ (k : ℝ) ^ j * macdonaldWeight 0 0 (1 / 3) k := by
      ext k; rw [← geom_third_weight_eq, modifiedMacdonaldWeight_def, mul_zero]
    rw [hw]
    exact summable_pow_mul_macdonaldWeight (by norm_num : (-1 : ℝ) < 0) le_rfl
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) j
  have hshift := (hs (m + 1)).tsum_eq_zero_add
  simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), zero_mul, zero_add] at hshift
  have hexp : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 3 : ℝ) ^ (k + 1)) =
      fun k : ℕ ↦ (1 / 3 : ℝ) * ∑ j ∈ Finset.range (m + 2),
        ((m + 1).choose j : ℝ) * ((k : ℝ) ^ j * (1 / 3 : ℝ) ^ k) := by
    ext k; push_cast; rw [add_pow, pow_succ', Finset.sum_mul, Finset.mul_sum]
    simp only [one_pow, mul_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hexp, tsum_mul_left,
    Summable.tsum_finsetSum (fun j _ ↦ (hs j).mul_left _),
    Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at hshift
  simp only [one_mul, tsum_mul_left, mul_add] at hshift
  linear_combination (3 / 2 : ℝ) * hshift

private lemma geom_third_moments_0_to_3 :
    (∑' k : ℕ, (1 / 3 : ℝ) ^ k = 3 / 2) ∧
    (∑' k : ℕ, (k : ℝ) * (1 / 3 : ℝ) ^ k = 3 / 4) ∧
    (∑' k : ℕ, (k : ℝ) ^ 2 * (1 / 3 : ℝ) ^ k = 3 / 2) ∧
    (∑' k : ℕ, (k : ℝ) ^ 3 * (1 / 3 : ℝ) ^ k = 33 / 8) := by
  have hm0 : ∑' k : ℕ, (1 / 3 : ℝ) ^ k = 3 / 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hm0' : ∑' k : ℕ, (k : ℝ) ^ 0 * (1 / 3 : ℝ) ^ k = 3 / 2 := by simpa using hm0
  have hm1 : ∑' k : ℕ, (k : ℝ) * (1 / 3 : ℝ) ^ k = 3 / 4 := by
    have h := geom_third_moment_succ 0
    rw [Finset.sum_range_one] at h
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, hm0'] at h
    norm_num at h; exact h
  have hm1' : ∑' k : ℕ, (k : ℝ) ^ 1 * (1 / 3 : ℝ) ^ k = 3 / 4 := by simpa using hm1
  have hm2 : ∑' k : ℕ, (k : ℝ) ^ 2 * (1 / 3 : ℝ) ^ k = 3 / 2 := by
    have h := geom_third_moment_succ 1
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul, hm0', hm1'] at h
    norm_num at h; exact h
  have hm3 : ∑' k : ℕ, (k : ℝ) ^ 3 * (1 / 3 : ℝ) ^ k = 33 / 8 := by
    have h := geom_third_moment_succ 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_two_right,
      Nat.cast_one, one_mul, hm0', hm1', hm2] at h
    norm_num at h; exact h
  exact ⟨hm0, hm1, hm2, hm3⟩

private lemma geom_third_monic_and_norms :
    discreteMonicOrthoPoly (modifiedMacdonaldWeight 0 0 (1 / 3)) 0 = 1 ∧
    discreteMonicOrthoPoly (modifiedMacdonaldWeight 0 0 (1 / 3)) 1 = X - C (1 / 2) ∧
    discreteMonicOrthoPoly (modifiedMacdonaldWeight 0 0 (1 / 3)) 2 = X ^ 2 - C 3 * X + C (1 / 2) ∧
    discreteInner (modifiedMacdonaldWeight 0 0 (1 / 3)) 1 1 = 3 / 2 ∧
    discreteInner (modifiedMacdonaldWeight 0 0 (1 / 3))
      (X - C (1 / 2)) (X - C (1 / 2)) = 9 / 8 := by
  obtain ⟨hm0, hm1, hm2, hm3⟩ := geom_third_moments_0_to_3
  have hw_eq : modifiedMacdonaldWeight 0 0 (1 / 3) = fun k : ℕ ↦ (1 / 3 : ℝ) ^ k :=
    funext geom_third_weight_eq
  have hadm := isAdmissibleDiscreteWeight_modifiedMacdonaldWeight (by norm_num : (-1 : ℝ) < 0)
    le_rfl (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have hM0 : discreteMonicOrthoPoly (modifiedMacdonaldWeight 0 0 (1 / 3)) 0 = 1 :=
    discreteMonicOrthoPoly_zero _
  have h00 : discreteInner (modifiedMacdonaldWeight 0 0 (1 / 3)) 1 1 = 3 / 2 := by
    simp only [discreteInner_def, eval_one, one_mul, hw_eq, hm0]
  have h10 : discreteInner (modifiedMacdonaldWeight 0 0 (1 / 3)) X 1 = 3 / 4 := by
    simp only [discreteInner_def, eval_X, eval_one, mul_one, hw_eq, hm1]
  have hM1 : discreteMonicOrthoPoly (modifiedMacdonaldWeight 0 0 (1 / 3)) 1 = X - C (1 / 2) := by
    rw [discreteMonicOrthoPoly_def, Finset.sum_range_one, pow_one, hM0, h10, h00]; norm_num
  have h11 : discreteInner (modifiedMacdonaldWeight 0 0 (1 / 3)) (X - C (1 / 2)) (X - C (1 / 2)) =
      9 / 8 := by
    have hfun : (fun k : ℕ ↦ ((k : ℝ) - 1 / 2) * ((k : ℝ) - 1 / 2) * (1 / 3 : ℝ) ^ k) =
        fun k : ℕ ↦ ((k : ℝ) ^ 2 * (1 / 3 : ℝ) ^ k - (k : ℝ) * (1 / 3 : ℝ) ^ k) +
          (1 / 4 : ℝ) * (1 / 3 : ℝ) ^ k := by ext k; ring
    have hs := hadm.summable_pow_mul
    simp only [hw_eq] at hs
    have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * (1 / 3 : ℝ) ^ k) := by simpa using hs 1
    have hs2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * (1 / 3 : ℝ) ^ k) := hs 2
    have hs0 : Summable (fun k : ℕ ↦ (1 / 3 : ℝ) ^ k) := by simpa using hs 0
    simp only [discreteInner_def, eval_sub, eval_X, eval_C, hw_eq, hfun]
    rw [(hs2.sub hs1).tsum_add (hs0.mul_left _), hs2.tsum_sub hs1, tsum_mul_left, hm2, hm1, hm0]
    norm_num
  have h20 : discreteInner (modifiedMacdonaldWeight 0 0 (1 / 3)) (X ^ 2) 1 = 3 / 2 := by
    simp only [discreteInner_def, eval_pow, eval_X, eval_one, mul_one, hw_eq, hm2]
  have h21 : discreteInner (modifiedMacdonaldWeight 0 0 (1 / 3)) (X ^ 2) (X - C (1 / 2)) =
      27 / 8 := by
    have hfun : (fun k : ℕ ↦ (k : ℝ) ^ 2 * ((k : ℝ) - 1 / 2) * (1 / 3 : ℝ) ^ k) =
        fun k : ℕ ↦
          (k : ℝ) ^ 3 * (1 / 3 : ℝ) ^ k - (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * (1 / 3 : ℝ) ^ k) := by
      ext k; ring
    have hs := hadm.summable_pow_mul
    simp only [hw_eq] at hs
    simp only [discreteInner_def, eval_pow, eval_sub, eval_X, eval_C, hw_eq, hfun]
    rw [(hs 3).tsum_sub ((hs 2).mul_left _), tsum_mul_left, hm3, hm2]
    norm_num
  have hM2 : discreteMonicOrthoPoly (modifiedMacdonaldWeight 0 0 (1 / 3)) 2 =
      X ^ 2 - C 3 * X + C (1 / 2) := by
    rw [discreteMonicOrthoPoly_def, Finset.sum_range_succ, Finset.sum_range_one,
      hM0, hM1, h20, h00, h21, h11]
    norm_num
    have hC : (-1 : ℝ[X]) + C 3 * C (1 / 2) = C (1 / 2) := by
      rw [← C_1, ← map_neg, ← map_mul, ← map_add]; norm_num
    linear_combination hC
  exact ⟨hM0, hM1, hM2, h00, h11⟩

/-- Source erratum disproof for Eq. `(4.14)`: at $n = 1$, $\nu = 0$, $t = 0$, $\lambda = 1/3$,
$2 (q_1^0)^2 + h_1^0 \beta_1^0 / \alpha_1^0 = 1/4 \ne 0$. -/
theorem erratum_eq_4_14_counterexample :
    2 * modifiedRecQ 0 0 (1 / 3) 1 ^ 2 +
      modifiedRecH 0 0 (1 / 3) 1 * modifiedSubleadCoeff 0 0 (1 / 3) 1 /
        modifiedLeadCoeff 0 0 (1 / 3) 1 ≠ 0 := by
  obtain ⟨hM0, hM1, hM2, h00, h11⟩ := geom_third_monic_and_norms
  have ha0_sq : modifiedLeadCoeff 0 0 (1 / 3) 0 ^ 2 = 2 / 3 := by
    rw [modifiedLeadCoeff_def, discreteLeadCoeff_eq_one_div_sqrt, hM0, h00,
      one_div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have ha1_sq : modifiedLeadCoeff 0 0 (1 / 3) 1 ^ 2 = 8 / 9 := by
    rw [modifiedLeadCoeff_def, discreteLeadCoeff_eq_one_div_sqrt, hM1, h11,
      one_div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hba1 :
      modifiedSubleadCoeff 0 0 (1 / 3) 1 / modifiedLeadCoeff 0 0 (1 / 3) 1 = -1 / 2 := by
    simp only [modifiedSubleadCoeff_def, discreteSubleadCoeff_succ, modifiedLeadCoeff_def,
      discreteLeadCoeff_def, discreteOrthoPoly_def, coeff_C_mul, zero_add, hM1]
    have hsqrt : √(discreteInner (modifiedMacdonaldWeight 0 0 (1 / 3))
        (X - C (1 / 2)) (X - C (1 / 2))) ≠ 0 := by rw [h11]; positivity
    simp; field_simp [hsqrt]
  have hba2 : modifiedSubleadCoeff 0 0 (1 / 3) 2 / modifiedLeadCoeff 0 0 (1 / 3) 2 = -3 := by
    have h11_2 : (1 : ℕ) + 1 = 2 := rfl
    simp only [modifiedSubleadCoeff_def, discreteSubleadCoeff_succ, modifiedLeadCoeff_def,
      discreteLeadCoeff_def, discreteOrthoPoly_def, coeff_C_mul, h11_2, hM2]
    have hpos2 : 0 < discreteInner (modifiedMacdonaldWeight 0 0 (1 / 3))
        (X ^ 2 - C 3 * X + C (1 / 2)) (X ^ 2 - C 3 * X + C (1 / 2)) := by
      rw [← hM2]
      exact discreteInner_discreteMonicOrthoPoly_self_pos
        (isAdmissibleDiscreteWeight_modifiedMacdonaldWeight (by norm_num) le_rfl
          (by norm_num) (by norm_num)) 2
    have hsqrt : √(discreteInner (modifiedMacdonaldWeight 0 0 (1 / 3))
        (X ^ 2 - C 3 * X + C (1 / 2)) (X ^ 2 - C 3 * X + C (1 / 2))) ≠ 0 := by positivity
    simp; field_simp [hsqrt]
  have hq1_sq : modifiedRecQ 0 0 (1 / 3) 1 ^ 2 = 3 / 4 := by
    rw [modifiedRecQ_succ, div_pow, ha0_sq, ha1_sq]; norm_num
  have hh1 : modifiedRecH 0 0 (1 / 3) 1 = 5 / 2 := by
    rw [modifiedRecH_eq_sub, hba1, hba2]; norm_num
  rw [hq1_sq, hh1, mul_div_assoc, hba1]; norm_num

end Erratum414

/-! ### Intended-domain non-vacuity witnesses at $(\nu, t, \lambda) = (1/2, 1, 1/2)$ -/

/-- Non-vacuity witness in the interior domain (`-1 < ν`, `0 < t`, `0 < lam < 1`):
`modifiedMacdonaldWeight (1 / 2) 1 (1 / 2)` is admissible. -/
theorem isAdmissibleDiscreteWeight_modifiedMacdonaldWeight_half_one_half :
    IsAdmissibleDiscreteWeight (modifiedMacdonaldWeight (1 / 2) 1 (1 / 2)) :=
  isAdmissibleDiscreteWeight_modifiedMacdonaldWeight (by norm_num) zero_le_one
    (by norm_num) (by norm_num)

/-- Non-vacuity witness: strict positivity of `modifiedLeadCoeff (1 / 2) 1 (1 / 2) n`,
`modifiedRecQ (1 / 2) 1 (1 / 2) (n + 1)`, and `modifiedRecH (1 / 2) 1 (1 / 2) n`. -/
theorem modified_coeffs_pos_half_one_half (n : ℕ) :
    0 < modifiedLeadCoeff (1 / 2) 1 (1 / 2) n ∧
      0 < modifiedRecQ (1 / 2) 1 (1 / 2) (n + 1) ∧
      0 < modifiedRecH (1 / 2) 1 (1 / 2) n :=
  ⟨modifiedLeadCoeff_pos (by norm_num) zero_le_one (by norm_num) (by norm_num) n,
    modifiedRecQ_succ_pos (by norm_num) zero_le_one (by norm_num) (by norm_num) n,
    modifiedRecH_pos (by norm_num) zero_le_one (by norm_num) (by norm_num) n⟩

/-- Non-vacuity witness for Eq. `(4.11)` at the interior parameter point
$(\nu, t, \lambda) = (1/2, 1, 1/2)$. -/
theorem transport_modifiedMacdonaldOrthoPoly_half_one_half (n : ℕ) (x : ℝ) :
    1 * deriv (fun u ↦ (modifiedMacdonaldOrthoPoly (1 / 2) u (1 / 2) n).eval x) 1 -
      (1 / 2 : ℝ) * deriv (fun s ↦ (modifiedMacdonaldOrthoPoly (1 / 2) 1 s n).eval x) (1 / 2) -
      modifiedRecQ (1 / 2) 1 (1 / 2) n *
        (modifiedMacdonaldOrthoPoly (1 / 2) 1 (1 / 2) (n - 1)).eval x =
      (modifiedRecH (1 / 2) 1 (1 / 2) n / 2) *
        (modifiedMacdonaldOrthoPoly (1 / 2) 1 (1 / 2) n).eval x :=
  transport_eval_modifiedMacdonaldOrthoPoly (by norm_num) zero_lt_one
    (by norm_num) (by norm_num) n x

/-- Non-vacuity witness for the Toda PDE `(4.12)` at $(\nu, t, \lambda) = (1/2, 1, 1/2)$. -/
theorem toda_modifiedRecH_half_one_half (n : ℕ) :
    1 * deriv (fun u ↦ modifiedRecH (1 / 2) u (1 / 2) n) 1 -
      (1 / 2 : ℝ) * deriv (fun s ↦ modifiedRecH (1 / 2) 1 s n) (1 / 2) +
      modifiedRecQ (1 / 2) 1 (1 / 2) (n + 1) ^ 2 -
      modifiedRecQ (1 / 2) 1 (1 / 2) n ^ 2 = 0 :=
  transport_modifiedRecH_add_recQ_sq_sub_eq_zero (by norm_num) zero_lt_one
    (by norm_num) (by norm_num) n

end Papers.arxiv_2107_00943

end
