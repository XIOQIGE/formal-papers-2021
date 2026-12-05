module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2110_06168.Hessenberg
public import Papers.arxiv_2110_06168.SkewPolynomials
public import Papers.arxiv_2110_06168.WoldDecomposition
public import Papers.arxiv_2110_06168.Moments

/-!
# Time-Varying Polynomial Operators and Wold–Cramér Operator Representations

Connects the banded Hessenbergian Green's functions and fundamental solutions of `Hessenberg.lean`
with the skew lag-operator ring `TimeVaryingLagOp` of `SkewPolynomials.lean` and the $L^2$
Wold–Cramér decomposition of `WoldDecomposition.lean` and `Moments.lean`.

## Main declarations (in `Papers.arxiv_2110_06168`)

- Green and homogeneous operators: `xiOp`, `xiOp_eq_monicInv_arLagOp`, `xiOp_mul_arLagOp`,
  `arLagOp_mul_xiOp`, `xiPartOp`, `xiPartOp_one`, `xiHomOp`, `xiHomOp_one`,
  `tendsto_coeff_xiPartOp_atTop`, `tendsto_coeff_xiHomOp_atTop`.
- Moving-average and Wold–Cramér operators: `xiWoldOp`, `xiWoldOp_eq_xiOp_mul_maLagOp`, `xiMAOp`,
  `xiMAOp_zero_ma`, `xiMAOp_one`, `tendsto_coeff_xiMAOp_atTop`, `xiPartOp_mul_maLagOp`,
  `prop_poly_innovation_decomp`.
- Finite-horizon operator factorization and general polynomial representation:
  `xiPartOp_mul_arLagOp`, `theorem_general_polynomial_rep`,
  `theorem_general_polynomial_rep_pure_ar`, `general_polynomial_rep_iff_arma_explicit_rep`,
  `theorem_general_polynomial_rep_ae`, `theorem_general_polynomial_rep_Lp`.
- Analytic stability limits and Wold–Cramér polynomial operator representation:
  `tendsto_l1_tail_xiHomOp_atTop`, `tendsto_applySeq_xiHomOp_real`,
  `tendsto_applySeq_xiHomOp_real_of_det`, `tendsto_applySeq_xiHomOp_Lp`,
  `tendsto_applySeq_xiHomOp_Lp_of_det`, `tendsto_applySeq_xiPartOp_atTop`,
  `tendsto_applySeq_xiMAOp_Lp_atTop`, `woldCramerDet_eq_applySummable_xiOp`,
  `woldCramerRandLp_eq_applySeries_xiWoldOp`, `theorem_wold_polynomials`,
  `theorem_wold_polynomials_of_stable`.
- Non-vacuity witness: `altARMA11_polynomialOperators_witness`.

## Source correspondence & errata

Corresponds to `TimeVarying_Sept21.tex` (arXiv:2110.06168v1),
Sections 8.2–8.3 (`DEFKSIHOMPAR`, `KSIHOM`, `KSI`, `REFKSITPK`, `KSIq,t,s`, `KSIQTS`, `REMKSITQK`,
`PROPGen2b`, `Decompose`, `THEORGENERPOLYNOM`, `Gen2a`, `TheoremWoldPolynomials`, `KSIUncond`,
`WoldAgain`). In `REMKSITQK` (line 1378), the prose describes the second sum in
$\Xi_{t,q}^{(1)}(B)$ as $1 - \Theta_t(B)$ instead of $\Theta_t(B) - 1$, while the displayed
identity $\Xi_{t,q}^{(1)}(B) = \Theta_t(B)$ is exact (`xiMAOp_one`).
-/

@[expose] public section

namespace Papers.arxiv_2110_06168

open Finset Filter MeasureTheory ProbabilityTheory TimeVaryingLagOp
open scoped BigOperators Topology ProbabilityTheory

/-! ### 1. Green-Function and Homogeneous Polynomial Operators -/

section GreenAndHomOps
variable {R : Type*} [CommRing R]

/-- Infinite-order Green-function operator
$\Xi_t(B) = \sum_{r=0}^{\infty} \xi(t, t - r)\, B^r$. -/
noncomputable def xiOp (p : ℕ) (φ : ℕ → ℤ → R) : TimeVaryingLagOp R :=
  ⟨fun t r ↦ principalDet p φ t (t - (r : ℤ))⟩
/-- Definitional formula for `xiOp`. -/
theorem xiOp_def (p : ℕ) (φ : ℕ → ℤ → R) :
    xiOp p φ = ⟨fun t r ↦ principalDet p φ t (t - (r : ℤ))⟩ := rfl
@[simp, grind =]
theorem coeff_xiOp (p : ℕ) (φ : ℕ → ℤ → R) (t : ℤ) (r : ℕ) :
    (xiOp p φ).coeff t r = principalDet p φ t (t - (r : ℤ)) := rfl

/-- Exact algebraic inverse identification $\Xi_t(B) = \Phi_t^{-1}(B)$ in `TimeVaryingLagOp R`. -/
theorem xiOp_eq_monicInv_arLagOp (p : ℕ) (φ : ℕ → ℤ → R) :
    xiOp p φ = (arLagOp p φ).monicInv := by
  ext t n; rw [coeff_xiOp]
  exact (coeff_monicInv_arLagOp_eq_of_green_rec p φ (principalDet_self p φ)
    (fun _ _ h ↦ principalDet_of_lt p φ h)
    (fun _ _ h ↦ principalDet_forward_rec p φ h) t n).symm

/-- Left inverse law $\Xi_t(B) \circ \Phi_t(B) = 1$ in `TimeVaryingLagOp R`. -/
theorem xiOp_mul_arLagOp (p : ℕ) (φ : ℕ → ℤ → R) : xiOp p φ * arLagOp p φ = 1 := by
  rw [xiOp_eq_monicInv_arLagOp, monicInv_arLagOp_mul]

/-- Right inverse law $\Phi_t(B) \circ \Xi_t(B) = 1$ in `TimeVaryingLagOp R`. -/
theorem arLagOp_mul_xiOp (p : ℕ) (φ : ℕ → ℤ → R) : arLagOp p φ * xiOp p φ = 1 := by
  rw [xiOp_eq_monicInv_arLagOp, arLagOp_mul_monicInv]

@[simp] theorem xiOp_zero (φ : ℕ → ℤ → R) : xiOp 0 φ = 1 := by
  simpa only [arLagOp_zero, mul_one] using xiOp_mul_arLagOp 0 φ

/-- Finite-horizon particular-solution operator
$\Xi_t^{(k)}(B) = \sum_{r=0}^{k-1} \xi(t, t - r)\, B^r$. -/
noncomputable def xiPartOp (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) : TimeVaryingLagOp R :=
  (xiOp p φ).truncOp k
/-- Definitional formula for `xiPartOp`. -/
theorem xiPartOp_def (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) :
    xiPartOp p φ k = (xiOp p φ).truncOp k := rfl
@[simp, grind =]
theorem coeff_xiPartOp (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) (t : ℤ) (r : ℕ) :
    (xiPartOp p φ k).coeff t r = if r < k then principalDet p φ t (t - (r : ℤ)) else 0 := rfl

/-- Polynomial sum expansion $\Xi_t^{(k)}(B) = \sum_{r=0}^{k-1} \xi(t, t - r)\, B^r$. -/
theorem xiPartOp_eq_sum_range (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) :
    xiPartOp p φ k = ∑ r ∈ Finset.range k,
      ofTimeFun (fun t ↦ principalDet p φ t (t - (r : ℤ))) * (lagB : TimeVaryingLagOp R) ^ r := by
  ext t r; rw [coeff_xiPartOp, coeff_sum_range_ofTimeFun_mul_lagB_pow]

/-- `xiPartOp p φ k` has lag order bound `k` (all lags `≥ k` vanish, so degree `≤ k - 1`). -/
theorem hasLagOrderBound_xiPartOp (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) :
    (xiPartOp p φ k).HasLagOrderBound k := hasLagOrderBound_truncOp k (xiOp p φ)
/-- Every particular-solution operator `xiPartOp p φ k` has finite lag order. -/
instance instIsFiniteLagOpXiPartOp (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) :
    (xiPartOp p φ k).IsFiniteLagOp := (hasLagOrderBound_xiPartOp p φ k).isFiniteLagOp
@[simp] theorem xiPartOp_zero (p : ℕ) (φ : ℕ → ℤ → R) : xiPartOp p φ 0 = 0 := truncOp_zero _
@[simp] theorem xiPartOp_one (p : ℕ) (φ : ℕ → ℤ → R) : xiPartOp p φ 1 = 1 := by
  ext t r; rw [coeff_xiPartOp, coeff_one]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · simp [hr0, show ¬ r < 1 by omega]

/-- Agreement of `xiPartOp p φ k` with `xiOp p φ` on lags `r < k`. -/
theorem coeff_xiPartOp_eq_xiOp_of_lt (p : ℕ) (φ : ℕ → ℤ → R) (t : ℤ) {r k : ℕ} (hrk : r < k) :
    (xiPartOp p φ k).coeff t r = (xiOp p φ).coeff t r := by simp [hrk]

/-- Coefficientwise convergence $\Xi_t^{(k)}(B) \to \Xi_t(B)$ as $k \to \infty$. -/
theorem tendsto_coeff_xiPartOp_atTop [TopologicalSpace R] (p : ℕ) (φ : ℕ → ℤ → R)
    (t : ℤ) (r : ℕ) :
    Tendsto (fun k : ℕ ↦ (xiPartOp p φ k).coeff t r) atTop (nhds ((xiOp p φ).coeff t r)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (r + 1)] with k hk
  exact (coeff_xiPartOp_eq_xiOp_of_lt p φ t (by omega)).symm

/-- Finite-horizon homogeneous-solution operator
$\Xi_{t,p}^{[k]}(B) = 1 - \sum_{m=1}^{p} \xi^{(m)}(t, t - k)\, B^{k - 1 + m}$. -/
noncomputable def xiHomOp (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) : TimeVaryingLagOp R :=
  1 - ∑ m ∈ Finset.Icc 1 p,
    ofTimeFun (fun t ↦ fundamentalSol p φ m t (t - (k : ℤ))) *
      (lagB : TimeVaryingLagOp R) ^ (k - 1 + m)
/-- Definitional formula for `xiHomOp`. -/
theorem xiHomOp_def (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) :
    xiHomOp p φ k = 1 - ∑ m ∈ Finset.Icc 1 p,
      ofTimeFun (fun t ↦ fundamentalSol p φ m t (t - (k : ℤ))) *
        (lagB : TimeVaryingLagOp R) ^ (k - 1 + m) := rfl

@[simp, grind =]
theorem coeff_xiHomOp (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) (t : ℤ) (r : ℕ) :
    (xiHomOp p φ k).coeff t r =
      if r = 0 then 1
      else if k - 1 < r ∧ r ≤ k - 1 + p then
        -fundamentalSol p φ (r - (k - 1)) t (t - (k : ℤ))
      else 0 := by
  rw [xiHomOp_def, coeff_sub, coeff_one, coeff_sum]
  simp only [coeff_ofTimeFun_mul, coeff_lagB_pow, mul_ite, mul_one, mul_zero]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [↓reduceIte]; rw [Finset.sum_eq_zero, sub_zero]
    intro m hm; have := (Finset.mem_Icc.mp hm).1; exact ite_eq_right fun h ↦ by omega
  · rw [ite_eq_right hr0, ite_eq_right hr0, zero_sub]
    by_cases hrange : k - 1 < r ∧ r ≤ k - 1 + p
    · rw [ite_eq_left hrange]; congr 1
      rw [Finset.sum_eq_single (r - (k - 1))]
      · exact ite_eq_left (by omega)
      · intro m _ hne; exact ite_eq_right fun h ↦ hne (by omega)
      · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · rw [ite_eq_right hrange, Finset.sum_eq_zero, neg_zero]
      intro m hm; obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
      exact ite_eq_right fun h ↦ hrange ⟨by omega, by omega⟩

/-- Explicit coefficient formula for `xiHomOp p φ k` when `1 ≤ k`. -/
theorem coeff_xiHomOp_of_pos (p : ℕ) (φ : ℕ → ℤ → R) {k : ℕ} (hk : 1 ≤ k) (t : ℤ) (r : ℕ) :
    (xiHomOp p φ k).coeff t r =
      if r = 0 then 1
      else if k ≤ r ∧ r ≤ k - 1 + p then
        -fundamentalSol p φ (r + 1 - k) t (t - (k : ℤ))
      else 0 := by
  rw [coeff_xiHomOp]
  split_ifs with hr0 h1 h2
  · rfl
  · exact congrArg (-fundamentalSol p φ · t (t - (k : ℤ))) (by omega)
  · exfalso; omega
  · exfalso; omega
  · rfl

/-- `xiHomOp p φ k` has lag order bound `k - 1 + p + 1` (all lags `> k - 1 + p` vanish). -/
theorem hasLagOrderBound_xiHomOp (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) :
    (xiHomOp p φ k).HasLagOrderBound (k - 1 + p + 1) := fun t r hr ↦ by
  rw [coeff_xiHomOp]; simp [show r ≠ 0 by omega, show ¬ (k - 1 < r ∧ r ≤ k - 1 + p) by omega]

/-- For `1 ≤ k`, `xiHomOp p φ k` has lag order bound `k + p` (degree `≤ k - 1 + p`). -/
theorem hasLagOrderBound_xiHomOp_of_pos (p : ℕ) (φ : ℕ → ℤ → R) {k : ℕ} (hk : 1 ≤ k) :
    (xiHomOp p φ k).HasLagOrderBound (k + p) := by
  simpa only [show k - 1 + p + 1 = k + p by omega] using hasLagOrderBound_xiHomOp p φ k

/-- Every homogeneous-solution operator `xiHomOp p φ k` has finite lag order. -/
instance instIsFiniteLagOpXiHomOp (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) :
    (xiHomOp p φ k).IsFiniteLagOp := (hasLagOrderBound_xiHomOp p φ k).isFiniteLagOp

@[simp]
theorem xiHomOp_one (p : ℕ) (φ : ℕ → ℤ → R) : xiHomOp p φ 1 = arLagOp p φ := by
  rw [xiHomOp_def, arLagOp_def]; congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
  have hfun : (fun t ↦ fundamentalSol p φ m t (t - ((1 : ℕ) : ℤ))) = φ m :=
    funext fun t ↦ by simpa only [Nat.cast_one] using fundamentalSol_pred φ hm1 hmp t
  rw [hfun, Nat.sub_self, zero_add]

/-- Agreement of `xiHomOp p φ k` with `1` on lags `r < k`. -/
theorem coeff_xiHomOp_eq_one_of_lt (p : ℕ) (φ : ℕ → ℤ → R) (t : ℤ) {r k : ℕ} (hrk : r < k) :
    (xiHomOp p φ k).coeff t r = (1 : TimeVaryingLagOp R).coeff t r := by
  rw [coeff_xiHomOp, coeff_one]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · simp [hr0, show ¬ (k - 1 < r ∧ r ≤ k - 1 + p) by omega]

/-- Coefficientwise convergence $\Xi_{t,p}^{[k]}(B) \to 1$ as $k \to \infty$. -/
theorem tendsto_coeff_xiHomOp_atTop [TopologicalSpace R] (p : ℕ) (φ : ℕ → ℤ → R)
    (t : ℤ) (r : ℕ) :
    Tendsto (fun k : ℕ ↦ (xiHomOp p φ k).coeff t r) atTop
      (nhds ((1 : TimeVaryingLagOp R).coeff t r)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (r + 1)] with k hk
  exact (coeff_xiHomOp_eq_one_of_lt p φ t (by omega)).symm

end GreenAndHomOps

/-! ### 2. Moving-Average and Wold–Cramér Polynomial Operators -/

section MAAndWoldOps
variable {R : Type*} [CommRing R]

/-- Infinite-order Wold–Cramér operator
$\Xi_{t,q}(B) = \sum_{r=0}^{\infty} \xi_q(t, t - r)\, B^r$. -/
noncomputable def xiWoldOp (p q : ℕ) (φ θ : ℕ → ℤ → R) : TimeVaryingLagOp R :=
  ⟨fun t r ↦ maHessenbergCoeff p q φ θ t (t - (r : ℤ))⟩
/-- Definitional formula for `xiWoldOp`. -/
theorem xiWoldOp_def (p q : ℕ) (φ θ : ℕ → ℤ → R) :
    xiWoldOp p q φ θ = ⟨fun t r ↦ maHessenbergCoeff p q φ θ t (t - (r : ℤ))⟩ := rfl
@[simp, grind =]
theorem coeff_xiWoldOp (p q : ℕ) (φ θ : ℕ → ℤ → R) (t : ℤ) (r : ℕ) :
    (xiWoldOp p q φ θ).coeff t r = maHessenbergCoeff p q φ θ t (t - (r : ℤ)) := rfl

/-- Exact skew-product factorization $\Xi_{t,q}(B) = \Xi_t(B) \circ \Theta_t(B)$. -/
theorem xiWoldOp_eq_xiOp_mul_maLagOp (p q : ℕ) (φ θ : ℕ → ℤ → R) :
    xiWoldOp p q φ θ = xiOp p φ * maLagOp q θ := by
  ext t n
  rw [xiOp_eq_monicInv_arLagOp, coeff_monicInv_arLagOp_mul_maLagOp, coeff_xiWoldOp,
    maHessenbergCoeff_def]
  have hinv : ∀ j : ℕ, (arLagOp p φ).monicInv.coeff t j = principalDet p φ t (t - (j : ℤ)) :=
    fun j ↦ by rw [← xiOp_eq_monicInv_arLagOp, coeff_xiOp]
  rw [hinv n]; congr 1; symm
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left q n))]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hln : l ≤ n := le_trans (Finset.mem_Icc.mp hl).2 (min_le_right q n)
    rw [hinv (n - l), show t - (n : ℤ) + (l : ℤ) = t - ((n - l : ℕ) : ℤ) by omega]
  · intro l hl hnot; simp only [Finset.mem_Icc, not_and, not_le] at hl hnot
    have hlt : min q n < l := hnot hl.1
    rw [principalDet_of_lt _ _ (by omega), zero_mul]

/-- Exact rational skew factorization $\Xi_{t,q}(B) = \Phi_t^{-1}(B) \circ \Theta_t(B)$. -/
theorem xiWoldOp_eq_monicInv_arLagOp_mul_maLagOp (p q : ℕ) (φ θ : ℕ → ℤ → R) :
    xiWoldOp p q φ θ = (arLagOp p φ).monicInv * maLagOp q θ := by
  rw [xiWoldOp_eq_xiOp_mul_maLagOp, xiOp_eq_monicInv_arLagOp]

@[simp] theorem xiWoldOp_zero_ma (p : ℕ) (φ θ : ℕ → ℤ → R) : xiWoldOp p 0 φ θ = xiOp p φ := by
  rw [xiWoldOp_eq_xiOp_mul_maLagOp, maLagOp_zero, mul_one]

/-- Finite-horizon innovation operator
$\Xi_{t,q}^{(k)}(B) = \sum_{r=0}^{k-1} \xi_q(t, t - r)\, B^r +
\sum_{r=k}^{k-1+q} \xi_{t-k, q}(t, t - r)\, B^r$. -/
noncomputable def xiMAOp (p q : ℕ) (φ θ : ℕ → ℤ → R) (k : ℕ) : TimeVaryingLagOp R :=
  ⟨fun t r ↦
    if r < k then maHessenbergCoeff p q φ θ t (t - (r : ℤ))
    else if r < k + q then obsMaHessenbergCoeff p q φ θ (t - (k : ℤ)) t (t - (r : ℤ))
    else 0⟩
/-- Definitional formula for `xiMAOp`. -/
theorem xiMAOp_def (p q : ℕ) (φ θ : ℕ → ℤ → R) (k : ℕ) :
    xiMAOp p q φ θ k = ⟨fun t r ↦
      if r < k then maHessenbergCoeff p q φ θ t (t - (r : ℤ))
      else if r < k + q then obsMaHessenbergCoeff p q φ θ (t - (k : ℤ)) t (t - (r : ℤ))
      else 0⟩ := rfl
@[simp, grind =]
theorem coeff_xiMAOp (p q : ℕ) (φ θ : ℕ → ℤ → R) (k : ℕ) (t : ℤ) (r : ℕ) :
    (xiMAOp p q φ θ k).coeff t r =
      if r < k then maHessenbergCoeff p q φ θ t (t - (r : ℤ))
      else if r < k + q then obsMaHessenbergCoeff p q φ θ (t - (k : ℤ)) t (t - (r : ℤ))
      else 0 := rfl

/-- Two-part polynomial sum expansion of `xiMAOp p q φ θ k` for `1 ≤ k`. -/
theorem xiMAOp_eq_sum (p q : ℕ) (φ θ : ℕ → ℤ → R) {k : ℕ} (hk : 1 ≤ k) :
    xiMAOp p q φ θ k =
      (∑ r ∈ Finset.range k,
        ofTimeFun (fun t ↦ maHessenbergCoeff p q φ θ t (t - (r : ℤ))) *
          (lagB : TimeVaryingLagOp R) ^ r) +
      (∑ r ∈ Finset.Icc k (k - 1 + q),
        ofTimeFun (fun t ↦ obsMaHessenbergCoeff p q φ θ (t - (k : ℤ)) t (t - (r : ℤ))) *
          (lagB : TimeVaryingLagOp R) ^ r) := by
  ext t r
  rw [coeff_xiMAOp, coeff_add, coeff_sum_range_ofTimeFun_mul_lagB_pow, coeff_sum]
  simp only [coeff_ofTimeFun_mul, coeff_lagB_pow, mul_ite, mul_one, mul_zero]
  by_cases hrk : r < k
  · rw [ite_eq_left hrk, ite_eq_left hrk, Finset.sum_eq_zero, add_zero]
    intro j hj; exact ite_eq_right fun h ↦ by have := (Finset.mem_Icc.mp hj).1; omega
  · rw [ite_eq_right hrk, ite_eq_right hrk, zero_add]
    by_cases hrkq : r < k + q
    · rw [ite_eq_left hrkq, Finset.sum_eq_single r]
      · simp
      · intro j _ hne; exact ite_eq_right (ne_comm.mp hne)
      · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    · rw [ite_eq_right hrkq, Finset.sum_eq_zero]
      intro j hj; exact ite_eq_right fun h ↦ by have := (Finset.mem_Icc.mp hj).2; omega

/-- `xiMAOp p q φ θ k` has lag order bound `k + q` (degree `≤ k - 1 + q` for `1 ≤ k`). -/
theorem hasLagOrderBound_xiMAOp (p q : ℕ) (φ θ : ℕ → ℤ → R) (k : ℕ) :
    (xiMAOp p q φ θ k).HasLagOrderBound (k + q) := fun t r hr ↦ by
  rw [coeff_xiMAOp]; simp [show ¬ r < k by omega, show ¬ r < k + q by omega]
/-- Every finite-horizon innovation operator `xiMAOp p q φ θ k` has finite lag order. -/
instance instIsFiniteLagOpXiMAOp (p q : ℕ) (φ θ : ℕ → ℤ → R) (k : ℕ) :
    (xiMAOp p q φ θ k).IsFiniteLagOp := (hasLagOrderBound_xiMAOp p q φ θ k).isFiniteLagOp

/-- Exact skew-product factorization $\Xi_t^{(k)}(B) \circ \Theta_t(B) = \Xi_{t,q}^{(k)}(B)$. -/
theorem xiPartOp_mul_maLagOp (p q : ℕ) (φ θ : ℕ → ℤ → R) (k : ℕ) :
    xiPartOp p φ k * maLagOp q θ = xiMAOp p q φ θ k := by
  ext t n
  rw [xiPartOp_def, xiOp_eq_monicInv_arLagOp, coeff_truncOp_monicInv_arLagOp_mul_maLagOp,
    coeff_xiMAOp]
  by_cases hnk : n < k
  · rw [ite_eq_left hnk, ite_eq_left hnk, ← xiWoldOp_eq_monicInv_arLagOp_mul_maLagOp,
      coeff_xiWoldOp]
  · rw [ite_eq_right hnk, ite_eq_right hnk]
    by_cases hnkq : n < k + q
    · rw [ite_eq_left hnkq, ite_eq_left hnkq,
        obsMaHessenbergCoeff_of_le p q φ θ (by omega : t - (n : ℤ) ≤ t - (k : ℤ)),
        show (t - (k : ℤ) + 1 - (t - (n : ℤ))).toNat = n + 1 - k by omega]
      symm
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left q n))]
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hln : l ≤ n := le_trans (Finset.mem_Icc.mp hl).2 (min_le_right q n)
        rw [← xiOp_eq_monicInv_arLagOp, coeff_xiOp,
          show t - (n : ℤ) + (l : ℤ) = t - ((n - l : ℕ) : ℤ) by omega]
      · intro l hl hnot; simp only [Finset.mem_Icc, not_and, not_le] at hl hnot
        have hlt : min q n < l := hnot hl.1
        rw [principalDet_of_lt _ _ (by omega), zero_mul]
    · rw [ite_eq_right hnkq, ite_eq_right hnkq]

@[simp] theorem xiMAOp_zero (p q : ℕ) (φ θ : ℕ → ℤ → R) : xiMAOp p q φ θ 0 = 0 := by
  rw [← xiPartOp_mul_maLagOp, xiPartOp_zero, zero_mul]
@[simp] theorem xiMAOp_zero_ma (p : ℕ) (φ θ : ℕ → ℤ → R) (k : ℕ) :
    xiMAOp p 0 φ θ k = xiPartOp p φ k := by
  rw [← xiPartOp_mul_maLagOp, maLagOp_zero, mul_one]
@[simp] theorem xiMAOp_one (p q : ℕ) (φ θ : ℕ → ℤ → R) :
    xiMAOp p q φ θ 1 = maLagOp q θ := by
  rw [← xiPartOp_mul_maLagOp, xiPartOp_one, one_mul]

/-- Agreement of `xiMAOp p q φ θ k` with `xiWoldOp p q φ θ` on lags `r < k`. -/
theorem coeff_xiMAOp_eq_xiWoldOp_of_lt (p q : ℕ) (φ θ : ℕ → ℤ → R) (t : ℤ)
    {r k : ℕ} (hrk : r < k) :
    (xiMAOp p q φ θ k).coeff t r = (xiWoldOp p q φ θ).coeff t r := by simp [hrk]

/-- Coefficientwise convergence $\Xi_{t,q}^{(k)}(B) \to \Xi_{t,q}(B)$ as $k \to \infty$. -/
theorem tendsto_coeff_xiMAOp_atTop [TopologicalSpace R] (p q : ℕ) (φ θ : ℕ → ℤ → R)
    (t : ℤ) (r : ℕ) :
    Tendsto (fun k : ℕ ↦ (xiMAOp p q φ θ k).coeff t r) atTop
      (nhds ((xiWoldOp p q φ θ).coeff t r)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (r + 1)] with k hk
  exact (coeff_xiMAOp_eq_xiWoldOp_of_lt p q φ θ t (by omega)).symm

end MAAndWoldOps

/-! ### 3. Operator Factorizations, Innovation Decomposition, and General Polynomial Form -/

section FactorizationsAndAlgebraicReps
variable {R : Type*} [CommRing R]

/-- Exact finite-horizon skew factorization $\Xi_t^{(k)}(B) \circ \Phi_t(B) = \Xi_{t,p}^{[k]}(B)$
for $k \ge 1$. -/
theorem xiPartOp_mul_arLagOp (p : ℕ) (φ : ℕ → ℤ → R) {k : ℕ} (hk : 1 ≤ k) :
    xiPartOp p φ k * arLagOp p φ = xiHomOp p φ k := by
  ext t n
  rw [xiPartOp_def, xiOp_eq_monicInv_arLagOp, coeff_truncOp_monicInv_arLagOp_mul_arLagOp p φ t hk n,
    coeff_xiHomOp_of_pos p φ hk t n]
  by_cases hn0 : n = 0
  · simp [hn0]
  · rw [ite_eq_right hn0, ite_eq_right hn0]
    by_cases hnk : n < k
    · simp [hnk, show ¬ (k ≤ n ∧ n ≤ k - 1 + p) by omega]
    · rw [ite_eq_right hnk]
      by_cases hnkp : n < k + p
      · rw [ite_eq_left hnkp, ite_eq_left (⟨by omega, by omega⟩ : k ≤ n ∧ n ≤ k - 1 + p),
          fundamentalSol_of_lt p φ (n + 1 - k) (by omega : t - (k : ℤ) < t)]
        congr 1; rw [show p + 1 - (n + 1 - k) = p + k - n by omega]; symm
        rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right k (p + k - n)))]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrk : r ≤ k := le_trans (Finset.mem_Icc.mp hr).2 (min_le_left k (p + k - n))
          rw [← xiOp_eq_monicInv_arLagOp, coeff_xiOp, mul_comm,
            show n + 1 - k - 1 + r = n - k + r by omega,
            show t - (k : ℤ) + (r : ℤ) = t - ((k - r : ℕ) : ℤ) by omega]
        · intro r hr hnot; simp only [Finset.mem_Icc, not_and, not_le] at hr hnot
          have hlt : min k (p + k - n) < r := hnot hr.1
          rw [principalDet_of_lt _ _ (by omega), mul_zero]
      · rw [ite_eq_right hnkp, ite_eq_right (show ¬ (k ≤ n ∧ n ≤ k - 1 + p) by omega)]

/-- Evaluation of `xiPartOp p φ k` on any `R`-module sequence `x : ℤ → M` indexed by lag
`r ∈ [0, k)`. -/
theorem applySeq_xiPartOp {M : Type*} [AddCommMonoid M] [Module R M]
    (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) (x : ℤ → M) (t : ℤ) :
    (xiPartOp p φ k).applySeq x t =
      ∑ r ∈ Finset.range k, principalDet p φ t (t - (r : ℤ)) • x (t - (r : ℤ)) := by
  rw [applySeq_eq_evalUpTo (hasLagOrderBound_xiPartOp p φ k t), evalUpTo_apply]
  exact Finset.sum_congr rfl fun r hr ↦ by rw [coeff_xiPartOp, ite_eq_left (Finset.mem_range.mp hr)]

/-- Evaluation of `xiPartOp p φ k` indexed by time `r ∈ [t - k + 1, t]`. -/
theorem applySeq_xiPartOp_eq_sum_Icc {M : Type*} [AddCommMonoid M] [Module R M]
    (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) (x : ℤ → M) (t : ℤ) :
    (xiPartOp p φ k).applySeq x t =
      ∑ r ∈ Finset.Icc (t - (k : ℤ) + 1) t, principalDet p φ t r • x r := by
  rw [applySeq_xiPartOp]
  exact Finset.sum_nbij' (fun r ↦ t - (r : ℤ)) (fun r ↦ (t - r).toNat)
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hr; omega, by omega⟩)
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun r _ ↦ by omega) (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun _ _ ↦ rfl)

/-- For scalar sequences `x : ℤ → R`, `(xiPartOp p φ k).applySeq x t` equals `parSol`. -/
theorem applySeq_xiPartOp_eq_parSol (p : ℕ) (φ : ℕ → ℤ → R) (k : ℕ) (x : ℤ → R) (t : ℤ) :
    (xiPartOp p φ k).applySeq x t = parSol p φ x t (t - (k : ℤ)) := by
  rw [applySeq_xiPartOp_eq_sum_Icc, parSol_def]; simp only [smul_eq_mul]

/-- Evaluation of `xiHomOp p φ k` (`1 ≤ k`) on any `R`-module sequence `y : ℤ → M`. -/
theorem applySeq_xiHomOp {M : Type*} [AddCommGroup M] [Module R M]
    (p : ℕ) (φ : ℕ → ℤ → R) {k : ℕ} (hk : 1 ≤ k) (y : ℤ → M) (t : ℤ) :
    (xiHomOp p φ k).applySeq y t =
      y t - ∑ m ∈ Finset.Icc 1 p,
        fundamentalSol p φ m t (t - (k : ℤ)) • y ((t - (k : ℤ)) + 1 - (m : ℤ)) := by
  rw [applySeq_eq_evalUpTo (hasLagOrderBound_xiHomOp_of_pos p φ hk t), evalUpTo_apply,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + p), Nat.cast_zero,
    sub_zero, coeff_xiHomOp_of_pos p φ hk, ite_eq_left rfl, one_smul,
    show Finset.Ico 1 (k + p) = Finset.Ico 1 k ∪ Finset.Icc k (k - 1 + p) from by
      ext r; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega),
    Finset.sum_eq_zero (fun r hr ↦ by
      obtain ⟨hr1, hrk⟩ := Finset.mem_Ico.mp hr
      rw [coeff_xiHomOp_of_pos p φ hk, ite_eq_right (by omega), ite_eq_right (by omega),
        zero_smul]),
    zero_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_nbij' (fun r ↦ r + 1 - k) (fun m ↦ k - 1 + m)
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hr; omega,
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hm; omega,
      by have := Finset.mem_Icc.mp hm; omega⟩)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega)
    (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega) fun r hr ↦ ?_
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  rw [coeff_xiHomOp_of_pos p φ hk, ite_eq_right (by omega), ite_eq_left ⟨hr1, hr2⟩, neg_smul,
    show (t - (k : ℤ)) + 1 - ((r + 1 - k : ℕ) : ℤ) = t - (r : ℤ) by omega]

/-- For scalar sequences `y : ℤ → R` and `1 ≤ k`,
`(xiHomOp p φ k).applySeq y t = y t - homSol p φ y t (t - k)`. -/
theorem applySeq_xiHomOp_eq_sub_homSol (p : ℕ) (φ : ℕ → ℤ → R) {k : ℕ} (hk : 1 ≤ k)
    (y : ℤ → R) (t : ℤ) :
    (xiHomOp p φ k).applySeq y t = y t - homSol p φ y t (t - (k : ℤ)) := by
  rw [applySeq_xiHomOp p φ hk y t, homSol_def]; simp only [smul_eq_mul]

/-- Evaluation of `xiMAOp p q φ θ k` (`1 ≤ k`) on any `R`-module sequence `ε : ℤ → M`. -/
theorem applySeq_xiMAOp {M : Type*} [AddCommMonoid M] [Module R M]
    (p q : ℕ) (φ θ : ℕ → ℤ → R) {k : ℕ} (hk : 1 ≤ k) (ε : ℤ → M) (t : ℤ) :
    (xiMAOp p q φ θ k).applySeq ε t =
      (∑ r ∈ Finset.range k, maHessenbergCoeff p q φ θ t (t - (r : ℤ)) • ε (t - (r : ℤ))) +
      (∑ r ∈ Finset.Icc k (k - 1 + q),
        obsMaHessenbergCoeff p q φ θ (t - (k : ℤ)) t (t - (r : ℤ)) • ε (t - (r : ℤ))) := by
  rw [applySeq_eq_evalUpTo (hasLagOrderBound_xiMAOp p q φ θ k t), evalUpTo_apply,
    ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right k q),
    show Finset.Ico k (k + q) = Finset.Icc k (k - 1 + q) by
      ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
  congr 1
  · exact Finset.sum_congr rfl fun r hr ↦ by rw [coeff_xiMAOp, ite_eq_left (Finset.mem_range.mp hr)]
  · exact Finset.sum_congr rfl fun r hr ↦ by
      obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
      rw [coeff_xiMAOp, ite_eq_right (by omega), ite_eq_left (by omega)]

/-- Time-indexed evaluation of `xiMAOp p q φ θ k` (`1 ≤ k`) with `s = t - k`. -/
theorem applySeq_xiMAOp_eq_sum_Icc {M : Type*} [AddCommMonoid M] [Module R M]
    (p q : ℕ) (φ θ : ℕ → ℤ → R) {k : ℕ} (hk : 1 ≤ k) (ε : ℤ → M) (t : ℤ) :
    let s : ℤ := t - (k : ℤ)
    (xiMAOp p q φ θ k).applySeq ε t =
      (∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r • ε r) +
      (∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, obsMaHessenbergCoeff p q φ θ s t r • ε r) := by
  intro s; rw [applySeq_xiMAOp p q φ θ hk ε t]; congr 1
  · exact Finset.sum_nbij' (fun r ↦ t - (r : ℤ)) (fun r ↦ (t - r).toNat)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hr; omega, by omega⟩)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun r _ ↦ by omega) (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun _ _ ↦ rfl)
  · exact Finset.sum_nbij' (fun r ↦ t - (r : ℤ)) (fun r ↦ (t - r).toNat)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hr; omega,
        by have := Finset.mem_Icc.mp hr; omega⟩)
      (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hr; omega,
        by have := Finset.mem_Icc.mp hr; omega⟩)
      (fun r _ ↦ by omega) (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun _ _ ↦ rfl)

/-- **Polynomial innovation decomposition**: for any `R`-module innovation sequence `ε : ℤ → M`,
`u = (maLagOp q θ).applySeq ε`, and `1 ≤ k`,
$\Xi_t^{(k)}(B) \circ u_t = \Xi_{t,q}^{(k)}(B)\varepsilon_t =
\sum_{r=0}^{k-1} \xi_q(t, t - r)\,\varepsilon_{t-r} +
\sum_{r=k}^{k-1+q} \xi_{t-k,q}(t, t - r)\,\varepsilon_{t-r}$. -/
theorem prop_poly_innovation_decomp {M : Type*} [AddCommMonoid M] [Module R M]
    (p q : ℕ) (φ θ : ℕ → ℤ → R) {k : ℕ} (hk : 1 ≤ k) (ε : ℤ → M) (t : ℤ) :
    let u := (maLagOp q θ).applySeq ε
    (xiPartOp p φ k).applySeq u t = (xiMAOp p q φ θ k).applySeq ε t ∧
      (xiMAOp p q φ θ k).applySeq ε t =
        (∑ r ∈ Finset.range k, maHessenbergCoeff p q φ θ t (t - (r : ℤ)) • ε (t - (r : ℤ))) +
        (∑ r ∈ Finset.Icc k (k - 1 + q),
          obsMaHessenbergCoeff p q φ θ (t - (k : ℤ)) t (t - (r : ℤ)) • ε (t - (r : ℤ))) := by
  intro u; refine ⟨?_, applySeq_xiMAOp p q φ θ hk ε t⟩; dsimp only [u]
  rw [← congrFun (applySeq_mul (xiPartOp p φ k) (maLagOp q θ) ε) t, xiPartOp_mul_maLagOp]

/-- **General finite-horizon polynomial operator representation**: for any `R`-module sequences
`y, drift, ε : ℤ → M` satisfying the TV-ARMA($p, q$) difference equation on `[t - k + 1, t]` with
`1 ≤ k`,
$\Xi_{t,p}^{[k]}(B) y_t = \Xi_t^{(k)}(B) \circ [\varphi(t) + u_t] =
\Xi_t^{(k)}(B) \circ \varphi(t) + \Xi_{t,q}^{(k)}(B)\varepsilon_t$. -/
theorem theorem_general_polynomial_rep {M : Type*} [AddCommGroup M] [Module R M]
    {p q : ℕ} {φ θ : ℕ → ℤ → R} {y drift ε : ℤ → M} {t : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hy : ∀ r ∈ Finset.Icc (t - (k : ℤ) + 1) t,
      y r = drift r + (∑ m ∈ Finset.Icc 1 p, φ m r • y (r - (m : ℤ))) +
        (ε r + ∑ l ∈ Finset.Icc 1 q, θ l r • ε (r - (l : ℤ)))) :
    let u := (maLagOp q θ).applySeq ε
    (xiHomOp p φ k).applySeq y t = (xiPartOp p φ k).applySeq (fun r ↦ drift r + u r) t ∧
      (xiPartOp p φ k).applySeq (fun r ↦ drift r + u r) t =
        (xiPartOp p φ k).applySeq drift t + (xiMAOp p q φ θ k).applySeq ε t := by
  intro u
  refine ⟨?_, ?_⟩
  · rw [← xiPartOp_mul_arLagOp p φ hk, congrFun (applySeq_mul (xiPartOp p φ k) (arLagOp p φ) y) t,
      applySeq_xiPartOp_eq_sum_Icc, applySeq_xiPartOp_eq_sum_Icc]
    exact Finset.sum_congr rfl fun r hr ↦ by
      rw [(applySeq_tvarma_eq_iff p q φ θ y drift ε r).mpr (hy r hr)]
  · rw [applySeq_xiPartOp]; simp_rw [smul_add, Finset.sum_add_distrib]
    rw [← applySeq_xiPartOp, ← applySeq_xiPartOp, (prop_poly_innovation_decomp p q φ θ hk ε t).1]

/-- Pure AR($p$) specialization (`q = 0`) of `theorem_general_polynomial_rep`. -/
theorem theorem_general_polynomial_rep_pure_ar {M : Type*} [AddCommGroup M] [Module R M]
    {p : ℕ} {φ : ℕ → ℤ → R} {y drift ε : ℤ → M} {t : ℤ} {k : ℕ} (hk : 1 ≤ k)
    (hy : ∀ r ∈ Finset.Icc (t - (k : ℤ) + 1) t,
      y r = drift r + (∑ m ∈ Finset.Icc 1 p, φ m r • y (r - (m : ℤ))) + ε r) :
    (xiHomOp p φ k).applySeq y t =
      (xiPartOp p φ k).applySeq drift t + (xiPartOp p φ k).applySeq ε t := by
  have hrep := theorem_general_polynomial_rep (q := 0) (θ := fun _ _ ↦ (0 : R)) hk
    (fun r hr ↦ by simpa only [Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty,
      add_zero] using hy r hr)
  simpa only [xiMAOp_zero_ma] using hrep.1.trans hrep.2

/-- Exact logical equivalence between the finite-horizon polynomial operator representation and
the four-part explicit TV-ARMA($p, q$) Hessenbergian representation. -/
theorem general_polynomial_rep_iff_arma_explicit_rep (p q : ℕ) (φ θ : ℕ → ℤ → R)
    (y drift ε : ℤ → R) (t : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    let s : ℤ := t - (k : ℤ)
    (xiHomOp p φ k).applySeq y t =
        (xiPartOp p φ k).applySeq drift t + (xiMAOp p q φ θ k).applySeq ε t ↔
      y t = homSol p φ y t s +
        (∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) +
        (∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r * ε r) +
        (∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, obsMaHessenbergCoeff p q φ θ s t r * ε r) := by
  intro s
  rw [applySeq_xiHomOp_eq_sub_homSol p φ hk y t, applySeq_xiPartOp_eq_sum_Icc,
    applySeq_xiMAOp_eq_sum_Icc p q φ θ hk ε t]
  simp only [smul_eq_mul, sub_eq_iff_eq_add]
  constructor <;> intro h <;> rw [h] <;> ring

end FactorizationsAndAlgebraicReps

/-! ### 4. Stability Limits, Stochastic Polynomial Representation, and Wold–Cramér Operators -/

section AnalyticAndStochastic

private lemma tendsto_nat_sub_atBot (t : ℤ) : Tendsto (fun k : ℕ ↦ t - (k : ℤ)) atTop atBot :=
  tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr ⟨(t - b).toNat, fun k hk ↦ by omega⟩

private lemma toLpOrZero_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toLpOrZero μ (fun ω ↦ f ω + g ω) = toLpOrZero μ f + toLpOrZero μ g := by
  have hfg : MemLp (fun ω ↦ f ω + g ω) 2 μ := hf.add hg
  apply Lp.ext
  filter_upwards [coeFn_toLpOrZero_of_memLp hfg, Lp.coeFn_add (toLpOrZero μ f) (toLpOrZero μ g),
    coeFn_toLpOrZero_of_memLp hf, coeFn_toLpOrZero_of_memLp hg] with ω h1 ha hf' hg'
  rw [h1, ha, Pi.add_apply, hf', hg']

private lemma toLpOrZero_smul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (c : ℝ) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    toLpOrZero μ (fun ω ↦ c * f ω) = c • toLpOrZero μ f := by
  apply Lp.ext
  filter_upwards [coeFn_toLpOrZero_of_memLp (hf.const_mul c),
    Lp.coeFn_smul c (toLpOrZero μ f), coeFn_toLpOrZero_of_memLp hf] with ω hcf hsm hf'
  rw [hcf, hsm, Pi.smul_apply, smul_eq_mul, hf']

private lemma toLpOrZero_finset_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    toLpOrZero μ (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, toLpOrZero μ (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : MemLp (fun _ : Ω ↦ (0 : ℝ)) 2 μ := MemLp.zero
    apply Lp.ext
    filter_upwards [coeFn_toLpOrZero_of_memLp h0, Lp.coeFn_zero ℝ 2 μ] with ω hz1 hz2
    simpa only [Finset.sum_empty, Pi.zero_apply] using hz1.trans hz2.symm
  | @insert a s ha ih =>
    have ha_mem : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
    have hs_mem : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
      have h := memLp_finsetSum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      convert h using 1; ext ω; simp only [Finset.sum_apply]
    simp_rw [Finset.sum_insert ha]
    rw [toLpOrZero_add ha_mem hs_mem, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_homSol_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℕ} {φ : ℕ → ℤ → ℝ} {y : ℤ → Ω → ℝ}
    (hyL2 : ∀ r : ℤ, MemLp (y r) 2 μ) (t s : ℤ) :
    MemLp (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s) 2 μ := by
  have h := memLp_finsetSum' (Finset.Icc 1 p) fun m _ ↦
    (hyL2 (s + 1 - (m : ℤ))).const_mul (fundamentalSol p φ m t s)
  convert h using 1; ext ω; simp only [homSol_def, Finset.sum_apply]

private lemma toLpOrZero_homSol {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℕ} {φ : ℕ → ℤ → ℝ} {y : ℤ → Ω → ℝ}
    (hyL2 : ∀ r : ℤ, MemLp (y r) 2 μ) (t s : ℤ) :
    toLpOrZero μ (fun ω ↦ homSol p φ (fun r ↦ y r ω) t s) =
      ∑ m ∈ Finset.Icc 1 p, fundamentalSol p φ m t s • toLpOrZero μ (y (s + 1 - (m : ℤ))) := by
  change toLpOrZero μ (fun ω ↦ ∑ m ∈ Finset.Icc 1 p,
    fundamentalSol p φ m t s * y (s + 1 - (m : ℤ)) ω) = _
  rw [toLpOrZero_finset_sum (Finset.Icc 1 p) _ fun m _ ↦
    (hyL2 (s + 1 - (m : ℤ))).const_mul (fundamentalSol p φ m t s)]
  exact Finset.sum_congr rfl fun m _ ↦ toLpOrZero_smul _ (hyL2 _)

private lemma eventually_all_finset {Ω ι : Type*} {F : Filter Ω}
    (S : Finset ι) (P : ι → Ω → Prop) (h : ∀ r ∈ S, ∀ᶠ ω in F, P r ω) :
    ∀ᶠ ω in F, ∀ r ∈ S, P r ω := by
  classical
  induction S using Finset.induction with
  | empty => exact Filter.univ_mem' fun _ _ hr ↦ False.elim (Finset.notMem_empty _ hr)
  | @insert x s _ ih =>
    exact ((h x (Finset.mem_insert_self x s)).and
      (ih fun r hr ↦ h r (Finset.mem_insert_of_mem hr))).mono fun _ ⟨h1, h2⟩ r hr ↦ by
      rcases Finset.mem_insert.mp hr with rfl | hrs
      · exact h1
      · exact h2 r hrs

section StabilityLimits

/-- $\ell^1$ convergence of the non-constant tail of `xiHomOp p φ k` to `0` under deterministic
stability ($\phi_m$ uniformly bounded and $\xi(t, s) \to 0$ as $s \to -\infty$). -/
theorem tendsto_l1_tail_xiHomOp_atTop {p : ℕ} {φ : ℕ → ℤ → ℝ}
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∃ C : ℝ, ∀ r : ℤ, |φ m r| ≤ C)
    (hξ : ∀ t : ℤ, Tendsto (fun s : ℤ ↦ principalDet p φ t s) atBot (nhds 0)) (t : ℤ) :
    Tendsto (fun k : ℕ ↦ ∑ r ∈ Finset.Icc k (k - 1 + p), |(xiHomOp p φ k).coeff t r|)
      atTop (nhds 0) := by
  have hsum : Tendsto (fun k : ℕ ↦ ∑ m ∈ Finset.Icc 1 p,
      |fundamentalSol p φ m t (t - (k : ℤ))|) atTop (nhds 0) := by
    have h0 : ∑ _m ∈ Finset.Icc 1 p, (0 : ℝ) = 0 := by simp
    rw [← h0]; refine tendsto_finsetSum (Finset.Icc 1 p) fun m hm ↦ ?_
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp
      ((tendsto_fundamentalSol_atBot_zero hφ hξ t hm).comp (tendsto_nat_sub_atBot t))
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  refine Finset.sum_nbij' (fun m ↦ k - 1 + m) (fun r ↦ r + 1 - k)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hm; omega,
      by have := Finset.mem_Icc.mp hm; omega⟩)
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hr; omega,
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun m hm ↦ by have := Finset.mem_Icc.mp hm; omega)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) fun m hm ↦ ?_
  obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
  rw [coeff_xiHomOp_of_pos p φ hk t (k - 1 + m), ite_eq_right (by omega),
    ite_eq_left ⟨by omega, by omega⟩, abs_neg, show k - 1 + m + 1 - k = m by omega]

/-- Pointwise convergence `(xiHomOp p φ k).applySeq y t → y t` for bounded real sequences `y` when
each fundamental solution $\xi^{(m)}(t, s) \to 0$ as $s \to -\infty$. -/
theorem tendsto_applySeq_xiHomOp_real {p : ℕ} {φ : ℕ → ℤ → ℝ} {y : ℤ → ℝ} {t : ℤ}
    (hfund : ∀ m ∈ Finset.Icc 1 p, Tendsto (fun s : ℤ ↦ fundamentalSol p φ m t s) atBot (nhds 0))
    (hy : ∃ B : ℝ, ∀ r : ℤ, |y r| ≤ B) :
    Tendsto (fun k : ℕ ↦ (xiHomOp p φ k).applySeq y t) atTop (nhds (y t)) := by
  obtain ⟨B, hB⟩ := hy; let M : ℝ := max 0 B
  have hhom : Tendsto (fun k : ℕ ↦ homSol p φ y t (t - (k : ℤ))) atTop (nhds 0) := by
    have hmaj : Tendsto (fun k : ℕ ↦
        M * ∑ m ∈ Finset.Icc 1 p, |fundamentalSol p φ m t (t - (k : ℤ))|) atTop (nhds 0) := by
      have h0 : M * ∑ _m ∈ Finset.Icc 1 p, (0 : ℝ) = 0 := by simp
      rw [← h0]; refine (tendsto_finsetSum (Finset.Icc 1 p) fun m hm ↦ ?_).const_mul M
      simpa only [Function.comp_def, abs_zero] using
        (continuous_abs.tendsto 0).comp ((hfund m hm).comp (tendsto_nat_sub_atBot t))
    refine squeeze_zero_norm (fun k ↦ ?_) hmaj
    rw [Real.norm_eq_abs, homSol_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left ((hB _).trans (le_max_right 0 B)) (abs_nonneg _)
  have hdiff : Tendsto (fun k : ℕ ↦ y t - homSol p φ y t (t - (k : ℤ))) atTop (nhds (y t)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hhom
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (applySeq_xiHomOp_eq_sub_homSol p φ hk y t).symm

/-- Deterministic stability corollary: under bounded `φ`, $\xi(t, s) \to 0$, and bounded `y`,
`(xiHomOp p φ k).applySeq y t → y t` as $k \to \infty$. -/
theorem tendsto_applySeq_xiHomOp_real_of_det {p : ℕ} {φ : ℕ → ℤ → ℝ} {y : ℤ → ℝ}
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∃ C : ℝ, ∀ r : ℤ, |φ m r| ≤ C)
    (hξ : ∀ t : ℤ, Tendsto (fun s : ℤ ↦ principalDet p φ t s) atBot (nhds 0))
    (hy : ∃ B : ℝ, ∀ r : ℤ, |y r| ≤ B) (t : ℤ) :
    Tendsto (fun k : ℕ ↦ (xiHomOp p φ k).applySeq y t) atTop (nhds (y t)) :=
  tendsto_applySeq_xiHomOp_real (fun _ hm ↦ tendsto_fundamentalSol_atBot_zero hφ hξ t hm) hy

/-- $L^2(\mu)$ convergence `(xiHomOp p φ k).applySeq (toLpOrZero μ ∘ y) t → toLpOrZero μ (y t)`
under $L^2$ asymptotic stability. -/
theorem tendsto_applySeq_xiHomOp_Lp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℕ} {φ : ℕ → ℤ → ℝ} {y : ℤ → Ω → ℝ}
    (hyL2 : ∀ r : ℤ, MemLp (y r) 2 μ)
    (hstab : IsAsymptoticallyStableL2 p (fun m r _ ↦ φ m r) y μ) (t : ℤ) :
    Tendsto (fun k : ℕ ↦ (xiHomOp p φ k).applySeq (fun r ↦ toLpOrZero μ (y r)) t)
      atTop (nhds (toLpOrZero μ (y t))) := by
  have hhom : Tendsto (fun k : ℕ ↦
      toLpOrZero μ (fun ω ↦ homSol p φ (fun r ↦ y r ω) t (t - (k : ℤ)))) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq : Tendsto (fun k : ℕ ↦
        Real.sqrt (∫ ω, (homSol p φ (fun r ↦ y r ω) t (t - (k : ℤ))) ^ 2 ∂μ))
        atTop (nhds 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp ((hstab t).2.comp (tendsto_nat_sub_atBot t))
    refine hsq.congr fun k ↦ ?_
    rw [← norm_sq_toLpOrZero_eq_integral_sq (memLp_homSol_of_memLp hyL2 t (t - (k : ℤ))),
      Real.sqrt_sq (norm_nonneg _)]
  have hdiff : Tendsto (fun k : ℕ ↦ toLpOrZero μ (y t) -
      toLpOrZero μ (fun ω ↦ homSol p φ (fun r ↦ y r ω) t (t - (k : ℤ))))
      atTop (nhds (toLpOrZero μ (y t))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hhom
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [applySeq_xiHomOp p φ hk, toLpOrZero_homSol hyL2]

/-- $L^2(\mu)$ convergence of `xiHomOp p φ k` on `y` directly from deterministic stability
hypotheses (bounded `φ`, $L^2$-bounded `y`, and $\xi(t, s) \to 0$). -/
theorem tendsto_applySeq_xiHomOp_Lp_of_det {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℕ} {φ : ℕ → ℤ → ℝ} {y : ℤ → Ω → ℝ}
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∃ C : ℝ, ∀ r : ℤ, |φ m r| ≤ C)
    (hyL2 : ∀ r : ℤ, MemLp (y r) 2 μ)
    (hyB : ∃ B : ℝ, ∀ r : ℤ, ∫ ω, (y r ω) ^ 2 ∂μ ≤ B)
    (hξ : ∀ t : ℤ, Tendsto (fun s : ℤ ↦ principalDet p φ t s) atBot (nhds 0)) (t : ℤ) :
    Tendsto (fun k : ℕ ↦ (xiHomOp p φ k).applySeq (fun r ↦ toLpOrZero μ (y r)) t)
      atTop (nhds (toLpOrZero μ (y t))) :=
  tendsto_applySeq_xiHomOp_Lp hyL2 (theorem_asymptotic_stability_det hφ hyL2 hyB hξ) t

end StabilityLimits

section StochasticRepsAndWold
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
variable {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {drift : ℤ → ℝ} {ε y : ℤ → Ω → ℝ} {σSq : ℤ → ℝ}

/-- Almost-everywhere finite-horizon polynomial operator representation for any DTV-ARMA($p, q$)
solution `y`. -/
theorem theorem_general_polynomial_rep_ae (hsol : SolvesDTVARMA p q φ θ drift ε y μ)
    {k : ℕ} (hk : 1 ≤ k) (t : ℤ) :
    ∀ᵐ ω ∂μ,
      (xiHomOp p φ k).applySeq (fun r ↦ y r ω) t =
        (xiPartOp p φ k).applySeq (fun r ↦ drift r + maProcess q θ ε r ω) t ∧
      (xiPartOp p φ k).applySeq (fun r ↦ drift r + maProcess q θ ε r ω) t =
        (xiPartOp p φ k).applySeq drift t +
          (xiMAOp p q φ θ k).applySeq (fun r ↦ ε r ω) t := by
  have hall : ∀ᵐ ω ∂μ, ∀ r ∈ Finset.Icc (t - (k : ℤ) + 1) t,
      y r ω = drift r + (∑ m ∈ Finset.Icc 1 p, φ m r * y (r - (m : ℤ)) ω) +
        (ε r ω + ∑ l ∈ Finset.Icc 1 q, θ l r * ε (r - (l : ℤ)) ω) :=
    eventually_all_finset (Finset.Icc (t - (k : ℤ) + 1) t) _ fun r _ ↦ by
      filter_upwards [hsol r] with ω hω; simpa only [maProcess_apply] using hω
  filter_upwards [hall] with ω hω
  have hrep := theorem_general_polynomial_rep (R := ℝ) (M := ℝ)
    (φ := φ) (θ := θ) (y := fun r ↦ y r ω) (drift := drift) (ε := fun r ↦ ε r ω) hk
    (fun r hr ↦ by simpa only [smul_eq_mul] using hω r hr)
  have hu : (fun r ↦ drift r + (maLagOp q θ).applySeq (fun j ↦ ε j ω) r) =
      fun r ↦ drift r + maProcess q θ ε r ω := funext fun r ↦ by
    rw [applySeq_maLagOp, maProcess_apply]; simp only [smul_eq_mul]
  simpa only [hu] using hrep

/-- $L^2(\mu)$ finite-horizon polynomial operator representation for any $L^2$ solution of
DTV-ARMA($p, q$). -/
theorem theorem_general_polynomial_rep_Lp [IsFiniteMeasure μ]
    (hyL2 : ∀ r : ℤ, MemLp (y r) 2 μ) (hεL2 : ∀ r : ℤ, MemLp (ε r) 2 μ)
    (hsol : SolvesDTVARMA p q φ θ drift ε y μ) {k : ℕ} (hk : 1 ≤ k) (t : ℤ) :
    let yLp := fun r ↦ toLpOrZero μ (y r)
    let dLp := fun r ↦ toLpOrZero μ (fun _ ↦ drift r)
    let uLp := fun r ↦ toLpOrZero μ (maProcess q θ ε r)
    let εLp := fun r ↦ toLpOrZero μ (ε r)
    (xiHomOp p φ k).applySeq yLp t = (xiPartOp p φ k).applySeq (fun r ↦ dLp r + uLp r) t ∧
      (xiPartOp p φ k).applySeq (fun r ↦ dLp r + uLp r) t =
        (xiPartOp p φ k).applySeq dLp t + (xiMAOp p q φ θ k).applySeq εLp t := by
  intro yLp dLp uLp εLp
  have hsum_ma : ∀ r : ℤ, MemLp (fun ω ↦ ∑ l ∈ Finset.Icc 1 q, θ l r * ε (r - (l : ℤ)) ω) 2 μ :=
    fun r ↦ by
      have h := memLp_finsetSum' (Finset.Icc 1 q) fun l _ ↦ (hεL2 (r - (l : ℤ))).const_mul (θ l r)
      convert h using 1; ext ω; simp only [Finset.sum_apply]
  have hu_eq : uLp = (maLagOp q θ).applySeq εLp := by
    ext r : 1; dsimp only [uLp, εLp]; rw [applySeq_maLagOp]
    change toLpOrZero μ (fun ω ↦ ε r ω + ∑ l ∈ Finset.Icc 1 q, θ l r * ε (r - (l : ℤ)) ω) = _
    rw [toLpOrZero_add (hεL2 r) (hsum_ma r),
      toLpOrZero_finset_sum (Finset.Icc 1 q) _ fun l _ ↦ (hεL2 (r - (l : ℤ))).const_mul (θ l r)]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ toLpOrZero_smul _ (hεL2 _)
  have hLp_eq : ∀ r : ℤ, yLp r = dLp r + (∑ m ∈ Finset.Icc 1 p, φ m r • yLp (r - (m : ℤ))) +
      (εLp r + ∑ l ∈ Finset.Icc 1 q, θ l r • εLp (r - (l : ℤ))) := by
    intro r
    have hsum_ar : MemLp (fun ω ↦ ∑ m ∈ Finset.Icc 1 p, φ m r * y (r - (m : ℤ)) ω) 2 μ := by
      have h := memLp_finsetSum' (Finset.Icc 1 p) fun m _ ↦ (hyL2 (r - (m : ℤ))).const_mul (φ m r)
      convert h using 1; ext ω; simp only [Finset.sum_apply]
    have hma_mem : MemLp (maProcess q θ ε r) 2 μ := (hεL2 r).add (hsum_ma r)
    have hda_mem : MemLp (fun ω ↦ drift r + ∑ m ∈ Finset.Icc 1 p, φ m r * y (r - (m : ℤ)) ω) 2 μ :=
      (memLp_const (drift r)).add hsum_ar
    have hrhs_mem : MemLp (fun ω ↦ drift r +
        (∑ m ∈ Finset.Icc 1 p, φ m r * y (r - (m : ℤ)) ω) + maProcess q θ ε r ω) 2 μ :=
      hda_mem.add hma_mem
    have hy_eq : yLp r = toLpOrZero μ (fun ω ↦ drift r +
        (∑ m ∈ Finset.Icc 1 p, φ m r * y (r - (m : ℤ)) ω) + maProcess q θ ε r ω) := by
      apply Lp.ext
      filter_upwards [coeFn_toLpOrZero_of_memLp (hyL2 r),
        coeFn_toLpOrZero_of_memLp hrhs_mem, hsol r] with ω h1 h2 hs
      rw [h1, h2, hs]
    rw [hy_eq, toLpOrZero_add hda_mem hma_mem, toLpOrZero_add (memLp_const (drift r)) hsum_ar,
      toLpOrZero_finset_sum (Finset.Icc 1 p) _ fun m _ ↦ (hyL2 (r - (m : ℤ))).const_mul (φ m r),
      show toLpOrZero μ (maProcess q θ ε r) = (maLagOp q θ).applySeq εLp r from congrFun hu_eq r,
      applySeq_maLagOp]
    congr 2; exact Finset.sum_congr rfl fun m _ ↦ toLpOrZero_smul _ (hyL2 _)
  have hrep :=
    theorem_general_polynomial_rep (R := ℝ) (M := Lp ℝ 2 μ) (t := t) hk fun r _ ↦ hLp_eq r
  simpa only [← hu_eq] using hrep

/-- Exact identification of `woldCramerDet` with the infinite-series action of `xiOp`. -/
theorem woldCramerDet_eq_applySummable_xiOp (p : ℕ) (φ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ) (t : ℤ) :
    woldCramerDet p φ drift t = (xiOp p φ).applySummable drift t := rfl

/-- Exact identification of `woldCramerRandLp` with the infinite-series action of `xiWoldOp`. -/
theorem woldCramerRandLp_eq_applySeries_xiWoldOp (p q : ℕ) (φ θ : ℕ → ℤ → ℝ)
    (ε : ℤ → Ω → ℝ) (μ : Measure Ω) (t : ℤ) :
    woldCramerRandLp p q φ θ ε μ t =
      (xiWoldOp p q φ θ).applySeries (fun r ↦ toLpOrZero μ (ε r)) t := rfl

/-- Convergence of the finite-horizon drift operator action
`(xiPartOp p φ k).applySeq drift t → (xiOp p φ).applySummable drift t` as $k \to \infty$. -/
theorem tendsto_applySeq_xiPartOp_atTop (habs : HasAbsSummableGreen p φ) {Bd : ℝ}
    (hd : ∀ r : ℤ, |drift r| ≤ Bd) (t : ℤ) :
    Tendsto (fun k : ℕ ↦ (xiPartOp p φ k).applySeq drift t) atTop
      (nhds ((xiOp p φ).applySummable drift t)) := by
  refine (summable_principalDet_mul_drift habs hd t).hasSum.tendsto_sum_nat.congr fun k ↦ ?_
  rw [applySeq_xiPartOp]; simp only [smul_eq_mul]

/-- $L^2(\mu)$ convergence of the finite-horizon MA operator action
`(xiMAOp p q φ θ k).applySeq εLp t → (xiWoldOp p q φ θ).applySeries εLp t` as $k \to \infty$. -/
theorem tendsto_applySeq_xiMAOp_Lp_atTop [IsProbabilityMeasure μ]
    (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ r : ℤ, |θ l r| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    Tendsto (fun k : ℕ ↦ (xiMAOp p q φ θ k).applySeq (fun r ↦ toLpOrZero μ (ε r)) t) atTop
      (nhds ((xiWoldOp p q φ θ).applySeries (fun r ↦ toLpOrZero μ (ε r)) t)) := by
  have hmain : Tendsto (fun k : ℕ ↦ ∑ r ∈ Finset.range k,
      maHessenbergCoeff p q φ θ t (t - (r : ℤ)) • toLpOrZero μ (ε (t - (r : ℤ)))) atTop
      (nhds ((xiWoldOp p q φ θ).applySeries (fun r ↦ toLpOrZero μ (ε r)) t)) := by
    rw [← woldCramerRandLp_eq_applySeries_xiWoldOp, woldCramerRandLp_def]
    exact ((summable_woldCramerRandLp_iff hε t).mpr
      (summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t)).hasSum.tendsto_sum_nat
  have htail : Tendsto (fun k : ℕ ↦ ∑ r ∈ Finset.Icc (t - (k : ℤ) + 1 - (q : ℤ)) (t - (k : ℤ)),
      obsMaHessenbergCoeff p q φ θ (t - (k : ℤ)) t r • toLpOrZero μ (ε r)) atTop (nhds 0) :=
    (tendsto_obsMa_tail_L2_zero habs.tendsto_atBot_zero hθ hε t).comp (tendsto_nat_sub_atBot t)
  have hcomb := hmain.add htail; rw [add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [applySeq_xiMAOp p q φ θ hk]; congr 1
  refine Finset.sum_nbij' (fun r ↦ (t - r).toNat) (fun r ↦ t - (r : ℤ))
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hr; omega,
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hr; omega,
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun r _ ↦ by omega) fun r hr ↦ ?_
  have := Finset.mem_Icc.mp hr; rw [show t - ((t - r).toNat : ℤ) = r by omega]

/-- **Wold–Cramér polynomial operator theorem**: under absolute summability of the Green function,
bounded drift and moving-average coefficients, and an innovation process `ε`,
1. $\Xi_t(B) = \Phi_t^{-1}(B)$ and $\Xi_{t,q}(B) = \Phi_t^{-1}(B) \circ \Theta_t(B)$ w.r.t. $\circ$,
2. both infinite-order operator series converge unconditionally (in $\mathbb{R}$ and in $L^2(\mu)$),
3. `woldCramerProcess` solves DTV-ARMA($p, q$) and satisfies
   $y_t = \Xi_t(B) \circ \varphi(t) + \Xi_{t,q}(B)\varepsilon_t$ in $L^2(\mu)$, and
4. $\mathbb{E}[y_t] = \Xi_t(B) \circ \varphi(t)$. -/
theorem theorem_wold_polynomials [IsProbabilityMeasure μ]
    (habs : HasAbsSummableGreen p φ) {Bd Bθ : ℝ}
    (hd : ∀ r : ℤ, |drift r| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ r : ℤ, |θ l r| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    xiOp p φ = (arLagOp p φ).monicInv ∧
      xiWoldOp p q φ θ = (arLagOp p φ).monicInv * maLagOp q θ ∧
      Summable (fun r : ℕ ↦ (xiOp p φ).coeff t r * drift (t - (r : ℤ))) ∧
      Summable (fun r : ℕ ↦ (xiWoldOp p q φ θ).coeff t r • toLpOrZero μ (ε (t - (r : ℤ)))) ∧
      SolvesDTVARMA p q φ θ drift ε (woldCramerProcess p q φ θ drift ε μ) μ ∧
      woldCramerLp p q φ θ drift ε μ t =
        toLpOrZero μ (fun _ ↦ (xiOp p φ).applySummable drift t) +
          (xiWoldOp p q φ θ).applySeries (fun r ↦ toLpOrZero μ (ε r)) t ∧
      ∫ ω, woldCramerProcess p q φ θ drift ε μ t ω ∂μ = (xiOp p φ).applySummable drift t := by
  refine ⟨xiOp_eq_monicInv_arLagOp p φ, xiWoldOp_eq_monicInv_arLagOp_mul_maLagOp p q φ θ,
    summable_principalDet_mul_drift habs hd t,
    (summable_woldCramerRandLp_iff hε t).mpr
      (summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t),
    solvesDTVARMA_woldCramerProcess habs hd hθ hε, ?_, ?_⟩
  · rw [woldCramerLp_def, woldCramerDet_eq_applySummable_xiOp,
      woldCramerRandLp_eq_applySeries_xiWoldOp]
  · rw [integral_woldCramerProcess habs hθ hε t, ← woldCramerDet_def,
      woldCramerDet_eq_applySummable_xiOp]

/-- Uniqueness corollary: every $L^2$-asymptotically stable solution `y` of DTV-ARMA($p, q$)
admits the exact Wold–Cramér polynomial operator representation in $L^2(\mu)$ and unconditional
expectation $\mathbb{E}[y_t] = \Xi_t(B) \circ \varphi(t)$. -/
theorem theorem_wold_polynomials_of_stable [IsProbabilityMeasure μ]
    (habs : HasAbsSummableGreen p φ) {Bd Bθ : ℝ}
    (hd : ∀ r : ℤ, |drift r| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ r : ℤ, |θ l r| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (hyL2 : ∀ r : ℤ, MemLp (y r) 2 μ)
    (hsol : SolvesDTVARMA p q φ θ drift ε y μ)
    (hstab : IsAsymptoticallyStableL2 p (fun m r _ ↦ φ m r) y μ) (t : ℤ) :
    toLpOrZero μ (y t) =
        toLpOrZero μ (fun _ ↦ (xiOp p φ).applySummable drift t) +
          (xiWoldOp p q φ θ).applySeries (fun r ↦ toLpOrZero μ (ε r)) t ∧
      ∫ ω, y t ω ∂μ = (xiOp p φ).applySummable drift t := by
  have hae := theorem_woldCramer_unique habs hd hθ hε hyL2 hsol hstab t
  have hlp : toLpOrZero μ (y t) = woldCramerLp p q φ θ drift ε μ t := by
    apply Lp.ext
    filter_upwards [coeFn_toLpOrZero_of_memLp (hyL2 t), hae] with ω h1 h2
    rw [h1, h2, woldCramerProcess_def]
  have hwold := theorem_wold_polynomials habs hd hθ hε t
  exact ⟨hlp.trans hwold.2.2.2.2.2.1, (integral_congr_ae hae).trans hwold.2.2.2.2.2.2⟩

end StochasticRepsAndWold

end AnalyticAndStochastic

/-! ### 5. Concrete Non-Vacuity Witness (Alternating TV-ARMA(1, 1)) -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on the genuinely time-varying alternating ARMA($1, 1$) model
($\phi_1(t) \in \{1/2, 1/4\}$, $\theta_1(t) = 1/3$, $\varphi(t) = 1$, Rademacher innovations on
$\mathbb{Z} \to \mathrm{Bool}$): verifies two-sided skew inversion, finite-horizon operator
factorizations at $k = 2$, explicit non-zero time-varying operator coefficients at $t = 0$, the
Wold–Cramér operator identity with mean $\Xi_0(B) \circ \varphi(0) = 12/7$, and $L^2(\mu)$
operator convergence as $k \to \infty$. -/
theorem altARMA11_polynomialOperators_witness :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    let φ : ℕ → ℤ → ℝ := fun m t ↦ if m = 1 then (if t % 2 = 0 then 1 / 2 else 1 / 4) else 0
    let θ : ℕ → ℤ → ℝ := fun l _ ↦ if l = 1 then 1 / 3 else 0
    let drift : ℤ → ℝ := fun _ ↦ 1
    let y : ℤ → (ℤ → Bool) → ℝ := woldCramerProcess 1 1 φ θ drift rademacherCoordProcess μ
    xiOp 1 φ * arLagOp 1 φ = 1 ∧
      xiWoldOp 1 1 φ θ = xiOp 1 φ * maLagOp 1 θ ∧
      xiPartOp 1 φ 2 * arLagOp 1 φ = xiHomOp 1 φ 2 ∧
      xiPartOp 1 φ 2 * maLagOp 1 θ = xiMAOp 1 1 φ θ 2 ∧
      (xiOp 1 φ).coeff 0 1 = 1 / 2 ∧
      (xiOp 1 φ).coeff 0 2 = 1 / 8 ∧
      (xiWoldOp 1 1 φ θ).coeff 0 1 = 5 / 6 ∧
      (xiHomOp 1 φ 2).coeff 0 2 = -(1 / 8) ∧
      (xiOp 1 φ).applySummable drift 0 = 12 / 7 ∧
      woldCramerLp 1 1 φ θ drift rademacherCoordProcess μ 0 =
        toLpOrZero μ (fun _ ↦ (xiOp 1 φ).applySummable drift 0) +
          (xiWoldOp 1 1 φ θ).applySeries (fun r ↦ toLpOrZero μ (rademacherCoordProcess r)) 0 ∧
      Tendsto (fun k : ℕ ↦ (xiHomOp 1 φ k).applySeq (fun r ↦ toLpOrZero μ (y r)) 0)
        atTop (nhds (woldCramerLp 1 1 φ θ drift rademacherCoordProcess μ 0)) ∧
      Tendsto (fun k : ℕ ↦
          (xiMAOp 1 1 φ θ k).applySeq (fun r ↦ toLpOrZero μ (rademacherCoordProcess r)) 0)
        atTop (nhds ((xiWoldOp 1 1 φ θ).applySeries
          (fun r ↦ toLpOrZero μ (rademacherCoordProcess r)) 0)) := by
  intro μ φ θ drift y
  have hw := altARMA11_woldCramer_witness
  have habs : HasAbsSummableGreen 1 φ := hw.1.hasAbsSummableGreen
  have hstab : IsAsymptoticallyStableL2 1 (fun m r _ ↦ φ m r) y μ := hw.2.2.1
  have hmean : ∫ ω, y 0 ω ∂μ = 12 / 7 := hw.2.2.2.1
  have hε := isInnovationProcess_rademacherCoordProcess
  have hd : ∀ r : ℤ, |drift r| ≤ (1 : ℝ) := fun _ ↦ by dsimp [drift]; norm_num
  have hθ : ∀ l ∈ Finset.Icc 1 1, ∀ r : ℤ, |θ l r| ≤ (1 / 3 : ℝ) := fun l hl _ ↦ by
    obtain rfl : l = 1 := by simp only [Finset.mem_Icc] at hl; omega
    dsimp [θ]; norm_num
  have hwold := theorem_wold_polynomials (μ := μ) habs hd hθ hε 0
  have hxi1 : principalDet 1 φ 0 (-1) = 1 / 2 := by
    rw [principalDet_arOne φ (by omega), show Finset.Icc (-1 + 1 : ℤ) 0 = {0} by decide,
      Finset.prod_singleton]
    simp [φ]
  have hxi2 : principalDet 1 φ 0 (-2) = 1 / 8 := by
    rw [principalDet_arOne φ (by omega), show Finset.Icc (-2 + 1 : ℤ) 0 = {-1, 0} by decide,
      Finset.prod_pair (by decide)]
    dsimp [φ]; norm_num
  have hcoeff_xi1 : (xiOp 1 φ).coeff 0 1 = 1 / 2 := by
    simpa only [coeff_xiOp, Nat.cast_one, zero_sub] using hxi1
  have hcoeff_xi2 : (xiOp 1 φ).coeff 0 2 = 1 / 8 := by
    simpa only [coeff_xiOp, Nat.cast_ofNat, zero_sub] using hxi2
  have hcoeff_w1 : (xiWoldOp 1 1 φ θ).coeff 0 1 = 5 / 6 := by
    rw [coeff_xiWoldOp, maHessenbergCoeff_def, Finset.Icc_self, Finset.sum_singleton]
    norm_num [hxi1, principalDet_self, θ]
  have hcoeff_h2 : (xiHomOp 1 φ 2).coeff 0 2 = -(1 / 8) := by
    rw [coeff_xiHomOp_of_pos 1 φ (by omega : 1 ≤ 2) 0 2]
    norm_num [fundamentalSol_one, hxi2]
  have hlim_hom : Tendsto (fun k : ℕ ↦ (xiHomOp 1 φ k).applySeq (fun r ↦ toLpOrZero μ (y r)) 0)
      atTop (nhds (woldCramerLp 1 1 φ θ drift rademacherCoordProcess μ 0)) := by
    have h := tendsto_applySeq_xiHomOp_Lp
      (memLp_woldCramerProcess 1 1 φ θ drift rademacherCoordProcess μ) hstab 0
    rwa [toLpOrZero_woldCramerProcess] at h
  exact ⟨xiOp_mul_arLagOp 1 φ, xiWoldOp_eq_xiOp_mul_maLagOp 1 1 φ θ,
    xiPartOp_mul_arLagOp 1 φ (by omega), xiPartOp_mul_maLagOp 1 1 φ θ 2,
    hcoeff_xi1, hcoeff_xi2, hcoeff_w1, hcoeff_h2,
    hwold.2.2.2.2.2.2.symm.trans hmean, hwold.2.2.2.2.2.1, hlim_hom,
    tendsto_applySeq_xiMAOp_Lp_atTop habs hθ hε 0⟩

end NonVacuityWitness

end Papers.arxiv_2110_06168
