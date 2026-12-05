module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of the
   Bateman and Havelock functions of large order and argument", arXiv:2109.00529,
   https://arxiv.org/abs/2109.00529. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00529.SaddleLaplace

/-!
# Riccati Polynomial-ODE Phase Residuals for $C_k(a)$, $B_k$, and $\tilde{c}_k(\rho)$

This module bridges the recursive Lagrange-inversion coefficient sequences defined in
`Papers.arxiv_2109_00529.Coefficients` (`coeffC`, `coeffBNorm`, `coeffB`, and `coeffSaddleNorm`)
to the polynomial-phase Laplace theorem `hasPoincareExpansion_polynomial_laplace` in
`Papers.arxiv_2109_00529.SaddleLaplace` via the Riccati differential equations for $\tanh$ and
$\tan$:

1. **Cauchy Product Factorization (`sum_range_mul_sum_range_eq_add_pow_mul`)**:
   - Exact algebraic factorization of the product of two truncated power series
     $\left(\sum_{i=0}^M a_i w^{q i}\right)\left(\sum_{j=0}^M b_j w^{q j}\right)$ into its
     degree-$\le M$ Cauchy convolution plus $w^{q(M+1)}$ times a continuous polynomial remainder.
2. **Imaginary-Axis Inversion Residual (`exists_phase_rem_coeffC`)**:
   - For $a \ne 1$ and $Y_M(w) = \sum_{k=0}^M \frac{C_k(a)}{2k+1} w^{2k+1}$, proves via
     $\frac{\mathrm{d}}{\mathrm{d}y}\tanh y = 1 - \tanh^2 y$ and `norm_le_of_deriv_le_linear` that
     $|a Y_M(w) - \tanh(Y_M(w)) - (a - 1) w| \le C |w|^{2M+3}$ near $w = 0$.
3. **Coalesced Double-Saddle Residual (`exists_phase_rem_coeffB`)**:
   - For $a = 1$ and $U_M(w) = \sum_{k=0}^M \frac{B_k}{2k+1} w^{2k+1}$, proves via
     $\frac{\mathrm{d}}{\mathrm{d}u}\tan u = 1 + \tan^2 u$ and `norm_le_of_deriv_le_linear` that
     $\|\psi(1, U_M(w)) + w^3\| \le C |w|^{2M+5}$ near $w = 0$.
4. **Quadratic-Saddle Residual (`exists_phase_rem_coeffSaddleNorm`)**:
   - For any complex saddle point $u_0 \in \text{stripS}$ with $1 + \tan^2 u_0 = \alpha$ and
     $\rho = \frac{\alpha}{2 \tan^2 u_0}$, proves that the degree-$M$ polynomial approximation
     $U_M(w) = u_0 + \sigma \sum_{k=0}^M \frac{\tilde{c}_k(\rho)}{k+1} (\zeta w)^{k+1}$ satisfies
     $\|\tan(U_M(w)) - \tan u_0 - \alpha (U_M(w) - u_0) - \alpha \sigma (\zeta w)^2\| \le
     C |w|^{M+3}$ near $w = 0$.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Set
open scoped Topology Real BigOperators Interval

namespace Papers.arxiv_2109_00529

/-! ### 1. Truncated Cauchy Product Factorization -/

/-- Endpoint splitting for a `Fin (k + 2)` sum:
$\sum_{j : \text{Fin}(k+2)} f(j) =
f(0) + \left(\sum_{j : \text{Fin } k} f(j + 1)\right) + f(k + 1)$. -/
theorem sum_fin_succ_succ {R : Type*} [AddCommMonoid R] (k : ℕ) (f : ℕ → R) :
    (∑ j : Fin (k + 2), f j.1) = f 0 + (∑ j : Fin k, f (j.1 + 1)) + f (k + 1) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp

/-- Restriction of a `range (M + 1)` sum with guard `i ≤ m` (where $m \le M$) to a
`Fin (m + 1)` sum. -/
theorem sum_range_ite_le_eq_sum_fin {R : Type*} [AddCommMonoid R] {M m : ℕ} (hm : m ≤ M)
    (f : ℕ → R) :
    (∑ i ∈ Finset.range (M + 1), if i ≤ m then f i else 0) =
      ∑ i : Fin (m + 1), f i.1 := by
  have hsplit : M + 1 = (m + 1) + (M - m) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hleft :
      (∑ i ∈ Finset.range (m + 1), if i ≤ m then f i else 0) =
        ∑ i ∈ Finset.range (m + 1), f i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    simp only [hi, ↓reduceIte]
  have hright :
      (∑ i ∈ Finset.range (M - m), if m + 1 + i ≤ m then f (m + 1 + i) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnot : ¬(m + 1 + i ≤ m) := by omega
    simp only [hnot, ↓reduceIte]
  rw [hleft, hright, add_zero, ← Fin.sum_univ_eq_sum_range]

/-- Restriction of a `Fin (M + 1)` sum with guard `i.1 ≤ m` (where $m \le M$) to a
`Fin (m + 1)` sum. -/
theorem sum_fin_ite_le_eq_sum_fin {R : Type*} [AddCommMonoid R] {M m : ℕ} (hm : m ≤ M)
    (f : ℕ → R) :
    (∑ i : Fin (M + 1), if i.1 ≤ m then f i.1 else 0) =
      ∑ i : Fin (m + 1), f i.1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i ≤ m then f i else 0),
    sum_range_ite_le_eq_sum_fin hm f]

/-- Double-sum grouping identity: the terms $(i, j) \in \text{range}(M+1)^2$ with $i + j \le M$
group into the Cauchy convolution sum $\sum_{k=0}^M \sum_{i : \text{Fin}(k+1)} F(i, k - i)$. -/
theorem sum_range_mul_sum_range_le {R : Type*} [AddCommMonoid R] (M : ℕ) (F : ℕ → ℕ → R) :
    (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
      if i + j ≤ M then F i j else 0) =
      ∑ k ∈ Finset.range (M + 1), ∑ i : Fin (k + 1), F i.1 (k - i.1) := by
  have h1 :
      ∀ i j : ℕ,
        (if i + j ≤ M then F i j else 0) =
          ∑ k ∈ Finset.range (M + 1), if i + j = k then F i j else 0 := by
    intro i j
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  simp_rw [h1]
  have hswap1 :
      (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        ∑ k ∈ Finset.range (M + 1), if i + j = k then F i j else 0) =
        ∑ i ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
          ∑ j ∈ Finset.range (M + 1), if i + j = k then F i j else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  have hinner :
      ∀ i ∈ Finset.range (M + 1),
        (∑ j ∈ Finset.range (M + 1), if i + j = k then F i j else 0) =
          if i ≤ k then F i (k - i) else 0 := by
    intro i _
    by_cases hik : i ≤ k
    · simp only [hik, ↓reduceIte]
      have hcongr :
          (∑ j ∈ Finset.range (M + 1), if i + j = k then F i j else 0) =
            ∑ j ∈ Finset.range (M + 1), if j = k - i then F i (k - i) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = k - i
        · subst hj
          have hadd : i + (k - i) = k := Nat.add_sub_of_le hik
          simp only [hadd, ↓reduceIte]
        · have hne : i + j ≠ k := by omega
          simp only [hne, hj, ↓reduceIte]
      have hmem : k - i ∈ Finset.range (M + 1) := by
        rw [Finset.mem_range]
        omega
      rw [hcongr, Finset.sum_ite_eq']
      simp only [hmem, ↓reduceIte]
    · simp only [hik, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i + j ≠ k := by omega
      simp only [hne, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner, sum_range_ite_le_eq_sum_fin hk (fun i ↦ F i (k - i))]

/-- Exact Cauchy product factorization of two degree-$M$ power series in $w^q$:
$\left(\sum_{i=0}^M a_i w^{q i}\right)\left(\sum_{j=0}^M b_j w^{q j}\right) =
\sum_{k=0}^M \left(\sum_{i : \text{Fin}(k+1)} a_i b_{k-i}\right) w^{q k} + w^{q(M+1)} R(w)$. -/
theorem sum_range_mul_sum_range_eq_add_pow_mul {R : Type*} [CommRing R] (q M : ℕ)
    (a b : ℕ → R) (w : R) :
    (∑ i ∈ Finset.range (M + 1), a i * w ^ (q * i)) *
        (∑ j ∈ Finset.range (M + 1), b j * w ^ (q * j)) =
      (∑ k ∈ Finset.range (M + 1),
        (∑ i : Fin (k + 1), a i.1 * b (k - i.1)) * w ^ (q * k)) +
        w ^ (q * (M + 1)) *
          ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
            (if M < i + j then a i * b j else 0) * w ^ (q * (i + j - (M + 1))) := by
  rw [Finset.sum_mul_sum]
  have hsplit :
      (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
        (a i * w ^ (q * i)) * (b j * w ^ (q * j))) =
        (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          if i + j ≤ M then a i * b j * w ^ (q * (i + j)) else 0) +
        (∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
          if M < i + j then a i * b j * w ^ (q * (i + j)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (a i * w ^ (q * i)) * (b j * w ^ (q * j)) = a i * b j * w ^ (q * (i + j)) := by
      rw [mul_add, pow_add]
      ring
    rw [hpow]
    by_cases hij : i + j ≤ M
    · have hnot : ¬(M < i + j) := by omega
      simp only [hij, hnot, ↓reduceIte, add_zero]
    · have hlt : M < i + j := by omega
      simp only [hij, hlt, ↓reduceIte, zero_add]
  rw [hsplit, sum_range_mul_sum_range_le M (fun i j ↦ a i * b j * w ^ (q * (i + j)))]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : M < i + j
    · simp only [hij, ↓reduceIte]
      have hexp : q * (i + j) = q * (M + 1) + q * (i + j - (M + 1)) := by
        rw [← mul_add, Nat.add_sub_of_le hij]
      rw [hexp, pow_add]
      ring
    · simp only [hij, ↓reduceIte, zero_mul, mul_zero]

/-! ### 2. Imaginary-Axis Inversion Residual for $C_k(a)$ (Sections 3.1, 3.2, and 4) -/

/-- The truncated degree-$2M+1$ imaginary-axis polynomial
$Y_M(a, w) = \sum_{k=0}^M \frac{C_k(a)}{2k + 1} w^{2k+1}$. -/
def coeffCPoly (a : ℝ) (M : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1), (coeffC a k / (2 * (k : ℝ) + 1)) * w ^ (2 * k + 1)

theorem coeffCPoly_def (a : ℝ) (M : ℕ) (w : ℝ) :
    coeffCPoly a M w =
      ∑ k ∈ Finset.range (M + 1), (coeffC a k / (2 * (k : ℝ) + 1)) * w ^ (2 * k + 1) := by
  rfl

/-- The formal derivative $Y_M'(a, w) = \sum_{k=0}^M C_k(a) w^{2k}$ of `coeffCPoly a M`. -/
def coeffCPolyDeriv (a : ℝ) (M : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1), coeffC a k * w ^ (2 * k)

theorem coeffCPolyDeriv_def (a : ℝ) (M : ℕ) (w : ℝ) :
    coeffCPolyDeriv a M w = ∑ k ∈ Finset.range (M + 1), coeffC a k * w ^ (2 * k) := by
  rfl

@[simp]
theorem coeffCPoly_zero (a : ℝ) (M : ℕ) : coeffCPoly a M 0 = 0 := by
  dsimp only [coeffCPoly]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [zero_pow (by omega), mul_zero]

@[simp]
theorem coeffCPolyDeriv_zero (a : ℝ) (M : ℕ) : coeffCPolyDeriv a M 0 = 1 := by
  dsimp only [coeffCPolyDeriv]
  rw [Finset.sum_range_succ']
  simp

theorem continuous_coeffCPoly (a : ℝ) (M : ℕ) : Continuous (coeffCPoly a M) := by
  unfold coeffCPoly; fun_prop

theorem continuous_coeffCPolyDeriv (a : ℝ) (M : ℕ) : Continuous (coeffCPolyDeriv a M) := by
  unfold coeffCPolyDeriv; fun_prop

theorem hasDerivAt_coeffCPoly (a : ℝ) (M : ℕ) (w : ℝ) :
    HasDerivAt (coeffCPoly a M) (coeffCPolyDeriv a M w) w := by
  change HasDerivAt (fun w ↦ coeffCPoly a M w) (coeffCPolyDeriv a M w) w
  dsimp only [coeffCPoly, coeffCPolyDeriv]
  have h := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (M + 1)) ↦
    (hasDerivAt_pow (2 * k + 1) w).const_mul (coeffC a k / (2 * (k : ℝ) + 1))
  refine h.congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos : (2 : ℝ) * (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hpos]

theorem hasDerivAt_tanh_one_sub_sq (y : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := by
  have hcosh : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have h1 := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) hcosh
  have hfun : Real.sinh / Real.cosh = Real.tanh := by
    ext t; exact (Real.tanh_eq_sinh_div_cosh t).symm
  rw [hfun] at h1
  refine h1.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hcosh)]
  congr 1
  linarith [Real.cosh_sq_sub_sinh_sq y]

/-- The target polynomial $T_M(a, w) = a Y_M(a, w) + (1 - a C_0(a)) w$ for the imaginary-axis
Riccati inversion identity $\tanh(Y_M(a, w)) \approx T_M(a, w)$. -/
def coeffCTarget (a : ℝ) (M : ℕ) (w : ℝ) : ℝ :=
  w * ∑ i ∈ Finset.range (M + 1),
    (if i = 0 then (1 : ℝ) else a * coeffC a i / (2 * (i : ℝ) + 1)) * w ^ (2 * i)

/-- Exact polynomial factorization for the `coeffC a` recurrence ($1 - a \ne 0$):
there exists a continuous function $R : \mathbb{R} \to \mathbb{R}$ such that
$(1 - a)(Y_M'(a, w) - 1) - T_M(a, w)^2 Y_M'(a, w) = w^{2M+2} R(w)$ for all $w \in \mathbb{R}$. -/
theorem exists_continuous_coeffC_poly_rem {a : ℝ} (ha : 1 - a ≠ 0) (M : ℕ) :
    ∃ R : ℝ → ℝ, Continuous R ∧
      ∀ w : ℝ,
        (1 - a) * (coeffCPolyDeriv a M w - 1) - coeffCTarget a M w ^ 2 * coeffCPolyDeriv a M w =
          w ^ (2 * M + 2) * R w := by
  let tCoeff : ℕ → ℝ := fun i ↦
    if i = 0 then (1 : ℝ) else a * coeffC a i / (2 * (i : ℝ) + 1)
  let d : ℕ → ℝ := fun m ↦ ∑ i : Fin (m + 1), tCoeff i.1 * tCoeff (m - i.1)
  let R₁ : ℝ → ℝ := fun w ↦
    ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
      (if M < i + j then tCoeff i * tCoeff j else 0) * w ^ (2 * (i + j - (M + 1)))
  let R₂ : ℝ → ℝ := fun w ↦
    ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
      (if M < m + j then d m * coeffC a j else 0) * w ^ (2 * (m + j - (M + 1)))
  let R : ℝ → ℝ := fun w ↦
    -((1 - a) * coeffC a (M + 1) + w ^ 2 * R₂ w + w ^ 2 * R₁ w * coeffCPolyDeriv a M w)
  have hR_cont : Continuous R := by
    dsimp [R, R₁, R₂, coeffCPolyDeriv]
    fun_prop
  refine ⟨R, hR_cont, fun w ↦ ?_⟩
  have hT_sq :
      (∑ i ∈ Finset.range (M + 1), tCoeff i * w ^ (2 * i)) *
          (∑ j ∈ Finset.range (M + 1), tCoeff j * w ^ (2 * j)) =
        (∑ m ∈ Finset.range (M + 1), d m * w ^ (2 * m)) +
          w ^ (2 * (M + 1)) * R₁ w :=
    sum_range_mul_sum_range_eq_add_pow_mul 2 M tCoeff tCoeff w
  have hd_mul :
      (∑ m ∈ Finset.range (M + 1), d m * w ^ (2 * m)) * coeffCPolyDeriv a M w =
        (∑ k ∈ Finset.range (M + 1),
          (∑ m : Fin (k + 1), d m.1 * coeffC a (k - m.1)) * w ^ (2 * k)) +
          w ^ (2 * (M + 1)) * R₂ w :=
    sum_range_mul_sum_range_eq_add_pow_mul 2 M d (coeffC a) w
  have hrec :
      ∀ k : ℕ, (∑ m : Fin (k + 1), d m.1 * coeffC a (k - m.1)) = (1 - a) * coeffC a (k + 1) := by
    intro k
    rw [coeffC_succ, mul_inv_cancel_left₀ ha]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm (d m.1)]
    congr 1
    have hm : m.1 ≤ k := Nat.le_of_lt_succ m.2
    exact (sum_fin_ite_le_eq_sum_fin hm (fun i ↦ tCoeff i * tCoeff (m.1 - i))).symm
  have hsum_rec :
      w ^ 2 *
        (∑ k ∈ Finset.range (M + 1),
          (∑ m : Fin (k + 1), d m.1 * coeffC a (k - m.1)) * w ^ (2 * k)) =
        (1 - a) * (coeffCPolyDeriv a M w - 1) +
          (1 - a) * coeffC a (M + 1) * w ^ (2 * M + 2) := by
    simp_rw [hrec]
    rw [Finset.mul_sum]
    have hpull :
        (∑ k ∈ Finset.range (M + 1),
          w ^ 2 * ((1 - a) * coeffC a (k + 1) * w ^ (2 * k))) =
          (1 - a) * ∑ k ∈ Finset.range (M + 1), coeffC a (k + 1) * w ^ (2 * (k + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
      ring
    rw [hpull]
    have hy_split :
        coeffCPolyDeriv a M w =
          1 + (∑ k ∈ Finset.range (M + 1), coeffC a (k + 1) * w ^ (2 * (k + 1))) -
            coeffC a (M + 1) * w ^ (2 * M + 2) := by
      have h1 := Finset.sum_range_succ' (fun k ↦ coeffC a k * w ^ (2 * k)) (M + 1)
      rw [Finset.sum_range_succ] at h1
      dsimp only [coeffCPolyDeriv] at h1 ⊢
      rw [coeffC_zero, mul_zero, pow_zero, mul_one,
        show 2 * (M + 1) = 2 * M + 2 by ring] at h1
      linarith only [h1]
    rw [hy_split]
    ring
  have hT_def : coeffCTarget a M w ^ 2 =
      w ^ 2 * ((∑ m ∈ Finset.range (M + 1), d m * w ^ (2 * m)) +
        w ^ (2 * (M + 1)) * R₁ w) := by
    dsimp only [coeffCTarget]
    rw [mul_pow, sq (∑ i ∈ _, _), hT_sq]
  dsimp only [R]
  rw [hT_def]
  calc (1 - a) * (coeffCPolyDeriv a M w - 1) -
        w ^ 2 * ((∑ m ∈ Finset.range (M + 1), d m * w ^ (2 * m)) +
          w ^ (2 * (M + 1)) * R₁ w) * coeffCPolyDeriv a M w
      = (1 - a) * (coeffCPolyDeriv a M w - 1) -
          w ^ 2 * ((∑ m ∈ Finset.range (M + 1), d m * w ^ (2 * m)) * coeffCPolyDeriv a M w) -
          w ^ 2 * (w ^ (2 * (M + 1)) * R₁ w) * coeffCPolyDeriv a M w := by ring
    _ = (1 - a) * (coeffCPolyDeriv a M w - 1) -
          w ^ 2 * (∑ k ∈ Finset.range (M + 1),
            (∑ m : Fin (k + 1), d m.1 * coeffC a (k - m.1)) * w ^ (2 * k)) -
          w ^ 2 * (w ^ (2 * (M + 1)) * R₂ w) -
          w ^ 2 * (w ^ (2 * (M + 1)) * R₁ w) * coeffCPolyDeriv a M w := by rw [hd_mul]; ring
    _ = -((1 - a) * coeffC a (M + 1) * w ^ (2 * M + 2)) -
          w ^ 2 * (w ^ (2 * (M + 1)) * R₂ w) -
          w ^ 2 * (w ^ (2 * (M + 1)) * R₁ w) * coeffCPolyDeriv a M w := by
        linarith only [hsum_rec]
    _ = w ^ (2 * M + 2) *
          -((1 - a) * coeffC a (M + 1) + w ^ 2 * R₂ w +
            w ^ 2 * R₁ w * coeffCPolyDeriv a M w) := by
        rw [show 2 * (M + 1) = 2 * M + 2 by ring]
        ring

/-- **Imaginary-Axis Riccati Phase Residual Lemma.** For $a \ne 1$ and $M \in \mathbb{N}$,
there exist $\delta_0 > 0$ and $C \ge 0$ such that for all $w \in [-\delta_0, \delta_0]$,
$|a Y_M(a, w) - \tanh(Y_M(a, w)) - (a - 1) w| \le C |w|^{2M+3}$. -/
theorem exists_phase_rem_coeffC {a : ℝ} (ha : 1 - a ≠ 0) (M : ℕ) :
    ∃ δ₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ w ∈ Set.Icc (-δ₀) δ₀,
      |a * coeffCPoly a M w - Real.tanh (coeffCPoly a M w) - (a - 1) * w| ≤
        C * |w| ^ (2 * M + 3) := by
  obtain ⟨R, hR_cont, hR_eq⟩ := exists_continuous_coeffC_poly_rem ha M
  have hT_eq : ∀ w : ℝ, a * coeffCPoly a M w - (a - 1) * w = coeffCTarget a M w := by
    intro w
    dsimp only [coeffCPoly, coeffCTarget]
    have h1 := Finset.sum_range_succ'
      (fun k ↦ (coeffC a k / (2 * (k : ℝ) + 1)) * w ^ (2 * k + 1)) M
    have h2 := Finset.sum_range_succ'
      (fun i ↦ (if i = 0 then (1 : ℝ) else a * coeffC a i / (2 * (i : ℝ) + 1)) * w ^ (2 * i)) M
    rw [h1, h2]
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one, pow_one, coeffC_zero,
      ↓reduceIte, pow_zero, mul_one, Nat.succ_ne_zero]
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hsum_eq :
        (∑ k ∈ Finset.range M,
          a * (coeffC a (k + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * w ^ (2 * (k + 1) + 1))) =
        ∑ k ∈ Finset.range M,
          w * (a * coeffC a (k + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * w ^ (2 * (k + 1))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsum_eq]
    ring
  let E : ℝ → ℝ := fun w ↦ a * coeffCPoly a M w - Real.tanh (coeffCPoly a M w) - (a - 1) * w
  have hE0 : E 0 = 0 := by simp [E]
  let factor : ℝ → ℝ := fun w ↦ -(Real.tanh (coeffCPoly a M w) + coeffCTarget a M w) *
    coeffCPolyDeriv a M w
  let E' : ℝ → ℝ := fun w ↦ factor w * E w - w ^ (2 * M + 2) * R w
  have hY_cont : Continuous (coeffCPoly a M) := continuous_coeffCPoly a M
  have hT_cont : Continuous (coeffCTarget a M) := by unfold coeffCTarget; fun_prop
  have hyD_cont : Continuous (coeffCPolyDeriv a M) := continuous_coeffCPolyDeriv a M
  have hE_deriv : ∀ w : ℝ, HasDerivAt E (E' w) w := by
    intro w
    have h1 := ((hasDerivAt_coeffCPoly a M w).const_mul a).sub
      ((hasDerivAt_tanh_one_sub_sq (coeffCPoly a M w)).comp w (hasDerivAt_coeffCPoly a M w))
    have h2 := h1.sub ((hasDerivAt_id w).const_mul (a - 1))
    refine h2.congr_deriv ?_
    dsimp only [E', factor, E]
    have hTw := hT_eq w
    have hRw := hR_eq w
    linear_combination -hRw +
      ((Real.tanh (coeffCPoly a M w) + coeffCTarget a M w) * coeffCPolyDeriv a M w) * hTw
  have hfactor_cont : Continuous factor := by
    dsimp only [factor]
    exact ((Real.continuous_tanh.comp hY_cont).add hT_cont).neg.mul hyD_cont
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hfactor_cont.continuousOn
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hR_cont.continuousOn
  let L : ℝ := max L₀ 0
  let C₁ : ℝ := max C₀ 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hbound : ∀ w ∈ Set.Icc (-1 : ℝ) 1, ‖E' w‖ ≤ L * ‖E w‖ + C₁ * |w| ^ (2 * M + 2) := by
    intro w hw
    have h1 : ‖E' w‖ ≤ ‖factor w‖ * ‖E w‖ + |w| ^ (2 * M + 2) * ‖R w‖ := by
      dsimp only [E']
      calc ‖factor w * E w - w ^ (2 * M + 2) * R w‖
          ≤ ‖factor w * E w‖ + ‖w ^ (2 * M + 2) * R w‖ := norm_sub_le _ _
        _ = ‖factor w‖ * ‖E w‖ + |w| ^ (2 * M + 2) * ‖R w‖ := by
          rw [norm_mul (factor w), norm_mul (w ^ (2 * M + 2)),
            Real.norm_eq_abs (w ^ (2 * M + 2)), abs_pow]
    have hfac_le : ‖factor w‖ ≤ L := (hL₀ w hw).trans (le_max_left _ _)
    have hR_le : ‖R w‖ ≤ C₁ := (hC₀ w hw).trans (le_max_left _ _)
    have h2 : ‖factor w‖ * ‖E w‖ ≤ L * ‖E w‖ :=
      mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)
    have h3 : |w| ^ (2 * M + 2) * ‖R w‖ ≤ C₁ * |w| ^ (2 * M + 2) := by
      rw [mul_comm C₁]
      exact mul_le_mul_of_nonneg_left hR_le (by positivity)
    linarith only [h1, h2, h3]
  let δ₀ : ℝ := min 1 (1 / (2 * (L + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min one_pos (div_pos one_pos (by positivity))
  refine ⟨δ₀, hδ₀_pos, 2 * C₁, by positivity, fun w hw ↦ ?_⟩
  have hw_abs : |w| ≤ δ₀ := abs_le.mpr hw
  have hle := norm_le_of_deriv_le_linear hL_nn hC₁_nn hE0
    (fun s _ ↦ hE_deriv s) hbound hw_abs
  simpa only [Real.norm_eq_abs, E] using hle

/-! ### 3. Coalesced Double-Saddle Residual for $B_k$ ($a = 1$, Sections 2.3 and 3.3) -/

/-- The truncated degree-$2M+1$ coalesced double-saddle polynomial
$U_M(w) = \sum_{k=0}^M \frac{B_k}{2k + 1} w^{2k+1}$ ($a = 1$, Section 2.3). -/
def coeffBPoly (M : ℕ) (w : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (M + 1), (coeffB k / (2 * (k : ℂ) + 1)) * (w : ℂ) ^ (2 * k + 1)

theorem coeffBPoly_def (M : ℕ) (w : ℝ) :
    coeffBPoly M w =
      ∑ k ∈ Finset.range (M + 1), (coeffB k / (2 * (k : ℂ) + 1)) * (w : ℂ) ^ (2 * k + 1) := by
  rfl

/-- The formal derivative $U_M'(w) = \sum_{k=0}^M B_k w^{2k}$ of `coeffBPoly M`. -/
def coeffBPolyDeriv (M : ℕ) (w : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (M + 1), coeffB k * (w : ℂ) ^ (2 * k)

theorem coeffBPolyDeriv_def (M : ℕ) (w : ℝ) :
    coeffBPolyDeriv M w = ∑ k ∈ Finset.range (M + 1), coeffB k * (w : ℂ) ^ (2 * k) := by
  rfl

@[simp]
theorem coeffBPoly_zero (M : ℕ) : coeffBPoly M 0 = 0 := by
  dsimp only [coeffBPoly]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [Complex.ofReal_zero, zero_pow (by omega), mul_zero]

@[simp]
theorem coeffBPolyDeriv_zero (M : ℕ) : coeffBPolyDeriv M 0 = saddleMu := by
  dsimp only [coeffBPolyDeriv]
  rw [Finset.sum_range_succ']
  simp [coeffB_zero]

theorem continuous_coeffBPoly (M : ℕ) : Continuous (coeffBPoly M) := by
  unfold coeffBPoly; fun_prop

theorem continuous_coeffBPolyDeriv (M : ℕ) : Continuous (coeffBPolyDeriv M) := by
  unfold coeffBPolyDeriv; fun_prop

theorem hasDerivAt_coeffBPoly (M : ℕ) (w : ℝ) :
    HasDerivAt (coeffBPoly M) (coeffBPolyDeriv M w) w := by
  change HasDerivAt (fun w ↦ coeffBPoly M w) (coeffBPolyDeriv M w) w
  dsimp only [coeffBPoly, coeffBPolyDeriv]
  have h := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (M + 1)) ↦
    ((Complex.ofRealCLM.hasDerivAt (x := w)).pow (2 * k + 1)).const_mul
      (coeffB k / (2 * (k : ℂ) + 1))
  refine h.congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos : (2 : ℂ) * (k : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show (2 : ℝ) * (k : ℝ) + 1 ≠ 0 by positivity)
  dsimp only [Complex.ofRealCLM_apply]
  rw [Complex.ofReal_one, mul_one, Nat.add_sub_cancel, ← mul_assoc]
  have hcancel : (coeffB k / (2 * (k : ℂ) + 1)) * (((2 * k + 1 : ℕ) : ℂ)) = coeffB k := by
    push_cast
    exact div_mul_cancel₀ _ hpos
  rw [hcancel]

/-- Exact polynomial factorization for the `coeffBNorm` recurrence ($M \ge 1$):
for $U_{\text{norm}, M}(z) = \sum_{k=0}^M \frac{\tilde{B}_k}{2k + 1} z^{2k+1}$,
$U_{\text{norm}, M}'(z) = \sum_{k=0}^M \tilde{B}_k z^{2k}$, and
$D_M(z) = U_{\text{norm}, M}(z) + \frac{1}{3} z^3$, there exists a continuous function
$R : \mathbb{C} \to \mathbb{C}$ such that
$D_M(z)^2 U_{\text{norm}, M}'(z) - z^2 = z^{2M+4} R(z)$ for all $z \in \mathbb{C}$. -/
theorem exists_continuous_coeffBNorm_poly_rem {M : ℕ} (hM : 1 ≤ M) :
    let uPoly : ℂ → ℂ := fun z ↦
      ∑ k ∈ Finset.range (M + 1),
        ((coeffBNorm k / (2 * (k : ℝ) + 1) : ℝ) : ℂ) * z ^ (2 * k + 1)
    let uDeriv : ℂ → ℂ := fun z ↦
      ∑ k ∈ Finset.range (M + 1), (coeffBNorm k : ℂ) * z ^ (2 * k)
    let D : ℂ → ℂ := fun z ↦ uPoly z + (1 / 3 : ℂ) * z ^ 3
    ∃ R : ℂ → ℂ, Continuous R ∧
      ∀ z : ℂ, D z ^ 2 * uDeriv z - z ^ 2 = z ^ (2 * M + 4) * R z := by
  intro uPoly uDeriv D
  let bReal : ℕ → ℝ := fun j ↦
    coeffBNorm j / (2 * (j : ℝ) + 1) + if j = 1 then (1 / 3 : ℝ) else 0
  let b : ℕ → ℂ := fun j ↦ (bReal j : ℂ)
  let dReal : ℕ → ℝ := fun m ↦ ∑ j : Fin (m + 1), bReal j.1 * bReal (m - j.1)
  let d : ℕ → ℂ := fun m ↦ ∑ j : Fin (m + 1), b j.1 * b (m - j.1)
  have hd_eq : ∀ m : ℕ, d m = (dReal m : ℂ) := fun m ↦ by
    dsimp [d, dReal, b]; push_cast; rfl
  let R₁ : ℂ → ℂ := fun z ↦
    ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
      (if M < i + j then b i * b j else 0) * z ^ (2 * (i + j - (M + 1)))
  let R₂ : ℂ → ℂ := fun z ↦
    ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
      (if M < m + j then d m * (coeffBNorm j : ℂ) else 0) * z ^ (2 * (m + j - (M + 1)))
  let R : ℂ → ℂ := fun z ↦ R₂ z + R₁ z * uDeriv z
  have hR_cont : Continuous R := by
    dsimp [R, R₁, R₂, uDeriv]
    fun_prop
  refine ⟨R, hR_cont, fun z ↦ ?_⟩
  have hD_eq : D z = z * ∑ j ∈ Finset.range (M + 1), b j * z ^ (2 * j) := by
    dsimp only [D, uPoly, b, bReal]
    rw [Finset.mul_sum]
    have hsplit :
        (∑ j ∈ Finset.range (M + 1),
          z * (((coeffBNorm j / (2 * (j : ℝ) + 1) +
            if j = 1 then (1 / 3 : ℝ) else 0 : ℝ) : ℂ) * z ^ (2 * j))) =
        (∑ j ∈ Finset.range (M + 1),
          ((coeffBNorm j / (2 * (j : ℝ) + 1) : ℝ) : ℂ) * z ^ (2 * j + 1)) +
        ∑ j ∈ Finset.range (M + 1),
          if j = 1 then (1 / 3 : ℂ) * z ^ 3 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = 1
      · subst hj
        push_cast
        ring
      · simp only [hj, ↓reduceIte, add_zero]
        rw [pow_succ']
        ring
    rw [hsplit, Finset.sum_ite_eq']
    have h1_mem : 1 ∈ Finset.range (M + 1) := by
      rw [Finset.mem_range]; omega
    simp only [h1_mem, ↓reduceIte]
  have hD_sq :
      (∑ i ∈ Finset.range (M + 1), b i * z ^ (2 * i)) *
          (∑ j ∈ Finset.range (M + 1), b j * z ^ (2 * j)) =
        (∑ m ∈ Finset.range (M + 1), d m * z ^ (2 * m)) +
          z ^ (2 * (M + 1)) * R₁ z :=
    sum_range_mul_sum_range_eq_add_pow_mul 2 M b b z
  have hd_mul :
      (∑ m ∈ Finset.range (M + 1), d m * z ^ (2 * m)) * uDeriv z =
        (∑ n ∈ Finset.range (M + 1),
          (∑ m : Fin (n + 1), d m.1 * (coeffBNorm (n - m.1) : ℂ)) * z ^ (2 * n)) +
          z ^ (2 * (M + 1)) * R₂ z :=
    sum_range_mul_sum_range_eq_add_pow_mul 2 M d (fun j ↦ (coeffBNorm j : ℂ)) z
  have hb0 : bReal 0 = 1 := by simp [bReal]
  have hd0 : dReal 0 = 1 := by simp [dReal, hb0]
  have hrec_zero : (∑ m : Fin 1, d m.1 * (coeffBNorm (0 - m.1) : ℂ)) = 1 := by
    simp [hd_eq, hd0]
  have hrec_succ :
      ∀ k : ℕ, (∑ m : Fin (k + 2), d m.1 * (coeffBNorm (k + 1 - m.1) : ℂ)) = 0 := by
    intro k
    have hreal : (∑ m : Fin (k + 2), dReal m.1 * coeffBNorm (k + 1 - m.1)) = 0 := by
      rw [sum_fin_succ_succ k (fun m ↦ dReal m * coeffBNorm (k + 1 - m))]
      simp only [Nat.sub_zero, Nat.sub_self, hd0, one_mul, coeffBNorm_zero, mul_one]
      have hd_succ :
          dReal (k + 1) =
            2 * coeffBNorm (k + 1) / (2 * (k : ℝ) + 3) +
              (if k = 0 then (2 / 3 : ℝ) else 0) +
              ∑ j : Fin k, bReal (j.1 + 1) * bReal (k - j.1) := by
        dsimp only [dReal]
        rw [sum_fin_succ_succ k (fun j ↦ bReal j * bReal (k + 1 - j))]
        simp only [Nat.sub_zero, Nat.sub_self, hb0, one_mul, mul_one]
        have hb_k1 :
            bReal (k + 1) =
              coeffBNorm (k + 1) / (2 * (k : ℝ) + 3) +
                if k = 0 then (1 / 3 : ℝ) else 0 := by
          dsimp only [bReal]
          have hcast : 2 * ((k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 3 := by push_cast; ring
          have hite : (if k + 1 = 1 then (1 / 3 : ℝ) else 0) =
              if k = 0 then (1 / 3 : ℝ) else 0 := by
            by_cases hk0 : k = 0 <;> simp [hk0]
          rw [hcast, hite]
        have hmid :
            (∑ j : Fin k, bReal (j.1 + 1) * bReal (k + 1 - (j.1 + 1))) =
              ∑ j : Fin k, bReal (j.1 + 1) * bReal (k - j.1) := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ]
        rw [hmid, hb_k1]
        by_cases hk0 : k = 0 <;> simp [hk0] <;> ring
      have hmid_m :
          (∑ m : Fin k, dReal (m.1 + 1) * coeffBNorm (k + 1 - (m.1 + 1))) =
            ∑ m : Fin k,
              coeffBNorm (k - m.1) * ∑ j : Fin (k + 1),
                if j.1 ≤ m.1 + 1 then bReal j.1 * bReal (m.1 + 1 - j.1) else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Nat.succ_sub_succ, mul_comm]
        congr 1
        have hm : m.1 + 1 ≤ k := m.2
        exact (sum_fin_ite_le_eq_sum_fin hm (fun j ↦ bReal j * bReal (m.1 + 1 - j))).symm
      rw [hmid_m, hd_succ]
      have hB_eq := coeffBNorm_succ k
      have hden1 : (2 : ℝ) * (k : ℝ) + 3 ≠ 0 := by positivity
      have hden2 : (2 : ℝ) * (k : ℝ) + 5 ≠ 0 := by positivity
      have hB_cleared :
          ((2 * (k : ℝ) + 5) / (2 * (k : ℝ) + 3)) * coeffBNorm (k + 1) =
            -((if k = 0 then (2 / 3 : ℝ) else 0) +
              (∑ j : Fin k, bReal (j.1 + 1) * bReal (k - j.1)) +
              ∑ m : Fin k,
                coeffBNorm (k - m.1) * ∑ j : Fin (k + 1),
                  if j.1 ≤ m.1 + 1 then bReal j.1 * bReal (m.1 + 1 - j.1) else 0) := by
        dsimp only [bReal]
        rw [hB_eq, ← mul_assoc]
        have hmul_one :
            ((2 * (k : ℝ) + 5) / (2 * (k : ℝ) + 3)) *
              (-((2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 5))) = -1 := by
          field_simp [hden1, hden2]
        rw [hmul_one, neg_one_mul]
      have hcomb :
          coeffBNorm (k + 1) + 2 * coeffBNorm (k + 1) / (2 * (k : ℝ) + 3) =
            ((2 * (k : ℝ) + 5) / (2 * (k : ℝ) + 3)) * coeffBNorm (k + 1) := by
        field_simp [hden1]; ring
      linarith only [hB_cleared, hcomb]
    have hcast :
        (∑ m : Fin (k + 2), d m.1 * (coeffBNorm (k + 1 - m.1) : ℂ)) =
          ((∑ m : Fin (k + 2), dReal m.1 * coeffBNorm (k + 1 - m.1) : ℝ) : ℂ) := by
      simp_rw [hd_eq]
      push_cast
      rfl
    rw [hcast, hreal, Complex.ofReal_zero]
  have hsum_rec :
      (∑ n ∈ Finset.range (M + 1),
        (∑ m : Fin (n + 1), d m.1 * (coeffBNorm (n - m.1) : ℂ)) * z ^ (2 * n)) = 1 := by
    rw [Finset.sum_range_succ']
    have htail :
        (∑ k ∈ Finset.range M,
          (∑ m : Fin (k + 2), d m.1 * (coeffBNorm (k + 1 - m.1) : ℂ)) * z ^ (2 * (k + 1))) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hrec_succ k, zero_mul]
    rw [htail, zero_add, hrec_zero, mul_zero, pow_zero, mul_one]
  have hD_sq_z :
      D z ^ 2 = z ^ 2 * ((∑ m ∈ Finset.range (M + 1), d m * z ^ (2 * m)) +
        z ^ (2 * (M + 1)) * R₁ z) := by
    rw [hD_eq, mul_pow, sq (∑ j ∈ _, _), hD_sq]
  dsimp only [R]
  rw [hD_sq_z]
  calc z ^ 2 * ((∑ m ∈ Finset.range (M + 1), d m * z ^ (2 * m)) +
          z ^ (2 * (M + 1)) * R₁ z) * uDeriv z - z ^ 2
      = z ^ 2 * ((∑ m ∈ Finset.range (M + 1), d m * z ^ (2 * m)) * uDeriv z) +
          z ^ 2 * (z ^ (2 * (M + 1)) * R₁ z) * uDeriv z - z ^ 2 := by ring
    _ = z ^ 2 * (1 + z ^ (2 * (M + 1)) * R₂ z) +
          z ^ 2 * (z ^ (2 * (M + 1)) * R₁ z) * uDeriv z - z ^ 2 := by
        rw [hd_mul, hsum_rec]
    _ = z ^ (2 * M + 4) * (R₂ z + R₁ z * uDeriv z) := by
        rw [show 2 * M + 4 = 2 + 2 * (M + 1) by ring, pow_add]
        ring

/-- **Coalesced Double-Saddle Riccati Phase Residual Lemma.** For $M \ge 1$, there exist
$\delta_0 > 0$ and $C \ge 0$ such that for all $w \in [-\delta_0, \delta_0]$,
`coeffBPoly M w ∈ stripS` and
$\|\psi(1, U_M(w)) + w^3\| \le C |w|^{2M+5}$. -/
theorem exists_phase_rem_coeffB {M : ℕ} (hM : 1 ≤ M) :
    ∃ δ₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ w ∈ Set.Icc (-δ₀) δ₀,
      coeffBPoly M w ∈ stripS ∧
        ‖batemanPsi 1 (coeffBPoly M w) + (w : ℂ) ^ 3‖ ≤ C * |w| ^ (2 * M + 5) := by
  let uPoly : ℂ → ℂ := fun z ↦
    ∑ k ∈ Finset.range (M + 1),
      ((coeffBNorm k / (2 * (k : ℝ) + 1) : ℝ) : ℂ) * z ^ (2 * k + 1)
  let uDeriv : ℂ → ℂ := fun z ↦
    ∑ k ∈ Finset.range (M + 1), (coeffBNorm k : ℂ) * z ^ (2 * k)
  let D : ℂ → ℂ := fun z ↦ uPoly z + (1 / 3 : ℂ) * z ^ 3
  obtain ⟨R₀, hR₀_cont, hR₀_eq⟩ := exists_continuous_coeffBNorm_poly_rem hM
  have hu_eq : ∀ w : ℝ, coeffBPoly M w = uPoly (saddleMu * (w : ℂ)) := by
    intro w
    dsimp only [coeffBPoly, uPoly]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeffB_def, mul_pow]
    push_cast
    ring
  have huD_eq : ∀ w : ℝ, coeffBPolyDeriv M w = saddleMu * uDeriv (saddleMu * (w : ℂ)) := by
    intro w
    dsimp only [coeffBPolyDeriv, uDeriv]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeffB_def, mul_pow, pow_succ]
    ring
  have hD_mu : ∀ w : ℝ, D (saddleMu * (w : ℂ)) = coeffBPoly M w + Complex.I * (w : ℂ) ^ 3 := by
    intro w
    dsimp only [D]
    rw [← hu_eq w, mul_pow, saddleMu_cubed]
    ring
  have hU0 : coeffBPoly M 0 = 0 := by
    dsimp only [coeffBPoly]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Complex.ofReal_zero, zero_pow (by omega), mul_zero]
  have hU_cont : Continuous (coeffBPoly M) := by unfold coeffBPoly; fun_prop
  have hUD_cont : Continuous (coeffBPolyDeriv M) := by unfold coeffBPolyDeriv; fun_prop
  have hU_deriv : ∀ w : ℝ, HasDerivAt (coeffBPoly M) (coeffBPolyDeriv M w) w := by
    intro w
    change HasDerivAt (fun w ↦ coeffBPoly M w) (coeffBPolyDeriv M w) w
    dsimp only [coeffBPoly, coeffBPolyDeriv]
    have h := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (M + 1)) ↦
      ((Complex.ofRealCLM.hasDerivAt (x := w)).pow (2 * k + 1)).const_mul
        (coeffB k / (2 * (k : ℂ) + 1))
    refine h.congr_deriv ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos : (2 : ℂ) * (k : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show (2 : ℝ) * (k : ℝ) + 1 ≠ 0 by positivity)
    dsimp only [Complex.ofRealCLM_apply]
    rw [Complex.ofReal_one, mul_one, Nat.add_sub_cancel, ← mul_assoc]
    have hcancel : (coeffB k / (2 * (k : ℂ) + 1)) * (((2 * k + 1 : ℕ) : ℂ)) = coeffB k := by
      push_cast
      exact div_mul_cancel₀ _ hpos
    rw [hcancel]
  have hnhds : (coeffBPoly M) ⁻¹' stripS ∈ 𝓝 (0 : ℝ) := by
    refine hU_cont.continuousAt.preimage_mem_nhds ?_
    rw [hU0]
    exact isOpen_stripS.mem_nhds zero_mem_stripS
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ₁ : ℝ := r₀ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hr₀_pos
  have hmem_strip : ∀ w ∈ Set.Icc (-δ₁) δ₁, coeffBPoly M w ∈ stripS := by
    intro w hw
    apply hr₀_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hw).trans_lt (half_lt_self hr₀_pos)
  let E : ℝ → ℂ := fun w ↦
    Complex.tan (coeffBPoly M w) - coeffBPoly M w - Complex.I * (w : ℂ) ^ 3
  have hE0 : E 0 = 0 := by simp [E, hU0]
  have hE_eq_psi : ∀ w : ℝ, batemanPsi 1 (coeffBPoly M w) + (w : ℂ) ^ 3 = Complex.I * E w := by
    intro w
    dsimp only [E]
    rw [batemanPsi_def, Complex.ofReal_one, one_mul]
    linear_combination (w : ℂ) ^ 3 * Complex.I_sq
  let R : ℝ → ℂ := fun w ↦ saddleMu ^ (2 * M + 5) * R₀ (saddleMu * (w : ℂ))
  have hR_cont : Continuous R := by
    dsimp only [R]
    exact continuous_const.mul (hR₀_cont.comp (continuous_const.mul Complex.continuous_ofReal))
  let factor : ℝ → ℂ := fun w ↦
    (Complex.tan (coeffBPoly M w) + D (saddleMu * (w : ℂ))) * coeffBPolyDeriv M w
  let E' : ℝ → ℂ := fun w ↦ factor w * E w + ((w ^ (2 * M + 4) : ℝ) : ℂ) * R w
  have hE_deriv : ∀ w ∈ Set.Icc (-δ₁) δ₁, HasDerivAt E (E' w) w := by
    intro w hw
    have htan_w : HasDerivAt (fun s : ℝ ↦ Complex.tan (coeffBPoly M s))
        ((1 + Complex.tan (coeffBPoly M w) ^ 2) * coeffBPolyDeriv M w) w := by
      have h1 := hasDerivAt_tan_of_mem_stripS (hmem_strip w hw)
      rw [inv_cos_sq_eq_one_add_tan_sq (hmem_strip w hw)] at h1
      simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm] using
        (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt w (hU_deriv w)
    have hpow3 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ) ^ 3)
        (3 * Complex.I * (w : ℂ) ^ 2) w := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := w)).pow 3).const_mul Complex.I
      refine h1.congr_deriv ?_
      dsimp only [Complex.ofRealCLM_apply]
      rw [Complex.ofReal_one]
      push_cast
      ring
    have h2 := (htan_w.sub (hU_deriv w)).sub hpow3
    refine h2.congr_deriv ?_
    dsimp only [E', factor, E, R]
    have hDw : D (saddleMu * (w : ℂ)) = coeffBPoly M w + Complex.I * (w : ℂ) ^ 3 := hD_mu w
    have hUDw := huD_eq w
    have hR₀w :
        D (saddleMu * (w : ℂ)) ^ 2 * uDeriv (saddleMu * (w : ℂ)) - (saddleMu * (w : ℂ)) ^ 2 =
          (saddleMu * (w : ℂ)) ^ (2 * M + 4) * R₀ (saddleMu * (w : ℂ)) :=
      hR₀_eq (saddleMu * (w : ℂ))
    have hpoly_w :
        D (saddleMu * (w : ℂ)) ^ 2 * coeffBPolyDeriv M w - 3 * Complex.I * (w : ℂ) ^ 2 =
          ((w ^ (2 * M + 4) : ℝ) : ℂ) * (saddleMu ^ (2 * M + 5) * R₀ (saddleMu * (w : ℂ))) := by
      have h3i : 3 * Complex.I * (w : ℂ) ^ 2 = saddleMu * (saddleMu * (w : ℂ)) ^ 2 := by
        calc 3 * Complex.I * (w : ℂ) ^ 2 = saddleMu ^ 3 * (w : ℂ) ^ 2 := by rw [saddleMu_cubed]
          _ = saddleMu * (saddleMu * (w : ℂ)) ^ 2 := by ring
      have hpow_mu :
          saddleMu * (saddleMu * (w : ℂ)) ^ (2 * M + 4) =
            ((w ^ (2 * M + 4) : ℝ) : ℂ) * saddleMu ^ (2 * M + 5) := by
        rw [mul_pow, Complex.ofReal_pow, ← mul_assoc, ← pow_succ']
        ring
      calc D (saddleMu * (w : ℂ)) ^ 2 * coeffBPolyDeriv M w - 3 * Complex.I * (w : ℂ) ^ 2
          = saddleMu * (D (saddleMu * (w : ℂ)) ^ 2 * uDeriv (saddleMu * (w : ℂ)) -
              (saddleMu * (w : ℂ)) ^ 2) := by rw [hUDw, h3i]; ring
        _ = saddleMu * ((saddleMu * (w : ℂ)) ^ (2 * M + 4) * R₀ (saddleMu * (w : ℂ))) := by
            rw [hR₀w]
        _ = ((w ^ (2 * M + 4) : ℝ) : ℂ) *
              (saddleMu ^ (2 * M + 5) * R₀ (saddleMu * (w : ℂ))) := by
            rw [← mul_assoc, hpow_mu, mul_assoc]
    rw [← hpoly_w, hDw]
    ring
  have hfactor_contOn : ContinuousOn factor (Set.Icc (-δ₁) δ₁) := by
    dsimp only [factor]
    have htan_cont : ContinuousOn (fun w ↦ Complex.tan (coeffBPoly M w)) (Set.Icc (-δ₁) δ₁) :=
      differentiableOn_tan_stripS.continuousOn.comp hU_cont.continuousOn hmem_strip
    have hD_cont : Continuous (fun w : ℝ ↦ D (saddleMu * (w : ℂ))) := by
      dsimp only [D, uPoly]
      fun_prop
    exact (htan_cont.add hD_cont.continuousOn).mul hUD_cont.continuousOn
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hfactor_contOn
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-δ₁) δ₁) hR_cont.continuousOn
  let L : ℝ := max L₀ 0
  let C₁ : ℝ := max C₀ 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hbound : ∀ w ∈ Set.Icc (-δ₁) δ₁, ‖E' w‖ ≤ L * ‖E w‖ + C₁ * |w| ^ (2 * M + 4) := by
    intro w hw
    have h1 : ‖E' w‖ ≤ ‖factor w‖ * ‖E w‖ + |w| ^ (2 * M + 4) * ‖R w‖ := by
      dsimp only [E']
      calc ‖factor w * E w + ((w ^ (2 * M + 4) : ℝ) : ℂ) * R w‖
          ≤ ‖factor w * E w‖ + ‖((w ^ (2 * M + 4) : ℝ) : ℂ) * R w‖ := norm_add_le _ _
        _ = ‖factor w‖ * ‖E w‖ + |w| ^ (2 * M + 4) * ‖R w‖ := by
          rw [norm_mul (factor w), norm_mul (((w ^ (2 * M + 4) : ℝ) : ℂ)),
            Complex.norm_real, Real.norm_eq_abs (w ^ (2 * M + 4)), abs_pow]
    have hfac_le : ‖factor w‖ ≤ L := (hL₀ w hw).trans (le_max_left _ _)
    have hR_le : ‖R w‖ ≤ C₁ := (hC₀ w hw).trans (le_max_left _ _)
    have h2 : ‖factor w‖ * ‖E w‖ ≤ L * ‖E w‖ :=
      mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)
    have h3 : |w| ^ (2 * M + 4) * ‖R w‖ ≤ C₁ * |w| ^ (2 * M + 4) := by
      rw [mul_comm C₁]
      exact mul_le_mul_of_nonneg_left hR_le (by positivity)
    linarith only [h1, h2, h3]
  let δ₀ : ℝ := min δ₁ (1 / (2 * (L + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (div_pos one_pos (by positivity))
  refine ⟨δ₀, hδ₀_pos, 2 * C₁, by positivity, fun w hw ↦ ?_⟩
  have hw_abs : |w| ≤ δ₀ := abs_le.mpr hw
  have hw_δ₁ : w ∈ Set.Icc (-δ₁) δ₁ := abs_le.mp (hw_abs.trans (min_le_left _ _))
  refine ⟨hmem_strip w hw_δ₁, ?_⟩
  rw [hE_eq_psi w, norm_mul, Complex.norm_I, one_mul]
  exact norm_le_of_deriv_le_linear hL_nn hC₁_nn hE0 hE_deriv hbound hw_abs

/-! ### 4. Quadratic-Saddle Residual for $\tilde{c}_k(\rho)$ (Sections 2.1, 2.2, 3.2, and 4) -/

/-- The normalized degree-$M+1$ quadratic-saddle polynomial
$V_M(\rho, z) = \sum_{k=0}^M \frac{\tilde{c}_k(\rho)}{k + 1} z^{k+1}$. -/
def coeffSaddlePoly (ρ : ℝ) (M : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (M + 1),
    ((coeffSaddleNorm ρ k / ((k : ℝ) + 1) : ℝ) : ℂ) * z ^ (k + 1)

theorem coeffSaddlePoly_def (ρ : ℝ) (M : ℕ) (z : ℂ) :
    coeffSaddlePoly ρ M z =
      ∑ k ∈ Finset.range (M + 1),
        ((coeffSaddleNorm ρ k / ((k : ℝ) + 1) : ℝ) : ℂ) * z ^ (k + 1) := by
  rfl

/-- The formal derivative $V_M'(\rho, z) = \sum_{k=0}^M \tilde{c}_k(\rho) z^k$ of
`coeffSaddlePoly ρ M`. -/
def coeffSaddlePolyDeriv (ρ : ℝ) (M : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (M + 1), (coeffSaddleNorm ρ k : ℂ) * z ^ k

theorem coeffSaddlePolyDeriv_def (ρ : ℝ) (M : ℕ) (z : ℂ) :
    coeffSaddlePolyDeriv ρ M z =
      ∑ k ∈ Finset.range (M + 1), (coeffSaddleNorm ρ k : ℂ) * z ^ k := by
  rfl

@[simp]
theorem coeffSaddlePoly_zero (ρ : ℝ) (M : ℕ) : coeffSaddlePoly ρ M 0 = 0 := by
  dsimp only [coeffSaddlePoly]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [zero_pow (by omega), mul_zero]

@[simp]
theorem coeffSaddlePolyDeriv_zero (ρ : ℝ) (M : ℕ) : coeffSaddlePolyDeriv ρ M 0 = 1 := by
  dsimp only [coeffSaddlePolyDeriv]
  rw [Finset.sum_range_succ']
  simp

theorem continuous_coeffSaddlePoly (ρ : ℝ) (M : ℕ) : Continuous (coeffSaddlePoly ρ M) := by
  unfold coeffSaddlePoly; fun_prop

theorem continuous_coeffSaddlePolyDeriv (ρ : ℝ) (M : ℕ) :
    Continuous (coeffSaddlePolyDeriv ρ M) := by
  unfold coeffSaddlePolyDeriv; fun_prop

theorem hasDerivAt_coeffSaddlePoly_comp_mul (ρ : ℝ) (M : ℕ) (ζ : ℂ) (w : ℝ) :
    HasDerivAt (fun s : ℝ ↦ coeffSaddlePoly ρ M (ζ * (s : ℂ)))
      (ζ * coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ))) w := by
  dsimp only [coeffSaddlePoly, coeffSaddlePolyDeriv]
  have hlin : HasDerivAt (fun s : ℝ ↦ ζ * (s : ℂ)) ζ w := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).const_mul ζ
  have h := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (M + 1)) ↦
    (hlin.pow (k + 1)).const_mul (((coeffSaddleNorm ρ k / ((k : ℝ) + 1) : ℝ) : ℂ))
  refine h.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos : (k : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show (k : ℝ) + 1 ≠ 0 by positivity)
  rw [Nat.add_sub_cancel]
  have hcancel :
      (((coeffSaddleNorm ρ k / ((k : ℝ) + 1) : ℝ) : ℂ)) * (((k + 1 : ℕ) : ℂ)) =
        (coeffSaddleNorm ρ k : ℂ) := by
    push_cast
    exact div_mul_cancel₀ _ hpos
  calc (((coeffSaddleNorm ρ k / ((k : ℝ) + 1) : ℝ) : ℂ)) *
          (((k + 1 : ℕ) : ℂ) * (ζ * (w : ℂ)) ^ k * ζ)
      = ((((coeffSaddleNorm ρ k / ((k : ℝ) + 1) : ℝ) : ℂ)) * (((k + 1 : ℕ) : ℂ))) *
          (ζ * (ζ * (w : ℂ)) ^ k) := by ring
    _ = ζ * ((coeffSaddleNorm ρ k : ℂ) * (ζ * (w : ℂ)) ^ k) := by rw [hcancel]; ring

/-- Exact polynomial factorization for the `coeffSaddleNorm ρ` recurrence ($M \ge 1$):
for $D_M(\rho, z) = V_M(\rho, z) + z^2$, there exists a continuous function
$R : \mathbb{C} \to \mathbb{C}$ such that
$(D_M(\rho, z) + \rho D_M(\rho, z)^2) V_M'(\rho, z) - z = z^{M+2} R(z)$ for all
$z \in \mathbb{C}$. -/
theorem exists_continuous_coeffSaddleNorm_poly_rem (ρ : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    let D : ℂ → ℂ := fun z ↦ coeffSaddlePoly ρ M z + z ^ 2
    ∃ R : ℂ → ℂ, Continuous R ∧
      ∀ z : ℂ,
        (D z + (ρ : ℂ) * D z ^ 2) * coeffSaddlePolyDeriv ρ M z - z = z ^ (M + 2) * R z := by
  intro D
  let bReal : ℕ → ℝ := fun j ↦
    coeffSaddleNorm ρ j / ((j : ℝ) + 1) + if j = 1 then (1 : ℝ) else 0
  let b : ℕ → ℂ := fun j ↦ (bReal j : ℂ)
  let dReal : ℕ → ℝ := fun m ↦ ∑ i : Fin (m + 1), bReal i.1 * bReal (m - i.1)
  let d : ℕ → ℂ := fun m ↦ ∑ i : Fin (m + 1), b i.1 * b (m - i.1)
  have hd_eq : ∀ m : ℕ, d m = (dReal m : ℂ) := fun m ↦ by
    dsimp [d, dReal, b]; push_cast; rfl
  let R₀ : ℂ → ℂ := fun z ↦
    ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
      (if M < i + j then b i * (coeffSaddleNorm ρ j : ℂ) else 0) * z ^ (1 * (i + j - (M + 1)))
  let R₁ : ℂ → ℂ := fun z ↦
    ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
      (if M < i + j then b i * b j else 0) * z ^ (1 * (i + j - (M + 1)))
  let R₂ : ℂ → ℂ := fun z ↦
    ∑ m ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (M + 1),
      (if M < m + j then d m * (coeffSaddleNorm ρ j : ℂ) else 0) * z ^ (1 * (m + j - (M + 1)))
  let R : ℂ → ℂ := fun z ↦
    R₀ z + (ρ : ℂ) * (∑ m : Fin (M + 1), d m.1 * (coeffSaddleNorm ρ (M - m.1) : ℂ)) +
      (ρ : ℂ) * z * R₂ z + (ρ : ℂ) * z * R₁ z * coeffSaddlePolyDeriv ρ M z
  have hR_cont : Continuous R := by
    dsimp [R, R₀, R₁, R₂, coeffSaddlePolyDeriv]
    fun_prop
  refine ⟨R, hR_cont, fun z ↦ ?_⟩
  have hD_eq : D z = z * ∑ j ∈ Finset.range (M + 1), b j * z ^ (1 * j) := by
    dsimp only [D, coeffSaddlePoly, b, bReal]
    rw [Finset.mul_sum]
    have hsplit :
        (∑ j ∈ Finset.range (M + 1),
          z * (((coeffSaddleNorm ρ j / ((j : ℝ) + 1) +
            if j = 1 then (1 : ℝ) else 0 : ℝ) : ℂ) * z ^ (1 * j))) =
        (∑ j ∈ Finset.range (M + 1),
          ((coeffSaddleNorm ρ j / ((j : ℝ) + 1) : ℝ) : ℂ) * z ^ (j + 1)) +
        ∑ j ∈ Finset.range (M + 1),
          if j = 1 then z ^ 2 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_mul]
      by_cases hj : j = 1
      · subst hj
        push_cast
        ring
      · simp only [hj, ↓reduceIte, add_zero]
        rw [pow_succ']
        ring
    rw [hsplit, Finset.sum_ite_eq']
    have h1_mem : 1 ∈ Finset.range (M + 1) := by
      rw [Finset.mem_range]; omega
    simp only [h1_mem, ↓reduceIte]
  have hV_deriv :
      coeffSaddlePolyDeriv ρ M z =
        ∑ j ∈ Finset.range (M + 1), (coeffSaddleNorm ρ j : ℂ) * z ^ (1 * j) := by
    dsimp only [coeffSaddlePolyDeriv]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [one_mul]
  have hb_mul :
      (∑ i ∈ Finset.range (M + 1), b i * z ^ (1 * i)) * coeffSaddlePolyDeriv ρ M z =
        (∑ n ∈ Finset.range (M + 1),
          (∑ j : Fin (n + 1), b j.1 * (coeffSaddleNorm ρ (n - j.1) : ℂ)) * z ^ (1 * n)) +
          z ^ (1 * (M + 1)) * R₀ z := by
    rw [hV_deriv]
    exact sum_range_mul_sum_range_eq_add_pow_mul 1 M b (fun j ↦ (coeffSaddleNorm ρ j : ℂ)) z
  have hD_sq :
      (∑ i ∈ Finset.range (M + 1), b i * z ^ (1 * i)) *
          (∑ j ∈ Finset.range (M + 1), b j * z ^ (1 * j)) =
        (∑ m ∈ Finset.range (M + 1), d m * z ^ (1 * m)) +
          z ^ (1 * (M + 1)) * R₁ z :=
    sum_range_mul_sum_range_eq_add_pow_mul 1 M b b z
  have hd_mul :
      (∑ m ∈ Finset.range (M + 1), d m * z ^ (1 * m)) * coeffSaddlePolyDeriv ρ M z =
        (∑ k ∈ Finset.range (M + 1),
          (∑ m : Fin (k + 1), d m.1 * (coeffSaddleNorm ρ (k - m.1) : ℂ)) * z ^ (1 * k)) +
          z ^ (1 * (M + 1)) * R₂ z := by
    rw [hV_deriv]
    exact sum_range_mul_sum_range_eq_add_pow_mul 1 M d (fun j ↦ (coeffSaddleNorm ρ j : ℂ)) z
  have hb0 : bReal 0 = 1 := by simp [bReal]
  have hrec_zero : (∑ j : Fin 1, b j.1 * (coeffSaddleNorm ρ (0 - j.1) : ℂ)) = 1 := by
    simp [b, hb0]
  have hrec_succ :
      ∀ k : ℕ,
        (∑ j : Fin (k + 2), b j.1 * (coeffSaddleNorm ρ (k + 1 - j.1) : ℂ)) +
          (ρ : ℂ) * (∑ m : Fin (k + 1), d m.1 * (coeffSaddleNorm ρ (k - m.1) : ℂ)) = 0 := by
    intro k
    have hreal :
        (∑ j : Fin (k + 2), bReal j.1 * coeffSaddleNorm ρ (k + 1 - j.1)) +
          ρ * (∑ m : Fin (k + 1), dReal m.1 * coeffSaddleNorm ρ (k - m.1)) = 0 := by
      rw [sum_fin_succ_succ k (fun j ↦ bReal j * coeffSaddleNorm ρ (k + 1 - j))]
      simp only [Nat.sub_zero, Nat.sub_self, hb0, one_mul, coeffSaddleNorm_zero, mul_one]
      have hb_k1 :
          bReal (k + 1) =
            coeffSaddleNorm ρ (k + 1) / ((k : ℝ) + 2) +
              if k = 0 then (1 : ℝ) else 0 := by
        dsimp only [bReal]
        have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
        have hite : (if k + 1 = 1 then (1 : ℝ) else 0) = if k = 0 then (1 : ℝ) else 0 := by
          by_cases hk0 : k = 0 <;> simp [hk0]
        rw [hcast, hite]
      have hmid_j :
          (∑ j : Fin k, bReal (j.1 + 1) * coeffSaddleNorm ρ (k + 1 - (j.1 + 1))) =
            ∑ j : Fin k, bReal (j.1 + 1) * coeffSaddleNorm ρ (k - j.1) := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Nat.succ_sub_succ]
      have hmid_m :
          (∑ m : Fin (k + 1), dReal m.1 * coeffSaddleNorm ρ (k - m.1)) =
            ∑ m : Fin (k + 1),
              coeffSaddleNorm ρ (k - m.1) * ∑ i : Fin (k + 1),
                if i.1 ≤ m.1 then bReal i.1 * bReal (m.1 - i.1) else 0 := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [mul_comm]
        congr 1
        have hm : m.1 ≤ k := Nat.le_of_lt_succ m.2
        exact (sum_fin_ite_le_eq_sum_fin hm (fun i ↦ bReal i * bReal (m.1 - i))).symm
      rw [hmid_j, hmid_m, hb_k1]
      have hC_eq := coeffSaddleNorm_succ ρ k
      have hden1 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hden2 : (k : ℝ) + 3 ≠ 0 := by positivity
      have hC_cleared :
          (((k : ℝ) + 3) / ((k : ℝ) + 2)) * coeffSaddleNorm ρ (k + 1) =
            -((if k = 0 then (1 : ℝ) else 0) +
              (∑ j : Fin k, bReal (j.1 + 1) * coeffSaddleNorm ρ (k - j.1)) +
              ρ * ∑ m : Fin (k + 1),
                coeffSaddleNorm ρ (k - m.1) * ∑ i : Fin (k + 1),
                  if i.1 ≤ m.1 then bReal i.1 * bReal (m.1 - i.1) else 0) := by
        dsimp only [bReal]
        rw [hC_eq, ← mul_assoc]
        have hmul_one :
            (((k : ℝ) + 3) / ((k : ℝ) + 2)) * (-(((k : ℝ) + 2) / ((k : ℝ) + 3))) = -1 := by
          field_simp [hden1, hden2]
        rw [hmul_one, neg_one_mul]
      have hcomb :
          coeffSaddleNorm ρ (k + 1) + coeffSaddleNorm ρ (k + 1) / ((k : ℝ) + 2) =
            (((k : ℝ) + 3) / ((k : ℝ) + 2)) * coeffSaddleNorm ρ (k + 1) := by
        field_simp [hden1]; ring
      linarith only [hC_cleared, hcomb]
    have hcast :
        (∑ j : Fin (k + 2), b j.1 * (coeffSaddleNorm ρ (k + 1 - j.1) : ℂ)) +
          (ρ : ℂ) * (∑ m : Fin (k + 1), d m.1 * (coeffSaddleNorm ρ (k - m.1) : ℂ)) =
          (((∑ j : Fin (k + 2), bReal j.1 * coeffSaddleNorm ρ (k + 1 - j.1)) +
            ρ * (∑ m : Fin (k + 1), dReal m.1 * coeffSaddleNorm ρ (k - m.1)) : ℝ) : ℂ) := by
      simp_rw [hd_eq]
      push_cast
      rfl
    rw [hcast, hreal, Complex.ofReal_zero]
  have hsum_comb :
      (∑ n ∈ Finset.range (M + 1),
        (∑ j : Fin (n + 1), b j.1 * (coeffSaddleNorm ρ (n - j.1) : ℂ)) * z ^ (1 * n)) +
      (ρ : ℂ) * z *
        (∑ k ∈ Finset.range (M + 1),
          (∑ m : Fin (k + 1), d m.1 * (coeffSaddleNorm ρ (k - m.1) : ℂ)) * z ^ (1 * k)) =
      1 + (ρ : ℂ) * (∑ m : Fin (M + 1), d m.1 * (coeffSaddleNorm ρ (M - m.1) : ℂ)) *
        z ^ (M + 1) := by
    rw [Finset.sum_range_succ' _ M, hrec_zero, mul_zero, pow_zero, mul_one,
      Finset.sum_range_succ _ M]
    simp_rw [one_mul]
    rw [mul_add, Finset.mul_sum]
    have hcancel_sum :
        (∑ k ∈ Finset.range M,
          (∑ j : Fin (k + 2), b j.1 * (coeffSaddleNorm ρ (k + 1 - j.1) : ℂ)) * z ^ (k + 1)) +
        (∑ k ∈ Finset.range M,
          (ρ : ℂ) * z *
            ((∑ m : Fin (k + 1), d m.1 * (coeffSaddleNorm ρ (k - m.1) : ℂ)) * z ^ k)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hpow_k :
          (ρ : ℂ) * z *
            ((∑ m : Fin (k + 1), d m.1 * (coeffSaddleNorm ρ (k - m.1) : ℂ)) * z ^ k) =
          ((ρ : ℂ) * (∑ m : Fin (k + 1), d m.1 * (coeffSaddleNorm ρ (k - m.1) : ℂ))) *
            z ^ (k + 1) := by
        rw [pow_succ']
        ring
      rw [hpow_k, ← add_mul, hrec_succ k, zero_mul]
    have hlast :
        (ρ : ℂ) * z *
          ((∑ m : Fin (M + 1), d m.1 * (coeffSaddleNorm ρ (M - m.1) : ℂ)) * z ^ M) =
        (ρ : ℂ) * (∑ m : Fin (M + 1), d m.1 * (coeffSaddleNorm ρ (M - m.1) : ℂ)) *
          z ^ (M + 1) := by
      rw [pow_succ']
      ring
    rw [hlast]
    linear_combination hcancel_sum
  have hD_sq_z :
      D z ^ 2 = z ^ 2 * ((∑ m ∈ Finset.range (M + 1), d m * z ^ (1 * m)) +
        z ^ (1 * (M + 1)) * R₁ z) := by
    rw [hD_eq, mul_pow, sq (∑ j ∈ _, _), hD_sq]
  dsimp only [R]
  have h1 :
      (D z + (ρ : ℂ) * D z ^ 2) * coeffSaddlePolyDeriv ρ M z - z =
        z * ((∑ j ∈ Finset.range (M + 1), b j * z ^ (1 * j)) * coeffSaddlePolyDeriv ρ M z) +
          (ρ : ℂ) * z ^ 2 *
            ((∑ m ∈ Finset.range (M + 1), d m * z ^ (1 * m)) * coeffSaddlePolyDeriv ρ M z) +
          (ρ : ℂ) * z ^ 2 * (z ^ (1 * (M + 1)) * R₁ z) * coeffSaddlePolyDeriv ρ M z - z := by
    rw [hD_sq_z, hD_eq]
    ring
  rw [h1, hb_mul, hd_mul]
  have h2 :
      z * ((∑ n ∈ Finset.range (M + 1),
            (∑ j : Fin (n + 1), b j.1 * (coeffSaddleNorm ρ (n - j.1) : ℂ)) * z ^ (1 * n)) +
          z ^ (1 * (M + 1)) * R₀ z) +
        (ρ : ℂ) * z ^ 2 *
          ((∑ k ∈ Finset.range (M + 1),
              (∑ m : Fin (k + 1), d m.1 * (coeffSaddleNorm ρ (k - m.1) : ℂ)) * z ^ (1 * k)) +
            z ^ (1 * (M + 1)) * R₂ z) +
        (ρ : ℂ) * z ^ 2 * (z ^ (1 * (M + 1)) * R₁ z) * coeffSaddlePolyDeriv ρ M z - z =
      z * ((∑ n ∈ Finset.range (M + 1),
              (∑ j : Fin (n + 1), b j.1 * (coeffSaddleNorm ρ (n - j.1) : ℂ)) * z ^ (1 * n)) +
            (ρ : ℂ) * z *
              (∑ k ∈ Finset.range (M + 1),
                (∑ m : Fin (k + 1), d m.1 * (coeffSaddleNorm ρ (k - m.1) : ℂ)) * z ^ (1 * k)) - 1) +
        z * z ^ (1 * (M + 1)) * R₀ z +
        (ρ : ℂ) * z ^ 2 * z ^ (1 * (M + 1)) * R₂ z +
        (ρ : ℂ) * z ^ 2 * z ^ (1 * (M + 1)) * R₁ z * coeffSaddlePolyDeriv ρ M z := by
    ring
  rw [h2, hsum_comb, one_mul]
  rw [show M + 2 = (M + 1) + 1 by ring, pow_succ']
  ring

/-- **Quadratic-Saddle Riccati Phase Residual Lemma.** Let $u_0 \in \text{stripS}$, let
$t_0 = \tan u_0$ and $\alpha \in \mathbb{C}$ satisfy $1 + t_0^2 = \alpha$, let
$\sigma, \zeta \in \mathbb{C}$ and $\rho \in \mathbb{R}$ satisfy $t_0 \sigma = 1$ and
$(\rho : \mathbb{C}) = \frac{1}{2} \alpha \sigma^2$, and let $M \ge 1$. For
$U_M(w) = u_0 + \sigma V_M(\rho, \zeta w)$, there exist $\delta_0 > 0$ and $C \ge 0$ such that
for all $w \in [-\delta_0, \delta_0]$, `U_M w ∈ stripS` and
$\|\tan(U_M(w)) - t_0 - \alpha (U_M(w) - u_0) - \alpha \sigma (\zeta w)^2\| \le C |w|^{M+3}$. -/
theorem exists_phase_rem_coeffSaddleNorm {u₀ α σ ζ : ℂ} {ρ : ℝ} (hu₀ : u₀ ∈ stripS)
    (hα : 1 + Complex.tan u₀ ^ 2 = α) (hσ : Complex.tan u₀ * σ = 1)
    (hρ : (ρ : ℂ) = (1 / 2 : ℂ) * α * σ ^ 2) {M : ℕ} (hM : 1 ≤ M) :
    let U : ℝ → ℂ := fun w ↦ u₀ + σ * coeffSaddlePoly ρ M (ζ * (w : ℂ))
    ∃ δ₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ w ∈ Set.Icc (-δ₀) δ₀,
      U w ∈ stripS ∧
        ‖Complex.tan (U w) - Complex.tan u₀ - α * (U w - u₀) - α * σ * (ζ * (w : ℂ)) ^ 2‖ ≤
          C * |w| ^ (M + 3) := by
  intro U
  let t₀ : ℂ := Complex.tan u₀
  let D : ℂ → ℂ := fun z ↦ coeffSaddlePoly ρ M z + z ^ 2
  obtain ⟨R₀, hR₀_cont, hR₀_eq⟩ := exists_continuous_coeffSaddleNorm_poly_rem ρ hM
  have hV0 : coeffSaddlePoly ρ M 0 = 0 := by
    dsimp only [coeffSaddlePoly]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [zero_pow (by omega), mul_zero]
  have hU0 : U 0 = u₀ := by simp [U, hV0]
  have hU_cont : Continuous U := by dsimp [U, coeffSaddlePoly]; fun_prop
  have hV_deriv :
      ∀ w : ℝ,
        HasDerivAt (fun s : ℝ ↦ coeffSaddlePoly ρ M (ζ * (s : ℂ)))
          (ζ * coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ))) w := by
    intro w
    dsimp only [coeffSaddlePoly, coeffSaddlePolyDeriv]
    have hlin : HasDerivAt (fun s : ℝ ↦ ζ * (s : ℂ)) ζ w := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).const_mul ζ
    have h := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (M + 1)) ↦
      (hlin.pow (k + 1)).const_mul (((coeffSaddleNorm ρ k / ((k : ℝ) + 1) : ℝ) : ℂ))
    refine h.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpos : (k : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show (k : ℝ) + 1 ≠ 0 by positivity)
    rw [Nat.add_sub_cancel]
    have hcancel :
        (((coeffSaddleNorm ρ k / ((k : ℝ) + 1) : ℝ) : ℂ)) * (((k + 1 : ℕ) : ℂ)) =
          (coeffSaddleNorm ρ k : ℂ) := by
      push_cast
      exact div_mul_cancel₀ _ hpos
    calc (((coeffSaddleNorm ρ k / ((k : ℝ) + 1) : ℝ) : ℂ)) *
            (((k + 1 : ℕ) : ℂ) * (ζ * (w : ℂ)) ^ k * ζ)
        = ((((coeffSaddleNorm ρ k / ((k : ℝ) + 1) : ℝ) : ℂ)) * (((k + 1 : ℕ) : ℂ))) *
            (ζ * (ζ * (w : ℂ)) ^ k) := by ring
      _ = ζ * ((coeffSaddleNorm ρ k : ℂ) * (ζ * (w : ℂ)) ^ k) := by rw [hcancel]; ring
  have hU_deriv :
      ∀ w : ℝ, HasDerivAt U (σ * ζ * coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ))) w := by
    intro w
    have h1 := ((hV_deriv w).const_mul σ).const_add u₀
    exact h1.congr_deriv (by ring)
  have hnhds : U ⁻¹' stripS ∈ 𝓝 (0 : ℝ) := by
    refine hU_cont.continuousAt.preimage_mem_nhds ?_
    rw [hU0]
    exact isOpen_stripS.mem_nhds hu₀
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ₁ : ℝ := r₀ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hr₀_pos
  have hmem_strip : ∀ w ∈ Set.Icc (-δ₁) δ₁, U w ∈ stripS := by
    intro w hw
    apply hr₀_sub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hw).trans_lt (half_lt_self hr₀_pos)
  let E : ℝ → ℂ := fun w ↦
    Complex.tan (U w) - t₀ - α * (U w - u₀) - α * σ * (ζ * (w : ℂ)) ^ 2
  have hE0 : E 0 = 0 := by simp [E, hU0, t₀]
  have hE_eq_D : ∀ w : ℝ, Complex.tan (U w) - t₀ = α * σ * D (ζ * (w : ℂ)) + E w := by
    intro w
    dsimp only [E, D, U, t₀]
    ring
  let R : ℝ → ℂ := fun w ↦ 2 * α * σ * ζ ^ (M + 3) * R₀ (ζ * (w : ℂ))
  have hR_cont : Continuous R := by
    dsimp only [R]
    exact continuous_const.mul (hR₀_cont.comp (continuous_const.mul Complex.continuous_ofReal))
  let factor : ℝ → ℂ := fun w ↦
    (Complex.tan (U w) + t₀ + α * σ * D (ζ * (w : ℂ))) *
      (σ * ζ * coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ)))
  let E' : ℝ → ℂ := fun w ↦ factor w * E w + ((w ^ (M + 2) : ℝ) : ℂ) * R w
  have hE_deriv : ∀ w ∈ Set.Icc (-δ₁) δ₁, HasDerivAt E (E' w) w := by
    intro w hw
    have htan_w : HasDerivAt (fun s : ℝ ↦ Complex.tan (U s))
        ((1 + Complex.tan (U w) ^ 2) * (σ * ζ * coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ)))) w := by
      have h1 := hasDerivAt_tan_of_mem_stripS (hmem_strip w hw)
      rw [inv_cos_sq_eq_one_add_tan_sq (hmem_strip w hw)] at h1
      simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm] using
        (h1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt w (hU_deriv w)
    have hlin_u : HasDerivAt (fun s : ℝ ↦ α * (U s - u₀))
        (α * (σ * ζ * coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ)))) w :=
      ((hU_deriv w).sub_const u₀).const_mul α
    have hpow2 : HasDerivAt (fun s : ℝ ↦ α * σ * (ζ * (s : ℂ)) ^ 2)
        (2 * α * σ * ζ * (ζ * (w : ℂ))) w := by
      have hlin : HasDerivAt (fun s : ℝ ↦ ζ * (s : ℂ)) ζ w := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := w)).const_mul ζ
      have h1 := (hlin.pow 2).const_mul (α * σ)
      refine h1.congr_deriv ?_
      ring
    have h2 := ((htan_w.sub_const t₀).sub hlin_u).sub hpow2
    refine h2.congr_deriv ?_
    dsimp only [E', factor, R]
    have hDw : Complex.tan (U w) - t₀ = α * σ * D (ζ * (w : ℂ)) + E w := hE_eq_D w
    have hR₀w :
        (D (ζ * (w : ℂ)) + (ρ : ℂ) * D (ζ * (w : ℂ)) ^ 2) *
            coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ)) - ζ * (w : ℂ) =
          (ζ * (w : ℂ)) ^ (M + 2) * R₀ (ζ * (w : ℂ)) :=
      hR₀_eq (ζ * (w : ℂ))
    have hpow_z :
        2 * α * σ * ζ * ((ζ * (w : ℂ)) ^ (M + 2) * R₀ (ζ * (w : ℂ))) =
          ((w ^ (M + 2) : ℝ) : ℂ) * (2 * α * σ * ζ ^ (M + 3) * R₀ (ζ * (w : ℂ))) := by
      rw [mul_pow, Complex.ofReal_pow, pow_succ' ζ (M + 2)]
      ring
    rw [← hpow_z, ← hR₀w]
    dsimp only [t₀] at hα hσ hDw ⊢
    generalize D (ζ * (w : ℂ)) = Dw at hDw hR₀w ⊢
    generalize E w = Ew at hDw ⊢
    generalize Complex.tan (U w) = Tw at hDw ⊢
    generalize Complex.tan u₀ = T₀ at hα hσ hDw ⊢
    generalize coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ)) = V'w at ⊢
    linear_combination
      (σ * ζ * V'w) * hα +
      (2 * α * σ * Dw * ζ * V'w) * hσ -
      (2 * α * σ * Dw ^ 2 * ζ * V'w) * hρ +
      ((Tw + T₀ + α * σ * Dw) * (σ * ζ * V'w)) * hDw
  have hfactor_contOn : ContinuousOn factor (Set.Icc (-δ₁) δ₁) := by
    dsimp only [factor]
    have htan_cont : ContinuousOn (fun w ↦ Complex.tan (U w)) (Set.Icc (-δ₁) δ₁) :=
      differentiableOn_tan_stripS.continuousOn.comp hU_cont.continuousOn hmem_strip
    have hD_cont : Continuous (fun w : ℝ ↦ α * σ * D (ζ * (w : ℂ))) := by
      dsimp only [D, coeffSaddlePoly]
      fun_prop
    have hVD_cont : Continuous (fun w : ℝ ↦ σ * ζ * coeffSaddlePolyDeriv ρ M (ζ * (w : ℂ))) := by
      dsimp only [coeffSaddlePolyDeriv]
      fun_prop
    exact ((htan_cont.add continuousOn_const).add hD_cont.continuousOn).mul hVD_cont.continuousOn
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hfactor_contOn
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-δ₁) δ₁) hR_cont.continuousOn
  let L : ℝ := max L₀ 0
  let C₁ : ℝ := max C₀ 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hbound : ∀ w ∈ Set.Icc (-δ₁) δ₁, ‖E' w‖ ≤ L * ‖E w‖ + C₁ * |w| ^ (M + 2) := by
    intro w hw
    have h1 : ‖E' w‖ ≤ ‖factor w‖ * ‖E w‖ + |w| ^ (M + 2) * ‖R w‖ := by
      dsimp only [E']
      calc ‖factor w * E w + ((w ^ (M + 2) : ℝ) : ℂ) * R w‖
          ≤ ‖factor w * E w‖ + ‖((w ^ (M + 2) : ℝ) : ℂ) * R w‖ := norm_add_le _ _
        _ = ‖factor w‖ * ‖E w‖ + |w| ^ (M + 2) * ‖R w‖ := by
          rw [norm_mul (factor w), norm_mul (((w ^ (M + 2) : ℝ) : ℂ)),
            Complex.norm_real, Real.norm_eq_abs (w ^ (M + 2)), abs_pow]
    have hfac_le : ‖factor w‖ ≤ L := (hL₀ w hw).trans (le_max_left _ _)
    have hR_le : ‖R w‖ ≤ C₁ := (hC₀ w hw).trans (le_max_left _ _)
    have h2 : ‖factor w‖ * ‖E w‖ ≤ L * ‖E w‖ :=
      mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)
    have h3 : |w| ^ (M + 2) * ‖R w‖ ≤ C₁ * |w| ^ (M + 2) := by
      rw [mul_comm C₁]
      exact mul_le_mul_of_nonneg_left hR_le (by positivity)
    linarith only [h1, h2, h3]
  let δ₀ : ℝ := min δ₁ (1 / (2 * (L + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min hδ₁_pos (div_pos one_pos (by positivity))
  refine ⟨δ₀, hδ₀_pos, 2 * C₁, by positivity, fun w hw ↦ ?_⟩
  have hw_abs : |w| ≤ δ₀ := abs_le.mpr hw
  have hw_δ₁ : w ∈ Set.Icc (-δ₁) δ₁ := abs_le.mp (hw_abs.trans (min_le_left _ _))
  refine ⟨hmem_strip w hw_δ₁, ?_⟩
  exact norm_le_of_deriv_le_linear hL_nn hC₁_nn hE0 hE_deriv hbound hw_abs

end Papers.arxiv_2109_00529

end
