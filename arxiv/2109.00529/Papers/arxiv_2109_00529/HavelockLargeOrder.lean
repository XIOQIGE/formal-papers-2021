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

public import Papers.arxiv_2109_00529.SaddleQuadraticBridge

/-!
# Large-Order and Fixed-Order Asymptotic Expansions of the Havelock Function (`arXiv:2109.00529v1`)

This module establishes the asymptotic expansions of the Havelock function $h_\nu(x)$ from
Section 1 (Eq. 1.6), Section 3 (Theorems 4, 5, and 6), and Appendix A of R. B. Paris,
*The asymptotic expansion of the Bateman and Havelock functions of large order and argument*
(`arXiv:2109.00529v1`), together with Case-1 erratum disproofs for two misprinted expressions in
Sections 3.2 and 3.3:

1. **Section 3.1 (Theorem 4, $a > 1$, ``)**:
   - `havelockH_large_order_gt_one_isBigO`: oscillatory saddle + algebraic imaginary-axis
     expansion of $h_{ax}(x)$ for fixed $a > 1$ as $x \to +\infty$.
2. **Section 3.2 (Theorem 5, $0 < a < 1$, ``, ``, ``,
   ``)**:
   - `havelock_imAxis_monomial_eq_lowerIncompleteGamma`,
     `integral_exp_neg_batemanPsi_imAxis_eq`,
     `hasAllOrdersPoincareExpansion_havelockH_saddle_lt_one`,
     `not_havelockH_saddle_lt_one_printed_prefactor_isBigO` (Case-1 erratum disproof at
     $a = 1/2$ for the misprinted $x^{-1/2}$ prefactor in Eqs. 3.4–3.5),
     `monotoneOn_tanh_sub_mul`, `havelockH_large_order_lt_one_incompleteGamma_isBigO`, and
     `hasAllOrdersPoincareExpansion_havelockH_large_order_lt_one`.
3. **Section 3.3 (Theorem 6, $a = 1$, ``, ``)**:
   - `hasAllOrdersPoincareExpansion_havelockH_equal_order`: all-orders coalesced double-saddle
     expansion of $h_\nu(\nu)$ as $\nu \to +\infty$.
   - `havelockH_equal_order_eight_term_isBigO`: explicit 8-term expansion (Eq. 3.9, with the
     repaired coefficient $2/25$ at $k = 3$) and
     `not_havelockH_equal_order_printed_two_div_35_isBigO` (Case-1 erratum disproof for the
     misprinted $2/35$).
4. **Section 1 Eq. (1.6) and Appendix A (``, ``, ``)**:
   - `hasAllOrdersPoincareExpansion_havelockH_fixed_order` and
     `hasAllOrdersPoincareExpansion_havelockH_fixed_order_neg`: all-orders fixed-order
     Poincaré expansions of $h_\nu(x)$ and $h_\nu(-x)$ as $x \to +\infty$ for any fixed
     $\nu \in \mathbb{R}$.
-/

public section

noncomputable section

open Real Complex MeasureTheory Filter Topology Set
open scoped Interval BigOperators Nat

namespace Papers.arxiv_2109_00529

/-! ### Private Algebraic and Asymptotic Helpers -/

private theorem pochhammerReal_succ_left (a : ℝ) :
    ∀ m : ℕ, pochhammerReal a (m + 1) = a * pochhammerReal (a + 1) m
  | 0 => by simp [pochhammerReal_succ]
  | m + 1 => by
    rw [pochhammerReal_succ a (m + 1), pochhammerReal_succ (a + 1) m, pochhammerReal_succ_left a m]
    push_cast
    ring

private theorem sum_range_two_mul_I_pow (N : ℕ) (d : ℕ → ℝ) :
    (∑ m ∈ Finset.range (2 * N), Complex.I ^ m * (d m : ℂ)) =
      ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * d (2 * k) : ℝ) : ℂ) +
        Complex.I * ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * d (2 * k + 1) : ℝ) : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hidx : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
    rw [hidx, Finset.sum_range_succ _ (2 * N + 1), Finset.sum_range_succ _ (2 * N), ih,
      Finset.sum_range_succ _ N, Finset.sum_range_succ _ N]
    have heven : Complex.I ^ (2 * N) = (((-1 : ℝ) ^ N : ℝ) : ℂ) := by
      rw [pow_mul, Complex.I_sq]
      push_cast
      rfl
    have hodd : Complex.I ^ (2 * N + 1) = Complex.I * (((-1 : ℝ) ^ N : ℝ) : ℂ) := by
      rw [pow_succ', heven]
    rw [heven, hodd]
    push_cast
    ring

private theorem not_const_mul_rpow_isBigO_rpow {c α β : ℝ} (hc : c ≠ 0) (hαβ : β < α) :
    ¬ ((fun x : ℝ ↦ c * x ^ α) =O[atTop] (fun x : ℝ ↦ x ^ β)) := by
  intro hO
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [Filter.eventually_atTop] at hC
  obtain ⟨X, hX⟩ := hC
  have hdiff : 0 < α - β := sub_pos.mpr hαβ
  have hca : 0 < |c| := abs_pos.mpr hc
  let M : ℝ := max 1 ((|C| + 1) / |c|)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let x : ℝ := max (max X 1) (M ^ (1 / (α - β)))
  have hx_ge_X : X ≤ x := (le_max_left _ _).trans (le_max_left _ _)
  have hx_ge_one : 1 ≤ x := (le_max_right _ _).trans (le_max_left _ _)
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx_ge_one
  have hx_ge_pow : M ^ (1 / (α - β)) ≤ x := le_max_right _ _
  have hle := hX x hx_ge_X
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hx_pos α),
    abs_of_pos (Real.rpow_pos_of_pos hx_pos β)] at hle
  have hpow_ge : M ≤ x ^ (α - β) := by
    calc M = (M ^ (1 / (α - β))) ^ (α - β) := by
          rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hdiff.ne', Real.rpow_one]
      _ ≤ x ^ (α - β) := Real.rpow_le_rpow (Real.rpow_pos_of_pos hM_pos _).le hx_ge_pow hdiff.le
  have hM_ge : (|C| + 1) / |c| ≤ M := le_max_right _ _
  have hmul_gt : C < |c| * x ^ (α - β) := by
    have h1 : |C| + 1 ≤ |c| * M := (div_le_iff₀' hca).mp hM_ge
    have h2 : |c| * M ≤ |c| * x ^ (α - β) := mul_le_mul_of_nonneg_left hpow_ge hca.le
    linarith [le_abs_self C]
  have hcontra : |c| * x ^ (α - β) ≤ C := by
    have hβ_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx_pos β
    have hsplit : x ^ α = x ^ (α - β) * x ^ β := by
      rw [← Real.rpow_add hx_pos, sub_add_cancel]
    rw [hsplit, ← mul_assoc] at hle
    exact le_of_mul_le_mul_right hle hβ_pos
  linarith

private theorem isBigO_im_of_isBigO {f : ℝ → ℂ} {g : ℝ → ℝ}
    (h : f =O[atTop] g) : (fun x ↦ (f x).im) =O[atTop] g := by
  have him : (fun x ↦ (f x).im) =O[atTop] f :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact Complex.abs_im_le_norm (f x))
  exact him.trans h

private theorem isBigO_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ i ∈ s, f i =O[atTop] g) :
    (fun x ↦ ∑ i ∈ s, f i x) =O[atTop] g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (Asymptotics.isBigO_zero g atTop)
  | insert j s hj ih =>
    have h1 : f j =O[atTop] g := hf j (Finset.mem_insert_self j s)
    have h2 : (fun x ↦ ∑ i ∈ s, f i x) =O[atTop] g :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert hj] using h1.add h2

/-! ### 1. Section 3.1: Theorem 4 ($a > 1$, ``) -/

/-- **Theorem 4 ($a > 1$, Eq. 3.1, ``).** For fixed $a > 1$ and every $N \in \mathbb{N}$,
$h_{ax}(x)$ admits the oscillatory real-saddle + algebraic imaginary-axis asymptotic expansion
with error $O(x^{-(4N+1)/2})$ as $x \to +\infty$. -/
theorem havelockH_large_order_gt_one_isBigO {a : ℝ} (ha : 1 < a) (N : ℕ) :
    (fun x : ℝ ↦
      havelockH (a * x) x -
        ((2 / Real.sqrt (Real.pi * a * Real.sqrt (a - 1))) *
            (Real.sin (saddlePhasePhi a x) *
                ∑ k ∈ Finset.range N,
                  (-1 : ℝ) ^ k * pochhammerReal (1 / 2) (2 * k) * coeffA a (2 * k) *
                    x ^ (-(((4 * k + 1 : ℕ) : ℝ) / 2)) +
              (1 / 2 : ℝ) * Real.cos (saddlePhasePhi a x) *
                ∑ k ∈ Finset.range N,
                  (-1 : ℝ) ^ k * pochhammerReal (3 / 2) (2 * k) * coeffA a (2 * k + 1) *
                    x ^ (-(((4 * k + 3 : ℕ) : ℝ) / 2))) -
          (2 / Real.pi) *
            ∑ k ∈ Finset.range N,
              ((2 * k).factorial : ℝ) * coeffC a k / ((a - 1) * x) ^ (2 * k + 1))) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(((4 * N + 1 : ℕ) : ℝ) / 2))) := by
  have h := isBigO_im_of_isBigO (integral_exp_batemanPsi_gt_one_sub_isBigO ha N)
  refine h.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  let d : ℕ → ℝ := fun m ↦
    pochhammerReal (1 / 2) m * coeffA a m * x ^ (-(((2 * m + 1 : ℕ) : ℝ) / 2))
  have hsum_split :
      (∑ m ∈ Finset.range (2 * N), Complex.I ^ m * (d m : ℂ)) =
        ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * d (2 * k) : ℝ) : ℂ) +
          Complex.I * ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * d (2 * k + 1) : ℝ) : ℂ) :=
    sum_range_two_mul_I_pow N d
  have hexp_phi :
      Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) =
        (Real.cos (saddlePhasePhi a x) : ℂ) +
          Complex.I * (Real.sin (saddlePhasePhi a x) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm Complex.I]
  have him_sum_c :
      (Complex.I * ((2 / Real.pi : ℝ) : ℂ) *
        ∑ k ∈ Finset.range N,
          ((((2 * k).factorial : ℝ) * coeffC a k /
            ((a - 1) * x) ^ (2 * k + 1) : ℝ) : ℂ)).im =
        (2 / Real.pi) *
          ∑ k ∈ Finset.range N,
            ((2 * k).factorial : ℝ) * coeffC a k / ((a - 1) * x) ^ (2 * k + 1) := by
    rw [← Complex.ofReal_sum, mul_assoc, ← Complex.ofReal_mul]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      one_mul, zero_mul, zero_add]
  have hodd_sum :
      (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * d (2 * k + 1)) =
        (1 / 2 : ℝ) *
          ∑ k ∈ Finset.range N,
            (-1 : ℝ) ^ k * pochhammerReal (3 / 2) (2 * k) * coeffA a (2 * k + 1) *
              x ^ (-(((4 * k + 3 : ℕ) : ℝ) / 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [d]
    have hpoch : pochhammerReal (1 / 2) (2 * k + 1) =
        (1 / 2 : ℝ) * pochhammerReal (3 / 2) (2 * k) := by
      rw [pochhammerReal_succ_left]; norm_num
    rw [hpoch, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by omega]
    ring
  have heven_sum :
      (∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * d (2 * k)) =
        ∑ k ∈ Finset.range N,
          (-1 : ℝ) ^ k * pochhammerReal (1 / 2) (2 * k) * coeffA a (2 * k) *
            x ^ (-(((4 * k + 1 : ℕ) : ℝ) / 2)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      dsimp [d]; rw [show 2 * (2 * k) + 1 = 4 * k + 1 by omega]; ring
  rw [Complex.sub_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, ← havelockH_mul_eq_im_integral_exp_batemanPsi, him_sum_c]
  congr 1
  congr 1
  change (((2 / Real.sqrt (Real.pi * a * Real.sqrt (a - 1)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (saddlePhasePhi a x : ℂ)) *
      ∑ m ∈ Finset.range (2 * N), Complex.I ^ m * (d m : ℂ)).im = _
  rw [hsum_split, hexp_phi, mul_assoc]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, one_mul, add_zero, zero_add, sub_zero]
  rw [heven_sum, hodd_sum]
  ring

/-! ### 2. Section 3.2: Theorem 5 ($0 < a < 1$, ``–``) and Case-1 Erratum -/

/-- Monomial lower incomplete gamma evaluation along the imaginary axis for $0 < a < 1$
(Eq. 3.2, ``):
$\frac{1}{\pi} C_k(a) \int_0^{(\tanh|u_0| - a|u_0|)/(1-a)} w^{2k}
\mathrm{e}^{-(1-a)xw}\,\mathrm{d}w =
\frac{1}{\pi (1-a) x} \frac{C_k(a)}{((1-a)x)^{2k}} \gamma(2k + 1, x\Psi(a))$. -/
theorem havelock_imAxis_monomial_eq_lowerIncompleteGamma {a x : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hx : 0 < x) (k : ℕ) :
    (1 / Real.pi) * coeffC a k *
        (∫ w in (0 : ℝ)..((Real.tanh (saddleImU0 a) - a * saddleImU0 a) / (1 - a)),
          w ^ (2 * k) * Real.exp (-((1 - a) * x * w))) =
      (1 / (Real.pi * (1 - a) * x)) * (coeffC a k / ((1 - a) * x) ^ (2 * k)) *
        TauCeti.lowerIncompleteGamma ((2 * k : ℝ) + 1) (x * saddlePsi a) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hlam : 0 < (1 - a) * x := mul_pos h1a hx
  have hnum : Real.tanh (saddleImU0 a) - a * saddleImU0 a = saddlePsi a := by
    rw [tanh_saddleImU0 ha0, saddlePsi_def, saddleImU0_def]
  have hw₀ : 0 ≤ (Real.tanh (saddleImU0 a) - a * saddleImU0 a) / (1 - a) := by
    rw [hnum]; exact div_nonneg (saddlePsi_pos ha0 ha1).le h1a.le
  have hint := intervalIntegral_pow_mul_exp_neg_mul_eq_lowerIncompleteGamma (2 * k) hlam hw₀
  have harg : (1 - a) * x * ((Real.tanh (saddleImU0 a) - a * saddleImU0 a) / (1 - a)) =
      x * saddlePsi a := by
    rw [hnum]; field_simp [h1a.ne']
  rw [hint, harg, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  have hne_pi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hne_lam : (1 - a) * x ≠ 0 := hlam.ne'
  have hne_pow : ((1 - a) * x) ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hne_lam
  field_simp [hne_pi, h1a.ne', hx.ne', hne_lam, hne_pow]

/-- Negation symmetry of the imaginary-axis integral (Eq. 3.3, ``):
$\int_0^{-|u_0|} \mathrm{e}^{-x(a\eta - \tanh\eta)}\,\mathrm{d}\eta =
-\int_0^{|u_0|} \mathrm{e}^{x(a\eta - \tanh\eta)}\,\mathrm{d}\eta$. -/
theorem integral_exp_neg_batemanPsi_imAxis_eq (a x : ℝ) :
    (∫ η in (0 : ℝ)..(-saddleImU0 a), Real.exp (-(x * (a * η - Real.tanh η)))) =
      -∫ η in (0 : ℝ)..(saddleImU0 a), Real.exp (x * (a * η - Real.tanh η)) := by
  have hcomp := intervalIntegral.integral_comp_neg
    (f := fun η : ℝ ↦ Real.exp (-(x * (a * η - Real.tanh η))))
    (a := (0 : ℝ)) (b := saddleImU0 a)
  rw [neg_zero] at hcomp
  have hcongr :
      (∫ η in (0 : ℝ)..(saddleImU0 a), Real.exp (-(x * (a * (-η) - Real.tanh (-η))))) =
        ∫ η in (0 : ℝ)..(saddleImU0 a), Real.exp (x * (a * η - Real.tanh η)) :=
    intervalIntegral.integral_congr fun η _ ↦ by rw [Real.tanh_neg]; congr 1; ring
  rw [hcongr] at hcomp
  rw [intervalIntegral.integral_symm (-saddleImU0 a) 0, ← hcomp]

/-- Repaired all-orders Poincaré expansion of the exponentially small saddle contribution to
$h_{ax}(x)$ for $0 < a < 1$ (Eq. 3.4, ``):
$\mathrm{e}^{x\Psi(a)} \left(h_{ax}(x) - \frac{2}{\pi}
\int_0^{|u_0|} \mathrm{e}^{x(a\eta - \tanh\eta)}\,\mathrm{d}\eta\right)
\sim \frac{1}{\pi} \sum_{k=0}^\infty (-1)^k k!\,\hat{A}_{2k+1}(a) x^{-(k+1)}$. -/
theorem hasAllOrdersPoincareExpansion_havelockH_saddle_lt_one {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (x : ℝ) ↦ x ^ (-((k + 1 : ℕ) : ℝ)))
      (fun x : ℝ ↦
        Real.exp (x * saddlePsi a) *
          (havelockH (a * x) x -
            (2 / Real.pi) *
              ∫ η in (0 : ℝ)..(saddleImU0 a), Real.exp (x * (a * η - Real.tanh η))))
      (fun k : ℕ ↦ (1 / Real.pi) * (-1 : ℝ) ^ k * (k.factorial : ℝ) * coeffAhatOdd a k) := by
  have h := (hasAllOrdersPoincareExpansion_saddle_lt_one ha0 ha1).2
  have hfun :
      (fun x : ℝ ↦
        Real.exp (x * saddlePsi a) *
          ((2 / Real.pi) *
            ((∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((x : ℂ) * batemanPsi a (u : ℂ))) -
              Complex.radialPrimitive
                (fun u ↦ Complex.exp ((x : ℂ) * batemanPsi a u)) 0
                ((saddleImU0 a : ℂ) * Complex.I)).im)) =
      (fun x : ℝ ↦
        Real.exp (x * saddlePsi a) *
          (havelockH (a * x) x -
            (2 / Real.pi) *
              ∫ η in (0 : ℝ)..(saddleImU0 a), Real.exp (x * (a * η - Real.tanh η)))) := by
    ext x
    rw [Complex.sub_im, mul_sub, ← havelockH_mul_eq_im_integral_exp_batemanPsi,
      radialPrimitive_exp_mul_batemanPsi_mul_I_im]
  rwa [hfun] at h

/-- **Case-1 Erratum Disproof (Section 3.2, Eqs. 3.4–3.5, ``, ``).**
At $a = 1/2$, replacing the true $O(x^{-1})$ leading term of the saddle contribution by the
misprinted $x^{-1/2}$ prefactor
$\frac{(1 - 1/2)^{-1/4}}{\pi \sqrt{(1/2) x}} \hat{A}_1(1/2)$ does not give an $O(x^{-1})$
remainder as $x \to +\infty$ (see `README.md#formalization-notes`). -/
theorem not_havelockH_saddle_lt_one_printed_prefactor_isBigO :
    ¬ ((fun x : ℝ ↦
      Real.exp (x * saddlePsi (1 / 2)) *
        (havelockH ((1 / 2 : ℝ) * x) x -
          (2 / Real.pi) *
            ∫ η in (0 : ℝ)..(saddleImU0 (1 / 2)),
              Real.exp (x * ((1 / 2 : ℝ) * η - Real.tanh η))) -
      ((1 - (1 / 2 : ℝ)) ^ (-(1 / 4 : ℝ)) / Real.pi) *
        ((1 / 2 : ℝ) * x) ^ (-(1 / 2 : ℝ)) * coeffAhatOdd (1 / 2) 0) =O[atTop]
      (fun x : ℝ ↦ x ^ (-(1 : ℝ)))) := by
  intro hprinted
  have htrue := hasAllOrdersPoincareExpansion_havelockH_saddle_lt_one
    (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 0
  rw [Asymptotics.hasPoincareExpansion_iff] at htrue
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add, Nat.cast_one] at htrue
  have hsub := htrue.sub hprinted
  let c : ℝ :=
    ((1 - (1 / 2 : ℝ)) ^ (-(1 / 4 : ℝ)) / Real.pi) *
      ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) * coeffAhatOdd (1 / 2) 0
  have hc_ne : c ≠ 0 := by
    have hA0 : coeffAhatOdd (1 / 2) 0 = -(2 / 3 : ℝ) := by
      rw [coeffAhatOdd_zero (by norm_num) (by norm_num)]
      norm_num
    dsimp [c]
    rw [hA0]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (by norm_num)
    · exact div_ne_zero (Real.rpow_pos_of_pos (by norm_num) _).ne' Real.pi_pos.ne'
    · exact (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hO_pow : (fun x : ℝ ↦ c * x ^ (-(1 / 2 : ℝ))) =O[atTop] (fun x : ℝ ↦ x ^ (-(1 : ℝ))) := by
    refine hsub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_) EventuallyEq.rfl
    dsimp only [c]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hx.le]
    ring
  exact not_const_mul_rpow_isBigO_rpow hc_ne (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)) hO_pow

/-- Monotonicity of $y \mapsto \tanh y - a y$ on $[0, |u_0|]$ for $0 < a < 1$. -/
theorem monotoneOn_tanh_sub_mul {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    MonotoneOn (fun y : ℝ ↦ Real.tanh y - a * y) (Icc 0 (saddleImU0 a)) := by
  have htanh_mono : Monotone Real.tanh := by
    refine monotone_of_deriv_nonneg
      (fun y ↦ (hasDerivAt_tanh_one_sub_sq y).differentiableAt) fun y ↦ ?_
    rw [(hasDerivAt_tanh_one_sub_sq y).deriv]
    have hsq : Real.tanh y ^ 2 ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_le_one (sq_pos_of_pos (Real.cosh_pos y))]
      linarith [Real.cosh_sq_sub_sinh_sq y]
    linarith
  have hderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ Real.tanh t - a * t) (1 - Real.tanh y ^ 2 - a) y :=
    fun y ↦ by
      simpa [mul_one] using (hasDerivAt_tanh_one_sub_sq y).fun_sub ((hasDerivAt_id y).const_mul a)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (saddleImU0 a))
    (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
  rw [(hderiv y).deriv]
  have hy_mem : y ∈ Icc 0 (saddleImU0 a) := interior_subset hy
  have ht0 : 0 ≤ Real.tanh y := by simpa [Real.tanh_zero] using htanh_mono hy_mem.1
  have ht1 : Real.tanh y ≤ Real.sqrt (1 - a) := by
    rw [← tanh_saddleImU0 ha0]; exact htanh_mono hy_mem.2
  have hsq : Real.tanh y ^ 2 ≤ 1 - a := by
    calc Real.tanh y ^ 2 ≤ Real.sqrt (1 - a) ^ 2 := pow_le_pow_left₀ ht0 ht1 2
      _ = 1 - a := Real.sq_sqrt (sub_nonneg.mpr ha1.le)
  linarith

/-- **Theorem 5 ($0 < a < 1$, Eq. 3.5, ``).** For fixed $0 < a < 1$ and every
$N \in \mathbb{N}$, combining the repaired exponentially small saddle expansion with the lower
incomplete gamma imaginary-axis sum approximates $h_{ax}(x)$ to $O(x^{-(2N+1)})$ as
$x \to +\infty$. -/
theorem havelockH_large_order_lt_one_incompleteGamma_isBigO {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (N : ℕ) :
    (fun x : ℝ ↦
      havelockH (a * x) x -
        ((1 / Real.pi) * Real.exp (-x * saddlePsi a) *
            ∑ k ∈ Finset.range N,
              (-1 : ℝ) ^ k * (k.factorial : ℝ) * coeffAhatOdd a k *
                x ^ (-((k + 1 : ℕ) : ℝ)) +
          (2 / Real.pi) *
            ∑ k ∈ Finset.range N,
              coeffC a k *
                TauCeti.lowerIncompleteGamma ((2 * k : ℝ) + 1) (x * saddlePsi a) /
                  ((1 - a) * x) ^ (2 * k + 1))) =O[atTop]
      (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hPsi : 0 < saddlePsi a := saddlePsi_pos ha0 ha1
  have hsaddle_raw := hasAllOrdersPoincareExpansion_havelockH_saddle_lt_one ha0 ha1 N
  rw [Asymptotics.hasPoincareExpansion_iff] at hsaddle_raw
  have hexp_decay :
      (fun x : ℝ ↦ Real.exp (-x * saddlePsi a)) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((N : ℕ) : ℝ))) := by
    refine (isBigO_exp_neg_mul_rpow_neg hPsi (N : ℝ)).congr'
      (Eventually.of_forall fun x ↦ by dsimp only; congr 1; ring) EventuallyEq.rfl
  have hpiece1 :
      (fun x : ℝ ↦
        havelockH (a * x) x -
          (2 / Real.pi) *
            (∫ η in (0 : ℝ)..(saddleImU0 a), Real.exp (x * (a * η - Real.tanh η))) -
          (1 / Real.pi) * Real.exp (-x * saddlePsi a) *
            ∑ k ∈ Finset.range N,
              (-1 : ℝ) ^ k * (k.factorial : ℝ) * coeffAhatOdd a k *
                x ^ (-((k + 1 : ℕ) : ℝ))) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) := by
    have hmul := hexp_decay.mul hsaddle_raw
    refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    · dsimp only
      rw [mul_sub, ← mul_assoc, ← Real.exp_add, show -x * saddlePsi a + x * saddlePsi a = 0 by ring,
        Real.exp_zero, one_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [smul_eq_mul]
      ring
    · dsimp only
      rw [← Real.rpow_add hx]
      congr 1
      push_cast
      ring
  have him_raw := integral_exp_tanh_sub_isBigO (a := a) (s := 1) (y₀ := saddleImU0 a)
    (by simpa using h1a) (saddleImU0_pos ha0 ha1)
    (by simpa using monotoneOn_tanh_sub_mul ha0 ha1) N
  have hpiece2 :
      (fun x : ℝ ↦
        (2 / Real.pi) *
            (∫ η in (0 : ℝ)..(saddleImU0 a), Real.exp (x * (a * η - Real.tanh η))) -
          (2 / Real.pi) *
            ∑ k ∈ Finset.range N,
              ((2 * k).factorial : ℝ) * coeffC a k / ((1 - a) * x) ^ (2 * k + 1)) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) := by
    refine (him_raw.const_mul_left (2 / Real.pi)).congr' (Eventually.of_forall fun x ↦ ?_)
      EventuallyEq.rfl
    dsimp only
    rw [mul_sub]
    congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      congr 1
      ring
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_mul]
  have hpiece3 :
      (fun x : ℝ ↦
        (2 / Real.pi) *
          ∑ k ∈ Finset.range N,
            coeffC a k *
              (((2 * k).factorial : ℝ) -
                TauCeti.lowerIncompleteGamma ((2 * k : ℝ) + 1) (x * saddlePsi a)) /
              ((1 - a) * x) ^ (2 * k + 1)) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) := by
    refine (isBigO_finset_sum (Finset.range N) fun k _ ↦ ?_).const_mul_left (2 / Real.pi)
    have hgamma := (lowerIncompleteGamma_nat_sub_factorial_isBigO (2 * k) hPsi
      ((2 * N + 1 : ℕ) : ℝ)).neg_left
    have hinv_bdd :
        (fun x : ℝ ↦ coeffC a k / ((1 - a) * x) ^ (2 * k + 1)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨|coeffC a k| / (1 - a) ^ (2 * k + 1),
        (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_⟩
      have hx_pos : 0 < x := zero_lt_one.trans_le hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_div,
        abs_of_pos (pow_pos (mul_pos h1a hx_pos) _), mul_pow]
      refine div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos h1a _) ?_
      exact le_mul_of_one_le_right (pow_pos h1a _).le (one_le_pow₀ hx)
    have hmul := hinv_bdd.mul hgamma
    refine hmul.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ by simp)
    dsimp only [Pi.neg_apply]
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm x (saddlePsi a)]
    ring
  refine ((hpiece1.add hpiece2).add hpiece3).congr' (Eventually.of_forall fun x ↦ ?_)
    EventuallyEq.rfl
  dsimp only
  have hsum_combine :
      (∑ k ∈ Finset.range N,
          ((2 * k).factorial : ℝ) * coeffC a k / ((1 - a) * x) ^ (2 * k + 1)) -
        (∑ k ∈ Finset.range N,
          coeffC a k *
            (((2 * k).factorial : ℝ) -
              TauCeti.lowerIncompleteGamma ((2 * k : ℝ) + 1) (x * saddlePsi a)) /
            ((1 - a) * x) ^ (2 * k + 1)) =
        ∑ k ∈ Finset.range N,
          coeffC a k *
            TauCeti.lowerIncompleteGamma ((2 * k : ℝ) + 1) (x * saddlePsi a) /
            ((1 - a) * x) ^ (2 * k + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linear_combination -(2 / Real.pi) * hsum_combine

/-- All-orders Poincaré expansion of $h_{ax}(x)$ for fixed $0 < a < 1$ (Eq. 3.5, ``):
as $x \to +\infty$, $h_{ax}(x) \sim \frac{2}{\pi} \sum_{k=0}^\infty
\frac{(2k)!\,C_k(a)}{((1-a)x)^{2k+1}}$. -/
theorem hasAllOrdersPoincareExpansion_havelockH_large_order_lt_one {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (x : ℝ) ↦ x ^ (-((2 * k + 1 : ℕ) : ℝ)))
      (fun x : ℝ ↦ havelockH (a * x) x)
      (fun k : ℕ ↦
        (2 / Real.pi) * ((2 * k).factorial : ℝ) * coeffC a k / (1 - a) ^ (2 * k + 1)) := by
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hPsi : 0 < saddlePsi a := saddlePsi_pos ha0 ha1
  have hsaddle0 := hasAllOrdersPoincareExpansion_havelockH_saddle_lt_one ha0 ha1 0
  rw [Asymptotics.hasPoincareExpansion_iff] at hsaddle0
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero, zero_add, Nat.cast_one] at hsaddle0
  have hexp_decay :
      (fun x : ℝ ↦ Real.exp (-x * saddlePsi a)) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((2 * N : ℕ) : ℝ))) := by
    refine (isBigO_exp_neg_mul_rpow_neg hPsi ((2 * N : ℕ) : ℝ)).congr'
      (Eventually.of_forall fun x ↦ by dsimp only; congr 1; ring) EventuallyEq.rfl
  have hpiece1 :
      (fun x : ℝ ↦
        havelockH (a * x) x -
          (2 / Real.pi) *
            ∫ η in (0 : ℝ)..(saddleImU0 a), Real.exp (x * (a * η - Real.tanh η))) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) := by
    have hmul := hexp_decay.mul hsaddle0
    refine hmul.congr' (Eventually.of_forall fun x ↦ ?_)
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    · dsimp only
      rw [← mul_assoc, ← Real.exp_add, show -x * saddlePsi a + x * saddlePsi a = 0 by ring,
        Real.exp_zero, one_mul]
    · dsimp only; rw [← Real.rpow_add hx]; congr 1; push_cast; ring
  have him_raw := integral_exp_tanh_sub_isBigO (a := a) (s := 1) (y₀ := saddleImU0 a)
    (by simpa using h1a) (saddleImU0_pos ha0 ha1)
    (by simpa using monotoneOn_tanh_sub_mul ha0 ha1) N
  have hpiece2 :
      (fun x : ℝ ↦
        (2 / Real.pi) *
            (∫ η in (0 : ℝ)..(saddleImU0 a), Real.exp (x * (a * η - Real.tanh η))) -
          ∑ k ∈ Finset.range N,
            (x ^ (-((2 * k + 1 : ℕ) : ℝ))) •
              ((2 / Real.pi) * ((2 * k).factorial : ℝ) * coeffC a k /
                (1 - a) ^ (2 * k + 1))) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((2 * N + 1 : ℕ) : ℝ))) := by
    refine (him_raw.const_mul_left (2 / Real.pi)).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · congr 1
      exact intervalIntegral.integral_congr fun η _ ↦ by congr 1; ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [smul_eq_mul, one_mul]
      rw [Real.rpow_neg hx.le, Real.rpow_natCast, mul_pow, ← div_div]
      ring
  refine (hpiece1.add hpiece2).congr' (Eventually.of_forall fun x ↦ by dsimp only; ring)
    EventuallyEq.rfl

/-! ### 3. Section 3.3: Theorem 6 ($a = 1$, ``, ``) and Case-1 Erratum -/

/-- **Theorem 6 ($a = 1$, Eq. 3.8, ``).** As $\nu \to +\infty$, $h_\nu(\nu)$ admits
the all-orders coalesced double-saddle Poincaré expansion along $\nu^{-(2k+1)/3}$ with
coefficients $k \mapsto \frac{2}{3\pi} \Im(B_k) \Gamma\left(\frac{2k+1}{3}\right)$. -/
theorem hasAllOrdersPoincareExpansion_havelockH_equal_order :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (ν : ℝ) ↦ ν ^ (-(((2 * k + 1 : ℕ) : ℝ) / 3)))
      (fun ν : ℝ ↦ havelockH ν ν)
      (fun k : ℕ ↦
        (2 / (3 * Real.pi)) * (coeffB k).im * Real.Gamma (((2 * k + 1 : ℕ) : ℝ) / 3)) := by
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff]
  have h := hasAllOrdersPoincareExpansion_integral_exp_batemanPsi_one N
  rw [Asymptotics.hasPoincareExpansion_iff] at h
  have him := (isBigO_im_of_isBigO h).const_mul_left (2 / Real.pi)
  refine him.congr' (Eventually.of_forall fun ν ↦ ?_) EventuallyEq.rfl
  dsimp only
  have h1 : havelockH ν ν = (2 / Real.pi) *
      (∫ u in (0 : ℝ)..(Real.pi / 2), Complex.exp ((ν : ℂ) * batemanPsi 1 (u : ℂ))).im := by
    simpa [one_mul] using havelockH_mul_eq_im_integral_exp_batemanPsi 1 ν
  rw [Complex.sub_im, mul_sub, ← h1, Complex.im_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, smul_eq_mul]
  ring

private theorem rpow_three_one_third_div :
    (3 : ℝ) ^ (1 / 3 : ℝ) / 3 = (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by
  calc (3 : ℝ) ^ (1 / 3 : ℝ) / 3
      = (3 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]
    _ = (3 : ℝ) ^ (1 / 3 + -(1 : ℝ)) := (Real.rpow_add (by norm_num : (0 : ℝ) < 3) _ _).symm
    _ = (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by norm_num

private theorem rpow_three_neg_one_third_eq :
    (3 : ℝ) ^ (-(1 / 3 : ℝ)) = (3 : ℝ) ^ (-(2 / 3 : ℝ)) * (3 : ℝ) ^ (1 / 3 : ℝ) := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- Explicit 8-term order-8 expansion of $h_\nu(\nu)$ (Theorem 6 Eq. 3.9, ``, with
the repaired coefficient $2/25$ for $k = 3$ and the three integer-power terms $k = 1, 4, 7$). -/
theorem havelockH_equal_order_eight_term_isBigO :
    (fun ν : ℝ ↦
      havelockH ν ν -
        (((3 : ℝ) ^ (-(2 / 3 : ℝ)) / Real.pi) *
            (Real.Gamma (1 / 3) * ν ^ (-(1 / 3 : ℝ)) +
              (9 * (3 : ℝ) ^ (1 / 3 : ℝ) / 35) * Real.Gamma (5 / 3) * ν ^ (-(5 / 3 : ℝ)) +
              (2 / 25) * Real.Gamma (7 / 3) * ν ^ (-(7 / 3 : ℝ)) -
              (3258 * (3 : ℝ) ^ (1 / 3 : ℝ) / 284375) *
                Real.Gamma (11 / 3) * ν ^ (-(11 / 3 : ℝ)) -
              (49711 / 11790625) * Real.Gamma (13 / 3) * ν ^ (-(13 / 3 : ℝ))) -
          (4 / (5 * Real.pi)) *
            (ν ^ (-(1 : ℝ)) -
              (216 * (Nat.factorial 2 : ℝ) / 13475) * ν ^ (-(3 : ℝ)) +
              (565056 * (Nat.factorial 4 : ℝ) / 372246875) * ν ^ (-(5 : ℝ))))) =O[atTop]
      (fun ν : ℝ ↦ ν ^ (-(17 / 3 : ℝ))) := by
  have h8 := hasAllOrdersPoincareExpansion_havelockH_equal_order 8
  rw [Asymptotics.hasPoincareExpansion_iff] at h8
  refine h8.congr' (Eventually.of_forall fun ν ↦ ?_) (Eventually.of_forall fun ν ↦ by
    dsimp only; norm_num)
  dsimp only
  congr 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, smul_eq_mul]
  rw [coeffB_zero, coeffB_one, coeffB_two, coeffB_three, coeffB_four, coeffB_five, coeffB_six,
    coeffB_seven]
  have him1 : (-(6 / 5 : ℂ) * Complex.I).im = -(6 / 5 : ℝ) := by norm_num
  have him2 : (-(27 / 35 : ℂ) * saddleMu⁻¹).im = (27 / 35 : ℝ) * (3 : ℝ) ^ (-(1 / 3 : ℝ)) / 2 := by
    rw [show (-(27 / 35 : ℂ)) = ((-(27 / 35 : ℝ) : ℝ) : ℂ) by norm_num, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, inv_saddleMu_im]
    ring
  have him3 : ((2 / 25 : ℂ) * saddleMu).im = (2 / 25 : ℝ) * ((3 : ℝ) ^ (1 / 3 : ℝ) / 2) := by
    rw [show (2 / 25 : ℂ) = (((2 / 25 : ℝ) : ℝ) : ℂ) by norm_num, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, saddleMu_im]
  have him4 : ((1296 / 67375 : ℂ) * Complex.I).im = (1296 / 67375 : ℝ) := by norm_num
  have him5 : ((9774 / 284375 : ℂ) * saddleMu⁻¹).im =
      -(9774 / 284375 : ℝ) * ((3 : ℝ) ^ (-(1 / 3 : ℝ)) / 2) := by
    rw [show (9774 / 284375 : ℂ) = (((9774 / 284375 : ℝ) : ℝ) : ℂ) by norm_num, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, inv_saddleMu_im]
    ring
  have him6 : (-(49711 / 11790625 : ℂ) * saddleMu).im =
      -(49711 / 11790625 : ℝ) * ((3 : ℝ) ^ (1 / 3 : ℝ) / 2) := by
    rw [show (-(49711 / 11790625 : ℂ)) = ((-(49711 / 11790625 : ℝ) : ℝ) : ℂ) by norm_num,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, saddleMu_im]
  have him7 : (-(3390336 / 1861234375 : ℂ) * Complex.I).im = -(3390336 / 1861234375 : ℝ) := by
    norm_num
  have hg1 : Real.Gamma (((2 * 1 + 1 : ℕ) : ℝ) / 3) = 1 := by
    norm_num [Real.Gamma_one]
  have hg4 : Real.Gamma (((2 * 4 + 1 : ℕ) : ℝ) / 3) = (Nat.factorial 2 : ℝ) := by
    rw [show (((2 * 4 + 1 : ℕ) : ℝ) / 3) = ((2 : ℕ) + 1 : ℝ) by norm_num,
      Real.Gamma_nat_eq_factorial]
  have hg7 : Real.Gamma (((2 * 7 + 1 : ℕ) : ℝ) / 3) = (Nat.factorial 4 : ℝ) := by
    rw [show (((2 * 7 + 1 : ℕ) : ℝ) / 3) = ((4 : ℕ) + 1 : ℝ) by norm_num,
      Real.Gamma_nat_eq_factorial]
  rw [saddleMu_im, him1, him2, him3, him4, him5, him6, him7, hg1, hg4, hg7]
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  have h3a := rpow_three_one_third_div
  have h3b := rpow_three_neg_one_third_eq
  have h3c : (3 : ℝ) ^ (1 / 3 : ℝ) = 3 * (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by linarith only [h3a]
  rw [h3b, h3c]
  ring

/-- **Case-1 Erratum Disproof (Section 3.3, Eq. 3.9, ``).** Replacing the true
coefficient `2 / 25` at $k = 3$ by the misprinted `2 / 35` in Eq. (3.9) (line 409) fails to
satisfy `=O[atTop] (fun ν ↦ ν ^ (-(17 / 3 : ℝ)))` (see `README.md#formalization-notes`). -/
theorem not_havelockH_equal_order_printed_two_div_35_isBigO :
    ¬ ((fun ν : ℝ ↦
      havelockH ν ν -
        (((3 : ℝ) ^ (-(2 / 3 : ℝ)) / Real.pi) *
            (Real.Gamma (1 / 3) * ν ^ (-(1 / 3 : ℝ)) +
              (9 * (3 : ℝ) ^ (1 / 3 : ℝ) / 35) * Real.Gamma (5 / 3) * ν ^ (-(5 / 3 : ℝ)) +
              (2 / 35) * Real.Gamma (7 / 3) * ν ^ (-(7 / 3 : ℝ)) -
              (3258 * (3 : ℝ) ^ (1 / 3 : ℝ) / 284375) *
                Real.Gamma (11 / 3) * ν ^ (-(11 / 3 : ℝ)) -
              (49711 / 11790625) * Real.Gamma (13 / 3) * ν ^ (-(13 / 3 : ℝ))) -
          (4 / (5 * Real.pi)) *
            (ν ^ (-(1 : ℝ)) -
              (216 * (Nat.factorial 2 : ℝ) / 13475) * ν ^ (-(3 : ℝ)) +
              (565056 * (Nat.factorial 4 : ℝ) / 372246875) * ν ^ (-(5 : ℝ))))) =O[atTop]
      (fun ν : ℝ ↦ ν ^ (-(17 / 3 : ℝ)))) := by
  intro hprinted
  have hsub := hprinted.sub havelockH_equal_order_eight_term_isBigO
  let c : ℝ := ((3 : ℝ) ^ (-(2 / 3 : ℝ)) / Real.pi) * ((2 / 25 - 2 / 35) * Real.Gamma (7 / 3))
  have hc_ne : c ≠ 0 := by
    have hpos : 0 < c := by
      dsimp [c]
      have hdiff : (0 : ℝ) < 2 / 25 - 2 / 35 := by norm_num
      have hgam : 0 < Real.Gamma (7 / 3) := Real.Gamma_pos_of_pos (by norm_num)
      have h3 : 0 < (3 : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    exact hpos.ne'
  have hO_pow :
      (fun ν : ℝ ↦ c * ν ^ (-(7 / 3 : ℝ))) =O[atTop] (fun ν : ℝ ↦ ν ^ (-(17 / 3 : ℝ))) := by
    refine hsub.congr' (Eventually.of_forall fun ν ↦ ?_) EventuallyEq.rfl
    dsimp only [c]
    ring
  exact not_const_mul_rpow_isBigO_rpow hc_ne (by norm_num : -(17 / 3 : ℝ) < -(7 / 3 : ℝ)) hO_pow

/-! ### 4. Appendix A & Section 1 Eq. (1.6): Fixed-Order Expansions of $h_\nu(\pm x)$ -/

private def fixedOrderIntegrand (ν x : ℝ) (u : ℂ) : ℂ :=
  Complex.exp ((x : ℂ) * batemanPsi 0 u - Complex.I * (ν : ℂ) * u)

private theorem differentiableOn_fixedOrderIntegrand (ν x : ℝ) :
    DifferentiableOn ℂ (fixedOrderIntegrand ν x) stripS := by
  refine Complex.differentiable_exp.comp_differentiableOn ?_
  exact ((differentiableOn_batemanPsi_stripS 0).const_mul (x : ℂ)).sub
    (differentiableOn_id.const_mul (Complex.I * (ν : ℂ)))

private theorem intervalIntegrable_fixedOrderIntegrand (ν x : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ fixedOrderIntegrand ν x (u : ℂ)) volume 0 (Real.pi / 2) := by
  have hnorm : ∀ u : ℝ, ‖fixedOrderIntegrand ν x (u : ℂ)‖ = 1 := fun u ↦ by
    have hexp : (x : ℂ) * batemanPsi 0 (u : ℂ) - Complex.I * (ν : ℂ) * (u : ℂ) =
        ((x * Real.tan u - ν * u : ℝ) : ℂ) * Complex.I := by
      rw [batemanPsi_def, ← Complex.ofReal_tan]
      push_cast
      ring
    dsimp [fixedOrderIntegrand]
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (half_pos Real.pi_pos).le]
  have hcont : ContinuousOn (fun u : ℝ ↦ fixedOrderIntegrand ν x (u : ℂ))
      (Ioo 0 (Real.pi / 2)) := by
    refine (differentiableOn_fixedOrderIntegrand ν x).continuousOn.comp
      Complex.continuous_ofReal.continuousOn fun u hu ↦ ?_
    exact ofReal_mem_stripS ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
  refine MeasureTheory.IntegrableOn.of_bound (measure_Ioo_lt_top)
    (hcont.aestronglyMeasurable measurableSet_Ioo) 1 ?_
  filter_upwards with u
  rw [hnorm u]

private theorem havelockH_eq_im_integral_fixedOrderIntegrand (ν x : ℝ) :
    havelockH ν x =
      (2 / Real.pi) *
        (∫ u in (0 : ℝ)..(Real.pi / 2), fixedOrderIntegrand ν x (u : ℂ)).im := by
  rw [havelockH_def]
  congr 1
  have him :
      (∫ u in (0 : ℝ)..(Real.pi / 2), fixedOrderIntegrand ν x (u : ℂ)).im =
        ∫ u in (0 : ℝ)..(Real.pi / 2), (fixedOrderIntegrand ν x (u : ℂ)).im :=
    (ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM
      (intervalIntegrable_fixedOrderIntegrand ν x)).symm
  rw [him]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hexp : (x : ℂ) * batemanPsi 0 (u : ℂ) - Complex.I * (ν : ℂ) * (u : ℂ) =
      ((x * Real.tan u - ν * u : ℝ) : ℂ) * Complex.I := by
    rw [batemanPsi_def, ← Complex.ofReal_tan]
    push_cast
    ring
  dsimp [fixedOrderIntegrand]
  rw [hexp, Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im,
    Complex.mul_im, Complex.sin_ofReal_re, Complex.I_im, mul_one,
    Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]

private theorem fixedOrder_valley_isBigO (ν : ℝ) :
    (fun x : ℝ ↦
      (∫ u in (0 : ℝ)..(Real.pi / 2), fixedOrderIntegrand ν x (u : ℂ)) -
        Complex.radialPrimitive (fixedOrderIntegrand ν x) 0
          ((Real.artanh (1 / 2) : ℂ) * Complex.I)) =O[atTop]
      (fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x)) := by
  rw [Asymptotics.isBigO_iff]
  let y₀ : ℝ := Real.artanh (1 / 2)
  have hy₀ : 0 < y₀ := Real.artanh_pos ⟨by norm_num, by norm_num⟩
  have htanh_y₀ : Real.tanh y₀ = 1 / 2 := Real.tanh_artanh ⟨by norm_num, by norm_num⟩
  let Eν : ℝ := Real.exp (|ν| * y₀)
  have hEν_pos : 0 < Eν := Real.exp_pos _
  let ε₀ : ℝ := min (min (Real.pi / 4) (y₀ ^ 3 / 2)) (1 / 4)
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min (by positivity) (half_pos (pow_pos hy₀ 3))) (by norm_num)
  refine ⟨Eν * (Real.pi / 2 + y₀ + 1) + 1, (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  let ε : ℝ := min ε₀ (Real.exp (-(3 / 4 : ℝ) * x))
  have hε_pos : 0 < ε := lt_min hε₀_pos (Real.exp_pos _)
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
  have hε_le_exp : ε ≤ Real.exp (-(3 / 4 : ℝ) * x) := min_le_right _ _
  have hε_lt_pi : ε < Real.pi / 2 := by
    have h1 : ε₀ ≤ Real.pi / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [hε_le_ε₀, h1, Real.pi_pos]
  let b : ℝ := Real.pi / 2 - ε
  have hb_pos : 0 < b := sub_pos.mpr hε_lt_pi
  have hb_lt_pi : b < Real.pi / 2 := sub_lt_self _ hε_pos
  have hb_mem : b ∈ Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos, hb_pos], hb_lt_pi⟩
  let η₁ : ℝ := ε ^ (1 / 3 : ℝ)
  have hη₁_pos : 0 < η₁ := Real.rpow_pos_of_pos hε_pos _
  have hη₁_cubed : η₁ ^ 3 = ε := by
    dsimp [η₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le,
      show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hη₁_le_y₀ : η₁ ≤ y₀ := by
    have h1 : η₁ ^ 3 ≤ y₀ ^ 3 := by
      rw [hη₁_cubed]
      have h2 : ε₀ ≤ y₀ ^ 3 / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith [hε_le_ε₀, h2, pow_pos hy₀ 3]
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hy₀.le h1
  have hε1 : ε ≤ 1 := hε_le_exp.trans (Real.exp_le_one_iff.mpr (by linarith))
  have hη₁_le_one : η₁ ≤ 1 := Real.rpow_le_one hε_pos.le hε1 (by positivity)
  have hη₁_exp : η₁ ≤ Real.exp (-(1 / 4 : ℝ) * x) := by
    calc η₁ ≤ (Real.exp (-(3 / 4 : ℝ) * x)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hε_pos.le hε_le_exp (by positivity)
      _ = Real.exp (-(1 / 4 : ℝ) * x) := by
          rw [← Real.exp_mul]
          congr 1; ring
  have hε_le_exp_B : ε ≤ Real.exp (-(1 / 4 : ℝ) * x) := by
    have hε_le : ε ≤ η₁ := by
      calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
        _ ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by norm_num)
    exact hε_le.trans hη₁_exp
  let F : ℂ → ℂ := fixedOrderIntegrand ν x
  have hF_diff : DifferentiableOn ℂ F stripS := differentiableOn_fixedOrderIntegrand ν x
  let G : ℂ → ℂ := Complex.radialPrimitive F 0
  have hnorm_F : ∀ ξ η : ℝ, 0 ≤ η → η ≤ y₀ →
      ‖F ((ξ : ℂ) + (η : ℂ) * Complex.I)‖ ≤
        Eν * Real.exp (x * (batemanPsi 0 ((ξ : ℂ) + (η : ℂ) * Complex.I)).re) := by
    intro ξ η hη0 hη1
    dsimp [F, fixedOrderIntegrand, Eν]
    rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
    have hre : ((x : ℂ) * batemanPsi 0 ((ξ : ℂ) + (η : ℂ) * Complex.I) -
        Complex.I * (ν : ℂ) * ((ξ : ℂ) + (η : ℂ) * Complex.I)).re =
        x * (batemanPsi 0 ((ξ : ℂ) + (η : ℂ) * Complex.I)).re + ν * η := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero,
        one_mul, mul_one, sub_zero, add_zero, zero_add]
      ring
    rw [hre]
    have hνη : ν * η ≤ |ν| * y₀ :=
      (mul_le_mul_of_nonneg_right (le_abs_self ν) hη0).trans
        (mul_le_mul_of_nonneg_left hη1 (abs_nonneg ν))
    linarith
  have hint_0_pi := intervalIntegrable_fixedOrderIntegrand ν x
  have hint_0_b : IntervalIntegrable (fun u : ℝ ↦ F (u : ℂ)) volume 0 b :=
    hint_0_pi.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le (half_pos Real.pi_pos).le]; exact ⟨hb_pos.le, hb_lt_pi.le⟩))
  have hint_b_pi : IntervalIntegrable (fun u : ℝ ↦ F (u : ℂ)) volume b (Real.pi / 2) :=
    hint_0_pi.mono_set (Set.uIcc_subset_uIcc_right (by
      rw [Set.uIcc_of_le (half_pos Real.pi_pos).le]; exact ⟨hb_pos.le, hb_lt_pi.le⟩))
  have hsplit_int :
      (∫ u in (0 : ℝ)..(Real.pi / 2), F (u : ℂ)) =
        G (b : ℂ) + ∫ u in b..(Real.pi / 2), F (u : ℂ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_b hint_b_pi,
      integral_ofReal_eq_radialPrimitive_sub hF_diff
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hb_mem,
      Complex.ofReal_zero, Complex.radialPrimitive_self, sub_zero]
  let z₁ : ℂ := (y₀ : ℂ) * Complex.I
  let z₂ : ℂ := (b : ℂ) + (y₀ : ℂ) * Complex.I
  let z₃ : ℂ := (b : ℂ) + (η₁ : ℂ) * Complex.I
  have hz₁_mem : z₁ ∈ stripS := mul_I_mem_stripS y₀
  have hz₂_mem : z₂ ∈ stripS := add_mul_I_mem_stripS hb_mem y₀
  have hz₃_mem : z₃ ∈ stripS := add_mul_I_mem_stripS hb_mem η₁
  have hb_strip : (b : ℂ) ∈ stripS := ofReal_mem_stripS hb_mem
  have htail_real : ‖∫ u in b..(Real.pi / 2), F (u : ℂ)‖ ≤ Real.exp (-(1 / 4 : ℝ) * x) := by
    have hle : ‖∫ u in b..(Real.pi / 2), F (u : ℂ)‖ ≤ (1 : ℝ) * |Real.pi / 2 - b| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
        have hexp : (x : ℂ) * batemanPsi 0 (u : ℂ) - Complex.I * (ν : ℂ) * (u : ℂ) =
            ((x * Real.tan u - ν * u : ℝ) : ℂ) * Complex.I := by
          rw [batemanPsi_def, ← Complex.ofReal_tan]; push_cast; ring
        dsimp [F, fixedOrderIntegrand]; rw [hexp, Complex.norm_exp_ofReal_mul_I]
    have hdiff : Real.pi / 2 - b = ε := by dsimp [b]; ring
    rw [hdiff, one_mul, abs_of_pos hε_pos] at hle
    exact hle.trans hε_le_exp_B
  have hhop1 : ‖G z₂ - G z₁‖ ≤ Eν * Real.exp (-(1 / 4 : ℝ) * x) * (Real.pi / 2) := by
    have hseg : ‖G z₂ - G z₁‖ ≤ Eν * Real.exp (-(1 / 4 : ℝ) * x) * ‖z₂ - z₁‖ := by
      refine norm_radialPrimitive_sub_le hF_diff hz₁_mem hz₂_mem fun t ht ↦ ?_
      have hpt : z₁ + (t : ℂ) * (z₂ - z₁) = ((t * b : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I := by
        dsimp [z₁, z₂]; push_cast; ring
      rw [hpt]
      refine (hnorm_F (t * b) y₀ hy₀.le le_rfl).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hEν_pos.le
      have hre_le := batemanPsi_re_le_of_le_of_pos 0 le_rfl (mul_nonneg ht.1 hb_pos.le)
        (by nlinarith [ht.2, hb_lt_pi, hb_pos]) hy₀
      have hz1_re : (batemanPsi 0 (((0 : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by
        rw [Complex.ofReal_zero, zero_add, batemanPsi_mul_I, zero_mul, zero_sub, htanh_y₀]; simp
      nlinarith [hx_pos, hre_le, hz1_re]
    have hdist : ‖z₂ - z₁‖ ≤ Real.pi / 2 := by
      rw [show z₂ - z₁ = (b : ℂ) by dsimp [z₁, z₂]; ring, Complex.norm_real,
        Real.norm_of_nonneg hb_pos.le]
      exact hb_lt_pi.le
    exact hseg.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hhop2 : ‖G z₃ - G z₂‖ ≤ Eν * Real.exp (-(1 / 4 : ℝ) * x) * y₀ := by
    have hseg : ‖G z₃ - G z₂‖ ≤ Eν * Real.exp (-(1 / 4 : ℝ) * x) * ‖z₃ - z₂‖ := by
      refine norm_radialPrimitive_sub_le hF_diff hz₂_mem hz₃_mem fun t ht ↦ ?_
      let η : ℝ := (1 - t) * y₀ + t * η₁
      have hη_ge : η₁ ≤ η := by
        have := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hη₁_le_y₀); dsimp [η]; linarith
      have hη_le : η ≤ y₀ := by
        have := mul_nonneg ht.1 (sub_nonneg.mpr hη₁_le_y₀); dsimp [η]; linarith
      have hη_pos : 0 < η := hη₁_pos.trans_le hη_ge
      have hpt : z₂ + (t : ℂ) * (z₃ - z₂) = (b : ℂ) + (η : ℂ) * Complex.I := by
        dsimp [z₂, z₃, η]; push_cast; ring
      rw [hpt]
      refine (hnorm_F b η hη_pos.le hη_le).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hEν_pos.le
      have hsinh_pos : 0 < Real.sinh η := Real.sinh_pos_iff.mpr hη_pos
      have hcosh_pos : 0 < Real.cosh η := Real.cosh_pos η
      have hden_pos : 0 < Real.cos b ^ 2 + Real.sinh η ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hsinh_pos)
      rw [batemanPsi_re hden_pos.ne', zero_mul, zero_sub]
      have hcos_b : Real.cos b = Real.sin ε := by dsimp [b]; exact Real.cos_pi_div_two_sub ε
      have hsin_le : Real.sin ε ^ 2 ≤ 4 * ε * Real.sinh η ^ 2 := by
        have hsin_ε : Real.sin ε ≤ ε := Real.sin_le hε_pos.le
        have hsin_nn : 0 ≤ Real.sin ε :=
          Real.sin_nonneg_of_nonneg_of_le_pi hε_pos.le (by linarith [hε_lt_pi, Real.pi_pos])
        have hsinh_ge : η / 2 ≤ Real.sinh η := by
          have h1 := Real.add_one_le_exp η
          have h2 : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith [Real.sinh_eq η]
        have hsq : η₁ ^ 2 ≤ 4 * Real.sinh η ^ 2 := by
          calc η₁ ^ 2 ≤ (2 * Real.sinh η) ^ 2 := pow_le_pow_left₀ hη₁_pos.le (by linarith) 2
            _ = 4 * Real.sinh η ^ 2 := by ring
        calc Real.sin ε ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hsin_nn hsin_ε 2
          _ = ε * (η₁ * η₁ ^ 2) := by rw [← hη₁_cubed]; ring
          _ ≤ ε * (1 * (4 * Real.sinh η ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hη₁_le_one hsq (sq_nonneg _) zero_le_one) hε_pos.le
          _ = 4 * ε * Real.sinh η ^ 2 := by ring
      have hden_le : Real.cos b ^ 2 + Real.sinh η ^ 2 ≤ 2 * Real.sinh η ^ 2 := by
        rw [hcos_b]
        have hε_quarter : ε ≤ 1 / 4 := hε_le_ε₀.trans (min_le_right _ _)
        nlinarith [sq_nonneg (Real.sinh η)]
      have hcoth_ge : (2 : ℝ) ≤ (Real.tanh η)⁻¹ := by
        rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num, ← htanh_y₀]
        have hsinh_y₀ : 0 < Real.sinh y₀ := Real.sinh_pos_iff.mpr hy₀
        rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, inv_div, inv_div,
          div_le_div_iff₀ hsinh_y₀ hsinh_pos]
        have hsub_id : ∀ u v : ℝ,
            Real.sinh u * Real.cosh v - Real.cosh u * Real.sinh v = Real.sinh (u - v) :=
          fun u v ↦ by
            rw [Real.sinh_eq, Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, Real.sinh_eq,
              sub_eq_add_neg u v, Real.exp_add, neg_add, neg_neg, Real.exp_add]; ring
        have hsub := hsub_id y₀ η
        have hnn : 0 ≤ Real.sinh (y₀ - η) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hη_le)
        linarith
      have hquo_ge : (1 : ℝ) ≤ Real.sinh η * Real.cosh η / (Real.cos b ^ 2 + Real.sinh η ^ 2) := by
        calc (1 : ℝ) = (1 / 2 : ℝ) * 2 := by norm_num
          _ ≤ (1 / 2 : ℝ) * (Real.tanh η)⁻¹ := mul_le_mul_of_nonneg_left hcoth_ge (by norm_num)
          _ = Real.sinh η * Real.cosh η / (2 * Real.sinh η ^ 2) := by
              rw [Real.tanh_eq_sinh_div_cosh, inv_div]
              field_simp [hsinh_pos.ne']
          _ ≤ Real.sinh η * Real.cosh η / (Real.cos b ^ 2 + Real.sinh η ^ 2) :=
              div_le_div_of_nonneg_left (mul_pos hsinh_pos hcosh_pos).le hden_pos hden_le
      nlinarith [hx_pos, hquo_ge]
    have hdist : ‖z₃ - z₂‖ ≤ y₀ := by
      have hsub : z₃ - z₂ = ((η₁ - y₀ : ℝ) : ℂ) * Complex.I := by dsimp [z₂, z₃]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hη₁_le_y₀)]
      linarith
    exact hseg.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hhop3 : ‖G (b : ℂ) - G z₃‖ ≤ Eν * Real.exp (-(1 / 4 : ℝ) * x) := by
    have hseg : ‖G (b : ℂ) - G z₃‖ ≤ Eν * ‖(b : ℂ) - z₃‖ := by
      refine norm_radialPrimitive_sub_le hF_diff hz₃_mem hb_strip fun t ht ↦ ?_
      let η : ℝ := (1 - t) * η₁
      have hη_nn : 0 ≤ η := mul_nonneg (sub_nonneg.mpr ht.2) hη₁_pos.le
      have hη_le : η ≤ y₀ := by
        calc η ≤ 1 * η₁ := mul_le_mul_of_nonneg_right (by linarith [ht.1]) hη₁_pos.le
          _ = η₁ := one_mul _
          _ ≤ y₀ := hη₁_le_y₀
      have hpt : z₃ + (t : ℂ) * ((b : ℂ) - z₃) = (b : ℂ) + (η : ℂ) * Complex.I := by
        dsimp [z₃, η]; push_cast; ring
      rw [hpt]
      refine (hnorm_F b η hη_nn hη_le).trans ?_
      have hb_mem' : b ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hb_mem.1], hb_mem.2⟩
      have hden_pos : 0 < Real.cos b ^ 2 + Real.sinh η ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.cos_pos_of_mem_Ioo hb_mem')) (sq_nonneg _)
      have hre_np : (batemanPsi 0 ((b : ℂ) + (η : ℂ) * Complex.I)).re ≤ 0 := by
        rw [batemanPsi_re hden_pos.ne', zero_mul, zero_sub]
        have hsinh_nn : 0 ≤ Real.sinh η := Real.sinh_nonneg_iff.mpr hη_nn
        have hq : 0 ≤ Real.sinh η * Real.cosh η / (Real.cos b ^ 2 + Real.sinh η ^ 2) :=
          div_nonneg (mul_nonneg hsinh_nn (Real.cosh_pos η).le) hden_pos.le
        linarith
      have hexp_le : Real.exp (x * (batemanPsi 0 ((b : ℂ) + (η : ℂ) * Complex.I)).re) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hx_pos.le hre_np)
      simpa using mul_le_mul_of_nonneg_left hexp_le hEν_pos.le
    have hdist : ‖(b : ℂ) - z₃‖ = η₁ := by
      have hsub : (b : ℂ) - z₃ = -((η₁ : ℂ) * Complex.I) := by dsimp [z₃]; ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hη₁_pos.le]
    rw [hdist] at hseg
    exact hseg.trans (mul_le_mul_of_nonneg_left hη₁_exp hEν_pos.le)
  rw [hsplit_int, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hdecomp :
      G (b : ℂ) + (∫ u in b..(Real.pi / 2), F (u : ℂ)) - G z₁ =
        (G z₂ - G z₁) + (G z₃ - G z₂) + (G (b : ℂ) - G z₃) +
          ∫ u in b..(Real.pi / 2), F (u : ℂ) := by ring
  rw [hdecomp]
  have h1 := norm_add_le ((G z₂ - G z₁) + (G z₃ - G z₂) + (G (b : ℂ) - G z₃))
    (∫ u in b..(Real.pi / 2), F (u : ℂ))
  have h2 := norm_add_le ((G z₂ - G z₁) + (G z₃ - G z₂)) (G (b : ℂ) - G z₃)
  have h3 := norm_add_le (G z₂ - G z₁) (G z₃ - G z₂)
  linarith

private theorem radialPrimitive_fixedOrder_mul_I_im (ν x y : ℝ) :
    (Complex.radialPrimitive (fixedOrderIntegrand ν x) 0 ((y : ℂ) * Complex.I)).im =
      ∫ η in (0 : ℝ)..y, Real.exp (-(x * Real.tanh η) + ν * η) := by
  have h1 := integral_mul_I_eq_radialPrimitive_sub
    (differentiableOn_fixedOrderIntegrand ν x) (0 : ℝ) y
  rw [Complex.ofReal_zero, zero_mul, Complex.radialPrimitive_self, sub_zero] at h1
  rw [← h1]
  have hcongr :
      (∫ η in (0 : ℝ)..y, fixedOrderIntegrand ν x ((η : ℂ) * Complex.I)) =
        ∫ η in (0 : ℝ)..y, ((Real.exp (-(x * Real.tanh η) + ν * η) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun η _ ↦ ?_
    dsimp [fixedOrderIntegrand]
    rw [batemanPsi_mul_I, zero_mul, zero_sub]
    have harg : (x : ℂ) * ((-Real.tanh η : ℝ) : ℂ) - Complex.I * (ν : ℂ) * ((η : ℂ) * Complex.I) =
        ((-(x * Real.tanh η) + ν * η : ℝ) : ℂ) := by
      push_cast
      linear_combination -(ν : ℂ) * (η : ℂ) * Complex.I_sq
    rw [harg, Complex.ofReal_exp]
  rw [hcongr, intervalIntegral.integral_ofReal]
  simp

private def fixedOrderGen (ν w : ℝ) : ℝ :=
  Real.exp (ν * Real.artanh w) / (1 - w ^ 2)

private def fixedOrderPoly (ν : ℝ) (N : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (coeffHavelockFixed ν k / (k.factorial : ℝ)) * w ^ k

private def fixedOrderPolyDeriv (ν : ℝ) (N : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (coeffHavelockFixed ν (k + 1) / (k.factorial : ℝ)) * w ^ k

private theorem hasDerivAt_fixedOrderGen (ν : ℝ) {w : ℝ} (hw : w ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fixedOrderGen ν) (((ν + 2 * w) / (1 - w ^ 2)) * fixedOrderGen ν w) w := by
  have hne : 1 - w ^ 2 ≠ 0 := by nlinarith [hw.1, hw.2]
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (ν * Real.artanh t))
      (Real.exp (ν * Real.artanh w) * (ν * (1 - w ^ 2)⁻¹)) w := by
    have ha := ((hasDerivAt_id w).artanh hw).const_mul ν
    simpa [id, mul_assoc] using ha.exp
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * w)) w := by
    simpa using (hasDerivAt_pow 2 w).const_sub 1
  refine (h1.div h2 hne).congr_deriv ?_
  dsimp [fixedOrderGen]
  field_simp [hne]
  ring

private theorem hasDerivAt_fixedOrderPoly (ν : ℝ) (N : ℕ) (w : ℝ) :
    HasDerivAt (fixedOrderPoly ν N) (fixedOrderPolyDeriv ν N w) w := by
  induction N with
  | zero =>
    have hfun : fixedOrderPoly ν 0 = fun _ ↦ 1 := by
      ext t; simp [fixedOrderPoly]
    rw [hfun]
    simpa [fixedOrderPolyDeriv] using hasDerivAt_const w (1 : ℝ)
  | succ N ih =>
    have hfun : fixedOrderPoly ν (N + 1) = fun t ↦
        fixedOrderPoly ν N t +
          (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)) * t ^ (N + 1) := by
      ext t; dsimp [fixedOrderPoly]; rw [Finset.sum_range_succ]
    rw [hfun]
    have hterm : HasDerivAt
        (fun t : ℝ ↦ (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)) * t ^ (N + 1))
        ((coeffHavelockFixed ν (N + 1) / (N.factorial : ℝ)) * w ^ N) w := by
      refine ((hasDerivAt_pow (N + 1) w).const_mul _).congr_deriv ?_
      have hfac : ((N + 1).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ N
      have hne1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      have hne2 : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      rw [hfac, Nat.add_sub_cancel]
      field_simp [hne1, hne2]
    have hderiv_eq : fixedOrderPolyDeriv ν (N + 1) w =
        fixedOrderPolyDeriv ν N w +
          (coeffHavelockFixed ν (N + 1) / (N.factorial : ℝ)) * w ^ N := by
      dsimp [fixedOrderPolyDeriv]; rw [Finset.sum_range_succ]
    rw [hderiv_eq]
    exact ih.add hterm

private theorem fixedOrderPoly_ode_residual (ν : ℝ) (N : ℕ) (w : ℝ) :
    (1 - w ^ 2) * fixedOrderPolyDeriv ν (N + 1) w - (ν + 2 * w) * fixedOrderPoly ν (N + 1) w =
      -(ν * (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)) +
          ((N + 2 : ℕ) : ℝ) * (coeffHavelockFixed ν N / (N.factorial : ℝ))) * w ^ (N + 1) -
        ((N + 3 : ℕ) : ℝ) * (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)) *
          w ^ (N + 2) := by
  induction N with
  | zero =>
    simp only [fixedOrderPoly, fixedOrderPolyDeriv, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, coeffHavelockFixed_zero, coeffHavelockFixed_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, pow_zero, pow_one]
    push_cast
    ring
  | succ N ih =>
    have hP : fixedOrderPoly ν (N + 2) w =
        fixedOrderPoly ν (N + 1) w +
          (coeffHavelockFixed ν (N + 2) / ((N + 2).factorial : ℝ)) * w ^ (N + 2) := by
      dsimp [fixedOrderPoly]
      rw [Finset.sum_range_succ]
    have hP' : fixedOrderPolyDeriv ν (N + 2) w =
        fixedOrderPolyDeriv ν (N + 1) w +
          (coeffHavelockFixed ν (N + 2) / ((N + 1).factorial : ℝ)) * w ^ (N + 1) := by
      dsimp [fixedOrderPolyDeriv]
      rw [Finset.sum_range_succ]
    have hrec :
        coeffHavelockFixed ν (N + 2) / ((N + 1).factorial : ℝ) =
          ν * (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)) +
            ((N + 2 : ℕ) : ℝ) * (coeffHavelockFixed ν N / (N.factorial : ℝ)) := by
      rw [coeffHavelockFixed_add_two]
      have hfac : ((N + 1).factorial : ℝ) = ((N + 1 : ℕ) : ℝ) * (N.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ N
      have hne1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      have hne2 : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      rw [hfac]
      push_cast
      field_simp [hne1, hne2]
    have hfac2 :
        coeffHavelockFixed ν (N + 2) / ((N + 1).factorial : ℝ) =
          ((N + 2 : ℕ) : ℝ) * (coeffHavelockFixed ν (N + 2) / ((N + 2).factorial : ℝ)) := by
      have hfac : ((N + 2).factorial : ℝ) = ((N + 2 : ℕ) : ℝ) * ((N + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ (N + 1)
      have hne : ((N + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (N + 1))
      rw [hfac]
      field_simp [hne]
    rw [hP, hP']
    have hstep :
        (1 - w ^ 2) * (fixedOrderPolyDeriv ν (N + 1) w +
            (coeffHavelockFixed ν (N + 2) / ((N + 1).factorial : ℝ)) * w ^ (N + 1)) -
          (ν + 2 * w) * (fixedOrderPoly ν (N + 1) w +
            (coeffHavelockFixed ν (N + 2) / ((N + 2).factorial : ℝ)) * w ^ (N + 2)) =
          ((1 - w ^ 2) * fixedOrderPolyDeriv ν (N + 1) w -
            (ν + 2 * w) * fixedOrderPoly ν (N + 1) w) +
          (1 - w ^ 2) * (coeffHavelockFixed ν (N + 2) / ((N + 1).factorial : ℝ)) * w ^ (N + 1) -
          (ν + 2 * w) * (coeffHavelockFixed ν (N + 2) / ((N + 2).factorial : ℝ)) * w ^ (N + 2) := by
      ring
    rw [hstep, ih]
    set aN := coeffHavelockFixed ν N / (N.factorial : ℝ)
    set aN1 := coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)
    set aN2 := coeffHavelockFixed ν (N + 2) / ((N + 2).factorial : ℝ)
    set bN2 := coeffHavelockFixed ν (N + 2) / ((N + 1).factorial : ℝ)
    have hp1 : w ^ (N + 2) = w ^ (N + 1) * w := pow_succ w (N + 1)
    have hp2 : w ^ (N + 3) = w ^ (N + 1) * w ^ 2 := by rw [pow_succ, hp1]; ring
    rw [hp2, hp1]
    push_cast at hrec hfac2 ⊢
    linear_combination (w ^ (N + 1)) * hrec - (w ^ (N + 1) * w ^ 2) * hfac2

private theorem fixedOrder_integral_sub_poly_isBigO (ν : ℝ) (N : ℕ) :
    (fun x : ℝ ↦
      (∫ w in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-(x * w)) * fixedOrderGen ν w) -
        ∑ k ∈ Finset.range N, (x ^ (-((k + 1 : ℕ) : ℝ))) * coeffHavelockFixed ν k) =O[atTop]
      (fun x : ℝ ↦ x ^ (-((N + 1 : ℕ) : ℝ))) := by
  let E : ℝ → ℝ := fun w ↦ fixedOrderGen ν w - fixedOrderPoly ν (N + 1) w
  let E' : ℝ → ℝ := fun w ↦
    ((ν + 2 * w) / (1 - w ^ 2)) * fixedOrderGen ν w - fixedOrderPolyDeriv ν (N + 1) w
  have hE0 : E 0 = 0 := by
    dsimp [E, fixedOrderGen, fixedOrderPoly]
    rw [Finset.sum_range_succ']
    simp
  have hE_deriv : ∀ w ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), HasDerivAt E (E' w) w := fun w hw ↦
    (hasDerivAt_fixedOrderGen ν ⟨by linarith [hw.1], by linarith [hw.2]⟩).sub
      (hasDerivAt_fixedOrderPoly ν (N + 1) w)
  let L : ℝ := (4 / 3 : ℝ) * (|ν| + 1)
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  let A₁ : ℝ :=
    |ν * (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)) +
      ((N + 2 : ℕ) : ℝ) * (coeffHavelockFixed ν N / (N.factorial : ℝ))|
  let A₂ : ℝ :=
    |((N + 3 : ℕ) : ℝ) * (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ))|
  let C : ℝ := (4 / 3 : ℝ) * (A₁ + A₂)
  have hC_nn : 0 ≤ C := by dsimp [C, A₁, A₂]; positivity
  have hE_bound : ∀ w ∈ Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
      ‖E' w‖ ≤ L * ‖E w‖ + C * |w| ^ (N + 1) := by
    intro w hw
    have hw_abs : |w| ≤ 1 / 2 := abs_le.mpr hw
    have hden_ge : (3 / 4 : ℝ) ≤ 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
    have hden_pos : 0 < 1 - w ^ 2 := by linarith
    have hinv_le : (1 - w ^ 2)⁻¹ ≤ 4 / 3 := by
      rw [inv_le_comm₀ hden_pos (by norm_num)]
      linarith
    have hE'_eq :
        E' w = ((ν + 2 * w) / (1 - w ^ 2)) * E w -
          ((1 - w ^ 2) * fixedOrderPolyDeriv ν (N + 1) w -
            (ν + 2 * w) * fixedOrderPoly ν (N + 1) w) / (1 - w ^ 2) := by
      dsimp [E, E']
      field_simp [hden_pos.ne']
      ring
    rw [hE'_eq, Real.norm_eq_abs, Real.norm_eq_abs, fixedOrderPoly_ode_residual]
    have h1 : |((ν + 2 * w) / (1 - w ^ 2)) * E w| ≤ L * |E w| := by
      rw [abs_mul, abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
      have hnum : |ν + 2 * w| ≤ |ν| + 1 := by
        calc |ν + 2 * w| ≤ |ν| + |2 * w| := abs_add_le ν (2 * w)
          _ = |ν| + 2 * |w| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ |ν| + 1 := by linarith
      have hcoeff : |ν + 2 * w| * (1 - w ^ 2)⁻¹ ≤ L := by
        dsimp [L]
        calc |ν + 2 * w| * (1 - w ^ 2)⁻¹ ≤ (|ν| + 1) * (4 / 3) :=
              mul_le_mul hnum hinv_le (inv_nonneg.mpr hden_pos.le) (by positivity)
          _ = (4 / 3) * (|ν| + 1) := by ring
      exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
    have h2 :
        |(-(ν * (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)) +
            ((N + 2 : ℕ) : ℝ) * (coeffHavelockFixed ν N / (N.factorial : ℝ))) * w ^ (N + 1) -
          ((N + 3 : ℕ) : ℝ) * (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)) *
            w ^ (N + 2)) / (1 - w ^ 2)| ≤ C * |w| ^ (N + 1) := by
      rw [abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
      have hnum_le :
          |-(ν * (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)) +
              ((N + 2 : ℕ) : ℝ) * (coeffHavelockFixed ν N / (N.factorial : ℝ))) * w ^ (N + 1) -
            ((N + 3 : ℕ) : ℝ) * (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)) *
              w ^ (N + 2)| ≤ (A₁ + A₂) * |w| ^ (N + 1) := by
        have htri := abs_sub
          (-(ν * (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)) +
              ((N + 2 : ℕ) : ℝ) * (coeffHavelockFixed ν N / (N.factorial : ℝ))) * w ^ (N + 1))
          (((N + 3 : ℕ) : ℝ) * (coeffHavelockFixed ν (N + 1) / ((N + 1).factorial : ℝ)) *
            w ^ (N + 2))
        rw [abs_mul, abs_neg, abs_pow, abs_mul, abs_pow] at htri
        have hpow : |w| ^ (N + 2) ≤ |w| ^ (N + 1) := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg w) _) (hw_abs.trans (by norm_num))
        have hterm2 : A₂ * |w| ^ (N + 2) ≤ A₂ * |w| ^ (N + 1) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        dsimp [A₁, A₂] at hterm2 ⊢
        linarith
      calc _ ≤ ((A₁ + A₂) * |w| ^ (N + 1)) * (4 / 3) :=
            mul_le_mul hnum_le hinv_le (inv_nonneg.mpr hden_pos.le) (by positivity)
        _ = C * |w| ^ (N + 1) := by dsimp [C]; ring
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  let δ : ℝ := min (1 / 2 : ℝ) (1 / (2 * (L + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos one_pos (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hE_le : ∀ w ∈ Icc (0 : ℝ) δ, |E w| ≤ 2 * C * w ^ (N + 2) := by
    intro w hw
    have hw_abs : |w| ≤ δ := by rw [abs_of_nonneg hw.1]; exact hw.2
    have hle := norm_le_of_deriv_le_linear hL_nn hC_nn hE0 hE_deriv hE_bound hw_abs
    rwa [Real.norm_eq_abs, abs_of_nonneg hw.1] at hle
  have hG_cont : ContinuousOn (fixedOrderGen ν) (Icc 0 (1 / 2 : ℝ)) := fun w hw ↦
    (hasDerivAt_fixedOrderGen ν
      ⟨by linarith [hw.1], by linarith [hw.2]⟩).continuousAt.continuousWithinAt
  have htail :
      (fun x : ℝ ↦ ∫ w in δ..(1 / 2 : ℝ), Real.exp (-(x * w)) * fixedOrderGen ν w) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((N + 1 : ℕ) : ℝ))) := by
    obtain ⟨MG, hMG⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
    have hO_exp :
        (fun x : ℝ ↦ ∫ w in δ..(1 / 2 : ℝ), Real.exp (-(x * w)) * fixedOrderGen ν w) =O[atTop]
          (fun x : ℝ ↦ Real.exp (-δ * x)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨MG * (1 / 2 - δ), (eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_⟩
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := δ) (b := 1 / 2)
        (f := fun w : ℝ ↦ Real.exp (-(x * w)) * fixedOrderGen ν w)
        (C := Real.exp (-δ * x) * MG) fun w hw ↦ by
          rw [Set.uIoc_of_le hδ_le_half] at hw
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
          refine mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hw.1, hx]))
            (hMG w ⟨hδ_pos.le.trans hw.1.le, hw.2⟩) (norm_nonneg _) (Real.exp_pos _).le
      rw [abs_of_nonneg (sub_nonneg.mpr hδ_le_half)] at hle
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      linarith
    exact hO_exp.trans (isBigO_exp_neg_mul_rpow_neg hδ_pos ((N + 1 : ℕ) : ℝ))
  have hrem_E :
      (fun x : ℝ ↦ ∫ w in (0 : ℝ)..δ, Real.exp (-(x * w)) * E w) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((N + 1 : ℕ) : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * C * Real.Gamma (((N + 2 : ℕ) : ℝ) + 1),
      (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hE_cont : ContinuousOn E (Icc 0 δ) := fun w hw ↦
      (hE_deriv w ⟨by linarith [hw.1], hw.2.trans hδ_le_half⟩).continuousAt.continuousWithinAt
    have hint_E : IntegrableOn (fun w : ℝ ↦ ‖Real.exp (-(x * w)) * E w‖) (Ioc 0 δ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp
        ((((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
          hE_cont).norm).intervalIntegrable_of_Icc hδ_pos.le)
    have hint_maj : IntegrableOn
        (fun w : ℝ ↦ 2 * C * (w ^ (N + 2) * Real.exp (-(x * w ^ 1)))) (Ioi 0) volume :=
      (integrableOn_pow_mul_exp_neg_mul_pow_Ioi (N + 2) one_pos hx_pos).const_mul (2 * C)
    rw [intervalIntegral.integral_of_le hδ_pos.le,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos hx_pos _).le]
    calc ‖∫ w in Ioc 0 δ, Real.exp (-(x * w)) * E w‖
        ≤ ∫ w in Ioc 0 δ, ‖Real.exp (-(x * w)) * E w‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ w in Ioc 0 δ, 2 * C * (w ^ (N + 2) * Real.exp (-(x * w ^ 1))) := by
          refine integral_mono_ae hint_E (hint_maj.mono_set Ioc_subset_Ioi_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, pow_one]
          have hEw := hE_le w (Ioc_subset_Icc_self hw)
          nlinarith [Real.exp_pos (-(x * w))]
      _ ≤ ∫ w in Ioi 0, 2 * C * (w ^ (N + 2) * Real.exp (-(x * w ^ 1))) := by
          refine setIntegral_mono_set hint_maj ?_ Ioc_subset_Ioi_self.eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
          positivity
      _ = 2 * C * Real.Gamma (((N + 2 : ℕ) : ℝ) + 1) * x ^ (-(((N + 2 : ℕ) : ℝ) + 1)) := by
          rw [integral_const_mul, integral_pow_mul_exp_neg_mul_pow_Ioi (N + 2) one_pos hx_pos,
            Nat.cast_one, inv_one, one_mul, div_one]
          ring
      _ ≤ 2 * C * Real.Gamma (((N + 2 : ℕ) : ℝ) + 1) * x ^ (-((N + 1 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)) ?_
          exact mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le
  have hpoly_lap :
      (fun x : ℝ ↦
        (∫ w in (0 : ℝ)..δ, Real.exp (-(x * w)) * fixedOrderPoly ν (N + 1) w) -
          ∑ k ∈ Finset.range N, (x ^ (-((k + 1 : ℕ) : ℝ))) * coeffHavelockFixed ν k) =O[atTop]
        (fun x : ℝ ↦ x ^ (-((N + 1 : ℕ) : ℝ))) := by
    have hterm_k : ∀ k : ℕ,
        (fun x : ℝ ↦
          (coeffHavelockFixed ν k / (k.factorial : ℝ)) *
            (∫ w in (0 : ℝ)..δ, w ^ k * Real.exp (-(x * w))) -
          (x ^ (-((k + 1 : ℕ) : ℝ))) * coeffHavelockFixed ν k) =O[atTop]
          (fun x : ℝ ↦ x ^ (-((N + 1 : ℕ) : ℝ))) := fun k ↦ by
      have h1 := intervalIntegral_pow_mul_exp_neg_mul_pow_sub_isBigO k one_pos hδ_pos
        ((N + 1 : ℕ) : ℝ)
      refine (h1.const_mul_left (coeffHavelockFixed ν k / (k.factorial : ℝ))).congr'
        (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
      dsimp only
      rw [mul_sub, Nat.cast_one, inv_one, one_mul, div_one, Real.Gamma_nat_eq_factorial]
      have hcongr :
          (∫ w in (0 : ℝ)..δ, w ^ k * Real.exp (-(x * w ^ 1))) =
            ∫ w in (0 : ℝ)..δ, w ^ k * Real.exp (-(x * w)) :=
        intervalIntegral.integral_congr fun w _ ↦ by rw [pow_one]
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [hcongr, Nat.cast_add, Nat.cast_one]
      congr 1
      field_simp [hfac_ne]
    have hsum_N := isBigO_finset_sum (Finset.range N) fun k _ ↦ hterm_k k
    have hterm_extra : ∀ m ∈ ({N, N + 1} : Finset ℕ),
        (fun x : ℝ ↦
          (coeffHavelockFixed ν m / (m.factorial : ℝ)) *
            (∫ w in (0 : ℝ)..δ, w ^ m * Real.exp (-(x * w)))) =O[atTop]
          (fun x : ℝ ↦ x ^ (-((N + 1 : ℕ) : ℝ))) := fun m hm ↦ by
      have hm_ge : N ≤ m := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        omega
      have hdiff := hterm_k m
      have hlead :
          (fun x : ℝ ↦ (x ^ (-((m + 1 : ℕ) : ℝ))) * coeffHavelockFixed ν m) =O[atTop]
            (fun x : ℝ ↦ x ^ (-((N + 1 : ℕ) : ℝ))) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨|coeffHavelockFixed ν m|, (eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_⟩
        have hx_pos : 0 < x := zero_lt_one.trans_le hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
          abs_of_pos (Real.rpow_pos_of_pos hx_pos _), mul_comm]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ?_) (abs_nonneg _)
        have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
        push_cast
        linarith
      refine (hdiff.add hlead).congr' (Eventually.of_forall fun x ↦ by dsimp only; ring)
        EventuallyEq.rfl
    have hN := hterm_extra N (Finset.mem_insert_self _ _)
    have hN1 := hterm_extra (N + 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    refine ((hsum_N.add hN).add hN1).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
    dsimp only
    have hpoly_int :
        (∫ w in (0 : ℝ)..δ, Real.exp (-(x * w)) * fixedOrderPoly ν (N + 1) w) =
          ∑ k ∈ Finset.range (N + 2),
            (coeffHavelockFixed ν k / (k.factorial : ℝ)) *
              ∫ w in (0 : ℝ)..δ, w ^ k * Real.exp (-(x * w)) := by
      have hcongr :
          (∫ w in (0 : ℝ)..δ, Real.exp (-(x * w)) * fixedOrderPoly ν (N + 1) w) =
            ∫ w in (0 : ℝ)..δ, ∑ k ∈ Finset.range (N + 2),
              ((coeffHavelockFixed ν k / (k.factorial : ℝ)) * (w ^ k * Real.exp (-(x * w)))) := by
        refine intervalIntegral.integral_congr fun w _ ↦ ?_
        dsimp [fixedOrderPoly]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hcongr, intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
      · intro k _
        exact ((continuous_const.mul ((continuous_pow k).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).intervalIntegrable
          0 δ)
    rw [hpoly_int, Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ N,
      Finset.sum_sub_distrib]
    ring
  refine ((htail.add hrem_E).add hpoly_lap).congr' (Eventually.of_forall fun x ↦ ?_)
    EventuallyEq.rfl
  dsimp only
  have hint_full : IntervalIntegrable (fun w : ℝ ↦ Real.exp (-(x * w)) * fixedOrderGen ν w)
      volume 0 (1 / 2 : ℝ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      hG_cont).intervalIntegrable_of_Icc (by norm_num)
  have hint1 : IntervalIntegrable (fun w : ℝ ↦ Real.exp (-(x * w)) * fixedOrderGen ν w)
      volume 0 δ :=
    hint_full.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact ⟨hδ_pos.le, hδ_le_half⟩))
  have hint2 : IntervalIntegrable (fun w : ℝ ↦ Real.exp (-(x * w)) * fixedOrderGen ν w)
      volume δ (1 / 2 : ℝ) :=
    hint_full.mono_set (Set.uIcc_subset_uIcc_right (by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact ⟨hδ_pos.le, hδ_le_half⟩))
  have hP_cont : Continuous (fixedOrderPoly ν (N + 1)) := by unfold fixedOrderPoly; fun_prop
  have hint_E : IntervalIntegrable (fun w : ℝ ↦ Real.exp (-(x * w)) * E w) volume 0 δ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
      ((hG_cont.mono (Icc_subset_Icc_right hδ_le_half)).sub
        hP_cont.continuousOn)).intervalIntegrable_of_Icc hδ_pos.le
  have hint_P : IntervalIntegrable (fun w : ℝ ↦ Real.exp (-(x * w)) * fixedOrderPoly ν (N + 1) w)
      volume 0 δ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      hP_cont).intervalIntegrable 0 δ
  have hsplit_EP :
      (∫ w in (0 : ℝ)..δ, Real.exp (-(x * w)) * fixedOrderGen ν w) =
        (∫ w in (0 : ℝ)..δ, Real.exp (-(x * w)) * E w) +
          ∫ w in (0 : ℝ)..δ, Real.exp (-(x * w)) * fixedOrderPoly ν (N + 1) w := by
    rw [← intervalIntegral.integral_add hint_E hint_P]
    exact intervalIntegral.integral_congr fun w _ ↦ by dsimp [E]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hsplit_EP]
  ring

/-- **Fixed-Order Asymptotic Expansion of $h_\nu(x)$ (Eq. 1.6 and Appendix A, ``,
``).** For every fixed $\nu \in \mathbb{R}$, $h_\nu(x)$ admits the all-orders
Poincaré asymptotic expansion
$h_\nu(x) \sim \frac{2}{\pi} \sum_{k=0}^\infty c_k(\nu) x^{-(k+1)}$ as $x \to +\infty$. -/
theorem hasAllOrdersPoincareExpansion_havelockH_fixed_order (ν : ℝ) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (x : ℝ) ↦ x ^ (-((k + 1 : ℕ) : ℝ)))
      (fun x : ℝ ↦ havelockH ν x)
      (fun k : ℕ ↦ (2 / Real.pi) * coeffHavelockFixed ν k) := by
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff]
  have hvalley := ((isBigO_im_of_isBigO (fixedOrder_valley_isBigO ν)).trans
    (isBigO_exp_neg_mul_rpow_neg (by norm_num : (0 : ℝ) < 1 / 4) ((N + 1 : ℕ) : ℝ))).const_mul_left
    (2 / Real.pi)
  have hlap := (fixedOrder_integral_sub_poly_isBigO ν N).const_mul_left (2 / Real.pi)
  have hsubst : ∀ x : ℝ,
      (∫ η in (0 : ℝ)..(Real.artanh (1 / 2)), Real.exp (-(x * Real.tanh η) + ν * η)) =
        ∫ w in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-(x * w)) * fixedOrderGen ν w := fun x ↦ by
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      (f := Real.artanh) (f' := fun w : ℝ ↦ (1 - w ^ 2)⁻¹)
      (g := fun η : ℝ ↦ Real.exp (-(x * Real.tanh η) + ν * η))
      (fun w hw ↦ by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hw
        simpa [id, mul_one] using (hasDerivAt_id w).artanh
          ⟨by dsimp [id]; linarith [hw.1], by dsimp [id]; linarith [hw.2]⟩)
      (by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_pow 2)) fun w hw ↦ by
          nlinarith [hw.1, hw.2])
      (Real.continuous_exp.comp
        ((continuous_const.mul Real.continuous_tanh).neg.add
          (continuous_const.mul continuous_id)))
    rw [Real.artanh_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hw
    dsimp only [Function.comp_apply, fixedOrderGen]
    rw [Real.tanh_artanh ⟨by linarith [hw.1], by linarith [hw.2]⟩, Real.exp_add]
    ring
  refine (hvalley.add hlap).congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [Complex.sub_im, mul_sub, ← havelockH_eq_im_integral_fixedOrderIntegrand,
    radialPrimitive_fixedOrder_mul_I_im, hsubst, mul_sub, Finset.mul_sum]
  have hsum_eq :
      (∑ k ∈ Finset.range N, (2 / Real.pi) * (x ^ (-((k + 1 : ℕ) : ℝ)) * coeffHavelockFixed ν k)) =
        ∑ k ∈ Finset.range N,
          (x ^ (-((k + 1 : ℕ) : ℝ))) • ((2 / Real.pi) * coeffHavelockFixed ν k) :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [smul_eq_mul]; ring
  rw [hsum_eq]
  ring

/-- **Fixed-Order Asymptotic Expansion of $h_\nu(-x)$ (Eq. 1.6 and Appendix A, ``).**
For every fixed $\nu \in \mathbb{R}$, $h_\nu(-x)$ admits the all-orders Poincaré asymptotic
expansion
$h_\nu(-x) \sim \frac{2}{\pi} \sum_{k=0}^\infty (-1)^{k+1} c_k(\nu) x^{-(k+1)}$ as
$x \to +\infty$. -/
theorem hasAllOrdersPoincareExpansion_havelockH_fixed_order_neg (ν : ℝ) :
    Asymptotics.HasAllOrdersPoincareExpansion atTop
      (fun k (x : ℝ) ↦ x ^ (-((k + 1 : ℕ) : ℝ)))
      (fun x : ℝ ↦ havelockH ν (-x))
      (fun k : ℕ ↦ (2 / Real.pi) * (-1 : ℝ) ^ (k + 1) * coeffHavelockFixed ν k) := by
  intro N
  rw [Asymptotics.hasPoincareExpansion_iff]
  have h := hasAllOrdersPoincareExpansion_havelockH_fixed_order (-ν) N
  rw [Asymptotics.hasPoincareExpansion_iff] at h
  refine h.neg_left.congr' (Eventually.of_forall fun x ↦ ?_) EventuallyEq.rfl
  dsimp only [Pi.neg_apply]
  have hneg : havelockH ν (-x) = -havelockH (-ν) x := by
    have := havelockH_neg_neg (-ν) x
    rw [neg_neg] at this
    linarith
  have hsum :
      (∑ k ∈ Finset.range N,
          x ^ (-((k + 1 : ℕ) : ℝ)) • ((2 / Real.pi) * coeffHavelockFixed (-ν) k)) =
        -∑ k ∈ Finset.range N,
          x ^ (-((k + 1 : ℕ) : ℝ)) •
            ((2 / Real.pi) * (-1 : ℝ) ^ (k + 1) * coeffHavelockFixed ν k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_eq_mul, coeffHavelockFixed_neg, pow_succ]
    ring
  rw [hneg, hsum]
  ring

end Papers.arxiv_2109_00529

end
