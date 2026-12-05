module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Chavan, Sarth Chavan, Christophe
   Vignat, Tanay Wakhare, "Dirichlet Series Under Standard Convolutions: Variations on
   Ramanujan's Identity for Odd Zeta Values", arXiv:2107.06457,
   https://arxiv.org/abs/2107.06457, DOI: https://doi.org/10.1007/s11139-022-00624-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2107_06457.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Data.PNat.Equiv
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Papers.arxiv_2107_06457.InfiniteConv

/-!
# Double-Index Dirichlet Convolutions, Divisor-Sum Zeta Identities, and the Koshliakov Kernel

Formalizes double-index Dirichlet convolution, divisor-sum collapse identities (including
`tsum_mul_collapse_sigma_zero`), squared and shifted Riemann zeta convolution formulas, and
the equivalence with the Dixit-Gupta transformation via the Koshliakov kernel. All results
hold under standard Lean axioms.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2107_06457

/-! ### Double-index Dirichlet convolutions -/

private lemma summable_tsum_fst_of_norm {ι κ : Type*} {f : ι × κ → ℂ}
    (hf : Summable (fun pq : ι × κ ↦ ‖f pq‖)) : Summable (fun p : ι ↦ ∑' q : κ, f (p, q)) :=
  Summable.of_norm_bounded (((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hf).2)
    fun p ↦ norm_tsum_le_tsum_norm (hf.prod_factor p)

private lemma summable_outer_of_bound {ι κ : Type*} (x a : ι → ℂ) (y b : κ → ℂ) (N : ℕ)
    (C : ℝ) (hx0 : ∀ p, x p ≠ 0) (hy0 : ∀ q, y q ≠ 0) (hxy : ∀ p q, x p ≠ y q)
    (hx_sum : Summable (fun p ↦ ‖a p / x p ^ N‖)) (hy_sum : Summable (fun q ↦ ‖b q / y q‖))
    (hbound : ∀ p q, ‖y q‖ ≤ C * ‖y q - x p‖) :
    Summable (fun p : ι ↦ a p * zetaGenFun y b (x p) / x p ^ (N + 1)) := by
  refine Summable.of_norm_bounded (hx_sum.mul_right (∑' q : κ, C * ‖b q / y q‖)) fun p ↦ ?_
  have hq_le : ∀ q : κ, ‖b q / (y q - x p)‖ ≤ C * ‖b q / y q‖ := fun q ↦ by
    have hinv : ‖y q - x p‖⁻¹ ≤ C / ‖y q‖ := by
      rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hxy p q).symm)),
        div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.mpr (hy0 q)), one_mul]
      exact hbound p q
    calc ‖b q / (y q - x p)‖ = ‖b q‖ * ‖y q - x p‖⁻¹ := by rw [norm_div, div_eq_mul_inv]
      _ ≤ ‖b q‖ * (C / ‖y q‖) := by gcongr
      _ = C * ‖b q / y q‖ := by rw [norm_div]; ring
  have hsum_q := Summable.of_norm_bounded (hy_sum.mul_left C) hq_le
  have hzeta : zetaGenFun y b (x p) = x p * ∑' q : κ, b q / (y q - x p) := by
    simp only [zetaGenFun_apply, ← hsum_q.tsum_mul_left]; exact tsum_congr fun q ↦ by ring
  rw [show a p * zetaGenFun y b (x p) / x p ^ (N + 1) =
      (a p / x p ^ N) * ∑' q : κ, b q / (y q - x p) by
    rw [hzeta, pow_succ']; field_simp [hx0 p], norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum_q.norm).trans
    (hsum_q.norm.tsum_le_tsum hq_le (hy_sum.mul_left C))) (norm_nonneg _)

/-- Double-index two-fold Dirichlet convolution theorem over `ℕ+ × ℕ+`. -/
theorem dirichletConv_tsum_two_double (x a y b : ℕ+ × ℕ+ → ℂ) (N : ℕ)
    (hx0 : ∀ p, x p ≠ 0) (hy0 : ∀ q, y q ≠ 0) (hxy : ∀ p q, x p ≠ y q)
    (hx_sum : ∀ k ∈ Finset.Icc 1 N, Summable (fun p ↦ a p / x p ^ k))
    (hy_sum : ∀ k ∈ Finset.Icc 1 N, Summable (fun q ↦ b q / y q ^ k))
    (hprod_k : ∀ k ∈ Finset.Icc 1 N, Summable (fun pq : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦
      (a pq.1 / x pq.1 ^ k) * (b pq.2 / y pq.2 ^ (N + 1 - k))))
    (hpair_y : Summable (fun pq : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦
      a pq.1 * b pq.2 / (y pq.2 ^ N * (x pq.1 - y pq.2))))
    (hpair_x : Summable (fun pq : (ℕ+ × ℕ+) × (ℕ+ × ℕ+) ↦
      a pq.1 * b pq.2 / (x pq.1 ^ N * (x pq.1 - y pq.2))))
    (hx_outer : Summable (fun p : ℕ+ × ℕ+ ↦ a p * zetaGenFun y b (x p) / x p ^ (N + 1)))
    (hy_outer : Summable (fun q : ℕ+ × ℕ+ ↦ b q * zetaGenFun x a (y q) / y q ^ (N + 1))) :
    dirichletConv (dirichletSeries y b) (dirichletSeries x a) N = ∑' m : ℕ+, ∑' n : ℕ+,
      (a (m, n) * zetaGenFun y b (x (m, n)) / x (m, n) ^ (N + 1) +
        b (m, n) * zetaGenFun x a (y (m, n)) / y (m, n) ^ (N + 1)) := by
  rw [dirichletConv_comm,
    dirichletConv_tsum_two x a y b N hx0 hy0 hxy hx_sum hy_sum hprod_k hpair_y hpair_x]
  simp only [dirichletSeries_apply]
  rw [← hx_outer.tsum_add hy_outer, (hx_outer.add hy_outer).tsum_prod]

/-- Norm-bound specialization of `dirichletConv_tsum_two_double`. -/
theorem dirichletConv_tsum_two_double_of_bound (x a y b : ℕ+ × ℕ+ → ℂ) {N : ℕ} (hN : 1 ≤ N)
    (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hx0 : ∀ p, x p ≠ 0) (hy0 : ∀ q, y q ≠ 0) (hxy : ∀ p q, x p ≠ y q)
    (hx_norm : ∀ k ∈ Finset.Icc 1 N, Summable (fun p ↦ ‖a p / x p ^ k‖))
    (hy_norm : ∀ k ∈ Finset.Icc 1 N, Summable (fun q ↦ ‖b q / y q ^ k‖))
    (hbx : ∀ p q, ‖x p‖ ≤ C₁ * ‖x p - y q‖) (hby : ∀ p q, ‖y q‖ ≤ C₂ * ‖y q - x p‖) :
    dirichletConv (dirichletSeries y b) (dirichletSeries x a) N = ∑' m : ℕ+, ∑' n : ℕ+,
      (a (m, n) * zetaGenFun y b (x (m, n)) / x (m, n) ^ (N + 1) +
        b (m, n) * zetaGenFun x a (y (m, n)) / y (m, n) ^ (N + 1)) := by
  have h1m : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hNm : N ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hN, le_rfl⟩
  have hx_outer := summable_outer_of_bound x a y b N C₂ hx0 hy0 hxy (hx_norm N hNm)
    (by simpa using hy_norm 1 h1m) hby
  have hy_outer := summable_outer_of_bound y b x a N C₁ hy0 hx0 (fun q p ↦ (hxy p q).symm)
    (hy_norm N hNm) (by simpa using hx_norm 1 h1m) (fun q p ↦ hbx p q)
  rw [dirichletConv_comm,
    dirichletConv_tsum_two_of_bound x a y b hN C₁ C₂ hC₁ hC₂ hx0 hy0 hxy hx_norm hy_norm hbx hby]
  simp only [dirichletSeries_apply]
  rw [← hx_outer.tsum_add hy_outer, (hx_outer.add hy_outer).tsum_prod]

/-! ### Divisor power sums and divisor-sum collapse identities -/

/-- Generalized divisor power sum `∑ d ∈ n.divisors, (d : ℂ) ^ c` for `c : ℤ`. -/
noncomputable def divisorPowerSum (c : ℤ) (n : ℕ) : ℂ := ∑ d ∈ n.divisors, (d : ℂ) ^ c

/-- Unfolding lemma for `divisorPowerSum`. -/
theorem divisorPowerSum_def :
    divisorPowerSum = fun (c : ℤ) (n : ℕ) ↦ ∑ d ∈ n.divisors, (d : ℂ) ^ c := by rfl

/-- Evaluation lemma for `divisorPowerSum`. -/
@[simp, grind =]
theorem divisorPowerSum_apply (c : ℤ) (n : ℕ) :
    divisorPowerSum c n = ∑ d ∈ n.divisors, (d : ℂ) ^ c := by rfl

/-- At `c = 0`, `divisorPowerSum 0 n` equals `(ArithmeticFunction.sigma 0 n : ℂ)`. -/
theorem divisorPowerSum_zero (n : ℕ) :
    divisorPowerSum 0 n = (ArithmeticFunction.sigma 0 n : ℂ) := by
  simp [divisorPowerSum_apply, ArithmeticFunction.sigma_apply]

/-- For `c : ℕ`, `divisorPowerSum (c : ℤ) n` equals `(ArithmeticFunction.sigma c n : ℂ)`. -/
theorem divisorPowerSum_natCast (c n : ℕ) :
    divisorPowerSum (c : ℤ) n = (ArithmeticFunction.sigma c n : ℂ) := by
  simp [divisorPowerSum_apply, ArithmeticFunction.sigma_apply]

/-- Norm bound `‖divisorPowerSum c n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ)` for `c ≤ 0`. -/
theorem norm_divisorPowerSum_le_sigma_zero {c : ℤ} (hc : c ≤ 0) (n : ℕ) :
    ‖divisorPowerSum c n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) := by
  rw [divisorPowerSum_apply]
  calc ‖∑ d ∈ n.divisors, (d : ℂ) ^ c‖ ≤ ∑ d ∈ n.divisors, ‖(d : ℂ) ^ c‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := Finset.sum_le_sum fun d hd ↦ by
        rw [norm_zpow, Complex.norm_natCast]
        exact (zpow_le_zpow_right₀ (by exact_mod_cast Nat.pos_of_mem_divisors hd) hc).trans_eq
          (zpow_zero _)
    _ = (ArithmeticFunction.sigma 0 n : ℝ) := by simp [ArithmeticFunction.sigma_apply]

private lemma fiber_weight_mul_eq (w : ℕ → ℂ) (f : ℕ+ → ℂ) (n : ℕ+) :
    (∑' x : Nat.divisorsAntidiagonal (n : ℕ), w ((sigmaAntidiagonalEquivProd ⟨n, x⟩).2 : ℕ) *
        f ((sigmaAntidiagonalEquivProd ⟨n, x⟩).1 * (sigmaAntidiagonalEquivProd ⟨n, x⟩).2)) =
    (∑ d ∈ (n : ℕ).divisors, w d) * f n := by
  rw [tsum_fintype, Finset.univ_eq_attach]
  have hterm : ∀ x : Nat.divisorsAntidiagonal (n : ℕ),
      w ((sigmaAntidiagonalEquivProd ⟨n, x⟩).2 : ℕ) *
        f ((sigmaAntidiagonalEquivProd ⟨n, x⟩).1 * (sigmaAntidiagonalEquivProd ⟨n, x⟩).2) =
      w x.1.2 * f n := fun x ↦ by
    have hmul : (sigmaAntidiagonalEquivProd ⟨n, x⟩).1 *
        (sigmaAntidiagonalEquivProd ⟨n, x⟩).2 = n := PNat.eq (divisorsAntidiagonalFactors_eq x)
    rw [hmul]; rfl
  simp_rw [hterm, Finset.sum_attach (n : ℕ).divisorsAntidiagonal (fun x ↦ w x.2 * f n),
    ← Finset.sum_mul, ← Nat.map_div_left_divisors, Finset.sum_map]; rfl

/-- Summability of the collapsed divisor-weighted series over `ℕ+`. -/
theorem summable_weight_mul_collapse {f : ℕ+ → ℂ} {w : ℕ → ℂ}
    (hsum : Summable (fun pq : ℕ+ × ℕ+ ↦ w (pq.2 : ℕ) * f (pq.1 * pq.2))) :
    Summable (fun n : ℕ+ ↦ (∑ d ∈ (n : ℕ).divisors, w d) * f n) :=
  (sigmaAntidiagonalEquivProd.summable_iff.mpr hsum).sigma.congr (fiber_weight_mul_eq w f)

/-- Divisor-sum collapse for an arbitrary weight `w : ℕ → ℂ`. -/
theorem tsum_weight_mul_collapse {f : ℕ+ → ℂ} {w : ℕ → ℂ}
    (hsum : Summable (fun pq : ℕ+ × ℕ+ ↦ w (pq.2 : ℕ) * f (pq.1 * pq.2))) :
    ∑' pq : ℕ+ × ℕ+, w (pq.2 : ℕ) * f (pq.1 * pq.2) =
      ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, w d) * f n := by
  have hsig := sigmaAntidiagonalEquivProd.summable_iff.mpr hsum
  rw [← sigmaAntidiagonalEquivProd.tsum_eq]
  exact hsig.tsum_sigma.trans (tsum_congr (fiber_weight_mul_eq w f))

/-- Integer-exponent divisor-sum collapse:
`∑' (p, q), (q : ℂ) ^ c * f (p * q) = ∑' n, divisorPowerSum c n * f n`. -/
theorem tsum_zpow_mul_collapse {f : ℕ+ → ℂ} (c : ℤ)
    (hsum : Summable (fun pq : ℕ+ × ℕ+ ↦ (pq.2 : ℂ) ^ c * f (pq.1 * pq.2))) :
    ∑' pq : ℕ+ × ℕ+, (pq.2 : ℂ) ^ c * f (pq.1 * pq.2) = ∑' n : ℕ+, divisorPowerSum c n * f n := by
  simpa [divisorPowerSum_apply] using
    tsum_weight_mul_collapse (f := f) (w := fun d : ℕ ↦ (d : ℂ) ^ c) hsum

/-- First-factor integer-exponent divisor-sum collapse:
`∑' (p, q), (p : ℂ) ^ c * f (p * q) = ∑' n, divisorPowerSum c n * f n`. -/
theorem tsum_zpow_fst_mul_collapse {f : ℕ+ → ℂ} (c : ℤ)
    (hsum : Summable (fun pq : ℕ+ × ℕ+ ↦ (pq.1 : ℂ) ^ c * f (pq.1 * pq.2))) :
    ∑' pq : ℕ+ × ℕ+, (pq.1 : ℂ) ^ c * f (pq.1 * pq.2) = ∑' n : ℕ+, divisorPowerSum c n * f n := by
  have hswap : Summable (fun qp : ℕ+ × ℕ+ ↦ (qp.2 : ℂ) ^ c * f (qp.1 * qp.2)) :=
    (Equiv.prodComm ℕ+ ℕ+).symm.summable_iff.mp (hsum.congr fun ⟨p, q⟩ ↦ by simp [mul_comm p q])
  calc ∑' pq : ℕ+ × ℕ+, (pq.1 : ℂ) ^ c * f (pq.1 * pq.2)
    _ = ∑' qp : ℕ+ × ℕ+, (qp.2 : ℂ) ^ c * f (qp.1 * qp.2) := by
        rw [← (Equiv.prodComm ℕ+ ℕ+).tsum_eq]
        exact tsum_congr fun ⟨q, p⟩ ↦ by simp [mul_comm p q]
    _ = ∑' n : ℕ+, divisorPowerSum c n * f n := tsum_zpow_mul_collapse c hswap

/-- Complex-exponent divisor-sum collapse. -/
theorem tsum_cpow_mul_collapse {f : ℕ+ → ℂ} (c : ℂ)
    (hsum : Summable (fun pq : ℕ+ × ℕ+ ↦ (pq.2 : ℂ) ^ c * f (pq.1 * pq.2))) :
    ∑' pq : ℕ+ × ℕ+, (pq.2 : ℂ) ^ c * f (pq.1 * pq.2) =
      ∑' n : ℕ+, (∑ d ∈ (n : ℕ).divisors, (d : ℂ) ^ c) * f n :=
  tsum_weight_mul_collapse (f := f) (w := fun d : ℕ ↦ (d : ℂ) ^ c) hsum

/-- Natural-exponent divisor-sum collapse using `ArithmeticFunction.sigma`. -/
theorem tsum_nat_pow_mul_collapse {f : ℕ+ → ℂ} (c : ℕ)
    (hsum : Summable (fun pq : ℕ+ × ℕ+ ↦ (pq.2 : ℂ) ^ c * f (pq.1 * pq.2))) :
    ∑' pq : ℕ+ × ℕ+, (pq.2 : ℂ) ^ c * f (pq.1 * pq.2) =
      ∑' n : ℕ+, (ArithmeticFunction.sigma c n : ℂ) * f n := by
  simpa [ArithmeticFunction.sigma_apply] using
    tsum_weight_mul_collapse (f := f) (w := fun d : ℕ ↦ (d : ℂ) ^ c) hsum

/-- Unweighted divisor-count collapse:
`∑' (p, q), f (p * q) = ∑' n, (ArithmeticFunction.sigma 0 n : ℂ) * f n`. -/
theorem tsum_mul_collapse_sigma_zero {f : ℕ+ → ℂ}
    (hsum : Summable (fun pq : ℕ+ × ℕ+ ↦ f (pq.1 * pq.2))) :
    ∑' pq : ℕ+ × ℕ+, f (pq.1 * pq.2) = ∑' n : ℕ+, (ArithmeticFunction.sigma 0 n : ℂ) * f n := by
  simpa using tsum_nat_pow_mul_collapse (f := f) 0 (by simpa using hsum)

/-! ### Auxiliary summability and divisor-count L-series identities -/

private lemma summable_pnat_of_nat {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    (hf : Summable f) : Summable (fun n : ℕ+ ↦ f n) :=
  Equiv.pnatEquivNat.symm.summable_iff.mp
    (((summable_nat_add_iff 1).mpr hf).congr fun k ↦ by simp [Equiv.pnatEquivNat_symm_apply])

private lemma tsum_pnat_eq_tsum_nat_of_zero {f : ℕ → ℂ} (hf0 : f 0 = 0) (hf : Summable f) :
    (∑' n : ℕ+, f n) = ∑' n : ℕ, f n := by
  rw [← Equiv.pnatEquivNat.symm.tsum_eq]
  simpa [Equiv.pnatEquivNat_symm_apply, hf0] using ((hasSum_nat_add_iff' 1).mpr hf.hasSum).tsum_eq

private lemma tsum_one_div_pnat_cpow {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ+, (1 : ℂ) / (n : ℂ) ^ s) = riemannZeta s := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; linarith
  rw [tsum_pnat_eq_tsum_nat_of_zero (by simp [Complex.zero_cpow hs0])
    (Complex.summable_one_div_nat_cpow.mpr hs), zeta_eq_tsum_one_div_nat_cpow hs]

private lemma summable_norm_one_div_pnat_pow {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ+ ↦ ‖(1 : ℂ) / (n : ℂ) ^ k‖) := by
  simpa only [Complex.cpow_natCast] using summable_pnat_of_nat
    (Complex.summable_one_div_nat_cpow.mpr (by simpa using hk : 1 < ((k : ℂ)).re)).norm

private lemma norm_zpow_le_one {c : ℤ} (hc : c ≤ 0) (q : ℕ+) : ‖(q : ℂ) ^ c‖ ≤ 1 := by
  rw [norm_zpow, Complex.norm_natCast]
  exact (zpow_le_zpow_right₀ (by exact_mod_cast q.pos) hc).trans_eq (zpow_zero _)

private lemma summable_zpow_div_pnat_pow {c : ℤ} (hc : c ≤ 0) {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ+ ↦ ‖(n : ℂ) ^ c / (n : ℂ) ^ k‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
    rw [norm_div, norm_div, norm_one]
    exact div_le_div_of_nonneg_right (norm_zpow_le_one hc n) (norm_nonneg _))
    (summable_norm_one_div_pnat_pow hk)

private lemma tsum_zpow_div_pnat_pow {c : ℤ} (hc : c ≤ 0) {k : ℕ} (hk : 1 < k) :
    (∑' n : ℕ+, (n : ℂ) ^ c / (n : ℂ) ^ k) = riemannZeta ((k : ℂ) - (c : ℂ)) := by
  have hs : 1 < ((k : ℂ) - (c : ℂ)).re := by
    simp only [Complex.sub_re, Complex.natCast_re, Complex.intCast_re]
    linarith [(Nat.one_lt_cast (α := ℝ)).mpr hk, (Int.cast_nonpos.mpr hc : (c : ℝ) ≤ 0)]
  rw [← tsum_one_div_pnat_cpow hs]
  refine tsum_congr fun n ↦ ?_
  rw [← Complex.cpow_natCast (n : ℂ) k, ← Complex.cpow_intCast (n : ℂ) c,
    Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr n.ne_zero), one_div, inv_div]

private lemma convolution_zeta_eq_sigma_zero :
    LSeries.convolution (fun n : ℕ ↦ (ArithmeticFunction.zeta n : ℂ))
      (fun n : ℕ ↦ (ArithmeticFunction.zeta n : ℂ)) =
    fun n : ℕ ↦ (ArithmeticFunction.sigma 0 n : ℂ) := by
  ext n; rw [LSeries.convolution_def]
  change (∑ p ∈ n.divisorsAntidiagonal,
      (ArithmeticFunction.zeta p.1 : ℂ) * (ArithmeticFunction.zeta p.2 : ℂ)) = _
  by_cases hn : n = 0
  · subst hn; simp
  · have hsum : (∑ p ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.zeta p.1 : ℂ) * (ArithmeticFunction.zeta p.2 : ℂ)) =
        ∑ _p ∈ n.divisorsAntidiagonal, (1 : ℂ) := Finset.sum_congr rfl fun p hp ↦ by
      simp [ArithmeticFunction.zeta_apply_ne (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp),
        ArithmeticFunction.zeta_apply_ne (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.map_div_left_divisors]
    simp [ArithmeticFunction.sigma_zero_apply]

private lemma abscissa_sigma_zero_le_one :
    LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (ArithmeticFunction.sigma 0 n : ℂ)) ≤ 1 := by
  rw [← convolution_zeta_eq_sigma_zero]
  exact (LSeries.abscissaOfAbsConv_convolution_le _ _).trans
    (by rw [max_self, ArithmeticFunction.abscissaOfAbsConv_zeta])

private lemma lseries_sigma_zero_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (ArithmeticFunction.sigma 0 n : ℂ)) s = riemannZeta s ^ 2 := by
  have hab : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (ArithmeticFunction.zeta n : ℂ)) < s.re := by
    rw [ArithmeticFunction.abscissaOfAbsConv_zeta]; exact_mod_cast hs
  rw [← convolution_zeta_eq_sigma_zero, LSeries_convolution hab hab,
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs, sq]

private lemma summable_sigma_zero_div_pow {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ+ ↦ (ArithmeticFunction.sigma 0 n : ℝ) / (n : ℝ) ^ k) := by
  have hab : LSeries.abscissaOfAbsConv (fun n : ℕ ↦ (ArithmeticFunction.sigma 0 n : ℂ)) <
      ((k : ℂ)).re := abscissa_sigma_zero_le_one.trans_lt (by simpa using hk)
  refine (Complex.reCLM.summable (summable_pnat_of_nat
    (LSeriesSummable_of_abscissaOfAbsConv_lt_re hab))).congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero n.ne_zero, Complex.cpow_natCast,
    show ((ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ k) =
      ↑((ArithmeticFunction.sigma 0 n : ℝ) / (n : ℝ) ^ k) by simp,
    Complex.reCLM_apply, Complex.ofReal_re]

private lemma summable_divisorPowerSum_div_pow {c : ℤ} (hc : c ≤ 0) {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ+ ↦ ‖divisorPowerSum c n / (n : ℂ) ^ k‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
    rw [norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_divisorPowerSum_le_sigma_zero hc n) (by positivity))
    (summable_sigma_zero_div_pow hk)

/-- Summability of `σ_0(j) / (x^2 + j^2)` over `j : ℕ+` for any `x : ℝ`. -/
theorem summable_sigma_zero_div_add_sq (x : ℝ) :
    Summable (fun j : ℕ+ ↦ (ArithmeticFunction.sigma 0 j : ℝ) / (x ^ 2 + (j : ℝ) ^ 2)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun _ ↦ div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_add_of_nonneg_left (sq_nonneg x))) (summable_sigma_zero_div_pow (k := 2) (by decide))

/-! ### Shifted divisor-zeta and zeta-squared convolutions -/

private lemma norm_div_real_add_sq_le {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 < d) :
    ‖(b : ℂ) / ((a : ℂ) * (d : ℂ) + (c : ℂ))‖ ≤ b / (a * d) := by
  rw [show ((b : ℂ) / ((a : ℂ) * (d : ℂ) + (c : ℂ))) = ↑(b / (a * d + c)) by
    simp [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul], Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hb (by positivity))]
  exact div_le_div_of_nonneg_left hb (mul_pos ha hd) (le_add_of_nonneg_right hc)

private lemma norm_sq_div_add_sq_le {a b x y : ℝ} (ha : a ≠ 0) (hx : 0 < x) (hy : 0 ≤ y) :
    ‖(b : ℂ) ^ 2 / ((a : ℂ) ^ 2 * (x : ℂ) + (b : ℂ) ^ 2 * (y : ℂ))‖ ≤ b ^ 2 / (a ^ 2 * x) := by
  rw [show (b : ℂ) ^ 2 / ((a : ℂ) ^ 2 * (x : ℂ) + (b : ℂ) ^ 2 * (y : ℂ)) =
    ↑(b ^ 2) / (↑(a ^ 2) * ↑x + ↑(b ^ 2 * y)) by simp]
  exact norm_div_real_add_sq_le (sq_pos_of_ne_zero ha) (sq_nonneg b) (by positivity) hx

private lemma summable_zpow_mul_div_add_sq {c : ℤ} (hc : c ≤ 0) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) :
    Summable (fun pq : ℕ+ × ℕ+ ↦
      (pq.2 : ℂ) ^ c * ((b : ℂ) / ((a : ℂ) * ((pq.1 * pq.2 : ℕ+) : ℂ) ^ 2 + (b : ℂ)))) := by
  have h1 := summable_norm_one_div_pnat_pow (k := 2) (by decide)
  refine Summable.of_norm_bounded ((h1.mul_of_nonneg h1 (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _)).mul_left (b / a)) fun ⟨p, q⟩ ↦ ?_
  have hfrac : ‖(b : ℂ) / ((a : ℂ) * ((p * q : ℕ+) : ℂ) ^ 2 + (b : ℂ))‖ ≤
      b / (a * ((p : ℝ) ^ 2 * (q : ℝ) ^ 2)) := by
    rw [show ((p * q : ℕ+) : ℂ) ^ 2 = ↑((p : ℝ) ^ 2 * (q : ℝ) ^ 2) by
      simp [PNat.mul_coe, Nat.cast_mul, mul_pow]]
    exact norm_div_real_add_sq_le ha hb hb (by positivity)
  rw [norm_mul]
  calc ‖(q : ℂ) ^ c‖ * ‖(b : ℂ) / ((a : ℂ) * ((p * q : ℕ+) : ℂ) ^ 2 + (b : ℂ))‖
    _ ≤ 1 * (b / (a * ((p : ℝ) ^ 2 * (q : ℝ) ^ 2))) :=
        mul_le_mul (norm_zpow_le_one hc q) hfrac (norm_nonneg _) zero_le_one
    _ = (b / a) * (‖(1 : ℂ) / (p : ℂ) ^ 2‖ * ‖(1 : ℂ) / (q : ℂ) ^ 2‖) := by
        simp only [norm_div, norm_one, norm_pow, Complex.norm_natCast]; ring

private lemma summable_triple_divisor_sq {c d : ℤ} (hc : c ≤ 0) (hd : d ≤ 0) {α β : ℝ}
    (hα : α ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun pm : (ℕ+ × ℕ+) × ℕ+ ↦
      (pm.1.2 : ℂ) ^ c * (divisorPowerSum d pm.2 / ((pm.1.1 * pm.1.2 : ℕ+) : ℂ) ^ (2 * N) *
        ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (pm.2 : ℂ) ^ 2 +
          (β : ℂ) ^ 2 * ((pm.1.1 * pm.1.2 : ℕ+) : ℂ) ^ 2)))) := by
  have h1 := summable_norm_one_div_pnat_pow (k := 2 * N) (by omega)
  have h11 := h1.mul_of_nonneg h1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hdom := (h11.mul_of_nonneg (summable_divisorPowerSum_div_pow hd (k := 2) (by decide))
    (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _)).mul_left (β ^ 2 / α ^ 2)
  refine Summable.of_norm_bounded hdom fun ⟨⟨p, q⟩, m⟩ ↦ ?_
  have hfrac : ‖(β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 +
      (β : ℂ) ^ 2 * ((p * q : ℕ+) : ℂ) ^ 2)‖ ≤ β ^ 2 / (α ^ 2 * (m : ℝ) ^ 2) := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_natCast] using norm_sq_div_add_sq_le hα
      (by positivity : (0 : ℝ) < (m : ℝ) ^ 2) (by positivity : (0 : ℝ) ≤ ((p * q : ℕ+) : ℝ) ^ 2)
  calc ‖(q : ℂ) ^ c * (divisorPowerSum d m / ((p * q : ℕ+) : ℂ) ^ (2 * N) * ((β : ℂ) ^ 2 /
        ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * ((p * q : ℕ+) : ℂ) ^ 2)))‖
    _ = ‖(q : ℂ) ^ c‖ * (‖divisorPowerSum d m‖ / ((p : ℝ) ^ (2 * N) * (q : ℝ) ^ (2 * N)) *
          ‖(β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 +
            (β : ℂ) ^ 2 * ((p * q : ℕ+) : ℂ) ^ 2)‖) := by
        rw [norm_mul, norm_mul, norm_div, norm_pow, PNat.mul_coe, Nat.cast_mul, norm_mul,
          Complex.norm_natCast, Complex.norm_natCast, mul_pow]
    _ ≤ 1 * (‖divisorPowerSum d m‖ / ((p : ℝ) ^ (2 * N) * (q : ℝ) ^ (2 * N)) *
          (β ^ 2 / (α ^ 2 * (m : ℝ) ^ 2))) :=
        mul_le_mul (norm_zpow_le_one hc q) (mul_le_mul_of_nonneg_left hfrac (by positivity))
          (by positivity) zero_le_one
    _ = (β ^ 2 / α ^ 2) * ((‖(1 : ℂ) / (p : ℂ) ^ (2 * N)‖ * ‖(1 : ℂ) / (q : ℂ) ^ (2 * N)‖) *
          ‖divisorPowerSum d m / (m : ℂ) ^ 2‖) := by
        simp only [norm_div, norm_one, norm_pow, Complex.norm_natCast]; ring

private lemma summable_double_divisor_sq {c d : ℤ} (hc : c ≤ 0) (hd : d ≤ 0) {α β : ℝ}
    (hα : α ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun mn : ℕ+ × ℕ+ ↦
      (divisorPowerSum c mn.2 * divisorPowerSum d mn.1 / (mn.2 : ℂ) ^ (2 * N)) *
        ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (mn.1 : ℂ) ^ 2 + (β : ℂ) ^ 2 * (mn.2 : ℂ) ^ 2))) := by
  have hbound := ((summable_divisorPowerSum_div_pow hd (k := 2) (by decide)).mul_of_nonneg
    (summable_divisorPowerSum_div_pow hc (k := 2 * N) (by omega))
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left (β ^ 2 / α ^ 2)
  refine Summable.of_norm_bounded hbound fun ⟨m, n⟩ ↦ ?_
  have hfrac : ‖(β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (n : ℂ) ^ 2)‖ ≤
      β ^ 2 / (α ^ 2 * (m : ℝ) ^ 2) := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_natCast] using norm_sq_div_add_sq_le hα
      (by positivity : (0 : ℝ) < (m : ℝ) ^ 2) (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
  calc ‖(divisorPowerSum c n * divisorPowerSum d m / (n : ℂ) ^ (2 * N)) *
        ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (n : ℂ) ^ 2))‖
    _ = ‖divisorPowerSum c n / (n : ℂ) ^ (2 * N)‖ * ‖divisorPowerSum d m‖ *
          ‖(β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (n : ℂ) ^ 2)‖ := by
        rw [norm_mul, show divisorPowerSum c n * divisorPowerSum d m / (n : ℂ) ^ (2 * N) =
            (divisorPowerSum c n / (n : ℂ) ^ (2 * N)) * divisorPowerSum d m by ring, norm_mul]
    _ ≤ ‖divisorPowerSum c n / (n : ℂ) ^ (2 * N)‖ * ‖divisorPowerSum d m‖ *
          (β ^ 2 / (α ^ 2 * (m : ℝ) ^ 2)) := by gcongr
    _ = (β ^ 2 / α ^ 2) * (‖divisorPowerSum d m / (m : ℂ) ^ 2‖ *
          ‖divisorPowerSum c n / (n : ℂ) ^ (2 * N)‖) := by
        rw [norm_div (divisorPowerSum d m), norm_pow, Complex.norm_natCast]; ring

private lemma double_sq_term_eq (c : ℤ) {α : ℝ} (hα : α ≠ 0) (k : ℕ) {sgn : ℂ}
    (hsgn0 : sgn ≠ 0) (p q : ℕ+) :
    (q : ℂ) ^ c / (sgn * ((p : ℂ) ^ 2 * (q : ℂ) ^ 2 / (α : ℂ) ^ 2)) ^ k =
      sgn⁻¹ ^ k * (α : ℂ) ^ (2 * k) *
        ((1 / (p : ℂ) ^ (2 * k)) * ((q : ℂ) ^ c / (q : ℂ) ^ (2 * k))) := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  rw [mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, one_div, inv_pow]
  field_simp [hαC, hsgn0]

private lemma summable_double_sq_norm {c : ℤ} (hc : c ≤ 0) {α : ℝ} (hα : α ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) (sgn : ℂ) (hsgn : ‖sgn‖ = 1) :
    Summable (fun pq : ℕ+ × ℕ+ ↦
      ‖(pq.2 : ℂ) ^ c / (sgn * ((pq.1 : ℂ) ^ 2 * (pq.2 : ℂ) ^ 2 / (α : ℂ) ^ 2)) ^ k‖) := by
  have hk2 : 1 < 2 * k := by omega
  have hprod := ((summable_norm_one_div_pnat_pow hk2).mul_left ‖(α : ℂ) ^ (2 * k)‖).mul_of_nonneg
    (summable_zpow_div_pnat_pow hc hk2) (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun _ ↦ norm_nonneg _)
  refine hprod.congr fun ⟨p, q⟩ ↦ ?_
  rw [double_sq_term_eq c hα k (norm_ne_zero_iff.mp (by rw [hsgn]; norm_num)) p q]
  simp only [norm_mul, norm_pow, norm_inv, hsgn, inv_one, one_pow, one_mul]; ring

private lemma dirichletSeries_double_sq_eval {c : ℤ} (hc : c ≤ 0) {α : ℝ} (hα : α ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (sgn : ℂ) (hsgn : ‖sgn‖ = 1) :
    dirichletSeries (fun pq : ℕ+ × ℕ+ ↦ sgn * ((pq.1 : ℂ) ^ 2 * (pq.2 : ℂ) ^ 2 / (α : ℂ) ^ 2))
        (fun pq ↦ (pq.2 : ℂ) ^ c) k =
      sgn⁻¹ ^ k * (α : ℂ) ^ (2 * k) * riemannZeta (2 * k) * riemannZeta (2 * k - c) := by
  have hk2 : 1 < 2 * k := by omega
  have hk2C : 1 < (((2 * k : ℕ) : ℂ)).re := by simpa using (Nat.one_lt_cast (α := ℝ)).mpr hk2
  have h1 := summable_norm_one_div_pnat_pow hk2
  have h2 := summable_zpow_div_pnat_pow hc hk2
  have hprod : Summable (fun pq : ℕ+ × ℕ+ ↦
      (1 / (pq.1 : ℂ) ^ (2 * k)) * ((pq.2 : ℂ) ^ c / (pq.2 : ℂ) ^ (2 * k))) :=
    Summable.of_norm_bounded (h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      fun ⟨p, q⟩ ↦ by rw [norm_mul]
  rw [dirichletSeries_apply,
    show (fun pq : ℕ+ × ℕ+ ↦
        (pq.2 : ℂ) ^ c / (sgn * ((pq.1 : ℂ) ^ 2 * (pq.2 : ℂ) ^ 2 / (α : ℂ) ^ 2)) ^ k) =
      fun pq ↦ sgn⁻¹ ^ k * (α : ℂ) ^ (2 * k) *
        ((1 / (pq.1 : ℂ) ^ (2 * k)) * ((pq.2 : ℂ) ^ c / (pq.2 : ℂ) ^ (2 * k))) from
      funext fun ⟨p, q⟩ ↦
        double_sq_term_eq c hα k (norm_ne_zero_iff.mp (by rw [hsgn]; norm_num)) p q,
    tsum_mul_left, ← h1.of_norm.tsum_mul_tsum h2.of_norm hprod,
    show (∑' n : ℕ+, (1 : ℂ) / (n : ℂ) ^ (2 * k)) = riemannZeta ((2 * k : ℕ) : ℂ) by
      simpa only [Complex.cpow_natCast] using tsum_one_div_pnat_cpow hk2C,
    tsum_zpow_div_pnat_pow hc hk2]
  push_cast; ring

private lemma zetaGenFun_double_sq_collapse {d : ℤ} (hd : d ≤ 0) {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (p q : ℕ+) (sgn : ℂ) (hsgn : sgn = 1 ∨ sgn = -1) :
    zetaGenFun (fun rs : ℕ+ × ℕ+ ↦ sgn * ((rs.1 : ℂ) ^ 2 * (rs.2 : ℂ) ^ 2 / (β : ℂ) ^ 2))
        (fun rs ↦ (rs.2 : ℂ) ^ d)
        (-sgn * ((p : ℂ) ^ 2 * (q : ℂ) ^ 2 / (α : ℂ) ^ 2)) =
      -∑' m : ℕ+, divisorPowerSum d m *
        ((β : ℂ) ^ 2 * (p : ℂ) ^ 2 * (q : ℂ) ^ 2 /
          ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (p : ℂ) ^ 2 * (q : ℂ) ^ 2)) := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn0 : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsum_rs := summable_zpow_mul_div_add_sq hd (sq_pos_of_ne_zero hα)
    (by positivity : 0 ≤ β ^ 2 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2)
  have hterm : (fun rs : ℕ+ × ℕ+ ↦ (rs.2 : ℂ) ^ d *
      ((-sgn * ((p : ℂ) ^ 2 * (q : ℂ) ^ 2 / (α : ℂ) ^ 2)) /
        (sgn * ((rs.1 : ℂ) ^ 2 * (rs.2 : ℂ) ^ 2 / (β : ℂ) ^ 2) -
          (-sgn * ((p : ℂ) ^ 2 * (q : ℂ) ^ 2 / (α : ℂ) ^ 2))))) =
      fun rs ↦ -((rs.2 : ℂ) ^ d * (↑(β ^ 2 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2) /
        ((α : ℂ) ^ 2 * ((rs.1 * rs.2 : ℕ+) : ℂ) ^ 2 +
          ↑(β ^ 2 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2)))) := by
    ext ⟨r, s⟩
    have hden1 : sgn * ((r : ℂ) ^ 2 * (s : ℂ) ^ 2 / (β : ℂ) ^ 2) -
        (-sgn * ((p : ℂ) ^ 2 * (q : ℂ) ^ 2 / (α : ℂ) ^ 2)) ≠ 0 := by
      rw [show sgn * ((r : ℂ) ^ 2 * (s : ℂ) ^ 2 / (β : ℂ) ^ 2) -
          (-sgn * ((p : ℂ) ^ 2 * (q : ℂ) ^ 2 / (α : ℂ) ^ 2)) =
          sgn * ↑((r : ℝ) ^ 2 * (s : ℝ) ^ 2 / β ^ 2 + (p : ℝ) ^ 2 * (q : ℝ) ^ 2 / α ^ 2) by
        push_cast; ring]
      exact mul_ne_zero hsgn0 (Complex.ofReal_ne_zero.mpr (by positivity))
    have hden2 : (α : ℂ) ^ 2 * ((r * s : ℕ+) : ℂ) ^ 2 +
        ↑(β ^ 2 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2) ≠ 0 := by
      rw [show ((α : ℂ) ^ 2 * ((r * s : ℕ+) : ℂ) ^ 2 + ↑(β ^ 2 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2)) =
          ↑(α ^ 2 * ((r * s : ℕ+) : ℝ) ^ 2 + β ^ 2 * (p : ℝ) ^ 2 * (q : ℝ) ^ 2) by
        push_cast; ring, Complex.ofReal_ne_zero]; positivity
    simp only [PNat.mul_coe, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast] at hden2 ⊢
    field_simp [hαC, hβC, hden1, hden2]; ring
  rw [zetaGenFun_apply, hterm, tsum_neg, neg_inj]
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast] using
    tsum_zpow_mul_collapse (f := fun m : ℕ+ ↦ ((β : ℂ) ^ 2 * (p : ℂ) ^ 2 * (q : ℂ) ^ 2 /
      ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (p : ℂ) ^ 2 * (q : ℂ) ^ 2))) d (by
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast] using hsum_rs)

private lemma dirichletSeries_double_sq_zetaGenFun {c d : ℤ} (hc : c ≤ 0) (hd : d ≤ 0)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (sgn : ℂ) (hsgn : sgn = 1 ∨ sgn = -1) :
    dirichletSeries
        (fun pq : ℕ+ × ℕ+ ↦ sgn * ((pq.1 : ℂ) ^ 2 * (pq.2 : ℂ) ^ 2 / (α : ℂ) ^ 2))
        (fun pq ↦ (pq.2 : ℂ) ^ c * zetaGenFun
          (fun rs : ℕ+ × ℕ+ ↦ -sgn * ((rs.1 : ℂ) ^ 2 * (rs.2 : ℂ) ^ 2 / (β : ℂ) ^ 2))
          (fun rs ↦ (rs.2 : ℂ) ^ d)
          (sgn * ((pq.1 : ℂ) ^ 2 * (pq.2 : ℂ) ^ 2 / (α : ℂ) ^ 2))) (N + 1) =
      -(sgn ^ (N + 1) * (α : ℂ) ^ (2 * N + 2)) * ∑' m : ℕ+, ∑' n : ℕ+,
        (divisorPowerSum c n * divisorPowerSum d m / (n : ℂ) ^ (2 * N)) *
          ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (n : ℂ) ^ 2)) := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  have hsgn_neg : -sgn = 1 ∨ -sgn = -1 := by
    rcases hsgn with rfl | rfl <;> [right; left] <;> norm_num
  have hsgn_inv : (sgn ^ (N + 1))⁻¹ = sgn ^ (N + 1) := inv_eq_of_mul_eq_one_left (by
    rcases hsgn with rfl | rfl
    · simp
    · rw [← pow_add, ← two_mul, pow_mul]; norm_num)
  have hexpand : (fun pq : ℕ+ × ℕ+ ↦ (pq.2 : ℂ) ^ c * zetaGenFun
      (fun rs : ℕ+ × ℕ+ ↦ -sgn * ((rs.1 : ℂ) ^ 2 * (rs.2 : ℂ) ^ 2 / (β : ℂ) ^ 2))
      (fun rs ↦ (rs.2 : ℂ) ^ d)
      (sgn * ((pq.1 : ℂ) ^ 2 * (pq.2 : ℂ) ^ 2 / (α : ℂ) ^ 2)) /
      (sgn * ((pq.1 : ℂ) ^ 2 * (pq.2 : ℂ) ^ 2 / (α : ℂ) ^ 2)) ^ (N + 1)) =
      fun pq ↦ -(sgn ^ (N + 1) * (α : ℂ) ^ (2 * N + 2)) *
        ∑' m : ℕ+, (pq.2 : ℂ) ^ c * (divisorPowerSum d m / ((pq.1 * pq.2 : ℕ+) : ℂ) ^ (2 * N) *
          ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 +
            (β : ℂ) ^ 2 * ((pq.1 * pq.2 : ℕ+) : ℂ) ^ 2))) := by
    ext ⟨p, q⟩
    have hzeta := zetaGenFun_double_sq_collapse hd hα hβ p q (-sgn) hsgn_neg
    simp only [neg_neg] at hzeta
    have hxp : (sgn * ((p : ℂ) ^ 2 * (q : ℂ) ^ 2 / (α : ℂ) ^ 2)) ^ (N + 1) =
        sgn ^ (N + 1) * ((p : ℂ) ^ (2 * N + 2) * (q : ℂ) ^ (2 * N + 2)) /
          (α : ℂ) ^ (2 * N + 2) := by
      rw [mul_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        show 2 * (N + 1) = 2 * N + 2 by ring]; ring
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.ne_zero
    have hP0 : (p : ℂ) ^ (2 * N + 2) * (q : ℂ) ^ (2 * N + 2) ≠ 0 := by positivity
    have hinner : ∑' m : ℕ+, divisorPowerSum d m * ((β : ℂ) ^ 2 * (p : ℂ) ^ 2 * (q : ℂ) ^ 2 /
          ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (p : ℂ) ^ 2 * (q : ℂ) ^ 2)) =
        ((p : ℂ) ^ (2 * N + 2) * (q : ℂ) ^ (2 * N + 2)) *
          ∑' m : ℕ+, divisorPowerSum d m / ((p * q : ℕ+) : ℂ) ^ (2 * N) * ((β : ℂ) ^ 2 /
            ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * ((p * q : ℕ+) : ℂ) ^ 2)) := by
      rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
      simp only [PNat.mul_coe, Nat.cast_mul, mul_pow]
      set dm := divisorPowerSum d m
      set D := (α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * ((p : ℂ) ^ 2 * (q : ℂ) ^ 2)
      have hpqn : (p : ℂ) ^ (2 * N) * (q : ℂ) ^ (2 * N) ≠ 0 := by positivity
      rw [show (α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (p : ℂ) ^ 2 * (q : ℂ) ^ 2 = D by
          dsimp [D]; ring,
        show (p : ℂ) ^ (2 * N + 2) * (q : ℂ) ^ (2 * N + 2) =
          ((p : ℂ) ^ (2 * N) * (q : ℂ) ^ (2 * N)) * ((p : ℂ) ^ 2 * (q : ℂ) ^ 2) by
          rw [pow_add, pow_add]; ring]
      calc dm * ((β : ℂ) ^ 2 * (p : ℂ) ^ 2 * (q : ℂ) ^ 2 / D)
        _ = (dm * ((p : ℂ) ^ 2 * (q : ℂ) ^ 2)) * ((β : ℂ) ^ 2 / D) := by ring
        _ = ((p : ℂ) ^ (2 * N) * (q : ℂ) ^ (2 * N) * ((p : ℂ) ^ 2 * (q : ℂ) ^ 2)) *
              (dm / ((p : ℂ) ^ (2 * N) * (q : ℂ) ^ (2 * N)) * ((β : ℂ) ^ 2 / D)) := by
            field_simp [hpqn]
    rw [hzeta, hxp, hinner]; conv_rhs => rw [tsum_mul_left]
    have halg (qc P T s αp : ℂ) (hP : P ≠ 0) (hαp : αp ≠ 0) (hs : s⁻¹ = s) :
        qc * -(P * T) / (s * P / αp) = -(s * αp) * (qc * T) := by
      rw [div_eq_mul_inv, inv_div, mul_div_assoc', mul_comm s P, div_eq_mul_inv, mul_inv, hs]
      field_simp [hP, hαp]
    exact halg _ _ _ _ _ hP0 (pow_ne_zero _ hαC) hsgn_inv
  let G : ℕ+ → ℕ+ → ℂ := fun m n ↦ divisorPowerSum d m / (n : ℂ) ^ (2 * N) *
    ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (n : ℂ) ^ 2))
  let F : ℕ+ → ℕ+ × ℕ+ → ℂ := fun m pq ↦ (pq.2 : ℂ) ^ c * G m (pq.1 * pq.2)
  have hF : Summable (Function.uncurry F) :=
    (summable_triple_divisor_sq (β := β) hc hd hα hN).prod_symm
  have hcomm : (∑' pq : ℕ+ × ℕ+, ∑' m : ℕ+, F m pq) = ∑' m : ℕ+, ∑' pq : ℕ+ × ℕ+, F m pq :=
    Summable.tsum_comm (f := F) hF
  rw [dirichletSeries_apply, hexpand, tsum_mul_left,
    show (∑' pq : ℕ+ × ℕ+, ∑' m : ℕ+, (pq.2 : ℂ) ^ c * (divisorPowerSum d m /
      ((pq.1 * pq.2 : ℕ+) : ℂ) ^ (2 * N) * ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 +
        (β : ℂ) ^ 2 * ((pq.1 * pq.2 : ℕ+) : ℂ) ^ 2)))) =
      ∑' pq : ℕ+ × ℕ+, ∑' m : ℕ+, F m pq from rfl, hcomm]
  congr 1; refine tsum_congr fun m ↦ ?_
  rw [show (∑' pq : ℕ+ × ℕ+, F m pq) = ∑' pq : ℕ+ × ℕ+, (pq.2 : ℂ) ^ c * G m (pq.1 * pq.2)
      from rfl,
    tsum_zpow_mul_collapse (f := G m) c (hF.prod_factor m)]
  exact tsum_congr fun n ↦ by dsimp [G]; ring

/-- Shifted divisor-zeta convolution identity (repaired Corollary 3.6 with `c, d ≤ 0` and
`α, β ≠ 0`). -/
theorem shifted_zeta_divisor_convolution {c d : ℤ} (hc : c ≤ 0) (hd : d ≤ 0)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (2 * k) * (β : ℂ) ^ (2 * N + 2 - 2 * k) *
        riemannZeta (2 * k) * riemannZeta (2 * k - c) *
        riemannZeta (2 * N + 2 - 2 * k) * riemannZeta (2 * N + 2 - 2 * k - d) =
      -(-(α : ℂ) ^ 2) ^ (N + 1) * ∑' m : ℕ+, ∑' n : ℕ+,
        (divisorPowerSum c n * divisorPowerSum d m / (n : ℂ) ^ (2 * N)) *
          ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (n : ℂ) ^ 2)) -
      (β : ℂ) ^ (2 * N + 2) * ∑' m : ℕ+, ∑' n : ℕ+,
        (divisorPowerSum c n * divisorPowerSum d m / (m : ℂ) ^ (2 * N)) *
          ((α : ℂ) ^ 2 / ((β : ℂ) ^ 2 * (n : ℂ) ^ 2 + (α : ℂ) ^ 2 * (m : ℂ) ^ 2)) := by
  let x : ℕ+ × ℕ+ → ℂ := fun pq ↦ (-1 : ℂ) * ((pq.1 : ℂ) ^ 2 * (pq.2 : ℂ) ^ 2 / (α : ℂ) ^ 2)
  let y : ℕ+ × ℕ+ → ℂ := fun rs ↦ (rs.1 : ℂ) ^ 2 * (rs.2 : ℂ) ^ 2 / (β : ℂ) ^ 2
  let a : ℕ+ × ℕ+ → ℂ := fun pq ↦ (pq.2 : ℂ) ^ c
  let b : ℕ+ × ℕ+ → ℂ := fun rs ↦ (rs.2 : ℂ) ^ d
  have hxr : ∀ p : ℕ+ × ℕ+, x p = ↑(-((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 / α ^ 2)) :=
    fun _ ↦ by simp [x]
  have hyr : ∀ q : ℕ+ × ℕ+, y q = ↑((q.1 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 / β ^ 2) := fun _ ↦ by simp [y]
  have hxn : ∀ p : ℕ+ × ℕ+, -((p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 / α ^ 2) < 0 := fun p ↦ by
    have : 0 < (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 / α ^ 2 := by positivity
    linarith
  have hyp : ∀ q : ℕ+ × ℕ+, 0 < (q.1 : ℝ) ^ 2 * (q.2 : ℝ) ^ 2 / β ^ 2 := fun _ ↦ by positivity
  have hmain := dirichletConv_tsum_two_of_bound x a y b hN 1 1 zero_le_one zero_le_one
    (fun p ↦ by rw [hxr]; exact Complex.ofReal_ne_zero.mpr (hxn p).ne)
    (fun q ↦ by rw [hyr]; exact Complex.ofReal_ne_zero.mpr (hyp q).ne')
    (fun p q ↦ by rw [hxr, hyr, ne_eq, Complex.ofReal_inj]; exact ((hxn p).trans (hyp q)).ne)
    (fun k hk ↦ summable_double_sq_norm hc hα (Finset.mem_Icc.mp hk).1 (-1 : ℂ) (by norm_num))
    (fun k hk ↦ by simpa only [y, one_mul] using
      summable_double_sq_norm hd hβ (Finset.mem_Icc.mp hk).1 (1 : ℂ) (by norm_num))
    (fun p q ↦ by
      rw [one_mul, hxr, hyr, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonpos (hxn p).le, Real.norm_of_nonpos (by linarith [hxn p, hyp q])]
      linarith [hyp q])
    (fun p q ↦ by
      rw [one_mul, hxr, hyr, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hyp q).le, Real.norm_of_nonneg (by linarith [hxn p, hyp q])]
      linarith [hxn p])
  have hlhs : dirichletConv (dirichletSeries x a) (dirichletSeries y b) N =
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (2 * k) * (β : ℂ) ^ (2 * N + 2 - 2 * k) *
        riemannZeta (2 * k) * riemannZeta (2 * k - c) *
        riemannZeta (2 * N + 2 - 2 * k) * riemannZeta (2 * N + 2 - 2 * k - d) := by
    rw [dirichletConv_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    have hdx := dirichletSeries_double_sq_eval hc hα hk'.1 (-1 : ℂ) (by norm_num)
    have hdy :=
      dirichletSeries_double_sq_eval hd hβ (by omega : 1 ≤ N + 1 - k) (1 : ℂ) (by norm_num)
    simp only [show (-1 : ℂ)⁻¹ = -1 by norm_num, inv_one, one_pow, one_mul] at hdx hdy
    dsimp [x, y, a, b]; rw [hdx, hdy]
    have hcast : ((N + 1 - k : ℕ) : ℂ) = (N : ℂ) + 1 - (k : ℂ) := by
      rw [Nat.cast_sub (by omega : k ≤ N + 1)]; push_cast; ring
    rw [show 2 * (N + 1 - k) = 2 * N + 2 - 2 * k by omega, hcast,
      show 2 * ((N : ℂ) + 1 - (k : ℂ)) = 2 * (N : ℂ) + 2 - 2 * (k : ℂ) by ring]; ring
  have hterm1 : dirichletSeries x (fun p ↦ a p * zetaGenFun y b (x p)) (N + 1) =
      -(-(α : ℂ) ^ 2) ^ (N + 1) * ∑' m : ℕ+, ∑' n : ℕ+,
        (divisorPowerSum c n * divisorPowerSum d m / (n : ℂ) ^ (2 * N)) *
          ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (n : ℂ) ^ 2)) := by
    have h1 := dirichletSeries_double_sq_zetaGenFun hc hd hα hβ hN (-1 : ℂ) (Or.inr rfl)
    have hpow : (-(α : ℂ) ^ 2) ^ (N + 1) = (-1 : ℂ) ^ (N + 1) * (α : ℂ) ^ (2 * N + 2) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, show 2 * (N + 1) = 2 * N + 2 by ring]
    simp only [neg_neg] at h1; simpa [x, y, a, b, hpow] using h1
  have hterm2 : dirichletSeries y (fun q ↦ b q * zetaGenFun x a (y q)) (N + 1) =
      -(β : ℂ) ^ (2 * N + 2) * ∑' m : ℕ+, ∑' n : ℕ+,
        (divisorPowerSum c n * divisorPowerSum d m / (m : ℂ) ^ (2 * N)) *
          ((α : ℂ) ^ 2 / ((β : ℂ) ^ 2 * (n : ℂ) ^ 2 + (α : ℂ) ^ 2 * (m : ℂ) ^ 2)) := by
    have h2 := dirichletSeries_double_sq_zetaGenFun hd hc hβ hα hN (1 : ℂ) (Or.inl rfl)
    simp only [one_pow, one_mul] at h2
    change dirichletSeries (fun rs : ℕ+ × ℕ+ ↦ (rs.1 : ℂ) ^ 2 * (rs.2 : ℂ) ^ 2 / (β : ℂ) ^ 2)
        (fun rs ↦ (rs.2 : ℂ) ^ d * zetaGenFun
          (fun pq : ℕ+ × ℕ+ ↦ -1 * ((pq.1 : ℂ) ^ 2 * (pq.2 : ℂ) ^ 2 / (α : ℂ) ^ 2))
          (fun pq ↦ (pq.2 : ℂ) ^ c) ((rs.1 : ℂ) ^ 2 * (rs.2 : ℂ) ^ 2 / (β : ℂ) ^ 2)) (N + 1) = _
    rw [h2, Summable.tsum_comm (summable_double_divisor_sq hd hc hβ hN).prod_symm]
    congr 1; exact tsum_congr fun m ↦ tsum_congr fun n ↦ by ring
  rw [hlhs, hterm1, hterm2] at hmain; rw [hmain]; ring

/-- Zeta-squared convolution identity (Corollary 3.5). -/
theorem zeta_sq_convolution {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (2 * k) * (β : ℂ) ^ (2 * N + 2 - 2 * k) *
        (riemannZeta (2 * k)) ^ 2 * (riemannZeta (2 * N + 2 - 2 * k)) ^ 2 =
      -((β : ℂ) ^ 2) ^ (N + 1) * ∑' m : ℕ+, ∑' n : ℕ+,
        ((ArithmeticFunction.sigma 0 n : ℂ) * (ArithmeticFunction.sigma 0 m : ℂ) /
            (m : ℂ) ^ (2 * N)) *
          ((α : ℂ) ^ 2 / ((β : ℂ) ^ 2 * (n : ℂ) ^ 2 + (α : ℂ) ^ 2 * (m : ℂ) ^ 2)) -
      (-(α : ℂ) ^ 2) ^ (N + 1) * ∑' m : ℕ+, ∑' n : ℕ+,
        ((ArithmeticFunction.sigma 0 n : ℂ) * (ArithmeticFunction.sigma 0 m : ℂ) /
            (n : ℂ) ^ (2 * N)) *
          ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (n : ℂ) ^ 2)) := by
  have h := shifted_zeta_divisor_convolution (c := 0) (d := 0) le_rfl le_rfl hα.ne' hβ.ne' hN
  simp only [Int.cast_zero, sub_zero, divisorPowerSum_zero] at h
  have hlhs :
      (∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (2 * k) * (β : ℂ) ^ (2 * N + 2 - 2 * k) *
        (riemannZeta (2 * k)) ^ 2 * (riemannZeta (2 * N + 2 - 2 * k)) ^ 2) =
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (2 * k) * (β : ℂ) ^ (2 * N + 2 - 2 * k) *
        riemannZeta (2 * k) * riemannZeta (2 * k) *
        riemannZeta (2 * N + 2 - 2 * k) * riemannZeta (2 * N + 2 - 2 * k) :=
    Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, h, show ((β : ℂ) ^ 2) ^ (N + 1) = (β : ℂ) ^ (2 * N + 2) by
    rw [← pow_mul, mul_add, mul_one]]; ring

/-! ### Koshliakov kernel and Dixit-Gupta equivalence -/

/-- The Koshliakov kernel
`Ω(x) = -γ - (1/2) * log x - 1 / (4 * π * x) + (x / π) * ∑' j : ℕ+, σ_0(j) / (x^2 + j^2)`. -/
noncomputable def koshliakovOmega (x : ℝ) : ℝ :=
  -Real.eulerMascheroniConstant - (1 / 2) * Real.log x - 1 / (4 * Real.pi * x) +
    (x / Real.pi) * ∑' j : ℕ+, (ArithmeticFunction.sigma 0 j : ℝ) / (x ^ 2 + (j : ℝ) ^ 2)

/-- Unfolding lemma for `koshliakovOmega`. -/
theorem koshliakovOmega_def : koshliakovOmega = fun x ↦ -Real.eulerMascheroniConstant -
    (1 / 2) * Real.log x - 1 / (4 * Real.pi * x) +
    (x / Real.pi) * ∑' j : ℕ+, (ArithmeticFunction.sigma 0 j : ℝ) / (x ^ 2 + (j : ℝ) ^ 2) := by
  rfl

/-- Evaluation lemma for `koshliakovOmega`. -/
@[simp, grind =]
theorem koshliakovOmega_apply (x : ℝ) :
    koshliakovOmega x = -Real.eulerMascheroniConstant - (1 / 2) * Real.log x -
      1 / (4 * Real.pi * x) +
      (x / Real.pi) * ∑' j : ℕ+, (ArithmeticFunction.sigma 0 j : ℝ) / (x ^ 2 + (j : ℝ) ^ 2) := by
  rfl

/-- Dirichlet series of the divisor-count function:
`∑' n : ℕ+, (σ_0 n : ℂ) / n^s = (riemannZeta s)^2` for `1 < s.re`. -/
theorem tsum_sigma_zero_div_cpow_eq_riemannZeta_sq {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ+, (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ s) = riemannZeta s ^ 2 := by
  let f : ℕ → ℂ := fun n ↦ (ArithmeticFunction.sigma 0 n : ℂ)
  have hsum := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (abscissa_sigma_zero_le_one.trans_lt (by exact_mod_cast hs))
  rw [← lseries_sigma_zero_eq hs, LSeries,
    ← tsum_pnat_eq_tsum_nat_of_zero (LSeries.term_zero f s) hsum]
  exact tsum_congr fun n ↦ (LSeries.term_of_ne_zero n.ne_zero f s).symm

/-- Log-weighted Dirichlet series of the divisor-count function:
`∑' n : ℕ+, (σ_0 n : ℂ) * Real.log n / n^s = -2 * riemannZeta s * deriv riemannZeta s`
for `1 < s.re`. -/
theorem tsum_sigma_zero_mul_log_div_cpow {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ+, (ArithmeticFunction.sigma 0 n : ℂ) * (Real.log n : ℂ) / (n : ℂ) ^ s) =
      -2 * riemannZeta s * deriv riemannZeta s := by
  let f : ℕ → ℂ := fun n ↦ (ArithmeticFunction.sigma 0 n : ℂ)
  have hab_f : LSeries.abscissaOfAbsConv f < s.re :=
    abscissa_sigma_zero_le_one.trans_lt (by exact_mod_cast hs)
  have hev : LSeries f =ᶠ[nhds s] fun z ↦ riemannZeta z ^ 2 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs]
      with z hz using lseries_sigma_zero_eq hz
  have hs_ne : s ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hs; exact lt_irrefl _ hs
  have hderiv_zeta :
      deriv (fun z ↦ riemannZeta z ^ 2) s = 2 * riemannZeta s * deriv riemannZeta s := by
    have hd : HasDerivAt (fun z ↦ riemannZeta z ^ 2)
        ((2 : ℕ) * riemannZeta s ^ (2 - 1) * deriv riemannZeta s) s :=
      (differentiableAt_riemannZeta hs_ne).hasDerivAt.fun_pow 2
    simpa [pow_one, mul_assoc, mul_comm, mul_left_comm] using hd.deriv
  have hderiv_eq : -LSeries (LSeries.logMul f) s = 2 * riemannZeta s * deriv riemannZeta s := by
    rw [← LSeries_deriv hab_f, hev.deriv_eq, hderiv_zeta]
  have htsum : LSeries (LSeries.logMul f) s =
      ∑' n : ℕ+, (ArithmeticFunction.sigma 0 n : ℂ) * (Real.log n : ℂ) / (n : ℂ) ^ s := by
    rw [LSeries, ← tsum_pnat_eq_tsum_nat_of_zero (LSeries.term_zero _ s)
      (LSeriesSummable_logMul_of_lt_re hab_f)]
    refine tsum_congr fun n ↦ ?_
    rw [LSeries.term_of_ne_zero n.ne_zero]; dsimp [LSeries.logMul, f]
    rw [← Complex.natCast_log, mul_comm]
  rw [← htsum, ← neg_neg (LSeries (LSeries.logMul f) s), hderiv_eq]; ring

private lemma summable_sigma_zero_mul_real_log_div_pow {k : ℕ} (hk : 1 < k) :
    Summable (fun n : ℕ+ ↦ (ArithmeticFunction.sigma 0 n : ℝ) * Real.log n / (n : ℝ) ^ k) := by
  let f : ℕ → ℂ := fun n ↦ (ArithmeticFunction.sigma 0 n : ℂ)
  have hab_f : LSeries.abscissaOfAbsConv f < ((k : ℂ)).re :=
    abscissa_sigma_zero_le_one.trans_lt (by simpa using hk)
  refine (Complex.reCLM.summable
    (summable_pnat_of_nat (LSeriesSummable_logMul_of_lt_re hab_f))).congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero n.ne_zero]; dsimp [LSeries.logMul, f]
  rw [← Complex.natCast_log, Complex.cpow_natCast,
    show ((Real.log (n : ℝ) : ℂ) * (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ k) =
      ↑((ArithmeticFunction.sigma 0 n : ℝ) * Real.log n / (n : ℝ) ^ k) by
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_natCast]; ring, Complex.ofReal_re]

private lemma koshliakov_half_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hpi : α * β = Real.pi ^ 2) {N : ℕ} (hN : 1 ≤ N) :
    (riemannZeta (2 * N + 1)) ^ 2 *
        ((Real.eulerMascheroniConstant : ℂ) + (Real.log (α / Real.pi) : ℂ) -
          deriv riemannZeta (2 * N + 1) / riemannZeta (2 * N + 1)) +
      ∑' n : ℕ+, (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 * N + 1) *
        (koshliakovOmega (α ^ 2 * n / Real.pi ^ 2) : ℂ) =
    -(Real.pi : ℂ) / (4 * (α : ℂ) ^ 2) * (riemannZeta (2 * N + 2)) ^ 2 +
      (Real.pi : ℂ) * ∑' n : ℕ+, ∑' j : ℕ+,
        ((ArithmeticFunction.sigma 0 n : ℂ) * (ArithmeticFunction.sigma 0 j : ℂ) /
          (n : ℂ) ^ (2 * N)) *
          (1 / ((β : ℂ) ^ 2 * (j : ℂ) ^ 2 + (α : ℂ) ^ 2 * (n : ℂ) ^ 2)) := by
  have hs : 1 < ((2 * N + 1 : ℕ) : ℂ).re := by
    simpa using (Nat.one_lt_cast (α := ℝ)).mpr (by omega : 1 < 2 * N + 1)
  have hsigma_pow : ∀ m : ℕ, 1 < m →
      Summable (fun n : ℕ+ ↦ (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ m) ∧
      (∑' n : ℕ+, (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ m) = riemannZeta m ^ 2 :=
    fun m hm ↦ ⟨by simpa [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.summable (summable_sigma_zero_div_pow hm),
      by
        have hmc : 1 < ((m : ℂ)).re := by simpa using (Nat.one_lt_cast (α := ℝ)).mpr hm
        simpa only [Complex.cpow_natCast] using tsum_sigma_zero_div_cpow_eq_riemannZeta_sq hmc⟩
  have ⟨hsum_sig1, hzeta1⟩ := hsigma_pow (2 * N + 1) (by omega)
  have ⟨hsum_sig2, hzeta2⟩ := hsigma_pow (2 * N + 2) (by omega)
  have hcast1 : ((2 * N + 1 : ℕ) : ℂ) = 2 * (N : ℂ) + 1 := by push_cast; ring
  have hcast2 : ((2 * N + 2 : ℕ) : ℂ) = 2 * (N : ℂ) + 2 := by push_cast; ring
  rw [hcast1] at hzeta1; rw [hcast2] at hzeta2
  have hzeta_ne : riemannZeta (2 * N + 1) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by simpa [hcast1] using hs)
  have hsum_log : Summable (fun n : ℕ+ ↦
      (ArithmeticFunction.sigma 0 n : ℂ) * (Real.log n : ℂ) / (n : ℂ) ^ (2 * N + 1)) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.summable
      (summable_sigma_zero_mul_real_log_div_pow (k := 2 * N + 1) (by omega))
  have hzeta_log : (∑' n : ℕ+,
      (ArithmeticFunction.sigma 0 n : ℂ) * (Real.log n : ℂ) / (n : ℂ) ^ (2 * N + 1)) =
      -2 * riemannZeta (2 * N + 1) * deriv riemannZeta (2 * N + 1) := by
    have h := tsum_sigma_zero_mul_log_div_cpow hs
    simp_rw [Complex.cpow_natCast] at h; rwa [hcast1] at h
  let κ : ℂ := (Real.eulerMascheroniConstant : ℂ) + (Real.log (α / Real.pi) : ℂ)
  let A : ℕ+ → ℂ := fun n ↦ (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 * N + 1) *
    (κ + (1 / 2 : ℂ) * (Real.log n : ℂ))
  let B : ℕ+ → ℂ := fun n ↦ (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 * N + 1) *
    (koshliakovOmega (α ^ 2 * n / Real.pi ^ 2) : ℂ)
  let C : ℕ+ → ℂ := fun n ↦ -(Real.pi : ℂ) / (4 * (α : ℂ) ^ 2) *
      ((ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 * N + 2)) +
    (Real.pi : ℂ) * ∑' j : ℕ+,
      ((ArithmeticFunction.sigma 0 n : ℂ) * (ArithmeticFunction.sigma 0 j : ℂ) /
        (n : ℂ) ^ (2 * N)) * (1 / ((β : ℂ) ^ 2 * (j : ℂ) ^ 2 + (α : ℂ) ^ 2 * (n : ℂ) ^ 2))
  have hsum_A : Summable A :=
    ((hsum_sig1.mul_right κ).add (hsum_log.mul_left (1 / 2 : ℂ))).congr fun n ↦ by dsimp [A]; ring
  have htsum_A : ∑' n : ℕ+, A n = (riemannZeta (2 * N + 1)) ^ 2 *
      (κ - deriv riemannZeta (2 * N + 1) / riemannZeta (2 * N + 1)) := by
    rw [show A = fun n : ℕ+ ↦ ((ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 * N + 1)) * κ +
          (1 / 2 : ℂ) *
            ((ArithmeticFunction.sigma 0 n : ℂ) * (Real.log n : ℂ) / (n : ℂ) ^ (2 * N + 1)) from
        funext fun n ↦ by dsimp [A]; ring,
      (hsum_sig1.mul_right κ).tsum_add (hsum_log.mul_left (1 / 2 : ℂ)),
      tsum_mul_right, tsum_mul_left, hzeta1, hzeta_log]
    field_simp [hzeta_ne]; ring
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hpi4 : (Real.pi : ℂ) ^ 4 = (α : ℂ) ^ 2 * (β : ℂ) ^ 2 := by
    exact_mod_cast (by calc Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 := by ring
      _ = (α * β) ^ 2 := by rw [hpi]
      _ = α ^ 2 * β ^ 2 := by ring)
  have hsum_double : Summable (fun nj : ℕ+ × ℕ+ ↦
      ((ArithmeticFunction.sigma 0 nj.1 : ℂ) * (ArithmeticFunction.sigma 0 nj.2 : ℂ) /
        (nj.1 : ℂ) ^ (2 * N)) *
        (1 / ((β : ℂ) ^ 2 * (nj.2 : ℂ) ^ 2 + (α : ℂ) ^ 2 * (nj.1 : ℂ) ^ 2))) := by
    have hbound := ((summable_sigma_zero_div_pow (k := 2 * N) (by omega)).mul_of_nonneg
      (summable_sigma_zero_div_pow (k := 2) (by decide))
      (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left (1 / β ^ 2)
    refine Summable.of_norm_bounded hbound fun ⟨n, j⟩ ↦ ?_
    have hfrac : ‖(1 : ℂ) / ((β : ℂ) ^ 2 * (j : ℂ) ^ 2 + (α : ℂ) ^ 2 * (n : ℂ) ^ 2)‖ ≤
        1 / (β ^ 2 * (j : ℝ) ^ 2) := by
      simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
        Complex.ofReal_one] using norm_div_real_add_sq_le (sq_pos_of_ne_zero hβ.ne') zero_le_one
          (by positivity : (0 : ℝ) ≤ α ^ 2 * (n : ℝ) ^ 2) (by positivity : (0 : ℝ) < (j : ℝ) ^ 2)
    rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, Complex.norm_natCast]
    calc (ArithmeticFunction.sigma 0 n : ℝ) * (ArithmeticFunction.sigma 0 j : ℝ) /
          (n : ℝ) ^ (2 * N) *
          ‖(1 : ℂ) / ((β : ℂ) ^ 2 * (j : ℂ) ^ 2 + (α : ℂ) ^ 2 * (n : ℂ) ^ 2)‖
      _ ≤ (ArithmeticFunction.sigma 0 n : ℝ) * (ArithmeticFunction.sigma 0 j : ℝ) /
            (n : ℝ) ^ (2 * N) * (1 / (β ^ 2 * (j : ℝ) ^ 2)) := by gcongr
      _ = (1 / β ^ 2) * (((ArithmeticFunction.sigma 0 n : ℝ) / (n : ℝ) ^ (2 * N)) *
            ((ArithmeticFunction.sigma 0 j : ℝ) / (j : ℝ) ^ 2)) := by ring
  have hsum_C : Summable C :=
    (hsum_sig2.mul_left _).add ((summable_tsum_fst_of_norm hsum_double.norm).mul_left _)
  have hpt : ∀ n : ℕ+, A n + B n = C n := fun n ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    let u : ℝ := α ^ 2 * n / Real.pi ^ 2
    have huC : (u : ℂ) = (α : ℂ) ^ 2 * (n : ℂ) / (Real.pi : ℂ) ^ 2 := by
      simp [u, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hlog : Real.log u = 2 * Real.log (α / Real.pi) + Real.log n := by
      rw [show u = (α / Real.pi) ^ 2 * (n : ℝ) by dsimp [u]; ring,
        Real.log_mul (by positivity) hn_pos.ne', Real.log_pow]
      push_cast; ring
    have hsum_j := summable_sigma_zero_div_add_sq u
    have hsum_jC : Summable (fun j : ℕ+ ↦
        (ArithmeticFunction.sigma 0 j : ℂ) / ((u : ℂ) ^ 2 + (j : ℂ) ^ 2)) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.summable hsum_j
    have hcast_sum : ((∑' j : ℕ+, (ArithmeticFunction.sigma 0 j : ℝ) /
          (u ^ 2 + (j : ℝ) ^ 2) : ℝ) : ℂ) =
        ∑' j : ℕ+, (ArithmeticFunction.sigma 0 j : ℂ) / ((u : ℂ) ^ 2 + (j : ℂ) ^ 2) := by
      simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.map_tsum hsum_j
    have hfactor :
        (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 * N + 1) *
          ((u : ℂ) / (Real.pi : ℂ) *
            ∑' j : ℕ+, (ArithmeticFunction.sigma 0 j : ℂ) / ((u : ℂ) ^ 2 + (j : ℂ) ^ 2)) =
        (Real.pi : ℂ) * ∑' j : ℕ+,
          ((ArithmeticFunction.sigma 0 n : ℂ) * (ArithmeticFunction.sigma 0 j : ℂ) /
            (n : ℂ) ^ (2 * N)) *
            (1 / ((β : ℂ) ^ 2 * (j : ℂ) ^ 2 + (α : ℂ) ^ 2 * (n : ℂ) ^ 2)) := by
      rw [← mul_assoc, ← hsum_jC.tsum_mul_left, ← (hsum_double.prod_factor n).tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      have hden2_ne : (β : ℂ) ^ 2 * (j : ℂ) ^ 2 + (α : ℂ) ^ 2 * (n : ℂ) ^ 2 ≠ 0 := by
        rw [show (β : ℂ) ^ 2 * (j : ℂ) ^ 2 + (α : ℂ) ^ 2 * (n : ℂ) ^ 2 =
            ↑(β ^ 2 * (j : ℝ) ^ 2 + α ^ 2 * (n : ℝ) ^ 2) by simp, Complex.ofReal_ne_zero]
        positivity
      have hden_eq : (u : ℂ) ^ 2 + (j : ℂ) ^ 2 = (α : ℂ) ^ 2 *
          ((β : ℂ) ^ 2 * (j : ℂ) ^ 2 + (α : ℂ) ^ 2 * (n : ℂ) ^ 2) / (Real.pi : ℂ) ^ 4 := by
        rw [huC]; field_simp [hpiC]; rw [hpi4]; ring
      rw [hden_eq, huC, pow_succ']; field_simp [hpiC, hαC, hden2_ne, hnC]
    have hlead :
        -((ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 * N + 1) *
          (1 / (4 * (Real.pi : ℂ) * (u : ℂ)))) =
        -(Real.pi : ℂ) / (4 * (α : ℂ) ^ 2) *
          ((ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 * N + 2)) := by
      rw [huC, show (2 * N + 2 : ℕ) = (2 * N + 1) + 1 by ring, pow_succ]
      field_simp [hpiC, hαC, hnC]; rw [show (2 * N + 1 : ℕ) = 2 * N + 1 from rfl]; ring
    have hcancel : A n + B n =
        -((ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 * N + 1) *
          (1 / (4 * (Real.pi : ℂ) * (u : ℂ)))) +
        (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 * N + 1) *
          ((u : ℂ) / (Real.pi : ℂ) *
            ∑' j : ℕ+, (ArithmeticFunction.sigma 0 j : ℂ) / ((u : ℂ) ^ 2 + (j : ℂ) ^ 2)) := by
      dsimp [A, B, κ]; change _ + _ * (koshliakovOmega u : ℂ) = _
      rw [koshliakovOmega_apply, hlog]
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, hcast_sum]; ring
    rw [hcancel, hlead, hfactor]
  have hsum_B : Summable B := (hsum_C.sub hsum_A).congr fun n ↦ (eq_sub_of_add_eq' (hpt n)).symm
  have htsum_C : ∑' n : ℕ+, C n =
      -(Real.pi : ℂ) / (4 * (α : ℂ) ^ 2) * (riemannZeta (2 * N + 2)) ^ 2 +
        (Real.pi : ℂ) * ∑' n : ℕ+, ∑' j : ℕ+,
          ((ArithmeticFunction.sigma 0 n : ℂ) * (ArithmeticFunction.sigma 0 j : ℂ) /
            (n : ℂ) ^ (2 * N)) *
            (1 / ((β : ℂ) ^ 2 * (j : ℂ) ^ 2 + (α : ℂ) ^ 2 * (n : ℂ) ^ 2)) := by
    dsimp [C]
    rw [(hsum_sig2.mul_left _).tsum_add ((summable_tsum_fst_of_norm hsum_double.norm).mul_left _),
      tsum_mul_left, tsum_mul_left, hzeta2]
  rw [← htsum_A, ← htsum_C, ← hsum_A.tsum_add hsum_B]; exact tsum_congr hpt

private lemma riemannZeta_two_mul_sq_eq {k : ℕ} (hk : 1 ≤ k) :
    (riemannZeta (2 * k)) ^ 2 =
      (2 : ℂ) ^ (4 * k - 2) * (Real.pi : ℂ) ^ (4 * k) * (bernoulli (2 * k) : ℂ) ^ 2 /
        (Nat.factorial (2 * k) : ℂ) ^ 2 := by
  rw [riemannZeta_two_mul_nat (by omega : k ≠ 0), div_pow, mul_pow, mul_pow, mul_pow,
    show ((-1 : ℂ) ^ (k + 1)) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_mul,
    show ((2 : ℂ) ^ (2 * k - 1)) ^ 2 = (2 : ℂ) ^ (4 * k - 2) by rw [← pow_mul]; congr 1; omega,
    show ((Real.pi : ℂ) ^ (2 * k)) ^ 2 = (Real.pi : ℂ) ^ (4 * k) by rw [← pow_mul]; congr 1; ring]

/-- Equivalence between `zeta_sq_convolution` and the Dixit-Gupta transformation. -/
theorem dixit_gupta_equiv_zeta_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hpi : α * β = Real.pi ^ 2) {N : ℕ} (hN : 1 ≤ N) :
    (-(β : ℂ) ^ 2) ^ (-(N : ℤ)) *
        ((riemannZeta (2 * N + 1)) ^ 2 *
          ((Real.eulerMascheroniConstant : ℂ) + (Real.log (β / Real.pi) : ℂ) -
            deriv riemannZeta (2 * N + 1) / riemannZeta (2 * N + 1)) +
          ∑' n : ℕ+, (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 * N + 1) *
            (koshliakovOmega (β ^ 2 * n / Real.pi ^ 2) : ℂ)) -
      ((α : ℂ) ^ 2) ^ (-(N : ℤ)) *
        ((riemannZeta (2 * N + 1)) ^ 2 *
          ((Real.eulerMascheroniConstant : ℂ) + (Real.log (α / Real.pi) : ℂ) -
            deriv riemannZeta (2 * N + 1) / riemannZeta (2 * N + 1)) +
          ∑' n : ℕ+, (ArithmeticFunction.sigma 0 n : ℂ) / (n : ℂ) ^ (2 * N + 1) *
            (koshliakovOmega (α ^ 2 * n / Real.pi ^ 2) : ℂ)) =
      (2 : ℂ) ^ (4 * N) * (Real.pi : ℂ) *
        ∑ j ∈ Finset.Icc 0 (N + 1),
          (-1 : ℂ) ^ j * (bernoulli (2 * j) : ℂ) ^ 2 *
            (bernoulli (2 * N + 2 - 2 * j) : ℂ) ^ 2 /
            ((Nat.factorial (2 * j) : ℂ) ^ 2 *
              (Nat.factorial (2 * N + 2 - 2 * j) : ℂ) ^ 2) *
          ((α : ℂ) ^ 2) ^ j * ((β : ℂ) ^ 2) ^ (N + 1 - j) := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hhalf_α := koshliakov_half_identity hα hβ hpi hN
  have hhalf_β := koshliakov_half_identity hβ hα (by rw [mul_comm, hpi]) hN
  have hconv := zeta_sq_convolution hα hβ hN
  let D1 : ℂ := ∑' m : ℕ+, ∑' n : ℕ+, ((ArithmeticFunction.sigma 0 n : ℂ) *
      (ArithmeticFunction.sigma 0 m : ℂ) / (m : ℂ) ^ (2 * N)) *
    ((α : ℂ) ^ 2 / ((β : ℂ) ^ 2 * (n : ℂ) ^ 2 + (α : ℂ) ^ 2 * (m : ℂ) ^ 2))
  let D2 : ℂ := ∑' m : ℕ+, ∑' n : ℕ+, ((ArithmeticFunction.sigma 0 n : ℂ) *
      (ArithmeticFunction.sigma 0 m : ℂ) / (n : ℂ) ^ (2 * N)) *
    ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (n : ℂ) ^ 2))
  have hD1_eq : (∑' m : ℕ+, ∑' j : ℕ+, ((ArithmeticFunction.sigma 0 m : ℂ) *
      (ArithmeticFunction.sigma 0 j : ℂ) / (m : ℂ) ^ (2 * N)) *
      (1 / ((β : ℂ) ^ 2 * (j : ℂ) ^ 2 + (α : ℂ) ^ 2 * (m : ℂ) ^ 2))) = D1 / (α : ℂ) ^ 2 := by
    dsimp [D1]; rw [← tsum_div_const]
    exact tsum_congr fun m ↦ by
      rw [← tsum_div_const]; exact tsum_congr fun n ↦ by field_simp [hαC]
  have hD2_eq : (∑' n : ℕ+, ∑' j : ℕ+, ((ArithmeticFunction.sigma 0 n : ℂ) *
      (ArithmeticFunction.sigma 0 j : ℂ) / (n : ℂ) ^ (2 * N)) *
      (1 / ((α : ℂ) ^ 2 * (j : ℂ) ^ 2 + (β : ℂ) ^ 2 * (n : ℂ) ^ 2))) = D2 / (β : ℂ) ^ 2 := by
    have hsum_mn : Summable (Function.uncurry fun (m n : ℕ+) ↦
        ((ArithmeticFunction.sigma 0 n : ℂ) * (ArithmeticFunction.sigma 0 m : ℂ) /
          (n : ℂ) ^ (2 * N)) *
          ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (n : ℂ) ^ 2))) := by
      have h0 := summable_double_divisor_sq (c := 0) (d := 0) (β := β) le_rfl le_rfl hα.ne' hN
      simp only [divisorPowerSum_zero] at h0; exact h0
    have hD2_comm : D2 = ∑' n : ℕ+, ∑' m : ℕ+, ((ArithmeticFunction.sigma 0 n : ℂ) *
        (ArithmeticFunction.sigma 0 m : ℂ) / (n : ℂ) ^ (2 * N)) *
        ((β : ℂ) ^ 2 / ((α : ℂ) ^ 2 * (m : ℂ) ^ 2 + (β : ℂ) ^ 2 * (n : ℂ) ^ 2)) :=
      (Summable.tsum_comm hsum_mn).symm
    rw [hD2_comm, ← tsum_div_const]
    exact tsum_congr fun n ↦ by
      rw [← tsum_div_const]; exact tsum_congr fun m ↦ by field_simp [hβC]
  rw [hD1_eq] at hhalf_α; rw [hD2_eq] at hhalf_β; rw [hhalf_α, hhalf_β]
  have hzpow_α : ((α : ℂ) ^ 2) ^ (-(N : ℤ)) = ((α : ℂ) ^ (2 * N))⁻¹ := by
    rw [zpow_neg, zpow_natCast, ← pow_mul, mul_comm 2 N]
  have hzpow_β : (-(β : ℂ) ^ 2) ^ (-(N : ℤ)) = (-1 : ℂ) ^ N * ((β : ℂ) ^ (2 * N))⁻¹ := by
    rw [neg_eq_neg_one_mul, mul_zpow, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
      ← pow_mul, mul_comm 2 N,
      inv_eq_of_mul_eq_one_left (by rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num)]
  have hpi_pow : ((α : ℂ) * (β : ℂ)) ^ (2 * N + 2) = (Real.pi : ℂ) ^ (4 * N + 4) := by
    have hpiC' : (α : ℂ) * (β : ℂ) = (Real.pi : ℂ) ^ 2 := by exact_mod_cast hpi
    rw [hpiC', ← pow_mul, show 2 * (2 * N + 2) = 4 * N + 4 by ring]
  have hLHS_eq :
      (-(β : ℂ) ^ 2) ^ (-(N : ℤ)) * (-(Real.pi : ℂ) / (4 * (β : ℂ) ^ 2) *
            (riemannZeta (2 * N + 2)) ^ 2 + (Real.pi : ℂ) * (D2 / (β : ℂ) ^ 2)) -
        ((α : ℂ) ^ 2) ^ (-(N : ℤ)) * (-(Real.pi : ℂ) / (4 * (α : ℂ) ^ 2) *
            (riemannZeta (2 * N + 2)) ^ 2 + (Real.pi : ℂ) * (D1 / (α : ℂ) ^ 2)) =
      (Real.pi : ℂ) / 4 * (riemannZeta (2 * N + 2)) ^ 2 *
          (((α : ℂ) ^ (2 * N + 2))⁻¹ + (-1 : ℂ) ^ (N + 1) * ((β : ℂ) ^ (2 * N + 2))⁻¹) +
        (Real.pi : ℂ) / ((α : ℂ) ^ (2 * N + 2) * (β : ℂ) ^ (2 * N + 2)) *
          (-((β : ℂ) ^ 2) ^ (N + 1) * D1 - (-(α : ℂ) ^ 2) ^ (N + 1) * D2) := by
    rw [hzpow_α, hzpow_β,
      show (-(α : ℂ) ^ 2) ^ (N + 1) = (-1 : ℂ) ^ (N + 1) * (α : ℂ) ^ (2 * N + 2) by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, show 2 * (N + 1) = 2 * N + 2 by ring],
      show ((β : ℂ) ^ 2) ^ (N + 1) = (β : ℂ) ^ (2 * N + 2) by
        rw [← pow_mul, show 2 * (N + 1) = 2 * N + 2 by ring], pow_succ (-1 : ℂ) N]
    field_simp [hαC, hβC]
    rw [show (α : ℂ) ^ (2 * N + 2) = (α : ℂ) ^ (2 * N) * (α : ℂ) ^ 2 by ring,
      show (β : ℂ) ^ (2 * N + 2) = (β : ℂ) ^ (2 * N) * (β : ℂ) ^ 2 by ring]; ring
  rw [hLHS_eq, ← hconv]
  let term : ℕ → ℂ := fun j ↦
    (-1 : ℂ) ^ j * (bernoulli (2 * j) : ℂ) ^ 2 * (bernoulli (2 * N + 2 - 2 * j) : ℂ) ^ 2 /
      ((Nat.factorial (2 * j) : ℂ) ^ 2 * (Nat.factorial (2 * N + 2 - 2 * j) : ℂ) ^ 2) *
    ((α : ℂ) ^ 2) ^ j * ((β : ℂ) ^ 2) ^ (N + 1 - j)
  have hsplit_rhs : ∑ j ∈ Finset.Icc 0 (N + 1), term j =
      (bernoulli (2 * N + 2) : ℂ) ^ 2 / (Nat.factorial (2 * N + 2) : ℂ) ^ 2 *
          ((β : ℂ) ^ 2) ^ (N + 1) +
        (-1 : ℂ) ^ (N + 1) * (bernoulli (2 * N + 2) : ℂ) ^ 2 /
            (Nat.factorial (2 * N + 2) : ℂ) ^ 2 * ((α : ℂ) ^ 2) ^ (N + 1) +
        ∑ k ∈ Finset.Icc 1 N, term k := by
    have hIcc1 : Finset.Icc 0 (N + 1) = insert 0 (Finset.Icc 1 (N + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.sum_insert (by simp), hIcc2, Finset.sum_insert (by simp)]
    dsimp [term]
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, show 2 * N + 2 - (2 * N + 2) = 0 by omega,
      show N + 1 - (N + 1) = 0 by omega]
    simp only [pow_zero, one_mul, bernoulli_zero, Rat.cast_one, one_pow,
      Nat.factorial_zero, Nat.cast_one, mul_one]; ring
  have hmid :
      (Real.pi : ℂ) / ((α : ℂ) ^ (2 * N + 2) * (β : ℂ) ^ (2 * N + 2)) *
        ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (2 * k) * (β : ℂ) ^ (2 * N + 2 - 2 * k) *
          (riemannZeta (2 * k)) ^ 2 * (riemannZeta (2 * N + 2 - 2 * k)) ^ 2 =
      (2 : ℂ) ^ (4 * N) * (Real.pi : ℂ) * ∑ k ∈ Finset.Icc 1 N, term k := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    dsimp [term]
    have hcast_exp : 2 * (N : ℂ) + 2 - 2 * (k : ℂ) = 2 * ((N + 1 - k : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : k ≤ N + 1)]; push_cast; ring
    rw [riemannZeta_two_mul_sq_eq hk'.1, hcast_exp,
      show 2 * N + 2 - 2 * k = 2 * (N + 1 - k) by omega,
      riemannZeta_two_mul_sq_eq (by omega : 1 ≤ N + 1 - k),
      show (α : ℂ) ^ (2 * N + 2) * (β : ℂ) ^ (2 * N + 2) = (Real.pi : ℂ) ^ (4 * N + 4) by
        rw [← mul_pow, hpi_pow],
      show ((α : ℂ) ^ 2) ^ k = (α : ℂ) ^ (2 * k) by rw [← pow_mul],
      show ((β : ℂ) ^ 2) ^ (N + 1 - k) = (β : ℂ) ^ (2 * (N + 1 - k)) by rw [← pow_mul]]
    have hpi_num : (Real.pi : ℂ) ^ (4 * k) * (Real.pi : ℂ) ^ (4 * (N + 1 - k)) =
        (Real.pi : ℂ) ^ (4 * N + 4) := by rw [← pow_add]; congr 1; omega
    have h2_num : (2 : ℂ) ^ (4 * k - 2) * (2 : ℂ) ^ (4 * (N + 1 - k) - 2) =
        (2 : ℂ) ^ (4 * N) := by rw [← pow_add]; congr 1; omega
    field_simp [hpiC]; rw [← h2_num, ← hpi_num]; ring
  have hbdry :
      (Real.pi : ℂ) / 4 * (riemannZeta (2 * N + 2)) ^ 2 *
          (((α : ℂ) ^ (2 * N + 2))⁻¹ + (-1 : ℂ) ^ (N + 1) * ((β : ℂ) ^ (2 * N + 2))⁻¹) =
      (2 : ℂ) ^ (4 * N) * (Real.pi : ℂ) *
        ((bernoulli (2 * N + 2) : ℂ) ^ 2 / (Nat.factorial (2 * N + 2) : ℂ) ^ 2 *
            ((β : ℂ) ^ 2) ^ (N + 1) +
          (-1 : ℂ) ^ (N + 1) * (bernoulli (2 * N + 2) : ℂ) ^ 2 /
            (Nat.factorial (2 * N + 2) : ℂ) ^ 2 * ((α : ℂ) ^ 2) ^ (N + 1)) := by
    rw [show (2 * N + 2 : ℂ) = 2 * ((N + 1 : ℕ) : ℂ) by push_cast; ring,
      riemannZeta_two_mul_sq_eq (by omega : 1 ≤ N + 1),
      show (2 : ℂ) ^ (4 * (N + 1) - 2) = 4 * (2 : ℂ) ^ (4 * N) by
        rw [show 4 * (N + 1) - 2 = 4 * N + 2 by omega, pow_add]; norm_num; ring,
      show (Real.pi : ℂ) ^ (4 * (N + 1)) = (α : ℂ) ^ (2 * N + 2) * (β : ℂ) ^ (2 * N + 2) by
        rw [← mul_pow, show 4 * (N + 1) = 4 * N + 4 by ring, ← hpi_pow],
      show ((α : ℂ) ^ 2) ^ (N + 1) = (α : ℂ) ^ (2 * N + 2) by rw [← pow_mul, mul_add, mul_one],
      show ((β : ℂ) ^ 2) ^ (N + 1) = (β : ℂ) ^ (2 * N + 2) by rw [← pow_mul, mul_add, mul_one],
      show 2 * (N + 1) = 2 * N + 2 by ring]
    field_simp [hαC, hβC]
  change _ = (2 : ℂ) ^ (4 * N) * (Real.pi : ℂ) * ∑ j ∈ Finset.Icc 0 (N + 1), term j
  rw [hsplit_rhs, mul_add _ _ (∑ k ∈ Finset.Icc 1 N, term k), ← hmid, ← hbdry]

end Papers.arxiv_2107_06457
