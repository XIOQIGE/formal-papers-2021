module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Hyunseok Lee,
   Seong Ho Park, Jongkyum Kwon, "A study on properties of degenerate and zero-truncated
   degenerate Poisson random variables", arXiv:2106.13481, https://arxiv.org/abs/2106.13481.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2106_13481.DegeneratePolynomials

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Real Degenerate Exponential Series and Degenerate Bell / Lah-Bell Polynomials

This module develops the real-analytic series foundations of Kim, Kim, Lee, Park, and Kwon
(`arXiv:2106.13481`, Sections 1–3):

- the real degenerate exponential series
  $e_\lambda^x(t) = \sum_{n=0}^\infty (x)_{n,\lambda} \frac{t^n}{n!}$ and
  $e_\lambda(t) = e_\lambda^1(t)$ (equation `(1)`);
- the parameter domain `IsDegeneratePoissonParam lam α` guaranteeing non-negative probability
  weights, convergence of $e_\lambda(\alpha)$, and $e_\lambda(\alpha) > 1$ (covering $\lambda = 0$,
  $\lambda = 1/m$ for $m \ge 1$, and $\lambda < 0$ with $1 + \lambda\alpha > 0$);
- the fundamental shift identity
  $(1 + \lambda\alpha) e_\lambda^x(\alpha) = e_\lambda^{x+\lambda}(\alpha)$
  and its iterate $(1 + \lambda\alpha)^m e_\lambda^{1 - m\lambda}(\alpha) = e_\lambda(\alpha)$
  used in equations `(20)` and `(32)`;
- the degenerate Bell polynomials $\mathrm{Bel}_{n,\lambda}(x)$ (equation `(10)`), dimorphic
  degenerate Bell polynomials $B_{n,\lambda}(x)$ (equation `(25)`), degenerate Lah-Bell
  polynomials $B_{n,\lambda}^L(x)$ (equation `(16)`), and zero-truncated degenerate Lah-Bell
  polynomials $B_{n,\lambda}^{(L,0)}(x)$ (equation `(30)`), together with their finite closed-form
  expansions, the polynomial identity in Theorem 6, and Theorem 7.
-/

public section

open scoped Nat

namespace Papers.arxiv_2106_13481

/-! ### Private analytic helpers -/

private theorem summable_of_eventually_ratio_le_const {f : ℕ → ℝ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hf : ∀ n, 0 ≤ f n)
    (hratio : ∃ N : ℕ, ∀ n ≥ N, f (n + 1) ≤ r * f n) : Summable f := by
  obtain ⟨N, hN⟩ := hratio
  have hbound : ∀ k : ℕ, f (N + k) ≤ f N * r ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hN (N + k) (Nat.le_add_right N k)
      rw [← Nat.add_assoc, pow_succ]
      nlinarith [pow_nonneg hr0 k]
  have hgeom : Summable (fun k : ℕ => f N * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (f N)
  have htail : Summable (fun k : ℕ => f (N + k)) :=
    Summable.of_nonneg_of_le (fun k => hf (N + k)) hbound hgeom
  refine (summable_nat_add_iff N).mp ?_
  simpa [Nat.add_comm] using htail

private theorem one_lt_tsum_of_nonneg {f : ℕ → ℝ} (hsum : Summable f) (hf : ∀ n, 0 ≤ f n)
    (hf0 : f 0 = 1) (hf1 : 0 < f 1) : 1 < ∑' n : ℕ, f n := by
  rw [← hsum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one, hf0]
  have htail : 0 ≤ ∑' k : ℕ, f (k + 2) := tsum_nonneg fun k => hf (k + 2)
  linarith

private theorem descFactorial_mul_factorial_eq {i j : ℕ} :
    ((i + j).descFactorial j : ℝ) * (i ! : ℝ) = ((i + j)! : ℝ) := by
  have h1 : (i + j).descFactorial j = j ! * (i + j).choose j :=
    Nat.descFactorial_eq_factorial_mul_choose (i + j) j
  have h2 : (i + j).choose j * j ! * i ! = (i + j)! := by
    simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j i)
  have h3 : (i + j).descFactorial j * i ! = (i + j)! := by
    rw [h1]
    linarith
  exact_mod_cast h3

/-! ### Real degenerate exponential series and parameter domain -/

section RealDegExp

/-- The real degenerate exponential series `(1)`:
$e_\lambda^x(t) = \sum_{n=0}^\infty (x)_{n,\lambda} \frac{t^n}{n!}$. -/
noncomputable def degExp (x lam t : ℝ) : ℝ :=
  ∑' n : ℕ, degDescFactorial x lam n * t ^ n / (n ! : ℝ)

/-- The real degenerate exponential function $e_\lambda(t) = e_\lambda^1(t)$ in `(1)`. -/
@[expose] noncomputable def degExpOne (lam t : ℝ) : ℝ :=
  degExp 1 lam t

/-- Parameter admissibility for the degenerate and zero-truncated degenerate Poisson
distributions with parameters $(\lambda, \alpha)$: $\alpha > 0$, the series $e_\lambda(\alpha)$
converges with non-negative terms, and $e_\lambda(\alpha) > 1$. -/
def IsDegeneratePoissonParam (lam α : ℝ) : Prop :=
  0 < α ∧
    Summable (fun i : ℕ => degDescFactorial 1 lam i * α ^ i / (i ! : ℝ)) ∧
    (∀ i : ℕ, 0 ≤ degDescFactorial 1 lam i) ∧
    1 < degExpOne lam α

theorem IsDegeneratePoissonParam.alpha_pos {lam α : ℝ} (h : IsDegeneratePoissonParam lam α) :
    0 < α :=
  h.1

theorem IsDegeneratePoissonParam.summable {lam α : ℝ} (h : IsDegeneratePoissonParam lam α) :
    Summable (fun i : ℕ => degDescFactorial 1 lam i * α ^ i / (i ! : ℝ)) :=
  h.2.1

theorem IsDegeneratePoissonParam.coeff_nonneg {lam α : ℝ} (h : IsDegeneratePoissonParam lam α)
    (i : ℕ) : 0 ≤ degDescFactorial 1 lam i :=
  h.2.2.1 i

theorem IsDegeneratePoissonParam.one_lt_degExpOne {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) : 1 < degExpOne lam α :=
  h.2.2.2

theorem IsDegeneratePoissonParam.degExpOne_pos {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) : 0 < degExpOne lam α := by
  linarith [h.one_lt_degExpOne]

theorem IsDegeneratePoissonParam.degExpOne_ne_zero {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) : degExpOne lam α ≠ 0 :=
  ne_of_gt h.degExpOne_pos

theorem IsDegeneratePoissonParam.degExpOne_sub_one_pos {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) : 0 < degExpOne lam α - 1 := by
  linarith [h.one_lt_degExpOne]

theorem IsDegeneratePoissonParam.degExpOne_sub_one_ne_zero {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) : degExpOne lam α - 1 ≠ 0 :=
  ne_of_gt h.degExpOne_sub_one_pos

theorem IsDegeneratePoissonParam.term_nonneg {lam α : ℝ} (h : IsDegeneratePoissonParam lam α)
    (i : ℕ) : 0 ≤ degDescFactorial 1 lam i * α ^ i / (i ! : ℝ) := by
  refine div_nonneg (mul_nonneg (h.coeff_nonneg i) (pow_nonneg (le_of_lt h.alpha_pos) i)) ?_
  exact Nat.cast_nonneg _

/-- At $\lambda = 0$, every $\alpha > 0$ is admissible. -/
theorem isDegeneratePoissonParam_zero {α : ℝ} (hα : 0 < α) : IsDegeneratePoissonParam 0 α := by
  have hnonneg : ∀ i : ℕ, 0 ≤ degDescFactorial 1 (0 : ℝ) i := by
    intro i
    simp [degDescFactorial_zero_right]
  have hterm : ∀ i : ℕ, 0 ≤ degDescFactorial 1 (0 : ℝ) i * α ^ i / (i ! : ℝ) := fun i =>
    div_nonneg (mul_nonneg (hnonneg i) (pow_nonneg (le_of_lt hα) i)) (Nat.cast_nonneg _)
  have hsum : Summable (fun i : ℕ => degDescFactorial 1 (0 : ℝ) i * α ^ i / (i ! : ℝ)) := by
    refine summable_of_eventually_ratio_le_const (r := 1 / 2) (by norm_num) (by norm_num) hterm ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * α)
    refine ⟨N, fun i hi => ?_⟩
    have hi_real : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
    have hstep : degDescFactorial 1 (0 : ℝ) (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ) =
        (degDescFactorial 1 (0 : ℝ) i * α ^ i / (i ! : ℝ)) * (α / ((i : ℝ) + 1)) := by
      simp only [degDescFactorial_zero_right, one_pow, one_mul, pow_succ, Nat.factorial_succ,
        Nat.cast_mul]
      push_cast
      have hfact_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hi_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [hstep, mul_comm (1 / 2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (hterm i)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨hα, hsum, hnonneg, ?_⟩
  exact one_lt_tsum_of_nonneg hsum hterm (by simp) (by simpa [degDescFactorial_one] using hα)

/-- For $\lambda = 1 / m$ ($m \ge 1$), the series for $e_{1/m}(\alpha)$ has finite support
$\{0, \dots, m\}$, so every $\alpha > 0$ is admissible. -/
theorem isDegeneratePoissonParam_inv_nat {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 0 < α) :
    IsDegeneratePoissonParam (1 / (m : ℝ)) α := by
  have hnonneg : ∀ i : ℕ, 0 ≤ degDescFactorial 1 (1 / (m : ℝ)) i :=
    degDescFactorial_one_inv_nat_nonneg hm
  have hterm : ∀ i : ℕ, 0 ≤ degDescFactorial 1 (1 / (m : ℝ)) i * α ^ i / (i ! : ℝ) := fun i =>
    div_nonneg (mul_nonneg (hnonneg i) (pow_nonneg (le_of_lt hα) i)) (Nat.cast_nonneg _)
  have hsum : Summable (fun i : ℕ => degDescFactorial 1 (1 / (m : ℝ)) i * α ^ i / (i ! : ℝ)) := by
    refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun i hi => ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [degDescFactorial_one_inv_nat_eq_zero_of_lt hm hi, zero_mul, zero_div]
  refine ⟨hα, hsum, hnonneg, ?_⟩
  exact one_lt_tsum_of_nonneg hsum hterm (by simp) (by simpa [degDescFactorial_one] using hα)

/-- For $\lambda < 0$, $\alpha > 0$, and $1 + \lambda\alpha > 0$, the ratio test implies
convergence of $e_\lambda(\alpha)$ and admissibility of $(\lambda, \alpha)$. -/
theorem isDegeneratePoissonParam_neg {lam α : ℝ} (hlam : lam < 0) (hα : 0 < α)
    (hprod : 0 < 1 + lam * α) : IsDegeneratePoissonParam lam α := by
  have hpos : ∀ i : ℕ, 0 < degDescFactorial 1 lam i :=
    degDescFactorial_one_pos_of_nonpos (le_of_lt hlam)
  have hnonneg : ∀ i : ℕ, 0 ≤ degDescFactorial 1 lam i := fun i => le_of_lt (hpos i)
  have hterm_pos : ∀ i : ℕ, 0 < degDescFactorial 1 lam i * α ^ i / (i ! : ℝ) := fun i =>
    div_pos (mul_pos (hpos i) (pow_pos hα i)) (Nat.cast_pos.mpr (Nat.factorial_pos i))
  have hneg_lam_alpha : (-lam) * α < 1 := by linarith
  let r : ℝ := (1 + (-lam) * α) / 2
  have hr_pos : 0 < r := by
    dsimp [r]
    have : 0 < (-lam) * α := mul_pos (neg_pos.mpr hlam) hα
    linarith
  have hr_lt_one : r < 1 := by
    dsimp [r]
    linarith
  have hdenom : 0 < r - (-lam) * α := by
    dsimp [r]
    linarith
  have hsum : Summable (fun i : ℕ => degDescFactorial 1 lam i * α ^ i / (i ! : ℝ)) := by
    refine summable_of_eventually_ratio_le_const (le_of_lt hr_pos) hr_lt_one
      (fun i => le_of_lt (hterm_pos i)) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ((α - r) / (r - (-lam) * α))
    refine ⟨N, fun i hi => ?_⟩
    have hi_real : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
    have hstep : degDescFactorial 1 lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ) =
        (degDescFactorial 1 lam i * α ^ i / (i ! : ℝ)) *
          (((1 - (i : ℝ) * lam) * α) / ((i : ℝ) + 1)) := by
      rw [degDescFactorial_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      have hfact_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hi_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [hstep, mul_comm r]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (hterm_pos i))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : α - r < (i : ℝ) * (r - (-lam) * α) := by
      have := (div_lt_iff₀ hdenom).mp hN
      nlinarith
    dsimp [r] at h1 ⊢
    linarith
  refine ⟨hα, hsum, hnonneg, ?_⟩
  exact one_lt_tsum_of_nonneg hsum (fun i => le_of_lt (hterm_pos i))
    (by simp) (by simpa [degDescFactorial_one] using hα)

/-- Every admissible parameter pair $(\lambda, \alpha)$ automatically satisfies
$1 + \lambda\alpha > 0$ (otherwise for $\lambda < 0$ the series terms would be bounded below by
$\alpha > 0$ and could not converge). -/
theorem IsDegeneratePoissonParam.one_add_mul_pos {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) : 0 < 1 + lam * α := by
  by_contra hle
  push Not at hle
  have hlam : lam < 0 := by
    by_contra hge
    push Not at hge
    have : 0 ≤ lam * α := mul_nonneg hge (le_of_lt h.alpha_pos)
    linarith
  have hprod' : 1 ≤ (-lam) * α := by linarith
  have hlower : ∀ k : ℕ,
      α ≤ ((k + 1 : ℕ) : ℝ) * (degDescFactorial 1 lam (k + 1) * α ^ (k + 1) / ((k + 1)! : ℝ)) := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hstep : ((k + 2 : ℕ) : ℝ) *
            (degDescFactorial 1 lam (k + 2) * α ^ (k + 2) / ((k + 2)! : ℝ)) =
          (degDescFactorial 1 lam (k + 1) * α ^ (k + 1) / ((k + 1)! : ℝ)) *
            ((1 - ((k + 1 : ℕ) : ℝ) * lam) * α) := by
        rw [degDescFactorial_succ 1 lam (k + 1), pow_succ, Nat.factorial_succ (k + 1),
          Nat.cast_mul]
        have hfact_ne : ((k + 1)! : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
        have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hstep]
      have h1 : ((k + 1 : ℕ) : ℝ) * 1 ≤ ((k + 1 : ℕ) : ℝ) * ((-lam) * α) :=
        mul_le_mul_of_nonneg_left hprod' (by positivity)
      rw [mul_one] at h1
      have h2 : (1 - ((k + 1 : ℕ) : ℝ) * lam) * α =
          α + ((k + 1 : ℕ) : ℝ) * ((-lam) * α) := by ring
      have hα := h.alpha_pos
      have hcoeff : ((k + 1 : ℕ) : ℝ) ≤ (1 - ((k + 1 : ℕ) : ℝ) * lam) * α := by
        rw [h2]
        linarith
      calc
        α ≤ ((k + 1 : ℕ) : ℝ) *
              (degDescFactorial 1 lam (k + 1) * α ^ (k + 1) / ((k + 1)! : ℝ)) := ih
        _ ≤ ((1 - ((k + 1 : ℕ) : ℝ) * lam) * α) *
              (degDescFactorial 1 lam (k + 1) * α ^ (k + 1) / ((k + 1)! : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoeff (h.term_nonneg (k + 1))
        _ = (degDescFactorial 1 lam (k + 1) * α ^ (k + 1) / ((k + 1)! : ℝ)) *
              ((1 - ((k + 1 : ℕ) : ℝ) * lam) * α) := mul_comm _ _
  have hterm_ge : ∀ k : ℕ,
      α / ((k + 1 : ℕ) : ℝ) ≤ degDescFactorial 1 lam (k + 1) * α ^ (k + 1) / ((k + 1)! : ℝ) := by
    intro k
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact hlower k
  have horesme : ∀ M : ℕ,
      (M : ℝ) * (α / 2) ≤ ∑ k ∈ Finset.range (2 ^ M), α / ((k + 1 : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero => simp [le_of_lt h.alpha_pos]
    | succ M ih =>
      rw [pow_succ', two_mul, Finset.sum_range_add]
      have htail : (2 : ℝ) ^ M * (α / ((2 ^ (M + 1) : ℕ) : ℝ)) ≤
          ∑ j ∈ Finset.range (2 ^ M), α / ((2 ^ M + j + 1 : ℕ) : ℝ) := by
        calc
          (2 : ℝ) ^ M * (α / ((2 ^ (M + 1) : ℕ) : ℝ))
            = ∑ _j ∈ Finset.range (2 ^ M), (α / ((2 ^ (M + 1) : ℕ) : ℝ)) := by
              simp [Nat.cast_pow]
          _ ≤ ∑ j ∈ Finset.range (2 ^ M), α / ((2 ^ M + j + 1 : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_range] at hj
              refine div_le_div_of_nonneg_left (le_of_lt h.alpha_pos) (by positivity) ?_
              have hle_nat : 2 ^ M + j + 1 ≤ 2 ^ (M + 1) := by
                rw [pow_succ']
                omega
              exact_mod_cast hle_nat
      have hhalf : (2 : ℝ) ^ M * (α / ((2 ^ (M + 1) : ℕ) : ℝ)) = α / 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
        have h2m : (2 : ℝ) ^ M ≠ 0 := by positivity
        field_simp
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [ih, htail, hhalf]
  obtain ⟨M, hM⟩ := exists_nat_gt
    ((∑' i : ℕ, degDescFactorial 1 lam i * α ^ i / (i ! : ℝ)) / (α / 2))
  have hhalf_pos : 0 < α / 2 := half_pos h.alpha_pos
  have hM_mul : (∑' i : ℕ, degDescFactorial 1 lam i * α ^ i / (i ! : ℝ)) < (M : ℝ) * (α / 2) :=
    (div_lt_iff₀ hhalf_pos).mp hM
  have hsum_ge : (M : ℝ) * (α / 2) ≤
      ∑ i ∈ Finset.range (2 ^ M + 1), degDescFactorial 1 lam i * α ^ i / (i ! : ℝ) := by
    rw [Finset.sum_range_succ']
    have h0 : 0 ≤ degDescFactorial 1 lam 0 * α ^ 0 / (0 ! : ℝ) := h.term_nonneg 0
    have htail_le : ∑ k ∈ Finset.range (2 ^ M), α / ((k + 1 : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range (2 ^ M),
          degDescFactorial 1 lam (k + 1) * α ^ (k + 1) / ((k + 1)! : ℝ) :=
      Finset.sum_le_sum fun k _ => hterm_ge k
    linarith [horesme M]
  have hle_tsum :
      ∑ i ∈ Finset.range (2 ^ M + 1), degDescFactorial 1 lam i * α ^ i / (i ! : ℝ) ≤
        ∑' i : ℕ, degDescFactorial 1 lam i * α ^ i / (i ! : ℝ) :=
    h.summable.sum_le_tsum (Finset.range (2 ^ M + 1)) (fun i _ => h.term_nonneg i)
  linarith

/-! ### Fundamental shift identity for $e_\lambda^x(\alpha)$ -/

/-- Shifting $x \mapsto x + \lambda$ multiplies $e_\lambda^x(\alpha)$ by $1 + \lambda\alpha$,
preserving summability. -/
theorem summable_degDescFactorial_add_lam {x lam α : ℝ}
    (hsum : Summable (fun i : ℕ => degDescFactorial x lam i * α ^ i / (i ! : ℝ))) :
    Summable (fun i : ℕ => degDescFactorial (x + lam) lam i * α ^ i / (i ! : ℝ)) := by
  have hshift : Summable (fun i : ℕ =>
      degDescFactorial x lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hmul : Summable (fun i : ℕ =>
      (lam * α) * (degDescFactorial x lam i * α ^ i / (i ! : ℝ))) :=
    hsum.mul_left (lam * α)
  have hsucc : Summable (fun i : ℕ =>
      degDescFactorial (x + lam) lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ)) := by
    have heq : (fun i : ℕ =>
        degDescFactorial (x + lam) lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ)) =
        fun i : ℕ => degDescFactorial x lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ) +
          (lam * α) * (degDescFactorial x lam i * α ^ i / (i ! : ℝ)) := by
      ext i
      have hstep : degDescFactorial (x + lam) lam (i + 1) =
          degDescFactorial x lam (i + 1) + (i + 1 : ℝ) * lam * degDescFactorial x lam i := by
        linarith [degDescFactorial_add_lam_sub x lam i]
      rw [hstep, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      have hfact_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hi_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [heq]
    exact hshift.add hmul
  exact (summable_nat_add_iff 1).mp hsucc

theorem degExp_add_lam_eq {x lam α : ℝ}
    (hsum : Summable (fun i : ℕ => degDescFactorial x lam i * α ^ i / (i ! : ℝ))) :
    degExp (x + lam) lam α = (1 + lam * α) * degExp x lam α := by
  have hsum_add := summable_degDescFactorial_add_lam hsum
  have hshift : Summable (fun i : ℕ =>
      degDescFactorial x lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hmul : Summable (fun i : ℕ =>
      (lam * α) * (degDescFactorial x lam i * α ^ i / (i ! : ℝ))) :=
    hsum.mul_left (lam * α)
  have hsplit_add : degExp (x + lam) lam α =
      1 + ∑' i : ℕ, degDescFactorial (x + lam) lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ) := by
    unfold degExp
    rw [← hsum_add.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp
  have hsplit_base : degExp x lam α =
      1 + ∑' i : ℕ, degDescFactorial x lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ) := by
    unfold degExp
    rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp
  have hterm_eq : (fun i : ℕ =>
      degDescFactorial (x + lam) lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ)) =
      fun i : ℕ => degDescFactorial x lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ) +
        (lam * α) * (degDescFactorial x lam i * α ^ i / (i ! : ℝ)) := by
    ext i
    have hstep : degDescFactorial (x + lam) lam (i + 1) =
        degDescFactorial x lam (i + 1) + (i + 1 : ℝ) * lam * degDescFactorial x lam i := by
      linarith [degDescFactorial_add_lam_sub x lam i]
    rw [hstep, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have hfact_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hi_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hsplit_add, hterm_eq, hshift.tsum_add hmul, tsum_mul_left]
  unfold degExp at hsplit_base ⊢
  linarith

private theorem summable_abs_degDescFactorial_sub_lam {x lam α : ℝ}
    (hlam : lam ≤ 0) (hα : 0 < α) (hprod : 0 < 1 + lam * α)
    (hsum : Summable (fun i : ℕ => |degDescFactorial (x + lam) lam i * α ^ i / (i ! : ℝ)|)) :
    Summable (fun i : ℕ => |degDescFactorial x lam i * α ^ i / (i ! : ℝ)|) := by
  let u : ℕ → ℝ := fun i => |degDescFactorial x lam i * α ^ i / (i ! : ℝ)|
  let v : ℕ → ℝ := fun i => |degDescFactorial (x + lam) lam i * α ^ i / (i ! : ℝ)|
  have hv_sum : Summable v := hsum
  have hstep : ∀ i : ℕ, u (i + 1) ≤ v (i + 1) + ((-lam) * α) * u i := by
    intro i
    have hsub_id := degDescFactorial_add_lam_sub x lam i
    have hrec : degDescFactorial x lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ) =
        degDescFactorial (x + lam) lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ) -
          (lam * α) * (degDescFactorial x lam i * α ^ i / (i ! : ℝ)) := by
      have hdiff : degDescFactorial x lam (i + 1) =
          degDescFactorial (x + lam) lam (i + 1) -
            (i + 1 : ℝ) * lam * degDescFactorial x lam i := by linarith
      rw [hdiff, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      have hfact_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hi_ne : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have habs_coeff : |lam * α| = (-lam) * α := by
      rw [abs_mul, abs_of_nonpos hlam, abs_of_pos hα]
    change |degDescFactorial x lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ)| ≤
      |degDescFactorial (x + lam) lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ)| +
        ((-lam) * α) * |degDescFactorial x lam i * α ^ i / (i ! : ℝ)|
    rw [hrec]
    calc
      |degDescFactorial (x + lam) lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ) -
          (lam * α) * (degDescFactorial x lam i * α ^ i / (i ! : ℝ))|
        ≤ |degDescFactorial (x + lam) lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ)| +
            |(lam * α) * (degDescFactorial x lam i * α ^ i / (i ! : ℝ))| := abs_sub _ _
      _ = |degDescFactorial (x + lam) lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ)| +
            ((-lam) * α) * |degDescFactorial x lam i * α ^ i / (i ! : ℝ)| := by
          rw [abs_mul, habs_coeff]
  have hpartial : ∀ M : ℕ,
      (1 + lam * α) * ∑ i ∈ Finset.range (M + 1), u i ≤ ∑' i : ℕ, v i := by
    intro M
    have hsum_step : ∑ i ∈ Finset.range M, u (i + 1) ≤
        (∑ i ∈ Finset.range M, v (i + 1)) + ((-lam) * α) * ∑ i ∈ Finset.range M, u i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hstep i
    have hu0 : u 0 = v 0 := by simp [u, v]
    have hsplit_u : ∑ i ∈ Finset.range (M + 1), u i = u 0 + ∑ i ∈ Finset.range M, u (i + 1) := by
      rw [Finset.sum_range_succ']
      ring
    have hsplit_v : ∑ i ∈ Finset.range (M + 1), v i = v 0 + ∑ i ∈ Finset.range M, v (i + 1) := by
      rw [Finset.sum_range_succ']
      ring
    have hv_le : ∑ i ∈ Finset.range (M + 1), v i ≤ ∑' i : ℕ, v i :=
      hv_sum.sum_le_tsum (Finset.range (M + 1)) (fun i _ => abs_nonneg _)
    have hu_le : ∑ i ∈ Finset.range M, u i ≤ ∑ i ∈ Finset.range (M + 1), u i := by
      rw [Finset.sum_range_succ]
      have : 0 ≤ u M := abs_nonneg _
      linarith
    have hneg_nonneg : 0 ≤ (-lam) * α := mul_nonneg (neg_nonneg.mpr hlam) (le_of_lt hα)
    have hmul_le : ((-lam) * α) * ∑ i ∈ Finset.range M, u i ≤
        ((-lam) * α) * ∑ i ∈ Finset.range (M + 1), u i :=
      mul_le_mul_of_nonneg_left hu_le hneg_nonneg
    nlinarith
  refine summable_of_sum_range_le (c := (∑' i : ℕ, v i) / (1 + lam * α))
    (fun i => abs_nonneg _) (fun M => ?_)
  have hM : ∑ i ∈ Finset.range M, u i ≤ ∑ i ∈ Finset.range (M + 1), u i := by
    rw [Finset.sum_range_succ]
    have : 0 ≤ u M := abs_nonneg _
    linarith
  rw [le_div_iff₀ hprod]
  nlinarith [hpartial M]

/-- Iterating the shift identity $m$ times gives
$e_\lambda^{1 - m\lambda}(\alpha) (1 + \lambda\alpha)^m = e_\lambda(\alpha)$
whenever $(1)_{m,\lambda} \ne 0$, the key step in equations `(20)` and `(32)`. -/
theorem summable_degDescFactorial_sub_nsmul {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) (m : ℕ) (hm : degDescFactorial 1 lam m ≠ 0) :
    Summable (fun i : ℕ => degDescFactorial (1 - (m : ℝ) * lam) lam i * α ^ i / (i ! : ℝ)) := by
  by_cases hlam : lam ≤ 0
  · have habs : ∀ k : ℕ,
        Summable (fun i : ℕ =>
          |degDescFactorial (1 - (k : ℝ) * lam) lam i * α ^ i / (i ! : ℝ)|) := by
      intro k
      induction k with
      | zero =>
        have heq : (fun i : ℕ => |degDescFactorial (1 - (0 : ℕ) * lam) lam i * α ^ i / (i ! : ℝ)|) =
            fun i : ℕ => degDescFactorial 1 lam i * α ^ i / (i ! : ℝ) := by
          ext i
          simp [abs_of_nonneg (h.term_nonneg i)]
        rw [heq]
        exact h.summable
      | succ k ih =>
        refine summable_abs_degDescFactorial_sub_lam hlam h.alpha_pos h.one_add_mul_pos ?_
        have hplus : 1 - ((k + 1 : ℕ) : ℝ) * lam + lam = 1 - (k : ℝ) * lam := by
          push_cast
          ring
        rw [hplus]
        exact ih
    exact (habs m).of_abs
  · push Not at hlam
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / lam)
    have hN_ge : 1 ≤ (N : ℝ) * lam := le_of_lt ((div_lt_iff₀ hlam).mp hN)
    have hzero_base : ∀ i ≥ N + 1, degDescFactorial 1 lam i = 0 := by
      have hN1 : degDescFactorial 1 lam (N + 1) = 0 := by
        have hnonneg1 := h.coeff_nonneg N
        have hnonneg2 := h.coeff_nonneg (N + 1)
        rw [degDescFactorial_succ 1 lam N] at hnonneg2 ⊢
        have hnonpos : (1 : ℝ) - (N : ℝ) * lam ≤ 0 := by linarith
        nlinarith
      intro i hi
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
      induction r with
      | zero => simpa using hN1
      | succ r ihr =>
        rw [← Nat.add_assoc, degDescFactorial_succ, ihr (by omega), zero_mul]
    have hfinite : ∀ k : ℕ, degDescFactorial 1 lam k ≠ 0 → ∃ K : ℕ, ∀ i ≥ K,
        degDescFactorial (1 - (k : ℝ) * lam) lam i = 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨N + 1, fun i hi => ?_⟩
        simpa using hzero_base i hi
      | succ k ih =>
        intro hk1
        rw [degDescFactorial_succ] at hk1
        have hk : degDescFactorial 1 lam k ≠ 0 := left_ne_zero_of_mul hk1
        have hlead : 1 - (k : ℝ) * lam ≠ 0 := right_ne_zero_of_mul hk1
        obtain ⟨K, hK⟩ := ih hk
        refine ⟨K, fun i hi => ?_⟩
        have hleft := degDescFactorial_succ_left (1 - (k : ℝ) * lam) lam i
        have hminus : 1 - (k : ℝ) * lam - lam = 1 - ((k + 1 : ℕ) : ℝ) * lam := by
          push_cast
          ring
        rw [hminus] at hleft
        have hzero_i1 : degDescFactorial (1 - (k : ℝ) * lam) lam (i + 1) = 0 :=
          hK (i + 1) (by omega)
        rw [hzero_i1] at hleft
        exact (mul_eq_zero.mp hleft.symm).resolve_left hlead
    obtain ⟨K, hK⟩ := hfinite m hm
    refine summable_of_ne_finset_zero (s := Finset.range K) fun i hi => ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [hK i hi, zero_mul, zero_div]

theorem degExp_sub_nsmul_mul_pow {lam α : ℝ} (h : IsDegeneratePoissonParam lam α) (m : ℕ)
    (hm : degDescFactorial 1 lam m ≠ 0) :
    degExp (1 - (m : ℝ) * lam) lam α * (1 + lam * α) ^ m = degExpOne lam α := by
  induction m with
  | zero =>
    simp [degExpOne]
  | succ m ih =>
    have hm' : degDescFactorial 1 lam m ≠ 0 := by
      rw [degDescFactorial_succ] at hm
      exact left_ne_zero_of_mul hm
    have hsum_succ := summable_degDescFactorial_sub_nsmul h (m + 1) hm
    have hplus : 1 - ((m + 1 : ℕ) : ℝ) * lam + lam = 1 - (m : ℝ) * lam := by
      push_cast
      ring
    have hstep := degExp_add_lam_eq hsum_succ
    rw [hplus] at hstep
    calc
      degExp (1 - ((m + 1 : ℕ) : ℝ) * lam) lam α * (1 + lam * α) ^ (m + 1)
        = ((1 + lam * α) * degExp (1 - ((m + 1 : ℕ) : ℝ) * lam) lam α) *
            (1 + lam * α) ^ m := by
          rw [pow_succ']
          ring
      _ = degExp (1 - (m : ℝ) * lam) lam α * (1 + lam * α) ^ m := by rw [← hstep]
      _ = degExpOne lam α := ih hm'

theorem degExp_sub_nsmul_eq {lam α : ℝ} (h : IsDegeneratePoissonParam lam α) (m : ℕ)
    (hm : degDescFactorial 1 lam m ≠ 0) :
    degExp (1 - (m : ℝ) * lam) lam α = degExpOne lam α / (1 + lam * α) ^ m := by
  rw [eq_div_iff (pow_ne_zero m (ne_of_gt h.one_add_mul_pos))]
  exact degExp_sub_nsmul_mul_pow h m hm

/-! ### Degenerate Bell, dimorphic Bell, and Lah-Bell polynomials -/

section BellAndLahBell

/-- The degenerate Bell polynomials $\mathrm{Bel}_{n,\lambda}(x)$ given in equation `(10)`
and the unnumbered display on p. 4 of `arXiv:2106.13481`:
$\mathrm{Bel}_{n,\lambda}(x) = \frac{1}{e_\lambda(x)} \sum_{k=0}^\infty
\frac{x^k}{k!} (1)_{k,\lambda} (k)_{n,\lambda}$. -/
noncomputable def degBellPoly (n : ℕ) (lam x : ℝ) : ℝ :=
  (degExpOne lam x)⁻¹ *
    ∑' k : ℕ, degDescFactorial 1 lam k * degDescFactorial (k : ℝ) lam n * x ^ k / (k ! : ℝ)

/-- The dimorphic degenerate Bell polynomials $B_{n,\lambda}(x)$ defined in equation `(25)`:
$B_{n,\lambda}(x) = \frac{1}{e_\lambda(x)} \sum_{k=0}^\infty
\frac{(1)_{k,\lambda}}{k!} x^k k^n$. -/
noncomputable def dimorphicDegBellPoly (n : ℕ) (lam x : ℝ) : ℝ :=
  (degExpOne lam x)⁻¹ *
    ∑' k : ℕ, degDescFactorial 1 lam k * x ^ k * (k : ℝ) ^ n / (k ! : ℝ)

/-- The degenerate Lah-Bell polynomials $B_{n,\lambda}^L(x)$ from equation `(16)`,
$e_\lambda^{-1}(x) e_\lambda\!\left(\frac{x}{1-t}\right) = \sum_{n=0}^\infty
B_{n,\lambda}^L(x) \frac{t^n}{n!}$, expressed via the rising-factorial series expansion
$B_{n,\lambda}^L(x) = \frac{1}{e_\lambda(x)} \sum_{k=0}^\infty
\frac{x^k}{k!} (1)_{k,\lambda} \langle k \rangle_n$. -/
noncomputable def degLahBellPoly (n : ℕ) (lam x : ℝ) : ℝ :=
  (degExpOne lam x)⁻¹ *
    ∑' k : ℕ, degDescFactorial 1 lam k * (k.ascFactorial n : ℝ) * x ^ k / (k ! : ℝ)

/-- The zero-truncated degenerate Lah-Bell polynomials $B_{n,\lambda}^{(L,0)}(x)$ from
equation `(30)`:
$B_{n,\lambda}^{(L,0)}(x) = \frac{1}{e_\lambda(x) - 1} \sum_{k=1}^\infty
\frac{x^k}{k!} (1)_{k,\lambda} \langle k \rangle_n$. -/
noncomputable def zeroTruncDegLahBellPoly (n : ℕ) (lam x : ℝ) : ℝ :=
  (degExpOne lam x - 1)⁻¹ *
    ∑' k : ℕ,
      if k = 0 then 0 else degDescFactorial 1 lam k * (k.ascFactorial n : ℝ) * x ^ k / (k ! : ℝ)

/-- Fundamental falling-factorial series evaluation for any $j \in \mathbb{N}$:
$\sum_{k=0}^\infty (1)_{k,\lambda} (k)_j \frac{\alpha^k}{k!} =
(1)_{j,\lambda} \alpha^j e_\lambda^{1 - j\lambda}(\alpha)$,
with summability guaranteed for all admissible parameters $(\lambda, \alpha)$. -/
theorem summable_degDescFactorial_mul_descFactorial {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) (j : ℕ) :
    Summable (fun k : ℕ =>
      degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ)) := by
  by_cases hj : degDescFactorial 1 lam j = 0
  · have hzero_all : ∀ k : ℕ,
        degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ) = 0 := by
      intro k
      by_cases hkj : k < j
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkj]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hkj)
        have hadd := degDescFactorial_add (1 : ℝ) lam j i
        rw [hadd, hj]
        ring
    simp_rw [hzero_all]
    exact summable_zero
  · have hsum_j := summable_degDescFactorial_sub_nsmul h j hj
    have hmul : Summable (fun i : ℕ =>
        (degDescFactorial 1 lam j * α ^ j) *
          (degDescFactorial (1 - (j : ℝ) * lam) lam i * α ^ i / (i ! : ℝ))) :=
      hsum_j.mul_left (degDescFactorial 1 lam j * α ^ j)
    have hshift : Summable (fun i : ℕ =>
        degDescFactorial 1 lam (i + j) * (((i + j).descFactorial j : ℕ) : ℝ) *
          α ^ (i + j) / ((i + j)! : ℝ)) := by
      have heq : (fun i : ℕ =>
          degDescFactorial 1 lam (i + j) * (((i + j).descFactorial j : ℕ) : ℝ) *
            α ^ (i + j) / ((i + j)! : ℝ)) =
          fun i : ℕ => (degDescFactorial 1 lam j * α ^ j) *
            (degDescFactorial (1 - (j : ℝ) * lam) lam i * α ^ i / (i ! : ℝ)) := by
        ext i
        have hadd := degDescFactorial_add (1 : ℝ) lam j i
        rw [Nat.add_comm j i] at hadd
        rw [hadd, pow_add, ← descFactorial_mul_factorial_eq]
        have hfact_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        have hdesc_ne : (((i + j).descFactorial j : ℕ) : ℝ) ≠ 0 := by
          intro hzero
          have htot := descFactorial_mul_factorial_eq (i := i) (j := j)
          rw [hzero, zero_mul] at htot
          exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + j)) htot.symm
        field_simp
      rw [heq]
      exact hmul
    refine (summable_nat_add_iff j).mp ?_
    simpa [Nat.add_comm] using hshift

theorem tsum_degDescFactorial_mul_descFactorial {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) (j : ℕ) :
    (∑' k : ℕ, degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ)) =
      degDescFactorial 1 lam j * α ^ j * degExp (1 - (j : ℝ) * lam) lam α := by
  by_cases hj : degDescFactorial 1 lam j = 0
  · have hzero_all : ∀ k : ℕ,
        degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ) = 0 := by
      intro k
      by_cases hkj : k < j
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkj]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hkj)
        have hadd := degDescFactorial_add (1 : ℝ) lam j i
        rw [hadd, hj]
        ring
    simp_rw [hzero_all, hj]
    simp
  · have hsum := summable_degDescFactorial_mul_descFactorial h j
    rw [← hsum.sum_add_tsum_nat_add j]
    have hinit : ∑ k ∈ Finset.range j,
        degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hk]
    rw [hinit, zero_add]
    have heq : (fun i : ℕ =>
        degDescFactorial 1 lam (i + j) * (((i + j).descFactorial j : ℕ) : ℝ) *
          α ^ (i + j) / ((i + j)! : ℝ)) =
        fun i : ℕ => (degDescFactorial 1 lam j * α ^ j) *
          (degDescFactorial (1 - (j : ℝ) * lam) lam i * α ^ i / (i ! : ℝ)) := by
      ext i
      have hadd := degDescFactorial_add (1 : ℝ) lam j i
      rw [Nat.add_comm j i] at hadd
      rw [hadd, pow_add, ← descFactorial_mul_factorial_eq]
      have hfact_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hdesc_ne : (((i + j).descFactorial j : ℕ) : ℝ) ≠ 0 := by
        intro hzero
        have htot := descFactorial_mul_factorial_eq (i := i) (j := j)
        rw [hzero, zero_mul] at htot
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i + j)) htot.symm
      field_simp
    rw [heq, tsum_mul_left, degExp, mul_assoc]

theorem IsDegeneratePoissonParam.tsum_eq {lam α : ℝ} (h : IsDegeneratePoissonParam lam α) :
    (∑' k : ℕ, degDescFactorial 1 lam k * α ^ k / (k ! : ℝ)) = degExpOne lam α := by
  simpa [degExpOne] using tsum_degDescFactorial_mul_descFactorial h 0

private theorem bell_series_sum_eval {lam α : ℝ} (h : IsDegeneratePoissonParam lam α)
    (n : ℕ) (c : ℕ → ℝ) (f : ℕ → ℝ)
    (heq : f = fun k : ℕ => ∑ j ∈ Finset.range (n + 1),
      c j * (degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ))) :
    (degExpOne lam α)⁻¹ * (∑' k : ℕ, f k) =
      ∑ j ∈ Finset.range (n + 1),
        c j * degDescFactorial 1 lam j * (α / (1 + lam * α)) ^ j := by
  rw [heq, Summable.tsum_finsetSum (fun j _ =>
      (summable_degDescFactorial_mul_descFactorial h j).mul_left _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : degDescFactorial 1 lam j = 0
  · simp [tsum_mul_left, tsum_degDescFactorial_mul_descFactorial h j, hj]
  · rw [tsum_mul_left, tsum_degDescFactorial_mul_descFactorial h j, degExp_sub_nsmul_eq h j hj]
    have he_ne : degExpOne lam α ≠ 0 := h.degExpOne_ne_zero
    have h1a_ne : (1 + lam * α) ^ j ≠ 0 := pow_ne_zero j (ne_of_gt h.one_add_mul_pos)
    rw [div_pow]
    field_simp

/-- Summability and closed-form finite polynomial representation of the degenerate Bell
polynomials $\mathrm{Bel}_{n,\lambda}(\alpha)$:
$\mathrm{Bel}_{n,\lambda}(\alpha) = \sum_{j=0}^n S_{2,\lambda}(n, j) (1)_{j,\lambda}
\left(\frac{\alpha}{1 + \lambda\alpha}\right)^j$. -/
theorem summable_degBellPoly_series {lam α : ℝ} (h : IsDegeneratePoissonParam lam α) (n : ℕ) :
    Summable (fun k : ℕ =>
      degDescFactorial 1 lam k * degDescFactorial (k : ℝ) lam n * α ^ k / (k ! : ℝ)) := by
  have heq : (fun k : ℕ =>
      degDescFactorial 1 lam k * degDescFactorial (k : ℝ) lam n * α ^ k / (k ! : ℝ)) =
      fun k : ℕ => ∑ j ∈ Finset.range (n + 1),
        degStirlingSecond lam n j *
          (degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ)) := by
    ext k
    rw [degDescFactorial_eq_sum_degStirlingSecond (k : ℝ) lam n]
    simp_rw [degDescFactorial_one_eq_descFactorial, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]
  exact summable_sum fun j _ => (summable_degDescFactorial_mul_descFactorial h j).mul_left _

theorem degBellPoly_eq_sum_degStirlingSecond {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) (n : ℕ) :
    degBellPoly n lam α =
      ∑ j ∈ Finset.range (n + 1),
        degStirlingSecond lam n j * degDescFactorial 1 lam j *
          (α / (1 + lam * α)) ^ j := by
  refine bell_series_sum_eval h n (degStirlingSecond lam n) _ ?_
  ext k
  rw [degDescFactorial_eq_sum_degStirlingSecond (k : ℝ) lam n]
  simp_rw [degDescFactorial_one_eq_descFactorial, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

@[simp]
theorem degBellPoly_zero {lam α : ℝ} (h : IsDegeneratePoissonParam lam α) :
    degBellPoly 0 lam α = 1 := by
  rw [degBellPoly_eq_sum_degStirlingSecond h 0]
  simp

/-- Summability and closed-form finite polynomial representation of the dimorphic degenerate
Bell polynomials $B_{n,\lambda}(\alpha)$:
$B_{n,\lambda}(\alpha) = \sum_{j=0}^n S_2(n, j) (1)_{j,\lambda}
\left(\frac{\alpha}{1 + \lambda\alpha}\right)^j$. -/
theorem summable_dimorphicDegBellPoly_series {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) (n : ℕ) :
    Summable (fun k : ℕ =>
      degDescFactorial 1 lam k * α ^ k * (k : ℝ) ^ n / (k ! : ℝ)) := by
  have heq : (fun k : ℕ =>
      degDescFactorial 1 lam k * α ^ k * (k : ℝ) ^ n / (k ! : ℝ)) =
      fun k : ℕ => ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n j : ℝ) *
          (degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ)) := by
    ext k
    have hpow : ((k ^ n : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n j : ℝ) * ((k.descFactorial j : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n
    rw [Nat.cast_pow] at hpow
    rw [hpow]
    simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]
  exact summable_sum fun j _ => (summable_degDescFactorial_mul_descFactorial h j).mul_left _

theorem dimorphicDegBellPoly_eq_sum_stirlingSecond {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) (n : ℕ) :
    dimorphicDegBellPoly n lam α =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n j : ℝ) * degDescFactorial 1 lam j *
          (α / (1 + lam * α)) ^ j := by
  refine bell_series_sum_eval h n (fun j => (Nat.stirlingSecond n j : ℝ)) _ ?_
  ext k
  have hpow : ((k ^ n : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n j : ℝ) * ((k.descFactorial j : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n
  rw [Nat.cast_pow] at hpow
  rw [hpow]
  simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Summability and closed-form finite polynomial representation of the degenerate Lah-Bell
polynomials $B_{n,\lambda}^L(\alpha)$:
$B_{n,\lambda}^L(\alpha) = \sum_{j=0}^n L(n, j) (1)_{j,\lambda}
\left(\frac{\alpha}{1 + \lambda\alpha}\right)^j$. -/
theorem summable_degLahBellPoly_series {lam α : ℝ} (h : IsDegeneratePoissonParam lam α) (n : ℕ) :
    Summable (fun k : ℕ =>
      degDescFactorial 1 lam k * (k.ascFactorial n : ℝ) * α ^ k / (k ! : ℝ)) := by
  have heq : (fun k : ℕ =>
      degDescFactorial 1 lam k * (k.ascFactorial n : ℝ) * α ^ k / (k ! : ℝ)) =
      fun k : ℕ => ∑ j ∈ Finset.range (n + 1),
        (lahNumber n j : ℝ) *
          (degDescFactorial 1 lam k * ((k.descFactorial j : ℕ) : ℝ) * α ^ k / (k ! : ℝ)) := by
    ext k
    rw [← degDescFactorial_neg_one_eq_ascFactorial (R := ℝ) k n,
      ascFactorial_eq_sum_lahNumber_mul_descFactorial]
    simp_rw [degDescFactorial_one_eq_descFactorial, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]
  exact summable_sum fun j _ => (summable_degDescFactorial_mul_descFactorial h j).mul_left _

theorem degLahBellPoly_eq_sum_lahNumber {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) (n : ℕ) :
    degLahBellPoly n lam α =
      ∑ j ∈ Finset.range (n + 1),
        (lahNumber n j : ℝ) * degDescFactorial 1 lam j *
          (α / (1 + lam * α)) ^ j := by
  refine bell_series_sum_eval h n (fun j => (lahNumber n j : ℝ)) _ ?_
  ext k
  rw [← degDescFactorial_neg_one_eq_ascFactorial (R := ℝ) k n,
    ascFactorial_eq_sum_lahNumber_mul_descFactorial]
  simp_rw [degDescFactorial_one_eq_descFactorial, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

@[simp]
theorem degLahBellPoly_zero {lam α : ℝ} (h : IsDegeneratePoissonParam lam α) :
    degLahBellPoly 0 lam α = 1 := by
  rw [degLahBellPoly_eq_sum_lahNumber h 0]
  simp

/-- Classical Stirling-Lah connection identity:
$L(n, j) = \sum_{k=0}^n |S_1(n, k)| S_2(k, j)$. -/
theorem lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond (n j : ℕ) :
    lahNumber n j =
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst n k * Nat.stirlingSecond k j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp
  | succ n ih =>
    cases j with
    | zero =>
      rw [Finset.sum_range_succ']
      simp
    | succ j =>
      rw [Finset.sum_range_succ']
      simp only [Nat.stirlingFirst_succ_zero, zero_mul, add_zero, Nat.stirlingFirst_succ_succ]
      have hsplit : ∑ k ∈ Finset.range (n + 1),
            (n * Nat.stirlingFirst n (k + 1) + Nat.stirlingFirst n k) *
              Nat.stirlingSecond (k + 1) (j + 1) =
          n * (∑ k ∈ Finset.range (n + 1),
            Nat.stirlingFirst n (k + 1) * Nat.stirlingSecond (k + 1) (j + 1)) +
          ∑ k ∈ Finset.range (n + 1),
            Nat.stirlingFirst n k * Nat.stirlingSecond (k + 1) (j + 1) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit]
      have hshift : ∑ k ∈ Finset.range (n + 1),
            Nat.stirlingFirst n (k + 1) * Nat.stirlingSecond (k + 1) (j + 1) =
          ∑ k ∈ Finset.range (n + 1),
            Nat.stirlingFirst n k * Nat.stirlingSecond k (j + 1) := by
        let g : ℕ → ℕ := fun k => Nat.stirlingFirst n k * Nat.stirlingSecond k (j + 1)
        have hchg : ∑ k ∈ Finset.range (n + 1), g (k + 1) = ∑ k ∈ Finset.range (n + 1), g k := by
          rw [Finset.sum_range_succ (fun k => g (k + 1)) n, Finset.sum_range_succ' g n]
          have hg0 : g 0 = 0 := by simp [g]
          have hgn : g (n + 1) = 0 := by
            simp [g, Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self n)]
          rw [hg0, hgn]
        simpa [g] using hchg
      have hst2 : ∑ k ∈ Finset.range (n + 1),
            Nat.stirlingFirst n k * Nat.stirlingSecond (k + 1) (j + 1) =
          (j + 1) * (∑ k ∈ Finset.range (n + 1),
            Nat.stirlingFirst n k * Nat.stirlingSecond k (j + 1)) +
          ∑ k ∈ Finset.range (n + 1),
            Nat.stirlingFirst n k * Nat.stirlingSecond k j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.stirlingSecond_succ_succ]
        ring
      rw [hshift, hst2, ← ih (j + 1), ← ih j, lahNumber_succ_succ]
      ring

/-- Polynomial identity in **Theorem 6** of `arXiv:2106.13481`:
$B_{n,\lambda}^L(\alpha) = \sum_{k=0}^n B_{k,\lambda}(\alpha) |S_1(n, k)|$. -/
theorem degLahBellPoly_eq_sum_dimorphicDegBellPoly {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) (n : ℕ) :
    degLahBellPoly n lam α =
      ∑ k ∈ Finset.range (n + 1), dimorphicDegBellPoly k lam α * (Nat.stirlingFirst n k : ℝ) := by
  rw [degLahBellPoly_eq_sum_lahNumber h n]
  simp_rw [dimorphicDegBellPoly_eq_sum_stirlingSecond h, Finset.sum_mul]
  have htri : (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (Nat.stirlingSecond k j : ℝ) * degDescFactorial 1 lam j *
          (α / (1 + lam * α)) ^ j * (Nat.stirlingFirst n k : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        if j ≤ k then
          (Nat.stirlingSecond k j : ℝ) * degDescFactorial 1 lam j *
            (α / (1 + lam * α)) ^ j * (Nat.stirlingFirst n k : ℝ)
        else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp [Finset.mem_range] at hk ⊢
    omega
  rw [htri, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlah : (lahNumber n j : ℝ) =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirst n k : ℝ) * (Nat.stirlingSecond k j : ℝ) := by
    exact_mod_cast lahNumber_eq_sum_stirlingFirst_mul_stirlingSecond n j
  rw [hlah, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hjk
  · ring
  · have hlt : k < j := Nat.lt_of_not_ge hjk
    simp [Nat.stirlingSecond_eq_zero_of_lt hlt]

/-- **Theorem 7** (`n = 0` case) of `arXiv:2106.13481`:
$B_{0,\lambda}^{(L,0)}(x) = 1$. -/
@[simp]
theorem zeroTruncDegLahBellPoly_zero {lam α : ℝ} (h : IsDegeneratePoissonParam lam α) :
    zeroTruncDegLahBellPoly 0 lam α = 1 := by
  unfold zeroTruncDegLahBellPoly
  let g : ℕ → ℝ := fun k =>
    if k = 0 then 0 else degDescFactorial 1 lam k * (k.ascFactorial 0 : ℝ) * α ^ k / (k ! : ℝ)
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) h.summable
    · dsimp [g]
      split_ifs
      · exact le_rfl
      · simpa [Nat.ascFactorial_zero] using h.term_nonneg k
    · dsimp [g]
      split_ifs
      · exact h.term_nonneg k
      · simp
  change (degExpOne lam α - 1)⁻¹ * ∑' k : ℕ, g k = 1
  rw [← hg_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have hg0 : g 0 = 0 := by simp [g]
  have hgtail : (∑' i : ℕ, g (i + 1)) =
      ∑' i : ℕ, degDescFactorial 1 lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ) := by
    refine tsum_congr fun i => ?_
    simp [g, Nat.ascFactorial_zero]
  rw [hg0, zero_add, hgtail]
  have he : degExpOne lam α =
      1 + ∑' i : ℕ, degDescFactorial 1 lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ) := by
    unfold degExpOne degExp
    rw [← h.summable.sum_add_tsum_nat_add 1, Finset.sum_range_one]
    simp
  have hsub : (∑' i : ℕ, degDescFactorial 1 lam (i + 1) * α ^ (i + 1) / ((i + 1)! : ℝ)) =
      degExpOne lam α - 1 := by linarith
  rw [hsub, inv_mul_cancel₀ h.degExpOne_sub_one_ne_zero]

/-- **Theorem 7** (`n ≥ 1` case) of `arXiv:2106.13481`:
$B_{n,\lambda}^{(L,0)}(x) = \frac{1}{1 - (e_\lambda(x))^{-1}} B_{n,\lambda}^L(x)$ for $n \ge 1$. -/
theorem zeroTruncDegLahBellPoly_eq_of_pos {lam α : ℝ}
    (h : IsDegeneratePoissonParam lam α) {n : ℕ} (hn : 1 ≤ n) :
    zeroTruncDegLahBellPoly n lam α =
      (1 - (degExpOne lam α)⁻¹)⁻¹ * degLahBellPoly n lam α := by
  unfold zeroTruncDegLahBellPoly degLahBellPoly
  have hzero_term : Nat.ascFactorial 0 n = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact Nat.zero_ascFactorial m
  have htsum_eq : (∑' k : ℕ,
      if k = 0 then (0 : ℝ)
      else degDescFactorial 1 lam k * (k.ascFactorial n : ℝ) * α ^ k / (k ! : ℝ)) =
      ∑' k : ℕ, degDescFactorial 1 lam k * (k.ascFactorial n : ℝ) * α ^ k / (k ! : ℝ) := by
    refine tsum_congr fun k => ?_
    cases k with
    | zero => simp [hzero_term]
    | succ k => simp
  rw [htsum_eq]
  have he_ne : degExpOne lam α ≠ 0 := h.degExpOne_ne_zero
  have he1_ne : degExpOne lam α - 1 ≠ 0 := h.degExpOne_sub_one_ne_zero
  have hfactor : (degExpOne lam α - 1)⁻¹ = (1 - (degExpOne lam α)⁻¹)⁻¹ * (degExpOne lam α)⁻¹ := by
    have h1 : 1 - (degExpOne lam α)⁻¹ = (degExpOne lam α - 1) * (degExpOne lam α)⁻¹ := by
      field_simp
    rw [h1, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ he_ne, mul_one]
  rw [hfactor, mul_assoc]

end BellAndLahBell

end RealDegExp

end Papers.arxiv_2106_13481
