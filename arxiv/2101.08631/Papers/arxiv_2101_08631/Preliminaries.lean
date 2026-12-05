module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "Constructing
   totally $p$-adic numbers of small height", arXiv:2101.08631,
   https://arxiv.org/abs/2101.08631. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Polynomial.GaussNorm
import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.MahlerMeasure
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.RingTheory.Henselian.Basic

/-!
# Preliminaries for Constructing Totally p-adic Numbers of Small Height

This module formalizes four auxiliary results under standard Lean axioms, serving as the
analytic, lattice-theoretic, local-field, and height-theoretic building blocks for constructing
algebraic numbers of small height with prescribed local behavior:

1. **Simultaneous Diophantine approximation** (`Papers.«arxiv-2101.08631».prop_dirichlet`):
   given integers `x₀, ..., x_{n-1} > 1`, `ρ ≥ 3`, and `0 < ε < 1`, there exist positive integers
   `r` and `k₀, ..., k_{n-1}` with `ρ ≤ r ≤ x_i ^ k_i ≤ (1 + ε) * r` and an explicit logarithmic
   upper bound on each `k_i`.
2. **Small quotient representatives** (`Papers.«arxiv-2101.08631».prop_small_rep`):
   for a nonzero ideal `a` of the ring of integers `𝓞 K` of a number field `K` of degree `m`,
   there exists a complete set of representatives `A` of `𝓞 K ⧸ a` whose complex conjugates all
   have norm at most `deltaK K * N(a) ^ (1 / m)`.
3. **Additive valuation and Hensel's lemma** (`Papers.«arxiv-2101.08631».addVal` and
   `Papers.«arxiv-2101.08631».prop_hensel_val`):
   the additively normalized valuation `addVal E : E → WithTop ℤ` on a nonarchimedean local
   field `E`, its `@[simp]` arithmetic API, and a quantitative Hensel lifting criterion for
   approximate roots of polynomials over `E`.
4. **Height bound for a root of an integral polynomial**
   (`Papers.«arxiv-2101.08631».prop_min_root_height_of_splits` and
   `Papers.«arxiv-2101.08631».prop_min_root_height`):
   every monic polynomial `f ∈ (𝓞 K)[X]` of positive degree `m` whose coefficients have all
   archimedean conjugates bounded by `B ≥ 1` admits a root `α` with absolute logarithmic Weil
   height at most `log (B * √(m + 1)) / m`.
-/

public section

open scoped Pointwise WithZero nonZeroDivisors ENNReal

namespace Papers.arxiv_2101_08631

/-! ### Simultaneous Diophantine Approximation -/

private theorem log_one_add_pos {ε : ℝ} (hε0 : 0 < ε) : 0 < Real.log (1 + ε) :=
  Real.log_pos (by linarith)

private theorem one_lt_two_mul_log_nat {M : ℕ} (hM : 2 ≤ M) : 1 < 2 * Real.log (M : ℝ) := by
  have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlog : Real.log 2 ≤ Real.log (M : ℝ) := Real.log_le_log (by norm_num) h2M
  linarith [Real.log_two_gt_d9]

private theorem three_mul_log_one_add_lt_two_mul_log {ε ρ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hρ : 3 ≤ ρ) : 3 * Real.log (1 + ε) < 2 * Real.log ρ := by
  have h1 : 0 < (1 + ε) ^ 3 := by positivity
  have h2 : (1 + ε) ^ 3 < ρ ^ 2 := by
    have hlt : 1 + ε < 2 := by linarith
    have hpow1 : (1 + ε) ^ 3 < (2 : ℝ) ^ 3 := by gcongr
    have hpow2 : (2 : ℝ) ^ 3 < 3 ^ 2 := by norm_num
    have hpow3 : (3 : ℝ) ^ 2 ≤ ρ ^ 2 := by gcongr
    linarith
  calc 3 * Real.log (1 + ε)
      = Real.log ((1 + ε) ^ 3) := (Real.log_pow (1 + ε) 3).symm
    _ < Real.log (ρ ^ 2) := Real.log_lt_log h1 h2
    _ = 2 * Real.log ρ := Real.log_pow ρ 2

/-- Given integers `x₀, ..., x_{n-1} > 1`, `ρ ≥ 3`, and `0 < ε < 1`, there exist positive integers
`r` and `k₀, ..., k_{n-1}` such that `ρ ≤ r`, and for every `i`, `r ≤ x_i ^ k_i ≤ (1 + ε) * r`
and `k_i ≤ 2 ^ (2 * n + 1) * (log (max_j x_j)) ^ n * log ρ / (log x_i * (log (1 + ε)) ^ n)`. -/
theorem prop_dirichlet (n : ℕ) (x : Fin n → ℕ) (hx : ∀ i, 1 < x i) (ρ : ℝ) (hρ : 3 ≤ ρ)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (r : ℕ) (k : Fin n → ℕ), 0 < r ∧ (∀ i, 0 < k i) ∧ ρ ≤ (r : ℝ) ∧
      (∀ i, r ≤ (x i) ^ (k i)) ∧
      (∀ i, ((x i : ℝ) ^ (k i)) ≤ (1 + ε) * (r : ℝ)) ∧
      (∀ i, (k i : ℝ) ≤ 2 ^ (2 * n + 1) *
        (Real.log (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ x : ℕ)) ^ n * Real.log ρ /
        (Real.log (x i) * (Real.log (1 + ε)) ^ n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Nat.ceil ρ, Fin.elim0, ?_, fun i ↦ Fin.elim0 i, Nat.le_ceil ρ,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    exact Nat.ceil_pos.mpr (by linarith)
  · have hi0 : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let i₀ : Fin n := ⟨0, hn⟩
    let M : ℕ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ x
    have hsup_eq : ∀ i : Fin n, Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ x = M := by
      intro i
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le _ _ fun j hj ↦ Finset.le_sup' x hj
      · exact Finset.sup'_le _ _ fun j hj ↦ Finset.le_sup' x hj
    have hM2 : 2 ≤ M := by
      have h1 : 1 < x i₀ := hx i₀
      have h2 : x i₀ ≤ M := Finset.le_sup' x (Finset.mem_univ i₀)
      omega
    have hMpos : (0 : ℝ) < Real.log (M : ℝ) := by linarith [one_lt_two_mul_log_nat hM2]
    have hlogε_pos : 0 < Real.log (1 + ε) := log_one_add_pos hε0
    have hlog_cmp : 3 * Real.log (1 + ε) < 2 * Real.log ρ :=
      three_mul_log_one_add_lt_two_mul_log hε0 hε1 hρ
    have hlogρ_pos : 0 < Real.log ρ := by linarith
    have hlogε_lt_M : Real.log (1 + ε) < Real.log (M : ℝ) := by
      have h1 : 1 + ε < (M : ℝ) := by
        have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
        linarith
      exact Real.log_lt_log (by linarith) h1
    let Q : ℝ := 2 * (Real.log (M : ℝ) / Real.log (1 + ε)) + 1
    have hone_lt_div : 1 < Real.log (M : ℝ) / Real.log (1 + ε) := by
      rwa [lt_div_iff₀ hlogε_pos, one_mul]
    have hQ_gt_three : 3 < Q := by
      simp only [Q]
      linarith
    have hQ_gt_one : 1 < Q := by linarith
    have hQ_pos : 0 < Q := by linarith
    have hQ_le : Q ≤ 3 * Real.log (M : ℝ) / Real.log (1 + ε) := by
      calc Q = 2 * (Real.log (M : ℝ) / Real.log (1 + ε)) + 1 := rfl
        _ ≤ 2 * (Real.log (M : ℝ) / Real.log (1 + ε)) +
              Real.log (M : ℝ) / Real.log (1 + ε) := add_le_add_right hone_lt_div.le _
        _ = 3 * Real.log (M : ℝ) / Real.log (1 + ε) := by ring
    let α : Fin n → ℝ := fun i ↦ (4 / 3) * Real.log ρ / Real.log (x i)
    obtain ⟨kInt, q, hq_pos, hq_le, hk_approx⟩ := TauCeti.simultaneous_dirichlet α hQ_gt_one
    rw [Fintype.card_fin] at hq_le
    have hq_real : (1 : ℝ) ≤ (q : ℝ) := by
      have : (1 : ℤ) ≤ q := hq_pos
      exact_mod_cast this
    have hx_log_pos : ∀ i : Fin n, 0 < Real.log (x i : ℝ) := by
      intro i
      have h2 : (2 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hx i
      exact Real.log_pos (by linarith)
    have hx_log_le : ∀ i : Fin n, Real.log (x i : ℝ) ≤ Real.log (M : ℝ) := by
      intro i
      have hle : (x i : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast Finset.le_sup' x (Finset.mem_univ i)
      exact Real.log_le_log (by exact_mod_cast Nat.zero_lt_of_lt (hx i)) hle
    have hlog_err : ∀ i : Fin n,
        |(kInt i : ℝ) * Real.log (x i : ℝ) - (4 / 3) * Real.log ρ * (q : ℝ)| ≤
          Real.log (1 + ε) / 2 := by
      intro i
      have hli : 0 < Real.log (x i : ℝ) := hx_log_pos i
      have hmul : |(kInt i : ℝ) * Real.log (x i : ℝ) - (4 / 3) * Real.log ρ * (q : ℝ)| =
          Real.log (x i : ℝ) * |(kInt i : ℝ) - α i * (q : ℝ)| := by
        have hsub : (kInt i : ℝ) * Real.log (x i : ℝ) - (4 / 3) * Real.log ρ * (q : ℝ) =
            Real.log (x i : ℝ) * ((kInt i : ℝ) - α i * (q : ℝ)) := by
          simp only [α]
          field_simp [hli.ne']
        rw [hsub, abs_mul, abs_of_pos hli]
      rw [hmul]
      have h1 : Real.log (x i : ℝ) * |(kInt i : ℝ) - α i * (q : ℝ)| ≤
          Real.log (x i : ℝ) * Q⁻¹ :=
        mul_le_mul_of_nonneg_left (hk_approx i) hli.le
      have h2 : Real.log (x i : ℝ) * Q⁻¹ ≤ Real.log (M : ℝ) * Q⁻¹ :=
        mul_le_mul_of_nonneg_right (hx_log_le i) (inv_nonneg.mpr hQ_pos.le)
      have h3 : Real.log (M : ℝ) * Q⁻¹ ≤ Real.log (1 + ε) / 2 := by
        have hQ_lb : 2 * Real.log (M : ℝ) / Real.log (1 + ε) ≤ Q := by
          simp only [Q]
          rw [mul_div_assoc]
          linarith
        have hdiv_pos : 0 < 2 * Real.log (M : ℝ) / Real.log (1 + ε) := by positivity
        have hinv : Q⁻¹ ≤ (2 * Real.log (M : ℝ) / Real.log (1 + ε))⁻¹ :=
          inv_anti₀ hdiv_pos hQ_lb
        calc Real.log (M : ℝ) * Q⁻¹
            ≤ Real.log (M : ℝ) * (2 * Real.log (M : ℝ) / Real.log (1 + ε))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv hMpos.le
          _ = Real.log (1 + ε) / 2 := by
              field_simp [hMpos.ne']
      exact h1.trans (h2.trans h3)
    have hkInt_pos : ∀ i : Fin n, 0 < kInt i := by
      intro i
      by_contra hle
      push Not at hle
      have hk_nonpos : (kInt i : ℝ) ≤ 0 := by exact_mod_cast hle
      have hterm1 : (kInt i : ℝ) * Real.log (x i : ℝ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hk_nonpos (hx_log_pos i).le
      have hterm2 : (4 / 3) * Real.log ρ ≤ (4 / 3) * Real.log ρ * (q : ℝ) := by
        have h1 : (4 / 3) * Real.log ρ * 1 ≤ (4 / 3) * Real.log ρ * (q : ℝ) :=
          mul_le_mul_of_nonneg_left hq_real (by positivity)
        linarith
      have hdiff : Real.log (1 + ε) / 2 <
          (4 / 3) * Real.log ρ * (q : ℝ) - (kInt i : ℝ) * Real.log (x i : ℝ) := by
        linarith
      have habs : (4 / 3) * Real.log ρ * (q : ℝ) - (kInt i : ℝ) * Real.log (x i : ℝ) ≤
          |(kInt i : ℝ) * Real.log (x i : ℝ) - (4 / 3) * Real.log ρ * (q : ℝ)| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith [hlog_err i]
    let k : Fin n → ℕ := fun i ↦ (kInt i).toNat
    have hk_pos : ∀ i, 0 < k i := fun i ↦ Int.lt_toNat.mpr (hkInt_pos i)
    have hk_cast : ∀ i, (k i : ℝ) = (kInt i : ℝ) := by
      intro i
      have : ((k i : ℤ) : ℝ) = (kInt i : ℝ) := by
        rw [Int.toNat_of_nonneg (hkInt_pos i).le]
      exact_mod_cast this
    let r : ℕ := Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ (fun i ↦ (x i) ^ (k i))
    have hr_le : ∀ i, r ≤ (x i) ^ (k i) := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
    obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_inf' ⟨i₀, Finset.mem_univ i₀⟩
      (fun i ↦ (x i) ^ (k i))
    have hr_pos : 0 < r := by
      change 0 < Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ (fun i ↦ (x i) ^ (k i))
      rw [hi₁]
      exact pow_pos (Nat.zero_lt_of_lt (hx i₁)) (k i₁)
    have hr_eq : (r : ℝ) = (x i₁ : ℝ) ^ (k i₁) := by exact_mod_cast hi₁
    have hr_real_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have hlog_r : Real.log (r : ℝ) = (kInt i₁ : ℝ) * Real.log (x i₁ : ℝ) := by
      rw [hr_eq, Real.log_pow, hk_cast i₁]
    have hρ_le_r : ρ ≤ (r : ℝ) := by
      have herr := hlog_err i₁
      rw [← hlog_r] at herr
      have h1 : (4 / 3) * Real.log ρ * (q : ℝ) - Real.log (1 + ε) / 2 ≤ Real.log (r : ℝ) := by
        linarith [neg_abs_le (Real.log (r : ℝ) - (4 / 3) * Real.log ρ * (q : ℝ))]
      have hq2 : Real.log ρ ≤ Real.log ρ * (q : ℝ) :=
        le_mul_of_one_le_right hlogρ_pos.le hq_real
      have h2 : Real.log ρ < (4 / 3) * Real.log ρ * (q : ℝ) - Real.log (1 + ε) / 2 := by
        linarith
      have hlog_lt : Real.log ρ < Real.log (r : ℝ) := lt_of_lt_of_le h2 h1
      exact (Real.log_lt_log_iff (by linarith) hr_real_pos).mp hlog_lt |>.le
    have hx_le_mul_r : ∀ i : Fin n, ((x i : ℝ) ^ (k i)) ≤ (1 + ε) * (r : ℝ) := by
      intro i
      have hxik_pos : (0 : ℝ) < (x i : ℝ) ^ (k i) := by
        exact_mod_cast pow_pos (Nat.zero_lt_of_lt (hx i)) (k i)
      have hlog_diff : Real.log ((x i : ℝ) ^ (k i)) - Real.log (r : ℝ) ≤ Real.log (1 + ε) := by
        rw [Real.log_pow, hk_cast i, hlog_r]
        have hi_err := hlog_err i
        have hi₁_err := hlog_err i₁
        have hsub1 : (kInt i : ℝ) * Real.log (x i : ℝ) - (4 / 3) * Real.log ρ * (q : ℝ) ≤
            Real.log (1 + ε) / 2 := le_abs_self _ |>.trans hi_err
        have hsub2 : (4 / 3) * Real.log ρ * (q : ℝ) - (kInt i₁ : ℝ) * Real.log (x i₁ : ℝ) ≤
            Real.log (1 + ε) / 2 := by
          linarith [neg_abs_le ((kInt i₁ : ℝ) * Real.log (x i₁ : ℝ) -
            (4 / 3) * Real.log ρ * (q : ℝ))]
        linarith
      have hlog_le : Real.log ((x i : ℝ) ^ (k i)) ≤ Real.log ((1 + ε) * (r : ℝ)) := by
        rw [Real.log_mul (by linarith) hr_real_pos.ne']
        linarith
      exact (Real.log_le_log_iff hxik_pos (by positivity)).mp hlog_le
    have hk_ub : ∀ i : Fin n, (k i : ℝ) ≤ 2 ^ (2 * n + 1) *
        (Real.log (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ x : ℕ)) ^ n * Real.log ρ /
        (Real.log (x i) * (Real.log (1 + ε)) ^ n) := by
      intro i
      rw [hsup_eq i, hk_cast i]
      have hk1 : (1 : ℝ) ≤ (kInt i : ℝ) := by exact_mod_cast hkInt_pos i
      have happrox := hk_approx i
      have hk_le_add : (kInt i : ℝ) ≤ α i * (q : ℝ) + Q⁻¹ := by
        linarith [le_abs_self ((kInt i : ℝ) - α i * (q : ℝ))]
      have hinv_le_half : Q⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, one_div_le_one_div hQ_pos (by norm_num)]
        linarith
      have hinv_le_mul : Q⁻¹ ≤ α i * (q : ℝ) := by linarith
      have hk_le_two : (kInt i : ℝ) ≤ 2 * (α i * (q : ℝ)) := by linarith
      have hα_nonneg : 0 ≤ α i := by
        simp only [α]
        exact div_nonneg (by positivity) (hx_log_pos i).le
      have hq_pow : (q : ℝ) ≤ (3 * Real.log (M : ℝ) / Real.log (1 + ε)) ^ n :=
        hq_le.trans (pow_le_pow_left₀ hQ_pos.le hQ_le n)
      have hmul1 : 2 * (α i * (q : ℝ)) ≤
          2 * (α i * (3 * Real.log (M : ℝ) / Real.log (1 + ε)) ^ n) := by
        gcongr
      have hn1 : n = (n - 1) + 1 := by omega
      have h3pow : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
        nth_rw 1 [hn1]
        rw [pow_succ']
      have hpow_eq : 2 * (((4 / 3 : ℝ) * Real.log ρ / Real.log (x i)) *
          (3 * Real.log (M : ℝ) / Real.log (1 + ε)) ^ n) =
          (8 * (3 : ℝ) ^ (n - 1)) * (Real.log (M : ℝ)) ^ n * Real.log ρ /
            (Real.log (x i) * (Real.log (1 + ε)) ^ n) := by
        rw [div_pow, mul_pow, h3pow]
        ring
      have hconst_le : (8 * (3 : ℝ) ^ (n - 1)) ≤ 2 ^ (2 * n + 1) := by
        calc 8 * (3 : ℝ) ^ (n - 1)
            ≤ 8 * (4 : ℝ) ^ (n - 1) := by gcongr; norm_num
          _ = 2 ^ 3 * (2 ^ 2) ^ (n - 1) := by norm_num
          _ = 2 ^ (2 * n + 1) := by
              rw [← pow_mul, ← pow_add]
              congr 1
              omega
      calc (kInt i : ℝ)
          ≤ 2 * (α i * (q : ℝ)) := hk_le_two
        _ ≤ 2 * (α i * (3 * Real.log (M : ℝ) / Real.log (1 + ε)) ^ n) := hmul1
        _ = (8 * (3 : ℝ) ^ (n - 1)) * (Real.log (M : ℝ)) ^ n * Real.log ρ /
              (Real.log (x i) * (Real.log (1 + ε)) ^ n) := hpow_eq
        _ ≤ 2 ^ (2 * n + 1) * (Real.log (M : ℝ)) ^ n * Real.log ρ /
              (Real.log (x i) * (Real.log (1 + ε)) ^ n) := by
            gcongr
    exact ⟨r, k, hr_pos, hk_pos, hρ_le_r, hr_le, hx_le_mul_r, hk_ub⟩

/-! ### Small Representatives of Ideal Quotients -/

section SmallRep

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Module MeasureTheory

/-- The discriminant-and-degree constant `m^(3/2) * 2^(m(m-1)/2) * √|Δ_K|` appearing in the
bound for small representatives of residue classes of `𝓞 K`. -/
@[expose]
noncomputable def deltaK (K : Type*) [Field K] [NumberField K] : ℝ :=
  (Module.finrank ℚ K : ℝ) ^ ((3 : ℝ) / 2) *
    (2 : ℝ) ^ ((Module.finrank ℚ K * (Module.finrank ℚ K - 1) : ℕ) / (2 : ℝ)) *
    Real.sqrt |(NumberField.discr K : ℝ)|

theorem deltaK_def (K : Type*) [Field K] [NumberField K] :
    deltaK K = (Module.finrank ℚ K : ℝ) ^ ((3 : ℝ) / 2) *
      (2 : ℝ) ^ ((Module.finrank ℚ K * (Module.finrank ℚ K - 1) : ℕ) / (2 : ℝ)) *
      Real.sqrt |(NumberField.discr K : ℝ)| :=
  rfl

theorem deltaK_pos (K : Type*) [Field K] [NumberField K] : 0 < deltaK K := by
  simp only [deltaK]
  have hm : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hd : (NumberField.discr K : ℝ) ≠ 0 := by
    exact_mod_cast NumberField.discr_ne_zero K
  positivity

private theorem nat_le_two_pow_pred {m : ℕ} (hm : 1 ≤ m) : m ≤ 2 ^ (m - 1) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have ihk := ih hk
      have hk1 : (k + 1) - 1 = (k - 1) + 1 := by omega
      rw [hk1, pow_succ]
      omega

private theorem finrank_sq_div_two_le_deltaK_factor {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ 2 / 2 ≤
      (m : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ ((m * (m - 1) : ℕ) / (2 : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rcases eq_or_lt_of_le hm with rfl | hm2
  · norm_num
  · have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hpow1 : (m : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 2) := by
      conv_lhs => rw [← Real.rpow_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by norm_num)
    have hexp : ((m - 1 : ℕ) : ℝ) ≤ (m * (m - 1) : ℕ) / (2 : ℝ) := by
      have hnat : 2 * (m - 1) ≤ m * (m - 1) := Nat.mul_le_mul_right (m - 1) hm2
      have hreal : (2 : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hpow2 : (m : ℝ) ≤ (2 : ℝ) ^ ((m * (m - 1) : ℕ) / (2 : ℝ)) := by
      have h1 : (m : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by exact_mod_cast nat_le_two_pow_pred hm
      have h2 : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      have h3 : (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((m * (m - 1) : ℕ) / (2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      exact h1.trans (h2 ▸ h3)
    have hsq : (m : ℝ) ^ 2 / 2 ≤ (m : ℝ) ^ 2 := by nlinarith
    calc (m : ℝ) ^ 2 / 2
        ≤ (m : ℝ) * (m : ℝ) := by nlinarith
      _ ≤ (m : ℝ) ^ ((3 : ℝ) / 2) * (2 : ℝ) ^ ((m * (m - 1) : ℕ) / (2 : ℝ)) := by
          gcongr

private theorem exists_small_rep_quotient {K : Type*} [Field K] [NumberField K]
    (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) (q : 𝓞 K ⧸ a) :
    ∃ x : 𝓞 K, Ideal.Quotient.mk a x = q ∧
      ∀ σ : K →+* ℂ, ‖σ (x : K)‖ ≤
        deltaK K * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) := by
  classical
  obtain ⟨y₀, hy₀⟩ := Ideal.Quotient.mk_surjective q
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (a : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr ha)
  have hI : (I : FractionalIdeal (𝓞 K)⁰ K) = (a : FractionalIdeal (𝓞 K)⁰ K) := rfl
  let Λ := idealLattice K I
  let m : ℕ := Module.finrank ℚ K
  have hm_pos : 0 < m := Module.finrank_pos
  have hnorm_ge : ∀ v ∈ Λ, v ≠ 0 →
      (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / m) ≤ ‖v‖ := by
    intro v hvΛ hv0
    rw [mem_idealLattice] at hvΛ
    obtain ⟨y, hyI, rfl⟩ := hvΛ
    have hyI' : y ∈ (a : FractionalIdeal (𝓞 K)⁰ K) := by simpa [hI] using hyI
    obtain ⟨z, hza, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hyI'
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hv0
    have hdvd : (Ideal.absNorm a : ℤ) ∣ Algebra.norm ℤ z :=
      Ideal.absNorm_dvd_norm_of_mem hza
    have hnz : Algebra.norm ℤ z ≠ 0 := by
      intro h0
      have hq0 : Algebra.norm ℚ (z : K) = 0 := by
        rw [← Algebra.coe_norm_int]
        exact_mod_cast h0
      exact hz0 (Subtype.ext (Algebra.norm_eq_zero_iff.mp hq0))
    have habs_int : (Ideal.absNorm a : ℤ) ≤ |Algebra.norm ℤ z| := by
      rw [← dvd_abs] at hdvd
      exact Int.le_of_dvd (abs_pos.mpr hnz) hdvd
    have habs_le : (Ideal.absNorm a : ℝ) ≤ |Algebra.norm ℚ (z : K)| := by
      have hq : (Ideal.absNorm a : ℚ) ≤ |Algebra.norm ℚ (z : K)| := by
        rw [← Algebra.coe_norm_int]
        exact_mod_cast habs_int
      exact_mod_cast hq
    have hnorm_prod : |Algebra.norm ℚ (z : K)| =
        ∏ w : InfinitePlace K, (normAtPlace w (mixedEmbedding K (z : K))) ^ w.mult := by
      rw [← mixedEmbedding.norm_eq_norm, mixedEmbedding.norm_apply]
    have hle_pow : |Algebra.norm ℚ (z : K)| ≤ ‖mixedEmbedding K (z : K)‖ ^ m := by
      rw [hnorm_prod]
      change ∏ w : InfinitePlace K, (normAtPlace w (mixedEmbedding K (z : K))) ^ w.mult ≤
        ‖mixedEmbedding K (z : K)‖ ^ Module.finrank ℚ K
      rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (normAtPlace_nonneg w _) _) fun w _ ↦ ?_
      refine pow_le_pow_left₀ (normAtPlace_nonneg w _) ?_ _
      rw [norm_eq_sup'_normAtPlace]
      exact Finset.le_sup' (fun w' ↦ normAtPlace w' (mixedEmbedding K (z : K))) (Finset.mem_univ w)
    have hm_real_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have ha_nonneg : (0 : ℝ) ≤ Ideal.absNorm a := Nat.cast_nonneg _
    have hpow_le : (Ideal.absNorm a : ℝ) ≤ ‖mixedEmbedding K (z : K)‖ ^ m :=
      habs_le.trans hle_pow
    calc (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / m)
        ≤ (‖mixedEmbedding K (z : K)‖ ^ m) ^ ((1 : ℝ) / m) :=
          Real.rpow_le_rpow ha_nonneg hpow_le (by positivity)
      _ = ‖mixedEmbedding K (z : K)‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
            mul_one_div_cancel hm_real_pos.ne', Real.rpow_one]
  let B : ConvexBody (mixedSpace K) :=
    { carrier := Metric.closedBall 0 1
      convex' := convex_closedBall 0 1
      isCompact' := isCompact_closedBall 0 1
      nonempty' := ⟨0, Metric.mem_closedBall_self zero_le_one⟩ }
  have hB_coe : (B : Set (mixedSpace K)) = Metric.closedBall 0 1 := rfl
  have hB0 : (0 : mixedSpace K) ∈ interior (B : Set (mixedSpace K)) := by
    rw [hB_coe]
    exact mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds 0 zero_lt_one)
  have hBs : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    change x ∈ Metric.closedBall (0 : mixedSpace K) 1 at hx
    change -x ∈ Metric.closedBall (0 : mixedSpace K) 1
    simpa [dist_zero_right] using hx
  have hvol_real : volume.real (B : Set (mixedSpace K)) =
      (2 : ℝ) ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K := by
    have hset : (B : Set (mixedSpace K)) =
        (Set.univ.pi fun _ : {w : InfinitePlace K // InfinitePlace.IsReal w} ↦
          Metric.closedBall (0 : ℝ) 1) ×ˢ
        (Set.univ.pi fun _ : {w : InfinitePlace K // InfinitePlace.IsComplex w} ↦
          Metric.closedBall (0 : ℂ) 1) := by
      ext x
      rw [hB_coe, Metric.mem_closedBall, dist_zero_right, Prod.norm_def, sup_le_iff,
        pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one,
        Set.mem_prod, Set.mem_pi, Set.mem_pi]
      simp only [Set.mem_univ, forall_true_left, Metric.mem_closedBall, dist_zero_right]
    have hvol : volume (B : Set (mixedSpace K)) =
        (2 : ℝ≥0∞) ^ nrRealPlaces K * (NNReal.pi : ℝ≥0∞) ^ nrComplexPlaces K := by
      rw [hset, Measure.volume_eq_prod, Measure.prod_prod, volume_pi, volume_pi,
        Measure.pi_pi, Measure.pi_pi, Real.volume_closedBall, Complex.volume_closedBall]
      simp [nrRealPlaces, nrComplexPlaces]
    rw [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, ENNReal.coe_toReal, NNReal.coe_real_pi]
  have hdim : finrank ℝ (mixedSpace K) = m := mixedEmbedding.finrank K
  have hmin_le : ∀ i : Fin (finrank ℝ (mixedSpace K)),
      ZLattice.successiveMin Λ B i ≤
        (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / m) * Real.sqrt |(NumberField.discr K : ℝ)| := by
    intro i
    obtain ⟨u, hu_indep, hu_mem⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin Λ hB0
    have hgauge : ∀ x : mixedSpace K, gauge (B : Set (mixedSpace K)) x = ‖x‖ := by
      intro x
      rw [hB_coe, gauge_closedBall zero_le_one, div_one]
    have ha_pos : (0 : ℝ) < Ideal.absNorm a :=
      by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ha)
    have hmin_lb : ∀ j : Fin (finrank ℝ (mixedSpace K)),
        (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / m) ≤ ZLattice.successiveMin Λ B j := by
      intro j
      rw [← (hu_mem j).2, hgauge]
      exact hnorm_ge (u j) (hu_mem j).1 (hu_indep.ne_zero j)
    have hmin_pos : ∀ j, 0 < ZLattice.successiveMin Λ B j :=
      fun j ↦ ZLattice.successiveMin_pos Λ hB0 j
    have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume Λ volume hBs
    have hcov : ZLattice.covolume Λ =
        (Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K *
          Real.sqrt |(NumberField.discr K : ℝ)| := by
      rw [covolume_idealLattice, hI, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    have hpow_dim : (2 : ℝ) ^ finrank ℝ (mixedSpace K) =
        (2 : ℝ) ^ (nrRealPlaces K + 2 * nrComplexPlaces K) := by
      rw [hdim]
      change (2 : ℝ) ^ Module.finrank ℚ K = (2 : ℝ) ^ (nrRealPlaces K + 2 * nrComplexPlaces K)
      rw [← InfinitePlace.card_add_two_mul_card_eq_rank]
    have hprod_le : ∏ j, ZLattice.successiveMin Λ B j ≤
        (Ideal.absNorm a : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| := by
      rw [hvol_real, hcov, hpow_dim] at hmink
      have hvol_pos : (0 : ℝ) < (2 : ℝ) ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K := by
        positivity
      have h2pi : (2 : ℝ) / Real.pi ≤ 1 := by
        rw [div_le_one Real.pi_pos]
        exact Real.two_le_pi
      have h2pi_pow : ((2 : ℝ) / Real.pi) ^ nrComplexPlaces K ≤ 1 :=
        pow_le_one₀ (by positivity) h2pi
      have hcalc : (∏ j, ZLattice.successiveMin Λ B j) *
          ((2 : ℝ) ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K) ≤
          ((Ideal.absNorm a : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|) *
          ((2 : ℝ) ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K) := by
        calc (∏ j, ZLattice.successiveMin Λ B j) *
              ((2 : ℝ) ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K)
            ≤ 2 ^ (nrRealPlaces K + 2 * nrComplexPlaces K) *
                ((Ideal.absNorm a : ℝ) * (2⁻¹) ^ nrComplexPlaces K *
                  Real.sqrt |(NumberField.discr K : ℝ)|) := hmink
          _ = ((2 : ℝ) / Real.pi) ^ nrComplexPlaces K *
                ((Ideal.absNorm a : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|) *
                ((2 : ℝ) ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K) := by
              rw [pow_add, pow_mul, div_pow, inv_eq_one_div, one_div_pow]
              field_simp [Real.pi_ne_zero]
              rw [← pow_mul, mul_comm 2 (nrComplexPlaces K), pow_mul]
          _ ≤ 1 * ((Ideal.absNorm a : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|) *
                ((2 : ℝ) ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K) := by
              gcongr
          _ = ((Ideal.absNorm a : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)|) *
                ((2 : ℝ) ^ nrRealPlaces K * Real.pi ^ nrComplexPlaces K) := by ring
      exact le_of_mul_le_mul_right hcalc hvol_pos
    let L0 : ℝ := (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / m)
    have hL0_pos : 0 < L0 := Real.rpow_pos_of_pos ha_pos _
    have hsplit_prod : ZLattice.successiveMin Λ B i *
        L0 ^ (finrank ℝ (mixedSpace K) - 1) ≤ ∏ j, ZLattice.successiveMin Λ B j := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      refine mul_le_mul_of_nonneg_left ?_ (hmin_pos i).le
      have hcard : (Finset.univ.erase i).card = finrank ℝ (mixedSpace K) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      calc L0 ^ (finrank ℝ (mixedSpace K) - 1)
          = ∏ _j ∈ Finset.univ.erase i, L0 := by rw [Finset.prod_const, hcard]
        _ ≤ ∏ j ∈ Finset.univ.erase i, ZLattice.successiveMin Λ B j :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hL0_pos.le) fun j _ ↦ hmin_lb j
    have ha_split : (Ideal.absNorm a : ℝ) = L0 * L0 ^ (finrank ℝ (mixedSpace K) - 1) := by
      have hm1 : 1 + (finrank ℝ (mixedSpace K) - 1) = m := by
        rw [hdim]
        omega
      calc (Ideal.absNorm a : ℝ)
          = L0 ^ m := by
            simp only [L0, ← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le,
              one_div_mul_cancel (by exact_mod_cast hm_pos.ne' : (m : ℝ) ≠ 0), Real.rpow_one]
        _ = L0 ^ (1 + (finrank ℝ (mixedSpace K) - 1)) := by rw [hm1]
        _ = L0 * L0 ^ (finrank ℝ (mixedSpace K) - 1) := by rw [pow_add, pow_one]
    have hpow_pos : 0 < L0 ^ (finrank ℝ (mixedSpace K) - 1) := pow_pos hL0_pos _
    have hfinal : ZLattice.successiveMin Λ B i * L0 ^ (finrank ℝ (mixedSpace K) - 1) ≤
        (L0 * Real.sqrt |(NumberField.discr K : ℝ)|) * L0 ^ (finrank ℝ (mixedSpace K) - 1) := by
      calc ZLattice.successiveMin Λ B i * L0 ^ (finrank ℝ (mixedSpace K) - 1)
          ≤ ∏ j, ZLattice.successiveMin Λ B j := hsplit_prod
        _ ≤ (Ideal.absNorm a : ℝ) * Real.sqrt |(NumberField.discr K : ℝ)| := hprod_le
        _ = (L0 * Real.sqrt |(NumberField.discr K : ℝ)|) * L0 ^ (finrank ℝ (mixedSpace K) - 1) := by
            rw [ha_split]
            ring
    exact le_of_mul_le_mul_right hfinal hpow_pos
  obtain ⟨b, hb⟩ := ZLattice.exists_basis_mem_smul_successiveMin Λ hB0 hBs
  let bR := b.ofZLatticeBasis ℝ Λ
  let v₀ : mixedSpace K := mixedEmbedding K (y₀ : K)
  let r : Fin (finrank ℝ (mixedSpace K)) → ℝ := fun i ↦ bR.repr v₀ i
  let c : Fin (finrank ℝ (mixedSpace K)) → ℤ := fun i ↦ round (r i)
  let w : Λ := ∑ i, c i • b i
  have hw_mem : (w : mixedSpace K) ∈ Λ := w.2
  rw [mem_idealLattice] at hw_mem
  obtain ⟨z, hzI, hwz⟩ := hw_mem
  have hzI' : z ∈ (a : FractionalIdeal (𝓞 K)⁰ K) := by simpa [hI] using hzI
  obtain ⟨u, hua, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hzI'
  refine ⟨y₀ - u, ?_, ?_⟩
  · rw [map_sub, hy₀, Ideal.Quotient.eq_zero_iff_mem.mpr hua, sub_zero]
  · intro σ
    have hv₀_sum : v₀ = ∑ i, r i • (b i : mixedSpace K) := by
      have hsum := bR.sum_repr v₀
      refine hsum.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      simp [bR, r]
    have hw_sum : (w : mixedSpace K) = ∑ i, (c i : ℝ) • (b i : mixedSpace K) := by
      simp only [w, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [SetLike.val_smul, Int.cast_smul_eq_zsmul ℝ]
    have hdiff : mixedEmbedding K ((y₀ - u : 𝓞 K) : K) =
        ∑ i, (r i - (c i : ℝ)) • (b i : mixedSpace K) := by
      change mixedEmbedding K (algebraMap (𝓞 K) K (y₀ - u)) = _
      rw [map_sub (algebraMap (𝓞 K) K), map_sub]
      change v₀ - mixedEmbedding K (u : K) = _
      rw [hwz, hv₀_sum, hw_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sub_smul]
    have hbi_norm : ∀ i, ‖(b i : mixedSpace K)‖ ≤
        (m : ℝ) * ((Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / m) *
          Real.sqrt |(NumberField.discr K : ℝ)|) := by
      intro i
      have hmem := hb i
      rw [hB_coe, Set.mem_smul_set] at hmem
      obtain ⟨z₀, hz₀, hz₀_eq⟩ := hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hz₀
      have hmax_pos : 0 < max 1 ((((i : ℕ) : ℝ) + 1) / 2) := lt_max_of_lt_left one_pos
      have hmin_nonneg : 0 ≤ ZLattice.successiveMin Λ B i :=
        ZLattice.successiveMin_nonneg Λ B i
      have hnorm_bi : ‖(b i : mixedSpace K)‖ ≤
          max 1 ((((i : ℕ) : ℝ) + 1) / 2) * ZLattice.successiveMin Λ B i := by
        rw [← hz₀_eq, _root_.norm_smul, Real.norm_of_nonneg (mul_nonneg hmax_pos.le hmin_nonneg)]
        exact mul_le_of_le_one_right (mul_nonneg hmax_pos.le hmin_nonneg) hz₀
      have hi_lt : (i : ℕ) < m := hdim ▸ i.isLt
      have hmax_le : max 1 ((((i : ℕ) : ℝ) + 1) / 2) ≤ (m : ℝ) := by
        refine max_le (by exact_mod_cast hm_pos) ?_
        have hi1 : (((i : ℕ) : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hi_lt
        linarith
      exact hnorm_bi.trans
        (mul_le_mul hmax_le (hmin_le i) hmin_nonneg (by exact_mod_cast hm_pos.le))
    have hnorm_total : ‖mixedEmbedding K ((y₀ - u : 𝓞 K) : K)‖ ≤
        deltaK K * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / m) := by
      rw [hdiff]
      calc ‖∑ i, (r i - (c i : ℝ)) • (b i : mixedSpace K)‖
          ≤ ∑ i, ‖(r i - (c i : ℝ)) • (b i : mixedSpace K)‖ := norm_sum_le _ _
        _ = ∑ i, |r i - (c i : ℝ)| * ‖(b i : mixedSpace K)‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [_root_.norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ _i : Fin (finrank ℝ (mixedSpace K)),
              (1 / 2 : ℝ) * ((m : ℝ) * ((Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / m) *
                Real.sqrt |(NumberField.discr K : ℝ)|)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact mul_le_mul (abs_sub_round (r i)) (hbi_norm i) (norm_nonneg _) (by norm_num)
        _ = ((m : ℝ) ^ 2 / 2) * Real.sqrt |(NumberField.discr K : ℝ)| *
              (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
            ring
        _ ≤ deltaK K * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / m) := by
            simp only [deltaK]
            gcongr
            exact finrank_sq_div_two_le_deltaK_factor hm_pos
    let wσ : InfinitePlace K := InfinitePlace.mk σ
    have hσ_le : ‖σ ((y₀ - u : 𝓞 K) : K)‖ ≤ ‖mixedEmbedding K ((y₀ - u : 𝓞 K) : K)‖ := by
      have hw_eq : ‖σ ((y₀ - u : 𝓞 K) : K)‖ =
          normAtPlace wσ (mixedEmbedding K ((y₀ - u : 𝓞 K) : K)) := by
        rw [normAtPlace_apply]
        rfl
      rw [hw_eq, norm_eq_sup'_normAtPlace]
      exact Finset.le_sup' (fun w' ↦ normAtPlace w' (mixedEmbedding K ((y₀ - u : 𝓞 K) : K)))
        (Finset.mem_univ wσ)
    exact hσ_le.trans hnorm_total

/-- Given a nonzero ideal `a` of the ring of integers `𝓞 K` of a number field `K` of degree `m`,
there exists a finite subset `A` of `𝓞 K` mapping bijectively onto `𝓞 K ⧸ a` such that for
every `x ∈ A` and every complex embedding `σ : K →+* ℂ`,
`‖σ (x : K)‖ ≤ deltaK K * (Ideal.absNorm a : ℝ) ^ (1 / m)`. -/
theorem prop_small_rep {K : Type*} [Field K] [NumberField K] (a : Ideal (𝓞 K)) (ha : a ≠ ⊥) :
    ∃ A : Finset (𝓞 K),
      Function.Bijective (fun x : A ↦ Ideal.Quotient.mk a x.1) ∧
      ∀ x ∈ A, ∀ σ : K →+* ℂ,
        ‖σ (x : K)‖ ≤ deltaK K * (Ideal.absNorm a : ℝ) ^ ((1 : ℝ) / Module.finrank ℚ K) := by
  classical
  have hfin : Finite (𝓞 K ⧸ a) := Ring.HasFiniteQuotients.finiteQuotient ha
  let hft : Fintype (𝓞 K ⧸ a) := Fintype.ofFinite (𝓞 K ⧸ a)
  choose rep hrep_mk hrep_bound using fun q : 𝓞 K ⧸ a ↦ exists_small_rep_quotient a ha q
  refine ⟨Finset.univ.image rep, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ h
      rw [Finset.mem_image] at hx₁ hx₂
      obtain ⟨q₁, _, rfl⟩ := hx₁
      obtain ⟨q₂, _, rfl⟩ := hx₂
      dsimp only at h
      rw [hrep_mk q₁, hrep_mk q₂] at h
      subst h
      rfl
    · intro q
      exact ⟨⟨rep q, Finset.mem_image_of_mem rep (Finset.mem_univ q)⟩, hrep_mk q⟩
  · intro x hx σ
    rw [Finset.mem_image] at hx
    obtain ⟨q, _, rfl⟩ := hx
    exact hrep_bound q σ

end SmallRep

/-! ### Additive Normalized Valuation and Hensel's Lemma -/

section HenselVal

open IsLocalRing ValuativeRel Polynomial

/-- The additively normalized discrete valuation `v_E : E → WithTop ℤ` on a nonarchimedean local
field `E`, sending `0` to `⊤` and a nonzero element `x` to the additive normalized valuation of
`Units.mk0 x hx`. -/
noncomputable def addVal (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (x : E) : WithTop ℤ := by
  classical
  exact if h : x = 0 then ⊤ else ↑((TauCeti.normalizedValuation E (Units.mk0 x h)).toAdd)

@[simp]
theorem addVal_zero {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] : addVal E 0 = ⊤ := by
  rw [addVal]
  split_ifs with h
  · rfl
  · exact absurd rfl h

@[simp]
theorem addVal_coe {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (u : Eˣ) :
    addVal E (u : E) = ((TauCeti.normalizedValuation E u).toAdd : WithTop ℤ) := by
  rw [addVal]
  split_ifs with h
  · exact absurd h u.ne_zero
  · rw [Units.mk0_val]

private theorem addVal_of_ne_zero {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] {x : E} (hx : x ≠ 0) :
    addVal E x = ((TauCeti.normalizedValuation E (Units.mk0 x hx)).toAdd : WithTop ℤ) := by
  rw [addVal]
  split_ifs with h
  · exact absurd h hx
  · rfl

@[simp]
theorem addVal_mul {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (x y : E) :
    addVal E (x * y) = addVal E x + addVal E y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hxy : Units.mk0 (x * y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy := by
        ext
        rfl
      rw [addVal_of_ne_zero (mul_ne_zero hx hy), addVal_of_ne_zero hx, addVal_of_ne_zero hy,
        hxy, map_mul, toAdd_mul, WithTop.coe_add]

@[simp]
theorem addVal_one {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] : addVal E 1 = 0 := by
  simpa using addVal_coe (1 : Eˣ)

@[simp]
theorem addVal_pow {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (x : E) (n : ℕ) :
    addVal E (x ^ n) = n • addVal E x := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, addVal_mul, ih, succ_nsmul]

@[simp]
theorem addVal_neg {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (x : E) : addVal E (-x) = addVal E x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnx : Units.mk0 (-x) (neg_ne_zero.mpr hx) = -Units.mk0 x hx := by
      ext
      rfl
    rw [addVal_of_ne_zero (neg_ne_zero.mpr hx), addVal_of_ne_zero hx, hnx,
      TauCeti.normalizedValuation_neg]

@[simp]
theorem addVal_eq_top_iff {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (x : E) : addVal E x = ⊤ ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [addVal_of_ne_zero hx]
    simp [hx]

theorem addVal_add_min {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (x y : E) :
    min (addVal E x) (addVal E y) ≤ addVal E (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rcases eq_or_ne (x + y) 0 with hxy | hxy
      · simp [hxy]
      · rw [addVal_of_ne_zero hx, addVal_of_ne_zero hy, addVal_of_ne_zero hxy]
        have hle : min (TauCeti.normalizedValuation E (Units.mk0 x hx)).toAdd
            (TauCeti.normalizedValuation E (Units.mk0 y hy)).toAdd ≤
            (TauCeti.normalizedValuation E (Units.mk0 (x + y) hxy)).toAdd := by
          rcases le_total (TauCeti.normalizedValuation E (Units.mk0 x hx)).toAdd
              (TauCeti.normalizedValuation E (Units.mk0 y hy)).toAdd with h | h
          · rw [min_eq_left h, TauCeti.toAdd_normalizedValuation_le_iff_valuation_le]
            rw [TauCeti.toAdd_normalizedValuation_le_iff_valuation_le] at h
            exact (Valuation.map_add_le_max' (valuation E) x y).trans (max_le le_rfl h)
          · rw [min_eq_right h, TauCeti.toAdd_normalizedValuation_le_iff_valuation_le]
            rw [TauCeti.toAdd_normalizedValuation_le_iff_valuation_le] at h
            exact (Valuation.map_add_le_max' (valuation E) x y).trans (max_le h le_rfl)
        exact_mod_cast hle

theorem addVal_sub_min {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (x y : E) :
    min (addVal E x) (addVal E y) ≤ addVal E (x - y) := by
  rw [sub_eq_add_neg]
  simpa using addVal_add_min x (-y)

theorem addVal_add_eq_min {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] {x y : E} (h : addVal E x ≠ addVal E y) :
    addVal E (x + y) = min (addVal E x) (addVal E y) := by
  rcases lt_or_gt_of_ne h with hxy | hyx
  · rw [min_eq_left hxy.le]
    refine le_antisymm ?_ ((le_min le_rfl hxy.le).trans (addVal_add_min x y))
    have h1 := addVal_add_min (x + y) (-y)
    rw [add_neg_cancel_right, addVal_neg] at h1
    rcases le_total (addVal E (x + y)) (addVal E y) with hle | hle
    · rwa [min_eq_left hle] at h1
    · rw [min_eq_right hle] at h1
      exact absurd (hxy.trans_le h1) (lt_irrefl _)
  · rw [add_comm, min_comm, min_eq_left hyx.le]
    refine le_antisymm ?_ ((le_min le_rfl hyx.le).trans (addVal_add_min y x))
    have h1 := addVal_add_min (y + x) (-x)
    rw [add_neg_cancel_right, addVal_neg] at h1
    rcases le_total (addVal E (y + x)) (addVal E x) with hle | hle
    · rwa [min_eq_left hle] at h1
    · rw [min_eq_right hle] at h1
      exact absurd (hyx.trans_le h1) (lt_irrefl _)

theorem addVal_natCast_nonneg {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (n : ℕ) : (0 : WithTop ℤ) ≤ addVal E (n : E) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (le_min ih (by simp)).trans (addVal_add_min _ _)

theorem addVal_intCast_nonneg {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (n : ℤ) : (0 : WithTop ℤ) ≤ addVal E (n : E) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact addVal_natCast_nonneg k
  | negSucc k =>
    rw [Int.cast_negSucc (R := E) k, addVal_neg]
    exact_mod_cast addVal_natCast_nonneg (E := E) (k + 1)

theorem mem_integer_iff_zero_le_addVal {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (x : E) :
    x ∈ 𝒪[E] ↔ (0 : WithTop ℤ) ≤ addVal E x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [addVal_of_ne_zero hx]
    have h1 : x ∈ 𝒪[E] ↔ ((Units.mk0 x hx : Eˣ) : E) ∈ 𝒪[E] := Iff.rfl
    rw [h1, TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg]
    exact_mod_cast Iff.rfl

theorem mem_maximalIdeal_iff_one_le_addVal {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (x : 𝒪[E]) :
    x ∈ maximalIdeal 𝒪[E] ↔ (1 : WithTop ℤ) ≤ addVal E (x : E) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hxE : (x : E) ≠ 0 := fun h ↦ hx (Subtype.ext h)
    let u : Eˣ := Units.mk0 (x : E) hxE
    rw [addVal_of_ne_zero hxE, mem_maximalIdeal, mem_nonunits_iff,
      TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one]
    have hv0 : TauCeti.normalizedValuationWithZero E (x : E) =
        (TauCeti.normalizedValuation E u : ℤᵐ⁰) :=
      TauCeti.normalizedValuationWithZero_coe u
    rw [hv0]
    have h0 : 0 ≤ (TauCeti.normalizedValuation E u).toAdd :=
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg u).mp x.2
    have hunit : (TauCeti.normalizedValuation E u : ℤᵐ⁰) = 1 ↔
        (TauCeti.normalizedValuation E u).toAdd = 0 := by
      rw [← WithZero.coe_one, WithZero.coe_inj, ← toAdd_eq_zero]
    rw [hunit]
    have h1 : (1 : WithTop ℤ) ≤ ((TauCeti.normalizedValuation E u).toAdd : WithTop ℤ) ↔
        1 ≤ (TauCeti.normalizedValuation E u).toAdd := by
      exact_mod_cast Iff.rfl
    rw [h1]
    omega

private theorem addVal_coe_inv {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (u : Eˣ) :
    addVal E ((u⁻¹ : Eˣ) : E) = ((-((TauCeti.normalizedValuation E u).toAdd) : ℤ) : WithTop ℤ) := by
  rw [addVal_coe, map_inv, toAdd_inv]

private theorem coeff_comp_C_mul_X_add_C {R : Type*} [CommRing R] (f : R[X]) (β x₀ : R)
    (ν : ℕ) :
    (f.comp (Polynomial.C β * Polynomial.X + Polynomial.C x₀)).coeff ν =
      β ^ ν * (Polynomial.hasseDeriv ν f).eval x₀ := by
  have hcomp : Polynomial.C β * Polynomial.X + Polynomial.C x₀ =
      (Polynomial.X + Polynomial.C x₀).comp (Polynomial.C β * Polynomial.X) := by
    simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [hcomp, ← Polynomial.comp_assoc, ← Polynomial.taylor_apply]
  have hmul : ∀ (p : R[X]) (n : ℕ),
      (p.comp (Polynomial.C β * Polynomial.X)).coeff n = β ^ n * p.coeff n := by
    intro p n
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]
      ring
    | monomial m a =>
      rw [Polynomial.monomial_comp, Polynomial.coeff_monomial]
      have hterm : (Polynomial.C a * (Polynomial.C β * Polynomial.X) ^ m).coeff n =
          if n = m then a * β ^ m else 0 := by
        rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
          Polynomial.coeff_C_mul_X_pow]
      rw [hterm]
      by_cases h : n = m
      · subst h
        simp [mul_comm]
      · simp [h]
  rw [hmul, Polynomial.taylor_coeff]

private theorem addVal_lt_iff_add_one_le (m : ℤ) (w : WithTop ℤ) :
    (m : WithTop ℤ) < w ↔ ((m + 1 : ℤ) : WithTop ℤ) ≤ w := by
  cases w with
  | top => simp
  | coe k =>
    rw [WithTop.coe_lt_coe, WithTop.coe_le_coe]
    omega

private theorem nsmul_coe_withTop (n : ℕ) (b : ℤ) :
    n • (b : WithTop ℤ) = (((n : ℤ) * b : ℤ) : WithTop ℤ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

private theorem finset_sum_coeff_poly {R : Type*} [Semiring R] (s : Finset ℕ) (f : ℕ → R[X])
    (ν : ℕ) : (∑ k ∈ s, f k).coeff ν = ∑ k ∈ s, (f k).coeff ν := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

/-- **Quantitative Hensel's lemma**: if `f ∈ E[X]`, `x₀ ∈ E`, and `a, b ∈ ℤ` satisfy
`v(f(x₀)) > a + b`, `v(f'(x₀)) ≤ a`, and `v((hasseDeriv ν f)(x₀)) ≥ a - (ν - 1) * b` for all
`ν ≥ 2`, then there exists `x ∈ E` with `f(x) = 0` and `v(x - x₀) > b`. -/
theorem prop_hensel_val {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (f : E[X]) (x₀ : E) (a b : ℤ)
    (h1 : ((a + b : ℤ) : WithTop ℤ) < addVal E (f.eval x₀))
    (h2 : addVal E (f.derivative.eval x₀) ≤ (a : WithTop ℤ))
    (h3 : ∀ ν : ℕ, 2 ≤ ν →
      ((a - ((ν : ℤ) - 1) * b : ℤ) : WithTop ℤ) ≤
        addVal E ((Polynomial.hasseDeriv ν f).eval x₀)) :
    ∃ x : E, f.eval x = 0 ∧ (b : WithTop ℤ) < addVal E (x - x₀) := by
  have hder0 : f.derivative.eval x₀ ≠ 0 := by
    intro h0
    rw [h0, addVal_zero] at h2
    exact WithTop.coe_ne_top (top_le_iff.mp h2)
  let u_der : Eˣ := Units.mk0 (f.derivative.eval x₀) hder0
  let a₀ : ℤ := (TauCeti.normalizedValuation E u_der).toAdd
  have ha₀_le : a₀ ≤ a := by
    have h2' := h2
    rw [addVal_of_ne_zero hder0, WithTop.coe_le_coe] at h2'
    exact h2'
  obtain ⟨β, hβ⟩ := TauCeti.normalizedValuation_surjective (K := E) (Multiplicative.ofAdd b)
  have hβ_add : (TauCeti.normalizedValuation E β).toAdd = b := by
    rw [hβ, toAdd_ofAdd]
  let c : E := (β : E) * f.derivative.eval x₀
  have hc : c ≠ 0 := mul_ne_zero β.ne_zero hder0
  let uc : Eˣ := β * u_der
  have huc : (uc : E) = c := rfl
  have huc_add : (TauCeti.normalizedValuation E uc).toAdd = b + a₀ := by
    simp [uc, a₀, hβ_add]
  let g : E[X] :=
    Polynomial.C c⁻¹ * (f.comp (Polynomial.C (β : E) * Polynomial.X + Polynomial.C x₀))
  have hg_coeff : ∀ ν : ℕ,
      g.coeff ν = c⁻¹ * ((β : E) ^ ν * (Polynomial.hasseDeriv ν f).eval x₀) := by
    intro ν
    simp only [g, Polynomial.coeff_C_mul, coeff_comp_C_mul_X_add_C]
  have hinv_add : addVal E c⁻¹ = ((-(b + a₀) : ℤ) : WithTop ℤ) := by
    have h1' : (((uc⁻¹ : Eˣ) : E)) = c⁻¹ := by
      rw [Units.val_inv_eq_inv_val, huc]
    rw [← h1', addVal_coe_inv, huc_add]
  have hg0_val : (1 : WithTop ℤ) ≤ addVal E (g.coeff 0) := by
    rw [hg_coeff 0, pow_zero, one_mul, Polynomial.hasseDeriv_zero, LinearMap.id_apply,
      addVal_mul, hinv_add]
    have h1' := (addVal_lt_iff_add_one_le (a + b) (addVal E (f.eval x₀))).1 h1
    have hsum :
        (1 : WithTop ℤ) ≤ ((-(b + a₀) : ℤ) : WithTop ℤ) + ((a + b + 1 : ℤ) : WithTop ℤ) := by
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.2 (by omega)
    exact hsum.trans (by gcongr)
  have hg1_eq : g.coeff 1 = 1 := by
    rw [hg_coeff 1, pow_one, Polynomial.hasseDeriv_one]
    change c⁻¹ * c = 1
    exact inv_mul_cancel₀ hc
  have hg_int : ∀ ν : ℕ, g.coeff ν ∈ 𝒪[E] := by
    intro ν
    rw [mem_integer_iff_zero_le_addVal]
    rcases ν with _ | _ | ν'
    · exact le_trans (by decide : (0 : WithTop ℤ) ≤ 1) hg0_val
    · rw [hg1_eq, addVal_one]
    · have hν : 2 ≤ ν' + 2 := by omega
      rw [hg_coeff (ν' + 2), addVal_mul, addVal_mul, hinv_add, addVal_pow, addVal_coe (E := E) β,
        hβ_add, nsmul_coe_withTop]
      have h3' := h3 (ν' + 2) hν
      have hsum : (0 : WithTop ℤ) ≤ ((-(b + a₀) : ℤ) : WithTop ℤ) +
          ((((ν' + 2 : ℕ) : ℤ) * b : ℤ) : WithTop ℤ) +
          ((a - (((ν' + 2 : ℕ) : ℤ) - 1) * b : ℤ) : WithTop ℤ) := by
        rw [← WithTop.coe_add, ← WithTop.coe_add]
        exact WithTop.coe_le_coe.2 (by nlinarith)
      rw [← add_assoc]
      exact hsum.trans (by gcongr)
  let g₀ : (𝒪[E])[X] :=
    ∑ k ∈ g.support, Polynomial.C (⟨g.coeff k, hg_int k⟩ : 𝒪[E]) * Polynomial.X ^ k
  have hg₀_coeff : ∀ ν : ℕ, g₀.coeff ν = ⟨g.coeff ν, hg_int ν⟩ := by
    intro ν
    dsimp only [g₀]
    rw [finset_sum_coeff_poly]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact Subtype.ext (Polynomial.notMem_support_iff.1 h).symm
  have hg₀_map : g₀.map (algebraMap 𝒪[E] E) = g := by
    ext ν
    rw [Polynomial.coeff_map, hg₀_coeff ν]
    rfl
  have hg₀_zero : g₀.eval 0 ∈ maximalIdeal 𝒪[E] := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hg₀_coeff 0, mem_maximalIdeal_iff_one_le_addVal]
    exact hg0_val
  have hg₀_der : IsUnit (Ideal.Quotient.mk (maximalIdeal 𝒪[E]) (g₀.derivative.eval 0)) := by
    have hd : g₀.derivative.eval 0 = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
      ext
      simp [hg₀_coeff 1, hg1_eq]
    rw [hd, map_one]
    exact isUnit_one
  obtain ⟨x', hx'_root, hx'_mem⟩ :=
    Polynomial.exists_isRoot_sub_mem (J := maximalIdeal 𝒪[E]) g₀ hg₀_zero hg₀_der
  rw [sub_zero] at hx'_mem
  refine ⟨(β : E) * (x' : E) + x₀, ?_, ?_⟩
  · have hg_eval : g.eval (x' : E) = 0 := by
      rw [← hg₀_map, Polynomial.eval_map]
      change g₀.eval₂ (algebraMap 𝒪[E] E) (algebraMap 𝒪[E] E x') = 0
      rw [Polynomial.eval₂_hom, hx'_root.eq_zero, map_zero]
    simp only [g, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, mul_eq_zero, inv_eq_zero, hc, false_or] at hg_eval
    exact hg_eval
  · rw [add_sub_cancel_right, addVal_mul, addVal_coe (E := E) β, hβ_add]
    have hx'_val : (1 : WithTop ℤ) ≤ addVal E (x' : E) :=
      (mem_maximalIdeal_iff_one_le_addVal x').mp hx'_mem
    have hsum : (b : WithTop ℤ) + 1 = ((b + 1 : ℤ) : WithTop ℤ) := (WithTop.coe_add b 1).symm
    rw [addVal_lt_iff_add_one_le, ← hsum]
    gcongr

end HenselVal

/-! ### Height Bound for a Root of an Integral Polynomial -/

section MinRootHeight

open Polynomial NumberField Height Module

private theorem mulHeight₁_eq_prod_infinitePlace_of_isIntegral {M : Type*} [Field M] [NumberField M]
    {p : (𝓞 M)[X]} (hp : p.Monic) {r : M} (hr : (p.map (algebraMap (𝓞 M) M)).IsRoot r) :
    Height.mulHeight₁ r = ∏ v : InfinitePlace M, max (v r) 1 ^ v.mult := by
  have hint : IsIntegral (𝓞 M) r := ⟨p, hp, by simpa [eval₂_eq_eval_map] using hr⟩
  obtain ⟨r₀, hr₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hfin : ∀ w : FinitePlace M, max (w r) 1 = 1 := by
    intro w
    rw [max_eq_right_iff, ← hr₀, ← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
    exact FinitePlace.norm_le_one M w.maximalIdeal r₀
  rw [NumberField.mulHeight₁_eq, finprod_eq_one_of_forall_eq_one hfin, mul_one]

private theorem multiset_prod_finset_prod {α ι : Type*} [Fintype ι] (s : Multiset α)
    (f : ι → α → ℝ) :
    (s.map fun r ↦ ∏ v : ι, f v r).prod = ∏ v : ι, (s.map (f v)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih, Finset.prod_mul_distrib]

private theorem exists_root_absLogHeight₁_le_splittingField {K : Type*} [Field K] [NumberField K]
    (f : (𝓞 K)[X]) (hf : f.Monic) (hm : 0 < f.natDegree) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ i < f.natDegree, ∀ σ : K →+* ℂ, ‖σ (f.coeff i : K)‖ < B) :
    ∃ α : (f.map (algebraMap (𝓞 K) K)).SplittingField,
      (f.map (algebraMap (𝓞 K) (f.map (algebraMap (𝓞 K) K)).SplittingField)).IsRoot α ∧
      absLogHeight₁ α ≤ Real.log (B * Real.sqrt ((f.natDegree : ℝ) + 1)) / (f.natDegree : ℝ) := by
  classical
  let fK : K[X] := f.map (algebraMap (𝓞 K) K)
  let M := fK.SplittingField
  have hcharM : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have hfinM : FiniteDimensional ℚ M := FiniteDimensional.trans ℚ K M
  have hnfM : NumberField M := NumberField.mk
  let p : (𝓞 M)[X] := f.map (algebraMap (𝓞 K) (𝓞 M))
  have hp_monic : p.Monic := hf.map _
  have hp_deg : p.natDegree = f.natDegree := hf.natDegree_map _
  have hp_map : p.map (algebraMap (𝓞 M) M) = fK.map (algebraMap K M) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
  have hsplits : (p.map (algebraMap (𝓞 M) M)).Splits := by
    rw [hp_map]
    exact SplittingField.splits fK
  let roots : Multiset M := (p.map (algebraMap (𝓞 M) M)).aroots M
  have hidM : algebraMap M M = RingHom.id M := rfl
  have hroots_card : roots.card = f.natDegree := by
    dsimp only [roots]
    rw [aroots_def, hidM, Polynomial.map_id, ← hsplits.natDegree_eq_card_roots,
      hp_monic.natDegree_map, hp_deg]
  have hroots_ne : roots ≠ 0 := by
    rw [← Multiset.card_pos, hroots_card]
    exact hm
  have hprod_eq : p.map (algebraMap (𝓞 M) M) = (roots.map fun r ↦ X - C r).prod := by
    dsimp only [roots]
    rw [aroots_def, hidM, Polynomial.map_id]
    exact hsplits.eq_prod_roots_of_monic (hp_monic.map _)
  have hmahler_bound : ∀ v : InfinitePlace M,
      (roots.map fun r ↦ max (v r) 1).prod ≤ B * Real.sqrt ((f.natDegree : ℝ) + 1) := by
    intro v
    let qv : ℂ[X] := (p.map (algebraMap (𝓞 M) M)).map v.embedding
    have hqv_prod : qv = (roots.map fun r ↦ X - C (v.embedding r)).prod := by
      simp only [qv, hprod_eq, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hqv_mahler : qv.mahlerMeasure = (roots.map fun r ↦ max (v r) 1).prod := by
      rw [hqv_prod, prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map]
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ ?_)
      simp [mahlerMeasure_X_sub_C, v.norm_embedding_eq, max_comm]
    have hqv_deg : qv.natDegree = f.natDegree := by
      rw [(hp_monic.map _).natDegree_map, hp_monic.natDegree_map, hp_deg]
    have hqv_sup : qv.supNorm ≤ B := by
      rw [supNorm_eq_iSup]
      refine ciSup_le fun i ↦ ?_
      rcases lt_trichotomy i f.natDegree with hi | rfl | hi
      · have hcoeff : qv.coeff i =
            (v.embedding.comp (algebraMap K M)) (f.coeff i : K) := by
          simp only [qv, hp_map, coeff_map, RingHom.comp_apply, fK,
            RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
        rw [hcoeff]
        exact (hB i hi (v.embedding.comp (algebraMap K M))).le
      · have hlc : qv.coeff f.natDegree = 1 := by
          rw [← hqv_deg]
          exact (hp_monic.map _).map v.embedding |>.leadingCoeff
        rw [hlc, norm_one]
        exact hB1
      · have h0 : qv.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (hqv_deg ▸ hi)
        rw [h0, norm_zero]
        linarith
    have hlandau := qv.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm
    rw [hqv_mahler, hqv_deg] at hlandau
    calc (roots.map fun r ↦ max (v r) 1).prod
        ≤ Real.sqrt ((f.natDegree : ℝ) + 1) * qv.supNorm := hlandau
      _ ≤ Real.sqrt ((f.natDegree : ℝ) + 1) * B := by gcongr
      _ = B * Real.sqrt ((f.natDegree : ℝ) + 1) := mul_comm _ _
  have hprod_height : (roots.map Height.mulHeight₁).prod ≤
      (B * Real.sqrt ((f.natDegree : ℝ) + 1)) ^ Module.finrank ℚ M := by
    have hmap_eq : roots.map Height.mulHeight₁ =
        roots.map (fun r ↦ ∏ v : InfinitePlace M, max (v r) 1 ^ v.mult) := by
      refine Multiset.map_congr rfl fun r hr ↦ ?_
      exact mulHeight₁_eq_prod_infinitePlace_of_isIntegral hp_monic (mem_aroots.mp hr).2
    rw [hmap_eq, multiset_prod_finset_prod]
    simp_rw [Multiset.prod_map_pow]
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (Multiset.prod_nonneg fun x hx ↦ ?_) _)
      fun v _ ↦ pow_le_pow_left₀ (Multiset.prod_nonneg fun x hx ↦ ?_) (hmahler_bound v) _
    · obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hx
      exact zero_le_one.trans (le_max_right _ _)
    · obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hx
      exact zero_le_one.trans (le_max_right _ _)
  have hBsqrt_pos : 0 < B * Real.sqrt ((f.natDegree : ℝ) + 1) := by positivity
  have hprod_pos : 0 < (roots.map Height.mulHeight₁).prod := by
    refine Multiset.prod_pos fun x hx ↦ ?_
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hx
    exact Height.mulHeight₁_pos r
  have hlog_prod : (roots.map fun r ↦ Real.log (Height.mulHeight₁ r)).sum ≤
      Module.finrank ℚ M * Real.log (B * Real.sqrt ((f.natDegree : ℝ) + 1)) := by
    have h1 : Real.log ((roots.map Height.mulHeight₁).prod) ≤
        Real.log ((B * Real.sqrt ((f.natDegree : ℝ) + 1)) ^ Module.finrank ℚ M) :=
      Real.log_le_log hprod_pos hprod_height
    rw [Real.log_pow] at h1
    have h2 : Real.log ((roots.map Height.mulHeight₁).prod) =
        (roots.map fun r ↦ Real.log (Height.mulHeight₁ r)).sum := by
      change Real.log (roots.map Height.mulHeight₁).prod =
        (roots.map (Real.log ∘ Height.mulHeight₁)).sum
      rw [← Multiset.map_map]
      exact Real.log_multiset_prod fun x hx ↦ by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 hx
        exact (Height.mulHeight₁_pos r).ne'
    exact h2 ▸ h1
  have hdimM_pos : (0 : ℝ) < Module.finrank ℚ M := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := M)
  have hsum_abs : (roots.map absLogHeight₁).sum ≤
      Real.log (B * Real.sqrt ((f.natDegree : ℝ) + 1)) := by
    have hmap : roots.map absLogHeight₁ =
        roots.map (fun r ↦ Real.log (Height.mulHeight₁ r) * (Module.finrank ℚ M : ℝ)⁻¹) := by
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      rw [absLogHeight₁_eq_div, logHeight₁_eq_log_mulHeight₁, div_eq_mul_inv]
    rw [hmap, Multiset.sum_map_mul_right, ← div_eq_mul_inv]
    exact (div_le_iff₀ hdimM_pos).2 (by simpa [mul_comm] using hlog_prod)
  have hex_root : ∃ r ∈ roots,
      absLogHeight₁ r ≤ Real.log (B * Real.sqrt ((f.natDegree : ℝ) + 1)) / (f.natDegree : ℝ) := by
    by_contra hno
    push Not at hno
    let C : ℝ := Real.log (B * Real.sqrt ((f.natDegree : ℝ) + 1)) / (f.natDegree : ℝ)
    have hlt_sum : (roots.map fun _ ↦ C).sum < (roots.map absLogHeight₁).sum := by
      refine Multiset.sum_lt_sum_of_nonempty hroots_ne fun r hr ↦ hno r hr
    have hconst_sum : (roots.map fun _ ↦ C).sum =
        Real.log (B * Real.sqrt ((f.natDegree : ℝ) + 1)) := by
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hroots_card]
      have hm_ne : (f.natDegree : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      exact mul_div_cancel₀ _ hm_ne
    linarith
  obtain ⟨r, hr_mem, hr_height⟩ := hex_root
  refine ⟨r, ?_, hr_height⟩
  have hr_root := (mem_aroots.mp hr_mem).2
  rwa [hp_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hr_root

/-- Let `K` be a number field, `L` a field extension of `K`, `f ∈ (𝓞 K)[X]` a monic polynomial
of positive degree `m` that splits in `L`, and `B ≥ 1` a strict upper bound for `‖σ (f.coeff i)‖`
over all `i < m` and `σ : K →+* ℂ`. Then `f` has a root `α ∈ L` with absolute logarithmic
Weil height at most `log (B * √(m + 1)) / m`. -/
theorem prop_min_root_height_of_splits {K L : Type*} [Field K] [NumberField K]
    [Field L] [CharZero L] [Algebra K L] (f : (𝓞 K)[X]) (hf : f.Monic) (hm : 0 < f.natDegree)
    (hs : (f.map (algebraMap (𝓞 K) L)).Splits) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ i < f.natDegree, ∀ σ : K →+* ℂ, ‖σ (f.coeff i : K)‖ < B) :
    ∃ α : L, (f.map (algebraMap (𝓞 K) L)).IsRoot α ∧
      NumberField.absLogHeight₁ α ≤
        Real.log (B * Real.sqrt ((f.natDegree : ℝ) + 1)) / (f.natDegree : ℝ) := by
  obtain ⟨α₀, hα₀_root, hα₀_height⟩ :=
    exists_root_absLogHeight₁_le_splittingField f hf hm B hB1 hB
  have hsK : ((f.map (algebraMap (𝓞 K) K)).map (algebraMap K L)).Splits := by
    rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  let M := (f.map (algebraMap (𝓞 K) K)).SplittingField
  let φ : M →ₐ[K] L := Polynomial.SplittingField.lift (f.map (algebraMap (𝓞 K) K)) hsK
  refine ⟨φ α₀, ?_, ?_⟩
  · have hmapL : f.map (algebraMap (𝓞 K) L) =
        (f.map (algebraMap (𝓞 K) K)).map (algebraMap K L) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    have hmapM : f.map (algebraMap (𝓞 K) M) =
        (f.map (algebraMap (𝓞 K) K)).map (algebraMap K M) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [hmapL, ← φ.comp_algebraMap, ← Polynomial.map_map, ← hmapM]
    exact hα₀_root.map φ.toRingHom
  · rw [← AlgHom.coe_toRingHom φ, absLogHeight₁_map]
    exact hα₀_height

/-- Let `K` be a number field, `f ∈ (𝓞 K)[X]` a monic polynomial of positive degree `m`, and
`B ≥ 1` a strict upper bound for `‖σ (f.coeff i)‖` over all `i < m` and `σ : K →+* ℂ`. Then `f`
has a root `α` in `AlgebraicClosure K` with absolute logarithmic Weil height at most
`log (B * √(m + 1)) / m`. -/
theorem prop_min_root_height {K : Type*} [Field K] [NumberField K]
    (f : (𝓞 K)[X]) (hf : f.Monic) (hm : 0 < f.natDegree) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ i < f.natDegree, ∀ σ : K →+* ℂ, ‖σ (f.coeff i : K)‖ < B) :
    ∃ α : AlgebraicClosure K,
      Polynomial.IsRoot (f.map (algebraMap (𝓞 K) (AlgebraicClosure K))) α ∧
      NumberField.absLogHeight₁ α ≤
        Real.log (B * Real.sqrt ((f.natDegree : ℝ) + 1)) / (f.natDegree : ℝ) :=
  prop_min_root_height_of_splits f hf hm
    (IsAlgClosed.splits (f.map (algebraMap (𝓞 K) (AlgebraicClosure K)))) B hB1 hB

end MinRootHeight

end Papers.arxiv_2101_08631
