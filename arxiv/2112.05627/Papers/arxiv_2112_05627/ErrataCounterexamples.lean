module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Law of Large Numbers for Permanents of Random Constrained Matrices",
   arXiv:2112.05627 (2021-12-10), https://arxiv.org/abs/2112.05627. Original paper
   copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2112_05627.SecondMomentBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Counterexamples and Sharp Repairs for Compiled-Source Discrepancies

This module formalizes compiling counterexamples on genuine canonical carriers (together with sharp
repaired statements) for the two compiled-source typographical discrepancies in
`perm_bd_fin.tex`:

1. **Section 1, line 395**: in the homogeneous $0$--$1$ matrix discussion ($Z_{i,j} = 1$,
   $r_i = r$), the text prints $\mu_n = r^n \cdot \frac{n^n}{n!}$ instead of
   $\mu_n = r^n \cdot \frac{n!}{n^n}$ (the van der Waerden bound). For every $n \ge 2$ and
   $r \ge 1$, the two expressions differ strictly.
2. **Section 2, line 501 (proof of Proposition 1)**: the intermediate bound
   $(e + e^{-1}) \sum_{k=n-\log n}^n \bigl(\frac{2ne}{k r_{\mathrm{low}}}\bigr)^k$ omits the
   factor $\frac{\delta}{\nu^2}$ inside the $k$-th power (which is restored in the rightmost
   expression on line 501 and in `(\ref{del_9})`). On an explicit `61 × 61` constrained random
   matrix ensemble satisfying every standing and local hypothesis of Proposition 1 (including
   $r_i = 60 < 61$ and $r_{\mathrm{low}} \ge 6\delta/\nu^2$), the middle inequality fails strictly;
   restoring $\frac{\delta}{\nu^2}$ makes it hold unconditionally.

## Main declarations

* `Papers.arxiv_2112_05627.erratum_line395_discrepancy`,
  `Papers.arxiv_2112_05627.erratum_line395_fin2`,
  `Papers.arxiv_2112_05627.erratum_line395_repair`: strict discrepancy and repaired formula for
  line 395.
* `Papers.arxiv_2112_05627.erratum_line501_counterexample`: genuine `61 × 61` constrained random
  matrix ensemble satisfying `IsConstrainedRandomMatrix` and `6 * δ / ν^2 ≤ rLow` where the
  omitted-factor inequality in line 501 fails strictly.
* `Papers.arxiv_2112_05627.erratum_line501_repair`: unconditional repaired upper bound with
  `δ / ν^2` restored.

## Source correspondence

* `perm_bd_fin.tex`:
  - Section 1 (line 395): `erratum_line395_discrepancy`, `erratum_line395_fin2`,
    `erratum_line395_repair`.
  - Section 2 (line 501): `erratum_line501_counterexample`, `erratum_line501_repair`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2112_05627

open MeasureTheory ProbabilityTheory Finset

section Line395

private lemma factorial_lt_pow_self {n : ℕ} (hn : 2 ≤ n) : n.factorial < n ^ n := by
  have hfac_prod : n.factorial = ∏ i ∈ Finset.Icc 1 n, i := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    rfl
  have h1_not : 1 ∉ Finset.Icc 2 n := by simp
  have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hcard : (Finset.Icc 2 n).card = n - 1 := by
    rw [Nat.card_Icc]
    omega
  have hle : n.factorial ≤ n ^ (n - 1) := by
    rw [hfac_prod, hIcc, Finset.prod_insert h1_not, one_mul]
    calc ∏ i ∈ Finset.Icc 2 n, i
        ≤ ∏ _i ∈ Finset.Icc 2 n, n := Finset.prod_le_prod fun i hi ↦ (Finset.mem_Icc.mp hi).2
      _ = n ^ (n - 1) := by rw [Finset.prod_const, hcard]
  have hpow_lt : n ^ (n - 1) < n ^ n :=
    Nat.pow_lt_pow_right (by omega : 1 < n) (by omega : n - 1 < n)
  exact lt_of_le_of_lt hle hpow_lt

/-- **Discrepancy in `perm_bd_fin.tex`, Section 1, line 395**:
for every $n \ge 2$ and $r \ge 1$, the true homogeneous mean
$\mu_n = r^n \frac{n!}{n^n}$ is strictly less than the printed expression
$r^n \frac{n^n}{n!}$. -/
theorem erratum_line395_discrepancy {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    constrainedMean (fun _ : Fin n ↦ r) 1 < (r : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by
  rw [constrainedMean_const_one]
  have hr_pos : (0 : ℝ) < (r : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hr) n
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (by omega)) n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hlt : (n.factorial : ℝ) < (n : ℝ) ^ n := by exact_mod_cast factorial_lt_pow_self hn
  have h1 : (n.factorial : ℝ) / (n : ℝ) ^ n < 1 := (div_lt_one hn_pos).mpr hlt
  have h2 : 1 < (n : ℝ) ^ n / (n.factorial : ℝ) := (one_lt_div hfac_pos).mpr hlt
  exact mul_lt_mul_of_pos_left (h1.trans h2) hr_pos

/-- Concrete $n = 2$, $r = 1$ discrepancy witness for `perm_bd_fin.tex`, Section 1, line 395. -/
theorem erratum_line395_fin2 :
    constrainedMean (fun _ : Fin 2 ↦ 1) 1 = 1 / 2 ∧
      ((1 : ℝ) ^ 2 * ((2 : ℝ) ^ 2 / ((2 : ℕ).factorial : ℝ)) = 2) := by
  rw [constrainedMean_const_one]
  norm_num [Nat.factorial]

/-- **Repaired identity for `perm_bd_fin.tex`, Section 1, line 395**:
for $Z_{i,j} = 1$ and constant row sum $r$, $\mu_n = r^n \frac{n!}{n^n}$. -/
theorem erratum_line395_repair (n r : ℕ) :
    constrainedMean (fun _ : Fin n ↦ r) 1 = (r : ℝ) ^ n * ((n.factorial : ℝ) / (n : ℝ) ^ n) :=
  constrainedMean_const_one

end Line395

section Line501

private lemma factorial_le_pow_self (k : ℕ) : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  have hfac : k.factorial = ∏ i ∈ Finset.Icc 1 k, i := by
    rw [← Finset.prod_Ico_id_eq_factorial]
    rfl
  have hnat : k.factorial ≤ k ^ k := by
    rw [hfac]
    calc ∏ i ∈ Finset.Icc 1 k, i
        ≤ ∏ _i ∈ Finset.Icc 1 k, k := Finset.prod_le_prod fun i hi ↦ (Finset.mem_Icc.mp hi).2
      _ = k ^ k := by simp
  exact_mod_cast hnat

/-- **Counterexample for `perm_bd_fin.tex`, Section 2, line 501**:
on the genuine `61 × 61` constrained random matrix ensemble with row counts `r _ = 60` and i.i.d.
entries $Z_{i,j} \in \{100, 1\}$ with probabilities $(1/10, 9/10)$ (so $\nu = 10.9$,
$\delta = 1000.9$, $\delta/\nu^2 \approx 8.424$, and $r_{\mathrm{low}} = 60 \ge 6\delta/\nu^2$),
all hypotheses of Proposition 1 hold, while for every $m$ in the tail band
$\lfloor 61 - \log 61 \rfloor \le m \le 61$ the middle inequality of line 501
(with $\delta/\nu^2$ omitted) fails strictly. -/
theorem erratum_line501_counterexample :
    let n : ℕ := 61
    let hn : 1 ≤ n := by omega
    let r : Fin n → ℕ := fun _ ↦ 60
    let p : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
    let P := twoPointMatrixLaw n r 100 1 p
    let X := twoPointConstrainedX (n := n)
    let Z := twoPointConstrainedZ (n := n)
    let ν := ∫ ω, Z ω ⟨0, hn⟩ ⟨0, hn⟩ ∂P
    let δ := ∫ ω, (Z ω ⟨0, hn⟩ ⟨0, hn⟩) ^ 2 ∂P
    let rLow := rowCountMin hn r
    let rUp := rowCountMax hn r
    let β := betaUp n rLow rUp ν δ
    IsConstrainedRandomMatrix P hn r X Z ∧
      6 * δ / ν ^ 2 ≤ (rLow : ℝ) ∧
      ∀ m : ℕ, Nat.floor ((n : ℝ) - Real.log n) ≤ m → m ≤ n →
        (Real.exp 1 + Real.exp (-1)) *
            ∑ k ∈ Finset.Icc m n,
              (2 * (n : ℝ) * Real.exp 1 / ((k : ℝ) * (rLow : ℝ))) ^ k <
          (Real.exp 1 + Real.exp (-1)) *
            ∑ k ∈ Finset.Icc m n, β ^ k / (k.factorial : ℝ) := by
  intro n hn r p P X Z ν δ rLow rUp β
  have hr : ∀ i : Fin n, 1 ≤ r i ∧ r i ≤ n := fun _ ↦ by dsimp [r, n]; omega
  have hr_le : ∀ i : Fin n, r i ≤ n := fun i ↦ (hr i).2
  have hmat : IsConstrainedRandomMatrix P hn r X Z :=
    isConstrainedRandomMatrix_twoPoint hn hr (by norm_num) (by norm_num) p
  have hν : ν = 109 / 10 := by
    have hInt :
        ν = ((p : ℝ) * 100 + (1 - (p : ℝ)) * 1) := by
      simpa [ν, P, Z] using integral_twoPointConstrainedZ hn hr_le 100 1 p
    rw [hInt]
    norm_num [p]
  have hδ : δ = 10009 / 10 := by
    have hInt :
        δ = ((p : ℝ) * 100 ^ 2 + (1 - (p : ℝ)) * 1 ^ 2) := by
      simpa [δ, P, Z] using integral_twoPointConstrainedZ_sq hn hr_le 100 1 p
    rw [hInt]
    norm_num [p]
  have hrLow_eq : rLow = 60 := rowCountMin_const hn 60
  have hrUp_eq : rUp = 60 := rowCountMax_const hn 60
  have h6 : 6 * δ / ν ^ 2 ≤ (rLow : ℝ) := by
    rw [hν, hδ, hrLow_eq]
    norm_num
  have hβ_eq : β = 6005400 / 700979 := by
    dsimp [β]
    rw [betaUp_def, hν, hδ, hrLow_eq, hrUp_eq]
    norm_num [n]
  refine ⟨hmat, h6, fun m hm_lo hm_hi ↦ ?_⟩
  have he_lt : Real.exp 1 < 2.7183 := by linarith [Real.exp_one_lt_d9]
  have he_gt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog_lt : Real.log (61 : ℝ) < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    calc (61 : ℝ) < (2.718 : ℝ) ^ 5 := by norm_num
      _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he_gt.le 5
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hm_ge_56 : 56 ≤ m := by
    have hfl_lt := Nat.lt_floor_add_one ((n : ℝ) - Real.log n)
    have h56 : (56 : ℝ) < (n : ℝ) - Real.log n := by dsimp [n]; linarith
    have hfl_real : (55 : ℝ) < (Nat.floor ((n : ℝ) - Real.log n) : ℝ) := by linarith
    have hfl_nat : 55 < Nat.floor ((n : ℝ) - Real.log n) := by exact_mod_cast hfl_real
    omega
  have hpre_pos : 0 < Real.exp 1 + Real.exp (-1) :=
    add_pos (Real.exp_pos 1) (Real.exp_pos (-1))
  refine mul_lt_mul_of_pos_left ?_ hpre_pos
  have hne : (Finset.Icc m n).Nonempty := ⟨n, Finset.mem_Icc.mpr ⟨hm_hi, le_rfl⟩⟩
  refine Finset.sum_lt_sum_of_nonempty hne fun k hk ↦ ?_
  have hk_bounds : 56 ≤ k ∧ k ≤ 61 := by
    have := Finset.mem_Icc.mp hk
    dsimp [n] at this
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_lt : 2 * (n : ℝ) * Real.exp 1 / ((k : ℝ) * (rLow : ℝ)) < β / (k : ℝ) := by
    have h1 : 2 * (n : ℝ) * Real.exp 1 / (rLow : ℝ) < β := by
      rw [hrLow_eq, hβ_eq]
      dsimp [n]
      linarith [he_lt]
    calc 2 * (n : ℝ) * Real.exp 1 / ((k : ℝ) * (rLow : ℝ))
        = (2 * (n : ℝ) * Real.exp 1 / (rLow : ℝ)) / (k : ℝ) := by ring
      _ < β / (k : ℝ) := div_lt_div_of_pos_right h1 hk_pos
  have hbase_nn : 0 ≤ 2 * (n : ℝ) * Real.exp 1 / ((k : ℝ) * (rLow : ℝ)) := by
    rw [hrLow_eq]
    positivity
  have hpow_lt :
      (2 * (n : ℝ) * Real.exp 1 / ((k : ℝ) * (rLow : ℝ))) ^ k < (β / (k : ℝ)) ^ k :=
    pow_lt_pow_left₀ hbase_lt hbase_nn (by omega : k ≠ 0)
  have hfac_le : (β / (k : ℝ)) ^ k ≤ β ^ k / (k.factorial : ℝ) := by
    rw [div_pow]
    refine div_le_div_of_nonneg_left (by rw [hβ_eq]; positivity)
      (Nat.cast_pos.mpr (Nat.factorial_pos k)) (factorial_le_pow_self k)
  exact hpow_lt.trans_le hfac_le

/-- **Repaired inequality for `perm_bd_fin.tex`, Section 2, line 501**:
with the missing factor $\frac{\delta}{\nu^2}$ restored,
$(e + e^{-1}) \sum_{k=m}^n \frac{\beta_{\mathrm{up}}^k}{k!} \le
(e + e^{-1}) \sum_{k=m}^n \bigl(\frac{2ne\delta}{k r_{\mathrm{low}}\nu^2}\bigr)^k$
holds unconditionally whenever `1 ≤ m`, `2 ≤ n`, and `2 ≤ rLow`. -/
theorem erratum_line501_repair {n m rLow rUp : ℕ} {ν δ : ℝ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hrLow : 2 ≤ rLow) (hrLe : rLow ≤ rUp) (hν : 0 < ν) (hδ : 0 ≤ δ) :
    (Real.exp 1 + Real.exp (-1)) *
        ∑ k ∈ Finset.Icc m n, (betaUp n rLow rUp ν δ) ^ k / (k.factorial : ℝ) ≤
      (Real.exp 1 + Real.exp (-1)) *
        ∑ k ∈ Finset.Icc m n,
          (2 * (n : ℝ) * Real.exp 1 * δ / ((k : ℝ) * (rLow : ℝ) * ν ^ 2)) ^ k := by
  have hpre_nn : 0 ≤ Real.exp 1 + Real.exp (-1) :=
    add_nonneg (Real.exp_pos 1).le (Real.exp_pos (-1)).le
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) hpre_nn
  have hk1 : 1 ≤ k := le_trans hm (Finset.mem_Icc.mp hk).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hrUp2 : (2 : ℝ) ≤ (rUp : ℝ) := by exact_mod_cast (hrLow.trans hrLe)
  have hrLow_pos : (0 : ℝ) < (rLow : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrUp1_pos : (0 : ℝ) < (rUp : ℝ) - 1 := by linarith
  have hν2_pos : 0 < ν ^ 2 := sq_pos_of_pos hν
  have hβ_le : betaUp n rLow rUp ν δ ≤ 2 * (n : ℝ) * δ / ((rLow : ℝ) * ν ^ 2) := by
    rw [betaUp_def]
    have hrr : (rUp : ℝ) / ((rUp : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hrUp1_pos]
      linarith
    have hn1 : (n : ℝ) - 1 ≤ (n : ℝ) := by linarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    calc δ * (rUp : ℝ) * ((n : ℝ) - 1) / (ν ^ 2 * (rLow : ℝ) * ((rUp : ℝ) - 1))
        = (δ / ((rLow : ℝ) * ν ^ 2)) * ((rUp : ℝ) / ((rUp : ℝ) - 1)) * ((n : ℝ) - 1) := by
          field_simp
      _ ≤ (δ / ((rLow : ℝ) * ν ^ 2)) * 2 * (n : ℝ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hrr (by positivity)) hn1 hn_nn
            (by positivity)
      _ = 2 * (n : ℝ) * δ / ((rLow : ℝ) * ν ^ 2) := by ring
  have hβ_nn : 0 ≤ betaUp n rLow rUp ν δ := by
    rw [betaUp_def]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    positivity
  have hfac_stirling : (k : ℝ) ^ k * Real.exp (-(k : ℝ)) ≤ (k.factorial : ℝ) := by
    have hpow := Real.pow_div_factorial_le_exp (k : ℝ) hk_pos.le k
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), mul_comm]
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hpow
    linarith
  have hinv_fac : 1 / (k.factorial : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    have h1 : (1 : ℝ) / (k.factorial : ℝ) ≤ 1 / ((k : ℝ) ^ k * Real.exp (-(k : ℝ))) :=
      one_div_le_one_div_of_le (by positivity) hfac_stirling
    refine h1.trans_eq ?_
    rw [div_pow, Real.exp_neg, ← Real.exp_nat_mul, mul_one]
    field_simp
  calc (betaUp n rLow rUp ν δ) ^ k / (k.factorial : ℝ)
      = (betaUp n rLow rUp ν δ) ^ k * (1 / (k.factorial : ℝ)) := by ring
    _ ≤ (2 * (n : ℝ) * δ / ((rLow : ℝ) * ν ^ 2)) ^ k * (Real.exp 1 / (k : ℝ)) ^ k :=
        mul_le_mul (pow_le_pow_left₀ hβ_nn hβ_le k) hinv_fac (by positivity) (by positivity)
    _ = (2 * (n : ℝ) * Real.exp 1 * δ / ((k : ℝ) * (rLow : ℝ) * ν ^ 2)) ^ k := by
        rw [← mul_pow]
        congr 1
        ring

end Line501

end Papers.arxiv_2112_05627
