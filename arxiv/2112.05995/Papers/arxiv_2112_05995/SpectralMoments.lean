module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Jianfeng Yao, Wangjun Yuan,
   "On spectral distribution of sample covariance matrices from large dimensional and large
   k-fold tensor products", arXiv:2112.05995, https://arxiv.org/abs/2112.05995, DOI:
   https://doi.org/10.1214/22-ejp825. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Papers.arxiv_2112_05995.Defs
public import Papers.arxiv_2112_05995.DeltaGraphs
public import Papers.arxiv_2112_05995.TensorExpectations
public import Papers.arxiv_2112_05995.DeltaCounting
import Mathlib.Data.Fintype.CardEmbedding
import Papers.arxiv_2112_05995.VarianceBounds

/-!
# Spectral Moment Limits for Large Tensor-Product Sample Covariance Matrices

This module proves the falling-factorial and complex exponential asymptotic estimates, reduces the
inner row-index sum of single-factor graph expectations to canonical sequences, evaluates the
$O(n^{-2})$ expansion of `innerGraphSum` on $\mathcal{C}_{s,p}^{(1)}$ and $O(n^{-1})$ bound off
$\mathcal{C}_{s,p}^{(1)}$ via the $\Delta_1$--$\Delta_5$ decomposition, and establishes the
expected spectral moment limits in both the linear-growth regime $k / n \to d > 0$ and the
slow-growth regime $k / n \to 0$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_05995.normalizedTrace_zero`: zeroth normalized trace moment equals `1`.
* `Papers.arxiv_2112_05995.descFactorial_div_pow_approx`,
  `Papers.arxiv_2112_05995.tendsto_pow_exp_of_norm_sub_one_add_div_le`,
  `Papers.arxiv_2112_05995.tendsto_pow_zero_of_norm_le_div`:
  falling-factorial approximation and complex exponential / vanishing power limits.
* `Papers.arxiv_2112_05995.innerGraphSum`,
  `Papers.arxiv_2112_05995.sum_graphFactorExpectation_relabelSeq_eq_innerGraphSum`:
  canonical row-sequence reduction of the single-factor inner expectation sum.
* `Papers.arxiv_2112_05995.norm_pow_mul_innerGraphSum_sub_le_of_mem_canonicalTreeSeqs`,
  `Papers.arxiv_2112_05995.norm_pow_mul_innerGraphSum_le_of_not_mem_canonicalTreeSeqs`:
  asymptotic $O(n^{-2})$ expansion on $\mathcal{C}_{s,p}^{(1)}$ and $O(n^{-1})$ decay off it.
* `Papers.arxiv_2112_05995.tendsto_integral_normalizedTrace_of_tendsto_div`,
  `Papers.arxiv_2112_05995.tendsto_integral_normalizedTrace_of_d_pos`,
  `Papers.arxiv_2112_05995.tendsto_integral_normalizedTrace_single_of_d_pos`,
  `Papers.arxiv_2112_05995.tendsto_integral_normalizedTrace_of_d_zero`,
  `Papers.arxiv_2112_05995.tendsto_integral_normalizedTrace_single_of_d_zero`:
  expectation moment limits in the linear-growth and slow-growth tensor regimes.

## Source correspondence

* `LSD-1211.tex`, lines 128--146,
  191--200, 375--406, 517--535, and
  625--657 (`arXiv:2112.05995`).

## Formalization Notes

See `README.md#formalization-notes` for documented statement discrepancies in
`LSD-1211.tex` (`arXiv:2112.05995`).
-/

public section
noncomputable section
namespace Papers.arxiv_2112_05995

open MeasureTheory ProbabilityTheory Matrix BigOperators Finset Filter

/-! ### Zeroth normalized trace moment and analytic limit helpers -/

/-- The zeroth normalized trace moment `n^{-k} Re Tr(M^0)` equals `1` whenever `n ≠ 0`. -/
theorem normalizedTrace_zero {n k : ℕ} [NeZero n]
    (M : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ) :
    normalizedTrace M 0 = 1 := by
  rw [normalizedTrace_def, pow_zero, Matrix.trace_one, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  have hn : ((n : ℝ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hre : RCLike.re ((n ^ k : ℕ) : ℂ) = (n : ℝ) ^ k := by
    change (((n ^ k : ℕ) : ℂ)).re = (n : ℝ) ^ k
    rw [Complex.natCast_re, Nat.cast_pow]
  rw [hre, inv_mul_cancel₀ hn]

/-- Quantitative $O(n^{-2})$ approximation of the normalized falling factorial
`n.descFactorial q / n ^ q` by `1 - C(q, 2) / n`. -/
theorem descFactorial_div_pow_approx (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |((n.descFactorial q : ℕ) : ℝ) / (n : ℝ) ^ q - (1 - (q.choose 2 : ℝ) / (n : ℝ))| ≤
        C / (n : ℝ) ^ 2 := by
  induction q with
  | zero =>
    refine ⟨0, le_rfl, fun n _ ↦ ?_⟩
    simp
  | succ q ih =>
    obtain ⟨C, hC_nn, hC⟩ := ih
    let C₁ : ℝ := C + (q.choose 2 : ℝ) * (q : ℝ)
    let C₂ : ℝ := (1 + ((q + 1).choose 2 : ℝ)) * (q : ℝ) ^ 2
    refine ⟨max C₁ C₂, le_trans (by positivity : (0 : ℝ) ≤ C₁) (le_max_left _ _), fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    by_cases hlt : n < q + 1
    · have hzero : n.descFactorial (q + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      rw [hzero, Nat.cast_zero, zero_div, zero_sub, abs_neg]
      have h1 : |1 - ((q + 1).choose 2 : ℝ) / (n : ℝ)| ≤ 1 + ((q + 1).choose 2 : ℝ) := by
        calc
          |1 - ((q + 1).choose 2 : ℝ) / (n : ℝ)|
            ≤ |1| + |((q + 1).choose 2 : ℝ) / (n : ℝ)| := abs_sub _ _
          _ = 1 + ((q + 1).choose 2 : ℝ) / (n : ℝ) := by
              rw [abs_one, abs_of_nonneg (by positivity)]
          _ ≤ 1 + ((q + 1).choose 2 : ℝ) := by
              gcongr
              exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hn)
      have hnq : (n : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 := by
        have hle : (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : n ≤ q)
        exact pow_le_pow_left₀ hn_pos.le hle 2
      have h2 : 1 + ((q + 1).choose 2 : ℝ) ≤ C₂ / (n : ℝ) ^ 2 := by
        rw [le_div_iff₀ (pow_pos hn_pos 2)]
        exact mul_le_mul_of_nonneg_left hnq (by positivity)
      exact (h1.trans h2).trans (div_le_div_of_nonneg_right (le_max_right C₁ C₂) (by positivity))
    · have hge : q + 1 ≤ n := Nat.le_of_not_lt hlt
      have hqn : q ≤ n := by omega
      have hdf : ((n.descFactorial (q + 1) : ℕ) : ℝ) / (n : ℝ) ^ (q + 1) =
          (((n.descFactorial q : ℕ) : ℝ) / (n : ℝ) ^ q) * (1 - (q : ℝ) / (n : ℝ)) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hqn, pow_succ]
        field_simp [hn_ne]
      have hchoose : (((q + 1).choose 2 : ℕ) : ℝ) = (q.choose 2 : ℝ) + (q : ℝ) := by
        have hnat : (q + 1).choose 2 = q.choose 2 + q := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        exact_mod_cast hnat
      let x : ℝ := ((n.descFactorial q : ℕ) : ℝ) / (n : ℝ) ^ q
      let a : ℝ := (q.choose 2 : ℝ)
      have halg : x * (1 - (q : ℝ) / (n : ℝ)) - (1 - (a + (q : ℝ)) / (n : ℝ)) =
          (x - (1 - a / (n : ℝ))) * (1 - (q : ℝ) / (n : ℝ)) +
            (a * (q : ℝ)) / (n : ℝ) ^ 2 := by
        field_simp [hn_ne]; ring
      have hfac_nn : 0 ≤ 1 - (q : ℝ) / (n : ℝ) := by
        rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hqn
      have hfac_le : 1 - (q : ℝ) / (n : ℝ) ≤ 1 := by
        linarith [div_nonneg (Nat.cast_nonneg q) hn_pos.le]
      rw [hdf, hchoose]
      change |x * (1 - (q : ℝ) / (n : ℝ)) - (1 - (a + (q : ℝ)) / (n : ℝ))| ≤ _
      rw [halg]
      calc
        |(x - (1 - a / (n : ℝ))) * (1 - (q : ℝ) / (n : ℝ)) + (a * (q : ℝ)) / (n : ℝ) ^ 2|
          ≤ |(x - (1 - a / (n : ℝ))) * (1 - (q : ℝ) / (n : ℝ))| +
              |(a * (q : ℝ)) / (n : ℝ) ^ 2| := abs_add_le _ _
        _ = |x - (1 - a / (n : ℝ))| * (1 - (q : ℝ) / (n : ℝ)) +
              (a * (q : ℝ)) / (n : ℝ) ^ 2 := by
            rw [abs_mul, abs_of_nonneg hfac_nn,
              abs_of_nonneg (a := (a * (q : ℝ)) / (n : ℝ) ^ 2)
                (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))]
        _ ≤ (C / (n : ℝ) ^ 2) * 1 + (a * (q : ℝ)) / (n : ℝ) ^ 2 :=
            add_le_add_left (mul_le_mul (hC n hn) hfac_le hfac_nn
              (div_nonneg hC_nn (sq_nonneg _))) _
        _ = C₁ / (n : ℝ) ^ 2 := by dsimp only [C₁, a]; ring
        _ ≤ max C₁ C₂ / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (le_max_left C₁ C₂) (sq_nonneg _)

private lemma descFactorial_div_pow_sub_one_le (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |((n.descFactorial q : ℕ) : ℝ) / (n : ℝ) ^ q - 1| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC_nn, hC⟩ := descFactorial_div_pow_approx q
  refine ⟨C + (q.choose 2 : ℝ), add_nonneg hC_nn (Nat.cast_nonneg _), fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have htri : |((n.descFactorial q : ℕ) : ℝ) / (n : ℝ) ^ q - 1| ≤
      |((n.descFactorial q : ℕ) : ℝ) / (n : ℝ) ^ q - (1 - (q.choose 2 : ℝ) / (n : ℝ))| +
        |(q.choose 2 : ℝ) / (n : ℝ)| := by
    have hsplit : ((n.descFactorial q : ℕ) : ℝ) / (n : ℝ) ^ q - 1 =
        (((n.descFactorial q : ℕ) : ℝ) / (n : ℝ) ^ q - (1 - (q.choose 2 : ℝ) / (n : ℝ))) +
          (-((q.choose 2 : ℝ) / (n : ℝ))) := by ring
    rw [hsplit]
    simpa [abs_neg] using abs_add_le
      (((n.descFactorial q : ℕ) : ℝ) / (n : ℝ) ^ q - (1 - (q.choose 2 : ℝ) / (n : ℝ)))
      (-((q.choose 2 : ℝ) / (n : ℝ)))
  calc
    |((n.descFactorial q : ℕ) : ℝ) / (n : ℝ) ^ q - 1|
      ≤ C / (n : ℝ) ^ 2 + (q.choose 2 : ℝ) / (n : ℝ) := by
        refine htri.trans ?_
        rw [abs_of_nonneg (a := (q.choose 2 : ℝ) / (n : ℝ))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
        exact add_le_add_left (hC n hn) _
    _ ≤ C / (n : ℝ) + (q.choose 2 : ℝ) / (n : ℝ) :=
        add_le_add_left (div_le_div_of_nonneg_left hC_nn hn_pos (by nlinarith)) _
    _ = (C + (q.choose 2 : ℝ)) / (n : ℝ) := by ring

/-- If `z n = 1 + a / n + O(n⁻²)` and `k n / n → d`, then `(z n) ^ (k n) → exp (d * a)`. -/
theorem tendsto_pow_exp_of_norm_sub_one_add_div_le {z : ℕ → ℂ} {k : ℕ → ℕ} {a d C : ℝ}
    (hz : ∀ᶠ n in Filter.atTop, ‖z n - (1 + (a : ℂ) / (n : ℂ))‖ ≤ C / (n : ℝ) ^ 2)
    (hkd : Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds d)) :
    Filter.Tendsto (fun n : ℕ ↦ (z n) ^ (k n)) Filter.atTop
      (nhds ((Real.exp (d * a) : ℝ) : ℂ)) := by
  let u : ℕ → ℂ := fun n ↦ z n - 1
  let M : ℝ := |a| + max 0 C
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hu_le : ∀ᶠ n in atTop, ‖u n‖ ≤ M / (n : ℝ) := by
    refine (hz.and (eventually_ge_atTop 1)).mono fun n ⟨hzn, hn1⟩ ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hsplit : u n = (a : ℂ) / (n : ℂ) + (z n - (1 + (a : ℂ) / (n : ℂ))) := by
      dsimp [u]; ring
    rw [hsplit]
    calc
      ‖(a : ℂ) / (n : ℂ) + (z n - (1 + (a : ℂ) / (n : ℂ)))‖
        ≤ ‖(a : ℂ) / (n : ℂ)‖ + ‖z n - (1 + (a : ℂ) / (n : ℂ))‖ := norm_add_le _ _
      _ ≤ |a| / (n : ℝ) + C / (n : ℝ) ^ 2 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
          exact add_le_add_right hzn _
      _ ≤ |a| / (n : ℝ) + max 0 C / (n : ℝ) := add_le_add_right (by
          calc
            C / (n : ℝ) ^ 2 ≤ max 0 C / (n : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (le_max_right 0 C) (sq_nonneg _)
            _ ≤ max 0 C / (n : ℝ) :=
              div_le_div_of_nonneg_left (le_max_left 0 C) hn_pos (by nlinarith)) _
      _ = M / (n : ℝ) := by dsimp [M]; ring
  have hinv0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hMdiv0 : Tendsto (fun n : ℕ ↦ M / (n : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hinv0.const_mul M
  have hu_half : ∀ᶠ n in atTop, ‖u n‖ ≤ 1 / 2 := by
    refine (hu_le.and (hMdiv0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).mono
      fun n ⟨h1, h2⟩ ↦ h1.trans h2.le
  have hz_ne : ∀ᶠ n in atTop, z n ≠ 0 := by
    refine hu_half.mono fun n hn ↦ ?_
    intro hz0
    have : ‖u n‖ = 1 := by simp [u, hz0]
    linarith
  have hlog_err : ∀ᶠ n in atTop, ‖Complex.log (z n) - (a : ℂ) / (n : ℂ)‖ ≤
      (M ^ 2 + max 0 C) / (n : ℝ) ^ 2 := by
    refine (hu_le.and (hu_half.and hz)).mono fun n ⟨hule, huhalf, hzn⟩ ↦ ?_
    have hz1u : z n = 1 + u n := by dsimp [u]; ring
    have hsplit : Complex.log (z n) - (a : ℂ) / (n : ℂ) =
        (Complex.log (1 + u n) - u n) + (z n - (1 + (a : ℂ) / (n : ℂ))) := by
      rw [hz1u]; dsimp [u]; ring
    have hlt1 : ‖u n‖ < 1 := lt_of_le_of_lt huhalf (by norm_num)
    have hlog1 := Complex.norm_log_one_add_sub_self_le hlt1
    have hinv2 : (1 - ‖u n‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hlog_sq : ‖Complex.log (1 + u n) - u n‖ ≤ ‖u n‖ ^ 2 := by
      refine hlog1.trans ?_
      have : ‖u n‖ ^ 2 * (1 - ‖u n‖)⁻¹ / 2 ≤ ‖u n‖ ^ 2 * 2 / 2 := by gcongr
      linarith
    have hu_sq : ‖u n‖ ^ 2 ≤ M ^ 2 / (n : ℝ) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hule 2
    rw [hsplit]
    calc
      ‖(Complex.log (1 + u n) - u n) + (z n - (1 + (a : ℂ) / (n : ℂ)))‖
        ≤ ‖Complex.log (1 + u n) - u n‖ + ‖z n - (1 + (a : ℂ) / (n : ℂ))‖ := norm_add_le _ _
      _ ≤ M ^ 2 / (n : ℝ) ^ 2 + C / (n : ℝ) ^ 2 := add_le_add (hlog_sq.trans hu_sq) hzn
      _ ≤ M ^ 2 / (n : ℝ) ^ 2 + max 0 C / (n : ℝ) ^ 2 := by
          gcongr; exact le_max_right 0 C
      _ = (M ^ 2 + max 0 C) / (n : ℝ) ^ 2 := by ring
  have hmain : Tendsto (fun n : ℕ ↦ (k n : ℂ) * ((a : ℂ) / (n : ℂ))) atTop
      (nhds ((d * a : ℝ) : ℂ)) := by
    have hreal : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) * a) atTop (nhds (d * a)) :=
      hkd.mul_const a
    have hofReal := (Complex.continuous_ofReal.tendsto (d * a)).comp hreal
    refine hofReal.congr fun n ↦ ?_
    simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  have hdiff : Tendsto (fun n : ℕ ↦ (k n : ℂ) * (Complex.log (z n) - (a : ℂ) / (n : ℂ)))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) * ((M ^ 2 + max 0 C) / (n : ℝ)))
        atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hkd.mul (hinv0.const_mul (M ^ 2 + max 0 C))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
    refine (hlog_err.and (eventually_ge_atTop 1)).mono fun n ⟨herr, hn1⟩ ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [norm_mul, Complex.norm_natCast]
    calc
      (k n : ℝ) * ‖Complex.log (z n) - (a : ℂ) / (n : ℂ)‖
        ≤ (k n : ℝ) * ((M ^ 2 + max 0 C) / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg _)
      _ = ((k n : ℝ) / (n : ℝ)) * ((M ^ 2 + max 0 C) / (n : ℝ)) := by field_simp [hn_ne]
  have hprod : Tendsto (fun n : ℕ ↦ (k n : ℂ) * Complex.log (z n)) atTop
      (nhds ((d * a : ℝ) : ℂ)) := by
    have hadd := hmain.add hdiff
    rw [add_zero] at hadd
    refine hadd.congr fun n ↦ ?_
    ring
  have hexp : Tendsto (fun n : ℕ ↦ Complex.exp ((k n : ℂ) * Complex.log (z n))) atTop
      (nhds ((Real.exp (d * a) : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp]
    exact (Complex.continuous_exp.tendsto _).comp hprod
  refine hexp.congr' (hz_ne.mono fun n hzne ↦ ?_)
  rw [Complex.exp_nat_mul, Complex.exp_log hzne]

/-- If `‖z n‖ ≤ C / n` and `1 ≤ k n` eventually, then `(z n) ^ (k n) → 0`. -/
theorem tendsto_pow_zero_of_norm_le_div {z : ℕ → ℂ} {k : ℕ → ℕ} {C : ℝ}
    (hz : ∀ᶠ n in Filter.atTop, ‖z n‖ ≤ C / (n : ℝ))
    (hk : ∀ᶠ n in Filter.atTop, 1 ≤ k n) :
    Filter.Tendsto (fun n : ℕ ↦ (z n) ^ (k n)) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom : Tendsto (fun n : ℕ ↦ C / (n : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
  refine (hz.and (hk.and (eventually_ge_atTop (max 1 ⌈C⌉₊)))).mono fun n ⟨hzn, hkn, hn⟩ ↦ ?_
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hC_le : C ≤ (n : ℝ) :=
    (Nat.le_ceil C).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hdiv_nn : 0 ≤ C / (n : ℝ) := (norm_nonneg (z n)).trans hzn
  have hdiv_le1 : C / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hC_le
  rw [norm_pow]
  calc
    ‖z n‖ ^ (k n) ≤ (C / (n : ℝ)) ^ (k n) := pow_le_pow_left₀ (norm_nonneg _) hzn (k n)
    _ ≤ (C / (n : ℝ)) ^ 1 := pow_le_pow_of_le_one hdiv_nn hdiv_le1 hkn
    _ = C / (n : ℝ) := pow_one _

/-! ### Canonical row-sequence reduction of the single-factor inner expectation sum -/

/-- Canonicalized row-index sum of single-factor graph expectations for a fixed column sequence
`α : Fin p → Fin s`. -/
def innerGraphSum {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (ξ₁ : Ω₀ → ℂ)
    (n p s : ℕ) (α : Fin p → Fin s) : ℂ :=
  ∑ r ∈ Finset.Icc 1 p, ((n.descFactorial r : ℕ) : ℂ) *
    ∑ w ∈ canonicalSeqs r p, canonicalGraphExpectation P₀ ξ₁ n α w

/-- Unfolded formula for `innerGraphSum`. -/
theorem innerGraphSum_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) (ξ₁ : Ω₀ → ℂ)
    (n p s : ℕ) (α : Fin p → Fin s) :
    innerGraphSum P₀ ξ₁ n p s α =
      ∑ r ∈ Finset.Icc 1 p, ((n.descFactorial r : ℕ) : ℂ) *
        ∑ w ∈ canonicalSeqs r p, canonicalGraphExpectation P₀ ξ₁ n α w := by rfl

/-- Summing `graphFactorExpectation` over all row sequences `w : Fin p → Fin n` against any
relabeled sequence `relabelSeq φ α` equals `innerGraphSum P₀ ξ₁ n p s α`. -/
theorem sum_graphFactorExpectation_relabelSeq_eq_innerGraphSum
    {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀}
    {ξ₁ : Ω₀ → ℂ} {n m p s : ℕ} (hp : 1 ≤ p) {η : Fin m × Fin n → Ω → ℂ}
    (hIndep : iIndepFun η P) (hIdent : ∀ idx, IdentDistrib (η idx) ξ₁ P P₀)
    (α : Fin p → Fin s) (φ : Fin s ↪ Fin m) :
    (∑ w : Fin p → Fin n, graphFactorExpectation P (singleFactorY η) w (relabelSeq φ α)) =
      innerGraphSum P₀ ξ₁ n p s α := by
  rw [innerGraphSum_def, univ_eq_biUnion_sSequences hp n,
    Finset.sum_biUnion ((pairwiseDisjoint_sSequences p n).subset (Set.subset_univ _))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sum_sSequences_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hconst : ∀ ψ : Fin r ↪ Fin n,
      graphFactorExpectation P (singleFactorY η) (relabelSeq ψ w) (relabelSeq φ α) =
        canonicalGraphExpectation P₀ ξ₁ n α w :=
    fun ψ ↦ graphFactorExpectation_relabelSeq_eq_canonicalGraphExpectation hIndep hIdent α w φ ψ
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_fin]

/-! ### Asymptotic expansion of `innerGraphSum` across $\Delta_1$--$\Delta_5$ -/

private noncomputable def propIndicator (P : Prop) (z : ℂ) : ℂ :=
  @ite ℂ P (Classical.propDecidable P) z 0

private lemma propIndicator_of_true {P : Prop} (h : P) (z : ℂ) : propIndicator P z = z :=
  ite_eq_left h

private lemma propIndicator_of_false {P : Prop} (h : ¬P) (z : ℂ) : propIndicator P z = 0 :=
  ite_eq_right h

private lemma canonicalGraphExpectation_split_deltas {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {ξ₁ : Ω₀ → ℂ} (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0) {p s r : ℕ} (n : ℕ)
    (α : Fin p → Fin s) (w : Fin p → Fin r) :
    canonicalGraphExpectation P₀ ξ₁ n α w =
      propIndicator (InDelta1 α w) (canonicalGraphExpectation P₀ ξ₁ n α w) +
      propIndicator (InDelta3 α w) (canonicalGraphExpectation P₀ ξ₁ n α w) +
      propIndicator (InDelta4 α w) (canonicalGraphExpectation P₀ ξ₁ n α w) +
      propIndicator (InDelta5 α w) (canonicalGraphExpectation P₀ ξ₁ n α w) := by
  obtain ⟨hcases, h12, h13, h14, h23, h24, h34, h5iff⟩ := inDelta_trichotomy α w
  rcases hcases with h1 | h2 | h3 | h4 | h5
  · rw [propIndicator_of_true h1, propIndicator_of_false fun h ↦ h13 ⟨h1, h⟩,
      propIndicator_of_false fun h ↦ h14 ⟨h1, h⟩,
      propIndicator_of_false fun h ↦ (h5iff.mp h).1 h1]; ring
  · rw [propIndicator_of_false fun h ↦ h12 ⟨h, h2⟩, propIndicator_of_false fun h ↦ h23 ⟨h2, h⟩,
      propIndicator_of_false fun h ↦ h24 ⟨h2, h⟩,
      propIndicator_of_false fun h ↦ (h5iff.mp h).2.1 h2,
      canonicalGraphExpectation_of_inDelta2 hMean n h2]; ring
  · rw [propIndicator_of_false fun h ↦ h13 ⟨h, h3⟩, propIndicator_of_true h3,
      propIndicator_of_false fun h ↦ h34 ⟨h3, h⟩,
      propIndicator_of_false fun h ↦ (h5iff.mp h).2.2.1 h3]; ring
  · rw [propIndicator_of_false fun h ↦ h14 ⟨h, h4⟩, propIndicator_of_false fun h ↦ h34 ⟨h, h4⟩,
      propIndicator_of_true h4, propIndicator_of_false fun h ↦ (h5iff.mp h).2.2.2 h4]; ring
  · obtain ⟨hn1, _, hn3, hn4⟩ := h5iff.mp h5
    rw [propIndicator_of_false hn1, propIndicator_of_false hn3,
      propIndicator_of_false hn4, propIndicator_of_true h5]; ring

private noncomputable def deltaWeightedSum {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (P₀ : Measure Ω₀) (ξ₁ : Ω₀ → ℂ) (p s n : ℕ) (α : Fin p → Fin s)
    (Q : ∀ {r : ℕ}, (Fin p → Fin r) → Prop) : ℂ :=
  (n : ℂ) ^ (s - 1) * ∑ r ∈ Finset.Icc 1 p,
    ((n.descFactorial r : ℕ) : ℂ) * ∑ w ∈ canonicalSeqs r p,
      propIndicator (Q w) (canonicalGraphExpectation P₀ ξ₁ n α w)

private lemma mul_innerGraphSum_eq_sum_deltaWeightedSum {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {ξ₁ : Ω₀ → ℂ} (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0) (p s n : ℕ)
    (α : Fin p → Fin s) :
    (n : ℂ) ^ (s - 1) * innerGraphSum P₀ ξ₁ n p s α =
      deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta1 α w) +
      deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta3 α w) +
      deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta4 α w) +
      deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta5 α w) := by
  rw [innerGraphSum_def]
  have hsplit : (∑ r ∈ Finset.Icc 1 p, ((n.descFactorial r : ℕ) : ℂ) *
        ∑ w ∈ canonicalSeqs r p, canonicalGraphExpectation P₀ ξ₁ n α w) =
      ∑ r ∈ Finset.Icc 1 p, ((n.descFactorial r : ℕ) : ℂ) *
        ∑ w ∈ canonicalSeqs r p,
          (propIndicator (InDelta1 α w) (canonicalGraphExpectation P₀ ξ₁ n α w) +
           propIndicator (InDelta3 α w) (canonicalGraphExpectation P₀ ξ₁ n α w) +
           propIndicator (InDelta4 α w) (canonicalGraphExpectation P₀ ξ₁ n α w) +
           propIndicator (InDelta5 α w) (canonicalGraphExpectation P₀ ξ₁ n α w)) :=
    Finset.sum_congr rfl fun r _ ↦ congrArg _
      (Finset.sum_congr rfl fun w _ ↦ canonicalGraphExpectation_split_deltas hMean n α w)
  rw [hsplit]
  simp_rw [Finset.sum_add_distrib]
  simp_rw [mul_add]
  simp_rw [Finset.sum_add_distrib]
  simp_rw [mul_add]
  dsimp only [deltaWeightedSum]

private lemma deltaWeightedSum_inDelta1 {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ} {p s : ℕ} (hp : 1 ≤ p)
    (hVar : rawAbsMoment ξ₁ P₀ 2 = 1) {α : Fin p → Fin s} (hα : α ∈ canonicalTreeSeqs s p)
    {n : ℕ} (hn : 1 ≤ n) :
    deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta1 α w) =
      ((((n.descFactorial (p + 1 - s) : ℕ) : ℝ) / (n : ℝ) ^ (p + 1 - s) : ℝ) : ℂ) := by
  classical
  obtain ⟨hs1, hsp⟩ := bounds_of_mem_canonicalSeqs hp (mem_canonicalTreeSeqs_iff.mp hα).1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [deltaWeightedSum, propIndicator]
  rw [Finset.sum_eq_single (p + 1 - s)]
  · have hinner : (∑ w ∈ canonicalSeqs (p + 1 - s) p,
        if InDelta1 α w then canonicalGraphExpectation P₀ ξ₁ n α w else 0) =
        ((n : ℝ)⁻¹ ^ p : ℂ) := by
      rw [← Finset.sum_filter]
      have hfilt : (canonicalSeqs (p + 1 - s) p).filter (InDelta1 α) = delta1Seqs p s α := by
        ext w; simp [mem_delta1Seqs_iff]
      rw [hfilt, Finset.sum_congr rfl fun w hw ↦
        canonicalGraphExpectation_of_inDelta1 hVar n (mem_delta1Seqs_iff.mp hw).2,
        Finset.sum_const, card_delta1Seqs_eq_one_of_mem_canonicalTreeSeqs hp hα, one_nsmul]
    rw [hinner]
    have hexp : s - 1 + (p + 1 - s) = p := by omega
    have hp_eq : (n : ℂ)⁻¹ ^ p = (n : ℂ)⁻¹ ^ (s - 1) * (n : ℂ)⁻¹ ^ (p + 1 - s) := by
      rw [← pow_add, hexp]
    have hcancel : (n : ℂ) ^ (s - 1) * (n : ℂ)⁻¹ ^ (s - 1) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hn_ne, one_pow]
    push_cast
    rw [hp_eq, div_eq_mul_inv, ← inv_pow]
    calc (n : ℂ) ^ (s - 1) * (((n.descFactorial (p + 1 - s) : ℕ) : ℂ) *
            ((n : ℂ)⁻¹ ^ (s - 1) * (n : ℂ)⁻¹ ^ (p + 1 - s)))
      _ = ((n : ℂ) ^ (s - 1) * (n : ℂ)⁻¹ ^ (s - 1)) *
            (((n.descFactorial (p + 1 - s) : ℕ) : ℂ) * (n : ℂ)⁻¹ ^ (p + 1 - s)) := by ring
      _ = ((n.descFactorial (p + 1 - s) : ℕ) : ℂ) * (n : ℂ)⁻¹ ^ (p + 1 - s) := by
          rw [hcancel, one_mul]
  · intro r _ hne
    rw [Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun h ↦ absurd h (not_inDelta1_of_r_ne hne),
      mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

private lemma deltaWeightedSum_inDelta3 {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ} {p s : ℕ} (hp : 1 ≤ p)
    (hVar : rawAbsMoment ξ₁ P₀ 2 = 1) {α : Fin p → Fin s} (hα : α ∈ canonicalTreeSeqs s p)
    {n : ℕ} (hn : 1 ≤ n) :
    deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta3 α w) =
      (((((delta3Seqs p s α).card : ℝ) / (n : ℝ)) *
        (((n.descFactorial (p - s) : ℕ) : ℝ) / (n : ℝ) ^ (p - s)) : ℝ) : ℂ) := by
  classical
  obtain ⟨hs1, hsp⟩ := bounds_of_mem_canonicalSeqs hp (mem_canonicalTreeSeqs_iff.mp hα).1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [deltaWeightedSum, propIndicator]
  rcases hsp.eq_or_lt with rfl | hs_lt
  · have hzero : (∑ r ∈ Finset.Icc 1 s, ((n.descFactorial r : ℕ) : ℂ) *
        ∑ w ∈ canonicalSeqs r s,
          if InDelta3 α w then canonicalGraphExpectation P₀ ξ₁ n α w else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        rw [Finset.sum_eq_zero fun w _ ↦
          ite_eq_right fun h ↦ absurd h (not_inDelta3_of_r_ne (by omega)), mul_zero]
    have hc3_zero : ((delta3Seqs s s α).card : ℝ) = 0 := by
      rw [card_delta3Seqs_eq hp hα, show s + 1 - s = 1 by omega]; simp
    rw [hzero, mul_zero, hc3_zero]; simp
  · rw [Finset.sum_eq_single (p - s)]
    · have hinner : (∑ w ∈ canonicalSeqs (p - s) p,
          if InDelta3 α w then canonicalGraphExpectation P₀ ξ₁ n α w else 0) =
          (((delta3Seqs p s α).card : ℝ) : ℂ) * ((n : ℝ)⁻¹ ^ p : ℂ) := by
        rw [← Finset.sum_filter]
        have hfilt : (canonicalSeqs (p - s) p).filter (InDelta3 α) = delta3Seqs p s α := by
          ext w; simp [mem_delta3Seqs_iff]
        rw [hfilt, Finset.sum_congr rfl fun w hw ↦
          canonicalGraphExpectation_of_paired_le_one hVar n
            (inDelta3_paired_of_mem_canonicalTreeSeqs hp hα (mem_delta3Seqs_iff.mp hw).2),
          Finset.sum_const, nsmul_eq_mul]; rfl
      rw [hinner]
      have hexp : s - 1 + (p - s) + 1 = p := by omega
      have hp_eq : (n : ℂ)⁻¹ ^ p =
          (n : ℂ)⁻¹ ^ (s - 1) * (n : ℂ)⁻¹ ^ (p - s) * (n : ℂ)⁻¹ := by
        rw [← pow_add, ← pow_succ, hexp]
      have hcancel : (n : ℂ) ^ (s - 1) * (n : ℂ)⁻¹ ^ (s - 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hn_ne, one_pow]
      push_cast
      rw [hp_eq, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
      calc (n : ℂ) ^ (s - 1) * (((n.descFactorial (p - s) : ℕ) : ℂ) *
              ((((delta3Seqs p s α).card : ℝ) : ℂ) *
                ((n : ℂ)⁻¹ ^ (s - 1) * (n : ℂ)⁻¹ ^ (p - s) * (n : ℂ)⁻¹)))
        _ = ((n : ℂ) ^ (s - 1) * (n : ℂ)⁻¹ ^ (s - 1)) *
              (((((delta3Seqs p s α).card : ℝ) : ℂ) * (n : ℂ)⁻¹) *
                (((n.descFactorial (p - s) : ℕ) : ℂ) * (n : ℂ)⁻¹ ^ (p - s))) := by ring
        _ = ((((delta3Seqs p s α).card : ℝ) : ℂ) * (n : ℂ)⁻¹) *
              (((n.descFactorial (p - s) : ℕ) : ℂ) * (n : ℂ)⁻¹ ^ (p - s)) := by
            rw [hcancel, one_mul]
    · intro r _ hne
      rw [Finset.sum_eq_zero fun w _ ↦
        ite_eq_right fun h ↦ absurd h (not_inDelta3_of_r_ne hne), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

private lemma deltaWeightedSum_inDelta4 {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ} {p s : ℕ} (hp : 1 ≤ p)
    (hVar : rawAbsMoment ξ₁ P₀ 2 = 1) {α : Fin p → Fin s} (hα : α ∈ canonicalTreeSeqs s p)
    {n : ℕ} (hn : 1 ≤ n) :
    deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta4 α w) =
      (((((delta4Seqs p s α).card : ℝ) * rawAbsMoment ξ₁ P₀ 4 / (n : ℝ)) *
        (((n.descFactorial (p - s) : ℕ) : ℝ) / (n : ℝ) ^ (p - s)) : ℝ) : ℂ) := by
  classical
  obtain ⟨hs1, hsp⟩ := bounds_of_mem_canonicalSeqs hp (mem_canonicalTreeSeqs_iff.mp hα).1
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [deltaWeightedSum, propIndicator]
  rcases hsp.eq_or_lt with rfl | hs_lt
  · have hzero : (∑ r ∈ Finset.Icc 1 s, ((n.descFactorial r : ℕ) : ℂ) *
        ∑ w ∈ canonicalSeqs r s,
          if InDelta4 α w then canonicalGraphExpectation P₀ ξ₁ n α w else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        rw [Finset.sum_eq_zero fun w _ ↦
          ite_eq_right fun h ↦ absurd h (not_inDelta4_of_r_ne (by omega)), mul_zero]
    have hc4_zero : ((delta4Seqs s s α).card : ℝ) = 0 := by
      have hle := sum_choose_two_seqDeg_le hp hα
      rw [card_delta4Seqs_eq hp hα]
      have h0 : ∑ t : Fin s, (seqDeg α t).choose 2 = 0 := by
        rw [show s + 1 - s = 1 by omega] at hle; exact Nat.eq_zero_of_le_zero hle
      rw [h0]; simp
    rw [hzero, mul_zero, hc4_zero]; simp
  · rw [Finset.sum_eq_single (p - s)]
    · have hinner : (∑ w ∈ canonicalSeqs (p - s) p,
          if InDelta4 α w then canonicalGraphExpectation P₀ ξ₁ n α w else 0) =
          (((delta4Seqs p s α).card : ℝ) : ℂ) *
            ((n : ℝ)⁻¹ ^ p * rawAbsMoment ξ₁ P₀ 4 : ℂ) := by
        rw [← Finset.sum_filter]
        have hfilt : (canonicalSeqs (p - s) p).filter (InDelta4 α) = delta4Seqs p s α := by
          ext w; simp [mem_delta4Seqs_iff]
        rw [hfilt, Finset.sum_congr rfl fun w hw ↦
          canonicalGraphExpectation_of_inDelta4 hVar n (mem_delta4Seqs_iff.mp hw).2,
          Finset.sum_const, nsmul_eq_mul]; rfl
      rw [hinner]
      have hexp : s - 1 + (p - s) + 1 = p := by omega
      have hp_eq : (n : ℂ)⁻¹ ^ p =
          (n : ℂ)⁻¹ ^ (s - 1) * (n : ℂ)⁻¹ ^ (p - s) * (n : ℂ)⁻¹ := by
        rw [← pow_add, ← pow_succ, hexp]
      have hcancel : (n : ℂ) ^ (s - 1) * (n : ℂ)⁻¹ ^ (s - 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hn_ne, one_pow]
      push_cast
      rw [hp_eq, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
      calc (n : ℂ) ^ (s - 1) * (((n.descFactorial (p - s) : ℕ) : ℂ) *
              ((((delta4Seqs p s α).card : ℝ) : ℂ) *
                (((n : ℂ)⁻¹ ^ (s - 1) * (n : ℂ)⁻¹ ^ (p - s) * (n : ℂ)⁻¹) *
                  ((rawAbsMoment ξ₁ P₀ 4 : ℝ) : ℂ))))
        _ = ((n : ℂ) ^ (s - 1) * (n : ℂ)⁻¹ ^ (s - 1)) *
              (((((delta4Seqs p s α).card : ℝ) : ℂ) * ((rawAbsMoment ξ₁ P₀ 4 : ℝ) : ℂ) *
                (n : ℂ)⁻¹) * (((n.descFactorial (p - s) : ℕ) : ℂ) * (n : ℂ)⁻¹ ^ (p - s))) := by ring
        _ = ((((delta4Seqs p s α).card : ℝ) : ℂ) * ((rawAbsMoment ξ₁ P₀ 4 : ℝ) : ℂ) *
              (n : ℂ)⁻¹) * (((n.descFactorial (p - s) : ℕ) : ℂ) * (n : ℂ)⁻¹ ^ (p - s)) := by
            rw [hcancel, one_mul]
    · intro r _ hne
      rw [Finset.sum_eq_zero fun w _ ↦
        ite_eq_right fun h ↦ absurd h (not_inDelta4_of_r_ne hne), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

private lemma norm_deltaWeightedSum_inDelta5_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {ξ₁ : Ω₀ → ℂ} {p s : ℕ} (hp : 1 ≤ p)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    {α : Fin p → Fin s} (hα_surj : Function.Surjective α)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta5 α w)‖ ≤
      ((∑ r ∈ Finset.Icc 1 p, ((canonicalSeqs r p).card : ℝ)) *
        momentBound ξ₁ P₀ (2 * p)) / (n : ℝ) ^ 2 := by
  classical
  have hs1 : 1 ≤ s := (α ⟨0, by omega⟩).pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM_nn : 0 ≤ momentBound ξ₁ P₀ (2 * p) :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_momentBound ξ₁ P₀ (2 * p))
  dsimp only [deltaWeightedSum, propIndicator]
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  calc
    (n : ℝ) ^ (s - 1) * ‖∑ r ∈ Finset.Icc 1 p, ((n.descFactorial r : ℕ) : ℂ) *
        ∑ w ∈ canonicalSeqs r p,
          if InDelta5 α w then canonicalGraphExpectation P₀ ξ₁ n α w else 0‖
      ≤ (n : ℝ) ^ (s - 1) * ∑ r ∈ Finset.Icc 1 p, ‖((n.descFactorial r : ℕ) : ℂ) *
          ∑ w ∈ canonicalSeqs r p,
            if InDelta5 α w then canonicalGraphExpectation P₀ ξ₁ n α w else 0‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ r ∈ Finset.Icc 1 p, (n : ℝ) ^ (s - 1) * (((n.descFactorial r : ℕ) : ℝ) *
          ‖∑ w ∈ canonicalSeqs r p,
            if InDelta5 α w then canonicalGraphExpectation P₀ ξ₁ n α w else 0‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [norm_mul, Complex.norm_natCast]
    _ ≤ ∑ r ∈ Finset.Icc 1 p,
          ((canonicalSeqs r p).card : ℝ) * (momentBound ξ₁ P₀ (2 * p) / (n : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [← mul_assoc]
        have hsum_w : ‖∑ w ∈ canonicalSeqs r p,
            if InDelta5 α w then canonicalGraphExpectation P₀ ξ₁ n α w else 0‖ ≤
            ∑ w ∈ canonicalSeqs r p,
              if InDelta5 α w then (n : ℝ)⁻¹ ^ p * momentBound ξ₁ P₀ (2 * p) else 0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
          split_ifs
          · exact norm_canonicalGraphExpectation_le_momentBound hMom n α w
          · simp
        refine (mul_le_mul_of_nonneg_left hsum_w (by positivity)).trans ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun w hw ↦ ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
        split_ifs with h5
        · have hsum_rs : r + s ≤ p - 1 :=
            vertex_sum_of_inDelta5 hp hα_surj (mem_canonicalSeqs_iff.mp hw).1 h5
          have hexp : s - 1 + r + 2 ≤ p := by omega
          have hdf_le : ((n.descFactorial r : ℕ) : ℝ) ≤ (n : ℝ) ^ r := by
            exact_mod_cast Nat.descFactorial_le_pow n r
          have hpow_le : (n : ℝ) ^ (s - 1) * (n : ℝ) ^ r * (n : ℝ)⁻¹ ^ p ≤ ((n : ℝ) ^ 2)⁻¹ := by
            rw [← pow_add, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hn_pos p),
              inv_mul_eq_div, le_div_iff₀ (pow_pos hn_pos 2), ← pow_add]
            exact pow_le_pow_right₀ h1n hexp
          calc
            (n : ℝ) ^ (s - 1) * ((n.descFactorial r : ℕ) : ℝ) *
                ((n : ℝ)⁻¹ ^ p * momentBound ξ₁ P₀ (2 * p))
              ≤ (n : ℝ) ^ (s - 1) * (n : ℝ) ^ r *
                  ((n : ℝ)⁻¹ ^ p * momentBound ξ₁ P₀ (2 * p)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdf_le (pow_nonneg hn_pos.le _))
                  (mul_nonneg (pow_nonneg (inv_nonneg.mpr hn_pos.le) _) hM_nn)
            _ = ((n : ℝ) ^ (s - 1) * (n : ℝ) ^ r * (n : ℝ)⁻¹ ^ p) * momentBound ξ₁ P₀ (2 * p) := by
                ring
            _ ≤ ((n : ℝ) ^ 2)⁻¹ * momentBound ξ₁ P₀ (2 * p) :=
                mul_le_mul_of_nonneg_right hpow_le hM_nn
            _ = momentBound ξ₁ P₀ (2 * p) / (n : ℝ) ^ 2 := by ring
        · rw [mul_zero]; exact div_nonneg hM_nn (sq_nonneg _)
    _ = (∑ r ∈ Finset.Icc 1 p, ((canonicalSeqs r p).card : ℝ)) * momentBound ξ₁ P₀ (2 * p) /
          (n : ℝ) ^ 2 := by
        rw [← Finset.sum_mul, mul_div_assoc]

/-- For every canonical tree sequence `α ∈ C_{s,p}^{(1)}` (`1 ≤ p`), the rescaled inner expectation
sum satisfies `n^{s-1} innerGraphSum = 1 + (m₄ - 1) (∑_t C(deg_t(α), 2)) / n + O(n⁻²)`. -/
theorem norm_pow_mul_innerGraphSum_sub_le_of_mem_canonicalTreeSeqs
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ₁ : Ω₀ → ℂ} {p s : ℕ} (hp : 1 ≤ p)
    (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0) (hVar : rawAbsMoment ξ₁ P₀ 2 = 1)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    {α : Fin p → Fin s} (hα : α ∈ canonicalTreeSeqs s p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(n : ℂ) ^ (s - 1) * innerGraphSum P₀ ξ₁ n p s α -
        (1 + (((rawAbsMoment ξ₁ P₀ 4 - 1) *
          ∑ t : Fin s, ((seqDeg α t).choose 2 : ℝ) : ℝ) : ℂ) / (n : ℂ))‖ ≤
        C / (n : ℝ) ^ 2 := by
  have hα_can : α ∈ canonicalSeqs s p := (mem_canonicalTreeSeqs_iff.mp hα).1
  have hα_surj : Function.Surjective α := (mem_canonicalSeqs_iff.mp hα_can).1
  obtain ⟨C1, hC1_nn, hC1⟩ := descFactorial_div_pow_approx (p + 1 - s)
  obtain ⟨Cdf, hCdf_nn, hCdf⟩ := descFactorial_div_pow_sub_one_le (p - s)
  let m₄ : ℝ := rawAbsMoment ξ₁ P₀ 4
  have hm₄_nn : 0 ≤ m₄ := by
    dsimp [m₄]; rw [rawAbsMoment_def]; exact integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 4
  let S_deg : ℝ := ∑ t : Fin s, ((seqDeg α t).choose 2 : ℝ)
  let c3 : ℝ := ((delta3Seqs p s α).card : ℝ)
  let c4 : ℝ := ((delta4Seqs p s α).card : ℝ)
  let C5 : ℝ := (∑ r ∈ Finset.Icc 1 p, ((canonicalSeqs r p).card : ℝ)) * momentBound ξ₁ P₀ (2 * p)
  have hc3_nn : 0 ≤ c3 := Nat.cast_nonneg _
  have hc4_nn : 0 ≤ c4 := Nat.cast_nonneg _
  have hC5_nn : 0 ≤ C5 := mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    ((by norm_num : (0 : ℝ) ≤ 1).trans (one_le_momentBound ξ₁ P₀ (2 * p)))
  have hC_nn : 0 ≤ C1 + (c3 + c4 * m₄) * Cdf + C5 :=
    add_nonneg
      (add_nonneg hC1_nn (mul_nonneg (add_nonneg hc3_nn (mul_nonneg hc4_nn hm₄_nn)) hCdf_nn))
      hC5_nn
  have hcoeff : -((p + 1 - s).choose 2 : ℝ) + c3 + c4 * m₄ = (m₄ - 1) * S_deg := by
    have hle := sum_choose_two_seqDeg_le hp hα
    have hc3_eq : c3 = ((p + 1 - s).choose 2 : ℝ) - S_deg := by
      dsimp [c3, S_deg]; rw [card_delta3Seqs_eq hp hα, Nat.cast_sub hle, Nat.cast_sum]
    have hc4_eq : c4 = S_deg := by
      dsimp [c4, S_deg]; rw [card_delta4Seqs_eq hp hα, Nat.cast_sum]
    rw [hc3_eq, hc4_eq]; ring
  refine ⟨C1 + (c3 + c4 * m₄) * Cdf + C5, hC_nn, fun n hn ↦ ?_⟩
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1_le : ‖deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta1 α w) -
      (1 - (((p + 1 - s).choose 2 : ℝ) : ℂ) / (n : ℂ))‖ ≤ C1 / (n : ℝ) ^ 2 := by
    rw [deltaWeightedSum_inDelta1 hp hVar hα hn]
    have heq : ((((n.descFactorial (p + 1 - s) : ℕ) : ℝ) / (n : ℝ) ^ (p + 1 - s) : ℝ) : ℂ) -
        (1 - (((p + 1 - s).choose 2 : ℝ) : ℂ) / (n : ℂ)) =
        ((((n.descFactorial (p + 1 - s) : ℕ) : ℝ) / (n : ℝ) ^ (p + 1 - s) -
          (1 - ((p + 1 - s).choose 2 : ℝ) / (n : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs]; exact hC1 n hn
  have h3_le : ‖deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta3 α w) -
      (c3 : ℂ) / (n : ℂ)‖ ≤ (c3 * Cdf) / (n : ℝ) ^ 2 := by
    rw [deltaWeightedSum_inDelta3 hp hVar hα hn]
    have heq : (((c3 / (n : ℝ)) *
        (((n.descFactorial (p - s) : ℕ) : ℝ) / (n : ℝ) ^ (p - s)) : ℝ) : ℂ) - (c3 : ℂ) / (n : ℂ) =
        (((c3 / (n : ℝ)) *
          (((n.descFactorial (p - s) : ℕ) : ℝ) / (n : ℝ) ^ (p - s) - 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hc3_nn hn_nn)]
    calc c3 / (n : ℝ) * |((n.descFactorial (p - s) : ℕ) : ℝ) / (n : ℝ) ^ (p - s) - 1|
      _ ≤ c3 / (n : ℝ) * (Cdf / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hCdf n hn) (div_nonneg hc3_nn hn_nn)
      _ = (c3 * Cdf) / (n : ℝ) ^ 2 := by ring
  have h4_le : ‖deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta4 α w) -
      ((c4 * m₄ : ℝ) : ℂ) / (n : ℂ)‖ ≤ (c4 * m₄ * Cdf) / (n : ℝ) ^ 2 := by
    rw [deltaWeightedSum_inDelta4 hp hVar hα hn]
    have heq : (((c4 * m₄ / (n : ℝ)) *
        (((n.descFactorial (p - s) : ℕ) : ℝ) / (n : ℝ) ^ (p - s)) : ℝ) : ℂ) -
          ((c4 * m₄ : ℝ) : ℂ) / (n : ℂ) =
        (((c4 * m₄ / (n : ℝ)) *
          (((n.descFactorial (p - s) : ℕ) : ℝ) / (n : ℝ) ^ (p - s) - 1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (mul_nonneg hc4_nn hm₄_nn) hn_nn)]
    calc c4 * m₄ / (n : ℝ) * |((n.descFactorial (p - s) : ℕ) : ℝ) / (n : ℝ) ^ (p - s) - 1|
      _ ≤ c4 * m₄ / (n : ℝ) * (Cdf / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (hCdf n hn) (div_nonneg (mul_nonneg hc4_nn hm₄_nn) hn_nn)
      _ = (c4 * m₄ * Cdf) / (n : ℝ) ^ 2 := by ring
  have hdecomp : (n : ℂ) ^ (s - 1) * innerGraphSum P₀ ξ₁ n p s α -
      (1 + ((((m₄ - 1) * S_deg : ℝ) : ℂ) / (n : ℂ))) =
      (deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta1 α w) -
        (1 - (((p + 1 - s).choose 2 : ℝ) : ℂ) / (n : ℂ))) +
      (deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta3 α w) - (c3 : ℂ) / (n : ℂ)) +
      (deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta4 α w) - ((c4 * m₄ : ℝ) : ℂ) / (n : ℂ)) +
      deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta5 α w) := by
    rw [mul_innerGraphSum_eq_sum_deltaWeightedSum hMean p s n α, ← hcoeff]
    push_cast; ring
  have h5_le : ‖deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta5 α w)‖ ≤ C5 / (n : ℝ) ^ 2 :=
    norm_deltaWeightedSum_inDelta5_le hp hMom hα_surj hn
  rw [hdecomp]
  calc
    ‖(deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta1 α w) -
          (1 - (((p + 1 - s).choose 2 : ℝ) : ℂ) / (n : ℂ))) +
        (deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta3 α w) - (c3 : ℂ) / (n : ℂ)) +
        (deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta4 α w) - ((c4 * m₄ : ℝ) : ℂ) / (n : ℂ)) +
        deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta5 α w)‖
      ≤ ‖deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta1 α w) -
          (1 - (((p + 1 - s).choose 2 : ℝ) : ℂ) / (n : ℂ))‖ +
        ‖deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta3 α w) - (c3 : ℂ) / (n : ℂ)‖ +
        ‖deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta4 α w) - ((c4 * m₄ : ℝ) : ℂ) / (n : ℂ)‖ +
        ‖deltaWeightedSum P₀ ξ₁ p s n α (fun w ↦ InDelta5 α w)‖ :=
        (norm_add_le _ _).trans
          (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)
    _ ≤ C1 / (n : ℝ) ^ 2 + (c3 * Cdf) / (n : ℝ) ^ 2 +
        (c4 * m₄ * Cdf) / (n : ℝ) ^ 2 + C5 / (n : ℝ) ^ 2 :=
        add_le_add (add_le_add (add_le_add h1_le h3_le) h4_le) h5_le
    _ = (C1 + (c3 + c4 * m₄) * Cdf + C5) / (n : ℝ) ^ 2 := by ring

/-- For every non-tree canonical sequence `α ∈ C_{s,p} \ C_{s,p}^{(1)}` (`1 ≤ p`), the rescaled
inner expectation sum decays as `O(n⁻¹)`. -/
theorem norm_pow_mul_innerGraphSum_le_of_not_mem_canonicalTreeSeqs
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ₁ : Ω₀ → ℂ} {p s : ℕ} (hp : 1 ≤ p)
    (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    {α : Fin p → Fin s} (hα : α ∈ canonicalSeqs s p) (hnot : α ∉ canonicalTreeSeqs s p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ‖(n : ℂ) ^ (s - 1) * innerGraphSum P₀ ξ₁ n p s α‖ ≤ C / (n : ℝ) := by
  have hα_surj : Function.Surjective α := (mem_canonicalSeqs_iff.mp hα).1
  obtain ⟨hs1, hsp⟩ := bounds_of_mem_canonicalSeqs hp hα
  let C : ℝ := (∑ r ∈ Finset.Icc 1 p, ((canonicalSeqs r p).card : ℝ)) * momentBound ξ₁ P₀ (2 * p)
  have hM_nn : 0 ≤ momentBound ξ₁ P₀ (2 * p) :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_momentBound ξ₁ P₀ (2 * p))
  refine ⟨C, mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hM_nn, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [innerGraphSum_def, norm_mul, norm_pow, Complex.norm_natCast]
  calc
    (n : ℝ) ^ (s - 1) * ‖∑ r ∈ Finset.Icc 1 p, ((n.descFactorial r : ℕ) : ℂ) *
        ∑ w ∈ canonicalSeqs r p, canonicalGraphExpectation P₀ ξ₁ n α w‖
      ≤ (n : ℝ) ^ (s - 1) * ∑ r ∈ Finset.Icc 1 p, ‖((n.descFactorial r : ℕ) : ℂ) *
          ∑ w ∈ canonicalSeqs r p, canonicalGraphExpectation P₀ ξ₁ n α w‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ r ∈ Finset.Icc 1 p, ((n : ℝ) ^ (s - 1) * ((n.descFactorial r : ℕ) : ℝ)) *
          ‖∑ w ∈ canonicalSeqs r p, canonicalGraphExpectation P₀ ξ₁ n α w‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [norm_mul, Complex.norm_natCast, mul_assoc]
    _ ≤ ∑ r ∈ Finset.Icc 1 p,
          ((canonicalSeqs r p).card : ℝ) * (momentBound ξ₁ P₀ (2 * p) / (n : ℝ)) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hsum_w : ‖∑ w ∈ canonicalSeqs r p, canonicalGraphExpectation P₀ ξ₁ n α w‖ ≤
            ∑ w ∈ canonicalSeqs r p, ‖canonicalGraphExpectation P₀ ξ₁ n α w‖ := norm_sum_le _ _
        refine (mul_le_mul_of_nonneg_left hsum_w (by positivity)).trans ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun w hw ↦ ?_).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
        by_cases h2 : InDelta2 α w
        · rw [canonicalGraphExpectation_of_inDelta2 hMean n h2, norm_zero, mul_zero]
          exact div_nonneg hM_nn hn_pos.le
        · have hn1 : ¬ InDelta1 α w := fun h1 ↦ by
            have hr_eq : r = p + 1 - s := by have := vertex_sum_of_inDelta1 h1; omega
            subst hr_eq
            exact hnot (mem_canonicalTreeSeqs_iff.mpr ⟨hα, w, mem_delta1Seqs_iff.mpr ⟨hw, h1⟩⟩)
          have hrs : r + s ≤ p := r_add_s_le_of_not_inDelta1_not_inDelta2 hp hα_surj
            (mem_canonicalSeqs_iff.mp hw).1 hn1 h2
          have hexp : s - 1 + r + 1 ≤ p := by omega
          have hdf_le : ((n.descFactorial r : ℕ) : ℝ) ≤ (n : ℝ) ^ r := by
            exact_mod_cast Nat.descFactorial_le_pow n r
          have hpow_le : (n : ℝ) ^ (s - 1) * (n : ℝ) ^ r * (n : ℝ)⁻¹ ^ p ≤ (n : ℝ)⁻¹ := by
            rw [← pow_add, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hn_pos p),
              inv_mul_eq_div, le_div_iff₀ hn_pos, ← pow_succ]
            exact pow_le_pow_right₀ h1n hexp
          calc
            (n : ℝ) ^ (s - 1) * ((n.descFactorial r : ℕ) : ℝ) *
                ‖canonicalGraphExpectation P₀ ξ₁ n α w‖
              ≤ (n : ℝ) ^ (s - 1) * (n : ℝ) ^ r *
                  ((n : ℝ)⁻¹ ^ p * momentBound ξ₁ P₀ (2 * p)) := by
                exact mul_le_mul (mul_le_mul_of_nonneg_left hdf_le (by positivity))
                  (norm_canonicalGraphExpectation_le_momentBound hMom n α w)
                  (norm_nonneg _) (by positivity)
            _ = ((n : ℝ) ^ (s - 1) * (n : ℝ) ^ r * (n : ℝ)⁻¹ ^ p) *
                  momentBound ξ₁ P₀ (2 * p) := by ring
            _ ≤ (n : ℝ)⁻¹ * momentBound ξ₁ P₀ (2 * p) :=
                mul_le_mul_of_nonneg_right hpow_le hM_nn
            _ = momentBound ξ₁ P₀ (2 * p) / (n : ℝ) := by ring
    _ = C / (n : ℝ) := by dsimp only [C]; rw [← Finset.sum_mul, mul_div_assoc]

/-! ### Expected spectral moment limits in linear-growth ($d > 0$) and slow-growth ($d = 0$) -/

private lemma integral_normalizedTrace_eq_sum_canonical {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} [IsProbabilityMeasure P]
    {ξ₁ : Ω₀ → ℂ} {n k m p : ℕ} (hp : 1 ≤ p) (hk : 1 ≤ k) (hn : 1 ≤ n)
    {ξ : Fin m × Fin k × Fin n → Ω → ℂ} (hIndep : iIndepFun ξ P)
    (hIdent : ∀ idx, IdentDistrib (ξ idx) ξ₁ P P₀)
    (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀) (τ : ℕ → ℝ) :
    ∫ ω, normalizedTrace (randomTensorMatrix ξ τ ω) p ∂P =
      (∑ s ∈ Finset.Icc 1 p, ∑ α ∈ canonicalSeqs s p,
        ((((m : ℝ) / ((n : ℝ) ^ k)) ^ s *
          (((m : ℝ) ^ s)⁻¹ *
            ∑ φ : Fin s ↪ Fin m, ∏ t : Fin s, (τ (φ t).val) ^ seqDeg α t) : ℝ) : ℂ) *
          ((n : ℂ) ^ (s - 1) * innerGraphSum P₀ ξ₁ n p s α) ^ k).re := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hM0 : ∀ ω, normalizedTrace (randomTensorMatrix ξ τ ω) p = 0 := fun ω ↦ by
      rw [normalizedTrace_def, randomTensorMatrix_def, tensorSampleMatrix_def]
      simp [zero_pow (by omega : p ≠ 0)]
    simp_rw [hM0, integral_zero]
    symm
    have hsum0 : (∑ s ∈ Finset.Icc 1 p, ∑ α ∈ canonicalSeqs s p,
        ((((0 : ℕ) : ℝ) / ((n : ℝ) ^ k)) ^ s *
          ((((0 : ℕ) : ℝ) ^ s)⁻¹ *
            ∑ φ : Fin s ↪ Fin 0, ∏ t : Fin s, (τ (φ t).val) ^ seqDeg α t) : ℝ) *
          ((n : ℂ) ^ (s - 1) * innerGraphSum P₀ ξ₁ n p s α) ^ k) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun α _ ↦ ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
      simp [zero_pow (by omega : s ≠ 0)]
    rw [hsum0, Complex.zero_re]
  · let idx₀ : Fin m × Fin k × Fin n := (⟨0, hm⟩, ⟨0, hk⟩, ⟨0, hn⟩)
    let e₀ : Fin m × Fin n ↪ Fin m × Fin k × Fin n :=
      ⟨fun ai ↦ (ai.1, ⟨0, hk⟩, ai.2), fun _ _ h ↦ by
        simp only [Prod.mk.injEq, true_and] at h; exact Prod.ext h.1 h.2⟩
    let η : Fin m × Fin n → Ω → ℂ := fun ai ω ↦ ξ (e₀ ai) ω
    have hIdent₀ : ∀ idx, IdentDistrib (ξ idx) (ξ idx₀) P P :=
      fun idx ↦ (hIdent idx).trans (hIdent idx₀).symm
    have hMom₀ : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ idx₀ ω‖ ^ q) P :=
      fun q ↦ (((hIdent idx₀).norm).pow).integrable_iff.mpr (hMom q)
    have hIndepη : iIndepFun η P := hIndep.precomp e₀.injective
    have hIdentη₀ : ∀ ai, IdentDistrib (η ai) (ξ idx₀) P P := fun ai ↦ hIdent₀ (e₀ ai)
    have hIdentη : ∀ ai, IdentDistrib (η ai) ξ₁ P P₀ := fun ai ↦ hIdent (e₀ ai)
    rw [integral_normalizedTrace_randomTensorMatrix hp hIndep hIdent₀ hMom₀ hIndepη hIdentη₀ τ]
    have hmul_re : ∀ z : ℂ, ((n : ℝ) ^ k)⁻¹ * z.re = ((((n : ℝ) ^ k)⁻¹ : ℂ) * z).re := fun z ↦ by
      have h1 : (((n : ℝ) ^ k)⁻¹ : ℂ) = ((((n : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hmul_re]; congr 1
    rw [univ_eq_biUnion_sSequences hp m,
      Finset.sum_biUnion ((pairwiseDisjoint_sSequences p m).subset (Set.subset_univ _)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    rw [sum_sSequences_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hφ : ∀ φ : Fin s ↪ Fin m,
        (∏ t : Fin p, (τ (relabelSeq φ α t).val : ℂ)) *
          (∑ w : Fin p → Fin n, graphFactorExpectation P (singleFactorY η) w (relabelSeq φ α)) ^ k =
        ((∏ t : Fin s, (τ (φ t).val) ^ seqDeg α t : ℝ) : ℂ) *
          (innerGraphSum P₀ ξ₁ n p s α) ^ k := fun φ ↦ by
      rw [sum_graphFactorExpectation_relabelSeq_eq_innerGraphSum hp hIndepη hIdentη α φ,
        prod_relabelSeq_eq_prod_pow_seqDeg φ α (fun a ↦ (τ a.val : ℂ))]
      push_cast; rfl
    simp_rw [hφ, ← Finset.sum_mul]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_n : ((n : ℂ) ^ k) ^ s = (n : ℂ) ^ k * ((n : ℂ) ^ (s - 1)) ^ k := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have : s = 1 + (s - 1) := by omega
      calc k * s = k * (1 + (s - 1)) := congrArg (k * ·) this
        _ = k + (s - 1) * k := by ring
    push_cast
    rw [mul_pow, div_pow, hpow_n]
    field_simp [hm_ne, hn_ne]

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma tendsto_scaled_tau_sum {k m : ℕ → ℕ} {τ m_τ : ℕ → ℝ} {c : ℝ} {s : ℕ}
    (hs : 1 ≤ s) (d : Fin s → ℕ) (hd : ∀ t, 1 ≤ d t)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hk : ∀ᶠ n in atTop, 1 ≤ k n) :
    Tendsto (fun n : ℕ ↦ ((m n : ℝ) / ((n : ℝ) ^ (k n))) ^ s *
        (((m n : ℝ) ^ s)⁻¹ * ∑ φ : Fin s ↪ Fin (m n), ∏ t : Fin s, (τ (φ t).val) ^ d t))
      atTop (nhds (c ^ s * ∏ t : Fin s, m_τ (d t))) := by
  by_cases hc : c = 0
  · subst hc
    rw [zero_pow (by omega : s ≠ 0), zero_mul]
    choose B hB_nn hB using fun t : Fin s ↦ bounded_abs_tau_power_mean hτ (hd t)
    have hbound : ∀ M : ℕ,
        |((M : ℝ) ^ s)⁻¹ * ∑ φ : Fin s ↪ Fin M, ∏ t : Fin s, (τ (φ t).val) ^ d t| ≤
          ∏ t : Fin s, B t := fun M ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc
        ((M : ℝ) ^ s)⁻¹ * |∑ φ : Fin s ↪ Fin M, ∏ t : Fin s, (τ (φ t).val) ^ d t|
          ≤ ((M : ℝ) ^ s)⁻¹ *
              ∑ φ : Fin s ↪ Fin M, |∏ t : Fin s, (τ (φ t).val) ^ d t| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ = ((M : ℝ) ^ s)⁻¹ *
              ∑ φ : Fin s ↪ Fin M, ∏ t : Fin s, |τ (φ t).val| ^ d t := by
            congr 1; refine Finset.sum_congr rfl fun φ _ ↦ ?_
            rw [Finset.abs_prod]
            exact Finset.prod_congr rfl fun t _ ↦ abs_pow _ _
        _ ≤ ((M : ℝ) ^ s)⁻¹ *
              ∑ f : Fin s → Fin M, ∏ t : Fin s, |τ (f t).val| ^ d t := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinj : (∑ φ : Fin s ↪ Fin M, ∏ t : Fin s, |τ (φ t).val| ^ d t) =
                ∑ f ∈ Finset.univ.filter (fun f : Fin s → Fin M ↦ Function.Injective f),
                  ∏ t : Fin s, |τ (f t).val| ^ d t := by
              classical
              exact Finset.sum_bij (fun (φ : Fin s ↪ Fin M) _ ↦ (φ : Fin s → Fin M))
                (fun φ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ.injective⟩)
                (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
                (fun f hf ↦ ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩)
                (fun _ _ ↦ rfl)
            rw [hinj]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦
              Finset.prod_nonneg fun _ _ ↦ by positivity
        _ = ∏ t : Fin s, ((M : ℝ)⁻¹ * ∑ j : Fin M, |τ j.val| ^ d t) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              inv_pow, Fintype.prod_sum]
        _ ≤ ∏ t : Fin s, B t := finset_prod_le_prod Finset.univ
            (fun t _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))
            (fun t _ ↦ hB t M)
    have hpow0 : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / ((n : ℝ) ^ (k n))) ^ s) atTop (nhds 0) := by
      simpa [zero_pow (by omega : s ≠ 0)] using hm.pow s
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hpow0.norm.mul_const (∏ t : Fin s, B t))
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbound (m n)) (by positivity)
  · have hc_nn : 0 ≤ c := ge_of_tendsto' hm fun n ↦ by positivity
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc)
    have hm_top : Tendsto m atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        ((hm.eventually (Ioi_mem_nhds (half_lt_self hc_pos))).and
          (hk.and (eventually_ge_atTop (max 1 ⌈(2 * (N : ℝ)) / c⌉₊))))
      refine ⟨N₀, fun n hn ↦ ?_⟩
      obtain ⟨hdiv, hkn, hn_ge⟩ := hN₀ n hn
      have hn1 : 1 ≤ n := (le_max_left _ _).trans hn_ge
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ (k n) :=
        le_self_pow₀ (by exact_mod_cast hn1) (by omega)
      have h2Nc : (2 * (N : ℝ)) / c ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn_ge)
      have hN_le : (N : ℝ) ≤ (m n : ℝ) := by
        have hmul : (c / 2) * ((n : ℝ) ^ (k n)) < (m n : ℝ) :=
          (lt_div_iff₀ (pow_pos hn_pos (k n))).mp hdiv
        have hmul2 : (c / 2) * (n : ℝ) ≤ (c / 2) * ((n : ℝ) ^ (k n)) :=
          mul_le_mul_of_nonneg_left hpow_ge (half_pos hc_pos).le
        have hmul3 : (N : ℝ) ≤ (c / 2) * (n : ℝ) := by
          have : (N : ℝ) = (c / 2) * ((2 * (N : ℝ)) / c) := by field_simp [hc]
          rw [this]
          exact mul_le_mul_of_nonneg_left h2Nc (half_pos hc_pos).le
        linarith
      exact_mod_cast hN_le
    exact (hm.pow s).mul ((tendsto_injective_tau_moment_prod hτ d hd).comp hm_top)

/-- Unified expected spectral moment convergence across a sequence of probability spaces
`(Ω n, P n)` for any limiting ratios `m n / n ^ (k n) → c` and `k n / n → d` with `1 ≤ k n`
eventually. -/
theorem tendsto_integral_normalizedTrace_of_tendsto_div {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {k m : ℕ → ℕ} {ξ₁ : Ω₀ → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω n → ℂ} {τ m_τ : ℕ → ℝ} {c d : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hIndep : ∀ n, iIndepFun (ξ n) (P n))
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ (P n) P₀) (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0)
    (hVar : rawAbsMoment ξ₁ P₀ 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d))
    (hk : ∀ᶠ n in atTop, 1 ≤ k n) :
    Tendsto (fun n : ℕ ↦ ∫ ω, normalizedTrace (randomTensorMatrix (ξ n) τ ω) p ∂P n)
      atTop (nhds (limitingSpectralMoment c d (rawAbsMoment ξ₁ P₀ 4) m_τ p)) := by
  have hterm : ∀ s ∈ Finset.Icc 1 p, ∀ α ∈ canonicalSeqs s p,
      Tendsto (fun n : ℕ ↦
          ((((m n : ℝ) / ((n : ℝ) ^ (k n))) ^ s *
            (((m n : ℝ) ^ s)⁻¹ *
              ∑ φ : Fin s ↪ Fin (m n), ∏ t : Fin s, (τ (φ t).val) ^ seqDeg α t) : ℝ) : ℂ) *
            ((n : ℂ) ^ (s - 1) * innerGraphSum P₀ ξ₁ n p s α) ^ (k n))
        atTop (nhds (propIndicator (α ∈ canonicalTreeSeqs s p)
          ((c ^ s * ((∏ t : Fin s, m_τ (seqDeg α t)) *
            Real.exp (d * (rawAbsMoment ξ₁ P₀ 4 - 1) *
              ∑ t : Fin s, ((seqDeg α t).choose 2 : ℝ))) : ℝ) : ℂ))) := by
    intro s hs α hα
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have htau_c : Tendsto (fun n : ℕ ↦
        ((((m n : ℝ) / ((n : ℝ) ^ (k n))) ^ s *
          (((m n : ℝ) ^ s)⁻¹ *
            ∑ φ : Fin s ↪ Fin (m n), ∏ t : Fin s, (τ (φ t).val) ^ seqDeg α t) : ℝ) : ℂ))
        atTop (nhds ((c ^ s * ∏ t : Fin s, m_τ (seqDeg α t) : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp
        (tendsto_scaled_tau_sum hs1 (seqDeg α) (one_le_seqDeg_of_mem_canonicalSeqs hα) hτ hm hk)
    by_cases htree : α ∈ canonicalTreeSeqs s p
    · rw [propIndicator_of_true htree]
      obtain ⟨C, _, hC⟩ :=
        norm_pow_mul_innerGraphSum_sub_le_of_mem_canonicalTreeSeqs hp hMean hVar hMom htree
      have hpow : Tendsto (fun n : ℕ ↦
          ((n : ℂ) ^ (s - 1) * innerGraphSum P₀ ξ₁ n p s α) ^ (k n)) atTop
          (nhds ((Real.exp (d * ((rawAbsMoment ξ₁ P₀ 4 - 1) *
            ∑ t : Fin s, ((seqDeg α t).choose 2 : ℝ))) : ℝ) : ℂ)) :=
        tendsto_pow_exp_of_norm_sub_one_add_div_le
          ((eventually_ge_atTop 1).mono fun n hn ↦ hC n hn) hkd
      convert htau_c.mul hpow using 2
      rw [← Complex.ofReal_mul]; congr 1; ring
    · rw [propIndicator_of_false htree]
      obtain ⟨C, _, hC⟩ :=
        norm_pow_mul_innerGraphSum_le_of_not_mem_canonicalTreeSeqs hp hMean hMom hα htree
      have hpow0 : Tendsto (fun n : ℕ ↦
          ((n : ℂ) ^ (s - 1) * innerGraphSum P₀ ξ₁ n p s α) ^ (k n)) atTop (nhds 0) :=
        tendsto_pow_zero_of_norm_le_div ((eventually_ge_atTop 1).mono fun n hn ↦ hC n hn) hk
      have hmul0 := htau_c.mul hpow0
      rwa [mul_zero] at hmul0
  have hsum_c : Tendsto (fun n : ℕ ↦
      ∑ s ∈ Finset.Icc 1 p, ∑ α ∈ canonicalSeqs s p,
        ((((m n : ℝ) / ((n : ℝ) ^ (k n))) ^ s *
          (((m n : ℝ) ^ s)⁻¹ *
            ∑ φ : Fin s ↪ Fin (m n), ∏ t : Fin s, (τ (φ t).val) ^ seqDeg α t) : ℝ) : ℂ) *
          ((n : ℂ) ^ (s - 1) * innerGraphSum P₀ ξ₁ n p s α) ^ (k n))
      atTop (nhds ((limitingSpectralMoment c d (rawAbsMoment ξ₁ P₀ 4) m_τ p : ℝ) : ℂ)) := by
    have hlim := tendsto_finsetSum (Finset.Icc 1 p) fun s hs ↦
      tendsto_finsetSum (canonicalSeqs s p) fun α hα ↦ hterm s hs α hα
    have heq : (∑ s ∈ Finset.Icc 1 p, ∑ α ∈ canonicalSeqs s p,
        propIndicator (α ∈ canonicalTreeSeqs s p)
          ((c ^ s * ((∏ t : Fin s, m_τ (seqDeg α t)) *
            Real.exp (d * (rawAbsMoment ξ₁ P₀ 4 - 1) *
              ∑ t : Fin s, ((seqDeg α t).choose 2 : ℝ))) : ℝ) : ℂ)) =
        ((limitingSpectralMoment c d (rawAbsMoment ξ₁ P₀ 4) m_τ p : ℝ) : ℂ) := by
      classical
      dsimp only [propIndicator]
      rw [limitingSpectralMoment_def]
      push_cast
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : (canonicalSeqs s p).filter (fun α ↦ α ∈ canonicalTreeSeqs s p) =
          canonicalTreeSeqs s p := by
        ext α; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h ↦ (mem_canonicalTreeSeqs_iff.mp h).1
      rw [hfilt]
    rwa [← heq]
  have hre : Tendsto (fun n : ℕ ↦
      (∑ s ∈ Finset.Icc 1 p, ∑ α ∈ canonicalSeqs s p,
        ((((m n : ℝ) / ((n : ℝ) ^ (k n))) ^ s *
          (((m n : ℝ) ^ s)⁻¹ *
            ∑ φ : Fin s ↪ Fin (m n), ∏ t : Fin s, (τ (φ t).val) ^ seqDeg α t) : ℝ) : ℂ) *
          ((n : ℂ) ^ (s - 1) * innerGraphSum P₀ ξ₁ n p s α) ^ (k n)).re)
      atTop (nhds (limitingSpectralMoment c d (rawAbsMoment ξ₁ P₀ 4) m_τ p)) := by
    have hcomp := (Complex.continuous_re.tendsto _).comp hsum_c
    rw [Complex.ofReal_re] at hcomp
    exact hcomp
  refine hre.congr' ((hk.and (eventually_ge_atTop 1)).mono fun n ⟨hkn, hn1⟩ ↦ ?_)
  exact (integral_normalizedTrace_eq_sum_canonical hp hkn hn1 (hIndep n) (hIdent n) hMom τ).symm

/-- Expected spectral moment convergence in the linear-growth regime `k n / n → d > 0`
(Theorem 2.1(i), multi-space form). -/
theorem tendsto_integral_normalizedTrace_of_d_pos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {k m : ℕ → ℕ} {ξ₁ : Ω₀ → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω n → ℂ} {τ m_τ : ℕ → ℝ} {c d : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hd : 0 < d) (hIndep : ∀ n, iIndepFun (ξ n) (P n))
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ (P n) P₀) (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0)
    (hVar : rawAbsMoment ξ₁ P₀ 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, normalizedTrace (randomTensorMatrix (ξ n) τ ω) p ∂P n)
      atTop (nhds (limitingSpectralMoment c d (rawAbsMoment ξ₁ P₀ 4) m_τ p)) :=
  tendsto_integral_normalizedTrace_of_tendsto_div hp hIndep hIdent hMean hVar hMom hτ hm hkd
    ((eventually_two_le_of_tendsto_div_pos hd hkd).mono fun _ h ↦ by omega)

/-- Single-space specialization of `tendsto_integral_normalizedTrace_of_d_pos` when all matrices
live on a common probability space `(Ω, P)`. -/
theorem tendsto_integral_normalizedTrace_single_of_d_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {τ m_τ : ℕ → ℝ} {c d : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hd : 0 < d) (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hkd : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds d)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, normalizedTrace (randomTensorMatrix (ξ n) τ ω) p ∂P)
      atTop (nhds (limitingSpectralMoment c d (rawAbsMoment ξ₁ P 4) m_τ p)) :=
  tendsto_integral_normalizedTrace_of_d_pos hp hd hIndep hIdent hMean hVar hMom hτ hm hkd

/-- Expected spectral moment convergence in the slow-growth regime `k n / n → 0` with `1 ≤ k n`
eventually (Proposition 2.1(i), multi-space form). -/
theorem tendsto_integral_normalizedTrace_of_d_zero {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {k m : ℕ → ℕ} {ξ₁ : Ω₀ → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω n → ℂ} {τ m_τ : ℕ → ℝ} {c : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hIndep : ∀ n, iIndepFun (ξ n) (P n))
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ (P n) P₀) (hMean : ∫ ω, ξ₁ ω ∂P₀ = 0)
    (hVar : rawAbsMoment ξ₁ P₀ 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P₀)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hk0 : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hk : ∀ᶠ n in atTop, 1 ≤ k n) :
    Tendsto (fun n : ℕ ↦ ∫ ω, normalizedTrace (randomTensorMatrix (ξ n) τ ω) p ∂P n)
      atTop (nhds (limitingSpectralMomentZero c m_τ p)) := by
  simpa only [limitingSpectralMoment_zero_d] using
    tendsto_integral_normalizedTrace_of_tendsto_div hp hIndep hIdent hMean hVar hMom hτ hm hk0 hk

/-- Single-space specialization of `tendsto_integral_normalizedTrace_of_d_zero` in the slow-growth
regime `k n / n → 0`. -/
theorem tendsto_integral_normalizedTrace_single_of_d_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k m : ℕ → ℕ} {ξ₁ : Ω → ℂ}
    {ξ : (n : ℕ) → Fin (m n) × Fin (k n) × Fin n → Ω → ℂ} {τ m_τ : ℕ → ℝ} {c : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (hIndep : ∀ n, iIndepFun (ξ n) P)
    (hIdent : ∀ n idx, IdentDistrib (ξ n idx) ξ₁ P P) (hMean : ∫ ω, ξ₁ ω ∂P = 0)
    (hVar : rawAbsMoment ξ₁ P 2 = 1) (hMom : ∀ q : ℕ, Integrable (fun ω ↦ ‖ξ₁ ω‖ ^ q) P)
    (hτ : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ j : Fin M, (τ j.val) ^ q) atTop (nhds (m_τ q)))
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) ^ (k n))) atTop (nhds c))
    (hk0 : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hk : ∀ᶠ n in atTop, 1 ≤ k n) :
    Tendsto (fun n : ℕ ↦ ∫ ω, normalizedTrace (randomTensorMatrix (ξ n) τ ω) p ∂P)
      atTop (nhds (limitingSpectralMomentZero c m_τ p)) :=
  tendsto_integral_normalizedTrace_of_d_zero hp hIndep hIdent hMean hVar hMom hτ hm hk0 hk

end Papers.arxiv_2112_05995
end
