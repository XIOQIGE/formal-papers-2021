module

/- Source paper attribution (adapted work):
   Adapted from: Labib Haddad, "Des critères de transcendance inspirés par un texte de
   Kolberg daté de 1962", arXiv:2103.13307 (v1), https://arxiv.org/abs/2103.13307.
   Copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_13307.KolbergRational
public import Papers.arxiv_2103_13307.Opus2Rational

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Kolberg's Transcendence Theorem over `ℂ`

Formalization under standard Lean axioms of the complex half of Kolberg's 1962 transcendence
theorem (`Théorème`, `Brève esquisse`, and `Démonstration du Théorème de Kolberg`) from Labib
Haddad, *"Des critères de transcendance inspirés par un texte de Kolberg daté de 1962"*
(`arXiv:2103.13307v1`, lines 140–155 and 573–652):

1. `kolbergSeriesPolyComplex`, summability on $\|x\| < e^{-1}$, ratio test $u_{n+1}/u_n \to e$,
   and exact convergence radius `ENNReal.ofReal (Real.exp 1)⁻¹`.
2. **Case $r \neq 0$**: shifted polynomial decomposition $\sum_{k=b}^c p_{a - k} T_k(x, r) =
   S + r^{-a} P(0)$, rational representation $S(t e^{-t}) + r^{-a} P(0) = e^{rt} g(t)$ with
   $g \neq 0$ and $r \notin E(g)$, and complex transcendence.
3. **Case $r = 0$**: Opus 2 decomposition $\sum_{k=b}^c p_{a - k} f_k^\vee(x) = S$, rational
   representation $S(t e^{-t}) = g(t)$ with $0 \notin E(g)$, and complex transcendence.
4. **Complex main theorem**: `transcendental_kolbergSeriesPolyComplex` (all $a \in \mathbb{Z}$,
   generalizing the $a > 0$ statement of `Théorème`).

Real counterparts, Remark 1 ($a \le 0$), and the witness for lines 151 and 607 appear in
`Papers.arxiv_2103_13307.KolbergTheoremReal`.

## Source correspondence

* `main.tex` (`arXiv:2103.13307v1`, lines 140–155, 573–652):
  `kolbergSeriesPolyComplex`, `summable_kolbergSeriesPolyTerm_complex`,
  `tendsto_kolbergSeriesPoly_ratio_complex`, `kolbergSeriesPoly_radius`,
  `kolbergSeriesPolyComplex_decomp_of_ne_zero`,
  `kolbergSeriesPolyComplex_comp_eq_exp_mul_evalAlgRatFunc_of_ne_zero`,
  `kolbergSeriesPolyComplex_decomp_zero`, `kolbergSeriesPolyComplex_comp_eq_evalAlgRatFunc_zero`,
  `transcendental_kolbergSeriesPolyComplex`.

## Formalization notes

* In `main.tex`, lines 151 and 607 (`arXiv:2103.13307v1`), the
  displayed identity $L = x^r S$ omits the $n = 0$ term $x^r r^{-a} P(0)$ of $L = \sum_{k=b}^c
  A_k f_k(x, r)$. See `kolbergSeriesPolyComplex_decomp_of_ne_zero` and
  `Papers.arxiv_2103_13307.KolbergTheoremReal`.
-/

public section

namespace Papers.arxiv_2103_13307

open Filter
open scoped _root_.Polynomial Topology nonZeroDivisors

/-! ### 1. Definition of Kolberg's complex series `S` -/

/-- Kolberg's complex power series
$S = \sum_{n=1}^\infty \frac{(n + r)^{n - a} P(n)}{n!} x^n$. -/
noncomputable def kolbergSeriesPolyComplex (a : ℤ) (r : ℚ) (P : Polynomial ℂ) (x : ℂ) : ℂ :=
  ∑' n : ℕ, (((n + 1 : ℕ) : ℂ) + (r : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - a) *
    P.eval ((n + 1 : ℕ) : ℂ) * x ^ (n + 1) / ((n + 1).factorial : ℂ)

/-- Explicit series definition of `kolbergSeriesPolyComplex`. -/
theorem kolbergSeriesPolyComplex_def (a : ℤ) (r : ℚ) (P : Polynomial ℂ) (x : ℂ) :
    kolbergSeriesPolyComplex a r P x =
      ∑' n : ℕ, (((n + 1 : ℕ) : ℂ) + (r : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - a) *
        P.eval ((n + 1 : ℕ) : ℂ) * x ^ (n + 1) / ((n + 1).factorial : ℂ) := by
  rfl

/-- Vanishing of `kolbergSeriesPolyComplex` at $x = 0$. -/
@[simp]
theorem kolbergSeriesPolyComplex_zero (a : ℤ) (r : ℚ) (P : Polynomial ℂ) :
    kolbergSeriesPolyComplex a r P 0 = 0 := by
  simp [kolbergSeriesPolyComplex_def]

/-! ### 2. Convergence, ratio test, and radius of convergence `1 / e` -/

private lemma norm_eval_nat_succ_le (P : Polynomial ℂ) (n : ℕ) :
    ‖P.eval ((n + 1 : ℕ) : ℂ)‖ ≤
      (∑ j ∈ P.support, ‖P.coeff j‖) * ((n + 1 : ℕ) : ℝ) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (by exact_mod_cast Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp j hj)) (norm_nonneg _)

private lemma summable_norm_kolbergSeriesPolyTerm_complex (a : ℤ) (r : ℚ) (P : Polynomial ℂ)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr : r₀ < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦ ‖(((n + 1 : ℕ) : ℂ) + (r : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - a) *
      P.eval ((n + 1 : ℕ) : ℂ)‖ * r₀ ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
  let C : ℝ := ∑ j ∈ P.support, ‖P.coeff j‖
  let d : ℕ := P.natDegree
  have hbase : Summable (fun n : ℕ ↦ (C * (2 : ℝ) ^ d) *
      (‖((r : ℂ) + ((n + 1 : ℕ) : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - (a - (d : ℤ)))‖ *
        r₀ ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
    ((summable_norm_kolbergTerm_complex (a - (d : ℤ)) (r : ℂ) hr₀ hr).comp_injective
      Nat.succ_injective).mul_left (C * (2 : ℝ) ^ d)
  refine Summable.of_norm_bounded_eventually_nat hbase ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 * |(r : ℝ)| + 2))] with n hn
  have hN : 2 * |(r : ℝ)| + 2 ≤ ((n + 1 : ℕ) : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hn; have := Nat.le_ceil (2 * |(r : ℝ)| + 2)
    push_cast; linarith
  have hadd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + (r : ℝ) := by linarith [neg_abs_le (r : ℝ)]
  have hle_two : ((n + 1 : ℕ) : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ) + (r : ℝ)) := by
    linarith [neg_abs_le (r : ℝ)]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul]
  have hP : ‖P.eval ((n + 1 : ℕ) : ℂ)‖ ≤ C * ((2 : ℝ) ^ d * (((n + 1 : ℕ) : ℝ) + (r : ℝ)) ^ d) :=
    (norm_eval_nat_succ_le P n).trans <| mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hle_two d).trans_eq (mul_pow _ _ _)) (by positivity)
  have hpow_eq : ‖(((n + 1 : ℕ) : ℂ) + (r : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - a)‖ *
      (((n + 1 : ℕ) : ℝ) + (r : ℝ)) ^ d =
      ‖((r : ℂ) + ((n + 1 : ℕ) : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - (a - (d : ℤ)))‖ := by
    rw [add_comm (r : ℂ), norm_zpow, norm_zpow,
      show (((n + 1 : ℕ) : ℂ) + (r : ℂ)) = ((((n + 1 : ℕ) : ℝ) + (r : ℝ) : ℝ) : ℂ) by
        push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hadd_pos,
      ← zpow_natCast (((n + 1 : ℕ) : ℝ) + (r : ℝ)) d, ← zpow_add₀ hadd_pos.ne']
    congr 1; ring
  calc ‖(((n + 1 : ℕ) : ℂ) + (r : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - a)‖ *
        ‖P.eval ((n + 1 : ℕ) : ℂ)‖ * r₀ ^ (n + 1) / ((n + 1).factorial : ℝ)
      ≤ ‖(((n + 1 : ℕ) : ℂ) + (r : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - a)‖ *
          (C * ((2 : ℝ) ^ d * (((n + 1 : ℕ) : ℝ) + (r : ℝ)) ^ d)) * r₀ ^ (n + 1) /
          ((n + 1).factorial : ℝ) := by gcongr
    _ = (C * (2 : ℝ) ^ d) *
          (‖((r : ℂ) + ((n + 1 : ℕ) : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - (a - (d : ℤ)))‖ *
            r₀ ^ (n + 1) / ((n + 1).factorial : ℝ)) := by rw [← hpow_eq]; ring

/-- Summability of Kolberg's complex series `kolbergSeriesPolyComplex` for $\|x\| < e^{-1}$. -/
theorem summable_kolbergSeriesPolyTerm_complex (a : ℤ) (r : ℚ) (P : Polynomial ℂ) {x : ℂ}
    (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℂ) + (r : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - a) *
        P.eval ((n + 1 : ℕ) : ℂ) * x ^ (n + 1) / ((n + 1).factorial : ℂ)) :=
  Summable.of_norm <| (summable_norm_kolbergSeriesPolyTerm_complex a r P (norm_nonneg x) hx).congr
    fun n ↦ by simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast]

private lemma tendsto_inv_natCast_complex : Tendsto (fun n : ℕ ↦ ((n : ℂ))⁻¹) atTop (𝓝 0) :=
  ((Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).congr fun n ↦ by simp

private lemma tendsto_eval_div_pow_natDegree {P : Polynomial ℂ} :
    Tendsto (fun n : ℕ ↦ P.eval (n : ℂ) / (n : ℂ) ^ P.natDegree) atTop (𝓝 P.leadingCoeff) := by
  let d : ℕ := P.natDegree
  have hsum : Tendsto (fun n : ℕ ↦ P.leadingCoeff +
      ∑ j ∈ Finset.range d, P.coeff j * ((n : ℂ)⁻¹) ^ (d - j))
      atTop (𝓝 (P.leadingCoeff + ∑ _j ∈ Finset.range d, 0)) :=
    tendsto_const_nhds.add (tendsto_finsetSum _ fun j hj ↦ by
      have hdj : d - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simpa [zero_pow hdj] using tendsto_const_nhds.mul (tendsto_inv_natCast_complex.pow (d - j)))
  rw [Finset.sum_const_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
    add_comm, add_div, mul_div_cancel_right₀ _ (pow_ne_zero d hn0), Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hd_eq : (n : ℂ) ^ d = (n : ℂ) ^ j * (n : ℂ) ^ (d - j) := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hj).le]
  rw [mul_div_assoc, inv_pow, ← div_eq_mul_inv, hd_eq]
  field_simp [pow_ne_zero j hn0, pow_ne_zero (d - j) hn0]

private lemma eventually_eval_natCast_ne_zero {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∀ᶠ n : ℕ in atTop, P.eval (n : ℂ) ≠ 0 := by
  filter_upwards [tendsto_eval_div_pow_natDegree.eventually_ne
    (Polynomial.leadingCoeff_ne_zero.mpr hP)] with n hn h0
  exact hn (by rw [h0, zero_div])

private lemma tendsto_eval_succ_div_eval_complex {P : Polynomial ℂ} (hP : P ≠ 0) :
    Tendsto (fun n : ℕ ↦ P.eval ((n + 1 : ℕ) : ℂ) / P.eval (n : ℂ)) atTop (𝓝 1) := by
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have h1 := tendsto_eval_div_pow_natDegree (P := P).comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun n : ℕ ↦ (1 + ((n : ℂ))⁻¹) ^ P.natDegree) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ)).add tendsto_inv_natCast_complex).pow P.natDegree
  have hprod := (h1.div tendsto_eval_div_pow_natDegree hlc).mul h3
  rw [div_self hlc, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_eval_natCast_ne_zero hP] with n hn hPn
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h1n : (1 + ((n : ℂ))⁻¹) ^ P.natDegree =
      ((n + 1 : ℕ) : ℂ) ^ P.natDegree / (n : ℂ) ^ P.natDegree := by
    rw [← div_pow]; congr 1; push_cast; field_simp [hn0]
  dsimp only [Pi.div_apply, Function.comp_apply]; rw [h1n]
  field_simp [pow_ne_zero P.natDegree hn0, pow_ne_zero P.natDegree hn1, hPn]

/-- **Complex ratio test for Kolberg's series `S`**: for $P \neq 0$, the ratio $u_{n+1} / u_n$ of
$u_n = (n + r)^{n - a} P(n) / n!$ converges to $e$. -/
theorem tendsto_kolbergSeriesPoly_ratio_complex (a : ℤ) (r : ℚ) {P : Polynomial ℂ}
    (hP : P ≠ 0) :
    Tendsto
      (fun n : ℕ ↦
        ((((n + 1 : ℕ) : ℂ) + (r : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - a) *
            P.eval ((n + 1 : ℕ) : ℂ) / ((n + 1).factorial : ℂ)) /
          (((n : ℂ) + (r : ℂ)) ^ ((n : ℤ) - a) * P.eval (n : ℂ) / (n.factorial : ℂ)))
      atTop (𝓝 (Complex.exp 1)) := by
  have hmul := (tendsto_kolbergCoeff_ratio_complex a (r : ℂ)).mul
    (tendsto_eval_succ_div_eval_complex hP)
  rw [mul_one] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [add_comm (r : ℂ) ((n + 1 : ℕ) : ℂ), add_comm (r : ℂ) (n : ℂ)]; ring

/-- **Exact radius of convergence $1 / e$ for Kolberg's series `S`**: for $P \neq 0$, the power
series $\sum_{n=1}^\infty (n + r)^{n - a} P(n) x^n / n!$ has convergence radius `e⁻¹`. -/
theorem kolbergSeriesPoly_radius (a : ℤ) (r : ℚ) {P : Polynomial ℂ} (hP : P ≠ 0) :
    (FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ ↦
      if n = 0 then 0 else ((n : ℂ) + (r : ℂ)) ^ ((n : ℤ) - a) *
        P.eval (n : ℂ) / (n.factorial : ℂ))).radius =
      ENNReal.ofReal (Real.exp 1)⁻¹ := by
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else
    ((n : ℂ) + (r : ℂ)) ^ ((n : ℤ) - a) * P.eval (n : ℂ) / (n.factorial : ℂ)
  let eNN : NNReal := ⟨Real.exp 1, (Real.exp_pos 1).le⟩
  have he_ne : eNN ≠ 0 := NNReal.coe_ne_zero.mp (show (eNN : ℝ) ≠ 0 from (Real.exp_pos 1).ne')
  have hnorm : Tendsto (fun n : ℕ ↦ ‖c (n + 1)‖ / ‖c n‖) atTop (𝓝 (eNN : ℝ)) := by
    have h1 := (tendsto_kolbergSeriesPoly_ratio_complex a r hP).norm
    have hexp : ‖Complex.exp 1‖ = (eNN : ℝ) := by
      change ‖Complex.exp 1‖ = Real.exp 1; simp [Complex.norm_exp]
    rw [hexp] at h1
    exact h1.congr' (by filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn; simp [c, hn.ne'])
  rw [FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto ℂ c he_ne hnorm,
    ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (Real.exp_pos 1).le)]
  congr 1

/-! ### 3. Shared rational-function and power-series helpers -/

private lemma ratFunc_eval_finsetSum.{u} {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (t : L) {ι : Type*} (s : Finset ι) (f : ι → RatFunc K)
    (hf : ∀ i ∈ s, (f i).denom.eval₂ φ t ≠ 0) :
    (∑ i ∈ s, f i).denom.eval₂ φ t ≠ 0 ∧
      RatFunc.eval φ t (∑ i ∈ s, f i) = ∑ i ∈ s, RatFunc.eval φ t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_den := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_den, hs_eval⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hsum_den : (f a + ∑ i ∈ s, f i).denom.eval₂ φ t ≠ 0 := fun h0 ↦
      mul_ne_zero ha_den hs_den <| by
        rw [← Polynomial.eval₂_mul]
        exact Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ t (RatFunc.denom_add_dvd _ _) h0
    rw [Finset.sum_insert ha]
    exact ⟨hsum_den, by rw [RatFunc.eval_add φ t ha_den hs_den, hs_eval, Finset.sum_insert ha]⟩

private lemma ratFunc_denom_C_mul {K : Type*} [Field K] (c : K) (g : RatFunc K) :
    (RatFunc.C c * g).denom ∣ g.denom := by
  have h := RatFunc.denom_mul_dvd (RatFunc.C c) g
  rwa [RatFunc.denom_C, one_mul] at h

private noncomputable def kolbergRatPiece (k : ℤ) (r : ℚ) : RatFunc ℚ :=
  if 1 ≤ k then
    let m : ℕ := (k - 1).toNat
    algebraMap ℚ[X] (RatFunc ℚ) (∑ j ∈ Finset.range (m + 1),
      Polynomial.C (RatFunc.eval (RingHom.id ℚ) r ((kolbergPolyQ m).coeff j)) * Polynomial.X ^ j)
  else
    let m : ℕ := (-k).toNat
    algebraMap ℚ[X] (RatFunc ℚ) (∑ j ∈ Finset.range (m + 1),
        Polynomial.C (((kolbergPolyP m).coeff j).eval r) * (1 - Polynomial.X) ^ (m - j)) /
      algebraMap ℚ[X] (RatFunc ℚ) ((1 - Polynomial.X) ^ (2 * m + 1))

private lemma kolbergRatPiece_denom_eval₂_ne_zero {L : Type*} [Field L] (φ : ℚ →+* L)
    (k : ℤ) (r : ℚ) {t : L} (ht : 1 - t ≠ 0) :
    (kolbergRatPiece k r).denom.eval₂ φ t ≠ 0 := by
  by_cases hk : 1 ≤ k
  · simp only [kolbergRatPiece, ite_eq_left hk, RatFunc.denom_algebraMap, Polynomial.eval₂_one]
    exact one_ne_zero
  · let Q : Polynomial ℚ := (1 - Polynomial.X) ^ (2 * (-k).toNat + 1)
    have hQ0 : Q ≠ 0 := pow_ne_zero _ fun h ↦ by
      have := congrArg (Polynomial.eval 0) h; simp at this
    have hdvd : (kolbergRatPiece k r).denom ∣ Q := by
      simp only [kolbergRatPiece, ite_eq_right hk]
      exact (RatFunc.denom_dvd hQ0).mpr ⟨_, rfl⟩
    intro h0
    have hQe := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ t hdvd h0
    dsimp only [Q] at hQe
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X] at hQe
    exact pow_ne_zero _ ht hQe

private lemma ratFunc_eval_map_self {L : Type} [Field L] (f : ℚ →+* L) (r : ℚ) (c : RatFunc ℚ) :
    RatFunc.eval f (f r) c = f (RatFunc.eval (RingHom.id ℚ) r c) := by
  rw [RatFunc.eval, RatFunc.eval, map_div₀]
  have h1 : c.num.eval₂ f (f r) = f (c.num.eval r) := by
    rw [← Polynomial.eval₂_id (p := c.num), Polynomial.hom_eval₂, RingHom.comp_id]
  have h2 : c.denom.eval₂ f (f r) = f (c.denom.eval r) := by
    rw [← Polynomial.eval₂_id (p := c.denom), Polynomial.hom_eval₂, RingHom.comp_id]
  rw [h1, h2]; rfl

private lemma eval_kolbergRatPiece_eq (k : ℤ) {r : ℚ}
    (hr_poles : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < k → r ≠ -(j : ℚ)) (hr0 : r ≠ 0)
    {t : ℂ} (ht : 1 - t ≠ 0) :
    RatFunc.eval (algebraMap ℚ ℂ) t (kolbergRatPiece k r) =
      RatFunc.eval (algebraMap ℚ ℂ) t (kolbergRatFuncAt k r) := by
  by_cases hk : 1 ≤ k
  · let m : ℕ := (k - 1).toNat
    have hr_add : ∀ j : ℕ, j ≤ m → r + (j : ℚ) ≠ 0 := fun j hj ↦ by
      by_cases hj0 : j = 0
      · subst hj0; simpa using hr0
      · exact fun h0 ↦ hr_poles j (by omega) (by omega) (eq_neg_of_add_eq_zero_left h0)
    rw [show k = (m : ℤ) + 1 by omega, eval_kolbergRatFuncAt_succ_nat (algebraMap ℚ ℂ) m hr_add t]
    simp only [kolbergRatPiece, ite_eq_left (by omega : (1 : ℤ) ≤ (m : ℤ) + 1),
      show ((m : ℤ) + 1 - 1).toNat = m by omega]
    rw [RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
      Polynomial.eval₂_finsetSum]
    rw [Polynomial.sum_def, Finset.sum_subset (s₂ := Finset.range (m + 1))
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((natDegree_kolbergPolyQ m) ▸ Polynomial.le_natDegree_of_mem_supp j hj)))
      (fun j _ hj ↦ by simp [Polynomial.notMem_support_iff.mp hj])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    rw [ratFunc_eval_map_self (algebraMap ℚ ℂ) r]
  · let m : ℕ := (-k).toNat
    rw [show k = -(m : ℤ) by omega, eval_kolbergRatFuncAt_neg_nat (algebraMap ℚ ℂ) m r ht]
    simp only [kolbergRatPiece, ite_eq_right (by omega : ¬ (1 : ℤ) ≤ -(m : ℤ)), neg_neg,
      Int.toNat_natCast]
    rw [ratFunc_eval_div_algebraMap (algebraMap ℚ ℂ) _ _ (by
        rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
        exact pow_ne_zero _ ht),
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one,
      Polynomial.eval₂_X, Polynomial.eval₂_eq_sum_range' _ (n := m + 1)
        (by rw [natDegree_kolbergPolyP]; exact Nat.lt_succ_self m),
      Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_one, Polynomial.eval₂_X, RingHom.coe_comp, Function.comp_apply,
      Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom, Polynomial.eval_map]
    have hcoeff : (algebraMap ℚ ℂ) (((kolbergPolyP m).coeff j).eval r) =
        ((kolbergPolyP m).coeff j).eval₂ (algebraMap ℚ ℂ) (algebraMap ℚ ℂ r) := by
      rw [← Polynomial.eval₂_id (p := (kolbergPolyP m).coeff j), Polynomial.hom_eval₂,
        RingHom.comp_id]
    have hexp : (1 - t) ^ (m - j) / (1 - t) ^ (2 * m + 1) =
        (1 - t) ^ (-((m : ℤ) + 1)) * ((1 - t)⁻¹) ^ j := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ ht, inv_pow, ← zpow_natCast, ← zpow_neg,
        ← zpow_add₀ ht]; congr 1; omega
    rw [hcoeff, mul_div_assoc, hexp]; ring

private noncomputable def ratFuncAlgMap : RatFunc ℚ →+* RatFunc (algebraicClosure ℚ ℂ) :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ (algebraicClosure ℚ ℂ)))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective))

private lemma mapRatFunc_denom_eval₂_ne_zero {K : Type*} [Field K]
    (f : ℚ →+* K) (hf : ℚ[X]⁰ ≤ K[X]⁰.comap (Polynomial.mapRingHom f))
    (φ : K →+* ℂ) (t : ℂ) (g₀ : RatFunc ℚ) (hg₀ : g₀.denom.eval₂ (φ.comp f) t ≠ 0) :
    (RatFunc.mapRingHom (Polynomial.mapRingHom f) hf g₀).denom.eval₂ φ t ≠ 0 := by
  let ψ := RatFunc.mapRingHom (Polynomial.mapRingHom f) hf
  have hden0 : g₀.denom.map f ≠ 0 :=
    (Polynomial.map_ne_zero_iff f.injective).mpr (RatFunc.denom_ne_zero g₀)
  have hdiv : ψ g₀ = algebraMap K[X] (RatFunc K) (g₀.num.map f) /
      algebraMap K[X] (RatFunc K) (g₀.denom.map f) := by
    conv_lhs => rw [← RatFunc.num_div_denom g₀]
    simpa [ψ, RatFunc.coe_mapRingHom_eq_coe_map] using
      RatFunc.map_apply_div (Polynomial.mapRingHom f) hf g₀.num g₀.denom
  have hdvd : (ψ g₀).denom ∣ g₀.denom.map f := (RatFunc.denom_dvd hden0).mpr ⟨g₀.num.map f, hdiv⟩
  intro h0; apply hg₀; rw [← Polynomial.eval₂_map]
  exact Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ t hdvd h0

private lemma evalAlgRatFunc_sum_C_mul_ratFuncAlgMap {ι : Type*} (s : Finset ι)
    (c : ι → algebraicClosure ℚ ℂ) (f : ι → RatFunc ℚ) {t : ℂ}
    (ht : ∀ k ∈ s, (f k).denom.eval₂ (algebraMap ℚ ℂ) t ≠ 0) :
    Complex.evalAlgRatFunc (∑ k ∈ s, RatFunc.C (c k) * ratFuncAlgMap (f k)) t =
      ∑ k ∈ s, (algebraMap (algebraicClosure ℚ ℂ) ℂ (c k)) *
        RatFunc.eval (algebraMap ℚ ℂ) t (f k) := by
  let φ := algebraMap (algebraicClosure ℚ ℂ) ℂ
  have hmap_den : ∀ k ∈ s, (ratFuncAlgMap (f k)).denom.eval₂ φ t ≠ 0 := fun k hk ↦ by
    refine mapRatFunc_denom_eval₂_ne_zero (algebraMap ℚ (algebraicClosure ℚ ℂ)) _ φ t _ ?_
    rw [← IsScalarTower.algebraMap_eq ℚ (algebraicClosure ℚ ℂ) ℂ]; exact ht k hk
  have hterm_den : ∀ k ∈ s, (RatFunc.C (c k) * ratFuncAlgMap (f k)).denom.eval₂ φ t ≠ 0 :=
    fun k hk h0 ↦ hmap_den k hk
      (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ t (ratFunc_denom_C_mul _ _) h0)
  rw [Complex.evalAlgRatFunc_def, (ratFunc_eval_finsetSum φ t s _ hterm_den).2]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [RatFunc.eval_mul φ t (by simp) (hmap_den k hk), RatFunc.eval_C,
    ← Complex.evalAlgRatFunc_def]
  congr 1
  exact Complex.evalAlgRatFunc_map_rat (f k) t

private lemma ratFunc_eval_C_mul_zpow {K : Type} [Field K] (φ : K →+* ℂ)
    (c : K) (n : ℤ) {u : ℂ} (hu : u ≠ 0) :
    RatFunc.eval φ u (RatFunc.C c * (RatFunc.X : RatFunc K) ^ n) = φ c * u ^ n := by
  cases n with
  | ofNat m =>
    have h : RatFunc.C c * (RatFunc.X : RatFunc K) ^ (m : ℤ) =
        algebraMap K[X] (RatFunc K) (Polynomial.C c * Polynomial.X ^ m) := by
      simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [Int.ofNat_eq_natCast, h, RatFunc.eval_algebraMap]; simp
  | negSucc m =>
    have h : RatFunc.C c * (RatFunc.X : RatFunc K) ^ (Int.negSucc m) =
        algebraMap K[X] (RatFunc K) (Polynomial.C c) /
          algebraMap K[X] (RatFunc K) (Polynomial.X ^ (m + 1)) := by
      rw [zpow_negSucc, ← RatFunc.algebraMap_X, ← map_pow, RatFunc.algebraMap_C, div_eq_mul_inv]
    rw [h, ratFunc_eval_div_algebraMap φ (Polynomial.C c) (Polynomial.X ^ (m + 1))
        (by simp [pow_ne_zero _ hu])]
    simp [div_eq_mul_inv, zpow_negSucc]

private noncomputable def liftAlgPoly (P : Polynomial ℂ)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) : Polynomial (algebraicClosure ℚ ℂ) :=
  ∑ i ∈ P.support,
    Polynomial.monomial i (⟨P.coeff i, (hP_alg i).isIntegral⟩ : algebraicClosure ℚ ℂ)

private lemma liftAlgPoly_map (P : Polynomial ℂ)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) :
    (liftAlgPoly P hP_alg).map (algebraMap (algebraicClosure ℚ ℂ) ℂ) = P := by
  rw [liftAlgPoly, Polynomial.map_sum]; simp_rw [Polynomial.map_monomial]
  exact P.as_sum_support.symm

private lemma natTrailingDegree_map_eq_of_injective {R S : Type*} [Semiring R] [Semiring S]
    {f : R →+* S} (hf : Function.Injective f) (p : Polynomial R) :
    (p.map f).natTrailingDegree = p.natTrailingDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hpf : p.map f ≠ 0 := (Polynomial.map_ne_zero_iff hf).mpr hp
    refine le_antisymm ?_ ?_
    · refine Polynomial.natTrailingDegree_le_of_ne_zero ?_
      rw [Polynomial.coeff_map]
      exact fun h ↦ Polynomial.trailingCoeff_ne_zero.mpr hp (hf (h.trans (map_zero f).symm))
    · refine Polynomial.natTrailingDegree_le_of_ne_zero fun h0 ↦ ?_
      have := Polynomial.trailingCoeff_ne_zero.mpr hpf
      rw [Polynomial.trailingCoeff, Polynomial.coeff_map, h0, map_zero] at this
      exact this rfl

private lemma polynomial_eq_sum_Icc {R : Type*} [Semiring R] (P : Polynomial R) :
    P = ∑ j ∈ Finset.Icc P.natTrailingDegree P.natDegree,
      Polynomial.C (P.coeff j) * Polynomial.X ^ j := by
  ext i
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq]
  split_ifs with hi
  · rfl
  · rcases lt_or_ge i P.natTrailingDegree with hlt | hge
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_Icc] at hi; omega)

private lemma sum_Icc_sub_nat {α : Type*} [AddCommMonoid α] (a : ℤ) {q m : ℕ} (hqm : q ≤ m)
    (f : ℤ → α) :
    ∑ k ∈ Finset.Icc (a - (m : ℤ)) (a - (q : ℤ)), f k =
      ∑ j ∈ Finset.Icc q m, f (a - (j : ℤ)) := by
  refine (Finset.sum_bij (fun (j : ℕ) _ ↦ a - (j : ℤ)) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
  · intro _ _ _ _ h; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨(a - k).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private noncomputable def treeSeqU (j : ℕ) : ℂ := ((1 / ((j + 10 : ℕ) : ℝ) : ℝ) : ℂ)

private noncomputable def treeSeqZ (j : ℕ) : ℂ := treeSeqU j * Complex.exp (-treeSeqU j)

private lemma treeSeq_mem (j : ℕ) :
    ‖treeSeqU j‖ < 1 ∧ ‖treeSeqZ j‖ < (Real.exp 1)⁻¹ ∧ treeSeqU j ≠ 0 := by
  have hu0 : 0 ≤ (1 / ((j + 10 : ℕ) : ℝ) : ℝ) := by positivity
  have hu1 : (1 / ((j + 10 : ℕ) : ℝ) : ℝ) < 1 := by
    rw [one_div, inv_lt_one_iff₀]; right; norm_cast; omega
  obtain ⟨h1, h2⟩ := mem_treeDomain_iff.mp (ofReal_mem_treeDomain hu0 hu1)
  exact ⟨h1, h2, by dsimp only [treeSeqU]; rw [Complex.ofReal_ne_zero]; positivity⟩

private lemma treeSeqZ_tendsto : Tendsto treeSeqZ atTop (𝓝 0) := by
  have h0 : Tendsto (fun j : ℕ ↦ (1 / ((j + 10 : ℕ) : ℝ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 10))).congr
      fun j ↦ by simp [one_div]
  have h0C : Tendsto treeSeqU atTop (𝓝 0) :=
    ((Complex.continuous_ofReal.tendsto 0).comp h0).congr fun _ ↦ rfl
  have hexp0 : Tendsto (fun j ↦ Complex.exp (-treeSeqU j)) atTop (𝓝 (Complex.exp (-0))) :=
    Complex.continuous_exp.continuousAt.tendsto.comp h0C.neg
  rw [neg_zero, Complex.exp_zero] at hexp0
  have hprod : Tendsto (fun j ↦ treeSeqU j * Complex.exp (-treeSeqU j)) atTop (𝓝 (0 * 1)) :=
    h0C.mul hexp0
  rwa [zero_mul] at hprod

private lemma treeSeqZ_ne_zero (j : ℕ) : treeSeqZ j ≠ 0 :=
  mul_ne_zero (treeSeq_mem j).2.2 (Complex.exp_ne_zero _)

private noncomputable def kolbergExpCoeff (a : ℤ) (r : ℚ) (P : Polynomial ℂ) (c₀ : ℂ) : ℕ → ℂ
  | 0 => c₀
  | m + 1 => (((m + 1 : ℕ) : ℂ) + (r : ℂ)) ^ (((m + 1 : ℕ) : ℤ) - a) * P.eval ((m + 1 : ℕ) : ℂ)

private lemma summable_norm_kolbergExpCoeff (a : ℤ) (r : ℚ) (P : Polynomial ℂ) (c₀ : ℂ)
    {r₀ : ℝ} (hr₀0 : 0 ≤ r₀) (hr₀ : r₀ < (Real.exp 1)⁻¹) :
    Summable (fun n : ℕ ↦ ‖kolbergExpCoeff a r P c₀ n‖ * r₀ ^ n / (n.factorial : ℝ)) := by
  rw [← summable_nat_add_iff 1]; exact summable_norm_kolbergSeriesPolyTerm_complex a r P hr₀0 hr₀

private lemma tsum_kolbergExpCoeff (a : ℤ) (r : ℚ) (P : Polynomial ℂ) (c₀ : ℂ)
    {z : ℂ} (hz : ‖z‖ < (Real.exp 1)⁻¹) :
    (∑' n : ℕ, kolbergExpCoeff a r P c₀ n * z ^ n / (n.factorial : ℂ)) =
      kolbergSeriesPolyComplex a r P z + c₀ := by
  have hsum : Summable (fun n : ℕ ↦ kolbergExpCoeff a r P c₀ n * z ^ n / (n.factorial : ℂ)) :=
    (summable_nat_add_iff 1).mp (summable_kolbergSeriesPolyTerm_complex a r P hz)
  rw [hsum.tsum_eq_zero_add]
  simp [kolbergExpCoeff, kolbergSeriesPolyComplex_def, add_comm]

private lemma not_eq_polynomial_of_taylor {c : ℕ → ℂ}
    (ha : ∀ r : ℝ, 0 ≤ r → r < (Real.exp 1)⁻¹ →
      Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n / (n.factorial : ℝ)))
    (hc_nz : ∃ᶠ n : ℕ in atTop, c n ≠ 0) :
    let h : ℂ → ℂ := fun z ↦ ∑' n : ℕ, c n * z ^ n / (n.factorial : ℂ)
    ∀ (c₀ : ℂ) (m₀ : ℕ), ¬ (∀ j : ℕ, h (treeSeqZ j) = c₀ * treeSeqZ j ^ m₀) := by
  intro h c₀ m₀ hz_eq
  have hε : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  have hh_an := analyticOnNhd_expSeries_complex hε ha
  have hh_ps := hasFPowerSeriesOnBall_expSeries_complex hε ha
  have hΦ_an : AnalyticOnNhd ℂ (fun z ↦ h z - c₀ * z ^ m₀) (Metric.ball 0 (Real.exp 1)⁻¹) :=
    fun z hz ↦ (hh_an z hz).sub (analyticAt_const.mul (analyticAt_id.pow m₀))
  have hfreq := frequently_eq_of_tendsto_ne (f := fun z ↦ h z - c₀ * z ^ m₀) (g := 0)
    treeSeqZ_tendsto treeSeqZ_ne_zero (fun j ↦ sub_eq_zero.mpr (hz_eq j))
  have hEq0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero hΦ_an
    (convex_ball (0 : ℂ) (Real.exp 1)⁻¹).isPreconnected (Metric.mem_ball_self hε) hfreq
  have hev : h =ᶠ[𝓝 0] fun z : ℂ ↦ c₀ * z ^ m₀ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with z hz; exact sub_eq_zero.mp (hEq0 hz)
  let q_coeff : ℕ → ℂ := fun k ↦ if k = m₀ then c₀ else 0
  let q := FormalMultilinearSeries.ofScalars ℂ q_coeff
  have hq_rad : (1 : ENNReal) ≤ q.radius :=
    q.le_radius_of_tendsto (l := 0) (tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop m₀] with k hk; simp [q, q_coeff, hk.ne'])
  have hq_ball : HasFPowerSeriesOnBall (fun z : ℂ ↦ c₀ * z ^ m₀) q 0 1 :=
    ⟨hq_rad, zero_lt_one, fun {z} _ ↦ by
      rw [zero_add]
      refine (hasSum_ite_eq m₀ (c₀ * z ^ m₀)).congr_fun fun k ↦ ?_
      simp only [q, q_coeff, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      split_ifs with hk <;> simp [hk]⟩
  have hpq :=
    (hh_ps.hasFPowerSeriesAt.congr hev).eq_formalMultilinearSeries hq_ball.hasFPowerSeriesAt
  obtain ⟨k, hck, hk_gt⟩ := (hc_nz.and_eventually (eventually_gt_atTop m₀)).exists
  have h0 : c k / (k.factorial : ℂ) = 0 := by
    have := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p k (fun _ ↦ (1 : ℂ))) hpq
    simpa [q, q_coeff, hk_gt.ne'] using this
  exact hck ((div_eq_zero_iff.mp h0).resolve_right
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))

private lemma kolbergSeriesPolyComplex_not_eventually_poly (a : ℤ) (r : ℚ) {P : Polynomial ℂ}
    (hP : P ≠ 0) (c_const : ℂ) :
    ∀ (c₀ : ℂ) (m₀ : ℕ), ¬ (∀ j : ℕ,
      kolbergSeriesPolyComplex a r P (treeSeqZ j) + c_const = c₀ * treeSeqZ j ^ m₀) := by
  have hcoeff_nz : ∃ᶠ n : ℕ in atTop, kolbergExpCoeff a r P c_const n ≠ 0 := by
    have hr_ne : ∀ᶠ n : ℕ in atTop, (n : ℂ) + (r : ℂ) ≠ 0 := by
      filter_upwards [eventually_gt_atTop (Nat.ceil ‖(r : ℂ)‖)] with n hn h0
      have hn_norm : (n : ℝ) = ‖(r : ℂ)‖ := by
        simpa [Complex.norm_natCast] using congrArg norm (eq_neg_of_add_eq_zero_left h0)
      linarith [lt_of_le_of_lt (Nat.le_ceil ‖(r : ℂ)‖) (Nat.cast_lt.mpr hn)]
    have hev : ∀ᶠ m : ℕ in atTop, kolbergExpCoeff a r P c_const (m + 1) ≠ 0 := by
      filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_eval_natCast_ne_zero hP),
        (tendsto_add_atTop_nat 1).eventually hr_ne] with m hPm hrm
      exact mul_ne_zero (zpow_ne_zero _ hrm) hPm
    exact ((tendsto_add_atTop_nat 1).frequently hev.frequently).mono fun _ h ↦ h
  intro c₀ m₀ hz
  refine not_eq_polynomial_of_taylor
    (fun r₀ hr₀0 hr₀ ↦ summable_norm_kolbergExpCoeff a r P c_const hr₀0 hr₀)
    hcoeff_nz c₀ m₀ fun j ↦ ?_
  dsimp only
  rw [tsum_kolbergExpCoeff a r P c_const (treeSeq_mem j).2.1]; exact hz j

private lemma continuousAt_kolbergSeriesPolyComplex_zero (a : ℤ) (r : ℚ) (P : Polynomial ℂ) :
    ContinuousAt (kolbergSeriesPolyComplex a r P) 0 := by
  have hε : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  have han := analyticOnNhd_expSeries_complex hε
    (fun r₀ hr₀0 hr₀ ↦ summable_norm_kolbergExpCoeff a r P 0 hr₀0 hr₀)
  refine (han 0 (Metric.mem_ball_self hε)).continuousAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [tsum_kolbergExpCoeff a r P 0 hz, add_zero]

/-! ### 4. Case `r ≠ 0`: decomposition, rational identity, and transcendence -/

private lemma zpow_sub_add_nat_of_poles {a : ℤ} {r : ℚ}
    (hr : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < a → r ≠ -(j : ℚ)) (n j : ℕ) :
    (((n + 1 : ℕ) : ℂ) + (r : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - a) *
        (((n + 1 : ℕ) : ℂ) + (r : ℂ)) ^ j =
      (((n + 1 : ℕ) : ℂ) + (r : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - (a - (j : ℤ))) := by
  let z : ℂ := ((n + 1 : ℕ) : ℂ) + (r : ℂ)
  by_cases hz : z = 0
  · have hr_eq : r = -((n + 1 : ℕ) : ℚ) := (algebraMap ℚ ℂ).injective <| by
      have hz' : (((n + 1 : ℕ) : ℂ) + (r : ℂ)) = 0 := hz
      simpa using eq_neg_of_add_eq_zero_right hz'
    have ha_le : a ≤ ((n + 1 : ℕ) : ℤ) :=
      not_lt.mp fun hlt ↦ hr (n + 1) (by omega) hlt hr_eq
    let d : ℕ := (((n + 1 : ℕ) : ℤ) - a).toNat
    change z ^ (((n + 1 : ℕ) : ℤ) - a) * z ^ j = z ^ (((n + 1 : ℕ) : ℤ) - (a - (j : ℤ)))
    rw [show ((n + 1 : ℕ) : ℤ) - a = (d : ℤ) by omega,
      show ((n + 1 : ℕ) : ℤ) - (a - (j : ℤ)) = ((d + j : ℕ) : ℤ) by omega,
      zpow_natCast, zpow_natCast, pow_add]
  · change z ^ (((n + 1 : ℕ) : ℤ) - a) * z ^ j = z ^ (((n + 1 : ℕ) : ℤ) - (a - (j : ℤ)))
    rw [← zpow_natCast z j, ← zpow_add₀ hz]; congr 1; ring

/-- **Complex decomposition for $r \neq 0$**: writing
$P(z) = \sum_{j=q}^m p_j (z + r)^j$ via $Q(z) = P(z - r)$, with $b = a - m$ and $c = a - q$,
$\sum_{k=b}^c p_{a - k} T_k(x, r) = S + r^{-a} P(0)$. -/
theorem kolbergSeriesPolyComplex_decomp_of_ne_zero (a : ℤ) {r : ℚ} (hr0 : r ≠ 0)
    (hr : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < a → r ≠ -(j : ℚ)) (P : Polynomial ℂ)
    {x : ℂ} (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    let Q := P.comp (Polynomial.X - Polynomial.C (r : ℂ))
    let b := a - (Q.natDegree : ℤ)
    let c := a - (Q.natTrailingDegree : ℤ)
    ∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat * kolbergTComplex k x (r : ℂ) =
      kolbergSeriesPolyComplex a r P x + (r : ℂ) ^ (-a) * P.eval 0 := by
  intro Q b c
  have hPQ : P = ∑ j ∈ Finset.Icc Q.natTrailingDegree Q.natDegree,
      Polynomial.C (Q.coeff j) * (Polynomial.X + Polynomial.C (r : ℂ)) ^ j := by
    have hcomp : Q.comp (Polynomial.X + Polynomial.C (r : ℂ)) = P := by
      dsimp only [Q]; rw [Polynomial.comp_assoc, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp, add_sub_cancel_right, Polynomial.comp_X]
    conv_lhs => rw [← hcomp, polynomial_eq_sum_Icc Q]
    simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp]
  have hqm : Q.natTrailingDegree ≤ Q.natDegree := Polynomial.natTrailingDegree_le_natDegree Q
  have hrC : (r : ℂ) ≠ 0 := by simpa using hr0
  have h0 : ∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat * (r : ℂ) ^ (-k) =
      (r : ℂ) ^ (-a) * P.eval 0 := by
    rw [sum_Icc_sub_nat a hqm]
    conv_rhs => rw [hPQ, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [show (a - (a - (j : ℤ))).toNat = j by omega,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, zero_add]
    rw [← zpow_natCast (r : ℂ) j, mul_left_comm, ← zpow_add₀ hrC]; congr 2; ring
  have hsum_k : ∀ k ∈ Finset.Icc b c,
      Summable (fun n : ℕ ↦ Q.coeff (a - k).toNat *
        (((r : ℂ) + ((n + 1 : ℕ) : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - k) *
          x ^ (n + 1) / ((n + 1).factorial : ℂ))) := fun k _ ↦
    ((summable_kolbergTerm_complex k (r : ℂ) hx).comp_injective Nat.succ_injective).mul_left _
  have htail : ∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat *
      (∑' n : ℕ, ((r : ℂ) + ((n + 1 : ℕ) : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - k) *
        x ^ (n + 1) / ((n + 1).factorial : ℂ)) =
      kolbergSeriesPolyComplex a r P x := by
    simp_rw [← tsum_mul_left]; rw [← Summable.tsum_finsetSum hsum_k, kolbergSeriesPolyComplex_def]
    refine tsum_congr fun n ↦ ?_
    rw [sum_Icc_sub_nat a hqm]
    conv_rhs => rw [hPQ, Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [show (a - (a - (j : ℤ))).toNat = j by omega, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    rw [add_comm (r : ℂ) ((n + 1 : ℕ) : ℂ), ← zpow_sub_add_nat_of_poles hr n j]; ring
  have hsplit : ∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat * kolbergTComplex k x (r : ℂ) =
      (∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat * (r : ℂ) ^ (-k)) +
        ∑ k ∈ Finset.Icc b c, Q.coeff (a - k).toNat *
          (∑' n : ℕ, ((r : ℂ) + ((n + 1 : ℕ) : ℂ)) ^ (((n + 1 : ℕ) : ℤ) - k) *
            x ^ (n + 1) / ((n + 1).factorial : ℂ)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_add, kolbergTComplex_def,
      (summable_kolbergTerm_complex k (r : ℂ) hx).tsum_eq_zero_add]; simp
  rw [hsplit, h0, htail, add_comm]

/-- **Complex rational identity for $r \neq 0$**: for $r \in \mathbb{Q} \setminus \{0\}$ avoiding
$\{-1, \dots, -(a - 1)\}$ and $P \neq 0$ with algebraic coefficients, there exists a nonzero
rational function $g \in \overline{\mathbb{Q}}(t)$ with $r \notin E(g)$ such that
$S(t e^{-t}) + r^{-a} P(0) = e^{r t} g(t)$ on `treeDomain`. -/
theorem kolbergSeriesPolyComplex_comp_eq_exp_mul_evalAlgRatFunc_of_ne_zero (a : ℤ)
    {r : ℚ} (hr0 : r ≠ 0) (hr : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < a → r ≠ -(j : ℚ))
    {P : Polynomial ℂ} (hP : P ≠ 0) (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) :
    ∃ g : RatFunc (algebraicClosure ℚ ℂ),
      g ≠ 0 ∧ (∀ n ∈ RatFunc.exceptionalExponents g, (n : ℚ) ≠ r) ∧
        ∀ {t : ℂ}, ‖t‖ < 1 → ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹ →
          kolbergSeriesPolyComplex a r P (t * Complex.exp (-t)) + (r : ℂ) ^ (-a) * P.eval 0 =
            Complex.exp ((r : ℂ) * t) * Complex.evalAlgRatFunc g t := by
  let K := algebraicClosure ℚ ℂ
  let φ : K →+* ℂ := algebraMap K ℂ
  let Q_alg := (liftAlgPoly P hP_alg).comp (Polynomial.X - Polynomial.C (algebraMap ℚ K r))
  let Q := P.comp (Polynomial.X - Polynomial.C (r : ℂ))
  have hQ_map : Q_alg.map φ = Q := by
    dsimp only [Q_alg, Q]; rw [Polynomial.map_comp, liftAlgPoly_map, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]; rfl
  have hdeg : Q.natDegree = Q_alg.natDegree := by
    rw [← hQ_map, Polynomial.natDegree_map_eq_of_injective φ.injective]
  have htrail : Q.natTrailingDegree = Q_alg.natTrailingDegree := by
    rw [← hQ_map, natTrailingDegree_map_eq_of_injective φ.injective]
  let b : ℤ := a - (Q_alg.natDegree : ℤ)
  let c : ℤ := a - (Q_alg.natTrailingDegree : ℤ)
  let g : RatFunc K := ∑ k ∈ Finset.Icc b c,
    RatFunc.C (Q_alg.coeff (a - k).toNat) * ratFuncAlgMap (kolbergRatPiece k r)
  have hid : ∀ {t : ℂ}, ‖t‖ < 1 → ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹ →
      kolbergSeriesPolyComplex a r P (t * Complex.exp (-t)) + (r : ℂ) ^ (-a) * P.eval 0 =
        Complex.exp ((r : ℂ) * t) * Complex.evalAlgRatFunc g t := by
    intro t ht1 htx
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at ht1; exact lt_irrefl _ ht1
    have hdecomp := kolbergSeriesPolyComplex_decomp_of_ne_zero a hr0 hr P htx
    change ∑ k ∈ Finset.Icc (a - (Q.natDegree : ℤ)) (a - (Q.natTrailingDegree : ℤ)),
      Q.coeff (a - k).toNat * kolbergTComplex k (t * Complex.exp (-t)) (r : ℂ) = _ at hdecomp
    rw [hdeg, htrail] at hdecomp
    rw [← hdecomp, evalAlgRatFunc_sum_C_mul_ratFuncAlgMap _ _ _
        (fun k _ ↦ kolbergRatPiece_denom_eval₂_ne_zero (algebraMap ℚ ℂ) k r h1t),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ a := by rw [Finset.mem_Icc] at hk; dsimp only [c] at hk; omega
    have hk_poles : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < k → r ≠ -(j : ℚ) := fun j hj1 hjk ↦
      hr j hj1 (lt_of_lt_of_le hjk hk_le)
    rw [kolbergTComplex_comp_eq_exp_mul_evalRatFunc k hr0 hk_poles ht1 htx,
      ← eval_kolbergRatPiece_eq k hk_poles hr0 h1t, ← hQ_map, Polynomial.coeff_map]
    change φ (Q_alg.coeff (a - k).toNat) * _ = _; ring
  have hcontra := kolbergSeriesPolyComplex_not_eventually_poly a r hP ((r : ℂ) ^ (-a) * P.eval 0)
  refine ⟨g, ?_, ?_, hid⟩
  · intro hg0; refine hcontra 0 0 fun j ↦ ?_
    obtain ⟨hu1, hux, _⟩ := treeSeq_mem j
    dsimp only [treeSeqZ]; rw [hid hu1 hux, hg0, Complex.evalAlgRatFunc_zero, mul_zero, zero_mul]
  · intro n hn hnr
    obtain ⟨c_alg, hc_eq⟩ := RatFunc.mem_exceptionalExponents_iff.mp hn
    have hg_eq : g = RatFunc.C c_alg * (RatFunc.X : RatFunc K) ^ (-n) := by
      calc g = (RatFunc.X : RatFunc K) ^ (-n) * ((RatFunc.X : RatFunc K) ^ n * g) := by
            rw [← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, one_mul]
        _ = RatFunc.C c_alg * (RatFunc.X : RatFunc K) ^ (-n) := by rw [hc_eq, mul_comm]
    let c₀ : ℂ := φ c_alg
    have hid_z : ∀ j : ℕ,
        kolbergSeriesPolyComplex a r P (treeSeqZ j) + (r : ℂ) ^ (-a) * P.eval 0 =
          c₀ * treeSeqZ j ^ (-n) := fun j ↦ by
      obtain ⟨hu1, hux, hu0⟩ := treeSeq_mem j
      have hev_u : Complex.evalAlgRatFunc g (treeSeqU j) = c₀ * treeSeqU j ^ (-n) := by
        rw [Complex.evalAlgRatFunc_def, hg_eq]; exact ratFunc_eval_C_mul_zpow φ c_alg (-n) hu0
      have hrC : (r : ℂ) = (n : ℂ) := by exact_mod_cast hnr.symm
      dsimp only [treeSeqZ]; rw [hid hu1 hux, hev_u, hrC]
      have hexp : Complex.exp ((n : ℂ) * treeSeqU j) = (Complex.exp (-treeSeqU j)) ^ (-n) := by
        rw [← Complex.exp_int_mul]; congr 1; simp
      rw [hexp, ← mul_assoc, mul_comm (Complex.exp (-treeSeqU j) ^ (-n)) c₀, mul_assoc c₀,
        ← mul_zpow, mul_comm (Complex.exp (-treeSeqU j)) (treeSeqU j)]
    by_cases hn_pos : 0 < n
    · let m : ℕ := n.toNat
      have hc₀ : c₀ = 0 := by
        have hconst : Tendsto (fun j : ℕ ↦ treeSeqZ j ^ m *
            (kolbergSeriesPolyComplex a r P (treeSeqZ j) + (r : ℂ) ^ (-a) * P.eval 0))
            atTop (𝓝 c₀) := tendsto_const_nhds.congr fun j ↦ by
          rw [hid_z j, mul_left_comm, ← zpow_natCast (treeSeqZ j) m,
            ← zpow_add₀ (treeSeqZ_ne_zero j), show (m : ℤ) + -n = 0 by omega, zpow_zero, mul_one]
        have hzero : Tendsto (fun j : ℕ ↦ treeSeqZ j ^ m *
            (kolbergSeriesPolyComplex a r P (treeSeqZ j) + (r : ℂ) ^ (-a) * P.eval 0))
            atTop (𝓝 (0 ^ m * (kolbergSeriesPolyComplex a r P 0 + (r : ℂ) ^ (-a) * P.eval 0))) :=
          (treeSeqZ_tendsto.pow m).mul
            (((continuousAt_kolbergSeriesPolyComplex_zero a r P).tendsto.comp treeSeqZ_tendsto).add
              tendsto_const_nhds)
        rw [zero_pow (by omega : m ≠ 0), zero_mul] at hzero
        exact tendsto_nhds_unique hconst hzero
      refine hcontra 0 0 fun j ↦ ?_; rw [hid_z j, hc₀, zero_mul, zero_mul]
    · let m₀ : ℕ := (-n).toNat
      refine hcontra c₀ m₀ fun j ↦ ?_; rw [hid_z j, show -n = (m₀ : ℤ) by omega, zpow_natCast]

private lemma isAlgebraic_zpow {x : ℂ} (hx : IsAlgebraic ℚ x) (n : ℤ) : IsAlgebraic ℚ (x ^ n) := by
  cases n with
  | ofNat m => simpa using hx.pow m
  | negSucc m => simpa [zpow_negSucc] using (hx.pow (m + 1)).inv

private lemma transcendental_kolbergSeriesPolyComplex_of_ne_zero (a : ℤ) {r : ℚ} (hr0 : r ≠ 0)
    (hr : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < a → r ≠ -(j : ℚ)) {P : Polynomial ℂ} (hP : P ≠ 0)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) {x : ℂ} (hx_alg : IsAlgebraic ℚ x)
    (hx0 : x ≠ 0) (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    Transcendental ℚ (kolbergSeriesPolyComplex a r P x) := by
  obtain ⟨g, hg_ne, hg_exc, hg_id⟩ :=
    kolbergSeriesPolyComplex_comp_eq_exp_mul_evalAlgRatFunc_of_ne_zero a hr0 hr hP hP_alg
  let t : ℂ := kolbergOpus2Complex 1 x
  have htx_eq : t * Complex.exp (-t) = x := kolbergOpus2Complex_one_mul_exp_neg hx
  have ht_tr := Complex.transcendental_of_mul_exp_neg_isAlgebraic
    (htx_eq.symm ▸ hx_alg) (htx_eq.symm ▸ hx0)
  have hid := hg_id (norm_kolbergOpus2Complex_one_lt_one hx) (htx_eq.symm ▸ hx)
  rw [htx_eq] at hid
  let K := algebraicClosure ℚ ℂ
  let y_alg : K := ⟨x ^ r.num, (isAlgebraic_zpow hx_alg r.num).isIntegral⟩
  let pw : Polynomial K := Polynomial.X ^ r.den - Polynomial.C y_alg
  have hpw_deg : pw.natDegree = r.den := Polynomial.natDegree_X_pow_sub_C (a := y_alg)
  have hpw_ne : pw ≠ 0 := fun h0 ↦
    r.den_pos.ne' (by simpa [h0] using hpw_deg.symm)
  have hpw_d0 : pw.degree ≠ 0 := fun h0 ↦ r.den_pos.ne' <|
    hpw_deg ▸ Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
  obtain ⟨w, hw_root⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ pw hpw_d0
  have hw_alg : IsAlgebraic ℚ w :=
    Complex.isAlgebraic_rat_iff_algebraicClosure.mpr ⟨pw, hpw_ne, hw_root⟩
  have hw_pow_x : w ^ r.den = x ^ r.num := sub_eq_zero.mp (by simpa [pw, y_alg] using hw_root)
  have hw_pow_t : (w * Complex.exp ((r : ℂ) * t)) ^ r.den = t ^ r.num := by
    have hrat : (r.den : ℂ) * ((r : ℂ) * t) = (r.num : ℂ) * t := by
      have : (r.den : ℂ) * (r : ℂ) = (r.num : ℂ) := by exact_mod_cast r.den_mul_eq_num
      rw [← mul_assoc, this]
    rw [mul_pow, hw_pow_x, ← Complex.exp_nat_mul, hrat, Complex.exp_int_mul, ← mul_zpow,
      ← htx_eq, mul_assoc t, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have htr_prod := Complex.transcendental_mul_evalAlgRatFunc_of_pow_eq hg_ne hg_exc ht_tr hw_pow_t
  intro hS_alg; apply htr_prod
  have hc0_alg : IsAlgebraic ℚ ((r : ℂ) ^ (-a) * P.eval 0) :=
    (isAlgebraic_zpow (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) r) (-a)).mul
      (Polynomial.coeff_zero_eq_eval_zero P ▸ hP_alg 0)
  rw [mul_assoc, ← hid]; exact hw_alg.mul (hS_alg.add hc0_alg)

/-! ### 5. Case `r = 0`: decomposition, rational identity, and transcendence -/

/-- **Complex decomposition for $r = 0$**: writing
$P(z) = \sum_{j=q}^m p_j z^j$, with $b = a - m$ and $c = a - q$,
$\sum_{k=b}^c p_{a - k} f_k^\vee(x) = S$. -/
theorem kolbergSeriesPolyComplex_decomp_zero (a : ℤ) (P : Polynomial ℂ)
    {x : ℂ} (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    let b := a - (P.natDegree : ℤ)
    let c := a - (P.natTrailingDegree : ℤ)
    ∑ k ∈ Finset.Icc b c, P.coeff (a - k).toNat * kolbergOpus2Complex k x =
      kolbergSeriesPolyComplex a 0 P x := by
  intro b c
  have hP : P = ∑ j ∈ Finset.Icc P.natTrailingDegree P.natDegree,
      Polynomial.C (P.coeff j) * Polynomial.X ^ j := polynomial_eq_sum_Icc P
  have hqm : P.natTrailingDegree ≤ P.natDegree := Polynomial.natTrailingDegree_le_natDegree P
  have hsum_k : ∀ k ∈ Finset.Icc b c,
      Summable (fun n : ℕ ↦ P.coeff (a - k).toNat *
        (((n + 1 : ℂ) ^ (((n + 1 : ℕ) : ℤ) - k)) * x ^ (n + 1) /
          ((n + 1).factorial : ℂ))) := fun k _ ↦
    (summable_kolbergOpus2Term_complex k hx).mul_left _
  simp_rw [kolbergOpus2Complex_def, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hsum_k, kolbergSeriesPolyComplex_def]
  refine tsum_congr fun n ↦ ?_
  rw [sum_Icc_sub_nat a hqm]
  conv_rhs => rw [hP, Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  simp only [show (a - (a - (j : ℤ))).toNat = j by omega, Rat.cast_zero, add_zero,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← zpow_natCast ((n + 1 : ℕ) : ℂ) j, show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
    show (((n + 1 : ℕ) : ℂ) ^ (((n + 1 : ℕ) : ℤ) - (a - (j : ℤ)))) =
      ((n + 1 : ℕ) : ℂ) ^ (((n + 1 : ℕ) : ℤ) - a) * ((n + 1 : ℕ) : ℂ) ^ (j : ℤ) by
      rw [← zpow_add₀ hn1]; congr 1; ring]; ring

/-- **Complex rational identity for $r = 0$**: for $P \neq 0$ with algebraic coefficients, there
exists a non-constant rational function $g \in \overline{\mathbb{Q}}(t)$ ($0 \notin E(g)$) such
that $S(t e^{-t}) = g(t)$ on `treeDomain`. -/
theorem kolbergSeriesPolyComplex_comp_eq_evalAlgRatFunc_zero (a : ℤ)
    {P : Polynomial ℂ} (hP : P ≠ 0) (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) :
    ∃ g : RatFunc (algebraicClosure ℚ ℂ),
      0 ∉ RatFunc.exceptionalExponents g ∧
        ∀ {t : ℂ}, ‖t‖ < 1 → ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹ →
          kolbergSeriesPolyComplex a 0 P (t * Complex.exp (-t)) =
            Complex.evalAlgRatFunc g t := by
  let K := algebraicClosure ℚ ℂ
  let φ : K →+* ℂ := algebraMap K ℂ
  let P_alg := liftAlgPoly P hP_alg
  have hP_map : P_alg.map φ = P := liftAlgPoly_map P hP_alg
  have hdeg : P.natDegree = P_alg.natDegree := by
    rw [← hP_map, Polynomial.natDegree_map_eq_of_injective φ.injective]
  have htrail : P.natTrailingDegree = P_alg.natTrailingDegree := by
    rw [← hP_map, natTrailingDegree_map_eq_of_injective φ.injective]
  let b : ℤ := a - (P_alg.natDegree : ℤ)
  let c : ℤ := a - (P_alg.natTrailingDegree : ℤ)
  let g : RatFunc K := ∑ k ∈ Finset.Icc b c,
    RatFunc.C (P_alg.coeff (a - k).toNat) * ratFuncAlgMap (kolbergOpus2RatFunc k)
  have hid : ∀ {t : ℂ}, ‖t‖ < 1 → ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹ →
      kolbergSeriesPolyComplex a 0 P (t * Complex.exp (-t)) = Complex.evalAlgRatFunc g t := by
    intro t ht1 htx
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rw [← h, norm_one] at ht1; exact lt_irrefl _ ht1
    have hdecomp := kolbergSeriesPolyComplex_decomp_zero a P htx
    dsimp only at hdecomp; rw [hdeg, htrail] at hdecomp
    rw [← hdecomp, evalAlgRatFunc_sum_C_mul_ratFuncAlgMap _ _ _
      (fun k _ ↦ kolbergOpus2RatFunc_denom_eval₂_ne_zero (algebraMap ℚ ℂ) k h1t)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [kolbergOpus2Complex_comp_eq_evalRatFunc k ht1 htx, ← hP_map, Polynomial.coeff_map]
  refine ⟨g, fun h0 ↦ ?_, hid⟩
  obtain ⟨c_alg, hc_eq⟩ := RatFunc.zero_mem_exceptionalExponents_iff.mp h0
  refine kolbergSeriesPolyComplex_not_eventually_poly a 0 hP 0 (φ c_alg) 0 fun j ↦ ?_
  obtain ⟨h1, h2, _⟩ := treeSeq_mem j
  dsimp only [treeSeqZ]
  rw [add_zero, hid h1 h2, hc_eq, Complex.evalAlgRatFunc_C, pow_zero, mul_one]; rfl

private lemma transcendental_kolbergSeriesPolyComplex_zero (a : ℤ)
    {P : Polynomial ℂ} (hP : P ≠ 0) (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i))
    {x : ℂ} (hx_alg : IsAlgebraic ℚ x) (hx0 : x ≠ 0) (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    Transcendental ℚ (kolbergSeriesPolyComplex a 0 P x) := by
  obtain ⟨g, hg0, hg_id⟩ := kolbergSeriesPolyComplex_comp_eq_evalAlgRatFunc_zero a hP hP_alg
  let t : ℂ := kolbergOpus2Complex 1 x
  have htx_eq : t * Complex.exp (-t) = x := kolbergOpus2Complex_one_mul_exp_neg hx
  have ht_tr := Complex.transcendental_of_mul_exp_neg_isAlgebraic
    (htx_eq.symm ▸ hx_alg) (htx_eq.symm ▸ hx0)
  have hid := hg_id (norm_kolbergOpus2Complex_one_lt_one hx) (htx_eq.symm ▸ hx)
  rw [htx_eq] at hid; rw [hid]; exact Complex.transcendental_evalAlgRatFunc hg0 ht_tr

/-! ### 6. Complex main theorem -/

/-- **Kolberg's Theorem (`Théorème`) over $\mathbb{C}$** (generalized to all $a \in \mathbb{Z}$):
for any integer $a \in \mathbb{Z}$, a rational $r \notin \{-1, -2, \dots, -a + 1\}$, a nonzero
polynomial $P$ with algebraic coefficients, and an algebraic $x \in \mathbb{C}$ with
$0 < \|x\| < e^{-1}$, `kolbergSeriesPolyComplex a r P x` is transcendental over $\mathbb{Q}$. -/
theorem transcendental_kolbergSeriesPolyComplex (a : ℤ) {r : ℚ}
    (hr : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < a → r ≠ -(j : ℚ)) {P : Polynomial ℂ} (hP : P ≠ 0)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) {x : ℂ} (hx_alg : IsAlgebraic ℚ x)
    (hx0 : x ≠ 0) (hx : ‖x‖ < (Real.exp 1)⁻¹) :
    Transcendental ℚ (kolbergSeriesPolyComplex a r P x) := by
  by_cases hr0 : r = 0
  · subst hr0; exact transcendental_kolbergSeriesPolyComplex_zero a hP hP_alg hx_alg hx0 hx
  · exact transcendental_kolbergSeriesPolyComplex_of_ne_zero a hr0 hr hP hP_alg hx_alg hx0 hx

/-- **Positive non-degenerate joint-hypothesis witness for Kolberg's complex theorem** at
$a = 2, r = 1 / 2, P(z) = z + 1, x = i / 4$. -/
theorem exists_transcendental_kolbergSeriesPolyComplex :
    let P : Polynomial ℂ := Polynomial.X + 1
    let x : ℂ := Complex.I / 4
    (0 : ℤ) < 2 ∧
      (∀ j : ℕ, 1 ≤ j → (j : ℤ) < 2 → (1 / 2 : ℚ) ≠ -(j : ℚ)) ∧
      P ≠ 0 ∧
      (∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) ∧
      IsAlgebraic ℚ x ∧
      x ≠ 0 ∧
      ‖x‖ < (Real.exp 1)⁻¹ ∧
      Transcendental ℚ (kolbergSeriesPolyComplex 2 (1 / 2) P x) := by
  intro P x
  have ha : (0 : ℤ) < 2 := by norm_num
  have hr : ∀ j : ℕ, 1 ≤ j → (j : ℤ) < 2 → (1 / 2 : ℚ) ≠ -(j : ℚ) := fun j hj1 hj2 ↦ by
    have : j = 1 := by omega
    subst this
    norm_num
  have hP : P ≠ 0 := Polynomial.X_add_C_ne_zero 1
  have hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i) := fun i ↦ by
    dsimp only [P]
    rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
    exact IsAlgebraic.add (by split_ifs <;> [exact isAlgebraic_one; exact isAlgebraic_zero])
      (by split_ifs <;> [exact isAlgebraic_one; exact isAlgebraic_zero])
  have hI_alg : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, by simp [Complex.I_sq]⟩
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  have hx_alg : IsAlgebraic ℚ x := by
    dsimp only [x]
    rw [div_eq_mul_inv]
    exact hI_alg.mul (isAlgebraic_natCast 4).inv
  have hx0 : x ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
  have hx_norm : ‖x‖ < (Real.exp 1)⁻¹ := by
    have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hx_lt : (1 / 4 : ℝ) < (Real.exp 1)⁻¹ := by
      simpa [one_div] using (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 4) (Real.exp_pos 1)).mpr he4
    simpa [x, Complex.norm_I] using hx_lt
  exact ⟨ha, hr, hP, hP_alg, hx_alg, hx0, hx_norm,
    transcendental_kolbergSeriesPolyComplex 2 hr hP hP_alg hx_alg hx0 hx_norm⟩

end Papers.arxiv_2103_13307
