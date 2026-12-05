module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bogoya, S. M. Grudsky, S.
   Serra-Capizzano, C. Tablino-Possio, "Fine spectral estimates with applications to the
   optimally fast solution of large FDE linear systems", arXiv:2112.02681,
   https://arxiv.org/abs/2112.02681. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ToeplitzSymbol

/-!
# Generating Symbol, Toeplitz Matrix, Scaling Function, and Remainder (`arXiv:2112.02681`)

This module formalizes the analytic building blocks from Section 1 and Section 2 of
M. Bogoya, S. M. Grudsky, S. Serra-Capizzano, and C. Tablino-Possio,
*Fine spectral estimates with applications to the optimally fast solution of large FDE linear
systems* (`FirstEigenvaluePP.tex`, lines 216 and 226–247):

1. **Generating symbol `SpectralFDE.fnSymbol`**:
   $f_n(\theta) = \sum_{j=0}^{n-1} n^{-j/n} |\theta|^{2 - j/n}$, including nonnegativity, parity,
   strict positivity off zero, continuity, interval integrability, the factored product form,
   and the geometric-sum closed form for $n |\theta| \neq 1$.
2. **Toeplitz matrix `SpectralFDE.anMatrix`**:
   $A_n = T_n(f_n) = \mathrm{realToeplitzSymbol}\, n\, f_n$, establishing symmetry,
   Hermitianness, positive definiteness for $n \ge 1$, and strict positivity of
   $\lambda_{\min}(A_n)$.
3. **Continuous scaling function `SpectralFDE.gAux`**:
   $g(\sigma) = (\sigma^2 - \sigma) / \log \sigma$ extended continuously to $\sigma = 1$ by $1$
   and to $\sigma \le 0$ by $0$, proved equal to $\int_0^1 \sigma^{1+t}\,dt$ on $(0, \infty)$
   (`SpectralFDE.gAux_eq_integral_rpow`), yielding strict monotonicity on $[0, \infty)$, upper
   and lower bounds, continuity, and rescaled integration.
4. **Remainder symbol `SpectralFDE.remSymbol`**:
   $r_n(\theta) = n f_n(\theta) - g(n|\theta|)$, identified with the right-endpoint minus
   integral discrepancy of the Riemann sum for $t \mapsto (n|\theta|)^{1+t}$ on $[0, 1]$,
   yielding sign characterizations on $n|\theta| \le 1$ and $n|\theta| \ge 1$ together with the
   global bounds $-(4n)^{-1} \le r_n(\theta) \le n \theta^2$ and
   $|r_n(\theta)| \le n \theta^2 + |\theta|$.

## Main declarations

- `SpectralFDE.fnSymbol`, `SpectralFDE.fnSymbol_def`, `SpectralFDE.fnSymbol_apply`,
  `SpectralFDE.fnSymbol_zero_order`, `SpectralFDE.fnSymbol_zero`, `SpectralFDE.fnSymbol_neg`,
  `SpectralFDE.fnSymbol_nonneg`, `SpectralFDE.fnSymbol_pos_of_ne_zero`,
  `SpectralFDE.fnSymbol_one_eq`, `SpectralFDE.continuous_fnSymbol`,
  `SpectralFDE.intervalIntegrable_fnSymbol`, `SpectralFDE.fnSymbol_eq_mul_sum`,
  `SpectralFDE.fnSymbol_eq_div`.
- `SpectralFDE.anMatrix`, `SpectralFDE.anMatrix_def`, `SpectralFDE.anMatrix_apply`,
  `SpectralFDE.isSymm_anMatrix`, `SpectralFDE.isHermitian_anMatrix`,
  `SpectralFDE.posDef_anMatrix`, `SpectralFDE.minEigenvalue_anMatrix_pos`.
- `SpectralFDE.gAux`, `SpectralFDE.gAux_def`, `SpectralFDE.gAux_zero`, `SpectralFDE.gAux_one`,
  `SpectralFDE.gAux_of_nonpos`, `SpectralFDE.gAux_apply_pos`,
  `SpectralFDE.gAux_eq_integral_rpow`, `SpectralFDE.gAux_nonneg`, `SpectralFDE.gAux_pos`,
  `SpectralFDE.strictMonoOn_gAux`, `SpectralFDE.monotoneOn_gAux`,
  `SpectralFDE.gAux_le_self_of_nonneg_le_one`, `SpectralFDE.self_le_gAux_of_one_le`,
  `SpectralFDE.gAux_le_sq_of_one_le`, `SpectralFDE.gAux_le_add_sq`,
  `SpectralFDE.gAux_le_sq_div_log`, `SpectralFDE.tendsto_gAux_atTop`,
  `SpectralFDE.continuous_gAux`, `SpectralFDE.continuousOn_gAux`,
  `SpectralFDE.intervalIntegrable_gAux`, `SpectralFDE.gAux_integral_comp_mul`.
- `SpectralFDE.remSymbol`, `SpectralFDE.remSymbol_def`, `SpectralFDE.remSymbol_apply`,
  `SpectralFDE.remSymbol_zero`, `SpectralFDE.remSymbol_neg`,
  `SpectralFDE.continuous_remSymbol`, `SpectralFDE.intervalIntegrable_remSymbol`,
  `SpectralFDE.nat_mul_fnSymbol_eq_riemannSum`, `SpectralFDE.remSymbol_nonneg_of_one_le_mul_abs`,
  `SpectralFDE.remSymbol_le_of_one_le_mul_abs`, `SpectralFDE.remSymbol_nonpos_of_mul_abs_le_one`,
  `SpectralFDE.neg_sub_div_le_remSymbol_of_mul_abs_le_one`,
  `SpectralFDE.neg_one_div_four_mul_le_remSymbol`, `SpectralFDE.remSymbol_le_mul_sq`,
  `SpectralFDE.abs_remSymbol_le`, `SpectralFDE.nat_mul_fnSymbol_eq_gAux_add_remSymbol`,
  `SpectralFDE.abs_fnSymbol_sub_gAux_div_le`.

## Source correspondence

`FirstEigenvaluePP.tex`, Section 1–2 (`\label{sc:setting-sol}`):
- Line 216 and lines 226–230: `SpectralFDE.fnSymbol`, `SpectralFDE.fnSymbol_eq_mul_sum`,
  `SpectralFDE.fnSymbol_eq_div`.
- Line 231: `SpectralFDE.anMatrix`.
- Lines 240, 242–245 (`\label{eq:f}`): `SpectralFDE.gAux`,
  `SpectralFDE.abs_fnSymbol_sub_gAux_div_le`, and analytic properties of `gAux`.
- Line 246: `SpectralFDE.remSymbol`, `SpectralFDE.nat_mul_fnSymbol_eq_gAux_add_remSymbol`, and
  quantitative bounds matching $r_n(\theta) = O(n\theta^2 + |\theta|)$.

-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix

namespace Papers.arxiv_2112_02681

/-! ### Generating Symbol `fnSymbol` -/

section GeneratingSymbol

/-- The `n`-th generating symbol `f_n(θ) = ∑ j < n, n ^ (-j / n) * |θ| ^ (2 - j / n)`. -/
noncomputable def fnSymbol (n : ℕ) (θ : ℝ) : ℝ :=
  ∑ j : Fin n, ((n : ℝ) ^ (-((j : ℝ) / (n : ℝ)))) * |θ| ^ (2 - (j : ℝ) / (n : ℝ))

/-- Definitional expansion of `SpectralFDE.fnSymbol`. -/
theorem fnSymbol_def (n : ℕ) (θ : ℝ) :
    fnSymbol n θ =
      ∑ j : Fin n, ((n : ℝ) ^ (-((j : ℝ) / (n : ℝ)))) * |θ| ^ (2 - (j : ℝ) / (n : ℝ)) :=
  rfl

/-- Evaluation formula for `SpectralFDE.fnSymbol`. -/
@[simp, grind =]
theorem fnSymbol_apply (n : ℕ) (θ : ℝ) :
    fnSymbol n θ =
      ∑ j : Fin n, ((n : ℝ) ^ (-((j : ℝ) / (n : ℝ)))) * |θ| ^ (2 - (j : ℝ) / (n : ℝ)) :=
  rfl

/-- At order `0`, the generating symbol vanishes identically. -/
theorem fnSymbol_zero_order (θ : ℝ) : fnSymbol 0 θ = 0 := by
  simp

private lemma two_sub_div_pos {n : ℕ} (j : Fin n) : 0 < 2 - (j : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr j.pos
  have hj_lt : (j : ℝ) < n := Nat.cast_lt.mpr j.isLt
  have hdiv_lt : (j : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hj_lt
  linarith

/-- The generating symbol vanishes at `θ = 0`. -/
theorem fnSymbol_zero (n : ℕ) : fnSymbol n 0 = 0 := by
  rw [fnSymbol_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [abs_zero, Real.zero_rpow (two_sub_div_pos j).ne', mul_zero]

/-- The generating symbol is an even function of `θ`. -/
theorem fnSymbol_neg (n : ℕ) (θ : ℝ) : fnSymbol n (-θ) = fnSymbol n θ := by
  simp only [fnSymbol_def, abs_neg]

/-- The generating symbol takes nonnegative values everywhere. -/
theorem fnSymbol_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ fnSymbol n θ := by
  rw [fnSymbol_def]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ ?_
  · exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  · exact Real.rpow_nonneg (abs_nonneg θ) _

/-- For positive matrix order `n` and `θ ≠ 0`, `fnSymbol n θ` is strictly positive. -/
theorem fnSymbol_pos_of_ne_zero {n : ℕ} [NeZero n] {θ : ℝ} (hθ : θ ≠ 0) :
    0 < fnSymbol n θ := by
  rw [fnSymbol_def]
  have hn_pos : 0 < n := NeZero.pos n
  let j0 : Fin n := ⟨0, hn_pos⟩
  have hterm_pos :
      0 < ((n : ℝ) ^ (-((j0 : ℝ) / (n : ℝ)))) * |θ| ^ (2 - (j0 : ℝ) / (n : ℝ)) := by
    have h0 : (j0 : ℝ) = 0 := by simp [j0]
    rw [h0, zero_div, neg_zero, sub_zero, Real.rpow_zero, one_mul, Real.rpow_two, sq_abs]
    exact sq_pos_of_ne_zero hθ
  refine lt_of_lt_of_le hterm_pos ?_
  exact Finset.single_le_sum
    (f := fun j : Fin n ↦ ((n : ℝ) ^ (-((j : ℝ) / (n : ℝ)))) * |θ| ^ (2 - (j : ℝ) / (n : ℝ)))
    (fun j _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (Real.rpow_nonneg (abs_nonneg θ) _))
    (Finset.mem_univ j0)

/-- For `n = 1`, `fnSymbol 1 θ` reduces to `θ ^ 2`. -/
theorem fnSymbol_one_eq (θ : ℝ) : fnSymbol 1 θ = θ ^ 2 := by
  rw [fnSymbol_def, Fin.sum_univ_one]
  simp [sq_abs]

/-- For every order `n`, `fnSymbol n` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_fnSymbol (n : ℕ) : Continuous (fnSymbol n) := by
  rw [show fnSymbol n = fun θ ↦
      ∑ j : Fin n, ((n : ℝ) ^ (-((j : ℝ) / (n : ℝ)))) * |θ| ^ (2 - (j : ℝ) / (n : ℝ)) from
    funext (fnSymbol_def n)]
  refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul ?_
  exact continuous_abs.rpow_const fun _ ↦ Or.inr (two_sub_div_pos j).le

/-- For every order `n` and endpoints `a b : ℝ`, `fnSymbol n` is interval integrable on `a..b`. -/
theorem intervalIntegrable_fnSymbol (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (fnSymbol n) volume a b :=
  (continuous_fnSymbol n).intervalIntegrable a b

/-- Factored form of `fnSymbol n θ` for `θ ≠ 0`. -/
theorem fnSymbol_eq_mul_sum {n : ℕ} {θ : ℝ} (hθ : θ ≠ 0) :
    fnSymbol n θ =
      θ ^ 2 *
        ∑ j : Fin n, ((1 / (n : ℝ)) ^ ((j : ℝ) / (n : ℝ))) * |θ| ^ (-((j : ℝ) / (n : ℝ))) := by
  rw [fnSymbol_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hθ_abs_pos : 0 < |θ| := abs_pos.mpr hθ
  have hbase : (1 / (n : ℝ)) ^ ((j : ℝ) / (n : ℝ)) = (n : ℝ) ^ (-((j : ℝ) / (n : ℝ))) := by
    rw [one_div, Real.inv_rpow hn_nonneg, Real.rpow_neg hn_nonneg]
  have hexp : |θ| ^ (2 - (j : ℝ) / (n : ℝ)) = θ ^ 2 * |θ| ^ (-((j : ℝ) / (n : ℝ))) := by
    rw [sub_eq_add_neg, Real.rpow_add hθ_abs_pos, Real.rpow_two, sq_abs]
  rw [hbase, hexp]
  ring

/-- Closed-form geometric sum formula for `fnSymbol n θ` when `n ≥ 1`, `θ ≠ 0`,
and `n * |θ| ≠ 1`. -/
theorem fnSymbol_eq_div {n : ℕ} [NeZero n] {θ : ℝ} (hθ : θ ≠ 0) (hnθ : (n : ℝ) * |θ| ≠ 1) :
    fnSymbol n θ =
      θ ^ 2 * (1 - ((n : ℝ) * |θ|)⁻¹) /
        (1 - (((n : ℝ) * |θ|)⁻¹) ^ ((1 : ℝ) / (n : ℝ))) := by
  rw [fnSymbol_eq_mul_sum hθ]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
  have hnθ_pos : 0 < (n : ℝ) * |θ| := mul_pos hn_pos hθ_pos
  have hinv_pos : 0 < ((n : ℝ) * |θ|)⁻¹ := inv_pos.mpr hnθ_pos
  let r : ℝ := (((n : ℝ) * |θ|)⁻¹) ^ ((1 : ℝ) / (n : ℝ))
  have hsum :
      ∑ j : Fin n, ((1 / (n : ℝ)) ^ ((j : ℝ) / (n : ℝ))) * |θ| ^ (-((j : ℝ) / (n : ℝ))) =
        ∑ j ∈ Finset.range n, r ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hn_nonneg : (0 : ℝ) ≤ n := hn_pos.le
    have hj_div : ((j : ℝ) / (n : ℝ)) = ((1 : ℝ) / (n : ℝ)) * (j : ℕ) := by ring
    rw [one_div, Real.rpow_neg hθ_pos.le, ← Real.inv_rpow hθ_pos.le,
      ← Real.mul_rpow (inv_nonneg.mpr hn_nonneg) (inv_nonneg.mpr hθ_pos.le),
      ← mul_inv_rev, mul_comm |θ| (n : ℝ), hj_div, Real.rpow_mul hinv_pos.le, Real.rpow_natCast]
  have hr_pow : r ^ n = ((n : ℝ) * |θ|)⁻¹ := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hinv_pos.le,
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hr_ne_one : r ≠ 1 := by
    intro hr1
    have hpow1 : r ^ n = 1 := by rw [hr1, one_pow]
    rw [hr_pow] at hpow1
    exact hnθ (inv_eq_one.mp hpow1)
  have hgeom : ∑ j ∈ Finset.range n, r ^ j = (1 - ((n : ℝ) * |θ|)⁻¹) / (1 - r) := by
    have hmul := geom_sum_mul r n
    have hmul' : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) = 1 - r ^ n := by linarith
    rw [hr_pow] at hmul'
    exact eq_div_of_mul_eq (sub_ne_zero.mpr hr_ne_one.symm) hmul'
  rw [hsum, hgeom, mul_div_assoc]

end GeneratingSymbol

/-! ### Toeplitz Matrix `anMatrix` -/

section ToeplitzMatrix

/-- The `n × n` real symmetric Toeplitz matrix `A_n = T_n(fnSymbol n)` generated by `fnSymbol n`. -/
noncomputable def anMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.realToeplitzSymbol n (fnSymbol n)

/-- Definitional expansion of `SpectralFDE.anMatrix`. -/
theorem anMatrix_def (n : ℕ) : anMatrix n = Matrix.realToeplitzSymbol n (fnSymbol n) :=
  rfl

/-- Entry formula for `SpectralFDE.anMatrix`. -/
@[simp, grind =]
theorem anMatrix_apply (n : ℕ) (i j : Fin n) :
    anMatrix n i j =
      (2 * Real.pi)⁻¹ *
        ∫ θ in -Real.pi..Real.pi, fnSymbol n θ * Real.cos (((i : ℝ) - (j : ℝ)) * θ) := by
  rw [anMatrix_def, Matrix.realToeplitzSymbol_apply]

/-- Every Toeplitz matrix `anMatrix n` is real symmetric. -/
theorem isSymm_anMatrix (n : ℕ) : (anMatrix n).IsSymm := by
  rw [anMatrix_def]
  exact Matrix.isSymm_realToeplitzSymbol n (fnSymbol n)

/-- Every Toeplitz matrix `anMatrix n` is Hermitian. -/
theorem isHermitian_anMatrix (n : ℕ) : (anMatrix n).IsHermitian := by
  rw [anMatrix_def]
  exact Matrix.isHermitian_realToeplitzSymbol n (fnSymbol n)

/-- For every `n ≥ 1`, `anMatrix n` is positive definite. -/
theorem posDef_anMatrix (n : ℕ) [NeZero n] : (anMatrix n).PosDef := by
  rw [anMatrix_def]
  refine Matrix.posDef_realToeplitzSymbol_of_nonneg_of_continuous_pos
    (continuous_fnSymbol n).continuousOn (fun θ _ ↦ fnSymbol_nonneg n θ) ?_
  refine ⟨1, ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩, ?_⟩
  exact fnSymbol_pos_of_ne_zero one_ne_zero

/-- For every `n ≥ 1`, the minimum eigenvalue of `anMatrix n` is strictly positive. -/
theorem minEigenvalue_anMatrix_pos (n : ℕ) [NeZero n] :
    0 < (isHermitian_anMatrix n).minEigenvalue :=
  (isHermitian_anMatrix n).posDef_iff_minEigenvalue_pos.mp (posDef_anMatrix n)

end ToeplitzMatrix

/-! ### Continuous Scaling Function `gAux` -/

section ScalingFunction

/-- Continuous extension of `σ ↦ (σ ^ 2 - σ) / log σ` on `ℝ`, equal to `0` for `σ ≤ 0` and
`1` at `σ = 1`. -/
noncomputable def gAux (σ : ℝ) : ℝ :=
  if σ ≤ 0 then 0 else if σ = 1 then 1 else (σ ^ 2 - σ) / Real.log σ

/-- Definitional expansion of `SpectralFDE.gAux`. -/
theorem gAux_def (σ : ℝ) :
    gAux σ = if σ ≤ 0 then 0 else if σ = 1 then 1 else (σ ^ 2 - σ) / Real.log σ :=
  rfl

/-- Value of `gAux` at `0`. -/
@[simp]
theorem gAux_zero : gAux 0 = 0 := by
  simp [gAux_def]

/-- Value of `gAux` at `1`. -/
@[simp]
theorem gAux_one : gAux 1 = 1 := by
  simp [gAux_def]

/-- For nonpositive `σ`, `gAux σ = 0`. -/
theorem gAux_of_nonpos {σ : ℝ} (hσ : σ ≤ 0) : gAux σ = 0 := by
  simp [gAux_def, hσ]

/-- Explicit quotient formula for `gAux σ` when `0 < σ` and `σ ≠ 1`. -/
theorem gAux_apply_pos {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) :
    gAux σ = (σ ^ 2 - σ) / Real.log σ := by
  rw [gAux_def, ite_eq_right_iff.mpr (fun h ↦ (hσ.not_ge h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hσ1 h).elim)]

/-- Integral representation `gAux σ = ∫ t in 0..1, σ ^ (1 + t)` for `σ > 0`. -/
theorem gAux_eq_integral_rpow {σ : ℝ} (hσ : 0 < σ) :
    gAux σ = ∫ t in (0 : ℝ)..1, σ ^ (1 + t) := by
  rcases eq_or_ne σ 1 with rfl | hσ1
  · simp
  · rw [gAux_apply_pos hσ hσ1]
    have hlog_ne : Real.log σ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hσ hσ1
    let F : ℝ → ℝ := fun t ↦ (σ / Real.log σ) * Real.exp (Real.log σ * t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (σ ^ (1 + t)) t := by
      intro t _
      have hlin : HasDerivAt (fun s : ℝ ↦ Real.log σ * s) (Real.log σ) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.log σ)
      have hexp := hlin.exp
      have hF : HasDerivAt F ((σ / Real.log σ) * (Real.exp (Real.log σ * t) * Real.log σ)) t :=
        hexp.const_mul (σ / Real.log σ)
      refine hF.congr_deriv ?_
      have hpow : σ ^ (1 + t) = σ * Real.exp (Real.log σ * t) := by
        rw [Real.rpow_add hσ, Real.rpow_one, Real.rpow_def_of_pos hσ]
      rw [hpow]
      field_simp [hlog_ne]
    have hcont : Continuous (fun t : ℝ ↦ σ ^ (1 + t)) :=
      continuous_const.rpow (continuous_const.add continuous_id) fun _ ↦ Or.inl hσ.ne'
    have hint : IntervalIntegrable (fun t : ℝ ↦ σ ^ (1 + t)) volume 0 1 :=
      hcont.intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]
    rw [mul_one, mul_zero, Real.exp_zero, Real.exp_log hσ, mul_one]
    ring

/-- `gAux` is nonnegative on all of `ℝ`. -/
theorem gAux_nonneg (σ : ℝ) : 0 ≤ gAux σ := by
  rcases le_or_gt σ 0 with hσ | hσ
  · rw [gAux_of_nonpos hσ]
  · rw [gAux_eq_integral_rpow hσ]
    exact intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ Real.rpow_nonneg hσ.le _

/-- `gAux` is strictly positive on `(0, ∞)`. -/
theorem gAux_pos {σ : ℝ} (hσ : 0 < σ) : 0 < gAux σ := by
  rw [gAux_eq_integral_rpow hσ]
  have hcont : Continuous (fun t : ℝ ↦ σ ^ (1 + t)) :=
    continuous_const.rpow (continuous_const.add continuous_id) fun _ ↦ Or.inl hσ.ne'
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hcont.intervalIntegrable 0 1)
    (fun t _ ↦ Real.rpow_pos_of_pos hσ _) zero_lt_one

/-- `gAux` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_gAux : StrictMonoOn gAux (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ha) with rfl | ha_pos
  · rw [gAux_zero]
    exact gAux_pos hab
  · have hb_pos : 0 < b := ha_pos.trans hab
    rw [gAux_eq_integral_rpow ha_pos, gAux_eq_integral_rpow hb_pos]
    have hcont_a : Continuous (fun t : ℝ ↦ a ^ (1 + t)) :=
      continuous_const.rpow (continuous_const.add continuous_id) fun _ ↦ Or.inl ha_pos.ne'
    have hcont_b : Continuous (fun t : ℝ ↦ b ^ (1 + t)) :=
      continuous_const.rpow (continuous_const.add continuous_id) fun _ ↦ Or.inl hb_pos.ne'
    have hint_a : IntervalIntegrable (fun t : ℝ ↦ a ^ (1 + t)) volume 0 1 :=
      hcont_a.intervalIntegrable 0 1
    have hint_b : IntervalIntegrable (fun t : ℝ ↦ b ^ (1 + t)) volume 0 1 :=
      hcont_b.intervalIntegrable 0 1
    have hdiff_pos : 0 < ∫ t in (0 : ℝ)..1, (b ^ (1 + t) - a ^ (1 + t)) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on (hint_b.sub hint_a)
        (fun t ht ↦ ?_) zero_lt_one
      have hexp_pos : 0 < 1 + t := by linarith [ht.1]
      exact sub_pos.mpr (Real.rpow_lt_rpow ha_pos.le hab hexp_pos)
    rw [intervalIntegral.integral_sub hint_b hint_a] at hdiff_pos
    linarith

/-- `gAux` is monotone increasing on `[0, ∞)`. -/
theorem monotoneOn_gAux : MonotoneOn gAux (Set.Ici 0) :=
  strictMonoOn_gAux.monotoneOn

private lemma gAux_integral_le_of_forall_le {σ c : ℝ} (hσ : 0 < σ)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, σ ^ (1 + t) ≤ c) : gAux σ ≤ c := by
  rw [gAux_eq_integral_rpow hσ]
  have hcont : Continuous (fun t : ℝ ↦ σ ^ (1 + t)) :=
    continuous_const.rpow (continuous_const.add continuous_id) fun _ ↦ Or.inl hσ.ne'
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hcont.intervalIntegrable 0 1) intervalIntegrable_const hc
  simpa using hmono

private lemma le_gAux_integral_of_forall_le {σ c : ℝ} (hσ : 0 < σ)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ σ ^ (1 + t)) : c ≤ gAux σ := by
  rw [gAux_eq_integral_rpow hσ]
  have hcont : Continuous (fun t : ℝ ↦ σ ^ (1 + t)) :=
    continuous_const.rpow (continuous_const.add continuous_id) fun _ ↦ Or.inl hσ.ne'
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    intervalIntegrable_const (hcont.intervalIntegrable 0 1) hc
  simpa using hmono

/-- For `σ ∈ [0, 1]`, `gAux σ ≤ σ`. -/
theorem gAux_le_self_of_nonneg_le_one {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : gAux σ ≤ σ := by
  rcases eq_or_lt_of_le h0 with rfl | hσ_pos
  · simp
  · refine gAux_integral_le_of_forall_le hσ_pos fun t ht ↦ ?_
    have hpow : σ ^ (1 + t) ≤ σ ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hσ_pos h1 (by linarith [ht.1])
    simpa only [Real.rpow_one] using hpow

/-- For `1 ≤ σ`, `σ ≤ gAux σ`. -/
theorem self_le_gAux_of_one_le {σ : ℝ} (h1 : 1 ≤ σ) : σ ≤ gAux σ := by
  have hσ_pos : 0 < σ := zero_lt_one.trans_le h1
  refine le_gAux_integral_of_forall_le hσ_pos fun t ht ↦ ?_
  have hpow : σ ^ (1 : ℝ) ≤ σ ^ (1 + t) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith [ht.1])
  simpa only [Real.rpow_one] using hpow

/-- For `1 ≤ σ`, `gAux σ ≤ σ ^ 2`. -/
theorem gAux_le_sq_of_one_le {σ : ℝ} (h1 : 1 ≤ σ) : gAux σ ≤ σ ^ 2 := by
  have hσ_pos : 0 < σ := zero_lt_one.trans_le h1
  refine gAux_integral_le_of_forall_le hσ_pos fun t ht ↦ ?_
  have hpow : σ ^ (1 + t) ≤ σ ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith [ht.2])
  simpa only [Real.rpow_two] using hpow

/-- For `0 ≤ σ`, `gAux σ ≤ σ + σ ^ 2`. -/
theorem gAux_le_add_sq {σ : ℝ} (h0 : 0 ≤ σ) : gAux σ ≤ σ + σ ^ 2 := by
  rcases le_or_gt σ 1 with h1 | h1
  · exact (gAux_le_self_of_nonneg_le_one h0 h1).trans (le_add_of_nonneg_right (sq_nonneg σ))
  · exact (gAux_le_sq_of_one_le h1.le).trans (le_add_of_nonneg_left h0)

/-- For `1 < σ`, `gAux σ ≤ σ ^ 2 / log σ`. -/
theorem gAux_le_sq_div_log {σ : ℝ} (h1 : 1 < σ) : gAux σ ≤ σ ^ 2 / Real.log σ := by
  have hσ_pos : 0 < σ := zero_lt_one.trans h1
  rw [gAux_apply_pos hσ_pos h1.ne']
  exact div_le_div_of_nonneg_right (sub_le_self _ hσ_pos.le) (Real.log_pos h1).le

/-- `gAux σ → ∞` as `σ → ∞`. -/
theorem tendsto_gAux_atTop : Filter.Tendsto gAux Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_ge_atTop 1 |>.mono fun _ h ↦ self_le_gAux_of_one_le h)
    Filter.tendsto_id

/-- `gAux` is continuous everywhere on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_gAux : Continuous gAux := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx_pos
  · have hmem : Set.Iio 0 ∈ nhds x := Iio_mem_nhds hx
    have hconst : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x := continuousAt_const
    refine hconst.congr ?_
    filter_upwards [hmem] with y hy
    exact (gAux_of_nonpos (le_of_lt hy)).symm
  · rw [ContinuousAt, gAux_zero]
    have hupper : Continuous (fun y : ℝ ↦ max 0 (y + y ^ 2)) :=
      continuous_const.max (continuous_id.add (continuous_pow 2))
    have htend_upper : Filter.Tendsto (fun y : ℝ ↦ max 0 (y + y ^ 2)) (nhds 0) (nhds 0) := by
      simpa using hupper.tendsto 0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper ?_ ?_
    · exact Filter.Eventually.of_forall gAux_nonneg
    · refine Filter.Eventually.of_forall fun y ↦ ?_
      rcases le_or_gt y 0 with hy | hy
      · rw [gAux_of_nonpos hy]
        exact le_max_left _ _
      · exact (gAux_le_add_sq hy.le).trans (le_max_right _ _)
  · rcases eq_or_ne x 1 with rfl | hx1
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, gAux_one]
      have hlog_deriv : HasDerivAt Real.log (1 : ℝ) 1 := by
        simpa using Real.hasDerivAt_log one_ne_zero
      have hslope : Filter.Tendsto (slope Real.log 1) (nhdsWithin 1 {1}ᶜ) (nhds 1) :=
        hasDerivAt_iff_tendsto_slope.mp hlog_deriv
      have hinv : Filter.Tendsto (fun y : ℝ ↦ (slope Real.log 1 y)⁻¹)
          (nhdsWithin 1 {1}ᶜ) (nhds (1⁻¹)) := hslope.inv₀ one_ne_zero
      have hprod : Filter.Tendsto (fun y : ℝ ↦ y * (slope Real.log 1 y)⁻¹)
          (nhdsWithin 1 {1}ᶜ) (nhds (1 * 1⁻¹)) :=
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).mul hinv
      rw [inv_one, mul_one] at hprod
      refine hprod.congr' ?_
      have hpos_nhds : Set.Ioi (0 : ℝ) ∈ nhdsWithin (1 : ℝ) {1}ᶜ :=
        nhdsWithin_le_nhds (Ioi_mem_nhds one_pos)
      have hne_nhds : ({1}ᶜ : Set ℝ) ∈ nhdsWithin (1 : ℝ) {1}ᶜ := self_mem_nhdsWithin
      filter_upwards [hpos_nhds, hne_nhds] with y hy_pos hy_ne
      have hy_ne' : y ≠ 1 := hy_ne
      rw [gAux_apply_pos hy_pos hy_ne', slope_def_field, Real.log_one, sub_zero, inv_div]
      have hlog_ne : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy_pos hy_ne'
      field_simp [hlog_ne]
    · have hlog_ne : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx_pos hx1
      have hcont_q : ContinuousAt (fun y : ℝ ↦ (y ^ 2 - y) / Real.log y) x :=
        ((continuous_pow 2).continuousAt.sub continuousAt_id).div
          (Real.continuousAt_log hx_pos.ne') hlog_ne
      refine hcont_q.congr ?_
      have hpos_nhds : Set.Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx_pos
      have hne_nhds : ({1}ᶜ : Set ℝ) ∈ nhds x := isOpen_compl_singleton.mem_nhds hx1
      filter_upwards [hpos_nhds, hne_nhds] with y hy_pos hy_ne
      exact (gAux_apply_pos hy_pos hy_ne).symm

/-- `gAux` is continuous on every subset of `ℝ`. -/
theorem continuousOn_gAux {s : Set ℝ} : ContinuousOn gAux s :=
  continuous_gAux.continuousOn

/-- `gAux` is interval integrable on every interval `a..b`. -/
theorem intervalIntegrable_gAux (a b : ℝ) : IntervalIntegrable gAux volume a b :=
  continuous_gAux.intervalIntegrable a b

/-- Change-of-variables scaling identity for `∫ θ in 0..c, gAux (N * θ)`. -/
theorem gAux_integral_comp_mul {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 ≤ c) :
    ∫ θ in (0 : ℝ)..c, gAux ((N : ℝ) * θ) =
      (N : ℝ)⁻¹ * ∫ u in (0 : ℝ)..((N : ℝ) * c), gAux u := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hcN : 0 ≤ (N : ℝ) * c := mul_nonneg hN_pos.le hc
  rw [intervalIntegral.integral_of_le hc, intervalIntegral.integral_of_le hcN]
  have hA : MeasurableEmbedding fun x : ℝ ↦ x * (N : ℝ) :=
    (Homeomorph.mulRight₀ (N : ℝ) hN_pos.ne').isClosedEmbedding.measurableEmbedding
  have him : (fun x : ℝ ↦ x * (N : ℝ)) ⁻¹' Set.Ioc 0 ((N : ℝ) * c) = Set.Ioc 0 c := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc]
    constructor <;> rintro ⟨h0, h1⟩
    · exact ⟨(mul_pos_iff_of_pos_right hN_pos).mp h0,
        le_of_mul_le_mul_right (h1.trans_eq (mul_comm (N : ℝ) c)) hN_pos⟩
    · exact ⟨mul_pos h0 hN_pos, (mul_le_mul_of_nonneg_right h1 hN_pos.le).trans_eq (mul_comm _ _)⟩
  conv_rhs => rw [← Real.smul_map_volume_mul_right hN_pos.ne']
  rw [MeasureTheory.Measure.restrict_smul, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos hN_pos, hA.setIntegral_map, him,
    smul_eq_mul, inv_mul_cancel_left₀ hN_pos.ne']
  simp_rw [mul_comm (N : ℝ)]

end ScalingFunction

/-! ### Remainder Symbol `remSymbol` and Quantitative Bounds -/

section RemainderSymbol

/-- The remainder symbol `r_n(θ) = n * fnSymbol n θ - gAux (n * |θ|)`. -/
noncomputable def remSymbol (n : ℕ) (θ : ℝ) : ℝ :=
  (n : ℝ) * fnSymbol n θ - gAux ((n : ℝ) * |θ|)

/-- Definitional expansion of `SpectralFDE.remSymbol`. -/
theorem remSymbol_def (n : ℕ) (θ : ℝ) :
    remSymbol n θ = (n : ℝ) * fnSymbol n θ - gAux ((n : ℝ) * |θ|) :=
  rfl

/-- Evaluation formula for `SpectralFDE.remSymbol`. -/
@[simp, grind =]
theorem remSymbol_apply (n : ℕ) (θ : ℝ) :
    remSymbol n θ = (n : ℝ) * fnSymbol n θ - gAux ((n : ℝ) * |θ|) :=
  rfl

/-- The remainder symbol vanishes at `θ = 0`. -/
theorem remSymbol_zero (n : ℕ) : remSymbol n 0 = 0 := by
  rw [remSymbol_def, fnSymbol_zero, abs_zero, mul_zero, gAux_zero, sub_zero]

/-- The remainder symbol is an even function of `θ`. -/
theorem remSymbol_neg (n : ℕ) (θ : ℝ) : remSymbol n (-θ) = remSymbol n θ := by
  simp only [remSymbol_def, fnSymbol_neg, abs_neg]

/-- For every order `n`, `remSymbol n` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_remSymbol (n : ℕ) : Continuous (remSymbol n) :=
  (continuous_const.mul (continuous_fnSymbol n)).sub
    (continuous_gAux.comp (continuous_const.mul continuous_abs))

/-- For every order `n` and endpoints `a b : ℝ`, `remSymbol n` is interval integrable on `a..b`. -/
theorem intervalIntegrable_remSymbol (n : ℕ) (a b : ℝ) :
    IntervalIntegrable (remSymbol n) volume a b :=
  (continuous_remSymbol n).intervalIntegrable a b

/-- Right-endpoint Riemann sum identity for `n * fnSymbol n θ` when `n ≥ 1` and `θ ≠ 0`. -/
theorem nat_mul_fnSymbol_eq_riemannSum {n : ℕ} [NeZero n] {θ : ℝ} (hθ : θ ≠ 0) :
    (n : ℝ) * fnSymbol n θ =
      (n : ℝ)⁻¹ * ∑ k : Fin n, ((n : ℝ) * |θ|) ^ (1 + ((k : ℝ) + 1) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
  have hσ_pos : 0 < (n : ℝ) * |θ| := mul_pos hn_pos hθ_pos
  rw [fnSymbol_def, Finset.mul_sum]
  have hrev :
      ∑ j : Fin n, (n : ℝ) * ((n : ℝ) ^ (-((j : ℝ) / (n : ℝ))) * |θ| ^ (2 - (j : ℝ) / (n : ℝ))) =
        ∑ k : Fin n, (n : ℝ) * ((n : ℝ) ^ (-((k.rev : ℝ) / (n : ℝ))) *
          |θ| ^ (2 - (k.rev : ℝ) / (n : ℝ))) :=
    (Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl).symm
  rw [hrev, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hθ_eq : |θ| = ((n : ℝ) * |θ|) * (n : ℝ)⁻¹ := by
    field_simp [hn_pos.ne']
  have hk_rev_real : (k.rev : ℝ) = (n : ℝ) - ((k : ℝ) + 1) := by
    have hk_rev_nat : (k.rev : ℕ) = n - (k + 1 : ℕ) := Fin.val_rev k
    rw [hk_rev_nat, Nat.cast_sub k.isLt, Nat.cast_succ]
  have hexp_rev : 2 - (k.rev : ℝ) / (n : ℝ) = 1 + ((k : ℝ) + 1) / (n : ℝ) := by
    rw [hk_rev_real]
    field_simp [hn_pos.ne']
    ring
  rw [hexp_rev]
  conv_lhs =>
    rw [hθ_eq, Real.mul_rpow hσ_pos.le (inv_nonneg.mpr hn_pos.le),
      Real.inv_rpow hn_pos.le, ← Real.rpow_neg hn_pos.le]
  have hpow_combine :
      (n : ℝ) ^ (-((k.rev : ℝ) / (n : ℝ))) * (n : ℝ) ^ (-(1 + ((k : ℝ) + 1) / (n : ℝ))) =
        (n : ℝ) ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    rw [hk_rev_real]
    field_simp [hn_pos.ne']
    ring
  calc (n : ℝ) * ((n : ℝ) ^ (-((k.rev : ℝ) / (n : ℝ))) *
          (((n : ℝ) * |θ|) ^ (1 + ((k : ℝ) + 1) / (n : ℝ)) *
            (n : ℝ) ^ (-(1 + ((k : ℝ) + 1) / (n : ℝ)))))
      = ((n : ℝ) * ((n : ℝ) ^ (-((k.rev : ℝ) / (n : ℝ))) *
          (n : ℝ) ^ (-(1 + ((k : ℝ) + 1) / (n : ℝ))))) *
          ((n : ℝ) * |θ|) ^ (1 + ((k : ℝ) + 1) / (n : ℝ)) := by ring
    _ = ((n : ℝ) * (n : ℝ) ^ (-2 : ℝ)) *
          ((n : ℝ) * |θ|) ^ (1 + ((k : ℝ) + 1) / (n : ℝ)) := by rw [hpow_combine]
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * |θ|) ^ (1 + ((k : ℝ) + 1) / (n : ℝ)) := by
        rw [Real.rpow_neg hn_pos.le, Real.rpow_two]
        field_simp [hn_pos.ne']

private lemma riemannSum_bounds_of_monotoneOn {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_mono : MonotoneOn f (Set.Icc 0 1)) {n : ℕ} [NeZero n] :
    (n : ℝ)⁻¹ * ∑ k : Fin n, f ((k : ℝ) / (n : ℝ)) ≤ ∫ t in (0 : ℝ)..1, f t ∧
      ∫ t in (0 : ℝ)..1, f t ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, f (((k : ℝ) + 1) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let pts : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have hpts0 : pts 0 = 0 := by simp [pts]
  have hptsn : pts n = 1 := by simp [pts, hn_pos.ne']
  have hsum_int :
      ∑ k ∈ Finset.range n, ∫ t in pts k..pts (k + 1), f t = ∫ t in (0 : ℝ)..1, f t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (μ := volume) (n := n)
      (f := f) fun k _ ↦ hf_cont.intervalIntegrable _ _
    rwa [hpts0, hptsn] at h
  have hstep : ∀ k ∈ Finset.range n,
      (n : ℝ)⁻¹ * f (pts k) ≤ ∫ t in pts k..pts (k + 1), f t ∧
        ∫ t in pts k..pts (k + 1), f t ≤ (n : ℝ)⁻¹ * f (pts (k + 1)) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hk_le : pts k ≤ pts (k + 1) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hn_pos.le
    have hsub : pts (k + 1) - pts k = (n : ℝ)⁻¹ := by
      dsimp only [pts]
      push_cast
      field_simp [hn_pos.ne']
      ring
    have hk_mem0 : pts k ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, ?_⟩
      exact (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk_lt.le)
    have hk_mem1 : pts (k + 1) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg (k + 1)) hn_pos.le, ?_⟩
      exact (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk_lt)
    have hlow : (n : ℝ)⁻¹ * f (pts k) ≤ ∫ t in pts k..pts (k + 1), f t := by
      have hmono_int := intervalIntegral.integral_mono_on (μ := volume) hk_le
        intervalIntegrable_const (hf_cont.intervalIntegrable (pts k) (pts (k + 1))) fun t ht ↦ by
          have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨hk_mem0.1.trans ht.1, ht.2.trans hk_mem1.2⟩
          exact hf_mono hk_mem0 ht_mem ht.1
      rwa [intervalIntegral.integral_const, hsub, smul_eq_mul] at hmono_int
    have hhigh : ∫ t in pts k..pts (k + 1), f t ≤ (n : ℝ)⁻¹ * f (pts (k + 1)) := by
      have hmono_int := intervalIntegral.integral_mono_on (μ := volume) hk_le
        (hf_cont.intervalIntegrable (pts k) (pts (k + 1))) intervalIntegrable_const fun t ht ↦ by
          have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨hk_mem0.1.trans ht.1, ht.2.trans hk_mem1.2⟩
          exact hf_mono ht_mem hk_mem1 ht.2
      rwa [intervalIntegral.integral_const, hsub, smul_eq_mul] at hmono_int
    exact ⟨hlow, hhigh⟩
  constructor
  · calc (n : ℝ)⁻¹ * ∑ k : Fin n, f ((k : ℝ) / (n : ℝ))
        = ∑ k ∈ Finset.range n, (n : ℝ)⁻¹ * f (pts k) := by
          rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      _ ≤ ∑ k ∈ Finset.range n, ∫ t in pts k..pts (k + 1), f t :=
          Finset.sum_le_sum fun k hk ↦ (hstep k hk).1
      _ = ∫ t in (0 : ℝ)..1, f t := hsum_int
  · calc ∫ t in (0 : ℝ)..1, f t
        = ∑ k ∈ Finset.range n, ∫ t in pts k..pts (k + 1), f t := hsum_int.symm
      _ ≤ ∑ k ∈ Finset.range n, (n : ℝ)⁻¹ * f (pts (k + 1)) :=
          Finset.sum_le_sum fun k hk ↦ (hstep k hk).2
      _ = (n : ℝ)⁻¹ * ∑ k : Fin n, f (((k : ℝ) + 1) / (n : ℝ)) := by
          rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [pts, Nat.cast_add, Nat.cast_one]

private lemma riemannSum_bounds_of_antitoneOn {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_anti : AntitoneOn f (Set.Icc 0 1)) {n : ℕ} [NeZero n] :
    (n : ℝ)⁻¹ * ∑ k : Fin n, f (((k : ℝ) + 1) / (n : ℝ)) ≤ ∫ t in (0 : ℝ)..1, f t ∧
      ∫ t in (0 : ℝ)..1, f t ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, f ((k : ℝ) / (n : ℝ)) := by
  obtain ⟨hlow, hhigh⟩ := riemannSum_bounds_of_monotoneOn hf_cont.neg hf_anti.neg (n := n)
  have hint_neg : ∫ t in (0 : ℝ)..1, -f t = -∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral.integral_neg
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg, hint_neg, neg_le_neg_iff]
    at hlow hhigh
  exact ⟨hhigh, hlow⟩

private lemma right_sub_left_riemannSum (f : ℝ → ℝ) (n : ℕ) [NeZero n] :
    (n : ℝ)⁻¹ * ∑ k : Fin n, f (((k : ℝ) + 1) / (n : ℝ)) -
        (n : ℝ)⁻¹ * ∑ k : Fin n, f ((k : ℝ) / (n : ℝ)) =
      (f 1 - f 0) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let g : ℕ → ℝ := fun k ↦ f ((k : ℝ) / (n : ℝ))
  have hdiff : ∑ k : Fin n, f (((k : ℝ) + 1) / (n : ℝ)) - ∑ k : Fin n, f ((k : ℝ) / (n : ℝ)) =
      f 1 - f 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ f (((k : ℝ) + 1) / (n : ℝ))),
      Fin.sum_univ_eq_sum_range g, ← Finset.sum_sub_distrib]
    have htele := Finset.sum_range_sub g n
    have heq : ∑ k ∈ Finset.range n, (f (((k : ℝ) + 1) / (n : ℝ)) - g k) =
        ∑ k ∈ Finset.range n, (g (k + 1) - g k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [g]
    rw [heq, htele]
    simp [g, hn_ne]
  rw [← mul_sub, hdiff, inv_mul_eq_div]

private lemma continuous_rpow_one_add {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun t : ℝ ↦ σ ^ (1 + t)) :=
  continuous_const.rpow (continuous_const.add continuous_id) fun _ ↦ Or.inl hσ.ne'

private lemma monotoneOn_rpow_one_add {σ : ℝ} (h1 : 1 ≤ σ) :
    MonotoneOn (fun t : ℝ ↦ σ ^ (1 + t)) (Set.Icc 0 1) := by
  intro t₁ _ t₂ _ ht
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

private lemma antitoneOn_rpow_one_add {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1) :
    AntitoneOn (fun t : ℝ ↦ σ ^ (1 + t)) (Set.Icc 0 1) := by
  intro t₁ _ t₂ _ ht
  exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (by linarith)

/-- For `n * |θ| ≥ 1`, the remainder `remSymbol n θ` is nonnegative. -/
theorem remSymbol_nonneg_of_one_le_mul_abs {n : ℕ} [NeZero n] {θ : ℝ}
    (h : 1 ≤ (n : ℝ) * |θ|) : 0 ≤ remSymbol n θ := by
  have hθ_ne : θ ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at h
    linarith
  have hσ_pos : 0 < (n : ℝ) * |θ| := zero_lt_one.trans_le h
  have hbounds := riemannSum_bounds_of_monotoneOn (continuous_rpow_one_add hσ_pos)
    (monotoneOn_rpow_one_add h) (n := n)
  rw [remSymbol_def, nat_mul_fnSymbol_eq_riemannSum hθ_ne, gAux_eq_integral_rpow hσ_pos]
  linarith [hbounds.2]

/-- For `n * |θ| ≥ 1`, `remSymbol n θ ≤ ((n * |θ|) ^ 2 - n * |θ|) / n`. -/
theorem remSymbol_le_of_one_le_mul_abs {n : ℕ} [NeZero n] {θ : ℝ}
    (h : 1 ≤ (n : ℝ) * |θ|) :
    remSymbol n θ ≤ (((n : ℝ) * |θ|) ^ 2 - (n : ℝ) * |θ|) / (n : ℝ) := by
  have hθ_ne : θ ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at h
    linarith
  have hσ_pos : 0 < (n : ℝ) * |θ| := zero_lt_one.trans_le h
  have hbounds := riemannSum_bounds_of_monotoneOn (continuous_rpow_one_add hσ_pos)
    (monotoneOn_rpow_one_add h) (n := n)
  have htele := right_sub_left_riemannSum (fun t : ℝ ↦ ((n : ℝ) * |θ|) ^ (1 + t)) n
  simp only [add_zero, Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at htele
  rw [remSymbol_def, nat_mul_fnSymbol_eq_riemannSum hθ_ne, gAux_eq_integral_rpow hσ_pos]
  linarith [hbounds.1, htele]

/-- For `n * |θ| ≤ 1`, the remainder `remSymbol n θ` is nonpositive. -/
theorem remSymbol_nonpos_of_mul_abs_le_one {n : ℕ} [NeZero n] {θ : ℝ}
    (h : (n : ℝ) * |θ| ≤ 1) : remSymbol n θ ≤ 0 := by
  rcases eq_or_ne θ 0 with rfl | hθ_ne
  · rw [remSymbol_zero]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hσ_pos : 0 < (n : ℝ) * |θ| := mul_pos hn_pos (abs_pos.mpr hθ_ne)
    have hbounds := riemannSum_bounds_of_antitoneOn (continuous_rpow_one_add hσ_pos)
      (antitoneOn_rpow_one_add hσ_pos h) (n := n)
    rw [remSymbol_def, nat_mul_fnSymbol_eq_riemannSum hθ_ne, gAux_eq_integral_rpow hσ_pos]
    linarith [hbounds.1]

/-- For `n * |θ| ≤ 1`, `-((n * |θ| - (n * |θ|) ^ 2) / n) ≤ remSymbol n θ`. -/
theorem neg_sub_div_le_remSymbol_of_mul_abs_le_one {n : ℕ} [NeZero n] {θ : ℝ}
    (h : (n : ℝ) * |θ| ≤ 1) :
    -(((n : ℝ) * |θ| - ((n : ℝ) * |θ|) ^ 2) / (n : ℝ)) ≤ remSymbol n θ := by
  rcases eq_or_ne θ 0 with rfl | hθ_ne
  · rw [remSymbol_zero]
    simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hσ_pos : 0 < (n : ℝ) * |θ| := mul_pos hn_pos (abs_pos.mpr hθ_ne)
    have hbounds := riemannSum_bounds_of_antitoneOn (continuous_rpow_one_add hσ_pos)
      (antitoneOn_rpow_one_add hσ_pos h) (n := n)
    have htele := right_sub_left_riemannSum (fun t : ℝ ↦ ((n : ℝ) * |θ|) ^ (1 + t)) n
    simp only [add_zero, Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] at htele
    rw [remSymbol_def, nat_mul_fnSymbol_eq_riemannSum hθ_ne, gAux_eq_integral_rpow hσ_pos,
      show -(((n : ℝ) * |θ| - ((n : ℝ) * |θ|) ^ 2) / (n : ℝ)) =
        (((n : ℝ) * |θ|) ^ 2 - (n : ℝ) * |θ|) / (n : ℝ) by ring]
    linarith [hbounds.2, htele]

/-- Global uniform lower bound: `-(1 / (4 * n)) ≤ remSymbol n θ` for all `n ≥ 1` and `θ : ℝ`. -/
theorem neg_one_div_four_mul_le_remSymbol (n : ℕ) [NeZero n] (θ : ℝ) :
    -(1 / (4 * (n : ℝ))) ≤ remSymbol n θ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rcases le_total ((n : ℝ) * |θ|) 1 with hle | hge
  · have hquad : (n : ℝ) * |θ| - ((n : ℝ) * |θ|) ^ 2 ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((n : ℝ) * |θ| - 1 / 2)]
    have hdiv : ((n : ℝ) * |θ| - ((n : ℝ) * |θ|) ^ 2) / (n : ℝ) ≤ 1 / (4 * (n : ℝ)) := by
      rw [show (1 : ℝ) / (4 * (n : ℝ)) = (1 / 4) / (n : ℝ) by ring]
      exact div_le_div_of_nonneg_right hquad hn_pos.le
    exact (neg_le_neg hdiv).trans (neg_sub_div_le_remSymbol_of_mul_abs_le_one hle)
  · have hneg : -(1 / (4 * (n : ℝ))) ≤ 0 := neg_nonpos.mpr (by positivity)
    exact hneg.trans (remSymbol_nonneg_of_one_le_mul_abs hge)

/-- Global upper bound: `remSymbol n θ ≤ n * θ ^ 2` for all `n ≥ 1` and `θ : ℝ`. -/
theorem remSymbol_le_mul_sq (n : ℕ) [NeZero n] (θ : ℝ) :
    remSymbol n θ ≤ (n : ℝ) * θ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rcases le_total ((n : ℝ) * |θ|) 1 with hle | hge
  · exact (remSymbol_nonpos_of_mul_abs_le_one hle).trans (mul_nonneg hn_pos.le (sq_nonneg θ))
  · refine (remSymbol_le_of_one_le_mul_abs hge).trans ?_
    have hσ_nonneg : 0 ≤ (n : ℝ) * |θ| := mul_nonneg hn_pos.le (abs_nonneg θ)
    have hnum : ((n : ℝ) * |θ|) ^ 2 - (n : ℝ) * |θ| ≤ ((n : ℝ) * |θ|) ^ 2 :=
      sub_le_self _ hσ_nonneg
    have hdiv : (((n : ℝ) * |θ|) ^ 2 - (n : ℝ) * |θ|) / (n : ℝ) ≤
        ((n : ℝ) * |θ|) ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_right hnum hn_pos.le
    refine hdiv.trans_eq ?_
    rw [mul_pow, sq_abs]
    field_simp [hn_pos.ne']

/-- Global absolute-value bound `|remSymbol n θ| ≤ n * θ ^ 2 + |θ|` for all `n ≥ 1` and `θ`. -/
theorem abs_remSymbol_le (n : ℕ) [NeZero n] (θ : ℝ) :
    |remSymbol n θ| ≤ (n : ℝ) * θ ^ 2 + |θ| := by
  rw [abs_le]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  constructor
  · rcases le_total ((n : ℝ) * |θ|) 1 with hle | hge
    · have h1 : ((n : ℝ) * |θ| - ((n : ℝ) * |θ|) ^ 2) / (n : ℝ) ≤ |θ| := by
        have hsub : (n : ℝ) * |θ| - ((n : ℝ) * |θ|) ^ 2 ≤ (n : ℝ) * |θ| :=
          sub_le_self _ (sq_nonneg _)
        have hdiv : ((n : ℝ) * |θ| - ((n : ℝ) * |θ|) ^ 2) / (n : ℝ) ≤
            ((n : ℝ) * |θ|) / (n : ℝ) :=
          div_le_div_of_nonneg_right hsub hn_pos.le
        rwa [mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
      have h2 : |θ| ≤ (n : ℝ) * θ ^ 2 + |θ| :=
        le_add_of_nonneg_left (mul_nonneg hn_pos.le (sq_nonneg θ))
      exact (neg_le_neg (h1.trans h2)).trans (neg_sub_div_le_remSymbol_of_mul_abs_le_one hle)
    · have hnonneg : 0 ≤ (n : ℝ) * θ ^ 2 + |θ| :=
        add_nonneg (mul_nonneg hn_pos.le (sq_nonneg θ)) (abs_nonneg θ)
      exact (neg_nonpos.mpr hnonneg).trans (remSymbol_nonneg_of_one_le_mul_abs hge)
  · exact (remSymbol_le_mul_sq n θ).trans (le_add_of_nonneg_right (abs_nonneg θ))

/-- Decomposition `n * fnSymbol n θ = gAux (n * |θ|) + remSymbol n θ`. -/
theorem nat_mul_fnSymbol_eq_gAux_add_remSymbol (n : ℕ) (θ : ℝ) :
    (n : ℝ) * fnSymbol n θ = gAux ((n : ℝ) * |θ|) + remSymbol n θ := by
  rw [remSymbol_def]
  ring

/-- Unrescaled remainder bound `|fnSymbol n θ - gAux (n * |θ|) / n| ≤ θ ^ 2 + |θ| / n` for
`n ≥ 1`. -/
theorem abs_fnSymbol_sub_gAux_div_le (n : ℕ) [NeZero n] (θ : ℝ) :
    |fnSymbol n θ - gAux ((n : ℝ) * |θ|) / (n : ℝ)| ≤ θ ^ 2 + |θ| / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hdiff : fnSymbol n θ - gAux ((n : ℝ) * |θ|) / (n : ℝ) = remSymbol n θ / (n : ℝ) := by
    rw [remSymbol_def]
    field_simp [hn_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne',
    mul_comm (θ ^ 2) (n : ℝ)]
  exact abs_remSymbol_le n θ

end RemainderSymbol

end Papers.arxiv_2112_02681
