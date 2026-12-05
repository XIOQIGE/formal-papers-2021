module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "On Taylor series of zeros with general base function", arXiv:2103.07831 (v1),
https://arxiv.org/abs/2103.07831. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2103_07831.FaaDiBruno
public import Papers.arxiv_2103_07831.NuIdentity

import Mathlib.Analysis.Analytic.Binomial

/-!
# Two-Term Base Formula and Taylor Series Transformation Rule

Unconditional formalization of the two-term base function setup, the closed-form implicit zero
derivative formula, and Section 4 (the Taylor series transformation rule) of Mario DeFranco,
*On Taylor series of zeros with general base function* (`arXiv:2103.07831v1`,
`main.tex`):

* **Two-term base function (`main.tex` lines 157–172, 350)**: `twoTermBaseSurface`,
  `twoTermPerturbedFun`, `twoTermBaseHolomorphic`, `analyticAt_twoTermBaseHolomorphic`,
  `twoTermBaseHolomorphic_proj_eventuallyEq`, `baseTaylorCoeff_twoTermBaseHolomorphic`,
  `deriv_twoTermBaseHolomorphic`, and `exists_twoTerm_implicit_zero`.
* **Two-term implicit zero derivative formula (``, lines 343–355, 739)**:
  proved unconditionally in falling-factorial and product forms
  (`partialDerivMultiset_twoTerm_implicit_zero_falling`,
  `partialDerivMultiset_twoTerm_implicit_zero`, `partialDerivTuple_twoTerm_implicit_zero_falling`,
  `partialDerivTuple_twoTerm_implicit_zero`).
* **Section 4 definitions & transformation rule (``, lines 688–771)**:
  `NonzeroMultiIndex`, `MultiIndexDecompArray`, `arrayPermCount`, `twoTermFallingWeight`,
  `multisetPartFallingWeight`, `decompArrayOfSetPart`,
  `card_filter_partsEquiv_mul_eq_arrayPermCount`, `twoTermBaseSurface_pow_inv_eq_zero`,
  `twoTerm_transform_partition_sum_eq`, `partialDerivTuple_cpow_twoTerm_eq_partition_sum`,
  `partialDerivTuple_twoTerm_scaled_eq`, `partialDerivTuple_twoTerm_transform`,
  `holomorphicTaylorCoeff_twoTerm_transform`, `eventuallyEq_cpow_twoTerm_transform`,
  `eventuallyEq_pow_twoTerm_transform`, and `twoTerm_transform_sheet_one_witness`.

## Formalization Notes

* In `main.tex` line 752 (`\eqref{m coefficient}`), summing over all ordered
  $\mathbf{v} \in V(k, \mathbf{m})$ while retaining $\mathrm{perm}(\mathbf{v})$ counts each
  unordered row multiset $\mathrm{perm}(\mathbf{v})$ times; per row-permutation class,
  `card_filter_partsEquiv_mul_eq_arrayPermCount` proves the exact orbit relation linking
  `\eqref{m coefficient}` to `\eqref{may write m coeff}` at line 760.
* In `main.tex` line 764, the sum inside the falling factorial omits $\beta_1^{-1}$ (restored at
  line 768).
-/

@[expose] public section

namespace Papers.arxiv_2103_07831

open Filter Set Topology
open scoped Finset

/-! ### 1. Two-term base function and Taylor coefficients -/

/-- Two-term base function $1 + b z^\beta$ on `LogSurface`. -/
noncomputable def twoTermBaseSurface (b β : ℂ) (z : LogSurface) : ℂ := 1 + b * z.cpow β

/-- Definitional formula for `twoTermBaseSurface`. -/
theorem twoTermBaseSurface_def (b β : ℂ) (z : LogSurface) :
    twoTermBaseSurface b β z = 1 + b * z.cpow β := rfl

/-- Perturbed two-term equation $1 + b z^\beta + \sum_{i=1}^d a_i z^{\gamma_i}$ on `LogSurface`. -/
noncomputable def twoTermPerturbedFun {d : ℕ} (b β : ℂ) (a γ : Fin d → ℂ) (z : LogSurface) : ℂ :=
  1 + b * z.cpow β + complexExponentPoly a γ z

/-- Definitional formula for `twoTermPerturbedFun`. -/
theorem twoTermPerturbedFun_def {d : ℕ} (b β : ℂ) (a γ : Fin d → ℂ) (z : LogSurface) :
    twoTermPerturbedFun b β a γ z = 1 + b * z.cpow β + complexExponentPoly a γ z := rfl

/-- Decomposition of `twoTermPerturbedFun` into `twoTermBaseSurface` plus `complexExponentPoly`. -/
theorem twoTermPerturbedFun_eq_add {d : ℕ} (b β : ℂ) (a γ : Fin d → ℂ) (z : LogSurface) :
    twoTermPerturbedFun b β a γ z = twoTermBaseSurface b β z + complexExponentPoly a γ z := rfl

/-- Local holomorphic branch $1 + b \alpha^\beta (1 + (w - \alpha^1)/\alpha^1)^\beta$ on
$\mathbb{C}$ representing the two-term base function near $\alpha^1$. -/
noncomputable def twoTermBaseHolomorphic (α : LogSurface) (b β : ℂ) (w : ℂ) : ℂ :=
  1 + b * α.cpow β * (1 + (w - α.proj) / α.proj) ^ β

/-- Definitional formula for `twoTermBaseHolomorphic`. -/
theorem twoTermBaseHolomorphic_def (α : LogSurface) (b β : ℂ) (w : ℂ) :
    twoTermBaseHolomorphic α b β w = 1 + b * α.cpow β * (1 + (w - α.proj) / α.proj) ^ β := rfl

/-- At $w = \alpha^1$, `twoTermBaseHolomorphic` evaluates to `twoTermBaseSurface b β α`. -/
@[simp, grind =]
theorem twoTermBaseHolomorphic_apply_proj (α : LogSurface) (b β : ℂ) :
    twoTermBaseHolomorphic α b β α.proj = twoTermBaseSurface b β α := by
  simp [twoTermBaseHolomorphic_def, twoTermBaseSurface_def]

/-- Complex analyticity of `twoTermBaseHolomorphic α b β` at $\alpha^1$. -/
theorem analyticAt_twoTermBaseHolomorphic (α : LogSurface) (b β : ℂ) :
    AnalyticAt ℂ (twoTermBaseHolomorphic α b β) α.proj :=
  analyticAt_const.add (analyticAt_const.mul
    (Complex.one_add_cpow_hasFPowerSeriesAt_zero.analyticAt.comp_of_eq
      ((analyticAt_id.sub analyticAt_const).mul analyticAt_const) (by simp)))

/-- On $|\mathrm{Im}(\mathrm{logVal}(z) - \mathrm{logVal}(\alpha))| < \pi$,
`twoTermBaseHolomorphic` composed with `LogSurface.proj` agrees with `twoTermBaseSurface`. -/
theorem twoTermBaseHolomorphic_proj_eq_of_abs_im_lt (α : LogSurface) (b β : ℂ) {z : LogSurface}
    (hz : |(z.logVal - α.logVal).im| < Real.pi) :
    twoTermBaseHolomorphic α b β z.proj = twoTermBaseSurface b β z := by
  have hexp : 1 + (z.proj - α.proj) / α.proj = Complex.exp (z.logVal - α.logVal) := by
    rw [Complex.exp_sub, ← z.proj_eq_exp_logVal, ← α.proj_eq_exp_logVal]
    field_simp [α.proj_ne_zero]; ring
  rw [twoTermBaseHolomorphic_def, twoTermBaseSurface_def,
    Complex.cpow_def_of_ne_zero (hexp ▸ Complex.exp_ne_zero _), hexp,
    Complex.log_exp (abs_lt.mp hz).1 (abs_lt.mp hz).2.le, α.cpow_def, z.cpow_def, mul_assoc,
    ← Complex.exp_add]; congr 2; ring

/-- `twoTermBaseHolomorphic α b β ∘ LogSurface.proj` agrees with `twoTermBaseSurface b β`
near `α`. -/
theorem twoTermBaseHolomorphic_proj_eventuallyEq (α : LogSurface) (b β : ℂ) :
    (fun z : LogSurface ↦ twoTermBaseHolomorphic α b β z.proj) =ᶠ[𝓝 α]
      twoTermBaseSurface b β := by
  have hcont : ContinuousAt (fun z : LogSurface ↦ z.logVal - α.logVal) α :=
    LogSurface.continuous_logVal.continuousAt.sub continuousAt_const
  have hball : Metric.ball (0 : ℂ) (Real.pi / 2) ∈ 𝓝 (α.logVal - α.logVal) := by
    rw [sub_self]; exact Metric.ball_mem_nhds 0 (half_pos Real.pi_pos)
  filter_upwards [hcont.eventually hball] with z hz
  exact twoTermBaseHolomorphic_proj_eq_of_abs_im_lt α b β
    ((Complex.abs_im_le_norm _).trans_lt ((by simpa [Metric.mem_ball, dist_zero_right] using hz :
      ‖z.logVal - α.logVal‖ < Real.pi / 2).trans (half_lt_self Real.pi_pos)))

/-- Along any map `φ` into `LogSurface` whose `logVal` is continuous at `a₀` with `φ a₀ = α`,
`twoTermPerturbedFun` agrees locally with `perturbedBaseFun (twoTermBaseHolomorphic α b β)`. -/
theorem twoTermPerturbedFun_eventuallyEq_perturbedBaseFun {d : ℕ} {α : LogSurface} (b β : ℂ)
    (γ : Fin d → ℂ) {φ : (Fin d → ℂ) → LogSurface} {a₀ : Fin d → ℂ}
    (hφ : ContinuousAt (fun a ↦ (φ a).logVal) a₀) (hφ0 : φ a₀ = α) :
    (fun a ↦ twoTermPerturbedFun b β a γ (φ a)) =ᶠ[𝓝 a₀]
      fun a ↦ perturbedBaseFun (twoTermBaseHolomorphic α b β) a γ (φ a) := by
  subst hφ0
  filter_upwards [(LogSurface.isInducing_logVal.continuousAt_iff.mpr hφ).eventually
    (twoTermBaseHolomorphic_proj_eventuallyEq (φ a₀) b β)] with a ha
  rw [twoTermPerturbedFun_eq_add, perturbedBaseFun_def, ha]

private lemma analyticAt_iteratedDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k f) z := by
  induction k generalizing f with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih => rw [iteratedDeriv_succ']; exact ih hf.deriv

private lemma iteratedDeriv_comp_inv_sub {f : ℂ → ℂ} (u : ℂ) :
    ∀ (k : ℕ) {w : ℂ}, AnalyticAt ℂ f (u⁻¹ * (w - u)) →
      iteratedDeriv k (fun z ↦ f (u⁻¹ * (z - u))) w = u⁻¹ ^ k * iteratedDeriv k f (u⁻¹ * (w - u))
  | 0, _, _ => by simp
  | k + 1, w, hf => by
    have hev : iteratedDeriv k (fun z ↦ f (u⁻¹ * (z - u))) =ᶠ[𝓝 w]
        fun z ↦ u⁻¹ ^ k * iteratedDeriv k f (u⁻¹ * (z - u)) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.eventually
        hf.eventually_analyticAt).mono fun z hz ↦ iteratedDeriv_comp_inv_sub u k hz
    have hd_aff : HasDerivAt (fun z : ℂ ↦ u⁻¹ * (z - u)) u⁻¹ w := by
      simpa using ((hasDerivAt_id w).sub_const u).const_mul u⁻¹
    have hd_f : HasDerivAt (iteratedDeriv k f)
        (iteratedDeriv (k + 1) f (u⁻¹ * (w - u))) (u⁻¹ * (w - u)) :=
      iteratedDeriv_succ (n := k) (f := f) ▸
        (analyticAt_iteratedDeriv hf k).differentiableAt.hasDerivAt
    rw [iteratedDeriv_succ, hev.deriv_eq]
    change deriv (fun y ↦ u⁻¹ ^ k * (iteratedDeriv k f ∘ fun z ↦ u⁻¹ * (z - u)) y) w = _
    rw [((hd_f.comp w hd_aff).const_mul (u⁻¹ ^ k)).deriv]; ring

private lemma smeval_descPochhammer_complex (k : ℕ) (x : ℂ) :
    (descPochhammer ℤ k).smeval x = (descPochhammer ℂ k).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ih]

private lemma cpow_mul_inv_proj_pow (α : LogSurface) (γ₀ : ℂ) (k : ℕ) :
    α.cpow γ₀ * (α.proj)⁻¹ ^ k = α.cpow (γ₀ - k) := by
  rw [sub_eq_add_neg, α.cpow_add]; congr 1
  rw [α.proj_eq_exp_logVal, ← Complex.exp_neg, ← Complex.exp_nat_mul, α.cpow_def]; congr 1; ring

private lemma cpow_sub_nat_mul_proj_pow (α : LogSurface) (γ₀ : ℂ) (k : ℕ) :
    α.cpow (γ₀ - k) * α.proj ^ k = α.cpow γ₀ := by
  rw [← cpow_mul_inv_proj_pow, mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero k α.proj_ne_zero),
    mul_one]

/-- Iterated derivative of `twoTermBaseHolomorphic α b β` at $\alpha^1$ for $k \ge 1$. -/
theorem iteratedDeriv_twoTermBaseHolomorphic (α : LogSurface) (b β : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (twoTermBaseHolomorphic α b β) α.proj =
      b * (descPochhammer ℂ k).eval β * α.cpow (β - k) := by
  let f₀ : ℂ → ℂ := fun x ↦ (1 + x) ^ β
  have hf₀_ps := Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := β)
  have hfun : twoTermBaseHolomorphic α b β =
      fun w ↦ 1 + (b * α.cpow β) * f₀ ((α.proj)⁻¹ * (w - α.proj)) := by
    ext w; simp [twoTermBaseHolomorphic_def, f₀, div_eq_inv_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hdrop : iteratedDeriv (m + 1)
      (fun w ↦ 1 + (b * α.cpow β) * f₀ ((α.proj)⁻¹ * (w - α.proj))) α.proj =
      iteratedDeriv (m + 1) (fun w ↦ (b * α.cpow β) * f₀ ((α.proj)⁻¹ * (w - α.proj))) α.proj := by
    rw [iteratedDeriv_succ', iteratedDeriv_succ']; congr 1; ext w; exact deriv_const_add 1
  have h0 : (α.proj)⁻¹ * (α.proj - α.proj) = 0 := by simp
  have hderiv_f₀ : iteratedDeriv (m + 1) f₀ 0 = (descPochhammer ℂ (m + 1)).eval β := by
    obtain ⟨r, hr⟩ := hf₀_ps; have hsmul := hr.factorial_smul 1 (m + 1)
    simp only [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate,
      one_pow, mul_one, nsmul_eq_mul] at hsmul
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hsmul, ← nsmul_eq_mul,
      ← Ring.descPochhammer_eq_factorial_smul_choose, smeval_descPochhammer_complex]
  rw [hfun, hdrop, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_inv_sub α.proj (m + 1) (h0.symm ▸ hf₀_ps.analyticAt), h0, hderiv_f₀,
    show b * α.cpow β * ((α.proj)⁻¹ ^ (m + 1) * (descPochhammer ℂ (m + 1)).eval β) =
      b * (descPochhammer ℂ (m + 1)).eval β * (α.cpow β * (α.proj)⁻¹ ^ (m + 1)) by ring,
    cpow_mul_inv_proj_pow]

/-- Taylor coefficient $c_k = b \binom{\beta}{k} \alpha^{\beta - k}$ of `twoTermBaseHolomorphic`
around $\alpha^1$ for $1 \le k$. -/
theorem baseTaylorCoeff_twoTermBaseHolomorphic (α : LogSurface) (b β : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    baseTaylorCoeff (twoTermBaseHolomorphic α b β) α k =
      b * Ring.choose β k * α.cpow (β - k) := by
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [baseTaylorCoeff_def, iteratedDeriv_twoTermBaseHolomorphic α b β hk,
    show (descPochhammer ℂ k).eval β = (k.factorial : ℂ) * Ring.choose β k by
      rw [← smeval_descPochhammer_complex, Ring.descPochhammer_eq_factorial_smul_choose,
        nsmul_eq_mul]]
  field_simp [hk0]

/-- First derivative $g'(\alpha^1) = b \beta \alpha^{\beta - 1}$ of `twoTermBaseHolomorphic`. -/
theorem deriv_twoTermBaseHolomorphic (α : LogSurface) (b β : ℂ) :
    deriv (twoTermBaseHolomorphic α b β) α.proj = b * β * α.cpow (β - 1) := by
  simpa using iteratedDeriv_twoTermBaseHolomorphic α b β (le_refl 1)

/-- Nonvanishing of $g'(\alpha^1)$ when $b \neq 0$ and $\beta \neq 0$. -/
theorem deriv_twoTermBaseHolomorphic_ne_zero (α : LogSurface) {b β : ℂ} (hb : b ≠ 0) (hβ : β ≠ 0) :
    deriv (twoTermBaseHolomorphic α b β) α.proj ≠ 0 := by
  rw [deriv_twoTermBaseHolomorphic]
  exact mul_ne_zero (mul_ne_zero hb hβ) (Complex.exp_ne_zero _)

/-- Existence of a local holomorphic implicit zero $\phi : \mathbb{C}^d \to L$ of
`twoTermPerturbedFun b β a γ` near $\mathbf{0}$ when $b, \beta \neq 0$ and
$1 + b \alpha^\beta = 0$. -/
theorem exists_twoTerm_implicit_zero {d : ℕ} {b β : ℂ} (α : LogSurface) (γ : Fin d → ℂ)
    (hb : b ≠ 0) (hβ : β ≠ 0) (hα : 1 + b * α.cpow β = 0) :
    ∃ (U : Set (Fin d → ℂ)) (φ : (Fin d → ℂ) → LogSurface),
      IsOpen U ∧ (0 : Fin d → ℂ) ∈ U ∧ AnalyticOnNhd ℂ (fun a ↦ (φ a).logVal) U ∧
      φ 0 = α ∧ ∀ a ∈ U, twoTermPerturbedFun b β a γ (φ a) = 0 := by
  have hg0 : twoTermBaseHolomorphic α b β α.proj = 0 := by
    rw [twoTermBaseHolomorphic_apply_proj, twoTermBaseSurface_def, hα]
  obtain ⟨U₀, φ, hU₀_open, h0U₀, hφ_an, hφ0, hzero₀⟩ :=
    exists_holomorphic_implicit_zero (twoTermBaseHolomorphic α b β) α γ
      (analyticAt_twoTermBaseHolomorphic α b β) hg0 (deriv_twoTermBaseHolomorphic_ne_zero α hb hβ)
  refine ⟨U₀ ∩ {a | ‖(φ a).logVal - α.logVal‖ < Real.pi / 2}, φ,
    isOpen_iff_mem_nhds.mpr fun a ⟨haU₀, ha_lt⟩ ↦ Filter.inter_mem (hU₀_open.mem_nhds haU₀) <| by
      have hb0 : Metric.ball (0 : ℂ) (Real.pi / 2) ∈ 𝓝 ((φ a).logVal - α.logVal) :=
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using ha_lt)
      exact (((hφ_an a haU₀).continuousAt.sub continuousAt_const).eventually hb0).mono
        fun x hx ↦ by simpa [Metric.mem_ball, dist_zero_right] using hx,
    ⟨h0U₀, by simp [hφ0, half_pos Real.pi_pos]⟩, hφ_an.mono Set.inter_subset_left, hφ0,
    fun a ⟨haU₀, ha_lt⟩ ↦ ?_⟩
  have him : |((φ a).logVal - α.logVal).im| < Real.pi :=
    (Complex.abs_im_le_norm _).trans_lt (ha_lt.trans (half_lt_self Real.pi_pos))
  rw [twoTermPerturbedFun_eq_add, ← twoTermBaseHolomorphic_proj_eq_of_abs_im_lt α b β him,
    ← perturbedBaseFun_def]
  exact hzero₀ a haU₀

/-! ### 2. Unconditional proof of the two-term implicit zero derivative formula -/

private lemma descPochhammer_succ_eval_eq_mul_sub_one {R : Type*} [CommRing R] (m : ℕ) (y : R) :
    (descPochhammer R (m + 1)).eval y = y * (descPochhammer R m).eval (y - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, descPochhammer_succ_right,
      Polynomial.eval_mul]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast; ring

private lemma fin_sum_getElem_eq_map_sum {α M : Type*} [AddCommMonoid M] (L : List α)
    (f : α → M) : (∑ p : Fin L.length, f L[p]) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact (Fintype.sum_equiv (finCongr List.length_cons) _
      (fun q : Fin (xs.length + 1) ↦ f (x :: xs)[q.1]) fun _ ↦ rfl).trans
      (by rw [Fin.sum_univ_succ]; rfl)

private lemma map_sum_eraseIdx_add_getElem {α M : Type*} [AddCommMonoid M] (I : List α)
    (f : α → M) (p : Fin I.length) : ((I.eraseIdx p).map f).sum + f I[p] = (I.map f).sum := by
  induction I with
  | nil => exact Fin.elim0 p
  | cons x xs ih =>
    rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨q, rfl⟩
    · simp [add_comm]
    · change f x + ((xs.eraseIdx q).map f).sum + f xs[q] = f x + (xs.map f).sum
      rw [add_assoc, ih q]

private lemma list_sum_count_eq_length {d : ℕ} (L : List (Fin d)) :
    ∑ i : Fin d, L.count i = L.length := by
  simpa only [multisetCount_apply, MultiIndex.degree_def] using degree_multisetCount L

private lemma list_map_sum_eq_sum_count_mul {d : ℕ} (L : List (Fin d)) (γ : Fin d → ℂ) :
    (L.map γ).sum = ∑ i : Fin d, (L.count i : ℂ) * γ i := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hcnt : ∀ i : Fin d, ((x :: xs).count i : ℂ) * γ i =
        (if i = x then γ x else 0) + (xs.count i : ℂ) * γ i := fun i ↦ by
      by_cases hix : i = x
      · subst hix; simp [List.count_cons_self]; ring
      · simp [hix, List.count_cons_of_ne (Ne.symm hix)]
    simp [hcnt, Finset.sum_add_distrib]

private lemma map_sum_multisetPartOfSetPart {d k : ℕ} (L : List (Fin d))
    (s : setPartitionsFin L.length k) (i : Fin k) (f : Fin d → ℂ) :
    ((multisetPartOfSetPart L s i).map f).sum =
      ∑ m ∈ (s.parts i).attach, f (L[m.1]'(Finset.mem_range.mp (s.mem_of_mem_parts m.2))) := by
  have h1 : ∀ c : Fin d, ((multisetPartOfSetPart L s i).count c : ℂ) * f c =
      ∑ m ∈ (s.parts i).attach, if L[m.1]'(Finset.mem_range.mp (s.mem_of_mem_parts m.2)) = c
        then f c else 0 := fun c ↦ by
    rw [count_multisetPartOfSetPart, Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_attach (s.parts i), Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [Finset.mem_range.mp (s.mem_of_mem_parts m.2)]
  rw [list_map_sum_eq_sum_count_mul, Finset.sum_congr rfl fun c _ ↦ h1 c, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ by simp

private lemma sum_map_sum_multisetPartOfSetPart {d k : ℕ} (L : List (Fin d))
    (s : setPartitionsFin L.length k) (f : Fin d → ℂ) :
    (∑ i : Fin k, ((multisetPartOfSetPart L s i).map f).sum) = (L.map f).sum := by
  let g : ℕ → ℂ := fun m ↦ if hm : m < L.length then f (L[m]'hm) else 0
  have hg : ∀ i : Fin k, ((multisetPartOfSetPart L s i).map f).sum = ∑ m ∈ s.parts i, g m :=
    fun i ↦ by
      rw [map_sum_multisetPartOfSetPart, ← Finset.sum_attach (s.parts i)]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [g, Finset.mem_range.mp (s.mem_of_mem_parts m.2)]
  simp_rw [hg]
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ s.pairwiseDisjoint hij), s.biUnion_eq,
    ← fin_sum_getElem_eq_map_sum L f, Finset.sum_fin_eq_sum_range]
  exact Finset.sum_congr rfl fun m hm ↦ by simp [g, Finset.mem_range.mp hm]

private lemma sum_descPochhammer_mul_setPartitionsFin_eq {d : ℕ} (L : List (Fin d))
    (hL : 1 ≤ L.length) (γ : Fin d → ℂ) (ν y : ℂ) :
    ∑ k ∈ Finset.Icc 1 L.length,
      (descPochhammer ℂ (k - 1)).eval (y - 1) * ν ^ (k - 1) *
        ∑ s : setPartitionsFin L.length k,
          ∏ i : Fin k,
            (descPochhammer ℂ ((multisetPartOfSetPart L s i).length - 1)).eval
              (ν - 1 + ν * ((multisetPartOfSetPart L s i).map γ).sum) =
      (descPochhammer ℂ (L.length - 1)).eval (ν * y - 1 + ν * (L.map γ).sum) := by
  let N := L.length
  let x : Fin N → ℂ := fun m ↦ ν * γ L[m]
  have hx_sum : ∑ m : Fin N, x m = ν * (L.map γ).sum := by
    change ∑ m : Fin N, ν * γ L[m] = _; rw [← Finset.mul_sum, fin_sum_getElem_eq_map_sum]
  let P : Polynomial ℂ := (descPochhammer ℂ (N - 1)).comp
    (Polynomial.C ν * Polynomial.X - 1 + Polynomial.C (ν * (L.map γ).sum))
  have hlin_deg :
      (Polynomial.C ν * Polynomial.X - 1 + Polynomial.C (ν * (L.map γ).sum)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (by rw [Polynomial.natDegree_C]; omega))
    rw [show (1 : Polynomial ℂ) = Polynomial.C 1 from rfl]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp [Polynomial.natDegree_X]))
        (by rw [Polynomial.natDegree_C]; omega))
  have hP_deg : P.natDegree ≤ N - 1 := Polynomial.natDegree_comp_le.trans
    ((Nat.mul_le_mul (by rw [descPochhammer_natDegree]) hlin_deg).trans (by simp))
  have hnewt := newton_series_eval P hP_deg y
  rw [Nat.sub_add_cancel hL, show P.eval y =
    (descPochhammer ℂ (N - 1)).eval (ν * y - 1 + ν * (L.map γ).sum) by simp [P]] at hnewt
  rw [hnewt]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
  have hnu := sum_fallingFactorial_choose_eq_mul_sum_setPartitionsFin_vec hk1 hkN ν x
  have hpart :
      ∑ s : setPartitionsFin N k, ∏ i : Fin k,
          (descPochhammer ℂ ((multisetPartOfSetPart L s i).length - 1)).eval
            (ν - 1 + ν * ((multisetPartOfSetPart L s i).map γ).sum) =
        ∑ s : setPartitionsFin N k, ∏ i : Fin k,
          (descPochhammer ℂ ((s.parts i).card - 1)).eval
            (ν - 1 + ∑ m ∈ (s.parts i).attach,
              x ⟨m.1, Finset.mem_range.mp (s.mem_of_mem_parts m.2)⟩) :=
    Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun i _ ↦ by
      rw [length_multisetPartOfSetPart, map_sum_multisetPartOfSetPart, Finset.mul_sum]; rfl
  have hsum_r :
      (∑ r ∈ Finset.range k, (-1 : ℂ) ^ (k - 1 - r) * ((k - 1).choose r : ℂ) *
        (descPochhammer ℂ (N - 1)).eval (((r : ℂ) + 1) * ν - 1 + ν * (L.map γ).sum)) =
      ∑ r ∈ Finset.range k,
        (-1 : ℂ) ^ (k - 1 - r) * ((k - 1).choose r : ℂ) * P.eval ((r : ℂ) + 1) :=
    Finset.sum_congr rfl fun r _ ↦ congrArg _ <| by
      simp only [P, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
      congr 1; ring
  rw [hpart, mul_assoc ((descPochhammer ℂ (k - 1)).eval (y - 1)), ← hnu, hx_sum, hsum_r,
    div_eq_mul_inv]; ring

private noncomputable def twoTermMultisetFormula {d : ℕ} (α : LogSurface) (β : ℂ)
    (γ : Fin d → ℂ) (I : List (Fin d)) : ℂ :=
  α.proj * β⁻¹ * α.cpow ((I.map γ).sum) *
    (descPochhammer ℂ (I.length - 1)).eval (β⁻¹ - 1 + β⁻¹ * (I.map γ).sum)

private lemma sum_setPartitionsFin_twoTermMultisetFormula {d k : ℕ} (α : LogSurface) (β : ℂ)
    (γ : Fin d → ℂ) (L : List (Fin d)) :
    (∑ s : setPartitionsFin L.length k,
      ∏ i : Fin k, twoTermMultisetFormula α β γ (multisetPartOfSetPart L s i)) =
      α.proj ^ k * (β⁻¹) ^ k * α.cpow ((L.map γ).sum) *
        ∑ s : setPartitionsFin L.length k,
          ∏ i : Fin k,
            (descPochhammer ℂ ((multisetPartOfSetPart L s i).length - 1)).eval
              (β⁻¹ - 1 + β⁻¹ * ((multisetPartOfSetPart L s i).map γ).sum) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [twoTermMultisetFormula, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [show (∏ i : Fin k, α.cpow (((multisetPartOfSetPart L s i).map γ).sum)) =
    α.cpow ((L.map γ).sum) by
      simp only [LogSurface.cpow_def, ← Complex.exp_sum, ← Finset.sum_mul,
        sum_map_sum_multisetPartOfSetPart]]

private lemma twoTerm_deriv_eq_neg_mul_inv (α : LogSurface) {b β : ℂ}
    (hα : 1 + b * α.cpow β = 0) : b * β * α.cpow (β - 1) = -β * (α.proj)⁻¹ := by
  have hbα : b * α.cpow β = -1 := by linear_combination hα
  rw [show α.cpow (β - 1) = α.cpow β * (α.proj)⁻¹ by
    simpa using (cpow_mul_inv_proj_pow α β 1).symm]
  linear_combination β * (α.proj)⁻¹ * hbα

private lemma twoTerm_inductive_step_sum1 {d : ℕ} (α : LogSurface) (β : ℂ) (γ : Fin d → ℂ)
    (J : List (Fin d)) (hJ2 : 2 ≤ J.length) :
    (∑ p : Fin J.length, ∑ k ∈ Finset.Icc 1 (J.length - 1),
      (descPochhammer ℂ k).eval (γ J[p]) * α.cpow (γ J[p] - k) *
        ∑ s : setPartitionsFin (J.eraseIdx p).length k, ∏ i : Fin k,
          twoTermMultisetFormula α β γ (multisetPartOfSetPart (J.eraseIdx p) s i)) =
      α.cpow ((J.map γ).sum) *
        (descPochhammer ℂ (J.length - 1)).eval (β⁻¹ * (J.map γ).sum) := by
  have hp_term : ∀ p : Fin J.length,
      (∑ k ∈ Finset.Icc 1 (J.length - 1),
        (descPochhammer ℂ k).eval (γ J[p]) * α.cpow (γ J[p] - k) *
          ∑ s : setPartitionsFin (J.eraseIdx p).length k, ∏ i : Fin k,
            twoTermMultisetFormula α β γ (multisetPartOfSetPart (J.eraseIdx p) s i)) =
        α.cpow ((J.map γ).sum) * (β⁻¹ * γ J[p]) *
          (descPochhammer ℂ (J.length - 2)).eval (β⁻¹ * (J.map γ).sum - 1) := fun p ↦ by
    let L := J.eraseIdx p
    have hL_len : L.length = J.length - 1 := List.length_eraseIdx_of_lt p.isLt
    have hstep :
        (∑ k ∈ Finset.Icc 1 (J.length - 1),
          (descPochhammer ℂ k).eval (γ J[p]) * α.cpow (γ J[p] - k) *
            ∑ s : setPartitionsFin L.length k, ∏ i : Fin k,
              twoTermMultisetFormula α β γ (multisetPartOfSetPart L s i)) =
        α.cpow ((J.map γ).sum) * (β⁻¹ * γ J[p]) * ∑ k ∈ Finset.Icc 1 L.length,
          (descPochhammer ℂ (k - 1)).eval (γ J[p] - 1) * (β⁻¹) ^ (k - 1) *
            ∑ s : setPartitionsFin L.length k, ∏ i : Fin k,
              (descPochhammer ℂ ((multisetPartOfSetPart L s i).length - 1)).eval
                (β⁻¹ - 1 + β⁻¹ * ((multisetPartOfSetPart L s i).map γ).sum) := by
      rw [← hL_len, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1).symm
      rw [sum_setPartitionsFin_twoTermMultisetFormula,
        show (descPochhammer ℂ k).eval (γ J[p]) =
          γ J[p] * (descPochhammer ℂ (k - 1)).eval (γ J[p] - 1) by
            conv_lhs => rw [hk_eq]; exact descPochhammer_succ_eval_eq_mul_sub_one (k - 1) (γ J[p]),
        show (β⁻¹) ^ k = β⁻¹ * (β⁻¹) ^ (k - 1) by conv_lhs => rw [hk_eq]; exact pow_succ' _ _]
      set S := ∑ s : setPartitionsFin L.length k, ∏ i : Fin k,
        (descPochhammer ℂ ((multisetPartOfSetPart L s i).length - 1)).eval
          (β⁻¹ - 1 + β⁻¹ * ((multisetPartOfSetPart L s i).map γ).sum)
      calc _ = (α.cpow (γ J[p] - k) * α.proj ^ k * α.cpow ((L.map γ).sum)) * (β⁻¹ * γ J[p]) *
            ((descPochhammer ℂ (k - 1)).eval (γ J[p] - 1) * (β⁻¹) ^ (k - 1) * S) := by ring
        _ = _ := by
          rw [cpow_sub_nat_mul_proj_pow, ← α.cpow_add, add_comm, map_sum_eraseIdx_add_getElem J γ p]
    rw [hstep, sum_descPochhammer_mul_setPartitionsFin_eq L (by omega) γ (β⁻¹) (γ J[p]),
      show L.length - 1 = J.length - 2 by omega]
    congr 2; rw [← map_sum_eraseIdx_add_getElem J γ p]; ring
  simp_rw [hp_term, ← Finset.sum_mul]
  rw [show (∑ p : Fin J.length, α.cpow ((J.map γ).sum) * (β⁻¹ * γ J[p])) =
      α.cpow ((J.map γ).sum) * (β⁻¹ * (J.map γ).sum) by
        simp_rw [← mul_assoc]; rw [← Finset.mul_sum, fin_sum_getElem_eq_map_sum, mul_assoc],
    mul_assoc, ← descPochhammer_succ_eval_eq_mul_sub_one (J.length - 2) (β⁻¹ * (J.map γ).sum),
    show J.length - 2 + 1 = J.length - 1 by omega]

private lemma twoTerm_inductive_step_sum2 {d : ℕ} {g : ℂ → ℂ} {α : LogSurface} {β : ℂ}
    (hβ : β ≠ 0) (γ : Fin d → ℂ) (J : List (Fin d)) (hJ1 : 1 ≤ J.length)
    (hck : ∀ k : ℕ, 1 ≤ k →
      (k.factorial : ℂ) * baseTaylorCoeff g α k = -(descPochhammer ℂ k).eval β * (α.proj)⁻¹ ^ k) :
    (∑ k ∈ Finset.Icc 1 J.length, (k.factorial : ℂ) * baseTaylorCoeff g α k *
      ∑ s : setPartitionsFin J.length k,
        ∏ i : Fin k, twoTermMultisetFormula α β γ (multisetPartOfSetPart J s i)) =
      -(α.cpow ((J.map γ).sum) *
        (descPochhammer ℂ (J.length - 1)).eval (β⁻¹ * (J.map γ).sum)) := by
  have hrew :
      (∑ k ∈ Finset.Icc 1 J.length, (k.factorial : ℂ) * baseTaylorCoeff g α k *
        ∑ s : setPartitionsFin J.length k,
          ∏ i : Fin k, twoTermMultisetFormula α β γ (multisetPartOfSetPart J s i)) =
      -α.cpow ((J.map γ).sum) * ∑ k ∈ Finset.Icc 1 J.length,
        (descPochhammer ℂ (k - 1)).eval (β - 1) * (β⁻¹) ^ (k - 1) *
          ∑ s : setPartitionsFin J.length k, ∏ i : Fin k,
            (descPochhammer ℂ ((multisetPartOfSetPart J s i).length - 1)).eval
              (β⁻¹ - 1 + β⁻¹ * ((multisetPartOfSetPart J s i).map γ).sum) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    rw [hck k hk1, sum_setPartitionsFin_twoTermMultisetFormula,
      show (descPochhammer ℂ k).eval β = β * (descPochhammer ℂ (k - 1)).eval (β - 1) by
        conv_lhs => rw [hk_eq]; exact descPochhammer_succ_eval_eq_mul_sub_one (k - 1) β]
    have hβk : β * (β⁻¹) ^ k = (β⁻¹) ^ (k - 1) := by
      conv_lhs => rw [hk_eq, pow_succ']; rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
    have hp_canc : (α.proj)⁻¹ ^ k * α.proj ^ k = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero k α.proj_ne_zero)]
    set S := ∑ s : setPartitionsFin J.length k, ∏ i : Fin k,
      (descPochhammer ℂ ((multisetPartOfSetPart J s i).length - 1)).eval
        (β⁻¹ - 1 + β⁻¹ * ((multisetPartOfSetPart J s i).map γ).sum)
    calc _ = -α.cpow ((J.map γ).sum) * ((α.proj)⁻¹ ^ k * α.proj ^ k) *
            (descPochhammer ℂ (k - 1)).eval (β - 1) * (β * (β⁻¹) ^ k) * S := by ring
      _ = _ := by rw [hp_canc, hβk]; ring
  rw [hrew, sum_descPochhammer_mul_setPartitionsFin_eq J hJ1 γ (β⁻¹) β,
    inv_mul_cancel₀ hβ, sub_self, zero_add, neg_mul]

private lemma twoTerm_implicit_inductive_step {d : ℕ} {g : ℂ → ℂ} {β : ℂ} {α : LogSurface}
    {γ : Fin d → ℂ} {φ : (Fin d → ℂ) → LogSurface} (hβ : β ≠ 0)
    (hg : AnalyticAt ℂ g α.proj) (hg' : deriv g α.proj ≠ 0)
    (hc1_eq : baseTaylorCoeff g α 1 = -β * (α.proj)⁻¹)
    (hck : ∀ k : ℕ, 1 ≤ k →
      (k.factorial : ℂ) * baseTaylorCoeff g α k = -(descPochhammer ℂ k).eval β * (α.proj)⁻¹ ^ k)
    (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero_g : ∀ᶠ a in 𝓝 0, perturbedBaseFun g a γ (φ a) = 0) :
    ∀ N : ℕ, ∀ J : List (Fin d), J.length = N → J ≠ [] →
      partialDerivMultiset (fun a ↦ (φ a).proj) J 0 = twoTermMultisetFormula α β γ J := by
  have hc1_ne : baseTaylorCoeff g α 1 ≠ 0 := by simpa [baseTaylorCoeff_one] using hg'
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
  intro J hJN hJne
  have hN_pos : 1 ≤ N := hJN ▸ List.length_pos_iff_ne_nil.mpr hJne
  rcases eq_or_lt_of_le hN_pos with h1 | hN2
  · obtain ⟨i, rfl⟩ : ∃ i, J = [i] := List.length_eq_one_iff.mp (hJN.trans h1.symm)
    rw [implicit_zero_deriv_one_eq_neg_div hg hg' hφ hφ0 hzero_g i, hc1_eq]
    simp only [twoTermMultisetFormula, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.length_singleton, Nat.sub_self, descPochhammer_zero, Polynomial.eval_one,
      mul_one]
    have hp := α.proj_ne_zero; field_simp [hβ, hp]
  · subst hJN
    have hrec := implicit_zero_deriv_eq hg hφ hφ0 hzero_g hN2
    have hpart_lt : ∀ {M k : ℕ} (s : setPartitionsFin M k) (_ : 2 ≤ k) (i : Fin k),
        (s.parts i).card < M := fun {M k} s hk i ↦ by
      obtain ⟨j, hji⟩ : ∃ j : Fin k, j ≠ i := by
        by_cases hi0 : i.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (by simp [Fin.ext_iff] at h; exact h.symm)⟩
      have hj_pos := (s.nonempty j).card_pos
      have htot : ∑ m : Fin k, (s.parts m).card = M := by simpa using s.sum_card_parts
      have hpair : (s.parts i).card + (s.parts j).card ≤ ∑ m : Fin k, (s.parts m).card := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]; omega
      omega
    have hsum1 : (∑ p : Fin J.length, ∑ k ∈ Finset.Icc 1 (J.length - 1),
        (descPochhammer ℂ k).eval (γ J[p]) * α.cpow (γ J[p] - k) *
          ∑ s : setPartitionsFin (J.eraseIdx p).length k, ∏ i : Fin k,
            partialDerivMultiset (fun a ↦ (φ a).proj)
              (multisetPartOfSetPart (J.eraseIdx p) s i) 0) =
        α.cpow ((J.map γ).sum) *
          (descPochhammer ℂ (J.length - 1)).eval (β⁻¹ * (J.map γ).sum) := by
      rw [← twoTerm_inductive_step_sum1 α β γ J hN2]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ congrArg _ <|
        Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun i _ ↦ ih _ (by
          have := Finset.card_le_card (s.subset i)
          rw [length_multisetPartOfSetPart]; simp only [Finset.card_range] at this
          exact lt_of_le_of_lt this (by rw [List.length_eraseIdx_of_lt p.isLt]; omega))
          _ rfl (multisetPartOfSetPart_ne_nil (J.eraseIdx p) s i)
    have hcomb : baseTaylorCoeff g α 1 * twoTermMultisetFormula α β γ J +
        ∑ k ∈ Finset.Icc 2 J.length, (k.factorial : ℂ) * baseTaylorCoeff g α k *
          ∑ s : setPartitionsFin J.length k, ∏ i : Fin k,
            partialDerivMultiset (fun a ↦ (φ a).proj) (multisetPartOfSetPart J s i) 0 =
        -(α.cpow ((J.map γ).sum) *
          (descPochhammer ℂ (J.length - 1)).eval (β⁻¹ * (J.map γ).sum)) := by
      rw [← twoTerm_inductive_step_sum2 hβ γ J (by omega) hck,
        ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ J.length),
        Finset.sum_insert (by simp), sum_setPartitionsFin_one hJne (twoTermMultisetFormula α β γ),
        Nat.factorial_one, Nat.cast_one, one_mul, show (1 + 1 : ℕ) = 2 from rfl]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun k hk ↦ congrArg _ <|
        Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun i _ ↦ ih _
          (by rw [length_multisetPartOfSetPart]; exact hpart_lt s (Finset.mem_Icc.mp hk).1 i)
          _ rfl (multisetPartOfSetPart_ne_nil J s i))
    rw [hsum1] at hrec
    have hlin : baseTaylorCoeff g α 1 *
        (partialDerivMultiset (fun a ↦ (φ a).proj) J 0 - twoTermMultisetFormula α β γ J) = 0 := by
      linear_combination -hrec - hcomb
    exact sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hc1_ne)

/-- **Unconditional falling-factorial formula for ordered-multiset derivatives of the two-term
implicit zero.** -/
theorem partialDerivMultiset_twoTerm_implicit_zero_falling {d : ℕ} {b β : ℂ} {α : LogSurface}
    {γ : Fin d → ℂ} {φ : (Fin d → ℂ) → LogSurface} (hb : b ≠ 0) (hβ : β ≠ 0)
    (hα : 1 + b * α.cpow β = 0) (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b β a γ (φ a) = 0)
    {I : List (Fin d)} (hI : I ≠ []) :
    partialDerivMultiset (fun a ↦ (φ a).proj) I 0 =
      α.proj * β⁻¹ * α.cpow ((I.map γ).sum) *
        (descPochhammer ℂ (I.length - 1)).eval (β⁻¹ - 1 + β⁻¹ * (I.map γ).sum) := by
  have hbα : b * α.cpow β = -1 := by linear_combination hα
  have hc1_eq : baseTaylorCoeff (twoTermBaseHolomorphic α b β) α 1 = -β * (α.proj)⁻¹ := by
    rw [baseTaylorCoeff_one, deriv_twoTermBaseHolomorphic, twoTerm_deriv_eq_neg_mul_inv α hα]
  have hck : ∀ k : ℕ, 1 ≤ k →
      (k.factorial : ℂ) * baseTaylorCoeff (twoTermBaseHolomorphic α b β) α k =
        -(descPochhammer ℂ k).eval β * (α.proj)⁻¹ ^ k := fun k hk1 ↦ by
    rw [baseTaylorCoeff_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
      iteratedDeriv_twoTermBaseHolomorphic α b β hk1, ← cpow_mul_inv_proj_pow]
    linear_combination (descPochhammer ℂ k).eval β * (α.proj)⁻¹ ^ k * hbα
  have hzero_g : ∀ᶠ a in 𝓝 0, perturbedBaseFun (twoTermBaseHolomorphic α b β) a γ (φ a) = 0 :=
    (hzero.and (twoTermPerturbedFun_eventuallyEq_perturbedBaseFun b β γ
      hφ.continuousAt hφ0)).mono fun _ ⟨hz, heq⟩ ↦ heq.symm.trans hz
  exact twoTerm_implicit_inductive_step hβ (analyticAt_twoTermBaseHolomorphic α b β)
    (deriv_twoTermBaseHolomorphic_ne_zero α hb hβ) hc1_eq hck hφ hφ0 hzero_g I.length I rfl hI

private lemma prod_twoTerm_factors_eq_pow_mul_descPochhammer (β Γ : ℂ) (hβ : β ≠ 0) (m : ℕ) :
    (∏ j ∈ Finset.Icc 1 m, (-1 + (j : ℂ) * β - Γ)) =
      (-β) ^ m * (descPochhammer ℂ m).eval (β⁻¹ - 1 + β⁻¹ * Γ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ m + 1),
      Finset.prod_insert (by simp), ih, descPochhammer_succ_right, Polynomial.eval_mul]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Nat.cast_add,
      Nat.cast_one]
    rw [show -1 + ((m : ℂ) + 1) * β - Γ = (-β) * (β⁻¹ - 1 + β⁻¹ * Γ - (m : ℂ)) by
      field_simp [hβ]; ring, pow_succ']; ring

private lemma falling_eq_twoTerm_product_formula (α : LogSurface) {b β : ℂ} (hβ : β ≠ 0)
    (hα : 1 + b * α.cpow β = 0) {N : ℕ} (hN : 1 ≤ N) (Γ : ℂ) :
    α.proj * β⁻¹ * α.cpow Γ * (descPochhammer ℂ (N - 1)).eval (β⁻¹ - 1 + β⁻¹ * Γ) =
      -(α.cpow (1 + (Γ - (N : ℂ))) / (b * β * α.cpow (β - 1)) ^ N) *
        ∏ j ∈ Finset.Icc 1 (N - 1), (-1 + (j : ℂ) * β - Γ) := by
  have hnum : α.cpow (1 + (Γ - (N : ℂ))) = α.proj * α.cpow Γ * (α.proj)⁻¹ ^ N := by
    rw [α.cpow_add, α.cpow_one, ← cpow_mul_inv_proj_pow, mul_assoc]
  rw [prod_twoTerm_factors_eq_pow_mul_descPochhammer β Γ hβ (N - 1), hnum,
    twoTerm_deriv_eq_neg_mul_inv α hα, mul_pow,
    show (-β) ^ N = (-β) ^ (N - 1) * (-β) by
      conv_lhs => rw [(Nat.sub_add_cancel hN).symm, pow_succ]]
  have hp_ne : (α.proj)⁻¹ ^ N ≠ 0 := pow_ne_zero N (inv_ne_zero α.proj_ne_zero)
  have hβ_ne : (-β) ^ (N - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr hβ)
  have hnegβ : -β ≠ 0 := neg_ne_zero.mpr hβ
  field_simp [hp_ne, hβ_ne, hnegβ, hβ]

/-- **Ordered-multiset product formula for derivatives of the two-term implicit zero.** -/
theorem partialDerivMultiset_twoTerm_implicit_zero {d : ℕ} {b β : ℂ} {α : LogSurface}
    {γ : Fin d → ℂ} {φ : (Fin d → ℂ) → LogSurface} (hb : b ≠ 0) (hβ : β ≠ 0)
    (hα : 1 + b * α.cpow β = 0) (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b β a γ (φ a) = 0)
    {I : List (Fin d)} (hI : I ≠ []) :
    partialDerivMultiset (fun a ↦ (φ a).proj) I 0 =
      -(α.cpow (1 + (I.map (fun i ↦ γ i - 1)).sum) / (b * β * α.cpow (β - 1)) ^ I.length) *
        ∏ j ∈ Finset.Icc 1 (I.length - 1), (-1 + (j : ℂ) * β - (I.map γ).sum) := by
  rw [partialDerivMultiset_twoTerm_implicit_zero_falling hb hβ hα hφ hφ0 hzero hI,
    show (I.map (fun i ↦ γ i - 1)).sum = (I.map γ).sum - (I.length : ℂ) by
      clear hI
      induction I with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
          List.length_cons, Nat.cast_succ]; ring]
  exact falling_eq_twoTerm_product_formula α hβ hα (List.length_pos_iff_ne_nil.mpr hI) _

private def sortedMultiIndexList {d : ℕ} (n : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap (fun i ↦ List.replicate (n i) i)

private lemma multisetCount_sortedMultiIndexList {d : ℕ} (n : Fin d → ℕ) :
    multisetCount (sortedMultiIndexList n) = n := by
  ext j; rw [multisetCount_apply, sortedMultiIndexList, List.count_flatMap, ← List.ofFn_eq_map,
    List.sum_ofFn, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [List.count_replicate, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma length_sortedMultiIndexList {d : ℕ} (n : Fin d → ℕ) :
    (sortedMultiIndexList n).length = ∑ i : Fin d, n i := by
  rw [← list_sum_count_eq_length]
  exact Finset.sum_congr rfl fun i _ ↦ congrFun (multisetCount_sortedMultiIndexList n) i

/-- **Falling-factorial formula for multi-index partial derivatives of the two-term implicit
zero.** -/
theorem partialDerivTuple_twoTerm_implicit_zero_falling {d : ℕ} {b β : ℂ} {α : LogSurface}
    {γ : Fin d → ℂ} {φ : (Fin d → ℂ) → LogSurface} (hb : b ≠ 0) (hβ : β ≠ 0)
    (hα : 1 + b * α.cpow β = 0) (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b β a γ (φ a) = 0)
    {n : Fin d → ℕ} (hn : 1 ≤ ∑ i : Fin d, n i) :
    partialDerivTuple (fun a ↦ (φ a).proj) n 0 =
      α.proj * β⁻¹ * α.cpow (∑ i : Fin d, (n i : ℂ) * γ i) *
        (descPochhammer ℂ ((∑ i : Fin d, n i) - 1)).eval
          (β⁻¹ - 1 + β⁻¹ * ∑ i : Fin d, (n i : ℂ) * γ i) := by
  let I := sortedMultiIndexList n
  have hI_len : I.length = ∑ i : Fin d, n i := length_sortedMultiIndexList n
  have hI_sum : (I.map γ).sum = ∑ i : Fin d, (n i : ℂ) * γ i := by
    rw [list_map_sum_eq_sum_count_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← multisetCount_apply, multisetCount_sortedMultiIndexList]
  have hcnt : partialDerivTuple (fun a ↦ (φ a).proj) n 0 =
      partialDerivMultiset (fun a ↦ (φ a).proj) I 0 := by
    rw [partialDerivTuple_def, partialDerivMultiset_def, multisetCount_sortedMultiIndexList]
  rw [hcnt, partialDerivMultiset_twoTerm_implicit_zero_falling hb hβ hα hφ hφ0 hzero
    (List.length_pos_iff_ne_nil.mp (hI_len ▸ hn)), hI_len, hI_sum]

/-- **Product formula for multi-index partial derivatives of the two-term implicit zero.** -/
theorem partialDerivTuple_twoTerm_implicit_zero {d : ℕ} {b β : ℂ} {α : LogSurface}
    {γ : Fin d → ℂ} {φ : (Fin d → ℂ) → LogSurface} (hb : b ≠ 0) (hβ : β ≠ 0)
    (hα : 1 + b * α.cpow β = 0) (hφ : AnalyticAt ℂ (fun a ↦ (φ a).logVal) 0) (hφ0 : φ 0 = α)
    (hzero : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b β a γ (φ a) = 0)
    {n : Fin d → ℕ} (hn : 1 ≤ ∑ i : Fin d, n i) :
    partialDerivTuple (fun a ↦ (φ a).proj) n 0 =
      -(α.cpow (1 + ∑ i : Fin d, (n i : ℂ) * (γ i - 1)) /
          (b * β * α.cpow (β - 1)) ^ (∑ i : Fin d, n i)) *
        ∏ j ∈ Finset.Icc 1 ((∑ i : Fin d, n i) - 1),
          (-1 + (j : ℂ) * β - ∑ i : Fin d, (n i : ℂ) * γ i) := by
  rw [partialDerivTuple_twoTerm_implicit_zero_falling hb hβ hα hφ hφ0 hzero hn,
    show (∑ i : Fin d, (n i : ℂ) * (γ i - 1)) =
      (∑ i : Fin d, (n i : ℂ) * γ i) - ((∑ i : Fin d, n i : ℕ) : ℂ) by
        rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring]
  exact falling_eq_twoTerm_product_formula α hβ hα hn (∑ i : Fin d, (n i : ℂ) * γ i)

/-! ### 3. Multi-index decomposition arrays, permutation counts, and falling weights -/

/-- The type $M(d)$ of $d$-tuples $\mathbf{n} \in \mathbb{N}^d$ with $\sum_{i=1}^d n_i \ge 1$. -/
def NonzeroMultiIndex (d : ℕ) : Type := { n : Fin d → ℕ // 1 ≤ ∑ i : Fin d, n i }

/-- Every element of `NonzeroMultiIndex d` is nonzero as a function `Fin d → ℕ`. -/
theorem NonzeroMultiIndex.ne_zero {d : ℕ} (n : NonzeroMultiIndex d) : n.1 ≠ 0 := by
  intro h0; have hn := n.2; rw [h0] at hn; simp at hn

/-- The type $V(k, \mathbf{m})$ of $k \times d$ non-negative integer arrays whose rows lie in
$M(d)$ and whose columns sum to $\mathbf{m}$. -/
def MultiIndexDecompArray {d : ℕ} (k : ℕ) (m : Fin d → ℕ) : Type :=
  { v : Fin k → Fin d → ℕ //
      (∀ j : Fin k, 1 ≤ ∑ i : Fin d, v j i) ∧ ∀ i : Fin d, ∑ j : Fin k, v j i = m i }

/-- Decidable equality on `MultiIndexDecompArray k m`. -/
instance instDecidableEqMultiIndexDecompArray {d k : ℕ} (m : Fin d → ℕ) :
    DecidableEq (MultiIndexDecompArray k m) :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- Finite-type structure on `MultiIndexDecompArray k m`. -/
noncomputable instance instFintypeMultiIndexDecompArray {d k : ℕ} (m : Fin d → ℕ) :
    Fintype (MultiIndexDecompArray k m) := by
  let emb : MultiIndexDecompArray k m →
      { u : Fin k → ∀ i : Fin d, Fin (m i + 1) //
        (∀ j : Fin k, 1 ≤ ∑ i : Fin d, (u j i : ℕ)) ∧
          ∀ i : Fin d, ∑ j : Fin k, (u j i : ℕ) = m i } :=
    fun v ↦ ⟨fun j i ↦ ⟨v.1 j i, Nat.lt_succ_of_le (by
      rw [← v.2.2 i]
      exact Finset.single_le_sum (f := fun j' : Fin k ↦ v.1 j' i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))⟩, v.2⟩
  refine Fintype.ofInjective emb fun v₁ v₂ h ↦ Subtype.ext (funext fun j ↦ funext fun i ↦ ?_)
  exact congrArg Fin.val (congrFun (congrFun (congrArg Subtype.val h) j) i)

/-- Number of distinct row permutations $\mathrm{perm}(\mathbf{v}) =
k! / \prod_{c} \#\{j \mid \mathbf{v}_j = c\}!$ of the multiset of rows of a $k \times d$ array. -/
def arrayPermCount {d k : ℕ} (v : Fin k → Fin d → ℕ) : ℕ :=
  k.factorial / ∏ c ∈ Finset.univ.image v, (#{j : Fin k | v j = c}).factorial

/-- Definitional formula for `arrayPermCount`. -/
theorem arrayPermCount_def {d k : ℕ} (v : Fin k → Fin d → ℕ) :
    arrayPermCount v =
      k.factorial / ∏ c ∈ Finset.univ.image v, (#{j : Fin k | v j = c}).factorial := rfl

/-- Exact divisibility relation $\mathrm{perm}(\mathbf{v}) \prod_c \#\{j \mid \mathbf{v}_j = c\}!
= k!$ for `arrayPermCount`. -/
theorem arrayPermCount_mul_prod_factorial {d k : ℕ} (v : Fin k → Fin d → ℕ) :
    arrayPermCount v * ∏ c ∈ Finset.univ.image v, (#{j : Fin k | v j = c}).factorial =
      k.factorial := by
  have hsum : ∑ c ∈ Finset.univ.image v, #{j : Fin k | v j = c} = k :=
    (Finset.card_eq_sum_card_fiberwise (f := v)
      (fun j _ ↦ Finset.mem_image_of_mem v (Finset.mem_univ j))).symm.trans (Finset.card_fin k)
  have hspec := Nat.multinomial_spec (Finset.univ.image v) (fun c ↦ #{j : Fin k | v j = c})
  rw [hsum] at hspec; exact Nat.div_mul_cancel ⟨_, hspec.symm⟩

/-- Strict positivity of `arrayPermCount v`. -/
theorem arrayPermCount_pos {d k : ℕ} (v : Fin k → Fin d → ℕ) : 0 < arrayPermCount v := by
  refine Nat.pos_of_ne_zero fun hz ↦ Nat.factorial_ne_zero k ?_
  have h := arrayPermCount_mul_prod_factorial v; rw [hz, zero_mul] at h; exact h.symm

/-- Falling-factorial weight $w(\mathbf{n}, \boldsymbol{\gamma}, \beta_1) =
(\beta_1^{-1} - 1 + \beta_1^{-1} \sum_{i=1}^d n_i \gamma_i)_{\Sigma \mathbf{n} - 1}$. -/
noncomputable def twoTermFallingWeight {d : ℕ} (n : Fin d → ℕ) (γ : Fin d → ℂ) (β₁ : ℂ) : ℂ :=
  (descPochhammer ℂ ((∑ i : Fin d, n i) - 1)).eval
    (β₁⁻¹ - 1 + β₁⁻¹ * ∑ i : Fin d, (n i : ℂ) * γ i)

/-- Definitional formula for `twoTermFallingWeight`. -/
theorem twoTermFallingWeight_def {d : ℕ} (n : Fin d → ℕ) (γ : Fin d → ℂ) (β₁ : ℂ) :
    twoTermFallingWeight n γ β₁ =
      (descPochhammer ℂ ((∑ i : Fin d, n i) - 1)).eval
        (β₁⁻¹ - 1 + β₁⁻¹ * ∑ i : Fin d, (n i : ℂ) * γ i) := rfl

/-- Multiset-partition falling-factorial weight $w(J, \boldsymbol{\gamma}, \beta_1) =
\prod_{h=1}^k (\beta_1^{-1} - 1 + \beta_1^{-1} \sum_{i \in J_h} \gamma_i)_{|J_h| - 1}$. -/
noncomputable def multisetPartFallingWeight {d k : ℕ} (J : Fin k → List (Fin d))
    (γ : Fin d → ℂ) (β₁ : ℂ) : ℂ :=
  ∏ h : Fin k, (descPochhammer ℂ ((J h).length - 1)).eval (β₁⁻¹ - 1 + β₁⁻¹ * ((J h).map γ).sum)

/-- Definitional formula for `multisetPartFallingWeight`. -/
theorem multisetPartFallingWeight_def {d k : ℕ} (J : Fin k → List (Fin d))
    (γ : Fin d → ℂ) (β₁ : ℂ) :
    multisetPartFallingWeight J γ β₁ =
      ∏ h : Fin k,
        (descPochhammer ℂ ((J h).length - 1)).eval (β₁⁻¹ - 1 + β₁⁻¹ * ((J h).map γ).sum) := rfl

/-- Multiplicity array in `MultiIndexDecompArray k m` extracted from an ordered set partition `s`
of a list `I` with `multisetCount I = m`. -/
def decompArrayOfSetPart {d k : ℕ} (I : List (Fin d)) {m : Fin d → ℕ}
    (hm : multisetCount I = m) (s : setPartitionsFin I.length k) : MultiIndexDecompArray k m :=
  ⟨fun j i ↦ (multisetPartOfSetPart I s j).count i,
    ⟨fun j ↦ by
      rw [list_sum_count_eq_length, length_multisetPartOfSetPart]; exact (s.nonempty j).card_pos,
     fun i ↦ by rw [sum_count_multisetPartOfSetPart, ← multisetCount_apply, hm]⟩⟩

/-- Compatibility between `twoTermFallingWeight` along the rows of `decompArrayOfSetPart` and
`multisetPartFallingWeight`. -/
theorem prod_twoTermFallingWeight_decompArrayOfSetPart {d k : ℕ} (I : List (Fin d))
    {m : Fin d → ℕ} (hm : multisetCount I = m) (s : setPartitionsFin I.length k)
    (γ : Fin d → ℂ) (β₁ : ℂ) :
    (∏ j : Fin k, twoTermFallingWeight ((decompArrayOfSetPart I hm s).1 j) γ β₁) =
      multisetPartFallingWeight (multisetPartOfSetPart I s) γ β₁ := by
  rw [multisetPartFallingWeight_def]; refine Finset.prod_congr rfl fun j _ ↦ ?_
  change twoTermFallingWeight (fun i ↦ (multisetPartOfSetPart I s j).count i) γ β₁ = _
  rw [twoTermFallingWeight_def, list_sum_count_eq_length, ← list_map_sum_eq_sum_count_mul]

/-- Exact orbit-counting relation connecting `PartsEquiv` classes in `setPartitionsFin I.length k`
to `arrayPermCount` and column multinomial coefficients of `decompArrayOfSetPart`. -/
theorem card_filter_partsEquiv_mul_eq_arrayPermCount {d k : ℕ} (I : List (Fin d))
    {m : Fin d → ℕ} (hm : multisetCount I = m) (s₀ : setPartitionsFin I.length k) :
    k.factorial *
        #{s : setPartitionsFin I.length k |
            PartsEquiv (multisetPartOfSetPart I s₀) (multisetPartOfSetPart I s)} =
      arrayPermCount (decompArrayOfSetPart I hm s₀).1 *
        ∏ i : Fin d,
          Nat.multinomial Finset.univ (fun j : Fin k ↦ (decompArrayOfSetPart I hm s₀).1 j i) := by
  let J₀ := multisetPartOfSetPart I s₀
  let v : Fin k → Fin d → ℕ := (decompArrayOfSetPart I hm s₀).1
  let cntOf : Multiset (Fin d) → Fin d → ℕ := fun c i ↦ Multiset.count i c
  have hcls : ∏ c ∈ Finset.univ.image v, (#{j : Fin k | v j = c}).factorial =
      ∏ c ∈ partClassFinset J₀, (partClassMult J₀ c).factorial := by
    have himg : Finset.univ.image v = (partClassFinset J₀).image cntOf := by
      ext c; simp only [partClassFinset_def, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj⟩ ↦ ⟨(J₀ j : Multiset (Fin d)), ⟨j, rfl⟩, funext fun i ↦ ?_⟩,
        fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, funext fun i ↦ ?_⟩⟩ <;>
        simpa [cntOf, v, J₀, decompArrayOfSetPart] using congrFun hj i
    rw [himg, Finset.prod_image fun _ _ _ _ heq ↦ Multiset.ext.mpr fun i ↦ congrFun heq i]
    refine Finset.prod_congr rfl fun c _ ↦ congrArg Nat.factorial ?_
    rw [partClassMult_def]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv ↦ Multiset.ext.mpr fun i ↦ by
      simpa [cntOf, v, J₀, decompArrayOfSetPart] using congrFun hv i,
      fun hJ ↦ funext fun i ↦ by
        simpa [cntOf, v, J₀, decompArrayOfSetPart] using congrArg (Multiset.count i) hJ⟩
  have hcol : ∏ l : Fin d, (I.count l).factorial =
      (∏ l : Fin d, ∏ j : Fin k, (v j l).factorial) *
        ∏ l : Fin d, Nat.multinomial Finset.univ (fun j : Fin k ↦ v j l) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hspec := Nat.multinomial_spec Finset.univ (fun j : Fin k ↦ v j l)
    rw [show ∑ j : Fin k, v j l = I.count l by
      simpa [v, decompArrayOfSetPart] using sum_count_multisetPartOfSetPart I s₀ l] at hspec
    exact hspec.symm
  have hmul := congrArg (arrayPermCount v * ·) (card_filter_partsEquiv_mul I s₀)
  have hperm_fac : arrayPermCount v *
      ∏ c ∈ partClassFinset J₀, (partClassMult J₀ c).factorial = k.factorial := by
    rw [← hcls, arrayPermCount_mul_prod_factorial]
  have hpos_prod : 0 < ∏ l : Fin d, ∏ j : Fin k, (v j l).factorial :=
    Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left hpos_prod ?_
  set orb := #{s : setPartitionsFin I.length k |
    PartsEquiv (multisetPartOfSetPart I s₀) (multisetPartOfSetPart I s)}
  calc (∏ l : Fin d, ∏ j : Fin k, (v j l).factorial) * (k.factorial * orb)
      = (arrayPermCount v * ∏ c ∈ partClassFinset J₀, (partClassMult J₀ c).factorial) *
          (∏ l : Fin d, ∏ j : Fin k, (v j l).factorial) * orb := by rw [hperm_fac]; ring
    _ = arrayPermCount v * ∏ l : Fin d, (I.count l).factorial := by
        simpa [J₀, v, orb, decompArrayOfSetPart, mul_assoc] using hmul
    _ = (∏ l : Fin d, ∏ j : Fin k, (v j l).factorial) *
          (arrayPermCount v * ∏ l : Fin d, Nat.multinomial Finset.univ (fun j ↦ v j l)) := by
        rw [hcol]; ring

/-- Surface root transformation: if $1 + b \alpha_1^{\beta_1} = 0$ and $\beta_2 \neq 0$, then
$\alpha_2 = \alpha_1^{1 / \beta_2}$ (`α₁.pow (β₂⁻¹)`) satisfies
$1 + b \alpha_2^{\beta_2 \beta_1} = 0$. -/
theorem twoTermBaseSurface_pow_inv_eq_zero {b β₁ β₂ : ℂ} (α₁ : LogSurface) (hβ₂ : β₂ ≠ 0)
    (hα₁ : 1 + b * α₁.cpow β₁ = 0) :
    1 + b * (α₁.pow (β₂⁻¹)).cpow (β₂ * β₁) = 0 := by
  rw [LogSurface.pow_cpow, ← mul_assoc, inv_mul_cancel₀ hβ₂, one_mul, hα₁]

/-! ### 4. Proof of the Taylor series transformation rule and sheet-1 witness -/

/-- Partition-sum identity in the proof of the transformation rule: evaluates the weighted sum over
$k \in [1, |I|]$ and $J \in \mathrm{Parts}(I, k)$ in closed falling-factorial form. -/
theorem twoTerm_transform_partition_sum_eq {d : ℕ} (α₁ : LogSurface) (γ : Fin d → ℂ)
    (β₁ β₂ : ℂ) {I : List (Fin d)} {m : Fin d → ℕ}
    (hm_cnt : multisetCount I = m) (hm_pos : 1 ≤ ∑ i : Fin d, m i) :
    let α₂ := α₁.pow (β₂⁻¹)
    α₂.proj * (α₁.cpow (∑ i : Fin d, (m i : ℂ) * γ i) /
        (β₁ * β₂ * ∏ i : Fin d, ((m i).factorial : ℂ))) *
      (∑ k ∈ Finset.Icc 1 I.length,
        (descPochhammer ℂ (k - 1)).eval (β₂⁻¹ - 1) * (β₁⁻¹) ^ (k - 1) *
          ∑ s : setPartitionsFin I.length k,
            multisetPartFallingWeight (multisetPartOfSetPart I s) γ β₁) =
    α₂.proj * (α₁.cpow (∑ i : Fin d, (m i : ℂ) * γ i) /
        (β₁ * β₂ * ∏ i : Fin d, ((m i).factorial : ℂ))) *
      (descPochhammer ℂ ((∑ i : Fin d, m i) - 1)).eval
        ((β₁ * β₂)⁻¹ - 1 + β₁⁻¹ * ∑ i : Fin d, (m i : ℂ) * γ i) := by
  have hI_len : I.length = ∑ i : Fin d, m i := by
    rw [← list_sum_count_eq_length]; exact Finset.sum_congr rfl fun i _ ↦ congrFun hm_cnt i
  have hI_sum : (I.map γ).sum = ∑ i : Fin d, (m i : ℂ) * γ i := by
    rw [list_map_sum_eq_sum_count_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← multisetCount_apply, hm_cnt]
  dsimp only; congr 1; simp only [multisetPartFallingWeight_def]
  rw [sum_descPochhammer_mul_setPartitionsFin_eq I (hI_len ▸ hm_pos) γ (β₁⁻¹) (β₂⁻¹),
    hI_len, hI_sum, mul_inv]

/-- Faà di Bruno evaluation of the $m$-th normalized partial derivative of
$\mathbf{a} \mapsto \phi_1(\mathbf{a})^{1/\beta_2}$ at $\mathbf{0}$ as the partition sum. -/
theorem partialDerivTuple_cpow_twoTerm_eq_partition_sum {d : ℕ} {b β₁ β₂ : ℂ} {α₁ : LogSurface}
    {γ : Fin d → ℂ} {φ₁ : (Fin d → ℂ) → LogSurface} (hb : b ≠ 0) (hβ₁ : β₁ ≠ 0)
    (hα₁ : 1 + b * α₁.cpow β₁ = 0) (hφ₁ : AnalyticAt ℂ (fun a ↦ (φ₁ a).logVal) 0)
    (hφ₁0 : φ₁ 0 = α₁) (hzero₁ : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b β₁ a γ (φ₁ a) = 0)
    {I : List (Fin d)} {m : Fin d → ℕ} (hm_cnt : multisetCount I = m)
    (hm_pos : 1 ≤ ∑ i : Fin d, m i) :
    let α₂ := α₁.pow (β₂⁻¹)
    partialDerivTuple (fun a ↦ (φ₁ a).cpow (β₂⁻¹)) m 0 / (∏ i : Fin d, ((m i).factorial : ℂ)) =
      α₂.proj * (α₁.cpow (∑ i : Fin d, (m i : ℂ) * γ i) /
          (β₁ * β₂ * ∏ i : Fin d, ((m i).factorial : ℂ))) *
        ∑ k ∈ Finset.Icc 1 I.length,
          (descPochhammer ℂ (k - 1)).eval (β₂⁻¹ - 1) * (β₁⁻¹) ^ (k - 1) *
            ∑ s : setPartitionsFin I.length k,
              multisetPartFallingWeight (multisetPartOfSetPart I s) γ β₁ := by
  have hI_len : I.length = ∑ i : Fin d, m i := by
    rw [← list_sum_count_eq_length]; exact Finset.sum_congr rfl fun i _ ↦ congrFun hm_cnt i
  have hI_ne : I ≠ [] := List.length_pos_iff_ne_nil.mp (hI_len ▸ hm_pos)
  have hI_sum : (I.map γ).sum = ∑ i : Fin d, (m i : ℂ) * γ i := by
    rw [list_map_sum_eq_sum_count_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← multisetCount_apply, hm_cnt]
  have hraw : partialDerivMultiset (fun a ↦ (φ₁ a).cpow (β₂⁻¹)) I 0 =
      (α₁.pow (β₂⁻¹)).proj * α₁.cpow ((I.map γ).sum) * (β₁⁻¹ * β₂⁻¹) *
        ∑ k ∈ Finset.Icc 1 I.length,
          (descPochhammer ℂ (k - 1)).eval (β₂⁻¹ - 1) * (β₁⁻¹) ^ (k - 1) *
            ∑ s : setPartitionsFin I.length k,
              multisetPartFallingWeight (multisetPartOfSetPart I s) γ β₁ := by
    rw [partialDerivMultiset_cpow_comp hφ₁ hφ₁0 (β₂⁻¹) hI_ne, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1).symm
    have hih : (∑ s : setPartitionsFin I.length k,
          ∏ h : Fin k, partialDerivMultiset (fun a ↦ (φ₁ a).proj) (multisetPartOfSetPart I s h) 0) =
        ∑ s : setPartitionsFin I.length k,
          ∏ h : Fin k, twoTermMultisetFormula α₁ β₁ γ (multisetPartOfSetPart I s h) :=
      Finset.sum_congr rfl fun s _ ↦ Finset.prod_congr rfl fun h _ ↦
        partialDerivMultiset_twoTerm_implicit_zero_falling hb hβ₁ hα₁ hφ₁ hφ₁0 hzero₁
          (multisetPartOfSetPart_ne_nil I s h)
    rw [hih, sum_setPartitionsFin_twoTermMultisetFormula, ← Finset.sum_congr rfl
      (fun s _ ↦ (multisetPartFallingWeight_def (multisetPartOfSetPart I s) γ β₁).symm),
      show (descPochhammer ℂ k).eval (β₂⁻¹) =
        β₂⁻¹ * (descPochhammer ℂ (k - 1)).eval (β₂⁻¹ - 1) by
          conv_lhs => rw [hk_eq]; exact descPochhammer_succ_eval_eq_mul_sub_one (k - 1) (β₂⁻¹),
      show (β₁⁻¹) ^ k = β₁⁻¹ * (β₁⁻¹) ^ (k - 1) by conv_lhs => rw [hk_eq]; exact pow_succ' _ _]
    set S := ∑ s : setPartitionsFin I.length k,
      multisetPartFallingWeight (multisetPartOfSetPart I s) γ β₁
    have hcp : α₁.cpow (β₂⁻¹ - k) * α₁.proj ^ k = (α₁.pow (β₂⁻¹)).proj := by
      rw [cpow_sub_nat_mul_proj_pow, LogSurface.pow_proj]
    calc β₂⁻¹ * (descPochhammer ℂ (k - 1)).eval (β₂⁻¹ - 1) * α₁.cpow (β₂⁻¹ - k) *
          (α₁.proj ^ k * (β₁⁻¹ * (β₁⁻¹) ^ (k - 1)) * α₁.cpow ((I.map γ).sum) * S)
        = (α₁.cpow (β₂⁻¹ - k) * α₁.proj ^ k) * α₁.cpow ((I.map γ).sum) * (β₁⁻¹ * β₂⁻¹) *
            ((descPochhammer ℂ (k - 1)).eval (β₂⁻¹ - 1) * (β₁⁻¹) ^ (k - 1) * S) := by ring
      _ = (α₁.pow (β₂⁻¹)).proj * α₁.cpow ((I.map γ).sum) * (β₁⁻¹ * β₂⁻¹) *
            ((descPochhammer ℂ (k - 1)).eval (β₂⁻¹ - 1) * (β₁⁻¹) ^ (k - 1) * S) := by rw [hcp]
  dsimp only
  rw [partialDerivTuple_def, ← hm_cnt, ← partialDerivMultiset_def, hraw, hI_sum, hm_cnt, ← mul_inv]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Closed-form normalized partial derivative of the rescaled two-term implicit zero
$\phi_2(\mathbf{a}) = \phi(\mathbf{a}; \beta_2 \boldsymbol{\gamma}, b, \beta_2 \beta_1)$ at
$\alpha_2 = \alpha_1^{1/\beta_2}$. -/
theorem partialDerivTuple_twoTerm_scaled_eq {d : ℕ} {b β₁ β₂ : ℂ} {α₁ : LogSurface}
    {γ : Fin d → ℂ} {φ₂ : (Fin d → ℂ) → LogSurface} (hb : b ≠ 0) (hβ₁ : β₁ ≠ 0)
    (hβ₂ : β₂ ≠ 0) (hα₁ : 1 + b * α₁.cpow β₁ = 0)
    (hφ₂ : AnalyticAt ℂ (fun a ↦ (φ₂ a).logVal) 0) (hφ₂0 : φ₂ 0 = α₁.pow (β₂⁻¹))
    (hzero₂ : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b (β₂ * β₁) a (β₂ • γ) (φ₂ a) = 0)
    {m : Fin d → ℕ} (hm_pos : 1 ≤ ∑ i : Fin d, m i) :
    let α₂ := α₁.pow (β₂⁻¹)
    partialDerivTuple (fun a ↦ (φ₂ a).proj) m 0 / (∏ i : Fin d, ((m i).factorial : ℂ)) =
      α₂.proj * (α₁.cpow (∑ i : Fin d, (m i : ℂ) * γ i) /
          (β₁ * β₂ * ∏ i : Fin d, ((m i).factorial : ℂ))) *
        (descPochhammer ℂ ((∑ i : Fin d, m i) - 1)).eval
          ((β₁ * β₂)⁻¹ - 1 + β₁⁻¹ * ∑ i : Fin d, (m i : ℂ) * γ i) := by
  have hmain₂ := partialDerivTuple_twoTerm_implicit_zero_falling hb (mul_ne_zero hβ₂ hβ₁)
    (twoTermBaseSurface_pow_inv_eq_zero α₁ hβ₂ hα₁) hφ₂ hφ₂0 hzero₂ hm_pos
  have hsmul_sum : (∑ i : Fin d, (m i : ℂ) * (β₂ • γ) i) =
      β₂ * ∑ i : Fin d, (m i : ℂ) * γ i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  dsimp only
  rw [hmain₂, hsmul_sum, LogSurface.pow_cpow, ← mul_assoc β₂⁻¹, inv_mul_cancel₀ hβ₂, one_mul,
    mul_inv, mul_comm β₂⁻¹ β₁⁻¹, mul_assoc β₁⁻¹, ← mul_assoc β₂⁻¹, inv_mul_cancel₀ hβ₂, one_mul,
    ← mul_inv]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Transformation rule for all multi-index partial derivatives.** -/
theorem partialDerivTuple_twoTerm_transform {d : ℕ} {b β₁ β₂ : ℂ} {α₁ : LogSurface}
    {γ : Fin d → ℂ} {φ₁ φ₂ : (Fin d → ℂ) → LogSurface} (hb : b ≠ 0) (hβ₁ : β₁ ≠ 0)
    (hβ₂ : β₂ ≠ 0) (hα₁ : 1 + b * α₁.cpow β₁ = 0)
    (hφ₁ : AnalyticAt ℂ (fun a ↦ (φ₁ a).logVal) 0) (hφ₁0 : φ₁ 0 = α₁)
    (hzero₁ : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b β₁ a γ (φ₁ a) = 0)
    (hφ₂ : AnalyticAt ℂ (fun a ↦ (φ₂ a).logVal) 0) (hφ₂0 : φ₂ 0 = α₁.pow (β₂⁻¹))
    (hzero₂ : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b (β₂ * β₁) a (β₂ • γ) (φ₂ a) = 0)
    (m : Fin d → ℕ) :
    partialDerivTuple (fun a ↦ (φ₁ a).cpow (β₂⁻¹)) m 0 =
      partialDerivTuple (fun a ↦ (φ₂ a).proj) m 0 := by
  by_cases hm0 : ∑ i : Fin d, m i = 0
  · obtain rfl : m = 0 := funext fun i ↦ Finset.sum_eq_zero_iff.mp hm0 i (Finset.mem_univ i)
    rw [partialDerivTuple_def, partialDerivTuple_def, partialDerivVec_zero, partialDerivVec_zero,
      hφ₁0, hφ₂0, LogSurface.pow_proj]
  · have hm_pos : 1 ≤ ∑ i : Fin d, m i := Nat.pos_of_ne_zero hm0
    have hfac_ne : (∏ i : Fin d, ((m i).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m i))
    refine (div_left_inj₀ hfac_ne).mp ?_
    rw [partialDerivTuple_cpow_twoTerm_eq_partition_sum hb hβ₁ hα₁ hφ₁ hφ₁0 hzero₁
          (multisetCount_sortedMultiIndexList m) hm_pos,
        twoTerm_transform_partition_sum_eq α₁ γ β₁ β₂
          (multisetCount_sortedMultiIndexList m) hm_pos,
        ← partialDerivTuple_twoTerm_scaled_eq hb hβ₁ hβ₂ hα₁ hφ₂ hφ₂0 hzero₂ hm_pos]

/-- **Transformation rule for all multivariate Taylor coefficients.** -/
theorem holomorphicTaylorCoeff_twoTerm_transform {d : ℕ} {b β₁ β₂ : ℂ} {α₁ : LogSurface}
    {γ : Fin d → ℂ} {φ₁ φ₂ : (Fin d → ℂ) → LogSurface} (hb : b ≠ 0) (hβ₁ : β₁ ≠ 0)
    (hβ₂ : β₂ ≠ 0) (hα₁ : 1 + b * α₁.cpow β₁ = 0)
    (hφ₁ : AnalyticAt ℂ (fun a ↦ (φ₁ a).logVal) 0) (hφ₁0 : φ₁ 0 = α₁)
    (hzero₁ : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b β₁ a γ (φ₁ a) = 0)
    (hφ₂ : AnalyticAt ℂ (fun a ↦ (φ₂ a).logVal) 0) (hφ₂0 : φ₂ 0 = α₁.pow (β₂⁻¹))
    (hzero₂ : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b (β₂ * β₁) a (β₂ • γ) (φ₂ a) = 0)
    (m : Fin d → ℕ) :
    Complex.holomorphicTaylorCoeff (fun a ↦ (φ₁ a).cpow (β₂⁻¹)) 0 m =
      Complex.holomorphicTaylorCoeff (fun a ↦ (φ₂ a).proj) 0 m := by
  have hp := partialDerivTuple_twoTerm_transform hb hβ₁ hβ₂ hα₁ hφ₁ hφ₁0 hzero₁ hφ₂ hφ₂0 hzero₂ m
  rw [partialDerivTuple_def, partialDerivTuple_def,
    partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff
      (analyticAt_cpow_of_analyticAt_logVal hφ₁ (β₂⁻¹)) m,
    partialDerivVec_eq_factorial_smul_holomorphicTaylorCoeff
      (analyticAt_proj_of_analyticAt_logVal hφ₂) m, smul_eq_mul, smul_eq_mul] at hp
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (MultiIndex.factorial_pos m).ne') hp

/-- **Local analytic germ transformation rule on $\mathbb{C}$.** -/
theorem eventuallyEq_cpow_twoTerm_transform {d : ℕ} {b β₁ β₂ : ℂ} {α₁ : LogSurface}
    {γ : Fin d → ℂ} {φ₁ φ₂ : (Fin d → ℂ) → LogSurface} (hb : b ≠ 0) (hβ₁ : β₁ ≠ 0)
    (hβ₂ : β₂ ≠ 0) (hα₁ : 1 + b * α₁.cpow β₁ = 0)
    (hφ₁ : AnalyticAt ℂ (fun a ↦ (φ₁ a).logVal) 0) (hφ₁0 : φ₁ 0 = α₁)
    (hzero₁ : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b β₁ a γ (φ₁ a) = 0)
    (hφ₂ : AnalyticAt ℂ (fun a ↦ (φ₂ a).logVal) 0) (hφ₂0 : φ₂ 0 = α₁.pow (β₂⁻¹))
    (hzero₂ : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b (β₂ * β₁) a (β₂ • γ) (φ₂ a) = 0) :
    (fun a ↦ (φ₁ a).cpow (β₂⁻¹)) =ᶠ[𝓝 0] (fun a ↦ (φ₂ a).proj) := by
  obtain ⟨r₁, hr₁, hb₁⟩ :=
    (analyticAt_cpow_of_analyticAt_logVal hφ₁ (β₂⁻¹)).exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hb₂⟩ := (analyticAt_proj_of_analyticAt_logVal hφ₂).exists_ball_analyticOnNhd
  let r : ℝ := min r₁ r₂ / 2
  have hr : 0 < r := half_pos (lt_min hr₁ hr₂)
  have hsub : ∀ {s : ℝ} (_ : r < s),
      (Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : ℂ) r) ⊆
        Metric.ball (0 : Fin d → ℂ) s := fun {s} hrs z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (hr.trans hrs)]; intro j
    have hzj : ‖z j‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz j trivial
    exact hzj.trans_lt hrs
  filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℂ) hr] with z hz
  have hz_pi : z ∈ Set.univ.pi fun j : Fin d ↦ Metric.ball ((0 : Fin d → ℂ) j) r :=
    fun j _ ↦ by rw [Metric.mem_ball] at hz ⊢; exact (dist_le_pi_dist z 0 j).trans_lt hz
  have hs₁ := Complex.hasSum_holomorphicTaylorCoeff Metric.isOpen_ball hb₁.differentiableOn
    (fun _ ↦ hr) (hsub (lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_left _ _))) hz_pi
  have hs₂ := Complex.hasSum_holomorphicTaylorCoeff Metric.isOpen_ball hb₂.differentiableOn
    (fun _ ↦ hr) (hsub (lt_of_lt_of_le (half_lt_self (lt_min hr₁ hr₂)) (min_le_right _ _))) hz_pi
  refine hs₁.unique (hs₂.congr_fun fun m ↦ congrArg ((∏ j, (z j - 0) ^ m j) • ·)
    (holomorphicTaylorCoeff_twoTerm_transform hb hβ₁ hβ₂ hα₁ hφ₁ hφ₁0 hzero₁ hφ₂ hφ₂0 hzero₂ m))

/-- **Local analytic germ transformation rule on `LogSurface`.** -/
theorem eventuallyEq_pow_twoTerm_transform {d : ℕ} {b β₁ β₂ : ℂ} {α₁ : LogSurface}
    {γ : Fin d → ℂ} {φ₁ φ₂ : (Fin d → ℂ) → LogSurface} (hb : b ≠ 0) (hβ₁ : β₁ ≠ 0)
    (hβ₂ : β₂ ≠ 0) (hα₁ : 1 + b * α₁.cpow β₁ = 0)
    (hφ₁ : AnalyticAt ℂ (fun a ↦ (φ₁ a).logVal) 0) (hφ₁0 : φ₁ 0 = α₁)
    (hzero₁ : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b β₁ a γ (φ₁ a) = 0)
    (hφ₂ : AnalyticAt ℂ (fun a ↦ (φ₂ a).logVal) 0) (hφ₂0 : φ₂ 0 = α₁.pow (β₂⁻¹))
    (hzero₂ : ∀ᶠ a in 𝓝 0, twoTermPerturbedFun b (β₂ * β₁) a (β₂ • γ) (φ₂ a) = 0) :
    (fun a ↦ (φ₁ a).pow (β₂⁻¹)) =ᶠ[𝓝 0] φ₂ := by
  have hev_proj := eventuallyEq_cpow_twoTerm_transform hb hβ₁ hβ₂ hα₁ hφ₁ hφ₁0 hzero₁
    hφ₂ hφ₂0 hzero₂
  have hcont : ContinuousAt (fun a ↦ ((φ₁ a).pow (β₂⁻¹)).logVal - (φ₂ a).logVal) 0 := by
    have h1 : ContinuousAt (fun a ↦ ((φ₁ a).pow (β₂⁻¹)).logVal) 0 := by
      simp only [LogSurface.pow_logVal]; exact continuousAt_const.mul hφ₁.continuousAt
    exact h1.sub hφ₂.continuousAt
  have hlt : ∀ᶠ a in 𝓝 (0 : Fin d → ℂ),
      ‖((φ₁ a).pow (β₂⁻¹)).logVal - (φ₂ a).logVal‖ < Real.pi := by
    have hb0 : Metric.ball (0 : ℂ) Real.pi ∈ 𝓝 (((φ₁ 0).pow (β₂⁻¹)).logVal - (φ₂ 0).logVal) := by
      rw [show ((φ₁ 0).pow (β₂⁻¹)).logVal - (φ₂ 0).logVal = 0 by simp [hφ₁0, hφ₂0]]
      exact Metric.ball_mem_nhds 0 Real.pi_pos
    simpa only [Metric.mem_ball, dist_zero_right] using hcont.eventually hb0
  filter_upwards [hev_proj, hlt] with a hproj hnorm
  apply LogSurface.logVal_injective
  let δ := ((φ₁ a).pow (β₂⁻¹)).logVal - (φ₂ a).logVal
  have him : |δ.im| < Real.pi := (Complex.abs_im_le_norm δ).trans_lt hnorm
  have hexp_δ : Complex.exp δ = 1 := by
    rw [Complex.exp_sub, ← ((φ₁ a).pow (β₂⁻¹)).proj_eq_exp_logVal, ← (φ₂ a).proj_eq_exp_logVal,
      LogSurface.pow_proj, hproj, div_self (φ₂ a).proj_ne_zero]
  exact sub_eq_zero.mp ((Complex.log_exp (abs_lt.mp him).1 (abs_lt.mp him).2.le).symm.trans
    (by rw [hexp_δ, Complex.log_one]))

/-- Concrete non-vacuity witness on the non-principal sheet $n = 1$ of `LogSurface` in dimension
$d = 2$ with non-integer exponents $\beta_1 = 1/2$, $\beta_2 = 2/3$, and
$\boldsymbol{\gamma} = (1/5, 1/7)$. -/
theorem twoTerm_transform_sheet_one_witness :
    let α₁ : LogSurface := ⟨1, 0, 1, one_pos, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
    let β₁ : ℂ := 1 / 2
    let β₂ : ℂ := 2 / 3
    let γ : Fin 2 → ℂ := ![1 / 5, 1 / 7]
    α₁.n = 1 ∧
    ∃ (U₁ U₂ : Set (Fin 2 → ℂ)) (φ₁ φ₂ : (Fin 2 → ℂ) → LogSurface),
      IsOpen U₁ ∧ (0 : Fin 2 → ℂ) ∈ U₁ ∧ AnalyticOnNhd ℂ (fun a ↦ (φ₁ a).logVal) U₁ ∧
      IsOpen U₂ ∧ (0 : Fin 2 → ℂ) ∈ U₂ ∧ AnalyticOnNhd ℂ (fun a ↦ (φ₂ a).logVal) U₂ ∧
      φ₁ 0 = α₁ ∧ φ₂ 0 = α₁.pow (β₂⁻¹) ∧
      (∀ a ∈ U₁, twoTermPerturbedFun 1 β₁ a γ (φ₁ a) = 0) ∧
      (∀ a ∈ U₂, twoTermPerturbedFun 1 (β₂ * β₁) a (β₂ • γ) (φ₂ a) = 0) ∧
      (∀ m : Fin 2 → ℕ,
        Complex.holomorphicTaylorCoeff (fun a ↦ (φ₁ a).cpow (β₂⁻¹)) 0 m =
          Complex.holomorphicTaylorCoeff (fun a ↦ (φ₂ a).proj) 0 m) ∧
      ((fun a ↦ (φ₁ a).pow (β₂⁻¹)) =ᶠ[𝓝 0] φ₂) := by
  let α₁ : LogSurface := ⟨1, 0, 1, one_pos, neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  let β₁ : ℂ := 1 / 2; let β₂ : ℂ := 2 / 3; let γ : Fin 2 → ℂ := ![1 / 5, 1 / 7]
  have hb : (1 : ℂ) ≠ 0 := one_ne_zero
  have hβ₁ : β₁ ≠ 0 := by norm_num [β₁]
  have hβ₂ : β₂ ≠ 0 := by norm_num [β₂]
  have hα₁ : 1 + (1 : ℂ) * α₁.cpow β₁ = 0 := by
    rw [one_mul, α₁.cpow_def, α₁.logVal_def]
    dsimp only [α₁, β₁]; simp only [Int.cast_one, Complex.ofReal_zero, zero_add]
    rw [show (1 / 2 : ℂ) * ((Real.log 1 : ℂ) + Complex.I * (2 * Real.pi * 1)) =
        Real.pi * Complex.I by simp [Real.log_one]; ring, Complex.exp_pi_mul_I]
    ring
  obtain ⟨U₁, φ₁, hU₁, h0U₁, hφ₁_an, hφ₁0, hz₁⟩ := exists_twoTerm_implicit_zero α₁ γ hb hβ₁ hα₁
  obtain ⟨U₂, φ₂, hU₂, h0U₂, hφ₂_an, hφ₂0, hz₂⟩ :=
    exists_twoTerm_implicit_zero (α₁.pow (β₂⁻¹)) (β₂ • γ) hb (mul_ne_zero hβ₂ hβ₁)
      (twoTermBaseSurface_pow_inv_eq_zero α₁ hβ₂ hα₁)
  have hφ₁ := hφ₁_an 0 h0U₁; have hφ₂ := hφ₂_an 0 h0U₂
  have hev₁ := Filter.eventually_of_mem (hU₁.mem_nhds h0U₁) hz₁
  have hev₂ := Filter.eventually_of_mem (hU₂.mem_nhds h0U₂) hz₂
  exact ⟨rfl, U₁, U₂, φ₁, φ₂, hU₁, h0U₁, hφ₁_an, hU₂, h0U₂, hφ₂_an, hφ₁0, hφ₂0, hz₁, hz₂,
    holomorphicTaylorCoeff_twoTerm_transform hb hβ₁ hβ₂ hα₁ hφ₁ hφ₁0 hev₁ hφ₂ hφ₂0 hev₂,
    eventuallyEq_pow_twoTerm_transform hb hβ₁ hβ₂ hα₁ hφ₁ hφ₁0 hev₁ hφ₂ hφ₂0 hev₂⟩

/-- Counterexample showing that retaining `arrayPermCount` inside the sum over all ordered
arrays `v : MultiIndexDecompArray k m` overcounts relative to the `setPartitionsFin` sum on
$d = 1$, $m = (3)$, $k = 2$, $\beta_1 = 1$, $\beta_2 = 1/2$, $\gamma = (1)$. -/
theorem m_coeff_line_752_perm_overcount_counterexample :
    let d := 1
    let k := 2
    let m : Fin d → ℕ := fun _ ↦ 3
    let I : List (Fin d) := [0, 0, 0]
    let β₁ : ℂ := 1
    let β₂ : ℂ := 1 / 2
    let γ : Fin d → ℂ := fun _ ↦ 1
    β₁⁻¹ ^ k * Ring.choose (β₂⁻¹) k *
        ∑ v : MultiIndexDecompArray k m,
          (arrayPermCount v.1 : ℂ) *
            (∏ i : Fin d, (Nat.multinomial Finset.univ (fun j : Fin k ↦ v.1 j i) : ℂ)) *
            (∏ j : Fin k, twoTermFallingWeight (v.1 j) γ β₁) ≠
      (β₁ * β₂)⁻¹ * (descPochhammer ℂ (k - 1)).eval (β₂⁻¹ - 1) * (β₁⁻¹) ^ (k - 1) *
        ∑ s : setPartitionsFin I.length k,
          multisetPartFallingWeight (multisetPartOfSetPart I s) γ β₁ := by
  intro d k m I β₁ β₂ γ
  let eV : MultiIndexDecompArray 2 (fun _ : Fin 1 ↦ 3) ≃ Bool :=
    { toFun := fun v ↦ decide (v.1 0 0 = 1)
      invFun := fun b ↦
        ⟨fun j _ ↦ if b then (if j = 0 then 1 else 2) else (if j = 0 then 2 else 1),
          ⟨fun j ↦ by fin_cases j <;> cases b <;> simp,
           fun i ↦ by
             have hi0 : i = 0 := Subsingleton.elim i 0
             subst hi0; cases b <;> simp [Fin.sum_univ_two]⟩⟩
      left_inv := fun v ↦ by
        apply Subtype.ext; funext j i
        have hi0 : i = 0 := Subsingleton.elim i 0
        subst hi0
        have h0 : 1 ≤ v.1 0 0 := by simpa using v.2.1 0
        have h1 : 1 ≤ v.1 1 0 := by simpa using v.2.1 1
        have hs : v.1 0 0 + v.1 1 0 = 3 := by simpa [Fin.sum_univ_two] using v.2.2 0
        fin_cases j <;> by_cases hv : v.1 0 0 = 1 <;> simp [hv] <;> omega
      right_inv := fun b ↦ by cases b <;> simp }
  have hv_card : Fintype.card (MultiIndexDecompArray 2 (fun _ : Fin 1 ↦ 3)) = 2 := by
    rw [Fintype.card_congr eV, Fintype.card_bool]
  let mkPart (p0 p1 : Finset ℕ) (hne0 : p0.Nonempty) (hne1 : p1.Nonempty)
      (hdisj : Disjoint p0 p1) (hbi : p0 ∪ p1 = Finset.range 3)
      (hmin : p0.min' hne0 < p1.min' hne1) : setPartitionsFin 3 2 :=
    { parts := fun i ↦ if i = 0 then p0 else p1
      nonempty := fun i ↦ by fin_cases i <;> simp [hne0, hne1]
      pairwiseDisjoint := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hdisj
        · exact hdisj.symm
        · exact absurd rfl hij
      biUnion_eq := by simpa [Fin.univ_succ, Fin.sum_univ_two] using hbi
      min_strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij.ne
        · exact hmin
        · exact absurd hij (by decide)
        · exact absurd rfl hij.ne }
  let eS : setPartitionsFin ([0, 0, 0] : List (Fin 1)).length 2 ≃ Fin 3 :=
    { toFun := fun s ↦ if 1 ∈ s.parts 0 then 1 else if 2 ∈ s.parts 0 then 2 else 0
      invFun := fun i ↦ match i with
        | 0 => mkPart {0} {1, 2} ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide)
        | 1 => mkPart {0, 1} {2} ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
        | 2 => mkPart {0, 2} {1} ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) (by decide)
      left_inv := fun s ↦ by
        have h0_mem : 0 ∈ Finset.range 3 := by decide
        have hbi : s.parts 0 ∪ s.parts 1 = Finset.range 3 := by
          have := s.biUnion_eq; simpa [Fin.univ_succ] using this
        have hdisj : Disjoint (s.parts 0) (s.parts 1) :=
          s.pairwiseDisjoint (by decide : (0 : Fin 2) ≠ 1)
        have h0_in_0 : 0 ∈ s.parts 0 := by
          have hm : (s.parts 0).min' (s.nonempty 0) < (s.parts 1).min' (s.nonempty 1) :=
            s.min_strictMono (by decide)
          have h0u : 0 ∈ s.parts 0 ∪ s.parts 1 := hbi.symm ▸ h0_mem
          rcases Finset.mem_union.mp h0u with h0 | h1
          · exact h0
          · have hmin1 : (s.parts 1).min' (s.nonempty 1) ≤ 0 := Finset.min'_le _ _ h1
            omega
        have h1u : 1 ∈ s.parts 0 ∪ s.parts 1 := hbi.symm ▸ (by decide : 1 ∈ Finset.range 3)
        have h2u : 2 ∈ s.parts 0 ∪ s.parts 1 := hbi.symm ▸ (by decide : 2 ∈ Finset.range 3)
        have hne_both : ¬(1 ∈ s.parts 0 ∧ 2 ∈ s.parts 0) := by
          rintro ⟨h1, h2⟩
          obtain ⟨z, hz⟩ := s.nonempty 1
          have hz_lt : z < 3 := Finset.mem_range.mp (s.subset 1 hz)
          have hzd : z ∉ s.parts 0 := Finset.disjoint_left.mp hdisj.symm hz
          interval_cases z <;> contradiction
        have hx3 : ∀ {x : ℕ}, x ∈ Finset.range 3 → x = 0 ∨ x = 1 ∨ x = 2 := fun hx ↦ by
          have := Finset.mem_range.mp hx; omega
        rw [OrderedSetPartition.ext_iff]; funext i; fin_cases i
        · by_cases h1 : 1 ∈ s.parts 0 <;> by_cases h2 : 2 ∈ s.parts 0
          · exact absurd ⟨h1, h2⟩ hne_both
          · simp only [h1, ↓reduceIte, mkPart]
            change ({0, 1} : Finset ℕ) = s.parts 0; ext x; constructor
            · intro hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact h0_in_0
              · rw [Finset.mem_singleton.mp hx']; exact h1
            · intro hx; rcases hx3 (s.subset 0 hx) with rfl | rfl | rfl
              · simp
              · simp
              · exact absurd hx h2
          · simp only [h1, h2, ↓reduceIte, mkPart]
            change ({0, 2} : Finset ℕ) = s.parts 0; ext x; constructor
            · intro hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact h0_in_0
              · rw [Finset.mem_singleton.mp hx']; exact h2
            · intro hx; rcases hx3 (s.subset 0 hx) with rfl | rfl | rfl
              · simp
              · exact absurd hx h1
              · simp
          · simp only [h1, h2, ↓reduceIte, mkPart]
            change ({0} : Finset ℕ) = s.parts 0; ext x; constructor
            · intro hx; rw [Finset.mem_singleton.mp hx]; exact h0_in_0
            · intro hx; rcases hx3 (s.subset 0 hx) with rfl | rfl | rfl
              · simp
              · exact absurd hx h1
              · exact absurd hx h2
        · by_cases h1 : 1 ∈ s.parts 0 <;> by_cases h2 : 2 ∈ s.parts 0
          · exact absurd ⟨h1, h2⟩ hne_both
          · simp only [h1, ↓reduceIte, mkPart]
            change ({2} : Finset ℕ) = s.parts 1; ext x; constructor
            · intro hx; rw [Finset.mem_singleton.mp hx]
              exact (Finset.mem_union.mp h2u).resolve_left h2
            · intro hx; rcases hx3 (s.subset 1 hx) with rfl | rfl | rfl
              · exact absurd hx (Finset.disjoint_left.mp hdisj h0_in_0)
              · exact absurd hx (Finset.disjoint_left.mp hdisj h1)
              · simp
          · simp only [h1, h2, ↓reduceIte, mkPart]
            change ({1} : Finset ℕ) = s.parts 1; ext x; constructor
            · intro hx; rw [Finset.mem_singleton.mp hx]
              exact (Finset.mem_union.mp h1u).resolve_left h1
            · intro hx; rcases hx3 (s.subset 1 hx) with rfl | rfl | rfl
              · exact absurd hx (Finset.disjoint_left.mp hdisj h0_in_0)
              · simp
              · exact absurd hx (Finset.disjoint_left.mp hdisj h2)
          · simp only [h1, h2, ↓reduceIte, mkPart]
            change ({1, 2} : Finset ℕ) = s.parts 1; ext x; constructor
            · intro hx; rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact (Finset.mem_union.mp h1u).resolve_left h1
              · rw [Finset.mem_singleton.mp hx']; exact (Finset.mem_union.mp h2u).resolve_left h2
            · intro hx; rcases hx3 (s.subset 1 hx) with rfl | rfl | rfl
              · exact absurd hx (Finset.disjoint_left.mp hdisj h0_in_0)
              · simp
              · simp
      right_inv := fun i ↦ by fin_cases i <;> decide }
  have hs_card : Fintype.card (setPartitionsFin ([0, 0, 0] : List (Fin 1)).length 2) = 3 := by
    rw [Fintype.card_congr eS, Fintype.card_fin]
  have hv_eval :
      ∀ v : MultiIndexDecompArray 2 (fun _ : Fin 1 ↦ 3),
        (arrayPermCount v.1 : ℂ) *
            (∏ i : Fin 1, (Nat.multinomial Finset.univ (fun j : Fin 2 ↦ v.1 j i) : ℂ)) *
            (∏ j : Fin 2, twoTermFallingWeight (v.1 j) (fun _ ↦ 1) 1) = 12 := by
    intro v
    have hv_cases : (v.1 0 0 = 1 ∧ v.1 1 0 = 2) ∨ (v.1 0 0 = 2 ∧ v.1 1 0 = 1) := by
      have h0 : 1 ≤ v.1 0 0 := by simpa using v.2.1 0
      have h1 : 1 ≤ v.1 1 0 := by simpa using v.2.1 1
      have hs : v.1 0 0 + v.1 1 0 = 3 := by simpa [Fin.sum_univ_two] using v.2.2 0
      omega
    have hperm_of : ∀ (a b : ℕ), a ≠ b → v.1 0 0 = a → v.1 1 0 = b → arrayPermCount v.1 = 2 := by
      intro a b hab ha hb
      have hv01 : v.1 0 ≠ v.1 1 := fun heq ↦ hab (by rw [← ha, ← hb]; exact congrFun heq 0)
      have himg : Finset.univ.image v.1 = {v.1 0, v.1 1} := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> [exact Or.inl hj.symm; exact Or.inr hj.symm],
          fun h ↦ by rcases h with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
      have hc0 : #{j : Fin 2 | v.1 j = v.1 0} = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, fun j hj ↦ ?_⟩⟩
        fin_cases j
        · rfl
        · exact absurd (Finset.mem_filter.mp hj).2.symm hv01
      have hc1 : #{j : Fin 2 | v.1 j = v.1 1} = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, fun j hj ↦ ?_⟩⟩
        fin_cases j
        · exact absurd (Finset.mem_filter.mp hj).2 hv01
        · rfl
      rw [arrayPermCount_def, himg, Finset.prod_pair hv01, hc0, hc1]; norm_num
    have hmult_of : ∀ (a b : ℕ), (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) →
        v.1 0 0 = a → v.1 1 0 = b →
        Nat.multinomial Finset.univ (fun j : Fin 2 ↦ v.1 j 0) = 3 := by
      intro a b hab ha hb
      have hspec := Nat.multinomial_spec Finset.univ (fun j : Fin 2 ↦ v.1 j 0)
      rw [Fin.sum_univ_two, Fin.prod_univ_two, ha, hb] at hspec
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at hspec <;> omega
    rcases hv_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hperm : arrayPermCount v.1 = 2 := hperm_of 1 2 (by omega) h0 h1
      have hmult : Nat.multinomial Finset.univ (fun j : Fin 2 ↦ v.1 j 0) = 3 :=
        hmult_of 1 2 (Or.inl ⟨rfl, rfl⟩) h0 h1
      have hprod1 : (∏ i : Fin 1,
          (Nat.multinomial Finset.univ (fun j : Fin 2 ↦ v.1 j i) : ℂ)) = 3 := by
        rw [Fin.prod_univ_one, hmult]; norm_num
      have hw : ∏ j : Fin 2, twoTermFallingWeight (v.1 j) (fun _ ↦ (1 : ℂ)) 1 = 2 := by
        rw [Fin.prod_univ_two, twoTermFallingWeight_def, twoTermFallingWeight_def]
        simp [h0, h1, descPochhammer_one]
      rw [hperm, hprod1, hw]; norm_num
    · have hperm : arrayPermCount v.1 = 2 := hperm_of 2 1 (by omega) h0 h1
      have hmult : Nat.multinomial Finset.univ (fun j : Fin 2 ↦ v.1 j 0) = 3 :=
        hmult_of 2 1 (Or.inr ⟨rfl, rfl⟩) h0 h1
      have hprod1 : (∏ i : Fin 1,
          (Nat.multinomial Finset.univ (fun j : Fin 2 ↦ v.1 j i) : ℂ)) = 3 := by
        rw [Fin.prod_univ_one, hmult]; norm_num
      have hw : ∏ j : Fin 2, twoTermFallingWeight (v.1 j) (fun _ ↦ (1 : ℂ)) 1 = 2 := by
        rw [Fin.prod_univ_two, twoTermFallingWeight_def, twoTermFallingWeight_def]
        simp [h0, h1, descPochhammer_one]
      rw [hperm, hprod1, hw]; norm_num
  have hs_eval : ∀ s : setPartitionsFin ([0, 0, 0] : List (Fin 1)).length 2,
      multisetPartFallingWeight (multisetPartOfSetPart [0, 0, 0] s) (fun _ ↦ 1) 1 = 2 := by
    intro s
    have hsum : (s.parts 0).card + (s.parts 1).card = 3 := by
      have := s.sum_card_parts; simpa [Fin.sum_univ_two] using this
    have h0pos : 1 ≤ (s.parts 0).card := (s.nonempty 0).card_pos
    have h1pos : 1 ≤ (s.parts 1).card := (s.nonempty 1).card_pos
    have hm_len : ∀ h : Fin 2, ((multisetPartOfSetPart [0, 0, 0] s h).map
        (fun _ : Fin 1 ↦ (1 : ℂ))).sum =
        ((multisetPartOfSetPart [0, 0, 0] s h).length : ℂ) := fun _ ↦ by simp
    rw [multisetPartFallingWeight_def, Fin.prod_univ_two, hm_len 0, hm_len 1,
      length_multisetPartOfSetPart, length_multisetPartOfSetPart]
    simp only [inv_one, sub_self, zero_add, one_mul]
    have hcases : ((s.parts 0).card = 1 ∧ (s.parts 1).card = 2) ∨
        ((s.parts 0).card = 2 ∧ (s.parts 1).card = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1, descPochhammer_one]
  have hlhs_sum : (∑ v : MultiIndexDecompArray 2 (fun _ : Fin 1 ↦ 3),
      (arrayPermCount v.1 : ℂ) *
        (∏ i : Fin 1, (Nat.multinomial Finset.univ (fun j : Fin 2 ↦ v.1 j i) : ℂ)) *
        (∏ j : Fin 2, twoTermFallingWeight (v.1 j) (fun _ ↦ 1) 1)) = 24 := by
    rw [Finset.sum_congr rfl fun v _ ↦ hv_eval v, Finset.sum_const, Finset.card_univ, hv_card]
    norm_num
  have hrhs_sum : (∑ s : setPartitionsFin ([0, 0, 0] : List (Fin 1)).length 2,
      multisetPartFallingWeight (multisetPartOfSetPart [0, 0, 0] s) (fun _ ↦ 1) 1) = 6 := by
    rw [Finset.sum_congr rfl fun s _ ↦ hs_eval s, Finset.sum_const, Finset.card_univ, hs_card]
    norm_num
  dsimp only [d, k, m, I, β₁, β₂, γ]
  rw [hlhs_sum, hrhs_sum]
  have hch : Ring.choose ((1 / 2 : ℂ)⁻¹) 2 = 1 := by
    rw [show (1 / 2 : ℂ)⁻¹ = (2 : ℂ) by norm_num, Ring.choose_eq_smul]
    simp only [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X]
    norm_num
  rw [hch]
  norm_num [descPochhammer_one]

/-- Counterexample showing that omitting the $\beta_1^{-1}$ factor in front of
$\sum_{i \in I} \gamma_i$ inside `descPochhammer` produces an unequal expression at $d = 1$,
$I = [0, 0]$, $k = 1$, $\beta_1 = 2$, $\gamma = (1)$. -/
theorem t_nu_line_764_omitted_inv_counterexample :
    let d := 1
    let k := 1
    let I : List (Fin d) := [0, 0]
    let β₁ : ℂ := 2
    let γ : Fin d → ℂ := fun _ ↦ 1
    (β₁⁻¹) ^ (k - 1) *
        ∑ s : setPartitionsFin I.length k,
          multisetPartFallingWeight (multisetPartOfSetPart I s) γ β₁ ≠
      ((k - 1).factorial : ℂ)⁻¹ *
        ∑ r ∈ Finset.range k,
          (-1 : ℂ) ^ (k - 1 - r) * ((k - 1).choose r : ℂ) *
            (descPochhammer ℂ (I.length - 1)).eval
              (((r : ℂ) + 1) * β₁⁻¹ - 1 + (I.map γ).sum) := by
  intro d k I β₁ γ
  let hs0 : setPartitionsFin ([0, 0] : List (Fin 1)).length 1 :=
    { parts := fun _ ↦ Finset.range 2
      nonempty := fun _ ↦ ⟨0, by simp⟩
      pairwiseDisjoint := fun i j hij ↦ absurd (Subsingleton.elim i j) hij
      biUnion_eq := by simp
      min_strictMono := fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne }
  have hs_uniq : Unique (setPartitionsFin ([0, 0] : List (Fin 1)).length 1) := by
    refine ⟨⟨hs0⟩, fun s ↦ ?_⟩
    ext i x
    rw [Subsingleton.elim i 0]
    have hbi := Finset.ext_iff.mp s.biUnion_eq x
    simpa [hs0] using hbi
  have hlhs : (β₁⁻¹) ^ (k - 1) *
      ∑ s : setPartitionsFin I.length k,
        multisetPartFallingWeight (multisetPartOfSetPart I s) γ β₁ = 1 / 2 := by
    dsimp only [d, k, I, β₁, γ]
    rw [Fintype.sum_unique, multisetPartFallingWeight_def, Fin.prod_univ_one]
    have hlen : (multisetPartOfSetPart ([0, 0] : List (Fin 1))
        (default : setPartitionsFin 2 1) 0).length = 2 := by
      rw [length_multisetPartOfSetPart]
      have hbi := (default : setPartitionsFin 2 1).biUnion_eq
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.singleton_biUnion] at hbi
      rw [hbi]; simp
    have hm : ((multisetPartOfSetPart ([0, 0] : List (Fin 1))
        (default : setPartitionsFin 2 1) 0).map (fun _ : Fin 1 ↦ (1 : ℂ))).sum = 2 := by
      simp [hlen]; norm_num
    rw [hlen, hm, show (2 - 1 : ℕ) = 1 from rfl, descPochhammer_one, Polynomial.eval_X]
    norm_num
  have hrhs : ((k - 1).factorial : ℂ)⁻¹ *
      ∑ r ∈ Finset.range k,
        (-1 : ℂ) ^ (k - 1 - r) * ((k - 1).choose r : ℂ) *
          (descPochhammer ℂ (I.length - 1)).eval
            (((r : ℂ) + 1) * β₁⁻¹ - 1 + (I.map γ).sum) = 3 / 2 := by
    dsimp only [d, k, I, β₁, γ]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      Finset.range_one, Finset.sum_singleton, pow_zero, Nat.choose_self, CharP.cast_eq_zero,
      zero_add, List.length_cons, List.length_nil, Nat.add_sub_cancel, descPochhammer_one,
      Polynomial.eval_X, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    norm_num
  rw [hlhs, hrhs]
  norm_num

end Papers.arxiv_2103_07831
