module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Certain
   study of generalized Apostol-Bernoulli poly-daehee polynomials and its properties",
   arXiv:2104.02812 (v1), https://arxiv.org/abs/2104.02812. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import Papers.arxiv_2104_02812.ApostolGABPDP
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Complex-Analytic Generating Kernels, Taylor Bridges, and Errata Counterexamples

Complex-analytic generating functions, Maclaurin (`TauCeti.taylorSeries`) bridges to the formal
power series in `GeneratingSeries.lean` and `ApostolGABPDP.lean`, punctured-disk `HasSum`
expansions, and machine-checked counterexamples for source discrepancies in `arXiv:2104.02812v1`,
proved under standard Lean axioms.

## Main declarations

- `hasSum_polylog_intCast`, `analyticAt_polylog_zero`, `taylorSeries_polylog_intCast`: integer-order
  `HasSum`, complex analyticity at $0$, and Maclaurin bridge on canonical `Complex.polylog`
  (`\eqref{e1.1}`, reusing `Complex.polylog_zero`, `Complex.hasSum_polylog`, and
  `Complex.polylog_one_eq` from `PaperLib.Analysis.SpecialFunctions.ComplexPolylog`).
- `complexApostolDenom`, `complexApostolDenom_one_left`, `complexGabpdpGenFun`,
  `analyticAt_complexGabpdpGenFun`, `taylorSeries_complexGabpdpGenFun`: analytic GABPDP generating
  kernel (`\eqref{e2.1}`).
- `exists_pos_hasSum_gabpdp`, `exists_pos_hasSum_special_case_1`,
  `exists_pos_hasSum_special_case_3`, `exists_pos_hasSum_daeheePoly`,
  `exists_pos_hasSum_polyDaeheePoly`, `exists_pos_hasSum_polyBernoulliSecondKind`,
  `exists_pos_hasSum_genApostolBernoulliPoly`: punctured-disk `HasSum` expansions (`\eqref{e1.2}`,
  `\eqref{e1.9}`, `\eqref{e1.11}`, `\eqref{e1.22}`, `\eqref{e2.1}`, Subsection 2.1 items 1 & 3, and
  Table 1 Rows I & IV).
- `not_exists_hasSum_gabpdp_irregular`, `not_summable_euler_at_four`: counterexamples documented in
  `Papers/arxiv_2104_02812/README.md` (`## Formalization Notes`, `\eqref{e1.3}`, `\eqref{e1.4}`,
  `\eqref{e1.22}`, `\eqref{e2.1}`).

## Source correspondence

- `main.tex` (`arXiv:2104.02812v1`):
  - Section 1, `\eqref{e1.1}`: `Complex.polylog`, `Complex.hasSum_polylog`,
    `Complex.polylog_one_eq` (upstream), `hasSum_polylog_intCast`, `analyticAt_polylog_zero`,
    `taylorSeries_polylog_intCast`.
  - Section 1, `\eqref{e1.2}`, `\eqref{e1.9}`, `\eqref{e1.11}`, `\eqref{e1.22}`:
    `exists_pos_hasSum_daeheePoly`, `exists_pos_hasSum_polyDaeheePoly`,
    `exists_pos_hasSum_polyBernoulliSecondKind`, `exists_pos_hasSum_genApostolBernoulliPoly`.
  - Section 2, `\eqref{e2.1}` and Subsection 2.1 (items 1 & 3): `complexGabpdpGenFun`,
    `analyticAt_complexGabpdpGenFun`, `taylorSeries_complexGabpdpGenFun`,
    `exists_pos_hasSum_gabpdp`, `exists_pos_hasSum_special_case_1`,
    `exists_pos_hasSum_special_case_3`.

## Source notes

See `Papers/arxiv_2104_02812/README.md` (`## Formalization Notes`):
1. In `\eqref{e1.3}` and `\eqref{e1.4}`, the Euler generating series converges on $|x| < \pi$ rather
   than $|x| < 2\pi$ (`not_summable_euler_at_four`).
2. In `\eqref{e1.22}` and `\eqref{e2.1}`, when $\lambda \ne 1$ and $m \ge 1$, the Apostol factor
   has a Maclaurin expansion at $x = 0$ only for nonnegative integer orders $a \in \mathbb{N}$
   (`IsRegularOrder`, witnessed by `not_exists_hasSum_gabpdp_irregular`).
-/

public section

open Filter Finset Function PowerSeries TauCeti Topology
open FormalMultilinearSeries (ofScalars ofScalars_norm ofScalars_apply_eq coeff_ofScalars
  apply_eq_prod_smul_coeff)
open scoped NNReal ENNReal

namespace Papers.arxiv_2104_02812

/-! ### Analyticity and Maclaurin bridge for `Complex.polylog` -/

/-- Convergent power-series expansion $\mathrm{Li}_k(z) = \sum_{m=0}^{\infty}
\frac{z^{m + 1}}{(m + 1)^k}$ of `Complex.polylog (k : ℂ) z` on the open unit disc
$\lVert z \rVert < 1$. -/
theorem hasSum_polylog_intCast (k : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ z ^ (m + 1) / (m + 1 : ℂ) ^ k) (Complex.polylog (k : ℂ) z) :=
  (Complex.hasSum_polylog (k : ℂ) hz).congr_fun fun m ↦ by rw [Complex.cpow_intCast]

private lemma hasFPowerSeriesOnBall_polylog (s : ℂ) :
    HasFPowerSeriesOnBall (Complex.polylog s)
      (ofScalars ℂ fun m : ℕ ↦ if m = 0 then (0 : ℂ) else ((m : ℂ) ^ s)⁻¹) 0 1 := by
  let p := ofScalars ℂ fun m : ℕ ↦ if m = 0 then (0 : ℂ) else ((m : ℂ) ^ s)⁻¹
  have hp0 : ∀ (r : ℝ) (m : ℕ), m ∉ Set.range Nat.succ → ‖p m‖ * r ^ m = 0 := by
    intro r m hm
    rcases m with _ | m
    · dsimp only [p]; simp
    · exact False.elim (hm ⟨m, rfl⟩)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := ENNReal.le_of_forall_nnreal_lt fun r hr ↦ by
    have hr1 : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg]; exact_mod_cast hr
    have hsum_succ : Summable fun n : ℕ ↦ ‖p (n + 1)‖ * (r : ℝ) ^ (n + 1) := by
      refine (Complex.summable_norm_polylog_term s hr1).congr fun n ↦ ?_
      dsimp only [p]
      rw [ofScalars_norm, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n),
        norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg r.coe_nonneg, div_eq_inv_mul, Nat.cast_add, Nat.cast_one]
    exact p.le_radius_of_summable
      ((Nat.succ_injective.summable_iff (hp0 (r : ℝ))).mp hsum_succ)
  refine ⟨hrad, zero_lt_one, fun {y} hy ↦ ?_⟩
  have hy1 : ‖y‖ < 1 := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hy
  rw [zero_add]
  have h0 : ∀ m ∉ Set.range Nat.succ, p m (fun _ ↦ y) = 0 := by
    intro m hm
    rcases m with _ | m
    · dsimp only [p]; rw [ofScalars_apply_eq]; simp
    · exact False.elim (hm ⟨m, rfl⟩)
  have hsucc : HasSum ((fun m ↦ p m (fun _ ↦ y)) ∘ Nat.succ) (Complex.polylog s y) :=
    (Complex.hasSum_polylog s hy1).congr_fun fun n ↦ by
      dsimp only [Function.comp_apply, p]
      rw [ofScalars_apply_eq, smul_eq_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n), Nat.succ_eq_add_one,
        Nat.cast_add, Nat.cast_one]
      ring
  exact (Nat.succ_injective.hasSum_iff h0).mp hsucc

/-- For every complex weight $s \in \mathbb{C}$, `Complex.polylog s` is complex analytic at $0$. -/
theorem analyticAt_polylog_zero (s : ℂ) : AnalyticAt ℂ (Complex.polylog s) 0 :=
  (hasFPowerSeriesOnBall_polylog s).analyticAt

/-- For every integer order $k \in \mathbb{Z}$, the Maclaurin series of `Complex.polylog (k : ℂ)`
at $0$ equals the mapped formal `PowerSeries.polylogSeries k`. -/
theorem taylorSeries_polylog_intCast (k : ℤ) :
    taylorSeries (Complex.polylog (k : ℂ)) 0 = map (algebraMap ℚ ℂ) (polylogSeries k) := by
  ext m
  rw [(hasFPowerSeriesOnBall_polylog (k : ℂ)).hasFPowerSeriesAt.coeff_taylorSeries,
    coeff_ofScalars, coeff_map]
  rcases m with _ | m
  · simp
  · rw [coeff_polylogSeries_succ, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m),
      Nat.cast_add, Nat.cast_one, Complex.cpow_intCast, map_inv₀, map_zpow₀, map_add, map_natCast,
      map_one]

/-! ### Analytic Taylor composition and unit-power calculus -/

private lemma constantCoeff_taylorSeries (f : ℂ → ℂ) : constantCoeff (taylorSeries f 0) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries, Function.iterate_zero_apply]

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [Semiring R] {b : PowerSeries R}
    (hb : constantCoeff b = 0) {d N : ℕ} (h : N < d) : coeff N (b ^ d) = 0 :=
  coeff_of_lt_order N ((Nat.cast_lt.mpr h).trans_le (le_order_pow_of_constantCoeff_eq_zero d hb))

private lemma taylorSeries_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f - g) 0 = taylorSeries f 0 - taylorSeries g 0 := by
  rw [show f - g = f + (fun _ ↦ (-1 : ℂ)) * g from funext fun _ ↦ by simp [sub_eq_add_neg],
    taylorSeries_add hf (analyticAt_const.mul hg), taylorSeries_mul analyticAt_const hg,
    taylorSeries_const, map_neg, map_one, neg_one_mul, sub_eq_add_neg]

private lemma taylorSeries_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) : AnalyticAt ℂ (fun z ↦ ∑ i ∈ s, f i z) 0 ∧
      taylorSeries (fun z ↦ ∑ i ∈ s, f i z) 0 = ∑ i ∈ s, taylorSeries (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨analyticAt_const, by simp⟩
  | insert i s hi ih =>
    obtain ⟨hs_an, hs_ts⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hi_an := hf i (Finset.mem_insert_self i s)
    rw [show (fun z ↦ ∑ j ∈ insert i s, f j z) = f i + fun z ↦ ∑ j ∈ s, f j z
      from funext fun _ ↦ Finset.sum_insert hi]
    exact ⟨hi_an.add hs_an, by rw [taylorSeries_add hi_an hs_an, hs_ts, Finset.sum_insert hi]⟩

private lemma taylorSeries_comp {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) : taylorSeries (f ∘ g) 0 = (taylorSeries f 0).subst (taylorSeries g 0) := by
  have hg_const : constantCoeff (taylorSeries g 0) = 0 := (constantCoeff_taylorSeries g).trans hg0
  ext N
  let c : ℕ → ℂ := fun j ↦ (swap dslope 0)^[j] f 0
  let q : ℂ → ℂ := (swap dslope 0)^[N + 1] f
  have hq_an : AnalyticAt ℂ (q ∘ g) 0 := (hf.iterate_dslope (N + 1)).comp_of_eq hg hg0
  obtain ⟨hsum_an, hsum_ts⟩ := taylorSeries_sum (Finset.range (N + 1))
    (f := fun j z ↦ c j * g z ^ j) fun j _ ↦ analyticAt_const.mul (hg.pow j)
  have hfg_eq : f ∘ g = (fun z ↦ ∑ j ∈ Finset.range (N + 1), c j * g z ^ j) +
      g ^ (N + 1) * (q ∘ g) := funext fun z ↦ by
    have h := sum_add_pow_sub_smul_iterate_dslope f 0 (g z) (N + 1)
    simp only [sub_zero, smul_eq_mul] at h
    dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, c, q]
    rw [← h]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hrem : coeff N (taylorSeries (g ^ (N + 1) * (q ∘ g)) 0) = 0 := by
    rw [taylorSeries_mul (hg.pow (N + 1)) hq_an, taylorSeries_pow hg (N + 1), coeff_mul]
    exact Finset.sum_eq_zero fun pq hpq ↦ by
      rw [coeff_pow_eq_zero_of_lt hg_const (by have := Finset.mem_antidiagonal.mp hpq; omega),
        zero_mul]
  rw [hfg_eq, taylorSeries_add hsum_an ((hg.pow (N + 1)).mul hq_an), map_add, hrem, add_zero,
    hsum_ts, map_sum, coeff_subst' (HasSubst.of_constantCoeff_zero' hg_const),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change coeff N (taylorSeries ((fun _ ↦ c j) * g ^ j) 0) = _
    rw [taylorSeries_mul analyticAt_const (hg.pow j), taylorSeries_const, taylorSeries_pow hg j,
      coeff_C_mul, coeff_taylorSeries, smul_eq_mul]
  · intro d hd; simp only [Function.mem_support, Finset.mem_coe, Finset.mem_range] at hd ⊢
    by_contra hle; exact hd (by rw [coeff_pow_eq_zero_of_lt hg_const (by omega), smul_zero])

private lemma taylorSeries_complex_exp : taylorSeries Complex.exp 0 = exp ℂ := by
  ext n; have hexp : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 :=
    Complex.exp_eq_exp_ℂ ▸ NormedSpace.exp_hasFPowerSeriesAt_zero
  rw [hexp.coeff_taylorSeries, coeff_exp, eq_ratCast]
  change (NormedSpace.expSeries ℂ ℂ n) (fun _ ↦ 1) = _; rw [NormedSpace.expSeries_apply_eq]; simp

private lemma taylorSeries_complex_log_one_add :
    taylorSeries (fun z : ℂ ↦ Complex.log (1 + z)) 0 = log ℂ := by
  ext n; rw [hasFPowerSeriesAt_clog_one_add.coeff_taylorSeries, coeff_ofScalars, coeff_log]
  cases n <;> simp [eq_ratCast, pow_add]

private lemma analyticAt_id' : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id

private lemma taylorSeries_id : taylorSeries (fun z : ℂ ↦ z) 0 = X := by
  simpa using taylorSeries_sub_const (𝕜 := ℂ) (a := (0 : ℂ))

private lemma analyticAt_and_taylorSeries_rescale_exp (c : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (c * z)) 0 ∧
      taylorSeries (fun z : ℂ ↦ Complex.exp (c * z)) 0 = rescale c (exp ℂ) := by
  have hlin : AnalyticAt ℂ ((fun _ : ℂ ↦ c) * fun z ↦ z) 0 := analyticAt_const.mul analyticAt_id'
  refine ⟨analyticAt_cexp.comp_of_eq hlin (mul_zero c), ?_⟩
  rw [show (fun z : ℂ ↦ Complex.exp (c * z)) = Complex.exp ∘ ((fun _ : ℂ ↦ c) * fun z ↦ z) from rfl,
    taylorSeries_comp analyticAt_cexp hlin (mul_zero c), taylorSeries_complex_exp,
    taylorSeries_mul analyticAt_const analyticAt_id', taylorSeries_const, taylorSeries_id,
    rescale_eq_subst, smul_eq_C_mul]

private lemma taylorSeries_cpow_of_eq_one {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 1)
    (a : ℂ) : AnalyticAt ℂ (fun z ↦ (u z) ^ a) 0 ∧
      taylorSeries (fun z ↦ (u z) ^ a) 0 = PowerSeries.oneAddPow a (taylorSeries u 0 - 1) := by
  refine ⟨hu.cpow analyticAt_const (hu0 ▸ Complex.one_mem_slitPlane), ?_⟩
  let v : ℂ → ℂ := u - fun _ ↦ (1 : ℂ)
  have hv_an : AnalyticAt ℂ v 0 := hu.sub analyticAt_const
  have hv0 : v 0 = 0 := by simp [v, hu0]
  have hlog_an : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (1 + w)) 0 :=
    ((analyticAt_const (v := (1 : ℂ))).add analyticAt_id').clog (by simp)
  let w : ℂ → ℂ := (fun z ↦ Complex.log (1 + z)) ∘ v
  have hw_an : AnalyticAt ℂ w 0 := hlog_an.comp_of_eq hv_an hv0
  have hev : (fun z ↦ (u z) ^ a) =ᶠ[𝓝 0] Complex.exp ∘ ((fun _ : ℂ ↦ a) * w) := by
    filter_upwards [hu.continuousAt.eventually_ne (hu0 ▸ one_ne_zero)] with z huz
    dsimp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, w, v]
    rw [Complex.cpow_def_of_ne_zero huz, add_sub_cancel, mul_comm]
  have hcc : constantCoeff (taylorSeries u 0 - 1) = 0 := by
    rw [map_sub, map_one, constantCoeff_taylorSeries, hu0, sub_self]
  rw [taylorSeries_congr hev,
    taylorSeries_comp analyticAt_cexp (analyticAt_const.mul hw_an) (by simp [hv0, w]),
    taylorSeries_complex_exp, taylorSeries_mul analyticAt_const hw_an, taylorSeries_const,
    taylorSeries_comp hlog_an hv_an hv0, taylorSeries_complex_log_one_add,
    taylorSeries_sub hu analyticAt_const, taylorSeries_const, map_one, ← PowerSeries.logOf_eq,
    PowerSeries.oneAddPow_eq_exp_subst_log a hcc, PowerSeries.logOf_eq]

private lemma taylorSeries_one_add_cpow (γ : ℂ) : AnalyticAt ℂ (fun z : ℂ ↦ (1 + z) ^ γ) 0 ∧
    taylorSeries (fun z : ℂ ↦ (1 + z) ^ γ) 0 = PowerSeries.binomialSeries ℂ γ := by
  obtain ⟨han, hts⟩ := taylorSeries_cpow_of_eq_one
    ((analyticAt_const (v := (1 : ℂ))).add analyticAt_id') (by simp) γ
  rw [taylorSeries_add analyticAt_const analyticAt_id', taylorSeries_const, map_one,
    taylorSeries_id, add_sub_cancel_left, PowerSeries.oneAddPow_X_eq_binomialSeries] at hts
  exact ⟨han, hts⟩

private lemma taylorSeries_inv_of_eq_one {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    {U : PowerSeries ℂ} (hU : taylorSeries u 0 = U) (hU1 : constantCoeff U = 1) :
    AnalyticAt ℂ (fun z ↦ 1 / u z) 0 ∧
      taylorSeries (fun z ↦ 1 / u z) 0 = PowerSeries.invOfUnit U 1 := by
  have hu0 : u 0 = 1 := by rw [← constantCoeff_taylorSeries u, hU, hU1]
  have hinv_an : AnalyticAt ℂ (fun z ↦ 1 / u z) 0 := analyticAt_const.div hu (hu0 ▸ one_ne_zero)
  refine ⟨hinv_an, ?_⟩
  have hmul := taylorSeries_congr (show ((fun z ↦ 1 / u z) * u) =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) by
    filter_upwards [hu.continuousAt.eventually_ne (hu0 ▸ one_ne_zero)] with z hz
    exact one_div_mul_cancel hz)
  rw [taylorSeries_mul hinv_an hu, hU, taylorSeries_const, map_one] at hmul
  calc taylorSeries (fun z ↦ 1 / u z) 0
      = taylorSeries (fun z ↦ 1 / u z) 0 * U * PowerSeries.invOfUnit U 1 := by
        rw [mul_assoc, PowerSeries.mul_invOfUnit U 1 (by simpa using hU1), mul_one]
    _ = PowerSeries.invOfUnit U 1 := by rw [hmul, one_mul]

/-! ### Complex-analytic generating kernels and GABPDP Taylor bridge -/

private noncomputable def daeheeAnalyticKernel : ℂ → ℂ := dslope (fun z ↦ Complex.log (1 + z)) 0

private lemma analyticAt_daeheeAnalyticKernel : AnalyticAt ℂ daeheeAnalyticKernel 0 :=
  (((analyticAt_const (v := (1 : ℂ))).add analyticAt_id').clog (by simp)).dslope 0

private lemma taylorSeries_daeheeAnalyticKernel :
    taylorSeries daeheeAnalyticKernel 0 = daehee ℂ := by
  have hts := congrArg (taylorSeries · 0)
    (show ((fun z : ℂ ↦ z) * daeheeAnalyticKernel) = fun z ↦ Complex.log (1 + z) from
      funext fun z ↦ by
        simpa [daeheeAnalyticKernel] using sub_smul_dslope (fun w : ℂ ↦ Complex.log (1 + w)) 0 z)
  rw [taylorSeries_mul analyticAt_id' analyticAt_daeheeAnalyticKernel, taylorSeries_id,
    taylorSeries_complex_log_one_add, ← X_mul_daehee_eq_log] at hts
  exact X_mul_inj.mp hts

private lemma daeheeAnalyticKernel_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    daeheeAnalyticKernel z = Complex.log (1 + z) / z := by
  rw [daeheeAnalyticKernel, dslope_of_ne _ hz, slope_def_field]; simp

private noncomputable def polylogQuotientAnalytic (k : ℤ) : ℂ → ℂ :=
  dslope (fun z ↦ Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) 0

private lemma analyticAt_one_sub_exp_neg : AnalyticAt ℂ (fun z : ℂ ↦ 1 - Complex.exp (-z)) 0 :=
  analyticAt_const.sub (analyticAt_cexp.comp_of_eq analyticAt_id'.neg neg_zero)

private lemma analyticAt_polylogQuotientAnalytic (k : ℤ) :
    AnalyticAt ℂ (polylogQuotientAnalytic k) 0 :=
  ((analyticAt_polylog_zero (k : ℂ)).comp_of_eq analyticAt_one_sub_exp_neg (by simp)).dslope 0

private lemma taylorSeries_polylogQuotientAnalytic (k : ℤ) :
    taylorSeries (polylogQuotientAnalytic k) 0 = polylogOneSubExpNegOverX ℂ k := by
  let Q : PowerSeries ℚ := 1 - evalNegHom (exp ℚ)
  have hQ0 : constantCoeff Q = 0 := by
    rw [map_sub, map_one, evalNegHom, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
      pow_zero, one_mul, coeff_zero_eq_constantCoeff, constantCoeff_exp, sub_self]
  obtain ⟨hexp_an, hexp_ts⟩ := analyticAt_and_taylorSeries_rescale_exp (-1)
  have hin_ts : taylorSeries (fun z : ℂ ↦ 1 - Complex.exp (-z)) 0 = map (algebraMap ℚ ℂ) Q := by
    rw [show (fun z : ℂ ↦ 1 - Complex.exp (-z)) =
        (fun _ ↦ (1 : ℂ)) - fun z ↦ Complex.exp ((-1 : ℂ) * z) from
          funext fun z ↦ by dsimp only [Pi.sub_apply]; rw [neg_one_mul z],
      taylorSeries_sub analyticAt_const hexp_an, taylorSeries_const, map_one, hexp_ts]
    ext n; simp [Q, evalNegHom, coeff_rescale]
  have hts := congrArg (taylorSeries · 0)
    (show ((fun z : ℂ ↦ z) * polylogQuotientAnalytic k) =
        (Complex.polylog (k : ℂ) ∘ fun z : ℂ ↦ 1 - Complex.exp (-z)) from funext fun z ↦ by
      simpa [polylogQuotientAnalytic] using
        sub_smul_dslope (fun w : ℂ ↦ Complex.polylog (k : ℂ) (1 - Complex.exp (-w))) 0 z)
  have hms : (map (algebraMap ℚ ℂ) (polylogSeries k)).subst (map (algebraMap ℚ ℂ) Q) =
      map (algebraMap ℚ ℂ) ((polylogSeries k).subst Q) :=
    (map_subst (HasSubst.of_constantCoeff_zero' hQ0) (polylogSeries k)).symm
  rw [taylorSeries_mul analyticAt_id' (analyticAt_polylogQuotientAnalytic k), taylorSeries_id,
    taylorSeries_comp (analyticAt_polylog_zero (k : ℂ)) analyticAt_one_sub_exp_neg (by simp),
    taylorSeries_polylog_intCast, hin_ts, hms, ← X_mul_polylogOneSubExpNegOverX ℂ k] at hts
  exact X_mul_inj.mp hts

private lemma polylogQuotientAnalytic_of_ne_zero (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    polylogQuotientAnalytic k z = Complex.polylog (k : ℂ) (1 - Complex.exp (-z)) / z := by
  rw [polylogQuotientAnalytic, dslope_of_ne _ hz, slope_def_field]; simp

/-- Complex-analytic Apostol denominator $\lambda e^z - \sum_{l=0}^{m-1} \frac{z^l}{l!}$. -/
noncomputable def complexApostolDenom (m : ℕ) (lam z : ℂ) : ℂ :=
  lam * Complex.exp z - ∑ l ∈ Finset.range m, z ^ l / (l.factorial : ℂ)

/-- Definitional unfolding of `complexApostolDenom`. -/
theorem complexApostolDenom_def (m : ℕ) (lam z : ℂ) : complexApostolDenom m lam z =
    lam * Complex.exp z - ∑ l ∈ Finset.range m, z ^ l / (l.factorial : ℂ) := by rfl

/-- At $m = 1$, `complexApostolDenom 1 lam z` simplifies to $\lambda e^z - 1$. -/
theorem complexApostolDenom_one_left (lam z : ℂ) :
    complexApostolDenom 1 lam z = lam * Complex.exp z - 1 := by
  rw [complexApostolDenom_def, Finset.range_one, Finset.sum_singleton]
  simp

private lemma analyticAt_and_taylorSeries_complexApostolDenom (m : ℕ) (lam : ℂ) :
    AnalyticAt ℂ (complexApostolDenom m lam) 0 ∧
      taylorSeries (complexApostolDenom m lam) 0 = apostolDenom ℂ m lam := by
  obtain ⟨hs_an, hs_ts⟩ := taylorSeries_sum (Finset.range m)
    (f := fun l z ↦ (l.factorial : ℂ)⁻¹ * z ^ l)
    fun l _ ↦ analyticAt_const.mul (analyticAt_id'.pow l)
  have heq : complexApostolDenom m lam = (fun _ ↦ lam) * Complex.exp -
      fun z ↦ ∑ l ∈ Finset.range m, (l.factorial : ℂ)⁻¹ * z ^ l :=
    funext fun _ ↦ by simp [complexApostolDenom_def, div_eq_inv_mul]
  refine ⟨heq ▸ (analyticAt_const.mul analyticAt_cexp).sub hs_an, ?_⟩
  rw [heq, taylorSeries_sub (analyticAt_const.mul analyticAt_cexp) hs_an,
    taylorSeries_mul analyticAt_const analyticAt_cexp, taylorSeries_const,
    taylorSeries_complex_exp, hs_ts, apostolDenom_def]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  change taylorSeries ((fun _ : ℂ ↦ (l.factorial : ℂ)⁻¹) * (fun z ↦ z) ^ l) 0 = _
  rw [taylorSeries_mul analyticAt_const (analyticAt_id'.pow l), taylorSeries_const,
    taylorSeries_pow analyticAt_id' l, taylorSeries_id,
    show ((l.factorial : ℂ)⁻¹ : ℂ) = (algebraMap ℚ ℂ) (1 / (l.factorial : ℚ)) by simp,
    smul_eq_C_mul]

private lemma pos_real_mul_cpow {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (a : ℂ) :
    ((r : ℂ) * w) ^ a = (r : ℂ) ^ a * w ^ a := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrC hw), Complex.log_ofReal_mul hr hw,
    Complex.ofReal_log hr.le, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hrC,
    ← Complex.cpow_def_of_ne_zero hw]

private lemma exists_analytic_apostolKernelPow {m : ℕ} {a lam : ℂ}
    (ha : IsRegularOrder m a lam) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ taylorSeries K 0 = apostolKernelPow m a lam ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), K z = (z ^ m / complexApostolDenom m lam z) ^ a := by
  obtain ⟨hd_an, hd_ts⟩ := analyticAt_and_taylorSeries_complexApostolDenom m lam
  rcases eq_or_ne lam 1 with rfl | hlam
  · let T : ℂ → ℂ := (swap dslope 0)^[m] (complexApostolDenom m 1)
    have hT_an : AnalyticAt ℂ T 0 := hd_an.iterate_dslope m
    have hden_eq : apostolDenom ℂ m 1 = PowerSeries.X ^ m *
        (PowerSeries.C (algebraMap ℚ ℂ (1 / (m.factorial : ℚ))) *
          PowerSeries.hypergeomExpTail ℂ m) := by
      rw [apostolDenom_one]; ring
    have hfac : ∀ z : ℂ, complexApostolDenom m 1 z = z ^ m * T z := fun z ↦ by
      have h := sum_add_pow_sub_smul_iterate_dslope (complexApostolDenom m 1) 0 z m
      have h0 : ∑ j ∈ Finset.range m, (z - 0) ^ j •
          (swap dslope 0)^[j] (complexApostolDenom m 1) 0 = 0 := Finset.sum_eq_zero fun j hj ↦ by
        rw [← coeff_taylorSeries, hd_ts, hden_eq, coeff_X_pow_mul',
          ite_eq_right_iff.mpr (by have := Finset.mem_range.mp hj; omega), smul_zero]
      rw [h0, zero_add, sub_zero, smul_eq_mul] at h; exact h.symm
    have hT_ts : taylorSeries T 0 =
        PowerSeries.C (algebraMap ℚ ℂ (1 / (m.factorial : ℚ))) *
          PowerSeries.hypergeomExpTail ℂ m := by
      have hts := congrArg (taylorSeries · 0)
        (show complexApostolDenom m 1 = (fun z ↦ z) ^ m * T from funext hfac)
      rw [hd_ts, hden_eq, taylorSeries_mul (analyticAt_id'.pow m) hT_an,
        taylorSeries_pow analyticAt_id' m, taylorSeries_id] at hts
      exact (X_pow_mul_cancel hts).symm
    let M : ℂ → ℂ := (fun _ ↦ (m.factorial : ℂ)) * T
    have hM_an : AnalyticAt ℂ M 0 := analyticAt_const.mul hT_an
    have hM_ts : taylorSeries M 0 = PowerSeries.hypergeomExpTail ℂ m := by
      have hcf :
          PowerSeries.C (m.factorial : ℂ) *
            PowerSeries.C (algebraMap ℚ ℂ (1 / (m.factorial : ℚ))) = 1 := by
        rw [← map_mul, ← map_natCast (algebraMap ℚ ℂ), ← map_mul,
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one, map_one]
      rw [taylorSeries_mul analyticAt_const hT_an, taylorSeries_const, hT_ts, ← mul_assoc, hcf,
        one_mul]
    obtain ⟨hU_an, hU_ts⟩ :=
      taylorSeries_inv_of_eq_one hM_an hM_ts (PowerSeries.constantCoeff_hypergeomExpTail m)
    have hM0 : M 0 = 1 := by
      rw [← constantCoeff_taylorSeries M, hM_ts, PowerSeries.constantCoeff_hypergeomExpTail]
    obtain ⟨hUa_an, hUa_ts⟩ := taylorSeries_cpow_of_eq_one hU_an (by simp [hM0]) a
    have hinv_hb :
        PowerSeries.invOfUnit (PowerSeries.hypergeomExpTail ℂ m) 1 =
          PowerSeries.hypergeomBernoulli ℂ m := by
      calc
        PowerSeries.invOfUnit (PowerSeries.hypergeomExpTail ℂ m) 1
            = PowerSeries.invOfUnit (PowerSeries.hypergeomExpTail ℂ m) 1 *
                (PowerSeries.hypergeomExpTail ℂ m * PowerSeries.hypergeomBernoulli ℂ m) := by
              rw [PowerSeries.hypergeomExpTail_mul_hypergeomBernoulli, mul_one]
        _ = (PowerSeries.invOfUnit (PowerSeries.hypergeomExpTail ℂ m) 1 *
                PowerSeries.hypergeomExpTail ℂ m) * PowerSeries.hypergeomBernoulli ℂ m := by
              rw [mul_assoc]
        _ = PowerSeries.hypergeomBernoulli ℂ m := by
              rw [PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]
    refine ⟨fun z ↦ (m.factorial : ℂ) ^ a * (1 / M z) ^ a, analyticAt_const.mul hUa_an, ?_, ?_⟩
    · change taylorSeries ((fun _ ↦ (m.factorial : ℂ) ^ a) * fun z ↦ (1 / M z) ^ a) 0 = _
      rw [taylorSeries_mul analyticAt_const hUa_an, taylorSeries_const, hUa_ts, hU_ts, hinv_hb,
        apostolKernelPow_lam_one]
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (hM_an.continuousAt.eventually_ne (hM0 ▸ one_ne_zero)), self_mem_nhdsWithin] with z hMz hz
      have hquot : z ^ m / complexApostolDenom m 1 z = ((m.factorial : ℝ) : ℂ) * (1 / M z) := by
        rw [hfac z]; dsimp only [M, Pi.mul_apply]; push_cast
        field_simp [pow_ne_zero m hz, (fun h0 ↦ hMz (by simp [M, h0]) : T z ≠ 0),
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m) : (m.factorial : ℂ) ≠ 0)]
      rw [hquot, pos_real_mul_cpow (Nat.cast_pos.mpr (Nat.factorial_pos m)) (one_div_ne_zero hMz),
        Complex.ofReal_natCast]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨hlam0, hreg⟩ := (isRegularOrder_zero_iff a lam).mp ha
      obtain ⟨hexp_an, hexp_ts⟩ := analyticAt_and_taylorSeries_rescale_exp (-a)
      refine ⟨fun z ↦ (lam⁻¹) ^ a * Complex.exp (-a * z), analyticAt_const.mul hexp_an, ?_, ?_⟩
      · change taylorSeries ((fun _ ↦ (lam⁻¹) ^ a) * fun z ↦ Complex.exp (-a * z)) 0 = _
        rw [taylorSeries_mul analyticAt_const hexp_an, taylorSeries_const, hexp_ts,
          apostolKernelPow_zero_left hlam0 hreg]
      · suffices ∀ᶠ z in 𝓝 (0 : ℂ),
            (lam⁻¹) ^ a * Complex.exp (-a * z) = (lam⁻¹ * Complex.exp (-z)) ^ a by
          filter_upwards [eventually_nhdsWithin_of_eventually_nhds this] with z hz
          rw [hz, pow_zero, complexApostolDenom_def, Finset.range_zero, Finset.sum_empty,
            sub_zero, one_div, mul_inv_rev, Complex.exp_neg, mul_comm]
        rcases hreg with hsp | ⟨k, rfl⟩
        · have hns : 0 < Complex.normSq lam := Complex.normSq_pos.mpr hlam0
          have hinv_sp : lam⁻¹ ∈ Complex.slitPlane := by
            rw [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im]
            rcases Complex.mem_slitPlane_iff.mp hsp with hre | him
            · exact Or.inl (div_pos hre hns)
            · exact Or.inr (div_ne_zero (neg_ne_zero.mpr him) hns.ne')
          have hlog_lt : (Complex.log (lam⁻¹)).im < Real.pi :=
            lt_of_le_of_ne (Complex.log_im_le_pi _)
              (Complex.log_im _ ▸ (Complex.mem_slitPlane_iff_arg.mp hinv_sp).1)
          set θ : ℝ := (Complex.log (lam⁻¹)).im
          set δ : ℝ := min (θ + Real.pi) (Real.pi - θ)
          have hδ : 0 < δ := lt_min (by linarith [Complex.neg_pi_lt_log_im (lam⁻¹)]) (by linarith)
          filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with z hz
          rw [Metric.mem_ball, dist_zero_right] at hz
          obtain ⟨hz_lo, hz_hi⟩ := abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm z) hz)
          have him1 : -Real.pi < (Complex.log (lam⁻¹) - z).im := by
            rw [Complex.sub_im]; linarith [min_le_left (θ + Real.pi) (Real.pi - θ)]
          have him2 : (Complex.log (lam⁻¹) - z).im ≤ Real.pi := by
            rw [Complex.sub_im]; linarith [min_le_right (θ + Real.pi) (Real.pi - θ)]
          have hexp_eq : lam⁻¹ * Complex.exp (-z) = Complex.exp (Complex.log (lam⁻¹) - z) := by
            rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_log (inv_ne_zero hlam0)]
          rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (inv_ne_zero hlam0) (Complex.exp_ne_zero _)),
            Complex.cpow_def_of_ne_zero (inv_ne_zero hlam0), hexp_eq, Complex.log_exp him1 him2,
            ← Complex.exp_add]
          congr 1; ring
        · filter_upwards with z
          rw [Complex.cpow_intCast, Complex.cpow_intCast, mul_zpow, ← Complex.exp_int_mul,
            mul_neg, neg_mul]
    · rcases (isRegularOrder_iff_of_one_le hm a lam).mp ha with rfl | ⟨r, rfl⟩
      · exact absurd rfl hlam
      · have hd0 : complexApostolDenom m lam 0 ≠ 0 := by
          rw [← constantCoeff_taylorSeries (complexApostolDenom m lam), hd_ts,
            constantCoeff_apostolDenom_of_one_le hm]; exact sub_ne_zero.mpr hlam
        let Q : ℂ → ℂ := fun z ↦ z ^ m / complexApostolDenom m lam z
        have hQ_an : AnalyticAt ℂ Q 0 := (analyticAt_id'.pow m).div hd_an hd0
        refine ⟨Q ^ r, hQ_an.pow r, ?_,
          Filter.Eventually.of_forall fun z ↦ (Complex.cpow_natCast (Q z) r).symm⟩
        have hmul := taylorSeries_congr
          (show (Q ^ r * complexApostolDenom m lam ^ r) =ᶠ[𝓝 0] (fun z ↦ z) ^ (m * r) by
            filter_upwards [hd_an.continuousAt.eventually_ne hd0] with z hz
            dsimp only [Pi.mul_apply, Pi.pow_apply, Q]
            rw [← mul_pow, div_mul_cancel₀ _ hz, ← pow_mul])
        rw [taylorSeries_mul (hQ_an.pow r) (hd_an.pow r), taylorSeries_pow hd_an r, hd_ts,
          taylorSeries_pow analyticAt_id' (m * r), taylorSeries_id,
          ← apostolKernelPow_natCast hm r lam] at hmul
        have hu : IsUnit (apostolDenom ℂ m lam ^ r) := by
          rw [isUnit_iff_constantCoeff, map_pow, constantCoeff_apostolDenom_of_one_le hm]
          exact IsUnit.mk0 _ (pow_ne_zero r (sub_ne_zero.mpr hlam))
        exact hu.mul_right_cancel hmul

/-- Complex-analytic GABPDP generating function extended across $z = 0$ via `gabpdpSeries`. -/
noncomputable def complexGabpdpGenFun (k : ℤ) (m : ℕ) (a γ η lam z : ℂ) : ℂ :=
  if z = 0 then constantCoeff (gabpdpSeries k m a γ η lam)
  else (1 + z) ^ γ * (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) *
    Complex.exp (η * z) * (z ^ m / complexApostolDenom m lam z) ^ a

/-- Definitional unfolding of `complexGabpdpGenFun`. -/
theorem complexGabpdpGenFun_def (k : ℤ) (m : ℕ) (a γ η lam z : ℂ) :
    complexGabpdpGenFun k m a γ η lam z =
      if z = 0 then constantCoeff (gabpdpSeries k m a γ η lam)
      else (1 + z) ^ γ * (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) *
        Complex.exp (η * z) * (z ^ m / complexApostolDenom m lam z) ^ a := by rfl

/-- Evaluation of `complexGabpdpGenFun` at $z = 0$. -/
@[simp]
theorem complexGabpdpGenFun_zero (k : ℤ) (m : ℕ) (a γ η lam : ℂ) :
    complexGabpdpGenFun k m a γ η lam 0 = constantCoeff (gabpdpSeries k m a γ η lam) := by
  simp [complexGabpdpGenFun_def]

/-- Evaluation of `complexGabpdpGenFun` away from the origin ($z \ne 0$). -/
theorem complexGabpdpGenFun_of_ne_zero (k : ℤ) (m : ℕ) (a γ η lam : ℂ) {z : ℂ} (hz : z ≠ 0) :
    complexGabpdpGenFun k m a γ η lam z =
      (1 + z) ^ γ * (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) *
        Complex.exp (η * z) * (z ^ m / complexApostolDenom m lam z) ^ a := by
  rw [complexGabpdpGenFun_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

private lemma exists_analytic_eq_complexGabpdpGenFun {m : ℕ} {a lam : ℂ}
    (ha : IsRegularOrder m a lam) (k : ℤ) (γ η : ℂ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ taylorSeries G 0 = gabpdpSeries k m a γ η lam ∧
      complexGabpdpGenFun k m a γ η lam =ᶠ[𝓝 0] G := by
  obtain ⟨hbin_an, hbin_ts⟩ := taylorSeries_one_add_cpow γ
  obtain ⟨hinv_an, hinv_ts⟩ := taylorSeries_inv_of_eq_one (analyticAt_polylogQuotientAnalytic k)
    (taylorSeries_polylogQuotientAnalytic k) (constantCoeff_polylogOneSubExpNegOverX ℂ k)
  have hpd_an : AnalyticAt ℂ (daeheeAnalyticKernel * fun z ↦ 1 / polylogQuotientAnalytic k z) 0 :=
    analyticAt_daeheeAnalyticKernel.mul hinv_an
  obtain ⟨hexp_an, hexp_ts⟩ := analyticAt_and_taylorSeries_rescale_exp η
  obtain ⟨K, hK_an, hK_ts, hK_ev⟩ := exists_analytic_apostolKernelPow ha
  let G : ℂ → ℂ := ((fun z : ℂ ↦ (1 + z) ^ γ) * (daeheeAnalyticKernel *
    fun z ↦ 1 / polylogQuotientAnalytic k z) * fun z : ℂ ↦ Complex.exp (η * z)) * K
  have hG_an : AnalyticAt ℂ G 0 := ((hbin_an.mul hpd_an).mul hexp_an).mul hK_an
  have hG_ts : taylorSeries G 0 = gabpdpSeries k m a γ η lam := by
    dsimp only [G]; rw [taylorSeries_mul ((hbin_an.mul hpd_an).mul hexp_an) hK_an,
      taylorSeries_mul (hbin_an.mul hpd_an) hexp_an, taylorSeries_mul hbin_an hpd_an,
      taylorSeries_mul analyticAt_daeheeAnalyticKernel hinv_an, hbin_ts,
      taylorSeries_daeheeAnalyticKernel, hinv_ts, ← polyDaeheeKernel_def, hexp_ts, hK_ts,
      gabpdpSeries_def]
  refine ⟨G, hG_an, hG_ts, ?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp hK_ev] with z hKz
  rcases eq_or_ne z 0 with rfl | hz
  · rw [complexGabpdpGenFun_zero, ← hG_ts, constantCoeff_taylorSeries]
  · rw [complexGabpdpGenFun_of_ne_zero _ _ _ _ _ _ hz]; dsimp only [G, Pi.mul_apply]
    rw [hKz hz, daeheeAnalyticKernel_of_ne_zero hz, polylogQuotientAnalytic_of_ne_zero k hz,
      ← div_eq_mul_one_div, div_div_div_cancel_right₀ hz]

/-- On `IsRegularOrder`, `complexGabpdpGenFun k m a γ η lam` is complex analytic at $0$. -/
theorem analyticAt_complexGabpdpGenFun {m : ℕ} {a lam : ℂ}
    (ha : IsRegularOrder m a lam) (k : ℤ) (γ η : ℂ) :
    AnalyticAt ℂ (complexGabpdpGenFun k m a γ η lam) 0 := by
  obtain ⟨G, han, _, hev⟩ := exists_analytic_eq_complexGabpdpGenFun ha k γ η
  exact han.congr hev.symm

/-- On `IsRegularOrder`, `taylorSeries (complexGabpdpGenFun k m a γ η lam) 0` is `gabpdpSeries`. -/
theorem taylorSeries_complexGabpdpGenFun {m : ℕ} {a lam : ℂ}
    (ha : IsRegularOrder m a lam) (k : ℤ) (γ η : ℂ) :
    taylorSeries (complexGabpdpGenFun k m a γ η lam) 0 = gabpdpSeries k m a γ η lam := by
  obtain ⟨G, _, hts, hev⟩ := exists_analytic_eq_complexGabpdpGenFun ha k γ η
  rw [taylorSeries_congr hev, hts]

/-! ### Convergent punctured-disk exponential generating expansions -/

private lemma exists_pos_hasSum_of_analyticAt {F G : ℂ → ℂ} (c : ℕ → ℂ) (hF : AnalyticAt ℂ F 0)
    (hc : ∀ n : ℕ, (n.factorial : ℂ) * coeff n (taylorSeries F 0) = c n)
    (hFG : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z = G z) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n) (G z) := by
  obtain ⟨p, r, hp⟩ := hF; obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hFG)
  refine ⟨min (ρ : ℝ) r₁, lt_min (by exact_mod_cast hρ0) hr₁, fun z hz0 hz ↦ ?_⟩
  have hmem : z ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right]; refine lt_trans ?_ hρr
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hρ0)).mpr
      (lt_of_lt_of_le hz (min_le_left _ _))
  have hzb : z ∈ Metric.ball (0 : ℂ) r₁ := by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hz (min_le_right _ _)
  have hsum := hp.hasSum hmem; rw [zero_add, hball z hzb (norm_pos_iff.mp hz0)] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin, smul_eq_mul,
    ← hp.hasFPowerSeriesAt.coeff_taylorSeries n, ← hc n]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Convergent punctured-disk exponential generating expansion for `gabpdp` on `IsRegularOrder`. -/
theorem exists_pos_hasSum_gabpdp {m : ℕ} {a lam : ℂ} (ha : IsRegularOrder m a lam)
    (k : ℤ) (γ η : ℂ) : ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * gabpdp k m a γ η lam n)
        ((1 + z) ^ γ *
          (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) *
          Complex.exp (η * z) * (z ^ m / complexApostolDenom m lam z) ^ a) :=
  exists_pos_hasSum_of_analyticAt (gabpdp k m a γ η lam)
    (analyticAt_complexGabpdpGenFun ha k γ η)
    (fun n ↦ by rw [taylorSeries_complexGabpdpGenFun ha k γ η, ← gabpdp_def])
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hz ↦
      complexGabpdpGenFun_of_ne_zero k m a γ η lam hz)

/-- Convergent punctured-disk exponential generating expansion for `gabpdp` at $m = 1$ with
reduced denominator $\lambda e^z - 1$ on `IsRegularOrder 1 a lam`. -/
theorem exists_pos_hasSum_special_case_1 {a lam : ℂ} (ha : IsRegularOrder 1 a lam) (k : ℤ)
    (γ η : ℂ) : ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * gabpdp k 1 a γ η lam n)
        ((1 + z) ^ γ *
          (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) *
          Complex.exp (η * z) * (z / (lam * Complex.exp z - 1)) ^ a) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_gabpdp (m := 1) ha k γ η
  exact ⟨R, hR, fun z hz0 hzR ↦ by
    simpa [pow_one, complexApostolDenom_one_left] using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `gabpdp` at $m = 1, k = 1$
with reduced Daehee factor $\frac{\log(1 + z)}{z}$ and Apostol factor
$\left(\frac{z}{\lambda e^z - 1}\right)^a$ on `IsRegularOrder 1 a lam`. -/
theorem exists_pos_hasSum_special_case_3 {a lam : ℂ} (ha : IsRegularOrder 1 a lam) (γ η : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * gabpdp 1 1 a γ η lam n)
        ((1 + z) ^ γ * (Complex.log (1 + z) / z) *
          Complex.exp (η * z) * (z / (lam * Complex.exp z - 1)) ^ a) := by
  obtain ⟨hbin_an, hbin_ts⟩ := taylorSeries_one_add_cpow γ
  obtain ⟨hexp_an, hexp_ts⟩ := analyticAt_and_taylorSeries_rescale_exp η
  obtain ⟨K, hK_an, hK_ts, hK_ev⟩ := exists_analytic_apostolKernelPow (m := 1) ha
  let F : ℂ → ℂ := ((fun z : ℂ ↦ (1 + z) ^ γ) * daeheeAnalyticKernel *
    fun z : ℂ ↦ Complex.exp (η * z)) * K
  have hF_an : AnalyticAt ℂ F 0 :=
    ((hbin_an.mul analyticAt_daeheeAnalyticKernel).mul hexp_an).mul hK_an
  refine exists_pos_hasSum_of_analyticAt (gabpdp 1 1 a γ η lam) hF_an (fun n ↦ ?_) ?_
  · dsimp only [F]
    rw [taylorSeries_mul ((hbin_an.mul analyticAt_daeheeAnalyticKernel).mul hexp_an) hK_an,
      taylorSeries_mul (hbin_an.mul analyticAt_daeheeAnalyticKernel) hexp_an,
      taylorSeries_mul hbin_an analyticAt_daeheeAnalyticKernel, hbin_ts,
      taylorSeries_daeheeAnalyticKernel, hexp_ts, hK_ts, ← special_case_3_general, ← gabpdp_def]
  · filter_upwards [hK_ev, self_mem_nhdsWithin] with z hKz hz
    dsimp only [F, Pi.mul_apply]
    rw [daeheeAnalyticKernel_of_ne_zero hz, hKz, pow_one, complexApostolDenom_one_left]

/-- Convergent punctured-disk exponential generating expansion for `daeheePoly`. -/
theorem exists_pos_hasSum_daeheePoly (γ : ℂ) : ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
    HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * daeheePoly γ n)
      ((1 + z) ^ γ * (Complex.log (1 + z) / z)) := by
  obtain ⟨hbin_an, hbin_ts⟩ := taylorSeries_one_add_cpow γ
  exact exists_pos_hasSum_of_analyticAt (daeheePoly γ) (hbin_an.mul analyticAt_daeheeAnalyticKernel)
    (fun n ↦ by rw [taylorSeries_mul hbin_an analyticAt_daeheeAnalyticKernel, hbin_ts,
      taylorSeries_daeheeAnalyticKernel, ← daeheePoly_def])
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hz ↦ by
      simp [daeheeAnalyticKernel_of_ne_zero hz])

/-- Convergent punctured-disk exponential generating expansion for `polyDaeheePoly`. -/
theorem exists_pos_hasSum_polyDaeheePoly (k : ℤ) (γ : ℂ) : ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ →
    ‖z‖ < R → HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * polyDaeheePoly k γ n)
      ((1 + z) ^ γ *
        (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z)))) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_gabpdp (m := 1)
    (a := 0) (lam := 1) ((isRegularOrder_iff_of_one_le le_rfl 0 1).mpr (Or.inl rfl)) k γ 0
  exact ⟨R, hR, fun z hz0 hzR ↦ by simpa [special_case_4 k γ 1] using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `polyBernoulliSecondKind`. -/
theorem exists_pos_hasSum_polyBernoulliSecondKind (k : ℤ) (γ : ℂ) : ∃ R > (0 : ℝ), ∀ z : ℂ,
    0 < ‖z‖ → ‖z‖ < R → HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) *
      polyBernoulliSecondKind k γ n)
        ((1 + z) ^ γ *
          (Complex.polylog (k : ℂ) (1 - Complex.exp (-z)) / Complex.log (1 + z))) := by
  obtain ⟨hbin_an, hbin_ts⟩ := taylorSeries_one_add_cpow γ
  obtain ⟨hinvD_an, hinvD_ts⟩ := taylorSeries_inv_of_eq_one analyticAt_daeheeAnalyticKernel
    taylorSeries_daeheeAnalyticKernel constantCoeff_daehee
  refine exists_pos_hasSum_of_analyticAt (polyBernoulliSecondKind k γ)
    ((hbin_an.mul (analyticAt_polylogQuotientAnalytic k)).mul hinvD_an) (fun n ↦ ?_)
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hz ↦ ?_)
  · change (n.factorial : ℂ) * coeff n (taylorSeries
      ((fun z ↦ (1 + z) ^ γ) * polylogQuotientAnalytic k * fun z ↦ 1 / daeheeAnalyticKernel z)
        0) = _
    rw [taylorSeries_mul (hbin_an.mul (analyticAt_polylogQuotientAnalytic k)) hinvD_an,
      taylorSeries_mul hbin_an (analyticAt_polylogQuotientAnalytic k), hbin_ts,
      taylorSeries_polylogQuotientAnalytic, hinvD_ts, ← polyBernoulliSecondKind_def]
  · dsimp only [Pi.mul_apply]; rw [polylogQuotientAnalytic_of_ne_zero k hz,
      daeheeAnalyticKernel_of_ne_zero hz, one_div_div, mul_assoc, div_mul_div_cancel₀ hz]

/-- Convergent punctured-disk exponential generating expansion for `genApostolBernoulliPoly`. -/
theorem exists_pos_hasSum_genApostolBernoulliPoly {m : ℕ} {a lam : ℂ}
    (ha : IsRegularOrder m a lam) (η : ℂ) : ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genApostolBernoulliPoly m a η lam n)
        (Complex.exp (η * z) * (z ^ m / complexApostolDenom m lam z) ^ a) := by
  obtain ⟨hexp_an, hexp_ts⟩ := analyticAt_and_taylorSeries_rescale_exp η
  obtain ⟨K, hK_an, hK_ts, hK_ev⟩ := exists_analytic_apostolKernelPow ha
  refine exists_pos_hasSum_of_analyticAt (genApostolBernoulliPoly m a η lam)
    (hexp_an.mul hK_an) (fun n ↦ ?_) (hK_ev.mono fun _ hz ↦ by simp [hz])
  change (n.factorial : ℂ) * coeff n (taylorSeries ((fun z ↦ Complex.exp (η * z)) * K) 0) = _
  rw [taylorSeries_mul hexp_an hK_an, hexp_ts, hK_ts,
    ← genApostolBernoulliSeries_def, ← genApostolBernoulliPoly_def]

/-! ### Compiling counterexamples for source discrepancies -/

private lemma exists_analyticOnNhd_of_summable {c : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hs : Summable fun n : ℕ ↦ (r : ℂ) ^ n / (n.factorial : ℂ) * c n) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧ ∀ z ∈ Metric.ball (0 : ℂ) r,
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n) (F z) := by
  let ρ : ℝ≥0 := ⟨r, hr.le⟩
  have hρ : (0 : ℝ≥0∞) < ρ := ENNReal.coe_pos.mpr (by exact_mod_cast hr)
  let p := ofScalars ℂ fun n ↦ c n / (n.factorial : ℂ)
  have hrad : (ρ : ℝ≥0∞) ≤ p.radius := by
    have ht := hs.tendsto_atTop_zero.norm; rw [norm_zero] at ht
    exact p.le_radius_of_tendsto (r := ρ) (l := 0) (ht.congr fun n ↦ by
      dsimp only [p]; rw [ofScalars_norm, norm_div, norm_mul, norm_div, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_natCast,
        show (ρ : ℝ) = r from rfl]; ring)
  have hp : HasFPowerSeriesOnBall p.sum p 0 ρ :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le hρ hrad)).mono hρ hrad
  have hmem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) : z ∈ Metric.eball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right] at hz; rw [Metric.mem_eball, edist_zero_right,
      ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hz
  refine ⟨p.sum, fun z hz ↦ hp.analyticOnNhd z (hmem hz), fun z hz ↦ ?_⟩
  have hsum := hp.hasSum (hmem hz); rw [zero_add] at hsum
  exact hsum.congr_fun fun n ↦ by rw [ofScalars_apply_eq, smul_eq_mul]; ring

/-- Outside `IsRegularOrder` (at $k = 1, m = 1, \gamma = 0, \eta = 0, \lambda = 2, a = -1$), the
GABPDP generating function has a pole at $z = 0$ and admits no convergent Maclaurin expansion on
any punctured disk $0 < \lVert z \rVert < R$. -/
theorem not_exists_hasSum_gabpdp_irregular :
    ¬ ∃ (R : ℝ) (c : ℕ → ℂ), 0 < R ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n)
        ((1 + z) ^ (0 : ℂ) *
          (Complex.log (1 + z) / Complex.polylog 1 (1 - Complex.exp (-z))) *
          Complex.exp ((0 : ℂ) * z) * (z ^ 1 / complexApostolDenom 1 2 z) ^ (-1 : ℂ)) := by
  rintro ⟨R, c, hR, hsum⟩
  have hr_pos : 0 < R / 2 := half_pos hR
  have hr_norm : ‖((R / 2 : ℝ) : ℂ)‖ = R / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  obtain ⟨F, hF_an, hF_sum⟩ := exists_analyticOnNhd_of_summable hr_pos
    (hsum ((R / 2 : ℝ) : ℂ) (by linarith) (by linarith)).summable
  let g₁ : ℂ → ℂ := fun z ↦ z * F z
  let g₂ : ℂ → ℂ := fun z ↦ daeheeAnalyticKernel z * (2 * Complex.exp z - 1)
  have hg₁ : ContinuousAt (fun x : ℝ ↦ g₁ x) 0 :=
    (continuousAt_id.mul (hF_an 0 (Metric.mem_ball_self hr_pos)).continuousAt).comp_of_eq
      Complex.continuous_ofReal.continuousAt Complex.ofReal_zero
  have hg₂ : ContinuousAt (fun x : ℝ ↦ g₂ x) 0 :=
    (analyticAt_daeheeAnalyticKernel.continuousAt.mul
      (((analyticAt_const (v := (2 : ℂ))).mul analyticAt_cexp).sub
        analyticAt_const).continuousAt).comp_of_eq
      Complex.continuous_ofReal.continuousAt Complex.ofReal_zero
  have hev : (fun x : ℝ ↦ g₁ x) =ᶠ[𝓝[>] (0 : ℝ)] fun x : ℝ ↦ g₂ x := by
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with x ⟨hx0, hxr⟩
    have hx_norm : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
    have h1sub_norm : ‖1 - Complex.exp (-(x : ℂ))‖ < 1 := by
      have hc : 1 - Complex.exp (-(x : ℂ)) = ((1 - Real.exp (-x) : ℝ) : ℂ) := by push_cast; rfl
      have hlt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith [Real.exp_pos (-x)]
    have hpoly1 : Complex.polylog 1 (1 - Complex.exp (-(x : ℂ))) = (x : ℂ) := by
      have hexpC : Complex.exp (-(x : ℂ)) = ((Real.exp (-x) : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.polylog_one_eq h1sub_norm, sub_sub_cancel, hexpC,
        ← Complex.ofReal_log (Real.exp_pos (-x)).le, Real.log_exp, Complex.ofReal_neg, neg_neg]
    have heq := (hF_sum (x : ℂ) (by rw [Metric.mem_ball, dist_zero_right, hx_norm]; exact hxr)
      ).unique (hsum (x : ℂ) (by linarith) (by linarith))
    have hd : complexApostolDenom 1 2 (x : ℂ) = 2 * Complex.exp (x : ℂ) - 1 :=
      complexApostolDenom_one_left 2 (x : ℂ)
    have hzx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
    dsimp only [g₁, g₂]
    rw [heq, Complex.cpow_zero, one_mul, zero_mul, Complex.exp_zero, mul_one, hpoly1, pow_one,
      hd, Complex.cpow_neg, Complex.cpow_one, inv_div, daeheeAnalyticKernel_of_ne_zero hzx]
    field_simp [hzx]
  have h01 := tendsto_nhds_unique (hg₁.continuousWithinAt.tendsto.congr' hev)
    hg₂.continuousWithinAt.tendsto
  have hd0 : daeheeAnalyticKernel 0 = 1 := by
    rw [← constantCoeff_taylorSeries daeheeAnalyticKernel, taylorSeries_daeheeAnalyticKernel,
      constantCoeff_daehee]
  dsimp only [g₁, g₂] at h01
  rw [Complex.ofReal_zero, zero_mul, hd0, Complex.exp_zero, mul_one] at h01; norm_num at h01

/-- At $x = 4$, $|4| < 2\pi$ holds yet the Euler generating series
$\sum_{n=0}^{\infty} \frac{4^n}{n!} E_n(0)$ fails to be summable, showing that convergence does
not extend beyond radius $\pi$ to $|x| < 2\pi$. -/
theorem not_summable_euler_at_four : |(4 : ℝ)| < 2 * Real.pi ∧
    ¬ Summable (fun n : ℕ ↦ (4 : ℂ) ^ n / (n.factorial : ℂ) *
      Polynomial.aeval (0 : ℂ) (Polynomial.euler n)) := by
  refine ⟨by rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [Real.pi_gt_three], fun hs ↦ ?_⟩
  obtain ⟨F, hF_an, hF_sum⟩ := exists_analyticOnNhd_of_summable (by norm_num : (0 : ℝ) < 4)
    (by simpa using hs)
  let H : ℂ → ℂ := fun z ↦ (Complex.exp z + 1) * F z - 2
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) 4) := fun z hz ↦
    ((analyticAt_cexp.add analyticAt_const).mul (hF_an z hz)).sub analyticAt_const
  have hH_ev : H =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Real.pi_pos] with z hz
    have hz_pi : ‖z‖ < Real.pi := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have heq := (hF_sum z (Metric.ball_subset_ball Real.pi_lt_four.le hz)).unique
      ((hasSum_aeval_euler_mul_pow_div_factorial (0 : ℂ) hz_pi).congr_fun fun n ↦ by ring)
    dsimp only [H, Pi.zero_apply]; rw [heq, eulerGenKernel_def, zero_mul, Complex.exp_zero,
      mul_one, mul_div_cancel₀ _ (Complex.exp_add_one_ne_zero_of_norm_lt_pi hz_pi), sub_self]
  have hzI_mem : Real.pi * Complex.I ∈ Metric.ball (0 : ℂ) 4 := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]; exact Real.pi_lt_four
  have hzI_zero := hH_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) 4).isPreconnected (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 4))
    hH_ev hzI_mem
  dsimp only [H] at hzI_zero; rw [Complex.exp_pi_mul_I] at hzI_zero; norm_num at hzI_zero

end Papers.arxiv_2104_02812
