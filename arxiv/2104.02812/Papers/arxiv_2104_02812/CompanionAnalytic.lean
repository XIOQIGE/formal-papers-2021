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

public import Papers.arxiv_2104_02812.AnalyticGenerating
public import Papers.arxiv_2104_02812.CompanionFamilies
public import Papers.arxiv_2104_02812.Section3Summation

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.ExtractZeros

/-!
# Analytic Generating Expansions for Companion Families and Bivariate GABPDP

Convergent punctured-disk exponential generating expansions for the Section 1 companion families
(`\eqref{e1.3}`–`\eqref{e1.4}`, `\eqref{e1.7}`–`\eqref{e1.8}`, `\eqref{e1.12}`-bis,
`\eqref{e1.13}`, `\eqref{e1.15}`–`\eqref{e1.16}`, `\eqref{e1.18}`–`\eqref{e1.19}`), the Table 1
(`\label{tab:table1}`, Rows II, III, V, VI) Apostol–Euler and Apostol–Genocchi poly-Daehee and
Daehee families, and the bivariate double-series expansion (`\eqref{E3.3}`) for generalized
Apostol–Bernoulli poly-Daehee polynomials, proved under standard Lean axioms.

## Main declarations

- `hasSum_genEulerPoly_one`, `hasSum_genEulerNumber_one`, `hasSum_genBernoulliPoly_one`,
  `hasSum_genBernoulliNumber_one`: convergent Euler (`\lVert z \rVert < \pi`) and Bernoulli
  (`\lVert z \rVert < 2\pi`) generating series (`\eqref{e1.3}`–`\eqref{e1.6}`).
- `exists_pos_hasSum_higherOrderPolyBernoulliPoly`, `exists_pos_hasSum_polyBernoulliPoly`,
  `exists_pos_hasSum_polyBernoulliNumber`, `exists_pos_hasSum_polyDaeheeNumber`: punctured-disk
  `HasSum` expansions for higher-order and first-order poly-Bernoulli families and poly-Daehee
  numbers (`\eqref{e1.7}`–`\eqref{e1.8}`, `\eqref{e1.10}`).
- `exists_pos_hasSum_genBernoulliPoly`, `exists_pos_hasSum_genBernoulliNumber`,
  `exists_pos_hasSum_genApostolBernoulliNumber`: punctured-disk `HasSum` expansions for order-$a$
  generalized Bernoulli and Apostol–Bernoulli families (`\eqref{e1.12}`, `\eqref{e1.14}`,
  `\eqref{e1.23}`).
- `exists_pos_hasSum_genApostolEulerPoly`, `exists_pos_hasSum_genApostolEulerNumber`,
  `exists_pos_hasSum_genEulerPoly`, `exists_pos_hasSum_genEulerNumber`: punctured-disk `HasSum`
  expansions for order-$a$ generalized Apostol–Euler and Euler families
  (`\eqref{e1.13}`, `\eqref{e1.15}`, `\eqref{e1.18}`).
- `exists_pos_hasSum_genApostolGenocchiPoly`, `exists_pos_hasSum_genApostolGenocchiPoly_natCast`,
  `exists_pos_hasSum_genApostolGenocchiPoly_neg_one`,
  `exists_pos_hasSum_genApostolGenocchiPoly_neg_one_intCast`,
  `exists_pos_hasSum_genApostolGenocchiPoly_neg_one_real`, `exists_pos_hasSum_genGenocchiPoly`,
  `exists_pos_hasSum_genGenocchiNumber`: punctured-disk `HasSum` expansions for order-$a$
  generalized Apostol–Genocchi and Genocchi families (`\eqref{e1.12}`-bis, `\eqref{e1.16}`,
  `\eqref{e1.19}`).
- `exists_pos_hasSum_apostolEulerPolyDaehee`, `exists_pos_hasSum_apostolEulerDaehee`,
  `exists_pos_hasSum_apostolGenocchiPolyDaehee`,
  `exists_pos_hasSum_apostolGenocchiPolyDaehee_natCast`,
  `exists_pos_hasSum_apostolGenocchiPolyDaehee_neg_one`,
  `exists_pos_hasSum_apostolGenocchiPolyDaehee_neg_one_intCast`,
  `exists_pos_hasSum_apostolGenocchiDaehee`,
  `exists_pos_hasSum_apostolGenocchiDaehee_natCast`,
  `exists_pos_hasSum_apostolGenocchiDaehee_neg_one`,
  `exists_pos_hasSum_apostolGenocchiDaehee_neg_one_intCast`: Table 1 (`\label{tab:table1}`,
  Rows II, III, V, VI) punctured-disk `HasSum` expansions.
- `exists_pos_tsum_bivar_gabpdp`: bivariate convergent `tsum` expansion (`\eqref{E3.3}`) for
  `gabpdp` on `IsRegularOrder`.
-/

public section

open Filter Finset Function PowerSeries TauCeti Topology
open FormalMultilinearSeries (ofScalars ofScalars_norm ofScalars_apply_eq coeff_ofScalars
  apply_eq_prod_smul_coeff)
open scoped NNReal ENNReal

namespace Papers.arxiv_2104_02812

/-! ### Private Maclaurin, quotient, and branch-cut helpers -/

private lemma constantCoeff_taylorSeries (f : ℂ → ℂ) : constantCoeff (taylorSeries f 0) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_taylorSeries, Function.iterate_zero_apply]

private lemma taylorSeries_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f - g) 0 = taylorSeries f 0 - taylorSeries g 0 := by
  rw [show f - g = f + (fun _ ↦ (-1 : ℂ)) * g from funext fun _ ↦ by simp [sub_eq_add_neg],
    taylorSeries_add hf (analyticAt_const.mul hg), taylorSeries_mul analyticAt_const hg,
    taylorSeries_const, map_neg, map_one, neg_one_mul, sub_eq_add_neg]

private lemma taylorSeries_comp {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hg0 : g 0 = 0) : taylorSeries (f ∘ g) 0 = (taylorSeries f 0).subst (taylorSeries g 0) := by
  have hg_const : constantCoeff (taylorSeries g 0) = 0 := (constantCoeff_taylorSeries g).trans hg0
  ext N
  let c : ℕ → ℂ := fun j ↦ (swap dslope 0)^[j] f 0
  let q : ℂ → ℂ := (swap dslope 0)^[N + 1] f
  have hq_an : AnalyticAt ℂ (q ∘ g) 0 := (hf.iterate_dslope (N + 1)).comp_of_eq hg hg0
  have hsum : ∀ M : ℕ, AnalyticAt ℂ (fun z ↦ ∑ j ∈ Finset.range M, c j * g z ^ j) 0 ∧
      taylorSeries (fun z ↦ ∑ j ∈ Finset.range M, c j * g z ^ j) 0 =
        ∑ j ∈ Finset.range M, taylorSeries (fun z ↦ c j * g z ^ j) 0 := fun M ↦ by
    induction M with
    | zero => exact ⟨analyticAt_const, by simp⟩
    | succ M ih =>
      have hM : AnalyticAt ℂ (fun z ↦ c M * g z ^ M) 0 := analyticAt_const.mul (hg.pow M)
      rw [show (fun z ↦ ∑ j ∈ Finset.range (M + 1), c j * g z ^ j) =
          (fun z ↦ ∑ j ∈ Finset.range M, c j * g z ^ j) + fun z ↦ c M * g z ^ M from
        funext fun _ ↦ Finset.sum_range_succ _ M]
      exact ⟨ih.1.add hM, by rw [taylorSeries_add ih.1 hM, ih.2, Finset.sum_range_succ]⟩
  obtain ⟨hsum_an, hsum_ts⟩ := hsum (N + 1)
  have hfg_eq : f ∘ g = (fun z ↦ ∑ j ∈ Finset.range (N + 1), c j * g z ^ j) +
      g ^ (N + 1) * (q ∘ g) := funext fun z ↦ by
    have h := sum_add_pow_sub_smul_iterate_dslope f 0 (g z) (N + 1)
    simp only [sub_zero, smul_eq_mul] at h
    dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, c, q]
    rw [← h]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hpow_zero : ∀ {n d : ℕ}, n < d → coeff n (taylorSeries g 0 ^ d) = 0 := fun hd ↦
    coeff_of_lt_order _ ((Nat.cast_lt.mpr hd).trans_le
      (le_order_pow_of_constantCoeff_eq_zero _ hg_const))
  have hrem : coeff N (taylorSeries (g ^ (N + 1) * (q ∘ g)) 0) = 0 := by
    rw [taylorSeries_mul (hg.pow (N + 1)) hq_an, taylorSeries_pow hg (N + 1), coeff_mul]
    exact Finset.sum_eq_zero fun pq hpq ↦ by
      rw [hpow_zero (by have := Finset.mem_antidiagonal.mp hpq; omega), zero_mul]
  rw [hfg_eq, taylorSeries_add hsum_an ((hg.pow (N + 1)).mul hq_an), map_add, hrem, add_zero,
    hsum_ts, map_sum, coeff_subst' (HasSubst.of_constantCoeff_zero' hg_const),
    finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change coeff N (taylorSeries ((fun _ ↦ c j) * g ^ j) 0) = _
    rw [taylorSeries_mul analyticAt_const (hg.pow j), taylorSeries_const, taylorSeries_pow hg j,
      coeff_C_mul, coeff_taylorSeries, smul_eq_mul]
  · intro d hd; simp only [Function.mem_support, Finset.mem_coe, Finset.mem_range] at hd ⊢
    by_contra hle; exact hd (by rw [hpow_zero (by omega), smul_zero])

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

private lemma exists_pos_polylog_one_eq :
    ∃ R > (0 : ℝ), ∀ z : ℂ, ‖z‖ < R →
      Complex.polylog ((1 : ℤ) : ℂ) (1 - Complex.exp (-z)) = z := by
  have hcont : ContinuousAt (fun z : ℂ ↦ ‖1 - Complex.exp (-z)‖) 0 :=
    continuous_norm.continuousAt.comp
      (continuousAt_const.sub (Complex.continuous_exp.continuousAt.comp continuousAt_neg))
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hcont.eventually (gt_mem_nhds (by simp : ‖(1 : ℂ) - Complex.exp (-0)‖ < 1)))
  refine ⟨min r₁ Real.pi, lt_min hr₁ Real.pi_pos, fun z hz ↦ ?_⟩
  have h1 : ‖1 - Complex.exp (-z)‖ < 1 :=
    hball z (by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hz (min_le_left _ _))
  obtain ⟨him1, him2⟩ := abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm (-z))
    (by rw [norm_neg]; exact lt_of_lt_of_le hz (min_le_right _ _)))
  rw [Int.cast_one, Complex.polylog_one_eq h1, sub_sub_cancel, Complex.log_exp him1 him2.le,
    neg_neg]

private lemma exists_analytic_polyBernoulliKernel (k : ℤ) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B 0 ∧
      taylorSeries B 0 =
        PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.intPolyBernoulliCSeries k) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        B z = Complex.polylog (k : ℂ) (1 - Complex.exp (-z)) / (Complex.exp z - 1) := by
  have ha0 : IsRegularOrder 1 0 1 := (isRegularOrder_iff_of_one_le le_rfl 0 1).mpr (Or.inl rfl)
  have ha1 : IsRegularOrder 1 1 1 := (isRegularOrder_iff_of_one_le le_rfl 1 1).mpr (Or.inl rfl)
  let P : ℂ → ℂ := complexGabpdpGenFun k 1 0 0 0 1
  let Q : ℂ → ℂ := complexGabpdpGenFun 1 1 1 0 0 1
  have hP_an : AnalyticAt ℂ P 0 := analyticAt_complexGabpdpGenFun ha0 k 0 0
  have hQ_an : AnalyticAt ℂ Q 0 := analyticAt_complexGabpdpGenFun ha1 1 0 0
  have hP_ts : taylorSeries P 0 = polyDaeheeKernel ℂ k := by
    rw [taylorSeries_complexGabpdpGenFun ha0, gabpdpSeries_def, PowerSeries.binomialSeries_zero,
      one_mul, PowerSeries.rescale_zero, RingHom.coe_comp, Function.comp_apply,
      PowerSeries.constantCoeff_exp, map_one, mul_one, apostolKernelPow_zero (Or.inl le_rfl),
      mul_one]
  have hQ_ts : taylorSeries Q 0 = PowerSeries.daehee ℂ * bernoulliPowerSeries ℂ := by
    rw [taylorSeries_complexGabpdpGenFun ha1, special_case_2, PowerSeries.binomialSeries_zero,
      one_mul, polyDaeheeKernel_one ℂ, PowerSeries.rescale_zero, RingHom.coe_comp,
      Function.comp_apply, PowerSeries.constantCoeff_exp, map_one, mul_one]
  have hP0 : P 0 = 1 := by
    rw [← constantCoeff_taylorSeries P, hP_ts, constantCoeff_polyDaeheeKernel]
  refine ⟨Q / P, hQ_an.div hP_an (hP0.symm ▸ one_ne_zero), ?_, ?_⟩
  · have hmul := taylorSeries_congr (show ((Q / P) * P) =ᶠ[𝓝 0] Q by
      filter_upwards [hP_an.continuousAt.eventually_ne (hP0.symm ▸ one_ne_zero)] with z hz
      exact div_mul_cancel₀ _ hz)
    rw [taylorSeries_mul (hQ_an.div hP_an (hP0.symm ▸ one_ne_zero)) hP_an, hP_ts, hQ_ts] at hmul
    have hu : IsUnit (polyDaeheeKernel ℂ k) :=
      isUnit_iff_constantCoeff.mpr ((constantCoeff_polyDaeheeKernel ℂ k).symm ▸ isUnit_one)
    refine hu.mul_right_cancel (hmul.trans ?_)
    calc PowerSeries.daehee ℂ * bernoulliPowerSeries ℂ
        = (polyDaeheeKernel ℂ k * polylogOneSubExpNegOverX ℂ k) * bernoulliPowerSeries ℂ := by
          rw [polyDaeheeKernel_mul_polylogOneSubExpNegOverX]
      _ = (PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.intPolyBernoulliCSeries k) *
            (PowerSeries.hypergeomExpTail ℂ 1 * bernoulliPowerSeries ℂ)) *
              polyDaeheeKernel ℂ k := by
          rw [polylogOneSubExpNegOverX_def]; ring
      _ = PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.intPolyBernoulliCSeries k) *
            polyDaeheeKernel ℂ k := by
          rw [hypergeomExpTail_one_mul_bernoulliPowerSeries, mul_one]
  · obtain ⟨R₀, hR₀, hpoly⟩ := exists_pos_polylog_one_eq
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds (0 : ℂ) (lt_min hR₀ one_pos)), self_mem_nhdsWithin] with z hzR hz0
    rw [dist_zero_right] at hzR
    have h1z : (1 : ℂ) + z ≠ 0 := fun h ↦ by
      have : z = -1 := eq_neg_of_add_eq_zero_right h
      rw [this, norm_neg, norm_one] at hzR
      exact lt_irrefl 1 (lt_of_lt_of_le hzR (min_le_right _ _))
    have hlog : Complex.log (1 + z) ≠ 0 := fun h ↦
      hz0 (by simpa [h] using (Complex.exp_log h1z).symm)
    have hp1 : Complex.polylog ((1 : ℤ) : ℂ) (1 - Complex.exp (-z)) = z :=
      hpoly z (lt_of_lt_of_le hzR (min_le_left _ _))
    dsimp only [Pi.div_apply, Q, P]
    rw [complexGabpdpGenFun_of_ne_zero 1 1 1 0 0 1 hz0,
      complexGabpdpGenFun_of_ne_zero k 1 0 0 0 1 hz0]
    simp only [Complex.cpow_zero, Complex.cpow_one, one_mul, zero_mul, Complex.exp_zero, mul_one,
      pow_one, complexApostolDenom_one_left]
    rw [hp1, div_mul_div_cancel₀ hz0, div_div_eq_mul_div, div_mul_eq_mul_div,
      mul_comm (Complex.log (1 + z)), div_div, mul_div_mul_right _ _ hlog]

private lemma exists_analytic_bernoulliKernel :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ taylorSeries K 0 = bernoulliPowerSeries ℂ ∧ K 0 = 1 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), K z = z / (Complex.exp z - 1) := by
  obtain ⟨B, hB_an, hB_ts, hB_ev⟩ := exists_analytic_polyBernoulliKernel 1
  have hts : taylorSeries B 0 = bernoulliPowerSeries ℂ := by
    rw [hB_ts]; ext n
    rw [coeff_map, coeff_intPolyBernoulliCSeries, Bernoulli.intPolyBernoulliC_one_left]
    simp [bernoulliPowerSeries, div_eq_mul_inv]
  obtain ⟨R₀, hR₀, hpoly⟩ := exists_pos_polylog_one_eq
  refine ⟨B, hB_an, hts, by
    rw [← constantCoeff_taylorSeries B, hts, ← PowerSeries.apostolBernoulliNumberSeries_one,
      PowerSeries.constantCoeff_apostolBernoulliNumberSeries]; simp, ?_⟩
  filter_upwards [hB_ev, eventually_nhdsWithin_of_eventually_nhds
    (Metric.ball_mem_nhds (0 : ℂ) hR₀)] with z hBz hzR
  rw [dist_zero_right] at hzR; rw [hBz, hpoly z hzR]

private lemma const_mul_cpow_eventuallyEq {c : ℂ} (hc : c ∈ Complex.slitPlane)
    {u : ℂ → ℂ} (hu_cont : ContinuousAt u 0) (hu0 : u 0 = 1) (a : ℂ) :
    (fun z ↦ (c * u z) ^ a) =ᶠ[𝓝 0] fun z ↦ c ^ a * (u z) ^ a := by
  have hc0 : c ≠ 0 := Complex.slitPlane_ne_zero hc
  have him_lt : |(Complex.log c).im| < Real.pi := abs_lt.mpr
    ⟨Complex.neg_pi_lt_log_im c, lt_of_le_of_ne (Complex.log_im_le_pi c)
      (by rw [Complex.log_im]; exact (Complex.mem_slitPlane_iff_arg.mp hc).1)⟩
  have hev_im : ∀ᶠ z in 𝓝 0, |(Complex.log (u z)).im| < Real.pi - |(Complex.log c).im| :=
    (continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp
      ((analyticAt_id.clog Complex.one_mem_slitPlane).continuousAt.comp_of_eq
        hu_cont hu0))).eventually (gt_mem_nhds (by simp [hu0, sub_pos.mpr him_lt]))
  filter_upwards [hu_cont.eventually_ne (hu0 ▸ one_ne_zero), hev_im] with z huz hzim
  obtain ⟨him1, him2⟩ := abs_lt (b := Real.pi).mp
    ((abs_add_le (Complex.log c).im (Complex.log (u z)).im).trans_lt (by linarith))
  have hlog_mul : Complex.log (c * u z) = Complex.log c + Complex.log (u z) := by
    rw [← show Complex.exp (Complex.log c + Complex.log (u z)) = c * u z by
      rw [Complex.exp_add, Complex.exp_log hc0, Complex.exp_log huz]]
    exact Complex.log_exp (by simpa using him1) (by simpa using him2.le)
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc0 huz), Complex.cpow_def_of_ne_zero hc0,
    Complex.cpow_def_of_ne_zero huz, hlog_mul, add_mul, Complex.exp_add]

private lemma neg_two_mul_ofReal_cpow {u : ℝ} (hu : 0 < u) (a : ℂ) :
    ((-2 : ℂ) * (u : ℂ)) ^ a = (-2 : ℂ) ^ a * (u : ℂ) ^ a := by
  have hlog_neg {x : ℝ} (hx : 0 < x) :
      Complex.log ((-x : ℝ) : ℂ) = (Real.log x : ℂ) + Real.pi * Complex.I := by
    rw [← show Complex.exp ((Real.log x : ℂ) + Real.pi * Complex.I) = ((-x : ℝ) : ℂ) by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx, Complex.exp_pi_mul_I]
      push_cast; ring]
    exact Complex.log_exp (by simp [Real.pi_pos]) (by simp)
  have hlog_prod : Complex.log ((-2 : ℂ) * (u : ℂ)) =
      Complex.log (-2 : ℂ) + Complex.log (u : ℂ) := by
    rw [show (-2 : ℂ) * (u : ℂ) = ((-(2 * u) : ℝ) : ℂ) by push_cast; ring,
      show (-2 : ℂ) = ((-(2 : ℝ) : ℝ) : ℂ) by norm_num, hlog_neg (by positivity),
      hlog_neg zero_lt_two, ← Complex.ofReal_log hu.le, Real.log_mul two_ne_zero hu.ne']
    push_cast; ring
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) huC),
    Complex.cpow_def_of_ne_zero (by norm_num), Complex.cpow_def_of_ne_zero huC,
    hlog_prod, add_mul, Complex.exp_add]

private lemma neg_two_mul_div_exp_sub_one (z : ℂ) :
    (-2 : ℂ) * (z / (Complex.exp z - 1)) = 2 * z / ((-1 : ℂ) * Complex.exp z + 1) := by
  rw [mul_div_assoc', show (-2 : ℂ) * z = -(2 * z) by ring,
    show Complex.exp z - 1 = -((-1 : ℂ) * Complex.exp z + 1) by ring, neg_div_neg_eq]

private lemma apostolGenocchiFactor_natCast (r : ℕ) (lam z : ℂ) :
    (if lam = -1 then (-2 : ℂ) ^ (r : ℂ) * (z / (Complex.exp z - 1)) ^ (r : ℂ)
      else (2 * z / (lam * Complex.exp z + 1)) ^ (r : ℂ)) =
    (2 * z / (lam * Complex.exp z + 1)) ^ (r : ℂ) := by
  rcases eq_or_ne lam (-1) with rfl | hlam
  · simp only [↓reduceIte, Complex.cpow_natCast, ← mul_pow, neg_two_mul_div_exp_sub_one]
  · simp [hlam]

private lemma apostolGenocchiFactor_neg_one_intCast (j : ℤ) (z : ℂ) :
    (-2 : ℂ) ^ (j : ℂ) * (z / (Complex.exp z - 1)) ^ (j : ℂ) =
    (2 * z / ((-1 : ℂ) * Complex.exp z + 1)) ^ (j : ℂ) := by
  rw [Complex.cpow_intCast, Complex.cpow_intCast, ← mul_zpow, neg_two_mul_div_exp_sub_one,
    ← Complex.cpow_intCast]

private lemma exists_analytic_lam_exp_add_one {lam : ℂ} (hlam : lam ≠ -1) :
    ∃ d : ℂ → ℂ, AnalyticAt ℂ d 0 ∧ d 0 = lam + 1 ∧
      taylorSeries d 0 = PowerSeries.C lam * PowerSeries.exp ℂ + 1 ∧
      IsUnit (PowerSeries.C lam * PowerSeries.exp ℂ + 1) ∧
      ∀ z : ℂ, d z = lam * Complex.exp z + 1 := by
  have hlam1 : lam + 1 ≠ 0 := fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
  refine ⟨fun z ↦ lam * Complex.exp z + 1,
    (analyticAt_const.mul analyticAt_cexp).add analyticAt_const, by simp, ?_, ?_, fun _ ↦ rfl⟩
  · change taylorSeries ((fun _ ↦ lam) * Complex.exp + fun _ ↦ (1 : ℂ)) 0 = _
    rw [taylorSeries_add (analyticAt_const.mul analyticAt_cexp) analyticAt_const,
      taylorSeries_mul analyticAt_const analyticAt_cexp, taylorSeries_const,
      taylorSeries_complex_exp, taylorSeries_const, map_one]
  · rw [isUnit_iff_constantCoeff, map_add, map_mul, constantCoeff_C, constantCoeff_exp, mul_one,
      map_one]
    exact IsUnit.mk0 _ hlam1

/-! ### Classical Euler and poly-Bernoulli convergent generating expansions -/

/-- Convergent exponential generating series for `genEulerPoly 1 γ` (`\eqref{e1.3}`) on
$\lVert z \rVert < \pi$. -/
theorem hasSum_genEulerPoly_one (γ : ℂ) {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genEulerPoly 1 γ n)
      (2 * Complex.exp (γ * z) / (Complex.exp z + 1)) := by
  rw [← eulerGenKernel_def γ z]
  refine (hasSum_aeval_euler_mul_pow_div_factorial γ hz).congr_fun fun n ↦ ?_
  rw [genEulerPoly_one]; ring

/-- Convergent exponential generating series for `genEulerNumber 1` (`\eqref{e1.4}`) on
$\lVert z \rVert < \pi$. -/
theorem hasSum_genEulerNumber_one {z : ℂ} (hz : ‖z‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genEulerNumber 1 n)
      (2 / (Complex.exp z + 1)) := by
  simpa [genEulerNumber_def, genApostolEulerNumber_def, ← genEulerPoly_def] using
    hasSum_genEulerPoly_one (0 : ℂ) hz

/-- Convergent punctured-disk exponential generating expansion for `higherOrderPolyBernoulliPoly`
(`\eqref{e1.7}`, line 125). -/
theorem exists_pos_hasSum_higherOrderPolyBernoulliPoly (k : ℤ) (r : ℕ) (γ : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * higherOrderPolyBernoulliPoly k r γ n)
        (Complex.exp (γ * z) *
          (Complex.polylog (k : ℂ) (1 - Complex.exp (-z)) / (Complex.exp z - 1)) ^ r) := by
  obtain ⟨hexp_an, hexp_ts⟩ := analyticAt_and_taylorSeries_rescale_exp γ
  obtain ⟨B, hB_an, hB_ts, hB_ev⟩ := exists_analytic_polyBernoulliKernel k
  refine exists_pos_hasSum_of_analyticAt (higherOrderPolyBernoulliPoly k r γ)
    (hexp_an.mul (hB_an.pow r)) (fun n ↦ ?_) (hB_ev.mono fun z hz ↦ by simp [hz])
  change (n.factorial : ℂ) *
    coeff n (taylorSeries ((fun z ↦ Complex.exp (γ * z)) * B ^ r) 0) = _
  rw [taylorSeries_mul hexp_an (hB_an.pow r), taylorSeries_pow hB_an r, hexp_ts, hB_ts,
    ← higherOrderPolyBernoulliPoly_def]

/-- Convergent punctured-disk exponential generating expansion for `polyBernoulliPoly`
(`\eqref{e1.7}`). -/
theorem exists_pos_hasSum_polyBernoulliPoly (k : ℤ) (γ : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * polyBernoulliPoly k γ n)
        (Complex.exp (γ * z) *
          (Complex.polylog (k : ℂ) (1 - Complex.exp (-z)) / (Complex.exp z - 1))) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_higherOrderPolyBernoulliPoly k 1 γ
  exact ⟨R, hR, fun z hz0 hzR ↦ by
    simpa [higherOrderPolyBernoulliPoly_one_right, pow_one] using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `polyBernoulliNumber`
(`\eqref{e1.8}`). -/
theorem exists_pos_hasSum_polyBernoulliNumber (k : ℤ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * polyBernoulliNumber k n)
        (Complex.polylog (k : ℂ) (1 - Complex.exp (-z)) / (Complex.exp z - 1)) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_polyBernoulliPoly k 0
  exact ⟨R, hR, fun z hz0 hzR ↦ by simpa using hsum z hz0 hzR⟩

private lemma genBernoulliPoly_eq_genApostolBernoulliPoly (a γ : ℂ) (n : ℕ) :
    genBernoulliPoly a γ n = genApostolBernoulliPoly 1 a γ 1 n := by
  rw [genBernoulliPoly_eq_aeval_norlundBernoulli, genApostolBernoulliPoly_def,
    genApostolBernoulliSeries_one_lam_one, PowerSeries.coeff_norlundBernoulliPoly,
    Algebra.smul_def, map_inv₀, map_natCast,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

private lemma genBernoulliNumber_eq_genBernoulliPoly_zero (a : ℂ) (n : ℕ) :
    genBernoulliNumber a n = genBernoulliPoly a 0 n := by
  rw [genBernoulliNumber_eq_norlundBernoulliNumber, genBernoulliPoly_eq_aeval_norlundBernoulli,
    Polynomial.aeval_norlundBernoulli, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    simp [Nat.sub_ne_zero_of_lt hlt]
  · simp

/-- Convergent exponential generating series for `genBernoulliPoly 1 γ` (`\eqref{e1.5}`) on
$0 < \lVert z \rVert < 2\pi$. -/
theorem hasSum_genBernoulliPoly_one (γ : ℂ) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genBernoulliPoly 1 γ n)
      (Complex.exp (γ * z) * (z / (Complex.exp z - 1))) := by
  have h := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial γ hz
  rw [Bernoulli.bernoulliGenKernel_of_ne_zero γ hz0, mul_comm z, mul_div_assoc] at h
  exact h.congr_fun fun n ↦ by rw [genBernoulliPoly_one]; ring

/-- Convergent exponential generating series for `genBernoulliNumber 1` (`\eqref{e1.6}`) on
$0 < \lVert z \rVert < 2\pi$. -/
theorem hasSum_genBernoulliNumber_one {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genBernoulliNumber 1 n)
      (z / (Complex.exp z - 1)) := by
  simpa [genBernoulliNumber_eq_genBernoulliPoly_zero] using
    hasSum_genBernoulliPoly_one (0 : ℂ) hz0 hz

/-- Convergent punctured-disk exponential generating expansion for `polyDaeheeNumber`
(`\eqref{e1.10}`). -/
theorem exists_pos_hasSum_polyDaeheeNumber (k : ℤ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * polyDaeheeNumber k n)
        (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_polyDaeheePoly k 0
  exact ⟨R, hR, fun z hz0 hzR ↦ by simpa [polyDaeheeNumber_def] using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `genBernoulliPoly`
(`\eqref{e1.12}`). -/
theorem exists_pos_hasSum_genBernoulliPoly (a γ : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genBernoulliPoly a γ n)
        (Complex.exp (γ * z) * (z / (Complex.exp z - 1)) ^ a) := by
  have ha : IsRegularOrder 1 a 1 := (isRegularOrder_iff_of_one_le le_rfl a 1).mpr (Or.inl rfl)
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_genApostolBernoulliPoly ha γ
  exact ⟨R, hR, fun z hz0 hzR ↦ by
    simpa [genBernoulliPoly_eq_genApostolBernoulliPoly, pow_one, complexApostolDenom_one_left] using
      hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `genBernoulliNumber`
(`\eqref{e1.14}`). -/
theorem exists_pos_hasSum_genBernoulliNumber (a : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genBernoulliNumber a n)
        ((z / (Complex.exp z - 1)) ^ a) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_genBernoulliPoly a 0
  exact ⟨R, hR, fun z hz0 hzR ↦ by
    simpa [genBernoulliNumber_eq_genBernoulliPoly_zero] using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `genApostolBernoulliNumber`
(`\eqref{e1.23}`) on `IsRegularOrder`. -/
theorem exists_pos_hasSum_genApostolBernoulliNumber {m : ℕ} {a lam : ℂ}
    (ha : IsRegularOrder m a lam) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genApostolBernoulliNumber m a lam n)
        ((z ^ m / complexApostolDenom m lam z) ^ a) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_genApostolBernoulliPoly ha 0
  exact ⟨R, hR, fun z hz0 hzR ↦ by
    simpa [genApostolBernoulliNumber_def] using hsum z hz0 hzR⟩

/-! ### Order-$a$ generalized Apostol–Euler and Euler convergent expansions -/

private lemma exists_analytic_apostolEulerKernelPow (a : ℂ) {lam : ℂ} (hlam : lam ≠ -1)
    (hreg : lam + 1 ∈ Complex.slitPlane ∨ ∃ k : ℤ, a = k) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ taylorSeries K 0 = apostolEulerKernelPow a lam ∧
      K =ᶠ[𝓝 0] fun z ↦ (2 / (lam * Complex.exp z + 1)) ^ a := by
  have hlam1 : lam + 1 ≠ 0 := fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
  obtain ⟨d, hd_an, hd0, hd_ts, hunit, hd_eq⟩ := exists_analytic_lam_exp_add_one hlam
  let u : ℂ → ℂ := fun z ↦ (lam + 1) / d z
  have hu_an : AnalyticAt ℂ u 0 := analyticAt_const.div hd_an (hd0.symm ▸ hlam1)
  have hu0 : u 0 = 1 := by dsimp only [u]; rw [hd0, div_self hlam1]
  have hu_ts : taylorSeries u 0 = normApostolEulerSeries lam := by
    have hts := taylorSeries_congr (show (d * u) =ᶠ[𝓝 0] fun _ ↦ lam + 1 by
      filter_upwards [hd_an.continuousAt.eventually_ne (hd0.symm ▸ hlam1)] with z hdz
      exact mul_div_cancel₀ _ hdz)
    rw [taylorSeries_mul hd_an hu_an, hd_ts, taylorSeries_const] at hts
    refine hunit.mul_left_cancel (hts.trans ?_)
    rw [normApostolEulerSeries_def, mul_left_comm, PowerSeries.mul_apostolEulerNumberSeries hlam,
      ← map_ofNat PowerSeries.C 2, ← map_mul, div_mul_cancel₀ _ two_ne_zero]
  obtain ⟨hua_an, hua_ts⟩ := taylorSeries_cpow_of_eq_one hu_an hu0 a
  refine ⟨fun z ↦ (2 / (lam + 1)) ^ a * (u z) ^ a, analyticAt_const.mul hua_an, ?_, ?_⟩
  · change taylorSeries ((fun _ ↦ (2 / (lam + 1)) ^ a) * fun z ↦ (u z) ^ a) 0 = _
    rw [taylorSeries_mul analyticAt_const hua_an, taylorSeries_const, hua_ts, hu_ts,
      apostolEulerKernelPow_of_ne_neg_one hlam]
  · have hquot : ∀ᶠ z in 𝓝 0, (2 / (lam + 1)) * u z = 2 / (lam * Complex.exp z + 1) :=
      Filter.Eventually.of_forall fun z ↦ by dsimp only [u]; rw [hd_eq, div_mul_div_cancel₀ hlam1]
    rcases hreg with hsp | ⟨k, rfl⟩
    · have h2_sp : 2 / (lam + 1) ∈ Complex.slitPlane := by
        have hns : 0 < Complex.normSq (lam + 1) := Complex.normSq_pos.mpr hlam1
        rw [Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
        simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, zero_div, add_zero, zero_sub]
        rcases Complex.mem_slitPlane_iff.mp hsp with hre | him
        · exact Or.inl (div_pos (mul_pos two_pos hre) hns)
        · exact Or.inr (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero him) hns.ne'))
      filter_upwards [hquot, const_mul_cpow_eventuallyEq h2_sp hu_an.continuousAt hu0 a] with
        z hz1 hz2
      rw [← hz1, hz2]
    · filter_upwards [hquot] with z hz1
      rw [← hz1, Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast, mul_zpow]

/-- Convergent punctured-disk exponential generating expansion for `genApostolEulerPoly`
(`\eqref{e1.18}`). -/
theorem exists_pos_hasSum_genApostolEulerPoly (a γ : ℂ) {lam : ℂ} (hlam : lam ≠ -1)
    (hreg : lam + 1 ∈ Complex.slitPlane ∨ ∃ k : ℤ, a = k) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genApostolEulerPoly a γ lam n)
        (Complex.exp (γ * z) * (2 / (lam * Complex.exp z + 1)) ^ a) := by
  obtain ⟨hexp_an, hexp_ts⟩ := analyticAt_and_taylorSeries_rescale_exp γ
  obtain ⟨K, hK_an, hK_ts, hK_ev⟩ := exists_analytic_apostolEulerKernelPow a hlam hreg
  refine exists_pos_hasSum_of_analyticAt (genApostolEulerPoly a γ lam) (hexp_an.mul hK_an)
    (fun n ↦ ?_) (eventually_nhdsWithin_of_eventually_nhds (hK_ev.mono fun z hz ↦ by simp [hz]))
  change (n.factorial : ℂ) * coeff n (taylorSeries ((fun z ↦ Complex.exp (γ * z)) * K) 0) = _
  rw [taylorSeries_mul hexp_an hK_an, hexp_ts, hK_ts, ← genApostolEulerSeries_def,
    ← genApostolEulerPoly_def]

/-- Convergent punctured-disk exponential generating expansion for `genApostolEulerNumber`
(`\eqref{e1.15}`). -/
theorem exists_pos_hasSum_genApostolEulerNumber (a : ℂ) {lam : ℂ} (hlam : lam ≠ -1)
    (hreg : lam + 1 ∈ Complex.slitPlane ∨ ∃ k : ℤ, a = k) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genApostolEulerNumber a lam n)
        ((2 / (lam * Complex.exp z + 1)) ^ a) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_genApostolEulerPoly a 0 hlam hreg
  exact ⟨R, hR, fun z hz0 hzR ↦ by simpa [genApostolEulerNumber_def] using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `genEulerPoly`
(`\eqref{e1.13}`). -/
theorem exists_pos_hasSum_genEulerPoly (a γ : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genEulerPoly a γ n)
        (Complex.exp (γ * z) * (2 / (Complex.exp z + 1)) ^ a) := by
  have hsp : (1 : ℂ) + 1 ∈ Complex.slitPlane := by
    rw [show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num]
    exact Complex.ofReal_mem_slitPlane.mpr (by norm_num)
  obtain ⟨R, hR, hsum⟩ :=
    exists_pos_hasSum_genApostolEulerPoly a γ (by norm_num : (1 : ℂ) ≠ -1) (Or.inl hsp)
  exact ⟨R, hR, fun z hz0 hzR ↦ by simpa [genEulerPoly_def] using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `genEulerNumber`
(`\eqref{e1.15}`). -/
theorem exists_pos_hasSum_genEulerNumber (a : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genEulerNumber a n)
        ((2 / (Complex.exp z + 1)) ^ a) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_genEulerPoly a 0
  exact ⟨R, hR, fun z hz0 hzR ↦ by
    simpa [genEulerNumber_def, genApostolEulerNumber_def, ← genEulerPoly_def] using hsum z hz0 hzR⟩

/-! ### Order-$a$ generalized Apostol–Genocchi and Genocchi convergent expansions -/

private lemma exists_analytic_apostolGenocchiKernelPow {a lam : ℂ}
    (ha : IsRegularGenocchiOrder a lam) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ taylorSeries K 0 = apostolGenocchiKernelPow a lam ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        K z = if lam = -1 then (-2 : ℂ) ^ a * (z / (Complex.exp z - 1)) ^ a
          else (2 * z / (lam * Complex.exp z + 1)) ^ a := by
  rcases eq_or_ne lam (-1) with rfl | hlam
  · obtain ⟨K₁, hK₁_an, hK₁_ts, hK₁0, hK₁_eq⟩ := exists_analytic_bernoulliKernel
    obtain ⟨hKa_an, hKa_ts⟩ := taylorSeries_cpow_of_eq_one hK₁_an hK₁0 a
    refine ⟨fun z ↦ (-2 : ℂ) ^ a * (K₁ z) ^ a, analyticAt_const.mul hKa_an, ?_, ?_⟩
    · change taylorSeries ((fun _ ↦ (-2 : ℂ) ^ a) * fun z ↦ (K₁ z) ^ a) 0 = _
      rw [taylorSeries_mul analyticAt_const hKa_an, taylorSeries_const, hKa_ts, hK₁_ts,
        apostolGenocchiKernelPow_neg_one]
    · filter_upwards [hK₁_eq] with z hz; simp [hz]
  · rcases (isRegularGenocchiOrder_iff a lam).mp ha with rfl | ⟨r, rfl⟩
    · exact absurd rfl hlam
    · have hlam1 : lam + 1 ≠ 0 := fun h ↦ hlam (eq_neg_of_add_eq_zero_left h)
      obtain ⟨d, hd_an, hd0, hd_ts, hunit, hd_eq⟩ := exists_analytic_lam_exp_add_one hlam
      let g : ℂ → ℂ := fun z ↦ 2 * z / d z
      have hg_an : AnalyticAt ℂ g 0 :=
        (analyticAt_const.mul analyticAt_id').div hd_an (hd0.symm ▸ hlam1)
      have hg_ts : taylorSeries g 0 = PowerSeries.X * PowerSeries.apostolEulerNumberSeries lam := by
        have hts := taylorSeries_congr (show (d * g) =ᶠ[𝓝 0] fun z ↦ 2 * z by
          filter_upwards [hd_an.continuousAt.eventually_ne (hd0.symm ▸ hlam1)] with z hdz
          exact mul_div_cancel₀ _ hdz)
        rw [taylorSeries_mul hd_an hg_an, hd_ts,
          show (fun z : ℂ ↦ 2 * z) = (fun _ ↦ (2 : ℂ)) * fun z ↦ z from rfl,
          taylorSeries_mul analyticAt_const analyticAt_id', taylorSeries_const, taylorSeries_id,
          map_ofNat] at hts
        refine hunit.mul_left_cancel (hts.trans ?_)
        calc (2 : PowerSeries ℂ) * PowerSeries.X
            = ((PowerSeries.C lam * PowerSeries.exp ℂ + 1) *
                PowerSeries.apostolEulerNumberSeries lam) * PowerSeries.X := by
              rw [PowerSeries.mul_apostolEulerNumberSeries hlam]
          _ = (PowerSeries.C lam * PowerSeries.exp ℂ + 1) *
                (PowerSeries.X * PowerSeries.apostolEulerNumberSeries lam) := by ring
      refine ⟨g ^ r, hg_an.pow r, ?_, ?_⟩
      · rw [taylorSeries_pow hg_an r, hg_ts, apostolGenocchiKernelPow_of_ne_neg_one_natCast hlam r]
      · filter_upwards with z; dsimp only [Pi.pow_apply, g]
        rw [hd_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hlam, Complex.cpow_natCast]

/-- Convergent punctured-disk exponential generating expansion for `genApostolGenocchiPoly`
(`\eqref{e1.19}`) on `IsRegularGenocchiOrder`, using $(-2)^a \left(\frac{z}{e^z - 1}\right)^a$
at $\lambda = -1$. -/
theorem exists_pos_hasSum_genApostolGenocchiPoly {a lam : ℂ}
    (ha : IsRegularGenocchiOrder a lam) (γ : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genApostolGenocchiPoly a γ lam n)
        (Complex.exp (γ * z) *
          if lam = -1 then (-2 : ℂ) ^ a * (z / (Complex.exp z - 1)) ^ a
          else (2 * z / (lam * Complex.exp z + 1)) ^ a) := by
  obtain ⟨hexp_an, hexp_ts⟩ := analyticAt_and_taylorSeries_rescale_exp γ
  obtain ⟨K, hK_an, hK_ts, hK_ev⟩ := exists_analytic_apostolGenocchiKernelPow ha
  refine exists_pos_hasSum_of_analyticAt (genApostolGenocchiPoly a γ lam) (hexp_an.mul hK_an)
    (fun n ↦ ?_) (hK_ev.mono fun z hz ↦ by simp [hz])
  change (n.factorial : ℂ) * coeff n (taylorSeries ((fun z ↦ Complex.exp (γ * z)) * K) 0) = _
  rw [taylorSeries_mul hexp_an hK_an, hexp_ts, hK_ts, ← genApostolGenocchiSeries_def,
    ← genApostolGenocchiPoly_def]

/-- Convergent punctured-disk exponential generating expansion for `genApostolGenocchiPoly`
(`\eqref{e1.19}`) at nonnegative integer order $a = r \in \mathbb{N}$ and arbitrary $\lambda$. -/
theorem exists_pos_hasSum_genApostolGenocchiPoly_natCast (r : ℕ) (γ lam : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genApostolGenocchiPoly (r : ℂ) γ lam n)
        (Complex.exp (γ * z) * (2 * z / (lam * Complex.exp z + 1)) ^ (r : ℂ)) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_genApostolGenocchiPoly
    ((isRegularGenocchiOrder_iff (r : ℂ) lam).mpr (Or.inr ⟨r, rfl⟩)) γ
  exact ⟨R, hR, fun z hz0 hzR ↦ by
    simpa only [apostolGenocchiFactor_natCast] using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `genApostolGenocchiPoly`
at $\lambda = -1$ and arbitrary complex order $a \in \mathbb{C}$. -/
theorem exists_pos_hasSum_genApostolGenocchiPoly_neg_one (a γ : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genApostolGenocchiPoly a γ (-1) n)
        (Complex.exp (γ * z) * ((-2 : ℂ) ^ a * (z / (Complex.exp z - 1)) ^ a)) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_genApostolGenocchiPoly
    ((isRegularGenocchiOrder_iff a (-1)).mpr (Or.inl rfl)) γ
  exact ⟨R, hR, fun z hz0 hzR ↦ by simpa using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `genApostolGenocchiPoly`
at $\lambda = -1$ and arbitrary integer order $a = k \in \mathbb{Z}$. -/
theorem exists_pos_hasSum_genApostolGenocchiPoly_neg_one_intCast (k : ℤ) (γ : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genApostolGenocchiPoly (k : ℂ) γ (-1) n)
        (Complex.exp (γ * z) * (2 * z / ((-1) * Complex.exp z + 1)) ^ (k : ℂ)) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_genApostolGenocchiPoly_neg_one (k : ℂ) γ
  exact ⟨R, hR, fun z hz0 hzR ↦ by
    simpa only [apostolGenocchiFactor_neg_one_intCast] using hsum z hz0 hzR⟩

/-- Convergent punctured-interval exponential generating expansion for `genApostolGenocchiPoly`
at $\lambda = -1$, arbitrary complex order $a \in \mathbb{C}$, and real $t \in \mathbb{R}$. -/
theorem exists_pos_hasSum_genApostolGenocchiPoly_neg_one_real (a γ : ℂ) :
    ∃ R > (0 : ℝ), ∀ t : ℝ, 0 < |t| → |t| < R →
      HasSum
        (fun n : ℕ ↦ (t : ℂ) ^ n / (n.factorial : ℂ) * genApostolGenocchiPoly a γ (-1) n)
        (Complex.exp (γ * (t : ℂ)) *
          (2 * (t : ℂ) / ((-1) * Complex.exp (t : ℂ) + 1)) ^ a) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_genApostolGenocchiPoly_neg_one a γ
  refine ⟨R, hR, fun t ht0 htR ↦ ?_⟩
  have ht_norm : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have h := hsum (t : ℂ) (ht_norm ▸ ht0) (ht_norm ▸ htR)
  let u : ℝ := t / (Real.exp t - 1)
  have hu_pos : 0 < u := by
    rcases lt_or_gt_of_ne (abs_pos.mp ht0) with ht_neg | ht_pos
    · exact div_pos_of_neg_of_neg ht_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr ht_neg))
    · exact div_pos ht_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht_pos))
  have huC : (u : ℂ) = (t : ℂ) / (Complex.exp (t : ℂ) - 1) := by dsimp only [u]; push_cast; rfl
  have hpow : (-2 : ℂ) ^ a * ((t : ℂ) / (Complex.exp (t : ℂ) - 1)) ^ a =
      (2 * (t : ℂ) / ((-1 : ℂ) * Complex.exp (t : ℂ) + 1)) ^ a := by
    rw [← huC, ← neg_two_mul_ofReal_cpow hu_pos a, huC, neg_two_mul_div_exp_sub_one]
  rwa [hpow] at h

/-- Convergent punctured-disk exponential generating expansion for `genGenocchiPoly`
(`\eqref{e1.12}`-bis, line 160) at nonnegative integer order $r \in \mathbb{N}$. -/
theorem exists_pos_hasSum_genGenocchiPoly (r : ℕ) (γ : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genGenocchiPoly (r : ℂ) γ n)
        (Complex.exp (γ * z) * (2 * z / (Complex.exp z + 1)) ^ (r : ℂ)) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_genApostolGenocchiPoly_natCast r γ 1
  exact ⟨R, hR, fun z hz0 hzR ↦ by simpa [genGenocchiPoly_def] using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `genGenocchiNumber`
(`\eqref{e1.16}`) at nonnegative integer order $r \in \mathbb{N}$. -/
theorem exists_pos_hasSum_genGenocchiNumber (r : ℕ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * genGenocchiNumber (r : ℂ) n)
        ((2 * z / (Complex.exp z + 1)) ^ (r : ℂ)) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_genGenocchiPoly r 0
  exact ⟨R, hR, fun z hz0 hzR ↦ by
    simpa [genGenocchiNumber_def, genApostolGenocchiNumber_def, ← genGenocchiPoly_def] using
      hsum z hz0 hzR⟩

/-! ### Companion Apostol–Euler and Apostol–Genocchi poly-Daehee expansions (Table 1) -/

private lemma exists_pos_hasSum_polyDaehee_mul (k : ℤ) (γ η : ℂ) {K : ℂ → ℂ}
    {Kser : PowerSeries ℂ} {Kval : ℂ → ℂ} (hK_an : AnalyticAt ℂ K 0)
    (hK_ts : taylorSeries K 0 = Kser) (hK_ev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), K z = Kval z)
    {c : ℕ → ℂ}
    (hc : ∀ n : ℕ, (n.factorial : ℂ) * coeff n
      (PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) * Kser) = c n) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n)
        ((1 + z) ^ γ *
          (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) *
          Complex.exp (η * z) * Kval z) := by
  have ha0 : IsRegularOrder 1 0 1 := (isRegularOrder_iff_of_one_le le_rfl 0 1).mpr (Or.inl rfl)
  have hP_an : AnalyticAt ℂ (complexGabpdpGenFun k 1 0 γ η 1) 0 :=
    analyticAt_complexGabpdpGenFun ha0 k γ η
  have hP_ts : taylorSeries (complexGabpdpGenFun k 1 0 γ η 1) 0 =
      PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale η (PowerSeries.exp ℂ) := by
    rw [taylorSeries_complexGabpdpGenFun ha0 k γ η, gabpdpSeries_def,
      apostolKernelPow_zero (Or.inl le_rfl), mul_one]
  refine exists_pos_hasSum_of_analyticAt c (hP_an.mul hK_an)
    (fun n ↦ by rw [taylorSeries_mul hP_an hK_an, hP_ts, hK_ts, hc n]) ?_
  filter_upwards [hK_ev, self_mem_nhdsWithin] with z hKz hz
  dsimp only [Pi.mul_apply]
  rw [complexGabpdpGenFun_of_ne_zero k 1 0 γ η 1 hz, Complex.cpow_zero, mul_one, hKz]

private lemma exists_pos_hasSum_daehee_of_polylog_one {c : ℕ → ℂ} {F : ℂ → ℂ} (γ η : ℂ)
    (hsum : ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n)
        ((1 + z) ^ γ *
          (Complex.log (1 + z) / Complex.polylog ((1 : ℤ) : ℂ) (1 - Complex.exp (-z))) *
          Complex.exp (η * z) * F z)) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * c n)
        ((1 + z) ^ γ * (Complex.log (1 + z) / z) * Complex.exp (η * z) * F z) := by
  obtain ⟨R₀, hR₀, hpoly⟩ := exists_pos_polylog_one_eq
  obtain ⟨R₁, hR₁, h1⟩ := hsum
  refine ⟨min R₀ R₁, lt_min hR₀ hR₁, fun z hz0 hzR ↦ ?_⟩
  have h := h1 z hz0 (lt_of_lt_of_le hzR (min_le_right _ _))
  rwa [hpoly z (lt_of_lt_of_le hzR (min_le_left _ _))] at h

/-- Convergent punctured-disk exponential generating expansion for `apostolEulerPolyDaehee`
(Table 1, `\label{tab:table1}` Row II). -/
theorem exists_pos_hasSum_apostolEulerPolyDaehee (k : ℤ) (a γ η : ℂ) {lam : ℂ}
    (hlam : lam ≠ -1) (hreg : lam + 1 ∈ Complex.slitPlane ∨ ∃ j : ℤ, a = j) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * apostolEulerPolyDaehee k a γ η lam n)
        ((1 + z) ^ γ *
          (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) *
          Complex.exp (η * z) * (2 / (lam * Complex.exp z + 1)) ^ a) := by
  obtain ⟨K, hK_an, hK_ts, hK_ev⟩ := exists_analytic_apostolEulerKernelPow a hlam hreg
  exact exists_pos_hasSum_polyDaehee_mul k γ η hK_an hK_ts
    (eventually_nhdsWithin_of_eventually_nhds hK_ev)
    fun n ↦ by rw [← apostolEulerPolyDaeheeSeries_def, ← apostolEulerPolyDaehee_def]

/-- Convergent punctured-disk exponential generating expansion for `apostolEulerPolyDaehee 1`
(Table 1, `\label{tab:table1}` Row V). -/
theorem exists_pos_hasSum_apostolEulerDaehee (a γ η : ℂ) {lam : ℂ} (hlam : lam ≠ -1)
    (hreg : lam + 1 ∈ Complex.slitPlane ∨ ∃ j : ℤ, a = j) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * apostolEulerPolyDaehee 1 a γ η lam n)
        ((1 + z) ^ γ * (Complex.log (1 + z) / z) *
          Complex.exp (η * z) * (2 / (lam * Complex.exp z + 1)) ^ a) :=
  exists_pos_hasSum_daehee_of_polylog_one γ η
    (exists_pos_hasSum_apostolEulerPolyDaehee 1 a γ η hlam hreg)

/-- Convergent punctured-disk exponential generating expansion for `apostolGenocchiPolyDaehee`
(Table 1, `\label{tab:table1}` Row III) on `IsRegularGenocchiOrder`. -/
theorem exists_pos_hasSum_apostolGenocchiPolyDaehee {a lam : ℂ}
    (ha : IsRegularGenocchiOrder a lam) (k : ℤ) (γ η : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * apostolGenocchiPolyDaehee k a γ η lam n)
        ((1 + z) ^ γ *
          (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) *
          Complex.exp (η * z) *
          if lam = -1 then (-2 : ℂ) ^ a * (z / (Complex.exp z - 1)) ^ a
          else (2 * z / (lam * Complex.exp z + 1)) ^ a) := by
  obtain ⟨K, hK_an, hK_ts, hK_ev⟩ := exists_analytic_apostolGenocchiKernelPow ha
  exact exists_pos_hasSum_polyDaehee_mul k γ η hK_an hK_ts hK_ev
    fun n ↦ by rw [← apostolGenocchiPolyDaeheeSeries_def, ← apostolGenocchiPolyDaehee_def]

/-- Convergent punctured-disk exponential generating expansion for `apostolGenocchiPolyDaehee`
(Table 1, `\label{tab:table1}` Row III) at $a = r \in \mathbb{N}$ and arbitrary $\lambda$. -/
theorem exists_pos_hasSum_apostolGenocchiPolyDaehee_natCast (k : ℤ) (r : ℕ) (γ η lam : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum
        (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * apostolGenocchiPolyDaehee k (r : ℂ) γ η lam n)
        ((1 + z) ^ γ *
          (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) *
          Complex.exp (η * z) * (2 * z / (lam * Complex.exp z + 1)) ^ (r : ℂ)) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_apostolGenocchiPolyDaehee
    ((isRegularGenocchiOrder_iff (r : ℂ) lam).mpr (Or.inr ⟨r, rfl⟩)) k γ η
  exact ⟨R, hR, fun z hz0 hzR ↦ by
    simpa only [apostolGenocchiFactor_natCast] using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `apostolGenocchiPolyDaehee`
at $\lambda = -1$ and arbitrary complex order $a \in \mathbb{C}$. -/
theorem exists_pos_hasSum_apostolGenocchiPolyDaehee_neg_one (k : ℤ) (a γ η : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * apostolGenocchiPolyDaehee k a γ η (-1) n)
        ((1 + z) ^ γ *
          (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) *
          Complex.exp (η * z) * ((-2 : ℂ) ^ a * (z / (Complex.exp z - 1)) ^ a)) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_apostolGenocchiPolyDaehee
    ((isRegularGenocchiOrder_iff a (-1)).mpr (Or.inl rfl)) k γ η
  exact ⟨R, hR, fun z hz0 hzR ↦ by simpa using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `apostolGenocchiPolyDaehee`
at $\lambda = -1$ and integer order $a = j \in \mathbb{Z}$. -/
theorem exists_pos_hasSum_apostolGenocchiPolyDaehee_neg_one_intCast (k j : ℤ) (γ η : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum
        (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * apostolGenocchiPolyDaehee k (j : ℂ) γ η (-1) n)
        ((1 + z) ^ γ *
          (Complex.log (1 + z) / Complex.polylog (k : ℂ) (1 - Complex.exp (-z))) *
          Complex.exp (η * z) * (2 * z / ((-1) * Complex.exp z + 1)) ^ (j : ℂ)) := by
  obtain ⟨R, hR, hsum⟩ := exists_pos_hasSum_apostolGenocchiPolyDaehee_neg_one k (j : ℂ) γ η
  exact ⟨R, hR, fun z hz0 hzR ↦ by
    simpa only [apostolGenocchiFactor_neg_one_intCast] using hsum z hz0 hzR⟩

/-- Convergent punctured-disk exponential generating expansion for `apostolGenocchiPolyDaehee 1`
(Table 1, `\label{tab:table1}` Row VI) on `IsRegularGenocchiOrder`. -/
theorem exists_pos_hasSum_apostolGenocchiDaehee {a lam : ℂ}
    (ha : IsRegularGenocchiOrder a lam) (γ η : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * apostolGenocchiPolyDaehee 1 a γ η lam n)
        ((1 + z) ^ γ * (Complex.log (1 + z) / z) * Complex.exp (η * z) *
          if lam = -1 then (-2 : ℂ) ^ a * (z / (Complex.exp z - 1)) ^ a
          else (2 * z / (lam * Complex.exp z + 1)) ^ a) :=
  exists_pos_hasSum_daehee_of_polylog_one γ η
    (exists_pos_hasSum_apostolGenocchiPolyDaehee ha 1 γ η)

/-- Convergent punctured-disk exponential generating expansion for `apostolGenocchiPolyDaehee 1`
(Table 1, `\label{tab:table1}` Row VI) at $a = r \in \mathbb{N}$ and arbitrary $\lambda$. -/
theorem exists_pos_hasSum_apostolGenocchiDaehee_natCast (r : ℕ) (γ η lam : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum
        (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * apostolGenocchiPolyDaehee 1 (r : ℂ) γ η lam n)
        ((1 + z) ^ γ * (Complex.log (1 + z) / z) *
          Complex.exp (η * z) * (2 * z / (lam * Complex.exp z + 1)) ^ (r : ℂ)) :=
  exists_pos_hasSum_daehee_of_polylog_one γ η
    (exists_pos_hasSum_apostolGenocchiPolyDaehee_natCast 1 r γ η lam)

/-- Convergent punctured-disk exponential generating expansion for `apostolGenocchiPolyDaehee 1`
(Table 1, `\label{tab:table1}` Row VI) at $\lambda = -1$ and arbitrary $a \in \mathbb{C}$. -/
theorem exists_pos_hasSum_apostolGenocchiDaehee_neg_one (a γ η : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * apostolGenocchiPolyDaehee 1 a γ η (-1) n)
        ((1 + z) ^ γ * (Complex.log (1 + z) / z) *
          Complex.exp (η * z) * ((-2 : ℂ) ^ a * (z / (Complex.exp z - 1)) ^ a)) :=
  exists_pos_hasSum_daehee_of_polylog_one γ η
    (exists_pos_hasSum_apostolGenocchiPolyDaehee_neg_one 1 a γ η)

/-- Convergent punctured-disk exponential generating expansion for `apostolGenocchiPolyDaehee 1`
(Table 1, `\label{tab:table1}` Row VI) at $\lambda = -1$ and $a = j \in \mathbb{Z}$. -/
theorem exists_pos_hasSum_apostolGenocchiDaehee_neg_one_intCast (j : ℤ) (γ η : ℂ) :
    ∃ R > (0 : ℝ), ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < R →
      HasSum
        (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ) * apostolGenocchiPolyDaehee 1 (j : ℂ) γ η (-1) n)
        ((1 + z) ^ γ * (Complex.log (1 + z) / z) *
          Complex.exp (η * z) * (2 * z / ((-1) * Complex.exp z + 1)) ^ (j : ℂ)) :=
  exists_pos_hasSum_daehee_of_polylog_one γ η
    (exists_pos_hasSum_apostolGenocchiPolyDaehee_neg_one_intCast 1 j γ η)

/-! ### Convergent bivariate double-series expansion for GABPDP -/

/-- Convergent bivariate double-series expansion (`\eqref{E3.3}`) for `gabpdp` on
`IsRegularOrder`. -/
theorem exists_pos_tsum_bivar_gabpdp {m : ℕ} {a lam : ℂ} (ha : IsRegularOrder m a lam)
    (k : ℤ) (γ η : ℂ) :
    ∃ R > (0 : ℝ), ∀ x μ : ℂ, 0 < ‖x + μ‖ → ‖x‖ + ‖μ‖ < R →
      (1 + (x + μ)) ^ γ *
        (Complex.log (1 + (x + μ)) / Complex.polylog (k : ℂ) (1 - Complex.exp (-(x + μ)))) *
        Complex.exp (η * (x + μ)) * ((x + μ) ^ m / complexApostolDenom m lam (x + μ)) ^ a =
      ∑' b : ℕ, ∑' c : ℕ,
        x ^ b / (b.factorial : ℂ) * (μ ^ c / (c.factorial : ℂ)) * gabpdp k m a γ η lam (b + c) := by
  obtain ⟨p, r, hp⟩ := analyticAt_complexGabpdpGenFun ha k γ η
  obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  refine ⟨(ρ : ℝ), by exact_mod_cast hρ0, fun x μ hz0 hxμ ↦ ?_⟩
  have hterm : ∀ (z : ℂ) (N : ℕ),
      p N (fun _ ↦ z) = gabpdp k m a γ η lam N * z ^ N / (N.factorial : ℂ) := fun z N ↦ by
    rw [apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_fin, smul_eq_mul,
      ← hp.hasFPowerSeriesAt.coeff_taylorSeries N, taylorSeries_complexGabpdpGenFun ha k γ η,
      coeff_gabpdpSeries]
    ring
  have hball : ∀ z : ℂ, ‖z‖ < (ρ : ℝ) → z ∈ Metric.eball (0 : ℂ) r := fun z hz ↦ by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_trans ?_ hρr
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hρ0)).mpr hz
  let w : ℂ := ((‖x‖ + ‖μ‖ : ℝ) : ℂ)
  have hw_norm : ‖w‖ = ‖x‖ + ‖μ‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg x)
      (norm_nonneg μ))]
  have hsum_norm :
      Summable fun N : ℕ ↦ ‖gabpdp k m a γ η lam N‖ * (‖x‖ + ‖μ‖) ^ N / (N.factorial : ℝ) := by
    refine (hp.hasSum (hball w (hw_norm ▸ hxμ))).summable.norm.congr fun N ↦ ?_
    rw [hterm w N, norm_div, norm_mul, norm_pow, hw_norm, Complex.norm_natCast]
  have hsum_z := hp.hasSum (hball (x + μ) ((norm_add_le x μ).trans_lt hxμ))
  rw [zero_add] at hsum_z
  have hsum_z' :
      HasSum (fun N : ℕ ↦ gabpdp k m a γ η lam N * (x + μ) ^ N / (N.factorial : ℂ))
        (complexGabpdpGenFun k m a γ η lam (x + μ)) :=
    hsum_z.congr_fun fun N ↦ (hterm (x + μ) N).symm
  rw [← complexGabpdpGenFun_of_ne_zero k m a γ η lam (norm_pos_iff.mp hz0), ← hsum_z'.tsum_eq]
  exact eq_E3_2_tsum (gabpdp k m a γ η lam) x μ hsum_norm

end Papers.arxiv_2104_02812
