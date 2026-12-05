module

public import Papers.arxiv_2104_08833.Defs

import PaperLib.Analysis.Analytic.FaaDiBruno
import PaperLib.Analysis.Analytic.TaylorHadamard
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Real-Analytic Generating Functions and Convergent Taylor Expansions

This module proves the convergent real-analytic generating function expansions (`eqs. (0), (1),
(19), (21)`) around $t = 0$ for the degenerate Fubini-type polynomials, Fubini-type polynomials on
$|t| < \log 2$, degenerate Apostol--Euler polynomials ($\gamma > -1$), and degenerate
Apostol--Bernoulli polynomials of integer order $m \in \mathbb{N}$ in `arXiv:2104.08833`.
-/

public section

namespace Papers.arxiv_2104_08833

open Filter Topology
open scoped ENNReal NNReal PowerSeries

private lemma constantCoeff_one_sub_degExp_one (lam : ℝ) :
    PowerSeries.constantCoeff (1 - PowerSeries.degExp lam 1 : ℝ⟦X⟧) = 0 := by
  simp

private lemma constantCoeff_subst_binomialSeries (s : ℝ) {u : ℝ⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.constantCoeff ((PowerSeries.binomialSeries ℝ s).subst u) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst_eq_sum_range _ hu 0]
  simp [PowerSeries.binomialSeries_coeff]

private lemma abs_mul_lt_one_of_lt_inv (lam t : ℝ) (ht : |t| < (|lam| + 1)⁻¹) :
    |lam * t| < 1 := by
  have hpos : 0 < |lam| + 1 := by positivity
  have hmul : (|lam| + 1) * |t| < 1 := calc
    (|lam| + 1) * |t| < (|lam| + 1) * (|lam| + 1)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hpos.ne'
  rw [abs_mul]; nlinarith [abs_nonneg t]

private lemma hasFPowerSeriesOnBall_degExp (lam x : ℝ) :
    HasFPowerSeriesOnBall (Real.degenerateExp lam x)
      (.ofScalars ℝ fun k ↦ degenerateDescFactorial lam x k / (k.factorial : ℝ))
      0 (((‖lam‖₊ + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  let r0 : ℝ≥0 := (‖lam‖₊ + 1)⁻¹
  let p := FormalMultilinearSeries.ofScalars ℝ
    fun k ↦ degenerateDescFactorial lam x k / (k.factorial : ℝ)
  have hr0_pos : (0 : ℝ≥0) < r0 := by dsimp only [r0]; positivity
  have hrad : (r0 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_real : (r : ℝ) < (|lam| + 1)⁻¹ := by
      simpa [r0, Real.norm_eq_abs] using (mod_cast hr : (r : ℝ) < r0)
    have hlt := abs_mul_lt_one_of_lt_inv lam (r : ℝ)
      (by simpa [abs_of_nonneg r.coe_nonneg] using hr_real)
    have hnorm := (Real.hasSum_degenerateExp (x := x) hlt).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p]
    simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_div, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg r.coe_nonneg n), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    ring
  refine ⟨hrad, ENNReal.coe_pos.mpr hr0_pos, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  have hy_lt : |y| < (|lam| + 1)⁻¹ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr0_pos)]
      at hy
    simpa [r0, coe_nnNorm, Real.norm_eq_abs] using hy
  exact (Real.hasSum_degenerateExp (abs_mul_lt_one_of_lt_inv lam y hy_lt)).congr_fun fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring

private lemma taylorSeries_degExp (lam x : ℝ) :
    TauCeti.taylorSeries (Real.degenerateExp lam x) 0 = PowerSeries.degExp lam x := by
  have hp := (hasFPowerSeriesOnBall_degExp lam x).hasFPowerSeriesAt
  ext k
  rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_degExp,
    Algebra.smul_def, eq_ratCast]
  push_cast; ring

private lemma taylorSeries_deriv {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    TauCeti.taylorSeries (deriv f) 0 = d⁄dX (TauCeti.taylorSeries f 0) := by
  obtain ⟨p, r, hp⟩ := hf
  have hd : HasFPowerSeriesAt (deriv f)
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries p.derivSeries) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_hasFPowerSeriesOnBall hp.fderiv).hasFPowerSeriesAt
  ext n
  rw [hd.coeff_taylorSeries, PowerSeries.coeff_derivative, hp.hasFPowerSeriesAt.coeff_taylorSeries]
  suffices hsum :
      (∑ x : {s : Finset (Fin (1 + n)) // s.card = n},
          p.changeOriginSeriesTerm 1 n ↑x x.2 1 ![(1 : ℝ)]) =
        p.coeff (n + 1) * ((n : ℝ) + 1) by
    simpa [-FormalMultilinearSeries.apply_eq_prod_smul_coeff, FormalMultilinearSeries.coeff,
      FormalMultilinearSeries.derivSeries, FormalMultilinearSeries.changeOriginSeries,
      continuousMultilinearCurryFin1_apply] using hsum
  calc
    ∑ x : {s : Finset (Fin (1 + n)) // s.card = n},
        p.changeOriginSeriesTerm 1 n ↑x x.2 1 ![(1 : ℝ)]
      = ∑ _x : {s : Finset (Fin (1 + n)) // s.card = n}, p.coeff (n + 1) :=
          Finset.sum_congr rfl fun x _ ↦ by
            have h1 : (![(1 : ℝ)] : Fin 1 → ℝ) = fun _ ↦ (1 : ℝ) := by ext i; fin_cases i; rfl
            have h1' : (1 : Fin n → ℝ) = fun _ ↦ (1 : ℝ) := rfl
            rw [h1, h1', FormalMultilinearSeries.changeOriginSeriesTerm_apply]
            have hones : (↑x : Finset (Fin (1 + n))).piecewise
                (fun _ : Fin (1 + n) ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) =
                fun _ ↦ (1 : ℝ) := by ext j; by_cases hj : j ∈ (↑x : Finset _) <;> simp [hj]
            rw [hones]
            exact congrArg (fun k ↦ p k (fun _ ↦ (1 : ℝ))) (Nat.add_comm 1 n)
    _ = p.coeff (n + 1) * ((n : ℝ) + 1) := by
          have hcard : Fintype.card {s : Finset (Fin (1 + n)) // s.card = n} = n + 1 := by
            rw [Fintype.card_congr
                  (Equiv.subtypeEquivRight fun s ↦
                    (Finset.mem_powersetCard.trans (and_iff_right (Finset.subset_univ s))).symm),
              Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin,
              Nat.add_comm 1 n, Nat.choose_succ_self_right]
          rw [Finset.sum_const, Finset.card_univ, hcard,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]

private lemma taylorSeries_pow {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    TauCeti.taylorSeries (f ^ k) 0 = (TauCeti.taylorSeries f 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, TauCeti.taylorSeries_mul (hf.pow k) hf, ih, pow_succ]

private lemma taylorSeries_rpow_const_at_one {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = 1)
    (s : ℝ) :
    TauCeti.taylorSeries (fun t ↦ (g t) ^ s) 0 =
      (PowerSeries.binomialSeries ℝ s).subst (TauCeti.taylorSeries g 0 - 1) := by
  have hg_pos : 0 < g 0 := by rw [hg0]; exact zero_lt_one
  have ha_rpow : AnalyticAt ℝ (fun t ↦ (g t) ^ s) 0 := PowerSeries.analyticAt_rpow_of_pos hg hg_pos
  let u : ℝ⟦X⟧ := TauCeti.taylorSeries g 0 - 1
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; dsimp [u]
    rw [map_sub, TauCeti.coeff_taylorSeries, Function.iterate_zero_apply, hg0,
      PowerSeries.coeff_one]
    norm_num
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hev_deriv :
      (fun t ↦ g t * deriv (fun z ↦ (g z) ^ s) t) =ᶠ[𝓝 0]
        (fun t ↦ s * deriv g t * (g t) ^ s) := by
    filter_upwards [hg.eventually_analyticAt,
      hg.continuousAt.eventually (Ioi_mem_nhds hg_pos)] with t hgt hpos
    have hpos' : 0 < g t := hpos
    have hfd : HasDerivAt (fun z ↦ (g z) ^ s) (deriv g t * s * (g t) ^ (s - 1)) t :=
      hgt.differentiableAt.hasDerivAt.rpow_const (Or.inl hpos'.ne')
    rw [hfd.deriv]
    calc
      g t * (deriv g t * s * (g t) ^ (s - 1))
        = s * deriv g t * ((g t) ^ (1 : ℝ) * (g t) ^ (s - 1)) := by rw [Real.rpow_one]; ring
      _ = s * deriv g t * (g t) ^ s := by rw [← Real.rpow_add hpos' 1 (s - 1), add_sub_cancel]
  have hts_ode :
      TauCeti.taylorSeries g 0 * d⁄dX (TauCeti.taylorSeries (fun t ↦ (g t) ^ s) 0) =
        PowerSeries.C s * d⁄dX (TauCeti.taylorSeries g 0) *
          TauCeti.taylorSeries (fun t ↦ (g t) ^ s) 0 := by
    have h1 := TauCeti.taylorSeries_congr hev_deriv
    change TauCeti.taylorSeries (g * deriv (fun z ↦ (g z) ^ s)) 0 =
      TauCeti.taylorSeries (((fun _ ↦ s) * deriv g) * (fun t ↦ (g t) ^ s)) 0 at h1
    rwa [TauCeti.taylorSeries_mul hg ha_rpow.deriv, taylorSeries_deriv ha_rpow,
      TauCeti.taylorSeries_mul (analyticAt_const.mul hg.deriv) ha_rpow,
      TauCeti.taylorSeries_mul analyticAt_const hg.deriv, TauCeti.taylorSeries_const,
      taylorSeries_deriv hg] at h1
  let b : ℝ⟦X⟧ := (PowerSeries.binomialSeries ℝ (-s)).subst u
  have hb_deriv :
      TauCeti.taylorSeries g 0 * d⁄dX b =
        PowerSeries.C (-s) * d⁄dX (TauCeti.taylorSeries g 0) * b := by
    have h1u : (1 + u : ℝ⟦X⟧) = TauCeti.taylorSeries g 0 := by dsimp [u]; ring
    have hdu : d⁄dX u = d⁄dX (TauCeti.taylorSeries g 0) := by
      dsimp [u]; rw [Derivation.map_sub, Derivation.map_one_eq_zero, sub_zero]
    have hb_subst := congrArg (PowerSeries.subst u) (PowerSeries.derivative_binomialSeries (-s))
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_add hsub, PowerSeries.subst_one,
      PowerSeries.subst_X hsub, ← PowerSeries.smul_eq_C_mul, PowerSeries.subst_smul hsub,
      PowerSeries.smul_eq_C_mul, h1u] at hb_subst
    dsimp [b]; rw [PowerSeries.derivative_subst hsub, ← mul_assoc, hb_subst, hdu]; ring
  have hprod_deriv : d⁄dX (TauCeti.taylorSeries (fun t ↦ (g t) ^ s) 0 * b) = 0 := by
    have hmul :
        TauCeti.taylorSeries g 0 *
          d⁄dX (TauCeti.taylorSeries (fun t ↦ (g t) ^ s) 0 * b) = 0 := by
      calc
        TauCeti.taylorSeries g 0 *
            d⁄dX (TauCeti.taylorSeries (fun t ↦ (g t) ^ s) 0 * b)
          = (TauCeti.taylorSeries g 0 *
                d⁄dX (TauCeti.taylorSeries (fun t ↦ (g t) ^ s) 0)) * b +
              (TauCeti.taylorSeries g 0 * d⁄dX b) *
                TauCeti.taylorSeries (fun t ↦ (g t) ^ s) 0 := by
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
        _ = 0 := by rw [hts_ode, hb_deriv, map_neg]; ring
    have hu_g : IsUnit (TauCeti.taylorSeries g 0) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        TauCeti.coeff_taylorSeries, Function.iterate_zero_apply, hg0]
      exact isUnit_one
    apply hu_g.mul_left_injective; dsimp only
    rw [mul_comm _ (TauCeti.taylorSeries g 0), hmul, zero_mul]
  have hprod_one : TauCeti.taylorSeries (fun t ↦ (g t) ^ s) 0 * b = 1 := by
    refine PowerSeries.derivative.ext (by simp [hprod_deriv]) ?_
    have hf0 : PowerSeries.constantCoeff (TauCeti.taylorSeries (fun t ↦ (g t) ^ s) 0) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, TauCeti.coeff_taylorSeries,
        Function.iterate_zero_apply, hg0, Real.one_rpow]
    have hb0 : PowerSeries.constantCoeff b = 1 := constantCoeff_subst_binomialSeries (-s) hu0
    simp [map_mul, hf0, hb0]
  have hinv : b * (PowerSeries.binomialSeries ℝ s).subst u = 1 := by
    dsimp [b]
    rw [← PowerSeries.subst_mul hsub, ← PowerSeries.binomialSeries_add, neg_add_cancel,
      PowerSeries.binomialSeries_zero, PowerSeries.subst_one]
  calc
    TauCeti.taylorSeries (fun t ↦ (g t) ^ s) 0
        = TauCeti.taylorSeries (fun t ↦ (g t) ^ s) 0 * b *
            (PowerSeries.binomialSeries ℝ s).subst u := by rw [mul_assoc, hinv, mul_one]
    _ = (PowerSeries.binomialSeries ℝ s).subst u := by rw [hprod_one, one_mul]

private lemma hasSum_of_analyticAt_zero {f : ℝ → ℝ} {S : ℝ⟦X⟧} (hf : AnalyticAt ℝ f 0)
    (hts : TauCeti.taylorSeries f 0 = S) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ ((n.factorial : ℝ) * PowerSeries.coeff n S) * t ^ n / (n.factorial : ℝ))
        (f t) := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos)
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have hs := hp.hasSum (hball (by simpa [Metric.mem_ball, dist_zero_right] using ht))
  rw [zero_add] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
    hts]
  simp only [smul_eq_mul]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

private lemma hasSum_powerSeries_mul {A B : ℝ⟦X⟧} {a b t : ℝ}
    (hA : HasSum (fun n : ℕ ↦ PowerSeries.coeff n A * t ^ n) a)
    (hB : HasSum (fun n : ℕ ↦ PowerSeries.coeff n B * t ^ n) b)
    (hAn : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n A * t ^ n‖)
    (hBn : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n B * t ^ n‖) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (A * B) * t ^ n) (a * b) ∧
      Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (A * B) * t ^ n‖) := by
  let e : (Σ n : ℕ, Finset.antidiagonal n) ≃ ℕ × ℕ :=
    { toFun := fun p ↦ p.2.1
      invFun := fun x ↦ ⟨x.1 + x.2, ⟨x, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := by
        rintro ⟨n, ⟨⟨i, j⟩, hij⟩⟩
        have h := Finset.mem_antidiagonal.mp hij
        subst h
        rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hprod : Summable (fun x : ℕ × ℕ ↦
      ‖(PowerSeries.coeff x.1 A * t ^ x.1) * (PowerSeries.coeff x.2 B * t ^ x.2)‖) := by
    simpa only [norm_mul] using
      hAn.mul_of_nonneg hBn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hanti : ∀ n : ℕ, PowerSeries.coeff n (A * B) * t ^ n =
      ∑ p ∈ Finset.antidiagonal n,
        (PowerSeries.coeff p.1 A * t ^ p.1) * (PowerSeries.coeff p.2 B * t ^ p.2) := fun n ↦ by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring
  have hsig : HasSum (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n,
      (PowerSeries.coeff p.1 A * t ^ p.1) * (PowerSeries.coeff p.2 B * t ^ p.2)) (a * b) := by
    refine ((Equiv.hasSum_iff e).mpr (hA.mul hB hprod.of_norm)).sigma fun n ↦ ?_
    convert hasSum_fintype (fun p : Finset.antidiagonal n ↦
      (PowerSeries.coeff p.1.1 A * t ^ p.1.1) * (PowerSeries.coeff p.1.2 B * t ^ p.1.2)) using 1
    · rfl
    · exact (Finset.sum_attach _ _).symm
  have hsig_norm : Summable (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n,
      ‖(PowerSeries.coeff p.1 A * t ^ p.1) * (PowerSeries.coeff p.2 B * t ^ p.2)‖) := by
    refine (((Equiv.hasSum_iff e).mpr hprod.hasSum).sigma fun n ↦ ?_).summable
    convert hasSum_fintype (fun p : Finset.antidiagonal n ↦
      ‖(PowerSeries.coeff p.1.1 A * t ^ p.1.1) * (PowerSeries.coeff p.1.2 B * t ^ p.1.2)‖) using 1
    · rfl
    · exact (Finset.sum_attach _ _).symm
  refine ⟨hsig.congr_fun fun n ↦ hanti n, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsig_norm
  rw [hanti n]
  exact norm_sum_le _ _

private lemma coeff_pow_eq_zero_of_lt {u : ℝ⟦X⟧} (hu : PowerSeries.constantCoeff u = 0)
    {k n : ℕ} (h : n < k) : PowerSeries.coeff n (u ^ k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne p.2 0 with h0 | h0
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hu, mul_zero]
    · rw [ih (by omega), zero_mul]

/-- For all $\alpha, x, \lambda \in \mathbb{R}$, the generating function
$t \mapsto G_\lambda^{(\alpha)}(x, t)$ is real-analytic at $t = 0$. -/
theorem analyticAt_degFubiniGenFun_zero (α x lam : ℝ) :
    AnalyticAt ℝ (degFubiniGenFun α x lam) 0 := by
  have hbase : AnalyticAt ℝ (fun t ↦ 2 - Real.degenerateExp lam 1 t) 0 :=
    analyticAt_const.sub (hasFPowerSeriesOnBall_degExp lam 1).analyticAt
  have hpos : 0 < (2 : ℝ) - Real.degenerateExp lam 1 0 := by simp
  exact (analyticAt_const.mul (PowerSeries.analyticAt_rpow_of_pos (θ := -2 * α) hbase hpos)).mul
    (hasFPowerSeriesOnBall_degExp lam x).analyticAt

/-- Convergent Taylor expansion of `degFubiniGenFun α x lam` around $t = 0$. -/
theorem eventually_hasSum_degFubiniPoly (α x lam : ℝ) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ degFubiniPoly α x lam n * t ^ n / (n.factorial : ℝ))
        (degFubiniGenFun α x lam t) := by
  have hbase : AnalyticAt ℝ (fun t ↦ 2 - Real.degenerateExp lam 1 t) 0 :=
    analyticAt_const.sub (hasFPowerSeriesOnBall_degExp lam 1).analyticAt
  have hpos : 0 < (2 : ℝ) - Real.degenerateExp lam 1 0 := by simp
  have hts_base :
      TauCeti.taylorSeries (fun t ↦ 2 - Real.degenerateExp lam 1 t) 0 =
        2 - PowerSeries.degExp lam 1 := by
    change TauCeti.taylorSeries ((fun _ : ℝ ↦ (2 : ℝ)) - Real.degenerateExp lam 1) 0 = _
    rw [TauCeti.taylorSeries_sub analyticAt_const (hasFPowerSeriesOnBall_degExp lam 1).analyticAt,
      TauCeti.taylorSeries_const, map_ofNat, taylorSeries_degExp]
  have hts : TauCeti.taylorSeries (degFubiniGenFun α x lam) 0 = degFubiniSeries α x lam := by
    change TauCeti.taylorSeries (((fun _ : ℝ ↦ (2 : ℝ) ^ α) *
        fun t ↦ (2 - Real.degenerateExp lam 1 t) ^ (-2 * α)) *
      Real.degenerateExp lam x) 0 = _
    have hg0 : (2 : ℝ) - Real.degenerateExp lam 1 0 = 1 := by simp; norm_num
    rw [TauCeti.taylorSeries_mul
        (analyticAt_const.mul (PowerSeries.analyticAt_rpow_of_pos (θ := -2 * α) hbase hpos))
        (hasFPowerSeriesOnBall_degExp lam x).analyticAt,
      TauCeti.taylorSeries_mul analyticAt_const
        (PowerSeries.analyticAt_rpow_of_pos (θ := -2 * α) hbase hpos),
      TauCeti.taylorSeries_const, taylorSeries_rpow_const_at_one hbase hg0 (-2 * α),
      hts_base, taylorSeries_degExp, degFubiniSeries_def, fubiniKernelSeries_def]
    congr 3; ring
  simpa [degFubiniPoly_def] using
    hasSum_of_analyticAt_zero (analyticAt_degFubiniGenFun_zero α x lam) hts

private lemma abs_degenerateDescFactorial_le (lam x : ℝ) (n : ℕ) :
    |degenerateDescFactorial lam x n| ≤ degenerateDescFactorial (-|lam|) (|x|) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
    have h1 : |x - (n : ℝ) * lam| ≤ |x| - (n : ℝ) * (-|lam|) := by
      have habs : |(n : ℝ) * lam| = (n : ℝ) * |lam| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      calc
        |x - (n : ℝ) * lam| ≤ |x| + |(n : ℝ) * lam| := abs_sub _ _
        _ = |x| - (n : ℝ) * (-|lam|) := by rw [habs]; ring
    have hnonneg : 0 ≤ degenerateDescFactorial (-|lam|) (|x|) n := by
      rw [degenerateDescFactorial_def]
      refine Finset.prod_nonneg fun k _ ↦ ?_
      have : 0 ≤ (k : ℝ) * |lam| := mul_nonneg (Nat.cast_nonneg k) (abs_nonneg lam)
      linarith [abs_nonneg x]
    exact mul_le_mul ih h1 (abs_nonneg _) hnonneg

private lemma abs_coeff_degExp_one_le (lam : ℝ) (n : ℕ) :
    |PowerSeries.coeff n (PowerSeries.degExp lam 1)| ≤
      PowerSeries.coeff n (PowerSeries.degExp (-|lam|) 1) := by
  have hinv0 : (0 : ℝ) ≤ algebraMap ℚ ℝ (n.factorial : ℚ)⁻¹ := by
    rw [eq_ratCast]; push_cast; exact inv_nonneg.mpr (Nat.cast_nonneg n.factorial)
  rw [PowerSeries.coeff_degExp, PowerSeries.coeff_degExp, Algebra.smul_def, Algebra.smul_def,
    abs_mul, abs_of_nonneg hinv0]
  have hfac := abs_degenerateDescFactorial_le lam 1 n
  rw [abs_one] at hfac
  exact mul_le_mul_of_nonneg_left hfac hinv0

private lemma abs_coeff_one_sub_degExp_pow_le (lam : ℝ) (k n : ℕ) :
    |PowerSeries.coeff n ((1 - PowerSeries.degExp lam 1 : ℝ⟦X⟧) ^ k)| ≤
      PowerSeries.coeff n ((PowerSeries.degExp (-|lam|) 1 - 1 : ℝ⟦X⟧) ^ k) := by
  induction k generalizing n with
  | zero => simp only [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [abs_mul]
    have h2 : |PowerSeries.coeff p.2 (1 - PowerSeries.degExp lam 1)| ≤
        PowerSeries.coeff p.2 (PowerSeries.degExp (-|lam|) 1 - 1) := by
      rcases p.2 with _ | m
      · simp
      · simp only [map_sub, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, zero_sub, sub_zero, abs_neg]
        exact abs_coeff_degExp_one_le lam (m + 1)
    exact mul_le_mul (ih p.1) h2 (abs_nonneg _) ((abs_nonneg _).trans (ih p.1))

private lemma hasSum_degExp_coeff {lam x t : ℝ} (ht1 : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (PowerSeries.degExp lam x) * t ^ n)
      (Real.degenerateExp lam x t) :=
  (Real.hasSum_degenerateExp ht1).congr_fun fun n ↦ by
    rw [PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast]; push_cast; ring

private lemma summable_norm_coeff_degExp_mul_pow (lam x t : ℝ) (ht1 : |lam * t| < 1) :
    Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (PowerSeries.degExp lam x) * t ^ n‖) := by
  have hmu : |(-|lam|) * (|t|)| < 1 := by simpa [abs_mul] using ht1
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.hasSum_degenerateExp (x := |x|) hmu).summable
  rw [PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast]
  push_cast
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have h1 := mul_le_mul_of_nonneg_right (abs_degenerateDescFactorial_le lam x n)
    (by positivity : 0 ≤ ((n.factorial : ℝ))⁻¹ * |t| ^ n)
  linarith [show ((n.factorial : ℝ))⁻¹ * |degenerateDescFactorial lam x n| * |t| ^ n =
      |degenerateDescFactorial lam x n| * (((n.factorial : ℝ))⁻¹ * |t| ^ n) by ring,
    show degenerateDescFactorial (-|lam|) (|x|) n * (|t| ^ n / (n.factorial : ℝ)) =
      degenerateDescFactorial (-|lam|) (|x|) n * (((n.factorial : ℝ))⁻¹ * |t| ^ n) by ring]

private lemma hasSum_one_sub_degExp_pow {lam t : ℝ} (ht1 : |lam * t| < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n ((1 - PowerSeries.degExp lam 1 : ℝ⟦X⟧) ^ k) * t ^ n)
      ((1 - Real.degenerateExp lam 1 t) ^ k) ∧
    Summable (fun n : ℕ ↦
      ‖PowerSeries.coeff n ((1 - PowerSeries.degExp lam 1 : ℝ⟦X⟧) ^ k) * t ^ n‖) := by
  have hone : ∀ s : ℝ, HasSum (fun n : ℕ ↦ PowerSeries.coeff n (1 : ℝ⟦X⟧) * s ^ n) 1 := fun s ↦
    (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ by cases n <;> simp
  have h1 : HasSum (fun n : ℕ ↦ PowerSeries.coeff n (1 - PowerSeries.degExp lam 1) * t ^ n)
      (1 - Real.degenerateExp lam 1 t) :=
    ((hone t).sub (hasSum_degExp_coeff ht1)).congr_fun fun n ↦ by simp only [map_sub, sub_mul]
  have hmu : |(-|lam|) * (|t|)| < 1 := by simpa [abs_mul] using ht1
  have h1n : Summable (fun n : ℕ ↦
      ‖PowerSeries.coeff n (1 - PowerSeries.degExp lam 1) * t ^ n‖) := by
    have hmaj : Summable (fun n : ℕ ↦
        PowerSeries.coeff n (PowerSeries.degExp (-|lam|) 1 - 1) * |t| ^ n) :=
      ((hasSum_degExp_coeff (x := 1) hmu).summable.sub (hone |t|).summable).congr fun n ↦ by
        simp only [map_sub, sub_mul]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right
      (by simpa [pow_one] using abs_coeff_one_sub_degExp_pow_le lam 1 n)
      (pow_nonneg (abs_nonneg t) n)
  induction k with
  | zero =>
    simp only [pow_zero]
    exact ⟨hone t, (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.norm.congr fun n ↦ by cases n <;> simp⟩
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact hasSum_powerSeries_mul ih.1 h1 ih.2 h1n

/-- Explicit convergent real generating function expansion for `degFubiniPoly` on the domain
$|\lambda t| < 1$ and $e_{-|\lambda|}^1(|t|) - 1 < 1$. -/
theorem hasSum_degFubiniPoly (α x lam : ℝ) {t : ℝ} (ht1 : |lam * t| < 1)
    (ht2 : Real.degenerateExp (-|lam|) 1 |t| - 1 < 1) :
    HasSum (fun n : ℕ ↦ degFubiniPoly α x lam n * t ^ n / (n.factorial : ℝ))
      (degFubiniGenFun α x lam t) := by
  let mu : ℝ := -|lam|
  let u : ℝ := 1 - Real.degenerateExp lam 1 t
  let v : ℝ := Real.degenerateExp mu 1 |t| - 1
  have hmu : |mu * (|t|)| < 1 := by simpa [mu, abs_mul] using ht1
  have hv_nonneg : 0 ≤ v := by
    have h1 := (hasSum_one_sub_degExp_pow (lam := mu) (t := |t|) hmu 1).1
    simp only [pow_one] at h1
    rw [show v = -(1 - Real.degenerateExp mu 1 |t|) by dsimp [v]; ring, ← h1.tsum_eq, ← tsum_neg]
    refine tsum_nonneg fun n ↦ ?_
    rcases n with _ | m
    · simp
    · simp only [map_sub, PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, zero_sub, neg_mul, neg_neg, PowerSeries.coeff_degExp, Algebra.smul_def,
        eq_ratCast]
      push_cast
      have hfac := abs_degenerateDescFactorial_le lam 1 (m + 1)
      rw [abs_one] at hfac
      exact mul_nonneg (mul_nonneg (by positivity) ((abs_nonneg _).trans hfac))
        (pow_nonneg (abs_nonneg t) (m + 1))
  have hv1 : v < 1 := ht2
  have hv_lt : |v| < 1 := by rwa [abs_of_nonneg hv_nonneg]
  have hu_le_v : |u| ≤ v := by
    have h1 := (hasSum_one_sub_degExp_pow ht1 1).1; simp only [pow_one] at h1
    have h1m := (hasSum_one_sub_degExp_pow hmu 1).1; simp only [pow_one] at h1m
    calc
      |u| = ‖∑' n : ℕ, PowerSeries.coeff n (1 - PowerSeries.degExp lam 1) * t ^ n‖ := by
            rw [h1.tsum_eq, Real.norm_eq_abs]
      _ ≤ ∑' n : ℕ, ‖PowerSeries.coeff n (1 - PowerSeries.degExp lam 1) * t ^ n‖ :=
            norm_tsum_le_tsum_norm h1.summable.norm
      _ ≤ ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.degExp mu 1 - 1) * |t| ^ n :=
            h1.summable.norm.tsum_le_tsum (fun n ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_pow]
              exact mul_le_mul_of_nonneg_right
                (by simpa [pow_one] using abs_coeff_one_sub_degExp_pow_le lam 1 n)
                (pow_nonneg (abs_nonneg t) n))
              (h1m.summable.neg.congr fun n ↦ by simp; ring)
      _ = v := by
            rw [show v = -(1 - Real.degenerateExp mu 1 |t|) by dsimp [v]; ring,
              ← h1m.tsum_eq, ← tsum_neg]
            exact tsum_congr fun n ↦ by simp; ring
  have hu_lt : |u| < 1 := lt_of_le_of_lt hu_le_v hv1
  let f : ℕ × ℕ → ℝ := fun p ↦
    Ring.choose (-2 * α) p.1 *
      (PowerSeries.coeff p.2 ((1 - PowerSeries.degExp lam 1 : ℝ⟦X⟧) ^ p.1) * t ^ p.2)
  let g : ℕ × ℕ → ℝ := fun p ↦
    |Ring.choose (-2 * α) p.1| *
      (PowerSeries.coeff p.2 ((PowerSeries.degExp mu 1 - 1 : ℝ⟦X⟧) ^ p.1) * |t| ^ p.2)
  have hg_col : ∀ k : ℕ, HasSum (fun n ↦ g (k, n)) (|Ring.choose (-2 * α) k| * v ^ k) := by
    intro k
    have hneg1 : (-1 : ℝ⟦X⟧) = PowerSeries.C (-1 : ℝ) := by simp
    have hpow := (hasSum_one_sub_degExp_pow hmu k).1.congr_fun fun n ↦ by
      have hsign : (1 - PowerSeries.degExp mu 1 : ℝ⟦X⟧) ^ k =
          PowerSeries.C ((-1 : ℝ) ^ k) * (PowerSeries.degExp mu 1 - 1) ^ k := by
        rw [map_pow, ← hneg1, ← mul_pow]; congr 1; ring
      rw [hsign, PowerSeries.coeff_C_mul]
    rw [show (1 - Real.degenerateExp mu 1 |t|) ^ k = (-1 : ℝ) ^ k * v ^ k by
      dsimp [v]; rw [← mul_pow]; congr 1; ring] at hpow
    have hpow' : HasSum (fun n : ℕ ↦
        PowerSeries.coeff n ((PowerSeries.degExp mu 1 - 1 : ℝ⟦X⟧) ^ k) * |t| ^ n) (v ^ k) := by
      have hneg_sq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul]
        exact Even.neg_one_pow (even_two_mul k)
      refine ((hpow.mul_left ((-1 : ℝ) ^ k)).congr_fun fun n ↦ ?_).trans_eq (congrArg nhds ?_)
      · rw [← mul_assoc ((-1 : ℝ) ^ k), ← mul_assoc ((-1 : ℝ) ^ k), hneg_sq, one_mul]
      · rw [← mul_assoc ((-1 : ℝ) ^ k), hneg_sq, one_mul]
    exact hpow'.mul_left |Ring.choose (-2 * α) k|
  have hg_outer : Summable (fun k : ℕ ↦ ∑' n, g (k, n)) := by
    have hbin := (Real.hasSum_choose_mul_pow (-2 * α) hv_lt).summable.norm.congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hv_nonneg]
    exact hbin.congr fun k ↦ (hg_col k).tsum_eq.symm
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦
    mul_nonneg (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans (abs_coeff_one_sub_degExp_pow_le lam p.1 p.2))
        (pow_nonneg (abs_nonneg t) p.2))
  have hg_sum : Summable g :=
    (summable_prod_of_nonneg hg_nonneg).mpr ⟨fun k ↦ (hg_col k).summable, hg_outer⟩
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum fun p ↦ by
    dsimp only [f, g, mu]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (abs_coeff_one_sub_degExp_pow_le lam p.1 p.2)
        (pow_nonneg (abs_nonneg t) p.2)) (abs_nonneg _)
  have hf_col : ∀ k : ℕ, HasSum (fun n ↦ f (k, n)) (Ring.choose (-2 * α) k * u ^ k) :=
    fun k ↦ (hasSum_one_sub_degExp_pow ht1 k).1.mul_left _
  have hf_outer : HasSum (fun k : ℕ ↦ ∑' n, f (k, n)) ((2 -
    Real.degenerateExp lam 1 t) ^ (-2 * α)) := by
    have hbin := (Real.hasSum_choose_mul_pow (-2 * α) hu_lt).congr_fun fun k ↦ (hf_col k).tsum_eq
    rwa [show 1 + u = 2 - Real.degenerateExp lam 1 t by dsimp [u]; ring] at hbin
  have hrow : ∀ n : ℕ, ∑' k : ℕ, f (k, n) =
      PowerSeries.coeff n (fubiniKernelSeries α lam) * t ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [fubiniKernelSeries_def,
        PowerSeries.coeff_subst_eq_sum_range _ (constantCoeff_one_sub_degExp_one lam) n,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [f]; rw [PowerSeries.binomialSeries_coeff, smul_eq_mul]; ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      simp [f, coeff_pow_eq_zero_of_lt (constantCoeff_one_sub_degExp_one lam)
        (Nat.lt_of_succ_le hk)]
  have hcomm := hf_sum.tsum_comm' (fun k ↦ (hf_col k).summable)
    (fun n ↦ hf_sum.prod_symm.prod_factor n)
  have hprod := hf_sum.prod_symm.prod.hasSum
  simp only [Prod.swap_prod_mk] at hprod
  rw [hcomm, hf_outer.tsum_eq] at hprod
  have hker_sum : HasSum (fun n : ℕ ↦
      PowerSeries.coeff n (PowerSeries.C ((2 : ℝ) ^ α) * fubiniKernelSeries α lam) * t ^ n)
      ((2 : ℝ) ^ α * (2 - Real.degenerateExp lam 1 t) ^ (-2 * α)) := by
    refine (hprod.mul_left ((2 : ℝ) ^ α)).congr_fun fun n ↦ ?_
    rw [PowerSeries.coeff_C_mul, mul_assoc, ← hrow n]
  have hker_norm : Summable (fun n : ℕ ↦
      ‖PowerSeries.coeff n (PowerSeries.C ((2 : ℝ) ^ α) * fubiniKernelSeries α lam) * t ^ n‖) := by
    have hg_col_n : ∀ n : ℕ, Summable (fun k : ℕ ↦ g (k, n)) :=
      fun n ↦ hg_sum.prod_symm.prod_factor (b := n)
    have hg_row_sum : Summable (fun n : ℕ ↦ |(2 : ℝ) ^ α| * ∑' k : ℕ, g (k, n)) :=
      ((((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hg_sum.prod_symm.hasSum).sigma
        fun n ↦ (hg_col_n n).hasSum).summable).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hg_row_sum
    rw [PowerSeries.coeff_C_mul, Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← abs_mul, ← hrow n]
    exact (norm_tsum_le_tsum_norm (hf_sum.prod_symm.prod_factor (b := n)).norm).trans
      ((hf_sum.prod_symm.prod_factor (b := n)).norm.tsum_le_tsum (fun k ↦ by
        dsimp only [f, g, mu]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (abs_coeff_one_sub_degExp_pow_le lam k n)
            (pow_nonneg (abs_nonneg t) n)) (abs_nonneg _))
        (hg_col_n n))
  refine (hasSum_powerSeries_mul hker_sum (hasSum_degExp_coeff ht1) hker_norm
    (summable_norm_coeff_degExp_mul_pow lam x t ht1)).1.congr_fun fun n ↦ ?_
  rw [degFubiniPoly_def, degFubiniSeries_def]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn]

/-- Convergent Taylor series of Fubini-type polynomials `fubiniTypePoly` (`eq. (0)`) for
$|t| < \log 2$. -/
theorem hasSum_fubiniTypePoly (α x : ℝ) {t : ℝ} (ht : |t| < Real.log 2) :
    HasSum (fun n : ℕ ↦ fubiniTypePoly α x n * t ^ n / (n.factorial : ℝ))
      ((2 : ℝ) ^ α * (2 - Real.exp t) ^ (-2 * α) * Real.exp (x * t)) := by
  have ht2 : Real.degenerateExp (-|(0 : ℝ)|) 1 |t| - 1 < 1 := by
    simp only [abs_zero, neg_zero, Real.degenerateExp_zero_left, one_mul]
    have hexp : Real.exp |t| < 2 := by
      calc
        Real.exp |t| < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr ht
        _ = 2 := Real.exp_log (by norm_num)
    linarith
  simpa [fubiniTypePoly_def, degFubiniGenFun_def] using
    hasSum_degFubiniPoly α x 0 (by norm_num) ht2

/-- Convergent Taylor expansion around $t = 0$ for degenerate Apostol--Euler polynomials
$E_n^{(\alpha)}(x; \lambda; \gamma)$ ($\gamma > -1$, `eq. (21)`). -/
theorem eventually_hasSum_degApostolEulerPoly (α x lam : ℝ) {gamma : ℝ} (hgamma : -1 < gamma) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ degApostolEulerPoly α x lam gamma n * t ^ n / (n.factorial : ℝ))
        ((2 / (gamma * Real.degenerateExp lam 1 t + 1)) ^ α * Real.degenerateExp lam x t) := by
  have hg1_pos : 0 < gamma + 1 := by linarith
  let g : ℝ → ℝ := fun t ↦ (gamma / (gamma + 1)) * (Real.degenerateExp lam 1 t - 1) + 1
  let F : ℝ → ℝ := fun t ↦ (2 / (gamma + 1)) ^ α * (g t) ^ (-α) * Real.degenerateExp lam x t
  have hg : AnalyticAt ℝ g 0 :=
    (analyticAt_const.mul
      ((hasFPowerSeriesOnBall_degExp lam 1).analyticAt.sub analyticAt_const)).add analyticAt_const
  have hg0 : g 0 = 1 := by simp [g]
  have hF : AnalyticAt ℝ F 0 :=
    (analyticAt_const.mul
      (PowerSeries.analyticAt_rpow_of_pos (θ := -α) hg (by rw [hg0]; exact zero_lt_one))).mul
      (hasFPowerSeriesOnBall_degExp lam x).analyticAt
  have hts_g : TauCeti.taylorSeries g 0 - 1 =
      PowerSeries.C (gamma / (gamma + 1)) * (PowerSeries.degExp lam 1 - 1) := by
    change TauCeti.taylorSeries ((fun _ : ℝ ↦ gamma / (gamma + 1)) *
        (Real.degenerateExp lam 1 - (fun _ : ℝ ↦ (1 : ℝ))) + (fun _ : ℝ ↦ (1 : ℝ))) 0 - 1 = _
    rw [TauCeti.taylorSeries_add
        (analyticAt_const.mul
          ((hasFPowerSeriesOnBall_degExp lam 1).analyticAt.sub analyticAt_const))
        analyticAt_const,
      TauCeti.taylorSeries_mul analyticAt_const
        ((hasFPowerSeriesOnBall_degExp lam 1).analyticAt.sub analyticAt_const),
      TauCeti.taylorSeries_sub (hasFPowerSeriesOnBall_degExp lam 1).analyticAt analyticAt_const,
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, map_one, taylorSeries_degExp]
    ring
  have hts_F : TauCeti.taylorSeries F 0 = degApostolEulerSeries α x lam gamma := by
    change TauCeti.taylorSeries (((fun _ : ℝ ↦ (2 / (gamma + 1)) ^ α) * fun t ↦ (g t) ^ (-α)) *
        Real.degenerateExp lam x) 0 = _
    rw [TauCeti.taylorSeries_mul
        (analyticAt_const.mul
          (PowerSeries.analyticAt_rpow_of_pos (θ := -α) hg (by rw [hg0]; exact zero_lt_one)))
        (hasFPowerSeriesOnBall_degExp lam x).analyticAt,
      TauCeti.taylorSeries_mul analyticAt_const
        (PowerSeries.analyticAt_rpow_of_pos (θ := -α) hg (by rw [hg0]; exact zero_lt_one)),
      TauCeti.taylorSeries_const, taylorSeries_rpow_const_at_one hg hg0 (-α), hts_g,
      taylorSeries_degExp, degApostolEulerSeries_def]
  obtain ⟨r₁, hr₁, hsum₁⟩ := hasSum_of_analyticAt_zero hF hts_F
  have hden_cont : ContinuousAt (fun t : ℝ ↦ gamma * Real.degenerateExp lam 1 t + 1) 0 :=
    (continuousAt_const.mul (hasFPowerSeriesOnBall_degExp lam 1).analyticAt.continuousAt).add
      continuousAt_const
  obtain ⟨r₂, hr₂, hden⟩ := Metric.mem_nhds_iff.mp
    (hden_cont.eventually (Ioi_mem_nhds (by simpa using hg1_pos)))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun t ht ↦ ?_⟩
  have hden_pos : 0 < gamma * Real.degenerateExp lam 1 t + 1 :=
    hden (by simpa [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le ht (min_le_right _ _))
  have hval : F t =
      (2 / (gamma * Real.degenerateExp lam 1 t + 1)) ^ α * Real.degenerateExp lam x t := by
    dsimp [F]; congr 1
    have hgt : g t = (gamma * Real.degenerateExp lam 1 t + 1) / (gamma + 1) := by
      dsimp [g]; field_simp [hg1_pos.ne']; ring
    rw [hgt, Real.rpow_neg (div_nonneg hden_pos.le hg1_pos.le),
      ← Real.inv_rpow (div_nonneg hden_pos.le hg1_pos.le), inv_div,
      ← Real.mul_rpow (div_nonneg (by norm_num) hg1_pos.le) (div_nonneg hg1_pos.le hden_pos.le),
      div_mul_div_cancel₀ hg1_pos.ne']
  rw [← hval]
  simpa [degApostolEulerPoly_def] using hsum₁ t (lt_of_lt_of_le ht (min_le_left _ _))

/-- Convergent Taylor expansion around $t = 0$ ($t \neq 0$) for degenerate Apostol--Bernoulli
polynomials $B_n^{(m)}(x; \lambda; \gamma)$ of integer order $m \in \mathbb{N}$ (`eq. (19)`). -/
theorem eventually_hasSum_degApostolBernoulliPoly (m : ℕ) (x lam gamma : ℝ) :
    ∃ r > 0, ∀ t : ℝ, t ≠ 0 → |t| < r →
      HasSum (fun n : ℕ ↦ degApostolBernoulliPoly m x lam gamma n * t ^ n / (n.factorial : ℝ))
        ((t / (gamma * Real.degenerateExp lam 1 t - 1)) ^ m * Real.degenerateExp lam x t) := by
  by_cases hgamma : gamma = 1
  · subst hgamma
    let b : ℝ⟦X⟧ := PowerSeries.degenerateBernoulliNumberSeries lam
    obtain ⟨r₀, hr₀, hsum₀⟩ := Real.eventually_hasSum_degenerateBernoulli lam 0
    have hb_sum : ∀ t : ℝ, |t| < r₀ →
        HasSum (fun n : ℕ ↦ PowerSeries.coeff n b * t ^ n)
          (Real.degenerateBernoulliGenFun lam 0 t) := by
      intro t ht
      refine (hsum₀ t ht).congr_fun fun n ↦ ?_
      dsimp only [b]
      rw [Bernoulli.degenerateBernoulli_def, PowerSeries.degenerateBernoulliSeries_zero_right,
        eq_ratCast]
      push_cast
      have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn]
    have hb_norm : ∀ t : ℝ, |t| < r₀ / 2 →
        Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n b * t ^ n‖) := by
      intro t ht
      have hhalf : |r₀ / 2| < r₀ := by rw [abs_of_pos (half_pos hr₀)]; linarith
      obtain ⟨C, hC⟩ := (hb_sum (r₀ / 2) hhalf).summable.tendsto_atTop_zero.norm.bddAbove_range
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0, rfl⟩)
      have hq : |t| / (r₀ / 2) < 1 := (div_lt_one (half_pos hr₀)).mpr ht
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) hq).mul_left C)
      have hbn : |PowerSeries.coeff n b| * (r₀ / 2) ^ n ≤ C := by
        have h1 := hC ⟨n, rfl⟩; dsimp only at h1
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (half_pos hr₀)] at h1
        exact h1
      rw [Real.norm_eq_abs, abs_mul, abs_pow, div_pow]
      calc
        |PowerSeries.coeff n b| * |t| ^ n
          = (|PowerSeries.coeff n b| * (r₀ / 2) ^ n) * (|t| ^ n / (r₀ / 2) ^ n) := by
            field_simp [(half_pos hr₀).ne']
        _ ≤ C * (|t| ^ n / (r₀ / 2) ^ n) :=
            mul_le_mul_of_nonneg_right hbn (by positivity)
    have hpow_sum : ∀ (k : ℕ) {t : ℝ}, |t| < r₀ / 2 →
        HasSum (fun n : ℕ ↦ PowerSeries.coeff n (b ^ k) * t ^ n)
          ((Real.degenerateBernoulliGenFun lam 0 t) ^ k) ∧
        Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (b ^ k) * t ^ n‖) := by
      intro k t ht
      have ht0 : |t| < r₀ := lt_trans ht (half_lt_self hr₀)
      induction k with
      | zero =>
        refine ⟨(hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ by cases n <;> simp, ?_⟩
        exact (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.norm.congr fun n ↦ by cases n <;> simp
      | succ k ih =>
        rw [pow_succ, pow_succ]
        exact hasSum_powerSeries_mul ih.1 (hb_sum t ht0) ih.2 (hb_norm t ht)
    let r : ℝ := min (r₀ / 2) ((|lam| + 1)⁻¹)
    have hr : 0 < r := lt_min (half_pos hr₀) (inv_pos.mpr (by positivity))
    refine ⟨r, hr, fun t ht0 ht ↦ ?_⟩
    have ht_half : |t| < r₀ / 2 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht1 : |lam * t| < 1 :=
      abs_mul_lt_one_of_lt_inv lam t (lt_of_lt_of_le ht (min_le_right _ _))
    have hval : (Real.degenerateBernoulliGenFun lam 0 t) ^ m * Real.degenerateExp lam x t =
        (t / ((1 : ℝ) * Real.degenerateExp lam 1 t - 1)) ^ m * Real.degenerateExp lam x t := by
      rw [Real.degenerateBernoulliGenFun_of_ne_zero lam 0 ht0, Real.degenerateExp_zero_right,
        mul_one, one_mul]
    rw [← hval]
    refine (hasSum_powerSeries_mul (hpow_sum m ht_half).1 (hasSum_degExp_coeff ht1)
      (hpow_sum m ht_half).2 (summable_norm_coeff_degExp_mul_pow lam x t ht1)).1.congr_fun
      fun n ↦ ?_
    rw [degApostolBernoulliPoly_def, degApostolBernoulliSeries_one_right]
    dsimp only [b]
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn]
  · let d : ℝ → ℝ := fun t ↦ gamma * Real.degenerateExp lam 1 t - 1
    let dinv : ℝ → ℝ := d⁻¹
    let idR : ℝ → ℝ := fun t ↦ t
    let G : ℝ → ℝ := ((fun t ↦ d⁻¹ t ^ m) * (fun t : ℝ ↦ t ^ m)) * Real.degenerateExp lam x
    have hd : AnalyticAt ℝ d 0 :=
      (analyticAt_const.mul (hasFPowerSeriesOnBall_degExp lam 1).analyticAt).sub analyticAt_const
    have hd0 : d 0 ≠ 0 := by
      rw [show d 0 = gamma - 1 by simp [d]]; exact sub_ne_zero.mpr hgamma
    have hG : AnalyticAt ℝ G 0 :=
      (((hd.inv hd0).pow m).mul (analyticAt_id.pow m)).mul
        (hasFPowerSeriesOnBall_degExp lam x).analyticAt
    have hts_dinv : TauCeti.taylorSeries dinv 0 =
        Ring.inverse (PowerSeries.C gamma * PowerSeries.degExp lam 1 - 1) := by
      have hts_d : TauCeti.taylorSeries d 0 =
          PowerSeries.C gamma * PowerSeries.degExp lam 1 - 1 := by
        change TauCeti.taylorSeries
          ((fun _ : ℝ ↦ gamma) * Real.degenerateExp lam 1 - (fun _ : ℝ ↦ (1 : ℝ))) 0 = _
        rw [TauCeti.taylorSeries_sub
            (analyticAt_const.mul (hasFPowerSeriesOnBall_degExp lam 1).analyticAt)
            analyticAt_const,
          TauCeti.taylorSeries_mul analyticAt_const (hasFPowerSeriesOnBall_degExp lam 1).analyticAt,
          TauCeti.taylorSeries_const, TauCeti.taylorSeries_const, map_one, taylorSeries_degExp]
      rw [hd.taylorSeries_inv hd0, hts_d]
      set a : ℝ⟦X⟧ := PowerSeries.C gamma * PowerSeries.degExp lam 1 - 1
      have ha : IsUnit a := by
        rw [PowerSeries.isUnit_iff_constantCoeff,
          show PowerSeries.constantCoeff a = gamma - 1 by simp [a]]
        exact (sub_ne_zero.mpr hgamma).isUnit
      exact ha.mul_right_inj.mp
        ((PowerSeries.mul_inv_cancel a (by
          rw [show PowerSeries.constantCoeff a = gamma - 1 by simp [a]]
          exact sub_ne_zero.mpr hgamma)).trans (Ring.mul_inverse_cancel a ha).symm)
    have hts_id : TauCeti.taylorSeries idR 0 = PowerSeries.X := by
      have hdslope : dslope idR 0 = 1 := by
        ext t; by_cases ht : t = 0 <;> simp [idR, dslope_of_ne, slope_def_field, ht]
      rw [TauCeti.taylorSeries_eq_const_add_X_mul_dslope idR 0, hdslope, TauCeti.taylorSeries_one]
      simp [idR]
    have hts_G : TauCeti.taylorSeries G 0 = degApostolBernoulliSeries m x lam gamma := by
      have ha1 : AnalyticAt ℝ (dinv ^ m) 0 := (hd.inv hd0).pow m
      have hidR : AnalyticAt ℝ idR 0 := analyticAt_id
      have ha2 : AnalyticAt ℝ (idR ^ m) 0 := hidR.pow m
      have hG_eq : G = (dinv ^ m * idR ^ m) * Real.degenerateExp lam x := rfl
      rw [hG_eq, TauCeti.taylorSeries_mul (ha1.mul ha2)
        (hasFPowerSeriesOnBall_degExp lam x).analyticAt,
        TauCeti.taylorSeries_mul ha1 ha2, taylorSeries_pow (hd.inv hd0) m, hts_dinv,
        taylorSeries_pow hidR m, hts_id, taylorSeries_degExp,
        degApostolBernoulliSeries_of_ne_one m x lam hgamma]
    obtain ⟨r, hr, hsum⟩ := hasSum_of_analyticAt_zero hG hts_G
    refine ⟨r, hr, fun t _ ht ↦ ?_⟩
    have hval : G t = (t / (gamma * Real.degenerateExp lam 1 t - 1)) ^ m *
        Real.degenerateExp lam x t := by
      dsimp [G, dinv, idR, d]
      rw [← mul_pow, inv_mul_eq_div]
    rw [← hval]
    simpa [degApostolBernoulliPoly_def] using hsum t ht

end Papers.arxiv_2104_08833
