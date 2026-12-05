module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrei Caldararu, Yunfan He, Shengyuan Huang, "Moonshine at Landau-Ginzburg points",
arXiv:2107.12405v1, https://arxiv.org/abs/2107.12405 (DOI: https://doi.org/10.1090/proc/16667).
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Hypergeometric Transformations and Abel Wronskians at Landau–Ginzburg Points

This module proves the real-analytic hypergeometric transformation identities, connection formulas,
positivity bounds, Abel Wronskian derivative formulas, and boundary limits at `0⁺` needed for the
square (`j = 1728`) and hexagonal (`j = 0`) Landau–Ginzburg expansions in
Caldararu–He–Huang (`arXiv:2107.12405`).

1. **Uniqueness for `c = 1` Gauss ODE**: `analytic_eq_of_gaussODE_c_one` proves that two
   real-analytic solutions at `0` sharing the same value at `0` agree on a neighborhood of `0`.
2. **Fricke–Klein transformations**: `ordinaryHypergeometric_fricke_sq` (for `z ∈ (0, 1)`) and
   `ordinaryHypergeometric_fricke_hex` (for `u ∈ (1 / 2, 1)`) relate `₂F₁(1/12, 5/12; 1; ·)` to
   `₂F₁(1/4, 1/4; 1; 1 - z)` and `₂F₁(1/3, 1/3; 1; 1 - u)`.
3. **Connection formulas and Abel Wronskians on `(0, 1)`**: explicit connection constants,
   positivity and monotonicity, Wronskian evaluations, and `0⁺` ratio limits for both the square
   and hexagonal period pairs.

## Main declarations

* `Papers.arxiv_2107_12405.analytic_eq_of_gaussODE_c_one`.
* `Papers.arxiv_2107_12405.sqFrickeArg`,
  `Papers.arxiv_2107_12405.one_sub_sqFrickeArg`,
  `Papers.arxiv_2107_12405.sqFrickeArg_mem_Ioo`,
  `Papers.arxiv_2107_12405.ordinaryHypergeometric_fricke_sq`.
* `Papers.arxiv_2107_12405.hexFrickeArg`,
  `Papers.arxiv_2107_12405.one_sub_hexFrickeArg`,
  `Papers.arxiv_2107_12405.abs_hexFrickeArg_lt_one`,
  `Papers.arxiv_2107_12405.ordinaryHypergeometric_fricke_hex`.
* `Papers.arxiv_2107_12405.sqF1`, `Papers.arxiv_2107_12405.sqF2`,
  `Papers.arxiv_2107_12405.sqYPlus`, `Papers.arxiv_2107_12405.sqC1`,
  `Papers.arxiv_2107_12405.sqC2`, `Papers.arxiv_2107_12405.sqYMinus`,
  `Papers.arxiv_2107_12405.sqC1_pos`, `Papers.arxiv_2107_12405.sqC2_neg`,
  `Papers.arxiv_2107_12405.sqC1_mul_sqC2`,
  `Papers.arxiv_2107_12405.sqC2_div_sqC1`,
  `Papers.arxiv_2107_12405.sqYPlus_eq_connection`,
  `Papers.arxiv_2107_12405.sqYPlus_pos`,
  `Papers.arxiv_2107_12405.sqF1_pos`,
  `Papers.arxiv_2107_12405.sqF2_pos`,
  `Papers.arxiv_2107_12405.sqYMinus_gt_sqYPlus`,
  `Papers.arxiv_2107_12405.wronskian_sqF1_sqF2`,
  `Papers.arxiv_2107_12405.hasDerivAt_sqYMinus_div_sqYPlus`,
  `Papers.arxiv_2107_12405.tendsto_sqYMinus_div_sqYPlus_zero`.
* `Papers.arxiv_2107_12405.hexF1`, `Papers.arxiv_2107_12405.hexF2`,
  `Papers.arxiv_2107_12405.hexYPlus`, `Papers.arxiv_2107_12405.hexC1`,
  `Papers.arxiv_2107_12405.hexC2`, `Papers.arxiv_2107_12405.hexYMinus`,
  `Papers.arxiv_2107_12405.hexC1_pos`,
  `Papers.arxiv_2107_12405.hexC2_neg`,
  `Papers.arxiv_2107_12405.hexC1_mul_hexC2`,
  `Papers.arxiv_2107_12405.hexC2_div_hexC1`,
  `Papers.arxiv_2107_12405.hexYPlus_eq_connection`,
  `Papers.arxiv_2107_12405.hexYPlus_pos`,
  `Papers.arxiv_2107_12405.hexF1_pos`,
  `Papers.arxiv_2107_12405.hexF2_pos`,
  `Papers.arxiv_2107_12405.hexYMinus_gt_hexYPlus`,
  `Papers.arxiv_2107_12405.wronskian_hexF1_hexF2`,
  `Papers.arxiv_2107_12405.hasDerivAt_hexY_ratio`,
  `Papers.arxiv_2107_12405.tendsto_hexY_ratio_zero`.

## Source correspondence

* Background analytic identities supporting `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_12405

open Filter
open scoped Topology Real

/-! ### 1. Analytic Helpers and `c = 1` Gauss ODE Uniqueness -/

section Helpers

private lemma analyticAt_rpow_const_of_pos {f : ℝ → ℝ} {x p : ℝ} (hf : AnalyticAt ℝ f x)
    (hfx : 0 < f x) : AnalyticAt ℝ (fun t ↦ (f t) ^ p) x := by
  have hexp : AnalyticAt ℝ (fun t ↦ Real.exp (Real.log (f t) * p)) x :=
    ((hf.log hfx).mul analyticAt_const).rexp'
  refine hexp.congr ?_
  filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hfx)] with t ht
  exact (Real.rpow_def_of_pos ht p).symm

private lemma analyticAt_ordinaryHypergeometric_of_abs_lt_one (a b c : ℝ) {x : ℝ}
    (hx : |x| < 1) : AnalyticAt ℝ (ordinaryHypergeometric a b c : ℝ → ℝ) x :=
  TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c x
    (by simpa [Metric.mem_ball, Real.dist_eq] using hx)

private lemma mul_rpow_sub_one {t : ℝ} (ht : 0 < t) (p : ℝ) : t * t ^ (p - 1) = t ^ p := by
  calc t * t ^ (p - 1) = t ^ (1 : ℝ) * t ^ (p - 1) := by rw [Real.rpow_one]
    _ = t ^ (1 + (p - 1)) := (Real.rpow_add ht 1 (p - 1)).symm
    _ = t ^ p := by ring_nf

private lemma hasDerivAt_sub_div_rpow {a d p x : ℝ} (ha : 0 < a - x) (hd : 0 < d) :
    HasDerivAt (fun t ↦ ((a - t) / d) ^ p) ((-p / (a - x)) * ((a - x) / d) ^ p) x := by
  have hpos : 0 < (a - x) / d := div_pos ha hd
  have hbase : HasDerivAt (fun t : ℝ ↦ (a - t) / d) (-1 / d) x := by
    simpa using (((hasDerivAt_id x).const_sub a).div_const d).congr_deriv (by ring)
  have hpow := (Real.hasDerivAt_rpow_const (Or.inl hpos.ne') (p := p)).comp x hbase
  have hrp : ((a - x) / d) ^ (p - 1) = (d / (a - x)) * ((a - x) / d) ^ p := by
    have hmul := mul_rpow_sub_one hpos p
    field_simp [ha.ne', hd.ne'] at hmul ⊢
    linarith
  refine hpow.congr_deriv ?_
  rw [hrp]
  field_simp [ha.ne', hd.ne']

private lemma hasDerivAt_const_sub_pow (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (c - s) ^ n) (-(n : ℝ) * (c - x) ^ (n - 1)) x := by
  have hc : HasDerivAt (fun s : ℝ ↦ c - s) (-1) x := by
    simpa only [id_eq] using (hasDerivAt_id' x).const_sub c
  exact (hc.pow n).congr_deriv (by ring)

private lemma hasDerivAt_inv_const_mul_sub (k a x : ℝ) (hk : k ≠ 0) (ha : a - x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 1 / (k * (a - t))) (1 / (k * (a - x) ^ 2)) x := by
  have hl : HasDerivAt (fun t : ℝ ↦ k * (a - t)) (-k) x := by
    simpa only [id_eq] using (((hasDerivAt_id' x).const_sub a).const_mul k).congr_deriv (by ring)
  refine (hl.inv (mul_ne_zero hk ha)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ one_div _) |>.congr_deriv ?_
  field_simp [hk, ha]

private lemma hasDerivAt_mul_comp_gauss {U : Set ℝ} (hU : IsOpen U) {w : ℝ} (hw : w ∈ U)
    {A r φ φ' y : ℝ → ℝ} {r' φ'' : ℝ}
    (hy : ∀ t ∈ U, AnalyticAt ℝ y (φ t))
    (hA : ∀ t ∈ U, HasDerivAt A (r t * A t) t) (hr : HasDerivAt r r' w)
    (hφ : ∀ t ∈ U, HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' φ'' w) :
    let F : ℝ → ℝ := fun t ↦ A t * y (φ t)
    deriv F w = A w * (r w * y (φ w) + φ' w * deriv y (φ w)) ∧
    deriv (deriv F) w = A w * ((r' + r w ^ 2) * y (φ w) +
      (2 * r w * φ' w + φ'') * deriv y (φ w) + φ' w ^ 2 * deriv (deriv y) (φ w)) := by
  intro F
  have hF_deriv : ∀ t ∈ U, HasDerivAt F (A t * (r t * y (φ t) + φ' t * deriv y (φ t))) t :=
    fun t ht ↦ by
      have hyc : HasDerivAt (fun s ↦ y (φ s)) (deriv y (φ t) * φ' t) t :=
        (hy t ht).differentiableAt.hasDerivAt.comp t (hφ t ht)
      exact ((hA t ht).mul hyc).congr_deriv (by ring)
  refine ⟨(hF_deriv w hw).deriv, ?_⟩
  have hdF_ev : deriv F =ᶠ[𝓝 w] fun t ↦ A t * (r t * y (φ t) + φ' t * deriv y (φ t)) := by
    filter_upwards [hU.mem_nhds hw] with t ht
    exact (hF_deriv t ht).deriv
  have hyc1 : HasDerivAt (fun s ↦ y (φ s)) (deriv y (φ w) * φ' w) w :=
    (hy w hw).differentiableAt.hasDerivAt.comp w (hφ w hw)
  have hyc2 : HasDerivAt (fun s ↦ deriv y (φ s)) (deriv (deriv y) (φ w) * φ' w) w :=
    (hy w hw).deriv.differentiableAt.hasDerivAt.comp w (hφ w hw)
  have hinner : HasDerivAt (fun t ↦ r t * y (φ t) + φ' t * deriv y (φ t))
      ((r' * y (φ w) + r w * (deriv y (φ w) * φ' w)) +
        (φ'' * deriv y (φ w) + φ' w * (deriv (deriv y) (φ w) * φ' w))) w :=
    (hr.mul hyc1).add (hφ'.mul hyc2)
  have hd2 := ((hA w hw).mul hinner).congr_of_eventuallyEq hdF_ev
  rw [hd2.deriv]
  ring

private lemma gauss_ode_pullback_eq_zero {a b w A r r' φ φ' φ'' y y' y'' lam : ℝ}
    (hC2 : w * (1 - w) * φ' ^ 2 = lam * (φ * (1 - φ)))
    (hC1 : w * (1 - w) * (2 * r * φ' + φ'') + (1 - (a + b + 1) * w) * φ' =
      lam * (1 - 3 / 2 * φ))
    (hC0 : w * (1 - w) * (r' + r ^ 2) + (1 - (a + b + 1) * w) * r - a * b =
      lam * (-5 / 144))
    (hode : φ * (1 - φ) * y'' + (1 - (1 / 12 + 5 / 12 + 1) * φ) * y' -
      1 / 12 * (5 / 12) * y = 0) :
    w * (1 - w) * (A * ((r' + r ^ 2) * y + (2 * r * φ' + φ'') * y' + φ' ^ 2 * y'')) +
      (1 - (a + b + 1) * w) * (A * (r * y + φ' * y')) - a * b * (A * y) = 0 := by
  have h32 : (1 / 12 : ℝ) + 5 / 12 + 1 = 3 / 2 := by norm_num
  have h5144 : (1 / 12 : ℝ) * (5 / 12) = 5 / 144 := by norm_num
  linear_combination A * (y'' * hC2 + y' * hC1 + y * hC0 + lam * hode +
    lam * y' * φ * h32 + lam * y * h5144)

private lemma tendsto_ordinaryHypergeometric_zero_right (a b c : ℝ) :
    Tendsto (ordinaryHypergeometric a b c : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hc : ContinuousAt (ordinaryHypergeometric a b c : ℝ → ℝ) 0 :=
    (analyticAt_ordinaryHypergeometric_of_abs_lt_one a b c (by norm_num)).continuousAt
  simpa only [ordinaryHypergeometric_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds

end Helpers

/-- **Uniqueness at `0` for the `c = 1` Gauss hypergeometric ODE**: if `f` and `g` are real-analytic
at `0`, satisfy `f 0 = g 0`, and both satisfy
`w * (1 - w) * F''(w) + (1 - (a + b + 1) * w) * F'(w) - a * b * F(w) = 0` on a neighborhood of `0`,
then `f` and `g` agree on a neighborhood of `0`. -/
theorem analytic_eq_of_gaussODE_c_one {a b : ℝ} {f g : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (h0 : f 0 = g 0)
    (hode_f : ∀ᶠ w in 𝓝 (0 : ℝ),
      w * (1 - w) * deriv (deriv f) w + (1 - (a + b + 1) * w) * deriv f w - a * b * f w = 0)
    (hode_g : ∀ᶠ w in 𝓝 (0 : ℝ),
      w * (1 - w) * deriv (deriv g) w + (1 - (a + b + 1) * w) * deriv g w - a * b * g w = 0) :
    f =ᶠ[𝓝 (0 : ℝ)] g := by
  by_contra hne
  let H : ℝ → ℝ := fun w ↦ f w - g w
  have hH : AnalyticAt ℝ H 0 := hf.sub hg
  have hH_nottop : analyticOrderAt H 0 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    exact hne (htop.mono fun w hw ↦ sub_eq_zero.mp hw)
  obtain ⟨q, hq_at, hq0, hHq⟩ := hH.analyticOrderAt_ne_top.mp hH_nottop
  set n : ℕ := analyticOrderNatAt H 0
  have hn_ne : n ≠ 0 := by
    intro hn0
    have hval := hHq.self_of_nhds
    simp only [H, hn0, sub_zero, pow_zero, one_smul] at hval
    exact hq0 (by linarith [hval, h0])
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  have hHq' : H =ᶠ[𝓝 (0 : ℝ)] fun w ↦ w ^ (m + 1) * q w := by
    filter_upwards [hHq] with w hw
    simpa [hm] using hw
  have hH_ode : ∀ᶠ w in 𝓝 (0 : ℝ),
      w * (1 - w) * deriv (deriv H) w + (1 - (a + b + 1) * w) * deriv H w - a * b * H w = 0 := by
    filter_upwards [hode_f, hode_g, hf.eventually_analyticAt, hg.eventually_analyticAt] with
      w hwf hwg hfw hgw
    have hd_ev : deriv H =ᶠ[𝓝 w] fun t ↦ deriv f t - deriv g t := by
      filter_upwards [hfw.eventually_analyticAt, hgw.eventually_analyticAt] with t hft hgt
      exact deriv_fun_sub hft.differentiableAt hgt.differentiableAt
    have hd1 : deriv H w = deriv f w - deriv g w := hd_ev.self_of_nhds
    have hd2 : deriv (deriv H) w = deriv (deriv f) w - deriv (deriv g) w := by
      rw [hd_ev.deriv_eq, deriv_fun_sub hfw.deriv.differentiableAt hgw.deriv.differentiableAt]
    rw [hd1, hd2]
    dsimp only [H]
    linear_combination hwf - hwg
  have hderiv_ev : ∀ᶠ w in 𝓝 (0 : ℝ),
      deriv H w = (m + 1 : ℝ) * w ^ m * q w + w ^ (m + 1) * deriv q w ∧
      deriv (deriv H) w = (m + 1 : ℝ) * (m : ℝ) * w ^ (m - 1) * q w +
        2 * (m + 1 : ℝ) * w ^ m * deriv q w + w ^ (m + 1) * deriv (deriv q) w := by
    obtain ⟨U, hU_sub, hU_open, hU0⟩ := eventually_nhds_iff.mp
      (hHq'.and hq_at.eventually_analyticAt)
    have hd1_on : ∀ t ∈ U, deriv H t =
        (m + 1 : ℝ) * t ^ m * q t + t ^ (m + 1) * deriv q t := fun t ht ↦ by
      have hloc : H =ᶠ[𝓝 t] fun s ↦ s ^ (m + 1) * q s :=
        eventually_of_mem (hU_open.mem_nhds ht) fun s hs ↦ (hU_sub s hs).1
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (m + 1)) ((m + 1 : ℝ) * t ^ m) t := by
        simpa using hasDerivAt_pow (m + 1) t
      have hmul := (hpow.mul (hU_sub t ht).2.differentiableAt.hasDerivAt).congr_of_eventuallyEq hloc
      rw [hmul.deriv]
    filter_upwards [hU_open.mem_nhds hU0] with w hw
    refine ⟨hd1_on w hw, ?_⟩
    have hd1_ev : deriv H =ᶠ[𝓝 w] fun t ↦
        (m + 1 : ℝ) * t ^ m * q t + t ^ (m + 1) * deriv q t :=
      eventually_of_mem (hU_open.mem_nhds hw) hd1_on
    have hqw := (hU_sub w hw).2
    have hpow_m : HasDerivAt (fun t : ℝ ↦ t ^ m) ((m : ℝ) * w ^ (m - 1)) w :=
      hasDerivAt_pow m w
    have hpow_m1 : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1)) ((m + 1 : ℝ) * w ^ m) w := by
      simpa using hasDerivAt_pow (m + 1) w
    have h1 := (hpow_m.const_mul (m + 1 : ℝ)).mul hqw.differentiableAt.hasDerivAt
    have h2 := hpow_m1.mul hqw.deriv.differentiableAt.hasDerivAt
    have hsum := (h1.add h2).congr_of_eventuallyEq hd1_ev
    rw [hsum.deriv]
    ring
  let R : ℝ → ℝ := fun w ↦
    (1 - w) * ((m : ℝ) * (m + 1) * q w + 2 * (m + 1) * w * deriv q w +
      w ^ 2 * deriv (deriv q) w) +
    (1 - (a + b + 1) * w) * ((m + 1) * q w + w * deriv q w) - a * b * (w * q w)
  have hR_zero : ∀ᶠ w in 𝓝[≠] (0 : ℝ), R w = 0 := by
    filter_upwards [self_mem_nhdsWithin, hHq'.filter_mono nhdsWithin_le_nhds,
      hH_ode.filter_mono nhdsWithin_le_nhds, hderiv_ev.filter_mono nhdsWithin_le_nhds] with
      w hw0 hHw hodew ⟨hd1w, hd2w⟩
    have hpow_rel : w * ((m : ℝ) * w ^ (m - 1)) = (m : ℝ) * w ^ m := by
      cases m with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, pow_succ]; ring
    have hpow2 : w * w ^ (m + 1) = w ^ m * w ^ 2 := by
      rw [pow_succ, pow_succ]; ring
    have hfact : w ^ m * R w = 0 := calc
      w ^ m * R w
          = (1 - w) * ((m * w ^ m) * (m + 1) * q w + 2 * (m + 1) * w ^ m * w * deriv q w +
              (w ^ m * w ^ 2) * deriv (deriv q) w) +
            (1 - (a + b + 1) * w) * ((m + 1) * w ^ m * q w + (w ^ m * w) * deriv q w) -
            a * b * ((w ^ m * w) * q w) := by dsimp only [R]; ring
      _ = (1 - w) * (w * (m * (m + 1) * w ^ (m - 1)) * q w +
              2 * (m + 1) * w ^ m * w * deriv q w + w * w ^ (m + 1) * deriv (deriv q) w) +
            (1 - (a + b + 1) * w) * ((m + 1) * w ^ m * q w + w ^ (m + 1) * deriv q w) -
            a * b * (w ^ (m + 1) * q w) := by
          rw [← hpow_rel, ← hpow2, ← pow_succ w m]; ring
      _ = w * (1 - w) * deriv (deriv H) w + (1 - (a + b + 1) * w) * deriv H w - a * b * H w := by
          rw [hHw, hd1w, hd2w]; ring
      _ = 0 := hodew
    exact (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero m hw0)
  have hR_cont : ContinuousAt R 0 := by
    have hc0 : ContinuousAt q 0 := hq_at.continuousAt
    have hc1 : ContinuousAt (deriv q) 0 := hq_at.deriv.continuousAt
    have hc2 : ContinuousAt (deriv (deriv q)) 0 := hq_at.deriv.deriv.continuousAt
    dsimp only [R]
    fun_prop
  have hR0 : R 0 = 0 :=
    tendsto_nhds_unique (hR_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hR_zero.mono fun _ h ↦ h.symm))
  have hR0_val : R 0 = ((m : ℝ) + 1) ^ 2 * q 0 := by
    dsimp only [R]
    ring
  rw [hR0_val] at hR0
  have hm1 : ((m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  exact hq0 ((mul_eq_zero.mp hR0).resolve_left hm1)

/-! ### 2. Quadratic and Cubic Fricke–Klein Hypergeometric Transformations -/

section FrickeKlein

/-- Argument of the quadratic Fricke–Klein transformation at the square point. -/
def sqFrickeArg (z : ℝ) : ℝ := 27 * (1 - z) ^ 2 / (3 + z) ^ 3

/-- Definitional unfolding of `sqFrickeArg`. -/
theorem sqFrickeArg_def (z : ℝ) : sqFrickeArg z = 27 * (1 - z) ^ 2 / (3 + z) ^ 3 := rfl

/-- Complementary identity `1 - sqFrickeArg z = z * (9 - z) ^ 2 / (3 + z) ^ 3`. -/
theorem one_sub_sqFrickeArg {z : ℝ} (hz : 3 + z ≠ 0) :
    1 - sqFrickeArg z = z * (9 - z) ^ 2 / (3 + z) ^ 3 := by
  rw [sqFrickeArg_def]
  field_simp [hz]
  ring

/-- For `z ∈ (0, 1)`, the Fricke–Klein argument `sqFrickeArg z` lies in `(0, 1)`. -/
theorem sqFrickeArg_mem_Ioo {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    sqFrickeArg z ∈ Set.Ioo (0 : ℝ) 1 := by
  have hz0 : 0 < z := hz.1
  have hz1 : z < 1 := hz.2
  have h3z : 0 < 3 + z := by linarith
  have h9z : 0 < 9 - z := by linarith
  refine ⟨?_, ?_⟩
  · rw [sqFrickeArg_def]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hz1))) (pow_pos h3z 3)
  · rw [← sub_pos, one_sub_sqFrickeArg h3z.ne']
    exact div_pos (mul_pos hz0 (sq_pos_of_pos h9z)) (pow_pos h3z 3)

private lemma sqFricke_phi_abs_lt_one {w : ℝ} (hw : w ∈ Set.Ioo (-1 / 2 : ℝ) 1) :
    |27 * w ^ 2 / (4 - w) ^ 3| < 1 := by
  have h4w : 0 < 4 - w := by linarith [hw.2]
  have h1w : 0 < 1 - w := by linarith [hw.2]
  have h8w : 0 < 8 + w := by linarith [hw.1]
  have hnonneg : 0 ≤ 27 * w ^ 2 / (4 - w) ^ 3 := by positivity
  rw [abs_of_nonneg hnonneg, ← sub_pos]
  have h1 : 1 - 27 * w ^ 2 / (4 - w) ^ 3 = (1 - w) * (8 + w) ^ 2 / (4 - w) ^ 3 := by
    field_simp [h4w.ne']
    ring
  rw [h1]
  positivity

private lemma sqFricke_ode {w : ℝ} (hw : w ∈ Set.Ioo (-1 / 2 : ℝ) 1) :
    let F : ℝ → ℝ := fun t ↦ ((4 - t) / 4) ^ (-(1 : ℝ) / 4) *
      ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (27 * t ^ 2 / (4 - t) ^ 3)
    w * (1 - w) * deriv (deriv F) w + (1 - (1 / 4 + 1 / 4 + 1) * w) * deriv F w -
      1 / 4 * (1 / 4) * F w = 0 := by
  intro F
  let U : Set ℝ := Set.Ioo (-1 / 2 : ℝ) 1
  let y : ℝ → ℝ := ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1
  let φ : ℝ → ℝ := fun t ↦ 27 * t ^ 2 / (4 - t) ^ 3
  let φ' : ℝ → ℝ := fun t ↦ 27 * t * (8 + t) / (4 - t) ^ 4
  let A : ℝ → ℝ := fun t ↦ ((4 - t) / 4) ^ (-(1 : ℝ) / 4)
  let r : ℝ → ℝ := fun t ↦ 1 / (4 * (4 - t))
  have h4w : 0 < 4 - w := by linarith [hw.2]
  have hy_at : ∀ t ∈ U, AnalyticAt ℝ y (φ t) := fun t ht ↦
    analyticAt_ordinaryHypergeometric_of_abs_lt_one (1 / 12) (5 / 12) 1
      (sqFricke_phi_abs_lt_one ht)
  have hA_deriv : ∀ t ∈ U, HasDerivAt A (r t * A t) t := fun t ht ↦ by
    have h4t : 0 < 4 - t := by linarith [ht.2]
    have h := hasDerivAt_sub_div_rpow (a := 4) (d := 4) (p := -(1 : ℝ) / 4) (x := t) h4t
      (by norm_num)
    refine h.congr_deriv ?_
    dsimp only [r, A]
    congr 1
    field_simp [h4t.ne']
  have hr_deriv : HasDerivAt r (1 / (4 * (4 - w) ^ 2)) w :=
    hasDerivAt_inv_const_mul_sub 4 4 w (by norm_num) h4w.ne'
  have hφ_deriv : ∀ t ∈ U, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have h4t : (4 - t) ≠ 0 := by linarith [ht.2]
    have hnum : HasDerivAt (fun s : ℝ ↦ 27 * s ^ 2) (54 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul (27 : ℝ)).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ (4 - s) ^ 3) (-3 * (4 - t) ^ 2) t :=
      (hasDerivAt_const_sub_pow 4 3 t).congr_deriv (by norm_num)
    refine (hnum.div hden (pow_ne_zero 3 h4t)).congr_deriv ?_
    dsimp only [φ']; field_simp [h4t]; ring
  have hφ'_deriv : HasDerivAt φ' (54 * (16 + 16 * w + w ^ 2) / (4 - w) ^ 5) w := by
    have hnum : HasDerivAt (fun s : ℝ ↦ 27 * s * (8 + s)) (27 * (8 + 2 * w)) w :=
      (((hasDerivAt_id' w).const_mul (27 : ℝ)).mul ((hasDerivAt_id' w).const_add 8)).congr_deriv
        (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ (4 - s) ^ 4) (-4 * (4 - w) ^ 3) w :=
      (hasDerivAt_const_sub_pow 4 4 w).congr_deriv (by norm_num)
    refine (hnum.div hden (pow_ne_zero 4 h4w.ne')).congr_deriv ?_
    field_simp [h4w.ne']; ring
  obtain ⟨hd1, hd2⟩ := hasDerivAt_mul_comp_gauss isOpen_Ioo hw hy_at hA_deriv hr_deriv hφ_deriv
    hφ'_deriv
  have hode_y := ordinaryHypergeometric_ode (1 / 12 : ℝ) (5 / 12) (c := 1)
    (fun n ↦ by positivity) (z := φ w)
    (by rw [Real.norm_eq_abs]; exact sqFricke_phi_abs_lt_one hw)
  have hF_eq : F = fun t ↦ A t * y (φ t) := rfl
  rw [hF_eq, hd1, hd2]
  dsimp only [F, A, r, φ, φ']
  have hC2 : w * (1 - w) * (27 * w * (8 + w) / (4 - w) ^ 4) ^ 2 =
      (27 * w / (4 - w) ^ 2) *
        (27 * w ^ 2 / (4 - w) ^ 3 * (1 - 27 * w ^ 2 / (4 - w) ^ 3)) := by
    field_simp [h4w.ne']; ring
  have hC1 : w * (1 - w) * (2 * (1 / (4 * (4 - w))) * (27 * w * (8 + w) / (4 - w) ^ 4) +
        54 * (16 + 16 * w + w ^ 2) / (4 - w) ^ 5) +
      (1 - (1 / 4 + 1 / 4 + 1) * w) * (27 * w * (8 + w) / (4 - w) ^ 4) =
      (27 * w / (4 - w) ^ 2) * (1 - 3 / 2 * (27 * w ^ 2 / (4 - w) ^ 3)) := by
    field_simp [h4w.ne']; ring
  have hC0 : w * (1 - w) * (1 / (4 * (4 - w) ^ 2) + (1 / (4 * (4 - w))) ^ 2) +
      (1 - (1 / 4 + 1 / 4 + 1) * w) * (1 / (4 * (4 - w))) - 1 / 4 * (1 / 4) =
      (27 * w / (4 - w) ^ 2) * (-5 / 144) := by
    field_simp [h4w.ne']; ring
  exact gauss_ode_pullback_eq_zero hC2 hC1 hC0 hode_y

private lemma fricke_eq_of_gaussODE {a b lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi)
    (hlo1 : -1 ≤ lo) (hhi1 : hi ≤ 1) {F : ℝ → ℝ}
    (hF_an : AnalyticOnNhd ℝ F (Set.Ioo lo hi)) (hF0 : F 0 = 1)
    (hF_ode : ∀ w ∈ Set.Ioo lo hi,
      w * (1 - w) * deriv (deriv F) w + (1 - (a + b + 1) * w) * deriv F w - a * b * F w = 0) :
    ∀ w ∈ Set.Ioo lo hi, F w = ordinaryHypergeometric a b 1 w := by
  let U : Set ℝ := Set.Ioo lo hi
  let G : ℝ → ℝ := ordinaryHypergeometric a b 1
  have hG_an : AnalyticOnNhd ℝ G U := fun w hw ↦
    analyticAt_ordinaryHypergeometric_of_abs_lt_one a b 1
      (abs_lt.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have h0 : (0 : ℝ) ∈ U := ⟨hlo, hhi⟩
  have hode_F : ∀ᶠ w in 𝓝 (0 : ℝ),
      w * (1 - w) * deriv (deriv F) w + (1 - (a + b + 1) * w) * deriv F w - a * b * F w = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with w hw using hF_ode w hw
  have hode_G : ∀ᶠ w in 𝓝 (0 : ℝ),
      w * (1 - w) * deriv (deriv G) w + (1 - (a + b + 1) * w) * deriv G w - a * b * G w = 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with w hw
    exact ordinaryHypergeometric_ode a b (c := 1) (fun n ↦ by positivity)
      (by rw [Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)
  have hev := analytic_eq_of_gaussODE_c_one (hF_an 0 h0) (hG_an 0 h0) (by simp [G, hF0])
    hode_F hode_G
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq hG_an isPreconnected_Ioo h0 hev

/-- **Square-point Fricke–Klein transformation**: for `z ∈ (0, 1)`,
`₂F₁(1/12, 5/12; 1; 27 * (1 - z)^2 / (3 + z)^3) = ((3 + z) / 4)^(1/4) * ₂F₁(1/4, 1/4; 1; 1 - z)`.
-/
theorem ordinaryHypergeometric_fricke_sq {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (27 * (1 - z) ^ 2 / (3 + z) ^ 3) =
      ((3 + z) / 4) ^ ((1 : ℝ) / 4) * ordinaryHypergeometric (1 / 4 : ℝ) (1 / 4) 1 (1 - z) := by
  let U : Set ℝ := Set.Ioo (-1 / 2 : ℝ) 1
  let F : ℝ → ℝ := fun w ↦ ((4 - w) / 4) ^ (-(1 : ℝ) / 4) *
    ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (27 * w ^ 2 / (4 - w) ^ 3)
  have hF_an : AnalyticOnNhd ℝ F U := fun w hw ↦ by
    have h4w : 0 < 4 - w := by linarith [hw.2]
    have hpow : AnalyticAt ℝ (fun t ↦ ((4 - t) / 4) ^ (-(1 : ℝ) / 4)) w :=
      analyticAt_rpow_const_of_pos (by fun_prop) (by positivity)
    have hphi : AnalyticAt ℝ (fun t ↦ 27 * t ^ 2 / (4 - t) ^ 3) w := by
      fun_prop (disch := exact pow_ne_zero 3 h4w.ne')
    have hy : AnalyticAt ℝ (fun t ↦
        ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (27 * t ^ 2 / (4 - t) ^ 3)) w :=
      AnalyticAt.comp (g := ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1)
        (f := fun t ↦ 27 * t ^ 2 / (4 - t) ^ 3)
        (analyticAt_ordinaryHypergeometric_of_abs_lt_one (1 / 12) (5 / 12) 1
          (sqFricke_phi_abs_lt_one hw)) hphi
    exact hpow.fun_mul hy
  have hFz := fricke_eq_of_gaussODE (a := 1 / 4) (b := 1 / 4) (by norm_num) one_pos
    (by norm_num) le_rfl hF_an (by simp [F]) (fun _ hw ↦ sqFricke_ode hw) (1 - z)
    ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hpos : 0 < (3 + z) / 4 := by linarith [hz.1]
  have hmul : ((3 + z) / 4) ^ ((1 : ℝ) / 4) * ((3 + z) / 4) ^ (-(1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add hpos, show (1 : ℝ) / 4 + -(1 : ℝ) / 4 = 0 by ring, Real.rpow_zero]
  dsimp only [F] at hFz
  rw [show (4 - (1 - z)) / 4 = (3 + z) / 4 by ring, show 4 - (1 - z) = 3 + z by ring] at hFz
  calc ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (27 * (1 - z) ^ 2 / (3 + z) ^ 3)
      = ((3 + z) / 4) ^ ((1 : ℝ) / 4) * (((3 + z) / 4) ^ (-(1 : ℝ) / 4) *
          ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (27 * (1 - z) ^ 2 / (3 + z) ^ 3)) := by
        rw [← mul_assoc, hmul, one_mul]
    _ = ((3 + z) / 4) ^ ((1 : ℝ) / 4) * ordinaryHypergeometric (1 / 4 : ℝ) (1 / 4) 1 (1 - z) := by
        rw [hFz]

/-- Argument of the cubic Fricke–Klein transformation at the hexagonal point. -/
def hexFrickeArg (u : ℝ) : ℝ := -64 * (1 - u) ^ 3 / (u * (8 + u) ^ 3)

/-- Definitional unfolding of `hexFrickeArg`. -/
theorem hexFrickeArg_def (u : ℝ) :
    hexFrickeArg u = -64 * (1 - u) ^ 3 / (u * (8 + u) ^ 3) := rfl

/-- Complementary identity `1 - hexFrickeArg u = (8 + 20 * u - u ^ 2) ^ 2 / (u * (8 + u) ^ 3)`. -/
theorem one_sub_hexFrickeArg {u : ℝ} (hu : u ≠ 0) (hu8 : 8 + u ≠ 0) :
    1 - hexFrickeArg u = (8 + 20 * u - u ^ 2) ^ 2 / (u * (8 + u) ^ 3) := by
  rw [hexFrickeArg_def]
  field_simp [hu, hu8]
  ring

private lemma hexFricke_psi_abs_lt_one {w : ℝ} (hw : w ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    |-64 * w ^ 3 / ((1 - w) * (9 - w) ^ 3)| < 1 := by
  have h1w : 1 / 2 < 1 - w := by linarith [hw.2]
  have h9w : 8 < 9 - w := by linarith [hw.2]
  have h9w3 : 512 < (9 - w) ^ 3 := by
    have hpow : (8 : ℝ) ^ 3 < (9 - w) ^ 3 := by gcongr
    linarith
  have hden : 256 < (1 - w) * (9 - w) ^ 3 := by nlinarith
  have hw_abs : |w| < 1 / 2 := abs_lt.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hnum : |-64 * w ^ 3| < 8 := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_pow]
    have hpow : |w| ^ 3 < (1 / 2 : ℝ) ^ 3 := by gcongr
    linarith
  rw [abs_div, abs_of_pos (by linarith : 0 < (1 - w) * (9 - w) ^ 3), div_lt_one (by linarith)]
  linarith

/-- For `u ∈ (1 / 2, 1)`, the Fricke–Klein argument satisfies `|hexFrickeArg u| < 1`. -/
theorem abs_hexFrickeArg_lt_one {u : ℝ} (hu1 : 1 / 2 < u) (hu2 : u < 1) :
    |hexFrickeArg u| < 1 := by
  rw [hexFrickeArg_def, show u * (8 + u) ^ 3 = (1 - (1 - u)) * (9 - (1 - u)) ^ 3 by ring]
  exact hexFricke_psi_abs_lt_one ⟨by linarith, by linarith⟩

private lemma hexFricke_ode {w : ℝ} (hw : w ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :
    let F : ℝ → ℝ := fun t ↦ ((9 - t) / 9) ^ (-(1 : ℝ) / 4) * (1 - t) ^ (-(1 : ℝ) / 12) *
      ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (-64 * t ^ 3 / ((1 - t) * (9 - t) ^ 3))
    w * (1 - w) * deriv (deriv F) w + (1 - (1 / 3 + 1 / 3 + 1) * w) * deriv F w -
      1 / 3 * (1 / 3) * F w = 0 := by
  intro F
  let U : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  let y : ℝ → ℝ := ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1
  let ψ : ℝ → ℝ := fun t ↦ -64 * t ^ 3 / ((1 - t) * (9 - t) ^ 3)
  let ψ' : ℝ → ℝ := fun t ↦ -64 * t ^ 2 * (27 - 18 * t - t ^ 2) / ((1 - t) ^ 2 * (9 - t) ^ 4)
  let A : ℝ → ℝ := fun t ↦ ((9 - t) / 9) ^ (-(1 : ℝ) / 4) * (1 - t) ^ (-(1 : ℝ) / 12)
  let r : ℝ → ℝ := fun t ↦ 1 / (4 * (9 - t)) + 1 / (12 * (1 - t))
  have h1w : 0 < 1 - w := by linarith [hw.2]
  have h9w : 0 < 9 - w := by linarith [hw.2]
  have hy_at : ∀ t ∈ U, AnalyticAt ℝ y (ψ t) := fun t ht ↦
    analyticAt_ordinaryHypergeometric_of_abs_lt_one (1 / 12) (5 / 12) 1
      (hexFricke_psi_abs_lt_one ht)
  have hA_deriv : ∀ t ∈ U, HasDerivAt A (r t * A t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h9t : 0 < 9 - t := by linarith [ht.2]
    have h1 := hasDerivAt_sub_div_rpow (a := 9) (d := 9) (p := -(1 : ℝ) / 4) (x := t) h9t
      (by norm_num)
    have h2 := hasDerivAt_sub_div_rpow (a := 1) (d := 1) (p := -(1 : ℝ) / 12) (x := t) h1t
      one_pos
    simp only [div_one] at h2
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [r, A]
    have hcoef : -(-(1 : ℝ) / 4) / (9 - t) + -(-(1 : ℝ) / 12) / (1 - t) =
        1 / (4 * (9 - t)) + 1 / (12 * (1 - t)) := by field_simp [h9t.ne', h1t.ne']
    rw [← hcoef]; ring
  have hr_deriv : HasDerivAt r (1 / (4 * (9 - w) ^ 2) + 1 / (12 * (1 - w) ^ 2)) w :=
    (hasDerivAt_inv_const_mul_sub 4 9 w (by norm_num) h9w.ne').add
      (hasDerivAt_inv_const_mul_sub 12 1 w (by norm_num) h1w.ne')
  have hψ_deriv : ∀ t ∈ U, HasDerivAt ψ (ψ' t) t := fun t ht ↦ by
    have h1t : (1 - t) ≠ 0 := by linarith [ht.2]
    have h9t : (9 - t) ≠ 0 := by linarith [ht.2]
    have hnum : HasDerivAt (fun s : ℝ ↦ -64 * s ^ 3) (-192 * t ^ 2) t := by
      simpa using ((hasDerivAt_pow 3 t).const_mul (-64 : ℝ)).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ (1 - s) * (9 - s) ^ 3)
        (-4 * (3 - t) * (9 - t) ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa only [id_eq] using (hasDerivAt_id' t).const_sub 1
      have hb : HasDerivAt (fun s : ℝ ↦ (9 - s) ^ 3) (-3 * (9 - t) ^ 2) t :=
        (hasDerivAt_const_sub_pow 9 3 t).congr_deriv (by norm_num)
      exact (ha.mul hb).congr_deriv (by ring)
    refine (hnum.div hden (mul_ne_zero h1t (pow_ne_zero 3 h9t))).congr_deriv ?_
    dsimp only [ψ']; field_simp [h1t, h9t]; ring
  have hψ'_deriv : HasDerivAt ψ'
      (-128 * w * (243 - 216 * w + 36 * w ^ 3 + w ^ 4) / ((1 - w) ^ 3 * (9 - w) ^ 5)) w := by
    have hnum : HasDerivAt (fun s : ℝ ↦ -64 * s ^ 2 * (27 - 18 * s - s ^ 2))
        (-128 * w * (27 - 27 * w - 2 * w ^ 2)) w := by
      have ha : HasDerivAt (fun s : ℝ ↦ -64 * s ^ 2) (-128 * w) w := by
        simpa using ((hasDerivAt_pow 2 w).const_mul (-64 : ℝ)).congr_deriv (by ring)
      have hb : HasDerivAt (fun s : ℝ ↦ 27 - 18 * s - s ^ 2) (-18 - 2 * w) w := by
        have h18 : HasDerivAt (fun s : ℝ ↦ 18 * s) 18 w := by
          simpa using (hasDerivAt_id' w).const_mul (18 : ℝ)
        have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * w) w := by
          simpa using hasDerivAt_pow 2 w
        exact (((hasDerivAt_const w (27 : ℝ)).fun_sub h18).fun_sub hsq).congr_deriv (by ring)
      exact (ha.mul hb).congr_deriv (by ring)
    have hden : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 * (9 - s) ^ 4)
        (-2 * (1 - w) * (9 - w) ^ 3 * (11 - 3 * w)) w := by
      have ha : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - w)) w :=
        (hasDerivAt_const_sub_pow 1 2 w).congr_deriv (by norm_num)
      have hb : HasDerivAt (fun s : ℝ ↦ (9 - s) ^ 4) (-4 * (9 - w) ^ 3) w :=
        (hasDerivAt_const_sub_pow 9 4 w).congr_deriv (by norm_num)
      exact (ha.mul hb).congr_deriv (by ring)
    refine (hnum.div hden (mul_ne_zero (pow_ne_zero 2 h1w.ne') (pow_ne_zero 4 h9w.ne'))).congr_deriv
      ?_
    field_simp [h1w.ne', h9w.ne']; ring
  obtain ⟨hd1, hd2⟩ := hasDerivAt_mul_comp_gauss isOpen_Ioo hw hy_at hA_deriv hr_deriv hψ_deriv
    hψ'_deriv
  have hode_y := ordinaryHypergeometric_ode (1 / 12 : ℝ) (5 / 12) (c := 1)
    (fun n ↦ by positivity) (z := ψ w)
    (by rw [Real.norm_eq_abs]; exact hexFricke_psi_abs_lt_one hw)
  have hF_eq : F = fun t ↦ A t * y (ψ t) := by ext t; simp [F, A, y, ψ, mul_assoc]
  rw [hF_eq, hd1, hd2]
  dsimp only [A, r, ψ, ψ']
  have hC2 : w * (1 - w) *
      (-64 * w ^ 2 * (27 - 18 * w - w ^ 2) / ((1 - w) ^ 2 * (9 - w) ^ 4)) ^ 2 =
      (-64 * w ^ 2 / ((1 - w) * (9 - w) ^ 2)) *
        ((-64 * w ^ 3 / ((1 - w) * (9 - w) ^ 3)) *
          (1 - (-64 * w ^ 3 / ((1 - w) * (9 - w) ^ 3)))) := by
    field_simp [h1w.ne', h9w.ne']; ring
  have hC1 : w * (1 - w) * (2 * (1 / (4 * (9 - w)) + 1 / (12 * (1 - w))) *
        (-64 * w ^ 2 * (27 - 18 * w - w ^ 2) / ((1 - w) ^ 2 * (9 - w) ^ 4)) +
        -128 * w * (243 - 216 * w + 36 * w ^ 3 + w ^ 4) / ((1 - w) ^ 3 * (9 - w) ^ 5)) +
      (1 - (1 / 3 + 1 / 3 + 1) * w) *
        (-64 * w ^ 2 * (27 - 18 * w - w ^ 2) / ((1 - w) ^ 2 * (9 - w) ^ 4)) =
      (-64 * w ^ 2 / ((1 - w) * (9 - w) ^ 2)) *
        (1 - 3 / 2 * (-64 * w ^ 3 / ((1 - w) * (9 - w) ^ 3))) := by
    field_simp [h1w.ne', h9w.ne']; ring
  have hC0 : w * (1 - w) * (1 / (4 * (9 - w) ^ 2) + 1 / (12 * (1 - w) ^ 2) +
        (1 / (4 * (9 - w)) + 1 / (12 * (1 - w))) ^ 2) +
      (1 - (1 / 3 + 1 / 3 + 1) * w) * (1 / (4 * (9 - w)) + 1 / (12 * (1 - w))) -
        1 / 3 * (1 / 3) =
      (-64 * w ^ 2 / ((1 - w) * (9 - w) ^ 2)) * (-5 / 144) := by
    field_simp [h1w.ne', h9w.ne']; ring
  exact gauss_ode_pullback_eq_zero hC2 hC1 hC0 hode_y

/-- **Hexagonal-point Fricke–Klein transformation**: for `u ∈ (1 / 2, 1)`,
`₂F₁(1/12, 5/12; 1; -64 * (1 - u)^3 / (u * (8 + u)^3)) =`
`((8 + u) / 9)^(1/4) * u^(1/12) * ₂F₁(1/3, 1/3; 1; 1 - u)`. -/
theorem ordinaryHypergeometric_fricke_hex {u : ℝ} (hu1 : 1 / 2 < u) (hu2 : u < 1) :
    ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (-64 * (1 - u) ^ 3 / (u * (8 + u) ^ 3)) =
      ((8 + u) / 9) ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 12) *
        ordinaryHypergeometric (1 / 3 : ℝ) (1 / 3) 1 (1 - u) := by
  let U : Set ℝ := Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  let F : ℝ → ℝ := fun w ↦ ((9 - w) / 9) ^ (-(1 : ℝ) / 4) * (1 - w) ^ (-(1 : ℝ) / 12) *
    ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (-64 * w ^ 3 / ((1 - w) * (9 - w) ^ 3))
  have hF_an : AnalyticOnNhd ℝ F U := fun w hw ↦ by
    have h1w : 0 < 1 - w := by linarith [hw.2]
    have h9w : 0 < 9 - w := by linarith [hw.2]
    have hpow1 : AnalyticAt ℝ (fun t ↦ ((9 - t) / 9) ^ (-(1 : ℝ) / 4)) w :=
      analyticAt_rpow_const_of_pos (by fun_prop) (by positivity)
    have hpow2 : AnalyticAt ℝ (fun t ↦ (1 - t) ^ (-(1 : ℝ) / 12)) w :=
      analyticAt_rpow_const_of_pos (by fun_prop) h1w
    have hpsi : AnalyticAt ℝ (fun t ↦ -64 * t ^ 3 / ((1 - t) * (9 - t) ^ 3)) w := by
      fun_prop (disch := exact mul_ne_zero h1w.ne' (pow_ne_zero 3 h9w.ne'))
    have hy : AnalyticAt ℝ (fun t ↦
        ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1
          (-64 * t ^ 3 / ((1 - t) * (9 - t) ^ 3))) w :=
      AnalyticAt.comp (g := ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1)
        (f := fun t ↦ -64 * t ^ 3 / ((1 - t) * (9 - t) ^ 3))
        (analyticAt_ordinaryHypergeometric_of_abs_lt_one (1 / 12) (5 / 12) 1
          (hexFricke_psi_abs_lt_one hw)) hpsi
    exact (hpow1.fun_mul hpow2).fun_mul hy
  have hFu := fricke_eq_of_gaussODE (a := 1 / 3) (b := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hF_an (by simp [F]) (fun _ hw ↦ hexFricke_ode hw) (1 - u)
    ⟨by linarith, by linarith⟩
  have hu0 : 0 < u := by linarith
  have h8u : 0 < (8 + u) / 9 := by linarith
  have hmul1 : ((8 + u) / 9) ^ ((1 : ℝ) / 4) * ((8 + u) / 9) ^ (-(1 : ℝ) / 4) = 1 := by
    rw [← Real.rpow_add h8u, show (1 : ℝ) / 4 + -(1 : ℝ) / 4 = 0 by ring, Real.rpow_zero]
  have hmul2 : u ^ ((1 : ℝ) / 12) * u ^ (-(1 : ℝ) / 12) = 1 := by
    rw [← Real.rpow_add hu0, show (1 : ℝ) / 12 + -(1 : ℝ) / 12 = 0 by ring, Real.rpow_zero]
  dsimp only [F] at hFu
  rw [show (9 - (1 - u)) / 9 = (8 + u) / 9 by ring, show 1 - (1 - u) = u by ring,
    show 9 - (1 - u) = 8 + u by ring] at hFu
  have hprod : (((8 + u) / 9) ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 12)) *
      (((8 + u) / 9) ^ (-(1 : ℝ) / 4) * u ^ (-(1 : ℝ) / 12)) = 1 := by
    linear_combination (u ^ ((1 : ℝ) / 12) * u ^ (-(1 : ℝ) / 12)) * hmul1 + hmul2
  calc ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1 (-64 * (1 - u) ^ 3 / (u * (8 + u) ^ 3))
      = (((8 + u) / 9) ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 12)) *
          (((8 + u) / 9) ^ (-(1 : ℝ) / 4) * u ^ (-(1 : ℝ) / 12) *
            ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1
              (-64 * (1 - u) ^ 3 / (u * (8 + u) ^ 3))) := by
        linear_combination -(ordinaryHypergeometric (1 / 12 : ℝ) (5 / 12) 1
          (-64 * (1 - u) ^ 3 / (u * (8 + u) ^ 3))) * hprod
    _ = ((8 + u) / 9) ^ ((1 : ℝ) / 4) * u ^ ((1 : ℝ) / 12) *
          ordinaryHypergeometric (1 / 3 : ℝ) (1 / 3) 1 (1 - u) := by
        rw [hFu]

end FrickeKlein

/-! ### 3. General Positivity and Frobenius Wronskian Helpers -/

section WronskianHelpers

private lemma one_le_ordinaryHypergeometric_of_pos {a b c x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    1 ≤ ordinaryHypergeometric a b c x := by
  have hsum := hasSum_ordinaryHypergeometric a b c
    (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)
  have hterm0 : ordinaryHypergeometricCoefficient a b c 0 * x ^ 0 = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  rw [← hsum.tsum_eq, ← hterm0]
  refine hsum.summable.le_tsum 0 fun n _ ↦ ?_
  have hpa : 0 < (ascPochhammer ℝ n).eval a := ascPochhammer_pos n a ha
  have hpb : 0 < (ascPochhammer ℝ n).eval b := ascPochhammer_pos n b hb
  have hpc : 0 < (ascPochhammer ℝ n).eval c := ascPochhammer_pos n c hc
  simp only [ordinaryHypergeometricCoefficient]
  positivity

private lemma ordinaryHypergeometric_pos_of_Ioo {a b c x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ordinaryHypergeometric a b c x :=
  lt_of_lt_of_le zero_lt_one (one_le_ordinaryHypergeometric_of_pos ha hb hc hx.1.le hx.2)

private lemma connection_diag_one_sub {a z : ℝ} (ha : ∀ k : ℤ, (1 : ℝ) - 2 * a ≠ k)
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    ordinaryHypergeometric a a 1 (1 - z) =
      (Real.Gamma (1 - 2 * a) / Real.Gamma (1 - a) ^ 2) *
        ordinaryHypergeometric a a (2 * a) z +
      z ^ (1 - 2 * a) * (Real.Gamma (2 * a - 1) / Real.Gamma a ^ 2) *
        ordinaryHypergeometric (1 - a) (1 - a) (2 - 2 * a) z := by
  have hc : ∀ n : ℕ, (1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have h1z : 1 - z ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hz.2, by linarith [hz.1]⟩
  have hconn := Real.ordinaryHypergeometric_connection_one_sub hc
    (fun k hk ↦ ha k (by linarith)) h1z
  rw [hconn, Real.Gamma_one, one_mul, one_mul, show (1 : ℝ) - (1 - z) = z by ring,
    show a + a - 1 + 1 = 2 * a by ring, show (1 : ℝ) - a - a = 1 - 2 * a by ring,
    show a + a - 1 = 2 * a - 1 by ring, show (1 : ℝ) - 2 * a + 1 = 2 - 2 * a by ring,
    ← sq, ← sq]

private lemma abel_wronskian_const {a b c : ℝ} {u v : ℝ → ℝ}
    (hu1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ u x)
    (hu2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv u) x)
    (hv1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ v x)
    (hv2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv v) x)
    (hode_u : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      x * (1 - x) * deriv (deriv u) x + (c - (a + b + 1) * x) * deriv u x - a * b * u x = 0)
    (hode_v : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      x * (1 - x) * deriv (deriv v) x + (c - (a + b + 1) * x) * deriv v x - a * b * v x = 0) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      x ^ c * (1 - x) ^ (a + b - c + 1) * (u x * deriv v x - deriv u x * v x) = C := by
  let W : ℝ → ℝ := fun x ↦ x ^ c * (1 - x) ^ (a + b - c + 1) * (u x * deriv v x - deriv u x * v x)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt W 0 x := fun x hx ↦ by
    have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
    have h1x : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (a + b - c + 1))
        (-(a + b - c + 1) * (1 - x) ^ (a + b - c)) x :=
      (((hasDerivAt_id x).const_sub (1 : ℝ)).rpow_const (Or.inl h1x_pos.ne')
        (p := a + b - c + 1)).congr_deriv (by dsimp only [id_eq]; ring_nf)
    have hwr : HasDerivAt (fun t ↦ u t * deriv v t - deriv u t * v t)
        (u x * deriv (deriv v) x - deriv (deriv u) x * v x) x :=
      (((hu1 x hx).hasDerivAt.mul (hv2 x hx).hasDerivAt).sub
        ((hu2 x hx).hasDerivAt.mul (hv1 x hx).hasDerivAt)).congr_deriv (by ring)
    refine (((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).mul h1x).mul hwr).congr_deriv ?_
    simp only [Pi.mul_apply]
    have h1x_eq : (1 - x) * (1 - x) ^ (a + b - c) = (1 - x) ^ (a + b - c + 1) := by
      simpa [show a + b - c + 1 - 1 = a + b - c by ring] using
        mul_rpow_sub_one h1x_pos (a + b - c + 1)
    rw [← mul_rpow_sub_one hx.1 c, ← h1x_eq]
    linear_combination x ^ (c - 1) * (1 - x) ^ (a + b - c) *
      (u x * hode_v x hx - v x * hode_u x hx)
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hderiv x hx).deriv)

private lemma wronskian_frobenius_pair {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hc2 : ∀ n : ℕ, (2 - c) + n ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let y₁ : ℝ → ℝ := ordinaryHypergeometric a b c
    let y₂ : ℝ → ℝ := fun t ↦
      t ^ (1 - c) * ordinaryHypergeometric (a + 1 - c) (b + 1 - c) (2 - c) t
    y₁ x * deriv y₂ x - deriv y₁ x * y₂ x =
      (1 - c) * x ^ (-c) * (1 - x) ^ (c - a - b - 1) := by
  intro y₁ y₂
  let p : ℝ := 1 - c
  let g : ℝ → ℝ := ordinaryHypergeometric (a + 1 - c) (b + 1 - c) (2 - c)
  have hy₁_an : ∀ t ∈ Set.Ioo (0 : ℝ) 1, AnalyticAt ℝ y₁ t := fun t ht ↦
    analyticAt_ordinaryHypergeometric_of_abs_lt_one a b c
      (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)
  have hg_an : ∀ t ∈ Set.Ioo (0 : ℝ) 1, AnalyticAt ℝ g t := fun t ht ↦
    analyticAt_ordinaryHypergeometric_of_abs_lt_one (a + 1 - c) (b + 1 - c) (2 - c)
      (abs_lt.mpr ⟨by linarith [ht.1], ht.2⟩)
  have hy₂_d1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt y₂ (p * t ^ (p - 1) * g t + t ^ p * deriv g t) t := fun t ht ↦
    ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne') (p := p)).mul
      (hg_an t ht).differentiableAt.hasDerivAt).congr_deriv (by ring)
  have hy₂_d2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv y₂) (p * (p - 1) * t ^ (p - 2) * g t +
        2 * p * t ^ (p - 1) * deriv g t + t ^ p * deriv (deriv g) t) t := fun t ht ↦ by
    have hd_ev : deriv y₂ =ᶠ[𝓝 t] fun s ↦ p * s ^ (p - 1) * g s + s ^ p * deriv g s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hy₂_d1 s hs).deriv
    have h1 := ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne') (p := p - 1)).const_mul p).mul
      (hg_an t ht).differentiableAt.hasDerivAt
    have h2 := (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne') (p := p)).mul
      (hg_an t ht).deriv.differentiableAt.hasDerivAt
    refine ((h1.add h2).congr_of_eventuallyEq hd_ev).congr_deriv ?_
    rw [show p - 1 - 1 = p - 2 by ring]
    ring
  have hode₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t * (1 - t) * deriv (deriv y₁) t + (c - (a + b + 1) * t) * deriv y₁ t - a * b * y₁ t = 0 :=
    fun t ht ↦ ordinaryHypergeometric_ode a b hc
      (by rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2)
  have hode₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t * (1 - t) * deriv (deriv y₂) t + (c - (a + b + 1) * t) * deriv y₂ t - a * b * y₂ t = 0 :=
    fun t ht ↦ by
      have hrp2 : t * t ^ (p - 2) = t ^ (p - 1) := by
        simpa [show p - 1 - 1 = p - 2 by ring] using mul_rpow_sub_one ht.1 (p - 1)
      have hrp1 : t * t ^ (p - 1) = t ^ p := mul_rpow_sub_one ht.1 p
      have hA : t * (1 - t) * (p * (p - 1) * t ^ (p - 2)) +
          (c - (a + b + 1) * t) * (p * t ^ (p - 1)) - a * b * t ^ p =
          -(a + 1 - c) * (b + 1 - c) * t ^ p := by
        have h1 : t * (1 - t) * (p * (p - 1) * t ^ (p - 2)) =
            p * (p - 1) * (1 - t) * t ^ (p - 1) := by
          linear_combination p * (p - 1) * (1 - t) * hrp2
        have h2 : p * (p - 1) * (1 - t) + (c - (a + b + 1) * t) * p =
            -p * (p + a + b) * t := by
          dsimp only [p]; ring
        have h3 : -p * (p + a + b) - a * b = -(a + 1 - c) * (b + 1 - c) := by
          dsimp only [p]; ring
        calc t * (1 - t) * (p * (p - 1) * t ^ (p - 2)) +
              (c - (a + b + 1) * t) * (p * t ^ (p - 1)) - a * b * t ^ p
            = (p * (p - 1) * (1 - t) + (c - (a + b + 1) * t) * p) * t ^ (p - 1) -
                a * b * t ^ p := by
              rw [h1]; ring
          _ = -p * (p + a + b) * (t * t ^ (p - 1)) - a * b * t ^ p := by
              rw [h2]; ring
          _ = (-p * (p + a + b) - a * b) * t ^ p := by
              rw [hrp1]; ring
          _ = -(a + 1 - c) * (b + 1 - c) * t ^ p := by
              rw [h3]
      have hB : t * (1 - t) * (2 * p * t ^ (p - 1)) + (c - (a + b + 1) * t) * t ^ p =
          (2 - c - ((a + 1 - c) + (b + 1 - c) + 1) * t) * t ^ p := by
        have h1 : t * (1 - t) * (2 * p * t ^ (p - 1)) = 2 * p * (1 - t) * t ^ p := by
          linear_combination 2 * p * (1 - t) * hrp1
        have h2 : 2 * p * (1 - t) + (c - (a + b + 1) * t) =
            2 - c - ((a + 1 - c) + (b + 1 - c) + 1) * t := by
          dsimp only [p]; ring
        linear_combination h1 + t ^ p * h2
      have hode_g := ordinaryHypergeometric_ode (a + 1 - c) (b + 1 - c) hc2
        (z := t) (by rw [Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2)
      rw [(hy₂_d2 t ht).deriv, (hy₂_d1 t ht).deriv]
      change _ = 0
      dsimp only [y₂]
      linear_combination g t * hA + deriv g t * hB + t ^ p * hode_g
  obtain ⟨C, hC⟩ := abel_wronskian_const
    (fun t ht ↦ (hy₁_an t ht).differentiableAt) (fun t ht ↦ (hy₁_an t ht).deriv.differentiableAt)
    (fun t ht ↦ (hy₂_d1 t ht).differentiableAt) (fun t ht ↦ (hy₂_d2 t ht).differentiableAt)
    hode₁ hode₂
  have hC_val : C = p := by
    have hy₁_0 : AnalyticAt ℝ y₁ 0 :=
      analyticAt_ordinaryHypergeometric_of_abs_lt_one a b c (by norm_num)
    have hg_0 : AnalyticAt ℝ g 0 :=
      analyticAt_ordinaryHypergeometric_of_abs_lt_one (a + 1 - c) (b + 1 - c) (2 - c) (by norm_num)
    have hpow1 : Tendsto (fun t : ℝ ↦ (1 - t) ^ (a + b - c + 1)) (𝓝[>] 0) (𝓝 1) := by
      have hc1 : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ (a + b - c + 1)) 0 :=
        (Real.continuousAt_rpow_const (1 : ℝ) (a + b - c + 1) (Or.inl one_ne_zero)).comp_of_eq
          ((continuous_const.sub continuous_id).continuousAt (x := 0)) (by norm_num)
      simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds
    have hy1_lim : Tendsto y₁ (𝓝[>] 0) (𝓝 1) := by
      simpa [y₁] using hy₁_0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 1) := by
      simpa [g] using hg_0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hdy1_lim : Tendsto (deriv y₁) (𝓝[>] 0) (𝓝 (deriv y₁ 0)) :=
      hy₁_0.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hdg_lim : Tendsto (deriv g) (𝓝[>] 0) (𝓝 (deriv g 0)) :=
      hg_0.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hid_lim : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
    have hprod_lim : Tendsto (fun t : ℝ ↦ (1 - t) ^ (a + b - c + 1) *
        (p * y₁ t * g t + t * (y₁ t * deriv g t - deriv y₁ t * g t))) (𝓝[>] 0) (𝓝 p) := by
      simpa using hpow1.mul
        (((hy1_lim.const_mul p).mul hg_lim).add
          (hid_lim.mul ((hy1_lim.mul hdg_lim).sub (hdy1_lim.mul hg_lim))))
    have hW_lim : Tendsto (fun t : ℝ ↦
        t ^ c * (1 - t) ^ (a + b - c + 1) * (y₁ t * deriv y₂ t - deriv y₁ t * y₂ t))
        (𝓝[>] 0) (𝓝 p) := by
      refine hprod_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have htc0 : t ^ c * t ^ (p - 1) = 1 := by
        rw [← Real.rpow_add ht.1, show c + (p - 1) = 0 by dsimp only [p]; ring, Real.rpow_zero]
      have htc1 : t ^ c * t ^ p = t := by
        rw [← Real.rpow_add ht.1, show c + p = 1 by dsimp only [p]; ring, Real.rpow_one]
      rw [(hy₂_d1 t ht).deriv]
      dsimp only [y₂]
      linear_combination (1 - t) ^ (a + b - c + 1) * (p * y₁ t * g t) * (-htc0) +
        (1 - t) ^ (a + b - c + 1) * (y₁ t * deriv g t - deriv y₁ t * g t) * (-htc1)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using (hC t ht).symm)) hW_lim
  have hCx := hC x hx
  rw [hC_val] at hCx
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
  have hxc_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx.1 c
  have h1xc_pos : 0 < (1 - x) ^ (a + b - c + 1) := Real.rpow_pos_of_pos h1x_pos _
  have hinv1 : (x ^ c)⁻¹ = x ^ (-c) := (Real.rpow_neg hx.1.le c).symm
  have hinv2 : ((1 - x) ^ (a + b - c + 1))⁻¹ = (1 - x) ^ (c - a - b - 1) := by
    rw [← Real.rpow_neg h1x_pos.le]
    congr 1; ring
  calc y₁ x * deriv y₂ x - deriv y₁ x * y₂ x
      = p * (x ^ c)⁻¹ * ((1 - x) ^ (a + b - c + 1))⁻¹ := by
        field_simp [hxc_pos.ne', h1xc_pos.ne']
        linarith [hCx]
    _ = (1 - c) * x ^ (-c) * (1 - x) ^ (c - a - b - 1) := by
        rw [hinv1, hinv2]

private lemma hasDerivAt_period_ratio {F₁ F₂ YP YM : ℝ → ℝ} {C₁ C₂ C₁₂ W z : ℝ}
    (hF1 : AnalyticAt ℝ F₁ z) (hF2 : AnalyticAt ℝ F₂ z)
    (hYm : ∀ t, YM t = C₁ * F₁ t - C₂ * F₂ t)
    (hYp : YP =ᶠ[𝓝 z] fun t ↦ C₁ * F₁ t + C₂ * F₂ t)
    (hYp_ne : YP z ≠ 0) (hC12 : -(C₁ * C₂) = C₁₂)
    (hW : F₁ z * deriv F₂ z - deriv F₁ z * F₂ z = W) :
    HasDerivAt (fun t ↦ YM t / YP t) (2 * C₁₂ * W / YP z ^ 2) z := by
  have h1 := hF1.differentiableAt.hasDerivAt
  have h2 := hF2.differentiableAt.hasDerivAt
  have hYm_d : HasDerivAt YM (C₁ * deriv F₁ z - C₂ * deriv F₂ z) z :=
    ((h1.const_mul C₁).sub (h2.const_mul C₂)).congr_of_eventuallyEq (Eventually.of_forall hYm)
  have hYp_d : HasDerivAt YP (C₁ * deriv F₁ z + C₂ * deriv F₂ z) z :=
    ((h1.const_mul C₁).fun_add (h2.const_mul C₂)).congr_of_eventuallyEq hYp
  refine (hYm_d.div hYp_d hYp_ne).congr_deriv ?_
  have hYp_z : YP z = C₁ * F₁ z + C₂ * F₂ z := hYp.self_of_nhds
  rw [hYm z, hYp_z] at *
  rw [← hW, ← hC12]
  ring

private lemma tendsto_period_ratio_zero {F₁ F₂ YP YM : ℝ → ℝ} {C₁ C₂ : ℝ} (hC1 : C₁ ≠ 0)
    (hF1 : Tendsto F₁ (𝓝[>] (0 : ℝ)) (𝓝 1)) (hF2 : Tendsto F₂ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hYm : ∀ t, YM t = C₁ * F₁ t - C₂ * F₂ t)
    (hYp : YP =ᶠ[𝓝[>] (0 : ℝ)] fun t ↦ C₁ * F₁ t + C₂ * F₂ t) :
    Tendsto (fun t ↦ YM t / YP t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hYm_lim : Tendsto YM (𝓝[>] (0 : ℝ)) (𝓝 C₁) := by
    have h := (hF1.const_mul C₁).sub (hF2.const_mul C₂)
    rw [mul_one, mul_zero, sub_zero] at h
    exact h.congr fun t ↦ (hYm t).symm
  have hYp_lim : Tendsto YP (𝓝[>] (0 : ℝ)) (𝓝 C₁) := by
    have h := (hF1.const_mul C₁).add (hF2.const_mul C₂)
    rw [mul_one, mul_zero, add_zero] at h
    exact h.congr' (hYp.mono fun _ h' ↦ h'.symm)
  have hquot := hYm_lim.div hYp_lim hC1
  rwa [div_self hC1] at hquot

end WronskianHelpers

/-! ### 4. Square-Point Connection Formula and Abel Wronskian -/

section SquarePoint

/-- First Frobenius solution at `0` for the square-point hypergeometric ODE (`c = 1/2`). -/
def sqF1 (z : ℝ) : ℝ := ordinaryHypergeometric (1 / 4 : ℝ) (1 / 4) (1 / 2) z

/-- Definitional unfolding of `sqF1`. -/
theorem sqF1_def (z : ℝ) : sqF1 z = ordinaryHypergeometric (1 / 4 : ℝ) (1 / 4) (1 / 2) z := rfl

/-- Second Frobenius solution at `0` for the square-point hypergeometric ODE (`c = 1/2`). -/
def sqF2 (z : ℝ) : ℝ := Real.sqrt z * ordinaryHypergeometric (3 / 4 : ℝ) (3 / 4) (3 / 2) z

/-- Definitional unfolding of `sqF2`. -/
theorem sqF2_def (z : ℝ) :
    sqF2 z = Real.sqrt z * ordinaryHypergeometric (3 / 4 : ℝ) (3 / 4) (3 / 2) z := rfl

/-- Regular solution at `z = 1` for the square-point hypergeometric ODE (`c = 1`). -/
def sqYPlus (z : ℝ) : ℝ := ordinaryHypergeometric (1 / 4 : ℝ) (1 / 4) 1 (1 - z)

/-- Definitional unfolding of `sqYPlus`. -/
theorem sqYPlus_def (z : ℝ) :
    sqYPlus z = ordinaryHypergeometric (1 / 4 : ℝ) (1 / 4) 1 (1 - z) := rfl

/-- First connection coefficient `Γ(1/2) / Γ(3/4)^2` for the square-point family. -/
def sqC1 : ℝ := Real.Gamma (1 / 2) / Real.Gamma (3 / 4) ^ 2

/-- Definitional unfolding of `sqC1`. -/
theorem sqC1_def : sqC1 = Real.Gamma (1 / 2) / Real.Gamma (3 / 4) ^ 2 := rfl

/-- Second connection coefficient `Γ(-1/2) / Γ(1/4)^2` for the square-point family. -/
def sqC2 : ℝ := Real.Gamma (-1 / 2) / Real.Gamma (1 / 4) ^ 2

/-- Definitional unfolding of `sqC2`. -/
theorem sqC2_def : sqC2 = Real.Gamma (-1 / 2) / Real.Gamma (1 / 4) ^ 2 := rfl

/-- Conjugate solution `sqC1 * sqF1 z - sqC2 * sqF2 z` for the square-point family. -/
def sqYMinus (z : ℝ) : ℝ := sqC1 * sqF1 z - sqC2 * sqF2 z

/-- Definitional unfolding of `sqYMinus`. -/
theorem sqYMinus_def (z : ℝ) : sqYMinus z = sqC1 * sqF1 z - sqC2 * sqF2 z := rfl

private lemma gamma_neg_half_eq : Real.Gamma (-1 / 2) = -2 * Real.Gamma (1 / 2) := by
  have h := Real.Gamma_add_one (s := (-1 / 2 : ℝ)) (by norm_num)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  linarith

/-- Positivity of the first square-point connection constant `sqC1`. -/
theorem sqC1_pos : 0 < sqC1 := by
  rw [sqC1_def]
  exact div_pos (Real.Gamma_pos_of_pos (by norm_num))
    (sq_pos_of_pos (Real.Gamma_pos_of_pos (by norm_num)))

/-- Negativity of the second square-point connection constant `sqC2`. -/
theorem sqC2_neg : sqC2 < 0 := by
  rw [sqC2_def, gamma_neg_half_eq]
  have h12 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have h14 : 0 < Real.Gamma (1 / 4) ^ 2 := sq_pos_of_pos (Real.Gamma_pos_of_pos (by norm_num))
  exact div_neg_of_neg_of_pos (by linarith) h14

/-- Product identity `-(sqC1 * sqC2) = 1 / π` via Euler's reflection formula. -/
theorem sqC1_mul_sqC2 : -(sqC1 * sqC2) = 1 / Real.pi := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at href
  have hG12 : Real.Gamma (1 / 2) = √Real.pi := Real.Gamma_one_half_eq
  have hsq_pi : (√Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsq2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt2_ne : √(2 : ℝ) ≠ 0 := by positivity
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hprod_sq : (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) ^ 2 = 2 * Real.pi ^ 2 := by
    rw [href]
    field_simp [hsqrt2_ne]
    rw [hsq2]
  rw [sqC1_def, sqC2_def, gamma_neg_half_eq]
  calc -(Real.Gamma (1 / 2) / Real.Gamma (3 / 4) ^ 2 *
          (-2 * Real.Gamma (1 / 2) / Real.Gamma (1 / 4) ^ 2))
      = 2 * (Real.Gamma (1 / 2)) ^ 2 / (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) ^ 2 := by ring
    _ = 2 * Real.pi / (2 * Real.pi ^ 2) := by rw [hG12, hsq_pi, hprod_sq]
    _ = 1 / Real.pi := by field_simp [hpi_ne]

/-- Ratio formula `sqC2 / sqC1 = -2 * (Γ(3/4) / Γ(1/4))^2`. -/
theorem sqC2_div_sqC1 :
    sqC2 / sqC1 = -2 * (Real.Gamma (3 / 4) / Real.Gamma (1 / 4)) ^ 2 := by
  have hG12 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG14 : Real.Gamma (1 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG34 : Real.Gamma (3 / 4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [sqC1_def, sqC2_def, gamma_neg_half_eq]
  field_simp [hG12, hG14, hG34]

/-- Connection formula for `sqYPlus` on `z ∈ (0, 1)`. -/
theorem sqYPlus_eq_connection {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    sqYPlus z = sqC1 * sqF1 z + sqC2 * sqF2 z := by
  have ha : ∀ k : ℤ, (1 : ℝ) - 2 * (1 / 4 : ℝ) ≠ k := fun k hk ↦ by
    have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * k = 1)
    omega
  have hconn := connection_diag_one_sub ha hz
  rw [sqYPlus_def, sqF1_def, sqF2_def, sqC1_def, sqC2_def, hconn]
  rw [show (1 : ℝ) - 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num,
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow]
  ring

/-- Positivity of `sqYPlus` on `(0, 1)`. -/
theorem sqYPlus_pos {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : 0 < sqYPlus z :=
  ordinaryHypergeometric_pos_of_Ioo (by norm_num) (by norm_num) one_pos
    ⟨sub_pos.mpr hz.2, by linarith [hz.1]⟩

/-- Positivity of `sqF1` on `(0, 1)`. -/
theorem sqF1_pos {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : 0 < sqF1 z :=
  ordinaryHypergeometric_pos_of_Ioo (by norm_num) (by norm_num) (by norm_num) hz

/-- Positivity of `sqF2` on `(0, 1)`. -/
theorem sqF2_pos {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : 0 < sqF2 z :=
  mul_pos (Real.sqrt_pos.mpr hz.1)
    (ordinaryHypergeometric_pos_of_Ioo (by norm_num) (by norm_num) (by norm_num) hz)

/-- Strict ordering `sqYPlus z < sqYMinus z` on `(0, 1)`. -/
theorem sqYMinus_gt_sqYPlus {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : sqYPlus z < sqYMinus z := by
  rw [sqYPlus_eq_connection hz, sqYMinus_def]
  have h := mul_pos (by linarith [sqC2_neg] : 0 < -2 * sqC2) (sqF2_pos hz)
  linarith

/-- Abel Wronskian for the square-point Frobenius pair `(sqF1, sqF2)` on `(0, 1)`. -/
theorem wronskian_sqF1_sqF2 {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    sqF1 z * deriv sqF2 z - deriv sqF1 z * sqF2 z =
      (1 / 2 : ℝ) * z ^ (-(1 : ℝ) / 2) * (1 - z) ^ (-1 : ℝ) := by
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : (1 / 4 : ℝ) + 1 - 1 / 2 = 3 / 4 := by norm_num
  have h3 : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
  have h4 : -(1 / 2 : ℝ) = -(1 : ℝ) / 2 := by norm_num
  have h5 : (1 / 2 : ℝ) - 1 / 4 - 1 / 4 - 1 = -1 := by norm_num
  let y₂ : ℝ → ℝ := fun t ↦
    t ^ (1 / 2 : ℝ) * ordinaryHypergeometric (3 / 4 : ℝ) (3 / 4) (3 / 2) t
  have hev : sqF2 =ᶠ[𝓝 z] y₂ := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    dsimp only [sqF2, y₂]
    rw [Real.sqrt_eq_rpow]
  have hwr := wronskian_frobenius_pair (a := 1 / 4) (b := 1 / 4) (c := 1 / 2)
    (fun n ↦ by positivity) (fun n ↦ by norm_num; positivity) hz
  dsimp only at hwr
  rw [h1, h2, h3, h4, h5] at hwr
  rw [sqF1_def, hev.deriv_eq, hev.self_of_nhds]
  exact hwr

/-- Derivative of the square-point period ratio `sqYMinus / sqYPlus` on `(0, 1)`. -/
theorem hasDerivAt_sqYMinus_div_sqYPlus {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ sqYMinus x / sqYPlus x)
      (1 / (Real.pi * Real.sqrt z * (1 - z) * sqYPlus z ^ 2)) z := by
  have hF1_an : AnalyticAt ℝ sqF1 z :=
    analyticAt_ordinaryHypergeometric_of_abs_lt_one (1 / 4) (1 / 4) (1 / 2)
      (abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩)
  have hF2_an : AnalyticAt ℝ sqF2 z := by
    have hsqrt : AnalyticAt ℝ Real.sqrt z := by
      refine (analyticAt_rpow_const_of_pos analyticAt_id hz.1 (p := 1 / 2)).congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
      exact (Real.sqrt_eq_rpow t).symm
    exact hsqrt.mul (analyticAt_ordinaryHypergeometric_of_abs_lt_one (3 / 4) (3 / 4) (3 / 2)
      (abs_lt.mpr ⟨by linarith [hz.1], hz.2⟩))
  have hYp_ev : sqYPlus =ᶠ[𝓝 z] fun t ↦ sqC1 * sqF1 t + sqC2 * sqF2 t := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
    exact sqYPlus_eq_connection ht
  have hd := hasDerivAt_period_ratio hF1_an hF2_an sqYMinus_def hYp_ev (sqYPlus_pos hz).ne'
    sqC1_mul_sqC2 (wronskian_sqF1_sqF2 hz)
  refine hd.congr_deriv ?_
  have hsqrt_ne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz.1).ne'
  have h1z_ne : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
  have hYp_ne : sqYPlus z ≠ 0 := (sqYPlus_pos hz).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hzr : z ^ (-(1 : ℝ) / 2) = (Real.sqrt z)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hz.1.le, Real.sqrt_eq_rpow]
  have h1zr : (1 - z) ^ (-1 : ℝ) = (1 - z)⁻¹ := Real.rpow_neg_one (1 - z)
  rw [hzr, h1zr]
  field_simp [hpi_ne, hsqrt_ne, h1z_ne, hYp_ne]

/-- Right-hand boundary limit `sqYMinus z / sqYPlus z → 1` as `z → 0⁺`. -/
theorem tendsto_sqYMinus_div_sqYPlus_zero :
    Tendsto (fun z ↦ sqYMinus z / sqYPlus z) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hF2_lim : Tendsto sqF2 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hF2_raw : Tendsto (fun t ↦ Real.sqrt t *
        ordinaryHypergeometric (3 / 4 : ℝ) (3 / 4) (3 / 2) t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hsqrt.mul (tendsto_ordinaryHypergeometric_zero_right (3 / 4) (3 / 4) (3 / 2))
    exact hF2_raw.congr fun t ↦ (sqF2_def t).symm
  refine tendsto_period_ratio_zero sqC1_pos.ne'
    (tendsto_ordinaryHypergeometric_zero_right (1 / 4) (1 / 4) (1 / 2))
    hF2_lim sqYMinus_def ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  exact sqYPlus_eq_connection ht

end SquarePoint

/-! ### 5. Hexagonal-Point Connection Formula and Abel Wronskian -/

section HexagonalPoint

/-- First Frobenius solution at `0` for the hexagonal-point hypergeometric ODE (`c = 2/3`). -/
def hexF1 (u : ℝ) : ℝ := ordinaryHypergeometric (1 / 3 : ℝ) (1 / 3) (2 / 3) u

/-- Definitional unfolding of `hexF1`. -/
theorem hexF1_def (u : ℝ) : hexF1 u = ordinaryHypergeometric (1 / 3 : ℝ) (1 / 3) (2 / 3) u := rfl

/-- Second Frobenius solution at `0` for the hexagonal-point hypergeometric ODE (`c = 2/3`). -/
def hexF2 (u : ℝ) : ℝ :=
  u ^ ((1 : ℝ) / 3) * ordinaryHypergeometric (2 / 3 : ℝ) (2 / 3) (4 / 3) u

/-- Definitional unfolding of `hexF2`. -/
theorem hexF2_def (u : ℝ) :
    hexF2 u = u ^ ((1 : ℝ) / 3) * ordinaryHypergeometric (2 / 3 : ℝ) (2 / 3) (4 / 3) u := rfl

/-- Regular solution at `u = 1` for the hexagonal-point hypergeometric ODE (`c = 1`). -/
def hexYPlus (u : ℝ) : ℝ := ordinaryHypergeometric (1 / 3 : ℝ) (1 / 3) 1 (1 - u)

/-- Definitional unfolding of `hexYPlus`. -/
theorem hexYPlus_def (u : ℝ) :
    hexYPlus u = ordinaryHypergeometric (1 / 3 : ℝ) (1 / 3) 1 (1 - u) := rfl

/-- First connection coefficient `Γ(1/3) / Γ(2/3)^2` for the hexagonal-point family. -/
def hexC1 : ℝ := Real.Gamma (1 / 3) / Real.Gamma (2 / 3) ^ 2

/-- Definitional unfolding of `hexC1`. -/
theorem hexC1_def : hexC1 = Real.Gamma (1 / 3) / Real.Gamma (2 / 3) ^ 2 := rfl

/-- Second connection coefficient `Γ(-1/3) / Γ(1/3)^2` for the hexagonal-point family. -/
def hexC2 : ℝ := Real.Gamma (-1 / 3) / Real.Gamma (1 / 3) ^ 2

/-- Definitional unfolding of `hexC2`. -/
theorem hexC2_def : hexC2 = Real.Gamma (-1 / 3) / Real.Gamma (1 / 3) ^ 2 := rfl

/-- Conjugate solution `hexC1 * hexF1 u - hexC2 * hexF2 u` for the hexagonal-point family. -/
def hexYMinus (u : ℝ) : ℝ := hexC1 * hexF1 u - hexC2 * hexF2 u

/-- Definitional unfolding of `hexYMinus`. -/
theorem hexYMinus_def (u : ℝ) : hexYMinus u = hexC1 * hexF1 u - hexC2 * hexF2 u := rfl

private lemma gamma_neg_third_eq : Real.Gamma (-1 / 3) = -3 * Real.Gamma (2 / 3) := by
  have h := Real.Gamma_add_one (s := (-1 / 3 : ℝ)) (by norm_num)
  rw [show (-1 / 3 : ℝ) + 1 = 2 / 3 by norm_num] at h
  linarith

/-- Positivity of the first hexagonal-point connection constant `hexC1`. -/
theorem hexC1_pos : 0 < hexC1 := by
  rw [hexC1_def]
  exact div_pos (Real.Gamma_pos_of_pos (by norm_num))
    (sq_pos_of_pos (Real.Gamma_pos_of_pos (by norm_num)))

/-- Negativity of the second hexagonal-point connection constant `hexC2`. -/
theorem hexC2_neg : hexC2 < 0 := by
  rw [hexC2_def, gamma_neg_third_eq]
  have h23 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have h13 : 0 < Real.Gamma (1 / 3) ^ 2 := sq_pos_of_pos (Real.Gamma_pos_of_pos (by norm_num))
  exact div_neg_of_neg_of_pos (by linarith) h13

/-- Product identity `-(hexC1 * hexC2) = 3 * √3 / (2 * π)` via Euler's reflection formula. -/
theorem hexC1_mul_hexC2 : -(hexC1 * hexC2) = 3 * Real.sqrt 3 / (2 * Real.pi) := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [hexC1_def, hexC2_def, gamma_neg_third_eq]
  calc -(Real.Gamma (1 / 3) / Real.Gamma (2 / 3) ^ 2 *
          (-3 * Real.Gamma (2 / 3) / Real.Gamma (1 / 3) ^ 2))
      = 3 / (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by field_simp [hG13, hG23]
    _ = 3 / (Real.pi / (Real.sqrt 3 / 2)) := by rw [href]
    _ = 3 * Real.sqrt 3 / (2 * Real.pi) := by field_simp [hpi_ne, hsqrt3_ne]

/-- Ratio formula `hexC2 / hexC1 = -3 * (Γ(2/3) / Γ(1/3))^3`. -/
theorem hexC2_div_hexC1 :
    hexC2 / hexC1 = -3 * (Real.Gamma (2 / 3) / Real.Gamma (1 / 3)) ^ 3 := by
  have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [hexC1_def, hexC2_def, gamma_neg_third_eq]
  field_simp [hG13, hG23]

/-- Connection formula for `hexYPlus` on `u ∈ (0, 1)`. -/
theorem hexYPlus_eq_connection {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    hexYPlus u = hexC1 * hexF1 u + hexC2 * hexF2 u := by
  have ha : ∀ k : ℤ, (1 : ℝ) - 2 * (1 / 3 : ℝ) ≠ k := fun k hk ↦ by
    have hk3 : (3 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (3 : ℝ) * k = 1)
    omega
  have hconn := connection_diag_one_sub ha hu
  rw [hexYPlus_def, hexF1_def, hexF2_def, hexC1_def, hexC2_def, hconn]
  rw [show (1 : ℝ) - 2 * (1 / 3 : ℝ) = 1 / 3 by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show 2 * (1 / 3 : ℝ) = 2 / 3 by norm_num,
    show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num,
    show (2 : ℝ) - 2 / 3 = 4 / 3 by norm_num,
    show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num]
  ring

/-- Positivity of `hexYPlus` on `(0, 1)`. -/
theorem hexYPlus_pos {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 < hexYPlus u :=
  ordinaryHypergeometric_pos_of_Ioo (by norm_num) (by norm_num) one_pos
    ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩

/-- Positivity of `hexF1` on `(0, 1)`. -/
theorem hexF1_pos {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 < hexF1 u :=
  ordinaryHypergeometric_pos_of_Ioo (by norm_num) (by norm_num) (by norm_num) hu

/-- Positivity of `hexF2` on `(0, 1)`. -/
theorem hexF2_pos {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 < hexF2 u :=
  mul_pos (Real.rpow_pos_of_pos hu.1 _)
    (ordinaryHypergeometric_pos_of_Ioo (by norm_num) (by norm_num) (by norm_num) hu)

/-- Strict ordering `hexYPlus u < hexYMinus u` on `(0, 1)`. -/
theorem hexYMinus_gt_hexYPlus {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : hexYPlus u < hexYMinus u := by
  rw [hexYPlus_eq_connection hu, hexYMinus_def]
  have h := mul_pos (by linarith [hexC2_neg] : 0 < -2 * hexC2) (hexF2_pos hu)
  linarith

/-- Abel Wronskian for the hexagonal-point Frobenius pair `(hexF1, hexF2)` on `(0, 1)`. -/
theorem wronskian_hexF1_hexF2 {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    hexF1 u * deriv hexF2 u - deriv hexF1 u * hexF2 u =
      (1 / 3 : ℝ) * u ^ (-(2 : ℝ) / 3) * (1 - u) ^ (-1 : ℝ) := by
  have hwr := wronskian_frobenius_pair (a := 1 / 3) (b := 1 / 3) (c := 2 / 3)
    (fun n ↦ by positivity) (fun n ↦ by norm_num; positivity) hu
  dsimp only at hwr
  have h1 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
  have h2 : (1 / 3 : ℝ) + 1 - 2 / 3 = 2 / 3 := by norm_num
  have h3 : (2 : ℝ) - 2 / 3 = 4 / 3 := by norm_num
  have h4 : -(2 / 3 : ℝ) = -(2 : ℝ) / 3 := by norm_num
  have h5 : (2 / 3 : ℝ) - 1 / 3 - 1 / 3 - 1 = -1 := by norm_num
  rw [h1, h2, h3, h4, h5] at hwr
  exact hwr

/-- Derivative of the rescaled hexagonal-point period ratio `(√3 / 2) * (hexYMinus / hexYPlus)` on
`(0, 1)`. -/
theorem hasDerivAt_hexY_ratio {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ (Real.sqrt 3 / 2) * (hexYMinus x / hexYPlus x))
      (3 / (2 * Real.pi * u ^ ((2 : ℝ) / 3) * (1 - u) * hexYPlus u ^ 2)) u := by
  have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
  have hF1_an : AnalyticAt ℝ hexF1 u :=
    analyticAt_ordinaryHypergeometric_of_abs_lt_one (1 / 3) (1 / 3) (2 / 3) hu_abs
  have hF2_an : AnalyticAt ℝ hexF2 u :=
    (analyticAt_rpow_const_of_pos analyticAt_id hu.1 (p := 1 / 3)).mul
      (analyticAt_ordinaryHypergeometric_of_abs_lt_one (2 / 3) (2 / 3) (4 / 3) hu_abs)
  have hYp_ev : hexYPlus =ᶠ[𝓝 u] fun t ↦ hexC1 * hexF1 t + hexC2 * hexF2 t := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    exact hexYPlus_eq_connection ht
  have hdiv := (hasDerivAt_period_ratio hF1_an hF2_an hexYMinus_def hYp_ev (hexYPlus_pos hu).ne'
    hexC1_mul_hexC2 (wronskian_hexF1_hexF2 hu)).const_mul (Real.sqrt 3 / 2)
  refine hdiv.congr_deriv ?_
  have hur_ne : u ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hu.1 _).ne'
  have h1u_ne : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  have hYp_ne : hexYPlus u ≠ 0 := (hexYPlus_pos hu).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hur : u ^ (-(2 : ℝ) / 3) = (u ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by norm_num, Real.rpow_neg hu.1.le]
  have h1ur : (1 - u) ^ (-1 : ℝ) = (1 - u)⁻¹ := Real.rpow_neg_one (1 - u)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [hur, h1ur]
  field_simp [hpi_ne, hur_ne, h1u_ne, hYp_ne]
  rw [hsq3]

/-- Right-hand boundary limit `(√3 / 2) * (hexYMinus u / hexYPlus u) → √3 / 2` as `u → 0⁺`. -/
theorem tendsto_hexY_ratio_zero :
    Tendsto (fun u ↦ (Real.sqrt 3 / 2) * (hexYMinus u / hexYPlus u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 3 / 2)) := by
  have hF2_lim : Tendsto hexF2 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hrp : Tendsto (fun u : ℝ ↦ u ^ ((1 : ℝ) / 3)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : ContinuousAt (fun u : ℝ ↦ u ^ ((1 : ℝ) / 3)) 0 :=
        Real.continuousAt_rpow_const (0 : ℝ) _ (Or.inr (by norm_num))
      simpa [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
        h0.tendsto.mono_left nhdsWithin_le_nhds
    have hF2_raw : Tendsto (fun t ↦ t ^ ((1 : ℝ) / 3) *
        ordinaryHypergeometric (2 / 3 : ℝ) (2 / 3) (4 / 3) t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hrp.mul (tendsto_ordinaryHypergeometric_zero_right (2 / 3) (2 / 3) (4 / 3))
    exact hF2_raw.congr fun t ↦ (hexF2_def t).symm
  have hlim : Tendsto (fun u ↦ hexYMinus u / hexYPlus u) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_period_ratio_zero hexC1_pos.ne'
      (tendsto_ordinaryHypergeometric_zero_right (1 / 3) (1 / 3) (2 / 3))
      hF2_lim hexYMinus_def ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact hexYPlus_eq_connection ht
  simpa using hlim.const_mul (Real.sqrt 3 / 2)

end HexagonalPoint

end Papers.arxiv_2107_12405

end
