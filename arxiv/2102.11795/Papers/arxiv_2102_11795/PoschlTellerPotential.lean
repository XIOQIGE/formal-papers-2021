module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schr\"odinger evolution of superoscillations
   and supershifts", arXiv:2102.11795, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.PoschlTellerPDE
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Verification of Assumption 3.1 for the Pöschl–Teller Green's Function

This module completes Section 5 (`EXAMP`, paragraph (IV)) of Aharonov, Behrndt, Colombo, and
Schlosser (`arXiv:2102.11795`) by proving `poschlTeller_greensFunctionAssumptions`: on any open
domain $\Omega \subseteq \mathrm{poschlTellerSectorDomain}\,\alpha$ containing the double sector
$S_\alpha$ ($\alpha \in (0, \pi/2)$), the Pöschl–Teller Green's function `poschlTellerGreen l`
satisfies `GreensFunctionAssumptions` (`ass_Greensfunction`) with $T = \infty$.

## Source correspondence

* Verification of `ass_Greensfunction` (i)–(iv) for $V(t, x) = -l(l+1)/\cosh^2(x)$
  (`main.tex:1093-1129`): `poschlTeller_greensFunctionAssumptions`.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology

private lemma tendsto_finset_sum_local {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {a : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-! ### Real growth bounds and $t \to 0^+$ asymptotics for `poschlTellerGtilde` -/

private lemma lambda_real_nonneg (x : ℝ) :
    0 ≤ Real.exp (x ^ 2) * TauCeti.Real.erfc x :=
  mul_nonneg (Real.exp_nonneg _) (TauCeti.Real.erfc_pos x).le

private lemma continuous_lambda_real :
    Continuous (fun x : ℝ => Real.exp (x ^ 2) * TauCeti.Real.erfc x) := by
  have heq : (fun x : ℝ => Real.exp (x ^ 2) * TauCeti.Real.erfc x) =
      fun x : ℝ => (erfcModified (x : ℂ)).re := by
    ext x
    rw [erfcModified_ofReal, Complex.ofReal_re]
  rw [heq]
  exact Complex.continuous_re.comp
    (differentiable_erfcModified.continuous.comp Complex.continuous_ofReal)

private lemma norm_sinh_le_exp (w : ℂ) :
    ‖Complex.sinh w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.sinh, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp w - Complex.exp (-w)‖ ≤ ‖Complex.exp w‖ + ‖Complex.exp (-w)‖ :=
    norm_sub_le _ _
  rw [Complex.norm_exp, Complex.norm_exp, neg_re] at h1
  have he1 : Real.exp w.re ≤ Real.exp ‖w‖ :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm w))
  have he2 : Real.exp (-w.re) ≤ Real.exp ‖w‖ :=
    Real.exp_le_exp.mpr ((neg_le_abs _).trans (Complex.abs_re_le_norm w))
  linarith

private lemma norm_cosh_le_exp (w : ℂ) :
    ‖Complex.cosh w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.cosh, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp w + Complex.exp (-w)‖ ≤ ‖Complex.exp w‖ + ‖Complex.exp (-w)‖ :=
    norm_add_le _ _
  rw [Complex.norm_exp, Complex.norm_exp, neg_re] at h1
  have he1 : Real.exp w.re ≤ Real.exp ‖w‖ :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans (Complex.abs_re_le_norm w))
  have he2 : Real.exp (-w.re) ≤ Real.exp ‖w‖ :=
    Real.exp_le_exp.mpr ((neg_le_abs _).trans (Complex.abs_re_le_norm w))
  linarith

private lemma norm_le_exp_norm (r : ℝ) : r ≤ Real.exp r :=
  (by linarith : r ≤ r + 1).trans (Real.add_one_le_exp r)

private lemma sq_le_two_exp (r : ℝ) (hr : 0 ≤ r) : r ^ 2 ≤ 2 * Real.exp r := by
  have hsum := Real.sum_le_exp_of_nonneg hr 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at hsum
  linarith

private lemma poschlTeller_a_isAbsContOn :
    IsAbsContOn (fun t : ℝ => ((1 / (4 * t) : ℝ) : ℂ)) (timeInterval ⊤) := by
  have ht_pos : ∀ t ∈ timeInterval ⊤, 0 < t := fun t ht => by rwa [timeInterval_eq_Ioi] at ht
  have hda : ∀ t ∈ timeInterval ⊤,
      HasDerivAt (fun s : ℝ => ((1 / (4 * s) : ℝ) : ℂ)) (((-1 / (4 * t ^ 2) : ℝ) : ℂ)) t := by
    intro t ht
    have htp : 0 < t := ht_pos t ht
    have hd := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_id t).const_mul 4)
      (mul_ne_zero (by norm_num) htp.ne')
    refine hd.ofReal_comp.congr_deriv ?_
    simp only [id_eq]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr htp.ne']; ring
  refine IsAbsContOn.of_hasDerivAt_continuousOn
    (isOpen_timeInterval ⊤).measurableSet (convex_timeInterval ⊤) hda ?_
  refine Complex.continuous_ofReal.comp_continuousOn ?_
  exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) fun t ht =>
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (ht_pos t ht).ne')

private lemma poschlTeller_a_tendsto : Tendsto (fun t : ℝ => 1 / (4 * t)) (𝓝[>] 0) atTop := by
  have hcont : ContinuousAt (fun t : ℝ => 4 * t) 0 :=
    (continuous_const.mul (continuous_id : Continuous fun t : ℝ => t)).continuousAt
  have htend : Tendsto (fun t : ℝ => 4 * t) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h4t : Tendsto (fun t : ℝ => 4 * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨htend, by filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_pos four_pos ht⟩
  refine (tendsto_inv_nhdsGT_zero.comp h4t).congr fun t => ?_
  dsimp only [Function.comp_def]; rw [one_div]

private lemma norm_sqrt_I_mul_pi_eq {t : ℝ} (ht : 0 ≤ t) :
    ‖Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ)‖ =
      Real.sqrt (Real.pi * t) := by
  rw [sqrt_I_mul_ofReal_right ht, norm_mul, norm_mul, norm_sqrt_I_eq_one, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul ht, mul_comm]

/-- Holomorphy of `z ↦ poschlTellerR t (c * (z - x))` on `ℂ` for `t > 0`. -/
private lemma differentiable_poschlTellerR_comp {t : ℝ} (ht : 0 < t) (c : ℂ) (x : ℝ) :
    Differentiable ℂ (fun z : ℂ => poschlTellerR t (c * (z - (x : ℂ)))) := by
  intro z
  have hlin : DifferentiableAt ℂ (fun w : ℂ => c * (w - (x : ℂ))) z :=
    (differentiableAt_id.sub_const (x : ℂ)).const_mul c
  exact ((hasDerivAt_poschlTellerR_z ht (c * (z - (x : ℂ)))).differentiableAt).comp z hlin

/-- Per-mode derivatives and continuous growth bounds for
`K_m(t, x, z) = Q_l^m(x) Q_l^m(z) R(m^2 t, m(z - x))` ($m \ge 1$). -/
private lemma poschlTeller_mode_gtilde_bounds (l m : ℕ) (hm : 1 ≤ m) {α : ℝ}
    (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) :
    ∃ (Kt Kx Kxx : ℝ → ℝ → ℂ → ℂ) (A_m : ℝ → ℝ → ℝ) (B_m : ℝ),
      0 ≤ B_m ∧
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, 0 ≤ A_m t x) ∧
      ContinuousOn (fun p : ℝ × ℝ => A_m p.1 p.2) (timeInterval ⊤ ×ˢ univ) ∧
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, ∀ z : ℂ,
        HasDerivAt (fun τ : ℝ =>
          poschlTellerQ l m (x : ℂ) * poschlTellerQ l m z *
            poschlTellerR ((m : ℝ) ^ 2 * τ) ((m : ℂ) * (z - (x : ℂ)))) (Kt t x z) t) ∧
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, ∀ z : ℂ,
        HasDerivAt (fun y : ℝ =>
          poschlTellerQ l m (y : ℂ) * poschlTellerQ l m z *
            poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (y : ℂ)))) (Kx t x z) x) ∧
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, ∀ z : ℂ,
        HasDerivAt (fun y : ℝ => Kx t y z) (Kxx t x z) x) ∧
      (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, ∀ z ∈ poschlTellerSectorDomain α,
        ‖Kt t x z‖ ≤ A_m t x * Real.exp (B_m * ‖z‖) ∧
        ‖Kx t x z‖ ≤ A_m t x * Real.exp (B_m * ‖z‖) ∧
        ‖Kxx t x z‖ ≤ A_m t x * Real.exp (B_m * ‖z‖)) := by
  obtain ⟨Aq, Bq, hAq_nn, hBq_nn, hQ_bound⟩ := norm_poschlTellerQ_le l m hα₀ hαπ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hm_ne_R : (m : ℝ) ≠ 0 := hm_pos.ne'
  have ht_pos : ∀ t ∈ timeInterval ⊤, 0 < t := fun t ht => by rwa [timeInterval_eq_Ioi] at ht
  let w : ℝ → ℂ → ℂ := fun y z => (m : ℂ) * (z - (y : ℂ))
  let S : ℝ → ℂ := fun τ => Complex.sqrt (Complex.I * (τ : ℂ)) * (Real.sqrt Real.pi : ℂ)
  let Qfn : ℝ → ℂ := fun y => poschlTellerQ l m (y : ℂ)
  let Q'fn : ℝ → ℂ := fun y => deriv Qfn y
  let Q''fn : ℝ → ℂ := fun y =>
    (-(((l : ℂ) * (l + 1)) / Complex.cosh (y : ℂ) ^ 2 - (m : ℂ) ^ 2)) * Qfn y
  let Rfn : ℝ → ℝ → ℂ → ℂ := fun τ y z => poschlTellerR ((m : ℝ) ^ 2 * τ) (w y z)
  let Rt_fn : ℝ → ℝ → ℂ → ℂ := fun τ y z =>
    (m : ℂ) ^ 2 *
      (Complex.I * (1 + (w y z) ^ 2 / (4 * ((m : ℂ) ^ 2 * (τ : ℂ)) ^ 2)) * Rfn τ y z +
        (w y z) * Complex.sinh (w y z) / (((m : ℂ) ^ 2 * (τ : ℂ)) * ((m : ℂ) * S τ)) +
        2 * Complex.I * Complex.cosh (w y z) / ((m : ℂ) * S τ))
  let Rx_fn : ℝ → ℝ → ℂ → ℂ := fun τ y z =>
    -(m : ℂ) * ((w y z) / (2 * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))) * Rfn τ y z -
      (2 / ((m : ℂ) * S τ)) * Complex.sinh (w y z))
  let Rxx_fn : ℝ → ℝ → ℂ → ℂ := fun τ y z =>
    -(m : ℂ) * (((-(m : ℂ)) / (2 * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))) * Rfn τ y z +
        (w y z) / (2 * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))) * Rx_fn τ y z) -
      (2 / ((m : ℂ) * S τ)) * (-(m : ℂ) * Complex.cosh (w y z)))
  let Kt : ℝ → ℝ → ℂ → ℂ := fun τ y z => Qfn y * poschlTellerQ l m z * Rt_fn τ y z
  let Kx : ℝ → ℝ → ℂ → ℂ := fun τ y z =>
    poschlTellerQ l m z * (Q'fn y * Rfn τ y z + Qfn y * Rx_fn τ y z)
  let Kxx : ℝ → ℝ → ℂ → ℂ := fun τ y z =>
    poschlTellerQ l m z *
      (Q''fn y * Rfn τ y z + 2 * Q'fn y * Rx_fn τ y z + Qfn y * Rxx_fn τ y z)
  let Lam_m : ℝ → ℝ := fun τ =>
    Real.exp ((-(m : ℝ) * Real.sqrt τ / Real.sqrt 2) ^ 2) *
      TauCeti.Real.erfc (-(m : ℝ) * Real.sqrt τ / Real.sqrt 2)
  -- Continuous majorants for |R|, |Rt|, |Rx|, |Rxx| on z ∈ ℂ with exponent (m + 2) * ‖z‖:
  -- Note ‖w y z‖ = m * ‖z - y‖ ≤ m * |y| + m * ‖z‖!
  -- Using ‖w‖ ≤ exp ‖w‖ and ‖w‖^2 ≤ 2 exp ‖w‖, every term in R, Rt, Rx, Rxx is bounded by
  -- C(t) * exp((m + 2) * |y|) * exp((m + 2) * ‖z‖)!
  let MR : ℝ → ℝ := fun τ => 2 * Lam_m τ
  let MRt : ℝ → ℝ := fun τ =>
    (m : ℝ) ^ 2 * ((1 + 2 / (4 * ((m : ℝ) ^ 2 * τ) ^ 2)) * MR τ +
      1 / ((m : ℝ) ^ 3 * τ * Real.sqrt (Real.pi * τ)) +
      2 / ((m : ℝ) * Real.sqrt (Real.pi * τ)))
  let MRx : ℝ → ℝ := fun τ =>
    (m : ℝ) * (MR τ / (2 * (m : ℝ) ^ 2 * τ) + 2 / ((m : ℝ) * Real.sqrt (Real.pi * τ)))
  let MRxx : ℝ → ℝ := fun τ =>
    (m : ℝ) * ((m : ℝ) * MR τ / (2 * (m : ℝ) ^ 2 * τ) +
      MRx τ / (2 * (m : ℝ) ^ 2 * τ) +
      2 * (m : ℝ) / ((m : ℝ) * Real.sqrt (Real.pi * τ)))
  let B_m : ℝ := Bq + 3 * (m : ℝ)
  let A_m : ℝ → ℝ → ℝ := fun τ y =>
    Aq * Real.exp (3 * (m : ℝ) * |y|) *
      (‖Qfn y‖ * MRt τ +
        (‖Q'fn y‖ * MR τ + ‖Qfn y‖ * MRx τ) +
        (‖Q''fn y‖ * MR τ + 2 * ‖Q'fn y‖ * MRx τ + ‖Qfn y‖ * MRxx τ))
  have hLam_nn : ∀ τ : ℝ, 0 ≤ Lam_m τ := fun τ => lambda_real_nonneg _
  have hMR_nn : ∀ τ ∈ timeInterval ⊤, 0 ≤ MR τ := fun τ _ => mul_nonneg zero_le_two (hLam_nn τ)
  have hMRt_nn : ∀ τ ∈ timeInterval ⊤, 0 ≤ MRt τ := by
    intro τ hτ; have := ht_pos τ hτ; have := hLam_nn τ; dsimp only [MRt, MR]; positivity
  have hMRx_nn : ∀ τ ∈ timeInterval ⊤, 0 ≤ MRx τ := by
    intro τ hτ; have := ht_pos τ hτ; have := hLam_nn τ; dsimp only [MRx, MR]; positivity
  have hMRxx_nn : ∀ τ ∈ timeInterval ⊤, 0 ≤ MRxx τ := by
    intro τ hτ; have := ht_pos τ hτ; have := hMRx_nn τ hτ; have := hLam_nn τ
    dsimp only [MRxx, MR]; positivity
  have hw_norm : ∀ (y : ℝ) (z : ℂ), ‖w y z‖ ≤ (m : ℝ) * |y| + (m : ℝ) * ‖z‖ := by
    intro y z
    dsimp only [w]
    rw [norm_mul, Complex.norm_natCast]
    have hsub : ‖z - (y : ℂ)‖ ≤ ‖z‖ + |y| := by
      calc
        ‖z - (y : ℂ)‖ ≤ ‖z‖ + ‖(y : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ + |y| := by rw [Complex.norm_real, Real.norm_eq_abs]
    nlinarith
  have hexp_3w : ∀ (y : ℝ) (z : ℂ),
      Real.exp (3 * ‖w y z‖) ≤ Real.exp (3 * (m : ℝ) * |y|) * Real.exp (3 * (m : ℝ) * ‖z‖) := by
    intro y z
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hw_norm y z])
  have hR_le : ∀ τ ∈ timeInterval ⊤, ∀ (y : ℝ) (z : ℂ),
      ‖Rfn τ y z‖ ≤ MR τ * Real.exp (‖w y z‖) := by
    intro τ hτ y z
    have hτp : 0 < τ := ht_pos τ hτ
    have hm2τ : 0 < (m : ℝ) ^ 2 * τ := by positivity
    have hb := norm_poschlTellerR_le hm2τ (w y z)
    have hsqrt_eq : -Real.sqrt ((m : ℝ) ^ 2 * τ) / Real.sqrt 2 =
        -(m : ℝ) * Real.sqrt τ / Real.sqrt 2 := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg m)]
      ring
    rw [hsqrt_eq] at hb
    have hMR_nonneg : 0 ≤ MR τ := hMR_nn τ hτ
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (Complex.abs_re_le_norm _)) hMR_nonneg)
  have hRx_le : ∀ τ ∈ timeInterval ⊤, ∀ (y : ℝ) (z : ℂ),
      ‖Rx_fn τ y z‖ ≤ MRx τ * Real.exp (2 * ‖w y z‖) := by
    intro τ hτ y z
    have hτp : 0 < τ := ht_pos τ hτ
    dsimp only [Rx_fn, MRx]
    conv_rhs => rw [mul_assoc]
    rw [norm_mul, norm_neg, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) m)
    have hS_norm : ‖S τ‖ = Real.sqrt (Real.pi * τ) := norm_sqrt_I_mul_pi_eq hτp.le
    have ht1 : ‖(w y z) / (2 * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))) * Rfn τ y z‖ ≤
        (MR τ / (2 * (m : ℝ) ^ 2 * τ)) * Real.exp (2 * ‖w y z‖) := by
      have hden_norm : ‖(2 : ℂ) * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))‖ =
          2 * ((m : ℝ) ^ 2 * τ) := by
        simp [Complex.norm_real, Real.norm_of_nonneg hτp.le]
      rw [norm_mul, norm_div, hden_norm]
      calc
        ‖w y z‖ / (2 * ((m : ℝ) ^ 2 * τ)) * ‖Rfn τ y z‖
          ≤ Real.exp ‖w y z‖ / (2 * (m : ℝ) ^ 2 * τ) * (MR τ * Real.exp ‖w y z‖) := by
            have h1 : ‖w y z‖ / (2 * ((m : ℝ) ^ 2 * τ)) ≤
                Real.exp ‖w y z‖ / (2 * (m : ℝ) ^ 2 * τ) := by
              rw [← mul_assoc]
              exact div_le_div_of_nonneg_right (norm_le_exp_norm _) (by positivity)
            exact mul_le_mul h1 (hR_le τ hτ y z) (norm_nonneg _) (by positivity)
        _ = (MR τ / (2 * (m : ℝ) ^ 2 * τ)) * (Real.exp ‖w y z‖ * Real.exp ‖w y z‖) := by ring
        _ = (MR τ / (2 * (m : ℝ) ^ 2 * τ)) * Real.exp (2 * ‖w y z‖) := by
            rw [← Real.exp_add]; congr 2; ring
    have ht2 : ‖(2 / ((m : ℂ) * S τ)) * Complex.sinh (w y z)‖ ≤
        (2 / ((m : ℝ) * Real.sqrt (Real.pi * τ))) * Real.exp (2 * ‖w y z‖) := by
      rw [norm_mul, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_natCast, hS_norm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (norm_sinh_le_exp _).trans (Real.exp_le_exp.mpr (by linarith [norm_nonneg (w y z)]))
    exact (norm_sub_le _ _).trans (by linarith)
  have hRxx_le : ∀ τ ∈ timeInterval ⊤, ∀ (y : ℝ) (z : ℂ),
      ‖Rxx_fn τ y z‖ ≤ MRxx τ * Real.exp (3 * ‖w y z‖) := by
    intro τ hτ y z
    have hτp : 0 < τ := ht_pos τ hτ
    have := hMR_nn τ hτ
    have := hMRx_nn τ hτ
    dsimp only [Rxx_fn, MRxx]
    conv_rhs => rw [mul_assoc]
    rw [norm_mul, norm_neg, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) m)
    have hS_norm : ‖S τ‖ = Real.sqrt (Real.pi * τ) := norm_sqrt_I_mul_pi_eq hτp.le
    have hden_norm : ‖(2 : ℂ) * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))‖ =
        2 * ((m : ℝ) ^ 2 * τ) := by
      simp [Complex.norm_real, Real.norm_of_nonneg hτp.le]
    have ht1 : ‖(-(m : ℂ)) / (2 * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))) * Rfn τ y z‖ ≤
        ((m : ℝ) * MR τ / (2 * (m : ℝ) ^ 2 * τ)) * Real.exp (3 * ‖w y z‖) := by
      rw [norm_mul, norm_div, norm_neg, Complex.norm_natCast, hden_norm]
      calc
        (m : ℝ) / (2 * ((m : ℝ) ^ 2 * τ)) * ‖Rfn τ y z‖
          ≤ (m : ℝ) / (2 * ((m : ℝ) ^ 2 * τ)) * (MR τ * Real.exp (3 * ‖w y z‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (hR_le τ hτ y z).trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [norm_nonneg (w y z)])) (by positivity))
        _ = ((m : ℝ) * MR τ / (2 * (m : ℝ) ^ 2 * τ)) * Real.exp (3 * ‖w y z‖) := by ring
    have ht2 : ‖(w y z) / (2 * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))) * Rx_fn τ y z‖ ≤
        (MRx τ / (2 * (m : ℝ) ^ 2 * τ)) * Real.exp (3 * ‖w y z‖) := by
      rw [norm_mul, norm_div, hden_norm]
      calc
        ‖w y z‖ / (2 * ((m : ℝ) ^ 2 * τ)) * ‖Rx_fn τ y z‖
          ≤ Real.exp ‖w y z‖ / (2 * ((m : ℝ) ^ 2 * τ)) *
              (MRx τ * Real.exp (2 * ‖w y z‖)) := by
            have h1 : ‖w y z‖ / (2 * ((m : ℝ) ^ 2 * τ)) ≤
                Real.exp ‖w y z‖ / (2 * ((m : ℝ) ^ 2 * τ)) :=
              div_le_div_of_nonneg_right (norm_le_exp_norm _) (by positivity)
            exact mul_le_mul h1 (hRx_le τ hτ y z) (norm_nonneg _) (by positivity)
        _ = (MRx τ / (2 * (m : ℝ) ^ 2 * τ)) *
              (Real.exp ‖w y z‖ * Real.exp (2 * ‖w y z‖)) := by ring
        _ = (MRx τ / (2 * (m : ℝ) ^ 2 * τ)) * Real.exp (3 * ‖w y z‖) := by
            rw [← Real.exp_add]; congr 2; ring
    have ht3 : ‖(2 / ((m : ℂ) * S τ)) * (-(m : ℂ) * Complex.cosh (w y z))‖ ≤
        (2 * (m : ℝ) / ((m : ℝ) * Real.sqrt (Real.pi * τ))) * Real.exp (3 * ‖w y z‖) := by
      rw [norm_mul, norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_natCast, hS_norm,
        norm_mul, norm_neg, Complex.norm_natCast]
      calc
        2 / ((m : ℝ) * Real.sqrt (Real.pi * τ)) * ((m : ℝ) * ‖Complex.cosh (w y z)‖)
          ≤ 2 / ((m : ℝ) * Real.sqrt (Real.pi * τ)) *
              ((m : ℝ) * Real.exp (3 * ‖w y z‖)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (by positivity)
            exact (norm_cosh_le_exp _).trans
              (Real.exp_le_exp.mpr (by linarith [norm_nonneg (w y z)]))
        _ = (2 * (m : ℝ) / ((m : ℝ) * Real.sqrt (Real.pi * τ))) * Real.exp (3 * ‖w y z‖) := by ring
    have htri := norm_add_le
      ((-(m : ℂ)) / (2 * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))) * Rfn τ y z)
      ((w y z) / (2 * Complex.I * ((m : ℂ) ^ 2 * (τ : ℂ))) * Rx_fn τ y z)
    exact (norm_sub_le _ _).trans (by linarith [htri])
  have hRt_le : ∀ τ ∈ timeInterval ⊤, ∀ (y : ℝ) (z : ℂ),
      ‖Rt_fn τ y z‖ ≤ MRt τ * Real.exp (2 * ‖w y z‖) := by
    intro τ hτ y z
    have hτp : 0 < τ := ht_pos τ hτ
    have := hMR_nn τ hτ
    dsimp only [Rt_fn, MRt]
    conv_rhs => rw [mul_assoc]
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (m : ℝ))
    have hS_norm : ‖S τ‖ = Real.sqrt (Real.pi * τ) := norm_sqrt_I_mul_pi_eq hτp.le
    have ht1 :
        ‖Complex.I * (1 + (w y z) ^ 2 / (4 * ((m : ℂ) ^ 2 * (τ : ℂ)) ^ 2)) * Rfn τ y z‖ ≤
          (1 + 2 / (4 * ((m : ℝ) ^ 2 * τ) ^ 2)) * MR τ * Real.exp (2 * ‖w y z‖) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
      have hfac : ‖1 + (w y z) ^ 2 / (4 * ((m : ℂ) ^ 2 * (τ : ℂ)) ^ 2)‖ ≤
          (1 + 2 / (4 * ((m : ℝ) ^ 2 * τ) ^ 2)) * Real.exp ‖w y z‖ := by
        have hden4 : ‖(4 : ℂ) * ((m : ℂ) ^ 2 * (τ : ℂ)) ^ 2‖ = 4 * ((m : ℝ) ^ 2 * τ) ^ 2 := by
          simp [Complex.norm_real, Real.norm_of_nonneg hτp.le]
        have h1 : ‖1 + (w y z) ^ 2 / (4 * ((m : ℂ) ^ 2 * (τ : ℂ)) ^ 2)‖ ≤
            1 + ‖w y z‖ ^ 2 / (4 * ((m : ℝ) ^ 2 * τ) ^ 2) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_div, norm_pow, hden4]
        have h2 : 1 ≤ Real.exp ‖w y z‖ := Real.one_le_exp (norm_nonneg _)
        have h3 : ‖w y z‖ ^ 2 / (4 * ((m : ℝ) ^ 2 * τ) ^ 2) ≤
            (2 / (4 * ((m : ℝ) ^ 2 * τ) ^ 2)) * Real.exp ‖w y z‖ := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (sq_le_two_exp _ (norm_nonneg _)) (by positivity)
        linarith
      calc
        ‖1 + (w y z) ^ 2 / (4 * ((m : ℂ) ^ 2 * (τ : ℂ)) ^ 2)‖ * ‖Rfn τ y z‖
          ≤ ((1 + 2 / (4 * ((m : ℝ) ^ 2 * τ) ^ 2)) * Real.exp ‖w y z‖) *
              (MR τ * Real.exp ‖w y z‖) :=
            mul_le_mul hfac (hR_le τ hτ y z) (norm_nonneg _) (by positivity)
        _ = (1 + 2 / (4 * ((m : ℝ) ^ 2 * τ) ^ 2)) * MR τ *
              (Real.exp ‖w y z‖ * Real.exp ‖w y z‖) := by ring
        _ = (1 + 2 / (4 * ((m : ℝ) ^ 2 * τ) ^ 2)) * MR τ * Real.exp (2 * ‖w y z‖) := by
            rw [← Real.exp_add]; congr 2; ring
    have ht2 :
        ‖(w y z) * Complex.sinh (w y z) / (((m : ℂ) ^ 2 * (τ : ℂ)) * ((m : ℂ) * S τ))‖ ≤
          (1 / ((m : ℝ) ^ 3 * τ * Real.sqrt (Real.pi * τ))) * Real.exp (2 * ‖w y z‖) := by
      have hden3 : ‖((m : ℂ) ^ 2 * (τ : ℂ)) * ((m : ℂ) * S τ)‖ =
          (m : ℝ) ^ 3 * τ * Real.sqrt (Real.pi * τ) := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg hτp.le, norm_mul, Complex.norm_natCast, hS_norm]
        ring
      rw [norm_div, norm_mul, hden3]
      calc
        ‖w y z‖ * ‖Complex.sinh (w y z)‖ / ((m : ℝ) ^ 3 * τ * Real.sqrt (Real.pi * τ))
          ≤ Real.exp ‖w y z‖ * Real.exp ‖w y z‖ / ((m : ℝ) ^ 3 * τ * Real.sqrt (Real.pi * τ)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul (norm_le_exp_norm _) (norm_sinh_le_exp _) (norm_nonneg _)
                (Real.exp_nonneg _))
              (by positivity)
        _ = (1 / ((m : ℝ) ^ 3 * τ * Real.sqrt (Real.pi * τ))) *
              (Real.exp ‖w y z‖ * Real.exp ‖w y z‖) := by ring
        _ = (1 / ((m : ℝ) ^ 3 * τ * Real.sqrt (Real.pi * τ))) * Real.exp (2 * ‖w y z‖) := by
            rw [← Real.exp_add]; congr 2; ring
    have ht3 : ‖2 * Complex.I * Complex.cosh (w y z) / ((m : ℂ) * S τ)‖ ≤
        (2 / ((m : ℝ) * Real.sqrt (Real.pi * τ))) * Real.exp (2 * ‖w y z‖) := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        norm_mul, Complex.norm_natCast, hS_norm]
      calc
        2 * ‖Complex.cosh (w y z)‖ / ((m : ℝ) * Real.sqrt (Real.pi * τ))
          ≤ 2 * Real.exp (2 * ‖w y z‖) / ((m : ℝ) * Real.sqrt (Real.pi * τ)) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two)
              (by positivity)
            exact (norm_cosh_le_exp _).trans
              (Real.exp_le_exp.mpr (by linarith [norm_nonneg (w y z)]))
        _ = (2 / ((m : ℝ) * Real.sqrt (Real.pi * τ))) * Real.exp (2 * ‖w y z‖) := by ring
    have htri := norm_add_le
      (Complex.I * (1 + (w y z) ^ 2 / (4 * ((m : ℂ) ^ 2 * (τ : ℂ)) ^ 2)) * Rfn τ y z)
      ((w y z) * Complex.sinh (w y z) / (((m : ℂ) ^ 2 * (τ : ℂ)) * ((m : ℂ) * S τ)))
    exact (norm_add_le _ _).trans (by linarith [htri])
  have hm_ne_C : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨Kt, Kx, Kxx, A_m, B_m, by dsimp only [B_m]; positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    have := hMRt_nn t ht
    have := hMR_nn t ht
    have := hMRx_nn t ht
    have := hMRxx_nn t ht
    dsimp only [A_m]
    positivity
  · rw [timeInterval_eq_Ioi]
    have hQ_c : Continuous Qfn := continuous_poschlTellerQ_real l m
    have hQ'_c : Continuous Q'fn := continuous_deriv_poschlTellerQ_real l m
    have hQ''_c : Continuous Q''fn := by
      dsimp only [Q''fn]
      refine (Continuous.neg ?_).mul hQ_c
      refine (continuous_const.div ?_
        (fun y => pow_ne_zero 2 (ofReal_mem_poschlTellerDomain y))).sub continuous_const
      exact (Complex.continuous_cosh.comp Complex.continuous_ofReal).pow 2
    have hLam_c : Continuous Lam_m := continuous_lambda_real.comp (by fun_prop)
    have hMR_c : Continuous MR := continuous_const.mul hLam_c
    have hsqrt_pit_c : Continuous (fun τ : ℝ => Real.sqrt (Real.pi * τ)) :=
      Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
    have hMRt_c : ContinuousOn MRt (Ioi 0) := by
      dsimp only [MRt]
      have hterm1 : ContinuousOn
          (fun τ : ℝ => (1 + 2 / (4 * ((m : ℝ) ^ 2 * τ) ^ 2)) * MR τ) (Ioi 0) := by
        refine (continuousOn_const.add ?_).mul hMR_c.continuousOn
        exact continuousOn_const.div
          (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).pow 2))
          fun τ hτ => mul_ne_zero (by norm_num)
            (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero 2 hm_ne_R) (ne_of_gt hτ)))
      have hterm2 : ContinuousOn
          (fun τ : ℝ => 1 / ((m : ℝ) ^ 3 * τ * Real.sqrt (Real.pi * τ))) (Ioi 0) :=
        continuousOn_const.div
          ((continuousOn_const.mul continuousOn_id).mul hsqrt_pit_c.continuousOn)
          fun τ hτ => mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hm_ne_R) (ne_of_gt hτ))
            (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hτ)).ne'
      have hterm3 : ContinuousOn
          (fun τ : ℝ => 2 / ((m : ℝ) * Real.sqrt (Real.pi * τ))) (Ioi 0) :=
        continuousOn_const.div (continuousOn_const.mul hsqrt_pit_c.continuousOn)
          fun τ hτ => mul_ne_zero hm_ne_R (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hτ)).ne'
      exact continuousOn_const.mul ((hterm1.add hterm2).add hterm3)
    have hMRx_c : ContinuousOn MRx (Ioi 0) := by
      dsimp only [MRx]
      refine continuousOn_const.mul ((hMR_c.continuousOn.div ?_ fun τ hτ => ?_).add
        (continuousOn_const.div (continuousOn_const.mul hsqrt_pit_c.continuousOn)
          fun τ hτ => mul_ne_zero hm_ne_R (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hτ)).ne'))
      · exact continuousOn_const.mul continuousOn_id
      · exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hm_ne_R)) (ne_of_gt hτ)
    have hMRxx_c : ContinuousOn MRxx (Ioi 0) := by
      dsimp only [MRxx]
      refine continuousOn_const.mul
        ((((continuous_const.mul hMR_c).continuousOn.div ?_ fun τ hτ => ?_).add
          (hMRx_c.div ?_ fun τ hτ => ?_)).add
          (continuousOn_const.div (continuousOn_const.mul hsqrt_pit_c.continuousOn)
            fun τ hτ => mul_ne_zero hm_ne_R (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hτ)).ne'))
      · exact continuousOn_const.mul continuousOn_id
      · exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hm_ne_R)) (ne_of_gt hτ)
      · exact continuousOn_const.mul continuousOn_id
      · exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hm_ne_R)) (ne_of_gt hτ)
    have hpref_c : ContinuousOn (fun p : ℝ × ℝ => Aq * Real.exp (3 * (m : ℝ) * |p.2|))
        (Ioi (0 : ℝ) ×ˢ univ) := by
      apply Continuous.continuousOn; fun_prop
    have hQ0_c : ContinuousOn (fun p : ℝ × ℝ => ‖Qfn p.2‖) (Ioi (0 : ℝ) ×ˢ univ) :=
      (hQ_c.norm.comp continuous_snd).continuousOn
    have hQ1_c : ContinuousOn (fun p : ℝ × ℝ => ‖Q'fn p.2‖) (Ioi (0 : ℝ) ×ˢ univ) :=
      (hQ'_c.norm.comp continuous_snd).continuousOn
    have hQ2_c : ContinuousOn (fun p : ℝ × ℝ => ‖Q''fn p.2‖) (Ioi (0 : ℝ) ×ˢ univ) :=
      (hQ''_c.norm.comp continuous_snd).continuousOn
    have hMR_p : ContinuousOn (fun p : ℝ × ℝ => MR p.1) (Ioi (0 : ℝ) ×ˢ univ) :=
      (hMR_c.comp continuous_fst).continuousOn
    have hMRt_p : ContinuousOn (fun p : ℝ × ℝ => MRt p.1) (Ioi (0 : ℝ) ×ˢ univ) :=
      hMRt_c.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hMRx_p : ContinuousOn (fun p : ℝ × ℝ => MRx p.1) (Ioi (0 : ℝ) ×ˢ univ) :=
      hMRx_c.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    have hMRxx_p : ContinuousOn (fun p : ℝ × ℝ => MRxx p.1) (Ioi (0 : ℝ) ×ˢ univ) :=
      hMRxx_c.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    dsimp only [A_m]
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => ‖Qfn p.2‖ * MRt p.1) (Ioi (0 : ℝ) ×ˢ univ) :=
      hQ0_c.mul hMRt_p
    have hc2 : ContinuousOn
        (fun p : ℝ × ℝ => ‖Q'fn p.2‖ * MR p.1 + ‖Qfn p.2‖ * MRx p.1) (Ioi (0 : ℝ) ×ˢ univ) :=
      (hQ1_c.mul hMR_p).add (hQ0_c.mul hMRx_p)
    have hc3 : ContinuousOn
        (fun p : ℝ × ℝ => ‖Q''fn p.2‖ * MR p.1 + 2 * ‖Q'fn p.2‖ * MRx p.1 + ‖Qfn p.2‖ * MRxx p.1)
        (Ioi (0 : ℝ) ×ˢ univ) :=
      ((hQ2_c.mul hMR_p).add ((continuousOn_const.mul hQ1_c).mul hMRx_p)).add (hQ0_c.mul hMRxx_p)
    exact hpref_c.mul ((hc1.add hc2).add hc3)
  · intro t ht x z
    have htp : 0 < t := ht_pos t ht
    have hm2t_pos : 0 < (m : ℝ) ^ 2 * t := by positivity
    have hd_Rt : HasDerivAt (fun τ : ℝ => Rfn τ x z) (Rt_fn t x z) t := by
      have hlin : HasDerivAt (fun τ : ℝ => (m : ℝ) ^ 2 * τ) ((m : ℝ) ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul ((m : ℝ) ^ 2)
      have hR := HasDerivAt.scomp t (hasDerivAt_poschlTellerR_t hm2t_pos (w x z)) hlin
      rw [Complex.real_smul, sqrt_I_mul_sq_nat htp.le] at hR
      refine hR.congr_deriv ?_
      dsimp only [Rt_fn, Rfn, S]
      push_cast; ring
    simpa only [Kt, Qfn, Rfn, w] using hd_Rt.const_mul (Qfn x * poschlTellerQ l m z)
  · intro t ht x z
    have htp : 0 < t := ht_pos t ht
    have hm2t_pos : 0 < (m : ℝ) ^ 2 * t := by positivity
    have hd_Q : HasDerivAt Qfn (Q'fn x) x := by
      have h0 := (hasDerivAt_poschlTellerQ l m (ofReal_mem_poschlTellerDomain x)).comp_ofReal
      dsimp only [Q'fn, Qfn]; rwa [h0.deriv]
    have hd_R : HasDerivAt (fun y => Rfn t y z) (Rx_fn t x z) x := by
      have hw_d : HasDerivAt (fun y => w y z) (-(m : ℂ)) x := by
        have h1 : HasDerivAt (fun u : ℝ => z - (u : ℂ)) (-1 : ℂ) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub z
        exact (h1.const_mul (m : ℂ)).congr_deriv (by ring)
      have hRz := (hasDerivAt_poschlTellerR_z hm2t_pos (w x z)).comp x hw_d
      rw [sqrt_I_mul_sq_nat htp.le] at hRz
      refine hRz.congr_deriv ?_
      dsimp only [Rx_fn, Rfn, S]; push_cast; ring
    have h1 := (hd_Q.fun_mul hd_R).const_mul (poschlTellerQ l m z)
    have hfn : (fun u : ℝ => poschlTellerQ l m z * (Qfn u * Rfn t u z)) =
        fun u : ℝ => poschlTellerQ l m (u : ℂ) * poschlTellerQ l m z *
          poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (u : ℂ))) := by
      ext u; dsimp only [Qfn, Rfn, w]; ring
    rwa [hfn] at h1
  · intro t ht x z
    have htp : 0 < t := ht_pos t ht
    have hm2t_pos : 0 < (m : ℝ) ^ 2 * t := by positivity
    have hd_Q : HasDerivAt Qfn (Q'fn x) x := by
      have h0 := (hasDerivAt_poschlTellerQ l m (ofReal_mem_poschlTellerDomain x)).comp_ofReal
      dsimp only [Q'fn, Qfn]; rwa [h0.deriv]
    have hd_Q2 : HasDerivAt Q'fn (Q''fn x) x := hasDerivAt_poschlTellerQ_real_second l m x
    have hw_d : HasDerivAt (fun y => w y z) (-(m : ℂ)) x := by
      have h1 : HasDerivAt (fun u : ℝ => z - (u : ℂ)) (-1 : ℂ) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_sub z
      exact (h1.const_mul (m : ℂ)).congr_deriv (by ring)
    have hd_R : HasDerivAt (fun y => Rfn t y z) (Rx_fn t x z) x := by
      have hRz := (hasDerivAt_poschlTellerR_z hm2t_pos (w x z)).comp x hw_d
      rw [sqrt_I_mul_sq_nat htp.le] at hRz
      refine hRz.congr_deriv ?_
      dsimp only [Rx_fn, Rfn, S]; push_cast; ring
    have hd_R2 : HasDerivAt (fun y => Rx_fn t y z) (Rxx_fn t x z) x := by
      have h1 := (hw_d.div_const (2 * Complex.I * ((m : ℂ) ^ 2 * (t : ℂ)))).fun_mul hd_R
      have h2 : HasDerivAt (fun y => Complex.sinh (w y z)) (-(m : ℂ) * Complex.cosh (w x z)) x := by
        have hc := ((Complex.hasDerivAt_sinh (w x z)).comp (x : ℂ)
          (((hasDerivAt_id (x : ℂ)).const_sub z).const_mul (m : ℂ))).comp_ofReal
        exact hc.congr_deriv (by ring)
      exact (h1.sub (h2.const_mul (2 / ((m : ℂ) * S t)))).const_mul (-(m : ℂ))
    refine (((hd_Q2.fun_mul hd_R).add (hd_Q.fun_mul hd_R2)).const_mul
      (poschlTellerQ l m z)).congr_deriv ?_
    dsimp only [Kxx]
    ring
  · intro t ht x z hz
    have := hMRt_nn t ht
    have := hMR_nn t ht
    have := hMRx_nn t ht
    have := hMRxx_nn t ht
    have hQz : ‖poschlTellerQ l m z‖ ≤ Aq * Real.exp (Bq * ‖z‖) := hQ_bound z hz
    have hcombine : ∀ (M : ℝ), 0 ≤ M → ∀ (val : ℂ),
        ‖val‖ ≤ M * Real.exp (3 * ‖w x z‖) →
        ‖poschlTellerQ l m z * val‖ ≤
          Aq * Real.exp (3 * (m : ℝ) * |x|) * M * Real.exp (B_m * ‖z‖) := by
      intro M hM val hval
      rw [norm_mul]
      calc
        ‖poschlTellerQ l m z‖ * ‖val‖
          ≤ (Aq * Real.exp (Bq * ‖z‖)) * (M * Real.exp (3 * ‖w x z‖)) :=
            mul_le_mul hQz hval (norm_nonneg _) (by positivity)
        _ ≤ (Aq * Real.exp (Bq * ‖z‖)) *
              (M * (Real.exp (3 * (m : ℝ) * |x|) * Real.exp (3 * (m : ℝ) * ‖z‖))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hexp_3w x z) hM) (by positivity)
        _ = Aq * Real.exp (3 * (m : ℝ) * |x|) * M *
              (Real.exp (Bq * ‖z‖) * Real.exp (3 * (m : ℝ) * ‖z‖)) := by ring
        _ = Aq * Real.exp (3 * (m : ℝ) * |x|) * M * Real.exp (B_m * ‖z‖) := by
            rw [← Real.exp_add]; dsimp only [B_m]; congr 2; ring
    have hKt_val : ‖Qfn x * Rt_fn t x z‖ ≤ (‖Qfn x‖ * MRt t) * Real.exp (3 * ‖w x z‖) := by
      rw [norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact (hRt_le t ht x z).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [norm_nonneg (w x z)])) (by positivity))
    have hKx_val : ‖Q'fn x * Rfn t x z + Qfn x * Rx_fn t x z‖ ≤
        (‖Q'fn x‖ * MR t + ‖Qfn x‖ * MRx t) * Real.exp (3 * ‖w x z‖) := by
      have h1 : ‖Q'fn x * Rfn t x z‖ ≤ (‖Q'fn x‖ * MR t) * Real.exp (3 * ‖w x z‖) := by
        rw [norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (hR_le t ht x z).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [norm_nonneg (w x z)])) (by positivity))
      have h2 : ‖Qfn x * Rx_fn t x z‖ ≤ (‖Qfn x‖ * MRx t) * Real.exp (3 * ‖w x z‖) := by
        rw [norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (hRx_le t ht x z).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [norm_nonneg (w x z)])) (by positivity))
      exact (norm_add_le _ _).trans (by linarith)
    have hKxx_val : ‖Q''fn x * Rfn t x z + 2 * Q'fn x * Rx_fn t x z + Qfn x * Rxx_fn t x z‖ ≤
        (‖Q''fn x‖ * MR t + 2 * ‖Q'fn x‖ * MRx t + ‖Qfn x‖ * MRxx t) *
          Real.exp (3 * ‖w x z‖) := by
      have h1 : ‖Q''fn x * Rfn t x z‖ ≤ (‖Q''fn x‖ * MR t) * Real.exp (3 * ‖w x z‖) := by
        rw [norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (hR_le t ht x z).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [norm_nonneg (w x z)])) (by positivity))
      have h2 : ‖2 * Q'fn x * Rx_fn t x z‖ ≤
          (2 * ‖Q'fn x‖ * MRx t) * Real.exp (3 * ‖w x z‖) := by
        conv_rhs => rw [mul_assoc]
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (norm_nonneg (Q'fn x)))
        exact (hRx_le t ht x z).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [norm_nonneg (w x z)])) (by positivity))
      have h3 : ‖Qfn x * Rxx_fn t x z‖ ≤ (‖Qfn x‖ * MRxx t) * Real.exp (3 * ‖w x z‖) := by
        rw [norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact hRxx_le t ht x z
      have htri := norm_add_le (Q''fn x * Rfn t x z) (2 * Q'fn x * Rx_fn t x z)
      exact (norm_add_le _ _).trans (by linarith [htri])
    have hKt_b := hcombine (‖Qfn x‖ * MRt t) (by positivity) (Qfn x * Rt_fn t x z) hKt_val
    have hKx_b := hcombine (‖Q'fn x‖ * MR t + ‖Qfn x‖ * MRx t) (by positivity)
      (Q'fn x * Rfn t x z + Qfn x * Rx_fn t x z) hKx_val
    have hKxx_b := hcombine (‖Q''fn x‖ * MR t + 2 * ‖Q'fn x‖ * MRx t + ‖Qfn x‖ * MRxx t)
      (by positivity) (Q''fn x * Rfn t x z + 2 * Q'fn x * Rx_fn t x z + Qfn x * Rxx_fn t x z)
      hKxx_val
    have hKt_eq : Kt t x z = poschlTellerQ l m z * (Qfn x * Rt_fn t x z) := by
      dsimp only [Kt]; ring
    rw [hKt_eq]
    have hpref_nn : 0 ≤ Aq * Real.exp (3 * (m : ℝ) * |x|) :=
      mul_nonneg hAq_nn (Real.exp_nonneg _)
    have hc1_nn : 0 ≤ ‖Qfn x‖ * MRt t := by positivity
    have hc2_nn : 0 ≤ ‖Q'fn x‖ * MR t + ‖Qfn x‖ * MRx t := by positivity
    have hc3_nn : 0 ≤ ‖Q''fn x‖ * MR t + 2 * ‖Q'fn x‖ * MRx t + ‖Qfn x‖ * MRxx t := by positivity
    refine ⟨hKt_b.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hpref_nn) (Real.exp_nonneg _)),
      hKx_b.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hpref_nn) (Real.exp_nonneg _)),
      hKxx_b.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hpref_nn) (Real.exp_nonneg _))⟩

/-! ### Verification of `GreensFunctionAssumptions` (`ass_Greensfunction`) -/

/-- **Verification of Assumption 3.1 (`ass_Greensfunction`) for the Pöschl–Teller potential**
(`main.tex:1093-1129`): for every $l \in \mathbb{N}$, $\alpha \in (0, \pi/2)$, and every open
domain $\Omega$ satisfying $S_\alpha \subseteq \Omega \subseteq \Omega_\alpha$, the Green's
function `poschlTellerGreen l` satisfies `GreensFunctionAssumptions ⊤ (poschlTellerPotential l)`. -/
noncomputable def poschlTeller_greensFunctionAssumptions (l : ℕ) {α : ℝ}
    (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hS : doubleSector α ⊆ Ω) (hΩ_sub : Ω ⊆ poschlTellerSectorDomain α) :
    GreensFunctionAssumptions ⊤ (poschlTellerPotential l) (poschlTellerGreen l) := by
  choose Aq_m Bq_m hAq_nn hBq_nn hQ_bound using
    fun m : ℕ => norm_poschlTellerQ_le l m hα₀ hαπ
  choose Kt_m Kx_m Kxx_m A_m B_m hBm_nn hAm_nn hAm_cont hKt_d hKx_d hKxx_d hK_bound using
    fun (m : {k : ℕ // k ∈ Finset.Icc 1 l}) =>
      poschlTeller_mode_gtilde_bounds l m.1 (Finset.mem_Icc.mp m.2).1 hα₀ hαπ
  let S_idx : Finset {k : ℕ // k ∈ Finset.Icc 1 l} := (Finset.Icc 1 l).attach
  let Lam_m : ℕ → ℝ → ℝ := fun m t =>
    Real.exp ((-(m : ℝ) * Real.sqrt t / Real.sqrt 2) ^ 2) *
      TauCeti.Real.erfc (-(m : ℝ) * Real.sqrt t / Real.sqrt 2)
  let c₀_coeff : ℕ → ℝ := fun m =>
    ((m * (l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ)
  let w_coeff_R : ℕ → ℝ := fun m =>
    ((m * (l - m).factorial : ℕ) : ℝ) / (2 * (((l + m).factorial : ℕ) : ℝ))
  let w_coeff_C : ℕ → ℂ := fun m =>
    (((m * (l - m).factorial : ℕ) : ℂ) / (2 * (((l + m).factorial : ℕ) : ℂ)))
  let B₀_ext : ℝ → ℝ → ℝ := fun _ _ => ∑ m ∈ Finset.Icc 1 l, ((m : ℝ) + Bq_m m)
  let B₀ : ℝ → ℝ → ℝ := B₀_ext
  let A₀_ext : ℝ → ℝ → ℝ := fun t x =>
    1 / Real.sqrt Real.pi +
      ∑ m ∈ Finset.Icc 1 l,
        c₀_coeff m * (Aq_m m ^ 2 * Real.exp (((m : ℝ) + Bq_m m) * |x|)) *
          (2 * Real.sqrt t * Lam_m m t)
  let A₀ : ℝ → ℝ → ℝ := fun t x => Real.sqrt (1 / (4 * t)) * A₀_ext t x
  let A₁ : ℝ → ℝ → ℝ := fun t x =>
    1 / (4 * t * Real.sqrt (Real.pi * t)) + ∑ m ∈ S_idx, w_coeff_R m.1 * A_m m t x
  let B₁ : ℝ → ℝ → ℝ := fun _ _ => ∑ m ∈ S_idx, B_m m
  have ht_pos : ∀ t ∈ timeInterval ⊤, 0 < t := fun t ht => by rwa [timeInterval_eq_Ioi] at ht
  have hsqrt_a : ∀ {t : ℝ}, 0 < t → Real.sqrt (1 / (4 * t)) = 1 / (2 * Real.sqrt t) := by
    intro t ht
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
      show (4 : ℝ) * t = 2 ^ 2 * t by ring, Real.sqrt_mul (sq_nonneg 2),
      Real.sqrt_sq zero_le_two]
  have hLam_nn : ∀ m t, 0 ≤ Lam_m m t := fun m t => lambda_real_nonneg _
  have hA₀_ext_nn : ∀ t x, 0 ≤ A₀_ext t x := by
    intro t x
    dsimp only [A₀_ext, c₀_coeff]
    have hsum : 0 ≤ ∑ m ∈ Finset.Icc 1 l,
        (((m * (l - m).factorial : ℕ) : ℝ) / (((l + m).factorial : ℕ) : ℝ)) *
          (Aq_m m ^ 2 * Real.exp (((m : ℝ) + Bq_m m) * |x|)) *
          (2 * Real.sqrt t * Lam_m m t) := by
      refine Finset.sum_nonneg fun m _ => ?_
      have := hAq_nn m
      have := hLam_nn m t
      positivity
    have hfirst : 0 ≤ 1 / Real.sqrt Real.pi := by positivity
    linarith
  have hB₀_nn : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ, 0 ≤ B₀ t x := by
    intro _ _ _
    dsimp only [B₀, B₀_ext]
    refine Finset.sum_nonneg fun m _ => ?_
    have := hBq_nn m
    positivity
  have hB₁_nn : ∀ t ∈ timeInterval ⊤, ∀ x : ℝ, 0 ≤ B₁ t x := fun _ _ _ =>
    Finset.sum_nonneg fun m _ => hBm_nn m
  have hA₁_cont : ContinuousOn (fun p : ℝ × ℝ => A₁ p.1 p.2) (timeInterval ⊤ ×ˢ univ) := by
    rw [timeInterval_eq_Ioi]
    have hsqrt_pit : Continuous (fun τ : ℝ => Real.sqrt (Real.pi * τ)) :=
      Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
    have h0_c : ContinuousOn (fun p : ℝ × ℝ => 1 / (4 * p.1 * Real.sqrt (Real.pi * p.1)))
        (Ioi (0 : ℝ) ×ˢ univ) := by
      refine continuousOn_const.div ?_ fun p hp => ?_
      · exact ((continuousOn_const.mul continuous_fst.continuousOn).mul
          (hsqrt_pit.comp continuous_fst).continuousOn)
      · have hp1 : 0 < p.1 := hp.1
        exact mul_ne_zero (mul_ne_zero (by norm_num) hp1.ne')
          (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hp1)).ne'
    have hsum_c : ContinuousOn (fun p : ℝ × ℝ => ∑ m ∈ S_idx, w_coeff_R m.1 * A_m m p.1 p.2)
        (Ioi (0 : ℝ) ×ˢ univ) := by
      rw [← timeInterval_eq_Ioi]
      intro p hp
      exact tendsto_finset_sum_local S_idx fun m _ =>
        (continuousOn_const.mul (hAm_cont m)) p hp
    exact h0_c.add hsum_c
  refine
    { hT := EReal.coe_lt_top 0
      α := α
      hα₀ := hα₀
      hαπ := hαπ
      Ω := Ω
      hΩ := hΩ
      hS := hS
      hholo := fun t ht x => by
        have htp : 0 < t := ht_pos t ht
        have hΩ_dom : Ω ⊆ poschlTellerDomain :=
          hΩ_sub.trans (poschlTellerSectorDomain_subset_poschlTellerDomain hα₀ hαπ)
        have hE : DifferentiableOn ℂ
            (fun z : ℂ => Complex.exp (Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2))
            Ω := by
          apply Differentiable.differentiableOn; fun_prop
        have hsum : DifferentiableOn ℂ
            (fun z : ℂ => ∑ m ∈ Finset.Icc 1 l,
              w_coeff_C m * poschlTellerQ l m (x : ℂ) * poschlTellerQ l m z *
                poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))) Ω := by
          refine DifferentiableOn.fun_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
          have hQ : DifferentiableOn ℂ (poschlTellerQ l m) Ω :=
            (differentiableOn_poschlTellerQ l m).mono hΩ_dom
          have hR : DifferentiableOn ℂ
              (fun z : ℂ => poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))) Ω :=
            (differentiable_poschlTellerR_comp (by positivity) (m : ℂ) x).differentiableOn
          exact ((differentiableOn_const _).mul hQ).mul hR
        have hfn : (fun z => poschlTellerGreen l t x z) = fun z =>
            Complex.exp (Complex.I * ((1 / (4 * t) : ℝ) : ℂ) * (z - (x : ℂ)) ^ 2) *
              (1 / (2 * (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ))) +
                ∑ m ∈ Finset.Icc 1 l,
                  w_coeff_C m * poschlTellerQ l m (x : ℂ) * poschlTellerQ l m z *
                    poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))) := by
          ext z; rfl
        rw [hfn]
        exact hE.mul ((differentiableOn_const _).add hsum)
      hpde := fun z hz =>
        poschlTeller_isSchrodingerPDE l
          (poschlTellerSectorDomain_subset_poschlTellerDomain hα₀ hαπ (hΩ_sub (hS hz)))
      a := fun t => 1 / (4 * t)
      ha_ac := poschlTeller_a_isAbsContOn
      ha_pos := fun t ht => by have htp : 0 < t := ht_pos t ht; positivity
      ha_lim := poschlTeller_a_tendsto
      Gtilde := poschlTellerGtilde l
      hdecomp := fun _ _ _ _ _ => poschlTellerGreen_def l _ _ _
      A₀ := A₀
      B₀ := B₀
      hA₀_nn := fun t ht x => mul_nonneg (Real.sqrt_nonneg _) (hA₀_ext_nn t x)
      hB₀_nn := hB₀_nn
      hbound₀ := fun t ht x z hz => by
        have htp : 0 < t := ht_pos t ht
        have hz_sec : z ∈ poschlTellerSectorDomain α := hΩ_sub hz
        have hx_ds : (x : ℂ) ∈ doubleSector α := by
          rw [mem_doubleSector_iff]
          rcases le_total 0 x with hx0 | hx0
          · exact Or.inl (ofReal_nonneg_mem_sectorPlus hα₀.le hx0)
          · refine Or.inr ?_
            have hneg : -(x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; ring
            rw [hneg]
            exact ofReal_nonneg_mem_sectorPlus hα₀.le (by linarith)
        have hx_sec : (x : ℂ) ∈ poschlTellerSectorDomain α :=
          doubleSector_subset_poschlTellerSectorDomain hα₀ hαπ hx_ds
        have hB₀_nonneg : 0 ≤ B₀ t x * ‖z‖ := mul_nonneg (hB₀_nn t ht x) (norm_nonneg z)
        have hexp_B₀ : 1 ≤ Real.exp (B₀ t x * ‖z‖) := Real.one_le_exp hB₀_nonneg
        rw [poschlTellerGtilde_def]
        have h0_norm :
            ‖1 / (2 * (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ)))‖ =
              Real.sqrt (1 / (4 * t)) * (1 / Real.sqrt Real.pi) := by
          rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_sqrt_I_mul_pi_eq htp.le,
            hsqrt_a htp, Real.sqrt_mul Real.pi_pos.le]
          field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr htp).ne']
        have h0_le :
            ‖1 / (2 * (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ)))‖ ≤
              Real.sqrt (1 / (4 * t)) * (1 / Real.sqrt Real.pi) * Real.exp (B₀ t x * ‖z‖) := by
          rw [h0_norm]
          exact le_mul_of_one_le_right (by positivity) hexp_B₀
        have hm_le : ∀ m ∈ Finset.Icc 1 l,
            ‖(((m * (l - m).factorial : ℕ) : ℂ) / (2 * (((l + m).factorial : ℕ) : ℂ))) *
                poschlTellerQ l m (x : ℂ) * poschlTellerQ l m z *
                poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))‖ ≤
              Real.sqrt (1 / (4 * t)) *
                (c₀_coeff m * (Aq_m m ^ 2 * Real.exp (((m : ℝ) + Bq_m m) * |x|)) *
                  (2 * Real.sqrt t * Lam_m m t)) *
                Real.exp (B₀ t x * ‖z‖) := by
          intro m hm
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
          have hcoeff_norm :
              ‖(((m * (l - m).factorial : ℕ) : ℂ) / (2 * (((l + m).factorial : ℕ) : ℂ)))‖ =
                c₀_coeff m / 2 := by
            rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
              Complex.norm_natCast]
            dsimp only [c₀_coeff]
            ring
          have hQx : ‖poschlTellerQ l m (x : ℂ)‖ ≤ Aq_m m * Real.exp (Bq_m m * |x|) := by
            simpa [Complex.norm_real, Real.norm_eq_abs] using hQ_bound m (x : ℂ) hx_sec
          have hQz : ‖poschlTellerQ l m z‖ ≤ Aq_m m * Real.exp (Bq_m m * ‖z‖) :=
            hQ_bound m z hz_sec
          have hR_b : ‖poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))‖ ≤
              2 * Lam_m m t * (Real.exp ((m : ℝ) * |x|) * Real.exp ((m : ℝ) * ‖z‖)) := by
            have hb := norm_poschlTellerR_le (by positivity : 0 < (m : ℝ) ^ 2 * t)
              ((m : ℂ) * (z - (x : ℂ)))
            have hsqrt_eq : -Real.sqrt ((m : ℝ) ^ 2 * t) / Real.sqrt 2 =
                -(m : ℝ) * Real.sqrt t / Real.sqrt 2 := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg m)]
              ring
            rw [hsqrt_eq] at hb
            have hre_le : |((m : ℂ) * (z - (x : ℂ))).re| ≤ (m : ℝ) * |x| + (m : ℝ) * ‖z‖ := by
              calc
                |((m : ℂ) * (z - (x : ℂ))).re| ≤ ‖(m : ℂ) * (z - (x : ℂ))‖ :=
                  Complex.abs_re_le_norm _
                _ = (m : ℝ) * ‖z - (x : ℂ)‖ := by rw [norm_mul, Complex.norm_natCast]
                _ ≤ (m : ℝ) * (‖z‖ + |x|) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
                  calc
                    ‖z - (x : ℂ)‖ ≤ ‖z‖ + ‖(x : ℂ)‖ := norm_sub_le _ _
                    _ = ‖z‖ + |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
                _ = (m : ℝ) * |x| + (m : ℝ) * ‖z‖ := by ring
            have hLam_nonneg : 0 ≤ 2 * Lam_m m t := mul_nonneg zero_le_two (hLam_nn m t)
            refine hb.trans (mul_le_mul_of_nonneg_left ?_ hLam_nonneg)
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr hre_le
          have hB_le : (m : ℝ) + Bq_m m ≤ B₀ t x := by
            dsimp only [B₀, B₀_ext]
            exact Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) + Bq_m k)
              (fun k _ => add_nonneg (Nat.cast_nonneg k) (hBq_nn k)) hm
          have hexp_B : Real.exp (((m : ℝ) + Bq_m m) * ‖z‖) ≤ Real.exp (B₀ t x * ‖z‖) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB_le (norm_nonneg z))
          have hcancel : Real.sqrt (1 / (4 * t)) * (2 * Real.sqrt t * Lam_m m t) =
              Lam_m m t := by
            rw [hsqrt_a htp]
            field_simp [(Real.sqrt_pos.mpr htp).ne']
          have := hAq_nn m
          have := hLam_nn m t
          rw [norm_mul, norm_mul, norm_mul, hcoeff_norm]
          calc
            c₀_coeff m / 2 * ‖poschlTellerQ l m (x : ℂ)‖ * ‖poschlTellerQ l m z‖ *
                ‖poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))‖
              ≤ c₀_coeff m / 2 * (Aq_m m * Real.exp (Bq_m m * |x|)) *
                  (Aq_m m * Real.exp (Bq_m m * ‖z‖)) *
                  (2 * Lam_m m t * (Real.exp ((m : ℝ) * |x|) * Real.exp ((m : ℝ) * ‖z‖))) := by
                have h12 : c₀_coeff m / 2 * ‖poschlTellerQ l m (x : ℂ)‖ ≤
                    c₀_coeff m / 2 * (Aq_m m * Real.exp (Bq_m m * |x|)) :=
                  mul_le_mul_of_nonneg_left hQx (by dsimp only [c₀_coeff]; positivity)
                have h123 : c₀_coeff m / 2 * ‖poschlTellerQ l m (x : ℂ)‖ *
                    ‖poschlTellerQ l m z‖ ≤
                    c₀_coeff m / 2 * (Aq_m m * Real.exp (Bq_m m * |x|)) *
                      (Aq_m m * Real.exp (Bq_m m * ‖z‖)) :=
                  mul_le_mul h12 hQz (norm_nonneg _) (by dsimp only [c₀_coeff]; positivity)
                exact mul_le_mul h123 hR_b (norm_nonneg _) (by dsimp only [c₀_coeff]; positivity)
            _ = c₀_coeff m *
                  (Aq_m m ^ 2 * (Real.exp ((m : ℝ) * |x|) * Real.exp (Bq_m m * |x|))) *
                  Lam_m m t * (Real.exp ((m : ℝ) * ‖z‖) * Real.exp (Bq_m m * ‖z‖)) := by ring
            _ = c₀_coeff m * (Aq_m m ^ 2 * Real.exp (((m : ℝ) + Bq_m m) * |x|)) *
                  Lam_m m t * Real.exp (((m : ℝ) + Bq_m m) * ‖z‖) := by
                rw [← Real.exp_add, ← Real.exp_add]
                have e1 : (m : ℝ) * |x| + Bq_m m * |x| = ((m : ℝ) + Bq_m m) * |x| := by ring
                have e2 : (m : ℝ) * ‖z‖ + Bq_m m * ‖z‖ = ((m : ℝ) + Bq_m m) * ‖z‖ := by ring
                rw [e1, e2]
            _ ≤ c₀_coeff m * (Aq_m m ^ 2 * Real.exp (((m : ℝ) + Bq_m m) * |x|)) *
                  Lam_m m t * Real.exp (B₀ t x * ‖z‖) :=
                mul_le_mul_of_nonneg_left hexp_B (by dsimp only [c₀_coeff]; positivity)
            _ = Real.sqrt (1 / (4 * t)) *
                  (c₀_coeff m * (Aq_m m ^ 2 * Real.exp (((m : ℝ) + Bq_m m) * |x|)) *
                    (2 * Real.sqrt t * Lam_m m t)) *
                  Real.exp (B₀ t x * ‖z‖) := by
                linear_combination -((c₀_coeff m *
                  (Aq_m m ^ 2 * Real.exp (((m : ℝ) + Bq_m m) * |x|))) *
                  Real.exp (B₀ t x * ‖z‖)) * hcancel
        calc
          ‖1 / (2 * (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ))) +
              ∑ m ∈ Finset.Icc 1 l,
                (((m * (l - m).factorial : ℕ) : ℂ) / (2 * (((l + m).factorial : ℕ) : ℂ))) *
                  poschlTellerQ l m (x : ℂ) * poschlTellerQ l m z *
                  poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))‖
            ≤ ‖1 / (2 * (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ)))‖ +
                ∑ m ∈ Finset.Icc 1 l,
                  ‖(((m * (l - m).factorial : ℕ) : ℂ) / (2 * (((l + m).factorial : ℕ) : ℂ))) *
                    poschlTellerQ l m (x : ℂ) * poschlTellerQ l m z *
                    poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))‖ :=
              (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
          _ ≤ Real.sqrt (1 / (4 * t)) * (1 / Real.sqrt Real.pi) * Real.exp (B₀ t x * ‖z‖) +
                ∑ m ∈ Finset.Icc 1 l,
                  Real.sqrt (1 / (4 * t)) *
                    (c₀_coeff m * (Aq_m m ^ 2 * Real.exp (((m : ℝ) + Bq_m m) * |x|)) *
                      (2 * Real.sqrt t * Lam_m m t)) *
                    Real.exp (B₀ t x * ‖z‖) :=
              add_le_add h0_le (Finset.sum_le_sum hm_le)
          _ = A₀ t x * Real.exp (B₀ t x * ‖z‖) := by
              dsimp only [A₀, A₀_ext]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
              ring
      A₀_ext := A₀_ext
      B₀_ext := B₀_ext
      hA₀_cont := by
        apply Continuous.continuousOn
        rw [continuous_iff_continuousAt]
        intro p
        dsimp only [A₀_ext]
        refine tendsto_const_nhds.add (tendsto_finset_sum_local _ fun m _ => ?_)
        have hLam_c : Continuous (Lam_m m) := continuous_lambda_real.comp (by fun_prop)
        have h1 : Continuous (fun q : ℝ × ℝ =>
            c₀_coeff m * (Aq_m m ^ 2 * Real.exp (((m : ℝ) + Bq_m m) * |q.2|))) := by
          fun_prop
        have h2 : Continuous (fun q : ℝ × ℝ => 2 * Real.sqrt q.1 * Lam_m m q.1) :=
          (continuous_const.mul (Real.continuous_sqrt.comp continuous_fst)).mul
            (hLam_c.comp continuous_fst)
        exact (h1.mul h2).continuousAt
      hB₀_cont := continuous_const.continuousOn
      hA₀_eq := fun t ht x => by
        have htp : 0 < t := ht_pos t ht
        dsimp only [A₀]
        exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
      hB₀_eq := fun _ _ _ => rfl
      hinit := fun x z _ => by
        have hsum_lim : Tendsto
            (fun t : ℝ => ∑ m ∈ Finset.Icc 1 l,
              (w_coeff_C m * poschlTellerQ l m (x : ℂ) * poschlTellerQ l m z *
                poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))) /
              ((Real.sqrt (1 / (4 * t)) : ℝ) : ℂ))
            (𝓝[>] 0) (𝓝 0) := by
          rw [show (0 : ℂ) = ∑ _m ∈ Finset.Icc 1 l, (0 : ℂ) by simp]
          refine tendsto_finset_sum_local _ fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
          let C_m : ℂ := w_coeff_C m * poschlTellerQ l m (x : ℂ) * poschlTellerQ l m z
          let w_m : ℂ := (m : ℂ) * (z - (x : ℂ))
          let ub : ℝ → ℝ := fun t => (‖C_m‖ * (4 * Real.exp |w_m.re|)) * (Lam_m m t * Real.sqrt t)
          have hub_lim : Tendsto ub (𝓝[>] 0) (𝓝 0) := by
            have hLam_c : Continuous (Lam_m m) := continuous_lambda_real.comp (by fun_prop)
            have hprod : Continuous (fun t : ℝ => Lam_m m t * Real.sqrt t) :=
              hLam_c.mul Real.continuous_sqrt
            have h0 : Lam_m m 0 * Real.sqrt 0 = 0 := by simp
            have h1 : Tendsto (fun t : ℝ => Lam_m m t * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
              have hc : Tendsto (fun t : ℝ => Lam_m m t * Real.sqrt t) (𝓝 0) (𝓝 0) := by
                simpa [h0] using (hprod.continuousAt (x := 0)).tendsto
              exact hc.mono_left nhdsWithin_le_nhds
            simpa [ub] using h1.const_mul (‖C_m‖ * (4 * Real.exp |w_m.re|))
          refine squeeze_zero_norm' ?_ hub_lim
          filter_upwards [self_mem_nhdsWithin] with t ht
          have htp : 0 < t := ht
          have hterm_eq :
              (w_coeff_C m * poschlTellerQ l m (x : ℂ) * poschlTellerQ l m z *
                  poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))) /
                ((Real.sqrt (1 / (4 * t)) : ℝ) : ℂ) =
              C_m * poschlTellerR ((m : ℝ) ^ 2 * t) w_m * (2 * (Real.sqrt t : ℂ)) := by
            rw [hsqrt_a htp]
            dsimp only [C_m, w_m]
            push_cast
            field_simp [(Real.sqrt_pos.mpr htp).ne']
          have h2t : ‖(2 : ℂ) * (Real.sqrt t : ℂ)‖ = 2 * Real.sqrt t := by
            simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t)]
          rw [hterm_eq, norm_mul, norm_mul, h2t]
          have hb := norm_poschlTellerR_le (by positivity : 0 < (m : ℝ) ^ 2 * t) w_m
          have hsqrt_eq : -Real.sqrt ((m : ℝ) ^ 2 * t) / Real.sqrt 2 =
              -(m : ℝ) * Real.sqrt t / Real.sqrt 2 := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg m)]
            ring
          rw [hsqrt_eq] at hb
          dsimp only [ub, Lam_m]
          calc
            ‖C_m‖ * ‖poschlTellerR ((m : ℝ) ^ 2 * t) w_m‖ * (2 * Real.sqrt t)
              ≤ ‖C_m‖ * (2 * (Real.exp ((-(m : ℝ) * Real.sqrt t / Real.sqrt 2) ^ 2) *
                  TauCeti.Real.erfc (-(m : ℝ) * Real.sqrt t / Real.sqrt 2)) *
                  Real.exp |w_m.re|) * (2 * Real.sqrt t) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) (by positivity)
            _ = ‖C_m‖ * (4 * Real.exp |w_m.re|) *
                  (Real.exp ((-(m : ℝ) * Real.sqrt t / Real.sqrt 2) ^ 2) *
                    TauCeti.Real.erfc (-(m : ℝ) * Real.sqrt t / Real.sqrt 2) * Real.sqrt t) := by
                ring
        have hev :
            (fun t => poschlTellerGtilde l t x z / ((Real.sqrt (1 / (4 * t)) : ℝ) : ℂ)) =ᶠ[𝓝[>] 0]
            fun t => 1 / Complex.sqrt (Complex.I * Real.pi) +
              ∑ m ∈ Finset.Icc 1 l,
                (w_coeff_C m * poschlTellerQ l m (x : ℂ) * poschlTellerQ l m z *
                  poschlTellerR ((m : ℝ) ^ 2 * t) ((m : ℂ) * (z - (x : ℂ)))) /
                ((Real.sqrt (1 / (4 * t)) : ℝ) : ℂ) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have htp : 0 < t := ht
          rw [poschlTellerGtilde_def, add_div, Finset.sum_div]
          congr 1
          rw [sqrt_I_mul_pi_eq htp.le, hsqrt_a htp]
          have hpi_ne : Complex.sqrt (Complex.I * Real.pi) ≠ 0 := by
            have hpi_eq : Complex.sqrt (Complex.I * (Real.pi : ℂ)) =
                Complex.sqrt Complex.I * (Real.sqrt Real.pi : ℂ) :=
              sqrt_I_mul_ofReal_right Real.pi_pos.le
            rw [hpi_eq]
            exact mul_ne_zero sqrt_I_ne_zero
              (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
          push_cast
          field_simp [hpi_ne, (Real.sqrt_pos.mpr htp).ne']
        refine Tendsto.congr' hev.symm ?_
        simpa using tendsto_const_nhds.add hsum_lim
      A₁ := A₁
      B₁ := B₁
      hA₁_nn := fun t ht x => by
        have htp : 0 < t := ht_pos t ht
        dsimp only [A₁]
        have h0 : 0 ≤ 1 / (4 * t * Real.sqrt (Real.pi * t)) := by positivity
        have hsum : 0 ≤ ∑ m ∈ S_idx, w_coeff_R m.1 * A_m m t x :=
          Finset.sum_nonneg fun m _ =>
            mul_nonneg (by dsimp only [w_coeff_R]; positivity) (hAm_nn m t ht x)
        linarith
      hA₁_loc := hA₁_cont.locallyIntegrableOn
        ((isOpen_timeInterval ⊤).prod isOpen_univ).measurableSet
      hA₁_slice_t := fun x =>
        (hA₁_cont.comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
          fun _ ht => ⟨ht, mem_univ _⟩).locallyIntegrableOn (isOpen_timeInterval ⊤).measurableSet
      hA₁_slice_x := fun t ht =>
        (hA₁_cont.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
          fun _ _ => ⟨ht, mem_univ _⟩).locallyIntegrableOn MeasurableSet.univ
      hB₁_nn := hB₁_nn
      hB₁_cont := continuous_const.continuousOn
      hbound_dx := fun t ht x z hz => by
        have hz_sec : z ∈ poschlTellerSectorDomain α :=
          doubleSector_subset_poschlTellerSectorDomain hα₀ hαπ hz
        have hderiv : HasDerivAt (fun y => poschlTellerGtilde l t y z)
            (∑ m ∈ S_idx, w_coeff_C m.1 * Kx_m m t x z) x := by
          have hfn : (fun y : ℝ => poschlTellerGtilde l t y z) =
              fun y : ℝ =>
                1 / (2 * (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ))) +
                ∑ m ∈ S_idx, w_coeff_C m.1 *
                  (poschlTellerQ l m.1 (y : ℂ) * poschlTellerQ l m.1 z *
                    poschlTellerR ((m.1 : ℝ) ^ 2 * t) ((m.1 : ℂ) * (z - (y : ℂ)))) := by
            ext y
            rw [poschlTellerGtilde_def]
            dsimp only [S_idx]
            congr 1
            rw [← Finset.sum_attach (Finset.Icc 1 l)]
            refine Finset.sum_congr rfl fun m _ => ?_
            dsimp only [w_coeff_C]; ring
          rw [hfn]
          exact (HasDerivAt.fun_sum fun m _ =>
            (hKx_d m t ht x z).const_mul (w_coeff_C m.1)).const_add _
        rw [hderiv.deriv]
        have hsum_le : ‖∑ m ∈ S_idx, w_coeff_C m.1 * Kx_m m t x z‖ ≤
            (∑ m ∈ S_idx, w_coeff_R m.1 * A_m m t x) * Real.exp (B₁ t x * ‖z‖) := by
          calc
            ‖∑ m ∈ S_idx, w_coeff_C m.1 * Kx_m m t x z‖
              ≤ ∑ m ∈ S_idx, ‖w_coeff_C m.1 * Kx_m m t x z‖ := norm_sum_le _ _
            _ ≤ ∑ m ∈ S_idx, w_coeff_R m.1 * A_m m t x * Real.exp (B₁ t x * ‖z‖) := by
                refine Finset.sum_le_sum fun m _ => ?_
                have hc : ‖w_coeff_C m.1‖ = w_coeff_R m.1 := by
                  dsimp only [w_coeff_C, w_coeff_R]
                  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
                    Complex.norm_natCast]
                have hB_le : B_m m ≤ B₁ t x := by
                  dsimp only [B₁]
                  exact Finset.single_le_sum (fun k _ => hBm_nn k) (Finset.mem_attach _ m)
                have hexp_le : Real.exp (B_m m * ‖z‖) ≤ Real.exp (B₁ t x * ‖z‖) :=
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB_le (norm_nonneg z))
                rw [norm_mul, hc]
                calc
                  w_coeff_R m.1 * ‖Kx_m m t x z‖
                    ≤ w_coeff_R m.1 * (A_m m t x * Real.exp (B_m m * ‖z‖)) :=
                      mul_le_mul_of_nonneg_left (hK_bound m t ht x z hz_sec).2.1
                        (by dsimp only [w_coeff_R]; positivity)
                  _ ≤ w_coeff_R m.1 * (A_m m t x * Real.exp (B₁ t x * ‖z‖)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hexp_le (hAm_nn m t ht x))
                        (by dsimp only [w_coeff_R]; positivity)
                  _ = w_coeff_R m.1 * A_m m t x * Real.exp (B₁ t x * ‖z‖) := by ring
            _ = (∑ m ∈ S_idx, w_coeff_R m.1 * A_m m t x) * Real.exp (B₁ t x * ‖z‖) := by
                rw [← Finset.sum_mul]
        have htp : 0 < t := ht_pos t ht
        have h0_nn : 0 ≤ 1 / (4 * t * Real.sqrt (Real.pi * t)) := by positivity
        refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
        dsimp only [A₁]
        linarith
      hbound_dxx := fun t ht x z hz => by
        have hz_sec : z ∈ poschlTellerSectorDomain α :=
          doubleSector_subset_poschlTellerSectorDomain hα₀ hαπ hz
        have hderiv1 : ∀ y : ℝ, deriv (fun u => poschlTellerGtilde l t u z) y =
            ∑ m ∈ S_idx, w_coeff_C m.1 * Kx_m m t y z := by
          intro y
          have hd : HasDerivAt (fun u => poschlTellerGtilde l t u z)
              (∑ m ∈ S_idx, w_coeff_C m.1 * Kx_m m t y z) y := by
            have hfn : (fun u : ℝ => poschlTellerGtilde l t u z) =
                fun u : ℝ =>
                  1 / (2 * (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ))) +
                  ∑ m ∈ S_idx, w_coeff_C m.1 *
                    (poschlTellerQ l m.1 (u : ℂ) * poschlTellerQ l m.1 z *
                      poschlTellerR ((m.1 : ℝ) ^ 2 * t) ((m.1 : ℂ) * (z - (u : ℂ)))) := by
              ext u
              rw [poschlTellerGtilde_def]
              dsimp only [S_idx]
              congr 1
              rw [← Finset.sum_attach (Finset.Icc 1 l)]
              refine Finset.sum_congr rfl fun m _ => ?_
              dsimp only [w_coeff_C]; ring
            rw [hfn]
            exact (HasDerivAt.fun_sum fun m _ =>
              (hKx_d m t ht y z).const_mul (w_coeff_C m.1)).const_add _
          exact hd.deriv
        have hderiv2 : HasDerivAt (fun y => deriv (fun u => poschlTellerGtilde l t u z) y)
            (∑ m ∈ S_idx, w_coeff_C m.1 * Kxx_m m t x z) x := by
          rw [funext hderiv1]
          exact HasDerivAt.fun_sum fun m _ => (hKxx_d m t ht x z).const_mul (w_coeff_C m.1)
        change ‖deriv (fun y => deriv (fun u => poschlTellerGtilde l t u z) y) x‖ ≤ _
        rw [hderiv2.deriv]
        have hsum_le : ‖∑ m ∈ S_idx, w_coeff_C m.1 * Kxx_m m t x z‖ ≤
            (∑ m ∈ S_idx, w_coeff_R m.1 * A_m m t x) * Real.exp (B₁ t x * ‖z‖) := by
          calc
            ‖∑ m ∈ S_idx, w_coeff_C m.1 * Kxx_m m t x z‖
              ≤ ∑ m ∈ S_idx, ‖w_coeff_C m.1 * Kxx_m m t x z‖ := norm_sum_le _ _
            _ ≤ ∑ m ∈ S_idx, w_coeff_R m.1 * A_m m t x * Real.exp (B₁ t x * ‖z‖) := by
                refine Finset.sum_le_sum fun m _ => ?_
                have hc : ‖w_coeff_C m.1‖ = w_coeff_R m.1 := by
                  dsimp only [w_coeff_C, w_coeff_R]
                  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
                    Complex.norm_natCast]
                have hB_le : B_m m ≤ B₁ t x := by
                  dsimp only [B₁]
                  exact Finset.single_le_sum (fun k _ => hBm_nn k) (Finset.mem_attach _ m)
                have hexp_le : Real.exp (B_m m * ‖z‖) ≤ Real.exp (B₁ t x * ‖z‖) :=
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB_le (norm_nonneg z))
                rw [norm_mul, hc]
                calc
                  w_coeff_R m.1 * ‖Kxx_m m t x z‖
                    ≤ w_coeff_R m.1 * (A_m m t x * Real.exp (B_m m * ‖z‖)) :=
                      mul_le_mul_of_nonneg_left (hK_bound m t ht x z hz_sec).2.2
                        (by dsimp only [w_coeff_R]; positivity)
                  _ ≤ w_coeff_R m.1 * (A_m m t x * Real.exp (B₁ t x * ‖z‖)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hexp_le (hAm_nn m t ht x))
                        (by dsimp only [w_coeff_R]; positivity)
                  _ = w_coeff_R m.1 * A_m m t x * Real.exp (B₁ t x * ‖z‖) := by ring
            _ = (∑ m ∈ S_idx, w_coeff_R m.1 * A_m m t x) * Real.exp (B₁ t x * ‖z‖) := by
                rw [← Finset.sum_mul]
        have htp : 0 < t := ht_pos t ht
        have h0_nn : 0 ≤ 1 / (4 * t * Real.sqrt (Real.pi * t)) := by positivity
        refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
        dsimp only [A₁]
        linarith
      hbound_dt := fun t ht x z hz => by
        have htp : 0 < t := ht_pos t ht
        have hz_sec : z ∈ poschlTellerSectorDomain α :=
          doubleSector_subset_poschlTellerSectorDomain hα₀ hαπ hz
        let c₀ : ℝ → ℂ := fun τ =>
          1 / (2 * (Complex.sqrt (Complex.I * (τ : ℂ)) * (Real.sqrt Real.pi : ℂ)))
        let c₀' : ℂ := -c₀ t / (2 * (t : ℂ))
        have hc₀_deriv : HasDerivAt c₀ c₀' t := by
          have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htp.ne'
          have hs_ne : Complex.sqrt (Complex.I * (t : ℂ)) ≠ 0 := by
            rw [sqrt_I_mul_ofReal_right htp.le]
            exact mul_ne_zero sqrt_I_ne_zero
              (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr htp).ne')
          have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have hd_den : HasDerivAt
              (fun τ : ℝ => 2 * (Complex.sqrt (Complex.I * (τ : ℂ)) * (Real.sqrt Real.pi : ℂ)))
              (Complex.sqrt (Complex.I * (t : ℂ)) * (Real.sqrt Real.pi : ℂ) / (t : ℂ)) t := by
            refine (((hasDerivAt_sqrt_I_mul htp).mul_const _).const_mul 2).congr_deriv ?_
            field_simp [ht_ne]
          refine ((hasDerivAt_const t (1 : ℂ)).div hd_den
            (mul_ne_zero two_ne_zero (mul_ne_zero hs_ne hpi_ne))).congr_deriv ?_
          dsimp only [c₀', c₀]
          field_simp [ht_ne, hs_ne, hpi_ne]
          ring
        have hderiv : HasDerivAt (fun s => poschlTellerGtilde l s x z)
            (c₀' + ∑ m ∈ S_idx, w_coeff_C m.1 * Kt_m m t x z) t := by
          have hfn : (fun s => poschlTellerGtilde l s x z) =
              fun s => c₀ s +
                ∑ m ∈ S_idx, w_coeff_C m.1 *
                  (poschlTellerQ l m.1 (x : ℂ) * poschlTellerQ l m.1 z *
                    poschlTellerR ((m.1 : ℝ) ^ 2 * s) ((m.1 : ℂ) * (z - (x : ℂ)))) := by
            ext s
            rw [poschlTellerGtilde_def]
            dsimp only [c₀, S_idx]
            congr 1
            rw [← Finset.sum_attach (Finset.Icc 1 l)]
            refine Finset.sum_congr rfl fun m _ => ?_
            dsimp only [w_coeff_C]; ring
          rw [hfn]
          exact hc₀_deriv.add (HasDerivAt.fun_sum fun m _ =>
            (hKt_d m t ht x z).const_mul (w_coeff_C m.1))
        rw [hderiv.deriv]
        have hc₀'_le : ‖c₀'‖ ≤
            (1 / (4 * t * Real.sqrt (Real.pi * t))) * Real.exp (B₁ t x * ‖z‖) := by
          have hc₀'_norm : ‖c₀'‖ = 1 / (4 * t * Real.sqrt (Real.pi * t)) := by
            dsimp only [c₀', c₀]
            rw [norm_div, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
              norm_sqrt_I_mul_pi_eq htp.le, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg htp.le]
            ring
          rw [hc₀'_norm]
          exact le_mul_of_one_le_right (by positivity)
            (Real.one_le_exp (mul_nonneg (hB₁_nn t ht x) (norm_nonneg z)))
        have hsum_le : ‖∑ m ∈ S_idx, w_coeff_C m.1 * Kt_m m t x z‖ ≤
            (∑ m ∈ S_idx, w_coeff_R m.1 * A_m m t x) * Real.exp (B₁ t x * ‖z‖) := by
          calc
            ‖∑ m ∈ S_idx, w_coeff_C m.1 * Kt_m m t x z‖
              ≤ ∑ m ∈ S_idx, ‖w_coeff_C m.1 * Kt_m m t x z‖ := norm_sum_le _ _
            _ ≤ ∑ m ∈ S_idx, w_coeff_R m.1 * A_m m t x * Real.exp (B₁ t x * ‖z‖) := by
                refine Finset.sum_le_sum fun m _ => ?_
                have hc : ‖w_coeff_C m.1‖ = w_coeff_R m.1 := by
                  dsimp only [w_coeff_C, w_coeff_R]
                  rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat,
                    Complex.norm_natCast]
                have hB_le : B_m m ≤ B₁ t x := by
                  dsimp only [B₁]
                  exact Finset.single_le_sum (fun k _ => hBm_nn k) (Finset.mem_attach _ m)
                have hexp_le : Real.exp (B_m m * ‖z‖) ≤ Real.exp (B₁ t x * ‖z‖) :=
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB_le (norm_nonneg z))
                rw [norm_mul, hc]
                calc
                  w_coeff_R m.1 * ‖Kt_m m t x z‖
                    ≤ w_coeff_R m.1 * (A_m m t x * Real.exp (B_m m * ‖z‖)) :=
                      mul_le_mul_of_nonneg_left (hK_bound m t ht x z hz_sec).1
                        (by dsimp only [w_coeff_R]; positivity)
                  _ ≤ w_coeff_R m.1 * (A_m m t x * Real.exp (B₁ t x * ‖z‖)) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hexp_le (hAm_nn m t ht x))
                        (by dsimp only [w_coeff_R]; positivity)
                  _ = w_coeff_R m.1 * A_m m t x * Real.exp (B₁ t x * ‖z‖) := by ring
            _ = (∑ m ∈ S_idx, w_coeff_R m.1 * A_m m t x) * Real.exp (B₁ t x * ‖z‖) := by
                rw [← Finset.sum_mul]
        calc
          ‖c₀' + ∑ m ∈ S_idx, w_coeff_C m.1 * Kt_m m t x z‖
            ≤ ‖c₀'‖ + ‖∑ m ∈ S_idx, w_coeff_C m.1 * Kt_m m t x z‖ := norm_add_le _ _
          _ ≤ (1 / (4 * t * Real.sqrt (Real.pi * t))) * Real.exp (B₁ t x * ‖z‖) +
                (∑ m ∈ S_idx, w_coeff_R m.1 * A_m m t x) * Real.exp (B₁ t x * ‖z‖) :=
              add_le_add hc₀'_le hsum_le
          _ = A₁ t x * Real.exp (B₁ t x * ‖z‖) := by dsimp only [A₁]; ring }

/-- Holomorphy domain $\Omega$ of `poschlTeller_greensFunctionAssumptions`. -/
theorem poschlTeller_greensFunctionAssumptions_domain (l : ℕ) {α : ℝ}
    (hα₀ : 0 < α) (hαπ : α < Real.pi / 2) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hS : doubleSector α ⊆ Ω) (hΩ_sub : Ω ⊆ poschlTellerSectorDomain α) :
    (poschlTeller_greensFunctionAssumptions l hα₀ hαπ hΩ hS hΩ_sub).Ω = Ω := by
  rfl

end Papers.arxiv_2102_11795
