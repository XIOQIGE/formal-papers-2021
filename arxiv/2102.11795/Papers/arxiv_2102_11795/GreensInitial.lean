module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schrödinger evolution of superoscillations
   and supershifts", arXiv:2102.11795v1, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.GreensEvolution
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Complex.Sqrt

/-!
# Initial-Value Convergence of the Green's Function Wave Function (Step 3 of Theorem 3.4)

This module proves Step 3 of Theorem 3.4 (`satz_Greensfunction`, `Eq_Initial_Psi`,
`main.tex:497, 576-667`), establishing that for every $x \in \mathbb{R}$, the Green's function
wave function satisfies $\lim_{t \to 0^+} \Psi(t, x; F) = F(x)$ unconditionally under
`GreensFunctionAssumptions`.

## Main declarations

* `Papers.«arxiv-2102.11795».waveFunction_tendsto_initial`: Initial-value convergence
  $\lim_{t \to 0^+} \Psi(t, x; F) = F(x)$.

## Source correspondence

* Equation (3.14b) (`main.tex:497, 576-667`): `waveFunction_tendsto_initial`.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology
open scoped Interval

private lemma integrable_exp_neg_quad_add_lin_abs {p : ℝ} (hp : 0 < p) (q : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-p * y ^ 2 + q * |y|)) := by
  have hint := integrable_exp_neg_mul_sq hp
  have hshift_pos := (hint.comp_sub_right (q / (2 * p))).const_mul (Real.exp (q ^ 2 / (4 * p)))
  have hshift_neg := (hint.comp_sub_right (-q / (2 * p))).const_mul (Real.exp (q ^ 2 / (4 * p)))
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine hshift_neg.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Iic
    dsimp only [Function.comp_def]
    rw [abs_of_nonpos hy, ← Real.exp_add]
    congr 1; field_simp [hp.ne']; ring
  · refine hshift_pos.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only [Function.comp_def]
    rw [abs_of_nonneg hy.le, ← Real.exp_add]
    congr 1; field_simp [hp.ne']; ring

private lemma re_I_mul_ray_sub_real_sq (a x α y : ℝ) :
    (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ)) - (x : ℂ)) ^ 2).re =
      -a * Real.sin (2 * α) * y ^ 2 + 2 * a * x * Real.sin α * y := by
  rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [sq, mul_re, sub_re, add_re, ofReal_re, ofReal_im, I_re, I_im,
    mul_im, sub_im, add_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
  rw [Real.sin_two_mul]
  ring

/-- **Step 3 of Theorem 3.4** (`Eq_Initial_Psi`, `main.tex:497, 576-667`):
For every $x \in \mathbb{R}$, $\lim_{t \to 0^+} \Psi(t, x; F) = F(x)$. -/
theorem waveFunction_tendsto_initial {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) (x : ℝ) :
    Tendsto (fun t : ℝ => waveFunction G (fun y : ℝ => F y) t x) (𝓝[>] 0) (𝓝 (F x)) := by
  have herf_cont : Continuous Complex.erf :=
    (fun z => (Complex.hasDerivAt_erf z).differentiableAt) |> Differentiable.continuous
  have hT_pos : (0 : EReal) < T := hG.hT
  obtain ⟨t₁, ht₁_pos, ht₁_T⟩ : ∃ t₁ : ℝ, 0 < t₁ ∧ (t₁ : EReal) < T := by
    cases T using EReal.rec with
    | bot => exact False.elim (not_lt_of_ge bot_le hT_pos)
    | coe r =>
      have hr : 0 < r := EReal.coe_lt_coe_iff.mp hT_pos
      exact ⟨r / 2, by positivity, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top 1⟩
  let y₁ : ℝ := min (-1) (x - 1)
  let y₂ : ℝ := max 1 (x + 1)
  have hy₁_neg : y₁ < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hy₁_lt_x : y₁ < x := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hy₂_pos : 0 < y₂ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hx_lt_y₂ : x < y₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hy₁_lt_y₂ : y₁ < y₂ := hy₁_lt_x.trans hx_lt_y₂
  have hIcc_A₀ : ContinuousOn (fun t : ℝ => hG.A₀_ext t x) (Icc 0 t₁) := by
    have hsub : (fun t : ℝ => (t, x)) '' Icc 0 t₁ ⊆ timeIntervalZero T ×ˢ univ := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨EReal.coe_nonneg.mpr ht.1,
        lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) ht₁_T⟩, mem_univ _⟩
    exact hG.hA₀_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hsub ⟨t, ht, rfl⟩)
  have hIcc_B₀ : ContinuousOn (fun t : ℝ => hG.B₀_ext t x) (Icc 0 t₁) := by
    have hsub : (fun t : ℝ => (t, x)) '' Icc 0 t₁ ⊆ timeIntervalZero T ×ˢ univ := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨⟨EReal.coe_nonneg.mpr ht.1,
        lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) ht₁_T⟩, mem_univ _⟩
    exact hG.hB₀_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hsub ⟨t, ht, rfl⟩)
  obtain ⟨t_A, _, ht_A⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁_pos.le) hIcc_A₀
  obtain ⟨t_B, _, ht_B⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁_pos.le) hIcc_B₀
  let A₀_max : ℝ := max 0 (hG.A₀_ext t_A x)
  let B₀_max : ℝ := max 0 (hG.B₀_ext t_B x)
  have hA₀_bd : ∀ t ∈ Ioc 0 t₁, hG.A₀ t x / Real.sqrt (hG.a t) ≤ A₀_max := by
    intro t ht
    have ht_T : t ∈ timeInterval T :=
      ⟨EReal.coe_pos.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) ht₁_T⟩
    rw [hG.hA₀_eq t ht_T x]
    exact (ht_A ⟨ht.1.le, ht.2⟩).trans (le_max_right _ _)
  have hB₀_bd : ∀ t ∈ Ioc 0 t₁, hG.B₀ t x ≤ B₀_max := by
    intro t ht
    have ht_T : t ∈ timeInterval T :=
      ⟨EReal.coe_pos.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) ht₁_T⟩
    rw [hG.hB₀_eq t ht_T x]
    exact (ht_B ⟨ht.1.le, ht.2⟩).trans (le_max_right _ _)
  have hsinα_pos : 0 < Real.sin hG.α :=
    Real.sin_pos_of_pos_of_lt_pi hG.hα₀ (by linarith [hG.hαπ, Real.pi_pos])
  have hsin2α_pos : 0 < Real.sin (2 * hG.α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hG.hα₀]) (by linarith [hG.hαπ])
  -- Tail 2: Ψ₂(t, x) → 0 as t → 0⁺
  let Ψ₂ : ℝ → ℂ := fun t => Complex.exp (Complex.I * hG.α) * ∫ u in Ioi (0 : ℝ),
    G t x ((u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ)) *
      F ((u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ))
  have hΨ₂_lim : Tendsto Ψ₂ (𝓝[>] 0) (𝓝 0) := by
    let p_c : ℝ := Real.sin (2 * hG.α)
    have hp_c : 0 < p_c := hsin2α_pos
    let M₂ : ℝ := A * A₀_max * Real.exp ((B + B₀_max) * y₂) *
      (Real.sqrt Real.pi / (2 * Real.sqrt p_c))
    have hM₂_nn : 0 ≤ M₂ := by positivity
    let ξ₂ : ℝ → ℝ := fun t =>
      (2 * hG.a t * (y₂ - x) * Real.sin hG.α - (B + B₀_max)) /
        (2 * Real.sqrt (hG.a t * p_c))
    have hξ₂_lim : Tendsto ξ₂ (𝓝[>] 0) atTop := by
      have ha_pos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < hG.a t := by
        filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht
        exact hG.ha_pos t ⟨EReal.coe_pos.mpr ht.1,
          lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2.le) ht₁_T⟩
      have hlead : Tendsto (fun t : ℝ =>
          ((y₂ - x) * Real.sin hG.α / Real.sqrt p_c) * Real.sqrt (hG.a t)) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop (by positivity)
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hG.ha_lim |>.congr
            fun t => (Real.sqrt_eq_rpow (hG.a t)).symm)
      have htail : Tendsto (fun t : ℝ =>
          ((B + B₀_max) / (2 * Real.sqrt p_c)) * (Real.sqrt (hG.a t))⁻¹) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => (Real.sqrt (hG.a t))⁻¹) (𝓝[>] 0) (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hG.ha_lim |>.congr
              fun t => (Real.sqrt_eq_rpow (hG.a t)).symm)
        simpa using h1.const_mul ((B + B₀_max) / (2 * Real.sqrt p_c))
      refine (hlead.atTop_add htail.neg).congr' ?_
      filter_upwards [ha_pos_ev] with t ha
      dsimp only [ξ₂, Pi.neg_apply]
      rw [Real.sqrt_mul ha.le]
      field_simp [Real.sqrt_pos.mpr ha, Real.sqrt_pos.mpr hp_c]
      rw [Real.sq_sqrt ha.le]
      ring
    have herfc_lim :
        Tendsto (fun t : ℝ => M₂ * ‖erfcModified ((ξ₂ t : ℝ) : ℂ)‖) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => ‖erfcModified ((ξ₂ t : ℝ) : ℂ)‖) (𝓝[>] 0) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_erfcModified_atTop.comp hξ₂_lim)
      simpa using h1.const_mul M₂
    refine squeeze_zero_norm' ?_ herfc_lim
    filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht
    have ht_T : t ∈ timeInterval T :=
      ⟨EReal.coe_pos.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2.le) ht₁_T⟩
    have ha_pos := hG.ha_pos t ht_T
    have hA₀_nn := hG.hA₀_nn t ht_T x
    have hexp_α_norm : ‖Complex.exp (Complex.I * (hG.α : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    dsimp only [Ψ₂]
    rw [norm_mul, hexp_α_norm, one_mul]
    let p_t : ℝ := hG.a t * p_c
    let q_t : ℝ := B + B₀_max - 2 * hG.a t * (y₂ - x) * Real.sin hG.α
    have hp_t : 0 < p_t := mul_pos ha_pos hp_c
    have hint_dom : IntegrableOn (fun u : ℝ =>
        A * hG.A₀ t x * Real.exp ((B + B₀_max) * y₂) * Real.exp (-p_t * u ^ 2 + q_t * u))
        (Ioi 0) := by
      have h1 := integrable_exp_neg_quad_add_lin_abs hp_t |q_t|
      refine ((h1.const_mul (A * hG.A₀ t x * Real.exp ((B + B₀_max) * y₂))).integrableOn).mono'
        (by fun_prop) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun u (hu : 0 < u) => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [abs_of_pos hu]
      nlinarith [le_abs_self q_t]
    have hnorm_le : ‖∫ u in Ioi (0 : ℝ),
        G t x ((u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ)) *
          F ((u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ))‖ ≤
        ∫ u in Ioi (0 : ℝ),
          A * hG.A₀ t x * Real.exp ((B + B₀_max) * y₂) * Real.exp (-p_t * u ^ 2 + q_t * u) := by
      refine norm_integral_le_of_norm_le hint_dom ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun u (hu : 0 < u) => ?_
      have hsec : (u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ) ∈ sectorPlus hG.α := by
        rw [add_comm]
        exact add_sectorPlus_mem_sectorPlus hG.hα₀.le hG.hαπ hy₂_pos.le
          (mul_cexp_mem_sectorPlus hu.le hG.hα₀.le le_rfl (by linarith [hG.hαπ, Real.pi_pos]))
      have hzΩ : (u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ) ∈ hG.Ω :=
        hG.hS (sectorPlus_subset_doubleSector hG.α hsec)
      rw [hG.hdecomp t ht_T x _ hzΩ, norm_mul, norm_mul, Complex.norm_exp]
      have hre : (Complex.I * (hG.a t : ℂ) *
          ((u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ) - (x : ℂ)) ^ 2).re =
          -hG.a t * Real.sin (2 * hG.α) * u ^ 2 - 2 * hG.a t * (y₂ - x) * Real.sin hG.α * u := by
        have hsub : (u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ) - (x : ℂ) =
            (u : ℂ) * Complex.exp (Complex.I * hG.α) - ((x - y₂ : ℝ) : ℂ) := by push_cast; ring
        rw [hsub, re_I_mul_ray_sub_real_sq]
        ring
      rw [hre]
      have hznorm : ‖(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ)‖ ≤ u + y₂ := by
        calc
          ‖(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ)‖
            ≤ ‖(u : ℂ) * Complex.exp (Complex.I * hG.α)‖ + ‖(y₂ : ℂ)‖ := norm_add_le _ _
          _ = u + y₂ := by
              rw [norm_mul, mul_comm Complex.I (hG.α : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one,
                Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hu.le,
                Real.norm_of_nonneg hy₂_pos.le]
      have hB₀ := hB₀_bd t ⟨ht.1, ht.2.le⟩
      have hG_bd : ‖hG.Gtilde t x ((u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ))‖ ≤
          hG.A₀ t x * Real.exp (B₀_max * (u + y₂)) :=
        (hG.hbound₀ t ht_T x _ hzΩ).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            ((mul_le_mul_of_nonneg_left (hznorm.trans (by linarith)) (hG.hB₀_nn t ht_T x)).trans
              (mul_le_mul_of_nonneg_right hB₀ (by linarith)))) (hG.hA₀_nn t ht_T x))
      have hF_bd : ‖F ((u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ))‖ ≤
          A * Real.exp (B * (u + y₂)) :=
        (hbound _ hzΩ).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hznorm hB)) hA)
      calc
        Real.exp (-hG.a t * Real.sin (2 * hG.α) * u ^ 2 -
            2 * hG.a t * (y₂ - x) * Real.sin hG.α * u) *
            ‖hG.Gtilde t x ((u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ))‖ *
            ‖F ((u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ))‖
          ≤ Real.exp (-hG.a t * Real.sin (2 * hG.α) * u ^ 2 -
              2 * hG.a t * (y₂ - x) * Real.sin hG.α * u) *
              (hG.A₀ t x * Real.exp (B₀_max * (u + y₂))) *
              (A * Real.exp (B * (u + y₂))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hG_bd (Real.exp_nonneg _)) hF_bd
              (norm_nonneg _) (by positivity)
        _ = A * hG.A₀ t x * Real.exp ((B + B₀_max) * y₂) *
              Real.exp (-p_t * u ^ 2 + q_t * u) := by
            dsimp only [p_t, q_t, p_c]
            rw [mul_add, mul_add, Real.exp_add, Real.exp_add]
            calc
              Real.exp (-hG.a t * Real.sin (2 * hG.α) * u ^ 2 -
                    2 * hG.a t * (y₂ - x) * Real.sin hG.α * u) *
                  (hG.A₀ t x * (Real.exp (B₀_max * u) * Real.exp (B₀_max * y₂))) *
                  (A * (Real.exp (B * u) * Real.exp (B * y₂)))
                = A * hG.A₀ t x * (Real.exp (B * y₂) * Real.exp (B₀_max * y₂)) *
                    (Real.exp (-hG.a t * Real.sin (2 * hG.α) * u ^ 2 -
                      2 * hG.a t * (y₂ - x) * Real.sin hG.α * u) *
                      Real.exp (B * u) * Real.exp (B₀_max * u)) := by ring
              _ = A * hG.A₀ t x * Real.exp ((B + B₀_max) * y₂) *
                    Real.exp (-(hG.a t * Real.sin (2 * hG.α)) * u ^ 2 +
                      (B + B₀_max - 2 * hG.a t * (y₂ - x) * Real.sin hG.α) * u) := by
                  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                  have e1 : B * y₂ + B₀_max * y₂ = (B + B₀_max) * y₂ := by ring
                  have e2 : -hG.a t * Real.sin (2 * hG.α) * u ^ 2 -
                      2 * hG.a t * (y₂ - x) * Real.sin hG.α * u + B * u + B₀_max * u =
                      -(hG.a t * Real.sin (2 * hG.α)) * u ^ 2 +
                        (B + B₀_max - 2 * hG.a t * (y₂ - x) * Real.sin hG.α) * u := by ring
                  rw [e1, e2]
    have herfc_eq := integral_exp_neg_quad_add_lin hp_t q_t
    have hint_val : (∫ u in Ioi (0 : ℝ), Real.exp (-p_t * u ^ 2 + q_t * u)) =
        (Real.sqrt Real.pi / (2 * Real.sqrt p_t)) *
          (erfcModified ((ξ₂ t : ℝ) : ℂ)).re := by
      have hfactor_cast : (Real.sqrt Real.pi / (2 * Real.sqrt p_t) : ℂ) =
          ((Real.sqrt Real.pi / (2 * Real.sqrt p_t) : ℝ) : ℂ) := by push_cast; rfl
      have hre_eq := congr_arg Complex.re herfc_eq
      have hq_eq : -q_t / (2 * Real.sqrt p_t) = ξ₂ t := by
        dsimp only [q_t, p_t, ξ₂]; ring
      rw [hfactor_cast, hq_eq, Complex.ofReal_re, Complex.re_ofReal_mul] at hre_eq
      exact hre_eq
    rw [integral_const_mul, hint_val] at hnorm_le
    refine hnorm_le.trans ?_
    have hA₀ := hA₀_bd t ⟨ht.1, ht.2.le⟩
    have hscale_A₀ : A * hG.A₀ t x * Real.exp ((B + B₀_max) * y₂) *
        (Real.sqrt Real.pi / (2 * Real.sqrt p_t)) ≤ M₂ := by
      have heq : A * hG.A₀ t x * Real.exp ((B + B₀_max) * y₂) *
          (Real.sqrt Real.pi / (2 * Real.sqrt p_t)) =
          A * (hG.A₀ t x / Real.sqrt (hG.a t)) * Real.exp ((B + B₀_max) * y₂) *
            (Real.sqrt Real.pi / (2 * Real.sqrt p_c)) := by
        dsimp only [p_t]
        rw [Real.sqrt_mul ha_pos.le]
        field_simp [Real.sqrt_pos.mpr ha_pos, Real.sqrt_pos.mpr hp_c]
      rw [heq]
      dsimp only [M₂]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA₀ hA) (Real.exp_nonneg _))
        (by positivity)
    calc
      A * hG.A₀ t x * Real.exp ((B + B₀_max) * y₂) *
          ((Real.sqrt Real.pi / (2 * Real.sqrt p_t)) * (erfcModified ((ξ₂ t : ℝ) : ℂ)).re)
        = (A * hG.A₀ t x * Real.exp ((B + B₀_max) * y₂) *
            (Real.sqrt Real.pi / (2 * Real.sqrt p_t))) * (erfcModified ((ξ₂ t : ℝ) : ℂ)).re := by
          ring
      _ ≤ M₂ * ‖erfcModified ((ξ₂ t : ℝ) : ℂ)‖ :=
          mul_le_mul hscale_A₀ (Complex.re_le_norm _)
            (by
              rw [erfcModified_ofReal, Complex.ofReal_re]
              exact mul_nonneg (Real.exp_nonneg _) (TauCeti.Real.erfc_pos _).le)
            hM₂_nn
  -- Tail 1: Ψ₁(t, x) → 0 as t → 0⁺
  let Ψ₁ : ℝ → ℂ := fun t => Complex.exp (Complex.I * hG.α) * ∫ u in Ioi (0 : ℝ),
    G t x (-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ)) *
      F (-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ))
  have hΨ₁_lim : Tendsto Ψ₁ (𝓝[>] 0) (𝓝 0) := by
    let p_c : ℝ := Real.sin (2 * hG.α)
    have hp_c : 0 < p_c := hsin2α_pos
    let M₁ : ℝ := A * A₀_max * Real.exp ((B + B₀_max) * (-y₁)) *
      (Real.sqrt Real.pi / (2 * Real.sqrt p_c))
    have hM₁_nn : 0 ≤ M₁ := by positivity
    let ξ₁ : ℝ → ℝ := fun t =>
      (2 * hG.a t * (x - y₁) * Real.sin hG.α - (B + B₀_max)) /
        (2 * Real.sqrt (hG.a t * p_c))
    have hξ₁_lim : Tendsto ξ₁ (𝓝[>] 0) atTop := by
      have ha_pos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < hG.a t := by
        filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht
        exact hG.ha_pos t ⟨EReal.coe_pos.mpr ht.1,
          lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2.le) ht₁_T⟩
      have hlead : Tendsto (fun t : ℝ =>
          ((x - y₁) * Real.sin hG.α / Real.sqrt p_c) * Real.sqrt (hG.a t)) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop (by positivity)
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hG.ha_lim |>.congr
            fun t => (Real.sqrt_eq_rpow (hG.a t)).symm)
      have htail : Tendsto (fun t : ℝ =>
          ((B + B₀_max) / (2 * Real.sqrt p_c)) * (Real.sqrt (hG.a t))⁻¹) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => (Real.sqrt (hG.a t))⁻¹) (𝓝[>] 0) (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hG.ha_lim |>.congr
              fun t => (Real.sqrt_eq_rpow (hG.a t)).symm)
        simpa using h1.const_mul ((B + B₀_max) / (2 * Real.sqrt p_c))
      refine (hlead.atTop_add htail.neg).congr' ?_
      filter_upwards [ha_pos_ev] with t ha
      dsimp only [ξ₁, Pi.neg_apply]
      rw [Real.sqrt_mul ha.le]
      field_simp [Real.sqrt_pos.mpr ha, Real.sqrt_pos.mpr hp_c]
      rw [Real.sq_sqrt ha.le]
      ring
    have herfc_lim :
        Tendsto (fun t : ℝ => M₁ * ‖erfcModified ((ξ₁ t : ℝ) : ℂ)‖) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => ‖erfcModified ((ξ₁ t : ℝ) : ℂ)‖) (𝓝[>] 0) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_erfcModified_atTop.comp hξ₁_lim)
      simpa using h1.const_mul M₁
    refine squeeze_zero_norm' ?_ herfc_lim
    filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht
    have ht_T : t ∈ timeInterval T :=
      ⟨EReal.coe_pos.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2.le) ht₁_T⟩
    have ha_pos := hG.ha_pos t ht_T
    have hA₀_nn := hG.hA₀_nn t ht_T x
    have hexp_α_norm : ‖Complex.exp (Complex.I * (hG.α : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    dsimp only [Ψ₁]
    rw [norm_mul, hexp_α_norm, one_mul]
    let p_t : ℝ := hG.a t * p_c
    let q_t : ℝ := B + B₀_max - 2 * hG.a t * (x - y₁) * Real.sin hG.α
    have hp_t : 0 < p_t := mul_pos ha_pos hp_c
    have hint_dom : IntegrableOn (fun u : ℝ =>
        A * hG.A₀ t x * Real.exp ((B + B₀_max) * (-y₁)) * Real.exp (-p_t * u ^ 2 + q_t * u))
        (Ioi 0) := by
      have h1 := integrable_exp_neg_quad_add_lin_abs hp_t |q_t|
      refine ((h1.const_mul (A * hG.A₀ t x * Real.exp ((B + B₀_max) * (-y₁)))).integrableOn).mono'
        (by fun_prop) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun u (hu : 0 < u) => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      rw [abs_of_pos hu]
      nlinarith [le_abs_self q_t]
    have hnorm_le : ‖∫ u in Ioi (0 : ℝ),
        G t x (-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ)) *
          F (-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ))‖ ≤
        ∫ u in Ioi (0 : ℝ),
          A * hG.A₀ t x * Real.exp ((B + B₀_max) * (-y₁)) * Real.exp (-p_t * u ^ 2 + q_t * u) := by
      refine norm_integral_le_of_norm_le hint_dom ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun u (hu : 0 < u) => ?_
      have hsec : -(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ) ∈ doubleSector hG.α := by
        have heq : -(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ) =
            (y₁ : ℂ) - (u : ℂ) * Complex.exp (Complex.I * hG.α) := by ring
        rw [heq]
        exact sub_sectorPlus_mem_doubleSector hG.hα₀.le hG.hαπ hy₁_neg.le
          (mul_cexp_mem_sectorPlus hu.le hG.hα₀.le le_rfl (by linarith [hG.hαπ, Real.pi_pos]))
      have hzΩ : -(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ) ∈ hG.Ω := hG.hS hsec
      rw [hG.hdecomp t ht_T x _ hzΩ, norm_mul, norm_mul, Complex.norm_exp]
      have hre : (Complex.I * (hG.a t : ℂ) *
          (-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ) - (x : ℂ)) ^ 2).re =
          -hG.a t * Real.sin (2 * hG.α) * u ^ 2 - 2 * hG.a t * (x - y₁) * Real.sin hG.α * u := by
        have hsub : (-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ) - (x : ℂ)) ^ 2 =
            ((u : ℂ) * Complex.exp (Complex.I * hG.α) - ((y₁ - x : ℝ) : ℂ)) ^ 2 := by
          push_cast; ring
        rw [hsub, re_I_mul_ray_sub_real_sq]
        ring
      rw [hre]
      have hznorm : ‖-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ)‖ ≤ u + (-y₁) := by
        calc
          ‖-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ)‖
            ≤ ‖-(u : ℂ) * Complex.exp (Complex.I * hG.α)‖ + ‖(y₁ : ℂ)‖ := norm_add_le _ _
          _ = u + (-y₁) := by
              rw [neg_mul, norm_neg, norm_mul, mul_comm Complex.I (hG.α : ℂ),
                Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg hu.le, Real.norm_of_nonpos hy₁_neg.le]
      have hB₀ := hB₀_bd t ⟨ht.1, ht.2.le⟩
      have hG_bd : ‖hG.Gtilde t x (-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ))‖ ≤
          hG.A₀ t x * Real.exp (B₀_max * (u + (-y₁))) :=
        (hG.hbound₀ t ht_T x _ hzΩ).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            ((mul_le_mul_of_nonneg_left (hznorm.trans (by linarith)) (hG.hB₀_nn t ht_T x)).trans
              (mul_le_mul_of_nonneg_right hB₀ (by linarith)))) (hG.hA₀_nn t ht_T x))
      have hF_bd : ‖F (-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ))‖ ≤
          A * Real.exp (B * (u + (-y₁))) :=
        (hbound _ hzΩ).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hznorm hB)) hA)
      calc
        Real.exp (-hG.a t * Real.sin (2 * hG.α) * u ^ 2 -
            2 * hG.a t * (x - y₁) * Real.sin hG.α * u) *
            ‖hG.Gtilde t x (-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ))‖ *
            ‖F (-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ))‖
          ≤ Real.exp (-hG.a t * Real.sin (2 * hG.α) * u ^ 2 -
              2 * hG.a t * (x - y₁) * Real.sin hG.α * u) *
              (hG.A₀ t x * Real.exp (B₀_max * (u + (-y₁)))) *
              (A * Real.exp (B * (u + (-y₁)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hG_bd (Real.exp_nonneg _)) hF_bd
              (norm_nonneg _) (by positivity)
        _ = A * hG.A₀ t x * Real.exp ((B + B₀_max) * (-y₁)) *
              Real.exp (-p_t * u ^ 2 + q_t * u) := by
            dsimp only [p_t, q_t, p_c]
            rw [mul_add, mul_add, Real.exp_add, Real.exp_add]
            calc
              Real.exp (-hG.a t * Real.sin (2 * hG.α) * u ^ 2 -
                    2 * hG.a t * (x - y₁) * Real.sin hG.α * u) *
                  (hG.A₀ t x * (Real.exp (B₀_max * u) * Real.exp (B₀_max * (-y₁)))) *
                  (A * (Real.exp (B * u) * Real.exp (B * (-y₁))))
                = A * hG.A₀ t x * (Real.exp (B * (-y₁)) * Real.exp (B₀_max * (-y₁))) *
                    (Real.exp (-hG.a t * Real.sin (2 * hG.α) * u ^ 2 -
                      2 * hG.a t * (x - y₁) * Real.sin hG.α * u) *
                      Real.exp (B * u) * Real.exp (B₀_max * u)) := by ring
              _ = A * hG.A₀ t x * Real.exp ((B + B₀_max) * (-y₁)) *
                    Real.exp (-(hG.a t * Real.sin (2 * hG.α)) * u ^ 2 +
                      (B + B₀_max - 2 * hG.a t * (x - y₁) * Real.sin hG.α) * u) := by
                  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
                  have e1 : B * (-y₁) + B₀_max * (-y₁) = (B + B₀_max) * (-y₁) := by ring
                  have e2 : -hG.a t * Real.sin (2 * hG.α) * u ^ 2 -
                      2 * hG.a t * (x - y₁) * Real.sin hG.α * u + B * u + B₀_max * u =
                      -(hG.a t * Real.sin (2 * hG.α)) * u ^ 2 +
                        (B + B₀_max - 2 * hG.a t * (x - y₁) * Real.sin hG.α) * u := by ring
                  rw [e1, e2]
    have herfc_eq := integral_exp_neg_quad_add_lin hp_t q_t
    have hint_val : (∫ u in Ioi (0 : ℝ), Real.exp (-p_t * u ^ 2 + q_t * u)) =
        (Real.sqrt Real.pi / (2 * Real.sqrt p_t)) *
          (erfcModified ((ξ₁ t : ℝ) : ℂ)).re := by
      have hfactor_cast : (Real.sqrt Real.pi / (2 * Real.sqrt p_t) : ℂ) =
          ((Real.sqrt Real.pi / (2 * Real.sqrt p_t) : ℝ) : ℂ) := by push_cast; rfl
      have hre_eq := congr_arg Complex.re herfc_eq
      have hq_eq : -q_t / (2 * Real.sqrt p_t) = ξ₁ t := by
        dsimp only [q_t, p_t, ξ₁]; ring
      rw [hfactor_cast, hq_eq, Complex.ofReal_re, Complex.re_ofReal_mul] at hre_eq
      exact hre_eq
    rw [integral_const_mul, hint_val] at hnorm_le
    refine hnorm_le.trans ?_
    have hA₀ := hA₀_bd t ⟨ht.1, ht.2.le⟩
    have hscale_A₀ : A * hG.A₀ t x * Real.exp ((B + B₀_max) * (-y₁)) *
        (Real.sqrt Real.pi / (2 * Real.sqrt p_t)) ≤ M₁ := by
      have heq : A * hG.A₀ t x * Real.exp ((B + B₀_max) * (-y₁)) *
          (Real.sqrt Real.pi / (2 * Real.sqrt p_t)) =
          A * (hG.A₀ t x / Real.sqrt (hG.a t)) * Real.exp ((B + B₀_max) * (-y₁)) *
            (Real.sqrt Real.pi / (2 * Real.sqrt p_c)) := by
        dsimp only [p_t]
        rw [Real.sqrt_mul ha_pos.le]
        field_simp [Real.sqrt_pos.mpr ha_pos, Real.sqrt_pos.mpr hp_c]
      rw [heq]
      dsimp only [M₁]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA₀ hA) (Real.exp_nonneg _))
        (by positivity)
    calc
      A * hG.A₀ t x * Real.exp ((B + B₀_max) * (-y₁)) *
          ((Real.sqrt Real.pi / (2 * Real.sqrt p_t)) * (erfcModified ((ξ₁ t : ℝ) : ℂ)).re)
        = (A * hG.A₀ t x * Real.exp ((B + B₀_max) * (-y₁)) *
            (Real.sqrt Real.pi / (2 * Real.sqrt p_t))) * (erfcModified ((ξ₁ t : ℝ) : ℂ)).re := by
          ring
      _ ≤ M₁ * ‖erfcModified ((ξ₁ t : ℝ) : ℂ)‖ :=
          mul_le_mul hscale_A₀ (Complex.re_le_norm _)
            (by
              rw [erfcModified_ofReal, Complex.ofReal_re]
              exact mul_nonneg (Real.exp_nonneg _) (TauCeti.Real.erfc_pos _).le)
            hM₁_nn
  -- Decomposition Ψ(t, x) = Ψ₁(t, x) + ∫_{y₁}^{y₂} G(t, x, y) F(y) dy + Ψ₂(t, x) on (0, t₁)
  let Ψ₀ : ℝ → ℂ := fun t => ∫ y in y₁..y₂, G t x y * F y
  have hsplit : ∀ t ∈ Ioo 0 t₁,
      waveFunction G (fun y : ℝ => F y) t x = Ψ₁ t + Ψ₀ t + Ψ₂ t := by
    intro t ht
    have ht_T : t ∈ timeInterval T :=
      ⟨EReal.coe_pos.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2.le) ht₁_T⟩
    have ha_pos := hG.ha_pos t ht_T
    obtain ⟨hint_ε, _, hlim_all⟩ := waveFunction_tendsto_rotatedIntegral hG hf hA hB hbound ht_T x
    have hprod_holo : DifferentiableOn ℂ (fun z => hG.Gtilde t x z * F z) hG.Ω :=
      (gtilde_differentiableOn hG ht_T x).mul hf
    -- Right tail ε-limit
    let Ω₂ : Set ℂ := (fun z : ℂ => z + (y₂ : ℂ)) ⁻¹' hG.Ω
    have hΩ₂ : IsOpen Ω₂ := hG.hΩ.preimage (continuous_id.add continuous_const)
    have hS₂ : sectorPlus hG.α ⊆ Ω₂ := fun z hz => hG.hS (sectorPlus_subset_doubleSector hG.α
      (by
        change z + (y₂ : ℂ) ∈ sectorPlus hG.α
        rw [add_comm]
        exact add_sectorPlus_mem_sectorPlus hG.hα₀.le hG.hαπ hy₂_pos.le hz))
    have hf₂ : DifferentiableOn ℂ (fun z => hG.Gtilde t x (z + y₂) * F (z + y₂)) Ω₂ :=
      hprod_holo.comp (differentiable_id.add (differentiable_const _)).differentiableOn
        (fun _ hz => hz)
    have hb₂ : ∀ z ∈ sectorPlus hG.α,
        ‖hG.Gtilde t x (z + y₂) * F (z + y₂)‖ ≤
          (hG.A₀ t x * A * Real.exp ((hG.B₀ t x + B) * y₂)) *
            Real.exp ((hG.B₀ t x + B) * ‖z‖) := by
      intro z hz
      have hzΩ : z + (y₂ : ℂ) ∈ hG.Ω := hS₂ hz
      rw [norm_mul]
      have hznorm : ‖z + (y₂ : ℂ)‖ ≤ ‖z‖ + y₂ := by
        calc
          ‖z + (y₂ : ℂ)‖ ≤ ‖z‖ + ‖(y₂ : ℂ)‖ := norm_add_le _ _
          _ = ‖z‖ + y₂ := by rw [Complex.norm_real, Real.norm_of_nonneg hy₂_pos.le]
      calc
        ‖hG.Gtilde t x (z + y₂)‖ * ‖F (z + y₂)‖
          ≤ (hG.A₀ t x * Real.exp (hG.B₀ t x * (‖z‖ + y₂))) * (A * Real.exp (B * (‖z‖ + y₂))) :=
            mul_le_mul
              ((hG.hbound₀ t ht_T x _ hzΩ).trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_left hznorm (hG.hB₀_nn t ht_T x))) (hG.hA₀_nn t ht_T x)))
              ((hbound _ hzΩ).trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_left hznorm hB)) hA))
              (norm_nonneg _) (by have := hG.hA₀_nn t ht_T x; positivity)
        _ = (hG.A₀ t x * A * Real.exp ((hG.B₀ t x + B) * y₂)) *
              Real.exp ((hG.B₀ t x + B) * ‖z‖) := by
            rw [mul_add, mul_add, Real.exp_add, Real.exp_add]
            calc
              hG.A₀ t x * (Real.exp (hG.B₀ t x * ‖z‖) * Real.exp (hG.B₀ t x * y₂)) *
                  (A * (Real.exp (B * ‖z‖) * Real.exp (B * y₂)))
                = hG.A₀ t x * A * (Real.exp (hG.B₀ t x * y₂) * Real.exp (B * y₂)) *
                    (Real.exp (hG.B₀ t x * ‖z‖) * Real.exp (B * ‖z‖)) := by ring
              _ = (hG.A₀ t x * A * Real.exp ((hG.B₀ t x + B) * y₂)) *
                    Real.exp ((hG.B₀ t x + B) * ‖z‖) := by
                  rw [← Real.exp_add, ← Real.exp_add]
                  have e1 : hG.B₀ t x * y₂ + B * y₂ = (hG.B₀ t x + B) * y₂ := by ring
                  have e2 : hG.B₀ t x * ‖z‖ + B * ‖z‖ = (hG.B₀ t x + B) * ‖z‖ := by ring
                  rw [e1, e2]
    obtain ⟨_, _, hlim₂⟩ := fresnelHalfLine_quadShift_tendsto_of_expNormBound (y₁ := x - y₂)
      ha_pos hΩ₂ hG.hα₀ hG.hαπ hS₂ hf₂ (by have := hG.hA₀_nn t ht_T x; positivity)
      (add_nonneg (hG.hB₀_nn t ht_T x) hB) hb₂ (-y₂)
    have hlim₂' : Tendsto (fun ε : ℝ => ∫ y in Ioi y₂,
        Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y) (𝓝[>] 0) (𝓝 (Ψ₂ t)) := by
      have hshift_eq : ∀ ε : ℝ, (∫ y in Ioi y₂,
          Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y) =
          ∫ u in Ioi (0 : ℝ),
            Complex.exp (-((ε : ℝ) : ℂ) * ((u : ℂ) - ((-y₂ : ℝ) : ℂ)) ^ 2) *
              Complex.exp (Complex.I * (hG.a t : ℂ) * ((u : ℂ) - ((x - y₂ : ℝ) : ℂ)) ^ 2) *
                (hG.Gtilde t x ((u : ℂ) + (y₂ : ℂ)) * F ((u : ℂ) + (y₂ : ℂ))) := by
        intro ε
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        have htrans := integral_add_right_eq_self (μ := volume)
          (fun y : ℝ => (Ioi y₂).indicator
            (fun w : ℝ => Complex.exp (-((ε : ℝ) : ℂ) * (w : ℂ) ^ 2) * G t x w * F w) y) y₂
        rw [← htrans]
        congr 1; ext u
        simp only [Set.indicator, Set.mem_Ioi]
        by_cases hu : 0 < u
        · have hu' : y₂ < u + y₂ := by linarith
          simp only [hu, hu', ↓reduceIte]
          have huΩ : ((u + y₂ : ℝ) : ℂ) ∈ hG.Ω := hG.hS (ofReal_mem_doubleSector hG.hα₀.le)
          rw [hG.hdecomp t ht_T x _ huΩ]
          have e1 : -((ε : ℝ) : ℂ) * (((u + y₂ : ℝ) : ℂ)) ^ 2 =
              -((ε : ℝ) : ℂ) * ((u : ℂ) - ((-y₂ : ℝ) : ℂ)) ^ 2 := by push_cast; ring
          have e2 : (((u + y₂ : ℝ) : ℂ)) - (x : ℂ) =
              (u : ℂ) - ((x - y₂ : ℝ) : ℂ) := by push_cast; ring
          have e3 : ((u + y₂ : ℝ) : ℂ) = (u : ℂ) + (y₂ : ℂ) := by push_cast; ring
          rw [e1, e2, e3]
          ring
        · have hu' : ¬(y₂ < u + y₂) := by linarith
          simp only [hu, hu', ↓reduceIte]
      have hrhs_eq : (Complex.exp (Complex.I * hG.α) * ∫ u in Ioi (0 : ℝ),
          Complex.exp (Complex.I * (hG.a t : ℂ) *
              ((u : ℂ) * Complex.exp (Complex.I * hG.α) - ((x - y₂ : ℝ) : ℂ)) ^ 2) *
            (hG.Gtilde t x ((u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ)) *
              F ((u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ)))) = Ψ₂ t := by
        dsimp only [Ψ₂]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hzΩ : (u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ) ∈ hG.Ω :=
          hS₂ (mul_cexp_mem_sectorPlus hu.le hG.hα₀.le le_rfl (by linarith [hG.hαπ, Real.pi_pos]))
        rw [hG.hdecomp t ht_T x _ hzΩ]
        have e1 : (u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₂ : ℂ) - (x : ℂ) =
            (u : ℂ) * Complex.exp (Complex.I * hG.α) - ((x - y₂ : ℝ) : ℂ) := by push_cast; ring
        rw [e1]
        ring
      rw [hrhs_eq] at hlim₂
      exact hlim₂.congr fun ε => (hshift_eq ε).symm
    -- Left tail ε-limit
    let Ω₁ : Set ℂ := (fun z : ℂ => -z + (y₁ : ℂ)) ⁻¹' hG.Ω
    have hΩ₁ : IsOpen Ω₁ := hG.hΩ.preimage (continuous_id.neg.add continuous_const)
    have hS₁ : sectorPlus hG.α ⊆ Ω₁ := fun z hz => hG.hS (by
      change -z + (y₁ : ℂ) ∈ doubleSector hG.α
      have heq : -z + (y₁ : ℂ) = (y₁ : ℂ) - z := by ring
      rw [heq]
      exact sub_sectorPlus_mem_doubleSector hG.hα₀.le hG.hαπ hy₁_neg.le hz)
    have hf₁ : DifferentiableOn ℂ (fun z => hG.Gtilde t x (-z + y₁) * F (-z + y₁)) Ω₁ :=
      hprod_holo.comp (differentiable_id.neg.add (differentiable_const _)).differentiableOn
        (fun _ hz => hz)
    have hb₁ : ∀ z ∈ sectorPlus hG.α,
        ‖hG.Gtilde t x (-z + y₁) * F (-z + y₁)‖ ≤
          (hG.A₀ t x * A * Real.exp ((hG.B₀ t x + B) * (-y₁))) *
            Real.exp ((hG.B₀ t x + B) * ‖z‖) := by
      intro z hz
      have hzΩ : -z + (y₁ : ℂ) ∈ hG.Ω := hS₁ hz
      rw [norm_mul]
      have hznorm : ‖-z + (y₁ : ℂ)‖ ≤ ‖z‖ + (-y₁) := by
        calc
          ‖-z + (y₁ : ℂ)‖ ≤ ‖-z‖ + ‖(y₁ : ℂ)‖ := norm_add_le _ _
          _ = ‖z‖ + (-y₁) := by
              rw [norm_neg, Complex.norm_real, Real.norm_of_nonpos hy₁_neg.le]
      calc
        ‖hG.Gtilde t x (-z + y₁)‖ * ‖F (-z + y₁)‖
          ≤ (hG.A₀ t x * Real.exp (hG.B₀ t x * (‖z‖ + (-y₁)))) *
              (A * Real.exp (B * (‖z‖ + (-y₁)))) :=
            mul_le_mul
              ((hG.hbound₀ t ht_T x _ hzΩ).trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_left hznorm (hG.hB₀_nn t ht_T x))) (hG.hA₀_nn t ht_T x)))
              ((hbound _ hzΩ).trans
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                  (mul_le_mul_of_nonneg_left hznorm hB)) hA))
              (norm_nonneg _) (by have := hG.hA₀_nn t ht_T x; positivity)
        _ = (hG.A₀ t x * A * Real.exp ((hG.B₀ t x + B) * (-y₁))) *
              Real.exp ((hG.B₀ t x + B) * ‖z‖) := by
            rw [mul_add, mul_add, Real.exp_add, Real.exp_add]
            calc
              hG.A₀ t x * (Real.exp (hG.B₀ t x * ‖z‖) * Real.exp (hG.B₀ t x * (-y₁))) *
                  (A * (Real.exp (B * ‖z‖) * Real.exp (B * (-y₁))))
                = hG.A₀ t x * A * (Real.exp (hG.B₀ t x * (-y₁)) * Real.exp (B * (-y₁))) *
                    (Real.exp (hG.B₀ t x * ‖z‖) * Real.exp (B * ‖z‖)) := by ring
              _ = (hG.A₀ t x * A * Real.exp ((hG.B₀ t x + B) * (-y₁))) *
                    Real.exp ((hG.B₀ t x + B) * ‖z‖) := by
                  rw [← Real.exp_add, ← Real.exp_add]
                  have e1 : hG.B₀ t x * (-y₁) + B * (-y₁) = (hG.B₀ t x + B) * (-y₁) := by ring
                  have e2 : hG.B₀ t x * ‖z‖ + B * ‖z‖ = (hG.B₀ t x + B) * ‖z‖ := by ring
                  rw [e1, e2]
    obtain ⟨_, _, hlim₁⟩ := fresnelHalfLine_quadShift_tendsto_of_expNormBound (y₁ := y₁ - x)
      ha_pos hΩ₁ hG.hα₀ hG.hαπ hS₁ hf₁ (by have := hG.hA₀_nn t ht_T x; positivity)
      (add_nonneg (hG.hB₀_nn t ht_T x) hB) hb₁ y₁
    have hlim₁' : Tendsto (fun ε : ℝ => ∫ y in Iic y₁,
        Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y) (𝓝[>] 0) (𝓝 (Ψ₁ t)) := by
      have hshift_eq : ∀ ε : ℝ, (∫ y in Iic y₁,
          Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y) =
          ∫ u in Ioi (0 : ℝ),
            Complex.exp (-((ε : ℝ) : ℂ) * ((u : ℂ) - (y₁ : ℂ)) ^ 2) *
              Complex.exp (Complex.I * (hG.a t : ℂ) * ((u : ℂ) - ((y₁ - x : ℝ) : ℂ)) ^ 2) *
                (hG.Gtilde t x (-(u : ℂ) + (y₁ : ℂ)) * F (-(u : ℂ) + (y₁ : ℂ))) := by
        intro ε
        rw [setIntegral_congr_set Iio_ae_eq_Iic.symm,
          ← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
        have hneg := integral_neg_eq_self (μ := volume)
          (fun u : ℝ => (Ioi (0 : ℝ)).indicator (fun v : ℝ =>
            Complex.exp (-((ε : ℝ) : ℂ) * ((v : ℂ) - (y₁ : ℂ)) ^ 2) *
              Complex.exp (Complex.I * (hG.a t : ℂ) * ((v : ℂ) - ((y₁ - x : ℝ) : ℂ)) ^ 2) *
                (hG.Gtilde t x (-(v : ℂ) + (y₁ : ℂ)) * F (-(v : ℂ) + (y₁ : ℂ)))) u)
        rw [← hneg]
        have htrans := integral_add_right_eq_self (μ := volume)
          (fun y : ℝ => (Iio y₁).indicator
            (fun w : ℝ => Complex.exp (-((ε : ℝ) : ℂ) * (w : ℂ) ^ 2) * G t x w * F w) y) y₁
        rw [← htrans]
        congr 1; ext u
        simp only [Set.indicator, Set.mem_Iio, Set.mem_Ioi]
        by_cases hu : u < 0
        · have hu1 : u + y₁ < y₁ := by linarith
          have hu2 : 0 < -u := by linarith
          simp only [hu1, hu2, ↓reduceIte]
          have huΩ : ((u + y₁ : ℝ) : ℂ) ∈ hG.Ω := hG.hS (ofReal_mem_doubleSector hG.hα₀.le)
          rw [hG.hdecomp t ht_T x _ huΩ]
          have e1 : -((ε : ℝ) : ℂ) * (((u + y₁ : ℝ) : ℂ)) ^ 2 =
              -((ε : ℝ) : ℂ) * (((-u : ℝ) : ℂ) - (y₁ : ℂ)) ^ 2 := by push_cast; ring
          have e2 : (((u + y₁ : ℝ) : ℂ) - (x : ℂ)) ^ 2 =
              (((-u : ℝ) : ℂ) - ((y₁ - x : ℝ) : ℂ)) ^ 2 := by push_cast; ring
          have e3 : ((u + y₁ : ℝ) : ℂ) = -((-u : ℝ) : ℂ) + (y₁ : ℂ) := by push_cast; ring
          rw [e1, e2, e3]
          ring
        · have hu1 : ¬(u + y₁ < y₁) := by linarith
          have hu2 : ¬(0 < -u) := by linarith
          simp only [hu1, hu2, ↓reduceIte]
      have hrhs_eq : (Complex.exp (Complex.I * hG.α) * ∫ u in Ioi (0 : ℝ),
          Complex.exp (Complex.I * (hG.a t : ℂ) *
              ((u : ℂ) * Complex.exp (Complex.I * hG.α) - ((y₁ - x : ℝ) : ℂ)) ^ 2) *
            (hG.Gtilde t x (-((u : ℂ) * Complex.exp (Complex.I * hG.α)) + (y₁ : ℂ)) *
              F (-((u : ℂ) * Complex.exp (Complex.I * hG.α)) + (y₁ : ℂ)))) = Ψ₁ t := by
        dsimp only [Ψ₁]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hzΩ : -(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ) ∈ hG.Ω := by
          have h0 : -((u : ℂ) * Complex.exp (Complex.I * hG.α)) + (y₁ : ℂ) ∈ hG.Ω :=
            hS₁ (mul_cexp_mem_sectorPlus hu.le hG.hα₀.le le_rfl
              (by linarith [hG.hαπ, Real.pi_pos]))
          simpa only [neg_mul] using h0
        rw [hG.hdecomp t ht_T x (-(u : ℂ) * Complex.exp (Complex.I * hG.α) + (y₁ : ℂ)) hzΩ]
        simp only [neg_mul]
        have e1 : (-((u : ℂ) * Complex.exp (Complex.I * hG.α)) + (y₁ : ℂ) - (x : ℂ)) ^ 2 =
            ((u : ℂ) * Complex.exp (Complex.I * hG.α) - ((y₁ - x : ℝ) : ℂ)) ^ 2 := by
          push_cast; ring
        rw [e1]
        ring
      rw [hrhs_eq] at hlim₁
      exact hlim₁.congr fun ε => (hshift_eq ε).symm
    -- Middle interval ε-limit
    have hlim₀' : Tendsto (fun ε : ℝ => ∫ y in y₁..y₂,
        Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y) (𝓝[>] 0) (𝓝 (Ψ₀ t)) := by
      have hcont_GF : ContinuousOn (fun y : ℝ => G t x y * F y) (uIcc y₁ y₂) :=
        ((hG.hholo t ht_T x).mul hf).continuousOn.comp Complex.continuous_ofReal.continuousOn
          (fun _ _ => hG.hS (ofReal_mem_doubleSector hG.hα₀.le))
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun y => ‖G t x y * F y‖) ?_ ?_ hcont_GF.norm.intervalIntegrable ?_
      · refine Filter.Eventually.of_forall fun ε => ?_
        have hcont : ContinuousOn (fun y : ℝ =>
            Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y) (uIcc y₁ y₂) := by
          have hexp : Continuous (fun y : ℝ => Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2)) := by
            fun_prop
          exact (hexp.continuousOn.fun_mul hcont_GF).congr fun y _ => by ring
        exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_uIoc
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        refine Filter.Eventually.of_forall fun y _ => ?_
        have heq : Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y =
            ((Real.exp (-ε * y ^ 2) : ℝ) : ℂ) * (G t x y * F y) := by
          push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [mem_Ioi.mp hε, sq_nonneg y]))
      · refine Filter.Eventually.of_forall fun y _ => ?_
        have h1 : Tendsto (fun ε : ℝ => Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2))
            (𝓝[>] 0) (𝓝 1) := by
          have hc : ContinuousAt (fun ε : ℝ => Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2)) 0 := by
            fun_prop
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using (h1.mul_const (G t x y)).mul_const (F y)
    have hsum_lim := (hlim₁'.add hlim₀').add hlim₂'
    have hsplit_ε : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∫ y in Iic y₁, Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y) +
          (∫ y in y₁..y₂, Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y) +
          (∫ y in Ioi y₂, Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y) =
        ∫ y : ℝ, Complex.exp (-((ε : ℝ) : ℂ) * (y : ℂ) ^ 2) * G t x y * F y := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hi := hint_ε ε (mem_Ioi.mp hε)
      rw [intervalIntegral.integral_of_le hy₁_lt_y₂.le, add_assoc,
        ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi.integrableOn hi.integrableOn,
        Ioc_union_Ioi_eq_Ioi hy₁_lt_y₂.le,
        ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hi.integrableOn hi.integrableOn,
        Iic_union_Ioi, setIntegral_univ]
    rw [waveFunction_eq_rotatedIntegral hG hf hA hB hbound ht_T x]
    exact tendsto_nhds_unique hlim_all (hsum_lim.congr' hsplit_ε)
  -- Middle interval limit Ψ₀(t) → F(x) via erf integration by parts + Cauchy derivative bound
  have hΨ₀_lim : Tendsto Ψ₀ (𝓝[>] 0) (𝓝 (F x)) := by
    have hIcc_Ω : (fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂ ⊆ hG.Ω := by
      rintro _ ⟨y, _, rfl⟩
      exact hG.hS (ofReal_mem_doubleSector hG.hα₀.le)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
      (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open hG.hΩ hIcc_Ω
    let r : ℝ := δ / 2
    have hr_pos : 0 < r := by positivity
    have hball_y : ∀ y ∈ Icc y₁ y₂, Metric.closedBall (y : ℂ) r ⊆ hG.Ω := by
      intro y hy z hz
      exact hδ_sub (Metric.mem_thickening_iff.mpr
        ⟨(y : ℂ), ⟨y, hy, rfl⟩,
          (Metric.mem_closedBall.mp hz).trans_lt (by dsimp only [r]; linarith)⟩)
    let Y_max : ℝ := max |y₁| |y₂| + r
    have hY_le : ∀ y ∈ Icc y₁ y₂, |y| + r ≤ Y_max := by
      intro y hy
      have h1 : -(max |y₁| |y₂|) ≤ y₁ := (neg_abs_le y₁).trans' (neg_le_neg (le_max_left _ _))
      have h2 : y₂ ≤ max |y₁| |y₂| := (le_abs_self y₂).trans (le_max_right _ _)
      have habs : |y| ≤ max |y₁| |y₂| := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      dsimp only [Y_max]
      linarith
    let κ₀ : ℂ := -(Complex.sqrt (Complex.I * (Real.pi : ℂ)) / 2)
    have hκ₀_mul :
        κ₀ * (2 * Complex.I * Complex.sqrt Complex.I) = (Real.sqrt Real.pi : ℂ) := by
      have hsqrt_Ipi : Complex.sqrt (Complex.I * (Real.pi : ℂ)) =
          Complex.sqrt Complex.I * (Real.sqrt Real.pi : ℂ) := by
        have hnorm : ‖Complex.I * (Real.pi : ℂ)‖ = Real.pi := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le]
        have him : (Complex.I * (Real.pi : ℂ)).im = Real.pi := by simp
        rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_I, hnorm, him]
        simp only [mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul, mul_zero,
          sub_self, add_zero, Real.pi_pos.le, ↓reduceIte, sub_zero]
        have hsq : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi * Real.sqrt (2⁻¹) := by
          rw [div_eq_mul_inv, Real.sqrt_mul Real.pi_pos.le]
        rw [hsq]
        push_cast
        ring
      dsimp only [κ₀]
      rw [hsqrt_Ipi]
      calc
        -(Complex.sqrt Complex.I * (Real.sqrt Real.pi : ℂ) / 2) *
            (2 * Complex.I * Complex.sqrt Complex.I)
          = -((Complex.sqrt Complex.I) ^ 2 * Complex.I) * (Real.sqrt Real.pi : ℂ) := by ring
        _ = -(Complex.I * Complex.I) * (Real.sqrt Real.pi : ℂ) := by
              rw [Complex.sq_sqrt Complex.I]
        _ = (Real.sqrt Real.pi : ℂ) := by
              linear_combination -(Real.sqrt Real.pi : ℂ) * Complex.I_sq
    have hκ₀_inv : κ₀ * (1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))) = -(1 / 2 : ℂ) := by
      have hne : Complex.sqrt (Complex.I * (Real.pi : ℂ)) ≠ 0 := by
        intro h0
        have := congr_arg (fun w : ℂ => w ^ 2) h0
        simp only [zero_pow two_ne_zero, Complex.sq_sqrt] at this
        exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') this
      dsimp only [κ₀]
      field_simp [hne]
    let T₁ : ℝ → ℂ := fun t =>
      κ₀ * Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
        ((Real.sqrt (hG.a t) * (y₂ - x) : ℝ) : ℂ)) *
        (hG.Gtilde t x y₂ / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * F y₂
    let T₂ : ℝ → ℂ := fun t =>
      κ₀ * Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
        ((Real.sqrt (hG.a t) * (y₁ - x) : ℝ) : ℂ)) *
        (hG.Gtilde t x y₁ / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * F y₁
    let T₃ : ℝ → ℂ := fun t =>
      κ₀ * ∫ y in y₁..y₂,
        Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
          ((Real.sqrt (hG.a t) * (y - x) : ℝ) : ℂ)) *
          (deriv (fun z => hG.Gtilde t x z) y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * F y
    let T₄ : ℝ → ℂ := fun t =>
      κ₀ * ∫ y in y₁..y₂,
        Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
          ((Real.sqrt (hG.a t) * (y - x) : ℝ) : ℂ)) *
          (hG.Gtilde t x y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * deriv F y
    have hIBP : ∀ t ∈ Ioo 0 t₁, Ψ₀ t = T₁ t - T₂ t - T₃ t - T₄ t := by
      intro t ht
      have ht_T : t ∈ timeInterval T :=
        ⟨EReal.coe_pos.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2.le) ht₁_T⟩
      have ha_pos := hG.ha_pos t ht_T
      have hs_pos : 0 < Real.sqrt (hG.a t) := Real.sqrt_pos.mpr ha_pos
      have hs_ne : ((Real.sqrt (hG.a t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hpi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      let c_t : ℂ := Complex.I * Complex.sqrt Complex.I * ((Real.sqrt (hG.a t) : ℝ) : ℂ)
      let u : ℝ → ℂ := fun y => Complex.erf (c_t * ((y : ℂ) - (x : ℂ)))
      let u' : ℝ → ℂ := fun y =>
        ((2 / Real.sqrt Real.pi : ℂ) * c_t) *
          Complex.exp (Complex.I * (hG.a t : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2)
      let v : ℝ → ℂ := fun y => hG.Gtilde t x y * F y
      let v' : ℝ → ℂ := fun y =>
        deriv (fun z => hG.Gtilde t x z) y * F y + hG.Gtilde t x y * deriv F y
      have hu_deriv : ∀ y ∈ uIcc y₁ y₂, HasDerivAt u (u' y) y := by
        intro y _
        have hlin : HasDerivAt (fun w : ℝ => c_t * ((w : ℂ) - (x : ℂ))) c_t y := by
          simpa using
            ((Complex.ofRealCLM.hasDerivAt (x := y)).sub_const (x : ℂ)).const_mul c_t
        refine ((Complex.hasDerivAt_erf _).comp y hlin).congr_deriv ?_
        dsimp only [u']
        have hsq : -(c_t * ((y : ℂ) - (x : ℂ))) ^ 2 =
            Complex.I * (hG.a t : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2 := by
          dsimp only [c_t]
          have hsq1 : -(Complex.I * Complex.sqrt Complex.I * ((Real.sqrt (hG.a t) : ℝ) : ℂ) *
              ((y : ℂ) - (x : ℂ))) ^ 2 =
              -((Complex.I) ^ 2 * (Complex.sqrt Complex.I) ^ 2 *
                (((Real.sqrt (hG.a t)) ^ 2 : ℝ) : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2) := by
            push_cast; ring
          rw [hsq1, Complex.sq_sqrt Complex.I, Real.sq_sqrt ha_pos.le, Complex.I_sq]
          ring
        rw [hsq]
        ring
      have hv_deriv : ∀ y ∈ uIcc y₁ y₂, HasDerivAt v (v' y) y := by
        intro y _
        have hyΩ : (y : ℂ) ∈ hG.Ω := hG.hS (ofReal_mem_doubleSector hG.hα₀.le)
        have hG_at : HasDerivAt (fun w : ℝ => hG.Gtilde t x w)
            (deriv (fun z => hG.Gtilde t x z) y) y :=
          ((gtilde_differentiableOn hG ht_T x).differentiableAt
            (hG.hΩ.mem_nhds hyΩ)).hasDerivAt.comp_ofReal
        have hF_at : HasDerivAt (fun w : ℝ => F w) (deriv F y) y :=
          (hf.differentiableAt (hG.hΩ.mem_nhds hyΩ)).hasDerivAt.comp_ofReal
        exact hG_at.fun_mul hF_at
      have hu'_int : IntervalIntegrable u' volume y₁ y₂ :=
        (Continuous.intervalIntegrable (by dsimp only [u']; fun_prop) y₁ y₂)
      have hv'_int : IntervalIntegrable v' volume y₁ y₂ := by
        have hcont_v' : ContinuousOn v' (uIcc y₁ y₂) := by
          rw [uIcc_of_le hy₁_lt_y₂.le]
          have hG_holo := gtilde_differentiableOn hG ht_T x
          have hGd_holo : DifferentiableOn ℂ (deriv (fun z => hG.Gtilde t x z))
              (Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂)) :=
            (hG_holo.mono hδ_sub).deriv Metric.isOpen_thickening
          have hFd_holo : DifferentiableOn ℂ (deriv F)
              (Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂)) :=
            (hf.mono hδ_sub).deriv Metric.isOpen_thickening
          have hsub_thick : (fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂ ⊆
              Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂) :=
            fun z hz => Metric.mem_thickening_iff.mpr ⟨z, hz, by simpa using hδ_pos⟩
          exact ((hGd_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
              (fun y hy => hsub_thick ⟨y, hy, rfl⟩)).mul
            (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
              (fun y _ => hG.hS (ofReal_mem_doubleSector hG.hα₀.le)))).add
            ((hG_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
              (fun y _ => hG.hS (ofReal_mem_doubleSector hG.hα₀.le))).mul
            (hFd_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
              (fun y hy => hsub_thick ⟨y, hy, rfl⟩)))
        exact hcont_v'.intervalIntegrable
      have hibp :=
        intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
      have hibp' : (∫ y in y₁..y₂, u' y * v y) =
          u y₂ * v y₂ - u y₁ * v y₁ - ∫ y in y₁..y₂, u y * v' y :=
        eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hibp.symm).symm
      have hfactor : ∀ y : ℝ,
          G t x y * F y = (κ₀ / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * (u' y * v y) := by
        intro y
        have hyΩ : (y : ℂ) ∈ hG.Ω := hG.hS (ofReal_mem_doubleSector hG.hα₀.le)
        rw [hG.hdecomp t ht_T x y hyΩ]
        dsimp only [u', v, c_t]
        calc
          Complex.exp (Complex.I * (hG.a t : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2) *
              hG.Gtilde t x y * F y
            = ((κ₀ * (2 * Complex.I * Complex.sqrt Complex.I)) / (Real.sqrt Real.pi : ℂ)) *
                (Complex.exp (Complex.I * (hG.a t : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2) *
                  hG.Gtilde t x y * F y) := by
              rw [hκ₀_mul, div_self hpi_ne, one_mul]
          _ = (κ₀ / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) *
                ((2 / Real.sqrt Real.pi : ℂ) *
                  (Complex.I * Complex.sqrt Complex.I * ((Real.sqrt (hG.a t) : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * (hG.a t : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2) *
                  (hG.Gtilde t x y * F y)) := by
              field_simp [hs_ne, hpi_ne]
      dsimp only [Ψ₀]
      have hcongr : (fun y : ℝ => G t x y * F y) =
          fun y : ℝ => (κ₀ / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * (u' y * v y) :=
        funext hfactor
      rw [hcongr, intervalIntegral.integral_const_mul, hibp']
      have hint_uv' : (∫ y in y₁..y₂, u y * v' y) =
          (∫ y in y₁..y₂, u y * (deriv (fun z => hG.Gtilde t x z) y * F y)) +
          (∫ y in y₁..y₂, u y * (hG.Gtilde t x y * deriv F y)) := by
        have hcongr2 : (fun y : ℝ => u y * v' y) =
            fun y : ℝ => u y * (deriv (fun z => hG.Gtilde t x z) y * F y) +
              u y * (hG.Gtilde t x y * deriv F y) := by
          ext y; dsimp only [v']; ring
        rw [hcongr2]
        have hcont_u : Continuous u := herf_cont.comp (by fun_prop)
        have hi_a : IntervalIntegrable (fun y : ℝ =>
            u y * (deriv (fun z => hG.Gtilde t x z) y * F y)) volume y₁ y₂ := by
          have hG_holo := gtilde_differentiableOn hG ht_T x
          have hGd_holo : DifferentiableOn ℂ (deriv (fun z => hG.Gtilde t x z))
              (Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂)) :=
            (hG_holo.mono hδ_sub).deriv Metric.isOpen_thickening
          have hsub_thick : (fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂ ⊆
              Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂) :=
            fun z hz => Metric.mem_thickening_iff.mpr ⟨z, hz, by simpa using hδ_pos⟩
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hy₁_lt_y₂.le]
          exact hcont_u.continuousOn.mul
            ((hGd_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
              (fun y hy => hsub_thick ⟨y, hy, rfl⟩)).mul
              (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
                (fun y hy => hG.hS (ofReal_mem_doubleSector hG.hα₀.le))))
        have hi_b : IntervalIntegrable (fun y : ℝ =>
            u y * (hG.Gtilde t x y * deriv F y)) volume y₁ y₂ := by
          have hG_holo := gtilde_differentiableOn hG ht_T x
          have hFd_holo : DifferentiableOn ℂ (deriv F)
              (Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂)) :=
            (hf.mono hδ_sub).deriv Metric.isOpen_thickening
          have hsub_thick : (fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂ ⊆
              Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂) :=
            fun z hz => Metric.mem_thickening_iff.mpr ⟨z, hz, by simpa using hδ_pos⟩
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hy₁_lt_y₂.le]
          exact hcont_u.continuousOn.mul
            ((hG_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
              (fun y hy => hG.hS (ofReal_mem_doubleSector hG.hα₀.le))).mul
              (hFd_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
                (fun y hy => hsub_thick ⟨y, hy, rfl⟩)))
        exact intervalIntegral.integral_add hi_a hi_b
      rw [hint_uv']
      have hu_arg : ∀ y : ℝ, u y =
          Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
            ((Real.sqrt (hG.a t) * (y - x) : ℝ) : ℂ)) := by
        intro y; dsimp only [u, c_t]; congr 1; push_cast; ring
      dsimp only [T₁, T₂, T₃, T₄, v]
      rw [hu_arg y₂, hu_arg y₁]
      have hT₃_eq : (∫ y in y₁..y₂,
          Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
            ((Real.sqrt (hG.a t) * (y - x) : ℝ) : ℂ)) *
            (deriv (fun z => hG.Gtilde t x z) y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * F y) =
          ((Real.sqrt (hG.a t) : ℝ) : ℂ)⁻¹ *
            ∫ y in y₁..y₂, u y * (deriv (fun z => hG.Gtilde t x z) y * F y) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ => ?_
        rw [hu_arg y]; ring
      have hT₄_eq : (∫ y in y₁..y₂,
          Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
            ((Real.sqrt (hG.a t) * (y - x) : ℝ) : ℂ)) *
            (hG.Gtilde t x y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * deriv F y) =
          ((Real.sqrt (hG.a t) : ℝ) : ℂ)⁻¹ *
            ∫ y in y₁..y₂, u y * (hG.Gtilde t x y * deriv F y) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ => ?_
        rw [hu_arg y]; ring
      rw [hT₃_eq, hT₄_eq]
      ring
    -- Limit of T₁(t) → (1 / 2) * F(y₂)
    have hT₁_lim : Tendsto T₁ (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * F y₂)) := by
      have hs_lim : Tendsto (fun t : ℝ => Real.sqrt (hG.a t)) (𝓝[>] 0) atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hG.ha_lim |>.congr
          fun t => (Real.sqrt_eq_rpow (hG.a t)).symm)
      have herf₁ := (tendsto_erf_I_mul_sqrt_I (sub_ne_zero.mpr hx_lt_y₂.ne')).comp hs_lim
      simp only [show ¬(y₂ - x < 0) by linarith, ↓reduceIte] at herf₁
      have hg₁ := hG.hinit x y₂ (hG.hS (ofReal_mem_doubleSector hG.hα₀.le))
      have hprod := ((herf₁.const_mul κ₀).mul hg₁).mul_const (F y₂)
      have hval : κ₀ * (-1) * (1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))) * F y₂ =
          (1 / 2 : ℂ) * F y₂ := by
        calc
          κ₀ * (-1) * (1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))) * F y₂
            = -(κ₀ * (1 / Complex.sqrt (Complex.I * (Real.pi : ℂ)))) * F y₂ := by ring
          _ = -(-(1 / 2 : ℂ)) * F y₂ := by rw [hκ₀_inv]
          _ = (1 / 2 : ℂ) * F y₂ := by ring
      rwa [hval] at hprod
    -- Limit of T₂(t) → -(1 / 2) * F(y₁)
    have hT₂_lim : Tendsto T₂ (𝓝[>] 0) (𝓝 (-(1 / 2 : ℂ) * F y₁)) := by
      have hs_lim : Tendsto (fun t : ℝ => Real.sqrt (hG.a t)) (𝓝[>] 0) atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hG.ha_lim |>.congr
          fun t => (Real.sqrt_eq_rpow (hG.a t)).symm)
      have herf₂ := (tendsto_erf_I_mul_sqrt_I (sub_ne_zero.mpr hy₁_lt_x.ne)).comp hs_lim
      simp only [show y₁ - x < 0 by linarith, ↓reduceIte] at herf₂
      have hg₂ := hG.hinit x y₁ (hG.hS (ofReal_mem_doubleSector hG.hα₀.le))
      have hprod := ((herf₂.const_mul κ₀).mul hg₂).mul_const (F y₁)
      have hval : κ₀ * 1 * (1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))) * F y₁ =
          -(1 / 2 : ℂ) * F y₁ := by
        calc
          κ₀ * 1 * (1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))) * F y₁
            = (κ₀ * (1 / Complex.sqrt (Complex.I * (Real.pi : ℂ)))) * F y₁ := by ring
          _ = -(1 / 2 : ℂ) * F y₁ := by rw [hκ₀_inv]
      rwa [hval] at hprod
    obtain ⟨M_erf, hM_erf_nn, hM_erf⟩ := exists_bound_erf_I_mul_sqrt_I
    -- Limit of T₃(t) → 0
    have hT₃_lim : Tendsto T₃ (𝓝[>] 0) (𝓝 0) := by
      have hbound_dy : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ Icc y₁ y₂,
          ‖deriv (fun z => hG.Gtilde t x z) y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)‖ ≤
            (A₀_max / r) * Real.exp (B₀_max * Y_max) := by
        filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht y hy
        have ht_T : t ∈ timeInterval T :=
          ⟨EReal.coe_pos.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2.le) ht₁_T⟩
        have hs_pos : 0 < Real.sqrt (hG.a t) := Real.sqrt_pos.mpr (hG.ha_pos t ht_T)
        have h_eq : deriv (fun z => hG.Gtilde t x z) y / ((Real.sqrt (hG.a t) : ℝ) : ℂ) =
            deriv (fun z => hG.Gtilde t x z / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) y := by
          rw [deriv_div_const]
        rw [h_eq, div_mul_eq_mul_div]
        refine cauchy_deriv_norm_le hG.hΩ
          ((gtilde_differentiableOn hG ht_T x).div_const ((Real.sqrt (hG.a t) : ℝ) : ℂ)) hr_pos
          (hball_y y hy) fun z hz => ?_
        have hzΩ : z ∈ hG.Ω := hball_y y hy (Metric.sphere_subset_closedBall hz)
        have hznorm : ‖z‖ ≤ Y_max := by
          have hsub : ‖z - (y : ℂ)‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
          calc
            ‖z‖ = ‖(y : ℂ) + (z - (y : ℂ))‖ := by ring_nf
            _ ≤ ‖(y : ℂ)‖ + ‖z - (y : ℂ)‖ := norm_add_le _ _
            _ = |y| + r := by rw [Complex.norm_real, Real.norm_eq_abs, hsub]
            _ ≤ Y_max := hY_le y hy
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        have h1 : ‖hG.Gtilde t x z‖ / Real.sqrt (hG.a t) ≤
            (hG.A₀ t x / Real.sqrt (hG.a t)) * Real.exp (hG.B₀ t x * ‖z‖) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (hG.hbound₀ t ht_T x z hzΩ) hs_pos.le
        refine h1.trans (mul_le_mul (hA₀_bd t ⟨ht.1, ht.2.le⟩) (Real.exp_le_exp.mpr ?_)
          (Real.exp_nonneg _) (le_max_left _ _))
        exact (mul_le_mul_of_nonneg_left hznorm (hG.hB₀_nn t ht_T x)).trans
          (mul_le_mul_of_nonneg_right (hB₀_bd t ⟨ht.1, ht.2.le⟩)
            (by dsimp only [Y_max]; positivity))
      have hint₃ : Tendsto (fun t : ℝ => ∫ y in y₁..y₂,
          Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
            ((Real.sqrt (hG.a t) * (y - x) : ℝ) : ℂ)) *
            (deriv (fun z => hG.Gtilde t x z) y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * F y)
          (𝓝[>] 0) (𝓝 (∫ _ in y₁..y₂, (0 : ℂ))) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun y => M_erf * ((A₀_max / r) * Real.exp (B₀_max * Y_max)) * ‖F y‖) ?_ ?_ ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht
          have ht_T : t ∈ timeInterval T :=
            ⟨EReal.coe_pos.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2.le) ht₁_T⟩
          have hGd_holo : DifferentiableOn ℂ (deriv (fun z => hG.Gtilde t x z))
              (Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂)) :=
            ((gtilde_differentiableOn hG ht_T x).mono hδ_sub).deriv Metric.isOpen_thickening
          have hsub_thick : (fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂ ⊆
              Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂) :=
            fun z hz => Metric.mem_thickening_iff.mpr ⟨z, hz, by simpa using hδ_pos⟩
          have hcont : ContinuousOn (fun y : ℝ =>
              Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
                ((Real.sqrt (hG.a t) * (y - x) : ℝ) : ℂ)) *
                (deriv (fun z => hG.Gtilde t x z) y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * F y)
              (Icc y₁ y₂) := by
            have herf_y : Continuous (fun y : ℝ =>
                Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
                  ((Real.sqrt (hG.a t) * (y - x) : ℝ) : ℂ))) :=
              herf_cont.comp (by fun_prop)
            exact (herf_y.continuousOn.mul
              ((hGd_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
                (fun y hy => hsub_thick ⟨y, hy, rfl⟩)).div_const
                  ((Real.sqrt (hG.a t) : ℝ) : ℂ))).mul
              (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
                (fun y _ => hG.hS (ofReal_mem_doubleSector hG.hα₀.le)))
          rw [uIoc_of_le hy₁_lt_y₂.le]
          exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [hbound_dy] with t ht
          refine Filter.Eventually.of_forall fun y hy => ?_
          have hy' : y ∈ Ioc y₁ y₂ := by rwa [uIoc_of_le hy₁_lt_y₂.le] at hy
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hM_erf _) (ht y ⟨hy'.1.le, hy'.2⟩) (norm_nonneg _) hM_erf_nn)
            (norm_nonneg _)
        · have hF_cont : ContinuousOn (fun y : ℝ => ‖F y‖) (uIcc y₁ y₂) :=
            (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn
              (fun y _ => hG.hS (ofReal_mem_doubleSector hG.hα₀.le))).norm
          exact hF_cont.intervalIntegrable.const_mul _
        · refine Filter.Eventually.of_forall fun y hy => ?_
          have hy' : y ∈ Ioc y₁ y₂ := by rwa [uIoc_of_le hy₁_lt_y₂.le] at hy
          have hy_mem : y ∈ Icc y₁ y₂ := ⟨hy'.1.le, hy'.2⟩
          have hdy_lim : Tendsto (fun t : ℝ =>
              deriv (fun z => hG.Gtilde t x z) y / ((Real.sqrt (hG.a t) : ℝ) : ℂ))
              (𝓝[>] 0) (𝓝 0) := by
            have hconv : (fun t : ℝ =>
                deriv (fun z => hG.Gtilde t x z) y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) =
                fun t : ℝ =>
                  deriv (fun z => hG.Gtilde t x z / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) y :=
              funext fun t => by rw [deriv_div_const]
            rw [hconv]
            refine cauchy_deriv_tendsto_zero (M := A₀_max * Real.exp (B₀_max * Y_max)) hG.hΩ
              hr_pos (hball_y y hy_mem) ?_ (fun z hz => hG.hinit x z hz) ?_
            · filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht
              exact (gtilde_differentiableOn hG
                ⟨EReal.coe_pos.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2.le) ht₁_T⟩
                x).div_const ((Real.sqrt (hG.a t) : ℝ) : ℂ)
            · filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht z hz
              have ht_T : t ∈ timeInterval T :=
                ⟨EReal.coe_pos.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2.le) ht₁_T⟩
              have hs_pos : 0 < Real.sqrt (hG.a t) := Real.sqrt_pos.mpr (hG.ha_pos t ht_T)
              have hzΩ : z ∈ hG.Ω := hball_y y hy_mem (Metric.sphere_subset_closedBall hz)
              have hznorm : ‖z‖ ≤ Y_max := by
                have hsub : ‖z - (y : ℂ)‖ = r := by
                  simpa [Metric.mem_sphere, dist_eq_norm] using hz
                calc
                  ‖z‖ = ‖(y : ℂ) + (z - (y : ℂ))‖ := by ring_nf
                  _ ≤ ‖(y : ℂ)‖ + ‖z - (y : ℂ)‖ := norm_add_le _ _
                  _ = |y| + r := by rw [Complex.norm_real, Real.norm_eq_abs, hsub]
                  _ ≤ Y_max := hY_le y hy_mem
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
              have h1 : ‖hG.Gtilde t x z‖ / Real.sqrt (hG.a t) ≤
                  (hG.A₀ t x / Real.sqrt (hG.a t)) * Real.exp (hG.B₀ t x * ‖z‖) := by
                rw [div_mul_eq_mul_div]
                exact div_le_div_of_nonneg_right (hG.hbound₀ t ht_T x z hzΩ) hs_pos.le
              refine h1.trans (mul_le_mul (hA₀_bd t ⟨ht.1, ht.2.le⟩) (Real.exp_le_exp.mpr ?_)
                (Real.exp_nonneg _) (le_max_left _ _))
              exact (mul_le_mul_of_nonneg_left hznorm (hG.hB₀_nn t ht_T x)).trans
                (mul_le_mul_of_nonneg_right (hB₀_bd t ⟨ht.1, ht.2.le⟩)
                  (by dsimp only [Y_max]; positivity))
          have hprod : Tendsto (fun t : ℝ =>
              Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
                ((Real.sqrt (hG.a t) * (y - x) : ℝ) : ℂ)) *
                (deriv (fun z => hG.Gtilde t x z) y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * F y)
              (𝓝[>] 0) (𝓝 0) := by
            have hub_lim : Tendsto (fun t : ℝ => M_erf *
                ‖deriv (fun z => hG.Gtilde t x z) y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)‖ * ‖F y‖)
                (𝓝[>] 0) (𝓝 0) := by
              simpa using
                ((tendsto_zero_iff_norm_tendsto_zero.mp hdy_lim).const_mul M_erf).mul_const ‖F y‖
            refine squeeze_zero_norm' (Filter.Eventually.of_forall fun t => ?_) hub_lim
            rw [norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hM_erf _) (norm_nonneg _)) (norm_nonneg _)
          exact hprod
      rw [intervalIntegral.integral_zero] at hint₃
      simpa [T₃] using hint₃.const_mul κ₀
    -- Limit of T₄(t) → -(1 / 2) * (2 * F x - F y₁ - F y₂)
    have hT₄_lim : Tendsto T₄ (𝓝[>] 0)
        (𝓝 (-(1 / 2 : ℂ) * (2 * F x - F y₁ - F y₂))) := by
      have hs_lim : Tendsto (fun t : ℝ => Real.sqrt (hG.a t)) (𝓝[>] 0) atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hG.ha_lim |>.congr
          fun t => (Real.sqrt_eq_rpow (hG.a t)).symm)
      let limFn : ℝ → ℂ := fun y =>
        (if y - x < 0 then (1 : ℂ) else -1) *
          (1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))) * deriv F y
      have hint₄ : Tendsto (fun t : ℝ => ∫ y in y₁..y₂,
          Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
            ((Real.sqrt (hG.a t) * (y - x) : ℝ) : ℂ)) *
            (hG.Gtilde t x y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * deriv F y)
          (𝓝[>] 0) (𝓝 (∫ y in y₁..y₂, limFn y)) := by
        refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
          (fun y => M_erf * (A₀_max * Real.exp (B₀_max * Y_max)) * ‖deriv F y‖) ?_ ?_ ?_ ?_
        · filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht
          have ht_T : t ∈ timeInterval T :=
            ⟨EReal.coe_pos.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2.le) ht₁_T⟩
          have hFd_holo : DifferentiableOn ℂ (deriv F)
              (Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂)) :=
            (hf.mono hδ_sub).deriv Metric.isOpen_thickening
          have hsub_thick : (fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂ ⊆
              Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂) :=
            fun z hz => Metric.mem_thickening_iff.mpr ⟨z, hz, by simpa using hδ_pos⟩
          have hcont : ContinuousOn (fun y : ℝ =>
              Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
                ((Real.sqrt (hG.a t) * (y - x) : ℝ) : ℂ)) *
                (hG.Gtilde t x y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)) * deriv F y)
              (Icc y₁ y₂) := by
            have herf_y : Continuous (fun y : ℝ =>
                Complex.erf ((Complex.I * Complex.sqrt Complex.I) *
                  ((Real.sqrt (hG.a t) * (y - x) : ℝ) : ℂ))) :=
              herf_cont.comp (by fun_prop)
            exact (herf_y.continuousOn.mul
              (((gtilde_differentiableOn hG ht_T x).continuousOn.comp
                Complex.continuous_ofReal.continuousOn
                (fun y _ => hG.hS (ofReal_mem_doubleSector hG.hα₀.le))).div_const
                  ((Real.sqrt (hG.a t) : ℝ) : ℂ))).mul
              (hFd_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
                (fun y hy => hsub_thick ⟨y, hy, rfl⟩))
          rw [uIoc_of_le hy₁_lt_y₂.le]
          exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht
          have ht_T : t ∈ timeInterval T :=
            ⟨EReal.coe_pos.mpr ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2.le) ht₁_T⟩
          have hs_pos : 0 < Real.sqrt (hG.a t) := Real.sqrt_pos.mpr (hG.ha_pos t ht_T)
          refine Filter.Eventually.of_forall fun y hy => ?_
          have hy' : y ∈ Ioc y₁ y₂ := by rwa [uIoc_of_le hy₁_lt_y₂.le] at hy
          have hy_mem : y ∈ Icc y₁ y₂ := ⟨hy'.1.le, hy'.2⟩
          have hyΩ : (y : ℂ) ∈ hG.Ω := hG.hS (ofReal_mem_doubleSector hG.hα₀.le)
          have hynorm : ‖(y : ℂ)‖ ≤ Y_max := by
            rw [Complex.norm_real, Real.norm_eq_abs]
            linarith [hY_le y hy_mem]
          have hg_bd : ‖hG.Gtilde t x y / ((Real.sqrt (hG.a t) : ℝ) : ℂ)‖ ≤
              A₀_max * Real.exp (B₀_max * Y_max) := by
            rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
            have h1 : ‖hG.Gtilde t x y‖ / Real.sqrt (hG.a t) ≤
                (hG.A₀ t x / Real.sqrt (hG.a t)) * Real.exp (hG.B₀ t x * ‖(y : ℂ)‖) := by
              rw [div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right (hG.hbound₀ t ht_T x y hyΩ) hs_pos.le
            refine h1.trans (mul_le_mul (hA₀_bd t ⟨ht.1, ht.2.le⟩) (Real.exp_le_exp.mpr ?_)
              (Real.exp_nonneg _) (le_max_left _ _))
            exact (mul_le_mul_of_nonneg_left hynorm (hG.hB₀_nn t ht_T x)).trans
              (mul_le_mul_of_nonneg_right (hB₀_bd t ⟨ht.1, ht.2.le⟩)
                (by dsimp only [Y_max]; positivity))
          rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hM_erf _) hg_bd (norm_nonneg _) hM_erf_nn) (norm_nonneg _)
        · have hFd_holo : DifferentiableOn ℂ (deriv F)
              (Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂)) :=
            (hf.mono hδ_sub).deriv Metric.isOpen_thickening
          have hsub_thick : (fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂ ⊆
              Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂) :=
            fun z hz => Metric.mem_thickening_iff.mpr ⟨z, hz, by simpa using hδ_pos⟩
          have hcont : ContinuousOn (fun y : ℝ => ‖deriv F y‖) (uIcc y₁ y₂) := by
            rw [uIcc_of_le hy₁_lt_y₂.le]
            exact (hFd_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
              (fun y hy => hsub_thick ⟨y, hy, rfl⟩)).norm
          exact hcont.intervalIntegrable.const_mul _
        · have hne_x : ∀ᵐ y ∂volume, y ≠ x := compl_mem_ae_iff.mpr (measure_singleton x)
          filter_upwards [hne_x] with y hyx _
          have hyΩ : (y : ℂ) ∈ hG.Ω := hG.hS (ofReal_mem_doubleSector hG.hα₀.le)
          have herf := (tendsto_erf_I_mul_sqrt_I (sub_ne_zero.mpr hyx)).comp hs_lim
          exact ((herf.mul (hG.hinit x y hyΩ)).mul_const (deriv F y))
      have hint₄_val : (∫ y in y₁..y₂, limFn y) =
          (1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))) * (2 * F x - F y₁ - F y₂) := by
        have hFd_holo : DifferentiableOn ℂ (deriv F)
            (Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂)) :=
          (hf.mono hδ_sub).deriv Metric.isOpen_thickening
        have hsub_thick : (fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂ ⊆
            Metric.thickening δ ((fun y : ℝ => (y : ℂ)) '' Icc y₁ y₂) :=
          fun z hz => Metric.mem_thickening_iff.mpr ⟨z, hz, by simpa using hδ_pos⟩
        have hFd_cont : ContinuousOn (fun y : ℝ => deriv F y) (Icc y₁ y₂) :=
          hFd_holo.continuousOn.comp Complex.continuous_ofReal.continuousOn
            (fun y hy => hsub_thick ⟨y, hy, rfl⟩)
        have hF_deriv : ∀ y ∈ Icc y₁ y₂, HasDerivAt (fun w : ℝ => F w) (deriv F y) y := by
          intro y _
          have hyΩ : (y : ℂ) ∈ hG.Ω := hG.hS (ofReal_mem_doubleSector hG.hα₀.le)
          exact (hf.differentiableAt (hG.hΩ.mem_nhds hyΩ)).hasDerivAt.comp_ofReal
        have hleft_int : (∫ y in y₁..x, limFn y) =
            (1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))) * (F x - F y₁) := by
          have hcongr : EqOn limFn (fun y : ℝ =>
              (1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))) * deriv F y) (Ioo y₁ x) := by
            intro y hy
            simp only [limFn, sub_neg.mpr hy.2, ↓reduceIte, one_mul]
          rw [intervalIntegral.integral_of_le hy₁_lt_x.le, integral_Ioc_eq_integral_Ioo,
            setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hy₁_lt_x.le, intervalIntegral.integral_const_mul]
          congr 1
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun y hy => hF_deriv y (by
              rw [uIcc_of_le hy₁_lt_x.le] at hy
              exact ⟨hy.1, hy.2.trans hx_lt_y₂.le⟩))
            (by
              rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy₁_lt_x.le]
              exact (hFd_cont.mono (Icc_subset_Icc_right hx_lt_y₂.le)).integrableOn_Icc)
        have hright_int : (∫ y in x..y₂, limFn y) =
            (1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))) * (F x - F y₂) := by
          have hcongr : EqOn limFn (fun y : ℝ =>
              -((1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))) * deriv F y)) (Ioc x y₂) := by
            intro y hy
            simp only [limFn, not_lt.mpr (sub_nonneg.mpr hy.1.le), ↓reduceIte]
            ring
          rw [intervalIntegral.integral_of_le hx_lt_y₂.le,
            setIntegral_congr_fun measurableSet_Ioc hcongr,
            ← intervalIntegral.integral_of_le hx_lt_y₂.le, intervalIntegral.integral_neg,
            intervalIntegral.integral_const_mul]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun y hy => hF_deriv y (by
              rw [uIcc_of_le hx_lt_y₂.le] at hy
              exact ⟨hy₁_lt_x.le.trans hy.1, hy.2⟩))
            (by
              rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx_lt_y₂.le]
              exact (hFd_cont.mono (Icc_subset_Icc_left hy₁_lt_x.le)).integrableOn_Icc)
          rw [hftc]
          ring
        have hstep_meas : Measurable (fun y : ℝ => if y - x < 0 then (1 : ℂ) else -1) :=
          Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const)
            measurable_const measurable_const
        have hsplit_x : (∫ y in y₁..y₂, limFn y) =
            (∫ y in y₁..x, limFn y) + (∫ y in x..y₂, limFn y) := by
          refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy₁_lt_x.le]
            have hdom : IntegrableOn (fun y : ℝ =>
                ‖1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))‖ * ‖deriv F y‖) (Icc y₁ x) :=
              ((hFd_cont.mono
                (Icc_subset_Icc_right hx_lt_y₂.le)).norm.integrableOn_Icc).const_mul _
            refine hdom.mono' ?_ ?_
            · exact ((hstep_meas.mul measurable_const).aestronglyMeasurable).mul
                ((hFd_cont.mono
                  (Icc_subset_Icc_right hx_lt_y₂.le)).aestronglyMeasurable measurableSet_Icc)
            · refine Filter.Eventually.of_forall fun y => ?_
              dsimp only [limFn]
              rw [norm_mul, norm_mul]
              split_ifs <;> simp [norm_one]
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx_lt_y₂.le]
            have hdom : IntegrableOn (fun y : ℝ =>
                ‖1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))‖ * ‖deriv F y‖) (Icc x y₂) :=
              ((hFd_cont.mono
                (Icc_subset_Icc_left hy₁_lt_x.le)).norm.integrableOn_Icc).const_mul _
            refine hdom.mono' ?_ ?_
            · exact ((hstep_meas.mul measurable_const).aestronglyMeasurable).mul
                ((hFd_cont.mono
                  (Icc_subset_Icc_left hy₁_lt_x.le)).aestronglyMeasurable measurableSet_Icc)
            · refine Filter.Eventually.of_forall fun y => ?_
              dsimp only [limFn]
              rw [norm_mul, norm_mul]
              split_ifs <;> simp [norm_one]
        rw [hsplit_x, hleft_int, hright_int]
        ring
      have hprod := (hint₄.const_mul κ₀)
      rw [hint₄_val] at hprod
      have hval : κ₀ * ((1 / Complex.sqrt (Complex.I * (Real.pi : ℂ))) *
          (2 * F x - F y₁ - F y₂)) = -(1 / 2 : ℂ) * (2 * F x - F y₁ - F y₂) := by
        rw [← mul_assoc, hκ₀_inv]
      rwa [hval] at hprod
    have hcomb := ((hT₁_lim.sub hT₂_lim).sub hT₃_lim).sub hT₄_lim
    have hsum_val : (1 / 2 : ℂ) * F y₂ - -(1 / 2 : ℂ) * F y₁ - 0 -
        -(1 / 2 : ℂ) * (2 * F x - F y₁ - F y₂) = F x := by ring
    rw [hsum_val] at hcomb
    exact hcomb.congr' (by
      filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht
      exact (hIBP t ht).symm)
  have htotal := (hΨ₁_lim.add hΨ₀_lim).add hΨ₂_lim
  have htotal_val : (0 : ℂ) + F x + 0 = F x := by ring
  rw [htotal_val] at htotal
  exact htotal.congr' (by
    filter_upwards [Ioo_mem_nhdsGT ht₁_pos] with t ht
    exact (hsplit t ht).symm)

end Papers.arxiv_2102_11795
