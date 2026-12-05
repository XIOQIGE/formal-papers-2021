module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. N. Dubinin, "Some remarks on rotation
   theorems for complex polynomials", arXiv:2102.01376, https://arxiv.org/abs/2102.01376.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BoundarySchwarz.ArcBounded
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2102_01376.Prelims

import PaperLib.Analysis.Complex.BoundarySchwarz.GoryainovMercer
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Theorem 3 and Rational Function Rotation Bounds

This module formalizes V. N. Dubinin's arc-bounded finite-increment rotation theorem for complex
polynomials, its equality characterization, the rotation-speed inequalities for rational functions
with prescribed exterior poles, and concrete joint non-vacuity witnesses:

1. **Finite-increment rotation theorem**: the signed increment `arcIncrement` of
   `2 arg P(z) - n arg z` along the unit-circle arc `Complex.unitCircleArc z₀ α`, its derivative
   and agreement with any continuous argument branch, the exponential identification with
   `polyBlaschkeFixedOne (tildePoly p z₀)`, `theorem_3`, and `theorem_3_equality`.
2. **Rational-function rotation bounds**: `rationalFunc`, `poleBlaschke`, and `fnRotSpeed`,
   logarithmic-derivative identities, the lower and upper rotation-speed bounds
   `rational_rotSpeed_ge` and `rational_rotSpeed_le`, and exact equality attainment on
   $\alpha B + \beta$ with $\lvert \alpha \rvert = \lvert \beta \rvert$.
3. **Joint non-vacuity witnesses**: `joint_witness_polynomial` for $P(z) = (z - 1/2)(z + i)$
   (mixed interior and boundary roots, non-monomial, $\lvert c_0 \rvert \ne \lvert c_n \rvert$)
   and `joint_witness_rational` for concrete degree-1 rational functions with pole at $2$.

## Main declarations

- `Papers.arxiv_2102_01376.arcIncrement`, `Papers.arxiv_2102_01376.hasDerivAt_arcIncrement`,
  `Papers.arxiv_2102_01376.two_mul_argLift_sub_eq_arcIncrement`,
  `Papers.arxiv_2102_01376.exp_arcIncrement_mul_I_eq_polyBlaschkeFixedOne`,
  `Papers.arxiv_2102_01376.theorem_3`, `Papers.arxiv_2102_01376.theorem_3_equality`.
- `Papers.arxiv_2102_01376.rationalFunc`, `Papers.arxiv_2102_01376.poleBlaschke`,
  `Papers.arxiv_2102_01376.fnRotSpeed`, `Papers.arxiv_2102_01376.hasDerivAt_arg_fn_exp`,
  `Papers.arxiv_2102_01376.fnRotSpeed_rationalFunc_eq`,
  `Papers.arxiv_2102_01376.fnRotSpeed_poleBlaschke_eq`,
  `Papers.arxiv_2102_01376.rational_rotSpeed_ge`,
  `Papers.arxiv_2102_01376.rational_rotSpeed_le`,
  `Papers.arxiv_2102_01376.rational_rotSpeed_eq_of_linComb_poleBlaschke`,
  `Papers.arxiv_2102_01376.linComb_poleBlaschke_num_natDegree_eq`.
- `Papers.arxiv_2102_01376.joint_witness_polynomial`,
  `Papers.arxiv_2102_01376.joint_witness_rational`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.01376v1`, lines 150–196):
- Section 2 (`Rotation theorems`, Theorem 3, eqs. (10)–(12)): `arcIncrement`,
  `hasDerivAt_arcIncrement`, `two_mul_argLift_sub_eq_arcIncrement`,
  `exp_arcIncrement_mul_I_eq_polyBlaschkeFixedOne`, `theorem_3`, `theorem_3_equality`.
- Section 3 (`On rational functions`, eqs. (13)–(14)): `rationalFunc`, `poleBlaschke`,
  `fnRotSpeed`, `hasDerivAt_arg_fn_exp`, `fnRotSpeed_rationalFunc_eq`,
  `fnRotSpeed_poleBlaschke_eq`, `rational_rotSpeed_ge`, `rational_rotSpeed_le`,
  `rational_rotSpeed_eq_of_linComb_poleBlaschke`, `linComb_poleBlaschke_num_natDegree_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_01376

open Complex Filter MeasureTheory Metric Polynomial Set
open PaperLib
open scoped ComplexConjugate Interval Polynomial Real Topology

/-! ### Finite-increment rotation theorem -/

/-- The signed increment of $2 \arg P(z_0 e^{i s}) - n s$ from $s = 0$ to $s = t$, defined by
integrating `lambdaRot p n (z₀ * exp (s * I))` over `[0, t]`. -/
noncomputable def arcIncrement (p : ℂ[X]) (n : ℕ) (z₀ : ℂ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, lambdaRot p n (z₀ * Complex.exp ((s : ℂ) * Complex.I))

/-- Definitional unfolding of `arcIncrement`. -/
theorem arcIncrement_def (p : ℂ[X]) (n : ℕ) (z₀ : ℂ) (t : ℝ) :
    arcIncrement p n z₀ t =
      ∫ s in (0 : ℝ)..t, lambdaRot p n (z₀ * Complex.exp ((s : ℂ) * Complex.I)) := rfl

/-- Evaluation formula for `arcIncrement`. -/
theorem arcIncrement_apply (p : ℂ[X]) (n : ℕ) (z₀ : ℂ) (t : ℝ) :
    arcIncrement p n z₀ t =
      ∫ s in (0 : ℝ)..t, lambdaRot p n (z₀ * Complex.exp ((s : ℂ) * Complex.I)) := rfl

/-- At `t = 0`, `arcIncrement p n z₀ 0 = 0`. -/
@[simp]
theorem arcIncrement_zero (p : ℂ[X]) (n : ℕ) (z₀ : ℂ) : arcIncrement p n z₀ 0 = 0 := by
  simp [arcIncrement_def]

private lemma exp_mul_I_mem_arc_of_mem_Ioo {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {α : ℝ} (hαπ : α < π)
    {s : ℝ} (hs : s ∈ Set.Ioo (-α) α) :
    z₀ * Complex.exp ((s : ℂ) * Complex.I) ∈ Complex.unitCircleArc z₀ α := by
  have hsπ : s ∈ Set.Ioo (-π) π := ⟨by linarith [hs.1, hαπ], by linarith [hs.2, hαπ]⟩
  exact (Complex.exp_mul_I_mem_unitCircleArc_iff hz₀ α hsπ).mpr (abs_lt.mpr hs)

private lemma continuousOn_lambdaRot_exp {p : ℂ[X]} {n : ℕ} {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {α : ℝ}
    (hαπ : α < π) (hnozero : ∀ ζ ∈ Complex.unitCircleArc z₀ α, p.eval ζ ≠ 0) :
    ContinuousOn (fun s : ℝ ↦ lambdaRot p n (z₀ * Complex.exp ((s : ℂ) * Complex.I)))
      (Set.Ioo (-α) α) := by
  intro s hs
  have hmem : z₀ * Complex.exp ((s : ℂ) * Complex.I) ∈ Complex.unitCircleArc z₀ α :=
    exp_mul_I_mem_arc_of_mem_Ioo hz₀ hαπ hs
  have hp_ne : p.eval (z₀ * Complex.exp ((s : ℂ) * Complex.I)) ≠ 0 := hnozero _ hmem
  have hγ : Continuous fun u : ℝ ↦ z₀ * Complex.exp ((u : ℂ) * Complex.I) :=
    continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).cexp)
  have hnum : Continuous fun u : ℝ ↦
      z₀ * Complex.exp ((u : ℂ) * Complex.I) *
        p.derivative.eval (z₀ * Complex.exp ((u : ℂ) * Complex.I)) :=
    hγ.mul (p.derivative.continuous.comp hγ)
  have hden : Continuous fun u : ℝ ↦ p.eval (z₀ * Complex.exp ((u : ℂ) * Complex.I)) :=
    p.continuous.comp hγ
  have hdiv : ContinuousAt
      (fun u : ℝ ↦
        z₀ * Complex.exp ((u : ℂ) * Complex.I) *
          p.derivative.eval (z₀ * Complex.exp ((u : ℂ) * Complex.I)) /
            p.eval (z₀ * Complex.exp ((u : ℂ) * Complex.I))) s :=
    hnum.continuousAt.div hden.continuousAt hp_ne
  have hfull : ContinuousAt
      (fun u : ℝ ↦ lambdaRot p n (z₀ * Complex.exp ((u : ℂ) * Complex.I))) s := by
    simp only [lambdaRot_apply, rotSpeed_apply]
    exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hdiv)).sub
      continuousAt_const
  exact hfull.continuousWithinAt

/-- Derivative of `arcIncrement p n z₀` on `(-α, α)` away from zeros of $P$ on the unit-circle
arc centered at $z_0$ of half-width $\alpha$. -/
theorem hasDerivAt_arcIncrement {p : ℂ[X]} {n : ℕ} {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {α : ℝ}
    (hα : 0 < α) (hαπ : α < π)
    (hnozero : ∀ ζ ∈ Complex.unitCircleArc z₀ α, p.eval ζ ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (-α) α) :
    HasDerivAt (arcIncrement p n z₀)
      (lambdaRot p n (z₀ * Complex.exp ((t : ℂ) * Complex.I))) t := by
  let g : ℝ → ℝ := fun s ↦ lambdaRot p n (z₀ * Complex.exp ((s : ℂ) * Complex.I))
  have hcont : ContinuousOn g (Set.Ioo (-α) α) :=
    continuousOn_lambdaRot_exp hz₀ hαπ hnozero
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-α) α := ⟨by linarith, hα⟩
  have huIcc : Set.uIcc (0 : ℝ) t ⊆ Set.Ioo (-α) α :=
    (convex_Ioo (-α) α).ordConnected.uIcc_subset h0_mem ht
  have hint : IntervalIntegrable g volume 0 t :=
    (hcont.mono huIcc).intervalIntegrable
  have hnhds : Set.Ioo (-α) α ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hmeas : StronglyMeasurableAtFilter g (𝓝 t) :=
    hcont.stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hcat : ContinuousAt g t := (hcont t ht).continuousAt hnhds
  have h := intervalIntegral.integral_hasDerivAt_right hint hmeas hcat
  rw [hasDerivAt_iff_isLittleO]
  have h' := hasDerivAt_iff_isLittleO.mp h
  simpa only [arcIncrement_def, smul_eq_mul] using h'

/-- Identification of `arcIncrement` with the continuous increment of $2 \arg P(z) - n \arg z$
along the unit-circle arc `Complex.unitCircleArc z₀ α`. -/
theorem two_mul_argLift_sub_eq_arcIncrement {p : ℂ[X]} {n : ℕ} {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1)
    {α : ℝ} (hα : 0 < α) (hαπ : α < π)
    (hnozero : ∀ ζ ∈ Complex.unitCircleArc z₀ α, p.eval ζ ≠ 0)
    {θ : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Set.Ioo (-α) α)) (hθ0 : θ 0 = 0)
    (hθ_branch : ∀ s ∈ Set.Ioo (-α) α,
      p.eval (z₀ * Complex.exp ((s : ℂ) * Complex.I)) / p.eval z₀ =
        (‖p.eval (z₀ * Complex.exp ((s : ℂ) * Complex.I)) / p.eval z₀‖ : ℂ) *
          Complex.exp ((θ s : ℂ) * Complex.I))
    {t : ℝ} (ht : t ∈ Set.Ioo (-α) α) :
    2 * θ t - (n : ℝ) * t = arcIncrement p n z₀ t := by
  let γ : ℝ → ℂ := fun s ↦ z₀ * Complex.exp ((s : ℂ) * Complex.I)
  have hpz₀ : p.eval z₀ ≠ 0 := hnozero z₀ (Complex.mem_unitCircleArc_self hz₀ hα)
  have hθ_deriv : ∀ s₀ ∈ Set.Ioo (-α) α, HasDerivAt θ (rotSpeed p (γ s₀)) s₀ := by
    intro s₀ hs₀
    let z₁ : ℂ := γ s₀
    have hz₁_arc : z₁ ∈ Complex.unitCircleArc z₀ α := exp_mul_I_mem_arc_of_mem_Ioo hz₀ hαπ hs₀
    have hpz₁ : p.eval z₁ ≠ 0 := hnozero z₁ hz₁_arc
    have hbase : HasDerivAt
        (fun u : ℝ ↦ (p.eval (z₁ * Complex.exp ((u : ℂ) * Complex.I)) / p.eval z₁).arg)
        (rotSpeed p z₁) 0 :=
      hasDerivAt_arg_eval_exp hpz₁
    have hshift : HasDerivAt (fun s : ℝ ↦ s - s₀) 1 s₀ := (hasDerivAt_id s₀).sub_const s₀
    have hcomp : HasDerivAt
        (fun s : ℝ ↦ θ s₀ +
          (p.eval (z₁ * Complex.exp (((s - s₀ : ℝ) : ℂ) * Complex.I)) / p.eval z₁).arg)
        (rotSpeed p z₁) s₀ := by
      have h1 := hbase.comp_of_eq s₀ hshift (sub_self s₀).symm
      simpa [Function.comp_def, mul_one] using h1.const_add (θ s₀)
    have hθ_at : ContinuousAt θ s₀ := (hθ_cont s₀ hs₀).continuousAt (isOpen_Ioo.mem_nhds hs₀)
    have hsub_lim : Tendsto (fun s : ℝ ↦ θ s - θ s₀) (𝓝 s₀) (𝓝 0) := by
      simpa [sub_self] using hθ_at.tendsto.sub (tendsto_const_nhds (x := θ s₀))
    have hlt_pi : ∀ᶠ s in 𝓝 s₀, |θ s - θ s₀| < π := by
      filter_upwards [Metric.tendsto_nhds.mp hsub_lim π Real.pi_pos] with s hs
      simpa [Real.dist_eq] using hs
    have hev : θ =ᶠ[𝓝 s₀] fun s : ℝ ↦ θ s₀ +
        (p.eval (z₁ * Complex.exp (((s - s₀ : ℝ) : ℂ) * Complex.I)) / p.eval z₁).arg := by
      filter_upwards [isOpen_Ioo.mem_nhds hs₀, hlt_pi] with s hs hpi
      have hpγs : p.eval (γ s) ≠ 0 := hnozero (γ s) (exp_mul_I_mem_arc_of_mem_Ioo hz₀ hαπ hs)
      have hγ_eq : z₁ * Complex.exp (((s - s₀ : ℝ) : ℂ) * Complex.I) = γ s := by
        dsimp only [z₁, γ]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      let rs : ℝ := ‖p.eval (γ s) / p.eval z₀‖ / ‖p.eval z₁ / p.eval z₀‖
      have hrs_pos : 0 < rs := div_pos
        (norm_pos_iff.mpr (div_ne_zero hpγs hpz₀))
        (norm_pos_iff.mpr (div_ne_zero hpz₁ hpz₀))
      have hquot : p.eval (γ s) / p.eval z₁ =
          (rs : ℂ) * Complex.exp (((θ s - θ s₀ : ℝ) : ℂ) * Complex.I) := by
        have h1 : p.eval (γ s) / p.eval z₀ =
            (‖p.eval (γ s) / p.eval z₀‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I) :=
          hθ_branch s hs
        have h2 : p.eval z₁ / p.eval z₀ =
            (‖p.eval z₁ / p.eval z₀‖ : ℂ) * Complex.exp ((θ s₀ : ℂ) * Complex.I) :=
          hθ_branch s₀ hs₀
        have hratio : p.eval (γ s) / p.eval z₁ =
            (p.eval (γ s) / p.eval z₀) / (p.eval z₁ / p.eval z₀) := by
          field_simp [hpz₀, hpz₁]
        rw [hratio, h1, h2]
        have hexp_sub : Complex.exp ((θ s : ℂ) * Complex.I) /
            Complex.exp ((θ s₀ : ℂ) * Complex.I) =
            Complex.exp (((θ s - θ s₀ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_sub]
          congr 1
          push_cast
          ring
        rw [mul_div_mul_comm, hexp_sub]
        simp only [rs, Complex.ofReal_div]
      have harg_eq : (p.eval (z₁ * Complex.exp (((s - s₀ : ℝ) : ℂ) * Complex.I)) /
          p.eval z₁).arg = θ s - θ s₀ := by
        rw [hγ_eq, hquot, Complex.arg_real_mul _ hrs_pos, Complex.arg_exp_mul_I]
        have hmem : θ s - θ s₀ ∈ Set.Ioc (-π) (-(π) + 2 * π) := by
          have h := abs_lt.mp hpi
          exact ⟨h.1, by linarith [h.2]⟩
        exact (_root_.toIocMod_eq_self Real.two_pi_pos).mpr hmem
      linarith
    exact hcomp.congr_of_eventuallyEq hev
  let f : ℝ → ℝ := fun u ↦ 2 * θ u - (n : ℝ) * u
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-α) α := ⟨by linarith, hα⟩
  have huIcc : Set.uIcc (0 : ℝ) t ⊆ Set.Ioo (-α) α :=
    (convex_Ioo (-α) α).ordConnected.uIcc_subset h0_mem ht
  have hf_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt f (lambdaRot p n (z₀ * Complex.exp ((s : ℂ) * Complex.I))) s := by
    intro s hs
    have hd := ((hθ_deriv s (huIcc hs)).const_mul 2).sub ((hasDerivAt_id s).const_mul (n : ℝ))
    refine hd.congr_deriv ?_
    simp [lambdaRot_apply, γ]
  have hint : IntervalIntegrable
      (fun s ↦ lambdaRot p n (z₀ * Complex.exp ((s : ℂ) * Complex.I))) volume 0 t :=
    ((continuousOn_lambdaRot_exp hz₀ hαπ hnozero).mono huIcc).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hint
  rw [← arcIncrement_def] at hftc
  have hf0 : f 0 = 0 := by simp [f, hθ0]
  linarith

/-- Exponential identification of `polyBlaschkeFixedOne (tildePoly p z₀)` along the unit-circle
arc `Complex.unitCircleArc z₀ α` with `exp ((arcIncrement p n z₀ t : ℂ) * I)`. -/
theorem exp_arcIncrement_mul_I_eq_polyBlaschkeFixedOne {p : ℂ[X]} {n : ℕ}
    (hp_deg : p.natDegree = n) (hroots : ∀ w ∈ p.roots, ‖w‖ ≤ 1) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1)
    {α : ℝ} (hα : 0 < α) (hαπ : α < π)
    (hnozero : ∀ ζ ∈ Complex.unitCircleArc z₀ α, p.eval ζ ≠ 0)
    {t : ℝ} (ht : t ∈ Set.Ioo (-α) α) :
    polyBlaschkeFixedOne (tildePoly p z₀) (Complex.exp ((t : ℂ) * Complex.I)) =
      Complex.exp ((arcIncrement p n z₀ t : ℂ) * Complex.I) := by
  have hpz₀ : p.eval z₀ ≠ 0 := hnozero z₀ (Complex.mem_unitCircleArc_self hz₀ hα)
  have hp0 : p ≠ 0 := fun h ↦ hpz₀ (by simp [h])
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (hz₀.symm ▸ one_ne_zero)
  have hq_deg : (tildePoly p z₀).natDegree = n := (tildePoly_natDegree hz₀_ne).trans hp_deg
  have hq0 : tildePoly p z₀ ≠ 0 := tildePoly_ne_zero hp0 hz₀_ne
  have hq_roots : ∀ w ∈ (tildePoly p z₀).roots, ‖w‖ ≤ 1 := tildePoly_roots_norm_le_one hz₀ hroots
  have hq1 : (tildePoly p z₀).eval 1 ≠ 0 := by simpa [tildePoly_eval] using hpz₀
  let B : ℝ → ℂ := fun s ↦ polyBlaschkeFixedOne (tildePoly p z₀) (Complex.exp ((s : ℂ) * Complex.I))
  let Einv : ℝ → ℂ := fun s ↦ Complex.exp (-((arcIncrement p n z₀ s : ℂ) * Complex.I))
  let Q : ℝ → ℂ := fun s ↦ B s * Einv s
  have hQ_deriv : ∀ s ∈ Set.Ioo (-α) α, HasDerivAt Q 0 s := by
    intro s hs
    let w : ℂ := Complex.exp ((s : ℂ) * Complex.I)
    have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I s
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hqw_ne : (tildePoly p z₀).eval w ≠ 0 := by
      rw [tildePoly_eval]
      exact hnozero (z₀ * w) (exp_mul_I_mem_arc_of_mem_Ioo hz₀ hαπ hs)
    have hBw := hasDerivAt_polyBlaschkeFixedOne hq_deg hq0 hq_roots hq1 hw_norm hqw_ne
    have hexp_s : HasDerivAt (fun u : ℝ ↦ Complex.exp ((u : ℂ) * Complex.I)) (Complex.I * w) s := by
      have harg : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * Complex.I) Complex.I s := by
        simpa using (hasDerivAt_id s).ofReal_comp.mul_const Complex.I
      refine (harg.cexp).congr_deriv ?_
      dsimp only [w]
      ring
    have hB_s : HasDerivAt B (((lambdaRot p n (z₀ * w) : ℂ) * B s / w) * (Complex.I * w)) s := by
      have hcomp := hBw.comp s hexp_s
      rw [lambdaRot_tildePoly] at hcomp
      exact hcomp
    have hB_s' : HasDerivAt B ((lambdaRot p n (z₀ * w) : ℂ) * Complex.I * B s) s := by
      refine hB_s.congr_deriv ?_
      field_simp [hw_ne]
    have hinc_s := hasDerivAt_arcIncrement (n := n) hz₀ hα hαπ hnozero hs
    have hEinv_s : HasDerivAt Einv
        (-(lambdaRot p n (z₀ * w) : ℂ) * Complex.I * Einv s) s := by
      have harg : HasDerivAt (fun u : ℝ ↦ -((arcIncrement p n z₀ u : ℂ) * Complex.I))
          (-((lambdaRot p n (z₀ * w) : ℂ) * Complex.I)) s := by
        exact (hinc_s.ofReal_comp.mul_const Complex.I).neg
      refine (harg.cexp).congr_deriv ?_
      dsimp only [Einv]
      ring
    refine (hB_s'.mul hEinv_s).congr_deriv ?_
    ring
  have hQ_diff : DifferentiableOn ℝ Q (Set.Ioo (-α) α) := fun s hs ↦
    (hQ_deriv s hs).differentiableAt.differentiableWithinAt
  have hQ_deriv0 : (Set.Ioo (-α) α).EqOn (deriv Q) 0 := fun s hs ↦
    (hQ_deriv s hs).deriv
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-α) α := ⟨by linarith, hα⟩
  have hQt : Q t = Q 0 := isOpen_Ioo.is_const_of_deriv_eq_zero
    (convex_Ioo (-α) α).isPreconnected hQ_diff hQ_deriv0 ht h0_mem
  have hQ0 : Q 0 = 1 := by
    dsimp only [Q, B, Einv]
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, polyBlaschkeFixedOne_one,
      arcIncrement_zero, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  rw [hQ0] at hQt
  calc
    polyBlaschkeFixedOne (tildePoly p z₀) (Complex.exp ((t : ℂ) * Complex.I)) = B t := rfl
    _ = (B t * Einv t) * Complex.exp ((arcIncrement p n z₀ t : ℂ) * Complex.I) := by
      dsimp only [Einv]
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp ((arcIncrement p n z₀ t : ℂ) * Complex.I) := by
      rw [show B t * Einv t = Q t from rfl, hQt, one_mul]

/-- **Dubinin's arc-bounded finite-increment rotation theorem**: if all roots of $P$ (degree $n$)
lie in $\{\|w\| \le 1\}$, $\|z_0\| = 1$, $P$ has no zeros on `Complex.unitCircleArc z₀ α`
($0 < \alpha < \pi$), and the increment `|arcIncrement p n z₀ t| ≤ β` ($0 < \beta < \pi$) for all
$t \in (-\alpha, \alpha)$, then $\Lambda(P, z_0) \le \tan(\beta / 2) / \tan(\alpha / 2)$. -/
theorem theorem_3 {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hroots : ∀ w ∈ p.roots, ‖w‖ ≤ 1) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {α β : ℝ}
    (hα : 0 < α) (hαπ : α < π) (hβ : 0 < β) (hβπ : β < π)
    (hnozero : ∀ ζ ∈ Complex.unitCircleArc z₀ α, p.eval ζ ≠ 0)
    (hinc : ∀ t ∈ Set.Ioo (-α) α, |arcIncrement p n z₀ t| ≤ β) :
    lambdaRot p n z₀ ≤ Real.tan (β / 2) / Real.tan (α / 2) := by
  have hpz₀ : p.eval z₀ ≠ 0 := hnozero z₀ (Complex.mem_unitCircleArc_self hz₀ hα)
  have hp0 : p ≠ 0 := fun h ↦ hpz₀ (by simp [h])
  have htan_pos : 0 < Real.tan (β / 2) / Real.tan (α / 2) := div_pos
    (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hβ) (div_lt_div_of_pos_right hβπ two_pos))
    (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hα) (div_lt_div_of_pos_right hαπ two_pos))
  by_cases hint0 : interiorRoots p = 0
  · have hbdry : ∀ w ∈ p.roots, ‖w‖ = 1 := by
      intro w hw
      rw [roots_eq_interiorRoots_add_boundaryRoots hroots, hint0, zero_add] at hw
      exact (Multiset.mem_filter.mp hw).2
    have hlam0 : lambdaRot p n z₀ = 0 :=
      (lambdaRot_eq_zero_iff_forall_root_norm_eq_one hp_deg hp0 hroots hz₀ hpz₀).mpr hbdry
    linarith
  · obtain ⟨w₀, hw₀⟩ := Multiset.exists_mem_of_ne_zero hint0
    have hw₀_mem : w₀ ∈ p.roots := (Multiset.mem_filter.mp hw₀).1
    have hw₀_lt : ‖w₀‖ < 1 := (Multiset.mem_filter.mp hw₀).2
    have hlam_pos : ∀ s ∈ Set.Ioo (-α) α,
        0 < lambdaRot p n (z₀ * Complex.exp ((s : ℂ) * Complex.I)) := by
      intro s hs
      have hmem := exp_mul_I_mem_arc_of_mem_Ioo hz₀ hαπ hs
      have hnorm : ‖z₀ * Complex.exp ((s : ℂ) * Complex.I)‖ = 1 := hmem.1
      have hne : p.eval (z₀ * Complex.exp ((s : ℂ) * Complex.I)) ≠ 0 := hnozero _ hmem
      have hnn := lambdaRot_nonneg hp_deg hp0 hroots hnorm hne
      refine lt_of_le_of_ne hnn fun heq ↦ ?_
      have hall := (lambdaRot_eq_zero_iff_forall_root_norm_eq_one hp_deg hp0 hroots hnorm hne).mp
        heq.symm
      exact hw₀_lt.ne (hall w₀ hw₀_mem)
    have hmono : StrictMonoOn (arcIncrement p n z₀) (Set.Ioo (-α) α) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-α) α)
        (fun s hs ↦ (hasDerivAt_arcIncrement hz₀ hα hαπ hnozero hs).continuousAt.continuousWithinAt)
        fun s hs ↦ ?_
      rw [interior_Ioo] at hs
      rw [(hasDerivAt_arcIncrement hz₀ hα hαπ hnozero hs).deriv]
      exact hlam_pos s hs
    have hstrict : ∀ t ∈ Set.Ioo (-α) α, |arcIncrement p n z₀ t| < β := by
      intro t ht
      have hle := hinc t ht
      rw [abs_le] at hle
      rw [abs_lt]
      refine ⟨lt_of_le_of_ne hle.1 fun heq ↦ ?_, lt_of_le_of_ne hle.2 fun heq ↦ ?_⟩
      · have ht' : (-α + t) / 2 ∈ Set.Ioo (-α) α :=
          ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
        have hlt : (-α + t) / 2 < t := by linarith [ht.1]
        have hle' := (abs_le.mp (hinc _ ht')).1
        have hg := hmono ht' ht hlt
        linarith
      · have ht' : (t + α) / 2 ∈ Set.Ioo (-α) α :=
          ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
        have hlt : t < (t + α) / 2 := by linarith [ht.2]
        have hle' := (abs_le.mp (hinc _ ht')).2
        have hg := hmono ht ht' hlt
        linarith
    have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (hz₀.symm ▸ one_ne_zero)
    let q : ℂ[X] := tildePoly p z₀
    have hq_deg : q.natDegree = n := (tildePoly_natDegree hz₀_ne).trans hp_deg
    have hq0 : q ≠ 0 := tildePoly_ne_zero hp0 hz₀_ne
    have hq_roots : ∀ w ∈ q.roots, ‖w‖ ≤ 1 := tildePoly_roots_norm_le_one hz₀ hroots
    have hq1 : q.eval 1 ≠ 0 := by simpa [q, tildePoly_eval] using hpz₀
    have hq_int_ne : interiorRoots q ≠ 0 := by
      have hw₀_root : w₀ / z₀ ∈ q.roots := by
        rw [Polynomial.mem_roots hq0, Polynomial.IsRoot, tildePoly_eval,
          mul_div_cancel₀ _ hz₀_ne]
        exact (Polynomial.mem_roots hp0).mp hw₀_mem
      have hw₀_norm : ‖w₀ / z₀‖ < 1 := by
        rw [norm_div, hz₀, div_one]
        exact hw₀_lt
      have hw₀_int : w₀ / z₀ ∈ interiorRoots q := by
        rw [interiorRoots_def]
        exact Multiset.mem_filter.mpr ⟨hw₀_root, hw₀_norm⟩
      exact fun h0 ↦ Multiset.notMem_zero _ (h0 ▸ hw₀_int)
    let f : ℂ → ℂ := polyBlaschkeFixedOne q
    have hf_diff : DifferentiableOn ℂ f (ball 0 1) :=
      (analyticOnNhd_polyBlaschkeFixedOne q).differentiableOn.mono ball_subset_closedBall
    have hf_maps : MapsTo f (ball 0 1) (ball 0 1) :=
      Complex.mapsTo_blaschkeProduct_ball (phaseFixedOne q)
        (isUnitDiscBlaschkeZeros_interiorRoots q) hq_int_ne
    have hf_cont : ∀ ζ ∈ Complex.unitCircleArc 1 α, Tendsto f (𝓝[ball 0 1] ζ) (𝓝 (f ζ)) := by
      intro ζ hζ
      have hζ_mem : ζ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hζ.1.le
      exact ((analyticOnNhd_polyBlaschkeFixedOne q ζ hζ_mem).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hf_arc : MapsTo f (Complex.unitCircleArc 1 α) (Complex.unitCircleArc 1 β) := by
      intro ζ hζ
      obtain ⟨t, ht, hζ_eq⟩ :=
        (Complex.mem_unitCircleArc_iff_exists_exp norm_one hαπ).mp hζ
      rw [hζ_eq, one_mul]
      change polyBlaschkeFixedOne (tildePoly p z₀) (Complex.exp ((t : ℂ) * Complex.I)) ∈
        Complex.unitCircleArc 1 β
      rw [exp_arcIncrement_mul_I_eq_polyBlaschkeFixedOne hp_deg hroots hz₀ hα hαπ hnozero ht]
      have hlt_β := hstrict t ht
      have hmem_pi : arcIncrement p n z₀ t ∈ Set.Ioo (-π) π := by
        have h := abs_lt.mp hlt_β
        exact ⟨by linarith [h.1, hβπ], by linarith [h.2, hβπ]⟩
      simpa using (Complex.exp_mul_I_mem_unitCircleArc_iff norm_one β hmem_pi).mpr hlt_β
    have hf1 : f 1 = 1 := polyBlaschkeFixedOne_one q
    have hf_at1 : DifferentiableAt ℂ f 1 :=
      (analyticOnNhd_polyBlaschkeFixedOne q 1
        (mem_closedBall_zero_iff.mpr (by norm_num))).differentiableAt
    have hf_ang : Complex.HasAngularDerivAt f 1 1 (deriv f 1) := by
      have h := Complex.hasAngularDerivAt_of_hasDerivWithinAt_ball norm_one
        (by rw [hf1, norm_one]) hf_at1.hasDerivAt.hasDerivWithinAt
      rwa [hf1] at h
    have hbd := Complex.norm_angularDeriv_le_tan_div_tan_of_mapsTo_unitCircleArc hf_diff hf_maps
      hα hαπ hβ hβπ hf_cont hf_arc hf1 hf_ang
    have hnorm_deriv : ‖deriv f 1‖ = lambdaRot p n z₀ := by
      have h := norm_deriv_polyBlaschkeFixedOne_eq_lambdaRot hq_deg hq0 hq_roots hq1 norm_one hq1
      rw [lambdaRot_tildePoly, mul_one] at h
      exact h
    rwa [hnorm_deriv] at hbd

private lemma re_div_sub_eq_half_add {z α : ℂ} (hz : ‖z‖ = 1) (hza : z ≠ α) :
    (z / (z - α)).re = 1 / 2 + (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2) := by
  have hsub_ne : z - α ≠ 0 := sub_ne_zero.mpr hza
  have hnorm_pos : 0 < ‖z - α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsub_ne)
  have hdiv : z / (z - α) = z * conj (z - α) / ((‖z - α‖ ^ 2 : ℝ) : ℂ) := by
    have hden : (z - α) * conj (z - α) = ((‖z - α‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hconj_ne : conj (z - α) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hsub_ne
    rw [← hden, mul_div_mul_right _ _ hconj_ne]
  have hre : (z / (z - α)).re = (z * conj (z - α)).re / ‖z - α‖ ^ 2 := by
    rw [hdiv, Complex.div_ofReal_re]
  have hnum : (z * conj (z - α)).re = 1 - (z * conj α).re := by
    rw [map_sub, mul_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow]
    simp
  have hden : ‖z - α‖ ^ 2 = 1 - 2 * (z * conj α).re + ‖α‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq z, hz, one_pow,
      Complex.normSq_eq_norm_sq α]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre]
  field_simp [hnorm_pos.ne']
  linarith

private lemma rotSpeed_sub_half_deg_eq_sum {p : ℂ[X]} {n : ℕ} (hp_deg : p.natDegree = n)
    (hp0 : p ≠ 0) {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    rotSpeed p z - (n : ℝ) / 2 =
      (p.roots.map fun α ↦ (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)).sum := by
  have hlog := (IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpz
  have hmul : z * p.derivative.eval z / p.eval z = (p.roots.map fun α ↦ z / (z - α)).sum := by
    rw [mul_div_assoc, hlog, ← Multiset.sum_map_mul_left]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun α _ ↦ by ring)
  have hre_sum : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  have hcard : (p.roots.card : ℝ) = n := by
    exact_mod_cast (IsAlgClosed.card_roots_eq_natDegree (p := p)).trans hp_deg
  have hsplit : p.roots.map (fun α ↦ (z / (z - α)).re) =
      p.roots.map (fun α ↦ (1 / 2 : ℝ) + (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)) := by
    refine Multiset.map_congr rfl fun α hα ↦ ?_
    have hza : z ≠ α := fun h ↦ hpz (h ▸ (Polynomial.mem_roots hp0).mp hα)
    exact re_div_sub_eq_half_add hz hza
  have hsum_add :
      (p.roots.map fun α ↦ (1 / 2 : ℝ) + (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)).sum =
        (p.roots.map fun _ : ℂ ↦ (1 / 2 : ℝ)).sum +
          (p.roots.map fun α ↦ (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)).sum := by
    clear hsplit hmul hlog
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, ih]
      ring
  have hhalf : (p.roots.map fun _ : ℂ ↦ (1 / 2 : ℝ)).sum = (n : ℝ) / 2 := by
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, hcard]
    ring
  rw [rotSpeed_apply, hmul, hre_sum, Multiset.map_map]
  change (p.roots.map fun α ↦ (z / (z - α)).re).sum - (n : ℝ) / 2 = _
  rw [hsplit, hsum_add, hhalf, add_sub_cancel_left]

/-- Equality attainment in Dubinin's finite-increment rotation theorem:
$P(z) = c_n z \prod_{k} (z - \alpha_k)$ with $\|\alpha_k\| = 1$ outside `unitCircleArc 1 α`
attains $\Lambda(P, 1) = \tan(\alpha / 2) / \tan(\alpha / 2) = 1$. -/
theorem theorem_3_equality {n : ℕ} (hn : 1 ≤ n) {cₙ : ℂ} (hcₙ : cₙ ≠ 0)
    {α_r : Fin (n - 1) → ℂ} (hα_r : ∀ k, ‖α_r k‖ = 1) {α : ℝ}
    (hα : 0 < α) (hαπ : α < π) (hno : ∀ k, α_r k ∉ Complex.unitCircleArc 1 α) :
    let p := Polynomial.C cₙ * Polynomial.X * ∏ k, (Polynomial.X - Polynomial.C (α_r k))
    p.natDegree = n ∧ (∀ w ∈ p.roots, ‖w‖ ≤ 1) ∧
      (∀ ζ ∈ Complex.unitCircleArc 1 α, p.eval ζ ≠ 0) ∧
      (∀ t ∈ Set.Ioo (-α) α, |arcIncrement p n 1 t| ≤ α) ∧
      lambdaRot p n 1 = Real.tan (α / 2) / Real.tan (α / 2) := by
  intro p
  let q : ℂ[X] := ∏ k : Fin (n - 1), (Polynomial.X - Polynomial.C (α_r k))
  have hq_monic : q.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ ↦
    Polynomial.monic_X_sub_C (α_r k)
  have hq_deg : q.natDegree = n - 1 := by
    have h := Polynomial.natDegree_prod_of_monic Finset.univ
      (fun k ↦ Polynomial.X - Polynomial.C (α_r k))
      (fun k _ ↦ Polynomial.monic_X_sub_C (α_r k))
    simp [q]
  have hcx_deg : (Polynomial.C cₙ * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X cₙ hcₙ
  have hcx0 : Polynomial.C cₙ * Polynomial.X ≠ 0 := by
    intro h0
    have h1 := congrArg (fun r : ℂ[X] ↦ r.coeff 1) h0
    simp [hcₙ] at h1
  have hq0 : q ≠ 0 := hq_monic.ne_zero
  have hp_deg : p.natDegree = n := by
    change (Polynomial.C cₙ * Polynomial.X * q).natDegree = n
    rw [Polynomial.natDegree_mul hcx0 hq0, hcx_deg, hq_deg]
    omega
  have hp0 : p ≠ 0 := mul_ne_zero hcx0 hq0
  have hp_eval : ∀ w : ℂ, p.eval w = cₙ * w * ∏ k, (w - α_r k) := fun w ↦ by
    simp [p, Polynomial.eval_prod]
  have hroots : ∀ w ∈ p.roots, ‖w‖ ≤ 1 := by
    intro w hw
    have hev := (Polynomial.mem_roots hp0).mp hw
    rw [Polynomial.IsRoot, hp_eval] at hev
    rcases mul_eq_zero.mp hev with h1 | hprod
    · rcases mul_eq_zero.mp h1 with hcn0 | rfl
      · exact (hcₙ hcn0).elim
      · norm_num
    · obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod
      rw [sub_eq_zero.mp hk, hα_r k]
  have hnozero : ∀ ζ ∈ Complex.unitCircleArc 1 α, p.eval ζ ≠ 0 := by
    intro ζ hζ hev
    rw [hp_eval] at hev
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (hζ.1.symm ▸ one_ne_zero)
    have hprod : ∏ k, (ζ - α_r k) = 0 :=
      (mul_eq_zero.mp hev).resolve_left (mul_ne_zero hcₙ hζ0)
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact hno k (sub_eq_zero.mp hk ▸ hζ)
  have hp_roots_norm : ∀ w ∈ p.roots, w = 0 ∨ ‖w‖ = 1 := by
    intro w hw
    have hev := (Polynomial.mem_roots hp0).mp hw
    rw [Polynomial.IsRoot, hp_eval] at hev
    rcases mul_eq_zero.mp hev with h1 | hprod
    · rcases mul_eq_zero.mp h1 with hcn0 | rfl
      · exact (hcₙ hcn0).elim
      · exact Or.inl rfl
    · obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hprod
      exact Or.inr (sub_eq_zero.mp hk ▸ hα_r k)
  have hzero_count : p.roots.count 0 = 1 := by
    have hmul1 : p = (Polynomial.C cₙ * Polynomial.X) * q := rfl
    rw [hmul1, Polynomial.roots_mul hp0]
    have hq_no_zero : (0 : ℂ) ∉ q.roots := by
      intro hmem
      have hev := (Polynomial.mem_roots hq0).mp hmem
      rw [Polynomial.IsRoot, Polynomial.eval_prod] at hev
      obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hev
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
        neg_eq_zero] at hk
      have h1 := hα_r k
      rw [hk, norm_zero] at h1
      exact one_ne_zero h1.symm
    have hcx_roots : (Polynomial.C cₙ * Polynomial.X).roots = {0} := by
      rw [Polynomial.roots_C_mul Polynomial.X hcₙ, Polynomial.roots_X]
    rw [Multiset.count_add, hcx_roots, Multiset.count_singleton_self,
      Multiset.count_eq_zero.mpr hq_no_zero, add_zero]
  have hlam_eq_one : ∀ {z : ℂ}, ‖z‖ = 1 → p.eval z ≠ 0 → lambdaRot p n z = 1 := by
    intro z hz hpz
    have hdiff := rotSpeed_sub_half_deg_eq_sum hp_deg hp0 hz hpz
    have hsplit : (p.roots.map fun w ↦ (1 - ‖w‖ ^ 2) / (2 * ‖z - w‖ ^ 2)).sum =
        (1 - ‖(0 : ℂ)‖ ^ 2) / (2 * ‖z - 0‖ ^ 2) := by
      have h0_mem : (0 : ℂ) ∈ p.roots := Multiset.count_pos.mp (by omega)
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h0_mem
      have h0_not_s : (0 : ℂ) ∉ s := by
        intro hmem
        have hc := congrArg (Multiset.count (0 : ℂ)) hs
        rw [Multiset.count_cons_self, hzero_count] at hc
        have := Multiset.count_pos.mpr hmem
        omega
      have hs_norm : ∀ w ∈ s, ‖w‖ = 1 := fun w hw ↦ by
        have hw_p : w ∈ p.roots := hs ▸ Multiset.mem_cons_of_mem hw
        rcases hp_roots_norm w hw_p with rfl | h1
        · exact (h0_not_s hw).elim
        · exact h1
      have hs_zero : s.map (fun w ↦ (1 - ‖w‖ ^ 2) / (2 * ‖z - w‖ ^ 2)) =
          s.map (fun _ ↦ (0 : ℝ)) := by
        refine Multiset.map_congr rfl fun w hw ↦ ?_
        rw [hs_norm w hw]
        simp
      rw [hs, Multiset.map_cons, Multiset.sum_cons, hs_zero, Multiset.map_const',
        Multiset.sum_replicate, smul_zero, add_zero]
    rw [hsplit, norm_zero, sub_zero, hz] at hdiff
    norm_num at hdiff
    rw [lambdaRot_def]
    linarith
  have hinc_eq : ∀ t ∈ Set.Ioo (-α) α, arcIncrement p n 1 t = t := by
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-α) α := ⟨by linarith, hα⟩
    have huIcc : Set.uIcc (0 : ℝ) t ⊆ Set.Ioo (-α) α :=
      (convex_Ioo (-α) α).ordConnected.uIcc_subset h0_mem ht
    have heq_on : Set.EqOn
        (fun s : ℝ ↦ lambdaRot p n (1 * Complex.exp ((s : ℂ) * Complex.I)))
        (fun _ ↦ (1 : ℝ)) (Set.uIcc 0 t) := by
      intro s hs
      have hmem := exp_mul_I_mem_arc_of_mem_Ioo norm_one hαπ (huIcc hs)
      exact hlam_eq_one hmem.1 (hnozero _ hmem)
    rw [arcIncrement_def, intervalIntegral.integral_congr heq_on]
    simp
  have h1_mem : (1 : ℂ) ∈ Complex.unitCircleArc 1 α :=
    Complex.mem_unitCircleArc_self norm_one hα
  have hlam1 : lambdaRot p n 1 = 1 := hlam_eq_one norm_one (hnozero 1 h1_mem)
  have htan_ne : Real.tan (α / 2) ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hα)
      (div_lt_div_of_pos_right hαπ two_pos)).ne'
  refine ⟨hp_deg, hroots, hnozero, fun t ht ↦ ?_, ?_⟩
  · rw [hinc_eq t ht, abs_le]
    exact ⟨ht.1.le, ht.2.le⟩
  · rw [hlam1, div_self htan_ne]

/-! ### Section 3: Rational functions with prescribed exterior poles -/

/-- A rational function $R(z) = P(z) / \prod_{k} (z - a_k)$ with prescribed poles $a_k$. -/
noncomputable def rationalFunc (p : ℂ[X]) {n : ℕ} (a : Fin n → ℂ) (z : ℂ) : ℂ :=
  p.eval z / ∏ k, (z - a k)

/-- Definitional unfolding of `rationalFunc`. -/
theorem rationalFunc_def (p : ℂ[X]) {n : ℕ} (a : Fin n → ℂ) (z : ℂ) :
    rationalFunc p a z = p.eval z / ∏ k, (z - a k) := rfl

/-- Simp evaluation formula for `rationalFunc`. -/
@[simp, grind =]
theorem rationalFunc_apply (p : ℂ[X]) {n : ℕ} (a : Fin n → ℂ) (z : ℂ) :
    rationalFunc p a z = p.eval z / ∏ k, (z - a k) := rfl

/-- The Blaschke-type product associated to prescribed poles $a_k$:
$B(z) = \prod_k \frac{1 - \overline{a}_k z}{z - a_k}$. -/
noncomputable def poleBlaschke {n : ℕ} (a : Fin n → ℂ) (z : ℂ) : ℂ :=
  ∏ k, (1 - starRingEnd ℂ (a k) * z) / (z - a k)

/-- Definitional unfolding of `poleBlaschke`. -/
theorem poleBlaschke_def {n : ℕ} (a : Fin n → ℂ) (z : ℂ) :
    poleBlaschke a z = ∏ k, (1 - starRingEnd ℂ (a k) * z) / (z - a k) := rfl

/-- Simp evaluation formula for `poleBlaschke`. -/
@[simp, grind =]
theorem poleBlaschke_apply {n : ℕ} (a : Fin n → ℂ) (z : ℂ) :
    poleBlaschke a z = ∏ k, (1 - starRingEnd ℂ (a k) * z) / (z - a k) := rfl

/-- The angular rotation speed $\mathrm{Re}\bigl(z f'(z) / f(z)\bigr)$ of a complex function $f$
at $z \in \mathbb{C}$. -/
noncomputable def fnRotSpeed (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (z * deriv f z / f z).re

/-- Definitional unfolding of `fnRotSpeed`. -/
theorem fnRotSpeed_def (f : ℂ → ℂ) (z : ℂ) :
    fnRotSpeed f z = (z * deriv f z / f z).re := rfl

/-- Simp evaluation formula for `fnRotSpeed`. -/
@[simp, grind =]
theorem fnRotSpeed_apply (f : ℂ → ℂ) (z : ℂ) :
    fnRotSpeed f z = (z * deriv f z / f z).re := rfl

/-- At any point $z_0$ where $f$ is complex differentiable and $f(z_0) \ne 0$,
$\left.\frac{d}{d\theta}\right|_{\theta=0} \arg\bigl(f(z_0 e^{i\theta}) / f(z_0)\bigr)$ equals
`fnRotSpeed f z₀`. -/
theorem hasDerivAt_arg_fn_exp {f : ℂ → ℂ} {z₀ : ℂ} (hf : DifferentiableAt ℂ f z₀)
    (hfz : f z₀ ≠ 0) :
    HasDerivAt
      (fun θ : ℝ ↦ (f (z₀ * Complex.exp ((θ : ℂ) * Complex.I)) / f z₀).arg)
      (fnRotSpeed f z₀) 0 := by
  let γ : ℝ → ℂ := fun θ ↦ z₀ * Complex.exp ((θ : ℂ) * Complex.I)
  have hθ : HasDerivAt (fun θ : ℝ ↦ (θ : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I
  have hγ : HasDerivAt γ (z₀ * Complex.I) 0 := by
    simpa [γ] using hθ.cexp.const_mul z₀
  have hfγ : HasDerivAt (fun θ : ℝ ↦ f (γ θ)) ((z₀ * Complex.I) * deriv f z₀) 0 := by
    have hcomp := hf.hasDerivAt.scomp_of_eq 0 hγ (by simp [γ])
    simpa [Function.comp_def, smul_eq_mul] using hcomp
  let φ : ℝ → ℂ := fun θ ↦ f (γ θ) / f z₀
  have hφ : HasDerivAt φ (((z₀ * Complex.I) * deriv f z₀) / f z₀) 0 := hfγ.div_const (f z₀)
  have hφ0 : φ 0 = 1 := by simp [φ, γ, hfz]
  have hlog : HasDerivAt (fun θ : ℝ ↦ Complex.log (φ θ))
      ((((z₀ * Complex.I) * deriv f z₀) / f z₀) / φ 0) 0 :=
    hφ.clog_real (by rw [hφ0]; exact Or.inl one_pos)
  have him : HasDerivAt (fun θ : ℝ ↦ (Complex.log (φ θ)).im)
      (((((z₀ * Complex.I) * deriv f z₀) / f z₀) / φ 0).im) 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hlog
  have hval : ((((z₀ * Complex.I) * deriv f z₀) / f z₀) / φ 0).im = fnRotSpeed f z₀ := by
    rw [hφ0, div_one, show (z₀ * Complex.I) * deriv f z₀ / f z₀ =
      (z₀ * deriv f z₀ / f z₀) * Complex.I by ring]
    simp [fnRotSpeed_apply]
  rw [hval] at him
  refine him.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ ?_)
  simp [φ, γ, Complex.log_im]

private lemma hasDerivAt_finset_prod_div {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ)
    (g' : ι → ℂ) {z : ℂ} (hd : ∀ k ∈ s, HasDerivAt (g k) (g' k) z)
    (hne : ∀ k ∈ s, g k z ≠ 0) :
    HasDerivAt (fun w ↦ ∏ k ∈ s, g k w)
      ((∏ k ∈ s, g k z) * ∑ k ∈ s, g' k / g k z) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const z (1 : ℂ)
  | insert a s ha ih =>
    have hd_a := hd a (Finset.mem_insert_self a s)
    have hne_a := hne a (Finset.mem_insert_self a s)
    have ih' := ih (fun k hk ↦ hd k (Finset.mem_insert_of_mem hk))
      (fun k hk ↦ hne k (Finset.mem_insert_of_mem hk))
    have hprod : HasDerivAt (fun w ↦ g a w * ∏ k ∈ s, g k w)
        (g' a * (∏ k ∈ s, g k z) +
          g a z * ((∏ k ∈ s, g k z) * ∑ k ∈ s, g' k / g k z)) z :=
      hd_a.mul ih'
    have hfun : (fun w ↦ ∏ k ∈ insert a s, g k w) =
        fun w ↦ g a w * ∏ k ∈ s, g k w := by
      ext w
      exact Finset.prod_insert ha
    rw [hfun]
    refine hprod.congr_deriv ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    field_simp [hne_a]

private lemma hasDerivAt_rationalFunc {p : ℂ[X]} {n : ℕ} {a : Fin n → ℂ} {z : ℂ}
    (haz : ∀ k, z ≠ a k) :
    HasDerivAt (rationalFunc p a)
      ((p.derivative.eval z -
          p.eval z * ∑ k : Fin n, (1 : ℂ) / (z - a k)) / ∏ k : Fin n, (z - a k)) z := by
  let den : ℂ → ℂ := fun w ↦ ∏ k : Fin n, (w - a k)
  have hne : ∀ k ∈ (Finset.univ : Finset (Fin n)), (fun w ↦ w - a k) z ≠ 0 := fun k _ ↦
    sub_ne_zero.mpr (haz k)
  have hden_ne : den z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hne k (Finset.mem_univ k)
  have hd_den : HasDerivAt den (den z * ∑ k : Fin n, (1 : ℂ) / (z - a k)) z :=
    hasDerivAt_finset_prod_div Finset.univ (fun k w ↦ w - a k) (fun _ ↦ 1)
      (fun k _ ↦ (hasDerivAt_id z).sub_const (a k)) hne
  have hq := (p.hasDerivAt z).div hd_den hden_ne
  refine hq.congr_deriv ?_
  dsimp only [den]
  field_simp [hden_ne]

/-- Expressing `fnRotSpeed (rationalFunc p a) z` in terms of `rotSpeed p z` and the poles. -/
theorem fnRotSpeed_rationalFunc_eq {p : ℂ[X]} {n : ℕ} {a : Fin n → ℂ} {z : ℂ}
    (hpz : p.eval z ≠ 0) (haz : ∀ k, z ≠ a k) :
    fnRotSpeed (rationalFunc p a) z = rotSpeed p z - ∑ k : Fin n, (z / (z - a k)).re := by
  have hden_ne : (∏ k : Fin n, (z - a k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (haz k)
  have hder := (hasDerivAt_rationalFunc (p := p) haz).deriv
  have hdiv : z * deriv (rationalFunc p a) z / rationalFunc p a z =
      z * p.derivative.eval z / p.eval z - ∑ k : Fin n, z / (z - a k) := by
    rw [hder, rationalFunc_apply]
    have hmul_sum : z * (p.eval z * ∑ k : Fin n, (1 : ℂ) / (z - a k)) =
        p.eval z * ∑ k : Fin n, z / (z - a k) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [← mul_div_assoc z, div_div_div_cancel_right₀ hden_ne, mul_sub, hmul_sum, sub_div,
      mul_div_cancel_left₀ _ hpz, mul_div_assoc]
  rw [fnRotSpeed_apply, hdiv, Complex.sub_re, rotSpeed_apply, Complex.re_sum]

private lemma one_sub_conj_mul_ne_zero_of_norm_eq_one {z w : ℂ} (hz : ‖z‖ = 1) (hzw : z ≠ w) :
    1 - starRingEnd ℂ w * z ≠ 0 := by
  have hmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have hid : z * starRingEnd ℂ (z - w) = 1 - starRingEnd ℂ w * z := by
    rw [map_sub, mul_sub, hmul]
    ring
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hczw : starRingEnd ℂ (z - w) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (sub_ne_zero.mpr hzw)
  rw [← hid]
  exact mul_ne_zero hz0 hczw

private lemma hasDerivAt_poleBlaschke {n : ℕ} {a : Fin n → ℂ} {z : ℂ}
    (haz : ∀ k, z ≠ a k) (hcz : ∀ k, 1 - starRingEnd ℂ (a k) * z ≠ 0) :
    HasDerivAt (poleBlaschke a)
      (poleBlaschke a z *
        ∑ k : Fin n, (-starRingEnd ℂ (a k) / (1 - starRingEnd ℂ (a k) * z) - 1 / (z - a k))) z := by
  let g : Fin n → ℂ → ℂ := fun k w ↦ (1 - starRingEnd ℂ (a k) * w) / (w - a k)
  let g' : Fin n → ℂ := fun k ↦
    (-starRingEnd ℂ (a k) * (z - a k) - (1 - starRingEnd ℂ (a k) * z) * 1) / (z - a k) ^ 2
  have hd : ∀ k ∈ (Finset.univ : Finset (Fin n)), HasDerivAt (g k) (g' k) z := by
    intro k _
    have hnum : HasDerivAt (fun w ↦ 1 - starRingEnd ℂ (a k) * w) (-starRingEnd ℂ (a k)) z := by
      simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ (a k))).const_sub 1
    have hden : HasDerivAt (fun w ↦ w - a k) 1 z := (hasDerivAt_id z).sub_const (a k)
    exact hnum.div hden (sub_ne_zero.mpr (haz k))
  have hne : ∀ k ∈ (Finset.univ : Finset (Fin n)), g k z ≠ 0 := fun k _ ↦
    div_ne_zero (hcz k) (sub_ne_zero.mpr (haz k))
  have hprod := hasDerivAt_finset_prod_div Finset.univ g g' hd hne
  refine hprod.congr_deriv ?_
  dsimp only [poleBlaschke, g]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hz_a : z - a k ≠ 0 := sub_ne_zero.mpr (haz k)
  have h1_c : 1 - starRingEnd ℂ (a k) * z ≠ 0 := hcz k
  dsimp only [g']
  field_simp [hz_a, h1_c]

private lemma mul_deriv_div_poleBlaschke_eq_of_norm_eq_one {n : ℕ} {a : Fin n → ℂ} {z : ℂ}
    (hz : ‖z‖ = 1) (haz : ∀ k, z ≠ a k) :
    z * deriv (poleBlaschke a) z / poleBlaschke a z =
      ((n : ℝ) - 2 * ∑ k : Fin n, (z / (z - a k)).re : ℝ) := by
  have hcz : ∀ k, 1 - starRingEnd ℂ (a k) * z ≠ 0 := fun k ↦
    one_sub_conj_mul_ne_zero_of_norm_eq_one hz (haz k)
  have hBz_ne : poleBlaschke a z ≠ 0 := by
    rw [poleBlaschke_apply]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (hcz k) (sub_ne_zero.mpr (haz k))
  have hder := (hasDerivAt_poleBlaschke haz hcz).deriv
  have hhmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have hterm : ∀ k : Fin n,
      z * (-starRingEnd ℂ (a k) / (1 - starRingEnd ℂ (a k) * z) - 1 / (z - a k)) =
        ((1 - 2 * (z / (z - a k)).re : ℝ) : ℂ) := by
    intro k
    have hza : z - a k ≠ 0 := sub_ne_zero.mpr (haz k)
    have h1c : 1 - starRingEnd ℂ (a k) * z ≠ 0 := hcz k
    have h1c' : 1 - z * starRingEnd ℂ (a k) ≠ 0 := by rwa [mul_comm]
    have hid : z * starRingEnd ℂ (z - a k) = 1 - starRingEnd ℂ (a k) * z := by
      rw [map_sub, mul_sub, hhmul]
      ring
    have hconj_ratio : starRingEnd ℂ (z / (z - a k)) = 1 / (1 - starRingEnd ℂ (a k) * z) := by
      rw [map_div₀, ← hid]
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
      have hcz_ne : starRingEnd ℂ (z - a k) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hza
      field_simp [hz0, hcz_ne]
      rw [mul_comm (starRingEnd ℂ z) z, hhmul]
    have hfirst : -z * starRingEnd ℂ (a k) / (1 - starRingEnd ℂ (a k) * z) =
        1 - starRingEnd ℂ (z / (z - a k)) := by
      rw [hconj_ratio]
      field_simp [h1c, h1c']
      ring
    have hadd := Complex.add_conj (z / (z - a k))
    calc
      z * (-starRingEnd ℂ (a k) / (1 - starRingEnd ℂ (a k) * z) - 1 / (z - a k)) =
          (-z * starRingEnd ℂ (a k) / (1 - starRingEnd ℂ (a k) * z)) - z / (z - a k) := by ring
      _ = 1 - (z / (z - a k) + starRingEnd ℂ (z / (z - a k))) := by rw [hfirst]; ring
      _ = ((1 - 2 * (z / (z - a k)).re : ℝ) : ℂ) := by
        rw [hadd]
        push_cast
        ring
  calc
    z * deriv (poleBlaschke a) z / poleBlaschke a z =
        z * ∑ k : Fin n,
          (-starRingEnd ℂ (a k) / (1 - starRingEnd ℂ (a k) * z) - 1 / (z - a k)) := by
      rw [hder]
      field_simp [hBz_ne]
    _ = ∑ k : Fin n, ((1 - 2 * (z / (z - a k)).re : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = (((n : ℝ) - 2 * ∑ k : Fin n, (z / (z - a k)).re : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      congr 1
      simp [Finset.sum_sub_distrib, Finset.mul_sum]

/-- Unit-circle rotation speed of `poleBlaschke a`:
`fnRotSpeed (poleBlaschke a) z = n - 2 * ∑ k, (z / (z - a k)).re`. -/
theorem fnRotSpeed_poleBlaschke_eq {n : ℕ} {a : Fin n → ℂ} {z : ℂ} (hz : ‖z‖ = 1)
    (haz : ∀ k, z ≠ a k) :
    fnRotSpeed (poleBlaschke a) z = (n : ℝ) - 2 * ∑ k : Fin n, (z / (z - a k)).re := by
  rw [fnRotSpeed_apply, mul_deriv_div_poleBlaschke_eq_of_norm_eq_one hz haz, Complex.ofReal_re]

private lemma fnRotSpeed_rationalFunc_eq_add_poleBlaschke {p : ℂ[X]} {n : ℕ} {a : Fin n → ℂ}
    {z : ℂ} (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) (haz : ∀ k, z ≠ a k) :
    fnRotSpeed (rationalFunc p a) z =
      (2 * rotSpeed p z - (n : ℝ) + fnRotSpeed (poleBlaschke a) z) / 2 := by
  rw [fnRotSpeed_rationalFunc_eq hpz haz, fnRotSpeed_poleBlaschke_eq hz haz]
  ring

private lemma ne_of_one_lt_norm {z w : ℂ} (hz : ‖z‖ = 1) (hw : 1 < ‖w‖) : z ≠ w := by
  intro h
  rw [← h, hz] at hw
  exact lt_irrefl 1 hw

/-- **Rational-function rotation lower bound**: if $R(z) = P(z) / \prod_{k=1}^n (z - a_k)$
with $\deg P = m$, all poles outside the closed unit disk ($\|a_k\| > 1$), and all $m$ zeros of
$P$ in $\{\|\alpha\| \le 1\}$, then at every unit-circle point $z$ with $P(z) \ne 0$,
`((m : ℝ) - n + fnRotSpeed (poleBlaschke a) z) / 2 ≤ fnRotSpeed (rationalFunc p a) z`. -/
theorem rational_rotSpeed_ge {p : ℂ[X]} {m n : ℕ} {a : Fin n → ℂ} (hp_deg : p.natDegree = m)
    (hp0 : p ≠ 0) (ha : ∀ k, 1 < ‖a k‖) (hroots : ∀ α ∈ p.roots, ‖α‖ ≤ 1) {z : ℂ}
    (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    ((m : ℝ) - (n : ℝ) + fnRotSpeed (poleBlaschke a) z) / 2 ≤
      fnRotSpeed (rationalFunc p a) z := by
  have haz : ∀ k, z ≠ a k := fun k ↦ ne_of_one_lt_norm hz (ha k)
  rw [fnRotSpeed_rationalFunc_eq_add_poleBlaschke hz hpz haz]
  have hrot := rotSpeed_ge_half_deg hp_deg hp0 hroots hz hpz
  linarith

private lemma multiset_sum_nonpos {s : Multiset ℝ} (h : ∀ x ∈ s, x ≤ 0) : s.sum ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact add_nonpos (h a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

private lemma rotSpeed_le_half_deg_of_roots_ge_one {p : ℂ[X]} {m : ℕ} (hp_deg : p.natDegree = m)
    (hp0 : p ≠ 0) (hroots : ∀ α ∈ p.roots, 1 ≤ ‖α‖) {z : ℂ} (hz : ‖z‖ = 1)
    (hpz : p.eval z ≠ 0) :
    rotSpeed p z ≤ (m : ℝ) / 2 := by
  have hdiff := rotSpeed_sub_half_deg_eq_sum hp_deg hp0 hz hpz
  have hnonpos : (p.roots.map fun α ↦ (1 - ‖α‖ ^ 2) / (2 * ‖z - α‖ ^ 2)).sum ≤ 0 := by
    refine multiset_sum_nonpos fun x hx ↦ ?_
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
    have hα_ge : 1 ≤ ‖α‖ ^ 2 := by nlinarith [hroots α hα]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [rotSpeed_def] at hdiff ⊢
  linarith

/-- **Rational-function rotation upper bound**: if $R(z) = P(z) / \prod_{k=1}^n (z - a_k)$
with $\deg P = m$, all poles outside the closed unit disk ($\|a_k\| > 1$), and all zeros of $P$ in
$\{\|\alpha\| \ge 1\}$, then at every unit-circle point $z$ with $P(z) \ne 0$,
`fnRotSpeed (rationalFunc p a) z ≤ ((m : ℝ) - n + fnRotSpeed (poleBlaschke a) z) / 2`. -/
theorem rational_rotSpeed_le {p : ℂ[X]} {m n : ℕ} {a : Fin n → ℂ} (hp_deg : p.natDegree = m)
    (hp0 : p ≠ 0) (ha : ∀ k, 1 < ‖a k‖) (hroots : ∀ α ∈ p.roots, 1 ≤ ‖α‖) {z : ℂ}
    (hz : ‖z‖ = 1) (hpz : p.eval z ≠ 0) :
    fnRotSpeed (rationalFunc p a) z ≤
      ((m : ℝ) - (n : ℝ) + fnRotSpeed (poleBlaschke a) z) / 2 := by
  have haz : ∀ k, z ≠ a k := fun k ↦ ne_of_one_lt_norm hz (ha k)
  rw [fnRotSpeed_rationalFunc_eq_add_poleBlaschke hz hpz haz]
  have hrot := rotSpeed_le_half_deg_of_roots_ge_one hp_deg hp0 hroots hz hpz
  linarith

private lemma norm_poleBlaschke_eq_one {n : ℕ} {a : Fin n → ℂ} {z : ℂ} (hz : ‖z‖ = 1)
    (haz : ∀ k, z ≠ a k) :
    ‖poleBlaschke a z‖ = 1 := by
  rw [poleBlaschke_apply, norm_prod]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  have hhmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have hid : z * starRingEnd ℂ (z - a k) = 1 - starRingEnd ℂ (a k) * z := by
    rw [map_sub, mul_sub, hhmul]
    ring
  have hnorm : ‖1 - starRingEnd ℂ (a k) * z‖ = ‖z - a k‖ := by
    rw [← hid, norm_mul, hz, one_mul, Complex.norm_conj]
  rw [norm_div, hnorm, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (haz k)))]

private lemma re_div_add_eq_half_of_norm_eq {u v : ℂ} (huv : ‖u‖ = ‖v‖) (hne : u + v ≠ 0) :
    (u / (u + v)).re = 1 / 2 := by
  have hnorm_pos : 0 < ‖u + v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hden : (u + v) * conj (u + v) = ((‖u + v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hconj_ne : conj (u + v) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hne
  have hdiv : u / (u + v) = u * conj (u + v) / ((‖u + v‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hden, mul_div_mul_right _ _ hconj_ne]
  have hre : (u / (u + v)).re = (u * conj (u + v)).re / ‖u + v‖ ^ 2 := by
    rw [hdiv, Complex.div_ofReal_re]
  have hsq : ‖u + v‖ ^ 2 = 2 * (u * conj (u + v)).re := by
    have hnu : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnuv : ‖u + v‖ ^ 2 = (u.re + v.re) ^ 2 + (u.im + v.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [add_re, add_im]
      ring
    have hnorm_sq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by rw [huv]
    simp only [map_add, mul_add, add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith
  have hre_ne : (u * conj (u + v)).re ≠ 0 := by linarith
  rw [hre, hsq]
  field_simp [hre_ne]

/-- Exact equality attainment on $R(w) = \alpha B(w) + \beta$ with $\|\alpha\| = \|\beta\|$:
the rotation speed equals `((n : ℝ) - n + fnRotSpeed (poleBlaschke a) z) / 2`. -/
theorem rational_rotSpeed_eq_of_linComb_poleBlaschke {n : ℕ} {a : Fin n → ℂ}
    (ha : ∀ k, 1 < ‖a k‖) {α β : ℂ} (hαβ : ‖α‖ = ‖β‖)
    {z : ℂ} (hz : ‖z‖ = 1) (hRz : α * poleBlaschke a z + β ≠ 0) :
    fnRotSpeed (fun w ↦ α * poleBlaschke a w + β) z =
      ((n : ℝ) - (n : ℝ) + fnRotSpeed (poleBlaschke a) z) / 2 := by
  have haz : ∀ k, z ≠ a k := fun k ↦ ne_of_one_lt_norm hz (ha k)
  have hcz : ∀ k, 1 - starRingEnd ℂ (a k) * z ≠ 0 := fun k ↦
    one_sub_conj_mul_ne_zero_of_norm_eq_one hz (haz k)
  have hBz_ne : poleBlaschke a z ≠ 0 := by
    rw [poleBlaschke_apply]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ div_ne_zero (hcz k) (sub_ne_zero.mpr (haz k))
  have hB_diff : DifferentiableAt ℂ (poleBlaschke a) z :=
    (hasDerivAt_poleBlaschke haz hcz).differentiableAt
  have hR_deriv : HasDerivAt (fun w ↦ α * poleBlaschke a w + β) (α * deriv (poleBlaschke a) z) z :=
    (hB_diff.hasDerivAt.const_mul α).add_const β
  have hL : z * deriv (poleBlaschke a) z / poleBlaschke a z =
      (fnRotSpeed (poleBlaschke a) z : ℂ) := by
    rw [mul_deriv_div_poleBlaschke_eq_of_norm_eq_one hz haz,
      fnRotSpeed_poleBlaschke_eq hz haz]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hmul_deriv : z * deriv (fun w ↦ α * poleBlaschke a w + β) z /
      (α * poleBlaschke a z + β) =
      (fnRotSpeed (poleBlaschke a) z : ℂ) *
        (α * poleBlaschke a z / (α * poleBlaschke a z + β)) := by
    rw [hR_deriv.deriv, ← hL]
    field_simp [hBz_ne, hz0, hRz]
  have hnorm_eq : ‖α * poleBlaschke a z‖ = ‖β‖ := by
    rw [norm_mul, norm_poleBlaschke_eq_one hz haz, mul_one, hαβ]
  have hre_half : (α * poleBlaschke a z / (α * poleBlaschke a z + β)).re = 1 / 2 :=
    re_div_add_eq_half_of_norm_eq hnorm_eq hRz
  rw [fnRotSpeed_apply, hmul_deriv]
  simp only [Complex.re_ofReal_mul, hre_half]
  ring

private lemma finset_prod_lt_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ f i) (hlt : ∀ i ∈ s, f i < g i) :
    0 ≤ (∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i) < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simp only [Finset.prod_insert ha, Finset.prod_empty, mul_one]
      exact ⟨hf a (Finset.mem_singleton_self a), hlt a (Finset.mem_singleton_self a)⟩
    · have ih' := ih hs_ne (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi))
      have ha_nn := hf a (Finset.mem_insert_self a s)
      have ha_lt := hlt a (Finset.mem_insert_self a s)
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine ⟨mul_nonneg ha_nn ih'.1, ?_⟩
      exact mul_lt_mul' ha_lt.le ih'.2 ih'.1 (ha_nn.trans_lt ha_lt)

private lemma one_le_finset_prod_of_one_le {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Verification that the numerator polynomial of $\alpha B(z) + \beta$ has exact degree $n$ and
all roots on the unit circle, so $m = n$ genuinely holds in both rational rotation bounds. -/
theorem linComb_poleBlaschke_num_natDegree_eq {n : ℕ} {a : Fin n → ℂ} (ha : ∀ k, 1 < ‖a k‖)
    {α β : ℂ} (hαβ : ‖α‖ = ‖β‖) {z : ℂ} (hz : ‖z‖ = 1)
    (hRz : α * poleBlaschke a z + β ≠ 0) :
    let p : ℂ[X] :=
      Polynomial.C α * (∏ k : Fin n, (1 - Polynomial.C (starRingEnd ℂ (a k)) * Polynomial.X)) +
        Polynomial.C β * ∏ k : Fin n, (Polynomial.X - Polynomial.C (a k))
    p ≠ 0 ∧ p.natDegree = n ∧ (∀ w ∈ p.roots, ‖w‖ = 1) ∧ p.eval z ≠ 0 ∧
      (∀ w : ℂ, (∀ k, w ≠ a k) → rationalFunc p a w = α * poleBlaschke a w + β) ∧
      fnRotSpeed (rationalFunc p a) z =
        ((n : ℝ) - (n : ℝ) + fnRotSpeed (poleBlaschke a) z) / 2 := by
  intro p
  have hα0 : α ≠ 0 := by
    intro h0
    have hβ0 : β = 0 := by
      rw [h0, norm_zero] at hαβ
      exact norm_eq_zero.mp hαβ.symm
    simp [h0, hβ0] at hRz
  let q₁ : ℂ[X] := ∏ k : Fin n, (1 - Polynomial.C (starRingEnd ℂ (a k)) * Polynomial.X)
  let q₂ : ℂ[X] := ∏ k : Fin n, (Polynomial.X - Polynomial.C (a k))
  have hq₂_monic : q₂.Monic := Polynomial.monic_prod_of_monic _ _ fun k _ ↦
    Polynomial.monic_X_sub_C (a k)
  have hq₂_deg : q₂.natDegree = n := by
    have h := Polynomial.natDegree_prod_of_monic Finset.univ
      (fun k ↦ Polynomial.X - Polynomial.C (a k))
      (fun k _ ↦ Polynomial.monic_X_sub_C (a k))
    simp [q₂]
  have hq₂_coeff_n : q₂.coeff n = 1 := by
    rw [← hq₂_deg]
    exact hq₂_monic.leadingCoeff
  have hfac_deg : ∀ k : Fin n,
      (1 - Polynomial.C (starRingEnd ℂ (a k)) * Polynomial.X).natDegree ≤ 1 := fun k ↦
    (Polynomial.natDegree_sub_le _ _).trans (by
      simpa using
        (Polynomial.natDegree_C_mul_le (starRingEnd ℂ (a k)) Polynomial.X).trans (by simp))
  have hq₁_deg_le : q₁.natDegree ≤ n := by
    have hsum_le :
        (∑ k : Fin n, (1 - Polynomial.C (starRingEnd ℂ (a k)) * Polynomial.X).natDegree) ≤
          ∑ _k : Fin n, 1 :=
      Finset.sum_le_sum fun k _ ↦ hfac_deg k
    calc
      q₁.natDegree ≤
          ∑ k : Fin n, (1 - Polynomial.C (starRingEnd ℂ (a k)) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le Finset.univ _
      _ ≤ ∑ _k : Fin n, 1 := hsum_le
      _ = n := by simp
  have hp_deg_le : p.natDegree ≤ n := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hq₁_deg_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hq₂_deg.le
  have hq₁_coeff_n : q₁.coeff n = ∏ k : Fin n, (-starRingEnd ℂ (a k)) := by
    have hcp := Polynomial.coeff_prod_of_natDegree_le
      (Finset.univ : Finset (Fin n))
      (fun k ↦ 1 - Polynomial.C (starRingEnd ℂ (a k)) * Polynomial.X) 1
      (fun k _ ↦ hfac_deg k)
    simp only [Finset.card_univ, Fintype.card_fin, mul_one] at hcp
    rw [show q₁ = ∏ k : Fin n, (1 - Polynomial.C (starRingEnd ℂ (a k)) * Polynomial.X) from rfl,
      hcp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [Polynomial.coeff_one]
  have hp_coeff_n : p.coeff n = α * (∏ k : Fin n, (-starRingEnd ℂ (a k))) + β := by
    change (Polynomial.C α * q₁ + Polynomial.C β * q₂).coeff n = _
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hq₁_coeff_n,
      hq₂_coeff_n, mul_one]
  have hp_rat : ∀ w : ℂ, (∀ k, w ≠ a k) → rationalFunc p a w = α * poleBlaschke a w + β := by
    intro w hw
    have hden_ne : (∏ k : Fin n, (w - a k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hw k)
    have hpeval : p.eval w =
        α * (∏ k : Fin n, (1 - starRingEnd ℂ (a k) * w)) + β * ∏ k : Fin n, (w - a k) := by
      simp [p, Polynomial.eval_prod]
    rw [rationalFunc_apply, hpeval, add_div, mul_div_cancel_right₀ _ hden_ne, mul_div_assoc,
      poleBlaschke_apply, Finset.prod_div_distrib]
  have hp_ne_and_deg : p ≠ 0 ∧ p.natDegree = n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hp_c : p = Polynomial.C (α + β) := by
        simp [p]
      have hαβ_ne : α + β ≠ 0 := by simpa [poleBlaschke_apply] using hRz
      have hp0 : p ≠ 0 := by rw [hp_c]; exact Polynomial.C_ne_zero.mpr hαβ_ne
      exact ⟨hp0, by rw [hp_c, Polynomial.natDegree_C]⟩
    · have hprod_gt : 1 < ∏ k : Fin n, ‖a k‖ := by
        let k₀ : Fin n := ⟨0, hn_pos⟩
        have hrest : 1 ≤ ∏ k ∈ Finset.univ.erase k₀, ‖a k‖ :=
          one_le_finset_prod_of_one_le _ fun k _ ↦ (ha k).le
        rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ ‖a k‖) (Finset.mem_univ k₀)]
        exact one_lt_mul_of_lt_of_le (ha k₀) hrest
      have hnorm_gt : ‖β‖ < ‖α * ∏ k : Fin n, (-starRingEnd ℂ (a k))‖ := by
        rw [norm_mul, norm_prod]
        have hprod_eq : (∏ k : Fin n, ‖-starRingEnd ℂ (a k)‖) = ∏ k : Fin n, ‖a k‖ := by
          refine Finset.prod_congr rfl fun k _ ↦ by simp
        rw [hprod_eq, ← hαβ]
        exact lt_mul_of_one_lt_right (norm_pos_iff.mpr hα0) hprod_gt
      have hcn_ne : p.coeff n ≠ 0 := by
        intro h0
        rw [hp_coeff_n, add_eq_zero_iff_eq_neg] at h0
        have hnorm_eq := congrArg norm h0
        rw [norm_neg] at hnorm_eq
        exact hnorm_gt.ne hnorm_eq.symm
      have hp0 : p ≠ 0 := fun h0 ↦ hcn_ne (by simp [h0])
      exact ⟨hp0, le_antisymm hp_deg_le (Polynomial.le_natDegree_of_ne_zero hcn_ne)⟩
  have hroots_eq_one : ∀ w ∈ p.roots, ‖w‖ = 1 := by
    intro w hw
    have hev : p.eval w = 0 := (Polynomial.mem_roots hp_ne_and_deg.1).mp hw
    have hpeval : p.eval w =
        α * (∏ k : Fin n, (1 - starRingEnd ℂ (a k) * w)) + β * ∏ k : Fin n, (w - a k) := by
      simp [p, Polynomial.eval_prod]
    have hnorm_eq : ‖α‖ * (∏ k : Fin n, ‖1 - starRingEnd ℂ (a k) * w‖) =
        ‖β‖ * ∏ k : Fin n, ‖w - a k‖ := by
      have h := add_eq_zero_iff_eq_neg.mp (hpeval.symm.trans hev)
      have hn := congrArg norm h
      simpa [norm_neg, norm_mul, norm_prod] using hn
    rw [hαβ] at hnorm_eq
    have hβ_pos : 0 < ‖β‖ := by rw [← hαβ]; exact norm_pos_iff.mpr hα0
    have hprod_eq : (∏ k : Fin n, ‖1 - starRingEnd ℂ (a k) * w‖) = ∏ k : Fin n, ‖w - a k‖ :=
      mul_left_cancel₀ hβ_pos.ne' hnorm_eq
    rcases lt_trichotomy ‖w‖ 1 with hw_lt | hw_eq | hw_gt
    · exfalso
      have hn_pos : 0 < n := by
        by_contra! hn0
        have hn_zero : n = 0 := Nat.le_zero.mp hn0
        subst hn_zero
        have hRz0 : α + β = 0 := by simpa [p] using hev
        have : α * poleBlaschke a z + β = 0 := by simpa [poleBlaschke_apply] using hRz0
        exact hRz this
      have hfac_lt : ∀ k : Fin n, ‖1 - starRingEnd ℂ (a k) * w‖ < ‖w - a k‖ := by
        intro k
        have hid := Complex.norm_one_sub_conj_mul_sq_sub_norm_sub_sq (a k) w
        have h1a : 1 - ‖a k‖ ^ 2 < 0 := by nlinarith [ha k]
        have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
        have hsq : ‖1 - starRingEnd ℂ (a k) * w‖ ^ 2 < ‖w - a k‖ ^ 2 := by
          nlinarith [mul_neg_of_neg_of_pos h1a h1w]
        nlinarith [norm_nonneg (1 - starRingEnd ℂ (a k) * w), norm_nonneg (w - a k)]
      have hlt := (finset_prod_lt_prod_of_nonneg (Finset.univ : Finset (Fin n))
        ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ (fun k _ ↦ norm_nonneg _)
        (fun k _ ↦ hfac_lt k)).2
      exact hlt.ne hprod_eq
    · exact hw_eq
    · exfalso
      have hn_pos : 0 < n := by
        by_contra! hn0
        have hn_zero : n = 0 := Nat.le_zero.mp hn0
        subst hn_zero
        have hRz0 : α + β = 0 := by simpa [p] using hev
        have : α * poleBlaschke a z + β = 0 := by simpa [poleBlaschke_apply] using hRz0
        exact hRz this
      have hfac_gt : ∀ k : Fin n, ‖w - a k‖ < ‖1 - starRingEnd ℂ (a k) * w‖ := by
        intro k
        have hid := Complex.norm_one_sub_conj_mul_sq_sub_norm_sub_sq (a k) w
        have h1a : 1 - ‖a k‖ ^ 2 < 0 := by nlinarith [ha k]
        have h1w : 1 - ‖w‖ ^ 2 < 0 := by nlinarith [norm_nonneg w]
        have hsq : ‖w - a k‖ ^ 2 < ‖1 - starRingEnd ℂ (a k) * w‖ ^ 2 := by
          nlinarith [mul_pos_of_neg_of_neg h1a h1w]
        nlinarith [norm_nonneg (1 - starRingEnd ℂ (a k) * w), norm_nonneg (w - a k)]
      have hlt := (finset_prod_lt_prod_of_nonneg (Finset.univ : Finset (Fin n))
        ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ (fun k _ ↦ norm_nonneg _)
        (fun k _ ↦ hfac_gt k)).2
      exact hlt.ne hprod_eq.symm
  have haz : ∀ k, z ≠ a k := fun k ↦ ne_of_one_lt_norm hz (ha k)
  have hpz : p.eval z ≠ 0 := by
    intro h0
    have h1 := hp_rat z haz
    rw [rationalFunc_apply, h0, zero_div] at h1
    exact hRz h1.symm
  have hrot_eq : fnRotSpeed (rationalFunc p a) z =
      ((n : ℝ) - (n : ℝ) + fnRotSpeed (poleBlaschke a) z) / 2 := by
    have hge := rational_rotSpeed_ge hp_ne_and_deg.2 hp_ne_and_deg.1 ha
      (fun w hw ↦ (hroots_eq_one w hw).le) hz hpz
    have hle := rational_rotSpeed_le hp_ne_and_deg.2 hp_ne_and_deg.1 ha
      (fun w hw ↦ (hroots_eq_one w hw).ge) hz hpz
    linarith
  exact ⟨hp_ne_and_deg.1, hp_ne_and_deg.2, hroots_eq_one, hpz, hp_rat, hrot_eq⟩

/-! ### Joint non-vacuity witnesses -/

/-- Joint non-vacuity witness for the polynomial rotation theorems on
$P(z) = (z - 1/2)(z + i)$ of degree $n = 2$ at $z_0 = 1$ with $\alpha = \pi / 4$ and
$\beta = 3 \pi / 4$: $P$ is non-monomial with $\|c_0\| \ne \|c_2\|$, has mixed interior root $1/2$
and boundary root $-i$, satisfies all standing hypotheses of the polynomial rotation bounds
simultaneously, and achieves $\Lambda(P, 1) = 3 > 0$. -/
theorem joint_witness_polynomial :
    let p : ℂ[X] :=
      (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) * (Polynomial.X + Polynomial.C Complex.I)
    let n : ℕ := 2
    let z₀ : ℂ := 1
    let α : ℝ := Real.pi / 4
    let β : ℝ := 3 * Real.pi / 4
    1 ≤ n ∧ p.natDegree = n ∧ p ≠ 0 ∧ p.coeff 0 ≠ 0 ∧ p.coeff 1 ≠ 0 ∧
      ‖p.coeff 0‖ ≠ ‖p.coeff n‖ ∧ (∀ w ∈ p.roots, ‖w‖ ≤ 1) ∧
      (∃ w₁ ∈ p.roots, ‖w₁‖ < 1) ∧ (∃ w₂ ∈ p.roots, ‖w₂‖ = 1) ∧
      ‖z₀‖ = 1 ∧ p.eval z₀ ≠ 0 ∧ 0 < α ∧ α < π ∧ 0 < β ∧ β < π ∧
      (∀ ζ ∈ Complex.unitCircleArc z₀ α, p.eval ζ ≠ 0) ∧
      (∀ t ∈ Set.Ioo (-α) α, |arcIncrement p n z₀ t| ≤ β) ∧
      lambdaRot p n z₀ = 3 := by
  intro p n z₀ α β
  have hp1_monic : (Polynomial.X - Polynomial.C (1 / 2 : ℂ)).Monic :=
    Polynomial.monic_X_sub_C _
  have hp2_monic : (Polynomial.X + Polynomial.C Complex.I).Monic := by
    simpa [sub_neg_eq_add] using Polynomial.monic_X_sub_C (-Complex.I)
  have hp1_ne : Polynomial.X - Polynomial.C (1 / 2 : ℂ) ≠ 0 := hp1_monic.ne_zero
  have hp2_ne : Polynomial.X + Polynomial.C Complex.I ≠ 0 := hp2_monic.ne_zero
  have hp0 : p ≠ 0 := mul_ne_zero hp1_ne hp2_ne
  have hp_deg : p.natDegree = 2 := by
    change ((Polynomial.X - Polynomial.C (1 / 2 : ℂ)) *
      (Polynomial.X + Polynomial.C Complex.I)).natDegree = 2
    rw [Polynomial.natDegree_mul hp1_ne hp2_ne, Polynomial.natDegree_X_sub_C,
      show Polynomial.X + Polynomial.C Complex.I = Polynomial.X - Polynomial.C (-Complex.I) by
        simp [sub_neg_eq_add],
      Polynomial.natDegree_X_sub_C]
  have hp_roots : p.roots = {(1 / 2 : ℂ), -Complex.I} := by
    change ((Polynomial.X - Polynomial.C (1 / 2 : ℂ)) *
      (Polynomial.X + Polynomial.C Complex.I)).roots = {(1 / 2 : ℂ), -Complex.I}
    rw [Polynomial.roots_mul hp0, Polynomial.roots_X_sub_C,
      show Polynomial.X + Polynomial.C Complex.I = Polynomial.X - Polynomial.C (-Complex.I) by
        simp [sub_neg_eq_add],
      Polynomial.roots_X_sub_C]
    rfl
  have hp_eq : p = Polynomial.X ^ 2 + Polynomial.C (Complex.I - 1 / 2) * Polynomial.X +
      Polynomial.C (-Complex.I / 2) := by
    dsimp [p]
    rw [show -Complex.I / 2 = -(1 / 2 : ℂ) * Complex.I by ring, map_sub, map_mul, map_neg]
    ring
  have hc0 : p.coeff 0 = -Complex.I / 2 := by
    rw [hp_eq]
    simp [Polynomial.coeff_X_pow]
  have hc1 : p.coeff 1 = Complex.I - 1 / 2 := by
    rw [hp_eq]
    simp [Polynomial.coeff_X_pow]
  have hc2 : p.coeff 2 = 1 := by
    rw [← hp_deg]
    exact (hp1_monic.mul hp2_monic).leadingCoeff
  have hc0_ne : p.coeff 0 ≠ 0 := by
    rw [hc0]
    norm_num [Complex.ext_iff]
  have hc1_ne : p.coeff 1 ≠ 0 := by
    rw [hc1]
    norm_num [Complex.ext_iff]
  have hc_norm_ne : ‖p.coeff 0‖ ≠ ‖p.coeff n‖ := by
    change ‖p.coeff 0‖ ≠ ‖p.coeff 2‖
    rw [hc0, hc2, norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat, norm_one]
    norm_num
  have hroots_le : ∀ w ∈ p.roots, ‖w‖ ≤ 1 := by
    intro w hw
    rw [hp_roots, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> norm_num
  have hw1 : ∃ w₁ ∈ p.roots, ‖w₁‖ < 1 := ⟨1 / 2, by simp [hp_roots], by norm_num⟩
  have hw2 : ∃ w₂ ∈ p.roots, ‖w₂‖ = 1 := ⟨-Complex.I, by simp [hp_roots], by simp⟩
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt : α < π := by dsimp [α]; linarith [Real.pi_pos]
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hβ_lt : β < π := by dsimp [β]; linarith [Real.pi_pos]
  have hnozero : ∀ ζ ∈ Complex.unitCircleArc z₀ α, p.eval ζ ≠ 0 := by
    intro ζ hζ hev
    have hmem : ζ ∈ p.roots := (Polynomial.mem_roots hp0).mpr hev
    rw [hp_roots, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · have := hζ.1
      norm_num at this
    · have harg := hζ.2
      dsimp [z₀, α] at harg
      rw [div_one, Complex.arg_neg_I, abs_neg, abs_of_pos Real.pi_div_two_pos] at harg
      linarith [Real.pi_pos]
  have hpz₀ : p.eval z₀ ≠ 0 := hnozero z₀ (Complex.mem_unitCircleArc_self norm_one hα_pos)
  have hlam_formula : ∀ {z : ℂ}, ‖z‖ = 1 → p.eval z ≠ 0 →
      lambdaRot p n z = (3 / 4 : ℝ) / ‖z - (1 / 2 : ℂ)‖ ^ 2 := by
    intro z hz hpz
    have hdiff := rotSpeed_sub_half_deg_eq_sum hp_deg hp0 hz hpz
    rw [hp_roots, Multiset.insert_eq_cons] at hdiff
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton] at hdiff
    have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
    have hni : ‖(-Complex.I : ℂ)‖ ^ 2 = 1 := by simp
    rw [hhalf, hni, sub_self, zero_div, add_zero, rotSpeed_def] at hdiff
    rw [lambdaRot_def, rotSpeed_def]
    change 2 * (z * p.derivative.eval z / p.eval z).re - (2 : ℝ) =
      (3 / 4 : ℝ) / ‖z - (1 / 2 : ℂ)‖ ^ 2
    have hsum : (z * p.derivative.eval z / p.eval z).re =
        (2 : ℝ) / 2 + (1 - 1 / 4 : ℝ) / (2 * ‖z - (1 / 2 : ℂ)‖ ^ 2) := by
      linarith
    rw [hsum]
    ring
  have hinc_le : ∀ t ∈ Set.Ioo (-α) α, |arcIncrement p n z₀ t| ≤ β := by
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-α) α := ⟨by linarith, hα_pos⟩
    have huIcc : Set.uIcc (0 : ℝ) t ⊆ Set.Ioo (-α) α :=
      (convex_Ioo (-α) α).ordConnected.uIcc_subset h0_mem ht
    have hbd : ∀ s ∈ Ι (0 : ℝ) t,
        ‖lambdaRot p n (z₀ * Complex.exp ((s : ℂ) * Complex.I))‖ ≤ 3 := by
      intro s hs
      have hs_mem : s ∈ Set.Ioo (-α) α := huIcc (Set.uIoc_subset_uIcc hs)
      have hmem := exp_mul_I_mem_arc_of_mem_Ioo norm_one hα_lt hs_mem
      have hnorm : ‖z₀ * Complex.exp ((s : ℂ) * Complex.I)‖ = 1 := hmem.1
      have hne : p.eval (z₀ * Complex.exp ((s : ℂ) * Complex.I)) ≠ 0 := hnozero _ hmem
      rw [hlam_formula hnorm hne, Real.norm_of_nonneg (by positivity)]
      have htri : (1 / 2 : ℝ) ≤ ‖z₀ * Complex.exp ((s : ℂ) * Complex.I) - (1 / 2 : ℂ)‖ := by
        have h := norm_sub_norm_le (z₀ * Complex.exp ((s : ℂ) * Complex.I)) (1 / 2 : ℂ)
        rw [hnorm] at h
        norm_num at h ⊢
        linarith
      have hsq : (1 / 4 : ℝ) ≤ ‖z₀ * Complex.exp ((s : ℂ) * Complex.I) - (1 / 2 : ℂ)‖ ^ 2 := by
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, ← arcIncrement_def, sub_zero] at hint_le
    have habs_t : |t| ≤ α := (abs_lt.mpr ht).le
    exact hint_le.trans (by dsimp [α, β] at habs_t ⊢; nlinarith)
  have hlam1 : lambdaRot p n z₀ = 3 := by
    rw [hlam_formula norm_one hpz₀]
    norm_num [z₀]
  exact ⟨by omega, hp_deg, hp0, hc0_ne, hc1_ne, hc_norm_ne, hroots_le, hw1, hw2, norm_one,
    hpz₀, hα_pos, hα_lt, hβ_pos, hβ_lt, hnozero, hinc_le, hlam1⟩

/-- Joint non-vacuity witness for the rational-function rotation bounds on concrete degree-1
rational functions with pole `a 0 = 2`: strict lower-bound attainment on $(z - 1/2)/(z - 2)$,
strict upper-bound attainment on $(z - 3)/(z - 2)$, and exact equality attainment on
$B(z) + i$ at $z = 1$. -/
theorem joint_witness_rational :
    let p₁ : ℂ[X] := Polynomial.X - Polynomial.C (1 / 2 : ℂ)
    let p₂ : ℂ[X] := Polynomial.X - Polynomial.C (3 : ℂ)
    let a : Fin 1 → ℂ := fun _ ↦ (2 : ℂ)
    let z : ℂ := 1
    p₁.natDegree = 1 ∧ p₁ ≠ 0 ∧ (∀ k, 1 < ‖a k‖) ∧ (∀ α ∈ p₁.roots, ‖α‖ ≤ 1) ∧
      ‖z‖ = 1 ∧ p₁.eval z ≠ 0 ∧
      ((1 : ℝ) - (1 : ℝ) + fnRotSpeed (poleBlaschke a) z) / 2 ≤
        fnRotSpeed (rationalFunc p₁ a) z ∧
      fnRotSpeed (rationalFunc p₁ a) z = 3 ∧
    p₂.natDegree = 1 ∧ p₂ ≠ 0 ∧ (∀ α ∈ p₂.roots, 1 ≤ ‖α‖) ∧ p₂.eval z ≠ 0 ∧
      fnRotSpeed (rationalFunc p₂ a) z ≤
        ((1 : ℝ) - (1 : ℝ) + fnRotSpeed (poleBlaschke a) z) / 2 ∧
      fnRotSpeed (rationalFunc p₂ a) z = 1 / 2 ∧
    fnRotSpeed (poleBlaschke a) z = 3 ∧
      fnRotSpeed (fun w ↦ (1 : ℂ) * poleBlaschke a w + Complex.I) z =
        ((1 : ℝ) - (1 : ℝ) + fnRotSpeed (poleBlaschke a) z) / 2 := by
  intro p₁ p₂ a z
  have hp₁_deg : p₁.natDegree = 1 := Polynomial.natDegree_X_sub_C _
  have hp₂_deg : p₂.natDegree = 1 := Polynomial.natDegree_X_sub_C _
  have hp₁_0 : p₁ ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hp₂_0 : p₂ ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have ha : ∀ k : Fin 1, 1 < ‖a k‖ := fun _ ↦ by dsimp [a]; norm_num
  have hp₁_roots : ∀ α ∈ p₁.roots, ‖α‖ ≤ 1 := fun α hα ↦ by
    rw [Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hα
    rw [hα]
    norm_num
  have hp₂_roots : ∀ α ∈ p₂.roots, 1 ≤ ‖α‖ := fun α hα ↦ by
    rw [Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hα
    rw [hα]
    norm_num
  have hp₁_z : p₁.eval z ≠ 0 := by dsimp [p₁, z]; norm_num
  have hp₂_z : p₂.eval z ≠ 0 := by dsimp [p₂, z]; norm_num
  have haz : ∀ k : Fin 1, z ≠ a k := fun _ ↦ by dsimp [z, a]; norm_num
  have hB_speed : fnRotSpeed (poleBlaschke a) z = 3 := by
    rw [fnRotSpeed_poleBlaschke_eq norm_one haz]
    dsimp [a, z]
    norm_num
  have hR₁_speed : fnRotSpeed (rationalFunc p₁ a) z = 3 := by
    rw [fnRotSpeed_rationalFunc_eq hp₁_z haz, rotSpeed_apply]
    have hd1 : p₁.derivative = 1 := by simp [p₁]
    dsimp [p₁, a, z]
    rw [hd1]
    norm_num
  have hR₂_speed : fnRotSpeed (rationalFunc p₂ a) z = 1 / 2 := by
    rw [fnRotSpeed_rationalFunc_eq hp₂_z haz, rotSpeed_apply]
    have hd2 : p₂.derivative = 1 := by simp [p₂]
    dsimp [p₂, a, z]
    rw [hd2]
    norm_num
  have hge := rational_rotSpeed_ge hp₁_deg hp₁_0 ha hp₁_roots norm_one hp₁_z
  have hle := rational_rotSpeed_le hp₂_deg hp₂_0 ha hp₂_roots norm_one hp₂_z
  have hB1 : poleBlaschke a z = 1 := by
    dsimp [poleBlaschke, a, z]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, map_ofNat]
    norm_num
  have hRz : (1 : ℂ) * poleBlaschke a z + Complex.I ≠ 0 := by
    rw [hB1, mul_one]
    norm_num [Complex.ext_iff]
  have heq := rational_rotSpeed_eq_of_linComb_poleBlaschke ha (α := 1) (β := Complex.I)
    (by simp) norm_one hRz
  exact ⟨hp₁_deg, hp₁_0, ha, hp₁_roots, norm_one, hp₁_z, by simpa [z] using hge, hR₁_speed,
    hp₂_deg, hp₂_0, hp₂_roots, hp₂_z, by simpa [z] using hle, hR₂_speed, hB_speed,
    by simpa [z] using heq⟩

end Papers.arxiv_2102_01376
