module

public import Papers.arxiv_2106_11224.CoupledParabolicODE

import PaperLib.Analysis.PDE.SemilinearParabolicODE.Witnesses
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dashkovskiy, Vitalii Slynko,
   "Dwell-time stability conditions for infinite dimensional impulsive systems",
   arXiv:2106.11224v1, https://arxiv.org/abs/2106.11224. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Nonlinear Coupled Parabolic--ODE System: $L^2 \times \mathbb{R}$ Energy Bound

Formalization of Proposition 2 (`\label{prop2}`, `\eqref{App1}`) and Corollary 1
from Section 5 and Appendix Sections 7.1--7.2 of Dashkovskiy and Slynko (`arXiv:2106.11224v1`),
establishing the $L^2 \times \mathbb{R}$ quadratic Lie-derivative bound for
$U(x, y) = \|x\|_{L^2(0, l)}^2 + y^2$ and finite-horizon $L^2 \times \mathbb{R}$ boundedness of
classical solutions.

All declarations in this module—including `proposition2_hasLieDerivAt` along the global
evolution cocycle `coupledFlow`—are proved unconditionally under standard Lean axioms.

## Main declarations

* `uL2`, `tildeA0`, `tildeA0MaxEig`, `uDot`: the $L^2 \times \mathbb{R}$ energy functional
  $U(x, y)$, the symmetric $2 \times 2$ matrix $\widetilde{A}_0$, its maximal eigenvalue, and the
  continuous extension $\dot{U}(x, y, \xi)$.
* `hasDerivAt_U_coupled`, `proposition2_hasLieDerivAt`: classical time derivative of $U$ along
  solutions and right-hand Lie derivative along `coupledFlow`.
* `proposition2`, `proposition2_le_pi`, `proposition2_gt_pi_counterexample`: unconditional sharp
  $L^2 \times \mathbb{R}$ bound, literal $U_1$-norm specialization for $l \le \pi$, and explicit
  counterexample at $l = 4\pi$ refuting the literal $U_1$-norm bound when $l > \pi$.
* `corollary1`: finite-horizon uniform boundedness in $\widehat{X} = L^2(0, l) \times \mathbb{R}$.

## Source correspondence

* `ISS-2.tex` (`arXiv:2106.11224v1`, Section 5 & Appendix 7.1--7.2):
  * Proposition 2 (`\label{prop2}`, `\eqref{App1}`): `uL2`, `tildeA0`, `tildeA0MaxEig`, `uDot`,
    `hasDerivAt_U_coupled`, `proposition2_hasLieDerivAt`, `proposition2`, `proposition2_le_pi`,
    `proposition2_gt_pi_counterexample`.
  * Corollary 1: `corollary1`.

## Formalization notes

* In Proposition 2 (`\label{prop2}`, `\eqref{App1}`, `ISS-2.tex:1105,1267`), the paper bounds
  `ε⁻¹ * (‖ξ₁‖_{L²}² + ξ₂²)` by `ε⁻¹ * ‖ξ‖_{U₁}²` (`U₁ = H₀¹(0, l) × ℝ`). That step holds for
  `l ≤ π` (`proposition2_le_pi`) via `‖ξ₁‖_{L²} ≤ (l / π) * ‖ξ₁‖_{H₀¹}`, whereas for `l > π` the
  literal `‖ξ‖_{U₁}²` bound can fail (`proposition2_gt_pi_counterexample` at `l = 4π`);
  `proposition2` states the unconditionally valid `L² × ℝ` input bound.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2106_11224

open Filter Matrix MeasureTheory Metric Set SemilinearParabolicODE TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Matrix Real Topology
open intervalIntegral

section L2EnergyBound

/-- Auxiliary $L^2 \times \mathbb{R}$ functional `U(x, y) = ‖x‖_{L²}² + y²` (`ISS-2.tex:1097`). -/
def uL2 (l : ℝ) (z : CoupledState l) : ℝ :=
  ‖dirichletH10ToL2L l z.ofLp.1‖ ^ 2 + z.ofLp.2 ^ 2

theorem uL2_def (l : ℝ) (z : CoupledState l) :
    uL2 l z = ‖dirichletH10ToL2L l z.ofLp.1‖ ^ 2 + z.ofLp.2 ^ 2 := rfl

/-- Symmetric $2\times 2$ matrix $\widetilde{A}_0$ (`ISS-2.tex:1112`). -/
def tildeA0 {l : ℝ} (P : CoupledParabolicSystem l) : Matrix (Fin 2) (Fin 2) ℝ :=
  symMat2 (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2) ‖dirichletH10ToL2L l P.B + P.D‖ (2 * P.c ^ 2)

theorem tildeA0_def {l : ℝ} (P : CoupledParabolicSystem l) :
    tildeA0 P = symMat2 (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
      ‖dirichletH10ToL2L l P.B + P.D‖ (2 * P.c ^ 2) := rfl

/-- Largest eigenvalue $\lambda_{\max}(\widetilde{A}_0)$ of `tildeA0 P`. -/
def tildeA0MaxEig {l : ℝ} (P : CoupledParabolicSystem l) : ℝ :=
  symMat2MaxEig (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2) ‖dirichletH10ToL2L l P.B + P.D‖ (2 * P.c ^ 2)

/-- Continuous extension of the time derivative $\dot{U}(x, y, \xi)$ of `uL2 l` to
$(x, y, \xi) \in H_0^1(0, l) \times \mathbb{R} \times U_1$. -/
def uDot {l : ℝ} (P : CoupledParabolicSystem l) (x : DirichletH10Space l) (y : ℝ)
    (ξ : CoupledState l) : ℝ :=
  -2 * P.a ^ 2 * ‖x‖ ^ 2 +
    2 * ⟪dirichletH10ToL2L l x,
      dirichletH10ToL2L l (compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x) +
        y • dirichletH10ToL2L l P.B + dirichletH10ToL2L l ξ.ofLp.1⟫_ℝ +
    2 * y * (P.c ^ 2 * y + (∫ z in (0 : ℝ)..l, P.D z * dirichletH10ToL2L l x z) + ξ.ofLp.2)

theorem uDot_def {l : ℝ} (P : CoupledParabolicSystem l) (x : DirichletH10Space l) (y : ℝ)
    (ξ : CoupledState l) :
    uDot P x y ξ =
      -2 * P.a ^ 2 * ‖x‖ ^ 2 +
        2 * ⟪dirichletH10ToL2L l x,
          dirichletH10ToL2L l (compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x) +
            y • dirichletH10ToL2L l P.B + dirichletH10ToL2L l ξ.ofLp.1⟫_ℝ +
        2 * y *
          (P.c ^ 2 * y + (∫ z in (0 : ℝ)..l, P.D z * dirichletH10ToL2L l x z) + ξ.ofLp.2) := rfl

private theorem continuous_uDot_state {l : ℝ} (P : CoupledParabolicSystem l)
    (ξ : CoupledState l) :
    Continuous (fun z : CoupledState l ↦ uDot P z.ofLp.1 z.ofLp.2 ξ) := by
  have hfst : Continuous (fun z : CoupledState l ↦ z.ofLp.1) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hsnd : Continuous (fun z : CoupledState l ↦ z.ofLp.2) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hcomp : Continuous (fun x : DirichletH10Space l ↦
      compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x) := by
    rw [continuous_iff_continuousAt]; intro xStar
    obtain ⟨L_Φ, hL_Φ, hΦ_lip⟩ := compContDiffDirichletH10_lipschitzOn P (‖xStar‖ + 1)
    rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨min 1 (ε / (L_Φ + 1)), by positivity, fun x hx ↦ ?_⟩
    rw [dist_eq_norm] at hx ⊢
    have hx_le : ‖x‖ ≤ ‖xStar‖ + 1 := by
      linarith [norm_sub_norm_le x xStar, hx.le.trans (min_le_left _ _)]
    have hpos : 0 < L_Φ + 1 := by positivity
    calc ‖compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x -
          compContDiffDirichletH10 P.hl P.hΦ P.phi_zero xStar‖
        ≤ L_Φ * ‖x - xStar‖ := hΦ_lip x xStar hx_le (by linarith)
      _ ≤ L_Φ * (ε / (L_Φ + 1)) := mul_le_mul_of_nonneg_left (hx.le.trans (min_le_right _ _)) hL_Φ
      _ < (L_Φ + 1) * (ε / (L_Φ + 1)) := mul_lt_mul_of_pos_right (lt_add_one L_Φ) (div_pos hε hpos)
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  have heq : (fun z : CoupledState l ↦ uDot P z.ofLp.1 z.ofLp.2 ξ) =
      fun z ↦ -2 * P.a ^ 2 * ‖z.ofLp.1‖ ^ 2 +
        2 * ⟪dirichletH10ToL2L l z.ofLp.1,
          dirichletH10ToL2L l (compContDiffDirichletH10 P.hl P.hΦ P.phi_zero z.ofLp.1) +
            z.ofLp.2 • dirichletH10ToL2L l P.B + dirichletH10ToL2L l ξ.ofLp.1⟫_ℝ +
        2 * z.ofLp.2 *
          (P.c ^ 2 * z.ofLp.2 + ⟪P.D, dirichletH10ToL2L l z.ofLp.1⟫_ℝ + ξ.ofLp.2) := by
    ext z; simp only [uDot, l2_integral_eq_inner P.hl]
  rw [heq]
  exact ((continuous_const.mul (hfst.norm.pow 2)).add
    (continuous_const.mul (Continuous.inner ((dirichletH10ToL2L l).continuous.comp hfst)
      ((((dirichletH10ToL2L l).continuous.comp (hcomp.comp hfst)).add
        (hsnd.smul continuous_const)).add continuous_const)))).add
    ((continuous_const.mul hsnd).mul
      (((continuous_const.mul hsnd).add
        (continuous_const.inner ((dirichletH10ToL2L l).continuous.comp hfst))).add
          continuous_const))

/-- Derivative of $t \mapsto U(x(t), y(t))$ along any classical solution of `\eqref{ExamplCD}` at
interior times $t \in (t_0, T)$. -/
theorem hasDerivAt_U_coupled {l t₀ : ℝ} {T : WithTop ℝ}
    (P : CoupledParabolicSystem l) (d₁ : CoupledSignal l)
    {x₀ : DirichletH10Space l} {y₀ : ℝ} {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}
    (hsol : IsClassicalCoupledParabolicODESol l P.a P.c t₀ T
      (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) x₀ y₀ x y)
    {t : ℝ} (ht₀ : t₀ < t) (htT : (t : WithTop ℝ) < T) :
    HasDerivAt (fun s ↦ ‖dirichletH10ToL2L l (x s)‖ ^ 2 + y s ^ 2)
      (uDot P (x t) (y t) (coupledEval₁ d₁ t)) t := by
  obtain ⟨w, hxw, hpde, hode⟩ := hsol.evolution_at ht₀ htT
  have hx_l2 : HasDerivAt (fun s ↦ dirichletH10ToL2L l (x s))
      (dirichletH10ToL2L l (deriv x t)) t :=
    (dirichletH10ToL2L l).hasFDerivAt.comp_hasDerivAt t (hsol.hasDerivAt_x ht₀ htT)
  have hx_sq : HasDerivAt (fun s ↦ ‖dirichletH10ToL2L l (x s)‖ ^ 2)
      (2 * ⟪dirichletH10ToL2L l (x t), dirichletH10ToL2L l (deriv x t)⟫_ℝ) t := by
    convert (HasDerivAt.inner ℝ hx_l2 hx_l2) using 1
    · ext s; exact (real_inner_self_eq_norm_sq _).symm
    · rw [real_inner_comm (dirichletH10ToL2L l (deriv x t))]; ring
  have hy_sq : HasDerivAt (fun s ↦ y s ^ 2) (2 * y t * deriv y t) t := by
    convert ((hsol.hasDerivAt_y ht₀ htT).fun_pow 2) using 1; ring
  have hibp : ⟪dirichletH10ToL2L l (x t), W1p.gradient (Wkp.derivW1pL 0 l 2 w)⟫_ℝ = -‖x t‖ ^ 2 := by
    rw [real_inner_comm, wkp_inner_eq_integral P.hl w (dirichletH10ToL2L l (x t))]
    have h1 := wkp_dirichlet_ibp_dirichletH10Space P.hl hxw (x t)
    rw [real_inner_self_eq_norm_sq] at h1; linarith
  have hderiv_eq :
      2 * ⟪dirichletH10ToL2L l (x t), dirichletH10ToL2L l (deriv x t)⟫_ℝ + 2 * y t * deriv y t =
        uDot P (x t) (y t) (coupledEval₁ d₁ t) := by
    rw [hpde, hode, coupledForcing₁_apply, coupledForcing₂_apply, map_add, map_add, map_smul,
      inner_add_right, inner_smul_right, hibp]
    dsimp [uDot]; ring
  exact hderiv_eq ▸ hx_sq.add hy_sq

/-- **Proposition 2 (Lie derivative identity)**: for every `(z, ξ) ∈ X × U₁`, the right-hand Lie
derivative of `uL2 l` along `coupledFlow P` at `(z, ξ)` exists and equals
`uDot P z.ofLp.1 z.ofLp.2 ξ`. -/
theorem proposition2_hasLieDerivAt {l : ℝ} (P : CoupledParabolicSystem l) (z ξ : CoupledState l) :
    HasLieDerivAt coupledConstSig (coupledFlow P) (uL2 l) z ξ (uDot P z.ofLp.1 z.ofLp.2 ξ) := by
  let d₁ := coupledConstSig ξ
  let x := fun s ↦ (coupledFlow P s 0 z d₁).ofLp.1
  let y := fun s ↦ (coupledFlow P s 0 z d₁).ofLp.2
  have hsol := coupledFlow_isSol P 0 z d₁
  let f : ℝ → ℝ := fun s ↦ uL2 l (coupledFlow P s 0 z d₁)
  let f' : ℝ → ℝ := fun s ↦ uDot P (x s) (y s) ξ
  have hf_cont : ContinuousOn f (Ici 0) :=
    (((dirichletH10ToL2L l).continuous.comp_continuousOn
      (hsol.continuousOn_x.mono fun _ h ↦ ⟨h, WithTop.coe_lt_top _⟩)).norm.pow 2).add
      ((hsol.continuousOn_y.mono fun _ h ↦ ⟨h, WithTop.coe_lt_top _⟩).pow 2)
  have hf_mvt : ∀ t : ℝ, 0 < t → ∃ s ∈ Ioo 0 t,
      f' s = (uL2 l (coupledFlow P t 0 z d₁) - uL2 l z) / t := fun t ht ↦ by
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope f f' ht (hf_cont.mono Icc_subset_Ici_self)
      fun s hs ↦ by
        simpa only [f, f', x, y, d₁, uL2, coupledEval₁_coupledConstSig] using
          hasDerivAt_U_coupled P d₁ hsol hs.1 (WithTop.coe_lt_top s)
    have h0 : f 0 = uL2 l z := by
      dsimp [f]; rw [(coupledFlow_isContinuousDynSysWithInputs P).init 0 z d₁]
    rw [sub_zero, h0] at hslope; exact ⟨s, hs, hslope⟩
  have hs_ex : ∀ t : ℝ, ∃ s : ℝ, 0 < t →
      s ∈ Ioo 0 t ∧ f' s = (uL2 l (coupledFlow P t 0 z d₁) - uL2 l z) / t := fun t ↦ by
    by_cases ht : 0 < t
    · obtain ⟨s, hs, h⟩ := hf_mvt t ht; exact ⟨s, fun _ ↦ ⟨hs, h⟩⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose s hs using hs_ex
  have hs_tend : Tendsto s (𝓝[>] 0) (𝓝[≥] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ⟨ε, hε, fun {t} ht hdist ↦ ?_⟩,
      eventually_nhdsWithin_of_forall fun t ht ↦ (hs t ht).1.1.le⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hs t ht).1.1]
    rw [Real.dist_eq, sub_zero, abs_of_pos ht] at hdist
    exact (hs t ht).1.2.trans hdist
  have hf'_cont : ContinuousWithinAt f' (Ici 0) 0 :=
    (continuous_uDot_state P ξ).continuousAt.comp_continuousWithinAt
      (coupledFlow_continuousOn_Ici P 0 z d₁ 0 le_rfl)
  have h0_eq : f' 0 = uDot P z.ofLp.1 z.ofLp.2 ξ := by
    change uDot P (coupledFlow P 0 0 z d₁).ofLp.1 (coupledFlow P 0 0 z d₁).ofLp.2 ξ = _
    rw [(coupledFlow_isContinuousDynSysWithInputs P).init 0 z d₁]
  refine (h0_eq ▸ hf'_cont.tendsto.comp hs_tend).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hs t ht).2

/-- **Proposition 2 (`\label{prop2}`, unconditional sharp $L^2 \times \mathbb{R}$ bound)**:
for all `(x, y, ξ) ∈ H₀¹(0, l) × ℝ × U₁` and `ε > 0`,
`uDot P x y ξ ≤ ζᵀ (tildeA0 P + ε I) ζ + ε⁻¹ (‖ξ₁‖_{L²}² + ξ₂²)`, where
`ζ = ![‖x‖_{L²}, |y|]`. -/
theorem proposition2 {l : ℝ} (P : CoupledParabolicSystem l)
    (z ξ : CoupledState l) {ε : ℝ} (hε : 0 < ε) :
    let ζ : Fin 2 → ℝ := ![‖dirichletH10ToL2L l z.ofLp.1‖, |z.ofLp.2|]
    uDot P z.ofLp.1 z.ofLp.2 ξ ≤
      ζ ⬝ᵥ ((tildeA0 P + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ζ) +
        ε⁻¹ * (‖dirichletH10ToL2L l ξ.ofLp.1‖ ^ 2 + ξ.ofLp.2 ^ 2) := by
  dsimp only
  set x := z.ofLp.1; set y := z.ofLp.2
  set xL2 := dirichletH10ToL2L l x; set ξ₁L2 := dirichletH10ToL2L l ξ.ofLp.1
  rw [tildeA0_def, symMat2_add_smul_quad_eq, sq_abs]
  have h1 : -2 * P.a ^ 2 * ‖x‖ ^ 2 ≤ (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2) * ‖xL2‖ ^ 2 := by
    have hfr_sq : ‖xL2‖ ^ 2 ≤ (l / Real.pi) ^ 2 * ‖x‖ ^ 2 := by
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_dirichletH10ToL2L_le P.hl x) 2
    have hpi : (Real.pi / l) ^ 2 * ‖xL2‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hfr_sq (by positivity : 0 ≤ (Real.pi / l) ^ 2)
      have hcancel : (Real.pi / l) ^ 2 * ((l / Real.pi) ^ 2 * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by
        field_simp [P.hl.ne', Real.pi_ne_zero]
      linarith
    have hm := mul_le_mul_of_nonneg_left hpi (by positivity : 0 ≤ 2 * P.a ^ 2)
    have heq : 2 * P.a ^ 2 * ((Real.pi / l) ^ 2 * ‖xL2‖ ^ 2) =
        -((-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2) * ‖xL2‖ ^ 2) := by field_simp [P.hl.ne']
    rw [heq] at hm; linarith
  have hphi : ⟪xL2, dirichletH10ToL2L l (compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x)⟫_ℝ ≤
      0 := by
    rw [← l2_integral_eq_inner P.hl, intervalIntegral.integral_of_le P.hl.le,
      integral_Ioc_eq_integral_Ioo]
    have hae : (fun r ↦ xL2 r * dirichletH10ToL2L l
          (compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x) r)
        =ᵐ[volume.restrict (Ioo 0 l)] fun r ↦ xL2 r * P.Φ (xL2 r) := by
      filter_upwards [dirichletH10ToL2L_compContDiffDirichletH10_ae P.hl P.hΦ P.phi_zero x]
        with r hr
      rw [hr]
    rw [MeasureTheory.integral_congr_ae hae, ← neg_nonneg, ← MeasureTheory.integral_neg]
    exact MeasureTheory.integral_nonneg fun r ↦ neg_nonneg.mpr (P.hΦ_sign (xL2 r))
  have hBD : 2 * y * ⟪xL2, dirichletH10ToL2L l P.B⟫_ℝ +
      2 * y * (∫ r in (0 : ℝ)..l, P.D r * xL2 r) ≤
      2 * ‖dirichletH10ToL2L l P.B + P.D‖ * ‖xL2‖ * |y| := by
    rw [l2_integral_eq_inner P.hl, show 2 * y * ⟪xL2, dirichletH10ToL2L l P.B⟫_ℝ +
        2 * y * ⟪P.D, xL2⟫_ℝ = 2 * y * ⟪dirichletH10ToL2L l P.B + P.D, xL2⟫_ℝ by
      rw [inner_add_left, real_inner_comm xL2 (dirichletH10ToL2L l P.B)]; ring]
    have h_abs := le_abs_self (y * ⟪dirichletH10ToL2L l P.B + P.D, xL2⟫_ℝ); rw [abs_mul] at h_abs
    linarith [mul_le_mul_of_nonneg_left
      (abs_real_inner_le_norm (dirichletH10ToL2L l P.B + P.D) xL2) (by positivity : 0 ≤ 2 * |y|)]
  have hξ₁ := two_inner_le_eps hε xL2 ξ₁L2
  have hξ₂ : 2 * y * ξ.ofLp.2 ≤ ε * y ^ 2 + ε⁻¹ * ξ.ofLp.2 ^ 2 := by
    linarith [two_mul_le_eps hε y ξ.ofLp.2]
  have hexp : uDot P x y ξ = -2 * P.a ^ 2 * ‖x‖ ^ 2 +
      2 * ⟪xL2, dirichletH10ToL2L l (compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x)⟫_ℝ +
      (2 * y * ⟪xL2, dirichletH10ToL2L l P.B⟫_ℝ + 2 * y * (∫ r in (0 : ℝ)..l, P.D r * xL2 r)) +
      2 * ⟪xL2, ξ₁L2⟫_ℝ + 2 * P.c ^ 2 * y ^ 2 + 2 * y * ξ.ofLp.2 := by
    dsimp [uDot, xL2, ξ₁L2]; simp only [inner_add_right, inner_smul_right]; ring
  rw [hexp]; linarith

/-- **Proposition 2 ($l \le \pi$ specialization with `‖ξ‖_{U₁}²`)**: when `l ≤ π`,
`‖ξ₁‖_{L²} ≤ ‖ξ₁‖_{H₀¹}` yields the literal `ε⁻¹ * ‖ξ‖²` upper bound of `\eqref{App1}`. -/
theorem proposition2_le_pi {l : ℝ} (P : CoupledParabolicSystem l) (hl_pi : l ≤ Real.pi)
    (z ξ : CoupledState l) {ε : ℝ} (hε : 0 < ε) :
    let ζ : Fin 2 → ℝ := ![‖dirichletH10ToL2L l z.ofLp.1‖, |z.ofLp.2|]
    uDot P z.ofLp.1 z.ofLp.2 ξ ≤
      ζ ⬝ᵥ ((tildeA0 P + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ζ) + ε⁻¹ * ‖ξ‖ ^ 2 := by
  have hp := proposition2 P z ξ hε
  have hl2 : ‖dirichletH10ToL2L l ξ.ofLp.1‖ ≤ ‖ξ.ofLp.1‖ :=
    (norm_dirichletH10ToL2L_le P.hl ξ.ofLp.1).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one Real.pi_pos).mpr hl_pi))
  have hsq : ‖dirichletH10ToL2L l ξ.ofLp.1‖ ^ 2 + ξ.ofLp.2 ^ 2 ≤ ‖ξ‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖dirichletH10ToL2L l ξ.ofLp.1‖ ^ 2 + ξ.ofLp.2 ^ 2 ≤ ‖ξ.ofLp.1‖ ^ 2 + ‖ξ.ofLp.2‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hl2 2]
  linarith [mul_le_mul_of_nonneg_left hsq (inv_pos.mpr hε).le]

/-- **Sharpness / counterexample for literal `\eqref{App1}` when `l > π`**: for `l = 4π`,
`a = 1`, `c = 1`, `B = 0`, `D = 0`, `Φ = 0`, `ε = 1`, taking `x = sin(π z / l)`, `y = 0`, and
`ξ = (x, 0)` violates `uDot P x y ξ ≤ ζᵀ (tildeA0 P + ε I) ζ + ε⁻¹ ‖ξ‖_{U₁}²`. -/
theorem proposition2_gt_pi_counterexample :
    ∃ (P : CoupledParabolicSystem (4 * Real.pi)) (z ξ : CoupledState (4 * Real.pi)) (ε : ℝ),
      0 < P.a ∧ 0 < P.c ∧ 0 < ε ∧
      let ζ : Fin 2 → ℝ := ![‖dirichletH10ToL2L (4 * Real.pi) z.ofLp.1‖, |z.ofLp.2|]
      ζ ⬝ᵥ ((tildeA0 P + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ζ) + ε⁻¹ * ‖ξ‖ ^ 2 <
        uDot P z.ofLp.1 z.ofLp.2 ξ := by
  set l : ℝ := 4 * Real.pi
  have hl : 0 < l := by positivity
  let P : CoupledParabolicSystem l :=
    { hl := hl, a := 1, ha := one_ne_zero, c := 1, B := 0, D := 0,
      α := fun _ ↦ 1, hα := contDiffOn_const, β := 0, γ := 0, δ := 0,
      Φ := fun _ ↦ 0, hΦ := contDiff_const,
      hΦ_lip := by
        have hd : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext s; simp
        rw [hd]; exact (LipschitzWith.const (0 : ℝ)).locallyLipschitz,
      hΦ_deriv_nonpos := fun _ ↦ by simp, hΦ_sign := fun _ ↦ by simp }
  obtain ⟨φ₁, _, _, _, _, hφ₁_L2, hφ₁_H1, _, _⟩ :=
    prop_spo_linear_eigenmode_witness (l := l) (a := 1) hl one_ne_zero 1 0
  let z : CoupledState l := WithLp.toLp 2 (φ₁, 0)
  refine ⟨P, z, z, 1, one_pos, one_pos, one_pos, ?_⟩; dsimp only
  have hL2 : ‖dirichletH10ToL2L l φ₁‖ ^ 2 = 2 * Real.pi := by rw [hφ₁_L2]; dsimp [l]; ring
  have hH1 : ‖φ₁‖ ^ 2 = Real.pi / 8 := by
    rw [hφ₁_H1]; dsimp [l]; field_simp [Real.pi_ne_zero]; ring
  have hu : uDot P z.ofLp.1 z.ofLp.2 z = 15 / 4 * Real.pi := by
    have hcomp0 : compContDiffDirichletH10 P.hl P.hΦ P.phi_zero φ₁ = 0 := by
      have hrep : dirichletH10RepL P.hl (compContDiffDirichletH10 P.hl P.hΦ P.phi_zero φ₁) =
          dirichletH10RepL P.hl 0 := by
        ext r; rw [dirichletH10RepL_compContDiffDirichletH10, map_zero]; rfl
      rw [dirichletH10RepL_apply, dirichletH10RepL_apply] at hrep
      exact DirichletH10Space.ext
        (Subtype.ext (W1p.intervalRepresentativeL_injective (p := (2 : ENNReal)) P.hl hrep))
    dsimp [uDot, z, P]
    rw [hcomp0, map_zero, zero_smul, zero_add, zero_add, real_inner_self_eq_norm_sq, hL2, hH1]
    ring
  have hrhs : (![‖dirichletH10ToL2L l z.ofLp.1‖, |z.ofLp.2|] : Fin 2 → ℝ) ⬝ᵥ
      ((tildeA0 P + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
        ![‖dirichletH10ToL2L l z.ofLp.1‖, |z.ofLp.2|]) + (1 : ℝ)⁻¹ * ‖z‖ ^ 2 =
      15 / 8 * Real.pi := by
    rw [tildeA0_def, symMat2_add_smul_quad_eq]
    have hz_sq : ‖z‖ ^ 2 = Real.pi / 8 := by dsimp [z]; rw [coupledState_norm_sq, hH1]; ring
    dsimp [z, P]; rw [hL2, hz_sq]; field_simp [Real.pi_ne_zero]; ring
  rw [hu, hrhs]; linarith [Real.pi_pos]

/-- **Corollary 1**: every classical solution `(x, y)` of `\eqref{ExamplCD}` on a
bounded interval `[t₀, T)` with disturbance `d₁ ∈ 𝒰₁` remains uniformly bounded in
$\widehat X = L^2(0, l) \times \mathbb{R}$ on `[t₀, T)`. -/
theorem corollary1 {l : ℝ} (P : CoupledParabolicSystem l)
    {t₀ T : ℝ} (hT : t₀ < T) (d₁ : CoupledSignal l)
    {x₀ : DirichletH10Space l} {y₀ : ℝ} {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}
    (hsol : IsClassicalCoupledParabolicODESol l P.a P.c t₀ (T : WithTop ℝ)
      (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) x₀ y₀ x y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico t₀ T,
      ‖(WithLp.toLp 2 (dirichletH10ToL2L l (x t), y t) : L2State l)‖ ≤ C := by
  set K := max (tildeA0MaxEig P + 1) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set D_in := ((l / Real.pi) ^ 2 + 1) * ‖d₁‖ ^ 2
  set U₀ := ‖dirichletH10ToL2L l x₀‖ ^ 2 + y₀ ^ 2
  set C_sq := U₀ * Real.exp (K * (T - t₀)) + (D_in / K) * (Real.exp (K * (T - t₀)) - 1)
  have hC_sq : 0 ≤ C_sq := by
    have hexp : 1 ≤ Real.exp (K * (T - t₀)) := Real.one_le_exp (by nlinarith)
    dsimp [C_sq, U₀, D_in]; positivity
  refine ⟨Real.sqrt C_sq, Real.sqrt_nonneg _, fun t ht ↦ ?_⟩
  let u : ℝ → ℝ := fun s ↦ ‖dirichletH10ToL2L l (x s)‖ ^ 2 + y s ^ 2
  have hcont_u : ContinuousOn u (Icc t₀ t) := by
    have hsub : Icc t₀ t ⊆ {s : ℝ | t₀ ≤ s ∧ (s : WithTop ℝ) < (T : WithTop ℝ)} := fun s hs ↦
      ⟨hs.1, WithTop.coe_lt_coe.mpr (hs.2.trans_lt ht.2)⟩
    exact (((dirichletH10ToL2L l).continuous.comp_continuousOn
      (hsol.continuousOn_x.mono hsub)).norm.pow 2).add ((hsol.continuousOn_y.mono hsub).pow 2)
  have hex : ∀ s : ℝ, ∃ d : ℝ, s ∈ Ioo t₀ t → HasDerivAt u d s ∧ d ≤ K * u s + D_in := fun s ↦ by
    by_cases hs : s ∈ Ioo t₀ t
    · refine ⟨uDot P (x s) (y s) (coupledEval₁ d₁ s), fun _ ↦ ⟨hasDerivAt_U_coupled P d₁ hsol
        hs.1 (WithTop.coe_lt_coe.mpr (hs.2.trans ht.2)), ?_⟩⟩
      have hp := proposition2 P (WithLp.toLp 2 (x s, y s)) (coupledEval₁ d₁ s) one_pos
      dsimp only at hp; rw [tildeA0_def, symMat2_add_smul_quad_eq, sq_abs] at hp
      have hq := symMat2_quad_le_maxEig (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
        ‖dirichletH10ToL2L l P.B + P.D‖ (2 * P.c ^ 2) ‖dirichletH10ToL2L l (x s)‖ |y s|
      rw [sq_abs] at hq
      have hK_le : (tildeA0MaxEig P + 1) * (‖dirichletH10ToL2L l (x s)‖ ^ 2 + y s ^ 2) ≤
          K * (‖dirichletH10ToL2L l (x s)‖ ^ 2 + y s ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h1 : ‖dirichletH10ToL2L l (coupledEval₁ d₁ s).ofLp.1‖ ^ 2 ≤
          (l / Real.pi) ^ 2 * ‖d₁‖ ^ 2 := by
        rw [coupledSignal_norm_eq, coupledEval₁_apply]
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
          ((norm_dirichletH10ToL2L_le P.hl _).trans (mul_le_mul_of_nonneg_left
            ((coupledState_norm_fst_le _).trans (d₁.toBCF.norm_coe_le_norm s))
            (div_nonneg P.hl.le Real.pi_pos.le))) 2
      have h2 : (coupledEval₁ d₁ s).ofLp.2 ^ 2 ≤ ‖d₁‖ ^ 2 := by
        rw [coupledSignal_norm_eq, coupledEval₁_apply]
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          ((coupledState_abs_snd_le _).trans (d₁.toBCF.norm_coe_le_norm s)) 2
      dsimp [tildeA0MaxEig] at hK_le; dsimp [D_in, u] at *; linarith
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose u' hu' using hex
  have hgr := gronwall_of_continuousOn_Ico_hasDerivAt ht.1 hK hcont_u hu'
  have hu0 : u t₀ = U₀ := by dsimp [u, U₀]; rw [hsol.init_x, hsol.init_y]
  rw [hu0] at hgr
  have hexp_mono : Real.exp (K * (t - t₀)) ≤ Real.exp (K * (T - t₀)) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have hle_C : ‖(WithLp.toLp 2 (dirichletH10ToL2L l (x t), y t) : L2State l)‖ ^ 2 ≤
      Real.sqrt C_sq ^ 2 := by
    rw [l2State_norm_sq, Real.sq_sqrt hC_sq]; exact hgr.trans (by dsimp [C_sq]; gcongr)
  exact le_of_sq_le_sq hle_C (Real.sqrt_nonneg _)

end L2EnergyBound

end Papers.arxiv_2106_11224

end
