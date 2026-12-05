module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.SmoothCharacteristicFlow
public import TauCeti.Analysis.ODE.Gronwall.TwoSided

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Short-Time Linear Vlasov Transport Solver and $C^0$ Stability

This module constructs the short-time linear Vlasov transport solution `linearVlasovSol` via the
joint $C^1$ backward characteristic flow `ODE.nonautFlow` of `smoothCharField` and proves
existence, PDE satisfaction, $C^1$ bounds, support propagation (`linear_vlasov_solve`), and
Grönwall $C^0$ stability (`linear_vlasov_diff_le`) for Jang, Strain, and Wong (`arXiv:2111.04583`)
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».linearVlasovSol`, `Papers.«arxiv-2111.04583».linearVlasovSol_apply`:
  transport definition $f(t, r, p) = f^0(\Phi_{t \to 0}(r, p))$.
- `Papers.«arxiv-2111.04583».linearVlasovSol_c1_bounds_at`,
  `Papers.«arxiv-2111.04583».linearVlasovSol_vanish_derivs`:
  pointwise $C^1$ derivative formulas inside and outside the backward support box.
- `Papers.«arxiv-2111.04583».linear_vlasov_solve`:
  short-time linear Vlasov solver on $[0, T_0]$ ($0 < T_0 \le \delta_0 / 2$).
- `Papers.«arxiv-2111.04583».linear_vlasov_diff_le`:
  quantitative $C^0$ stability of `linearVlasovSol` with respect to electromagnetic fields.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff RealInnerProductSpace

/-- Short-time linear Vlasov transport solution $f(t, r, p) = f^0(\Phi_{t \to 0}(r, p))$ built
from the joint $C^1$ backward characteristic flow of `smoothCharField`. -/
def linearVlasovSol (r₁ r₂ p_max T₀ : ℝ) (Er Eθ Bbar : ℝ → ℝ → ℝ)
    (f₀ : ℝ → Vec2 → ℝ) (t r : ℝ) (p : Vec2) : ℝ :=
  let γ₀ := ODE.nonautFlow (smoothCharField r₁ r₂ p_max Er Eθ Bbar) 0 T₀ t (r, p) 0
  f₀ γ₀.1 γ₀.2

theorem linearVlasovSol_apply (r₁ r₂ p_max T₀ : ℝ) (Er Eθ Bbar : ℝ → ℝ → ℝ)
    (f₀ : ℝ → Vec2 → ℝ) (t r : ℝ) (p : Vec2) :
    linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ t r p =
      let γ₀ := ODE.nonautFlow (smoothCharField r₁ r₂ p_max Er Eθ Bbar) 0 T₀ t (r, p) 0
      f₀ γ₀.1 γ₀.2 := rfl

private lemma abs_smoothCharField_fst_le {r₁ r₂ p_max : ℝ}
    (Er Eθ Bbar : ℝ → ℝ → ℝ) (s : ℝ) (z : ℝ × Vec2) :
    |(smoothCharField r₁ r₂ p_max Er Eθ Bbar s z).1| ≤ 1 := by
  have hfst : (smoothCharField r₁ r₂ p_max Er Eθ Bbar s z).1 =
      phaseBoxCutoff r₁ r₂ p_max z * relVelR z.2 := rfl
  rw [hfst, abs_mul]
  have hχ : 0 ≤ phaseBoxCutoff r₁ r₂ p_max z := mul_nonneg
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
    (Real.smoothTransition.nonneg _)
  have hχ1 : phaseBoxCutoff r₁ r₂ p_max z ≤ 1 := by
    calc phaseBoxCutoff r₁ r₂ p_max z ≤ (1 * 1) * 1 :=
          mul_le_mul (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) zero_le_one) (Real.smoothTransition.le_one _)
            (Real.smoothTransition.nonneg _) (by positivity)
      _ = 1 := by ring
  rw [abs_of_nonneg hχ]
  exact (mul_le_mul hχ1 (abs_relVelR_le_one z.2) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- Pointwise PDE identity and $C^1$ bounds for `linearVlasovSol` at $(t, r, p)$ with
$r \in [r_1, r_2]$ and $\|p\| \le p_{\max}$. -/
theorem linearVlasovSol_c1_bounds_at {r₁ r₂ p_max T₀ M_EB L_f K : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀) (hp : 0 ≤ p_max)
    (hL_f : 0 ≤ L_f) (hK : 0 ≤ K)
    {Er Eθ Bbar : ℝ → ℝ → ℝ} {f₀ : ℝ → Vec2 → ℝ}
    (hV_cont : ContinuousOn (uncurry (smoothCharField r₁ r₂ p_max Er Eθ Bbar)) (Icc 0 T₀ ×ˢ univ))
    (hV_sm : ∀ τ ∈ Icc 0 T₀, ContDiff ℝ 1 (smoothCharField r₁ r₂ p_max Er Eθ Bbar τ))
    (hV_fd_c : ContinuousOn
      (fun p : ℝ × (ℝ × Vec2) ↦ fderiv ℝ (smoothCharField r₁ r₂ p_max Er Eθ Bbar p.1) p.2)
      (Icc 0 T₀ ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T₀, ∀ z₁ z₂,
      ‖smoothCharField r₁ r₂ p_max Er Eθ Bbar τ z₁ -
        smoothCharField r₁ r₂ p_max Er Eθ Bbar τ z₂‖ ≤ K * ‖z₁ - z₂‖)
    (hf₀_c1 : ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2))
    (hf₀_bd1 : ∀ z : ℝ × Vec2, ‖fderiv ℝ (fun w : ℝ × Vec2 ↦ f₀ w.1 w.2) z‖ ≤ L_f)
    (hEB_bd : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      |Er t r| ≤ M_EB ∧ |Eθ t r| ≤ M_EB ∧ |Bbar t r| ≤ M_EB)
    {t r : ℝ} (ht : t ∈ Icc 0 T₀) (hr_m : r ∈ Icc r₁ r₂) {p : Vec2}
    (hp_le : ‖p‖ ≤ p_max) :
    let f := linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀
    let M_V : ℝ := max 1 (2 * (2 * M_EB + Real.sqrt (1 + p_max ^ 2) / r₁))
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ) ∧
    (derivWithin (fun τ ↦ f τ r p) (Icc 0 T₀) t +
      relVelR p * derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r +
      radialForce (Er t r) (Bbar t r) r p * fderiv ℝ (fun q : Vec2 ↦ f t r q) p (vec2 1 0) +
      angularForce (Eθ t r) (Bbar t r) r p * fderiv ℝ (fun q : Vec2 ↦ f t r q) p (vec2 0 1) = 0) ∧
    (|derivWithin (fun τ ↦ f τ r p) (Icc 0 T₀) t| ≤ L_f * Real.exp (K * T₀) * M_V ∧
     |derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r| ≤ L_f * Real.exp (K * T₀) ∧
     ‖fderiv ℝ (fun q : Vec2 ↦ f t r q) p‖ ≤ L_f * Real.exp (K * T₀)) := by
  let V := smoothCharField r₁ r₂ p_max Er Eθ Bbar
  let Φ : ℝ → ℝ × Vec2 → ℝ × Vec2 := fun τ z ↦ ODE.nonautFlow V 0 T₀ τ z 0
  have hΦ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × Vec2) ↦ Φ q.1 q.2) (Icc 0 T₀ ×ˢ univ) :=
    contDiffOn_nonautFlow_joint hT₀ (left_mem_Icc.mpr hT₀.le) hV_cont hV_sm hV_fd_c hV_lip
  have hmap : ContDiff ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ (z.1, (z.2.1, z.2.2))) :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)
  have hmaps : MapsTo (fun z : ℝ × ℝ × Vec2 ↦ (z.1, (z.2.1, z.2.2)))
      (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ (univ : Set Vec2)) (Icc 0 T₀ ×ˢ (univ : Set (ℝ × Vec2))) :=
    fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hf_c1 : ContDiffOn ℝ 1
      (fun z : ℝ × ℝ × Vec2 ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ z.1 z.2.1 z.2.2)
      (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ) :=
    (hf₀_c1.comp_contDiffOn (hΦ_c1.comp hmap.contDiffOn hmaps)).congr fun z _ ↦ rfl
  let M_V : ℝ := max 1 (2 * (2 * M_EB + Real.sqrt (1 + p_max ^ 2) / r₁))
  have hMV_nn : 0 ≤ M_V := zero_le_one.trans (le_max_left _ _)
  have hV_bd : ‖V t (r, p)‖ ≤ M_V := by
    rw [show V t (r, p) = (relVelR p, vec2 (radialForce (Er t r) (Bbar t r) r p)
        (angularForce (Eθ t r) (Bbar t r) r p)) from
      smoothCharField_eq_of_mem hr₁ hp Er Eθ Bbar t hr_m hp_le]
    have hEB_t := hEB_bd t ht r hr_m
    have hγ_le : MeasureTheory.lorentzFactor p ≤ Real.sqrt (1 + p_max ^ 2) := by
      rw [MeasureTheory.lorentzFactor_def]; apply Real.sqrt_le_sqrt; nlinarith [norm_nonneg p]
    have hFr_bd : |radialForce (Er t r) (Bbar t r) r p| ≤
        2 * M_EB + Real.sqrt (1 + p_max ^ 2) / r₁ := by
      rw [radialForce_apply]
      have h2 : |relVelTheta p * Bbar t r| ≤ 1 * M_EB := by
        rw [abs_mul]
        exact mul_le_mul (abs_relVelTheta_le_one p) hEB_t.2.2 (abs_nonneg _) zero_le_one
      have h3 : |MeasureTheory.lorentzFactor p * relVelTheta p ^ 2 / r| ≤
          Real.sqrt (1 + p_max ^ 2) / r₁ := by
        have hr_p : 0 < r := hr₁.trans_le hr_m.1
        rw [abs_div, abs_of_pos hr_p, abs_mul, abs_of_pos (MeasureTheory.lorentzFactor_pos p),
          abs_pow]
        have hsq1 : |relVelTheta p| ^ 2 ≤ 1 := by
          nlinarith [abs_relVelTheta_le_one p, abs_nonneg (relVelTheta p)]
        exact div_le_div₀ (Real.sqrt_nonneg _)
          (by nlinarith [MeasureTheory.lorentzFactor_pos p]) hr₁ hr_m.1
      linarith [abs_add_le (Er t r + relVelTheta p * Bbar t r)
        (MeasureTheory.lorentzFactor p * relVelTheta p ^ 2 / r),
        abs_add_le (Er t r) (relVelTheta p * Bbar t r)]
    have hFθ_bd : |angularForce (Eθ t r) (Bbar t r) r p| ≤
        2 * M_EB + Real.sqrt (1 + p_max ^ 2) / r₁ := by
      rw [angularForce_apply]
      have h2 : |relVelR p * Bbar t r| ≤ 1 * M_EB := by
        rw [abs_mul]; exact mul_le_mul (abs_relVelR_le_one p) hEB_t.2.2 (abs_nonneg _) zero_le_one
      have h3 : |MeasureTheory.lorentzFactor p * relVelR p * relVelTheta p / r| ≤
          Real.sqrt (1 + p_max ^ 2) / r₁ := by
        have hr_p : 0 < r := hr₁.trans_le hr_m.1
        rw [abs_div, abs_of_pos hr_p, abs_mul, abs_mul,
          abs_of_pos (MeasureTheory.lorentzFactor_pos p)]
        have hprod1 : |relVelR p| * |relVelTheta p| ≤ 1 :=
          (mul_le_mul (abs_relVelR_le_one p) (abs_relVelTheta_le_one p)
            (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have hnum : MeasureTheory.lorentzFactor p * |relVelR p| * |relVelTheta p| ≤
            Real.sqrt (1 + p_max ^ 2) := by
          calc MeasureTheory.lorentzFactor p * |relVelR p| * |relVelTheta p|
              = MeasureTheory.lorentzFactor p * (|relVelR p| * |relVelTheta p|) := by ring
            _ ≤ Real.sqrt (1 + p_max ^ 2) * 1 :=
                mul_le_mul hγ_le hprod1 (by positivity) (Real.sqrt_nonneg _)
            _ = Real.sqrt (1 + p_max ^ 2) := mul_one _
        exact div_le_div₀ (Real.sqrt_nonneg _) hnum hr₁ hr_m.1
      linarith [abs_sub (Eθ t r - relVelR p * Bbar t r)
          (MeasureTheory.lorentzFactor p * relVelR p * relVelTheta p / r),
        abs_sub (Eθ t r) (relVelR p * Bbar t r)]
    have hvec_bd : ‖vec2 (radialForce (Er t r) (Bbar t r) r p)
        (angularForce (Eθ t r) (Bbar t r) r p)‖ ≤
        2 * (2 * M_EB + Real.sqrt (1 + p_max ^ 2) / r₁) := by
      have hsum : |radialForce (Er t r) (Bbar t r) r p| +
          |angularForce (Eθ t r) (Bbar t r) r p| ≤
          2 * (2 * M_EB + Real.sqrt (1 + p_max ^ 2) / r₁) := by linarith
      rw [norm_vec2]
      refine (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩).trans hsum
      have : 0 ≤ 2 * (|radialForce (Er t r) (Bbar t r) r p| *
          |angularForce (Eθ t r) (Bbar t r) r p|) := by positivity
      nlinarith [sq_abs (radialForce (Er t r) (Bbar t r) r p),
        sq_abs (angularForce (Eθ t r) (Bbar t r) r p)]
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le ((abs_relVelR_le_one p).trans (le_max_left _ _)) (hvec_bd.trans (le_max_right _ _))
  let z₀ := Φ t (r, p)
  have hΦ_diff : Differentiable ℝ (Φ t) := fun y ↦
    ((contDiff_iff_contDiffAt.mp ((contDiffOn_univ.mp (hΦ_c1.comp
      (contDiffOn_const.prodMk contDiffOn_id) fun y _ ↦ ⟨ht, mem_univ y⟩))) y).differentiableAt
      one_ne_zero)
  let L_Φ : (ℝ × Vec2) →L[ℝ] (ℝ × Vec2) := fderiv ℝ (Φ t) (r, p)
  let L_f0 : (ℝ × Vec2) →L[ℝ] ℝ := fderiv ℝ (fun w : ℝ × Vec2 ↦ f₀ w.1 w.2) z₀
  have hΦ_fd_bd : ‖L_Φ‖ ≤ Real.exp (K * T₀) := by
    have h1 := ODE.norm_fderiv_nonautFlow_le ht (left_mem_Icc.mpr hT₀.le) hV_cont hV_lip (r, p)
    have hlen : |0 - t| ≤ T₀ := by rw [zero_sub, abs_neg, abs_of_nonneg ht.1]; exact ht.2
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen hK))
  have hL0_bd : ‖L_f0‖ ≤ L_f := hf₀_bd1 z₀
  have hdt_hd : HasDerivWithinAt (fun τ ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ τ r p)
      (L_f0 (L_Φ (-V t (r, p)))) (Icc 0 T₀) t := by
    have ht_Φ := ODE.hasDerivWithinAt_nonautFlow_initTime ht (left_mem_Icc.mpr hT₀.le)
      hV_cont hV_lip (hΦ_diff (r, p))
    exact (hf₀_c1.differentiable one_ne_zero z₀).hasFDerivAt.comp_hasDerivWithinAt t ht_Φ
  have hdr_hd : HasDerivAt (fun s ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ t s p)
      (L_f0 (L_Φ (1, 0))) r := by
    have hs_in : HasDerivAt (fun s : ℝ ↦ (s, p)) (1, 0) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r p)
    have hs_Φ : HasDerivAt (fun s ↦ Φ t (s, p)) (L_Φ (1, 0)) r := by
      change HasDerivAt (Φ t ∘ fun s ↦ (s, p)) (L_Φ (1, 0)) r
      exact (hΦ_diff (r, p)).hasFDerivAt.comp_hasDerivAt r hs_in
    change HasDerivAt ((fun w : ℝ × Vec2 ↦ f₀ w.1 w.2) ∘ fun s ↦ Φ t (s, p)) _ r
    exact (hf₀_c1.differentiable one_ne_zero z₀).hasFDerivAt.comp_hasDerivAt r hs_Φ
  have hdp_fd : HasFDerivAt (fun q : Vec2 ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ t r q)
      (L_f0.comp (L_Φ.comp ((0 : Vec2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec2)))) p := by
    have hq_in : HasFDerivAt (fun q : Vec2 ↦ (r, q))
        ((0 : Vec2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec2)) p :=
      (hasFDerivAt_const r p).prodMk (hasFDerivAt_id p)
    exact ((hf₀_c1.differentiable one_ne_zero z₀).hasFDerivAt.comp (r, p)
      (hΦ_diff (r, p)).hasFDerivAt).comp p hq_in
  have hdt_eq : derivWithin (fun τ ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ τ r p)
      (Icc 0 T₀) t = L_f0 (L_Φ (-V t (r, p))) :=
    hdt_hd.derivWithin (uniqueDiffOn_Icc hT₀ t ht)
  have hdr_eq : derivWithin (fun s ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ t s p)
      (Icc r₁ r₂) r = L_f0 (L_Φ (1, 0)) :=
    hdr_hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hr r hr_m)
  have hdp_eq : ∀ v : Vec2,
      fderiv ℝ (fun q : Vec2 ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ t r q) p v =
        L_f0 (L_Φ (0, v)) := fun v ↦ by
    simpa using DFunLike.congr_fun hdp_fd.fderiv v
  refine ⟨hf_c1, ?_, ?_, ?_, ?_⟩
  · have hV_at : V t (r, p) = (relVelR p, vec2 (radialForce (Er t r) (Bbar t r) r p)
        (angularForce (Eθ t r) (Bbar t r) r p)) :=
      smoothCharField_eq_of_mem hr₁ hp Er Eθ Bbar t hr_m hp_le
    have hVeq : V t (r, p) = relVelR p • ((1 : ℝ), (0 : Vec2)) +
        radialForce (Er t r) (Bbar t r) r p • ((0 : ℝ), vec2 1 0) +
        angularForce (Eθ t r) (Bbar t r) r p • ((0 : ℝ), vec2 0 1) := by
      rw [hV_at]
      refine Prod.ext (by simp) ?_
      rw [Prod.snd_add, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, Prod.smul_snd,
        smul_zero, zero_add]
      exact vec2_eq_smul_add_smul _ _
    let Tlin : (ℝ × Vec2) →L[ℝ] ℝ := L_f0.comp L_Φ
    have hT_dt : derivWithin (fun τ ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ τ r p)
        (Icc 0 T₀) t = -Tlin (V t (r, p)) := by
      rw [hdt_eq]; exact Tlin.map_neg (V t (r, p))
    have hT_val : Tlin (V t (r, p)) =
        relVelR p * Tlin (1, 0) +
        radialForce (Er t r) (Bbar t r) r p * Tlin (0, vec2 1 0) +
        angularForce (Eθ t r) (Bbar t r) r p * Tlin (0, vec2 0 1) := by
      rw [hVeq, Tlin.map_add, Tlin.map_add, Tlin.map_smul, Tlin.map_smul, Tlin.map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [hT_dt, hT_val, hdr_eq, hdp_eq (vec2 1 0), hdp_eq (vec2 0 1)]
    change -(relVelR p * Tlin (1, 0) +
        radialForce (Er t r) (Bbar t r) r p * Tlin (0, vec2 1 0) +
        angularForce (Eθ t r) (Bbar t r) r p * Tlin (0, vec2 0 1)) +
      relVelR p * Tlin (1, 0) +
      radialForce (Er t r) (Bbar t r) r p * Tlin (0, vec2 1 0) +
      angularForce (Eθ t r) (Bbar t r) r p * Tlin (0, vec2 0 1) = 0
    linarith
  · rw [hdt_eq, map_neg, map_neg, abs_neg, ← Real.norm_eq_abs]
    calc ‖L_f0 (L_Φ (V t (r, p)))‖ ≤ ‖L_f0‖ * ‖L_Φ (V t (r, p))‖ := L_f0.le_opNorm _
      _ ≤ ‖L_f0‖ * (‖L_Φ‖ * ‖V t (r, p)‖) :=
          mul_le_mul_of_nonneg_left (L_Φ.le_opNorm _) (norm_nonneg _)
      _ ≤ L_f * (Real.exp (K * T₀) * M_V) :=
          mul_le_mul hL0_bd (mul_le_mul hΦ_fd_bd hV_bd (norm_nonneg _) (Real.exp_pos _).le)
            (by positivity) hL_f
      _ = L_f * Real.exp (K * T₀) * M_V := by ring
  · rw [hdr_eq, ← Real.norm_eq_abs]
    have h1 : ‖((1 : ℝ), (0 : Vec2))‖ = 1 := by simp [Prod.norm_def]
    calc ‖L_f0 (L_Φ (1, 0))‖ ≤ ‖L_f0‖ * ‖L_Φ (1, 0)‖ := L_f0.le_opNorm _
      _ ≤ ‖L_f0‖ * (‖L_Φ‖ * ‖((1 : ℝ), (0 : Vec2))‖) :=
          mul_le_mul_of_nonneg_left (L_Φ.le_opNorm _) (norm_nonneg _)
      _ ≤ L_f * (Real.exp (K * T₀) * 1) := by
          rw [h1]
          exact mul_le_mul hL0_bd (mul_le_mul_of_nonneg_right hΦ_fd_bd zero_le_one)
            (mul_nonneg (norm_nonneg _) zero_le_one) hL_f
      _ = L_f * Real.exp (K * T₀) := by rw [mul_one]
  · rw [hdp_fd.fderiv]
    have hι : ‖((0 : Vec2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec2))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simp [Prod.norm_def]
    calc ‖L_f0.comp (L_Φ.comp ((0 : Vec2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec2)))‖
        ≤ ‖L_f0‖ * ‖L_Φ.comp ((0 : Vec2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec2))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L_f0‖ * (‖L_Φ‖ *
            ‖((0 : Vec2 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec2))‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ L_f * (Real.exp (K * T₀) * 1) :=
          mul_le_mul hL0_bd (mul_le_mul hΦ_fd_bd hι (norm_nonneg _) (Real.exp_pos _).le)
            (by positivity) hL_f
      _ = L_f * Real.exp (K * T₀) := by rw [mul_one]

/-- Vanishing of all partial derivatives of `linearVlasovSol` at $(t, r, p)$ whenever the
backward characteristic footpoint $\Phi_{t \to 0}(r, p)$ lies outside the compact initial support
box $[r_1 + \delta_0, r_2 - \delta_0] \times \overline{B}(0, M_0)$. -/
theorem linearVlasovSol_vanish_derivs {r₁ r₂ p_max T₀ δ₀ M₀ : ℝ}
    (hr : r₁ < r₂) (hT₀ : 0 < T₀) {Er Eθ Bbar : ℝ → ℝ → ℝ} {f₀ : ℝ → Vec2 → ℝ}
    (hΦ_c1 : ContDiffOn ℝ 1
      (fun q : ℝ × (ℝ × Vec2) ↦
        ODE.nonautFlow (smoothCharField r₁ r₂ p_max Er Eθ Bbar) 0 T₀ q.1 q.2 0)
      (Icc 0 T₀ ×ˢ univ))
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    {t r : ℝ} {p : Vec2} (ht : t ∈ Icc 0 T₀) (hr_m : r ∈ Icc r₁ r₂)
    (hz₀_out : ODE.nonautFlow (smoothCharField r₁ r₂ p_max Er Eθ Bbar) 0 T₀ t (r, p) 0 ∉
      Icc (r₁ + δ₀) (r₂ - δ₀) ×ˢ closedBall (0 : Vec2) M₀) :
    let f := linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀
    derivWithin (fun τ ↦ f τ r p) (Icc 0 T₀) t = 0 ∧
    derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r = 0 ∧
    fderiv ℝ (fun q : Vec2 ↦ f t r q) p = 0 := by
  intro f
  let V := smoothCharField r₁ r₂ p_max Er Eθ Bbar
  let Φ : ℝ → ℝ × Vec2 → ℝ × Vec2 := fun τ z ↦ ODE.nonautFlow V 0 T₀ τ z 0
  let K₀ : Set (ℝ × Vec2) := Icc (r₁ + δ₀) (r₂ - δ₀) ×ˢ closedBall (0 : Vec2) M₀
  have hK₀_cl : IsClosed K₀ := isClosed_Icc.prod isClosed_closedBall
  have hmap_pt : ContDiff ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ (z.1, (z.2.1, z.2.2))) :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)
  have hmaps_pt : MapsTo (fun z : ℝ × ℝ × Vec2 ↦ (z.1, (z.2.1, z.2.2)))
      (Icc 0 T₀ ×ˢ (univ : Set (ℝ × Vec2))) (Icc 0 T₀ ×ˢ (univ : Set (ℝ × Vec2))) :=
    fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hΦ_pt_c : ContinuousWithinAt (fun z : ℝ × ℝ × Vec2 ↦ Φ z.1 (z.2.1, z.2.2))
      (Icc 0 T₀ ×ˢ univ) (t, r, p) :=
    (hΦ_c1.continuousOn.comp hmap_pt.continuous.continuousOn hmaps_pt) (t, r, p) ⟨ht, mem_univ _⟩
  have hev_out : ∀ᶠ z in 𝓝[Icc 0 T₀ ×ˢ univ] (t, r, p), Φ z.1 (z.2.1, z.2.2) ∉ K₀ :=
    hΦ_pt_c.eventually (hK₀_cl.isOpen_compl.mem_nhds hz₀_out)
  rw [nhdsWithin_prod_eq, nhdsWithin_univ, eventually_prod_iff] at hev_out
  obtain ⟨P_t, hPt, P_r, hPr, hPR⟩ := hev_out
  rw [eventually_nhdsWithin_iff] at hPt
  obtain ⟨U, hU, hUPt⟩ := eventually_iff_exists_mem.mp hPt
  obtain ⟨Vp, hVp, hVpPr⟩ := eventually_iff_exists_mem.mp hPr
  have hf_0 : ∀ {τ s : ℝ} {q : Vec2}, τ ∈ Icc 0 T₀ → τ ∈ U → (s, q) ∈ Vp → f τ s q = 0 := by
    intro τ s q hτ hτU hsqV
    have hout : Φ τ (s, q) ∉ K₀ := hPR (hUPt τ hτU hτ) (hVpPr (s, q) hsqV)
    by_contra hne
    have hs := hsupp₀ (Φ τ (s, q)).1 (Φ τ (s, q)).2 hne
    exact hout ⟨hs.1, mem_closedBall_zero_iff.mpr hs.2⟩
  have h_t : derivWithin (fun τ ↦ f τ r p) (Icc 0 T₀) t = 0 := by
    have hev_t : (fun τ ↦ f τ r p) =ᶠ[𝓝[Icc 0 T₀] t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with τ hτU hτ
      exact hf_0 hτ hτU (mem_of_mem_nhds hVp)
    exact ((hasDerivWithinAt_const t (Icc 0 T₀) (0 : ℝ)).congr_of_eventuallyEq hev_t
      (hf_0 ht (mem_of_mem_nhds hU) (mem_of_mem_nhds hVp))).derivWithin
      (uniqueDiffOn_Icc hT₀ t ht)
  have h_r : derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r = 0 := by
    have hVp_r : (fun s : ℝ ↦ (s, p)) ⁻¹' Vp ∈ 𝓝 r :=
      ((continuous_id.prodMk continuous_const).continuousAt).preimage_mem_nhds hVp
    have hev_r : (fun s ↦ f t s p) =ᶠ[𝓝[Icc r₁ r₂] r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds hVp_r] with s hs
      exact hf_0 ht (mem_of_mem_nhds hU) hs
    exact ((hasDerivWithinAt_const r (Icc r₁ r₂) (0 : ℝ)).congr_of_eventuallyEq hev_r
      (hf_0 ht (mem_of_mem_nhds hU) (mem_of_mem_nhds hVp))).derivWithin
      (uniqueDiffOn_Icc hr r hr_m)
  have h_p : fderiv ℝ (fun q : Vec2 ↦ f t r q) p = 0 := by
    have hVp_q : (fun q : Vec2 ↦ (r, q)) ⁻¹' Vp ∈ 𝓝 p :=
      ((continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds hVp
    have hev_p : (fun q ↦ f t r q) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hVp_q] with q hq
      exact hf_0 ht (mem_of_mem_nhds hU) hq
    rw [hev_p.fderiv_eq, fderiv_const_apply]
  exact ⟨h_t, h_r, h_p⟩

/-- Short-time linear Vlasov transport solver via `linearVlasovSol`: constructs a $C^1$ solution
to the linear Vlasov PDE on $[0, T_0] \times [r_1, r_2] \times \mathbb{R}^2$ ($0 < T_0 \le
\delta_0 / 2$) matching $f^0$ at $t = 0$, preserving sign and $L^\infty$ norm, propagating compact
spatial and momentum support, vanishing on $\partial\Omega$, and satisfying explicit uniform $C^1$
bounds. -/
theorem linear_vlasov_solve {r₁ r₂ δ₀ M₀ T₀ M_EB L_EB M_f L_f K p_max : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀)
    (hT_δ : T₀ ≤ δ₀ / 2) (hM₀ : 0 ≤ M₀)
    (hM_EB : 0 ≤ M_EB) (hL_EB : 0 ≤ L_EB) (hLf : 0 ≤ L_f) (hK : 0 ≤ K)
    {Er Eθ Bbar : ℝ → ℝ → ℝ} {f₀ : ℝ → Vec2 → ℝ}
    (hp_max : M₀ + 2 * (2 * M_EB + (r₁ / 2) * L_EB) * T₀ ≤ p_max)
    (hV_cont : ContinuousOn (uncurry (smoothCharField r₁ r₂ p_max Er Eθ Bbar)) (Icc 0 T₀ ×ˢ univ))
    (hV_sm : ∀ τ ∈ Icc 0 T₀, ContDiff ℝ 1 (smoothCharField r₁ r₂ p_max Er Eθ Bbar τ))
    (hV_fd_c : ContinuousOn
      (fun p : ℝ × (ℝ × Vec2) ↦ fderiv ℝ (smoothCharField r₁ r₂ p_max Er Eθ Bbar p.1) p.2)
      (Icc 0 T₀ ×ˢ univ))
    (hV_lip : ∀ τ ∈ Icc 0 T₀, ∀ z₁ z₂,
      ‖smoothCharField r₁ r₂ p_max Er Eθ Bbar τ z₁ -
        smoothCharField r₁ r₂ p_max Er Eθ Bbar τ z₂‖ ≤ K * ‖z₁ - z₂‖)
    (hEB_bd : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      |Er t r| ≤ M_EB ∧ |Eθ t r| ≤ M_EB ∧ |Bbar t r| ≤ M_EB)
    (hEB_d1 : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      |derivWithin (Er t) (Icc r₁ r₂) r| ≤ L_EB ∧
      |derivWithin (Eθ t) (Icc r₁ r₂) r| ≤ L_EB)
    (hf₀_c1 : ContDiff ℝ 1 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2))
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hf₀_bd0 : ∀ r p, |f₀ r p| ≤ M_f)
    (hf₀_bd1 : ∀ z : ℝ × Vec2, ‖fderiv ℝ (fun w : ℝ × Vec2 ↦ f₀ w.1 w.2) z‖ ≤ L_f) :
    let f := linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀
    let ME_ext : ℝ := 2 * M_EB + (r₁ / 2) * L_EB
    let M_V : ℝ := max 1 (2 * (2 * M_EB + Real.sqrt (1 + p_max ^ 2) / r₁))
    IsVlasovSolutionOn r₁ r₂ T₀ (fun _ _ ↦ 0) f Er Eθ Bbar ∧
    (∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f 0 r p = f₀ r p) ∧
    (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, |f t r p| ≤ M_f) ∧
    ((∀ r p, 0 ≤ f₀ r p) → ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p) ∧
    (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, f t r p ≠ 0 →
      r ∈ Icc (r₁ + δ₀ - T₀) (r₂ - δ₀ + T₀) ∧ ‖p‖ ≤ M₀ + 2 * ME_ext * T₀) ∧
    (∀ t ∈ Icc 0 T₀, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0) ∧
    (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      |derivWithin (fun τ ↦ f τ r p) (Icc 0 T₀) t| ≤ L_f * Real.exp (K * T₀) * M_V ∧
      |derivWithin (fun s ↦ f t s p) (Icc r₁ r₂) r| ≤ L_f * Real.exp (K * T₀) ∧
      ‖fderiv ℝ (fun q : Vec2 ↦ f t r q) p‖ ≤ L_f * Real.exp (K * T₀)) := by
  intro f ME_ext M_V
  have hp_max_nn : 0 ≤ p_max := le_trans (by positivity) hp_max
  have hME_nn : 0 ≤ ME_ext := by dsimp only [ME_ext]; positivity
  have hMV_nn : 0 ≤ M_V := zero_le_one.trans (le_max_left _ _)
  let V := smoothCharField r₁ r₂ p_max Er Eθ Bbar
  let Φ : ℝ → ℝ × Vec2 → ℝ × Vec2 := fun τ z ↦ ODE.nonautFlow V 0 T₀ τ z 0
  have hΦ_c1 : ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × Vec2) ↦ Φ q.1 q.2) (Icc 0 T₀ ×ˢ univ) :=
    contDiffOn_nonautFlow_joint hT₀ (left_mem_Icc.mpr hT₀.le) hV_cont hV_sm hV_fd_c hV_lip
  have hmap : ContDiff ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ (z.1, (z.2.1, z.2.2))) :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd)
  have hmaps : MapsTo (fun z : ℝ × ℝ × Vec2 ↦ (z.1, (z.2.1, z.2.2)))
      (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ (univ : Set Vec2)) (Icc 0 T₀ ×ˢ (univ : Set (ℝ × Vec2))) :=
    fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hf_c1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ × Vec2 ↦ f z.1 z.2.1 z.2.2)
      (Icc 0 T₀ ×ˢ Icc r₁ r₂ ×ˢ univ) :=
    (hf₀_c1.comp_contDiffOn (hΦ_c1.comp hmap.contDiffOn hmaps)).congr fun z _ ↦ rfl
  have hE_ext_bd : ∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc (3 * r₁ / 4) (r₂ + r₁ / 4),
      Real.sqrt (spatialExt r₁ r₂ Er τ s ^ 2 + spatialExt r₁ r₂ Eθ τ s ^ 2) ≤ ME_ext :=
    fun τ hτ s hs ↦ by
      have h1 := abs_spatialExt_le_on_margin hr₁.le hL_EB (fun y hy ↦ (hEB_bd τ hτ y hy).1)
        (fun y hy ↦ (hEB_d1 τ hτ y hy).1) hr hτ hs
      have h2 := abs_spatialExt_le_on_margin hr₁.le hL_EB (fun y hy ↦ (hEB_bd τ hτ y hy).2.1)
        (fun y hy ↦ (hEB_d1 τ hτ y hy).2) hr hτ hs
      have hsq : Real.sqrt (spatialExt r₁ r₂ Er τ s ^ 2 + spatialExt r₁ r₂ Eθ τ s ^ 2) ≤
          |spatialExt r₁ r₂ Er τ s| + |spatialExt r₁ r₂ Eθ τ s| := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        have : 0 ≤ 2 * (|spatialExt r₁ r₂ Er τ s| * |spatialExt r₁ r₂ Eθ τ s|) := by positivity
        nlinarith [sq_abs (spatialExt r₁ r₂ Er τ s), sq_abs (spatialExt r₁ r₂ Eθ τ s)]
      have heq : 2 * (M_EB + (r₁ / 4) * L_EB) = ME_ext := by dsimp only [ME_ext]; ring
      linarith
  have hsupp_pt : ∀ {t r : ℝ} {p : Vec2}, t ∈ Icc 0 T₀ → f t r p ≠ 0 →
      r ∈ Icc (r₁ + δ₀ - T₀) (r₂ - δ₀ + T₀) ∧ ‖p‖ ≤ M₀ + 2 * ME_ext * T₀ := by
    intro t r p ht hf_ne
    let z₀ := Φ t (r, p)
    have hz₀_supp := hsupp₀ z₀.1 z₀.2 hf_ne
    let γ : ℝ → ℝ × Vec2 := ODE.nonautFlow V 0 T₀ 0 z₀
    have hγ_deriv : ∀ τ ∈ Icc 0 T₀, HasDerivWithinAt γ (V τ (γ τ)) (Icc 0 T₀) τ :=
      fun τ hτ ↦ ODE.hasDerivWithinAt_nonautFlow (left_mem_Icc.mpr hT₀.le) hV_cont hV_lip z₀ hτ
    have hγ_t : ODE.nonautFlow V 0 T₀ 0 z₀ t = (r, p) :=
      ODE.nonautFlow_inv ht (left_mem_Icc.mpr hT₀.le) hV_cont hV_lip (r, p)
    have hγ_0 : γ 0 = z₀ := ODE.nonautFlow_init V (left_mem_Icc.mpr hT₀.le) z₀
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ ↦ (γ τ).1)
      (s := Icc 0 T₀) (C := 1)
      (fun τ hτ ↦ (ContinuousLinearMap.fst ℝ ℝ Vec2).hasFDerivAt.comp_hasDerivWithinAt τ
        (hγ_deriv τ hτ))
      (fun τ _ ↦ by rw [Real.norm_eq_abs]; exact abs_smoothCharField_fst_le Er Eθ Bbar τ (γ τ))
      (convex_Icc 0 T₀) (left_mem_Icc.mpr hT₀.le) ht
    change |(γ t).1 - (γ 0).1| ≤ 1 * |t - 0| at hmvt
    have hγ_t' : (γ t).1 = r := congrArg Prod.fst hγ_t
    have hγ_0' : (γ 0).1 = z₀.1 := congrArg Prod.fst hγ_0
    rw [hγ_t', hγ_0', sub_zero, abs_of_nonneg ht.1, one_mul] at hmvt
    have hab := abs_le.mp hmvt
    have hP_bd := smoothCharField_momentum_bound hr₁ hp_max_nn hME_nn (left_mem_Icc.mpr hT₀.le)
      hE_ext_bd (rfl : V = smoothCharField r₁ r₂ p_max Er Eθ Bbar) hV_cont hV_lip z₀ ht
    rw [hγ_t, zero_sub, abs_neg, abs_of_nonneg ht.1] at hP_bd
    have hP_le : ‖p‖ ≤ M₀ + 2 * ME_ext * T₀ := by
      have h1 : 2 * ME_ext * t ≤ 2 * ME_ext * T₀ := by nlinarith [ht.2]
      linarith [hz₀_supp.2]
    exact ⟨⟨by linarith [hz₀_supp.1.1, hab.1, ht.2], by linarith [hz₀_supp.1.2, hab.2, ht.2]⟩,
      hP_le⟩
  have hbdry : ∀ t ∈ Icc 0 T₀, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0 := fun t ht p ↦ by
    constructor <;> by_contra hne
    · linarith [(hsupp_pt ht hne).1.1]
    · linarith [(hsupp_pt ht hne).1.2]
  have hp_of_hz₀ : ∀ {t r : ℝ} {p : Vec2}, t ∈ Icc 0 T₀ →
      Φ t (r, p) ∈ Icc (r₁ + δ₀) (r₂ - δ₀) ×ˢ closedBall (0 : Vec2) M₀ → ‖p‖ ≤ p_max := by
    intro t r p ht hz₀
    have hγ_t : ODE.nonautFlow V 0 T₀ 0 (Φ t (r, p)) t = (r, p) :=
      ODE.nonautFlow_inv ht (left_mem_Icc.mpr hT₀.le) hV_cont hV_lip (r, p)
    have hP_bd := smoothCharField_momentum_bound hr₁ hp_max_nn hME_nn
      (left_mem_Icc.mpr hT₀.le) hE_ext_bd
      (rfl : V = smoothCharField r₁ r₂ p_max Er Eθ Bbar) hV_cont hV_lip (Φ t (r, p)) ht
    rw [hγ_t, zero_sub, abs_neg, abs_of_nonneg ht.1] at hP_bd
    change ‖p‖ ≤ ‖(Φ t (r, p)).2‖ + 2 * ME_ext * t at hP_bd
    have h1 : 2 * ME_ext * t ≤ 2 * ME_ext * T₀ := by nlinarith [ht.2]
    have h2 : ‖(Φ t (r, p)).2‖ ≤ M₀ := mem_closedBall_zero_iff.mp hz₀.2
    have hME_eq : ME_ext = 2 * M_EB + (r₁ / 2) * L_EB := rfl
    rw [hME_eq] at h1 hP_bd
    linarith [hP_bd, h1, h2, hp_max]
  have hvlasov : IsVlasovSolutionOn r₁ r₂ T₀ (fun _ _ ↦ 0) f Er Eθ Bbar := by
    rw [isVlasovSolutionOn_def]
    refine ⟨hf_c1, fun t ht r hr_m p ↦ ?_⟩
    by_cases hz₀ : Φ t (r, p) ∈ Icc (r₁ + δ₀) (r₂ - δ₀) ×ˢ closedBall (0 : Vec2) M₀
    · have hres := linearVlasovSol_c1_bounds_at hr₁ hr hT₀ hp_max_nn hLf hK hV_cont hV_sm
        hV_fd_c hV_lip hf₀_c1 hf₀_bd1 hEB_bd ht hr_m (hp_of_hz₀ ht hz₀)
      simpa only [add_zero] using hres.2.1
    · obtain ⟨h_t, h_r, h_p⟩ := linearVlasovSol_vanish_derivs hr hT₀ hΦ_c1 hsupp₀ ht hr_m hz₀
      change derivWithin (fun τ ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ τ r p)
          (Icc 0 T₀) t +
        relVelR p * derivWithin (fun s ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ t s p)
          (Icc r₁ r₂) r +
        radialForce (Er t r) (Bbar t r + 0) r p *
          fderiv ℝ (fun q : Vec2 ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ t r q) p
            (vec2 1 0) +
        angularForce (Eθ t r) (Bbar t r + 0) r p *
          fderiv ℝ (fun q : Vec2 ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ t r q) p
            (vec2 0 1) = 0
      rw [h_t, h_r, h_p]
      simp
  refine ⟨hvlasov, fun r _ p ↦ ?_, fun t _ r _ p ↦ hf₀_bd0 _ _,
    fun hf₀_nn t _ r _ p ↦ hf₀_nn _ _, fun t ht r _ p hf_ne ↦ hsupp_pt ht hf_ne, hbdry,
    fun t ht r hr_m p ↦ ?_⟩
  · dsimp only [f, linearVlasovSol]
    rw [ODE.nonautFlow_init V (left_mem_Icc.mpr hT₀.le) (r, p)]
  · by_cases hz₀ : Φ t (r, p) ∈ Icc (r₁ + δ₀) (r₂ - δ₀) ×ˢ closedBall (0 : Vec2) M₀
    · exact (linearVlasovSol_c1_bounds_at hr₁ hr hT₀ hp_max_nn hLf hK hV_cont hV_sm
        hV_fd_c hV_lip hf₀_c1 hf₀_bd1 hEB_bd ht hr_m (hp_of_hz₀ ht hz₀)).2.2
    · obtain ⟨h_t, h_r, h_p⟩ := linearVlasovSol_vanish_derivs hr hT₀ hΦ_c1 hsupp₀ ht hr_m hz₀
      change |derivWithin (fun τ ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ τ r p)
          (Icc 0 T₀) t| ≤ _ ∧
        |derivWithin (fun s ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ t s p)
          (Icc r₁ r₂) r| ≤ _ ∧
        ‖fderiv ℝ (fun q : Vec2 ↦ linearVlasovSol r₁ r₂ p_max T₀ Er Eθ Bbar f₀ t r q) p‖ ≤ _
      rw [h_t, h_r, h_p, abs_zero, norm_zero]
      exact ⟨by positivity, by positivity, by positivity⟩

/-- Quantitative $C^0$ difference bound for two short-time linear Vlasov transport solutions
generated by fields $(E_{r,1}, E_{\theta,1}, \bar{B}_1)$ and
$(E_{r,2}, E_{\theta,2}, \bar{B}_2)$: no spatial derivative differences enter, because every
non-trivial backward trajectory remains inside $[r_1, r_2]$ where `spatialExt` agrees with the
physical fields. -/
theorem linear_vlasov_diff_le {r₁ r₂ δ₀ M₀ T₀ L_f K₁ K₂ p_max dEr dEθ dB : ℝ}
    (hT₀ : 0 < T₀) (hT_δ : T₀ ≤ δ₀ / 2)
    (hLf : 0 ≤ L_f) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hdEr : 0 ≤ dEr) (hdEθ : 0 ≤ dEθ) (hdB : 0 ≤ dB)
    {Er₁ Eθ₁ Bbar₁ Er₂ Eθ₂ Bbar₂ : ℝ → ℝ → ℝ} {f₀ : ℝ → Vec2 → ℝ}
    (hV₁_cont : ContinuousOn (uncurry (smoothCharField r₁ r₂ p_max Er₁ Eθ₁ Bbar₁))
      (Icc 0 T₀ ×ˢ univ))
    (hV₁_lip : ∀ τ ∈ Icc 0 T₀, ∀ z₁ z₂,
      ‖smoothCharField r₁ r₂ p_max Er₁ Eθ₁ Bbar₁ τ z₁ -
        smoothCharField r₁ r₂ p_max Er₁ Eθ₁ Bbar₁ τ z₂‖ ≤ K₁ * ‖z₁ - z₂‖)
    (hV₂_cont : ContinuousOn (uncurry (smoothCharField r₁ r₂ p_max Er₂ Eθ₂ Bbar₂))
      (Icc 0 T₀ ×ˢ univ))
    (hV₂_lip : ∀ τ ∈ Icc 0 T₀, ∀ z₁ z₂,
      ‖smoothCharField r₁ r₂ p_max Er₂ Eθ₂ Bbar₂ τ z₁ -
        smoothCharField r₁ r₂ p_max Er₂ Eθ₂ Bbar₂ τ z₂‖ ≤ K₂ * ‖z₁ - z₂‖)
    (hsupp₀ : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hf₀_lip : ∀ z₁ z₂ : ℝ × Vec2, |f₀ z₁.1 z₁.2 - f₀ z₂.1 z₂.2| ≤ L_f * ‖z₁ - z₂‖)
    (hdiff : ∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂,
      |Er₁ τ s - Er₂ τ s| ≤ dEr ∧ |Eθ₁ τ s - Eθ₂ τ s| ≤ dEθ ∧ |Bbar₁ τ s - Bbar₂ τ s| ≤ dB) :
    ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2,
      |linearVlasovSol r₁ r₂ p_max T₀ Er₁ Eθ₁ Bbar₁ f₀ t r p -
        linearVlasovSol r₁ r₂ p_max T₀ Er₂ Eθ₂ Bbar₂ f₀ t r p| ≤
        L_f * (dEr + dEθ + dB) * T₀ * Real.exp (max K₁ K₂ * T₀) := by
  let Kmax : ℝ := max K₁ K₂
  have hKmax_nn : 0 ≤ Kmax := hK₁.trans (le_max_left _ _)
  have hsub_step : ∀ {Ea₁ Eb₁ Ec₁ Ea₂ Eb₂ Ec₂ : ℝ → ℝ → ℝ} {Ka Kb : ℝ},
      0 ≤ Ka → 0 ≤ Kb →
      ContinuousOn (uncurry (smoothCharField r₁ r₂ p_max Ea₁ Eb₁ Ec₁)) (Icc 0 T₀ ×ˢ univ) →
      (∀ τ ∈ Icc 0 T₀, ∀ z₁ z₂, ‖smoothCharField r₁ r₂ p_max Ea₁ Eb₁ Ec₁ τ z₁ -
        smoothCharField r₁ r₂ p_max Ea₁ Eb₁ Ec₁ τ z₂‖ ≤ Ka * ‖z₁ - z₂‖) →
      ContinuousOn (uncurry (smoothCharField r₁ r₂ p_max Ea₂ Eb₂ Ec₂)) (Icc 0 T₀ ×ˢ univ) →
      (∀ τ ∈ Icc 0 T₀, ∀ z₁ z₂, ‖smoothCharField r₁ r₂ p_max Ea₂ Eb₂ Ec₂ τ z₁ -
        smoothCharField r₁ r₂ p_max Ea₂ Eb₂ Ec₂ τ z₂‖ ≤ Kb * ‖z₁ - z₂‖) →
      (∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂,
        |Ea₁ τ s - Ea₂ τ s| ≤ dEr ∧ |Eb₁ τ s - Eb₂ τ s| ≤ dEθ ∧ |Ec₁ τ s - Ec₂ τ s| ≤ dB) →
      ∀ (t r : ℝ) (p : Vec2), t ∈ Icc 0 T₀ →
      linearVlasovSol r₁ r₂ p_max T₀ Ea₁ Eb₁ Ec₁ f₀ t r p ≠ 0 →
      |linearVlasovSol r₁ r₂ p_max T₀ Ea₁ Eb₁ Ec₁ f₀ t r p -
        linearVlasovSol r₁ r₂ p_max T₀ Ea₂ Eb₂ Ec₂ f₀ t r p| ≤
        L_f * (dEr + dEθ + dB) * T₀ * Real.exp (Kb * T₀) := by
    intro Ea₁ Eb₁ Ec₁ Ea₂ Eb₂ Ec₂ Ka Kb hKa hKb hc₁ hl₁ hc₂ hl₂ hd t r p ht hne
    let Va := smoothCharField r₁ r₂ p_max Ea₁ Eb₁ Ec₁
    let Vb := smoothCharField r₁ r₂ p_max Ea₂ Eb₂ Ec₂
    let γ₁ : ℝ → ℝ × Vec2 := ODE.nonautFlow Va 0 T₀ t (r, p)
    have hz₀_supp := hsupp₀ (γ₁ 0).1 (γ₁ 0).2 hne
    have hγ₁_der : ∀ τ ∈ Icc 0 T₀, HasDerivWithinAt γ₁ (Va τ (γ₁ τ)) (Icc 0 T₀) τ :=
      fun τ hτ ↦ ODE.hasDerivWithinAt_nonautFlow ht hc₁ hl₁ (r, p) hτ
    have hR_Icc : ∀ τ ∈ Icc 0 t, (γ₁ τ).1 ∈ Icc r₁ r₂ := fun τ hτ ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u ↦ (γ₁ u).1)
        (s := Icc 0 T₀) (C := 1)
        (fun u hu ↦ (ContinuousLinearMap.fst ℝ ℝ Vec2).hasFDerivAt.comp_hasDerivWithinAt u
          (hγ₁_der u hu))
        (fun u _ ↦ by rw [Real.norm_eq_abs]; exact abs_smoothCharField_fst_le Ea₁ Eb₁ Ec₁ u (γ₁ u))
        (convex_Icc 0 T₀) (left_mem_Icc.mpr hT₀.le) ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hτ.1, one_mul] at hmvt
      have hab := abs_le.mp hmvt
      have hτT : τ ≤ T₀ := hτ.2.trans ht.2
      exact ⟨by linarith [hz₀_supp.1.1, hab.1, hτT, hT_δ],
        by linarith [hz₀_supp.1.2, hab.2, hτT, hT_δ]⟩
    have hfield_diff : ∀ τ ∈ uIcc t 0, ‖Va τ (γ₁ τ) - Vb τ (γ₁ τ)‖ ≤ dEr + dEθ + dB := by
      intro τ hτ
      have hτ_m : τ ∈ Icc 0 t := by simpa [uIcc_of_ge ht.1] using hτ
      have hτT : τ ∈ Icc 0 T₀ := ⟨hτ_m.1, hτ_m.2.trans ht.2⟩
      have hr_m := hR_Icc τ hτ_m
      have h1 := smoothCharField_sub_norm_le (r₁ := r₁) (r₂ := r₂) (p_max := p_max)
        Ea₁ Eb₁ Ec₁ Ea₂ Eb₂ Ec₂ τ (γ₁ τ)
      rw [spatialExt_eq_of_mem Ea₁ τ hr_m, spatialExt_eq_of_mem Ea₂ τ hr_m,
        spatialExt_eq_of_mem Eb₁ τ hr_m, spatialExt_eq_of_mem Eb₂ τ hr_m,
        spatialExt_eq_of_mem Ec₁ τ hr_m, spatialExt_eq_of_mem Ec₂ τ hr_m] at h1
      have hd_τ := hd τ hτT (γ₁ τ).1 hr_m
      linarith
    have hgr := dist_nonautFlow_along_confined_le ht (left_mem_Icc.mpr hT₀.le)
      hc₁ hl₁ hc₂ hl₂ (r, p) hfield_diff
    have hgr2 : gronwallBound 0 Kb (dEr + dEθ + dB) |0 - t| ≤
        (dEr + dEθ + dB) * T₀ * Real.exp (Kb * T₀) := by
      have hg1 := TauCeti.gronwallBound_zero_le_mul_exp hKb (show 0 ≤ dEr + dEθ + dB by positivity)
        (x := |0 - t|)
      have hxt : |0 - t| ≤ T₀ := by rw [zero_sub, abs_neg, abs_of_nonneg ht.1]; exact ht.2
      have hexp : Real.exp (Kb * |0 - t|) ≤ Real.exp (Kb * T₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxt hKb)
      calc gronwallBound 0 Kb (dEr + dEθ + dB) |0 - t|
          ≤ (dEr + dEθ + dB) * |0 - t| * Real.exp (Kb * |0 - t|) := hg1
        _ ≤ (dEr + dEθ + dB) * T₀ * Real.exp (Kb * T₀) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hxt (by positivity)) hexp
              (Real.exp_pos _).le (by positivity)
    exact (hf₀_lip _ _).trans ((mul_le_mul_of_nonneg_left (hgr.trans hgr2) hLf).trans_eq
      (by ring))
  intro t ht r hr_m p
  by_cases h1 : linearVlasovSol r₁ r₂ p_max T₀ Er₁ Eθ₁ Bbar₁ f₀ t r p = 0
  · by_cases h2 : linearVlasovSol r₁ r₂ p_max T₀ Er₂ Eθ₂ Bbar₂ f₀ t r p = 0
    · rw [h1, h2, sub_self, abs_zero]; positivity
    · rw [abs_sub_comm]
      have hres := hsub_step hK₂ hK₁ hV₂_cont hV₂_lip hV₁_cont hV₁_lip
        (fun τ hτ s hs ↦ by
          have h := hdiff τ hτ s hs
          rw [abs_sub_comm (Er₂ τ s), abs_sub_comm (Eθ₂ τ s), abs_sub_comm (Bbar₂ τ s)]
          exact h) t r p ht h2
      have hexp : Real.exp (K₁ * T₀) ≤ Real.exp (Kmax * T₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hT₀.le)
      exact hres.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  · have hres := hsub_step hK₁ hK₂ hV₁_cont hV₁_lip hV₂_cont hV₂_lip hdiff t r p ht h1
    have hexp : Real.exp (K₂ * T₀) ≤ Real.exp (Kmax * T₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hT₀.le)
    exact hres.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

end Papers.arxiv_2111_04583
