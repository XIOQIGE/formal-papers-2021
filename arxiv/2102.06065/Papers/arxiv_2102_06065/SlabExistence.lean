module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Henderson, "Slow and fast
   minimal speed traveling waves of the FKPP equation with chemotaxis", arXiv:2102.06065,
   https://arxiv.org/abs/2102.06065, DOI: https://doi.org/10.1016/j.matpur.2022.09.004. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06065.SlabBounds

import PaperLib.Analysis.ODE.DirichletBVP
import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
import PaperLib.Dynamics.FixedPoints.ProductDegree
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2102_06065.LinearODE
import Papers.arxiv_2102_06065.SlabBVP

/-!
# Existence of Finite-Slab Solutions (`p:slab`)

This module establishes Proposition `p:slab` of `arXiv:2102.06065` via the Granas–Leray–Schauder
fixed-point index on `ℝ × C([-a, a], ℝ)` and derives the uniform small-advection finite-slab
existence theorem used in the slow-wave construction.

## Main declarations

- `exists_slabSolution`: Leray–Schauder existence of a finite-slab solution `(c, u)`
  at `τ = 1` together with the left-half lower bound `u ≥ θ` on `[-a, 0]` (`p:slab`).
- `exists_slabSolution_uniform_small`: uniform small-advection finite-slab existence
  for any fixed `θ ∈ (0, 1 / 100)`, `|χ| (1 + σ⁻¹) ≤ 1 / 64`, and
  `max (2 π + 1) (log (1 / θ)) < a`, yielding `1 ≤ c ≤ 2 + |χ| / σ + |χ| / 2`.

## Source correspondence

- `negative_chemo.tex`: `\label{p:slab}` (`exists_slabSolution`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Dynamics Filter MeasureTheory Metric Real Set Topology
open PaperLib.Dynamics

section LeraySchauderExistence

private lemma slab_homotopy_bounds_of_fixed_s {a θ s : ℝ}
    (ha : 0 < a) (ha_log : Real.log (1 / θ) < a) (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 100)
    (hs : s ∈ Icc (0 : ℝ) 1) {c : ℝ} {u : ℝ → ℝ} (hc_pos : 0 < c)
    (hu_cd : ContDiff ℝ 2 u) (hu_nn : ∀ x ∈ Icc (-a) a, 0 ≤ u x)
    (hu_L : u (-a) = 1) (hu_R : u a = 0) (hu_max : IsGreatest (u '' Icc 0 a) θ)
    (hu_ode : ∀ x ∈ Icc (-a) a,
      -(deriv (deriv u) x) - c * deriv u x = (1 - s) * (u x * (1 - u x))) :
    Real.log (1 / θ - 1) / a ≤ c ∧ c ≤ 2 ∧ ∀ x ∈ Icc (-a) a, u x ≤ 1 := by
  have hu1 : ContDiff ℝ 1 (deriv u) := by simpa [iteratedDeriv_one] using hu_cd.iterate_deriv' 1 1
  have hu_pair : ∀ x, HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x :=
    fun x ↦ ⟨(hu_cd.differentiable (by decide) x).hasDerivAt,
      (hu1.differentiable one_ne_zero x).hasDerivAt⟩
  have hu_le1 : ∀ x ∈ Icc (-a) a, u x ≤ 1 := fun x hx ↦ by
    have hd1 : deriv (fun r ↦ u r - 1) = deriv u :=
      funext fun r ↦ ((hu_pair r).1.sub_const 1).deriv
    have hle := le_zero_of_deriv2_add_mul_deriv_nonneg ha hc_pos
      (d := fun t ↦ u t - 1) (hu_cd.sub contDiff_const).continuous.continuousOn
      (fun t _ ↦ ⟨((hu_pair t).1.sub_const 1).congr_deriv (congrFun hd1 t).symm,
        by rw [hd1]; exact (hu_pair t).2⟩)
      (by linarith [hu_L]) (by linarith [hu_R])
      (fun t ht _ ↦ by
        have hx' := Ioo_subset_Icc_self ht; have hode := hu_ode t hx'
        rw [congrFun hd1 t, hd1]
        have hnn : 0 ≤ (1 - s) * (u t * (u t - 1)) :=
          mul_nonneg (sub_nonneg.mpr hs.2) (mul_nonneg (by linarith [hu_nn t hx']) (by linarith))
        linarith) x hx
    linarith
  have hlin := slabLinearProfile_props ha hc_pos
  have hpsi_le : ∀ x ∈ Icc (-a) a, slabLinearProfile a c x ≤ u x := fun x hx ↦ by
    have h1 : deriv (fun r ↦ slabLinearProfile a c r - u r) =
        fun r ↦ deriv (slabLinearProfile a c) r - deriv u r :=
      funext fun r ↦ ((hlin.1.differentiable (by decide) r).hasDerivAt.fun_sub (hu_pair r).1).deriv
    have hlin1 : ContDiff ℝ 1 (deriv (slabLinearProfile a c)) := by
      simpa [iteratedDeriv_one] using hlin.1.iterate_deriv' 1 1
    have hle := le_zero_of_deriv2_add_mul_deriv_nonneg ha hc_pos
      (d := fun t ↦ slabLinearProfile a c t - u t) (hlin.1.sub hu_cd).continuous.continuousOn
      (fun t _ ↦ ⟨((hlin.1.differentiable (by decide) t).hasDerivAt.fun_sub
        (hu_pair t).1).congr_deriv (congrFun h1 t).symm, by
        have hd := (hlin1.differentiable one_ne_zero t).hasDerivAt.fun_sub (hu_pair t).2
        rw [← h1] at hd
        exact hd.congr_deriv (by rw [hd.deriv])⟩)
      (by linarith [hlin.2.2.1, hu_L]) (by linarith [hlin.2.2.2.1, hu_R])
      (fun t ht _ ↦ by
        have hx' := Ioo_subset_Icc_self ht
        have hode1 := hlin.2.1 t; have hode2 := hu_ode t hx'
        rw [congrFun h1 t, h1,
          ((hlin1.differentiable one_ne_zero t).hasDerivAt.fun_sub (hu_pair t).2).deriv]
        have hnn : 0 ≤ (1 - s) * (u t * (1 - u t)) :=
          mul_nonneg (sub_nonneg.mpr hs.2)
            (mul_nonneg (hu_nn t hx') (sub_nonneg.mpr (hu_le1 t hx')))
        linarith) x hx
    linarith
  have hpsi0_le : (Real.exp (c * a) + 1)⁻¹ ≤ θ := by
    rw [← hlin.2.2.2.2.2.2]
    exact (hpsi_le 0 ⟨by linarith, ha.le⟩).trans (hu_max.2 ⟨0, ⟨le_rfl, ha.le⟩, rfl⟩)
  have h1θ : 1 < 1 / θ - 1 := by
    have : 100 < 1 / θ := (lt_div_iff₀ hθ_pos).mpr (by linarith)
    linarith
  have hc_star : Real.log (1 / θ - 1) / a ≤ c := by
    by_contra hlt; push Not at hlt
    have hexp : Real.exp (c * a) < 1 / θ - 1 := by
      calc Real.exp (c * a) < Real.exp (Real.log (1 / θ - 1)) :=
            Real.exp_lt_exp.mpr ((lt_div_iff₀ ha).mp hlt)
        _ = 1 / θ - 1 := Real.exp_log (by linarith)
    rw [one_div] at hexp
    have hinv : θ < (Real.exp (c * a) + 1)⁻¹ :=
      (lt_inv_comm₀ hθ_pos (by positivity)).mpr (by linarith)
    linarith
  refine ⟨hc_star, ?_, hu_le1⟩
  by_contra hc_gt; push Not at hc_gt
  let lam : ℝ := c / 2
  have hlam_gt : 1 < lam := by dsimp [lam]; linarith
  let f : ℝ → ℝ := fun x ↦ u x * Real.exp (lam * x)
  obtain ⟨x₁, hx₁, hux₁⟩ := hu_max.1
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_Icc (a := -a) (b := a)).exists_isMaxOn
    ⟨x₁, ⟨by linarith [hx₁.1], hx₁.2⟩⟩
    (hu_cd.continuous.continuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  let A₀ : ℝ := f x₀
  have hA₀_ge : θ ≤ A₀ := by
    have hexp1 : 1 ≤ Real.exp (lam * x₁) := Real.one_le_exp (mul_nonneg (by linarith) hx₁.1)
    have hfx1 : θ ≤ f x₁ := by dsimp [f]; rw [hux₁]; nlinarith
    exact hfx1.trans (hmax ⟨by linarith [hx₁.1], hx₁.2⟩)
  have hx₀_ne_L : x₀ ≠ -a := fun heq ↦ by
    have hA : A₀ = Real.exp (-lam * a) := by simp [A₀, f, heq, hu_L, mul_neg]
    have hexp : 1 / θ < Real.exp (lam * a) := by
      rw [← Real.exp_log (div_pos one_pos hθ_pos)]; exact Real.exp_lt_exp.mpr (by nlinarith)
    have hA_lt : A₀ < θ := by
      rw [hA, neg_mul, Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos _) hθ_pos).mpr (by simpa [one_div] using hexp)
    linarith
  have hx₀_oo : x₀ ∈ Ioo (-a) a :=
    ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hx₀_ne_L),
     lt_of_le_of_ne hx₀.2 fun heq ↦ by
       have h0 : A₀ = 0 := by simp [A₀, f, heq, hu_R]
       linarith⟩
  let ψ : ℝ → ℝ := fun x ↦ A₀ * Real.exp (-lam * x)
  have hψ_ge : ∀ x ∈ Icc (-a) a, u x ≤ ψ x := fun x hx ↦ by
    have hm : f x * Real.exp (-lam * x) ≤ A₀ * Real.exp (-lam * x) :=
      mul_le_mul_of_nonneg_right (hmax hx) (Real.exp_pos (-lam * x)).le
    have hadd : f x * Real.exp (-lam * x) = u x := by
      dsimp only [f]
      rw [mul_assoc, ← Real.exp_add, show lam * x + -lam * x = 0 by ring, Real.exp_zero, mul_one]
    exact hadd ▸ hm
  have hψ_eq : ψ x₀ = u x₀ := by
    dsimp only [ψ, A₀, f]
    rw [mul_assoc, ← Real.exp_add, show lam * x₀ + -lam * x₀ = 0 by ring, Real.exp_zero, mul_one]
  have hu₀_pos : 0 < u x₀ := by
    linarith [mul_pos (by linarith : 0 < A₀) (Real.exp_pos (-lam * x₀))]
  have hψ_d1 : ∀ t, HasDerivAt ψ (-lam * ψ t) t := fun t ↦ by
    convert ((show HasDerivAt (fun s : ℝ ↦ -lam * s) (-lam) t by
      simpa using (hasDerivAt_id t).const_mul (-lam)).exp.const_mul A₀) using 1
    simp [ψ]; ring
  have hψ_d2 : HasDerivAt (fun t ↦ -lam * ψ t) (lam ^ 2 * ψ x₀) x₀ := by
    convert (hψ_d1 x₀).const_mul (-lam) using 1; ring
  have hloc := ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin
    (eventually_of_mem (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2) fun t ht ↦ by
      simp [hψ_eq, sub_nonneg.mpr (hψ_ge t ht)])
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx₀_oo) fun t ht ↦ (hψ_d1 t).fun_sub (hu_pair t).1)
    (hψ_d2.fun_sub (hu_pair x₀).2)
  rw [hψ_eq] at hloc
  have hode := hu_ode x₀ (Ioo_subset_Icc_self hx₀_oo)
  have hdu0 : deriv u x₀ = -lam * u x₀ := by linarith [hloc.1]
  have hd2u0 : deriv (deriv u) x₀ ≤ lam ^ 2 * u x₀ := by linarith [hloc.2]
  have hreact : (1 - s) * (u x₀ * (1 - u x₀)) ≤ u x₀ :=
    (mul_le_of_le_one_left (mul_nonneg hu₀_pos.le (sub_nonneg.mpr
      (hu_le1 x₀ (Ioo_subset_Icc_self hx₀_oo)))) (by linarith [hs.1])).trans
      (by nlinarith [hu_nn x₀ (Ioo_subset_Icc_self hx₀_oo)])
  have hineq : 0 ≤ u x₀ * (lam ^ 2 - c * lam + 1) := by nlinarith
  have hcoef : lam ^ 2 - c * lam + 1 < 0 := by
    rw [show lam ^ 2 - c * lam + 1 = -(c ^ 2 / 4) + 1 by dsimp [lam]; ring]; nlinarith
  linarith [mul_neg_of_pos_of_neg hu₀_pos hcoef]

private lemma isIterateAdmissiblePair_top_finOne
    {fg : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {V₂ W : Set (EuclideanSpace ℝ (Fin 1))} {y_star : EuclideanSpace ℝ (Fin 1)}
    (hfg_cont : Continuous fg) (hW_open : IsOpen W) (hy_mem : y_star ∈ W)
    (hW_cl : closure W ⊆ V₂) (hfg_fix : {y ∈ V₂ | fg y = y} = {y_star}) :
    IsIterateAdmissiblePair 1 (restrictToSubmodule (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) fg)
      ((Subtype.val : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) →
        EuclideanSpace ℝ (Fin 1)) ⁻¹' W) := by
  let E₂ := EuclideanSpace ℝ (Fin 1)
  have hcl := (continuous_subtype_val (p := (· ∈ (⊤ : Submodule ℝ E₂)))).closure_preimage_subset W
  have hy_fix : fg y_star = y_star := ((hfg_fix.symm ▸ mem_singleton y_star) : _).2
  refine ⟨hW_open.preimage continuous_subtype_val, ?_, fun x hx ↦ ?_, ?_⟩
  · rw [Function.iterate_one]
    have hcont : Continuous (restrictToSubmodule (⊤ : Submodule ℝ E₂) fg) :=
      Topology.IsInducing.subtypeVal.continuous_iff.mpr (by
        have hcomp : Subtype.val ∘ restrictToSubmodule (⊤ : Submodule ℝ E₂) fg =
            fg ∘ Subtype.val := by
          ext z i; exact congrArg (fun v : E₂ ↦ v i)
            (restrictToSubmodule_coe (V₀ := (⊤ : Submodule ℝ E₂)) (g := fg) trivial)
        change Continuous (Subtype.val ∘ restrictToSubmodule (⊤ : Submodule ℝ E₂) fg)
        rw [hcomp]; exact hfg_cont.comp continuous_subtype_val)
    exact hcont.continuousOn
  · have h1 : fg x.1 = x.1 := by
      have hval := congrArg Subtype.val hx.1
      rw [Function.iterate_one,
        restrictToSubmodule_coe (V₀ := (⊤ : Submodule ℝ E₂)) (g := fg) trivial] at hval
      exact hval
    have hx_star : x.1 = y_star := mem_singleton_iff.mp (hfg_fix ▸ ⟨hW_cl (hcl hx.2), h1⟩)
    change x.1 ∈ W; rw [hx_star]; exact hy_mem
  · have hsub_eq : iterateFixedLocus 1 (restrictToSubmodule (⊤ : Submodule ℝ E₂) fg)
        ((Subtype.val : (⊤ : Submodule ℝ E₂) → E₂) ⁻¹' W) = {⟨y_star, trivial⟩} := by
      ext z; constructor
      · rintro ⟨hfix, hzcl⟩
        have h1 : fg z.1 = z.1 := by
          have hval := congrArg Subtype.val hfix
          rw [Function.iterate_one,
            restrictToSubmodule_coe (V₀ := (⊤ : Submodule ℝ E₂)) (g := fg) trivial] at hval
          exact hval
        have hz_star : z.1 = y_star := mem_singleton_iff.mp (hfg_fix ▸ ⟨hW_cl (hcl hzcl), h1⟩)
        exact Subtype.ext hz_star
      · intro hz_eq; cases hz_eq
        refine ⟨Subtype.ext ?_, subset_closure hy_mem⟩
        rw [Function.iterate_one,
          restrictToSubmodule_coe (V₀ := (⊤ : Submodule ℝ E₂)) (g := fg) trivial]
        exact hy_fix
    rw [hsub_eq]; exact isCompact_singleton

private lemma brouwerDegree_finOne_exp_eq_neg_one {a θ c_star r : ℝ}
    (ha : 0 < a) (hr_pos : 0 < r) (hexp_c_star : (Real.exp (c_star * a) + 1)⁻¹ = θ)
    {fg : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {V₂ : Set (EuclideanSpace ℝ (Fin 1))} (hfg_cont : Continuous fg)
    (hr_cl : closedBall (euclideanFinOneEquiv.symm c_star) r ⊆ V₂)
    (hfg_eval : ∀ y ∈ V₂, euclideanFinOneEquiv (fg y) =
      euclideanFinOneEquiv y + θ - (Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹) :
    brouwerDegree (displacementMap fg) (ball (euclideanFinOneEquiv.symm c_star) r) 0 = -1 := by
  let E₂ := EuclideanSpace ℝ (Fin 1)
  let y_star : E₂ := euclideanFinOneEquiv.symm c_star
  let W : Set E₂ := ball y_star r
  have hW_cl : closure W ⊆ V₂ := closure_ball_subset_closedBall.trans hr_cl
  have hlin_deg : brouwerDegree (displacementMap fg) W 0 =
      brouwerDegree (fun y : E₂ ↦ (-1 : ℝ) • (y - y_star)) W 0 := by
    refine (brouwerDegree_eq_of_straightLine_notMem_frontier isOpen_ball isBounded_ball
      (continuous_id.sub hfg_cont).continuousOn (by fun_prop)
      fun t ht y hy hzero ↦ ?_).symm
    have hfr_eq : y ∈ sphere y_star r := by simpa [W, frontier_ball y_star hr_pos.ne'] using hy
    have hy_ne : y ≠ y_star := fun heq ↦ by
      rw [heq] at hfr_eq
      simp only [mem_sphere_iff_norm, sub_self, norm_zero] at hfr_eq; linarith
    have hdsp : euclideanFinOneEquiv ((id - fg : E₂ → E₂) y) =
        euclideanFinOneEquiv y - euclideanFinOneEquiv (fg y) := by
      rw [Pi.sub_apply, id_eq, map_sub]
    have hproj := congrArg euclideanFinOneEquiv hzero
    rw [map_zero, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hdsp, hfg_eval y (hW_cl hy.1), map_sub,
      show euclideanFinOneEquiv y_star = c_star from euclideanFinOneEquiv.apply_symm_apply c_star]
      at hproj
    have hc_ne : euclideanFinOneEquiv y ≠ c_star := fun hce ↦ hy_ne (euclideanFinOneEquiv.injective
      (hce.trans (euclideanFinOneEquiv.apply_symm_apply c_star).symm))
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · have hterm1 : 0 < (Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹ - θ := by
        rw [← hexp_c_star, sub_pos]; exact exp_add_one_inv_strictAnti ha hlt
      have hterm2 : 0 < -1 * (euclideanFinOneEquiv y - c_star) := by linarith
      have hp1 : 0 ≤ (1 - t) * (euclideanFinOneEquiv y -
          (euclideanFinOneEquiv y + θ - (Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹)) := by
        rw [show euclideanFinOneEquiv y - (euclideanFinOneEquiv y + θ -
            (Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹) =
            (Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹ - θ by ring]
        exact mul_nonneg (sub_nonneg.mpr ht.2) hterm1.le
      have hproj' : (1 - t) * ((Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹ - θ) +
          t * (-1 * (euclideanFinOneEquiv y - c_star)) = 0 := by
        simp only [euclideanFinOneEquiv_apply] at hproj ⊢; linear_combination hproj
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · norm_num at hproj'; linarith
      · have : 0 < t * (-1 * (euclideanFinOneEquiv y - c_star)) := mul_pos ht0 hterm2; linarith
    · have hterm1 : (Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹ - θ < 0 := by
        rw [← hexp_c_star, sub_neg]; exact exp_add_one_inv_strictAnti ha hgt
      have hterm2 : -1 * (euclideanFinOneEquiv y - c_star) < 0 := by linarith
      have hp1 : (1 - t) * (euclideanFinOneEquiv y -
          (euclideanFinOneEquiv y + θ - (Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹)) ≤ 0 := by
        rw [show euclideanFinOneEquiv y - (euclideanFinOneEquiv y + θ -
            (Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹) =
            (Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹ - θ by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hterm1.le
      have hproj' : (1 - t) * ((Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹ - θ) +
          t * (-1 * (euclideanFinOneEquiv y - c_star)) = 0 := by
        simp only [euclideanFinOneEquiv_apply] at hproj ⊢; linear_combination hproj
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · norm_num at hproj'; linarith
      · have : t * (-1 * (euclideanFinOneEquiv y - c_star)) < 0 := mul_neg_of_pos_of_neg ht0 hterm2
        linarith
  rw [hlin_deg, brouwerDegree_fin_one_smul_sub_ball y_star (c := -1) (by norm_num) hr_pos,
    sign_neg (by norm_num : (-1 : ℝ) < 0)]
  rfl

private lemma leraySchauderIndex_finOne_comp_neg_one {a θ c_star r : ℝ}
    (ha : 0 < a) (hr_pos : 0 < r) (hexp_c_star : (Real.exp (c_star * a) + 1)⁻¹ = θ)
    {fg : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)} {V₂ : Set (EuclideanSpace ℝ (Fin 1))}
    (hfg_cont : Continuous fg) (hfg_adm : IsCompactAdmissibleOn fg V₂)
    (hfg_fix : {y ∈ V₂ | fg y = y} = {euclideanFinOneEquiv.symm c_star})
    (hr_cl : closedBall (euclideanFinOneEquiv.symm c_star) r ⊆ V₂)
    (hfg_eval : ∀ y ∈ V₂, euclideanFinOneEquiv (fg y) =
      euclideanFinOneEquiv y + θ - (Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹) :
    leraySchauderIndex fg V₂ = -1 := by
  let E₂ := EuclideanSpace ℝ (Fin 1)
  let y_star : E₂ := euclideanFinOneEquiv.symm c_star
  let W : Set E₂ := ball y_star r
  have hW_cl : closure W ⊆ V₂ := closure_ball_subset_closedBall.trans hr_cl
  have hA : IsLeraySchauderApprox fg V₂ W (⊤ : Submodule ℝ E₂) fg :=
    ⟨isOpen_ball, isBounded_ball,
     by rw [hfg_fix, singleton_subset_iff]; exact mem_ball_self hr_pos,
     hW_cl, inferInstance, hfg_cont.continuousOn, fun _ _ ↦ trivial, fun y hy ↦ by
       rw [sub_self, norm_zero, norm_pos_iff, sub_ne_zero]
       intro hEq
       have hy_fix : y ∈ {z ∈ V₂ | fg z = z} := ⟨hW_cl hy.1, hEq.symm⟩
       rw [hfg_fix, mem_singleton_iff] at hy_fix
       exact hy.2 (by rw [hy_fix, isOpen_ball.interior_eq]; exact mem_ball_self hr_pos)⟩
  rw [leraySchauderIndex_eq_of_approx hfg_adm hA]
  let eTop : (⊤ : Submodule ℝ E₂) ≃L[ℝ] E₂ :=
    { toLinearEquiv := Submodule.topEquiv
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have hadm_top := isIterateAdmissiblePair_top_finOne hfg_cont isOpen_ball
    (mem_ball_self hr_pos) hW_cl hfg_fix
  rw [finiteDimFixedPointIndex_eq_of_cle eTop hadm_top]
  have hcomp_fg : eTop ∘ restrictToSubmodule (⊤ : Submodule ℝ E₂) fg ∘ eTop.symm = fg := by
    ext y i
    have hc : (restrictToSubmodule (⊤ : Submodule ℝ E₂) fg ⟨y, trivial⟩ : E₂) = fg y :=
      restrictToSubmodule_coe (V₀ := (⊤ : Submodule ℝ E₂)) (g := fg) trivial
    exact congrArg (fun v : E₂ ↦ v i) hc
  have hpre_W : eTop.symm ⁻¹' ((Subtype.val : (⊤ : Submodule ℝ E₂) → E₂) ⁻¹' W) = W := rfl
  rw [hcomp_fg, hpre_W,
    show euclideanFixedPointIndex 1 fg W = brouwerDegree (displacementMap fg) W 0 by
      rw [brouwerDegree_euclideanSpace_eq, affineShift_zero,
        brouwerTopologicalDegree_euclideanSpace_apply, displacementMap_involutive]]
  exact brouwerDegree_finOne_exp_eq_neg_one ha hr_pos hexp_c_star hfg_cont hr_cl hfg_eval

private lemma leraySchauderIndex_slabOp_zero_one {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ c_min C_c R_u Q₀ : ℝ} (ha : 0 < a) (ha_log : Real.log (1 / θ) < a)
    (hσ : 0 < σ) (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 100) (hRu : 1 ≤ R_u) (hRu_gt : 1 < R_u)
    (hCc : 2 ≤ C_c) (hc_min : c_min = Real.log (1 / θ - 1) / (2 * a))
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1)
    (hH_adm : IsCompactAdmissibleOn
      (slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ 0 1)
      (slabOpenBox a c_min C_c R_u)) :
    leraySchauderIndex (slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ 0 1)
      (slabOpenBox a c_min C_c R_u) = -1 := by
  let E₁ := ℝ × C(Icc (-a) a, ℝ)
  let E₂ := EuclideanSpace ℝ (Fin 1)
  let U₁ : Set E₁ := slabOpenBox a c_min C_c R_u
  have h1θ : 1 < 1 / θ - 1 := by
    have : 100 < 1 / θ := (lt_div_iff₀ hθ_pos).mpr (by linarith)
    linarith
  let c_star : ℝ := Real.log (1 / θ - 1) / a
  have hc_star_pos : 0 < c_star := div_pos (Real.log_pos h1θ) ha
  have hc_star_lt1 : c_star < 1 := by
    dsimp [c_star]; rw [div_lt_one ha]
    exact (Real.log_lt_log (by linarith) (by linarith : 1 / θ - 1 < 1 / θ)).trans ha_log
  have hc_min_pos : 0 < c_min := by rw [hc_min]; exact div_pos (Real.log_pos h1θ) (by positivity)
  have hc_min_half_pos : 0 < c_min / 2 := half_pos hc_min_pos
  have hc_star_mem : c_star ∈ Ioo c_min (C_c + 1) := by
    have hhalf : c_star / 2 = c_min := by rw [hc_min]; dsimp [c_star]; ring
    exact ⟨by linarith [half_lt_self hc_star_pos], by linarith⟩
  have hexp_c_star : (Real.exp (c_star * a) + 1)⁻¹ = θ := by
    have hmul : c_star * a = Real.log (1 / θ - 1) := div_mul_cancel₀ _ ha.ne'
    rw [hmul, Real.exp_log (by linarith), sub_add_cancel, one_div, inv_inv]
  let f : E₁ → E₂ := fun p ↦ euclideanFinOneEquiv.symm p.1
  let g : E₂ → E₁ := fun y ↦
    let c := euclideanFinOneEquiv y
    let c' := max (c_min / 2) (min c (C_c + 2))
    (c + θ - (Real.exp (c' * a) + 1)⁻¹, slabLinearCont a (c_min / 2) (C_c + 2) ha hc_min_half_pos c)
  have hf_cont : Continuous f := euclideanFinOneEquiv.symm.continuous.comp continuous_fst
  have hg_cont : Continuous g := by
    have hc_clamp :
        Continuous fun y : E₂ ↦ max (c_min / 2) (min (euclideanFinOneEquiv y) (C_c + 2)) :=
      continuous_const.max (euclideanFinOneEquiv.continuous.min continuous_const)
    have hfst : Continuous fun y : E₂ ↦
        euclideanFinOneEquiv y + θ -
          (Real.exp (max (c_min / 2) (min (euclideanFinOneEquiv y) (C_c + 2)) * a) + 1)⁻¹ :=
      (euclideanFinOneEquiv.continuous.add continuous_const).sub
        (Continuous.inv₀ ((Real.continuous_exp.comp (hc_clamp.mul continuous_const)).add
          continuous_const) fun y ↦ by positivity)
    exact hfst.prodMk ((continuous_slabLinearCont ha hc_min_half_pos).comp
      euclideanFinOneEquiv.continuous)
  have hgf_eq : Set.EqOn (slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ 0 1) (g ∘ f) U₁ := by
    intro ⟨c, u⟩ hp
    have hcmem := (mem_slabOpenBox_iff.mp hp).1
    have hc_clamp : max (c_min / 2) (min c (C_c + 2)) = c := by
      rw [min_eq_left (by linarith [hcmem.2]), max_eq_right (by linarith [hcmem.1])]
    rw [slabOp_eq_linear_at_zero_one hK ha hσ hRu hQ₀ hc_min_pos hp]
    have hf_eq : euclideanFinOneEquiv (f (c, u)) = c := euclideanFinOneEquiv.apply_symm_apply c
    ext
    · simp only [Function.comp_apply, g, hf_eq, hc_clamp]
    · simp only [Function.comp_apply, g, hf_eq, slabLinearCont_apply]
  let U₂ : Set E₂ := euclideanFinOneEquiv ⁻¹' Ioo c_min (C_c + 1)
  have hU₁_open : IsOpen U₁ := isOpen_slabOpenBox ha
  have hU₂_open : IsOpen U₂ := isOpen_Ioo.preimage euclideanFinOneEquiv.continuous
  have hU₂_bdd : Bornology.IsBounded U₂ := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : E₂)).mpr
      ⟨max |c_min| |C_c + 1|, fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← norm_euclideanFinOneEquiv]
    exact abs_le.mpr ⟨by linarith [hy.1, neg_abs_le c_min, le_max_left |c_min| |C_c + 1|],
      by linarith [hy.2, le_abs_self (C_c + 1), le_max_right |c_min| |C_c + 1|]⟩
  have hU₁_inter : U₁ ∩ f ⁻¹' U₂ = U₁ := inter_eq_left.mpr fun p hp ↦ by
    change euclideanFinOneEquiv (euclideanFinOneEquiv.symm p.1) ∈ Ioo c_min (C_c + 1)
    rw [euclideanFinOneEquiv.apply_symm_apply]; exact (mem_slabOpenBox_iff.mp hp).1
  let V₂ : Set E₂ := U₂ ∩ g ⁻¹' U₁
  have hV₂_open : IsOpen V₂ := hU₂_open.inter (hU₁_open.preimage hg_cont)
  let y_star : E₂ := euclideanFinOneEquiv.symm c_star
  have hy_star_V₂ : y_star ∈ V₂ := by
    refine ⟨?_, ?_⟩
    · change euclideanFinOneEquiv y_star ∈ Ioo c_min (C_c + 1)
      simpa [y_star] using hc_star_mem
    · have hc_eq : max (c_min / 2) (min (euclideanFinOneEquiv y_star) (C_c + 2)) = c_star := by
        rw [euclideanFinOneEquiv.apply_symm_apply, min_eq_left (by linarith),
          max_eq_right (by linarith [hc_star_mem.1])]
      refine mem_slabOpenBox_iff.mpr ⟨?_, fun x ↦ ?_⟩
      · dsimp only [g, y_star]; rw [hc_eq, euclideanFinOneEquiv.apply_symm_apply, hexp_c_star]
        simpa using hc_star_mem
      · have hbd := (slabLinearProfile_props ha hc_star_pos).2.2.2.2.1 x.1 x.2
        dsimp only [g]; rw [slabLinearCont_apply, hc_eq]
        exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  have hfg_fix : {y ∈ V₂ | (f ∘ g) y = y} = {y_star} := by
    ext y; constructor
    · rintro ⟨hy, hfix⟩
      have hc_mem : euclideanFinOneEquiv y ∈ Ioo c_min (C_c + 1) := hy.1
      have hc_clamp : max (c_min / 2) (min (euclideanFinOneEquiv y) (C_c + 2)) =
          euclideanFinOneEquiv y := by
        rw [min_eq_left (by linarith [hc_mem.2]), max_eq_right (by linarith [hc_mem.1])]
      have h1 := congrArg euclideanFinOneEquiv hfix
      simp only [Function.comp_apply, f, g, hc_clamp, euclideanFinOneEquiv.apply_symm_apply] at h1
      have heq_th :
          (Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹ = (Real.exp (c_star * a) + 1)⁻¹ := by
        linarith [hexp_c_star]
      have hce := (exp_add_one_inv_strictAnti ha).injective heq_th
      exact euclideanFinOneEquiv.injective
        (hce.trans (euclideanFinOneEquiv.apply_symm_apply c_star).symm)
    · rintro rfl
      refine ⟨hy_star_V₂, ?_⟩
      have hc_eq : max (c_min / 2) (min (euclideanFinOneEquiv y_star) (C_c + 2)) = c_star := by
        rw [euclideanFinOneEquiv.apply_symm_apply, min_eq_left (by linarith),
          max_eq_right (by linarith [hc_star_mem.1])]
      apply euclideanFinOneEquiv.injective
      dsimp only [Function.comp_apply, f, g]
      rw [hc_eq, euclideanFinOneEquiv.apply_symm_apply, euclideanFinOneEquiv.apply_symm_apply,
        hexp_c_star]
      ring
  have hfg_bdd : Bornology.IsBounded ((f ∘ g) '' V₂) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : E₂)).mpr
      ⟨|c_min| + |C_c + 1| + θ + 1, fun z ⟨y, hy, hzy⟩ ↦ ?_⟩
    subst hzy
    rw [Metric.mem_closedBall, dist_zero_right, ← norm_euclideanFinOneEquiv]
    simp only [Function.comp_apply, f, g, euclideanFinOneEquiv.apply_symm_apply]
    have hexp_pos : 0 < Real.exp (max (c_min / 2) (min (euclideanFinOneEquiv y) (C_c + 2)) * a) :=
      Real.exp_pos _
    have hinv :
        0 ≤ (Real.exp (max (c_min / 2) (min (euclideanFinOneEquiv y) (C_c + 2)) * a) + 1)⁻¹ ∧
        (Real.exp (max (c_min / 2) (min (euclideanFinOneEquiv y) (C_c + 2)) * a) + 1)⁻¹ ≤ 1 :=
      ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
    have hyU₂ : euclideanFinOneEquiv y ∈ Ioo c_min (C_c + 1) := hy.1
    have hcy_bd : |euclideanFinOneEquiv y| ≤ |c_min| + |C_c + 1| := abs_le.mpr
      ⟨by linarith [hyU₂.1, neg_abs_le c_min, abs_nonneg (C_c + 1)],
       by linarith [hyU₂.2, le_abs_self (C_c + 1), abs_nonneg c_min]⟩
    calc |euclideanFinOneEquiv y + θ -
          (Real.exp (max (c_min / 2) (min (euclideanFinOneEquiv y) (C_c + 2)) * a) + 1)⁻¹|
        ≤ |euclideanFinOneEquiv y + θ| +
          |(Real.exp (max (c_min / 2) (min (euclideanFinOneEquiv y) (C_c + 2)) * a) + 1)⁻¹| :=
          abs_sub _ _
      _ ≤ (|euclideanFinOneEquiv y| + |θ|) + 1 := by
          gcongr
          · exact abs_add_le _ _
          · rw [abs_of_nonneg hinv.1]; exact hinv.2
      _ ≤ |c_min| + |C_c + 1| + θ + 1 := by
          rw [abs_of_pos hθ_pos]; linarith
  have hfg_adm : IsCompactAdmissibleOn (f ∘ g) V₂ :=
    ⟨hV₂_open, (hf_cont.comp hg_cont).continuousOn,
     Metric.isCompact_of_isClosed_isBounded isClosed_closure hfg_bdd.closure,
     hfg_fix ▸ isCompact_singleton⟩
  have hf_comp : IsCompact (closure (f '' (U₁ ∩ f ⁻¹' U₂))) := by
    rw [hU₁_inter]
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure (hU₂_bdd.subset ?_).closure
    rintro _ ⟨p, hp, rfl⟩
    change euclideanFinOneEquiv (euclideanFinOneEquiv.symm p.1) ∈ Ioo c_min (C_c + 1)
    rw [euclideanFinOneEquiv.apply_symm_apply]; exact (mem_slabOpenBox_iff.mp hp).1
  have hgf_adm : IsCompactAdmissibleOn (g ∘ f) (U₁ ∩ f ⁻¹' U₂) := by
    rw [hU₁_inter]; exact hH_adm.congr_eqOn hgf_eq
  rw [leraySchauderIndex_congr_eqOn hgf_eq, ← hU₁_inter,
    leraySchauderIndex_comp_eq hU₁_open hU₂_open hf_cont.continuousOn hg_cont.continuousOn
      hgf_adm hfg_adm hf_comp]
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hV₂_open y_star hy_star_V₂
  refine leraySchauderIndex_finOne_comp_neg_one ha (half_pos hr₀_pos) hexp_c_star
    (hf_cont.comp hg_cont) hfg_adm hfg_fix
    ((closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub) fun y hy ↦ ?_
  have hc_clamp : max (c_min / 2) (min (euclideanFinOneEquiv y) (C_c + 2)) =
      euclideanFinOneEquiv y := by
    rw [min_eq_left (by linarith [hy.1.2]), max_eq_right (by linarith [hy.1.1])]
  change euclideanFinOneEquiv (euclideanFinOneEquiv.symm
      (euclideanFinOneEquiv y + θ -
        (Real.exp (max (c_min / 2) (min (euclideanFinOneEquiv y) (C_c + 2)) * a) + 1)⁻¹)) =
    euclideanFinOneEquiv y + θ - (Real.exp (euclideanFinOneEquiv y * a) + 1)⁻¹
  rw [euclideanFinOneEquiv.apply_symm_apply, hc_clamp]

private lemma slabOp_fixed_tau_mem {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ c_min C_c R_u Q₀ τ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hc_min : 0 < c_min) (hc_min_lt1 : c_min < 1) (hRu_eq : R_u = max 1 (1 - χ / σ)⁻¹ + 1)
    (hRu : 1 ≤ R_u) (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hc_lo : ∀ τ' ∈ Icc (0 : ℝ) 1, ∀ c u, IsSlabSolution K χ σ a τ' θ c u → 1 ≤ c)
    (hc_hi : ∀ τ' ∈ Icc (0 : ℝ) 1, ∀ c u, IsSlabSolution K χ σ a τ' θ c u → c ≤ C_c)
    {p : ℝ × C(Icc (-a) a, ℝ)} (hp : p ∈ slabClosedBox a c_min C_c R_u)
    (hfix : slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ τ 0 p = p) :
    IsSlabSolution K χ σ a τ θ p.1 (slabBVPMap K χ σ a R_u Q₀ τ 0 ha p) ∧
      p ∈ slabOpenBox a c_min C_c R_u := by
  obtain ⟨hsol, hu_eq⟩ := slabOp_fixed_tau_spec hK ha hσ hRu hQ₀ hc_min hτ hp hfix
  have hc1 := hc_lo τ hτ p.1 _ hsol
  have hc2 := hc_hi τ hτ p.1 _ hsol
  have hwu := slab_upper_bound hK hσ hχσ hτ hsol
  refine ⟨hsol, mem_slabOpenBox_iff.mpr ⟨⟨by linarith, by linarith⟩, fun x ↦ ?_⟩⟩
  rw [hu_eq x.1 x.2]
  exact ⟨by linarith [hsol.nonneg x.2], (hwu x.1 x.2).trans_lt (by rw [hRu_eq]; linarith)⟩

private lemma slabOp_fixed_s_mem {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ c_min C_c R_u Q₀ s : ℝ} (ha : 0 < a) (ha_log : Real.log (1 / θ) < a)
    (hσ : 0 < σ) (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 100) (hCc : 2 ≤ C_c)
    (hc_min : c_min = Real.log (1 / θ - 1) / (2 * a)) (hc_min_pos : 0 < c_min)
    (hRu : 1 ≤ R_u) (hRu_gt : 1 < R_u) (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1)
    (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × C(Icc (-a) a, ℝ)}
    (hp : p ∈ slabClosedBox a c_min C_c R_u)
    (hfix : slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ 0 s p = p) :
    p ∈ slabOpenBox a c_min C_c R_u := by
  obtain ⟨hu_eq, hw_cd, hw_nn, hw_L, hw_R, hmax, hw_ode⟩ :=
    slabOp_fixed_s_spec hK ha hσ hRu hQ₀ hc_min_pos hs hp hfix
  have hc_pos : 0 < p.1 := hc_min_pos.trans_le (mem_slabClosedBox_iff.mp hp).1.1
  obtain ⟨hc_lo', hc_hi', hw_le1⟩ := slab_homotopy_bounds_of_fixed_s ha ha_log hθ_pos hθ_lt hs
    hc_pos hw_cd hw_nn hw_L hw_R hmax hw_ode
  have h1θ : 1 < 1 / θ - 1 := by
    have : 100 < 1 / θ := (lt_div_iff₀ hθ_pos).mpr (by linarith)
    linarith
  have hc_star_pos : 0 < Real.log (1 / θ - 1) / a := div_pos (Real.log_pos h1θ) ha
  have hhalf : c_min = (Real.log (1 / θ - 1) / a) / 2 := by rw [hc_min]; ring
  have hc_lt' : c_min < p.1 := by
    rw [hhalf]; exact (half_lt_self hc_star_pos).trans_le hc_lo'
  refine mem_slabOpenBox_iff.mpr ⟨⟨hc_lt', by linarith⟩, fun x ↦ ?_⟩
  rw [hu_eq x.1 x.2]
  exact ⟨by linarith [hw_nn x.1 x.2], by linarith [hw_le1 x.1 x.2]⟩

private lemma exists_slabSolution_of_a_priori {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ : ℝ} (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2)
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 100) (hθ_mon : θ < monThreshold χ σ)
    (ha1 : 1 ≤ a) (ha_log : Real.log (1 / θ) < a)
    (C_c : ℝ) (hCc : 2 ≤ C_c)
    (hc_lo : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ c u, IsSlabSolution K χ σ a τ θ c u → 1 ≤ c)
    (hc_hi : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ c u, IsSlabSolution K χ σ a τ θ c u → c ≤ C_c) :
    ∃ c : ℝ, ∃ u : ℝ → ℝ, IsSlabSolution K χ σ a 1 θ c u ∧ ∀ x ∈ Icc (-a) 0, θ ≤ u x := by
  have ha : 0 < a := by linarith
  let R_u : ℝ := max 1 (1 - χ / σ)⁻¹ + 1
  have hRu_eq : R_u = max 1 (1 - χ / σ)⁻¹ + 1 := rfl
  have hRu : 1 ≤ R_u := by dsimp [R_u]; linarith [le_max_left (1 : ℝ) (1 - χ / σ)⁻¹]
  have hRu_gt : 1 < R_u := by dsimp [R_u]; linarith [le_max_left (1 : ℝ) (1 - χ / σ)⁻¹]
  let Q₀ : ℝ := R_u + |χ| / σ * R_u + 1
  have hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1 := rfl
  let c_min : ℝ := Real.log (1 / θ - 1) / (2 * a)
  have h1θ : 1 < 1 / θ - 1 := by
    have : 100 < 1 / θ := (lt_div_iff₀ hθ_pos).mpr (by linarith)
    linarith
  have hc_min_pos : 0 < c_min := div_pos (Real.log_pos h1θ) (by positivity)
  have hc_min_lt_one : c_min < 1 := by
    dsimp [c_min]; rw [div_lt_one (by positivity)]
    exact ((Real.log_lt_log (by linarith) (by linarith : 1 / θ - 1 < 1 / θ)).trans ha_log).trans
      (by linarith)
  have hH₁_adm : IsCompactAdmissibleHomotopyOn
      (fun τ p ↦ slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ τ 0 p)
      (slabOpenBox a c_min C_c R_u) :=
    isCompactAdmissibleHomotopyOn_slabOp hK ha hσ hRu hQ₀ hc_min_pos.le (by linarith)
      continuousOn_id continuousOn_const fun τ hτ p hp hfix ↦
        (slabOp_fixed_tau_mem hK ha hσ hχσ hc_min_pos hc_min_lt_one hRu_eq hRu hQ₀ hτ
          hc_lo hc_hi hp hfix).2
  have hH₂_adm : IsCompactAdmissibleHomotopyOn
      (fun s p ↦ slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ 0 s p)
      (slabOpenBox a c_min C_c R_u) :=
    isCompactAdmissibleHomotopyOn_slabOp hK ha hσ hRu hQ₀ hc_min_pos.le (by linarith)
      continuousOn_const continuousOn_id fun s hs p hp hfix ↦
        slabOp_fixed_s_mem hK ha ha_log hσ hθ_pos hθ_lt hCc rfl hc_min_pos hRu hRu_gt hQ₀ hs hp hfix
  have hidx_eq : leraySchauderIndex
      (slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ 1 0) (slabOpenBox a c_min C_c R_u) =
      leraySchauderIndex
      (slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ 0 1) (slabOpenBox a c_min C_c R_u) :=
    (leraySchauderIndex_homotopy hH₁_adm).symm.trans (leraySchauderIndex_homotopy hH₂_adm)
  have hidx_neg := leraySchauderIndex_slabOp_zero_one hK ha ha_log hσ hθ_pos hθ_lt hRu hRu_gt hCc
    rfl hQ₀ (hH₂_adm.at_mem ⟨zero_le_one, le_rfl⟩)
  obtain ⟨p, hpU, hpfix⟩ := exists_fixedPoint_of_leraySchauderIndex_ne_zero
    (hH₁_adm.at_mem ⟨zero_le_one, le_rfl⟩) (by rw [hidx_eq, hidx_neg]; norm_num)
  have hsol := (slabOp_fixed_tau_mem hK ha hσ hχσ hc_min_pos hc_min_lt_one hRu_eq hRu hQ₀
    ⟨zero_le_one, le_rfl⟩ hc_lo hc_hi (closure_slabOpenBox_subset (subset_closure hpU)) hpfix).1
  exact ⟨p.1, _, hsol, slab_ge_theta_left hK hσ hχσ ⟨zero_le_one, le_rfl⟩ hθ_mon hsol⟩

private lemma slab_speed_upper_bound_sum {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ a τ θ c : ℝ}
    {u : ℝ → ℝ} (hσ : 0 < σ) (hχ : χ < 1 / 2) (hχσ : χ / σ < 1 / 2) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hθ : 0 < θ) (hθ_mon : θ < monThreshold χ σ) (ha : Real.log (1 / θ) < a)
    (hsol : IsSlabSolution K χ σ a τ θ c u) : c ≤ 2 + |χ| / σ + |χ| / 2 := by
  have hspd := slab_speed_upper_bound hK hσ hχ hχσ hτ hθ hθ_mon ha hsol
  have h1 := hspd.1.trans hspd.2
  have h2 : τ * |χ| / σ ≤ |χ| / σ := by
    rw [show τ * |χ| / σ = τ * (|χ| / σ) by ring]
    exact mul_le_of_le_one_left (div_nonneg (abs_nonneg χ) hσ.le) hτ.2
  have h3 : τ * |χ| / 2 ≤ |χ| / 2 := by
    rw [show τ * |χ| / 2 = τ * (|χ| / 2) by ring]
    exact mul_le_of_le_one_left (by positivity) hτ.2
  linarith

/-- **Existence of a finite-slab solution (`p:slab`)**: there exists
`θ₀ ∈ (0, slabMonThreshold χ σ)` such that for any `θ ∈ (0, θ₀)` and sufficiently large `a`
(depending on `θ`), there exists a `τ = 1` solution `(c, u)` of `\eqref{e:slab}` satisfying
`u ≥ θ` on `[-a, 0]`. -/
theorem exists_slabSolution {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ : ℝ}
    (hσ : 0 < σ) (hχ : χ < 1 / 2) (hχσ : χ / σ < 1 / 2) :
    ∃ θ₀ ∈ Ioo (0 : ℝ) (slabMonThreshold χ σ), ∀ θ ∈ Ioo 0 θ₀, ∃ a₀ ≥ (1 : ℝ),
      ∀ a > a₀, ∃ c : ℝ, ∃ u : ℝ → ℝ,
        IsSlabSolution K χ σ a 1 θ c u ∧ ∀ x ∈ Icc (-a) 0, θ ≤ u x := by
  obtain ⟨θ₀, hθ₀, a₁, ha₁, hlow⟩ := slab_speed_lower_bound hK hσ hχσ zero_lt_one
  refine ⟨θ₀, hθ₀, fun θ hθ ↦ ⟨max a₁ (Real.log (1 / θ)), ha₁.trans (le_max_left _ _), ?_⟩⟩
  intro a ha
  have ha₁_lt : a₁ < a := (le_max_left _ _).trans_lt ha
  have ha_log : Real.log (1 / θ) < a := (le_max_right _ _).trans_lt ha
  have hθ_slab : θ < slabMonThreshold χ σ := hθ.2.trans hθ₀.2
  have hθ_lt100 : θ < 1 / 100 := hθ_slab.trans_le (slabMonThreshold_le_hundredth χ σ)
  have hθ_mon : θ < monThreshold χ σ := hθ_slab.trans_le (slabMonThreshold_le_monThreshold χ σ)
  let C_c : ℝ := 2 + |χ| / σ + |χ| / 2
  have hCc2 : 2 ≤ C_c := by
    have : 0 ≤ |χ| / σ := div_nonneg (abs_nonneg χ) hσ.le
    have : 0 ≤ |χ| / 2 := by positivity
    dsimp [C_c]; linarith
  exact exists_slabSolution_of_a_priori hK hσ hχσ hθ.1 hθ_lt100 hθ_mon (ha₁.trans ha₁_lt.le)
    ha_log C_c hCc2 (fun τ hτ c u hsol ↦ by linarith [hlow τ hτ θ hθ a ha₁_lt c u hsol])
    (fun τ hτ c u hsol ↦ slab_speed_upper_bound_sum hK hσ hχ hχσ hτ hθ.1 hθ_mon ha_log hsol)

/-- **Uniform small-advection finite-slab existence**: for any fixed `θ ∈ (0, 1 / 100)`,
`|χ| (1 + σ⁻¹) ≤ 1 / 64`, and `max (2 π + 1) (log (1 / θ)) < a`, there exists a `τ = 1` slab
solution `(c, u)` with `1 ≤ c ≤ 2 + |χ| / σ + |χ| / 2` and `u ≥ θ` on `[-a, 0]`. -/
theorem exists_slabSolution_uniform_small {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ : ℝ} (hσ : 0 < σ) (hsm : |χ| * (1 + σ⁻¹) ≤ 1 / 64)
    (hθ : θ ∈ Ioo (0 : ℝ) (1 / 100)) (ha : max (2 * Real.pi + 1) (Real.log (1 / θ)) < a) :
    ∃ c : ℝ, ∃ u : ℝ → ℝ,
      IsSlabSolution K χ σ a 1 θ c u ∧ 1 ≤ c ∧ c ≤ 2 + |χ| / σ + |χ| / 2 ∧
        ∀ x ∈ Icc (-a) 0, θ ≤ u x := by
  have hχσ_bd : |χ| / σ ≤ 1 / 64 := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (by linarith [inv_pos.mpr hσ]) (abs_nonneg _)).trans hsm
  have hχ_bd : |χ| ≤ 1 / 64 :=
    (le_mul_of_one_le_right (abs_nonneg _) (by linarith [inv_pos.mpr hσ])).trans hsm
  have hχ : χ < 1 / 2 := (le_abs_self χ).trans_lt (by linarith)
  have hχσ : χ / σ < 1 / 2 :=
    (div_le_div_of_nonneg_right (le_abs_self χ) hσ.le).trans_lt (by linarith)
  have hmon : (1 / 100 : ℝ) ≤ monThreshold χ σ := by
    rw [monThreshold_def]; split_ifs with hχ0
    · have h1 : -(χ / (2 * σ)) ≤ 1 / 128 := by
        rw [← neg_div, ← abs_of_nonpos hχ0]; linarith [show |χ| / (2 * σ) = (|χ| / σ) / 2 by ring]
      have hpos : 0 < 1 - χ / (2 * σ) := by
        linarith [div_nonpos_of_nonpos_of_nonneg hχ0 (by positivity : (0 : ℝ) ≤ 2 * σ)]
      exact le_trans (by norm_num) ((inv_le_inv₀ two_pos hpos).mpr (by linarith))
    · push Not at hχ0
      have hχσ' : χ / σ ≤ 1 / 64 := (by rwa [abs_of_pos hχ0] at hχσ_bd : χ / σ ≤ 1 / 64)
      have hden : (1 - χ / σ) ^ 2 ≤ 1 := by have := div_pos hχ0 hσ; nlinarith
      rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]
      linarith [show 2 * χ / σ = 2 * (χ / σ) by ring]
  have hθ_mon : θ < monThreshold χ σ := hθ.2.trans_le hmon
  have ha_pi : 2 * Real.pi + 1 < a := (le_max_left _ _).trans_lt ha
  have ha_log : Real.log (1 / θ) < a := (le_max_right _ _).trans_lt ha
  have ha1 : 1 ≤ a := by linarith [Real.pi_pos]
  let C_c : ℝ := 2 + |χ| / σ + |χ| / 2
  have hCc2 : 2 ≤ C_c := by
    have : 0 ≤ |χ| / σ := div_nonneg (abs_nonneg χ) hσ.le
    have : 0 ≤ |χ| / 2 := by positivity
    dsimp [C_c]; linarith
  have hc_up : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ c u, IsSlabSolution K χ σ a τ θ c u → c ≤ C_c :=
    fun _ hτ _ _ hsol ↦ slab_speed_upper_bound_sum hK hσ hχ hχσ hτ hθ.1 hθ_mon ha_log hsol
  obtain ⟨c, u, hsol, hleft⟩ := exists_slabSolution_of_a_priori hK hσ hχσ hθ.1 hθ.2 hθ_mon ha1
    ha_log C_c hCc2
    (fun τ hτ c u hsol ↦ slab_speed_ge_one_of_small_param hK hσ hsm hτ hθ ha_pi hsol) hc_up
  exact ⟨c, u, hsol, slab_speed_ge_one_of_small_param hK hσ hsm ⟨zero_le_one, le_rfl⟩ hθ ha_pi hsol,
    hc_up 1 ⟨zero_le_one, le_rfl⟩ c u hsol, hleft⟩

end LeraySchauderExistence

end Papers.arxiv_2102_06065
