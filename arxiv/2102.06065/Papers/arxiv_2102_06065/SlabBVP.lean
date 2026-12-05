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

public import PaperLib.Dynamics.FixedPoints.LeraySchauderIndex
public import Papers.arxiv_2102_06065.SlabBounds

import PaperLib.Analysis.ODE.DirichletBVP
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2102_06065.LinearODE
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Finite-Slab Leray–Schauder Operator, A Priori Compactness, and Linear Comparison Profile

This module constructs the Leray–Schauder fixed-point operator `slabOp` on `ℝ × C([-a, a], ℝ)`
used to prove Proposition `p:slab` of `arXiv:2102.06065`, establishes its continuity, compactness,
and fixed-point characterizations along both the `τ`-homotopy and the linear-profile homotopy `s`,
and packages the linear comparison profile `slabLinearProfile` at `(τ, s) = (0, 1)`.

## Main declarations

- `le_zero_of_deriv2_add_mul_deriv_nonneg`: 1D elliptic maximum principle for
  `d'' + c d' ≥ 0` on `(-a, a)`.
- `slabLinearProfile`, `slabLinearCont`,
  `slabLinearProfile_props`, `continuous_slabLinearCont`,
  `exp_add_one_inv_strictAnti`: exact linear-advection Dirichlet comparison profile.
- `slabOpenBox`, `slabClosedBox`,
  `isOpen_slabOpenBox`, `closure_slabOpenBox_subset`: open and
  closed a priori boxes in `ℝ × C([-a, a], ℝ)`.
- `slabBVPMap`, `slabBVPCont`, `slabOp`:
  linearized finite-slab Dirichlet solver and Leray–Schauder fixed-point operator.
- `slabOp_eq_linear_at_zero_one`, `slabOp_fixed_tau_spec`,
  `slabOp_fixed_s_spec`, `isCompactAdmissibleHomotopyOn_slabOp`:
  homotopy admissibility and fixed-point characterizations for `SlabExistence`.

## Source correspondence

- `negative_chemo.tex`: operator setup for `\label{p:slab}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_06065

open Dynamics Filter MeasureTheory Metric Real Set Topology

/-! ### 1. Continuous Clamped Slab Extension and Right-Half Maximum -/

section ContinuousExtension

private noncomputable def slabExtCont (a : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  let tL := max 0 (min 1 (-a - x))
  let tR := max 0 (min 1 (x - a))
  tL + (1 - tL - tR) * v (max (-a) (min x a))

private lemma continuous_slabExtCont (a : ℝ) {v : ℝ → ℝ} (hv : Continuous v) :
    Continuous (slabExtCont a v) := by
  have htL : Continuous fun x : ℝ ↦ max (0 : ℝ) (min 1 (-a - x)) := by fun_prop
  have htR : Continuous fun x : ℝ ↦ max (0 : ℝ) (min 1 (x - a)) := by fun_prop
  have hcl : Continuous fun x : ℝ ↦ v (max (-a) (min x a)) :=
    hv.comp (continuous_const.max (continuous_id.min continuous_const))
  exact htL.add (((continuous_const.sub htL).sub htR).mul hcl)

private lemma slabExtCont_weights {a x : ℝ} (ha : 0 < a) :
    let tL := max 0 (min 1 (-a - x))
    let tR := max 0 (min 1 (x - a))
    0 ≤ tL ∧ 0 ≤ tR ∧ tL + tR ≤ 1 ∧ 0 ≤ 1 - tL - tR ∧ 1 - tL - tR ≤ 1 := by
  dsimp only
  have htL0 : 0 ≤ max (0 : ℝ) (min 1 (-a - x)) := le_max_left _ _
  have htR0 : 0 ≤ max (0 : ℝ) (min 1 (x - a)) := le_max_left _ _
  have htL1 : max (0 : ℝ) (min 1 (-a - x)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have htR1 : max (0 : ℝ) (min 1 (x - a)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hsum : max (0 : ℝ) (min 1 (-a - x)) + max (0 : ℝ) (min 1 (x - a)) ≤ 1 := by
    rcases le_total x 0 with hx | hx
    · have htR : max (0 : ℝ) (min 1 (x - a)) = 0 :=
        max_eq_left ((min_le_right _ _).trans (by linarith))
      linarith
    · have htL : max (0 : ℝ) (min 1 (-a - x)) = 0 :=
        max_eq_left ((min_le_right _ _).trans (by linarith))
      linarith
  exact ⟨htL0, htR0, hsum, by linarith, by linarith⟩

private lemma slabExtCont_bounds {a M : ℝ} (ha : 0 < a) (hM : 1 ≤ M) {v : ℝ → ℝ}
    (hv : ∀ y ∈ Icc (-a) a, 0 ≤ v y ∧ v y ≤ M) (x : ℝ) :
    0 ≤ slabExtCont a v x ∧ slabExtCont a v x ≤ M := by
  obtain ⟨htL0, _, _, h1nn, _⟩ := slabExtCont_weights (a := a) (x := x) ha
  have hcl : max (-a) (min x a) ∈ Icc (-a) a :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hv_bd := hv _ hcl
  dsimp only [slabExtCont]
  have h1nn_pos : 0 ≤ (1 - max 0 (min 1 (-a - x)) - max 0 (min 1 (x - a))) *
      v (max (-a) (min x a)) := mul_nonneg h1nn hv_bd.1
  refine ⟨add_nonneg htL0 h1nn_pos, ?_⟩
  have h1 : max 0 (min 1 (-a - x)) +
      (1 - max 0 (min 1 (-a - x)) - max 0 (min 1 (x - a))) * v (max (-a) (min x a)) ≤
      max 0 (min 1 (-a - x)) * M +
      (1 - max 0 (min 1 (-a - x)) - max 0 (min 1 (x - a))) * M :=
    add_le_add (le_mul_of_one_le_right htL0 hM) (mul_le_mul_of_nonneg_left hv_bd.2 h1nn)
  have h2 : max 0 (min 1 (-a - x)) +
      (1 - max 0 (min 1 (-a - x)) - max 0 (min 1 (x - a))) ≤ 1 := by linarith
  calc _ ≤ (max 0 (min 1 (-a - x)) +
        (1 - max 0 (min 1 (-a - x)) - max 0 (min 1 (x - a)))) * M := by linarith
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right h2 (by linarith)
    _ = M := one_mul M

private lemma slabExtCont_sub_abs_le {a M : ℝ} (ha : 0 < a) {v₁ v₂ : ℝ → ℝ}
    (hdiff : ∀ y ∈ Icc (-a) a, |v₁ y - v₂ y| ≤ M) (x : ℝ) :
    |slabExtCont a v₁ x - slabExtCont a v₂ x| ≤ M := by
  obtain ⟨_, _, _, h1nn, h1le⟩ := slabExtCont_weights (a := a) (x := x) ha
  have hcl : max (-a) (min x a) ∈ Icc (-a) a :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hsub : slabExtCont a v₁ x - slabExtCont a v₂ x =
      (1 - max 0 (min 1 (-a - x)) - max 0 (min 1 (x - a))) *
        (v₁ (max (-a) (min x a)) - v₂ (max (-a) (min x a))) := by
    dsimp only [slabExtCont]; ring
  rw [hsub, abs_mul, abs_of_nonneg h1nn]
  exact (mul_le_mul_of_nonneg_left (hdiff _ hcl) h1nn).trans (mul_le_of_le_one_left
    ((abs_nonneg _).trans (hdiff _ hcl)) h1le)

private lemma slabExtCont_eq_slabExt {a : ℝ} (ha : 0 < a) {v : ℝ → ℝ}
    (hL : v (-a) = 1) (hR : v a = 0) (x : ℝ) : slabExtCont a v x = slabExt a v x := by
  by_cases h1 : x ≤ -a
  · have htR : max (0 : ℝ) (min 1 (x - a)) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    have hcl : max (-a) (min x a) = -a := by
      rw [min_eq_left (by linarith : x ≤ a), max_eq_left h1]
    rw [slabExt_of_le_neg h1]; dsimp only [slabExtCont]; rw [htR, hcl, hL]; ring
  · push Not at h1
    by_cases h2 : x < a
    · have htL : max (0 : ℝ) (min 1 (-a - x)) = 0 :=
        max_eq_left ((min_le_right _ _).trans (by linarith))
      have htR : max (0 : ℝ) (min 1 (x - a)) = 0 :=
        max_eq_left ((min_le_right _ _).trans (by linarith))
      have hcl : max (-a) (min x a) = x := by
        rw [min_eq_left h2.le, max_eq_right h1.le]
      rw [slabExt_of_mem_Ioo ⟨h1, h2⟩]; dsimp only [slabExtCont]; rw [htL, htR, hcl]; ring
    · push Not at h2
      have htL : max (0 : ℝ) (min 1 (-a - x)) = 0 :=
        max_eq_left ((min_le_right _ _).trans (by linarith))
      have hcl : max (-a) (min x a) = a := by
        rw [min_eq_right h2, max_eq_right (by linarith : -a ≤ a)]
      rw [slabExt_of_ge ha h2]; dsimp only [slabExtCont]; rw [htL, hcl, hR]; ring

private lemma abs_max_zero_sub_le (y₁ y₂ : ℝ) : |max y₁ 0 - max y₂ 0| ≤ |y₁ - y₂| := by
  rw [abs_sub_le_iff]; constructor <;>
  · rcases le_total y₁ 0 with h₁ | h₁ <;> rcases le_total y₂ 0 with h₂ | h₂ <;>
      simp only [max_eq_left, max_eq_right, h₁, h₂] <;>
      linarith [abs_nonneg (y₁ - y₂), le_abs_self (y₁ - y₂), neg_le_abs (y₁ - y₂)]

private lemma abs_min_const_sub_le (R y₁ y₂ : ℝ) : |min R y₁ - min R y₂| ≤ |y₁ - y₂| := by
  rw [abs_sub_le_iff]; constructor <;>
  · rcases le_total R y₁ with h₁ | h₁ <;> rcases le_total R y₂ with h₂ | h₂ <;>
      simp only [min_eq_left, min_eq_right, h₁, h₂] <;>
      linarith [abs_nonneg (y₁ - y₂), le_abs_self (y₁ - y₂), neg_le_abs (y₁ - y₂)]

private noncomputable def clampPosExt (a R_u : ℝ) (ha : 0 < a) (u : C(Icc (-a) a, ℝ))
    (x : ℝ) : ℝ :=
  min R_u (max (u (Set.projIcc (-a) a (by linarith) x)) 0)

private lemma continuous_clampPosExt {a R_u : ℝ} (ha : 0 < a) (u : C(Icc (-a) a, ℝ)) :
    Continuous (clampPosExt a R_u ha u) :=
  continuous_const.min
    ((u.continuous.comp (continuous_projIcc (h := by linarith))).max continuous_const)

private lemma clampPosExt_bounds {a R_u : ℝ} (ha : 0 < a) (hRu : 0 ≤ R_u) (u : C(Icc (-a) a, ℝ))
    (x : ℝ) : 0 ≤ clampPosExt a R_u ha u x ∧ clampPosExt a R_u ha u x ≤ R_u :=
  ⟨le_min hRu (le_max_right _ _), min_le_left _ _⟩

private lemma clampPosExt_eq_of_mem {a R_u : ℝ} (ha : 0 < a) {u : C(Icc (-a) a, ℝ)}
    {x : ℝ} (hx : x ∈ Icc (-a) a) (h0 : 0 ≤ u ⟨x, hx⟩) (h1 : u ⟨x, hx⟩ ≤ R_u) :
    clampPosExt a R_u ha u x = u ⟨x, hx⟩ := by
  simp only [clampPosExt, Set.projIcc_of_mem (by linarith) hx, max_eq_left h0, min_eq_right h1]

private lemma clampPosExt_sub_abs_le {a R_u : ℝ} (ha : 0 < a) (u₁ u₂ : C(Icc (-a) a, ℝ))
    (x : ℝ) : |clampPosExt a R_u ha u₁ x - clampPosExt a R_u ha u₂ x| ≤ ‖u₁ - u₂‖ :=
  (abs_min_const_sub_le R_u _ _).trans <| (abs_max_zero_sub_le _ _).trans <| by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (u₁ - u₂) _

private noncomputable def rightMax (a : ℝ) (ha : 0 < a) (u : C(Icc (-a) a, ℝ)) : ℝ :=
  sSup ((fun x : ℝ ↦ u (Set.projIcc (-a) a (by linarith) x)) '' Icc 0 a)

private lemma rightMax_isGreatest {a : ℝ} (ha : 0 < a) (u : C(Icc (-a) a, ℝ)) :
    IsGreatest ((fun x : ℝ ↦ u (Set.projIcc (-a) a (by linarith) x)) '' Icc 0 a)
      (rightMax a ha u) :=
  (isCompact_Icc.image_of_continuousOn
    (u.continuous.comp (continuous_projIcc (h := by linarith))).continuousOn).isGreatest_sSup
    ⟨u (Set.projIcc (-a) a (by linarith) 0), 0, ⟨le_rfl, ha.le⟩, rfl⟩

private lemma rightMax_sub_abs_le {a : ℝ} (ha : 0 < a) (u₁ u₂ : C(Icc (-a) a, ℝ)) :
    |rightMax a ha u₁ - rightMax a ha u₂| ≤ ‖u₁ - u₂‖ := by
  have h1 : ∀ u v : C(Icc (-a) a, ℝ), rightMax a ha u - rightMax a ha v ≤ ‖u - v‖ := by
    intro u v
    obtain ⟨x, _, hux⟩ := (rightMax_isGreatest ha u).1
    have hvx : v (Set.projIcc (-a) a (by linarith) x) ≤ rightMax a ha v :=
      (rightMax_isGreatest ha v).2 ⟨x, ‹_›, rfl⟩
    have hnd : |u (Set.projIcc (-a) a (by linarith) x) -
        v (Set.projIcc (-a) a (by linarith) x)| ≤ ‖u - v‖ := by
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (u - v) _
    rw [← hux]; linarith [(abs_le.mp hnd).2]
  rw [abs_le]; refine ⟨?_, h1 u₁ u₂⟩
  have := h1 u₂ u₁; rw [norm_sub_rev] at this; linarith

private lemma isGreatest_iff_rightMax {a θ : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (u : C(Icc (-a) a, ℝ)) (hu : ∀ (x : ℝ) (hx : x ∈ Icc (-a) a), u ⟨x, hx⟩ = f x) :
    IsGreatest (f '' Icc 0 a) θ ↔ rightMax a ha u = θ := by
  have himg : f '' Icc 0 a =
      (fun x : ℝ ↦ u (Set.projIcc (-a) a (by linarith) x)) '' Icc 0 a := by
    ext y; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
    · have hx' : x ∈ Icc (-a) a := ⟨by linarith [hx.1], hx.2⟩
      dsimp only; rw [Set.projIcc_of_mem (by linarith) hx', hu x hx']
    · have hx' : x ∈ Icc (-a) a := ⟨by linarith [hx.1], hx.2⟩
      dsimp only; rw [Set.projIcc_of_mem (by linarith) hx', hu x hx']
  rw [himg]
  exact ⟨fun h ↦ (rightMax_isGreatest ha u).unique h, fun h ↦ h ▸ rightMax_isGreatest ha u⟩

end ContinuousExtension

/-! ### 2. Homotopy Maximum Principles and Linear Comparison Profile -/

section LinearProfileAndMaxPrinciple

/-- Elliptic maximum principle on `[-a, a]`: if `d'' + c d' ≥ 0` wherever `d > 0` on `(-a, a)`
with `c > 0` and `d (±a) ≤ 0`, then `d ≤ 0` on `[-a, a]`. -/
lemma le_zero_of_deriv2_add_mul_deriv_nonneg {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {d : ℝ → ℝ} (hd_cont : ContinuousOn d (Icc (-a) a))
    (hd_diff : ∀ x ∈ Ioo (-a) a,
      HasDerivAt d (deriv d x) x ∧ HasDerivAt (deriv d) (deriv (deriv d) x) x)
    (hL : d (-a) ≤ 0) (hR : d a ≤ 0)
    (hineq : ∀ x ∈ Ioo (-a) a, 0 < d x → 0 ≤ deriv (deriv d) x + c * deriv d x) :
    ∀ x ∈ Icc (-a) a, d x ≤ 0 := by
  intro x hx; by_contra hpos; push Not at hpos
  let ε : ℝ := d x / (2 * Real.exp (c * a))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let h : ℝ → ℝ := fun t ↦ d t + ε * (Real.exp (c * t) - Real.exp (c * a))
  have h_le_d : ∀ t ∈ Icc (-a) a, h t ≤ d t := fun t ht ↦ by
    have hex : Real.exp (c * t) ≤ Real.exp (c * a) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hc.le)
    dsimp [h]; nlinarith
  have hx_pos : 0 < h x := by
    have h1 : ε * (Real.exp (c * x) - Real.exp (c * a)) ≥ -(d x / 2) := by
      have hmul : ε * Real.exp (c * a) = d x / 2 := by
        dsimp [ε]; field_simp [(Real.exp_pos (c * a)).ne']
      nlinarith [Real.exp_pos (c * x)]
    dsimp [h]; linarith
  have h_cont : ContinuousOn h (Icc (-a) a) := hd_cont.add
    (continuousOn_const.mul
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).continuousOn))
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ h_cont
  have hx₀_pos : 0 < h x₀ := hx_pos.trans_le (hmax hx)
  have hdx₀_pos : 0 < d x₀ := hx₀_pos.trans_le (h_le_d x₀ hx₀)
  have hx₀_oo : x₀ ∈ Ioo (-a) a :=
    ⟨lt_of_le_of_ne hx₀.1 fun heq ↦ by
      have hhl : h (-a) ≤ 0 := (h_le_d (-a) ⟨le_rfl, by linarith⟩).trans hL
      linarith [heq ▸ hx₀_pos],
     lt_of_le_of_ne hx₀.2 fun heq ↦ by
      have hhr : h a ≤ 0 := (h_le_d a ⟨by linarith, le_rfl⟩).trans hR
      linarith [heq ▸ hx₀_pos]⟩
  have hExp_d1 : ∀ t, HasDerivAt (fun s : ℝ ↦ ε * (Real.exp (c * s) - Real.exp (c * a)))
      (ε * c * Real.exp (c * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    convert (h1.exp.sub_const (Real.exp (c * a))).const_mul ε using 1; ring
  have hExp_d2 : HasDerivAt (fun s : ℝ ↦ ε * c * Real.exp (c * s))
      (ε * c ^ 2 * Real.exp (c * x₀)) x₀ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s) c x₀ := by simpa using (hasDerivAt_id x₀).const_mul c
    convert h1.exp.const_mul (ε * c) using 1; ring
  have hloc := ODE.deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax
    (hmax.isLocalMax (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2))
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx₀_oo) fun t ht ↦
      (hd_diff t ht).1.fun_add (hExp_d1 t))
    ((hd_diff x₀ hx₀_oo).2.fun_add hExp_d2)
  have hd_ode := hineq x₀ hx₀_oo hdx₀_pos
  have hpos_exp : 0 < 2 * ε * c ^ 2 * Real.exp (c * x₀) := by positivity
  have hc1 : c * (deriv d x₀ + ε * c * Real.exp (c * x₀)) = 0 := by rw [hloc.1, mul_zero]
  linarith [hloc.2]

/-- Explicit solution `(e^{-c x} - e^{-c a}) / (e^{c a} - e^{-c a})` of `-w'' - c w' = 0` with
Dirichlet boundary data `w(-a) = 1`, `w(a) = 0`. -/
@[expose] noncomputable def slabLinearProfile (a c x : ℝ) : ℝ :=
  (Real.exp (-c * x) - Real.exp (-c * a)) / (Real.exp (c * a) - Real.exp (-c * a))

lemma slabLinearProfile_def (a c x : ℝ) :
    slabLinearProfile a c x =
      (Real.exp (-c * x) - Real.exp (-c * a)) / (Real.exp (c * a) - Real.exp (-c * a)) := rfl

/-- Regularity, ODE, boundary values, monotonicity, and value at `0` of `slabLinearProfile`. -/
lemma slabLinearProfile_props {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ContDiff ℝ 2 (slabLinearProfile a c) ∧
    (∀ x, -(deriv (deriv (slabLinearProfile a c)) x) - c * deriv (slabLinearProfile a c) x = 0) ∧
    slabLinearProfile a c (-a) = 1 ∧ slabLinearProfile a c a = 0 ∧
    (∀ x ∈ Icc (-a) a, 0 ≤ slabLinearProfile a c x ∧ slabLinearProfile a c x ≤ 1) ∧
    Antitone (slabLinearProfile a c) ∧
    slabLinearProfile a c 0 = (Real.exp (c * a) + 1)⁻¹ := by
  let D : ℝ := Real.exp (c * a) - Real.exp (-c * a)
  have hD_pos : 0 < D := sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  have hcd : ContDiff ℝ 2 (slabLinearProfile a c) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).div_const D
  have hd1 : ∀ x, HasDerivAt (slabLinearProfile a c) (-c * Real.exp (-c * x) / D) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have h2 := ((h1.exp.sub_const (Real.exp (-c * a))).div_const D)
    have hfn : (fun t ↦ (Real.exp (-c * t) - Real.exp (-c * a)) / D) = slabLinearProfile a c := rfl
    rw [hfn] at h2
    exact h2.congr_deriv (by ring)
  have hd1_eq : deriv (slabLinearProfile a c) = fun x ↦ -c * Real.exp (-c * x) / D :=
    funext fun x ↦ (hd1 x).deriv
  have hd2 : ∀ x, HasDerivAt (deriv (slabLinearProfile a c)) (c ^ 2 * Real.exp (-c * x) / D) x :=
    fun x ↦ by
      rw [hd1_eq]
      have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) x := by
        simpa using (hasDerivAt_id x).const_mul (-c)
      exact ((h1.exp.const_mul (-c)).div_const D).congr_deriv (by ring)
  have hanti : Antitone (slabLinearProfile a c) :=
    antitone_of_deriv_nonpos (hcd.differentiable (by decide)) fun x ↦ by
      rw [hd1_eq]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le) hD_pos.le
  have hL : slabLinearProfile a c (-a) = 1 := by
    rw [slabLinearProfile_def, show -c * -a = c * a by ring]
    exact div_self hD_pos.ne'
  have hR : slabLinearProfile a c a = 0 := by
    simp only [slabLinearProfile, sub_self, zero_div]
  have h0 : slabLinearProfile a c 0 = (Real.exp (c * a) + 1)⁻¹ := by
    simp only [slabLinearProfile, mul_zero, Real.exp_zero]
    have hmul : (1 - Real.exp (-c * a)) * (Real.exp (c * a) + 1) =
        Real.exp (c * a) - Real.exp (-c * a) := by
      have h1 : Real.exp (-c * a) * Real.exp (c * a) = 1 := by
        rw [← Real.exp_add, show -c * a + c * a = 0 by ring, Real.exp_zero]
      linear_combination -h1
    have hne1 : Real.exp (c * a) + 1 ≠ 0 := by positivity
    rw [← hmul]
    have hne2 : 1 - Real.exp (-c * a) ≠ 0 := fun h ↦ by
      have := Real.exp_lt_one_iff.mpr (show -c * a < 0 by nlinarith)
      linarith
    rw [div_mul_eq_div_div, div_self hne2, one_div]
  refine ⟨hcd, fun x ↦ ?_, hL, hR, fun x hx ↦ ⟨?_, ?_⟩, hanti, h0⟩
  · rw [(hd2 x).deriv, hd1_eq]; ring
  · rw [← hR]; exact hanti hx.2
  · rw [← hL]; exact hanti hx.1

/-- Continuous-map wrapper for `slabLinearProfile` clamped to `[c₀, c₁]`. -/
@[expose] noncomputable def slabLinearCont (a c₀ c₁ : ℝ) (ha : 0 < a) (hc₀ : 0 < c₀)
    (c : ℝ) : C(Icc (-a) a, ℝ) :=
  ⟨fun x : Icc (-a) a ↦ slabLinearProfile a (max c₀ (min c c₁)) x.1,
   ((slabLinearProfile_props ha (lt_of_lt_of_le hc₀ (le_max_left c₀ (min c c₁)))).1.continuous).comp
     continuous_subtype_val⟩

@[simp] lemma slabLinearCont_apply (a c₀ c₁ : ℝ) (ha : 0 < a) (hc₀ : 0 < c₀)
    (c : ℝ) (x : Icc (-a) a) :
    slabLinearCont a c₀ c₁ ha hc₀ c x = slabLinearProfile a (max c₀ (min c c₁)) x.1 := rfl

/-- Continuity of `slabLinearCont` as a map `ℝ → C([-a, a], ℝ)`. -/
lemma continuous_slabLinearCont {a c₀ c₁ : ℝ} (ha : 0 < a) (hc₀ : 0 < c₀) :
    Continuous (slabLinearCont a c₀ c₁ ha hc₀) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hclamp : Continuous (fun p : ℝ × Icc (-a) a ↦ max c₀ (min p.1 c₁)) :=
    continuous_const.max (continuous_fst.min continuous_const)
  have hD_ne : ∀ p : ℝ × Icc (-a) a,
      Real.exp (max c₀ (min p.1 c₁) * a) - Real.exp (-max c₀ (min p.1 c₁) * a) ≠ 0 := fun p ↦ by
    have hc : 0 < max c₀ (min p.1 c₁) := lt_of_lt_of_le hc₀ (le_max_left _ _)
    exact (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))).ne'
  refine Continuous.div ?_ ?_ hD_ne
  · exact (Real.continuous_exp.comp
      (hclamp.neg.mul (continuous_subtype_val.comp continuous_snd))).sub
      (Real.continuous_exp.comp (hclamp.neg.mul continuous_const))
  · exact (Real.continuous_exp.comp (hclamp.mul continuous_const)).sub
      (Real.continuous_exp.comp (hclamp.neg.mul continuous_const))

/-- Strict anti-monotonicity of `c ↦ (e^{c a} + 1)⁻¹` for `a > 0`. -/
lemma exp_add_one_inv_strictAnti {a : ℝ} (ha : 0 < a) :
    StrictAnti (fun c : ℝ ↦ (Real.exp (c * a) + 1)⁻¹) := fun c₁ c₂ hlt ↦
  (inv_lt_inv₀ (by positivity) (by positivity)).mpr
    (by linarith [Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hlt ha)])

end LinearProfileAndMaxPrinciple

/-! ### 3. Leray–Schauder Boxes, Linearized Slab BVP Solver, and Operator Properties -/

section SlabOperator

/-- Open a priori box in `ℝ × C([-a, a], ℝ)` for the Leray–Schauder degree argument. -/
@[expose] def slabOpenBox (a c_min C_c R_u : ℝ) : Set (ℝ × C(Icc (-a) a, ℝ)) :=
  {p | p.1 ∈ Ioo c_min (C_c + 1) ∧ ∀ x : Icc (-a) a, p.2 x ∈ Ioo (-1) R_u}

/-- Closed a priori box in `ℝ × C([-a, a], ℝ)` containing the closure of `slabOpenBox`. -/
@[expose] def slabClosedBox (a c_min C_c R_u : ℝ) : Set (ℝ × C(Icc (-a) a, ℝ)) :=
  {p | p.1 ∈ Icc c_min (C_c + 1) ∧ ∀ x : Icc (-a) a, p.2 x ∈ Icc (-1) R_u}

lemma mem_slabOpenBox_iff {a c_min C_c R_u : ℝ} {p : ℝ × C(Icc (-a) a, ℝ)} :
    p ∈ slabOpenBox a c_min C_c R_u ↔
      p.1 ∈ Ioo c_min (C_c + 1) ∧ ∀ x : Icc (-a) a, p.2 x ∈ Ioo (-1) R_u := Iff.rfl

lemma mem_slabClosedBox_iff {a c_min C_c R_u : ℝ} {p : ℝ × C(Icc (-a) a, ℝ)} :
    p ∈ slabClosedBox a c_min C_c R_u ↔
      p.1 ∈ Icc c_min (C_c + 1) ∧ ∀ x : Icc (-a) a, p.2 x ∈ Icc (-1) R_u := Iff.rfl

/-- `slabOpenBox` is open in `ℝ × C([-a, a], ℝ)`. -/
lemma isOpen_slabOpenBox {a c_min C_c R_u : ℝ} (ha : 0 < a) :
    IsOpen (slabOpenBox a c_min C_c R_u) := by
  rw [Metric.isOpen_iff]; rintro ⟨c₀, u₀⟩ ⟨hc₀, hu₀⟩
  let g : ℝ → ℝ := fun x ↦
    min (u₀ (Set.projIcc (-a) a (by linarith) x) + 1)
      (R_u - u₀ (Set.projIcc (-a) a (by linarith) x))
  have hg_cont : Continuous g :=
    ((u₀.continuous.comp (continuous_projIcc (h := by linarith))).add continuous_const).min
      (continuous_const.sub (u₀.continuous.comp (continuous_projIcc (h := by linarith))))
  obtain ⟨xm, _, hmin⟩ :=
    (isCompact_Icc (a := -a) (b := a)).exists_isMinOn ⟨0, by linarith, ha.le⟩ hg_cont.continuousOn
  have hgm_pos : 0 < g xm := by
    have hu := hu₀ (Set.projIcc (-a) a (by linarith) xm)
    exact lt_min (by linarith [hu.1]) (by linarith [hu.2])
  let δ : ℝ := min (g xm) (min (c₀ - c_min) (C_c + 1 - c₀))
  have hδ_pos : 0 < δ := lt_min hgm_pos (lt_min (by linarith [hc₀.1]) (by linarith [hc₀.2]))
  refine ⟨δ, hδ_pos, fun ⟨c, u⟩ hdist ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] at hdist
    have hc_dist : |c - c₀| < δ := (le_max_left _ _).trans_lt hdist
    have h1 : δ ≤ c₀ - c_min := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ C_c + 1 - c₀ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [(abs_lt.mp hc_dist).1], by linarith [(abs_lt.mp hc_dist).2]⟩
  · have hu_dist : ‖u - u₀‖ < δ := by
      rw [← dist_eq_norm]
      exact (le_max_right _ _).trans_lt (by simpa [Metric.mem_ball, Prod.dist_eq] using hdist)
    have hpt : |u x - u₀ x| < δ := by
      have h1 : ‖(u - u₀) x‖ ≤ ‖u - u₀‖ := ContinuousMap.norm_coe_le_norm (u - u₀) x
      rw [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs] at h1
      exact h1.trans_lt hu_dist
    have hx_le : δ ≤ g x.1 := (min_le_left _ _).trans (hmin x.2)
    have hgx : g x.1 = min (u₀ x + 1) (R_u - u₀ x) := by
      dsimp only [g]; rw [Set.projIcc_of_mem (by linarith) x.2]
    rw [hgx] at hx_le
    exact ⟨by linarith [(abs_lt.mp hpt).1, hx_le.trans (min_le_left _ _)],
      by linarith [(abs_lt.mp hpt).2, hx_le.trans (min_le_right _ _)]⟩

/-- `closure (slabOpenBox ...)` is contained in `slabClosedBox ...`. -/
lemma closure_slabOpenBox_subset {a c_min C_c R_u : ℝ} :
    closure (slabOpenBox a c_min C_c R_u) ⊆ slabClosedBox a c_min C_c R_u := by
  refine closure_minimal
    (fun p hp ↦ ⟨Ioo_subset_Icc_self hp.1, fun x ↦ Ioo_subset_Icc_self (hp.2 x)⟩) ?_
  have h1 : IsClosed {p : ℝ × C(Icc (-a) a, ℝ) | p.1 ∈ Icc c_min (C_c + 1)} :=
    isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {p : ℝ × C(Icc (-a) a, ℝ) | ∀ x : Icc (-a) a, p.2 x ∈ Icc (-1) R_u} := by
    rw [show {p : ℝ × C(Icc (-a) a, ℝ) | ∀ x : Icc (-a) a, p.2 x ∈ Icc (-1) R_u} =
        ⋂ x : Icc (-a) a, (fun p : ℝ × C(Icc (-a) a, ℝ) ↦ p.2 x) ⁻¹' Icc (-1) R_u by ext; simp]
    exact isClosed_iInter fun x ↦
      isClosed_Icc.preimage ((continuous_eval_const x).comp continuous_snd)
  exact h1.inter h2

/-- Linearized finite-slab Dirichlet BVP solution map `w = linearDirichletBVP₀ a b q f 1 0`
parametrized by `(τ, s)` and `(c, u) ∈ ℝ × C([-a, a], ℝ)`. -/
noncomputable def slabBVPMap (K : ℝ → ℝ) (χ σ a R_u Q₀ τ s : ℝ)
    (ha : 0 < a) (p : ℝ × C(Icc (-a) a, ℝ)) : ℝ → ℝ :=
  let τ' := max 0 (min τ 1)
  let s' := max 0 (min s 1)
  let uPos := clampPosExt a R_u ha p.2
  let uExt := slabExtCont a uPos
  let b := fun x ↦ p.1 - τ' * advection K χ σ uExt x
  let q := fun x ↦ (1 - s') * (Q₀ + τ' * advectionDeriv K χ σ uExt x)
  let f := fun x ↦ (1 - s') * ((Q₀ + 1 - uPos x) * uPos x)
  linearDirichletBVP₀ a b q f 1 0

private lemma slabBVPMap_spec {K : ℝ → ℝ} (hK : IsAdmissibleKernel K) {χ σ a R_u Q₀ τ s : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hRu : 1 ≤ R_u) (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1)
    (p : ℝ × C(Icc (-a) a, ℝ)) :
    let τ' := max 0 (min τ 1)
    let s' := max 0 (min s 1)
    let uPos := clampPosExt a R_u ha p.2
    let uExt := slabExtCont a uPos
    let b := fun x ↦ p.1 - τ' * advection K χ σ uExt x
    let q := fun x ↦ (1 - s') * (Q₀ + τ' * advectionDeriv K χ σ uExt x)
    let f := fun x ↦ (1 - s') * ((Q₀ + 1 - uPos x) * uPos x)
    let w := slabBVPMap K χ σ a R_u Q₀ τ s ha p
    ContDiff ℝ 2 w ∧ (∀ x ∈ Icc (-a) a, -(deriv (deriv w) x) - b x * deriv w x + q x * w x = f x) ∧
    w (-a) = 1 ∧ w a = 0 ∧ (∀ x ∈ Icc (-a) a, 0 ≤ w x) ∧
    (∀ x, |advection K χ σ uExt x| ≤ |χ| / 2 * R_u) ∧
    (∀ x, |advectionDeriv K χ σ uExt x| ≤ |χ| / σ * R_u) ∧
    (∀ x ∈ Icc (-a) a, 0 ≤ q x ∧ q x ≤ Q₀ + |χ| / σ * R_u) ∧
    (∀ x ∈ Icc (-a) a, 0 ≤ f x ∧ f x ≤ (Q₀ + 1) * R_u) := by
  intro τ' s' uPos uExt b q f w
  have hτ : τ' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hs : s' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have huExt_cont : Continuous uExt := continuous_slabExtCont a (continuous_clampPosExt ha p.2)
  have huPos_bd : ∀ y ∈ Icc (-a) a, 0 ≤ uPos y ∧ uPos y ≤ R_u :=
    fun y _ ↦ clampPosExt_bounds ha (by linarith) p.2 y
  have huExt_bd : ∀ x, 0 ≤ uExt x ∧ uExt x ≤ R_u := slabExtCont_bounds ha hRu huPos_bd
  have hv_bd : ∀ x, |advection K χ σ uExt x| ≤ |χ| / 2 * R_u :=
    fun x ↦ abs_advection_le hK hσ huExt_cont huExt_bd x
  have hvx_bd : ∀ x, |advectionDeriv K χ σ uExt x| ≤ |χ| / σ * R_u :=
    fun x ↦ abs_advectionDeriv_le hK hσ huExt_cont huExt_bd x
  have huExt_abs : ∃ M, ∀ x, |uExt x| ≤ M :=
    ⟨R_u, fun x ↦ by rw [abs_of_nonneg (huExt_bd x).1]; exact (huExt_bd x).2⟩
  have hb_cont : Continuous b := continuous_const.sub (continuous_const.mul
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_advection hK hσ huExt_cont huExt_abs x).continuousAt))
  have hq_cont : Continuous q := continuous_const.mul
    (continuous_const.add (continuous_const.mul
      (continuous_advectionDeriv hK hσ huExt_cont huExt_abs)))
  have hf_cont : Continuous f := continuous_const.mul
    ((continuous_const.sub (continuous_clampPosExt ha p.2)).mul (continuous_clampPosExt ha p.2))
  have hq_bd : ∀ x ∈ Icc (-a) a, 0 ≤ q x ∧ q x ≤ Q₀ + |χ| / σ * R_u := fun x _ ↦ by
    have hvx := abs_le.mp (hvx_bd x)
    have hτv1 : -(|χ| / σ * R_u) ≤ τ' * advectionDeriv K χ σ uExt x := by nlinarith [hτ.1, hτ.2]
    have hτv2 : τ' * advectionDeriv K χ σ uExt x ≤ |χ| / σ * R_u := by nlinarith [hτ.1, hτ.2]
    have hinner_nn : 0 ≤ Q₀ + τ' * advectionDeriv K χ σ uExt x := by rw [hQ₀]; linarith
    have hinner_hi : Q₀ + τ' * advectionDeriv K χ σ uExt x ≤ Q₀ + |χ| / σ * R_u := by linarith
    exact ⟨mul_nonneg (sub_nonneg.mpr hs.2) hinner_nn,
      (mul_le_of_le_one_left hinner_nn (by linarith [hs.1])).trans hinner_hi⟩
  have hf_bd : ∀ x ∈ Icc (-a) a, 0 ≤ f x ∧ f x ≤ (Q₀ + 1) * R_u := fun x hx ↦ by
    have hpos := huPos_bd x hx
    have hRu_nn : 0 ≤ R_u := by linarith
    have hQ_pos : 0 ≤ Q₀ := by rw [hQ₀]; positivity
    have hRu_le_Q : R_u ≤ Q₀ := by
      have : 0 ≤ |χ| / σ * R_u := by positivity
      linarith [hQ₀]
    have h1 : 0 ≤ (Q₀ + 1 - uPos x) * uPos x := mul_nonneg (by linarith) hpos.1
    have h2 : (Q₀ + 1 - uPos x) * uPos x ≤ (Q₀ + 1) * R_u :=
      mul_le_mul (by linarith) hpos.2 hpos.1 (by linarith)
    exact ⟨mul_nonneg (sub_nonneg.mpr hs.2) h1,
      (mul_le_of_le_one_left h1 (by linarith [hs.1])).trans h2⟩
  have hq_nn : ∀ x ∈ Icc (-a) a, 0 ≤ q x := fun x hx ↦ (hq_bd x hx).1
  refine ⟨linearDirichletBVP₀_contDiff ha hb_cont hq_cont hf_cont hq_nn 1 0,
    fun x hx ↦ linearDirichletBVP₀_ode ha hb_cont hq_cont hf_cont hq_nn 1 0 hx,
    linearDirichletBVP₀_left ha hb_cont hq_cont hf_cont hq_nn 1 0,
    linearDirichletBVP₀_right ha hb_cont hq_cont hf_cont hq_nn 1 0,
    linearDirichletBVP₀_nonneg ha hb_cont hq_cont hf_cont hq_nn zero_le_one le_rfl
      (fun x hx ↦ (hf_bd x hx).1), hv_bd, hvx_bd, hq_bd, hf_bd⟩

/-- `C([-a, a], ℝ)`-valued restriction of `slabBVPMap`. -/
noncomputable def slabBVPCont (K : ℝ → ℝ) (χ σ a R_u Q₀ τ s : ℝ) (ha : 0 < a)
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hRu : 1 ≤ R_u)
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) (p : ℝ × C(Icc (-a) a, ℝ)) : C(Icc (-a) a, ℝ) :=
  ⟨fun x : Icc (-a) a ↦ slabBVPMap K χ σ a R_u Q₀ τ s ha p x.1,
   ((slabBVPMap_spec hK ha hσ hRu hQ₀ p).1.continuous).comp continuous_subtype_val⟩

private lemma slabBVPCont_uniform_bounds {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a c_min C_c R_u Q₀ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hRu : 1 ≤ R_u)
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) (hc_min : 0 ≤ c_min) (hCc : 0 ≤ C_c + 1) :
    ∃ M₀ ≥ 1, ∃ M₁ ≥ 0, ∀ τ s : ℝ, ∀ p ∈ slabClosedBox a c_min C_c R_u,
      (∀ x ∈ Icc (-a) a, |slabBVPMap K χ σ a R_u Q₀ τ s ha p x| ≤ M₀) ∧
      (∀ x ∈ Icc (-a) a, |deriv (slabBVPMap K χ σ a R_u Q₀ τ s ha p) x| ≤ M₁) := by
  let C_b : ℝ := (C_c + 1) + |χ| / 2 * R_u
  let C_q : ℝ := Q₀ + |χ| / σ * R_u; let C_f : ℝ := (Q₀ + 1) * R_u
  have hQ₀_nn : 0 ≤ Q₀ := by rw [hQ₀]; positivity
  have hCb_nn : 0 ≤ C_b := by dsimp [C_b]; positivity
  have hCq_nn : 0 ≤ C_q := by dsimp [C_q]; positivity
  have hCf_nn : 0 ≤ C_f := by dsimp [C_f]; positivity
  let R_h : ℝ := C_f + C_b / (2 * a) + C_q
  have hRh_nn : 0 ≤ R_h := by dsimp [R_h]; positivity
  let M₀ : ℝ := R_h * Real.exp ((C_b + 1) * (2 * a + 1)) + 1
  have hM₀_ge1 : 1 ≤ M₀ := by
    have : 0 ≤ R_h * Real.exp ((C_b + 1) * (2 * a + 1)) := by positivity
    dsimp [M₀]; linarith
  let B₂ : ℝ := C_q * M₀ + C_f
  have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; positivity
  let M₁ : ℝ := (M₀ / a + 2 * a * B₂) * Real.exp (2 * a * C_b)
  have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
  refine ⟨M₀, hM₀_ge1, M₁, hM₁_nn, fun τ s p hp ↦ ?_⟩
  obtain ⟨hw_cd, hw_ode, hw_L, hw_R, _, hv_bd, _, hq_bd, hf_bd⟩ :=
    slabBVPMap_spec hK ha hσ hRu hQ₀ p
  let τ' : ℝ := max 0 (min τ 1)
  have hτ : τ' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hb_bd : ∀ x, |p.1 - τ' * advection K χ σ (slabExtCont a (clampPosExt a R_u ha p.2)) x| ≤
      C_b := fun x ↦ (abs_sub _ _).trans <| by
    rw [abs_of_nonneg (hc_min.trans hp.1.1), abs_mul, abs_of_nonneg hτ.1]
    have := (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans (hv_bd x)
    dsimp [C_b]; linarith [hp.1.2]
  let aff : ℝ → ℝ := fun x ↦ (a - x) / (2 * a)
  have haff_cd : ContDiff ℝ 2 aff := (contDiff_const.sub contDiff_id).div_const (2 * a)
  have haff_d1 : ∀ x, HasDerivAt aff (-(1 / (2 * a))) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a - t) (-1) x := by
      simpa using (hasDerivAt_const x a).fun_sub (hasDerivAt_id x)
    exact (h1.div_const (2 * a)).congr_deriv (by ring)
  have haff_bd : ∀ x ∈ Icc (-a) a, 0 ≤ aff x ∧ aff x ≤ 1 := fun x hx ↦
    ⟨div_nonneg (by linarith [hx.2]) (by positivity),
     (div_le_one (by positivity)).mpr (by linarith [hx.1])⟩
  let h : ℝ → ℝ := fun x ↦ slabBVPMap K χ σ a R_u Q₀ τ s ha p x - aff x
  have hh_cd : ContDiff ℝ 2 h := hw_cd.sub haff_cd
  have hh_d1 : ∀ x, deriv h x = deriv (slabBVPMap K χ σ a R_u Q₀ τ s ha p) x + 1 / (2 * a) :=
    fun x ↦ by
      rw [((hw_cd.differentiable (by decide) x).hasDerivAt.fun_sub (haff_d1 x)).deriv]; ring
  have hw1 : ContDiff ℝ 1 (deriv (slabBVPMap K χ σ a R_u Q₀ τ s ha p)) := by
    simpa [iteratedDeriv_one] using hw_cd.iterate_deriv' 1 1
  have hh_d2 : ∀ x, deriv (deriv h) x =
      deriv (deriv (slabBVPMap K χ σ a R_u Q₀ τ s ha p)) x := fun x ↦ by
    rw [show deriv h = fun t ↦ deriv (slabBVPMap K χ σ a R_u Q₀ τ s ha p) t + 1 / (2 * a) from
      funext hh_d1]
    exact ((hw1.differentiable one_ne_zero x).hasDerivAt.add_const (1 / (2 * a))).deriv
  have hcd1_h : ContDiff ℝ 1 (deriv h) := by
    simpa [iteratedDeriv_one] using hh_cd.iterate_deriv' 1 1
  have hh_norm := linearDirichletBVP₀_sub_norm_le ha hCb_nn hRh_nn
    hh_cd.continuous.continuousOn
    (fun x _ ↦ ⟨(hh_cd.differentiable (by decide) x).hasDerivAt,
      (hcd1_h.differentiable one_ne_zero x).hasDerivAt⟩)
    (fun x _ ↦ hb_bd x) (fun x hx ↦ (hq_bd x (Ioo_subset_Icc_self hx)).1)
    (by simp [h, hw_L, aff]; field_simp [ha.ne']; ring) (by simp [h, hw_R, aff]) (fun x _ ↦ rfl)
    (fun x hx ↦ by
      have hx' := Ioo_subset_Icc_self hx; have hode := hw_ode x hx'
      dsimp only [h]; rw [hh_d2 x, hh_d1 x]
      have heq : -(deriv (deriv (slabBVPMap K χ σ a R_u Q₀ τ s ha p)) x) -
          (p.1 - τ' * advection K χ σ (slabExtCont a (clampPosExt a R_u ha p.2)) x) *
            (deriv (slabBVPMap K χ σ a R_u Q₀ τ s ha p) x + 1 / (2 * a)) +
          (1 - max 0 (min s 1)) * (Q₀ + τ' *
            advectionDeriv K χ σ (slabExtCont a (clampPosExt a R_u ha p.2)) x) *
            (slabBVPMap K χ σ a R_u Q₀ τ s ha p x - aff x) =
          (1 - max 0 (min s 1)) *
            ((Q₀ + 1 - clampPosExt a R_u ha p.2 x) * clampPosExt a R_u ha p.2 x) -
          (p.1 - τ' * advection K χ σ
            (slabExtCont a (clampPosExt a R_u ha p.2)) x) * (1 / (2 * a)) -
          (1 - max 0 (min s 1)) * (Q₀ + τ' *
            advectionDeriv K χ σ (slabExtCont a (clampPosExt a R_u ha p.2)) x) *
            aff x := by linear_combination hode
      rw [heq]
      have hf1 : |(1 - max 0 (min s 1)) *
          ((Q₀ + 1 - clampPosExt a R_u ha p.2 x) * clampPosExt a R_u ha p.2 x)| ≤ C_f := by
        rw [abs_of_nonneg (hf_bd x hx').1]; exact (hf_bd x hx').2
      have hb1 : |(p.1 - τ' * advection K χ σ (slabExtCont a (clampPosExt a R_u ha p.2)) x) *
          (1 / (2 * a))| ≤ C_b / (2 * a) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * a))]
        exact (mul_le_mul_of_nonneg_right (hb_bd x) (by positivity)).trans_eq (by ring)
      have hq1 : |(1 - max 0 (min s 1)) * (Q₀ + τ' *
          advectionDeriv K χ σ (slabExtCont a (clampPosExt a R_u ha p.2)) x) * aff x| ≤ C_q := by
        rw [abs_mul, abs_of_nonneg (hq_bd x hx').1, abs_of_nonneg (haff_bd x hx').1]
        exact (mul_le_mul (hq_bd x hx').2 (haff_bd x hx').2 (haff_bd x hx').1 hCq_nn).trans_eq
          (mul_one _)
      have htri_fb := abs_sub
        ((1 - max 0 (min s 1)) *
          ((Q₀ + 1 - clampPosExt a R_u ha p.2 x) * clampPosExt a R_u ha p.2 x))
        ((p.1 - τ' * advection K χ σ (slabExtCont a (clampPosExt a R_u ha p.2)) x) * (1 / (2 * a)))
      exact (abs_sub _ _).trans (by dsimp [R_h]; linarith))
  have hw_bd : ∀ x ∈ Icc (-a) a, |slabBVPMap K χ σ a R_u Q₀ τ s ha p x| ≤ M₀ := fun x hx ↦ by
    have htri := abs_add_le (h x) (aff x)
    have haff1 : |aff x| ≤ 1 := by rw [abs_of_nonneg (haff_bd x hx).1]; exact (haff_bd x hx).2
    rw [show h x + aff x = slabBVPMap K χ σ a R_u Q₀ τ s ha p x by dsimp [h]; ring] at htri
    exact htri.trans (by dsimp [M₀]; linarith [hh_norm x hx])
  refine ⟨hw_bd, linearDirichletBVP_deriv_bound ha (by linarith) hCb_nn
    hB₂_nn hw_cd.continuous.continuousOn hw1.continuous.continuousOn
    (fun x _ ↦ ⟨(hw_cd.differentiable (by decide) x).hasDerivAt,
      (hw1.differentiable one_ne_zero x).hasDerivAt⟩)
    hw_bd (fun x hx ↦ ?_)⟩
  have hx' := Ioo_subset_Icc_self hx; have hode := hw_ode x hx'
  rw [show deriv (deriv (slabBVPMap K χ σ a R_u Q₀ τ s ha p)) x =
      -(p.1 - τ' * advection K χ σ (slabExtCont a (clampPosExt a R_u ha p.2)) x) *
        deriv (slabBVPMap K χ σ a R_u Q₀ τ s ha p) x +
      ((1 - max 0 (min s 1)) * (Q₀ + τ' *
          advectionDeriv K χ σ (slabExtCont a (clampPosExt a R_u ha p.2)) x) *
        slabBVPMap K χ σ a R_u Q₀ τ s ha p x -
       (1 - max 0 (min s 1)) *
          ((Q₀ + 1 - clampPosExt a R_u ha p.2 x) * clampPosExt a R_u ha p.2 x)) by linarith]
  have ht1 : |-(p.1 - τ' * advection K χ σ (slabExtCont a (clampPosExt a R_u ha p.2)) x) *
      deriv (slabBVPMap K χ σ a R_u Q₀ τ s ha p) x| ≤
      C_b * |deriv (slabBVPMap K χ σ a R_u Q₀ τ s ha p) x| := by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right (hb_bd x) (abs_nonneg _)
  have ht2 : |(1 - max 0 (min s 1)) * (Q₀ + τ' *
      advectionDeriv K χ σ (slabExtCont a (clampPosExt a R_u ha p.2)) x) *
      slabBVPMap K χ σ a R_u Q₀ τ s ha p x -
     (1 - max 0 (min s 1)) *
        ((Q₀ + 1 - clampPosExt a R_u ha p.2 x) * clampPosExt a R_u ha p.2 x)| ≤ B₂ := by
    have h1 : |(1 - max 0 (min s 1)) * (Q₀ + τ' *
        advectionDeriv K χ σ (slabExtCont a (clampPosExt a R_u ha p.2)) x) *
        slabBVPMap K χ σ a R_u Q₀ τ s ha p x| ≤ C_q * M₀ := by
      rw [abs_mul, abs_of_nonneg (hq_bd x hx').1]
      exact mul_le_mul (hq_bd x hx').2 (hw_bd x hx') (abs_nonneg _) hCq_nn
    have h2 : |(1 - max 0 (min s 1)) *
        ((Q₀ + 1 - clampPosExt a R_u ha p.2 x) * clampPosExt a R_u ha p.2 x)| ≤ C_f := by
      rw [abs_of_nonneg (hf_bd x hx').1]; exact (hf_bd x hx').2
    exact (abs_sub _ _).trans (by dsimp [B₂]; linarith)
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_clamp_zero_one_sub_le (t₁ t₂ : ℝ) :
    |max (0 : ℝ) (min t₁ 1) - max 0 (min t₂ 1)| ≤ |t₁ - t₂| := by
  rw [max_comm 0 (min t₁ 1), max_comm 0 (min t₂ 1)]
  exact (abs_max_zero_sub_le _ _).trans <| by
    simpa only [min_comm] using abs_min_const_sub_le 1 t₁ t₂

private lemma slabBVPCont_coeff_diffs {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a R_u Q₀ τ₁ s₁ τ₂ s₂ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hRu : 1 ≤ R_u)
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) (p₁ p₂ : ℝ × C(Icc (-a) a, ℝ)) (x : ℝ) :
    let τ₁' := max 0 (min τ₁ 1); let s₁' := max 0 (min s₁ 1)
    let τ₂' := max 0 (min τ₂ 1); let s₂' := max 0 (min s₂ 1)
    let u₁Pos := clampPosExt a R_u ha p₁.2; let u₂Pos := clampPosExt a R_u ha p₂.2
    let u₁Ext := slabExtCont a u₁Pos; let u₂Ext := slabExtCont a u₂Pos
    let C_q : ℝ := Q₀ + |χ| / σ * R_u; let C_f : ℝ := (Q₀ + 1) * R_u
    |(p₁.1 - τ₁' * advection K χ σ u₁Ext x) - (p₂.1 - τ₂' * advection K χ σ u₂Ext x)| ≤
        |p₁.1 - p₂.1| + (|χ| / 2 * R_u) * |τ₁ - τ₂| + |χ| * ‖p₁.2 - p₂.2‖ ∧
      |(1 - s₁') * (Q₀ + τ₁' * advectionDeriv K χ σ u₁Ext x) -
          (1 - s₂') * (Q₀ + τ₂' * advectionDeriv K χ σ u₂Ext x)| ≤
        C_q * |s₁ - s₂| + (|χ| / σ * R_u) * |τ₁ - τ₂| + 2 * |χ| / σ * ‖p₁.2 - p₂.2‖ ∧
      |(1 - s₁') * ((Q₀ + 1 - u₁Pos x) * u₁Pos x) -
          (1 - s₂') * ((Q₀ + 1 - u₂Pos x) * u₂Pos x)| ≤
        C_f * |s₁ - s₂| + (Q₀ + 1 + 2 * R_u) * ‖p₁.2 - p₂.2‖ := by
  intro τ₁' s₁' τ₂' s₂' u₁Pos u₂Pos u₁Ext u₂Ext C_q C_f
  have hQ₀_nn : 0 ≤ Q₀ := by rw [hQ₀]; positivity
  have hτ₁' : τ₁' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hτ₂' : τ₂' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hs₂' : s₂' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hu₁Ext_cont : Continuous u₁Ext := continuous_slabExtCont a (continuous_clampPosExt ha p₁.2)
  have hu₂Ext_cont : Continuous u₂Ext := continuous_slabExtCont a (continuous_clampPosExt ha p₂.2)
  have hu₁Ext_bd : ∀ y, 0 ≤ u₁Ext y ∧ u₁Ext y ≤ R_u :=
    slabExtCont_bounds ha hRu fun y _ ↦ clampPosExt_bounds ha (by linarith) p₁.2 y
  have hu₁Ext_abs : ∃ M, ∀ y, |u₁Ext y| ≤ M :=
    ⟨R_u, fun y ↦ by rw [abs_of_nonneg (hu₁Ext_bd y).1]; exact (hu₁Ext_bd y).2⟩
  have hv₁_bd : |advection K χ σ u₁Ext x| ≤ |χ| / 2 * R_u :=
    abs_advection_le hK hσ hu₁Ext_cont hu₁Ext_bd x
  have hvx₁_bd : |advectionDeriv K χ σ u₁Ext x| ≤ |χ| / σ * R_u :=
    abs_advectionDeriv_le hK hσ hu₁Ext_cont hu₁Ext_bd x
  have huExt_diff : ∀ y, |u₁Ext y - u₂Ext y| ≤ ‖p₁.2 - p₂.2‖ :=
    slabExtCont_sub_abs_le ha fun y _ ↦ clampPosExt_sub_abs_le ha p₁.2 p₂.2 y
  have hv_diff : |advection K χ σ u₁Ext x - advection K χ σ u₂Ext x| ≤ |χ| * ‖p₁.2 - p₂.2‖ :=
    abs_advection_sub_le hK hσ hu₁Ext_cont hu₂Ext_cont hu₁Ext_abs huExt_diff x
  have hvx_diff : |advectionDeriv K χ σ u₁Ext x - advectionDeriv K χ σ u₂Ext x| ≤
      2 * |χ| / σ * ‖p₁.2 - p₂.2‖ :=
    abs_advectionDeriv_sub_le hK hσ hu₁Ext_cont hu₂Ext_cont hu₁Ext_abs huExt_diff x
  have hτ_diff : |τ₁' - τ₂'| ≤ |τ₁ - τ₂| := abs_clamp_zero_one_sub_le τ₁ τ₂
  have hs_diff : |s₁' - s₂'| ≤ |s₁ - s₂| := abs_clamp_zero_one_sub_le s₁ s₂
  have h1s2 : |1 - s₂'| ≤ 1 := by rw [abs_of_nonneg (by linarith [hs₂'.2])]; linarith [hs₂'.1]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (p₁.1 - τ₁' * advection K χ σ u₁Ext x) - (p₂.1 - τ₂' * advection K χ σ u₂Ext x) =
        (p₁.1 - p₂.1) - (τ₁' - τ₂') * advection K χ σ u₁Ext x -
        τ₂' * (advection K χ σ u₁Ext x - advection K χ σ u₂Ext x) by ring]
    have htri1 := abs_sub ((p₁.1 - p₂.1) - (τ₁' - τ₂') * advection K χ σ u₁Ext x)
      (τ₂' * (advection K χ σ u₁Ext x - advection K χ σ u₂Ext x))
    have htri2 := abs_sub (p₁.1 - p₂.1) ((τ₁' - τ₂') * advection K χ σ u₁Ext x)
    rw [abs_mul] at htri1 htri2
    have h1 := mul_le_mul hτ_diff hv₁_bd (abs_nonneg _) (abs_nonneg _)
    have h2 : |τ₂'| * |advection K χ σ u₁Ext x - advection K χ σ u₂Ext x| ≤
        1 * (|χ| * ‖p₁.2 - p₂.2‖) := by
      rw [abs_of_nonneg hτ₂'.1]; exact mul_le_mul hτ₂'.2 hv_diff (abs_nonneg _) zero_le_one
    linarith
  · rw [show (1 - s₁') * (Q₀ + τ₁' * advectionDeriv K χ σ u₁Ext x) -
          (1 - s₂') * (Q₀ + τ₂' * advectionDeriv K χ σ u₂Ext x) =
        -(s₁' - s₂') * (Q₀ + τ₁' * advectionDeriv K χ σ u₁Ext x) +
        (1 - s₂') * ((τ₁' - τ₂') * advectionDeriv K χ σ u₁Ext x +
          τ₂' * (advectionDeriv K χ σ u₁Ext x - advectionDeriv K χ σ u₂Ext x)) by ring]
    have htri := abs_add_le (-(s₁' - s₂') * (Q₀ + τ₁' * advectionDeriv K χ σ u₁Ext x))
      ((1 - s₂') * ((τ₁' - τ₂') * advectionDeriv K χ σ u₁Ext x +
        τ₂' * (advectionDeriv K χ σ u₁Ext x - advectionDeriv K χ σ u₂Ext x)))
    rw [abs_mul, abs_mul, abs_neg] at htri
    have hinner_bd : |Q₀ + τ₁' * advectionDeriv K χ σ u₁Ext x| ≤ C_q := (abs_add_le _ _).trans <| by
      rw [abs_of_nonneg hQ₀_nn, abs_mul, abs_of_nonneg hτ₁'.1]
      have := (mul_le_of_le_one_left (abs_nonneg _) hτ₁'.2).trans hvx₁_bd
      dsimp [C_q]; linarith
    have h1 : |s₁' - s₂'| * |Q₀ + τ₁' * advectionDeriv K χ σ u₁Ext x| ≤ C_q * |s₁ - s₂| :=
      (mul_le_mul hs_diff hinner_bd (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_comm _ _)
    have htail : |(τ₁' - τ₂') * advectionDeriv K χ σ u₁Ext x +
        τ₂' * (advectionDeriv K χ σ u₁Ext x - advectionDeriv K χ σ u₂Ext x)| ≤
        (|χ| / σ * R_u) * |τ₁ - τ₂| + 2 * |χ| / σ * ‖p₁.2 - p₂.2‖ := by
      have ht := abs_add_le ((τ₁' - τ₂') * advectionDeriv K χ σ u₁Ext x)
        (τ₂' * (advectionDeriv K χ σ u₁Ext x - advectionDeriv K χ σ u₂Ext x))
      rw [abs_mul, abs_mul, abs_of_nonneg hτ₂'.1] at ht
      have h2a := mul_le_mul hτ_diff hvx₁_bd (abs_nonneg _) (abs_nonneg _)
      have h2b := mul_le_mul hτ₂'.2 hvx_diff (abs_nonneg _) zero_le_one
      linarith
    have h2 := mul_le_mul h1s2 htail (abs_nonneg _) zero_le_one
    linarith
  · rw [show (1 - s₁') * ((Q₀ + 1 - u₁Pos x) * u₁Pos x) -
          (1 - s₂') * ((Q₀ + 1 - u₂Pos x) * u₂Pos x) =
        -(s₁' - s₂') * ((Q₀ + 1 - u₁Pos x) * u₁Pos x) +
        (1 - s₂') * ((Q₀ + 1 - (u₁Pos x + u₂Pos x)) * (u₁Pos x - u₂Pos x)) by ring]
    have htri := abs_add_le (-(s₁' - s₂') * ((Q₀ + 1 - u₁Pos x) * u₁Pos x))
      ((1 - s₂') * ((Q₀ + 1 - (u₁Pos x + u₂Pos x)) * (u₁Pos x - u₂Pos x)))
    rw [abs_mul, abs_neg, abs_mul] at htri
    have hu1 := clampPosExt_bounds ha (by linarith : 0 ≤ R_u) p₁.2 x
    have hu2 := clampPosExt_bounds ha (by linarith : 0 ≤ R_u) p₂.2 x
    have hRu_le_Q : R_u ≤ Q₀ + 1 := by
      have : 0 ≤ |χ| / σ * R_u := by positivity
      linarith [hQ₀]
    have hg1 : |(Q₀ + 1 - u₁Pos x) * u₁Pos x| ≤ C_f := by
      rw [abs_of_nonneg (mul_nonneg (by linarith [hu1.2]) hu1.1)]
      exact mul_le_mul (by linarith [hu1.1]) hu1.2 hu1.1 (by linarith)
    have h1 : |s₁' - s₂'| * |(Q₀ + 1 - u₁Pos x) * u₁Pos x| ≤ C_f * |s₁ - s₂| :=
      (mul_le_mul hs_diff hg1 (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hgdiff : |Q₀ + 1 - (u₁Pos x + u₂Pos x)| ≤ Q₀ + 1 + 2 * R_u :=
      (abs_sub _ _).trans <| by
        rw [abs_of_nonneg (by linarith : 0 ≤ Q₀ + 1), abs_of_nonneg (by linarith [hu1.1, hu2.1])]
        linarith [hu1.2, hu2.2]
    have hu_d : |u₁Pos x - u₂Pos x| ≤ ‖p₁.2 - p₂.2‖ := clampPosExt_sub_abs_le ha p₁.2 p₂.2 x
    have h2a := mul_le_mul hgdiff hu_d (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul h1s2 h2a (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    rw [abs_mul, abs_mul] at htri
    rw [abs_mul] at h1
    exact htri.trans (add_le_add h1 (h2.trans_eq (one_mul _)))

private lemma slabBVPCont_lip_on_box {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a c_min C_c R_u Q₀ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hRu : 1 ≤ R_u)
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) (hc_min : 0 ≤ c_min) (hCc : 0 ≤ C_c + 1) :
    ∃ L ≥ 0, ∀ (τ₁ s₁ τ₂ s₂ : ℝ) (p₁ p₂ : ℝ × C(Icc (-a) a, ℝ)),
      p₁ ∈ slabClosedBox a c_min C_c R_u → p₂ ∈ slabClosedBox a c_min C_c R_u →
      ‖slabBVPCont K χ σ a R_u Q₀ τ₁ s₁ ha hK hσ hRu hQ₀ p₁ -
        slabBVPCont K χ σ a R_u Q₀ τ₂ s₂ ha hK hσ hRu hQ₀ p₂‖ ≤
        L * (|τ₁ - τ₂| + |s₁ - s₂| + |p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖) := by
  obtain ⟨M₀, hM₀, M₁, hM₁, hbd⟩ := slabBVPCont_uniform_bounds hK ha hσ hRu hQ₀ hc_min hCc
  let C_b : ℝ := (C_c + 1) + |χ| / 2 * R_u
  let C_q : ℝ := Q₀ + |χ| / σ * R_u; let C_f : ℝ := (Q₀ + 1) * R_u
  have hQ₀_nn : 0 ≤ Q₀ := by rw [hQ₀]; positivity
  have hCb_nn : 0 ≤ C_b := by dsimp [C_b]; positivity
  let A_u : ℝ := Q₀ + 1 + 2 * R_u + |χ| * M₁ + 2 * |χ| / σ * M₀
  let A_s : ℝ := C_f + C_q * M₀
  let A_τ : ℝ := (|χ| / 2 * R_u) * M₁ + (|χ| / σ * R_u) * M₀
  let L_r : ℝ := A_u + A_s + A_τ + M₁ + 1
  have hAu_nn : 0 ≤ A_u := by dsimp [A_u]; positivity
  have hAs_nn : 0 ≤ A_s := by dsimp [A_s, C_f, C_q]; positivity
  have hAτ_nn : 0 ≤ A_τ := by dsimp [A_τ]; positivity
  have hLr_nn : 0 ≤ L_r := by dsimp [L_r]; positivity
  let E : ℝ := Real.exp ((C_b + 1) * (2 * a + 1))
  refine ⟨L_r * E, mul_nonneg hLr_nn (Real.exp_pos _).le, fun τ₁ s₁ τ₂ s₂ p₁ p₂ hp₁ hp₂ ↦ ?_⟩
  let w₁ := slabBVPMap K χ σ a R_u Q₀ τ₁ s₁ ha p₁
  let w₂ := slabBVPMap K χ σ a R_u Q₀ τ₂ s₂ ha p₂
  obtain ⟨hw₁_cd, hw₁_ode, hw₁_L, hw₁_R, _, hv₁_bd, _, hq₁_bd, _⟩ :=
    slabBVPMap_spec hK ha hσ hRu hQ₀ p₁
  obtain ⟨hw₂_cd, hw₂_ode, hw₂_L, hw₂_R, _, _, _, _, _⟩ := slabBVPMap_spec hK ha hσ hRu hQ₀ p₂
  have h2_bd := hbd τ₂ s₂ p₂ hp₂
  let τ₁' := max 0 (min τ₁ 1)
  let u₁Ext := slabExtCont a (clampPosExt a R_u ha p₁.2)
  have hτ₁' : τ₁' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  let d : ℝ := |τ₁ - τ₂| + |s₁ - s₂| + |p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖
  have hd_nn : 0 ≤ d := by dsimp [d]; positivity
  let h : ℝ → ℝ := fun x ↦ w₁ x - w₂ x
  have hh_cd : ContDiff ℝ 2 h := hw₁_cd.sub hw₂_cd
  have hh_d1 : ∀ x, deriv h x = deriv w₁ x - deriv w₂ x := fun x ↦
    ((hw₁_cd.differentiable (by decide) x).hasDerivAt.fun_sub
      (hw₂_cd.differentiable (by decide) x).hasDerivAt).deriv
  have hh_d2 : ∀ x, deriv (deriv h) x = deriv (deriv w₁) x - deriv (deriv w₂) x := fun x ↦ by
    rw [show deriv h = fun t ↦ deriv w₁ t - deriv w₂ t from funext hh_d1]
    have hw1a : ContDiff ℝ 1 (deriv w₁) := by
      simpa [iteratedDeriv_one] using hw₁_cd.iterate_deriv' 1 1
    have hw2a : ContDiff ℝ 1 (deriv w₂) := by
      simpa [iteratedDeriv_one] using hw₂_cd.iterate_deriv' 1 1
    exact ((hw1a.differentiable one_ne_zero x).hasDerivAt.fun_sub
      (hw2a.differentiable one_ne_zero x).hasDerivAt).deriv
  have hcd1_h : ContDiff ℝ 1 (deriv h) := by
    simpa [iteratedDeriv_one] using hh_cd.iterate_deriv' 1 1
  have hb₁_bd : ∀ x, |p₁.1 - τ₁' * advection K χ σ u₁Ext x| ≤ C_b := fun x ↦
    (abs_sub _ _).trans <| by
      rw [abs_of_nonneg (hc_min.trans hp₁.1.1), abs_mul, abs_of_nonneg hτ₁'.1]
      have := (mul_le_of_le_one_left (abs_nonneg _) hτ₁'.2).trans (hv₁_bd x)
      dsimp [C_b]; linarith [hp₁.1.2]
  have hh_norm := linearDirichletBVP₀_sub_norm_le ha hCb_nn (mul_nonneg hLr_nn hd_nn)
    hh_cd.continuous.continuousOn
    (fun x _ ↦ ⟨(hh_cd.differentiable (by decide) x).hasDerivAt,
      (hcd1_h.differentiable one_ne_zero x).hasDerivAt⟩)
    (fun x _ ↦ hb₁_bd x) (fun x hx ↦ (hq₁_bd x (Ioo_subset_Icc_self hx)).1)
    (by dsimp only [h, w₁, w₂]; rw [hw₁_L, hw₂_L, sub_self])
    (by dsimp only [h, w₁, w₂]; rw [hw₁_R, hw₂_R, sub_self]) (fun x _ ↦ rfl)
    (fun x hx ↦ by
      have hx' := Ioo_subset_Icc_self hx
      have hode1 := hw₁_ode x hx'; have hode2 := hw₂_ode x hx'
      dsimp only [h]; rw [hh_d2 x, hh_d1 x]
      let τ₂' := max 0 (min τ₂ 1); let s₁' := max 0 (min s₁ 1); let s₂' := max 0 (min s₂ 1)
      let u₁Pos := clampPosExt a R_u ha p₁.2; let u₂Pos := clampPosExt a R_u ha p₂.2
      let u₂Ext := slabExtCont a u₂Pos
      let b₁ := p₁.1 - τ₁' * advection K χ σ u₁Ext x
      let b₂ := p₂.1 - τ₂' * advection K χ σ u₂Ext x
      let q₁ := (1 - s₁') * (Q₀ + τ₁' * advectionDeriv K χ σ u₁Ext x)
      let q₂ := (1 - s₂') * (Q₀ + τ₂' * advectionDeriv K χ σ u₂Ext x)
      let f₁ := (1 - s₁') * ((Q₀ + 1 - u₁Pos x) * u₁Pos x)
      let f₂ := (1 - s₂') * ((Q₀ + 1 - u₂Pos x) * u₂Pos x)
      have heq : -(deriv (deriv w₁) x - deriv (deriv w₂) x) - b₁ * (deriv w₁ x - deriv w₂ x) +
          q₁ * (w₁ x - w₂ x) = (f₁ - f₂) + (b₁ - b₂) * deriv w₂ x - (q₁ - q₂) * w₂ x := by
        linear_combination hode1 - hode2
      rw [heq]
      obtain ⟨h_bdiff, h_qdiff, h_fdiff⟩ :=
        slabBVPCont_coeff_diffs hK (τ₁ := τ₁) (s₁ := s₁) (τ₂ := τ₂) (s₂ := s₂)
          ha hσ hRu hQ₀ p₁ p₂ x
      have htri_all := abs_sub ((f₁ - f₂) + (b₁ - b₂) * deriv w₂ x) ((q₁ - q₂) * w₂ x)
      have htri_l := abs_add_le (f₁ - f₂) ((b₁ - b₂) * deriv w₂ x)
      rw [abs_mul] at htri_all htri_l
      have hbw : |b₁ - b₂| * |deriv w₂ x| ≤
          (|p₁.1 - p₂.1| + (|χ| / 2 * R_u) * |τ₁ - τ₂| + |χ| * ‖p₁.2 - p₂.2‖) * M₁ :=
        mul_le_mul h_bdiff (h2_bd.2 x hx') (abs_nonneg _) (by positivity)
      have hqw : |q₁ - q₂| * |w₂ x| ≤
          (C_q * |s₁ - s₂| + (|χ| / σ * R_u) * |τ₁ - τ₂| + 2 * |χ| / σ * ‖p₁.2 - p₂.2‖) * M₀ :=
        mul_le_mul h_qdiff (h2_bd.1 x hx') (abs_nonneg _) (by positivity)
      have hsum : |(f₁ - f₂) + (b₁ - b₂) * deriv w₂ x - (q₁ - q₂) * w₂ x| ≤
          A_u * ‖p₁.2 - p₂.2‖ + A_s * |s₁ - s₂| + A_τ * |τ₁ - τ₂| + M₁ * |p₁.1 - p₂.1| := by
        have h1 : |f₁ - f₂| + |b₁ - b₂| * |deriv w₂ x| + |q₁ - q₂| * |w₂ x| ≤
            A_u * ‖p₁.2 - p₂.2‖ + A_s * |s₁ - s₂| + A_τ * |τ₁ - τ₂| + M₁ * |p₁.1 - p₂.1| := by
          have htri_rhs :
              (C_f * |s₁ - s₂| + (Q₀ + 1 + 2 * R_u) * ‖p₁.2 - p₂.2‖) +
                (|p₁.1 - p₂.1| + (|χ| / 2 * R_u) * |τ₁ - τ₂| + |χ| * ‖p₁.2 - p₂.2‖) * M₁ +
                (C_q * |s₁ - s₂| + (|χ| / σ * R_u) * |τ₁ - τ₂| +
                  2 * |χ| / σ * ‖p₁.2 - p₂.2‖) * M₀ =
              A_u * ‖p₁.2 - p₂.2‖ + A_s * |s₁ - s₂| + A_τ * |τ₁ - τ₂| + M₁ * |p₁.1 - p₂.1| := by
            dsimp only [A_u, A_s, A_τ, C_q, C_f]; ring
          linarith [h_fdiff, hbw, hqw]
        exact (htri_all.trans (add_le_add htri_l le_rfl)).trans (by linarith [h1])
      have hA_le : A_u * ‖p₁.2 - p₂.2‖ + A_s * |s₁ - s₂| + A_τ * |τ₁ - τ₂| + M₁ * |p₁.1 - p₂.1| ≤
          L_r * d := by
        have ht_le : |τ₁ - τ₂| ≤ d := by
          dsimp [d]
          linarith [abs_nonneg (s₁ - s₂), abs_nonneg (p₁.1 - p₂.1), norm_nonneg (p₁.2 - p₂.2)]
        have hs_le : |s₁ - s₂| ≤ d := by
          dsimp [d]
          linarith [abs_nonneg (τ₁ - τ₂), abs_nonneg (p₁.1 - p₂.1), norm_nonneg (p₁.2 - p₂.2)]
        have hc_le : |p₁.1 - p₂.1| ≤ d := by
          dsimp [d]
          linarith [abs_nonneg (τ₁ - τ₂), abs_nonneg (s₁ - s₂), norm_nonneg (p₁.2 - p₂.2)]
        have hu_le : ‖p₁.2 - p₂.2‖ ≤ d := by
          dsimp [d]
          linarith [abs_nonneg (τ₁ - τ₂), abs_nonneg (s₁ - s₂), abs_nonneg (p₁.1 - p₂.1)]
        calc A_u * ‖p₁.2 - p₂.2‖ + A_s * |s₁ - s₂| + A_τ * |τ₁ - τ₂| + M₁ * |p₁.1 - p₂.1|
            ≤ A_u * d + A_s * d + A_τ * d + M₁ * d := by
              gcongr
          _ ≤ (A_u + A_s + A_τ + M₁ + 1) * d := by linarith
      exact hsum.trans hA_le)
  exact (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ by
    have hpt := hh_norm x.1 x.2
    rw [show L_r * E * d = L_r * d * E by ring]
    simpa [Real.norm_eq_abs, h, w₁, w₂, slabBVPCont, E, d] using hpt

/-- Leray–Schauder fixed-point operator `S_{τ, s}` on `ℝ × C([-a, a], ℝ)`. -/
noncomputable def slabOp (K : ℝ → ℝ) (χ σ a θ R_u Q₀ : ℝ) (ha : 0 < a)
    (hK : IsAdmissibleKernel K) (hσ : 0 < σ) (hRu : 1 ≤ R_u)
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) (τ s : ℝ) (p : ℝ × C(Icc (-a) a, ℝ)) :
    ℝ × C(Icc (-a) a, ℝ) :=
  let w := slabBVPCont K χ σ a R_u Q₀ τ s ha hK hσ hRu hQ₀ p
  (p.1 + θ - rightMax a ha w, w)

private lemma continuousOn_slabOp {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ c_min C_c R_u Q₀ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hRu : 1 ≤ R_u)
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) (hc_min : 0 ≤ c_min) (hCc : 0 ≤ C_c + 1)
    {γ₁ γ₂ : ℝ → ℝ} (hγ₁ : ContinuousOn γ₁ (Icc 0 1)) (hγ₂ : ContinuousOn γ₂ (Icc 0 1)) :
    ContinuousOn (fun q : ℝ × (ℝ × C(Icc (-a) a, ℝ)) ↦
      slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ (γ₁ q.1) (γ₂ q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ slabClosedBox a c_min C_c R_u) := by
  obtain ⟨L, _, hlip⟩ := slabBVPCont_lip_on_box hK ha hσ hRu hQ₀ hc_min hCc
  rw [Metric.continuousOn_iff]; rintro ⟨t₀, p₀⟩ ⟨ht₀, hp₀⟩ ε hε
  obtain ⟨δ₁, hδ₁, hγ₁_c⟩ :=
    Metric.continuousOn_iff.mp hγ₁ t₀ ht₀ (ε / (8 * (L + 1))) (by positivity)
  obtain ⟨δ₂, hδ₂, hγ₂_c⟩ :=
    Metric.continuousOn_iff.mp hγ₂ t₀ ht₀ (ε / (8 * (L + 1))) (by positivity)
  let δ : ℝ := min (min δ₁ δ₂) (ε / (8 * (L + 1)))
  refine ⟨δ, lt_min (lt_min hδ₁ hδ₂) (by positivity), fun ⟨t, p⟩ ⟨ht, hp⟩ hdist ↦ ?_⟩
  have ht_d : dist t t₀ < min δ₁ δ₂ :=
    lt_of_le_of_lt (le_max_left _ _) (hdist.trans_le (min_le_left _ _))
  have hp_d : dist p p₀ < ε / (8 * (L + 1)) :=
    lt_of_le_of_lt (le_max_right _ _) (hdist.trans_le (min_le_right _ _))
  have h1 : |γ₁ t - γ₁ t₀| < ε / (8 * (L + 1)) := by
    simpa [Real.dist_eq] using hγ₁_c t ht (ht_d.trans_le (min_le_left _ _))
  have h2 : |γ₂ t - γ₂ t₀| < ε / (8 * (L + 1)) := by
    simpa [Real.dist_eq] using hγ₂_c t ht (ht_d.trans_le (min_le_right _ _))
  have hc_d : |p.1 - p₀.1| < ε / (8 * (L + 1)) := by
    simpa [Prod.dist_eq, Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hp_d
  have hu_d : ‖p.2 - p₀.2‖ < ε / (8 * (L + 1)) := by
    simpa [Prod.dist_eq, dist_eq_norm] using lt_of_le_of_lt (le_max_right _ _) hp_d
  have hw := hlip (γ₁ t) (γ₂ t) (γ₁ t₀) (γ₂ t₀) p p₀ hp hp₀
  have hw_lt : ‖slabBVPCont K χ σ a R_u Q₀ (γ₁ t) (γ₂ t) ha hK hσ hRu hQ₀ p -
      slabBVPCont K χ σ a R_u Q₀ (γ₁ t₀) (γ₂ t₀) ha hK hσ hRu hQ₀ p₀‖ < ε / 2 := by
    have hsum : |γ₁ t - γ₁ t₀| + |γ₂ t - γ₂ t₀| + |p.1 - p₀.1| + ‖p.2 - p₀.2‖ <
        4 * (ε / (8 * (L + 1))) := by linarith
    have hsum_nn : 0 ≤ |γ₁ t - γ₁ t₀| + |γ₂ t - γ₂ t₀| + |p.1 - p₀.1| + ‖p.2 - p₀.2‖ := by
      positivity
    have hmul : L * (|γ₁ t - γ₁ t₀| + |γ₂ t - γ₂ t₀| + |p.1 - p₀.1| + ‖p.2 - p₀.2‖) <
        (L + 1) * (4 * (ε / (8 * (L + 1)))) := by nlinarith
    have heq : (L + 1) * (4 * (ε / (8 * (L + 1)))) = ε / 2 := by
      field_simp [show L + 1 ≠ 0 by linarith]; ring
    linarith
  have hrm := (rightMax_sub_abs_le ha _ _).trans_lt hw_lt
  have hc_2 : ε / (8 * (L + 1)) < ε / 2 :=
    div_lt_div_of_pos_left hε two_pos (by linarith)
  rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
  refine max_lt ?_ (hw_lt.trans (by linarith))
  let rm := rightMax a ha (slabBVPCont K χ σ a R_u Q₀ (γ₁ t) (γ₂ t) ha hK hσ hRu hQ₀ p)
  let rm₀ := rightMax a ha (slabBVPCont K χ σ a R_u Q₀ (γ₁ t₀) (γ₂ t₀) ha hK hσ hRu hQ₀ p₀)
  dsimp only [slabOp]
  rw [show (p.1 + θ - rm) - (p₀.1 + θ - rm₀) = (p.1 - p₀.1) - (rm - rm₀) by ring]
  exact (abs_sub _ _).trans_lt (by linarith [hc_d, hrm, hc_2])

private lemma isCompact_closure_slabOp_image {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ c_min C_c R_u Q₀ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hRu : 1 ≤ R_u)
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) (hc_min : 0 ≤ c_min) (hCc : 0 ≤ C_c + 1)
    (γ₁ γ₂ : ℝ → ℝ) :
    IsCompact (closure ((fun q : ℝ × (ℝ × C(Icc (-a) a, ℝ)) ↦
      slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ (γ₁ q.1) (γ₂ q.1) q.2) ''
        (Icc (0 : ℝ) 1 ×ˢ slabOpenBox a c_min C_c R_u))) := by
  obtain ⟨M₀, _, M₁, _, hbd⟩ := slabBVPCont_uniform_bounds hK ha hσ hRu hQ₀ hc_min hCc
  let K₁ : Set ℝ := Icc (c_min + θ - M₀) (C_c + 1 + θ + M₀)
  let fam : (Icc (0 : ℝ) 1 ×ˢ slabOpenBox a c_min C_c R_u) → C(Icc (-a) a, ℝ) := fun q ↦
    slabBVPCont K χ σ a R_u Q₀ (γ₁ q.1.1) (γ₂ q.1.1) ha hK hσ hRu hQ₀ q.1.2
  have hequi : Equicontinuous fun i ↦ ⇑(fam i) :=
    Metric.equicontinuous_of_continuity_modulus (fun h ↦ M₁ * h)
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul M₁) _ fun x y i ↦ by
        have hi_cl : i.1.2 ∈ slabClosedBox a c_min C_c R_u :=
          ⟨Ioo_subset_Icc_self i.2.2.1, fun z ↦ Ioo_subset_Icc_self (i.2.2.2 z)⟩
        have hmv := (convex_Icc (-a) a).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := slabBVPMap K χ σ a R_u Q₀ (γ₁ i.1.1) (γ₂ i.1.1) ha i.1.2)
          (fun t _ ↦ ((slabBVPMap_spec hK ha hσ hRu hQ₀ i.1.2).1.differentiable
            (by decide) t).hasDerivAt.hasDerivWithinAt)
          (fun t ht ↦ by simpa [Real.norm_eq_abs] using
            (hbd (γ₁ i.1.1) (γ₂ i.1.1) i.1.2 hi_cl).2 t ht) y.2 x.2
        simpa [fam, slabBVPCont, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs] using hmv
  have hpt : ∀ x : Icc (-a) a, ∃ Q : Set ℝ, IsCompact Q ∧ ∀ i, fam i x ∈ Q := fun x ↦
    ⟨Icc (-M₀) M₀, isCompact_Icc, fun i ↦ abs_le.mp <|
      (hbd (γ₁ i.1.1) (γ₂ i.1.1) i.1.2
        ⟨Ioo_subset_Icc_self i.2.2.1, fun z ↦ Ioo_subset_Icc_self (i.2.2.2 z)⟩).1 x.1 x.2⟩
  let K₂ : Set C(Icc (-a) a, ℝ) := closure (range fam)
  have hK₂ : IsCompact K₂ := ArzelaAscoli.isCompact_closure_range_of_equicontinuous hequi hpt
  have hK₁ : IsCompact K₁ := isCompact_Icc
  refine (hK₁.prod hK₂).of_isClosed_subset isClosed_closure (closure_minimal ?_
    (hK₁.prod hK₂).isClosed)
  rintro _ ⟨q, hq, rfl⟩
  have hq_cl : q.2 ∈ slabClosedBox a c_min C_c R_u :=
    ⟨Ioo_subset_Icc_self hq.2.1, fun z ↦ Ioo_subset_Icc_self (hq.2.2 z)⟩
  obtain ⟨xr, _, hrx⟩ := (rightMax_isGreatest ha
    (slabBVPCont K χ σ a R_u Q₀ (γ₁ q.1) (γ₂ q.1) ha hK hσ hRu hQ₀ q.2)).1
  dsimp only at hrx
  have hrm_bd : |slabBVPCont K χ σ a R_u Q₀ (γ₁ q.1) (γ₂ q.1) ha hK hσ hRu hQ₀ q.2
      (Set.projIcc (-a) a (by linarith) xr)| ≤ M₀ :=
    (hbd (γ₁ q.1) (γ₂ q.1) q.2 hq_cl).1 _ (Set.projIcc (-a) a (by linarith) xr).2
  rw [hrx] at hrm_bd
  refine ⟨?_, subset_closure ⟨⟨q, hq⟩, rfl⟩⟩
  dsimp only [slabOp]
  exact ⟨by linarith [hq.2.1.1, (abs_le.mp hrm_bd).2], by linarith [hq.2.1.2, (abs_le.mp hrm_bd).1]⟩

/-- Compact admissible homotopy criterion from a priori exclusion on `closure U`. -/
lemma isCompactAdmissibleHomotopyOn_slabOp {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ c_min C_c R_u Q₀ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hRu : 1 ≤ R_u)
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) (hc_min : 0 ≤ c_min) (hCc : 0 ≤ C_c + 1)
    {γ₁ γ₂ : ℝ → ℝ} (hγ₁ : ContinuousOn γ₁ (Icc 0 1)) (hγ₂ : ContinuousOn γ₂ (Icc 0 1))
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ slabClosedBox a c_min C_c R_u,
      slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ (γ₁ t) (γ₂ t) p = p →
      p ∈ slabOpenBox a c_min C_c R_u) :
    IsCompactAdmissibleHomotopyOn
      (fun t p ↦ slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ (γ₁ t) (γ₂ t) p)
      (slabOpenBox a c_min C_c R_u) := by
  let U := slabOpenBox a c_min C_c R_u
  let C := slabClosedBox a c_min C_c R_u
  let H : ℝ → ℝ × C(Icc (-a) a, ℝ) → ℝ × C(Icc (-a) a, ℝ) :=
    fun t p ↦ slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ (γ₁ t) (γ₂ t) p
  have hUo : IsOpen U := isOpen_slabOpenBox ha
  have hUC : closure U ⊆ C := closure_slabOpenBox_subset
  have hcont : ContinuousOn (fun q : ℝ × (ℝ × C(Icc (-a) a, ℝ)) ↦ H q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ C) :=
    continuousOn_slabOp hK ha hσ hRu hQ₀ hc_min hCc hγ₁ hγ₂
  have hcomp : IsCompact (closure ((fun q : ℝ × (ℝ × C(Icc (-a) a, ℝ)) ↦ H q.1 q.2) ''
      (Icc (0 : ℝ) 1 ×ˢ U))) :=
    isCompact_closure_slabOp_image hK ha hσ hRu hQ₀ hc_min hCc γ₁ γ₂
  refine ⟨hUo, hcont.mono (prod_mono Subset.rfl (subset_closure.trans hUC)), hcomp, ?_⟩
  let Z : Set (ℝ × (ℝ × C(Icc (-a) a, ℝ))) :=
    (Icc (0 : ℝ) 1 ×ˢ (closure U ∩ closure ((fun q : ℝ × (ℝ × C(Icc (-a) a, ℝ)) ↦ H q.1 q.2) ''
      (Icc (0 : ℝ) 1 ×ˢ U)))) ∩
      (fun q : ℝ × (ℝ × C(Icc (-a) a, ℝ)) ↦ (H q.1 q.2, q.2)) ⁻¹' diagonal _
  have hZ_comp : IsCompact Z :=
    (isCompact_Icc.prod (hcomp.inter_left isClosed_closure)).of_isClosed_subset
      (((hcont.mono (prod_mono Subset.rfl (inter_subset_left.trans hUC))).prodMk
        continuousOn_snd).preimage_isClosed_of_isClosed
        (isClosed_Icc.prod (isClosed_closure.inter isClosed_closure)) isClosed_diagonal)
      inter_subset_left
  have hEq : {p ∈ U | ∃ t ∈ Icc (0 : ℝ) 1, H t p = p} = Prod.snd '' Z := by
    ext p; constructor
    · rintro ⟨hpU, t, ht, hpfix⟩
      refine ⟨(t, p), ⟨⟨ht, subset_closure hpU, subset_closure ?_⟩, hpfix⟩, rfl⟩
      exact ⟨(t, p), ⟨ht, hpU⟩, hpfix⟩
    · rintro ⟨⟨t, p⟩, ⟨⟨ht, hpcl, _⟩, hpfix⟩, rfl⟩
      exact ⟨hfix t ht p (hUC hpcl) hpfix, t, ht, hpfix⟩
  exact hEq ▸ hZ_comp.image continuous_snd

/-- Evaluation of `slabOp` at `(τ, s) = (0, 1)` on `slabOpenBox`: it reduces to the explicit
1D linear profile `(c + θ - (e^{c a} + 1)⁻¹, slabLinearCont ...)`. -/
lemma slabOp_eq_linear_at_zero_one {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ c_min C_c R_u Q₀ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hRu : 1 ≤ R_u)
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) (hc_min_pos : 0 < c_min)
    {p : ℝ × C(Icc (-a) a, ℝ)} (hp : p ∈ slabOpenBox a c_min C_c R_u) :
    slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ 0 1 p =
      (p.1 + θ - (Real.exp (p.1 * a) + 1)⁻¹,
        slabLinearCont a (c_min / 2) (C_c + 2) ha (half_pos hc_min_pos) p.1) := by
  rcases p with ⟨c, u⟩
  have hc_mem : c ∈ Ioo c_min (C_c + 1) := hp.1
  have hc_pos : 0 < c := hc_min_pos.trans hc_mem.1
  have hc_clamp : max (c_min / 2) (min c (C_c + 2)) = c := by
    rw [min_eq_left (by linarith [hc_mem.2]), max_eq_right (by linarith [hc_mem.1])]
  have hspec := slabBVPMap_spec hK ha hσ hRu hQ₀ (τ := 0) (s := 1) ⟨c, u⟩
  have hlin := slabLinearProfile_props ha hc_pos
  have h0_cl : max (0 : ℝ) (min 0 1) = 0 := by norm_num
  have h1_cl : max (0 : ℝ) (min 1 1) = 1 := by norm_num
  have h11 : (1 : ℝ) - 1 = 0 := sub_self 1
  have hw_eq : ∀ x ∈ Icc (-a) a,
      slabBVPMap K χ σ a R_u Q₀ 0 1 ha ⟨c, u⟩ x = slabLinearProfile a c x := fun x hx ↦ by
    refine (linearDirichletBVP₀_unique_on ha (b := fun _ ↦ c) (q := fun _ ↦ 0) (f := fun _ ↦ 0)
      continuous_const continuous_const continuous_const (fun _ _ ↦ le_rfl)
      (u := slabBVPMap K χ σ a R_u Q₀ 0 1 ha ⟨c, u⟩) hspec.1 (fun t ht ↦ ?_) hspec.2.2.1
      hspec.2.2.2.1 x hx).trans (linearDirichletBVP₀_unique_on ha continuous_const continuous_const
        continuous_const (fun _ _ ↦ le_rfl) (u := slabLinearProfile a c) hlin.1
        (fun t _ ↦ by simp only [zero_mul, add_zero]; exact hlin.2.1 t)
        hlin.2.2.1 hlin.2.2.2.1 x hx).symm
    have ho := hspec.2.1 t ht
    dsimp only at ho
    rw [h0_cl, h1_cl, h11] at ho
    simp only [zero_mul, sub_zero, add_zero] at ho
    rw [zero_mul, add_zero]
    exact ho
  have hrm_eq : rightMax a ha (slabBVPCont K χ σ a R_u Q₀ 0 1 ha hK hσ hRu hQ₀ ⟨c, u⟩) =
      (Real.exp (c * a) + 1)⁻¹ := by
    rw [← isGreatest_iff_rightMax ha _ (fun x hx ↦ hw_eq x hx), ← hlin.2.2.2.2.2.2]
    exact ⟨⟨0, ⟨le_rfl, ha.le⟩, rfl⟩, fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hlin.2.2.2.2.2.1 hx.1⟩
  ext
  · dsimp only [slabOp]; rw [hrm_eq]
  · simp only [slabOp, slabBVPCont, slabLinearCont, ContinuousMap.coe_mk, hc_clamp]
    exact hw_eq _ (Subtype.prop _)

private lemma slabOp_fixed_common {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ R_u Q₀ τ s : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hRu : 1 ≤ R_u)
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) {p : ℝ × C(Icc (-a) a, ℝ)}
    (hp : p ∈ slabClosedBox a 0 (p.1 + 1) R_u)
    (hfix : slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ τ s p = p) :
    let w := slabBVPMap K χ σ a R_u Q₀ τ s ha p
    (∀ (x : ℝ) (hx : x ∈ Icc (-a) a), p.2 ⟨x, hx⟩ = w x) ∧
    IsGreatest (w '' Icc 0 a) θ ∧
    (∀ x ∈ Icc (-a) a, clampPosExt a R_u ha p.2 x = w x) := by
  intro w
  have hu_eq_w : ∀ (x : ℝ) (hx : x ∈ Icc (-a) a), p.2 ⟨x, hx⟩ = w x := fun x hx ↦
    congrFun (congrArg DFunLike.coe (congrArg Prod.snd hfix).symm) ⟨x, hx⟩
  have hrm_eq : rightMax a ha p.2 = θ := by
    rw [show p.2 = slabBVPCont K χ σ a R_u Q₀ τ s ha hK hσ hRu hQ₀ p from
      (congrArg Prod.snd hfix).symm]
    have hfst := congrArg Prod.fst hfix
    dsimp only [slabOp] at hfst
    linarith
  have hmax : IsGreatest (w '' Icc 0 a) θ := (isGreatest_iff_rightMax ha p.2 hu_eq_w).mpr hrm_eq
  have hspec := slabBVPMap_spec hK ha hσ hRu hQ₀ (τ := τ) (s := s) p
  refine ⟨hu_eq_w, hmax, fun x hx ↦ ?_⟩
  rw [clampPosExt_eq_of_mem ha hx (by rw [hu_eq_w x hx]; exact hspec.2.2.2.2.1 x hx)
    (hp.2 ⟨x, hx⟩).2, hu_eq_w x hx]

/-- Any fixed point of `slabOp ... τ 0` in `slabClosedBox` yields a genuine `IsSlabSolution` at
homotopy parameter `τ`. -/
lemma slabOp_fixed_tau_spec {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ c_min C_c R_u Q₀ τ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hRu : 1 ≤ R_u)
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) (hc_min : 0 < c_min) (hτ : τ ∈ Icc (0 : ℝ) 1)
    {p : ℝ × C(Icc (-a) a, ℝ)} (hp : p ∈ slabClosedBox a c_min C_c R_u)
    (hfix : slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ τ 0 p = p) :
    let w := slabBVPMap K χ σ a R_u Q₀ τ 0 ha p
    IsSlabSolution K χ σ a τ θ p.1 w ∧ ∀ (x : ℝ) (hx : x ∈ Icc (-a) a), p.2 ⟨x, hx⟩ = w x := by
  rcases p with ⟨c, u⟩
  have hc_pos : 0 < c := hc_min.trans_le hp.1.1
  let w := slabBVPMap K χ σ a R_u Q₀ τ 0 ha ⟨c, u⟩
  have hspec := slabBVPMap_spec hK ha hσ hRu hQ₀ (τ := τ) (s := 0) ⟨c, u⟩
  obtain ⟨hu_eq_w, hmax, hpos_ext⟩ := slabOp_fixed_common hK ha hσ hRu hQ₀
    ⟨⟨hc_pos.le, by linarith⟩, hp.2⟩ hfix
  have hslab_ext : ∀ x, slabExtCont a (clampPosExt a R_u ha u) x = slabExt a w x := fun x ↦ by
    have hcl : max (-a) (min x a) ∈ Icc (-a) a :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have heq_cont : slabExtCont a (clampPosExt a R_u ha u) x = slabExtCont a w x := by
      dsimp only [slabExtCont]; rw [hpos_ext _ hcl]
    rw [heq_cont, slabExtCont_eq_slabExt ha hspec.2.2.1 hspec.2.2.2.1 x]
  have hτ' : max 0 (min τ 1) = τ := by rw [min_eq_left hτ.2, max_eq_right hτ.1]
  have hv_eq : ∀ x, advection K χ σ (slabExtCont a (clampPosExt a R_u ha u)) x =
      slabAdvection K χ σ a w x := fun x ↦ by
    rw [slabAdvection_def, advection_apply, advection_apply]; congr 2; ext y; rw [hslab_ext]
  have hvx_eq : ∀ x, advectionDeriv K χ σ (slabExtCont a (clampPosExt a R_u ha u)) x =
      slabAdvectionDeriv K χ σ a w x := fun x ↦ by
    rw [slabAdvectionDeriv_def, advectionDeriv_apply, advectionDeriv_apply, hslab_ext x]
    congr 2; congr 1; ext y; rw [hslab_ext, hslab_ext]
  have hw1 : ContDiff ℝ 1 (deriv w) := by simpa [iteratedDeriv_one] using hspec.1.iterate_deriv' 1 1
  have hs0 : max (0 : ℝ) (min 0 1) = 0 := by norm_num
  refine ⟨⟨ha, hspec.1.continuous.continuousOn, hw1.continuous.continuousOn,
      (hw1.continuous_deriv le_rfl).continuousOn,
      fun x _ ↦ ⟨(hspec.1.differentiable (by decide) x).hasDerivAt,
        (hw1.differentiable one_ne_zero x).hasDerivAt⟩,
      hspec.2.2.2.2.1, hc_pos.le, hspec.2.2.1, hspec.2.2.2.1, hmax, fun x hx ↦ by
        have hode := hspec.2.1 x (Ioo_subset_Icc_self hx)
        dsimp only at hode
        rw [hτ', hs0, hv_eq x, hvx_eq x, hpos_ext x (Ioo_subset_Icc_self hx)] at hode
        change -deriv (deriv w) x - (c - τ * slabAdvection K χ σ a w x) * deriv w x +
            (1 - 0) * (Q₀ + τ * slabAdvectionDeriv K χ σ a w x) * w x =
          (1 - 0) * ((Q₀ + 1 - w x) * w x) at hode
        dsimp only [w]
        linarith [hode]⟩, hu_eq_w⟩

/-- Any fixed point of `slabOp ... 0 s` in `slabClosedBox` yields a classical solution of the
linear-to-FKPP homotopy ODE `-(w'') - c w' = (1 - s) w (1 - w)`. -/
lemma slabOp_fixed_s_spec {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ a θ c_min C_c R_u Q₀ s : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hRu : 1 ≤ R_u)
    (hQ₀ : Q₀ = R_u + |χ| / σ * R_u + 1) (hc_min : 0 < c_min) (hs : s ∈ Icc (0 : ℝ) 1)
    {p : ℝ × C(Icc (-a) a, ℝ)} (hp : p ∈ slabClosedBox a c_min C_c R_u)
    (hfix : slabOp K χ σ a θ R_u Q₀ ha hK hσ hRu hQ₀ 0 s p = p) :
    let w := slabBVPMap K χ σ a R_u Q₀ 0 s ha p
    (∀ (x : ℝ) (hx : x ∈ Icc (-a) a), p.2 ⟨x, hx⟩ = w x) ∧
    ContDiff ℝ 2 w ∧ (∀ x ∈ Icc (-a) a, 0 ≤ w x) ∧ w (-a) = 1 ∧ w a = 0 ∧
    IsGreatest (w '' Icc 0 a) θ ∧
    ∀ x ∈ Icc (-a) a, -(deriv (deriv w) x) - p.1 * deriv w x = (1 - s) * (w x * (1 - w x)) := by
  rcases p with ⟨c, u⟩
  have hc_pos : 0 < c := hc_min.trans_le hp.1.1
  let w := slabBVPMap K χ σ a R_u Q₀ 0 s ha ⟨c, u⟩
  have hspec := slabBVPMap_spec hK ha hσ hRu hQ₀ (τ := 0) (s := s) ⟨c, u⟩
  obtain ⟨hu_eq_w, hmax, hpos_ext⟩ := slabOp_fixed_common hK ha hσ hRu hQ₀
    ⟨⟨hc_pos.le, by linarith⟩, hp.2⟩ hfix
  have hs' : max 0 (min s 1) = s := by rw [min_eq_left hs.2, max_eq_right hs.1]
  have hτ0 : max (0 : ℝ) (min 0 1) = 0 := by norm_num
  refine ⟨hu_eq_w, hspec.1, hspec.2.2.2.2.1, hspec.2.2.1, hspec.2.2.2.1, hmax, fun x hx ↦ ?_⟩
  have hode := hspec.2.1 x hx
  dsimp only at hode
  rw [hτ0, hs', hpos_ext x hx] at hode
  change -deriv (deriv w) x - (c - 0 * advection K χ σ _ x) * deriv w x +
      (1 - s) * (Q₀ + 0 * advectionDeriv K χ σ _ x) * w x =
    (1 - s) * ((Q₀ + 1 - w x) * w x) at hode
  dsimp only [w]
  linarith [hode]

end SlabOperator

end Papers.arxiv_2102_06065
