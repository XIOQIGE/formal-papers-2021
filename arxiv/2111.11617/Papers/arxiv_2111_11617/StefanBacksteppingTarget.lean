module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "State
   Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and
   Batteries", arXiv:2111.11617 (v1), https://arxiv.org/abs/2111.11617. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Backstepping.BesselKernel
public import PaperLib.Analysis.PDE.Backstepping.EnergyEstimates
public import PaperLib.Analysis.PDE.OnePhaseStefan.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_11617.StefanObserverModel

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Compact

/-!
# Section 3 (Part 2): Moving-Boundary Backstepping Target System and Differentiation

Formalizes the moving-boundary backstepping target transformation `w = stefanTargetState`, its
inverse, boundary conditions, spatial and temporal PDE equivalence, Schwarz mixed-derivative
symmetry `u_{tx} = u_{xt}`, explicit mixed derivative `w_{xt}`, moving-boundary trace identity
`w_t(s(t), t) = -s'(t) w_x(s(t), t)`, and exact `H¹`-gradient energy derivative
`d/dt ((1/2) ∫_0^{s(t)} w_x(x, t)^2 dx)` without assuming continuity of `s'(t)`, from Section 3 of
Koga and Krstic (`arXiv:2111.11617v1`) under standard Lean axioms.

## Source correspondence

* `root.tex` (`arXiv:2111.11617v1`), Section 3:
  `\eqref{ch34-tar1}`–`\eqref{ch34-tar3}` and `\eqref{ch34-V2dot}`.

## Formalization Notes

None for the target equations formalized here.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open PDE.Backstepping PDE

namespace Papers.arxiv_2111_11617

/-! ### 1. Backstepping Target State, Derivatives, and Kernel -/

/-- Moving-boundary backstepping state transformation
`w(x, t) = u(x, t) + ∫_0^x Q(s(t) - x, s(t) - y) u(y, t) dy`. -/
def stefanTargetState (α lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t + ∫ y in (0 : ℝ)..x, goursatKernel (-(lam / α)) (s t - x) (s t - y) * u y t

/-- Definitional unfolding of `stefanTargetState`. -/
theorem stefanTargetState_def (α lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    stefanTargetState α lam s u x t = u x t +
      ∫ y in (0 : ℝ)..x, goursatKernel (-(lam / α)) (s t - x) (s t - y) * u y t := by rfl

/-- Explicit first spatial derivative `w_x(x, t)` of the backstepping target state. -/
def stefanTargetStateDx (α lam : ℝ) (s : ℝ → ℝ) (u ux : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ux x t - (lam / (2 * α)) * (s t - x) * u x t -
    ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t

/-- Definitional unfolding of `stefanTargetStateDx`. -/
theorem stefanTargetStateDx_def (α lam : ℝ) (s : ℝ → ℝ) (u ux : ℝ → ℝ → ℝ) (x t : ℝ) :
    stefanTargetStateDx α lam s u ux x t = ux x t - (lam / (2 * α)) * (s t - x) * u x t -
      ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t := by rfl

/-- Explicit second spatial derivative `w_{xx}(x, t)` of the backstepping target state. -/
def stefanTargetStateDxx (α lam : ℝ) (s : ℝ → ℝ) (u ux uxx : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  uxx x t - (lam / (2 * α)) * (s t - x) * ux x t +
    (lam / (2 * α) - goursatKernelDu (-(lam / α)) (s t - x) (s t - x)) * u x t +
    ∫ y in (0 : ℝ)..x, goursatKernelDuu (-(lam / α)) (s t - x) (s t - y) * u y t

/-- Definitional unfolding of `stefanTargetStateDxx`. -/
theorem stefanTargetStateDxx_def (α lam : ℝ) (s : ℝ → ℝ) (u ux uxx : ℝ → ℝ → ℝ) (x t : ℝ) :
    stefanTargetStateDxx α lam s u ux uxx x t = uxx x t - (lam / (2 * α)) * (s t - x) * ux x t +
      (lam / (2 * α) - goursatKernelDu (-(lam / α)) (s t - x) (s t - x)) * u x t +
      ∫ y in (0 : ℝ)..x, goursatKernelDuu (-(lam / α)) (s t - x) (s t - y) * u y t := by rfl

/-- Target-system moving-boundary perturbation kernel
`q(u, v) = -(∂_u K(-λ / α, u, v) + ∂_v K(-λ / α, u, v))`. -/
def stefanTargetKernelq (α lam u v : ℝ) : ℝ :=
  -(goursatKernelDu (-(lam / α)) u v + goursatKernelDv (-(lam / α)) u v)

/-- Definitional unfolding of `stefanTargetKernelq`. -/
theorem stefanTargetKernelq_def (α lam u v : ℝ) : stefanTargetKernelq α lam u v =
    -(goursatKernelDu (-(lam / α)) u v + goursatKernelDv (-(lam / α)) u v) := by rfl

/-- Diagonal value of the target-system perturbation kernel: `q(u, u) = λ / (2 α)`. -/
@[simp]
theorem stefanTargetKernelq_diag (α lam u : ℝ) :
    stefanTargetKernelq α lam u u = lam / (2 * α) := by
  rw [stefanTargetKernelq_def, goursatKernelDu_add_Dv_diag]; ring

/-- Explicit time derivative `w_t(x, t)` of the backstepping target state from the target PDE. -/
def stefanTargetStateWt (α lam : ℝ) (s : ℝ → ℝ) (u ux uxx : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  α * stefanTargetStateDxx α lam s u ux uxx x t - lam * stefanTargetState α lam s u x t -
    deriv s t * ∫ y in (0 : ℝ)..x, stefanTargetKernelq α lam (s t - x) (s t - y) * u y t

/-- Definitional unfolding of `stefanTargetStateWt`. -/
theorem stefanTargetStateWt_def (α lam : ℝ) (s : ℝ → ℝ) (u ux uxx : ℝ → ℝ → ℝ) (x t : ℝ) :
    stefanTargetStateWt α lam s u ux uxx x t = α * stefanTargetStateDxx α lam s u ux uxx x t -
      lam * stefanTargetState α lam s u x t - deriv s t *
        ∫ y in (0 : ℝ)..x, stefanTargetKernelq α lam (s t - x) (s t - y) * u y t := by rfl

/-- Explicit mixed space-time derivative `w_{xt}(x, t)` of the backstepping target state. -/
def stefanTargetStateWxt (α lam : ℝ) (s : ℝ → ℝ) (u ut uxt : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  uxt x t - (lam / (2 * α)) * (deriv s t * u x t + (s t - x) * ut x t) -
    deriv s t * (∫ y in (0 : ℝ)..x, (goursatKernelDuu (-(lam / α)) (s t - x) (s t - y) +
      goursatKernelDuv (-(lam / α)) (s t - x) (s t - y)) * u y t) -
    ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * ut y t

/-- Definitional unfolding of `stefanTargetStateWxt`. -/
theorem stefanTargetStateWxt_def (α lam : ℝ) (s : ℝ → ℝ) (u ut uxt : ℝ → ℝ → ℝ) (x t : ℝ) :
    stefanTargetStateWxt α lam s u ut uxt x t =
      uxt x t - (lam / (2 * α)) * (deriv s t * u x t + (s t - x) * ut x t) -
        deriv s t * (∫ y in (0 : ℝ)..x, (goursatKernelDuu (-(lam / α)) (s t - x) (s t - y) +
          goursatKernelDuv (-(lam / α)) (s t - x) (s t - y)) * u y t) -
        ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * ut y t := by rfl

/-! ### 2. Continuity, Volterra Invertibility, and Boundary Conditions -/

private lemma continuousOn_stefan3 {s : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s)) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
  hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn fun _ h ↦ h

private lemma continuousOn_integral_upper_param
    {P : Type*} [TopologicalSpace P] {S : Set P} {u : P → ℝ} {H : ℝ → P → ℝ}
    (hu_nn : ∀ p ∈ S, 0 ≤ u p) (hu_cont : ContinuousOn u S)
    (hH_cont : ContinuousOn (fun q : ℝ × P ↦ H q.1 q.2)
      {q : ℝ × P | q.2 ∈ S ∧ 0 ≤ q.1 ∧ q.1 ≤ u q.2}) :
    ContinuousOn (fun p ↦ ∫ y in (0 : ℝ)..u p, H y p) S := by
  have hH_tilde : Continuous (fun q : S × ℝ ↦ H (min (max q.2 0) (u q.1)) q.1.1) :=
    hH_cont.comp_continuous (((continuous_snd.max continuous_const).min
      (hu_cont.domRestrict.comp continuous_fst)).prodMk (continuous_subtype_val.comp
      continuous_fst)) fun ⟨⟨p, hp⟩, y⟩ ↦
        ⟨hp, le_min (le_max_right y 0) (hu_nn p hp), min_le_right _ _⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
    (μ := volume) (f := fun (p : S) (y : ℝ) ↦ H (min (max y 0) (u p)) p.1) hH_tilde
    hu_cont.domRestrict).congr fun ⟨p, hp⟩ ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
  dsimp only [Set.domRestrict_apply] at hy
  rw [Set.uIcc_of_le (hu_nn p hp)] at hy; rw [max_eq_left hy.1, min_eq_left hy.2]

private lemma continuousOn_volterra_param {s : ℝ → ℝ} {K : ℝ × ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hK : Continuous K) (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s)) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ ∫ y in (0 : ℝ)..q.1, K (q.2.2 - q.1, q.2.2 - y) * f y q.2.1)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
  continuousOn_integral_upper_param (fun _ hq ↦ (mem_stefanClosedDomain_iff.mp hq).2.1)
    continuous_fst.continuousOn <| (hK.comp (((continuous_snd.comp
      (continuous_snd.comp continuous_snd)).sub (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_fst))
      ).continuousOn.mul (hf.comp (continuous_fst.prodMk (continuous_fst.comp
        (continuous_snd.comp continuous_snd))).continuousOn fun _ hr ↦
          let ⟨ht, _, hxle⟩ := mem_stefanClosedDomain_iff.mp hr.1
          mem_stefanClosedDomain_iff.mpr ⟨ht, hr.2.1, hr.2.2.trans hxle⟩)

/-- Continuity of the backstepping target state `(x, t) ↦ w(x, t)` on `stefanClosedDomain s`. -/
theorem continuousOn_stefanTargetState {α lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0))
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (stefanClosedDomain s)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ stefanTargetState α lam s u p.1 p.2) (stefanClosedDomain s) :=
  (hu_cont.add ((continuousOn_volterra_param (continuous_goursatKernel (-(lam / α))) hu_cont).comp
    (continuousOn_fst.prodMk (continuousOn_snd.prodMk (hs_cont.comp continuousOn_snd
      fun _ hp ↦ (mem_stefanClosedDomain_iff.mp hp).1))) fun _ hp ↦ hp)).congr fun _ _ ↦ rfl

/-- Continuity of the spatial derivative `(x, t) ↦ w_x(x, t)` on `stefanClosedDomain s`. -/
theorem continuousOn_stefanTargetStateDx {α lam : ℝ} {s : ℝ → ℝ} {u ux : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0))
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (stefanClosedDomain s))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (stefanClosedDomain s)) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ stefanTargetStateDx α lam s u ux p.1 p.2) (stefanClosedDomain s) :=
  have hs := hs_cont.comp continuousOn_snd fun _ hp ↦ (mem_stefanClosedDomain_iff.mp hp).1
  ((hux_cont.sub ((continuousOn_const.mul (hs.sub continuousOn_fst)).mul hu_cont)).sub
    ((continuousOn_volterra_param (continuous_goursatKernelDu (-(lam / α))) hu_cont).comp
      (continuousOn_fst.prodMk (continuousOn_snd.prodMk hs)) fun _ hp ↦ hp)).congr fun _ _ ↦ rfl

/-- Exact Volterra invertibility of `stefanTargetState` at every `t ≥ 0` and `x ∈ [0, s(t)]`. -/
theorem stefanTargetState_inv {α lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ} (hs : 0 ≤ s t)
    (hu : ContinuousOn (fun y ↦ u y t) (Set.Icc 0 (s t))) {x : ℝ} (hx : x ∈ Set.Icc 0 (s t)) :
    u x t = stefanTargetState α lam s u x t + ∫ y in (0 : ℝ)..x,
      goursatKernel (lam / α) (s t - x) (s t - y) * stefanTargetState α lam s u y t := by
  simp only [stefanTargetState_def]
  simpa only [neg_neg] using (volterra_lower_shifted_inv (σ := -(lam / α)) (s := s t)
    (f := fun y ↦ u y t) (by rwa [Set.uIcc_of_le hs]) (by rwa [Set.uIcc_of_le hs])).symm

/-- Right Dirichlet boundary condition `w(s(t), t) = 0` of the target state. -/
theorem stefanTargetState_bc_right {α lam : ℝ} {s : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ}
    (herr : IsStefanObserverError α lam s u ux uxx ut) {t : ℝ} (ht : 0 ≤ t) :
    stefanTargetState α lam s u (s t) t = 0 := by
  rw [stefanTargetState_def, herr.error_bc_right t ht, sub_self]; simp [goursatKernel_zero_left]

/-- Left Neumann boundary value `w_x(0, t) = 0` of the target state. -/
theorem stefanTargetState_bc_left {α lam : ℝ} {s : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ}
    (herr : IsStefanObserverError α lam s u ux uxx ut) {t : ℝ} (ht : 0 < t) :
    stefanTargetStateDx α lam s u ux 0 t = 0 := by
  rw [stefanTargetStateDx_def, herr.error_bc_left t ht, stefanObserverGainP2_def,
    intervalIntegral.integral_same]; ring

/-! ### 3. Private Moving-Domain Calculus, Partial Chain Rule, and Schwarz Symmetry -/

private lemma continuousOn_stefanSlice {s : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t b : ℝ}
    (ht : 0 ≤ t) (hb : b ≤
      s t) (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s)) :
    ContinuousOn (fun y ↦ f y t) (Set.Icc 0 b) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hy ↦ mem_stefanClosedDomain_iff.mpr ⟨ht, hy.1, hy.2.trans hb⟩

private lemma exists_uIcc_mvt {f f' : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b))
    (hfd : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.uIcc a b, f b - f a = f' c * (b - a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' h (Set.uIcc_of_le h.le ▸ hf)
      fun x hx ↦ hfd x (by rwa [min_eq_left h.le, max_eq_right h.le])
    exact ⟨c, Set.uIcc_of_le h.le ▸ Set.Ioo_subset_Icc_self hc,
      by have hne := sub_ne_zero.mpr h.ne'; field_simp [hne] at he; linarith⟩
  · exact ⟨a, Set.left_mem_uIcc, by ring⟩
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' h (Set.uIcc_of_ge h.le ▸ hf)
      fun x hx ↦ hfd x (by rwa [min_eq_right h.le, max_eq_left h.le])
    exact ⟨c, Set.uIcc_of_ge h.le ▸ Set.Ioo_subset_Icc_self hc,
      by have hne := sub_ne_zero.mpr h.ne'; field_simp [hne] at he; linarith⟩

private lemma exists_nhd_lt_s {s : ℝ → ℝ} (hs_cont : ContinuousOn s (Set.Ici 0))
    {t x : ℝ} (ht : 0 < t) (hx : x < s t) :
    ∃ δ > 0, ∀ τ ∈ Set.Icc (t - δ) (t + δ), 0 < τ ∧ x < s τ := by
  obtain ⟨rs, hrs, hball⟩ := Metric.continuousAt_iff.mp (hs_cont.continuousAt (Ici_mem_nhds ht))
    ((s t - x) / 2) (half_pos (sub_pos.mpr hx))
  refine ⟨min (t / 2) (rs / 2), lt_min (half_pos ht) (half_pos hrs), fun τ hτ ↦ ⟨?_, ?_⟩⟩
  · linarith [hτ.1, min_le_left (t / 2) (rs / 2)]
  · have h1 : dist τ t < rs := (Real.dist_eq _ _ ▸ abs_le.mpr
      ⟨by linarith [hτ.1, min_le_right (t / 2) (rs / 2)],
       by linarith [hτ.2, min_le_right (t / 2) (rs / 2)]⟩).trans_lt (half_lt_self hrs)
    linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hball h1)).1]

private lemma hasDerivAt_goursatArg (σ x y S : ℝ) :
    HasDerivAt (fun z ↦ σ * ((z - y) ^ 2 - (z - x) ^ 2)) (σ * (2 * (S - y) - 2 * (S - x))) S :=
  (((((hasDerivAt_id S).sub_const y).pow 2).sub
    (((hasDerivAt_id S).sub_const x).pow 2)).const_mul σ).congr_deriv
    (by simp only [Nat.add_one_sub_one, pow_one, mul_one, id_eq, Nat.cast_ofNat])

private lemma hasDerivAt_goursatKernel_shift (σ x y S : ℝ) :
    HasDerivAt (fun z ↦ goursatKernel σ (z - x) (z - y))
      (goursatKernelDu σ (S - x) (S - y) + goursatKernelDv σ (S - x) (S - y)) S := by
  rw [show (fun z ↦ goursatKernel σ (z - x) (z - y)) = (fun z ↦ σ * (z - x)) *
      (normalizedBesselI 1 ∘ fun z ↦ σ * ((z - y) ^ 2 - (z - x) ^ 2))
      from funext fun z ↦ goursatKernel_def σ (z - x) (z - y)]
  refine ((((hasDerivAt_id S).sub_const x).const_mul σ).mul
    ((hasDerivAt_normalizedBesselI 1 _).comp S (hasDerivAt_goursatArg σ x y S))).congr_deriv ?_
  rw [goursatKernelDu_def, goursatKernelDv_def]; simp only [Function.comp_apply, id_eq]; ring

private lemma hasDerivAt_goursatKernelDu_shift (σ x y S : ℝ) :
    HasDerivAt (fun z ↦ goursatKernelDu σ (z - x) (z - y))
      (goursatKernelDuu σ (S - x) (S - y) + goursatKernelDuv σ (S - x) (S - y)) S := by
  rw [show (fun z ↦ goursatKernelDu σ (z - x) (z - y)) =
      (fun z ↦ σ * (normalizedBesselI 1 ∘ fun w ↦ σ * ((w - y) ^ 2 - (w - x) ^ 2)) z) -
        (fun z ↦ σ ^ 2 * ((fun w ↦ id w - x) ^ 2) z) *
          (normalizedBesselI 2 ∘ fun w ↦ σ * ((w - y) ^ 2 - (w - x) ^ 2))
      from funext fun z ↦ goursatKernelDu_def σ (z - x) (z - y)]
  refine ((((hasDerivAt_normalizedBesselI 1 _).comp S (hasDerivAt_goursatArg σ x y S)).const_mul
    σ).sub (((((hasDerivAt_id S).sub_const x).pow 2).const_mul (σ ^ 2)).mul
      ((hasDerivAt_normalizedBesselI 2 _).comp S (hasDerivAt_goursatArg σ x y S)))).congr_deriv ?_
  rw [goursatKernelDuu_def, goursatKernelDuv_def]
  simp only [Function.comp_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat]; ring

private lemma hasDerivAt_volterra_shift_x {K K1 : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {S x : ℝ}
    (hx : x ∈ Set.Ioo 0 S) (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hK1 : Continuous (fun p : ℝ × ℝ ↦ K1 p.1 p.2))
    (hKd : ∀ u v : ℝ, HasDerivAt (fun ξ ↦ K ξ v) (K1 u v) u) (hf : ContinuousOn f (Set.Icc 0 S)) :
    HasDerivAt (fun ξ ↦ ∫ y in (0 : ℝ)..ξ, K (S - ξ) (S - y) * f y)
      (K (S - x) (S - x) * f x - ∫ y in (0 : ℝ)..x, K1 (S - x) (S - y) * f y) x :=
  let δ : ℝ := min (x / 2) ((S - x) / 2)
  let hf_R : ContinuousOn (fun p : ℝ × ℝ ↦ f p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (x - δ) (x + δ) ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
    hf.comp continuousOn_snd fun _ hp ↦
      ⟨hp.2.1, hp.2.2.trans (by linarith [hp.1.2, min_le_right (x / 2) ((S - x) / 2), hx.2])⟩
  let hsub : Continuous (fun p : ℝ × ℝ ↦ (S - p.1, S - p.2)) :=
    (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  (hasDerivAt_integral_upper_self (a := 0) (x₀ := x) (δ := δ)
    (G := fun ξ y ↦ K (S - ξ) (S - y) * f y) (Gx := fun ξ y ↦ -K1 (S - ξ) (S - y) * f y)
    (lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2))) hx.1 ((hK.comp hsub).continuousOn.mul
      hf_R) ((hK1.comp hsub).neg.continuousOn.mul hf_R) fun ξ y _ _ _ ↦
      (((hKd (S - ξ) (S - y)).comp ξ (by simpa using (hasDerivAt_id ξ).const_sub S)).mul_const
        (f y)).congr_deriv (by ring)).congr_deriv
    (by simp only [neg_mul, intervalIntegral.integral_neg]; ring)

private lemma hasDerivAt_integral_ball {c r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (c - r) (c + r))) :
    HasDerivAt (fun t ↦ ∫ τ in c..t, g τ) (g c) c := by
  let gt : ℝ → ℝ := fun τ ↦ g (min (max τ (c - r)) (c + r))
  have hgt : Continuous gt := hg.comp_continuous ((continuous_id.max continuous_const).min
    continuous_const) fun τ ↦ ⟨le_min (le_max_right τ _) (by linarith), min_le_right _ _⟩
  refine ((intervalIntegral.integral_hasDerivAt_right (hgt.intervalIntegrable c c)
    hgt.stronglyMeasurable.stronglyMeasurableAtFilter hgt.continuousAt).congr_deriv
    (by simp [gt, hr.le])).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (sub_lt_self c hr) (lt_add_of_pos_right c hr)] with t ht
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' := Set.uIcc_subset_Icc ⟨sub_le_self c hr.le, le_add_of_nonneg_right hr.le⟩
    ⟨ht.1.le, ht.2.le⟩ hτ
  simp [gt, max_eq_left hτ'.1, min_eq_left hτ'.2]

private lemma hasDerivAt_of_integral_ball {c r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (c - r) (c + r)))
    (heq : ∀ x ∈ Set.Ioo (c - r) (c + r), f x = f c + ∫ y in c..x, g y) :
    HasDerivAt f (g c) c :=
  ((hasDerivAt_integral_ball hr hg).const_add (f c)).congr_of_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds (sub_lt_self c hr) (lt_add_of_pos_right c hr)]
      with x hx using heq x hx)

private lemma hasDerivAt_time_at_zero_of_Ioo {s : ℝ → ℝ} {f ft : ℝ → ℝ → ℝ}
    (hs_pos : ∀ t ≥ 0, 0 < s t) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s))
    (hft : ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 p.2) (stefanClosedDomain s))
    (hderiv : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ f x τ) (ft x t) t)
    {t₀ : ℝ} (ht₀ : 0 < t₀) : HasDerivAt (fun τ ↦ f 0 τ) (ft 0 t₀) t₀ := by
  set m : ℝ := s t₀ / 2; have hm : 0 < m := half_pos (hs_pos t₀ ht₀.le)
  obtain ⟨δ, hδ, hδp⟩ := exists_nhd_lt_s hs_cont ht₀ (half_lt_self (hs_pos t₀ ht₀.le))
  have hbox : Set.Icc 0 m ×ˢ Set.Icc (t₀ - δ) (t₀ + δ) ⊆ stefanClosedDomain s := fun p ⟨hx, hτ⟩ ↦
    mem_stefanClosedDomain_iff.mpr ⟨(hδp p.2 hτ).1.le, hx.1, hx.2.trans (hδp p.2 hτ).2.le⟩
  have hmem : Set.Icc 0 m ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT hm) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
  refine hasDerivAt_of_integral_ball hδ ((hft.mono hbox).comp (continuousOn_const.prodMk
    continuousOn_id) fun _ hτ ↦ ⟨⟨le_rfl, hm.le⟩, hτ⟩) fun t ht ↦ ?_
  have ht0 : t₀ ∈ Set.Icc (t₀ - δ) (t₀ + δ) := ⟨sub_le_self t₀ hδ.le, by linarith⟩
  have hsub := Set.uIcc_subset_Icc ht0 ⟨ht.1.le, ht.2.le⟩
  have hlim (τ) (hτ : τ ∈ Set.Icc (t₀ - δ) (t₀ + δ)) :
      Tendsto (fun x ↦ f x τ) (𝓝[>] 0) (𝓝 (f 0 τ)) :=
    (((hf.mono hbox).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hx ↦ ⟨hx, hτ⟩).continuousWithinAt ⟨le_rfl, hm.le⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr hmem)
  have hrhs := ((intervalIntegral.continuousOn_integral_of_continuousOn (F := fun τ x ↦ ft x τ)
    ((hft.mono hbox).comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩)
    continuousOn_const continuousOn_const (fun _ _ ↦ ht0)
    fun _ _ ↦ ⟨ht.1.le, ht.2.le⟩).continuousWithinAt ⟨le_rfl, hm.le⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr hmem)
  have hev : (fun x ↦ f x t - f x t₀) =ᶠ[𝓝[>] 0] fun x ↦ ∫ τ in t₀..t, ft x τ := by
    filter_upwards [Ioo_mem_nhdsGT hm] with x hx
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hderiv τ (hδp τ (hsub hτ)).1 x ⟨hx.1, hx.2.trans (hδp τ (hsub hτ)).2⟩)
      (((hft.mono hbox).comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hτ ↦ ⟨⟨hx.1.le, hx.2.le⟩, hsub hτ⟩).intervalIntegrable)).symm
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  linarith [tendsto_nhds_unique (((hlim t ⟨ht.1.le, ht.2.le⟩).sub (hlim t₀ ht0)).congr' hev) hrhs]

private lemma hasDerivAt_comp_snd_of_partial {G Gσ : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t₀ s' d₁ δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hs : HasDerivAt s s' t₀)
    (hG_t : HasDerivAt (fun t ↦ G t (s t₀)) d₁ t₀)
    (hG_σ : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ ξ ∈ Set.Ioo (s t₀ - η) (s t₀ + η),
      HasDerivAt (fun ζ ↦ G t ζ) (Gσ t ξ) ξ)
    (hGσ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ Gσ p.1 p.2) (t₀, s t₀)) :
    HasDerivAt (fun t ↦ G t (s t)) (d₁ + Gσ t₀ (s t₀) * s') t₀ := by
  suffices hdiff : HasDerivAt (fun t ↦ G t (s t) - G t (s t₀)) (Gσ t₀ (s t₀) * s') t₀ from
    (hG_t.add hdiff).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  rw [hasDerivAt_iff_tendsto_slope]
  have hmvt (t : ℝ) : ∃ ξ : ℝ,
      t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) → s t ∈ Set.Ioo (s t₀ - η) (s t₀ + η) →
      ξ ∈ Set.uIcc (s t₀) (s t) ∧ G t (s t) - G t (s t₀) = Gσ t ξ * (s t - s t₀) := by
    by_cases hc : t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) ∧ s t ∈ Set.Ioo (s t₀ - η) (s t₀ + η)
    · have hm : Set.uIcc (s t₀) (s t) ⊆ Set.Ioo (s t₀ - η) (s t₀ + η) := fun ζ hζ ↦
        ⟨lt_of_lt_of_le (lt_min (by linarith) hc.2.1) hζ.1,
         lt_of_le_of_lt hζ.2 (max_lt (by linarith) hc.2.2)⟩
      exact (exists_uIcc_mvt (fun ζ hζ ↦ (hG_σ t hc.1 ζ (hm hζ)).continuousAt.continuousWithinAt)
        fun ζ hζ ↦ hG_σ t hc.1 ζ (hm ⟨hζ.1.le, hζ.2.le⟩)).imp fun _ h _ _ ↦ h
    · exact ⟨s t₀, fun ht hst ↦ absurd ⟨ht, hst⟩ hc⟩
  choose ξ hξ using hmvt
  have hev : ∀ᶠ t in 𝓝[≠] t₀,
      t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) ∧ s t ∈ Set.Ioo (s t₀ - η) (s t₀ + η) :=
    (Filter.Eventually.and (Ioo_mem_nhds (sub_lt_self t₀ hδ) (lt_add_of_pos_right t₀ hδ))
      (hs.continuousAt.eventually (Ioo_mem_nhds (sub_lt_self (s t₀) hη)
        (lt_add_of_pos_right (s t₀) hη)))).filter_mono nhdsWithin_le_nhds
  have hs_t := hs.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t₀}ᶜ))
  have hξ_t : Tendsto ξ (𝓝[≠] t₀) (𝓝 (s t₀)) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using (tendsto_const_nhds (x := s t₀)).min hs_t)
    (by simpa only [max_self] using (tendsto_const_nhds (x := s t₀)).max hs_t)
    (by filter_upwards [hev] with t ht using (hξ t ht.1 ht.2).1.1)
    (by filter_upwards [hev] with t ht using (hξ t ht.1 ht.2).1.2)
  refine ((hGσ_cont.tendsto.comp ((continuousAt_id.tendsto.mono_left
    nhdsWithin_le_nhds).prodMk_nhds hξ_t)).mul (hasDerivAt_iff_tendsto_slope.mp hs)).congr' ?_
  filter_upwards [hev] with t ht
  rw [slope_def_field, slope_def_field, sub_self, sub_zero, (hξ t ht.1 ht.2).2]
  dsimp only [Function.comp_apply, id_eq]; ring

private lemma hasDerivAt_volterra_shift_σ {s : ℝ → ℝ} {K Kσ : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hKσ : Continuous (fun p : ℝ × ℝ ↦ Kσ p.1 p.2))
    (hKd : ∀ u v ζ : ℝ, HasDerivAt (fun z ↦ K (z - u) (z - v)) (Kσ (ζ - u) (ζ - v)) ζ)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s))
    {τ x : ℝ} (hτ : 0 < τ) (hx : x ∈ Set.Icc 0 (s τ)) (σ : ℝ) :
    HasDerivAt (fun ζ ↦ ∫ y in (0 : ℝ)..x, K (ζ - x) (ζ - y) * f y τ)
      (∫ y in (0 : ℝ)..x, Kσ (σ - x) (σ - y) * f y τ) σ :=
  let hf_x : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 τ) (Set.Icc 0 x ×ˢ Set.Icc (σ - 1) (σ + 1)) :=
    hf.comp (continuousOn_fst.prodMk continuousOn_const)
      fun _ hp ↦ mem_stefanClosedDomain_iff.mpr ⟨hτ.le, hp.1.1, hp.1.2.trans hx.2⟩
  let hsub : Continuous (fun p : ℝ × ℝ ↦ (p.2 - x, p.2 - p.1)) :=
    (continuous_snd.sub continuous_const).prodMk (continuous_snd.sub continuous_fst)
  hasDerivAt_integral_param_const (F := fun y ζ ↦ K (ζ - x) (ζ - y) * f y τ)
    (Ft := fun y ζ ↦ Kσ (ζ - x) (ζ - y) * f y τ) hx.1 one_pos
    ((hK.comp hsub).continuousOn.mul hf_x) ((hKσ.comp hsub).continuousOn.mul hf_x)
    fun y _ ζ _ ↦ (hKd x y ζ).mul_const (f y τ)

private lemma hasDerivAt_volterra_shift_τ {K : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {f ft : ℝ → ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hs_pos : ∀ t ≥ 0, 0 < s t) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s))
    (hft : ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 p.2) (stefanClosedDomain s))
    (hd : ∀ t > 0, ∀ y ∈ Set.Ioo 0 (s t), HasDerivAt (fun r ↦ f y r) (ft y t) t)
    {τ x : ℝ} (hτ : 0 < τ) (hx : x ∈ Set.Ioo 0 (s τ)) (σ : ℝ) :
    HasDerivAt (fun r ↦ ∫ y in (0 : ℝ)..x, K (σ - x) (σ - y) * f y r)
      (∫ y in (0 : ℝ)..x, K (σ - x) (σ - y) * ft y τ) τ := by
  obtain ⟨δ, hδ, hbox_τ⟩ := exists_nhd_lt_s hs_cont hτ hx.2
  have hbox : Set.Icc 0 x ×ˢ Set.Icc (τ - δ) (τ + δ) ⊆ stefanClosedDomain s := fun p hp ↦
    mem_stefanClosedDomain_iff.mpr ⟨(hbox_τ p.2 hp.2).1.le, hp.1.1,
      hp.1.2.trans (hbox_τ p.2 hp.2).2.le⟩
  have hKc : Continuous (fun p : ℝ × ℝ ↦ K (σ - x) (σ - p.1)) :=
    hK.comp (continuous_const.prodMk (continuous_const.sub continuous_fst))
  refine hasDerivAt_integral_param_const (F := fun y r ↦ K (σ - x) (σ - y) * f y r)
    (Ft := fun y r ↦ K (σ - x) (σ - y) * ft y r) hx.1.le hδ (hKc.continuousOn.mul (hf.mono hbox))
    (hKc.continuousOn.mul (hft.mono hbox)) fun y hy r hr ↦ ?_
  have hrp := (hbox_τ r ⟨hr.1.le, hr.2.le⟩).1
  rcases hy.1.eq_or_lt with rfl | hy_pos
  · exact (hasDerivAt_time_at_zero_of_Ioo hs_pos hs_cont hf hft hd hrp).const_mul _
  · exact (hd r hrp y ⟨hy_pos, lt_of_le_of_lt hy.2 (hbox_τ r ⟨hr.1.le, hr.2.le⟩).2⟩).const_mul _

private lemma hasDerivAt_ut_x {α lam : ℝ} {s : ℝ → ℝ} {u ux uxx ut uxt : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (herr : IsStefanObserverError α lam s u ux uxx ut)
    (huxt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ uxt p.1 p.2) (stefanClosedDomain s))
    (h_uxt : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ ux x τ) (uxt x t) t)
    {t₀ x₀ : ℝ} (ht₀ : 0 < t₀) (hx₀ : x₀ ∈ Set.Ioo 0 (s t₀)) :
    HasDerivAt (fun ξ ↦ ut ξ t₀) (uxt x₀ t₀) x₀ := by
  set r : ℝ := min (x₀ / 2) ((s t₀ - x₀) / 2)
  have hr : 0 < r := lt_min (half_pos hx₀.1) (half_pos (sub_pos.mpr hx₀.2))
  obtain ⟨δ, hδ, hδp⟩ := exists_nhd_lt_s hs_cont ht₀
    (by linarith [min_le_right (x₀ / 2) ((s t₀ - x₀) / 2), hx₀.2] : x₀ + r < s t₀)
  have hsub {y τ : ℝ} (hy : y ∈ Set.Icc (x₀ - r) (x₀ + r)) (hτ : τ ∈ Set.Icc (t₀ - δ) (t₀ + δ)) :
      0 < τ ∧ y ∈ Set.Ioo 0 (s τ) := ⟨(hδp τ hτ).1,
    by linarith [hy.1, hx₀.1, min_le_left (x₀ / 2) ((s t₀ - x₀) / 2)],
    lt_of_le_of_lt hy.2 (hδp τ hτ).2⟩
  have hdom : Set.Icc (x₀ - r) (x₀ + r) ×ˢ Set.Icc (t₀ - δ) (t₀ + δ) ⊆ stefanClosedDomain s :=
    fun _ hp ↦ let h := hsub hp.1 hp.2; mem_stefanClosedDomain_iff.mpr ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  have hx₀_I : x₀ ∈ Set.Icc (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
  have ht₀_I : t₀ ∈ Set.Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  refine hasDerivAt_of_integral_ball hr ((huxt_cont.mono hdom).comp
    (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨hy, ht₀_I⟩) fun x hx ↦ ?_
  have hx_I : x ∈ Set.Icc (x₀ - r) (x₀ + r) := ⟨hx.1.le, hx.2.le⟩
  have hIx := Set.uIcc_subset_Icc hx₀_I hx_I
  have h_fub (t : ℝ) (ht : t ∈ Set.Ioo (t₀ - δ) (t₀ + δ)) :
      ∫ τ in t₀..t, (ut x τ - ut x₀ τ) = ∫ τ in t₀..t, ∫ y in x₀..x, uxt y τ := by
    have ht_I : t ∈ Set.Icc (t₀ - δ) (t₀ + δ) := ⟨ht.1.le, ht.2.le⟩
    have hIt := Set.uIcc_subset_Icc ht₀_I ht_I
    have hftc_t {f ft : ℝ → ℝ → ℝ}
        (hfc : ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 p.2) (stefanClosedDomain s))
        (hfd : ∀ τ > 0, ∀ y ∈ Set.Ioo 0 (s τ), HasDerivAt (fun r ↦ f y r) (ft y τ) τ)
        {z : ℝ} (hz : z ∈ Set.Icc (x₀ - r) (x₀ + r)) :
        IntervalIntegrable (fun τ ↦ ft z τ) volume t₀ t ∧ ∫ τ in t₀..t, ft z τ = f z t - f z t₀ :=
      have hi : IntervalIntegrable (fun τ ↦ ft z τ) volume t₀ t :=
        ((hfc.mono hdom).comp (continuousOn_const.prodMk continuousOn_id)
          fun _ hτ ↦ ⟨hz, hIt hτ⟩).intervalIntegrable
      ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ let h := hsub hz (hIt hτ); hfd τ h.1 z h.2) hi⟩
    have hux_f (τ : ℝ) (hτ : τ ∈ Set.Icc (t₀ - δ) (t₀ + δ)) :
        IntervalIntegrable (fun y ↦ ux y τ) volume x₀ x ∧ ∫ y in x₀..x, ux y τ = u x τ - u x₀ τ :=
      have hi : IntervalIntegrable (fun y ↦ ux y τ) volume x₀ x :=
        ((herr.ux_cont.mono hdom).comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hy ↦ ⟨hIx hy, hτ⟩).intervalIntegrable
      ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy ↦ let h := hsub (hIx hy) hτ; herr.has_ux τ h.1 y h.2) hi⟩
    have h1 : ∫ τ in t₀..t, (ut x τ - ut x₀ τ) = ∫ y in x₀..x, (ux y t - ux y t₀) := by
      rw [intervalIntegral.integral_sub (hftc_t herr.ut_cont herr.has_ut hx_I).1
          (hftc_t herr.ut_cont herr.has_ut hx₀_I).1,
        (hftc_t herr.ut_cont herr.has_ut hx_I).2, (hftc_t herr.ut_cont herr.has_ut hx₀_I).2,
        intervalIntegral.integral_sub (hux_f t ht_I).1 (hux_f t₀ ht₀_I).1,
        (hux_f t ht_I).2, (hux_f t₀ ht₀_I).2]; ring
    have h2 : ∫ y in x₀..x, (ux y t - ux y t₀) = ∫ y in x₀..x, ∫ τ in t₀..t, uxt y τ :=
      intervalIntegral.integral_congr fun y hy ↦ (hftc_t huxt_cont h_uxt (hIx hy)).2.symm
    linarith [h1, h2, MeasureTheory.intervalIntegral_intervalIntegral_swap
      (((huxt_cont.mono hdom).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (Set.uIoc_subset_uIcc.trans hIx) (Set.uIoc_subset_uIcc.trans hIt)))]
  have hdiff := (hasDerivAt_integral_ball hδ (((herr.ut_cont.mono hdom).comp
    (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hx_I, hτ⟩).sub
    ((herr.ut_cont.mono hdom).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hτ ↦ ⟨hx₀_I, hτ⟩))).unique ((hasDerivAt_integral_ball hδ
    (intervalIntegral.continuousOn_integral_of_continuousOn (huxt_cont.mono hdom)
      continuousOn_const continuousOn_const (fun _ _ ↦ hx₀_I)
      fun _ _ ↦ hx_I)).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds (sub_lt_self t₀ hδ) (lt_add_of_pos_right t₀ hδ)]
      with t ht using h_fub t ht))
  dsimp only [Pi.sub_apply, Function.comp_apply, id_eq] at hdiff ⊢; linarith

/-! ### 4. Spatial Derivatives, Target PDE, Mixed Derivative, and Boundary/Energy Laws -/

/-- First spatial derivative `∂_x w(x, t) = stefanTargetStateDx α lam s u ux x t`. -/
theorem stefanTargetState_hasDerivAt_x {α lam : ℝ} {s : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ}
    (herr : IsStefanObserverError α lam s u ux uxx ut)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Set.Ioo 0 (s t)) :
    HasDerivAt (fun ξ ↦ stefanTargetState α lam s u ξ t)
      (stefanTargetStateDx α lam s u ux x t) x :=
  ((herr.has_ux t ht x hx).add (hasDerivAt_volterra_shift_x hx
    (continuous_goursatKernel (-(lam / α))) (continuous_goursatKernelDu (-(lam / α)))
    (hasDerivAt_goursatKernel_fst (-(lam / α)))
    (continuousOn_stefanSlice ht.le le_rfl herr.u_cont))).congr_deriv
    (by rw [stefanTargetStateDx_def, goursatKernel_diag]; ring)

/-- Second spatial derivative `∂_x w_x(x, t) = stefanTargetStateDxx α lam s u ux uxx x t`. -/
theorem stefanTargetState_hasDerivAt_xx {α lam : ℝ} {s : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ}
    (herr : IsStefanObserverError α lam s u ux uxx ut)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Set.Ioo 0 (s t)) :
    HasDerivAt (fun ξ ↦ stefanTargetStateDx α lam s u ux ξ t)
      (stefanTargetStateDxx α lam s u ux uxx x t) x :=
  (((herr.has_uxx t ht x hx).sub ((((hasDerivAt_id' x).const_sub (s t)).const_mul
      (lam / (2 * α))).mul (herr.has_ux t ht x hx))).sub (hasDerivAt_volterra_shift_x hx
    (continuous_goursatKernelDu (-(lam / α))) (continuous_goursatKernelDuu (-(lam / α)))
    (hasDerivAt_goursatKernelDu_fst (-(lam / α)))
    (continuousOn_stefanSlice ht.le le_rfl herr.u_cont))).congr_deriv
    (by rw [stefanTargetStateDxx_def]; ring)

private lemma stefanTargetState_pde_alg {α lam : ℝ} (hα : α ≠ 0) {s : ℝ → ℝ}
    {u ux uxx ut : ℝ → ℝ → ℝ} (herr : IsStefanObserverError α lam s u ux uxx ut)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Set.Ioo 0 (s t)) :
    ut x t + ∫ y in (0 : ℝ)..x, goursatKernel (-(lam / α)) (s t - x) (s t - y) * ut y t =
      α * stefanTargetStateDxx α lam s u ux uxx x t - lam * stefanTargetState α lam s u x t := by
  let Qy : ℝ → ℝ := fun y ↦ goursatKernel (-(lam / α)) (s t - x) (s t - y)
  have hu := continuousOn_stefanSlice ht.le hx.2.le herr.u_cont
  have hux := continuousOn_stefanSlice ht.le hx.2.le herr.ux_cont
  have huxx := continuousOn_stefanSlice ht.le hx.2.le herr.uxx_cont
  have hp1 : Continuous (fun y ↦ stefanObserverGainP1 α lam y (s t)) := by
    simp only [stefanObserverGainP1_def]; have := continuous_normalizedBesselI 2; fun_prop
  have hcK {K : ℝ → ℝ → ℝ} (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
      Continuous (fun y ↦ K (s t - x) (s t - y)) :=
    hK.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  have hKy := hcK (continuous_goursatKernel (-(lam / α)))
  have hKvy := hcK (continuous_goursatKernelDv (-(lam / α)))
  have h_ut_eq (y : ℝ) (hy : y ∈ Set.Icc 0 x) :
      ut y t = α * uxx y t - stefanObserverGainP1 α lam y (s t) * u 0 t :=
    have hne : (𝓝[Set.Ioo 0 x] y).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hx.1.ne]; exact hy)
    tendsto_nhds_unique ((((continuousOn_stefanSlice ht.le hx.2.le herr.ut_cont
      ).continuousWithinAt hy).mono_left (nhdsWithin_mono y Set.Ioo_subset_Icc_self)).congr'
        (eventually_nhdsWithin_of_forall fun z (hz : z ∈ Set.Ioo 0 x) ↦
          herr.error_pde t ht z ⟨hz.1, hz.2.trans hx.2⟩))
      ((((continuousOn_const.mul huxx).sub (hp1.continuousOn.mul
        continuousOn_const)).continuousWithinAt hy).mono_left
        (nhdsWithin_mono y Set.Ioo_subset_Icc_self))
  have hi1 : IntervalIntegrable (fun y ↦ α * (Qy y * uxx y t)) volume 0 x :=
    (continuousOn_const.mul (hKy.continuousOn.mul huxx)).intervalIntegrable_of_Icc hx.1.le
  have hi2 : IntervalIntegrable (fun y ↦ u 0 t * (Qy y * stefanObserverGainP1 α lam y (s t)))
      volume 0 x := (continuous_const.mul (hKy.mul hp1)).intervalIntegrable 0 x
  have h_sub_ut : ∫ y in (0 : ℝ)..x, Qy y * ut y t = α * (∫ y in (0 : ℝ)..x, Qy y * uxx y t) -
      u 0 t * ∫ y in (0 : ℝ)..x, Qy y * stefanObserverGainP1 α lam y (s t) := by
    rw [intervalIntegral.integral_congr fun y hy ↦ show Qy y * ut y t =
        α * (Qy y * uxx y t) - u 0 t * (Qy y * stefanObserverGainP1 α lam y (s t)) by
          rw [Set.uIcc_of_le hx.1.le] at hy; rw [h_ut_eq y hy]; ring,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hds (y : ℝ) : HasDerivAt (fun z : ℝ ↦ s t - z) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (s t)
  have hibp1 := intervalIntegral.integral_deriv_mul_deriv_time_eq_of_nonneg hx.1.le
    hKy.continuousOn hux (fun y _ ↦ ((hasDerivAt_goursatKernel_snd (-(lam / α))
      (s t - x) (s t - y)).comp y (hds y)).congr_deriv (by dsimp only [Pi.neg_apply]; ring))
    (fun y hy ↦ herr.has_uxx t ht y ⟨hy.1, hy.2.trans hx.2⟩) (hKvy.neg.intervalIntegrable 0 x)
    (huxx.intervalIntegrable_of_Icc hx.1.le)
  have hibp2 := intervalIntegral.integral_deriv_mul_deriv_time_eq_of_nonneg hx.1.le
    hKvy.neg.continuousOn hu (fun y _ ↦ (((hasDerivAt_goursatKernelDv_snd (-(lam / α))
      (s t - x) (s t - y)).comp y (hds y)).fun_neg).congr_deriv (by ring))
    (fun y hy ↦ herr.has_ux t ht y ⟨hy.1, hy.2.trans hx.2⟩)
    ((hcK (continuous_goursatKernelDvv _)).intervalIntegrable 0 x)
    (hux.intervalIntegrable_of_Icc hx.1.le)
  have hp1_eq (y : ℝ) : stefanObserverGainP1 α lam y (s t) =
      α * goursatKernelDv (lam / α) (s t - y) (s t) := by
    rw [stefanObserverGainP1_def, goursatKernelDv_def,
      show s t ^ 2 - (y - s t) ^ 2 = s t ^ 2 - (s t - y) ^ 2 by ring]; field_simp [hα]
  have hres_int : ∫ y in (0 : ℝ)..x, Qy y * stefanObserverGainP1 α lam y (s t) = α *
      ∫ v in (s t - x)..(s t), goursatKernel (-(lam / α)) (s t - x) v *
        goursatKernelDv (lam / α) v (s t) := by
    rw [intervalIntegral.integral_congr fun y _ ↦ show Qy y * stefanObserverGainP1 α lam y (s t) =
        α * (Qy y * goursatKernelDv (lam / α) (s t - y) (s t)) by rw [hp1_eq y]; ring,
      intervalIntegral.integral_const_mul]
    congr 1; simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left
      (fun v ↦ goursatKernel (-(lam / α)) (s t - x) v * goursatKernelDv (lam / α) v (s t))
      (s t) (a := 0) (b := x)
  have hi_uu : IntervalIntegrable (fun y ↦ α * (goursatKernelDuu (-(lam / α)) (s t - x)
      (s t - y) * u y t)) volume 0 x := (continuousOn_const.mul ((hcK
    (continuous_goursatKernelDuu _)).continuousOn.mul hu)).intervalIntegrable_of_Icc hx.1.le
  have hi_K : IntervalIntegrable (fun y ↦ lam * (Qy y * u y t)) volume 0 x :=
    (continuousOn_const.mul (hKy.continuousOn.mul hu)).intervalIntegrable_of_Icc hx.1.le
  have hint_goursat :
      α * (∫ y in (0 : ℝ)..x, goursatKernelDvv (-(lam / α)) (s t - x) (s t - y) * u y t) =
        α * (∫ y in (0 : ℝ)..x, goursatKernelDuu (-(lam / α)) (s t - x) (s t - y) * u y t) -
          lam * ∫ y in (0 : ℝ)..x, Qy y * u y t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_uu hi_K]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hαp : α * (goursatKernelDuu (-(lam / α)) (s t - x) (s t - y) -
        goursatKernelDvv (-(lam / α)) (s t - x) (s t - y)) = lam * Qy y := by
      rw [goursatKernel_goursat_pde]; dsimp only [Qy]; field_simp [hα]
    linear_combination -u y t * hαp
  have hmul_diag : α * (goursatKernelDu (-(lam / α)) (s t - x) (s t - x) +
      goursatKernelDv (-(lam / α)) (s t - x) (s t - x)) = -(lam / 2) := by
    rw [goursatKernelDu_add_Dv_diag]; field_simp [hα]
  have h1 : α * (lam / (2 * α)) = lam / 2 := by field_simp [hα]
  have h2 : α * (-(lam / α) / 2) = -(lam / 2) := by field_simp [hα]
  dsimp only [Qy] at h_sub_ut hibp1 hibp2 hres_int hint_goursat
  simp only [sub_zero, Pi.neg_apply] at hibp1 hibp2
  rw [herr.error_pde t ht x hx, h_sub_ut, hibp1, hibp2, hres_int, herr.error_bc_left t ht,
    stefanObserverGainP2_def, hp1_eq x, stefanTargetStateDxx_def, stefanTargetState_def,
    show -(-(lam / (2 * α)) * s t) = goursatKernel (lam / α) (s t) (s t) by
      rw [goursatKernel_diag]; ring, goursatKernel_diag]
  linear_combination hint_goursat -
    α * u 0 t * goursatKernel_resolvent_deriv_snd (lam / α) (s t - x) (s t) +
    u x t * hmul_diag + (s t - x) * ux x t * (h2 + h1) - u x t * h1

private lemma target_G_split_hyp {α lam : ℝ} {s : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ}
    (hs_pos : ∀ t ≥ 0, 0 < s t) (hs_cont : ContinuousOn s (Set.Ici 0))
    (herr : IsStefanObserverError α lam s u ux uxx ut) :
    let G x τ σ := u x τ + ∫ y in (0 : ℝ)..x, goursatKernel (-(lam / α)) (σ - x) (σ - y) * u y τ
    let Gτ x τ σ :=
      ut x τ + ∫ y in (0 : ℝ)..x, goursatKernel (-(lam / α)) (σ - x) (σ - y) * ut y τ
    let Gσ x τ σ := -∫ y in (0 : ℝ)..x, stefanTargetKernelq α lam (σ - x) (σ - y) * u y τ
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Gτ q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} ∧
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Gσ q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} ∧
    (∀ τ > 0, ∀ x ∈ Set.Icc 0 (s τ), ∀ σ : ℝ, HasDerivAt (fun ζ ↦ G x τ ζ) (Gσ x τ σ) σ) ∧
    (∀ τ > 0, ∀ x ∈ Set.Ioo 0 (s τ), ∀ σ : ℝ, HasDerivAt (fun r ↦ G x r σ) (Gτ x τ σ) τ) :=
  ⟨(continuousOn_stefan3 herr.ut_cont).add
      (continuousOn_volterra_param (continuous_goursatKernel _) herr.ut_cont),
    (continuousOn_volterra_param (((continuous_goursatKernelDu _).add
      (continuous_goursatKernelDv _)).neg) herr.u_cont).neg,
    fun τ hτ x hx σ ↦ ((hasDerivAt_volterra_shift_σ (s := s)
      (continuous_goursatKernel (-(lam / α)))
      (Kσ := fun a b ↦ goursatKernelDu (-(lam / α)) a b + goursatKernelDv (-(lam / α)) a b)
      ((continuous_goursatKernelDu _).add (continuous_goursatKernelDv _))
      (fun a b ζ ↦ hasDerivAt_goursatKernel_shift (-(lam / α)) a b ζ) herr.u_cont hτ hx σ
      ).const_add (u x τ)).congr_deriv (by
        dsimp only; rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun y _ ↦ by rw [stefanTargetKernelq_def]; ring),
    fun τ hτ x hx σ ↦ (herr.has_ut τ hτ x hx).add (hasDerivAt_volterra_shift_τ
      (continuous_goursatKernel _) hs_pos hs_cont herr.u_cont herr.ut_cont herr.has_ut hτ hx σ)⟩

/-- Moving-boundary backstepping target PDE:
`w_t(x, t) = α w_{xx}(x, t) - λ w(x, t) - s'(t) ∫_0^x q(s(t) - x, s(t) - y) u(y, t) dy`
in the open interior `0 < x < s(t)`, `t > 0`. -/
theorem stefanTargetState_pde {α lam : ℝ} (hα : α ≠ 0) {s : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ}
    (hs_pos : ∀ t ≥ 0, 0 < s t) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hs_diff : ∀ t > 0, DifferentiableAt ℝ s t) (herr : IsStefanObserverError α lam s u ux uxx ut)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Set.Ioo 0 (s t)) :
    HasDerivAt (fun τ ↦ stefanTargetState α lam s u x τ)
      (α * stefanTargetStateDxx α lam s u ux uxx x t -
        lam * stefanTargetState α lam s u x t -
        deriv s t * ∫ y in (0 : ℝ)..x,
          stefanTargetKernelq α lam (s t - x) (s t - y) * u y t) t := by
  obtain ⟨_, hGσ, hdσ, hdτ⟩ := target_G_split_hyp (α := α) (lam := lam) hs_pos hs_cont herr
  obtain ⟨δ, hδ, hδp⟩ := exists_nhd_lt_s hs_cont ht hx.2
  have hGσ_cont : ContinuousAt (fun p : ℝ × ℝ ↦
      -∫ y in (0 : ℝ)..x, stefanTargetKernelq α lam (p.2 - x) (p.2 - y) * u y p.1) (t, s t) :=
    (hGσ.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
      fun p (hp : p ∈ Set.Ioo (t - δ) (t + δ) ×ˢ Set.univ) ↦ let h := hδp p.1 ⟨hp.1.1.le,
        hp.1.2.le⟩; mem_stefanClosedDomain_iff.mpr ⟨h.1.le, hx.1.le, h.2.le⟩).continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨sub_lt_self t hδ, lt_add_of_pos_right t hδ⟩,
        trivial⟩)
  refine (hasDerivAt_comp_snd_of_partial hδ one_pos (hs_diff t ht).hasDerivAt
    (hdτ t ht x hx (s t)) (fun τ hτ ξ _ ↦ let h := hδp τ ⟨hτ.1.le, hτ.2.le⟩
      hdσ τ h.1 x ⟨hx.1.le, h.2.le⟩ ξ) hGσ_cont).congr_deriv ?_
  rw [← stefanTargetState_pde_alg hα herr ht hx]; ring

/-- Spatial derivative of `w_t`: `∂_x w_t(x, t) = stefanTargetStateWxt α lam s u ut uxt x t`
for `x ∈ (0, s(t))`, `t > 0`, using Schwarz mixed-derivative symmetry on `u`. -/
theorem stefanTargetState_hasDerivAt_wt_x
    {α lam : ℝ} (hα : α ≠ 0) {s : ℝ → ℝ} {u ux uxx ut uxt : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0)) (herr : IsStefanObserverError α lam s u ux uxx ut)
    (huxt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ uxt p.1 p.2) (stefanClosedDomain s))
    (h_uxt : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ ux x τ) (uxt x t) t)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Set.Ioo 0 (s t)) :
    HasDerivAt (fun ξ ↦ stefanTargetStateWt α lam s u ux uxx ξ t)
      (stefanTargetStateWxt α lam s u ut uxt x t) x := by
  have hev : (fun ξ ↦ stefanTargetStateWt α lam s u ux uxx ξ t) =ᶠ[𝓝 x] fun ξ ↦
      ut ξ t + (∫ y in (0 : ℝ)..ξ, goursatKernel (-(lam / α)) (s t - ξ) (s t - y) * ut y t) -
        deriv s t * ∫ y in (0 : ℝ)..ξ, stefanTargetKernelq α lam (s t - ξ) (s t - y) * u y t := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with ξ hξ
    rw [stefanTargetStateWt_def, ← stefanTargetState_pde_alg hα herr ht hξ]
  refine ((((hasDerivAt_ut_x hs_cont herr huxt_cont h_uxt ht hx).add
    (hasDerivAt_volterra_shift_x hx (continuous_goursatKernel (-(lam / α)))
      (continuous_goursatKernelDu (-(lam / α))) (hasDerivAt_goursatKernel_fst (-(lam / α)))
      (continuousOn_stefanSlice ht.le le_rfl herr.ut_cont))).sub
    ((hasDerivAt_volterra_shift_x (K := stefanTargetKernelq α lam)
      (K1 := fun a b ↦ -(goursatKernelDuu (-(lam / α)) a b + goursatKernelDuv (-(lam / α)) a b))
      hx ((continuous_goursatKernelDu _).add (continuous_goursatKernelDv _)).neg
      ((continuous_goursatKernelDuu _).add (continuous_goursatKernelDuv _)).neg
      (fun a b ↦ (hasDerivAt_goursatKernelDu_add_Dv_fst _ a b).neg)
      (continuousOn_stefanSlice ht.le le_rfl herr.u_cont)).const_mul
      (deriv s t))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [goursatKernel_diag, stefanTargetKernelq_diag, stefanTargetStateWxt_def]
  simp only [neg_mul, intervalIntegral.integral_neg]; ring

/-- Moving-boundary trace identity `w_t(s(t), t) = -s'(t) w_x(s(t), t)` for `t > 0`,
proved without assuming continuity of `s'`. -/
theorem stefanTargetState_wt_boundary {α lam : ℝ} (hα : α ≠ 0) {s : ℝ → ℝ}
    {u ux uxx ut : ℝ → ℝ → ℝ} (hs_pos : ∀ t ≥ 0, 0 < s t)
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_diff : ∀ t > 0, DifferentiableAt ℝ s t)
    (herr : IsStefanObserverError α lam s u ux uxx ut) {t : ℝ} (ht : 0 < t) :
    stefanTargetStateWt α lam s u ux uxx (s t) t =
      -deriv s t * stefanTargetStateDx α lam s u ux (s t) t := by
  let w := stefanTargetState α lam s u; let wx := stefanTargetStateDx α lam s u ux
  let G x τ σ := u x τ + ∫ y in (0 : ℝ)..x, goursatKernel (-(lam / α)) (σ - x) (σ - y) * u y τ
  let Gτ x τ σ := ut x τ + ∫ y in (0 : ℝ)..x, goursatKernel (-(lam / α)) (σ - x) (σ - y) * ut y τ
  let Gσ x τ σ := -∫ y in (0 : ℝ)..x, stefanTargetKernelq α lam (σ - x) (σ - y) * u y τ
  obtain ⟨hGτ, hGσ, hdσ, hdτ⟩ := target_G_split_hyp (α := α) (lam := lam) hs_pos hs_cont herr
  have hwx_cont := continuousOn_stefanTargetStateDx (α := α) (lam := lam) hs_cont herr.u_cont
    herr.ux_cont
  have hw_cont := continuousOn_stefanTargetState (α := α) (lam := lam) hs_cont herr.u_cont
  have hG_wt_eq : Gτ (s t) t (s t) + Gσ (s t) t (s t) * deriv s t =
      stefanTargetStateWt α lam s u ux uxx (s t) t := by
    have hm : ContinuousOn (fun x : ℝ ↦ (x, t, s t)) (Set.Icc 0 (s t)) :=
      continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const)
    have hmem : MapsTo (fun x : ℝ ↦ (x, t, s t)) (Set.Icc 0 (s t))
        {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
      fun _ hx ↦ mem_stefanClosedDomain_iff.mpr ⟨ht.le, hx.1, hx.2⟩
    let sl {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s)) :=
      continuousOn_stefanSlice ht.le le_rfl hf
    have hdxx : ContinuousOn (fun x ↦ stefanTargetStateDxx α lam s u ux uxx x t)
        (Set.Icc 0 (s t)) := (((sl herr.uxx_cont).sub ((continuousOn_const.mul
      (continuous_const.sub continuous_id).continuousOn).mul (sl herr.ux_cont))).add
      ((continuousOn_const.sub ((continuous_goursatKernelDu _).comp ((continuous_const.sub
        continuous_id).prodMk (continuous_const.sub continuous_id))).continuousOn).mul
        (sl herr.u_cont))).add ((continuousOn_volterra_param (continuous_goursatKernelDuu _)
      herr.u_cont).comp hm hmem)
    have hne : (𝓝[Set.Ioo 0 (s t)] (s t)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo (hs_pos t ht.le).ne]; exact ⟨(hs_pos t ht.le).le, le_rfl⟩)
    have hGτ_eq : Gτ (s t) t (s t) =
        α * stefanTargetStateDxx α lam s u ux uxx (s t) t - lam * w (s t) t :=
      tendsto_nhds_unique ((((hGτ.comp hm hmem).continuousWithinAt
        ⟨(hs_pos t ht.le).le, le_rfl⟩).mono_left (nhdsWithin_mono _
        Set.Ioo_subset_Icc_self)).congr' (eventually_nhdsWithin_of_forall fun x hx ↦
        stefanTargetState_pde_alg hα herr ht hx)) ((((continuousOn_const.mul hdxx).sub
        (continuousOn_const.mul (sl hw_cont))).continuousWithinAt
        ⟨(hs_pos t ht.le).le, le_rfl⟩).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
    rw [hGτ_eq, stefanTargetStateWt_def]; dsimp only [Gσ, w]; ring
  suffices hε : ∀ ε > 0,
      |Gσ (s t) t (s t) * deriv s t + Gτ (s t) t (s t) + wx (s t) t * deriv s t| < ε by
    by_contra hne
    exact absurd
      (hε _ (abs_pos.mpr (by intro he; exact hne (by linarith [hG_wt_eq])))) (lt_irrefl _)
  intro ε hε
  set s' : ℝ := deriv s t; set B : ℝ := |s'| + 2
  set M : ℝ := 2 * (|s'| + 1) + |Gσ (s t) t (s t)| + |wx (s t) t| + 2 * B + 1
  set η : ℝ := ε / M
  have hη : 0 < η := div_pos hε (by positivity)
  have hp₀ : (s t, t) ∈ stefanClosedDomain s :=
    mem_stefanClosedDomain_iff.mpr ⟨ht.le, (hs_pos t ht.le).le, le_rfl⟩
  obtain ⟨r₁, hr₁, hr₁p⟩ := Metric.continuousWithinAt_iff.mp (hGσ (s t, t, s t) hp₀) η hη
  obtain ⟨r₂, hr₂, hr₂p⟩ := Metric.continuousWithinAt_iff.mp (hGτ (s t, t, s t) hp₀) η hη
  obtain ⟨r₃, hr₃, hr₃p⟩ := Metric.continuousWithinAt_iff.mp (hwx_cont (s t, t) hp₀) η hη
  obtain ⟨r₄, hr₄, hr₄p⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp (hs_diff t ht).hasDerivAt) (min 1 η) (lt_min one_pos hη)
  set ρ : ℝ := min (min r₁ r₂) (min r₃ r₄)
  have hρ : 0 < ρ := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  set h : ℝ := min ρ (s t) / (2 * B)
  have hB : 2 ≤ B := by linarith [abs_nonneg s']
  have hh : 0 < h := div_pos (lt_min hρ (hs_pos t ht.le)) (by positivity)
  have hBh_eq : B * h = min ρ (s t) / 2 := by dsimp only [h]; field_simp [show B ≠ 0 by positivity]
  have hBh_ρ : B * h < ρ := by linarith [min_le_left ρ (s t)]
  have hBh_st : B * h < s t := by linarith [min_le_right ρ (s t), hs_pos t ht.le]
  have hh_ρ : h < ρ := by nlinarith
  set xh : ℝ := s t - B * h
  have hx_pos : 0 < xh := by linarith
  have hsl_d : |slope s t (t + h) - s'| < min 1 η := hr₄p (add_ne_left.mpr hh.ne')
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]
        exact hh_ρ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hsl_e : |slope s t (t + h) - s'| < η := hsl_d.trans_le (min_le_right _ _)
  have hsl_b : |slope s t (t + h)| ≤ |s'| + 1 := by
    linarith [(abs_sub_abs_le_abs_sub (slope s t (t + h)) s').trans_lt
      (hsl_d.trans_le (min_le_left _ _))]
  have hs_ρ : |s (t + h) - s t| < ρ := by
    rw [show s (t + h) - s t = slope s t (t + h) * h by
      rw [slope_def_field, add_sub_cancel_left, div_mul_cancel₀ _ hh.ne'], abs_mul, abs_of_pos hh]
    nlinarith
  have hx_m : ∀ τ ∈ Set.Icc t (t + h), xh < s τ := fun τ hτ ↦ by
    rcases eq_or_ne τ t with rfl | hne
    · exact sub_lt_self _ (mul_pos (by positivity) hh)
    · have hτp : 0 < τ - t := sub_pos.mpr (lt_of_le_of_ne hτ.1 hne.symm)
      have hs1 := (abs_lt.mp (Real.dist_eq _ _ ▸ hr₄p hne (by
        rw [Real.dist_eq, abs_of_pos hτp]
        exact (lt_of_le_of_lt (by linarith [hτ.2]) hh_ρ).trans_le
          ((min_le_right _ _).trans (min_le_right _ _))))).1
      have hs2 : -(B - 1) * (τ - t) < s τ - s t := (lt_div_iff₀ hτp).mp (by
        rw [← slope_def_field]; linarith [neg_abs_le s', min_le_left (1 : ℝ) η])
      have hB' : (B - 1) * (τ - t) ≤ (B - 1) * h :=
        mul_le_mul_of_nonneg_left (by linarith [hτ.2]) (by linarith)
      dsimp only [xh]; linarith
  have hx_st := hx_m t ⟨le_rfl, (by linarith : t ≤ t + h)⟩
  have hx_sth := hx_m (t + h) ⟨by linarith, le_rfl⟩
  obtain ⟨ξσ, hξσ_m, hξσ_e⟩ := exists_uIcc_mvt (a := s t) (b := s (t + h))
    (fun ζ _ ↦ (hdσ (t + h) (by linarith) xh ⟨hx_pos.le, hx_sth.le⟩
      ζ).continuousAt.continuousWithinAt)
    fun ζ _ ↦ hdσ (t + h) (by linarith) xh ⟨hx_pos.le, hx_sth.le⟩ ζ
  obtain ⟨θ, hθ_m, hθ_e⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ G xh τ (s t))
    (fun τ ↦ Gτ xh τ (s t)) (by linarith : t < t + h)
    (fun τ hτ ↦ (hdτ τ (by linarith [hτ.1]) xh ⟨hx_pos, hx_m τ hτ⟩
      (s t)).continuousAt.continuousWithinAt)
    fun τ hτ ↦ hdτ τ (by linarith [hτ.1]) xh ⟨hx_pos, hx_m τ ⟨hτ.1.le, hτ.2.le⟩⟩ (s t)
  have hmvt {τ : ℝ} (hτ : 0 < τ) (hxs : xh < s τ) :
      ∃ ξ ∈ Set.Ioo xh (s τ), -w xh τ = wx ξ τ * (s τ - xh) := by
    obtain ⟨ξ, hξm, hξe⟩ := exists_hasDerivAt_eq_slope (fun ξ ↦ w ξ τ) (fun ξ ↦ wx ξ τ) hxs
      (hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hξ ↦ mem_stefanClosedDomain_iff.mpr ⟨hτ.le, hx_pos.le.trans hξ.1, hξ.2⟩)
      fun ξ hξ ↦ stefanTargetState_hasDerivAt_x herr hτ ⟨hx_pos.trans hξ.1, hξ.2⟩
    rw [show w (s τ) τ = 0 from stefanTargetState_bc_right herr hτ.le, zero_sub] at hξe
    exact ⟨ξ, hξm, by have hne := sub_ne_zero.mpr hxs.ne'; field_simp [hne] at hξe; linarith⟩
  obtain ⟨ξ₁, hξ₁_m, hξ₁_e⟩ := hmvt (by linarith) hx_sth
  obtain ⟨ξ₂, hξ₂_m, hξ₂_e⟩ := hmvt ht hx_st
  have hsec : Gσ xh (t + h) ξσ * slope s t (t + h) + Gτ xh θ (s t) =
      -wx ξ₁ (t + h) * slope s t (t + h) - (wx ξ₁ (t + h) - wx ξ₂ t) * B := by
    have hG_d : G xh (t + h) (s t) - G xh t (s t) = Gτ xh θ (s t) * h := by
      have hne : t + h - t ≠ 0 := by linarith
      field_simp [hne] at hθ_e; linarith
    have hs_d : s (t + h) - s t = slope s t (t + h) * h := by
      rw [slope_def_field, add_sub_cancel_left, div_mul_cancel₀ _ hh.ne']
    have hw_G : w xh (t + h) - w xh t =
        Gσ xh (t + h) ξσ * (slope s t (t + h) * h) + Gτ xh θ (s t) * h := by
      rw [← hs_d, ← hξσ_e, ← hG_d]; simp only [w, stefanTargetState_def, G]; ring
    have hw_wx : w xh (t + h) - w xh t = -wx ξ₁ (t + h) * (slope s t (t + h) * h) -
        (wx ξ₁ (t + h) - wx ξ₂ t) * (B * h) := by
      rw [← hs_d, show B * h = s t - xh by dsimp only [xh]; ring]; linarith only [hξ₁_e, hξ₂_e]
    exact mul_right_cancel₀ hh.ne' (by linarith only [hw_G, hw_wx])
  have hd3 {a b c : ℝ} (ha : |a - s t| < ρ) (hb : |b - t| < ρ) (hc : |c - s t| < ρ) :
      dist (a, b, c) (s t, t, s t) < ρ := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt ha (max_lt hb hc)
  have hxh_ρ : |xh - s t| < ρ :=
    abs_lt.mpr ⟨by dsimp only [xh]; linarith, by dsimp only [xh]; linarith⟩
  have hsth_lt : |s (t + h) - s t| < ρ := hs_ρ
  have hξσ_ρ : |ξσ - s t| < ρ := by
    rcases Set.mem_uIcc.mp hξσ_m with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hsth_lt).1], by linarith [(abs_lt.mp hsth_lt).2]⟩
  have he1 : |Gσ xh (t + h) ξσ - Gσ (s t) t (s t)| < η := Real.dist_eq _ _ ▸ hr₁p
    (mem_stefanClosedDomain_iff.mpr ⟨by linarith, hx_pos.le, hx_sth.le⟩)
    ((hd3 hxh_ρ (by rwa [add_sub_cancel_left, abs_of_pos hh]) hξσ_ρ).trans_le
      ((min_le_left _ _).trans (min_le_left _ _)))
  have he2 : |Gτ xh θ (s t) - Gτ (s t) t (s t)| < η := Real.dist_eq _ _ ▸ hr₂p
    (mem_stefanClosedDomain_iff.mpr ⟨by linarith [hθ_m.1], hx_pos.le,
      (hx_m θ ⟨hθ_m.1.le, hθ_m.2.le⟩).le⟩)
    ((hd3 hxh_ρ (abs_lt.mpr ⟨by linarith [hθ_m.1], by linarith [hθ_m.2]⟩)
      (by simpa)).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have he3 : |wx ξ₁ (t + h) - wx (s t) t| < η := by
    have h3 := hr₃p (x := (ξ₁, t + h))
      (mem_stefanClosedDomain_iff.mpr ⟨by linarith, (hx_pos.trans hξ₁_m.1).le, hξ₁_m.2.le⟩)
      (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact (max_lt (abs_lt.mpr ⟨by linarith [hξ₁_m.1, (abs_lt.mp hxh_ρ).1],
            by linarith [hξ₁_m.2, (abs_lt.mp hsth_lt).2]⟩)
            (by rwa [add_sub_cancel_left, abs_of_pos hh])).trans_le
            ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [Real.dist_eq] at h3
  have he4 : |wx ξ₂ t - wx (s t) t| < η := by
    have h4 := hr₃p (x := (ξ₂, t))
      (mem_stefanClosedDomain_iff.mpr ⟨ht.le, (hx_pos.trans hξ₂_m.1).le, hξ₂_m.2.le⟩)
      (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
          exact (max_lt (abs_lt.mpr ⟨by linarith [hξ₂_m.1, (abs_lt.mp hxh_ρ).1],
            by linarith [hξ₂_m.2]⟩) hρ).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [Real.dist_eq] at h4
  have hid : Gσ (s t) t (s t) * s' + Gτ (s t) t (s t) + wx (s t) t * s' =
      (Gσ (s t) t (s t) - Gσ xh (t + h) ξσ) * slope s t (t + h) +
      Gσ (s t) t (s t) * (s' - slope s t (t + h)) + (Gτ (s t) t (s t) - Gτ xh θ (s t)) +
      (wx (s t) t - wx ξ₁ (t + h)) * slope s t (t + h) +
      wx (s t) t * (s' - slope s t (t + h)) - (wx ξ₁ (t + h) - wx (s t) t) * B +
      (wx ξ₂ t - wx (s t) t) * B := by linear_combination hsec
  have hbnd : |Gσ (s t) t (s t) * s' + Gτ (s t) t (s t) + wx (s t) t * s'| < η * M := by
    let t1 := (Gσ (s t) t (s t) - Gσ xh (t + h) ξσ) * slope s t (t + h)
    let t2 := Gσ (s t) t (s t) * (s' - slope s t (t + h))
    let t3 := Gτ (s t) t (s t) - Gτ xh θ (s t)
    let t4 := (wx (s t) t - wx ξ₁ (t + h)) * slope s t (t + h)
    let t5 := wx (s t) t * (s' - slope s t (t + h))
    let t6 := (wx ξ₁ (t + h) - wx (s t) t) * B
    let t7 := (wx ξ₂ t - wx (s t) t) * B
    have htri : |Gσ (s t) t (s t) * s' + Gτ (s t) t (s t) + wx (s t) t * s'| ≤
        |t1| + |t2| + |t3| + |t4| + |t5| + |t6| + |t7| := by
      rw [hid]
      have s1 : |t1 + t2| ≤ |t1| + |t2| := abs_add_le t1 t2
      have s2 : |t1 + t2 + t3| ≤ |t1 + t2| + |t3| := abs_add_le _ t3
      have s3 : |t1 + t2 + t3 + t4| ≤ |t1 + t2 + t3| + |t4| := abs_add_le _ t4
      have s4 : |t1 + t2 + t3 + t4 + t5| ≤ |t1 + t2 + t3 + t4| + |t5| := abs_add_le _ t5
      have s5 : |t1 + t2 + t3 + t4 + t5 - t6| ≤ |t1 + t2 + t3 + t4 + t5| + |t6| := abs_sub _ t6
      have s6 : |t1 + t2 + t3 + t4 + t5 - t6 + t7| ≤
          |t1 + t2 + t3 + t4 + t5 - t6| + |t7| := abs_add_le _ t7
      linarith
    have h1 : |t1| ≤ η * (|s'| + 1) := by
      dsimp only [t1]; rw [abs_mul, abs_sub_comm]
      exact mul_le_mul he1.le hsl_b (abs_nonneg _) hη.le
    have h2 : |t2| ≤ |Gσ (s t) t (s t)| * η := by
      dsimp only [t2]; rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hsl_e.le (abs_nonneg _)
    have h3 : |t3| < η := by dsimp only [t3]; rwa [abs_sub_comm]
    have h4 : |t4| ≤ η * (|s'| + 1) := by
      dsimp only [t4]; rw [abs_mul, abs_sub_comm]
      exact mul_le_mul he3.le hsl_b (abs_nonneg _) hη.le
    have h5 : |t5| ≤ |wx (s t) t| * η := by
      dsimp only [t5]; rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hsl_e.le (abs_nonneg _)
    have h6 : |t6| ≤ η * B := by
      dsimp only [t6]; rw [abs_mul, abs_of_pos (by positivity : 0 < B)]
      exact mul_le_mul_of_nonneg_right he3.le (by positivity)
    have h7 : |t7| ≤ η * B := by
      dsimp only [t7]; rw [abs_mul, abs_of_pos (by positivity : 0 < B)]
      exact mul_le_mul_of_nonneg_right he4.le (by positivity)
    have hlt : |t1| + |t2| + |t3| + |t4| + |t5| + |t6| + |t7| < η * M := by
      dsimp only [M]; linarith
    exact htri.trans_lt hlt
  rwa [show η * M = ε by dsimp only [η]; field_simp [show M ≠ 0 by positivity]] at hbnd

/-- Exact time derivative of the `H¹`-gradient Lyapunov energy
`V₂(t) = (1 / 2) ∫_0^{s(t)} w_x(x, t)^2 dx` for `t > 0`, proved without assuming continuity of
`s'`. -/
theorem stefanTargetState_hasDerivAt_half_int_wx_sq
    {α lam : ℝ} {s : ℝ → ℝ} {u ux ut uxt : ℝ → ℝ → ℝ}
    (hs_pos : ∀ t ≥ 0, 0 < s t) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hs_diff : ∀ t > 0, DifferentiableAt ℝ s t)
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (stefanClosedDomain s))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (stefanClosedDomain s))
    (hut_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (stefanClosedDomain s))
    (huxt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ uxt p.1 p.2) (stefanClosedDomain s))
    (h_ut : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ u x τ) (ut x t) t)
    (h_uxt : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ ux x τ) (uxt x t) t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun τ ↦ (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..s τ, stefanTargetStateDx α lam s u ux x τ ^ 2)
      ((1 / 2 : ℝ) * deriv s t * stefanTargetStateDx α lam s u ux (s t) t ^ 2 +
        ∫ x in (0 : ℝ)..s t, stefanTargetStateDx α lam s u ux x t *
          stefanTargetStateWxt α lam s u ut uxt x t) t := by
  let Gx x τ σ := ux x τ - (lam / (2 * α)) * (σ - x) * u x τ -
    ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (σ - x) (σ - y) * u y τ
  let Gxτ x τ σ := uxt x τ - (lam / (2 * α)) * (σ - x) * ut x τ -
    ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (σ - x) (σ - y) * ut y τ
  let Gxσ x τ σ := -(lam / (2 * α)) * u x τ - ∫ y in (0 : ℝ)..x, (goursatKernelDuu (-(lam / α))
    (σ - x) (σ - y) + goursatKernelDuv (-(lam / α)) (σ - x) (σ - y)) * u y τ
  have hσx : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2 - q.1)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
    ((continuous_snd.comp continuous_snd).sub continuous_fst).continuousOn
  have hGx_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Gx q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} := ((continuousOn_stefan3 hux_cont).sub
    ((continuousOn_const.mul hσx).mul (continuousOn_stefan3 hu_cont))).sub
    (continuousOn_volterra_param (continuous_goursatKernelDu _) hu_cont)
  have hGxτ_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Gxτ q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} := ((continuousOn_stefan3 huxt_cont).sub
    ((continuousOn_const.mul hσx).mul (continuousOn_stefan3 hut_cont))).sub
    (continuousOn_volterra_param (continuous_goursatKernelDu _) hut_cont)
  have hGxσ_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Gxσ q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} := (continuousOn_const.mul
    (continuousOn_stefan3 hu_cont)).sub (continuousOn_volterra_param
      ((continuous_goursatKernelDuu _).add (continuous_goursatKernelDuv _)) hu_cont)
  have hdσ {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : x ∈ Set.Icc 0 (s τ)) (σ : ℝ) :
      HasDerivAt (fun ζ ↦ Gx x τ ζ) (Gxσ x τ σ) σ :=
    (((hasDerivAt_const σ (ux x τ)).sub ((((hasDerivAt_id σ).sub_const x).const_mul
      (lam / (2 * α))).mul_const (u x τ))).sub (hasDerivAt_volterra_shift_σ (s := s)
      (continuous_goursatKernelDu (-(lam / α)))
      (Kσ := fun a b ↦ goursatKernelDuu (-(lam / α)) a b + goursatKernelDuv (-(lam / α)) a b)
      ((continuous_goursatKernelDuu _).add (continuous_goursatKernelDuv _))
      (fun a b ζ ↦ hasDerivAt_goursatKernelDu_shift (-(lam / α)) a b ζ) hu_cont hτ hx σ
      )).congr_deriv (by dsimp only [Gxσ]; ring)
  have hdτ {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (s τ)) (σ : ℝ) :
      HasDerivAt (fun r ↦ Gx x r σ) (Gxτ x τ σ) τ :=
    ((h_uxt τ hτ x hx).sub ((h_ut τ hτ x hx).const_mul ((lam / (2 * α)) * (σ - x)))).sub
      (hasDerivAt_volterra_shift_τ (continuous_goursatKernelDu _) hs_pos hs_cont hu_cont hut_cont
        h_ut hτ hx σ)
  let J τ σ := ∫ x in (0 : ℝ)..s τ, (1 / 2 : ℝ) * Gx x τ σ ^ 2
  let Jσ τ σ := ∫ x in (0 : ℝ)..s τ, Gx x τ σ * Gxσ x τ σ
  have hJ_t : HasDerivAt (fun τ ↦ J τ (s t)) (deriv s t * ((1 / 2 : ℝ) * Gx (s t) t (s t) ^ 2) +
      ∫ x in (0 : ℝ)..s t, Gx x t (s t) * Gxτ x t (s t)) t := by
    have hm : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2, s t)) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    have hbox : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2, s t))
        {p : ℝ × ℝ | p.2 ∈ Set.Icc (t - t / 2) (t + t / 2) ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2}
        {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
      fun _ hp ↦ mem_stefanClosedDomain_iff.mpr ⟨by linarith [hp.1.1, ht], hp.2.1, hp.2.2⟩
    refine hasDerivAt_integral_moving_upper (a := 0) (t₀ := t) (δ := t / 2) (s' := deriv s t)
      (F := fun x τ ↦ (1 / 2 : ℝ) * Gx x τ (s t) ^ 2)
      (Ft := fun x τ ↦ Gx x τ (s t) * Gxτ x τ (s t)) (half_pos ht)
      (fun τ hτ ↦ (hs_pos τ (by linarith [hτ.1, ht])).le) (hs_cont.mono fun τ hτ ↦
        Set.mem_Ici.mpr (by linarith [hτ.1, ht])) (hs_diff t ht).hasDerivAt
      ((continuousOn_const (c := (1 / 2 : ℝ))).mul ((hGx_cont.comp hm.continuousOn hbox).pow 2))
      ((hGx_cont.comp hm.continuousOn hbox).mul (hGxτ_cont.comp hm.continuousOn hbox))
      fun x τ hτ hx0 hxs ↦ ?_
    have hτp : 0 < τ := by linarith [hτ.1, ht]
    refine ((?_ : HasDerivAt (fun r ↦ Gx x r (s t)) (Gxτ x τ (s t)) τ).pow 2).const_mul
      (1 / 2 : ℝ) |>.congr_deriv (by ring)
    rcases hx0.eq_or_lt with rfl | hx_pos
    · exact hasDerivAt_time_at_zero_of_Ioo hs_pos hs_cont
        (hGx_cont.comp hm.continuousOn fun _ hp ↦ hp)
        (hGxτ_cont.comp hm.continuousOn fun _ hp ↦ hp) (fun r hr y hy ↦ hdτ hr hy (s t)) hτp
    · exact hdτ hτp ⟨hx_pos, hxs⟩ (s t)
  have hJ_σ : ∀ τ ∈ Set.Ioo (t - t / 2) (t + t / 2), ∀ ξ ∈ Set.Ioo (s t - 1) (s t + 1),
      HasDerivAt (fun ζ ↦ J τ ζ) (Jσ τ ξ) ξ := fun τ hτ ξ _ ↦
    have hτp : 0 < τ := by linarith [hτ.1, ht]
    have hm : Continuous (fun p : ℝ × ℝ ↦ (p.1, τ, p.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    have hmap : MapsTo (fun p : ℝ × ℝ ↦ (p.1, τ, p.2))
        (Set.Icc 0 (s τ) ×ˢ Set.Icc (ξ - 1) (ξ + 1))
        {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
      fun _ hp ↦ mem_stefanClosedDomain_iff.mpr ⟨hτp.le, hp.1.1, hp.1.2⟩
    hasDerivAt_integral_param_const (F := fun x ζ ↦ (1 / 2 : ℝ) * Gx x τ ζ ^ 2)
      (Ft := fun x ζ ↦ Gx x τ ζ * Gxσ x τ ζ) (hs_pos τ hτp.le).le one_pos
      ((continuousOn_const (c := (1 / 2 : ℝ))).mul ((hGx_cont.comp hm.continuousOn hmap).pow 2))
      ((hGx_cont.comp hm.continuousOn hmap).mul (hGxσ_cont.comp hm.continuousOn hmap))
      fun x hx ζ _ ↦ (((hdσ hτp hx ζ).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hJσ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ Jσ p.1 p.2) (t, s t) :=
    (continuousOn_integral_upper_param (S := Set.Ioo (t - t / 2) (t + t / 2) ×ˢ Set.univ)
      (u := fun p : ℝ × ℝ ↦ s p.1) (H := fun x p ↦ Gx x p.1 p.2 * Gxσ x p.1 p.2)
      (fun p hp ↦ (hs_pos p.1 (by linarith [hp.1.1, ht])).le)
      (hs_cont.comp continuousOn_fst fun _ hp ↦ Set.mem_Ici.mpr (by linarith [hp.1.1, ht]))
      ((hGx_cont.mul hGxσ_cont).mono fun _ hq ↦
        mem_stefanClosedDomain_iff.mpr ⟨by linarith [hq.1.1.1, ht], hq.2.1, hq.2.2⟩)).continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, trivial⟩)
  have hslice {F : ℝ → ℝ → ℝ → ℝ} (hF : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s}) :
      ContinuousOn (fun x ↦ F x t (s t)) (Set.Icc 0 (s t)) :=
    hF.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
      fun _ hx ↦ mem_stefanClosedDomain_iff.mpr ⟨ht.le, hx.1, hx.2⟩
  have hi_τ : IntervalIntegrable (fun x ↦ Gx x t (s t) * Gxτ x t (s t)) volume 0 (s t) :=
    ((hslice hGx_cont).mul (hslice hGxτ_cont)).intervalIntegrable_of_Icc (hs_pos t ht.le).le
  have hi_σ : IntervalIntegrable (fun x ↦ Gx x t (s t) * Gxσ x t (s t) * deriv s t)
      volume 0 (s t) := (((hslice hGx_cont).mul (hslice hGxσ_cont)).mul
    continuousOn_const).intervalIntegrable_of_Icc (hs_pos t ht.le).le
  refine ((hasDerivAt_comp_snd_of_partial (half_pos ht) one_pos (hs_diff t ht).hasDerivAt hJ_t
    hJ_σ hJσ_cont).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      simp only [J, intervalIntegral.integral_const_mul]; rfl)).congr_deriv ?_
  dsimp only [Jσ]
  rw [← intervalIntegral.integral_mul_const, add_assoc, ← intervalIntegral.integral_add hi_τ hi_σ,
    intervalIntegral.integral_congr fun x _ ↦ show Gx x t (s t) * Gxτ x t (s t) +
      Gx x t (s t) * Gxσ x t (s t) * deriv s t = stefanTargetStateDx α lam s u ux x t *
        stefanTargetStateWxt α lam s u ut uxt x t from by
      dsimp only [Gx, Gxτ, Gxσ]; rw [stefanTargetStateDx_def, stefanTargetStateWxt_def]; ring]
  dsimp only [Gx]; rw [← stefanTargetStateDx_def]; ring

end Papers.arxiv_2111_11617

end

end
