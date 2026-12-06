module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Tieyong Zeng, Zecheng Zhang, "A
   deep neural network approach on solving the linear transport model under diffusive scaling",
   arXiv:2102.12408, https://arxiv.org/abs/2102.12408. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_12408.TransportModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.ODE.Gronwall

/-!
# Convergence of Neural Network Solutions to the Linear Transport Equation

Energy estimates and `L^∞([0, T]; L^2([a, b] × [-1, 1]))` convergence analysis for physics-informed
neural network approximations of the diffusive-scaling linear transport initial-boundary value
problem (`arXiv:2102.12408`, Liu Liu, Tieyong Zeng, and Zecheng Zhang):

1. **Error norms**: instantaneous `L^2([a, b] × [-1, 1])` squared error `l2ErrorSq`, squared
   `L^∞([0, T]; L^2([a, b] × [-1, 1]))` norm `linfL2ErrorSq`, and `linfL2Error`.
2. **Parametric calculus on the spacetime-velocity box**: open-neighborhood time fattening
   `exists_delta_spacetimeBox_subset`, differentiation under the interval integral
   `hasDerivAt_intervalIntegral_of_continuousOn`, and exact time derivative `hasDerivAt_l2ErrorSq`.
3. **Spatial integration by parts and inflow boundary flux bound**: `integral_two_mul_dx_eq` and
   `neg_integral_vel_boundary_flux_le`.
4. **Energy differential inequality and Grönwall stability bounds**: `mul_deriv_l2ErrorSq_le`,
   `mul_deriv_l2ErrorSq_le_of_nonneg`, `l2ErrorSq_le_gronwall`, `l2ErrorSq_le_gronwall_of_nonneg`,
   and `linfL2Error_le_of_lossTotal`.
5. **Solution convergence**: `tendsto_linfL2Error_zero_of_tendsto_lossTotal` and
   `tendsto_l2Error_zero_of_tendsto_lossTotal`.

## Main declarations

- `Papers.«arxiv-2102.12408».l2ErrorSq`, `Papers.«arxiv-2102.12408».linfL2ErrorSq`,
  `Papers.«arxiv-2102.12408».linfL2Error`.
- `Papers.«arxiv-2102.12408».exists_delta_spacetimeBox_subset`,
  `Papers.«arxiv-2102.12408».hasDerivAt_intervalIntegral_of_continuousOn`,
  `Papers.«arxiv-2102.12408».hasDerivAt_l2ErrorSq`.
- `Papers.«arxiv-2102.12408».integral_two_mul_dx_eq`,
  `Papers.«arxiv-2102.12408».neg_integral_vel_boundary_flux_le`.
- `Papers.«arxiv-2102.12408».mul_deriv_l2ErrorSq_le`,
  `Papers.«arxiv-2102.12408».mul_deriv_l2ErrorSq_le_of_nonneg`,
  `Papers.«arxiv-2102.12408».l2ErrorSq_le_gronwall`,
  `Papers.«arxiv-2102.12408».l2ErrorSq_le_gronwall_of_nonneg`,
  `Papers.«arxiv-2102.12408».linfL2Error_le_of_lossTotal`.
- `Papers.«arxiv-2102.12408».tendsto_linfL2Error_zero_of_tendsto_lossTotal`,
  `Papers.«arxiv-2102.12408».tendsto_l2Error_zero_of_tendsto_lossTotal`.

## Source correspondence

- `main_final.tex`, Section 4.2 (`\label{GE}`, `\label{GE1}`,
  `\label{R1}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12408

open MeasureTheory Set Filter Topology
open scoped ContDiff Interval

/-! ### 1. `L^2` and `L^∞([0, T]; L^2)` Error Norms -/

section ErrorNorms

/-- Instantaneous `L^2([a, b] × [-1, 1])` squared error at time `t` between `f` and `g`. -/
noncomputable def l2ErrorSq (a b : ℝ) (f g : ℝ → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in a..b, ∫ v in (-1 : ℝ)..1, (f t x v - g t x v) ^ 2

theorem l2ErrorSq_def (a b : ℝ) (f g : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    l2ErrorSq a b f g t = ∫ x in a..b, ∫ v in (-1 : ℝ)..1, (f t x v - g t x v) ^ 2 := rfl

/-- Instantaneous `L^2([a, b] × [-1, 1])` squared error between a function and itself vanishes. -/
@[simp, grind =]
theorem l2ErrorSq_self (a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    l2ErrorSq a b f f t = 0 := by
  simp [l2ErrorSq_def]

/-- Symmetry of the instantaneous `L^2([a, b] × [-1, 1])` squared error in its function
arguments. -/
theorem l2ErrorSq_symm (a b : ℝ) (f g : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    l2ErrorSq a b f g t = l2ErrorSq a b g f t := by
  simp only [l2ErrorSq_def]
  congr 1 with x
  congr 1 with v
  ring

/-- Squared `L^∞([0, T]; L^2([a, b] × [-1, 1]))` error norm between `f` and `g`. -/
noncomputable def linfL2ErrorSq (T a b : ℝ) (f g : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ l2ErrorSq a b f g t) '' Icc 0 T)

theorem linfL2ErrorSq_def (T a b : ℝ) (f g : ℝ → ℝ → ℝ → ℝ) :
    linfL2ErrorSq T a b f g = sSup ((fun t ↦ l2ErrorSq a b f g t) '' Icc 0 T) := rfl

/-- `L^∞([0, T]; L^2([a, b] × [-1, 1]))` error norm between `f` and `g`. -/
noncomputable def linfL2Error (T a b : ℝ) (f g : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (linfL2ErrorSq T a b f g)

theorem linfL2Error_def (T a b : ℝ) (f g : ℝ → ℝ → ℝ → ℝ) :
    linfL2Error T a b f g = Real.sqrt (linfL2ErrorSq T a b f g) := rfl

/-- The instantaneous `L^2([a, b] × [-1, 1])` squared error is nonnegative when `a ≤ b`. -/
theorem l2ErrorSq_nonneg {a b : ℝ} (hab : a ≤ b) (f g : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    0 ≤ l2ErrorSq a b f g t := by
  rw [l2ErrorSq_def]
  refine intervalIntegral.integral_nonneg hab fun x _ ↦ ?_
  exact intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ sq_nonneg _

/-- The squared `L^∞([0, T]; L^2([a, b] × [-1, 1]))` error is nonnegative when `a ≤ b`. -/
theorem linfL2ErrorSq_nonneg {T a b : ℝ} (hab : a ≤ b) (f g : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ linfL2ErrorSq T a b f g := by
  rw [linfL2ErrorSq_def]
  refine Real.sSup_nonneg ?_
  rintro y ⟨t, _, rfl⟩
  exact l2ErrorSq_nonneg hab f g t

/-- The `L^∞([0, T]; L^2([a, b] × [-1, 1]))` error norm is nonnegative. -/
theorem linfL2Error_nonneg (T a b : ℝ) (f g : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ linfL2Error T a b f g := by
  rw [linfL2Error_def]
  exact Real.sqrt_nonneg _

/-- Upper bound on `linfL2ErrorSq` from a uniform bound on `l2ErrorSq` over `[0, T]`. -/
theorem linfL2ErrorSq_le_of_forall {T a b B : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → ℝ → ℝ → ℝ} (h : ∀ t ∈ Icc 0 T, l2ErrorSq a b f g t ≤ B) :
    linfL2ErrorSq T a b f g ≤ B := by
  rw [linfL2ErrorSq_def]
  refine csSup_le ⟨l2ErrorSq a b f g 0, 0, left_mem_Icc.mpr hT, rfl⟩ ?_
  rintro y ⟨t, ht, rfl⟩
  exact h t ht

/-- Upper bound on `linfL2Error` from a uniform bound on `l2ErrorSq` over `[0, T]`. -/
theorem linfL2Error_le_of_forall {T a b B : ℝ} (hT : 0 ≤ T)
    {f g : ℝ → ℝ → ℝ → ℝ} (h : ∀ t ∈ Icc 0 T, l2ErrorSq a b f g t ≤ B) :
    linfL2Error T a b f g ≤ Real.sqrt B := by
  rw [linfL2Error_def]
  exact Real.sqrt_le_sqrt (linfL2ErrorSq_le_of_forall hT h)

end ErrorNorms

/-! ### 2. Smoothness and Parametric Calculus on the Spacetime-Velocity Box -/

section ParametricCalculus

private lemma continuousOn_intervalIntegral_of_compact_nhds
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {S : Set X} {p q : ℝ} (hpq : p ≤ q) {K : X × ℝ → ℝ}
    (hK : ContinuousOn K (S ×ˢ Icc p q))
    (hcomp : ∀ x₀ ∈ S, ∃ V ⊆ S, IsCompact V ∧ V ∈ 𝓝[S] x₀) :
    ContinuousOn (fun x ↦ ∫ y in p..q, K (x, y)) S := by
  intro x₀ hx₀
  obtain ⟨V, hVS, hV_comp, hV_nhds⟩ := hcomp x₀ hx₀
  have hx₀V : x₀ ∈ V := mem_of_mem_nhdsWithin hx₀ hV_nhds
  have hVp_comp : IsCompact (V ×ˢ Icc p q) := hV_comp.prod isCompact_Icc
  have hVp_ne : (V ×ˢ Icc p q).Nonempty := ⟨(x₀, p), hx₀V, left_mem_Icc.mpr hpq⟩
  have hVp_sub : V ×ˢ Icc p q ⊆ S ×ˢ Icc p q := prod_mono_left hVS
  obtain ⟨z₀, _, hz₀_max⟩ :=
    hVp_comp.exists_isMaxOn hVp_ne (hK.mono hVp_sub).norm
  have h_bound_int : IntervalIntegrable (fun _ : ℝ ↦ ‖K z₀‖) volume p q :=
    intervalIntegrable_const
  have hF_meas : ∀ᶠ x in 𝓝[S] x₀,
      AEStronglyMeasurable (fun y ↦ K (x, y)) (volume.restrict (Ι p q)) := by
    filter_upwards [hV_nhds] with x hx
    have hcont : ContinuousOn (fun y ↦ K (x, y)) (Icc p q) :=
      (hK.mono hVp_sub).comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨hx, hy⟩
    rw [uIoc_of_le hpq]
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᶠ x in 𝓝[S] x₀, ∀ᵐ y ∂volume, y ∈ Ι p q → ‖K (x, y)‖ ≤ ‖K z₀‖ := by
    filter_upwards [hV_nhds] with x hx
    refine Eventually.of_forall fun y hy ↦ ?_
    rw [uIoc_of_le hpq] at hy
    exact hz₀_max ⟨hx, Ioc_subset_Icc_self hy⟩
  have h_cont : ∀ᵐ y ∂volume, y ∈ Ι p q →
      ContinuousWithinAt (fun x ↦ K (x, y)) S x₀ := by
    refine Eventually.of_forall fun y hy ↦ ?_
    rw [uIoc_of_le hpq] at hy
    have hcont : ContinuousOn (fun x ↦ K (x, y)) S :=
      hK.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, Ioc_subset_Icc_self hy⟩
    exact hcont x₀ hx₀
  exact intervalIntegral.continuousWithinAt_of_dominated_interval
    hF_meas h_bound h_bound_int h_cont

private lemma continuousOn_intervalIntegral_Icc
    {c d p q : ℝ} (hpq : p ≤ q) {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (Icc c d ×ˢ Icc p q)) :
    ContinuousOn (fun x ↦ ∫ y in p..q, K (x, y)) (Icc c d) :=
  continuousOn_intervalIntegral_of_compact_nhds hpq hK
    fun _ _ ↦ ⟨Icc c d, Subset.rfl, isCompact_Icc, self_mem_nhdsWithin⟩

private lemma continuousOn_intervalIntegral_Ioo_prod_Icc
    {c d a b p q : ℝ} (hpq : p ≤ q) {K : (ℝ × ℝ) × ℝ → ℝ}
    (hK : ContinuousOn K ((Ioo c d ×ˢ Icc a b) ×ˢ Icc p q)) :
    ContinuousOn (fun z : ℝ × ℝ ↦ ∫ y in p..q, K (z, y)) (Ioo c d ×ˢ Icc a b) := by
  refine continuousOn_intervalIntegral_of_compact_nhds hpq hK ?_
  rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  let r : ℝ := min (t₀ - c) (d - t₀) / 2
  have hr : 0 < r := div_pos (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)) (by norm_num)
  have hr_sub : Icc (t₀ - r) (t₀ + r) ⊆ Ioo c d := by
    intro s hs
    have hrc : r ≤ (t₀ - c) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hrd : r ≤ (d - t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨Icc (t₀ - r) (t₀ + r) ×ˢ Icc a b, prod_mono_left hr_sub,
    isCompact_Icc.prod isCompact_Icc, ?_⟩
  rw [mem_nhdsWithin]
  refine ⟨Ioo (t₀ - r) (t₀ + r) ×ˢ univ,
    isOpen_Ioo.prod isOpen_univ, ⟨⟨by linarith, by linarith⟩, trivial⟩, ?_⟩
  rintro ⟨s, x⟩ ⟨⟨hs, _⟩, _, hx⟩
  exact ⟨Ioo_subset_Icc_self hs, hx⟩

private lemma hasDerivAt_toEuclid3_t (t x v : ℝ) :
    HasDerivAt (fun s ↦ toEuclid3 s x v) (toEuclid3 1 0 0) t := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        if i = 0 then ContinuousLinearMap.id ℝ ℝ else 0)
  have heq : (fun s ↦ toEuclid3 s x v) = fun s ↦ L s + toEuclid3 0 x v := by
    ext s i
    fin_cases i <;> simp [toEuclid3_def, L]
  have h1 : L 1 = toEuclid3 1 0 0 := by
    ext i
    fin_cases i <;> simp [toEuclid3_def, L]
  rw [heq, ← h1]
  exact L.hasFDerivAt.hasDerivAt.add_const (toEuclid3 0 x v)

private lemma dt_eq_fderiv_of_mem_open {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) {e : ℝ → ℝ → ℝ → ℝ} (heU : ContDiffOn ℝ 1 (uncurry3 e) U)
    {s x v : ℝ} (hsxv : toEuclid3 s x v ∈ U) :
    dt e s x v = fderiv ℝ (uncurry3 e) (toEuclid3 s x v) (toEuclid3 1 0 0) := by
  have hdiff : DifferentiableAt ℝ (uncurry3 e) (toEuclid3 s x v) :=
    (heU.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hsxv)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_toEuclid3_t s x v)).deriv

private lemma hasDerivAt_t_of_mem_open {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) {e : ℝ → ℝ → ℝ → ℝ} (heU : ContDiffOn ℝ 1 (uncurry3 e) U)
    {s x v : ℝ} (hsxv : toEuclid3 s x v ∈ U) :
    HasDerivAt (fun τ ↦ e τ x v) (dt e s x v) s := by
  have hdiff : DifferentiableAt ℝ (uncurry3 e) (toEuclid3 s x v) :=
    (heU.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hsxv)
  have hd : HasDerivAt (fun τ ↦ e τ x v)
      (fderiv ℝ (uncurry3 e) (toEuclid3 s x v) (toEuclid3 1 0 0)) s := by
    simpa [Function.comp_def] using
      hdiff.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_toEuclid3_t s x v)
  rwa [dt_eq_fderiv_of_mem_open hU heU hsxv]

/-- Any open neighborhood `U` of the compact box `[0, T] × [a, b] × [-1, 1]` contains a time
fattening `(-δ, T + δ) × [a, b] × [-1, 1]` for some `δ > 0`. -/
theorem exists_delta_spacetimeBox_subset {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : spacetimeBox T a b ⊆ U) :
    ∃ δ > 0, ∀ t ∈ Ioo (-δ) (T + δ), ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      toEuclid3 t x v ∈ U := by
  by_cases hUc : Uᶜ.Nonempty
  · have hKne : (spacetimeBox T a b).Nonempty :=
      ⟨toEuclid3 0 a 0, (toEuclid3_mem_spacetimeBox_iff T a b 0 a 0).mpr
        ⟨left_mem_Icc.mpr hT, left_mem_Icc.mpr hab, by norm_num⟩⟩
    obtain ⟨p₀, hp₀K, hp₀_min⟩ := (isCompact_spacetimeBox T a b).exists_isMinOn
      hKne (Metric.continuous_infDist_pt Uᶜ).continuousOn
    have hp₀_pos : 0 < Metric.infDist p₀ Uᶜ :=
      (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (fun hmem ↦ hmem (hsub hp₀K))
    refine ⟨Metric.infDist p₀ Uᶜ, hp₀_pos, fun t ht x hx v hv ↦ ?_⟩
    let t₀ : ℝ := max 0 (min t T)
    have ht₀ : t₀ ∈ Icc 0 T :=
      ⟨le_max_left 0 _, max_le hT (min_le_right t T)⟩
    have hqK : toEuclid3 t₀ x v ∈ spacetimeBox T a b :=
      (toEuclid3_mem_spacetimeBox_iff T a b t₀ x v).mpr ⟨ht₀, hx, hv⟩
    have hdist : dist (toEuclid3 t x v) (toEuclid3 t₀ x v) = |t - t₀| := by
      rw [EuclideanSpace.dist_eq]
      simp [toEuclid3_def, Fin.sum_univ_three, Real.dist_eq, Real.sqrt_sq_eq_abs]
    have habs : |t - t₀| < Metric.infDist p₀ Uᶜ := by
      rw [abs_sub_lt_iff]
      dsimp only [t₀]
      rcases le_total t T with htT | hTt
      · rw [min_eq_left htT]
        rcases le_total 0 t with h0t | ht0
        · rw [max_eq_right h0t]
          exact ⟨by linarith, by linarith⟩
        · rw [max_eq_left ht0]
          exact ⟨by linarith [ht.1, ht0], by linarith [ht.1, ht0]⟩
      · rw [min_eq_right hTt, max_eq_right hT]
        exact ⟨by linarith [ht.2, hTt], by linarith [ht.2, hTt]⟩
    by_contra hnotU
    have hle : Metric.infDist p₀ Uᶜ ≤ dist (toEuclid3 t x v) (toEuclid3 t₀ x v) :=
      (hp₀_min hqK).trans
        ((Metric.infDist_le_dist_of_mem hnotU).trans_eq (dist_comm _ _))
    linarith
  · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
    refine ⟨1, one_pos, fun t _ x _ v _ ↦ hUc ▸ mem_univ (toEuclid3 t x v)⟩

/-- Differentiation under the interval integral for `C^1` parametric integrands on
`Ioo c d ×ˢ Icc p q`. -/
theorem hasDerivAt_intervalIntegral_of_continuousOn {c d p q : ℝ} (hpq : p ≤ q)
    {G G' : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Ioo c d ×ˢ Icc p q))
    (hG' : ContinuousOn G' (Ioo c d ×ˢ Icc p q))
    (hderiv : ∀ s ∈ Ioo c d, ∀ y ∈ Icc p q, HasDerivAt (fun τ ↦ G (τ, y)) (G' (s, y)) s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo c d) :
    HasDerivAt (fun τ ↦ ∫ y in p..q, G (τ, y)) (∫ y in p..q, G' (t₀, y)) t₀ := by
  let r : ℝ := min (t₀ - c) (d - t₀) / 2
  have hr : 0 < r := div_pos (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)) (by norm_num)
  have hr_sub : Icc (t₀ - r) (t₀ + r) ⊆ Ioo c d := by
    intro s hs
    have hrc : r ≤ (t₀ - c) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hrd : r ≤ (d - t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let K : Set (ℝ × ℝ) := Icc (t₀ - r) (t₀ + r) ×ˢ Icc p q
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(t₀, p), ⟨by linarith, by linarith⟩, left_mem_Icc.mpr hpq⟩
  have hK_sub : K ⊆ Ioo c d ×ˢ Icc p q := prod_mono_left hr_sub
  obtain ⟨z₀, _, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_ne (hG'.mono hK_sub).norm
  have hs_nhds : Icc (t₀ - r) (t₀ + r) ∈ 𝓝 t₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ τ in 𝓝 t₀,
      AEStronglyMeasurable (fun y ↦ G (τ, y)) (volume.restrict (Ι p q)) := by
    filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with τ hτ
    have hcont : ContinuousOn (fun y ↦ G (τ, y)) (Icc p q) :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨hτ, hy⟩
    rw [uIoc_of_le hpq]
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : IntervalIntegrable (fun y ↦ G (t₀, y)) volume p q := by
    have hcont : ContinuousOn (fun y ↦ G (t₀, y)) (Icc p q) :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨ht₀, hy⟩
    rw [← uIcc_of_le hpq] at hcont
    exact hcont.intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (fun y ↦ G' (t₀, y)) (volume.restrict (Ι p q)) := by
    have hcont : ContinuousOn (fun y ↦ G' (t₀, y)) (Icc p q) :=
      hG'.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy ↦ ⟨ht₀, hy⟩
    rw [uIoc_of_le hpq]
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ y ∂volume, y ∈ Ι p q →
      ∀ τ ∈ Icc (t₀ - r) (t₀ + r), ‖G' (τ, y)‖ ≤ ‖G' z₀‖ := by
    refine Eventually.of_forall fun y hy τ hτ ↦ ?_
    rw [uIoc_of_le hpq] at hy
    exact hz₀_max ⟨hτ, Ioc_subset_Icc_self hy⟩
  have h_diff : ∀ᵐ y ∂volume, y ∈ Ι p q →
      ∀ τ ∈ Icc (t₀ - r) (t₀ + r), HasDerivAt (fun σ ↦ G (σ, y)) (G' (τ, y)) τ := by
    refine Eventually.of_forall fun y hy τ hτ ↦ ?_
    rw [uIoc_of_le hpq] at hy
    exact hderiv τ (hr_sub hτ) y (Ioc_subset_Icc_self hy)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2

private lemma continuousOn_toEuclid3_prod (S : Set ((ℝ × ℝ) × ℝ)) :
    ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ toEuclid3 z.1.1 z.1.2 z.2) S :=
  (continuous_toEuclid3.comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).continuousOn

private lemma continuousOn_box_of_spacetimeBox {T a b : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : ContinuousOn φ (spacetimeBox T a b)) :
    ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ φ (toEuclid3 z.1.1 z.1.2 z.2))
      ((Icc 0 T ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) := by
  refine hφ.comp (continuousOn_toEuclid3_prod _) ?_
  rintro ⟨⟨t, x⟩, v⟩ ⟨⟨ht, hx⟩, hv⟩
  exact (toEuclid3_mem_spacetimeBox_iff T a b t x v).mpr ⟨ht, hx, hv⟩

private lemma continuousOn_doubleIntegral_Icc {T a b : ℝ} (hab : a ≤ b)
    {K : (ℝ × ℝ) × ℝ → ℝ}
    (hK : ContinuousOn K ((Icc 0 T ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1)) :
    ContinuousOn (fun t ↦ ∫ x in a..b, ∫ v in (-1 : ℝ)..1, K ((t, x), v)) (Icc 0 T) := by
  have hinner : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ v in (-1 : ℝ)..1, K (q, v))
      (Icc 0 T ×ˢ Icc a b) :=
    continuousOn_intervalIntegral_of_compact_nhds (by norm_num : (-1 : ℝ) ≤ 1) hK
      fun _ _ ↦ ⟨Icc 0 T ×ˢ Icc a b, Subset.rfl,
        isCompact_Icc.prod isCompact_Icc, self_mem_nhdsWithin⟩
  exact continuousOn_intervalIntegral_Icc hab hinner

/-- Continuity of the instantaneous `L^2([a, b] × [-1, 1])` squared error on `[0, T]`. -/
theorem continuousOn_l2ErrorSq {T a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ → ℝ → ℝ} (hf : C1OnBox T a b f) (hg : C1OnBox T a b g) :
    ContinuousOn (l2ErrorSq a b f g) (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · have he : C1OnBox T a b (fun t x v ↦ f t x v - g t x v) := hf.sub hg
    have h1 : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ f z.1.1 z.1.2 z.2 - g z.1.1 z.1.2 z.2)
        ((Icc 0 T ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) :=
      continuousOn_box_of_spacetimeBox he.continuousOn
    exact continuousOn_doubleIntegral_Icc hab (h1.pow 2)
  · have hemp : Icc 0 T = ∅ := Icc_eq_empty hT
    rw [hemp]
    exact continuousOn_empty _

/-- Pointwise-in-time `L^2` squared error is bounded by `linfL2ErrorSq` on `[0, T]`. -/
theorem l2ErrorSq_le_linfL2ErrorSq {T a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ → ℝ → ℝ} (hf : C1OnBox T a b f) (hg : C1OnBox T a b g)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    l2ErrorSq a b f g t ≤ linfL2ErrorSq T a b f g := by
  rw [linfL2ErrorSq_def]
  refine le_csSup ?_ ⟨t, ht, rfl⟩
  exact (isCompact_Icc.image_of_continuousOn (continuousOn_l2ErrorSq hab hf hg)).bddAbove

/-- Time derivative of the instantaneous `L^2([a, b] × [-1, 1])` squared error on `[0, T]`. -/
theorem hasDerivAt_l2ErrorSq {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {f g : ℝ → ℝ → ℝ → ℝ} (hf : C1OnBox T a b f) (hg : C1OnBox T a b g)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (l2ErrorSq a b f g)
      (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
        2 * (f t x v - g t x v) * dt (fun s y w ↦ f s y w - g s y w) t x v) t := by
  let e : ℝ → ℝ → ℝ → ℝ := fun s y w ↦ f s y w - g s y w
  have he : C1OnBox T a b e := hf.sub hg
  obtain ⟨U, hU, hsub, heU⟩ := id he
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_delta_spacetimeBox_subset hT hab hU hsub
  have hcont_fd : ContinuousOn (fun p ↦ fderiv ℝ (uncurry3 e) p (toEuclid3 1 0 0)) U :=
    (heU.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hmem : ∀ z ∈ (Ioo (-δ) (T + δ) ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1,
      toEuclid3 z.1.1 z.1.2 z.2 ∈ U := by
    rintro ⟨⟨s, x⟩, v⟩ ⟨⟨hs, hx⟩, hv⟩
    exact hδ s hs x hx v hv
  have hcont_e3 : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ e z.1.1 z.1.2 z.2)
      ((Ioo (-δ) (T + δ) ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) :=
    heU.continuousOn.comp (continuousOn_toEuclid3_prod _) hmem
  have hcont_dt3 : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ dt e z.1.1 z.1.2 z.2)
      ((Ioo (-δ) (T + δ) ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) := by
    have h1 : ContinuousOn
        (fun z : (ℝ × ℝ) × ℝ ↦ fderiv ℝ (uncurry3 e) (toEuclid3 z.1.1 z.1.2 z.2) (toEuclid3 1 0 0))
        ((Ioo (-δ) (T + δ) ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) :=
      hcont_fd.comp (continuousOn_toEuclid3_prod _) hmem
    refine h1.congr ?_
    rintro ⟨⟨s, x⟩, v⟩ ⟨⟨hs, hx⟩, hv⟩
    exact dt_eq_fderiv_of_mem_open hU heU (hδ s hs x hx v hv)
  have hcont_G : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ e z.1.1 z.1.2 z.2 ^ 2)
      ((Ioo (-δ) (T + δ) ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) :=
    hcont_e3.pow 2
  have hcont_G' : ContinuousOn
      (fun z : (ℝ × ℝ) × ℝ ↦ 2 * e z.1.1 z.1.2 z.2 * dt e z.1.1 z.1.2 z.2)
      ((Ioo (-δ) (T + δ) ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) :=
    (continuousOn_const.mul hcont_e3).mul hcont_dt3
  have hderiv_v : ∀ s ∈ Ioo (-δ) (T + δ), ∀ x ∈ Icc a b,
      HasDerivAt (fun τ ↦ ∫ v in (-1 : ℝ)..1, e τ x v ^ 2)
        (∫ v in (-1 : ℝ)..1, 2 * e s x v * dt e s x v) s := by
    intro s hs x hx
    have hGx : ContinuousOn (fun p : ℝ × ℝ ↦ e p.1 x p.2 ^ 2)
        (Ioo (-δ) (T + δ) ×ˢ Icc (-1 : ℝ) 1) :=
      hcont_G.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨⟨hp.1, hx⟩, hp.2⟩
    have hG'x : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * e p.1 x p.2 * dt e p.1 x p.2)
        (Ioo (-δ) (T + δ) ×ˢ Icc (-1 : ℝ) 1) :=
      hcont_G'.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨⟨hp.1, hx⟩, hp.2⟩
    refine hasDerivAt_intervalIntegral_of_continuousOn (by norm_num : (-1 : ℝ) ≤ 1)
      hGx hG'x (fun τ hτ v hv ↦ ?_) hs
    have hde := hasDerivAt_t_of_mem_open hU heU (hδ τ hτ x hx v hv)
    convert hde.pow 2 using 1
    ring
  have hcont_H : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ v in (-1 : ℝ)..1, e q.1 q.2 v ^ 2)
      (Ioo (-δ) (T + δ) ×ˢ Icc a b) :=
    continuousOn_intervalIntegral_Ioo_prod_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont_G
  have hcont_H' : ContinuousOn
      (fun q : ℝ × ℝ ↦ ∫ v in (-1 : ℝ)..1, 2 * e q.1 q.2 v * dt e q.1 q.2 v)
      (Ioo (-δ) (T + δ) ×ˢ Icc a b) :=
    continuousOn_intervalIntegral_Ioo_prod_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont_G'
  have ht_Ioo : t ∈ Ioo (-δ) (T + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact hasDerivAt_intervalIntegral_of_continuousOn hab hcont_H hcont_H' hderiv_v ht_Ioo

end ParametricCalculus

/-! ### 3. Spatial Integration by Parts and Boundary Flux Bound -/

section SpatialIBP

/-- Spatial integration by parts identity on `[a, b]` for `C^1` functions on the box:
`∫ x in a..b, 2 * e(t, x, v) * ∂_x e(t, x, v) dx = e(t, b, v)^2 - e(t, a, v)^2`. -/
theorem integral_two_mul_dx_eq {T a b : ℝ} (hab : a ≤ b)
    {e : ℝ → ℝ → ℝ → ℝ} (he : C1OnBox T a b e)
    {t v : ℝ} (ht : t ∈ Icc 0 T) (hv : v ∈ Icc (-1 : ℝ) 1) :
    (∫ x in a..b, 2 * e t x v * dx e t x v) = e t b v ^ 2 - e t a v ^ 2 := by
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun y ↦ e t y v ^ 2) (2 * e t x v * dx e t x v) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hdx := (he.hasDerivAt_x ht hx hv).pow 2
    rw [← he.dx_eq_fderiv ht hx hv] at hdx
    convert hdx using 1
    ring
  have hint : IntervalIntegrable (fun x ↦ 2 * e t x v * dx e t x v) volume a b := by
    have hcont_e : ContinuousOn (fun x ↦ e t x v) (Icc a b) := by
      have h1 : ContinuousOn (fun x ↦ uncurry3 e (toEuclid3 t x v)) (Icc a b) :=
        he.continuousOn.comp
          (continuous_toEuclid3.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn
          fun x hx ↦ (toEuclid3_mem_spacetimeBox_iff T a b t x v).mpr ⟨ht, hx, hv⟩
      simpa [uncurry3_def] using h1
    have hcont_dx : ContinuousOn (fun x ↦ dx e t x v) (Icc a b) := by
      have h1 : ContinuousOn (fun x ↦ uncurry3 (dx e) (toEuclid3 t x v)) (Icc a b) :=
        he.continuousOn_dx.comp
          (continuous_toEuclid3.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn
          fun x hx ↦ (toEuclid3_mem_spacetimeBox_iff T a b t x v).mpr ⟨ht, hx, hv⟩
      simpa [uncurry3_def] using h1
    have hcont : ContinuousOn (fun x ↦ 2 * e t x v * dx e t x v) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact (continuousOn_const.mul hcont_e).mul hcont_dx
    exact hcont.intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Velocity-weighted boundary flux bound for continuous boundary traces on `[-1, 1]`. -/
theorem neg_integral_vel_boundary_flux_le_of_continuousOn {u_b u_a : ℝ → ℝ}
    (hb : ContinuousOn u_b (Icc (-1 : ℝ) 1)) (ha : ContinuousOn u_a (Icc (-1 : ℝ) 1)) :
    -(∫ v in (-1 : ℝ)..1, v * (u_b v ^ 2 - u_a v ^ 2)) ≤
      (∫ v in (-1 : ℝ)..0, u_b v ^ 2) + (∫ v in (0 : ℝ)..1, u_a v ^ 2) := by
  let g : ℝ → ℝ := fun v ↦ -(v * (u_b v ^ 2 - u_a v ^ 2))
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    (continuousOn_id.mul ((hb.pow 2).sub (ha.pow 2))).neg
  have hg1 : IntervalIntegrable g volume (-1) 0 := by
    have hcont : ContinuousOn g (uIcc (-1 : ℝ) 0) := by
      rw [uIcc_of_le (by norm_num)]
      exact hg_cont.mono (Icc_subset_Icc_right (by norm_num))
    exact hcont.intervalIntegrable
  have hg2 : IntervalIntegrable g volume 0 1 := by
    have hcont : ContinuousOn g (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num)]
      exact hg_cont.mono (Icc_subset_Icc_left (by norm_num))
    exact hcont.intervalIntegrable
  have hub1 : IntervalIntegrable (fun v ↦ u_b v ^ 2) volume (-1) 0 := by
    have hcont : ContinuousOn (fun v ↦ u_b v ^ 2) (uIcc (-1 : ℝ) 0) := by
      rw [uIcc_of_le (by norm_num)]
      exact (hb.pow 2).mono (Icc_subset_Icc_right (by norm_num))
    exact hcont.intervalIntegrable
  have hua2 : IntervalIntegrable (fun v ↦ u_a v ^ 2) volume 0 1 := by
    have hcont : ContinuousOn (fun v ↦ u_a v ^ 2) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le (by norm_num)]
      exact (ha.pow 2).mono (Icc_subset_Icc_left (by norm_num))
    exact hcont.intervalIntegrable
  have hle1 : (∫ v in (-1 : ℝ)..0, g v) ≤ ∫ v in (-1 : ℝ)..0, u_b v ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num) hg1 hub1 fun v hv ↦ ?_
    change -(v * (u_b v ^ 2 - u_a v ^ 2)) ≤ u_b v ^ 2
    nlinarith [hv.1, hv.2, sq_nonneg (u_b v), sq_nonneg (u_a v)]
  have hle2 : (∫ v in (0 : ℝ)..1, g v) ≤ ∫ v in (0 : ℝ)..1, u_a v ^ 2 := by
    refine intervalIntegral.integral_mono_on (by norm_num) hg2 hua2 fun v hv ↦ ?_
    change -(v * (u_b v ^ 2 - u_a v ^ 2)) ≤ u_a v ^ 2
    nlinarith [hv.1, hv.2, sq_nonneg (u_b v), sq_nonneg (u_a v)]
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add_adjacent_intervals hg1 hg2]
  calc
    (∫ v in (-1 : ℝ)..0, g v) + (∫ v in (0 : ℝ)..1, g v)
        ≤ (∫ v in (-1 : ℝ)..0, u_b v ^ 2) + (∫ v in (0 : ℝ)..1, u_a v ^ 2) :=
      add_le_add hle1 hle2

/-- Velocity-weighted boundary flux bound for `C1OnBox` functions at time `t ∈ [0, T]`. -/
theorem neg_integral_vel_boundary_flux_le {T a b : ℝ} (hab : a ≤ b)
    {e : ℝ → ℝ → ℝ → ℝ} (he : C1OnBox T a b e) {t : ℝ} (ht : t ∈ Icc 0 T) :
    -(∫ v in (-1 : ℝ)..1, v * (e t b v ^ 2 - e t a v ^ 2)) ≤
      (∫ v in (-1 : ℝ)..0, e t b v ^ 2) + (∫ v in (0 : ℝ)..1, e t a v ^ 2) := by
  have hb : ContinuousOn (e t b) (Icc (-1 : ℝ) 1) := by
    have h1 : ContinuousOn (fun v ↦ uncurry3 e (toEuclid3 t b v)) (Icc (-1 : ℝ) 1) :=
      he.continuousOn.comp
        (continuous_toEuclid3.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
        fun v hv ↦ (toEuclid3_mem_spacetimeBox_iff T a b t b v).mpr
          ⟨ht, right_mem_Icc.mpr hab, hv⟩
    simpa [uncurry3_def] using h1
  have ha : ContinuousOn (e t a) (Icc (-1 : ℝ) 1) := by
    have h1 : ContinuousOn (fun v ↦ uncurry3 e (toEuclid3 t a v)) (Icc (-1 : ℝ) 1) :=
      he.continuousOn.comp
        (continuous_toEuclid3.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
        fun v hv ↦ (toEuclid3_mem_spacetimeBox_iff T a b t a v).mpr
          ⟨ht, left_mem_Icc.mpr hab, hv⟩
    simpa [uncurry3_def] using h1
  exact neg_integral_vel_boundary_flux_le_of_continuousOn hb ha

end SpatialIBP

/-! ### 4. Energy Differential Inequality and Grönwall Stability Bounds -/

section EnergyAndGronwall

private lemma continuousOn_slice_of_c1OnBox {T a b : ℝ} {h : ℝ → ℝ → ℝ → ℝ}
    (hh : ContinuousOn (uncurry3 h) (spacetimeBox T a b))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ h t p.1 p.2) (Icc a b ×ˢ Icc (-1 : ℝ) 1) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ uncurry3 h (toEuclid3 t p.1 p.2))
      (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    hh.comp
      (continuous_toEuclid3.comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).continuousOn
      fun p hp ↦ (toEuclid3_mem_spacetimeBox_iff T a b t p.1 p.2).mpr ⟨ht, hp.1, hp.2⟩
  simpa [uncurry3_def] using h1

private lemma continuousOn_transportCollision_slice {T a b : ℝ}
    {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc a b))
    {h : ℝ → ℝ → ℝ → ℝ} (hh : C1OnBox T a b h)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ transportCollision σ h t p.1 p.2)
      (Icc a b ×ˢ Icc (-1 : ℝ) 1) := by
  have hslice := continuousOn_slice_of_c1OnBox hh.continuousOn ht
  have hint_cont : ContinuousOn (fun x ↦ ∫ w in (-1 : ℝ)..1, h t x w) (Icc a b) :=
    continuousOn_intervalIntegral_Icc (by norm_num : (-1 : ℝ) ≤ 1) hslice
  have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_fst
  have hfull : ContinuousOn
      (fun p : ℝ × ℝ ↦ σ p.1 * ((1 / 2 : ℝ) * (∫ w in (-1 : ℝ)..1, h t p.1 w) - h t p.1 p.2))
      (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    (hσ.comp hfst fun p hp ↦ hp.1).mul
      ((continuousOn_const.mul (hint_cont.comp hfst fun p hp ↦ hp.1)).sub hslice)
  simpa [transportCollision_def] using hfull

private lemma continuousOn_geResidual_box {ε T a b : ℝ}
    {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc a b))
    {h : ℝ → ℝ → ℝ → ℝ} (hh : C1OnBox T a b h) :
    ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ geResidual ε σ h z.1.1 z.1.2 z.2)
      ((Icc 0 T ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) := by
  have he := continuousOn_box_of_spacetimeBox hh.continuousOn
  have hdt := continuousOn_box_of_spacetimeBox hh.continuousOn_dt
  have hdx := continuousOn_box_of_spacetimeBox hh.continuousOn_dx
  have hcoll_int : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ w in (-1 : ℝ)..1, h q.1 q.2 w)
      (Icc 0 T ×ˢ Icc a b) :=
    continuousOn_intervalIntegral_of_compact_nhds (by norm_num : (-1 : ℝ) ≤ 1) he
      fun _ _ ↦ ⟨Icc 0 T ×ˢ Icc a b, Subset.rfl,
        isCompact_Icc.prod isCompact_Icc, self_mem_nhdsWithin⟩
  have hfst : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ z.1)
      ((Icc 0 T ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_fst
  have hσ_S : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ σ z.1.2)
      ((Icc 0 T ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) :=
    hσ.comp (continuous_snd.comp continuous_fst).continuousOn fun z hz ↦ hz.1.2
  have hcoll : ContinuousOn (fun z : (ℝ × ℝ) × ℝ ↦ transportCollision σ h z.1.1 z.1.2 z.2)
      ((Icc 0 T ×ˢ Icc a b) ×ˢ Icc (-1 : ℝ) 1) :=
    hσ_S.mul ((continuousOn_const.mul (hcoll_int.comp hfst fun z hz ↦ hz.1)).sub he)
  exact ((continuousOn_const.mul hdt).add (continuousOn_snd.mul hdx)).neg.add
    (continuousOn_const.mul hcoll)

private lemma integrableOn_uIoc_prod_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc (-1 : ℝ) 1)) :
    IntegrableOn F (uIoc a b ×ˢ uIoc (-1 : ℝ) 1) := by
  have hcomp : IsCompact (Icc a b ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hint : IntegrableOn F (Icc a b ×ˢ Icc (-1 : ℝ) 1) := hF.integrableOn_compact hcomp
  rw [uIoc_of_le hab, uIoc_of_le (by norm_num)]
  exact hint.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma intervalIntegrable_x_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun x ↦ ∫ v in (-1 : ℝ)..1, F (x, v)) volume a b := by
  have hcont : ContinuousOn (fun x ↦ ∫ v in (-1 : ℝ)..1, F (x, v)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuousOn_intervalIntegral_Icc (by norm_num) hF
  exact hcont.intervalIntegrable

private lemma intervalIntegrable_v_of_continuousOn
    {F : ℝ × ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Icc a b)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun v ↦ F (x, v)) volume (-1) 1 := by
  have hcont : ContinuousOn (fun v ↦ F (x, v)) (uIcc (-1 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]
    exact hF.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv ↦ ⟨hx, hv⟩
  exact hcont.intervalIntegrable

private lemma mul_deriv_l2ErrorSq_le_aux {ε K_coll T a b : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Icc a b))
    {f g f_nn : ℝ → ℝ → ℝ → ℝ}
    (hf : IsTransportPDE ε σ T a b f) (hbc : HasInflowBC T a b g f)
    (hf_nn : C1OnBox T a b f_nn) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hcoll : (2 / ε) * (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
        collisionOp σ (fun w ↦ f t x w - f_nn t x w) x v * (f t x v - f_nn t x v)) ≤
      K_coll * l2ErrorSq a b f f_nn t) :
    ε * (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
      2 * (f t x v - f_nn t x v) * dt (fun s y w ↦ f s y w - f_nn s y w) t x v) ≤
      ((∫ v in (-1 : ℝ)..0, (f_nn t b v - g t b v) ^ 2) +
       (∫ v in (0 : ℝ)..1, (f_nn t a v - g t a v) ^ 2)) +
      (∫ x in a..b, ∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn t x v) ^ 2) +
      (K_coll + 1) * l2ErrorSq a b f f_nn t := by
  let e : ℝ → ℝ → ℝ → ℝ := fun s y w ↦ f s y w - f_nn s y w
  have he : C1OnBox T a b e := hf.1.sub hf_nn
  have hce : ContinuousOn (fun p : ℝ × ℝ ↦ e t p.1 p.2) (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_slice_of_c1OnBox he.continuousOn ht
  have hcdt : ContinuousOn (fun p : ℝ × ℝ ↦ dt e t p.1 p.2) (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_slice_of_c1OnBox he.continuousOn_dt ht
  have hcdx : ContinuousOn (fun p : ℝ × ℝ ↦ dx e t p.1 p.2) (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_slice_of_c1OnBox he.continuousOn_dx ht
  have hccoll : ContinuousOn (fun p : ℝ × ℝ ↦ transportCollision σ e t p.1 p.2)
      (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_transportCollision_slice hσ_cont he ht
  have hcge : ContinuousOn (fun p : ℝ × ℝ ↦ geResidual ε σ f_nn t p.1 p.2)
      (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_geResidual_box hσ_cont hf_nn |>.comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨⟨ht, hp.1⟩, hp.2⟩
  let F_lhs : ℝ × ℝ → ℝ := fun p ↦ ε * (2 * e t p.1 p.2 * dt e t p.1 p.2)
  let F_adv : ℝ × ℝ → ℝ := fun p ↦ -(p.2 * (2 * e t p.1 p.2 * dx e t p.1 p.2))
  let F_coll : ℝ × ℝ → ℝ := fun p ↦ (2 / ε) * (transportCollision σ e t p.1 p.2 * e t p.1 p.2)
  let F_ge : ℝ × ℝ → ℝ := fun p ↦ 2 * geResidual ε σ f_nn t p.1 p.2 * e t p.1 p.2
  have hF_adv : ContinuousOn F_adv (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    (continuousOn_snd.mul ((continuousOn_const.mul hce).mul hcdx)).neg
  have hF_coll : ContinuousOn F_coll (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul (hccoll.mul hce)
  have hF_ge : ContinuousOn F_ge (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    (continuousOn_const.mul hcge).mul hce
  have hpw : ∀ x ∈ Icc a b, ∀ v ∈ Icc (-1 : ℝ) 1,
      F_lhs (x, v) = F_adv (x, v) + F_coll (x, v) + F_ge (x, v) := by
    intro x hx v hv
    have hdt_sub := hf.1.dt_sub hf_nn ht hx hv
    have hdx_sub := hf.1.dx_sub hf_nn ht hx hv
    have hpde := hf.2 t ht x hx v hv
    have hcoll_sub : transportCollision σ e t x v =
        transportCollision σ f t x v - transportCollision σ f_nn t x v := by
      simp only [transportCollision_def]
      exact collisionOp_sub σ (hf.1.intervalIntegrable_v ht hx)
        (hf_nn.intervalIntegrable_v ht hx) x v
    have hge_eq := geResidual_def ε σ f_nn t x v
    have hε0 : ε ≠ 0 := hε.ne'
    dsimp only [F_lhs, F_adv, F_coll, F_ge]
    change ε * (2 * e t x v * dt (fun s y w ↦ f s y w - f_nn s y w) t x v) = _
    rw [hdt_sub, hdx_sub, hcoll_sub, hge_eq]
    have hmul : ε * (dt f t x v - dt f_nn t x v) =
        -v * (dx f t x v - dx f_nn t x v) +
        (1 / ε) * (transportCollision σ f t x v - transportCollision σ f_nn t x v) +
        (-(ε * dt f_nn t x v + v * dx f_nn t x v) +
          (1 / ε) * transportCollision σ f_nn t x v) := by
      linear_combination hpde
    calc
      ε * (2 * e t x v * (dt f t x v - dt f_nn t x v))
          = 2 * e t x v * (ε * (dt f t x v - dt f_nn t x v)) := by ring
      _ = 2 * e t x v *
            (-v * (dx f t x v - dx f_nn t x v) +
            (1 / ε) * (transportCollision σ f t x v - transportCollision σ f_nn t x v) +
            (-(ε * dt f_nn t x v + v * dx f_nn t x v) +
              (1 / ε) * transportCollision σ f_nn t x v)) := by rw [hmul]
      _ = _ := by ring
  have hsplit :
      (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_lhs (x, v)) =
        (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_adv (x, v)) +
        (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_coll (x, v)) +
        (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_ge (x, v)) := by
    have h1 : (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_lhs (x, v)) =
        ∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_adv (x, v) + F_coll (x, v) + F_ge (x, v) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab] at hx
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hv
      exact hpw x hx v hv
    have h2 : (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_adv (x, v) + F_coll (x, v) + F_ge (x, v)) =
        ∫ x in a..b,
          ((∫ v in (-1 : ℝ)..1, F_adv (x, v)) + (∫ v in (-1 : ℝ)..1, F_coll (x, v))) +
            (∫ v in (-1 : ℝ)..1, F_ge (x, v)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab] at hx
      have ia := intervalIntegrable_v_of_continuousOn hx hF_adv
      have ic := intervalIntegrable_v_of_continuousOn hx hF_coll
      have ig := intervalIntegrable_v_of_continuousOn hx hF_ge
      rw [intervalIntegral.integral_add (ia.add ic) ig, intervalIntegral.integral_add ia ic]
    have iax := intervalIntegrable_x_of_continuousOn hab hF_adv
    have icx := intervalIntegrable_x_of_continuousOn hab hF_coll
    have igx := intervalIntegrable_x_of_continuousOn hab hF_ge
    rw [h1, h2, intervalIntegral.integral_add (iax.add icx) igx,
      intervalIntegral.integral_add iax icx]
  have hadv_le : (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_adv (x, v)) ≤
      (∫ v in (-1 : ℝ)..0, (f_nn t b v - g t b v) ^ 2) +
      (∫ v in (0 : ℝ)..1, (f_nn t a v - g t a v) ^ 2) := by
    let F_adv_pos : ℝ → ℝ → ℝ := fun x v ↦ v * (2 * e t x v * dx e t x v)
    have hF_adv_pos : ContinuousOn F_adv_pos.uncurry (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
      continuousOn_snd.mul ((continuousOn_const.mul hce).mul hcdx)
    have hswap := intervalIntegral_intervalIntegral_swap
      (integrableOn_uIoc_prod_of_continuousOn hab hF_adv_pos)
    have hibp : (∫ v in (-1 : ℝ)..1, ∫ x in a..b, v * (2 * e t x v * dx e t x v)) =
        ∫ v in (-1 : ℝ)..1, v * (e t b v ^ 2 - e t a v ^ 2) := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hv
      rw [intervalIntegral.integral_const_mul, integral_two_mul_dx_eq hab he ht hv]
    have hneg_eq : (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_adv (x, v)) =
        -(∫ v in (-1 : ℝ)..1, v * (e t b v ^ 2 - e t a v ^ 2)) := by
      have h3 : (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_adv (x, v)) =
          -(∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_adv_pos x v) := by
        simp only [F_adv, F_adv_pos, intervalIntegral.integral_neg]
      rw [h3, hswap]
      exact congrArg Neg.neg hibp
    have hb_eq : (∫ v in (-1 : ℝ)..0, e t b v ^ 2) =
        ∫ v in (-1 : ℝ)..0, (f_nn t b v - g t b v) ^ 2 := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hv
      simp only [e, (hbc t ht).1 v hv]
      ring
    have ha_eq : (∫ v in (0 : ℝ)..1, e t a v ^ 2) =
        ∫ v in (0 : ℝ)..1, (f_nn t a v - g t a v) ^ 2 := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hv
      simp only [e, (hbc t ht).2 v hv]
      ring
    rw [hneg_eq, ← hb_eq, ← ha_eq]
    exact neg_integral_vel_boundary_flux_le hab he ht
  have hcoll_le : (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_coll (x, v)) ≤
      K_coll * l2ErrorSq a b f f_nn t := by
    have hpull : (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_coll (x, v)) =
        (2 / ε) * ∫ x in a..b, ∫ v in (-1 : ℝ)..1,
          collisionOp σ (fun w ↦ f t x w - f_nn t x w) x v * (f t x v - f_nn t x v) := by
      simp only [F_coll, intervalIntegral.integral_const_mul]
      rfl
    rw [hpull]
    exact hcoll
  have hge_le : (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_ge (x, v)) ≤
      (∫ x in a..b, ∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn t x v) ^ 2) +
      l2ErrorSq a b f f_nn t := by
    have hcge_sq : ContinuousOn (fun p : ℝ × ℝ ↦ (geResidual ε σ f_nn t p.1 p.2) ^ 2)
        (Icc a b ×ˢ Icc (-1 : ℝ) 1) := hcge.pow 2
    have hce_sq : ContinuousOn (fun p : ℝ × ℝ ↦ (e t p.1 p.2) ^ 2)
        (Icc a b ×ˢ Icc (-1 : ℝ) 1) := hce.pow 2
    have hmono : (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_ge (x, v)) ≤
        ∫ x in a..b, ∫ v in (-1 : ℝ)..1,
          (geResidual ε σ f_nn t x v) ^ 2 + (e t x v) ^ 2 := by
      refine intervalIntegral.integral_mono_on hab
        (intervalIntegrable_x_of_continuousOn hab hF_ge)
        (intervalIntegrable_x_of_continuousOn hab (hcge_sq.add hce_sq)) fun x hx ↦ ?_
      refine intervalIntegral.integral_mono_on (by norm_num)
        (intervalIntegrable_v_of_continuousOn hx hF_ge)
        (intervalIntegrable_v_of_continuousOn hx (hcge_sq.add hce_sq)) fun v _ ↦ ?_
      dsimp only [F_ge]
      nlinarith [sq_nonneg (geResidual ε σ f_nn t x v - e t x v)]
    have hadd : (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
          (geResidual ε σ f_nn t x v) ^ 2 + (e t x v) ^ 2) =
        (∫ x in a..b, ∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn t x v) ^ 2) +
        l2ErrorSq a b f f_nn t := by
      have h1 : (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
            (geResidual ε σ f_nn t x v) ^ 2 + (e t x v) ^ 2) =
          ∫ x in a..b, (∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn t x v) ^ 2) +
            (∫ v in (-1 : ℝ)..1, (e t x v) ^ 2) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le hab] at hx
        exact intervalIntegral.integral_add
          (intervalIntegrable_v_of_continuousOn hx hcge_sq)
          (intervalIntegrable_v_of_continuousOn hx hce_sq)
      rw [h1, intervalIntegral.integral_add
        (intervalIntegrable_x_of_continuousOn hab hcge_sq)
        (intervalIntegrable_x_of_continuousOn hab hce_sq), l2ErrorSq_def]
    exact hmono.trans_eq hadd
  have hpull_lhs :
      ε * (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
        2 * (f t x v - f_nn t x v) * dt (fun s y w ↦ f s y w - f_nn s y w) t x v) =
      ∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_lhs (x, v) := by
    simp only [F_lhs, e, intervalIntegral.integral_const_mul]
  rw [hpull_lhs, hsplit]
  calc
    (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_adv (x, v)) +
        (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_coll (x, v)) +
        (∫ x in a..b, ∫ v in (-1 : ℝ)..1, F_ge (x, v))
        ≤ ((∫ v in (-1 : ℝ)..0, (f_nn t b v - g t b v) ^ 2) +
           (∫ v in (0 : ℝ)..1, (f_nn t a v - g t a v) ^ 2)) +
          K_coll * l2ErrorSq a b f f_nn t +
          ((∫ x in a..b, ∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn t x v) ^ 2) +
           l2ErrorSq a b f f_nn t) :=
      add_le_add (add_le_add hadv_le hcoll_le) hge_le
    _ = ((∫ v in (-1 : ℝ)..0, (f_nn t b v - g t b v) ^ 2) +
         (∫ v in (0 : ℝ)..1, (f_nn t a v - g t a v) ^ 2)) +
        (∫ x in a..b, ∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn t x v) ^ 2) +
        (K_coll + 1) * l2ErrorSq a b f f_nn t := by ring

/-- Energy differential inequality for the `L^2([a, b] × [-1, 1])` error between an exact
inflow transport solution `f` and a `C^1` approximation `f_nn` when `|σ| ≤ M_σ`. -/
theorem mul_deriv_l2ErrorSq_le {ε M_σ T a b : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Icc a b))
    (hσ_bound : ∀ x ∈ Icc a b, |σ x| ≤ M_σ)
    {f g f_nn : ℝ → ℝ → ℝ → ℝ}
    (hf : IsTransportPDE ε σ T a b f) (hbc : HasInflowBC T a b g f)
    (hf_nn : C1OnBox T a b f_nn) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ε * (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
      2 * (f t x v - f_nn t x v) * dt (fun s y w ↦ f s y w - f_nn s y w) t x v) ≤
      ((∫ v in (-1 : ℝ)..0, (f_nn t b v - g t b v) ^ 2) +
       (∫ v in (0 : ℝ)..1, (f_nn t a v - g t a v) ^ 2)) +
      (∫ x in a..b, ∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn t x v) ^ 2) +
      ((M_σ ^ 2 + 1) / ε + 1) * l2ErrorSq a b f f_nn t := by
  let e : ℝ → ℝ → ℝ → ℝ := fun s y w ↦ f s y w - f_nn s y w
  have he : C1OnBox T a b e := hf.1.sub hf_nn
  have hce : ContinuousOn (fun p : ℝ × ℝ ↦ e t p.1 p.2) (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_slice_of_c1OnBox he.continuousOn ht
  have hccoll : ContinuousOn (fun p : ℝ × ℝ ↦ transportCollision σ e t p.1 p.2)
      (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_transportCollision_slice hσ_cont he ht
  have hce_sq : ContinuousOn (fun p : ℝ × ℝ ↦ (e t p.1 p.2) ^ 2)
      (Icc a b ×ˢ Icc (-1 : ℝ) 1) := hce.pow 2
  have hccoll_sq : ContinuousOn (fun p : ℝ × ℝ ↦ (transportCollision σ e t p.1 p.2) ^ 2)
      (Icc a b ×ˢ Icc (-1 : ℝ) 1) := hccoll.pow 2
  have hcmul : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * (transportCollision σ e t p.1 p.2 * e t p.1 p.2))
      (Icc a b ×ˢ Icc (-1 : ℝ) 1) := (continuousOn_const.mul (hccoll.mul hce))
  refine mul_deriv_l2ErrorSq_le_aux hab hε hσ_cont hf hbc hf_nn ht ?_
  have hmul2 :
      (2 / ε) * (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
        collisionOp σ (e t x) x v * e t x v) =
      (1 / ε) * (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
        2 * (transportCollision σ e t x v * e t x v)) := by
    change (2 / ε) * (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
        transportCollision σ e t x v * e t x v) =
      (1 / ε) * (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
        2 * (transportCollision σ e t x v * e t x v))
    simp only [intervalIntegral.integral_const_mul]
    ring
  rw [hmul2]
  have hint_le :
      (∫ x in a..b, ∫ v in (-1 : ℝ)..1, 2 * (transportCollision σ e t x v * e t x v)) ≤
      (M_σ ^ 2 + 1) * l2ErrorSq a b f f_nn t := by
    have hmono :
        (∫ x in a..b, ∫ v in (-1 : ℝ)..1, 2 * (transportCollision σ e t x v * e t x v)) ≤
        ∫ x in a..b, (M_σ ^ 2 + 1) * ∫ v in (-1 : ℝ)..1, e t x v ^ 2 := by
      refine intervalIntegral.integral_mono_on hab
        (intervalIntegrable_x_of_continuousOn hab hcmul)
        ((intervalIntegrable_x_of_continuousOn hab hce_sq).const_mul _) fun x hx ↦ ?_
      have hv_mono :
          (∫ v in (-1 : ℝ)..1, 2 * (transportCollision σ e t x v * e t x v)) ≤
          ∫ v in (-1 : ℝ)..1, (transportCollision σ e t x v) ^ 2 + e t x v ^ 2 := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          (intervalIntegrable_v_of_continuousOn hx hcmul)
          (intervalIntegrable_v_of_continuousOn hx (hccoll_sq.add hce_sq)) fun v _ ↦ ?_
        nlinarith [sq_nonneg (transportCollision σ e t x v - e t x v)]
      have hv_add :
          (∫ v in (-1 : ℝ)..1, (transportCollision σ e t x v) ^ 2 + e t x v ^ 2) =
          (∫ v in (-1 : ℝ)..1, (collisionOp σ (e t x) x v) ^ 2) +
          (∫ v in (-1 : ℝ)..1, e t x v ^ 2) := by
        simp only [transportCollision_def]
        exact intervalIntegral.integral_add
          (intervalIntegrable_v_of_continuousOn hx hccoll_sq)
          (intervalIntegrable_v_of_continuousOn hx hce_sq)
      have he1 : IntervalIntegrable (e t x) volume (-1) 1 :=
        he.intervalIntegrable_v ht hx
      have he2 : IntervalIntegrable (fun v ↦ e t x v ^ 2) volume (-1) 1 :=
        intervalIntegrable_v_of_continuousOn hx hce_sq
      have hcoll_sq := integral_collisionOp_sq_le σ he1 he2 x
      have hσ_sq : (σ x) ^ 2 ≤ M_σ ^ 2 := by
        have habs := hσ_bound x hx
        nlinarith [abs_nonneg (σ x), le_abs_self (σ x), neg_le_abs (σ x)]
      have he2_nonneg : 0 ≤ ∫ v in (-1 : ℝ)..1, e t x v ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ sq_nonneg _
      calc
        (∫ v in (-1 : ℝ)..1, 2 * (transportCollision σ e t x v * e t x v))
            ≤ (∫ v in (-1 : ℝ)..1, (collisionOp σ (e t x) x v) ^ 2) +
              (∫ v in (-1 : ℝ)..1, e t x v ^ 2) := hv_mono.trans_eq hv_add
        _ ≤ (σ x) ^ 2 * (∫ v in (-1 : ℝ)..1, e t x v ^ 2) +
            (∫ v in (-1 : ℝ)..1, e t x v ^ 2) := by gcongr
        _ ≤ M_σ ^ 2 * (∫ v in (-1 : ℝ)..1, e t x v ^ 2) +
            (∫ v in (-1 : ℝ)..1, e t x v ^ 2) := by gcongr
        _ = (M_σ ^ 2 + 1) * ∫ v in (-1 : ℝ)..1, e t x v ^ 2 := by ring
    have hpull :
        (∫ x in a..b, (M_σ ^ 2 + 1) * ∫ v in (-1 : ℝ)..1, e t x v ^ 2) =
        (M_σ ^ 2 + 1) * l2ErrorSq a b f f_nn t := by
      rw [intervalIntegral.integral_const_mul, l2ErrorSq_def]
    exact hmono.trans_eq hpull
  calc
    (1 / ε) * (∫ x in a..b, ∫ v in (-1 : ℝ)..1, 2 * (transportCollision σ e t x v * e t x v))
        ≤ (1 / ε) * ((M_σ ^ 2 + 1) * l2ErrorSq a b f f_nn t) :=
      mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (M_σ ^ 2 + 1) / ε * l2ErrorSq a b f f_nn t := by ring

/-- Sharper energy differential inequality when `0 ≤ σ x` on `[a, b]`, using dissipativity of
the collision operator. -/
theorem mul_deriv_l2ErrorSq_le_of_nonneg {ε T a b : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Icc a b))
    (hσ_nonneg : ∀ x ∈ Icc a b, 0 ≤ σ x)
    {f g f_nn : ℝ → ℝ → ℝ → ℝ}
    (hf : IsTransportPDE ε σ T a b f) (hbc : HasInflowBC T a b g f)
    (hf_nn : C1OnBox T a b f_nn) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ε * (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
      2 * (f t x v - f_nn t x v) * dt (fun s y w ↦ f s y w - f_nn s y w) t x v) ≤
      ((∫ v in (-1 : ℝ)..0, (f_nn t b v - g t b v) ^ 2) +
       (∫ v in (0 : ℝ)..1, (f_nn t a v - g t a v) ^ 2)) +
      (∫ x in a..b, ∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn t x v) ^ 2) +
      (1 / ε + 1) * l2ErrorSq a b f f_nn t := by
  let e : ℝ → ℝ → ℝ → ℝ := fun s y w ↦ f s y w - f_nn s y w
  have he : C1OnBox T a b e := hf.1.sub hf_nn
  have hce : ContinuousOn (fun p : ℝ × ℝ ↦ e t p.1 p.2) (Icc a b ×ˢ Icc (-1 : ℝ) 1) :=
    continuousOn_slice_of_c1OnBox he.continuousOn ht
  have hce_sq : ContinuousOn (fun p : ℝ × ℝ ↦ (e t p.1 p.2) ^ 2)
      (Icc a b ×ˢ Icc (-1 : ℝ) 1) := hce.pow 2
  refine mul_deriv_l2ErrorSq_le_aux hab hε hσ_cont hf hbc hf_nn ht ?_
  have hint_nonneg :
      0 ≤ ∫ x in a..b, -(∫ v in (-1 : ℝ)..1, collisionOp σ (e t x) x v * e t x v) := by
    refine intervalIntegral.integral_nonneg hab fun x hx ↦ neg_nonneg.mpr ?_
    exact integral_collisionOp_mul_nonpos σ (hσ_nonneg x hx)
      (he.intervalIntegrable_v ht hx) (intervalIntegrable_v_of_continuousOn hx hce_sq)
  have hint_nonpos :
      (∫ x in a..b, ∫ v in (-1 : ℝ)..1, collisionOp σ (e t x) x v * e t x v) ≤ 0 := by
    rw [intervalIntegral.integral_neg] at hint_nonneg
    linarith
  have hmul_nonpos :
      (2 / ε) * (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
        collisionOp σ (e t x) x v * e t x v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hint_nonpos
  have hrhs_nonneg : 0 ≤ (1 / ε) * l2ErrorSq a b f f_nn t :=
    mul_nonneg (by positivity) (l2ErrorSq_nonneg hab f f_nn t)
  exact hmul_nonpos.trans hrhs_nonneg

private lemma l2ErrorSq_le_gronwall_aux {ε lam T a b : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hlam : 0 ≤ lam) {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Icc a b))
    {f₀ : ℝ → ℝ → ℝ} {g f f_nn : ℝ → ℝ → ℝ → ℝ}
    (hf : IsInflowTransportSol ε σ T a b f₀ g f)
    (hf_nn : C1OnBox T a b f_nn)
    (hdiff_ineq : ∀ t ∈ Icc 0 T,
      ε * (∫ x in a..b, ∫ v in (-1 : ℝ)..1,
        2 * (f t x v - f_nn t x v) * dt (fun s y w ↦ f s y w - f_nn s y w) t x v) ≤
        ((∫ v in (-1 : ℝ)..0, (f_nn t b v - g t b v) ^ 2) +
         (∫ v in (0 : ℝ)..1, (f_nn t a v - g t a v) ^ 2)) +
        (∫ x in a..b, ∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn t x v) ^ 2) +
        (ε * lam) * l2ErrorSq a b f f_nn t) :
    ∀ t ∈ Icc 0 T, l2ErrorSq a b f f_nn t ≤
      (lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε) *
        Real.exp (lam * t) := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  let e : ℝ → ℝ → ℝ → ℝ := fun s y w ↦ f s y w - f_nn s y w
  have he : C1OnBox T a b e := hf.1.1.sub hf_nn
  let φ : ℝ → ℝ := l2ErrorSq a b f f_nn
  let φ' : ℝ → ℝ := fun s ↦ ∫ x in a..b, ∫ v in (-1 : ℝ)..1, 2 * e s x v * dt e s x v
  let bcTerm : ℝ → ℝ := fun s ↦
    (∫ v in (-1 : ℝ)..0, (f_nn s b v - g s b v) ^ 2) +
    (∫ v in (0 : ℝ)..1, (f_nn s a v - g s a v) ^ 2)
  let geTerm : ℝ → ℝ := fun s ↦
    ∫ x in a..b, ∫ v in (-1 : ℝ)..1, (geResidual ε σ f_nn s x v) ^ 2
  have hφ_cont : ContinuousOn φ (Icc 0 T) := continuousOn_l2ErrorSq hab hf.1.1 hf_nn
  have hφ'_cont : ContinuousOn φ' (Icc 0 T) :=
    continuousOn_doubleIntegral_Icc hab
      ((continuousOn_const.mul (continuousOn_box_of_spacetimeBox he.continuousOn)).mul
        (continuousOn_box_of_spacetimeBox he.continuousOn_dt))
  have hge_cont : ContinuousOn geTerm (Icc 0 T) :=
    continuousOn_doubleIntegral_Icc hab
      ((@continuousOn_geResidual_box ε T a b σ hσ_cont f_nn hf_nn).pow 2)
  have hbc_int_T : IntervalIntegrable bcTerm volume 0 T := by
    let bcAlt : ℝ → ℝ := fun s ↦
      (∫ v in (-1 : ℝ)..0, e s b v ^ 2) + (∫ v in (0 : ℝ)..1, e s a v ^ 2)
    have hmem_b : ∀ p : ℝ × ℝ, p ∈ Icc 0 T ×ˢ Icc (-1 : ℝ) 0 →
        toEuclid3 p.1 b p.2 ∈ spacetimeBox T a b := fun p hp ↦
      (toEuclid3_mem_spacetimeBox_iff T a b p.1 b p.2).mpr
        ⟨hp.1, right_mem_Icc.mpr hab, Icc_subset_Icc_right (by norm_num) hp.2⟩
    have hmem_a : ∀ p : ℝ × ℝ, p ∈ Icc 0 T ×ˢ Icc (0 : ℝ) 1 →
        toEuclid3 p.1 a p.2 ∈ spacetimeBox T a b := fun p hp ↦
      (toEuclid3_mem_spacetimeBox_iff T a b p.1 a p.2).mpr
        ⟨hp.1, left_mem_Icc.mpr hab, Icc_subset_Icc_left (by norm_num) hp.2⟩
    have hb_sq : ContinuousOn (fun p : ℝ × ℝ ↦ e p.1 b p.2 ^ 2) (Icc 0 T ×ˢ Icc (-1 : ℝ) 0) :=
      (he.continuousOn.comp
        (continuous_toEuclid3.comp
          (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).continuousOn
        hmem_b).pow 2
    have ha_sq : ContinuousOn (fun p : ℝ × ℝ ↦ e p.1 a p.2 ^ 2) (Icc 0 T ×ˢ Icc (0 : ℝ) 1) :=
      (he.continuousOn.comp
        (continuous_toEuclid3.comp
          (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))).continuousOn
        hmem_a).pow 2
    have hbcAlt_cont : ContinuousOn bcAlt (uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact (continuousOn_intervalIntegral_Icc (by norm_num : (-1 : ℝ) ≤ 0) hb_sq).add
        (continuousOn_intervalIntegral_Icc (by norm_num : (0 : ℝ) ≤ 1) ha_sq)
    refine hbcAlt_cont.intervalIntegrable.congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_
    rw [uIoc_of_le hT] at hs
    have hs' := Ioc_subset_Icc_self hs
    have hb_eq : (∫ v in (-1 : ℝ)..0, e s b v ^ 2) =
        ∫ v in (-1 : ℝ)..0, (f_nn s b v - g s b v) ^ 2 := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hv
      simp only [e, (hf.2.2 s hs').1 v hv]
      ring
    have ha_eq : (∫ v in (0 : ℝ)..1, e s a v ^ 2) =
        ∫ v in (0 : ℝ)..1, (f_nn s a v - g s a v) ^ 2 := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hv
      simp only [e, (hf.2.2 s hs').2 v hv]
      ring
    dsimp only [bcAlt, bcTerm]
    rw [hb_eq, ha_eq]
  have hge_int_T : IntervalIntegrable geTerm volume 0 T := by
    have hcont : ContinuousOn geTerm (uIcc 0 T) := by rwa [uIcc_of_le hT]
    exact hcont.intervalIntegrable
  have hgronwall_hyp : ∀ s ∈ Icc 0 T,
      φ s ≤ (lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε) +
        lam * ∫ τ in (0 : ℝ)..s, φ τ := by
    intro s hs
    have hs_sub : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2
    have hderiv_s : ∀ τ ∈ uIcc 0 s, HasDerivAt φ (φ' τ) τ := by
      intro τ hτ
      rw [uIcc_of_le hs.1] at hτ
      exact hasDerivAt_l2ErrorSq hT hab hf.1.1 hf_nn (hs_sub hτ)
    have hφ'_int_s : IntervalIntegrable φ' volume 0 s := by
      have hcont : ContinuousOn φ' (uIcc 0 s) := by
        rw [uIcc_of_le hs.1]
        exact hφ'_cont.mono hs_sub
      exact hcont.intervalIntegrable
    have hftc : φ s - φ 0 = ∫ τ in (0 : ℝ)..s, φ' τ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hφ'_int_s).symm
    have hsub_uIcc : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hs.1, uIcc_of_le hT]
      exact hs_sub
    have hbc_int_s : IntervalIntegrable bcTerm volume 0 s :=
      hbc_int_T.mono_set hsub_uIcc
    have hge_int_s : IntervalIntegrable geTerm volume 0 s :=
      hge_int_T.mono_set hsub_uIcc
    have hφ_int_s : IntervalIntegrable φ volume 0 s := by
      have hcont : ContinuousOn φ (uIcc 0 s) := by
        rw [uIcc_of_le hs.1]
        exact hφ_cont.mono hs_sub
      exact hcont.intervalIntegrable
    have hmono : (∫ τ in (0 : ℝ)..s, φ' τ) ≤
        ∫ τ in (0 : ℝ)..s, (bcTerm τ + geTerm τ) / ε + lam * φ τ := by
      refine intervalIntegral.integral_mono_on hs.1 hφ'_int_s
        (((hbc_int_s.add hge_int_s).div_const ε).add (hφ_int_s.const_mul lam)) fun τ hτ ↦ ?_
      have hineq := hdiff_ineq τ (hs_sub hτ)
      have hmul_inv := mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hε.le)
      have hε0 : ε ≠ 0 := hε.ne'
      calc
        φ' τ = ε⁻¹ * (ε * φ' τ) := by field_simp
        _ ≤ ε⁻¹ * (bcTerm τ + geTerm τ + (ε * lam) * φ τ) := hmul_inv
        _ = (bcTerm τ + geTerm τ) / ε + lam * φ τ := by field_simp
    have hrhs_eq :
        (∫ τ in (0 : ℝ)..s, (bcTerm τ + geTerm τ) / ε + lam * φ τ) =
        ((∫ τ in (0 : ℝ)..s, bcTerm τ) + (∫ τ in (0 : ℝ)..s, geTerm τ)) / ε +
          lam * ∫ τ in (0 : ℝ)..s, φ τ := by
      rw [intervalIntegral.integral_add ((hbc_int_s.add hge_int_s).div_const ε)
        (hφ_int_s.const_mul lam), intervalIntegral.integral_div,
        intervalIntegral.integral_add hbc_int_s hge_int_s, intervalIntegral.integral_const_mul]
    have hbc_mono : (∫ τ in (0 : ℝ)..s, bcTerm τ) ≤ lossBC T a b g f_nn := by
      refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun τ ↦ add_nonneg
          (intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ sq_nonneg _))
        hbc_int_T
    have hge_mono : (∫ τ in (0 : ℝ)..s, geTerm τ) ≤ lossGE ε σ T a b f_nn := by
      refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun τ ↦
          intervalIntegral.integral_nonneg hab fun x _ ↦
            intervalIntegral.integral_nonneg (by norm_num) fun v _ ↦ sq_nonneg _)
        hge_int_T
    have hic_eq : φ 0 = lossIC a b f₀ f_nn := by
      change l2ErrorSq a b f f_nn 0 = ∫ x in a..b, ∫ v in (-1 : ℝ)..1, (f_nn 0 x v - f₀ x v) ^ 2
      rw [l2ErrorSq_def]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab] at hx
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hv
      rw [hf.2.1 x hx v hv]
      ring
    have hdiv_mono :
        ((∫ τ in (0 : ℝ)..s, bcTerm τ) + (∫ τ in (0 : ℝ)..s, geTerm τ)) / ε ≤
        (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε :=
      div_le_div_of_nonneg_right (add_le_add hbc_mono hge_mono) hε.le
    linarith [hftc, hmono, hrhs_eq, hic_eq, hdiv_mono]
  have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hlam hgronwall_hyp t ht
  simpa only [sub_zero] using hgron

/-- Grönwall `L^2([a, b] × [-1, 1])` stability bound for `C^1` approximations when `|σ| ≤ M_σ`. -/
theorem l2ErrorSq_le_gronwall {ε M_σ T a b : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Icc a b))
    (hσ_bound : ∀ x ∈ Icc a b, |σ x| ≤ M_σ)
    {f₀ : ℝ → ℝ → ℝ} {g f f_nn : ℝ → ℝ → ℝ → ℝ}
    (hf : IsInflowTransportSol ε σ T a b f₀ g f)
    (hf_nn : C1OnBox T a b f_nn) :
    ∀ t ∈ Icc 0 T, l2ErrorSq a b f f_nn t ≤
      (lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε) *
        Real.exp (((M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε) * t) := by
  have hlam : 0 ≤ (M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε := by positivity
  refine l2ErrorSq_le_gronwall_aux hab hε hlam hσ_cont hf hf_nn fun t ht ↦ ?_
  have hmul : ε * ((M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε) = (M_σ ^ 2 + 1) / ε + 1 := by
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp
  rw [hmul]
  exact mul_deriv_l2ErrorSq_le hab hε hσ_cont hσ_bound hf.1 hf.2.2 hf_nn ht

/-- Sharper Grönwall `L^2([a, b] × [-1, 1])` stability bound when `0 ≤ σ x` on `[a, b]`. -/
theorem l2ErrorSq_le_gronwall_of_nonneg {ε T a b : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Icc a b))
    (hσ_nonneg : ∀ x ∈ Icc a b, 0 ≤ σ x)
    {f₀ : ℝ → ℝ → ℝ} {g f f_nn : ℝ → ℝ → ℝ → ℝ}
    (hf : IsInflowTransportSol ε σ T a b f₀ g f)
    (hf_nn : C1OnBox T a b f_nn) :
    ∀ t ∈ Icc 0 T, l2ErrorSq a b f f_nn t ≤
      (lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε) *
        Real.exp ((1 / ε ^ 2 + 1 / ε) * t) := by
  have hlam : 0 ≤ 1 / ε ^ 2 + 1 / ε := by positivity
  refine l2ErrorSq_le_gronwall_aux hab hε hlam hσ_cont hf hf_nn fun t ht ↦ ?_
  have hmul : ε * (1 / ε ^ 2 + 1 / ε) = 1 / ε + 1 := by
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp
  rw [hmul]
  exact mul_deriv_l2ErrorSq_le_of_nonneg hab hε hσ_cont hσ_nonneg hf.1 hf.2.2 hf_nn ht

/-- Bound on the `L^∞([0, T]; L^2([a, b] × [-1, 1]))` solution error in terms of `lossTotal`. -/
theorem linfL2Error_le_of_lossTotal {w_g w_i w_b ε M_σ T a b : ℝ}
    (hT : 0 ≤ T) (hab : a ≤ b) (hε : 0 < ε)
    (hwg : 0 < w_g) (hwi : 0 < w_i) (hwb : 0 < w_b)
    {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Icc a b))
    (hσ_bound : ∀ x ∈ Icc a b, |σ x| ≤ M_σ)
    {f₀ : ℝ → ℝ → ℝ} {g f f_nn : ℝ → ℝ → ℝ → ℝ}
    (hf : IsInflowTransportSol ε σ T a b f₀ g f)
    (hf_nn : C1OnBox T a b f_nn) :
    linfL2Error T a b f f_nn ≤
      Real.sqrt (max (1 / w_i) (max (1 / (ε * w_b)) (1 / (ε * w_g))) *
        Real.exp (((M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε) * T) *
        lossTotal w_g w_i w_b ε σ T a b f₀ g f_nn) := by
  let Cw : ℝ := max (1 / w_i) (max (1 / (ε * w_b)) (1 / (ε * w_g)))
  let lam : ℝ := (M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε
  have hlam : 0 ≤ lam := by positivity
  have hic_nonneg : 0 ≤ lossIC a b f₀ f_nn := lossIC_nonneg hab f₀ f_nn
  have hbc_nonneg : 0 ≤ lossBC T a b g f_nn := lossBC_nonneg hT a b g f_nn
  have hge_nonneg : 0 ≤ lossGE ε σ T a b f_nn := lossGE_nonneg ε σ hT hab f_nn
  have hpre_nonneg :
      0 ≤ lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε := by
    positivity
  have hpre_le :
      lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε ≤
      Cw * lossTotal w_g w_i w_b ε σ T a b f₀ g f_nn := by
    have hi_le : lossIC a b f₀ f_nn ≤ Cw * (w_i * lossIC a b f₀ f_nn) := by
      calc
        lossIC a b f₀ f_nn = (1 / w_i) * (w_i * lossIC a b f₀ f_nn) := by
          field_simp [hwi.ne']
        _ ≤ Cw * (w_i * lossIC a b f₀ f_nn) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hwi.le hic_nonneg)
    have hb_le : lossBC T a b g f_nn / ε ≤ Cw * (w_b * lossBC T a b g f_nn) := by
      calc
        lossBC T a b g f_nn / ε = (1 / (ε * w_b)) * (w_b * lossBC T a b g f_nn) := by
          field_simp [hε.ne', hwb.ne']
        _ ≤ Cw * (w_b * lossBC T a b g f_nn) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (mul_nonneg hwb.le hbc_nonneg)
    have hg_le : lossGE ε σ T a b f_nn / ε ≤ Cw * (w_g * lossGE ε σ T a b f_nn) := by
      calc
        lossGE ε σ T a b f_nn / ε = (1 / (ε * w_g)) * (w_g * lossGE ε σ T a b f_nn) := by
          field_simp [hε.ne', hwg.ne']
        _ ≤ Cw * (w_g * lossGE ε σ T a b f_nn) :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
            (mul_nonneg hwg.le hge_nonneg)
    have hsum :
        lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε =
        lossIC a b f₀ f_nn + lossBC T a b g f_nn / ε + lossGE ε σ T a b f_nn / ε := by ring
    change lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε ≤
      Cw * (w_g * lossGE ε σ T a b f_nn + w_i * lossIC a b f₀ f_nn +
        w_b * lossBC T a b g f_nn)
    rw [hsum]
    linarith [hi_le, hb_le, hg_le]
  refine linfL2Error_le_of_forall hT fun t ht ↦ ?_
  have hgron := l2ErrorSq_le_gronwall hab hε hσ_cont hσ_bound hf hf_nn t ht
  have hexp_le : Real.exp (lam * t) ≤ Real.exp (lam * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam)
  calc
    l2ErrorSq a b f f_nn t
        ≤ (lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε) *
            Real.exp (lam * t) := hgron
    _ ≤ (lossIC a b f₀ f_nn + (lossBC T a b g f_nn + lossGE ε σ T a b f_nn) / ε) *
          Real.exp (lam * T) :=
      mul_le_mul_of_nonneg_left hexp_le hpre_nonneg
    _ ≤ (Cw * lossTotal w_g w_i w_b ε σ T a b f₀ g f_nn) * Real.exp (lam * T) :=
      mul_le_mul_of_nonneg_right hpre_le (Real.exp_pos _).le
    _ = Cw * Real.exp (lam * T) * lossTotal w_g w_i w_b ε σ T a b f₀ g f_nn := by ring

end EnergyAndGronwall

/-! ### 5. Convergence of Neural Network Approximations -/

section Convergence

/-- Convergence in `L^∞([0, T]; L^2([a, b] × [-1, 1]))` of a sequence of `C^1` approximations
whose total PINN loss tends to zero. -/
theorem tendsto_linfL2Error_zero_of_tendsto_lossTotal
    {w_g w_i w_b ε T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b) (hε : 0 < ε)
    (hwg : 0 < w_g) (hwi : 0 < w_i) (hwb : 0 < w_b)
    {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc a b))
    {f₀ : ℝ → ℝ → ℝ} {g f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsInflowTransportSol ε σ T a b f₀ g f)
    {f_nn : ℕ → ℝ → ℝ → ℝ → ℝ} (hf_nn : ∀ j, C1OnBox T a b (f_nn j))
    (hloss : Tendsto (fun j ↦ lossTotal w_g w_i w_b ε σ T a b f₀ g (f_nn j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ linfL2Error T a b f (f_nn j)) atTop (𝓝 0) := by
  obtain ⟨x₀, _, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hσ.abs
  let M_σ : ℝ := |σ x₀|
  let K : ℝ := max (1 / w_i) (max (1 / (ε * w_b)) (1 / (ε * w_g))) *
    Real.exp (((M_σ ^ 2 + 1) / ε ^ 2 + 1 / ε) * T)
  have hupper : Tendsto
      (fun j ↦ Real.sqrt (K * lossTotal w_g w_i w_b ε σ T a b f₀ g (f_nn j)))
      atTop (𝓝 0) := by
    have hmul : Tendsto
        (fun j ↦ K * lossTotal w_g w_i w_b ε σ T a b f₀ g (f_nn j)) atTop (𝓝 0) := by
      simpa using hloss.const_mul K
    have hsqrt : Tendsto
        (fun j ↦ Real.sqrt (K * lossTotal w_g w_i w_b ε σ T a b f₀ g (f_nn j)))
        atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hmul
    simpa only [Real.sqrt_zero] using hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun j ↦ linfL2Error_nonneg T a b f (f_nn j)) (fun j ↦ ?_)
  exact linfL2Error_le_of_lossTotal hT hab hε hwg hwi hwb hσ
    (fun x hx ↦ hx₀_max hx) hf (hf_nn j)

/-- Pointwise-in-time `L^2([a, b] × [-1, 1])` convergence of a sequence of `C^1` approximations
whose total PINN loss tends to zero. -/
theorem tendsto_l2Error_zero_of_tendsto_lossTotal
    {w_g w_i w_b ε T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b) (hε : 0 < ε)
    (hwg : 0 < w_g) (hwi : 0 < w_i) (hwb : 0 < w_b)
    {σ : ℝ → ℝ} (hσ : ContinuousOn σ (Icc a b))
    {f₀ : ℝ → ℝ → ℝ} {g f : ℝ → ℝ → ℝ → ℝ}
    (hf : IsInflowTransportSol ε σ T a b f₀ g f)
    {f_nn : ℕ → ℝ → ℝ → ℝ → ℝ} (hf_nn : ∀ j, C1OnBox T a b (f_nn j))
    (hloss : Tendsto (fun j ↦ lossTotal w_g w_i w_b ε σ T a b f₀ g (f_nn j)) atTop (𝓝 0)) :
    ∀ t ∈ Icc 0 T, Tendsto (fun j ↦ Real.sqrt (l2ErrorSq a b f (f_nn j) t)) atTop (𝓝 0) := by
  intro t ht
  have hlinf := tendsto_linfL2Error_zero_of_tendsto_lossTotal
    hT hab hε hwg hwi hwb hσ hf hf_nn hloss
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlinf
    (fun _ ↦ Real.sqrt_nonneg _) (fun j ↦ ?_)
  rw [linfL2Error_def]
  exact Real.sqrt_le_sqrt (l2ErrorSq_le_linfL2ErrorSq hab hf.1.1 (hf_nn j) ht)

end Convergence

end Papers.arxiv_2102_12408
