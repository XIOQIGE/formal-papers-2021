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

public import Papers.arxiv_2102_06065.TravelingWave

import PaperLib.Analysis.ODE.DirichletBVP
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2102_06065.LinearODE
import Papers.arxiv_2102_06065.WaveExistence

/-!
# Fast Repulsive Traveling Waves (`thm:fast`)

Formalizes Theorem `thm:fast` of `arXiv:2102.06065`: for any admissible kernel `K` and any
`ε ∈ (0, 1)`, there exists `A_ε > 0` depending only on `K` and `ε` such that every traveling
wave `(c, u)` with `σ > A_ε` and `σ / (-χ) > A_ε` satisfies `c ≥ (1 - ε) |χ| / 2`. Combines
`thm:fast` with `prop:tw` to exhibit repulsive traveling waves of arbitrarily large speed on
`kellerSegelKernel`.

## Main declarations

- `travelingWave_fast_speed_lower`: Theorem `thm:fast`, large-speed lower bound
  `c ≥ (1 - ε) |χ| / 2` in the repulsive regime `σ, σ / (-χ) > A_ε`.
- `exists_fast_travelingWave`: combined existence and sharp two-sided speed bounds
  `(1 - ε) |χ| / 2 ≤ c ≤ 2 √(1 + |χ| / σ) + |χ| / 2` for `σ, σ / (-χ) > A_ε`.
- `kellerSegel_exists_arbitrarily_fast_travelingWave`: concrete repulsive traveling waves of
  arbitrarily large speed `M ≤ c` for `kellerSegelKernel`.

## Source correspondence

- `negative_chemo.tex`: `\label{thm:fast}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_06065

open Filter MeasureTheory Metric Real Set Topology

private lemma exists_last_root_and_monotone {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c γ : ℝ} (hσ : 0 < σ) (hχσ : χ / σ < 1 / 2) {u : ℝ → ℝ}
    (h : IsTravelingWave K χ σ c u) (hγ_pos : 0 < γ) (hγ_lt : γ < monThreshold χ σ) :
    ∃ xγ : ℝ, u xγ = γ ∧ (∀ x ≤ xγ, γ ≤ u x) ∧ (∀ x ≥ xγ, u x ≤ γ) ∧
      AntitoneOn u (Ici xγ) := by
  have hEq := h.equation
  have hγ_lt1 : γ < 1 := hγ_lt.trans_le (monThreshold_le_one hσ hχσ)
  obtain ⟨L₁, hL₁⟩ :=
    (h.tendsto_atBot.eventually (Ioi_mem_nhds hγ_lt1)).exists_forall_of_atBot
  obtain ⟨L₂, hL₂⟩ :=
    (h.tendsto_atTop.eventually (Iio_mem_nhds hγ_pos)).exists_forall_of_atTop
  let S : Set ℝ := {y : ℝ | u y = γ}
  have hS_closed : IsClosed S := isClosed_eq hEq.continuous continuous_const
  have hS_ne : S.Nonempty := by
    let A : ℝ := min L₁ L₂
    have hAB : A ≤ L₂ := min_le_right _ _
    have hmem : γ ∈ Icc (u L₂) (u A) := ⟨(hL₂ L₂ le_rfl).le, (hL₁ A (min_le_left _ _)).le⟩
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc' hAB hEq.continuous.continuousOn hmem
    exact ⟨y, hy⟩
  have hS_bdd : BddAbove S := ⟨L₂, fun y (hy : u y = γ) ↦ by
    by_contra hgt; push Not at hgt
    have := hL₂ y hgt.le; linarith⟩
  let xγ : ℝ := sSup S
  have hxγ : u xγ = γ := hS_closed.csSup_mem hS_ne hS_bdd
  have hle_right : ∀ x ≥ xγ, u x ≤ γ := fun x hx ↦ by
    by_contra hgt; push Not at hgt
    let M : ℝ := max x L₂
    obtain ⟨y, hy, hyγ⟩ := intermediate_value_Icc' (le_max_left x L₂)
      hEq.continuous.continuousOn ⟨(hL₂ M (le_max_right x L₂)).le, hgt.le⟩
    have hy_le : y ≤ xγ := le_csSup hS_bdd hyγ
    rw [show y = x by linarith [hy.1]] at hyγ
    linarith [hgt]
  have hanti : AntitoneOn u (Ici xγ) := antitoneOn_of_deriv_nonpos (convex_Ici xγ)
    hEq.continuous.continuousOn
    (fun t _ ↦ hEq.hasDerivAt t |>.differentiableAt.differentiableWithinAt)
    fun t ht ↦ travelingWave_deriv_nonpos_of_lt hK hσ hχσ h
      ((hle_right t (interior_subset ht)).trans_lt hγ_lt)
  have hge_left : ∀ x ≤ xγ, γ ≤ u x := fun x hx ↦ by
    by_contra hlt; push Not at hlt
    let S' : Set ℝ := {y ∈ Icc x xγ | u y = γ}
    have hS'_closed : IsClosed S' := isClosed_Icc.inter hS_closed
    have hS'_ne : S'.Nonempty := ⟨xγ, ⟨hx, le_rfl⟩, hxγ⟩
    have hS'_bdd : BddBelow S' := ⟨x, fun _ hy ↦ hy.1.1⟩
    let y₁ : ℝ := sInf S'
    have hy₁ : y₁ ∈ S' := hS'_closed.csInf_mem hS'_ne hS'_bdd
    have hxy₁ : x < y₁ := lt_of_le_of_ne hy₁.1.1 fun heq ↦ by
      have := hy₁.2; rw [← heq] at this; linarith
    have hlt_on : ∀ t ∈ Ico x y₁, u t < γ := fun t ht ↦ by
      by_contra hge; push Not at hge
      obtain ⟨z, hz, hzγ⟩ :=
        intermediate_value_Icc ht.1 hEq.continuous.continuousOn ⟨hlt.le, hge⟩
      have hz_mem : z ∈ S' := ⟨⟨hz.1, hz.2.trans (ht.2.le.trans hy₁.1.2)⟩, hzγ⟩
      have := csInf_le hS'_bdd hz_mem
      linarith [hz.2, ht.2]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) hxy₁
      hEq.continuous.continuousOn (fun t _ ↦ hEq.hasDerivAt t)
    have hdu_pos : 0 < deriv u ξ := by
      rw [hslope]; exact div_pos (by linarith [hy₁.2]) (sub_pos.mpr hxy₁)
    have huξ_lt : u ξ < monThreshold χ σ := (hlt_on ξ ⟨hξ.1.le, hξ.2⟩).trans hγ_lt
    linarith [travelingWave_deriv_nonpos_of_lt hK hσ hχσ h huξ_lt]
  exact ⟨xγ, hxγ, hge_left, hle_right, hanti⟩

private lemma integral_react_le_speed_of_travelingWave {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {χ σ c : ℝ} (hσ : 0 < σ) {u : ℝ → ℝ}
    (h : IsTravelingWave K χ σ c u) (hu_le1 : ∀ x, u x ≤ 1) (a b : ℝ) :
    ∫ x in a..b, u x * (1 - u x) ≤ c := by
  have hEq := h.equation
  obtain ⟨_, _, M₂, _, _, _, _, _, _, _, hM₂, _⟩ := travelingWaveEquation_c2_lip_bounds hK hσ hEq
  have hdu_top : Tendsto (deriv u) atTop (𝓝 0) :=
    tendsto_deriv_zero_of_tendsto_atTop hEq.contDiff ⟨M₂, hM₂⟩ h.tendsto_atTop
  have hdu_bot : Tendsto (deriv u) atBot (𝓝 0) :=
    tendsto_deriv_zero_of_tendsto_atBot hEq.contDiff ⟨M₂, hM₂⟩ h.tendsto_atBot
  have hv_top : Tendsto (advection K χ σ u) atTop (𝓝 0) :=
    advection_tendsto_zero_of_tendsto_atTop hK hσ hEq.continuous hEq.bounded h.tendsto_atTop
  have hv_bot : Tendsto (advection K χ σ u) atBot (𝓝 0) :=
    advection_tendsto_zero_of_tendsto_atBot hK hσ hEq.continuous hEq.bounded h.tendsto_atBot
  have hF_top : Tendsto (fun x ↦ -c * u x + advection K χ σ u x * u x - deriv u x)
      atTop (𝓝 0) := by
    simpa using ((h.tendsto_atTop.const_mul (-c)).add (hv_top.mul h.tendsto_atTop)).sub hdu_top
  have hF_bot : Tendsto (fun x ↦ -c * u x + advection K χ σ u x * u x - deriv u x)
      atBot (𝓝 (-c)) := by
    simpa using ((h.tendsto_atBot.const_mul (-c)).add (hv_bot.mul h.tendsto_atBot)).sub hdu_bot
  have hcg : Continuous fun y ↦ u y * (1 - u y) :=
    hEq.continuous.mul (continuous_const.sub hEq.continuous)
  have hgnn : ∀ y, 0 ≤ u y * (1 - u y) := fun y ↦ mul_nonneg (hEq.nonneg y) (by linarith [hu_le1 y])
  have hftc : ∀ A B : ℝ, ∫ y in A..B, u y * (1 - u y) =
      (-c * u B + advection K χ σ u B * u B - deriv u B) -
      (-c * u A + advection K χ σ u A * u A - deriv u A) := fun A B ↦ by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z ↦ -c * u z + advection K χ σ u z * u z - deriv u z)
      (f' := fun y ↦ u y * (1 - u y)) (fun y _ ↦ ?_) (hcg.intervalIntegrable A B)
    have h1 := (((hEq.hasDerivAt y).const_mul (-c)).fun_add
      ((hasDerivAt_advection hK (χ := χ) hσ hEq.continuous hEq.bounded y).fun_mul
        (hEq.hasDerivAt y))).fun_sub (hEq.hasDerivAt_deriv y)
    convert h1 using 1; linarith [hEq.ode_expanded hK hσ y]
  have hlim : Tendsto (fun R : ℝ ↦ ∫ y in (-R)..R, u y * (1 - u y)) atTop (𝓝 c) := by
    have hsub := hF_top.sub (hF_bot.comp tendsto_neg_atTop_atBot)
    rw [zero_sub, neg_neg] at hsub
    exact hsub.congr fun R ↦ (hftc (-R) R).symm
  have hbd : ∀ R : ℝ, max (-a) b ≤ R → ∫ y in a..b, u y * (1 - u y) ≤
      ∫ y in (-R)..R, u y * (1 - u y) := fun R hR ↦ by
    have haR : -R ≤ a := by linarith [le_max_left (-a) b]
    have hbR : b ≤ R := (le_max_right (-a) b).trans hR
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcg.intervalIntegrable (-R) a) (hcg.intervalIntegrable a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcg.intervalIntegrable (-R) b) (hcg.intervalIntegrable b R)
    have h01 : 0 ≤ ∫ y in (-R)..a, u y * (1 - u y) :=
      intervalIntegral.integral_nonneg (μ := volume) haR fun y _ ↦ hgnn y
    have h02 : 0 ≤ ∫ y in b..R, u y * (1 - u y) :=
      intervalIntegral.integral_nonneg (μ := volume) hbR fun y _ ↦ hgnn y
    linarith
  exact ge_of_tendsto hlim ((eventually_ge_atTop (max (-a) b)).mono hbd)

private lemma fast_sine_subsolution_touch {u : ℝ → ℝ} {L₀ W : ℝ} {B_v : ℝ → ℝ} {B_q : ℝ}
    (hW : 0 < W) (hu_cont : ContinuousOn u (Icc L₀ (L₀ + W)))
    (hu_diff : ∀ x ∈ Ioo L₀ (L₀ + W),
      HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x)
    (hu_pos : ∀ x ∈ Icc L₀ (L₀ + W), 0 < u x)
    (hdu_np : ∀ x₀ ∈ Ioo L₀ (L₀ + W), deriv u x₀ ≤ 0)
    (hv_ge : ∀ x₀ ∈ Ioo L₀ (L₀ + W), 0 ≤ B_v x₀)
    (hpoint : ∀ x₀ ∈ Ioo L₀ (L₀ + W),
      deriv (deriv u) x₀ + (-B_v x₀) * deriv u x₀ + B_q * u x₀ ≤ 0) :
    B_q - Real.pi ^ 2 / W ^ 2 ≤ 0 := by
  let α : ℝ → ℝ := fun x ↦ Real.pi * (x - L₀) / W
  let g : ℝ → ℝ := fun x ↦ Real.sin (α x)
  let ω : ℝ := Real.pi / W
  have hα_d : ∀ x, HasDerivAt α ω x := fun x ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - L₀) 1 x := by
      simpa using (hasDerivAt_id x).sub_const L₀
    convert (h1.const_mul Real.pi).div_const W using 1; dsimp [ω]; ring
  have hg_d1 : ∀ x, HasDerivAt g (ω * Real.cos (α x)) x := fun x ↦ by
    simpa [g, Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (α x)).comp x (hα_d x)
  have hg_d2 : ∀ x, HasDerivAt (fun s ↦ ω * Real.cos (α s)) (-(ω ^ 2 * g x)) x := fun x ↦ by
    have h1 := ((Real.hasDerivAt_cos (α x)).comp x (hα_d x)).const_mul ω
    exact h1.congr_deriv (by dsimp [g]; ring)
  have hg_pos : ∀ x ∈ Ioo L₀ (L₀ + W), 0 < g x := fun x hx ↦
    Real.sin_pos_of_pos_of_lt_pi
      (by dsimp [α]; exact div_pos (mul_pos Real.pi_pos (by linarith [hx.1])) hW)
      (by
        dsimp [α]; rw [div_lt_iff₀ hW]
        exact mul_lt_mul_of_pos_left (by linarith [hx.2]) Real.pi_pos)
  have hgL : g L₀ = 0 := by simp [g, α]
  have hgR : g (L₀ + W) = 0 := by
    have hαR : α (L₀ + W) = Real.pi := by
      dsimp [α]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hW.ne']
    simp [g, hαR]
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨L₀ + W / 2, by linarith, by linarith⟩
    (((Real.continuous_sin.comp (by fun_prop : Continuous α)).continuousOn).div hu_cont
      fun x hx ↦ (hu_pos x hx).ne')
  have hr₀_pos : 0 < g x₀ / u x₀ := lt_of_lt_of_le
    (div_pos (hg_pos (L₀ + W / 2) ⟨by linarith, by linarith⟩)
      (hu_pos (L₀ + W / 2) ⟨by linarith, by linarith⟩))
    (hmax ⟨by linarith, by linarith⟩)
  have hx₀_oo : x₀ ∈ Ioo L₀ (L₀ + W) :=
    ⟨lt_of_le_of_ne hx₀.1 fun h ↦ by simp [← h, hgL] at hr₀_pos,
     lt_of_le_of_ne hx₀.2 fun h ↦ by simp [h, hgR] at hr₀_pos⟩
  let A₀ : ℝ := (g x₀ / u x₀)⁻¹; have hA₀_pos : 0 < A₀ := inv_pos.mpr hr₀_pos
  have hw_le : ∀ x ∈ Icc L₀ (L₀ + W), A₀ * g x ≤ u x := fun x hx ↦ by
    calc A₀ * g x ≤ A₀ * ((g x₀ / u x₀) * u x) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ (hu_pos x hx)).mp (hmax hx)) hA₀_pos.le
      _ = (A₀ * (g x₀ / u x₀)) * u x := by ring
      _ = u x := by rw [show A₀ * (g x₀ / u x₀) = 1 from inv_mul_cancel₀ hr₀_pos.ne', one_mul]
  have hw_eq : A₀ * g x₀ = u x₀ := by
    dsimp [A₀]; field_simp [(hu_pos x₀ (Ioo_subset_Icc_self hx₀_oo)).ne', (hg_pos x₀ hx₀_oo).ne']
  have hloc := ODE.deriv_eq_zero_and_deriv2_nonneg_of_isLocalMin
    (eventually_of_mem (Icc_mem_nhds hx₀_oo.1 hx₀_oo.2) fun t ht ↦ by
      simp [hw_eq, sub_nonneg.mpr (hw_le t ht)])
    (eventually_of_mem (isOpen_Ioo.mem_nhds hx₀_oo) fun t ht ↦
      (hu_diff t ht).1.fun_sub ((hg_d1 t).const_mul A₀))
    ((hu_diff x₀ hx₀_oo).2.fun_sub ((hg_d2 x₀).const_mul A₀))
  have hineq := hpoint x₀ hx₀_oo
  have hbv : 0 ≤ (-B_v x₀) * deriv u x₀ :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hv_ge x₀ hx₀_oo)) (hdu_np x₀ hx₀_oo)
  have hddg : A₀ * (-(ω ^ 2 * g x₀)) ≤ deriv (deriv u) x₀ := by linarith [hloc.2]
  have hcomb : (B_q - Real.pi ^ 2 / W ^ 2) * u x₀ =
      A₀ * (-(ω ^ 2 * g x₀)) + B_q * u x₀ := by
    rw [← hw_eq]; dsimp [ω]; ring
  exact nonpos_of_mul_nonpos_left (by linarith) (hu_pos x₀ (Ioo_subset_Icc_self hx₀_oo))

/-- **Fast traveling waves (`thm:fast`)**: for any admissible kernel `K` and any `ε ∈ (0, 1)`,
there exists `A_ε > 0` depending only on `K` and `ε` such that every traveling wave `(c, u)` with
`σ > A_ε` and `σ / (-χ) > A_ε` satisfies `c ≥ (1 - ε) |χ| / 2`. -/
theorem travelingWave_fast_speed_lower {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ A_ε > 0, ∀ {χ σ c : ℝ} {u : ℝ → ℝ},
      A_ε < σ → A_ε < σ / (-χ) →
      IsTravelingWave K χ σ c u → (1 - ε) * (|χ| / 2) ≤ c := by
  let ε' : ℝ := min ε (1 / 12)
  have hε'_pos : 0 < ε' := lt_min hε.1 (by norm_num)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le12 : ε' ≤ 1 / 12 := min_le_right _ _
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (hK.continuous_kernelAntideriv.continuousAt (x := 0)) (ε' / 8) (by positivity)
  let R : ℝ := min 1 (δ / 4)
  have hR_pos : 0 < R := lt_min zero_lt_one (by positivity)
  have hR_le1 : R ≤ 1 := min_le_left _ _
  have hKR : (1 - ε' / 4) / 2 < kernelAntideriv K (2 * R) := by
    have hdist : dist (2 * R) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith [min_le_right (1 : ℝ) (δ / 4)]
    have h1 := hδ hdist
    rw [Real.dist_eq, hK.kernelAntideriv_zero] at h1
    linarith [(abs_lt.mp h1).1]
  let A_ε : ℝ := max 4 (2 / (R * ε'))
  have hA_pos : 0 < A_ε := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨A_ε, hA_pos, fun {χ σ c u} hσ_big hσχ_big htw ↦ ?_⟩
  have hσ_gt4 : 4 < σ := (le_max_left _ _).trans_lt hσ_big
  have hσ_pos : 0 < σ := by linarith
  have hnegχ_pos : 0 < -χ := by
    by_contra hle; push Not at hle
    have hdiv : σ / (-χ) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hσ_pos.le hle
    linarith
  have hχ_neg : χ < 0 := by linarith
  have hχσ_lt : χ / σ < 1 / 2 := (div_neg_of_neg_of_pos hχ_neg hσ_pos).trans (by norm_num)
  have h_absχ : |χ| = -χ := abs_of_neg hχ_neg
  have hRσ_gt : 1 / ε' < R * σ := by
    have h1 : 2 / (R * ε') < σ := (le_max_right _ _).trans_lt hσ_big
    have h2 : 1 / (R * ε') < σ := lt_of_le_of_lt (by
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)) h1
    rw [div_lt_iff₀ (by positivity)] at h2
    rw [div_lt_iff₀ hε'_pos]; linarith
  have h1_Rσ : 1 / (R * σ) < ε' := by
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hε'_pos] at hRσ_gt; linarith
  let θ : ℝ := |χ| / (2 * R)
  have hθ_pos : 0 < θ := by dsimp [θ]; rw [h_absχ]; positivity
  have hθ_σ : θ / σ < ε' / 4 := by
    have h1 : 2 / (R * ε') < σ / (-χ) := (le_max_right _ _).trans_lt hσχ_big
    rw [div_lt_div_iff₀ (by positivity) hnegχ_pos] at h1
    have h2 : 2 * (-χ) < R * ε' * σ := by linarith
    dsimp [θ]; rw [h_absχ, div_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hχ_σ : |χ| / σ < R * ε' / 2 := by
    dsimp [θ] at hθ_σ
    have h1 : |χ| / σ = (2 * R) * (|χ| / (2 * R) / σ) := by field_simp [hR_pos.ne', hσ_pos.ne']
    rw [h1]
    exact (mul_lt_mul_of_pos_left hθ_σ (by positivity)).trans_eq (by ring)
  have h_one_sub_lt : 1 - θ / σ < monThreshold χ σ := by
    rw [monThreshold_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hχ_neg.le hnot]
    let t : ℝ := (-χ) / (2 * σ)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have h1t_pos : 0 < 1 - χ / (2 * σ) := by
      have : 1 - χ / (2 * σ) = 1 + t := by dsimp [t]; ring
      linarith
    have hle_t : t ≤ θ / σ := by
      have : t = (-χ) / (2 * 1 * σ) := by dsimp [t]; ring
      have hθ_eq : θ / σ = (-χ) / (2 * R * σ) := by dsimp [θ]; rw [h_absχ]; ring
      rw [this, hθ_eq]
      exact div_le_div_of_nonneg_left hnegχ_pos.le (by positivity) (by nlinarith)
    have hmul : (1 - θ / σ) * (1 - χ / (2 * σ)) < 1 := by
      have h1 : (1 - θ / σ) * (1 - χ / (2 * σ)) ≤ (1 - t) * (1 + t) := by
        rw [show 1 - χ / (2 * σ) = 1 + t by dsimp [t]; ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : (1 - t) * (1 + t) = 1 - t ^ 2 := by ring
      have hsq : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      linarith
    rw [← one_div]
    exact (lt_div_iff₀ h1t_pos).mpr hmul
  have hγ₁_pos : 0 < 1 - θ / σ := by linarith
  have hγ₂_pos : 0 < θ / σ := div_pos hθ_pos hσ_pos
  have hγ₂_lt1 : θ / σ < 1 - θ / σ := by linarith
  have hγ₂_mon : θ / σ < monThreshold χ σ := hγ₂_lt1.trans h_one_sub_lt
  obtain ⟨x₁, hx₁_eq, hx₁_left, hx₁_right, hanti₁⟩ :=
    exists_last_root_and_monotone hK hσ_pos hχσ_lt htw hγ₁_pos h_one_sub_lt
  obtain ⟨x₂, hx₂_eq, hx₂_left, hx₂_right, hanti₂⟩ :=
    exists_last_root_and_monotone hK hσ_pos hχσ_lt htw hγ₂_pos hγ₂_mon
  have hx₁₂ : x₁ < x₂ := by
    by_contra hle; push Not at hle
    have := hx₁_left x₂ hle; linarith
  have hEq := htw.equation
  have hu_le1 : ∀ x, u x ≤ 1 := fun x ↦ by
    have hinv : (1 - χ / σ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [div_nonpos_of_nonpos_of_nonneg hχ_neg.le hσ_pos.le])
    simpa [max_eq_left hinv] using travelingWave_upper_bound hK hσ_pos hχσ_lt hEq x
  by_contra hc_lt; push Not at hc_lt
  have hc_lt' : c < (1 - ε') * (|χ| / 2) := by
    have hle : (1 - ε) * (|χ| / 2) ≤ (1 - ε') * (|χ| / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [hc_lt]
  by_cases hcase : R * σ < x₂ - x₁
  · have hreact_le := integral_react_le_speed_of_travelingWave hK hσ_pos htw hu_le1 x₁ x₂
    have hpt_on : ∀ x ∈ Icc x₁ x₂, (θ / σ) * (1 - θ / σ) ≤ u x * (1 - u x) := fun x hx ↦ by
      have hlo : θ / σ ≤ u x := hx₂_left x hx.2
      have hhi : u x ≤ 1 - θ / σ := hx₁_right x hx.1
      nlinarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hx₁₂.le
      intervalIntegrable_const
      (show IntervalIntegrable (fun x ↦ u x * (1 - u x)) volume x₁ x₂ from
        (hEq.continuous.mul (continuous_const.sub hEq.continuous)).intervalIntegrable _ _)
      hpt_on
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hlower1 : (1 - ε' / 4) * (|χ| / 2) ≤ (x₂ - x₁) * ((θ / σ) * (1 - θ / σ)) := by
      have h1 : (1 - ε' / 4) * (R * σ * (θ / σ)) ≤ (x₂ - x₁) * ((θ / σ) * (1 - θ / σ)) := by
        have hpos1 : 0 ≤ (1 - ε' / 4) * (θ / σ) := mul_nonneg (by linarith) hγ₂_pos.le
        have hmul : (R * σ) * ((1 - ε' / 4) * (θ / σ)) ≤
            (x₂ - x₁) * ((θ / σ) * (1 - θ / σ)) :=
          mul_le_mul hcase.le (by nlinarith [hθ_σ]) hpos1 (sub_nonneg.mpr hx₁₂.le)
        linarith [show (1 - ε' / 4) * (R * σ * (θ / σ)) =
          (R * σ) * ((1 - ε' / 4) * (θ / σ)) by ring]
      have h2 : R * σ * (θ / σ) = |χ| / 2 := by
        dsimp [θ]; field_simp [hR_pos.ne', hσ_pos.ne']
      rwa [h2] at h1
    have hlt_c : (1 - ε') * (|χ| / 2) ≤ (1 - ε' / 4) * (|χ| / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · push Not at hcase
    have hu_sym_diff_nn : ∀ x ∈ Icc x₂ (x₂ + R * σ), ∀ y > 0, 0 ≤ u (x - y) - u (x + y) := by
      intro x hx y hy
      by_cases h1 : x - y ≤ x₂
      · linarith [hx₂_left (x - y) h1, hx₂_right (x + y) (by linarith [hx.1, hy])]
      · push Not at h1
        have hmem2 : x + y ∈ Ici x₂ := show x₂ ≤ x + y by linarith [hx.1, hy]
        exact sub_nonneg.mpr (hanti₂ h1.le hmem2 (by linarith [hy]))
    have hv_ge_c : ∀ x ∈ Icc x₂ (x₂ + R * σ), c ≤ advection K χ σ u x := fun x hx ↦ by
      have hKint := integrable_scaledKernel hK hσ_pos
      have hm : ∃ M, ∀ z, |u z| ≤ M :=
        ⟨1, fun z ↦ by rw [abs_of_nonneg (hEq.nonneg z)]; exact hu_le1 z⟩
      rw [advection_eq_integral_Ioi hK hσ_pos hEq.continuous hm x]
      have hint_diff : IntegrableOn
          (fun y ↦ scaledKernel K σ y * (u (x - y) - u (x + y))) (Ioi 0) volume :=
        (hKint.abs.integrableOn.mul_const 2).mono'
          (hKint.aestronglyMeasurable.restrict.mul
            ((hEq.continuous.comp (continuous_const.sub continuous_id)).sub
              (hEq.continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
          (ae_of_all _ fun y ↦ by
            change |scaledKernel K σ y * (u (x - y) - u (x + y))| ≤ |scaledKernel K σ y| * 2
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_le.mpr
              ⟨by linarith [hEq.nonneg (x - y), hu_le1 (x + y)],
               by linarith [hEq.nonneg (x + y), hu_le1 (x - y)]⟩) (abs_nonneg _))
      have hint_full : IntegrableOn
          (fun y ↦ χ * (scaledKernel K σ y * (u (x - y) - u (x + y)))) (Ioi 0) volume :=
        hint_diff.const_mul χ
      have htail_ge : |χ| * (1 - 2 * θ / σ) * kernelAntideriv K (2 * R) ≤
          ∫ y in Ioi (2 * R * σ), χ * (scaledKernel K σ y * (u (x - y) - u (x + y))) := by
        have hlhs : ∫ y in Ioi (2 * R * σ), |χ| * (1 - 2 * θ / σ) * |scaledKernel K σ y| =
            |χ| * (1 - 2 * θ / σ) * kernelAntideriv K (2 * R) := by
          rw [integral_const_mul]
          have hEq' := integral_abs_scaledKernel_Ioi_mul hK hσ_pos (x := 2 * R) (by positivity)
          rw [hEq']
        rw [← hlhs]
        refine setIntegral_mono_on
          ((hKint.abs.integrableOn.mono_set (Set.Ioi_subset_Ioi (by positivity))).const_mul _)
          (hint_full.mono_set (Set.Ioi_subset_Ioi (by positivity))) measurableSet_Ioi fun y hy ↦ ?_
        have hy_gt : 2 * R * σ < y := Set.mem_Ioi.mp hy
        have hK_np : scaledKernel K σ y ≤ 0 :=
          scaledKernel_nonpos_of_pos hK hσ_pos (by linarith [hy_gt, hR_pos, hσ_pos])
        have hprod_eq : χ * scaledKernel K σ y = |χ| * |scaledKernel K σ y| := by
          rw [h_absχ, abs_of_nonpos hK_np]; ring
        have hu_diff : 1 - 2 * θ / σ ≤ u (x - y) - u (x + y) := by
          have hleft : 1 - θ / σ ≤ u (x - y) := hx₁_left (x - y) (by linarith [hx.2, hcase, hy_gt])
          have hright : u (x + y) ≤ θ / σ :=
            hx₂_right (x + y) (by linarith [hx.1, hy_gt, hR_pos, hσ_pos])
          rw [show 1 - 2 * θ / σ = (1 - θ / σ) - θ / σ by ring]
          linarith
        calc |χ| * (1 - 2 * θ / σ) * |scaledKernel K σ y|
            = (|χ| * |scaledKernel K σ y|) * (1 - 2 * θ / σ) := by ring
          _ ≤ (|χ| * |scaledKernel K σ y|) * (u (x - y) - u (x + y)) :=
              mul_le_mul_of_nonneg_left hu_diff (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = χ * (scaledKernel K σ y * (u (x - y) - u (x + y))) := by rw [← hprod_eq]; ring
      have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := 2 * R * σ))
        measurableSet_Ioi (hint_full.mono_set Set.Ioc_subset_Ioi_self)
        (hint_full.mono_set (Set.Ioi_subset_Ioi (by positivity)))
      rw [Set.Ioc_union_Ioi_eq_Ioi (by positivity)] at hsplit
      have hnear_nn : 0 ≤ ∫ y in Ioc 0 (2 * R * σ),
          χ * (scaledKernel K σ y * (u (x - y) - u (x + y))) := by
        refine setIntegral_nonneg measurableSet_Ioc fun y hy ↦ ?_
        have hK_np : scaledKernel K σ y ≤ 0 := scaledKernel_nonpos_of_pos hK hσ_pos hy.1
        have h1 : 0 ≤ χ * scaledKernel K σ y := mul_nonneg_of_nonpos_of_nonpos hχ_neg.le hK_np
        have h2 : 0 ≤ u (x - y) - u (x + y) := hu_sym_diff_nn x hx y hy.1
        calc 0 ≤ (χ * scaledKernel K σ y) * (u (x - y) - u (x + y)) := mul_nonneg h1 h2
          _ = χ * (scaledKernel K σ y * (u (x - y) - u (x + y))) := by ring
      have hprod_ge : (1 - ε') * (|χ| / 2) ≤
          |χ| * (1 - 2 * θ / σ) * kernelAntideriv K (2 * R) := by
        have h12θ : 1 - ε' / 2 ≤ 1 - 2 * θ / σ := by
          rw [show 2 * θ / σ = 2 * (θ / σ) by ring]; linarith only [hθ_σ]
        have h1 : (1 - ε' / 2) * ((1 - ε' / 4) / 2) ≤
            (1 - 2 * θ / σ) * kernelAntideriv K (2 * R) :=
          mul_le_mul h12θ hKR.le (by linarith only [hε'_pos, hε'_le12])
            (by linarith only [h12θ, hε'_le12])
        have h2 : (1 - ε') / 2 ≤ (1 - ε' / 2) * ((1 - ε' / 4) / 2) := by
          have hsq : 0 ≤ ε' ^ 2 / 8 := by positivity
          rw [show (1 - ε' / 2) * ((1 - ε' / 4) / 2) =
            (1 - ε' * 3 / 4 + ε' ^ 2 / 8) / 2 by ring]
          linarith only [hε'_pos, hsq]
        have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (abs_nonneg χ)
        linarith only [h3]
      rw [integral_const_mul] at hsplit
      linarith only [hsplit, hnear_nn, htail_ge, hprod_ge, hc_lt']
    have hmain := fast_sine_subsolution_touch (u := u) (L₀ := x₂) (W := R * σ)
      (B_v := fun x ↦ advection K χ σ u x - c)
      (B_q := 1 - θ / σ - |χ| * θ / σ ^ 2)
      (mul_pos hR_pos hσ_pos)
      hEq.continuous.continuousOn
      (fun x _ ↦ ⟨hEq.hasDerivAt x, hEq.hasDerivAt_deriv x⟩)
      (fun x _ ↦ hEq.pos x)
      (fun x₀ hx₀ ↦ travelingWave_deriv_nonpos_of_lt hK hσ_pos hχσ_lt htw
        ((hx₂_right x₀ hx₀.1.le).trans_lt hγ₂_mon))
      (fun x₀ hx₀ ↦ by linarith only [hv_ge_c x₀ (Ioo_subset_Icc_self hx₀)])
      (fun x₀ hx₀ ↦ ?_)
    · have hpiR : Real.pi ^ 2 / (R * σ) ^ 2 < Real.pi ^ 2 * ε' ^ 2 := by
        rw [show Real.pi ^ 2 / (R * σ) ^ 2 = Real.pi ^ 2 * (1 / (R * σ)) ^ 2 by ring]
        have h1 := sq_lt_sq'
          (by linarith only [hε'_pos, show 0 < 1 / (R * σ) by positivity]) h1_Rσ
        exact mul_lt_mul_of_pos_left h1 (sq_pos_of_pos Real.pi_pos)
      have hchi_t : |χ| * θ / σ ^ 2 < R * ε' ^ 2 / 8 := by
        have h1 : |χ| * θ / σ ^ 2 = (|χ| / σ) * (θ / σ) := by ring
        rw [h1]
        exact (mul_lt_mul' hχ_σ.le hθ_σ (by positivity) (by positivity)).trans_eq (by ring)
      have hpi2 : Real.pi ^ 2 < 16 := by
        calc Real.pi ^ 2 = Real.pi * Real.pi := sq _
          _ < 4 * 4 := mul_lt_mul' Real.pi_lt_four.le Real.pi_lt_four Real.pi_pos.le (by norm_num)
          _ = 16 := by norm_num
      have he2 : ε' ^ 2 ≤ 1 / 144 := by
        calc ε' ^ 2 = ε' * ε' := sq _
          _ ≤ (1 / 12) * (1 / 12) := mul_le_mul hε'_le12 hε'_le12 hε'_pos.le (by norm_num)
          _ = 1 / 144 := by norm_num
      have hchi_t' : |χ| * θ / σ ^ 2 < 1 / 1152 := by
        have hRe2 : R * ε' ^ 2 ≤ 1 * (1 / 144) :=
          mul_le_mul hR_le1 he2 (sq_nonneg _) zero_le_one
        linarith only [hchi_t, hRe2]
      have hpiR' : Real.pi ^ 2 / (R * σ) ^ 2 < 1 / 9 := by
        have hpe2 : Real.pi ^ 2 * ε' ^ 2 ≤ 16 * (1 / 144) :=
          mul_le_mul hpi2.le he2 (sq_nonneg _) (by norm_num)
        linarith only [hpiR, hpe2]
      have hθ_ub : θ / σ < 1 / 48 := by linarith only [hθ_σ, hε'_le12]
      linarith only [hmain, hchi_t', hpiR', hθ_ub]
    · have hode := hEq.ode_linear_form hK hσ_pos x₀
      have hux₀_le : u x₀ ≤ θ / σ := hx₂_right x₀ hx₀.1.le
      have h_v_x : -advectionDeriv K χ σ u x₀ ≥ -(|χ| * θ / σ ^ 2) := by
        have _ : IsFiniteMeasure (kernelMeasure K σ) := isFiniteMeasure_kernelMeasure hK hσ_pos
        rw [advectionDeriv_apply]
        have hInt_nn : 0 ≤ ∫ y in Ioi 0, (u (x₀ - y) + u (x₀ + y)) ∂(kernelMeasure K σ) :=
          setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ add_nonneg (hEq.nonneg _) (hEq.nonneg _)
        have h1 : 0 ≤ (-χ) * ∫ y in Ioi 0, (u (x₀ - y) + u (x₀ + y)) ∂(kernelMeasure K σ) :=
          mul_nonneg hnegχ_pos.le hInt_nn
        have h2 : (-χ) / σ * u x₀ ≤ (-χ) / σ * (θ / σ) :=
          mul_le_mul_of_nonneg_left hux₀_le (div_nonneg hnegχ_pos.le hσ_pos.le)
        have h3 : -(|χ| * θ / σ ^ 2) = -((-χ) / σ * (θ / σ)) := by rw [h_absχ]; ring
        have h4 : -(-(χ / σ) * u x₀ +
              χ * ∫ y in Ioi 0, (u (x₀ - y) + u (x₀ + y)) ∂(kernelMeasure K σ)) =
            -((-χ) / σ * u x₀) +
              (-χ) * ∫ y in Ioi 0, (u (x₀ - y) + u (x₀ + y)) ∂(kernelMeasure K σ) := by ring
        linarith only [h1, h2, h3, h4]
      have hcoef_le : 1 - θ / σ - |χ| * θ / σ ^ 2 ≤ 1 - u x₀ - advectionDeriv K χ σ u x₀ := by
        linarith only [hux₀_le, h_v_x]
      have hmul1 := mul_le_mul_of_nonneg_right hcoef_le (hEq.nonneg x₀)
      linarith only [hode, hmul1]

/-- **Existence and sharp speed bounds in the fast repulsive regime (`thm:fast` + `prop:tw`)**:
for any admissible kernel `K` and `ε ∈ (0, 1)`, there exists `A_ε > 0` such that whenever
`A_ε < σ` and `A_ε < σ / (-χ)`, a traveling wave `(c, u)` exists and satisfies both
`(1 - ε) (|χ| / 2) ≤ c` and `c ≤ 2 √(1 + |χ| / σ) + |χ| / 2`. -/
theorem exists_fast_travelingWave {K : ℝ → ℝ} (hK : IsAdmissibleKernel K)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ A_ε > 0, ∀ {χ σ : ℝ},
      A_ε < σ → A_ε < σ / (-χ) →
      ∃ c : ℝ, ∃ u : ℝ → ℝ,
        standingParamBounds χ σ ∧
          IsTravelingWave K χ σ c u ∧
          (1 - ε) * (|χ| / 2) ≤ c ∧
          c ≤ 2 * Real.sqrt (1 + |χ| / σ) + |χ| / 2 := by
  obtain ⟨A_ε, hA_pos, hfast⟩ := travelingWave_fast_speed_lower hK hε
  refine ⟨A_ε, hA_pos, fun {χ σ} hσ_big hσχ_big ↦ ?_⟩
  have hσ_pos : 0 < σ := hA_pos.trans hσ_big
  have hnegχ_pos : 0 < -χ := by
    by_contra hle; push Not at hle
    linarith [div_nonpos_of_nonneg_of_nonpos hσ_pos.le hle, hA_pos.trans hσχ_big]
  have hχ_lt : χ < 1 / 2 := by linarith
  have hχσ_lt : χ / σ < 1 / 2 :=
    (div_neg_of_neg_of_pos (by linarith : χ < 0) hσ_pos).trans (by norm_num)
  obtain ⟨c, u, htw, hc_hi, _⟩ := exists_travelingWave_of_slab hK hσ_pos hχ_lt hχσ_lt
  exact ⟨c, u, ⟨hσ_pos, hχ_lt, hχσ_lt⟩, htw, hfast hσ_big hσχ_big htw, hc_hi⟩

/-- Concrete intended-domain instantiation of `thm:fast` (`exists_fast_travelingWave`) on the
Keller--Segel exponential kernel `kellerSegelKernel`, exhibiting repulsive traveling waves of
arbitrarily large speed `M ≤ c` under all standing assumptions. -/
theorem kellerSegel_exists_arbitrarily_fast_travelingWave (M : ℝ) :
    ∃ χ σ c : ℝ, ∃ u : ℝ → ℝ,
      standingParamBounds χ σ ∧ χ < 0 ∧
        IsTravelingWave kellerSegelKernel χ σ c u ∧ M ≤ c := by
  obtain ⟨A, hA_pos, hex⟩ :=
    exists_fast_travelingWave isAdmissibleKernel_kellerSegelKernel
      (ε := 1 / 2) ⟨by norm_num, by norm_num⟩
  let B : ℝ := max M 1
  have hB_ge1 : 1 ≤ B := le_max_right M 1
  have hB_geM : M ≤ B := le_max_left M 1
  let χ : ℝ := -(4 * B)
  have hnegχ : -χ = 4 * B := by dsimp [χ]; ring
  have hnegχ_ge4 : 4 ≤ -χ := by linarith
  let σ : ℝ := (A + 1) * (-χ)
  have hσ_gt : A < σ := by
    dsimp [σ]
    nlinarith
  have hσχ_gt : A < σ / (-χ) := by
    dsimp [σ]
    rw [mul_div_cancel_right₀ _ (by linarith)]
    linarith
  obtain ⟨c, u, hparam, htw, hc_lo, _⟩ := hex hσ_gt hσχ_gt
  have hχ_neg : χ < 0 := by linarith
  have habs : |χ| = 4 * B := by rw [abs_of_neg hχ_neg, hnegχ]
  refine ⟨χ, σ, c, u, hparam, hχ_neg, htw, ?_⟩
  rw [habs] at hc_lo
  linarith

end Papers.arxiv_2102_06065
