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

public import Papers.arxiv_2111_04583.CornerCompatibility

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Short-Time Reflected-Wave Volterra Solver and Linear Maxwell Stability

This module constructs the short-time reflected-wave $C^1$ Volterra solver for the coupled
angular-magnetic Maxwell subsystem under corner compatibility, combines it with the radial
electric field solver for the full linear axisymmetric Maxwell initial-boundary value problem, and
establishes quantitative $C^0$ source-stability bounds and short-time uniqueness for Jang, Strain,
and Wong (`arXiv:2111.04583`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».exists_uniform_limit_of_le_geometric`,
  `Papers.«arxiv-2111.04583».hasDerivWithinAt_of_uniform_limit`:
  uniform geometric Cauchy convergence and $C^1$ limit differentiation helpers on compact sets.
- `Papers.«arxiv-2111.04583».exists_linear_maxwell_solution`,
  `Papers.«arxiv-2111.04583».exists_linear_maxwell_ibvp_solution`:
  short-time reflected-wave $C^1$ Volterra solver under `HasCornerCompatibility`.
- `Papers.«arxiv-2111.04583».radialElectric_eq_linearRadialElectric`,
  `Papers.«arxiv-2111.04583».abs_sub_radialElectric_of_linear_maxwell_le`,
  `Papers.«arxiv-2111.04583».abs_sub_angular_magnetic_of_linear_maxwell_le`,
  `Papers.«arxiv-2111.04583».linear_maxwell_unique_on_short_time`:
  characteristic representation, quantitative $C^0$ source-stability bounds, and uniqueness.

## Source correspondence

- `\label{transport}`, `\label{P+}`, `\label{P-}`, `\label{Pplus lemma}`, `\label{sec:global}` in
  `mainNoColors.tex`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function MeasureTheory Metric Real Set Topology intervalIntegral
open scoped ContDiff

/-! ### 1. Geometric uniform convergence and reflected boundary traces -/

/-- Uniform limit and tail error bound for a sequence of continuous functions on $K$ with
geometric step differences $|u_n - u_{n+1}| \le C r^n$ ($0 \le r < 1$). -/
theorem exists_uniform_limit_of_le_geometric {K : Set (ℝ × ℝ)}
    {u : ℕ → ℝ → ℝ → ℝ} {C r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hu_cont : ∀ n, ContinuousOn (fun q : ℝ × ℝ ↦ u n q.1 q.2) K)
    (hu_step : ∀ n, ∀ q ∈ K, |u n q.1 q.2 - u (n + 1) q.1 q.2| ≤ C * r ^ n) :
    ∃ U : ℝ → ℝ → ℝ, ContinuousOn (fun q : ℝ × ℝ ↦ U q.1 q.2) K ∧
      (∀ t s, (t, s) ∈ K → Tendsto (fun n ↦ u n t s) atTop (𝓝 (U t s))) ∧
      ∀ n, ∀ q ∈ K, |u n q.1 q.2 - U q.1 q.2| ≤ C * r ^ n / (1 - r) := by
  classical
  have hex : ∀ t s, (t, s) ∈ K → ∃ l, Tendsto (fun n ↦ u n t s) atTop (𝓝 l) := fun t s hq ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r C hr₁ fun n ↦ by
      simpa [Real.dist_eq] using hu_step n (t, s) hq)
  let U : ℝ → ℝ → ℝ := fun t s ↦ if h : (t, s) ∈ K then (hex t s h).choose else 0
  have hlim : ∀ t s, (t, s) ∈ K → Tendsto (fun n ↦ u n t s) atTop (𝓝 (U t s)) := fun t s hq ↦ by
    dsimp [U]; split_ifs; exact (hex t s hq).choose_spec
  have hdist : ∀ n, ∀ q ∈ K, |u n q.1 q.2 - U q.1 q.2| ≤ C * r ^ n / (1 - r) := fun n q hq ↦ by
    rw [← Real.dist_eq]; exact dist_le_of_le_geometric_of_tendsto r C hr₁
      (fun k ↦ by simpa [Real.dist_eq] using hu_step k q hq) (hlim q.1 q.2 hq) n
  have htail : Tendsto (fun n : ℕ ↦ C * r ^ n / (1 - r)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul C).div_const (1 - r)
  refine ⟨U, fun q₀ hq₀ ↦ ?_, hlim, hdist⟩
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).exists
  obtain ⟨δ, hδ, hc⟩ :=
    Metric.continuousWithinAt_iff.mp (hu_cont N q₀ hq₀) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun q hq hd ↦ ?_⟩
  have h1 := hdist N q hq; have h2 := hdist N q₀ hq₀
  have h3 : |u N q.1 q.2 - u N q₀.1 q₀.2| < ε / 3 := by simpa [Real.dist_eq] using hc hq hd
  rw [Real.dist_eq]; rw [abs_sub_comm] at h1
  linarith [abs_sub_le (U q.1 q.2) (u N q.1 q.2) (U q₀.1 q₀.2),
    abs_sub_le (u N q.1 q.2) (u N q₀.1 q₀.2) (U q₀.1 q₀.2)]

/-- Term-by-term differentiation on $[r_1, r_2]$ under pointwise convergence of $u_n \to U$ and
uniform convergence of derivatives $v_n \to V$. -/
theorem hasDerivWithinAt_of_uniform_limit {r₁ r₂ : ℝ} (hr : r₁ < r₂)
    {un vn : ℕ → ℝ → ℝ} {U V : ℝ → ℝ} {ε : ℕ → ℝ}
    (hun : ∀ n, ContinuousOn (un n) (Icc r₁ r₂)) (hvn : ∀ n, ContinuousOn (vn n) (Icc r₁ r₂))
    (hV : ContinuousOn V (Icc r₁ r₂))
    (hd : ∀ n, ∀ s ∈ Icc r₁ r₂, HasDerivWithinAt (un n) (vn n s) (Icc r₁ r₂) s)
    (hu_lim : ∀ s ∈ Icc r₁ r₂, Tendsto (fun n ↦ un n s) atTop (𝓝 (U s)))
    (hv_err : ∀ n, ∀ s ∈ Icc r₁ r₂, |vn n s - V s| ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ R ∈ Icc r₁ r₂, HasDerivWithinAt U (V R) (Icc r₁ r₂) R := by
  have hftc : ∀ s ∈ Icc r₁ r₂, U s = (∫ y in r₁..s, V y) + U r₁ := by
    intro s hs
    have h_eq : ∀ n, un n s - un n r₁ = ∫ y in r₁..s, vn n y := fun n ↦
      (integral_eq_sub_of_hasDerivAt_of_le hs.1 ((hun n).mono (Icc_subset_Icc_right hs.2))
        (fun y hy ↦ (hd n y ⟨hy.1.le, hy.2.le.trans hs.2⟩).hasDerivAt
          (Icc_mem_nhds hy.1 (hy.2.trans_le hs.2)))
        (((hvn n).mono (uIcc_subset_Icc ⟨le_rfl, hr.le⟩ hs)).intervalIntegrable)).symm
    have hint : Tendsto (fun n ↦ ∫ y in r₁..s, vn n y) atTop (𝓝 (∫ y in r₁..s, V y)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hε.mul_const |s - r₁|)
      rw [← integral_sub (((hvn n).mono (uIcc_subset_Icc ⟨le_rfl, hr.le⟩ hs)).intervalIntegrable)
        ((hV.mono (uIcc_subset_Icc ⟨le_rfl, hr.le⟩ hs)).intervalIntegrable)]
      exact norm_integral_le_of_norm_le_const fun y hy ↦
        hv_err n y (uIcc_subset_Icc ⟨le_rfl, hr.le⟩ hs (uIoc_subset_uIcc hy))
    linarith [tendsto_nhds_unique ((hu_lim s hs).sub (hu_lim r₁ ⟨le_rfl, hr.le⟩))
      (hint.congr fun n ↦ (h_eq n).symm)]
  intro R hR
  have hF : ContinuousOn (Function.uncurry fun y (_ : ℝ) ↦ V y) (Icc r₁ r₂ ×ˢ Icc r₁ r₂) :=
    hV.comp continuousOn_fst fun _ hp ↦ hp.1
  have hd_int := (hasDerivWithinAt_integral_upper_of_continuousOn (Ft := fun _ _ ↦ 0)
    hF continuousOn_const (fun y _ s _ ↦ hasDerivWithinAt_const s (Icc r₁ r₂) (V y))
    ⟨le_rfl, hr.le⟩ hR eventually_mem_nhdsWithin (hasDerivWithinAt_id R _)).add_const (U r₁)
  exact (by simpa using hd_int :
    HasDerivWithinAt (fun s ↦ (∫ y in r₁..s, V y) + U r₁) (V R) (Icc r₁ r₂) R).congr
    (fun s hs ↦ hftc s hs) (hftc R hR)

private def plusInit (Eθ₀ B₀ : ℝ → ℝ) (s : ℝ) : ℝ := s * (Eθ₀ s + B₀ s)
private def minusInit (Eθ₀ B₀ : ℝ → ℝ) (s : ℝ) : ℝ := s * (Eθ₀ s - B₀ s)
private def plusBdry (r₁ : ℝ) (Eθ₀ B₀ : ℝ → ℝ) (Eb : ℝ → ℝ → ℝ) (v : ℝ) : ℝ :=
  2 * r₁ * Eb v r₁ - minusInit Eθ₀ B₀ (r₁ + v)
private def minusBdry (r₂ : ℝ) (Eθ₀ B₀ : ℝ → ℝ) (Eb : ℝ → ℝ → ℝ) (v : ℝ) : ℝ :=
  2 * r₂ * Eb v r₂ - plusInit Eθ₀ B₀ (r₂ - v)
private def minusTrace (r₁ r₂ : ℝ) (Eθ₀ B₀ : ℝ → ℝ) (Eb S : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  plusTrace r₁ (fun s ↦ minusInit Eθ₀ B₀ (r₁ + r₂ - s))
    (minusBdry r₂ Eθ₀ B₀ Eb) (fun τ s ↦ S τ (r₁ + r₂ - s)) t (r₁ + r₂ - r)

/-! ### 2. Short-time reflected-wave $C^1$ Volterra solver -/

private lemma exists_volterra_fixed_point {r₁ r₂ T₀ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀)
    (hT_le : T₀ ≤ min ((r₂ - r₁) / 2) (r₁ / 4))
    {Eθ₀ B₀ : ℝ → ℝ} {Eb Jθ : ℝ → ℝ → ℝ}
    (hEθ₀ : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂)) (hB₀ : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂))
    (hEb₁ : ContDiffOn ℝ 1 (fun t ↦ Eb t r₁) (Icc 0 T₀))
    (hEb₂ : ContDiffOn ℝ 1 (fun t ↦ Eb t r₂) (Icc 0 T₀))
    (hcompat : HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb)
    (hJθ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Jθ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hJθ_bdry : Jθ 0 r₁ = 0 ∧ Jθ 0 r₂ = 0) :
    ∃ B dPP dPM : ℝ → ℝ → ℝ,
      let Q := Icc 0 T₀ ×ˢ Icc r₁ r₂
      let S := fun τ s ↦ B τ s - s * Jθ τ s
      let PP := plusTrace r₁ (plusInit Eθ₀ B₀) (plusBdry r₁ Eθ₀ B₀ Eb) S
      let PM := minusTrace r₁ r₂ Eθ₀ B₀ Eb S
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ PP q.1 q.2) Q ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ PM q.1 q.2) Q ∧
      plusInit Eθ₀ B₀ r₁ = plusBdry r₁ Eθ₀ B₀ Eb 0 ∧
      minusInit Eθ₀ B₀ (r₁ + r₂ - r₁) = minusBdry r₂ Eθ₀ B₀ Eb 0 ∧
      (∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r) ∧
      (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, B t r = (PP t r - PM t r) / (2 * r)) ∧
      (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
        HasDerivWithinAt (PP t) (dPP t r) (Icc r₁ r₂) r ∧
        HasDerivWithinAt (fun τ ↦ PP τ r) (S t r - dPP t r) (Icc 0 T₀) t ∧
        HasDerivWithinAt (PM t) (-dPM t r) (Icc r₁ r₂) r ∧
        HasDerivWithinAt (fun τ ↦ PM τ r) (S t r - dPM t r) (Icc 0 T₀) t) := by
  set Q := Icc 0 T₀ ×ˢ Icc r₁ r₂
  have hT_half : T₀ ≤ (r₂ - r₁) / 2 := hT_le.trans (min_le_left _ _)
  have hT_r₁ : T₀ ≤ r₁ / 4 := hT_le.trans (min_le_right _ _)
  have hUT := uniqueDiffOn_Icc hT₀; have hUr := uniqueDiffOn_Icc hr
  obtain ⟨_, hdE₀⟩ := derivWithin_contDiffOn_Icc hr hEθ₀
  obtain ⟨hB₀'_c, hdB₀⟩ := derivWithin_contDiffOn_Icc hr hB₀
  obtain ⟨_, hdEb₁⟩ := derivWithin_contDiffOn_Icc hT₀ hEb₁
  obtain ⟨_, hdEb₂⟩ := derivWithin_contDiffOn_Icc hT₀ hEb₂
  obtain ⟨_, hJθr_c, _, hJθ_dr⟩ := partials_of_contDiffOn_rect hT₀ hr hJθ
  obtain ⟨hc0₁, hc0₂, hc1₁, hc1₂⟩ := hasCornerCompatibility_iff.mp hcompat
  let g₀P := plusInit Eθ₀ B₀; let gbP := plusBdry r₁ Eθ₀ B₀ Eb
  let g₀M := fun s ↦ minusInit Eθ₀ B₀ (r₁ + r₂ - s); let gbM := minusBdry r₂ Eθ₀ B₀ Eb
  have hg₀P : ContDiffOn ℝ 1 g₀P (Icc r₁ r₂) := contDiffOn_id.mul (hEθ₀.add hB₀)
  have hmi : ContDiffOn ℝ 1 (minusInit Eθ₀ B₀) (Icc r₁ r₂) := contDiffOn_id.mul (hEθ₀.sub hB₀)
  have hg₀M : ContDiffOn ℝ 1 g₀M (Icc r₁ r₂) :=
    hmi.comp (contDiff_const.sub contDiff_id).contDiffOn
      fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hgbP : ContDiffOn ℝ 1 gbP (Icc 0 T₀) :=
    (contDiffOn_const.mul hEb₁).sub (hmi.comp (contDiff_const.add contDiff_id).contDiffOn
      fun _ hv ↦ ⟨by linarith [hv.1], by linarith [hv.2, hT_half]⟩)
  have hgbM : ContDiffOn ℝ 1 gbM (Icc 0 T₀) :=
    (contDiffOn_const.mul hEb₂).sub (hg₀P.comp (contDiff_const.sub contDiff_id).contDiffOn
      fun _ hv ↦ ⟨by linarith [hv.2, hT_half], by linarith [hv.1]⟩)
  have hzP : g₀P r₁ = gbP 0 := by
    dsimp [g₀P, gbP, plusInit, plusBdry, minusInit]; rw [add_zero, hc0₁]; ring
  have hzM : g₀M r₁ = gbM 0 := by
    dsimp [g₀M, gbM, plusInit, minusBdry, minusInit]
    rw [show r₁ + r₂ - r₁ = r₂ by ring, sub_zero, hc0₂]; ring
  have hdn : ∀ c x (I : Set ℝ), HasDerivWithinAt (fun y ↦ c - y) (-1) I x := fun c x I ↦ by
    simpa [sub_eq_add_neg] using ((hasDerivWithinAt_id x I).neg).const_add c
  have hcrP : derivWithin g₀P (Icc r₁ r₂) r₁ = -derivWithin gbP (Icc 0 T₀) 0 + 2 * B₀ r₁ := by
    have h1 := ((hasDerivWithinAt_id r₁ _).mul
      ((hdE₀ r₁ ⟨le_rfl, hr.le⟩).add (hdB₀ r₁ ⟨le_rfl, hr.le⟩))).derivWithin
      (hUr r₁ ⟨le_rfl, hr.le⟩)
    have hmi' := (hasDerivWithinAt_id (r₁ + 0) _).mul
      ((hdE₀ _ ⟨by linarith, by linarith⟩).sub (hdB₀ _ ⟨by linarith, by linarith⟩))
    have h2 := (((hdEb₁ 0 ⟨le_rfl, hT₀.le⟩).const_mul (2 * r₁)).sub
      (hmi'.comp 0 (by simpa using (hasDerivWithinAt_id (0 : ℝ) _).const_add r₁)
        fun _ hv ↦ ⟨by linarith [hv.1], by linarith [hv.2, hT_half]⟩)).derivWithin
      (hUT 0 ⟨le_rfl, hT₀.le⟩)
    change derivWithin g₀P _ _ = _ at h1; change derivWithin gbP _ _ = _ at h2
    simp only [Pi.add_apply, Pi.sub_apply, id_eq] at h1 h2
    rw [h1, h2, derivWithin_Icc_zero_eq_Ici hT₀, hc1₁, add_zero]; ring
  have hcrM : derivWithin g₀M (Icc r₁ r₂) r₁ = -derivWithin gbM (Icc 0 T₀) 0 + 2 * B₀ r₂ := by
    have hmi₂ := (hasDerivWithinAt_id (r₁ + r₂ - r₁) _).mul
      ((hdE₀ _ ⟨by linarith, by linarith⟩).sub (hdB₀ _ ⟨by linarith, by linarith⟩))
    have h1 := (hmi₂.comp r₁ (hdn (r₁ + r₂) r₁ _)
      fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩).derivWithin (hUr r₁ ⟨le_rfl, hr.le⟩)
    have hpi₂ := (hasDerivWithinAt_id (r₂ - 0) _).mul
      ((hdE₀ _ ⟨by linarith, by linarith⟩).add (hdB₀ _ ⟨by linarith, by linarith⟩))
    have h2 := (((hdEb₂ 0 ⟨le_rfl, hT₀.le⟩).const_mul (2 * r₂)).sub
      (hpi₂.comp 0 (hdn r₂ 0 _)
        fun _ hv ↦ ⟨by linarith [hv.2, hT_half], by linarith [hv.1]⟩)).derivWithin
      (hUT 0 ⟨le_rfl, hT₀.le⟩)
    change derivWithin g₀M _ _ = _ at h1; change derivWithin gbM _ _ = _ at h2
    simp only [Pi.add_apply, Pi.sub_apply, id_eq] at h1 h2
    rw [h1, h2, derivWithin_Icc_zero_eq_Ici hT₀, hc1₂,
      show r₁ + r₂ - r₁ = r₂ by ring, sub_zero]; ring
  set g₀P' := derivWithin g₀P (Icc r₁ r₂); set gbP' := derivWithin gbP (Icc 0 T₀)
  set g₀M' := derivWithin g₀M (Icc r₁ r₂); set gbM' := derivWithin gbM (Icc 0 T₀)
  let S_of : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun b τ s ↦ b τ s - s * Jθ τ s
  let Ss_of : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun w τ s ↦
    w τ s - Jθ τ s - s * derivWithin (fun s' ↦ Jθ τ s') (Icc r₁ r₂) s
  let nextB : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun b t r ↦
    (plusTrace r₁ g₀P gbP (S_of b) t r - minusTrace r₁ r₂ Eθ₀ B₀ Eb (S_of b) t r) / (2 * r)
  let nextW : (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun b w t r ↦
    (plusDerivR r₁ g₀P' gbP' (S_of b) (Ss_of w) t r +
      plusDerivR r₁ g₀M' gbM' (fun τ s ↦ S_of b τ (r₁ + r₂ - s))
        (fun τ s ↦ -Ss_of w τ (r₁ + r₂ - s)) t (r₁ + r₂ - r) - 2 * nextB b t r) / (2 * r)
  let bw : ℕ → (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ) := fun n ↦
    Nat.rec (fun _ r ↦ B₀ r, fun _ r ↦ derivWithin B₀ (Icc r₁ r₂) r)
      (fun _ ih ↦ (nextB ih.1, nextW ih.1 ih.2)) n
  have href_q : Continuous (fun q : ℝ × ℝ ↦ (q.1, r₁ + r₂ - q.2)) :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have href_m : MapsTo (fun q : ℝ × ℝ ↦ (q.1, r₁ + r₂ - q.2)) Q Q :=
    fun _ hq ↦ ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
  have hS_cont : ∀ {b}, ContinuousOn (fun q : ℝ × ℝ ↦ b q.1 q.2) Q →
      ContinuousOn (fun q : ℝ × ℝ ↦ S_of b q.1 q.2) Q :=
    fun hb ↦ hb.sub (continuousOn_snd.mul hJθ.continuousOn)
  have hSs_cont : ∀ {w}, ContinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) Q →
      ContinuousOn (fun q : ℝ × ℝ ↦ Ss_of w q.1 q.2) Q :=
    fun hw ↦ (hw.sub hJθ.continuousOn).sub (continuousOn_snd.mul hJθr_c)
  have hstep : ∀ {b w : ℝ → ℝ → ℝ},
      ContinuousOn (fun q : ℝ × ℝ ↦ b q.1 q.2) Q → ContinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) Q →
      (∀ r ∈ Icc r₁ r₂, b 0 r = B₀ r) →
      (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, HasDerivWithinAt (b t) (w t r) (Icc r₁ r₂) r) →
      ContinuousOn (fun q : ℝ × ℝ ↦ plusTrace r₁ g₀P gbP (S_of b) q.1 q.2) Q ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ minusTrace r₁ r₂ Eθ₀ B₀ Eb (S_of b) q.1 q.2) Q ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ plusDerivR r₁ g₀P' gbP' (S_of b) (Ss_of w) q.1 q.2) Q ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ plusDerivR r₁ g₀M' gbM' (fun τ s ↦ S_of b τ (r₁ + r₂ - s))
        (fun τ s ↦ -Ss_of w τ (r₁ + r₂ - s)) q.1 (r₁ + r₂ - q.2)) Q ∧
      (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
        HasDerivWithinAt (plusTrace r₁ g₀P gbP (S_of b) t)
          (plusDerivR r₁ g₀P' gbP' (S_of b) (Ss_of w) t r) (Icc r₁ r₂) r ∧
        HasDerivWithinAt (fun τ ↦ plusTrace r₁ g₀P gbP (S_of b) τ r)
          (S_of b t r - plusDerivR r₁ g₀P' gbP' (S_of b) (Ss_of w) t r) (Icc 0 T₀) t ∧
        HasDerivWithinAt (minusTrace r₁ r₂ Eθ₀ B₀ Eb (S_of b) t)
          (-plusDerivR r₁ g₀M' gbM' (fun τ s ↦ S_of b τ (r₁ + r₂ - s))
            (fun τ s ↦ -Ss_of w τ (r₁ + r₂ - s)) t (r₁ + r₂ - r)) (Icc r₁ r₂) r ∧
        HasDerivWithinAt (fun τ ↦ minusTrace r₁ r₂ Eθ₀ B₀ Eb (S_of b) τ r)
          (S_of b t r - plusDerivR r₁ g₀M' gbM' (fun τ s ↦ S_of b τ (r₁ + r₂ - s))
            (fun τ s ↦ -Ss_of w τ (r₁ + r₂ - s)) t (r₁ + r₂ - r)) (Icc 0 T₀) t) := by
    intro b w hb hw hb0 hdb
    have hdS : ∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂,
        HasDerivWithinAt (S_of b τ) (Ss_of w τ s) (Icc r₁ r₂) s :=
      fun τ hτ s hs ↦ ((hdb τ hτ s hs).sub
        ((hasDerivWithinAt_id s _).mul (hJθ_dr τ hτ s hs))).congr_deriv (by dsimp [Ss_of]; ring)
    have hdSr : ∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂,
        HasDerivWithinAt (fun y ↦ S_of b τ (r₁ + r₂ - y))
          (-Ss_of w τ (r₁ + r₂ - s)) (Icc r₁ r₂) s :=
      fun τ hτ s hs ↦ ((hdS τ hτ (r₁ + r₂ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
        (hdn (r₁ + r₂) s _) fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩).congr_deriv
        (by ring)
    have hS0₁ : S_of b 0 r₁ = B₀ r₁ := by simp [S_of, hb0 r₁ ⟨le_rfl, hr.le⟩, hJθ_bdry.1]
    have hS0₂ : S_of b 0 (r₁ + r₂ - r₁) = B₀ r₂ := by
      rw [show r₁ + r₂ - r₁ = r₂ by ring]; simp [S_of, hb0 r₂ ⟨hr.le, le_rfl⟩, hJθ_bdry.2]
    obtain ⟨hcP, hcDP, hdP⟩ := plusTrace_step_reg hr hT₀ hT_half hg₀P hgbP hzP
      (by rw [hS0₁]; exact hcrP) (hS_cont hb) (hSs_cont hw) hdS
    obtain ⟨hcMb, hcDMb, hdM⟩ := plusTrace_step_reg
      (S := fun τ s ↦ S_of b τ (r₁ + r₂ - s)) (Ss := fun τ s ↦ -Ss_of w τ (r₁ + r₂ - s))
      hr hT₀ hT_half hg₀M hgbM hzM (by rw [hS0₂]; exact hcrM)
      ((hS_cont hb).comp href_q.continuousOn href_m)
      ((hSs_cont hw).comp href_q.continuousOn href_m).neg hdSr
    refine ⟨hcP, hcMb.comp href_q.continuousOn href_m, hcDP,
      hcDMb.comp href_q.continuousOn href_m, fun t ht r hr_m ↦ ⟨(hdP t ht r hr_m).1,
        (hdP t ht r hr_m).2,
        (((hdM t ht (r₁ + r₂ - r) ⟨by linarith [hr_m.2], by linarith [hr_m.1]⟩).1.comp r
          (hdn (r₁ + r₂) r _) fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩).congr_deriv
          (by ring)),
        (hdM t ht (r₁ + r₂ - r) ⟨by linarith [hr_m.2], by linarith [hr_m.1]⟩).2.congr_deriv
          (by dsimp [S_of]; rw [show r₁ + r₂ - (r₁ + r₂ - r) = r by ring])⟩⟩
  have h2r_ne : ∀ q ∈ Q, 2 * q.2 ≠ 0 := fun _ hq ↦ by linarith [hr₁, hq.2.1]
  have hbw : ∀ n, ContinuousOn (fun q : ℝ × ℝ ↦ (bw n).1 q.1 q.2) Q ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ (bw n).2 q.1 q.2) Q ∧
      (∀ r ∈ Icc r₁ r₂, (bw n).1 0 r = B₀ r) ∧
      (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
        HasDerivWithinAt ((bw n).1 t) ((bw n).2 t r) (Icc r₁ r₂) r) := by
    intro n; induction n with
    | zero =>
      exact ⟨hB₀.continuousOn.comp continuousOn_snd fun _ hq ↦ hq.2,
        hB₀'_c.comp continuousOn_snd fun _ hq ↦ hq.2, fun _ _ ↦ rfl, fun _ _ r hr_m ↦ hdB₀ r hr_m⟩
    | succ n ih =>
      obtain ⟨hcPP, hcPM, hcDP, hcDM, hdP⟩ := hstep ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
      have hnb_c : ContinuousOn (fun q : ℝ × ℝ ↦ nextB (bw n).1 q.1 q.2) Q :=
        (hcPP.sub hcPM).div (continuousOn_const.mul continuousOn_snd) h2r_ne
      refine ⟨hnb_c, ((hcDP.add hcDM).sub (continuousOn_const.mul hnb_c)).div
          (continuousOn_const.mul continuousOn_snd) h2r_ne, fun r hr_m ↦ ?_, fun t ht r hr_m ↦ ?_⟩
      · have hu1 : 0 - r + r₁ ≤ 0 := by linarith [hr_m.1]
        have hu2 : 0 - (r₁ + r₂ - r) + r₁ ≤ 0 := by linarith [hr_m.2]
        change nextB (bw n).1 0 r = B₀ r
        dsimp only [nextB, minusTrace, g₀P]
        rw [plusTrace_apply, plusTrace_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd hu1 h, max_eq_left hu1,
          ite_eq_left_iff.mpr fun h ↦ absurd hu2 h, max_eq_left hu2]
        dsimp only [plusInit, minusInit]
        simp only [integral_same, sub_zero, add_zero, show r₁ + r₂ - (r₁ + r₂ - r) = r by ring]
        field_simp [(hr₁.trans_le hr_m.1).ne']; ring
      · obtain ⟨hd1, _, hd3, _⟩ := hdP t ht r hr_m
        have hr_ne : r ≠ 0 := (hr₁.trans_le hr_m.1).ne'
        change HasDerivWithinAt (nextB (bw n).1 t) (nextW (bw n).1 (bw n).2 t r) (Icc r₁ r₂) r
        refine ((hd1.sub hd3).div (by simpa using (hasDerivWithinAt_id r (Icc r₁ r₂)).const_mul 2)
          (mul_ne_zero two_ne_zero hr_ne)).congr_deriv ?_
        dsimp [nextW, nextB]; field_simp [hr_ne]; ring
  have hQ_cp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_ne : Q.Nonempty := ⟨(0, r₁), ⟨le_rfl, hT₀.le⟩, ⟨le_rfl, hr.le⟩⟩
  let Db : ℕ → ℝ := fun n ↦
    sSup ((fun q : ℝ × ℝ ↦ |(bw n).1 q.1 q.2 - (bw (n + 1)).1 q.1 q.2|) '' Q)
  let Dw : ℕ → ℝ := fun n ↦
    sSup ((fun q : ℝ × ℝ ↦ |(bw n).2 q.1 q.2 - (bw (n + 1)).2 q.1 q.2|) '' Q)
  have hDb_le : ∀ n, ∀ q ∈ Q, |(bw n).1 q.1 q.2 - (bw (n + 1)).1 q.1 q.2| ≤ Db n := fun n q hq ↦
    le_csSup (hQ_cp.bddAbove_image (((hbw n).1.sub (hbw (n + 1)).1).abs)) ⟨q, hq, rfl⟩
  have hDw_le : ∀ n, ∀ q ∈ Q, |(bw n).2 q.1 q.2 - (bw (n + 1)).2 q.1 q.2| ≤ Dw n := fun n q hq ↦
    le_csSup (hQ_cp.bddAbove_image (((hbw n).2.1.sub (hbw (n + 1)).2.1).abs)) ⟨q, hq, rfl⟩
  have hDb_nn : ∀ n, 0 ≤ Db n := fun n ↦ (abs_nonneg _).trans (hDb_le n _ hQ_ne.some_mem)
  have hDw_nn : ∀ n, 0 ≤ Dw n := fun n ↦ (abs_nonneg _).trans (hDw_le n _ hQ_ne.some_mem)
  have hnextB_diff : ∀ {b₁ b₂ : ℝ → ℝ → ℝ} {M : ℝ}, 0 ≤ M →
      ContinuousOn (fun q : ℝ × ℝ ↦ b₁ q.1 q.2) Q → ContinuousOn (fun q : ℝ × ℝ ↦ b₂ q.1 q.2) Q →
      (∀ q ∈ Q, |b₁ q.1 q.2 - b₂ q.1 q.2| ≤ M) →
      ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, |nextB b₁ t r - nextB b₂ t r| ≤ (t / r) * M := by
    intro b₁ b₂ M _ hb₁ hb₂ hbd t ht r hr_m
    have hS1 := hS_cont hb₁; have hS2 := hS_cont hb₂
    have hp1 := abs_plusTrace_sub_le hT_half ht hr_m g₀P gbP hS1 hS2 fun τ hτ s hs ↦ by
      simpa [S_of] using hbd (τ, s) ⟨⟨hτ.1, hτ.2.trans ht.2⟩, hs⟩
    have hp2 : |minusTrace r₁ r₂ Eθ₀ B₀ Eb (S_of b₁) t r -
        minusTrace r₁ r₂ Eθ₀ B₀ Eb (S_of b₂) t r| ≤ t * M :=
      abs_plusTrace_sub_le (r := r₁ + r₂ - r)
        (S₁ := fun τ s ↦ S_of b₁ τ (r₁ + r₂ - s)) (S₂ := fun τ s ↦ S_of b₂ τ (r₁ + r₂ - s))
        hT_half ht ⟨by linarith [hr_m.2], by linarith [hr_m.1]⟩ g₀M gbM
        (hS1.comp href_q.continuousOn href_m) (hS2.comp href_q.continuousOn href_m)
        fun τ hτ s hs ↦ by
          simpa [S_of] using hbd (τ, r₁ + r₂ - s)
            ⟨⟨hτ.1, hτ.2.trans ht.2⟩, by linarith [hs.2], by linarith [hs.1]⟩
    have h2r_pos : 0 < 2 * r := by linarith [hr₁, hr_m.1]
    rw [show |nextB b₁ t r - nextB b₂ t r| =
        |(plusTrace r₁ g₀P gbP (S_of b₁) t r - plusTrace r₁ g₀P gbP (S_of b₂) t r) -
          (minusTrace r₁ r₂ Eθ₀ B₀ Eb (S_of b₁) t r -
            minusTrace r₁ r₂ Eθ₀ B₀ Eb (S_of b₂) t r)| / (2 * r) by
      dsimp [nextB]; rw [← sub_div, abs_div, abs_of_pos h2r_pos]; congr 2; ring,
      div_le_iff₀ h2r_pos]
    have hmul : (t / r) * M * (2 * r) = 2 * (t * M) := by field_simp [(hr₁.trans_le hr_m.1).ne']
    linarith [abs_sub (plusTrace r₁ g₀P gbP (S_of b₁) t r - plusTrace r₁ g₀P gbP (S_of b₂) t r)
      (minusTrace r₁ r₂ Eθ₀ B₀ Eb (S_of b₁) t r - minusTrace r₁ r₂ Eθ₀ B₀ Eb (S_of b₂) t r)]
  have hDb_step : ∀ n, ∀ q ∈ Q, |(bw (n + 1)).1 q.1 q.2 - (bw (n + 2)).1 q.1 q.2| ≤
      (1 / 4) * Db n := fun n ⟨t, r⟩ ⟨ht, hr_m⟩ ↦
    (hnextB_diff (hDb_nn n) (hbw n).1 (hbw (n + 1)).1 (hDb_le n) t ht r hr_m).trans
      (mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (hr₁.trans_le hr_m.1)).mpr (by linarith [ht.2, hr_m.1, hT_r₁])) (hDb_nn n))
  have hDb_rec : ∀ n, Db (n + 1) ≤ (1 / 4) * Db n := fun n ↦
    csSup_le (hQ_ne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hDb_step n q hq)
  have hDw_rec : ∀ n, Dw (n + 1) ≤ (3 / r₁) * Db n + (1 / 4) * Dw n := by
    intro n; refine csSup_le (hQ_ne.image _) ?_; rintro _ ⟨⟨t, r⟩, ⟨ht, hr_m⟩, rfl⟩
    set b₁ := (bw n).1; set b₂ := (bw (n + 1)).1; set w₁ := (bw n).2; set w₂ := (bw (n + 1)).2
    have hSw1 := hSs_cont (hbw n).2.1; have hSw2 := hSs_cont (hbw (n + 1)).2.1
    set X₁ := plusDerivR r₁ g₀P' gbP' (S_of b₁) (Ss_of w₁) t r -
      plusDerivR r₁ g₀P' gbP' (S_of b₂) (Ss_of w₂) t r
    set X₂ := plusDerivR r₁ g₀M' gbM' (fun τ s ↦ S_of b₁ τ (r₁ + r₂ - s))
        (fun τ s ↦ -Ss_of w₁ τ (r₁ + r₂ - s)) t (r₁ + r₂ - r) -
      plusDerivR r₁ g₀M' gbM' (fun τ s ↦ S_of b₂ τ (r₁ + r₂ - s))
        (fun τ s ↦ -Ss_of w₂ τ (r₁ + r₂ - s)) t (r₁ + r₂ - r)
    set X₃ := nextB b₁ t r - nextB b₂ t r
    have hd1 : |X₁| ≤ 2 * Db n + t * Dw n :=
      abs_plusDerivR_sub_le hT_half ht hr_m (hDb_nn n) g₀P' gbP' hSw1 hSw2
        (fun τ hτ s hs ↦ by simpa [S_of] using hDb_le n (τ, s) ⟨⟨hτ.1, hτ.2.trans ht.2⟩, hs⟩)
        (fun τ hτ s hs ↦ by simpa [Ss_of] using hDw_le n (τ, s) ⟨⟨hτ.1, hτ.2.trans ht.2⟩, hs⟩)
    have hd2 : |X₂| ≤ 2 * Db n + t * Dw n :=
      abs_plusDerivR_sub_le (r := r₁ + r₂ - r)
        (S₁ := fun τ s ↦ S_of b₁ τ (r₁ + r₂ - s)) (S₂ := fun τ s ↦ S_of b₂ τ (r₁ + r₂ - s))
        (Ss₁ := fun τ s ↦ -Ss_of w₁ τ (r₁ + r₂ - s)) (Ss₂ := fun τ s ↦ -Ss_of w₂ τ (r₁ + r₂ - s))
        hT_half ht ⟨by linarith [hr_m.2], by linarith [hr_m.1]⟩ (hDb_nn n) g₀M' gbM'
        (hSw1.comp href_q.continuousOn href_m).neg (hSw2.comp href_q.continuousOn href_m).neg
        (fun τ hτ s hs ↦ by
          simpa [S_of] using hDb_le n (τ, r₁ + r₂ - s)
            ⟨⟨hτ.1, hτ.2.trans ht.2⟩, by linarith [hs.2], by linarith [hs.1]⟩)
        (fun τ hτ s hs ↦ by
          rw [show -Ss_of w₁ τ (r₁ + r₂ - s) - -Ss_of w₂ τ (r₁ + r₂ - s) =
            -(Ss_of w₁ τ (r₁ + r₂ - s) - Ss_of w₂ τ (r₁ + r₂ - s)) by ring, abs_neg]
          simpa [Ss_of] using hDw_le n (τ, r₁ + r₂ - s)
            ⟨⟨hτ.1, hτ.2.trans ht.2⟩, by linarith [hs.2], by linarith [hs.1]⟩)
    have hb_st : |X₃| ≤ (1 / 4) * Db n := hDb_step n (t, r) ⟨ht, hr_m⟩
    have hr_pos : 0 < 2 * r := by linarith [hr₁, hr_m.1]
    have ht3 : |2 * X₃| = 2 * |X₃| := by rw [abs_mul, abs_of_pos two_pos]
    have hc : 6 ≤ (3 / r₁) * (2 * r) := by
      rw [show (3 / r₁) * (2 * r) = 6 * (r / r₁) by ring]; linarith [(one_le_div hr₁).mpr hr_m.1]
    change |nextW b₁ w₁ t r - nextW b₂ w₂ t r| ≤ _
    rw [show |nextW b₁ w₁ t r - nextW b₂ w₂ t r| = |X₁ + X₂ - 2 * X₃| / (2 * r) by
      dsimp [nextW, X₁, X₂, X₃]; rw [← sub_div, abs_div, abs_of_pos hr_pos]; congr 2; ring,
      div_le_iff₀ hr_pos]
    linarith [abs_sub (X₁ + X₂) (2 * X₃), abs_add_le X₁ X₂,
      mul_le_mul_of_nonneg_right ht.2 (hDw_nn n),
      mul_le_mul_of_nonneg_right (by linarith : (9 / 2 : ℝ) ≤ (3 / r₁) * (2 * r)) (hDb_nn n),
      mul_le_mul_of_nonneg_right (by linarith [hT_r₁, hr_m.1] : 2 * T₀ ≤ (1 / 4) * (2 * r))
        (hDw_nn n)]
  let D : ℕ → ℝ := fun n ↦ (8 / r₁) * Db n + Dw n
  have hDb_pow : ∀ n, Db n ≤ Db 0 * (1 / 4) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      linarith [hDb_rec n, show Db 0 * (1 / 4) ^ (n + 1) = (1 / 4) * (Db 0 * (1 / 4) ^ n) by ring]
  have hD_pow : ∀ n, D n ≤ D 0 * (5 / 8) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_left (hDb_rec n) (show 0 ≤ 8 / r₁ by positivity)
      have h3 : (8 / r₁) * ((1 / 4) * Db n) + (3 / r₁) * Db n = (5 / 8) * ((8 / r₁) * Db n) := by
        ring
      have hstep' : D (n + 1) ≤ (5 / 8) * D n := by dsimp [D]; linarith [hDw_rec n, hDw_nn n]
      linarith [show D 0 * (5 / 8) ^ (n + 1) = (5 / 8) * (D 0 * (5 / 8) ^ n) by ring]
  obtain ⟨B, hB_c, hB_lim, hB_err⟩ := exists_uniform_limit_of_le_geometric (C := Db 0)
    (r := 1 / 4) (by norm_num) (by norm_num) (fun n ↦ (hbw n).1)
    fun n q hq ↦ (hDb_le n q hq).trans (hDb_pow n)
  obtain ⟨W, hW_c, _, hW_err⟩ := exists_uniform_limit_of_le_geometric (C := D 0) (r := 5 / 8)
    (by norm_num) (by norm_num) (fun n ↦ (hbw n).2.1) fun n q hq ↦ by
      have hDw_D : Dw n ≤ D n := by
        dsimp [D]; linarith [mul_nonneg (show 0 ≤ 8 / r₁ by positivity) (hDb_nn n)]
      exact (hDw_le n q hq).trans (hDw_D.trans (hD_pow n))
  have hB₀_eq : ∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r := fun r hr_m ↦
    tendsto_nhds_unique (hB_lim 0 r ⟨⟨le_rfl, hT₀.le⟩, hr_m⟩)
      (tendsto_const_nhds.congr fun n ↦ ((hbw n).2.2.1 r hr_m).symm)
  have hB_fix : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, B t r = nextB B t r := fun t ht r hr_m ↦ by
    refine tendsto_nhds_unique ((hB_lim t r ⟨ht, hr_m⟩).comp (tendsto_add_atTop_nat 1)) ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ (t / r) * (Db 0 * (1 / 4) ^ n / (1 - 1 / 4)))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      exact hnextB_diff (div_nonneg (mul_nonneg (hDb_nn 0) (by positivity)) (by norm_num))
        (hbw n).1 hB_c (hB_err n) t ht r hr_m
    · simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (Db 0)).div_const
          (1 - 1 / 4)).const_mul (t / r)
  have hdB_W : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, HasDerivWithinAt (B t) (W t r) (Icc r₁ r₂) r :=
    fun t ht ↦ hasDerivWithinAt_of_uniform_limit hr
      (fun n ↦ (hbw n).1.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨ht, hs⟩)
      (fun n ↦ (hbw n).2.1.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨ht, hs⟩)
      (hW_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs ↦ ⟨ht, hs⟩)
      (fun n s hs ↦ (hbw n).2.2.2 t ht s hs) (fun s hs ↦ hB_lim t s ⟨ht, hs⟩)
      (fun n s hs ↦ hW_err n (t, s) ⟨ht, hs⟩)
      (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (5 / 8 : ℝ) < 1)).const_mul (D 0)).div_const _)
  obtain ⟨_, _, hcDP, hcDM, hdP⟩ := hstep hB_c hW_c hB₀_eq hdB_W
  set PP := plusTrace r₁ g₀P gbP (S_of B); set PM := minusTrace r₁ r₂ Eθ₀ B₀ Eb (S_of B)
  have hPP_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ PP q.1 q.2) Q :=
    contDiffOn_one_rect_of_partials hT₀ hr ((hS_cont hB_c).sub hcDP) hcDP
      (fun t ht r hr_m ↦ (hdP t ht r hr_m).2.1) (fun t ht r hr_m ↦ (hdP t ht r hr_m).1)
  have hPM_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ PM q.1 q.2) Q :=
    contDiffOn_one_rect_of_partials hT₀ hr ((hS_cont hB_c).sub hcDM) hcDM.neg
      (fun t ht r hr_m ↦ (hdP t ht r hr_m).2.2.2) (fun t ht r hr_m ↦ (hdP t ht r hr_m).2.2.1)
  exact ⟨B, plusDerivR r₁ g₀P' gbP' (S_of B) (Ss_of W),
    fun t r ↦ plusDerivR r₁ g₀M' gbM' (fun τ s ↦ S_of B τ (r₁ + r₂ - s))
      (fun τ s ↦ -Ss_of W τ (r₁ + r₂ - s)) t (r₁ + r₂ - r),
    hPP_c1, hPM_c1, hzP, hzM, hB₀_eq, hB_fix, hdP⟩

/-- Short-time reflected-wave $C^1$ Volterra solver for the coupled angular-magnetic Maxwell
subsystem on $[0, T_0] \times [r_1, r_2]$ ($0 < r_1 < r_2$,
$0 < T_0 \le \min(\frac{r_2 - r_1}{2}, \frac{r_1}{4})$) under `HasCornerCompatibility` and
$J_\theta(0, r_1) = J_\theta(0, r_2) = 0$. -/
theorem exists_linear_maxwell_solution {r₁ r₂ T₀ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀)
    (hT_le : T₀ ≤ min ((r₂ - r₁) / 2) (r₁ / 4))
    {Eθ₀ B₀ : ℝ → ℝ} {Eb Jθ : ℝ → ℝ → ℝ}
    (hEθ₀ : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂)) (hB₀ : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂))
    (hEb₁ : ContDiffOn ℝ 1 (fun t ↦ Eb t r₁) (Icc 0 T₀))
    (hEb₂ : ContDiffOn ℝ 1 (fun t ↦ Eb t r₂) (Icc 0 T₀))
    (hcompat : HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb)
    (hJθ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Jθ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hJθ_bdry : Jθ 0 r₁ = 0 ∧ Jθ 0 r₂ = 0) :
    ∃ Eθ B : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂) ∧
      (∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) ∧ (∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r) ∧
      (∀ t ∈ Icc 0 T₀, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂) ∧
      (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
        derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T₀) t =
          -derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r - Jθ t r) ∧
      (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
        derivWithin (fun τ ↦ B τ r) (Icc 0 T₀) t =
          -(1 / r) * derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r) := by
  obtain ⟨B, dPP, dPM, hPP_c1, hPM_c1, hzP, hzM, hB₀_eq, hB_fix, hdP⟩ :=
    exists_volterra_fixed_point hr₁ hr hT₀ hT_le hEθ₀ hB₀ hEb₁ hEb₂ hcompat hJθ hJθ_bdry
  set Q := Icc 0 T₀ ×ˢ Icc r₁ r₂
  have hT_half : T₀ ≤ (r₂ - r₁) / 2 := hT_le.trans (min_le_left _ _)
  have hUT := uniqueDiffOn_Icc hT₀; have hUr := uniqueDiffOn_Icc hr
  have h2r_ne : ∀ q ∈ Q, 2 * q.2 ≠ 0 := fun _ hq ↦ by linarith [hr₁, hq.2.1]
  let S := fun τ s ↦ B τ s - s * Jθ τ s
  set PP := plusTrace r₁ (plusInit Eθ₀ B₀) (plusBdry r₁ Eθ₀ B₀ Eb) S
  set PM := minusTrace r₁ r₂ Eθ₀ B₀ Eb S
  let Eθ : ℝ → ℝ → ℝ := fun t r ↦ (PP t r + PM t r) / (2 * r)
  refine ⟨Eθ, B, (hPP_c1.add hPM_c1).div (contDiffOn_const.mul contDiffOn_snd) h2r_ne,
    ((hPP_c1.sub hPM_c1).div (contDiffOn_const.mul contDiffOn_snd) h2r_ne).congr
      (fun q hq ↦ hB_fix q.1 hq.1 q.2 hq.2),
    fun r hr_m ↦ ?_, hB₀_eq, fun t ht ↦ ?_, fun t ht r hr_m ↦ ?_, fun t ht r hr_m ↦ ?_⟩
  · have hu1 : 0 - r + r₁ ≤ 0 := by linarith [hr_m.1]
    have hu2 : 0 - (r₁ + r₂ - r) + r₁ ≤ 0 := by linarith [hr_m.2]
    dsimp only [Eθ, PP, PM, minusTrace]
    rw [plusTrace_apply, plusTrace_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hu1 h, max_eq_left hu1,
      ite_eq_left_iff.mpr fun h ↦ absurd hu2 h, max_eq_left hu2]
    dsimp only [plusInit, minusInit]
    simp only [integral_same, sub_zero, add_zero, show r₁ + r₂ - (r₁ + r₂ - r) = r by ring]
    field_simp [(hr₁.trans_le hr_m.1).ne']; ring
  · have hu : t - r₂ + r₁ ≤ 0 := by linarith [ht.2, hT_half, hr]
    constructor
    · dsimp only [Eθ, PP, PM, minusTrace]
      rw [plusTrace_apply, plusTrace_apply,
        show t - r₁ + r₁ = t by ring, max_eq_right ht.1, integral_same, add_zero,
        show r₁ + r₂ - r₁ = r₂ by ring, ite_eq_left_iff.mpr fun h ↦ absurd hu h, max_eq_left hu,
        integral_same, sub_zero,
        ite_eq_right_iff.mpr fun hle ↦ by
          rw [show t = 0 by linarith [ht.1], sub_zero]; exact hzP,
        integral_congr fun τ _ ↦ congrArg (S τ)
          (by ring : r₁ + r₂ - (r₂ - t + τ) = r₁ + t - τ)]
      dsimp only [plusBdry]; rw [show r₁ + r₂ - (r₂ - t) = r₁ + t by ring]
      field_simp [hr₁.ne']; ring
    · dsimp only [Eθ, PP, PM, minusTrace]
      rw [plusTrace_apply, plusTrace_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hu h, max_eq_left hu, integral_same, sub_zero,
        show r₁ + r₂ - r₂ = r₁ by ring, show t - r₁ + r₁ = t by ring, max_eq_right ht.1,
        integral_same, add_zero,
        ite_eq_right_iff.mpr fun hle ↦ by
          rw [show t = 0 by linarith [ht.1], sub_zero]; exact hzM,
        integral_congr fun τ _ ↦ congrArg (S τ)
          (by ring : r₁ + r₂ - (r₁ + t - τ) = r₂ - t + τ)]
      dsimp only [minusBdry]; field_simp [(hr₁.trans hr).ne']; ring
  · obtain ⟨hd1, hd2, hd3, hd4⟩ := hdP t ht r hr_m
    have hr_ne : r ≠ 0 := (hr₁.trans_le hr_m.1).ne'
    have hdt_Eθ : derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T₀) t = _ :=
      (((hd2.add hd4).div_const (2 * r)).congr (f₁ := fun τ ↦ Eθ τ r)
        (fun _ _ ↦ rfl) rfl).derivWithin (hUT t ht)
    have hdr_B : derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r = _ :=
      (((hd1.sub hd3).div (by simpa using (hasDerivWithinAt_id r (Icc r₁ r₂)).const_mul 2)
        (mul_ne_zero two_ne_zero hr_ne)).congr (f₁ := fun s ↦ B t s)
        (fun s hs ↦ hB_fix t ht s hs) (hB_fix t ht r hr_m)).derivWithin (hUr r hr_m)
    rw [hdt_Eθ, hdr_B]; dsimp only [Pi.sub_apply, S]
    rw [hB_fix t ht r hr_m]; field_simp [hr_ne]; ring
  · obtain ⟨hd1, hd2, hd3, hd4⟩ := hdP t ht r hr_m
    have hr_ne : r ≠ 0 := (hr₁.trans_le hr_m.1).ne'
    have hdt_B : derivWithin (fun τ ↦ B τ r) (Icc 0 T₀) t = _ :=
      (((hd2.sub hd4).div_const (2 * r)).congr (f₁ := fun τ ↦ B τ r)
        (fun τ hτ ↦ hB_fix τ hτ r hr_m) (hB_fix t ht r hr_m)).derivWithin (hUT t ht)
    have hdr_rEθ : derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r = _ :=
      (((hd1.add hd3).div_const 2).congr (f₁ := fun s ↦ s * Eθ t s)
        (fun s hs ↦ by dsimp [Eθ]; field_simp [(hr₁.trans_le hs.1).ne'])
        (by dsimp [Eθ]; field_simp [hr_ne])).derivWithin (hUr r hr_m)
    rw [hdt_B, hdr_rEθ]; field_simp [hr_ne]; ring

/-- Full short-time linear Maxwell initial-boundary solver combining `linearRadialElectric` and
`exists_linear_maxwell_solution` under the continuity equation, zero inner radial flux, corner
compatibility, and vanishing boundary angular current at $t = 0$. -/
theorem exists_linear_maxwell_ibvp_solution {r₁ r₂ T₀ lam : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀)
    (hT_le : T₀ ≤ min ((r₂ - r₁) / 2) (r₁ / 4))
    {Eθ₀ B₀ : ℝ → ℝ} {Eb ρ Jr Jθ : ℝ → ℝ → ℝ}
    (hEθ₀ : ContDiffOn ℝ 1 Eθ₀ (Icc r₁ r₂)) (hB₀ : ContDiffOn ℝ 1 B₀ (Icc r₁ r₂))
    (hEb₁ : ContDiffOn ℝ 1 (fun t ↦ Eb t r₁) (Icc 0 T₀))
    (hEb₂ : ContDiffOn ℝ 1 (fun t ↦ Eb t r₂) (Icc 0 T₀))
    (hcompat : HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb)
    (hρ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ρ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hJr : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Jr q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hJθ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Jθ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hcont_eq : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ ρ τ r) (Icc 0 T₀) t +
        (1 / r) * derivWithin (fun s ↦ s * Jr t s) (Icc r₁ r₂) r = 0)
    (hJr_r₁ : ∀ t ∈ Icc 0 T₀, Jr t r₁ = 0)
    (hJθ_bdry : Jθ 0 r₁ = 0 ∧ Jθ 0 r₂ = 0) :
    ∃ Eθ B : ℝ → ℝ → ℝ,
      IsLinearMaxwellSolutionOn r₁ r₂ T₀ ρ Jr Jθ (linearRadialElectric r₁ lam ρ) Eθ B ∧
      linearRadialElectric r₁ lam ρ 0 r₁ = lam ∧
      (∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) ∧ (∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r) ∧
      (∀ t ∈ Icc 0 T₀, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂) := by
  obtain ⟨hEr_c1, hEr_0, hGauss, hAmp_r⟩ :=
    linearRadialElectric_solves_gauss_ampere hr₁ hr hT₀ hρ hJr hcont_eq hJr_r₁
  obtain ⟨Eθ, B, hEθ_c1, hB_c1, hEθ₀_eq, hB₀_eq, hEb_eq, hAmp_θ, hFar⟩ :=
    exists_linear_maxwell_solution hr₁ hr hT₀ hT_le hEθ₀ hB₀ hEb₁ hEb₂ hcompat hJθ hJθ_bdry
  exact ⟨Eθ, B, isLinearMaxwellSolutionOn_iff.mpr
    ⟨hEr_c1, hEθ_c1, hB_c1, hGauss, hAmp_r, hAmp_θ, hFar⟩, hEr_0, hEθ₀_eq, hB₀_eq, hEb_eq⟩

/-! ### 3. Characteristic representation, quantitative $C^0$ stability, and uniqueness -/

private lemma linear_maxwell_char_eq {r₁ r₂ T₀ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀) (hT_half : T₀ ≤ (r₂ - r₁) / 2)
    {Eθ₀ B₀ : ℝ → ℝ} {Eb Jθ Eθ B : ℝ → ℝ → ℝ}
    (hEθ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hB : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hEθ₀ : ∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) (hB₀ : ∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r)
    (hEb : ∀ t ∈ Icc 0 T₀, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    (hAmp : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T₀) t =
        -derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r - Jθ t r)
    (hFar : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ B τ r) (Icc 0 T₀) t =
        -(1 / r) * derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r) :
    let S := fun τ s ↦ B τ s - s * Jθ τ s
    ContinuousOn (fun q : ℝ × ℝ ↦ S q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂) ∧
    ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      r * (Eθ t r + B t r) = plusTrace r₁ (plusInit Eθ₀ B₀) (plusBdry r₁ Eθ₀ B₀ Eb) S t r ∧
      r * (Eθ t r - B t r) = minusTrace r₁ r₂ Eθ₀ B₀ Eb S t r := by
  set Q : Set (ℝ × ℝ) := Icc 0 T₀ ×ˢ Icc r₁ r₂
  have hUT := uniqueDiffOn_Icc hT₀; have hUr := uniqueDiffOn_Icc hr
  obtain ⟨hEθt_c, _, hdEθ_t, _⟩ := partials_of_contDiffOn_rect hT₀ hr hEθ
  obtain ⟨_, hBr_c, hdB_t, hdB_r⟩ := partials_of_contDiffOn_rect hT₀ hr hB
  obtain ⟨_, _, _, hdrEθ⟩ := partials_of_contDiffOn_rect (u := fun τ s ↦ s * Eθ τ s) hT₀ hr
    (contDiffOn_snd.mul hEθ)
  have hJθ_c : ContinuousOn (fun q : ℝ × ℝ ↦ Jθ q.1 q.2) Q :=
    (hBr_c.neg.sub hEθt_c).congr fun q hq ↦ by
      change Jθ q.1 q.2 = -derivWithin (fun s ↦ B q.1 s) (Icc r₁ r₂) q.2 -
        derivWithin (fun τ ↦ Eθ τ q.2) (Icc 0 T₀) q.1
      linarith [hAmp q.1 hq.1 q.2 hq.2]
  intro S
  have hS_c : ContinuousOn (fun q : ℝ × ℝ ↦ S q.1 q.2) Q :=
    hB.continuousOn.sub (continuousOn_snd.mul hJθ_c)
  let PP : ℝ → ℝ → ℝ := fun τ s ↦ s * (Eθ τ s + B τ s)
  let PM : ℝ → ℝ → ℝ := fun τ s ↦ s * (Eθ τ s - B τ s)
  have hray : ∀ {u : ℝ → ℝ → ℝ} (σ : ℝ),
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2) Q →
      (∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂,
        derivWithin (fun τ' ↦ u τ' s) (Icc 0 T₀) τ +
          σ * derivWithin (fun y ↦ u τ y) (Icc r₁ r₂) s = S τ s) →
      ∀ a b c, 0 ≤ a → a ≤ b → b ≤ T₀ → (∀ τ ∈ Icc a b, c + σ * τ ∈ Icc r₁ r₂) →
        u b (c + σ * b) - u a (c + σ * a) = ∫ τ in a..b, S τ (c + σ * τ) := by
    intro u σ hu hpde a b c ha hab hb hc
    have hd := hasDerivWithinAt_along_char (σ := σ) hT₀ hr ha hb hc hu
    exact (integral_eq_sub_of_hasDerivAt_of_le hab
      (hu.continuousOn.comp (continuousOn_id.prodMk
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)))
        fun τ hτ ↦ ⟨⟨ha.trans hτ.1, hτ.2.trans hb⟩, hc τ hτ⟩)
      (fun τ hτ ↦ ((hd τ ⟨hτ.1.le, hτ.2.le⟩).congr_deriv
        (hpde τ ⟨ha.trans hτ.1.le, hτ.2.le.trans hb⟩ _ (hc τ ⟨hτ.1.le, hτ.2.le⟩))).hasDerivAt
        (Icc_mem_nhds hτ.1 hτ.2))
      ((hS_c.comp (continuousOn_id.prodMk
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))) fun τ hτ ↦ by
        have hτ' := uIcc_of_le hab ▸ hτ
        exact ⟨⟨ha.trans hτ'.1, hτ'.2.trans hb⟩, hc τ hτ'⟩).intervalIntegrable)).symm
  have hrayP := hray (u := PP) 1 (contDiffOn_snd.mul (hEθ.add hB)) fun τ hτ s hs ↦ by
    have hdt : derivWithin (fun τ' ↦ PP τ' s) (Icc 0 T₀) τ =
        s * (derivWithin (fun τ' ↦ Eθ τ' s) (Icc 0 T₀) τ +
          derivWithin (fun τ' ↦ B τ' s) (Icc 0 T₀) τ) :=
      (((hdEθ_t τ hτ s hs).add (hdB_t τ hτ s hs)).const_mul s).derivWithin (hUT τ hτ)
    have hdr : derivWithin (fun y ↦ PP τ y) (Icc r₁ r₂) s =
        derivWithin (fun y ↦ y * Eθ τ y) (Icc r₁ r₂) s +
          (1 * B τ s + s * derivWithin (fun y ↦ B τ y) (Icc r₁ r₂) s) :=
      (((hdrEθ τ hτ s hs).add ((hasDerivWithinAt_id s _).mul (hdB_r τ hτ s hs))).congr
        (fun y _ ↦ by dsimp [PP]; ring) (by dsimp [PP]; ring)).derivWithin (hUr s hs)
    have hf := hFar τ hτ s hs; field_simp [(hr₁.trans_le hs.1).ne'] at hf
    rw [hdt, hdr, hAmp τ hτ s hs]; dsimp [S]; linarith
  have hrayM := hray (u := PM) (-1) (contDiffOn_snd.mul (hEθ.sub hB)) fun τ hτ s hs ↦ by
    have hdt : derivWithin (fun τ' ↦ PM τ' s) (Icc 0 T₀) τ =
        s * (derivWithin (fun τ' ↦ Eθ τ' s) (Icc 0 T₀) τ -
          derivWithin (fun τ' ↦ B τ' s) (Icc 0 T₀) τ) :=
      (((hdEθ_t τ hτ s hs).sub (hdB_t τ hτ s hs)).const_mul s).derivWithin (hUT τ hτ)
    have hdr : derivWithin (fun y ↦ PM τ y) (Icc r₁ r₂) s =
        derivWithin (fun y ↦ y * Eθ τ y) (Icc r₁ r₂) s -
          (1 * B τ s + s * derivWithin (fun y ↦ B τ y) (Icc r₁ r₂) s) :=
      (((hdrEθ τ hτ s hs).sub ((hasDerivWithinAt_id s _).mul (hdB_r τ hτ s hs))).congr
        (fun y _ ↦ by dsimp [PM]; ring) (by dsimp [PM]; ring)).derivWithin (hUr s hs)
    have hf := hFar τ hτ s hs; field_simp [(hr₁.trans_le hs.1).ne'] at hf
    rw [hdt, hdr, hAmp τ hτ s hs]; dsimp [S]; linarith
  refine ⟨hS_c, fun t ht r hr_m ↦ ⟨?_, ?_⟩⟩
  · set t₁ := max 0 (t - r + r₁)
    have ht₁_0 : 0 ≤ t₁ := le_max_left _ _
    have ht₁_t : t₁ ≤ t := max_le ht.1 (by linarith [hr_m.1])
    have hr₁' := hrayP t₁ t (r - t) ht₁_0 ht₁_t ht.2 fun τ hτ ↦
      ⟨by linarith [hτ.1, le_max_right 0 (t - r + r₁)], by linarith [hτ.2, hr_m.2]⟩
    simp only [one_mul, show r - t + t = r by ring] at hr₁'
    rw [plusTrace_apply]
    change r * (Eθ t r + B t r) = ((if t - r + r₁ ≤ 0 then plusInit Eθ₀ B₀ (r - t)
      else plusBdry r₁ Eθ₀ B₀ Eb (t - r + r₁)) -
      ∫ τ in (0 : ℝ)..t₁, S τ (r₁ + t₁ - τ)) + ∫ τ in t₁..t, S τ (r - t + τ)
    split_ifs with hu
    · have ht₁_eq : t₁ = 0 := max_eq_left hu; rw [ht₁_eq] at hr₁' ⊢
      have hm : r - t ∈ Icc r₁ r₂ := ⟨by linarith, by linarith [ht.1, hr_m.2]⟩
      have h0 : PP 0 (r - t + 0) = plusInit Eθ₀ B₀ (r - t) := by
        dsimp [PP, plusInit]; rw [add_zero, hEθ₀ _ hm, hB₀ _ hm]
      rw [h0] at hr₁'; rw [integral_same, sub_zero]; dsimp [PP] at hr₁'; linarith
    · have ht₁_eq : t₁ = t - r + r₁ := max_eq_right (le_of_not_ge hu)
      have hr₂' := hrayM 0 t₁ (r₁ + t₁) le_rfl ht₁_0 (ht₁_t.trans ht.2) fun τ hτ ↦
        ⟨by linarith [hτ.2], by linarith [hτ.1, ht₁_t, ht.2, hT_half]⟩
      have hi₂ : (∫ τ in (0 : ℝ)..t₁, S τ (r₁ + t₁ + -1 * τ)) =
          ∫ τ in (0 : ℝ)..t₁, S τ (r₁ + t₁ - τ) :=
        integral_congr fun τ _ ↦ congrArg (S τ) (by ring)
      have hb₁ : PP t₁ (r - t + t₁) + PM t₁ (r₁ + t₁ + -1 * t₁) = 2 * r₁ * Eb t₁ r₁ := by
        rw [show r - t + t₁ = r₁ by linarith [ht₁_eq], show r₁ + t₁ + -1 * t₁ = r₁ by ring]
        dsimp [PP, PM]; rw [(hEb t₁ ⟨ht₁_0, ht₁_t.trans ht.2⟩).1]; ring
      have hm : r₁ + t₁ ∈ Icc r₁ r₂ := ⟨by linarith, by linarith [ht₁_t, ht.2, hT_half]⟩
      have h0 : PM 0 (r₁ + t₁ + -1 * 0) = minusInit Eθ₀ B₀ (r₁ + t₁) := by
        dsimp [PM, minusInit]; rw [mul_zero, add_zero, hEθ₀ _ hm, hB₀ _ hm]
      rw [h0, hi₂] at hr₂'; rw [← ht₁_eq]; dsimp [plusBdry]; dsimp [PP] at hr₁'; linarith
  · set u := t - r₂ + r; set t₂ := max 0 u
    have ht₂_0 : 0 ≤ t₂ := le_max_left _ _
    have ht₂_t : t₂ ≤ t := max_le ht.1 (by linarith [hr_m.2])
    have hr₁' := hrayM t₂ t (r + t) ht₂_0 ht₂_t ht.2 fun τ hτ ↦
      ⟨by linarith [hτ.2, hr_m.1], by linarith [hτ.1, le_max_right 0 u]⟩
    have hi₁ : (∫ τ in t₂..t, S τ (r + t + -1 * τ)) = ∫ τ in t₂..t, S τ (r + t - τ) :=
      integral_congr fun τ _ ↦ congrArg (S τ) (by ring)
    rw [show r + t + -1 * t = r by ring, hi₁] at hr₁'
    dsimp only [minusTrace]; rw [plusTrace_apply, show t - (r₁ + r₂ - r) + r₁ = u by ring]
    change r * (Eθ t r - B t r) = ((if u ≤ 0 then minusInit Eθ₀ B₀ (r₁ + r₂ - (r₁ + r₂ - r - t))
      else minusBdry r₂ Eθ₀ B₀ Eb u) - ∫ τ in (0 : ℝ)..t₂, S τ (r₁ + r₂ - (r₁ + t₂ - τ))) +
      ∫ τ in t₂..t, S τ (r₁ + r₂ - (r₁ + r₂ - r - t + τ))
    rw [integral_congr fun τ _ ↦ congrArg (S τ)
      (by ring : r₁ + r₂ - (r₁ + r₂ - r - t + τ) = r + t - τ)]
    split_ifs with hu
    · have ht₂_eq : t₂ = 0 := max_eq_left hu; rw [ht₂_eq] at hr₁' ⊢
      have hm : r + t ∈ Icc r₁ r₂ := ⟨by linarith [hr_m.1, ht.1], by linarith [hu]⟩
      have h0 : PM 0 (r + t + -1 * 0) = minusInit Eθ₀ B₀ (r₁ + r₂ - (r₁ + r₂ - r - t)) := by
        dsimp [PM, minusInit]
        rw [mul_zero, add_zero, show r₁ + r₂ - (r₁ + r₂ - r - t) = r + t by ring,
          hEθ₀ _ hm, hB₀ _ hm]
      rw [h0] at hr₁'; rw [integral_same, sub_zero]; dsimp [PM] at hr₁'; linarith
    · have ht₂_eq : t₂ = u := max_eq_right (le_of_not_ge hu)
      have hr₂' := hrayP 0 t₂ (r₂ - t₂) le_rfl ht₂_0 (ht₂_t.trans ht.2) fun τ hτ ↦
        ⟨by linarith [hτ.1, ht₂_t, ht.2, hT_half], by linarith [hτ.2]⟩
      simp only [one_mul] at hr₂'
      have hb₂ : PM t₂ (r + t + -1 * t₂) + PP t₂ (r₂ - t₂ + t₂) = 2 * r₂ * Eb t₂ r₂ := by
        rw [show r + t + -1 * t₂ = r₂ by linarith [ht₂_eq], show r₂ - t₂ + t₂ = r₂ by ring]
        dsimp [PP, PM]; rw [(hEb t₂ ⟨ht₂_0, ht₂_t.trans ht.2⟩).2]; ring
      have hm : r₂ - t₂ ∈ Icc r₁ r₂ := ⟨by linarith [ht₂_t, ht.2, hT_half], by linarith⟩
      have h0 : PP 0 (r₂ - t₂ + 0) = plusInit Eθ₀ B₀ (r₂ - t₂) := by
        dsimp [PP, plusInit]; rw [add_zero, hEθ₀ _ hm, hB₀ _ hm]
      rw [h0] at hr₂'
      rw [integral_congr fun τ _ ↦ congrArg (S τ)
          (by ring : r₁ + r₂ - (r₁ + t₂ - τ) = r₂ - t₂ + τ),
        ← ht₂_eq]; dsimp [minusBdry]; dsimp [PM] at hr₁'; linarith

/-- Explicit radial electric field representation for any classical solution of
`IsLinearMaxwellSolutionOn` with $E_r(0, r_1) = \lambda$ and $J_r(t, r_1) = 0$. -/
theorem radialElectric_eq_linearRadialElectric {r₁ r₂ T lam : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    {ρ Jr Jθ Er Eθ B : ℝ → ℝ → ℝ}
    (hsol : IsLinearMaxwellSolutionOn r₁ r₂ T ρ Jr Jθ Er Eθ B)
    (hlam : Er 0 r₁ = lam) (hJr_r₁ : ∀ t ∈ Icc 0 T, Jr t r₁ = 0)
    {t R : ℝ} (ht : t ∈ Icc 0 T) (hR : R ∈ Icc r₁ r₂) :
    Er t R = linearRadialElectric r₁ lam ρ t R := by
  obtain ⟨hEr, _, _, hGauss, hAmp_r, _, _⟩ := isLinearMaxwellSolutionOn_iff.mp hsol
  obtain ⟨_, _, hdt_Er, _⟩ := partials_of_contDiffOn_rect hT hr hEr
  obtain ⟨_, hrEr_c, _, hdr_rEr⟩ := partials_of_contDiffOn_rect (u := fun τ s ↦ s * Er τ s) hT hr
    (contDiffOn_snd.mul hEr)
  have hEr_r₁ : Er t r₁ = lam := by
    have hint := integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hEr.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hτ ↦ ⟨hτ, le_rfl, hr.le⟩).mono (Icc_subset_Icc_right ht.2))
      (fun τ hτ ↦ ((hdt_Er τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩ r₁ ⟨le_rfl, hr.le⟩).congr_deriv
        (by rw [hAmp_r τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩ r₁ ⟨le_rfl, hr.le⟩,
          hJr_r₁ τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩, neg_zero])).hasDerivAt
        (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, comp_apply, id_eq] at hint; linarith [hlam]
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hR.1
    (((contDiffOn_snd.mul hEr).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hs ↦ ⟨ht, hs⟩).mono (Icc_subset_Icc_right hR.2))
    (fun s hs ↦ (hdr_rEr t ht s ⟨hs.1.le, hs.2.le.trans hR.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le hR.2)))
    (((hrEr_c.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hs ↦ ⟨ht, hs⟩).mono (uIcc_subset_Icc ⟨le_rfl, hr.le⟩ hR)).intervalIntegrable)
  have hint_eq : (∫ s in r₁..R, derivWithin (fun y ↦ y * Er t y) (Icc r₁ r₂) s) =
      ∫ s in r₁..R, s * ρ t s :=
    integral_congr fun s hs ↦ by
      have hm := uIcc_subset_Icc ⟨le_rfl, hr.le⟩ hR hs
      have hg := hGauss t ht s hm; field_simp [(hr₁.trans_le hm.1).ne'] at hg; linarith
  simp only [comp_apply, id_eq] at hftc
  rw [hint_eq, hEr_r₁] at hftc
  rw [linearRadialElectric_apply]; field_simp [(hr₁.trans_le hR.1).ne']; linarith

/-- Quantitative $C^0$ source-stability bound for the radial electric field of two linear Maxwell
solutions sharing the inner boundary value $\lambda$ and zero inner radial flux. -/
theorem abs_sub_radialElectric_of_linear_maxwell_le {r₁ r₂ T lam Mρ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    {ρ₁ Jr₁ Jθ₁ Er₁ Eθ₁ B₁ ρ₂ Jr₂ Jθ₂ Er₂ Eθ₂ B₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsLinearMaxwellSolutionOn r₁ r₂ T ρ₁ Jr₁ Jθ₁ Er₁ Eθ₁ B₁)
    (hsol₂ : IsLinearMaxwellSolutionOn r₁ r₂ T ρ₂ Jr₂ Jθ₂ Er₂ Eθ₂ B₂)
    (hlam₁ : Er₁ 0 r₁ = lam) (hlam₂ : Er₂ 0 r₁ = lam)
    (hJr₁ : ∀ t ∈ Icc 0 T, Jr₁ t r₁ = 0) (hJr₂ : ∀ t ∈ Icc 0 T, Jr₂ t r₁ = 0)
    {t R : ℝ} (ht : t ∈ Icc 0 T) (hR : R ∈ Icc r₁ r₂)
    (hdiff : ∀ r ∈ Icc r₁ r₂, |ρ₁ t r - ρ₂ t r| ≤ Mρ) :
    |Er₁ t R - Er₂ t R| ≤ ((r₂ ^ 2 - r₁ ^ 2) / (2 * r₁)) * Mρ := by
  have hρ_cont : ∀ {ρ Jr Jθ Er Eθ B}, IsLinearMaxwellSolutionOn r₁ r₂ T ρ Jr Jθ Er Eθ B →
      ContinuousOn (ρ t) (Icc r₁ r₂) := by
    intro ρ Jr Jθ Er Eθ B hs
    obtain ⟨hEr, _, _, hG, _, _, _⟩ := isLinearMaxwellSolutionOn_iff.mp hs
    obtain ⟨_, hc, _, _⟩ := partials_of_contDiffOn_rect (u := fun τ s ↦ s * Er τ s) hT hr
      (contDiffOn_snd.mul hEr)
    exact ((continuousOn_const (c := (1 : ℝ)).div continuousOn_id
        (fun s (hs' : s ∈ Icc r₁ r₂) ↦ (hr₁.trans_le hs'.1).ne')).mul
      (hc.comp (continuousOn_const.prodMk continuousOn_id) fun _ hs' ↦ ⟨ht, hs'⟩)).congr
      fun s hs' ↦ (hG t ht s hs').symm
  rw [radialElectric_eq_linearRadialElectric hr₁ hr hT hsol₁ hlam₁ hJr₁ ht hR,
    radialElectric_eq_linearRadialElectric hr₁ hr hT hsol₂ hlam₂ hJr₂ ht hR]
  exact abs_sub_linearRadialElectric_le hr₁ hR (hρ_cont hsol₁) (hρ_cont hsol₂) hdiff

/-- Quantitative short-time $C^0$ source-stability estimate for $(E_\theta, B)$ on $[0, T_0]$
($0 < T_0 \le \min(\frac{r_2 - r_1}{2}, \frac{r_1}{2})$) for two linear Maxwell solutions with
matching initial and boundary data: $|E_{\theta,1} - E_{\theta,2}|, |B_1 - B_2| \le
\frac{2 r_2}{r_1} T_0 M_J$. -/
theorem abs_sub_angular_magnetic_of_linear_maxwell_le {r₁ r₂ T₀ MJ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀)
    (hT_le : T₀ ≤ min ((r₂ - r₁) / 2) (r₁ / 2))
    {Eθ₀ B₀ : ℝ → ℝ} {Eb : ℝ → ℝ → ℝ}
    {ρ₁ Jr₁ Jθ₁ Er₁ Eθ₁ B₁ ρ₂ Jr₂ Jθ₂ Er₂ Eθ₂ B₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsLinearMaxwellSolutionOn r₁ r₂ T₀ ρ₁ Jr₁ Jθ₁ Er₁ Eθ₁ B₁)
    (hsol₂ : IsLinearMaxwellSolutionOn r₁ r₂ T₀ ρ₂ Jr₂ Jθ₂ Er₂ Eθ₂ B₂)
    (hEθ₀₁ : ∀ r ∈ Icc r₁ r₂, Eθ₁ 0 r = Eθ₀ r) (hEθ₀₂ : ∀ r ∈ Icc r₁ r₂, Eθ₂ 0 r = Eθ₀ r)
    (hB₀₁ : ∀ r ∈ Icc r₁ r₂, B₁ 0 r = B₀ r) (hB₀₂ : ∀ r ∈ Icc r₁ r₂, B₂ 0 r = B₀ r)
    (hEb₁ : ∀ t ∈ Icc 0 T₀, Eθ₁ t r₁ = Eb t r₁ ∧ Eθ₁ t r₂ = Eb t r₂)
    (hEb₂ : ∀ t ∈ Icc 0 T₀, Eθ₂ t r₁ = Eb t r₁ ∧ Eθ₂ t r₂ = Eb t r₂)
    (hdiff : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, |Jθ₁ t r - Jθ₂ t r| ≤ MJ)
    {t r : ℝ} (ht : t ∈ Icc 0 T₀) (hr_mem : r ∈ Icc r₁ r₂) :
    |Eθ₁ t r - Eθ₂ t r| ≤ (2 * r₂ / r₁) * T₀ * MJ ∧
      |B₁ t r - B₂ t r| ≤ (2 * r₂ / r₁) * T₀ * MJ := by
  set Q : Set (ℝ × ℝ) := Icc 0 T₀ ×ˢ Icc r₁ r₂
  have hT_half : T₀ ≤ (r₂ - r₁) / 2 := hT_le.trans (min_le_left _ _)
  have hT_r₁ : T₀ ≤ r₁ / 2 := hT_le.trans (min_le_right _ _)
  obtain ⟨_, hEθ₁_c1, hB₁_c1, _, _, hAmp₁, hFar₁⟩ := isLinearMaxwellSolutionOn_iff.mp hsol₁
  obtain ⟨_, hEθ₂_c1, hB₂_c1, _, _, hAmp₂, hFar₂⟩ := isLinearMaxwellSolutionOn_iff.mp hsol₂
  obtain ⟨hS₁_c, hch₁⟩ := linear_maxwell_char_eq hr₁ hr hT₀ hT_half hEθ₁_c1 hB₁_c1
    hEθ₀₁ hB₀₁ hEb₁ hAmp₁ hFar₁
  obtain ⟨hS₂_c, hch₂⟩ := linear_maxwell_char_eq hr₁ hr hT₀ hT_half hEθ₂_c1 hB₂_c1
    hEθ₀₂ hB₀₂ hEb₂ hAmp₂ hFar₂
  have hQ_cp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_ne : Q.Nonempty := ⟨(0, r₁), ⟨le_rfl, hT₀.le⟩, ⟨le_rfl, hr.le⟩⟩
  have hMJ_nn : 0 ≤ MJ := (abs_nonneg _).trans (hdiff 0 ⟨le_rfl, hT₀.le⟩ r₁ ⟨le_rfl, hr.le⟩)
  set MB : ℝ := sSup ((fun q : ℝ × ℝ ↦ |B₁ q.1 q.2 - B₂ q.1 q.2|) '' Q)
  have hMB_le : ∀ q ∈ Q, |B₁ q.1 q.2 - B₂ q.1 q.2| ≤ MB := fun q hq ↦
    le_csSup (hQ_cp.bddAbove_image ((hB₁_c1.continuousOn.sub hB₂_c1.continuousOn).abs))
      ⟨q, hq, rfl⟩
  have hMB_nn : 0 ≤ MB := (abs_nonneg _).trans (hMB_le _ hQ_ne.some_mem)
  have href_q : Continuous (fun q : ℝ × ℝ ↦ (q.1, r₁ + r₂ - q.2)) :=
    continuous_fst.prodMk (continuous_const.sub continuous_snd)
  have href_m : MapsTo (fun q : ℝ × ℝ ↦ (q.1, r₁ + r₂ - q.2)) Q Q :=
    fun _ hq ↦ ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
  have hpt : ∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂,
      |Eθ₁ τ s - Eθ₂ τ s| ≤ (T₀ / r₁) * (MB + r₂ * MJ) ∧
      |B₁ τ s - B₂ τ s| ≤ (T₀ / r₁) * (MB + r₂ * MJ) := by
    intro τ hτ s hs
    have hS_bd : ∀ τ' ∈ Icc 0 τ, ∀ y ∈ Icc r₁ r₂,
        |(B₁ τ' y - y * Jθ₁ τ' y) - (B₂ τ' y - y * Jθ₂ τ' y)| ≤ MB + r₂ * MJ := by
      intro τ' hτ' y hy
      rw [show (B₁ τ' y - y * Jθ₁ τ' y) - (B₂ τ' y - y * Jθ₂ τ' y) =
        (B₁ τ' y - B₂ τ' y) - y * (Jθ₁ τ' y - Jθ₂ τ' y) by ring]
      have h1 := hMB_le (τ', y) ⟨⟨hτ'.1, hτ'.2.trans hτ.2⟩, hy⟩
      have h2 := mul_le_mul hy.2 (hdiff τ' ⟨hτ'.1, hτ'.2.trans hτ.2⟩ y hy)
        (abs_nonneg _) (hr₁.trans hr).le
      have htri := abs_sub (B₁ τ' y - B₂ τ' y) (y * (Jθ₁ τ' y - Jθ₂ τ' y))
      rw [abs_mul, abs_of_pos (hr₁.trans_le hy.1)] at htri; linarith
    obtain ⟨hc1P, hc1M⟩ := hch₁ τ hτ s hs; obtain ⟨hc2P, hc2M⟩ := hch₂ τ hτ s hs
    set dP := s * (Eθ₁ τ s + B₁ τ s) - s * (Eθ₂ τ s + B₂ τ s)
    set dM := s * (Eθ₁ τ s - B₁ τ s) - s * (Eθ₂ τ s - B₂ τ s)
    have hp1 : |dP| ≤ τ * (MB + r₂ * MJ) := by
      dsimp [dP]; rw [hc1P, hc2P]
      exact abs_plusTrace_sub_le hT_half hτ hs (plusInit Eθ₀ B₀) (plusBdry r₁ Eθ₀ B₀ Eb)
        hS₁_c hS₂_c hS_bd
    have hp2 : |dM| ≤ τ * (MB + r₂ * MJ) := by
      dsimp [dM]; rw [hc1M, hc2M]
      exact abs_plusTrace_sub_le (r := r₁ + r₂ - s)
        (S₁ := fun τ' y ↦ B₁ τ' (r₁ + r₂ - y) - (r₁ + r₂ - y) * Jθ₁ τ' (r₁ + r₂ - y))
        (S₂ := fun τ' y ↦ B₂ τ' (r₁ + r₂ - y) - (r₁ + r₂ - y) * Jθ₂ τ' (r₁ + r₂ - y))
        hT_half hτ ⟨by linarith [hs.2], by linarith [hs.1]⟩
        (fun y ↦ minusInit Eθ₀ B₀ (r₁ + r₂ - y)) (minusBdry r₂ Eθ₀ B₀ Eb)
        (hS₁_c.comp href_q.continuousOn href_m) (hS₂_c.comp href_q.continuousOn href_m)
        fun τ' hτ' y hy ↦ hS_bd τ' hτ' (r₁ + r₂ - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hs_pos : 0 < 2 * s := by linarith [hr₁, hs.1]
    have hs_ne : s ≠ 0 := (hr₁.trans_le hs.1).ne'
    have hscale : τ * (MB + r₂ * MJ) ≤ (T₀ / r₁) * (MB + r₂ * MJ) * s := by
      have hM_nn : 0 ≤ MB + r₂ * MJ := add_nonneg hMB_nn (mul_nonneg (hr₁.trans hr).le hMJ_nn)
      have := div_mul_cancel₀ T₀ hr₁.ne'
      nlinarith [mul_le_mul_of_nonneg_left hs.1
        (show 0 ≤ (T₀ / r₁) * (MB + r₂ * MJ) by positivity), hτ.2]
    constructor
    · rw [show Eθ₁ τ s - Eθ₂ τ s = (dP + dM) / (2 * s) by
          dsimp [dP, dM]; field_simp [hs_ne]; ring,
        abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]; linarith [abs_add_le dP dM]
    · rw [show B₁ τ s - B₂ τ s = (dP - dM) / (2 * s) by
          dsimp [dP, dM]; field_simp [hs_ne]; ring,
        abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]; linarith [abs_sub dP dM]
  have hMB_self : MB ≤ (T₀ / r₁) * (MB + r₂ * MJ) :=
    csSup_le (hQ_ne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact (hpt q.1 hq.1 q.2 hq.2).2)
  have hTr₁ : T₀ / r₁ ≤ 1 / 2 := (div_le_iff₀ hr₁).mpr (by linarith)
  have hMB_bd : MB ≤ (2 * r₂ / r₁) * T₀ * MJ := by
    have h1 : (T₀ / r₁) * (MB + r₂ * MJ) ≤ (1 / 2) * MB + (r₂ / r₁) * T₀ * MJ := by
      rw [show (T₀ / r₁) * (MB + r₂ * MJ) = (T₀ / r₁) * MB + (r₂ / r₁) * T₀ * MJ by ring]
      linarith [mul_le_mul_of_nonneg_right hTr₁ hMB_nn]
    linarith [show (2 * r₂ / r₁) * T₀ * MJ = 2 * ((r₂ / r₁) * T₀ * MJ) by ring]
  have hfin : (T₀ / r₁) * (MB + r₂ * MJ) ≤ (2 * r₂ / r₁) * T₀ * MJ := by
    have hMB_r₂ : MB ≤ r₂ * MJ := by
      have : (2 * r₂ / r₁) * T₀ ≤ r₂ := by
        rw [show (2 * r₂ / r₁) * T₀ = 2 * r₂ * (T₀ / r₁) by ring]; nlinarith [hr₁.trans hr]
      nlinarith
    linarith [mul_le_mul_of_nonneg_left (by linarith : MB + r₂ * MJ ≤ 2 * r₂ * MJ)
      (show 0 ≤ T₀ / r₁ by positivity),
      show (T₀ / r₁) * (2 * r₂ * MJ) = (2 * r₂ / r₁) * T₀ * MJ by ring]
  exact ⟨(hpt t ht r hr_mem).1.trans hfin, (hpt t ht r hr_mem).2.trans hfin⟩

/-- Uniqueness of classical linear axisymmetric Maxwell solutions on $[0, T_0]$
($0 < T_0 \le \min(\frac{r_2 - r_1}{2}, \frac{r_1}{2})$) for fixed densities
$(\rho, J_r, J_\theta)$ with $J_r(t, r_1) = 0$ and fixed initial-boundary data. -/
theorem linear_maxwell_unique_on_short_time {r₁ r₂ T₀ lam : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀)
    (hT_le : T₀ ≤ min ((r₂ - r₁) / 2) (r₁ / 2))
    {Eθ₀ B₀ : ℝ → ℝ} {Eb ρ Jr Jθ Er₁ Eθ₁ B₁ Er₂ Eθ₂ B₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsLinearMaxwellSolutionOn r₁ r₂ T₀ ρ Jr Jθ Er₁ Eθ₁ B₁)
    (hsol₂ : IsLinearMaxwellSolutionOn r₁ r₂ T₀ ρ Jr Jθ Er₂ Eθ₂ B₂)
    (hlam₁ : Er₁ 0 r₁ = lam) (hlam₂ : Er₂ 0 r₁ = lam)
    (hJr_r₁ : ∀ t ∈ Icc 0 T₀, Jr t r₁ = 0)
    (hEθ₀₁ : ∀ r ∈ Icc r₁ r₂, Eθ₁ 0 r = Eθ₀ r) (hEθ₀₂ : ∀ r ∈ Icc r₁ r₂, Eθ₂ 0 r = Eθ₀ r)
    (hB₀₁ : ∀ r ∈ Icc r₁ r₂, B₁ 0 r = B₀ r) (hB₀₂ : ∀ r ∈ Icc r₁ r₂, B₂ 0 r = B₀ r)
    (hEb₁ : ∀ t ∈ Icc 0 T₀, Eθ₁ t r₁ = Eb t r₁ ∧ Eθ₁ t r₂ = Eb t r₂)
    (hEb₂ : ∀ t ∈ Icc 0 T₀, Eθ₂ t r₁ = Eb t r₁ ∧ Eθ₂ t r₂ = Eb t r₂)
    {t r : ℝ} (ht : t ∈ Icc 0 T₀) (hr_mem : r ∈ Icc r₁ r₂) :
    Er₁ t r = Er₂ t r ∧ Eθ₁ t r = Eθ₂ t r ∧ B₁ t r = B₂ t r := by
  have hEr :=
    (radialElectric_eq_linearRadialElectric hr₁ hr hT₀ hsol₁ hlam₁ hJr_r₁ ht hr_mem).trans
      (radialElectric_eq_linearRadialElectric hr₁ hr hT₀ hsol₂ hlam₂ hJr_r₁ ht hr_mem).symm
  obtain ⟨hEθ, hB⟩ := abs_sub_angular_magnetic_of_linear_maxwell_le (MJ := 0) hr₁ hr hT₀ hT_le
    hsol₁ hsol₂ hEθ₀₁ hEθ₀₂ hB₀₁ hB₀₂ hEb₁ hEb₂ (fun _ _ _ _ ↦ by simp) ht hr_mem
  rw [mul_zero] at hEθ hB
  exact ⟨hEr, sub_eq_zero.mp (abs_nonpos_iff.mp hEθ), sub_eq_zero.mp (abs_nonpos_iff.mp hB)⟩

end Papers.arxiv_2111_04583
