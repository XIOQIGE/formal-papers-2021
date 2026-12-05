module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2101_05532.PoincareCharts

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2101_05532.ChartStability

/-!
# Chart Chetaev Instability, Center-Manifold Tangency, and Antipode Transfer

Chetaev instability engines on Euclidean charts and `poincareSphere`, damped-quotient and
backward-cone tangency theorems for trajectories approaching center manifolds, and time-reversal /
antipodal stability transfer lemmas supporting Appendix B (`arXiv:2101.05532v1`).

## Main declarations

* `Papers.arxiv_2101_05532.not_isLyapunovStable_zero_of_chetaev`,
  `Papers.arxiv_2101_05532.not_isSphereStableOn_of_chart_chetaev`.
* `Papers.arxiv_2101_05532.tendsto_quotient_of_damped_deriv`,
  `Papers.arxiv_2101_05532.tendsto_quotient_of_backward_cone`.
* `Papers.arxiv_2101_05532.isSphereAsymptoticallyStableOn_antipode_of_neg`,
  `Papers.arxiv_2101_05532.not_isSphereStableOn_of_neg_asymptoticallyStableOn`,
  `Papers.arxiv_2101_05532.not_isLyapunovStable_of_neg_locallyAsymptoticallyStable`.

## Source correspondence

* `openMM1.tex` Appendix B (lines 947--1039): local instability, tangency, and antipode bridges.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Asymptotics Filter Function Matrix Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

private lemma chetaev_no_bounded_sol {f : ℝ × ℝ → ℝ × ℝ} {W : ℝ × ℝ → ℝ}
    {W' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ} {D : ℝ × ℝ → ℝ}
    (hW0 : W 0 = 0) (hW : Continuous W) (hWd : ∀ u, HasFDerivAt W (W' u) u)
    (hD : Continuous D) (hD_nn : ∀ u, 0 ≤ D u) {r₀ c₀ : ℝ} (hc₀ : 0 < c₀)
    (hDpos : ∀ u, u ≠ 0 → ‖u‖ ≤ r₀ → 0 < D u)
    (hinc : ∀ u, ‖u‖ ≤ r₀ → D u ≤ W' u (f u))
    {u : ℝ → ℝ × ℝ} {σ : ℝ → ℝ} (hW_pos : 0 < W (u 0))
    (hu_bd : ∀ t ≥ 0, ‖u t‖ ≤ r₀) (hσ : ∀ t ≥ 0, c₀ ≤ σ t)
    (hu : ∀ t ∈ Ici 0, HasDerivWithinAt u (σ t • f (u t)) (Ici 0) t) : False := by
  let w₀ := W (u 0)
  have hw_ge : ∀ t ≥ 0, w₀ ≤ W (u t) := fun t ht ↦ by
    have hd : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun τ ↦ W (u τ))
        (σ s * W' (u s) (f (u s))) (Icc 0 t) s := fun s hs ↦
      ((hWd (u s)).comp_hasDerivWithinAt s ((hu s hs.1).mono
        (fun τ (hτ : τ ∈ Icc 0 t) ↦ hτ.1))).congr_deriv (by simp [map_smul, smul_eq_mul])
    exact monotone_Icc_of_deriv_nonneg hd (fun s hs ↦ mul_nonneg (hc₀.le.trans (hσ s hs.1))
      ((hD_nn (u s)).trans (hinc (u s) (hu_bd s hs.1)))) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  obtain ⟨y₀, hy₀, hmin⟩ := ((isCompact_closedBall (0 : ℝ × ℝ) r₀).inter_right
    (isClosed_le continuous_const hW)).exists_isMinOn
    ⟨u 0, mem_closedBall_zero_iff.mpr (hu_bd 0 le_rfl), show w₀ ≤ W (u 0) from le_rfl⟩
    hD.continuousOn
  have hy_ne : y₀ ≠ 0 := fun h0 ↦ by
    have hge : w₀ ≤ W y₀ := hy₀.2; simp [h0, hW0] at hge; linarith [hW_pos]
  let η := D y₀
  have hη : 0 < η := hDpos y₀ hy_ne (mem_closedBall_zero_iff.mp hy₀.1)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ) r₀).exists_bound_of_continuousOn
    hW.continuousOn
  let T : ℝ := (max M w₀ - w₀) / (c₀ * η) + 1
  have hT : 0 < T := by
    have : 0 ≤ max M w₀ - w₀ := sub_nonneg.mpr (le_max_right _ _); dsimp only [T]; positivity
  have hgd : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ W (u τ) - c₀ * η * τ)
      (σ s * W' (u s) (f (u s)) - c₀ * η) (Icc 0 T) s := fun s hs ↦
    (((hWd (u s)).comp_hasDerivWithinAt s ((hu s hs.1).mono
      (fun τ (hτ : τ ∈ Icc 0 T) ↦ hτ.1))).congr_deriv (by simp [map_smul, smul_eq_mul])).sub
      (((hasDerivAt_id s).const_mul (c₀ * η)).hasDerivWithinAt.congr_deriv (by ring))
  have hge := monotone_Icc_of_deriv_nonneg hgd (fun s hs ↦ by
    have hDs := hmin ⟨mem_closedBall_zero_iff.mpr (hu_bd s hs.1), hw_ge s hs.1⟩
    nlinarith [hDs.trans (hinc (u s) (hu_bd s hs.1)), hσ s hs.1])
    ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le
  have hmul : c₀ * η * T = max M w₀ - w₀ + c₀ * η := by
    dsimp only [T]; field_simp [(mul_pos hc₀ hη).ne']
  have hWT : W (u T) ≤ M := (le_abs_self _).trans
    (by simpa using hM (u T) (mem_closedBall_zero_iff.mpr (hu_bd T hT.le)))
  dsimp only at hge; linarith [le_max_left M w₀, mul_pos hc₀ hη]

lemma not_isLyapunovStable_zero_of_chetaev {f : ℝ × ℝ → ℝ × ℝ}
    (hlip : LocallyLipschitzOn univ f) {W : ℝ × ℝ → ℝ}
    {W' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ} {D : ℝ × ℝ → ℝ}
    (hW0 : W 0 = 0) (hW : Continuous W) (hWd : ∀ u, HasFDerivAt W (W' u) u)
    (hD : Continuous D) (hD_nn : ∀ u, 0 ≤ D u) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hDpos : ∀ u, u ≠ 0 → ‖u‖ ≤ r₀ → 0 < D u) (hinc : ∀ u, ‖u‖ ≤ r₀ → D u ≤ W' u (f u))
    (hseed : ∀ δ > 0, ∃ u₀, ‖u₀‖ < δ ∧ 0 < W u₀) :
    ¬ ODE.IsLyapunovStable f 0 := fun hstab ↦ by
  obtain ⟨δ, hδ, hstay⟩ := (ODE.isLyapunovStable_iff.mp hstab).2 (r₀ / 2) (half_pos hr₀)
  obtain ⟨u₀, hu₀, hWu₀⟩ := hseed δ hδ
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hlip (mem_univ u₀) with
    ⟨x, hx, _⟩ | ⟨Tmax, _, x, _, hxIco, _, hexit⟩
  · have hno : ∀ t ≥ 0, ‖x t‖ < r₀ / 2 := fun t ht ↦ by
      simpa [sub_zero] using hstay t ht x (hx.apply_zero.symm ▸ hx.restrict_Icc ht)
        (by simpa [hx.apply_zero, sub_zero] using hu₀) t ⟨ht, le_rfl⟩
    exact chetaev_no_bounded_sol hW0 hW hWd hD hD_nn one_pos hDpos hinc
      (by simpa [hx.apply_zero] using hWu₀)
      (fun t ht ↦ (hno t ht).le.trans (by linarith)) (fun _ _ ↦ le_rfl)
      (fun t ht ↦ by simpa using hx.hasDerivWithinAt ht)
  · obtain ⟨t₀, ht₀, hout⟩ :=
      hexit (closedBall 0 (r₀ / 2)) (isCompact_closedBall _ _) (subset_univ _)
    have hlt := hstay t₀ ht₀.1 x (hxIco.apply_zero.symm ▸ hxIco.restrict_Icc ht₀.1 ht₀.2)
      (by simpa [hxIco.apply_zero, sub_zero] using hu₀) t₀ ⟨ht₀.1, le_rfl⟩
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ (mem_closedBall_zero_iff.mpr (by simpa [sub_zero] using hlt.le))

lemma not_isSphereStableOn_of_chart_chetaev
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {X₀ : EuclideanSpace ℝ (Fin 3)}
    {proj : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ}
    {lift : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {coord : Fin 3}
    (hpos_c : 0 < X₀ coord) (hlift_zero : lift 0 = X₀) (hlift_cont : Continuous lift)
    (hproj_cont : ∀ X : EuclideanSpace ℝ (Fin 3), X coord ≠ 0 → ContinuousAt proj X)
    (hproj_X0 : proj X₀ = 0) (hproj_lift : ∀ u, proj (lift u) = u)
    (hex_glob : ∀ Y₀, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      γ 0 = Y₀ ∧ ∀ t : ℝ, HasDerivAt γ (F (γ t)) t)
    (hsphere : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t, HasDerivAt γ (F (γ t)) t) → γ 0 ∈ Ω →
      ∀ t, γ t ∈ poincareSphere)
    {f : ℝ × ℝ → ℝ × ℝ}
    (hconj : ∀ {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ t ∈ J, γ t ∈ poincareSphere) → (∀ t ∈ J, γ t coord ≠ 0) →
      (∀ t ∈ J, HasDerivWithinAt γ (F (γ t)) J t) →
      ∀ t ∈ J, HasDerivWithinAt (fun s ↦ proj (γ s)) ((γ t coord) • f (proj (γ t))) J t)
    {W : ℝ × ℝ → ℝ} {W' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ} {D : ℝ × ℝ → ℝ}
    (hW0 : W 0 = 0) (hW : Continuous W) (hWd : ∀ u, HasFDerivAt W (W' u) u)
    (hD : Continuous D) (hD_nn : ∀ u, 0 ≤ D u) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hDpos : ∀ u, u ≠ 0 → ‖u‖ ≤ r₀ → 0 < D u) (hinc : ∀ u, ‖u‖ ≤ r₀ → D u ≤ W' u (f u))
    (hseed : ∀ δ > 0, ∃ u₀, ‖u₀‖ < δ ∧ lift u₀ ∈ Ω ∧ 0 < W u₀) :
    ¬ IsSphereStableOn F Ω X₀ := by
  rw [isSphereStableOn_def]; rintro ⟨_, _, hstab⟩
  let c₀ := X₀ coord / 2
  have hc₀ : 0 < c₀ := half_pos hpos_c
  obtain ⟨η₁, hη₁, hp_lt⟩ := Metric.continuousAt_iff.mp (hproj_cont X₀ hpos_c.ne') r₀ hr₀
  obtain ⟨δ_s, hδ_s, hstay⟩ := hstab (min η₁ c₀) (lt_min hη₁ hc₀)
  obtain ⟨δ_u, hδ_u, hl_lt⟩ := Metric.continuous_iff.mp hlift_cont 0 δ_s hδ_s
  obtain ⟨u₀, hu₀_lt, hu₀_Ω, hWu₀⟩ := hseed δ_u hδ_u
  obtain ⟨γ, hγ0, hγ⟩ := hex_glob (lift u₀)
  have hY₀_lt : ‖γ 0 - X₀‖ < δ_s := by
    rw [hγ0, ← hlift_zero, ← dist_eq_norm]
    exact hl_lt u₀ (by simpa [dist_zero_right] using hu₀_lt)
  have hγ_stay := hstay γ hγ (hγ0 ▸ hu₀_Ω) hY₀_lt
  have hc_ge : ∀ t ≥ 0, c₀ ≤ γ t coord := fun t ht ↦ by
    have hlt : |(γ t - X₀) coord| < c₀ :=
      (PiLp.norm_apply_le (γ t - X₀) coord).trans_lt ((hγ_stay t ht).trans_le (min_le_right _ _))
    have hsub : (γ t - X₀) coord = γ t coord - X₀ coord := rfl
    dsimp only [c₀] at hlt ⊢; linarith [(abs_lt.mp (hsub ▸ hlt)).1]
  have hp_bd : ∀ t ≥ 0, ‖proj (γ t)‖ ≤ r₀ := fun t ht ↦ by
    have hd := hp_lt (by simpa [dist_eq_norm] using (hγ_stay t ht).trans_le (min_le_left _ _))
    simpa [hproj_X0, dist_zero_right] using hd.le
  exact chetaev_no_bounded_sol hW0 hW hWd hD hD_nn hc₀ hDpos hinc
    (by simpa [hγ0, hproj_lift] using hWu₀) hp_bd hc_ge
    (hconj (fun s (_ : s ∈ Ici 0) ↦ hsphere γ hγ (hγ0 ▸ hu₀_Ω) s)
      (fun s hs ↦ (hc₀.trans_le (hc_ge s hs)).ne') (fun s _ ↦ (hγ s).hasDerivWithinAt))

lemma tendsto_zero_of_sq_deriv_damped {T₀ α : ℝ} (hα : 0 < α) {q q' e : ℝ → ℝ}
    (hq : ∀ t ∈ Ici T₀, HasDerivWithinAt (fun s ↦ q s ^ 2) (q' t) (Ici T₀) t)
    (hle : ∀ t ≥ T₀, q' t ≤ -α * q t ^ 2 + e t) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto q atTop (𝓝 0) := by
  suffices hsq : Tendsto (fun t ↦ q t ^ 2) atTop (𝓝 0) by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hs := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hs
    exact hs.congr (fun t ↦ Real.sqrt_sq_eq_abs (q t))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp he (α * ε / 2) (by positivity)
  let a := max T₀ T₁
  have ha₀ : T₀ ≤ a := le_max_left _ _
  have hcont : ContinuousOn (fun s ↦ q s ^ 2) (Ici a) := fun s hs ↦
    ((hq s (ha₀.trans hs)).mono (Ici_subset_Ici.mpr ha₀)).continuousWithinAt
  have hd_Ici : ∀ s ∈ Ici a, HasDerivWithinAt (fun τ ↦ q τ ^ 2) (q' s) (Ici s) s :=
    fun s hs ↦ (hq s (ha₀.trans hs)).mono (Ici_subset_Ici.mpr (ha₀.trans hs))
  have haff : ∀ t ≥ a, q t ^ 2 ≤ q a ^ 2 * Real.exp (-α * (t - a)) + ε / 2 := fun t ht ↦ by
    have hb := ODE.le_affine_exp_of_hasDerivWithinAt_le hα hcont hd_Ici
      (fun s hs ↦ (hle s (ha₀.trans hs)).trans <| add_le_add_right
        ((le_abs_self _).trans (by
          simpa [dist_zero_right] using (hT₁ s ((le_max_right T₀ T₁).trans hs)).le)) _) ht
    have hdiv : α * ε / 2 / α = ε / 2 := by field_simp [hα.ne']
    rw [hdiv] at hb; nlinarith [hb, Real.exp_pos (-α * (t - a))]
  have hexp : Tendsto (fun t ↦ q a ^ 2 * Real.exp (-α * (t - a))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ -α * (t - a)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hα
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -a))))).congr
        fun t ↦ by dsimp only [Function.comp_apply, id_eq]; ring
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h1)
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hexp (ε / 2) (half_pos hε)
  refine ⟨max a T₂, fun t ht ↦ ?_⟩
  have h1 := haff t ((le_max_left _ _).trans ht)
  have h2 : q a ^ 2 * Real.exp (-α * (t - a)) < ε / 2 :=
    (le_abs_self _).trans_lt (by
      simpa [dist_zero_right] using hT₂ t ((le_max_right _ _).trans ht))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]; linarith

lemma tendsto_quotient_of_damped_deriv {α M : ℝ} (hα : 0 < α) (hM : 1 ≤ M)
    {w z w' z' : ℝ → ℝ} (hz_ne : ∀ t ≥ 0, z t ≠ 0) (hz0 : Tendsto z atTop (𝓝 0))
    (hw : ∀ t ∈ Ici 0, HasDerivWithinAt w (w' t) (Ici 0) t)
    (hz : ∀ t ∈ Ici 0, HasDerivWithinAt z (z' t) (Ici 0) t) {k : ℕ} (hk : 1 ≤ k)
    (hrel : ∀ t ≥ 0, |z t| ≤ 1 →
      |z t * w' t - w t * z' t + α * w t * z t| ≤ M * |z t| ^ 2 * |w t| + M * |z t| ^ (k + 2)) :
    Tendsto (fun t ↦ w t / z t) atTop (𝓝 0) := by
  let q : ℝ → ℝ := fun t ↦ w t / z t
  have hqd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ q s ^ 2)
      (2 * q t * ((z t * w' t - w t * z' t) / z t ^ 2)) (Ici 0) t := fun t ht ↦ by
    refine (((hw t ht).div (hz t ht) (hz_ne t ht)).pow 2).congr_deriv ?_
    change 2 * (w t / z t) ^ (2 - 1) * ((w' t * z t - w t * z' t) / z t ^ 2) =
      2 * (w t / z t) * ((z t * w' t - w t * z' t) / z t ^ 2); ring
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hz0 (min 1 (α / (4 * M)))
    (lt_min one_pos (by positivity))
  refine tendsto_zero_of_sq_deriv_damped (T₀ := max 0 T₀) (α := α) hα
    (e := fun t ↦ (2 * M ^ 2 / α) * z t ^ (2 * k))
    (fun t ht ↦ (hqd t ((le_max_left _ _).trans ht)).mono (Ici_subset_Ici.mpr (le_max_left _ _)))
    (fun t ht ↦ ?_)
    (by simpa [zero_pow (by omega : 2 * k ≠ 0)] using (hz0.pow (2 * k)).const_mul (2 * M ^ 2 / α))
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hne := hz_ne t ht0
  have hlt := hT₀ t ((le_max_right _ _).trans ht); rw [Real.dist_eq, sub_zero] at hlt
  have hdiv_id : 2 * q t * ((z t * w' t - w t * z' t) / z t ^ 2) =
      -2 * α * q t ^ 2 + 2 * q t * ((z t * w' t - w t * z' t + α * w t * z t) / z t ^ 2) := by
    dsimp only [q]; field_simp [hne]; ring
  rw [hdiv_id]
  have hb :=
    div_le_div_of_nonneg_right (hrel t ht0 (hlt.le.trans (min_le_left _ _))) (sq_nonneg (z t))
  have hb_rhs : (M * |z t| ^ 2 * |w t| + M * |z t| ^ (k + 2)) / z t ^ 2 =
      M * |z t| * |q t| + M * |z t| ^ k := by
    have hk2 : |z t| ^ (k + 2) = |z t| ^ 2 * |z t| ^ k := by
      rw [← pow_add, show 2 + k = k + 2 by omega]
    dsimp only [q]; rw [abs_div, ← sq_abs (z t), hk2]; field_simp [abs_ne_zero.mpr hne]
  rw [hb_rhs] at hb
  have hMz : 2 * M * |z t| ≤ α / 2 :=
    (mul_le_mul_of_nonneg_left (hlt.le.trans (min_le_right _ _)) (by positivity)).trans_eq
      (by field_simp [(by positivity : M ≠ 0)]; ring)
  have hrem : |2 * q t * ((z t * w' t - w t * z' t + α * w t * z t) / z t ^ 2)| ≤
      (α / 2) * q t ^ 2 + |q t| * (2 * M * |z t| ^ k) := by
    have hmul : |2 * q t * ((z t * w' t - w t * z' t + α * w t * z t) / z t ^ 2)| ≤
        2 * |q t| * (M * |z t| * |q t| + M * |z t| ^ k) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_div, abs_of_nonneg (sq_nonneg (z t))]; exact hb
    have hsq1 : 2 * M * |z t| * q t ^ 2 ≤ α / 2 * q t ^ 2 :=
      mul_le_mul_of_nonneg_right hMz (sq_nonneg (q t))
    nlinarith [sq_abs (q t)]
  have hy := young_abs_mul_le (a := q t) (b := 2 * M * |z t| ^ k) (ε := α / 2) (half_pos hα)
  have hp : (|z t| ^ k) ^ 2 = z t ^ (2 * k) := by
    rw [← pow_mul, mul_comm, Even.pow_abs ⟨k, by omega⟩]
  have hy_rhs : 1 / (4 * (α / 2)) * (2 * M * |z t| ^ k) ^ 2 = 2 * M ^ 2 / α * z t ^ (2 * k) := by
    rw [mul_pow, hp]; field_simp [hα.ne']; ring
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * M * |z t| ^ k)] at hy
  linarith [le_abs_self (2 * q t * ((z t * w' t - w t * z' t + α * w t * z t) / z t ^ 2))]

lemma tendsto_quotient_of_backward_cone {α M : ℝ} (hα : 0 < α) (hM : 1 ≤ M)
    {w z w' z' : ℝ → ℝ} (hz_ne : ∀ s ≥ 0, z s ≠ 0)
    (hw0 : Tendsto w atTop (𝓝 0)) (hz0 : Tendsto z atTop (𝓝 0))
    (hw : ∀ s ∈ Ici 0, HasDerivWithinAt w (w' s) (Ici 0) s)
    (hz : ∀ s ∈ Ici 0, HasDerivWithinAt z (z' s) (Ici 0) s) {k : ℕ} (hk : 2 ≤ k)
    (hw_bd : ∀ s ≥ 0, |z s| ≤ 1 →
      |w' s - α * w s| ≤ M * (|w s| + |z s|) * |w s| + M * |z s| ^ (k + 1))
    (hz_bd : ∀ s ≥ 0, |z s| ≤ 1 → |z' s| ≤ M * |w s| * |z s| + M * |z s| ^ 2) :
    Tendsto (fun s ↦ w s / z s) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let ε₁ := min (ε / 2) 1
  have hε₁ : 0 < ε₁ := lt_min (half_pos hε) one_pos
  let φ : ℝ → ℝ := fun s ↦ w s ^ 2 - ε₁ ^ 2 * z s ^ 2
  have hφ0 : Tendsto φ atTop (𝓝 0) :=
    ((hw0.pow 2).sub ((hz0.pow 2).const_mul (ε₁ ^ 2))).trans_eq (by simp)
  let G : ℝ → ℝ := fun s ↦ M * (|w s| + |z s|) + (M / ε₁) * |z s| ^ k + M * |w s| + M * |z s|
  have hG0 : Tendsto G atTop (𝓝 0) :=
    ((((hw0.abs.add hz0.abs).const_mul M).add ((hz0.abs.pow k).const_mul (M / ε₁))).add
      (hw0.abs.const_mul M) |>.add (hz0.abs.const_mul M)).trans_eq
      (by simp [zero_pow (by omega : k ≠ 0)])
  obtain ⟨S₁, hS₁⟩ := Metric.tendsto_atTop.mp hz0 1 one_pos
  obtain ⟨S₂, hS₂⟩ := Metric.tendsto_atTop.mp hG0 α hα
  let S₀ := max 0 (max S₁ S₂)
  have hS0_0 : 0 ≤ S₀ := le_max_left _ _
  have hφ_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt φ
      (2 * w s * w' s - 2 * ε₁ ^ 2 * z s * z' s) (Ici 0) s := fun s hs ↦
    (((hw s hs).pow 2).sub (((hz s hs).pow 2).const_mul (ε₁ ^ 2))).congr_deriv (by ring)
  have hφ_nonneg_deriv : ∀ s ≥ S₀, 0 ≤ φ s → 0 ≤ 2 * w s * w' s - 2 * ε₁ ^ 2 * z s * z' s :=
    fun s hs hφs ↦ by
    have hs0 : 0 ≤ s := hS0_0.trans hs
    have hz1 : |z s| ≤ 1 := by
      simpa [Real.dist_eq] using
        (hS₁ s (((le_max_left _ _).trans (le_max_right _ _)).trans hs)).le
    have hGs : G s ≤ α := (le_abs_self _).trans <| by
      simpa [Real.dist_eq] using
        (hS₂ s (((le_max_right _ _).trans (le_max_right _ _)).trans hs)).le
    have hcone_sq : ε₁ ^ 2 * z s ^ 2 ≤ w s ^ 2 := by dsimp only [φ] at hφs; linarith
    have hcone : ε₁ * |z s| ≤ |w s| := by
      have h := Real.sqrt_le_sqrt hcone_sq
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε₁.le, Real.sqrt_sq_eq_abs,
        Real.sqrt_sq_eq_abs] at h
    have hz_div : |z s| ≤ |w s| / ε₁ := (le_div_iff₀ hε₁).mpr (by linarith)
    have h1 : |2 * w s * (w' s - α * w s)| ≤
        2 * (M * (|w s| + |z s|) + (M / ε₁) * |z s| ^ k) * w s ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (hw_bd s hs0 hz1) (by positivity : 0 ≤ 2 * |w s|)
      have hdiv : |w s| * |z s| ≤ w s ^ 2 / ε₁ :=
        (mul_le_mul_of_nonneg_left hz_div (abs_nonneg (w s))).trans_eq
          (by rw [mul_div_assoc', ← sq, sq_abs])
      calc |2 * w s * (w' s - α * w s)| = 2 * |w s| * |w' s - α * w s| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * |w s| * (M * (|w s| + |z s|) * |w s| + M * |z s| ^ (k + 1)) := hm
        _ = 2 * M * (|w s| + |z s|) * w s ^ 2 + 2 * M * |z s| ^ k * (|w s| * |z s|) := by
            rw [pow_succ, ← sq_abs (w s)]; ring
        _ ≤ 2 * M * (|w s| + |z s|) * w s ^ 2 + 2 * M * |z s| ^ k * (w s ^ 2 / ε₁) := by gcongr
        _ = _ := by ring
    have h2 : |2 * ε₁ ^ 2 * z s * z' s| ≤ 2 * (M * |w s| + M * |z s|) * w s ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (hz_bd s hs0 hz1)
        (by positivity : 0 ≤ 2 * ε₁ ^ 2 * |z s|)
      calc |2 * ε₁ ^ 2 * z s * z' s| = 2 * ε₁ ^ 2 * |z s| * |z' s| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_pow,
              abs_of_pos hε₁]
        _ ≤ 2 * ε₁ ^ 2 * |z s| * (M * |w s| * |z s| + M * |z s| ^ 2) := hm
        _ = 2 * M * |w s| * (ε₁ ^ 2 * z s ^ 2) + 2 * M * |z s| * (ε₁ ^ 2 * z s ^ 2) := by
            rw [← sq_abs (z s)]; ring
        _ ≤ 2 * M * |w s| * w s ^ 2 + 2 * M * |z s| * w s ^ 2 := by gcongr
        _ = _ := by ring
    have hsplit : 2 * w s * w' s - 2 * ε₁ ^ 2 * z s * z' s =
        2 * α * w s ^ 2 + 2 * w s * (w' s - α * w s) - 2 * ε₁ ^ 2 * z s * z' s := by ring
    rw [hsplit]
    have hGm := mul_le_mul_of_nonneg_right hGs (sq_nonneg (w s))
    dsimp only [G] at hGm; linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
  have hφ_le : ∀ s ≥ S₀, φ s ≤ 0 := fun s₁ hs₁ ↦ by
    by_contra hpos; push Not at hpos
    obtain ⟨S₃, hS₃⟩ := Metric.tendsto_atTop.mp hφ0 (φ s₁ / 2) (half_pos hpos)
    let T := max 1 (S₃ - s₁ + 1)
    have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hφT : φ (s₁ + T) < φ s₁ / 2 := (le_abs_self _).trans_lt <| by
      simpa [Real.dist_eq] using hS₃ (s₁ + T)
        (by dsimp only [T]; linarith [le_max_right 1 (S₃ - s₁ + 1)])
    let ψ : ℝ → ℝ := fun τ ↦ φ (s₁ + τ)
    have hψd : ∀ τ ∈ Icc 0 T, HasDerivWithinAt ψ
        (2 * w (s₁ + τ) * w' (s₁ + τ) - 2 * ε₁ ^ 2 * z (s₁ + τ) * z' (s₁ + τ)) (Icc 0 T) τ :=
      fun τ hτ ↦ ((hφ_d (s₁ + τ) (add_nonneg (hS0_0.trans hs₁) hτ.1)).scomp τ
        ((hasDerivAt_id τ).const_add s₁).hasDerivWithinAt
        (fun σ (hσ : σ ∈ Icc 0 T) ↦ add_nonneg (hS0_0.trans hs₁) hσ.1)).congr_deriv (by simp)
    have hcψ : ContinuousOn ψ (Icc 0 T) := fun τ hτ ↦ (hψd τ hτ).continuousWithinAt
    have h0_not : (0 : ℝ) ∉ Icc 0 T ∩ ψ ⁻¹' Iic (φ s₁ / 2) := fun h ↦ by
      have h2 := h.2; simp only [mem_preimage, mem_Iic, ψ, add_zero] at h2; linarith
    obtain ⟨τ₁, hτ₁B, hτ₁_pos, hlt⟩ := first_hit_closed_Icc
      (hcψ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
      h0_not ⟨T, ⟨hT.le, le_rfl⟩, hφT.le⟩
    have hsub : Icc 0 τ₁ ⊆ Icc 0 T := Icc_subset_Icc_right hτ₁B.1.2
    have hψ_ge_on : ∀ τ ∈ Ico 0 τ₁, φ s₁ / 2 ≤ ψ τ := fun τ hτ ↦
      le_of_not_gt fun hlt' ↦ hlt τ hτ ⟨hsub ⟨hτ.1, hτ.2.le⟩, hlt'.le⟩
    have hψ_τ₁ : φ s₁ / 2 ≤ ψ τ₁ := by
      have hnhds : Icc 0 T ∈ 𝓝[<] τ₁ := mem_nhdsLT_iff_exists_Ioo_subset.mpr
        ⟨0, hτ₁_pos, fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans hτ₁B.1.2⟩⟩
      exact ge_of_tendsto ((hcψ τ₁ hτ₁B.1).mono_left (nhdsWithin_le_iff.mpr hnhds))
        (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds hτ₁_pos)
          fun τ h1 h2 ↦ hψ_ge_on τ ⟨h1.le, h2⟩)
    have hle_end := monotone_Icc_of_deriv_nonneg (fun τ hτ ↦ (hψd τ (hsub hτ)).mono hsub)
      (fun τ hτ ↦ hφ_nonneg_deriv (s₁ + τ) (by linarith [hS0_0, hs₁, hτ.1]) <|
        (eq_or_lt_of_le hτ.2).elim (fun h ↦ h ▸ by linarith) fun h ↦ by
          linarith [hψ_ge_on τ ⟨hτ.1, h⟩])
      ⟨le_rfl, hτ₁_pos.le⟩ ⟨hτ₁_pos.le, le_rfl⟩ hτ₁_pos.le
    have hψ0 : ψ 0 = φ s₁ := by simp [ψ]
    have hτ₁_le : ψ τ₁ ≤ φ s₁ / 2 := hτ₁B.2
    linarith [hψ0]
  refine ⟨S₀, fun s hs ↦ ?_⟩
  have hsq : w s ^ 2 ≤ ε₁ ^ 2 * z s ^ 2 := by
    have hle := hφ_le s hs; dsimp only [φ] at hle; linarith
  have habs : |w s| ≤ ε₁ * |z s| := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hε₁.le, Real.sqrt_sq_eq_abs,
      Real.sqrt_sq_eq_abs] at h
  rw [Real.dist_eq, sub_zero, abs_div]
  exact ((div_le_iff₀ (abs_pos.mpr (hz_ne s (hS0_0.trans hs)))).mpr habs).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hε))

lemma isSphereAsymptoticallyStableOn_antipode_of_neg (r : ReactionRates)
    {X₀ : EuclideanSpace ℝ (Fin 3)}
    (h : IsSphereAsymptoticallyStableOn (fun X ↦ -r.sphereField X) poincareSphere X₀) :
    IsSphereAsymptoticallyStableOn r.sphereField poincareSphere (-X₀) := by
  rw [isSphereAsymptoticallyStableOn_def, isSphereStableOn_def] at h ⊢
  obtain ⟨⟨hmem, hF0, hstab⟩, δ_a, hδ_a, hattr⟩ := h
  have hneg_sol : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ t, HasDerivAt γ (r.sphereField (γ t)) t) →
      ∀ t, HasDerivAt (fun s ↦ -γ s) (-r.sphereField (-γ t)) t := fun hγ t ↦ by
    rw [r.sphereField_neg]; exact (hγ t).neg
  have hnorm_eq : ∀ Y : EuclideanSpace ℝ (Fin 3), ‖-Y - X₀‖ = ‖Y - -X₀‖ := fun Y ↦ by
    rw [← norm_neg (-Y - X₀)]; congr 1; abel
  refine ⟨⟨by rw [poincareSphere_def] at hmem ⊢; simpa using hmem,
    by rw [r.sphereField_neg]; exact neg_eq_zero.mp hF0, fun ε hε ↦ ?_⟩,
    δ_a, hδ_a, fun γ hγ hγ0 h0 ↦ ?_⟩
  · obtain ⟨δ, hδ, hs⟩ := hstab ε hε
    exact ⟨δ, hδ, fun γ hγ hγ0 h0 t ht ↦ by
      have hd := hs (fun s ↦ -γ s) (hneg_sol hγ)
        (by rw [poincareSphere_def] at hγ0 ⊢; simpa using hγ0) (by rwa [hnorm_eq]) t ht
      rwa [← hnorm_eq]⟩
  · simpa using (hattr (fun s ↦ -γ s) (hneg_sol hγ)
      (by rw [poincareSphere_def] at hγ0 ⊢; simpa using hγ0) (by rwa [hnorm_eq])).neg

lemma not_isSphereStableOn_of_neg_asymptoticallyStableOn (r : ReactionRates)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hasym : IsSphereAsymptoticallyStableOn (fun X ↦ -r.sphereField X) Ω X₀)
    (hinv : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3), (∀ t, HasDerivAt γ (r.sphereField (γ t)) t) →
      γ 0 ∈ Ω → ∀ t, γ t ∈ Ω)
    (hacc : ∀ δ > 0, ∃ Y ∈ Ω, Y ≠ X₀ ∧ ‖Y - X₀‖ < δ) :
    ¬ IsSphereStableOn r.sphereField Ω X₀ := by
  rw [isSphereStableOn_def]; rw [isSphereAsymptoticallyStableOn_def] at hasym
  rintro ⟨_, _, hstab⟩; obtain ⟨_, δ_a, hδ_a, hattr⟩ := hasym
  obtain ⟨Y₁, hY₁Ω, hY₁ne, hY₁lt⟩ := hacc δ_a hδ_a
  let ε₀ := ‖Y₁ - X₀‖
  have hε₀ : 0 < ε₀ := norm_sub_pos_iff.mpr hY₁ne
  obtain ⟨γ, hγ0, hγ, -, -⟩ := r.existsUnique_globalSolution_sphereField Y₁
  have htend := hattr (fun s ↦ γ (-s)) (fun t ↦
    ((hγ (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp))
    (by simpa [hγ0] using hY₁Ω) (by simpa [hγ0] using hY₁lt)
  obtain ⟨δ, hδ, hstay⟩ := hstab ε₀ hε₀
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend δ hδ
  let T₁ := max T 0
  have hlt := hstay (fun τ ↦ γ (τ - T₁)) (fun s ↦
    ((hγ (s - T₁)).scomp s ((hasDerivAt_id s).sub_const T₁)).congr_deriv (by simp))
    (by simpa using hinv γ hγ (hγ0 ▸ hY₁Ω) (-T₁))
    (by simpa [dist_eq_norm] using hT T₁ (le_max_left _ _)) T₁ (le_max_right _ _)
  simp only [sub_self, hγ0] at hlt; exact lt_irrefl ε₀ hlt

lemma not_isLyapunovStable_of_neg_locallyAsymptoticallyStable
    {f : ℝ × ℝ → ℝ × ℝ} (hlip : LocallyLipschitzOn univ f) {x₀ : ℝ × ℝ}
    (hasym : ODE.IsLocallyAsymptoticallyStable (fun x ↦ -f x) x₀) :
    ¬ ODE.IsLyapunovStable f x₀ := fun hstab ↦ by
  have hnlip : LocallyLipschitzOn univ (fun x ↦ -f x) := fun x hx ↦ by
    obtain ⟨K, U, hU, hL⟩ := @hlip x hx; exact ⟨K, U, hU, hL.neg⟩
  obtain ⟨hns, δ₂, hδ₂, hattr⟩ := ODE.isLocallyAsymptoticallyStable_iff.mp hasym
  obtain ⟨δ₁, hδ₁, htrap₁⟩ := (ODE.isLyapunovStable_iff.mp hns).2 1 one_pos
  let r := min δ₁ δ₂ / 2
  have hr : 0 < r := half_pos (lt_min hδ₁ hδ₂)
  have hr1 : r < δ₁ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _)
  have hr2 : r < δ₂ := (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _)
  let y₀ := (x₀.1 + r, x₀.2)
  have hy₀_norm : ‖y₀ - x₀‖ = r := by simp [y₀, Prod.norm_def, abs_of_pos hr, hr.le]
  obtain ⟨z, hz, -⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ hnlip
    (isCompact_closedBall x₀ 1) (subset_univ _) (mem_closedBall.mpr (by
      rw [dist_eq_norm, hy₀_norm]
      have h1 := htrap₁ 0 le_rfl (fun _ ↦ y₀) (ODE.IsLocalForwardODESol.of_zero rfl (mem_univ _))
        (by rwa [hy₀_norm]) 0 ⟨le_rfl, le_rfl⟩
      rw [hy₀_norm] at h1; exact h1.le))
    (fun T hT u hu t ht ↦ mem_closedBall.mpr <| by
      rw [dist_eq_norm]
      exact (htrap₁ T hT u (by rwa [hu.apply_zero]) (by rwa [hu.apply_zero, hy₀_norm]) t ht).le)
  have htend := hattr z (by rwa [hz.apply_zero]) (by rwa [hz.apply_zero, hy₀_norm])
  obtain ⟨δ, hδ, hstay⟩ := (ODE.isLyapunovStable_iff.mp hstab).2 r hr
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htend δ hδ
  let T₁ := max T 0
  have hT₁ : 0 ≤ T₁ := le_max_right _ _
  let x : ℝ → ℝ × ℝ := fun s ↦ z (T₁ - s)
  have hx : ODE.IsLocalForwardODESol f univ (x 0) T₁ x := ODE.isLocalForwardODESol_iff.mpr
    ⟨hT₁, rfl, fun _ _ ↦ mem_univ _,
      fun s hs ↦ (((hz.hasDerivWithinAt (show 0 ≤ T₁ - s by linarith [hs.2])).scomp s
        (((hasDerivAt_const s T₁).sub (hasDerivAt_id s)).hasDerivWithinAt)
        (fun τ (hτ : τ ∈ Icc 0 T₁) ↦ show 0 ≤ T₁ - τ by linarith [hτ.2])).congr_deriv
        (by simp [x]))⟩
  have hlt := hstay T₁ hT₁ x hx
    (by simpa [x, dist_eq_norm] using hT T₁ (le_max_left _ _)) T₁ ⟨hT₁, le_rfl⟩
  have hzxT : x T₁ = y₀ := by simp [x, hz.apply_zero]
  rw [hzxT, hy₀_norm] at hlt; exact lt_irrefl r hlt

lemma continuousAt_projChartU1 {X : EuclideanSpace ℝ (Fin 3)} (hX : X 0 ≠ 0) :
    ContinuousAt projChartU1 X := by
  have hc (i : Fin 3) : ContinuousAt (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y i) X :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt
  rw [show projChartU1 = fun Y : EuclideanSpace ℝ (Fin 3) ↦ (Y 1 / Y 0, Y 2 / Y 0) from
    funext projChartU1_def]
  exact ((hc 1).div (hc 0) hX).prodMk ((hc 2).div (hc 0) hX)

lemma continuousAt_projChartU2 {X : EuclideanSpace ℝ (Fin 3)} (hX : X 1 ≠ 0) :
    ContinuousAt projChartU2 X := by
  have hc (i : Fin 3) : ContinuousAt (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y i) X :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt
  rw [show projChartU2 = fun Y : EuclideanSpace ℝ (Fin 3) ↦ (Y 0 / Y 1, Y 2 / Y 1) from
    funext projChartU2_def]
  exact ((hc 0).div (hc 1) hX).prodMk ((hc 2).div (hc 1) hX)

lemma hasDerivWithinAt_projChartU1_of_neg_sphereField (r : ReactionRates)
    {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ∀ t ∈ J, γ t ∈ poincareSphere) (hpos : ∀ t ∈ J, γ t 0 ≠ 0)
    (hγ : ∀ t ∈ J, HasDerivWithinAt γ (-r.sphereField (γ t)) J t) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ projChartU1 (γ s))
      ((γ t 0) • (-r.poincareU1Field (projChartU1 (γ t)))) J t := by
  have h1 := r.hasDerivWithinAt_projChartU1_of_sphereField (J := Neg.neg ⁻¹' J)
    (γ := fun τ ↦ γ (-τ)) (fun τ hτ ↦ hS (-τ) hτ) (fun τ hτ ↦ hpos (-τ) hτ)
    (fun τ hτ ↦ ((hγ (-τ) hτ).scomp τ (hasDerivAt_neg τ).hasDerivWithinAt
      (fun s hs ↦ hs)).congr_deriv (by simp)) (show -t ∈ Neg.neg ⁻¹' J by simpa)
  exact ((h1.scomp t (hasDerivAt_neg t).hasDerivWithinAt
    (fun s hs ↦ show -s ∈ Neg.neg ⁻¹' J by simpa)).congr
      (fun _ _ ↦ by simp) (by simp)).congr_deriv (by simp)

lemma hasDerivWithinAt_projChartU2_of_neg_sphereField (r : ReactionRates)
    {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ∀ t ∈ J, γ t ∈ poincareSphere) (hpos : ∀ t ∈ J, γ t 1 ≠ 0)
    (hγ : ∀ t ∈ J, HasDerivWithinAt γ (-r.sphereField (γ t)) J t) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ projChartU2 (γ s))
      ((γ t 1) • (-r.poincareU2Field (projChartU2 (γ t)))) J t := by
  have h1 := r.hasDerivWithinAt_projChartU2_of_sphereField (J := Neg.neg ⁻¹' J)
    (γ := fun τ ↦ γ (-τ)) (fun τ hτ ↦ hS (-τ) hτ) (fun τ hτ ↦ hpos (-τ) hτ)
    (fun τ hτ ↦ ((hγ (-τ) hτ).scomp τ (hasDerivAt_neg τ).hasDerivWithinAt
      (fun s hs ↦ hs)).congr_deriv (by simp)) (show -t ∈ Neg.neg ⁻¹' J by simpa)
  exact ((h1.scomp t (hasDerivAt_neg t).hasDerivWithinAt
    (fun s hs ↦ show -s ∈ Neg.neg ⁻¹' J by simpa)).congr
      (fun _ _ ↦ by simp) (by simp)).congr_deriv (by simp)


end Papers.arxiv_2101_05532
