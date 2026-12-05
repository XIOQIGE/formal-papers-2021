module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefan Bilbao,
"Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter",
arXiv:2104.04376 (v1), https://arxiv.org/abs/2104.04376.
Original paper copyright (c) 2021 Stefan Bilbao, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2104_04376.Defs

import PaperLib.Analysis.ODE.GlobalLyapunov
import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# General Lyapunov and LaSalle Stability Criteria (`arXiv:2104.04376v1`)

This module formalizes the general Lyapunov and LaSalle stability criteria stated in Section 1 of
Stefan Bilbao, *Lyapunov Function for the Nonlinear Moog Voltage Controlled Filter*
(`arXiv:2104.04376v1`), bridging the paper's conditions `(C1)`–`(C4)` from
`Papers.arxiv_2104_04376.Defs` to both direct forward-orbit bounds and canonical `ODE` stability
predicates on proper real normed spaces.

## Main declarations

- `Papers.arxiv_2104_04376.antitoneOn_comp_of_isLyapunovC3`: nonincreasing behavior of `V ∘ x`
  along forward ODE solutions on `[0, ∞)` under `(C3)`.
- `Papers.arxiv_2104_04376.isLyapunovStable_of_isLyapunov` and
  `Papers.arxiv_2104_04376.lyapunovStable_of_isLyapunov`: Lyapunov stability at `0` under `(C1)`,
  `(C2)`, and `(C3)`, in canonical `ODE.IsLyapunovStable` form and `ε`–`δ` global forward solution
  form.
- `Papers.arxiv_2104_04376.tendsto_zero_of_isLyapunovC3_lasalle`,
  `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_univ_of_isLyapunovC3_lasalle`,
  `Papers.arxiv_2104_04376.globallyAsymptoticallyStable_of_isLyapunovC3_lasalle`, and
  `Papers.arxiv_2104_04376.tendsto_zero_of_isLyapunovC3Prime`: global attractivity and global
  asymptotic stability at `0` under `(C3)` + `(C4)` via LaSalle's invariance principle and under
  `(C3)'` + `(C4)`.
- `Papers.arxiv_2104_04376.globallyAsymptoticallyStable_of_isLyapunovC3Prime` and
  `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_univ_of_isLyapunovC3Prime`: global
  asymptotic stability at `0` under `(C1)`, `(C2)`, `(C3)'`, and `(C4)`, in both global forward
  orbit form and canonical `ODE.IsGloballyAsymptoticallyStableIn` form.
- `Papers.arxiv_2104_04376.isLocallyAsymptoticallyStable_of_isLyapunovC3Prime` and
  `Papers.arxiv_2104_04376.locallyAsymptoticallyStable_of_isLyapunovC3Prime`: local asymptotic
  stability at `0` under `(C1)`, `(C2)`, and `(C3)'` without radial unboundedness `(C4)`.

## Source correspondence

From `arxiv_techreport_vcf.tex` (Section 1, ``,
lines 76–90):
- Lyapunov stability under `(C1)`–`(C3)`:
  `Papers.arxiv_2104_04376.antitoneOn_comp_of_isLyapunovC3`,
  `Papers.arxiv_2104_04376.isLyapunovStable_of_isLyapunov`,
  `Papers.arxiv_2104_04376.lyapunovStable_of_isLyapunov`.
- Local asymptotic stability under `(C1)`, `(C2)`, and `(C3)'`:
  `Papers.arxiv_2104_04376.isLocallyAsymptoticallyStable_of_isLyapunovC3Prime`,
  `Papers.arxiv_2104_04376.locallyAsymptoticallyStable_of_isLyapunovC3Prime`.
- Asymptotic and global asymptotic stability under `(C3)`/`(C3)'` and `(C4)`:
  `Papers.arxiv_2104_04376.tendsto_zero_of_isLyapunovC3_lasalle`,
  `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_univ_of_isLyapunovC3_lasalle`,
  `Papers.arxiv_2104_04376.globallyAsymptoticallyStable_of_isLyapunovC3_lasalle`,
  `Papers.arxiv_2104_04376.tendsto_zero_of_isLyapunovC3Prime`,
  `Papers.arxiv_2104_04376.globallyAsymptoticallyStable_of_isLyapunovC3Prime`,
  `Papers.arxiv_2104_04376.isGloballyAsymptoticallyStableIn_univ_of_isLyapunovC3Prime`.

## Formalization notes

None in Section 1.
-/

public section

namespace Papers.arxiv_2104_04376

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Orbital Monotonicity and Lyapunov Stability under `(C1)`–`(C3)` -/

section LyapunovStability

/-- Along any forward solution of `\dot{x} = f(x)` with equilibrium `f 0 = 0`, non-strict
Lyapunov descent `(C3)` implies that `t ↦ V (x t)` is nonincreasing on `[0, ∞)`. -/
theorem antitoneOn_comp_of_isLyapunovC3
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {V : E → ℝ} {x : ℝ → E}
    (hV_diff : Differentiable ℝ V) (hf0 : f 0 = 0) (hC3 : IsLyapunovC3 f V)
    (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t) :
    AntitoneOn (V ∘ x) (Ici 0) := by
  intro s hs t _ hst
  have hVx_cont : ContinuousOn (V ∘ x) (Ici s) :=
    hV_diff.continuous.continuousOn.comp
      (fun r hr ↦ (hx r (hs.trans hr)).continuousAt.continuousWithinAt) (mapsTo_univ _ _)
  have hVx_deriv : ∀ r ∈ Ici s, HasDerivWithinAt (V ∘ x) ((fderiv ℝ V (x r)) (f (x r))) (Ici r) r :=
    fun r hr ↦
      ((hV_diff.differentiableAt (x := x r)).hasFDerivAt.comp_hasDerivAt r
        (hx r (hs.trans hr))).hasDerivWithinAt
  have hle : ∀ r ∈ Ici s, (fderiv ℝ V (x r)) (f (x r)) ≤ -0 * (V ∘ x) r := fun r _ ↦ by
    by_cases hxr : x r = 0
    · simp [hxr, hf0]
    · simpa using isLyapunovC3_iff.mp hC3 (x r) hxr
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hVx_cont hVx_deriv hle hst

/-- **Lyapunov stability theorem (canonical `ODE.IsLyapunovStable` form)**: on a proper real
normed space `E`, conditions `(C1)`, `(C2)`, and `(C3)` for a continuous differentiable function `V`
together with `f 0 = 0` imply `ODE.IsLyapunovStable f 0`. -/
theorem isLyapunovStable_of_isLyapunov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {V : E → ℝ}
    (hV_cont : Continuous V) (hV_diff : Differentiable ℝ V)
    (hC1 : IsLyapunovC1 V) (hC2 : IsLyapunovC2 V)
    (hf0 : f 0 = 0) (hC3 : IsLyapunovC3 f V) :
    ODE.IsLyapunovStable f 0 := by
  refine ODE.isLyapunovStable_iff.2 ⟨hf0, fun ε hε ↦ ?_⟩
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact ⟨1, one_pos, fun T _ x _ _ t _ ↦ by
      rw [Subsingleton.elim (x t - 0) 0, norm_zero]
      exact hε⟩
  · let S : Set E := sphere 0 ε
    have hS_comp : IsCompact S := isCompact_sphere 0 ε
    have hS_ne : S.Nonempty := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine ⟨(ε / ‖v‖) • v, ?_⟩
      simp only [S, mem_sphere_iff_norm, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hε hv_pos), div_mul_cancel₀ ε hv_pos.ne']
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hS_comp.exists_isMinOn hS_ne hV_cont.continuousOn
    have hz₀_ne : z₀ ≠ 0 := fun h ↦ by
      have : dist z₀ 0 = ε := mem_sphere.mp hz₀_mem
      rw [h, dist_self] at this
      linarith
    have hm_pos : 0 < V z₀ := isLyapunovC2_iff.mp hC2 z₀ hz₀_ne
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hV_cont.continuousAt (V z₀) hm_pos
    refine ⟨min δ₀ ε, lt_min hδ₀_pos hε, fun T _ x hx h0 t ht ↦ ?_⟩
    have hVx0 : V (x 0) < V z₀ := by
      have hdist : dist (x 0) 0 < δ₀ := by
        rw [dist_eq_norm]
        exact h0.trans_le (min_le_left _ _)
      have hlt := hδ₀ hdist
      rw [Real.dist_eq, isLyapunovC1_iff.mp hC1, sub_zero] at hlt
      exact (le_abs_self _).trans_lt hlt
    have hVle : ∀ s ∈ Icc 0 T, V (x s) ≤ V (x 0) := fun s hs ↦ by
      simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one, Function.comp_apply] using
        ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V ∘ x)
          (V' := fun r ↦ (fderiv ℝ V (x r)) (f (x r))) (lam := 0)
          (hV_cont.comp_continuousOn hx.continuousOn)
          (fun r hr ↦
            (hV_diff.differentiableAt (x := x r)).hasFDerivAt.comp_hasDerivWithinAt r
              (hx.hasDerivWithinAt_Ici hr))
          (fun r _ ↦ by
            by_cases hxr : x r = 0
            · simp [hxr, hf0]
            · simpa using isLyapunovC3_iff.mp hC3 (x r) hxr)
          hs
    by_contra hnot
    push Not at hnot
    have hφ_cont : ContinuousOn (fun s ↦ ‖x s - 0‖) (Icc 0 t) :=
      ((hx.continuousOn.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).norm
    have hmem_range : ε ∈ (fun s ↦ ‖x s - 0‖) '' Icc 0 t :=
      intermediate_value_Icc ht.1 hφ_cont ⟨(h0.trans_le (min_le_right _ _)).le, hnot⟩
    obtain ⟨s, hs, hs_eq⟩ := hmem_range
    have hs_sphere : x s ∈ S := by
      rw [mem_sphere_iff_norm]
      exact hs_eq
    have hmin_le : V z₀ ≤ V (x s) := hz₀_min hs_sphere
    have hs_le : V (x s) ≤ V (x 0) := hVle s ⟨hs.1, hs.2.trans ht.2⟩
    linarith

/-- **Lyapunov stability theorem**: if `V` satisfies `(C1)`–`(C3)` and `f 0 = 0`, then for every
`ε > 0` there exists `δ > 0` such that any forward solution starting with `‖x 0‖ < δ` satisfies
`‖x t‖ < ε` for all `t ≥ 0`. -/
theorem lyapunovStable_of_isLyapunov
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {V : E → ℝ}
    (hV_cont : Continuous V) (hV_diff : Differentiable ℝ V)
    (hC1 : IsLyapunovC1 V) (hC2 : IsLyapunovC2 V)
    (hf0 : f 0 = 0) (hC3 : IsLyapunovC3 f V) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E,
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hstab⟩ :=
    (isLyapunovStable_of_isLyapunov hV_cont hV_diff hC1 hC2 hf0 hC3).norm_lt_of_global hε
  refine ⟨δ, hδ, fun x hx h0 t ht ↦ ?_⟩
  have hsol : ODE.IsGlobalForwardODESol f univ (x 0) x :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hx s hs).hasDerivWithinAt⟩
  simpa only [sub_zero] using hstab x hsol (by simpa only [sub_zero] using h0) t ht

end LyapunovStability

/-! ### Global Attractivity and Global Asymptotic Stability under `(C3)`, `(C3)'`, and `(C4)` -/

section GlobalAsymptoticStability

/-- **LaSalle global attractivity theorem**: if `V` is `C¹`, satisfies `(C3)` and `(C4)`,
`f 0 = 0`, and no forward trajectory other than `0` remains inside
`{y | V y ≤ V (x 0) ∧ (fderiv ℝ V y) (f y) = 0}`, then `x t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_isLyapunovC3_lasalle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {V : E → ℝ}
    (hf_cont : Continuous f) (hV_cd : ContDiff ℝ 1 V)
    (hf0 : f 0 = 0) (hC3 : IsLyapunovC3 f V) (hC4 : IsLyapunovC4 V)
    {x : ℝ → E} (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t)
    (hinv : ∀ z : ℝ → E, (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
      (∀ t ≥ 0, z t ∈ {y : E | V y ≤ V (x 0) ∧ (fderiv ℝ V y) (f y) = 0}) → ∀ t ≥ 0, z t = 0) :
    Tendsto x atTop (𝓝 0) := by
  have hV_diff : Differentiable ℝ V := hV_cd.differentiable one_ne_zero
  let W : E → ℝ := fun y ↦ -((fderiv ℝ V y) (f y))
  have hW_cont : Continuous W := ((hV_cd.continuous_fderiv one_ne_zero).clm_apply hf_cont).neg
  have hW_nonneg : ∀ y : E, 0 ≤ W y := fun y ↦ by
    dsimp [W]
    by_cases hy : y = 0
    · simp [hy, hf0]
    · exact neg_nonneg.mpr (isLyapunovC3_iff.mp hC3 y hy)
  refine ODE.tendsto_of_lasalle_of_isBounded (W := W) (vd := fun t ↦ (fderiv ℝ V (x t)) (f (x t)))
    hf_cont hx hV_cd.continuous (hC4.isBounded_sublevel (V (x 0))) hW_cont hW_nonneg
    (fun t ht ↦ ((hV_diff.differentiableAt (x := x t)).hasFDerivAt.comp_hasDerivAt t
      (hx t ht)).hasDerivWithinAt)
    (fun t _ ↦ by simp [W])
    (fun z hz_deriv hz_in t ht ↦ hinv z hz_deriv (fun s hs ↦ by
      have hs_mem := hz_in s hs
      exact ⟨hs_mem.1, neg_eq_zero.mp hs_mem.2⟩) t ht)

/-- **Global attractivity under `(C3)'` and `(C4)`**: if `V` is `C¹` and satisfies `(C3)'` and
`(C4)` with `f 0 = 0`, then every forward solution `x` satisfies `x t → 0` as `t → ∞`. -/
theorem tendsto_zero_of_isLyapunovC3Prime
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {V : E → ℝ}
    (hf_cont : Continuous f) (hV_cd : ContDiff ℝ 1 V)
    (hf0 : f 0 = 0) (hC3p : IsLyapunovC3Prime f V) (hC4 : IsLyapunovC4 V)
    {x : ℝ → E} (hx : ∀ t ≥ 0, HasDerivAt x (f (x t)) t) :
    Tendsto x atTop (𝓝 0) := by
  refine tendsto_zero_of_isLyapunovC3_lasalle hf_cont hV_cd hf0 hC3p.isLyapunovC3 hC4 hx
    fun z _ hz_in t ht ↦ ?_
  by_contra hne
  have hlt : (fderiv ℝ V (z t)) (f (z t)) < 0 := isLyapunovC3Prime_iff.mp hC3p (z t) hne
  have heq : (fderiv ℝ V (z t)) (f (z t)) = 0 := (hz_in t ht).2
  linarith

/-- **Global asymptotic stability theorem**: if `V` is `C¹` and satisfies `(C1)`, `(C2)`, `(C3)'`,
and `(C4)` with `f 0 = 0`, then `0` is Lyapunov stable and globally attractive for `\dot{x} =
  f(x)`. -/
theorem globallyAsymptoticallyStable_of_isLyapunovC3Prime
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {V : E → ℝ}
    (hf_cont : Continuous f) (hV_cd : ContDiff ℝ 1 V)
    (hC1 : IsLyapunovC1 V) (hC2 : IsLyapunovC2 V)
    (hf0 : f 0 = 0) (hC3p : IsLyapunovC3Prime f V) (hC4 : IsLyapunovC4 V) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E,
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) ∧
    (∀ x : ℝ → E,
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → Tendsto x atTop (𝓝 0)) :=
  ⟨lyapunovStable_of_isLyapunov hV_cd.continuous (hV_cd.differentiable one_ne_zero)
      hC1 hC2 hf0 hC3p.isLyapunovC3,
    fun _ hx ↦ tendsto_zero_of_isLyapunovC3Prime hf_cont hV_cd hf0 hC3p hC4 hx⟩

/-- **Global asymptotic stability theorem (canonical `ODE.IsGloballyAsymptoticallyStableIn` form)**:
on a proper real normed space `E`, if `f` is locally Lipschitz on `Set.univ` with `f 0 = 0` and
`V` is `C¹` and satisfies `(C1)`, `(C2)`, `(C3)'`, and `(C4)`, then `0` is globally asymptotically
stable in `Set.univ`. -/
theorem isGloballyAsymptoticallyStableIn_univ_of_isLyapunovC3Prime
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {V : E → ℝ}
    (hf_lip : LocallyLipschitzOn Set.univ f) (hV_cd : ContDiff ℝ 1 V)
    (hC1 : IsLyapunovC1 V) (hC2 : IsLyapunovC2 V)
    (hf0 : f 0 = 0) (hC3p : IsLyapunovC3Prime f V) (hC4 : IsLyapunovC4 V) :
    ODE.IsGloballyAsymptoticallyStableIn f Set.univ 0 :=
  ODE.isGloballyAsymptoticallyStableIn_univ_of_strictLyapunov
    hf_lip hf0 (isLyapunovC1_iff.mp hC1) (isLyapunovC2_iff.mp hC2) (isLyapunovC4_iff.mp hC4)
    (fun x ↦ ((hV_cd.differentiable one_ne_zero).differentiableAt (x := x)).hasFDerivAt)
    ((hV_cd.continuous_fderiv one_ne_zero).clm_apply (continuousOn_univ.mp hf_lip.continuousOn))
    (isLyapunovC3Prime_iff.mp hC3p)

private lemma shiftOne_of_isGlobalForwardODESol
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x : ℝ → E}
    (hx : ODE.IsGlobalForwardODESol f univ (x 0) x) :
    (∀ t ≥ 0, HasDerivAt (fun s : ℝ ↦ x (s + 1)) (f (x (t + 1))) t) ∧
      (Tendsto (fun s : ℝ ↦ x (s + 1)) atTop (𝓝 0) → Tendsto x atTop (𝓝 0)) := by
  refine ⟨fun t ht ↦ ?_, fun hy ↦ ?_⟩
  · have ht1 : 0 < t + 1 := by linarith
    simpa only [Function.comp_def, one_smul] using
      (hx.hasDerivAt ht1).scomp t ((hasDerivAt_id' t).add_const (1 : ℝ))
  · simpa only [Function.comp_def, id_eq, add_assoc, neg_add_cancel, add_zero] using
      hy.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)

/-- **LaSalle global asymptotic stability theorem (canonical `ODE.IsGloballyAsymptoticallyStableIn`
form)**: on a proper real normed space `E`, if `f` is continuous with `f 0 = 0`, `V` is `C¹` and
satisfies `(C1)`, `(C2)`, `(C3)`, and `(C4)`, and `0` is the only forward trajectory remaining in
`{y | V y ≤ V (z 0) ∧ (fderiv ℝ V y) (f y) = 0}`, then `0` is globally asymptotically stable in
`Set.univ`. -/
theorem isGloballyAsymptoticallyStableIn_univ_of_isLyapunovC3_lasalle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {V : E → ℝ}
    (hf_cont : Continuous f) (hV_cd : ContDiff ℝ 1 V)
    (hC1 : IsLyapunovC1 V) (hC2 : IsLyapunovC2 V)
    (hf0 : f 0 = 0) (hC3 : IsLyapunovC3 f V) (hC4 : IsLyapunovC4 V)
    (hinv : ∀ z : ℝ → E, (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
      (∀ t ≥ 0, V (z t) ≤ V (z 0) ∧ (fderiv ℝ V (z t)) (f (z t)) = 0) → ∀ t ≥ 0, z t = 0) :
    ODE.IsGloballyAsymptoticallyStableIn f Set.univ 0 := by
  have hV_diff : Differentiable ℝ V := hV_cd.differentiable one_ne_zero
  refine ODE.isGloballyAsymptoticallyStableIn_iff.2 ⟨mem_univ 0,
    isLyapunovStable_of_isLyapunov hV_cd.continuous hV_diff hC1 hC2 hf0 hC3, fun x hx _ ↦ ?_⟩
  obtain ⟨hy_deriv, hy_lim⟩ := shiftOne_of_isGlobalForwardODESol hx
  refine hy_lim (tendsto_zero_of_isLyapunovC3_lasalle hf_cont hV_cd hf0 hC3 hC4 hy_deriv
    fun z hz hz_in t ht ↦ hinv z hz (fun s hs ↦ ?_) t ht)
  have hanti := antitoneOn_comp_of_isLyapunovC3 hV_diff hf0 hC3 hz
  exact ⟨hanti le_rfl hs hs, (hz_in s hs).2⟩

/-- **LaSalle global asymptotic stability theorem**: under `(C1)`–`(C4)` for a `C¹` Lyapunov
function `V` and continuous vector field `f` with `f 0 = 0`, if `0` is the only forward trajectory
remaining in `{y | V y ≤ V (z 0) ∧ (fderiv ℝ V y) (f y) = 0}`, then `0` is Lyapunov stable and
every forward solution converges to `0` as `t → ∞`. -/
theorem globallyAsymptoticallyStable_of_isLyapunovC3_lasalle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {V : E → ℝ}
    (hf_cont : Continuous f) (hV_cd : ContDiff ℝ 1 V)
    (hC1 : IsLyapunovC1 V) (hC2 : IsLyapunovC2 V)
    (hf0 : f 0 = 0) (hC3 : IsLyapunovC3 f V) (hC4 : IsLyapunovC4 V)
    (hinv : ∀ z : ℝ → E, (∀ t ≥ 0, HasDerivAt z (f (z t)) t) →
      (∀ t ≥ 0, V (z t) ≤ V (z 0) ∧ (fderiv ℝ V (z t)) (f (z t)) = 0) → ∀ t ≥ 0, z t = 0) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E,
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) ∧
    (∀ x : ℝ → E,
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → Tendsto x atTop (𝓝 0)) := by
  have hgas := isGloballyAsymptoticallyStableIn_univ_of_isLyapunovC3_lasalle
    hf_cont hV_cd hC1 hC2 hf0 hC3 hC4 hinv
  refine ⟨lyapunovStable_of_isLyapunov hV_cd.continuous (hV_cd.differentiable one_ne_zero)
      hC1 hC2 hf0 hC3, fun x hx ↦ ?_⟩
  have hsol : ODE.IsGlobalForwardODESol f univ (x 0) x :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hx s hs).hasDerivWithinAt⟩
  exact hgas.2.2 x hsol (mem_univ _)

end GlobalAsymptoticStability

/-! ### Local Asymptotic Stability under `(C1)`, `(C2)`, and `(C3)'` -/

section LocalAsymptoticStability

private lemma exists_radius_trapped_in_ball_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
    {f : E → E} {V : E → ℝ}
    (hV_cont : Continuous V) (hV_diff : Differentiable ℝ V)
    (hC1 : IsLyapunovC1 V) (hC2 : IsLyapunovC2 V)
    (hf0 : f 0 = 0) (hC3 : IsLyapunovC3 f V) :
    ∃ δ > (0 : ℝ), ∀ x : ℝ → E,
      ODE.IsGlobalForwardODESol f univ (x 0) x → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < 1 := by
  let S : Set E := sphere 0 1
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨(1 / ‖v‖) • v, ?_⟩
    simp only [S, mem_sphere_iff_norm, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hv_pos), div_mul_cancel₀ 1 hv_pos.ne']
  obtain ⟨z₁, hz₁_mem, hz₁_min⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hV_cont.continuousOn
  have hz₁_ne : z₁ ≠ 0 := fun h ↦ by
    have : dist z₁ 0 = 1 := mem_sphere.mp hz₁_mem
    rw [h, dist_self] at this
    linarith
  have hm_pos : 0 < V z₁ := isLyapunovC2_iff.mp hC2 z₁ hz₁_ne
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hV_cont.continuousAt (V z₁) hm_pos
  refine ⟨min δ₀ 1, lt_min hδ₀_pos one_pos, fun x hx h0 t ht ↦ ?_⟩
  have hVx0 : V (x 0) < V z₁ := by
    have hdist : dist (x 0) 0 < δ₀ := by
      rw [dist_eq_norm, sub_zero]
      exact h0.trans_le (min_le_left _ _)
    have hlt := hδ₀ hdist
    rw [Real.dist_eq, isLyapunovC1_iff.mp hC1, sub_zero] at hlt
    exact (le_abs_self _).trans_lt hlt
  have hVle : ∀ s ≥ 0, V (x s) ≤ V (x 0) := fun s hs ↦ by
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one, Function.comp_apply] using
      ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := V ∘ x)
        (V' := fun r ↦ (fderiv ℝ V (x r)) (f (x r))) (lam := 0) (a := 0)
        (hV_cont.comp_continuousOn hx.continuousOn)
        (fun r hr ↦
          (hV_diff.differentiableAt (x := x r)).hasFDerivAt.comp_hasDerivWithinAt r
            (hx.hasDerivWithinAt_Ici hr))
        (fun r _ ↦ by
          by_cases hxr : x r = 0
          · simp [hxr, hf0]
          · simpa using isLyapunovC3_iff.mp hC3 (x r) hxr)
        hs
  by_contra hnot
  push Not at hnot
  have hφ_cont : ContinuousOn (fun s ↦ ‖x s‖) (Icc 0 t) :=
    (hx.continuousOn.mono (Icc_subset_Ici_self)).norm
  have hmem_range : (1 : ℝ) ∈ (fun s ↦ ‖x s‖) '' Icc 0 t :=
    intermediate_value_Icc ht hφ_cont ⟨(h0.trans_le (min_le_right _ _)).le, hnot⟩
  obtain ⟨s, hs, hs_eq⟩ := hmem_range
  have hs_sphere : x s ∈ S := by
    rw [mem_sphere_iff_norm, sub_zero]
    exact hs_eq
  have hmin_le : V z₁ ≤ V (x s) := hz₁_min hs_sphere
  have hs_le : V (x s) ≤ V (x 0) := hVle s hs.1
  linarith

/-- **Local asymptotic stability theorem (canonical `ODE.IsLocallyAsymptoticallyStable` form)**:
on a proper real normed space `E`, if `f` is continuous with `f 0 = 0` and `V` is `C¹` and
satisfies `(C1)`, `(C2)`, and strict descent `(C3)'`, then `0` is locally asymptotically stable
(without requiring radial unboundedness `(C4)`). -/
theorem isLocallyAsymptoticallyStable_of_isLyapunovC3Prime
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {V : E → ℝ}
    (hf_cont : Continuous f) (hV_cd : ContDiff ℝ 1 V)
    (hC1 : IsLyapunovC1 V) (hC2 : IsLyapunovC2 V)
    (hf0 : f 0 = 0) (hC3p : IsLyapunovC3Prime f V) :
    ODE.IsLocallyAsymptoticallyStable f 0 := by
  have hV_diff : Differentiable ℝ V := hV_cd.differentiable one_ne_zero
  refine ⟨isLyapunovStable_of_isLyapunov hV_cd.continuous hV_diff hC1 hC2 hf0
    hC3p.isLyapunovC3, ?_⟩
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, one_pos, fun x _ _ ↦ ?_⟩
    have hx0 : x = fun _ ↦ (0 : E) := funext fun t ↦ Subsingleton.elim (x t) 0
    rw [hx0]
    exact tendsto_const_nhds
  · obtain ⟨δ, hδ_pos, hball⟩ := exists_radius_trapped_in_ball_one
      hV_cd.continuous hV_diff hC1 hC2 hf0 hC3p.isLyapunovC3
    refine ⟨δ, hδ_pos, fun x hx h0 ↦ ?_⟩
    have h0_norm : ‖x 0‖ < δ := by simpa only [sub_zero] using h0
    have hx_lt_one : ∀ t ≥ 0, ‖x t‖ < 1 := hball x hx h0_norm
    obtain ⟨hy_deriv, hy_lim⟩ := shiftOne_of_isGlobalForwardODESol hx
    let y : ℝ → E := fun t ↦ x (t + 1)
    let Vb : E → ℝ := fun u ↦ V u + max (‖u‖ - 1) 0
    let W : E → ℝ := fun u ↦ -((fderiv ℝ V u) (f u))
    have hV_nonneg : ∀ u : E, 0 ≤ V u := fun u ↦ by
      by_cases hu : u = 0
      · rw [hu, isLyapunovC1_iff.mp hC1]
      · exact (isLyapunovC2_iff.mp hC2 u hu).le
    have hVb_cont : Continuous Vb :=
      hV_cd.continuous.add ((continuous_norm.sub continuous_const).max continuous_const)
    have hVb_eq : ∀ s ≥ 0, Vb (y s) = V (y s) := fun s hs ↦ by
      have hs1 : 0 ≤ s + 1 := by linarith
      have hmax0 : max (‖x (s + 1)‖ - 1) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (hx_lt_one (s + 1) hs1).le)
      simp [Vb, y, hmax0]
    have hK : IsCompact {u : E | Vb u ≤ Vb (y 0)} := by
      refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hVb_cont continuous_const) ?_
      refine (isBounded_closedBall (x := (0 : E)) (r := Vb (y 0) + 1)).subset
        fun u (hu : Vb u ≤ Vb (y 0)) ↦ ?_
      rw [mem_closedBall, dist_zero_right]
      have h1 : ‖u‖ - 1 ≤ Vb u := by
        dsimp [Vb]
        linarith [hV_nonneg u, le_max_left (‖u‖ - 1) (0 : ℝ)]
      linarith
    have hW_cont : Continuous W := ((hV_cd.continuous_fderiv one_ne_zero).clm_apply hf_cont).neg
    have hW_nonneg : ∀ u : E, 0 ≤ W u := fun u ↦ by
      dsimp [W]
      by_cases hu : u = 0
      · simp [hu, hf0]
      · exact neg_nonneg.mpr (isLyapunovC3_iff.mp hC3p.isLyapunovC3 u hu)
    refine hy_lim (ODE.tendsto_of_lasalle (V := Vb) (W := W)
      (vd := fun t ↦ (fderiv ℝ V (y t)) (f (y t)))
      hf_cont hy_deriv hVb_cont hK hW_cont hW_nonneg
      (fun t ht ↦ ?_)
      (fun t _ ↦ by dsimp [W, y]; simp)
      (fun z _ hz_in t ht ↦ ?_))
    · have hderivV : HasDerivWithinAt (V ∘ y) ((fderiv ℝ V (y t)) (f (y t))) (Ici t) t :=
        ((hV_diff.differentiableAt (x := y t)).hasFDerivAt.comp_hasDerivAt t
          (hy_deriv t ht)).hasDerivWithinAt
      exact hderivV.congr (fun s hs ↦ hVb_eq s (ht.trans hs)) (hVb_eq t ht)
    · by_contra hne
      have hlt : (fderiv ℝ V (z t)) (f (z t)) < 0 := isLyapunovC3Prime_iff.mp hC3p (z t) hne
      have heq : (fderiv ℝ V (z t)) (f (z t)) = 0 := neg_eq_zero.mp (hz_in t ht).2
      linarith

/-- **Local asymptotic stability theorem**: if `V` is `C¹` and satisfies `(C1)`, `(C2)`, and
strict descent `(C3)'` with `f 0 = 0`, then `0` is Lyapunov stable and locally attractive for
`\dot{x} = f(x)` (without requiring radial unboundedness `(C4)`). -/
theorem locallyAsymptoticallyStable_of_isLyapunovC3Prime
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {V : E → ℝ}
    (hf_cont : Continuous f) (hV_cd : ContDiff ℝ 1 V)
    (hC1 : IsLyapunovC1 V) (hC2 : IsLyapunovC2 V)
    (hf0 : f 0 = 0) (hC3p : IsLyapunovC3Prime f V) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → E,
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → ‖x 0‖ < δ → ∀ t ≥ 0, ‖x t‖ < ε) ∧
    (∃ δ > 0, ∀ x : ℝ → E,
      (∀ t ≥ 0, HasDerivAt x (f (x t)) t) → ‖x 0‖ < δ → Tendsto x atTop (𝓝 0)) := by
  have hloc := isLocallyAsymptoticallyStable_of_isLyapunovC3Prime
    hf_cont hV_cd hC1 hC2 hf0 hC3p
  obtain ⟨δ, hδ, hattr⟩ := hloc.2
  refine ⟨lyapunovStable_of_isLyapunov hV_cd.continuous (hV_cd.differentiable one_ne_zero)
      hC1 hC2 hf0 hC3p.isLyapunovC3, δ, hδ, fun x hx h0 ↦ ?_⟩
  have hsol : ODE.IsGlobalForwardODESol f univ (x 0) x :=
    ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hx s hs).hasDerivWithinAt⟩
  exact hattr x hsol (by simpa only [sub_zero] using h0)

end LocalAsymptoticStability

end Papers.arxiv_2104_04376
