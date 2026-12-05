module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter F. Mascarenhas, "On the
   differentiability of interval functions", arXiv:2109.04878 (v1),
   https://arxiv.org/abs/2109.04878. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04878.Counterexample
public import Papers.arxiv_2109_04878.Defs
public import Papers.arxiv_2109_04878.MainTheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollaries on Directional Endpoint Derivatives of Markov-Differentiable Interval Functions

This module formalizes Corollary `\ref{ufa}` (Equation `\eqref{ufa}` and its continuity special
cases) and Corollary `\ref{simple}` (everywhere Markov-differentiable interval functions on an
open interval `(a, b)`) of Walter F. Mascarenhas, *On the differentiability of interval functions*
(`arXiv:2109.04878v1`, `inter_deriv.tex`, lines 225-262).

## Main declarations

* `Papers.arxiv_2109_04878.exists_oneSidedDeriv_and_markovDeriv_eq_of_separated_relation`:
  Corollary `\ref{ufa}` for `F : ℝ → NonemptyInterval ℝ`.
* `exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_of_separated_relation`:
  Corollary `\ref{ufa}` for `intervalOfEndpoints f g` with `f ≤ g` on `Ω`.
* `Papers.arxiv_2109_04878.exists_oneSidedDeriv_and_markovDeriv_eq_of_continuousOn_fst`,
  `Papers.arxiv_2109_04878.exists_oneSidedDeriv_and_markovDeriv_eq_of_continuousOn_snd`,
  `Papers.arxiv_2109_04878.exists_oneSidedDeriv_and_markovDeriv_eq_of_continuousOn_width`,
  `exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_of_continuousOn`:
  the three continuity special cases (`f`, `g`, or `g - f` continuous) of Corollary `\ref{ufa}`.
* `Papers.arxiv_2109_04878.exists_oneSidedDeriv_and_markovDeriv_eq_on_Ioo`,
  `Papers.arxiv_2109_04878.exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_on_Ioo`:
  Corollary `\ref{simple}` for interval functions Markov differentiable at every `x ∈ (a, b)`.

## Source correspondence

* `inter_deriv.tex` (`arXiv:2109.04878v1`):
  * Corollary (`\ref{ufa}`, `inter_deriv.tex:226-242`) ->
    `exists_oneSidedDeriv_and_markovDeriv_eq_of_separated_relation`,
    `exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_of_separated_relation`
  * Corollary (`\ref{ufa}`, continuity specializations, `inter_deriv.tex:243-247`) ->
    `exists_oneSidedDeriv_and_markovDeriv_eq_of_continuousOn_fst`,
    `exists_oneSidedDeriv_and_markovDeriv_eq_of_continuousOn_snd`,
    `exists_oneSidedDeriv_and_markovDeriv_eq_of_continuousOn_width`,
    `exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_of_continuousOn`
  * Corollary `\ref{simple}` (`inter_deriv.tex:256-262`) ->
    `exists_oneSidedDeriv_and_markovDeriv_eq_on_Ioo`,
    `exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_on_Ioo`

## Formalization Notes

None in this module.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2109_04878

/-! ### Private local-uniformity helper for Corollary `\ref{ufa}` -/

private lemma exists_nhds_ball_uniform_sep {Ω : Set ℝ} {x : ℝ} {α β : ℝ → ℝ}
    (hx : x ∈ interior Ω) (hα : ContinuousOn α Ω) (hβ : ContinuousOn β Ω)
    (hne : α x ≠ β x) :
    ∃ (δ μ : ℝ), 0 < δ ∧ 0 < μ ∧ Metric.ball x δ ⊆ Ω ∧
      (∀ t ∈ Metric.ball x δ, |α t| + |β t| ≤ μ) ∧
      (∀ t ∈ Metric.ball x δ, 1 ≤ μ * |α t - β t|) := by
  have hΩ : Ω ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hΩ_ev : ∀ᶠ t in 𝓝 x, t ∈ Ω := hΩ
  have hα_x : ContinuousAt α x := hα.continuousAt hΩ
  have hβ_x : ContinuousAt β x := hβ.continuousAt hΩ
  set Δ : ℝ := |α x - β x|
  have hΔ : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hev_α : ∀ᶠ t in 𝓝 x, |α t - α x| < Δ / 4 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hα_x.tendsto (Δ / 4) (by positivity)
  have hev_β : ∀ᶠ t in 𝓝 x, |β t - β x| < Δ / 4 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hβ_x.tendsto (Δ / 4) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hΩ_ev.and (hev_α.and hev_β))
  refine ⟨δ, max (2 / Δ) (|α x| + |β x| + Δ / 2), hδ, by positivity, ?_, ?_, ?_⟩
  · exact fun t ht ↦ (hball ht).1
  · intro t ht
    have h1 : |α t| ≤ |α x| + Δ / 4 := by
      have hsub := abs_sub_abs_le_abs_sub (α t) (α x)
      linarith [(hball ht).2.1]
    have h2 : |β t| ≤ |β x| + Δ / 4 := by
      have hsub := abs_sub_abs_le_abs_sub (β t) (β x)
      linarith [(hball ht).2.2]
    exact (add_le_add h1 h2).trans (by linarith [le_max_right (2 / Δ) (|α x| + |β x| + Δ / 2)])
  · intro t ht
    have hsep_t : Δ / 2 ≤ |α t - β t| := by
      have hid : α x - β x = (α x - α t) + (α t - β t) + (β t - β x) := by ring
      have htri : Δ ≤ |α x - α t| + |α t - β t| + |β t - β x| := by
        calc Δ = |(α x - α t) + (α t - β t) + (β t - β x)| := by rw [← hid]
          _ ≤ |(α x - α t) + (α t - β t)| + |β t - β x| := abs_add_le _ _
          _ ≤ |α x - α t| + |α t - β t| + |β t - β x| := by gcongr; exact abs_add_le _ _
      rw [abs_sub_comm (α x) (α t)] at htri
      linarith [(hball ht).2.1, (hball ht).2.2]
    have hμ_ge : 2 / Δ ≤ max (2 / Δ) (|α x| + |β x| + Δ / 2) := le_max_left _ _
    have hprod : (2 / Δ) * (Δ / 2) = 1 := by field_simp [hΔ.ne']
    have hpos1 : 0 ≤ 2 / Δ := by positivity
    have hpos2 : 0 ≤ Δ / 2 := by positivity
    nlinarith

/-! ### Corollary (`\ref{ufa}`): two-sided characterization under a separated linear relation -/

/-- **Corollary (`\ref{ufa}`, `inter_deriv.tex:226-242`)**:
If `F : ℝ → NonemptyInterval ℝ` is Markov differentiable at `x ∈ interior Ω` and there exist
functions `α, β, c, d : Ω → ℝ` such that `α, β, c` are continuous on `Ω`, `α(t) ≠ β(t)` for
`t ∈ Ω`, `d(x) = d'(x) = 0`, and `α(t) F(t).fst + β(t) F(t).snd = c(t) + d(t)` on `Ω`, then the
one-sided endpoint derivatives `f'_±(x)` and `g'_±(x)` exist and Equation `\eqref{ufa}` holds:
`F'(x) = [min(f'_-(x), g'_-(x)), max(f'_-(x), g'_-(x))]` and
`F'(x) = [min(f'_+(x), g'_+(x)), max(f'_+(x), g'_+(x))]`. -/
theorem exists_oneSidedDeriv_and_markovDeriv_eq_of_separated_relation
    {F : ℝ → NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    {α β c d : ℝ → ℝ}
    (hx : x ∈ interior Ω)
    (hF : NonemptyInterval.MarkovDifferentiableAt F x)
    (hα : ContinuousOn α Ω)
    (hβ : ContinuousOn β Ω)
    (hc : ContinuousOn c Ω)
    (hne : ∀ t ∈ Ω, α t ≠ β t)
    (hdx : d x = 0)
    (hd : HasDerivAt d 0 x)
    (heq : ∀ t ∈ Ω, α t * (F t).fst + β t * (F t).snd = c t + d t) :
    ∃ dfm dfp dgm dgp,
      HasLeftDerivAt (fun t ↦ (F t).fst) dfm x ∧
      HasRightDerivAt (fun t ↦ (F t).fst) dfp x ∧
      HasLeftDerivAt (fun t ↦ (F t).snd) dgm x ∧
      HasRightDerivAt (fun t ↦ (F t).snd) dgp x ∧
      NonemptyInterval.markovDeriv F x = NonemptyInterval.unordered dfm dgm ∧
      NonemptyInterval.markovDeriv F x = NonemptyInterval.unordered dfp dgp := by
  obtain ⟨δ, μ, hδ, hμ, hball, hbound, hsep⟩ :=
    exists_nhds_ball_uniform_sep hx hα hβ (hne x (interior_subset hx))
  have hx_ball : x ∈ interior (Metric.ball x δ) := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self hδ
  have hF' := hF.hasMarkovDerivAt
  have hFr : RightMarkovDifferentiableAt F x := ⟨_, hasMarkovDerivAt_hasRightMarkovDerivAt hF'⟩
  have hFl : LeftMarkovDifferentiableAt F x := ⟨_, hasMarkovDerivAt_hasLeftMarkovDerivAt hF'⟩
  obtain ⟨⟨dfp, hdfp⟩, ⟨dgp, hdgp⟩⟩ :=
    rightDifferentiableAt_endpoints_of_hasRightMarkovDerivAt
      hx_ball hμ hdx hbound hsep hFr
      (fun t ht ↦ heq t (hball ht.1))
      ((hα.mono hball).mono inter_subset_left)
      ((hβ.mono hball).mono inter_subset_left)
      ((hc.mono hball).mono inter_subset_left)
      hd.hasDerivWithinAt
  obtain ⟨⟨dfm, hdfm⟩, ⟨dgm, hdgm⟩⟩ :=
    leftDifferentiableAt_endpoints_of_hasLeftMarkovDerivAt
      hx_ball hμ hdx hbound hsep hFl
      (fun t ht ↦ heq t (hball ht.1))
      ((hα.mono hball).mono inter_subset_left)
      ((hβ.mono hball).mono inter_subset_left)
      ((hc.mono hball).mono inter_subset_left)
      hd.hasDerivWithinAt
  refine ⟨dfm, dfp, dgm, dgp, hdfm, hdfp, hdgm, hdgp, ?_, ?_⟩
  · exact (hasMarkovDerivAt_hasLeftMarkovDerivAt hF').unique
      (hasLeftMarkovDerivAt_of_hasLeftDerivAt hdfm hdgm)
  · exact (hasMarkovDerivAt_hasRightMarkovDerivAt hF').unique
      (hasRightMarkovDerivAt_of_hasRightDerivAt hdfp hdgp)

/-- **Corollary (`\ref{ufa}` on `Ω`, `inter_deriv.tex:226-242`)**:
Formulation for `F(t) = [f(t), g(t)]` defined from `f, g : ℝ → ℝ` with `f(t) ≤ g(t)` on `Ω`. -/
theorem exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_of_separated_relation
    {f g : ℝ → ℝ} {Ω : Set ℝ} (hfg : ∀ t ∈ Ω, f t ≤ g t) {x : ℝ}
    {α β c d : ℝ → ℝ}
    (hx : x ∈ interior Ω)
    (hF : NonemptyInterval.MarkovDifferentiableAt (intervalOfEndpoints f g) x)
    (hα : ContinuousOn α Ω)
    (hβ : ContinuousOn β Ω)
    (hc : ContinuousOn c Ω)
    (hne : ∀ t ∈ Ω, α t ≠ β t)
    (hdx : d x = 0)
    (hd : HasDerivAt d 0 x)
    (heq : ∀ t ∈ Ω, α t * f t + β t * g t = c t + d t) :
    ∃ dfm dfp dgm dgp,
      HasLeftDerivAt f dfm x ∧
      HasRightDerivAt f dfp x ∧
      HasLeftDerivAt g dgm x ∧
      HasRightDerivAt g dgp x ∧
      NonemptyInterval.markovDeriv (intervalOfEndpoints f g) x =
        NonemptyInterval.unordered dfm dgm ∧
      NonemptyInterval.markovDeriv (intervalOfEndpoints f g) x =
        NonemptyInterval.unordered dfp dgp := by
  have heq' : ∀ t ∈ Ω,
      α t * (intervalOfEndpoints f g t).fst + β t * (intervalOfEndpoints f g t).snd =
        c t + d t := by
    intro t ht
    rw [fst_intervalOfEndpoints_of_le (hfg t ht), snd_intervalOfEndpoints_of_le (hfg t ht)]
    exact heq t ht
  obtain ⟨dfm, dfp, dgm, dgp, hdfm, hdfp, hdgm, hdgp, hleft_eq, hright_eq⟩ :=
    exists_oneSidedDeriv_and_markovDeriv_eq_of_separated_relation
      hx hF hα hβ hc hne hdx hd heq'
  have hΩ_nhds : Ω ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hfst_eq : (fun t ↦ (intervalOfEndpoints f g t).fst) =ᶠ[𝓝 x] f := by
    filter_upwards [hΩ_nhds] with t ht
    exact fst_intervalOfEndpoints_of_le (hfg t ht)
  have hsnd_eq : (fun t ↦ (intervalOfEndpoints f g t).snd) =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ_nhds] with t ht
    exact snd_intervalOfEndpoints_of_le (hfg t ht)
  refine ⟨dfm, dfp, dgm, dgp, ?_, ?_, ?_, ?_, hleft_eq, hright_eq⟩
  · exact hasLeftDerivAt_congr_of_eventuallyEq hdfm (nhdsWithin_le_nhds hfst_eq)
      (fst_intervalOfEndpoints_of_le (hfg x (interior_subset hx)))
  · exact hasRightDerivAt_congr_of_eventuallyEq hdfp (nhdsWithin_le_nhds hfst_eq)
      (fst_intervalOfEndpoints_of_le (hfg x (interior_subset hx)))
  · exact hasLeftDerivAt_congr_of_eventuallyEq hdgm (nhdsWithin_le_nhds hsnd_eq)
      (snd_intervalOfEndpoints_of_le (hfg x (interior_subset hx)))
  · exact hasRightDerivAt_congr_of_eventuallyEq hdgp (nhdsWithin_le_nhds hsnd_eq)
      (snd_intervalOfEndpoints_of_le (hfg x (interior_subset hx)))

/-! ### Continuity specializations of Corollary (`\ref{ufa}`) (`inter_deriv.tex:243-247`) -/

/-- **Corollary (`\ref{ufa}`, continuous lower endpoint case, `inter_deriv.tex:243-247`)**:
If `F` is Markov differentiable at `x ∈ interior Ω` and `t ↦ (F t).fst` is continuous on `Ω`,
then `f'_±(x)` and `g'_±(x)` exist and satisfy Equation `\eqref{ufa}` (taking `α = 1`, `β = 0`,
`c = f`, `d = 0`). -/
theorem exists_oneSidedDeriv_and_markovDeriv_eq_of_continuousOn_fst
    {F : ℝ → NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hx : x ∈ interior Ω)
    (hF : NonemptyInterval.MarkovDifferentiableAt F x)
    (hf_cont : ContinuousOn (fun t ↦ (F t).fst) Ω) :
    ∃ dfm dfp dgm dgp,
      HasLeftDerivAt (fun t ↦ (F t).fst) dfm x ∧
      HasRightDerivAt (fun t ↦ (F t).fst) dfp x ∧
      HasLeftDerivAt (fun t ↦ (F t).snd) dgm x ∧
      HasRightDerivAt (fun t ↦ (F t).snd) dgp x ∧
      NonemptyInterval.markovDeriv F x = NonemptyInterval.unordered dfm dgm ∧
      NonemptyInterval.markovDeriv F x = NonemptyInterval.unordered dfp dgp :=
  exists_oneSidedDeriv_and_markovDeriv_eq_of_separated_relation
    hx hF continuousOn_const continuousOn_const hf_cont
    (fun _ _ ↦ one_ne_zero) rfl (hasDerivAt_const x (0 : ℝ))
    (fun _ _ ↦ by ring)

/-- **Corollary (`\ref{ufa}`, continuous upper endpoint case, `inter_deriv.tex:243-247`)**:
If `F` is Markov differentiable at `x ∈ interior Ω` and `t ↦ (F t).snd` is continuous on `Ω`,
then `f'_±(x)` and `g'_±(x)` exist and satisfy Equation `\eqref{ufa}` (taking `α = 0`, `β = 1`,
`c = g`, `d = 0`). -/
theorem exists_oneSidedDeriv_and_markovDeriv_eq_of_continuousOn_snd
    {F : ℝ → NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hx : x ∈ interior Ω)
    (hF : NonemptyInterval.MarkovDifferentiableAt F x)
    (hg_cont : ContinuousOn (fun t ↦ (F t).snd) Ω) :
    ∃ dfm dfp dgm dgp,
      HasLeftDerivAt (fun t ↦ (F t).fst) dfm x ∧
      HasRightDerivAt (fun t ↦ (F t).fst) dfp x ∧
      HasLeftDerivAt (fun t ↦ (F t).snd) dgm x ∧
      HasRightDerivAt (fun t ↦ (F t).snd) dgp x ∧
      NonemptyInterval.markovDeriv F x = NonemptyInterval.unordered dfm dgm ∧
      NonemptyInterval.markovDeriv F x = NonemptyInterval.unordered dfp dgp :=
  exists_oneSidedDeriv_and_markovDeriv_eq_of_separated_relation
    hx hF continuousOn_const continuousOn_const hg_cont
    (fun _ _ ↦ zero_ne_one) rfl (hasDerivAt_const x (0 : ℝ))
    (fun _ _ ↦ by ring)

/-- **Corollary (`\ref{ufa}`, continuous interval-width case, `inter_deriv.tex:243-247`)**:
If `F` is Markov differentiable at `x ∈ interior Ω` and the interval length
`t ↦ (F t).snd - (F t).fst` is continuous on `Ω`, then `f'_±(x)` and `g'_±(x)` exist and satisfy
Equation `\eqref{ufa}` (taking `α = -1`, `β = 1`, `c = g - f`, `d = 0`). -/
theorem exists_oneSidedDeriv_and_markovDeriv_eq_of_continuousOn_width
    {F : ℝ → NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    (hx : x ∈ interior Ω)
    (hF : NonemptyInterval.MarkovDifferentiableAt F x)
    (hw_cont : ContinuousOn (fun t ↦ (F t).snd - (F t).fst) Ω) :
    ∃ dfm dfp dgm dgp,
      HasLeftDerivAt (fun t ↦ (F t).fst) dfm x ∧
      HasRightDerivAt (fun t ↦ (F t).fst) dfp x ∧
      HasLeftDerivAt (fun t ↦ (F t).snd) dgm x ∧
      HasRightDerivAt (fun t ↦ (F t).snd) dgp x ∧
      NonemptyInterval.markovDeriv F x = NonemptyInterval.unordered dfm dgm ∧
      NonemptyInterval.markovDeriv F x = NonemptyInterval.unordered dfp dgp :=
  exists_oneSidedDeriv_and_markovDeriv_eq_of_separated_relation
    (α := fun _ ↦ -1) (β := fun _ ↦ 1)
    hx hF continuousOn_const continuousOn_const hw_cont
    (fun _ _ ↦ by norm_num) rfl (hasDerivAt_const x (0 : ℝ))
    (fun _ _ ↦ by ring)

/-- **Corollary (`\ref{ufa}`, "In particular" clause on `Ω`, `inter_deriv.tex:243-247`)**:
If `F(t) = [f(t), g(t)]` (`f ≤ g` on `Ω`) is Markov differentiable at `x ∈ interior Ω` and at
least one of `f`, `g`, or `g - f` is continuous on `Ω`, then `f'_±(x)` and `g'_±(x)` exist and
satisfy Equation `\eqref{ufa}`. -/
theorem exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_of_continuousOn
    {f g : ℝ → ℝ} {Ω : Set ℝ} (hfg : ∀ t ∈ Ω, f t ≤ g t) {x : ℝ}
    (hx : x ∈ interior Ω)
    (hF : NonemptyInterval.MarkovDifferentiableAt (intervalOfEndpoints f g) x)
    (hcont : ContinuousOn f Ω ∨ ContinuousOn g Ω ∨ ContinuousOn (fun t ↦ g t - f t) Ω) :
    ∃ dfm dfp dgm dgp,
      HasLeftDerivAt f dfm x ∧
      HasRightDerivAt f dfp x ∧
      HasLeftDerivAt g dgm x ∧
      HasRightDerivAt g dgp x ∧
      NonemptyInterval.markovDeriv (intervalOfEndpoints f g) x =
        NonemptyInterval.unordered dfm dgm ∧
      NonemptyInterval.markovDeriv (intervalOfEndpoints f g) x =
        NonemptyInterval.unordered dfp dgp := by
  rcases hcont with hf | hg | hw
  · exact exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_of_separated_relation
      hfg hx hF continuousOn_const continuousOn_const hf
      (fun _ _ ↦ one_ne_zero) rfl (hasDerivAt_const x (0 : ℝ))
      (fun _ _ ↦ by ring)
  · exact exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_of_separated_relation
      hfg hx hF continuousOn_const continuousOn_const hg
      (fun _ _ ↦ zero_ne_one) rfl (hasDerivAt_const x (0 : ℝ))
      (fun _ _ ↦ by ring)
  · exact exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_of_separated_relation
      (α := fun _ ↦ -1) (β := fun _ ↦ 1)
      hfg hx hF continuousOn_const continuousOn_const hw
      (fun _ _ ↦ by norm_num) rfl (hasDerivAt_const x (0 : ℝ))
      (fun _ _ ↦ by ring)

/-! ### Corollary `\ref{simple}`: everywhere Markov-differentiable interval functions on `(a, b)` -/

/-- **Corollary `\ref{simple}` (`inter_deriv.tex:256-262`)**:
If `F : ℝ → NonemptyInterval ℝ` is Markov differentiable at every `x` in an open interval `(a, b)`,
then for every `x ∈ (a, b)`, the directional derivatives `f'_±(x)` and `g'_±(x)` of its endpoint
functions exist and satisfy Equation `\eqref{ufa}`. -/
theorem exists_oneSidedDeriv_and_markovDeriv_eq_on_Ioo
    {F : ℝ → NonemptyInterval ℝ} {a b : ℝ}
    (hF : ∀ x ∈ Ioo a b, NonemptyInterval.MarkovDifferentiableAt F x)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    ∃ dfm dfp dgm dgp,
      HasLeftDerivAt (fun t ↦ (F t).fst) dfm x ∧
      HasRightDerivAt (fun t ↦ (F t).fst) dfp x ∧
      HasLeftDerivAt (fun t ↦ (F t).snd) dgm x ∧
      HasRightDerivAt (fun t ↦ (F t).snd) dgp x ∧
      NonemptyInterval.markovDeriv F x = NonemptyInterval.unordered dfm dgm ∧
      NonemptyInterval.markovDeriv F x = NonemptyInterval.unordered dfp dgp := by
  have hf_cont : ContinuousOn (fun t ↦ (F t).fst) (Ioo a b) :=
    continuousOn_of_forall_continuousAt fun y hy ↦
      (continuousAt_endpoints_of_markovDifferentiableAt (hF y hy)).1
  have hx_int : x ∈ interior (Ioo a b) := by
    rw [isOpen_Ioo.interior_eq]
    exact hx
  exact exists_oneSidedDeriv_and_markovDeriv_eq_of_continuousOn_fst hx_int (hF x hx) hf_cont

/-- **Corollary `\ref{simple}` on `intervalOfEndpoints` (`inter_deriv.tex:256-262`)**:
If `f, g : ℝ → ℝ` satisfy `f(t) ≤ g(t)` for all `t ∈ (a, b)` and `F(t) = [f(t), g(t)]` is Markov
differentiable at every `x ∈ (a, b)`, then for every `x ∈ (a, b)`, the directional derivatives
`f'_±(x)` and `g'_±(x)` exist and satisfy Equation `\eqref{ufa}`. -/
theorem exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_on_Ioo
    {f g : ℝ → ℝ} {a b : ℝ} (hfg : ∀ t ∈ Ioo a b, f t ≤ g t)
    (hF : ∀ x ∈ Ioo a b, NonemptyInterval.MarkovDifferentiableAt (intervalOfEndpoints f g) x)
    {x : ℝ} (hx : x ∈ Ioo a b) :
    ∃ dfm dfp dgm dgp,
      HasLeftDerivAt f dfm x ∧
      HasRightDerivAt f dfp x ∧
      HasLeftDerivAt g dgm x ∧
      HasRightDerivAt g dgp x ∧
      NonemptyInterval.markovDeriv (intervalOfEndpoints f g) x =
        NonemptyInterval.unordered dfm dgm ∧
      NonemptyInterval.markovDeriv (intervalOfEndpoints f g) x =
        NonemptyInterval.unordered dfp dgp := by
  have hf_cont : ContinuousOn f (Ioo a b) :=
    continuousOn_of_forall_continuousAt fun y hy ↦
      (continuousAt_of_markovDifferentiableAt_intervalOfEndpoints hfg
        (by rw [isOpen_Ioo.interior_eq]; exact hy) (hF y hy)).1
  have hx_int : x ∈ interior (Ioo a b) := by
    rw [isOpen_Ioo.interior_eq]
    exact hx
  exact exists_oneSidedDeriv_and_markovDeriv_eq_intervalOfEndpoints_of_continuousOn
    hfg hx_int (hF x hx) (Or.inl hf_cont)

end Papers.arxiv_2109_04878
