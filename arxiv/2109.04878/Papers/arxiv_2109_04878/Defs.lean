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

public import PaperLib.Analysis.IntervalCalculus.MarkovDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope

import Mathlib.Tactic.Linarith

/-!
# Interval Functions and One-Sided Markov Derivatives

This module establishes the core definitions and one-sided differentiation theorems for
interval-valued functions `F : ℝ → NonemptyInterval ℝ` of the form `F(t) = [f(t), g(t)]`,
following Section 1 of Walter F. Mascarenhas, *On the differentiability of interval functions*
(`arXiv:2109.04878v1`).

## Main declarations

* `Papers.arxiv_2109_04878.intervalOfEndpoints`: the interval function
  `t ↦ NonemptyInterval.unordered (f t) (g t)` associated to endpoint functions `f, g : ℝ → ℝ`.
* `Papers.arxiv_2109_04878.HasRightMarkovDerivAt`,
  `Papers.arxiv_2109_04878.RightMarkovDifferentiableAt`,
  `Papers.arxiv_2109_04878.HasLeftMarkovDerivAt`,
  `Papers.arxiv_2109_04878.LeftMarkovDifferentiableAt`: right-hand and left-hand Markov
  derivatives (`F'_+(x)` and `F'_-(x)`).
* `Papers.arxiv_2109_04878.HasRightDerivAt`,
  `Papers.arxiv_2109_04878.RightDifferentiableAt`,
  `Papers.arxiv_2109_04878.HasLeftDerivAt`,
  `Papers.arxiv_2109_04878.LeftDifferentiableAt`: right-hand and left-hand real derivatives
  (`f'_+(x)` and `f'_-(x)`).
* `Papers.arxiv_2109_04878.smul_inv_markovSub_eq_unordered`,
  `Papers.arxiv_2109_04878.fst_smul_inv_markovSub`,
  `Papers.arxiv_2109_04878.snd_smul_inv_markovSub`: exact endpoint formulas for the Markov
  difference quotient `(t - x)⁻¹ • (F t ⊖ₘ F x)`.
* `Papers.arxiv_2109_04878.hasRightMarkovDerivAt_of_hasRightDerivAt`,
  `Papers.arxiv_2109_04878.hasLeftMarkovDerivAt_of_hasLeftDerivAt`: sufficiency of one-sided
  endpoint differentiability for one-sided Markov differentiability.
* `Papers.arxiv_2109_04878.markovDifferentiableAt_of_differentiableAt_or_symm_oneSided`:
  sufficiency ("IF") direction of the two-sided characterization.

## Source correspondence

* `inter_deriv.tex` (`arXiv:2109.04878v1`):
  * Equation `\eqref{md}` (`inter_deriv.tex:75-78`) -> `NonemptyInterval.HasMarkovDerivAt`
  * Equation `\eqref{dpm}` (`inter_deriv.tex:100-105`) -> symmetry condition
    `dfm = dgp ∧ dgm = dfp` in `markovDifferentiableAt_of_differentiableAt_or_symm_oneSided`
  * Inaccurate Theorem `\ref{wrong}` (IF direction, `inter_deriv.tex:111-123`) ->
    `markovDifferentiableAt_of_differentiableAt_or_symm_oneSided`
  * Theorem `\ref{thmif}` & Equations `\eqref{rightd}`, `\eqref{leftd}` (`inter_deriv.tex:157-182`)
    -> `hasRightMarkovDerivAt_of_hasRightDerivAt`,
    `hasRightMarkovDerivAt_intervalOfEndpoints_of_hasRightDerivAt`,
    `hasLeftMarkovDerivAt_of_hasLeftDerivAt`,
    `hasLeftMarkovDerivAt_intervalOfEndpoints_of_hasLeftDerivAt`

## Formalization Notes

None in this module (the typographical subscript `t \uparrow 0` / `t \downarrow 0` in the display
formulas of `inter_deriv.tex:94-96,162,174` is regularized to `t \uparrow x` and `t \downarrow x`).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2109_04878

/-! ### Private algebraic helpers -/

private lemma mul_min_of_nonpos_left {c x y : ℝ} (hc : c ≤ 0) :
    c * min x y = max (c * x) (c * y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left (mul_le_mul_of_nonpos_left h hc)]
  · rw [min_eq_right h, max_eq_right (mul_le_mul_of_nonpos_left h hc)]

private lemma mul_max_of_nonpos_left {c x y : ℝ} (hc : c ≤ 0) :
    c * max x y = min (c * x) (c * y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (mul_le_mul_of_nonpos_left h hc)]
  · rw [max_eq_left h, min_eq_left (mul_le_mul_of_nonpos_left h hc)]

/-! ### Interval functions and directional derivatives -/

/-- The interval-valued function `F(t) = [f(t), g(t)]` built from real-valued endpoint
functions `f, g : ℝ → ℝ` via `NonemptyInterval.unordered`. When `f t ≤ g t`, its lower and upper
endpoints are `f t` and `g t`. -/
@[expose] def intervalOfEndpoints (f g : ℝ → ℝ) (t : ℝ) : NonemptyInterval ℝ :=
  NonemptyInterval.unordered (f t) (g t)

@[simp]
theorem intervalOfEndpoints_apply (f g : ℝ → ℝ) (t : ℝ) :
    intervalOfEndpoints f g t = NonemptyInterval.unordered (f t) (g t) := rfl

theorem fst_intervalOfEndpoints_of_le {f g : ℝ → ℝ} {t : ℝ} (h : f t ≤ g t) :
    (intervalOfEndpoints f g t).fst = f t := by
  simp [intervalOfEndpoints, NonemptyInterval.fst_unordered, min_eq_left h]

theorem snd_intervalOfEndpoints_of_le {f g : ℝ → ℝ} {t : ℝ} (h : f t ≤ g t) :
    (intervalOfEndpoints f g t).snd = g t := by
  simp [intervalOfEndpoints, NonemptyInterval.snd_unordered, max_eq_right h]

@[simp]
theorem intervalOfEndpoints_endpoints (F : ℝ → NonemptyInterval ℝ) :
    intervalOfEndpoints (fun t ↦ (F t).fst) (fun t ↦ (F t).snd) = F := by
  ext t <;> simp [intervalOfEndpoints, NonemptyInterval.fst_unordered,
    NonemptyInterval.snd_unordered, min_eq_left (F t).fst_le_snd, max_eq_right (F t).fst_le_snd]

/-- `F` has right-hand Markov derivative `F'` at `x` (`F'_+(x) = F'`). -/
@[expose] def HasRightMarkovDerivAt (F : ℝ → NonemptyInterval ℝ) (F' : NonemptyInterval ℝ)
    (x : ℝ) : Prop :=
  NonemptyInterval.HasMarkovDerivWithinAt F F' (Ioi x) x

/-- `F` admits a right-hand Markov derivative at `x`. -/
@[expose] def RightMarkovDifferentiableAt (F : ℝ → NonemptyInterval ℝ) (x : ℝ) : Prop :=
  ∃ F', HasRightMarkovDerivAt F F' x

/-- `F` has left-hand Markov derivative `F'` at `x` (`F'_-(x) = F'`). -/
@[expose] def HasLeftMarkovDerivAt (F : ℝ → NonemptyInterval ℝ) (F' : NonemptyInterval ℝ)
    (x : ℝ) : Prop :=
  NonemptyInterval.HasMarkovDerivWithinAt F F' (Iio x) x

/-- `F` admits a left-hand Markov derivative at `x`. -/
@[expose] def LeftMarkovDifferentiableAt (F : ℝ → NonemptyInterval ℝ) (x : ℝ) : Prop :=
  ∃ F', HasLeftMarkovDerivAt F F' x

/-- `f : ℝ → ℝ` has right-hand derivative `f'` at `x` (`f'_+(x) = f'`). -/
@[expose] def HasRightDerivAt (f : ℝ → ℝ) (f' : ℝ) (x : ℝ) : Prop :=
  HasDerivWithinAt f f' (Ioi x) x

/-- `f : ℝ → ℝ` admits a right-hand derivative at `x`. -/
@[expose] def RightDifferentiableAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ f', HasRightDerivAt f f' x

/-- `f : ℝ → ℝ` has left-hand derivative `f'` at `x` (`f'_-(x) = f'`). -/
@[expose] def HasLeftDerivAt (f : ℝ → ℝ) (f' : ℝ) (x : ℝ) : Prop :=
  HasDerivWithinAt f f' (Iio x) x

/-- `f : ℝ → ℝ` admits a left-hand derivative at `x`. -/
@[expose] def LeftDifferentiableAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ f', HasLeftDerivAt f f' x

@[simp]
theorem hasRightMarkovDerivAt_iff_tendsto {F : ℝ → NonemptyInterval ℝ}
    {F' : NonemptyInterval ℝ} {x : ℝ} :
    HasRightMarkovDerivAt F F' x ↔
      Tendsto (fun y ↦ (y - x)⁻¹ • NonemptyInterval.markovSub (F y) (F x)) (𝓝[>] x) (𝓝 F') := by
  have hdiff : Ioi x \ {x} = Ioi x := sdiff_singleton_eq_self (lt_irrefl x)
  simp [HasRightMarkovDerivAt, NonemptyInterval.hasMarkovDerivWithinAt_def, hdiff]

@[simp]
theorem hasLeftMarkovDerivAt_iff_tendsto {F : ℝ → NonemptyInterval ℝ}
    {F' : NonemptyInterval ℝ} {x : ℝ} :
    HasLeftMarkovDerivAt F F' x ↔
      Tendsto (fun y ↦ (y - x)⁻¹ • NonemptyInterval.markovSub (F y) (F x)) (𝓝[<] x) (𝓝 F') := by
  have hdiff : Iio x \ {x} = Iio x := sdiff_singleton_eq_self (lt_irrefl x)
  simp [HasLeftMarkovDerivAt, NonemptyInterval.hasMarkovDerivWithinAt_def, hdiff]

theorem hasRightDerivAt_iff_tendsto_slope {f : ℝ → ℝ} {f' x : ℝ} :
    HasRightDerivAt f f' x ↔ Tendsto (slope f x) (𝓝[>] x) (𝓝 f') := by
  simp [HasRightDerivAt, hasDerivWithinAt_iff_tendsto_slope]

theorem hasLeftDerivAt_iff_tendsto_slope {f : ℝ → ℝ} {f' x : ℝ} :
    HasLeftDerivAt f f' x ↔ Tendsto (slope f x) (𝓝[<] x) (𝓝 f') := by
  simp [HasLeftDerivAt, hasDerivWithinAt_iff_tendsto_slope]

theorem HasRightMarkovDerivAt.unique {F : ℝ → NonemptyInterval ℝ}
    {F₁' F₂' : NonemptyInterval ℝ} {x : ℝ}
    (h₁ : HasRightMarkovDerivAt F F₁' x) (h₂ : HasRightMarkovDerivAt F F₂' x) :
    F₁' = F₂' :=
  tendsto_nhds_unique (hasRightMarkovDerivAt_iff_tendsto.mp h₁)
    (hasRightMarkovDerivAt_iff_tendsto.mp h₂)

theorem HasLeftMarkovDerivAt.unique {F : ℝ → NonemptyInterval ℝ}
    {F₁' F₂' : NonemptyInterval ℝ} {x : ℝ}
    (h₁ : HasLeftMarkovDerivAt F F₁' x) (h₂ : HasLeftMarkovDerivAt F F₂' x) :
    F₁' = F₂' :=
  tendsto_nhds_unique (hasLeftMarkovDerivAt_iff_tendsto.mp h₁)
    (hasLeftMarkovDerivAt_iff_tendsto.mp h₂)

theorem HasRightDerivAt.unique {f : ℝ → ℝ} {f₁' f₂' x : ℝ}
    (h₁ : HasRightDerivAt f f₁' x) (h₂ : HasRightDerivAt f f₂' x) :
    f₁' = f₂' :=
  tendsto_nhds_unique (hasRightDerivAt_iff_tendsto_slope.mp h₁)
    (hasRightDerivAt_iff_tendsto_slope.mp h₂)

theorem HasLeftDerivAt.unique {f : ℝ → ℝ} {f₁' f₂' x : ℝ}
    (h₁ : HasLeftDerivAt f f₁' x) (h₂ : HasLeftDerivAt f f₂' x) :
    f₁' = f₂' :=
  tendsto_nhds_unique (hasLeftDerivAt_iff_tendsto_slope.mp h₁)
    (hasLeftDerivAt_iff_tendsto_slope.mp h₂)

theorem hasMarkovDerivAt_hasRightMarkovDerivAt {F : ℝ → NonemptyInterval ℝ}
    {F' : NonemptyInterval ℝ} {x : ℝ} (h : NonemptyInterval.HasMarkovDerivAt F F' x) :
    HasRightMarkovDerivAt F F' x :=
  h.hasMarkovDerivWithinAt

theorem hasMarkovDerivAt_hasLeftMarkovDerivAt {F : ℝ → NonemptyInterval ℝ}
    {F' : NonemptyInterval ℝ} {x : ℝ} (h : NonemptyInterval.HasMarkovDerivAt F F' x) :
    HasLeftMarkovDerivAt F F' x :=
  h.hasMarkovDerivWithinAt

theorem hasMarkovDerivAt_iff_hasRight_and_hasLeft {F : ℝ → NonemptyInterval ℝ}
    {F' : NonemptyInterval ℝ} {x : ℝ} :
    NonemptyInterval.HasMarkovDerivAt F F' x ↔
      HasRightMarkovDerivAt F F' x ∧ HasLeftMarkovDerivAt F F' x := by
  rw [NonemptyInterval.hasMarkovDerivAt_iff_tendsto_nhdsNE, hasRightMarkovDerivAt_iff_tendsto,
    hasLeftMarkovDerivAt_iff_tendsto, ← nhdsLT_sup_nhdsGT, tendsto_sup, and_comm]

theorem hasDerivAt_iff_hasRight_and_hasLeft {f : ℝ → ℝ} {f' x : ℝ} :
    HasDerivAt f f' x ↔ HasRightDerivAt f f' x ∧ HasLeftDerivAt f f' x := by
  rw [hasDerivAt_iff_tendsto_slope, hasRightDerivAt_iff_tendsto_slope,
    hasLeftDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT, tendsto_sup, and_comm]

theorem hasRightMarkovDerivAt_congr_of_eventuallyEq {F G : ℝ → NonemptyInterval ℝ}
    {F' : NonemptyInterval ℝ} {x : ℝ}
    (h : HasRightMarkovDerivAt F F' x) (hFG : F =ᶠ[𝓝[>] x] G) (hx : F x = G x) :
    HasRightMarkovDerivAt G F' x := by
  rw [hasRightMarkovDerivAt_iff_tendsto] at h ⊢
  refine h.congr' ?_
  filter_upwards [hFG] with y hy
  rw [hy, hx]

theorem hasLeftMarkovDerivAt_congr_of_eventuallyEq {F G : ℝ → NonemptyInterval ℝ}
    {F' : NonemptyInterval ℝ} {x : ℝ}
    (h : HasLeftMarkovDerivAt F F' x) (hFG : F =ᶠ[𝓝[<] x] G) (hx : F x = G x) :
    HasLeftMarkovDerivAt G F' x := by
  rw [hasLeftMarkovDerivAt_iff_tendsto] at h ⊢
  refine h.congr' ?_
  filter_upwards [hFG] with y hy
  rw [hy, hx]

theorem hasRightDerivAt_congr_of_eventuallyEq {f g : ℝ → ℝ} {f' x : ℝ}
    (h : HasRightDerivAt f f' x) (hfg : f =ᶠ[𝓝[>] x] g) (hx : f x = g x) :
    HasRightDerivAt g f' x := by
  rw [hasRightDerivAt_iff_tendsto_slope] at h ⊢
  refine h.congr' ?_
  filter_upwards [hfg] with y hy
  simp [slope_def_field, hy, hx]

theorem hasLeftDerivAt_congr_of_eventuallyEq {f g : ℝ → ℝ} {f' x : ℝ}
    (h : HasLeftDerivAt f f' x) (hfg : f =ᶠ[𝓝[<] x] g) (hx : f x = g x) :
    HasLeftDerivAt g f' x := by
  rw [hasLeftDerivAt_iff_tendsto_slope] at h ⊢
  refine h.congr' ?_
  filter_upwards [hfg] with y hy
  simp [slope_def_field, hy, hx]

/-! ### Exact endpoint formulas for the Markov difference quotient -/

/-- For any `F : ℝ → NonemptyInterval ℝ` and `y ≠ x`, the Markov difference quotient
`(y - x)⁻¹ • (F y ⊖ₘ F x)` has endpoints equal to the unordered pair of endpoint slopes
`slope (fun t ↦ (F t).fst) x y` and `slope (fun t ↦ (F t).snd) x y`. -/
theorem smul_inv_markovSub_eq_unordered (F : ℝ → NonemptyInterval ℝ) {x y : ℝ} :
    (y - x)⁻¹ • NonemptyInterval.markovSub (F y) (F x) =
      NonemptyInterval.unordered
        (slope (fun t ↦ (F t).fst) x y) (slope (fun t ↦ (F t).snd) x y) := by
  simp only [slope_def_field, div_eq_inv_mul]
  rcases le_total 0 (y - x)⁻¹ with hinv | hinv
  · rw [NonemptyInterval.smul_of_nonneg hinv]
    ext
    · simp only [NonemptyInterval.fst_unordered, NonemptyInterval.fst_markovSub]
      exact mul_min_of_nonneg _ _ hinv
    · simp only [NonemptyInterval.snd_unordered, NonemptyInterval.snd_markovSub]
      exact mul_max_of_nonneg _ _ hinv
  · rw [NonemptyInterval.smul_of_nonpos hinv]
    ext
    · simp only [NonemptyInterval.fst_unordered, NonemptyInterval.snd_markovSub]
      exact mul_max_of_nonpos_left hinv
    · simp only [NonemptyInterval.snd_unordered, NonemptyInterval.fst_markovSub]
      exact mul_min_of_nonpos_left hinv

/-- The lower endpoint of `(y - x)⁻¹ • (F y ⊖ₘ F x)` is the minimum of the endpoint slopes. -/
theorem fst_smul_inv_markovSub (F : ℝ → NonemptyInterval ℝ) (x y : ℝ) :
    ((y - x)⁻¹ • NonemptyInterval.markovSub (F y) (F x)).fst =
      min (slope (fun t ↦ (F t).fst) x y) (slope (fun t ↦ (F t).snd) x y) := by
  rw [smul_inv_markovSub_eq_unordered, NonemptyInterval.fst_unordered]

/-- The upper endpoint of `(y - x)⁻¹ • (F y ⊖ₘ F x)` is the maximum of the endpoint slopes. -/
theorem snd_smul_inv_markovSub (F : ℝ → NonemptyInterval ℝ) (x y : ℝ) :
    ((y - x)⁻¹ • NonemptyInterval.markovSub (F y) (F x)).snd =
      max (slope (fun t ↦ (F t).fst) x y) (slope (fun t ↦ (F t).snd) x y) := by
  rw [smul_inv_markovSub_eq_unordered, NonemptyInterval.snd_unordered]

/-- Endpoint slope formula for `intervalOfEndpoints f g` on a domain `Ω` where `f ≤ g`. -/
theorem smul_inv_markovSub_intervalOfEndpoints {f g : ℝ → ℝ} {Ω : Set ℝ}
    (hfg : ∀ t ∈ Ω, f t ≤ g t) {x y : ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (y - x)⁻¹ •
        NonemptyInterval.markovSub (intervalOfEndpoints f g y) (intervalOfEndpoints f g x) =
      NonemptyInterval.unordered (slope f x y) (slope g x y) := by
  rw [smul_inv_markovSub_eq_unordered]
  congr 1 <;>
    simp [slope_def_field, intervalOfEndpoints, NonemptyInterval.fst_unordered,
      NonemptyInterval.snd_unordered, min_eq_left (hfg _ hx), min_eq_left (hfg _ hy),
      max_eq_right (hfg _ hx), max_eq_right (hfg _ hy)]

/-! ### Theorem `\ref{thmif}` and sufficiency of Theorem `\ref{wrong}` -/

/-- **Theorem (`\ref{thmif}`, right-hand part, equation `\eqref{rightd}`)**:
If the right-hand derivatives `f'_+(x)` and `g'_+(x)` of the endpoint functions of
`F(t) = [f(t), g(t)]` exist, then the right-hand Markov derivative `F'_+(x)` exists and equals
`[min(f'_+(x), g'_+(x)), max(f'_+(x), g'_+(x))]`. -/
theorem hasRightMarkovDerivAt_of_hasRightDerivAt {F : ℝ → NonemptyInterval ℝ}
    {df dg x : ℝ}
    (hf : HasRightDerivAt (fun t ↦ (F t).fst) df x)
    (hg : HasRightDerivAt (fun t ↦ (F t).snd) dg x) :
    HasRightMarkovDerivAt F (NonemptyInterval.unordered df dg) x := by
  rw [hasRightMarkovDerivAt_iff_tendsto]
  have hpair : Tendsto
      (fun y ↦ (slope (fun t ↦ (F t).fst) x y, slope (fun t ↦ (F t).snd) x y))
      (𝓝[>] x) (𝓝 (df, dg)) :=
    (hasRightDerivAt_iff_tendsto_slope.mp hf).prodMk_nhds
      (hasRightDerivAt_iff_tendsto_slope.mp hg)
  refine ((NonemptyInterval.continuous_unordered.tendsto (df, dg)).comp hpair).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (_ : x < y)
  exact (smul_inv_markovSub_eq_unordered F).symm

/-- **Theorem (`\ref{thmif}`, right-hand part on `Ω`)**:
Formulation for `F(t) = [f(t), g(t)]` defined from `f, g : ℝ → ℝ` with `f(t) ≤ g(t)` on `Ω`
and `x ∈ interior Ω`. -/
theorem hasRightMarkovDerivAt_intervalOfEndpoints_of_hasRightDerivAt
    {f g : ℝ → ℝ} {Ω : Set ℝ} (hfg : ∀ t ∈ Ω, f t ≤ g t) {x df dg : ℝ}
    (hx : x ∈ interior Ω) (hf : HasRightDerivAt f df x) (hg : HasRightDerivAt g dg x) :
    HasRightMarkovDerivAt (intervalOfEndpoints f g) (NonemptyInterval.unordered df dg) x := by
  have hΩ_nhds : Ω ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hf' : HasRightDerivAt (fun t ↦ (intervalOfEndpoints f g t).fst) df x := by
    refine hasRightDerivAt_congr_of_eventuallyEq hf ?_
      (fst_intervalOfEndpoints_of_le (hfg x (interior_subset hx))).symm
    filter_upwards [nhdsWithin_le_nhds hΩ_nhds] with t ht
    exact (fst_intervalOfEndpoints_of_le (hfg t ht)).symm
  have hg' : HasRightDerivAt (fun t ↦ (intervalOfEndpoints f g t).snd) dg x := by
    refine hasRightDerivAt_congr_of_eventuallyEq hg ?_
      (snd_intervalOfEndpoints_of_le (hfg x (interior_subset hx))).symm
    filter_upwards [nhdsWithin_le_nhds hΩ_nhds] with t ht
    exact (snd_intervalOfEndpoints_of_le (hfg t ht)).symm
  exact hasRightMarkovDerivAt_of_hasRightDerivAt hf' hg'

/-- **Theorem (`\ref{thmif}`, left-hand part, equation `\eqref{leftd}`)**:
If the left-hand derivatives `f'_-(x)` and `g'_-(x)` of the endpoint functions of
`F(t) = [f(t), g(t)]` exist, then the left-hand Markov derivative `F'_-(x)` exists and equals
`[min(f'_-(x), g'_-(x)), max(f'_-(x), g'_-(x))]`. -/
theorem hasLeftMarkovDerivAt_of_hasLeftDerivAt {F : ℝ → NonemptyInterval ℝ}
    {df dg x : ℝ}
    (hf : HasLeftDerivAt (fun t ↦ (F t).fst) df x)
    (hg : HasLeftDerivAt (fun t ↦ (F t).snd) dg x) :
    HasLeftMarkovDerivAt F (NonemptyInterval.unordered df dg) x := by
  rw [hasLeftMarkovDerivAt_iff_tendsto]
  have hpair : Tendsto
      (fun y ↦ (slope (fun t ↦ (F t).fst) x y, slope (fun t ↦ (F t).snd) x y))
      (𝓝[<] x) (𝓝 (df, dg)) :=
    (hasLeftDerivAt_iff_tendsto_slope.mp hf).prodMk_nhds
      (hasLeftDerivAt_iff_tendsto_slope.mp hg)
  refine ((NonemptyInterval.continuous_unordered.tendsto (df, dg)).comp hpair).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (_ : y < x)
  exact (smul_inv_markovSub_eq_unordered F).symm

/-- **Theorem (`\ref{thmif}`, left-hand part on `Ω`)**:
Formulation for `F(t) = [f(t), g(t)]` defined from `f, g : ℝ → ℝ` with `f(t) ≤ g(t)` on `Ω`
and `x ∈ interior Ω`. -/
theorem hasLeftMarkovDerivAt_intervalOfEndpoints_of_hasLeftDerivAt
    {f g : ℝ → ℝ} {Ω : Set ℝ} (hfg : ∀ t ∈ Ω, f t ≤ g t) {x df dg : ℝ}
    (hx : x ∈ interior Ω) (hf : HasLeftDerivAt f df x) (hg : HasLeftDerivAt g dg x) :
    HasLeftMarkovDerivAt (intervalOfEndpoints f g) (NonemptyInterval.unordered df dg) x := by
  have hΩ_nhds : Ω ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  have hf' : HasLeftDerivAt (fun t ↦ (intervalOfEndpoints f g t).fst) df x := by
    refine hasLeftDerivAt_congr_of_eventuallyEq hf ?_
      (fst_intervalOfEndpoints_of_le (hfg x (interior_subset hx))).symm
    filter_upwards [nhdsWithin_le_nhds hΩ_nhds] with t ht
    exact (fst_intervalOfEndpoints_of_le (hfg t ht)).symm
  have hg' : HasLeftDerivAt (fun t ↦ (intervalOfEndpoints f g t).snd) dg x := by
    refine hasLeftDerivAt_congr_of_eventuallyEq hg ?_
      (snd_intervalOfEndpoints_of_le (hfg x (interior_subset hx))).symm
    filter_upwards [nhdsWithin_le_nhds hΩ_nhds] with t ht
    exact (snd_intervalOfEndpoints_of_le (hfg t ht)).symm
  exact hasLeftMarkovDerivAt_of_hasLeftDerivAt hf' hg'

/-- **Markov's differentiable endpoint formula (`inter_deriv.tex:83-89`)**:
If `f` and `g` are differentiable at `x ∈ interior Ω` with `f ≤ g` on `Ω`, then
`F'(x) = [min(f'(x), g'(x)), max(f'(x), g'(x))]`. -/
theorem hasMarkovDerivAt_intervalOfEndpoints_of_hasDerivAt
    {f g : ℝ → ℝ} {Ω : Set ℝ} (hfg : ∀ t ∈ Ω, f t ≤ g t) {x df dg : ℝ}
    (hx : x ∈ interior Ω) (hf : HasDerivAt f df x) (hg : HasDerivAt g dg x) :
    NonemptyInterval.HasMarkovDerivAt (intervalOfEndpoints f g)
      (NonemptyInterval.unordered df dg) x := by
  rw [hasMarkovDerivAt_iff_hasRight_and_hasLeft]
  exact ⟨hasRightMarkovDerivAt_intervalOfEndpoints_of_hasRightDerivAt hfg hx
      (hasDerivAt_iff_hasRight_and_hasLeft.mp hf).1
      (hasDerivAt_iff_hasRight_and_hasLeft.mp hg).1,
    hasLeftMarkovDerivAt_intervalOfEndpoints_of_hasLeftDerivAt hfg hx
      (hasDerivAt_iff_hasRight_and_hasLeft.mp hf).2
      (hasDerivAt_iff_hasRight_and_hasLeft.mp hg).2⟩

/-- **Sufficiency ("IF") direction of Inaccurate Theorem `\ref{wrong}`
(`inter_deriv.tex:111-123`)**:
If either (a) both endpoints of `F` are differentiable at `x`, or (b) all four one-sided
derivatives `f'_±(x), g'_±(x)` exist and satisfy `f'_-(x) = g'_+(x)` and `g'_-(x) = f'_+(x)`
(Equation `\eqref{dpm}`), then `F` is Markov differentiable at `x`. -/
theorem markovDifferentiableAt_of_differentiableAt_or_symm_oneSided
    {F : ℝ → NonemptyInterval ℝ} {x : ℝ}
    (h : (DifferentiableAt ℝ (fun t ↦ (F t).fst) x ∧
          DifferentiableAt ℝ (fun t ↦ (F t).snd) x) ∨
         (∃ dfm dfp dgm dgp,
           HasLeftDerivAt (fun t ↦ (F t).fst) dfm x ∧
           HasRightDerivAt (fun t ↦ (F t).fst) dfp x ∧
           HasLeftDerivAt (fun t ↦ (F t).snd) dgm x ∧
           HasRightDerivAt (fun t ↦ (F t).snd) dgp x ∧
           dfm = dgp ∧ dgm = dfp)) :
    NonemptyInterval.MarkovDifferentiableAt F x := by
  rcases h with ⟨hdf, hdg⟩ | ⟨dfm, dfp, dgm, dgp, hdfm, hdfp, hdgm, hdgp, h1, h2⟩
  · exact ⟨NonemptyInterval.unordered
        (deriv (fun t ↦ (F t).fst) x) (deriv (fun t ↦ (F t).snd) x),
      NonemptyInterval.HasMarkovDerivAt.of_endpoints hdf.hasDerivAt hdg.hasDerivAt⟩
  · refine ⟨NonemptyInterval.unordered dfp dgp, ?_⟩
    rw [hasMarkovDerivAt_iff_hasRight_and_hasLeft]
    refine ⟨hasRightMarkovDerivAt_of_hasRightDerivAt hdfp hdgp, ?_⟩
    have hleft := hasLeftMarkovDerivAt_of_hasLeftDerivAt hdfm hdgm
    rwa [h1, h2, NonemptyInterval.unordered_comm] at hleft

end Papers.arxiv_2109_04878
