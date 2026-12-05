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

public import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
public import Papers.arxiv_2111_04583.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Corner Compatibility, Radial Electric Solver, and Characteristic Crease Regularity

This module formalizes corner compatibility necessity and smooth counterexamples for the
axisymmetric relativistic Vlasov–Maxwell initial-boundary value problem, the linear axisymmetric
Maxwell solution predicate and Gauss–Ampère radial electric field solver, and the one-reflection
characteristic trace operators with $C^1$ gluing across characteristic creases for Jang, Strain,
and Wong (`arXiv:2111.04583`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».corner_compat_zero_of_ibvp`,
  `Papers.«arxiv-2111.04583».hasCornerCompatibility_of_ibvp`,
  `Papers.«arxiv-2111.04583».hasCornerCompatibility_of_global_solution`,
  `Papers.«arxiv-2111.04583».not_exists_global_solution_without_corner_compat`:
  necessity of corner compatibility (`HasCornerCompatibility`) and smooth counterexamples.
- `Papers.«arxiv-2111.04583».IsLinearMaxwellSolutionOn`,
  `Papers.«arxiv-2111.04583».linearRadialElectric`,
  `Papers.«arxiv-2111.04583».linearRadialElectric_solves_gauss_ampere`,
  `Papers.«arxiv-2111.04583».abs_sub_linearRadialElectric_le`:
  linear axisymmetric Maxwell predicate, radial electric field solver, and $C^0$ stability.
- `Papers.«arxiv-2111.04583».plusTrace`,
  `Papers.«arxiv-2111.04583».plusDerivR`,
  `Papers.«arxiv-2111.04583».hasDerivWithinAt_plusTrace`,
  `Papers.«arxiv-2111.04583».plusTrace_step_reg`:
  one-reflection characteristic trace operator and $C^1$ regularity across $t - r + r_1 = 0$.

## Source correspondence

- `\label{maintheorem1}`, `\label{E1estimate}`, `\label{transport}`, `\label{P+}`, `\label{P-}`,
  `\label{Pplus lemma}`, `\label{sec:global}` in
  `mainNoColors.tex`.

## Formalization notes

- Theorem 1.12 (`\label{maintheorem1}`) omits corner compatibility at $(0, r_1)$ and $(0, r_2)$
  between $(E_\theta^0, B^0)$ and $E_\theta^b$; necessity and smooth counterexamples are proved in
  `hasCornerCompatibility_of_ibvp` and `not_exists_global_solution_without_corner_compat`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function MeasureTheory Metric Real Set Topology intervalIntegral
open scoped ContDiff

/-! ### 1. Calculus helpers on compact intervals and rectangles -/

/-- Equality of right derivatives at $0$ within $[0, T]$ and $[0, \infty)$ when $T > 0$. -/
theorem derivWithin_Icc_zero_eq_Ici {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) :
    derivWithin g (Icc 0 T) 0 = derivWithin g (Ici 0) 0 :=
  derivWithin_congr_set <| by filter_upwards [Iio_mem_nhds hT] with t ht; simp [ht.le]

private lemma continuousOn_if_le {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {a b f g : X → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (heq : ∀ x ∈ s, a x = b x → f x = g x) :
    ContinuousOn (fun x ↦ if a x ≤ b x then f x else g x) s := by
  intro x hx; rcases lt_trichotomy (a x) (b x) with hlt | h_eq | hgt
  · exact (hf x hx).congr_of_eventuallyEq ((((hb x hx).sub (ha x hx)).eventually
      (Ioi_mem_nhds (sub_pos.mpr hlt))).mono
      fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd (sub_nonneg.mp hy.le) h)
      (ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h)
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hfc⟩ := Metric.continuousWithinAt_iff.mp (hf x hx) ε hε
    obtain ⟨δ₂, hδ₂, hgc⟩ := Metric.continuousWithinAt_iff.mp (hg x hx) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hd ↦ ?_⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h_eq.le h]; split_ifs
    · exact hfc hy (hd.trans_le (min_le_left _ _))
    · rw [heq x hx h_eq]; exact hgc hy (hd.trans_le (min_le_right _ _))
  · exact (hg x hx).congr_of_eventuallyEq ((((ha x hx).sub (hb x hx)).eventually
      (Ioi_mem_nhds (sub_pos.mpr hgt))).mono
      fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (sub_pos.mp hy).not_ge)
      (ite_eq_right_iff.mpr fun h ↦ absurd h hgt.not_ge)

/-- Continuity and pointwise `HasDerivWithinAt` of `derivWithin` for $C^1$ functions on
$[a, b]$. -/
theorem derivWithin_contDiffOn_Icc {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc a b)) :
    ContinuousOn (derivWithin g (Icc a b)) (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt g (derivWithin g (Icc a b) x) (Icc a b) x := by
  have hiff := (contDiffOn_succ_iff_fderivWithin (n := (0 : ℕ∞ω)) (uniqueDiffOn_Icc hab)).mp hg
  exact ⟨(ContinuousLinearMap.apply ℝ ℝ 1).continuous.comp_continuousOn
    (contDiffOn_zero.mp hiff.2.2), fun x hx ↦ (hiff.1 x hx).hasDerivWithinAt⟩

/-- Extraction of jointly continuous temporal and radial partial derivatives from $C^1$ regularity
on $[0, T_0] \times [r_1, r_2]$. -/
theorem partials_of_contDiffOn_rect {T₀ r₁ r₂ : ℝ} (hT₀ : 0 < T₀) (hr : r₁ < r₂)
    {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (fun τ ↦ u τ q.2) (Icc 0 T₀) q.1)
        (Icc 0 T₀ ×ˢ Icc r₁ r₂) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ derivWithin (fun s ↦ u q.1 s) (Icc r₁ r₂) q.2)
        (Icc 0 T₀ ×ˢ Icc r₁ r₂) ∧
      (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, HasDerivWithinAt (fun τ ↦ u τ r)
        (derivWithin (fun τ ↦ u τ r) (Icc 0 T₀) t) (Icc 0 T₀) t) ∧
      (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, HasDerivWithinAt (fun s ↦ u t s)
        (derivWithin (fun s ↦ u t s) (Icc r₁ r₂) r) (Icc r₁ r₂) r) := by
  set Q := Icc 0 T₀ ×ˢ Icc r₁ r₂
  have hUT := uniqueDiffOn_Icc hT₀; have hUr := uniqueDiffOn_Icc hr
  have hiff := (contDiffOn_succ_iff_fderivWithin (n := (0 : ℕ∞ω)) (hUT.prod hUr)).mp hu
  have hdt : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, HasDerivWithinAt (fun τ ↦ u τ r)
      (fderivWithin ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) Q (t, r) (1, 0)) (Icc 0 T₀) t :=
    fun t ht r hr' ↦ ((hiff.1 (t, r) ⟨ht, hr'⟩).hasFDerivWithinAt).comp_hasDerivWithinAt_of_eq t
      (.prodMk (hasDerivWithinAt_id t _) (hasDerivWithinAt_const t _ r))
      (fun _ hτ ↦ ⟨hτ, hr'⟩) rfl
  have hdr : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂, HasDerivWithinAt (fun s ↦ u t s)
      (fderivWithin ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) Q (t, r) (0, 1)) (Icc r₁ r₂) r :=
    fun t ht r hr' ↦ ((hiff.1 (t, r) ⟨ht, hr'⟩).hasFDerivWithinAt).comp_hasDerivWithinAt_of_eq r
      (.prodMk (hasDerivWithinAt_const r _ t) (hasDerivWithinAt_id r _))
      (fun _ hs ↦ ⟨ht, hs⟩) rfl
  have heqt : ∀ q ∈ Q, derivWithin (fun τ ↦ u τ q.2) (Icc 0 T₀) q.1 =
      fderivWithin ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) Q q (1, 0) :=
    fun q hq ↦ (hdt q.1 hq.1 q.2 hq.2).derivWithin (hUT q.1 hq.1)
  have heqr : ∀ q ∈ Q, derivWithin (fun s ↦ u q.1 s) (Icc r₁ r₂) q.2 =
      fderivWithin ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) Q q (0, 1) :=
    fun q hq ↦ (hdr q.1 hq.1 q.2 hq.2).derivWithin (hUr q.2 hq.2)
  have hc := contDiffOn_zero.mp hiff.2.2
  exact ⟨((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp_continuousOn hc).congr heqt,
    ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp_continuousOn hc).congr heqr,
    fun t ht r hr' ↦ (heqt (t, r) ⟨ht, hr'⟩).symm ▸ hdt t ht r hr',
    fun t ht r hr' ↦ (heqr (t, r) ⟨ht, hr'⟩).symm ▸ hdr t ht r hr'⟩

/-- Criterion for `ContDiffOn ℝ 1` on $[0, T_0] \times [r_1, r_2]$ from jointly continuous
temporal and radial partial derivatives. -/
theorem contDiffOn_one_rect_of_partials {T₀ r₁ r₂ : ℝ} (hT₀ : 0 < T₀) (hr : r₁ < r₂)
    {u ut ur : ℝ → ℝ → ℝ}
    (hut : ContinuousOn (fun q : ℝ × ℝ ↦ ut q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hur : ContinuousOn (fun q : ℝ × ℝ ↦ ur q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hdt : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ u τ r) (ut t r) (Icc 0 T₀) t)
    (hdr : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ u t s) (ur t r) (Icc r₁ r₂) r) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂) := by
  set Q := Icc 0 T₀ ×ˢ Icc r₁ r₂
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q ↦
    ut q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + ur q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfd : ∀ q₀ ∈ Q, HasFDerivWithinAt (fun q : ℝ × ℝ ↦ u q.1 q.2) (L q₀) Q q₀ := by
    intro ⟨t₀, r₀⟩ hq₀; rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε; have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨δ₁, hδ₁, hut_c⟩ := Metric.continuousWithinAt_iff.mp (hut (t₀, r₀) hq₀) (ε / 2) hε2
    obtain ⟨o, ho, hr₀_o, ho_sub⟩ := mem_nhdsWithin.mp
      (Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp
        (hdr t₀ hq₀.1 r₀ hq₀.2)) hε2)
    obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp ho r₀ hr₀_o
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (Metric.ball_mem_nhds (t₀, r₀) (lt_min hδ₁ hδ₂))] with ⟨t, r⟩ hq hd
    have hd₁ : max (dist t t₀) (dist r r₀) < δ₁ :=
      Prod.dist_eq (x := (t, r)) (y := (t₀, r₀)) ▸ hd.trans_le (min_le_left _ _)
    have hr_b : ‖u t₀ r - u t₀ r₀ - (r - r₀) • ur t₀ r₀‖ ≤ (ε / 2) * ‖r - r₀‖ :=
      ho_sub ⟨hball ((le_max_right _ _).trans_lt (hd.trans_le (min_le_right _ _))), hq.2⟩
    have ht_b : ‖u t r - u t₀ r - (t - t₀) • ut t₀ r₀‖ ≤ (ε / 2) * ‖t - t₀‖ := by
      have hJ : uIcc t₀ t ⊆ Icc 0 T₀ := uIcc_subset_Icc hq₀.1 hq.1
      have hdt₁ : |t - t₀| < δ₁ := Real.dist_eq t t₀ ▸ (le_max_left _ _).trans_lt hd₁
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ ↦ u τ r - (τ - t₀) * ut t₀ r₀)
        (fun τ hτ ↦ ((hdt τ (hJ hτ) r hq.2).mono hJ).sub
          (by simpa using ((hasDerivWithinAt_id τ _).sub_const t₀).mul_const (ut t₀ r₀)))
        (fun τ hτ ↦ by
          rw [← dist_eq_norm]; refine (@hut_c (τ, r) ⟨hJ hτ, hq.2⟩ ?_).le
          rw [Prod.dist_eq]; refine max_lt ?_ ((le_max_right _ _).trans_lt hd₁)
          rw [Real.dist_eq]; exact (abs_sub_left_of_mem_uIcc hτ).trans_lt hdt₁)
        (convex_uIcc t₀ t) left_mem_uIcc right_mem_uIcc
      rwa [show u t r - (t - t₀) * ut t₀ r₀ - (u t₀ r - (t₀ - t₀) * ut t₀ r₀) =
        u t r - u t₀ r - (t - t₀) • ut t₀ r₀ by simp [smul_eq_mul]; ring] at hmvt
    rw [show u t r - u t₀ r₀ - L (t₀, r₀) ((t, r) - (t₀, r₀)) =
      (u t r - u t₀ r - (t - t₀) • ut t₀ r₀) + (u t₀ r - u t₀ r₀ - (r - r₀) • ur t₀ r₀) by
      simp [L, smul_eq_mul]; ring,
      show ‖(t, r) - (t₀, r₀)‖ = max ‖t - t₀‖ ‖r - r₀‖ from rfl]
    linarith [norm_add_le (u t r - u t₀ r - (t - t₀) • ut t₀ r₀)
      (u t₀ r - u t₀ r₀ - (r - r₀) • ur t₀ r₀),
      mul_le_mul_of_nonneg_left (le_max_left ‖t - t₀‖ ‖r - r₀‖) hε2.le,
      mul_le_mul_of_nonneg_left (le_max_right ‖t - t₀‖ ‖r - r₀‖) hε2.le]
  exact contDiffOn_succ_of_fderivWithin (n := (0 : ℕ∞ω))
    (fun q hq ↦ (hfd q hq).differentiableWithinAt) (by simp)
    (contDiffOn_zero.mpr (((hut.smul continuousOn_const).add (hur.smul continuousOn_const)).congr
      fun q hq ↦ (hfd q hq).fderivWithin
        (((uniqueDiffOn_Icc hT₀).prod (uniqueDiffOn_Icc hr)) q hq)))

/-- Directional derivative along an affine characteristic ray
$\tau \mapsto (\tau, c + \sigma\tau)$ inside $[0, T_0] \times [r_1, r_2]$. -/
theorem hasDerivWithinAt_along_char {T₀ r₁ r₂ a b c σ : ℝ}
    (hT₀ : 0 < T₀) (hr : r₁ < r₂) (ha : 0 ≤ a) (hb : b ≤ T₀)
    (hc : ∀ τ ∈ Icc a b, c + σ * τ ∈ Icc r₁ r₂) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ u q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂)) :
    ∀ τ ∈ Icc a b, HasDerivWithinAt (fun τ' ↦ u τ' (c + σ * τ'))
      (derivWithin (fun τ' ↦ u τ' (c + σ * τ)) (Icc 0 T₀) τ +
        σ * derivWithin (fun s ↦ u τ s) (Icc r₁ r₂) (c + σ * τ)) (Icc a b) τ := by
  have hUT := uniqueDiffOn_Icc hT₀; have hUr := uniqueDiffOn_Icc hr
  have hiff := (contDiffOn_succ_iff_fderivWithin (n := (0 : ℕ∞ω)) (hUT.prod hUr)).mp hu
  obtain ⟨_, _, hdt, hdr⟩ := partials_of_contDiffOn_rect hT₀ hr hu
  intro τ hτ; have hτT : τ ∈ Icc 0 T₀ := ⟨ha.trans hτ.1, hτ.2.trans hb⟩; have hs := hc τ hτ
  have hf := (hiff.1 (τ, c + σ * τ) ⟨hτT, hs⟩).hasFDerivWithinAt
  have hL10 := (hUT τ hτT).eq_deriv _ (hf.comp_hasDerivWithinAt_of_eq τ
    (.prodMk (hasDerivWithinAt_id τ _) (hasDerivWithinAt_const τ _ _))
    (fun _ hτ' ↦ ⟨hτ', hs⟩) rfl) (hdt τ hτT _ hs)
  have hL01 := (hUr _ hs).eq_deriv _ (hf.comp_hasDerivWithinAt_of_eq (c + σ * τ)
    (.prodMk (hasDerivWithinAt_const _ _ τ) (hasDerivWithinAt_id _ _))
    (fun _ hs' ↦ ⟨hτT, hs'⟩) rfl) (hdr τ hτT _ hs)
  refine (hf.comp_hasDerivWithinAt_of_eq τ (.prodMk (hasDerivWithinAt_id τ _)
    (by simpa using ((hasDerivWithinAt_id τ _).const_mul σ).const_add c))
    (fun τ' (hτ' : τ' ∈ Icc a b) ↦ ⟨⟨ha.trans hτ'.1, hτ'.2.trans hb⟩, hc τ' hτ'⟩)
    rfl).congr_deriv ?_
  rw [show ((1 : ℝ), σ) = ((1 : ℝ), (0 : ℝ)) + σ • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_smul, hL10, hL01, smul_eq_mul]; rfl

private lemma continuousOn_integral_param {P : Type*} [PseudoMetricSpace P] {K : Set P}
    (hK : IsCompact K) {A B : ℝ} {F : P → ℝ → ℝ} {a b : P → ℝ}
    (hF : ContinuousOn (fun ps : P × ℝ ↦ F ps.1 ps.2) (K ×ˢ Icc A B))
    (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    (ha_mem : MapsTo a K (Icc A B)) (hb_mem : MapsTo b K (Icc A B)) :
    ContinuousOn (fun p ↦ ∫ s in (a p)..(b p), F p s) K := by
  have hi : ∀ q ∈ K, ∀ u ∈ Icc A B, ∀ v ∈ Icc A B, IntervalIntegrable (F q) volume u v :=
    fun q hq u hu v hv ↦ ((hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hs ↦ ⟨hq, hs⟩).mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have haux : ∀ c : P → ℝ, ContinuousOn c K → MapsTo c K (Icc A B) →
      ContinuousOn (fun p ↦ ∫ s in A..(c p), F p s) K := by
    intro c hc hc_mem p₀ hp₀
    have hAB : A ∈ Icc A B := ⟨le_rfl, (hc_mem hp₀).1.trans (hc_mem hp₀).2⟩
    have hKP := hK.prod (isCompact_Icc (a := A) (b := B))
    obtain ⟨pm, _, hpm⟩ := hKP.exists_isMaxOn ⟨(p₀, A), hp₀, hAB⟩
      (continuous_norm.comp_continuousOn hF)
    set M := ‖F pm.1 pm.2‖; have hlen : 0 < B - A + 1 := by linarith [hAB.2]
    have hM1 : 0 < M + 1 := by positivity
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ₁, hδ₁, hun⟩ := Metric.uniformContinuousOn_iff.mp
      (hKP.uniformContinuousOn_of_continuous hF) (ε / (2 * (B - A + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, hcl⟩ := Metric.continuousWithinAt_iff.mp (hc p₀ hp₀)
      (ε / (2 * (M + 1))) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hd ↦ ?_⟩
    have hcp := hc_mem hp; have hcp₀ := hc_mem hp₀
    have hsp : (∫ s in A..(c p), F p s) - (∫ s in A..(c p₀), F p₀ s) =
        (∫ s in A..(c p₀), (F p s - F p₀ s)) + ∫ s in (c p₀)..(c p), F p s := by
      rw [← integral_add_adjacent_intervals (hi p hp A hAB _ hcp₀) (hi p hp _ hcp₀ _ hcp),
        add_sub_right_comm, ← integral_sub (hi p hp A hAB _ hcp₀) (hi p₀ hp₀ A hAB _ hcp₀)]
    have hb1 : ‖∫ s in A..(c p₀), (F p s - F p₀ s)‖ ≤ (ε / (2 * (B - A + 1))) * |c p₀ - A| :=
      norm_integral_le_of_norm_le_const fun s hs ↦ by
        have hm := uIcc_subset_Icc hAB hcp₀ (uIoc_subset_uIcc hs); rw [← dist_eq_norm]
        exact (hun (p, s) ⟨hp, hm⟩ (p₀, s) ⟨hp₀, hm⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hd.trans_le (min_le_left _ _))).le
    have hb2 : ‖∫ s in (c p₀)..(c p), F p s‖ ≤ M * |c p - c p₀| :=
      norm_integral_le_of_norm_le_const fun s hs ↦
        isMaxOn_iff.mp hpm (p, s) ⟨hp, uIcc_subset_Icc hcp₀ hcp (uIoc_subset_uIcc hs)⟩
    have hcd : |c p - c p₀| < ε / (2 * (M + 1)) := by
      simpa [Real.dist_eq] using hcl hp (hd.trans_le (min_le_right _ _))
    have hcA : |c p₀ - A| < B - A + 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hcp₀.1)]; linarith [hcp₀.2]
    have h1 : (ε / (2 * (B - A + 1))) * (B - A + 1) = ε / 2 := by field_simp [hlen.ne']
    have h2 : (M + 1) * (ε / (2 * (M + 1))) = ε / 2 := by field_simp [hM1.ne']
    rw [dist_eq_norm, hsp]
    have hl1 := mul_lt_mul_of_pos_left hcA (show 0 < ε / (2 * (B - A + 1)) by positivity)
    have hl2 : M * |c p - c p₀| < ε / 2 := by
      nlinarith [mul_lt_mul_of_pos_left hcd hM1, abs_nonneg (c p - c p₀)]
    linarith [norm_add_le (∫ s in A..(c p₀), (F p s - F p₀ s)) (∫ s in (c p₀)..(c p), F p s)]
  intro p₀ hp₀; have hAB : A ∈ Icc A B := ⟨le_rfl, (ha_mem hp₀).1.trans (ha_mem hp₀).2⟩
  exact ((haux b hb hb_mem).sub (haux a ha ha_mem) |>.congr fun p hp ↦
    eq_sub_of_add_eq' (integral_add_adjacent_intervals
      (hi p hp A hAB _ (ha_mem hp)) (hi p hp _ (ha_mem hp) _ (hb_mem hp)))) p₀ hp₀

private lemma hasDerivWithinAt_Icc_split {A B c p₀ d : ℝ} {g : ℝ → ℝ} (hp₀ : p₀ ∈ Icc A B)
    (h_le : ∀ p ∈ Icc A (min B c), p = p₀ → HasDerivWithinAt g d (Icc A (min B c)) p)
    (h_ge : ∀ p ∈ Icc (max A c) B, p = p₀ → HasDerivWithinAt g d (Icc (max A c) B) p) :
    HasDerivWithinAt g d (Icc A B) p₀ := by
  rcases lt_trichotomy p₀ c with hlt | rfl | hgt
  · have hd := h_le p₀ ⟨hp₀.1, le_min hp₀.2 hlt.le⟩ rfl
    rwa [← hasDerivWithinAt_inter (Iio_mem_nhds hlt),
      show Icc A B ∩ Iio c = Icc A (min B c) ∩ Iio c by ext; simp [le_min_iff]; grind,
      hasDerivWithinAt_inter (Iio_mem_nhds hlt)]
  · have h1 : HasDerivWithinAt g d (Icc A p₀) p₀ := by
      simpa [min_eq_right hp₀.2] using h_le p₀ ⟨hp₀.1, le_min hp₀.2 le_rfl⟩ rfl
    have h2 : HasDerivWithinAt g d (Icc p₀ B) p₀ := by
      simpa [max_eq_right hp₀.1] using h_ge p₀ ⟨max_le hp₀.1 le_rfl, hp₀.2⟩ rfl
    rw [← Icc_union_Icc_eq_Icc hp₀.1 hp₀.2]; exact h1.union h2
  · have hd := h_ge p₀ ⟨max_le hp₀.1 hgt.le, hp₀.2⟩ rfl
    rwa [← hasDerivWithinAt_inter (Ioi_mem_nhds hgt),
      show Icc A B ∩ Ioi c = Icc (max A c) B ∩ Ioi c by ext; simp [max_le_iff]; grind,
      hasDerivWithinAt_inter (Ioi_mem_nhds hgt)]

private def clampIcc (r₁ r₂ s : ℝ) : ℝ := max r₁ (min r₂ s)

private def extSpatial (r₁ r₂ : ℝ) (S S_s : ℝ → ℝ → ℝ) (τ s : ℝ) : ℝ :=
  if s ≤ r₁ then S τ r₁ + (s - r₁) * S_s τ r₁
  else if r₂ ≤ s then S τ r₂ + (s - r₂) * S_s τ r₂
  else S τ (clampIcc r₁ r₂ s)

private lemma extSpatial_eq_of_mem {r₁ r₂ : ℝ} (S S_s : ℝ → ℝ → ℝ) (τ : ℝ)
    {s : ℝ} (hs : s ∈ Icc r₁ r₂) : extSpatial r₁ r₂ S S_s τ s = S τ s := by
  dsimp [extSpatial]; split_ifs with h1 h2
  · rw [le_antisymm h1 hs.1]; ring
  · rw [le_antisymm hs.2 h2]; ring
  · simp [clampIcc, min_eq_right hs.2, max_eq_right hs.1]

private lemma hasDerivWithinAt_char_int {T₀ r₁ r₂ p₁ p₂ c₀ c' σ p₀ a' b' : ℝ}
    (hr : r₁ < r₂) {S S_s : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    (hS : ContinuousOn (fun q : ℝ × ℝ ↦ S q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hSs : ContinuousOn (fun q : ℝ × ℝ ↦ S_s q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hdS : ∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂, HasDerivWithinAt (S τ) (S_s τ s) (Icc r₁ r₂) s)
    (hp₀ : p₀ ∈ Icc p₁ p₂)
    (ha_mem : ∀ p ∈ Icc p₁ p₂, a p ∈ Icc 0 T₀) (hb_mem : ∀ p ∈ Icc p₁ p₂, b p ∈ Icc 0 T₀)
    (hc_mem : ∀ p ∈ Icc p₁ p₂, ∀ τ ∈ uIcc (a p) (b p), c₀ + c' * p + σ * τ ∈ Icc r₁ r₂)
    (ha : HasDerivWithinAt a a' (Icc p₁ p₂) p₀) (hb : HasDerivWithinAt b b' (Icc p₁ p₂) p₀) :
    HasDerivWithinAt (fun p ↦ ∫ τ in (a p)..(b p), S τ (c₀ + c' * p + σ * τ))
      (S (b p₀) (c₀ + c' * p₀ + σ * b p₀) * b' - S (a p₀) (c₀ + c' * p₀ + σ * a p₀) * a' +
        c' * ∫ τ in (a p₀)..(b p₀), S_s τ (c₀ + c' * p₀ + σ * τ)) (Icc p₁ p₂) p₀ := by
  let E := extSpatial r₁ r₂ S S_s
  have hcl_m : ∀ s, clampIcc r₁ r₂ s ∈ Icc r₁ r₂ :=
    fun _ ↦ ⟨le_max_left _ _, max_le hr.le (min_le_left _ _)⟩
  have hcl_eq : ∀ {s}, s ∈ Icc r₁ r₂ → clampIcc r₁ r₂ s = s :=
    fun hs ↦ by simp [clampIcc, min_eq_right hs.2, max_eq_right hs.1]
  have hcl_c : Continuous (fun q : ℝ × ℝ ↦ (q.1, clampIcc r₁ r₂ q.2)) :=
    continuous_fst.prodMk (continuous_const.max (continuous_const.min continuous_snd))
  have hS_cl := hS.comp hcl_c.continuousOn fun q (hq : q ∈ Icc 0 T₀ ×ˢ univ) ↦ ⟨hq.1, hcl_m q.2⟩
  have hSs_cl := hSs.comp hcl_c.continuousOn fun q (hq : q ∈ Icc 0 T₀ ×ˢ univ) ↦ ⟨hq.1, hcl_m q.2⟩
  have hE_c : ContinuousOn (fun q : ℝ × ℝ ↦ E q.1 q.2) (Icc 0 T₀ ×ˢ univ) := by
    have hlin : ∀ r₀ ∈ Icc r₁ r₂,
        ContinuousOn (fun q : ℝ × ℝ ↦ S q.1 r₀ + (q.2 - r₀) * S_s q.1 r₀) (Icc 0 T₀ ×ˢ univ) :=
      fun r₀ hr₀ ↦ (hS.comp (continuous_fst.prodMk continuous_const).continuousOn
        fun _ (hq : _ ∈ Icc 0 T₀ ×ˢ univ) ↦ ⟨hq.1, hr₀⟩).add
        ((continuousOn_snd.sub continuousOn_const).mul
          (hSs.comp (continuous_fst.prodMk continuous_const).continuousOn
            fun _ (hq : _ ∈ Icc 0 T₀ ×ˢ univ) ↦ ⟨hq.1, hr₀⟩))
    exact continuousOn_if_le continuousOn_snd continuousOn_const (hlin r₁ ⟨le_rfl, hr.le⟩)
      (continuousOn_if_le continuousOn_const continuousOn_snd (hlin r₂ ⟨hr.le, le_rfl⟩) hS_cl
        fun _ _ h ↦ by rw [← h, hcl_eq ⟨hr.le, le_rfl⟩]; ring)
      fun _ _ h ↦ by
        rw [h, ite_eq_right_iff.mpr fun h' ↦ absurd h' hr.not_ge, hcl_eq ⟨le_rfl, hr.le⟩]; ring
  have hdE : ∀ τ ∈ Icc 0 T₀, ∀ s : ℝ, HasDerivAt (E τ) (S_s τ (clampIcc r₁ r₂ s)) s := by
    intro τ hτ s
    have hd_l : ∀ x ≤ r₁, HasDerivWithinAt (E τ) (S_s τ r₁) (Iic r₁) x := fun x hx ↦
      (by simpa using (((hasDerivWithinAt_id x (Iic r₁)).sub_const r₁).mul_const
        (S_s τ r₁)).const_add (S τ r₁) :
        HasDerivWithinAt (fun y ↦ S τ r₁ + (y - r₁) * S_s τ r₁)
          (S_s τ r₁) (Iic r₁) x).congr_of_mem
        (fun y (hy : y ≤ r₁) ↦ by
          dsimp [E, extSpatial]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]) hx
    have hd_m : ∀ x ∈ Icc r₁ r₂, HasDerivWithinAt (E τ) (S_s τ x) (Icc r₁ r₂) x := fun x hx ↦
      (hdS τ hτ x hx).congr_of_mem (fun y hy ↦ extSpatial_eq_of_mem S S_s τ hy) hx
    have hd_r : ∀ x ≥ r₂, HasDerivWithinAt (E τ) (S_s τ r₂) (Ici r₂) x := fun x hx ↦
      (by simpa using (((hasDerivWithinAt_id x (Ici r₂)).sub_const r₂).mul_const
        (S_s τ r₂)).const_add (S τ r₂) :
        HasDerivWithinAt (fun y ↦ S τ r₂ + (y - r₂) * S_s τ r₂)
          (S_s τ r₂) (Ici r₂) x).congr_of_mem
        (fun y (hy : r₂ ≤ y) ↦ by
          dsimp [E, extSpatial]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hr.trans_le hy).not_ge,
            ite_eq_left_iff.mpr fun h ↦ absurd hy h]) hx
    rcases lt_trichotomy s r₁ with hs1 | rfl | hs1
    · rw [show clampIcc r₁ r₂ s = r₁ by simp [clampIcc, (hs1.trans hr).le, hs1.le]]
      exact (hd_l s hs1.le).hasDerivAt (Iic_mem_nhds hs1)
    · rw [hcl_eq ⟨le_rfl, hr.le⟩]
      exact ((show Iic s ∪ Icc s r₂ = Iic r₂ by ext y; simp; grind) ▸
        (hd_l s le_rfl).union (hd_m s ⟨le_rfl, hr.le⟩)).hasDerivAt (Iic_mem_nhds hr)
    · rcases lt_trichotomy s r₂ with hs2 | rfl | hs2
      · rw [hcl_eq ⟨hs1.le, hs2.le⟩]
        exact (hd_m s ⟨hs1.le, hs2.le⟩).hasDerivAt (Icc_mem_nhds hs1 hs2)
      · rw [hcl_eq ⟨hr.le, le_rfl⟩]
        exact ((show Icc r₁ s ∪ Ici s = Ici r₁ by ext y; simp; grind) ▸
           (hd_m s ⟨hr.le, le_rfl⟩).union (hd_r s le_rfl)).hasDerivAt (Ici_mem_nhds hr)
      · rw [show clampIcc r₁ r₂ s = r₂ by simp [clampIcc, hs2.le, hr.le]]
        exact (hd_r s hs2.le).hasDerivAt (Ici_mem_nhds hs2)
  have hsh : Continuous (fun qp : ℝ × ℝ ↦ (qp.1, c₀ + c' * qp.2 + σ * qp.1)) :=
    continuous_fst.prodMk ((continuous_const.add (continuous_const.mul continuous_snd)).add
      (continuous_const.mul continuous_fst))
  have hF_c : ContinuousOn (Function.uncurry fun τ p ↦ E τ (c₀ + c' * p + σ * τ))
      (Icc 0 T₀ ×ˢ Icc p₁ p₂) :=
    hE_c.comp hsh.continuousOn fun _ (hqp : _ ∈ Icc 0 T₀ ×ˢ Icc p₁ p₂) ↦ ⟨hqp.1, trivial⟩
  have hFt_c : ContinuousOn
      (Function.uncurry fun τ p ↦ S_s τ (clampIcc r₁ r₂ (c₀ + c' * p + σ * τ)) * c')
      (Icc 0 T₀ ×ˢ Icc p₁ p₂) :=
    (hSs_cl.comp hsh.continuousOn fun _ (hqp : _ ∈ Icc 0 T₀ ×ˢ Icc p₁ p₂) ↦ ⟨hqp.1, trivial⟩).mul
      continuousOn_const
  have hd_leib := hasDerivWithinAt_integral_of_continuousOn hF_c hFt_c
    (fun τ hτ p _ ↦ by
      have hd_arg : HasDerivWithinAt (fun q ↦ c₀ + c' * q + σ * τ) c' (Icc p₁ p₂) p := by
        simpa using
          (((hasDerivWithinAt_id p (Icc p₁ p₂)).const_mul c').const_add c₀).add_const (σ * τ)
      exact (hdE τ hτ (c₀ + c' * p + σ * τ)).comp_hasDerivWithinAt p hd_arg)
    hp₀ (eventually_mem_nhdsWithin.mono ha_mem) (eventually_mem_nhdsWithin.mono hb_mem) ha hb
  refine (hd_leib.congr_of_mem (fun p hp ↦ integral_congr fun τ hτ ↦
    (extSpatial_eq_of_mem S S_s τ (hc_mem p hp τ hτ)).symm) hp₀).congr_deriv ?_
  dsimp [E]; rw [extSpatial_eq_of_mem S S_s _ (hc_mem p₀ hp₀ _ right_mem_uIcc),
    extSpatial_eq_of_mem S S_s _ (hc_mem p₀ hp₀ _ left_mem_uIcc),
    ← intervalIntegral.integral_const_mul]
  exact congrArg _ (integral_congr fun τ hτ ↦ by rw [hcl_eq (hc_mem p₀ hp₀ τ hτ), mul_comm])

/-! ### 2. Corner compatibility necessity and non-existence counterexamples -/

/-- Zeroth-order corner compatibility necessity: any classical Vlasov–Maxwell initial-boundary
solution on $[0, T] \times [r_1, r_2]$ ($r_1 \le r_2$, $0 \le T$) satisfies
$E_\theta^0(r_1) = E_\theta^b(0, r_1)$ and $E_\theta^0(r_2) = E_\theta^b(0, r_2)$. -/
theorem corner_compat_zero_of_ibvp {r₁ r₂ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr : r₁ ≤ r₂) (hT : 0 ≤ T)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B) :
    Eθ₀ r₁ = Eb 0 r₁ ∧ Eθ₀ r₂ = Eb 0 r₂ := by
  obtain ⟨_, _, _, hEθ₀, _, _, hEb, _⟩ := isVlasovMaxwellIBVPOn_iff.mp hibvp
  exact ⟨(hEθ₀ r₁ ⟨le_rfl, hr⟩).symm.trans (hEb 0 ⟨le_rfl, hT⟩).1,
    (hEθ₀ r₂ ⟨hr, le_rfl⟩).symm.trans (hEb 0 ⟨le_rfl, hT⟩).2⟩

/-- First-order corner compatibility necessity: when the initial distribution $f^0$ has compact
spatial support bounded away from $r_1, r_2$ by $\delta_0 > 0$, any classical $C^1$
Vlasov–Maxwell initial-boundary solution on $[0, T]$ ($r_1 < r_2$, $0 < T$) satisfies
`HasCornerCompatibility`. -/
theorem hasCornerCompatibility_of_ibvp {r₁ r₂ T lam δ₀ M₀ : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr : r₁ < r₂) (hT : 0 < T) (hδ₀ : 0 < δ₀) (hsupp : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B) :
    HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb := by
  have hz := corner_compat_zero_of_ibvp hr.le hT.le hibvp
  obtain ⟨_, hmax, hf₀, _, hB₀, _, hEb, _⟩ := isVlasovMaxwellIBVPOn_iff.mp hibvp
  rw [isMaxwellSolutionOn_def] at hmax
  obtain ⟨_, _, _, _, _, hAmpθ, _⟩ := hmax
  rw [hasInitialSupport_iff] at hsupp
  have hj₁ : angularCurrent f 0 r₁ = 0 := by
    simp [angularCurrent_apply, show ∀ p, f 0 r₁ p = 0 from fun p ↦ by
      rw [hf₀ r₁ ⟨le_rfl, hr.le⟩ p]; by_contra h; linarith [(hsupp r₁ p h).1.1]]
  have hj₂ : angularCurrent f 0 r₂ = 0 := by
    simp [angularCurrent_apply, show ∀ p, f 0 r₂ p = 0 from fun p ↦ by
      rw [hf₀ r₂ ⟨hr.le, le_rfl⟩ p]; by_contra h; linarith [(hsupp r₂ p h).1.2]]
  rw [hasCornerCompatibility_iff]; refine ⟨hz.1, hz.2, ?_, ?_⟩
  · rw [← derivWithin_Icc_zero_eq_Ici hT,
      derivWithin_congr (fun t ht ↦ (hEb t ht).1.symm) (hEb 0 ⟨le_rfl, hT.le⟩).1.symm,
      hAmpθ 0 ⟨le_rfl, hT.le⟩ r₁ ⟨le_rfl, hr.le⟩,
      derivWithin_congr (fun s hs ↦ hB₀ s hs) (hB₀ r₁ ⟨le_rfl, hr.le⟩), hj₁, sub_zero]
  · rw [← derivWithin_Icc_zero_eq_Ici hT,
      derivWithin_congr (fun t ht ↦ (hEb t ht).2.symm) (hEb 0 ⟨le_rfl, hT.le⟩).2.symm,
      hAmpθ 0 ⟨le_rfl, hT.le⟩ r₂ ⟨hr.le, le_rfl⟩,
      derivWithin_congr (fun s hs ↦ hB₀ s hs) (hB₀ r₂ ⟨hr.le, le_rfl⟩), hj₂, sub_zero]

/-- Global classical Vlasov–Maxwell solutions on $[0, \infty)$ with compactly supported initial
plasma data away from $\partial\Omega$ necessarily satisfy `HasCornerCompatibility`. -/
theorem hasCornerCompatibility_of_global_solution {r₁ r₂ lam δ₀ M₀ : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr : r₁ < r₂) (hδ₀ : 0 < δ₀) (hsupp : HasInitialSupport r₁ r₂ δ₀ M₀ f₀)
    (hsol : IsGlobalVlasovMaxwellSolution r₁ r₂ lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B) :
    HasCornerCompatibility r₁ r₂ Eθ₀ B₀ Eb :=
  hasCornerCompatibility_of_ibvp hr one_pos hδ₀ hsupp
    ((isGlobalVlasovMaxwellSolution_iff.mp hsol).2 1 one_pos)

/-- Concrete smooth compactly supported counterexamples on $[r_1, r_2] = [1, 2]$
($\delta_0 = 1/4$, $M_0 = 1$, $\lambda = 0$, $f^0 = 0$) satisfying every smoothness,
non-negativity, and support hypothesis of the Cauchy problem, yet admitting no global $C^1$
solution without corner compatibility: (1) zeroth-order mismatch
$E_\theta^0 = 1, B^0 = 0, E_\theta^b = 0$, and (2) first-order mismatch
$E_\theta^0 = 0, B^0(r) = r, E_\theta^b = 0$ where zeroth-order compatibility holds. -/
theorem not_exists_global_solution_without_corner_compat (ψext : ℝ → ℝ → ℝ) :
    let f₀ : ℝ → Vec2 → ℝ := fun _ _ ↦ 0
    (ContDiff ℝ 2 (fun z : ℝ × Vec2 ↦ f₀ z.1 z.2) ∧
      (∀ r p, 0 ≤ f₀ r p) ∧ HasInitialSupport 1 2 (1 / 4) 1 f₀) ∧
    (ContDiff ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) ∧ ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) ∧
      ContDiff ℝ 2 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) ∧
      ¬ ∃ f Er Eθ B, IsGlobalVlasovMaxwellSolution 1 2 0 f₀
          (fun _ ↦ 1) (fun _ ↦ 0) (fun _ _ ↦ 0) (externalMagField 1 2 ψext) f Er Eθ B) ∧
    (ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) ∧ ContDiff ℝ 2 (fun r : ℝ ↦ r) ∧
      ContDiff ℝ 2 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) ∧ ((0 : ℝ) = 0 ∧ (0 : ℝ) = 0) ∧
      ¬ ∃ f Er Eθ B, IsGlobalVlasovMaxwellSolution 1 2 0 f₀
          (fun _ ↦ 0) (fun r ↦ r) (fun _ _ ↦ 0) (externalMagField 1 2 ψext) f Er Eθ B) := by
  intro f₀; have hsupp : HasInitialSupport 1 2 (1 / 4) 1 f₀ :=
    hasInitialSupport_iff.mpr fun _ _ h ↦ absurd rfl h
  refine ⟨⟨contDiff_const, fun _ _ ↦ le_rfl, hsupp⟩,
    ⟨contDiff_const, contDiff_const, contDiff_const, fun ⟨_, _, _, _, hsol⟩ ↦ ?_⟩,
    ⟨contDiff_const, contDiff_id, contDiff_const, ⟨rfl, rfl⟩, fun ⟨_, _, _, _, hsol⟩ ↦ ?_⟩⟩
  · have hc := hasCornerCompatibility_iff.mp
      (hasCornerCompatibility_of_global_solution (by norm_num) (by norm_num) hsupp hsol)
    norm_num at hc
  · have hc := hasCornerCompatibility_iff.mp
      (hasCornerCompatibility_of_global_solution (by norm_num) (by norm_num) hsupp hsol)
    have hd0 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0) 0 = 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    have hdr : derivWithin (fun r : ℝ ↦ r) (Icc 1 2) 1 = 1 :=
      (hasDerivWithinAt_id (1 : ℝ) (Icc 1 2)).derivWithin
        (uniqueDiffOn_Icc (by norm_num) 1 ⟨le_rfl, by norm_num⟩)
    linarith [hc.2.2.1]

/-! ### 3. Linear axisymmetric Maxwell predicate and radial electric field solver -/

/-- Classical $C^1$ solution predicate for the linear axisymmetric cylindrical Maxwell system on
$[0, T] \times [r_1, r_2]$ driven by prescribed densities $(\rho, J_r, J_\theta)$. -/
def IsLinearMaxwellSolutionOn (r₁ r₂ T : ℝ) (ρ Jr Jθ Er Eθ B : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
  ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
  (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
    (1 / r) * derivWithin (fun s ↦ s * Er t s) (Icc r₁ r₂) r = ρ t r) ∧
  (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, derivWithin (fun τ ↦ Er τ r) (Icc 0 T) t = -Jr t r) ∧
  (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
    derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T) t =
      -derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r - Jθ t r) ∧
  (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
    derivWithin (fun τ ↦ B τ r) (Icc 0 T) t =
      -(1 / r) * derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r)

theorem isLinearMaxwellSolutionOn_def (r₁ r₂ T : ℝ) (ρ Jr Jθ Er Eθ B : ℝ → ℝ → ℝ) :
    IsLinearMaxwellSolutionOn r₁ r₂ T ρ Jr Jθ Er Eθ B =
      (ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
        ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
        ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          (1 / r) * derivWithin (fun s ↦ s * Er t s) (Icc r₁ r₂) r = ρ t r) ∧
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, derivWithin (fun τ ↦ Er τ r) (Icc 0 T) t = -Jr t r) ∧
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T) t =
            -derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r - Jθ t r) ∧
        (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
          derivWithin (fun τ ↦ B τ r) (Icc 0 T) t =
            -(1 / r) * derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r)) := rfl

@[simp, grind =]
theorem isLinearMaxwellSolutionOn_iff {r₁ r₂ T : ℝ} {ρ Jr Jθ Er Eθ B : ℝ → ℝ → ℝ} :
    IsLinearMaxwellSolutionOn r₁ r₂ T ρ Jr Jθ Er Eθ B ↔
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Er q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Eθ q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ B q.1 q.2) (Icc 0 T ×ˢ Icc r₁ r₂) ∧
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        (1 / r) * derivWithin (fun s ↦ s * Er t s) (Icc r₁ r₂) r = ρ t r) ∧
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, derivWithin (fun τ ↦ Er τ r) (Icc 0 T) t = -Jr t r) ∧
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        derivWithin (fun τ ↦ Eθ τ r) (Icc 0 T) t =
          -derivWithin (fun s ↦ B t s) (Icc r₁ r₂) r - Jθ t r) ∧
      (∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂,
        derivWithin (fun τ ↦ B τ r) (Icc 0 T) t =
          -(1 / r) * derivWithin (fun s ↦ s * Eθ t s) (Icc r₁ r₂) r) := Iff.rfl

/-- Equivalence between `IsMaxwellSolutionOn` for $f$ and `IsLinearMaxwellSolutionOn` driven by
$(\rho(f), j_r(f), j_\theta(f))$. -/
theorem isMaxwellSolutionOn_iff_linear {r₁ r₂ T : ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ} :
    IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B ↔
      IsLinearMaxwellSolutionOn r₁ r₂ T
        (chargeDensity f) (radialCurrent f) (angularCurrent f) Er Eθ B := by
  rw [isMaxwellSolutionOn_def, isLinearMaxwellSolutionOn_iff]

/-- Explicit radial electric field formula
$E_r(t, R) = \frac{1}{R} \int_{r_1}^R r \rho(t, r)\,dr + \frac{r_1}{R} \lambda$. -/
def linearRadialElectric (r₁ lam : ℝ) (ρ : ℝ → ℝ → ℝ) (t R : ℝ) : ℝ :=
  (1 / R) * (∫ r in r₁..R, r * ρ t r) + (r₁ / R) * lam

theorem linearRadialElectric_def (r₁ lam : ℝ) (ρ : ℝ → ℝ → ℝ) :
    linearRadialElectric r₁ lam ρ =
      fun t R ↦ (1 / R) * (∫ r in r₁..R, r * ρ t r) + (r₁ / R) * lam := rfl

@[simp, grind =]
theorem linearRadialElectric_apply (r₁ lam : ℝ) (ρ : ℝ → ℝ → ℝ) (t R : ℝ) :
    linearRadialElectric r₁ lam ρ t R =
      (1 / R) * (∫ r in r₁..R, r * ρ t r) + (r₁ / R) * lam := rfl

/-- Boundary value $E_r(t, r_1) = \lambda$ of `linearRadialElectric` for $r_1 \ne 0$. -/
theorem linearRadialElectric_at_inner {r₁ lam : ℝ} (hr₁ : r₁ ≠ 0) (ρ : ℝ → ℝ → ℝ) (t : ℝ) :
    linearRadialElectric r₁ lam ρ t r₁ = lam := by
  rw [linearRadialElectric_apply, integral_same, mul_zero, zero_add, div_self hr₁, one_mul]

/-- Regularity and PDE verification for `linearRadialElectric` under the continuity equation
$\partial_t \rho + \frac{1}{r}\partial_r(r J_r) = 0$ and inner boundary flux $J_r(t, r_1) = 0$. -/
theorem linearRadialElectric_solves_gauss_ampere {r₁ r₂ T₀ lam : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT₀ : 0 < T₀) {ρ Jr : ℝ → ℝ → ℝ}
    (hρ : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ ρ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hJr : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Jr q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hcont_eq : ∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      derivWithin (fun τ ↦ ρ τ r) (Icc 0 T₀) t +
        (1 / r) * derivWithin (fun s ↦ s * Jr t s) (Icc r₁ r₂) r = 0)
    (hJr_r₁ : ∀ t ∈ Icc 0 T₀, Jr t r₁ = 0) :
    ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ linearRadialElectric r₁ lam ρ q.1 q.2)
        (Icc 0 T₀ ×ˢ Icc r₁ r₂) ∧
      linearRadialElectric r₁ lam ρ 0 r₁ = lam ∧
      (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
        (1 / r) * derivWithin (fun s ↦ s * linearRadialElectric r₁ lam ρ t s) (Icc r₁ r₂) r =
          ρ t r) ∧
      (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
        derivWithin (fun τ ↦ linearRadialElectric r₁ lam ρ τ r) (Icc 0 T₀) t = -Jr t r) := by
  set Q : Set (ℝ × ℝ) := Icc 0 T₀ ×ˢ Icc r₁ r₂; set Er := linearRadialElectric r₁ lam ρ
  have hρ_c := hρ.continuousOn; have hJr_c := hJr.continuousOn
  obtain ⟨hρt_c, _, hρ_dt, _⟩ := partials_of_contDiffOn_rect hT₀ hr hρ
  obtain ⟨_, hrJr_c, _, hrJr_dr⟩ := partials_of_contDiffOn_rect (u := fun t s ↦ s * Jr t s) hT₀ hr
    (contDiffOn_snd.mul hJr)
  have hmul_eq : ∀ t ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂,
      s * Er t s = (∫ r in r₁..s, r * ρ t r) + r₁ * lam := fun _ _ s hs ↦ by
    dsimp [Er, linearRadialElectric]; field_simp [(hr₁.trans_le hs.1).ne']
  have hdr_mul : ∀ t ∈ Icc 0 T₀, ∀ R ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ s * Er t s) (R * ρ t R) (Icc r₁ r₂) R := fun t ht R hR ↦ by
    have hF : ContinuousOn (Function.uncurry fun r (_ : ℝ) ↦ r * ρ t r)
        (Icc r₁ r₂ ×ˢ Icc r₁ r₂) :=
      continuousOn_fst.mul (hρ_c.comp (continuousOn_const.prodMk continuousOn_fst)
        fun _ hp ↦ ⟨ht, hp.1⟩)
    have hd := (hasDerivWithinAt_integral_upper_of_continuousOn (Ft := fun _ _ ↦ 0) hF
      continuousOn_const (fun r _ s _ ↦ hasDerivWithinAt_const s (Icc r₁ r₂) (r * ρ t r))
      ⟨le_rfl, hr.le⟩ hR eventually_mem_nhdsWithin (hasDerivWithinAt_id R _)).add_const (r₁ * lam)
    exact (by simpa using hd :
      HasDerivWithinAt (fun s ↦ (∫ r in r₁..s, r * ρ t r) + r₁ * lam)
        (R * ρ t R) (Icc r₁ r₂) R).congr (fun s hs ↦ hmul_eq t ht s hs) (hmul_eq t ht R hR)
  have hdr_Er : ∀ t ∈ Icc 0 T₀, ∀ R ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ Er t s) (ρ t R - Er t R / R) (Icc r₁ r₂) R := fun t ht R hR ↦ by
    have hR_ne : R ≠ 0 := (hr₁.trans_le hR.1).ne'
    refine (((hdr_mul t ht R hR).div (hasDerivWithinAt_id R _) hR_ne).congr
      (fun s hs ↦ (mul_div_cancel_left₀ (Er t s) (hr₁.trans_le hs.1).ne').symm)
      (mul_div_cancel_left₀ (Er t R) hR_ne).symm).congr_deriv (by dsimp; field_simp [hR_ne])
  have hdt_Er : ∀ t ∈ Icc 0 T₀, ∀ R ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ Er τ R) (-Jr t R) (Icc 0 T₀) t := fun t ht R hR ↦ by
    have hR_ne : R ≠ 0 := (hr₁.trans_le hR.1).ne'
    have hF : ContinuousOn (Function.uncurry fun r τ ↦ r * ρ τ r) (Icc r₁ r₂ ×ˢ Icc 0 T₀) :=
      continuousOn_fst.mul (hρ_c.comp (continuousOn_snd.prodMk continuousOn_fst)
        fun _ hp ↦ ⟨hp.2, hp.1⟩)
    have hFt : ContinuousOn (Function.uncurry fun r τ ↦ r * derivWithin (fun τ' ↦ ρ τ' r)
        (Icc 0 T₀) τ) (Icc r₁ r₂ ×ˢ Icc 0 T₀) :=
      continuousOn_fst.mul (hρt_c.comp (continuousOn_snd.prodMk continuousOn_fst)
        fun _ hp ↦ ⟨hp.2, hp.1⟩)
    have hd_int := hasDerivWithinAt_integral_upper_of_continuousOn hF hFt
      (fun r hr' τ hτ ↦ (hρ_dt τ hτ r hr').const_mul r) ⟨le_rfl, hr.le⟩ ht
      (Filter.Eventually.of_forall fun _ ↦ hR) (hasDerivWithinAt_const t (Icc 0 T₀) R)
    have h_eq_int : (∫ r in r₁..R, r * derivWithin (fun τ' ↦ ρ τ' r) (Icc 0 T₀) t) =
        ∫ r in r₁..R, -derivWithin (fun s ↦ s * Jr t s) (Icc r₁ r₂) r :=
      integral_congr fun r hr_u ↦ by
        have hm : r ∈ Icc r₁ r₂ := uIcc_subset_Icc ⟨le_rfl, hr.le⟩ hR hr_u
        have hce := hcont_eq t ht r hm; field_simp [(hr₁.trans_le hm.1).ne'] at hce; linarith
    have hint_eval : (∫ r in r₁..R, r * derivWithin (fun τ' ↦ ρ τ' r) (Icc 0 T₀) t) =
        -(R * Jr t R) := by
      rw [h_eq_int, intervalIntegral.integral_neg, integral_eq_sub_of_hasDerivAt_of_le hR.1
          (continuousOn_id.mul ((hJr_c.comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hs ↦ ⟨ht, hs⟩).mono (Icc_subset_Icc_right hR.2)))
          (fun x hx ↦ (hrJr_dr t ht x ⟨hx.1.le, hx.2.le.trans hR.2⟩).hasDerivAt
            (Icc_mem_nhds hx.1 (hx.2.trans_le hR.2)))
          (((hrJr_c.comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hs ↦ ⟨ht, hs⟩).mono (uIcc_subset_Icc ⟨le_rfl, hr.le⟩ hR)).intervalIntegrable)]
      simp [hJr_r₁ t ht]
    refine ((hd_int.const_mul (1 / R)).add_const ((r₁ / R) * lam)).congr_deriv ?_
    rw [mul_zero, zero_add, hint_eval]; field_simp [hR_ne]
  have hEr_c : ContinuousOn (fun q : ℝ × ℝ ↦ Er q.1 q.2) Q := by
    have hR_ne : ∀ q ∈ Q, q.2 ≠ 0 := fun _ hq ↦ (hr₁.trans_le hq.2.1).ne'
    have hint_c : ContinuousOn (fun q : ℝ × ℝ ↦ ∫ r in r₁..q.2, r * ρ q.1 r) Q :=
      continuousOn_integral_param (P := ℝ × ℝ) (K := Q) (A := r₁) (B := r₂)
        (isCompact_Icc.prod isCompact_Icc) (F := fun q r ↦ r * ρ q.1 r)
        (continuousOn_snd.mul (hρ_c.comp ((continuous_fst.comp continuous_fst).prodMk
          continuous_snd).continuousOn fun _ hp ↦ ⟨hp.1.1, hp.2⟩))
        continuousOn_const continuousOn_snd (fun _ _ ↦ ⟨le_rfl, hr.le⟩) (fun _ hq ↦ hq.2)
    exact ((continuousOn_const.div continuousOn_snd hR_ne).mul hint_c).add
      ((continuousOn_const.div continuousOn_snd hR_ne).mul continuousOn_const)
  refine ⟨contDiffOn_one_rect_of_partials hT₀ hr hJr_c.neg
      (hρ_c.sub (hEr_c.div continuousOn_snd fun _ hq ↦ (hr₁.trans_le hq.2.1).ne'))
      hdt_Er hdr_Er, linearRadialElectric_at_inner hr₁.ne' ρ 0, fun t ht r hr_m ↦ ?_,
    fun t ht r hr_m ↦ (hdt_Er t ht r hr_m).derivWithin (uniqueDiffOn_Icc hT₀ t ht)⟩
  rw [(hdr_mul t ht r hr_m).derivWithin (uniqueDiffOn_Icc hr r hr_m)]
  field_simp [(hr₁.trans_le hr_m.1).ne']

/-- Quantitative $C^0$ source-stability estimate for `linearRadialElectric`: if
$|\rho_1(t, r) - \rho_2(t, r)| \le M_\rho$ on $[r_1, r_2]$, then
$|E_{r,1}(t, R) - E_{r,2}(t, R)| \le \frac{r_2^2 - r_1^2}{2 r_1} M_\rho$. -/
theorem abs_sub_linearRadialElectric_le {r₁ r₂ lam Mρ t R : ℝ}
    (hr₁ : 0 < r₁) (hR : R ∈ Icc r₁ r₂) {ρ₁ ρ₂ : ℝ → ℝ → ℝ}
    (hρ₁ : ContinuousOn (ρ₁ t) (Icc r₁ r₂)) (hρ₂ : ContinuousOn (ρ₂ t) (Icc r₁ r₂))
    (hdiff : ∀ r ∈ Icc r₁ r₂, |ρ₁ t r - ρ₂ t r| ≤ Mρ) :
    |linearRadialElectric r₁ lam ρ₁ t R - linearRadialElectric r₁ lam ρ₂ t R| ≤
      ((r₂ ^ 2 - r₁ ^ 2) / (2 * r₁)) * Mρ := by
  have hR_pos : 0 < R := hr₁.trans_le hR.1; have hr₁₂ : r₁ ≤ r₂ := hR.1.trans hR.2
  have hMρ_nn : 0 ≤ Mρ := (abs_nonneg _).trans (hdiff r₁ ⟨le_rfl, hr₁₂⟩)
  have hi : ∀ {ρ : ℝ → ℝ → ℝ}, ContinuousOn (ρ t) (Icc r₁ r₂) →
      IntervalIntegrable (fun r ↦ r * ρ t r) volume r₁ R := fun hρ ↦
    ((continuousOn_id.mul hρ).mono (uIcc_subset_Icc ⟨le_rfl, hr₁₂⟩ hR)).intervalIntegrable
  rw [show linearRadialElectric r₁ lam ρ₁ t R - linearRadialElectric r₁ lam ρ₂ t R =
      (1 / R) * ∫ r in r₁..R, r * (ρ₁ t r - ρ₂ t r) by
    rw [linearRadialElectric_apply, linearRadialElectric_apply,
      show (fun r ↦ r * (ρ₁ t r - ρ₂ t r)) = fun r ↦ r * ρ₁ t r - r * ρ₂ t r by ext; ring,
      integral_sub (hi hρ₁) (hi hρ₂)]; ring,
    abs_mul, abs_of_pos (one_div_pos.mpr hR_pos), ← Real.norm_eq_abs]
  have hint_le : ‖∫ r in r₁..R, r * (ρ₁ t r - ρ₂ t r)‖ ≤ ((R ^ 2 - r₁ ^ 2) / 2) * Mρ := by
    have hq : (∫ r in r₁..R, r * Mρ) = ((R ^ 2 - r₁ ^ 2) / 2) * Mρ := by
      have hiM : IntervalIntegrable (fun r ↦ r * Mρ) volume r₁ R :=
        (continuous_id.mul continuous_const).intervalIntegrable r₁ R
      rw [integral_eq_sub_of_hasDerivAt (f := fun r ↦ (r ^ 2 / 2) * Mρ)
        (fun x _ ↦ by convert (((hasDerivAt_pow 2 x).div_const 2).mul_const Mρ) using 1; ring)
        hiM]; ring
    rw [← hq]; refine norm_integral_le_of_norm_le hR.1
      (Filter.Eventually.of_forall fun r hr_ioc ↦ ?_)
      ((continuous_id.mul continuous_const).intervalIntegrable r₁ R)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hr₁.trans hr_ioc.1)]
    exact mul_le_mul_of_nonneg_left (hdiff r ⟨hr_ioc.1.le, hr_ioc.2.trans hR.2⟩)
      (hr₁.trans hr_ioc.1).le
  calc (1 / R) * ‖∫ r in r₁..R, r * (ρ₁ t r - ρ₂ t r)‖
      ≤ (1 / R) * (((R ^ 2 - r₁ ^ 2) / 2) * Mρ) :=
        mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr hR_pos.le)
    _ ≤ (1 / r₁) * (((r₂ ^ 2 - r₁ ^ 2) / 2) * Mρ) :=
        mul_le_mul (one_div_le_one_div_of_le hr₁ hR.1)
          (mul_le_mul_of_nonneg_right
            (by linarith [sq_le_sq' (by linarith) hR.2, sq_le_sq' (by linarith) hR.1]) hMρ_nn)
          (mul_nonneg (by linarith [sq_le_sq' (by linarith) hR.1]) hMρ_nn)
          (one_div_nonneg.mpr hr₁.le)
    _ = ((r₂ ^ 2 - r₁ ^ 2) / (2 * r₁)) * Mρ := by ring

/-! ### 4. One-reflection characteristic trace operators and crease $C^1$ gluing -/

/-- Forward characteristic trace operator on $[0, T_0] \times [r_1, r_2]$ incorporating at most
one inner-boundary reflection at $r = r_1$. -/
def plusTrace (r₁ : ℝ) (g₀ g_b : ℝ → ℝ) (S : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  let u := t - r + r₁; let t₁ := max 0 u
  (if u ≤ 0 then g₀ (r - t) else g_b u) -
    (∫ τ in (0 : ℝ)..t₁, S τ (r₁ + t₁ - τ)) + ∫ τ in t₁..t, S τ (r - t + τ)

theorem plusTrace_def (r₁ : ℝ) (g₀ g_b : ℝ → ℝ) (S : ℝ → ℝ → ℝ) :
    plusTrace r₁ g₀ g_b S = fun t r ↦
      let u := t - r + r₁; let t₁ := max 0 u
      (if u ≤ 0 then g₀ (r - t) else g_b u) -
        (∫ τ in (0 : ℝ)..t₁, S τ (r₁ + t₁ - τ)) + ∫ τ in t₁..t, S τ (r - t + τ) := rfl

theorem plusTrace_apply (r₁ : ℝ) (g₀ g_b : ℝ → ℝ) (S : ℝ → ℝ → ℝ) (t r : ℝ) :
    plusTrace r₁ g₀ g_b S t r =
      ((if t - r + r₁ ≤ 0 then g₀ (r - t) else g_b (t - r + r₁)) -
        ∫ τ in (0 : ℝ)..max 0 (t - r + r₁), S τ (r₁ + max 0 (t - r + r₁) - τ)) +
      ∫ τ in max 0 (t - r + r₁)..t, S τ (r - t + τ) := rfl

/-- Radial derivative operator corresponding to `plusTrace` across the characteristic crease
$t - r + r_1 = 0$. -/
def plusDerivR (r₁ : ℝ) (g₀' g_b' : ℝ → ℝ) (S S_s : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  let u := t - r + r₁; let t₁ := max 0 u
  (if u ≤ 0 then g₀' (r - t) else -g_b' u + 2 * S u r₁) +
    (∫ τ in (0 : ℝ)..t₁, S_s τ (r₁ + t₁ - τ)) + ∫ τ in t₁..t, S_s τ (r - t + τ)

theorem plusDerivR_def (r₁ : ℝ) (g₀' g_b' : ℝ → ℝ) (S S_s : ℝ → ℝ → ℝ) :
    plusDerivR r₁ g₀' g_b' S S_s = fun t r ↦
      let u := t - r + r₁; let t₁ := max 0 u
      (if u ≤ 0 then g₀' (r - t) else -g_b' u + 2 * S u r₁) +
        (∫ τ in (0 : ℝ)..t₁, S_s τ (r₁ + t₁ - τ)) + ∫ τ in t₁..t, S_s τ (r - t + τ) := rfl

theorem plusDerivR_apply (r₁ : ℝ) (g₀' g_b' : ℝ → ℝ) (S S_s : ℝ → ℝ → ℝ) (t r : ℝ) :
    plusDerivR r₁ g₀' g_b' S S_s t r =
      ((if t - r + r₁ ≤ 0 then g₀' (r - t) else -g_b' (t - r + r₁) + 2 * S (t - r + r₁) r₁) +
        ∫ τ in (0 : ℝ)..max 0 (t - r + r₁), S_s τ (r₁ + max 0 (t - r + r₁) - τ)) +
      ∫ τ in max 0 (t - r + r₁)..t, S_s τ (r - t + τ) := rfl

private lemma continuousOn_char_comb {T₀ r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (hT_half : T₀ ≤ (r₂ - r₁) / 2)
    (σ₁ : ℝ) {g₀ h_b : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hg₀ : ContinuousOn g₀ (Icc r₁ r₂)) (hhb : ContinuousOn h_b (Icc 0 T₀)) (h0 : g₀ r₁ = h_b 0)
    (hF : ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂)) :
    ContinuousOn (fun q : ℝ × ℝ ↦
      (if q.1 - q.2 + r₁ ≤ 0 then g₀ (q.2 - q.1) else h_b (q.1 - q.2 + r₁)) +
        σ₁ * (∫ τ in (0 : ℝ)..max 0 (q.1 - q.2 + r₁),
          F τ (r₁ + max 0 (q.1 - q.2 + r₁) - τ)) +
        ∫ τ in max 0 (q.1 - q.2 + r₁)..q.1, F τ (q.2 - q.1 + τ)) (Icc 0 T₀ ×ˢ Icc r₁ r₂) := by
  set Q : Set (ℝ × ℝ) := Icc 0 T₀ ×ˢ Icc r₁ r₂
  have hcl_m : ∀ s, clampIcc r₁ r₂ s ∈ Icc r₁ r₂ :=
    fun _ ↦ ⟨le_max_left _ _, max_le hr (min_le_left _ _)⟩
  have hcl_eq : ∀ {s}, s ∈ Icc r₁ r₂ → clampIcc r₁ r₂ s = s := fun hs ↦ by
    simp [clampIcc, min_eq_right hs.2, max_eq_right hs.1]
  let t₁f : ℝ × ℝ → ℝ := fun q ↦ max 0 (q.1 - q.2 + r₁)
  have ht₁_c : Continuous t₁f :=
    continuous_const.max ((continuous_fst.sub continuous_snd).add continuous_const)
  have ht₁_m : MapsTo t₁f Q (Icc 0 T₀) :=
    fun _ hq ↦ ⟨le_max_left _ _, max_le (hq.1.1.trans hq.1.2) (by linarith [hq.1.2, hq.2.1])⟩
  have hc_if : ContinuousOn (fun q : ℝ × ℝ ↦
      if q.1 - q.2 + r₁ ≤ 0 then g₀ (clampIcc r₁ r₂ (q.2 - q.1)) else h_b (t₁f q)) Q :=
    continuousOn_if_le ((continuousOn_fst.sub continuousOn_snd).add continuousOn_const)
      continuousOn_const (hg₀.comp (continuous_const.max (continuous_const.min
        (continuous_snd.sub continuous_fst))).continuousOn fun _ _ ↦ hcl_m _)
      (hhb.comp ht₁_c.continuousOn ht₁_m) fun q _ hu ↦ by
        dsimp [t₁f]; rw [show q.2 - q.1 = r₁ by linarith, hcl_eq ⟨le_rfl, hr⟩, hu, max_self, h0]
  have hI₁ : ContinuousOn (fun q : ℝ × ℝ ↦
      ∫ τ in (0 : ℝ)..t₁f q, F τ (clampIcc r₁ r₂ (r₁ + t₁f q - τ))) Q :=
    continuousOn_integral_param (P := ℝ × ℝ) (K := Q) (A := 0) (B := T₀)
      (isCompact_Icc.prod isCompact_Icc) (F := fun q τ ↦ F τ (clampIcc r₁ r₂ (r₁ + t₁f q - τ)))
      (hF.comp (continuous_snd.prodMk (continuous_const.max (continuous_const.min
        ((continuous_const.add (ht₁_c.comp continuous_fst)).sub continuous_snd)))).continuousOn
        fun _ hp ↦ ⟨hp.2, hcl_m _⟩)
      continuousOn_const ht₁_c.continuousOn (fun _ hq ↦ ⟨le_rfl, hq.1.1.trans hq.1.2⟩) ht₁_m
  have hI₂ : ContinuousOn (fun q : ℝ × ℝ ↦
      ∫ τ in t₁f q..q.1, F τ (clampIcc r₁ r₂ (q.2 - q.1 + τ))) Q :=
    continuousOn_integral_param (P := ℝ × ℝ) (K := Q) (A := 0) (B := T₀)
      (isCompact_Icc.prod isCompact_Icc) (F := fun q τ ↦ F τ (clampIcc r₁ r₂ (q.2 - q.1 + τ)))
      (hF.comp (continuous_snd.prodMk (continuous_const.max (continuous_const.min
        (((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)).add
          continuous_snd)))).continuousOn fun _ hp ↦ ⟨hp.2, hcl_m _⟩)
      ht₁_c.continuousOn continuousOn_fst ht₁_m (fun _ hq ↦ hq.1)
  refine ((hc_if.add ((continuousOn_const (c := σ₁)).mul hI₁)).add hI₂).congr fun q hq ↦ ?_
  have ht₁_le : t₁f q ≤ q.1 := max_le hq.1.1 (by linarith [hq.2.1])
  have heq_if : (if q.1 - q.2 + r₁ ≤ 0 then g₀ (q.2 - q.1) else h_b (q.1 - q.2 + r₁)) =
      if q.1 - q.2 + r₁ ≤ 0 then g₀ (clampIcc r₁ r₂ (q.2 - q.1)) else h_b (t₁f q) := by
    split_ifs with hu
    · rw [hcl_eq ⟨by linarith, by linarith [hq.1.1, hq.2.2]⟩]
    · dsimp [t₁f]; rw [max_eq_right (le_of_not_ge hu)]
  have heq₁ : (∫ τ in (0 : ℝ)..t₁f q, F τ (r₁ + t₁f q - τ)) =
      ∫ τ in (0 : ℝ)..t₁f q, F τ (clampIcc r₁ r₂ (r₁ + t₁f q - τ)) :=
    integral_congr fun τ hτ ↦ by
      have hτ' := uIcc_of_le (ht₁_m hq).1 ▸ hτ
      rw [hcl_eq ⟨by linarith [hτ'.2], by linarith [hτ'.1, (ht₁_m hq).2, hT_half]⟩]
  have heq₂ : (∫ τ in t₁f q..q.1, F τ (q.2 - q.1 + τ)) =
      ∫ τ in t₁f q..q.1, F τ (clampIcc r₁ r₂ (q.2 - q.1 + τ)) :=
    integral_congr fun τ hτ ↦ by
      have hτ' := uIcc_of_le ht₁_le ▸ hτ
      rw [hcl_eq ⟨by linarith [hτ'.1, le_max_right 0 (q.1 - q.2 + r₁)],
        by linarith [hτ'.2, hq.2.2]⟩]
  dsimp [t₁f] at heq₁ heq₂ ⊢; rw [heq_if, heq₁, heq₂]

private lemma abs_char_int_sub_le {T₀ r₁ r₂ t r M : ℝ} (hT_half : T₀ ≤ (r₂ - r₁) / 2)
    (ht : t ∈ Icc 0 T₀) (hr : r ∈ Icc r₁ r₂) (σ₁ : ℝ) (hσ : |σ₁| = 1) {F₁ F₂ : ℝ → ℝ → ℝ}
    (hF₁ : ContinuousOn (fun q : ℝ × ℝ ↦ F₁ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hF₂ : ContinuousOn (fun q : ℝ × ℝ ↦ F₂ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hdiff : ∀ τ ∈ Icc 0 t, ∀ s ∈ Icc r₁ r₂, |F₁ τ s - F₂ τ s| ≤ M) :
    let t₁ := max 0 (t - r + r₁)
    |(σ₁ * (∫ τ in (0 : ℝ)..t₁, F₁ τ (r₁ + t₁ - τ)) + ∫ τ in t₁..t, F₁ τ (r - t + τ)) -
      (σ₁ * (∫ τ in (0 : ℝ)..t₁, F₂ τ (r₁ + t₁ - τ)) + ∫ τ in t₁..t, F₂ τ (r - t + τ))| ≤
        t * M := by
  intro t₁; have ht₁_0 : 0 ≤ t₁ := le_max_left _ _
  have ht₁_t : t₁ ≤ t := max_le ht.1 (by linarith [hr.1])
  have hm₁ : ∀ τ ∈ uIcc 0 t₁, r₁ + t₁ - τ ∈ Icc r₁ r₂ := fun τ hτ ↦ by
    have hτ' := uIcc_of_le ht₁_0 ▸ hτ
    exact ⟨by linarith [hτ'.2], by linarith [hτ'.1, ht₁_t, ht.2, hT_half]⟩
  have hm₂ : ∀ τ ∈ uIcc t₁ t, r - t + τ ∈ Icc r₁ r₂ := fun τ hτ ↦ by
    have hτ' := uIcc_of_le ht₁_t ▸ hτ
    exact ⟨by linarith [hτ'.1, le_max_right 0 (t - r + r₁)], by linarith [hτ'.2, hr.2]⟩
  have hi₁ : ∀ {F : ℝ → ℝ → ℝ},
      ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂) →
      IntervalIntegrable (fun τ ↦ F τ (r₁ + t₁ - τ)) volume 0 t₁ := fun hF ↦
    (hF.comp (continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id)) fun τ hτ ↦
      ⟨⟨(uIcc_of_le ht₁_0 ▸ hτ).1, (uIcc_of_le ht₁_0 ▸ hτ).2.trans (ht₁_t.trans ht.2)⟩,
        hm₁ τ hτ⟩).intervalIntegrable
  have hi₂ : ∀ {F : ℝ → ℝ → ℝ},
      ContinuousOn (fun q : ℝ × ℝ ↦ F q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂) →
      IntervalIntegrable (fun τ ↦ F τ (r - t + τ)) volume t₁ t := fun hF ↦
    (hF.comp (continuousOn_id.prodMk (continuousOn_const.add continuousOn_id)) fun τ hτ ↦
      ⟨⟨ht₁_0.trans (uIcc_of_le ht₁_t ▸ hτ).1, (uIcc_of_le ht₁_t ▸ hτ).2.trans ht.2⟩,
        hm₂ τ hτ⟩).intervalIntegrable
  have hb₁ : |∫ τ in (0 : ℝ)..t₁, (F₁ τ (r₁ + t₁ - τ) - F₂ τ (r₁ + t₁ - τ))| ≤ M * t₁ := by
    have h := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t₁) (C := M)
      (f := fun τ ↦ F₁ τ (r₁ + t₁ - τ) - F₂ τ (r₁ + t₁ - τ)) fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact hdiff τ ⟨(uIcc_of_le ht₁_0 ▸ uIoc_subset_uIcc hτ).1,
          (uIcc_of_le ht₁_0 ▸ uIoc_subset_uIcc hτ).2.trans ht₁_t⟩ _ (hm₁ τ (uIoc_subset_uIcc hτ))
    simpa [Real.norm_eq_abs, abs_of_nonneg ht₁_0] using h
  have hb₂ : |∫ τ in t₁..t, (F₁ τ (r - t + τ) - F₂ τ (r - t + τ))| ≤ M * (t - t₁) := by
    have h := norm_integral_le_of_norm_le_const (a := t₁) (b := t) (C := M)
      (f := fun τ ↦ F₁ τ (r - t + τ) - F₂ τ (r - t + τ)) fun τ hτ ↦ by
        rw [Real.norm_eq_abs]
        exact hdiff τ ⟨ht₁_0.trans (uIcc_of_le ht₁_t ▸ uIoc_subset_uIcc hτ).1,
          (uIcc_of_le ht₁_t ▸ uIoc_subset_uIcc hτ).2⟩ _ (hm₂ τ (uIoc_subset_uIcc hτ))
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁_t)] using h
  rw [show (σ₁ * (∫ τ in (0 : ℝ)..t₁, F₁ τ (r₁ + t₁ - τ)) + ∫ τ in t₁..t, F₁ τ (r - t + τ)) -
      (σ₁ * (∫ τ in (0 : ℝ)..t₁, F₂ τ (r₁ + t₁ - τ)) + ∫ τ in t₁..t, F₂ τ (r - t + τ)) =
      σ₁ * (∫ τ in (0 : ℝ)..t₁, (F₁ τ (r₁ + t₁ - τ) - F₂ τ (r₁ + t₁ - τ))) +
      ∫ τ in t₁..t, (F₁ τ (r - t + τ) - F₂ τ (r - t + τ)) by
    rw [integral_sub (hi₁ hF₁) (hi₁ hF₂), integral_sub (hi₂ hF₁) (hi₂ hF₂)]; ring]
  have h1 := abs_add_le (σ₁ * ∫ τ in (0 : ℝ)..t₁, (F₁ τ (r₁ + t₁ - τ) - F₂ τ (r₁ + t₁ - τ)))
    (∫ τ in t₁..t, (F₁ τ (r - t + τ) - F₂ τ (r - t + τ)))
  rw [abs_mul, hσ, one_mul] at h1; linarith

/-- Pointwise source-difference Lipschitz estimate for `plusTrace` on $[0, T_0] \times [r_1, r_2]$
when $T_0 \le (r_2 - r_1)/2$. -/
theorem abs_plusTrace_sub_le {T₀ r₁ r₂ t r M : ℝ} (hT_half : T₀ ≤ (r₂ - r₁) / 2)
    (ht : t ∈ Icc 0 T₀) (hr : r ∈ Icc r₁ r₂) (g₀ g_b : ℝ → ℝ) {S₁ S₂ : ℝ → ℝ → ℝ}
    (hS₁ : ContinuousOn (fun q : ℝ × ℝ ↦ S₁ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hS₂ : ContinuousOn (fun q : ℝ × ℝ ↦ S₂ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hdiff : ∀ τ ∈ Icc 0 t, ∀ s ∈ Icc r₁ r₂, |S₁ τ s - S₂ τ s| ≤ M) :
    |plusTrace r₁ g₀ g_b S₁ t r - plusTrace r₁ g₀ g_b S₂ t r| ≤ t * M := by
  have h := abs_char_int_sub_le hT_half ht hr (-1) (by norm_num) hS₁ hS₂ hdiff
  dsimp only [plusTrace]; convert h using 2; ring

/-- Pointwise source-difference Lipschitz estimate for `plusDerivR` on
$[0, T_0] \times [r_1, r_2]$ when $T_0 \le (r_2 - r_1)/2$. -/
theorem abs_plusDerivR_sub_le {T₀ r₁ r₂ t r M₀ M₁ : ℝ} (hT_half : T₀ ≤ (r₂ - r₁) / 2)
    (ht : t ∈ Icc 0 T₀) (hr : r ∈ Icc r₁ r₂) (hM₀ : 0 ≤ M₀) (g₀' g_b' : ℝ → ℝ)
    {S₁ S₂ Ss₁ Ss₂ : ℝ → ℝ → ℝ}
    (hSs₁ : ContinuousOn (fun q : ℝ × ℝ ↦ Ss₁ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hSs₂ : ContinuousOn (fun q : ℝ × ℝ ↦ Ss₂ q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hdS : ∀ τ ∈ Icc 0 t, ∀ s ∈ Icc r₁ r₂, |S₁ τ s - S₂ τ s| ≤ M₀)
    (hdSs : ∀ τ ∈ Icc 0 t, ∀ s ∈ Icc r₁ r₂, |Ss₁ τ s - Ss₂ τ s| ≤ M₁) :
    |plusDerivR r₁ g₀' g_b' S₁ Ss₁ t r - plusDerivR r₁ g₀' g_b' S₂ Ss₂ t r| ≤
      2 * M₀ + t * M₁ := by
  let u := t - r + r₁; let t₁ := max 0 u
  set B := (1 * (∫ τ in (0 : ℝ)..t₁, Ss₁ τ (r₁ + t₁ - τ)) + ∫ τ in t₁..t, Ss₁ τ (r - t + τ)) -
    (1 * (∫ τ in (0 : ℝ)..t₁, Ss₂ τ (r₁ + t₁ - τ)) + ∫ τ in t₁..t, Ss₂ τ (r - t + τ))
  have hI : |B| ≤ t * M₁ := abs_char_int_sub_le hT_half ht hr 1 (by norm_num) hSs₁ hSs₂ hdSs
  set A := (if u ≤ 0 then g₀' (r - t) else -g_b' u + 2 * S₁ u r₁) -
    (if u ≤ 0 then g₀' (r - t) else -g_b' u + 2 * S₂ u r₁)
  have hA : |A| ≤ 2 * M₀ := by
    dsimp [A]; split_ifs with hu
    · simp [hM₀]
    · rw [show -g_b' u + 2 * S₁ u r₁ - (-g_b' u + 2 * S₂ u r₁) = 2 * (S₁ u r₁ - S₂ u r₁) by ring,
        abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left
        (hdS u ⟨le_of_not_ge hu, by linarith [hr.1]⟩ r₁ ⟨le_rfl, hr.1.trans hr.2⟩) zero_le_two
  rw [show plusDerivR r₁ g₀' g_b' S₁ Ss₁ t r - plusDerivR r₁ g₀' g_b' S₂ Ss₂ t r = A + B by
    dsimp [plusDerivR, A, B, u, t₁]; ring]
  linarith [abs_add_le A B]

/-- Radial and temporal partial derivatives of `plusTrace` across the characteristic crease
$t - r + r_1 = 0$ under zeroth- and first-order corner compatibility. -/
theorem hasDerivWithinAt_plusTrace {T₀ r₁ r₂ : ℝ}
    (hT₀ : 0 < T₀) (hr : r₁ < r₂) (hT_half : T₀ ≤ (r₂ - r₁) / 2)
    {g₀ g_b : ℝ → ℝ} {S S_s : ℝ → ℝ → ℝ}
    (hg₀ : ContDiffOn ℝ 1 g₀ (Icc r₁ r₂)) (hgb : ContDiffOn ℝ 1 g_b (Icc 0 T₀))
    (h0 : g₀ r₁ = g_b 0)
    (hS : ContinuousOn (fun q : ℝ × ℝ ↦ S q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hSs : ContinuousOn (fun q : ℝ × ℝ ↦ S_s q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hdS : ∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂, HasDerivWithinAt (S τ) (S_s τ s) (Icc r₁ r₂) s)
    (h1 : derivWithin g₀ (Icc r₁ r₂) r₁ = -derivWithin g_b (Icc 0 T₀) 0 + 2 * S 0 r₁) :
    (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun s ↦ plusTrace r₁ g₀ g_b S t s)
        (plusDerivR r₁ (derivWithin g₀ (Icc r₁ r₂)) (derivWithin g_b (Icc 0 T₀)) S S_s t r)
        (Icc r₁ r₂) r) ∧
    (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (fun τ ↦ plusTrace r₁ g₀ g_b S τ r)
        (S t r - plusDerivR r₁ (derivWithin g₀ (Icc r₁ r₂))
          (derivWithin g_b (Icc 0 T₀)) S S_s t r) (Icc 0 T₀) t) := by
  obtain ⟨_, hd_g₀⟩ := derivWithin_contDiffOn_Icc hr hg₀
  obtain ⟨_, hd_gb⟩ := derivWithin_contDiffOn_Icc hT₀ hgb
  set g₀' := derivWithin g₀ (Icc r₁ r₂); set g_b' := derivWithin g_b (Icc 0 T₀)
  have hif0 : ∀ {a b}, 0 ≤ a - b + r₁ →
      (if a - b + r₁ ≤ 0 then g₀ (b - a) else g_b (a - b + r₁)) = g_b (a - b + r₁) := by
    intro a b h; split_ifs with hle
    · rw [show b - a = r₁ by linarith, show a - b + r₁ = 0 by linarith, h0]
    · rfl
  have hif1 : ∀ {a b}, 0 ≤ a - b + r₁ →
      (if a - b + r₁ ≤ 0 then g₀' (b - a) else -g_b' (a - b + r₁) + 2 * S (a - b + r₁) r₁) =
        -g_b' (a - b + r₁) + 2 * S (a - b + r₁) r₁ := by
    intro a b h; split_ifs with hle
    · rw [show b - a = r₁ by linarith, show a - b + r₁ = 0 by linarith, h1]
    · rfl
  have hdn : ∀ c x (I : Set ℝ), HasDerivWithinAt (fun y ↦ c - y) (-1) I x := fun c x I ↦ by
    simpa [sub_eq_add_neg] using ((hasDerivWithinAt_id x I).neg).const_add c
  constructor
  · intro t ht r₀ hr₀
    refine hasDerivWithinAt_Icc_split (c := t + r₁) hr₀ (fun s hs hsr ↦ ?_) (fun s hs hsr ↦ ?_)
    · subst hsr
      set Js := Icc r₁ (min r₂ (t + r₁))
      have hu_m : ∀ x ∈ Js, t - x + r₁ ∈ Icc 0 T₀ :=
        fun x hx ↦ ⟨by linarith [(le_min_iff.mp hx.2).2], by linarith [hx.1, ht.2]⟩
      have hd_u : HasDerivWithinAt (fun x ↦ t - x + r₁) (-1) Js s := by
        simpa using (hdn t s Js).add_const r₁
      have hd₀ := (hd_gb _ (hu_m s hs)).comp s hd_u hu_m
      have hd₁ := hasDerivWithinAt_char_int (c₀ := t + 2 * r₁) (c' := -1) (σ := -1)
        hr hS hSs hdS hs (fun _ _ ↦ ⟨le_rfl, hT₀.le⟩) hu_m
        (fun x hx τ hτ ↦ have h := uIcc_of_le (hu_m x hx).1 ▸ hτ
          ⟨by linarith [h.2], by linarith [h.1, (hu_m x hx).2, hT_half]⟩)
        (hasDerivWithinAt_const s Js 0) hd_u
      have hd₂ := hasDerivWithinAt_char_int (c₀ := -t) (c' := 1) (σ := 1)
        hr hS hSs hdS hs hu_m (fun _ _ ↦ ht)
        (fun x hx τ hτ ↦ have h := uIcc_of_le (by linarith [hx.1] : t - x + r₁ ≤ t) ▸ hτ
          ⟨by linarith [h.1], by linarith [h.2, (le_min_iff.mp hx.2).1]⟩)
        hd_u (hasDerivWithinAt_const s Js t)
      refine (((hd₀.sub hd₁).add hd₂).congr_of_mem (fun x hx ↦ by
        dsimp [plusTrace]; rw [max_eq_right (hu_m x hx).1, hif0 (hu_m x hx).1,
          integral_congr fun τ _ ↦ congrArg (S τ)
            (by ring : r₁ + (t - x + r₁) - τ = t + 2 * r₁ + -1 * x + -1 * τ),
          integral_congr fun τ _ ↦ congrArg (S τ)
            (by ring : x - t + τ = -t + 1 * x + 1 * τ)]) hs).congr_deriv ?_
      dsimp [plusDerivR]; rw [max_eq_right (hu_m s hs).1, hif1 (hu_m s hs).1,
        show t + 2 * r₁ + -1 * s + -1 * (t - s + r₁) = r₁ by ring,
        show -t + 1 * s + 1 * (t - s + r₁) = r₁ by ring,
        integral_congr fun τ _ ↦ congrArg (S_s τ)
          (by ring : t + 2 * r₁ + -1 * s + -1 * τ = r₁ + (t - s + r₁) - τ),
        integral_congr fun τ _ ↦ congrArg (S_s τ)
          (by ring : -t + 1 * s + 1 * τ = s - t + τ)]; ring
    · subst hsr
      have hs_m : ∀ x ∈ Icc (max r₁ (t + r₁)) r₂, x - t ∈ Icc r₁ r₂ :=
        fun x hx ↦ ⟨by linarith [(max_le_iff.mp hx.1).2], by linarith [hx.2, ht.1]⟩
      have hd₀ := (hd_g₀ _ (hs_m s hs)).comp s
        (by simpa using (hasDerivWithinAt_id s _).sub_const t) hs_m
      have hd₂ := hasDerivWithinAt_char_int (c₀ := -t) (c' := 1) (σ := 1)
        hr hS hSs hdS hs (fun _ _ ↦ ⟨le_rfl, hT₀.le⟩) (fun _ _ ↦ ht)
        (fun x hx τ hτ ↦ have h := uIcc_of_le ht.1 ▸ hτ
          ⟨by linarith [h.1, (max_le_iff.mp hx.1).2], by linarith [h.2, hx.2]⟩)
        (hasDerivWithinAt_const s _ 0) (hasDerivWithinAt_const s _ t)
      refine ((hd₀.add hd₂).congr_of_mem (fun x hx ↦ by
        dsimp [plusTrace]; have hux : t - x + r₁ ≤ 0 := by linarith [(max_le_iff.mp hx.1).2]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hux h, max_eq_left hux, integral_same, sub_zero]
        exact congrArg _ (integral_congr fun τ _ ↦ congrArg (S τ) (by ring))) hs).congr_deriv ?_
      have hus : t - s + r₁ ≤ 0 := by linarith [(max_le_iff.mp hs.1).2]
      dsimp [plusDerivR]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hus h, max_eq_left hus,
        integral_same, integral_congr fun τ _ ↦ congrArg (S_s τ)
          (by ring : -t + 1 * s + 1 * τ = s - t + τ)]; ring
  · intro t₀ ht₀ r hr_m
    refine hasDerivWithinAt_Icc_split (c := r - r₁) ht₀ (fun t ht htt ↦ ?_) (fun t ht htt ↦ ?_)
    · subst htt
      have ht_m : ∀ x ∈ Icc 0 (min T₀ (r - r₁)), r - x ∈ Icc r₁ r₂ :=
        fun x hx ↦ ⟨by linarith [(le_min_iff.mp hx.2).2], by linarith [hx.1, hr_m.2]⟩
      have hd₀ := (hd_g₀ _ (ht_m t ht)).comp t (hdn r t _) ht_m
      have hd₂ := hasDerivWithinAt_char_int (c₀ := r) (c' := -1) (σ := 1)
        hr hS hSs hdS ht (fun _ _ ↦ ⟨le_rfl, hT₀.le⟩) (fun x hx ↦ ⟨hx.1, (le_min_iff.mp hx.2).1⟩)
        (fun x hx τ hτ ↦ have h := uIcc_of_le hx.1 ▸ hτ
          ⟨by linarith [h.1, (le_min_iff.mp hx.2).2], by linarith [h.2, hr_m.2]⟩)
        (hasDerivWithinAt_const t _ 0) (hasDerivWithinAt_id t _)
      refine ((hd₀.add hd₂).congr_of_mem (fun x hx ↦ by
        dsimp [plusTrace]; have hux : x - r + r₁ ≤ 0 := by linarith [(le_min_iff.mp hx.2).2]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hux h, max_eq_left hux, integral_same, sub_zero]
        exact congrArg _ (integral_congr fun τ _ ↦ congrArg (S τ) (by ring))) ht).congr_deriv ?_
      have hut : t - r + r₁ ≤ 0 := by linarith [(le_min_iff.mp ht.2).2]
      dsimp [plusDerivR]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hut h, max_eq_left hut,
        integral_same, show r + -1 * t + 1 * t = r by ring,
        integral_congr fun τ _ ↦ congrArg (S_s τ)
          (by ring : r + -1 * t + 1 * τ = r - t + τ)]; ring
    · subst htt
      set Jt := Icc (max 0 (r - r₁)) T₀
      have hu_m : ∀ x ∈ Jt, x - r + r₁ ∈ Icc 0 T₀ :=
        fun x hx ↦ ⟨by linarith [(max_le_iff.mp hx.1).2], by linarith [hx.2, hr_m.1]⟩
      have hd_u : HasDerivWithinAt (fun x ↦ x - r + r₁) 1 Jt t := by
        simpa using ((hasDerivWithinAt_id t Jt).sub_const r).add_const r₁
      have hd₀ := (hd_gb _ (hu_m t ht)).comp t hd_u hu_m
      have hd₁ := hasDerivWithinAt_char_int (c₀ := 2 * r₁ - r) (c' := 1) (σ := -1)
        hr hS hSs hdS ht (fun _ _ ↦ ⟨le_rfl, hT₀.le⟩) hu_m
        (fun x hx τ hτ ↦ have h := uIcc_of_le (hu_m x hx).1 ▸ hτ
          ⟨by linarith [h.2], by linarith [h.1, (hu_m x hx).2, hT_half]⟩)
        (hasDerivWithinAt_const t Jt 0) hd_u
      have hd₂ := hasDerivWithinAt_char_int (c₀ := r) (c' := -1) (σ := 1)
        hr hS hSs hdS ht hu_m (fun x hx ↦ ⟨(max_le_iff.mp hx.1).1, hx.2⟩)
        (fun x hx τ hτ ↦ have h := uIcc_of_le (by linarith [hr_m.1] : x - r + r₁ ≤ x) ▸ hτ
          ⟨by linarith [h.1], by linarith [h.2, hr_m.2]⟩)
        hd_u (hasDerivWithinAt_id t Jt)
      refine (((hd₀.sub hd₁).add hd₂).congr_of_mem (fun x hx ↦ by
        dsimp [plusTrace]; rw [max_eq_right (hu_m x hx).1, hif0 (hu_m x hx).1,
          integral_congr fun τ _ ↦ congrArg (S τ)
            (by ring : r₁ + (x - r + r₁) - τ = 2 * r₁ - r + 1 * x + -1 * τ),
          integral_congr fun τ _ ↦ congrArg (S τ)
            (by ring : r - x + τ = r + -1 * x + 1 * τ)]) ht).congr_deriv ?_
      dsimp [plusDerivR]; rw [max_eq_right (hu_m t ht).1, hif1 (hu_m t ht).1,
        show r + -1 * t + 1 * t = r by ring,
        show 2 * r₁ - r + 1 * t + -1 * (t - r + r₁) = r₁ by ring,
        show r + -1 * t + 1 * (t - r + r₁) = r₁ by ring,
        integral_congr fun τ _ ↦ congrArg (S_s τ)
          (by ring : 2 * r₁ - r + 1 * t + -1 * τ = r₁ + (t - r + r₁) - τ),
        integral_congr fun τ _ ↦ congrArg (S_s τ)
          (by ring : r + -1 * t + 1 * τ = r - t + τ)]; ring

/-- Combined joint continuity and partial derivative package for `plusTrace` and `plusDerivR` on
$[0, T_0] \times [r_1, r_2]$. -/
theorem plusTrace_step_reg {r₁ r₂ T₀ : ℝ} (hr : r₁ < r₂) (hT₀ : 0 < T₀)
    (hT_half : T₀ ≤ (r₂ - r₁) / 2) {g₀ g_b : ℝ → ℝ} {S Ss : ℝ → ℝ → ℝ}
    (hg₀ : ContDiffOn ℝ 1 g₀ (Icc r₁ r₂)) (hgb : ContDiffOn ℝ 1 g_b (Icc 0 T₀))
    (hz : g₀ r₁ = g_b 0)
    (hcr : derivWithin g₀ (Icc r₁ r₂) r₁ = -derivWithin g_b (Icc 0 T₀) 0 + 2 * S 0 r₁)
    (hS : ContinuousOn (fun q : ℝ × ℝ ↦ S q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hSs : ContinuousOn (fun q : ℝ × ℝ ↦ Ss q.1 q.2) (Icc 0 T₀ ×ˢ Icc r₁ r₂))
    (hdS : ∀ τ ∈ Icc 0 T₀, ∀ s ∈ Icc r₁ r₂, HasDerivWithinAt (S τ) (Ss τ s) (Icc r₁ r₂) s) :
    let Q := Icc 0 T₀ ×ˢ Icc r₁ r₂
    let g₀' := derivWithin g₀ (Icc r₁ r₂); let g_b' := derivWithin g_b (Icc 0 T₀)
    ContinuousOn (fun q : ℝ × ℝ ↦ plusTrace r₁ g₀ g_b S q.1 q.2) Q ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ plusDerivR r₁ g₀' g_b' S Ss q.1 q.2) Q ∧
    (∀ t ∈ Icc 0 T₀, ∀ r ∈ Icc r₁ r₂,
      HasDerivWithinAt (plusTrace r₁ g₀ g_b S t) (plusDerivR r₁ g₀' g_b' S Ss t r)
        (Icc r₁ r₂) r ∧
      HasDerivWithinAt (fun τ ↦ plusTrace r₁ g₀ g_b S τ r)
        (S t r - plusDerivR r₁ g₀' g_b' S Ss t r) (Icc 0 T₀) t) := by
  intro Q g₀' g_b'
  obtain ⟨hg₀'_c, _⟩ := derivWithin_contDiffOn_Icc hr hg₀
  obtain ⟨hgb'_c, _⟩ := derivWithin_contDiffOn_Icc hT₀ hgb
  obtain ⟨hdr, hdt⟩ := hasDerivWithinAt_plusTrace hT₀ hr hT_half hg₀ hgb hz hS hSs hdS hcr
  refine ⟨(continuousOn_char_comb hr.le hT_half (-1)
      hg₀.continuousOn hgb.continuousOn hz hS).congr (fun _ _ ↦ by dsimp [plusTrace]; ring),
    (continuousOn_char_comb (h_b := fun v ↦ -g_b' v + 2 * S v r₁) hr.le hT_half 1 hg₀'_c
      (hgb'_c.neg.add (continuousOn_const.mul (hS.comp
        (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, le_rfl, hr.le⟩)))
      hcr hSs).congr (fun _ _ ↦ by dsimp [plusDerivR]; ring),
    fun t ht r hr_m ↦ ⟨hdr t ht r hr_m, hdt t ht r hr_m⟩⟩

end Papers.arxiv_2111_04583
