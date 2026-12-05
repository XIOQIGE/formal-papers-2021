module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_10537.CharacteristicNesting
public import Papers.arxiv_2104_10537.SolutionDefs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.LeftRight

/-!
# Forward Characteristic Curves: Definitions, Global Lipschitz Bound, and Slope Helpers

Defines forward characteristic curves `IsForwardCharCurve`, `IsForwardCharCurveOn`, and the
canonical selector `forwardCharCurve` (`arXiv:2104.10537v1`, Lemma ``), proves
unconditional global Lipschitz continuity of any nonnegative monotone-triangle curve on `(0, ∞)`,
and provides convex-combination and double-difference-quotient slope helpers reused by the ODE and
generalized-characteristic modules.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Forward Characteristic Curves and Canonical Selector -/

/-- A curve `X : ℝ → ℝ` is a forward characteristic curve from `(x₁, t₁)` on `[t₁, ∞)` if
`X t₁ = x₁`, `X t ≥ 0` for `t ≥ t₁`, and `t ↦ Δ(X t, t)` is monotone on `[t₁, ∞)`. -/
def IsForwardCharCurve (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x₁ t₁ : ℝ) (X : ℝ → ℝ) : Prop :=
  X t₁ = x₁ ∧ (∀ t ≥ t₁, 0 ≤ X t) ∧
    MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (X t) t) (Set.Ici t₁)

/-- Bounded-interval variant of `IsForwardCharCurve` on `[t₁, T]`. -/
def IsForwardCharCurveOn (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x₁ t₁ T : ℝ) (X : ℝ → ℝ) : Prop :=
  X t₁ = x₁ ∧ (∀ t ∈ Set.Icc t₁ T, 0 ≤ X t) ∧
    MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (X t) t) (Set.Icc t₁ T)

theorem isForwardCharCurve_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x₁ t₁ : ℝ) (X : ℝ → ℝ) :
    IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X ↔
      X t₁ = x₁ ∧ (∀ t ≥ t₁, 0 ≤ X t) ∧
        MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (X t) t) (Set.Ici t₁) := by rfl

theorem isForwardCharCurveOn_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x₁ t₁ T : ℝ) (X : ℝ → ℝ) :
    IsForwardCharCurveOn ρ₀ u₀ ρ_b u_b x₁ t₁ T X ↔
      X t₁ = x₁ ∧ (∀ t ∈ Set.Icc t₁ T, 0 ≤ X t) ∧
        MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (X t) t) (Set.Icc t₁ T) := by rfl

@[simp, grind =] theorem isForwardCharCurve_iff {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ : ℝ} {X : ℝ → ℝ} :
    IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X ↔
      X t₁ = x₁ ∧ (∀ t ≥ t₁, 0 ≤ X t) ∧
        MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (X t) t) (Set.Ici t₁) := by rfl

@[simp, grind =] theorem isForwardCharCurveOn_iff {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ T : ℝ}
    {X : ℝ → ℝ} : IsForwardCharCurveOn ρ₀ u₀ ρ_b u_b x₁ t₁ T X ↔
      X t₁ = x₁ ∧ (∀ t ∈ Set.Icc t₁ T, 0 ≤ X t) ∧
        MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (X t) t) (Set.Icc t₁ T) := by rfl

theorem IsForwardCharCurve.isForwardCharCurveOn {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ T : ℝ}
    {X : ℝ → ℝ} (hX : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X) :
    IsForwardCharCurveOn ρ₀ u₀ ρ_b u_b x₁ t₁ T X :=
  ⟨hX.1, fun t ht ↦ hX.2.1 t ht.1, hX.2.2.mono Set.Icc_subset_Ici_self⟩

theorem IsForwardCharCurve.eq_at {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ : ℝ} {X : ℝ → ℝ}
    (hX : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X) : X t₁ = x₁ := hX.1

theorem IsForwardCharCurve.nonneg {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ : ℝ} {X : ℝ → ℝ}
    (hX : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X) {t : ℝ} (ht : t₁ ≤ t) : 0 ≤ X t := hX.2.1 t ht

theorem IsForwardCharCurve.charTriangle_subset {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ : ℝ} {X : ℝ → ℝ}
    (hX : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X) {s t : ℝ} (hs : t₁ ≤ s) (hst : s ≤ t) :
    charTriangle ρ₀ u₀ ρ_b u_b (X s) s ⊆ charTriangle ρ₀ u₀ ρ_b u_b (X t) t :=
  hX.2.2 hs (hs.trans hst) hst

theorem IsForwardCharCurve.monotoneOn {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ : ℝ} {X : ℝ → ℝ}
    (hX : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X) :
    MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (X t) t) (Set.Ici t₁) := hX.2.2

theorem IsForwardCharCurve.mem_charTriangle {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ : ℝ} {X : ℝ → ℝ}
    (hX : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X) {s t : ℝ} (hs : t₁ ≤ s) (hst : s ≤ t) :
    (X s, s) ∈ charTriangle ρ₀ u₀ ρ_b u_b (X t) t :=
  hX.charTriangle_subset hs hst (self_mem_charTriangle ρ₀ u₀ ρ_b u_b (X s) s)

theorem IsForwardCharCurveOn.eq_at {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ T : ℝ} {X : ℝ → ℝ}
    (hX : IsForwardCharCurveOn ρ₀ u₀ ρ_b u_b x₁ t₁ T X) : X t₁ = x₁ := hX.1

theorem IsForwardCharCurveOn.nonneg {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ T : ℝ} {X : ℝ → ℝ}
    (hX : IsForwardCharCurveOn ρ₀ u₀ ρ_b u_b x₁ t₁ T X) {t : ℝ} (ht : t ∈ Set.Icc t₁ T) :
    0 ≤ X t := hX.2.1 t ht

theorem IsForwardCharCurveOn.charTriangle_subset {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ T : ℝ}
    {X : ℝ → ℝ} (hX : IsForwardCharCurveOn ρ₀ u₀ ρ_b u_b x₁ t₁ T X) {s t : ℝ}
    (hs : s ∈ Set.Icc t₁ T) (ht : t ∈ Set.Icc t₁ T) (hst : s ≤ t) :
    charTriangle ρ₀ u₀ ρ_b u_b (X s) s ⊆ charTriangle ρ₀ u₀ ρ_b u_b (X t) t := hX.2.2 hs ht hst

theorem IsForwardCharCurveOn.monotoneOn {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ T : ℝ} {X : ℝ → ℝ}
    (hX : IsForwardCharCurveOn ρ₀ u₀ ρ_b u_b x₁ t₁ T X) :
    MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (X t) t) (Set.Icc t₁ T) := hX.2.2

theorem IsForwardCharCurveOn.mem_charTriangle {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x₁ t₁ T : ℝ} {X : ℝ → ℝ}
    (hX : IsForwardCharCurveOn ρ₀ u₀ ρ_b u_b x₁ t₁ T X) {s t : ℝ}
    (hs : s ∈ Set.Icc t₁ T) (ht : t ∈ Set.Icc t₁ T) (hst : s ≤ t) :
    (X s, s) ∈ charTriangle ρ₀ u₀ ρ_b u_b (X t) t :=
  hX.charTriangle_subset hs ht hst (self_mem_charTriangle ρ₀ u₀ ρ_b u_b (X s) s)

/-- Canonical forward characteristic selector: `inf {z ≥ 0 | (x₁, t₁) ∈ Δ(z, t)}`. -/
noncomputable def forwardCharCurve (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x₁ t₁ t : ℝ) : ℝ :=
  sInf {z ∈ Set.Ici 0 | (x₁, t₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b z t}

theorem forwardCharCurve_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x₁ t₁ t : ℝ) :
    forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ t =
      sInf {z ∈ Set.Ici 0 | (x₁, t₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b z t} := by rfl

/-! ### 2. Convex-Combination, Filter, and Double-Slope Calculus Helpers -/

/-- Coordinates of a convex combination between `(y₀, 0)` and `(x₂, t₂)`. -/
theorem prod_combo_init {y₀ x₁ t₁ x₂ t₂ u v : ℝ} (huv : u + v = 1) (ht₂ : 0 < t₂)
    (hq : u • (y₀, (0 : ℝ)) + v • (x₂, t₂) = (x₁, t₁)) :
    x₁ = u * y₀ + v * x₂ ∧ t₁ = v * t₂ ∧ u = (t₂ - t₁) / t₂ ∧ x₂ - x₁ = u * (x₂ - y₀) := by
  have hx : x₁ = u * y₀ + v * x₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).1.symm
  have ht : t₁ = v * t₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).2.symm
  have hu : u = (t₂ - t₁) / t₂ := by
    have hv : v = t₁ / t₂ := eq_div_of_mul_eq ht₂.ne' ht.symm
    have : (t₂ - t₁) / t₂ = 1 - t₁ / t₂ := by field_simp [ht₂.ne']
    linarith
  have : x₂ = (u + v) * x₂ := by rw [huv, one_mul]
  exact ⟨hx, ht, hu, by linarith⟩

/-- Coordinates of a convex combination between `(x₂, t₂)` and `(0, τ₀)`. -/
theorem prod_combo_bdry {τ₀ x₁ t₁ x₂ t₂ u v : ℝ} (huv : u + v = 1)
    (hq : u • (x₂, t₂) + v • ((0 : ℝ), τ₀) = (x₁, t₁)) :
    x₁ = u * x₂ ∧ t₁ = u * t₂ + v * τ₀ ∧ x₂ - x₁ = v * x₂ ∧ t₂ - t₁ = v * (t₂ - τ₀) := by
  have hx : x₁ = u * x₂ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).1.symm
  have ht : t₁ = u * t₂ + v * τ₀ := by
    simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).2.symm
  have h1 : x₂ = (u + v) * x₂ := by rw [huv, one_mul]
  have h2 : t₂ = (u + v) * t₂ := by rw [huv, one_mul]
  exact ⟨hx, ht, by linarith, by linarith⟩

/-- A convex combination between `(y₀, 0)` and `(x₂, t₂)` (`t₂ > 0`) hitting `t = 0` has
`x₁ = y₀`. -/
theorem prod_combo_init_zero {y₀ x₁ x₂ t₂ u v : ℝ} (huv : u + v = 1) (ht₂ : 0 < t₂)
    (hq : u • (y₀, (0 : ℝ)) + v • (x₂, t₂) = (x₁, 0)) : x₁ = y₀ := by
  obtain ⟨hx, ht, _⟩ := prod_combo_init huv ht₂ hq
  have hv0 : v = 0 := mul_right_cancel₀ ht₂.ne' (by linarith)
  rw [show u = 1 by linarith, hv0, one_mul, zero_mul, add_zero] at hx; exact hx

/-- A convex combination between `(x₂, t₂)` (`x₂ > 0`) and `(0, τ₀)` hitting `x = 0` has
`t₁ = τ₀`. -/
theorem prod_combo_bdry_zero {τ₀ t₁ x₂ t₂ u v : ℝ} (huv : u + v = 1) (hx₂ : 0 < x₂)
    (hq : u • (x₂, t₂) + v • ((0 : ℝ), τ₀) = (0, t₁)) : t₁ = τ₀ := by
  obtain ⟨hx, ht, _⟩ := prod_combo_bdry huv hq
  have hu0 : u = 0 := mul_right_cancel₀ hx₂.ne' (by linarith)
  rw [hu0, show v = 1 by linarith, zero_mul, one_mul, zero_add] at ht; exact ht

/-- First coordinate projection along the ordered right pair filter at `(t, t)`. -/
theorem tendsto_fst_charPair (t : ℝ) :
    Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t)) (𝓝[>] t) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ hp ↦ hp.1)

/-- Second coordinate projection along the ordered right pair filter at `(t, t)`. -/
theorem tendsto_snd_charPair (t : ℝ) :
    Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t)) (𝓝[>] t) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ hp ↦ hp.1.trans hp.2)

/-- Pairs in the ordered right pair filter at `(t, t)` eventually satisfy
`t < p.1 < p.2 < t + δ`. -/
theorem eventually_charPair_lt {t δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t),
      t < p.1 ∧ p.1 < p.2 ∧ p.2 < t + δ :=
  (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (continuous_snd.continuousAt.eventually
    (gt_mem_nhds (by linarith))))).mono fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩

/-- Extract a right interval `(t, t + δ]` within `[t, T]` from an eventually-in-`𝓝[>] t`
predicate. -/
theorem exists_pos_forall_Ioc_of_nhdsGT {t T : ℝ} (htT : t < T) {P : ℝ → Prop}
    (hP : ∀ᶠ s in 𝓝[>] t, P s) : ∃ δ > 0, t + δ ≤ T ∧ ∀ s ∈ Set.Ioc t (t + δ), P s := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hP)
  refine ⟨min (δ₀ / 2) (T - t), lt_min (half_pos hδ₀) (sub_pos.mpr htT),
    by linarith [min_le_right (δ₀ / 2) (T - t)], fun s hs ↦ hball ?_ hs.1⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2, min_le_left (δ₀ / 2) (T - t)]

/-- Extract a closed right interval `[t, t + δ]` within `[t, T]` from a `𝓝[≥] t` predicate. -/
theorem exists_pos_forall_Icc_of_nhdsGE {t T : ℝ} (htT : t < T) {P : ℝ → Prop}
    (hP : ∀ᶠ s in 𝓝[≥] t, P s) : ∃ δ > 0, t + δ ≤ T ∧ ∀ s ∈ Set.Icc t (t + δ), P s := by
  obtain ⟨δ, hδ, hδT, hIoc⟩ := exists_pos_forall_Ioc_of_nhdsGT htT
    (hP.filter_mono (nhdsWithin_mono t Set.Ioi_subset_Ici_self))
  exact ⟨δ, hδ, hδT, fun s hs ↦ hs.1.eq_or_lt.elim
    (fun h ↦ h ▸ hP.self_of_nhdsWithin le_rfl) (fun h ↦ hIoc s ⟨h, hs.2⟩)⟩

/-- Right-differentiability at `t` from right-continuity and double difference-quotient limit. -/
theorem hasDerivWithinAt_Ici_of_tendsto_charPair {X : ℝ → ℝ} {t L : ℝ}
    (hcont : ContinuousWithinAt X (Set.Ici t) t)
    (hlim : Tendsto (fun p : ℝ × ℝ ↦ (X p.2 - X p.1) / (p.2 - p.1))
      (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t)) (𝓝 L)) :
    HasDerivWithinAt X L (Set.Ici t) t := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope]
  have hslope_lim : Tendsto (slope X t) (𝓝[>] t) (𝓝 L) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδ_lim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun t'' ht''_mem ht''_dist ↦ ?_⟩
    change t < t'' at ht''_mem
    have hquot := ((tendsto_const_nhds (x := X t'')).sub (hcont.tendsto.mono_left
      (nhdsWithin_mono t Set.Ioi_subset_Ici_self))).div ((tendsto_const_nhds (x := t'')).sub
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)) (sub_ne_zero.mpr ht''_mem.ne')
    have hc : Continuous fun y : ℝ ↦ dist y L := continuous_id.dist continuous_const
    have hdist_lim := hc.continuousAt.tendsto.comp hquot
    have hev : ∀ᶠ t' in 𝓝[>] t, dist ((X t'' - X t') / (t'' - t')) L ≤ ε / 2 := by
      filter_upwards [Ioo_mem_nhdsGT ht''_mem] with t' ht'
      have hdist_p : dist (t', t'') (t, t) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr ht'.1),
          abs_of_pos (sub_pos.mpr ht''_mem), max_eq_right (by linarith [ht'.2])]
        simpa [Real.dist_eq, abs_of_pos (sub_pos.mpr ht''_mem)] using ht''_dist
      exact (hδ_lim ⟨ht'.1, ht'.2⟩ hdist_p).le
    have hle := le_of_tendsto hdist_lim hev
    rw [slope_def_field]; simp only [id_eq] at hle; exact hle.trans_lt (half_lt_self hε)
  simpa [Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)] using hslope_lim

/-- Continuity of `f ↦ ∫ η in 0..f, g η` along nonnegative converging filters. -/
theorem tendsto_primitive_comp {ι : Type*} {F : Filter ι} {g : ℝ → ℝ}
    (hg : ∀ y ≥ 0, IntervalIntegrable g volume 0 y) {f : ι → ℝ} {L : ℝ}
    (hf : Tendsto f F (𝓝 L)) (hL : 0 ≤ L) (hf0 : ∀ᶠ i in F, 0 ≤ f i) :
    Tendsto (fun i ↦ ∫ η in (0 : ℝ)..f i, g η) F (𝓝 (∫ η in (0 : ℝ)..L, g η)) :=
  ((continuousOn_primitive_Ici hg) L hL).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hf hf0)

/-- Limit of integral quotients `(∫_{a i}^{b i} g₁) / (∫_{a i}^{b i} g₂)`. -/
theorem tendsto_integral_div_of_tendsto {ι : Type*} {F : Filter ι} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∀ y ≥ 0, IntervalIntegrable g₁ volume 0 y)
    (hg₂ : ∀ y ≥ 0, IntervalIntegrable g₂ volume 0 y)
    {a b : ι → ℝ} {La Lb : ℝ} (ha : Tendsto a F (𝓝 La)) (hb : Tendsto b F (𝓝 Lb))
    (hLa : 0 ≤ La) (hLb : 0 ≤ Lb) (ha0 : ∀ᶠ i in F, 0 ≤ a i) (hb0 : ∀ᶠ i in F, 0 ≤ b i)
    (hden : (∫ η in La..Lb, g₂ η) ≠ 0) :
    Tendsto (fun i ↦ (∫ η in a i..b i, g₁ η) / (∫ η in a i..b i, g₂ η)) F
      (𝓝 ((∫ η in La..Lb, g₁ η) / (∫ η in La..Lb, g₂ η))) := by
  have hnum := (tendsto_primitive_comp hg₁ hb hLb hb0).sub (tendsto_primitive_comp hg₁ ha hLa ha0)
  have hden_lim :=
    (tendsto_primitive_comp hg₂ hb hLb hb0).sub (tendsto_primitive_comp hg₂ ha hLa ha0)
  rw [intervalIntegral.integral_interval_sub_left (hg₁ Lb hLb) (hg₁ La hLa)] at hnum
  rw [intervalIntegral.integral_interval_sub_left (hg₂ Lb hLb) (hg₂ La hLa)] at hden_lim
  refine (hnum.div hden_lim hden).congr' ?_
  filter_upwards [ha0, hb0] with i hai hbi
  dsimp only [Pi.div_apply]
  rw [intervalIntegral.integral_interval_sub_left (hg₁ (b i) hbi) (hg₁ (a i) hai),
    intervalIntegral.integral_interval_sub_left (hg₂ (b i) hbi) (hg₂ (a i) hai)]

/-- Slope of the chord connecting `(x₁, t₁)` to `(x₂, t₂)` through `(y₀, 0)`. -/
theorem slope_init_combo {y₀ x₁ t₁ x₂ t₂ u v : ℝ} (huv : u + v = 1) (h12 : t₁ < t₂)
    (ht₂ : 0 < t₂) (hq : u • (y₀, (0 : ℝ)) + v • (x₂, t₂) = (x₁, t₁)) :
    (x₂ - x₁) / (t₂ - t₁) = (x₂ - y₀) / t₂ := by
  obtain ⟨_, _, hu_eq, hdiff⟩ := prod_combo_init huv ht₂ hq
  rw [hdiff, hu_eq]; field_simp [(sub_pos.mpr h12).ne', ht₂.ne']

/-- Slope of the chord connecting `(x₁, t₁)` to `(x₂, t₂)` through `(0, τ₀)`. -/
theorem slope_bdry_combo {τ₀ x₁ t₁ x₂ t₂ u v : ℝ} (hv : 0 ≤ v) (huv : u + v = 1)
    (h12 : t₁ < t₂) (hτt : τ₀ < t₂) (hq : u • (x₂, t₂) + v • ((0 : ℝ), τ₀) = (x₁, t₁)) :
    (x₂ - x₁) / (t₂ - t₁) = x₂ / (t₂ - τ₀) := by
  obtain ⟨_, ht1_eq, hdx, hdt⟩ := prod_combo_bdry huv hq
  have hv_pos : 0 < v := hv.lt_of_ne' fun hv0 ↦ by
    have hu1 : u = 1 := by linarith
    rw [hv0, hu1, one_mul, zero_mul, add_zero] at ht1_eq; linarith
  rw [hdx, hdt]; field_simp [hv_pos.ne', (sub_pos.mpr hτt).ne']

/-! ### 3. Global Lipschitz Continuity of Monotone-Triangle Curves -/

section CurvesLipschitz

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

/-- Two nonnegative spatial points at the same positive time `t` whose characteristic triangles
contain one another must coincide. -/
theorem eq_of_mem_charTriangle_same_time {x₁ x₂ t : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (ht : 0 < t) (hmem : (x₁, t) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₂ t) : x₁ = x₂ := by
  by_contra hne
  have hsb (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :=
    subsingleton_and_boundary_of_charTriangle_inter_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (x₁ := a) (x₂ := b) ht ha hab
  have hx₁0 : x₁ = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ((hsb _ _ hx₁ hlt).2 _ ⟨self_mem_charTriangle _ _ _ _ _ _, hmem⟩).resolve_right ht.ne'
    · exact ((hsb _ _ hx₂ hgt).2 _ ⟨hmem, self_mem_charTriangle _ _ _ _ _ _⟩).resolve_right ht.ne'
  subst hx₁0; have hx₂_pos : 0 < x₂ := hx₂.lt_of_ne hne
  have hi {y₀ u v : ℝ} (huv : u + v = 1) (hq : u • (y₀, (0 : ℝ)) + v • (x₂, t) = ((0 : ℝ), t)) :
      False := by
    obtain ⟨hx_eq, ht_eq, _⟩ := prod_combo_init huv ht hq
    have hv1 : v = 1 := mul_right_cancel₀ ht.ne' (by linarith)
    rw [show u = 0 by linarith, hv1, zero_mul, one_mul, zero_add] at hx_eq; linarith
  have hτlt := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂_pos ht
  rcases lt_trichotomy (initPotential ρ₀ u₀ x₂ t) (bdryPotential ρ_b u_b x₂ t) with
    hF | hFeq | hG
  · obtain ⟨_, _, _, _, _, _, huv, hq⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hx₂_pos.ne' hF).mp hmem; exact hi huv hq
  · rcases (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd hx₂ ht hFeq).mp hmem with
      ⟨_, _, _, _, _, _, huv, hq⟩ | ⟨_, hτ₀, _, _, _, _, huv, hq⟩
    · exact hi huv hq
    · linarith [hτ₀.2, prod_combo_bdry_zero huv hx₂_pos hq]
  · obtain ⟨_, hτ₀, _, _, _, _, huv, hq⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd hx₂ hG).mp hmem
    linarith [hτ₀.2, prod_combo_bdry_zero huv hx₂_pos hq]

/-- At `t₁ > 0` with `x₁ ≥ 0`, `forwardCharCurve` returns `x₁`. -/
theorem forwardCharCurve_self {x₁ t₁ : ℝ} (hx₁ : 0 ≤ x₁) (ht₁ : 0 < t₁) :
    forwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ t₁ = x₁ := by
  have heq : {z ∈ Set.Ici 0 | (x₁, t₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b z t₁} = {x₁} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_Ici, Set.mem_singleton_iff]
    refine ⟨fun ⟨hz, hmem⟩ ↦ (eq_of_mem_charTriangle_same_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hz ht₁ hmem).symm,
      fun hzx ↦ by rw [hzx]; exact ⟨hx₁, self_mem_charTriangle ρ₀ u₀ ρ_b u_b x₁ t₁⟩⟩
  rw [forwardCharCurve_def, heq, csInf_singleton]

/-- Whenever `(x₁, t₁) ∈ Δ(x₂, t₂)` with `0 ≤ x₁, x₂` and `0 < t₁ ≤ t₂`, `|x₂ - x₁|` is bounded
by `max M₀ M_b * (t₂ - t₁)`. -/
theorem abs_sub_le_max_mul_sub_of_mem_charTriangle {M₀ M_b x₁ t₁ x₂ t₂ : ℝ}
    (hM₀ : 0 ≤ M₀) (hM_b : 0 < M_b) (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ M₀)
    (hub_le : ∀ η ≥ 0, u_b η ≤ M_b) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (ht₁ : 0 < t₁) (htt : t₁ ≤ t₂)
    (hmem : (x₁, t₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b x₂ t₂) :
    |x₂ - x₁| ≤ max M₀ M_b * (t₂ - t₁) := by
  rcases htt.eq_or_lt with rfl | hlt
  · obtain rfl := eq_of_mem_charTriangle_same_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hx₂ ht₁ hmem; simp
  have ht₂ : 0 < t₂ := ht₁.trans hlt; set M := max M₀ M_b
  have hM₀_le : M₀ ≤ M := le_max_left _ _; have hMb_le : M_b ≤ M := le_max_right _ _
  have hM_nn : 0 ≤ M := hM₀.trans hM₀_le
  have hinit_step {y₀ u v : ℝ} (hu : 0 ≤ u) (huv : u + v = 1)
      (hq : u • (y₀, (0 : ℝ)) + v • (x₂, t₂) = (x₁, t₁)) (hy : |x₂ - y₀| ≤ M * t₂) :
      |x₂ - x₁| ≤ M * (t₂ - t₁) := by
    obtain ⟨_, _, hu_eq, hdiff⟩ := prod_combo_init huv ht₂ hq
    rw [hdiff, abs_mul, abs_of_nonneg hu, hu_eq]
    calc ((t₂ - t₁) / t₂) * |x₂ - y₀| ≤ ((t₂ - t₁) / t₂) * (M * t₂) :=
          mul_le_mul_of_nonneg_left hy (div_nonneg (sub_nonneg.mpr hlt.le) ht₂.le)
      _ = M * (t₂ - t₁) := by field_simp [ht₂.ne']
  have hx₂_Mt :
      bdryPotential ρ_b u_b x₂ t₂ ≤ initPotential ρ₀ u₀ x₂ t₂ → x₂ ≤ M * t₂ := fun hGF ↦ by
    rcases (bdryPotential_nonpos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        hx₂ t₂).eq_or_lt with hG0 | hG_neg
    · have hF0 : initPotential ρ₀ u₀ x₂ t₂ = 0 := le_antisymm
        (initPotential_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂) (hG0 ▸ hGF)
      exact (space_le_mul_of_initPotential_eq_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        ht₂.le hu₀_bound hF0).trans (by nlinarith)
    · have hlt_x : x₂ < t₂ * M_b := by
        by_contra! hge
        linarith [(bdryPotential_eq_zero_of_large_x hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
          hub_bdd hM_b hub_le ht₂.le hge).1]
      nlinarith
  have hbdry_step {τ₀ u v : ℝ} (hτ_le : τ₀ ≤ tauMax ρ_b u_b x₂ t₂) (hv : 0 ≤ v) (huv : u + v = 1)
      (hq : u • (x₂, t₂) + v • ((0 : ℝ), τ₀) = (x₁, t₁))
      (hGF : bdryPotential ρ_b u_b x₂ t₂ ≤ initPotential ρ₀ u₀ x₂ t₂) :
      |x₂ - x₁| ≤ M * (t₂ - t₁) := by
    obtain ⟨_, _, hdiff_x, hdiff_t⟩ := prod_combo_bdry huv hq
    have hx₂_bd : x₂ ≤ M * (t₂ - tauMax ρ_b u_b x₂ t₂) := by
      rcases (tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          hx₂ t₂).eq_or_lt with hτ0 | hτ_pos
      · rw [← hτ0, sub_zero]; exact hx₂_Mt hGF
      · have hτ_le_div : tauMax ρ_b u_b x₂ t₂ ≤ t₂ - x₂ / M_b := by
          by_contra! hgt
          have h1 := bdryPotentialFun_max_sub_div_lt hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
            hub_bdd hM_b hub_le hx₂ (max_lt hτ_pos hgt)
          have h2 :=
            bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ t₂
          have h3 := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂
            (le_max_left 0 (t₂ - x₂ / M_b)) t₂
          linarith
        have hx_le_Mb : x₂ ≤ M_b * (t₂ - tauMax ρ_b u_b x₂ t₂) := by
          have := (div_le_iff₀ hM_b).mp (by linarith : x₂ / M_b ≤ t₂ - tauMax ρ_b u_b x₂ t₂)
          linarith
        exact hx_le_Mb.trans (mul_le_mul_of_nonneg_right hMb_le (sub_nonneg.mpr
          (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ ht₂.le)))
    have hx₂_bd' : x₂ ≤ M * (t₂ - τ₀) :=
      hx₂_bd.trans (mul_le_mul_of_nonneg_left (by linarith) hM_nn)
    rw [hdiff_x, abs_of_nonneg (mul_nonneg hv hx₂), hdiff_t]
    nlinarith [mul_le_mul_of_nonneg_left hx₂_bd' hv]
  have hymax_sub := initArgmin_subset_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hu₀_bound
    x₂ t₂ (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂)
  rw [abs_of_pos ht₂, max_eq_right (by positivity)] at hymax_sub
  rcases lt_trichotomy (initPotential ρ₀ u₀ x₂ t₂) (bdryPotential ρ_b u_b x₂ t₂) with
    hF | hFeq | hG
  · rcases hx₂.eq_or_lt with rfl | hx₂_pos
    · obtain ⟨y₀, hy₀, u, v, hu, _, huv, hq⟩ := (mem_charTriangle_zero_of_init_lt_iff hρ₀_meas
        hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hF).mp hmem
      refine hinit_step hu huv hq ?_
      rw [zero_sub, abs_neg, abs_of_nonneg hy₀.1]
      exact hy₀.2.trans (hymax_sub.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hM₀_le ht₂.le]))
    · obtain ⟨y₀, hy₀, u, v, hu, _, huv, hq⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas
        hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx₂_pos.ne' hF).mp hmem
      have hb {y : ℝ} (hy : y ∈ initArgmin ρ₀ u₀ x₂ t₂) := abs_sub_div_le_of_mem_initArgmin
        hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hM₀ hx₂ ht₂ hu₀_bound hy
      have hb_min := hb (yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂)
      have hb_max := hb (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x₂ t₂)
      rw [abs_div, abs_of_pos ht₂, div_le_iff₀ ht₂, abs_le] at hb_min hb_max
      refine hinit_step hu huv hq (abs_le.mpr ⟨?_, ?_⟩) <;>
        linarith [hb_max.1, hb_min.2, hy₀.1, hy₀.2, mul_le_mul_of_nonneg_right hM₀_le ht₂.le]
  · rcases (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd hx₂ ht₂ hFeq).mp hmem with
      ⟨y₀, hy₀, u, v, hu, _, huv, hq⟩ | ⟨τ₀, hτ₀, u, v, _, hv, huv, hq⟩
    · refine hinit_step hu huv hq (abs_le.mpr ⟨?_, ?_⟩)
      · linarith [hy₀.2, hymax_sub.2, mul_le_mul_of_nonneg_right hM₀_le ht₂.le]
      · linarith [hy₀.1, hx₂_Mt hFeq.symm.le]
    · exact hbdry_step hτ₀.2 hv huv hq hFeq.symm.le
  · obtain ⟨τ₀, hτ₀, u, v, _, hv, huv, hq⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd hx₂ hG).mp hmem
    exact hbdry_step hτ₀.2 hv huv hq hG.le

/-- Any nonnegative curve `X` on `s ⊆ (0, ∞)` with monotone characteristic triangles is globally
`max M₀ M_b`-Lipschitz on `s`. -/
theorem lipschitzOnWith_of_monotoneOn_charTriangle {X : ℝ → ℝ} {s : Set ℝ}
    (hs_pos : s ⊆ Set.Ioi 0) (hX_nn : ∀ t ∈ s, 0 ≤ X t)
    (hmono : MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (X t) t) s)
    {M₀ M_b : ℝ} (hM₀ : 0 ≤ M₀) (hM_b : 0 < M_b)
    (hu₀_bound : ∀ η ≥ 0, |u₀ η| ≤ M₀) (hub_le : ∀ η ≥ 0, u_b η ≤ M_b) :
    LipschitzOnWith (Real.toNNReal (max M₀ M_b)) X s := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro s₁ hs₁ s₂ hs₂
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_of_le_left hM₀)]
  have hbd {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :=
    abs_sub_le_max_mul_sub_of_mem_charTriangle hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
      hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hM₀ hM_b hu₀_bound hub_le (hX_nn a ha)
      (hX_nn b hb) (hs_pos ha) hab (hmono ha hb hab (self_mem_charTriangle ρ₀ u₀ ρ_b u_b (X a) a))
  rcases le_total s₁ s₂ with hle | hge
  · rw [abs_sub_comm (X s₁) (X s₂), abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hbd hs₁ hs₂ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)]; exact hbd hs₂ hs₁ hge

theorem exists_lipschitzOnWith_of_monotoneOn_charTriangle {X : ℝ → ℝ} {s : Set ℝ}
    (hs_pos : s ⊆ Set.Ioi 0) (hX_nn : ∀ t ∈ s, 0 ≤ X t)
    (hmono : MonotoneOn (fun t ↦ charTriangle ρ₀ u₀ ρ_b u_b (X t) t) s) :
    ∃ K : ℝ≥0, LipschitzOnWith K X s := by
  obtain ⟨M₀, hM₀, hu₀_bound⟩ := exists_abs_u₀_le hu₀_bdd
  obtain ⟨M_b, hM_b, hub_le⟩ := exists_pos_ub_le hub_bdd
  exact ⟨_, lipschitzOnWith_of_monotoneOn_charTriangle hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hs_pos hX_nn hmono hM₀ hM_b hu₀_bound hub_le⟩

theorem IsForwardCharCurve.exists_lipschitzOnWith {x₁ t₁ : ℝ} {X : ℝ → ℝ} (ht₁ : 0 < t₁)
    (hX : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X) :
    ∃ K : ℝ≥0, LipschitzOnWith K X (Set.Ici t₁) :=
  exists_lipschitzOnWith_of_monotoneOn_charTriangle hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    (fun _ ht ↦ ht₁.trans_le ht) (fun _ ht ↦ hX.nonneg ht) hX.2.2

theorem IsForwardCharCurve.continuousOn {x₁ t₁ : ℝ} {X : ℝ → ℝ} (ht₁ : 0 < t₁)
    (hX : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X) : ContinuousOn X (Set.Ici t₁) :=
  (hX.exists_lipschitzOnWith hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht₁).choose_spec.continuousOn

end CurvesLipschitz

end Papers.arxiv_2104_10537
