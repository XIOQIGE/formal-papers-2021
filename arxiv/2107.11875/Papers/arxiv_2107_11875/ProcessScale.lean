module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Chargaziya, Alexei Daletskii,
   "Stochastic differential equations in a scale of Hilbert spaces 2. Global solutions",
   arXiv:2107.11875, https://arxiv.org/abs/2107.11875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.NormedSpace.BanachScale
public import PaperLib.Probability.VariationalSPDE.CylindricalBdgLp
public import PaperLib.Probability.VariationalSPDE.CylindricalExistence
public import Papers.arxiv_2107_11875.Series

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Banach Scales and Process Scales $\mathfrak{Z}_T^p$

This file formalizes Section 2 of `arXiv:2107.11875v2`:
- Scale union $\overline{B}$ and scale intersection $\underline{B}$ (`ScaleUnion`,
  `ScaleIntersection`), together with Remark 4 (both the counterexample showing
  that $\mathcal{GL}_q$ alone does not imply linear growth without a zero-value bound and the sharp
  repair), Remark 5 (uniform Lipschitz maps belong to $\mathcal{GL}_q$), and Remark 6
  (reparametrization of decreasing Banach scales).
- The process scale $\mathfrak{Z}_T^p$ of strongly progressive $L^p$-bounded processes on $[0, T]$
  (`IsInProcessSpace`, `processNorm`), its seminorm/triangle/embedding properties, and its
  completeness (`exists_tendsto_processNorm_of_cauchy`).

## Main declarations

- `Papers.arxiv_2107_11875.ScaleUnion`, `Papers.arxiv_2107_11875.ScaleIntersection`.
- `Papers.arxiv_2107_11875.remark_remBound_counterexample`,
  `Papers.arxiv_2107_11875.remark_remBound_repair_of_zero_bound`,
  `Papers.arxiv_2107_11875.remark_remBound_repair_of_uniform_zero_bound`,
  `Papers.arxiv_2107_11875.remark_uniform_lipschitz_gl`,
  `Papers.arxiv_2107_11875.remark_decreasing_scale_reparam`.
- `Papers.arxiv_2107_11875.IsInProcessSpace`, `Papers.arxiv_2107_11875.processNorm`,
  `Papers.arxiv_2107_11875.processNorm_nonneg`,
  `Papers.arxiv_2107_11875.rpow_integral_norm_rpow_le_processNorm`,
  `Papers.arxiv_2107_11875.integral_norm_rpow_le_processNorm_rpow`,
  `Papers.arxiv_2107_11875.processNorm_le_of_forall_integral_le`,
  `Papers.arxiv_2107_11875.IsInProcessSpace.add`, `Papers.arxiv_2107_11875.processNorm_add_le`,
  `Papers.arxiv_2107_11875.IsInProcessSpace.sub`, `Papers.arxiv_2107_11875.processNorm_sub_le`,
  `Papers.arxiv_2107_11875.IsInProcessSpace.smul`, `Papers.arxiv_2107_11875.processNorm_smul`,
  `Papers.arxiv_2107_11875.processNorm_sub_eq_zero_iff`,
  `Papers.arxiv_2107_11875.embedProcess`, `Papers.arxiv_2107_11875.IsInProcessSpace.embed`,
  `Papers.arxiv_2107_11875.processNorm_embed_le`,
  `Papers.arxiv_2107_11875.exists_tendsto_processNorm_of_cauchy`.

## Source correspondence

- Section 2: `ScaleUnion`, `ScaleIntersection`, Remark 4
  (`remark_remBound_counterexample`, `remark_remBound_repair_of_zero_bound`,
  `remark_remBound_repair_of_uniform_zero_bound`), Remark 5 (`remark_uniform_lipschitz_gl`),
  Remark 6 (`remark_decreasing_scale_reparam`), `IsInProcessSpace`,
  `processNorm`, and `exists_tendsto_processNorm_of_cauchy`.

## Formalization notes

- Remark 4 (Section 2) claims that setting `v = 0` in the generalized
  Lipschitz bound `‖f(u) - f(v)‖_{B_β} ≤ L |β - α|^{-1/q} ‖u - v‖_{B_α}` yields
  `‖f(u)‖_{B_β} ≤ K |β - α|^{-1/q} (1 + ‖u‖_{B_α})` without any hypothesis on `f(0)`.
  `remark_remBound_counterexample` exhibits a counterexample on an exponentially weighted `ℓ²`
  Hilbert scale, while `remark_remBound_repair_of_zero_bound` and
  `remark_remBound_repair_of_uniform_zero_bound` formalize the sharp repairs.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2107_11875

/-! ### Section 2: Scale Unions, Intersections, and Scale Remarks -/

section ScaleRemarks

variable {a b : ℝ}

/-- The scale union $\overline{B} = \bigcup_{\alpha \in [a, b)} B_\alpha$ of a Banach scale on
`[a, b]`. -/
abbrev ScaleUnion (B : NormedSpace.BanachScale a b) : Type _ :=
  Σ α : Set.Ico a b, B.space ⟨α.1, ⟨α.2.1, α.2.2.le⟩⟩

/-- The scale intersection $\underline{B} = \bigcap_{\alpha \in (a, b]} B_\alpha$ realized as
scale-compatible families `u : ∀ α ∈ [a, b], a < α → B.space α`. -/
abbrev ScaleIntersection (B : NormedSpace.BanachScale a b) : Type _ :=
  { u : ∀ α : Set.Icc a b, a < α → B.space α //
      ∀ {α β : Set.Icc a b} (hα : a < α) (hβ : a < β) (hαβ : α ≤ β),
        B.embed hαβ (u α hα) = u β hβ }

/-- Counterexample showing that generalized Lipschitz membership alone does not imply linear growth:
there exist a Banach scale `B` on `[0, 1]` and a scale-compatible map `f` in
`IsGeneralizedLipschitz B B 3 f` such that for every `K : ℝ` there exist `α < β` and
`u : B.space α` with `(K / (β - α)^(1/3)) * (1 + ‖u‖) < ‖f h u‖`. -/
theorem remark_remBound_counterexample.{u} :
    ∃ (B : NormedSpace.BanachScale.{u} 0 1)
      (f : ∀ {α β : Set.Icc (0 : ℝ) 1}, α < β → B.space α → B.space β),
      NormedSpace.IsGeneralizedLipschitz B B 3 f ∧
        ∀ K : ℝ, ∃ (α β : Set.Icc (0 : ℝ) 1) (h : α < β) (u : B.space α),
          (K / ((β : ℝ) - (α : ℝ)) ^ (1 / 3 : ℝ)) * (1 + ‖u‖) < ‖f h u‖ :=
  NormedSpace.exists_isGeneralizedLipschitz_not_linear_growth.{u}

/-- Linear growth repair under a singular zero-value bound: if `‖f h 0‖ ≤ M / (β - α)^(1/q)`
for some `M ≥ 0` and all `α < β`, then linear growth holds with `K = max L M > 0`. -/
theorem remark_remBound_repair_of_zero_bound {B₁ B₂ : NormedSpace.BanachScale a b} {q L : ℝ}
    {f : ∀ {α β : Set.Icc a b}, α < β → B₁.space α → B₂.space β}
    (hf : NormedSpace.HasGeneralizedLipschitzConst B₁ B₂ q L f)
    (h0 : ∃ M ≥ 0, ∀ {α β : Set.Icc a b} (h : α < β),
      ‖f h 0‖ ≤ M / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) :
    ∃ K > 0, ∀ {α β : Set.Icc a b} (h : α < β) (u : B₁.space α),
      ‖f h u‖ ≤ (K / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * (1 + ‖u‖) :=
  hf.linear_growth_of_zero_bound h0

/-- Linear growth repair under a uniform zero-value bound: if `‖f h 0‖ ≤ C` uniformly for all
`α < β`, then linear growth holds for some `K > 0`. -/
theorem remark_remBound_repair_of_uniform_zero_bound {B₁ B₂ : NormedSpace.BanachScale a b} {q L : ℝ}
    {f : ∀ {α β : Set.Icc a b}, α < β → B₁.space α → B₂.space β}
    (hf : NormedSpace.HasGeneralizedLipschitzConst B₁ B₂ q L f)
    (h0 : ∃ C ≥ 0, ∀ {α β : Set.Icc a b} (h : α < β), ‖f h 0‖ ≤ C) :
    ∃ K > 0, ∀ {α β : Set.Icc a b} (h : α < β) (u : B₁.space α),
      ‖f h u‖ ≤ (K / ((β : ℝ) - (α : ℝ)) ^ (1 / q)) * (1 + ‖u‖) :=
  hf.linear_growth_of_uniform_zero_bound h0

/-- A levelwise family `φ` that commutes with scale embeddings and is uniformly `M`-Lipschitz
(`M > 0`) on each `B.space α` belongs to `HasGeneralizedLipschitzConst B B q ((b - a)^(1/q) * M)`.
-/
theorem remark_uniform_lipschitz_gl {q M : ℝ} (hab : a < b) (hq : 0 < q) (hM : 0 < M)
    (B : NormedSpace.BanachScale a b) (φ : ∀ α : Set.Icc a b, B.space α → B.space α)
    (hcompat : ∀ {α β : Set.Icc a b} (h : α ≤ β) (u : B.space α),
      B.embed h (φ α u) = φ β (B.embed h u))
    (hlip : ∀ α : Set.Icc a b, ∀ u v : B.space α, ‖φ α u - φ α v‖ ≤ M * ‖u - v‖) :
    NormedSpace.HasGeneralizedLipschitzConst B B q ((b - a) ^ (1 / q) * M)
      (fun {α β} (h : α < β) u ↦ B.embed h.le (φ α u)) :=
  NormedSpace.isGeneralizedLipschitz_of_uniform_lipschitz hab hq hM B φ hcompat hlip

/-- Reparametrizing a decreasing Banach scale `D` on `[a, b]` by `α ↦ a + b - α` produces an
increasing `NormedSpace.BanachScale a b`. -/
def remark_decreasing_scale_reparam (D : NormedSpace.DecreasingBanachScale a b) :
    NormedSpace.BanachScale a b :=
  D.toBanachScale

end ScaleRemarks

/-! ### Section 2.3: The Process Scale $\mathfrak{Z}_T^p$ -/

section ProcessScale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Membership of a stochastic process `u : ℝ≥0 → Ω → E` in the process space $Z_{\alpha, T}^p$:
`u` is strongly progressive on `[0, T]`, `u t ∈ L^p(P; E)` for every `t ≤ T`, and
`t ↦ (E[‖u t‖^p])^(1/p)` is bounded above on `[0, T]`. -/
def IsInProcessSpace (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (p : ℝ)
    (E : Type*) [NormedAddCommGroup E]
    (u : ℝ≥0 → Ω → E) : Prop :=
  IsStronglyProgressiveOn ℱ T u ∧
    (∀ t ≤ T, MemLp (u t) (ENNReal.ofReal p) P) ∧
    BddAbove ((fun t : ℝ≥0 ↦ (∫ ω, ‖u t ω‖ ^ p ∂P) ^ (1 / p)) '' Set.Iic T)

variable {E : Type*} [NormedAddCommGroup E]

/-- Unfolding lemma for `IsInProcessSpace`. -/
theorem isInProcessSpace_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (p : ℝ)
    (u : ℝ≥0 → Ω → E) :
    IsInProcessSpace ℱ P T p E u =
      (IsStronglyProgressiveOn ℱ T u ∧
        (∀ t ≤ T, MemLp (u t) (ENNReal.ofReal p) P) ∧
        BddAbove ((fun t : ℝ≥0 ↦ (∫ ω, ‖u t ω‖ ^ p ∂P) ^ (1 / p)) '' Set.Iic T)) := by
  unfold IsInProcessSpace
  rfl

/-- The norm `‖u‖_{Z_{α, T}^p} = sup_{t ∈ [0, T]} (E[‖u(t)‖^p])^(1/p)`. -/
noncomputable def processNorm (P : Measure Ω) (T : ℝ≥0) (p : ℝ) (u : ℝ≥0 → Ω → E) : ℝ :=
  sSup ((fun t : ℝ≥0 ↦ (∫ ω, ‖u t ω‖ ^ p ∂P) ^ (1 / p)) '' Set.Iic T)

/-- Unfolding lemma for `processNorm`. -/
theorem processNorm_def (P : Measure Ω) (T : ℝ≥0) (p : ℝ) (u : ℝ≥0 → Ω → E) :
    processNorm P T p u =
      sSup ((fun t : ℝ≥0 ↦ (∫ ω, ‖u t ω‖ ^ p ∂P) ^ (1 / p)) '' Set.Iic T) := by
  unfold processNorm
  rfl

theorem processNorm_nonneg (P : Measure Ω) (T : ℝ≥0) (p : ℝ) (u : ℝ≥0 → Ω → E) :
    0 ≤ processNorm P T p u := by
  rw [processNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ Real.rpow_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _

theorem rpow_integral_norm_rpow_le_processNorm {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {p : ℝ} {u : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p E u) {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, ‖u t ω‖ ^ p ∂P) ^ (1 / p) ≤ processNorm P T p u := by
  rw [processNorm_def]
  exact le_csSup hu.2.2 ⟨t, ht, rfl⟩

theorem integral_norm_rpow_le_processNorm_rpow {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {p : ℝ} (hp : 0 < p) {u : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p E u) {t : ℝ≥0}
    (ht : t ≤ T) :
    ∫ ω, ‖u t ω‖ ^ p ∂P ≤ processNorm P T p u ^ p := by
  have hint_nn : 0 ≤ ∫ ω, ‖u t ω‖ ^ p ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have h1 := rpow_integral_norm_rpow_le_processNorm hu ht
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn _) h1 hp.le
  rwa [← Real.rpow_mul hint_nn, one_div_mul_cancel hp.ne', Real.rpow_one] at h2

theorem processNorm_le_of_forall_integral_le (P : Measure Ω) (T : ℝ≥0) {p R : ℝ} (hp : 0 < p)
    (hR : 0 ≤ R) {u : ℝ≥0 → Ω → E} (hu : ∀ t ≤ T, ∫ ω, ‖u t ω‖ ^ p ∂P ≤ R ^ p) :
    processNorm P T p u ≤ R := by
  rw [processNorm_def]
  refine csSup_le ((Set.nonempty_Iic (a := T)).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hint_nn : 0 ≤ ∫ ω, ‖u t ω‖ ^ p ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have h1 := Real.rpow_le_rpow hint_nn (hu t ht) (one_div_nonneg.mpr hp.le)
  rwa [← Real.rpow_mul hR, mul_one_div_cancel hp.ne', Real.rpow_one] at h1

private lemma eLpNorm_toReal_eq_rpow_integral {P : Measure Ω} {p : ℝ} (hp : 0 < p)
    {f : Ω → E} (hf : MemLp f (ENNReal.ofReal p) P) :
    (eLpNorm f (ENNReal.ofReal p) P).toReal = (∫ ω, ‖f ω‖ ^ p ∂P) ^ (1 / p) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ p) P := by
    have h := hf.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp.le] using h
  have hcongr : (∫⁻ ω, ‖f ω‖ₑ ^ p ∂P) = ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ p) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]

theorem IsInProcessSpace.zero (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) {p : ℝ}
    (hp : 0 < p) :
    IsInProcessSpace ℱ P T p E (0 : ℝ≥0 → Ω → E) := by
  refine ⟨isStronglyProgressiveOn_const ℱ T 0, fun _ _ ↦ MemLp.zero, ⟨0, ?_⟩⟩
  rintro _ ⟨_, _, rfl⟩
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

theorem processNorm_zero (P : Measure Ω) (T : ℝ≥0) {p : ℝ} (hp : 0 < p) :
    processNorm P T p (0 : ℝ≥0 → Ω → E) = 0 := by
  refine le_antisymm ?_ (processNorm_nonneg P T p 0)
  rw [processNorm_def]
  refine csSup_le ((Set.nonempty_Iic (a := T)).image _) ?_
  rintro _ ⟨_, _, rfl⟩
  simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

theorem IsInProcessSpace.const {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) {p : ℝ} (hp : 0 < p) (x : E) :
    IsInProcessSpace ℱ P T p E (fun _ _ ↦ x) := by
  refine ⟨isStronglyProgressiveOn_const ℱ T x, fun _ _ ↦ memLp_const x, ⟨‖x‖, ?_⟩⟩
  rintro _ ⟨_, _, rfl⟩
  dsimp only
  rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul (norm_nonneg x),
    mul_one_div_cancel hp.ne', Real.rpow_one]

theorem IsInProcessSpace.add {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ}
    (hp : 1 ≤ p) {u v : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p E u)
    (hv : IsInProcessSpace ℱ P T p E v) :
    IsInProcessSpace ℱ P T p E (fun t ω ↦ u t ω + v t ω) := by
  have hp0 : 0 < p := by linarith
  refine ⟨hu.1.add hv.1, fun t ht ↦ (hu.2.1 t ht).add (hv.2.1 t ht),
    ⟨processNorm P T p u + processNorm P T p v, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have htri : eLpNorm (u t + v t) (ENNReal.ofReal p) P ≤
      eLpNorm (u t) (ENNReal.ofReal p) P + eLpNorm (v t) (ENNReal.ofReal p) P :=
    eLpNorm_add_le hp_ge1
  have hreal : (eLpNorm (u t + v t) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm (u t) (ENNReal.ofReal p) P).toReal +
        (eLpNorm (v t) (ENNReal.ofReal p) P).toReal := by
    rw [← ENNReal.toReal_add (hu.2.1 t ht).eLpNorm_ne_top (hv.2.1 t ht).eLpNorm_ne_top]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(hu.2.1 t ht).eLpNorm_ne_top, (hv.2.1 t ht).eLpNorm_ne_top⟩) htri
  rw [eLpNorm_toReal_eq_rpow_integral hp0 ((hu.2.1 t ht).add (hv.2.1 t ht)),
    eLpNorm_toReal_eq_rpow_integral hp0 (hu.2.1 t ht),
    eLpNorm_toReal_eq_rpow_integral hp0 (hv.2.1 t ht)] at hreal
  exact hreal.trans (add_le_add (rpow_integral_norm_rpow_le_processNorm hu ht)
    (rpow_integral_norm_rpow_le_processNorm hv ht))

theorem processNorm_add_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ} (hp : 1 ≤ p)
    {u v : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p E u)
    (hv : IsInProcessSpace ℱ P T p E v) :
    processNorm P T p (fun t ω ↦ u t ω + v t ω) ≤ processNorm P T p u + processNorm P T p v := by
  have hp0 : 0 < p := by linarith
  rw [processNorm_def]
  refine csSup_le ((Set.nonempty_Iic (a := T)).image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have htri : eLpNorm (u t + v t) (ENNReal.ofReal p) P ≤
      eLpNorm (u t) (ENNReal.ofReal p) P + eLpNorm (v t) (ENNReal.ofReal p) P :=
    eLpNorm_add_le hp_ge1
  have hreal : (eLpNorm (u t + v t) (ENNReal.ofReal p) P).toReal ≤
      (eLpNorm (u t) (ENNReal.ofReal p) P).toReal +
        (eLpNorm (v t) (ENNReal.ofReal p) P).toReal := by
    rw [← ENNReal.toReal_add (hu.2.1 t ht).eLpNorm_ne_top (hv.2.1 t ht).eLpNorm_ne_top]
    exact ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨(hu.2.1 t ht).eLpNorm_ne_top, (hv.2.1 t ht).eLpNorm_ne_top⟩) htri
  rw [eLpNorm_toReal_eq_rpow_integral hp0 ((hu.2.1 t ht).add (hv.2.1 t ht)),
    eLpNorm_toReal_eq_rpow_integral hp0 (hu.2.1 t ht),
    eLpNorm_toReal_eq_rpow_integral hp0 (hv.2.1 t ht)] at hreal
  exact hreal.trans (add_le_add (rpow_integral_norm_rpow_le_processNorm hu ht)
    (rpow_integral_norm_rpow_le_processNorm hv ht))

theorem IsInProcessSpace.neg {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ}
    {u : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p E u) :
    IsInProcessSpace ℱ P T p E (fun t ω ↦ -u t ω) := by
  refine ⟨fun t ht ↦ (hu.1 t ht).neg, fun t ht ↦ (hu.2.1 t ht).neg, ?_⟩
  simpa only [norm_neg] using hu.2.2

theorem processNorm_neg (P : Measure Ω) (T : ℝ≥0) (p : ℝ) (u : ℝ≥0 → Ω → E) :
    processNorm P T p (fun t ω ↦ -u t ω) = processNorm P T p u := by
  simp only [processNorm_def, norm_neg]

theorem IsInProcessSpace.sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ}
    (hp : 1 ≤ p) {u v : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p E u)
    (hv : IsInProcessSpace ℱ P T p E v) :
    IsInProcessSpace ℱ P T p E (fun t ω ↦ u t ω - v t ω) := by
  simpa only [sub_eq_add_neg] using hu.add hp hv.neg

theorem processNorm_sub_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ} (hp : 1 ≤ p)
    {u v : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p E u)
    (hv : IsInProcessSpace ℱ P T p E v) :
    processNorm P T p (fun t ω ↦ u t ω - v t ω) ≤ processNorm P T p u + processNorm P T p v := by
  simpa only [sub_eq_add_neg, processNorm_neg] using processNorm_add_le hp hu hv.neg

theorem IsInProcessSpace.smul [NormedSpace ℝ E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {p : ℝ} (hp : 0 < p) (c : ℝ) {u : ℝ≥0 → Ω → E}
    (hu : IsInProcessSpace ℱ P T p E u) :
    IsInProcessSpace ℱ P T p E (fun t ω ↦ c • u t ω) := by
  refine ⟨(isStronglyProgressiveOn_const ℱ T c).smul hu.1,
    fun t ht ↦ (hu.2.1 t ht).const_smul c, ⟨|c| * processNorm P T p u, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  have hcongr : (∫ ω, ‖c • u t ω‖ ^ p ∂P) = |c| ^ p * ∫ ω, ‖u t ω‖ ^ p ∂P := by
    simp_rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _),
      integral_const_mul]
  rw [hcongr, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (rpow_integral_norm_rpow_le_processNorm hu ht) (abs_nonneg c)

theorem processNorm_smul [NormedSpace ℝ E] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0}
    {p : ℝ} (hp : 0 < p) (c : ℝ) {u : ℝ≥0 → Ω → E}
    (hu : IsInProcessSpace ℱ P T p E u) :
    processNorm P T p (fun t ω ↦ c • u t ω) = |c| * processNorm P T p u := by
  rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hc_pos
  · have hc : c = 0 := abs_eq_zero.mp hc0.symm
    subst hc
    have hzero : (fun (t : ℝ≥0) (ω : Ω) ↦ (0 : ℝ) • u t ω) = (0 : ℝ≥0 → Ω → E) := by
      ext t ω; simp
    rw [hzero, abs_zero, zero_mul]
    exact processNorm_zero P T hp
  · refine le_antisymm ?_ ?_
    · rw [processNorm_def]
      refine csSup_le ((Set.nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      have hcongr : (∫ ω, ‖c • u t ω‖ ^ p ∂P) = |c| ^ p * ∫ ω, ‖u t ω‖ ^ p ∂P := by
        simp_rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _),
          integral_const_mul]
      rw [hcongr, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
        ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (rpow_integral_norm_rpow_le_processNorm hu ht) (abs_nonneg c)
    · rw [← le_div_iff₀' hc_pos]
      rw [processNorm_def]
      refine csSup_le ((Set.nonempty_Iic (a := T)).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [le_div_iff₀' hc_pos]
      have h1 := rpow_integral_norm_rpow_le_processNorm (hu.smul hp c) ht
      have hcongr : (∫ ω, ‖c • u t ω‖ ^ p ∂P) = |c| ^ p * ∫ ω, ‖u t ω‖ ^ p ∂P := by
        simp_rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg c) (norm_nonneg _),
          integral_const_mul]
      rw [hcongr, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
        ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one] at h1
      exact h1

theorem processNorm_sub_eq_zero_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ}
    (hp : 1 ≤ p) {u v : ℝ≥0 → Ω → E} (hu : IsInProcessSpace ℱ P T p E u)
    (hv : IsInProcessSpace ℱ P T p E v) :
    processNorm P T p (fun t ω ↦ u t ω - v t ω) = 0 ↔ ∀ t ≤ T, u t =ᵐ[P] v t := by
  have hp0 : 0 < p := by linarith
  have hsub := hu.sub hp hv
  constructor
  · intro h0 t ht
    have hint0 : ∫ ω, ‖u t ω - v t ω‖ ^ p ∂P ≤ 0 := by
      have h := integral_norm_rpow_le_processNorm_rpow hp0 hsub ht
      rwa [h0, Real.zero_rpow hp0.ne'] at h
    have hint_eq : ∫ ω, ‖u t ω - v t ω‖ ^ p ∂P = 0 :=
      le_antisymm hint0 (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    have hint_int : Integrable (fun ω ↦ ‖u t ω - v t ω‖ ^ p) P := by
      have h := (hsub.2.1 t ht).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top
      simpa only [ENNReal.toReal_ofReal hp0.le] using h
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hint_int).mp hint_eq]
      with ω hω
    have hnorm0 : ‖u t ω - v t ω‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖u t ω - v t ω‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos p).ne' hω
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · intro hae
    refine le_antisymm ?_ (processNorm_nonneg P T p _)
    refine processNorm_le_of_forall_integral_le P T hp0 le_rfl fun t ht ↦ ?_
    rw [Real.zero_rpow hp0.ne']
    have hcongr : ∫ ω, ‖u t ω - v t ω‖ ^ p ∂P = ∫ _ω, (0 : ℝ) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hae t ht] with ω hω
      simp [hω, Real.zero_rpow hp0.ne']
    rw [hcongr, integral_zero]

/-- Pointwise scale embedding of a process from `B.space α` to `B.space β` (`α ≤ β`). -/
def embedProcess {a b : ℝ} (B : NormedSpace.BanachScale a b) {α β : Set.Icc a b} (hαβ : α ≤ β)
    (u : ℝ≥0 → Ω → B.space α) (t : ℝ≥0) (ω : Ω) : B.space β :=
  B.embed hαβ (u t ω)

/-- Unfolding lemma for `embedProcess`. -/
theorem embedProcess_def {a b : ℝ} (B : NormedSpace.BanachScale a b) {α β : Set.Icc a b}
    (hαβ : α ≤ β) (u : ℝ≥0 → Ω → B.space α) (t : ℝ≥0) (ω : Ω) :
    embedProcess B hαβ u t ω = B.embed hαβ (u t ω) := by
  unfold embedProcess
  rfl

theorem IsInProcessSpace.embed {a b : ℝ} {B : NormedSpace.BanachScale a b} {α β : Set.Icc a b}
    (hαβ : α ≤ β) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ} (hp : 0 < p)
    {u : ℝ≥0 → Ω → B.space α} (hu : IsInProcessSpace ℱ P T p (B.space α) u) :
    IsInProcessSpace ℱ P T p (B.space β) (embedProcess B hαβ u) := by
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  refine ⟨hu.1.comp_continuous (B.embed hαβ).continuous, fun t ht ↦ ?_,
    ⟨processNorm P T p u, ?_⟩⟩
  · have hsm := (B.embed hαβ).continuous.comp_aestronglyMeasurable
      (hu.2.1 t ht).aestronglyMeasurable
    have hint_u : Integrable (fun ω ↦ ‖u t ω‖ ^ p) P := by
      have h := (hu.2.1 t ht).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
      simpa only [ENNReal.toReal_ofReal hp.le] using h
    refine (integrable_norm_rpow_iff hsm hp_ne0 ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_ofReal hp.le]
    exact hint_u.mono'
      (((continuous_norm.rpow_const fun _ ↦ Or.inr hp.le).comp
        (B.embed hαβ).continuous).comp_aestronglyMeasurable (hu.2.1 t ht).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        exact Real.rpow_le_rpow (norm_nonneg _) (B.norm_embed_le hαβ (u t ω)) hp.le)
  · rintro _ ⟨t, ht, rfl⟩
    have hint_int : Integrable (fun ω ↦ ‖u t ω‖ ^ p) P := by
      have h := (hu.2.1 t ht).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
      simpa only [ENNReal.toReal_ofReal hp.le] using h
    have hint_le : ∫ ω, ‖embedProcess B hαβ u t ω‖ ^ p ∂P ≤ ∫ ω, ‖u t ω‖ ^ p ∂P := by
      refine integral_mono ?_ hint_int fun ω ↦ ?_
      · exact hint_int.mono'
          (((continuous_norm.rpow_const fun _ ↦ Or.inr hp.le).comp
            (B.embed hαβ).continuous).comp_aestronglyMeasurable
            (hu.2.1 t ht).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
            exact Real.rpow_le_rpow (norm_nonneg _) (B.norm_embed_le hαβ (u t ω)) hp.le)
      · exact Real.rpow_le_rpow (norm_nonneg _) (B.norm_embed_le hαβ (u t ω)) hp.le
    calc (∫ ω, ‖embedProcess B hαβ u t ω‖ ^ p ∂P) ^ (1 / p)
        ≤ (∫ ω, ‖u t ω‖ ^ p ∂P) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
            hint_le (one_div_nonneg.mpr hp.le)
      _ ≤ processNorm P T p u := rpow_integral_norm_rpow_le_processNorm hu ht

theorem IsInProcessSpace.embed_hilbert {a b : ℝ} {X : NormedSpace.HilbertScale a b}
    {α β : Set.Icc a b} (hαβ : α ≤ β) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {T : ℝ≥0} {p : ℝ} (hp : 0 < p) {u : ℝ≥0 → Ω → X.space α}
    (hu : IsInProcessSpace ℱ P T p (X.space α) u) :
    IsInProcessSpace ℱ P T p (X.space β) (fun t ω ↦ X.embed hαβ (u t ω)) :=
  IsInProcessSpace.embed (B := X.toBanachScale) hαβ hp hu

theorem processNorm_embed_le {a b : ℝ} {B : NormedSpace.BanachScale a b} {α β : Set.Icc a b}
    (hαβ : α ≤ β) {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {p : ℝ} (hp : 0 < p)
    {u : ℝ≥0 → Ω → B.space α} (hu : IsInProcessSpace ℱ P T p (B.space α) u) :
    processNorm P T p (embedProcess B hαβ u) ≤ processNorm P T p u := by
  refine processNorm_le_of_forall_integral_le P T hp (processNorm_nonneg P T p u) fun t ht ↦ ?_
  have hint_int : Integrable (fun ω ↦ ‖u t ω‖ ^ p) P := by
    have h := (hu.2.1 t ht).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hp.le] using h
  have hint_le : ∫ ω, ‖embedProcess B hαβ u t ω‖ ^ p ∂P ≤ ∫ ω, ‖u t ω‖ ^ p ∂P := by
    refine integral_mono ?_ hint_int fun ω ↦ ?_
    · exact hint_int.mono'
        (((continuous_norm.rpow_const fun _ ↦ Or.inr hp.le).comp
          (B.embed hαβ).continuous).comp_aestronglyMeasurable
          (hu.2.1 t ht).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
          exact Real.rpow_le_rpow (norm_nonneg _) (B.norm_embed_le hαβ (u t ω)) hp.le)
    · exact Real.rpow_le_rpow (norm_nonneg _) (B.norm_embed_le hαβ (u t ω)) hp.le
  exact hint_le.trans (integral_norm_rpow_le_processNorm_rpow hp hu ht)

/-- **Completeness of $Z_{\alpha, T}^p$ (`1 ≤ p`):** every Cauchy sequence in `processNorm P T p`
within `IsInProcessSpace ℱ P T p E` converges in `processNorm P T p` to a limit process in
`IsInProcessSpace ℱ P T p E`. -/
theorem exists_tendsto_processNorm_of_cauchy [CompleteSpace E] {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : ℝ≥0} {p : ℝ} (hp : 1 ≤ p)
    {u : ℕ → ℝ≥0 → Ω → E} (hu : ∀ n, IsInProcessSpace ℱ P T p E (u n))
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      processNorm P T p (fun t ω ↦ u m t ω - u n t ω) < ε) :
    ∃ u_lim : ℝ≥0 → Ω → E, IsInProcessSpace ℱ P T p E u_lim ∧
      Tendsto (fun n ↦ processNorm P T p (fun t ω ↦ u n t ω - u_lim t ω)) atTop (𝓝 0) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hex_mod : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      processNorm P T p (fun t ω ↦ u m t ω - u n t ω) < (1 / 2 : ℝ) ^ (k + 1) :=
    fun k ↦ hcauchy ((1 / 2 : ℝ) ^ (k + 1)) (by positivity)
  choose N hN using hex_mod
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k prev ↦ max (prev + 1) (N (k + 1)))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_ge_N (k : ℕ) : N k ≤ φ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hφ_step (k : ℕ) :
      processNorm P T p (fun t ω ↦ u (φ (k + 1)) t ω - u (φ k) t ω) <
        (1 / 2 : ℝ) ^ (k + 1) :=
    hN k (φ (k + 1)) ((hφ_ge_N k).trans (hφ_mono.monotone (Nat.le_succ k))) (φ k) (hφ_ge_N k)
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨hp_ge1⟩
  let u_lim : ℝ≥0 → Ω → E := fun t ω ↦ Filter.limUnder atTop (fun k ↦ u (φ k) t ω)
  have hu_lim_prog : IsStronglyProgressiveOn ℱ T u_lim := by
    intro t ht
    let mP : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
    let S : Set (Set.Iic t × Ω) := {q : Set.Iic t × Ω | CauchySeq (fun k ↦ u (φ k) q.1 q.2)}
    have hS_meas : MeasurableSet[mP] S := by
      have heq : S = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, ⋂ n ≥ N,
          {q : Set.Iic t × Ω | dist (u (φ m) q.1 q.2) (u (φ n) q.1 q.2) < 1 / ((k : ℝ) + 1)} := by
        ext q
        simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.cauchySeq_iff]
        refine ⟨fun h k ↦ h (1 / ((k : ℝ) + 1)) (by positivity), fun h ε hε ↦ ?_⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := h k
        exact ⟨N, fun m hm n hn ↦ (hN m hm n hn).trans (by simpa using hk)⟩
      rw [heq]
      refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
        MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
      have hsub_meas : Measurable[mP] (fun q : Set.Iic t × Ω ↦
          dist (u (φ m) q.1 q.2) (u (φ n) q.1 q.2)) := by
        have heq_d : (fun q : Set.Iic t × Ω ↦ dist (u (φ m) q.1 q.2) (u (φ n) q.1 q.2)) =
            fun q ↦ ‖u (φ m) q.1 q.2 - u (φ n) q.1 q.2‖ := by
          ext q; rw [dist_eq_norm]
        rw [heq_d]
        exact (((hu (φ m)).1 t ht).sub ((hu (φ n)).1 t ht)).norm.measurable
      exact measurableSet_lt hsub_meas measurable_const
    let c₀ : E := Classical.epsilon (fun _ : E ↦ False)
    have hconst_no_cauchy (q : Set.Iic t × Ω) (hq : q ∉ S) :
        Filter.limUnder atTop (fun j ↦ u (φ j) q.1 q.2) = c₀ := by
      have hnex : ¬ ∃ x : E, Tendsto (fun j ↦ u (φ j) q.1 q.2) atTop (𝓝 x) :=
        fun ⟨x, hx⟩ ↦ hq hx.cauchySeq
      simp only [Filter.limUnder, Filter.lim, c₀]
      congr
      funext x
      exact propext ⟨fun hx ↦ hnex ⟨x, hx⟩, False.elim⟩
    let g : ℕ → Set.Iic t × Ω → E := fun k q ↦
      if q ∈ S then u (φ k) q.1 q.2 else Filter.limUnder atTop (fun j ↦ u (φ j) q.1 q.2)
    have hg_meas (k : ℕ) : StronglyMeasurable[mP] (g k) := by
      have heq : g k = fun q ↦ S.indicator (fun q ↦ u (φ k) q.1 q.2) q +
          Sᶜ.indicator (fun _ ↦ c₀) q := by
        ext q
        by_cases hq : q ∈ S
        · simp [g, hq]
        · simp [g, hq, hconst_no_cauchy q hq]
      rw [heq]
      exact ((hu (φ k)).1 t ht).indicator hS_meas |>.add
        (stronglyMeasurable_const.indicator hS_meas.compl)
    refine stronglyMeasurable_of_tendsto atTop hg_meas ?_
    rw [tendsto_pi_nhds]
    intro q
    by_cases hq : q ∈ S
    · simp only [g, hq, ↓reduceIte, u_lim]
      exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hq)
    · simp only [g, hq, ↓reduceIte, u_lim]
      exact tendsto_const_nhds
  have ht_conv (t : ℝ≥0) (ht : t ≤ T) :
      MemLp (u_lim t) (ENNReal.ofReal p) P ∧
        ∀ k : ℕ, (∫ ω, ‖u (φ k) t ω - u_lim t ω‖ ^ p ∂P) ^ (1 / p) ≤ (1 / 2 : ℝ) ^ k := by
    let F : ℕ → Lp E (ENNReal.ofReal p) P :=
      fun k ↦ MemLp.toLp (u (φ k) t) ((hu (φ k)).2.1 t ht)
    have hF_step (k : ℕ) : dist (F (k + 1)) (F k) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      have hae : (F (k + 1) : Ω → E) - (F k : Ω → E) =ᵐ[P]
          u (φ (k + 1)) t - u (φ k) t :=
        (MemLp.coeFn_toLp ((hu (φ (k + 1))).2.1 t ht)).sub
          (MemLp.coeFn_toLp ((hu (φ k)).2.1 t ht))
      rw [Lp.dist_edist, Lp.edist_def, eLpNorm_congr_ae hae,
        eLpNorm_toReal_eq_rpow_integral hp0
          (((hu (φ (k + 1))).2.1 t ht).sub ((hu (φ k)).2.1 t ht))]
      exact (rpow_integral_norm_rpow_le_processNorm
        (((hu (φ (k + 1))).sub hp (hu (φ k)))) ht).trans (hφ_step k).le
    have hF_cauchy : CauchySeq F :=
      cauchySeq_of_le_geometric (1 / 2) (1 / 2) (by norm_num) fun k ↦ by
        rw [dist_comm]
        simpa [pow_succ'] using hF_step k
    obtain ⟨F_lim, hF_lim⟩ := cauchySeq_tendsto_of_complete hF_cauchy
    have hsum_enorm : (∑' k : ℕ, ∫⁻ ω, ‖u (φ (k + 1)) t ω - u (φ k) t ω‖ₑ ∂P) < ⊤ := by
      have hterm (k : ℕ) :
          ∫⁻ ω, ‖u (φ (k + 1)) t ω - u (φ k) t ω‖ₑ ∂P ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
        have hdiff_k := ((hu (φ (k + 1))).2.1 t ht).sub ((hu (φ k)).2.1 t ht)
        have h1 : eLpNorm (u (φ (k + 1)) t - u (φ k) t) 1 P ≤
            eLpNorm (u (φ (k + 1)) t - u (φ k) t) (ENNReal.ofReal p) P := by
          simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_ge1 hdiff_k.aestronglyMeasurable
        rw [eLpNorm_one_eq_lintegral_eNorm hdiff_k.aestronglyMeasurable] at h1
        have h2 : eLpNorm (u (φ (k + 1)) t - u (φ k) t) (ENNReal.ofReal p) P ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
          rw [← ENNReal.ofReal_toReal hdiff_k.eLpNorm_ne_top]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [eLpNorm_toReal_eq_rpow_integral hp0 hdiff_k]
          exact (rpow_integral_norm_rpow_le_processNorm
            (((hu (φ (k + 1))).sub hp (hu (φ k)))) ht).trans (hφ_step k).le
        exact h1.trans h2
      refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (by norm_num) (k + 1))
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
          (add_left_injective 1))]
      exact ENNReal.ofReal_lt_top
    have hmeas_diff (k : ℕ) :
        Measurable (fun ω ↦ ‖u (φ (k + 1)) t ω - u (φ k) t ω‖ₑ) := by
      have hm_sub : StronglyMeasurable[ℱ t] (fun ω ↦ u (φ (k + 1)) t ω - u (φ k) t ω) :=
        (((hu (φ (k + 1))).1 t ht).sub ((hu (φ k)).1 t ht)).comp_measurable
          (measurable_const (a := (⟨t, le_rfl⟩ : Set.Iic t)).prodMk measurable_id)
      simpa only [ofReal_norm] using
        (hm_sub.norm.measurable.mono (ℱ.le t) le_rfl).ennreal_ofReal
    rw [← lintegral_tsum (f := fun k ω ↦ ‖u (φ (k + 1)) t ω - u (φ k) t ω‖ₑ)
      fun k ↦ (hmeas_diff k).aemeasurable] at hsum_enorm
    have hae_summable : ∀ᵐ ω ∂P, Summable (fun k ↦ ‖u (φ (k + 1)) t ω - u (φ k) t ω‖) := by
      filter_upwards [ae_lt_top' (Measurable.tsum hmeas_diff).aemeasurable hsum_enorm.ne]
        with ω hω
      have hne : (∑' k : ℕ, ENNReal.ofReal ‖u (φ (k + 1)) t ω - u (φ k) t ω‖) ≠ ⊤ := by
        simpa only [ofReal_norm] using hω.ne
      have hsum_nn := NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)
      refine hsum_nn.congr fun k ↦ ?_
      exact Real.coe_toNNReal _ (norm_nonneg _)
    have hae_lim : u_lim t =ᵐ[P] (F_lim : Ω → E) := by
      have hlim : Tendsto (fun k ↦ eLpNorm (u (φ k) t - (F_lim : Ω → E))
          (ENNReal.ofReal p) P) atTop (𝓝 0) := by
        have hd := tendsto_iff_dist_tendsto_zero.mp hF_lim
        have hconv : Tendsto (fun k ↦ ENNReal.ofReal (dist (F k) F_lim)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using ENNReal.continuous_ofReal.tendsto 0 |>.comp hd
        refine hconv.congr fun k ↦ ?_
        have hmem_diff : MemLp (u (φ k) t - (F_lim : Ω → E)) (ENNReal.ofReal p) P :=
          ((hu (φ k)).2.1 t ht).sub (Lp.memLp F_lim)
        have hae_k : (F k : Ω → E) - (F_lim : Ω → E) =ᵐ[P]
            u (φ k) t - (F_lim : Ω → E) :=
          (MemLp.coeFn_toLp ((hu (φ k)).2.1 t ht)).sub EventuallyEq.rfl
        rw [Lp.dist_edist, Lp.edist_def, eLpNorm_congr_ae hae_k,
          ENNReal.ofReal_toReal hmem_diff.eLpNorm_ne_top]
      obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
        TendstoInMeasure.exists_seq_tendsto_ae
          (tendstoInMeasure_of_tendsto_eLpNorm hp_ne0 hlim)
      filter_upwards [hae_summable, hψ_ae] with ω hsumω hψω
      have hsum_dist : Summable (fun k ↦ dist (u (φ k) t ω) (u (φ (k + 1)) t ω)) := by
        refine hsumω.congr fun k ↦ ?_
        rw [dist_comm, dist_eq_norm]
      have hcauchy_ω : CauchySeq (fun k ↦ u (φ k) t ω) := cauchySeq_of_summable_dist hsum_dist
      have hconv_ω : Tendsto (fun k ↦ u (φ k) t ω) atTop (𝓝 (u_lim t ω)) :=
        tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy_ω)
      exact tendsto_nhds_unique (hconv_ω.comp hψ_mono.tendsto_atTop) hψω
    have hu_lim_mem : MemLp (u_lim t) (ENNReal.ofReal p) P :=
      (Lp.memLp F_lim).ae_eq hae_lim.symm
    refine ⟨hu_lim_mem, fun k ↦ ?_⟩
    have hdist_eq : (∫ ω, ‖u (φ k) t ω - u_lim t ω‖ ^ p ∂P) ^ (1 / p) = dist (F k) F_lim := by
      have h1 := eLpNorm_toReal_eq_rpow_integral hp0 (((hu (φ k)).2.1 t ht).sub hu_lim_mem)
      dsimp only [Pi.sub_apply] at h1
      rw [← h1, Lp.dist_edist, Lp.edist_def]
      congr 1
      exact eLpNorm_congr_ae ((MemLp.coeFn_toLp ((hu (φ k)).2.1 t ht)).sub hae_lim.symm).symm
    rw [hdist_eq]
    let G : ℕ → Lp E (ENNReal.ofReal p) P := fun j ↦ F (k + j)
    have hG_lim : Tendsto G atTop (𝓝 F_lim) := by
      have hcomp : G = F ∘ (fun j : ℕ ↦ j + k) := funext fun j ↦ by
        dsimp only [G, Function.comp_apply]
        rw [Nat.add_comm]
      rw [hcomp]
      exact hF_lim.comp (tendsto_add_atTop_nat k)
    have hgeom := dist_le_of_le_geometric_of_tendsto₀ (1 / 2) ((1 / 2 : ℝ) ^ (k + 1)) (by norm_num)
      (fun j ↦ by
        dsimp only [G]
        rw [dist_comm]
        have hstep := hF_step (k + j)
        have hpow : (1 / 2 : ℝ) ^ (k + j + 1) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ j := by
          rw [← pow_add]; congr 1; ring
        rwa [hpow] at hstep)
      hG_lim
    have hrhs : (1 / 2 : ℝ) ^ (k + 1) / (1 - 1 / 2) = (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]; ring
    exact hgeom.trans hrhs.le
  have hu_lim_space : IsInProcessSpace ℱ P T p E u_lim := by
    refine ⟨hu_lim_prog, fun t ht ↦ (ht_conv t ht).1,
      ⟨processNorm P T p (u (φ 0)) + 1, ?_⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    have hsub := ((ht_conv t ht).1).sub ((hu (φ 0)).2.1 t ht)
    have htri : eLpNorm (u_lim t) (ENNReal.ofReal p) P ≤
        eLpNorm (u (φ 0) t) (ENNReal.ofReal p) P +
          eLpNorm (u_lim t - u (φ 0) t) (ENNReal.ofReal p) P := by
      have heq : u_lim t = u (φ 0) t + (u_lim t - u (φ 0) t) := by abel
      conv_lhs => rw [heq]
      exact eLpNorm_add_le hp_ge1
    have hreal : (eLpNorm (u_lim t) (ENNReal.ofReal p) P).toReal ≤
        (eLpNorm (u (φ 0) t) (ENNReal.ofReal p) P).toReal +
          (eLpNorm (u_lim t - u (φ 0) t) (ENNReal.ofReal p) P).toReal := by
      rw [← ENNReal.toReal_add ((hu (φ 0)).2.1 t ht).eLpNorm_ne_top hsub.eLpNorm_ne_top]
      exact ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨((hu (φ 0)).2.1 t ht).eLpNorm_ne_top, hsub.eLpNorm_ne_top⟩) htri
    rw [eLpNorm_toReal_eq_rpow_integral hp0 (ht_conv t ht).1,
      eLpNorm_toReal_eq_rpow_integral hp0 ((hu (φ 0)).2.1 t ht),
      eLpNorm_toReal_eq_rpow_integral hp0 hsub] at hreal
    simp only [Pi.sub_apply] at hreal
    have hsym : ∫ ω, ‖u_lim t ω - u (φ 0) t ω‖ ^ p ∂P =
        ∫ ω, ‖u (φ 0) t ω - u_lim t ω‖ ^ p ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [norm_sub_rev]
    rw [hsym] at hreal
    have h0 := (ht_conv t ht).2 0
    simp only [pow_zero] at h0
    linarith [rpow_integral_norm_rpow_le_processNorm (hu (φ 0)) ht]
  refine ⟨u_lim, hu_lim_space, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hcauchy (ε / 2) (by positivity)
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let k : ℕ := max k₀ N₀
  have hk_pow : (1 / 2 : ℝ) ^ k < ε / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left k₀ N₀)).trans_lt hk₀
  have hφk_ge : N₀ ≤ φ k := (le_max_right k₀ N₀).trans (hφ_mono.id_le k)
  let M : ℕ := max N₀ (φ k)
  refine ⟨M, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (processNorm_nonneg P T p _)]
  have hsplit : (fun t ω ↦ u n t ω - u_lim t ω) =
      fun t ω ↦ (u n t ω - u (φ k) t ω) + (u (φ k) t ω - u_lim t ω) := by
    ext t ω; abel
  rw [hsplit]
  have h1 : processNorm P T p (fun t ω ↦ u n t ω - u (φ k) t ω) < ε / 2 :=
    hN₀ n ((le_max_left _ _).trans hn) (φ k) hφk_ge
  have h2 : processNorm P T p (fun t ω ↦ u (φ k) t ω - u_lim t ω) ≤ (1 / 2 : ℝ) ^ k := by
    rw [processNorm_def]
    refine csSup_le ((Set.nonempty_Iic (a := T)).image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (ht_conv t ht).2 k
  have htri := processNorm_add_le hp ((hu n).sub hp (hu (φ k))) ((hu (φ k)).sub hp hu_lim_space)
  linarith

end ProcessScale

end Papers.arxiv_2107_11875

end

