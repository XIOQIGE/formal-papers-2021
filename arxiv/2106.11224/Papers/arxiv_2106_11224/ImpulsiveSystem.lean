module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Dynamics.HybridSystem.Stability

import Mathlib.Analysis.MeanInequalitiesPow

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dashkovskiy, Vitalii Slynko,
   "Dwell-time stability conditions for infinite dimensional impulsive systems",
   arXiv:2106.11224v1, https://arxiv.org/abs/2106.11224. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Impulsive Dynamical Systems with Inputs and ISS-Lyapunov Functions

Foundational definitions for nonlinear impulsive dynamical systems on normed spaces subjected to
continuous and discrete disturbances, corresponding to Sections 2 and 3 of Dashkovskiy and Slynko
(`arXiv:2106.11224v1`):

1. **Comparison function classes**: positive-definite functions `IsClassP` ($\mathcal{P}$),
   decreasing vanishing functions `IsClassL` ($\mathcal{L}$), class $\mathcal{KL}$ (`IsClassKL`),
   and two-variable class $\mathcal{K}_\infty^2$ (`IsClassKInf2`), alongside `ODE.IsClassK`,
   `ODE.IsClassKInf`, and `ODE.IsClassKL`, plus the class-$\mathcal{K}$ subadditivity
   inequality `classK_add_le`.
2. **Input signal spaces and continuous dynamical systems with inputs**: `IsContinuousInputSpace`,
   `IsDiscreteInputSpace`, `IsContinuousDynSysWithInputs` ($\Sigma_c$), and time-shift reduction
   `IsContinuousDynSysWithInputs.flow_eq_shift`.
3. **Impulsive schedules, impulsive systems, and discrete subsystems**: `IsImpulsiveSchedule`,
   `firstImpulseIdx`, `IsImpulsiveSystem` ($\Sigma$), canonical trajectory construction
   `impulsiveTraj`, uniqueness `IsImpulsiveSystem.traj_eq`, right-limit and left-continuity
   properties, semigroup transition property `IsImpulsiveSystem.traj_trans`, and `discreteTraj`
   ($\Sigma_d$).
4. **Growth bounds, ISS, Lie derivatives, and ISS-Lyapunov functions**:
   `SatisfiesGrowthAssumption`, `IsImpulsiveISS`, `HasLieDerivAt`, `IsISSLyapunovFunction`
   (right-hand trajectory derivatives `HasDerivWithinAt ... (Ioi t) t` and the sharp Chetaev
   boundary condition on $x \neq 0$), `IsConstantInputLieLyapunovFunction` (literal constant-input
   Definitions 5--6), and `IsLiteralWdot` (literal $\xi \neq 0$ condition).

## Source correspondence

* `ISS-2.tex` (`arXiv:2106.11224v1`, Sections 2--3):
  * Section 2: `IsClassP`, `IsClassL`, `IsClassKL`, `IsClassKInf2`, `classK_add_le`.
  * Definition 1 & `\eqref{GrPr}`: `IsContinuousInputSpace`, `IsConcatClosedInputSpace`,
    `IsContinuousDynSysWithInputs`, `IsContinuousDynSysWithInputs.flow_eq_shift`.
  * Definition 2 & `\eqref{TrPr}`: `IsImpulsiveSchedule`, `firstImpulseIdx`, `IsImpulsiveSystem`,
    `impulsiveTraj`, `IsImpulsiveSystem.traj_trans`.
  * Definition 3: `IsDiscreteInputSpace`, `discreteTraj`.
  * Assumption 1: `SatisfiesGrowthAssumption`.
  * Definition 4: `IsImpulsiveISS`.
  * Definition 5: `HasLieDerivAt`.
  * Definition 6: `IsISSLyapunovFunction`, `IsConstantInputLieLyapunovFunction`, `IsLiteralWdot`.

## Formalization notes

* `IsISSLyapunovFunction` strengthens literal constant-input `HasLieDerivAt` bounds
  (`IsConstantInputLieLyapunovFunction`, `ISS-2.tex:322`) to trajectory `ContinuousOn` and
  right-hand `HasDerivWithinAt ... (Ioi t) t` bounds (necessary for Lemma 1; see
  `hasLieDerivAt_insufficient_counterexample` in `DwellTimeErrata.lean`), and replaces the
  literal `\eqref{W-dot}` guard $\xi \neq 0$ (`IsLiteralWdot`, `ISS-2.tex:355`) with $x \neq 0$
  (`literalWdot_counterexample`). Concatenation closure `IsConcatClosedInputSpace`
  (`ISS-2.tex:188`) is separated from `IsContinuousInputSpace` (`ISS-2.tex:908`); see
  `Papers/arxiv_2106_11224/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2106_11224

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Comparison Function Classes -/

section ComparisonClasses

/-- Class $\mathcal{P}$: continuous functions `γ : ℝ → ℝ` nonnegative on `[0, ∞)` with
`γ r = 0 ↔ r = 0` for `r ≥ 0`. -/
def IsClassP (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ (Ici 0) ∧ (∀ r, 0 ≤ r → 0 ≤ γ r) ∧ (∀ r, 0 ≤ r → (γ r = 0 ↔ r = 0))

/-- Definitional equality for `IsClassP`. -/
theorem isClassP_def (γ : ℝ → ℝ) :
    IsClassP γ = (ContinuousOn γ (Ici 0) ∧ (∀ r, 0 ≤ r → 0 ≤ γ r) ∧
      (∀ r, 0 ≤ r → (γ r = 0 ↔ r = 0))) :=
  rfl

@[simp, grind =]
theorem isClassP_iff {γ : ℝ → ℝ} :
    IsClassP γ ↔ ContinuousOn γ (Ici 0) ∧ (∀ r, 0 ≤ r → 0 ≤ γ r) ∧
      (∀ r, 0 ≤ r → (γ r = 0 ↔ r = 0)) :=
  Iff.rfl

namespace IsClassP

variable {γ : ℝ → ℝ}

theorem continuousOn (h : IsClassP γ) : ContinuousOn γ (Ici 0) := h.1

theorem nonneg (h : IsClassP γ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ γ r := h.2.1 r hr

theorem map_zero (h : IsClassP γ) : γ 0 = 0 := (h.2.2 0 le_rfl).mpr rfl

theorem eq_zero_iff (h : IsClassP γ) {r : ℝ} (hr : 0 ≤ r) : γ r = 0 ↔ r = 0 := h.2.2 r hr

theorem pos (h : IsClassP γ) {r : ℝ} (hr : 0 < r) : 0 < γ r :=
  lt_of_le_of_ne (h.nonneg hr.le) fun heq ↦ hr.ne' ((h.eq_zero_iff hr.le).mp heq.symm)

end IsClassP

/-- Every class-$\mathcal{K}$ function belongs to class $\mathcal{P}$. -/
theorem isClassK_isClassP {γ : ℝ → ℝ} (h : ODE.IsClassK γ) : IsClassP γ :=
  ⟨h.continuousOn, fun _ hr ↦ h.nonneg hr, fun _ hr ↦
    ⟨fun heq ↦ le_antisymm (h.le_of_apply_le hr le_rfl (heq.trans h.map_zero.symm).le) hr,
      fun heq ↦ heq ▸ h.map_zero⟩⟩

/-- Positive linear gains `r ↦ c * r` (`0 < c`) belong to class $\mathcal{P}$. -/
theorem isClassP_mul_left {c : ℝ} (hc : 0 < c) : IsClassP (fun r ↦ c * r) :=
  isClassK_isClassP (ODE.isClassK_mul_left hc)

/-- Class $\mathcal{L}$: continuous nonnegative functions on `[0, ∞)` that are antitone and tend
to `0` at `+∞`. -/
def IsClassL (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ γ t) ∧ AntitoneOn γ (Ici 0) ∧
    Tendsto γ atTop (𝓝 0)

/-- Definitional equality for `IsClassL`. -/
theorem isClassL_def (γ : ℝ → ℝ) :
    IsClassL γ = (ContinuousOn γ (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ γ t) ∧ AntitoneOn γ (Ici 0) ∧
      Tendsto γ atTop (𝓝 0)) :=
  rfl

@[simp, grind =]
theorem isClassL_iff {γ : ℝ → ℝ} :
    IsClassL γ ↔ ContinuousOn γ (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ γ t) ∧ AntitoneOn γ (Ici 0) ∧
      Tendsto γ atTop (𝓝 0) :=
  Iff.rfl

/-- Class $\mathcal{K}_\infty^2$: functions `γ : ℝ → ℝ → ℝ` that lie in $\mathcal{K}_\infty$ in
each argument separately when the other argument is nonnegative. -/
def IsClassKInf2 (γ : ℝ → ℝ → ℝ) : Prop :=
  (∀ s, 0 ≤ s → ODE.IsClassKInf (fun r ↦ γ r s)) ∧
    (∀ r, 0 ≤ r → ODE.IsClassKInf (fun s ↦ γ r s))

/-- Definitional equality for `IsClassKInf2`. -/
theorem isClassKInf2_def (γ : ℝ → ℝ → ℝ) :
    IsClassKInf2 γ = ((∀ s, 0 ≤ s → ODE.IsClassKInf (fun r ↦ γ r s)) ∧
      (∀ r, 0 ≤ r → ODE.IsClassKInf (fun s ↦ γ r s))) :=
  rfl

@[simp, grind =]
theorem isClassKInf2_iff {γ : ℝ → ℝ → ℝ} :
    IsClassKInf2 γ ↔ (∀ s, 0 ≤ s → ODE.IsClassKInf (fun r ↦ γ r s)) ∧
      (∀ r, 0 ≤ r → ODE.IsClassKInf (fun s ↦ γ r s)) :=
  Iff.rfl

namespace IsClassKInf2

variable {γ : ℝ → ℝ → ℝ}

theorem left (h : IsClassKInf2 γ) {s : ℝ} (hs : 0 ≤ s) : ODE.IsClassKInf (fun r ↦ γ r s) :=
  h.1 s hs

theorem right (h : IsClassKInf2 γ) {r : ℝ} (hr : 0 ≤ r) : ODE.IsClassKInf (fun s ↦ γ r s) :=
  h.2 r hr

theorem nonneg (h : IsClassKInf2 γ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : 0 ≤ γ r s :=
  (h.left hs).isClassK.nonneg hr

end IsClassKInf2

/-- Class $\mathcal{KL}$ (`ISS-2.tex:119`): functions `β : ℝ → ℝ → ℝ` lying in `ODE.IsClassK`
in the first argument for every `t ≥ 0` and in `IsClassL` (continuous, nonnegative, antitone,
and tending to `0` as `t → +∞`) in the second argument for every `r ≥ 0`. -/
def IsClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → ODE.IsClassK (fun r ↦ β r t)) ∧
    (∀ r, 0 ≤ r → IsClassL (fun t ↦ β r t))

/-- Definitional equality for `IsClassKL`. -/
theorem isClassKL_def (β : ℝ → ℝ → ℝ) :
    IsClassKL β =
      ((∀ t, 0 ≤ t → ODE.IsClassK (fun r ↦ β r t)) ∧
        (∀ r, 0 ≤ r → IsClassL (fun t ↦ β r t))) :=
  rfl

/-- Characterization of `IsClassKL`. -/
theorem isClassKL_iff {β : ℝ → ℝ → ℝ} :
    IsClassKL β ↔
      (∀ t, 0 ≤ t → ODE.IsClassK (fun r ↦ β r t)) ∧
        (∀ r, 0 ≤ r → IsClassL (fun t ↦ β r t)) :=
  Iff.rfl

namespace IsClassKL

variable {β : ℝ → ℝ → ℝ}

theorem isClassK_left (h : IsClassKL β) {t : ℝ} (ht : 0 ≤ t) :
    ODE.IsClassK (fun r ↦ β r t) :=
  h.1 t ht

theorem isClassL_right (h : IsClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    IsClassL (fun t ↦ β r t) :=
  h.2 r hr

theorem continuousOn_right (h : IsClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    ContinuousOn (fun t ↦ β r t) (Ici 0) :=
  (h.isClassL_right hr).1

theorem antitoneOn_right (h : IsClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    AntitoneOn (fun t ↦ β r t) (Ici 0) :=
  (h.isClassL_right hr).2.2.1

theorem tendsto_right (h : IsClassKL β) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun t ↦ β r t) atTop (𝓝 0) :=
  (h.isClassL_right hr).2.2.2

theorem map_zero_left (h : IsClassKL β) {t : ℝ} (ht : 0 ≤ t) : β 0 t = 0 :=
  (h.isClassK_left ht).map_zero

theorem nonneg (h : IsClassKL β) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) : 0 ≤ β r t :=
  (h.isClassK_left ht).nonneg hr

/-- Every `IsClassKL` function satisfies the weaker Hahn–Khalil `ODE.IsClassKL` condition. -/
theorem to_odeClassKL (h : IsClassKL β) : ODE.IsClassKL β :=
  ⟨h.1, fun _ hr ↦ ⟨h.antitoneOn_right hr, h.tendsto_right hr⟩⟩

/-- Class $\mathcal{KL}$ is closed under positive scalar multiplication. -/
theorem const_mul (h : IsClassKL β) {c : ℝ} (hc : 0 < c) :
    IsClassKL (fun r t ↦ c * β r t) :=
  ⟨fun _ ht ↦ (h.isClassK_left ht).const_mul hc, fun _ hr ↦
    ⟨continuousOn_const.mul (h.continuousOn_right hr),
      fun _ ht ↦ mul_nonneg hc.le (h.nonneg hr ht),
      fun _ ha _ hb hab ↦ mul_le_mul_of_nonneg_left (h.antitoneOn_right hr ha hb hab) hc.le,
      by simpa only [mul_zero] using (h.tendsto_right hr).const_mul c⟩⟩

/-- Precomposition in the spatial argument by class $\mathcal{K}$ preserves `IsClassKL`. -/
theorem comp_left (h : IsClassKL β) {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) :
    IsClassKL (fun r t ↦ β (γ r) t) :=
  ⟨fun _ ht ↦ (h.isClassK_left ht).comp hγ, fun _ hr ↦ h.isClassL_right (hγ.nonneg hr)⟩

/-- Postcomposition by class $\mathcal{K}$ preserves `IsClassKL`. -/
theorem comp_outer {γ : ℝ → ℝ} (hγ : ODE.IsClassK γ) (h : IsClassKL β) :
    IsClassKL (fun r t ↦ γ (β r t)) := by
  refine ⟨fun _ ht ↦ hγ.comp (h.isClassK_left ht), fun r hr ↦
    ⟨hγ.continuousOn.comp (h.continuousOn_right hr) fun _ ht ↦ h.nonneg hr ht,
      fun _ ht ↦ hγ.nonneg (h.nonneg hr ht),
      fun _ ht₁ _ ht₂ hle ↦ hγ.monotoneOn (h.nonneg hr ht₂) (h.nonneg hr ht₁)
        (h.antitoneOn_right hr ht₁ ht₂ hle), ?_⟩⟩
  have hlim : Tendsto (fun t ↦ β r t) atTop (𝓝[Ici 0] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h.tendsto_right hr)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact h.nonneg hr ht)
  simpa only [Function.comp_def, hγ.map_zero] using (hγ.continuousOn 0 le_rfl).tendsto.comp hlim

/-- Every `IsClassKL` function is jointly continuous on `[0, ∞) × [0, ∞)` by separate
continuity together with antitonicity in the time argument. -/
theorem continuousOn_uncurry (h : IsClassKL β) :
    ContinuousOn (Function.uncurry β) (Ici 0 ×ˢ Ici 0) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨r₀, t₀⟩ ⟨hr₀, ht₀⟩ ε hε
  obtain ⟨δt, hδt, hball_t⟩ :=
    Metric.continuousOn_iff.mp (h.continuousOn_right hr₀) t₀ ht₀ (ε / 2) (half_pos hε)
  let t₁ : ℝ := max 0 (t₀ - δt / 2)
  let t₂ : ℝ := t₀ + δt / 2
  have ht₁_mem : t₁ ∈ Ici (0 : ℝ) := le_max_left 0 _
  have ht₂_mem : t₂ ∈ Ici (0 : ℝ) := by dsimp [t₂]; exact add_nonneg ht₀ (half_pos hδt).le
  have hdt₁ : dist t₁ t₀ < δt := by
    have h1 : t₀ - δt / 2 ≤ t₁ := le_max_right _ _
    have h2 : t₁ ≤ t₀ := max_le (mem_Ici.mp ht₀) (by linarith)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdt₂ : dist t₂ t₀ < δt := by
    rw [Real.dist_eq, abs_lt]
    dsimp [t₂]
    exact ⟨by linarith, by linarith⟩
  have hε_t₁ : dist (β r₀ t₁) (β r₀ t₀) < ε / 2 := hball_t t₁ ht₁_mem hdt₁
  have hε_t₂ : dist (β r₀ t₂) (β r₀ t₀) < ε / 2 := hball_t t₂ ht₂_mem hdt₂
  obtain ⟨δ₁, hδ₁, hball_r₁⟩ := Metric.continuousOn_iff.mp
    (h.isClassK_left ht₁_mem).continuousOn r₀ hr₀ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hball_r₂⟩ := Metric.continuousOn_iff.mp
    (h.isClassK_left ht₂_mem).continuousOn r₀ hr₀ (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ δ₂) (δt / 2), lt_min (lt_min hδ₁ hδ₂) (half_pos hδt), ?_⟩
  rintro ⟨r, t⟩ ⟨hr, ht⟩ hrt
  rw [Prod.dist_eq, max_lt_iff] at hrt
  have hε_r₁ : dist (β r t₁) (β r₀ t₁) < ε / 2 :=
    hball_r₁ r hr (hrt.1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hε_r₂ : dist (β r t₂) (β r₀ t₂) < ε / 2 :=
    hball_r₂ r hr (hrt.1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hdt : dist t t₀ < δt / 2 := hrt.2.trans_le (min_le_right _ _)
  rw [Real.dist_eq, abs_lt] at hdt
  have ht₁_le : t₁ ≤ t := max_le (mem_Ici.mp ht) (by linarith [hdt.1])
  have ht_le₂ : t ≤ t₂ := by dsimp [t₂]; linarith [hdt.2]
  have h_le : β r t ≤ β r t₁ := h.antitoneOn_right hr ht₁_mem ht ht₁_le
  have h_ge : β r t₂ ≤ β r t := h.antitoneOn_right hr ht ht₂_mem ht_le₂
  rw [Real.dist_eq, abs_lt] at hε_t₁ hε_t₂ hε_r₁ hε_r₂
  rw [Real.dist_eq]
  change |β r t - β r₀ t₀| < ε
  rw [abs_lt]
  exact ⟨by linarith [h_ge, hε_r₂.1, hε_t₂.1], by linarith [h_le, hε_r₁.2, hε_t₁.2]⟩

end IsClassKL

/-- Exponentially damped linear gains `(r, t) ↦ C * r * Real.exp (-c * t)` (`0 < C`, `0 < c`)
belong to class $\mathcal{KL}$. -/
theorem isClassKL_mul_exp {C c : ℝ} (hC : 0 < C) (hc : 0 < c) :
    IsClassKL (fun r t ↦ C * r * Real.exp (-c * t)) := by
  have h := ODE.isClassKL_mul_exp hC hc
  exact ⟨fun _ ht ↦ h.isClassK_left ht, fun r hr ↦
    ⟨((continuous_const_mul (C * r)).comp
        (Real.continuous_exp.comp (continuous_const_mul (-c)))).continuousOn,
      fun _ ht ↦ h.nonneg hr ht, h.antitoneOn_right hr, h.tendsto_right hr⟩⟩

/-- Class-$\mathcal{K}$ subadditivity (`\eqref{CF}`): `ρ (a + b) ≤ ρ (2 * a) + ρ (2 * b)` for
`ρ ∈ 𝒦` and `a, b ≥ 0`. -/
theorem classK_add_le {ρ : ℝ → ℝ} (hρ : ODE.IsClassK ρ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ρ (a + b) ≤ ρ (2 * a) + ρ (2 * b) := by
  rcases le_total a b with hab | hba
  · have h1 : ρ (a + b) ≤ ρ (2 * b) :=
      hρ.monotoneOn (add_nonneg ha hb) (mul_nonneg two_pos.le hb) (by linarith)
    linarith [hρ.nonneg (mul_nonneg two_pos.le ha)]
  · have h1 : ρ (a + b) ≤ ρ (2 * a) :=
      hρ.monotoneOn (add_nonneg ha hb) (mul_nonneg two_pos.le ha) (by linarith)
    linarith [hρ.nonneg (mul_nonneg two_pos.le hb)]

/-- Young's inequality for conjugate exponents `p₁, p₂ > 1` (`1 / p₁ + 1 / p₂ = 1`). -/
theorem young_mul_le {x y p₁ p₂ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp₁ : 1 < p₁)
    (hpq : 1 / p₁ + 1 / p₂ = 1) :
    x * y ≤ x ^ p₁ / p₁ + y ^ p₂ / p₂ := by
  have hconj : p₁.HolderConjugate p₂ := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp₁, by simpa [one_div] using hpq⟩
  exact Real.young_inequality_of_nonneg hx hy hconj

end ComparisonClasses

/-! ### 2. Input Signal Spaces and Continuous Dynamical Systems with Inputs -/

section ContinuousDynSys

/-- Continuous input signal space `𝒰₁` taking values in a normed space `U₁`, closed under time
shifts `shift τ` with `‖shift τ d‖ ≤ ‖d‖`, pointwise bounded by `‖eval₁ d t‖ ≤ ‖d‖`, and containing
constant signals. -/
def IsContinuousInputSpace {U₁ 𝒰₁ : Type*} [NormedAddCommGroup U₁] [NormedAddCommGroup 𝒰₁]
    (eval₁ : 𝒰₁ → ℝ → U₁) (shift : ℝ → 𝒰₁ → 𝒰₁) (constSig : U₁ → 𝒰₁) : Prop :=
  (∀ d τ t, eval₁ (shift τ d) t = eval₁ d (t + τ)) ∧
    (∀ d τ, ‖shift τ d‖ ≤ ‖d‖) ∧
    (∀ d t, ‖eval₁ d t‖ ≤ ‖d‖) ∧
    (∀ ξ t, eval₁ (constSig ξ) t = ξ) ∧
    (∀ ξ, ‖constSig ξ‖ = ‖ξ‖)

/-- Definitional equality for `IsContinuousInputSpace`. -/
theorem isContinuousInputSpace_def {U₁ 𝒰₁ : Type*} [NormedAddCommGroup U₁] [NormedAddCommGroup 𝒰₁]
    (eval₁ : 𝒰₁ → ℝ → U₁) (shift : ℝ → 𝒰₁ → 𝒰₁) (constSig : U₁ → 𝒰₁) :
    IsContinuousInputSpace eval₁ shift constSig =
      ((∀ d τ t, eval₁ (shift τ d) t = eval₁ d (t + τ)) ∧
        (∀ d τ, ‖shift τ d‖ ≤ ‖d‖) ∧
        (∀ d t, ‖eval₁ d t‖ ≤ ‖d‖) ∧
        (∀ ξ t, eval₁ (constSig ξ) t = ξ) ∧
        (∀ ξ, ‖constSig ξ‖ = ‖ξ‖)) :=
  rfl

/-- Concatenation closure property stated in Definition 1 (`ISS-2.tex:188`), separated from
`IsContinuousInputSpace` because continuous/locally Hölder signal spaces (`ISS-2.tex:908`) are
not closed under discontinuous concatenation. -/
def IsConcatClosedInputSpace {U₁ 𝒰₁ : Type*} (eval₁ : 𝒰₁ → ℝ → U₁) : Prop :=
  ∀ d₁ d₂ : 𝒰₁, ∀ t₀ t : ℝ, t₀ ≤ t →
    ∃ u : 𝒰₁, (∀ s ∈ Icc t₀ t, eval₁ u s = eval₁ d₁ s) ∧ (∀ s, t < s → eval₁ u s = eval₁ d₂ s)

/-- Discrete input signal space `𝒰₂` taking values in a normed space `U₂` with
`‖eval₂ d k‖ ≤ ‖d‖`. -/
def IsDiscreteInputSpace {U₂ 𝒰₂ : Type*} [NormedAddCommGroup U₂] [NormedAddCommGroup 𝒰₂]
    (eval₂ : 𝒰₂ → ℕ → U₂) : Prop :=
  ∀ d k, ‖eval₂ d k‖ ≤ ‖d‖

/-- Definitional equality for `IsDiscreteInputSpace`. -/
theorem isDiscreteInputSpace_def {U₂ 𝒰₂ : Type*} [NormedAddCommGroup U₂] [NormedAddCommGroup 𝒰₂]
    (eval₂ : 𝒰₂ → ℕ → U₂) :
    IsDiscreteInputSpace eval₂ = (∀ d k, ‖eval₂ d k‖ ≤ ‖d‖) :=
  rfl

/-- Continuous dynamical system with inputs `Σ_c = (X, 𝒰₁, φc)` (Definition 1, `Σ_c 1`--`Σ_c 5`),
with existence horizon `ε t₀ x d₁ ∈ (0, ∞]`. -/
def IsContinuousDynSysWithInputs {X U₁ 𝒰₁ : Type*} [TopologicalSpace X]
    (eval₁ : 𝒰₁ → ℝ → U₁) (shift : ℝ → 𝒰₁ → 𝒰₁)
    (φc : ℝ → ℝ → X → 𝒰₁ → X) (ε : ℝ → X → 𝒰₁ → WithTop ℝ) : Prop :=
    (∀ t₀ : ℝ, ∀ x : X, ∀ d₁ : 𝒰₁, (0 : WithTop ℝ) < ε t₀ x d₁) ∧
    (∀ (t₀ : ℝ) (x : X) (d₁ : 𝒰₁),
      ContinuousOn (fun t ↦ φc t t₀ x d₁)
        {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε t₀ x d₁}) ∧
    (∀ (t : ℝ) (x : X) (d₁ : 𝒰₁), φc t t x d₁ = x) ∧
    (∀ (t₀ t : ℝ) (x : X) (d₁ d₁' : 𝒰₁), t₀ ≤ t →
      (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε t₀ x d₁ →
      (∀ s ∈ Icc t₀ t, eval₁ d₁ s = eval₁ d₁' s) → φc t t₀ x d₁ = φc t t₀ x d₁') ∧
    (∀ (t₀ τ t : ℝ) (x : X) (d₁ : 𝒰₁), t₀ ≤ τ → τ ≤ t →
      (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε t₀ x d₁ →
      (t : WithTop ℝ) < (τ : WithTop ℝ) + ε τ (φc τ t₀ x d₁) d₁ →
      φc t t₀ x d₁ = φc t τ (φc τ t₀ x d₁) d₁) ∧
    (∀ (t₀ τ : ℝ) (x : X) (d₁ : 𝒰₁), ε (t₀ + τ) x d₁ = ε t₀ x (shift τ d₁)) ∧
    (∀ (t₀ τ t : ℝ) (x : X) (d₁ : 𝒰₁), t₀ ≤ t →
      (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε (t₀ + τ) x d₁ →
      φc (t + τ) (t₀ + τ) x d₁ = φc t t₀ x (shift τ d₁))

/-- Definitional equality for `IsContinuousDynSysWithInputs`. -/
theorem isContinuousDynSysWithInputs_def {X U₁ 𝒰₁ : Type*} [TopologicalSpace X]
    (eval₁ : 𝒰₁ → ℝ → U₁) (shift : ℝ → 𝒰₁ → 𝒰₁)
    (φc : ℝ → ℝ → X → 𝒰₁ → X) (ε : ℝ → X → 𝒰₁ → WithTop ℝ) :
    IsContinuousDynSysWithInputs eval₁ shift φc ε =
      ((∀ t₀ : ℝ, ∀ x : X, ∀ d₁ : 𝒰₁, (0 : WithTop ℝ) < ε t₀ x d₁) ∧
        (∀ (t₀ : ℝ) (x : X) (d₁ : 𝒰₁),
          ContinuousOn (fun t ↦ φc t t₀ x d₁)
            {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε t₀ x d₁}) ∧
        (∀ (t : ℝ) (x : X) (d₁ : 𝒰₁), φc t t x d₁ = x) ∧
        (∀ (t₀ t : ℝ) (x : X) (d₁ d₁' : 𝒰₁), t₀ ≤ t →
          (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε t₀ x d₁ →
          (∀ s ∈ Icc t₀ t, eval₁ d₁ s = eval₁ d₁' s) → φc t t₀ x d₁ = φc t t₀ x d₁') ∧
        (∀ (t₀ τ t : ℝ) (x : X) (d₁ : 𝒰₁), t₀ ≤ τ → τ ≤ t →
          (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε t₀ x d₁ →
          (t : WithTop ℝ) < (τ : WithTop ℝ) + ε τ (φc τ t₀ x d₁) d₁ →
          φc t t₀ x d₁ = φc t τ (φc τ t₀ x d₁) d₁) ∧
        (∀ (t₀ τ : ℝ) (x : X) (d₁ : 𝒰₁), ε (t₀ + τ) x d₁ = ε t₀ x (shift τ d₁)) ∧
        (∀ (t₀ τ t : ℝ) (x : X) (d₁ : 𝒰₁), t₀ ≤ t →
          (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε (t₀ + τ) x d₁ →
          φc (t + τ) (t₀ + τ) x d₁ = φc t t₀ x (shift τ d₁))) :=
  rfl

namespace IsContinuousDynSysWithInputs

variable {X U₁ 𝒰₁ : Type*} [TopologicalSpace X]
  {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁}
  {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ}

theorem pos_horizon (h : IsContinuousDynSysWithInputs eval₁ shift φc ε)
    (t₀ : ℝ) (x : X) (d₁ : 𝒰₁) : (0 : WithTop ℝ) < ε t₀ x d₁ :=
  h.1 t₀ x d₁

theorem continuousOn_traj (h : IsContinuousDynSysWithInputs eval₁ shift φc ε)
    (t₀ : ℝ) (x : X) (d₁ : 𝒰₁) :
    ContinuousOn (fun t ↦ φc t t₀ x d₁)
      {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε t₀ x d₁} :=
  h.2.1 t₀ x d₁

theorem init (h : IsContinuousDynSysWithInputs eval₁ shift φc ε) (t : ℝ) (x : X) (d₁ : 𝒰₁) :
    φc t t x d₁ = x :=
  h.2.2.1 t x d₁

theorem causal (h : IsContinuousDynSysWithInputs eval₁ shift φc ε)
    {t₀ t : ℝ} {x : X} {d₁ d₁' : 𝒰₁} (ht : t₀ ≤ t)
    (hε : (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε t₀ x d₁)
    (heq : ∀ s ∈ Icc t₀ t, eval₁ d₁ s = eval₁ d₁' s) :
    φc t t₀ x d₁ = φc t t₀ x d₁' :=
  h.2.2.2.1 t₀ t x d₁ d₁' ht hε heq

theorem cocycle (h : IsContinuousDynSysWithInputs eval₁ shift φc ε)
    {t₀ τ t : ℝ} {x : X} {d₁ : 𝒰₁} (h1 : t₀ ≤ τ) (h2 : τ ≤ t)
    (hε₁ : (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε t₀ x d₁)
    (hε₂ : (t : WithTop ℝ) < (τ : WithTop ℝ) + ε τ (φc τ t₀ x d₁) d₁) :
    φc t t₀ x d₁ = φc t τ (φc τ t₀ x d₁) d₁ :=
  h.2.2.2.2.1 t₀ τ t x d₁ h1 h2 hε₁ hε₂

theorem shift_horizon (h : IsContinuousDynSysWithInputs eval₁ shift φc ε)
    (t₀ τ : ℝ) (x : X) (d₁ : 𝒰₁) : ε (t₀ + τ) x d₁ = ε t₀ x (shift τ d₁) :=
  h.2.2.2.2.2.1 t₀ τ x d₁

theorem shift_flow (h : IsContinuousDynSysWithInputs eval₁ shift φc ε)
    {t₀ t : ℝ} (τ : ℝ) {x : X} {d₁ : 𝒰₁} (ht : t₀ ≤ t)
    (hε : (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε (t₀ + τ) x d₁) :
    φc (t + τ) (t₀ + τ) x d₁ = φc t t₀ x (shift τ d₁) :=
  h.2.2.2.2.2.2 t₀ τ t x d₁ ht hε

/-- Time-shift reduction (`\eqref{GrPr}`): `φc t τ x d₁ = φc (t - τ) 0 x (shift τ d₁)`. -/
theorem flow_eq_shift (h : IsContinuousDynSysWithInputs eval₁ shift φc ε)
    {τ t : ℝ} {x : X} {d₁ : 𝒰₁} (hτ : τ ≤ t)
    (hε : (t : WithTop ℝ) < (τ : WithTop ℝ) + ε τ x d₁) :
    φc t τ x d₁ = φc (t - τ) 0 x (shift τ d₁) := by
  have hε0 : ((t - τ : ℝ) : WithTop ℝ) < (0 : WithTop ℝ) + ε (0 + τ) x d₁ := by
    rw [zero_add, zero_add]
    cases hε' : ε τ x d₁ with
    | top => exact WithTop.coe_lt_top (t - τ)
    | coe e =>
      rw [hε', ← WithTop.coe_add, WithTop.coe_lt_coe] at hε
      rw [WithTop.coe_lt_coe]
      linarith
  have hsh := h.shift_flow (t₀ := 0) (t := t - τ) τ (d₁ := d₁) (sub_nonneg.mpr hτ) hε0
  simpa only [sub_add_cancel, zero_add] using hsh

end IsContinuousDynSysWithInputs

end ContinuousDynSys

/-! ### 3. Impulsive Schedules, Impulsive Systems, and Discrete Subsystems -/

section ImpulsiveSystems

/-- Strictly increasing impulsive time sequence `τ : ℕ → ℝ` diverging to `+∞`. -/
def IsImpulsiveSchedule (τ : ℕ → ℝ) : Prop :=
  StrictMono τ ∧ Tendsto τ atTop atTop

/-- Definitional equality for `IsImpulsiveSchedule`. -/
theorem isImpulsiveSchedule_def (τ : ℕ → ℝ) :
    IsImpulsiveSchedule τ = (StrictMono τ ∧ Tendsto τ atTop atTop) :=
  rfl

@[simp, grind =]
theorem isImpulsiveSchedule_iff {τ : ℕ → ℝ} :
    IsImpulsiveSchedule τ ↔ StrictMono τ ∧ Tendsto τ atTop atTop :=
  Iff.rfl

theorem IsImpulsiveSchedule.exists_ge {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ) (t₀ : ℝ) :
    ∃ k : ℕ, t₀ ≤ τ k :=
  (hτ.2.eventually_ge_atTop t₀).exists

/-- Index `p(t₀) = min {k ∈ ℕ | t₀ ≤ τ k}` of the first impulsive instant at or after `t₀`. -/
def firstImpulseIdx (τ : ℕ → ℝ) (t₀ : ℝ) : ℕ :=
  by classical exact if h : ∃ k : ℕ, t₀ ≤ τ k then Nat.find h else 0

theorem le_tau_firstImpulseIdx {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ) (t₀ : ℝ) :
    t₀ ≤ τ (firstImpulseIdx τ t₀) := by
  classical
  have hex := hτ.exists_ge t₀
  simp only [firstImpulseIdx, hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem firstImpulseIdx_min {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ) {t₀ : ℝ} {k : ℕ}
    (hk : t₀ ≤ τ k) : firstImpulseIdx τ t₀ ≤ k := by
  classical
  have hex := hτ.exists_ge t₀
  simp only [firstImpulseIdx, hex, ↓reduceDIte]
  exact Nat.find_min' hex hk

theorem tau_lt_of_lt_firstImpulseIdx {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ) {t₀ : ℝ} {k : ℕ}
    (hk : k < firstImpulseIdx τ t₀) : τ k < t₀ := by
  classical
  have hex := hτ.exists_ge t₀
  simp only [firstImpulseIdx, hex, ↓reduceDIte] at hk
  exact lt_of_not_ge (Nat.find_min hex hk)

theorem firstImpulseIdx_eq_zero_iff {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ) (t₀ : ℝ) :
    firstImpulseIdx τ t₀ = 0 ↔ t₀ ≤ τ 0 := by
  refine ⟨fun h ↦ h ▸ le_tau_firstImpulseIdx hτ t₀, fun h ↦ ?_⟩
  exact Nat.eq_zero_of_le_zero (firstImpulseIdx_min hτ h)

theorem firstImpulseIdx_mono {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ) {t₀ t₁ : ℝ}
    (h : t₀ ≤ t₁) : firstImpulseIdx τ t₀ ≤ firstImpulseIdx τ t₁ :=
  firstImpulseIdx_min hτ (h.trans (le_tau_firstImpulseIdx hτ t₁))

theorem firstImpulseIdx_tau {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ) (k : ℕ) :
    firstImpulseIdx τ (τ k) = k :=
  le_antisymm (firstImpulseIdx_min hτ le_rfl)
    (by
      by_contra hlt
      exact absurd (hτ.1 (not_le.mp hlt)) (not_lt_of_ge (le_tau_firstImpulseIdx hτ (τ k))))

theorem firstImpulseIdx_eq_succ_of_Ioc {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ) {t : ℝ} {k : ℕ}
    (h1 : τ k < t) (h2 : t ≤ τ (k + 1)) : firstImpulseIdx τ t = k + 1 := by
  refine le_antisymm (firstImpulseIdx_min hτ h2) ?_
  by_contra hlt
  have hle : firstImpulseIdx τ t ≤ k := Nat.lt_succ_iff.mp (not_le.mp hlt)
  have htau : τ (firstImpulseIdx τ t) ≤ τ k := hτ.1.monotone hle
  linarith [le_tau_firstImpulseIdx hτ t]

/-- Impulsive dynamical system `Σ = (X, Σ_c, 𝒰₂, g, φ, E)` (Definition 2, `Σ₁`--`Σ₂`), relating
the impulsive evolution `φ` to `(φc, ε, g, τ)`. -/
def IsImpulsiveSystem {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*} [TopologicalSpace X]
    (eval₁ : 𝒰₁ → ℝ → U₁) (shift : ℝ → 𝒰₁ → 𝒰₁) (eval₂ : 𝒰₂ → ℕ → U₂)
    (φc : ℝ → ℝ → X → 𝒰₁ → X) (ε : ℝ → X → 𝒰₁ → WithTop ℝ)
    (g : X → U₂ → X) (τ : ℕ → ℝ) (φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X) : Prop :=
  IsContinuousDynSysWithInputs eval₁ shift φc ε ∧
    IsImpulsiveSchedule τ ∧
    (∀ t₀ x d₁, ((τ (firstImpulseIdx τ t₀) - t₀ : ℝ) : WithTop ℝ) < ε t₀ x d₁) ∧
    (∀ k x d₁, ((τ (k + 1) - τ k : ℝ) : WithTop ℝ) < ε (τ k) x d₁) ∧
    (∀ t₀ t x d₁ d₂, t₀ ≤ t → t ≤ τ (firstImpulseIdx τ t₀) →
      φ t t₀ x d₁ d₂ = φc t t₀ x d₁) ∧
    (∀ t₀ k t x d₁ d₂, firstImpulseIdx τ t₀ ≤ k → τ k < t → t ≤ τ (k + 1) →
      φ t t₀ x d₁ d₂ = φc t (τ k) (g (φ (τ k) t₀ x d₁ d₂) (eval₂ d₂ k)) d₁)

/-- Definitional equality for `IsImpulsiveSystem`. -/
theorem isImpulsiveSystem_def {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*} [TopologicalSpace X]
    (eval₁ : 𝒰₁ → ℝ → U₁) (shift : ℝ → 𝒰₁ → 𝒰₁) (eval₂ : 𝒰₂ → ℕ → U₂)
    (φc : ℝ → ℝ → X → 𝒰₁ → X) (ε : ℝ → X → 𝒰₁ → WithTop ℝ)
    (g : X → U₂ → X) (τ : ℕ → ℝ) (φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X) :
    IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ =
      (IsContinuousDynSysWithInputs eval₁ shift φc ε ∧
        IsImpulsiveSchedule τ ∧
        (∀ t₀ x d₁, ((τ (firstImpulseIdx τ t₀) - t₀ : ℝ) : WithTop ℝ) < ε t₀ x d₁) ∧
        (∀ k x d₁, ((τ (k + 1) - τ k : ℝ) : WithTop ℝ) < ε (τ k) x d₁) ∧
        (∀ t₀ t x d₁ d₂, t₀ ≤ t → t ≤ τ (firstImpulseIdx τ t₀) →
          φ t t₀ x d₁ d₂ = φc t t₀ x d₁) ∧
        (∀ t₀ k t x d₁ d₂, firstImpulseIdx τ t₀ ≤ k → τ k < t → t ≤ τ (k + 1) →
          φ t t₀ x d₁ d₂ = φc t (τ k) (g (φ (τ k) t₀ x d₁ d₂) (eval₂ d₂ k)) d₁)) :=
  rfl

/-- Post-jump state `φ(τ_k^+, t₀, x, d₁, d₂) := g(φ(τ_k, t₀, x, d₁, d₂), d₂(k))`. -/
def trajRight {X 𝒰₁ U₂ 𝒰₂ : Type*} (eval₂ : 𝒰₂ → ℕ → U₂) (g : X → U₂ → X)
    (τ : ℕ → ℝ) (φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X)
    (k : ℕ) (t₀ : ℝ) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) : X :=
  g (φ (τ k) t₀ x d₁ d₂) (eval₂ d₂ k)

/-- Definitional equality for `trajRight`. -/
theorem trajRight_def {X 𝒰₁ U₂ 𝒰₂ : Type*} (eval₂ : 𝒰₂ → ℕ → U₂) (g : X → U₂ → X)
    (τ : ℕ → ℝ) (φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X)
    (k : ℕ) (t₀ : ℝ) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    trajRight eval₂ g τ φ k t₀ x d₁ d₂ = g (φ (τ k) t₀ x d₁ d₂) (eval₂ d₂ k) :=
  rfl

/-- Discrete trajectory `φ_d(k, l, x, d₂)` (`k ≥ l`) for the discrete subsystem
`Σ_d = (X, g, φ_d, 𝒰₂)` (Definition 3). -/
def discreteTraj {X U₂ 𝒰₂ : Type*} (g : X → U₂ → X) (eval₂ : 𝒰₂ → ℕ → U₂)
    (k l : ℕ) (x : X) (d₂ : 𝒰₂) : X :=
  Nat.rec x (fun m acc ↦ g acc (eval₂ d₂ (l + m))) (k - l)

@[simp]
theorem discreteTraj_self {X U₂ 𝒰₂ : Type*} (g : X → U₂ → X) (eval₂ : 𝒰₂ → ℕ → U₂)
    (k : ℕ) (x : X) (d₂ : 𝒰₂) :
    discreteTraj g eval₂ k k x d₂ = x := by
  simp [discreteTraj]

theorem discreteTraj_succ {X U₂ 𝒰₂ : Type*} (g : X → U₂ → X) (eval₂ : 𝒰₂ → ℕ → U₂)
    {k l : ℕ} (hkl : l ≤ k) (x : X) (d₂ : 𝒰₂) :
    discreteTraj g eval₂ (k + 1) l x d₂ =
      g (discreteTraj g eval₂ k l x d₂) (eval₂ d₂ k) := by
  have hsub : k + 1 - l = (k - l) + 1 := by omega
  simp only [discreteTraj, hsub]
  congr 2
  omega

/-- Canonical recursive state sequence at jump times `τ k` starting from `t₀, x, d₁, d₂`. -/
def impulsiveJumpState {X 𝒰₁ U₂ 𝒰₂ : Type*} (eval₂ : 𝒰₂ → ℕ → U₂)
    (φc : ℝ → ℝ → X → 𝒰₁ → X) (g : X → U₂ → X) (τ : ℕ → ℝ)
    (t₀ : ℝ) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) : ℕ → X
  | 0 => if t₀ ≤ τ 0 then φc (τ 0) t₀ x d₁ else x
  | k + 1 =>
    if k + 1 ≤ firstImpulseIdx τ t₀ then
      φc (τ (k + 1)) t₀ x d₁
    else
      φc (τ (k + 1)) (τ k)
        (g (impulsiveJumpState eval₂ φc g τ t₀ x d₁ d₂ k) (eval₂ d₂ k)) d₁

/-- Canonical forward-complete impulsive trajectory `φ(t, t₀, x, d₁, d₂)` generated by
`(φc, g, τ)`. -/
def impulsiveTraj {X 𝒰₁ U₂ 𝒰₂ : Type*} (eval₂ : 𝒰₂ → ℕ → U₂)
    (φc : ℝ → ℝ → X → 𝒰₁ → X) (g : X → U₂ → X) (τ : ℕ → ℝ)
    (t t₀ : ℝ) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) : X :=
  if t ≤ τ (firstImpulseIdx τ t₀) then
    φc t t₀ x d₁
  else
    let k := firstImpulseIdx τ t - 1
    φc t (τ k) (g (impulsiveJumpState eval₂ φc g τ t₀ x d₁ d₂ k) (eval₂ d₂ k)) d₁

private lemma impulsiveJumpState_eq_impulsiveTraj {X 𝒰₁ U₂ 𝒰₂ : Type*} (eval₂ : 𝒰₂ → ℕ → U₂)
    (φc : ℝ → ℝ → X → 𝒰₁ → X) (g : X → U₂ → X) {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ)
    (t₀ : ℝ) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) {k : ℕ} (hk : firstImpulseIdx τ t₀ ≤ k) :
    impulsiveTraj eval₂ φc g τ (τ k) t₀ x d₁ d₂ =
      impulsiveJumpState eval₂ φc g τ t₀ x d₁ d₂ k := by
  by_cases hle : k = firstImpulseIdx τ t₀
  · subst hle
    simp only [impulsiveTraj, le_rfl, ↓reduceIte]
    cases hk0 : firstImpulseIdx τ t₀ with
    | zero =>
      have h0 : t₀ ≤ τ 0 := (firstImpulseIdx_eq_zero_iff hτ t₀).mp hk0
      simp [impulsiveJumpState, h0]
    | succ m =>
      simp [impulsiveJumpState, hk0]
  · have hlt : firstImpulseIdx τ t₀ < k := lt_of_le_of_ne hk (Ne.symm hle)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt)
    have hnot : ¬ (τ (m + 1) ≤ τ (firstImpulseIdx τ t₀)) :=
      not_le_of_gt (hτ.1 hlt)
    have hidx : firstImpulseIdx τ (τ (m + 1)) - 1 = m := by
      rw [firstImpulseIdx_tau hτ (m + 1)]; simp
    have hnotle : ¬ (m + 1 ≤ firstImpulseIdx τ t₀) := not_le_of_gt hlt
    simp [impulsiveTraj, hnot, hidx, impulsiveJumpState, hnotle]

/-- The canonical trajectory `impulsiveTraj` satisfies `IsImpulsiveSystem` whenever `(Σ_c)` and
`(Σ₁)` hold. -/
theorem isImpulsiveSystem_impulsiveTraj {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*} [TopologicalSpace X]
    {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {eval₂ : 𝒰₂ → ℕ → U₂}
    {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ} {g : X → U₂ → X} {τ : ℕ → ℝ}
    (hc : IsContinuousDynSysWithInputs eval₁ shift φc ε) (hτ : IsImpulsiveSchedule τ)
    (h1 : ∀ t₀ x d₁, ((τ (firstImpulseIdx τ t₀) - t₀ : ℝ) : WithTop ℝ) < ε t₀ x d₁)
    (h2 : ∀ k x d₁, ((τ (k + 1) - τ k : ℝ) : WithTop ℝ) < ε (τ k) x d₁) :
    IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ (impulsiveTraj eval₂ φc g τ) := by
  refine ⟨hc, hτ, h1, h2, ?_, ?_⟩
  · intro t₀ t x d₁ d₂ _ ht
    simp [impulsiveTraj, ht]
  · intro t₀ k t x d₁ d₂ hk htk1 htk2
    have hlt : τ (firstImpulseIdx τ t₀) < t :=
      lt_of_le_of_lt (hτ.1.monotone hk) htk1
    have hidx : firstImpulseIdx τ t - 1 = k := by
      rw [firstImpulseIdx_eq_succ_of_Ioc hτ htk1 htk2]; simp
    have hjump : impulsiveTraj eval₂ φc g τ (τ k) t₀ x d₁ d₂ =
        impulsiveJumpState eval₂ φc g τ t₀ x d₁ d₂ k :=
      impulsiveJumpState_eq_impulsiveTraj eval₂ φc g hτ t₀ x d₁ d₂ hk
    calc impulsiveTraj eval₂ φc g τ t t₀ x d₁ d₂
        = φc t (τ k) (g (impulsiveJumpState eval₂ φc g τ t₀ x d₁ d₂ k) (eval₂ d₂ k)) d₁ := by
          simp only [impulsiveTraj, not_le_of_gt hlt, ↓reduceIte, hidx]
      _ = φc t (τ k) (g (impulsiveTraj eval₂ φc g τ (τ k) t₀ x d₁ d₂) (eval₂ d₂ k)) d₁ := by
          rw [hjump]

namespace IsImpulsiveSystem

variable {X U₁ 𝒰₁ U₂ 𝒰₂ : Type*} [TopologicalSpace X]
  {eval₁ : 𝒰₁ → ℝ → U₁} {shift : ℝ → 𝒰₁ → 𝒰₁} {eval₂ : 𝒰₂ → ℕ → U₂}
  {φc : ℝ → ℝ → X → 𝒰₁ → X} {ε : ℝ → X → 𝒰₁ → WithTop ℝ}
  {g : X → U₂ → X} {τ : ℕ → ℝ} {φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X}

theorem cts (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ) :
    IsContinuousDynSysWithInputs eval₁ shift φc ε :=
  h.1

theorem schedule (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ) :
    IsImpulsiveSchedule τ :=
  h.2.1

theorem horizon_first (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (t₀ : ℝ) (x : X) (d₁ : 𝒰₁) :
    ((τ (firstImpulseIdx τ t₀) - t₀ : ℝ) : WithTop ℝ) < ε t₀ x d₁ :=
  h.2.2.1 t₀ x d₁

theorem horizon_step (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (k : ℕ) (x : X) (d₁ : 𝒰₁) :
    ((τ (k + 1) - τ k : ℝ) : WithTop ℝ) < ε (τ k) x d₁ :=
  h.2.2.2.1 k x d₁

theorem eq_flow_first (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    {t₀ t : ℝ} (ht₀ : t₀ ≤ t) (ht : t ≤ τ (firstImpulseIdx τ t₀))
    (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    φ t t₀ x d₁ d₂ = φc t t₀ x d₁ :=
  h.2.2.2.2.1 t₀ t x d₁ d₂ ht₀ ht

theorem eq_flow_step (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    {t₀ t : ℝ} {k : ℕ} (hk : firstImpulseIdx τ t₀ ≤ k)
    (h1 : τ k < t) (h2 : t ≤ τ (k + 1)) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    φ t t₀ x d₁ d₂ = φc t (τ k) (trajRight eval₂ g τ φ k t₀ x d₁ d₂) d₁ :=
  h.2.2.2.2.2 t₀ k t x d₁ d₂ hk h1 h2

theorem init (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (t₀ : ℝ) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    φ t₀ t₀ x d₁ d₂ = x := by
  rw [h.eq_flow_first le_rfl (le_tau_firstImpulseIdx h.schedule t₀), h.cts.init]

/-- Continuous-horizon upper bound for `t ∈ [t₀, τ (firstImpulseIdx τ t₀)]`. -/
theorem lt_horizon_first (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    {t₀ t : ℝ} (ht : t ≤ τ (firstImpulseIdx τ t₀)) (x : X) (d₁ : 𝒰₁) :
    (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ε t₀ x d₁ := by
  cases hε : ε t₀ x d₁ with
  | top => simp
  | coe e =>
    have hhor := h.horizon_first t₀ x d₁
    rw [hε, WithTop.coe_lt_coe] at hhor
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    linarith

/-- Continuous-horizon upper bound for `t ∈ [τ k, τ (k + 1)]`. -/
theorem lt_horizon_step (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    {k : ℕ} {t : ℝ} (ht : t ≤ τ (k + 1)) (x : X) (d₁ : 𝒰₁) :
    (t : WithTop ℝ) < (τ k : WithTop ℝ) + ε (τ k) x d₁ := by
  cases hε : ε (τ k) x d₁ with
  | top => simp
  | coe e =>
    have hhor := h.horizon_step k x d₁
    rw [hε, WithTop.coe_lt_coe] at hhor
    rw [← WithTop.coe_add, WithTop.coe_lt_coe]
    linarith

/-- Continuity of `φ(·, t₀, x, d₁, d₂)` on `[t₀, τ (firstImpulseIdx τ t₀)]`. -/
theorem continuousOn_first (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    (t₀ : ℝ) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    ContinuousOn (fun t ↦ φ t t₀ x d₁ d₂) (Icc t₀ (τ (firstImpulseIdx τ t₀))) := by
  have hcont := (h.cts.continuousOn_traj t₀ x d₁).mono
    fun t (ht : t ∈ Icc t₀ (τ (firstImpulseIdx τ t₀))) ↦ ⟨ht.1, h.lt_horizon_first ht.2 x d₁⟩
  exact hcont.congr fun t ht ↦ h.eq_flow_first ht.1 ht.2 x d₁ d₂

/-- Continuity of `φ(·, t₀, x, d₁, d₂)` on `(τ k, τ (k + 1)]` for `k ≥ p(t₀)`. -/
theorem continuousOn_step (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    {t₀ : ℝ} {k : ℕ} (hk : firstImpulseIdx τ t₀ ≤ k) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    ContinuousOn (fun t ↦ φ t t₀ x d₁ d₂) (Ioc (τ k) (τ (k + 1))) := by
  let xk := trajRight eval₂ g τ φ k t₀ x d₁ d₂
  have hcont := (h.cts.continuousOn_traj (τ k) xk d₁).mono
    fun t (ht : t ∈ Ioc (τ k) (τ (k + 1))) ↦ ⟨ht.1.le, h.lt_horizon_step ht.2 xk d₁⟩
  exact hcont.congr fun t ht ↦ h.eq_flow_step hk ht.1 ht.2 x d₁ d₂

/-- Right limit at a jump time: `lim_{t → τ_k^+} φ(t, t₀, x, d₁, d₂) = φ(τ_k^+, t₀, x, d₁, d₂)`. -/
theorem tendsto_traj_nhdsGT (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    {t₀ : ℝ} {k : ℕ} (hk : firstImpulseIdx τ t₀ ≤ k) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    Tendsto (fun t ↦ φ t t₀ x d₁ d₂) (𝓝[>] (τ k))
      (𝓝 (trajRight eval₂ g τ φ k t₀ x d₁ d₂)) := by
  let xk := trajRight eval₂ g τ φ k t₀ x d₁ d₂
  have hlt : (τ k : WithTop ℝ) < (τ k : WithTop ℝ) + ε (τ k) xk d₁ := by
    cases hε : ε (τ k) xk d₁ with
    | top => simp
    | coe e =>
      have hpos := h.cts.pos_horizon (τ k) xk d₁
      rw [hε, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hpos
      rw [← WithTop.coe_add, WithTop.coe_lt_coe]
      linarith
  have hcont := (h.cts.continuousOn_traj (τ k) xk d₁).continuousWithinAt ⟨le_rfl, hlt⟩
  change Tendsto (fun t ↦ φc t (τ k) xk d₁) _ (𝓝 (φc (τ k) (τ k) xk d₁)) at hcont
  rw [h.cts.init (τ k) xk d₁] at hcont
  have hmem : {t : ℝ | τ k ≤ t ∧ (t : WithTop ℝ) < (τ k : WithTop ℝ) + ε (τ k) xk d₁} ∈
      𝓝[>] (τ k) := by
    refine mem_nhdsWithin.mpr ⟨{t : ℝ | (t : WithTop ℝ) < (τ k : WithTop ℝ) + ε (τ k) xk d₁}, ?_,
      hlt, fun t ⟨ht1, ht2⟩ ↦ ⟨(Set.mem_Ioi.mp ht2).le, ht1⟩⟩
    cases hε : ε (τ k) xk d₁ with
    | top => simp
    | coe e =>
      have heq : {t : ℝ | (t : WithTop ℝ) < (τ k : WithTop ℝ) + (e : WithTop ℝ)} =
          Iio (τ k + e) := by
        ext t
        simp [← WithTop.coe_add]
      rw [heq]
      exact isOpen_Iio
  have htend : Tendsto (fun t ↦ φc t (τ k) xk d₁) (𝓝[>] (τ k)) (𝓝 xk) :=
    hcont.mono_left (nhdsWithin_le_iff.mpr hmem)
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (h.schedule.1 (Nat.lt_succ_self k))] with t ht
  exact (h.eq_flow_step hk ht.1 ht.2.le x d₁ d₂).symm

/-- Left limit at a jump time: `lim_{t → τ_k^-} φ(t, t₀, x, d₁, d₂) = φ(τ_k, t₀, x, d₁, d₂)`
whenever `t₀ < τ k`. -/
theorem tendsto_traj_nhdsLT (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    {t₀ : ℝ} {k : ℕ} (hk : t₀ < τ k) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    Tendsto (fun t ↦ φ t t₀ x d₁ d₂) (𝓝[<] (τ k)) (𝓝 (φ (τ k) t₀ x d₁ d₂)) := by
  have hk_ge : firstImpulseIdx τ t₀ ≤ k := firstImpulseIdx_min h.schedule hk.le
  rcases eq_or_lt_of_le hk_ge with rfl | hlt
  · have hcont := (h.continuousOn_first t₀ x d₁ d₂).continuousWithinAt ⟨hk.le, le_rfl⟩
    refine hcont.tendsto.mono_left ?_
    exact nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT hk) fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hlt)
    subst hm_eq
    have hm_ge : firstImpulseIdx τ t₀ ≤ m := Nat.lt_succ_iff.mp hlt
    have hcont := (h.continuousOn_step hm_ge x d₁ d₂).continuousWithinAt
      ⟨h.schedule.1 (Nat.lt_succ_self m), le_rfl⟩
    refine hcont.tendsto.mono_left ?_
    exact nhdsWithin_le_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT (h.schedule.1 (Nat.lt_succ_self m)))
        fun s hs ↦ ⟨hs.1, hs.2.le⟩)

/-- Uniqueness of forward trajectories satisfying `IsImpulsiveSystem` on `[t₀, ∞)`. -/
theorem traj_eq {φ₁ φ₂ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X}
    (h₁ : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ₁)
    (h₂ : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ₂)
    {t₀ t : ℝ} (ht₀ : t₀ ≤ t) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    φ₁ t t₀ x d₁ d₂ = φ₂ t t₀ x d₁ d₂ := by
  have hjump : ∀ k : ℕ, firstImpulseIdx τ t₀ ≤ k →
      φ₁ (τ k) t₀ x d₁ d₂ = φ₂ (τ k) t₀ x d₁ d₂ := by
    intro k hk
    induction k with
    | zero =>
      have hk0 : firstImpulseIdx τ t₀ = 0 := Nat.le_zero.mp hk
      have hle : τ 0 ≤ τ (firstImpulseIdx τ t₀) := by rw [hk0]
      have ht0 : t₀ ≤ τ 0 := (firstImpulseIdx_eq_zero_iff h₁.schedule t₀).mp hk0
      rw [h₁.eq_flow_first ht0 hle, h₂.eq_flow_first ht0 hle]
    | succ m ih =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hle : τ (m + 1) ≤ τ (firstImpulseIdx τ t₀) := by rw [heq]
        have ht0 : t₀ ≤ τ (m + 1) := by
          rw [← heq]; exact le_tau_firstImpulseIdx h₁.schedule t₀
        rw [h₁.eq_flow_first ht0 hle, h₂.eq_flow_first ht0 hle]
      · have hm : firstImpulseIdx τ t₀ ≤ m := Nat.lt_succ_iff.mp hlt
        have hstep := h₁.schedule.1 (Nat.lt_succ_self m)
        rw [h₁.eq_flow_step hm hstep le_rfl, h₂.eq_flow_step hm hstep le_rfl]
        simp only [trajRight, ih hm]
  rcases le_or_gt t (τ (firstImpulseIdx τ t₀)) with ht | ht
  · rw [h₁.eq_flow_first ht₀ ht, h₂.eq_flow_first ht₀ ht]
  · have hne0 : firstImpulseIdx τ t ≠ 0 := by
      intro h0
      have hle0 : firstImpulseIdx τ t ≤ firstImpulseIdx τ t₀ := by rw [h0]; exact Nat.zero_le _
      have htau : τ (firstImpulseIdx τ t) ≤ τ (firstImpulseIdx τ t₀) :=
        h₁.schedule.1.monotone hle0
      linarith [le_tau_firstImpulseIdx h₁.schedule t]
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    have ht1 : τ k < t := tau_lt_of_lt_firstImpulseIdx h₁.schedule (by rw [hk_eq]; simp)
    have ht2 : t ≤ τ (k + 1) := by
      have := le_tau_firstImpulseIdx h₁.schedule t
      rwa [hk_eq] at this
    have hk_ge : firstImpulseIdx τ t₀ ≤ k := by
      by_contra hlt
      have hle : τ (k + 1) ≤ τ (firstImpulseIdx τ t₀) :=
        h₁.schedule.1.monotone (Nat.succ_le_of_lt (not_le.mp hlt))
      linarith
    rw [h₁.eq_flow_step hk_ge ht1 ht2, h₂.eq_flow_step hk_ge ht1 ht2]
    simp only [trajRight, hjump k hk_ge]

/-- Semigroup transition property (`\eqref{TrPr}`): for `t₀ ≤ s ≤ t`,
`φ t t₀ x d₁ d₂ = φ t s (φ s t₀ x d₁ d₂) d₁ d₂`. -/
theorem traj_trans (h : IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ)
    {t₀ s t : ℝ} (hts : t₀ ≤ s) (hst : s ≤ t) (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) :
    φ t t₀ x d₁ d₂ = φ t s (φ s t₀ x d₁ d₂) d₁ d₂ := by
  have hjump : ∀ k : ℕ, firstImpulseIdx τ s ≤ k →
      φ (τ k) t₀ x d₁ d₂ = φ (τ k) s (φ s t₀ x d₁ d₂) d₁ d₂ := by
    intro k hk
    induction k with
    | zero =>
      have hk0 : firstImpulseIdx τ s = 0 := Nat.le_zero.mp hk
      have hs0 : s ≤ τ 0 := (firstImpulseIdx_eq_zero_iff h.schedule s).mp hk0
      have ht0 : t₀ ≤ τ 0 := hts.trans hs0
      have hp0 : firstImpulseIdx τ t₀ = 0 := (firstImpulseIdx_eq_zero_iff h.schedule t₀).mpr ht0
      rw [h.eq_flow_first ht0 (by rw [hp0]), h.eq_flow_first hs0 (by rw [hk0]),
        h.eq_flow_first hts (by rw [hp0]; exact hs0)]
      exact h.cts.cocycle hts hs0 (h.lt_horizon_first (by rw [hp0]) x d₁)
        (h.lt_horizon_first (by rw [hk0]) (φc s t₀ x d₁) d₁)
    | succ m ih =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · have hs_le : s ≤ τ (m + 1) := by rw [← heq]; exact le_tau_firstImpulseIdx h.schedule s
        have ht_le : t₀ ≤ τ (m + 1) := hts.trans hs_le
        rw [h.eq_flow_first hs_le (by rw [heq])]
        rcases le_or_gt s (τ (firstImpulseIdx τ t₀)) with hs_first | hs_after
        · have heq_idx : firstImpulseIdx τ s = firstImpulseIdx τ t₀ :=
            le_antisymm (firstImpulseIdx_min h.schedule hs_first)
              (firstImpulseIdx_mono h.schedule hts)
          have hp_eq : firstImpulseIdx τ t₀ = m + 1 := by rw [← heq_idx, heq]
          rw [h.eq_flow_first ht_le (by rw [hp_eq]),
            h.eq_flow_first hts (by rw [hp_eq]; exact hs_le)]
          exact h.cts.cocycle hts hs_le (h.lt_horizon_first (by rw [hp_eq]) x d₁)
            (h.lt_horizon_first (by rw [heq]) (φc s t₀ x d₁) d₁)
        · have hs_idx_eq : firstImpulseIdx τ s = m + 1 := heq
          have hm_lt_s : τ m < s :=
            tau_lt_of_lt_firstImpulseIdx h.schedule (by rw [hs_idx_eq]; simp)
          have hm_ge_t₀ : firstImpulseIdx τ t₀ ≤ m := by
            by_contra hlt'
            have hle : τ (m + 1) ≤ τ (firstImpulseIdx τ t₀) :=
              h.schedule.1.monotone (Nat.succ_le_of_lt (not_le.mp hlt'))
            linarith
          rw [h.eq_flow_step hm_ge_t₀ (h.schedule.1 (Nat.lt_succ_self m)) le_rfl,
            h.eq_flow_step hm_ge_t₀ hm_lt_s hs_le]
          exact h.cts.cocycle hm_lt_s.le hs_le
            (h.lt_horizon_step le_rfl (trajRight eval₂ g τ φ m t₀ x d₁ d₂) d₁)
            (h.lt_horizon_first (by rw [hs_idx_eq])
              (φc s (τ m) (trajRight eval₂ g τ φ m t₀ x d₁ d₂) d₁) d₁)
      · have hm : firstImpulseIdx τ s ≤ m := Nat.lt_succ_iff.mp hlt
        have hm_t₀ : firstImpulseIdx τ t₀ ≤ m := (firstImpulseIdx_mono h.schedule hts).trans hm
        have hstep := h.schedule.1 (Nat.lt_succ_self m)
        rw [h.eq_flow_step hm_t₀ hstep le_rfl, h.eq_flow_step hm hstep le_rfl]
        simp only [trajRight, ih hm]
  rcases le_or_gt t (τ (firstImpulseIdx τ s)) with ht_s | ht_s
  · rw [h.eq_flow_first hst ht_s]
    rcases le_or_gt s (τ (firstImpulseIdx τ t₀)) with hs_first | hs_after
    · have heq_idx : firstImpulseIdx τ s = firstImpulseIdx τ t₀ :=
        le_antisymm (firstImpulseIdx_min h.schedule hs_first) (firstImpulseIdx_mono h.schedule hts)
      have ht_first : t ≤ τ (firstImpulseIdx τ t₀) := by rw [← heq_idx]; exact ht_s
      rw [h.eq_flow_first (hts.trans hst) ht_first, h.eq_flow_first hts hs_first]
      exact h.cts.cocycle hts hst (h.lt_horizon_first ht_first x d₁)
        (h.lt_horizon_first ht_s (φc s t₀ x d₁) d₁)
    · have hs_idx_ge : firstImpulseIdx τ t₀ < firstImpulseIdx τ s := by
        by_contra hle
        have := h.schedule.1.monotone (not_lt.mp hle)
        linarith
      obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hs_idx_ge)
      have hm_lt_s : τ m < s := tau_lt_of_lt_firstImpulseIdx h.schedule (by rw [hm_eq]; simp)
      have hs_le : s ≤ τ (m + 1) := by
        have := le_tau_firstImpulseIdx h.schedule s
        rwa [hm_eq] at this
      have ht_le : t ≤ τ (m + 1) := by rwa [hm_eq] at ht_s
      have hm_ge_t₀ : firstImpulseIdx τ t₀ ≤ m := by
        rw [hm_eq] at hs_idx_ge; exact Nat.lt_succ_iff.mp hs_idx_ge
      rw [h.eq_flow_step hm_ge_t₀ (lt_of_lt_of_le hm_lt_s hst) ht_le,
        h.eq_flow_step hm_ge_t₀ hm_lt_s hs_le]
      exact h.cts.cocycle hm_lt_s.le hst
        (h.lt_horizon_step ht_le (trajRight eval₂ g τ φ m t₀ x d₁ d₂) d₁)
        (h.lt_horizon_first ht_s (φc s (τ m) (trajRight eval₂ g τ φ m t₀ x d₁ d₂) d₁) d₁)
  · have hne0 : firstImpulseIdx τ t ≠ 0 := by
      intro h0
      have ht0 : t ≤ τ 0 := by
        have := le_tau_firstImpulseIdx h.schedule t
        rwa [h0] at this
      have h0s : τ 0 ≤ τ (firstImpulseIdx τ s) := h.schedule.1.monotone (Nat.zero_le _)
      linarith
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    have ht1 : τ k < t := tau_lt_of_lt_firstImpulseIdx h.schedule (by rw [hk_eq]; simp)
    have ht2 : t ≤ τ (k + 1) := by
      have := le_tau_firstImpulseIdx h.schedule t
      rwa [hk_eq] at this
    have hk_ge_s : firstImpulseIdx τ s ≤ k := by
      by_contra hlt
      have hle : τ (k + 1) ≤ τ (firstImpulseIdx τ s) :=
        h.schedule.1.monotone (Nat.succ_le_of_lt (not_le.mp hlt))
      linarith
    have hk_ge_t₀ : firstImpulseIdx τ t₀ ≤ k := (firstImpulseIdx_mono h.schedule hts).trans hk_ge_s
    rw [h.eq_flow_step hk_ge_t₀ ht1 ht2, h.eq_flow_step hk_ge_s ht1 ht2]
    simp only [trajRight, hjump k hk_ge_s]

end IsImpulsiveSystem

end ImpulsiveSystems

/-! ### 4. Growth Assumption, ISS, Lie Derivatives, and ISS-Lyapunov Functions -/

section StabilityAndLyapunov

/-- Assumption 1 (`\eqref{1.2}`--`\eqref{1.3}`): finite-horizon $\mathcal{K}_\infty$ growth bounds
for `φc` and `g`. -/
def SatisfiesGrowthAssumption {X 𝒰₁ U₂ : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup 𝒰₁] [NormedAddCommGroup U₂]
    (φc : ℝ → ℝ → X → 𝒰₁ → X) (g : X → U₂ → X) : Prop :=
  (∀ τ : ℝ, 0 ≤ τ → ∃ ξτ ητ : ℝ → ℝ, ODE.IsClassKInf ξτ ∧ ODE.IsClassKInf ητ ∧
    ∀ t ∈ Icc 0 τ, ∀ (x : X) (d₁ : 𝒰₁), ‖φc t 0 x d₁‖ ≤ ξτ ‖x‖ + ητ ‖d₁‖) ∧
    (∃ ξ η : ℝ → ℝ, ODE.IsClassKInf ξ ∧ ODE.IsClassKInf η ∧
      ∀ (x : X) (μ : U₂), ‖g x μ‖ ≤ ξ ‖x‖ + η ‖μ‖)

/-- Definitional equality for `SatisfiesGrowthAssumption`. -/
theorem satisfiesGrowthAssumption_def {X 𝒰₁ U₂ : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup 𝒰₁] [NormedAddCommGroup U₂]
    (φc : ℝ → ℝ → X → 𝒰₁ → X) (g : X → U₂ → X) :
    SatisfiesGrowthAssumption φc g =
      ((∀ τ : ℝ, 0 ≤ τ → ∃ ξτ ητ : ℝ → ℝ, ODE.IsClassKInf ξτ ∧ ODE.IsClassKInf ητ ∧
        ∀ t ∈ Icc 0 τ, ∀ (x : X) (d₁ : 𝒰₁), ‖φc t 0 x d₁‖ ≤ ξτ ‖x‖ + ητ ‖d₁‖) ∧
        (∃ ξ η : ℝ → ℝ, ODE.IsClassKInf ξ ∧ ODE.IsClassKInf η ∧
          ∀ (x : X) (μ : U₂), ‖g x μ‖ ≤ ξ ‖x‖ + η ‖μ‖)) :=
  rfl

/-- Input-to-state stability (ISS) of an impulsive system (Definition 4, `\eqref{2.1}`):
for every `t₀ : ℝ`, there exist `β_{t₀} ∈ 𝒦ℒ` and `γ_{t₀} ∈ 𝒦_∞` such that for all `x`, `d₁`,
`d₂`, and `t ≥ t₀`, `‖φ t t₀ x d₁ d₂‖ ≤ β_{t₀} ‖x‖ (t - t₀) + γ_{t₀} (max ‖d₁‖ ‖d₂‖)`. -/
def IsImpulsiveISS {X 𝒰₁ 𝒰₂ : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup 𝒰₁] [NormedAddCommGroup 𝒰₂]
    (φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X) : Prop :=
  ∀ t₀ : ℝ, ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ ODE.IsClassKInf γ ∧
    ∀ (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) (t : ℝ), t₀ ≤ t →
      ‖φ t t₀ x d₁ d₂‖ ≤ β ‖x‖ (t - t₀) + γ (max ‖d₁‖ ‖d₂‖)

/-- Definitional equality for `IsImpulsiveISS`. -/
theorem isImpulsiveISS_def {X 𝒰₁ 𝒰₂ : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup 𝒰₁] [NormedAddCommGroup 𝒰₂]
    (φ : ℝ → ℝ → X → 𝒰₁ → 𝒰₂ → X) :
    IsImpulsiveISS φ =
      (∀ t₀ : ℝ, ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ), IsClassKL β ∧ ODE.IsClassKInf γ ∧
        ∀ (x : X) (d₁ : 𝒰₁) (d₂ : 𝒰₂) (t : ℝ), t₀ ≤ t →
          ‖φ t t₀ x d₁ d₂‖ ≤ β ‖x‖ (t - t₀) + γ (max ‖d₁‖ ‖d₂‖)) :=
  rfl

/-- Lie derivative `V̇(x, ξ)` of `V : X → ℝ` along `φc` at `(x, ξ)` (Definition 5). -/
def HasLieDerivAt {X U₁ 𝒰₁ : Type*} (constSig : U₁ → 𝒰₁)
    (φc : ℝ → ℝ → X → 𝒰₁ → X) (V : X → ℝ) (x : X) (ξ : U₁) (dv : ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ (V (φc t 0 x (constSig ξ)) - V x) / t) (𝓝[>] 0) (𝓝 dv)

/-- Definitional equality for `HasLieDerivAt`. -/
theorem hasLieDerivAt_def {X U₁ 𝒰₁ : Type*} (constSig : U₁ → 𝒰₁)
    (φc : ℝ → ℝ → X → 𝒰₁ → X) (V : X → ℝ) (x : X) (ξ : U₁) (dv : ℝ) :
    HasLieDerivAt constSig φc V x ξ dv =
      Tendsto (fun t : ℝ ↦ (V (φc t 0 x (constSig ξ)) - V x) / t) (𝓝[>] 0) (𝓝 dv) :=
  rfl

/-- ISS-Lyapunov and Chetaev pair `(V, W)` for `(φc, g)` with comparison functions
`(α₁, α₂, χ, φ₁, φ₂, ψ₁, ψ₂)` (Definition 6, `\eqref{2.2}`--`\eqref{W-dot}` with trajectory
right-hand derivatives `HasDerivWithinAt ... (Ioi t) t` and sharp Chetaev boundary guard
`φc t 0 x d₁ ≠ 0` on `W = 0`). -/
def IsISSLyapunovFunction {X U₁ 𝒰₁ U₂ : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]
    (eval₁ : 𝒰₁ → ℝ → U₁) (φc : ℝ → ℝ → X → 𝒰₁ → X) (ε : ℝ → X → 𝒰₁ → WithTop ℝ)
    (g : X → U₂ → X) (V W : X → ℝ)
    (α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  Continuous V ∧ Continuous W ∧ W 0 = 0 ∧
    {x : X | 0 ≤ W x}.Nonempty ∧ {x : X | W x ≤ 0}.Nonempty ∧
    ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf χ ∧
    IsClassP φ₁ ∧ IsClassP φ₂ ∧ IsClassP ψ₁ ∧ IsClassP ψ₂ ∧
    (∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
    (∀ (x₀ : X) (d₁ : 𝒰₁) (T : ℝ), 0 < T → (T : WithTop ℝ) < ε 0 x₀ d₁ →
      ContinuousOn (fun t ↦ V (φc t 0 x₀ d₁)) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ W (φc t 0 x₀ d₁)) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, ∃ v' w' : ℝ,
        HasDerivWithinAt (fun s ↦ V (φc s 0 x₀ d₁)) v' (Ioi t) t ∧
        HasDerivWithinAt (fun s ↦ W (φc s 0 x₀ d₁)) w' (Ioi t) t ∧
        (W (φc t 0 x₀ d₁) ≤ 0 → χ ‖eval₁ d₁ t‖ ≤ ‖φc t 0 x₀ d₁‖ →
          v' ≤ -φ₁ (V (φc t 0 x₀ d₁))) ∧
        (0 ≤ W (φc t 0 x₀ d₁) → χ ‖eval₁ d₁ t‖ ≤ ‖φc t 0 x₀ d₁‖ →
          v' ≤ φ₂ (V (φc t 0 x₀ d₁))) ∧
        (W (φc t 0 x₀ d₁) = 0 → φc t 0 x₀ d₁ ≠ 0 → χ ‖eval₁ d₁ t‖ ≤ ‖φc t 0 x₀ d₁‖ →
          0 < w')) ∧
    (∀ (x : X) (μ : U₂), W x ≤ 0 → χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₁ (V x)) ∧
    (∀ (x : X) (μ : U₂), 0 ≤ W x → χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₂ (V x))

/-- Definitional equality for `IsISSLyapunovFunction`. -/
theorem isISSLyapunovFunction_def {X U₁ 𝒰₁ U₂ : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]
    (eval₁ : 𝒰₁ → ℝ → U₁) (φc : ℝ → ℝ → X → 𝒰₁ → X) (ε : ℝ → X → 𝒰₁ → WithTop ℝ)
    (g : X → U₂ → X) (V W : X → ℝ)
    (α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ) :
    IsISSLyapunovFunction eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ =
      (Continuous V ∧ Continuous W ∧ W 0 = 0 ∧
        {x : X | 0 ≤ W x}.Nonempty ∧ {x : X | W x ≤ 0}.Nonempty ∧
        ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf χ ∧
        IsClassP φ₁ ∧ IsClassP φ₂ ∧ IsClassP ψ₁ ∧ IsClassP ψ₂ ∧
        (∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
        (∀ (x₀ : X) (d₁ : 𝒰₁) (T : ℝ), 0 < T → (T : WithTop ℝ) < ε 0 x₀ d₁ →
          ContinuousOn (fun t ↦ V (φc t 0 x₀ d₁)) (Icc 0 T) ∧
          ContinuousOn (fun t ↦ W (φc t 0 x₀ d₁)) (Icc 0 T) ∧
          ∀ t ∈ Ioo 0 T, ∃ v' w' : ℝ,
            HasDerivWithinAt (fun s ↦ V (φc s 0 x₀ d₁)) v' (Ioi t) t ∧
            HasDerivWithinAt (fun s ↦ W (φc s 0 x₀ d₁)) w' (Ioi t) t ∧
            (W (φc t 0 x₀ d₁) ≤ 0 → χ ‖eval₁ d₁ t‖ ≤ ‖φc t 0 x₀ d₁‖ →
              v' ≤ -φ₁ (V (φc t 0 x₀ d₁))) ∧
            (0 ≤ W (φc t 0 x₀ d₁) → χ ‖eval₁ d₁ t‖ ≤ ‖φc t 0 x₀ d₁‖ →
              v' ≤ φ₂ (V (φc t 0 x₀ d₁))) ∧
            (W (φc t 0 x₀ d₁) = 0 → φc t 0 x₀ d₁ ≠ 0 → χ ‖eval₁ d₁ t‖ ≤ ‖φc t 0 x₀ d₁‖ →
              0 < w')) ∧
        (∀ (x : X) (μ : U₂), W x ≤ 0 → χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₁ (V x)) ∧
        (∀ (x : X) (μ : U₂), 0 ≤ W x → χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₂ (V x))) :=
  rfl

/-- Literal constant-input formulation of Definitions 5--6 (`ISS-2.tex:322`), requiring only
pointwise right-hand Lie derivatives `HasLieDerivAt` along constant inputs `constSig ξ` for all
`(x, ξ) ∈ X × U₁` (with the `x ≠ 0` Chetaev boundary guard); insufficient for Lemma 1 without
trajectory regularity (`hasLieDerivAt_insufficient_counterexample`). -/
def IsConstantInputLieLyapunovFunction {X U₁ 𝒰₁ U₂ : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]
    (constSig : U₁ → 𝒰₁) (φc : ℝ → ℝ → X → 𝒰₁ → X) (g : X → U₂ → X) (V W : X → ℝ)
    (α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  Continuous V ∧ Continuous W ∧ W 0 = 0 ∧
    {x : X | 0 ≤ W x}.Nonempty ∧ {x : X | W x ≤ 0}.Nonempty ∧
    ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf χ ∧
    IsClassP φ₁ ∧ IsClassP φ₂ ∧ IsClassP ψ₁ ∧ IsClassP ψ₂ ∧
    (∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
    (∀ (x : X) (ξ : U₁), ∃ v' w' : ℝ,
      HasLieDerivAt constSig φc V x ξ v' ∧
      HasLieDerivAt constSig φc W x ξ w' ∧
      (W x ≤ 0 → χ ‖ξ‖ ≤ ‖x‖ → v' ≤ -φ₁ (V x)) ∧
      (0 ≤ W x → χ ‖ξ‖ ≤ ‖x‖ → v' ≤ φ₂ (V x)) ∧
      (W x = 0 → x ≠ 0 → χ ‖ξ‖ ≤ ‖x‖ → 0 < w')) ∧
    (∀ (x : X) (μ : U₂), W x ≤ 0 → χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₁ (V x)) ∧
    (∀ (x : X) (μ : U₂), 0 ≤ W x → χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₂ (V x))

/-- Definitional equality for `IsConstantInputLieLyapunovFunction`. -/
theorem isConstantInputLieLyapunovFunction_def {X U₁ 𝒰₁ U₂ : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]
    (constSig : U₁ → 𝒰₁) (φc : ℝ → ℝ → X → 𝒰₁ → X) (g : X → U₂ → X) (V W : X → ℝ)
    (α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ) :
    IsConstantInputLieLyapunovFunction constSig φc g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ =
      (Continuous V ∧ Continuous W ∧ W 0 = 0 ∧
        {x : X | 0 ≤ W x}.Nonempty ∧ {x : X | W x ≤ 0}.Nonempty ∧
        ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf χ ∧
        IsClassP φ₁ ∧ IsClassP φ₂ ∧ IsClassP ψ₁ ∧ IsClassP ψ₂ ∧
        (∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
        (∀ (x : X) (ξ : U₁), ∃ v' w' : ℝ,
          HasLieDerivAt constSig φc V x ξ v' ∧
          HasLieDerivAt constSig φc W x ξ w' ∧
          (W x ≤ 0 → χ ‖ξ‖ ≤ ‖x‖ → v' ≤ -φ₁ (V x)) ∧
          (0 ≤ W x → χ ‖ξ‖ ≤ ‖x‖ → v' ≤ φ₂ (V x)) ∧
          (W x = 0 → x ≠ 0 → χ ‖ξ‖ ≤ ‖x‖ → 0 < w')) ∧
        (∀ (x : X) (μ : U₂), W x ≤ 0 → χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₁ (V x)) ∧
        (∀ (x : X) (μ : U₂), 0 ≤ W x → χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₂ (V x))) :=
  rfl

/-- Literal source Chetaev condition `\eqref{W-dot}` (`ISS-2.tex:355`) for right-hand
trajectory derivatives: restricts the positivity condition `0 < w'` to disturbances nonzero on
`𝓝[>] t` (`∀ᶠ s in 𝓝[>] t, eval₁ d₁ s ≠ 0 ∧ χ ‖eval₁ d₁ s‖ ≤ ‖φc t 0 x₀ d₁‖`) rather than
nonzero states `x ≠ 0` (used to formalize `literalWdot_counterexample`; see
`Papers/arxiv_2106_11224/README.md` `## Formalization Notes`). -/
def IsLiteralWdot {X U₁ 𝒰₁ U₂ : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]
    (eval₁ : 𝒰₁ → ℝ → U₁) (φc : ℝ → ℝ → X → 𝒰₁ → X) (ε : ℝ → X → 𝒰₁ → WithTop ℝ)
    (g : X → U₂ → X) (V W : X → ℝ)
    (α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ) : Prop :=
  Continuous V ∧ Continuous W ∧ W 0 = 0 ∧
    {x : X | 0 ≤ W x}.Nonempty ∧ {x : X | W x ≤ 0}.Nonempty ∧
    ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf χ ∧
    IsClassP φ₁ ∧ IsClassP φ₂ ∧ IsClassP ψ₁ ∧ IsClassP ψ₂ ∧
    (∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
    (∀ (x₀ : X) (d₁ : 𝒰₁) (T : ℝ), 0 < T → (T : WithTop ℝ) < ε 0 x₀ d₁ →
      ContinuousOn (fun t ↦ V (φc t 0 x₀ d₁)) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ W (φc t 0 x₀ d₁)) (Icc 0 T) ∧
      ∀ t ∈ Ioo 0 T, ∃ v' w' : ℝ,
        HasDerivWithinAt (fun s ↦ V (φc s 0 x₀ d₁)) v' (Ioi t) t ∧
        HasDerivWithinAt (fun s ↦ W (φc s 0 x₀ d₁)) w' (Ioi t) t ∧
        (W (φc t 0 x₀ d₁) ≤ 0 → χ ‖eval₁ d₁ t‖ ≤ ‖φc t 0 x₀ d₁‖ →
          v' ≤ -φ₁ (V (φc t 0 x₀ d₁))) ∧
        (0 ≤ W (φc t 0 x₀ d₁) → χ ‖eval₁ d₁ t‖ ≤ ‖φc t 0 x₀ d₁‖ →
          v' ≤ φ₂ (V (φc t 0 x₀ d₁))) ∧
        (W (φc t 0 x₀ d₁) = 0 →
          (∀ᶠ s in 𝓝[>] t, eval₁ d₁ s ≠ 0 ∧ χ ‖eval₁ d₁ s‖ ≤ ‖φc t 0 x₀ d₁‖) → 0 < w')) ∧
    (∀ (x : X) (μ : U₂), W x ≤ 0 → χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₁ (V x)) ∧
    (∀ (x : X) (μ : U₂), 0 ≤ W x → χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₂ (V x))

/-- Definitional equality for `IsLiteralWdot`. -/
theorem isLiteralWdot_def {X U₁ 𝒰₁ U₂ : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup U₁] [NormedAddCommGroup U₂]
    (eval₁ : 𝒰₁ → ℝ → U₁) (φc : ℝ → ℝ → X → 𝒰₁ → X) (ε : ℝ → X → 𝒰₁ → WithTop ℝ)
    (g : X → U₂ → X) (V W : X → ℝ)
    (α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ) :
    IsLiteralWdot eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ =
      (Continuous V ∧ Continuous W ∧ W 0 = 0 ∧
        {x : X | 0 ≤ W x}.Nonempty ∧ {x : X | W x ≤ 0}.Nonempty ∧
        ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf χ ∧
        IsClassP φ₁ ∧ IsClassP φ₂ ∧ IsClassP ψ₁ ∧ IsClassP ψ₂ ∧
        (∀ x : X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
        (∀ (x₀ : X) (d₁ : 𝒰₁) (T : ℝ), 0 < T → (T : WithTop ℝ) < ε 0 x₀ d₁ →
          ContinuousOn (fun t ↦ V (φc t 0 x₀ d₁)) (Icc 0 T) ∧
          ContinuousOn (fun t ↦ W (φc t 0 x₀ d₁)) (Icc 0 T) ∧
          ∀ t ∈ Ioo 0 T, ∃ v' w' : ℝ,
            HasDerivWithinAt (fun s ↦ V (φc s 0 x₀ d₁)) v' (Ioi t) t ∧
            HasDerivWithinAt (fun s ↦ W (φc s 0 x₀ d₁)) w' (Ioi t) t ∧
            (W (φc t 0 x₀ d₁) ≤ 0 → χ ‖eval₁ d₁ t‖ ≤ ‖φc t 0 x₀ d₁‖ →
              v' ≤ -φ₁ (V (φc t 0 x₀ d₁))) ∧
            (0 ≤ W (φc t 0 x₀ d₁) → χ ‖eval₁ d₁ t‖ ≤ ‖φc t 0 x₀ d₁‖ →
              v' ≤ φ₂ (V (φc t 0 x₀ d₁))) ∧
            (W (φc t 0 x₀ d₁) = 0 →
              (∀ᶠ s in 𝓝[>] t, eval₁ d₁ s ≠ 0 ∧ χ ‖eval₁ d₁ s‖ ≤ ‖φc t 0 x₀ d₁‖) → 0 < w')) ∧
        (∀ (x : X) (μ : U₂), W x ≤ 0 → χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₁ (V x)) ∧
        (∀ (x : X) (μ : U₂), 0 ≤ W x → χ ‖μ‖ ≤ ‖x‖ → V (g x μ) ≤ ψ₂ (V x))) :=
  rfl

/-- Intended-domain non-vacuity check: planar exponential flow with contractive jump satisfies
`IsImpulsiveSystem` and `SatisfiesGrowthAssumption` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem impulsiveSystem_nonvacuity_witness :
    let X := EuclideanSpace ℝ (Fin 2)
    let eval₁ : BoundedContinuousFunction ℝ ℝ → ℝ → ℝ := fun d t ↦ d t
    let shift : ℝ → BoundedContinuousFunction ℝ ℝ → BoundedContinuousFunction ℝ ℝ :=
      fun τ d ↦ ⟨⟨fun t ↦ d (t + τ), d.continuous.comp (continuous_id.add continuous_const)⟩,
        ⟨2 * ‖d‖, fun x y ↦ by
          have hx := d.norm_coe_le_norm (x + τ)
          have hy := d.norm_coe_le_norm (y + τ)
          rw [Real.dist_eq]
          calc |d (x + τ) - d (y + τ)| ≤ |d (x + τ)| + |d (y + τ)| := abs_sub _ _
            _ ≤ ‖d‖ + ‖d‖ := add_le_add hx hy
            _ = 2 * ‖d‖ := by ring⟩⟩
    let φc : ℝ → ℝ → X → BoundedContinuousFunction ℝ ℝ → X :=
      fun t t₀ x _ ↦ !₂[Real.exp (-(t - t₀)) * x 0, Real.exp (-(t - t₀)) * x 1]
    let ε : ℝ → X → BoundedContinuousFunction ℝ ℝ → WithTop ℝ := fun _ _ _ ↦ ⊤
    let g : X → ℝ → X := fun x μ ↦ (1 / 2 : ℝ) • x + !₂[μ, 0]
    let τ : ℕ → ℝ := fun k ↦ (k : ℝ)
    let φ := impulsiveTraj (fun (d : BoundedContinuousFunction ℕ ℝ) k ↦ d k) φc g τ
    IsImpulsiveSystem eval₁ shift (fun (d : BoundedContinuousFunction ℕ ℝ) k ↦ d k)
      φc ε g τ φ ∧
    SatisfiesGrowthAssumption φc g := by
  set X := EuclideanSpace ℝ (Fin 2)
  set eval₁ : BoundedContinuousFunction ℝ ℝ → ℝ → ℝ := fun d t ↦ d t
  set shift : ℝ → BoundedContinuousFunction ℝ ℝ → BoundedContinuousFunction ℝ ℝ :=
    fun τ d ↦ ⟨⟨fun t ↦ d (t + τ), d.continuous.comp (continuous_id.add continuous_const)⟩,
      ⟨2 * ‖d‖, fun x y ↦ by
        rw [Real.dist_eq]
        calc |d (x + τ) - d (y + τ)| ≤ |d (x + τ)| + |d (y + τ)| := abs_sub _ _
          _ ≤ ‖d‖ + ‖d‖ := add_le_add (d.norm_coe_le_norm _) (d.norm_coe_le_norm _)
          _ = 2 * ‖d‖ := by ring⟩⟩
  set φc : ℝ → ℝ → X → BoundedContinuousFunction ℝ ℝ → X :=
    fun t t₀ x _ ↦ !₂[Real.exp (-(t - t₀)) * x 0, Real.exp (-(t - t₀)) * x 1]
  set ε : ℝ → X → BoundedContinuousFunction ℝ ℝ → WithTop ℝ := fun _ _ _ ↦ ⊤
  set g : X → ℝ → X := fun x μ ↦ (1 / 2 : ℝ) • x + !₂[μ, 0]
  set τ : ℕ → ℝ := fun k ↦ (k : ℝ)
  have hc : IsContinuousDynSysWithInputs eval₁ shift φc ε := by
    refine ⟨fun _ _ _ ↦ WithTop.coe_lt_top 0, fun t₀ x _ ↦ ?_, fun t x _ ↦ ?_,
      fun _ _ _ _ _ _ _ _ ↦ rfl, fun t₀ s t x _ _ _ _ _ ↦ ?_, fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ _ _ _ ↦ ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ φc t t₀ x ‹_›) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
        rw [continuous_pi_iff]
        intro i
        fin_cases i
        · exact (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).mul
            continuous_const
        · exact (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).mul
            continuous_const
      exact hcont.continuousOn
    · ext i; fin_cases i <;> simp [φc]
    · ext i
      fin_cases i
      · simp only [φc]
        change Real.exp (-(t - t₀)) * x 0 =
          Real.exp (-(t - s)) * (Real.exp (-(s - t₀)) * x 0)
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring
      · simp only [φc]
        change Real.exp (-(t - t₀)) * x 1 =
          Real.exp (-(t - s)) * (Real.exp (-(s - t₀)) * x 1)
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring
    · ext i; fin_cases i <;> simp [φc]
  have hτ : IsImpulsiveSchedule τ :=
    ⟨Nat.strictMono_cast, tendsto_natCast_atTop_atTop⟩
  refine ⟨isImpulsiveSystem_impulsiveTraj hc hτ
    (fun _ _ _ ↦ WithTop.coe_lt_top _) (fun _ _ _ ↦ WithTop.coe_lt_top _), ?_⟩
  refine ⟨fun s hs ↦ ⟨id, id, ODE.isClassKInf_id, ODE.isClassKInf_id, fun t ht x d₁ ↦ ?_⟩,
    ⟨id, id, ODE.isClassKInf_id, ODE.isClassKInf_id, fun x μ ↦ ?_⟩⟩
  · have hnorm : ‖φc t 0 x d₁‖ = Real.exp (-t) * ‖x‖ := by
      have hvec : φc t 0 x d₁ = Real.exp (-t) • x := by
        ext i; fin_cases i <;> simp [φc]
      rw [hvec, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm]
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    calc Real.exp (-t) * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg x)
      _ = id ‖x‖ := by simp
      _ ≤ id ‖x‖ + id ‖d₁‖ := le_add_of_nonneg_right (norm_nonneg d₁)
  · calc ‖g x μ‖ ≤ ‖(1 / 2 : ℝ) • x‖ + ‖(!₂[μ, 0] : X)‖ := norm_add_le _ _
      _ ≤ ‖x‖ + ‖μ‖ := by
        refine add_le_add ?_ ?_
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          linarith [norm_nonneg x]
        · have heq : (!₂[μ, 0] : X) = μ • !₂[(1 : ℝ), 0] := by
            ext i; fin_cases i <;> simp
          rw [heq, norm_smul, Real.norm_eq_abs]
          have hn1 : ‖(!₂[(1 : ℝ), 0] : X)‖ = 1 := by
            rw [EuclideanSpace.norm_eq]; simp
          rw [hn1, mul_one]

end StabilityAndLyapunov

end Papers.arxiv_2106_11224

end
