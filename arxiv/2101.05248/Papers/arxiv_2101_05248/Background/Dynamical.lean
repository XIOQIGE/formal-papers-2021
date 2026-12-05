module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.ODE.DomainStability

/-!
# Appendix A.1: Dynamical Systems, Stability, Lyapunov, LaSalle, and Bhat–Bernstein

Paper-local aliases and 1-to-1 theorem recalls from `PaperLib.Analysis.ODE.DomainStability`
for Appendix A.1 of Flokas, Vlatakis-Gkaragkounis, and Piliouras (`arXiv:2101.05248v1`):
equilibria, local Lipschitz regularity (`locallyLipschitzOn_of_contDiffOn_isOpen`),
positive/two-sided invariance, compact trapping, Lyapunov stability (Theorem 8),
Krasovskii–LaSalle invariance (Theorem 9), and the Bhat–Bernstein pointwise
convergence theorem (Theorem 10).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2101_05248

/-- A point `x₀` is a fixed point (equilibrium) of `v` if `v x₀ = 0`. -/
abbrev IsFixedPoint {E : Type*} [Zero E] (v : E → E) (x₀ : E) : Prop :=
  ODE.IsFixedPoint v x₀

/-- Characterization of `IsFixedPoint`. -/
theorem isFixedPoint_iff {E : Type*} [Zero E] {v : E → E} {x₀ : E} :
    IsFixedPoint v x₀ ↔ v x₀ = 0 :=
  ODE.isFixedPoint_iff

/-- A trajectory `γ` approaches a nonempty set `M` as `t → +∞`. -/
abbrev ApproachesSet {E : Type*} [PseudoMetricSpace E] (γ : ℝ → E) (M : Set E) : Prop :=
  ODE.ApproachesSet γ M

/-- Characterization of `ApproachesSet`. -/
theorem approachesSet_iff {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {M : Set E} :
    ApproachesSet γ M ↔ M.Nonempty ∧ Tendsto (fun t ↦ Metric.infDist (γ t) M) atTop (𝓝 0) :=
  ODE.approachesSet_iff

/-- Monotonicity of `ApproachesSet` under set inclusion with nonempty source. -/
theorem approachesSet_mono {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {M₁ M₂ : Set E}
    (hM₁ : M₁.Nonempty) (hsub : M₁ ⊆ M₂) (h : ApproachesSet γ M₁) :
    ApproachesSet γ M₂ :=
  ODE.approachesSet_iff.mpr
    ⟨hM₁.mono hsub, (ODE.approachesSet_iff.mp (ODE.approachesSet_mono hsub h)).2⟩

/-- Approaching `{x₀}` is equivalent to converging to `x₀`. -/
theorem approachesSet_singleton_iff {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {x₀ : E} :
    ApproachesSet γ {x₀} ↔ Tendsto γ atTop (𝓝 x₀) :=
  ODE.approachesSet_singleton_iff

/-- If `γ t → xStar ∈ M`, then `γ` approaches `M`. -/
theorem approachesSet_of_tendsto {E : Type*} [PseudoMetricSpace E] {γ : ℝ → E} {xStar : E}
    {M : Set E} (hx : xStar ∈ M) (ht : Tendsto γ atTop (𝓝 xStar)) :
    ApproachesSet γ M :=
  ODE.approachesSet_of_tendsto hx ht

/-- Every `C¹` vector field on an open set `D` is locally Lipschitz on `D`. -/
theorem locallyLipschitzOn_of_contDiffOn_isOpen {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E} (hD : IsOpen D)
    {v : E → F} (hv : ContDiffOn ℝ 1 v D) :
    LocallyLipschitzOn D v :=
  ODE.locallyLipschitzOn_of_contDiffOn_isOpen hD hv

/-- Positive limit set ($\omega$-limit set) of `γ`, aliased to `ODE.omegaLimitSet`. -/
abbrev PositiveLimitSet {E : Type*} [TopologicalSpace E] (γ : ℝ → E) : Set E :=
  ODE.omegaLimitSet γ

/-- Compact-trajectory `ω`-limit set properties and approach. -/
theorem approachesSet_positiveLimitSet_of_isCompact {E : Type*} [MetricSpace E]
    {γ : ℝ → E} {K : Set E} (hK : IsCompact K) (hγK : ∀ t ≥ 0, γ t ∈ K) :
    (PositiveLimitSet γ).Nonempty ∧ IsCompact (PositiveLimitSet γ) ∧
      PositiveLimitSet γ ⊆ K ∧ ApproachesSet γ (PositiveLimitSet γ) :=
  ODE.approachesSet_omegaLimitSet_of_isCompact hK hγK

section DomainRecalls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positively (forward) invariant subset `Ω ⊆ D` for `v` on `D`. -/
abbrev IsForwardInvariant (v : E → E) (D Ω : Set E) : Prop :=
  ODE.IsDomainForwardInvariant v D Ω

/-- Characterization of `IsForwardInvariant`. -/
theorem isForwardInvariant_iff {v : E → E} {D Ω : Set E} :
    IsForwardInvariant v D Ω ↔
      Ω ⊆ D ∧ ∀ y ∈ Ω, ∀ T ≥ 0, ∀ γ : ℝ → E,
        ODE.IsLocalForwardODESol v D y T γ → ∀ t ∈ Icc 0 T, γ t ∈ Ω :=
  ODE.isDomainForwardInvariant_iff

/-- Two-sided invariant subset `Ω ⊆ D` for `v` on `D`. -/
abbrev IsInvariant (v : E → E) (D Ω : Set E) : Prop :=
  ODE.IsDomainInvariant v D Ω

/-- Characterization of `IsInvariant`. -/
theorem isInvariant_iff {v : E → E} {D Ω : Set E} :
    IsInvariant v D Ω ↔
      Ω ⊆ D ∧ ∀ y ∈ Ω, ∃ δ : ℝ → E, δ 0 = y ∧ ∀ t : ℝ, δ t ∈ Ω ∧ HasDerivAt δ (v (δ t)) t :=
  ODE.isDomainInvariant_iff

/-- The largest invariant subset of `S` under `v`. -/
abbrev largestInvariantSubset (v : E → E) (S : Set E) : Set E :=
  ODE.largestInvariantSubset v S

/-- Membership characterization for `largestInvariantSubset`. -/
theorem mem_largestInvariantSubset_iff {v : E → E} {S : Set E} {z : E} :
    z ∈ largestInvariantSubset v S ↔
      z ∈ S ∧ ∃ δ : ℝ → E, δ 0 = z ∧ ∀ t : ℝ, δ t ∈ S ∧ HasDerivAt δ (v (δ t)) t :=
  ODE.mem_largestInvariantSubset_iff

/-- Compact trapping subset `K ⊆ D` for `(v, D)`. -/
abbrev IsCompactTrapping (v : E → E) (D K : Set E) : Prop :=
  ODE.IsDomainCompactTrapping v D K

/-- Characterization of `IsCompactTrapping`. -/
theorem isCompactTrapping_iff {v : E → E} {D K : Set E} :
    IsCompactTrapping v D K ↔ IsCompact K ∧ IsForwardInvariant v D K :=
  ODE.isDomainCompactTrapping_iff

/-- Forward invariance of Lyapunov sublevels `{x ∈ D | V x ≤ c}`. -/
theorem isForwardInvariant_sublevel_of_hasFDerivAt {v : E → E} {D : Set E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x)
    (hV_nonpos : ∀ x ∈ D, V' x (v x) ≤ 0) (c : ℝ) :
    IsForwardInvariant v D {x ∈ D | V x ≤ c} :=
  ODE.isDomainForwardInvariant_sublevel_of_hasFDerivAt hV hV_nonpos c

/-- Domain-restricted Lyapunov stability of an equilibrium `x₀ ∈ D`. -/
abbrev IsLyapunovStable (v : E → E) (D : Set E) (x₀ : E) : Prop :=
  ODE.IsDomainLyapunovStable v D x₀

/-- Characterization of `IsLyapunovStable`. -/
theorem isLyapunovStable_iff {v : E → E} {D : Set E} {x₀ : E} :
    IsLyapunovStable v D x₀ ↔
      x₀ ∈ D ∧ IsFixedPoint v x₀ ∧
        ∀ ε > 0, ∃ δ > 0,
          (∀ y ∈ Metric.ball x₀ δ ∩ D, ∃ γ : ℝ → E, ODE.IsGlobalForwardODESol v D y γ) ∧
          ∀ y ∈ Metric.ball x₀ δ ∩ D, ∀ γ : ℝ → E, ODE.IsGlobalForwardODESol v D y γ →
            ∀ t ≥ 0, dist (γ t) x₀ < ε :=
  ODE.isDomainLyapunovStable_iff

/-- Domain-restricted asymptotic stability of `x₀` for `v` on `D`. -/
abbrev IsAsymptoticallyStable (v : E → E) (D : Set E) (x₀ : E) : Prop :=
  ODE.IsDomainAsymptoticallyStable v D x₀

/-- Instability of an equilibrium `x₀ ∈ D` (`appendix/background_dynamical.tex`). -/
abbrev IsUnstable (v : E → E) (D : Set E) (x₀ : E) : Prop :=
  ODE.IsDomainUnstable v D x₀

/-- Local set asymptotic stability on `D` (`contents/preliminaries.tex`). -/
abbrev IsSetAsymptoticallyStable (v : E → E) (D S : Set E) : Prop :=
  ODE.IsDomainSetAsymptoticallyStable v D S

/-- Global set asymptotic stability on `D` (`contents/preliminaries.tex`). -/
abbrev IsGloballySetAsymptoticallyStable (v : E → E) (D S : Set E) : Prop :=
  ODE.IsDomainGloballySetAsymptoticallyStable v D S

/-- **Lyapunov Stability Theorem** (Theorem 8, first part). -/
theorem lyapunov_stable [ProperSpace E] {v : E → E} {D : Set E} {x₀ : E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hv : LocallyLipschitzOn D v)
    (hfix : IsFixedPoint v x₀) (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV₀ : V x₀ = 0)
    (hV_pos : ∀ x ∈ D, x ≠ x₀ → 0 < V x) (hV_nonpos : ∀ x ∈ D, V' x (v x) ≤ 0) :
    IsLyapunovStable v D x₀ :=
  ODE.lyapunov_stable hD hx₀ hv hfix hV hV₀ hV_pos hV_nonpos

/-- **Lyapunov Stability Theorem** (`ContDiffOn ℝ 1` form). -/
theorem lyapunov_stable_of_contDiffOn [ProperSpace E] {v : E → E} {D : Set E} {x₀ : E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hv : ContDiffOn ℝ 1 v D)
    (hfix : IsFixedPoint v x₀) (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV₀ : V x₀ = 0)
    (hV_pos : ∀ x ∈ D, x ≠ x₀ → 0 < V x) (hV_nonpos : ∀ x ∈ D, V' x (v x) ≤ 0) :
    IsLyapunovStable v D x₀ :=
  ODE.lyapunov_stable_of_contDiffOn hD hx₀ hv hfix hV hV₀ hV_pos hV_nonpos

/-- **Lyapunov Asymptotic Stability Theorem** (Theorem 8, second part). -/
theorem lyapunov_asymptoticallyStable [ProperSpace E] {v : E → E} {D : Set E} {x₀ : E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} (hD : IsOpen D) (hx₀ : x₀ ∈ D) (hv : LocallyLipschitzOn D v)
    (hfix : IsFixedPoint v x₀) (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV₀ : V x₀ = 0)
    (hV_pos : ∀ x ∈ D, x ≠ x₀ → 0 < V x) (hV_neg : ∀ x ∈ D, x ≠ x₀ → V' x (v x) < 0) :
    IsAsymptoticallyStable v D x₀ :=
  ODE.lyapunov_asymptoticallyStable hD hx₀ hv hfix hV hV₀ hV_pos hV_neg

/-- **Lyapunov Asymptotic Stability Theorem** (`ContDiffOn ℝ 1` form). -/
theorem lyapunov_asymptoticallyStable_of_contDiffOn [ProperSpace E] {v : E → E} {D : Set E}
    {x₀ : E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} (hD : IsOpen D) (hx₀ : x₀ ∈ D)
    (hv : ContDiffOn ℝ 1 v D) (hfix : IsFixedPoint v x₀)
    (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV₀ : V x₀ = 0)
    (hV_pos : ∀ x ∈ D, x ≠ x₀ → 0 < V x) (hV_neg : ∀ x ∈ D, x ≠ x₀ → V' x (v x) < 0) :
    IsAsymptoticallyStable v D x₀ :=
  ODE.lyapunov_asymptoticallyStable_of_contDiffOn hD hx₀ hv hfix hV hV₀ hV_pos hV_neg

/-- **Krasovskii–LaSalle Invariance Principle** (Theorem 9). -/
theorem lasalle_invariance {v : E → E} {D Ω : Set E} {V : E → ℝ} {V' : E → E →L[ℝ] ℝ}
    {γ : ℝ → E} (hΩ_comp : IsCompact Ω) (hΩ_sub : Ω ⊆ D) (hv : LocallyLipschitzOn D v)
    (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV_nonpos : ∀ x ∈ Ω, V' x (v x) ≤ 0)
    (hγ : ∀ t ≥ 0, γ t ∈ Ω ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t) :
    let E₀ : Set E := {x ∈ Ω | V' x (v x) = 0}
    PositiveLimitSet γ ⊆ largestInvariantSubset v E₀ ∧
      ApproachesSet γ (largestInvariantSubset v E₀) :=
  ODE.lasalle_invariance hΩ_comp hΩ_sub hv hV hV_nonpos hγ

/-- **Krasovskii–LaSalle Invariance Principle** for compact trapping sets. -/
theorem lasalle_invariance_of_isCompactTrapping {v : E → E} {D Ω : Set E} {V : E → ℝ}
    {V' : E → E →L[ℝ] ℝ} {y : E} {γ : ℝ → E} (hv : LocallyLipschitzOn D v)
    (htrap : IsCompactTrapping v D Ω) (hy : y ∈ Ω)
    (hγ : ODE.IsGlobalForwardODESol v D y γ)
    (hV : ∀ x ∈ D, HasFDerivAt V (V' x) x) (hV_nonpos : ∀ x ∈ Ω, V' x (v x) ≤ 0) :
    let E₀ : Set E := {x ∈ Ω | V' x (v x) = 0}
    PositiveLimitSet γ ⊆ largestInvariantSubset v E₀ ∧
      ApproachesSet γ (largestInvariantSubset v E₀) :=
  ODE.lasalle_invariance_of_isDomainCompactTrapping hv htrap hy hγ hV hV_nonpos

/-- **Bhat–Bernstein Pointwise Convergence Theorem** (Theorem 10, Prop 5.4). -/
theorem tendsto_of_mem_positiveLimitSet_of_isLyapunovStable {v : E → E} {D : Set E}
    {y z₀ : E} {γ : ℝ → E} (hD : IsOpen D) (hγ : ODE.IsGlobalForwardODESol v D y γ)
    (hz₀_lim : z₀ ∈ PositiveLimitSet γ) (hstab : IsLyapunovStable v D z₀) :
    Tendsto γ atTop (𝓝 z₀) :=
  ODE.tendsto_of_mem_omegaLimitSet_of_isDomainLyapunovStable hD hγ hz₀_lim hstab

/-- Combined compact LaSalle + Bhat–Bernstein pointwise convergence corollary. -/
theorem exists_tendsto_of_isCompact_of_subset_isLyapunovStable {v : E → E} {D K Z : Set E}
    {y : E} {γ : ℝ → E} (hD : IsOpen D) (hK : IsCompact K)
    (hγ : ODE.IsGlobalForwardODESol v D y γ) (hγK : ∀ t ≥ 0, γ t ∈ K)
    (hsub : PositiveLimitSet γ ⊆ Z) (hZD : Z ⊆ D)
    (hstab : ∀ z ∈ Z, IsLyapunovStable v D z) :
    ∃ z₀ ∈ Z, Tendsto γ atTop (𝓝 z₀) := by
  obtain ⟨z₀, hz₀, ht⟩ :=
    ODE.exists_tendsto_of_isCompact_of_subset_isDomainLyapunovStable (Z := Z ∩ D) hD hK hγ hγK
      (fun x hx ↦ ⟨hsub hx, hZD (hsub hx)⟩) (fun z hz ↦ hstab z hz.1)
  exact ⟨z₀, hz₀.1, ht⟩

end DomainRecalls

end Papers.arxiv_2101_05248
