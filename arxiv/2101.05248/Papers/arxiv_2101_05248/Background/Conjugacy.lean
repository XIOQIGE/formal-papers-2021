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

public import PaperLib.Analysis.ODE.StabilityConjugacy
public import Papers.arxiv_2101_05248.Background.Dynamical

/-!
# Appendix A.1 (Conjugacy): Topological, Diffeomorphic, and Flow Conjugacy

Paper-local aliases and 1-to-1 theorem recalls from
`PaperLib.Analysis.ODE.StabilityConjugacy` for topological, `C¹`-diffeomorphic, and `Flow`
conjugacy invariance of Lyapunov and asymptotic stability.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2101_05248

section OpenPartialHomeomorphConjugacy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Transfer of `IsLyapunovStable` backwards across an `OpenPartialHomeomorph`. -/
theorem isLyapunovStable_of_openPartialHomeomorph {v₁ : E → E} {v₂ : F → F}
    (e : OpenPartialHomeomorph E F) {x₀ : E} (hx₀ : x₀ ∈ e.source)
    (hfwd : ∀ y ∈ e.source, ∀ γ : ℝ → E, ODE.IsGlobalForwardODESol v₁ e.source y γ →
      ODE.IsGlobalForwardODESol v₂ e.target (e y) (e ∘ γ))
    (hbwd : ∀ z ∈ e.target, ∀ η : ℝ → F, ODE.IsGlobalForwardODESol v₂ e.target z η →
      ODE.IsGlobalForwardODESol v₁ e.source (e.symm z) (e.symm ∘ η))
    (hstab : IsLyapunovStable v₂ e.target (e x₀)) :
    IsLyapunovStable v₁ e.source x₀ :=
  ODE.isDomainLyapunovStable_of_openPartialHomeomorph e hx₀ hfwd hbwd hstab

/-- Equivalence of `IsLyapunovStable` across an `OpenPartialHomeomorph`. -/
theorem isLyapunovStable_iff_openPartialHomeomorph {v₁ : E → E} {v₂ : F → F}
    (e : OpenPartialHomeomorph E F) {x₀ : E} (hx₀ : x₀ ∈ e.source)
    (hfwd : ∀ y ∈ e.source, ∀ γ : ℝ → E, ODE.IsGlobalForwardODESol v₁ e.source y γ →
      ODE.IsGlobalForwardODESol v₂ e.target (e y) (e ∘ γ))
    (hbwd : ∀ z ∈ e.target, ∀ η : ℝ → F, ODE.IsGlobalForwardODESol v₂ e.target z η →
      ODE.IsGlobalForwardODESol v₁ e.source (e.symm z) (e.symm ∘ η)) :
    IsLyapunovStable v₁ e.source x₀ ↔ IsLyapunovStable v₂ e.target (e x₀) :=
  ODE.isDomainLyapunovStable_iff_openPartialHomeomorph e hx₀ hfwd hbwd

/-- Equivalence of `IsAsymptoticallyStable` across an `OpenPartialHomeomorph`. -/
theorem isAsymptoticallyStable_iff_openPartialHomeomorph {v₁ : E → E} {v₂ : F → F}
    (e : OpenPartialHomeomorph E F) {x₀ : E} (hx₀ : x₀ ∈ e.source)
    (hfwd : ∀ y ∈ e.source, ∀ γ : ℝ → E, ODE.IsGlobalForwardODESol v₁ e.source y γ →
      ODE.IsGlobalForwardODESol v₂ e.target (e y) (e ∘ γ))
    (hbwd : ∀ z ∈ e.target, ∀ η : ℝ → F, ODE.IsGlobalForwardODESol v₂ e.target z η →
      ODE.IsGlobalForwardODESol v₁ e.source (e.symm z) (e.symm ∘ η)) :
    IsAsymptoticallyStable v₁ e.source x₀ ↔ IsAsymptoticallyStable v₂ e.target (e x₀) :=
  ODE.isDomainAsymptoticallyStable_iff_openPartialHomeomorph e hx₀ hfwd hbwd

/-- Open-domain `C¹`-diffeomorphic conjugacy for Lyapunov stability. -/
theorem isLyapunovStable_iff_diffeomorph {v₁ : E → E} {v₂ : F → F}
    (e : OpenPartialHomeomorph E F) {De : E → E →L[ℝ] F} {De_inv : F → F →L[ℝ] E}
    (hDe : ∀ x ∈ e.source, HasFDerivAt e (De x) x)
    (hDe_inv : ∀ y ∈ e.target, HasFDerivAt e.symm (De_inv y) y)
    (hvec : ∀ x ∈ e.source, De x (v₁ x) = v₂ (e x)) {x₀ : E} (hx₀ : x₀ ∈ e.source) :
    IsLyapunovStable v₁ e.source x₀ ↔ IsLyapunovStable v₂ e.target (e x₀) :=
  ODE.isDomainLyapunovStable_iff_diffeomorph e hDe hDe_inv hvec hx₀

/-- Open-domain `C¹`-diffeomorphic conjugacy for asymptotic stability. -/
theorem isAsymptoticallyStable_iff_diffeomorph {v₁ : E → E} {v₂ : F → F}
    (e : OpenPartialHomeomorph E F) {De : E → E →L[ℝ] F} {De_inv : F → F →L[ℝ] E}
    (hDe : ∀ x ∈ e.source, HasFDerivAt e (De x) x)
    (hDe_inv : ∀ y ∈ e.target, HasFDerivAt e.symm (De_inv y) y)
    (hvec : ∀ x ∈ e.source, De x (v₁ x) = v₂ (e x)) {x₀ : E} (hx₀ : x₀ ∈ e.source) :
    IsAsymptoticallyStable v₁ e.source x₀ ↔ IsAsymptoticallyStable v₂ e.target (e x₀) :=
  ODE.isDomainAsymptoticallyStable_iff_diffeomorph e hDe hDe_inv hvec hx₀

/-- Unpacked open-domain diffeomorphic conjugacy for `IsLyapunovStable`. -/
theorem isLyapunovStable_iff_open_diffeomorph {v₁ : E → E} {v₂ : F → F}
    {Φ : E → F} {Ψ : F → E} {D₁ : Set E} {D₂ : Set F}
    {De : E → E →L[ℝ] F} {De_inv : F → F →L[ℝ] E}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hΦ_maps : MapsTo Φ D₁ D₂) (hΨ_maps : MapsTo Ψ D₂ D₁)
    (hleft : LeftInvOn Ψ Φ D₁) (hright : RightInvOn Ψ Φ D₂)
    (hDe : ∀ x ∈ D₁, HasFDerivAt Φ (De x) x) (hDe_inv : ∀ y ∈ D₂, HasFDerivAt Ψ (De_inv y) y)
    (hvec : ∀ x ∈ D₁, De x (v₁ x) = v₂ (Φ x)) {x₀ : E} (hx₀ : x₀ ∈ D₁) :
    IsLyapunovStable v₁ D₁ x₀ ↔ IsLyapunovStable v₂ D₂ (Φ x₀) :=
  ODE.isDomainLyapunovStable_iff_open_diffeomorph
    hD₁ hD₂ hΦ_maps hΨ_maps hleft hright hDe hDe_inv hvec hx₀

/-- Unpacked open-domain diffeomorphic conjugacy for `IsAsymptoticallyStable`. -/
theorem isAsymptoticallyStable_iff_open_diffeomorph {v₁ : E → E} {v₂ : F → F}
    {Φ : E → F} {Ψ : F → E} {D₁ : Set E} {D₂ : Set F}
    {De : E → E →L[ℝ] F} {De_inv : F → F →L[ℝ] E}
    (hD₁ : IsOpen D₁) (hD₂ : IsOpen D₂)
    (hΦ_maps : MapsTo Φ D₁ D₂) (hΨ_maps : MapsTo Ψ D₂ D₁)
    (hleft : LeftInvOn Ψ Φ D₁) (hright : RightInvOn Ψ Φ D₂)
    (hDe : ∀ x ∈ D₁, HasFDerivAt Φ (De x) x) (hDe_inv : ∀ y ∈ D₂, HasFDerivAt Ψ (De_inv y) y)
    (hvec : ∀ x ∈ D₁, De x (v₁ x) = v₂ (Φ x)) {x₀ : E} (hx₀ : x₀ ∈ D₁) :
    IsAsymptoticallyStable v₁ D₁ x₀ ↔ IsAsymptoticallyStable v₂ D₂ (Φ x₀) :=
  ODE.isDomainAsymptoticallyStable_iff_open_diffeomorph
    hD₁ hD₂ hΦ_maps hΨ_maps hleft hright hDe hDe_inv hvec hx₀

/-- Global `Homeomorph` conjugacy for `IsLyapunovStable` on `Set.univ`. -/
theorem isLyapunovStable_iff_homeomorph {v₁ : E → E} {v₂ : F → F} (e : E ≃ₜ F) {x₀ : E}
    (hfwd : ∀ y : E, ∀ γ : ℝ → E, ODE.IsGlobalForwardODESol v₁ univ y γ →
      ODE.IsGlobalForwardODESol v₂ univ (e y) (e ∘ γ))
    (hbwd : ∀ z : F, ∀ η : ℝ → F, ODE.IsGlobalForwardODESol v₂ univ z η →
      ODE.IsGlobalForwardODESol v₁ univ (e.symm z) (e.symm ∘ η)) :
    IsLyapunovStable v₁ univ x₀ ↔ IsLyapunovStable v₂ univ (e x₀) :=
  ODE.isDomainLyapunovStable_iff_homeomorph e hfwd hbwd

/-- Global `Homeomorph` conjugacy for `IsAsymptoticallyStable` on `Set.univ`. -/
theorem isAsymptoticallyStable_iff_homeomorph {v₁ : E → E} {v₂ : F → F} (e : E ≃ₜ F) {x₀ : E}
    (hfwd : ∀ y : E, ∀ γ : ℝ → E, ODE.IsGlobalForwardODESol v₁ univ y γ →
      ODE.IsGlobalForwardODESol v₂ univ (e y) (e ∘ γ))
    (hbwd : ∀ z : F, ∀ η : ℝ → F, ODE.IsGlobalForwardODESol v₂ univ z η →
      ODE.IsGlobalForwardODESol v₁ univ (e.symm z) (e.symm ∘ η)) :
    IsAsymptoticallyStable v₁ univ x₀ ↔ IsAsymptoticallyStable v₂ univ (e x₀) :=
  ODE.isDomainAsymptoticallyStable_iff_homeomorph e hfwd hbwd

end OpenPartialHomeomorphConjugacy

section FlowConjugacy

/-- Flow Lyapunov stability of `x₀` for a `Flow ℝ E`. -/
abbrev IsFlowLyapunovStable {E : Type*} [PseudoMetricSpace E] (φ : _root_.Flow ℝ E) (x₀ : E) :
    Prop :=
  ODE.IsFlowLyapunovStable φ x₀

/-- Flow asymptotic stability of `x₀` for a `Flow ℝ E`. -/
abbrev IsFlowAsymptoticallyStable {E : Type*} [PseudoMetricSpace E] (φ : _root_.Flow ℝ E) (x₀ : E) :
    Prop :=
  ODE.IsFlowAsymptoticallyStable φ x₀

/-- Homeomorphic semiconjugacy invariance of `IsFlowLyapunovStable`. -/
theorem isFlowLyapunovStable_iff_of_isSemiconjugacy {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {φ : _root_.Flow ℝ E} {ψ : _root_.Flow ℝ F} (e : E ≃ₜ F)
    (hconj : _root_.Flow.IsSemiconjugacy e φ ψ) (x₀ : E) :
    IsFlowLyapunovStable φ x₀ ↔ IsFlowLyapunovStable ψ (e x₀) :=
  ODE.isFlowLyapunovStable_iff_of_isSemiconjugacy e hconj x₀

/-- Homeomorphic semiconjugacy invariance of `IsFlowAsymptoticallyStable`. -/
theorem isFlowAsymptoticallyStable_iff_of_isSemiconjugacy {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {φ : _root_.Flow ℝ E} {ψ : _root_.Flow ℝ F} (e : E ≃ₜ F)
    (hconj : _root_.Flow.IsSemiconjugacy e φ ψ) (x₀ : E) :
    IsFlowAsymptoticallyStable φ x₀ ↔ IsFlowAsymptoticallyStable ψ (e x₀) :=
  ODE.isFlowAsymptoticallyStable_iff_of_isSemiconjugacy e hconj x₀

/-- Equivalence of flow and ODE Lyapunov stability for globally Lipschitz fields. -/
theorem isFlowLyapunovStable_flowOfLipschitz_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (x₀ : E) :
    IsFlowLyapunovStable (TauCeti.flowOfLipschitz v hv) x₀ ↔ IsLyapunovStable v univ x₀ :=
  ODE.isFlowLyapunovStable_flowOfLipschitz_iff hv x₀

/-- Equivalence of flow and ODE asymptotic stability for globally Lipschitz fields. -/
theorem isFlowAsymptoticallyStable_flowOfLipschitz_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (x₀ : E) :
    IsFlowAsymptoticallyStable (TauCeti.flowOfLipschitz v hv) x₀ ↔
      IsAsymptoticallyStable v univ x₀ :=
  ODE.isFlowAsymptoticallyStable_flowOfLipschitz_iff hv x₀

end FlowConjugacy

end Papers.arxiv_2101_05248
