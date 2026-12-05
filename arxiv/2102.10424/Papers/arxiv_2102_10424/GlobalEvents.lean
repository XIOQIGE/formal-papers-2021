module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Jingkang Yang, Fangshuo
   Liao, Arindam Chowdhury, Chen Dun, Artun Bayer, Santiago Segarra, Anastasios Kyrillidis,
   "GIST: Distributed Training for Large-Scale Graph Convolutional Networks", ICML 2022 /
   arXiv:2102.10424 (updated 2022-03-14), https://arxiv.org/abs/2102.10424. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_10424.GlobalStepAndVariance

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Good-Event Architecture, Prefix Invariants, and Measurability for GIST

Defines the explicit width/error constants, split kernel events, prefix good events
`gistPrefixGoodEvent`, full `T`-round good event `gistGoodEvent`, mask-patching lemmas,
measurability of iterates and good events, and the deterministic prefix trajectory invariant used
in the global convergence analysis of ICML 2022 / `arXiv:2102.10424`.

## Main declarations

- **Explicit constants**: `gistB0`, `gistBDev`, `gistKTraj`, `gistS0`, `gistRTraj`,
  `gistWidthThreshold`, `gistSteadyConst`, `gistSteadyConst_nonneg`.
- **Good events & mask patching**: `kernelGoodGlobal`, `kernelGoodStep`,
  `kernelGoodEvent_iff_global_step`, `gistInitGood`, `gistStepGood`, `gistPrefixGoodEvent`,
  `gistGoodEvent`, `gistPrefixGoodEvent_mono`, `patchMaskSeq`, `gistGlobalIter_congr_maskSeq`,
  `gistGlobalIter_extend_patchMaskSeq`, `kernelGoodEvent_patchMaskSeq_of_gistPrefixGoodEvent`,
  `gistGlobalIter_extend_update`, `gistPrefixGoodEvent_update_iff`.
- **Measurability & trajectory bounds**: `continuous_gcnOneLayerPred`,
  `measurable_gistGlobalIter`, `measurable_gistIterLoss`, `measurable_gistIterDev`,
  `measurableSet_gistPrefixGoodEvent`, `measurableSet_gistGoodEvent`,
  `width_kernel_and_traj_bounds`, `gistPrefixGoodEvent_step_budget`,
  `gistPrefixGoodEvent_traj_of_width`.

## Source correspondence

Corresponds to `example_paper.tex` (ICML 2022 / `arXiv:2102.10424`, updated 2022-03-14),
Appendix C.5 (`example_paper.tex:1279-1402`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10424

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal

/-! ### 1. Explicit Constants, Split Kernel Events, `patchMaskSeq`, and `gistPrefixGoodEvent` -/

section ConstantsAndEvents

/-- High-probability initial squared-error envelope `B₀ = (4/δ)(C² n + (d/m²) ‖\bar{A}²‖₁₁)`. -/
@[expose]
def gistB0 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d m : ℕ) (C δ : ℝ) : ℝ :=
  (4 / δ) * (C ^ 2 * (Fintype.card V : ℝ) + (d : ℝ) / (m : ℝ) ^ 2 * aggSquaredL11 G)

/-- Definitional expansion of `gistB0`. -/
theorem gistB0_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d m : ℕ) (C δ : ℝ) : gistB0 G d m C δ =
    (4 / δ) * (C ^ 2 * (Fintype.card V : ℝ) + (d : ℝ) / (m : ℝ) ^ 2 * aggSquaredL11 G) := by rfl

/-- High-probability per-round subnetwork deviation envelope `B_dev`. -/
@[expose]
def gistBDev {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d m T : ℕ) (δ : ℝ) : ℝ :=
  (4 * (T : ℝ) * m / δ) * (((m : ℝ) - 1) / (m : ℝ) ^ 2) * aggSquaredL11 G * (5 * (d : ℝ))

/-- Definitional expansion of `gistBDev`. -/
theorem gistBDev_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d m T : ℕ) (δ : ℝ) : gistBDev G d m T δ = (4 * (T : ℝ) * m / δ) *
    (((m : ℝ) - 1) / (m : ℝ) ^ 2) * aggSquaredL11 G * (5 * (d : ℝ)) := by rfl

/-- Width-scaled trajectory displacement numerator `K_traj`. -/
@[expose]
def gistKTraj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d m T ζ : ℕ) (C η δ : ℝ) : ℝ := 2 * (T : ℝ) * η * (ζ : ℝ) * Real.sqrt (Fintype.card V : ℝ) *
    (Real.sqrt (gistB0 G d m C δ + gistBDev G d m T δ) + Real.sqrt (gistBDev G d m T δ))

/-- Definitional expansion of `gistKTraj`. -/
theorem gistKTraj_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d m T ζ : ℕ) (C η δ : ℝ) : gistKTraj G d m T ζ C η δ =
    2 * (T : ℝ) * η * (ζ : ℝ) * Real.sqrt (Fintype.card V : ℝ) * (Real.sqrt (gistB0 G d m C δ +
      gistBDev G d m T δ) + Real.sqrt (gistBDev G d m T δ)) := by rfl

/-- Kernel Hoeffding deviation threshold `s₀ = √(log(24 T m n² / δ) / (2 d₁))`. -/
@[expose]
def gistS0 {V : Type*} [Fintype V] (m T d₁ : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (Real.log (24 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) / (2 * (d₁ : ℝ)))

/-- Definitional expansion of `gistS0`. -/
theorem gistS0_def {V : Type*} [Fintype V] (m T d₁ : ℕ) (δ : ℝ) : gistS0 (V := V) m T d₁ δ =
    Real.sqrt (Real.log (24 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) /
      (2 * (d₁ : ℝ))) := by rfl

/-- Trajectory ball radius `rTraj = K_traj / √d₁ + 10 m log(12 T m n / δ) / d₁`. -/
@[expose]
def gistRTraj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d m T ζ d₁ : ℕ) (C η δ : ℝ) : ℝ := gistKTraj G d m T ζ C η δ / Real.sqrt (d₁ : ℝ) +
    10 * (m : ℝ) * Real.log (12 * (T : ℝ) * m * (Fintype.card V : ℝ) / δ) / (d₁ : ℝ)

/-- Definitional expansion of `gistRTraj`. -/
theorem gistRTraj_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d m T ζ d₁ : ℕ) (C η δ : ℝ) : gistRTraj G d m T ζ d₁ C η δ =
    gistKTraj G d m T ζ C η δ / Real.sqrt (d₁ : ℝ) +
      10 * (m : ℝ) * Real.log (12 * (T : ℝ) * m * (Fintype.card V : ℝ) / δ) / (d₁ : ℝ) := by rfl

/-- Repaired hidden-width overparameterization threshold for global convergence of `GIST`. -/
@[expose]
def gistWidthThreshold {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (m T ζ : ℕ)
    (C η γ δ : ℝ) : ℝ := 8 / ((d : ℝ) * δ) + (1536 * (1 - γ)⁻¹ * (Fintype.card V : ℝ) *
    gistKTraj G d m T ζ C η δ * (isHermitian_gistKInf G m X).minEigenvalue⁻¹) ^ 2 + 30720 *
    (1 - γ)⁻¹ ^ 2 * (Fintype.card V : ℝ) ^ 2 * (isHermitian_gistKInf G m X).minEigenvalue⁻¹ ^ 2 *
    Real.log (24 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ)

/-- Definitional expansion of `gistWidthThreshold`. -/
theorem gistWidthThreshold_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (m T ζ : ℕ) (C η γ δ : ℝ) : gistWidthThreshold G X m T ζ C η γ δ =
    8 / ((d : ℝ) * δ) + (1536 * (1 - γ)⁻¹ * (Fintype.card V : ℝ) * gistKTraj G d m T ζ C η δ *
      (isHermitian_gistKInf G m X).minEigenvalue⁻¹) ^ 2 + 30720 * (1 - γ)⁻¹ ^ 2 *
    (Fintype.card V : ℝ) ^ 2 * (isHermitian_gistKInf G m X).minEigenvalue⁻¹ ^ 2 *
    Real.log (24 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) := by rfl

/-- Explicit `t`- and `d₁`-independent constant `C_err` for `O(1 / d₁)` steady-state error. -/
@[expose]
def gistSteadyConst {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (m T ζ : ℕ)
    (C η γ δ : ℝ) : ℝ := 15 * (1 - γ)⁻¹ ^ 2 * (3 * (4 * (Fintype.card V : ℝ) *
    Real.sqrt (Real.log (24 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) / 2) + 24 *
    (Fintype.card V : ℝ) * (gistKTraj G d m T ζ C η δ + 10 * (m : ℝ) *
    Real.log (12 * (T : ℝ) * m * (Fintype.card V : ℝ) / δ)) / (m : ℝ)) *
    (isHermitian_gistKInf G m X).minEigenvalue⁻¹) ^ 2

/-- Definitional expansion of `gistSteadyConst`. -/
theorem gistSteadyConst_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (m T ζ : ℕ) (C η γ δ : ℝ) : gistSteadyConst G X m T ζ C η γ δ = 15 * (1 - γ)⁻¹ ^ 2 *
    (3 * (4 * (Fintype.card V : ℝ) * Real.sqrt (Real.log (24 * (T : ℝ) * m *
      (Fintype.card V : ℝ) ^ 2 / δ) / 2) + 24 * (Fintype.card V : ℝ) *
      (gistKTraj G d m T ζ C η δ + 10 * (m : ℝ) * Real.log (12 * (T : ℝ) * m *
      (Fintype.card V : ℝ) / δ)) / (m : ℝ)) * (isHermitian_gistKInf G m X).minEigenvalue⁻¹) ^ 2 :=
  by rfl

/-- Nonnegativity of `gistSteadyConst`. -/
theorem gistSteadyConst_nonneg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (m T ζ : ℕ) (C η γ δ : ℝ) : 0 ≤ gistSteadyConst G X m T ζ C η γ δ := by
  rw [gistSteadyConst_def]; positivity

/-- The `θ₀`-only global flip-count condition from `KernelGoodEvent`. -/
@[expose]
def kernelGoodGlobal {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (rTraj : ℝ)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : Prop := ∀ u : V, (∑ r : Fin d₁,
    if |⟪transformedFeature G X u, θ r⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u‖ then (1 : ℝ)
    else 0) ≤ 4 * (d₁ : ℝ) * rTraj

/-- Definitional characterization of `kernelGoodGlobal`. -/
theorem kernelGoodGlobal_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (rTraj : ℝ)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) : kernelGoodGlobal G X rTraj θ ↔
    ∀ u : V, (∑ r : Fin d₁, if |⟪transformedFeature G X u, θ r⟫_ℝ| ≤
      rTraj * ‖transformedFeature G X u‖ then (1 : ℝ) else 0) ≤ 4 * (d₁ : ℝ) * rTraj := Iff.rfl

/-- Per-round mask concentration and subnetwork flip-count condition from `KernelGoodEvent`. -/
@[expose]
def kernelGoodStep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (s rTraj : ℝ)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (m_t : Fin d₁ → Fin m) : Prop :=
  (∀ j : Fin m, ∀ u v : V, |hSub G X m_t j θ u v - hInf G m X u v| ≤ s) ∧
    (∀ j : Fin m, ∀ u : V, (∑ r : Fin d₁, maskEntry m_t j r * if |⟪transformedFeature G X u,
      θ r⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u‖ then (1 : ℝ) else 0) ≤
      3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ)))

/-- Definitional characterization of `kernelGoodStep`. -/
theorem kernelGoodStep_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d)) (s rTraj : ℝ)
    (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (m_t : Fin d₁ → Fin m) :
    kernelGoodStep G X s rTraj θ m_t ↔
      (∀ j : Fin m, ∀ u v : V, |hSub G X m_t j θ u v - hInf G m X u v| ≤ s) ∧
        (∀ j : Fin m, ∀ u : V, (∑ r : Fin d₁, maskEntry m_t j r *
          if |⟪transformedFeature G X u, θ r⟫_ℝ| ≤ rTraj * ‖transformedFeature G X u‖
          then (1 : ℝ) else 0) ≤ 3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ))) := Iff.rfl

/-- Equivalence splitting `KernelGoodEvent` into `kernelGoodGlobal` and `kernelGoodStep`. -/
theorem kernelGoodEvent_iff_global_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (s rTraj : ℝ) (θ : Fin d₁ → EuclideanSpace ℝ (Fin d)) (m_seq : Fin T → Fin d₁ → Fin m) :
    KernelGoodEvent G X s rTraj θ m_seq ↔
      kernelGoodGlobal G X rTraj θ ∧ ∀ t : Fin T, kernelGoodStep G X s rTraj θ (m_seq t) := by
  rw [kernelGoodEvent_iff, kernelGoodGlobal_iff]; simp_rw [kernelGoodStep_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, fun t ↦ ⟨h1 t, h3 t⟩⟩,
    fun ⟨h2, h13⟩ ↦ ⟨fun t ↦ (h13 t).1, h2, fun t ↦ (h13 t).2⟩⟩

/-- Initialization good event (`kernelGoodGlobal`, `|a_r| = 1`, weight norm, initial loss). -/
@[expose]
def gistInitGood {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (rTraj B₀ : ℝ)
    (ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) : Prop :=
  kernelGoodGlobal G X rTraj ω.1 ∧ (∀ r : Fin d₁, |ω.2.1 r| = 1) ∧
    initWeightFrobSq ω.1 ≤ 2 * (d₁ : ℝ) * (d : ℝ) ∧
    ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2 ≤ B₀

/-- Definitional characterization of `gistInitGood`. -/
theorem gistInitGood_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (rTraj B₀ : ℝ)
    (ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) :
    gistInitGood G X y rTraj B₀ ω ↔ kernelGoodGlobal G X rTraj ω.1 ∧
      (∀ r : Fin d₁, |ω.2.1 r| = 1) ∧ initWeightFrobSq ω.1 ≤ 2 * (d₁ : ℝ) * (d : ℝ) ∧
      ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2 ≤ B₀ := Iff.rfl

/-- Per-round good event at outer step `s : Fin T`. -/
@[expose]
def gistStepGood {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ) (s₀ rTraj B_dev : ℝ) (s : Fin T)
    (ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) : Prop :=
  kernelGoodStep G X s₀ rTraj ω.1 (ω.2.2 s) ∧ ∀ j : Fin m, ‖gcnOneLayerPred G m X ω.2.1
    (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 s.val) - subGcnPred G X ω.2.1
    (ω.2.2 s) j (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 s.val)‖ ^ 2 ≤ B_dev

/-- Definitional characterization of `gistStepGood`. -/
theorem gistStepGood_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ) (s₀ rTraj B_dev : ℝ) (s : Fin T)
    (ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) :
    gistStepGood G hT X y η ζ s₀ rTraj B_dev s ω ↔ kernelGoodStep G X s₀ rTraj ω.1 (ω.2.2 s) ∧
      ∀ j : Fin m, ‖gcnOneLayerPred G m X ω.2.1 (gistGlobalIter G X y ω.2.1 η ζ
        (extendMaskSeq hT ω.2.2) ω.1 s.val) - subGcnPred G X ω.2.1 (ω.2.2 s) j
        (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 s.val)‖ ^ 2 ≤
          B_dev := Iff.rfl

/-- Prefix good event `gistPrefixGoodEvent ... t`: `gistInitGood` and `gistStepGood` for
`s < t`. -/
@[expose]
def gistPrefixGoodEvent {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ) (s₀ rTraj B₀ B_dev : ℝ) (t : ℕ)
    (ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) : Prop :=
  gistInitGood G X y rTraj B₀ ω ∧
    ∀ s : Fin T, s.val < t → gistStepGood G hT X y η ζ s₀ rTraj B_dev s ω

/-- Definitional characterization of `gistPrefixGoodEvent`. -/
theorem gistPrefixGoodEvent_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ) (s₀ rTraj B₀ B_dev : ℝ) (t : ℕ)
    (ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) :
    gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev t ω ↔ gistInitGood G X y rTraj B₀ ω ∧
      ∀ s : Fin T, s.val < t → gistStepGood G hT X y η ζ s₀ rTraj B_dev s ω := Iff.rfl

/-- Full `T`-round good event `gistGoodEvent = gistPrefixGoodEvent ... T`. -/
@[expose]
def gistGoodEvent {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ) (s₀ rTraj B₀ B_dev : ℝ)
    (ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) : Prop :=
  gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev T ω

/-- Definitional characterization of `gistGoodEvent`. -/
theorem gistGoodEvent_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ) (s₀ rTraj B₀ B_dev : ℝ)
    (ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) :
    gistGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev ω ↔
      gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev T ω := Iff.rfl

/-- Antitonicity of `gistPrefixGoodEvent` in the prefix length `t`. -/
theorem gistPrefixGoodEvent_mono {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ) (s₀ rTraj B₀ B_dev : ℝ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)}
    (hω : gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev t₂ ω) :
    gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev t₁ ω :=
  ⟨hω.1, fun s hs ↦ hω.2 s (lt_of_lt_of_le hs ht)⟩

/-- Mask sequence patched beyond index `t` with `m_seq t`. -/
def patchMaskSeq {T d₁ m : ℕ} (m_seq : Fin T → Fin d₁ → Fin m) (t : Fin T) :
    Fin T → Fin d₁ → Fin m := fun s ↦ if s.val ≤ t.val then m_seq s else m_seq t

/-- Definitional expansion of `patchMaskSeq`. -/
theorem patchMaskSeq_def {T d₁ m : ℕ} (m_seq : Fin T → Fin d₁ → Fin m) (t : Fin T) :
    patchMaskSeq m_seq t = fun s ↦ if s.val ≤ t.val then m_seq s else m_seq t := by rfl

/-- Congruence of `gistGlobalIter` under agreement of mask sequences up to step `t`. -/
theorem gistGlobalIter_congr_maskSeq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ) (ζ : ℕ)
    {m₁ m₂ : ℕ → Fin d₁ → Fin m} (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d)) :
    ∀ t : ℕ, (∀ s < t, m₁ s = m₂ s) →
      gistGlobalIter G X y a η ζ m₁ θ₀ t = gistGlobalIter G X y a η ζ m₂ θ₀ t
  | 0, _ => by simp
  | t + 1, hm_eq => by
      rw [gistGlobalIter_succ, gistGlobalIter_succ, gistGlobalIter_congr_maskSeq G X y a η ζ θ₀ t
        fun s hs ↦ hm_eq s (Nat.lt_succ_of_lt hs), hm_eq t (Nat.lt_succ_self t)]

/-- Agreement of `gistGlobalIter` under patching the mask sequence after step `t`. -/
theorem gistGlobalIter_extend_patchMaskSeq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ)
    (ζ : ℕ) (m_seq : Fin T → Fin d₁ → Fin m) (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d))
    (t : Fin T) {u : ℕ} (hu : u ≤ t.val + 1) :
    gistGlobalIter G X y a η ζ (extendMaskSeq hT (patchMaskSeq m_seq t)) θ₀ u =
      gistGlobalIter G X y a η ζ (extendMaskSeq hT m_seq) θ₀ u :=
  gistGlobalIter_congr_maskSeq G X y a η ζ θ₀ u fun s hs ↦ by
    have hle : s ≤ t.val := Nat.le_of_lt_succ (lt_of_lt_of_le hs hu)
    have hsT : s < T := lt_of_le_of_lt hle t.isLt
    rw [extendMaskSeq_lt hT _ hsT, extendMaskSeq_lt hT _ hsT, patchMaskSeq_def]; simp [hle]

/-- Patched mask sequence inherits `KernelGoodEvent` from `gistPrefixGoodEvent` at `t + 1`. -/
theorem kernelGoodEvent_patchMaskSeq_of_gistPrefixGoodEvent {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ)
    (s₀ rTraj B₀ B_dev : ℝ) (t : Fin T)
    {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)}
    (hω : gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev (t.val + 1) ω) :
    KernelGoodEvent G X s₀ rTraj ω.1 (patchMaskSeq ω.2.2 t) := by
  rw [kernelGoodEvent_iff_global_step]; refine ⟨hω.1.1, fun s ↦ ?_⟩; rw [patchMaskSeq_def]
  dsimp only; split_ifs with hle
  exacts [(hω.2 s (Nat.lt_succ_of_le hle)).1, (hω.2 t (Nat.lt_succ_self t.val)).1]

/-- Invariance of `gistGlobalIter` up to round `t` under updating the mask at round `t`. -/
theorem gistGlobalIter_extend_update {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (a : Fin d₁ → ℝ) (η : ℝ)
    (ζ : ℕ) (m_seq : Fin T → Fin d₁ → Fin m) (θ₀ : Fin d₁ → EuclideanSpace ℝ (Fin d))
    (t : Fin T) (m_t : Fin d₁ → Fin m) {u : ℕ} (hu : u ≤ t.val) :
    gistGlobalIter G X y a η ζ (extendMaskSeq hT (Function.update m_seq t m_t)) θ₀ u =
      gistGlobalIter G X y a η ζ (extendMaskSeq hT m_seq) θ₀ u :=
  gistGlobalIter_congr_maskSeq G X y a η ζ θ₀ u fun s hs ↦ by
    have hsT : s < T := lt_of_lt_of_le (lt_of_lt_of_le hs hu) t.isLt.le
    rw [extendMaskSeq_lt hT _ hsT, extendMaskSeq_lt hT _ hsT]
    exact Function.update_of_ne (Fin.ne_of_val_ne (lt_of_lt_of_le hs hu).ne) _ _

/-- Invariance of `gistPrefixGoodEvent ... t` under updating the mask at round `t`. -/
theorem gistPrefixGoodEvent_update_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ)
    (s₀ rTraj B₀ B_dev : ℝ) (t : Fin T) (m_t : Fin d₁ → Fin m)
    (ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)) :
    gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev t.val
        (ω.1, ω.2.1, Function.update ω.2.2 t m_t) ↔
      gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev t.val ω := by
  simp only [gistPrefixGoodEvent_iff, gistInitGood_iff, gistStepGood_iff]
  refine and_congr Iff.rfl (forall₂_congr fun s hs ↦ ?_)
  rw [Function.update_of_ne (Fin.ne_of_val_ne hs.ne),
    gistGlobalIter_extend_update G hT X y ω.2.1 η ζ ω.2.2 ω.1 t m_t hs.le]

private lemma measurable_of_finite_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Finite γ] [MeasurableSingletonClass γ] {f : α × γ → β}
    (hf : ∀ c : γ, Measurable (fun a ↦ f (a, c))) : Measurable f := fun s hs ↦ by
  rw [show f ⁻¹' s = ⋃ c : γ, {a : α | f (a, c) ∈ s} ×ˢ ({c} : Set γ) by ext ⟨a, c'⟩; simp]
  exact MeasurableSet.iUnion fun c ↦ ((hf c) hs).prod (MeasurableSet.singleton c)

/-- Joint continuity of `gcnOneLayerPred` in `(θ, a)`. -/
theorem continuous_gcnOneLayerPred {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ : ℕ} (m : ℕ)
    (X : V → EuclideanSpace ℝ (Fin d)) : Continuous (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
      (Fin d₁ → ℝ) ↦ gcnOneLayerPred G m X p.2 p.1) :=
  (PiLp.continuous_toLp 2 (fun _ : V ↦ ℝ)).comp (continuous_pi fun i ↦ by
    change Continuous fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
      gcnOneLayerPred G m X p.2 p.1 i; simp_rw [gcnOneLayerPred_apply]
    exact continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      continuous_finsetSum _ fun r _ ↦ (continuous_const.mul ((continuous_apply r).comp
        continuous_snd)).mul (Real.continuous_relu.comp (continuous_const.inner
          ((continuous_apply r).comp continuous_fst))))))

private lemma continuous_subGcnPred_fixed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (m_t : Fin d₁ → Fin m) (j : Fin m) : Continuous (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
      (Fin d₁ → ℝ) ↦ subGcnPred G X p.2 m_t j p.1) :=
  (PiLp.continuous_toLp 2 (fun _ : V ↦ ℝ)).comp (continuous_pi fun i ↦ by
    change Continuous fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
      subGcnPred G X p.2 m_t j p.1 i; simp_rw [subGcnPred_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun r _ ↦
      (continuous_const.mul ((continuous_apply r).comp continuous_snd)).mul
        (Real.continuous_relu.comp (continuous_const.inner ((continuous_apply r).comp
          continuous_fst)))))

private lemma measurable_gistGrad_fixed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (m_t : Fin d₁ → Fin m) (j : Fin m) (r : Fin d₁) :
    Measurable (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
      gistGrad G X y p.2 m_t j p.1 r) := by
  simp_rw [gistGrad_def]
  have hsum : Measurable (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
      ∑ i : V, ∑ i' : V,
        ((subGcnPred G X p.2 m_t j p.1 i - y i) * aggMatrix G i i' *
          maskEntry m_t j r * p.2 r *
          (if 0 ≤ ⟪p.1 r, transformedFeature G X i'⟫_ℝ then (1 : ℝ) else 0)) •
        transformedFeature G X i') := by
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun i' _ ↦ ?_
    have hind : Measurable (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
        if 0 ≤ ⟪p.1 r, transformedFeature G X i'⟫_ℝ then (1 : ℝ) else 0) := by
      simp_rw [real_inner_comm]
      exact Measurable.ite (isClosed_le continuous_const ((innerSL ℝ
        (transformedFeature G X i')).continuous.comp ((continuous_apply r).comp
          continuous_fst))).measurableSet measurable_const measurable_const
    have hsc : Measurable (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
        (subGcnPred G X p.2 m_t j p.1 i - y i) * aggMatrix G i i' * maskEntry m_t j r * p.2 r *
          (if 0 ≤ ⟪p.1 r, transformedFeature G X i'⟫_ℝ then (1 : ℝ) else 0)) :=
      (((((PiLp.continuous_apply 2 (fun _ : V ↦ ℝ) i).comp
        (continuous_subGcnPred_fixed G X m_t j)).measurable.sub measurable_const).mul
        measurable_const).mul measurable_const).mul ((measurable_pi_apply r).comp
        measurable_snd) |>.mul hind
    exact hsc.smul_const (transformedFeature G X i')
  exact hsum.const_smul (Real.sqrt d₁)⁻¹

private lemma measurable_gistLocalTrajectory_fixed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (η : ℝ) (m_t : Fin d₁ → Fin m) (j : Fin m) :
    ∀ k : ℕ, Measurable (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
      gistLocalTrajectory G X y p.2 η m_t j p.1 k)
  | 0 => by simp only [gistLocalTrajectory_zero]; exact measurable_fst
  | k + 1 => by
      have ih := measurable_gistLocalTrajectory_fixed G X y η m_t j k
      rw [measurable_pi_iff]; intro r; simp only [gistLocalTrajectory_succ]
      exact ((measurable_pi_apply r).comp ih).sub (((measurable_gistGrad_fixed G X y m_t j r).comp
        (ih.prodMk measurable_snd)).const_smul η)

private lemma measurable_gistGlobalIter_fixed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m : ℕ} (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ) (m_seq : ℕ → Fin d₁ → Fin m) :
    ∀ t : ℕ, Measurable (fun p : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ↦
      gistGlobalIter G X y p.2 η ζ m_seq p.1 t)
  | 0 => by simp only [gistGlobalIter_zero]; exact measurable_fst
  | t + 1 => by
      have ih := measurable_gistGlobalIter_fixed G X y η ζ m_seq t
      rw [measurable_pi_iff]; intro r; simp only [gistGlobalIter_succ]
      exact ((measurable_pi_apply r).comp ih).add (Finset.measurable_sum _ fun j _ ↦
        ((measurable_pi_apply r).comp ((measurable_gistLocalTrajectory_fixed G X y η (m_seq t)
          j ζ).comp (ih.prodMk measurable_snd))).sub ((measurable_pi_apply r).comp ih))

/-- Measurability of the global iterate `gistGlobalIter` on the joint probability space. -/
theorem measurable_gistGlobalIter {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ V) (η : ℝ) (ζ t : ℕ) :
    Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ×
        (Fin T → Fin d₁ → Fin m) ↦
      gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t) :=
  (measurable_of_finite_snd (f := fun q : ((Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
      (Fin d₁ → ℝ)) × (Fin T → Fin d₁ → Fin m) ↦
      gistGlobalIter G X y q.1.2 η ζ (extendMaskSeq hT q.2) q.1.1 t) fun m_seq ↦
    measurable_gistGlobalIter_fixed G X y η ζ (extendMaskSeq hT m_seq) t).comp
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))

/-- Measurability of the round-`k` squared regression error on the joint probability space. -/
theorem measurable_gistIterLoss {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (η : ℝ) (ζ k : ℕ) :
    Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ×
        (Fin T → Fin d₁ → Fin m) ↦ ‖y - gcnOneLayerPred G m X ω.2.1
      (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 k)‖ ^ 2) :=
  (measurable_const.sub ((continuous_gcnOneLayerPred G m X).measurable.comp
    ((measurable_gistGlobalIter (d₁ := d₁) (m := m) G hT X y η ζ k).prodMk
      (measurable_fst.comp measurable_snd)))).norm.pow_const 2

/-- Measurability of the round-`t`, worker-`j` squared subnetwork deviation. -/
theorem measurable_gistIterDev {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ)
    (t : Fin T) (j : Fin m) : Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) ×
      (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) ↦ ‖gcnOneLayerPred G m X ω.2.1
        (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val) - subGcnPred G X ω.2.1
        (ω.2.2 t) j (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t.val)‖ ^ 2) :=
  let hθa := (measurable_gistGlobalIter (d₁ := d₁) (m := m) G hT X y η ζ t.val).prodMk
    (measurable_fst.comp measurable_snd)
  let hsub : Measurable fun q : ((Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ)) ×
      (Fin d₁ → Fin m) ↦ subGcnPred G X q.1.2 q.2 j q.1.1 :=
    measurable_of_finite_snd fun m_t ↦ (continuous_subGcnPred_fixed G X m_t j).measurable
  (((continuous_gcnOneLayerPred G m X).measurable.comp hθa).sub (hsub.comp (hθa.prodMk
    ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))))).norm.pow_const 2

private lemma measurable_maskEntry_eval {d d₁ m T : ℕ} (s : Fin T) (j : Fin m) (r : Fin d₁) :
    Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ×
        (Fin T → Fin d₁ → Fin m) ↦ maskEntry (ω.2.2 s) j r) := by
  simp_rw [maskEntry_def]
  exact (Measurable.of_discrete (f := fun z : Fin m ↦ if z = j then (1 : ℝ) else 0)).comp
    ((measurable_pi_apply r).comp ((measurable_pi_apply s).comp
      (measurable_snd.comp measurable_snd)))

private lemma measurable_slab_ind {d d₁ m T : ℕ} (x : EuclideanSpace ℝ (Fin d)) (rTraj : ℝ)
    (r : Fin d₁) : Measurable (fun ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) ×
      (Fin T → Fin d₁ → Fin m) ↦ if |⟪x, ω.1 r⟫_ℝ| ≤ rTraj * ‖x‖ then (1 : ℝ) else 0) :=
  Measurable.ite (isClosed_le ((innerSL ℝ x).continuous.abs.comp
    ((continuous_apply r).comp continuous_fst)) continuous_const).measurableSet
    measurable_const measurable_const

/-- Measurability of `gistPrefixGoodEvent ... t` for every `t : ℕ`. -/
theorem measurableSet_gistPrefixGoodEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ)
    (s₀ rTraj B₀ B_dev : ℝ) (t : ℕ) : MeasurableSet
      {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m) |
        gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev t ω} := by
  let Ω := (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)
  have hkg : MeasurableSet {ω : Ω | kernelGoodGlobal G X rTraj ω.1} := by
    simp_rw [kernelGoodGlobal_iff, Set.ofPred_forall]; exact MeasurableSet.iInter fun u ↦
      measurableSet_le (Finset.measurable_sum _ fun r _ ↦
        measurable_slab_ind (transformedFeature G X u) rTraj r) measurable_const
  have hrad : MeasurableSet {ω : Ω | ∀ r : Fin d₁, |ω.2.1 r| = 1} := by
    simp_rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun r ↦ (isClosed_eq
      (continuous_abs.comp ((continuous_apply r).comp (continuous_fst.comp continuous_snd)))
      continuous_const).measurableSet
  have hfrob : MeasurableSet {ω : Ω | initWeightFrobSq ω.1 ≤ 2 * (d₁ : ℝ) * (d : ℝ)} := by
    simp_rw [initWeightFrobSq_def]; exact (isClosed_le (continuous_finsetSum _ fun r _ ↦
      ((continuous_apply r).comp continuous_fst).norm.pow 2) continuous_const).measurableSet
  have hloss0 : MeasurableSet {ω : Ω | ‖y - gcnOneLayerPred G m X ω.2.1 ω.1‖ ^ 2 ≤ B₀} :=
    (isClosed_le ((continuous_const.sub ((continuous_gcnOneLayerPred G m X).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).norm.pow 2)
      continuous_const).measurableSet
  have hsteps : MeasurableSet
      {ω : Ω | ∀ s : Fin T, s.val < t → gistStepGood G hT X y η ζ s₀ rTraj B_dev s ω} := by
    simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦ ?_
    have hS : ∀ u r, MeasurableSet {ω : Ω | 0 ≤ ⟪transformedFeature G X u, ω.1 r⟫_ℝ} :=
      fun u r ↦ (isClosed_le continuous_const ((innerSL ℝ (transformedFeature G X
        u)).continuous.comp ((continuous_apply r).comp continuous_fst))).measurableSet
    have hks1 : MeasurableSet {ω : Ω | ∀ j : Fin m, ∀ u v : V,
        |hSub G X (ω.2.2 s) j ω.1 u v - hInf G m X u v| ≤ s₀} := by
      simp_rw [Set.ofPred_forall, hSub_apply]; refine MeasurableSet.iInter fun j ↦
        MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ measurableSet_le
          (continuous_abs.measurable.comp ((measurable_const.mul (Finset.measurable_sum _
            fun r _ ↦ (measurable_maskEntry_eval s j r).mul (Measurable.ite
              ((hS u r).inter (hS v r)) measurable_const measurable_const))).sub
            measurable_const)) measurable_const
    have hks2 : MeasurableSet {ω : Ω | ∀ j : Fin m, ∀ u : V, (∑ r : Fin d₁,
        maskEntry (ω.2.2 s) j r * if |⟪transformedFeature G X u, ω.1 r⟫_ℝ| ≤
          rTraj * ‖transformedFeature G X u‖ then (1 : ℝ) else 0) ≤
        3 / 2 * ((d₁ : ℝ) * rTraj / (m : ℝ))} := by
      simp_rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun u ↦
        measurableSet_le (Finset.measurable_sum _ fun r _ ↦ (measurable_maskEntry_eval s j r).mul
          (measurable_slab_ind (transformedFeature G X u) rTraj r)) measurable_const
    have hdev : MeasurableSet {ω : Ω | ∀ j : Fin m, ‖gcnOneLayerPred G m X ω.2.1
        (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 s.val) - subGcnPred G X ω.2.1
        (ω.2.2 s) j (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 s.val)‖ ^ 2 ≤
        B_dev} := by
      simp_rw [Set.ofPred_forall]; exact MeasurableSet.iInter fun j ↦
        measurableSet_le (measurable_gistIterDev G hT X y η ζ s j) measurable_const
    exact (hks1.inter hks2).inter hdev
  exact ((hkg.inter (hrad.inter (hfrob.inter hloss0))).inter hsteps)

/-- Measurability of the full `T`-round good event `gistGoodEvent`. -/
theorem measurableSet_gistGoodEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (η : ℝ) (ζ : ℕ)
    (s₀ rTraj B₀ B_dev : ℝ) : MeasurableSet
      {ω | gistGoodEvent (d₁ := d₁) (m := m) G hT X y η ζ s₀ rTraj B₀ B_dev ω} :=
  measurableSet_gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev T

end ConstantsAndEvents

/-! ### 2. Width Threshold Bounds and Deterministic Prefix Induction -/

section WidthBoundsAndInduction

private lemma real_width_algebra {n lam0 K L₁ L₂ m_r d1_r s₀ rTraj γ : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m_r) (hlam0_pos : 0 < lam0) (hlam0_le : lam0 ≤ 2 / m_r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hK : 0 ≤ K) (hL2_pos : 0 < L₂) (hL1_nn : 0 ≤ L₁)
    (hL1_le : L₁ ≤ L₂) (hd1_ge1 : 1 ≤ d1_r) (hs₀_eq : s₀ = Real.sqrt (L₂ / (2 * d1_r)))
    (hr_eq : rTraj = K / Real.sqrt d1_r + 10 * m_r * L₁ / d1_r)
    (h30720 : 30720 * (1 - γ)⁻¹ ^ 2 * n ^ 2 * lam0⁻¹ ^ 2 * L₂ ≤ d1_r)
    (h1536 : (1536 * (1 - γ)⁻¹ * n * K * lam0⁻¹) ^ 2 ≤ d1_r) :
    0 ≤ s₀ ∧ 0 ≤ rTraj ∧ rTraj ≤ lam0 / (96 * n) ∧ rTraj ≤ 1 / 2 ∧
      4 * n * s₀ + 12 * n * rTraj / m_r ≤ lam0 / 2 ∧
      3 * (4 * n * s₀ + 24 * n * rTraj / m_r) / lam0 ≤ (1 - γ) / 4 ∧
      (3 / (1 - γ) ^ 2) * (3 * (4 * n * s₀ + 24 * n * rTraj / m_r) / lam0) ^ 2 * 5 ≤
        15 * (1 - γ)⁻¹ ^ 2 * (3 * (4 * n * Real.sqrt (L₂ / 2) + 24 * n *
          (K + 10 * m_r * L₁) / m_r) * lam0⁻¹) ^ 2 / d1_r := by
  have hd1_pos : 0 < d1_r := zero_lt_one.trans_le hd1_ge1
  have hm_pos : 0 < m_r := zero_lt_one.trans_le hm; have hn_pos : 0 < n := zero_lt_one.trans_le hn
  have h1mγ_pos : 0 < 1 - γ := sub_pos.mpr hγ1; have h1mγ_le : 1 - γ ≤ 1 := sub_le_self 1 hγ0.le
  have hm_le_inv : m_r ≤ 2 * lam0⁻¹ := (show m_r = m_r * lam0 * lam0⁻¹ by
    field_simp [hlam0_pos.ne']) ▸ mul_le_mul_of_nonneg_right ((le_div_iff₀' hm_pos).mp hlam0_le)
      (by positivity)
  have hs0_nn : 0 ≤ s₀ := hs₀_eq ▸ Real.sqrt_nonneg _
  have hr_nn : 0 ≤ rTraj := by rw [hr_eq]; positivity
  have hK_div_le : K / Real.sqrt d1_r ≤ lam0 * (1 - γ) / (1536 * n) := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hd1_pos)]
    calc K = lam0 * (1 - γ) / (1536 * n) * (1536 * (1 - γ)⁻¹ * n * K * lam0⁻¹) := by
          field_simp [hlam0_pos.ne', h1mγ_pos.ne', hn_pos.ne']
      _ ≤ lam0 * (1 - γ) / (1536 * n) * Real.sqrt d1_r := mul_le_mul_of_nonneg_left
          ((Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1536)) (by positivity)
  have hs0_le : s₀ ≤ lam0 * (1 - γ) / (240 * n) := by
    rw [hs₀_eq, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩; rw [div_le_iff₀ (by positivity)]
    calc L₂ ≤ (16 / 15 : ℝ) * L₂ := by linarith
      _ = (lam0 * (1 - γ) / (240 * n)) ^ 2 * (2 * (30720 * (1 - γ)⁻¹ ^ 2 * n ^ 2 *
          lam0⁻¹ ^ 2 * L₂)) := by field_simp [hlam0_pos.ne', h1mγ_pos.ne', hn_pos.ne']; ring
      _ ≤ _ := by gcongr
  have hlog_div_le : 10 * m_r * L₁ / d1_r ≤ lam0 * (1 - γ) / (1536 * n) := by
    rw [div_le_iff₀ hd1_pos]
    calc 10 * m_r * L₁ ≤ 10 * (2 * lam0⁻¹) * L₂ := by gcongr
      _ = 20 * lam0⁻¹ * L₂ := by ring
      _ ≤ ((1 - γ)⁻¹ * n) * (20 * lam0⁻¹ * L₂) := le_mul_of_one_le_left (by positivity)
          (one_le_mul_of_one_le_of_one_le ((one_le_inv₀ h1mγ_pos).mpr h1mγ_le) hn)
      _ = lam0 * (1 - γ) / (1536 * n) * (30720 * (1 - γ)⁻¹ ^ 2 * n ^ 2 *
          lam0⁻¹ ^ 2 * L₂) := by field_simp [hlam0_pos.ne', h1mγ_pos.ne', hn_pos.ne']; ring
      _ ≤ _ := by gcongr
  have hr_768 : rTraj ≤ lam0 * (1 - γ) / (768 * n) :=
    hr_eq ▸ (add_le_add hK_div_le hlog_div_le).trans_eq (by ring)
  have hr_96 : rTraj ≤ lam0 / (96 * n) := hr_768.trans (div_le_div₀ (by positivity)
    (mul_le_of_le_one_right hlam0_pos.le h1mγ_le) (by positivity) (by nlinarith only [hn]))
  have hpert_sum : 4 * n * s₀ + 24 * n * rTraj / m_r ≤ lam0 * (1 - γ) / 12 := by
    have h1 : 4 * n * s₀ ≤ lam0 * (1 - γ) / 60 := (mul_le_mul_of_nonneg_left hs0_le
      (by positivity)).trans_eq (by field_simp [hn_pos.ne']; ring)
    have h2 : 24 * n * rTraj / m_r ≤ lam0 * (1 - γ) / 32 := (div_le_self (by positivity) hm).trans
      ((mul_le_mul_of_nonneg_left hr_768 (by positivity)).trans_eq
        (by field_simp [hn_pos.ne']; ring))
    linarith [mul_nonneg hlam0_pos.le h1mγ_pos.le]
  let a := 3 * (4 * n * s₀ + 24 * n * rTraj / m_r) / lam0
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  have hc_prod : Real.sqrt d1_r * a ≤ 3 * (4 * n * Real.sqrt (L₂ / 2) +
      24 * n * (K + 10 * m_r * L₁) / m_r) * lam0⁻¹ := by
    have hs0_p : Real.sqrt d1_r * s₀ = Real.sqrt (L₂ / 2) := by
      rw [hs₀_eq, ← Real.sqrt_mul hd1_pos.le]; congr 1; field_simp [hd1_pos.ne']
    have hr_p : Real.sqrt d1_r * rTraj ≤ K + 10 * m_r * L₁ := by
      rw [hr_eq, mul_add, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hd1_pos).ne']
      rw [show Real.sqrt d1_r * (10 * m_r * L₁ / d1_r) = 10 * m_r * L₁ / Real.sqrt d1_r by
        rw [eq_div_iff (Real.sqrt_pos.mpr hd1_pos).ne', mul_assoc, mul_left_comm,
          Real.mul_self_sqrt hd1_pos.le]; field_simp [hd1_pos.ne']]
      exact add_le_add le_rfl (div_le_self (by positivity)
        (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1_ge1))
    rw [show Real.sqrt d1_r * a = 3 * (4 * n * (Real.sqrt d1_r * s₀) + 24 * n *
        (Real.sqrt d1_r * rTraj) / m_r) * lam0⁻¹ by dsimp only [a]; rw [div_eq_mul_inv]; ring,
      hs0_p]; gcongr
  exact ⟨hs0_nn, hr_nn, hr_96, hr_96.trans ((div_le_div₀ (by norm_num)
    (hlam0_le.trans (div_le_self (by norm_num) hm)) (by norm_num) (by nlinarith only [hn] :
      (96 : ℝ) ≤ 96 * n)).trans (by norm_num)), by
    have := div_le_div_of_nonneg_right (by nlinarith only [hr_nn, hn] :
      12 * n * rTraj ≤ 24 * n * rTraj) hm_pos.le
    have := div_le_div₀ (by positivity) (mul_le_of_le_one_right hlam0_pos.le h1mγ_le)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 12); linarith,
    (div_le_iff₀ hlam0_pos).mpr ((mul_le_mul_of_nonneg_left hpert_sum (by norm_num)).trans_eq
      (by field_simp; ring)), by
    rw [le_div_iff₀ hd1_pos, show (3 / (1 - γ) ^ 2) * a ^ 2 * 5 * d1_r = 15 * (1 - γ)⁻¹ ^ 2 *
      (Real.sqrt d1_r * a) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hd1_pos.le, div_eq_mul_inv, inv_pow]; ring]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) ha_nn) hc_prod 2) (by positivity)⟩

/-- Width-threshold consequences bundling concentration, perturbation, and trajectory-ball
inequalities for `gistWidthThreshold`. -/
theorem width_kernel_and_traj_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T ζ : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hT : 0 < T) (X : V → EuclideanSpace ℝ (Fin d)) (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) (hagg : AggMatrixNonzeroMinEig G)
    (hnp : TransformedNonParallel G X) {C η γ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hη0 : 0 ≤ η) (hd₁_width : gistWidthThreshold G X m T ζ C η γ δ ≤ (d₁ : ℝ)) :
    0 < d₁ ∧ 2 / ((d₁ : ℝ) * (d : ℝ)) ≤ δ / 4 ∧ 0 ≤ gistS0 (V := V) m T d₁ δ ∧
      0 ≤ gistRTraj G d m T ζ d₁ C η δ ∧
      1 / 2 * Real.log (6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / (δ / 4)) ≤
        (d₁ : ℝ) * (gistS0 (V := V) m T d₁ δ) ^ 2 ∧
      Real.log (3 * (Fintype.card V : ℝ) / (δ / 4)) ≤ (d₁ : ℝ) * gistRTraj G d m T ζ d₁ C η δ ∧
      10 * (m : ℝ) * Real.log (3 * (T : ℝ) * m * (Fintype.card V : ℝ) / (δ / 4)) ≤
        (d₁ : ℝ) * gistRTraj G d m T ζ d₁ C η δ ∧
      gistRTraj G d m T ζ d₁ C η δ ≤
        (isHermitian_gistKInf G m X).minEigenvalue / (96 * (Fintype.card V : ℝ)) ∧
      gistRTraj G d m T ζ d₁ C η δ ≤ 1 / 2 ∧
      4 * (Fintype.card V : ℝ) * gistS0 (V := V) m T d₁ δ +
          12 * (Fintype.card V : ℝ) * gistRTraj G d m T ζ d₁ C η δ / (m : ℝ) ≤
        (isHermitian_gistKInf G m X).minEigenvalue / 2 ∧
      3 * (4 * (Fintype.card V : ℝ) * gistS0 (V := V) m T d₁ δ +
            24 * (Fintype.card V : ℝ) * gistRTraj G d m T ζ d₁ C η δ / (m : ℝ)) /
          (isHermitian_gistKInf G m X).minEigenvalue ≤ (1 - γ) / 4 ∧
      (3 / (1 - γ) ^ 2) * (3 * (4 * (Fintype.card V : ℝ) * gistS0 (V := V) m T d₁ δ +
            24 * (Fintype.card V : ℝ) * gistRTraj G d m T ζ d₁ C η δ / (m : ℝ)) /
          (isHermitian_gistKInf G m X).minEigenvalue) ^ 2 * 5 ≤
        gistSteadyConst G X m T ζ C η γ δ / (d₁ : ℝ) ∧
      2 * (T : ℝ) * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
          (Real.sqrt (gistB0 G d m C δ + gistBDev G d m T δ) + Real.sqrt (gistBDev G d m T δ)) ≤
        gistRTraj G d m T ζ d₁ C η δ := by
  have hn_ge : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hT_ge : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hTm_ge : 1 ≤ (T : ℝ) * m * (Fintype.card V : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hT_ge hm_ge) hn_ge
  have hL2_pos : 0 < Real.log (24 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 24)).trans_le (Real.log_le_log (by norm_num)
      ((le_div_iff₀ hδ0).mpr (by
        have := one_le_mul_of_one_le_of_one_le hTm_ge hn_ge; nlinarith only [hδ0, hδ1, this])))
  rw [gistWidthThreshold_def] at hd₁_width
  have h8 : 8 / ((d : ℝ) * δ) ≤ (d₁ : ℝ) :=
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))).trans
      hd₁_width
  have h1536 : (1536 * (1 - γ)⁻¹ * (Fintype.card V : ℝ) * gistKTraj G d m T ζ C η δ *
      (isHermitian_gistKInf G m X).minEigenvalue⁻¹) ^ 2 ≤ (d₁ : ℝ) :=
    ((le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))).trans
      hd₁_width
  have h30720 : 30720 * (1 - γ)⁻¹ ^ 2 * (Fintype.card V : ℝ) ^ 2 *
      (isHermitian_gistKInf G m X).minEigenvalue⁻¹ ^ 2 *
      Real.log (24 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) ≤ (d₁ : ℝ) :=
    (le_add_of_nonneg_left (add_nonneg (by positivity) (sq_nonneg _))).trans hd₁_width
  have hd₁ : 0 < d₁ := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h8)
  have hd1_pos : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  have hL1_nn : 0 ≤ Real.log (12 * (T : ℝ) * m * (Fintype.card V : ℝ) / δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ0).mpr (by nlinarith only [hδ0, hδ1, hTm_ge]))
  have hL1_le : Real.log (12 * (T : ℝ) * m * (Fintype.card V : ℝ) / δ) ≤
      Real.log (24 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by nlinarith only [hTm_ge, hn_ge])
      hδ0.le)
  obtain ⟨hs0_nn, hr_nn, hr_96, hr_half, hpert, hc_gap, hsteady⟩ := real_width_algebra hn_ge hm_ge
    (minEigenvalue_gistKInf_pos G hm X hagg hnp hxhat_ne)
    (minEigenvalue_gistKInf_le_two_div_m G hm X hxhat_ne hxhat_le) hγ0 hγ1
    (by rw [gistKTraj_def]; positivity) hL2_pos hL1_nn hL1_le (Nat.one_le_cast.mpr hd₁)
    (gistS0_def m T d₁ δ) (gistRTraj_def G d m T ζ d₁ C η δ) h30720 h1536
  have hthr3 : 10 * (m : ℝ) * Real.log (3 * (T : ℝ) * m * (Fintype.card V : ℝ) / (δ / 4)) ≤
      (d₁ : ℝ) * gistRTraj G d m T ζ d₁ C η δ := by
    rw [show 3 * (T : ℝ) * m * (Fintype.card V : ℝ) / (δ / 4) = 12 * (T : ℝ) * m *
      (Fintype.card V : ℝ) / δ by ring, gistRTraj_def, mul_add]
    exact le_add_of_nonneg_of_le (mul_nonneg hd1_pos.le (div_nonneg
      (by rw [gistKTraj_def]; positivity) (Real.sqrt_nonneg _)))
      (mul_div_cancel₀ _ hd1_pos.ne').symm.le
  rw [← gistSteadyConst_def G X m T ζ C η γ δ] at hsteady
  refine ⟨hd₁, ?_, hs0_nn, hr_nn, ?_, ?_, hthr3, hr_96, hr_half, hpert, hc_gap, hsteady, ?_⟩
  · have hmul := (div_le_iff₀ (by positivity : 0 < (d : ℝ) * δ)).mp h8
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hmul]
  · rw [show 6 * (T : ℝ) * m * (Fintype.card V : ℝ) ^ 2 / (δ / 4) = 24 * (T : ℝ) * m *
      (Fintype.card V : ℝ) ^ 2 / δ by ring, gistS0_def, Real.sq_sqrt (by positivity)]
    exact (by field_simp [hd1_pos.ne'] : 1 / 2 * Real.log _ = _).le
  · rw [show 3 * (Fintype.card V : ℝ) / (δ / 4) = 12 * (Fintype.card V : ℝ) / δ by ring]
    refine (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ hδ0.le)).trans
      ((le_mul_of_one_le_left hL1_nn (by linarith only [hm_ge] : 1 ≤ 10 * (m : ℝ))).trans ?_)
    · have := one_le_mul_of_one_le_of_one_le hT_ge hm_ge; nlinarith only [hn_ge, this]
    · simpa only [show 3 * (T : ℝ) * m * (Fintype.card V : ℝ) / (δ / 4) =
        12 * (T : ℝ) * m * (Fintype.card V : ℝ) / δ by ring] using hthr3
  · rw [gistRTraj_def, Real.sqrt_div (Nat.cast_nonneg _), show 2 * (T : ℝ) * η * (ζ : ℝ) *
      (Real.sqrt (Fintype.card V : ℝ) / Real.sqrt (d₁ : ℝ)) * (Real.sqrt (gistB0 G d m C δ +
        gistBDev G d m T δ) + Real.sqrt (gistBDev G d m T δ)) = gistKTraj G d m T ζ C η δ /
      Real.sqrt (d₁ : ℝ) by rw [gistKTraj_def]; ring]
    exact le_add_of_nonneg_right (by positivity)

/-- Per-step local budget and patched kernel good event from `gistPrefixGoodEvent`. -/
theorem gistPrefixGoodEvent_step_budget {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hT : 0 < T)
    (X : V → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ V) (η : ℝ) (hη0 : 0 ≤ η)
    (ζ : ℕ) (s₀ rTraj B₀ B_dev : ℝ)
    (hK_le : 2 * (T : ℝ) * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
      (Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev) ≤ rTraj) (tFin : Fin T)
    {ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m)}
    (hω : gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev (tFin.val + 1) ω)
    (hloss_t : ‖y - gcnOneLayerPred G m X ω.2.1
        (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 tFin.val)‖ ^ 2 ≤ B₀ + B_dev)
    (hdisp_t : ∀ r : Fin d₁,
      ‖gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 tFin.val r - ω.1 r‖ ≤
        2 * (tFin.val : ℝ) * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
          (Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev)) :
    KernelGoodEvent G X s₀ rTraj ω.1 (patchMaskSeq ω.2.2 tFin) ∧
      (∀ j : Fin m, ‖y - subGcnPred G X ω.2.1 (ω.2.2 tFin) j
          (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 tFin.val)‖ ≤
          Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev) ∧
      (∀ j : Fin m, ∀ r : Fin d₁, ‖gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT
          (patchMaskSeq ω.2.2 tFin)) ω.1 tFin.val r - ω.1 r‖ + 2 * η * (ζ : ℝ) *
          Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) * ‖y - subGcnPred G X ω.2.1
            ((patchMaskSeq ω.2.2 tFin) tFin) j (gistGlobalIter G X y ω.2.1 η ζ
              (extendMaskSeq hT (patchMaskSeq ω.2.2 tFin)) ω.1 tFin.val)‖ ≤ rTraj) := by
  let θt := gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 tFin.val
  have he_sub : ∀ j : Fin m, ‖y - subGcnPred G X ω.2.1 (ω.2.2 tFin) j θt‖ ≤
      Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev := fun j ↦ by
    have htri := norm_add_le (y - gcnOneLayerPred G m X ω.2.1 θt)
      (gcnOneLayerPred G m X ω.2.1 θt - subGcnPred G X ω.2.1 (ω.2.2 tFin) j θt)
    rw [sub_add_sub_cancel] at htri; exact htri.trans (add_le_add (Real.le_sqrt_of_sq_le hloss_t)
      (Real.le_sqrt_of_sq_le ((hω.2 tFin (Nat.lt_succ_self tFin.val)).2 j)))
  refine ⟨kernelGoodEvent_patchMaskSeq_of_gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev tFin
    hω, he_sub, fun j r ↦ ?_⟩
  rw [gistGlobalIter_extend_patchMaskSeq G hT X y ω.2.1 η ζ ω.2.2 ω.1 tFin (Nat.le_succ _),
    patchMaskSeq_def]; simp only [le_refl, ↓reduceIte]
  have hS_nn : 0 ≤ Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev := by positivity
  have hα_nn : 0 ≤ 2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) := by positivity
  have h1 : ‖gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 tFin.val r - ω.1 r‖ +
      2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
        ‖y - subGcnPred G X ω.2.1 (ω.2.2 tFin) j θt‖ ≤
      ((tFin.val : ℝ) + 1) * (2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
        (Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev)) := by
    have hadd := add_le_add (hdisp_t r) (mul_le_mul_of_nonneg_left (he_sub j) hα_nn)
    linarith [hadd]
  have ht_le : (tFin.val : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast tFin.isLt
  have h2 : ((tFin.val : ℝ) + 1) * (2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
        (Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev)) ≤
      (T : ℝ) * (2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
        (Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev)) :=
    mul_le_mul_of_nonneg_right ht_le (mul_nonneg hα_nn hS_nn)
  have h3 : (T : ℝ) * (2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
        (Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev)) =
      2 * (T : ℝ) * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
        (Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev) := by ring
  exact (h1.trans h2).trans (h3.le.trans hK_le)

/-- Deterministic trajectory invariants (loss envelope, displacement, ball, and Frobenius norm)
propagating inductively along `gistPrefixGoodEvent`. -/
theorem gistPrefixGoodEvent_traj_of_width {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d d₁ m T : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hT : 0 < T) {ζ : ℕ} (hζ : 0 < ζ) (X : V → EuclideanSpace ℝ (Fin d))
    (hagg : AggMatrixNonzeroMinEig G) (hnp : TransformedNonParallel G X)
    (hxhat_ne : ∀ i, transformedFeature G X i ≠ 0)
    (hxhat_le : ∀ i, ‖transformedFeature G X i‖ ≤ 1) (y : EuclideanSpace ℝ V) {C η γ δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη0 : 0 ≤ η)
    (hη : η ≤ (isHermitian_gistKInf G m X).minEigenvalue /
      (16 * (Fintype.card V : ℝ) * aggSquaredL11 G))
    (hd₁_width : gistWidthThreshold G X m T ζ C η γ δ ≤ (d₁ : ℝ)) :
    ∀ t : ℕ, t ≤ T →
      ∀ ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m),
        gistPrefixGoodEvent G hT X y η ζ (gistS0 (V := V) m T d₁ δ)
            (gistRTraj G d m T ζ d₁ C η δ) (gistB0 G d m C δ) (gistBDev G d m T δ) t ω →
          ‖y - gcnOneLayerPred G m X ω.2.1
              (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t)‖ ^ 2 ≤
            gistB0 G d m C δ + gistBDev G d m T δ ∧
          (∀ r : Fin d₁,
            ‖gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t r - ω.1 r‖ ≤
              2 * (t : ℝ) * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
                (Real.sqrt (gistB0 G d m C δ + gistBDev G d m T δ) +
                  Real.sqrt (gistBDev G d m T δ))) ∧
          (∀ r : Fin d₁,
            ‖gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t r - ω.1 r‖ ≤
              gistRTraj G d m T ζ d₁ C η δ) ∧
          initWeightFrobSq (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t) ≤
            5 * (d₁ : ℝ) * (d : ℝ) := by
  obtain ⟨hd₁, _, hs0_nn, hr_nn, _, _, _, hr_96, hr_half, hpert, hc_gap, _, hK_le⟩ :=
    width_kernel_and_traj_bounds G hd hm hT X hxhat_ne hxhat_le hagg hnp hδ0 hδ1 hγ0 hγ1 hη0
      hd₁_width
  have hBdev_nn : 0 ≤ gistBDev G d m T δ := by
    have := aggSquaredL11_nonneg G; have : (0 : ℝ) ≤ (m : ℝ) - 1 :=
      sub_nonneg.mpr (Nat.one_le_cast.mpr hm); rw [gistBDev_def]; positivity
  have hbound : ∀ {s₀ rTraj B₀ B_dev : ℝ}, 0 ≤ s₀ → 0 ≤ rTraj → 0 ≤ B_dev →
      rTraj ≤ (isHermitian_gistKInf G m X).minEigenvalue / (96 * (Fintype.card V : ℝ)) →
      rTraj ≤ 1 / 2 →
      4 * (Fintype.card V : ℝ) * s₀ + 12 * (Fintype.card V : ℝ) * rTraj / (m : ℝ) ≤
        (isHermitian_gistKInf G m X).minEigenvalue / 2 →
      3 * (4 * (Fintype.card V : ℝ) * s₀ + 24 * (Fintype.card V : ℝ) * rTraj / (m : ℝ)) /
        (isHermitian_gistKInf G m X).minEigenvalue ≤ (1 - γ) / 4 →
      2 * (T : ℝ) * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
        (Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev) ≤ rTraj → ∀ t ≤ T,
      ∀ ω : (Fin d₁ → EuclideanSpace ℝ (Fin d)) × (Fin d₁ → ℝ) × (Fin T → Fin d₁ → Fin m),
        gistPrefixGoodEvent G hT X y η ζ s₀ rTraj B₀ B_dev t ω →
        ‖y - gcnOneLayerPred G m X ω.2.1 (gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2)
          ω.1 t)‖ ^ 2 ≤ B₀ + B_dev ∧ (∀ r : Fin d₁, ‖gistGlobalIter G X y ω.2.1 η ζ
          (extendMaskSeq hT ω.2.2) ω.1 t r - ω.1 r‖ ≤ 2 * (t : ℝ) * η * (ζ : ℝ) *
          Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) * (Real.sqrt (B₀ + B_dev) +
          Real.sqrt B_dev)) ∧ (∀ r : Fin d₁, ‖gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT
          ω.2.2) ω.1 t r - ω.1 r‖ ≤ rTraj) ∧ initWeightFrobSq (gistGlobalIter G X y ω.2.1 η ζ
          (extendMaskSeq hT ω.2.2) ω.1 t) ≤ 5 * (d₁ : ℝ) * (d : ℝ) := by
    intro s₀ rTraj B₀ B_dev hs0 hrTraj hBdev hrTraj_le hrTraj_half hpert hc_le_gap hK_le
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have h1mγ_pos : 0 < 1 - γ := sub_pos.mpr hγ1
    let c := 3 * (4 * (Fintype.card V : ℝ) * s₀ + 24 * (Fintype.card V : ℝ) * rTraj / (m : ℝ)) /
      (isHermitian_gistKInf G m X).minEigenvalue
    have hc_le : c ≤ 1 / 4 :=
      hc_le_gap.trans (div_le_div_of_nonneg_right (sub_le_self 1 hγ0.le) (by norm_num))
    have hc_sq_le : (3 / (1 - γ) ^ 2) * c ^ 2 ≤ 1 := by
      have hc_nn : 0 ≤ c := by
        have := minEigenvalue_gistKInf_pos G hm X hagg hnp hxhat_ne; dsimp [c]; positivity
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_nn hc_le_gap 2)
        (by positivity : 0 ≤ 3 / (1 - γ) ^ 2), (by field_simp [h1mγ_pos.ne']; ring :
          (3 / (1 - γ) ^ 2) * ((1 - γ) / 4) ^ 2 = 3 / 16)]
    have hq0 := one_sub_step_eig_nonneg G hm X hxhat_ne hxhat_le hη0 hη
    let p := (1 - η * (isHermitian_gistKInf G m X).minEigenvalue / 2) ^ ζ
    let qg := γ + (1 - γ) * p
    have hp1 : p ≤ 1 := pow_le_one₀ hq0 (one_sub_step_eig_le_one G m X hη0)
    have hqg0 : 0 ≤ qg := by have : 0 ≤ p := pow_nonneg hq0 ζ; dsimp [qg]; positivity
    have hqg1 : qg ≤ 1 := by dsimp [qg]; nlinarith only [h1mγ_pos, hp1]
    have h1mq_eq : 1 - qg = (1 - γ) * (1 - p) := by dsimp [qg]; ring
    have frob_of_ball : ∀ {θ₀ θ : Fin d₁ → EuclideanSpace ℝ (Fin d)},
        initWeightFrobSq θ₀ ≤ 2 * (d₁ : ℝ) * (d : ℝ) → (∀ r, ‖θ r - θ₀ r‖ ≤ rTraj) →
        initWeightFrobSq θ ≤ 5 * (d₁ : ℝ) * (d : ℝ) := fun {θ₀ θ} hf0 hball ↦ by
      rw [initWeightFrobSq_def] at hf0 ⊢
      have hsum_le : ∑ r : Fin d₁, ‖θ r‖ ^ 2 ≤ 2 * ∑ r : Fin d₁, ‖θ₀ r‖ ^ 2 + (d₁ : ℝ) :=
        (Finset.sum_le_sum (g := fun r ↦ 2 * ‖θ₀ r‖ ^ 2 + 1) fun r _ ↦ by
          have htri : ‖θ r‖ ≤ ‖θ₀ r‖ + rTraj := by
            simpa only [add_sub_cancel] using
              (norm_add_le (θ₀ r) (θ r - θ₀ r)).trans (add_le_add le_rfl (hball r))
          nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖θ₀ r‖ - rTraj),
            pow_le_pow_left₀ hrTraj hrTraj_half 2]).trans_eq (by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum])
      have : (d₁ : ℝ) ≤ (d₁ : ℝ) * (d : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg d₁) ((Nat.one_le_cast (α := ℝ)).mpr hd)
      linarith only [hsum_le, hf0, this]
    intro t; induction t with
    | zero =>
        intro _ ω hω; simp only [gistGlobalIter_zero, Nat.cast_zero, mul_zero, zero_mul]
        exact ⟨hω.1.2.2.2.trans (le_add_of_nonneg_right hBdev), fun _ ↦ by simp, fun _ ↦ by
          simpa only [sub_self, norm_zero] using hrTraj, frob_of_ball hω.1.2.2.1 fun _ ↦ by
          simpa only [sub_self, norm_zero] using hrTraj⟩
    | succ t ih =>
        intro ht ω hω
        obtain ⟨hloss_t, hdisp_t, _, _⟩ := ih (Nat.le_of_lt ht) ω
          (gistPrefixGoodEvent_mono G hT X y η ζ s₀ rTraj B₀ B_dev (Nat.le_succ t) hω)
        let tFin : Fin T := ⟨t, ht⟩
        let θ_t := gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 t
        obtain ⟨hkg_patch, he_sub, hbudget⟩ := gistPrefixGoodEvent_step_budget G hT X y η hη0 ζ
          s₀ rTraj B₀ B_dev hK_le tFin hω hloss_t hdisp_t
        obtain ⟨hstep_loss, hstep_disp, _⟩ := norm_sq_gcnOneLayerPred_succ_sub_le G hd₁ hm hT X
          hagg hnp hxhat_ne hxhat_le y hω.1.2.1 hη0 hη hγ0 hγ1 hkg_patch tFin hζ hpert hrTraj_le
          hc_le hbudget
        rw [gistGlobalIter_extend_patchMaskSeq G hT X y ω.2.1 η ζ ω.2.2 ω.1 tFin (Nat.le_refl _),
          gistGlobalIter_extend_patchMaskSeq G hT X y ω.2.1 η ζ ω.2.2 ω.1 tFin (Nat.le_succ _),
          patchMaskSeq_def] at hstep_loss hstep_disp
        simp only [le_refl, ↓reduceIte] at hstep_loss hstep_disp
        have havg_dev : (m : ℝ)⁻¹ * (∑ j : Fin m, ‖gcnOneLayerPred G m X ω.2.1 θ_t -
            subGcnPred G X ω.2.1 (ω.2.2 tFin) j θ_t‖ ^ 2) ≤ B_dev :=
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            (hω.2 tFin (Nat.lt_succ_self t)).2 j) (inv_nonneg.mpr hm_pos.le)).trans_eq
            (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [hm_pos.ne'])
        have hdev_term : (3 / (1 - γ)) * c ^ 2 * (1 - p) * ((m : ℝ)⁻¹ * ∑ j : Fin m,
            ‖gcnOneLayerPred G m X ω.2.1 θ_t - subGcnPred G X ω.2.1 (ω.2.2 tFin) j θ_t‖ ^ 2) ≤
            (1 - qg) * B_dev := by
          have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
          calc _ ≤ (3 / (1 - γ)) * c ^ 2 * (1 - p) * B_dev :=
                mul_le_mul_of_nonneg_left havg_dev (by positivity)
            _ = (1 - qg) * ((3 / (1 - γ) ^ 2) * c ^ 2 * B_dev) := by
                rw [h1mq_eq]; field_simp [h1mγ_pos.ne']
            _ ≤ (1 - qg) * B_dev := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                hc_sq_le hBdev) (sub_nonneg.mpr hqg1)).trans_eq (by ring)
        have hdisp_succ : ∀ r : Fin d₁,
            ‖gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2) ω.1 (t + 1) r - ω.1 r‖ ≤
              2 * ((t + 1 : ℕ) : ℝ) * η * (ζ : ℝ) *
                Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
                (Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev) := fun r ↦ by
          rw [Nat.cast_succ]; exact (hstep_disp r).trans ((add_le_add (hdisp_t r)
            (mul_le_mul_of_nonneg_left (he_sub _) (by positivity))).trans_eq (by ring))
        have hr_succ : ∀ r : Fin d₁, ‖gistGlobalIter G X y ω.2.1 η ζ (extendMaskSeq hT ω.2.2)
            ω.1 (t + 1) r - ω.1 r‖ ≤ rTraj := fun r ↦ by
          have ht_le : ((t + 1 : ℕ) : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht
          have h1 : 2 * ((t + 1 : ℕ) : ℝ) * η * (ζ : ℝ) *
                Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
                (Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev) ≤
              2 * (T : ℝ) * η * (ζ : ℝ) *
                Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
                (Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev) := by
            have hfac : 0 ≤ 2 * η * (ζ : ℝ) * Real.sqrt ((Fintype.card V : ℝ) / (d₁ : ℝ)) *
                (Real.sqrt (B₀ + B_dev) + Real.sqrt B_dev) := by positivity
            have hmul := mul_le_mul_of_nonneg_right ht_le hfac
            linarith
          exact (hdisp_succ r).trans (h1.trans hK_le)
        exact ⟨hstep_loss.trans ((add_le_add (mul_le_mul_of_nonneg_left hloss_t hqg0)
          hdev_term).trans (by
            linarith only [mul_le_of_le_one_left ((sq_nonneg _).trans hω.1.2.2.2) hqg1])),
          hdisp_succ, hr_succ, frob_of_ball hω.1.2.2.1 hr_succ⟩
  exact hbound hs0_nn hr_nn hBdev_nn hr_96 hr_half hpert hc_gap hK_le

end WidthBoundsAndInduction

end Papers.arxiv_2102_10424

end
