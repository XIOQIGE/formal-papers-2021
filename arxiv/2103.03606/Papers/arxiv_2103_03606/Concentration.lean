module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kilian Fatras, Thibault Séjourné, Nicolas
   Courty, Rémi Flamary, "Unbalanced minibatch Optimal Transport; applications to Domain
   Adaptation", arXiv:2103.03606 (v1), https://arxiv.org/abs/2103.03606. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03606.ConcentrationKernel
public import Papers.arxiv_2103_03606.UOTSelector

/-!
# Minibatch Unbalanced OT & Sinkhorn Concentration Bounds (`arXiv:2103.03606v1`, Theorem 1)

This module instantiates the general two-sample kernel and lifted transport-plan concentration
machinery of `ConcentrationKernel` and the UOT boundedness / Borel-measurable selector theory of
`UOTProperties` and `UOTSelector` to formalize Section 4.2 and Appendix B.2.1 of Fatras, Séjourné,
Courty, and Flamary, *Unbalanced minibatch Optimal Transport; applications to Domain Adaptation*
(`arXiv:2103.03606v1`), under standard Lean axioms:

1. **Continuity and Borel measurability of `uotValue` and support-restricted kernels**:
   `continuousOn_uotValue_nonneg`, `upperSemicontinuous_uotValue_max_zero`,
   `measurable_uotValue_max_zero`, `uotMinibatchPlanSolver`.
2. **Custom Lemma 5 (`\label{thm:U_to_mean}`, `appendix.tex:348-358`), Custom Lemma 6
   (`\label{app:inc_U_to_U}`, `appendix.tex:362-381`), and Theorem 1 / Custom Theorem 1.1
   (`\label{thm:inc_U_to_mean}`, `\label{app:inc_U_to_mean}`, `minibatch.tex:80-84`,
   `appendix.tex:385-397`) for $h = \mathrm{OT}_\phi^{\tau, \varepsilon}$**:
   support-bounded measurable-cost, compact-support `ContinuousOn`, and squared-metric-cost
   (`M = Metric.diam (μ.support ∪ ν.support) ^ 2`, `appendix.tex:343`) concentration bounds with
   constant `uotUpperBound φ τ M 1 1`.
3. **Custom Lemma 5, Custom Lemma 6, and Theorem 1 / Custom Theorem 1.1 for
   $h = S_\phi^{\tau, \varepsilon}$**:
   support-bounded measurable-cost, compact-support `ContinuousOn`, and squared-metric-cost
   concentration bounds for `completeMinibatchSinkhorn`, `incompleteMinibatchSinkhorn`, and
   `expectedMinibatchSinkhorn` with constant `sinkhornUpperBound φ τ ε M 1 1`.
4. **Theorem 1 / Custom Theorem 1.2 (`\label{app:thm1_2}`, `minibatch.tex:84-90`,
   `appendix.tex:402-421`)**:
   joint `(X, Y, D_k)` row-sum concentration for `uotMinibatchPlanSolver` (`uotOptimalPlan`) with
   explicit plan mass constant `uotPlanMassBound φ τ ε M 1 1`.
5. **Joint non-vacuity witness (`theorem1_joint_nonvacuity_witness`)**:
   concrete non-Dirac two-point compactly supported Borel probability measures on `ℝ` jointly
   instantiating all hypotheses and conclusions of Theorem 1.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2103_03606

/-! ### 1. Continuity, Semicontinuity, and Borel Measurability of UOT Kernels and Selectors -/

/-- Under the coercivity hypothesis $(\tau > 0 \land \phi'_\infty > 0) \lor \varepsilon > 0$ and
nonnegative weights $\aa, \bb \ge 0$, `uotValue φ τ ε a b` is continuous on the nonnegative cost
cone `{C | ∀ i j, 0 ≤ C i j}` (`appendix.tex:291-312`). -/
theorem continuousOn_uotValue_nonneg {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ContinuousOn (uotValue φ τ ε a b) {C : Matrix ι κ ℝ | ∀ i j, 0 ≤ C i j} :=
  fun _ hC0 ↦ (isLocallyLipschitzAt_uotValue hφ hτ hε hcoerc ha hb hC0).continuousAt
    |>.continuousWithinAt

/-- Unconditionally in $(\tau, \varepsilon) \ge 0$,
`C ↦ uotValue φ τ ε a b (fun i j ↦ max 0 (C i j))` is upper semicontinuous on `Matrix ι κ ℝ`. -/
theorem upperSemicontinuous_uotValue_max_zero {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    UpperSemicontinuous
      (fun C : Matrix ι κ ℝ ↦ uotValue φ τ ε a b (fun i j ↦ max 0 (C i j))) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro y
  have hcont : ∀ P : Matrix ι κ ℝ,
      Continuous (fun C : Matrix ι κ ℝ ↦ uotEnergy φ τ ε a b (fun i j ↦ max 0 (C i j)) P) := by
    intro P
    let K₀ : ℝ := τ * discreteCsiszarDiv φ (planLeftMarginal P) a +
      τ * discreteCsiszarDiv φ (planRightMarginal P) b + ε * planKLDiv a b P
    rw [show (fun C : Matrix ι κ ℝ ↦ uotEnergy φ τ ε a b (fun i j ↦ max 0 (C i j)) P) =
        fun C : Matrix ι κ ℝ ↦ (∑ i : ι, ∑ j : κ, P i j * max 0 (C i j)) + K₀ by
      ext C
      let C' : Matrix ι κ ℝ := fun i j ↦ max 0 (C i j)
      have h0 := uotEnergy_def φ τ ε a b C' P
      have h1 := transportPairing_def P C'
      dsimp only [K₀, C'] at h0 h1 ⊢
      linarith]
    exact (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_const.max
        ((continuous_apply j).comp (continuous_apply i)))).add continuous_const
  have hpre : (fun C : Matrix ι κ ℝ ↦ uotValue φ τ ε a b (fun i j ↦ max 0 (C i j))) ⁻¹'
      Set.Iio y = ⋃ P ∈ uotAdmissiblePlanSet φ τ ε a b,
        {C : Matrix ι κ ℝ | uotEnergy φ τ ε a b (fun i j ↦ max 0 (C i j)) P < y} := by
    ext C; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
    let C' : Matrix ι κ ℝ := fun i j ↦ max 0 (C i j)
    have hbdd : BddBelow (uotEnergy φ τ ε a b C' '' uotAdmissiblePlanSet φ τ ε a b) :=
      ⟨0, by rintro _ ⟨P, hP, rfl⟩
             exact hφ.uotEnergy_nonneg hτ hε ha hb (fun _ _ ↦ le_max_left 0 _) hP.1⟩
    have hne : (uotEnergy φ τ ε a b C' '' uotAdmissiblePlanSet φ τ ε a b).Nonempty :=
      ⟨_, ⟨0, zero_mem_uotAdmissiblePlanSet φ τ ε a b, rfl⟩⟩
    exact (congrArg (· < y) (uotValue_def φ τ ε a b C')).to_iff.trans
      ((csInf_lt_iff hbdd hne).trans
        ⟨fun ⟨_, ⟨P, hP, rfl⟩, hlt⟩ ↦ ⟨P, hP, hlt⟩,
          fun ⟨P, hP, hlt⟩ ↦ ⟨_, ⟨P, hP, rfl⟩, hlt⟩⟩)
  rw [hpre]
  exact isOpen_biUnion fun P _ ↦ isOpen_lt (hcont P) continuous_const

/-- Unconditionally in $(\tau, \varepsilon) \ge 0$,
`C ↦ uotValue φ τ ε a b (fun i j ↦ max 0 (C i j))` is Borel measurable on `Matrix ι κ ℝ`. -/
theorem measurable_uotValue_max_zero {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    Measurable (fun C : Matrix ι κ ℝ ↦ uotValue φ τ ε a b (fun i j ↦ max 0 (C i j))) :=
  (upperSemicontinuous_uotValue_max_zero hφ hτ hε ha hb).measurable

/-- Canonical Borel-measurable optimal UOT minibatch transport-plan solver
$(X, Y, I, J) \mapsto \Pi^*(\uu_m, \uu_m, C(X_I, Y_J))$ (`minibatch.tex:84-90`,
`appendix.tex:402-421`). -/
noncomputable def uotMinibatchPlanSolver (m : ℕ) {n : ℕ} {α β : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → β → ℝ)
    (X : Fin n → α) (Y : Fin n → β) (I J : Fin m ↪ Fin n) : Matrix (Fin m) (Fin m) ℝ :=
  uotOptimalPlan φ τ ε (uniformWeight m) (uniformWeight m)
    (groundCostMatrix c (extractMinibatch X I) (extractMinibatch Y J))

/-- Definitional unfolding of `uotMinibatchPlanSolver`. -/
theorem uotMinibatchPlanSolver_def (m : ℕ) {n : ℕ} {α β : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → β → ℝ)
    (X : Fin n → α) (Y : Fin n → β) (I J : Fin m ↪ Fin n) :
    uotMinibatchPlanSolver m φ τ ε c X Y I J =
      uotOptimalPlan φ τ ε (uniformWeight m) (uniformWeight m)
        (groundCostMatrix c (extractMinibatch X I) (extractMinibatch Y J)) := by
  unfold uotMinibatchPlanSolver; rfl

@[simp, grind =]
theorem uotMinibatchPlanSolver_apply (m : ℕ) {n : ℕ} {α β : Type*}
    (φ : ℝ → ℝ) (τ ε : ℝ) (c : α → β → ℝ)
    (X : Fin n → α) (Y : Fin n → β) (I J : Fin m ↪ Fin n) (r s : Fin m) :
    uotMinibatchPlanSolver m φ τ ε c X Y I J r s =
      uotOptimalPlan φ τ ε (uniformWeight m) (uniformWeight m)
        (groundCostMatrix c (extractMinibatch X I) (extractMinibatch Y J)) r s := by
  unfold uotMinibatchPlanSolver; rfl

private lemma measurable_indicator_of_continuousOn {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {s : Set X} {f : X → ℝ} (hs : MeasurableSet s) (hf : ContinuousOn f s) :
    Measurable (s.indicator f) := by
  classical
  rw [show s.indicator f = s.piecewise f 0 by
    ext x; by_cases hx : x ∈ s <;> simp [Set.piecewise, hx]]
  exact hf.measurable_piecewise continuousOn_const hs

private lemma nonneg_of_support_bounds {α β : Type*}
    [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : α → β → ℝ} {M : ℝ}
    (hc0 : ∀ x ∈ μ.support, ∀ y ∈ ν.support, 0 ≤ c x y)
    (hcM : ∀ x ∈ μ.support, ∀ y ∈ ν.support, c x y ≤ M) : 0 ≤ M := by
  obtain ⟨x₀, hx₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨y₀, hy₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  exact (hc0 x₀ hx₀ y₀ hy₀).trans (hcM x₀ hx₀ y₀ hy₀)

private lemma uotUpperBound_one_nonneg {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ) {τ M : ℝ}
    (hM : 0 ≤ M) : 0 ≤ uotUpperBound φ τ M 1 1 := by
  rw [uotUpperBound_def, hφ.map_one]; linarith

private lemma sinkhornUpperBound_one_nonneg {φ : ℝ → ℝ} (hφ : IsEntropyGenerator φ) {τ ε M : ℝ}
    (hM : 0 ≤ M) : 0 ≤ sinkhornUpperBound φ τ ε M 1 1 := by
  rw [sinkhornUpperBound_same_eq_two_mul_uotUpperBound]
  exact mul_nonneg zero_le_two (uotUpperBound_one_nonneg hφ hM)

private lemma uotPlanMassBound_one_nonneg {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε) (hM : 0 ≤ M) :
    0 ≤ uotPlanMassBound φ τ ε M 1 1 := by
  have hu := uniformWeight_nonneg 1
  obtain ⟨P, hP⟩ := nonempty_uotOptimalPlanSet hφ hτ hε hcoerc hu hu
    (C := (0 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ _ ↦ le_rfl)
  have hle := uotOptimalPlan_totalMass_le hφ hτ hε hcoerc hu hu (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ hM) hP
  rw [vectorMass_uniformWeight (by omega : 1 ≤ 1)] at hle
  exact (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hP.1.1 i j).trans hle

private lemma measurable_indicator_uotKernel {m : ℕ} {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S_α : Set α} {S_β : Set β} (hSα : MeasurableSet S_α) (hSβ : MeasurableSet S_β)
    {c : α → β → ℝ} (hc0 : ∀ x ∈ S_α, ∀ y ∈ S_β, 0 ≤ c x y)
    (hc_ind : Measurable ((S_α ×ˢ S_β).indicator fun p : α × β ↦ c p.1 p.2)) :
    Measurable ((minibatchTupleSupport m S_α S_β).indicator
      (fun p : (Fin m → α) × (Fin m → β) ↦
        uotValue φ τ ε (uniformWeight m) (uniformWeight m) (groundCostMatrix c p.1 p.2))) := by
  have hraw : Measurable (fun p : (Fin m → α) × (Fin m → β) ↦
      (fun r s : Fin m ↦ (S_α ×ˢ S_β).indicator (fun q ↦ c q.1 q.2) (p.1 r, p.2 s) :
        Matrix (Fin m) (Fin m) ℝ)) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun s ↦
      hc_ind.comp (((measurable_pi_apply r).comp measurable_fst).prodMk
        ((measurable_pi_apply s).comp measurable_snd))
  have hmeas_g : Measurable (fun p : (Fin m → α) × (Fin m → β) ↦
      uotValue φ τ ε (uniformWeight m) (uniformWeight m)
        (fun r s ↦ max 0 ((S_α ×ˢ S_β).indicator (fun q ↦ c q.1 q.2) (p.1 r, p.2 s)))) :=
    (measurable_uotValue_max_zero hφ hτ hε (uniformWeight_nonneg m) (uniformWeight_nonneg m)).comp
      hraw
  have heq : (minibatchTupleSupport m S_α S_β).indicator
      (fun p : (Fin m → α) × (Fin m → β) ↦
        uotValue φ τ ε (uniformWeight m) (uniformWeight m) (groundCostMatrix c p.1 p.2)) =
      (minibatchTupleSupport m S_α S_β).indicator
        (fun p : (Fin m → α) × (Fin m → β) ↦
          uotValue φ τ ε (uniformWeight m) (uniformWeight m)
            (fun r s ↦ max 0 ((S_α ×ˢ S_β).indicator (fun q ↦ c q.1 q.2) (p.1 r, p.2 s)))) := by
    ext p; classical by_cases hp : p ∈ minibatchTupleSupport m S_α S_β
    · have hp' := mem_minibatchTupleSupport_iff.mp hp
      simp only [Set.indicator_of_mem hp]; congr 1; ext r s
      have hmem : (p.1 r, p.2 s) ∈ S_α ×ˢ S_β := ⟨hp'.1 r, hp'.2 s⟩
      rw [Set.indicator_of_mem hmem, groundCostMatrix_apply, max_eq_right (hc0 _ hmem.1 _ hmem.2)]
    · simp [Set.indicator_of_notMem hp]
  rw [heq]; exact hmeas_g.indicator (measurableSet_minibatchTupleSupport m hSα hSβ)

private lemma measurable_indicator_sinkhornKernel {m : ℕ} {φ : ℝ → ℝ} {τ ε : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α : Type*} [MeasurableSpace α] {S : Set α} (hS : MeasurableSet S)
    {c : α → α → ℝ} (hc0 : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ c x y)
    (hc_ind : Measurable ((S ×ˢ S).indicator fun p : α × α ↦ c p.1 p.2)) :
    Measurable ((minibatchTupleSupport m S S).indicator
      (fun p : (Fin m → α) × (Fin m → α) ↦ minibatchSinkhornKernel m φ τ ε c p.1 p.2)) := by
  have hXY := measurable_indicator_uotKernel (m := m) hφ hτ hε hS hS hc0 hc_ind
  have hXX : Measurable ((minibatchTupleSupport m S S).indicator
      (fun p : (Fin m → α) × (Fin m → α) ↦
        uotValue φ τ ε (uniformWeight m) (uniformWeight m) (groundCostMatrix c p.1 p.1))) := by
    have heq : (minibatchTupleSupport m S S).indicator
        (fun p : (Fin m → α) × (Fin m → α) ↦
          uotValue φ τ ε (uniformWeight m) (uniformWeight m) (groundCostMatrix c p.1 p.1)) =
        (minibatchTupleSupport m S S).indicator
          ((minibatchTupleSupport m S S).indicator
            (fun q : (Fin m → α) × (Fin m → α) ↦
              uotValue φ τ ε (uniformWeight m) (uniformWeight m) (groundCostMatrix c q.1 q.2)) ∘
            fun p ↦ (p.1, p.1)) := by
      ext p; classical by_cases hp : p ∈ minibatchTupleSupport m S S
      · have hp1 : (p.1, p.1) ∈ minibatchTupleSupport m S S :=
          mem_minibatchTupleSupport_iff.mpr ⟨(mem_minibatchTupleSupport_iff.mp hp).1,
            (mem_minibatchTupleSupport_iff.mp hp).1⟩
        simp [Set.indicator_of_mem hp, Set.indicator_of_mem hp1]
      · simp [Set.indicator_of_notMem hp]
    rw [heq]
    exact (hXY.comp (measurable_fst.prodMk measurable_fst)).indicator
      (measurableSet_minibatchTupleSupport m hS hS)
  have hYY : Measurable ((minibatchTupleSupport m S S).indicator
      (fun p : (Fin m → α) × (Fin m → α) ↦
        uotValue φ τ ε (uniformWeight m) (uniformWeight m) (groundCostMatrix c p.2 p.2))) := by
    have heq : (minibatchTupleSupport m S S).indicator
        (fun p : (Fin m → α) × (Fin m → α) ↦
          uotValue φ τ ε (uniformWeight m) (uniformWeight m) (groundCostMatrix c p.2 p.2)) =
        (minibatchTupleSupport m S S).indicator
          ((minibatchTupleSupport m S S).indicator
            (fun q : (Fin m → α) × (Fin m → α) ↦
              uotValue φ τ ε (uniformWeight m) (uniformWeight m) (groundCostMatrix c q.1 q.2)) ∘
            fun p ↦ (p.2, p.2)) := by
      ext p; classical by_cases hp : p ∈ minibatchTupleSupport m S S
      · have hp2 : (p.2, p.2) ∈ minibatchTupleSupport m S S :=
          mem_minibatchTupleSupport_iff.mpr ⟨(mem_minibatchTupleSupport_iff.mp hp).2,
            (mem_minibatchTupleSupport_iff.mp hp).2⟩
        simp [Set.indicator_of_mem hp, Set.indicator_of_mem hp2]
      · simp [Set.indicator_of_notMem hp]
    rw [heq]
    exact (hXY.comp (measurable_snd.prodMk measurable_snd)).indicator
      (measurableSet_minibatchTupleSupport m hS hS)
  have heq : (minibatchTupleSupport m S S).indicator
      (fun p : (Fin m → α) × (Fin m → α) ↦ minibatchSinkhornKernel m φ τ ε c p.1 p.2) =
      fun p ↦ (minibatchTupleSupport m S S).indicator
          (fun q ↦ uotValue φ τ ε (uniformWeight m) (uniformWeight m) (groundCostMatrix c q.1 q.2))
          p
        - (1 / 2 : ℝ) * (minibatchTupleSupport m S S).indicator
          (fun q ↦ uotValue φ τ ε (uniformWeight m) (uniformWeight m) (groundCostMatrix c q.1 q.1))
          p
        - (1 / 2 : ℝ) * (minibatchTupleSupport m S S).indicator
          (fun q ↦ uotValue φ τ ε (uniformWeight m) (uniformWeight m) (groundCostMatrix c q.2 q.2))
          p := by
    ext p; classical by_cases hp : p ∈ minibatchTupleSupport m S S
    · simp only [Set.indicator_of_mem hp, minibatchSinkhornKernel_apply,
        unbalancedSinkhornDiv_def]
      ring
    · simp [Set.indicator_of_notMem hp]
  rw [heq]
  exact (hXY.sub (measurable_const.mul hXX)).sub (measurable_const.mul hYY)

/-! ### 2. Custom Lemmas 5 & 6 and Theorem 1.1 for $h = \mathrm{OT}_\phi^{\tau, \varepsilon}$ -/

private lemma uotKernel_bounds_on_support {m : ℕ} (hm : 1 ≤ m) {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α β : Type*} {S_α : Set α} {S_β : Set β} {c : α → β → ℝ}
    (hc0 : ∀ x ∈ S_α, ∀ y ∈ S_β, 0 ≤ c x y) (hcM : ∀ x ∈ S_α, ∀ y ∈ S_β, c x y ≤ M) :
    ∀ xm ym : Fin m → _, (∀ r, xm r ∈ S_α) → (∀ r, ym r ∈ S_β) →
      uotValue φ τ ε (uniformWeight m) (uniformWeight m) (groundCostMatrix c xm ym) ∈
        Set.Icc 0 (uotUpperBound φ τ M 1 1) := by
  intro xm ym hxm hym
  have hu := uniformWeight_nonneg m
  have hC0 : ∀ r s, 0 ≤ groundCostMatrix c xm ym r s := fun r s ↦ hc0 _ (hxm r) _ (hym s)
  have hCM : ∀ r s, groundCostMatrix c xm ym r s ≤ M := fun r s ↦ hcM _ (hxm r) _ (hym s)
  refine ⟨hφ.uotValue_nonneg hτ hε hu hu hC0, ?_⟩
  simpa only [vectorMass_uniformWeight hm] using uotValue_le_uotUpperBound hφ hτ hε hu hu hC0 hCM

private lemma completeMinibatchOT_uotValue_of_indicator
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [OpensMeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : α → β → ℝ}
    (hc_ind : Measurable ((μ.support ×ˢ ν.support).indicator fun p : α × β ↦ c p.1 p.2))
    (hc0 : ∀ x ∈ μ.support, ∀ y ∈ ν.support, 0 ≤ c x y)
    (hcM : ∀ x ∈ μ.support, ∀ y ∈ ν.support, c x y ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {p : (Fin n → α) × (Fin n → β) |
        |completeMinibatchOT (m := m) (uotValue φ τ ε) c p.1 p.2 -
            expectedMinibatchOT (m := m) (uotValue φ τ ε) c μ ν| ≤
          uotUpperBound φ τ M 1 1 * Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ)))} := by
  have hM0 := nonneg_of_support_bounds μ ν hc0 hcM
  have hIcc := uotKernel_bounds_on_support (m := m) hm hφ hτ hε hc0 hcM
  simp_rw [completeMinibatchOT_eq_completeMinibatchKernel,
    expectedMinibatchOT_eq_expectedMinibatchKernel]
  exact completeMinibatchKernel_concentration_of_ae_mem hm hmn μ ν
    Measure.isClosed_support.measurableSet Measure.isClosed_support.measurableSet
    Measure.measure_compl_support Measure.measure_compl_support
    (uotUpperBound_one_nonneg hφ hM0)
    (measurable_indicator_uotKernel hφ hτ hε Measure.isClosed_support.measurableSet
      Measure.isClosed_support.measurableSet hc0 hc_ind)
    (fun xm xm' ym ym' hxm hxm' hym hym' ↦ abs_sub_le_iff.mpr
      ⟨by linarith [(hIcc xm ym hxm hym).2, (hIcc xm' ym' hxm' hym').1],
       by linarith [(hIcc xm' ym' hxm' hym').2, (hIcc xm ym hxm hym).1]⟩) hδ0 hδ1

private lemma incompleteMinibatchOT_uotValue_sub_expected_of_indicator
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {φ : ℝ → ℝ} {τ ε M : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [OpensMeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : α → β → ℝ}
    (hc_ind : Measurable ((μ.support ×ˢ ν.support).indicator fun p : α × β ↦ c p.1 p.2))
    (hc0 : ∀ x ∈ μ.support, ∀ y ∈ ν.support, 0 ≤ c x y)
    (hcM : ∀ x ∈ μ.support, ∀ y ∈ ν.support, c x y ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchOT (uotValue φ τ ε) c q.1.1 q.1.2 q.2 -
              expectedMinibatchOT (m := m) (uotValue φ τ ε) c μ ν| ≤
            uotUpperBound φ τ M 1 1 *
              (Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ))) +
                Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)))} := by
  have hM0 := nonneg_of_support_bounds μ ν hc0 hcM
  have hIcc := uotKernel_bounds_on_support (m := m) hm hφ hτ hε hc0 hcM
  simp_rw [incompleteMinibatchOT_eq_incompleteMinibatchKernel,
    expectedMinibatchOT_eq_expectedMinibatchKernel]
  exact incompleteMinibatchKernel_sub_expected_of_ae_mem hm hmn hk μ ν
    Measure.isClosed_support.measurableSet Measure.isClosed_support.measurableSet
    Measure.measure_compl_support Measure.measure_compl_support
    (uotUpperBound_one_nonneg hφ hM0)
    (measurable_indicator_uotKernel hφ hτ hε Measure.isClosed_support.measurableSet
      Measure.isClosed_support.measurableSet hc0 hc_ind)
    (fun xm ym hxm hym ↦ by rw [abs_of_nonneg (hIcc xm ym hxm hym).1]; exact (hIcc xm ym hxm hym).2)
    (fun xm xm' ym ym' hxm hxm' hym hym' ↦ abs_sub_le_iff.mpr
      ⟨by linarith [(hIcc xm ym hxm hym).2, (hIcc xm' ym' hxm' hym').1],
       by linarith [(hIcc xm' ym' hxm' hym').2, (hIcc xm ym hxm hym).1]⟩) hδ0 hδ1

/-- **Custom Lemma 5 for $h = \mathrm{OT}_\phi^{\tau, \varepsilon}$** (`\label{thm:U_to_mean}`,
`appendix.tex:348-358`): two-sample U-statistic concentration bound between
`completeMinibatchOT (m := m) (uotValue φ τ ε) c` and
`expectedMinibatchOT (m := m) (uotValue φ τ ε) c μ ν` on support-bounded measurable ground cost
$0 \le c \le M$ on $\mathrm{supp}(\mu) \times \mathrm{supp}(\nu)$. -/
theorem completeMinibatchOT_uotValue_concentration_bound
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [OpensMeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : α → β → ℝ}
    (hc_meas : Measurable (fun p : α × β ↦ c p.1 p.2))
    (hc0 : ∀ x ∈ μ.support, ∀ y ∈ ν.support, 0 ≤ c x y)
    (hcM : ∀ x ∈ μ.support, ∀ y ∈ ν.support, c x y ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {p : (Fin n → α) × (Fin n → β) |
        |completeMinibatchOT (m := m) (uotValue φ τ ε) c p.1 p.2 -
            expectedMinibatchOT (m := m) (uotValue φ τ ε) c μ ν| ≤
          uotUpperBound φ τ M 1 1 * Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ)))} :=
  completeMinibatchOT_uotValue_of_indicator hm hmn hφ hτ hε μ ν
    (hc_meas.indicator (Measure.isClosed_support.measurableSet.prod
      Measure.isClosed_support.measurableSet)) hc0 hcM hδ0 hδ1

/-- **Custom Lemma 6 for $h = \mathrm{OT}_\phi^{\tau, \varepsilon}$** (`\label{app:inc_U_to_U}`,
`appendix.tex:362-381`): subsampling deviation bound between
`incompleteMinibatchOT (uotValue φ τ ε)` and `completeMinibatchOT (m := m) (uotValue φ τ ε)` with
constant `uotUpperBound φ τ M 1 1`. -/
theorem incompleteMinibatchOT_uotValue_sub_complete_bound
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {φ : ℝ → ℝ} {τ ε M : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [OpensMeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : α → β → ℝ}
    (hc_meas : Measurable (fun p : α × β ↦ c p.1 p.2))
    (hc0 : ∀ x ∈ μ.support, ∀ y ∈ ν.support, 0 ≤ c x y)
    (hcM : ∀ x ∈ μ.support, ∀ y ∈ ν.support, c x y ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchOT (uotValue φ τ ε) c q.1.1 q.1.2 q.2 -
              completeMinibatchOT (m := m) (uotValue φ τ ε) c q.1.1 q.1.2| ≤
            uotUpperBound φ τ M 1 1 * Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ))} := by
  have hM0 := nonneg_of_support_bounds μ ν hc0 hcM
  have hIcc := uotKernel_bounds_on_support (m := m) hm hφ hτ hε hc0 hcM
  simp_rw [incompleteMinibatchOT_eq_incompleteMinibatchKernel,
    completeMinibatchOT_eq_completeMinibatchKernel]
  exact incompleteMinibatchKernel_sub_complete_of_ae_mem hmn hk μ ν
    Measure.isClosed_support.measurableSet Measure.isClosed_support.measurableSet
    Measure.measure_compl_support Measure.measure_compl_support
    (uotUpperBound_one_nonneg hφ hM0)
    (measurable_indicator_uotKernel hφ hτ hε Measure.isClosed_support.measurableSet
      Measure.isClosed_support.measurableSet hc0
      (hc_meas.indicator (Measure.isClosed_support.measurableSet.prod
        Measure.isClosed_support.measurableSet)))
    (fun xm ym hxm hym ↦ by rw [abs_of_nonneg (hIcc xm ym hxm hym).1]; exact (hIcc xm ym hxm hym).2)
    hδ0 hδ1

/-- **Theorem 1 / Custom Theorem 1.1 for $h = \mathrm{OT}_\phi^{\tau, \varepsilon}$**
(`\label{thm:inc_U_to_mean}`, `\label{app:inc_U_to_mean}`, `minibatch.tex:80-84`,
`appendix.tex:385-397`): maximal deviation bound between `incompleteMinibatchOT (uotValue φ τ ε)`
and `expectedMinibatchOT (m := m) (uotValue φ τ ε)` with exact constant
`uotUpperBound φ τ M 1 1`. -/
theorem incompleteMinibatchOT_uotValue_sub_expected_bound
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {φ : ℝ → ℝ} {τ ε M : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [OpensMeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : α → β → ℝ}
    (hc_meas : Measurable (fun p : α × β ↦ c p.1 p.2))
    (hc0 : ∀ x ∈ μ.support, ∀ y ∈ ν.support, 0 ≤ c x y)
    (hcM : ∀ x ∈ μ.support, ∀ y ∈ ν.support, c x y ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchOT (uotValue φ τ ε) c q.1.1 q.1.2 q.2 -
              expectedMinibatchOT (m := m) (uotValue φ τ ε) c μ ν| ≤
            uotUpperBound φ τ M 1 1 *
              (Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ))) +
                Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)))} :=
  incompleteMinibatchOT_uotValue_sub_expected_of_indicator hm hmn hk hφ hτ hε μ ν
    (hc_meas.indicator (Measure.isClosed_support.measurableSet.prod
      Measure.isClosed_support.measurableSet)) hc0 hcM hδ0 hδ1

/-- **Compact-support `ContinuousOn` corollary of Theorem 1 / Custom Theorem 1.1 for
$h = \mathrm{OT}_\phi^{\tau, \varepsilon}$** (`minibatch.tex:80-84`, `appendix.tex:343, 385-397`):
if `IsCompact μ.support`, `IsCompact ν.support`, and $c$ is continuous and nonnegative on
$\mathrm{supp}(\mu) \times \mathrm{supp}(\nu)$, there exists $M \ge 0$ bounding $c$ on
$\mathrm{supp}(\mu) \times \mathrm{supp}(\nu)$ for which the maximal deviation bound holds. -/
theorem exists_incompleteMinibatchOT_uotValue_sub_expected_of_isCompact
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [OpensMeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact μ.support) (hν_comp : IsCompact ν.support)
    {c : α → β → ℝ} (hc_cont : ContinuousOn (fun p : α × β ↦ c p.1 p.2) (μ.support ×ˢ ν.support))
    (hc0 : ∀ x ∈ μ.support, ∀ y ∈ ν.support, 0 ≤ c x y)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ M ≥ 0, (∀ x ∈ μ.support, ∀ y ∈ ν.support, c x y ≤ M) ∧
      1 - δ ≤
        (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
          (minibatchDrawLaw m n k)).real
          {q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) |
            |incompleteMinibatchOT (uotValue φ τ ε) c q.1.1 q.1.2 q.2 -
                expectedMinibatchOT (m := m) (uotValue φ τ ε) c μ ν| ≤
              uotUpperBound φ τ M 1 1 *
                (Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ))) +
                  Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)))} := by
  have hne : (μ.support ×ˢ ν.support).Nonempty :=
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)).prod
      (Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν))
  obtain ⟨p_max, hp_max, hmax⟩ := (hμ_comp.prod hν_comp).exists_isMaxOn hne hc_cont
  have hcM : ∀ x ∈ μ.support, ∀ y ∈ ν.support, c x y ≤ c p_max.1 p_max.2 :=
    fun x hx y hy ↦ isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩
  refine ⟨c p_max.1 p_max.2, hc0 _ hp_max.1 _ hp_max.2, hcM,
    incompleteMinibatchOT_uotValue_sub_expected_of_indicator hm hmn hk hφ hτ hε μ ν
      (measurable_indicator_of_continuousOn
        (Measure.isClosed_support.measurableSet.prod Measure.isClosed_support.measurableSet)
        hc_cont) hc0 hcM hδ0 hδ1⟩

private lemma sqDist_le_diam_sq_of_isCompact {α : Type*} [PseudoMetricSpace α]
    {S : Set α} (hS : IsCompact S) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ^ 2 ≤ Metric.diam S ^ 2 :=
  pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem hS.isBounded hx hy) 2

/-- **Squared-metric-cost Theorem 1 / Custom Theorem 1.1 for $h = \mathrm{OT}_\phi^{\tau,
\varepsilon}$** (`minibatch.tex:80-84`, `appendix.tex:343, 385-397`): on a second-countable
pseudo-metric space with compactly supported $\mu, \nu$ and $c(x, y) = d(x, y)^2$, the maximal
deviation bound holds with exact paper constant $M = \mathrm{diam}(\mathrm{supp}(\mu) \cup
\mathrm{supp}(\nu))^2$. -/
theorem incompleteMinibatchOT_uotValue_sqDist_sub_expected_bound
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact μ.support) (hν_comp : IsCompact ν.support)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let M := Metric.diam (μ.support ∪ ν.support) ^ 2
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → α)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchOT (uotValue φ τ ε) (fun x y ↦ dist x y ^ 2) q.1.1 q.1.2 q.2 -
              expectedMinibatchOT (m := m) (uotValue φ τ ε) (fun x y ↦ dist x y ^ 2) μ ν| ≤
            uotUpperBound φ τ M 1 1 *
              (Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ))) +
                Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)))} :=
  incompleteMinibatchOT_uotValue_sub_expected_bound hm hmn hk hφ hτ hε μ ν
    (continuous_dist.pow 2).measurable (fun _ _ _ _ ↦ sq_nonneg _)
    (fun _ hx _ hy ↦ sqDist_le_diam_sq_of_isCompact (hμ_comp.union hν_comp)
      (Set.mem_union_left _ hx) (Set.mem_union_right _ hy)) hδ0 hδ1

/-! ### 3. Custom Lemmas 5 & 6 and Theorem 1.1 for $h = S_\phi^{\tau, \varepsilon}$ -/

private lemma sinkhornKernel_bounds_on_union {m : ℕ} (hm : 1 ≤ m) {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α : Type*} {S : Set α} {c : α → α → ℝ}
    (hc0 : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ c x y) (hcM : ∀ x ∈ S, ∀ y ∈ S, c x y ≤ M) :
    ∀ xm ym : Fin m → α, (∀ r, xm r ∈ S) → (∀ r, ym r ∈ S) →
      minibatchSinkhornKernel m φ τ ε c xm ym ∈
        Set.Icc (-uotUpperBound φ τ M 1 1) (uotUpperBound φ τ M 1 1) := by
  intro xm ym hxm hym
  rw [minibatchSinkhornKernel_apply]
  simpa only [vectorMass_uniformWeight hm] using
    unbalancedSinkhornDiv_same_mem_Icc hφ hτ hε (uniformWeight_nonneg m)
      (C_XY := groundCostMatrix c xm ym) (C_XX := groundCostMatrix c xm xm)
      (C_YY := groundCostMatrix c ym ym)
      (fun r s ↦ hc0 _ (hxm r) _ (hym s)) (fun r s ↦ hcM _ (hxm r) _ (hym s))
      (fun r r' ↦ hc0 _ (hxm r) _ (hxm r')) (fun r r' ↦ hcM _ (hxm r) _ (hxm r'))
      (fun s s' ↦ hc0 _ (hym s) _ (hym s')) (fun s s' ↦ hcM _ (hym s) _ (hym s'))

private lemma incompleteMinibatchSinkhorn_sub_expected_of_indicator
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {φ : ℝ → ℝ} {τ ε M : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : α → α → ℝ}
    (hc_ind : Measurable
      (((μ.support ∪ ν.support) ×ˢ (μ.support ∪ ν.support)).indicator fun p : α × α ↦ c p.1 p.2))
    (hc0 : ∀ x ∈ μ.support ∪ ν.support, ∀ y ∈ μ.support ∪ ν.support, 0 ≤ c x y)
    (hcM : ∀ x ∈ μ.support ∪ ν.support, ∀ y ∈ μ.support ∪ ν.support, c x y ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → α)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchSinkhorn m φ τ ε c q.1.1 q.1.2 q.2 -
              expectedMinibatchSinkhorn m φ τ ε c μ ν| ≤
            sinkhornUpperBound φ τ ε M 1 1 *
              (Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ))) +
                Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)))} := by
  let S := μ.support ∪ ν.support
  have hS_meas : MeasurableSet S :=
    Measure.isClosed_support.measurableSet.union Measure.isClosed_support.measurableSet
  have hμS : μ Sᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left)
      Measure.measure_compl_support
  have hνS : ν Sᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right)
      Measure.measure_compl_support
  have hM0 : 0 ≤ M := nonneg_of_support_bounds μ ν
    (fun x hx y hy ↦ hc0 x (Set.mem_union_left _ hx) y (Set.mem_union_right _ hy))
    (fun x hx y hy ↦ hcM x (Set.mem_union_left _ hx) y (Set.mem_union_right _ hy))
  have hOT0 := uotUpperBound_one_nonneg hφ (τ := τ) hM0
  have hIcc := sinkhornKernel_bounds_on_union hm hφ hτ hε hc0 hcM
  have hS_eq := sinkhornUpperBound_same_eq_two_mul_uotUpperBound φ τ ε M 1
  simp_rw [incompleteMinibatchSinkhorn_def, expectedMinibatchSinkhorn_def]
  exact incompleteMinibatchKernel_sub_expected_of_ae_mem hm hmn hk μ ν
    hS_meas hS_meas hμS hνS (sinkhornUpperBound_one_nonneg hφ hM0)
    (measurable_indicator_sinkhornKernel hφ hτ hε hS_meas hc0 hc_ind)
    (fun xm ym hxm hym ↦ by
      have h := hIcc xm ym hxm hym
      exact (abs_le.mpr ⟨h.1, h.2⟩).trans (by rw [hS_eq]; linarith))
    (fun xm xm' ym ym' hxm hxm' hym hym' ↦ by
      have h1 := hIcc xm ym hxm hym; have h2 := hIcc xm' ym' hxm' hym'
      rw [hS_eq]; exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩)
    hδ0 hδ1

/-- **Custom Lemma 5 for $h = S_\phi^{\tau, \varepsilon}$** (`\label{thm:U_to_mean}`,
`appendix.tex:348-358`): two-sample U-statistic concentration bound between
`completeMinibatchSinkhorn` and `expectedMinibatchSinkhorn` with constant
`sinkhornUpperBound φ τ ε M 1 1`. -/
theorem completeMinibatchSinkhorn_concentration_bound
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {φ : ℝ → ℝ} {τ ε M : ℝ}
    (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : α → α → ℝ} (hc_meas : Measurable (fun p : α × α ↦ c p.1 p.2))
    (hc0 : ∀ x ∈ μ.support ∪ ν.support, ∀ y ∈ μ.support ∪ ν.support, 0 ≤ c x y)
    (hcM : ∀ x ∈ μ.support ∪ ν.support, ∀ y ∈ μ.support ∪ ν.support, c x y ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).real
      {p : (Fin n → α) × (Fin n → α) |
        |completeMinibatchSinkhorn m φ τ ε c p.1 p.2 -
            expectedMinibatchSinkhorn m φ τ ε c μ ν| ≤
          sinkhornUpperBound φ τ ε M 1 1 * Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ)))} := by
  let S := μ.support ∪ ν.support
  have hS_meas : MeasurableSet S :=
    Measure.isClosed_support.measurableSet.union Measure.isClosed_support.measurableSet
  have hM0 : 0 ≤ M := nonneg_of_support_bounds μ ν
    (fun x hx y hy ↦ hc0 x (Set.mem_union_left _ hx) y (Set.mem_union_right _ hy))
    (fun x hx y hy ↦ hcM x (Set.mem_union_left _ hx) y (Set.mem_union_right _ hy))
  have hIcc := sinkhornKernel_bounds_on_union hm hφ hτ hε hc0 hcM
  have hS_eq := sinkhornUpperBound_same_eq_two_mul_uotUpperBound φ τ ε M 1
  simp_rw [completeMinibatchSinkhorn_def, expectedMinibatchSinkhorn_def]
  exact completeMinibatchKernel_concentration_of_ae_mem hm hmn μ ν hS_meas hS_meas
    (measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left)
      Measure.measure_compl_support)
    (measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right)
      Measure.measure_compl_support)
    (sinkhornUpperBound_one_nonneg hφ hM0)
    (measurable_indicator_sinkhornKernel hφ hτ hε hS_meas hc0
      (hc_meas.indicator (hS_meas.prod hS_meas)))
    (fun xm xm' ym ym' hxm hxm' hym hym' ↦ by
      have h1 := hIcc xm ym hxm hym; have h2 := hIcc xm' ym' hxm' hym'
      rw [hS_eq]; exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩)
    hδ0 hδ1

/-- **Custom Lemma 6 for $h = S_\phi^{\tau, \varepsilon}$** (`\label{app:inc_U_to_U}`,
`appendix.tex:362-381`): subsampling deviation bound between `incompleteMinibatchSinkhorn` and
`completeMinibatchSinkhorn` with constant `sinkhornUpperBound φ τ ε M 1 1`. -/
theorem incompleteMinibatchSinkhorn_sub_complete_bound
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {φ : ℝ → ℝ} {τ ε M : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : α → α → ℝ} (hc_meas : Measurable (fun p : α × α ↦ c p.1 p.2))
    (hc0 : ∀ x ∈ μ.support ∪ ν.support, ∀ y ∈ μ.support ∪ ν.support, 0 ≤ c x y)
    (hcM : ∀ x ∈ μ.support ∪ ν.support, ∀ y ∈ μ.support ∪ ν.support, c x y ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → α)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchSinkhorn m φ τ ε c q.1.1 q.1.2 q.2 -
              completeMinibatchSinkhorn m φ τ ε c q.1.1 q.1.2| ≤
            sinkhornUpperBound φ τ ε M 1 1 * Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ))} := by
  let S := μ.support ∪ ν.support
  have hS_meas : MeasurableSet S :=
    Measure.isClosed_support.measurableSet.union Measure.isClosed_support.measurableSet
  have hM0 : 0 ≤ M := nonneg_of_support_bounds μ ν
    (fun x hx y hy ↦ hc0 x (Set.mem_union_left _ hx) y (Set.mem_union_right _ hy))
    (fun x hx y hy ↦ hcM x (Set.mem_union_left _ hx) y (Set.mem_union_right _ hy))
  have hOT0 := uotUpperBound_one_nonneg hφ (τ := τ) hM0
  have hIcc := sinkhornKernel_bounds_on_union hm hφ hτ hε hc0 hcM
  have hS_eq := sinkhornUpperBound_same_eq_two_mul_uotUpperBound φ τ ε M 1
  simp_rw [incompleteMinibatchSinkhorn_def, completeMinibatchSinkhorn_def]
  exact incompleteMinibatchKernel_sub_complete_of_ae_mem hmn hk μ ν hS_meas hS_meas
    (measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left)
      Measure.measure_compl_support)
    (measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right)
      Measure.measure_compl_support)
    (sinkhornUpperBound_one_nonneg hφ hM0)
    (measurable_indicator_sinkhornKernel hφ hτ hε hS_meas hc0
      (hc_meas.indicator (hS_meas.prod hS_meas)))
    (fun xm ym hxm hym ↦ by
      have h := hIcc xm ym hxm hym
      exact (abs_le.mpr ⟨h.1, h.2⟩).trans (by rw [hS_eq]; linarith)) hδ0 hδ1

/-- **Theorem 1 / Custom Theorem 1.1 for $h = S_\phi^{\tau, \varepsilon}$**
(`\label{thm:inc_U_to_mean}`, `\label{app:inc_U_to_mean}`, `minibatch.tex:80-84`,
`appendix.tex:385-397`): maximal deviation bound between `incompleteMinibatchSinkhorn` and
`expectedMinibatchSinkhorn` with exact constant `sinkhornUpperBound φ τ ε M 1 1`. -/
theorem incompleteMinibatchSinkhorn_sub_expected_bound
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {φ : ℝ → ℝ} {τ ε M : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : α → α → ℝ} (hc_meas : Measurable (fun p : α × α ↦ c p.1 p.2))
    (hc0 : ∀ x ∈ μ.support ∪ ν.support, ∀ y ∈ μ.support ∪ ν.support, 0 ≤ c x y)
    (hcM : ∀ x ∈ μ.support ∪ ν.support, ∀ y ∈ μ.support ∪ ν.support, c x y ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → α)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchSinkhorn m φ τ ε c q.1.1 q.1.2 q.2 -
              expectedMinibatchSinkhorn m φ τ ε c μ ν| ≤
            sinkhornUpperBound φ τ ε M 1 1 *
              (Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ))) +
                Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)))} := by
  have hS_meas : MeasurableSet (μ.support ∪ ν.support) :=
    Measure.isClosed_support.measurableSet.union Measure.isClosed_support.measurableSet
  exact incompleteMinibatchSinkhorn_sub_expected_of_indicator hm hmn hk hφ hτ hε μ ν
    (hc_meas.indicator (hS_meas.prod hS_meas)) hc0 hcM hδ0 hδ1

/-- **Compact-support `ContinuousOn` corollary of Theorem 1 / Custom Theorem 1.1 for
$h = S_\phi^{\tau, \varepsilon}$** (`minibatch.tex:80-84`, `appendix.tex:343, 385-397`). -/
theorem exists_incompleteMinibatchSinkhorn_sub_expected_of_isCompact
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact μ.support) (hν_comp : IsCompact ν.support)
    {c : α → α → ℝ}
    (hc_cont : ContinuousOn (fun p : α × α ↦ c p.1 p.2)
      ((μ.support ∪ ν.support) ×ˢ (μ.support ∪ ν.support)))
    (hc0 : ∀ x ∈ μ.support ∪ ν.support, ∀ y ∈ μ.support ∪ ν.support, 0 ≤ c x y)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ M ≥ 0, (∀ x ∈ μ.support ∪ ν.support, ∀ y ∈ μ.support ∪ ν.support, c x y ≤ M) ∧
      1 - δ ≤
        (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
          (minibatchDrawLaw m n k)).real
          {q : ((Fin n → α) × (Fin n → α)) × (Fin k → MinibatchIndexPair m n) |
            |incompleteMinibatchSinkhorn m φ τ ε c q.1.1 q.1.2 q.2 -
                expectedMinibatchSinkhorn m φ τ ε c μ ν| ≤
              sinkhornUpperBound φ τ ε M 1 1 *
                (Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ))) +
                  Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)))} := by
  let S := μ.support ∪ ν.support
  have hS_comp : IsCompact S := hμ_comp.union hν_comp
  obtain ⟨x₀, hx₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  have hne : (S ×ˢ S).Nonempty := ⟨(x₀, x₀), Set.mem_union_left _ hx₀, Set.mem_union_left _ hx₀⟩
  obtain ⟨p_max, hp_max, hmax⟩ := (hS_comp.prod hS_comp).exists_isMaxOn hne hc_cont
  have hcM : ∀ x ∈ S, ∀ y ∈ S, c x y ≤ c p_max.1 p_max.2 :=
    fun x hx y hy ↦ isMaxOn_iff.mp hmax (x, y) ⟨hx, hy⟩
  have hS_meas : MeasurableSet S :=
    Measure.isClosed_support.measurableSet.union Measure.isClosed_support.measurableSet
  refine ⟨c p_max.1 p_max.2, hc0 _ hp_max.1 _ hp_max.2, hcM,
    incompleteMinibatchSinkhorn_sub_expected_of_indicator hm hmn hk hφ hτ hε μ ν
      (measurable_indicator_of_continuousOn (hS_meas.prod hS_meas) hc_cont) hc0 hcM hδ0 hδ1⟩

/-- **Squared-metric-cost Theorem 1 / Custom Theorem 1.1 for $h = S_\phi^{\tau, \varepsilon}$**
(`minibatch.tex:80-84`, `appendix.tex:343, 385-397`): with $c(x, y) = d(x, y)^2$ and
$M = \mathrm{diam}(\mathrm{supp}(\mu) \cup \mathrm{supp}(\nu))^2$. -/
theorem incompleteMinibatchSinkhorn_sqDist_sub_expected_bound
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact μ.support) (hν_comp : IsCompact ν.support)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let M := Metric.diam (μ.support ∪ ν.support) ^ 2
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → α)) × (Fin k → MinibatchIndexPair m n) |
          |incompleteMinibatchSinkhorn m φ τ ε (fun x y ↦ dist x y ^ 2) q.1.1 q.1.2 q.2 -
              expectedMinibatchSinkhorn m φ τ ε (fun x y ↦ dist x y ^ 2) μ ν| ≤
            sinkhornUpperBound φ τ ε M 1 1 *
              (Real.sqrt (Real.log (2 / δ) / (2 * (n / m : ℕ))) +
                Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ)))} :=
  incompleteMinibatchSinkhorn_sub_expected_bound hm hmn hk hφ hτ hε μ ν
    (continuous_dist.pow 2).measurable (fun _ _ _ _ ↦ sq_nonneg _)
    (fun _ hx _ hy ↦ sqDist_le_diam_sq_of_isCompact (hμ_comp.union hν_comp) hx hy) hδ0 hδ1

/-! ### 4. Theorem 1 / Custom Theorem 1.2 for `uotOptimalPlan` (`uotMinibatchPlanSolver`) -/

private lemma measurable_indicator_uotMinibatchPlanSolver {m n : ℕ}
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {S_α : Set α} {S_β : Set β} (hSα : MeasurableSet S_α) (hSβ : MeasurableSet S_β)
    {c : α → β → ℝ} (hc0 : ∀ x ∈ S_α, ∀ y ∈ S_β, 0 ≤ c x y)
    (hc_ind : Measurable ((S_α ×ˢ S_β).indicator fun p : α × β ↦ c p.1 p.2))
    (I J : Fin m ↪ Fin n) (r s : Fin m) :
    Measurable ((minibatchTupleSupport n S_α S_β).indicator
      (fun p : (Fin n → α) × (Fin n → β) ↦ uotMinibatchPlanSolver m φ τ ε c p.1 p.2 I J r s)) := by
  have hC_meas : Measurable (fun p : (Fin n → α) × (Fin n → β) ↦
      (fun r' s' : Fin m ↦
        max 0 ((S_α ×ˢ S_β).indicator (fun q ↦ c q.1 q.2) (p.1 (I r'), p.2 (J s'))) :
          Matrix (Fin m) (Fin m) ℝ)) :=
    measurable_pi_iff.mpr fun r' ↦ measurable_pi_iff.mpr fun s' ↦
      measurable_const.max (hc_ind.comp
        (((measurable_pi_apply (I r')).comp measurable_fst).prodMk
          ((measurable_pi_apply (J s')).comp measurable_snd)))
  have hmat_meas : Measurable (fun p : (Fin n → α) × (Fin n → β) ↦
      uotOptimalPlan φ τ ε (uniformWeight m) (uniformWeight m)
        (fun r' s' ↦ max 0 ((S_α ×ˢ S_β).indicator (fun q ↦ c q.1 q.2)
          (p.1 (I r'), p.2 (J s'))))) :=
    (measurable_uotOptimalPlan hφ hτ hε (uniformWeight_nonneg m) (uniformWeight_nonneg m)).comp
      hC_meas
  have hopt_meas : Measurable (fun p : (Fin n → α) × (Fin n → β) ↦
      uotOptimalPlan φ τ ε (uniformWeight m) (uniformWeight m)
        (fun r' s' ↦ max 0 ((S_α ×ˢ S_β).indicator (fun q ↦ c q.1 q.2)
          (p.1 (I r'), p.2 (J s')))) r s) :=
    (measurable_pi_iff.mp (measurable_pi_iff.mp hmat_meas r)) s
  have heq : (minibatchTupleSupport n S_α S_β).indicator
      (fun p : (Fin n → α) × (Fin n → β) ↦ uotMinibatchPlanSolver m φ τ ε c p.1 p.2 I J r s) =
      (minibatchTupleSupport n S_α S_β).indicator
        (fun p : (Fin n → α) × (Fin n → β) ↦
          uotOptimalPlan φ τ ε (uniformWeight m) (uniformWeight m)
            (fun r' s' ↦ max 0 ((S_α ×ˢ S_β).indicator (fun q ↦ c q.1 q.2)
              (p.1 (I r'), p.2 (J s')))) r s) := by
    ext p; classical by_cases hp : p ∈ minibatchTupleSupport n S_α S_β
    · have hp' := mem_minibatchTupleSupport_iff.mp hp
      simp only [Set.indicator_of_mem hp, uotMinibatchPlanSolver_apply]
      congr 2; ext r' s'
      have hmem : (p.1 (I r'), p.2 (J s')) ∈ S_α ×ˢ S_β := ⟨hp'.1 (I r'), hp'.2 (J s')⟩
      rw [Set.indicator_of_mem hmem, groundCostMatrix_apply, extractMinibatch_apply,
        extractMinibatch_apply, max_eq_right (hc0 _ hmem.1 _ hmem.2)]
    · simp [Set.indicator_of_notMem hp]
  rw [heq]; exact hopt_meas.indicator (measurableSet_minibatchTupleSupport n hSα hSβ)

/-- **Theorem 1 / Custom Theorem 1.2 (`\label{app:thm1_2}`, `minibatch.tex:84-90`,
`appendix.tex:402-421`)**: joint `(X, Y, D_k)` row-sum concentration bound between
`incompleteMinibatchPlan (uotMinibatchPlanSolver m φ τ ε c X Y) D` and
`averagedMinibatchPlan (uotMinibatchPlanSolver m φ τ ε c X Y)` with explicit plan-mass constant
$\mathfrak{M}_\Pi^\infty = \mathrm{uotPlanMassBound}\;\phi\;\tau\;\varepsilon\;M\;1\;1$. -/
theorem incompleteMinibatchPlan_uotOptimalPlan_marginal_bound
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {φ : ℝ → ℝ} {τ ε M : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [OpensMeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : α → β → ℝ}
    (hc_meas : Measurable (fun p : α × β ↦ c p.1 p.2))
    (hc0 : ∀ x ∈ μ.support, ∀ y ∈ ν.support, 0 ≤ c x y)
    (hcM : ∀ x ∈ μ.support, ∀ y ∈ ν.support, c x y ≤ M)
    (i : Fin n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → β)) × (Fin k → MinibatchIndexPair m n) |
          |planLeftMarginal
              (incompleteMinibatchPlan (uotMinibatchPlanSolver m φ τ ε c q.1.1 q.1.2) q.2) i -
            planLeftMarginal
              (averagedMinibatchPlan (uotMinibatchPlanSolver m φ τ ε c q.1.1 q.1.2)) i| ≤
            uotPlanMassBound φ τ ε M 1 1 * Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ))} := by
  have hu := uniformWeight_nonneg m
  have hM0 := nonneg_of_support_bounds μ ν hc0 hcM
  have hopt_mem : ∀ X Y, (∀ l, X l ∈ μ.support) → (∀ l, Y l ∈ ν.support) →
      ∀ I J : Fin m ↪ Fin n, uotMinibatchPlanSolver m φ τ ε c X Y I J ∈
        uotOptimalPlanSet φ τ ε (uniformWeight m) (uniformWeight m)
          (groundCostMatrix c (extractMinibatch X I) (extractMinibatch Y J)) :=
    fun X Y hX hY I J ↦ uotOptimalPlan_mem_uotOptimalPlanSet hφ hτ hε hu hu
      (nonempty_uotOptimalPlanSet hφ hτ hε hcoerc hu hu fun r s ↦ hc0 _ (hX (I r)) _ (hY (J s)))
  exact incompleteMinibatchPlan_marginal_joint_concentration_bound hmn hk μ ν
    Measure.isClosed_support.measurableSet Measure.isClosed_support.measurableSet
    Measure.measure_compl_support Measure.measure_compl_support
    (uotPlanMassBound_one_nonneg hφ hτ hε hcoerc hM0)
    (fun I J r s ↦ measurable_indicator_uotMinibatchPlanSolver hφ hτ hε
      Measure.isClosed_support.measurableSet Measure.isClosed_support.measurableSet hc0
      (hc_meas.indicator (Measure.isClosed_support.measurableSet.prod
        Measure.isClosed_support.measurableSet)) I J r s)
    (fun X Y hX hY I J ↦ (hopt_mem X Y hX hY I J).1.1)
    (fun X Y hX hY I J ↦ by
      simpa only [vectorMass_uniformWeight hm] using uotOptimalPlan_totalMass_le hφ hτ hε hcoerc
        hu hu (fun r s ↦ hc0 _ (hX (I r)) _ (hY (J s))) (fun r s ↦ hcM _ (hX (I r)) _ (hY (J s)))
        (hopt_mem X Y hX hY I J)) i hδ0 hδ1

/-- **Squared-metric-cost Theorem 1 / Custom Theorem 1.2 for `uotOptimalPlan`**
(`minibatch.tex:84-90`, `appendix.tex:343, 402-421`): on compactly supported $\mu, \nu$ with
$c(x, y) = d(x, y)^2$ and $M = \mathrm{diam}(\mathrm{supp}(\mu) \cup \mathrm{supp}(\nu))^2$. -/
theorem incompleteMinibatchPlan_uotOptimalPlan_sqDist_marginal_bound
    {m n k : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hk : 1 ≤ k)
    {φ : ℝ → ℝ} {τ ε : ℝ} (hφ : IsEntropyGenerator φ) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hcoerc : (0 < τ ∧ 0 < recessionConstant φ) ∨ 0 < ε)
    {α : Type*} [PseudoMetricSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ_comp : IsCompact μ.support) (hν_comp : IsCompact ν.support)
    (i : Fin n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let M := Metric.diam (μ.support ∪ ν.support) ^ 2
    let c := fun x y : α ↦ dist x y ^ 2
    1 - δ ≤
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ ν)).prod
        (minibatchDrawLaw m n k)).real
        {q : ((Fin n → α) × (Fin n → α)) × (Fin k → MinibatchIndexPair m n) |
          |planLeftMarginal
              (incompleteMinibatchPlan (uotMinibatchPlanSolver m φ τ ε c q.1.1 q.1.2) q.2) i -
            planLeftMarginal
              (averagedMinibatchPlan (uotMinibatchPlanSolver m φ τ ε c q.1.1 q.1.2)) i| ≤
            uotPlanMassBound φ τ ε M 1 1 * Real.sqrt (2 * Real.log (2 / δ) / (k : ℝ))} :=
  incompleteMinibatchPlan_uotOptimalPlan_marginal_bound hm hmn hk hφ hτ hε hcoerc μ ν
    (continuous_dist.pow 2).measurable (fun _ _ _ _ ↦ sq_nonneg _)
    (fun _ hx _ hy ↦ sqDist_le_diam_sq_of_isCompact (hμ_comp.union hν_comp)
      (Set.mem_union_left _ hx) (Set.mem_union_right _ hy)) i hδ0 hδ1

/-! ### 5. Joint Non-Vacuity Witness for Theorem 1 -/

private lemma twoPoint_prob_and_compact {a b : ℝ} (hab : a ≠ b) :
    let μ : Measure ℝ :=
      ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac b
    IsProbabilityMeasure μ ∧ (∀ x : ℝ, μ ≠ Measure.dirac x) ∧ IsCompact μ.support := by
  intro μ
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩
  have hnd : ∀ x : ℝ, μ ≠ Measure.dirac x := fun x h_eq ↦ by
    have hval : (μ {a}).toReal = 1 / 2 := by
      simp [μ, Measure.dirac_apply' _ (measurableSet_singleton a), Set.mem_singleton_iff, hab.symm]
    rw [h_eq, Measure.dirac_apply' _ (measurableSet_singleton a)] at hval
    by_cases hxa : x = a
    · subst hxa; simp at hval
    · simp [Set.mem_singleton_iff, hxa] at hval
  have hsub : μ.support ⊆ ({a, b} : Set ℝ) := by
    refine Measure.support_subset_of_isClosed ((Set.finite_singleton b).insert a).isClosed ?_
    rw [mem_ae_iff]
    simp [μ,
      Measure.dirac_apply' _ ((Set.finite_singleton b).insert a).isClosed.measurableSet.compl]
  exact ⟨hprob, hnd, ((Set.finite_singleton b).insert a).isCompact.of_isClosed_subset
    Measure.isClosed_support hsub⟩

/-- **Joint non-vacuity witness for Theorem 1 (`minibatch.tex:80-90`, `appendix.tex:385-421`)**:
concrete non-Dirac two-point compactly supported Borel probability measures
$\mu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ and
$\nu = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$ on $\mathbb{R}$ with $c(x, y) = d(x, y)^2$,
$\phi = \mathrm{klFun}$, $\tau = 1$, $\varepsilon = 1$, $m = 2$, $n = 4$, $k = 3$, $\delta = 1/2$
simultaneously instantiate Custom Theorem 1.1 for both $\mathrm{OT}_\phi^{\tau, \varepsilon}$ and
$S_\phi^{\tau, \varepsilon}$ and Custom Theorem 1.2 for `uotOptimalPlan` across all rows
$i \in \mathrm{Fin}\;4$. -/
theorem theorem1_joint_nonvacuity_witness :
    let μ : Measure ℝ :=
      ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ)
    let ν : Measure ℝ :=
      ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ)
    let c : ℝ → ℝ → ℝ := fun x y ↦ dist x y ^ 2
    let M : ℝ := Metric.diam (μ.support ∪ ν.support) ^ 2
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ x : ℝ, μ ≠ Measure.dirac x) ∧ (∀ y : ℝ, ν ≠ Measure.dirac y) ∧
      IsCompact μ.support ∧ IsCompact ν.support ∧
      (1 / 2 : ℝ) ≤
        (((Measure.pi fun _ : Fin 4 ↦ μ).prod (Measure.pi fun _ : Fin 4 ↦ ν)).prod
          (minibatchDrawLaw 2 4 3)).real
          {q | |incompleteMinibatchOT (uotValue klFun 1 1) c q.1.1 q.1.2 q.2 -
                expectedMinibatchOT (m := 2) (uotValue klFun 1 1) c μ ν| ≤
              uotUpperBound klFun 1 M 1 1 *
                (Real.sqrt (Real.log (2 / (1 / 2 : ℝ)) / (2 * (4 / 2 : ℕ))) +
                  Real.sqrt (2 * Real.log (2 / (1 / 2 : ℝ)) / (3 : ℝ)))} ∧
      (1 / 2 : ℝ) ≤
        (((Measure.pi fun _ : Fin 4 ↦ μ).prod (Measure.pi fun _ : Fin 4 ↦ ν)).prod
          (minibatchDrawLaw 2 4 3)).real
          {q | |incompleteMinibatchSinkhorn 2 klFun 1 1 c q.1.1 q.1.2 q.2 -
                expectedMinibatchSinkhorn 2 klFun 1 1 c μ ν| ≤
              sinkhornUpperBound klFun 1 1 M 1 1 *
                (Real.sqrt (Real.log (2 / (1 / 2 : ℝ)) / (2 * (4 / 2 : ℕ))) +
                  Real.sqrt (2 * Real.log (2 / (1 / 2 : ℝ)) / (3 : ℝ)))} ∧
      (∀ i : Fin 4, (1 / 2 : ℝ) ≤
        (((Measure.pi fun _ : Fin 4 ↦ μ).prod (Measure.pi fun _ : Fin 4 ↦ ν)).prod
          (minibatchDrawLaw 2 4 3)).real
          {q | |planLeftMarginal
                  (incompleteMinibatchPlan (uotMinibatchPlanSolver 2 klFun 1 1 c q.1.1 q.1.2) q.2)
                  i -
                planLeftMarginal
                  (averagedMinibatchPlan (uotMinibatchPlanSolver 2 klFun 1 1 c q.1.1 q.1.2)) i| ≤
              uotPlanMassBound klFun 1 1 M 1 1 *
                Real.sqrt (2 * Real.log (2 / (1 / 2 : ℝ)) / (3 : ℝ))}) := by
  intro μ ν c M
  obtain ⟨hμ_prob, hμ_nd, hμ_comp⟩ := twoPoint_prob_and_compact (by norm_num : (0 : ℝ) ≠ 1)
  obtain ⟨hν_prob, hν_nd, hν_comp⟩ := twoPoint_prob_and_compact (by norm_num : (0 : ℝ) ≠ 2)
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hm : 1 ≤ 2 := by decide
  have hmn : 2 ≤ 4 := by decide
  have hk : 1 ≤ 3 := by decide
  have hδ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hδ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hOT := incompleteMinibatchOT_uotValue_sqDist_sub_expected_bound hm hmn hk
    isEntropyGenerator_klFun zero_le_one zero_le_one μ ν hμ_comp hν_comp hδ0 hδ1
  have hS := incompleteMinibatchSinkhorn_sqDist_sub_expected_bound hm hmn hk
    isEntropyGenerator_klFun zero_le_one zero_le_one μ ν hμ_comp hν_comp hδ0 hδ1
  have hPlan : ∀ i : Fin 4, _ := fun i ↦
    incompleteMinibatchPlan_uotOptimalPlan_sqDist_marginal_bound hm hmn hk
      isEntropyGenerator_klFun zero_le_one zero_le_one (Or.inr zero_lt_one)
      μ ν hμ_comp hν_comp i hδ0 hδ1
  dsimp only at hOT hS hPlan
  rw [h12] at hOT hS
  exact ⟨hμ_prob, hν_prob, hμ_nd, hν_nd, hμ_comp, hν_comp, hOT, hS, fun i ↦ by
    have hi := hPlan i; rwa [h12] at hi⟩

end Papers.arxiv_2103_03606
