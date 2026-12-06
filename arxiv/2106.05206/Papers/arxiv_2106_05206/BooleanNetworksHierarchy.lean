module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Deyo and Veit Elser, "Avoiding Traps in
   Nonconvex Problems", arXiv:2106.05206 (v2), https://arxiv.org/abs/2106.05206. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2106_05206.BooleanNetworksProj
public import Papers.arxiv_2106_05206.MetricTuning

/-!
# Boolean Generative Networks: Tuning Hierarchy, Type Partition, and Witness

Formalization of the four-level metric parameter tuning hierarchy, the four-variable-type
discrepancy partition bridge `(\epsilon_{w_1}, \epsilon_{w_2}, \epsilon_x, \epsilon_y)`, and a
concrete intended-domain three-layer `{NOT, OR}` Boolean generative network (BGN) witness in Section
4.2 of Sean Deyo and Veit Elser, *Avoiding Traps in Nonconvex Problems* (`arXiv:2106.05206v2`,
lines 319, 352–396).

## Main declarations

- **Four-level metric parameter tuning hierarchy & update closure**:
  `Papers.arxiv_2106_05206.IsUntunedParams`, `Papers.arxiv_2106_05206.IsTunedByType`,
  `Papers.arxiv_2106_05206.IsTunedByTypeAndLoc`,
  `Papers.arxiv_2106_05206.IsTunedByTypeLocAndData` (`_def`, `_iff`),
  `Papers.arxiv_2106_05206.BGNTypeIdx`, `Papers.arxiv_2106_05206.BGNTypeLocIdx`,
  `Papers.arxiv_2106_05206.BGNTypeLocDataIdx`, `Papers.arxiv_2106_05206.card_bgnTypeLocIdx`,
  `Papers.arxiv_2106_05206.card_bgnTypeLocDataIdx`,
  `Papers.arxiv_2106_05206.bgnParamsOfByType`,
  `Papers.arxiv_2106_05206.bgnParamsOfByTypeAndLoc`,
  `Papers.arxiv_2106_05206.bgnParamsOfByTypeLocAndData`,
  `Papers.arxiv_2106_05206.BGNMetricParams.toByTypeLocData`,
  `Papers.arxiv_2106_05206.isTunedByTypeLocAndData_all`,
  `Papers.arxiv_2106_05206.isTunedByType_of_isUntunedParams`,
  `Papers.arxiv_2106_05206.isTunedByTypeAndLoc_of_isTunedByType`,
  `Papers.arxiv_2106_05206.isTunedByTypeLocAndData_of_isTunedByTypeAndLoc`,
  `Papers.arxiv_2106_05206.bgnProjB_wire_eq_avg_of_isTunedByTypeAndLoc`,
  `Papers.arxiv_2106_05206.isTunedByType_metricUpdate`,
  `Papers.arxiv_2106_05206.isTunedByTypeAndLoc_metricUpdate`,
  `Papers.arxiv_2106_05206.isTunedByTypeLocAndData_metricUpdate`,
  `Papers.arxiv_2106_05206.isPositive_metricUpdate_byTypeLocAndData`,
  `Papers.arxiv_2106_05206.exists_isTunedByType_not_isUntunedParams`,
  `Papers.arxiv_2106_05206.exists_isTunedByTypeAndLoc_not_isTunedByType`,
  `Papers.arxiv_2106_05206.exists_isTunedByTypeLocAndData_not_isTunedByTypeAndLoc`.
- **Four-variable-type BGN discrepancy partition bridge**:
  `Papers.arxiv_2106_05206.bgnTypeBlockDim`,
  `Papers.arxiv_2106_05206.bgnTypePartitionedEquiv`,
  `Papers.arxiv_2106_05206.bgnTypeWeightVec`,
  `Papers.arxiv_2106_05206.bgnByTypeMetricUpdate`.
- **Concrete three-layer BGN witness (`M = 2 < N = 3`, `D = 2`)**:
  `Papers.arxiv_2106_05206.witnessBGNLayerSize`, `Papers.arxiv_2106_05206.witnessBGNEdges`,
  `Papers.arxiv_2106_05206.witnessBGNArch`,
  `Papers.arxiv_2106_05206.witnessBGNArch_inputSize_lt_outputSize`,
  `Papers.arxiv_2106_05206.witnessBGNArch_edges_card`,
  `Papers.arxiv_2106_05206.witnessBGNData`, `Papers.arxiv_2106_05206.witnessBGNWires`,
  `Papers.arxiv_2106_05206.isTwoInputWireAssign_witnessBGNWires`,
  `Papers.arxiv_2106_05206.nonempty_bgnSetA_inter_bgnSetB_witness`,
  `Papers.arxiv_2106_05206.witnessBGNArch_output_range_ncard`,
  `Papers.arxiv_2106_05206.witnessBGNArch_output_strictly_between_D_and_pow`,
  `Papers.arxiv_2106_05206.witnessBGNArch_tuning_hierarchy_strict`,
  `Papers.arxiv_2106_05206.witnessBGNArch_tuning_param_counts`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.05206v2`, Section 4.2, lines
319, 352–396): the four metric-tuning levels (`IsUntunedParams`, `IsTunedByType`,
`IsTunedByTypeAndLoc`, `IsTunedByTypeLocAndData`), copy-averaged `P_B` wire reduction, adiabatic
update closure, and strict inclusions (lines 352–374); the four-variable-type discrepancy
decomposition `(\epsilon_{w_1}, \epsilon_{w_2}, \epsilon_x, \epsilon_y)` via
`bgnTypePartitionedEquiv` (lines 382–392); and a concrete 3-layer `{NOT, OR}` circuit witness with
`M = 2 < N = 3` and `D = 2` generating `3` distinct output strings (`2 < 3 < 2^2 = 4`, line 354).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2106_05206

open Finset Function Metric Set
open scoped RealInnerProductSpace

/-! ### Section 1: Four-Level Metric Parameter Tuning Hierarchy and Update Closure -/

section MetricTuningHierarchy

/-- Level 1 (no tuning): all metric parameters `ω, σ, θ, η` are identically `1`. -/
@[expose] def IsUntunedParams {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D) : Prop :=
  (∀ k e, P.omega k e = 1 ∧ P.sigma k e = 1 ∧ P.theta k e = 1) ∧ (∀ k i, P.eta k i = 1)

/-- Definitional unfolding of `IsUntunedParams`. -/
theorem isUntunedParams_def {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D) :
    IsUntunedParams P =
      ((∀ k e, P.omega k e = 1 ∧ P.sigma k e = 1 ∧ P.theta k e = 1) ∧
        (∀ k i, P.eta k i = 1)) := rfl

@[simp, grind =]
theorem isUntunedParams_iff {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D} :
    IsUntunedParams P ↔
      (∀ k e, P.omega k e = 1 ∧ P.sigma k e = 1 ∧ P.theta k e = 1) ∧
        (∀ k i, P.eta k i = 1) := Iff.rfl

/-- Level 2 (tuning by variable type): four shared scalar weights `(ω₀, σ₀, θ₀, η₀)` independent
of both network location and data index. -/
@[expose] def IsTunedByType {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D) : Prop :=
  ∃ ω₀ σ₀ θ₀ η₀ : ℝ,
    (∀ k e, P.omega k e = ω₀ ∧ P.sigma k e = σ₀ ∧ P.theta k e = θ₀) ∧
      (∀ k i, P.eta k i = η₀)

/-- Definitional unfolding of `IsTunedByType`. -/
theorem isTunedByType_def {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D) :
    IsTunedByType P =
      (∃ ω₀ σ₀ θ₀ η₀ : ℝ,
        (∀ k e, P.omega k e = ω₀ ∧ P.sigma k e = σ₀ ∧ P.theta k e = θ₀) ∧
          (∀ k i, P.eta k i = η₀)) := rfl

@[simp, grind =]
theorem isTunedByType_iff {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D} :
    IsTunedByType P ↔
      ∃ ω₀ σ₀ θ₀ η₀ : ℝ,
        (∀ k e, P.omega k e = ω₀ ∧ P.sigma k e = σ₀ ∧ P.theta k e = θ₀) ∧
          (∀ k i, P.eta k i = η₀) := Iff.rfl

/-- Level 3 (tuning by variable type and network location): weights depend on variable type and
edge/node location (`3 |E| + |V|` parameters), but are identical across all `D` data copies. -/
@[expose] def IsTunedByTypeAndLoc {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D) :
    Prop :=
  ∀ k₁ k₂ : Fin D,
    (∀ e, P.omega k₁ e = P.omega k₂ e ∧ P.sigma k₁ e = P.sigma k₂ e ∧
      P.theta k₁ e = P.theta k₂ e) ∧
    (∀ i, P.eta k₁ i = P.eta k₂ i)

/-- Definitional unfolding of `IsTunedByTypeAndLoc`. -/
theorem isTunedByTypeAndLoc_def {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D) :
    IsTunedByTypeAndLoc P =
      (∀ k₁ k₂ : Fin D,
        (∀ e, P.omega k₁ e = P.omega k₂ e ∧ P.sigma k₁ e = P.sigma k₂ e ∧
          P.theta k₁ e = P.theta k₂ e) ∧
        (∀ i, P.eta k₁ i = P.eta k₂ i)) := rfl

@[simp, grind =]
theorem isTunedByTypeAndLoc_iff {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D} :
    IsTunedByTypeAndLoc P ↔
      ∀ k₁ k₂ : Fin D,
        (∀ e, P.omega k₁ e = P.omega k₂ e ∧ P.sigma k₁ e = P.sigma k₂ e ∧
          P.theta k₁ e = P.theta k₂ e) ∧
        (∀ i, P.eta k₁ i = P.eta k₂ i) := Iff.rfl

/-- Index type of the four BGN variable types `(w₂/ω, w₁/σ, x/θ, y/η)` at tuning Level 2. -/
abbrev BGNTypeIdx : Type := Fin 4
/-- Index type of the `3 |E| + |V|` parameter slots at tuning Level 3 (by type and location). -/
abbrev BGNTypeLocIdx (A : LayeredBGNArch) : Type := A.edges ⊕ A.edges ⊕ A.edges ⊕ BGNNode A
/-- Index type of the `D (3 |E| + |V|)` parameter slots at tuning Level 4. -/
abbrev BGNTypeLocDataIdx (A : LayeredBGNArch) (D : ℕ) : Type := Fin D × BGNTypeLocIdx A

/-- Parameter count at Level 3 (by type and location) equals `3 |E| + |V|`. -/
theorem card_bgnTypeLocIdx (A : LayeredBGNArch) :
    Fintype.card (BGNTypeLocIdx A) = 3 * A.edges.card + Fintype.card (BGNNode A) := by
  simp only [BGNTypeLocIdx, Fintype.card_sum, Fintype.card_coe]; ring

/-- Parameter count at Level 4 (by type, location, and data item) equals `D (3 |E| + |V|)`. -/
theorem card_bgnTypeLocDataIdx (A : LayeredBGNArch) (D : ℕ) :
    Fintype.card (BGNTypeLocDataIdx A D) =
      D * (3 * A.edges.card + Fintype.card (BGNNode A)) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_bgnTypeLocIdx]

/-- Lift a 4-parameter vector `p : BGNTypeIdx → ℝ` to a Level 2 (`IsTunedByType`) configuration. -/
@[expose] def bgnParamsOfByType (A : LayeredBGNArch) (D : ℕ) (p : BGNTypeIdx → ℝ) :
    BGNMetricParams A D where
  omega _ _ := p 0; sigma _ _ := p 1; theta _ _ := p 2; eta _ _ := p 3

/-- Definitional unfolding of `bgnParamsOfByType`. -/
theorem bgnParamsOfByType_def (A : LayeredBGNArch) (D : ℕ) (p : BGNTypeIdx → ℝ) :
    bgnParamsOfByType A D p =
      ⟨fun _ _ ↦ p 0, fun _ _ ↦ p 1, fun _ _ ↦ p 2, fun _ _ ↦ p 3⟩ := rfl

@[simp, grind =] theorem bgnParamsOfByType_omega (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeIdx → ℝ) (k : Fin D) (e : A.edges) :
    (bgnParamsOfByType A D p).omega k e = p 0 := rfl
@[simp, grind =] theorem bgnParamsOfByType_sigma (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeIdx → ℝ) (k : Fin D) (e : A.edges) :
    (bgnParamsOfByType A D p).sigma k e = p 1 := rfl
@[simp, grind =] theorem bgnParamsOfByType_theta (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeIdx → ℝ) (k : Fin D) (e : A.edges) :
    (bgnParamsOfByType A D p).theta k e = p 2 := rfl
@[simp, grind =] theorem bgnParamsOfByType_eta (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeIdx → ℝ) (k : Fin D) (i : BGNNode A) :
    (bgnParamsOfByType A D p).eta k i = p 3 := rfl

/-- Lift a `(3 |E| + |V|)`-parameter vector to a Level 3 (`IsTunedByTypeAndLoc`) configuration. -/
@[expose] def bgnParamsOfByTypeAndLoc (A : LayeredBGNArch) (D : ℕ) (p : BGNTypeLocIdx A → ℝ) :
    BGNMetricParams A D where
  omega _ e := p (Sum.inl e); sigma _ e := p (Sum.inr (Sum.inl e))
  theta _ e := p (Sum.inr (Sum.inr (Sum.inl e))); eta _ i := p (Sum.inr (Sum.inr (Sum.inr i)))

/-- Definitional unfolding of `bgnParamsOfByTypeAndLoc`. -/
theorem bgnParamsOfByTypeAndLoc_def (A : LayeredBGNArch) (D : ℕ) (p : BGNTypeLocIdx A → ℝ) :
    bgnParamsOfByTypeAndLoc A D p =
      ⟨fun _ e ↦ p (Sum.inl e), fun _ e ↦ p (Sum.inr (Sum.inl e)),
       fun _ e ↦ p (Sum.inr (Sum.inr (Sum.inl e))),
       fun _ i ↦ p (Sum.inr (Sum.inr (Sum.inr i)))⟩ := rfl

@[simp, grind =] theorem bgnParamsOfByTypeAndLoc_omega (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeLocIdx A → ℝ) (k : Fin D) (e : A.edges) :
    (bgnParamsOfByTypeAndLoc A D p).omega k e = p (Sum.inl e) := rfl
@[simp, grind =] theorem bgnParamsOfByTypeAndLoc_sigma (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeLocIdx A → ℝ) (k : Fin D) (e : A.edges) :
    (bgnParamsOfByTypeAndLoc A D p).sigma k e = p (Sum.inr (Sum.inl e)) := rfl
@[simp, grind =] theorem bgnParamsOfByTypeAndLoc_theta (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeLocIdx A → ℝ) (k : Fin D) (e : A.edges) :
    (bgnParamsOfByTypeAndLoc A D p).theta k e = p (Sum.inr (Sum.inr (Sum.inl e))) := rfl
@[simp, grind =] theorem bgnParamsOfByTypeAndLoc_eta (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeLocIdx A → ℝ) (k : Fin D) (i : BGNNode A) :
    (bgnParamsOfByTypeAndLoc A D p).eta k i = p (Sum.inr (Sum.inr (Sum.inr i))) := rfl

/-- Lift a `D (3 |E| + |V|)`-parameter vector to a Level 4 (`IsTunedByTypeLocAndData`)
configuration. -/
@[expose] def bgnParamsOfByTypeLocAndData (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeLocDataIdx A D → ℝ) : BGNMetricParams A D where
  omega k e := p (k, Sum.inl e); sigma k e := p (k, Sum.inr (Sum.inl e))
  theta k e := p (k, Sum.inr (Sum.inr (Sum.inl e))); eta k i := p (k, Sum.inr (Sum.inr (Sum.inr i)))

/-- Definitional unfolding of `bgnParamsOfByTypeLocAndData`. -/
theorem bgnParamsOfByTypeLocAndData_def (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeLocDataIdx A D → ℝ) :
    bgnParamsOfByTypeLocAndData A D p =
      ⟨fun k e ↦ p (k, Sum.inl e), fun k e ↦ p (k, Sum.inr (Sum.inl e)),
       fun k e ↦ p (k, Sum.inr (Sum.inr (Sum.inl e))),
       fun k i ↦ p (k, Sum.inr (Sum.inr (Sum.inr i)))⟩ := rfl

@[simp, grind =] theorem bgnParamsOfByTypeLocAndData_omega (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeLocDataIdx A D → ℝ) (k : Fin D) (e : A.edges) :
    (bgnParamsOfByTypeLocAndData A D p).omega k e = p (k, Sum.inl e) := rfl
@[simp, grind =] theorem bgnParamsOfByTypeLocAndData_sigma (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeLocDataIdx A D → ℝ) (k : Fin D) (e : A.edges) :
    (bgnParamsOfByTypeLocAndData A D p).sigma k e = p (k, Sum.inr (Sum.inl e)) := rfl
@[simp, grind =] theorem bgnParamsOfByTypeLocAndData_theta (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeLocDataIdx A D → ℝ) (k : Fin D) (e : A.edges) :
    (bgnParamsOfByTypeLocAndData A D p).theta k e = p (k, Sum.inr (Sum.inr (Sum.inl e))) := rfl
@[simp, grind =] theorem bgnParamsOfByTypeLocAndData_eta (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeLocDataIdx A D → ℝ) (k : Fin D) (i : BGNNode A) :
    (bgnParamsOfByTypeLocAndData A D p).eta k i = p (k, Sum.inr (Sum.inr (Sum.inr i))) := rfl

/-- Flatten a `BGNMetricParams A D` into its Level 4 parameter vector. -/
@[expose] def BGNMetricParams.toByTypeLocData {A : LayeredBGNArch} {D : ℕ}
    (P : BGNMetricParams A D) : BGNTypeLocDataIdx A D → ℝ
  | (k, Sum.inl e) => P.omega k e
  | (k, Sum.inr (Sum.inl e)) => P.sigma k e
  | (k, Sum.inr (Sum.inr (Sum.inl e))) => P.theta k e
  | (k, Sum.inr (Sum.inr (Sum.inr i))) => P.eta k i

/-- Definitional unfolding of `BGNMetricParams.toByTypeLocData`. -/
theorem BGNMetricParams.toByTypeLocData_def {A : LayeredBGNArch} {D : ℕ}
    (P : BGNMetricParams A D) :
    P.toByTypeLocData = fun idx ↦ match idx with
      | (k, Sum.inl e) => P.omega k e
      | (k, Sum.inr (Sum.inl e)) => P.sigma k e
      | (k, Sum.inr (Sum.inr (Sum.inl e))) => P.theta k e
      | (k, Sum.inr (Sum.inr (Sum.inr i))) => P.eta k i := by
  funext idx; rcases idx with ⟨k, e | e | e | i⟩ <;> rfl

@[simp, grind =] theorem BGNMetricParams.toByTypeLocData_omega {A : LayeredBGNArch} {D : ℕ}
    (P : BGNMetricParams A D) (k : Fin D) (e : A.edges) :
    P.toByTypeLocData (k, Sum.inl e) = P.omega k e := rfl
@[simp, grind =] theorem BGNMetricParams.toByTypeLocData_sigma {A : LayeredBGNArch} {D : ℕ}
    (P : BGNMetricParams A D) (k : Fin D) (e : A.edges) :
    P.toByTypeLocData (k, Sum.inr (Sum.inl e)) = P.sigma k e := rfl
@[simp, grind =] theorem BGNMetricParams.toByTypeLocData_theta {A : LayeredBGNArch} {D : ℕ}
    (P : BGNMetricParams A D) (k : Fin D) (e : A.edges) :
    P.toByTypeLocData (k, Sum.inr (Sum.inr (Sum.inl e))) = P.theta k e := rfl
@[simp, grind =] theorem BGNMetricParams.toByTypeLocData_eta {A : LayeredBGNArch} {D : ℕ}
    (P : BGNMetricParams A D) (k : Fin D) (i : BGNNode A) :
    P.toByTypeLocData (k, Sum.inr (Sum.inr (Sum.inr i))) = P.eta k i := rfl

@[simp, grind =]
theorem bgnParamsOfByTypeLocAndData_toByTypeLocData {A : LayeredBGNArch} {D : ℕ}
    (P : BGNMetricParams A D) :
    bgnParamsOfByTypeLocAndData A D P.toByTypeLocData = P := by
  ext k e <;> rfl

@[simp, grind =]
theorem toByTypeLocData_bgnParamsOfByTypeLocAndData {A : LayeredBGNArch} {D : ℕ}
    (p : BGNTypeLocDataIdx A D → ℝ) :
    (bgnParamsOfByTypeLocAndData A D p).toByTypeLocData = p := by
  funext idx; rcases idx with ⟨k, e | e | e | i⟩ <;> rfl

/-- Level 4 (tuning by variable type, network location, and data item): `P` is realized by a
`D (3 |E| + |V|)`-parameter vector indexed by `BGNTypeLocDataIdx A D`. -/
@[expose] def IsTunedByTypeLocAndData {A : LayeredBGNArch} {D : ℕ}
    (P : BGNMetricParams A D) : Prop :=
  ∃ p : BGNTypeLocDataIdx A D → ℝ, P = bgnParamsOfByTypeLocAndData A D p

/-- Definitional unfolding of `IsTunedByTypeLocAndData`. -/
theorem isTunedByTypeLocAndData_def {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D) :
    IsTunedByTypeLocAndData P =
      (∃ p : BGNTypeLocDataIdx A D → ℝ, P = bgnParamsOfByTypeLocAndData A D p) := rfl

@[simp, grind =]
theorem isTunedByTypeLocAndData_iff {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D} :
    IsTunedByTypeLocAndData P ↔
      ∃ p : BGNTypeLocDataIdx A D → ℝ, P = bgnParamsOfByTypeLocAndData A D p := Iff.rfl

/-- Every `BGNMetricParams A D` belongs to the full Level 4 tuning space. -/
theorem isTunedByTypeLocAndData_all {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D) :
    IsTunedByTypeLocAndData P := ⟨P.toByTypeLocData, by ext k e <;> rfl⟩

/-- Inclusion Level 1 ⊆ Level 2: untuned parameters are tuned by type. -/
theorem isTunedByType_of_isUntunedParams {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (h : IsUntunedParams P) : IsTunedByType P :=
  ⟨1, 1, 1, 1, h.1, h.2⟩

/-- Inclusion Level 2 ⊆ Level 3: parameters tuned by type are tuned by type and location. -/
theorem isTunedByTypeAndLoc_of_isTunedByType {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (h : IsTunedByType P) : IsTunedByTypeAndLoc P := by
  obtain ⟨ω₀, σ₀, θ₀, η₀, he, hi⟩ := h
  intro k₁ k₂
  refine ⟨fun e ↦ ?_, fun i ↦ (hi k₁ i).trans (hi k₂ i).symm⟩
  obtain ⟨h1, h2, h3⟩ := he k₁ e; obtain ⟨g1, g2, g3⟩ := he k₂ e
  exact ⟨h1.trans g1.symm, h2.trans g2.symm, h3.trans g3.symm⟩

/-- Inclusion Level 3 ⊆ Level 4: parameters tuned by type and location belong to the full
type-location-data space. -/
theorem isTunedByTypeLocAndData_of_isTunedByTypeAndLoc {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (_h : IsTunedByTypeAndLoc P) : IsTunedByTypeLocAndData P :=
  isTunedByTypeLocAndData_all P

/-- At any tuning level up through Level 3 (`IsTunedByTypeAndLoc`), `bgnProjB` averages each edge's
wire vector uniformly across the `D` network copies. -/
theorem bgnProjB_wire_eq_avg_of_isTunedByTypeAndLoc {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (hP : P.IsPositive) (hD : 0 < D) (hloc : IsTunedByTypeAndLoc P)
    (z : BGNStateSpace A D) (k : Fin D) (e : A.edges) :
    bgnWire (bgnProjB A D P z) k e = (1 / (D : ℝ)) • ∑ k' : Fin D, bgnWire z k' e :=
  bgnProjB_wire_eq_avg_of_copyInvariant hP hD
    (fun k₁ k₂ e' ↦ ⟨((hloc k₁ k₂).1 e').2.1, ((hloc k₁ k₂).1 e').1⟩) z k e

/-- Level 2 closure under `metricUpdate`. -/
theorem isTunedByType_metricUpdate (A : LayeredBGNArch) (D : ℕ) (α : ℝ)
    (ε p : BGNTypeIdx → ℝ) : IsTunedByType (bgnParamsOfByType A D (metricUpdate α ε p)) :=
  ⟨metricUpdate α ε p 0, metricUpdate α ε p 1, metricUpdate α ε p 2, metricUpdate α ε p 3,
    fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ ↦ rfl⟩

/-- Level 3 closure under `metricUpdate`. -/
theorem isTunedByTypeAndLoc_metricUpdate (A : LayeredBGNArch) (D : ℕ) (α : ℝ)
    (ε p : BGNTypeLocIdx A → ℝ) :
    IsTunedByTypeAndLoc (bgnParamsOfByTypeAndLoc A D (metricUpdate α ε p)) :=
  fun _ _ ↦ ⟨fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ rfl⟩

/-- Level 4 closure under `metricUpdate`. -/
theorem isTunedByTypeLocAndData_metricUpdate {A : LayeredBGNArch} {D : ℕ}
    (P : BGNMetricParams A D) (α : ℝ) (ε : BGNTypeLocDataIdx A D → ℝ) :
    IsTunedByTypeLocAndData
      (bgnParamsOfByTypeLocAndData A D (metricUpdate α ε P.toByTypeLocData)) :=
  ⟨metricUpdate α ε P.toByTypeLocData, rfl⟩

/-- Positivity preservation of the Level 4 `metricUpdate` step on `BGNMetricParams A D`. -/
theorem isPositive_metricUpdate_byTypeLocAndData {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (hP : P.IsPositive) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {ε : BGNTypeLocDataIdx A D → ℝ} (hε₀ : ∀ idx, 0 ≤ ε idx) (hε : 0 < meanTypeError ε) :
    (bgnParamsOfByTypeLocAndData A D (metricUpdate α ε P.toByTypeLocData)).IsPositive := by
  obtain ⟨hω, hσ, hθ, hη⟩ := hP
  exact ⟨fun k e ↦ metricUpdate_pos (hω k e) hα₀ hα₁ (hε₀ _) hε,
    fun k e ↦ metricUpdate_pos (hσ k e) hα₀ hα₁ (hε₀ _) hε,
    fun k e ↦ metricUpdate_pos (hθ k e) hα₀ hα₁ (hε₀ _) hε,
    fun k i ↦ metricUpdate_pos (hη k i) hα₀ hα₁ (hε₀ _) hε⟩

/-- Strict inclusion Level 1 ⊂ Level 2 whenever `0 < D` and `A` has at least one edge. -/
theorem exists_isTunedByType_not_isUntunedParams {A : LayeredBGNArch} {D : ℕ}
    (hD : 0 < D) (hE : A.edges.Nonempty) :
    ∃ P : BGNMetricParams A D, P.IsPositive ∧ IsTunedByType P ∧ ¬ IsUntunedParams P := by
  obtain ⟨e₀, he₀⟩ := hE
  let P : BGNMetricParams A D := bgnParamsOfByType A D ![2, 1, 1, 1]
  refine ⟨P, ⟨fun _ _ ↦ by norm_num [P],
      fun _ _ ↦ by norm_num [P], fun _ _ ↦ by norm_num [P],
      fun _ _ ↦ by norm_num [P]⟩,
    ⟨2, 1, 1, 1, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ ↦ rfl⟩, fun hunt ↦ ?_⟩
  have h1 : P.omega ⟨0, hD⟩ ⟨e₀, he₀⟩ = 1 := (hunt.1 ⟨0, hD⟩ ⟨e₀, he₀⟩).1
  have h2 : P.omega ⟨0, hD⟩ ⟨e₀, he₀⟩ = 2 := rfl
  linarith

/-- Strict inclusion Level 2 ⊂ Level 3 whenever `0 < D` and `A` has at least `2` edges. -/
theorem exists_isTunedByTypeAndLoc_not_isTunedByType {A : LayeredBGNArch} {D : ℕ}
    (hD : 0 < D) (hE : 2 ≤ A.edges.card) :
    ∃ P : BGNMetricParams A D, P.IsPositive ∧ IsTunedByTypeAndLoc P ∧ ¬ IsTunedByType P := by
  classical
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.edges.card)
  let e₁' : A.edges := ⟨e₁, he₁⟩; let e₂' : A.edges := ⟨e₂, he₂⟩
  have hne' : e₁' ≠ e₂' := fun h ↦ hne (congrArg Subtype.val h)
  let P : BGNMetricParams A D :=
    { omega := fun _ e ↦ if e = e₁' then 2 else 1
      sigma := fun _ _ ↦ 1, theta := fun _ _ ↦ 1, eta := fun _ _ ↦ 1 }
  refine ⟨P, ⟨fun _ e ↦ by by_cases h : e = e₁' <;> simp [P, h],
      fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one⟩,
    fun _ _ ↦ ⟨fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨ω₀, _, _, _, hω, _⟩
  have h1 : P.omega ⟨0, hD⟩ e₁' = ω₀ := (hω ⟨0, hD⟩ e₁').1
  have h2 : P.omega ⟨0, hD⟩ e₂' = ω₀ := (hω ⟨0, hD⟩ e₂').1
  have h1' : P.omega ⟨0, hD⟩ e₁' = 2 := by simp [P]
  have h2' : P.omega ⟨0, hD⟩ e₂' = 1 := by simp [P, hne'.symm]
  linarith

/-- Strict inclusion Level 3 ⊂ Level 4 whenever `2 ≤ D` and `A` has at least one edge. -/
theorem exists_isTunedByTypeLocAndData_not_isTunedByTypeAndLoc {A : LayeredBGNArch} {D : ℕ}
    (hD : 2 ≤ D) (hE : A.edges.Nonempty) :
    ∃ P : BGNMetricParams A D,
      P.IsPositive ∧ IsTunedByTypeLocAndData P ∧ ¬ IsTunedByTypeAndLoc P := by
  obtain ⟨e₀, he₀⟩ := hE
  let k₀ : Fin D := ⟨0, by omega⟩; let k₁ : Fin D := ⟨1, by omega⟩
  let P : BGNMetricParams A D :=
    { omega := fun k _ ↦ if k = k₀ then 2 else 1
      sigma := fun _ _ ↦ 1, theta := fun _ _ ↦ 1, eta := fun _ _ ↦ 1 }
  refine ⟨P, ⟨fun k _ ↦ by by_cases h : k = k₀ <;> simp [P, h],
      fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one⟩,
    isTunedByTypeLocAndData_all P, fun hloc ↦ ?_⟩
  have heq : P.omega k₀ ⟨e₀, he₀⟩ = P.omega k₁ ⟨e₀, he₀⟩ := ((hloc k₀ k₁).1 ⟨e₀, he₀⟩).1
  have h01 : k₁ ≠ k₀ := fun h ↦ by have hv := congrArg Fin.val h; simp [k₀, k₁] at hv
  have h1' : P.omega k₀ ⟨e₀, he₀⟩ = 2 := by simp [P]
  have h2' : P.omega k₁ ⟨e₀, he₀⟩ = 1 := by simp [P, h01]
  linarith

end MetricTuningHierarchy

/-! ### Section 2: Four-Variable-Type BGN Discrepancy Partition Bridge -/

section FourTypePartitionBridge

/-- Four-variable-type block dimension profile `![D * |E|, D * |E|, D * |E|, D * |V|]` partitioning
`BGNStateSpace A D` into `(w₁, w₂, x, y)`. -/
@[expose] def bgnTypeBlockDim (A : LayeredBGNArch) (D : ℕ) : Fin 4 → ℕ :=
  ![D * A.edges.card, D * A.edges.card, D * A.edges.card, D * Fintype.card (BGNNode A)]

/-- Definitional unfolding of `bgnTypeBlockDim`. -/
theorem bgnTypeBlockDim_def (A : LayeredBGNArch) (D : ℕ) :
    bgnTypeBlockDim A D =
      ![D * A.edges.card, D * A.edges.card, D * A.edges.card, D * Fintype.card (BGNNode A)] := rfl

@[simp, grind =] theorem bgnTypeBlockDim_zero (A : LayeredBGNArch) (D : ℕ) :
    bgnTypeBlockDim A D 0 = D * A.edges.card := rfl
@[simp, grind =] theorem bgnTypeBlockDim_one (A : LayeredBGNArch) (D : ℕ) :
    bgnTypeBlockDim A D 1 = D * A.edges.card := rfl
@[simp, grind =] theorem bgnTypeBlockDim_two (A : LayeredBGNArch) (D : ℕ) :
    bgnTypeBlockDim A D 2 = D * A.edges.card := rfl
@[simp, grind =] theorem bgnTypeBlockDim_three (A : LayeredBGNArch) (D : ℕ) :
    bgnTypeBlockDim A D 3 = D * Fintype.card (BGNNode A) := rfl

private def bgnCopyEdgeEquiv (A : LayeredBGNArch) (D : ℕ) :
    (Fin D × A.edges) ≃ Fin (D * A.edges.card) :=
  Fintype.equivFinOfCardEq (by simp)

private def bgnCopyNodeEquiv (A : LayeredBGNArch) (D : ℕ) :
    (Fin D × BGNNode A) ≃ Fin (D * Fintype.card (BGNNode A)) :=
  Fintype.equivFinOfCardEq (by simp)

private def bgnBlockW0 (A : LayeredBGNArch) (D : ℕ) (z : BGNStateSpace A D) :
    EuclideanSpace ℝ (Fin (D * A.edges.card)) :=
  WithLp.toLp 2 fun a ↦
    bgnWire z ((bgnCopyEdgeEquiv A D).symm a).1 ((bgnCopyEdgeEquiv A D).symm a).2 0

private def bgnBlockW1 (A : LayeredBGNArch) (D : ℕ) (z : BGNStateSpace A D) :
    EuclideanSpace ℝ (Fin (D * A.edges.card)) :=
  WithLp.toLp 2 fun a ↦
    bgnWire z ((bgnCopyEdgeEquiv A D).symm a).1 ((bgnCopyEdgeEquiv A D).symm a).2 1

private def bgnBlockX (A : LayeredBGNArch) (D : ℕ) (z : BGNStateSpace A D) :
    EuclideanSpace ℝ (Fin (D * A.edges.card)) :=
  WithLp.toLp 2 fun a ↦
    bgnEdge z ((bgnCopyEdgeEquiv A D).symm a).1 ((bgnCopyEdgeEquiv A D).symm a).2

private def bgnBlockY (A : LayeredBGNArch) (D : ℕ) (z : BGNStateSpace A D) :
    EuclideanSpace ℝ (Fin (D * Fintype.card (BGNNode A))) :=
  WithLp.toLp 2 fun b ↦
    bgnNode z ((bgnCopyNodeEquiv A D).symm b).1 ((bgnCopyNodeEquiv A D).symm b).2

private lemma norm_bgnBlockW0_sq (A : LayeredBGNArch) (D : ℕ) (z : BGNStateSpace A D) :
    ‖bgnBlockW0 A D z‖ ^ 2 = ∑ k : Fin D, ∑ e : A.edges, (bgnWire z k e 0) ^ 2 := by
  rw [bgnBlockW0, EuclideanSpace.real_norm_sq_eq]
  refine (Equiv.sum_comp (bgnCopyEdgeEquiv A D).symm fun ke : Fin D × A.edges ↦
    (bgnWire z ke.1 ke.2 0) ^ 2).trans ?_
  exact Fintype.sum_prod_type _

private lemma norm_bgnBlockW1_sq (A : LayeredBGNArch) (D : ℕ) (z : BGNStateSpace A D) :
    ‖bgnBlockW1 A D z‖ ^ 2 = ∑ k : Fin D, ∑ e : A.edges, (bgnWire z k e 1) ^ 2 := by
  rw [bgnBlockW1, EuclideanSpace.real_norm_sq_eq]
  refine (Equiv.sum_comp (bgnCopyEdgeEquiv A D).symm fun ke : Fin D × A.edges ↦
    (bgnWire z ke.1 ke.2 1) ^ 2).trans ?_
  exact Fintype.sum_prod_type _

private lemma norm_bgnBlockX_sq (A : LayeredBGNArch) (D : ℕ) (z : BGNStateSpace A D) :
    ‖bgnBlockX A D z‖ ^ 2 = ∑ k : Fin D, ∑ e : A.edges, (bgnEdge z k e) ^ 2 := by
  rw [bgnBlockX, EuclideanSpace.real_norm_sq_eq]
  refine (Equiv.sum_comp (bgnCopyEdgeEquiv A D).symm fun ke : Fin D × A.edges ↦
    (bgnEdge z ke.1 ke.2) ^ 2).trans ?_
  exact Fintype.sum_prod_type _

private lemma norm_bgnBlockY_sq (A : LayeredBGNArch) (D : ℕ) (z : BGNStateSpace A D) :
    ‖bgnBlockY A D z‖ ^ 2 = ∑ k : Fin D, ∑ v : BGNNode A, (bgnNode z k v) ^ 2 := by
  rw [bgnBlockY, EuclideanSpace.real_norm_sq_eq]
  refine (Equiv.sum_comp (bgnCopyNodeEquiv A D).symm fun kv : Fin D × BGNNode A ↦
    (bgnNode z kv.1 kv.2) ^ 2).trans ?_
  exact Fintype.sum_prod_type _

private def bgnTypePartitionedToFun (A : LayeredBGNArch) (D : ℕ) (z : BGNStateSpace A D) :
    PartitionedSpace (bgnTypeBlockDim A D) :=
  WithLp.toLp 2 fun t : Fin 4 ↦ match t with
    | ⟨0, _⟩ => bgnBlockW0 A D z
    | ⟨1, _⟩ => bgnBlockW1 A D z
    | ⟨2, _⟩ => bgnBlockX A D z
    | ⟨3, _⟩ => bgnBlockY A D z

private def bgnTypePartitionedInvFun (A : LayeredBGNArch) (D : ℕ)
    (p : PartitionedSpace (bgnTypeBlockDim A D)) : BGNStateSpace A D :=
  bgnStateMk
    (fun k e ↦ !₂[(p 0) (bgnCopyEdgeEquiv A D (k, e)), (p 1) (bgnCopyEdgeEquiv A D (k, e))])
    (fun k e ↦ (p 2) (bgnCopyEdgeEquiv A D (k, e)))
    (fun k v ↦ (p 3) (bgnCopyNodeEquiv A D (k, v)))

/-- Linear isometry equivalence partitioning `BGNStateSpace A D` into the four BGN variable types
`w₁` (wire negation coordinate), `w₂` (wire presence coordinate), `x` (edge truth copy), and `y`
(node truth value), bridging `BGNStateSpace A D` to `PartitionedSpace (bgnTypeBlockDim A D)` and
the per-type normalized RMS discrepancies `(\epsilon_{w_1}, \epsilon_{w_2}, \epsilon_x,
\epsilon_y)`. -/
def bgnTypePartitionedEquiv (A : LayeredBGNArch) (D : ℕ) :
    BGNStateSpace A D ≃ₗᵢ[ℝ] PartitionedSpace (bgnTypeBlockDim A D) where
  toFun := bgnTypePartitionedToFun A D
  invFun := bgnTypePartitionedInvFun A D
  left_inv z := bgnStateSpace_ext
    (fun k e ↦ by
      ext c; fin_cases c
      · exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0)
          (congrArg (fun ke : Fin D × A.edges ↦ bgnWire z ke.1 ke.2)
            ((bgnCopyEdgeEquiv A D).symm_apply_apply (k, e)))
      · exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1)
          (congrArg (fun ke : Fin D × A.edges ↦ bgnWire z ke.1 ke.2)
            ((bgnCopyEdgeEquiv A D).symm_apply_apply (k, e))))
    (fun k e ↦ congrArg (fun ke : Fin D × A.edges ↦ bgnEdge z ke.1 ke.2)
      ((bgnCopyEdgeEquiv A D).symm_apply_apply (k, e)))
    (fun k v ↦ congrArg (fun kv : Fin D × BGNNode A ↦ bgnNode z kv.1 kv.2)
      ((bgnCopyNodeEquiv A D).symm_apply_apply (k, v)))
  right_inv p := by
    ext t k; fin_cases t
    · exact congrArg (fun a ↦ (p 0) a) ((bgnCopyEdgeEquiv A D).apply_symm_apply k)
    · exact congrArg (fun a ↦ (p 1) a) ((bgnCopyEdgeEquiv A D).apply_symm_apply k)
    · exact congrArg (fun a ↦ (p 2) a) ((bgnCopyEdgeEquiv A D).apply_symm_apply k)
    · exact congrArg (fun b ↦ (p 3) b) ((bgnCopyNodeEquiv A D).apply_symm_apply k)
  map_add' _ _ := by ext t k; fin_cases t <;> rfl
  map_smul' _ _ := by ext t k; fin_cases t <;> rfl
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_partitionedSpace_sq, Fin.sum_univ_four, norm_bgnStateSpace_sq]
    change ‖bgnBlockW0 A D z‖ ^ 2 + ‖bgnBlockW1 A D z‖ ^ 2 + ‖bgnBlockX A D z‖ ^ 2 +
        ‖bgnBlockY A D z‖ ^ 2 = _
    rw [norm_bgnBlockW0_sq, norm_bgnBlockW1_sq, norm_bgnBlockX_sq, norm_bgnBlockY_sq]
    have hw : (∑ k : Fin D, ∑ e : A.edges, (bgnWire z k e 0) ^ 2) +
        (∑ k : Fin D, ∑ e : A.edges, (bgnWire z k e 1) ^ 2) =
        ∑ k : Fin D, ∑ e : A.edges, ‖bgnWire z k e‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hw]

/-- Squared Euclidean norm of block `0` (`w₁` wire coordinates) under `bgnTypePartitionedEquiv`. -/
@[simp, grind =]
theorem norm_bgnTypePartitionedEquiv_zero_sq (A : LayeredBGNArch) (D : ℕ)
    (z : BGNStateSpace A D) :
    ‖bgnTypePartitionedEquiv A D z 0‖ ^ 2 =
      ∑ k : Fin D, ∑ e : A.edges, (bgnWire z k e 0) ^ 2 :=
  norm_bgnBlockW0_sq A D z

/-- Squared Euclidean norm of block `1` (`w₂` wire coordinates) under `bgnTypePartitionedEquiv`. -/
@[simp, grind =]
theorem norm_bgnTypePartitionedEquiv_one_sq (A : LayeredBGNArch) (D : ℕ)
    (z : BGNStateSpace A D) :
    ‖bgnTypePartitionedEquiv A D z 1‖ ^ 2 =
      ∑ k : Fin D, ∑ e : A.edges, (bgnWire z k e 1) ^ 2 :=
  norm_bgnBlockW1_sq A D z

/-- Squared Euclidean norm of block `2` (`x` edge truth copies) under `bgnTypePartitionedEquiv`. -/
@[simp, grind =]
theorem norm_bgnTypePartitionedEquiv_two_sq (A : LayeredBGNArch) (D : ℕ)
    (z : BGNStateSpace A D) :
    ‖bgnTypePartitionedEquiv A D z 2‖ ^ 2 =
      ∑ k : Fin D, ∑ e : A.edges, (bgnEdge z k e) ^ 2 :=
  norm_bgnBlockX_sq A D z

/-- Squared Euclidean norm of block `3` (`y` node truth values) under `bgnTypePartitionedEquiv`. -/
@[simp, grind =]
theorem norm_bgnTypePartitionedEquiv_three_sq (A : LayeredBGNArch) (D : ℕ)
    (z : BGNStateSpace A D) :
    ‖bgnTypePartitionedEquiv A D z 3‖ ^ 2 =
      ∑ k : Fin D, ∑ v : BGNNode A, (bgnNode z k v) ^ 2 :=
  norm_bgnBlockY_sq A D z

/-- Align Level-2 metric parameters `(ω, σ, θ, η)` with the four state blocks `(w₁, w₂, x, y)`
indexed by `(σ, ω, θ, η)`. -/
@[expose] def bgnTypeWeightVec (p : BGNTypeIdx → ℝ) : Fin 4 → ℝ := ![p 1, p 0, p 2, p 3]

/-- Definitional unfolding of `bgnTypeWeightVec`. -/
theorem bgnTypeWeightVec_def (p : BGNTypeIdx → ℝ) :
    bgnTypeWeightVec p = ![p 1, p 0, p 2, p 3] := rfl

@[simp, grind =] theorem bgnTypeWeightVec_zero (p : BGNTypeIdx → ℝ) :
    bgnTypeWeightVec p 0 = p 1 := rfl
@[simp, grind =] theorem bgnTypeWeightVec_one (p : BGNTypeIdx → ℝ) :
    bgnTypeWeightVec p 1 = p 0 := rfl
@[simp, grind =] theorem bgnTypeWeightVec_two (p : BGNTypeIdx → ℝ) :
    bgnTypeWeightVec p 2 = p 2 := rfl
@[simp, grind =] theorem bgnTypeWeightVec_three (p : BGNTypeIdx → ℝ) :
    bgnTypeWeightVec p 3 = p 3 := rfl

/-- Normalized RMS discrepancy `\epsilon_{w_1}` of the `w₁` wire coordinates under
`bgnTypePartitionedEquiv`. -/
theorem typeRmsError_bgnTypePartitionedEquiv_zero (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeIdx → ℝ) (d : BGNStateSpace A D) :
    typeRmsError (bgnTypeWeightVec p) (bgnTypePartitionedEquiv A D d) 0 =
      (1 / p 1) * √((∑ k : Fin D, ∑ e : A.edges, (bgnWire d k e 0) ^ 2) /
        ((D * A.edges.card : ℕ) : ℝ)) := by
  rw [typeRmsError_apply, bgnTypeWeightVec_zero, norm_bgnTypePartitionedEquiv_zero_sq,
    bgnTypeBlockDim_zero]

/-- Normalized RMS discrepancy `\epsilon_{w_2}` of the `w₂` wire coordinates under
`bgnTypePartitionedEquiv`. -/
theorem typeRmsError_bgnTypePartitionedEquiv_one (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeIdx → ℝ) (d : BGNStateSpace A D) :
    typeRmsError (bgnTypeWeightVec p) (bgnTypePartitionedEquiv A D d) 1 =
      (1 / p 0) * √((∑ k : Fin D, ∑ e : A.edges, (bgnWire d k e 1) ^ 2) /
        ((D * A.edges.card : ℕ) : ℝ)) := by
  rw [typeRmsError_apply, bgnTypeWeightVec_one, norm_bgnTypePartitionedEquiv_one_sq,
    bgnTypeBlockDim_one]

/-- Normalized RMS discrepancy `\epsilon_x` of the edge truth copies under
`bgnTypePartitionedEquiv`. -/
theorem typeRmsError_bgnTypePartitionedEquiv_two (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeIdx → ℝ) (d : BGNStateSpace A D) :
    typeRmsError (bgnTypeWeightVec p) (bgnTypePartitionedEquiv A D d) 2 =
      (1 / p 2) * √((∑ k : Fin D, ∑ e : A.edges, (bgnEdge d k e) ^ 2) /
        ((D * A.edges.card : ℕ) : ℝ)) := by
  rw [typeRmsError_apply, bgnTypeWeightVec_two, norm_bgnTypePartitionedEquiv_two_sq,
    bgnTypeBlockDim_two]

/-- Normalized RMS discrepancy `\epsilon_y` of the node truth values under
`bgnTypePartitionedEquiv`. -/
theorem typeRmsError_bgnTypePartitionedEquiv_three (A : LayeredBGNArch) (D : ℕ)
    (p : BGNTypeIdx → ℝ) (d : BGNStateSpace A D) :
    typeRmsError (bgnTypeWeightVec p) (bgnTypePartitionedEquiv A D d) 3 =
      (1 / p 3) * √((∑ k : Fin D, ∑ v : BGNNode A, (bgnNode d k v) ^ 2) /
        ((D * Fintype.card (BGNNode A) : ℕ) : ℝ)) := by
  rw [typeRmsError_apply, bgnTypeWeightVec_three, norm_bgnTypePartitionedEquiv_three_sq,
    bgnTypeBlockDim_three]

/-- Adiabatic Level-2 metric parameter update driven by the four-type RMS discrepancies
`(\epsilon_{w_1}, \epsilon_{w_2}, \epsilon_x, \epsilon_y)` of a BGN discrepancy vector
`d : BGNStateSpace A D`. -/
@[expose] def bgnByTypeMetricUpdate (A : LayeredBGNArch) (D : ℕ) (α : ℝ) (p : BGNTypeIdx → ℝ)
    (d : BGNStateSpace A D) : BGNMetricParams A D :=
  let ε := typeRmsError (bgnTypeWeightVec p) (bgnTypePartitionedEquiv A D d)
  let η' := metricUpdate α ε (bgnTypeWeightVec p)
  bgnParamsOfByType A D ![η' 1, η' 0, η' 2, η' 3]

/-- Definitional unfolding of `bgnByTypeMetricUpdate`. -/
theorem bgnByTypeMetricUpdate_def (A : LayeredBGNArch) (D : ℕ) (α : ℝ) (p : BGNTypeIdx → ℝ)
    (d : BGNStateSpace A D) :
    bgnByTypeMetricUpdate A D α p d =
      let ε := typeRmsError (bgnTypeWeightVec p) (bgnTypePartitionedEquiv A D d)
      let η' := metricUpdate α ε (bgnTypeWeightVec p)
      bgnParamsOfByType A D ![η' 1, η' 0, η' 2, η' 3] := rfl

/-- `bgnByTypeMetricUpdate` preserves Level-2 (`IsTunedByType`) structure. -/
theorem isTunedByType_bgnByTypeMetricUpdate (A : LayeredBGNArch) (D : ℕ) (α : ℝ)
    (p : BGNTypeIdx → ℝ) (d : BGNStateSpace A D) :
    IsTunedByType (bgnByTypeMetricUpdate A D α p d) := by
  rw [bgnByTypeMetricUpdate_def]
  exact ⟨_, _, _, _, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ ↦ rfl⟩

/-- `bgnByTypeMetricUpdate` preserves strict positivity whenever `0 ≤ α < 1`, all initial
weights `p t` are positive, and the four-type mean RMS discrepancy is strictly positive. -/
theorem isPositive_bgnByTypeMetricUpdate (A : LayeredBGNArch) (D : ℕ) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) {p : BGNTypeIdx → ℝ} (hp : ∀ t, 0 < p t) (d : BGNStateSpace A D)
    (hε : 0 < meanTypeError (typeRmsError (bgnTypeWeightVec p) (bgnTypePartitionedEquiv A D d))) :
    (bgnByTypeMetricUpdate A D α p d).IsPositive := by
  let ε := typeRmsError (bgnTypeWeightVec p) (bgnTypePartitionedEquiv A D d)
  have hw : ∀ t : Fin 4, 0 < bgnTypeWeightVec p t := fun t ↦ by
    fin_cases t <;> simp [hp]
  have hε₀ : ∀ t : Fin 4, 0 ≤ ε t := fun t ↦ typeRmsError_nonneg (hw t)
  have hpos : ∀ t : Fin 4, 0 < metricUpdate α ε (bgnTypeWeightVec p) t := fun t ↦
    metricUpdate_pos (hw t) hα₀ hα₁ (hε₀ t) hε
  rw [bgnByTypeMetricUpdate_def]
  exact ⟨fun _ _ ↦ hpos 1, fun _ _ ↦ hpos 0, fun _ _ ↦ hpos 2, fun _ _ ↦ hpos 3⟩

end FourTypePartitionBridge

/-! ### Section 3: Concrete Intended-Domain Three-Layer BGN Witness (`M = 2 < N = 3`, `D = 2`) -/

section ConcreteWitness

/-- Layer sizes `(2, 2, 3)` for a concrete three-layer BGN (`M = 2` latent inputs, `2` hidden
nodes, `N = 3` outputs, satisfying `M < N`). -/
@[expose] def witnessBGNLayerSize : Fin 3 → ℕ
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3

/-- Complete adjacent-layer candidate edge set for layer sizes `(2, 2, 3)` (`10` candidate edges:
`2 × 2 = 4` from layer `0` to `1` and `2 × 3 = 6` from layer `1` to `2`). -/
@[expose] def witnessBGNEdges :
    Finset ((Σ l : Fin 3, Fin (witnessBGNLayerSize l)) ×
      (Σ l : Fin 3, Fin (witnessBGNLayerSize l))) :=
  Finset.univ.filter fun e ↦ e.1.1.val + 1 = e.2.1.val

/-- Concrete complete three-layer BGN architecture with `M = 2` latent inputs, `2` intermediate
nodes, `N = 3` outputs (`M < N`), and `10` adjacent-layer candidate edges. -/
@[expose] def witnessBGNArch : LayeredBGNArch where
  numLayers := 2; one_le_numLayers := by decide
  layerSize := witnessBGNLayerSize; edges := witnessBGNEdges
  isFeedForward e he := Nat.lt_of_succ_le (Finset.mem_filter.mp he).2.le

/-- `witnessBGNArch` satisfies the generative bottleneck condition `M = 2 < N = 3`. -/
theorem witnessBGNArch_inputSize_lt_outputSize :
    witnessBGNArch.layerSize 0 = 2 ∧
      witnessBGNArch.layerSize (Fin.last witnessBGNArch.numLayers) = 3 ∧
      witnessBGNArch.layerSize 0 <
        witnessBGNArch.layerSize (Fin.last witnessBGNArch.numLayers) :=
  ⟨rfl, rfl, by decide⟩

/-- `witnessBGNArch` has `10` candidate edges (`2 × 2 + 2 × 3 = 10`). -/
theorem witnessBGNArch_edges_card : witnessBGNArch.edges.card = 10 := by decide

/-- Concrete dataset of `D = 2` distinct 3-bit output strings:
`data 0 = ![true, false, true]` and `data 1 = ![false, true, true]`. -/
def witnessBGNData :
    Fin 2 → Fin (witnessBGNArch.layerSize (Fin.last witnessBGNArch.numLayers)) → Bool
  | ⟨0, _⟩ => ![true, false, true] | ⟨1, _⟩ => ![false, true, true]

/-- Concrete `{NOT, OR}` wire assignment on `witnessBGNArch`:
`posWire` on `(0,0)→(1,0)`, `(0,1)→(1,1)`, `(1,0)→(2,0)`, `(1,0)→(2,2)`, `(1,1)→(2,2)`;
`negWire` on `(1,0)→(2,1)`; `noWire` elsewhere. -/
def witnessBGNWires (e : witnessBGNArch.edges) : WireState :=
  match e.1.1.1.val, e.1.1.2.val, e.1.2.1.val, e.1.2.2.val with
  | 0, 0, 1, 0 => .posWire | 0, 1, 1, 1 => .posWire | 1, 0, 2, 0 => .posWire
  | 1, 0, 2, 1 => .negWire | 1, 0, 2, 2 => .posWire | 1, 1, 2, 2 => .posWire
  | _, _, _, _ => .noWire

/-- Every node of `witnessBGNArch` has at most `2` active (`≠ .noWire`) incoming wires under
`witnessBGNWires`, confirming the 2-input `OR` gate fan-in condition. -/
theorem isTwoInputWireAssign_witnessBGNWires :
    IsTwoInputWireAssign witnessBGNArch witnessBGNWires := by
  intro v
  refine (Finset.card_filter_le _ _).trans ?_
  rw [← Fintype.card_coe, ← Fintype.card_fin 2]
  have hlt : ∀ e : witnessBGNArch.inEdges v, e.1.1.1.2.val < 2 := by
    rintro ⟨⟨⟨⟨⟨l, hl⟩, m⟩, dst⟩, he⟩, _⟩
    have hstep : l + 1 = dst.1.val := (Finset.mem_filter.mp he).2
    have hnum : witnessBGNArch.numLayers = 2 := rfl
    have hlt2 : l < 2 := by have := dst.1.isLt; omega
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;> exact m.isLt
  refine Fintype.card_le_of_injective (fun e ↦ ⟨e.1.1.1.2.val, hlt e⟩) ?_
  rintro ⟨⟨⟨⟨l₁, m₁⟩, d₁⟩, he₁⟩, hin₁⟩ ⟨⟨⟨⟨l₂, m₂⟩, d₂⟩, he₂⟩, hin₂⟩ hval
  have hd₁ : d₁ = v := witnessBGNArch.mem_inEdges_iff.mp hin₁
  have hd₂ : d₂ = v := witnessBGNArch.mem_inEdges_iff.mp hin₂
  have hl₁ : l₁.val + 1 = v.1.val := hd₁ ▸ (Finset.mem_filter.mp he₁).2
  have hl₂ : l₂.val + 1 = v.1.val := hd₂ ▸ (Finset.mem_filter.mp he₂).2
  have hl : l₁ = l₂ := Fin.ext (by omega)
  subst hd₁ hd₂ hl
  have hm : m₁ = m₂ := Fin.ext (Fin.mk.inj hval)
  subst hm
  rfl

private lemma eval_witness_hidden (latent : Fin (witnessBGNArch.layerSize 0) → Bool)
    (i : Fin 2) :
    evalBGNCircuit witnessBGNArch witnessBGNWires latent ⟨⟨1, by decide⟩, i⟩ = latent i := by
  have hne : (⟨1, by decide⟩ : Fin (witnessBGNArch.numLayers + 1)) ≠ 0 := by decide
  rw [evalBGNCircuit_of_ne_zero witnessBGNArch witnessBGNWires latent hne]
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨l, m⟩, dst⟩, hmem⟩, hin, hpass⟩
    have hdst : dst = ⟨⟨1, by decide⟩, i⟩ := witnessBGNArch.mem_inEdges_iff.mp hin
    have hl : l.val + 1 = 1 := by
      have h := (Finset.mem_filter.mp hmem).2; rw [hdst] at h; exact h
    have hl0 : l = 0 := Fin.ext (by change l.val = 0; omega)
    subst hl0; subst hdst
    have h0 : evalBGNCircuit witnessBGNArch witnessBGNWires latent ⟨0, m⟩ = latent m :=
      evalBGNCircuit_zero witnessBGNArch witnessBGNWires latent m
    rw [show (⟨(⟨0, m⟩, ⟨⟨1, _⟩, i⟩), hmem⟩ : witnessBGNArch.edges).1.1 = ⟨0, m⟩ from rfl, h0]
      at hpass
    fin_cases i <;> fin_cases m <;> first | exact hpass | simp [witnessBGNWires] at hpass
  · intro hlat
    let s : BGNNode witnessBGNArch := ⟨0, i⟩
    let t : BGNNode witnessBGNArch := ⟨⟨1, by decide⟩, i⟩
    have hmem : (s, t) ∈ witnessBGNArch.edges :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    refine ⟨⟨(s, t), hmem⟩, witnessBGNArch.mem_inEdges_iff.mpr rfl, ?_⟩
    have h0 : evalBGNCircuit witnessBGNArch witnessBGNWires latent s = latent i :=
      evalBGNCircuit_zero witnessBGNArch witnessBGNWires latent i
    rw [show (⟨(s, t), hmem⟩ : witnessBGNArch.edges).1.1 = s from rfl, h0]
    fin_cases i <;> exact hlat

private lemma eval_witness_output (latent : Fin 2 → Bool) (j : Fin 3) :
    evalBGNOutput witnessBGNArch witnessBGNWires latent j =
      ![latent 0, !(latent 0), latent 0 || latent 1] j := by
  change evalBGNCircuit witnessBGNArch witnessBGNWires latent
    ⟨Fin.last witnessBGNArch.numLayers, j⟩ = _
  rw [evalBGNCircuit_of_ne_zero witnessBGNArch witnessBGNWires latent witnessBGNArch.last_ne_zero]
  apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨l, m⟩, dst⟩, hmem⟩, hin, hpass⟩
    have hdst : dst = ⟨Fin.last witnessBGNArch.numLayers, j⟩ :=
      witnessBGNArch.mem_inEdges_iff.mp hin
    have hl : l.val + 1 = 2 := by
      have h := (Finset.mem_filter.mp hmem).2; rw [hdst] at h; exact h
    have hl1 : l = ⟨1, by decide⟩ := Fin.ext (by change l.val = 1; omega)
    subst hl1; subst hdst
    have h1 : evalBGNCircuit witnessBGNArch witnessBGNWires latent ⟨⟨1, by decide⟩, m⟩ =
        latent m := eval_witness_hidden latent m
    rw [show (⟨(⟨⟨1, _⟩, m⟩, ⟨Fin.last _, j⟩), hmem⟩ : witnessBGNArch.edges).1.1 =
      ⟨⟨1, by decide⟩, m⟩ from rfl, h1] at hpass
    fin_cases j <;> fin_cases m
    · exact hpass
    · simp [witnessBGNWires] at hpass
    · exact hpass
    · simp [witnessBGNWires] at hpass
    · exact Bool.or_eq_true_iff.mpr (Or.inl hpass)
    · exact Bool.or_eq_true_iff.mpr (Or.inr hpass)
  · intro htarget
    let e_mk : ∀ (a : Fin 2) (b : Fin 3), witnessBGNArch.edges := fun a b ↦
      ⟨(⟨⟨1, by decide⟩, a⟩, ⟨Fin.last witnessBGNArch.numLayers, b⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have hpass_eq : ∀ (a : Fin 2) (b : Fin 3),
        (witnessBGNWires (e_mk a b)).passesTrue
          (evalBGNCircuit witnessBGNArch witnessBGNWires latent (e_mk a b).1.1) =
        (witnessBGNWires (e_mk a b)).passesTrue (latent a) := fun a b ↦
      congrArg (witnessBGNWires (e_mk a b)).passesTrue (eval_witness_hidden latent a)
    fin_cases j
    · refine ⟨e_mk 0 0, witnessBGNArch.mem_inEdges_iff.mpr rfl, ?_⟩; rw [hpass_eq]; exact htarget
    · refine ⟨e_mk 0 1, witnessBGNArch.mem_inEdges_iff.mpr rfl, ?_⟩; rw [hpass_eq]; exact htarget
    · rcases Bool.or_eq_true_iff.mp htarget with h0 | h1
      · refine ⟨e_mk 0 2, witnessBGNArch.mem_inEdges_iff.mpr rfl, ?_⟩; rw [hpass_eq]; exact h0
      · refine ⟨e_mk 1 2, witnessBGNArch.mem_inEdges_iff.mpr rfl, ?_⟩; rw [hpass_eq]; exact h1

/-- Explicit nonemptiness of `bgnSetA ∩ bgnSetB` on `witnessBGNArch` (`D = 2`) for every positive
metric parameter configuration `P`, witnessed by the concrete `{NOT, OR}` circuit
`witnessBGNWires`. -/
theorem nonempty_bgnSetA_inter_bgnSetB_witness {P : BGNMetricParams witnessBGNArch 2}
    (hP : P.IsPositive) :
    (bgnSetA witnessBGNArch 2 P witnessBGNData ∩ bgnSetB witnessBGNArch 2 P).Nonempty := by
  rw [nonempty_bgnSetA_inter_bgnSetB_iff hP (by decide)]
  refine ⟨witnessBGNWires, fun k ↦ ?_⟩
  fin_cases k
  · exact ⟨![true, false], funext fun j ↦
      (eval_witness_output ![true, false] j).trans (by fin_cases j <;> rfl)⟩
  · exact ⟨![false, true], funext fun j ↦
      (eval_witness_output ![false, true] j).trans (by fin_cases j <;> rfl)⟩

/-- Exact output-string cardinality of `witnessBGNWires` on `witnessBGNArch`: the circuit generates
precisely `3` distinct 3-bit output strings (`![false, true, false]`, `![false, true, true]`, and
`![true, false, true]`). -/
theorem witnessBGNArch_output_range_ncard :
    (Set.range (evalBGNOutput witnessBGNArch witnessBGNWires)).ncard = 3 := by
  let OutStr := Fin (witnessBGNArch.layerSize (Fin.last witnessBGNArch.numLayers)) → Bool
  let s₀ : OutStr := ![false, true, false]
  let s₁ : OutStr := ![false, true, true]
  let s₂ : OutStr := ![true, false, true]
  have hrange : Set.range (evalBGNOutput witnessBGNArch witnessBGNWires) =
      (({s₀, s₁, s₂} : Finset OutStr) : Set OutStr) := by
    ext y
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨latent, rfl⟩
      let lat2 : Fin 2 → Bool := latent
      have hev : evalBGNOutput witnessBGNArch witnessBGNWires latent =
          ![lat2 0, !(lat2 0), lat2 0 || lat2 1] :=
        funext (eval_witness_output lat2)
      rw [hev]
      cases h0 : lat2 0 <;> cases h1 : lat2 1
      · left; ext j; fin_cases j <;> simp [s₀]
      · right; left; ext j; fin_cases j <;> simp [s₁]
      · right; right; ext j; fin_cases j <;> simp [s₂]
      · right; right; ext j; fin_cases j <;> simp [s₂]
    · rintro (rfl | rfl | rfl)
      · exact ⟨![false, false], funext fun j ↦
          (eval_witness_output ![false, false] j).trans (by fin_cases j <;> rfl)⟩
      · exact ⟨![false, true], funext fun j ↦
          (eval_witness_output ![false, true] j).trans (by fin_cases j <;> rfl)⟩
      · exact ⟨![true, false], funext fun j ↦
          (eval_witness_output ![true, false] j).trans (by fin_cases j <;> rfl)⟩
  rw [hrange, Set.ncard_coe_finset]
  have hcard : ({s₀, s₁, s₂} : Finset (Fin 3 → Bool)).card = 3 := by decide
  exact hcard

/-- On `witnessBGNArch` (`M = 2`, `D = 2`), the trained circuit `witnessBGNWires` generates `3`
distinct output strings, strictly more than the `D = 2` training strings yet strictly fewer than
all `2^M = 4` possible output patterns (`2 < 3 < 2^M`). -/
theorem witnessBGNArch_output_strictly_between_D_and_pow :
    2 < (Set.range (evalBGNOutput witnessBGNArch witnessBGNWires)).ncard ∧
      (Set.range (evalBGNOutput witnessBGNArch witnessBGNWires)).ncard <
        2 ^ witnessBGNArch.layerSize 0 := by
  rw [witnessBGNArch_output_range_ncard]
  decide

/-- Complete strict separation of all four metric tuning levels on `witnessBGNArch` with `D = 2`:
`Level 1 ⊊ Level 2 ⊊ Level 3 ⊊ Level 4`. -/
theorem witnessBGNArch_tuning_hierarchy_strict :
    (∃ P : BGNMetricParams witnessBGNArch 2,
      P.IsPositive ∧ IsTunedByType P ∧ ¬ IsUntunedParams P) ∧
    (∃ P : BGNMetricParams witnessBGNArch 2,
      P.IsPositive ∧ IsTunedByTypeAndLoc P ∧ ¬ IsTunedByType P) ∧
    (∃ P : BGNMetricParams witnessBGNArch 2,
      P.IsPositive ∧ IsTunedByTypeLocAndData P ∧ ¬ IsTunedByTypeAndLoc P) := by
  have hcard : witnessBGNArch.edges.card = 10 := witnessBGNArch_edges_card
  have hne : witnessBGNArch.edges.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨exists_isTunedByType_not_isUntunedParams (by decide) hne,
    exists_isTunedByTypeAndLoc_not_isTunedByType (by decide) (by omega),
    exists_isTunedByTypeLocAndData_not_isTunedByTypeAndLoc (by decide) hne⟩

/-- On `witnessBGNArch`, the four-level parameter counts are `4`, `37` (`3 * 10 + 7`), and `74`
(`2 * 37`). -/
theorem witnessBGNArch_tuning_param_counts :
    Fintype.card BGNTypeIdx = 4 ∧ Fintype.card (BGNTypeLocIdx witnessBGNArch) = 37 ∧
      Fintype.card (BGNTypeLocDataIdx witnessBGNArch 2) = 74 := by
  have hV : Fintype.card (BGNNode witnessBGNArch) = 7 := by decide
  exact ⟨rfl, by rw [card_bgnTypeLocIdx, witnessBGNArch_edges_card, hV],
    by rw [card_bgnTypeLocDataIdx, witnessBGNArch_edges_card, hV]⟩

end ConcreteWitness

end Papers.arxiv_2106_05206

end
