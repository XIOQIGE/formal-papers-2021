module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dereich, S. Kassing, "On minimal
   representations of shallow ReLU networks", arXiv:2108.05643 (v1),
   https://arxiv.org/abs/2108.05643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.OrientationCone.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shallow ReLU Networks, Orientation Cones, and Effective Tuples

Formalizes the core definitions and realization-function calculus of Section 2 of Dereich and
Kassing (`arXiv:2108.05643v1`) under standard Lean axioms, building on the canonical orientation
cone and normalized ReLU network theory in
`PaperLib.Analysis.Approximation.OrientationCone.Basic`: shallow ReLU network parameter
configurations `\mathcal{W}^{d_0, d_1, 1}`, realization functions `\mathfrak{N}^{\mathbb{W}}`,
representable functions `\mathcal{F}`, orientation cones `\mathcal{O}_+` on
`\mathbb{R}^{d_0} \setminus \{0\}`, non-degenerate configurations, effective tuples
`(\mathfrak{n}, o, \Delta, \sigma, b^2) \in \mathcal{E}_{d_1}`, breaklines `P_j`, active domains
`A_j`, and Fréchet differentiability outside the breaklines.

## Main declarations

- `Papers.arxiv_2108_05643.InputSpace`, `Papers.arxiv_2108_05643.ParamSpace`,
  `Papers.arxiv_2108_05643.paramSpaceMatrixEquiv`: Euclidean input space `\mathbb{R}^{d_0}` and
  parameter space `\mathcal{W}^{d_0, d_1, 1}`.
- `Papers.arxiv_2108_05643.response`, `Papers.arxiv_2108_05643.HasWidthRep`,
  `Papers.arxiv_2108_05643.IsRepresentable`, `Papers.arxiv_2108_05643.representableSet`,
  `Papers.arxiv_2108_05643.IsMinimalWidth`, `Papers.arxiv_2108_05643.IsAffineFunc`.
- `Papers.arxiv_2108_05643.OrientationCone`, `Papers.arxiv_2108_05643.OrientationCone.orient`,
  `Papers.arxiv_2108_05643.OrientationCone.posNormal`,
  `Papers.arxiv_2108_05643.OrientationCone.offsetOf`,
  `Papers.arxiv_2108_05643.standardOrientationCone`.
- `Papers.arxiv_2108_05643.IsNonDegenerate`, `Papers.arxiv_2108_05643.EffectiveTuple`,
  `Papers.arxiv_2108_05643.effectiveTupleOf`, `Papers.arxiv_2108_05643.effectiveResponse`,
  `Papers.arxiv_2108_05643.effectiveTupleResponse`, `Papers.arxiv_2108_05643.stdResponse`,
  `Papers.arxiv_2108_05643.response_eq_effectiveTupleResponse`.
- `Papers.arxiv_2108_05643.breaklineHyperplane`, `Papers.arxiv_2108_05643.activeDomain`,
  `Papers.arxiv_2108_05643.effectiveResponse_eq_indicator_sum`,
  `Papers.arxiv_2108_05643.hasFDerivAt_effectiveResponse_off_breaklines`.

## Source correspondence

- `Parameter_space_arXiv.tex`, Section 2 (lines 299–380):
  - Eq. `` (line 316): `response`, `IsRepresentable`, `representableSet`.
  - Orientation cone `\mathcal{O}_+` and `\mathrm{orient}` (lines 323–324): `OrientationCone`,
    `OrientationCone.orient`, `standardOrientationCone`.
  - Non-degenerate networks and effective tuples `\mathcal{E}_{d_1}` (lines 325–340):
    `IsNonDegenerate`, `EffectiveTuple`, `effectiveTupleOf`, `response_eq_effectiveTupleResponse`.
  - Breaklines `P_j`, active domains `A_j`, and derivative outside breaklines (lines 358–380):
    `effectiveResponse`, `stdResponse`, `breaklineHyperplane`, `activeDomain`,
    `effectiveResponse_eq_indicator_sum`, `hasFDerivAt_effectiveResponse_off_breaklines`.

## Formalization Notes

None.
-/

public section

open Function Module Set Topology
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2108_05643

/-! ### Ambient parameter space and realization functions -/

/-- Euclidean space `\mathbb{R}^{d_0}` used as input space for shallow ReLU networks. -/
abbrev InputSpace (d₀ : ℕ) : Type := EuclideanSpace ℝ (Fin d₀)

/-- Parameter space `\mathcal{W}^{d_0, d_1, 1}` of shallow ReLU networks with input dimension `d₀`,
`d₁` hidden neurons, and scalar output, represented as `(W¹, b¹, W², b²)` with incoming weight rows
`W¹ : Fin d₁ → InputSpace d₀`, hidden biases `b¹ : Fin d₁ → ℝ`, outgoing weights `W² : Fin d₁ → ℝ`,
and scalar output bias `b² : ℝ`. -/
abbrev ParamSpace (d₀ d₁ : ℕ) : Type :=
  (Fin d₁ → InputSpace d₀) × (Fin d₁ → ℝ) × (Fin d₁ → ℝ) × ℝ

/-- Equivalence between `ParamSpace d₀ d₁` and the matrix-tuple representation
`Matrix (Fin d₁) (Fin d₀) ℝ × (Fin d₁ → ℝ) × Matrix (Fin 1) (Fin d₁) ℝ × ℝ` of
`\mathcal{W}^{d_0, d_1, 1}`. -/
def paramSpaceMatrixEquiv (d₀ d₁ : ℕ) :
    ParamSpace d₀ d₁ ≃
      Matrix (Fin d₁) (Fin d₀) ℝ × (Fin d₁ → ℝ) × Matrix (Fin 1) (Fin d₁) ℝ × ℝ where
  toFun W :=
    (Matrix.of fun j i ↦ (W.1 j).ofLp i, W.2.1, Matrix.of fun _ j ↦ W.2.2.1 j, W.2.2.2)
  invFun M :=
    (fun j ↦ WithLp.toLp 2 (fun i ↦ M.1 j i), M.2.1, fun j ↦ M.2.2.1 0 j, M.2.2.2)
  left_inv W := by
    rcases W with ⟨W1, b1, W2, b2⟩
    simp only [Matrix.of_apply, WithLp.toLp_ofLp]
  right_inv M := by
    rcases M with ⟨W1, b1, W2, b2⟩
    refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl))
    · ext j i; rfl
    · ext r j; rw [Fin.eq_zero r]; rfl

/-- Dimension of the ambient parameter space `\mathcal{W}^{d_0, d_1, 1}` over `ℝ`. -/
lemma finrank_paramSpace (d₀ d₁ : ℕ) :
    Module.finrank ℝ (ParamSpace d₀ d₁) = d₁ * d₀ + d₁ + d₁ + 1 := by
  simp only [ParamSpace, InputSpace, Module.finrank_prod, Module.finrank_pi_fintype,
    finrank_euclideanSpace_fin, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  ring

/-- Realization (response) function `\mathfrak{N}^{\mathbb{W}} : \mathbb{R}^{d_0} \to \mathbb{R}`
of a shallow ReLU network `\mathbb{W} = (W^1, b^1, W^2, b^2) \in \mathcal{W}^{d_0, d_1, 1}`,
defined by `b^2 + ∑_j w_j^2 \max(w_j^1 \cdot x + b_j^1, 0)`. -/
noncomputable def response {d₀ d₁ : ℕ} (W : ParamSpace d₀ d₁) (x : InputSpace d₀) : ℝ :=
  W.2.2.2 + ∑ j : Fin d₁, W.2.2.1 j * Real.relu (⟪W.1 j, x⟫_ℝ + W.2.1 j)

theorem response_def {d₀ d₁ : ℕ} (W : ParamSpace d₀ d₁) :
    response W = fun x ↦ W.2.2.2 + ∑ j : Fin d₁, W.2.2.1 j * Real.relu (⟪W.1 j, x⟫_ℝ + W.2.1 j) :=
  by rfl

@[simp]
theorem response_apply {d₀ d₁ : ℕ} (W : ParamSpace d₀ d₁) (x : InputSpace d₀) :
    response W x =
      W.2.2.2 + ∑ j : Fin d₁, W.2.2.1 j * Real.relu (⟪W.1 j, x⟫_ℝ + W.2.1 j) :=
  by rfl

/-- Compatibility of `response` with `Real.reluRidgeNet` from `PaperLib`. -/
theorem response_eq_reluRidgeNet {d₀ d₁ : ℕ} (W : ParamSpace d₀ d₁) (x : InputSpace d₀) :
    response W x = Real.reluRidgeNet W.2.2.1 W.1 W.2.1 W.2.2.2 x := by
  rw [response_apply, Real.reluRidgeNet_def]

/-- Every shallow ReLU realization function is continuous on `\mathbb{R}^{d_0}`. -/
theorem continuous_response {d₀ d₁ : ℕ} (W : ParamSpace d₀ d₁) :
    Continuous (response W) := by
  have hEq : response W = Real.reluRidgeNet W.2.2.1 W.1 W.2.1 W.2.2.2 :=
    funext (response_eq_reluRidgeNet W)
  rw [hEq]
  exact Real.continuous_reluRidgeNet W.2.2.1 W.1 W.2.1 W.2.2.2

/-- Coordinate expansion of `\mathfrak{N}^{\mathbb{W}}(x)` matching Eq. ``. -/
theorem response_eq_coord_sum {d₀ d₁ : ℕ} (W : ParamSpace d₀ d₁) (x : InputSpace d₀) :
    response W x =
      W.2.2.2 +
        ∑ j : Fin d₁, W.2.2.1 j * max (∑ i : Fin d₀, (W.1 j).ofLp i * x.ofLp i + W.2.1 j) 0 := by
  rw [response_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.relu_def, max_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  congr 3
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- A function `f : \mathbb{R}^{d_0} \to \mathbb{R}` is representable by a shallow ReLU network
of width `d₁` if `f = \mathfrak{N}^{\mathbb{W}}` for some
`\mathbb{W} \in \mathcal{W}^{d_0, d_1, 1}`. -/
def HasWidthRep {d₀ : ℕ} (d₁ : ℕ) (f : InputSpace d₀ → ℝ) : Prop :=
  ∃ W : ParamSpace d₀ d₁, response W = f

@[simp]
theorem hasWidthRep_iff {d₀ d₁ : ℕ} {f : InputSpace d₀ → ℝ} :
    HasWidthRep d₁ f ↔ ∃ W : ParamSpace d₀ d₁, response W = f :=
  by rfl

/-- A function `f : \mathbb{R}^{d_0} \to \mathbb{R}` is representable (`f \in \mathcal{F}`) if it
is the realization function of a shallow ReLU network for some hidden width `d₁ : ℕ`. -/
def IsRepresentable {d₀ : ℕ} (f : InputSpace d₀ → ℝ) : Prop :=
  ∃ d₁ : ℕ, HasWidthRep d₁ f

@[simp]
theorem isRepresentable_iff {d₀ : ℕ} {f : InputSpace d₀ → ℝ} :
    IsRepresentable f ↔ ∃ (d₁ : ℕ) (W : ParamSpace d₀ d₁), response W = f :=
  by rfl

/-- The set `\mathcal{F} = \bigcup_{d_1 \in \mathbb{N}} \{\mathfrak{N}^{\mathbb{W}} :
\mathbb{W} \in \mathcal{W}^{d_0, d_1, 1}\}` of shallow-ReLU representable functions on
`\mathbb{R}^{d_0}`. -/
def representableSet (d₀ : ℕ) : Set (InputSpace d₀ → ℝ) :=
  ⋃ d₁ : ℕ, {f | HasWidthRep d₁ f}

@[simp]
theorem mem_representableSet_iff {d₀ : ℕ} {f : InputSpace d₀ → ℝ} :
    f ∈ representableSet d₀ ↔ IsRepresentable f := by
  simp [representableSet, IsRepresentable]

/-- `d₁` is the minimal hidden width representing `f` if `f` admits a representation with `d₁`
neurons and admits no representation with strictly fewer than `d₁` neurons. -/
def IsMinimalWidth {d₀ : ℕ} (d₁ : ℕ) (f : InputSpace d₀ → ℝ) : Prop :=
  HasWidthRep d₁ f ∧ ∀ m < d₁, ¬ HasWidthRep m f

@[simp]
theorem isMinimalWidth_iff {d₀ d₁ : ℕ} {f : InputSpace d₀ → ℝ} :
    IsMinimalWidth d₁ f ↔ HasWidthRep d₁ f ∧ ∀ m < d₁, ¬ HasWidthRep m f :=
  by rfl

/-- A function `f : \mathbb{R}^{d_0} \to \mathbb{R}` is affine if `f(x) = a \cdot x + b` for some
`a \in \mathbb{R}^{d_0}` and `b \in \mathbb{R}`. -/
def IsAffineFunc {d₀ : ℕ} (f : InputSpace d₀ → ℝ) : Prop :=
  ∃ (a : InputSpace d₀) (b : ℝ), ∀ x : InputSpace d₀, f x = ⟪a, x⟫_ℝ + b

@[simp]
theorem isAffineFunc_iff {d₀ : ℕ} {f : InputSpace d₀ → ℝ} :
    IsAffineFunc f ↔ ∃ (a : InputSpace d₀) (b : ℝ), ∀ x : InputSpace d₀, f x = ⟪a, x⟫_ℝ + b :=
  by rfl

/-! ### Orientation cones on `\mathbb{R}^{d_0} \setminus \{0\}` -/

/-- An orientation cone `\mathcal{O}_+ \subset \mathbb{R}^{d_0} \setminus \{0\}` as in Section 2,
reusing `OrientationCone.Cone d₀`. -/
abbrev OrientationCone (d₀ : ℕ) : Type :=
  _root_.OrientationCone.Cone d₀

namespace OrientationCone

variable {d₀ : ℕ} (O : OrientationCone d₀)

/-- The negatively oriented cone `\mathcal{O}_- = -\mathcal{O}_+`. -/
abbrev negSet : Set (InputSpace d₀) :=
  _root_.OrientationCone.Cone.negSet O

theorem mem_negSet_iff {x : InputSpace d₀} : x ∈ O.negSet ↔ -x ∈ O.posSet :=
  _root_.OrientationCone.Cone.mem_negSet_iff O

/-- `\mathcal{O}_+` and `\mathcal{O}_-` are disjoint. -/
theorem disjoint_posSet_negSet : Disjoint O.posSet O.negSet :=
  _root_.OrientationCone.Cone.disjoint_posSet_negSet O

/-- `\mathcal{O}_+ \cup \mathcal{O}_- = \mathbb{R}^{d_0} \setminus \{0\}`. -/
theorem union_posSet_negSet : O.posSet ∪ O.negSet = {0}ᶜ :=
  _root_.OrientationCone.Cone.union_posSet_negSet O

theorem mem_unitSphere_iff {x : InputSpace d₀} :
    x ∈ O.unitSphere ↔ x ∈ O.posSet ∧ ‖x‖ = 1 :=
  _root_.OrientationCone.Cone.mem_unitSphere_iff O

/-- Every positively oriented vector is nonzero. -/
theorem ne_zero_of_mem_posSet {x : InputSpace d₀} (hx : x ∈ O.posSet) : x ≠ 0 :=
  _root_.OrientationCone.Cone.ne_zero_of_mem_posSet O hx

/-- Every vector in `\mathcal{O}_+^1` lies in `\mathcal{O}_+`. -/
theorem mem_posSet_of_mem_unitSphere {x : InputSpace d₀} (hx : x ∈ O.unitSphere) :
    x ∈ O.posSet :=
  _root_.OrientationCone.Cone.mem_posSet_of_mem_unitSphere O hx

/-- Every vector in `\mathcal{O}_+^1` has norm `1`. -/
theorem norm_eq_one_of_mem_unitSphere {x : InputSpace d₀} (hx : x ∈ O.unitSphere) :
    ‖x‖ = 1 :=
  _root_.OrientationCone.Cone.norm_eq_one_of_mem_unitSphere O hx

/-- Every vector in `\mathcal{O}_+^1` is nonzero. -/
theorem ne_zero_of_mem_unitSphere {x : InputSpace d₀} (hx : x ∈ O.unitSphere) : x ≠ 0 :=
  _root_.OrientationCone.Cone.ne_zero_of_mem_unitSphere O hx

/-- Two distinct unit vectors in `\mathcal{O}_+^1` are linearly independent over `ℝ`. -/
theorem linearIndependent_pair_of_mem_unitSphere {u v : InputSpace d₀}
    (hu : u ∈ O.unitSphere) (hv : v ∈ O.unitSphere) (huv : u ≠ v) :
    LinearIndependent ℝ ![u, v] :=
  _root_.OrientationCone.Cone.linearIndependent_pair_of_mem_unitSphere O hu hv huv

/-- The orientation map `\mathrm{orient} : \mathbb{R}^{d_0} \setminus \{0\} \to \{\pm 1\}`,
extended by `0` at `0`. -/
noncomputable abbrev orient (x : InputSpace d₀) : ℝ :=
  _root_.OrientationCone.Cone.orient O x

/-- `\mathrm{orient}(x) = 1` for `x \in \mathcal{O}_+`. -/
theorem orient_of_mem_posSet {x : InputSpace d₀} (hx : x ∈ O.posSet) : O.orient x = 1 :=
  _root_.OrientationCone.Cone.orient_of_mem_posSet O hx

/-- `\mathrm{orient}(x) = -1` for `x \in \mathcal{O}_-`. -/
theorem orient_of_neg_mem_posSet {x : InputSpace d₀} (hx : -x ∈ O.posSet) : O.orient x = -1 :=
  _root_.OrientationCone.Cone.orient_of_neg_mem_posSet O hx

theorem orient_zero : O.orient 0 = 0 :=
  _root_.OrientationCone.Cone.orient_zero O

/-- For every nonzero vector `x`, `\mathrm{orient}(x) \in \{1, -1\}`. -/
theorem orient_eq_one_or_neg_one {x : InputSpace d₀} (hx : x ≠ 0) :
    O.orient x = 1 ∨ O.orient x = -1 :=
  _root_.OrientationCone.Cone.orient_eq_one_or_neg_one O hx

/-- `|\mathrm{orient}(x)| = 1` for `x \neq 0`. -/
theorem abs_orient_of_ne_zero {x : InputSpace d₀} (hx : x ≠ 0) : |O.orient x| = 1 :=
  _root_.OrientationCone.Cone.abs_orient_of_ne_zero O hx

/-- `\mathrm{orient}(x)^2 = 1` for `x \neq 0`. -/
theorem orient_sq_of_ne_zero {x : InputSpace d₀} (hx : x ≠ 0) : O.orient x * O.orient x = 1 :=
  _root_.OrientationCone.Cone.orient_sq_of_ne_zero O hx

/-- Positive homogeneity of order `0` of `\mathrm{orient}`. -/
theorem orient_smul_pos {c : ℝ} {x : InputSpace d₀} (hc : 0 < c) :
    O.orient (c • x) = O.orient x :=
  _root_.OrientationCone.Cone.orient_smul_pos O hc

/-- Orientation of `(\sigma c) \mathfrak{n}` for `\sigma \in \{\pm 1\}`, `c > 0`, and
`\mathfrak{n} \in \mathcal{O}_+`. -/
theorem orient_smul_sign {σ c : ℝ} {n : InputSpace d₀}
    (hσ : σ = 1 ∨ σ = -1) (hc : 0 < c) (hn : n ∈ O.posSet) :
    O.orient ((σ * c) • n) = σ :=
  _root_.OrientationCone.Cone.orient_smul_sign O hσ hc hn

/-- Positive unit normal `\frac{\mathrm{orient}(w)}{\|w\|} w \in \mathcal{O}_+^1` of a nonzero
vector `w`. -/
noncomputable abbrev posNormal (w : InputSpace d₀) : InputSpace d₀ :=
  _root_.OrientationCone.Cone.posNormal O w

theorem posNormal_def (w : InputSpace d₀) : O.posNormal w = (O.orient w / ‖w‖) • w :=
  _root_.OrientationCone.Cone.posNormal_def O w

/-- For `w \neq 0`, `O.posNormal w` lies in `\mathcal{O}_+^1`. -/
theorem posNormal_mem_unitSphere {w : InputSpace d₀} (hw : w ≠ 0) :
    O.posNormal w ∈ O.unitSphere :=
  _root_.OrientationCone.Cone.posNormal_mem_unitSphere O hw

/-- Reconstructing `w` from its orientation, norm, and positive unit normal. -/
theorem smul_posNormal_eq {w : InputSpace d₀} (hw : w ≠ 0) :
    (O.orient w * ‖w‖) • O.posNormal w = w :=
  _root_.OrientationCone.Cone.smul_posNormal_eq O hw

/-- Offset `-\frac{\mathrm{orient}(w)}{\|w\|} b \in \mathbb{R}` associated with weight `w` and
bias `b`. -/
noncomputable abbrev offsetOf (w : InputSpace d₀) (b : ℝ) : ℝ :=
  _root_.OrientationCone.Cone.offsetOf O w b

theorem offsetOf_def (w : InputSpace d₀) (b : ℝ) : O.offsetOf w b = -(O.orient w / ‖w‖) * b :=
  _root_.OrientationCone.Cone.offsetOf_def O w b

end OrientationCone

/-- Canonical lexicographic orientation cone on `\mathbb{R}^{d_0}`, reusing
`OrientationCone.lexCone d₀`. -/
abbrev standardOrientationCone (d₀ : ℕ) : OrientationCone d₀ :=
  _root_.OrientationCone.lexCone d₀

/-! ### Non-degenerate networks and effective tuples -/

/-- A shallow network `\mathbb{W} = (W^1, b^1, W^2, b^2) \in \mathcal{W}^{d_0, d_1, 1}` is
non-degenerate if `w_j^2 w_j^1 \neq 0` for every neuron `j = 1, \dots, d_1`. -/
abbrev IsNonDegenerate {d₀ d₁ : ℕ} (W : ParamSpace d₀ d₁) : Prop :=
  _root_.OrientationCone.IsNonDegenerateRidgeNet W.2.2.1 W.1

theorem isNonDegenerate_iff {d₀ d₁ : ℕ} {W : ParamSpace d₀ d₁} :
    IsNonDegenerate W ↔ ∀ j : Fin d₁, W.2.2.1 j ≠ 0 ∧ W.1 j ≠ 0 :=
  _root_.OrientationCone.isNonDegenerateRidgeNet_iff

/-- An effective tuple `(\mathfrak{n}, o, \Delta, \sigma, b^2) \in \mathcal{E}_{d_1}` for `d₁`
hidden neurons relative to an orientation cone `O`, reusing
`OrientationCone.OrientedReLUForm O d₁`. -/
abbrev EffectiveTuple {d₀ : ℕ} (O : OrientationCone d₀) (d₁ : ℕ) : Type :=
  _root_.OrientationCone.OrientedReLUForm O d₁

theorem EffectiveTuple.ext {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    {x y : EffectiveTuple O d₁}
    (normals : x.normals = y.normals) (offsets : x.offsets = y.offsets)
    (kinks : x.kinks = y.kinks) (orientations : x.orientations = y.orientations)
    (outBias : x.outBias = y.outBias) : x = y :=
  _root_.OrientationCone.OrientedReLUForm.ext normals offsets kinks orientations outBias

/-- Breakline pair `S = (\mathfrak{n}, o)` of a neuron, represented as a pair in
`\mathbb{R}^{d_0} \times \mathbb{R}`. -/
abbrev Breakline (d₀ : ℕ) : Type :=
  _root_.OrientationCone.Breakline d₀

/-- Breakline `(\mathfrak{n}_j, o_j)` of the `j`-th neuron of an effective tuple `E`. -/
def EffectiveTuple.breakline {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) (j : Fin d₁) : Breakline d₀ :=
  _root_.OrientationCone.OrientedReLUForm.breakline E j

@[simp]
theorem EffectiveTuple.breakline_apply {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) (j : Fin d₁) :
    E.breakline j = (E.normals j, E.offsets j) :=
  _root_.OrientationCone.OrientedReLUForm.breakline_apply E j

/-- Effective tuple `(\mathfrak{n}, o, \Delta, \sigma, b^2) \in \mathcal{E}_{d_1}` extracted from a
non-degenerate shallow network `\mathbb{W} \in \mathcal{W}^{d_0, d_1, 1}` (lines 326–334). -/
noncomputable abbrev effectiveTupleOf {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) (hW : IsNonDegenerate W) : EffectiveTuple O d₁ :=
  _root_.OrientationCone.orientedReLUFormOf O W.2.2.1 W.1 W.2.1 W.2.2.2 hW

theorem effectiveTupleOf_normals {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) (hW : IsNonDegenerate W) (j : Fin d₁) :
    (effectiveTupleOf O W hW).normals j = O.posNormal (W.1 j) :=
  _root_.OrientationCone.orientedReLUFormOf_normals O W.2.2.1 W.1 W.2.1 W.2.2.2 hW j

theorem effectiveTupleOf_offsets {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) (hW : IsNonDegenerate W) (j : Fin d₁) :
    (effectiveTupleOf O W hW).offsets j = O.offsetOf (W.1 j) (W.2.1 j) :=
  _root_.OrientationCone.orientedReLUFormOf_offsets O W.2.2.1 W.1 W.2.1 W.2.2.2 hW j

theorem effectiveTupleOf_kinks {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) (hW : IsNonDegenerate W) (j : Fin d₁) :
    (effectiveTupleOf O W hW).kinks j = ‖W.1 j‖ * W.2.2.1 j :=
  _root_.OrientationCone.orientedReLUFormOf_kinks O W.2.2.1 W.1 W.2.1 W.2.2.2 hW j

theorem effectiveTupleOf_orientations {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) (hW : IsNonDegenerate W) (j : Fin d₁) :
    (effectiveTupleOf O W hW).orientations j = O.orient (W.1 j) :=
  _root_.OrientationCone.orientedReLUFormOf_orientations O W.2.2.1 W.1 W.2.1 W.2.2.2 hW j

theorem effectiveTupleOf_outBias {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) (hW : IsNonDegenerate W) :
    (effectiveTupleOf O W hW).outBias = W.2.2.2 :=
  _root_.OrientationCone.orientedReLUFormOf_outBias O W.2.2.1 W.1 W.2.1 W.2.2.2 hW

/-- Effective response `\mathfrak{N}^{\mathfrak{n}, o, \Delta, \sigma, b^2}(x) = b^2 +
\sum_{j=1}^{d_1} \Delta_j (\sigma_j (\mathfrak{n}_j \cdot x - o_j))_+` (line 360). -/
noncomputable abbrev effectiveResponse {d₀ d₁ : ℕ}
    (nVec : Fin d₁ → InputSpace d₀) (o Δ σ : Fin d₁ → ℝ) (b₂ : ℝ) (x : InputSpace d₀) : ℝ :=
  _root_.OrientationCone.effectiveResponse nVec o Δ σ b₂ x

theorem effectiveResponse_def {d₀ d₁ : ℕ}
    (nVec : Fin d₁ → InputSpace d₀) (o Δ σ : Fin d₁ → ℝ) (b₂ : ℝ) :
    effectiveResponse nVec o Δ σ b₂ =
      fun x ↦ b₂ + ∑ j : Fin d₁, Δ j * Real.relu (σ j * (⟪nVec j, x⟫_ℝ - o j)) :=
  _root_.OrientationCone.effectiveResponse_def nVec o Δ σ b₂

theorem effectiveResponse_apply {d₀ d₁ : ℕ}
    (nVec : Fin d₁ → InputSpace d₀) (o Δ σ : Fin d₁ → ℝ) (b₂ : ℝ) (x : InputSpace d₀) :
    effectiveResponse nVec o Δ σ b₂ x =
      b₂ + ∑ j : Fin d₁, Δ j * Real.relu (σ j * (⟪nVec j, x⟫_ℝ - o j)) :=
  _root_.OrientationCone.effectiveResponse_apply nVec o Δ σ b₂ x

/-- Response function `\mathfrak{N}^{\mathfrak{n}, o, \Delta, \sigma, b^2}` of an effective tuple
`E \in \mathcal{E}_{d_1}`. -/
noncomputable abbrev effectiveTupleResponse {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) (x : InputSpace d₀) : ℝ :=
  _root_.OrientationCone.orientedReLUFormResponse E x

theorem effectiveTupleResponse_def {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) :
    effectiveTupleResponse E =
      effectiveResponse E.normals E.offsets E.kinks E.orientations E.outBias :=
  _root_.OrientationCone.orientedReLUFormResponse_def E

theorem effectiveTupleResponse_apply {d₀ d₁ : ℕ} {O : OrientationCone d₀}
    (E : EffectiveTuple O d₁) (x : InputSpace d₀) :
    effectiveTupleResponse E x =
      effectiveResponse E.normals E.offsets E.kinks E.orientations E.outBias x :=
  _root_.OrientationCone.orientedReLUFormResponse_apply E x

/-- Shorthand `\mathfrak{N}^{\mathfrak{n}, o, \Delta} = \mathfrak{N}^{\mathfrak{n}, o, \Delta,
(1, \dots, 1), 0}` for positively oriented neurons with zero output bias (line 362). -/
noncomputable abbrev stdResponse {d₀ d₁ : ℕ}
    (nVec : Fin d₁ → InputSpace d₀) (o Δ : Fin d₁ → ℝ) (x : InputSpace d₀) : ℝ :=
  _root_.OrientationCone.stdResponse nVec o Δ x

theorem stdResponse_def {d₀ d₁ : ℕ}
    (nVec : Fin d₁ → InputSpace d₀) (o Δ : Fin d₁ → ℝ) :
    stdResponse nVec o Δ = effectiveResponse nVec o Δ (fun _ ↦ 1) 0 :=
  _root_.OrientationCone.stdResponse_def nVec o Δ

theorem stdResponse_apply {d₀ d₁ : ℕ}
    (nVec : Fin d₁ → InputSpace d₀) (o Δ : Fin d₁ → ℝ) (x : InputSpace d₀) :
    stdResponse nVec o Δ x = ∑ j : Fin d₁, Δ j * Real.relu (⟪nVec j, x⟫_ℝ - o j) :=
  _root_.OrientationCone.stdResponse_apply nVec o Δ x

/-- For every non-degenerate network `\mathbb{W}`, its realization function coincides with the
effective response of `effectiveTupleOf O W hW` (lines 337–340). -/
theorem response_eq_effectiveTupleResponse {d₀ d₁ : ℕ} (O : OrientationCone d₀)
    (W : ParamSpace d₀ d₁) (hW : IsNonDegenerate W) (x : InputSpace d₀) :
    response W x = effectiveTupleResponse (effectiveTupleOf O W hW) x := by
  rw [response_eq_reluRidgeNet]
  exact _root_.OrientationCone.reluRidgeNet_eq_orientedReLUFormResponse
    O W.2.2.1 W.1 W.2.1 W.2.2.2 hW x

/-! ### Breaklines, active domains, and derivative of `\mathfrak{N}` outside breaklines -/

/-- The breakline hyperplane `P_j = \{x \in \mathbb{R}^{d_0} : \mathfrak{n}_j \cdot x = o_j\}`
associated with a breakline pair `S = (\mathfrak{n}, o)` (line 365). -/
def breaklineHyperplane {d₀ : ℕ} (S : Breakline d₀) : Set (InputSpace d₀) :=
  _root_.OrientationCone.breaklineHyperplane S

@[simp]
theorem mem_breaklineHyperplane_iff {d₀ : ℕ} {S : Breakline d₀} {x : InputSpace d₀} :
    x ∈ breaklineHyperplane S ↔ ⟪S.1, x⟫_ℝ = S.2 :=
  _root_.OrientationCone.mem_breaklineHyperplane_iff

/-- Active domain `A_j = \{x \in \mathbb{R}^{d_0} : \sigma_j (\mathfrak{n}_j \cdot x - o_j) > 0\}`
of a neuron with normal `nVec`, offset `o`, and orientation `σ` (line 369). -/
def activeDomain {d₀ : ℕ} (nVec : InputSpace d₀) (o σ : ℝ) : Set (InputSpace d₀) :=
  _root_.OrientationCone.activeDomain nVec o σ

@[simp]
theorem mem_activeDomain_iff {d₀ : ℕ} {nVec : InputSpace d₀} {o σ : ℝ} {x : InputSpace d₀} :
    x ∈ activeDomain nVec o σ ↔ 0 < σ * (⟪nVec, x⟫_ℝ - o) :=
  _root_.OrientationCone.mem_activeDomain_iff

/-- Every neuron active domain `A_j` is open in `\mathbb{R}^{d_0}`. -/
theorem isOpen_activeDomain {d₀ : ℕ} (nVec : InputSpace d₀) (o σ : ℝ) :
    IsOpen (activeDomain nVec o σ) :=
  _root_.OrientationCone.isOpen_activeDomain nVec o σ

/-- Indicator-sum formula for `\mathfrak{N}^{\mathfrak{n}, o, \Delta, \sigma, b^2}` (line 374). -/
theorem effectiveResponse_eq_indicator_sum {d₀ d₁ : ℕ}
    (nVec : Fin d₁ → InputSpace d₀) (o Δ σ : Fin d₁ → ℝ) (b₂ : ℝ) (x : InputSpace d₀) :
    effectiveResponse nVec o Δ σ b₂ x =
      b₂ + ∑ j : Fin d₁,
        (activeDomain (nVec j) (o j) (σ j)).indicator
          (fun y ↦ σ j * Δ j * (⟪nVec j, y⟫_ℝ - o j)) x :=
  _root_.OrientationCone.effectiveResponse_eq_indicator_sum nVec o Δ σ b₂ x

/-- Outside the breaklines `\bigcup_j P_j`, the effective response
`\mathfrak{N}^{\mathfrak{n}, o, \Delta, \sigma, b^2}` is Fréchet differentiable at `x` with
differential `\sum_j \mathbf{1}_{A_j}(x) \sigma_j \Delta_j \mathfrak{n}_j` (lines 376–379). -/
theorem hasFDerivAt_effectiveResponse_off_breaklines {d₀ d₁ : ℕ}
    (nVec : Fin d₁ → InputSpace d₀) (o Δ σ : Fin d₁ → ℝ)
    (hσ : ∀ j : Fin d₁, σ j = 1 ∨ σ j = -1) (b₂ : ℝ) {x : InputSpace d₀}
    (hx : ∀ j : Fin d₁, x ∉ breaklineHyperplane (nVec j, o j)) :
    HasFDerivAt (effectiveResponse nVec o Δ σ b₂)
      (∑ j : Fin d₁,
        (activeDomain (nVec j) (o j) (σ j)).indicator
          (fun _ ↦ (σ j * Δ j) • innerSL ℝ (nVec j)) x) x :=
  _root_.OrientationCone.hasFDerivAt_effectiveResponse_off_breaklines nVec o Δ σ hσ b₂ hx

end Papers.arxiv_2108_05643
