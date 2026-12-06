module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leila Taghavi, "Simplified Quantum
   Algorithm for the Oracle Identification Problem", arXiv:2109.03902,
   https://arxiv.org/abs/2109.03902. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03902.Defs

/-!
# Non-Binary Span Program for G-Colored Decision Trees

This module formalizes the Non-Binary Span Program (NBSP) constructed in Section 2 of Leila Taghavi,
*Simplified Quantum Algorithm for the Oracle Identification Problem* (`arXiv:2109.03902v1`,
`OIP-PRA.tex:133-222`), under standard Lean axioms:

* **Input space and vectors** (`TreeInputSpace`, `targetVec`, `edgeWeight`, `edgeInputVec`,
  `inputSet`, `allInputSet`, `availableSet`, `OIP-PRA.tex:138-165, 205`).
* **Positive and negative witnesses** (`targetVec_evalLeaf_eq_sum`, `negWitness`,
  `inner_negWitness_edgeInputVec`, `inner_negWitness_targetVec`,
  `targetVec_mem_span_availableSet_iff`, `OIP-PRA.tex:166-185`).
* **Exact witness-size formulas and bounds** (`wsizePos`, `wsizeNeg`, `wsize`,
  `wsizePos_eq_wsizeNeg`, `wsizePos_le_three_mul_repairedGColorCost`,
  `wsize_le_three_mul`, `OIP-PRA.tex:188-220`).

## Main definitions

* `Papers.arxiv_2109_03902.TreeInputSpace`: Euclidean space `ℂ^{V(T)}` indexed by vertices of `t`.
* `Papers.arxiv_2109_03902.targetVec`: target vector `|t_u⟩ = |r⟩ - |u⟩` for leaf `u`.
* `Papers.arxiv_2109_03902.edgeWeight`: edge weight `W_{red, b} = √(b + 1) - √b` and
  `W_{black, b} = √(b + 1) + √b`.
* `Papers.arxiv_2109_03902.edgeInputVec`: weighted edge difference
  `√(W_{C(v, q), b(v)}) (|v⟩ - |N(v, q)⟩)`.
* `Papers.arxiv_2109_03902.negWitness`: negative witness `|w̄_x⟩ = ∑_{v ∈ P_x} |v⟩`.
* `Papers.arxiv_2109_03902.wsizePos`, `Papers.arxiv_2109_03902.wsizeNeg`,
  `Papers.arxiv_2109_03902.wsize`: positive, negative, and total witness sizes of the NBSP.

## Main results

* `Papers.arxiv_2109_03902.targetVec_mem_span_availableSet_iff`: `|t_u⟩` lies in the span of
  available input vectors `I(x)` if and only if `u = evalLeaf t x`.
* `Papers.arxiv_2109_03902.wsizePos_eq_wsizeNeg`: positive and negative witness sizes coincide
  on every input `x`.
* `Papers.arxiv_2109_03902.wsizePos_le_three_mul_repairedGColorCost`:
  `wsizePos c x ≤ G_x + 3 * literalGColorCost c x ≤ 3 * repairedGColorCost c x`.
-/

public section

namespace Papers.arxiv_2109_03902

open Finset

/-! ### Edge weights (`W_{red, b}` and `W_{black, b}`, `OIP-PRA.tex:205`) -/

/-- Edge weight `W_{col, b}` assigned to an outgoing edge of color `col` at black-edge streak `b`:
`W_{red, b} = √(b + 1) - √b` and `W_{black, b} = √(b + 1) + √b = 1 / W_{red, b}`
(`OIP-PRA.tex:205`). -/
noncomputable def edgeWeight : EdgeColor → ℕ → ℝ
  | .red, b => Real.sqrt ((b : ℝ) + 1) - Real.sqrt b
  | .black, b => Real.sqrt ((b : ℝ) + 1) + Real.sqrt b

theorem edgeWeight_red_mul_black (b : ℕ) :
    edgeWeight .red b * edgeWeight .black b = 1 := by
  simp only [edgeWeight]
  have h : (Real.sqrt ((b : ℝ) + 1) - Real.sqrt b) * (Real.sqrt ((b : ℝ) + 1) + Real.sqrt b) =
      Real.sqrt ((b : ℝ) + 1) ^ 2 - Real.sqrt b ^ 2 := by ring
  rw [h, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg b)]
  ring

theorem edgeWeight_pos (col : EdgeColor) (b : ℕ) : 0 < edgeWeight col b := by
  cases col
  · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg b)
  · simp only [edgeWeight, sub_pos]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg b) (by linarith)

theorem inv_edgeWeight_red (b : ℕ) : (edgeWeight .red b)⁻¹ = edgeWeight .black b :=
  inv_eq_of_mul_eq_one_right (edgeWeight_red_mul_black b)

theorem inv_edgeWeight_black (b : ℕ) : (edgeWeight .black b)⁻¹ = edgeWeight .red b :=
  inv_eq_of_mul_eq_one_left (edgeWeight_red_mul_black b)

/-- Opposite outgoing edges at an internal vertex have reciprocal edge weights. -/
theorem edgeWeight_color_not {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (v : InternalVertex t) (q : Bool) (b : ℕ) :
    edgeWeight (c.color v (!q)) b = (edgeWeight (c.color v q) b)⁻¹ := by
  rw [c.color_not]
  cases c.color v q
  · exact (inv_edgeWeight_black b).symm
  · exact (inv_edgeWeight_red b).symm

/-! ### NBSP input space, target vectors, and input sets (`OIP-PRA.tex:138-165`) -/

/-- NBSP input space `𝒱 = ℂ^{V(T)}` with orthonormal basis `{|v⟩ | v ∈ V(T)}`
(`OIP-PRA.tex:138-140`). -/
abbrev TreeInputSpace {ι β : Type*} (t : Cslib.DecisionTree ι β) : Type :=
  EuclideanSpace ℂ (Vertex t)

/-- Target vector `|t_u⟩ = |r⟩ - |u⟩ ∈ 𝒱` associated to leaf `u` (`OIP-PRA.tex:144`). -/
noncomputable def targetVec {ι β : Type*} {t : Cslib.DecisionTree ι β} (u : LeafVertex t) :
    TreeInputSpace t :=
  Cslib.Quantum.ket (rootVertex t) - Cslib.Quantum.ket u.toVertex

/-- Weighted edge vector `√(W_{C(v, q), b(v)}) (|v⟩ - |N(v, q)⟩) ∈ 𝒱` (`OIP-PRA.tex:150, 197`). -/
noncomputable def edgeInputVec {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (v : InternalVertex t) (q : Bool) : TreeInputSpace t :=
  ((Real.sqrt (edgeWeight (c.color v q) (blackStreak c v.toVertex)) : ℝ) : ℂ) •
    (Cslib.Quantum.ket v.toVertex - Cslib.Quantum.ket (child v q))

/-- Input vector subset `I_{j, q} ⊆ 𝒱` for query index `j` and answer `q` (`OIP-PRA.tex:150`). -/
def inputSet {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t) (j : ι) (q : Bool) :
    Set (TreeInputSpace t) :=
  { ψ | ∃ v : InternalVertex t, queryIndex v = j ∧ ψ = edgeInputVec c v q }

/-- Union `I = ⋃_{j, q} I_{j, q}` of all input vectors of the NBSP (`OIP-PRA.tex:160`). -/
def allInputSet {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t) :
    Set (TreeInputSpace t) :=
  ⋃ (j : ι) (q : Bool), inputSet c j q

/-- Set `I(x) = ⋃_j I_{j, x_j}` of input vectors available on input `x` (`OIP-PRA.tex:164`). -/
def availableSet {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t) (x : ι → Bool) :
    Set (TreeInputSpace t) :=
  ⋃ j : ι, inputSet c j (x j)

theorem edgeInputVec_mem_availableSet {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) (v : InternalVertex t) :
    edgeInputVec c v (x (queryIndex v)) ∈ availableSet c x :=
  Set.mem_iUnion.mpr ⟨queryIndex v, v, rfl, rfl⟩

theorem mem_availableSet_iff {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) (ψ : TreeInputSpace t) :
    ψ ∈ availableSet c x ↔ ∃ v : InternalVertex t, ψ = edgeInputVec c v (x (queryIndex v)) := by
  simp only [availableSet, inputSet, Set.mem_iUnion]
  exact ⟨fun ⟨_, v, hj, hψ⟩ ↦ ⟨v, hj ▸ hψ⟩, fun ⟨v, hψ⟩ ↦ ⟨queryIndex v, v, rfl, hψ⟩⟩

/-! ### Positive and negative witnesses (`OIP-PRA.tex:174-185`) -/

/-- Positive witness expansion (`OIP-PRA.tex:176`, Eq. `eq:positive-w-vector`):
`|t_{f̃(x)}⟩` is an explicit linear combination of available vectors along `P_x`. -/
theorem targetVec_evalLeaf_eq_sum {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) :
    targetVec (evalLeaf t x) =
      ∑ v : InternalVertex t with onPath t x v.toVertex = true,
        (((Real.sqrt (edgeWeight (c.color v (x (queryIndex v)))
          (blackStreak c v.toVertex)))⁻¹ : ℝ) : ℂ) • edgeInputVec c v (x (queryIndex v)) := by
  have hterm : ∀ v : InternalVertex t,
      (((Real.sqrt (edgeWeight (c.color v (x (queryIndex v)))
        (blackStreak c v.toVertex)))⁻¹ : ℝ) : ℂ) • edgeInputVec c v (x (queryIndex v)) =
        Cslib.Quantum.ket v.toVertex - Cslib.Quantum.ket (child v (x (queryIndex v))) := by
    intro v
    have hpos := Real.sqrt_pos.mpr (edgeWeight_pos (c.color v (x (queryIndex v)))
      (blackStreak c v.toVertex))
    rw [edgeInputVec, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne',
      Complex.ofReal_one, one_smul]
  simp_rw [hterm]
  exact (sum_onPath_sub_child t x (fun w ↦ Cslib.Quantum.ket w)).symm

/-- The true target vector `|t_{f̃(x)}⟩` lies in `span(I(x))` (`OIP-PRA.tex:178`). -/
theorem targetVec_evalLeaf_mem_span_availableSet {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) :
    targetVec (evalLeaf t x) ∈ Submodule.span ℂ (availableSet c x) := by
  rw [targetVec_evalLeaf_eq_sum c x]
  refine Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (edgeInputVec_mem_availableSet c x v)

/-- Negative witness vector `|w̄_x⟩ = ∑_{v ∈ P_x} |v⟩ ∈ 𝒱` (`OIP-PRA.tex:181`). -/
noncomputable def negWitness {ι β : Type*} (t : Cslib.DecisionTree ι β) (x : ι → Bool) :
    TreeInputSpace t :=
  WithLp.toLp 2 fun w ↦ if onPath t x w then 1 else 0

@[simp] theorem negWitness_apply {ι β : Type*} (t : Cslib.DecisionTree ι β) (x : ι → Bool)
    (w : Vertex t) :
    (negWitness t x).ofLp w = if onPath t x w then 1 else 0 := by
  rfl

/-- `negWitness t x` equals `∑_{v ∈ P_x} |v⟩` (`OIP-PRA.tex:181`). -/
theorem negWitness_eq_sum_ket {ι β : Type*} (t : Cslib.DecisionTree ι β) (x : ι → Bool) :
    negWitness t x = ∑ w : Vertex t with onPath t x w = true, Cslib.Quantum.ket w := by
  ext v
  simp only [negWitness_apply, WithLp.ofLp_sum, Finset.sum_apply, Cslib.Quantum.ket_apply,
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem inner_ket_right {α : Type*} [Fintype α] [DecidableEq α]
    (φ : EuclideanSpace ℂ α) (a : α) :
    inner ℂ φ (Cslib.Quantum.ket a) = star (φ.ofLp a) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Cslib.Quantum.ket_apply]

/-- Overlap of `|w̄_x⟩` with every edge input vector (`OIP-PRA.tex:183, 199-201`):
zero on all available edges (`q = x_{J(v)}`) and on off-path vertices (`v ∉ P_x`), and equal to
`√(W_{C(v, q), b(v)})` when `(v, q)` leaves `P_x`. -/
theorem inner_negWitness_edgeInputVec {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) (v : InternalVertex t) (q : Bool) :
    inner ℂ (negWitness t x) (edgeInputVec c v q) =
      if onPath t x v.toVertex && (q != x (queryIndex v)) then
        ((Real.sqrt (edgeWeight (c.color v q) (blackStreak c v.toVertex)) : ℝ) : ℂ)
      else 0 := by
  rw [show edgeInputVec c v q =
      ((Real.sqrt (edgeWeight (c.color v q) (blackStreak c v.toVertex)) : ℝ) : ℂ) •
        (Cslib.Quantum.ket v.toVertex - Cslib.Quantum.ket (child v q)) from rfl,
    inner_smul_right, inner_sub_right, inner_ket_right, inner_ket_right]
  simp only [negWitness_apply, onPath_child]
  cases onPath t x v.toVertex <;> cases q <;> cases x (queryIndex v) <;> simp

/-- `|w̄_x⟩` is orthogonal to every available vector in `I(x)` (`OIP-PRA.tex:183`). -/
theorem inner_negWitness_eq_zero_of_mem_availableSet {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) {ψ : TreeInputSpace t} (hψ : ψ ∈ availableSet c x) :
    inner ℂ (negWitness t x) ψ = 0 := by
  obtain ⟨v, rfl⟩ := (mem_availableSet_iff c x ψ).mp hψ
  rw [inner_negWitness_edgeInputVec]
  simp

/-- Overlap `⟨w̄_x | t_u⟩`: equals `1` for every leaf `u ≠ f̃(x)`, and `0` for `u = f̃(x)`
(`OIP-PRA.tex:184`). -/
theorem inner_negWitness_targetVec {ι β : Type*} (t : Cslib.DecisionTree ι β) (x : ι → Bool)
    (u : LeafVertex t) :
    inner ℂ (negWitness t x) (targetVec u) = if u = evalLeaf t x then 0 else 1 := by
  rw [targetVec, inner_sub_right, inner_ket_right, inner_ket_right]
  simp only [negWitness_apply, onPath_rootVertex, ↓reduceIte, onPath_leafVertex]
  by_cases hu : u = evalLeaf t x <;> simp [hu]

/-- **NBSP evaluation theorem** (`OIP-PRA.tex:166, 178-185`): the target vector `|t_u⟩` belongs to
the span of the available vectors `I(x)` if and only if `u = f̃(x)`. -/
theorem targetVec_mem_span_availableSet_iff {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) (u : LeafVertex t) :
    targetVec u ∈ Submodule.span ℂ (availableSet c x) ↔ u = evalLeaf t x := by
  refine ⟨fun hmem ↦ ?_, fun hu ↦ hu ▸ targetVec_evalLeaf_mem_span_availableSet c x⟩
  by_contra hne
  have horth : inner ℂ (negWitness t x) (targetVec u) = 0 := by
    refine Submodule.span_induction (fun y hy ↦ inner_negWitness_eq_zero_of_mem_availableSet c x hy)
      (inner_zero_right _) (fun y z _ _ hy hz ↦ by rw [inner_add_right, hy, hz, add_zero])
      (fun a y _ hy ↦ by rw [inner_smul_right, hy, mul_zero]) hmem
  rw [inner_negWitness_targetVec] at horth
  simp only [hne, ↓reduceIte] at horth
  exact one_ne_zero horth

/-! ### Positive, negative, and total witness sizes (`OIP-PRA.tex:188-220`) -/

/-- Positive witness complexity `wsize⁺(x)` (`OIP-PRA.tex:189-192`): squared `ℓ₂`-norm of the
expansion coefficients in `targetVec_evalLeaf_eq_sum`. -/
noncomputable def wsizePos {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : ℝ :=
  ∑ v : InternalVertex t with onPath t x v.toVertex = true,
    (edgeWeight (c.color v (x (queryIndex v))) (blackStreak c v.toVertex))⁻¹

theorem wsizePos_eq_sum_onPath {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) :
    wsizePos c x =
      ∑ v : InternalVertex t with onPath t x v.toVertex = true,
        (edgeWeight (c.color v (x (queryIndex v))) (blackStreak c v.toVertex))⁻¹ := by rfl

/-- Negative witness complexity `wsize⁻(x)` (`OIP-PRA.tex:194-203`): sum of squared inner products
of `|w̄_x⟩` with all edge input vectors `(v, q)` of the NBSP. -/
noncomputable def wsizeNeg {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : ℝ :=
  ∑ v : InternalVertex t, ∑ q : Bool, ‖inner ℂ (negWitness t x) (edgeInputVec c v q)‖ ^ 2

theorem wsizePos_nonneg {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : 0 ≤ wsizePos c x :=
  Finset.sum_nonneg fun v _ ↦ inv_nonneg.mpr (edgeWeight_pos (c.color v (x (queryIndex v))) _).le

theorem wsizeNeg_nonneg {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : 0 ≤ wsizeNeg c x :=
  Finset.sum_nonneg fun v _ ↦
    Finset.sum_nonneg fun q _ ↦ sq_nonneg ‖inner ℂ (negWitness t x) (edgeInputVec c v q)‖

/-- Exact formula for `wsize⁻(x)`: sum of `W_{C(v, ¬x_{J(v)}), b(v)}` over `v ∈ P_x`
(`OIP-PRA.tex:199-203`). -/
theorem wsizeNeg_eq_sum_onPath {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) :
    wsizeNeg c x =
      ∑ v : InternalVertex t with onPath t x v.toVertex = true,
        edgeWeight (c.color v (!x (queryIndex v))) (blackStreak c v.toVertex) := by
  rw [wsizeNeg, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [inner_negWitness_edgeInputVec c x]
  cases hp : onPath t x v.toVertex
  · simp
  · cases hx : x (queryIndex v) <;>
      simp [Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (edgeWeight_pos _ _).le]

/-- `wsize⁺(x) = wsize⁻(x)` for every input `x` (`OIP-PRA.tex:191, 202, 205`). -/
theorem wsizePos_eq_wsizeNeg {ι β : Type*} {t : Cslib.DecisionTree ι β} (c : GColoring t)
    (x : ι → Bool) : wsizePos c x = wsizeNeg c x := by
  rw [wsizePos, wsizeNeg_eq_sum_onPath]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [edgeWeight_color_not]

/-- Recursive accumulator evaluation of `∑ (edgeWeight ...)⁻¹` along a color sequence starting at
black-edge streak `acc`. -/
private noncomputable def colorsWitnessSum : ℕ → List EdgeColor → ℝ
  | _, [] => 0
  | acc, .black :: cs => (Real.sqrt ((acc : ℝ) + 1) - Real.sqrt acc) + colorsWitnessSum (acc + 1) cs
  | acc, .red :: cs => (Real.sqrt ((acc : ℝ) + 1) + Real.sqrt acc) + colorsWitnessSum 0 cs

private theorem sum_inv_edgeWeight_aux {ι β : Type*} (t : Cslib.DecisionTree ι β)
    (c : GColoring t) (x : ι → Bool) (acc : ℕ) :
    (∑ v : InternalVertex t with onPath t x v.toVertex = true,
      (edgeWeight (c.color v (x (queryIndex v))) (blackStreakAux c acc v.toVertex))⁻¹) =
      colorsWitnessSum acc (pathColors c x) := by
  induction t generalizing acc with
  | leaf b =>
    rw [Finset.sum_filter]
    have hempty : InternalVertex (ι := ι) (.leaf b) ≃ Empty := Equiv.refl Empty
    rw [Fintype.sum_equiv hempty _ (fun _ ↦ (0 : ℝ)) (fun v ↦ v.elim)]
    simp [colorsWitnessSum]
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [Finset.sum_filter]
    let term (v : InternalVertex (.node i t₀ t₁)) : ℝ :=
      if onPath (.node i t₀ t₁) x v.toVertex = true then
        (edgeWeight (c.color v (x (queryIndex v)))
          (blackStreakAux c acc v.toVertex))⁻¹
      else 0
    change (∑ v, term v) = _
    rw [Fintype.sum_equiv (internalVertexNodeEquiv i t₀ t₁) term
      (fun a ↦ term ((internalVertexNodeEquiv i t₀ t₁).symm a)) (fun _ ↦ rfl)]
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have hnone : term ((internalVertexNodeEquiv i t₀ t₁).symm none) =
        (edgeWeight (c.color none (x i)) acc)⁻¹ := rfl
    have hinl (v₀ : InternalVertex t₀) :
        term ((internalVertexNodeEquiv i t₀ t₁).symm (some (.inl v₀))) =
          if (!x i) && onPath t₀ x v₀.toVertex then
            (edgeWeight (c.left.color v₀ (x (queryIndex v₀)))
              (blackStreakAux c.left
                (match c.color none false with | .black => acc + 1 | .red => 0)
                v₀.toVertex))⁻¹
          else 0 := rfl
    have hinr (v₁ : InternalVertex t₁) :
        term ((internalVertexNodeEquiv i t₀ t₁).symm (some (.inr v₁))) =
          if x i && onPath t₁ x v₁.toVertex then
            (edgeWeight (c.right.color v₁ (x (queryIndex v₁)))
              (blackStreakAux c.right
                (match c.color none true with | .black => acc + 1 | .red => 0)
                v₁.toVertex))⁻¹
          else 0 := rfl
    simp only [hnone, hinl, hinr, pathColors_node]
    cases hx : x i
    · have h₀ := ih₀ c.left (match c.color none false with | .black => acc + 1 | .red => 0)
      rw [Finset.sum_filter] at h₀
      simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Finset.sum_const_zero, add_zero, h₀]
      cases c.color none false
      · rw [inv_edgeWeight_black]; simp [edgeWeight, colorsWitnessSum]
      · rw [inv_edgeWeight_red]; simp [edgeWeight, colorsWitnessSum]
    · have h₁ := ih₁ c.right (match c.color none true with | .black => acc + 1 | .red => 0)
      rw [Finset.sum_filter] at h₁
      simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte, Finset.sum_const_zero, zero_add, h₁]
      cases c.color none true
      · rw [inv_edgeWeight_black]; simp [edgeWeight, colorsWitnessSum]
      · rw [inv_edgeWeight_red]; simp [edgeWeight, colorsWitnessSum]

/-- Closed-form segment evaluation of `colorsWitnessSum` on a black-run list `rs`. -/
private noncomputable def runsWitnessFormula : ℕ → List ℕ → ℝ
  | _, [] => 0
  | acc, [T] => Real.sqrt ((acc : ℝ) + T) - Real.sqrt acc
  | acc, T :: T' :: rest =>
      (Real.sqrt ((acc : ℝ) + T + 1) + 2 * Real.sqrt ((acc : ℝ) + T) - Real.sqrt acc) +
        runsWitnessFormula 0 (T' :: rest)

private theorem colorsWitnessSum_eq_runsWitnessFormula (cs : List EdgeColor) (acc : ℕ) :
    colorsWitnessSum acc cs = runsWitnessFormula acc (colorsToBlackRuns cs) := by
  induction cs generalizing acc with
  | nil =>
    simp [colorsWitnessSum, runsWitnessFormula]
  | cons col cs ih =>
    cases col
    · simp only [colorsWitnessSum, ih (acc + 1), colorsToBlackRuns_cons_black]
      rcases h : colorsToBlackRuns cs with _ | ⟨T, _ | ⟨T', rest⟩⟩
      · exact absurd h (colorsToBlackRuns_ne_nil cs)
      · simp only [runsWitnessFormula]
        have ha : ((acc + 1 : ℕ) : ℝ) + T = (acc : ℝ) + ((T + 1 : ℕ) : ℝ) := by push_cast; ring
        have hb : ((acc + 1 : ℕ) : ℝ) = (acc : ℝ) + 1 := by push_cast; ring
        rw [ha, hb]
        ring
      · simp only [runsWitnessFormula]
        have ha : ((acc + 1 : ℕ) : ℝ) + T = (acc : ℝ) + ((T + 1 : ℕ) : ℝ) := by push_cast; ring
        have ha1 : ((acc + 1 : ℕ) : ℝ) + T + 1 = (acc : ℝ) + ((T + 1 : ℕ) : ℝ) + 1 := by
          push_cast; ring
        have hb : ((acc + 1 : ℕ) : ℝ) = (acc : ℝ) + 1 := by push_cast; ring
        rw [ha1, ha, hb]
        ring
    · simp only [colorsWitnessSum, ih 0, colorsToBlackRuns_cons_red]
      rcases h : colorsToBlackRuns cs with _ | ⟨T, _ | ⟨T', rest⟩⟩
      · exact absurd h (colorsToBlackRuns_ne_nil cs)
      · simp only [runsWitnessFormula, Nat.cast_zero, zero_add, add_zero, Real.sqrt_zero, sub_zero]
        ring
      · simp only [runsWitnessFormula, Nat.cast_zero, zero_add, add_zero, Real.sqrt_zero, sub_zero]
        ring

private theorem runsWitnessFormula_zero_le :
    ∀ rs : List ℕ, rs ≠ [] →
      runsWitnessFormula 0 rs ≤
        ((rs.length - 1 : ℕ) : ℝ) + 3 * (rs.map (fun T : ℕ ↦ Real.sqrt T)).sum
  | [], h => absurd rfl h
  | [T], _ => by
    simp only [runsWitnessFormula, Nat.cast_zero, zero_add, Real.sqrt_zero, sub_zero,
      List.length_singleton, Nat.sub_self, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    linarith [Real.sqrt_nonneg T]
  | T :: T' :: rest, _ => by
    have ih := runsWitnessFormula_zero_le (T' :: rest) (List.cons_ne_nil _ _)
    simp only [runsWitnessFormula, Nat.cast_zero, zero_add, Real.sqrt_zero, sub_zero,
      List.length_cons, Nat.add_sub_cancel, List.map_cons, List.sum_cons] at ih ⊢
    have hsqrt : Real.sqrt ((T : ℝ) + 1) ≤ Real.sqrt T + 1 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg T)]
      linarith [Real.sqrt_nonneg T]
    push_cast
    linarith

/-- Upper bound on `wsize⁺(x)` (`OIP-PRA.tex:206-208`, repaired for `T_{g, x} = 0`):
`wsizePos c x ≤ G_x + 3 * ∑_{g=0}^{G_x} √(T_{g, x}) ≤ 3 * repairedGColorCost c x`. -/
theorem wsizePos_le_three_mul_repairedGColorCost {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) :
    wsizePos c x ≤ 3 * repairedGColorCost c x := by
  have heq : wsizePos c x = runsWitnessFormula 0 (blackRuns c x) :=
    (sum_inv_edgeWeight_aux t c x 0).trans (colorsWitnessSum_eq_runsWitnessFormula _ 0)
  have hle := runsWitnessFormula_zero_le (blackRuns c x) (colorsToBlackRuns_ne_nil _)
  rw [length_blackRuns, Nat.add_sub_cancel, ← literalGColorCost_eq_sum_map_blackRuns] at hle
  rw [heq]
  exact hle.trans (add_three_mul_literalGColorCost_le c x)

/-- `wsize⁻(x) ≤ 3 * repairedGColorCost c x`. -/
theorem wsizeNeg_le_three_mul_repairedGColorCost {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (x : ι → Bool) :
    wsizeNeg c x ≤ 3 * repairedGColorCost c x := by
  rw [← wsizePos_eq_wsizeNeg]
  exact wsizePos_le_three_mul_repairedGColorCost c x

/-- Total NBSP witness complexity `wsize = √(sup_{x ∈ D} wsize⁺(x) · sup_{x ∈ D} wsize⁻(x))`
(`OIP-PRA.tex:219`, Eq. `eq:wsize-pwwb`). -/
noncomputable def wsize {n : ℕ} {β : Type*} {t : Cslib.DecisionTree (Fin n) β}
    (c : GColoring t) (D : Set (Cslib.BitString n)) : ℝ :=
  Real.sqrt ((⨆ x : D, wsizePos c x.1) * (⨆ x : D, wsizeNeg c x.1))

/-- Upper bound on the NBSP witness size `wsize` (`OIP-PRA.tex:219`): for any upper bound `B ≥ 0`
on `repairedGColorCost c x` across `x ∈ D`, `wsize c D ≤ 3 * B`. -/
theorem wsize_le_three_mul {n : ℕ} {β : Type*} {t : Cslib.DecisionTree (Fin n) β}
    (c : GColoring t) (D : Set (Cslib.BitString n)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ D, repairedGColorCost c x ≤ B) :
    wsize c D ≤ 3 * B := by
  rw [wsize]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  by_cases hne : Nonempty D
  · have hpos : ⨆ x : D, wsizePos c x.1 ≤ 3 * B :=
      @ciSup_le ℝ D _ hne _ _ fun x ↦ (wsizePos_le_three_mul_repairedGColorCost c x.1).trans
        (by linarith [hB x.1 x.2])
    have hneg : ⨆ x : D, wsizeNeg c x.1 ≤ 3 * B :=
      @ciSup_le ℝ D _ hne _ _ fun x ↦ (wsizeNeg_le_three_mul_repairedGColorCost c x.1).trans
        (by linarith [hB x.1 x.2])
    have hneg0 : 0 ≤ ⨆ x : D, wsizeNeg c x.1 := by
      have : Finite D := Set.toFinite D
      obtain ⟨x₀⟩ := hne
      exact (wsizeNeg_nonneg c x₀.1).trans
        (le_ciSup (f := fun x : D ↦ wsizeNeg c x.1) (Set.finite_range _).bddAbove x₀)
    calc
      (⨆ x : D, wsizePos c x.1) * (⨆ x : D, wsizeNeg c x.1) ≤ (3 * B) * (3 * B) :=
        mul_le_mul hpos hneg hneg0 (by positivity)
      _ = (3 * B) ^ 2 := (sq _).symm
  · have : IsEmpty D := not_nonempty_iff.mp hne
    simp only [Real.iSup_of_isEmpty, mul_zero]
    positivity

end Papers.arxiv_2109_03902
