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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card

/-!
# Boolean Generative Networks: Wire Geometry, `{NOT, OR}` Circuits, and Constraint Sets

Formalization of the foundational definitions and constraint sets of Section 4.2 ("Experiments with
Boolean generative networks") of Sean Deyo and Veit Elser, *Avoiding Traps in Nonconvex Problems*
(`arXiv:2106.05206v2`), covering two-dimensional isosceles wire-state encodings, layered
`{NOT, OR}` Boolean generative network (BGN) architectures and circuits, 2-input `OR` fan-in
predicates, output-diversity cardinality bounds, and `D`-copy constraint sets `A` and `B`.

## Main declarations

- **Wire states & 2D isosceles geometry**: `Papers.arxiv_2106_05206.WireState`,
  `Papers.arxiv_2106_05206.WireState.flipNeg`,
  `Papers.arxiv_2106_05206.WireState.passesTrue`, `Papers.arxiv_2106_05206.wireStateVec`,
  `Papers.arxiv_2106_05206.wireReflectAxis`,
  `Papers.arxiv_2106_05206.wireReflectAxis_wireStateVec`,
  `Papers.arxiv_2106_05206.dist_wireStateVec_posWire_negWire`,
  `Papers.arxiv_2106_05206.dist_wireStateVec_noWire_midpoint`,
  `Papers.arxiv_2106_05206.dist_wireStateVec_noWire_posWire`,
  `Papers.arxiv_2106_05206.dist_wireStateVec_noWire_negWire`,
  `Papers.arxiv_2106_05206.wireStateVec_injective`,
  `Papers.arxiv_2106_05206.dist_sq_eq_half_sq_add_midpoint_sq`,
  `Papers.arxiv_2106_05206.dist_eq_dist_wireStateVec_of_symmetric`,
  `Papers.arxiv_2106_05206.dist_fin2_eq_wireStateVec_of_symmetric`.
- **Layered BGN architecture & `{NOT, OR}` circuit evaluation**:
  `Papers.arxiv_2106_05206.LayeredBGNArch`, `Papers.arxiv_2106_05206.BGNNode`,
  `Papers.arxiv_2106_05206.LayeredBGNArch.inEdges`,
  `Papers.arxiv_2106_05206.LayeredBGNArch.outEdges`,
  `Papers.arxiv_2106_05206.evalBGNCircuit`, `Papers.arxiv_2106_05206.evalBGNOutput`,
  `Papers.arxiv_2106_05206.IsTwoInputWireAssign`,
  `Papers.arxiv_2106_05206.ncard_range_evalBGNOutput_le`,
  `Papers.arxiv_2106_05206.ncard_range_evalBGNOutput_eq_pow_iff`,
  `Papers.arxiv_2106_05206.ncard_range_evalBGNOutput_lt_of_unused_input`.
- **`D`-copy state space & constraint sets `A`, `B`**:
  `Papers.arxiv_2106_05206.BGNMetricParams`, `Papers.arxiv_2106_05206.BGNCoordIdx`,
  `Papers.arxiv_2106_05206.BGNStateSpace`, `Papers.arxiv_2106_05206.bgnStateMk`,
  `Papers.arxiv_2106_05206.bgnWire`, `Papers.arxiv_2106_05206.bgnEdge`,
  `Papers.arxiv_2106_05206.bgnNode`, `Papers.arxiv_2106_05206.bgnStateSpace_ext`,
  `Papers.arxiv_2106_05206.norm_bgnStateSpace_sq`,
  `Papers.arxiv_2106_05206.inner_bgnStateSpace`,
  `Papers.arxiv_2106_05206.bgnSetA`, `Papers.arxiv_2106_05206.finite_bgnSetA`,
  `Papers.arxiv_2106_05206.isClosed_bgnSetA`, `Papers.arxiv_2106_05206.bgnSetB`,
  `Papers.arxiv_2106_05206.bgnSetB_wire_eq_iff_of_copyInvariant`,
  `Papers.arxiv_2106_05206.sub_mem_bgnSetB`, `Papers.arxiv_2106_05206.convex_bgnSetB`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.05206v2`, lines 316–354):
wire geometry & `` (`WireState`, `wireStateVec`,
`dist_eq_dist_wireStateVec_of_symmetric`); layered `{NOT, OR}` circuit & ``
(`LayeredBGNArch`, `evalBGNCircuit`, `IsTwoInputWireAssign`, `ncard_range_evalBGNOutput_le`);
and `D`-copy constraint sets `A, B` (`bgnSetA`, `bgnSetB`, `convex_bgnSetB`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2106_05206

open Finset Function Metric Set
open scoped RealInnerProductSpace

/-! ### Section 1: Wire States and Two-Dimensional Isosceles Metric Geometry -/

section WireGeometry

/-- Discrete state of a candidate directed edge in a Boolean generative network: absence of a wire
(`noWire`), a non-negating wire (`posWire`), or a negating `NOT` wire (`negWire`). -/
inductive WireState : Type
  /-- The candidate edge is not utilized as a wire in the circuit. -/
  | noWire : WireState
  /-- The candidate edge is utilized as a non-negating wire. -/
  | posWire : WireState
  /-- The candidate edge is utilized as a negating (`NOT`) wire. -/
  | negWire : WireState
  deriving DecidableEq, Repr

/-- Explicit finite enumeration `{noWire, posWire, negWire}` of `WireState`. -/
instance instFintypeWireState : Fintype WireState where
  elems := {.noWire, .posWire, .negWire}
  complete w := by cases w <;> simp

@[simp, grind =]
theorem card_wireState : Fintype.card WireState = 3 := rfl

/-- Negation-swapping involution on `WireState` fixing `noWire` and interchanging `posWire` with
`negWire`. -/
@[expose] def WireState.flipNeg : WireState → WireState
  | .noWire => .noWire
  | .posWire => .negWire
  | .negWire => .posWire

/-- Definitional unfolding of `WireState.flipNeg`. -/
theorem WireState.flipNeg_def (w : WireState) :
    w.flipNeg = match w with
      | .noWire => .noWire
      | .posWire => .negWire
      | .negWire => .posWire := rfl

@[simp, grind =] theorem WireState.flipNeg_noWire : WireState.noWire.flipNeg = .noWire := rfl
@[simp, grind =] theorem WireState.flipNeg_posWire : WireState.posWire.flipNeg = .negWire := rfl
@[simp, grind =] theorem WireState.flipNeg_negWire : WireState.negWire.flipNeg = .posWire := rfl
@[simp, grind =] theorem WireState.flipNeg_flipNeg (w : WireState) :
    w.flipNeg.flipNeg = w := by cases w <;> rfl

/-- Boolean truth value passed by an edge in wire state `w` when its source node carries `inp`:
`noWire` always passes `false`, `posWire` passes `inp`, and `negWire` passes `!inp`. -/
@[expose] def WireState.passesTrue (w : WireState) (inp : Bool) : Bool :=
  match w with | .noWire => false | .posWire => inp | .negWire => !inp

/-- Definitional unfolding of `WireState.passesTrue`. -/
theorem WireState.passesTrue_def (w : WireState) (inp : Bool) :
    w.passesTrue inp = match w with | .noWire => false | .posWire => inp | .negWire => !inp := rfl

@[simp, grind =] theorem WireState.passesTrue_noWire (inp : Bool) :
    WireState.noWire.passesTrue inp = false := rfl
@[simp, grind =] theorem WireState.passesTrue_posWire (inp : Bool) :
    WireState.posWire.passesTrue inp = inp := rfl
@[simp, grind =] theorem WireState.passesTrue_negWire (inp : Bool) :
    WireState.negWire.passesTrue inp = !inp := rfl

/-- Two-dimensional Euclidean isosceles-triangle encoding `(w₁, w₂)` of `WireState` parameterized
by negation scale `σ` and wire-presence scale `ω`: `noWire ↦ (0, 0)`, `posWire ↦ (σ / 2, ω)`, and
`negWire ↦ (-σ / 2, ω)`. -/
@[expose] def wireStateVec (σ ω : ℝ) (w : WireState) : EuclideanSpace ℝ (Fin 2) :=
  match w with | .noWire => !₂[0, 0] | .posWire => !₂[σ / 2, ω] | .negWire => !₂[-σ / 2, ω]

/-- Definitional unfolding of `wireStateVec`. -/
theorem wireStateVec_def (σ ω : ℝ) (w : WireState) :
    wireStateVec σ ω w = match w with
      | .noWire => !₂[0, 0] | .posWire => !₂[σ / 2, ω] | .negWire => !₂[-σ / 2, ω] := rfl

@[simp, grind =] theorem wireStateVec_noWire (σ ω : ℝ) : wireStateVec σ ω .noWire = 0 := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem wireStateVec_apply_zero (σ ω : ℝ) (w : WireState) :
    wireStateVec σ ω w 0 = match w with
      | .noWire => 0 | .posWire => σ / 2 | .negWire => -σ / 2 := by cases w <;> rfl
@[simp, grind =] theorem wireStateVec_apply_one (σ ω : ℝ) (w : WireState) :
    wireStateVec σ ω w 1 = if w = .noWire then 0 else ω := by cases w <;> rfl

/-- Coordinate-normalized `wireStateVec`: dividing `w₁` by `σ ≠ 0` and `w₂` by `ω ≠ 0` recovers the
unit encoding `wireStateVec 1 1 w`. -/
theorem wireStateVec_div_eq_unit {σ ω : ℝ} (hσ : σ ≠ 0) (hω : ω ≠ 0) (w : WireState) :
    !₂[wireStateVec σ ω w 0 / σ, wireStateVec σ ω w 1 / ω] = wireStateVec 1 1 w := by
  ext i
  cases w <;> fin_cases i <;> simp only [wireStateVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.toLp_apply]
  · simp
  · simp
  · field_simp [hσ]
  · exact div_self hω
  · field_simp [hσ]
  · exact div_self hω

/-- Reflection `(w₁, w₂) ↦ (-w₁, w₂)` across the `w₂`-axis in `EuclideanSpace ℝ (Fin 2)` as a
linear isometric equivalence. -/
@[expose] def wireReflectAxis : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[-v 0, v 1]
  map_add' u v := by ext i; fin_cases i; · dsimp; ring
                     · rfl
  map_smul' c v := by ext i; fin_cases i <;> simp [mul_neg]
  invFun v := !₂[-v 0, v 1]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]; simp

/-- Reflection symmetry of `wireStateVec`: reflecting across the `w₂`-axis acts on `wireStateVec`
by `WireState.flipNeg` (fixing `noWire` and interchanging `posWire` and `negWire`). -/
@[simp, grind =] theorem wireReflectAxis_wireStateVec (σ ω : ℝ) (w : WireState) :
    wireReflectAxis (wireStateVec σ ω w) = wireStateVec σ ω w.flipNeg := by
  ext i; cases w <;> fin_cases i <;> simp [wireReflectAxis, wireStateVec] <;> ring

@[simp, grind =] theorem midpoint_wireStateVec_posWire_negWire (σ ω : ℝ) :
    midpoint ℝ (wireStateVec σ ω .posWire) (wireStateVec σ ω .negWire) = !₂[0, ω] := by
  ext i; rw [midpoint_eq_smul_add]; fin_cases i <;> simp [wireStateVec] <;> ring

/-- For `0 ≤ σ`, the Euclidean distance between `posWire` and `negWire` equals `σ` (`σ` controls
the distance between presence and absence of a `NOT` gate). -/
@[simp, grind =]
theorem dist_wireStateVec_posWire_negWire {σ : ℝ} (hσ : 0 ≤ σ) (ω : ℝ) :
    dist (wireStateVec σ ω .posWire) (wireStateVec σ ω .negWire) = σ := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [wireStateVec_apply_zero, wireStateVec_apply_one, reduceCtorEq, ↓reduceIte,
    Real.dist_eq, sub_self, abs_zero]
  rw [show σ / 2 - -σ / 2 = σ by ring, show |σ| ^ 2 + (0 : ℝ) ^ 2 = σ ^ 2 by simp,
    Real.sqrt_sq hσ]

/-- For `0 ≤ ω`, the altitude from `noWire` to the midpoint of `posWire` and `negWire` equals `ω`
(`ω` controls the distance between presence and absence of a wire). -/
@[grind =]
theorem dist_wireStateVec_noWire_midpoint (σ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) :
    dist (wireStateVec σ ω .noWire)
      (midpoint ℝ (wireStateVec σ ω .posWire) (wireStateVec σ ω .negWire)) = ω := by
  rw [midpoint_wireStateVec_posWire_negWire, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [wireStateVec_apply_zero, wireStateVec_apply_one, ↓reduceIte, Real.dist_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero, zero_sub, abs_neg]
  rw [show (0 : ℝ) ^ 2 + |ω| ^ 2 = ω ^ 2 by simp, Real.sqrt_sq hω]

/-- Euclidean leg distance between `noWire` and `posWire` equals `√((σ / 2) ^ 2 + ω ^ 2)`. -/
@[grind =]
theorem dist_wireStateVec_noWire_posWire (σ ω : ℝ) :
    dist (wireStateVec σ ω .noWire) (wireStateVec σ ω .posWire) = √((σ / 2) ^ 2 + ω ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq]

/-- Euclidean leg distance between `noWire` and `negWire` equals `√((σ / 2) ^ 2 + ω ^ 2)`. -/
@[grind =]
theorem dist_wireStateVec_noWire_negWire (σ ω : ℝ) :
    dist (wireStateVec σ ω .noWire) (wireStateVec σ ω .negWire) = √((σ / 2) ^ 2 + ω ^ 2) := by
  have hiso := wireReflectAxis.isometry.dist_eq (wireStateVec σ ω .noWire)
    (wireStateVec σ ω .posWire)
  rw [wireReflectAxis_wireStateVec, wireReflectAxis_wireStateVec, WireState.flipNeg_noWire,
    WireState.flipNeg_posWire, dist_wireStateVec_noWire_posWire] at hiso
  exact hiso

/-- Isosceles leg symmetry: `noWire` is equidistant from `posWire` and `negWire`. -/
theorem dist_wireStateVec_noWire_posWire_eq_negWire (σ ω : ℝ) :
    dist (wireStateVec σ ω .noWire) (wireStateVec σ ω .posWire) =
      dist (wireStateVec σ ω .noWire) (wireStateVec σ ω .negWire) := by
  rw [dist_wireStateVec_noWire_posWire, dist_wireStateVec_noWire_negWire]

/-- For `0 < σ` and `0 < ω`, the three wire-state vectors are pairwise distinct (`wireStateVec σ ω`
is injective). -/
theorem wireStateVec_injective {σ ω : ℝ} (hσ : 0 < σ) (hω : 0 < ω) :
    Function.Injective (wireStateVec σ ω) := by
  intro w₁ w₂ heq
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) heq
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) heq
  cases w₁ <;> cases w₂
  · rfl
  · simp only [wireStateVec_apply_one, ↓reduceIte, reduceCtorEq] at h1; linarith [hω]
  · simp only [wireStateVec_apply_one, ↓reduceIte, reduceCtorEq] at h1; linarith [hω]
  · simp only [wireStateVec_apply_one, ↓reduceIte, reduceCtorEq] at h1; linarith [hω]
  · rfl
  · simp only [wireStateVec_apply_zero] at h0; linarith [hσ]
  · simp only [wireStateVec_apply_one, ↓reduceIte, reduceCtorEq] at h1; linarith [hω]
  · simp only [wireStateVec_apply_zero] at h0; linarith [hσ]
  · rfl

/-- Median identity for negation-symmetric triples in any real inner product space: if
`dist p₀ pPos = dist p₀ pNeg`, then
`dist p₀ pPos ^ 2 = (dist pPos pNeg / 2) ^ 2 + dist p₀ (midpoint ℝ pPos pNeg) ^ 2`. -/
theorem dist_sq_eq_half_sq_add_midpoint_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p₀ pPos pNeg : E} (hsym : dist p₀ pPos = dist p₀ pNeg) :
    dist p₀ pPos ^ 2 = (dist pPos pNeg / 2) ^ 2 + dist p₀ (midpoint ℝ pPos pNeg) ^ 2 := by
  let u : E := p₀ - midpoint ℝ pPos pNeg; let v : E := (1 / 2 : ℝ) • (pPos - pNeg)
  have hm : midpoint ℝ pPos pNeg = (1 / 2 : ℝ) • (pPos + pNeg) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, one_div]
  have h1 : p₀ - pPos = u - v := by dsimp only [u, v]; rw [hm, smul_add, smul_sub]; module
  have h2 : p₀ - pNeg = u + v := by dsimp only [u, v]; rw [hm, smul_add, smul_sub]; module
  have hsum : ‖p₀ - pPos‖ ^ 2 + ‖p₀ - pNeg‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    rw [h1, h2, norm_sub_sq_real, norm_add_sq_real]; ring
  have hv_norm : ‖v‖ = dist pPos pNeg / 2 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), dist_eq_norm]; ring
  rw [dist_eq_norm, dist_eq_norm] at hsym
  rw [dist_eq_norm]
  rw [← hsym, show ‖u‖ = dist p₀ (midpoint ℝ pPos pNeg) from (dist_eq_norm _ _).symm, hv_norm]
    at hsum
  linarith

/-- Universal isometric characterization of symmetric three-state wire encodings: for any map
`p : WireState → E` into a real inner product space satisfying `dist (p .noWire) (p .posWire) =
dist (p .noWire) (p .negWire)`, setting `σ := dist (p .posWire) (p .negWire)` and
`ω := dist (p .noWire) (midpoint ℝ (p .posWire) (p .negWire))` makes every pairwise distance
`dist (p w₁) (p w₂)` equal to `dist (wireStateVec σ ω w₁) (wireStateVec σ ω w₂)`. -/
theorem dist_eq_dist_wireStateVec_of_symmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : WireState → E}
    (hsym : dist (p .noWire) (p .posWire) = dist (p .noWire) (p .negWire))
    (w₁ w₂ : WireState) :
    let σ := dist (p .posWire) (p .negWire)
    let ω := dist (p .noWire) (midpoint ℝ (p .posWire) (p .negWire))
    dist (p w₁) (p w₂) = dist (wireStateVec σ ω w₁) (wireStateVec σ ω w₂) := by
  intro σ ω
  have hleg : dist (p .noWire) (p .posWire) = √((σ / 2) ^ 2 + ω ^ 2) := by
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_eq_half_sq_add_midpoint_sq hsym]
  have hleg_neg : dist (p .noWire) (p .negWire) = √((σ / 2) ^ 2 + ω ^ 2) := hsym.symm.trans hleg
  cases w₁ <;> cases w₂
  · simp
  · rw [hleg, dist_wireStateVec_noWire_posWire]
  · rw [hleg_neg, dist_wireStateVec_noWire_negWire]
  · rw [dist_comm, hleg, dist_comm (wireStateVec σ ω .posWire), dist_wireStateVec_noWire_posWire]
  · simp
  · rw [dist_wireStateVec_posWire_negWire dist_nonneg]
  · rw [dist_comm, hleg_neg, dist_comm (wireStateVec σ ω .negWire),
      dist_wireStateVec_noWire_negWire]
  · rw [dist_comm, dist_comm (wireStateVec σ ω .negWire),
      dist_wireStateVec_posWire_negWire dist_nonneg]
  · simp

/-- Two-dimensional specialization of `dist_eq_dist_wireStateVec_of_symmetric`: any three points
`p₀, pPos, pNeg : EuclideanSpace ℝ (Fin 2)` with `dist p₀ pPos = dist p₀ pNeg` share all pairwise
distances with `(wireStateVec σ ω .noWire, wireStateVec σ ω .posWire, wireStateVec σ ω .negWire)`
for `σ = dist pPos pNeg` and `ω = dist p₀ (midpoint ℝ pPos pNeg)`. -/
theorem dist_fin2_eq_wireStateVec_of_symmetric {p₀ pPos pNeg : EuclideanSpace ℝ (Fin 2)}
    (hsym : dist p₀ pPos = dist p₀ pNeg) :
    let σ := dist pPos pNeg
    let ω := dist p₀ (midpoint ℝ pPos pNeg)
    dist pPos pNeg = dist (wireStateVec σ ω .posWire) (wireStateVec σ ω .negWire) ∧
      dist p₀ pPos = dist (wireStateVec σ ω .noWire) (wireStateVec σ ω .posWire) ∧
      dist p₀ pNeg = dist (wireStateVec σ ω .noWire) (wireStateVec σ ω .negWire) := by
  let p : WireState → EuclideanSpace ℝ (Fin 2) := fun w ↦ match w with
    | .noWire => p₀ | .posWire => pPos | .negWire => pNeg
  exact ⟨dist_eq_dist_wireStateVec_of_symmetric (p := p) hsym .posWire .negWire,
    dist_eq_dist_wireStateVec_of_symmetric (p := p) hsym .noWire .posWire,
    dist_eq_dist_wireStateVec_of_symmetric (p := p) hsym .noWire .negWire⟩

end WireGeometry

/-! ### Section 2: Layered Boolean Generative Network Architecture and `{NOT, OR}` Circuits -/

section ArchitectureAndCircuits

/-- Architecture of a layered feed-forward Boolean generative network with `numLayers + 1` layers
`0, …, numLayers`, where layer `0` holds latent Boolean inputs, layer `numLayers` holds Boolean
outputs (`1 ≤ numLayers`), and every directed candidate edge connects a lower layer to a strictly
higher layer. -/
@[ext]
structure LayeredBGNArch where
  /-- Number of non-input layers (`1 ≤ numLayers`). -/
  numLayers : ℕ
  /-- At least one non-input layer separates latent inputs from outputs. -/
  one_le_numLayers : 1 ≤ numLayers
  /-- Number of Boolean nodes in each layer `l : Fin (numLayers + 1)`. -/
  layerSize : Fin (numLayers + 1) → ℕ
  /-- Candidate directed edges `(u, v)` available in the network architecture. -/
  edges : Finset ((Σ l : Fin (numLayers + 1), Fin (layerSize l)) ×
    (Σ l : Fin (numLayers + 1), Fin (layerSize l)))
  /-- Strict feed-forward ordering: every edge `(u, v) ∈ edges` satisfies `u.1 < v.1`. -/
  isFeedForward : ∀ e ∈ edges, e.1.1 < e.2.1

/-- Node type `Σ l : Fin (A.numLayers + 1), Fin (A.layerSize l)` of a layered BGN architecture. -/
abbrev BGNNode (A : LayeredBGNArch) : Type :=
  Σ l : Fin (A.numLayers + 1), Fin (A.layerSize l)

/-- The output layer index `Fin.last A.numLayers` is strictly positive and hence nonzero. -/
theorem LayeredBGNArch.last_ne_zero (A : LayeredBGNArch) :
    (Fin.last A.numLayers : Fin (A.numLayers + 1)) ≠ 0 :=
  Fin.ne_of_gt (show (0 : Fin (A.numLayers + 1)) < Fin.last A.numLayers from A.one_le_numLayers)

/-- Incoming edges `(u, v) ∈ A.edges` into node `v : BGNNode A`, as a `Finset` of `A.edges`. -/
@[expose] def LayeredBGNArch.inEdges (A : LayeredBGNArch) (v : BGNNode A) : Finset A.edges :=
  Finset.univ.filter fun e : A.edges ↦ e.1.2 = v

/-- Definitional unfolding of `LayeredBGNArch.inEdges`. -/
theorem LayeredBGNArch.inEdges_def (A : LayeredBGNArch) (v : BGNNode A) :
    A.inEdges v = Finset.univ.filter fun e : A.edges ↦ e.1.2 = v := rfl

@[simp, grind =] theorem LayeredBGNArch.mem_inEdges_iff {A : LayeredBGNArch} {v : BGNNode A}
    {e : A.edges} : e ∈ A.inEdges v ↔ e.1.2 = v := by simp [LayeredBGNArch.inEdges]

/-- Outgoing edges `(u, v) ∈ A.edges` leaving node `u : BGNNode A`, as a `Finset` of `A.edges`. -/
@[expose] def LayeredBGNArch.outEdges (A : LayeredBGNArch) (u : BGNNode A) : Finset A.edges :=
  Finset.univ.filter fun e : A.edges ↦ e.1.1 = u

/-- Definitional unfolding of `LayeredBGNArch.outEdges`. -/
theorem LayeredBGNArch.outEdges_def (A : LayeredBGNArch) (u : BGNNode A) :
    A.outEdges u = Finset.univ.filter fun e : A.edges ↦ e.1.1 = u := rfl

@[simp, grind =] theorem LayeredBGNArch.mem_outEdges_iff {A : LayeredBGNArch} {u : BGNNode A}
    {e : A.edges} : e ∈ A.outEdges u ↔ e.1.1 = u := by simp [LayeredBGNArch.outEdges]

/-- Layer-by-layer Boolean `{NOT, OR}` circuit evaluation on `A`: nodes in layer `0` read `latent`,
and every node `v` in layer `l > 0` computes the Boolean `OR` (`true` iff at least one incoming
edge passes `true` under `WireState.passesTrue`, `false` if none pass `true`). -/
@[expose] def evalBGNCircuit (A : LayeredBGNArch) (wires : A.edges → WireState)
    (latent : Fin (A.layerSize 0) → Bool) (v : BGNNode A) : Bool :=
  if h0 : v.1 = 0 then
    latent (Fin.cast (congrArg A.layerSize h0) v.2)
  else
    decide (∃ a : A.inEdges v,
      (wires a.1).passesTrue (evalBGNCircuit A wires latent a.1.1.1) = true)
termination_by v.1.val
decreasing_by
  all_goals
    have ha : a.1.1.2 = v := A.mem_inEdges_iff.mp a.2
    have hff : a.1.1.1.1 < a.1.1.2.1 := A.isFeedForward a.1.1 a.1.2
    rw [ha] at hff; exact hff

@[simp, grind =] theorem evalBGNCircuit_zero (A : LayeredBGNArch) (wires : A.edges → WireState)
    (latent : Fin (A.layerSize 0) → Bool) (m : Fin (A.layerSize 0)) :
    evalBGNCircuit A wires latent ⟨0, m⟩ = latent m := by rw [evalBGNCircuit]; simp

@[simp, grind =] theorem evalBGNCircuit_of_ne_zero (A : LayeredBGNArch)
    (wires : A.edges → WireState) (latent : Fin (A.layerSize 0) → Bool) {v : BGNNode A}
    (hv : v.1 ≠ 0) :
    evalBGNCircuit A wires latent v =
      decide (∃ e ∈ A.inEdges v,
        (wires e).passesTrue (evalBGNCircuit A wires latent e.1.1) = true) := by
  rw [evalBGNCircuit]; simp [hv]

/-- Output Boolean string of length `N = A.layerSize (Fin.last A.numLayers)` generated by `wires`
on latent input `latent`. -/
@[expose] def evalBGNOutput (A : LayeredBGNArch) (wires : A.edges → WireState)
    (latent : Fin (A.layerSize 0) → Bool) : Fin (A.layerSize (Fin.last A.numLayers)) → Bool :=
  fun j ↦ evalBGNCircuit A wires latent ⟨Fin.last A.numLayers, j⟩

/-- Definitional unfolding of `evalBGNOutput`. -/
theorem evalBGNOutput_def (A : LayeredBGNArch) (wires : A.edges → WireState)
    (latent : Fin (A.layerSize 0) → Bool) :
    evalBGNOutput A wires latent =
      fun j ↦ evalBGNCircuit A wires latent ⟨Fin.last A.numLayers, j⟩ := rfl

@[simp, grind =] theorem evalBGNOutput_apply (A : LayeredBGNArch) (wires : A.edges → WireState)
    (latent : Fin (A.layerSize 0) → Bool) (j : Fin (A.layerSize (Fin.last A.numLayers))) :
    evalBGNOutput A wires latent j = evalBGNCircuit A wires latent ⟨Fin.last A.numLayers, j⟩ := rfl

/-- Two-input `OR` gate fan-in condition: every node `v` has at most `2` active (`≠ .noWire`)
incoming wires. -/
@[expose] def IsTwoInputWireAssign (A : LayeredBGNArch) (wires : A.edges → WireState) : Prop :=
  ∀ v : BGNNode A, (A.inEdges v |>.filter fun e ↦ wires e ≠ .noWire).card ≤ 2

theorem isTwoInputWireAssign_def (A : LayeredBGNArch) (wires : A.edges → WireState) :
    IsTwoInputWireAssign A wires =
      (∀ v : BGNNode A, (A.inEdges v |>.filter fun e ↦ wires e ≠ .noWire).card ≤ 2) := rfl

@[simp, grind =]
theorem isTwoInputWireAssign_iff {A : LayeredBGNArch} {wires : A.edges → WireState} :
    IsTwoInputWireAssign A wires ↔
      ∀ v : BGNNode A, (A.inEdges v |>.filter fun e ↦ wires e ≠ .noWire).card ≤ 2 := Iff.rfl

/-- Output-diversity upper bound: the set of distinct output Boolean strings generated by a BGN
circuit has cardinality at most `2 ^ M` (`M = A.layerSize 0`). -/
theorem ncard_range_evalBGNOutput_le (A : LayeredBGNArch) (wires : A.edges → WireState) :
    (Set.range (evalBGNOutput A wires)).ncard ≤ 2 ^ A.layerSize 0 := by
  classical
  have hrange : Set.range (evalBGNOutput A wires) =
      ((Finset.univ.image (evalBGNOutput A wires) : Finset _) : Set _) := by simp
  rw [hrange, Set.ncard_coe_finset]
  exact Finset.card_image_le.trans_eq (by simp)

/-- The number of distinct output strings generated by `evalBGNOutput A wires` equals `2 ^ M` if
and only if `evalBGNOutput A wires` is injective on latent inputs. -/
theorem ncard_range_evalBGNOutput_eq_pow_iff (A : LayeredBGNArch) (wires : A.edges → WireState) :
    (Set.range (evalBGNOutput A wires)).ncard = 2 ^ A.layerSize 0 ↔
      Function.Injective (evalBGNOutput A wires) := by
  classical
  have hdom : (Finset.univ : Finset (Fin (A.layerSize 0) → Bool)).card = 2 ^ A.layerSize 0 := by
    simp
  have hrange : Set.range (evalBGNOutput A wires) =
      ((Finset.univ.image (evalBGNOutput A wires) : Finset _) : Set _) := by simp
  rw [hrange, Set.ncard_coe_finset, ← hdom, Finset.card_image_iff]
  simp [Set.InjOn, Function.Injective]

/-- If two latent assignments agree on every input node that has at least one active outgoing wire,
then `evalBGNCircuit` produces identical values at every non-input node `v` (`v.1 ≠ 0`). -/
theorem evalBGNCircuit_eq_of_active_inputs_eq {A : LayeredBGNArch} {wires : A.edges → WireState}
    {l₁ l₂ : Fin (A.layerSize 0) → Bool}
    (hact : ∀ m : Fin (A.layerSize 0), (∃ e ∈ A.outEdges ⟨0, m⟩, wires e ≠ .noWire) → l₁ m = l₂ m) :
    ∀ v : BGNNode A, v.1 ≠ 0 → evalBGNCircuit A wires l₁ v = evalBGNCircuit A wires l₂ v := by
  intro v
  induction hlay : v.1.val using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    intro hv
    rw [evalBGNCircuit_of_ne_zero A wires l₁ hv, evalBGNCircuit_of_ne_zero A wires l₂ hv,
      decide_eq_decide]
    refine exists_congr fun e ↦ and_congr_right fun he ↦ ?_
    have hff : e.1.1.1 < v.1 := (A.mem_inEdges_iff.mp he) ▸ A.isFeedForward e.1 e.2
    by_cases hsrc : e.1.1.1 = 0
    · let m : Fin (A.layerSize 0) := Fin.cast (congrArg A.layerSize hsrc) e.1.1.2
      have he1 : e.1.1 = ⟨0, m⟩ := by
        rcases e with ⟨⟨⟨l, m'⟩, dst⟩, hemem⟩; dsimp only [m] at hsrc ⊢; subst hsrc; rfl
      by_cases hw : wires e = .noWire
      · simp [hw]
      · have hm : l₁ m = l₂ m := hact m ⟨e, A.mem_outEdges_iff.mpr he1, hw⟩
        rw [he1, evalBGNCircuit_zero, evalBGNCircuit_zero, hm]
    · rw [ih e.1.1.1.val (hlay ▸ hff) e.1.1 rfl hsrc]

/-- Sparse-circuit strict `< 2 ^ M` output diversity theorem: if at least one latent input node
`m₀` has no active outgoing wires (`∀ e ∈ A.outEdges ⟨0, m₀⟩, wires e = .noWire`), then the trained
circuit generates strictly fewer than `2 ^ M` distinct output strings. -/
theorem ncard_range_evalBGNOutput_lt_of_unused_input {A : LayeredBGNArch}
    {wires : A.edges → WireState} (m₀ : Fin (A.layerSize 0))
    (hunused : ∀ e ∈ A.outEdges ⟨0, m₀⟩, wires e = .noWire) :
    (Set.range (evalBGNOutput A wires)).ncard < 2 ^ A.layerSize 0 := by
  refine lt_of_le_of_ne (ncard_range_evalBGNOutput_le A wires)
    (mt (ncard_range_evalBGNOutput_eq_pow_iff A wires).mp fun hinj ↦ ?_)
  let l₁ : Fin (A.layerSize 0) → Bool := fun _ ↦ false
  let l₂ : Fin (A.layerSize 0) → Bool := Function.update l₁ m₀ true
  have hout : evalBGNOutput A wires l₁ = evalBGNOutput A wires l₂ := by
    ext j
    refine evalBGNCircuit_eq_of_active_inputs_eq (fun m ⟨e, he, hw⟩ ↦ ?_)
      ⟨Fin.last A.numLayers, j⟩ A.last_ne_zero
    have hm : m ≠ m₀ := fun h ↦ hw (hunused e (h ▸ he))
    simp [l₂, hm]
  exact (by simp [l₁, l₂] : l₁ m₀ ≠ l₂ m₀) (congrFun (hinj hout) m₀)

end ArchitectureAndCircuits

/-! ### Section 3: `D`-Copy State Space and Constraint Sets `A` and `B` -/

section ConstraintsAndStateSpace

/-- Metric parameter configuration `(ω, σ, θ, η)` across `D` network copies of a BGN architecture
`A`. -/
@[ext]
structure BGNMetricParams (A : LayeredBGNArch) (D : ℕ) where
  /-- Wire-presence metric weight `ω_{k, e}` on copy `k` and edge `e`. -/
  omega : Fin D → A.edges → ℝ
  /-- Wire-negation (`NOT`) metric weight `σ_{k, e}` on copy `k` and edge `e`. -/
  sigma : Fin D → A.edges → ℝ
  /-- Edge truth-copy metric weight `θ_{k, e}` on copy `k` and edge `e`. -/
  theta : Fin D → A.edges → ℝ
  /-- Node truth-value metric weight `η_{k, i}` on copy `k` and node `i`. -/
  eta : Fin D → BGNNode A → ℝ

/-- Strict positivity predicate asserting that all `ω`, `σ`, `θ`, and `η` metric weights are
strictly positive across all copies, edges, and nodes. -/
@[expose] def BGNMetricParams.IsPositive {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D) :
    Prop :=
  (∀ k e, 0 < P.omega k e) ∧ (∀ k e, 0 < P.sigma k e) ∧
    (∀ k e, 0 < P.theta k e) ∧ (∀ k i, 0 < P.eta k i)

/-- Definitional unfolding of `BGNMetricParams.IsPositive`. -/
theorem BGNMetricParams.isPositive_def {A : LayeredBGNArch} {D : ℕ} (P : BGNMetricParams A D) :
    P.IsPositive = ((∀ k e, 0 < P.omega k e) ∧ (∀ k e, 0 < P.sigma k e) ∧
      (∀ k e, 0 < P.theta k e) ∧ (∀ k i, 0 < P.eta k i)) := rfl

@[simp, grind =]
theorem BGNMetricParams.isPositive_iff {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D} :
    P.IsPositive ↔ (∀ k e, 0 < P.omega k e) ∧ (∀ k e, 0 < P.sigma k e) ∧
      (∀ k e, 0 < P.theta k e) ∧ (∀ k i, 0 < P.eta k i) := Iff.rfl

/-- Scalar coordinate index of the `D`-copy BGN state vector, indexing the two wire coordinates
`w_{k, e, 0}, w_{k, e, 1}`, edge truth copies `x_{k, e}`, and node truth values `y_{k, v}`. -/
abbrev BGNCoordIdx (A : LayeredBGNArch) (D : ℕ) : Type :=
  (Fin D × A.edges × Fin 2) ⊕ (Fin D × A.edges) ⊕ (Fin D × BGNNode A)

/-- Ambient `L²` Euclidean state space of the `D`-copy BGN constraint satisfaction formulation,
combining 2D wire states `w`, edge truth copies `x`, and node truth values `y`. -/
abbrev BGNStateSpace (A : LayeredBGNArch) (D : ℕ) : Type :=
  EuclideanSpace ℝ (BGNCoordIdx A D)

/-- Constructor packaging `(w, x, y)` arrays into `BGNStateSpace A D`. -/
@[expose] def bgnStateMk {A : LayeredBGNArch} {D : ℕ}
    (w : Fin D → A.edges → EuclideanSpace ℝ (Fin 2))
    (x : Fin D → A.edges → ℝ) (y : Fin D → BGNNode A → ℝ) : BGNStateSpace A D :=
  WithLp.toLp 2 fun idx ↦ match idx with
    | Sum.inl (k, e, c) => w k e c
    | Sum.inr (Sum.inl (k, e)) => x k e
    | Sum.inr (Sum.inr (k, v)) => y k v

/-- 2D wire-state component `w_{k, e}` of `z : BGNStateSpace A D`. -/
@[expose] def bgnWire {A : LayeredBGNArch} {D : ℕ} (z : BGNStateSpace A D) (k : Fin D)
    (e : A.edges) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z (Sum.inl (k, e, 0)), z (Sum.inl (k, e, 1))]

/-- Scalar edge truth-copy component `x_{k, e}` of `z : BGNStateSpace A D`. -/
@[expose] def bgnEdge {A : LayeredBGNArch} {D : ℕ} (z : BGNStateSpace A D) (k : Fin D)
    (e : A.edges) : ℝ :=
  z (Sum.inr (Sum.inl (k, e)))

/-- Scalar node truth-value component `y_{k, v}` of `z : BGNStateSpace A D`. -/
@[expose] def bgnNode {A : LayeredBGNArch} {D : ℕ} (z : BGNStateSpace A D) (k : Fin D)
    (v : BGNNode A) : ℝ :=
  z (Sum.inr (Sum.inr (k, v)))

theorem bgnWire_def {A : LayeredBGNArch} {D : ℕ} (z : BGNStateSpace A D) (k : Fin D)
    (e : A.edges) : bgnWire z k e = !₂[z (Sum.inl (k, e, 0)), z (Sum.inl (k, e, 1))] := rfl
theorem bgnEdge_def {A : LayeredBGNArch} {D : ℕ} (z : BGNStateSpace A D) (k : Fin D)
    (e : A.edges) : bgnEdge z k e = z (Sum.inr (Sum.inl (k, e))) := rfl
theorem bgnNode_def {A : LayeredBGNArch} {D : ℕ} (z : BGNStateSpace A D) (k : Fin D)
    (v : BGNNode A) : bgnNode z k v = z (Sum.inr (Sum.inr (k, v))) := rfl

@[simp, grind =] theorem bgnWire_apply {A : LayeredBGNArch} {D : ℕ} (z : BGNStateSpace A D)
    (k : Fin D) (e : A.edges) (c : Fin 2) : bgnWire z k e c = z (Sum.inl (k, e, c)) := by
  fin_cases c <;> rfl
@[simp, grind =] theorem bgnWire_mk {A : LayeredBGNArch} {D : ℕ}
    (w : Fin D → A.edges → EuclideanSpace ℝ (Fin 2)) (x : Fin D → A.edges → ℝ)
    (y : Fin D → BGNNode A → ℝ) (k : Fin D) (e : A.edges) :
    bgnWire (bgnStateMk w x y) k e = w k e := by ext c; fin_cases c <;> rfl
@[simp, grind =] theorem bgnEdge_mk {A : LayeredBGNArch} {D : ℕ}
    (w : Fin D → A.edges → EuclideanSpace ℝ (Fin 2)) (x : Fin D → A.edges → ℝ)
    (y : Fin D → BGNNode A → ℝ) (k : Fin D) (e : A.edges) :
    bgnEdge (bgnStateMk w x y) k e = x k e := rfl
@[simp, grind =] theorem bgnNode_mk {A : LayeredBGNArch} {D : ℕ}
    (w : Fin D → A.edges → EuclideanSpace ℝ (Fin 2)) (x : Fin D → A.edges → ℝ)
    (y : Fin D → BGNNode A → ℝ) (k : Fin D) (v : BGNNode A) :
    bgnNode (bgnStateMk w x y) k v = y k v := rfl

/-- Componentwise extensionality on `BGNStateSpace A D`. -/
theorem bgnStateSpace_ext {A : LayeredBGNArch} {D : ℕ} {z₁ z₂ : BGNStateSpace A D}
    (hw : ∀ k e, bgnWire z₁ k e = bgnWire z₂ k e)
    (hx : ∀ k e, bgnEdge z₁ k e = bgnEdge z₂ k e)
    (hy : ∀ k v, bgnNode z₁ k v = bgnNode z₂ k v) : z₁ = z₂ := by
  ext idx
  rcases idx with ⟨k, e, c⟩ | ⟨k, e⟩ | ⟨k, v⟩
  · simpa only [bgnWire_apply] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u c) (hw k e)
  · exact hx k e
  · exact hy k v

@[simp, grind =] theorem bgnWire_add {A : LayeredBGNArch} {D : ℕ} (z₁ z₂ : BGNStateSpace A D)
    (k : Fin D) (e : A.edges) : bgnWire (z₁ + z₂) k e = bgnWire z₁ k e + bgnWire z₂ k e := by
  ext c; fin_cases c <;> rfl
@[simp, grind =] theorem bgnWire_sub {A : LayeredBGNArch} {D : ℕ} (z₁ z₂ : BGNStateSpace A D)
    (k : Fin D) (e : A.edges) : bgnWire (z₁ - z₂) k e = bgnWire z₁ k e - bgnWire z₂ k e := by
  ext c; fin_cases c <;> rfl
@[simp, grind =] theorem bgnWire_smul {A : LayeredBGNArch} {D : ℕ} (c : ℝ)
    (z : BGNStateSpace A D) (k : Fin D) (e : A.edges) :
    bgnWire (c • z) k e = c • bgnWire z k e := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem bgnEdge_sub {A : LayeredBGNArch} {D : ℕ} (z₁ z₂ : BGNStateSpace A D)
    (k : Fin D) (e : A.edges) : bgnEdge (z₁ - z₂) k e = bgnEdge z₁ k e - bgnEdge z₂ k e := rfl
@[simp, grind =] theorem bgnNode_sub {A : LayeredBGNArch} {D : ℕ} (z₁ z₂ : BGNStateSpace A D)
    (k : Fin D) (v : BGNNode A) : bgnNode (z₁ - z₂) k v = bgnNode z₁ k v - bgnNode z₂ k v := rfl

/-- Squared Euclidean norm decomposition on `BGNStateSpace A D` into wire, edge-copy, and node
contributions across all `D` network copies. -/
theorem norm_bgnStateSpace_sq {A : LayeredBGNArch} {D : ℕ} (z : BGNStateSpace A D) :
    ‖z‖ ^ 2 = (∑ k : Fin D, ∑ e : A.edges, ‖bgnWire z k e‖ ^ 2) +
      (∑ k : Fin D, ∑ e : A.edges, (bgnEdge z k e) ^ 2) +
      (∑ k : Fin D, ∑ v : BGNNode A, (bgnNode z k v) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [bgnWire_apply]

/-- Real inner product decomposition on `BGNStateSpace A D`. -/
theorem inner_bgnStateSpace {A : LayeredBGNArch} {D : ℕ} (z₁ z₂ : BGNStateSpace A D) :
    ⟪z₁, z₂⟫ = (∑ k : Fin D, ∑ e : A.edges, ⟪bgnWire z₁ k e, bgnWire z₂ k e⟫) +
      (∑ k : Fin D, ∑ e : A.edges, bgnEdge z₁ k e * bgnEdge z₂ k e) +
      (∑ k : Fin D, ∑ v : BGNNode A, bgnNode z₁ k v * bgnNode z₂ k v) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [bgnWire_apply, bgnWire_apply]
  · congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun e _ ↦ by
        simp [bgnEdge, mul_comm]
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun v _ ↦ by
        simp [bgnNode, mul_comm]

/-- Local constraint set `bgnSetA A D P data` requiring discrete wire states in
`wireStateVec (P.sigma k e) (P.omega k e)`, discrete edge copies in `{0, P.theta k e}`, discrete
latent inputs in `{0, P.eta k ⟨0, m⟩}`, local `OR`-gate consistency at every non-input node, and
output pinning to `data`. -/
@[expose] def bgnSetA (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool) :
    Set (BGNStateSpace A D) :=
  {z | ∃ (ws : Fin D → A.edges → WireState) (xb : Fin D → A.edges → Bool)
      (yb₀ : Fin D → Fin (A.layerSize 0) → Bool),
    (∀ k e, bgnWire z k e = wireStateVec (P.sigma k e) (P.omega k e) (ws k e)) ∧
    (∀ k e, bgnEdge z k e = if xb k e then P.theta k e else 0) ∧
    (∀ k m, bgnNode z k ⟨0, m⟩ = if yb₀ k m then P.eta k ⟨0, m⟩ else 0) ∧
    (∀ k v, v.1 ≠ 0 → bgnNode z k v =
      if (∃ e ∈ A.inEdges v, (ws k e).passesTrue (xb k e) = true) then P.eta k v else 0) ∧
    (∀ k j, bgnNode z k ⟨Fin.last A.numLayers, j⟩ =
      if data k j then P.eta k ⟨Fin.last A.numLayers, j⟩ else 0)}

@[simp, grind =]
theorem mem_bgnSetA_iff {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    {data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool} {z : BGNStateSpace A D} :
    z ∈ bgnSetA A D P data ↔
      ∃ (ws : Fin D → A.edges → WireState) (xb : Fin D → A.edges → Bool)
        (yb₀ : Fin D → Fin (A.layerSize 0) → Bool),
      (∀ k e, bgnWire z k e = wireStateVec (P.sigma k e) (P.omega k e) (ws k e)) ∧
      (∀ k e, bgnEdge z k e = if xb k e then P.theta k e else 0) ∧
      (∀ k m, bgnNode z k ⟨0, m⟩ = if yb₀ k m then P.eta k ⟨0, m⟩ else 0) ∧
      (∀ k v, v.1 ≠ 0 → bgnNode z k v =
        if (∃ e ∈ A.inEdges v, (ws k e).passesTrue (xb k e) = true) then P.eta k v else 0) ∧
      (∀ k j, bgnNode z k ⟨Fin.last A.numLayers, j⟩ =
        if data k j then P.eta k ⟨Fin.last A.numLayers, j⟩ else 0) := Iff.rfl

private def bgnLocalState (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (cfg : (Fin D → A.edges → WireState) × (Fin D → A.edges → Bool) ×
      (Fin D → Fin (A.layerSize 0) → Bool)) : BGNStateSpace A D :=
  bgnStateMk
    (fun k e ↦ wireStateVec (P.sigma k e) (P.omega k e) (cfg.1 k e))
    (fun k e ↦ if cfg.2.1 k e then P.theta k e else 0)
    (fun k v ↦ if h0 : v.1 = 0 then
      if cfg.2.2 k (Fin.cast (congrArg A.layerSize h0) v.2) then P.eta k v else 0
    else
      if (∃ e ∈ A.inEdges v, (cfg.1 k e).passesTrue (cfg.2.1 k e) = true) then P.eta k v else 0)

/-- The local discrete constraint set `bgnSetA A D P data` is finite. -/
theorem finite_bgnSetA (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool) :
    (bgnSetA A D P data).Finite := by
  refine (Set.finite_range (bgnLocalState A D P)).subset fun z hz ↦ ?_
  obtain ⟨ws, xb, yb₀, hw, hx, hy0, hynz, _⟩ := (mem_bgnSetA_iff.mp hz)
  refine ⟨(ws, xb, yb₀), bgnStateSpace_ext
    (fun k e ↦ (bgnWire_mk _ _ _ k e).trans (hw k e).symm)
    (fun k e ↦ (hx k e).symm) (fun k v ↦ ?_)⟩
  by_cases hv : v.1 = 0
  · rcases v with ⟨l, m⟩; dsimp only at hv; subst hv; simpa [bgnLocalState] using (hy0 k m).symm
  · simpa [bgnLocalState, hv] using (hynz k v hv).symm

/-- `bgnSetA A D P data` is closed in `BGNStateSpace A D`. -/
theorem isClosed_bgnSetA (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D)
    (data : Fin D → Fin (A.layerSize (Fin.last A.numLayers)) → Bool) :
    IsClosed (bgnSetA A D P data) := (finite_bgnSetA A D P data).isClosed

/-- Inter-copy and node-to-out-edge equality constraint `bgnSetB A D P`: normalized edge copies
agree with their lower node's normalized truth value in every copy, and normalized wire states
agree across all `D` copies of the network. -/
@[expose] def bgnSetB (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D) :
    Set (BGNStateSpace A D) :=
  {z | (∀ k : Fin D, ∀ e : A.edges,
      bgnEdge z k e / P.theta k e = bgnNode z k e.1.1 / P.eta k e.1.1) ∧
    (∀ k₁ k₂ : Fin D, ∀ e : A.edges,
      bgnWire z k₁ e 0 / P.sigma k₁ e = bgnWire z k₂ e 0 / P.sigma k₂ e ∧
      bgnWire z k₁ e 1 / P.omega k₁ e = bgnWire z k₂ e 1 / P.omega k₂ e)}

@[simp, grind =]
theorem mem_bgnSetB_iff {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    {z : BGNStateSpace A D} :
    z ∈ bgnSetB A D P ↔
      (∀ k : Fin D, ∀ e : A.edges,
        bgnEdge z k e / P.theta k e = bgnNode z k e.1.1 / P.eta k e.1.1) ∧
      (∀ k₁ k₂ : Fin D, ∀ e : A.edges,
        bgnWire z k₁ e 0 / P.sigma k₁ e = bgnWire z k₂ e 0 / P.sigma k₂ e ∧
        bgnWire z k₁ e 1 / P.omega k₁ e = bgnWire z k₂ e 1 / P.omega k₂ e) := Iff.rfl

/-- Whenever `P` has positive copy-invariant wire weights `σ` and `ω` (including untuned,
by-type, and by-type-and-location tuning), wire-state agreement in `bgnSetB A D P` simplifies
verbatim to literal vector equality `∀ k₁ k₂ e, bgnWire z k₁ e = bgnWire z k₂ e`. -/
theorem bgnSetB_wire_eq_iff_of_copyInvariant {A : LayeredBGNArch} {D : ℕ}
    {P : BGNMetricParams A D} (hP : P.IsPositive)
    (hinv : ∀ k₁ k₂ : Fin D, ∀ e : A.edges,
      P.sigma k₁ e = P.sigma k₂ e ∧ P.omega k₁ e = P.omega k₂ e)
    (z : BGNStateSpace A D) :
    (∀ k₁ k₂ : Fin D, ∀ e : A.edges,
      bgnWire z k₁ e 0 / P.sigma k₁ e = bgnWire z k₂ e 0 / P.sigma k₂ e ∧
      bgnWire z k₁ e 1 / P.omega k₁ e = bgnWire z k₂ e 1 / P.omega k₂ e) ↔
      (∀ k₁ k₂ : Fin D, ∀ e : A.edges, bgnWire z k₁ e = bgnWire z k₂ e) := by
  obtain ⟨hω, hσ, _, _⟩ := hP
  constructor
  · intro h k₁ k₂ e
    obtain ⟨h0, h1⟩ := h k₁ k₂ e; obtain ⟨hsig, homega⟩ := hinv k₁ k₂ e
    rw [← hsig] at h0; rw [← homega] at h1
    ext i; fin_cases i
    · exact (div_left_inj₀ (hσ k₁ e).ne').mp h0
    · exact (div_left_inj₀ (hω k₁ e).ne').mp h1
  · intro h k₁ k₂ e
    obtain ⟨hsig, homega⟩ := hinv k₁ k₂ e
    rw [h k₁ k₂ e, hsig, homega]; exact ⟨rfl, rfl⟩

/-- `bgnSetB A D P` is closed under subtraction. -/
theorem sub_mem_bgnSetB {A : LayeredBGNArch} {D : ℕ} {P : BGNMetricParams A D}
    {z₁ z₂ : BGNStateSpace A D} (hz₁ : z₁ ∈ bgnSetB A D P) (hz₂ : z₂ ∈ bgnSetB A D P) :
    z₁ - z₂ ∈ bgnSetB A D P := by
  rw [mem_bgnSetB_iff] at hz₁ hz₂ ⊢
  refine ⟨fun k e ↦ ?_, fun k₁ k₂ e ↦ ⟨?_, ?_⟩⟩
  · change (bgnEdge z₁ k e - bgnEdge z₂ k e) / P.theta k e =
      (bgnNode z₁ k e.1.1 - bgnNode z₂ k e.1.1) / P.eta k e.1.1
    rw [sub_div, sub_div, hz₁.1 k e, hz₂.1 k e]
  · simp only [bgnWire_sub, PiLp.sub_apply, sub_div, (hz₁.2 k₁ k₂ e).1, (hz₂.2 k₁ k₂ e).1]
  · simp only [bgnWire_sub, PiLp.sub_apply, sub_div, (hz₁.2 k₁ k₂ e).2, (hz₂.2 k₁ k₂ e).2]

/-- `bgnSetB A D P` is a convex subset of `BGNStateSpace A D`. -/
theorem convex_bgnSetB (A : LayeredBGNArch) (D : ℕ) (P : BGNMetricParams A D) :
    Convex ℝ (bgnSetB A D P) := by
  intro z₁ hz₁ z₂ hz₂ a b _ _ _
  rw [mem_bgnSetB_iff] at hz₁ hz₂ ⊢
  refine ⟨fun k e ↦ ?_, fun k₁ k₂ e ↦ ⟨?_, ?_⟩⟩
  · change (a * bgnEdge z₁ k e + b * bgnEdge z₂ k e) / P.theta k e =
      (a * bgnNode z₁ k e.1.1 + b * bgnNode z₂ k e.1.1) / P.eta k e.1.1
    simp only [add_div, mul_div_assoc, hz₁.1 k e, hz₂.1 k e]
  · simp only [bgnWire_add, bgnWire_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_div,
      mul_div_assoc, (hz₁.2 k₁ k₂ e).1, (hz₂.2 k₁ k₂ e).1]
  · simp only [bgnWire_add, bgnWire_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_div,
      mul_div_assoc, (hz₁.2 k₁ k₂ e).2, (hz₂.2 k₁ k₂ e).2]

end ConstraintsAndStateSpace

end Papers.arxiv_2106_05206

end
