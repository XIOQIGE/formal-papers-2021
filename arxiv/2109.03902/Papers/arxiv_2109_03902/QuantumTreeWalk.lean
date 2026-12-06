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

public import Papers.arxiv_2109_03902.SpanProgram
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Papers.arxiv_2109_03902.QuantumAmplification

/-!
# Quantum Query Evaluation of G-Colored Decision Trees (Theorem 2)

This module proves **Theorem 2** (`OIP-PRA.tex:113-120`) of
Leila Taghavi, *Simplified Quantum Algorithm for the Oracle Identification Problem*
(`arXiv:2109.03902v1`), completely constructively in the `Cslib.Quantum.run` query model under
standard Lean axioms:

* **Two-reflection coherent-averaging quantum walk**: from the Non-Binary Span Program of
  `SpanProgram.lean`, we form the boundary-augmented wire space `WireSpace t`, alternate the input
  edge-sign reflection with the span-program subspace reflection, coherently average over a uniform
  clock register via `clockRefl`, and boost the leaf readout via `amplify_four_rounds`
  (`thm_binaryClassical2quantumW`).
* **Repaired and specialized cost bounds**: we establish the sharp bound in terms of
  `repairedGColorCost` (`thm_binaryClassical2quantumW`), its segment-length reformulation via
  `shiftedGColorCost` (`thm_binaryClassical2quantumW_shifted`), and its unshifted specialization
  via `literalGColorCost` when every red-terminated segment has positive black length
  (`thm_binaryClassical2quantumW_literal_of_pos_runs`).

## Main definitions

* `Papers.arxiv_2109_03902.gColorWalkConstant`: explicit universal constant `16000` in Theorem 2.

## Main results

* `Papers.arxiv_2109_03902.thm_binaryClassical2quantumW`: sharp repaired Theorem 2 upper bound
  `quantumQueryComplexity D f ≤ gColorWalkConstant * B`.
* `Papers.arxiv_2109_03902.thm_binaryClassical2quantumW_shifted`: equivalent segment-length form
  in terms of `shiftedGColorCost`.
* `Papers.arxiv_2109_03902.thm_binaryClassical2quantumW_literal_of_pos_runs`: unshifted `O(B)`
  bound when every red-terminated segment has `1 ≤ blackRunLength c x g`.
-/

public section

namespace Papers.arxiv_2109_03902

open Finset

/-! ### Wire space and boundary-augmented NBSP operator -/

/-- Basis wires of the NBSP quantum walk: the root boundary wire, one boundary wire per leaf `u`,
and one wire per directed tree edge `(v, q)`. -/
private inductive Wire {ι β : Type*} (t : Cslib.DecisionTree ι β) : Type
  | root : Wire t
  | leaf : LeafVertex t → Wire t
  | edge : InternalVertex t → Bool → Wire t

private def wireEquiv {ι β : Type*} (t : Cslib.DecisionTree ι β) :
    Wire t ≃ Unit ⊕ LeafVertex t ⊕ (InternalVertex t × Bool) where
  toFun
    | .root => .inl ()
    | .leaf u => .inr (.inl u)
    | .edge v q => .inr (.inr (v, q))
  invFun
    | .inl () => .root
    | .inr (.inl u) => .leaf u
    | .inr (.inr (v, q)) => .edge v q
  left_inv w := by cases w <;> rfl
  right_inv s := by rcases s with ⟨⟩ | (u | ⟨v, q⟩) <;> rfl

private instance instFintypeWire {ι β : Type*} (t : Cslib.DecisionTree ι β) :
    Fintype (Wire t) :=
  Fintype.ofEquiv _ (wireEquiv t).symm

private instance instDecidableEqWire {ι β : Type*} (t : Cslib.DecisionTree ι β) :
    DecidableEq (Wire t) :=
  Equiv.decidableEq (wireEquiv t)

private abbrev WireSpace {ι β : Type*} (t : Cslib.DecisionTree ι β) : Type :=
  EuclideanSpace ℂ (Wire t)

private theorem sum_wire {ι β M : Type*} [AddCommMonoid M] {t : Cslib.DecisionTree ι β}
    (g : Wire t → M) :
    (∑ w : Wire t, g w) =
      g .root + (∑ u : LeafVertex t, g (.leaf u)) +
        ∑ v : InternalVertex t, ∑ q : Bool, g (.edge v q) := by
  rw [Fintype.sum_equiv (wireEquiv t) g (fun s ↦ g ((wireEquiv t).symm s))
    (fun w ↦ congrArg g ((wireEquiv t).symm_apply_apply w).symm)]
  simp [wireEquiv, Fintype.sum_sum_type, Fintype.sum_prod_type, add_assoc]

/-- Boundary-augmented NBSP coboundary operator `K* : 𝒱 → WireSpace t` with boundary weight `w₀`. -/
private noncomputable def kStar {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) : TreeInputSpace t →ₗ[ℂ] WireSpace t where
  toFun η := WithLp.toLp 2 fun
    | .root => ((Real.sqrt w₀ : ℝ) : ℂ) * η.ofLp (rootVertex t)
    | .leaf u => ((Real.sqrt w₀ : ℝ) : ℂ) * η.ofLp u.toVertex
    | .edge v q =>
        ((Real.sqrt (edgeWeight (c.color v q) (blackStreak c v.toVertex)) : ℝ) : ℂ) *
          (η.ofLp v.toVertex - η.ofLp (child v q))
  map_add' η₁ η₂ := by
    ext w
    cases w <;> simp only [PiLp.add_apply] <;> ring
  map_smul' a η := by
    ext w
    cases w <;> simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

@[simp] private theorem kStar_root {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) (η : TreeInputSpace t) :
    (kStar c w₀ η).ofLp .root = ((Real.sqrt w₀ : ℝ) : ℂ) * η.ofLp (rootVertex t) :=
  rfl

@[simp] private theorem kStar_leaf {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) (η : TreeInputSpace t) (u : LeafVertex t) :
    (kStar c w₀ η).ofLp (.leaf u) = ((Real.sqrt w₀ : ℝ) : ℂ) * η.ofLp u.toVertex :=
  rfl

@[simp] private theorem kStar_edge {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) (η : TreeInputSpace t) (v : InternalVertex t) (q : Bool) :
    (kStar c w₀ η).ofLp (.edge v q) =
      ((Real.sqrt (edgeWeight (c.color v q) (blackStreak c v.toVertex)) : ℝ) : ℂ) *
        (η.ofLp v.toVertex - η.ofLp (child v q)) :=
  rfl

/-- Input-dependent reflection `wireOracle x` fixing boundary wires and available edges
(`q = x_{J(v)}`) and negating unavailable edges (`q ≠ x_{J(v)}`). -/
private noncomputable def wireOracle {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (x : ι → Bool) : WireSpace t ≃ₗᵢ[ℂ] WireSpace t where
  toFun φ := WithLp.toLp 2 fun
    | .root => φ.ofLp .root
    | .leaf u => φ.ofLp (.leaf u)
    | .edge v q => (if q == x (queryIndex v) then (1 : ℂ) else -1) * φ.ofLp (.edge v q)
  invFun φ := WithLp.toLp 2 fun
    | .root => φ.ofLp .root
    | .leaf u => φ.ofLp (.leaf u)
    | .edge v q => (if q == x (queryIndex v) then (1 : ℂ) else -1) * φ.ofLp (.edge v q)
  left_inv φ := by
    ext w
    cases w with
    | root => rfl
    | leaf _ => rfl
    | edge v q =>
      by_cases h : q = x (queryIndex v) <;> simp [h]
  right_inv φ := by
    ext w
    cases w with
    | root => rfl
    | leaf _ => rfl
    | edge v q =>
      by_cases h : q = x (queryIndex v) <;> simp [h]
  map_add' φ₁ φ₂ := by
    ext w
    cases w <;> simp only [PiLp.add_apply]
    ring
  map_smul' a φ := by
    ext w
    cases w <;> simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  norm_map' φ := by
    have hsq : ‖(WithLp.toLp 2 (fun
        | .root => φ.ofLp .root
        | .leaf u => φ.ofLp (.leaf u)
        | .edge v q => (if q == x (queryIndex v) then (1 : ℂ) else -1) * φ.ofLp (.edge v q)) :
          WireSpace t)‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_wire, sum_wire]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [norm_mul]
      cases q == x (queryIndex v) <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Single step `walkStep c w₀ x = wireOracle x ∘ (range (kStar c w₀))ᗮ.reflection` of the
two-reflection quantum walk. -/
private noncomputable def walkStep {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) (x : ι → Bool) : WireSpace t ≃ₗᵢ[ℂ] WireSpace t :=
  (LinearMap.range (kStar c w₀))ᗮ.reflection.trans (wireOracle x)

/-! ### Exact `1`-eigenvector and dual voltage witness -/

/-- Exact `+1`-eigenvector `fixedVec` of `walkStep c w₀ x` supported on `.root`,
`.leaf (evalLeaf t x)`, and the available edges along `P_x`. -/
private noncomputable def fixedVec {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) (x : ι → Bool) : WireSpace t :=
  WithLp.toLp 2 fun
    | .root => (((Real.sqrt w₀)⁻¹ : ℝ) : ℂ)
    | .leaf u => if u = evalLeaf t x then -(((Real.sqrt w₀)⁻¹ : ℝ) : ℂ) else 0
    | .edge v q =>
        if onPath t x v.toVertex && (q == x (queryIndex v)) then
          -(((Real.sqrt (edgeWeight (c.color v q) (blackStreak c v.toVertex)))⁻¹ : ℝ) : ℂ)
        else 0

private theorem star_ofReal_complex (r : ℝ) : star (r : ℂ) = (r : ℂ) :=
  Complex.conj_ofReal r

private theorem fixedVec_mem_orthogonal {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) {w₀ : ℝ} (hw₀ : 0 < w₀) (x : ι → Bool) :
    fixedVec c w₀ x ∈ (LinearMap.range (kStar c w₀))ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨η, rfl⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sum_wire]
  simp only [Pi.star_apply]
  have hsw₀ : (Real.sqrt w₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw₀).ne'
  have hroot : (fixedVec c w₀ x).ofLp .root * star ((kStar c w₀ η).ofLp .root) =
      star (η.ofLp (rootVertex t)) := by
    simp only [kStar_root, fixedVec, star_mul', star_ofReal_complex, Complex.ofReal_inv]
    linear_combination star (η.ofLp (rootVertex t)) * inv_mul_cancel₀ hsw₀
  have hleaf : (∑ u : LeafVertex t,
      (fixedVec c w₀ x).ofLp (.leaf u) * star ((kStar c w₀ η).ofLp (.leaf u))) =
      -star (η.ofLp (evalLeaf t x).toVertex) := by
    rw [Finset.sum_eq_single (evalLeaf t x)]
    · simp only [kStar_leaf, fixedVec, ↓reduceIte, star_mul', star_ofReal_complex,
        Complex.ofReal_inv]
      linear_combination -star (η.ofLp (evalLeaf t x).toVertex) * inv_mul_cancel₀ hsw₀
    · intro u _ hne
      simp [fixedVec, hne]
    · intro habs
      exact False.elim (habs (Finset.mem_univ _))
  have hedge : (∑ v : InternalVertex t, ∑ q : Bool,
      (fixedVec c w₀ x).ofLp (.edge v q) * star ((kStar c w₀ η).ofLp (.edge v q))) =
      -(star (η.ofLp (rootVertex t)) - star (η.ofLp (evalLeaf t x).toVertex)) := by
    have hpath := sum_onPath_sub_child t x (fun w ↦ star (η.ofLp w))
    rw [Finset.sum_filter] at hpath
    have hneg := congrArg Neg.neg hpath.symm
    rw [← Finset.sum_neg_distrib] at hneg
    rw [hneg]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_bool]
    cases hp : onPath t x v.toVertex
    · simp [fixedVec, hp]
    · have hse (q : Bool) :
          (Real.sqrt (edgeWeight (c.color v q) (blackStreak c v.toVertex)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (edgeWeight_pos _ _)).ne'
      cases hx : x (queryIndex v)
      · have hf1 : (fixedVec c w₀ x).ofLp (.edge v true) = 0 := by simp [fixedVec, hp, hx]
        have hf0 : (fixedVec c w₀ x).ofLp (.edge v false) =
            -(((Real.sqrt (edgeWeight (c.color v false) (blackStreak c v.toVertex)))⁻¹ : ℝ) : ℂ) :=
          by simp [fixedVec, hp, hx]
        rw [hf1, hf0, zero_mul, zero_add, kStar_edge]
        dsimp only
        simp only [↓reduceIte, star_mul', star_sub, star_ofReal_complex, Complex.ofReal_inv]
        linear_combination
          -(star (η.ofLp v.toVertex) - star (η.ofLp (child v false))) * inv_mul_cancel₀ (hse false)
      · have hf0 : (fixedVec c w₀ x).ofLp (.edge v false) = 0 := by simp [fixedVec, hp, hx]
        have hf1 : (fixedVec c w₀ x).ofLp (.edge v true) =
            -(((Real.sqrt (edgeWeight (c.color v true) (blackStreak c v.toVertex)))⁻¹ : ℝ) : ℂ) :=
          by simp [fixedVec, hp, hx]
        rw [hf0, hf1, zero_mul, add_zero, kStar_edge]
        dsimp only
        simp only [↓reduceIte, star_mul', star_sub, star_ofReal_complex, Complex.ofReal_inv]
        linear_combination
          -(star (η.ofLp v.toVertex) - star (η.ofLp (child v true))) * inv_mul_cancel₀ (hse true)
  rw [hroot, hleaf, hedge]
  ring

private theorem walkStep_fixedVec {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) {w₀ : ℝ} (hw₀ : 0 < w₀) (x : ι → Bool) :
    walkStep c w₀ x (fixedVec c w₀ x) = fixedVec c w₀ x := by
  simp only [walkStep, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_mem_subspace_eq_self (fixedVec_mem_orthogonal c hw₀ x)]
  ext w
  cases w with
  | root => rfl
  | leaf _ => rfl
  | edge v q =>
    simp only [wireOracle, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, fixedVec]
    cases q == x (queryIndex v) <;> simp

/-- Tree potential `potValAux` along `P_x` with boundary value `w₀⁻¹` at `evalLeaf t x`, step
`(edgeWeight ...)⁻¹` across each edge of `P_x`, and `0` off `P_x`. -/
private noncomputable def potValAux {ι β : Type*} :
    {t : Cslib.DecisionTree ι β} → GColoring t → ℝ → ℕ → (ι → Bool) → Vertex t → ℝ
  | .leaf _, _, w₀, _, _, () => w₀⁻¹
  | .node i t₀ t₁, c, w₀, acc, x, none =>
      (edgeWeight (c.color none (x i)) acc)⁻¹ +
        if x i then
          potValAux c.right w₀
            (match c.color none true with | .black => acc + 1 | .red => 0) x (rootVertex t₁)
        else
          potValAux c.left w₀
            (match c.color none false with | .black => acc + 1 | .red => 0) x (rootVertex t₀)
  | .node i _ _, c, w₀, acc, x, some (.inl v₀) =>
      if !x i then
        potValAux c.left w₀
          (match c.color none false with | .black => acc + 1 | .red => 0) x v₀
      else 0
  | .node i _ _, c, w₀, acc, x, some (.inr v₁) =>
      if x i then
        potValAux c.right w₀
          (match c.color none true with | .black => acc + 1 | .red => 0) x v₁
      else 0

private noncomputable def potVal {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) (x : ι → Bool) (w : Vertex t) : ℝ :=
  potValAux c w₀ 0 x w

private theorem potValAux_eq_zero_of_not_onPath {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) (acc : ℕ) (x : ι → Bool) {w : Vertex t}
    (hw : onPath t x w = false) : potValAux c w₀ acc x w = 0 := by
  induction t generalizing acc with
  | leaf _ => simp at hw
  | node i t₀ t₁ ih₀ ih₁ =>
    rcases w with _ | (v₀ | v₁)
    · simp at hw
    · simp only [onPath_node_some_inl, Bool.and_eq_false_imp] at hw
      simp only [potValAux]
      cases hx : x i
      · simp [ih₀ c.left _ (hw (by simp [hx]))]
      · simp
    · simp only [onPath_node_some_inr, Bool.and_eq_false_imp] at hw
      simp only [potValAux]
      cases hx : x i
      · simp
      · simp [ih₁ c.right _ (hw hx)]

private theorem potValAux_leafVertex {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) (acc : ℕ) (x : ι → Bool) (u : LeafVertex t) :
    potValAux c w₀ acc x u.toVertex = if u = evalLeaf t x then w₀⁻¹ else 0 := by
  induction t generalizing acc with
  | leaf _ => cases u; rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    let u' : LeafVertex t₀ ⊕ LeafVertex t₁ := u
    have hiff : (u = evalLeaf (.node i t₀ t₁) x) ↔
        (u' = if x i = true then Sum.inr (evalLeaf t₁ x) else Sum.inl (evalLeaf t₀ x)) := Iff.rfl
    rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    change potValAux c w₀ acc x (LeafVertex.toVertex (t := .node i t₀ t₁) u') = _
    rcases u' with u₀ | u₁ <;> cases hx : x i <;>
      simp [potValAux, hx, ih₀ c.left, ih₁ c.right]

private theorem potValAux_sub_child {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) (acc : ℕ) (x : ι → Bool) (v : InternalVertex t)
    (hp : onPath t x v.toVertex = true) :
    potValAux c w₀ acc x v.toVertex - potValAux c w₀ acc x (child v (x (queryIndex v))) =
      (edgeWeight (c.color v (x (queryIndex v))) (blackStreakAux c acc v.toVertex))⁻¹ := by
  induction t generalizing acc with
  | leaf _ => exact v.elim
  | node i t₀ t₁ ih₀ ih₁ =>
    rcases v with _ | (v₀ | v₁)
    · cases hx : x i <;>
        simp [potValAux, hx]
    · simp only [InternalVertex.toVertex_some_inl, onPath_node_some_inl, Bool.and_eq_true] at hp
      have hx : x i = false := by cases h : x i <;> simp_all
      let acc' := match c.color none false with | .black => acc + 1 | .red => 0
      have h1 : potValAux c w₀ acc x (some (Sum.inl v₀.toVertex)) =
          potValAux c.left w₀ acc' x v₀.toVertex := by simp [potValAux, hx, acc']
      have h2 : potValAux c w₀ acc x
          (child (t := .node i t₀ t₁) (some (Sum.inl v₀))
            (x (queryIndex (t := .node i t₀ t₁) (some (Sum.inl v₀))))) =
          potValAux c.left w₀ acc' x (child v₀ (x (queryIndex v₀))) := by
        simp [potValAux, hx, acc']
      change potValAux c w₀ acc x (some (Sum.inl v₀.toVertex)) -
        potValAux c w₀ acc x
          (child (t := .node i t₀ t₁) (some (Sum.inl v₀))
            (x (queryIndex (t := .node i t₀ t₁) (some (Sum.inl v₀))))) = _
      rw [h1, h2]
      exact ih₀ c.left acc' v₀ hp.2
    · simp only [InternalVertex.toVertex_some_inr, onPath_node_some_inr, Bool.and_eq_true] at hp
      let acc' := match c.color none true with | .black => acc + 1 | .red => 0
      have h1 : potValAux c w₀ acc x (some (Sum.inr v₁.toVertex)) =
          potValAux c.right w₀ acc' x v₁.toVertex := by simp [potValAux, hp.1, acc']
      have h2 : potValAux c w₀ acc x
          (child (t := .node i t₀ t₁) (some (Sum.inr v₁))
            (x (queryIndex (t := .node i t₀ t₁) (some (Sum.inr v₁))))) =
          potValAux c.right w₀ acc' x (child v₁ (x (queryIndex v₁))) := by
        simp [potValAux, hp.1, acc']
      change potValAux c w₀ acc x (some (Sum.inr v₁.toVertex)) -
        potValAux c w₀ acc x
          (child (t := .node i t₀ t₁) (some (Sum.inr v₁))
            (x (queryIndex (t := .node i t₀ t₁) (some (Sum.inr v₁))))) = _
      rw [h1, h2]
      exact ih₁ c.right acc' v₁ hp.2

private theorem potValAux_bounds {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) {w₀ : ℝ} (hw₀ : 0 < w₀) (acc : ℕ) (x : ι → Bool) (w : Vertex t) :
    0 ≤ potValAux c w₀ acc x w ∧ potValAux c w₀ acc x w ≤ potValAux c w₀ acc x (rootVertex t) := by
  induction t generalizing acc with
  | leaf _ =>
    cases w
    exact ⟨inv_nonneg.mpr hw₀.le, le_rfl⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    have hpos : 0 ≤ (edgeWeight (c.color none (x i)) acc)⁻¹ :=
      inv_nonneg.mpr (edgeWeight_pos _ _).le
    have hroot_eq : rootVertex (.node i t₀ t₁) = none := rfl
    let acc₀ := match c.color none false with | .black => acc + 1 | .red => 0
    let acc₁ := match c.color none true with | .black => acc + 1 | .red => 0
    rcases w with _ | (v₀ | v₁)
    · rw [hroot_eq]
      refine ⟨?_, le_rfl⟩
      cases hx : x i
      · have h0 := (ih₀ c.left acc₀ (rootVertex t₀)).1
        rw [hx] at hpos
        simp only [potValAux, hx, Bool.false_eq_true, ↓reduceIte]
        linarith
      · have h1 := (ih₁ c.right acc₁ (rootVertex t₁)).1
        rw [hx] at hpos
        simp only [potValAux, hx, ↓reduceIte]
        linarith
    · rw [hroot_eq]
      cases hx : x i
      · obtain ⟨h1, h2⟩ := ih₀ c.left acc₀ v₀
        rw [hx] at hpos
        simp only [potValAux, hx, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        exact ⟨h1, by linarith⟩
      · obtain ⟨h1, _⟩ := ih₁ c.right acc₁ (rootVertex t₁)
        rw [hx] at hpos
        simp only [potValAux, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨le_rfl, by linarith⟩
    · rw [hroot_eq]
      cases hx : x i
      · obtain ⟨h1, _⟩ := ih₀ c.left acc₀ (rootVertex t₀)
        rw [hx] at hpos
        simp only [potValAux, hx, Bool.false_eq_true, ↓reduceIte]
        exact ⟨le_rfl, by linarith⟩
      · obtain ⟨h1, h2⟩ := ih₁ c.right acc₁ v₁
        rw [hx] at hpos
        simp only [potValAux, hx, ↓reduceIte]
        exact ⟨h1, by linarith⟩

private theorem potVal_rootVertex {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) (x : ι → Bool) :
    potVal c w₀ x (rootVertex t) = w₀⁻¹ + wsizePos c x := by
  have htel := sum_onPath_sub_child t x (potVal c w₀ x)
  have hleaf : potVal c w₀ x (evalLeaf t x).toVertex = w₀⁻¹ := by
    simpa [potVal] using potValAux_leafVertex c w₀ 0 x (evalLeaf t x)
  have hsum : (∑ v : InternalVertex t with onPath t x v.toVertex = true,
      (potVal c w₀ x v.toVertex - potVal c w₀ x (child v (x (queryIndex v))))) = wsizePos c x := by
    rw [wsizePos_eq_sum_onPath]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact potValAux_sub_child c w₀ 0 x v (Finset.mem_filter.mp hv).2
  linarith

/-- Normalization scalar `scaleC = (√w₀ * (2 * w₀⁻¹ + wsizePos c x))⁻¹`. -/
private noncomputable def scaleC {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) (x : ι → Bool) : ℝ :=
  (Real.sqrt w₀ * (2 * w₀⁻¹ + wsizePos c x))⁻¹

/-- Dual potential vector `dualWitness c w₀ x = (scaleC / 2) • potVal` in `TreeInputSpace t`. -/
private noncomputable def dualWitness {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) (w₀ : ℝ) (x : ι → Bool) : TreeInputSpace t :=
  WithLp.toLp 2 fun w ↦ (((scaleC c w₀ x / 2) * potVal c w₀ x w : ℝ) : ℂ)

/-- Fundamental telescoping identity
`(I - walkStep) (kStar dualWitness) = |root⟩ - scaleC • fixedVec`. -/
private theorem sub_walkStep_kStar_dualWitness {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) {w₀ : ℝ} (hw₀ : 0 < w₀) (x : ι → Bool) :
    kStar c w₀ (dualWitness c w₀ x) - walkStep c w₀ x (kStar c w₀ (dualWitness c w₀ x)) =
      Cslib.Quantum.ket Wire.root - (scaleC c w₀ x : ℂ) • fixedVec c w₀ x := by
  have hmem : kStar c w₀ (dualWitness c w₀ x) ∈ LinearMap.range (kStar c w₀) :=
    ⟨dualWitness c w₀ x, rfl⟩
  rw [walkStep, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg hmem, map_neg, sub_neg_eq_add]
  have hsw₀ : Real.sqrt w₀ ≠ 0 := (Real.sqrt_pos.mpr hw₀).ne'
  have hdenom : 2 * w₀⁻¹ + wsizePos c x ≠ 0 := by
    have := wsizePos_nonneg c x
    positivity
  have h2pos : 2 + w₀ * wsizePos c x ≠ 0 := by
    have := wsizePos_nonneg c x
    positivity
  ext w
  cases w with
  | root =>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, wireOracle,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      kStar_root, dualWitness, potVal_rootVertex, Cslib.Quantum.ket_apply,
      ↓reduceIte, fixedVec, smul_eq_mul]
    norm_cast
    rw [scaleC]
    field_simp [hsw₀, hdenom, hw₀.ne', h2pos]
    rw [Real.sq_sqrt hw₀.le]
    field_simp [h2pos]
    ring
  | leaf u =>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, wireOracle,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      kStar_leaf, dualWitness, potVal, potValAux_leafVertex,
      Cslib.Quantum.ket_apply, reduceCtorEq, ↓reduceIte, fixedVec, smul_eq_mul]
    by_cases hu : u = evalLeaf t x
    · subst hu
      simp only [↓reduceIte]
      norm_cast
      field_simp [hw₀.ne', hsw₀]
      rw [Real.sq_sqrt hw₀.le]
      ring
    · simp [hu]
  | edge v q =>
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, wireOracle,
      LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      kStar_edge, dualWitness, Cslib.Quantum.ket_apply, reduceCtorEq, ↓reduceIte,
      fixedVec, smul_eq_mul]
    cases hq : (q == x (queryIndex v))
    · simp
    · have hqeq : q = x (queryIndex v) := beq_iff_eq.mp hq
      subst hqeq
      cases hp : onPath t x v.toVertex
      · have hc0 : onPath t x (child v (x (queryIndex v))) = false := by
          simp [onPath_child, hp]
        have hv0 : potVal c w₀ x v.toVertex = 0 := potValAux_eq_zero_of_not_onPath c w₀ 0 x hp
        have hch0 : potVal c w₀ x (child v (x (queryIndex v))) = 0 :=
          potValAux_eq_zero_of_not_onPath c w₀ 0 x hc0
        simp [hv0, hch0]
      · simp only [Bool.and_self, ↓reduceIte, one_mul, mul_neg, sub_neg_eq_add]
        have hsub : potVal c w₀ x v.toVertex - potVal c w₀ x (child v (x (queryIndex v))) =
            (edgeWeight (c.color v (x (queryIndex v))) (blackStreak c v.toVertex))⁻¹ :=
          potValAux_sub_child c w₀ 0 x v hp
        have hepos := edgeWeight_pos (c.color v (x (queryIndex v))) (blackStreak c v.toVertex)
        have hse : Real.sqrt (edgeWeight (c.color v (x (queryIndex v)))
            (blackStreak c v.toVertex)) ≠ 0 := (Real.sqrt_pos.mpr hepos).ne'
        norm_cast
        rw [← mul_sub, hsub]
        field_simp [hepos.ne', hse]
        rw [Real.sq_sqrt hepos.le]
        ring

/-- Norm bound `‖kStar c w₀ (dualWitness c w₀ x)‖ ≤ R + 1` whenever `0 ≤ R`, `wsizePos c x ≤ R`,
and `w₀ = (4 * (R + 1))⁻¹`. -/
private theorem norm_kStar_dualWitness_le {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) {R : ℝ} (hR0 : 0 ≤ R) {x : ι → Bool} (hw : wsizePos c x ≤ R) :
    ‖kStar c ((4 * (R + 1))⁻¹) (dualWitness c ((4 * (R + 1))⁻¹) x)‖ ≤ R + 1 := by
  set w₀ : ℝ := (4 * (R + 1))⁻¹
  have hw₀ : 0 < w₀ := by positivity
  have hsw₀ : 0 < Real.sqrt w₀ := Real.sqrt_pos.mpr hw₀
  have hwpos0 := wsizePos_nonneg c x
  have hsc0 : 0 ≤ scaleC c w₀ x := by rw [scaleC]; positivity
  have hsc_mul : scaleC c w₀ x * (2 * w₀⁻¹ + wsizePos c x) = (Real.sqrt w₀)⁻¹ := by
    rw [scaleC]
    field_simp [hsw₀.ne', show 2 * w₀⁻¹ + wsizePos c x ≠ 0 by positivity]
  have hy_bound (w : Vertex t) :
      0 ≤ scaleC c w₀ x / 2 * potVal c w₀ x w ∧
        scaleC c w₀ x / 2 * potVal c w₀ x w ≤ (2 * Real.sqrt w₀)⁻¹ := by
    obtain ⟨hp1, hp2⟩ := potValAux_bounds c hw₀ 0 x w
    change 0 ≤ potVal c w₀ x w at hp1
    change potVal c w₀ x w ≤ potVal c w₀ x (rootVertex t) at hp2
    rw [potVal_rootVertex] at hp2
    refine ⟨by positivity, ?_⟩
    have hle : potVal c w₀ x w ≤ 2 * w₀⁻¹ + wsizePos c x := by
      have : 0 ≤ w₀⁻¹ := by positivity
      linarith
    calc
      scaleC c w₀ x / 2 * potVal c w₀ x w
          ≤ scaleC c w₀ x / 2 * (2 * w₀⁻¹ + wsizePos c x) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (Real.sqrt w₀)⁻¹ / 2 := by linarith [hsc_mul]
      _ = (2 * Real.sqrt w₀)⁻¹ := by ring
  have hsq_bound (w : Vertex t) :
      (scaleC c w₀ x / 2 * potVal c w₀ x w) ^ 2 ≤ R + 1 := by
    obtain ⟨hb0, hb1⟩ := hy_bound w
    calc
      (scaleC c w₀ x / 2 * potVal c w₀ x w) ^ 2 ≤ ((2 * Real.sqrt w₀)⁻¹) ^ 2 :=
        pow_le_pow_left₀ hb0 hb1 2
      _ = (4 * w₀)⁻¹ := by
        rw [inv_pow, mul_pow, Real.sq_sqrt hw₀.le]
        ring
      _ = R + 1 := by
        simp only [w₀]
        field_simp [show R + 1 ≠ 0 by positivity]
  have hsq : ‖kStar c w₀ (dualWitness c w₀ x)‖ ^ 2 ≤ (R + 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_wire]
    have hroot : ‖(kStar c w₀ (dualWitness c w₀ x)).ofLp .root‖ ^ 2 ≤ 1 / 4 := by
      simp only [kStar_root, dualWitness, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hw₀.le]
      have h1 := hsq_bound (rootVertex t)
      have hw0_mul : w₀ * (R + 1) = 1 / 4 := by
        simp only [w₀]; field_simp [show R + 1 ≠ 0 by positivity]
      nlinarith
    have hleaf : (∑ u : LeafVertex t,
        ‖(kStar c w₀ (dualWitness c w₀ x)).ofLp (.leaf u)‖ ^ 2) ≤ 1 / 4 := by
      have hle_single : (∑ u : LeafVertex t,
          ‖(kStar c w₀ (dualWitness c w₀ x)).ofLp (.leaf u)‖ ^ 2) =
          ‖(kStar c w₀ (dualWitness c w₀ x)).ofLp (.leaf (evalLeaf t x))‖ ^ 2 := by
        rw [Finset.sum_eq_single (evalLeaf t x)]
        · intro u _ hne
          simp [kStar_leaf, dualWitness, potVal, potValAux_leafVertex, hne]
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      rw [hle_single]
      simp only [kStar_leaf, dualWitness, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hw₀.le]
      have h1 := hsq_bound (evalLeaf t x).toVertex
      have hw0_mul : w₀ * (R + 1) = 1 / 4 := by
        simp only [w₀]; field_simp [show R + 1 ≠ 0 by positivity]
      nlinarith
    have hedge : (∑ v : InternalVertex t, ∑ q : Bool,
        ‖(kStar c w₀ (dualWitness c w₀ x)).ofLp (.edge v q)‖ ^ 2) ≤
        (scaleC c w₀ x / 2) ^ 2 * wsizePos c x + (R + 1) * wsizeNeg c x := by
      rw [wsizePos_eq_sum_onPath, wsizeNeg_eq_sum_onPath, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [Fintype.sum_bool]
      cases hp : onPath t x v.toVertex
      · have hchf : onPath t x (child v false) = false := by simp [onPath_child, hp]
        have hcht : onPath t x (child v true) = false := by simp [onPath_child, hp]
        simp [kStar_edge, dualWitness, potVal,
          potValAux_eq_zero_of_not_onPath c w₀ 0 x hp,
          potValAux_eq_zero_of_not_onPath c w₀ 0 x hchf,
          potValAux_eq_zero_of_not_onPath c w₀ 0 x hcht]
      · have hopen : ‖(kStar c w₀ (dualWitness c w₀ x)).ofLp (.edge v (x (queryIndex v)))‖ ^ 2 =
            (scaleC c w₀ x / 2) ^ 2 *
              (edgeWeight (c.color v (x (queryIndex v))) (blackStreak c v.toVertex))⁻¹ := by
          have hsub : potVal c w₀ x v.toVertex - potVal c w₀ x (child v (x (queryIndex v))) =
              (edgeWeight (c.color v (x (queryIndex v))) (blackStreak c v.toVertex))⁻¹ :=
            potValAux_sub_child c w₀ 0 x v hp
          have hepos := edgeWeight_pos (c.color v (x (queryIndex v))) (blackStreak c v.toVertex)
          simp only [kStar_edge, dualWitness, ← Complex.ofReal_sub,
            ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
            Real.sq_sqrt hepos.le]
          rw [← mul_sub, hsub, mul_pow]
          field_simp [hepos.ne']
        have hclosed : ‖(kStar c w₀ (dualWitness c w₀ x)).ofLp (.edge v (!x (queryIndex v)))‖ ^ 2 ≤
            (R + 1) * edgeWeight (c.color v (!x (queryIndex v))) (blackStreak c v.toVertex) := by
          have hch0 : onPath t x (child v (!x (queryIndex v))) = false := by
            simp [onPath_child, hp]
          have hpch0 : potVal c w₀ x (child v (!x (queryIndex v))) = 0 :=
            potValAux_eq_zero_of_not_onPath c w₀ 0 x hch0
          have hepos := edgeWeight_pos (c.color v (!x (queryIndex v))) (blackStreak c v.toVertex)
          simp only [kStar_edge, dualWitness, hpch0, mul_zero, Complex.ofReal_zero, sub_zero,
            ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
            Real.sq_sqrt hepos.le]
          nlinarith [hsq_bound v.toVertex]
        cases hx : x (queryIndex v)
        · simp only [hx, Bool.not_false, ↓reduceIte] at hopen hclosed ⊢
          linarith
        · simp only [hx, Bool.not_true, ↓reduceIte] at hopen hclosed ⊢
          linarith
    have hsc_le : scaleC c w₀ x ≤ Real.sqrt w₀ / 2 := by
      rw [scaleC]
      have hle : Real.sqrt w₀ * (2 * w₀⁻¹) ≤ Real.sqrt w₀ * (2 * w₀⁻¹ + wsizePos c x) :=
        mul_le_mul_of_nonneg_left (by linarith) hsw₀.le
      have heq : (Real.sqrt w₀ * (2 * w₀⁻¹))⁻¹ = Real.sqrt w₀ / 2 := by
        field_simp [hw₀.ne', hsw₀.ne']
        rw [Real.sq_sqrt hw₀.le]
      exact (inv_anti₀ (by positivity) hle).trans_eq heq
    have hopen_tot : (scaleC c w₀ x / 2) ^ 2 * wsizePos c x ≤ 1 / 4 := by
      have h1 : (scaleC c w₀ x / 2) ^ 2 ≤ w₀ / 16 := by
        have h2 : scaleC c w₀ x / 2 ≤ Real.sqrt w₀ / 4 := by linarith
        calc
          (scaleC c w₀ x / 2) ^ 2 ≤ (Real.sqrt w₀ / 4) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h2 2
          _ = w₀ / 16 := by rw [div_pow, Real.sq_sqrt hw₀.le]; ring
      calc
        (scaleC c w₀ x / 2) ^ 2 * wsizePos c x ≤ (w₀ / 16) * R :=
          mul_le_mul h1 hw hwpos0 (by positivity)
        _ ≤ (w₀ / 16) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 / 64 := by simp only [w₀]; field_simp [show R + 1 ≠ 0 by positivity]; ring
        _ ≤ 1 / 4 := by norm_num
    rw [← wsizePos_eq_wsizeNeg] at hedge
    have hclosed_tot : (R + 1) * wsizePos c x ≤ (R + 1) * R :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Lower bound `4 / 9 ≤ scaleC * (√w₀)⁻¹` on the true-leaf amplitude of `scaleC • fixedVec`. -/
private theorem four_div_nine_le_trueLeaf_amp {ι β : Type*} {t : Cslib.DecisionTree ι β}
    (c : GColoring t) {R : ℝ} (hR0 : 0 ≤ R) {x : ι → Bool} (hw : wsizePos c x ≤ R) :
    (4 / 9 : ℝ) ≤
      scaleC c ((4 * (R + 1))⁻¹) x * (Real.sqrt ((4 * (R + 1))⁻¹))⁻¹ := by
  set w₀ : ℝ := (4 * (R + 1))⁻¹
  have hw₀ : 0 < w₀ := by positivity
  have hsw₀ : 0 < Real.sqrt w₀ := Real.sqrt_pos.mpr hw₀
  have hId : scaleC c w₀ x * (Real.sqrt w₀)⁻¹ = (2 + w₀ * wsizePos c x)⁻¹ := by
    rw [scaleC]
    field_simp [hw₀.ne', hsw₀.ne', show 2 * w₀⁻¹ + wsizePos c x ≠ 0 by
      have := wsizePos_nonneg c x; positivity]
    rw [Real.sq_sqrt hw₀.le]
  rw [hId]
  have hw_prod : w₀ * wsizePos c x ≤ 1 / 4 := by
    calc
      w₀ * wsizePos c x ≤ w₀ * R := mul_le_mul_of_nonneg_left hw hw₀.le
      _ ≤ w₀ * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) hw₀.le
      _ = 1 / 4 := by simp only [w₀]; field_simp [show R + 1 ≠ 0 by positivity]
  have hpos : 0 < 2 + w₀ * wsizePos c x := by
    have := wsizePos_nonneg c x
    positivity
  rw [le_inv_comm₀ (by norm_num) hpos]
  linarith

/-! ### Query-model realization of `walkStep` -/

private def wireIdx {n : ℕ} {β : Type*} (hn : 0 < n) {t : Cslib.DecisionTree (Fin n) β} :
    Wire t → Fin n
  | .root => ⟨0, hn⟩
  | .leaf _ => ⟨0, hn⟩
  | .edge v _ => queryIndex v

private def wireCtrl {n : ℕ} {β : Type*} {t : Cslib.DecisionTree (Fin n) β} : Wire t → Bool
  | .root => false
  | .leaf _ => false
  | .edge _ _ => true

private noncomputable def embWire {n : ℕ} {β : Type*} (hn : 0 < n)
    {t : Cslib.DecisionTree (Fin n) β} :
    WireSpace t →ₗᵢ[ℂ] Cslib.Quantum.State n (Wire t) where
  toFun φ := WithLp.toLp 2 fun (i, b, w) ↦
    if i = wireIdx hn w ∧ b = wireCtrl w then φ.ofLp w else 0
  map_add' φ₁ φ₂ := by
    ext ⟨i, b, w⟩
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' a φ := by
    ext ⟨i, b, w⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' φ := by
    have hsq : ‖(WithLp.toLp 2 (fun (i, b, w) ↦
        if i = wireIdx hn w ∧ b = wireCtrl w then φ.ofLp w else 0) :
          Cslib.Quantum.State n (Wire t))‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_eq_single (wireCtrl w)]
      · rw [Finset.sum_eq_single (wireIdx hn w)]
        · simp
        · intro i _ hi; simp [hi]
        · intro habs; exact False.elim (habs (Finset.mem_univ _))
      · intro b _ hb; simp [hb]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def qSignIso {n : ℕ} {β : Type*} {t : Cslib.DecisionTree (Fin n) β} :
    Cslib.Quantum.State n (Wire t) →ₗᵢ[ℂ] Cslib.Quantum.State n (Wire t) where
  toFun Ψ := WithLp.toLp 2 fun (i, b, w) ↦
    (match w with | .edge _ true => (-1 : ℂ) | _ => 1) * Ψ.ofLp (i, b, w)
  map_add' Ψ₁ Ψ₂ := by
    ext ⟨i, b, w⟩; simp only [PiLp.add_apply]; ring
  map_smul' a Ψ := by
    ext ⟨i, b, w⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' Ψ := by
    have hsq : ‖(WithLp.toLp 2 (fun (i, b, w) ↦
        (match w with | .edge _ true => (-1 : ℂ) | _ => 1) * Ψ.ofLp (i, b, w)) :
          Cslib.Quantum.State n (Wire t))‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun ⟨i, b, w⟩ _ ↦ ?_
      simp only [norm_mul]
      rcases w with _ | _ | ⟨_, _ | _⟩ <;> simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem qSignIso_phaseOracle_embWire {n : ℕ} {β : Type*} (hn : 0 < n)
    {t : Cslib.DecisionTree (Fin n) β} (x : Cslib.BitString n) (φ : WireSpace t) :
    qSignIso (Cslib.Quantum.phaseOracle x (embWire hn φ)) = embWire hn (wireOracle x φ) := by
  ext ⟨i, b, w⟩
  simp only [qSignIso, embWire, wireOracle, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, Cslib.Quantum.phaseOracle_apply]
  rcases w with _ | u | ⟨v, q⟩
  · by_cases h : i = ⟨0, hn⟩ ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; simp [wireIdx, wireCtrl]
    · simp [wireIdx, wireCtrl, h]
  · by_cases h : i = ⟨0, hn⟩ ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; simp [wireIdx, wireCtrl]
    · simp [wireIdx, wireCtrl, h]
  · by_cases h : i = queryIndex v ∧ b = true
    · rcases h with ⟨rfl, rfl⟩
      cases q <;> cases hx : x (queryIndex v) <;> simp [wireIdx, wireCtrl, hx]
    · simp only [wireIdx, wireCtrl, h, ↓reduceIte, mul_zero]

private noncomputable def stateReflK {n : ℕ} {β : Type*} (hn : 0 < n)
    {t : Cslib.DecisionTree (Fin n) β} (c : GColoring t) (w₀ : ℝ) :
    Cslib.Quantum.State n (Wire t) →ₗᵢ[ℂ] Cslib.Quantum.State n (Wire t) :=
  ((LinearMap.range (kStar c w₀)).map (embWire hn).toLinearMap)ᗮ.reflection.toLinearIsometry

private theorem stateReflK_embWire {n : ℕ} {β : Type*} (hn : 0 < n)
    {t : Cslib.DecisionTree (Fin n) β} (c : GColoring t) (w₀ : ℝ) (φ : WireSpace t) :
    stateReflK hn c w₀ (embWire hn φ) =
      embWire hn ((LinearMap.range (kStar c w₀))ᗮ.reflection φ) := by
  set M := LinearMap.range (kStar c w₀)
  set M_st := M.map (embWire hn).toLinearMap
  set φ₁ : WireSpace t := M.starProjection φ
  set φ₂ : WireSpace t := φ - φ₁
  have hφ : φ = φ₁ + φ₂ := by simp [φ₂]
  have hmem₁ : φ₁ ∈ M := (M.orthogonalProjectionOnto φ).2
  have hmem₁_st : embWire hn φ₁ ∈ M_st := Submodule.mem_map_of_mem hmem₁
  have hmem₂ : φ₂ ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal φ
  have hmem₂_st : embWire hn φ₂ ∈ M_stᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z, hz, rfl⟩
    change inner ℂ (embWire hn z) (embWire hn φ₂) = 0
    rw [(embWire hn).inner_map_map]
    exact (Submodule.mem_orthogonal M φ₂).mp hmem₂ z hz
  have hr₁ : M_stᗮ.reflection (embWire hn φ₁) = embWire hn (Mᗮ.reflection φ₁) := by
    rw [Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg hmem₁_st,
      Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg hmem₁, map_neg]
  have hr₂ : M_stᗮ.reflection (embWire hn φ₂) = embWire hn (Mᗮ.reflection φ₂) := by
    rw [Submodule.reflection_mem_subspace_eq_self hmem₂_st,
      Submodule.reflection_mem_subspace_eq_self hmem₂]
  calc
    stateReflK hn c w₀ (embWire hn φ)
        = M_stᗮ.reflection (embWire hn (φ₁ + φ₂)) := by rw [← hφ]; rfl
    _ = M_stᗮ.reflection (embWire hn φ₁) + M_stᗮ.reflection (embWire hn φ₂) := by
        rw [map_add, map_add]
    _ = embWire hn (Mᗮ.reflection φ₁) + embWire hn (Mᗮ.reflection φ₂) := by rw [hr₁, hr₂]
    _ = embWire hn (Mᗮ.reflection φ) := by rw [← map_add, ← map_add, ← hφ]

private noncomputable def walkRunU {n : ℕ} {β : Type*} (hn : 0 < n)
    {t : Cslib.DecisionTree (Fin n) β} (c : GColoring t) (w₀ : ℝ) (s : ℕ) :
    ℕ → Cslib.Quantum.State n (Wire t) →ₗᵢ[ℂ] Cslib.Quantum.State n (Wire t) :=
  if s = 0 then fun _ ↦ LinearIsometry.id
  else fun m ↦
    if m = 0 then stateReflK hn c w₀
    else if m < s then (stateReflK hn c w₀).comp qSignIso
    else qSignIso

private theorem run_walkRunU {n : ℕ} {β : Type*} (hn : 0 < n)
    {t : Cslib.DecisionTree (Fin n) β} (c : GColoring t) (w₀ : ℝ) (x : Cslib.BitString n) (s : ℕ) :
    Cslib.Quantum.run (walkRunU hn c w₀ s) (embWire hn (Cslib.Quantum.ket Wire.root)) x s =
      embWire hn (((walkStep c w₀ x)^[s]) (Cslib.Quantum.ket Wire.root)) := by
  cases s with
  | zero =>
    simp [Cslib.Quantum.run, walkRunU]
  | succ s₀ =>
    have hpre : ∀ m ≤ s₀,
        Cslib.Quantum.run (walkRunU hn c w₀ (s₀ + 1))
          (embWire hn (Cslib.Quantum.ket Wire.root)) x m =
          embWire hn ((LinearMap.range (kStar c w₀))ᗮ.reflection
            (((walkStep c w₀ x)^[m]) (Cslib.Quantum.ket Wire.root))) := by
      intro m hm
      induction m with
      | zero =>
        simp [Cslib.Quantum.run, walkRunU, stateReflK_embWire]
      | succ m ih =>
        have hlt : m + 1 < s₀ + 1 := by omega
        have hU : walkRunU hn c w₀ (s₀ + 1) (m + 1) = (stateReflK hn c w₀).comp qSignIso := by
          simp [walkRunU, hlt]
        rw [Cslib.Quantum.run, ih (by omega), hU, LinearIsometry.coe_comp, Function.comp_apply,
          qSignIso_phaseOracle_embWire, stateReflK_embWire, Function.iterate_succ_apply']
        rfl
    rw [Cslib.Quantum.run, hpre s₀ le_rfl]
    have hUs : walkRunU hn c w₀ (s₀ + 1) (s₀ + 1) = qSignIso := by
      simp [walkRunU]
    rw [hUs, qSignIso_phaseOracle_embWire, Function.iterate_succ_apply']
    rfl

/-! ### Main Theorem 2 and corollaries -/

/-- Universal constant `16000` in the quantum query upper bound of Theorem 2 (`OIP-PRA.tex:118`). -/
def gColorWalkConstant : ℝ := 16000

theorem gColorWalkConstant_pos : 0 < gColorWalkConstant := by
  norm_num [gColorWalkConstant]

/-- **Theorem 2** (`OIP-PRA.tex:113-120`, repaired bound accounting for `T_{g, x} = 0`): given a
classical decision tree `t` with a G-coloring `c` that computes `f : {0, 1}^n → β` on promise
domain `D ⊆ {0, 1}^n`, if `repairedGColorCost c x = G_x + ∑_{g = 0}^{G_x} √(T_{g, x}) ≤ B` for
every `x ∈ D` (`0 ≤ B`), then `quantumQueryComplexity D f ≤ gColorWalkConstant * B`. -/
theorem thm_binaryClassical2quantumW {n : ℕ} {β : Type*}
    (t : Cslib.DecisionTree (Fin n) β) (c : GColoring t)
    (D : Set (Cslib.BitString n)) (f : Cslib.BitString n → β)
    (hcomp : ComputesOn t D f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ D, repairedGColorCost c x ≤ B) :
    (quantumQueryComplexity D f : ℝ) ≤ gColorWalkConstant * B := by
  classical
  by_cases hn : 0 < n
  swap
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    have halg0 : HasBoundedErrorQuantumQueryAlg D f 0 :=
      hasBoundedErrorQuantumQueryAlg_zero_of_subsingleton_image
        fun x _ y _ ↦ congrArg f (Subsingleton.elim x y)
    have hq0 : quantumQueryComplexity D f = 0 :=
      Nat.eq_zero_of_le_zero (quantumQueryComplexity_le_of_alg halg0)
    rw [hq0, Nat.cast_zero]
    exact mul_nonneg gColorWalkConstant_pos.le hB0
  by_cases hB1 : 1 ≤ B
  swap
  · have halg0 : HasBoundedErrorQuantumQueryAlg D f 0 := by
      refine hasBoundedErrorQuantumQueryAlg_zero_of_subsingleton_image fun x hx y hy ↦ ?_
      have hcost0 : repairedGColorCost c x ≤ 0 := by
        by_contra hnot
        have hpos : 0 < repairedGColorCost c x := lt_of_not_ge hnot
        have h1 := one_le_repairedGColorCost_of_pos c x hpos
        linarith [hB x hx]
      have heq0 : repairedGColorCost c x = 0 :=
        le_antisymm hcost0 (repairedGColorCost_nonneg c x)
      cases t with
      | leaf b =>
        rw [← hcomp x hx, ← hcomp y hy]
        rfl
      | node i t₀ t₁ =>
        exfalso
        have hlen : 1 ≤ (Cslib.DecisionTree.node i t₀ t₁).cost x := by
          simp
        linarith [one_le_repairedGColorCost_of_cost_pos c x hlen, hB x hx]
    have hq0 : quantumQueryComplexity D f = 0 :=
      Nat.eq_zero_of_le_zero (quantumQueryComplexity_le_of_alg halg0)
    rw [hq0, Nat.cast_zero]
    exact mul_nonneg gColorWalkConstant_pos.le hB0
  set R : ℝ := 3 * B
  have hR0 : 0 ≤ R := by positivity
  set w₀ : ℝ := (4 * (R + 1))⁻¹
  have hw₀ : 0 < w₀ := by positivity
  set K : ℕ := 200 * (Nat.ceil R + 1)
  have hK : 0 < K := by positivity
  have : NeZero K := ⟨hK.ne'⟩
  set T₁ : ℕ := K - 1
  let branchU (s : Fin K) :
      ℕ → Cslib.Quantum.State n (Wire t × Bool) →ₗᵢ[ℂ] Cslib.Quantum.State n (Wire t × Bool) :=
    parkToBudget s.val T₁ (walkRunU hn c w₀ s.val)
  let U₁ : ℕ → Cslib.Quantum.State n ((Wire t × Bool) × Fin K) →ₗᵢ[ℂ]
      Cslib.Quantum.State n ((Wire t × Bool) × Fin K) := fun m ↦
    if m < T₁ then Cslib.Quantum.controlled fun s ↦ branchU s m
    else (liftClockIso (clockRefl K)).comp (Cslib.Quantum.controlled fun s ↦ branchU s m)
  let base₀ : Cslib.Quantum.State n (Wire t × Bool) :=
    embPark (embWire hn (Cslib.Quantum.ket Wire.root))
  let Ψ₀ : Cslib.Quantum.State n ((Wire t × Bool) × Fin K) :=
    WithLp.toLp 2 fun (i, b, wp, _s) ↦ (((Real.sqrt K)⁻¹ : ℝ) : ℂ) * base₀.ofLp (i, b, wp)
  have hbase₀ : ‖base₀‖ = 1 := by
    rw [norm_embPark, (embWire hn).norm_map, Cslib.Quantum.norm_ket]
  have hΨ₀ : ‖Ψ₀‖ = 1 := by
    have hsq : ‖Ψ₀‖ ^ 2 = 1 := by
      rw [Cslib.Quantum.norm_sq_eq_sum_slice]
      have hslice (s : Fin K) : Cslib.Quantum.slice s Ψ₀ =
          (((Real.sqrt K)⁻¹ : ℝ) : ℂ) • base₀ := by ext ⟨i, b, wp⟩; rfl
      simp only [hslice, norm_smul, hbase₀, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg K)]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hK.ne')
    nlinarith [norm_nonneg Ψ₀]
  let out₁ : Fin n × Bool × ((Wire t × Bool) × Fin K) → Option β := fun
    | (i, false, ((.leaf u, false), s)) =>
        if i = ⟨0, hn⟩ ∧ s = 0 then some u.label else none
    | _ => none
  have hrun_slice0 (x : Cslib.BitString n) :
      Cslib.Quantum.slice (0 : Fin K) (Cslib.Quantum.run U₁ Ψ₀ x T₁) =
        embPark (embWire hn
          ((((K : ℝ)⁻¹ : ℝ) : ℂ) •
            ∑ s : Fin K, ((walkStep c w₀ x)^[s.val]) (Cslib.Quantum.ket Wire.root))) := by
    let U_ctrl : ℕ → Cslib.Quantum.State n ((Wire t × Bool) × Fin K) →ₗᵢ[ℂ]
        Cslib.Quantum.State n ((Wire t × Bool) × Fin K) :=
      fun m ↦ Cslib.Quantum.controlled fun s ↦ branchU s m
    have hfin : Cslib.Quantum.run U₁ Ψ₀ x T₁ =
        liftClockIso (clockRefl K) (Cslib.Quantum.run U_ctrl Ψ₀ x T₁) := by
      cases hT₁ : T₁ with
      | zero =>
        simp [Cslib.Quantum.run, U₁, U_ctrl, hT₁]
      | succ m₀ =>
        rw [Cslib.Quantum.run, Cslib.Quantum.run]
        have hcongr := Cslib.Quantum.run_congr (U := U₁) (U' := U_ctrl) (t := m₀)
          (fun m hm ↦ by
            have hlt : m < T₁ := by omega
            simp [U₁, U_ctrl, hlt]) Ψ₀ x
        rw [hcongr]
        simp [U₁, U_ctrl, hT₁]
    have hslice_ctrl (s : Fin K) :
        Cslib.Quantum.slice s (Cslib.Quantum.run U_ctrl Ψ₀ x T₁) =
          (((Real.sqrt K)⁻¹ : ℝ) : ℂ) •
            embPark (embWire hn (((walkStep c w₀ x)^[s.val]) (Cslib.Quantum.ket Wire.root))) := by
      rw [Cslib.Quantum.slice_run (fun s m ↦ branchU s m)]
      have hs0 : Cslib.Quantum.slice s Ψ₀ = (((Real.sqrt K)⁻¹ : ℝ) : ℂ) • base₀ := by
        ext ⟨i, b, wp⟩; rfl
      rw [hs0, Cslib.Quantum.run_smul]
      have hsle : s.val ≤ T₁ := by have := s.isLt; omega
      rw [show branchU s = parkToBudget s.val T₁ (walkRunU hn c w₀ s.val) from rfl,
        run_parkToBudget hsle, run_walkRunU]
    rw [hfin]
    ext ⟨i, b, w, sv⟩
    change (clockRefl K (WithLp.toLp 2 fun s ↦
        (Cslib.Quantum.slice s (Cslib.Quantum.run U_ctrl Ψ₀ x T₁)).ofLp (i, b, w, sv))).ofLp 0 = _
    rw [clockRefl_apply_zero]
    have hKsq : (((Real.sqrt K)⁻¹ : ℝ) : ℂ) * (((Real.sqrt K)⁻¹ : ℝ) : ℂ) =
        (((K : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg K)]
    cases sv
    · simp only [hslice_ctrl, map_sum, map_smul, PiLp.smul_apply, WithLp.ofLp_sum,
        Finset.sum_apply, embPark_ofLp_false, smul_eq_mul, Finset.mul_sum, ← mul_assoc, hKsq]
    · simp [hslice_ctrl]
  have hsingle_bounds : ∀ x ∈ D,
      Cslib.Quantum.measureProb (Cslib.Quantum.run U₁ Ψ₀ x T₁)
        (Finset.univ.filter fun p ↦ out₁ p = none) ≤ 5 / 6 ∧
      Cslib.Quantum.measureProb (Cslib.Quantum.run U₁ Ψ₀ x T₁)
        (Finset.univ.filter fun p ↦ (out₁ p).isSome = true ∧ out₁ p ≠ some (f x)) ≤ 1 / 10000 := by
    intro x hx
    have hw : wsizePos c x ≤ R :=
      (wsizePos_le_three_mul_repairedGColorCost c x).trans (by linarith [hB x hx])
    set avgVec : WireSpace t :=
      (((K : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ s : Fin K, ((walkStep c w₀ x)^[s.val]) (Cslib.Quantum.ket Wire.root)
    set limVec : WireSpace t := (scaleC c w₀ x : ℂ) • fixedVec c w₀ x
    have herr : ‖avgVec - limVec‖ ≤ 1 / 100 := by
      have hces := norm_cesaro_sub_le (walkStep c w₀ x) (Cslib.Quantum.ket Wire.root) limVec
        (kStar c w₀ (dualWitness c w₀ x))
        (by rw [show limVec = (scaleC c w₀ x : ℂ) • fixedVec c w₀ x from rfl,
          map_smul, walkStep_fixedVec c hw₀ x])
        (sub_walkStep_kStar_dualWitness c hw₀ x).symm hK
      have hξ := norm_kStar_dualWitness_le c hR0 hw
      have hKR : 200 * (R + 1) ≤ (K : ℝ) := by
        have hceil : R ≤ (Nat.ceil R : ℝ) := Nat.le_ceil R
        simp only [K, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
        linarith
      have hdiv : 2 * ‖kStar c w₀ (dualWitness c w₀ x)‖ / K ≤ 1 / 100 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < K)]
        linarith
      exact hces.trans hdiv
    set Ψf := Cslib.Quantum.run U₁ Ψ₀ x T₁
    have hnormΨf : ‖Ψf‖ = 1 := (Cslib.Quantum.norm_run U₁ Ψ₀ x T₁).trans hΨ₀
    have hleaf_amp (u : LeafVertex t) :
        Ψf.ofLp (⟨0, hn⟩, false, ((.leaf u, false), 0)) = avgVec.ofLp (.leaf u) := by
      change (Cslib.Quantum.slice (0 : Fin K) Ψf).ofLp (⟨0, hn⟩, false, (.leaf u, false)) = _
      rw [hrun_slice0 x]
      change (embPark (embWire hn avgVec)).ofLp (⟨0, hn⟩, false, (.leaf u, false)) = _
      simp [embWire, wireIdx, wireCtrl]
    have hgood : (1 / 6 : ℝ) ≤
        Cslib.Quantum.measureProb Ψf (Finset.univ.filter fun p ↦ out₁ p = some (f x)) := by
      let p_star : Fin n × Bool × ((Wire t × Bool) × Fin K) :=
        (⟨0, hn⟩, false, ((.leaf (evalLeaf t x), false), 0))
      have hp_mem : p_star ∈ Finset.univ.filter (fun p ↦ out₁ p = some (f x)) := by
        simp [p_star, out₁, label_evalLeaf, hcomp x hx]
      have hle_single : ‖Ψf.ofLp p_star‖ ^ 2 ≤
          Cslib.Quantum.measureProb Ψf (Finset.univ.filter fun p ↦ out₁ p = some (f x)) := by
        simpa [Cslib.Quantum.measureProb] using
          Finset.single_le_sum (f := fun p ↦ ‖Ψf.ofLp p‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hp_mem
      rw [show Ψf.ofLp p_star = avgVec.ofLp (.leaf (evalLeaf t x)) from hleaf_amp (evalLeaf t x)]
        at hle_single
      have hcoord_diff : ‖(avgVec - limVec).ofLp (.leaf (evalLeaf t x))‖ ≤ 1 / 100 :=
        (PiLp.norm_apply_le (avgVec - limVec) (.leaf (evalLeaf t x))).trans herr
      have hlim_amp : (4 / 9 : ℝ) ≤ ‖limVec.ofLp (.leaf (evalLeaf t x))‖ := by
        have h49 := four_div_nine_le_trueLeaf_amp c hR0 hw
        have hsc0 : 0 ≤ scaleC c w₀ x := by
          rw [scaleC]; have := wsizePos_nonneg c x; positivity
        have heq : ‖limVec.ofLp (.leaf (evalLeaf t x))‖ =
            scaleC c w₀ x * (Real.sqrt w₀)⁻¹ := by
          simp only [limVec, fixedVec, PiLp.smul_apply, ↓reduceIte, smul_eq_mul,
            mul_neg, norm_neg, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
          exact abs_of_nonneg (by positivity)
        linarith
      have havg_amp : (391 / 900 : ℝ) ≤ ‖avgVec.ofLp (.leaf (evalLeaf t x))‖ := by
        have htri := norm_sub_norm_le (limVec.ofLp (.leaf (evalLeaf t x)))
          (avgVec.ofLp (.leaf (evalLeaf t x)))
        rw [norm_sub_rev] at htri
        change ‖limVec.ofLp (.leaf (evalLeaf t x))‖ -
          ‖avgVec.ofLp (.leaf (evalLeaf t x))‖ ≤
          ‖(avgVec - limVec).ofLp (.leaf (evalLeaf t x))‖ at htri
        linarith
      have hsq391 : (1 / 6 : ℝ) ≤ (391 / 900 : ℝ) ^ 2 := by norm_num
      exact hsq391.trans ((pow_le_pow_left₀ (by norm_num) havg_amp 2).trans hle_single)
    have hbad_le : Cslib.Quantum.measureProb Ψf
        (Finset.univ.filter fun p ↦ (out₁ p).isSome = true ∧ out₁ p ≠ some (f x)) ≤ 1 / 10000 := by
      let embLeaf : LeafVertex t ↪ Fin n × Bool × ((Wire t × Bool) × Fin K) :=
        ⟨fun u ↦ (⟨0, hn⟩, false, ((.leaf u, false), 0)), fun u₁ u₂ h ↦ by
          injection h with _ h1
          injection h1 with _ h2
          injection h2 with h3 _
          injection h3 with h4 _
          cases h4
          rfl⟩
      have hsub : (Finset.univ.filter fun p ↦ (out₁ p).isSome = true ∧ out₁ p ≠ some (f x)) ⊆
          (Finset.univ.filter fun u : LeafVertex t ↦ u ≠ evalLeaf t x).map embLeaf := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨i, _ | _, ⟨⟨_ | u | ⟨_, _⟩, _ | _⟩, s⟩⟩ <;>
          try (exfalso; simp [out₁] at hp; done)
        dsimp only [out₁] at hp
        split at hp
        · rename_i his
          rcases his with ⟨rfl, rfl⟩
          have hne_lbl : u.label ≠ f x := by simpa using hp
          rw [Finset.mem_map]
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hu ↦ hne_lbl ?_⟩, rfl⟩
          rw [hu, label_evalLeaf, hcomp x hx]
        · simp at hp
      calc
        Cslib.Quantum.measureProb Ψf
            (Finset.univ.filter fun p ↦ (out₁ p).isSome = true ∧ out₁ p ≠ some (f x))
            ≤ Cslib.Quantum.measureProb Ψf
                ((Finset.univ.filter fun u : LeafVertex t ↦ u ≠ evalLeaf t x).map embLeaf) :=
              Cslib.Quantum.measureProb_mono Ψf hsub
        _ = ∑ u ∈ Finset.univ.filter (fun u : LeafVertex t ↦ u ≠ evalLeaf t x),
              ‖(avgVec - limVec).ofLp (.leaf u)‖ ^ 2 := by
            simp only [Cslib.Quantum.measureProb, Finset.sum_map]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hne : u ≠ evalLeaf t x := (Finset.mem_filter.mp hu).2
            change ‖Ψf.ofLp (⟨0, hn⟩, false, ((.leaf u, false), 0))‖ ^ 2 = _
            rw [hleaf_amp u]
            simp [limVec, fixedVec, hne]
        _ ≤ ∑ w : Wire t, ‖(avgVec - limVec).ofLp w‖ ^ 2 := by
            rw [sum_wire]
            have h1 : ∑ u ∈ Finset.univ.filter (fun u : LeafVertex t ↦ u ≠ evalLeaf t x),
                ‖(avgVec - limVec).ofLp (.leaf u)‖ ^ 2 ≤
                ∑ u : LeafVertex t, ‖(avgVec - limVec).ofLp (.leaf u)‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
            have h2 : 0 ≤ ‖(avgVec - limVec).ofLp .root‖ ^ 2 := sq_nonneg _
            have h3 : 0 ≤ ∑ v : InternalVertex t, ∑ q : Bool,
                ‖(avgVec - limVec).ofLp (.edge v q)‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            linarith
        _ = ‖avgVec - limVec‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
        _ ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) herr 2
        _ = 1 / 10000 := by norm_num
    have hpart := measureProb_some_eq_one_sub hnormΨf out₁ (f x)
    have hbad0 : 0 ≤ Cslib.Quantum.measureProb Ψf
        (Finset.univ.filter fun p ↦ (out₁ p).isSome = true ∧ out₁ p ≠ some (f x)) :=
      Cslib.Quantum.measureProb_nonneg _ _
    exact ⟨by linarith, hbad_le⟩
  have halg16 : HasBoundedErrorQuantumQueryAlg D f (16 * T₁) :=
    amplify_four_rounds D f U₁ hΨ₀ out₁
      (fun x hx ↦ (hsingle_bounds x hx).1) (fun x hx ↦ (hsingle_bounds x hx).2)
  have hq_le : quantumQueryComplexity D f ≤ 16 * T₁ :=
    quantumQueryComplexity_le_of_alg halg16
  have hT₁_le : (16 * T₁ : ℝ) ≤ gColorWalkConstant * B := by
    have hceil_lt : (Nat.ceil R : ℝ) < R + 1 := Nat.ceil_lt_add_one hR0
    have hTleK : (T₁ : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
    have hKle : (K : ℝ) ≤ 200 * (R + 2) := by
      simp only [K, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      linarith
    simp only [gColorWalkConstant, R] at hKle ⊢
    linarith
  exact (Nat.cast_le.mpr hq_le).trans (by simpa using hT₁_le)

/-- Segment-length form of Theorem 2 (`shiftedGColorCost`): if
`∑_{g=0}^{G_x - 1} √(T_{g, x} + 1) + √(T_{G_x, x}) ≤ B` for every `x ∈ D`, then
`quantumQueryComplexity D f ≤ (2 * gColorWalkConstant) * B`. -/
theorem thm_binaryClassical2quantumW_shifted {n : ℕ} {β : Type*}
    (t : Cslib.DecisionTree (Fin n) β) (c : GColoring t)
    (D : Set (Cslib.BitString n)) (f : Cslib.BitString n → β)
    (hcomp : ComputesOn t D f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ D, shiftedGColorCost c x ≤ B) :
    (quantumQueryComplexity D f : ℝ) ≤ (2 * gColorWalkConstant) * B := by
  have hrep : ∀ x ∈ D, repairedGColorCost c x ≤ 2 * B := fun x hx ↦
    (repairedGColorCost_le_two_mul_shiftedGColorCost c x).trans (by linarith [hB x hx])
  simpa [mul_assoc, mul_left_comm] using
    thm_binaryClassical2quantumW t c D f hcomp (by positivity) hrep

/-- Unshifted Theorem 2 specialization: whenever every red-terminated segment `g < redCount c x`
along `P_x` (`x ∈ D`) contains at least one `.black` edge (`1 ≤ blackRunLength c x g`), the literal
sum `literalGColorCost c x` dominates `redCount c x`, so
`quantumQueryComplexity D f ≤ (2 * gColorWalkConstant) * B`. -/
theorem thm_binaryClassical2quantumW_literal_of_pos_runs {n : ℕ} {β : Type*}
    (t : Cslib.DecisionTree (Fin n) β) (c : GColoring t)
    (D : Set (Cslib.BitString n)) (f : Cslib.BitString n → β)
    (hcomp : ComputesOn t D f)
    (hpos_runs : ∀ x ∈ D, ∀ g < redCount c x, 1 ≤ blackRunLength c x g)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x ∈ D, literalGColorCost c x ≤ B) :
    (quantumQueryComplexity D f : ℝ) ≤ (2 * gColorWalkConstant) * B := by
  have hrep : ∀ x ∈ D, repairedGColorCost c x ≤ 2 * B := fun x hx ↦
    (repairedGColorCost_le_two_mul_literal_of_pos_runs c x (hpos_runs x hx)).trans
      (by linarith [hB x hx])
  simpa [mul_assoc, mul_left_comm] using
    thm_binaryClassical2quantumW t c D f hcomp (by positivity) hrep

end Papers.arxiv_2109_03902
