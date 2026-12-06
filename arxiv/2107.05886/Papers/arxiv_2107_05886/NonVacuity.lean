module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Atserias, Víctor Dalmau, "Promise
   Constraint Satisfaction and Width", arXiv:2107.05886, https://arxiv.org/abs/2107.05886.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05886.Algorithm
public import Papers.arxiv_2107_05886.ApproxColoring
public import Papers.arxiv_2107_05886.ApproxColoringLower
public import Papers.arxiv_2107_05886.MainTheorem
public import Papers.arxiv_2107_05886.Minions
public import Papers.arxiv_2107_05886.WidthTransfer

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Joint Non-Vacuity Witnesses

Unconditional non-degenerate joint-hypothesis witnesses for the headline theorems of
Albert Atserias and Víctor Dalmau, *Promise Constraint Satisfaction and Width* (`arXiv:2107.05886`):

* `nonvacuity_hasBoundedWidth_of_minionHom`: Theorem 2 (`th:minorwidth`) on `(K_2, K_2)` and
  `(K_2, K_3)`.
* `nonvacuity_reflexive_of_sublinearWidth`: Theorem 3 (`the:main`) on the 3-element template
  `(K_3, K_3^∘)` with full reflexive target relation on `Fin 3`.
* `nonvacuity_exists_wnu_of_sublinearWidth`: Corollary 2 (`cor:wnus`) on the non-reflexive
  2-coloring CSP template `(K_2, K_2)` producing a ternary WNU polymorphism.
* `nonvacuity_approxColoring_width_tfae`: Theorem 4 (`thm:charactcoloring`) on `(K_2, K_3)` and
  `(K_3, K_4)`.
* `nonvacuity_wigderson_width_four_upper_bound`: Theorem 5 (`th:ubapproxcoloring`) on the triangle
  `K_3`.
* `nonvacuity_approxColoring_width_bounds`: Theorem 6 (`thm:genericbounds`, Parts 1 & 2) jointly
  instantiated at `ε = 1 / 4`, `γ = 1 / 8`, `q(n) = max 3 ⌈n^{1/4}⌉`, `k(n) = ⌈n^{1/8}⌉`.
* `nonvacuity_approxColoring_subexp_rat`: Theorem 7 (`thm:algorithm`) at `ε = 1 / 4` applied to
  the 3-vertex triangle `UGraphInstance`.
-/

public section

namespace Papers.arxiv_2107_05886

open Cslib.Complexity

/-- Joint non-vacuity witness for **Theorem 2 (`hasBoundedWidth_of_minionHom`)**: post-composition
with `K_2 → K_3` defines a minion homomorphism `Pol(K_2, K_2) → Pol(K_2, K_3)` transferring
bounded width from `K_2` to `(K_2, K_3)`. -/
theorem nonvacuity_hasBoundedWidth_of_minionHom :
    HasBoundedWidth (completeGraphStruct 2) (completeGraphStruct 3) := by
  have hST₁ : HasHom (completeGraphStruct 2) (completeGraphStruct 2) := HasHom.refl _
  have hST₂ : HasHom (completeGraphStruct 2) (completeGraphStruct 3) :=
    completeGraph_hasHom_of_le (by omega)
  let emb : Hom (completeGraphStruct 2) (completeGraphStruct 3) :=
    completeGraphHomOfLe (by omega)
  let ξ : MinionHom (polMinion (completeGraphStruct 2) (completeGraphStruct 2) hST₁)
      (polMinion (completeGraphStruct 2) (completeGraphStruct 3) hST₂) :=
    { toFun := fun _ f ↦ ⟨fun x ↦ emb.toFun (f.1 x), fun ⟨⟩ a ha ↦ by
        exact emb.map_rel () _ (f.2 () a ha)⟩
      map_minor := fun _ _ _ _ ↦ rfl }
  exact hasBoundedWidth_of_minionHom hST₁ hST₂ ξ ⟨3, completeGraphTwo_hasWidth_three⟩

/-- Joint non-vacuity witness for **Theorem 3 (`reflexive_of_sublinearWidth`)**: on `Fin 3`, the
pair `(K_3, K_3^∘)` (where `K_3^∘` has the full binary relation `Set.univ` on `Fin 3`) satisfies
all hypotheses of Theorem 3 (`HasHom`, `2 ≤ totalArity`, `HasSublinearWidth`, and Assumption A1),
and Theorem 3 yields `K_3^∘.IsReflexive`. -/
theorem nonvacuity_reflexive_of_sublinearWidth :
    (RelStructure.ofSingleRel (Set.univ : Set (Fin 2 → Fin 3))).IsReflexive := by
  let S : RelStructure graphSig (Fin 3) := completeGraphStruct 3
  let T : RelStructure graphSig (Fin 3) := RelStructure.ofSingleRel (Set.univ : Set (Fin 2 → Fin 3))
  have hST : HasHom S T := ⟨⟨id, fun ⟨⟩ _ _ ↦ trivial⟩⟩
  have hsub : HasSublinearWidth S T :=
    HasBoundedWidth.hasSublinearWidth ⟨0, fun _ _ _ ↦ ⟨⟨fun _ ↦ 0, fun ⟨⟩ _ _ ↦ trivial⟩⟩⟩
  have hA1 : ∀ U ∈ structBinaryProjs S, ∀ V ∈ structBinaryProjs S, relComp U V = Set.univ := by
    rw [structBinaryProjs_singleRel]
    exact completeGraph_satisfies_A1 (by omega)
  exact reflexive_of_sublinearWidth hST (Or.inl (by rw [totalArity_graphSig])) hsub hA1

/-- Joint non-vacuity witness for **Corollary 2 (`exists_wnu_of_sublinearWidth`)**: the
non-reflexive 2-coloring template `(K_2, K_2)` has sublinear width and admits a ternary WNU
polymorphism. -/
theorem nonvacuity_exists_wnu_of_sublinearWidth :
    ∃ f : (Fin 3 → Fin 2) → Fin 2,
      IsPCSPPolymorphism (completeGraphStruct 2) (completeGraphStruct 2) f ∧ IsWNU f :=
  exists_wnu_of_sublinearWidth (HasHom.refl _)
    (HasBoundedWidth.hasSublinearWidth ⟨3, completeGraphTwo_hasWidth_three⟩) (by omega)

/-- Joint non-vacuity witness for **Theorem 4 (`approxColoring_width_tfae`)**: both the positive
regime `(K_2, K_3)` (width 3) and the negative regime `(K_3, K_4)` (no sublinear width) are
inhabited on non-degenerate cliques. -/
theorem nonvacuity_approxColoring_width_tfae :
    HasWidth (completeGraphStruct 2) (completeGraphStruct 3) (fun _ ↦ 3) ∧
    ¬ HasSublinearWidth (completeGraphStruct 3) (completeGraphStruct 4) := by
  have h23 := approxColoring_width_tfae (p := 2) (q := 3) (by omega) (by omega)
  have h34 := approxColoring_width_tfae (p := 3) (q := 4) (by omega) (by omega)
  refine ⟨(h23.out 1 4 (by rfl) (by rfl)).mpr (Or.inr rfl), fun hsub ↦ ?_⟩
  have h12 : (3 : ℕ) = 1 ∨ (3 : ℕ) = 2 := (h34.out 3 4 (by rfl) (by rfl)).mp hsub
  omega

/-- Joint non-vacuity witness for **Theorem 5 (`wigderson_width_four_upper_bound`)**: the complete
graph `K_3` on `Fin 3` is `4`-consistent with `K_3`, and Theorem 5 produces a proper
`3 ⌈√3⌉`-coloring. -/
theorem nonvacuity_wigderson_width_four_upper_bound :
    HasHom (RelStructure.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)))
      (completeGraphStruct (3 * ⌈Real.sqrt (Fintype.card (Fin 3) : ℝ)⌉₊)) := by
  have hhom : HasHom (RelStructure.ofSimpleGraph (SimpleGraph.completeGraph (Fin 3)))
      (completeGraphStruct 3) :=
    ⟨⟨id, fun ⟨⟩ t ht ↦ by rw [mem_completeGraphStruct_rel]; exact ht⟩⟩
  exact wigderson_width_four_upper_bound _ (hhom.kConsistent 4)

/-- Helper: `q(n) = max 3 ⌈n^{1/4}⌉` satisfies `q(n) = Θ(n^{1/4})` with `q(n) ≥ 3`. -/
private theorem witness_q_quarter_theta :
    let q : ℕ → ℕ := fun n ↦ max 3 ⌈(n : ℝ) ^ ((1 : ℝ) / 4)⌉₊
    (∀ n, 1 ≤ n → 3 ≤ q n) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N_q : ℕ,
      ∀ n ≥ N_q, c₁ * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (q n : ℝ) ∧
        (q n : ℝ) ≤ c₂ * (n : ℝ) ^ ((1 : ℝ) / 4)) := by
  refine ⟨fun n _ ↦ le_max_left _ _, 1, 2, zero_lt_one, by norm_num, 81, fun n hn ↦ ?_⟩
  have h81 : (81 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h3_le : (3 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have hpow : (3 : ℝ) ^ (4 : ℝ) = 81 := by norm_num
    have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 81) h81 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← hpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at h1
    norm_num at h1
    exact h1
  have hceil_ge3 : 3 ≤ ⌈(n : ℝ) ^ ((1 : ℝ) / 4)⌉₊ := by
    have h1 : (3 : ℝ) ≤ (⌈(n : ℝ) ^ ((1 : ℝ) / 4)⌉₊ : ℝ) := h3_le.trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hmax : max 3 ⌈(n : ℝ) ^ ((1 : ℝ) / 4)⌉₊ = ⌈(n : ℝ) ^ ((1 : ℝ) / 4)⌉₊ :=
    max_eq_right hceil_ge3
  dsimp only
  rw [hmax, one_mul]
  refine ⟨Nat.le_ceil _, ?_⟩
  have hlt : (⌈(n : ℝ) ^ ((1 : ℝ) / 4)⌉₊ : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 4) + 1 :=
    Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  linarith

/-- Joint non-vacuity witness for **Theorem 6 (`approxColoring_width_upper_bound` and
`approxColoring_width_lower_bound`)**: at `ε = 1/4`, `γ = 1/8`, `q(n) = max 3 ⌈n^{1/4}⌉`, and
`k(n) = ⌈n^{1/8}⌉`, both parts of Theorem 6 are simultaneously inhabited. -/
theorem nonvacuity_approxColoring_width_bounds :
    let q : ℕ → ℕ := fun n ↦ max 3 ⌈(n : ℝ) ^ ((1 : ℝ) / 4)⌉₊
    let k : ℕ → ℕ := fun n ↦ ⌈(n : ℝ) ^ ((1 : ℝ) / 8)⌉₊
    (∃ k_ub : ℕ → ℕ,
      (∃ C_k : ℝ, 0 < C_k ∧ ∀ n, 1 ≤ n →
        (k_ub n : ℝ) ≤ C_k * (n : ℝ) ^ (1 - 2 * ((1 : ℝ) / 4))) ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        KConsistent (RelStructure.ofSimpleGraph G) (completeGraphStruct 3) (k_ub (Fintype.card V)) →
          HasHom (RelStructure.ofSimpleGraph G) (completeGraphStruct (q (Fintype.card V)))) ∧
    (∀ N₀ : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      N₀ ≤ n ∧
      KConsistent (RelStructure.ofSimpleGraph G) (completeGraphStruct 3) (k n) ∧
      ¬ HasHom (RelStructure.ofSimpleGraph G) (completeGraphStruct (q n))) := by
  rcases witness_q_quarter_theta with ⟨hq3, c₁, c₂, hc₁, hc₂, N_q, hNq⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨k_ub, hk_ub, hcons⟩ := approxColoring_width_upper_bound
      (ε := (1 : ℝ) / 4) (by norm_num) (by norm_num)
      (fun n ↦ max 3 ⌈(n : ℝ) ^ ((1 : ℝ) / 4)⌉₊) hq3
      ⟨c₁, hc₁, N_q, fun n hn ↦ (hNq n hn).1⟩
    exact ⟨k_ub, hk_ub, fun V _ G hG ↦ hcons V G hG⟩
  · refine approxColoring_width_lower_bound
      (ε := (1 : ℝ) / 4) (γ := (1 : ℝ) / 8) (by norm_num) (by norm_num) (by norm_num)
      (fun n ↦ max 3 ⌈(n : ℝ) ^ ((1 : ℝ) / 4)⌉₊)
      (fun n ↦ ⌈(n : ℝ) ^ ((1 : ℝ) / 8)⌉₊)
      hq3 ⟨c₁, c₂, hc₁, hc₂, N_q, hNq⟩ ⟨2, by norm_num, 1, fun n hn ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hlt : (⌈(n : ℝ) ^ ((1 : ℝ) / 8)⌉₊ : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 8) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    linarith

/-- Concrete 3-vertex triangle `K_3` as a `Cslib.Complexity.UGraphInstance`. -/
def triangleUGraph : UGraphInstance where
  n := 3
  adj u v := decide (u ≠ v)
  symm u v := by simp [ne_comm]
  loopless u := by simp

/-- Joint non-vacuity witness for **Theorem 7 (`approxColoring_subexp_rat`)**: at rational exponent
`ε = 1 / 4` and `q(n) = max 3 ⌈n^{1/4}⌉`, the standalone multi-tape Turing machine outputs a proper
`q(3)`-coloring of the 3-vertex triangle `triangleUGraph`. -/
theorem nonvacuity_approxColoring_subexp_rat :
    ∃ col : List ℕ, IsProperColoringList triangleUGraph
      (max 3 ⌈(triangleUGraph.n : ℝ) ^ ((1 : ℝ) / 4)⌉₊) col := by
  rcases witness_q_quarter_theta with ⟨hq3, c₁, _, hc₁, _, N_q, hNq⟩
  obtain ⟨alg, _, _, hok⟩ := approxColoring_subexp_rat (a := 1) (b := 4)
    (by omega) (by omega)
    (fun n ↦ max 3 ⌈(n : ℝ) ^ ((1 : ℝ) / 4)⌉₊)
    hq3 ⟨c₁, hc₁, N_q, fun n hn ↦ by simpa using (hNq n hn).1⟩
  have hcol : HasHom (RelStructure.ofSimpleGraph triangleUGraph.graph) (completeGraphStruct 3) := by
    refine ⟨⟨id, fun ⟨⟩ t ht ↦ ?_⟩⟩
    change triangleUGraph.graph.Adj (t 0) (t 1) at ht
    exact ht.ne
  exact ⟨alg triangleUGraph, hok triangleUGraph hcol⟩

end Papers.arxiv_2107_05886
