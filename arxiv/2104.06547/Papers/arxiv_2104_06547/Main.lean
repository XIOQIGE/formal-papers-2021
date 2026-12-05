module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.AlgorithmTM2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main Theorems and Benchmarks: 3-Colorability of Graphs with Minimum Degree at Least 6

This module proves the equivalence-transport interface over arbitrary finite vertex types `V`
without `[DecidableEq V]` or `[DecidableRel G.Adj]` typeclass assumptions, derives the uniform
multi-stack Turing machine realizations of **Theorem 1**, **Corollary 2**, and **Theorem 3** from
`AlgorithmTM2`, and instantiates non-vacuity and separation benchmarks on `K_7`, `K_{3,3,3}`, and
`mixedBenchGraph` under standard Lean axioms, strictly inside `Papers.arxiv_2104_06547`.

## Main declarations

- **Graph-relabelling transport**: `natCard_neighborSet_comap_equiv`,
  `hasListColoring_comap_equiv`, `colorable_comap_equiv`, `listSizeCount_comp_equiv`,
  `scaledListMeasure_comp_equiv`, `listExponent_comp_equiv`,
  `hasLowDegreeListTwoCondition_comap_equiv`.
- **Transported uniform Turing machine theorems**: `list3SolverAux_spec_equiv`,
  `list3SolverAux_spec_two_le_equiv`, `list3SolverAux_false_spec_equiv`,
  `minDegGe6SolverAux_spec_equiv`, `minDegGe6SolverAux_false_spec_equiv`.
- **Paper main theorems**: `theorem_three_list_coloring`,
  `theorem_three_list_coloring_pure_exp`, `theorem_one_list_coloring`,
  `theorem_one_list_coloring_pure_exp`, `corollary_two_three_coloring`.
- **Non-vacuity and separation witnesses**: `completeGraph_fin_seven_corollary_two_witness`,
  `k333Graph_corollary_two_witness`, `mixedBenchGraph_theorem_three_witness`,
  `theorem_three_strictly_extends_theorem_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.06547v1`):
- Section 1, Theorem 1 (`\label{main}`, `main.tex:178-180`): `theorem_one_list_coloring` and
  `theorem_one_list_coloring_pure_exp`.
- Section 1, Corollary (`main.tex:184-186`): `corollary_two_three_coloring`.
- Section 1, Theorem 3 (`\label{stronger}`, `main.tex:190-192`): `theorem_three_list_coloring`
  and `theorem_three_list_coloring_pure_exp`.
- Section 2 (`main.tex:200-534`): realized algorithmically through `list3SolverAux` and
  `minDegGe6SolverAux`.

## Formalization Notes

See `Papers/arxiv_2104_06547/Errata.lean` and `README.md#formalization-notes` for three
repaired inequalities and edge-case obstructions in Section 2 (`main.tex:304-305`, `312-315`,
and `513, 524, 530`).
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph Computability Turing

universe u

/-! ### 1. Equivalence Transport Across Arbitrary Finite Vertex Types -/

section EquivTransport

variable {V W : Type*}

/-- Relabeling vertices by an equivalence `e : V ≃ W` preserves vertex degrees. -/
theorem natCard_neighborSet_comap_equiv (G : SimpleGraph V) (e : V ≃ W) (w : W) :
    Nat.card ((G.comap e.symm).neighborSet w) = Nat.card (G.neighborSet (e.symm w)) :=
  Nat.card_congr
    { toFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, hy⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨e x, by simpa⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp) }

/-- Relabeling vertices by an equivalence `e : V ≃ W` preserves `Fin 3` list colorability. -/
theorem hasListColoring_comap_equiv (G : SimpleGraph V) (L : V → Finset (Fin 3)) (e : V ≃ W) :
    (G.comap e.symm).HasListColoring (L ∘ e.symm) ↔ G.HasListColoring L := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨Coloring.mk (fun v ↦ C (e v)) fun {u v} huv ↦ C.valid (by simpa using huv),
      fun v ↦ ?_⟩
    change C (e v) ∈ L v
    simpa only [Function.comp_apply, e.symm_apply_apply] using hC (e v)
  · rintro ⟨C, hC⟩
    exact ⟨Coloring.mk (fun w ↦ C (e.symm w)) fun {w₁ w₂} hw ↦ C.valid hw,
      fun w ↦ hC (e.symm w)⟩

/-- Relabeling vertices by an equivalence `e : V ≃ W` preserves `k`-colorability. -/
theorem colorable_comap_equiv (G : SimpleGraph V) (e : V ≃ W) (k : ℕ) :
    (G.comap e.symm).Colorable k ↔ G.Colorable k := by
  constructor
  · rintro ⟨C⟩
    exact ⟨Coloring.mk (fun v ↦ C (e v)) fun {u v} huv ↦ C.valid (by simpa using huv)⟩
  · rintro ⟨C⟩
    exact ⟨Coloring.mk (fun w ↦ C (e.symm w)) fun {w₁ w₂} hw ↦ C.valid hw⟩

/-- Relabeling vertices by an equivalence preserves list-size counts `listSizeCount`. -/
@[simp] theorem listSizeCount_comp_equiv [Fintype V] [Fintype W] (L : V → Finset (Fin 3))
    (e : V ≃ W) (k : ℕ) : listSizeCount (L ∘ e.symm) k = listSizeCount L k := by
  classical
  rw [listSizeCount_def, listSizeCount_def]
  refine Finset.card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun v hv ↦ ⟨e v, ?_, by simp⟩)
  · rw [mem_listSizeFinset] at hw ⊢; exact hw
  · rw [mem_listSizeFinset] at hv ⊢; simpa using hv

/-- Relabeling vertices by an equivalence preserves `scaledListMeasure`. -/
@[simp] theorem scaledListMeasure_comp_equiv [Fintype V] [Fintype W] (L : V → Finset (Fin 3))
    (e : V ≃ W) : scaledListMeasure (L ∘ e.symm) = scaledListMeasure L := by
  rw [scaledListMeasure_def, scaledListMeasure_def, listSizeCount_comp_equiv,
    listSizeCount_comp_equiv]

/-- Relabeling vertices by an equivalence preserves `listExponent`. -/
@[simp] theorem listExponent_comp_equiv [Fintype V] [Fintype W] (L : V → Finset (Fin 3))
    (e : V ≃ W) : listExponent (L ∘ e.symm) = listExponent L := by
  rw [listExponent_def, listExponent_def, listSizeCount_comp_equiv, listSizeCount_comp_equiv]

/-- Relabeling vertices by an equivalence preserves `HasLowDegreeListTwoCondition`. -/
theorem hasLowDegreeListTwoCondition_comap_equiv [Fintype V] [Fintype W] (G : SimpleGraph V)
    (L : V → Finset (Fin 3)) (e : V ≃ W) :
    HasLowDegreeListTwoCondition (G.comap e.symm) (L ∘ e.symm) ↔
      HasLowDegreeListTwoCondition G L := by
  have hcard_nb : ∀ w : W,
      (listSizeNeighbors (G.comap e.symm) (L ∘ e.symm) 2 w).card =
        (listSizeNeighbors G L 2 (e.symm w)).card := fun w ↦ by
    refine Finset.card_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_)
      (fun _ _ _ _ h ↦ e.symm.injective h) (fun x hx ↦ ⟨e x, ?_, by simp⟩)
    · rw [mem_listSizeNeighbors] at hy ⊢; exact hy
    · rw [mem_listSizeNeighbors] at hx ⊢; simpa using hx
  rw [hasLowDegreeListTwoCondition_iff, hasLowDegreeListTwoCondition_iff]
  constructor
  · intro h v hdeg hLv
    have hdeg' : Nat.card ((G.comap e.symm).neighborSet (e v)) ≤ 5 := by
      rw [natCard_neighborSet_comap_equiv, e.symm_apply_apply]; exact hdeg
    have hw := h (e v) hdeg' (by simpa using hLv)
    simpa [hcard_nb] using hw
  · intro h w hdeg hLw
    rw [natCard_neighborSet_comap_equiv] at hdeg
    rw [hcard_nb]
    exact h (e.symm w) hdeg hLw

end EquivTransport

/-! ### 2. Transported Concrete Uniform Machines -/

section TransportedMachines

/-- Transported form of `list3SolverAux_spec` for any finite graph `G`, list assignment `L`
satisfying `HasLowDegreeListTwoCondition`, and vertex enumeration `e : V ≃ Fin (Fintype.card V)`.
-/
theorem list3SolverAux_spec_equiv {V : Type*} [Fintype V] (G : SimpleGraph V)
    (L : V → Finset (Fin 3)) (hCond : HasLowDegreeListTwoCondition G L)
    (e : V ≃ Fin (Fintype.card V)) :
    let I : FinListGraph 3 := ⟨Fintype.card V, G.comap e.symm, L ∘ e.symm⟩
    ∃ (b : Bool) (t : ℕ),
      (b = true ↔ G.HasListColoring L) ∧
      Nonempty (TM2OutputsInTime list3SolverAux.tm
        ((encodeFinListGraph I).map list3SolverAux.inputAlphabet.invFun)
        (some ((encodeBool b).map list3SolverAux.outputAlphabet.invFun)) t) ∧
      (t : ℝ) ≤ ((list3SolverPoly.eval (Fintype.card V) : ℕ) : ℝ) *
        branchingRoot ^ scaledListMeasure L ∧
      (t : ℝ) ≤ ((list3SolverPoly.eval (Fintype.card V) : ℕ) : ℝ) *
        (1.3196 : ℝ) ^ listExponent L := by
  intro I
  have hCondI : HasLowDegreeListTwoCondition I.2.1 I.2.2 :=
    (hasLowDegreeListTwoCondition_comap_equiv G L e).mpr hCond
  obtain ⟨b, t, hcol, htm, hbr, hpow⟩ := list3SolverAux_spec I hCondI
  rw [scaledListMeasure_comp_equiv] at hbr
  rw [listExponent_comp_equiv] at hpow
  exact ⟨b, t, hcol.trans (hasListColoring_comap_equiv G L e), htm, hbr, hpow⟩

/-- Pure-exponential transported form of `list3SolverAux_spec_two_le` when every vertex has at
least `2` available colors. -/
theorem list3SolverAux_spec_two_le_equiv {V : Type*} [Fintype V] (G : SimpleGraph V)
    (L : V → Finset (Fin 3)) (hCond : HasLowDegreeListTwoCondition G L)
    (hL2 : ∀ v : V, 2 ≤ (L v).card) (e : V ≃ Fin (Fintype.card V)) :
    let I : FinListGraph 3 := ⟨Fintype.card V, G.comap e.symm, L ∘ e.symm⟩
    ∃ (b : Bool) (t : ℕ),
      (b = true ↔ G.HasListColoring L) ∧
      Nonempty (TM2OutputsInTime list3SolverAux.tm
        ((encodeFinListGraph I).map list3SolverAux.inputAlphabet.invFun)
        (some ((encodeBool b).map list3SolverAux.outputAlphabet.invFun)) t) ∧
      (t : ℝ) ≤ (list3SolverConst : ℝ) * (1.3196 : ℝ) ^ listExponent L := by
  intro I
  have hCondI : HasLowDegreeListTwoCondition I.2.1 I.2.2 :=
    (hasLowDegreeListTwoCondition_comap_equiv G L e).mpr hCond
  have hL2I : ∀ w : Fin I.1, 2 ≤ (I.2.2 w).card := fun w ↦ hL2 (e.symm w)
  obtain ⟨b, t, hcol, htm, hpow⟩ := list3SolverAux_spec_two_le I hCondI hL2I
  rw [listExponent_comp_equiv] at hpow
  exact ⟨b, t, hcol.trans (hasListColoring_comap_equiv G L e), htm, hpow⟩

/-- Transported polynomial-time rejection by `list3SolverAux` when `HasLowDegreeListTwoCondition`
fails. -/
theorem list3SolverAux_false_spec_equiv {V : Type*} [Fintype V] (G : SimpleGraph V)
    (L : V → Finset (Fin 3)) (hNot : ¬ HasLowDegreeListTwoCondition G L)
    (e : V ≃ Fin (Fintype.card V)) :
    let I : FinListGraph 3 := ⟨Fintype.card V, G.comap e.symm, L ∘ e.symm⟩
    ∃ t : ℕ,
      Nonempty (TM2OutputsInTime list3SolverAux.tm
        ((encodeFinListGraph I).map list3SolverAux.inputAlphabet.invFun)
        (some ((encodeBool false).map list3SolverAux.outputAlphabet.invFun)) t) ∧
      t ≤ list3SolverPoly.eval (Fintype.card V) := by
  intro I
  exact list3SolverAux_false_spec I
    (mt (hasLowDegreeListTwoCondition_comap_equiv G L e).mp hNot)

/-- Transported form of `minDegGe6SolverAux_spec` for any finite graph `G` with minimum degree at
least `6` and vertex enumeration `e : V ≃ Fin (Fintype.card V)`. -/
theorem minDegGe6SolverAux_spec_equiv {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, 6 ≤ Nat.card (G.neighborSet v)) (e : V ≃ Fin (Fintype.card V)) :
    let I : FinGraph := ⟨Fintype.card V, G.comap e.symm⟩
    ∃ (b : Bool) (t : ℕ),
      (b = true ↔ G.Colorable 3) ∧
      Nonempty (TM2OutputsInTime minDegGe6SolverAux.tm
        ((encodeFinGraph I).map minDegGe6SolverAux.inputAlphabet.invFun)
        (some ((encodeBool b).map minDegGe6SolverAux.outputAlphabet.invFun)) t) ∧
      (t : ℝ) ≤ (minDegGe6SolverConst : ℝ) *
        (1.3196 : ℝ) ^ ((Fintype.card V : ℝ) - 0.5 * (maxDeg G : ℝ)) := by
  intro I
  have hdegI : ∀ w : Fin I.1, 6 ≤ Nat.card (I.2.neighborSet w) := fun w ↦ by
    simpa only [I, natCard_neighborSet_comap_equiv] using hdeg (e.symm w)
  obtain ⟨b, t, hcol, htm, hpow⟩ := minDegGe6SolverAux_spec I hdegI
  rw [maxDeg_comap_equiv] at hpow
  exact ⟨b, t, hcol.trans (colorable_comap_equiv G e 3), htm, hpow⟩

/-- Transported polynomial-time rejection by `minDegGe6SolverAux` when minimum degree is `< 6`.
-/
theorem minDegGe6SolverAux_false_spec_equiv {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hNot : ¬ ∀ v : V, 6 ≤ Nat.card (G.neighborSet v)) (e : V ≃ Fin (Fintype.card V)) :
    let I : FinGraph := ⟨Fintype.card V, G.comap e.symm⟩
    ∃ t : ℕ,
      Nonempty (TM2OutputsInTime minDegGe6SolverAux.tm
        ((encodeFinGraph I).map minDegGe6SolverAux.inputAlphabet.invFun)
        (some ((encodeBool false).map minDegGe6SolverAux.outputAlphabet.invFun)) t) ∧
      t ≤ minDegFailPoly.eval (Fintype.card V) := by
  intro I
  refine minDegGe6SolverAux_false_spec I fun h ↦ hNot fun v ↦ ?_
  simpa only [I, natCard_neighborSet_comap_equiv, e.symm_apply_apply] using h (e v)

end TransportedMachines

/-! ### 3. Main Theorems and Corollary -/

section MainTheorems

/-- Uniform multi-stack Turing machine decidability of `Fin 3` list coloring under
`HasLowDegreeListTwoCondition` in time `P(n) * 1.3196 ^ (n₃ + 0.5 * n₂)`. -/
theorem theorem_three_list_coloring :
    ∃ (M : TM2ComputableAux (Bool ⊕ Bool) Bool) (P : Polynomial ℕ),
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3)),
        HasLowDegreeListTwoCondition G L →
        ∀ e : V ≃ Fin (Fintype.card V),
          let I : FinListGraph 3 := ⟨Fintype.card V, G.comap e.symm, L ∘ e.symm⟩
          ∃ (b : Bool) (t : ℕ), (b = true ↔ G.HasListColoring L) ∧
            Nonempty (TM2OutputsInTime M.tm ((encodeFinListGraph I).map M.inputAlphabet.invFun)
              (some ((encodeBool b).map M.outputAlphabet.invFun)) t) ∧
            (t : ℝ) ≤ ((P.eval (Fintype.card V) : ℕ) : ℝ) *
              (1.3196 : ℝ) ^ listExponent L := by
  refine ⟨list3SolverAux, list3SolverPoly, fun G L hCond e ↦ ?_⟩
  obtain ⟨b, t, hcol, htm, _, hpow⟩ := list3SolverAux_spec_equiv G L hCond e
  exact ⟨b, t, hcol, htm, hpow⟩

/-- Pure exponential uniform multi-stack Turing machine decidability of `Fin 3` list coloring
under `HasLowDegreeListTwoCondition` when every vertex list has size at least `2`. -/
theorem theorem_three_list_coloring_pure_exp :
    ∃ (M : TM2ComputableAux (Bool ⊕ Bool) Bool) (C : ℕ), 0 < C ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3)),
        HasLowDegreeListTwoCondition G L → (∀ v : V, 2 ≤ (L v).card) →
        ∀ e : V ≃ Fin (Fintype.card V),
          let I : FinListGraph 3 := ⟨Fintype.card V, G.comap e.symm, L ∘ e.symm⟩
          ∃ (b : Bool) (t : ℕ), (b = true ↔ G.HasListColoring L) ∧
            Nonempty (TM2OutputsInTime M.tm ((encodeFinListGraph I).map M.inputAlphabet.invFun)
              (some ((encodeBool b).map M.outputAlphabet.invFun)) t) ∧
            (t : ℝ) ≤ (C : ℝ) * (1.3196 : ℝ) ^ listExponent L :=
  ⟨list3SolverAux, list3SolverConst, list3SolverConst_pos, fun G L hCond hL2 e ↦
    list3SolverAux_spec_two_le_equiv G L hCond hL2 e⟩

/-- Uniform multi-stack Turing machine decidability of `Fin 3` list coloring on graphs of minimum
degree at least `6` in time `P(n) * 1.3196 ^ (n₃ + 0.5 * n₂)`. -/
theorem theorem_one_list_coloring :
    ∃ (M : TM2ComputableAux (Bool ⊕ Bool) Bool) (P : Polynomial ℕ),
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3)),
        (∀ v : V, 6 ≤ Nat.card (G.neighborSet v)) →
        ∀ e : V ≃ Fin (Fintype.card V),
          let I : FinListGraph 3 := ⟨Fintype.card V, G.comap e.symm, L ∘ e.symm⟩
          ∃ (b : Bool) (t : ℕ), (b = true ↔ G.HasListColoring L) ∧
            Nonempty (TM2OutputsInTime M.tm ((encodeFinListGraph I).map M.inputAlphabet.invFun)
              (some ((encodeBool b).map M.outputAlphabet.invFun)) t) ∧
            (t : ℝ) ≤ ((P.eval (Fintype.card V) : ℕ) : ℝ) *
              (1.3196 : ℝ) ^ listExponent L := by
  obtain ⟨M, P, h3⟩ := theorem_three_list_coloring.{u}
  exact ⟨M, P, fun G L hdeg e ↦
    h3 G L (hasLowDegreeListTwoCondition_of_minDegree_ge_six L hdeg) e⟩

/-- Pure exponential uniform multi-stack Turing machine decidability of `Fin 3` list coloring on
graphs of minimum degree at least `6` when every vertex list has size at least `2`. -/
theorem theorem_one_list_coloring_pure_exp :
    ∃ (M : TM2ComputableAux (Bool ⊕ Bool) Bool) (C : ℕ), 0 < C ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3)),
        (∀ v : V, 6 ≤ Nat.card (G.neighborSet v)) → (∀ v : V, 2 ≤ (L v).card) →
        ∀ e : V ≃ Fin (Fintype.card V),
          let I : FinListGraph 3 := ⟨Fintype.card V, G.comap e.symm, L ∘ e.symm⟩
          ∃ (b : Bool) (t : ℕ), (b = true ↔ G.HasListColoring L) ∧
            Nonempty (TM2OutputsInTime M.tm ((encodeFinListGraph I).map M.inputAlphabet.invFun)
              (some ((encodeBool b).map M.outputAlphabet.invFun)) t) ∧
            (t : ℝ) ≤ (C : ℝ) * (1.3196 : ℝ) ^ listExponent L := by
  obtain ⟨M, C, hC, h3⟩ := theorem_three_list_coloring_pure_exp.{u}
  exact ⟨M, C, hC, fun G L hdeg hL2 e ↦
    h3 G L (hasLowDegreeListTwoCondition_of_minDegree_ge_six L hdeg) hL2 e⟩

/-- Uniform multi-stack Turing machine decidability of `3`-colorability on graphs of minimum degree
at least `6` in pure exponential time `C * 1.3196 ^ (n - 0.5 * Δ(G))`. -/
theorem corollary_two_three_coloring :
    ∃ (M : TM2ComputableAux Bool Bool) (C : ℕ), 0 < C ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        (∀ v : V, 6 ≤ Nat.card (G.neighborSet v)) →
        ∀ e : V ≃ Fin (Fintype.card V),
          let I : FinGraph := ⟨Fintype.card V, G.comap e.symm⟩
          ∃ (b : Bool) (t : ℕ),
            (b = true ↔ G.Colorable 3) ∧
            Nonempty (TM2OutputsInTime M.tm
              ((encodeFinGraph I).map M.inputAlphabet.invFun)
              (some ((encodeBool b).map M.outputAlphabet.invFun)) t) ∧
            (t : ℝ) ≤ (C : ℝ) *
              (1.3196 : ℝ) ^ ((Fintype.card V : ℝ) - 0.5 * (maxDeg G : ℝ)) :=
  ⟨minDegGe6SolverAux, minDegGe6SolverConst, minDegGe6SolverConst_pos,
    fun G hdeg e ↦ minDegGe6SolverAux_spec_equiv G hdeg e⟩

end MainTheorems

/-! ### 4. Concrete Non-Vacuity Benchmarks and Structural Separation -/

section Benchmarks

/-- Negative minimum-degree-`6` benchmark on `K_7`: `minDegGe6SolverAux` halts within
`minDegGe6SolverConst * 1.3196 ^ 4` steps and outputs `false`. -/
theorem completeGraph_fin_seven_corollary_two_witness :
    let I : FinGraph := ⟨7, completeGraph (Fin 7)⟩
    (∀ v : Fin 7, 6 ≤ Nat.card ((completeGraph (Fin 7)).neighborSet v)) ∧
    ¬ (completeGraph (Fin 7)).Colorable 3 ∧
    ∃ t : ℕ,
      Nonempty (TM2OutputsInTime minDegGe6SolverAux.tm
        ((encodeFinGraph I).map minDegGe6SolverAux.inputAlphabet.invFun)
        (some ((encodeBool false).map minDegGe6SolverAux.outputAlphabet.invFun)) t) ∧
      (t : ℝ) ≤ (minDegGe6SolverConst : ℝ) * (1.3196 : ℝ) ^ (4 : ℝ) := by
  have hdeg := six_le_natCard_neighborSet_completeGraph_fin_seven
  have hnot := not_colorable_three_completeGraph_fin_seven
  have hmax : maxDeg (completeGraph (Fin 7)) = 6 := by
    rw [maxDeg_eq_of_forall_le (v₀ := 0) fun w ↦ by
      rw [natCard_neighborSet_completeGraph_fin_seven w,
        natCard_neighborSet_completeGraph_fin_seven 0]]
    exact natCard_neighborSet_completeGraph_fin_seven 0
  obtain ⟨b, t, hcol, htm, hbound⟩ := minDegGe6SolverAux_spec ⟨7, completeGraph (Fin 7)⟩ hdeg
  have hbf : b = false := Bool.eq_false_iff.mpr fun ht ↦ hnot (hcol.mp ht)
  rw [hbf] at htm
  have hexp : ((7 : ℕ) : ℝ) - 0.5 * (maxDeg (completeGraph (Fin 7)) : ℝ) = 4 := by
    rw [hmax]; norm_num
  rw [hexp] at hbound
  exact ⟨hdeg, hnot, t, htm, hbound⟩

/-- Positive minimum-degree-`6` benchmark on `K_{3,3,3}`: `minDegGe6SolverAux` halts within
`minDegGe6SolverConst * 1.3196 ^ 6` steps and outputs `true`. -/
theorem k333Graph_corollary_two_witness :
    let I : FinGraph := ⟨9, k333Graph⟩
    (∀ v : Fin 9, 6 ≤ Nat.card (k333Graph.neighborSet v)) ∧
    k333Graph.Colorable 3 ∧
    ∃ t : ℕ,
      Nonempty (TM2OutputsInTime minDegGe6SolverAux.tm
        ((encodeFinGraph I).map minDegGe6SolverAux.inputAlphabet.invFun)
        (some ((encodeBool true).map minDegGe6SolverAux.outputAlphabet.invFun)) t) ∧
      (t : ℝ) ≤ (minDegGe6SolverConst : ℝ) * (1.3196 : ℝ) ^ (6 : ℝ) := by
  have hdeg : ∀ v : Fin 9, 6 ≤ Nat.card (k333Graph.neighborSet v) :=
    fun v ↦ (natCard_neighborSet_k333Graph v).ge
  have hcol3 := colorable_three_k333Graph
  have hmax : maxDeg k333Graph = 6 := by
    rw [maxDeg_eq_of_forall_le (v₀ := 0) fun w ↦ by
      rw [natCard_neighborSet_k333Graph w, natCard_neighborSet_k333Graph 0]]
    exact natCard_neighborSet_k333Graph 0
  obtain ⟨b, t, hcol, htm, hbound⟩ := minDegGe6SolverAux_spec ⟨9, k333Graph⟩ hdeg
  have hbt : b = true := hcol.mpr hcol3
  rw [hbt] at htm
  have hexp : ((9 : ℕ) : ℝ) - 0.5 * (maxDeg k333Graph : ℝ) = 6 := by
    rw [hmax]; norm_num
  rw [hexp] at hbound
  exact ⟨hdeg, hcol3, t, htm, hbound⟩

/-- Positive low-degree list-2 benchmark on `(mixedBenchGraph, mixedBenchList)` (outside the
minimum-degree-`6` hypothesis yet inside `HasLowDegreeListTwoCondition`): `list3SolverAux` halts
within `list3SolverConst * 1.3196 ^ (17 / 2)` steps and outputs `true`. -/
theorem mixedBenchGraph_theorem_three_witness :
    let I : FinListGraph 3 := ⟨10, mixedBenchGraph, mixedBenchList⟩
    ¬ (∀ v : Fin 10, 6 ≤ Nat.card (mixedBenchGraph.neighborSet v)) ∧
    HasLowDegreeListTwoCondition mixedBenchGraph mixedBenchList ∧
    mixedBenchGraph.HasListColoring mixedBenchList ∧
    ∃ t : ℕ,
      Nonempty (TM2OutputsInTime list3SolverAux.tm
        ((encodeFinListGraph I).map list3SolverAux.inputAlphabet.invFun)
        (some ((encodeBool true).map list3SolverAux.outputAlphabet.invFun)) t) ∧
      (t : ℝ) ≤ (list3SolverConst : ℝ) * (1.3196 : ℝ) ^ (17 / 2 : ℝ) := by
  have hnot6 := not_forall_six_le_natCard_neighborSet_mixedBenchGraph
  have hCond := hasLowDegreeListTwoCondition_mixedBenchGraph
  have hlistCol := hasListColoring_mixedBenchGraph
  have hL2 : ∀ v : Fin 10, 2 ≤ (mixedBenchList v).card := fun v ↦ by
    simp only [mixedBenchList_def]; fin_cases v <;> decide
  have hc3 : listSizeCount mixedBenchList 3 = 7 := by
    rw [listSizeCount_def, show listSizeFinset mixedBenchList 3 =
        {1, 2, 4, 5, 7, 8, 9} by
      ext v; simp only [mem_listSizeFinset, mixedBenchList_def, Finset.mem_insert,
        Finset.mem_singleton]; fin_cases v <;> decide]
    decide
  have hc2 : listSizeCount mixedBenchList 2 = 3 := by
    rw [listSizeCount_def, show listSizeFinset mixedBenchList 2 = {0, 3, 6} by
      ext v; simp only [mem_listSizeFinset, mixedBenchList_def, Finset.mem_insert,
        Finset.mem_singleton]; fin_cases v <;> decide]
    decide
  obtain ⟨b, t, hcol, htm, hbound⟩ :=
    list3SolverAux_spec_two_le ⟨10, mixedBenchGraph, mixedBenchList⟩ hCond hL2
  have hbt : b = true := hcol.mpr hlistCol
  rw [hbt] at htm
  have hexp : listExponent mixedBenchList = (17 / 2 : ℝ) := by
    rw [listExponent_def, hc3, hc2]; norm_num
  rw [hexp] at hbound
  exact ⟨hnot6, hCond, hlistCol, t, htm, hbound⟩

/-- Separation summary: the low-degree list-`2` condition strictly extends minimum degree `6`, and
the uniform minimum-degree-`6` `3`-coloring decision problem is non-trivial (both `true` and
`false` witnesses occur on connected minimum-degree-`6` graphs). -/
theorem theorem_three_strictly_extends_theorem_one :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (L : V → Finset (Fin 3)),
      ¬ (∀ v : V, 6 ≤ Nat.card (G.neighborSet v)) ∧
      HasLowDegreeListTwoCondition G L ∧ G.HasListColoring L) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (∀ v : V, 6 ≤ Nat.card (G.neighborSet v)) ∧ G.Colorable 3) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      (∀ v : V, 6 ≤ Nat.card (G.neighborSet v)) ∧ ¬ G.Colorable 3) :=
  ⟨⟨Fin 10, inferInstance, mixedBenchGraph, mixedBenchList,
      not_forall_six_le_natCard_neighborSet_mixedBenchGraph,
      hasLowDegreeListTwoCondition_mixedBenchGraph, hasListColoring_mixedBenchGraph⟩,
    ⟨Fin 9, inferInstance, k333Graph, fun v ↦ (natCard_neighborSet_k333Graph v).ge,
      colorable_three_k333Graph⟩,
    ⟨Fin 7, inferInstance, completeGraph (Fin 7),
      six_le_natCard_neighborSet_completeGraph_fin_seven,
      not_colorable_three_completeGraph_fin_seven⟩⟩

end Benchmarks

end Papers.arxiv_2104_06547
