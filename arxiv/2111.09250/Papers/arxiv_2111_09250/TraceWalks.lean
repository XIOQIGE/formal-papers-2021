module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09250.FrobeniusBounds
public import Papers.arxiv_2111_09250.Separators
public import Papers.arxiv_2111_09250.TailBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace Walks, Separator Masks, and Edge-Expectation Bounds

Formalization of Appendix A (`thm:tracepowercalculations`, `appendix-norm-bounds.tex:60-153`)
and Section 6.8 (`psdness.tex:1385-1419`) of `arXiv:2111.09250`:

- `AugShape.sepEdges`, `AugShape.separators`, `AugShape.sepUnreachComps`, and
  `sep_comb_exponent_le` (`psdness.tex:1398-1405`).
- `trace_power_ordered_bound` (`thm:tracepowercalculations`, `appendix-norm-bounds.tex:69-153`):
  trace-power expectation upper bound for proper ordered-tuple graph matrices (including arbitrary
  missing edge indicators disjoint from `α.E` and arbitrary isolated vertices `I_α`).
- `bernoulliAverage_markov_lt`: strict Markov inequality under `bernoulliAverage`.
- `ordered_probabilistic_norm_bound` (`psdness.tex:1385-1419`): high-probability spectral norm
  bound for proper ordered-tuple graph matrices at `q = D_V`.
-/

public section

namespace Papers.arxiv_2111_09250

open Finset SimpleGraph Matrix Real
open scoped BigOperators

/-! ### Separator edge set, separator family, and combinatorial exponent -/

/-- Edges of `α.edgeSupport` having both endpoints inside `S` (`E(S)`,
`appendix-norm-bounds.tex:63`). -/
@[expose]
noncomputable def AugShape.sepEdges (α : AugShape) (S : Finset (Fin α.v)) :
    Finset (NonDiagEdge α.v) := by
  classical
  exact α.edgeSupport.filter fun e ↦ ∀ x ∈ e.1, x ∈ S

/-- Membership characterization for `AugShape.sepEdges`. -/
theorem AugShape.mem_sepEdges (α : AugShape) (S : Finset (Fin α.v)) (e : NonDiagEdge α.v) :
    e ∈ α.sepEdges S ↔ e ∈ α.edgeSupport ∧ ∀ x ∈ e.1, x ∈ S := by
  classical simp [AugShape.sepEdges]

/-- Equation lemma for `AugShape.sepEdges`. -/
theorem AugShape.sepEdges_eq (α : AugShape) (S : Finset (Fin α.v)) :
    α.sepEdges S = @Finset.filter _ (fun e ↦ ∀ x ∈ e.1, x ∈ S) (Classical.decPred _)
      α.edgeSupport := by
  classical ext e; simp [AugShape.sepEdges]

/-- Finite set of all vertex separators between `α.U` and `α.V` in `α.toShape.simpleGraph`. -/
@[expose]
noncomputable def AugShape.separators (α : AugShape) : Finset (Finset (Fin α.v)) := by
  classical
  exact Finset.univ.filter fun S ↦ IsVertexSep α.toShape.simpleGraph α.U α.V S

/-- Membership characterization for `AugShape.separators`. -/
theorem AugShape.mem_separators (α : AugShape) (S : Finset (Fin α.v)) :
    S ∈ α.separators ↔ IsVertexSep α.toShape.simpleGraph α.U α.V S := by
  classical simp [AugShape.separators]

/-- Equation lemma for `AugShape.separators`. -/
theorem AugShape.separators_eq (α : AugShape) :
    α.separators =
      @Finset.filter _ (fun S ↦ IsVertexSep α.toShape.simpleGraph α.U α.V S)
        (Classical.decPred _) Finset.univ := by
  let : DecidablePred (fun S : Finset (Fin α.v) ↦
      IsVertexSep α.toShape.simpleGraph α.U α.V S) := Classical.decPred _
  ext S
  exact (AugShape.mem_separators α S).trans
    ⟨fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
      fun h ↦ (Finset.mem_filter.mp h).2⟩

/-- `α.U` is always a vertex separator of `α`, so `α.separators` is nonempty. -/
theorem AugShape.separators_nonempty (α : AugShape) : α.separators.Nonempty := by
  classical
  exact ⟨α.U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isVertexSep_left _ _ _⟩⟩

/-- Combinatorial exponent `|V(α) \ (U_α ∪ V_α)| + |S \ (U_α ∩ V_α)|` appearing in the trace-power
bound for a separator `S` of `α`. -/
@[expose]
def AugShape.sepCombExp (α : AugShape) (S : Finset (Fin α.v)) : ℕ :=
  (Finset.univ \ (α.U ∪ α.V)).card + (S \ (α.U ∩ α.V)).card

/-- Formula for `AugShape.sepCombExp`. -/
theorem AugShape.sepCombExp_eq (α : AugShape) (S : Finset (Fin α.v)) :
    α.sepCombExp S = (Finset.univ \ (α.U ∪ α.V)).card + (S \ (α.U ∩ α.V)).card := rfl

/-- Real algebraic identity for `AugShape.sepCombExp`: for any separator `S` of `α`,
`sepCombExp α S = w(α) + (|S| - (|U_α| + |V_α|) / 2)`. -/
theorem AugShape.sepCombExp_eq_real (α : AugShape) {S : Finset (Fin α.v)}
    (hS : IsVertexSep α.toShape.simpleGraph α.U α.V S) :
    (α.sepCombExp S : ℝ) =
      α.vertexExcess + ((S.card : ℝ) - ((α.U.card + α.V.card : ℕ) : ℝ) / 2) := by
  have hinter : α.U ∩ α.V ⊆ S := inter_subset_of_isVertexSep hS
  have h1 : (Finset.univ \ (α.U ∪ α.V)).card = α.v - (α.U ∪ α.V).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have h2 : (S \ (α.U ∩ α.V)).card = S.card - (α.U ∩ α.V).card :=
    Finset.card_sdiff_of_subset hinter
  have hu : (α.U ∪ α.V).card + (α.U ∩ α.V).card = α.U.card + α.V.card :=
    Finset.card_union_add_card_inter α.U α.V
  have hle1 : (α.U ∪ α.V).card ≤ α.v := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (α.U ∪ α.V)
  have hle2 : (α.U ∩ α.V).card ≤ S.card := Finset.card_le_card hinter
  unfold AugShape.sepCombExp; simp only [AugShape.vertexExcess_eq]
  rw [h1, h2]
  have hz : ((α.v - (α.U ∪ α.V).card + (S.card - (α.U ∩ α.V).card) : ℕ) : ℝ) =
      (α.v : ℝ) - ((α.U ∪ α.V).card : ℝ) + ((S.card : ℝ) - ((α.U ∩ α.V).card : ℝ)) := by
    push_cast [Nat.cast_sub hle1, Nat.cast_sub hle2]; ring
  have huR : ((α.U ∪ α.V).card : ℝ) + ((α.U ∩ α.V).card : ℝ) = (α.U.card : ℝ) + (α.V.card : ℝ) := by
    exact_mod_cast hu
  rw [hz]; push_cast; linarith

/-- Vertices of `α \ S` not reachable from `U_α ∪ V_α` without passing through `S`. -/
@[expose]
noncomputable def AugShape.sepUnreachVerts (α : AugShape) (S : Finset (Fin α.v)) :
    Finset (Fin α.v) := by
  classical
  exact (Finset.univ \ S).filter fun x ↦
    ¬ ∃ a ∈ α.U ∪ α.V, ∃ w : α.toShape.simpleGraph.Walk a x, ∀ y ∈ w.support, y ∉ S

/-- Connected components of `α \ S` unreachable from `U_α ∪ V_α` (`c(α, S)`,
`appendix-norm-bounds.tex:66`). -/
@[expose]
noncomputable def AugShape.sepUnreachComps (α : AugShape) (S : Finset (Fin α.v)) :
    Finset (Finset (Fin α.v)) := by
  classical
  exact (α.sepUnreachVerts S).image fun x ↦
    (Finset.univ \ S).filter fun y ↦
      ∃ w : α.toShape.simpleGraph.Walk x y, ∀ z ∈ w.support, z ∉ S

/-- **Proposition (`psdness.tex:1398-1405`)**: for any separator `S` of `α`,
`|V(α) \ (U ∪ V)| / 2 + (|S| - |U ∩ V|) / 2 + c(α, S) / 2 ≤ w(α)`. -/
theorem sep_comb_exponent_le (α : AugShape) {S : Finset (Fin α.v)}
    (hS : IsVertexSep α.toShape.simpleGraph α.U α.V S) :
    ((Finset.univ \ (α.U ∪ α.V)).card : ℝ) / 2 +
      ((S \ (α.U ∩ α.V)).card : ℝ) / 2 +
      ((α.sepUnreachComps S).card : ℝ) / 2 ≤ α.vertexExcess := by
  classical
  have hc_le : (α.sepUnreachComps S).card ≤ (Finset.univ \ S).card := by
    calc (α.sepUnreachComps S).card
        ≤ (α.sepUnreachVerts S).card := Finset.card_image_le
      _ ≤ (Finset.univ \ S).card := Finset.card_le_card (Finset.filter_subset _ _)
  have hinter : α.U ∩ α.V ⊆ S := inter_subset_of_isVertexSep hS
  have h1 : (Finset.univ \ (α.U ∪ α.V)).card = α.v - (α.U ∪ α.V).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have h2 : (S \ (α.U ∩ α.V)).card = S.card - (α.U ∩ α.V).card :=
    Finset.card_sdiff_of_subset hinter
  have h3 : (Finset.univ \ S).card = α.v - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hu : (α.U ∪ α.V).card + (α.U ∩ α.V).card = α.U.card + α.V.card :=
    Finset.card_union_add_card_inter α.U α.V
  have hle1 : (α.U ∪ α.V).card ≤ α.v := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (α.U ∪ α.V)
  have hle2 : (α.U ∩ α.V).card ≤ S.card := Finset.card_le_card hinter
  have hle3 : S.card ≤ α.v := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hc_le' : ((α.sepUnreachComps S).card : ℝ) ≤ (α.v : ℝ) - (S.card : ℝ) := by
    have : ((α.sepUnreachComps S).card : ℝ) ≤ ((α.v - S.card : ℕ) : ℝ) := by
      exact_mod_cast (h3 ▸ hc_le)
    rwa [Nat.cast_sub hle3] at this
  have huR : ((α.U ∪ α.V).card : ℝ) + ((α.U ∩ α.V).card : ℝ) = (α.U.card : ℝ) + (α.V.card : ℝ) := by
    exact_mod_cast hu
  simp only [AugShape.vertexExcess_eq]
  rw [h1, h2, Nat.cast_sub hle1, Nat.cast_sub hle2]
  push_cast; linarith

/-! ### Step A: Expanding `trace ((M_α^(ordered) (M_α^(ordered))ᵀ)^q)` -/

/-- Closed alternating trace-walk condition on `2 * q` embeddings
`Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)` matching `V`-boundaries between copies `2t` and `2t+1` and
`U`-boundaries between copies `2t+1` and `(2t+2) % (2q)`. -/
@[expose]
def TraceWalk (α : AugShape) (n q : ℕ)
    (Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)) : Prop :=
  (∀ t : Fin q, ∀ v : α.V,
    Φ ⟨2 * t.1, by omega⟩ v.1 = Φ ⟨2 * t.1 + 1, by omega⟩ v.1) ∧
  (∀ t : Fin q, ∀ u : α.U,
    Φ ⟨2 * t.1 + 1, by omega⟩ u.1 =
      Φ ⟨(2 * t.1 + 2) % (2 * q), Nat.mod_lt _ (by have := t.2; omega)⟩ u.1)

/-- Entry formula for the `k`-th power of a matrix `B` (`k ≥ 1`). -/
private lemma matrix_pow_apply_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) : ∀ {k : ℕ}, 1 ≤ k → ∀ a b : ι,
    (B ^ k) a b =
      ∑ u : Fin (k - 1) → ι, ∏ t : Fin k,
        B (if h : t.1 = 0 then a else u ⟨t.1 - 1, by omega⟩)
          (if h' : t.1 + 1 = k then b else u ⟨t.1, by omega⟩)
  | 0, hk, _, _ => by omega
  | 1, _, a, b => by
    simp only [pow_one, Fin.prod_univ_one, Fin.val_zero, ↓reduceDIte, zero_add]
    exact (Fintype.sum_unique (fun _ : Fin 0 → ι ↦ B a b)).symm
  | k + 2, _, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    have ih := matrix_pow_apply_eq B (k := k + 1) (by omega) a
    simp_rw [ih, Finset.sum_mul]
    rw [← Fintype.sum_prod_type']
    let e : ι × (Fin k → ι) ≃ (Fin (k + 1) → ι) :=
      { toFun := fun p i ↦ if hi : i.1 < k then p.2 ⟨i.1, hi⟩ else p.1
        invFun := fun f ↦ (f ⟨k, by omega⟩, fun i ↦ f ⟨i.1, by omega⟩)
        left_inv := fun ⟨c, u⟩ ↦ by
          ext
          · simp
          · simp [Fin.is_lt]
        right_inv := fun f ↦ by
          ext i
          by_cases hi : i.1 < k
          · simp [hi]
          · have hk : i.1 = k := by omega
            simp only [hi, ↓reduceDIte]
            exact congrArg f (Fin.ext hk.symm) }
    refine Fintype.sum_equiv e _ _ fun ⟨c, u⟩ ↦ ?_
    conv_rhs => rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      have hne : t.1 + 1 ≠ k + 2 := by omega
      simp only [Fin.val_castSucc, hne, ↓reduceDIte]
      congr 1
      · by_cases ht0 : t.1 = 0
        · simp [ht0]
        · have hlt : t.1 - 1 < k := by omega
          simp [e, ht0, hlt]
      · by_cases htk : t.1 + 1 = k + 1
        · have hnot : ¬ t.1 < k := by omega
          simp [e, htk, hnot]
        · have hlt : t.1 < k := by omega
          have hnek : t.1 ≠ k := by omega
          simp [e, hlt, hnek]
    · simp only [Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      simp [e]

/-- Trace of `B ^ q` (`q ≥ 1`) expanded as a sum over closed `q`-cycles `u : Fin q → ι`. -/
private lemma trace_pow_eq_sum_cycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {q : ℕ} (hq : 1 ≤ q) :
    (B ^ q).trace =
      ∑ u : Fin q → ι, ∏ t : Fin q, B (u t) (u ⟨(t.1 + 1) % q, Nat.mod_lt _ (by omega)⟩) := by
  simp only [Matrix.trace, Matrix.diag]
  simp_rw [matrix_pow_apply_eq B hq]
  rw [← Fintype.sum_prod_type']
  let e : ι × (Fin (q - 1) → ι) ≃ (Fin q → ι) :=
    { toFun := fun p i ↦ if hi : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
      invFun := fun u ↦ (u ⟨0, by omega⟩, fun i ↦ u ⟨i.1 + 1, by omega⟩)
      left_inv := fun ⟨a, f⟩ ↦ by
        ext
        · simp
        · simp
      right_inv := fun u ↦ by
        ext i
        by_cases hi : i.1 = 0
        · simp only [hi, ↓reduceDIte]; exact congrArg u (Fin.ext hi.symm)
        · simp only [hi, ↓reduceDIte]
          exact congrArg u (Fin.ext (by dsimp only; omega)) }
  refine Fintype.sum_equiv e _ _ fun ⟨a, f⟩ ↦ ?_
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have h1 : (if h : t.1 = 0 then a else f ⟨t.1 - 1, by omega⟩) = e (a, f) t := by
    by_cases ht : t.1 = 0 <;> simp [e, ht]
  have h2 : (if h' : t.1 + 1 = q then a else f ⟨t.1, by omega⟩) =
      e (a, f) ⟨(t.1 + 1) % q, Nat.mod_lt _ (by omega)⟩ := by
    by_cases ht : t.1 + 1 = q
    · simp [e, ht]
    · have hlt : t.1 + 1 < q := by omega
      have hmod : (t.1 + 1) % q = t.1 + 1 := Nat.mod_eq_of_lt hlt
      simp [e, ht, hmod]
  rw [h1, h2]

/-- Helper: reindexing a product over `Fin (2 * q)` into `q` pairs `(2t, 2t + 1)`. -/
private lemma prod_fin_two_mul {q : ℕ} (f : Fin (2 * q) → ℝ) :
    ∏ j : Fin (2 * q), f j =
      ∏ t : Fin q, f ⟨2 * t.1, by omega⟩ * f ⟨2 * t.1 + 1, by omega⟩ := by
  let e : Fin q × Fin 2 ≃ Fin (2 * q) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun j ↦ (⟨j.1 / 2, by omega⟩, ⟨j.1 % 2, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨t, b⟩ ↦ by
        ext
        · dsimp only; omega
        · dsimp only; omega
      right_inv := fun j ↦ by ext; dsimp only; omega }
  rw [← Fintype.prod_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Fin.prod_univ_two]
  simp [e]

/-- Exact expansion of `((α.orderedGraphMatrix n p ω * (α.orderedGraphMatrix n p ω)ᵀ)^q).trace`
over all `2q`-tuples of embeddings satisfying `TraceWalk`. -/
theorem trace_pow_orderedGraphMatrix (α : AugShape) (n : ℕ) (p : ℝ)
    (ω : NonDiagEdge n → Bool) {q : ℕ} (hq : 1 ≤ q) :
    ((α.orderedGraphMatrix n p ω * (α.orderedGraphMatrix n p ω)ᵀ) ^ q).trace =
      ∑ Φ : Fin (2 * q) → (Fin α.v ↪ Fin n),
        @ite ℝ (TraceWalk α n q Φ) (Classical.propDecidable _)
          (∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω) 0 := by
  classical
  let M := α.orderedGraphMatrix n p ω
  have htr : ((M * Mᵀ) ^ q).trace =
      ∑ u : Fin q → (α.U ↪ Fin n), ∑ v : Fin q → (α.V ↪ Fin n),
        ∏ t : Fin q, M (u t) (v t) * M (u ⟨(t.1 + 1) % q, Nat.mod_lt _ (by omega)⟩) (v t) := by
    rw [trace_pow_eq_sum_cycle (M * Mᵀ) hq]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Fintype.prod_sum fun t fV ↦
      M (u t) fV * M (u ⟨(t.1 + 1) % q, Nat.mod_lt _ (by omega)⟩) fV
  rw [htr]
  have hexp : ∀ (u : Fin q → (α.U ↪ Fin n)) (v : Fin q → (α.V ↪ Fin n)),
      ∏ t : Fin q, M (u t) (v t) * M (u ⟨(t.1 + 1) % q, Nat.mod_lt _ (by omega)⟩) (v t) =
      ∑ Φ : Fin (2 * q) → (Fin α.v ↪ Fin n),
        ∏ j : Fin (2 * q),
          if (∀ a : α.U, Φ j a.1 = u ⟨((j.1 + 1) / 2) % q, Nat.mod_lt _ (by omega)⟩ a) ∧
              (∀ b : α.V, Φ j b.1 = v ⟨j.1 / 2, by omega⟩ b) then
            (α.embed (Φ j)).weight p ω
          else 0 := fun u v ↦ by
    have hpair : ∏ t : Fin q, M (u t) (v t) * M (u ⟨(t.1 + 1) % q, Nat.mod_lt _ (by omega)⟩) (v t) =
        ∏ j : Fin (2 * q),
          M (u ⟨((j.1 + 1) / 2) % q, Nat.mod_lt _ (by omega)⟩) (v ⟨j.1 / 2, by omega⟩) := by
      rw [prod_fin_two_mul]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have h1 : (2 * t.1 + 1) / 2 % q = t.1 := by
        rw [show (2 * t.1 + 1) / 2 = t.1 by omega, Nat.mod_eq_of_lt t.2]
      have h2 : (2 * t.1) / 2 = t.1 := by omega
      have h3 : (2 * t.1 + 1 + 1) / 2 % q = (t.1 + 1) % q := by
        congr 1; omega
      have h4 : (2 * t.1 + 1) / 2 = t.1 := by omega
      congr 1
      · congr 1 <;> [exact congrArg u (Fin.ext h1.symm); exact congrArg v (Fin.ext h2.symm)]
      · congr 1 <;> [exact congrArg u (Fin.ext h3.symm); exact congrArg v (Fin.ext h4.symm)]
    rw [hpair]
    let g : Fin (2 * q) → (Fin α.v ↪ Fin n) → ℝ := fun j φ ↦
      if (∀ a : α.U, φ a.1 = u ⟨((j.1 + 1) / 2) % q, Nat.mod_lt _ (by omega)⟩ a) ∧
          (∀ b : α.V, φ b.1 = v ⟨j.1 / 2, by omega⟩ b) then
        (α.embed φ).weight p ω
      else 0
    have hM_eq : ∀ j : Fin (2 * q),
        M (u ⟨((j.1 + 1) / 2) % q, Nat.mod_lt _ (by omega)⟩) (v ⟨j.1 / 2, by omega⟩) =
          ∑ φ : Fin α.v ↪ Fin n, g j φ := fun j ↦ by
      dsimp only [M, g]
      rw [AugShape.orderedGraphMatrix_apply]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      by_cases h : (∀ a : α.U, φ a.1 = u ⟨((j.1 + 1) / 2) % q, Nat.mod_lt _ (by omega)⟩ a) ∧
          (∀ b : α.V, φ b.1 = v ⟨j.1 / 2, by omega⟩ b) <;> simp [h]
    simp_rw [hM_eq]
    exact Fintype.prod_sum g
  simp_rw [hexp]
  -- Swap `∑ u, ∑ v, ∑ Φ` to `∑ Φ, ∑ u, ∑ v`:
  calc ∑ u : Fin q → (α.U ↪ Fin n), ∑ v : Fin q → (α.V ↪ Fin n),
        ∑ Φ : Fin (2 * q) → (Fin α.v ↪ Fin n),
          ∏ j : Fin (2 * q),
            (if (∀ a : α.U, Φ j a.1 = u ⟨((j.1 + 1) / 2) % q, Nat.mod_lt _ (by omega)⟩ a) ∧
                (∀ b : α.V, Φ j b.1 = v ⟨j.1 / 2, by omega⟩ b) then
              (α.embed (Φ j)).weight p ω else 0)
      = ∑ u, ∑ Φ, ∑ v, _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ Φ, ∑ u, ∑ v, _ := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun Φ _ ↦ ?_
        let u₀ : Fin q → (α.U ↪ Fin n) := fun t ↦
          ⟨fun a ↦ Φ ⟨2 * t.1, by omega⟩ a.1,
            fun _ _ h ↦ Subtype.ext ((Φ ⟨2 * t.1, by omega⟩).injective h)⟩
        let v₀ : Fin q → (α.V ↪ Fin n) := fun t ↦
          ⟨fun b ↦ Φ ⟨2 * t.1, by omega⟩ b.1,
            fun _ _ h ↦ Subtype.ext ((Φ ⟨2 * t.1, by omega⟩).injective h)⟩
        have hzero_of_ne : ∀ (u : Fin q → (α.U ↪ Fin n)) (v : Fin q → (α.V ↪ Fin n)),
            (u ≠ u₀ ∨ v ≠ v₀ ∨ ¬ TraceWalk α n q Φ) →
            ∏ j : Fin (2 * q),
              (if (∀ a : α.U, Φ j a.1 = u ⟨((j.1 + 1) / 2) % q, Nat.mod_lt _ (by omega)⟩ a) ∧
                  (∀ b : α.V, Φ j b.1 = v ⟨j.1 / 2, by omega⟩ b) then
                (α.embed (Φ j)).weight p ω else 0) = 0 := by
          intro u v hbad
          by_cases hu : u = u₀
          · by_cases hv : v = v₀
            · subst hu; subst hv
              have hnotW : ¬ TraceWalk α n q Φ := by tauto
              unfold TraceWalk at hnotW
              push Not at hnotW
              by_cases hV : ∀ t : Fin q, ∀ b : α.V,
                  Φ ⟨2 * t.1, by omega⟩ b.1 = Φ ⟨2 * t.1 + 1, by omega⟩ b.1
              · obtain ⟨t, a, hne⟩ := hnotW hV
                refine Finset.prod_eq_zero (Finset.mem_univ ⟨2 * t.1 + 1, by omega⟩) ?_
                refine ite_eq_right fun h ↦ hne ?_
                have ha := h.1 a
                have hidx : ((2 * t.1 + 1 + 1) / 2) % q = (t.1 + 1) % q := by congr 1; omega
                have h2 : 2 * ((t.1 + 1) % q) = (2 * t.1 + 2) % (2 * q) := by
                  by_cases hlt : t.1 + 1 < q
                  · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
                  · have htq : t.1 + 1 = q := by omega
                    rw [htq, Nat.mod_self, show 2 * t.1 + 2 = 2 * q by omega, Nat.mod_self]
                simpa only [u₀, hidx, h2, Function.Embedding.coeFn_mk] using ha
              · push Not at hV
                obtain ⟨t, b, hne⟩ := hV
                refine Finset.prod_eq_zero (Finset.mem_univ ⟨2 * t.1 + 1, by omega⟩) ?_
                refine ite_eq_right fun h ↦ hne ?_
                have hb := h.2 b
                have hfin : (⟨(2 * t.1 + 1) / 2, by omega⟩ : Fin q) = t :=
                  Fin.ext (by dsimp only; omega)
                rw [hfin] at hb
                exact hb.symm
            · have : ∃ t : Fin q, ∃ b : α.V, v t b ≠ v₀ t b := by
                by_contra hall; push Not at hall
                exact hv (funext fun t ↦ Function.Embedding.ext fun b ↦ hall t b)
              obtain ⟨t, b, hne⟩ := this
              refine Finset.prod_eq_zero (Finset.mem_univ ⟨2 * t.1, by omega⟩) ?_
              refine ite_eq_right fun h ↦ hne ?_
              have hb := h.2 b
              have hfin : (⟨(2 * t.1) / 2, by omega⟩ : Fin q) = t :=
                Fin.ext (by dsimp only; omega)
              rw [hfin] at hb
              exact hb.symm
          · have : ∃ t : Fin q, ∃ a : α.U, u t a ≠ u₀ t a := by
              by_contra hall; push Not at hall
              exact hu (funext fun t ↦ Function.Embedding.ext fun a ↦ hall t a)
            obtain ⟨t, a, hne⟩ := this
            refine Finset.prod_eq_zero (Finset.mem_univ ⟨2 * t.1, by omega⟩) ?_
            refine ite_eq_right fun h ↦ hne ?_
            have ha := h.1 a
            have hfin : (⟨((2 * t.1 + 1) / 2) % q, Nat.mod_lt _ (by omega)⟩ : Fin q) = t := by
              apply Fin.ext; dsimp only
              rw [show (2 * t.1 + 1) / 2 = t.1 by omega, Nat.mod_eq_of_lt t.2]
            rw [hfin] at ha
            exact ha.symm
        by_cases hW : TraceWalk α n q Φ
        · simp only [hW, ↓reduceIte]
          rw [Finset.sum_eq_single u₀]
          · rw [Finset.sum_eq_single v₀]
            · refine Finset.prod_congr rfl fun j _ ↦ ?_
              refine ite_eq_left ⟨fun a ↦ ?_, fun b ↦ ?_⟩
              · rcases Nat.even_or_odd' j.1 with ⟨t, ht | ht⟩
                · have htq : t < q := by omega
                  have hidx : ((j.1 + 1) / 2) % q = t := by
                    rw [show (j.1 + 1) / 2 = t by omega, Nat.mod_eq_of_lt htq]
                  simp only [u₀, hidx]
                  exact congrArg (fun k ↦ Φ k a.1) (Fin.ext ht)
                · have htq : t < q := by omega
                  have hidx : ((j.1 + 1) / 2) % q = (t + 1) % q := by
                    congr 1; omega
                  have h2 : 2 * ((t + 1) % q) = (2 * t + 2) % (2 * q) := by
                    by_cases hlt : t + 1 < q
                    · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
                    · have htq' : t + 1 = q := by omega
                      rw [htq', Nat.mod_self, show 2 * t + 2 = 2 * q by omega, Nat.mod_self]
                  simp only [u₀, hidx, h2, Function.Embedding.coeFn_mk]
                  have hj : j = ⟨2 * t + 1, by omega⟩ := Fin.ext ht
                  exact (congrArg (fun k ↦ Φ k a.1) hj).trans (hW.2 ⟨t, htq⟩ a)
              · rcases Nat.even_or_odd' j.1 with ⟨t, ht | ht⟩
                · have htq : t < q := by omega
                  have hidx : j.1 / 2 = t := by omega
                  simp only [v₀, hidx]
                  exact congrArg (fun k ↦ Φ k b.1) (Fin.ext ht)
                · have htq : t < q := by omega
                  have hidx : j.1 / 2 = t := by omega
                  simp only [v₀, hidx]
                  have hj : j = ⟨2 * t + 1, by omega⟩ := Fin.ext ht
                  change Φ j b.1 = Φ ⟨2 * t, by omega⟩ b.1
                  exact (congrArg (fun k ↦ Φ k b.1) hj).trans (hW.1 ⟨t, htq⟩ b).symm
            · intro v _ hne; exact hzero_of_ne u₀ v (Or.inr (Or.inl hne))
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro u _ hne
            exact Finset.sum_eq_zero fun v _ ↦ hzero_of_ne u v (Or.inl hne)
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hW, ↓reduceIte]
          exact Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦
            hzero_of_ne u v (Or.inr (Or.inr hW))

/-! ### Step B: Expectation factorization, separator property, and edge-weight bound -/

/-- Single-edge expectation factor `E[χ(ω_e)^k · (1 - ω_e)^{hasMiss}]`. -/
private noncomputable def expEdge (p : ℝ) (k : ℕ) (hasMiss : Bool) : ℝ :=
  (1 - p) * (pBiasedChar p false) ^ k +
    if hasMiss then 0 else p * (pBiasedChar p true) ^ k

/-- Upper bound `|expEdge p k hasMiss| ≤ (√((1 - p) / p))^(k - 2)` and vanishing at `(1, false)`. -/
private lemma abs_expEdge_le {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (k : ℕ) (hasMiss : Bool) :
    |expEdge p k hasMiss| ≤ (Real.sqrt ((1 - p) / p)) ^ (k - 2) ∧
    (k = 1 → hasMiss = false → expEdge p k hasMiss = 0) := by
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hbase_ge1 : 1 ≤ Real.sqrt ((1 - p) / p) := by
    rw [Real.le_sqrt (by norm_num) (div_nonneg h1p.le hp0.le), one_pow, le_div_iff₀ hp0]
    linarith
  constructor
  · cases k with
    | zero =>
      simp only [Nat.zero_sub, pow_zero, expEdge, pow_zero, mul_one]
      cases hasMiss
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [show (1 - p) + p = 1 by ring, abs_one]
      · simp only [↓reduceIte, add_zero, abs_of_nonneg h1p.le]
        linarith
    | succ k' =>
      cases k' with
      | zero =>
        simp only [expEdge, zero_add, Nat.reduceSub, pow_zero, pow_one]
        cases hasMiss
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [pBiasedChar_expect_zero hp0 hp1, abs_zero]; norm_num
        · simp only [↓reduceIte, add_zero]
          have h1 := abs_expect_pBiasedChar_pow_missing_le hp0 hp12 (k := 1) le_rfl
          have h2 : (Real.sqrt ((1 - p) / p)) ^ ((1 : ℤ) - 2) ≤ 1 := by
            have : ((1 : ℤ) - 2) = -1 := by norm_num
            rw [this, _root_.zpow_neg_one]
            exact inv_le_one_of_one_le₀ hbase_ge1
          simpa only [pow_one] using h1.trans h2
      | succ m =>
        have hsub : m + 2 - 2 = m := by omega
        have hz : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
        rw [hsub]
        cases hasMiss
        · have h1 := abs_expect_pBiasedChar_pow_le hp0 hp12 (k := m + 2) (by omega)
          rw [hz, zpow_natCast] at h1
          simpa only [expEdge, Bool.false_eq_true, ↓reduceIte] using h1
        · have h1 := abs_expect_pBiasedChar_pow_missing_le hp0 hp12 (k := m + 2) (by omega)
          rw [hz, zpow_natCast] at h1
          simpa only [expEdge, ↓reduceIte, add_zero] using h1
  · rintro rfl rfl
    simpa only [expEdge, pow_one, Bool.false_eq_true, ↓reduceIte] using
      pBiasedChar_expect_zero hp0 hp1

/-- Multiplicity of graph edge `e` across the `2q` copies of `α.edgeSupport` under `Φ`. -/
private noncomputable def mulE (α : AugShape) {n q : ℕ}
    (Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)) (e : NonDiagEdge n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin (2 * q) ↦
    e ∈ α.edgeSupport.map (mapNonDiagEdgeEmb (Φ j))).card

/-- Whether graph edge `e` appears as a missing-edge indicator in at least one copy of `Φ`. -/
private noncomputable def hasF (α : AugShape) {n q : ℕ}
    (Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)) (e : NonDiagEdge n) : Bool := by
  classical
  exact decide (∃ j : Fin (2 * q), e ∈ α.F_miss.map (mapNonDiagEdgeEmb (Φ j)))

/-- Exact product factorization of `E[∏ j, (α.embed (Φ j)).weight p ω]` for a proper shape `α`
with `Q_quasi = 0`. -/
private lemma bernoulliAverage_traceWalk_eq_prod {n q : ℕ} {p : ℝ}
    (α : AugShape) (hE : α.E.Nodup) (hQ : α.Q_quasi = 0)
    (Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω) =
      ∏ e : NonDiagEdge n, expEdge p (mulE α Φ e) (hasF α Φ e) := by
  classical
  let g : NonDiagEdge n → Bool → ℝ := fun e b ↦
    (pBiasedChar p b) ^ (mulE α Φ e) * (if hasF α Φ e then (if b then 0 else 1) else 1)
  have hfn : ∀ ω : NonDiagEdge n → Bool,
      ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω = ∏ e : NonDiagEdge n, g e (ω e) := by
    intro ω
    have hw : ∀ j : Fin (2 * q),
        (α.embed (Φ j)).weight p ω =
          ∏ e : NonDiagEdge n,
            (if e ∈ α.edgeSupport.map (mapNonDiagEdgeEmb (Φ j)) then pBiasedChar p (ω e) else 1) *
            (if e ∈ α.F_miss.map (mapNonDiagEdgeEmb (Φ j)) then (if ω e then 0 else 1) else 1) := by
      intro j
      simp only [AugRibbon.weight_eq,
        AugShape.embed_E, AugShape.embed_F_miss, AugShape.embed_Q_quasi]
      simp only [hQ, Multiset.map_zero, Multiset.prod_zero, mul_one]
      have hchar : pBiasedCharMultiset p (α.E.map (mapNonDiagEdge (Φ j))) ω =
          ∏ e : NonDiagEdge n,
            if e ∈ α.edgeSupport.map (mapNonDiagEdgeEmb (Φ j)) then pBiasedChar p (ω e) else 1 := by
        have hnodup : (α.E.map (mapNonDiagEdge (Φ j))).Nodup :=
          hE.map (mapNonDiagEdge_injective (Φ j))
        have hset : (α.E.map (mapNonDiagEdge (Φ j))).toFinset =
            α.edgeSupport.map (mapNonDiagEdgeEmb (Φ j)) := by
          ext e
          simp [AugShape.edgeSupport_eq]
        have hval : (α.E.map (mapNonDiagEdge (Φ j))).toFinset.val =
            α.E.map (mapNonDiagEdge (Φ j)) := Multiset.dedup_eq_self.mpr hnodup
        conv_lhs => rw [← hval, hset]
        rw [pBiasedCharMultiset_val_eq_set, pBiasedCharSet_eq_prod]
        simpa [Finset.univ_inter] using
          (Finset.prod_ite_mem Finset.univ (α.edgeSupport.map (mapNonDiagEdgeEmb (Φ j)))
            (fun e ↦ pBiasedChar p (ω e))).symm
      have hind : indSetIndicator (α.F_miss.map (mapNonDiagEdgeEmb (Φ j))) ω =
          ∏ e : NonDiagEdge n,
            if e ∈ α.F_miss.map (mapNonDiagEdgeEmb (Φ j)) then (if ω e then 0 else 1) else 1 := by
        rw [indSetIndicator_eq_prod]
        simpa [Finset.univ_inter] using
          (Finset.prod_ite_mem Finset.univ (α.F_miss.map (mapNonDiagEdgeEmb (Φ j)))
            (fun e ↦ if ω e then (0 : ℝ) else 1)).symm
      rw [hchar, hind, ← Finset.prod_mul_distrib]
    simp_rw [hw]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      rfl
    · by_cases hF : ∃ j : Fin (2 * q), e ∈ α.F_miss.map (mapNonDiagEdgeEmb (Φ j))
      · have htrue : hasF α Φ e = true := decide_eq_true hF
        rw [htrue]; simp only [↓reduceIte]
        cases hω : ω e
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact Finset.prod_eq_one fun j _ ↦ by split_ifs <;> rfl
        · simp only [↓reduceIte]
          obtain ⟨j₀, hj₀⟩ := hF
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      · have hfalse : hasF α Φ e = false := decide_eq_false hF
        rw [hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        push Not at hF
        exact Finset.prod_eq_one fun j _ ↦ ite_eq_right (hF j)
  simp_rw [hfn, bernoulliAverage_prod_factor]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  dsimp only [g, expEdge]
  cases hasF α Φ e <;> simp

/-- Whether vertex `x` in copy `j` appears in some strictly earlier copy `j' < j`. -/
@[expose]
noncomputable def hasLeft {α : AugShape} {n q : ℕ}
    (Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)) (j : Fin (2 * q)) (x : Fin α.v) : Bool := by
  classical
  exact decide (∃ j' : Fin (2 * q), j'.1 < j.1 ∧ ∃ y : Fin α.v, Φ j' y = Φ j x)

/-- Formula for `hasLeft`. -/
theorem hasLeft_eq {α : AugShape} {n q : ℕ}
    (Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)) (j : Fin (2 * q)) (x : Fin α.v) :
    hasLeft Φ j x =
      @decide (∃ j' : Fin (2 * q), j'.1 < j.1 ∧ ∃ y : Fin α.v, Φ j' y = Φ j x)
        (Classical.propDecidable _) := by
  classical simp [hasLeft]

/-- Whether vertex `x` in copy `j` appears in some strictly later copy `j' > j`. -/
@[expose]
noncomputable def hasRight {α : AugShape} {n q : ℕ}
    (Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)) (j : Fin (2 * q)) (x : Fin α.v) : Bool := by
  classical
  exact decide (∃ j' : Fin (2 * q), j.1 < j'.1 ∧ ∃ y : Fin α.v, Φ j' y = Φ j x)

/-- Formula for `hasRight`. -/
theorem hasRight_eq {α : AugShape} {n q : ℕ}
    (Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)) (j : Fin (2 * q)) (x : Fin α.v) :
    hasRight Φ j x =
      @decide (∃ j' : Fin (2 * q), j.1 < j'.1 ∧ ∃ y : Fin α.v, Φ j' y = Φ j x)
        (Classical.propDecidable _) := by
  classical simp [hasRight]

/-- Left boundary of copy `j`: `α.U` for even copies (`α`) and `α.V` for odd copies (`αᵀ`). -/
@[expose]
def leftBdy (α : AugShape) {q : ℕ} (j : Fin (2 * q)) : Finset (Fin α.v) :=
  if j.1 % 2 = 0 then α.U else α.V

/-- Formula for `leftBdy`. -/
theorem leftBdy_eq (α : AugShape) {q : ℕ} (j : Fin (2 * q)) :
    leftBdy α j = if j.1 % 2 = 0 then α.U else α.V := rfl

/-- Right boundary of copy `j`: `α.V` for even copies (`α`) and `α.U` for odd copies (`αᵀ`). -/
@[expose]
def rightBdy (α : AugShape) {q : ℕ} (j : Fin (2 * q)) : Finset (Fin α.v) :=
  if j.1 % 2 = 0 then α.V else α.U

/-- Formula for `rightBdy`. -/
theorem rightBdy_eq (α : AugShape) {q : ℕ} (j : Fin (2 * q)) :
    rightBdy α j = if j.1 % 2 = 0 then α.V else α.U := rfl

/-- Separator `S_j = { x | L j x = true ∧ R j x = true }` determined by a bitmask `(L, R)`. -/
@[expose]
def sepOfMask {α : AugShape} {q : ℕ}
    (L R : Fin (2 * q) → Fin α.v → Bool) (j : Fin (2 * q)) : Finset (Fin α.v) :=
  Finset.univ.filter fun x ↦ L j x = true ∧ R j x = true

/-- Formula for `sepOfMask`. -/
theorem sepOfMask_eq {α : AugShape} {q : ℕ}
    (L R : Fin (2 * q) → Fin α.v → Bool) (j : Fin (2 * q)) :
    sepOfMask L R j = Finset.univ.filter fun x ↦ L j x = true ∧ R j x = true := rfl

/-- Boundary continuity: in any `TraceWalk`, `Φ j x = Φ (j - 1) x` for `x ∈ leftBdy α j` (`j ≥ 1`)
and `Φ j x = Φ (j + 1) x` for `x ∈ rightBdy α j` (`j + 1 < 2q`). -/
theorem traceWalk_boundary_eq {α : AugShape} {n q : ℕ} (hq : 1 ≤ q)
    {Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)} (hW : TraceWalk α n q Φ) :
    (∀ (j : Fin (2 * q)) (hj : 1 ≤ j.1) (x : Fin α.v),
      x ∈ leftBdy α j → Φ ⟨j.1 - 1, by omega⟩ x = Φ j x) ∧
    (∀ (j : Fin (2 * q)) (hj : j.1 + 1 < 2 * q) (x : Fin α.v),
      x ∈ rightBdy α j → Φ ⟨j.1 + 1, hj⟩ x = Φ j x) ∧
    (∀ (x : Fin α.v), x ∈ α.U → Φ ⟨2 * q - 1, by omega⟩ x = Φ ⟨0, by omega⟩ x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj x hx
    unfold leftBdy at hx
    rcases Nat.even_or_odd' j.1 with ⟨t, ht | ht⟩
    · have hev : j.1 % 2 = 0 := by omega
      rw [ite_eq_left hev] at hx
      have ht1 : 1 ≤ t := by omega
      have hmod : (2 * (t - 1) + 2) % (2 * q) = j.1 := by
        rw [show 2 * (t - 1) + 2 = j.1 by omega, Nat.mod_eq_of_lt j.2]
      have h1 : (⟨j.1 - 1, by omega⟩ : Fin (2 * q)) = ⟨2 * (t - 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : j = ⟨(2 * (t - 1) + 2) % (2 * q), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext hmod.symm
      exact (congrArg (fun k ↦ Φ k x) h1).trans
        ((hW.2 ⟨t - 1, by omega⟩ ⟨x, hx⟩).trans (congrArg (fun k ↦ Φ k x) h2.symm))
    · have hodd : j.1 % 2 ≠ 0 := by omega
      rw [ite_eq_right hodd] at hx
      have h1 : (⟨j.1 - 1, by omega⟩ : Fin (2 * q)) = ⟨2 * t, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : j = ⟨2 * t + 1, by omega⟩ := Fin.ext ht
      exact (congrArg (fun k ↦ Φ k x) h1).trans
        ((hW.1 ⟨t, by omega⟩ ⟨x, hx⟩).trans (congrArg (fun k ↦ Φ k x) h2.symm))
  · intro j hj x hx
    unfold rightBdy at hx
    rcases Nat.even_or_odd' j.1 with ⟨t, ht | ht⟩
    · have hev : j.1 % 2 = 0 := by omega
      rw [ite_eq_left hev] at hx
      have h1 : (⟨j.1 + 1, hj⟩ : Fin (2 * q)) = ⟨2 * t + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : j = ⟨2 * t, by omega⟩ := Fin.ext ht
      exact (congrArg (fun k ↦ Φ k x) h1).trans
        ((hW.1 ⟨t, by omega⟩ ⟨x, hx⟩).symm.trans (congrArg (fun k ↦ Φ k x) h2.symm))
    · have hodd : j.1 % 2 ≠ 0 := by omega
      rw [ite_eq_right hodd] at hx
      have hmod : (2 * t + 2) % (2 * q) = j.1 + 1 := by
        rw [show 2 * t + 2 = j.1 + 1 by omega, Nat.mod_eq_of_lt hj]
      have h1 : (⟨j.1 + 1, hj⟩ : Fin (2 * q)) = ⟨(2 * t + 2) % (2 * q), Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext hmod.symm
      have h2 : j = ⟨2 * t + 1, by omega⟩ := Fin.ext ht
      rw [h1, h2]
      exact (hW.2 ⟨t, by omega⟩ ⟨x, hx⟩).symm
  · intro x hx
    have hmod : (2 * (q - 1) + 2) % (2 * q) = 0 := by
      rw [show 2 * (q - 1) + 2 = 2 * q by omega, Nat.mod_self]
    have h1 : (⟨2 * q - 1, by omega⟩ : Fin (2 * q)) = ⟨2 * (q - 1) + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have h2 : (⟨0, by omega⟩ : Fin (2 * q)) =
        ⟨(2 * (q - 1) + 2) % (2 * q), Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod.symm
    rw [h1, h2]
    exact hW.2 ⟨q - 1, by omega⟩ ⟨x, hx⟩

/-- Helper: if a mapped edge `mapNonDiagEdge (Φ j) e₀` appears in copy `j' < j` (resp. `j' > j`),
then BOTH endpoints of `e₀` have `hasLeft Φ j _ = true` (resp. `hasRight Φ j _ = true`). -/
private lemma hasLeft_hasRight_of_edge_other_copy {α : AugShape} {n q : ℕ}
    (Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)) {j j' : Fin (2 * q)}
    {e₀ e₁ : NonDiagEdge α.v} (hEq : mapNonDiagEdge (Φ j') e₁ = mapNonDiagEdge (Φ j) e₀)
    {x : Fin α.v} (hx : x ∈ e₀.1) :
    (j'.1 < j.1 → hasLeft Φ j x = true) ∧ (j.1 < j'.1 → hasRight Φ j x = true) := by
  have hmem : Φ j x ∈ (mapNonDiagEdge (Φ j) e₀).1 :=
    (mem_mapNonDiagEdge_iff (Φ j) e₀ (Φ j x)).mpr ⟨x, hx, rfl⟩
  rw [← hEq] at hmem
  obtain ⟨y, _, hy⟩ := (mem_mapNonDiagEdge_iff (Φ j') e₁ (Φ j x)).mp hmem
  constructor
  · intro hlt; exact decide_eq_true ⟨j', hlt, y, hy⟩
  · intro hgt; exact decide_eq_true ⟨j', hgt, y, hy⟩

/-- Helper: if an edge `e₀ ∈ α.E` has `hasLeft Φ j x = false` or `hasRight Φ j x = false` such that
NO other copy `j' ≠ j` contains `mapNonDiagEdge (Φ j) e₀` (specifically, one endpoint has
`hasLeft = false` and one endpoint has `hasRight = false`), and `α.E` is disjoint from `α.F_miss`,
then the expectation of `Φ` vanishes! -/
private lemma bernoulliAverage_eq_zero_of_unique_edge {n q : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (α : AugShape) (hE : α.E.Nodup) (hQ : α.Q_quasi = 0)
    (hdisj : ∀ e ∈ α.E, e ∉ α.F_miss)
    (Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)) (j : Fin (2 * q))
    {e₀ : NonDiagEdge α.v} (he₀ : e₀ ∈ α.E)
    {x y : Fin α.v} (hx : x ∈ e₀.1) (hy : y ∈ e₀.1)
    (hnoR : hasRight Φ j x = false) (hnoL : hasLeft Φ j y = false) :
    Cslib.BitString.bernoulliAverage p (fun ω ↦ ∏ k : Fin (2 * q), (α.embed (Φ k)).weight p ω) =
      0 := by
  classical
  rw [bernoulliAverage_traceWalk_eq_prod α hE hQ Φ]
  let e : NonDiagEdge n := mapNonDiagEdge (Φ j) e₀
  refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
  have hno_other : ∀ (j' : Fin (2 * q)) (e₁ : NonDiagEdge α.v),
      mapNonDiagEdge (Φ j') e₁ = e → j' = j := by
    intro j' e₁ hEq
    rcases lt_trichotomy j'.1 j.1 with hlt | heq | hgt
    · have := (hasLeft_hasRight_of_edge_other_copy Φ hEq hy).1 hlt
      simp [this] at hnoL
    · exact Fin.ext heq
    · have := (hasLeft_hasRight_of_edge_other_copy Φ hEq hx).2 hgt
      simp [this] at hnoR
  have hmul1 : mulE α Φ e = 1 := by
    unfold mulE
    have hfilt : (Finset.univ.filter fun k : Fin (2 * q) ↦
        e ∈ α.edgeSupport.map (mapNonDiagEdgeEmb (Φ k))) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.mem_map,
        mapNonDiagEdgeEmb_apply]
      constructor
      · rintro ⟨e₁, _, hEq⟩; exact hno_other k e₁ hEq
      · rintro rfl; exact ⟨e₀, Multiset.mem_toFinset.mpr he₀, rfl⟩
    rw [hfilt, Finset.card_singleton]
  have hF0 : hasF α Φ e = false := by
    unfold hasF
    rw [decide_eq_false_iff_not]
    rintro ⟨k, hk⟩
    obtain ⟨e₁, he₁F, hEq⟩ := Finset.mem_map.mp hk
    have hkj : k = j := hno_other k e₁ hEq
    subst hkj
    have heq : e₁ = e₀ := mapNonDiagEdge_injective (Φ k) hEq
    subst heq
    exact hdisj e₁ he₀ he₁F
  exact (abs_expEdge_le hp0 hp12 (mulE α Φ e) (hasF α Φ e)).2 hmul1 hF0

/-- **Separator property**: for any nonzero-expectation `TraceWalk` `Φ` of a proper shape `α` with
`α.E` disjoint from `α.F_miss`, `sepOfMask (hasLeft Φ) (hasRight Φ) j` is a vertex separator of
`α.toShape.simpleGraph` between `α.U` and `α.V` for every interior copy `1 ≤ j ≤ 2q - 2`. -/
private lemma sepOfMask_isVertexSep {n q : ℕ} {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (α : AugShape) (hE : α.E.Nodup) (hQ : α.Q_quasi = 0)
    (hdisj : ∀ e ∈ α.E, e ∉ α.F_miss)
    {Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)} (hW : TraceWalk α n q Φ)
    (hne : Cslib.BitString.bernoulliAverage p
      (fun ω ↦ ∏ k : Fin (2 * q), (α.embed (Φ k)).weight p ω) ≠ 0)
    (j : Fin (2 * q)) (hj1 : 1 ≤ j.1) (hj2 : j.1 + 1 < 2 * q) :
    IsVertexSep α.toShape.simpleGraph α.U α.V (sepOfMask (hasLeft Φ) (hasRight Φ) j) := by
  have hb := traceWalk_boundary_eq (by omega) hW
  -- Suffices to show `sepOfMask` separates `leftBdy α j` from `rightBdy α j`:
  suffices hLR : IsVertexSep α.toShape.simpleGraph (leftBdy α j) (rightBdy α j)
      (sepOfMask (hasLeft Φ) (hasRight Φ) j) by
    unfold leftBdy rightBdy at hLR
    split_ifs at hLR
    · exact hLR
    · exact isVertexSep_comm.mp hLR
  intro a ha b hbR w
  by_contra hno
  push Not at hno
  -- Every vertex `v ∈ w.support` is outside `S_j`:
  have haL : hasLeft Φ j a = true := by
    refine decide_eq_true ⟨⟨j.1 - 1, by omega⟩, by change j.1 - 1 < j.1; omega, a, hb.1 j hj1 a ha⟩
  have hbRt : hasRight Φ j b = true := by
    refine decide_eq_true ⟨⟨j.1 + 1, hj2⟩, by change j.1 < j.1 + 1; omega, b, hb.2.1 j hj2 b hbR⟩
  have hbL : hasLeft Φ j b = false := by
    let b' : Fin α.v := b
    have hnotS : b' ∉ sepOfMask (hasLeft Φ) (hasRight Φ) j := hno b w.end_mem_support
    exact Bool.eq_false_iff.mpr fun hLt ↦
      hnotS (by unfold sepOfMask; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLt, hbRt⟩)
  -- Find an edge `(x, y)` along `w` with `hasLeft x = true` and `hasLeft y = false`:
  let G : SimpleGraph (Fin α.v) := α.toShape.simpleGraph
  have hstep : ∀ {u v : Fin α.v} (pW : G.Walk u v),
      (∀ z ∈ pW.support, z ∉ sepOfMask (hasLeft Φ) (hasRight Φ) j) →
      hasLeft Φ j u = true → hasLeft Φ j v = false →
      ∃ x y : Fin α.v, G.Adj x y ∧
        x ∉ sepOfMask (hasLeft Φ) (hasRight Φ) j ∧
        hasLeft Φ j x = true ∧ hasLeft Φ j y = false := by
    intro u v pW
    induction pW with
    | @nil u => intro _ h1 h2; rw [h1] at h2; cases h2
    | @cons u c v huc pW' ih =>
      intro hnot huL hvL
      by_cases hcL : hasLeft Φ j c = true
      · exact ih (fun z hz ↦ hnot z (by simp [hz])) hcL hvL
      · exact ⟨u, c, huc, hnot u (by simp), huL, Bool.eq_false_iff.mpr hcL⟩
  obtain ⟨x, y, hadj, hxnotS, hxL, hyL⟩ := hstep w hno haL hbL
  have hxR : hasRight Φ j x = false :=
    Bool.eq_false_iff.mpr fun hRt ↦
      hxnotS (by unfold sepOfMask; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL, hRt⟩)
  obtain ⟨hxy, hexy⟩ := (Shape.simpleGraph_adj (α := α.toShape)).mp hadj
  let e₀ : NonDiagEdge α.v := ⟨s(x, y), Sym2.mk_isDiag_iff.not.mpr hxy⟩
  exact hne (bernoulliAverage_eq_zero_of_unique_edge hp0 hp12 α hE hQ hdisj Φ j hexy
    (Sym2.mem_mk_left x y) (Sym2.mem_mk_right x y) hxR hyL)

/-- Isolated-vertex property: if `Φ` has nonzero expectation and `x ∉ U ∪ V` has neither left nor
right appearances at copy `j`, then `x ∈ α.isolatedVerts`. -/
private lemma isolated_of_not_left_not_right {n q : ℕ} {p : ℝ} (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (α : AugShape) (hE : α.E.Nodup) (hQ : α.Q_quasi = 0)
    (hdisj : ∀ e ∈ α.E, e ∉ α.F_miss)
    {Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)}
    (hne : Cslib.BitString.bernoulliAverage p
      (fun ω ↦ ∏ k : Fin (2 * q), (α.embed (Φ k)).weight p ω) ≠ 0)
    (j : Fin (2 * q)) (x : Fin α.v) (hxU : x ∉ α.U) (hxV : x ∉ α.V)
    (hnoL : hasLeft Φ j x = false) (hnoR : hasRight Φ j x = false) :
    x ∈ α.isolatedVerts := by
  classical
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU, hxV, fun e₀ he₀ hxmem ↦ ?_⟩
  exact hne (bernoulliAverage_eq_zero_of_unique_edge hp0 hp12 α hE hQ hdisj Φ j he₀
    hxmem hxmem hnoR hnoL)

/-- Interior copy indices `{ j : Fin (2 * q) | 1 ≤ j ∧ j + 1 < 2q }`. -/
@[expose]
def interiorCopies (q : ℕ) : Finset (Fin (2 * q)) :=
  Finset.univ.filter fun j : Fin (2 * q) ↦ 1 ≤ j.1 ∧ j.1 + 1 < 2 * q

/-- Formula for `interiorCopies`. -/
theorem interiorCopies_eq (q : ℕ) :
    interiorCopies q = Finset.univ.filter fun j : Fin (2 * q) ↦ 1 ≤ j.1 ∧ j.1 + 1 < 2 * q := rfl

/-- Number of interior copies is `2 * q - 2` when `1 ≤ q`. -/
theorem card_interiorCopies {q : ℕ} (hq : 1 ≤ q) :
    (interiorCopies q).card = 2 * q - 2 := by
  let e : Fin (2 * q - 2) ↪ Fin (2 * q) :=
    ⟨fun i ↦ ⟨i.1 + 1, by omega⟩, fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
  have he_val : ∀ i : Fin (2 * q - 2), (e i).1 = i.1 + 1 := fun _ ↦ rfl
  have heq : interiorCopies q = Finset.univ.map e := by
    ext j
    simp only [interiorCopies, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by rw [he_val]; dsimp only; omega)⟩
    · rintro ⟨i, rfl⟩; rw [he_val]; have := i.2; omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Edge-expectation bound: for proper `α` (`Q_quasi = 0`) and `0 < p ≤ 1/2`,
`|E[∏ j, weight(Φ j)]| ≤ ∏_{j ∈ interiorCopies q} (√((1-p)/p))^{|E(S_j)|}`. -/
theorem abs_bernoulliAverage_traceWalk_le {n q : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (α : AugShape) (hE : α.E.Nodup) (hQ : α.Q_quasi = 0)
    (Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)) :
    |Cslib.BitString.bernoulliAverage p
        (fun ω ↦ ∏ j : Fin (2 * q), (α.embed (Φ j)).weight p ω)| ≤
      ∏ j ∈ interiorCopies q,
        (Real.sqrt ((1 - p) / p)) ^ (α.sepEdges (sepOfMask (hasLeft Φ) (hasRight Φ) j)).card := by
  classical
  have hp1 : p < 1 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hbase_ge1 : 1 ≤ Real.sqrt ((1 - p) / p) := by
    rw [Real.le_sqrt (by norm_num) (div_nonneg h1p.le hp0.le), one_pow, le_div_iff₀ hp0]
    linarith
  rw [bernoulliAverage_traceWalk_eq_prod α hE hQ Φ, Finset.abs_prod]
  have h1 : ∏ e : NonDiagEdge n, |expEdge p (mulE α Φ e) (hasF α Φ e)| ≤
      ∏ e : NonDiagEdge n, (Real.sqrt ((1 - p) / p)) ^ (mulE α Φ e - 2) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      (fun e _ ↦ (abs_expEdge_le hp0 hp12 _ _).1)
  rw [Finset.prod_pow_eq_pow_sum] at h1
  rw [Finset.prod_pow_eq_pow_sum]
  refine h1.trans (pow_le_pow_right₀ hbase_ge1 ?_)
  -- Inject middle appearances of each edge `e` into `Sigma (j ∈ interiorCopies q) (sepEdges S_j)`:
  let apps : NonDiagEdge n → Finset (Fin (2 * q)) := fun e ↦
    Finset.univ.filter fun j : Fin (2 * q) ↦ e ∈ α.edgeSupport.map (mapNonDiagEdgeEmb (Φ j))
  let midApps : NonDiagEdge n → Finset (Fin (2 * q)) := fun e ↦
    if h : (apps e).Nonempty then
      (apps e).filter fun j ↦ (apps e).min' h < j ∧ j < (apps e).max' h
    else ∅
  have hmid_card : ∀ e : NonDiagEdge n, mulE α Φ e - 2 ≤ (midApps e).card := by
    intro e
    by_cases hne : (apps e).Nonempty
    · simp only [midApps, hne, ↓reduceDIte]
      have hsub : apps e \ {(apps e).min' hne, (apps e).max' hne} ⊆
          (apps e).filter fun j ↦ (apps e).min' hne < j ∧ j < (apps e).max' hne := by
        intro j hj
        obtain ⟨hja, hnot⟩ := Finset.mem_sdiff.mp hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        refine Finset.mem_filter.mpr ⟨hja, ?_, ?_⟩
        · exact lt_of_le_of_ne (Finset.min'_le _ _ hja) (Ne.symm hnot.1)
        · exact lt_of_le_of_ne (Finset.le_max' _ _ hja) hnot.2
      have hle2 : ({(apps e).min' hne, (apps e).max' hne} : Finset (Fin (2 * q))).card ≤ 2 :=
        Finset.card_le_two
      have hc : (apps e).card - 2 ≤ (apps e \ {(apps e).min' hne, (apps e).max' hne}).card := by
        have := Finset.le_card_sdiff {(apps e).min' hne, (apps e).max' hne} (apps e)
        omega
      exact hc.trans (Finset.card_le_card hsub)
    · have h0 : mulE α Φ e = 0 := by
        change (apps e).card = 0
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      simp [h0]
  have hsum_le : ∑ e : NonDiagEdge n, (mulE α Φ e - 2) ≤
      (Finset.univ.sigma midApps).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_le_sum fun e _ ↦ hmid_card e
  let T : Finset (Σ j : Fin (2 * q), NonDiagEdge α.v) :=
    (interiorCopies q).sigma fun j ↦ α.sepEdges (sepOfMask (hasLeft Φ) (hasRight Φ) j)
  have hT_card : T.card =
      ∑ j ∈ interiorCopies q, (α.sepEdges (sepOfMask (hasLeft Φ) (hasRight Φ) j)).card :=
    Finset.card_sigma _ _
  rw [← hT_card]
  refine hsum_le.trans ?_
  -- Map `(e, j)` to `(j, e₀)` where `mapNonDiagEdge (Φ j) e₀ = e`:
  have hpre : ∀ p ∈ Finset.univ.sigma midApps,
      ∃ e₀ ∈ α.edgeSupport, mapNonDiagEdge (Φ p.2) e₀ = p.1 := by
    intro ⟨e, j⟩ hp
    have hj : j ∈ midApps e := (Finset.mem_sigma.mp hp).2
    by_cases hne : (apps e).Nonempty
    · simp only [midApps, hne, ↓reduceDIte, Finset.mem_filter] at hj
      have hja : j ∈ apps e := hj.1
      have hmem : e ∈ α.edgeSupport.map (mapNonDiagEdgeEmb (Φ j)) := (Finset.mem_filter.mp hja).2
      obtain ⟨e₀, he₀, hEq⟩ := Finset.mem_map.mp hmem
      exact ⟨e₀, he₀, hEq⟩
    · simp [midApps, hne] at hj
  by_cases hempty : (Finset.univ.sigma midApps) = ∅
  · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    let e₀_def : NonDiagEdge α.v := Classical.choose (hpre p₀ hp₀)
    refine Finset.card_le_card_of_injOn
      (fun p ↦ if hp : p ∈ Finset.univ.sigma midApps then ⟨p.2, Classical.choose (hpre p hp)⟩
        else ⟨p.2, e₀_def⟩) ?_ ?_
    · intro p hp
      have hp' : p ∈ Finset.univ.sigma midApps := hp
      simp only [hp', ↓reduceDIte, T, Finset.mem_coe, Finset.mem_sigma]
      rcases p with ⟨e, j⟩
      have hj : j ∈ midApps e := (Finset.mem_sigma.mp hp').2
      have hne : (apps e).Nonempty := by
        by_contra h; simp [midApps, h] at hj
      simp only [midApps, hne, ↓reduceDIte, Finset.mem_filter] at hj
      obtain ⟨_, hmin_lt, hlt_max⟩ := hj
      have hmin_a : (apps e).min' hne ∈ apps e := Finset.min'_mem _ _
      have hmax_a : (apps e).max' hne ∈ apps e := Finset.max'_mem _ _
      have hmin_lt_val : ((apps e).min' hne).1 < j.1 := hmin_lt
      have hlt_max_val : j.1 < ((apps e).max' hne).1 := hlt_max
      have hj_int : j ∈ interiorCopies q := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · omega
        · have := ((apps e).max' hne).2; omega
      refine ⟨hj_int, ?_⟩
      set e₀ := Classical.choose (hpre ⟨e, j⟩ hp')
      have he₀_spec := Classical.choose_spec (hpre ⟨e, j⟩ hp')
      refine Finset.mem_filter.mpr ⟨he₀_spec.1, fun x hx ↦ ?_⟩
      obtain ⟨e_min, _, hEq_min⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hmin_a).2
      obtain ⟨e_max, _, hEq_max⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hmax_a).2
      have hL := (hasLeft_hasRight_of_edge_other_copy Φ (hEq_min.trans he₀_spec.2.symm) hx).1
        hmin_lt_val
      have hR := (hasLeft_hasRight_of_edge_other_copy Φ (hEq_max.trans he₀_spec.2.symm) hx).2
        hlt_max_val
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hR⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hp₁' : p₁ ∈ Finset.univ.sigma midApps := hp₁
      have hp₂' : p₂ ∈ Finset.univ.sigma midApps := hp₂
      simp only [hp₁', hp₂', ↓reduceDIte] at hEq
      rcases p₁ with ⟨e₁, j₁⟩
      rcases p₂ with ⟨e₂, j₂⟩
      have hj : j₁ = j₂ := congrArg Sigma.fst hEq
      subst hj
      have he₀ : Classical.choose (hpre ⟨e₁, j₁⟩ hp₁') = Classical.choose (hpre ⟨e₂, j₁⟩ hp₂') :=
        eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      have h1 : mapNonDiagEdge (Φ j₁) (Classical.choose (hpre ⟨e₁, j₁⟩ hp₁')) = e₁ :=
        (Classical.choose_spec (hpre ⟨e₁, j₁⟩ hp₁')).2
      have h2 : mapNonDiagEdge (Φ j₁) (Classical.choose (hpre ⟨e₂, j₁⟩ hp₂')) = e₂ :=
        (Classical.choose_spec (hpre ⟨e₂, j₁⟩ hp₂')).2
      have he : e₁ = e₂ := by rw [← h1, ← h2, he₀]
      subst he; rfl

/-! ### Step C: Bitmask counting and dual-direction walk encodings -/

/-- Pair of left/right appearance bitmasks on `Fin (2 * q) × Fin α.v`. -/
abbrev Mask (α : AugShape) (q : ℕ) :=
  (Fin (2 * q) → Fin α.v → Bool) × (Fin (2 * q) → Fin α.v → Bool)

/-- Constraints satisfied by `(hasLeft Φ, hasRight Φ)` for every nonzero-expectation `TraceWalk`. -/
@[expose]
def ValidMask (α : AugShape) (q : ℕ) (hq : 1 ≤ q) (M : Mask α q) : Prop :=
  (∀ x : Fin α.v, M.1 ⟨0, by omega⟩ x = false) ∧
  (∀ x : Fin α.v, M.2 ⟨2 * q - 1, by omega⟩ x = false) ∧
  (∀ (j : Fin (2 * q)), 1 ≤ j.1 → ∀ x ∈ leftBdy α j, M.1 j x = true) ∧
  (∀ (j : Fin (2 * q)), j.1 + 1 < 2 * q → ∀ x ∈ rightBdy α j, M.2 j x = true) ∧
  (∀ x ∈ α.U, M.2 ⟨0, by omega⟩ x = true ∧ M.1 ⟨2 * q - 1, by omega⟩ x = true) ∧
  (∀ (j : Fin (2 * q)) (x : Fin α.v),
    x ∉ α.U → x ∉ α.V → M.1 j x = false → M.2 j x = false → x ∈ α.isolatedVerts) ∧
  (∀ (j : Fin (2 * q)), 1 ≤ j.1 → j.1 + 1 < 2 * q →
    IsVertexSep α.toShape.simpleGraph α.U α.V (sepOfMask M.1 M.2 j))

/-- Every nonzero-expectation `TraceWalk` of a proper shape produces a `ValidMask`. -/
theorem validMask_of_traceWalk {n q : ℕ} {p : ℝ} (hq : 1 ≤ q) (hp0 : 0 < p) (hp12 : p ≤ 1 / 2)
    (α : AugShape) (hE : α.E.Nodup) (hQ : α.Q_quasi = 0)
    (hdisj : ∀ e ∈ α.E, e ∉ α.F_miss)
    {Φ : Fin (2 * q) → (Fin α.v ↪ Fin n)} (hW : TraceWalk α n q Φ)
    (hne : Cslib.BitString.bernoulliAverage p
      (fun ω ↦ ∏ k : Fin (2 * q), (α.embed (Φ k)).weight p ω) ≠ 0) :
    ValidMask α q hq (hasLeft Φ, hasRight Φ) := by
  have hb := traceWalk_boundary_eq hq hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; unfold hasLeft; rw [decide_eq_false_iff_not]; rintro ⟨j', hj', _⟩
    change j'.1 < 0 at hj'; omega
  · intro x; unfold hasRight; rw [decide_eq_false_iff_not]; rintro ⟨j', hj', _⟩
    change 2 * q - 1 < j'.1 at hj'; have := j'.2; omega
  · intro j hj x hx
    exact decide_eq_true ⟨⟨j.1 - 1, by omega⟩, by change j.1 - 1 < j.1; omega, x, hb.1 j hj x hx⟩
  · intro j hj x hx
    exact decide_eq_true ⟨⟨j.1 + 1, hj⟩, by change j.1 < j.1 + 1; omega, x, hb.2.1 j hj x hx⟩
  · intro x hx
    exact ⟨decide_eq_true ⟨⟨2 * q - 1, by omega⟩, by change 0 < 2 * q - 1; omega, x, hb.2.2 x hx⟩,
      decide_eq_true ⟨⟨0, by omega⟩, by change 0 < 2 * q - 1; omega, x, (hb.2.2 x hx).symm⟩⟩
  · intro j x hxU hxV hL hR
    exact isolated_of_not_left_not_right hp0 hp12 α hE hQ hdisj hne j x hxU hxV hL hR
  · intro j hj1 hj2
    exact sepOfMask_isVertexSep hp0 hp12 α hE hQ hdisj hW hne j hj1 hj2

/-- Number of `ValidMask`s is at most `4 ^ (2q * w(α))`. -/
theorem card_validMasks_le (α : AugShape) {q : ℕ} (hq : 1 ≤ q) :
    ((@Finset.filter _ (ValidMask α q hq) (Classical.decPred _) Finset.univ).card : ℝ) ≤
      (4 : ℝ) ^ ((2 * q : ℝ) * α.vertexExcess) := by
  classical
  -- Per-vertex code type:
  let Code (x : Fin α.v) : Type :=
    if x ∈ α.U ∧ x ∈ α.V then Unit
    else if x ∈ α.U ∨ x ∈ α.V then Fin (2 * q - 2) → Bool
    else (Fin (2 * q - 2) → Bool × Bool) × Bool × Bool
  let : ∀ x : Fin α.v, Fintype (Code x) := fun x ↦ by
    dsimp only [Code]; split_ifs <;> infer_instance
  let enc : Mask α q → ∀ x : Fin α.v, Code x := fun M x ↦ by
    dsimp only [Code]
    by_cases hUV : x ∈ α.U ∧ x ∈ α.V
    · rw [ite_eq_left hUV]; exact ()
    · rw [ite_eq_right hUV]
      by_cases hor : x ∈ α.U ∨ x ∈ α.V
      · rw [ite_eq_left hor]
        exact fun i ↦
          let j : Fin (2 * q) := ⟨i.1 + 1, by omega⟩
          if x ∈ leftBdy α j then M.2 j x else M.1 j x
      · rw [ite_eq_right hor]
        exact (fun i ↦ (M.1 ⟨i.1 + 1, by omega⟩ x, M.2 ⟨i.1 + 1, by omega⟩ x),
          M.2 ⟨0, by omega⟩ x, M.1 ⟨2 * q - 1, by omega⟩ x)
  have hinj : Set.InjOn enc ↑(Finset.univ.filter (ValidMask α q hq)) := by
    intro M₁ h₁ M₂ h₂ hEq
    have hv₁ := (Finset.mem_filter.mp h₁).2
    have hv₂ := (Finset.mem_filter.mp h₂).2
    rcases hv₁ with ⟨h1L0, h1Rlast, h1LB, h1RB, h1U, _, _⟩
    rcases hv₂ with ⟨h2L0, h2Rlast, h2LB, h2RB, h2U, _, _⟩
    have hV0 : ∀ x ∈ α.V, M₁.2 ⟨0, by omega⟩ x = true ∧ M₂.2 ⟨0, by omega⟩ x = true :=
      fun x hx ↦ ⟨h1RB ⟨0, by omega⟩ (by dsimp only; omega) x (by simp [rightBdy, hx]),
        h2RB ⟨0, by omega⟩ (by dsimp only; omega) x (by simp [rightBdy, hx])⟩
    have hVlast : ∀ x ∈ α.V,
        M₁.1 ⟨2 * q - 1, by omega⟩ x = true ∧ M₂.1 ⟨2 * q - 1, by omega⟩ x = true := fun x hx ↦ by
      have hodd : (2 * q - 1) % 2 ≠ 0 := by omega
      have hxLB : x ∈ leftBdy α (⟨2 * q - 1, by omega⟩ : Fin (2 * q)) := by
        unfold leftBdy; dsimp only; rw [ite_eq_right hodd]; exact hx
      exact ⟨h1LB ⟨2 * q - 1, by omega⟩ (by dsimp only; omega) x hxLB,
        h2LB ⟨2 * q - 1, by omega⟩ (by dsimp only; omega) x hxLB⟩
    have hpt : ∀ (j : Fin (2 * q)) (x : Fin α.v), M₁.1 j x = M₂.1 j x ∧ M₁.2 j x = M₂.2 j x := by
      intro j x
      have hxEq := congrFun hEq x
      by_cases hUV : x ∈ α.U ∧ x ∈ α.V
      · have hL : M₁.1 j x = M₂.1 j x := by
          by_cases hj0 : j.1 = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [this, h1L0, h2L0]
          · have hmem : x ∈ leftBdy α j := by
              unfold leftBdy; split_ifs <;> [exact hUV.1; exact hUV.2]
            rw [h1LB j (by omega) x hmem, h2LB j (by omega) x hmem]
        have hR : M₁.2 j x = M₂.2 j x := by
          by_cases hjL : j.1 = 2 * q - 1
          · have : j = ⟨2 * q - 1, by omega⟩ := Fin.ext hjL; rw [this, h1Rlast, h2Rlast]
          · have hmem : x ∈ rightBdy α j := by
              unfold rightBdy; split_ifs <;> [exact hUV.2; exact hUV.1]
            rw [h1RB j (by omega) x hmem, h2RB j (by omega) x hmem]
        exact ⟨hL, hR⟩
      · by_cases hor : x ∈ α.U ∨ x ∈ α.V
        · -- `x` is in `(U \ V) ∪ (V \ U)`:
          by_cases hj0 : j.1 = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj, h1L0, h2L0]
            refine ⟨rfl, ?_⟩
            rcases hor with hxU | hxV
            · rw [(h1U x hxU).1, (h2U x hxU).1]
            · rw [(hV0 x hxV).1, (hV0 x hxV).2]
          · by_cases hjL : j.1 = 2 * q - 1
            · have hj : j = ⟨2 * q - 1, by omega⟩ := Fin.ext hjL; rw [hj, h1Rlast, h2Rlast]
              refine ⟨?_, rfl⟩
              rcases hor with hxU | hxV
              · rw [(h1U x hxU).2, (h2U x hxU).2]
              · rw [(hVlast x hxV).1, (hVlast x hxV).2]
            · -- Interior copy `1 ≤ j.1 ∧ j.1 + 1 < 2 * q`:
              have hfun : (fun i : Fin (2 * q - 2) ↦
                  if x ∈ leftBdy α (⟨i.1 + 1, by omega⟩ : Fin (2 * q)) then
                    M₁.2 ⟨i.1 + 1, by omega⟩ x
                  else M₁.1 ⟨i.1 + 1, by omega⟩ x) =
                (fun i : Fin (2 * q - 2) ↦
                  if x ∈ leftBdy α (⟨i.1 + 1, by omega⟩ : Fin (2 * q)) then
                    M₂.2 ⟨i.1 + 1, by omega⟩ x
                  else M₂.1 ⟨i.1 + 1, by omega⟩ x) := by
                simp only [enc, hUV, hor, ↓reduceDIte] at hxEq
                exact eq_of_heq (by simpa [Code, hUV, hor] using hxEq)
              have hi := congrFun hfun ⟨j.1 - 1, by omega⟩
              dsimp only at hi
              have hjmk : (⟨j.1 - 1 + 1, by omega⟩ : Fin (2 * q)) = j :=
                Fin.ext (by dsimp only; omega)
              rw [hjmk] at hi
              by_cases hLB : x ∈ leftBdy α j
              · rw [ite_eq_left hLB, ite_eq_left hLB] at hi
                exact ⟨by rw [h1LB j (by omega) x hLB, h2LB j (by omega) x hLB], hi⟩
              · rw [ite_eq_right hLB, ite_eq_right hLB] at hi
                have hRB : x ∈ rightBdy α j := by
                  unfold leftBdy at hLB; unfold rightBdy
                  split_ifs at hLB ⊢ <;> tauto
                exact ⟨hi, by rw [h1RB j (by omega) x hRB, h2RB j (by omega) x hRB]⟩
        · -- `x ∉ U ∪ V`:
          have hpair : ((fun i : Fin (2 * q - 2) ↦
                (M₁.1 ⟨i.1 + 1, by omega⟩ x, M₁.2 ⟨i.1 + 1, by omega⟩ x)),
                M₁.2 ⟨0, by omega⟩ x, M₁.1 ⟨2 * q - 1, by omega⟩ x) =
              ((fun i : Fin (2 * q - 2) ↦
                (M₂.1 ⟨i.1 + 1, by omega⟩ x, M₂.2 ⟨i.1 + 1, by omega⟩ x)),
                M₂.2 ⟨0, by omega⟩ x, M₂.1 ⟨2 * q - 1, by omega⟩ x) := by
            simp only [enc, hUV, hor, ↓reduceDIte] at hxEq
            exact eq_of_heq (by simpa [Code, hUV, hor] using hxEq)
          by_cases hj0 : j.1 = 0
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj, h1L0, h2L0]
            exact ⟨rfl, congrArg (fun p ↦ p.2.1) hpair⟩
          · by_cases hjL : j.1 = 2 * q - 1
            · have hj : j = ⟨2 * q - 1, by omega⟩ := Fin.ext hjL; rw [hj, h1Rlast, h2Rlast]
              exact ⟨congrArg (fun p ↦ p.2.2) hpair, rfl⟩
            · have hi := congrFun (congrArg Prod.fst hpair) ⟨j.1 - 1, by omega⟩
              dsimp only at hi
              have hjmk : (⟨j.1 - 1 + 1, by omega⟩ : Fin (2 * q)) = j :=
                Fin.ext (by dsimp only; omega)
              rw [hjmk] at hi
              exact ⟨congrArg Prod.fst hi, congrArg Prod.snd hi⟩
    exact Prod.ext (funext fun j ↦ funext fun x ↦ (hpt j x).1)
      (funext fun j ↦ funext fun x ↦ (hpt j x).2)
  have hcard_le : (Finset.univ.filter (ValidMask α q hq)).card ≤
      ∏ x : Fin α.v, Fintype.card (Code x) := by
    calc (Finset.univ.filter (ValidMask α q hq)).card
        ≤ (Finset.univ : Finset (∀ x : Fin α.v, Code x)).card :=
          Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = Fintype.card (∀ x : Fin α.v, Code x) := Finset.card_univ
      _ = ∏ x : Fin α.v, Fintype.card (Code x) := Fintype.card_pi
  have hcardR : ((Finset.univ.filter (ValidMask α q hq)).card : ℝ) ≤
      ∏ x : Fin α.v, (Fintype.card (Code x) : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr hcard_le
    simpa only [Nat.cast_prod] using this
  -- Bound `Fintype.card (Code x)` by `2 ^ (2 * q * wv x)`:
  let wv : Fin α.v → ℕ := fun x ↦
    if x ∈ α.U ∧ x ∈ α.V then 0 else if x ∈ α.U ∨ x ∈ α.V then 1 else 2
  have hper : ∀ x : Fin α.v, (Fintype.card (Code x) : ℝ) ≤ (2 : ℝ) ^ (2 * q * wv x) := by
    intro x
    have hnat : Fintype.card (Code x) ≤ 2 ^ (2 * q * wv x) := by
      dsimp only [Code, wv]
      by_cases hUV : x ∈ α.U ∧ x ∈ α.V
      · simp [hUV]
      · by_cases hor : x ∈ α.U ∨ x ∈ α.V
        · simp only [hUV, hor, ↓reduceIte, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            mul_one]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        · simp only [hUV, hor, ↓reduceIte, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin]
          rw [show (2 * 2) ^ (2 * q - 2) * (2 * 2) = 2 ^ (4 * q - 2) by
            rw [show (2 * 2 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
            congr 1; omega]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast hnat
  have hsum_wv : ∑ x : Fin α.v, wv x = 2 * α.v - (α.U.card + α.V.card) := by
    have hU : ∑ x : Fin α.v, (if x ∈ α.U then 1 else 0) = α.U.card := by simp
    have hV : ∑ x : Fin α.v, (if x ∈ α.V then 1 else 0) = α.V.card := by simp
    have hpt : ∀ x : Fin α.v,
        wv x + (if x ∈ α.U then 1 else 0) + (if x ∈ α.V then 1 else 0) = 2 := by
      intro x; dsimp only [wv]; by_cases h1 : x ∈ α.U <;> by_cases h2 : x ∈ α.V <;> simp [h1, h2]
    have htot : (∑ x : Fin α.v, wv x) + α.U.card + α.V.card = 2 * α.v := by
      rw [← hU, ← hV, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      simp_rw [hpt]
      simp [mul_comm]
    omega
  have hleUV : α.U.card + α.V.card ≤ 2 * α.v := by
    have hU : α.U.card ≤ α.v := by simpa [Fintype.card_fin] using Finset.card_le_univ α.U
    have hV : α.V.card ≤ α.v := by simpa [Fintype.card_fin] using Finset.card_le_univ α.V
    omega
  calc ((Finset.univ.filter (ValidMask α q hq)).card : ℝ)
      ≤ ∏ x : Fin α.v, (Fintype.card (Code x) : ℝ) := hcardR
    _ ≤ ∏ x : Fin α.v, (2 : ℝ) ^ (2 * q * wv x) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun x _ ↦ hper x)
    _ = (2 : ℝ) ^ (∑ x : Fin α.v, 2 * q * wv x) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = (2 : ℝ) ^ (2 * q * (2 * α.v - (α.U.card + α.V.card))) := by
        rw [← Finset.mul_sum, hsum_wv]
    _ = (4 : ℝ) ^ ((2 * q : ℝ) * α.vertexExcess) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast]
        congr 1
        simp only [AugShape.vertexExcess_eq]
        push_cast [Nat.cast_sub hleUV]
        ring


end Papers.arxiv_2111_09250
