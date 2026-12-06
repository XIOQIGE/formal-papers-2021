module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import PaperLib.Combinatorics.StructuralDecomposition.CliqueWidth
public import Papers.arxiv_2111_06267.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 6 (Theory): Bounded Clique-Width DP, Example 2, and Lemma 7 Analysis

This module develops the mathematical core of Section 6 (`main.tex:1483–1631`) of Gaikwad &
Maity, *The Harmless Set Problem*:

* Irredundant `c`-expressions (`CwExpr.IsIrredundant`), node count, and vertex count.
* **Example 2** (`main.tex:1507–1514`): explicit irredundant 3-expression `pathExpr4` for `P_4`,
  upper bounds `cw(P_1) ≤ 1`, `cw(P_2) ≤ 2`, `cw(P_3) ≤ 2`, and the general family
  `pathExpr n : CwExpr 3` witnessing `cw(P_n) ≤ 3` for all `n`
  (`pathGraph_hasCliqueWidth_three`, `pathGraph_cliqueWidth_le_three`).
* **Lemma 7 counterexample** (`lemma7_literal_K2_counterexample`): formalization showing why
  assigning `s(i) = ∞` at a leaf when `S = ∅` (`main.tex:1553, 1574–1575`) falsely accepts
  `K_2` with thresholds `(1, 1)` and `k = 1`.
* **Repaired bottom-up DP (`CwValidTuple`)**: tracks the minimum surplus `s(i)` over all
  `v ∈ V_t^i` (so at leaf `i(v)` with `S = ∅`, `s(i) = t(v)`), proves exact bottom-up
  recurrences for `.empty`, `.vertex`, `.union`, irredundant `.join`, and `.relabel`, root
  equivalence with `HasHarmlessSet`, threshold-clamping equivalence (`min (t v) (n + 1)`), and
  the `O(nodeCount * n^(4c))` operation bound (`dpOpCount_le`).
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators

/-! ### Irredundant `c`-expressions, sizes, and decidable adjacency -/

section IrredundantCw

variable {c : ℕ}

/-- Decidable adjacency on `CwExpr.Vertex`. -/
@[expose, instance_reducible] def cwDecAdjRel : (e : CwExpr c) → DecidableRel e.adjRel
  | .empty => fun x _ => x.elim
  | .vertex _ => fun _ _ => isFalse id
  | .union e₁ e₂ => fun x y => by
      cases x with
      | inl x => cases y with
        | inl y => exact cwDecAdjRel e₁ x y
        | inr _ => exact isFalse id
      | inr x => cases y with
        | inl _ => exact isFalse id
        | inr y => exact cwDecAdjRel e₂ x y
  | .join src dst _ e => fun x y =>
      let _ := cwDecAdjRel e
      inferInstanceAs (Decidable (e.adjRel x y ∨
        (e.label x = src ∧ e.label y = dst) ∨ (e.label x = dst ∧ e.label y = src)))
  | .relabel _ _ _ e => cwDecAdjRel e

instance instDecidableRelCwExprAdj (e : CwExpr c) : DecidableRel e.graph.Adj :=
  cwDecAdjRel e

/-- Number of AST nodes in a `CwExpr c`. -/
@[expose] def cwNodeCount : CwExpr c → ℕ
  | .empty => 1
  | .vertex _ => 1
  | .union e₁ e₂ => 1 + cwNodeCount e₁ + cwNodeCount e₂
  | .join _ _ _ e => 1 + cwNodeCount e
  | .relabel _ _ _ e => 1 + cwNodeCount e

/-- Number of vertex leaves in a `CwExpr c`. -/
@[expose] def cwVertexCount : CwExpr c → ℕ
  | .empty => 0
  | .vertex _ => 1
  | .union e₁ e₂ => cwVertexCount e₁ + cwVertexCount e₂
  | .join _ _ _ e => cwVertexCount e
  | .relabel _ _ _ e => cwVertexCount e

theorem card_cwExprVertex_eq_cwVertexCount :
    ∀ e : CwExpr c, Fintype.card e.Vertex = cwVertexCount e
  | .empty => by simp [CwExpr.Vertex, cwVertexCount]
  | .vertex _ => by simp [CwExpr.Vertex, cwVertexCount]
  | .union e₁ e₂ => by
      change Fintype.card (e₁.Vertex ⊕ e₂.Vertex) = cwVertexCount e₁ + cwVertexCount e₂
      rw [Fintype.card_sum, card_cwExprVertex_eq_cwVertexCount e₁,
        card_cwExprVertex_eq_cwVertexCount e₂]
  | .join _ _ _ e => card_cwExprVertex_eq_cwVertexCount e
  | .relabel _ _ _ e => card_cwExprVertex_eq_cwVertexCount e

/-- A `c`-expression is *irredundant* (`main.tex:1517`) if every `.join src dst` node adds edges
only between pairs of vertices not already adjacent in its child subexpression. -/
@[expose] def CwIrredundant : CwExpr c → Prop
  | .empty => True
  | .vertex _ => True
  | .union e₁ e₂ => CwIrredundant e₁ ∧ CwIrredundant e₂
  | .join src dst _ e =>
      CwIrredundant e ∧ ∀ u v : e.Vertex, e.label u = src → e.label v = dst → ¬ e.graph.Adj u v
  | .relabel _ _ _ e => CwIrredundant e

instance instDecidableCwIrredundant : ∀ e : CwExpr c, Decidable (CwIrredundant e)
  | .empty => isTrue trivial
  | .vertex _ => isTrue trivial
  | .union e₁ e₂ =>
      @instDecidableAnd _ _ (instDecidableCwIrredundant e₁)
        (instDecidableCwIrredundant e₂)
  | .join _ _ _ e =>
      let _ := instDecidableCwIrredundant e
      inferInstanceAs (Decidable (CwIrredundant e ∧ ∀ _ _ : e.Vertex, _))
  | .relabel _ _ _ e => instDecidableCwIrredundant e

theorem cwIrredundant_join_iff {src dst : Fin c} {hne : src ≠ dst} {e : CwExpr c} :
    CwIrredundant (CwExpr.join src dst hne e) ↔
      CwIrredundant e ∧ ∀ u v : e.Vertex, e.label u = src → e.label v = dst → ¬ e.graph.Adj u v :=
  Iff.rfl

end IrredundantCw

/-! ### Example 2 (`main.tex:1507–1514`): clique-width of paths -/

section ExampleTwo

/-- Explicit 3-expression for `P_4` from Example 2 (`main.tex:1511`), shifted from `{1, 2, 3}` to
`Fin 3 = {0, 1, 2}`:
`η_{2,1}(2(v_4) ∪ ρ_{2→1}(ρ_{1→0}(η_{2,1}(2(v_3) ∪ η_{1,0}(1(v_2) ∪ 0(v_1))))))`. -/
@[expose] def pathExpr4 : CwExpr 3 :=
  .join 2 1 (by decide)
    (.union (.vertex 2)
      (.relabel 2 1 (by decide)
        (.relabel 1 0 (by decide)
          (.join 2 1 (by decide)
            (.union (.vertex 2)
              (.join 1 0 (by decide)
                (.union (.vertex 1) (.vertex 0))))))))

theorem pathExpr4_isIrredundant : CwIrredundant pathExpr4 := by decide

/-- Forward equivalence map from `pathExpr4.Vertex` to `Fin 4`. -/
@[expose] def pathExpr4ToFin4 : pathExpr4.Vertex → Fin 4
  | .inl _ => 3
  | .inr (.inl _) => 2
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr _)) => 0

/-- Inverse equivalence map from `Fin 4` to `pathExpr4.Vertex`. -/
@[expose] def fin4ToPathExpr4 : Fin 4 → pathExpr4.Vertex
  | ⟨0, _⟩ => .inr (.inr (.inr ()))
  | ⟨1, _⟩ => .inr (.inr (.inl ()))
  | ⟨2, _⟩ => .inr (.inl ())
  | ⟨3, _⟩ => .inl ()

/-- Explicit isomorphism proving the expression in Example 2 evaluates to `P_4`. -/
theorem pathExpr4_iso : Nonempty (pathExpr4.graph ≃g SimpleGraph.pathGraph 4) := by
  have h1 : ∀ x, fin4ToPathExpr4 (pathExpr4ToFin4 x) = x := by
    rintro (u | (u | (u | u))) <;> cases u <;> rfl
  have h2 : ∀ i : Fin 4, pathExpr4ToFin4 (fin4ToPathExpr4 i) = i := by
    intro i; fin_cases i <;> rfl
  have h3 : ∀ x y : pathExpr4.Vertex,
      (SimpleGraph.pathGraph 4).Adj (pathExpr4ToFin4 x) (pathExpr4ToFin4 y) ↔
        pathExpr4.graph.Adj x y := by
    decide
  exact ⟨⟨⟨pathExpr4ToFin4, fin4ToPathExpr4, h1, h2⟩, @h3⟩⟩

/-- Example 2 (`main.tex:1508`): `cw(P_1) ≤ 1`. -/
theorem pathGraph_one_cliqueWidth_le : (SimpleGraph.pathGraph 1).cliqueWidth ≤ 1 := by
  rw [SimpleGraph.cliqueWidth_le_iff]
  refine ⟨.vertex 0, ⟨⟨⟨fun _ => 0, fun _ => (), fun _ => rfl, ?_⟩, ?_⟩⟩⟩
  · intro i; fin_cases i; rfl
  · intro u v
    rw [SimpleGraph.pathGraph_adj]
    cases u; cases v
    exact ⟨fun h => by omega, fun h => absurd h ((CwExpr.vertex 0).graph.loopless.irrefl ())⟩

/-- Example 2 (`main.tex:1508`): `cw(P_2) ≤ 2`. -/
theorem pathGraph_two_cliqueWidth_le : (SimpleGraph.pathGraph 2).cliqueWidth ≤ 2 := by
  rw [SimpleGraph.cliqueWidth_le_iff]
  let e : CwExpr 2 := .join 0 1 (by decide) (.union (.vertex 0) (.vertex 1))
  let toF : e.Vertex → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  let fromF : Fin 2 → e.Vertex | ⟨0, _⟩ => .inl () | ⟨1, _⟩ => .inr ()
  have h1 : ∀ x, fromF (toF x) = x := by rintro (u | u) <;> cases u <;> rfl
  have h2 : ∀ i : Fin 2, toF (fromF i) = i := by intro i; fin_cases i <;> rfl
  have h3 : ∀ x y : e.Vertex, (SimpleGraph.pathGraph 2).Adj (toF x) (toF y) ↔ e.graph.Adj x y := by
    rintro (u | u) (v | v) <;> cases u <;> cases v <;> decide
  exact ⟨e, ⟨⟨⟨toF, fromF, h1, h2⟩, @h3⟩⟩⟩

/-- Example 2 (`main.tex:1508`): `cw(P_3) ≤ 2`, constructed using label `0` for endpoints
`v_0, v_2` and label `1` for the midpoint `v_1`. -/
theorem pathGraph_three_cliqueWidth_le : (SimpleGraph.pathGraph 3).cliqueWidth ≤ 2 := by
  rw [SimpleGraph.cliqueWidth_le_iff]
  let e : CwExpr 2 :=
    .join 0 1 (by decide) (.union (.vertex 0) (.union (.vertex 1) (.vertex 0)))
  let toF : e.Vertex → Fin 3
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr _) => 2
  let fromF : Fin 3 → e.Vertex
    | ⟨0, _⟩ => .inl ()
    | ⟨1, _⟩ => .inr (.inl ())
    | ⟨2, _⟩ => .inr (.inr ())
  have h1 : ∀ x, fromF (toF x) = x := by rintro (u | (u | u)) <;> cases u <;> rfl
  have h2 : ∀ i : Fin 3, toF (fromF i) = i := by intro i; fin_cases i <;> rfl
  have h3 : ∀ x y : e.Vertex, (SimpleGraph.pathGraph 3).Adj (toF x) (toF y) ↔ e.graph.Adj x y := by
    rintro (u | (u | u)) (v | (v | v)) <;> cases u <;> cases v <;> decide
  exact ⟨e, ⟨⟨⟨toF, fromF, h1, h2⟩, @h3⟩⟩⟩

/-- Inductive extension step appending a new vertex to a path whose terminal vertex has label
`1` and whose earlier vertices have label `0`. -/
@[expose] def pathStep (e : CwExpr 3) : CwExpr 3 :=
  .relabel 2 1 (by decide)
    (.relabel 1 0 (by decide)
      (.join 2 1 (by decide) (.union (.vertex 2) e)))

/-- General 3-expression for `P_n` (`main.tex:1512–1513`). -/
@[expose] def pathExpr : ℕ → CwExpr 3
  | 0 => .empty
  | 1 => .vertex 1
  | n + 2 => pathStep (pathExpr (n + 1))

private def pathStepIso {n : ℕ} {e : CwExpr 3}
    (iso : e.graph ≃g SimpleGraph.pathGraph n)
    (hlab : ∀ x, e.label x = if (iso x).val + 1 = n then 1 else 0) :
    (pathStep e).graph ≃g SimpleGraph.pathGraph (n + 1) := by
  let toF : (pathStep e).Vertex → Fin (n + 1)
    | .inl _ => ⟨n, Nat.lt_succ_self n⟩
    | .inr x => ⟨(iso x).val, Nat.lt_succ_of_lt (iso x).isLt⟩
  let fromF : Fin (n + 1) → (pathStep e).Vertex := fun i =>
    if h : i.val = n then .inl () else .inr (iso.symm ⟨i.val, by omega⟩)
  refine ⟨⟨toF, fromF, ?_, ?_⟩, ?_⟩
  · rintro (u | x)
    · cases u; simp only [toF, fromF, ↓reduceDIte]; rfl
    · have hx := (iso x).isLt
      simp only [toF, fromF, hx.ne, ↓reduceDIte]
      exact congrArg Sum.inr (iso.symm_apply_apply x)
  · intro i
    by_cases hi : i.val = n
    · exact Fin.ext (by simp [toF, fromF, hi])
    · simp only [fromF, hi, ↓reduceDIte, toF, iso.apply_symm_apply]
  · intro a b
    rw [SimpleGraph.pathGraph_adj]
    rcases a with u | x <;> rcases b with v | y
    · cases u; cases v
      simp [pathStep, toF]
    · cases u
      have hy := (iso y).isLt
      change (n + 1 = (iso y).val ∨ (iso y).val + 1 = n) ↔ _
      simp only [pathStep, CwExpr.graph_relabel, CwExpr.graph_join_adj, CwExpr.graph_union, sum_adj]
      constructor
      · rintro (h | h)
        · omega
        · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          change (CwExpr.label e y) = 1
          simp only [hlab y, h, ↓reduceIte]
      · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact absurd h id
        · change CwExpr.label e y = 1 at h2
          simp only [hlab y] at h2
          split_ifs at h2 with hy1
          · exact Or.inr hy1
          · exact absurd h2 (by decide)
        · change (2 : Fin 3) = 1 at h1
          exact absurd h1 (by decide)
    · cases v
      have hx := (iso x).isLt
      change ((iso x).val + 1 = n ∨ n + 1 = (iso x).val) ↔ _
      simp only [pathStep, CwExpr.graph_relabel, CwExpr.graph_join_adj, CwExpr.graph_union, sum_adj]
      constructor
      · rintro (h | h)
        · refine Or.inr (Or.inr ⟨?_, rfl⟩)
          change CwExpr.label e x = 1
          simp only [hlab x, h, ↓reduceIte]
        · omega
      · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
        · exact absurd h id
        · change CwExpr.label e x = 2 at h1
          simp only [hlab x] at h1
          split_ifs at h1 <;> exact absurd h1 (by decide)
        · change CwExpr.label e x = 1 at h1
          simp only [hlab x] at h1
          split_ifs at h1 with hx1
          · exact Or.inl hx1
          · exact absurd h1 (by decide)
    · change ((iso x).val + 1 = (iso y).val ∨ (iso y).val + 1 = (iso x).val) ↔ _
      simp only [pathStep, CwExpr.graph_relabel, CwExpr.graph_join_adj, CwExpr.graph_union, sum_adj]
      constructor
      · intro h
        exact Or.inl (iso.map_rel_iff.mp ((SimpleGraph.pathGraph_adj).mpr h))
      · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact (SimpleGraph.pathGraph_adj).mp (iso.map_rel_iff.mpr h)
        · change CwExpr.label e x = 2 at h1
          simp only [hlab x] at h1
          split_ifs at h1 <;> exact absurd h1 (by decide)
        · change CwExpr.label e y = 2 at h2
          simp only [hlab y] at h2
          split_ifs at h2 <;> exact absurd h2 (by decide)

private lemma pathExpr_spec : ∀ n : ℕ,
    CwIrredundant (pathExpr n) ∧
    ∃ iso : (pathExpr n).graph ≃g SimpleGraph.pathGraph n,
      1 ≤ n → ∀ x, (pathExpr n).label x = if (iso x).val + 1 = n then 1 else 0
  | 0 => by
      refine ⟨trivial, ⟨⟨Empty.elim, fun i => Fin.elim0 i, fun x => x.elim, fun i => Fin.elim0 i⟩,
        fun {x} => x.elim⟩, fun h => by omega⟩
  | 1 => by
      refine ⟨trivial, ⟨⟨fun _ => 0, fun _ => (), fun _ => rfl, fun i => by fin_cases i; rfl⟩,
        fun {x y} => by
          rw [SimpleGraph.pathGraph_adj]
          cases x; cases y
          exact ⟨fun h => by omega, fun h => absurd h ((pathExpr 1).graph.loopless.irrefl ())⟩⟩,
        fun _ _ => rfl⟩
  | n + 2 => by
      obtain ⟨hirr, iso, hlab⟩ := pathExpr_spec (n + 1)
      have hlab' := hlab (by omega)
      have hirr_step : CwIrredundant (pathExpr (n + 2)) := by
        refine ⟨⟨trivial, hirr⟩, ?_⟩
        rintro (u | x) (v | y) hu hv
        · change (2 : Fin 3) = 1 at hv; exact absurd hv (by decide)
        · simp [CwExpr.graph_union]
        · change (pathExpr (n + 1)).label x = 2 at hu
          simp only [hlab'] at hu
          split_ifs at hu <;> exact absurd hu (by decide)
        · change (pathExpr (n + 1)).label x = 2 at hu
          simp only [hlab'] at hu
          split_ifs at hu <;> exact absurd hu (by decide)
      let iso' : (pathExpr (n + 2)).graph ≃g SimpleGraph.pathGraph (n + 2) :=
        pathStepIso iso hlab'
      refine ⟨hirr_step, iso', fun _ x => ?_⟩
      rcases x with u | x
      · cases u
        change (if (if (2 : Fin 3) = 1 then 0 else 2) = 2 then 1 else _) =
          if n + 1 + 1 = n + 2 then 1 else 0
        simp
      · change (if (if (pathExpr (n + 1)).label x = 1 then 0 else (pathExpr (n + 1)).label x) = 2
            then 1 else if (pathExpr (n + 1)).label x = 1 then 0 else
              (pathExpr (n + 1)).label x) =
          if (iso x).val + 1 = n + 2 then 1 else 0
        have hx := (iso x).isLt
        rw [hlab' x]
        split_ifs with h1 h2
        all_goals first | rfl | omega

theorem pathExpr_isIrredundant (n : ℕ) : CwIrredundant (pathExpr n) :=
  (pathExpr_spec n).1

/-- Example 2 (`main.tex:1512–1513`): every path graph `P_n` has clique-width at most `3`. -/
theorem pathGraph_hasCliqueWidth_three (n : ℕ) : (SimpleGraph.pathGraph n).HasCliqueWidth 3 :=
  ⟨pathExpr n, ⟨(pathExpr_spec n).2.choose⟩⟩

theorem pathGraph_cliqueWidth_le_three (n : ℕ) : (SimpleGraph.pathGraph n).cliqueWidth ≤ 3 :=
  SimpleGraph.cliqueWidth_le_iff.mpr (pathGraph_hasCliqueWidth_three n)

end ExampleTwo

/-! ### Lemma 7 literal leaf-rule counterexample (`main.tex:1553, 1574–1575`) -/

section Lemma7Counterexample

/-- Combining two optional surpluses (`none` = `∞`). -/
@[expose] def optMin : Option ℤ → Option ℤ → Option ℤ
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

/-- Decrementing a label's surplus by `r` (`∞ - r = ∞`). -/
@[expose] def optSub : Option ℤ → ℕ → Option ℤ
  | none, _ => none
  | some a, k => some (a - (k : ℤ))

/-- Checking `s ≥ 1` (`∞ ≥ 1` is `True`). -/
@[expose] def optGeOne : Option ℤ → Prop
  | none => True
  | some a => 1 ≤ a

/-- The irredundant 2-expression `η_{0,1}(0(v_0) ∪ 1(v_1))` evaluating to `K_2`. -/
@[expose] def k2Expr : CwExpr 2 :=
  .join 0 1 (by decide) (.union (.vertex 0) (.vertex 1))

theorem k2Expr_isIrredundant : CwIrredundant k2Expr := by decide

/-- Exact semantic model of the literal paper text in `main.tex:1553` and Lemma 7 (`1574–1575`),
where `s(i)` is taken only over vertices *in `S`*: at leaf `i(v)`, `S = ∅` sets `s(i) = ∞`
(`none`). -/
@[expose] def CwLiteralTuple {c : ℕ} (e : CwExpr c) (t : e.Vertex → ℕ)
    (r : Fin c → ℕ) (s : Fin c → Option ℤ) : Prop :=
  ∃ S : Finset e.Vertex,
    (∀ i : Fin c, r i = (S.filter fun v => e.label v = i).card) ∧
    (∀ i : Fin c, match s i with
      | none => ∀ v ∈ S, e.label v ≠ i
      | some z =>
          (∀ v ∈ S, e.label v = i → z ≤ (t v : ℤ) - (degIn e.graph S v : ℤ)) ∧
          (∃ v ∈ S, e.label v = i ∧ z = (t v : ℤ) - (degIn e.graph S v : ℤ)))

/-- Counterexample witnessing why `s(i)` must be tracked over all `v ∈ V_t^i` (`main.tex:1550`)
rather than only `v ∈ S ∩ V_t^i` (`main.tex:1553`, Lemma 7 `1574–1575`):
on `K_2` with thresholds `t = 1` and `k = 1`, the literal `S ∩ V_t^i` invariant accepts
`S = {v_1}` (giving `r = (0, 1)`, `s = (∞, 1)`), even though `v_0 ∉ S` violates `deg_S(v_0) < 1`
and `K_2` has no harmless set of size `≥ 1`. -/
theorem lemma7_literal_K2_counterexample :
    (∃ r : Fin 2 → ℕ, ∃ s : Fin 2 → Option ℤ,
      CwLiteralTuple k2Expr (fun _ => 1) r s ∧
      1 ≤ r 0 + r 1 ∧
      (∀ i : Fin 2, optGeOne (s i))) ∧
    ¬ HasHarmlessSet k2Expr.graph (fun _ => 1) 1 := by
  constructor
  · let v₀ : k2Expr.Vertex := .inr ()
    let S₀ : Finset k2Expr.Vertex := {v₀}
    refine ⟨![0, 1], ![none, some 1], ?_, by decide, fun i => ?_⟩
    · refine ⟨S₀, fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · have hcard : (S₀.filter fun v => k2Expr.label v = 0) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v hv
            rw [Finset.mem_singleton.mp hv]
            change (1 : Fin 2) ≠ 0
            decide
          simp [hcard]
        · have hcard : (S₀.filter fun v => k2Expr.label v = 1) = S₀ := by
            ext v
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hv
            rw [Finset.mem_singleton.mp hv]
            rfl
          simp [S₀, hcard]
      · fin_cases i
        · intro v hv hlab
          have hv' : v = v₀ := Finset.mem_singleton.mp hv
          subst hv'
          change (1 : Fin 2) = 0 at hlab
          exact absurd hlab (by decide)
        · have hdeg0 : degIn k2Expr.graph S₀ v₀ = 0 := by
            rw [degIn_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro w hw
            rw [Finset.mem_singleton.mp hw]
            exact k2Expr.graph.loopless.irrefl _
          refine ⟨fun v hv _ => ?_, v₀, Finset.mem_singleton_self _, rfl, ?_⟩
          · have hv' : v = v₀ := Finset.mem_singleton.mp hv
            subst hv'
            rw [hdeg0]; decide
          · rw [hdeg0]; decide
    · fin_cases i <;> simp [optGeOne]
  · rintro ⟨S, hS, hcard⟩
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hother : ∃ v : k2Expr.Vertex, k2Expr.graph.Adj v u := by
      rcases u with x | y
      · cases x
        exact ⟨.inr (), by simp only [k2Expr, CwExpr.graph_join_adj]; right; right; decide⟩
      · cases y
        exact ⟨.inl (), by simp only [k2Expr, CwExpr.graph_join_adj]; right; left; decide⟩
    obtain ⟨v, hv⟩ := hother
    have hlt := hS v
    rw [degIn_eq_card_filter] at hlt
    have hmem : u ∈ S.filter (k2Expr.graph.Adj v) := Finset.mem_filter.mpr ⟨hu, hv⟩
    have hpos : 0 < (S.filter (k2Expr.graph.Adj v)).card := Finset.card_pos.mpr ⟨u, hmem⟩
    have h1 : (fun _ : k2Expr.Vertex => 1) v = 1 := rfl
    omega

end Lemma7Counterexample

/-! ### Repaired bounded clique-width DP and operation count -/

section RepairedDP

variable {c : ℕ}

/-- Repaired DP tuple validity matching `main.tex:1550` verbatim: for every label `i : Fin c`,
`r i = |S ∩ V_t^i|` and `s i` is the exact minimum of `t v - |N_{G_t}(v) ∩ S|` over **all**
vertices `v ∈ V_t^i` (or `none = ∞` if `V_t^i = ∅`). -/
@[expose] def CwValidTuple (e : CwExpr c) (t : e.Vertex → ℕ)
    (r : Fin c → ℕ) (s : Fin c → Option ℤ) : Prop :=
  ∃ S : Finset e.Vertex,
    (∀ i : Fin c, r i = (S.filter fun v => e.label v = i).card) ∧
    (∀ i : Fin c, match s i with
      | none => ∀ v : e.Vertex, e.label v ≠ i
      | some z =>
          (∀ v : e.Vertex, e.label v = i → z ≤ (t v : ℤ) - (degIn e.graph S v : ℤ)) ∧
          (∃ v : e.Vertex, e.label v = i ∧ z = (t v : ℤ) - (degIn e.graph S v : ℤ)))

theorem cwValidTuple_empty (t : (CwExpr.empty : CwExpr c).Vertex → ℕ)
    (r : Fin c → ℕ) (s : Fin c → Option ℤ) :
    CwValidTuple .empty t r s ↔ ∀ i : Fin c, r i = 0 ∧ s i = none := by
  constructor
  · rintro ⟨S, hr, hs⟩ i
    have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem fun x _ => x.elim
    subst hSe
    refine ⟨by simpa using hr i, ?_⟩
    cases hsi : s i with
    | none => rfl
    | some z =>
      have := hs i
      rw [hsi] at this
      exact this.2.choose.elim
  · intro h
    refine ⟨∅, fun i => by simp [(h i).1], fun i => ?_⟩
    rw [(h i).2]
    exact fun x => x.elim

theorem cwValidTuple_vertex (l : Fin c) (t : (CwExpr.vertex l).Vertex → ℕ)
    (r : Fin c → ℕ) (s : Fin c → Option ℤ) :
    CwValidTuple (.vertex l) t r s ↔
      (∀ j : Fin c, j ≠ l → r j = 0 ∧ s j = none) ∧
      (r l = 0 ∨ r l = 1) ∧ s l = some (t () : ℤ) := by
  classical
  constructor
  · rintro ⟨S, hr, hs⟩
    have hdeg0 : degIn (CwExpr.vertex l).graph S () = 0 := by
      rw [degIn_eq_card_filter]
      exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => h)
    refine ⟨fun j hjl => ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [hr j]
        exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ heq => hjl heq.symm)
      · have hsj := hs j
        cases hval : s j with
        | none => rfl
        | some z =>
          rw [hval] at hsj
          obtain ⟨v, hv, _⟩ := hsj.2
          exact (hjl hv.symm).elim
    · have hrl := hr l
      have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun _ _ _ _ => rfl
      have hle := Finset.card_filter_le S (fun v => (CwExpr.vertex l).label v = l)
      omega
    · have hsl := hs l
      cases hval : s l with
      | none =>
        rw [hval] at hsl
        exact (hsl () rfl).elim
      | some z =>
        rw [hval] at hsl
        obtain ⟨u, _, hu⟩ := hsl.2
        cases u
        rw [hdeg0] at hu
        simp [hu]
  · rintro ⟨hne, hrl, hsl⟩
    rcases hrl with hl0 | hl1
    · refine ⟨∅, fun i => ?_, fun i => ?_⟩
      · by_cases hi : i = l
        · subst hi; simp [hl0]
        · simp [(hne i hi).1, Ne.symm hi]
      · by_cases hi : i = l
        · subst hi; rw [hsl]
          refine ⟨fun v _ => ?_, (), rfl, ?_⟩
          · rw [degIn_eq_card_filter]; simp
          · rw [degIn_eq_card_filter]; simp
        · rw [(hne i hi).2]; exact fun _ h => hi h.symm
    · refine ⟨{()}, fun i => ?_, fun i => ?_⟩
      · by_cases hi : i = l
        · subst hi; simp [hl1]
        · simp [(hne i hi).1, Ne.symm hi]
      · by_cases hi : i = l
        · subst hi; rw [hsl]
          have hdeg0 : degIn (CwExpr.vertex i).graph {()} () = 0 := by
            rw [degIn_eq_card_filter]
            exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => h)
          refine ⟨fun v _ => ?_, (), rfl, ?_⟩
          · rw [hdeg0]; simp
          · rw [hdeg0]; simp
        · rw [(hne i hi).2]; exact fun _ h => hi h.symm

private lemma degIn_sum_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (S₁ : Finset V₁) (S₂ : Finset V₂) (u : V₁) :
    degIn (G₁ ⊕g G₂) (S₁.disjSum S₂) (.inl u) = degIn G₁ S₁ u := by
  classical
  rw [degIn_eq_card_filter, degIn_eq_card_filter]
  have hfilt : (S₁.disjSum S₂).filter ((G₁ ⊕g G₂).Adj (.inl u)) =
      (S₁.filter (G₁.Adj u)).map ⟨.inl, Sum.inl_injective⟩ := by
    ext (a | b) <;> simp
  rw [hfilt, Finset.card_map]

private lemma degIn_sum_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (S₁ : Finset V₁) (S₂ : Finset V₂) (v : V₂) :
    degIn (G₁ ⊕g G₂) (S₁.disjSum S₂) (.inr v) = degIn G₂ S₂ v := by
  classical
  rw [degIn_eq_card_filter, degIn_eq_card_filter]
  have hfilt : (S₁.disjSum S₂).filter ((G₁ ⊕g G₂).Adj (.inr v)) =
      (S₂.filter (G₂.Adj v)).map ⟨.inr, Sum.inr_injective⟩ := by
    ext (a | b) <;> simp
  rw [hfilt, Finset.card_map]

private lemma degIn_join {e : CwExpr c} {src dst : Fin c} (hne : src ≠ dst)
    (hirr : CwIrredundant (CwExpr.join src dst hne e))
    (S : Finset e.Vertex) (u : e.Vertex) :
    degIn (CwExpr.join src dst hne e).graph S u =
      degIn e.graph S u +
        (if e.label u = src then (S.filter fun w => e.label w = dst).card
         else if e.label u = dst then (S.filter fun w => e.label w = src).card
         else 0) := by
  classical
  rw [degIn_eq_card_filter, degIn_eq_card_filter]
  have hno := hirr.2
  have hdisj : ∀ w ∈ S, ¬ (e.graph.Adj u w ∧
      ((e.label u = src ∧ e.label w = dst) ∨ (e.label u = dst ∧ e.label w = src))) := by
    intro w _ ⟨hadj, hlab⟩
    rcases hlab with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact hno u w hu hw hadj
    · exact hno w u hw hu hadj.symm
  have hfilt : S.filter ((CwExpr.join src dst hne e).graph.Adj u) =
      S.filter (e.graph.Adj u) ∪
        S.filter (fun w =>
          (e.label u = src ∧ e.label w = dst) ∨ (e.label u = dst ∧ e.label w = src)) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_union, CwExpr.graph_join_adj]
    tauto
  rw [hfilt, Finset.card_union_of_disjoint]
  · congr 1
    by_cases hs : e.label u = src
    · have hf : S.filter (fun w => (e.label u = src ∧ e.label w = dst) ∨
          (e.label u = dst ∧ e.label w = src)) = S.filter (fun w => e.label w = dst) := by
        refine Finset.filter_congr fun w _ => ?_
        constructor
        · rintro (⟨_, hw⟩ | ⟨h1, _⟩)
          · exact hw
          · exact absurd (hs.symm.trans h1) hne
        · intro hw; exact Or.inl ⟨hs, hw⟩
      rw [hf]
      simp only [hs, ↓reduceIte]
    · by_cases hd : e.label u = dst
      · have hf : S.filter (fun w => (e.label u = src ∧ e.label w = dst) ∨
            (e.label u = dst ∧ e.label w = src)) = S.filter (fun w => e.label w = src) := by
          refine Finset.filter_congr fun w _ => ?_
          constructor
          · rintro (⟨h1, _⟩ | ⟨_, hw⟩)
            · exact absurd h1 hs
            · exact hw
          · intro hw; exact Or.inr ⟨hd, hw⟩
        rw [hf]
        simp only [hd, hne.symm, ↓reduceIte]
      · simp only [hs, hd, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w _ h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> contradiction
  · rw [Finset.disjoint_filter]
    intro w hw h1 h2
    exact hdisj w hw ⟨h1, h2⟩

theorem cwValidTuple_union {e₁ e₂ : CwExpr c} {t : (CwExpr.union e₁ e₂).Vertex → ℕ}
    {r : Fin c → ℕ} {s : Fin c → Option ℤ} :
    CwValidTuple (.union e₁ e₂) t r s ↔
      ∃ (r₁ r₂ : Fin c → ℕ) (s₁ s₂ : Fin c → Option ℤ),
        CwValidTuple e₁ (t ∘ .inl) r₁ s₁ ∧
        CwValidTuple e₂ (t ∘ .inr) r₂ s₂ ∧
        (∀ i, r i = r₁ i + r₂ i) ∧
        (∀ i, s i = optMin (s₁ i) (s₂ i)) := by
  classical
  constructor
  · rintro ⟨S, hr, hs⟩
    let S₁ : Finset e₁.Vertex := S.preimage Sum.inl (Sum.inl_injective.injOn)
    let S₂ : Finset e₂.Vertex := S.preimage Sum.inr (Sum.inr_injective.injOn)
    have hS_eq : S = S₁.disjSum S₂ := by
      ext (x | y) <;> simp [S₁, S₂]
    have hdeg1 : ∀ x : e₁.Vertex,
        degIn (CwExpr.union e₁ e₂).graph S (.inl x) = degIn e₁.graph S₁ x :=
      fun x => by rw [hS_eq, CwExpr.graph_union]; exact degIn_sum_inl S₁ S₂ x
    have hdeg2 : ∀ y : e₂.Vertex,
        degIn (CwExpr.union e₁ e₂).graph S (.inr y) = degIn e₂.graph S₂ y :=
      fun y => by rw [hS_eq, CwExpr.graph_union]; exact degIn_sum_inr S₁ S₂ y
    let r₁ : Fin c → ℕ := fun i => (S₁.filter fun x => e₁.label x = i).card
    let r₂ : Fin c → ℕ := fun i => (S₂.filter fun y => e₂.label y = i).card
    let f₁ : Fin c → Option ℤ := fun i =>
      if h : (Finset.univ.filter fun x : e₁.Vertex => e₁.label x = i).Nonempty then
        some ((Finset.univ.filter fun x : e₁.Vertex => e₁.label x = i).inf' h
          fun x => (t (.inl x) : ℤ) - (degIn e₁.graph S₁ x : ℤ))
      else none
    let f₂ : Fin c → Option ℤ := fun i =>
      if h : (Finset.univ.filter fun y : e₂.Vertex => e₂.label y = i).Nonempty then
        some ((Finset.univ.filter fun y : e₂.Vertex => e₂.label y = i).inf' h
          fun y => (t (.inr y) : ℤ) - (degIn e₂.graph S₂ y : ℤ))
      else none
    refine ⟨r₁, r₂, f₁, f₂, ⟨S₁, fun _ => rfl, fun i => ?_⟩,
      ⟨S₂, fun _ => rfl, fun i => ?_⟩, fun i => ?_, fun i => ?_⟩
    · dsimp only [f₁]
      split_ifs with hne
      · refine ⟨fun v hv => Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩), ?_⟩
        obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' hne
          (fun x => (t (.inl x) : ℤ) - (degIn e₁.graph S₁ x : ℤ))
        exact ⟨v, (Finset.mem_filter.mp hv).2, hmin⟩
      · intro v hv
        exact hne ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    · dsimp only [f₂]
      split_ifs with hne
      · refine ⟨fun v hv => Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩), ?_⟩
        obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' hne
          (fun y => (t (.inr y) : ℤ) - (degIn e₂.graph S₂ y : ℤ))
        exact ⟨v, (Finset.mem_filter.mp hv).2, hmin⟩
      · intro v hv
        exact hne ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    · rw [hr i, hS_eq]
      have hfilt : (S₁.disjSum S₂).filter (fun v => (CwExpr.union e₁ e₂).label v = i) =
          (S₁.filter fun x => e₁.label x = i).disjSum (S₂.filter fun y => e₂.label y = i) := by
        ext (x | y) <;> simp
      rw [hfilt, Finset.card_disjSum]
    · have hsi := hs i
      dsimp only [f₁, f₂]
      split_ifs with hne1 hne2 hne2
      · obtain ⟨v₁, hv1m, hv1⟩ := Finset.exists_mem_eq_inf' hne1
          (fun x => (t (.inl x) : ℤ) - (degIn e₁.graph S₁ x : ℤ))
        obtain ⟨v₂, hv2m, hv2⟩ := Finset.exists_mem_eq_inf' hne2
          (fun y => (t (.inr y) : ℤ) - (degIn e₂.graph S₂ y : ℤ))
        have hv1_lab : e₁.label v₁ = i := (Finset.mem_filter.mp hv1m).2
        have hv2_lab : e₂.label v₂ = i := (Finset.mem_filter.mp hv2m).2
        cases hval : s i with
        | none =>
          rw [hval] at hsi
          exact (hsi (.inl v₁) hv1_lab).elim
        | some z =>
          rw [hval] at hsi
          dsimp only [optMin]
          congr 1
          have hle1 : z ≤ (t (.inl v₁) : ℤ) - (degIn e₁.graph S₁ v₁ : ℤ) := by
            rw [← hdeg1]; exact hsi.1 (.inl v₁) hv1_lab
          have hle2 : z ≤ (t (.inr v₂) : ℤ) - (degIn e₂.graph S₂ v₂ : ℤ) := by
            rw [← hdeg2]; exact hsi.1 (.inr v₂) hv2_lab
          apply le_antisymm
          · exact le_min (hv1 ▸ hle1) (hv2 ▸ hle2)
          · obtain ⟨w, hwl, hw⟩ := hsi.2
            rcases w with x | y
            · have hx1 : (Finset.univ.filter fun x : e₁.Vertex => e₁.label x = i).inf' hne1
                  (fun x => (t (.inl x) : ℤ) - (degIn e₁.graph S₁ x : ℤ)) ≤
                  (t (.inl x) : ℤ) - (degIn e₁.graph S₁ x : ℤ) :=
                Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwl⟩)
              rw [← hdeg1] at hx1
              exact (min_le_left _ _).trans (hx1.trans hw.symm.le)
            · have hy2 : (Finset.univ.filter fun y : e₂.Vertex => e₂.label y = i).inf' hne2
                  (fun y => (t (.inr y) : ℤ) - (degIn e₂.graph S₂ y : ℤ)) ≤
                  (t (.inr y) : ℤ) - (degIn e₂.graph S₂ y : ℤ) :=
                Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hwl⟩)
              rw [← hdeg2] at hy2
              exact (min_le_right _ _).trans (hy2.trans hw.symm.le)
      · obtain ⟨v₁, hv1m, hv1⟩ := Finset.exists_mem_eq_inf' hne1
          (fun x => (t (.inl x) : ℤ) - (degIn e₁.graph S₁ x : ℤ))
        have hv1_lab : e₁.label v₁ = i := (Finset.mem_filter.mp hv1m).2
        cases hval : s i with
        | none =>
          rw [hval] at hsi; exact (hsi (.inl v₁) hv1_lab).elim
        | some z =>
          rw [hval] at hsi
          dsimp only [optMin]; congr 1
          apply le_antisymm
          · have h1 := hsi.1 (.inl v₁) hv1_lab
            rw [hdeg1] at h1
            exact h1.trans hv1.symm.le
          · obtain ⟨w, hwl, hw⟩ := hsi.2
            rcases w with x | y
            · rw [hw, hdeg1]
              exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwl⟩)
            · exact (hne2 ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hwl⟩⟩).elim
      · obtain ⟨v₂, hv2m, hv2⟩ := Finset.exists_mem_eq_inf' hne2
          (fun y => (t (.inr y) : ℤ) - (degIn e₂.graph S₂ y : ℤ))
        have hv2_lab : e₂.label v₂ = i := (Finset.mem_filter.mp hv2m).2
        cases hval : s i with
        | none =>
          rw [hval] at hsi; exact (hsi (.inr v₂) hv2_lab).elim
        | some z =>
          rw [hval] at hsi
          dsimp only [optMin]; congr 1
          apply le_antisymm
          · have h2 := hsi.1 (.inr v₂) hv2_lab
            rw [hdeg2] at h2
            exact h2.trans hv2.symm.le
          · obtain ⟨w, hwl, hw⟩ := hsi.2
            rcases w with x | y
            · exact (hne1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwl⟩⟩).elim
            · rw [hw, hdeg2]
              exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hwl⟩)
      · dsimp only [optMin]
        cases hval : s i with
        | none => rfl
        | some z =>
          rw [hval] at hsi
          obtain ⟨w, hwl, _⟩ := hsi.2
          rcases w with x | y
          · exact (hne1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwl⟩⟩).elim
          · exact (hne2 ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hwl⟩⟩).elim
  · rintro ⟨r₁, r₂, s₁, s₂, ⟨S₁, hr1, hs1⟩, ⟨S₂, hr2, hs2⟩, hr, hs⟩
    refine ⟨S₁.disjSum S₂, fun i => ?_, fun i => ?_⟩
    · have hfilt : (S₁.disjSum S₂).filter (fun v => (CwExpr.union e₁ e₂).label v = i) =
          (S₁.filter fun x => e₁.label x = i).disjSum (S₂.filter fun y => e₂.label y = i) := by
        ext (x | y) <;> simp
      rw [hfilt, Finset.card_disjSum, hr i, hr1 i, hr2 i]
    · have h1 := hs1 i
      have h2 := hs2 i
      rw [hs i]
      have hdeg1 : ∀ x : e₁.Vertex,
          degIn (e₁.graph ⊕g e₂.graph) (S₁.disjSum S₂) (.inl x) = degIn e₁.graph S₁ x :=
        fun x => degIn_sum_inl S₁ S₂ x
      have hdeg2 : ∀ y : e₂.Vertex,
          degIn (e₁.graph ⊕g e₂.graph) (S₁.disjSum S₂) (.inr y) = degIn e₂.graph S₂ y :=
        fun y => degIn_sum_inr S₁ S₂ y
      cases hs1v : s₁ i with
      | none =>
        cases hs2v : s₂ i with
        | none =>
          rw [hs1v] at h1; rw [hs2v] at h2; simp only [optMin]
          rintro (x | y) hxy
          · exact h1 x hxy
          · exact h2 y hxy
        | some z₂ =>
          rw [hs1v] at h1; rw [hs2v] at h2; simp only [optMin, CwExpr.graph_union]
          refine ⟨?_, ?_⟩
          · rintro (x | y) hxy
            · exact (h1 x hxy).elim
            · rw [hdeg2]; exact h2.1 y hxy
          · obtain ⟨y, hy, hz⟩ := h2.2
            exact ⟨.inr y, hy, by rw [hdeg2]; exact hz⟩
      | some z₁ =>
        cases hs2v : s₂ i with
        | none =>
          rw [hs1v] at h1; rw [hs2v] at h2; simp only [optMin, CwExpr.graph_union]
          refine ⟨?_, ?_⟩
          · rintro (x | y) hxy
            · rw [hdeg1]; exact h1.1 x hxy
            · exact (h2 y hxy).elim
          · obtain ⟨x, hx, hz⟩ := h1.2
            exact ⟨.inl x, hx, by rw [hdeg1]; exact hz⟩
        | some z₂ =>
          rw [hs1v] at h1; rw [hs2v] at h2; simp only [optMin, CwExpr.graph_union]
          refine ⟨?_, ?_⟩
          · rintro (x | y) hxy
            · rw [hdeg1]; exact (min_le_left _ _).trans (h1.1 x hxy)
            · rw [hdeg2]; exact (min_le_right _ _).trans (h2.1 y hxy)
          · cases le_total z₁ z₂ with
            | inl hle =>
              obtain ⟨x, hx, hz⟩ := h1.2
              exact ⟨.inl x, hx, by rw [hdeg1, min_eq_left hle]; exact hz⟩
            | inr hle =>
              obtain ⟨y, hy, hz⟩ := h2.2
              exact ⟨.inr y, hy, by rw [hdeg2, min_eq_right hle]; exact hz⟩

theorem cwValidTuple_join {src dst : Fin c} {hne : src ≠ dst} {e : CwExpr c}
    (hirr : CwIrredundant (CwExpr.join src dst hne e))
    {t : (CwExpr.join src dst hne e).Vertex → ℕ} {r : Fin c → ℕ} {s : Fin c → Option ℤ} :
    CwValidTuple (.join src dst hne e) t r s ↔
      ∃ s' : Fin c → Option ℤ,
        CwValidTuple e t r s' ∧
        (∀ h : Fin c, h ≠ src → h ≠ dst → s h = s' h) ∧
        s src = optSub (s' src) (r dst) ∧
        s dst = optSub (s' dst) (r src) := by
  classical
  constructor
  · rintro ⟨S, hr, hs⟩
    let s' : Fin c → Option ℤ := fun h =>
      if h = src then
        match s src with
        | none => none
        | some z => some (z + (r dst : ℤ))
      else if h = dst then
        match s dst with
        | none => none
        | some z => some (z + (r src : ℤ))
      else s h
    have hr_src : (S.filter fun w => e.label w = src).card = r src := (hr src).symm
    have hr_dst : (S.filter fun w => e.label w = dst).card = r dst := (hr dst).symm
    refine ⟨s', ⟨S, hr, fun h => ?_⟩, fun h hs' hd' => ?_, ?_, ?_⟩
    · have hsh := hs h
      have hdeg := fun v => degIn_join hne hirr S v
      by_cases hhs : h = src
      · rw [hhs]
        simp only [s', ↓reduceIte]
        rw [hhs] at hsh
        cases hval : s src with
        | none => rw [hval] at hsh; exact hsh
        | some z =>
          rw [hval] at hsh
          refine ⟨fun v hv => ?_, ?_⟩
          · have h1 := hsh.1 v hv
            have hdv := hdeg v
            simp only [hv, ↓reduceIte, hr_dst] at hdv
            omega
          · obtain ⟨v, hv, hz⟩ := hsh.2
            have hdv := hdeg v
            have hv' : e.label v = src := hv
            simp only [hv', ↓reduceIte, hr_dst] at hdv
            exact ⟨v, hv, by omega⟩
      · by_cases hhd : h = dst
        · rw [hhd]
          simp only [s', hne.symm, ↓reduceIte]
          rw [hhd] at hsh
          cases hval : s dst with
          | none => rw [hval] at hsh; exact hsh
          | some z =>
            rw [hval] at hsh
            refine ⟨fun v hv => ?_, ?_⟩
            · have h1 := hsh.1 v hv
              have hdv := hdeg v
              have hv' : e.label v = dst := hv
              simp only [hv', hne.symm, ↓reduceIte, hr_src] at hdv
              omega
            · obtain ⟨v, hv, hz⟩ := hsh.2
              have hdv := hdeg v
              have hv' : e.label v = dst := hv
              simp only [hv', hne.symm, ↓reduceIte, hr_src] at hdv
              exact ⟨v, hv, by omega⟩
        · simp only [s', hhs, hhd, ↓reduceIte]
          cases hval : s h with
          | none => rw [hval] at hsh; exact hsh
          | some z =>
            rw [hval] at hsh
            refine ⟨fun v hv => ?_, ?_⟩
            · have h1 := hsh.1 v hv
              have hdv := hdeg v
              have hs1 : e.label v ≠ src := fun h' => hhs (hv.symm.trans h')
              have hd1 : e.label v ≠ dst := fun h' => hhd (hv.symm.trans h')
              simp only [hs1, hd1, ↓reduceIte, Nat.add_zero] at hdv
              omega
            · obtain ⟨v, hv, hz⟩ := hsh.2
              have hdv := hdeg v
              have hs1 : e.label v ≠ src := fun h' => hhs (hv.symm.trans h')
              have hd1 : e.label v ≠ dst := fun h' => hhd (hv.symm.trans h')
              simp only [hs1, hd1, ↓reduceIte, Nat.add_zero] at hdv
              exact ⟨v, hv, by omega⟩
    · simp [s', hs', hd']
    · simp only [s', ↓reduceIte]
      cases s src with
      | none => rfl
      | some z => simp [optSub]
    · simp only [s', hne.symm, ↓reduceIte]
      cases s dst with
      | none => rfl
      | some z => simp [optSub]
  · rintro ⟨s', ⟨S, hr, hs'⟩, hother, hsrc, hdst⟩
    have hr_src : (S.filter fun w => e.label w = src).card = r src := (hr src).symm
    have hr_dst : (S.filter fun w => e.label w = dst).card = r dst := (hr dst).symm
    refine ⟨S, hr, fun i => ?_⟩
    have hdeg := fun v => degIn_join hne hirr S v
    by_cases his : i = src
    · rw [his, hsrc]
      have hs'i := hs' src
      cases hval : s' src with
      | none => rw [hval] at hs'i; exact hs'i
      | some z =>
        rw [hval] at hs'i
        simp only [optSub]
        refine ⟨fun v hv => ?_, ?_⟩
        · have hv' : e.label v = src := hv
          have h1 := hs'i.1 v hv'
          have hdv := hdeg v
          simp only [hv', ↓reduceIte, hr_dst] at hdv
          omega
        · obtain ⟨v, hv, hz⟩ := hs'i.2
          have hdv := hdeg v
          simp only [hv, ↓reduceIte, hr_dst] at hdv
          exact ⟨v, hv, by omega⟩
    · by_cases hid : i = dst
      · rw [hid, hdst]
        have hs'i := hs' dst
        cases hval : s' dst with
        | none => rw [hval] at hs'i; exact hs'i
        | some z =>
          rw [hval] at hs'i
          simp only [optSub]
          refine ⟨fun v hv => ?_, ?_⟩
          · have hv' : e.label v = dst := hv
            have h1 := hs'i.1 v hv'
            have hdv := hdeg v
            simp only [hv', hne.symm, ↓reduceIte, hr_src] at hdv
            omega
          · obtain ⟨v, hv, hz⟩ := hs'i.2
            have hdv := hdeg v
            simp only [hv, hne.symm, ↓reduceIte, hr_src] at hdv
            exact ⟨v, hv, by omega⟩
      · rw [hother i his hid]
        have hs'i := hs' i
        cases hval : s' i with
        | none => rw [hval] at hs'i; exact hs'i
        | some z =>
          rw [hval] at hs'i
          refine ⟨fun v hv => ?_, ?_⟩
          · have h1 := hs'i.1 v hv
            have hdv := hdeg v
            have hs1 : e.label v ≠ src := fun h' => his (hv.symm.trans h')
            have hd1 : e.label v ≠ dst := fun h' => hid (hv.symm.trans h')
            simp only [hs1, hd1, ↓reduceIte, Nat.add_zero] at hdv
            omega
          · obtain ⟨v, hv, hz⟩ := hs'i.2
            have hdv := hdeg v
            have hs1 : e.label v ≠ src := fun h' => his (hv.symm.trans h')
            have hd1 : e.label v ≠ dst := fun h' => hid (hv.symm.trans h')
            simp only [hs1, hd1, ↓reduceIte, Nat.add_zero] at hdv
            exact ⟨v, hv, by omega⟩

theorem cwValidTuple_relabel {src dst : Fin c} {hne : src ≠ dst} {e : CwExpr c}
    {t : (CwExpr.relabel src dst hne e).Vertex → ℕ} {r : Fin c → ℕ} {s : Fin c → Option ℤ} :
    CwValidTuple (.relabel src dst hne e) t r s ↔
      ∃ (r' : Fin c → ℕ) (s' : Fin c → Option ℤ),
        CwValidTuple e t r' s' ∧
        r src = 0 ∧
        r dst = r' src + r' dst ∧
        (∀ h : Fin c, h ≠ src → h ≠ dst → r h = r' h) ∧
        s src = none ∧
        s dst = optMin (s' src) (s' dst) ∧
        (∀ h : Fin c, h ≠ src → h ≠ dst → s h = s' h) := by
  classical
  constructor
  · rintro ⟨S, hr, hs⟩
    let r' : Fin c → ℕ := fun i => (S.filter fun v => e.label v = i).card
    let s' : Fin c → Option ℤ := fun i =>
      if h : (Finset.univ.filter fun v : e.Vertex => e.label v = i).Nonempty then
        some ((Finset.univ.filter fun v : e.Vertex => e.label v = i).inf' h
          fun v => (t v : ℤ) - (degIn e.graph S v : ℤ))
      else none
    refine ⟨r', s', ⟨S, fun _ => rfl, fun i => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [s']
      split_ifs with hne_i
      · refine ⟨fun v hv => Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩), ?_⟩
        obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' hne_i
          (fun v => (t v : ℤ) - (degIn e.graph S v : ℤ))
        exact ⟨v, (Finset.mem_filter.mp hv).2, hmin⟩
      · intro v hv; exact hne_i ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    · rw [hr src]
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ h => ?_)
      simp only [CwExpr.label_relabel] at h
      split_ifs at h with hv
      · exact hne.symm h
      · exact hv h
    · rw [hr dst]
      have hdisj : Disjoint (S.filter fun v => e.label v = src)
          (S.filter fun v => e.label v = dst) := by
        rw [Finset.disjoint_filter]; intro v _ h1 h2; exact hne (h1.symm.trans h2)
      have hun : S.filter (fun v => (CwExpr.relabel src dst hne e).label v = dst) =
          S.filter (fun v => e.label v = src) ∪ S.filter (fun v => e.label v = dst) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_union]
        rw [CwExpr.label_relabel]
        constructor
        · rintro ⟨hvS, hlab⟩
          split_ifs at hlab with hvs
          · exact Or.inl ⟨hvS, hvs⟩
          · exact Or.inr ⟨hvS, hlab⟩
        · rintro (⟨hvS, hvs⟩ | ⟨hvS, hvd⟩)
          · exact ⟨hvS, by simp only [hvs, ↓reduceIte]⟩
          · refine ⟨hvS, ?_⟩
            split_ifs <;> [rfl; exact hvd]
      rw [hun, Finset.card_union_of_disjoint hdisj]
    · intro h hs1 hd1
      rw [hr h]
      congr 1
      ext v
      simp only [Finset.mem_filter]
      rw [CwExpr.label_relabel]
      constructor <;> rintro ⟨hvS, hlab⟩ <;> refine ⟨hvS, ?_⟩
      · split_ifs at hlab
        · exact (hd1 hlab.symm).elim
        · exact hlab
      · simp only [hlab, hs1, ↓reduceIte]
    · have hss := hs src
      cases hval : s src with
      | none => rfl
      | some z =>
        rw [hval] at hss
        obtain ⟨v, hv, _⟩ := hss.2
        simp only [CwExpr.label_relabel] at hv
        split_ifs at hv
        · exact (hne.symm hv).elim
        · contradiction
    · have hsd := hs dst
      have hlab_dst : ∀ v : e.Vertex,
          (CwExpr.relabel src dst hne e).label v = dst ↔ e.label v = src ∨ e.label v = dst := by
        intro v
        simp only [CwExpr.label_relabel]
        split_ifs with hvs <;> simp [hvs]
      dsimp only [s']
      split_ifs with h1 h2 h2
      · obtain ⟨v₁, hv1m, hv1⟩ := Finset.exists_mem_eq_inf' h1
          (fun v => (t v : ℤ) - (degIn e.graph S v : ℤ))
        obtain ⟨v₂, hv2m, hv2⟩ := Finset.exists_mem_eq_inf' h2
          (fun v => (t v : ℤ) - (degIn e.graph S v : ℤ))
        have hl1 : (CwExpr.relabel src dst hne e).label v₁ = dst :=
          (hlab_dst v₁).mpr (Or.inl (Finset.mem_filter.mp hv1m).2)
        have hl2 : (CwExpr.relabel src dst hne e).label v₂ = dst :=
          (hlab_dst v₂).mpr (Or.inr (Finset.mem_filter.mp hv2m).2)
        cases hval : s dst with
        | none => rw [hval] at hsd; exact (hsd v₁ hl1).elim
        | some z =>
          rw [hval] at hsd
          dsimp only [optMin]; congr 1
          apply le_antisymm
          · exact le_min (hv1 ▸ hsd.1 v₁ hl1) (hv2 ▸ hsd.1 v₂ hl2)
          · obtain ⟨w, hwl, hw⟩ := hsd.2
            rcases (hlab_dst w).mp hwl with hws | hwd
            · have hm1 : (Finset.univ.filter fun v : e.Vertex => e.label v = src).inf' h1
                  (fun v => (t v : ℤ) - (degIn e.graph S v : ℤ)) ≤
                  (t w : ℤ) - (degIn e.graph S w : ℤ) :=
                Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hws⟩)
              exact (min_le_left _ _).trans (hm1.trans hw.symm.le)
            · have hm2 : (Finset.univ.filter fun v : e.Vertex => e.label v = dst).inf' h2
                  (fun v => (t v : ℤ) - (degIn e.graph S v : ℤ)) ≤
                  (t w : ℤ) - (degIn e.graph S w : ℤ) :=
                Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwd⟩)
              exact (min_le_right _ _).trans (hm2.trans hw.symm.le)
      · obtain ⟨v₁, hv1m, hv1⟩ := Finset.exists_mem_eq_inf' h1
          (fun v => (t v : ℤ) - (degIn e.graph S v : ℤ))
        have hl1 : (CwExpr.relabel src dst hne e).label v₁ = dst :=
          (hlab_dst v₁).mpr (Or.inl (Finset.mem_filter.mp hv1m).2)
        cases hval : s dst with
        | none => rw [hval] at hsd; exact (hsd v₁ hl1).elim
        | some z =>
          rw [hval] at hsd; dsimp only [optMin]; congr 1
          apply le_antisymm
          · exact (hsd.1 v₁ hl1).trans hv1.symm.le
          · obtain ⟨w, hwl, hw⟩ := hsd.2
            rcases (hlab_dst w).mp hwl with hws | hwd
            · rw [hw]
              exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hws⟩)
            · exact (h2 ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwd⟩⟩).elim
      · obtain ⟨v₂, hv2m, hv2⟩ := Finset.exists_mem_eq_inf' h2
          (fun v => (t v : ℤ) - (degIn e.graph S v : ℤ))
        have hl2 : (CwExpr.relabel src dst hne e).label v₂ = dst :=
          (hlab_dst v₂).mpr (Or.inr (Finset.mem_filter.mp hv2m).2)
        cases hval : s dst with
        | none => rw [hval] at hsd; exact (hsd v₂ hl2).elim
        | some z =>
          rw [hval] at hsd; dsimp only [optMin]; congr 1
          apply le_antisymm
          · exact (hsd.1 v₂ hl2).trans hv2.symm.le
          · obtain ⟨w, hwl, hw⟩ := hsd.2
            rcases (hlab_dst w).mp hwl with hws | hwd
            · exact (h1 ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hws⟩⟩).elim
            · rw [hw]
              exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwd⟩)
      · dsimp only [optMin]
        cases hval : s dst with
        | none => rfl
        | some z =>
          rw [hval] at hsd
          obtain ⟨w, hwl, _⟩ := hsd.2
          rcases (hlab_dst w).mp hwl with hws | hwd
          · exact (h1 ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hws⟩⟩).elim
          · exact (h2 ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwd⟩⟩).elim
    · intro h hs1 hd1
      have hlab_h : ∀ v : e.Vertex, (CwExpr.relabel src dst hne e).label v = h ↔ e.label v = h := by
        intro v
        simp only [CwExpr.label_relabel]
        split_ifs with hvs
        · exact ⟨fun hl => (hd1 hl.symm).elim, fun hl => (hs1 (hl.symm.trans hvs)).elim⟩
        · rfl
      have hsh := hs h
      dsimp only [s']
      split_ifs with hh
      · obtain ⟨v₀, hv0m, hv0⟩ := Finset.exists_mem_eq_inf' hh
          (fun v => (t v : ℤ) - (degIn e.graph S v : ℤ))
        have hl0 : (CwExpr.relabel src dst hne e).label v₀ = h :=
          (hlab_h v₀).mpr (Finset.mem_filter.mp hv0m).2
        cases hval : s h with
        | none => rw [hval] at hsh; exact (hsh v₀ hl0).elim
        | some z =>
          rw [hval] at hsh; congr 1
          apply le_antisymm
          · exact (hsh.1 v₀ hl0).trans hv0.symm.le
          · obtain ⟨w, hwl, hw⟩ := hsh.2
            rw [hw]
            exact Finset.inf'_le (fun v : e.Vertex => (t v : ℤ) - (degIn e.graph S v : ℤ))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ w, (hlab_h w).mp hwl⟩)
      · cases hval : s h with
        | none => rfl
        | some z =>
          rw [hval] at hsh
          obtain ⟨w, hwl, _⟩ := hsh.2
          exact (hh ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, (hlab_h w).mp hwl⟩⟩).elim
  · rintro ⟨r', s', ⟨S, hr', hs'⟩, hrs, hrd, hro, hss, hsd, hso⟩
    refine ⟨S, fun i => ?_, fun i => ?_⟩
    · by_cases his : i = src
      · rw [his, hrs]
        refine (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun v _ hv => ?_)).symm
        simp only [CwExpr.label_relabel] at hv
        split_ifs at hv <;> [exact hne.symm hv; contradiction]
      · by_cases hid : i = dst
        · rw [hid, hrd, hr' src, hr' dst]
          have hdisj : Disjoint (S.filter fun v => e.label v = src)
              (S.filter fun v => e.label v = dst) := by
            rw [Finset.disjoint_filter]; intro v _ h1 h2; exact hne (h1.symm.trans h2)
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_union]
          rw [CwExpr.label_relabel]
          constructor
          · rintro (⟨hvS, h1⟩ | ⟨hvS, h2⟩)
            · exact ⟨hvS, by simp only [h1, ↓reduceIte]⟩
            · refine ⟨hvS, ?_⟩
              split_ifs <;> [rfl; exact h2]
          · rintro ⟨hvS, hl⟩; split_ifs at hl with hvs
            · exact Or.inl ⟨hvS, hvs⟩
            · exact Or.inr ⟨hvS, hl⟩
        · rw [hro i his hid, hr' i]
          congr 1; ext v
          simp only [Finset.mem_filter]
          rw [CwExpr.label_relabel]
          constructor
          · rintro ⟨hvS, hl⟩
            exact ⟨hvS, by simp only [hl, his, ↓reduceIte]⟩
          · rintro ⟨hvS, hl⟩
            refine ⟨hvS, ?_⟩
            split_ifs at hl
            · exact (hid hl.symm).elim
            · exact hl
    · by_cases his : i = src
      · rw [his, hss]
        intro v hv
        simp only [CwExpr.label_relabel] at hv
        split_ifs at hv <;> [exact hne.symm hv; contradiction]
      · by_cases hid : i = dst
        · rw [hid, hsd]
          have h1 := hs' src
          have h2 := hs' dst
          have hlab_dst : ∀ v : e.Vertex,
              (CwExpr.relabel src dst hne e).label v = dst ↔ e.label v = src ∨ e.label v = dst := by
            intro v; rw [CwExpr.label_relabel]; split_ifs with hvs <;> simp [hvs]
          cases hs1v : s' src with
          | none =>
            cases hs2v : s' dst with
            | none =>
              rw [hs1v] at h1; rw [hs2v] at h2; simp only [optMin]
              intro v hv; rcases (hlab_dst v).mp hv with h | h <;> [exact h1 v h; exact h2 v h]
            | some z₂ =>
              rw [hs1v] at h1; rw [hs2v] at h2; simp only [optMin, CwExpr.graph_relabel]
              refine ⟨fun v hv => ?_, ?_⟩
              · rcases (hlab_dst v).mp hv with h | h
                · exact (h1 v h).elim
                · exact h2.1 v h
              · obtain ⟨v, hv, hz⟩ := h2.2
                exact ⟨v, (hlab_dst v).mpr (Or.inr hv), hz⟩
          | some z₁ =>
            cases hs2v : s' dst with
            | none =>
              rw [hs1v] at h1; rw [hs2v] at h2; simp only [optMin, CwExpr.graph_relabel]
              refine ⟨fun v hv => ?_, ?_⟩
              · rcases (hlab_dst v).mp hv with h | h
                · exact h1.1 v h
                · exact (h2 v h).elim
              · obtain ⟨v, hv, hz⟩ := h1.2
                exact ⟨v, (hlab_dst v).mpr (Or.inl hv), hz⟩
            | some z₂ =>
              rw [hs1v] at h1; rw [hs2v] at h2; simp only [optMin, CwExpr.graph_relabel]
              refine ⟨fun v hv => ?_, ?_⟩
              · rcases (hlab_dst v).mp hv with h | h
                · exact (min_le_left _ _).trans (h1.1 v h)
                · exact (min_le_right _ _).trans (h2.1 v h)
              · cases le_total z₁ z₂ with
                | inl hle =>
                  obtain ⟨v, hv, hz⟩ := h1.2
                  exact ⟨v, (hlab_dst v).mpr (Or.inl hv), by rw [min_eq_left hle]; exact hz⟩
                | inr hle =>
                  obtain ⟨v, hv, hz⟩ := h2.2
                  exact ⟨v, (hlab_dst v).mpr (Or.inr hv), by rw [min_eq_right hle]; exact hz⟩
        · rw [hso i his hid]
          have hsi := hs' i
          have hlab_i : ∀ v : e.Vertex,
              (CwExpr.relabel src dst hne e).label v = i ↔ e.label v = i := by
            intro v; simp only [CwExpr.label_relabel]; split_ifs with hvs
            · exact ⟨fun hl => (hid hl.symm).elim, fun hl => (his (hl.symm.trans hvs)).elim⟩
            · rfl
          cases hval : s' i with
          | none => rw [hval] at hsi; intro v hv; exact hsi v ((hlab_i v).mp hv)
          | some z =>
            rw [hval] at hsi
            refine ⟨fun v hv => hsi.1 v ((hlab_i v).mp hv), ?_⟩
            obtain ⟨v, hv, hz⟩ := hsi.2
            exact ⟨v, (hlab_i v).mpr hv, hz⟩

/-- Root characterization (`main.tex:1554–1560`): `e.graph` has a harmless set of size at least
`k` with thresholds `t` iff some valid root DP tuple `(r, s)` has `k ≤ ∑ i, r i` and
`optGeOne (s i)` for all `i`. -/
theorem cwValidTuple_root_iff (e : CwExpr c) (t : e.Vertex → ℕ) (k : ℕ) :
    HasHarmlessSet e.graph t k ↔
      ∃ (r : Fin c → ℕ) (s : Fin c → Option ℤ),
        CwValidTuple e t r s ∧ k ≤ ∑ i : Fin c, r i ∧ ∀ i : Fin c, optGeOne (s i) := by
  classical
  constructor
  · rintro ⟨S, hS, hcard⟩
    let r : Fin c → ℕ := fun i => (S.filter fun v => e.label v = i).card
    let s : Fin c → Option ℤ := fun i =>
      if h : (Finset.univ.filter fun v : e.Vertex => e.label v = i).Nonempty then
        some ((Finset.univ.filter fun v : e.Vertex => e.label v = i).inf' h
          fun v => (t v : ℤ) - (degIn e.graph S v : ℤ))
      else none
    refine ⟨r, s, ⟨S, fun _ => rfl, fun i => ?_⟩, ?_, fun i => ?_⟩
    · dsimp only [s]
      split_ifs with hne
      · refine ⟨fun v hv => Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩), ?_⟩
        obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' hne
          (fun v => (t v : ℤ) - (degIn e.graph S v : ℤ))
        exact ⟨v, (Finset.mem_filter.mp hv).2, hmin⟩
      · intro v hv; exact hne ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    · have hpart : S.card = ∑ i : Fin c, (S.filter fun v => e.label v = i).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨fun hv => ⟨e.label v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
        · intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_filter]; intro v _ h1 h2; exact hij (h1.symm.trans h2)
      rw [← hpart]
      exact hcard
    · dsimp only [s]
      split_ifs with hne
      · simp only [optGeOne, Finset.le_inf'_iff, Finset.mem_filter, Finset.mem_univ, true_and]
        intro v _
        have := hS v
        omega
      · trivial
  · rintro ⟨r, s, ⟨S, hr, hs⟩, hcard, hpos⟩
    refine ⟨S, fun v => ?_, ?_⟩
    · have hsi := hs (e.label v)
      have hpi := hpos (e.label v)
      cases hval : s (e.label v) with
      | none =>
        rw [hval] at hsi
        exact (hsi v rfl).elim
      | some z =>
        rw [hval] at hsi hpi
        dsimp only [optGeOne] at hpi
        have hle := hsi.1 v rfl
        omega
    · have hpart : S.card = ∑ i : Fin c, r i := by
        have h1 : S.card = ∑ i : Fin c, (S.filter fun v => e.label v = i).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext v
            simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
            exact ⟨fun hv => ⟨e.label v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
          · intro i _ j _ hij
            rw [Function.onFun, Finset.disjoint_filter]
            intro v _ h1 h2
            exact hij (h1.symm.trans h2)
        rw [h1]
        exact Finset.sum_congr rfl fun i _ => (hr i).symm
      omega

/-- Clamping every threshold to `min (t v) (n + 1)` preserves `HasHarmlessSet` on any
`n`-vertex graph. -/
theorem hasHarmlessSet_clamp_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (t : V → ℕ)
    (n k : ℕ) (hn : Fintype.card V ≤ n) :
    HasHarmlessSet G (fun v => min (t v) (n + 1)) k ↔ HasHarmlessSet G t k := by
  classical
  have hdeg_le : ∀ S : Finset V, ∀ v : V, degIn G S v ≤ n := fun S v => by
    rw [degIn_eq_card_filter]
    exact ((Finset.card_filter_le S _).trans (Finset.card_le_univ S)).trans hn
  have hlt : ∀ S : Finset V, ∀ v : V,
      degIn G S v < min (t v) (n + 1) ↔ degIn G S v < t v := fun S v => by
    have := hdeg_le S v
    omega
  constructor
  · rintro ⟨S, hS, hcard⟩; exact ⟨S, fun v => (hlt S v).mp (hS v), hcard⟩
  · rintro ⟨S, hS, hcard⟩; exact ⟨S, fun v => (hlt S v).mpr (hS v), hcard⟩

/-- Bounded DP operation count per node of `e` on an `n`-vertex expression (`main.tex:1538,
1563`): `(n + 1) ^ c * (2 * n + 2) ^ c` candidate table size and `((n + 1)^c * (2n + 2)^c)^2`
cost per `union` node. -/
@[expose] def cwDpOpCount (c : ℕ) : CwExpr c → ℕ → ℕ
  | .empty, _ => 1
  | .vertex _, _ => 2
  | .union e₁ e₂, n => cwDpOpCount c e₁ n + cwDpOpCount c e₂ n + ((n + 1) ^ c * (2 * n + 2) ^ c) ^ 2
  | .join _ _ _ e, n => cwDpOpCount c e n + (n + 1) ^ c * (2 * n + 2) ^ c
  | .relabel _ _ _ e, n => cwDpOpCount c e n + (n + 1) ^ c * (2 * n + 2) ^ c

/-- Operation count bound matching Theorem 6 (`main.tex:1538`): `cwDpOpCount c e n ≤
cwNodeCount e * 2 ^ (2 * c + 1) * (n + 1) ^ (4 * c)`, i.e., `O(n ^ (4 * c))` for `O(n)`-sized
expressions and fixed `c`. -/
theorem cwDpOpCount_le (c : ℕ) (e : CwExpr c) (n : ℕ) :
    cwDpOpCount c e n ≤ cwNodeCount e * 2 ^ (2 * c + 1) * (n + 1) ^ (4 * c) := by
  let B : ℕ := ((n + 1) ^ c * (2 * n + 2) ^ c) ^ 2
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ (n + 1) ^ c := Nat.one_le_pow c (n + 1) (Nat.succ_pos n)
    have h2 : 1 ≤ (2 * n + 2) ^ c := Nat.one_le_pow c (2 * n + 2) (by omega)
    exact Nat.one_le_pow 2 _ (Nat.mul_pos h1 h2)
  have hB_half : (n + 1) ^ c * (2 * n + 2) ^ c ≤ B := Nat.le_self_pow (by omega) _
  have hstep : cwDpOpCount c e n ≤ cwNodeCount e * (2 * B) := by
    induction e with
    | empty => simp only [cwDpOpCount, cwNodeCount, Nat.one_mul]; omega
    | vertex _ => simp only [cwDpOpCount, cwNodeCount, Nat.one_mul]; omega
    | union e₁ e₂ ih₁ ih₂ =>
      simp only [cwDpOpCount, cwNodeCount]
      calc cwDpOpCount c e₁ n + cwDpOpCount c e₂ n + B
          ≤ cwNodeCount e₁ * (2 * B) + cwNodeCount e₂ * (2 * B) + 2 * B := by omega
        _ = (1 + cwNodeCount e₁ + cwNodeCount e₂) * (2 * B) := by ring
    | join _ _ _ e ih =>
      simp only [cwDpOpCount, cwNodeCount]
      calc cwDpOpCount c e n + (n + 1) ^ c * (2 * n + 2) ^ c
          ≤ cwNodeCount e * (2 * B) + 2 * B := by omega
        _ = (1 + cwNodeCount e) * (2 * B) := by ring
    | relabel _ _ _ e ih =>
      simp only [cwDpOpCount, cwNodeCount]
      calc cwDpOpCount c e n + (n + 1) ^ c * (2 * n + 2) ^ c
          ≤ cwNodeCount e * (2 * B) + 2 * B := by omega
        _ = (1 + cwNodeCount e) * (2 * B) := by ring
  have hB_le : 2 * B ≤ 2 ^ (2 * c + 1) * (n + 1) ^ (4 * c) := by
    have h2n2 : (2 * n + 2) ^ c = 2 ^ c * (n + 1) ^ c := by
      rw [show 2 * n + 2 = 2 * (n + 1) by ring, Nat.mul_pow]
    dsimp only [B]
    rw [h2n2]
    have hEq : 2 * ((n + 1) ^ c * (2 ^ c * (n + 1) ^ c)) ^ 2 =
        2 ^ (2 * c + 1) * (n + 1) ^ (4 * c) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      rw [show 2 ^ (c * 2) = 2 ^ (2 * c) by rw [mul_comm]]
      calc 2 * ((n + 1) ^ (c * 2) * (2 ^ (2 * c) * (n + 1) ^ (c * 2)))
          = (2 * 2 ^ (2 * c)) * ((n + 1) ^ (c * 2) * (n + 1) ^ (c * 2)) := by ring
        _ = 2 ^ (2 * c + 1) * (n + 1) ^ (4 * c) := by
            rw [← pow_succ', ← pow_add]
            congr 2; ring
    exact hEq.le
  calc cwDpOpCount c e n ≤ cwNodeCount e * (2 * B) := hstep
    _ ≤ cwNodeCount e * (2 ^ (2 * c + 1) * (n + 1) ^ (4 * c)) := Nat.mul_le_mul_left _ hB_le
    _ = cwNodeCount e * 2 ^ (2 * c + 1) * (n + 1) ^ (4 * c) := by ring

end RepairedDP

section EquationLemmas

variable {c : ℕ}

/-- Equation lemma for `cwNodeCount` on `.empty`. -/
theorem cwNodeCount_empty : cwNodeCount (.empty : CwExpr c) = 1 := rfl

/-- Equation lemma for `cwNodeCount` on `.vertex`. -/
theorem cwNodeCount_vertex (l : Fin c) : cwNodeCount (.vertex l) = 1 := rfl

/-- Equation lemma for `cwNodeCount` on `.union`. -/
theorem cwNodeCount_union (e₁ e₂ : CwExpr c) :
    cwNodeCount (.union e₁ e₂) = 1 + cwNodeCount e₁ + cwNodeCount e₂ := rfl

/-- Equation lemma for `cwNodeCount` on `.join`. -/
theorem cwNodeCount_join (s d : Fin c) (h : s ≠ d) (e : CwExpr c) :
    cwNodeCount (.join s d h e) = 1 + cwNodeCount e := rfl

/-- Equation lemma for `cwNodeCount` on `.relabel`. -/
theorem cwNodeCount_relabel (s d : Fin c) (h : s ≠ d) (e : CwExpr c) :
    cwNodeCount (.relabel s d h e) = 1 + cwNodeCount e := rfl

/-- Equation lemma for `cwVertexCount` on `.empty`. -/
theorem cwVertexCount_empty : cwVertexCount (.empty : CwExpr c) = 0 := rfl

/-- Equation lemma for `cwVertexCount` on `.vertex`. -/
theorem cwVertexCount_vertex (l : Fin c) : cwVertexCount (.vertex l) = 1 := rfl

/-- Equation lemma for `cwVertexCount` on `.union`. -/
theorem cwVertexCount_union (e₁ e₂ : CwExpr c) :
    cwVertexCount (.union e₁ e₂) = cwVertexCount e₁ + cwVertexCount e₂ := rfl

/-- Equation lemma for `cwVertexCount` on `.join`. -/
theorem cwVertexCount_join (s d : Fin c) (h : s ≠ d) (e : CwExpr c) :
    cwVertexCount (.join s d h e) = cwVertexCount e := rfl

/-- Equation lemma for `cwVertexCount` on `.relabel`. -/
theorem cwVertexCount_relabel (s d : Fin c) (h : s ≠ d) (e : CwExpr c) :
    cwVertexCount (.relabel s d h e) = cwVertexCount e := rfl

/-- Equation lemma for `CwIrredundant` on `.empty`. -/
theorem cwIrredundant_empty : CwIrredundant (.empty : CwExpr c) = True := rfl

/-- Equation lemma for `CwIrredundant` on `.vertex`. -/
theorem cwIrredundant_vertex (l : Fin c) : CwIrredundant (.vertex l) = True := rfl

/-- Equation lemma for `CwIrredundant` on `.union`. -/
theorem cwIrredundant_union (e₁ e₂ : CwExpr c) :
    CwIrredundant (.union e₁ e₂) = (CwIrredundant e₁ ∧ CwIrredundant e₂) := rfl

/-- Equation lemma for `CwIrredundant` on `.relabel`. -/
theorem cwIrredundant_relabel (s d : Fin c) (h : s ≠ d) (e : CwExpr c) :
    CwIrredundant (.relabel s d h e) = CwIrredundant e := rfl

/-- Equation lemma for `optMin` with `none` on the left. -/
theorem optMin_none_left (y : Option ℤ) : optMin none y = y := by cases y <;> rfl

/-- Equation lemma for `optMin` with `none` on the right. -/
theorem optMin_none_right (x : Option ℤ) : optMin x none = x := by cases x <;> rfl

/-- Equation lemma for `optMin` on two `some` values. -/
theorem optMin_some_some (a b : ℤ) : optMin (some a) (some b) = some (min a b) := rfl

/-- Equation lemma for `optSub` on `none`. -/
theorem optSub_none (k : ℕ) : optSub none k = none := rfl

/-- Equation lemma for `optSub` on `some`. -/
theorem optSub_some (a : ℤ) (k : ℕ) : optSub (some a) k = some (a - (k : ℤ)) := rfl

/-- Equation lemma for `optGeOne` on `none`. -/
theorem optGeOne_none : optGeOne none = True := rfl

/-- Equation lemma for `optGeOne` on `some`. -/
theorem optGeOne_some (a : ℤ) : optGeOne (some a) = (1 ≤ a) := rfl

end EquationLemmas

end Papers.arxiv_2111_06267
