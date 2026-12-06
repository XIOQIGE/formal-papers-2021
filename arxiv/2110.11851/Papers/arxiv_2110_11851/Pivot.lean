module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11851.Defs
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pivot Algorithm Analysis (`arXiv:2110.11851`, Section 2 and Appendix A)

This module formalizes Section 2 and Appendix A of Méot, de Mesmay, Mühlenthaler, and Newman,
*Voting algorithms for unique games on complete graphs* (`arXiv:2110.11851`):

- Consistent / inconsistent cycles and inconsistent triangles, LP relaxation `(P_UG)`
  (`\label{ug}`, `main.tex:980–984`) and dual `(D_UG)` (`\label{ug_dual}`, `main.tex:986–990`).
- **Claim A.1** (`main.tex:992–995`): `trianglePacking_le_primalLP` and
  `trianglePacking_le_optVal`.
- **Claim A.2** (`main.tex:1014–1016`): `satisfiedGraph_no_inconsistent_cycle`.
- **Equation (1)** (`\label{output-alg}`, `main.tex:1023`): `expected_pivot_unsat_eq_sum_triangles`.
- **Claim A.3** (`\label{dual-LB}`, `main.tex:1026–1029`): `pivotDual_feasible`.
- **Theorem 2.1** (`\label{thm:3approx}`, `main.tex:453–456, 1055–1062`):
  `pivot_three_approx_expected` and `pivot_three_approx_derand`.
- **Appendix A.1 Tight example** (`main.tex:1065–1091`): `pivotTightInstance`,
  `optVal_pivotTightInstance`, `unsatCount_pivot_pivotTightInstance`, and
  `pivotTight_ratio_tendsto`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Filter Topology

section PivotLP

/-- The unordered edge set spanned by a finset of vertices `t`. -/
def triangleEdges {V : Type*} [DecidableEq V] (t : Finset V) : Finset (Sym2 V) :=
  t.offDiag.image fun p => s(p.1, p.2)

theorem mem_triangleEdges_iff {V : Type*} [DecidableEq V] {t : Finset V} {u v : V} :
    s(u, v) ∈ triangleEdges t ↔ u ∈ t ∧ v ∈ t ∧ u ≠ v := by
  simp only [triangleEdges, Finset.mem_image, Finset.mem_offDiag, Sym2.eq_iff, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨ha, hb, hab⟩
    · exact ⟨hb, ha, hab.symm⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨u, v, ⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩

theorem triangleEdges_subset_top {V : Type*} [Fintype V] [DecidableEq V] (t : Finset V) :
    triangleEdges t ⊆ (⊤ : SimpleGraph V).edgeFinset := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_triangleEdges_iff] at he
    simp [he.2.2]

namespace LinearEqInstance

variable {V : Type*} {q : ℕ}

/-- Every edge incident to the pivot `p` is satisfied by `pivotAssign p 0`. -/
theorem pivot_satisfies_incident (I : LinearEqInstance V (⊤ : SimpleGraph V) q) (p v : V) :
    I.toUG.SatisfiesSym2 (I.toUG.pivotAssign p 0) s(p, v) := by
  simp [UniqueGamesInstance.pivotAssign_linearEq_zero, I.c_skew p v]

variable [DecidableEq V]

/-- A 3-element vertex subset `t` is an inconsistent triangle if the three constraints on `t`
are not jointly satisfiable. -/
def IsInconsistentTriangle (I : LinearEqInstance V (⊤ : SimpleGraph V) q) (t : Finset V) : Prop :=
  t.card = 3 ∧ ¬ I.toUG.IsSatisfiableOn (triangleEdges t)

/-- Characterization of inconsistent triangles `{a, b, c}` via nonzero cycle sum
`c a b + c b c + c c a ≠ 0`. -/
theorem not_satisfiableOn_triple_iff (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ I.toUG.IsSatisfiableOn (triangleEdges ({a, b, c} : Finset V)) ↔
      I.c a b + I.c b c + I.c c a ≠ 0 := by
  rw [UniqueGamesInstance.isSatisfiableOn_iff]
  have hmem : ∀ u v : V, s(u, v) ∈ triangleEdges ({a, b, c} : Finset V) ↔
      u ∈ ({a, b, c} : Finset V) ∧ v ∈ ({a, b, c} : Finset V) ∧ u ≠ v :=
    fun u v => mem_triangleEdges_iff
  constructor
  · intro hns hsum
    apply hns
    let x : V → ZMod q := fun v => if v = a then 0 else if v = b then I.c b a else I.c c a
    have hxa : x a = 0 := by simp [x]
    have hxb : x b = I.c b a := by simp [x, hab.symm]
    have hxc : x c = I.c c a := by simp [x, hac.symm, hbc.symm]
    have hba : I.c b a = -I.c a b := I.c_skew a b
    have hcb : I.c c b = -I.c b c := I.c_skew b c
    have hac_eq : I.c a c = -I.c c a := I.c_skew c a
    refine ⟨x, fun e he => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [hmem] at he
      obtain ⟨hu, hv, huv⟩ := he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      simp only [UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply]
      rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
      · exact (huv (hu.trans hv.symm)).elim
      · rw [hu, hv, hxa, hxb, hba]; ring
      · rw [hu, hv, hxa, hxc, hac_eq]; ring
      · rw [hu, hv, hxa, hxb]; ring
      · exact (huv (hu.trans hv.symm)).elim
      · rw [hu, hv, hxb, hxc, hba]; linear_combination hsum
      · rw [hu, hv, hxa, hxc]; ring
      · rw [hu, hv, hxb, hxc, hba, hcb]; linear_combination -hsum
      · exact (huv (hu.trans hv.symm)).elim
  · rintro hne ⟨x, hx⟩
    apply hne
    have h1 := hx s(a, b) (by rw [hmem]; exact ⟨by simp, by simp, hab⟩)
    have h2 := hx s(b, c) (by rw [hmem]; exact ⟨by simp, by simp, hbc⟩)
    have h3 := hx s(c, a) (by rw [hmem]; exact ⟨by simp, by simp, hac.symm⟩)
    simp only [UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply] at h1 h2 h3
    linear_combination h1 + h2 + h3

/-- For any distinct `a, b, c`, edge `s(b, c)` is unsatisfied by `pivotAssign a 0` iff
`{a, b, c}` is an inconsistent triangle. -/
theorem pivot_unsat_iff_inconsistent_triple (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ I.toUG.SatisfiesSym2 (I.toUG.pivotAssign a 0) s(b, c) ↔
      I.IsInconsistentTriangle {a, b, c} := by
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  rw [IsInconsistentTriangle, and_iff_right hcard, not_satisfiableOn_triple_iff I hab hac hbc]
  simp only [UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply,
    UniqueGamesInstance.pivotAssign_linearEq_zero]
  have hba : I.c b a = -I.c a b := I.c_skew a b
  rw [hba]
  constructor <;> intro h hbad <;> apply h
  · linear_combination hbad
  · linear_combination hbad

/-- An inconsistent cycle in `G = K_V` is the edge set `C` of a cycle walk whose constraints
are unsatisfiable (`main.tex:974–976`). -/
def IsInconsistentCycle (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    (C : Finset (Sym2 V)) : Prop :=
  ∃ (u : V) (w : (⊤ : SimpleGraph V).Walk u u),
    w.IsCycle ∧ w.edges.toFinset = C ∧ ¬ I.toUG.IsSatisfiableOn C

/-- Every inconsistent triangle `{a, b, c}` spans an inconsistent cycle. -/
theorem isInconsistentCycle_of_triangle (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    {t : Finset V} (ht : I.IsInconsistentTriangle t) :
    I.IsInconsistentCycle (triangleEdges t) := by
  obtain ⟨hcard, hns⟩ := ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
  let w : (⊤ : SimpleGraph V).Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hac.symm Walk.nil))
  have hwcyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, ?_, ?_⟩
    · simp [w, Walk.isTrail_def, hab, hac, hbc, hab.symm, hac.symm]
    · simp [w]
    · simp [w, hbc, hab.symm, hac.symm]
  have hedges : w.edges.toFinset = triangleEdges ({a, b, c} : Finset V) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_triangleEdges_iff]
      simp only [w, Walk.edges_cons, Walk.edges_nil, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, Sym2.eq_iff]
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
          simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
      · rintro ⟨hu, hv, huv⟩
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          simp [huv] at *
  exact ⟨a, w, hwcyc, hedges, hns⟩

variable [Fintype V]

/-- **Claim A.2** (`main.tex:1014–1016`): for any assignment `x` (in particular, the output of
the Pivot Algorithm), the remaining graph `G' = (V, E \ F)` of satisfied edges contains no
inconsistent cycle. -/
theorem satisfiedGraph_no_inconsistent_cycle (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    (x : V → ZMod q) (C : Finset (Sym2 V)) (hC : C ⊆ I.toUG.satEdges x) :
    ¬ I.IsInconsistentCycle C := by
  rintro ⟨_, _, _, _, hns⟩
  exact hns ((UniqueGamesInstance.isSatisfiableOn_iff _ _).mpr
    ⟨x, fun e he => (I.toUG.mem_satEdges x e |>.mp (hC he)).2⟩)

/-- Primal LP relaxation `(P_UG)` (`\label{ug}`, `main.tex:980–984`): `x_e ≥ 0` and
`∑_{e ∈ C} x_e ≥ 1` for every inconsistent cycle `C`. -/
def PrimalLPFeasible (I : LinearEqInstance V (⊤ : SimpleGraph V) q) (x : Sym2 V → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ C : Finset (Sym2 V), I.IsInconsistentCycle C → 1 ≤ ∑ e ∈ C, x e

/-- Every integral assignment `z` induces a primal LP feasible indicator vector of objective
value `I.toUG.unsatCount z`. -/
theorem primalLPFeasible_of_assign (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    (z : V → ZMod q) :
    I.PrimalLPFeasible (fun e => if e ∈ I.toUG.unsatEdges z then 1 else 0) := by
  refine ⟨fun e => by dsimp only; split_ifs <;> norm_num, fun C hC => ?_⟩
  by_contra hlt
  push Not at hlt
  have hsub : C ⊆ I.toUG.satEdges z := by
    intro e he
    have heE : e ∈ (⊤ : SimpleGraph V).edgeFinset := by
      obtain ⟨u, w, _, rfl, _⟩ := hC
      rw [List.mem_toFinset] at he
      exact mem_edgeFinset.mpr (w.edges_subset_edgeSet he)
    by_cases hsat : I.toUG.SatisfiesSym2 z e
    · exact (I.toUG.mem_satEdges z e).mpr ⟨heE, hsat⟩
    · have hun : e ∈ I.toUG.unsatEdges z := (I.toUG.mem_unsatEdges z e).mpr ⟨heE, hsat⟩
      let f : Sym2 V → ℝ := fun e' => if e' ∈ I.toUG.unsatEdges z then 1 else 0
      have h1 : (1 : ℝ) ≤ ∑ e' ∈ C, f e' := by
        calc (1 : ℝ) = f e := by simp only [f, hun, ↓reduceIte]
          _ ≤ ∑ e' ∈ C, f e' := Finset.single_le_sum (fun e' _ => by
              dsimp only [f]; split_ifs <;> norm_num) he
      linarith
  exact satisfiedGraph_no_inconsistent_cycle I z C hsub hC

/-- Finset of all inconsistent triangles in `K_V`. -/
noncomputable def inconsistentTriangles (I : LinearEqInstance V (⊤ : SimpleGraph V) q) :
    Finset (Finset V) := by
  classical
  exact (Finset.univ.powersetCard 3).filter fun t => ¬ I.toUG.IsSatisfiableOn (triangleEdges t)

theorem mem_inconsistentTriangles_iff (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    {t : Finset V} :
    t ∈ I.inconsistentTriangles ↔ I.IsInconsistentTriangle t := by
  classical
  simp [inconsistentTriangles, IsInconsistentTriangle, Finset.mem_powersetCard]

/-- A fractional packing of inconsistent triangles (`main.tex:992–995`, `(D_UG)` restricted
to triangles): `y_t ≥ 0` supported on `inconsistentTriangles I` with `∑_{t ∋ e} y_t ≤ 1` for
every edge `e`. -/
def TrianglePacking (I : LinearEqInstance V (⊤ : SimpleGraph V) q) (y : Finset V → ℝ) : Prop :=
  (∀ t, 0 ≤ y t) ∧
  (∀ t, t ∉ I.inconsistentTriangles → y t = 0) ∧
  ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset,
    ∑ t ∈ I.inconsistentTriangles.filter (fun t => e ∈ triangleEdges t), y t ≤ 1

/-- **Claim A.1** (`main.tex:992–995`): any fractional packing of inconsistent triangles is a
lower bound on every primal feasible solution of `(P_UG)`. -/
theorem trianglePacking_le_primalLP (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    {x : Sym2 V → ℝ} (hx : I.PrimalLPFeasible x)
    {y : Finset V → ℝ} (hy : I.TrianglePacking y) :
    ∑ t ∈ I.inconsistentTriangles, y t ≤ ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, x e := by
  calc ∑ t ∈ I.inconsistentTriangles, y t
      ≤ ∑ t ∈ I.inconsistentTriangles, y t * ∑ e ∈ triangleEdges t, x e := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hcyc : I.IsInconsistentCycle (triangleEdges t) :=
          I.isInconsistentCycle_of_triangle ((I.mem_inconsistentTriangles_iff).mp ht)
        have hge : 1 ≤ ∑ e ∈ triangleEdges t, x e := hx.2 _ hcyc
        nlinarith [hy.1 t]
    _ = ∑ t ∈ I.inconsistentTriangles, ∑ e ∈ triangleEdges t, y t * x e := by
        refine Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
    _ = ∑ t ∈ I.inconsistentTriangles,
          ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, if e ∈ triangleEdges t then y t * x e else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (triangleEdges_subset_top t)]
    _ = ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
          ∑ t ∈ I.inconsistentTriangles, if e ∈ triangleEdges t then y t * x e else 0 :=
        Finset.sum_comm
    _ = ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
          (∑ t ∈ I.inconsistentTriangles.filter (fun t => e ∈ triangleEdges t), y t) * x e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, 1 * x e := by
        refine Finset.sum_le_sum fun e he => ?_
        exact mul_le_mul_of_nonneg_right (hy.2.2 e he) (hx.1 e)
    _ = ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, x e := by
        simp

/-- Corollary of Claim A.1: any fractional packing of inconsistent triangles is a lower bound
on `OPT_val`. -/
theorem trianglePacking_le_optVal (I : LinearEqInstance V (⊤ : SimpleGraph V) q)
    {y : Finset V → ℝ} (hy : I.TrianglePacking y) :
    ∑ t ∈ I.inconsistentTriangles, y t ≤ (I.toUG.optVal : ℝ) := by
  obtain ⟨z, hz⟩ := I.toUG.exists_optimal
  have hlp := I.trianglePacking_le_primalLP (I.primalLPFeasible_of_assign z) hy
  have hsum : ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      (if e ∈ I.toUG.unsatEdges z then (1 : ℝ) else 0) = (I.toUG.unsatCount z : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (I.toUG.unsatEdges_subset z),
      Finset.sum_const, nsmul_eq_mul, mul_one, UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
  rw [hsum, hz] at hlp
  exact hlp

/-- For a fixed pivot `p`, the number of edges left unsatisfied by `pivotAssign p 0` equals
the number of inconsistent triangles containing `p`. -/
theorem pivot_unsatCount_eq_card_triangles_containing
    (I : LinearEqInstance V (⊤ : SimpleGraph V) q) (p : V) :
    I.toUG.unsatCount (I.toUG.pivotAssign p 0) =
      (I.inconsistentTriangles.filter (fun t => p ∈ t)).card := by
  rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
  refine Finset.card_bij (fun e _ => Sym2.lift ⟨fun u v => ({p, u, v} : Finset V),
      fun u v => by ext x; simp [or_comm]⟩ e) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [UniqueGamesInstance.mem_unsatEdges, mem_edgeFinset] at he
      have huv : u ≠ v := he.1
      have hpu : p ≠ u := by
        rintro rfl
        exact he.2 (I.pivot_satisfies_incident p v)
      have hpv : p ≠ v := by
        rintro rfl
        have hsym := I.pivot_satisfies_incident p u
        rw [Sym2.eq_swap] at hsym
        exact he.2 hsym
      rw [Finset.mem_filter, I.mem_inconsistentTriangles_iff]
      refine ⟨(I.pivot_unsat_iff_inconsistent_triple hpu hpv huv).mp he.2, by simp⟩
  · intro e₁ he₁ e₂ he₂ heq
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rw [UniqueGamesInstance.mem_unsatEdges, mem_edgeFinset] at he₁ he₂
        have hp1 : p ≠ u₁ ∧ p ≠ v₁ := by
          refine ⟨?_, ?_⟩
          · rintro rfl; exact he₁.2 (I.pivot_satisfies_incident p v₁)
          · rintro rfl
            have hsym := I.pivot_satisfies_incident p u₁
            rw [Sym2.eq_swap] at hsym
            exact he₁.2 hsym
        have hp2 : p ≠ u₂ ∧ p ≠ v₂ := by
          refine ⟨?_, ?_⟩
          · rintro rfl; exact he₂.2 (I.pivot_satisfies_incident p v₂)
          · rintro rfl
            have hsym := I.pivot_satisfies_incident p u₂
            rw [Sym2.eq_swap] at hsym
            exact he₂.2 hsym
        have hpair : ({u₁, v₁} : Finset V) = {u₂, v₂} := by
          have hp_not1 : p ∉ ({u₁, v₁} : Finset V) := by simp [hp1.1, hp1.2]
          have hp_not2 : p ∉ ({u₂, v₂} : Finset V) := by simp [hp2.1, hp2.2]
          have := congrArg (fun s : Finset V => s.erase p) heq
          simpa [Finset.erase_insert hp_not1, Finset.erase_insert hp_not2] using this
        have h1 : u₁ ∈ ({u₂, v₂} : Finset V) := hpair ▸ by simp
        have h2 : v₁ ∈ ({u₂, v₂} : Finset V) := hpair ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact (he₁.1 rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (he₁.1 rfl).elim
  · intro t ht
    rw [Finset.mem_filter, I.mem_inconsistentTriangles_iff] at ht
    obtain ⟨⟨hcard, hns⟩, hpt⟩ := ht
    have hcard_erase : (t.erase p).card = 2 := by
      rw [Finset.card_erase_of_mem hpt, hcard]
    obtain ⟨u, v, huv, hpair⟩ := Finset.card_eq_two.mp hcard_erase
    have hu_mem : u ∈ t.erase p := by rw [hpair]; simp
    have hv_mem : v ∈ t.erase p := by rw [hpair]; simp
    have hpu : p ≠ u := (Finset.mem_erase.mp hu_mem).1.symm
    have hpv : p ≠ v := (Finset.mem_erase.mp hv_mem).1.symm
    have hteq : t = {p, u, v} := by
      rw [← Finset.insert_erase hpt, hpair]
    refine ⟨s(u, v), ?_, ?_⟩
    · rw [UniqueGamesInstance.mem_unsatEdges, mem_edgeFinset]
      refine ⟨huv, (I.pivot_unsat_iff_inconsistent_triple hpu hpv huv).mpr ?_⟩
      rw [← hteq]
      exact ⟨hcard, hns⟩
    · exact hteq.symm

/-- **Equation (1)** (`\label{output-alg}`, `main.tex:1023`): the expected number of deleted edges
under a uniformly random pivot `p ∈ V` equals `∑_{t ∈ T} p_t`, where `p_t = 3 / |V|`. -/
theorem expected_pivot_unsat_eq_sum_triangles [Nonempty V]
    (I : LinearEqInstance V (⊤ : SimpleGraph V) q) :
    (∑ p : V, (I.toUG.unsatCount (I.toUG.pivotAssign p 0) : ℝ)) / (Fintype.card V : ℝ) =
      ∑ _t ∈ I.inconsistentTriangles, (3 : ℝ) / (Fintype.card V : ℝ) := by
  have hsum_nat : ∑ p : V, I.toUG.unsatCount (I.toUG.pivotAssign p 0) =
      3 * I.inconsistentTriangles.card := by
    simp_rw [I.pivot_unsatCount_eq_card_triangles_containing]
    calc ∑ p : V, (I.inconsistentTriangles.filter (fun t => p ∈ t)).card
        = ∑ p : V, ∑ t ∈ I.inconsistentTriangles, if p ∈ t then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
      _ = ∑ t ∈ I.inconsistentTriangles, ∑ p : V, if p ∈ t then 1 else 0 := Finset.sum_comm
      _ = ∑ t ∈ I.inconsistentTriangles, t.card := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ _t ∈ I.inconsistentTriangles, 3 := by
          refine Finset.sum_congr rfl fun t ht => ((I.mem_inconsistentTriangles_iff).mp ht).1
      _ = 3 * I.inconsistentTriangles.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, hsum_nat]
  push_cast
  field_simp

/-- **Claim A.3** (`\label{dual-LB}`, `main.tex:1026–1029`): setting `y'_t = p_t / 3 = 1 / n` for
each inconsistent triangle `t` yields a dual-feasible triangle packing. -/
theorem pivotDual_feasible [Nonempty V] (I : LinearEqInstance V (⊤ : SimpleGraph V) q) :
    I.TrianglePacking (fun t => if t ∈ I.inconsistentTriangles then
      (1 : ℝ) / (Fintype.card V : ℝ) else 0) := by
  refine ⟨fun t => by dsimp only; split_ifs <;> positivity, fun t ht => by simp [ht],
    fun e he => ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hsub : I.inconsistentTriangles.filter (fun t => s(u, v) ∈ triangleEdges t) ⊆
        Finset.univ.image (fun w : V => ({w, u, v} : Finset V)) := by
      intro t ht
      rw [Finset.mem_filter, I.mem_inconsistentTriangles_iff, mem_triangleEdges_iff] at ht
      obtain ⟨⟨hcard, _⟩, hu, hv, huv⟩ := ht
      have hcard' : ((t.erase u).erase v).card = 1 := by
        have hvu : v ∈ t.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
        rw [Finset.card_erase_of_mem hvu, Finset.card_erase_of_mem hu, hcard]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard'
      rw [Finset.mem_image]
      refine ⟨w, Finset.mem_univ w, ?_⟩
      have hwm : w ∈ (t.erase u).erase v := hw.symm ▸ Finset.mem_singleton_self w
      have hwt : w ∈ t := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwm)
      ext x
      constructor
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · intro hx
        by_cases hxu : x = u
        · simp [hxu]
        · by_cases hxv : x = v
          · simp [hxv]
          · have : x ∈ (t.erase u).erase v := by simp [hx, hxu, hxv]
            rw [hw, Finset.mem_singleton] at this
            simp [this]
    have hcard_le : (I.inconsistentTriangles.filter (fun t => s(u, v) ∈ triangleEdges t)).card ≤
        Fintype.card V :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hsum_eq : ∑ t ∈ I.inconsistentTriangles.filter (fun t => s(u, v) ∈ triangleEdges t),
        (if t ∈ I.inconsistentTriangles then (1 : ℝ) / (Fintype.card V : ℝ) else 0) =
        ((I.inconsistentTriangles.filter (fun t => s(u, v) ∈ triangleEdges t)).card : ℝ) /
          (Fintype.card V : ℝ) := by
      calc ∑ t ∈ I.inconsistentTriangles.filter (fun t => s(u, v) ∈ triangleEdges t),
            (if t ∈ I.inconsistentTriangles then (1 : ℝ) / (Fintype.card V : ℝ) else 0)
          = ∑ _t ∈ I.inconsistentTriangles.filter (fun t => s(u, v) ∈ triangleEdges t),
              (1 : ℝ) / (Fintype.card V : ℝ) :=
            Finset.sum_congr rfl fun t ht => by
              simp only [(Finset.mem_filter.mp ht).1, ↓reduceIte]
        _ = ((I.inconsistentTriangles.filter (fun t => s(u, v) ∈ triangleEdges t)).card : ℝ) /
              (Fintype.card V : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum_eq, div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    exact_mod_cast hcard_le

/-- **Theorem 2.1 (Expected value, LP-relative)** (`\label{thm:3approx}`, `main.tex:453–456`):
the expected number of unsatisfied edges produced by the Pivot Algorithm is at most `3` times
every primal LP feasible value, and hence at most `3 * OPT_val`. -/
theorem pivot_three_approx_expected_lp [Nonempty V]
    (I : LinearEqInstance V (⊤ : SimpleGraph V) q) {x : Sym2 V → ℝ} (hx : I.PrimalLPFeasible x) :
    (∑ p : V, (I.toUG.unsatCount (I.toUG.pivotAssign p 0) : ℝ)) / (Fintype.card V : ℝ) ≤
      3 * ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, x e := by
  have hdual := I.trianglePacking_le_primalLP hx I.pivotDual_feasible
  have hsum : ∑ t ∈ I.inconsistentTriangles,
      (if t ∈ I.inconsistentTriangles then (1 : ℝ) / (Fintype.card V : ℝ) else 0) =
      ∑ _t ∈ I.inconsistentTriangles, (1 : ℝ) / (Fintype.card V : ℝ) :=
    Finset.sum_congr rfl fun t ht => by simp only [ht, ↓reduceIte]
  rw [hsum] at hdual
  rw [I.expected_pivot_unsat_eq_sum_triangles]
  have h3 : ∑ _t ∈ I.inconsistentTriangles, (3 : ℝ) / (Fintype.card V : ℝ) =
      3 * ∑ _t ∈ I.inconsistentTriangles, (1 : ℝ) / (Fintype.card V : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- **Theorem 2.1 (Randomized 3-approximation)** (`\label{thm:3approx}`, `main.tex:453–456`):
the expected number of unsatisfied edges of the Pivot Algorithm is at most `3 * OPT_val`. -/
theorem pivot_three_approx_expected [Nonempty V]
    (I : LinearEqInstance V (⊤ : SimpleGraph V) q) :
    (∑ p : V, (I.toUG.unsatCount (I.toUG.pivotAssign p 0) : ℝ)) / (Fintype.card V : ℝ) ≤
      3 * (I.toUG.optVal : ℝ) := by
  obtain ⟨z, hz⟩ := I.toUG.exists_optimal
  have h := I.pivot_three_approx_expected_lp (I.primalLPFeasible_of_assign z)
  have hsum : ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset,
      (if e ∈ I.toUG.unsatEdges z then (1 : ℝ) else 0) = (I.toUG.unsatCount z : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (I.toUG.unsatEdges_subset z),
      Finset.sum_const, nsmul_eq_mul, mul_one, UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
  rw [hsum, hz] at h
  exact h

/-- **Theorem 2.1 (Derandomized 3-approximation)** (`main.tex:1055–1062`): trying all `n`
pivots yields an assignment with at most `3 * OPT_val` unsatisfied edges. -/
theorem pivot_three_approx_derand [Nonempty V]
    (I : LinearEqInstance V (⊤ : SimpleGraph V) q) :
    ∃ p : V, I.toUG.unsatCount (I.toUG.pivotAssign p 0) ≤ 3 * I.toUG.optVal := by
  by_contra h
  push Not at h
  have hlt : ∑ _p : V, (3 * (I.toUG.optVal : ℝ)) <
      ∑ p : V, (I.toUG.unsatCount (I.toUG.pivotAssign p 0) : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => ?_
    exact_mod_cast h p
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  have hexp := I.pivot_three_approx_expected
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hexp
  linarith

end LinearEqInstance

end PivotLP

/-! ### Tight Example for the Pivot Algorithm (Appendix A.1, `main.tex:1065–1091`) -/

section TightExample

/-- Adjacency predicate of the Hamilton cycle on `Fin n` (`n ≥ 3`): `i` and `j` are consecutive
modulo `n`. -/
def isCycleEdge (n : ℕ) (i j : Fin n) : Prop :=
  (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val

theorem isCycleEdge_iff (n : ℕ) (i j : Fin n) :
    isCycleEdge n i j ↔ (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val := by
  rfl

instance instDecidableIsCycleEdge (n : ℕ) (i j : Fin n) : Decidable (isCycleEdge n i j) :=
  decidable_of_iff ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val) (isCycleEdge_iff n i j).symm

/-- **Tight example instance** (`main.tex:1067–1073`): on `K_n` with `q = 2`, edges of the
Hamilton cycle carry constraint `x_u - x_v ≡ 1 (mod 2)` and all non-cycle edges carry
`x_u - x_v ≡ 0 (mod 2)`. -/
def pivotTightInstance (n : ℕ) : LinearEqInstance (Fin n) (⊤ : SimpleGraph (Fin n)) 2 where
  c i j := if i = j then 0 else if isCycleEdge n i j then 1 else 0
  c_skew i j := by
    have hneg : ∀ x : ZMod 2, -x = x := by decide
    rw [hneg]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      have hsym : isCycleEdge n j i ↔ isCycleEdge n i j := by
        simp only [isCycleEdge_iff, or_comm]
      simp [hij, hji, hsym]
  c_diag i := by simp

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private theorem card_cycle_neighbors {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n => isCycleEdge n i j).card = 2 := by
  let nxt : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let prv : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hne : nxt ≠ prv := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [nxt, prv] at hval
    have hi := i.isLt
    by_cases h1 : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt h1] at hval
      by_cases h0 : i.val = 0
      · rw [h0] at hval
        rw [show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · rw [show i.val + n - 1 = (i.val - 1) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
        omega
    · have hi' : i.val = n - 1 := by omega
      rw [hi', show n - 1 + 1 = n by omega, Nat.mod_self,
        show n - 1 + n - 1 = (n - 2) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hval
      omega
  have hset : Finset.univ.filter (fun j : Fin n => isCycleEdge n i j) = {nxt, prv} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, isCycleEdge_iff]
    simp only [Finset.mem_univ, true_and]
    have hi := i.isLt
    have hj := j.isLt
    constructor
    · rintro (h | h)
      · left; exact Fin.ext h.symm
      · right
        apply Fin.ext
        dsimp only [prv]
        by_cases hj1 : j.val + 1 < n
        · rw [Nat.mod_eq_of_lt hj1] at h
          rw [← h, show j.val + 1 + n - 1 = j.val + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj]
        · have hj' : j.val = n - 1 := by omega
          rw [hj', show n - 1 + 1 = n by omega, Nat.mod_self] at h
          rw [← h, hj', show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rintro (rfl | rfl)
      · left; rfl
      · right
        have hprv : prv.val = if i.val = 0 then n - 1 else i.val - 1 := by
          dsimp only [prv]
          split_ifs with h0
          · rw [h0, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        rw [hprv]
        split_ifs with h0
        · rw [h0, show n - 1 + 1 = n by omega, Nat.mod_self]
        · rw [show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  rw [hset, Finset.card_pair hne]

private theorem not_isCycleEdge_self {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ¬ isCycleEdge n i i := by
  rw [isCycleEdge_iff]
  intro h
  have hi := i.isLt
  rcases h with h | h <;>
    (by_cases h1 : i.val + 1 < n
     · rw [Nat.mod_eq_of_lt h1] at h; omega
     · have : i.val = n - 1 := by omega
       rw [this, show n - 1 + 1 = n by omega, Nat.mod_self] at h; omega)

private theorem card_all_cycle_pairs {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter fun p : Fin n × Fin n => isCycleEdge n p.1 p.2).card = 2 * n := by
  have hbij : (Finset.univ.filter fun p : Fin n × Fin n => isCycleEdge n p.1 p.2).card =
      (Finset.univ.sigma fun i : Fin n =>
        Finset.univ.filter fun j : Fin n => isCycleEdge n i j).card := by
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, hp]
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h; rfl
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
      exact ⟨(i, j), by simp [hp], rfl⟩
  rw [hbij, Finset.card_sigma]
  simp [card_cycle_neighbors hn]
  ring

private theorem unsatCount_pivotTight_eq {n : ℕ} (_hn : 3 ≤ n) (x : Fin n → ZMod 2) :
    2 * (pivotTightInstance n).toUG.unsatCount x =
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧
        ((isCycleEdge n p.1 p.2 ∧ x p.1 = x p.2) ∨
          (¬ isCycleEdge n p.1 p.2 ∧ x p.1 ≠ x p.2))).card := by
  rw [← (pivotTightInstance n).toUG.sum_unsatDeg x]
  simp_rw [UniqueGamesInstance.unsatDeg_eq_card]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun a _ => (a.1, a.2)) ?_ ?_ ?_
  · intro ⟨i, j⟩ hij
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj] at hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hij.1, ?_⟩
    have hns := hij.2
    simp only [UniqueGamesInstance.satisfiesEdge_iff, LinearEqInstance.toUG_π_apply,
      pivotTightInstance, hij.1, ↓reduceIte] at hns
    rcases zmod2_eq_zero_or_one (x i) with hi | hi <;>
      rcases zmod2_eq_zero_or_one (x j) with hj | hj <;>
      by_cases hc : isCycleEdge n i j <;> simp [hi, hj, hc] at hns ⊢
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    cases heq; rfl
  · intro ⟨i, j⟩ hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    refine ⟨⟨i, j⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, UniqueGamesInstance.satisfiesEdge_iff,
      LinearEqInstance.toUG_π_apply, pivotTightInstance, hij.1, ↓reduceIte]
    refine ⟨hij.1, ?_⟩
    rcases zmod2_eq_zero_or_one (x i) with hi | hi <;>
      rcases zmod2_eq_zero_or_one (x j) with hj | hj <;>
      rcases hij.2 with ⟨hc, heq⟩ | ⟨hnc, hne⟩
    all_goals simp_all

/-- **Tight example optimal value** (`main.tex:1074–1076`): for `n ≥ 7`, the optimal value of
`pivotTightInstance n` is `n` (achieved by the constant labeling). -/
theorem optVal_pivotTightInstance {n : ℕ} (hn : 7 ≤ n) :
    (pivotTightInstance n).toUG.optVal = n := by
  have hn3 : 3 ≤ n := by omega
  have hzero : (pivotTightInstance n).toUG.unsatCount (fun _ => 0) = n := by
    have h2 := unsatCount_pivotTight_eq hn3 (fun _ => 0)
    have hfilt : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧
        ((isCycleEdge n p.1 p.2 ∧ (0 : ZMod 2) = 0) ∨
          (¬ isCycleEdge n p.1 p.2 ∧ (0 : ZMod 2) ≠ 0))) =
        (Finset.univ.filter fun p : Fin n × Fin n => isCycleEdge n p.1 p.2) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_true_eq_false,
        and_false, or_false, and_true]
      exact ⟨fun h => h.2, fun h => ⟨fun heq => not_isCycleEdge_self hn3 i (heq ▸ h), h⟩⟩
    rw [hfilt, card_all_cycle_pairs hn3] at h2
    omega
  refine le_antisymm ((pivotTightInstance n).toUG.optVal_le (fun _ => 0) |>.trans_eq hzero) ?_
  rw [(pivotTightInstance n).toUG.le_optVal_iff]
  intro x
  let S : Finset (Fin n) := Finset.univ.filter fun i => x i = 1
  let k := S.card
  let crossCyc : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => isCycleEdge n p.1 p.2 ∧ x p.1 ≠ x p.2
  let sameCyc : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => isCycleEdge n p.1 p.2 ∧ x p.1 = x p.2
  let crossAll : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => x p.1 ≠ x p.2
  have hcyc_tot : crossCyc.card + sameCyc.card = 2 * n := by
    have hdisj : Disjoint crossCyc sameCyc := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact h1.2 h2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hu : crossCyc ∪ sameCyc =
        Finset.univ.filter (fun p : Fin n × Fin n => isCycleEdge n p.1 p.2) := by
      ext ⟨i, j⟩
      simp only [crossCyc, sameCyc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : x i = x j <;> simp [h]
    rw [hu, card_all_cycle_pairs hn3]
  have hcross_card : crossAll.card = 2 * k * (n - k) := by
    have hsplit : crossAll = (S ×ˢ Sᶜ) ∪ (Sᶜ ×ˢ S) := by
      ext ⟨i, j⟩
      simp only [crossAll, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, Finset.mem_compl]
      rcases zmod2_eq_zero_or_one (x i) with hi | hi <;>
        rcases zmod2_eq_zero_or_one (x j) with hj | hj <;> simp [hi, hj]
    have hdisj : Disjoint (S ×ˢ Sᶜ) (Sᶜ ×ˢ S) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      rw [Finset.mem_product] at h1 h2
      exact (Finset.mem_compl.mp h2.1) h1.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      Finset.card_compl, Fintype.card_fin]
    change k * (n - k) + (n - k) * k = 2 * k * (n - k)
    ring
  have hsub_cross : crossCyc ⊆ crossAll := by
    intro p hp
    simp only [crossCyc, crossAll, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.2
  have hunsat : 2 * (pivotTightInstance n).toUG.unsatCount x =
      sameCyc.card + (crossAll.card - crossCyc.card) := by
    rw [unsatCount_pivotTight_eq hn3 x, ← Finset.card_sdiff_of_subset hsub_cross]
    have hdisj : Disjoint sameCyc (crossAll \ crossCyc) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rw [Finset.mem_sdiff] at h2
      simp only [sameCyc, crossAll, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.1 h1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff,
      sameCyc, crossAll, crossCyc]
    constructor
    · rintro ⟨hij, ⟨hc, heq⟩ | ⟨hnc, hne⟩⟩
      · exact Or.inl ⟨hc, heq⟩
      · exact Or.inr ⟨hne, fun h => hnc h.1⟩
    · rintro (⟨hc, heq⟩ | ⟨hne, hnc⟩)
      · exact ⟨fun h => not_isCycleEdge_self hn3 i (h ▸ hc), Or.inl ⟨hc, heq⟩⟩
      · exact ⟨fun h => hne (by rw [h]), Or.inr ⟨fun hc => hnc ⟨hc, hne⟩, hne⟩⟩
  have hbound_side : ∀ A : Finset (Fin n),
      (Finset.univ.filter fun p : Fin n × Fin n =>
        isCycleEdge n p.1 p.2 ∧ (p.1 ∈ A ∨ p.2 ∈ A)).card ≤ 4 * A.card := by
    intro A
    let L := Finset.univ.filter fun p : Fin n × Fin n => isCycleEdge n p.1 p.2 ∧ p.1 ∈ A
    let R := Finset.univ.filter fun p : Fin n × Fin n => isCycleEdge n p.1 p.2 ∧ p.2 ∈ A
    have hsub : (Finset.univ.filter fun p : Fin n × Fin n =>
        isCycleEdge n p.1 p.2 ∧ (p.1 ∈ A ∨ p.2 ∈ A)) ⊆ L ∪ R := by
      intro p hp
      simp only [Finset.mem_union, L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      tauto
    have hL : L.card = 2 * A.card := by
      have hbij : L.card = (A.sigma fun i =>
          Finset.univ.filter fun j : Fin n => isCycleEdge n i j).card := by
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro ⟨i, j⟩ hp; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hp.1, hp.2]
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
        · intro ⟨i, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and] at hp
          exact ⟨(i, j), by simp [L, hp.1, hp.2], rfl⟩
      rw [hbij, Finset.card_sigma]
      simp [card_cycle_neighbors hn3]; ring
    have hR : R.card = 2 * A.card := by
      have hbij : R.card = (A.sigma fun j =>
          Finset.univ.filter fun i : Fin n => isCycleEdge n j i).card := by
        refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
        · intro ⟨i, j⟩ hp; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hp.2, (isCycleEdge_iff n j i).mpr (Or.symm ((isCycleEdge_iff n i j).mp hp.1))]
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
        · intro ⟨j, i⟩ hp; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and] at hp
          exact ⟨(i, j), by
            simp [R, hp.1, (isCycleEdge_iff n i j).mpr (Or.symm ((isCycleEdge_iff n j i).mp hp.2))],
            rfl⟩
      rw [hbij, Finset.card_sigma]
      simp [card_cycle_neighbors hn3]; ring
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le L R)
    omega
  have hcross_le_4k : crossCyc.card ≤ 4 * k := by
    have hsub : crossCyc ⊆ Finset.univ.filter fun p : Fin n × Fin n =>
        isCycleEdge n p.1 p.2 ∧ (p.1 ∈ S ∨ p.2 ∈ S) := by
      intro ⟨i, j⟩ hp
      simp only [crossCyc, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨hp.1, ?_⟩
      rcases zmod2_eq_zero_or_one (x i) with hi | hi <;>
        rcases zmod2_eq_zero_or_one (x j) with hj | hj
      · exact (hp.2 (hi.trans hj.symm)).elim
      · right; exact hj
      · left; exact hi
      · exact (hp.2 (hi.trans hj.symm)).elim
    exact (Finset.card_le_card hsub).trans (hbound_side S)
  have hcross_le_4nk : crossCyc.card ≤ 4 * (n - k) := by
    have hsub : crossCyc ⊆ Finset.univ.filter fun p : Fin n × Fin n =>
        isCycleEdge n p.1 p.2 ∧ (p.1 ∈ Sᶜ ∨ p.2 ∈ Sᶜ) := by
      intro ⟨i, j⟩ hp
      simp only [crossCyc, S, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_compl] at hp ⊢
      refine ⟨hp.1, ?_⟩
      rcases zmod2_eq_zero_or_one (x i) with hi | hi <;>
        rcases zmod2_eq_zero_or_one (x j) with hj | hj
      · exact (hp.2 (hi.trans hj.symm)).elim
      · left; simp [hi]
      · right; simp [hj]
      · exact (hp.2 (hi.trans hj.symm)).elim
    have h := (Finset.card_le_card hsub).trans (hbound_side Sᶜ)
    rw [Finset.card_compl, Fintype.card_fin] at h
    exact h
  have hkle : k ≤ n := by simpa [k] using Finset.card_le_univ S
  have hcr_le : crossCyc.card ≤ crossAll.card := Finset.card_le_card hsub_cross
  have hmain : 2 * crossCyc.card ≤ 2 * k * (n - k) := by
    by_cases hk4 : k ≤ 3
    · have : 4 ≤ n - k := by omega
      nlinarith
    · by_cases hnk4 : n - k ≤ 3
      · have : 4 ≤ k := by omega
        nlinarith
      · have : 4 ≤ k := by omega
        have : 4 ≤ n - k := by omega
        nlinarith
  omega

/-- **Tight example Pivot output** (`main.tex:1076–1091`): for every `n ≥ 5` and every pivot
`p : Fin n`, the Pivot Algorithm leaves exactly `3 * n - 12` edges unsatisfied on
`pivotTightInstance n`. -/
theorem unsatCount_pivot_pivotTightInstance {n : ℕ} (hn : 5 ≤ n) (p : Fin n) :
    (pivotTightInstance n).toUG.unsatCount ((pivotTightInstance n).toUG.pivotAssign p 0) =
      3 * n - 12 := by
  have hn3 : 3 ≤ n := by omega
  let x := (pivotTightInstance n).toUG.pivotAssign p 0
  have hx : ∀ v : Fin n, x v = if isCycleEdge n p v then 1 else 0 := by
    intro v
    simp only [x, UniqueGamesInstance.pivotAssign_linearEq_zero, pivotTightInstance]
    by_cases hvp : v = p
    · subst hvp; simp [not_isCycleEdge_self hn3]
    · have hsym : isCycleEdge n v p ↔ isCycleEdge n p v := by
        simp only [isCycleEdge_iff, or_comm]
      simp [hvp, hsym]
  let S : Finset (Fin n) := Finset.univ.filter fun v => isCycleEdge n p v
  have hS : S.card = 2 := card_cycle_neighbors hn3 p
  let crossCyc : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun q => isCycleEdge n q.1 q.2 ∧ x q.1 ≠ x q.2
  let sameCyc : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun q => isCycleEdge n q.1 q.2 ∧ x q.1 = x q.2
  let crossAll : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun q => x q.1 ≠ x q.2
  have hcrossAll : crossAll.card = 4 * (n - 2) := by
    have hsplit : crossAll = (S ×ˢ Sᶜ) ∪ (Sᶜ ×ˢ S) := by
      ext ⟨i, j⟩
      simp only [crossAll, S, hx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product, Finset.mem_compl]
      by_cases hi : isCycleEdge n p i <;> by_cases hj : isCycleEdge n p j <;> simp [hi, hj]
    have hdisj : Disjoint (S ×ˢ Sᶜ) (Sᶜ ×ˢ S) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      rw [Finset.mem_product] at h1 h2
      exact (Finset.mem_compl.mp h2.1) h1.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      Finset.card_compl, Fintype.card_fin, hS]
    ring
  have hS_no_edge : ∀ a ∈ S, ∀ b ∈ S, ¬ isCycleEdge n a b := by
    intro a ha b hb hab
    have ha' : (p.val + 1) % n = a.val ∨ (a.val + 1) % n = p.val := by
      rw [← isCycleEdge_iff]; exact (Finset.mem_filter.mp ha).2
    have hb' : (p.val + 1) % n = b.val ∨ (b.val + 1) % n = p.val := by
      rw [← isCycleEdge_iff]; exact (Finset.mem_filter.mp hb).2
    have hab' : (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val := by
      rwa [isCycleEdge_iff] at hab
    have hp := p.isLt
    have hal := a.isLt
    have hbl := b.isLt
    have hstep : ∀ u v : Fin n, (u.val + 1) % n = v.val →
        (v.val = u.val + 1 ∧ u.val + 1 < n) ∨ (u.val = n - 1 ∧ v.val = 0) := by
      intro u v h
      by_cases hu : u.val + 1 < n
      · left; rw [Nat.mod_eq_of_lt hu] at h; exact ⟨h.symm, hu⟩
      · right
        have hu' : u.val = n - 1 := by omega
        rw [hu', show n - 1 + 1 = n by omega, Nat.mod_self] at h
        exact ⟨hu', h.symm⟩
    rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb' <;> rcases hab' with hab' | hab'
    all_goals
      rcases hstep _ _ ha' with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases hstep _ _ hb' with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases hstep _ _ hab' with ⟨_, _⟩ | ⟨_, _⟩ <;>
        omega
  have hcrossCyc : crossCyc.card = 8 := by
    let L := Finset.univ.filter fun q : Fin n × Fin n => isCycleEdge n q.1 q.2 ∧ q.1 ∈ S
    let R := Finset.univ.filter fun q : Fin n × Fin n => isCycleEdge n q.1 q.2 ∧ q.2 ∈ S
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ h1 h2
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hS_no_edge i h1.2 j h2.2 h1.1
    have hu : crossCyc = L ∪ R := by
      ext ⟨i, j⟩
      simp only [crossCyc, L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hx]
      constructor
      · rintro ⟨hij, hne⟩
        by_cases hi : isCycleEdge n p i <;> by_cases hj : isCycleEdge n p j
        · simp [hi, hj] at hne
        · left; exact ⟨hij, by simp [S, hi]⟩
        · right; exact ⟨hij, by simp [S, hj]⟩
        · simp [hi, hj] at hne
      · rintro (⟨hij, hiS⟩ | ⟨hij, hjS⟩)
        · have hi : isCycleEdge n p i := (Finset.mem_filter.mp hiS).2
          have hj : ¬ isCycleEdge n p j := fun hj =>
            hS_no_edge i hiS j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hij
          exact ⟨hij, by simp [hi, hj]⟩
        · have hj : isCycleEdge n p j := (Finset.mem_filter.mp hjS).2
          have hi : ¬ isCycleEdge n p i := fun hi =>
            hS_no_edge i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) j hjS hij
          exact ⟨hij, by simp [hi, hj]⟩
    have hL : L.card = 4 := by
      have hbij : L.card = (S.sigma fun i =>
          Finset.univ.filter fun j : Fin n => isCycleEdge n i j).card := by
        refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_
        · intro ⟨i, j⟩ hq; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp [hq.1, hq.2]
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
        · intro ⟨i, j⟩ hq; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and] at hq
          exact ⟨(i, j), by simp [L, hq.1, hq.2], rfl⟩
      rw [hbij, Finset.card_sigma]
      simp [card_cycle_neighbors hn3, hS]
    have hR : R.card = 4 := by
      have hbij : R.card = (S.sigma fun j =>
          Finset.univ.filter fun i : Fin n => isCycleEdge n j i).card := by
        refine Finset.card_bij (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_
        · intro ⟨i, j⟩ hq; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          simp [hq.2, (isCycleEdge_iff n j i).mpr (Or.symm ((isCycleEdge_iff n i j).mp hq.1))]
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
        · intro ⟨j, i⟩ hq; simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
            true_and] at hq
          exact ⟨(i, j), by
            simp [R, hq.1, (isCycleEdge_iff n i j).mpr (Or.symm ((isCycleEdge_iff n j i).mp hq.2))],
            rfl⟩
      rw [hbij, Finset.card_sigma]
      simp [card_cycle_neighbors hn3, hS]
    rw [hu, Finset.card_union_of_disjoint hdisj, hL, hR]
  have hcyc_tot : crossCyc.card + sameCyc.card = 2 * n := by
    have hdisj : Disjoint crossCyc sameCyc := by
      rw [Finset.disjoint_filter]; intro a _ h1 h2; exact h1.2 h2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hu : crossCyc ∪ sameCyc =
        Finset.univ.filter (fun q : Fin n × Fin n => isCycleEdge n q.1 q.2) := by
      ext ⟨i, j⟩
      simp only [crossCyc, sameCyc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : x i = x j <;> simp [h]
    rw [hu, card_all_cycle_pairs hn3]
  have hsub_cross : crossCyc ⊆ crossAll := by
    intro q hq
    simp only [crossCyc, crossAll, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hq.2
  have hunsat : 2 * (pivotTightInstance n).toUG.unsatCount x =
      sameCyc.card + (crossAll.card - crossCyc.card) := by
    rw [unsatCount_pivotTight_eq hn3 x, ← Finset.card_sdiff_of_subset hsub_cross]
    have hdisj : Disjoint sameCyc (crossAll \ crossCyc) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      rw [Finset.mem_sdiff] at h2
      simp only [sameCyc, crossAll, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.1 h1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff,
      sameCyc, crossAll, crossCyc]
    constructor
    · rintro ⟨hij, ⟨hc, heq⟩ | ⟨hnc, hne⟩⟩
      · exact Or.inl ⟨hc, heq⟩
      · exact Or.inr ⟨hne, fun h => hnc h.1⟩
    · rintro (⟨hc, heq⟩ | ⟨hne, hnc⟩)
      · exact ⟨fun h => not_isCycleEdge_self hn3 i (h ▸ hc), Or.inl ⟨hc, heq⟩⟩
      · exact ⟨fun h => hne (by rw [h]), Or.inr ⟨fun hc => hnc ⟨hc, hne⟩, hne⟩⟩
  change (pivotTightInstance n).toUG.unsatCount x = 3 * n - 12
  omega

/-- The Pivot approximation ratio on `pivotTightInstance n` converges to `3` as `n → ∞`
(`main.tex:1090–1091`). -/
theorem pivotTight_ratio_tendsto :
    Tendsto (fun n : ℕ => ((3 * n - 12 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 3) := by
  have h1 : Tendsto (fun n : ℕ => (3 : ℝ) - 12 / (n : ℝ)) atTop (𝓝 (3 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 12] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub (by omega)]
  push_cast
  field_simp

end TightExample

end Papers.arxiv_2110_11851
