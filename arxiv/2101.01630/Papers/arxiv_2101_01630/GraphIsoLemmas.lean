module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Shank, Devon Vukovich, "Partisan
   Combinatorial Game of Edge and Vertex Removal on Graphs", arXiv:2101.01630,
   https://arxiv.org/abs/2101.01630. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01630.GraphDeletionGame
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import PaperLib.Combinatorics.FailedZeroForcing.Products

import Mathlib.Tactic.FinCases

/-!
# Graph Deletion Isomorphisms and Base Evaluations (Shank–Vukovich)

Formalizes vertex-degree formulas, deletion isomorphisms (`≃g`), legal-move characterizations, and
base game evaluations for `pathGraph`, `cycleGraph`, `wheelGraph`, `fan3`, and `completeGraph` on
top of `Papers.arxiv_2101_01630.GraphDeletionGame` (under standard Lean axioms).
-/

public section
namespace Papers.arxiv_2101_01630
open SimpleGraph SetTheory

private def deleteVertexCongr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {v₁ : V₁} {v₂ : V₂} (hv : e v₁ = v₂) :
    deleteVertex G₁ v₁ ≃g deleteVertex G₂ v₂ :=
  ⟨⟨fun w ↦ ⟨e w.1, fun h ↦ w.2 (e.injective (h.trans hv.symm))⟩,
    fun w ↦ ⟨e.symm w.1, fun h ↦ w.2 (by simpa [hv] using congrArg e h)⟩,
    fun w ↦ Subtype.ext (e.symm_apply_apply w.1), fun w ↦ Subtype.ext (e.apply_symm_apply w.1)⟩,
    by simp [e.map_adj_iff]⟩
private def deleteEdgeCongr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {ed₁ : Sym2 V₁} {ed₂ : Sym2 V₂} (hed : ed₁.map e = ed₂) :
    deleteEdge G₁ ed₁ ≃g deleteEdge G₂ ed₂ :=
  ⟨e.toEquiv, by simp only [RelIso.coe_fn_toEquiv, deleteEdge_adj, e.map_adj_iff]; exact
    fun {_ _} ↦ and_congr Iff.rfl (not_congr
      (by rw [← hed, ← Sym2.map_mk, (Sym2.map.injective e.injective).eq_iff]))⟩
private theorem degree_sub_one_le_deleteEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) (v : V) :
    G.degree v - 1 ≤ (deleteEdge G e).degree v := by
  induction e with | h a b =>
  rw [← G.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset v ⊆ insert (if v = a then b else a)
      ((deleteEdge G s(a, b)).neighborFinset v) := fun x hx ↦ by
    simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, deleteEdge_adj] at hx ⊢
    exact (em (s(v, x) = s(a, b))).imp (fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> simp_all) (⟨hx, ·⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
private theorem mfLegal_of_two_le_deg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ x, 2 ≤ G.degree x) (v : V) : MutualFailuresLeftLegal G v :=
  let ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by have := hdeg v; omega)
  (mutualFailuresLeftLegal_iff _ _).mpr ⟨⟨s(v, w), (classicRightLegal_mk_iff _ _ _).mpr
    ⟨hw, hdeg v, hdeg w⟩⟩, (classicLeftLegal_iff _ _).mpr
    ⟨fun h ↦ by have := hdeg v; rw [h.degree_eq_zero] at this; omega, fun _ _ ↦ hdeg _⟩⟩
private theorem flLegal_of_two_le_deg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ x, 2 ≤ G.degree x) (v : V) : ForbiddenLeafLeftLegal G v :=
  (forbiddenLeafLeftLegal_iff _ _).mpr ⟨hdeg v, fun _ _ ↦ hdeg _⟩

/-! ### 1. Path graphs -/
section PathGraph
private def pathGraphCongr {m n : ℕ} (h : m = n) : pathGraph m ≃g pathGraph n :=
  ⟨⟨Fin.cast h, Fin.cast h.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩, by simp [pathGraph_adj]⟩
private theorem pathGraph_deg {n : ℕ} {v : Fin n} {S : Finset (Fin n)}
    (h : ∀ x : Fin n, x ∈ S ↔ x.1 + 1 = v.1 ∨ v.1 + 1 = x.1) : (pathGraph n).degree v = S.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show (pathGraph n).neighborFinset v = S from
    Finset.ext fun x ↦ by simp only [SimpleGraph.mem_neighborFinset, pathGraph_adj, h]; tauto]
private theorem pathGraph_degree_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [pathGraph_deg (S := {⟨1, by omega⟩}) (fun _ ↦ by simp [Fin.ext_iff]; omega)]; rfl
private theorem pathGraph_degree_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [pathGraph_deg (S := {⟨n - 2, by omega⟩}) (fun _ ↦ by simp [Fin.ext_iff]; omega)]; rfl
/-- In `pathGraph n`, every strictly interior vertex `i` (`0 < i < n - 1`) has degree `2`. -/
theorem pathGraph_degree_interior {n : ℕ} {i : Fin n} (h0 : 0 < i.1) (h1 : i.1 + 1 < n) :
    (pathGraph n).degree i = 2 := by
  rw [pathGraph_deg (S := {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩})
    (fun _ ↦ by simp [Fin.ext_iff]; omega), Finset.card_pair (by simp [Fin.ext_iff])]
private theorem pathGraph_two_le_degree_iff {n : ℕ} (i : Fin n) :
    2 ≤ (pathGraph n).degree i ↔ 0 < i.1 ∧ i.1 + 1 < n := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1⟩ ↦ by rw [pathGraph_degree_interior h0 h1]⟩
  have := i.2; have := (pathGraph n).degree_lt_card_verts i; rw [Fintype.card_fin] at this
  have hn : 2 ≤ n := by omega
  by_contra hc; push Not at hc; rcases (by omega : i.1 = 0 ∨ i.1 = n - 1) with hi | hi <;>
    [rw [show i = ⟨0, by omega⟩ from Fin.ext hi, pathGraph_degree_zero hn] at h;
     rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hi, pathGraph_degree_last hn] at h] <;> omega
private theorem pathGraph_not_isolated {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ¬ (pathGraph n).IsIsolated i := fun h ↦ by
  have := i.2; rcases Nat.eq_zero_or_pos i.1 with hi | hi
  · exact h ⟨1, by omega⟩ (pathGraph_adj.mpr (Or.inl (by simp [hi])))
  · exact h ⟨i.1 - 1, by omega⟩ (pathGraph_adj.mpr (Or.inr (by dsimp; omega)))
/-- Deleting vertex `0` from `pathGraph (n + 1)` yields `pathGraph n`. -/
def deleteVertexPathZeroIso (n : ℕ) :
    deleteVertex (pathGraph (n + 1)) ⟨0, Nat.succ_pos n⟩ ≃g pathGraph n :=
  ⟨⟨fun x ↦ ⟨x.1.1 - 1, by have : x.1.1 ≠ 0 := fun h ↦ x.2 (Fin.ext h); omega⟩,
    fun j ↦ ⟨⟨j.1 + 1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩,
    fun x ↦ Subtype.ext (Fin.ext (by have := Fin.val_ne_of_ne x.2; dsimp at this ⊢; omega)),
    fun _ ↦ Fin.ext (by simp)⟩, by
    rintro ⟨⟨i, _⟩, hi⟩ ⟨⟨j, _⟩, hj⟩
    have : i ≠ 0 := fun h ↦ hi (Fin.ext h); have : j ≠ 0 := fun h ↦ hj (Fin.ext h)
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]; simp [deleteVertex_adj, pathGraph_adj]; omega⟩
/-- Deleting the last vertex `n` from `pathGraph (n + 1)` yields `pathGraph n`. -/
def deleteVertexPathLastIso (n : ℕ) :
    deleteVertex (pathGraph (n + 1)) ⟨n, Nat.lt_succ_self n⟩ ≃g pathGraph n :=
  ⟨⟨fun x ↦ ⟨x.1.1, by have : x.1.1 ≠ n := fun h ↦ x.2 (Fin.ext h); omega⟩,
    fun j ↦ ⟨⟨j.1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    by simp [deleteVertex_adj, pathGraph_adj]⟩
/-- Deleting interior vertex `a` from `pathGraph (a + 1 + b)` yields `P_a ⊕g P_b`. -/
def deleteVertexPathMidIso (a b : ℕ) :
    deleteVertex (pathGraph (a + 1 + b)) ⟨a, by omega⟩ ≃g pathGraph a ⊕g pathGraph b :=
  ⟨⟨fun x ↦ if h : x.1.1 < a then .inl ⟨x.1.1, h⟩ else .inr ⟨x.1.1 - (a + 1), by
      have := Fin.val_ne_of_ne x.2; dsimp at this; omega⟩,
    Sum.elim (fun j ↦ ⟨⟨j.1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩)
      (fun k ↦ ⟨⟨a + 1 + k.1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩),
    fun x ↦ Subtype.ext (Fin.ext (by
      have := Fin.val_ne_of_ne x.2; dsimp at this ⊢; split_ifs <;> [rfl; (dsimp; omega)])),
    Sum.rec (fun ⟨_, hj⟩ ↦ by simp [hj])
      (fun ⟨_, _⟩ ↦ by dsimp; split_ifs <;> [omega; (congr 1; exact Fin.ext (by dsimp; omega))])⟩,
    fun {x y} ↦ by have := Fin.val_ne_of_ne x.2; have := Fin.val_ne_of_ne y.2; dsimp at *
                   split_ifs <;> simp [deleteVertex_adj, pathGraph_adj] <;> omega⟩
/-- Deleting edge `{a, a + 1}` from `pathGraph (a + 1 + (b + 1))` yields `P_{a+1} ⊕g P_{b+1}`. -/
def deleteEdgePathIso (a b : ℕ) :
    deleteEdge (pathGraph (a + 1 + (b + 1))) s(⟨a, by omega⟩, ⟨a + 1, by omega⟩) ≃g
      pathGraph (a + 1) ⊕g pathGraph (b + 1) :=
  ⟨⟨fun x ↦ if h : x.1 ≤ a then .inl ⟨x.1, by omega⟩ else .inr ⟨x.1 - (a + 1), by omega⟩,
    Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun k ↦ ⟨a + 1 + k.1, by omega⟩),
    fun _ ↦ Fin.ext (by dsimp; split_ifs <;> [rfl; (dsimp; omega)]),
    Sum.rec (fun ⟨j, _⟩ ↦ by simp [show j ≤ a by omega])
      (fun ⟨_, _⟩ ↦ by dsimp; split_ifs <;> [omega; (congr 1; exact Fin.ext (by dsimp; omega))])⟩,
    fun {_ _} ↦ by dsimp only [Equiv.coe_fn_mk]
                   split_ifs <;> simp [deleteEdge_adj, pathGraph_adj, Fin.ext_iff] <;> omega⟩
/-- Deleting vertex `k` (`k < n`) from `pathGraph n` yields `P_k ⊕g P_{n-k-1}`. -/
def deleteVertexPathMidAtIso {n k : ℕ} (hk : k < n) :
    deleteVertex (pathGraph n) ⟨k, hk⟩ ≃g pathGraph k ⊕g pathGraph (n - k - 1) :=
  (deleteVertexCongr (pathGraphCongr (by omega : n = k + 1 + (n - k - 1)))
    (Fin.ext rfl)).trans (deleteVertexPathMidIso k (n - k - 1))
/-- Deleting edge `{a, a + 1}` from `pathGraph n` (`a + 1 < n`) yields
`P_{a+1} ⊕g P_{n-a-1}`. -/
def deleteEdgePathAtIso {n a : ℕ} (ha : a + 1 < n) :
    deleteEdge (pathGraph n) s(⟨a, by omega⟩, ⟨a + 1, ha⟩) ≃g
      pathGraph (a + 1) ⊕g pathGraph (n - a - 1) :=
  ((deleteEdgeCongr (pathGraphCongr (by omega : n = a + 1 + (n - a - 2 + 1))) (by
    rw [Sym2.map_mk]; congr 1)).trans (deleteEdgePathIso a (n - a - 2))).trans
    (SimpleGraph.Iso.sumCongr SimpleGraph.Iso.refl (pathGraphCongr (by omega)))
private theorem pathGraph_adj_two_le_of_bounds {n : ℕ} (hn : 2 ≤ n) (v : Fin n)
    (hadj : ∀ w, (pathGraph n).Adj v w → 2 ≤ (pathGraph n).degree w) :
    3 ≤ n ∧ (v.1 = 0 ∨ v.1 + 1 = n ∨ (2 ≤ v.1 ∧ v.1 + 2 < n)) := by
  have := v.2; have h0 := hadj ⟨0, by omega⟩; have hl := hadj ⟨n - 1, by omega⟩
  simp only [pathGraph_adj, pathGraph_degree_zero hn, pathGraph_degree_last hn] at h0 hl
  dsimp at h0 hl; omega
/-- Characterization of Classic Left legality on `pathGraph n`. -/
theorem classicLeftLegal_pathGraph_iff {n : ℕ} (v : Fin n) :
    ClassicLeftLegal (pathGraph n) v ↔
      3 ≤ n ∧ (v.1 = 0 ∨ v.1 + 1 = n ∨ (2 ≤ v.1 ∧ v.1 + 2 < n)) := by
  rw [classicLeftLegal_iff]
  exact ⟨fun ⟨hiso, hadj⟩ ↦ pathGraph_adj_two_le_of_bounds (by
      obtain ⟨w, hw⟩ := not_forall_not.mp hiso; rw [pathGraph_adj] at hw; omega) v hadj,
    fun ⟨hn, _⟩ ↦ ⟨pathGraph_not_isolated (by omega) v, fun w hw ↦ by
      rw [pathGraph_two_le_degree_iff]; rw [pathGraph_adj] at hw; omega⟩⟩
/-- Characterization of Classic Right legality on `pathGraph n`. -/
theorem classicRightLegal_pathGraph_mk_iff {n : ℕ} (a b : Fin n) :
    ClassicRightLegal (pathGraph n) s(a, b) ↔
      (a.1 + 1 = b.1 ∧ 1 ≤ a.1 ∧ b.1 + 1 < n) ∨ (b.1 + 1 = a.1 ∧ 1 ≤ b.1 ∧ a.1 + 1 < n) := by
  rw [classicRightLegal_mk_iff, pathGraph_adj, pathGraph_two_le_degree_iff,
    pathGraph_two_le_degree_iff]; omega
/-- Characterization of Forbidden Leaf Left legality on `pathGraph n`. -/
theorem forbiddenLeafLeftLegal_pathGraph_iff {n : ℕ} (v : Fin n) :
    ForbiddenLeafLeftLegal (pathGraph n) v ↔ 2 ≤ v.1 ∧ v.1 + 2 < n := by
  rw [forbiddenLeafLeftLegal_iff, pathGraph_two_le_degree_iff]
  exact ⟨fun ⟨_, hadj⟩ ↦ by have := (pathGraph_adj_two_le_of_bounds (by omega) v hadj).2; omega,
    fun ⟨_, _⟩ ↦ ⟨⟨by omega, by omega⟩, fun w hw ↦ by
      rw [pathGraph_two_le_degree_iff]; rw [pathGraph_adj] at hw; omega⟩⟩
/-- Characterization of Mutual Failures Left legality on `pathGraph n`. -/
theorem mutualFailuresLeftLegal_pathGraph_iff {n : ℕ} (v : Fin n) :
    MutualFailuresLeftLegal (pathGraph n) v ↔
      4 ≤ n ∧ (v.1 = 0 ∨ v.1 + 1 = n ∨ (2 ≤ v.1 ∧ v.1 + 2 < n)) := by
  rw [mutualFailuresLeftLegal_iff, classicLeftLegal_pathGraph_iff]
  refine ⟨fun ⟨⟨e, he⟩, _, hv⟩ ↦ ?_, fun ⟨hn, hv⟩ ↦ ⟨⟨s(⟨1, by omega⟩, ⟨2, by omega⟩),
      (classicRightLegal_pathGraph_mk_iff _ _).mpr (.inl (by dsimp; omega))⟩, by omega, hv⟩⟩
  induction e with | h a b => rw [classicRightLegal_pathGraph_mk_iff] at he; exact ⟨by omega, hv⟩
private theorem pathGraph_dv_iso {n : ℕ} {v : Fin n} (hn : 3 ≤ n)
    (hv : v.1 = 0 ∨ v.1 + 1 = n ∨ (2 ≤ v.1 ∧ v.1 + 2 < n)) :
    Nonempty (deleteVertex (pathGraph n) v ≃g pathGraph (n - 1)) ∨ ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧
      a + 1 + b = n ∧ Nonempty (deleteVertex (pathGraph n) v ≃g pathGraph a ⊕g pathGraph b) := by
  rcases hv with _ | _ | ⟨ha, _⟩
  · exact .inl ⟨(deleteVertexCongr (pathGraphCongr (by omega : n = (n - 1) + 1))
      (Fin.ext (by dsimp [pathGraphCongr]; omega))).trans (deleteVertexPathZeroIso (n - 1))⟩
  · exact .inl ⟨(deleteVertexCongr (pathGraphCongr (by omega : n = (n - 1) + 1))
      (Fin.ext (by dsimp [pathGraphCongr]; omega))).trans (deleteVertexPathLastIso (n - 1))⟩
  · exact .inr ⟨v.1, n - v.1 - 1, ha, by omega, by omega, ⟨(deleteVertexCongr (pathGraphCongr
      (by omega : n = v.1 + 1 + (n - v.1 - 1))) (Fin.ext rfl)).trans
      (deleteVertexPathMidIso v.1 (n - v.1 - 1))⟩⟩
private theorem pathGraph_de_iso {n : ℕ} {e : Sym2 (Fin n)}
    (he : ClassicRightLegal (pathGraph n) e) : ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + b = n ∧
      Nonempty (deleteEdge (pathGraph n) e ≃g pathGraph a ⊕g pathGraph b) := by
  induction e with | h x y =>
  have mk (p q : Fin n) (_ : p.1 + 1 = q.1) (_ : 1 ≤ p.1) (_ : q.1 + 1 < n) :
      ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + b = n ∧
        Nonempty (deleteEdge (pathGraph n) s(p, q) ≃g pathGraph a ⊕g pathGraph b) :=
    ⟨p.1 + 1, n - (p.1 + 1), by omega, by omega, by omega, ⟨((deleteEdgeCongr (pathGraphCongr
      (by omega : n = p.1 + 1 + (n - (p.1 + 1) - 1 + 1))) (by
        rw [Sym2.map_mk]; congr 1; exact Fin.ext (by dsimp [pathGraphCongr]; omega))).trans
      (deleteEdgePathIso p.1 (n - (p.1 + 1) - 1))).trans
      (SimpleGraph.Iso.sumCongr SimpleGraph.Iso.refl (pathGraphCongr (by omega)))⟩⟩
  rcases (classicRightLegal_pathGraph_mk_iff x y).mp he with ⟨h, hx, hy⟩ | ⟨h, hy, hx⟩ <;>
    [exact mk x y h hx hy; simpa only [Sym2.eq_swap] using mk y x h hy hx]
/-- Classic-legal Left deletion on `pathGraph n` gives `pathGraph (n - 1)` or a sum. -/
theorem classicLeftLegal_pathGraph_deleteVertex {n : ℕ} {v : Fin n}
    (hv : ClassicLeftLegal (pathGraph n) v) :
    (3 ≤ n ∧ classicGame (deleteVertex (pathGraph n) v) = classicGame (pathGraph (n - 1))) ∨
      (∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + 1 + b = n ∧ classicGame (deleteVertex (pathGraph n) v) =
        classicGame (pathGraph a) + classicGame (pathGraph b)) := by
  obtain ⟨hn, hv'⟩ := (classicLeftLegal_pathGraph_iff v).mp hv
  rcases pathGraph_dv_iso hn hv' with ⟨⟨φ⟩⟩ | ⟨a, b, ha, hb, hab, ⟨φ⟩⟩ <;> [exact .inl
    ⟨hn, classicGame_congr φ⟩; exact .inr ⟨a, b, ha, hb, hab, (classicGame_congr φ).trans
      (classicGame_sum _ _)⟩]
/-- Classic-legal Right deletion on `pathGraph n` gives `pathGraph a + pathGraph b`. -/
theorem classicRightLegal_pathGraph_deleteEdge {n : ℕ} {e : Sym2 (Fin n)}
    (he : ClassicRightLegal (pathGraph n) e) : ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + b = n ∧
      classicGame (deleteEdge (pathGraph n) e) =
        classicGame (pathGraph a) + classicGame (pathGraph b) :=
  let ⟨a, b, ha, hb, hab, ⟨φ⟩⟩ := pathGraph_de_iso he
  ⟨a, b, ha, hb, hab, (classicGame_congr φ).trans (classicGame_sum _ _)⟩
/-- Forbidden-Leaf-legal Left deletion on `pathGraph n` gives `pathGraph a + pathGraph b`. -/
theorem forbiddenLeafLeftLegal_pathGraph_deleteVertex {n : ℕ} {v : Fin n}
    (hv : ForbiddenLeafLeftLegal (pathGraph n) v) : ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + 1 + b = n ∧
      forbiddenLeafGame (deleteVertex (pathGraph n) v) =
        forbiddenLeafGame (pathGraph a) + forbiddenLeafGame (pathGraph b) :=
  let ⟨ha, _⟩ := (forbiddenLeafLeftLegal_pathGraph_iff v).mp hv
  ⟨v.1, n - v.1 - 1, ha, by omega, by omega, (forbiddenLeafGame_congr ((deleteVertexCongr
    (pathGraphCongr (by omega : n = v.1 + 1 + (n - v.1 - 1))) (Fin.ext rfl)).trans
    (deleteVertexPathMidIso v.1 (n - v.1 - 1)))).trans (forbiddenLeafGame_sum _ _)⟩
/-- Forbidden-Leaf-legal Right deletion on `pathGraph n` gives `pathGraph a + pathGraph b`. -/
theorem forbiddenLeafRightLegal_pathGraph_deleteEdge {n : ℕ} {e : Sym2 (Fin n)}
    (he : ForbiddenLeafRightLegal (pathGraph n) e) : ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + b = n ∧
      forbiddenLeafGame (deleteEdge (pathGraph n) e) =
        forbiddenLeafGame (pathGraph a) + forbiddenLeafGame (pathGraph b) :=
  let ⟨a, b, ha, hb, hab, ⟨φ⟩⟩ := pathGraph_de_iso ((forbiddenLeafRightLegal_iff _ _).mp he)
  ⟨a, b, ha, hb, hab, (forbiddenLeafGame_congr φ).trans (forbiddenLeafGame_sum _ _)⟩
/-- Mutual-Failures-legal Left deletion on `pathGraph n` gives `pathGraph (n - 1)` or a sum. -/
theorem mutualFailuresLeftLegal_pathGraph_deleteVertex {n : ℕ} {v : Fin n}
    (hv : MutualFailuresLeftLegal (pathGraph n) v) :
    (4 ≤ n ∧ mutualFailuresGame (deleteVertex (pathGraph n) v) =
        mutualFailuresGame (pathGraph (n - 1))) ∨
      (∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + 1 + b = n ∧
        mutualFailuresGame (deleteVertex (pathGraph n) v) =
          mutualFailuresGame (pathGraph a) + mutualFailuresGame (pathGraph b)) := by
  obtain ⟨hn, hv'⟩ := (mutualFailuresLeftLegal_pathGraph_iff v).mp hv
  rcases pathGraph_dv_iso (by omega) hv' with ⟨⟨φ⟩⟩ | ⟨a, b, ha, hb, hab, ⟨φ⟩⟩ <;> [exact .inl
    ⟨hn, mutualFailuresGame_congr φ⟩; exact .inr ⟨a, b, ha, hb, hab,
      (mutualFailuresGame_congr φ).trans (mutualFailuresGame_sum _ _)⟩]
/-- Mutual-Failures-legal Right deletion on `pathGraph n` gives `pathGraph a + pathGraph b`. -/
theorem mutualFailuresRightLegal_pathGraph_deleteEdge {n : ℕ} {e : Sym2 (Fin n)}
    (he : ClassicRightLegal (pathGraph n) e) : ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a + b = n ∧
      mutualFailuresGame (deleteEdge (pathGraph n) e) =
        mutualFailuresGame (pathGraph a) + mutualFailuresGame (pathGraph b) :=
  let ⟨a, b, ha, hb, hab, ⟨φ⟩⟩ := pathGraph_de_iso he
  ⟨a, b, ha, hb, hab, (mutualFailuresGame_congr φ).trans (mutualFailuresGame_sum _ _)⟩
end PathGraph

/-! ### 2. Cycle graphs -/
section CycleGraph
private theorem fin_sub_one_iff {k : ℕ} (a b : Fin (k + 2)) :
    a - b = 1 ↔ b.1 + 1 = a.1 ∨ (b.1 = k + 1 ∧ a.1 = 0) := by
  rw [sub_eq_iff_eq_add, add_comm 1, Fin.ext_iff, Fin.val_add, Fin.val_one]
  rcases eq_or_ne b.1 (k + 1) with hb | hb <;>
    [rw [show (b.1 + 1) % (k + 2) = 0 by rw [hb, Nat.mod_self]];
     rw [Nat.mod_eq_of_lt (by omega : b.1 + 1 < k + 2)]] <;> omega
private lemma fin_sub_ne_zero {m : ℕ} [NeZero m] {x i : Fin m} (h : x ≠ i) : (x - i).1 ≠ 0 :=
  fun h0 ↦ h (sub_eq_zero.mp (Fin.ext h0))
/-- Deleting any vertex `i` from `cycleGraph (n + 1)` yields `pathGraph n`. -/
def deleteVertexCycleIso (n : ℕ) (i : Fin (n + 1)) :
    deleteVertex (cycleGraph (n + 1)) i ≃g pathGraph n :=
  SimpleGraph.Iso.symm ⟨⟨fun k ↦ ⟨i + ⟨k.1 + 1, by omega⟩, fun h ↦ by
      have := congrArg Fin.val (add_eq_left.mp h); simp at this⟩,
    fun x ↦ ⟨(x.1 - i).1 - 1, by have := fin_sub_ne_zero x.2; have := (x.1 - i).2; omega⟩,
    fun k ↦ Fin.ext (by dsimp; rw [add_sub_cancel_left]; exact Nat.add_sub_cancel _ 1),
    fun x ↦ Subtype.ext (by
      have := fin_sub_ne_zero x.2; have := (x.1 - i).2; dsimp
      rw [show (⟨(x.1 - i).1 - 1 + 1, by omega⟩ : Fin (n + 1)) = x.1 - i from
        Fin.ext (by dsimp; omega), add_sub_cancel])⟩,
    fun {j _} ↦ by
      cases n with | zero => exact j.elim0 | succ m =>
      simp only [Equiv.coe_fn_mk, deleteVertex_adj, cycleGraph_adj, pathGraph_adj,
        add_sub_add_left_eq_sub, fin_sub_one_iff]; omega⟩
private def deleteEdgeCycleSuccIso (n : ℕ) (i : Fin (n + 3)) :
    pathGraph (n + 3) ≃g deleteEdge (cycleGraph (n + 3)) s(i, i + 1) :=
  ⟨⟨(i + 1 + ·), (· - (i + 1)), add_sub_cancel_left _, add_sub_cancel _⟩, fun {j k} ↦ by
    simp only [Equiv.coe_fn_mk, deleteEdge_adj, cycleGraph_adj, pathGraph_adj,
      add_sub_add_left_eq_sub, fin_sub_one_iff]
    have hs (p : Fin (n + 3)) : i + 1 + p = i ↔ p.1 = n + 2 := by
      rw [add_assoc, add_eq_left, add_comm 1 p, ← eq_neg_iff_add_eq_zero, Fin.ext_iff]
      simp [Fin.coe_neg_one]
    have hz (p : Fin (n + 3)) : i + 1 + p = i + 1 ↔ p.1 = 0 := by rw [add_eq_left, Fin.ext_iff]; rfl
    rw [show s(i + 1 + j, i + 1 + k) ≠ s(i, i + 1) ↔ ¬ ((j.1 = n + 2 ∧ k.1 = 0) ∨
      (j.1 = 0 ∧ k.1 = n + 2)) from not_congr (by rw [Sym2.eq_iff, hs j, hz k, hz j, hs k])]; omega⟩
/-- Deleting any edge `s(i, j)` from `cycleGraph (n + 3)` yields `pathGraph (n + 3)`. -/
def deleteEdgeCycleIso (n : ℕ) {i j : Fin (n + 3)} (hij : (cycleGraph (n + 3)).Adj i j) :
    deleteEdge (cycleGraph (n + 3)) s(i, j) ≃g pathGraph (n + 3) :=
  if h : i - j = 1 then (deleteEdgeCongr SimpleGraph.Iso.refl (by simp [Sym2.eq_swap,
    sub_eq_iff_eq_add.mp h, add_comm])).trans (deleteEdgeCycleSuccIso n j).symm
  else (deleteEdgeCongr SimpleGraph.Iso.refl (by simp [sub_eq_iff_eq_add.mp
    ((cycleGraph_adj.mp hij).resolve_left h), add_comm])).trans (deleteEdgeCycleSuccIso n i).symm
/-- Every vertex in `cycleGraph (n + 3)` is Mutual-Failures-legal for Left. -/
theorem mutualFailuresLeftLegal_cycleGraph {n : ℕ} (i : Fin (n + 3)) :
    MutualFailuresLeftLegal (cycleGraph (n + 3)) i :=
  mfLegal_of_two_le_deg _ (fun _ ↦ by rw [SimpleGraph.cycleGraph_degree_three_le]) i
/-- Every vertex in `cycleGraph (n + 3)` is Classic-legal for Left. -/
theorem classicLeftLegal_cycleGraph {n : ℕ} (i : Fin (n + 3)) :
    ClassicLeftLegal (cycleGraph (n + 3)) i :=
  ((mutualFailuresLeftLegal_iff _ _).mp (mutualFailuresLeftLegal_cycleGraph i)).2
/-- Every vertex in `cycleGraph (n + 3)` is Forbidden-Leaf-legal for Left. -/
theorem forbiddenLeafLeftLegal_cycleGraph {n : ℕ} (i : Fin (n + 3)) :
    ForbiddenLeafLeftLegal (cycleGraph (n + 3)) i :=
  flLegal_of_two_le_deg _ (fun _ ↦ by rw [SimpleGraph.cycleGraph_degree_three_le]) i
/-- In `cycleGraph (n + 3)`, an edge `s(a, b)` is Classic-legal for Right iff adjacent. -/
theorem classicRightLegal_cycleGraph_iff {n : ℕ} (a b : Fin (n + 3)) :
    ClassicRightLegal (cycleGraph (n + 3)) s(a, b) ↔ (cycleGraph (n + 3)).Adj a b := by
  simp [classicRightLegal_mk_iff, SimpleGraph.cycleGraph_degree_three_le]
end CycleGraph

/-! ### 3. Wheel graphs and the fan `F_3` -/
section WheelGraph
/-- The hub `none` of `wheelGraph n` has degree `n`. -/
theorem wheelGraph_degree_none (n : ℕ) : (wheelGraph n).degree none = n := by
  have h : (wheelGraph n).neighborFinset none = Finset.univ.map ⟨some, Option.some_injective _⟩ :=
    by ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset, wheelGraph_adj_none_some]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_map, Finset.card_fin]
/-- Every rim vertex `some i` of `wheelGraph n` (`n ≥ 3`) has degree `3`. -/
theorem wheelGraph_degree_some {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (wheelGraph n).degree (some i) = 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h : (wheelGraph (m + 3)).neighborFinset (some i) = insert none
      (((cycleGraph (m + 3)).neighborFinset i).image some) := by
    ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset, wheelGraph_adj_some_none,
      wheelGraph_adj_some_some]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective _),
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.cycleGraph_degree_three_le]
private def deleteHubIso {n : ℕ} {G : SimpleGraph (Option (Fin n))} {H : SimpleGraph (Fin n)}
    (h : ∀ a b : Fin n, G.Adj (some a) (some b) ↔ H.Adj a b) : deleteVertex G none ≃g H :=
  ⟨⟨fun x ↦ match hx : x.1 with | none => absurd hx x.2 | some i => i, fun i ↦ ⟨some i, by simp⟩,
    by rintro ⟨(_ | i), h⟩ <;> [exact absurd rfl h; rfl], fun _ ↦ rfl⟩,
    by rintro ⟨(_ | a), ha⟩ ⟨(_ | b), hb⟩ <;> first
      | exact absurd rfl ha | exact absurd rfl hb | (rw [deleteVertex_adj]; exact (h a b).symm)⟩
/-- Deleting the hub `none` from `wheelGraph n` yields `cycleGraph n`. -/
def deleteVertexWheelHubIso (n : ℕ) : deleteVertex (wheelGraph n) none ≃g cycleGraph n :=
  deleteHubIso (wheelGraph_adj_some_some n)
/-- Deleting a rim edge from `wheelGraph (n + 3)` then the hub `none` yields `pathGraph (n + 3)`. -/
def deleteEdgeWheelRim_deleteHubIso (n : ℕ) {i j : Fin (n + 3)}
    (hij : (cycleGraph (n + 3)).Adj i j) :
    deleteVertex (deleteEdge (wheelGraph (n + 3)) s(some i, some j)) none ≃g pathGraph (n + 3) :=
  (deleteHubIso (by simp [wheelGraph_adj_some_some])).trans (deleteEdgeCycleIso n hij)
/-- Deleting a spoke from `wheelGraph (n + 3)` then the hub `none` yields `cycleGraph (n + 3)`. -/
def deleteEdgeWheelSpoke_deleteHubIso (n : ℕ) (i : Fin (n + 3)) :
    deleteVertex (deleteEdge (wheelGraph (n + 3)) s(none, some i)) none ≃g cycleGraph (n + 3) :=
  deleteHubIso (by simp [wheelGraph_adj_some_some])
/-- The fan graph `F_3` on `4` vertices (`W_3` minus one rim edge, isomorphic to `K_4 - e`). -/
def fan3 : SimpleGraph (Option (Fin 3)) := deleteEdge (wheelGraph 3) s(some 0, some 2)
/-- Definitional unfolding of `fan3`. -/
theorem fan3_def : fan3 = deleteEdge (wheelGraph 3) s(some 0, some 2) := by rfl
/-- Adjacency characterization for `fan3`. -/
@[simp, grind =] theorem fan3_adj (x y : Option (Fin 3)) :
    fan3.Adj x y ↔ (wheelGraph 3).Adj x y ∧ s(x, y) ≠ s(some 0, some 2) := deleteEdge_adj _ _ _ _
/-- Decidable adjacency instance for `fan3`. -/
instance instDecidableRelFan3Adj : DecidableRel fan3.Adj :=
  fun x y ↦ decidable_of_iff _ (fan3_adj x y).symm
/-- Degree of `none` in `fan3` is `3`. -/
theorem fan3_degree_none : fan3.degree none = 3 := by decide
/-- Degree of `some 0` in `fan3` is `2`. -/
theorem fan3_degree_zero : fan3.degree (some 0) = 2 := by decide
/-- Degree of `some 1` in `fan3` is `3`. -/
theorem fan3_degree_one : fan3.degree (some 1) = 3 := by decide
/-- Degree of `some 2` in `fan3` is `2`. -/
theorem fan3_degree_two : fan3.degree (some 2) = 2 := by decide
private def wheel4DeleteSomeEquiv (i : Fin 4) :
    {x : Option (Fin 4) // x ≠ some i} ≃ Option (Fin 3) :=
  ⟨fun x ↦ match hx : x.1 with | none => none | some j => some ⟨(j - i).1 - 1, by
    have := fin_sub_ne_zero fun h ↦ x.2 (hx ▸ congrArg some h); have := (j - i).2; omega⟩,
  fun | none => ⟨none, by simp⟩
      | some k => ⟨some (i + ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩), fun h ↦ by
          have := congrArg Fin.val (add_eq_left.mp (Option.some.inj h)); simp at this⟩,
  by rintro ⟨(_ | j), h⟩ <;> [rfl; exact Subtype.ext (congrArg some (by
    have := fin_sub_ne_zero fun h0 ↦ h (congrArg some h0); have := (j - i).2; dsimp
    rw [show (⟨(j - i).1 - 1 + 1, by omega⟩ : Fin 4) = j - i from Fin.ext (by dsimp; omega),
      add_sub_cancel]))],
  by rintro (_ | ⟨k, _⟩) <;> [rfl; exact congrArg some (Fin.ext (by
    dsimp; rw [add_sub_cancel_left]; exact Nat.add_sub_cancel k 1))]⟩
private def wheel4DeleteSomeIso (i : Fin 4) (e : Sym2 (Option (Fin 4)))
    (he : ∀ x y : {u : Option (Fin 4) // u ≠ some i}, s(x.1, y.1) ≠ e) :
    deleteVertex (deleteEdge (wheelGraph 4) e) (some i) ≃g fan3 :=
  SimpleGraph.Iso.symm ⟨(wheel4DeleteSomeEquiv i).symm, fun {x y} ↦ by
    rw [deleteVertex_adj, deleteEdge_adj, and_iff_left (he _ _)]
    rcases x with _ | a <;> rcases y with _ | b
    · simp [wheel4DeleteSomeEquiv]
    · fin_cases b <;> simp [wheel4DeleteSomeEquiv, wheelGraph_adj_none_some]
    · fin_cases a <;> simp [wheel4DeleteSomeEquiv, wheelGraph_adj_some_none]
    · fin_cases a <;> fin_cases b <;> fin_cases i <;> dsimp [wheel4DeleteSomeEquiv] <;>
        simp only [wheelGraph_adj_some_some, cycleGraph_adj, fan3_adj] <;> decide⟩
/-- Deleting spoke `s(none, some i)` and vertex `some i` from `wheelGraph 4` yields `fan3`. -/
def deleteVertex_deleteEdge_wheel4_spoke_iso (i : Fin 4) :
    deleteVertex (deleteEdge (wheelGraph 4) s(none, some i)) (some i) ≃g fan3 :=
  wheel4DeleteSomeIso i s(none, some i) fun x y h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact y.2 h2; exact x.2 h1]
/-- Deleting rim edge `s(some i, some j)` and vertex `some i` from `wheelGraph 4` yields `fan3`. -/
def deleteVertex_deleteEdge_wheel4_rim_iso {i j : Fin 4} (_ : (cycleGraph 4).Adj i j) :
    deleteVertex (deleteEdge (wheelGraph 4) s(some i, some j)) (some i) ≃g fan3 :=
  wheel4DeleteSomeIso i s(some i, some j) fun x y h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact x.2 h1; exact y.2 h2]
private theorem two_le_degree_wheelGraph {n : ℕ} (v : Option (Fin (n + 3))) :
    2 ≤ (wheelGraph (n + 3)).degree v := match v with
  | none => by rw [wheelGraph_degree_none]; omega
  | some _ => by rw [wheelGraph_degree_some (by omega)]; omega
private theorem two_le_degree_deleteEdge_wheelGraph {n : ℕ}
    (e : Sym2 (Option (Fin (n + 3)))) (v : Option (Fin (n + 3))) :
    2 ≤ (deleteEdge (wheelGraph (n + 3)) e).degree v := by
  have h1 := degree_sub_one_le_deleteEdge (wheelGraph (n + 3)) e v
  rcases v with _ | i <;> [rw [wheelGraph_degree_none] at h1;
    rw [wheelGraph_degree_some (by omega)] at h1] <;> omega
/-- The hub `none` is Mutual-Failures-legal for Left in `wheelGraph (n + 3)`. -/
theorem mutualFailuresLeftLegal_wheelGraph_hub {n : ℕ} :
    MutualFailuresLeftLegal (wheelGraph (n + 3)) none :=
  mfLegal_of_two_le_deg _ two_le_degree_wheelGraph none
/-- The hub `none` is Classic-legal for Left in `wheelGraph (n + 3)`. -/
theorem classicLeftLegal_wheelGraph_hub {n : ℕ} : ClassicLeftLegal (wheelGraph (n + 3)) none :=
  ((mutualFailuresLeftLegal_iff _ _).mp mutualFailuresLeftLegal_wheelGraph_hub).2
/-- Every vertex `v` is Classic-legal for Left in `deleteEdge (wheelGraph (n + 3)) e`. -/
theorem classicLeftLegal_deleteEdge_wheelGraph {n : ℕ} (e : Sym2 (Option (Fin (n + 3))))
    (v : Option (Fin (n + 3))) : ClassicLeftLegal (deleteEdge (wheelGraph (n + 3)) e) v :=
  ((mutualFailuresLeftLegal_iff _ _).mp (mfLegal_of_two_le_deg _
    (two_le_degree_deleteEdge_wheelGraph e) v)).2
/-- Every vertex `v` is Mutual-Failures-legal for Left in `deleteEdge (wheelGraph (n + 4)) e`. -/
theorem mutualFailuresLeftLegal_deleteEdge_wheelGraph {n : ℕ} (e : Sym2 (Option (Fin (n + 4))))
    (v : Option (Fin (n + 4))) : MutualFailuresLeftLegal (deleteEdge (wheelGraph (n + 4)) e) v :=
  mfLegal_of_two_le_deg _ (two_le_degree_deleteEdge_wheelGraph (n := n + 1) e) v
/-- In `deleteEdge (wheelGraph (n + 4)) e`, the hub `none` is Mutual-Failures-legal for Left. -/
theorem mutualFailuresLeftLegal_deleteEdge_wheelGraph_hub {n : ℕ}
    (e : Sym2 (Option (Fin (n + 4)))) :
    MutualFailuresLeftLegal (deleteEdge (wheelGraph (n + 4)) e) none :=
  mutualFailuresLeftLegal_deleteEdge_wheelGraph e none
/-- In `deleteEdge (wheelGraph 4) e`, every rim vertex `some i` is Classic-legal for Left. -/
theorem classicLeftLegal_deleteEdge_wheel4_some {i : Fin 4} (e : Sym2 (Option (Fin 4))) :
    ClassicLeftLegal (deleteEdge (wheelGraph 4) e) (some i) :=
  classicLeftLegal_deleteEdge_wheelGraph (n := 1) e (some i)
end WheelGraph

/-! ### 4. Complete graphs -/
section CompleteGraph
private theorem completeGraph_degree {n : ℕ} (i : Fin n) :
    (completeGraph (Fin n)).degree i = n - 1 := by
  rw [SimpleGraph.complete_graph_degree, Fintype.card_fin]
/-- Deleting any vertex `v` from `completeGraph (Fin (n + 1))` yields `completeGraph (Fin n)`. -/
noncomputable def deleteVertexCompleteIso (n : ℕ) (v : Fin (n + 1)) :
    deleteVertex (completeGraph (Fin (n + 1))) v ≃g completeGraph (Fin n) :=
  ⟨Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl]), by
    simp [deleteVertex_adj, Subtype.ext_iff]⟩
/-- Deleting edge `s(a, b)` and vertex `a` from `completeGraph (Fin (n + 1))` yields `K_n`. -/
noncomputable def deleteVertex_deleteEdge_completeIso {n : ℕ} {a b : Fin (n + 1)} (_ : a ≠ b) :
    deleteVertex (deleteEdge (completeGraph (Fin (n + 1))) s(a, b)) a ≃g completeGraph (Fin n) :=
  ⟨Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl]), by
    rintro ⟨x, _⟩ ⟨y, _⟩; simp [deleteVertex_adj, deleteEdge_adj]; tauto⟩
private theorem exists_fourth_fin4 (a b c : Fin 4) : ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  revert a b c; decide
/-- Deleting edge `s(a, b)` and a third vertex `c` from `completeGraph (Fin 4)` yields `P_3`. -/
noncomputable def deleteVertex_deleteEdge_complete4_iso {a b c : Fin 4}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    deleteVertex (deleteEdge (completeGraph (Fin 4)) s(a, b)) c ≃g pathGraph 3 :=
  let hd := (exists_fourth_fin4 a b c).choose_spec
  let f : Fin 3 → {x : Fin 4 // x ≠ c}
    | 0 => ⟨a, hca.symm⟩ | 1 => ⟨_, hd.2.2⟩ | 2 => ⟨b, hcb.symm⟩
  SimpleGraph.Iso.symm ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp [f, hab, hab.symm, hd.1, hd.1.symm,
      hd.2.1, hd.2.1.symm] at hxy ⊢, by simp [Fintype.card_subtype_compl]⟩), fun {x y} ↦ by
    fin_cases x <;> fin_cases y <;> simp [f, deleteVertex_adj, deleteEdge_adj, pathGraph_adj, hab,
      hab.symm, hd.1, hd.1.symm, hd.2.1, hd.2.1.symm]⟩
private theorem two_le_degree_deleteEdge_completeGraph {n : ℕ}
    (e : Sym2 (Fin (n + 4))) (v : Fin (n + 4)) :
    2 ≤ (deleteEdge (completeGraph (Fin (n + 4))) e).degree v := by
  have h := degree_sub_one_le_deleteEdge (completeGraph (Fin (n + 4))) e v
  rw [completeGraph_degree] at h; omega
/-- Every vertex in `completeGraph (Fin (n + 3))` is Mutual-Failures-legal for Left. -/
theorem mutualFailuresLeftLegal_completeGraph {n : ℕ} (i : Fin (n + 3)) :
    MutualFailuresLeftLegal (completeGraph (Fin (n + 3))) i :=
  mfLegal_of_two_le_deg _ (fun _ ↦ by rw [completeGraph_degree]; omega) i
/-- Every vertex in `completeGraph (Fin (n + 3))` is Classic-legal for Left. -/
theorem classicLeftLegal_completeGraph {n : ℕ} (i : Fin (n + 3)) :
    ClassicLeftLegal (completeGraph (Fin (n + 3))) i :=
  ((mutualFailuresLeftLegal_iff _ _).mp (mutualFailuresLeftLegal_completeGraph i)).2
/-- Every vertex in `completeGraph (Fin (n + 3))` is Forbidden-Leaf-legal for Left. -/
theorem forbiddenLeafLeftLegal_completeGraph {n : ℕ} (i : Fin (n + 3)) :
    ForbiddenLeafLeftLegal (completeGraph (Fin (n + 3))) i :=
  flLegal_of_two_le_deg _ (fun _ ↦ by rw [completeGraph_degree]; omega) i
/-- In `completeGraph (Fin (n + 3))`, an edge `s(a, b)` is Classic-legal for Right iff `a ≠ b`. -/
theorem classicRightLegal_completeGraph_iff {n : ℕ} (a b : Fin (n + 3)) :
    ClassicRightLegal (completeGraph (Fin (n + 3))) s(a, b) ↔ a ≠ b := by
  simp [classicRightLegal_mk_iff]
/-- Every vertex `v` is Mutual-Failures-legal in `deleteEdge (completeGraph (Fin (n + 4))) e`. -/
theorem mutualFailuresLeftLegal_deleteEdge_completeGraph {n : ℕ} (e : Sym2 (Fin (n + 4)))
    (v : Fin (n + 4)) : MutualFailuresLeftLegal (deleteEdge (completeGraph (Fin (n + 4))) e) v :=
  mfLegal_of_two_le_deg _ (two_le_degree_deleteEdge_completeGraph e) v
/-- Every vertex `v` is Classic-legal for Left in `deleteEdge (completeGraph (Fin (n + 4))) e`. -/
theorem classicLeftLegal_deleteEdge_completeGraph {n : ℕ} (e : Sym2 (Fin (n + 4)))
    (v : Fin (n + 4)) : ClassicLeftLegal (deleteEdge (completeGraph (Fin (n + 4))) e) v :=
  ((mutualFailuresLeftLegal_iff _ _).mp (mutualFailuresLeftLegal_deleteEdge_completeGraph e v)).2
/-- Every vertex `v` is Forbidden-Leaf-legal in `deleteEdge (completeGraph (Fin (n + 4))) e`. -/
theorem forbiddenLeafLeftLegal_deleteEdge_completeGraph {n : ℕ} (e : Sym2 (Fin (n + 4)))
    (v : Fin (n + 4)) : ForbiddenLeafLeftLegal (deleteEdge (completeGraph (Fin (n + 4))) e) v :=
  flLegal_of_two_le_deg _ (two_le_degree_deleteEdge_completeGraph e) v
end CompleteGraph

/-! ### 5. Base evaluations -/
section BaseEvaluations
private theorem connected_pathGraph_add_one (n : ℕ) : (pathGraph (n + 1)).Connected := ⟨fun x y ↦ by
  have h0 : ∀ k (hk : k < n + 1), (pathGraph (n + 1)).Reachable 0 ⟨k, hk⟩ := fun k ↦ Nat.rec
    (fun _ ↦ .rfl) (fun _ ih _ ↦ (ih (by omega)).trans (Adj.reachable (pathGraph_adj.mpr
      (.inl rfl)))) k
  exact (h0 x.1 x.2).symm.trans (h0 y.1 y.2)⟩
private theorem mutualFailuresGame_empty {V : Type*} [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    mutualFailuresGame G = 0 := by
  let _ := Fintype.ofFinite G.ConnectedComponent
  have : IsEmpty G.ConnectedComponent := ⟨fun c ↦ c.ind isEmptyElim⟩
  rw [mutualFailuresGame_def, mutualFailuresPGame_def, mk_pgameSum, Fintype.sum_empty]
private theorem not_cl_complete_le2 {n : ℕ} (hn : n ≤ 2) (v : Fin n) :
    ¬ ClassicLeftLegal (completeGraph (Fin n)) v := fun hv ↦ by
  rw [classicLeftLegal_iff] at hv; obtain ⟨w, hw⟩ := not_forall_not.mp hv.1
  have := hv.2 w hw; rw [completeGraph_degree] at this; omega
private theorem not_cr_complete_le2 {n : ℕ} (hn : n ≤ 2) (e : Sym2 (Fin n)) :
    ¬ ClassicRightLegal (completeGraph (Fin n)) e :=
  Sym2.ind (fun a b he ↦ by rw [classicRightLegal_mk_iff, completeGraph_degree] at he; omega) e
private def deleteEdge_complete3_iso {a b : Fin 3} (hab : a ≠ b) :
    deleteEdge (completeGraph (Fin 3)) s(a, b) ≃g pathGraph 3 :=
  have hadj : (cycleGraph 3).Adj a b := SimpleGraph.cycleGraph_three_eq_top.symm ▸ hab
  let e : completeGraph (Fin 3) ≃g cycleGraph 3 :=
    ⟨Equiv.refl _, by simp [SimpleGraph.cycleGraph_three_eq_top]⟩
  (deleteEdgeCongr e (by simp [e])).trans (deleteEdgeCycleIso 0 hadj)
private theorem classic_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hL : ∀ v, ¬ ClassicLeftLegal G v) (hR : ∀ e, ¬ ClassicRightLegal G e) :
    classicGame G = 0 :=
  (classicGame_eq_ofLists _ (fun v h ↦ absurd h (hL v)) (by simp)
    (fun e h ↦ absurd h (hR e)) (by simp)).trans Game.ofLists_nil_nil
private theorem fl_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hL : ∀ v, ¬ ForbiddenLeafLeftLegal G v)
    (hR : ∀ e, ¬ ForbiddenLeafRightLegal G e) : forbiddenLeafGame G = 0 :=
  (forbiddenLeafGame_eq_ofLists _ (fun v h ↦ absurd h (hL v)) (by simp)
    (fun e h ↦ absurd h (hR e)) (by simp)).trans Game.ofLists_nil_nil
private theorem mf_zero {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hL : ∀ v, ¬ MutualFailuresLeftLegal G v)
    (hR : ∀ e, ¬ ClassicRightLegal G e) : mutualFailuresGame G = 0 :=
  (mutualFailuresGame_eq_ofLists _ hc (fun v h ↦ absurd h (hL v)) (by simp)
    (fun e h ↦ absurd h (hR e)) (by simp)).trans Game.ofLists_nil_nil
private theorem fl_star {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v₀ : V} (hv₀ : ForbiddenLeafLeftLegal G v₀)
    (hL : ∀ v, ForbiddenLeafLeftLegal G v → forbiddenLeafGame (deleteVertex G v) = 0)
    {e₀ : Sym2 V} (he₀ : ForbiddenLeafRightLegal G e₀)
    (hR : ∀ e, ForbiddenLeafRightLegal G e → forbiddenLeafGame (deleteEdge G e) = 0) :
    forbiddenLeafGame G = Game.star :=
  (forbiddenLeafGame_eq_ofLists _ (fun v hv ↦ by simp [hL v hv])
    (fun _ h ↦ ⟨v₀, hv₀, by rw [hL v₀ hv₀, List.mem_singleton.mp h]⟩) (fun e he ↦ by simp [hR e he])
    (fun _ h ↦ ⟨e₀, he₀, by rw [hR e₀ he₀, List.mem_singleton.mp h]⟩)).trans Game.ofLists_zero_zero
private theorem mf_star {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {v₀ : V} (hv₀ : MutualFailuresLeftLegal G v₀)
    (hL : ∀ v, MutualFailuresLeftLegal G v → mutualFailuresGame (deleteVertex G v) = 0)
    {e₀ : Sym2 V} (he₀ : ClassicRightLegal G e₀)
    (hR : ∀ e, ClassicRightLegal G e → mutualFailuresGame (deleteEdge G e) = 0) :
    mutualFailuresGame G = Game.star :=
  (mutualFailuresGame_eq_ofLists _ hc (fun v hv ↦ by simp [hL v hv])
    (fun _ h ↦ ⟨v₀, hv₀, by rw [hL v₀ hv₀, List.mem_singleton.mp h]⟩) (fun e he ↦ by simp [hR e he])
    (fun _ h ↦ ⟨e₀, he₀, by rw [hR e₀ he₀, List.mem_singleton.mp h]⟩)).trans Game.ofLists_zero_zero
private theorem up_add_star_eq_ofLists :
    (Game.up : Game) + Game.star = Game.ofLists [0, Game.star] [0] := by
  have iU : PGame.up.LeftMoves := PUnit.unit; have iS : PGame.star.LeftMoves := PUnit.unit
  have jU : PGame.up.RightMoves := PUnit.unit; have jS : PGame.star.RightMoves := PUnit.unit
  have hL₁ (i) : Game.mk (PGame.up.moveLeft i + PGame.star) = Game.star := by
    rw [show PGame.up.moveLeft _ = 0 from rfl, Game.mk_add, Game.mk_zero, zero_add, Game.mk_star]
  have hL₂ (i) : Game.mk (PGame.up + PGame.star.moveLeft i) = Game.up := by
    rw [PGame.star_moveLeft, Game.mk_add, Game.mk_zero, add_zero, Game.mk_up]
  have hR₁ (j) : Game.mk (PGame.up.moveRight j + PGame.star) = 0 := by
    rw [show PGame.up.moveRight _ = PGame.star from rfl, Game.mk_add, Game.mk_star,
      Game.star_add_star]
  have hR₂ (j) : Game.mk (PGame.up + PGame.star.moveRight j) = Game.up := by
    rw [PGame.star_moveRight, Game.mk_add, Game.mk_zero, add_zero, Game.mk_up]
  have hUS : (Game.up : Game) + Game.star = Game.ofLists [Game.star, Game.up] [0, Game.up] := by
    conv_lhs => rw [← Game.mk_up, ← Game.mk_star, ← Game.mk_add]
    refine Game.mk_eq_ofLists
      (PGame.forall_leftMoves_add.mpr ⟨fun i ↦ by rw [PGame.add_moveLeft_inl, hL₁ i]; simp,
        fun i ↦ by rw [PGame.add_moveLeft_inr, hL₂ i]; simp⟩)
      (fun _ hg ↦ (List.mem_cons.mp hg).elim
        (fun h ↦ ⟨PGame.toLeftMovesAdd.symm (.inl iU), by rw [h, PGame.add_moveLeft_inl, hL₁]⟩)
        (fun h ↦ ⟨PGame.toLeftMovesAdd.symm (.inr iS),
          by rw [List.mem_singleton.mp h, PGame.add_moveLeft_inr, hL₂]⟩))
      (PGame.forall_rightMoves_add.mpr ⟨fun j ↦ by rw [PGame.add_moveRight_inl, hR₁ j]; simp,
        fun j ↦ by rw [PGame.add_moveRight_inr, hR₂ j]; simp⟩)
      (fun _ hg ↦ (List.mem_cons.mp hg).elim
        (fun h ↦ ⟨PGame.toRightMovesAdd.symm (.inl jU), by rw [h, PGame.add_moveRight_inl, hR₁]⟩)
        (fun h ↦ ⟨PGame.toRightMovesAdd.symm (.inr jS),
          by rw [List.mem_singleton.mp h, PGame.add_moveRight_inr, hR₂]⟩))
  have hstar_le : Game.star ≤ Game.ofLists [0, Game.star] [0] := by
    rw [← Game.ofLists_zero_zero, Game.ofLists_le_ofLists_iff]
    exact ⟨fun _ hx ↦ List.mem_singleton.mp hx ▸ Game.not_ofLists_le_of_mem_left (by simp),
      fun _ hy ↦ by
        rw [List.mem_singleton.mp hy, Game.ofLists_zero_zero]; exact Game.not_zero_le_star⟩
  refine hUS.trans (le_antisymm (Game.ofLists_le_ofLists_iff.mpr ⟨fun _ hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ h ▸ Game.not_ofLists_le_of_mem_left (by simp))
        (fun h k ↦ Game.not_star_le_upSum_of_pos (by decide : 1 ≤ 1)
          (by simpa using hstar_le.trans (List.mem_singleton.mp h ▸ k))),
      fun _ hy ↦ List.mem_singleton.mp hy ▸ Game.not_le_ofLists_of_mem_right (by simp)⟩)
    (Game.ofLists_le_ofLists_iff.mpr ⟨fun _ hx ↦ (List.mem_cons.mp hx).elim
      (fun h k ↦ Game.not_ofLists_le_of_mem_left (by simp) ((h ▸ k).trans Game.zero_lt_up.le))
      (fun h ↦ List.mem_singleton.mp h ▸ Game.not_ofLists_le_of_mem_left (by simp)),
      fun _ hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ Game.not_le_ofLists_of_mem_right
        (by simp)) (fun h k ↦ Game.not_le_ofLists_of_mem_right (by simp)
          (Game.zero_lt_up.le.trans (List.mem_singleton.mp h ▸ k)))⟩))
/-- For `n ≤ 2`, `classicGame (pathGraph n) = 0`. -/
theorem classicGame_pathGraph_le_two {n : ℕ} (hn : n ≤ 2) : classicGame (pathGraph n) = 0 :=
  classic_zero _ (fun v hv ↦ by have := (classicLeftLegal_pathGraph_iff v).mp hv; omega)
    (Sym2.ind fun a b he ↦ by have := (classicRightLegal_pathGraph_mk_iff a b).mp he; omega)
/-- `classicGame (pathGraph 3) = 1`. -/
theorem classicGame_pathGraph_three : classicGame (pathGraph 3) = 1 :=
  (classicGame_eq_ofLists _ (fun _ hv ↦ by
      rcases classicLeftLegal_pathGraph_deleteVertex hv with ⟨_, h⟩ | ⟨_, _, _, _, _, _⟩ <;>
        [simp [h, classicGame_pathGraph_le_two (n := 2) (by decide)]; omega])
    (fun _ hg ↦ ⟨0, (classicLeftLegal_pathGraph_iff 0).mpr ⟨by omega, .inl rfl⟩,
      (classicGame_congr (deleteVertexPathZeroIso 2)).trans
        ((classicGame_pathGraph_le_two (by decide)).trans (List.mem_singleton.mp hg).symm)⟩)
    (fun _ he ↦ by obtain ⟨_, _, _, _, _, _⟩ := classicRightLegal_pathGraph_deleteEdge he; omega)
    (by simp)).trans Game.ofLists_zero_nil
/-- `classicGame (pathGraph 4) = Game.ofLists [1] [0]`. -/
theorem classicGame_pathGraph_four : classicGame (pathGraph 4) = Game.ofLists [1] [0] :=
  classicGame_eq_ofLists _ (fun _ hv ↦ by
      rcases classicLeftLegal_pathGraph_deleteVertex hv with ⟨_, h⟩ | ⟨_, _, _, _, _, _⟩ <;>
        [simp [h, classicGame_pathGraph_three]; omega])
    (fun _ hg ↦ ⟨0, (classicLeftLegal_pathGraph_iff 0).mpr ⟨by omega, .inl rfl⟩,
      (classicGame_congr (deleteVertexPathZeroIso 3)).trans
        (classicGame_pathGraph_three.trans (List.mem_singleton.mp hg).symm)⟩)
    (fun _ he ↦ by obtain ⟨a, b, _, _, _, h⟩ := classicRightLegal_pathGraph_deleteEdge he
                   simp [h, classicGame_pathGraph_le_two (by omega : a ≤ 2),
                     classicGame_pathGraph_le_two (by omega : b ≤ 2)])
    (fun _ hg ↦ ⟨s(1, 2), (classicRightLegal_pathGraph_mk_iff 1 2).mpr (.inl (by decide)),
      List.mem_singleton.mp hg ▸ ((classicGame_congr (deleteEdgePathIso 1 1)).trans
        (classicGame_sum _ _)).trans
        (by rw [classicGame_pathGraph_le_two (by decide), zero_add])⟩)
/-- For `n ≤ 2`, `classicGame (completeGraph (Fin n)) = 0`. -/
theorem classicGame_completeGraph_one_two {n : ℕ} (hn : n ≤ 2) :
    classicGame (completeGraph (Fin n)) = 0 :=
  classic_zero _ (not_cl_complete_le2 hn) (not_cr_complete_le2 hn)
/-- For `n ≤ 3`, `forbiddenLeafGame (pathGraph n) = 0`. -/
theorem forbiddenLeafGame_pathGraph_le_three {n : ℕ} (hn : n ≤ 3) :
    forbiddenLeafGame (pathGraph n) = 0 :=
  fl_zero _ (fun v hv ↦ by have := (forbiddenLeafLeftLegal_pathGraph_iff v).mp hv; omega)
    (Sym2.ind fun a b he ↦ by
      have := (classicRightLegal_pathGraph_mk_iff a b).mp
        ((forbiddenLeafRightLegal_iff _ _).mp he); omega)
private theorem fl_path_de_zero {n : ℕ} (hn : n ≤ 5) {e : Sym2 (Fin n)}
    (he : ForbiddenLeafRightLegal (pathGraph n) e) :
    forbiddenLeafGame (deleteEdge (pathGraph n) e) = 0 := by
  obtain ⟨a, b, _, _, _, h⟩ := forbiddenLeafRightLegal_pathGraph_deleteEdge he
  simp [h, forbiddenLeafGame_pathGraph_le_three (by omega : a ≤ 3),
    forbiddenLeafGame_pathGraph_le_three (by omega : b ≤ 3)]
/-- `forbiddenLeafGame (pathGraph 4) = -1`. -/
theorem forbiddenLeafGame_pathGraph_four : forbiddenLeafGame (pathGraph 4) = -1 :=
  (forbiddenLeafGame_eq_ofLists _
    (fun v hv ↦ by have := (forbiddenLeafLeftLegal_pathGraph_iff v).mp hv; omega) (by simp)
    (fun _ he ↦ List.mem_singleton.mpr (fl_path_de_zero (by decide) he))
    (fun _ hg ↦ ⟨s(1, 2), (forbiddenLeafRightLegal_iff _ _).mpr
        ((classicRightLegal_pathGraph_mk_iff 1 2).mpr (.inl (by decide))),
      List.mem_singleton.mp hg ▸ ((forbiddenLeafGame_congr (deleteEdgePathIso 1 1)).trans
        (forbiddenLeafGame_sum _ _)).trans
        (by rw [forbiddenLeafGame_pathGraph_le_three (by decide), zero_add])⟩)).trans
    Game.ofLists_nil_zero
/-- `forbiddenLeafGame (pathGraph 5) = Game.star`. -/
theorem forbiddenLeafGame_pathGraph_five : forbiddenLeafGame (pathGraph 5) = Game.star :=
  fl_star _ (v₀ := 2) ((forbiddenLeafLeftLegal_pathGraph_iff 2).mpr (by decide)) (fun _ hv ↦ by
      obtain ⟨a, b, _, _, _, h⟩ := forbiddenLeafLeftLegal_pathGraph_deleteVertex hv; simp [h,
        forbiddenLeafGame_pathGraph_le_three (by omega : a ≤ 3),
        forbiddenLeafGame_pathGraph_le_three (by omega : b ≤ 3)])
    ((forbiddenLeafRightLegal_iff _ _).mpr
      ((classicRightLegal_pathGraph_mk_iff 1 2).mpr (.inl (by decide))))
    (fun _ ↦ fl_path_de_zero (by decide))
/-- For `n ≤ 2`, `forbiddenLeafGame (completeGraph (Fin n)) = 0`. -/
theorem forbiddenLeafGame_completeGraph_le_two {n : ℕ} (hn : n ≤ 2) :
    forbiddenLeafGame (completeGraph (Fin n)) = 0 :=
  fl_zero _ (fun v hv ↦ not_cl_complete_le2 hn v hv.classicLeftLegal)
    (fun e he ↦ not_cr_complete_le2 hn e ((forbiddenLeafRightLegal_iff _ _).mp he))
/-- `forbiddenLeafGame (completeGraph (Fin 3)) = Game.star`. -/
theorem forbiddenLeafGame_completeGraph_three :
    forbiddenLeafGame (completeGraph (Fin 3)) = Game.star :=
  fl_star (completeGraph (Fin 3)) (forbiddenLeafLeftLegal_completeGraph 0) (fun v _ ↦
      (forbiddenLeafGame_congr (deleteVertexCompleteIso 2 v)).trans
        (forbiddenLeafGame_completeGraph_le_two (by decide)))
    ((forbiddenLeafRightLegal_iff _ _).mpr
      ((classicRightLegal_completeGraph_iff 0 1).mpr (by decide)))
    (Sym2.ind fun a b he ↦ (forbiddenLeafGame_congr (deleteEdge_complete3_iso
      ((classicRightLegal_completeGraph_iff a b).mp
        ((forbiddenLeafRightLegal_iff _ _).mp he)))).trans
      (forbiddenLeafGame_pathGraph_le_three (by decide)))
/-- For `n ≤ 3`, `mutualFailuresGame (pathGraph n) = 0`. -/
theorem mutualFailuresGame_pathGraph_le_three {n : ℕ} (hn : n ≤ 3) :
    mutualFailuresGame (pathGraph n) = 0 := match n with
  | 0 => mutualFailuresGame_empty _
  | m + 1 => mf_zero _ (connected_pathGraph_add_one m)
      (fun v hv ↦ by have := (mutualFailuresLeftLegal_pathGraph_iff v).mp hv; omega)
      (Sym2.ind fun a b he ↦ by have := (classicRightLegal_pathGraph_mk_iff a b).mp he; omega)
private theorem mf_path_de_zero {n : ℕ} (hn : n ≤ 5) {e : Sym2 (Fin n)}
    (he : ClassicRightLegal (pathGraph n) e) :
    mutualFailuresGame (deleteEdge (pathGraph n) e) = 0 := by
  obtain ⟨a, b, _, _, _, h⟩ := mutualFailuresRightLegal_pathGraph_deleteEdge he
  simp [h, mutualFailuresGame_pathGraph_le_three (by omega : a ≤ 3),
    mutualFailuresGame_pathGraph_le_three (by omega : b ≤ 3)]
/-- `mutualFailuresGame (pathGraph 4) = Game.star`. -/
theorem mutualFailuresGame_pathGraph_four : mutualFailuresGame (pathGraph 4) = Game.star :=
  mf_star _ (connected_pathGraph_add_one 3)
    ((mutualFailuresLeftLegal_pathGraph_iff 0).mpr ⟨by omega,
      .inl rfl⟩) (fun _ hv ↦ by
      rcases mutualFailuresLeftLegal_pathGraph_deleteVertex hv with ⟨_, h⟩ | ⟨_, _, _, _, _, _⟩ <;>
        [rw [h, mutualFailuresGame_pathGraph_le_three (by decide)]; omega])
    ((classicRightLegal_pathGraph_mk_iff 1 2).mpr (.inl (by decide)))
    (fun _ ↦ mf_path_de_zero (by decide))
/-- `mutualFailuresGame (pathGraph 5) = Game.up + Game.star`. -/
theorem mutualFailuresGame_pathGraph_five :
    mutualFailuresGame (pathGraph 5) = Game.up + Game.star :=
  (mutualFailuresGame_eq_ofLists _ (connected_pathGraph_add_one 4) (fun _ hv ↦ by
      rcases mutualFailuresLeftLegal_pathGraph_deleteVertex hv with ⟨_, h⟩ | ⟨a, b, _, _, _, h⟩
      · simp [h, mutualFailuresGame_pathGraph_four]
      · simp [h, mutualFailuresGame_pathGraph_le_three (by omega : a ≤ 3),
          mutualFailuresGame_pathGraph_le_three (by omega : b ≤ 3)])
    (fun _ hg ↦ (List.mem_cons.mp hg).elim
      (fun h ↦ ⟨2, (mutualFailuresLeftLegal_pathGraph_iff 2).mpr
        ⟨by omega, .inr (.inr (by decide))⟩, h ▸ ((mutualFailuresGame_congr
          (deleteVertexPathMidIso 2 2)).trans (mutualFailuresGame_sum _ _)).trans
          (by rw [mutualFailuresGame_pathGraph_le_three (by decide), zero_add])⟩)
      (fun h ↦ ⟨0, (mutualFailuresLeftLegal_pathGraph_iff 0).mpr ⟨by omega, .inl rfl⟩,
        (mutualFailuresGame_congr (deleteVertexPathZeroIso 4)).trans
          (mutualFailuresGame_pathGraph_four.trans (List.mem_singleton.mp h).symm)⟩))
    (fun _ he ↦ List.mem_singleton.mpr (mf_path_de_zero (by decide) he))
    (fun _ hg ↦ ⟨s(1, 2), (classicRightLegal_pathGraph_mk_iff 1 2).mpr (.inl (by decide)),
      List.mem_singleton.mp hg ▸ ((mutualFailuresGame_congr (deleteEdgePathIso 1 2)).trans
        (mutualFailuresGame_sum _ _)).trans (by rw [mutualFailuresGame_pathGraph_le_three
          (by decide), mutualFailuresGame_pathGraph_le_three (by decide), zero_add])⟩)).trans
    up_add_star_eq_ofLists.symm
/-- For `n ≤ 2`, `mutualFailuresGame (completeGraph (Fin n)) = 0`. -/
theorem mutualFailuresGame_completeGraph_le_two {n : ℕ} (hn : n ≤ 2) :
    mutualFailuresGame (completeGraph (Fin n)) = 0 := match n with
  | 0 => mutualFailuresGame_empty _
  | _ + 1 => mf_zero _ SimpleGraph.connected_top
      (fun v hv ↦ not_cl_complete_le2 hn v ((mutualFailuresLeftLegal_iff _ _).mp hv).2)
      (not_cr_complete_le2 hn)
/-- `mutualFailuresGame (completeGraph (Fin 3)) = Game.star`. -/
theorem mutualFailuresGame_completeGraph_three :
    mutualFailuresGame (completeGraph (Fin 3)) = Game.star :=
  mf_star (completeGraph (Fin 3)) SimpleGraph.connected_top
    (mutualFailuresLeftLegal_completeGraph 0) (fun v _ ↦ (mutualFailuresGame_congr
      (deleteVertexCompleteIso 2 v)).trans (mutualFailuresGame_completeGraph_le_two (by decide)))
    ((classicRightLegal_completeGraph_iff 0 1).mpr (by decide)) (Sym2.ind fun a b he ↦
      (mutualFailuresGame_congr (deleteEdge_complete3_iso
        ((classicRightLegal_completeGraph_iff a b).mp he))).trans
        (mutualFailuresGame_pathGraph_le_three (by decide)))
end BaseEvaluations

end Papers.arxiv_2101_01630
