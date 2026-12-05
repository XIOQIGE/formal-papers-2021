module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "Generalized Turán problems
   for $K_{2,t}$", arXiv:2107.10610, https://arxiv.org/abs/2107.10610, DOI:
   https://doi.org/10.37236/10588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_10610.NiceTreesGlue

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Girth-6 Book Counterexamples (`arxiv-2107.10610`)

Formalizes the parameterized girth-6 book graph `girth6Book` (every distinct pair has $\le 1$
common neighbor, hence $K_{2,t}$-free for all $t \ge 2$) and explicit counterexamples refuting
the literal statements of Theorems 1.1 and 2.1 ($\ell = 1$ and $\ell = 2$) and Corollary 2.2 in
Dániel Gerbner, *Generalized Turán problems for $K_{2,t}$* (`arXiv:2107.10610v1`) under standard
Lean axioms.

## Main declarations (`Papers.arxiv_2107_10610`)

* `Girth6BookVertex`, `girth6BookVertexEquiv`, `girth6Book`, `girth6Book_def`,
  `free_completeBipartiteGraph_two_girth6Book`.
* `treeCounterex8`, `treeCounterex8_def`, `isPaperNiceTree_treeCounterex8`,
  `not_isFurediGood_treeCounterex8`.
* `treeCounterex6`, `treeCounterex6_def`, `isPaperNiceTree_treeCounterex6`,
  `not_eventually_pinnedCopyCount_le_treeCounterex6`.
* `isPaperNiceTree_pathGraph_four`, `not_eventually_pinnedCopyCount_le_pathGraph_four`.
* `glueGraph_path3_treeCounterex6_iso`, `not_isFurediGood_glueGraph_path3_treeCounterex6`.
-/

public section

noncomputable section

open Filter Finset Function SimpleGraph
open scoped Asymptotics Topology

namespace Papers.arxiv_2107_10610

private lemma labelledCopyCount_eq_nat_card {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) (G : SimpleGraph V) : G.labelledCopyCount H = Nat.card (H.Copy G) := by
  classical
  rw [labelledCopyCount, Fintype.card_eq_nat_card]

private lemma card_aut_pos_local {W : Type*} [Finite W] (H : SimpleGraph W) :
    0 < Nat.card (H ≃g H) := by
  have : Finite (H ≃g H) :=
    Finite.of_injective RelIso.toEquiv fun _ _ h ↦ by ext x; exact Equiv.congr_fun h x
  exact Nat.card_pos

private lemma card_ne_pair (m : ℕ) : Nat.card {p : Fin m × Fin m // p.1 ≠ p.2} = m * (m - 1) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2) =
      Finset.univ \ Finset.univ.image (fun i : Fin m ↦ (i, i)) := by
    ext ⟨a, b⟩; simp [eq_comm]
  rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]

/-! ### Girth-6 Book Counterexamples Refuting Literal Theorems 1.1, 2.1, and Corollary 2.2 -/

section Counterexamples

/-- Vertex type of the parameterized girth-6 book graph: two hubs `hub1`, `hub2`, `a` leaves on
`hub1`, `b` leaves on `hub2`, and `m` vertex-disjoint length-`3` paths
`hub1 - path1 k - path2 k - hub2`. -/
inductive Girth6BookVertex (a b m : ℕ) where
  | hub1
  | hub2
  | leaf1 (i : Fin a)
  | leaf2 (j : Fin b)
  | path1 (k : Fin m)
  | path2 (k : Fin m)
  deriving DecidableEq

/-- Equivalence unpacking `Girth6BookVertex a b m` into standard finite sums. -/
def girth6BookVertexEquiv (a b m : ℕ) :
    Girth6BookVertex a b m ≃ (Bool ⊕ Fin a) ⊕ (Fin b ⊕ (Fin m ⊕ Fin m)) where
  toFun
    | .hub1 => .inl (.inl false)
    | .hub2 => .inl (.inl true)
    | .leaf1 i => .inl (.inr i)
    | .leaf2 j => .inr (.inl j)
    | .path1 k => .inr (.inr (.inl k))
    | .path2 k => .inr (.inr (.inr k))
  invFun
    | .inl (.inl false) => .hub1
    | .inl (.inl true) => .hub2
    | .inl (.inr i) => .leaf1 i
    | .inr (.inl j) => .leaf2 j
    | .inr (.inr (.inl k)) => .path1 k
    | .inr (.inr (.inr k)) => .path2 k
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ((b | _) | (_ | (_ | _)))
    · cases b <;> rfl
    all_goals rfl

instance instFintypeGirth6BookVertex (a b m : ℕ) : Fintype (Girth6BookVertex a b m) :=
  Fintype.ofEquiv _ (girth6BookVertexEquiv a b m).symm

/-- Cardinality of `Girth6BookVertex a b m`. -/
@[simp] theorem card_girth6BookVertex (a b m : ℕ) :
    Fintype.card (Girth6BookVertex a b m) = 2 + a + b + 2 * m := by
  rw [Fintype.card_congr (girth6BookVertexEquiv a b m)]
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]; omega

/-- Parameterized girth-6 book graph: two hubs `hub1, hub2` joined by `m` internally disjoint
length-`3` paths, with `a` pendant leaves on `hub1` and `b` pendant leaves on `hub2`. -/
def girth6Book (a b m : ℕ) : SimpleGraph (Girth6BookVertex a b m) where
  Adj u v := match u, v with
    | .hub1, .leaf1 _ | .leaf1 _, .hub1 => True
    | .hub2, .leaf2 _ | .leaf2 _, .hub2 => True
    | .hub1, .path1 _ | .path1 _, .hub1 => True
    | .hub2, .path2 _ | .path2 _, .hub2 => True
    | .path1 k₁, .path2 k₂ | .path2 k₁, .path1 k₂ => k₁ = k₂
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

/-- Definitional unfolding of adjacency in `girth6Book`. -/
theorem girth6Book_def (a b m : ℕ) (u v : Girth6BookVertex a b m) :
    (girth6Book a b m).Adj u v ↔ match u, v with
      | .hub1, .leaf1 _ | .leaf1 _, .hub1 => True
      | .hub2, .leaf2 _ | .leaf2 _, .hub2 => True
      | .hub1, .path1 _ | .path1 _, .hub1 => True
      | .hub2, .path2 _ | .path2 _, .hub2 => True
      | .path1 k₁, .path2 k₂ | .path2 k₁, .path1 k₂ => k₁ = k₂
      | _, _ => False := by
  unfold girth6Book; rfl

/-- Any two distinct vertices of `girth6Book a b m` share at most `1` common neighbor; hence
`girth6Book a b m` is $K_{2, t}$-free for every `t ≥ 2`. -/
theorem free_completeBipartiteGraph_two_girth6Book (a b m : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    (completeBipartiteGraph (Fin 2) (Fin t)).Free (girth6Book a b m) := by
  rintro ⟨f⟩
  have huv : f (.inl 0) ≠ f (.inl 1) := f.injective.ne (by simp)
  have hwne : f (.inr ⟨0, by omega⟩) ≠ f (.inr ⟨1, by omega⟩) :=
    f.injective.ne (by simp [Fin.ext_iff])
  have hu1 : (girth6Book a b m).Adj (f (.inl 0)) (f (.inr ⟨0, by omega⟩)) :=
    f.toHom.map_rel (by simp [completeBipartiteGraph_adj])
  have hv1 : (girth6Book a b m).Adj (f (.inl 1)) (f (.inr ⟨0, by omega⟩)) :=
    f.toHom.map_rel (by simp [completeBipartiteGraph_adj])
  have hu2 : (girth6Book a b m).Adj (f (.inl 0)) (f (.inr ⟨1, by omega⟩)) :=
    f.toHom.map_rel (by simp [completeBipartiteGraph_adj])
  have hv2 : (girth6Book a b m).Adj (f (.inl 1)) (f (.inr ⟨1, by omega⟩)) :=
    f.toHom.map_rel (by simp [completeBipartiteGraph_adj])
  generalize f (.inl 0) = u at huv hu1 hu2
  generalize f (.inl 1) = v at huv hv1 hv2
  generalize f (.inr ⟨0, by omega⟩) = w₁ at hwne hu1 hv1
  generalize f (.inr ⟨1, by omega⟩) = w₂ at hwne hu2 hv2
  rw [girth6Book_def] at hu1 hv1 hu2 hv2
  exact hwne (by cases u <;> cases v <;> cases w₁ <;> cases w₂ <;> simp_all)

private lemma free_map_girth6Book {a b m n t : ℕ} (ht : 2 ≤ t)
    (e : Girth6BookVertex a b m ↪ Fin n) :
    (completeBipartiteGraph (Fin 2) (Fin t)).Free ((girth6Book a b m).map e) := by
  refine (free_map_iff_of_forall_exists_adj ?_ _ e).mpr
    (free_completeBipartiteGraph_two_girth6Book a b m ht)
  rintro (i | j)
  · exact ⟨.inr ⟨0, by omega⟩, by simp [completeBipartiteGraph_adj]⟩
  · exact ⟨.inl 0, by simp [completeBipartiteGraph_adj]⟩

private lemma natCard_edgeSet_eq {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    Nat.card G.edgeSet = #G.edgeFinset := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ (G.mem_edgeFinset).symm)

/-- 8-vertex tree with hubs `0` (leaves `1, 2`) and `5` (leaves `6, 7`) joined by the length-3
path `0 - 3 - 4 - 5`. -/
def treeCounterex8 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromRel fun i j : Fin 8 ↦
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨ (i = 5 ∧ j = 7)

/-- Definitional unfolding of `treeCounterex8`. -/
theorem treeCounterex8_def :
    treeCounterex8 = SimpleGraph.fromRel fun i j : Fin 8 ↦
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
        (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨ (i = 5 ∧ j = 7) := by
  unfold treeCounterex8; rfl

private instance instDecidableRelTreeCounterex8 : DecidableRel treeCounterex8.Adj := by
  unfold treeCounterex8; infer_instance

private lemma treeCounterex8_adj_iff (i j : Fin 8) :
    treeCounterex8.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
      (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨ (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) ∨
      (i = 5 ∧ j = 7) ∨ (i = 7 ∧ j = 5) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma isTree_treeCounterex8 : treeCounterex8.IsTree := by
  rw [isTree_iff_connected_and_card, natCard_edgeSet_eq, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  refine ⟨⟨fun i j ↦ ?_⟩, by decide⟩
  have h0 : ∀ v : Fin 8, treeCounterex8.Reachable 0 v := fun v ↦ by
    have h03 : treeCounterex8.Reachable 0 3 := Adj.reachable (by decide)
    have h04 : treeCounterex8.Reachable 0 4 := h03.trans (Adj.reachable (by decide))
    have h05 : treeCounterex8.Reachable 0 5 := h04.trans (Adj.reachable (by decide))
    fin_cases v
    · exact .refl _
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact h03
    · exact h04
    · exact h05
    · exact h05.trans (Adj.reachable (by decide))
    · exact h05.trans (Adj.reachable (by decide))
  exact (h0 i).symm.trans (h0 j)

/-- `treeCounterex8` satisfies the paper's definition `IsPaperNiceTree` (`main.tex:193`). -/
theorem isPaperNiceTree_treeCounterex8 : IsPaperNiceTree treeCounterex8 := by
  rw [isPaperNiceTree_iff]
  refine ⟨isTree_treeCounterex8, by simp, fun v hv ↦ ?_⟩
  have h3 : (3 : Fin 8) ∈ greedyTreeA treeCounterex8 :=
    mem_greedyTreeA_of_degree_eq_two treeCounterex8 (by decide)
  have h4 : (4 : Fin 8) ∈ greedyTreeA treeCounterex8 :=
    mem_greedyTreeA_of_degree_eq_two treeCounterex8 (by decide)
  have h0 : (0 : Fin 8) ∈ greedyTreeA treeCounterex8 := by
    rw [← greedyTreeStep_greedyTreeA, mem_greedyTreeStep]
    refine Or.inr ⟨by decide, (Finset.card_le_card (t := {1, 2}) fun z hz ↦ ?_).trans (by decide)⟩
    obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
    have hne3 : z ≠ 3 := fun h ↦ hz2 (h ▸ h3)
    fin_cases z <;> first | decide | exact absurd rfl hne3 | exact absurd hz1 (by decide)
  have h5 : (5 : Fin 8) ∈ greedyTreeA treeCounterex8 := by
    rw [← greedyTreeStep_greedyTreeA, mem_greedyTreeStep]
    refine Or.inr ⟨by decide, (Finset.card_le_card (t := {6, 7}) fun z hz ↦ ?_).trans (by decide)⟩
    obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
    have hne4 : z ≠ 4 := fun h ↦ hz2 (h ▸ h4)
    fin_cases z <;> first | decide | exact absurd rfl hne4 | exact absurd hz1 (by decide)
  rw [mem_greedyTreeB] at hv
  fin_cases v <;>
    first
    | exact absurd h0 hv
    | exact absurd h3 hv
    | exact absurd h4 hv
    | exact absurd h5 hv
    | decide

/-- Disproof of literal Theorem 1.1 (`main.tex:195`): `treeCounterex8` is `IsPaperNiceTree` yet
not $t$-Füredi-good for any `t ≥ 2` (`ex(n, treeCounterex8, K_{2,t}) = Ω(n^5)` vs
`Θ(n^{9/2})` in `F(n, t)`). -/
theorem not_isFurediGood_treeCounterex8 {t : ℕ} (ht : 2 ≤ t) :
    ¬ IsFurediGood t treeCounterex8 := by
  intro hgood
  have htheta : (fun n : ℕ ↦ (generalizedExtremalNumber n treeCounterex8
      (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((9 : ℝ) / 2)) := by
    have h1 := ((isFurediGood_def t treeCounterex8).mp hgood).isBigO
    have h2 :=
      (copyCount_isTree_furediGraph_isTheta ht treeCounterex8 isTree_treeCounterex8).isBigO
    have hexp : ((Fintype.card (Fin 8) : ℝ) + 1) / 2 = (9 : ℝ) / 2 := by norm_num
    rw [hexp] at h2
    exact h1.trans h2
  obtain ⟨C, hC⟩ := htheta.bound
  let cAut : ℝ := Nat.card (treeCounterex8 ≃g treeCounterex8)
  have hcAut : 0 < cAut := Nat.cast_pos.mpr (card_aut_pos_local treeCounterex8)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn_big, hCn, hroot⟩ :=
    ((eventually_ge_atTop 20).and (hC.and (hlim.eventually
      (eventually_gt_atTop (32768 * cAut * (|C| + 1)))))).exists
  let m := (n - 2) / 4
  have hm2 : 4 ≤ m := by dsimp [m]; omega
  have hcard : Fintype.card (Girth6BookVertex m m m) ≤ n := by rw [card_girth6BookVertex]; omega
  let e : Girth6BookVertex m m m ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  let G := (girth6Book m m m).map e
  have hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G := free_map_girth6Book ht e
  let P := {p : Fin m × Fin m // p.1 ≠ p.2} × Fin m × {q : Fin m × Fin m // q.1 ≠ q.2}
  let mkFn (x : P) : Fin 8 → Girth6BookVertex m m m
    | ⟨0, _⟩ => .hub1
    | ⟨1, _⟩ => .leaf1 x.1.1.1
    | ⟨2, _⟩ => .leaf1 x.1.1.2
    | ⟨3, _⟩ => .path1 x.2.1
    | ⟨4, _⟩ => .path2 x.2.1
    | ⟨5, _⟩ => .hub2
    | ⟨6, _⟩ => .leaf2 x.2.2.1.1
    | ⟨7, _⟩ => .leaf2 x.2.2.1.2
  let mkCopy (x : P) : treeCounterex8.Copy (girth6Book m m m) :=
    { toHom :=
        { toFun := mkFn x
          map_rel' := by
            intro a b hab
            rw [treeCounterex8_adj_iff] at hab
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [mkFn, girth6Book_def] }
      injective' := by
        intro a b hab
        change mkFn x a = mkFn x b at hab
        have h12 : x.1.1.1 ≠ x.1.1.2 := x.1.2
        have h67 : x.2.2.1.1 ≠ x.2.2.1.2 := x.2.2.2
        fin_cases a <;> fin_cases b <;> simp [mkFn, h12, h12.symm, h67, h67.symm] at hab ⊢ }
  have hinj : Function.Injective mkCopy := by
    intro x₁ x₂ h
    have he (i : Fin 8) : mkFn x₁ i = mkFn x₂ i := DFunLike.congr_fun h i
    have h1 : x₁.1.1.1 = x₂.1.1.1 := by simpa [mkFn] using he 1
    have h2 : x₁.1.1.2 = x₂.1.1.2 := by simpa [mkFn] using he 2
    have h3 : x₁.2.1 = x₂.2.1 := by simpa [mkFn] using he 3
    have h6 : x₁.2.2.1.1 = x₂.2.2.1.1 := by simpa [mkFn] using he 6
    have h7 : x₁.2.2.1.2 = x₂.2.2.1.2 := by simpa [mkFn] using he 7
    rcases x₁ with ⟨⟨⟨a₁, b₁⟩, _⟩, k₁, ⟨⟨c₁, d₁⟩, _⟩⟩
    rcases x₂ with ⟨⟨⟨a₂, b₂⟩, _⟩, k₂, ⟨⟨c₂, d₂⟩, _⟩⟩
    dsimp only at h1 h2 h3 h6 h7; subst h1 h2 h3 h6 h7; rfl
  have hP_card : m ^ 3 * (m - 1) ^ 2 ≤ Nat.card P := by
    rw [Nat.card_prod, Nat.card_prod, card_ne_pair, Nat.card_fin]; exact le_of_eq (by ring)
  have hlab_ge : m ^ 3 * (m - 1) ^ 2 ≤ G.labelledCopyCount treeCounterex8 := by
    have _ : Finite (treeCounterex8.Copy (girth6Book m m m)) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have hno_iso : ∀ w : Fin 8, ∃ w', treeCounterex8.Adj w w' := by decide
    rw [labelledCopyCount_map_of_forall_exists_adj hno_iso _ e, labelledCopyCount_eq_nat_card]
    exact hP_card.trans (Nat.card_le_card_of_injective mkCopy hinj)
  have hex_ge : ((m ^ 3 * (m - 1) ^ 2 : ℕ) : ℝ) ≤
      cAut * (generalizedExtremalNumber n treeCounterex8
        (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) := by
    have h1 : G.labelledCopyCount treeCounterex8 ≤
        Nat.card (treeCounterex8 ≃g treeCounterex8) *
          generalizedExtremalNumber n treeCounterex8
            (completeBipartiteGraph (Fin 2) (Fin t)) := by
      rw [labelledCopyCount_eq_card_iso_mul_copyCount]
      exact Nat.mul_le_mul_left _
        (copyCount_le_generalizedExtremalNumber (Fintype.card_fin n) hfree)
    dsimp only [cAut]
    exact_mod_cast hlab_ge.trans h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge : (n : ℝ) / 8 ≤ (m : ℝ) - 1 := by
    have : n < 4 * (m + 1) + 2 := by dsimp [m]; omega
    have hr : (n : ℝ) < 4 * ((m : ℝ) + 1) + 2 := by exact_mod_cast this
    have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    linarith
  have hpow5 : (n : ℝ) ^ (5 : ℕ) / 32768 ≤ ((m ^ 3 * (m - 1) ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : ((n : ℝ) / 8) ^ 3 ≤ (m : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : ((n : ℝ) / 8) ^ 2 ≤ ((m : ℝ) - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm_ge 2
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [show ((n : ℝ) / 8) ^ 3 * ((n : ℝ) / 8) ^ 2 = (n : ℝ) ^ (5 : ℕ) / 32768 by ring]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at hCn
  have h5_split : (n : ℝ) ^ (5 : ℕ) = (n : ℝ) ^ ((9 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_num
  have hle_C : (n : ℝ) ^ (5 : ℕ) / 32768 ≤ cAut * (|C| * (n : ℝ) ^ ((9 : ℝ) / 2)) :=
    (hpow5.trans hex_ge).trans (mul_le_mul_of_nonneg_left (hCn.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hn_pos.le _))) hcAut.le)
  rw [h5_split] at hle_C
  have hrpow_pos : 0 < (n : ℝ) ^ ((9 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hroot' : 32768 * cAut * (|C| + 1) < (n : ℝ) ^ ((1 : ℝ) / 2) := hroot
  nlinarith

/-- 6-vertex tree `0 - 1 - 2 - 3` with leaves `4, 5` attached to `3`. -/
def treeCounterex6 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun i j : Fin 6 ↦
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 5)

/-- Definitional unfolding of `treeCounterex6`. -/
theorem treeCounterex6_def :
    treeCounterex6 = SimpleGraph.fromRel fun i j : Fin 6 ↦
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨
        (i = 3 ∧ j = 4) ∨ (i = 3 ∧ j = 5) := by
  unfold treeCounterex6; rfl

private instance instDecidableRelTreeCounterex6 : DecidableRel treeCounterex6.Adj := by
  unfold treeCounterex6; infer_instance

private lemma treeCounterex6_adj_iff (i j : Fin 6) :
    treeCounterex6.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
      (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma isTree_treeCounterex6 : treeCounterex6.IsTree := by
  rw [isTree_iff_connected_and_card, natCard_edgeSet_eq, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  refine ⟨⟨fun i j ↦ ?_⟩, by decide⟩
  have h0 : ∀ v : Fin 6, treeCounterex6.Reachable 0 v := fun v ↦ by
    have h01 : treeCounterex6.Reachable 0 1 := Adj.reachable (by decide)
    have h02 : treeCounterex6.Reachable 0 2 := h01.trans (Adj.reachable (by decide))
    have h03 : treeCounterex6.Reachable 0 3 := h02.trans (Adj.reachable (by decide))
    fin_cases v
    · exact .refl _
    · exact h01
    · exact h02
    · exact h03
    · exact h03.trans (Adj.reachable (by decide))
    · exact h03.trans (Adj.reachable (by decide))
  exact (h0 i).symm.trans (h0 j)

/-- `treeCounterex6` satisfies `IsPaperNiceTree` (`main.tex:193`), with `0` a leaf. -/
theorem isPaperNiceTree_treeCounterex6 : IsPaperNiceTree treeCounterex6 := by
  rw [isPaperNiceTree_iff]
  refine ⟨isTree_treeCounterex6, by simp, fun v hv ↦ ?_⟩
  have h1 : (1 : Fin 6) ∈ greedyTreeA treeCounterex6 :=
    mem_greedyTreeA_of_degree_eq_two treeCounterex6 (by decide)
  have h2 : (2 : Fin 6) ∈ greedyTreeA treeCounterex6 :=
    mem_greedyTreeA_of_degree_eq_two treeCounterex6 (by decide)
  have h3 : (3 : Fin 6) ∈ greedyTreeA treeCounterex6 := by
    rw [← greedyTreeStep_greedyTreeA, mem_greedyTreeStep]
    refine Or.inr ⟨by decide, (Finset.card_le_card (t := {4, 5}) fun z hz ↦ ?_).trans (by decide)⟩
    obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
    have hne2 : z ≠ 2 := fun h ↦ hz2 (h ▸ h2)
    fin_cases z <;> first | decide | exact absurd rfl hne2 | exact absurd hz1 (by decide)
  rw [mem_greedyTreeB] at hv
  fin_cases v <;> first | exact absurd h1 hv | exact absurd h2 hv | exact absurd h3 hv | decide

/-- Vertex `0` is a leaf of `treeCounterex6`. -/
theorem mem_treeLeaves_treeCounterex6_zero : (0 : Fin 6) ∈ treeLeaves treeCounterex6 := by
  rw [mem_treeLeaves_iff]
  exact ⟨1, by decide, fun u hu ↦ by fin_cases u <;> simp_all [treeCounterex6_adj_iff]⟩

/-- Disproof of literal Theorem 2.1 (`main.tex:295`) at `ℓ = 1`: `treeCounterex6` is
`IsPaperNiceTree` with leaf `0`, yet `pinnedCopyCount treeCounterex6 {0} G x` achieves `Ω(n^3)`
in a $K_{2, t}$-free graph, refuting the claimed `O(n^{5/2})` bound for every `t ≥ 2`. -/
theorem not_eventually_pinnedCopyCount_le_treeCounterex6 {t : ℕ} (ht : 2 ≤ t) :
    ¬ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (completeBipartiteGraph (Fin 2) (Fin t)).Free G → ∀ x : Fin 6 → Fin n,
        (pinnedCopyCount treeCounterex6 {0} G x : ℝ) ≤ C * (n : ℝ) ^ ((5 : ℝ) / 2) := by
  rintro ⟨C, hC⟩
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn_big, hCn, hroot⟩ :=
    ((eventually_ge_atTop 20).and (hC.and (hlim.eventually
      (eventually_gt_atTop (216 * (|C| + 1)))))).exists
  let m := (n - 2) / 3
  have hm2 : 6 ≤ m := by dsimp [m]; omega
  have hcard : Fintype.card (Girth6BookVertex 0 m m) ≤ n := by rw [card_girth6BookVertex]; omega
  let e : Girth6BookVertex 0 m m ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  let G := (girth6Book 0 m m).map e
  let x : Fin 6 → Fin n := fun _ ↦ e .hub1
  have hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G := free_map_girth6Book ht e
  let P := Fin m × {q : Fin m × Fin m // q.1 ≠ q.2}
  let mkFn (p : P) : Fin 6 → Girth6BookVertex 0 m m
    | ⟨0, _⟩ => .hub1
    | ⟨1, _⟩ => .path1 p.1
    | ⟨2, _⟩ => .path2 p.1
    | ⟨3, _⟩ => .hub2
    | ⟨4, _⟩ => .leaf2 p.2.1.1
    | ⟨5, _⟩ => .leaf2 p.2.1.2
  let mkCopy (p : P) :
      {f : treeCounterex6.Copy G // ∀ w ∈ ({0} : Finset (Fin 6)), f w = x w} :=
    ⟨{ toHom :=
        { toFun := fun i ↦ e (mkFn p i)
          map_rel' := by
            intro a b hab
            rw [treeCounterex6_adj_iff] at hab
            have hadj : (girth6Book 0 m m).Adj (mkFn p a) (mkFn p b) := by
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                simp [mkFn, girth6Book_def]
            exact ⟨e.injective.ne ((girth6Book 0 m m).ne_of_adj hadj), _, _, hadj, rfl, rfl⟩ }
       injective' := by
         intro a b hab
         have h : mkFn p a = mkFn p b := e.injective hab
         have h45 : p.2.1.1 ≠ p.2.1.2 := p.2.2
         fin_cases a <;> fin_cases b <;> simp [mkFn, h45, h45.symm] at h ⊢ },
     fun w hw ↦ by rw [Finset.mem_singleton.mp hw]; rfl⟩
  have hinj : Function.Injective mkCopy := by
    intro p₁ p₂ h
    have he (i : Fin 6) : mkFn p₁ i = mkFn p₂ i :=
      e.injective (DFunLike.congr_fun (congrArg Subtype.val h) i)
    have h1 : p₁.1 = p₂.1 := by simpa [mkFn] using he 1
    have h4 : p₁.2.1.1 = p₂.2.1.1 := by simpa [mkFn] using he 4
    have h5 : p₁.2.1.2 = p₂.2.1.2 := by simpa [mkFn] using he 5
    rcases p₁ with ⟨k₁, ⟨⟨a₁, b₁⟩, _⟩⟩; rcases p₂ with ⟨k₂, ⟨⟨a₂, b₂⟩, _⟩⟩
    dsimp only at h1 h4 h5; subst h1 h4 h5; rfl
  have hP_card : m ^ 2 * (m - 1) ≤ Nat.card P := by
    rw [Nat.card_prod, card_ne_pair, Nat.card_fin]; exact le_of_eq (by ring)
  have hcnt : m ^ 2 * (m - 1) ≤ pinnedCopyCount treeCounterex6 {0} G x := by
    have _ : Finite (treeCounterex6.Copy G) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    rw [pinnedCopyCount_def]
    exact hP_card.trans (Nat.card_le_card_of_injective mkCopy hinj)
  have hbound : ((m ^ 2 * (m - 1) : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ((5 : ℝ) / 2) :=
    (Nat.cast_le.mpr hcnt).trans (hCn G hfree x)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge : (n : ℝ) / 6 ≤ (m : ℝ) - 1 := by
    have : n < 3 * (m + 1) + 2 := by dsimp [m]; omega
    have hr : (n : ℝ) < 3 * ((m : ℝ) + 1) + 2 := by exact_mod_cast this
    have hn20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    linarith
  have hpow3 : (n : ℝ) ^ (3 : ℕ) / 216 ≤ ((m ^ 2 * (m - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : ((n : ℝ) / 6) ^ 2 ≤ (m : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 := mul_le_mul h1 hm_ge (by positivity) (by positivity)
    linarith [show ((n : ℝ) / 6) ^ 2 * ((n : ℝ) / 6) = (n : ℝ) ^ (3 : ℕ) / 216 by ring]
  have h3_split : (n : ℝ) ^ (3 : ℕ) = (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]; norm_num
  have hle : (n : ℝ) ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / 216 ≤
      |C| * (n : ℝ) ^ ((5 : ℝ) / 2) := by
    rw [← h3_split]
    exact (hpow3.trans hbound).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.rpow_nonneg hn_pos.le _))
  have hrpos : 0 < (n : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hroot' : 216 * (|C| + 1) < (n : ℝ) ^ ((1 : ℝ) / 2) := hroot
  nlinarith

/-- `pathGraph 4` satisfies `IsPaperNiceTree` (`main.tex:193`), with leaves `0` and `3` at
distance `3 > 2`. -/
theorem isPaperNiceTree_pathGraph_four : IsPaperNiceTree (pathGraph 4) := by
  rw [isPaperNiceTree_iff]
  refine ⟨isTree_pathGraph.mpr (by omega), by simp, fun v hv ↦ ?_⟩
  have h1 : (1 : Fin 4) ∈ greedyTreeA (pathGraph 4) :=
    mem_greedyTreeA_of_degree_eq_two (pathGraph 4) (by decide)
  have h2 : (2 : Fin 4) ∈ greedyTreeA (pathGraph 4) :=
    mem_greedyTreeA_of_degree_eq_two (pathGraph 4) (by decide)
  rw [mem_greedyTreeB] at hv
  fin_cases v <;> first | exact absurd h1 hv | exact absurd h2 hv | decide

/-- Vertices `0` and `3` of `pathGraph 4` are leaves at graph distance strictly greater than `2`
(they are non-adjacent and share no common neighbor). -/
theorem mem_treeLeaves_pathGraph_four_and_dist_gt_two :
    (0 : Fin 4) ∈ treeLeaves (pathGraph 4) ∧ (3 : Fin 4) ∈ treeLeaves (pathGraph 4) ∧
      (0 : Fin 4) ≠ 3 ∧ ¬(pathGraph 4).Adj 0 3 ∧
      ∀ w : Fin 4, ¬((pathGraph 4).Adj 0 w ∧ (pathGraph 4).Adj w 3) := by
  refine ⟨by
      rw [mem_treeLeaves_iff]
      exact ⟨1, by decide, fun u hu ↦ by fin_cases u <;> simp_all [pathGraph_adj]⟩,
    by
      rw [mem_treeLeaves_iff]
      exact ⟨2, by decide, fun u hu ↦ by fin_cases u <;> simp_all [pathGraph_adj]⟩,
    by decide, by decide, fun w ↦ by fin_cases w <;> decide⟩

/-- Disproof of literal Theorem 2.1 (`main.tex:295`) at `ℓ = 2`: on `pathGraph 4` with both leaves
`0, 3` pinned (distance `3 > 2`), `girth6Book 0 0 m` achieves `Ω(n)` pinned copies, refuting the
claimed `O(n^{1/2})` bound for every `t ≥ 2`. -/
theorem not_eventually_pinnedCopyCount_le_pathGraph_four {t : ℕ} (ht : 2 ≤ t) :
    ¬ ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (completeBipartiteGraph (Fin 2) (Fin t)).Free G → ∀ x : Fin 4 → Fin n,
        (pinnedCopyCount (pathGraph 4) {⟨0, by omega⟩, ⟨3, by omega⟩} G x : ℝ) ≤
          C * (n : ℝ) ^ ((1 : ℝ) / 2) := by
  rintro ⟨C, hC⟩
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn_big, hCn, hroot⟩ :=
    ((eventually_ge_atTop 10).and (hC.and (hlim.eventually
      (eventually_gt_atTop (4 * (|C| + 1)))))).exists
  let m := (n - 2) / 2
  have hcard : Fintype.card (Girth6BookVertex 0 0 m) ≤ n := by rw [card_girth6BookVertex]; omega
  let e : Girth6BookVertex 0 0 m ↪ Fin n :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  let G := (girth6Book 0 0 m).map e
  let x : Fin 4 → Fin n := fun i ↦ if i = 0 then e .hub1 else e .hub2
  have hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G := free_map_girth6Book ht e
  let mkFn (k : Fin m) : Fin 4 → Girth6BookVertex 0 0 m
    | ⟨0, _⟩ => .hub1
    | ⟨1, _⟩ => .path1 k
    | ⟨2, _⟩ => .path2 k
    | ⟨3, _⟩ => .hub2
  let mkCopy (k : Fin m) :
      {f : (pathGraph 4).Copy G // ∀ w ∈ ({⟨0, by omega⟩, ⟨3, by omega⟩} : Finset (Fin 4)),
        f w = x w} :=
    ⟨{ toHom :=
        { toFun := fun i ↦ e (mkFn k i)
          map_rel' := by
            intro a b hab
            have hadj : (girth6Book 0 0 m).Adj (mkFn k a) (mkFn k b) := by
              fin_cases a <;> fin_cases b <;>
                first | exact absurd hab (by decide) | simp [mkFn, girth6Book_def]
            exact ⟨e.injective.ne ((girth6Book 0 0 m).ne_of_adj hadj), _, _, hadj, rfl, rfl⟩ }
       injective' := by
         intro a b hab
         have h : mkFn k a = mkFn k b := e.injective hab
         fin_cases a <;> fin_cases b <;> simp [mkFn] at h ⊢ },
     fun w hw ↦ by
       rcases Finset.mem_insert.mp hw with rfl | hw'
       · rfl
       · rw [Finset.mem_singleton.mp hw']; rfl⟩
  have hinj : Function.Injective mkCopy := fun k₁ k₂ h ↦ by
    have he : mkFn k₁ 1 = mkFn k₂ 1 :=
      e.injective (DFunLike.congr_fun (congrArg Subtype.val h) 1)
    simpa [mkFn] using he
  have hcnt : m ≤ pinnedCopyCount (pathGraph 4) {⟨0, by omega⟩, ⟨3, by omega⟩} G x := by
    have _ : Finite ((pathGraph 4).Copy G) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    rw [pinnedCopyCount_def, ← Nat.card_fin m]
    exact Nat.card_le_card_of_injective mkCopy hinj
  have hbound : (m : ℝ) ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2) :=
    (Nat.cast_le.mpr hcnt).trans (hCn G hfree x)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_ge : (n : ℝ) / 4 ≤ (m : ℝ) := by
    have : n < 2 * (m + 1) + 2 := by dsimp [m]; omega
    have hr : (n : ℝ) < 2 * ((m : ℝ) + 1) + 2 := by exact_mod_cast this
    have hn10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big
    linarith
  have hn_sq : (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hle : (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) / 4 ≤
      |C| * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← hn_sq]
    exact (hm_ge.trans hbound).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.rpow_nonneg hn_pos.le _))
  have hrpos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hroot' : 4 * (|C| + 1) < (n : ℝ) ^ ((1 : ℝ) / 2) := hroot
  nlinarith

/-- Identifying the middle vertex `1` of `pathGraph 3` with leaf `0` of `treeCounterex6` yields a
graph isomorphic to `treeCounterex8`. -/
def glueGraph_path3_treeCounterex6_iso :
    glueGraph (pathGraph 3) ⟨1, by omega⟩ treeCounterex6 0 ≃g treeCounterex8 where
  toFun
    | .inl ⟨0, _⟩ => 1
    | .inl ⟨1, _⟩ => 0
    | .inl ⟨2, _⟩ => 2
    | .inr ⟨⟨1, _⟩, _⟩ => 3
    | .inr ⟨⟨2, _⟩, _⟩ => 4
    | .inr ⟨⟨3, _⟩, _⟩ => 5
    | .inr ⟨⟨4, _⟩, _⟩ => 6
    | .inr ⟨⟨5, _⟩, _⟩ => 7
    | .inr ⟨⟨0, _⟩, h⟩ => absurd rfl h
  invFun
    | ⟨0, _⟩ => .inl ⟨1, by omega⟩
    | ⟨1, _⟩ => .inl ⟨0, by omega⟩
    | ⟨2, _⟩ => .inl ⟨2, by omega⟩
    | ⟨3, _⟩ => .inr ⟨1, by decide⟩
    | ⟨4, _⟩ => .inr ⟨2, by decide⟩
    | ⟨5, _⟩ => .inr ⟨3, by decide⟩
    | ⟨6, _⟩ => .inr ⟨4, by decide⟩
    | ⟨7, _⟩ => .inr ⟨5, by decide⟩
  left_inv x := by
    rcases x with (i | ⟨j, hj⟩)
    · fin_cases i <;> rfl
    · fin_cases j
      · exact absurd rfl hj
      all_goals rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' := by
    intro a b
    rcases a with (i | ⟨i, hi⟩) <;> rcases b with (j | ⟨j, hj⟩)
    · simp only [glueGraph_adj_inl_inl]
      fin_cases i <;> fin_cases j <;> (dsimp; decide)
    · simp only [glueGraph_adj_inl_inr]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | (dsimp; decide)
    · simp only [glueGraph_adj_inr_inl]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | (dsimp; decide)
    · simp only [glueGraph_adj_inr_inr]
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hi | exact absurd rfl hj | (dsimp; decide)

/-- Disproof of literal Corollary 2.2 (`main.tex:336-338`): `pathGraph 3` is $t$-Füredi-good
(`isFurediGood_pathGraph`) and `treeCounterex6` is `IsPaperNiceTree` with leaf `0`, yet gluing
them at vertex `1` of `pathGraph 3` and leaf `0` of `treeCounterex6` is not $t$-Füredi-good for
any `t ≥ 2`. -/
theorem not_isFurediGood_glueGraph_path3_treeCounterex6 {t : ℕ} (ht : 2 ≤ t) :
    ¬ IsFurediGood t (glueGraph (pathGraph 3) ⟨1, by omega⟩ treeCounterex6 0) := by
  rw [isFurediGood_iso_congr glueGraph_path3_treeCounterex6_iso]
  exact not_isFurediGood_treeCounterex8 ht

end Counterexamples

end Papers.arxiv_2107_10610
