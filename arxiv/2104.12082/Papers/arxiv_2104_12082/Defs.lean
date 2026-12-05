module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar TK, Chithra AV, "Orderenergetic,
   hypoenergetic and equienergetic graphs resulting from some graph operations",
   arXiv:2104.12082, https://arxiv.org/abs/2104.12082. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Energetic
public import PaperLib.Combinatorics.SpectralGraph.VertexEnergy
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Spectral Energy Classifications and Graph Operations

Paper-specific spectral energy predicates (`IsOrderenergetic`, `AreEquienergetic`,
`AreEquiorderenergetic`, `AreEquihypoenergetic`) and graph operations (`iterDuplicateGraph`,
`superpathGraph`, `symmSuperpathGraph`), together with helper identities for
`SimpleGraph.multiSplittingGraph` and `SimpleGraph.shadowGraph` from
`PaperLib.Combinatorics.SpectralGraph.VertexEnergy` and
`SimpleGraph.IsHypoenergetic`, `SimpleGraph.IsHyperenergetic`, and `SimpleGraph.IsIntegral` from
`PaperLib`.

## Main declarations

- **Energy classifications and spectral relations**: `IsOrderenergetic`, `isOrderenergetic_def`,
  `isOrderenergetic_iff_of_iso`, `AreEquienergetic`, `AreEquiorderenergetic`,
  `AreEquihypoenergetic`.
- **`m`-splitting graph `spl_m(G)`**: `splittingFactorMatrix`, `splittingProdEquiv`,
  `reindex_adjMatrix_multiSplittingGraph` (on `SimpleGraph.multiSplittingGraph`).
- **`m`-shadow graph `D_m(G)`**: `connected_shadowGraph` (on `SimpleGraph.shadowGraph`).
- **Iterated duplicate graph `D^m(G)`**: `iterDuplicateType`, `iterDuplicateGraph`,
  `card_iterDuplicateType`, `card_edgeFinset_iterDuplicateGraph`.
- **Superpaths `SP(a_1, ..., a_m)` and `SP(m, 1, m-1, 2, ..., 2, m-1, 1, m)`**:
  `superpathGraph`, `symmSuperpathSizes`, `symmSuperpathGraph`, `card_symmSuperpath_vertex`,
  `maxDegree_symmSuperpathGraph`, `connected_symmSuperpathGraph`.

## Source correspondence

Corresponds to `order_and_hypo_modified.tex`:
- Section 1 (Introduction): `IsOrderenergetic`, `AreEquienergetic` (reusing
  `SimpleGraph.IsHypoenergetic`, `SimpleGraph.IsHyperenergetic`, and `SimpleGraph.IsIntegral`).
- Section 2 (Preliminaries): `splittingFactorMatrix` and `reindex_adjMatrix_multiSplittingGraph`
  (Definition 2.4 on `SimpleGraph.multiSplittingGraph`), `connected_shadowGraph` (Definition 2.5 on
  `SimpleGraph.shadowGraph`), `iterDuplicateGraph` (Definition 2.6, with
  `SimpleGraph.bipartiteDoubleCover` as `D(G)`).
- Section 3 (Superpaths): `superpathGraph`, `symmSuperpathSizes`, `symmSuperpathGraph`,
  `card_symmSuperpath_vertex`, `maxDegree_symmSuperpathGraph`.
- Section 5 (Equienergetic graphs): `AreEquiorderenergetic`, `AreEquihypoenergetic`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3 Observation 1 and
Observation 2.
-/

public section

namespace Papers.arxiv_2104_12082

open scoped Matrix Kronecker

/-- Scoped decidable adjacency for `completeBipartiteGraph V W`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj
  | .inl _, .inl _ => isFalse (by simp)
  | .inl _, .inr _ => isTrue (by simp)
  | .inr _, .inl _ => isTrue (by simp)
  | .inr _, .inr _ => isFalse (by simp)

/-! ### 1. Spectral Energy Classifications and Spectral Equivalence Relations -/

section EnergyPredicates

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- A finite simple graph `G` of order `p = Fintype.card V` is **orderenergetic** if
`G.energy = p`. -/
def IsOrderenergetic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.energy = Fintype.card V

/-- Definitional unfolding of `IsOrderenergetic`. -/
theorem isOrderenergetic_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsOrderenergetic G ↔ G.energy = Fintype.card V := Iff.rfl

/-- Graph isomorphisms preserve and reflect `IsOrderenergetic`. -/
theorem isOrderenergetic_iff_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsOrderenergetic G ↔ IsOrderenergetic H := by
  rw [isOrderenergetic_def, isOrderenergetic_def, e.energy_eq, Fintype.card_congr e.toEquiv]

/-- Two finite simple graphs `G` and `H` are **equienergetic** if they have the same order, are
non-isomorphic, and have equal graph energy. -/
def AreEquienergetic (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  Fintype.card V = Fintype.card W ∧ IsEmpty (G ≃g H) ∧ G.energy = H.energy

/-- Definitional unfolding of `AreEquienergetic`. -/
theorem areEquienergetic_def (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    AreEquienergetic G H ↔
      Fintype.card V = Fintype.card W ∧ IsEmpty (G ≃g H) ∧ G.energy = H.energy := Iff.rfl

/-- Two finite simple graphs `G` and `H` are **equiorderenergetic** if both are orderenergetic
and they are equienergetic. -/
def AreEquiorderenergetic (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  IsOrderenergetic G ∧ IsOrderenergetic H ∧ AreEquienergetic G H

/-- Definitional unfolding of `AreEquiorderenergetic`. -/
theorem areEquiorderenergetic_def (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    AreEquiorderenergetic G H ↔
      IsOrderenergetic G ∧ IsOrderenergetic H ∧ AreEquienergetic G H := Iff.rfl

/-- Two finite simple graphs `G` and `H` are **equihypoenergetic** if both are hypoenergetic
and they are equienergetic. -/
def AreEquihypoenergetic (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  G.IsHypoenergetic ∧ H.IsHypoenergetic ∧ AreEquienergetic G H

/-- Definitional unfolding of `AreEquihypoenergetic`. -/
theorem areEquihypoenergetic_def (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    AreEquihypoenergetic G H ↔
      G.IsHypoenergetic ∧ H.IsHypoenergetic ∧ AreEquienergetic G H := Iff.rfl

end EnergyPredicates

/-! ### 2. Factor Matrix and Reindexing for `SimpleGraph.multiSplittingGraph` -/

section MultiSplittingGraph

/-- The `(m + 1) × (m + 1)` Kronecker factor matrix
`[[1, 1, ..., 1], [1, 0, ..., 0], ..., [1, 0, ..., 0]]` governing `spl_m(G)`. -/
def splittingFactorMatrix (m : ℕ) (R : Type*) [Zero R] [One R] :
    Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) R :=
  Matrix.of fun a b ↦ match a, b with
    | .inl _, .inl _ => 1
    | .inl _, .inr _ => 1
    | .inr _, .inl _ => 1
    | .inr _, .inr _ => 0

@[simp, grind =]
theorem splittingFactorMatrix_inl_inl (m : ℕ) (R : Type*) [Zero R] [One R] :
    splittingFactorMatrix m R (.inl ()) (.inl ()) = 1 := by
  rfl

@[simp, grind =]
theorem splittingFactorMatrix_inl_inr (m : ℕ) (R : Type*) [Zero R] [One R] (i : Fin m) :
    splittingFactorMatrix m R (.inl ()) (.inr i) = 1 := by
  rfl

@[simp, grind =]
theorem splittingFactorMatrix_inr_inl (m : ℕ) (R : Type*) [Zero R] [One R] (i : Fin m) :
    splittingFactorMatrix m R (.inr i) (.inl ()) = 1 := by
  rfl

@[simp, grind =]
theorem splittingFactorMatrix_inr_inr (m : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin m) :
    splittingFactorMatrix m R (.inr i) (.inr j) = 0 := by
  rfl

/-- Canonical equivalence reindexing `(Unit ⊕ Fin m) × V` to `V ⊕ (Fin m × V)`. -/
def splittingProdEquiv (m : ℕ) (V : Type*) : (Unit ⊕ Fin m) × V ≃ V ⊕ (Fin m × V) where
  toFun
    | (.inl (), v) => .inl v
    | (.inr i, v) => .inr (i, v)
  invFun
    | .inl v => (.inl (), v)
    | .inr (i, v) => (.inr i, v)
  left_inv
    | (.inl (), _) => rfl
    | (.inr _, _) => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl

/-- Over any semiring `R`, reindexing the adjacency matrix of `G.multiSplittingGraph m` along
`splittingProdEquiv m V` yields the Kronecker product `splittingFactorMatrix m R ⊗ₖ G.adjMatrix R`.
-/
theorem reindex_adjMatrix_multiSplittingGraph {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (R : Type*) [Semiring R] [DecidableRel G.Adj] :
    ((G.multiSplittingGraph m).adjMatrix R).reindex
        (splittingProdEquiv m V).symm (splittingProdEquiv m V).symm =
      splittingFactorMatrix m R ⊗ₖ G.adjMatrix R := by
  ext ⟨a, u⟩ ⟨b, v⟩
  rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j <;>
    simp [splittingProdEquiv, SimpleGraph.adjMatrix_apply, splittingFactorMatrix]

end MultiSplittingGraph

/-! ### 3. Connectivity of `SimpleGraph.shadowGraph` -/

section ShadowGraph

/-- If `G` is connected on a nontrivial vertex type (`|V| ≥ 2`) and `1 ≤ m`, then the `m`-shadow
graph `G.shadowGraph m` is connected. -/
theorem connected_shadowGraph {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) {m : ℕ} (hm : 1 ≤ m) : (G.shadowGraph m).Connected := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have has_nbr (u : V) : ∃ u', G.Adj u u' := by
    obtain ⟨v, huv⟩ := exists_ne u
    obtain ⟨w⟩ := hG.preconnected u v
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ b _ hab _ => exact ⟨b, hab⟩
  refine ⟨fun ⟨i, u⟩ ⟨j, v⟩ ↦ ?_⟩
  obtain ⟨w⟩ := hG.preconnected u v
  induction w generalizing i with
  | @nil u =>
    obtain ⟨u', hu'⟩ := has_nbr u
    exact SimpleGraph.Reachable.trans
      (SimpleGraph.Adj.reachable
        (show (G.shadowGraph m).Adj (i, u) (i, u') from hu'))
      (SimpleGraph.Adj.reachable
        (show (G.shadowGraph m).Adj (i, u') (j, u) from hu'.symm))
  | @cons a b c hab hbc ih =>
    exact SimpleGraph.Reachable.trans
      (SimpleGraph.Adj.reachable
        (show (G.shadowGraph m).Adj (i, a) (⟨0, hm⟩, b) from hab))
      (ih ⟨0, hm⟩)

end ShadowGraph

/-! ### 4. The `m`-Duplicate Graph `D^m(G)` -/

section IterDuplicateGraph

/-- Iterated vertex type `V ⊕ V ⊕ ...` (`2^m` copies of `V`) for the `m`-duplicate graph `D^m(G)`.
-/
@[expose] def iterDuplicateType (V : Type*) : ℕ → Type _
  | 0 => V
  | m + 1 => iterDuplicateType V m ⊕ iterDuplicateType V m

instance instFintypeIterDuplicateType (V : Type*) [Fintype V] :
    ∀ m : ℕ, Fintype (iterDuplicateType V m)
  | 0 => ‹Fintype V›
  | m + 1 =>
    let := instFintypeIterDuplicateType V m
    inferInstanceAs (Fintype (iterDuplicateType V m ⊕ iterDuplicateType V m))

instance instDecidableEqIterDuplicateType (V : Type*) [DecidableEq V] :
    ∀ m : ℕ, DecidableEq (iterDuplicateType V m)
  | 0 => ‹DecidableEq V›
  | m + 1 =>
    let := instDecidableEqIterDuplicateType V m
    inferInstanceAs (DecidableEq (iterDuplicateType V m ⊕ iterDuplicateType V m))

/-- The `m`-duplicate graph `D^m(G)`, defined recursively by `D^0(G) = G` and
`D^{m+1}(G) = (D^m(G)).bipartiteDoubleCover`. -/
def iterDuplicateGraph {V : Type*} (G : SimpleGraph V) :
    ∀ m : ℕ, SimpleGraph (iterDuplicateType V m)
  | 0 => G
  | m + 1 => (iterDuplicateGraph G m).bipartiteDoubleCover

/-- `D^0(G) = G`. -/
@[simp]
theorem iterDuplicateGraph_zero {V : Type*} (G : SimpleGraph V) :
    iterDuplicateGraph G 0 = G := by
  rfl

/-- `D^{m+1}(G) = (D^m(G)).bipartiteDoubleCover`. -/
@[simp]
theorem iterDuplicateGraph_succ {V : Type*} (G : SimpleGraph V) (m : ℕ) :
    iterDuplicateGraph G (m + 1) = (iterDuplicateGraph G m).bipartiteDoubleCover := by
  rfl

/-- Adjacency in `D^0(G)` coincides with adjacency in `G`. -/
theorem iterDuplicateGraph_zero_adj {V : Type*} (G : SimpleGraph V) (u v : V) :
    (iterDuplicateGraph G 0).Adj u v ↔ G.Adj u v := by
  rw [iterDuplicateGraph_zero]

theorem iterDuplicateGraph_succ_adj_inl_inl {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (u v : iterDuplicateType V m) :
    (iterDuplicateGraph G (m + 1)).Adj (.inl u) (.inl v) ↔ False := by
  rw [iterDuplicateGraph_succ]; simp

theorem iterDuplicateGraph_succ_adj_inl_inr {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (u v : iterDuplicateType V m) :
    (iterDuplicateGraph G (m + 1)).Adj (.inl u) (.inr v) ↔
      (iterDuplicateGraph G m).Adj u v := by
  rw [iterDuplicateGraph_succ]; simp

theorem iterDuplicateGraph_succ_adj_inr_inl {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (u v : iterDuplicateType V m) :
    (iterDuplicateGraph G (m + 1)).Adj (.inr u) (.inl v) ↔
      (iterDuplicateGraph G m).Adj u v := by
  rw [iterDuplicateGraph_succ]; simp

theorem iterDuplicateGraph_succ_adj_inr_inr {V : Type*} (G : SimpleGraph V) (m : ℕ)
    (u v : iterDuplicateType V m) :
    (iterDuplicateGraph G (m + 1)).Adj (.inr u) (.inr v) ↔ False := by
  rw [iterDuplicateGraph_succ]; simp

/-- Decidable adjacency for `iterDuplicateGraph G m`. -/
instance instDecidableRelIterDuplicateGraphAdj {V : Type*} (G : SimpleGraph V)
    [hG : DecidableRel G.Adj] : ∀ m : ℕ, DecidableRel (iterDuplicateGraph G m).Adj
  | 0 => fun u v ↦
      @decidable_of_decidable_of_iff _ _ (hG u v) (iterDuplicateGraph_zero_adj G u v).symm
  | m + 1 =>
      let hdec : DecidableRel (iterDuplicateGraph G m).Adj :=
        instDecidableRelIterDuplicateGraphAdj G m
      fun u v ↦ match u, v with
      | .inl u', .inl v' =>
          @decidable_of_decidable_of_iff _ _ (inferInstanceAs (Decidable False))
            (iterDuplicateGraph_succ_adj_inl_inl G m u' v').symm
      | .inl u', .inr v' =>
          @decidable_of_decidable_of_iff _ _ (hdec u' v')
            (iterDuplicateGraph_succ_adj_inl_inr G m u' v').symm
      | .inr u', .inl v' =>
          @decidable_of_decidable_of_iff _ _ (hdec u' v')
            (iterDuplicateGraph_succ_adj_inr_inl G m u' v').symm
      | .inr u', .inr v' =>
          @decidable_of_decidable_of_iff _ _ (inferInstanceAs (Decidable False))
            (iterDuplicateGraph_succ_adj_inr_inr G m u' v').symm

/-- `D^m(G)` has `2^m * |V|` vertices. -/
theorem card_iterDuplicateType (V : Type*) [Fintype V] (m : ℕ) :
    Fintype.card (iterDuplicateType V m) = 2 ^ m * Fintype.card V := by
  induction m with
  | zero => simp [iterDuplicateType]
  | succ m ih =>
    unfold iterDuplicateType
    rw [Fintype.card_sum, ih, pow_succ']
    ring

/-- `D^m(G)` has `2^m * #G.edgeFinset` edges. -/
theorem card_edgeFinset_iterDuplicateGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) :
    (iterDuplicateGraph G m).edgeFinset.card = 2 ^ m * G.edgeFinset.card := by
  induction m with
  | zero =>
    simp only [pow_zero, one_mul]
    congr!
  | succ m ih =>
    have hsucc : (iterDuplicateGraph G (m + 1)).edgeFinset.card =
        (iterDuplicateGraph G m).bipartiteDoubleCover.edgeFinset.card := by
      congr!
    rw [hsucc, SimpleGraph.card_edgeFinset_bipartiteDoubleCover, ih, pow_succ']
    ring

end IterDuplicateGraph

/-! ### 5. Superpaths `SP(a_1, ..., a_m)` and `SP(m, 1, m-1, 2, ..., 2, m-1, 1, m)` -/

section Superpath

/-- The superpath `SP(a_0, ..., a_{m-1})`, obtained by replacing vertex `i` of `P_m` with an
independent set of size `a i` and joining consecutive parts completely. -/
def superpathGraph {m : ℕ} (a : Fin m → ℕ) : SimpleGraph (Σ i : Fin m, Fin (a i)) where
  Adj u v := u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Definitional unfolding of adjacency in `superpathGraph`. -/
theorem superpathGraph_def {m : ℕ} (a : Fin m → ℕ) :
    (superpathGraph a).Adj = fun u v ↦ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
  rfl

@[simp, grind =]
theorem superpathGraph_adj {m : ℕ} {a : Fin m → ℕ} {u v : Σ i : Fin m, Fin (a i)} :
    (superpathGraph a).Adj u v ↔ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
  rfl

/-- Decidable adjacency for `superpathGraph a`. -/
instance instDecidableRelSuperpathGraphAdj {m : ℕ} (a : Fin m → ℕ) :
    DecidableRel (superpathGraph a).Adj :=
  fun u v ↦ decidable_of_iff (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)
    superpathGraph_adj.symm

/-- Part sizes `(m, 1, m - 1, 2, ..., 2, m - 1, 1, m)` of length `2 * m` for the symmetric
orderenergetic superpath. -/
def symmSuperpathSizes (m : ℕ) (i : Fin (2 * m)) : ℕ :=
  if i.val % 2 = 0 then m - i.val / 2 else i.val / 2 + 1

/-- Definitional unfolding of `symmSuperpathSizes`. -/
theorem symmSuperpathSizes_def (m : ℕ) (i : Fin (2 * m)) :
    symmSuperpathSizes m i = if i.val % 2 = 0 then m - i.val / 2 else i.val / 2 + 1 := by
  rfl

/-- Pointwise evaluation of `symmSuperpathSizes`. -/
theorem symmSuperpathSizes_apply (m : ℕ) (i : Fin (2 * m)) :
    symmSuperpathSizes m i = if i.val % 2 = 0 then m - i.val / 2 else i.val / 2 + 1 := by
  rfl

@[simp]
theorem symmSuperpathSizes_two_mul (m k : ℕ) (hk : 2 * k < 2 * m) :
    symmSuperpathSizes m ⟨2 * k, hk⟩ = m - k := by
  simp [symmSuperpathSizes]

@[simp]
theorem symmSuperpathSizes_two_mul_add_one (m k : ℕ) (hk : 2 * k + 1 < 2 * m) :
    symmSuperpathSizes m ⟨2 * k + 1, hk⟩ = k + 1 := by
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [symmSuperpathSizes, hdiv]

/-- The symmetric superpath `SP(m, 1, m - 1, 2, ..., 2, m - 1, 1, m)` on `2 * m` parts. -/
def symmSuperpathGraph (m : ℕ) :
    SimpleGraph (Σ i : Fin (2 * m), Fin (symmSuperpathSizes m i)) :=
  superpathGraph (symmSuperpathSizes m)

/-- Definitional unfolding of `symmSuperpathGraph`. -/
theorem symmSuperpathGraph_def (m : ℕ) :
    symmSuperpathGraph m = superpathGraph (symmSuperpathSizes m) := by
  rfl

/-- Adjacency in `symmSuperpathGraph m` coincides with adjacency in
`superpathGraph (symmSuperpathSizes m)`. -/
theorem symmSuperpathGraph_adj (m : ℕ)
    (u v : Σ i : Fin (2 * m), Fin (symmSuperpathSizes m i)) :
    (symmSuperpathGraph m).Adj u v ↔
      (superpathGraph (symmSuperpathSizes m)).Adj u v := by
  rw [symmSuperpathGraph_def]

/-- Decidable adjacency for `symmSuperpathGraph m`. -/
instance instDecidableRelSymmSuperpathGraphAdj (m : ℕ) :
    DecidableRel (symmSuperpathGraph m).Adj :=
  fun u v ↦ decidable_of_iff ((superpathGraph (symmSuperpathSizes m)).Adj u v)
    (symmSuperpathGraph_adj m u v).symm

/-- Every part of `symmSuperpathSizes m` is nonempty (`1 ≤ symmSuperpathSizes m i`). -/
theorem one_le_symmSuperpathSizes (m : ℕ) (i : Fin (2 * m)) :
    1 ≤ symmSuperpathSizes m i := by
  unfold symmSuperpathSizes
  split_ifs <;> omega

/-- The symmetric superpath `SP(m, 1, m - 1, 2, ..., 2, m - 1, 1, m)` has `m * (m + 1)` vertices.
-/
theorem card_symmSuperpath_vertex (m : ℕ) :
    Fintype.card (Σ i : Fin (2 * m), Fin (symmSuperpathSizes m i)) = m * (m + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
      left_inv := fun p ↦ by
        rcases p with ⟨⟨k, hk⟩, ⟨b, hb⟩⟩
        ext <;> simp <;> omega
      right_inv := fun ⟨i, hi⟩ ↦ by ext; simp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hpair (k : Fin m) :
      ∑ b : Fin 2, symmSuperpathSizes m (e (k, b)) = m + 1 := by
    rw [Fin.sum_univ_two]
    have h0 : symmSuperpathSizes m (e (k, 0)) = m - k.val := by
      simp [e]
    have h1 : symmSuperpathSizes m (e (k, 1)) = k.val + 1 := by
      simp [e]
    rw [h0, h1]
    omega
  simp_rw [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The degree of a vertex `(i, x)` in `superpathGraph a` is the sum of the sizes of adjacent
parts `i - 1` and `i + 1`. -/
theorem degree_superpathGraph {m : ℕ} (a : Fin m → ℕ) (u : Σ i : Fin m, Fin (a i)) :
    (superpathGraph a).degree u =
      (if h : 0 < u.1.val then a ⟨u.1.val - 1, by omega⟩ else 0) +
      (if h : u.1.val + 1 < m then a ⟨u.1.val + 1, h⟩ else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S₁ : Finset (Σ i : Fin m, Fin (a i)) :=
    if h : 0 < u.1.val then
      Finset.univ.image fun y : Fin (a ⟨u.1.val - 1, by omega⟩) ↦ ⟨⟨u.1.val - 1, by omega⟩, y⟩
    else ∅
  let S₂ : Finset (Σ i : Fin m, Fin (a i)) :=
    if h : u.1.val + 1 < m then
      Finset.univ.image fun y : Fin (a ⟨u.1.val + 1, h⟩) ↦ ⟨⟨u.1.val + 1, h⟩, y⟩
    else ∅
  have hunion : (superpathGraph a).neighborFinset u = S₁ ∪ S₂ := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, superpathGraph_adj, Finset.mem_union, S₁, S₂]
    constructor
    · rintro (h | h)
      · right
        have hlt : u.1.val + 1 < m := h ▸ v.1.isLt
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rcases v with ⟨vi, vy⟩
        have hvi : vi = ⟨u.1.val + 1, hlt⟩ := Fin.ext h.symm
        subst hvi
        exact ⟨vy, rfl⟩
      · left
        have hpos : 0 < u.1.val := by omega
        rw [dite_eq_left_of_eq_true (eq_true hpos)]
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        rcases v with ⟨vi, vy⟩
        dsimp only at h
        have hvi : vi = ⟨u.1.val - 1, Nat.sub_lt_of_lt u.1.isLt⟩ := Fin.ext (by dsimp only; omega)
        subst hvi
        exact ⟨vy, rfl⟩
    · intro h
      rcases h with h | h
      · by_cases hpos : 0 < u.1.val
        · simp only [hpos, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at h
          obtain ⟨y, rfl⟩ := h
          right; dsimp; omega
        · simp [hpos] at h
      · by_cases hlt : u.1.val + 1 < m
        · simp only [hlt, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at h
          obtain ⟨y, rfl⟩ := h
          left; rfl
        · simp [hlt] at h
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [S₁, S₂] at hv₁ hv₂
    by_cases hpos : 0 < u.1.val <;> by_cases hlt : u.1.val + 1 < m <;>
      simp only [hpos, hlt, ↓reduceDIte, Finset.notMem_empty, Finset.mem_image, Finset.mem_univ,
        true_and] at hv₁ hv₂
    obtain ⟨y₁, rfl⟩ := hv₁
    obtain ⟨y₂, hy₂⟩ := hv₂
    have hval := congrArg (fun z : Σ i : Fin m, Fin (a i) ↦ z.1.val) hy₂
    dsimp at hval
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · simp only [S₁]
    split_ifs with hpos
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2),
        Finset.card_univ, Fintype.card_fin]
    · simp
  · simp only [S₂]
    split_ifs with hlt
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2),
        Finset.card_univ, Fintype.card_fin]
    · simp

private lemma degree_symmSuperpathGraph (m : ℕ)
    (u : Σ i : Fin (2 * m), Fin (symmSuperpathSizes m i)) :
    (symmSuperpathGraph m).degree u =
      (superpathGraph (symmSuperpathSizes m)).degree u := by
  congr!

/-- For every `1 ≤ m`, the maximum degree of `SP(m, 1, m - 1, 2, ..., 2, m - 1, 1, m)` is
`2 * m - 1`. -/
theorem maxDegree_symmSuperpathGraph {m : ℕ} (hm : 1 ≤ m) :
    (symmSuperpathGraph m).maxDegree = 2 * m - 1 := by
  have hle : ∀ u, (symmSuperpathGraph m).degree u ≤ 2 * m - 1 := by
    intro u
    rw [degree_symmSuperpathGraph, degree_superpathGraph]
    split_ifs
    · simp only [symmSuperpathSizes]; split_ifs <;> omega
    · simp only [symmSuperpathSizes]; split_ifs <;> omega
    · simp only [symmSuperpathSizes]; split_ifs <;> omega
    · omega
  have hwit : ∃ u, (symmSuperpathGraph m).degree u = 2 * m - 1 := by
    refine ⟨⟨⟨1, by omega⟩, ⟨0, by simp [symmSuperpathSizes]⟩⟩, ?_⟩
    rw [degree_symmSuperpathGraph, degree_superpathGraph]
    by_cases h2 : 2 < 2 * m
    · simp only [Nat.zero_lt_succ, ↓reduceDIte, h2]
      have hs0 : symmSuperpathSizes m ⟨0, by omega⟩ = m := by
        simpa using symmSuperpathSizes_two_mul m 0 (by omega)
      have hs2 : symmSuperpathSizes m ⟨2, h2⟩ = m - 1 := by
        simpa using symmSuperpathSizes_two_mul m 1 h2
      rw [hs0, hs2]
      omega
    · have hm1 : m = 1 := by omega
      subst hm1
      simp [symmSuperpathSizes]
  obtain ⟨u₀, hu₀⟩ := hwit
  have hge : 2 * m - 1 ≤ (symmSuperpathGraph m).maxDegree :=
    hu₀ ▸ SimpleGraph.degree_le_maxDegree _ u₀
  have hmax : (symmSuperpathGraph m).maxDegree ≤ 2 * m - 1 := by
    rw [SimpleGraph.maxDegree]
    have hsup : (Finset.univ.image fun v ↦ (symmSuperpathGraph m).degree v).max ≤
        ((2 * m - 1 : ℕ) : WithBot ℕ) := by
      rw [Finset.max_le_iff]
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨u, _, rfl⟩
      exact WithBot.coe_le_coe.mpr (hle u)
    cases hval : (Finset.univ.image fun v ↦ (symmSuperpathGraph m).degree v).max with
    | bot => simp
    | coe d =>
      rw [hval] at hsup
      simpa using WithBot.coe_le_coe.mp hsup
  exact le_antisymm hmax hge

/-- For every `1 ≤ m`, the symmetric superpath `SP(m, 1, m - 1, 2, ..., 2, m - 1, 1, m)` is
connected. -/
theorem connected_symmSuperpathGraph {m : ℕ} (hm : 1 ≤ m) :
    (symmSuperpathGraph m).Connected := by
  let v₀ : Σ i : Fin (2 * m), Fin (symmSuperpathSizes m i) :=
    ⟨⟨0, by omega⟩, ⟨0, one_le_symmSuperpathSizes m _⟩⟩
  have hreach : ∀ (k : ℕ) (hk : k < 2 * m) (x : Fin (symmSuperpathSizes m ⟨k, hk⟩)),
      (symmSuperpathGraph m).Reachable v₀ ⟨⟨k, hk⟩, x⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk x
      let v₁ : Σ i : Fin (2 * m), Fin (symmSuperpathSizes m i) :=
        ⟨⟨1, by omega⟩, ⟨0, one_le_symmSuperpathSizes m _⟩⟩
      have hadj01 : (symmSuperpathGraph m).Adj v₀ v₁ := by
        rw [symmSuperpathGraph_adj, superpathGraph_adj]
        left; rfl
      have hadj1x : (symmSuperpathGraph m).Adj v₁ ⟨⟨0, hk⟩, x⟩ := by
        rw [symmSuperpathGraph_adj, superpathGraph_adj]
        right; rfl
      exact (SimpleGraph.Adj.reachable hadj01).trans (SimpleGraph.Adj.reachable hadj1x)
    | succ k ih =>
      intro hk x
      let u : Σ i : Fin (2 * m), Fin (symmSuperpathSizes m i) :=
        ⟨⟨k, by omega⟩, ⟨0, one_le_symmSuperpathSizes m _⟩⟩
      have hadj : (symmSuperpathGraph m).Adj u ⟨⟨k + 1, hk⟩, x⟩ := by
        rw [symmSuperpathGraph_adj, superpathGraph_adj]
        left; rfl
      exact (ih (by omega) ⟨0, one_le_symmSuperpathSizes m _⟩).trans
        (SimpleGraph.Adj.reachable hadj)
  have : Nonempty (Σ i : Fin (2 * m), Fin (symmSuperpathSizes m i)) := ⟨v₀⟩
  refine ⟨fun ⟨i, x⟩ ⟨j, y⟩ ↦ ?_⟩
  exact (hreach i.val i.isLt x).symm.trans (hreach j.val j.isLt y)

end Superpath

end Papers.arxiv_2104_12082
