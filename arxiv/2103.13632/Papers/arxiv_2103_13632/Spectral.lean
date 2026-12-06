module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Switching equivalence of Hermitian adjacency matrices of mixed graphs",
   arXiv:2103.13632 (revised 2023-02-16), https://arxiv.org/abs/2103.13632. Public domain
   dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_13632.Foundations
public import Mathlib.GroupTheory.Perm.Cycle.Factors

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Elementary Subgraphs and the Sachs Coefficient Formula

This module formalizes elementary subgraphs, directed graph cycles, and the Sachs-type
characteristic polynomial coefficient and determinant formulas from Section 2 (`main.tex:248-258`)
of Monu Kadyan and Bikash Bhattacharjya, *Switching equivalence of Hermitian adjacency matrices of
mixed graphs* (`arXiv:2103.13632`).

## Main declarations

- `Papers.arxiv_2103_13632.charpolyCoeff`: guarded `k`-th characteristic polynomial coefficient
  $a_k = [x^{n-k}] \Phi(A, x)$ (`0` when `Fintype.card V < k`).
- `Papers.arxiv_2103_13632.IsGraphDicycle`, `Papers.arxiv_2103_13632.dicycleGain`,
  `Papers.arxiv_2103_13632.realCycleGain`, `Papers.arxiv_2103_13632.cycleSupport`:
  directed graph cycles of length `≥ 3`, their complex/real cycle gains, and vertex supports.
- `Papers.arxiv_2103_13632.ElementarySubgraph`,
  `Papers.arxiv_2103_13632.IsElementarySubgraph`,
  `Papers.arxiv_2103_13632.toElementarySubgraph`,
  `Papers.arxiv_2103_13632.elementarySubgraphs`: elementary subgraphs $\mathcal{E}_k(G)$ whose
  components are edges ($K_2$) and cycles ($C_\ell$, $\ell \ge 3$).
- `Papers.arxiv_2103_13632.dicycle_to_walk`, `Papers.arxiv_2103_13632.walk_to_dicycle`:
  gain-preserving bridges between `IsGraphDicycle` permutations and `SimpleGraph.Walk` cycles.
- `Papers.arxiv_2103_13632.charpolyCoeff_eq_sum_elementarySubgraphs`: Sachs-type formula for the
  characteristic polynomial coefficients of a Hermitian gain matrix $A \in \mathcal{H}_V(\Gamma)$.
- `Papers.arxiv_2103_13632.det_eq_sum_elementarySubgraphs`: Sachs-type formula for $\det(A)$.

## Source correspondence

- Elementary subgraphs and characteristic polynomial coefficients (`main.tex:248-251`):
  `ElementarySubgraph`, `IsElementarySubgraph`, `elementarySubgraphs`, `charpolyCoeff`.
- Theorem 2.9 (`main.tex:252-255`): `charpolyCoeff_eq_sum_elementarySubgraphs`.
- Corollary 2.10 (`main.tex:257-258`): `det_eq_sum_elementarySubgraphs`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_13632

open SimpleGraph

open Complex Matrix Polynomial
open scoped Finset

section CharpolyCoeff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `k`-th characteristic polynomial coefficient `a_k` of `A : Matrix V V ℂ`, equal to
`A.charpoly.coeff (Fintype.card V - k)` when `k ≤ Fintype.card V` and `0` otherwise. -/
@[expose] noncomputable def charpolyCoeff (A : Matrix V V ℂ) (k : ℕ) : ℂ :=
  if k ≤ Fintype.card V then A.charpoly.coeff (Fintype.card V - k) else 0

theorem charpolyCoeff_def (A : Matrix V V ℂ) (k : ℕ) :
    charpolyCoeff A k =
      if k ≤ Fintype.card V then A.charpoly.coeff (Fintype.card V - k) else 0 := rfl

/-- In-range evaluation of `charpolyCoeff` (`k ≤ Fintype.card V`). -/
theorem charpolyCoeff_of_le (A : Matrix V V ℂ) {k : ℕ} (hk : k ≤ Fintype.card V) :
    charpolyCoeff A k = A.charpoly.coeff (Fintype.card V - k) := by simp [charpolyCoeff, hk]

/-- Out-of-range vanishing of `charpolyCoeff` (`Fintype.card V < k`). -/
@[simp, grind =]
theorem charpolyCoeff_of_gt (A : Matrix V V ℂ) {k : ℕ} (hk : Fintype.card V < k) :
    charpolyCoeff A k = 0 := by simp [charpolyCoeff, Nat.not_le_of_gt hk]

/-- The `0`-th characteristic polynomial coefficient is `1`. -/
@[simp]
theorem charpolyCoeff_zero (A : Matrix V V ℂ) : charpolyCoeff A 0 = 1 := by
  rw [charpolyCoeff_of_le A (Nat.zero_le _), Nat.sub_zero, ← A.charpoly_natDegree_eq_dim]
  exact A.charpoly_monic.leadingCoeff

/-- The top-index coefficient `charpolyCoeff A (Fintype.card V)` equals `(-1)^|V| * det A`. -/
theorem charpolyCoeff_card (A : Matrix V V ℂ) :
    charpolyCoeff A (Fintype.card V) = (-1 : ℂ) ^ Fintype.card V * A.det := by
  rw [charpolyCoeff_of_le A le_rfl, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff, ← mul_assoc,
    ← mul_pow]; norm_num

/-- Expansion of `A.charpoly` in terms of `charpolyCoeff`. -/
theorem charpoly_eq_sum_charpolyCoeff (A : Matrix V V ℂ) :
    A.charpoly =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        C (charpolyCoeff A k) * X ^ (Fintype.card V - k) := by
  ext m
  rw [Polynomial.finsetSum_coeff]
  by_cases hm : m ≤ Fintype.card V
  · rw [Finset.sum_eq_single (Fintype.card V - m)]
    · simp [charpolyCoeff_of_le A (Nat.sub_le _ _), Nat.sub_sub_self hm]
    · intro k hk hne
      have hk' : k ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [show m ≠ Fintype.card V - k from fun h ↦ hne (by omega)]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)))).elim
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [A.charpoly_natDegree_eq_dim]; omega)]
    symm
    exact Finset.sum_eq_zero fun k _ ↦ by simp [show m ≠ Fintype.card V - k by omega]

/-- Two matrices have the same characteristic polynomial iff all their `charpolyCoeff`s agree. -/
theorem charpoly_eq_iff_charpolyCoeff_eq (A B : Matrix V V ℂ) :
    A.charpoly = B.charpoly ↔ ∀ k, charpolyCoeff A k = charpolyCoeff B k := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · by_cases hk : k ≤ Fintype.card V
    · rw [charpolyCoeff_of_le A hk, charpolyCoeff_of_le B hk, h]
    · have hgt := Nat.lt_of_not_le hk
      rw [charpolyCoeff_of_gt A hgt, charpolyCoeff_of_gt B hgt]
  · rw [charpoly_eq_sum_charpolyCoeff A, charpoly_eq_sum_charpolyCoeff B]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [h k]

end CharpolyCoeff

section DicyclesAndGains

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A permutation `c : Equiv.Perm V` is a *directed graph cycle* (`IsGraphDicycle G c`) if it is a
single cycle of length at least `3` whose arcs `u → c u` all belong to `G`. -/
@[expose] def IsGraphDicycle (G : SimpleGraph V) (c : Equiv.Perm V) : Prop :=
  c.IsCycle ∧ 3 ≤ #c.support ∧ ∀ u ∈ c.support, G.Adj u (c u)

theorem isGraphDicycle_def (G : SimpleGraph V) (c : Equiv.Perm V) :
    IsGraphDicycle G c = (c.IsCycle ∧ 3 ≤ #c.support ∧ ∀ u ∈ c.support, G.Adj u (c u)) := rfl

@[simp, grind =]
theorem isGraphDicycle_iff {G : SimpleGraph V} {c : Equiv.Perm V} :
    IsGraphDicycle G c ↔ c.IsCycle ∧ 3 ≤ #c.support ∧ ∀ u ∈ c.support, G.Adj u (c u) := Iff.rfl

namespace IsGraphDicycle

variable {G : SimpleGraph V} {c : Equiv.Perm V}

/-- A graph dicycle is a cycle permutation. -/
theorem isCycle (hc : IsGraphDicycle G c) : c.IsCycle := hc.1

/-- A graph dicycle has support cardinality at least `3`. -/
theorem three_le_card_support (hc : IsGraphDicycle G c) : 3 ≤ #c.support := hc.2.1

/-- Every vertex in the support of a graph dicycle is adjacent to its image under `c`. -/
theorem adj_apply (hc : IsGraphDicycle G c) {u : V} (hu : u ∈ c.support) : G.Adj u (c u) :=
  hc.2.2 u hu

/-- Reversing a graph dicycle yields a graph dicycle. -/
theorem inv (hc : IsGraphDicycle G c) : IsGraphDicycle G c⁻¹ :=
  ⟨hc.isCycle.inv, by simpa using hc.three_le_card_support, fun u hu ↦ by
    have hcu : c⁻¹ u ∈ c.support := by
      rw [← Equiv.Perm.support_inv]; exact Equiv.Perm.apply_mem_support.mpr hu
    simpa using (hc.adj_apply hcu).symm⟩

/-- A graph dicycle is distinct from its inverse (as its length is at least `3`). -/
theorem inv_ne_self (hc : IsGraphDicycle G c) : c⁻¹ ≠ c := fun h ↦ by
  have hle : #c.support ≤ 2 := hc.isCycle.orderOf ▸ Nat.le_of_dvd (by decide)
    (orderOf_dvd_of_pow_eq_one (by rw [sq]; nth_rw 1 [← h]; exact inv_mul_cancel c))
  linarith [hc.three_le_card_support]

/-- No vertex in the support of a graph dicycle returns to itself in two steps. -/
theorem apply_apply_ne_self (hc : IsGraphDicycle G c) {u : V} (hu : u ∈ c.support) :
    c (c u) ≠ u := fun h ↦ by
  have hle : #c.support ≤ 2 := hc.isCycle.orderOf ▸ Nat.le_of_dvd (by decide)
    (orderOf_dvd_of_pow_eq_one <| (hc.isCycle.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hu)).mpr
      (by simpa only [sq, Equiv.Perm.coe_mul, Function.comp_apply] using h))
  linarith [hc.three_le_card_support]

end IsGraphDicycle

/-- The complex cycle gain `∏ u ∈ c.support, A u (c u)` of a permutation `c` relative to `A`. -/
@[expose] def dicycleGain (A : Matrix V V ℂ) (c : Equiv.Perm V) : ℂ :=
  ∏ u ∈ c.support, A u (c u)

theorem dicycleGain_def (A : Matrix V V ℂ) (c : Equiv.Perm V) :
    dicycleGain A c = ∏ u ∈ c.support, A u (c u) := rfl

/-- For a Hermitian matrix `A`, reversing a permutation conjugates its `dicycleGain`. -/
theorem dicycleGain_inv_of_isHermitian {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (c : Equiv.Perm V) : dicycleGain A c⁻¹ = star (dicycleGain A c) := by
  rw [dicycleGain_def, dicycleGain_def, Equiv.Perm.support_inv, star_prod]
  refine (Finset.prod_nbij (fun v ↦ c v) (fun _ hv ↦ Equiv.Perm.apply_mem_support.mpr hv)
    (fun _ _ _ _ h ↦ c.injective h) (fun u hu ↦ ⟨c⁻¹ u, by
      rw [← Equiv.Perm.support_inv] at hu ⊢; exact Equiv.Perm.apply_mem_support.mpr hu, by simp⟩)
    (fun v _ ↦ by simp [hA.apply])).symm

/-- The real cycle gain `((dicycleGain A c₁).re + (dicycleGain A c₂).re) / 2` on an undirected
permutation pair `C : Sym2 (Equiv.Perm V)`. -/
@[expose] noncomputable def realCycleGain (A : Matrix V V ℂ) (C : Sym2 (Equiv.Perm V)) : ℝ :=
  C.lift ⟨fun c₁ c₂ ↦ ((dicycleGain A c₁).re + (dicycleGain A c₂).re) / 2, fun _ _ ↦ by ring⟩

theorem realCycleGain_def (A : Matrix V V ℂ) (C : Sym2 (Equiv.Perm V)) :
    realCycleGain A C =
      C.lift ⟨fun c₁ c₂ ↦ ((dicycleGain A c₁).re + (dicycleGain A c₂).re) / 2,
        fun _ _ ↦ by ring⟩ := rfl

theorem realCycleGain_mk (A : Matrix V V ℂ) (c₁ c₂ : Equiv.Perm V) :
    realCycleGain A s(c₁, c₂) = ((dicycleGain A c₁).re + (dicycleGain A c₂).re) / 2 := rfl

/-- For a Hermitian matrix `A`, `realCycleGain A s(c, c⁻¹) = (dicycleGain A c).re`. -/
@[simp]
theorem realCycleGain_pair_inv {A : Matrix V V ℂ} (hA : A.IsHermitian) (c : Equiv.Perm V) :
    realCycleGain A s(c, c⁻¹) = (dicycleGain A c).re := by
  rw [realCycleGain_mk, dicycleGain_inv_of_isHermitian hA c, Complex.star_def, Complex.conj_re]
  ring

/-- For a Hermitian matrix `A`,
`dicycleGain A c + dicycleGain A c⁻¹ = 2 * realCycleGain A s(c, c⁻¹)`. -/
theorem dicycleGain_add_inv_of_isHermitian {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (c : Equiv.Perm V) :
    dicycleGain A c + dicycleGain A c⁻¹ = (2 : ℂ) * (realCycleGain A s(c, c⁻¹) : ℂ) := by
  rw [dicycleGain_inv_of_isHermitian hA c, realCycleGain_pair_inv hA c, Complex.star_def,
    Complex.add_conj]
  push_cast; ring

/-- The vertex support of an unordered pair of permutations `C : Sym2 (Equiv.Perm V)`. -/
@[expose] def cycleSupport (C : Sym2 (Equiv.Perm V)) : Finset V :=
  C.lift ⟨fun c₁ c₂ ↦ c₁.support ∪ c₂.support, fun _ _ ↦ Finset.union_comm _ _⟩

theorem cycleSupport_def (C : Sym2 (Equiv.Perm V)) :
    cycleSupport C =
      C.lift ⟨fun c₁ c₂ ↦ c₁.support ∪ c₂.support, fun _ _ ↦ Finset.union_comm _ _⟩ := rfl

theorem cycleSupport_mk (c₁ c₂ : Equiv.Perm V) :
    cycleSupport s(c₁, c₂) = c₁.support ∪ c₂.support := rfl

@[simp]
theorem cycleSupport_pair_inv (c : Equiv.Perm V) : cycleSupport s(c, c⁻¹) = c.support := by
  simp [cycleSupport_mk, Equiv.Perm.support_inv]

end DicyclesAndGains

section ElementarySubgraphs

variable {V : Type*}

/-- Pure-data representation of an elementary subgraph, consisting of a finset of undirected
edges (`K_2` components) and a finset of undirected cycles (`C_ℓ`, `ℓ ≥ 3`) represented as pairs
`s(c, c⁻¹)`. -/
@[ext]
structure ElementarySubgraph (V : Type*) where
  /-- The undirected edges (`2`-vertex components) of the elementary subgraph. -/
  edges : Finset (Sym2 V)
  /-- The undirected cycles (`s(c, c⁻¹)` with `#c.support ≥ 3`) of the elementary subgraph. -/
  cycles : Finset (Sym2 (Equiv.Perm V))

/-- The number of cycle components `c(H)` of an elementary subgraph `H`. -/
@[expose] def ElementarySubgraph.cycleCount (H : ElementarySubgraph V) : ℕ := #H.cycles

theorem ElementarySubgraph.cycleCount_def (H : ElementarySubgraph V) :
    H.cycleCount = #H.cycles := rfl

/-- The total number of components `k(H) = |E(H)| + c(H)` of an elementary subgraph `H`. -/
@[expose] def ElementarySubgraph.compCount (H : ElementarySubgraph V) : ℕ := #H.edges + #H.cycles

theorem ElementarySubgraph.compCount_def (H : ElementarySubgraph V) :
    H.compCount = #H.edges + #H.cycles := rfl

variable [Fintype V] [DecidableEq V]

/-- Decidable equality on `ElementarySubgraph V`. -/
instance instDecidableEqElementarySubgraph : DecidableEq (ElementarySubgraph V) :=
  fun H₁ H₂ ↦ decidable_of_iff (H₁.edges = H₂.edges ∧ H₁.cycles = H₂.cycles)
    ⟨fun ⟨h1, h2⟩ ↦ ElementarySubgraph.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- The finite set of vertices covered by an `ElementarySubgraph`. -/
@[expose] def ElementarySubgraph.verts (H : ElementarySubgraph V) : Finset V :=
  H.edges.biUnion Sym2.toFinset ∪ H.cycles.biUnion cycleSupport

theorem ElementarySubgraph.verts_def (H : ElementarySubgraph V) :
    H.verts = H.edges.biUnion Sym2.toFinset ∪ H.cycles.biUnion cycleSupport := rfl

/-- Predicate characterizing when `H : ElementarySubgraph V` is an elementary subgraph of `G` on
`k` vertices. -/
@[expose] def IsElementarySubgraph (G : SimpleGraph V) (k : ℕ) (H : ElementarySubgraph V) : Prop :=
  (∀ e ∈ H.edges, e ∈ G.edgeSet) ∧
    (∀ C ∈ H.cycles, ∃ c, IsGraphDicycle G c ∧ C = s(c, c⁻¹)) ∧
    (∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
    (∀ ⦃C₁⦄, C₁ ∈ H.cycles → ∀ ⦃C₂⦄, C₂ ∈ H.cycles → C₁ ≠ C₂ →
      Disjoint (cycleSupport C₁) (cycleSupport C₂)) ∧
    (∀ ⦃e⦄, e ∈ H.edges → ∀ ⦃C⦄, C ∈ H.cycles → Disjoint e.toFinset (cycleSupport C)) ∧
    #H.verts = k

theorem isElementarySubgraph_def (G : SimpleGraph V) (k : ℕ) (H : ElementarySubgraph V) :
    IsElementarySubgraph G k H =
      ((∀ e ∈ H.edges, e ∈ G.edgeSet) ∧
        (∀ C ∈ H.cycles, ∃ c, IsGraphDicycle G c ∧ C = s(c, c⁻¹)) ∧
        (∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → e₁ ≠ e₂ →
          Disjoint e₁.toFinset e₂.toFinset) ∧
        (∀ ⦃C₁⦄, C₁ ∈ H.cycles → ∀ ⦃C₂⦄, C₂ ∈ H.cycles → C₁ ≠ C₂ →
          Disjoint (cycleSupport C₁) (cycleSupport C₂)) ∧
        (∀ ⦃e⦄, e ∈ H.edges → ∀ ⦃C⦄, C ∈ H.cycles → Disjoint e.toFinset (cycleSupport C)) ∧
        #H.verts = k) := rfl

@[grind =]
theorem isElementarySubgraph_iff {G : SimpleGraph V} {k : ℕ} {H : ElementarySubgraph V} :
    IsElementarySubgraph G k H ↔
      (∀ e ∈ H.edges, e ∈ G.edgeSet) ∧
        (∀ C ∈ H.cycles, ∃ c, IsGraphDicycle G c ∧ C = s(c, c⁻¹)) ∧
        (∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → e₁ ≠ e₂ →
          Disjoint e₁.toFinset e₂.toFinset) ∧
        (∀ ⦃C₁⦄, C₁ ∈ H.cycles → ∀ ⦃C₂⦄, C₂ ∈ H.cycles → C₁ ≠ C₂ →
          Disjoint (cycleSupport C₁) (cycleSupport C₂)) ∧
        (∀ ⦃e⦄, e ∈ H.edges → ∀ ⦃C⦄, C ∈ H.cycles → Disjoint e.toFinset (cycleSupport C)) ∧
        #H.verts = k := Iff.rfl

/-- Extract the elementary subgraph of a permutation `σ`, sending its `2`-cycles to undirected
edges and its cycles of length `≥ 3` to undirected pairs `s(c, c⁻¹)`. -/
@[expose] def toElementarySubgraph (σ : Equiv.Perm V) : ElementarySubgraph V where
  edges := (σ.cycleFactorsFinset.filter (fun c ↦ #c.support = 2)).biUnion
    (fun c ↦ c.support.image (fun u ↦ s(u, c u)))
  cycles := (σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.support)).image (fun c ↦ s(c, c⁻¹))

theorem toElementarySubgraph_def (σ : Equiv.Perm V) :
    toElementarySubgraph σ =
      ⟨(σ.cycleFactorsFinset.filter (fun c ↦ #c.support = 2)).biUnion
          (fun c ↦ c.support.image (fun u ↦ s(u, c u))),
        (σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.support)).image (fun c ↦ s(c, c⁻¹))⟩ := rfl

/-- The finite set of permutations of support size `k` whose arcs all lie in `G`. -/
@[expose] noncomputable def graphPerms (G : SimpleGraph V) (k : ℕ) : Finset (Equiv.Perm V) :=
  @Finset.filter _
    (fun σ : Equiv.Perm V ↦ #σ.support = k ∧ ∀ u ∈ σ.support, G.Adj u (σ u))
    (Classical.decPred _) Finset.univ

theorem graphPerms_def (G : SimpleGraph V) (k : ℕ) :
    graphPerms G k =
      @Finset.filter _
        (fun σ : Equiv.Perm V ↦ #σ.support = k ∧ ∀ u ∈ σ.support, G.Adj u (σ u))
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_graphPerms_iff {G : SimpleGraph V} {k : ℕ} {σ : Equiv.Perm V} :
    σ ∈ graphPerms G k ↔ #σ.support = k ∧ ∀ u ∈ σ.support, G.Adj u (σ u) := by
  classical simp [graphPerms]

/-- The finite set $\mathcal{E}_k(G)$ of all `k`-vertex elementary subgraphs of `G`. -/
@[expose] noncomputable def elementarySubgraphs (G : SimpleGraph V) (k : ℕ) :
    Finset (ElementarySubgraph V) := (graphPerms G k).image toElementarySubgraph

theorem elementarySubgraphs_def (G : SimpleGraph V) (k : ℕ) :
    elementarySubgraphs G k = (graphPerms G k).image toElementarySubgraph := rfl

private def swapOfEdge (e : Sym2 V) : Equiv.Perm V := e.lift ⟨Equiv.swap, Equiv.swap_comm⟩

omit [Fintype V] in
private theorem swapOfEdge_mk (u v : V) : swapOfEdge s(u, v) = Equiv.swap u v := rfl

omit [Fintype V] in
private theorem sym2_eq_of_toFinset_eq {e₁ e₂ : Sym2 V} (h : e₁.toFinset = e₂.toFinset) :
    e₁ = e₂ := Sym2.ext fun x ↦ by simp only [← Sym2.mem_toFinset, h]

omit [Fintype V] [DecidableEq V] in
private theorem not_disjoint_self_of_pos {s : Finset V} (h : 0 < #s) : ¬ Disjoint s s :=
  fun hd ↦ let ⟨_, hu⟩ := Finset.card_pos.mp h; Finset.disjoint_left.mp hd hu hu

omit [Fintype V] in
private theorem isCycle_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) : (swapOfEdge e).IsCycle :=
  Sym2.ind (fun _ _ h ↦ Equiv.Perm.isCycle_swap (Sym2.mk_isDiag_iff.not.mp h)) e he

private theorem support_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    (swapOfEdge e).support = e.toFinset :=
  Sym2.ind (fun _ _ h ↦
    (Equiv.Perm.support_swap (Sym2.mk_isDiag_iff.not.mp h)).trans Sym2.toFinset_mk_eq.symm) e he

private theorem card_support_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    #(swapOfEdge e).support = 2 := by
  rw [support_swapOfEdge he, Sym2.card_toFinset_of_not_isDiag e he]

private theorem adj_swapOfEdge {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet)
    {u : V} (hu : u ∈ (swapOfEdge e).support) : G.Adj u (swapOfEdge e u) :=
  Sym2.ind (fun a b (hab : G.Adj a b) hu ↦ by
    rw [swapOfEdge_mk, Equiv.Perm.support_swap (G.ne_of_adj hab)] at hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · simpa [swapOfEdge_mk] using hab
    · rw [Finset.mem_singleton.mp h]; simpa [swapOfEdge_mk] using hab.symm) e he hu

private theorem isCycle_eq_swap_of_card_two {c : Equiv.Perm V} (hc : c.IsCycle)
    (h2 : #c.support = 2) {u : V} (hu : u ∈ c.support) : c = Equiv.swap u (c u) := by
  have hsq : c ^ 2 = 1 := by rw [← h2, ← hc.orderOf, pow_orderOf_eq_one]
  exact hc.eq_swap_of_apply_apply_eq_self (Equiv.Perm.mem_support.mp hu)
    (by simpa [sq] using congrFun (congrArg DFunLike.coe hsq) u)

private theorem mem_toElementarySubgraph_edges_iff {σ : Equiv.Perm V} {e : Sym2 V} :
    e ∈ (toElementarySubgraph σ).edges ↔ ¬ e.IsDiag ∧ swapOfEdge e ∈ σ.cycleFactorsFinset := by
  simp only [toElementarySubgraph, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
  refine ⟨?_, fun ⟨hnd, hm⟩ ↦ Sym2.ind (fun u v hnd hm ↦ by
      rw [Sym2.mk_isDiag_iff] at hnd
      exact ⟨Equiv.swap u v, ⟨hm, by rw [Equiv.Perm.support_swap hnd, Finset.card_pair hnd]⟩,
        u, by simp [hnd], by simp⟩) e hnd hm⟩
  rintro ⟨c, ⟨hm, h2⟩, u, hu, rfl⟩
  refine ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm, ?_⟩
  rw [swapOfEdge_mk, ← isCycle_eq_swap_of_card_two (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1
    h2 hu]; exact hm

private theorem mem_toElementarySubgraph_cycles_iff {σ : Equiv.Perm V}
    {C : Sym2 (Equiv.Perm V)} :
    C ∈ (toElementarySubgraph σ).cycles ↔
      ∃ c ∈ σ.cycleFactorsFinset, 3 ≤ #c.support ∧ C = s(c, c⁻¹) := by
  simp only [toElementarySubgraph, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨c, ⟨hm, h3⟩, hEq⟩ ↦ ⟨c, hm, h3, hEq.symm⟩,
    fun ⟨c, hm, h3, hEq⟩ ↦ ⟨c, ⟨hm, h3⟩, hEq.symm⟩⟩

private theorem isElementarySubgraph_toElementarySubgraph {G : SimpleGraph V} {k : ℕ}
    {σ : Equiv.Perm V} (hσ : σ ∈ graphPerms G k) :
    IsElementarySubgraph G k (toElementarySubgraph σ) := by
  obtain ⟨hcard, hadj⟩ := mem_graphPerms_iff.mp hσ
  have hcadj : ∀ c ∈ σ.cycleFactorsFinset, ∀ u ∈ c.support, G.Adj u (c u) := fun c hc u hu ↦ by
    rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu]
    exact hadj u (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hu)
  have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
  refine ⟨fun e he ↦ ?_, fun C hC ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_,
    fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, fun e he C hC ↦ ?_, ?_⟩
  · obtain ⟨hnd, hm⟩ := mem_toElementarySubgraph_edges_iff.mp he
    induction e using Sym2.ind with | _ u v =>
      rw [Sym2.mk_isDiag_iff] at hnd
      simpa [Equiv.swap_apply_left] using hcadj (Equiv.swap u v) hm u (by simp [hnd])
  · obtain ⟨c, hm, h3, rfl⟩ := mem_toElementarySubgraph_cycles_iff.mp hC
    exact ⟨c, ⟨(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1, h3, hcadj c hm⟩, rfl⟩
  · obtain ⟨h1, hm₁⟩ := mem_toElementarySubgraph_edges_iff.mp he₁
    obtain ⟨h2, hm₂⟩ := mem_toElementarySubgraph_edges_iff.mp he₂
    rw [← support_swapOfEdge h1, ← support_swapOfEdge h2]
    exact (hdisj hm₁ hm₂ fun hEq ↦ hne <| sym2_eq_of_toFinset_eq <| by
      rw [← support_swapOfEdge h1, ← support_swapOfEdge h2, hEq]).disjoint_support
  · obtain ⟨c₁, hm₁, _, rfl⟩ := mem_toElementarySubgraph_cycles_iff.mp hC₁
    obtain ⟨c₂, hm₂, _, rfl⟩ := mem_toElementarySubgraph_cycles_iff.mp hC₂
    rw [cycleSupport_pair_inv, cycleSupport_pair_inv]
    exact (hdisj hm₁ hm₂ fun hEq ↦ hne (by rw [hEq])).disjoint_support
  · obtain ⟨hnd, hme⟩ := mem_toElementarySubgraph_edges_iff.mp he
    obtain ⟨c, hmc, h3, rfl⟩ := mem_toElementarySubgraph_cycles_iff.mp hC
    rw [← support_swapOfEdge hnd, cycleSupport_pair_inv]
    exact (hdisj hme hmc fun hEq ↦ by
      have := card_support_swapOfEdge hnd; rw [hEq] at this; omega).disjoint_support
  · rw [← hcard, ElementarySubgraph.verts_def]; congr 1; ext u
    rw [Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]
    simp only [Finset.mem_union, Finset.mem_biUnion]
    refine ⟨?_, fun ⟨c, hmc, hu⟩ ↦ ?_⟩
    · rintro (⟨e, he, hu⟩ | ⟨C, hC, hu⟩)
      · obtain ⟨hnd, hme⟩ := mem_toElementarySubgraph_edges_iff.mp he
        exact ⟨swapOfEdge e, hme, by rwa [support_swapOfEdge hnd]⟩
      · obtain ⟨c, hmc, _, rfl⟩ := mem_toElementarySubgraph_cycles_iff.mp hC
        exact ⟨c, hmc, by rwa [cycleSupport_pair_inv] at hu⟩
    · have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmc).1
      have h2le := hc_cyc.two_le_card_support
      by_cases h2 : #c.support = 2
      · refine Or.inl ⟨s(u, c u), mem_toElementarySubgraph_edges_iff.mpr
          ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm, ?_⟩, by simp⟩
        rw [swapOfEdge_mk, ← isCycle_eq_swap_of_card_two hc_cyc h2 hu]; exact hmc
      · exact Or.inr ⟨s(c, c⁻¹), mem_toElementarySubgraph_cycles_iff.mpr ⟨c, hmc, by omega, rfl⟩,
          by simpa [cycleSupport_pair_inv] using hu⟩

private theorem exists_graphPerm_of_subset {G : SimpleGraph V} {k : ℕ} {H : ElementarySubgraph V}
    (hH : IsElementarySubgraph G k H) (orient : Sym2 (Equiv.Perm V) → Equiv.Perm V)
    (horient : ∀ C ∈ H.cycles, IsGraphDicycle G (orient C) ∧ C = s(orient C, (orient C)⁻¹)) :
    ∃ σ ∈ graphPerms G k,
      σ.cycleFactorsFinset = H.edges.image swapOfEdge ∪ H.cycles.image orient ∧
        toElementarySubgraph σ = H := by
  classical
  let s : Finset (Equiv.Perm V) := H.edges.image swapOfEdge ∪ H.cycles.image orient
  have hnd : ∀ e ∈ H.edges, ¬ e.IsDiag := fun e he ↦ G.not_isDiag_of_mem_edgeSet (hH.1 e he)
  have hsw : ∀ e ∈ H.edges, (swapOfEdge e).support = e.toFinset :=
    fun e he ↦ support_swapOfEdge (hnd e he)
  have hcs : ∀ C ∈ H.cycles, (orient C).support = cycleSupport C := fun C hC ↦ by
    conv_rhs => rw [(horient C hC).2]
    exact (cycleSupport_pair_inv _).symm
  have hcyc : ∀ c ∈ s, c.IsCycle := fun c hc ↦ by
    simp only [s, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩
    · exact isCycle_swapOfEdge (hnd e he)
    · exact (horient C hC).1.isCycle
  have hdisj : (s : Set (Equiv.Perm V)).Pairwise Equiv.Perm.Disjoint := fun c₁ hc₁ c₂ hc₂ hne ↦ by
    rw [Equiv.Perm.disjoint_iff_disjoint_support]
    simp only [Finset.mem_coe, s, Finset.mem_union, Finset.mem_image] at hc₁ hc₂
    rcases hc₁ with ⟨e₁, he₁, rfl⟩ | ⟨C₁, hC₁, rfl⟩ <;>
      rcases hc₂ with ⟨e₂, he₂, rfl⟩ | ⟨C₂, hC₂, rfl⟩
    · rw [hsw e₁ he₁, hsw e₂ he₂]; exact hH.2.2.1 he₁ he₂ fun h ↦ hne (by rw [h])
    · rw [hsw e₁ he₁, hcs C₂ hC₂]; exact hH.2.2.2.2.1 he₁ hC₂
    · rw [hcs C₁ hC₁, hsw e₂ he₂]; exact (hH.2.2.2.2.1 he₂ hC₁).symm
    · rw [hcs C₁ hC₁, hcs C₂ hC₂]; exact hH.2.2.2.1 hC₁ hC₂ fun h ↦ hne (by rw [h])
  let σ : Equiv.Perm V := s.noncommProd id (hdisj.mono' fun _ _ h ↦ h.commute)
  have hcf : σ.cycleFactorsFinset = s :=
    Equiv.Perm.cycleFactorsFinset_eq_finset.mpr ⟨hcyc, hdisj, rfl⟩
  have hsupp : σ.support = H.verts := by
    ext u
    rw [Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset, hcf,
      ElementarySubgraph.verts_def]
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    exact ⟨fun ⟨_, h, hu⟩ ↦ h.elim (fun ⟨e, he, hEq⟩ ↦ Or.inl ⟨e, he, hsw e he ▸ hEq ▸ hu⟩)
        (fun ⟨C, hC, hEq⟩ ↦ Or.inr ⟨C, hC, hcs C hC ▸ hEq ▸ hu⟩),
      fun h ↦ h.elim (fun ⟨e, he, hu⟩ ↦ ⟨swapOfEdge e, Or.inl ⟨e, he, rfl⟩, (hsw e he).symm ▸ hu⟩)
        (fun ⟨C, hC, hu⟩ ↦ ⟨orient C, Or.inr ⟨C, hC, rfl⟩, (hcs C hC).symm ▸ hu⟩)⟩
  refine ⟨σ, mem_graphPerms_iff.mpr ⟨by rw [hsupp, hH.2.2.2.2.2], fun u hu ↦ ?_⟩, hcf, ?_⟩
  · obtain ⟨c, hc, huc⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hu
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u huc, hcf] at *
    simp only [s, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩
    · exact adj_swapOfEdge (hH.1 e he) huc
    · exact (horient C hC).1.adj_apply huc
  · ext e
    · rw [mem_toElementarySubgraph_edges_iff, hcf]
      simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun he ↦ ⟨hnd e he, Or.inl ⟨e, he, rfl⟩⟩⟩
      rintro ⟨he_nd, ⟨e', he', hEq⟩ | ⟨C, hC, hEq⟩⟩
      · exact (sym2_eq_of_toFinset_eq <| (hsw e' he').symm.trans
          (by rw [hEq, support_swapOfEdge he_nd])) ▸ he'
      · have h2 := card_support_swapOfEdge he_nd; rw [← hEq] at h2
        linarith [(horient C hC).1.three_le_card_support]
    · rw [mem_toElementarySubgraph_cycles_iff, hcf]
      simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hC ↦ ⟨orient e, Or.inr ⟨e, hC, rfl⟩,
        (horient e hC).1.three_le_card_support, (horient e hC).2⟩⟩
      rintro ⟨c, (⟨e', he', rfl⟩ | ⟨C', hC', rfl⟩), h3, rfl⟩
      · have := card_support_swapOfEdge (hnd e' he'); omega
      · rwa [← (horient C' hC').2]

/-- Membership in `elementarySubgraphs G k` is equivalent to `IsElementarySubgraph G k`. -/
@[simp, grind =]
theorem mem_elementarySubgraphs_iff {G : SimpleGraph V} {k : ℕ} {H : ElementarySubgraph V} :
    H ∈ elementarySubgraphs G k ↔ IsElementarySubgraph G k H := by
  rw [elementarySubgraphs_def, Finset.mem_image]
  refine ⟨fun ⟨_, hσ, hEq⟩ ↦ hEq ▸ isElementarySubgraph_toElementarySubgraph hσ, fun hH ↦ ?_⟩
  classical
  let orient : Sym2 (Equiv.Perm V) → Equiv.Perm V := fun C ↦
    if hC : C ∈ H.cycles then (hH.2.1 C hC).choose else 1
  obtain ⟨σ, hσ, _, hto⟩ := exists_graphPerm_of_subset hH orient fun C hC ↦ by
    simp only [orient, hC, ↓reduceDIte]; exact (hH.2.1 C hC).choose_spec
  exact ⟨σ, hσ, hto⟩

end ElementarySubgraphs

section WalkDicycleBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem walk_support_eq_cons {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support = u :: w.support.tail := by cases w <;> rfl

private def permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) :
    ∀ (k : ℕ) (x : V), x ∈ c.support → G.Walk x ((c ^ k) x)
  | 0, _, _ => Walk.nil
  | k + 1, x, hx => Walk.cons (hadj x hx)
      ((permWalk hadj k (c x) (Equiv.Perm.apply_mem_support.mpr hx)).copy rfl
        (by rw [← Equiv.Perm.mul_apply, ← pow_succ]))

private theorem length_permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.support) :
    (permWalk hadj k x hx).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [permWalk, Walk.length_cons, Walk.length_copy, ih]

private theorem walkGain_permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) (A : Matrix V V ℂ) :
    ∀ (k : ℕ) (x : V) (hx : x ∈ c.support),
      walkGain A (permWalk hadj k x hx) =
        ∏ i ∈ Finset.range k, A ((c ^ i) x) (c ((c ^ i) x))
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    rw [permWalk, walkGain_cons, walkGain_copy,
      walkGain_permWalk hadj A k (c x) (Equiv.Perm.apply_mem_support.mpr hx),
      Finset.prod_range_succ', pow_zero, Equiv.Perm.coe_one, id_eq, mul_comm (A x (c x))]
    congr 1

private theorem support_tail_permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.support) :
    (permWalk hadj k x hx).support.tail = (List.range k).map (fun i ↦ (c ^ (i + 1)) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [permWalk, Walk.support_cons, List.tail_cons, Walk.support_copy,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
    rw [walk_support_eq_cons, ih (c x) (Equiv.Perm.apply_mem_support.mpr hx)]
    exact congrArg (c x :: ·) <|
      List.map_congr_left fun i _ ↦ by rw [← Equiv.Perm.mul_apply, ← pow_succ]

private theorem edges_permWalk {G : SimpleGraph V} {c : Equiv.Perm V}
    (hadj : ∀ x ∈ c.support, G.Adj x (c x)) (k : ℕ) (x : V) (hx : x ∈ c.support) :
    (permWalk hadj k x hx).edges =
      (List.range k).map (fun i ↦ s((c ^ i) x, (c ^ (i + 1)) x)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [permWalk, Walk.edges_cons, Walk.edges_copy, List.range_succ_eq_map, List.map_cons,
      List.map_map, Function.comp_def, pow_zero, Equiv.Perm.coe_one, id_eq]
    rw [ih (c x) (Equiv.Perm.apply_mem_support.mpr hx)]
    exact congrArg (s(x, c x) :: ·) <|
      List.map_congr_left fun i _ ↦ by simp only [← Equiv.Perm.mul_apply, ← pow_succ]

/-- Every directed graph cycle `c` of `G` and vertex `u ∈ c.support` determines a closed cycle
walk `w : G.Walk u u` of the same length and exact same walk gain for every matrix `A`. -/
theorem dicycle_to_walk {G : SimpleGraph V} {c : Equiv.Perm V} (hc : IsGraphDicycle G c)
    {u : V} (hu : u ∈ c.support) :
    ∃ w : G.Walk u u, w.IsCycle ∧ w.length = #c.support ∧
      ∀ A : Matrix V V ℂ, walkGain A w = dicycleGain A c := by
  have hord : orderOf c = #c.support := hc.isCycle.orderOf
  have hend : (c ^ #c.support) u = u := by
    rw [← hord, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
  let w : G.Walk u u := (permWalk (fun x hx ↦ hc.adj_apply hx) #c.support u hu).copy rfl hend
  have hsub : ∀ a b, a ≤ b → b < #c.support → (c ^ a) u = (c ^ b) u → a = b := by
    intro a b hab hb hEq
    have hba : (c ^ (b - a)) u = u := (c ^ a).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab, hEq]
    have hdvd : #c.support ∣ (b - a) := hord ▸ orderOf_dvd_of_pow_eq_one
      ((hc.isCycle.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hu)).mpr hba)
    have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  have hinj : ∀ i < #c.support, ∀ j < #c.support, (c ^ i) u = (c ^ j) u → i = j :=
    fun i hi j hj hij ↦ (le_total i j).elim (fun h ↦ hsub i j h hj hij)
      (fun h ↦ (hsub j i h hi hij.symm).symm)
  have hw_cyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, fun hnil ↦ by
      have h0 : w.length = 0 := by rw [hnil]; rfl
      rw [Walk.length_copy, length_permWalk] at h0; linarith [hc.three_le_card_support], ?_⟩
    · rw [Walk.edges_copy, edges_permWalk, List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj heq; rw [List.mem_range] at hi hj
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hinj i hi j hj h1
      · have h1' : (c ^ i) u = c ((c ^ j) u) := by
          simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using h1
        have h2' : c ((c ^ i) u) = (c ^ j) u := by
          simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using h2
        exact (hc.apply_apply_ne_self (Equiv.Perm.pow_apply_mem_support.mpr hu)
          (h1' ▸ h2')).elim
    · rw [Walk.support_copy, support_tail_permWalk, List.nodup_map_iff_inj_on List.nodup_range]
      intro i hi j hj heq; rw [List.mem_range] at hi hj
      exact hinj i hi j hj (c.injective (by
        simpa only [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply] using heq))
  refine ⟨w, hw_cyc, by rw [Walk.length_copy, length_permWalk], fun A ↦ ?_⟩
  rw [walkGain_copy, walkGain_permWalk, dicycleGain_def]
  refine Finset.prod_bij (fun i _ ↦ (c ^ i) u)
    (fun _ _ ↦ Equiv.Perm.pow_apply_mem_support.mpr hu)
    (fun i hi j hj hEq ↦ hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hEq)
    (fun v hv ↦ by
      obtain ⟨i, hi⟩ := hc.isCycle.exists_pow_eq
        (Equiv.Perm.mem_support.mp hu) (Equiv.Perm.mem_support.mp hv)
      refine ⟨i % #c.support, Finset.mem_range.mpr (Nat.mod_lt _ (by
        linarith [hc.three_le_card_support])), ?_⟩
      have hdiv : i = #c.support * (i / #c.support) + i % #c.support :=
        (Nat.div_add_mod i #c.support).symm
      calc (c ^ (i % #c.support)) u
          = ((c ^ #c.support) ^ (i / #c.support) * c ^ (i % #c.support)) u := by
              rw [← hord, pow_orderOf_eq_one, one_pow, one_mul]
        _ = (c ^ i) u := by rw [← pow_mul, ← pow_add, ← hdiv]
        _ = v := hi)
    (fun _ _ ↦ rfl)

omit [Fintype V] [DecidableEq V] in
private theorem walkGain_eq_prod_getVert {G : SimpleGraph V} (A : Matrix V V ℂ) :
    ∀ {a b : V} (q : G.Walk a b),
      walkGain A q = ∏ i : Fin q.length, A (q.getVert i.1) (q.getVert (i.1 + 1))
  | _, _, .nil => (Fin.prod_univ_zero _).symm
  | _, _, .cons (v := d) _ r => by
    rw [walkGain_cons, Walk.length_cons, Fin.prod_univ_succ, walkGain_eq_prod_getVert A r]
    congr 1; cases r <;> rfl

omit [Fintype V] [DecidableEq V] in
private theorem getVert_eq_getElem_support {G : SimpleGraph V} :
    ∀ {a b : V} (q : G.Walk a b) (i : ℕ) (hi : i < q.support.length),
      q.getVert i = q.support[i]'hi
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, i + 1, hi => by simp [Walk.support_nil] at hi
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ r, i + 1, hi => by
    simpa [Walk.support_cons] using getVert_eq_getElem_support r i (Nat.succ_lt_succ_iff.mp hi)

/-- Every closed cycle walk `w : G.Walk u u` in `G` yields a directed graph cycle
`c : Equiv.Perm V` of `G` with `#c.support = w.length` and `dicycleGain A c = walkGain A w` for
every matrix `A`. -/
theorem walk_to_dicycle {G : SimpleGraph V} {u : V} {w : G.Walk u u} (hw : w.IsCycle) :
    ∃ c : Equiv.Perm V, IsGraphDicycle G c ∧ #c.support = w.length ∧
      ∀ A : Matrix V V ℂ, dicycleGain A c = walkGain A w := by
  let L : List V := w.support.tail
  have hnodup : L.Nodup := hw.support_nodup
  have hlen : L.length = w.length := by simp [L, Walk.length_support]
  have h3 : 3 ≤ L.length := hlen ▸ hw.three_le_length
  have hcard : #L.formPerm.support = L.length := by
    rw [List.support_formPerm_of_nodup L hnodup fun x hx ↦ by
      have : L.length = 1 := hx ▸ rfl; omega, List.toFinset_card_of_nodup hnodup]
  have hws : w.support = u :: L := walk_support_eq_cons w
  have hchain : (u :: L).IsChain G.Adj := hws ▸ Walk.isChain_adj_support w
  have hadj : ∀ x ∈ L.formPerm.support, G.Adj x (L.formPerm x) := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ :=
      List.getElem_of_mem (List.mem_of_formPerm_apply_ne (Equiv.Perm.mem_support.mp hx))
    rw [List.formPerm_apply_getElem L hnodup i hi]
    by_cases hlt : i + 1 < L.length
    · rw [show L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i + 1]'hlt from by
        congr 1; exact Nat.mod_eq_of_lt hlt]
      exact List.isChain_iff_getElem.mp hchain.tail i hlt
    · have hneL : L ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlast : L[i]'hi = u := by
        have hl := Walk.getLast_support w
        rw [show w.support.getLast (Walk.support_ne_nil w) = L.getLast hneL by
          simp [hws, List.getLast_cons hneL], List.getLast_eq_getElem] at hl
        exact (show L[i]'hi = L[L.length - 1]'(by omega) by congr 1; omega).trans hl
      rw [hlast, show L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) from by
        congr 1; rw [show i + 1 = L.length by omega, Nat.mod_self]]
      exact List.isChain_iff_getElem.mp hchain 0 (by simp; omega)
  refine ⟨L.formPerm, ⟨List.isCycle_formPerm hnodup (by omega), hcard ▸ h3, hadj⟩,
    hcard ▸ hlen, fun A ↦ ?_⟩
  cases hw_eq : w with
  | nil => exact (hw.ne_nil hw_eq).elim
  | @cons _ v _ huv q =>
    have hL_eq : L = q.support := by simp [L, hw_eq]
    have hnodup_q : q.support.Nodup := hL_eq ▸ hnodup
    have h3_q : 3 ≤ q.support.length := hL_eq ▸ h3
    have hsupp_eq : q.support.formPerm.support = q.support.toFinset :=
      List.support_formPerm_of_nodup q.support hnodup_q fun x hx ↦ by
        have : q.support.length = 1 := hx ▸ rfl; omega
    rw [hL_eq, dicycleGain_def, walkGain_cons, walkGain_eq_prod_getVert A q]
    have hbij : ∏ x ∈ q.support.formPerm.support, A x (q.support.formPerm x) =
        ∏ i : Fin q.support.length, A q.support[i.1] (q.support.formPerm q.support[i.1]) := by
      refine (Finset.prod_bij (fun (i : Fin q.support.length) _ ↦ q.support[i.1])
        (fun i _ ↦ hsupp_eq ▸ List.mem_toFinset.mpr (List.getElem_mem _))
        (fun i _ j _ hEq ↦ Fin.ext (hnodup_q.getElem_inj_iff.mp hEq))
        (fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ :=
            List.getElem_of_mem (List.mem_toFinset.mp (hsupp_eq ▸ hx))
          exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [hbij]
    let e : Fin (q.length + 1) ≃ Fin q.support.length := finCongr (Walk.length_support q).symm
    rw [← Fintype.prod_equiv e _ _ (fun _ ↦ rfl), Fin.prod_univ_castSucc, mul_comm (A u v)]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi0 : i.1 < q.support.length := (e i.castSucc).2
      have hi1 : i.1 + 1 < q.support.length := by
        rw [Walk.length_support]; exact Nat.add_lt_add_right i.2 1
      have hfp : q.support.formPerm (q.support[i.1]'hi0) = q.support[i.1 + 1]'hi1 := by
        rw [List.formPerm_apply_getElem q.support hnodup_q i.1 hi0]
        congr 1; exact Nat.mod_eq_of_lt hi1
      change A (q.support[i.1]'hi0) (q.support.formPerm (q.support[i.1]'hi0)) =
        A (q.getVert i.1) (q.getVert (i.1 + 1))
      rw [hfp, getVert_eq_getElem_support q i.1 hi0, getVert_eq_getElem_support q (i.1 + 1) hi1]
    · have hlast_idx : q.length < q.support.length := by rw [Walk.length_support]; omega
      have hlast : q.support[q.length]'hlast_idx = u :=
        (getVert_eq_getElem_support q q.length hlast_idx).symm.trans (Walk.getVert_length q)
      have hfirst : q.support[0]'(by omega) = v :=
        (getVert_eq_getElem_support q 0 (by omega)).symm.trans (Walk.getVert_zero q)
      have hfp_last : q.support.formPerm (q.support[q.length]'hlast_idx) = v := by
        rw [List.formPerm_apply_getElem q.support hnodup_q q.length hlast_idx]
        refine (show q.support[(q.length + 1) % q.support.length]'(Nat.mod_lt _ (by omega)) =
          q.support[0]'(by omega) from ?_).trans hfirst
        congr 1; rw [Walk.length_support q, Nat.mod_self]
      change A (q.support[q.length]'hlast_idx)
        (q.support.formPerm (q.support[q.length]'hlast_idx)) = A u v
      rw [hfp_last, hlast]

end WalkDicycleBridge

section SachsTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

private def permCoeffWeight (A : Matrix V V ℂ) (k : ℕ) (σ : Equiv.Perm V) : ℂ :=
  (-1 : ℂ) ^ k * ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ u ∈ σ.support, A u (σ u)

private theorem support_eq_biUnion_cycleFactorsFinset (σ : Equiv.Perm V) :
    σ.support = σ.cycleFactorsFinset.biUnion Equiv.Perm.support :=
  Finset.ext fun _ ↦ by
    rw [Finset.mem_biUnion, Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]

private theorem permCoeffWeight_eq_prod_cycleFactorsFinset (A : Matrix V V ℂ) {k : ℕ}
    {σ : Equiv.Perm V} (hk : #σ.support = k) :
    permCoeffWeight A k σ = ∏ c ∈ σ.cycleFactorsFinset, (-dicycleGain A c) := by
  have hcard : k = ∑ c ∈ σ.cycleFactorsFinset, #c.support := by
    rw [← hk, support_eq_biUnion_cycleFactorsFinset σ, Finset.card_biUnion]
    exact fun c₁ hc₁ c₂ hc₂ hne ↦
      (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc₁ hc₂ hne).disjoint_support
  have hpow : (-1 : ℂ) ^ k = ∏ c ∈ σ.cycleFactorsFinset, (-1 : ℂ) ^ #c.support := by
    rw [hcard, Finset.prod_pow_eq_pow_sum]
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) =
      ∏ c ∈ σ.cycleFactorsFinset, ((Equiv.Perm.sign c : ℤ) : ℂ) := by
    let φ : Equiv.Perm V →* ℂ :=
      ((Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ)).comp Equiv.Perm.sign
    have h1 := congrArg φ (Equiv.Perm.cycleFactorsFinset_noncommProd σ)
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod] at h1
    simpa [φ] using h1.symm
  have hprod : ∏ u ∈ σ.support, A u (σ u) = ∏ c ∈ σ.cycleFactorsFinset, dicycleGain A c := by
    rw [support_eq_biUnion_cycleFactorsFinset σ, Finset.prod_biUnion fun _ h₁ _ h₂ hne ↦
      (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ h₁ h₂ hne).disjoint_support]
    exact Finset.prod_congr rfl fun c hc ↦ Finset.prod_congr rfl fun u hu ↦ by
      rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu]
  rw [permCoeffWeight, hpow, hsign, hprod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c hc ↦ ?_
  have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hcsign : (-1 : ℂ) ^ #c.support * ((Equiv.Perm.sign c : ℤ) : ℂ) = -1 := by
    rw [hcyc.sign, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    push_cast; rw [← neg_mul_eq_mul_neg, ← mul_pow]; norm_num
  rw [hcsign, neg_one_mul]

private theorem charpolyCoeff_eq_sum_validPerms {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) {k : ℕ} (hk : k ≤ Fintype.card V) :
    charpolyCoeff A k = ∑ σ ∈ graphPerms (matrixGraph A) k, permCoeffWeight A k σ := by
  classical
  rw [charpolyCoeff_of_le A hk, Matrix.charpoly_coeff_eq_sum_minors A k hk, Finset.mul_sum]
  have hsingle : ∀ s ∈ Finset.univ.powersetCard k,
      (-1 : ℂ) ^ k * (A.submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
        ∑ σ ∈ (graphPerms (matrixGraph A) k).filter (fun σ ↦ σ.support = s),
          permCoeffWeight A k σ := fun s hs ↦ by
    have hscard : #s = k := (Finset.mem_powersetCard.mp hs).2
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    let T : Finset (Equiv.Perm s) :=
      Finset.univ.filter fun τ ↦ ∀ x : s, (matrixGraph A).Adj x.1 (τ x).1
    have hsupp_of : ∀ τ ∈ T, τ.ofSubtype.support = s := fun τ hτ ↦ Finset.ext fun u ↦ by
      rw [Equiv.Perm.mem_support]
      by_cases hu : u ∈ s
      · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
        simp [hu, ((matrixGraph A).ne_of_adj ((Finset.mem_filter.mp hτ).2 ⟨u, hu⟩)).symm]
      · simp [Equiv.Perm.ofSubtype_apply_of_not_mem τ hu, hu]
    have hrestrict :
        ∑ τ : Equiv.Perm s, Equiv.Perm.sign τ • ∏ x : s, A x.1 (τ x).1 =
          ∑ τ ∈ T, ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ x : s, A x.1 (τ x).1 := by
      rw [Finset.sum_subset (Finset.subset_univ T)]
      · exact Finset.sum_congr rfl fun _ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
      · intro τ _ hnot
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
        obtain ⟨x, hx⟩ := hnot
        have hzero : A x.1 (τ x).1 = 0 := by
          by_contra hne; exact hx (hA.matrixGraph_adj_iff.mpr hne)
        rw [Finset.prod_eq_zero (Finset.mem_univ x) hzero, mul_zero]
    rw [hrestrict, Finset.mul_sum]
    refine Finset.sum_nbij (fun τ : Equiv.Perm s ↦ τ.ofSubtype)
      (fun τ hτ ↦ Finset.mem_filter.mpr ⟨mem_graphPerms_iff.mpr ⟨by rw [hsupp_of τ hτ, hscard],
        fun u hu ↦ by
          rw [hsupp_of τ hτ] at hu; rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
          exact (Finset.mem_filter.mp hτ).2 ⟨u, hu⟩⟩, hsupp_of τ hτ⟩)
      (fun τ₁ _ τ₂ _ hEq ↦ Equiv.ext fun x ↦ Subtype.ext <| by
        simpa only [Equiv.Perm.ofSubtype_apply_of_mem _ x.2] using
          congrFun (congrArg DFunLike.coe hEq) x.1)
      (fun σ hσ ↦ by
        obtain ⟨hval, hsuppσ⟩ := Finset.mem_filter.mp hσ
        refine ⟨σ.subtypePerm fun x ↦ by rw [← hsuppσ, Equiv.Perm.apply_mem_support],
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun x ↦ (mem_graphPerms_iff.mp hval).2 x.1 (hsuppσ ▸ x.2)⟩), Equiv.ext fun x ↦ ?_⟩
        by_cases hx : x ∈ s
        · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
          exact (Equiv.Perm.notMem_support.mp (hsuppσ ▸ hx)).symm)
      (fun τ hτ ↦ by
        rw [permCoeffWeight, Equiv.Perm.sign_ofSubtype, hsupp_of τ hτ, ← Finset.prod_coe_sort s,
          mul_assoc]
        congr 2
        exact Finset.prod_congr rfl fun x _ ↦ by
          rw [Equiv.Perm.ofSubtype_apply_of_mem τ x.2])
  rw [Finset.sum_congr rfl hsingle]
  exact Finset.sum_fiberwise_of_maps_to
    (fun σ hσ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_graphPerms_iff.mp hσ).1⟩) _

private theorem sum_powerset_prod {α R : Type*} [DecidableEq α] [CommSemiring R]
    (S : Finset α) (f₀ f₁ : α → R) :
    ∑ F ∈ S.powerset, ∏ x ∈ S, (if x ∈ F then f₁ x else f₀ x) = ∏ x ∈ S, (f₀ x + f₁ x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image, Finset.prod_insert ha]
    · have h0 : ∑ F ∈ S.powerset, ∏ x ∈ insert a S, (if x ∈ F then f₁ x else f₀ x) =
          f₀ a * ∑ F ∈ S.powerset, ∏ x ∈ S, (if x ∈ F then f₁ x else f₀ x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun F hF ↦ ?_
        have haF : a ∉ F := fun h ↦ ha (Finset.mem_powerset.mp hF h)
        rw [Finset.prod_insert ha]; simp [haF]
      have h1 : ∑ F ∈ S.powerset, ∏ x ∈ insert a S, (if x ∈ insert a F then f₁ x else f₀ x) =
          f₁ a * ∑ F ∈ S.powerset, ∏ x ∈ S, (if x ∈ F then f₁ x else f₀ x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        rw [Finset.prod_insert ha]; simp only [Finset.mem_insert_self, ↓reduceIte]; congr 1
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
        simp [Finset.mem_insert, hxa]
      rw [h0, h1, ih, add_mul]
    · intro F₁ hF₁ F₂ hF₂ hEq
      have h1 : a ∉ F₁ := fun h ↦ ha (Finset.mem_powerset.mp hF₁ h)
      have h2 : a ∉ F₂ := fun h ↦ ha (Finset.mem_powerset.mp hF₂ h)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (fun s ↦ s.erase a) hEq
    · rw [Finset.disjoint_left]; intro F hF₁ hF₂
      obtain ⟨F', _, rfl⟩ := Finset.mem_image.mp hF₂
      exact ha (Finset.mem_powerset.mp hF₁ (Finset.mem_insert_self a F'))

private theorem permCoeffWeight_eq_prod_of_graphPerm {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) {k : ℕ} {σ : Equiv.Perm V}
    (hσ : σ ∈ graphPerms (matrixGraph A) k) :
    permCoeffWeight A k σ =
      (-1 : ℂ) ^ #(toElementarySubgraph σ).edges *
        ∏ c ∈ σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.support), (-dicycleGain A c) := by
  classical
  obtain ⟨hk, hadj⟩ := mem_graphPerms_iff.mp hσ
  rw [permCoeffWeight_eq_prod_cycleFactorsFinset A hk]
  let F₂ := σ.cycleFactorsFinset.filter (fun c ↦ #c.support = 2)
  let F₃ := σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.support)
  have hpart : σ.cycleFactorsFinset = F₂ ∪ F₃ := by
    ext c; simp only [F₂, F₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hc ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have h2le := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
    by_cases h2 : #c.support = 2
    · exact Or.inl ⟨hc, h2⟩
    · exact Or.inr ⟨hc, by omega⟩
  conv_lhs => rw [hpart]
  rw [Finset.prod_union (Finset.disjoint_left.mpr fun c h₂ h₃ ↦ by
    have := (Finset.mem_filter.mp h₂).2; have := (Finset.mem_filter.mp h₃).2; omega)]
  congr 1
  have hprod₂ : ∏ c ∈ F₂, (-dicycleGain A c) = ∏ _c ∈ F₂, (-1 : ℂ) := by
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    obtain ⟨hm, hc2⟩ := Finset.mem_filter.mp hc
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.support)
    have hcu : c u ≠ u := Equiv.Perm.mem_support.mp hu
    have hswap := isCycle_eq_swap_of_card_two
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 hc2 hu
    have hadju : (matrixGraph A).Adj u (c u) := by
      rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).2 u hu]
      exact hadj u (Equiv.Perm.mem_cycleFactorsFinset_support_le hm hu)
    have hdic : dicycleGain A c = 1 := by
      rw [dicycleGain_def, show c.support = {u, c u} from
        by conv_lhs => rw [hswap]; exact Equiv.Perm.support_swap hcu.symm,
        Finset.prod_pair hcu.symm, show c (c u) = u from by conv_lhs => rw [hswap]; simp]
      exact hA.mul_swap_eq_one_of_ne_zero (hA.matrixGraph_adj_iff.mp hadju)
    rw [hdic]
  rw [hprod₂, Finset.prod_const]; congr 1
  symm
  refine Finset.card_nbij (swapOfEdge : Sym2 V → Equiv.Perm V)
    (fun e he ↦ by
      obtain ⟨hnd, hm⟩ := mem_toElementarySubgraph_edges_iff.mp he
      exact Finset.mem_filter.mpr ⟨hm, card_support_swapOfEdge hnd⟩)
    (fun e₁ he₁ e₂ he₂ hEq ↦ sym2_eq_of_toFinset_eq <|
      (support_swapOfEdge (mem_toElementarySubgraph_edges_iff.mp he₁).1).symm.trans
        (by rw [hEq, support_swapOfEdge (mem_toElementarySubgraph_edges_iff.mp he₂).1]))
    (fun c hc ↦ by
      obtain ⟨hm, hc2⟩ := Finset.mem_filter.mp hc
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.support)
      have hcu : c u ≠ u := Equiv.Perm.mem_support.mp hu
      have hswap := isCycle_eq_swap_of_card_two
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 hc2 hu
      have he : s(u, c u) ∈ (toElementarySubgraph σ).edges :=
        mem_toElementarySubgraph_edges_iff.mpr ⟨by simpa [Sym2.mk_isDiag_iff] using hcu.symm,
          by rw [swapOfEdge_mk, ← hswap]; exact hm⟩
      exact ⟨s(u, c u), Finset.mem_coe.mpr he, by rw [swapOfEdge_mk, ← hswap]⟩)

private theorem sum_fiber_elementarySubgraph {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) {k : ℕ} {H : ElementarySubgraph V}
    (hH : IsElementarySubgraph (matrixGraph A) k H) :
    ∑ σ ∈ (graphPerms (matrixGraph A) k).filter (fun σ ↦ toElementarySubgraph σ = H),
        permCoeffWeight A k σ =
      (-1 : ℂ) ^ H.compCount * (2 : ℂ) ^ H.cycleCount *
        ∏ C ∈ H.cycles, ((realCycleGain A C : ℝ) : ℂ) := by
  classical
  let G := matrixGraph A
  let base : Sym2 (Equiv.Perm V) → Equiv.Perm V := fun C ↦
    if hC : C ∈ H.cycles then (hH.2.1 C hC).choose else 1
  have hbase : ∀ C ∈ H.cycles, IsGraphDicycle G (base C) ∧ C = s(base C, (base C)⁻¹) :=
    fun C hC ↦ by simp only [base, hC, ↓reduceDIte]; exact (hH.2.1 C hC).choose_spec
  let orientF : Finset (Sym2 (Equiv.Perm V)) → Sym2 (Equiv.Perm V) → Equiv.Perm V :=
    fun F C ↦ if C ∈ F then (base C)⁻¹ else base C
  have horientF : ∀ F, ∀ C ∈ H.cycles,
      IsGraphDicycle G (orientF F C) ∧ C = s(orientF F C, (orientF F C)⁻¹) := fun F C hC ↦ by
    by_cases hCF : C ∈ F
    · simp only [orientF, hCF, ↓reduceIte]
      exact ⟨(hbase C hC).1.inv, by rw [inv_inv, Sym2.eq_swap]; exact (hbase C hC).2⟩
    · simp only [orientF, hCF, ↓reduceIte]; exact hbase C hC
  let build : Finset (Sym2 (Equiv.Perm V)) → Equiv.Perm V := fun F ↦
    (exists_graphPerm_of_subset hH (orientF F) (horientF F)).choose
  have hbuild : ∀ F, build F ∈ graphPerms G k ∧
      (build F).cycleFactorsFinset = H.edges.image swapOfEdge ∪ H.cycles.image (orientF F) ∧
      toElementarySubgraph (build F) = H := fun F ↦
    (exists_graphPerm_of_subset hH (orientF F) (horientF F)).choose_spec
  have hsum_bij :
      ∑ σ ∈ (graphPerms G k).filter (fun σ ↦ toElementarySubgraph σ = H),
          permCoeffWeight A k σ =
        ∑ F ∈ H.cycles.powerset, permCoeffWeight A k (build F) := by
    symm
    refine Finset.sum_nbij build
      (fun F _ ↦ Finset.mem_filter.mpr ⟨(hbuild F).1, (hbuild F).2.2⟩)
      (fun F₁ hF₁ F₂ hF₂ hEq ↦ ?_) (fun σ hσ ↦ ?_) (fun _ _ ↦ rfl)
    · have hmem_iff : ∀ F, ∀ C ∈ H.cycles, (base C)⁻¹ ∈ (build F).cycleFactorsFinset ↔ C ∈ F :=
        fun F C hC ↦ by
          rw [(hbuild F).2.1]; simp only [Finset.mem_union, Finset.mem_image]
          refine ⟨?_, fun hCF ↦ Or.inr ⟨C, hC, by simp [orientF, hCF]⟩⟩
          rintro (⟨e, he, hE⟩ | ⟨C', hC', hE⟩)
          · have h2 := card_support_swapOfEdge (G.not_isDiag_of_mem_edgeSet (hH.1 e he))
            rw [hE, Equiv.Perm.support_inv] at h2; linarith [(hbase C hC).1.three_le_card_support]
          · have hCeq : C' = C := by
              by_contra hne
              have hd := hH.2.2.2.1 hC' hC hne
              have h1 : cycleSupport C' = (orientF F C').support := by
                conv_lhs => rw [(horientF F C' hC').2]
                exact cycleSupport_pair_inv _
              have h2 : cycleSupport C = (base C)⁻¹.support := by
                conv_lhs => rw [(hbase C hC).2]
                rw [cycleSupport_pair_inv, Equiv.Perm.support_inv]
              rw [h1, h2, hE] at hd
              exact not_disjoint_self_of_pos
                (by rw [Equiv.Perm.support_inv]; linarith [(hbase C hC).1.three_le_card_support]) hd
            rcases hCeq with rfl; by_contra hnot
            simp only [orientF, hnot, ↓reduceIte] at hE; exact (hbase C' hC').1.inv_ne_self hE.symm
      ext C; by_cases hC : C ∈ H.cycles
      · rw [← hmem_iff F₁ C hC, ← hmem_iff F₂ C hC, hEq]
      · simp [show C ∉ F₁ from fun h ↦ hC (Finset.mem_powerset.mp hF₁ h),
          show C ∉ F₂ from fun h ↦ hC (Finset.mem_powerset.mp hF₂ h)]
    · obtain ⟨hσ_mem, hto⟩ := Finset.mem_filter.mp hσ
      let F := H.cycles.filter (fun C ↦ (base C)⁻¹ ∈ σ.cycleFactorsFinset)
      refine ⟨F, Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), ?_⟩
      have hcf_eq : (build F).cycleFactorsFinset = σ.cycleFactorsFinset := by
        rw [(hbuild F).2.1]; ext c; simp only [Finset.mem_union, Finset.mem_image]
        refine ⟨?_, fun hc ↦ ?_⟩
        · rintro (⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩)
          · exact (mem_toElementarySubgraph_edges_iff.mp (hto ▸ he)).2
          · by_cases hCF : C ∈ F
            · simp only [orientF, hCF, ↓reduceIte]; exact (Finset.mem_filter.mp hCF).2
            · simp only [orientF, hCF, ↓reduceIte]
              obtain ⟨c', hc', _, hCeq⟩ := mem_toElementarySubgraph_cycles_iff.mp (hto.symm ▸ hC)
              rw [(hbase C hC).2] at hCeq
              rcases Sym2.eq_iff.mp hCeq with ⟨h1, _⟩ | ⟨h1, _⟩
              · rwa [h1]
              · exact (hCF (Finset.mem_filter.mpr ⟨hC, h1 ▸ hc'⟩)).elim
        · have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
          have h2le := hcyc.two_le_card_support
          by_cases h2 : #c.support = 2
          · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.support)
            have hswap : swapOfEdge s(u, c u) = c := (isCycle_eq_swap_of_card_two hcyc h2 hu).symm
            exact Or.inl ⟨s(u, c u), hto ▸ mem_toElementarySubgraph_edges_iff.mpr
              ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm,
                hswap.symm ▸ hc⟩, hswap⟩
          · have hC : s(c, c⁻¹) ∈ H.cycles :=
              hto ▸ mem_toElementarySubgraph_cycles_iff.mpr ⟨c, hc, by omega, rfl⟩
            refine Or.inr ⟨s(c, c⁻¹), hC, ?_⟩
            let b := base s(c, c⁻¹)
            have hb : IsGraphDicycle G b ∧ s(c, c⁻¹) = s(b, b⁻¹) := hbase _ hC
            rcases Sym2.eq_iff.mp hb.2 with ⟨h1, _⟩ | ⟨h1, _⟩
            · have hnot : s(c, c⁻¹) ∉ F := fun hm' ↦ by
                have hinv : b⁻¹ ∈ σ.cycleFactorsFinset := (Finset.mem_filter.mp hm').2
                have hd := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
                  hinv hc (by rw [h1]; exact hb.1.inv_ne_self)).disjoint_support
                rw [Equiv.Perm.support_inv, ← h1] at hd
                exact not_disjoint_self_of_pos (by omega) hd
              simp only [orientF, hnot, ↓reduceIte]; exact h1.symm
            · have hmemF : s(c, c⁻¹) ∈ F := Finset.mem_filter.mpr ⟨hC, h1 ▸ hc⟩
              simp only [orientF, hmemF, ↓reduceIte]; exact h1.symm
      rw [← Equiv.Perm.cycleFactorsFinset_noncommProd (build F),
        ← Equiv.Perm.cycleFactorsFinset_noncommProd σ]; congr 1
  rw [hsum_bij]
  have hterm : ∀ F ∈ H.cycles.powerset,
      permCoeffWeight A k (build F) =
        (-1 : ℂ) ^ #H.edges *
          ∏ C ∈ H.cycles, (if C ∈ F then -dicycleGain A (base C)⁻¹ else -dicycleGain A (base C)) :=
    fun F _ ↦ by
      rw [permCoeffWeight_eq_prod_of_graphPerm hA (hbuild F).1, (hbuild F).2.2]; congr 1; symm
      refine Finset.prod_nbij (orientF F)
        (fun C hC ↦ Finset.mem_filter.mpr ⟨by
          rw [(hbuild F).2.1]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hC),
          (horientF F C hC).1.three_le_card_support⟩)
        (fun C₁ hC₁ C₂ hC₂ hEq ↦ by
          by_contra hne
          have hd := hH.2.2.2.1 hC₁ hC₂ hne
          have h1 : cycleSupport C₁ = (orientF F C₁).support := by
            conv_lhs => rw [(horientF F C₁ hC₁).2]; exact cycleSupport_pair_inv _
          have h2 : cycleSupport C₂ = (orientF F C₂).support := by
            conv_lhs => rw [(horientF F C₂ hC₂).2]; exact cycleSupport_pair_inv _
          rw [h1, h2, hEq] at hd
          exact not_disjoint_self_of_pos
            (by linarith [(horientF F C₂ hC₂).1.three_le_card_support]) hd)
        (fun c hc ↦ by
          obtain ⟨hm, h3⟩ := Finset.mem_filter.mp hc; rw [(hbuild F).2.1] at hm
          rcases Finset.mem_union.mp hm with hm | hm
          · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hm
            have := card_support_swapOfEdge (G.not_isDiag_of_mem_edgeSet (hH.1 e he)); omega
          · obtain ⟨C, hC, hEq⟩ := Finset.mem_image.mp hm; exact ⟨C, Finset.mem_coe.mpr hC, hEq⟩)
        (fun C _ ↦ by by_cases hCF : C ∈ F <;> simp [orientF, hCF])
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_powerset_prod]
  have hprod_cyc :
      ∏ C ∈ H.cycles, (-dicycleGain A (base C) + -dicycleGain A (base C)⁻¹) =
        (-1 : ℂ) ^ #H.cycles * (2 : ℂ) ^ #H.cycles *
          ∏ C ∈ H.cycles, ((realCycleGain A C : ℝ) : ℂ) := by
    have hfac : ∀ C ∈ H.cycles,
        -dicycleGain A (base C) + -dicycleGain A (base C)⁻¹ =
          (-1 : ℂ) * (2 : ℂ) * ((realCycleGain A C : ℝ) : ℂ) := fun C hC ↦ by
      rw [← neg_add, dicycleGain_add_inv_of_isHermitian hA.isHermitian (base C), ← (hbase C hC).2]
      ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const]
  rw [hprod_cyc, ElementarySubgraph.compCount_def, ElementarySubgraph.cycleCount_def, pow_add]; ring

/-- **Sachs-type characteristic polynomial coefficient formula**: for any Hermitian gain matrix
`A ∈ ℋ_V(Γ)` and any `k : ℕ`, `charpolyCoeff A k` equals
`∑ H ∈ elementarySubgraphs (matrixGraph A) k, (-1)^{k(H)} 2^{c(H)} ∏_{C ∈ C(H)} ℜ_A(C)`. -/
theorem charpolyCoeff_eq_sum_elementarySubgraphs {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) (k : ℕ) :
    charpolyCoeff A k =
      ∑ H ∈ elementarySubgraphs (matrixGraph A) k,
        (-1 : ℂ) ^ H.compCount * (2 : ℂ) ^ H.cycleCount *
          ∏ C ∈ H.cycles, ((realCycleGain A C : ℝ) : ℂ) := by
  by_cases hk : k ≤ Fintype.card V
  · rw [charpolyCoeff_eq_sum_validPerms hA hk, ← Finset.sum_fiberwise_of_maps_to
      (g := toElementarySubgraph) (t := elementarySubgraphs (matrixGraph A) k)
      (fun σ hσ ↦ mem_elementarySubgraphs_iff.mpr (isElementarySubgraph_toElementarySubgraph hσ))]
    exact Finset.sum_congr rfl fun H hH ↦
      sum_fiber_elementarySubgraph hA (mem_elementarySubgraphs_iff.mp hH)
  · rw [charpolyCoeff_of_gt A (Nat.lt_of_not_le hk)]; symm
    refine Finset.sum_eq_zero fun H hH ↦ False.elim ?_
    have hcard : #H.verts ≤ Fintype.card V := Finset.card_le_univ _
    have hk_eq := (mem_elementarySubgraphs_iff.mp hH).2.2.2.2.2; omega

/-- **Determinant formula via elementary subgraphs**: for any Hermitian gain matrix
`A ∈ ℋ_V(Γ)`, `det A = (-1)^{|V|} ∑ H ∈ ℰ_{|V|}(A), (-1)^{k(H)} 2^{c(H)} ∏_{C ∈ C(H)} ℜ_A(C)`. -/
theorem det_eq_sum_elementarySubgraphs {Γ : Subgroup Circle} {A : Matrix V V ℂ}
    (hA : InHermitianGainSet Γ A) :
    A.det = (-1 : ℂ) ^ Fintype.card V *
      ∑ H ∈ elementarySubgraphs (matrixGraph A) (Fintype.card V),
        (-1 : ℂ) ^ H.compCount * (2 : ℂ) ^ H.cycleCount *
          ∏ C ∈ H.cycles, ((realCycleGain A C : ℝ) : ℂ) := by
  rw [← charpolyCoeff_eq_sum_elementarySubgraphs hA (Fintype.card V), charpolyCoeff_card,
    ← mul_assoc, ← mul_pow]; norm_num

end SachsTheorem

attribute [nolint defsWithUnderscore] ElementarySubgraph.compCount ElementarySubgraph.cycleCount
  ElementarySubgraph.cycles ElementarySubgraph.edges ElementarySubgraph.verts IsElementarySubgraph
  IsGraphDicycle charpolyCoeff cycleSupport dicycleGain elementarySubgraphs graphPerms
  instDecidableEqElementarySubgraph realCycleGain toElementarySubgraph

end Papers.arxiv_2103_13632

