module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Erhard, Guilherme Reis, "Stochastic
   processes with competing reinforcements", arXiv:2105.00880, https://arxiv.org/abs/2105.00880,
   DOI: https://doi.org/10.1214/24-aap2073. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Papers.arxiv_2105_00880.AntDefs
public import Papers.arxiv_2105_00880.GraphPrelims
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finsupp.Encodable
import Papers.arxiv_2105_00880.ReinforcementExamples

/-!
# Section 4.1: Infinite-Graph Exhaustion Class $\mathcal{G}$, $\mathbb{Z}^d \in \mathcal{G}$,
and Locally Finite Ant RW

This module formalizes the infinite-graph definitions and concrete $\mathbb{Z}^d$ claim from
Section 4.1 (*A remark about the result for an infinite graph*) of Dirk Erhard and Guilherme
Reis, *Stochastic processes with competing reinforcements*, `arXiv:2105.00880` (*Ann. Appl.
Probab.*, DOI `10.1214/24-aap2073`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_00880.HasBoundedDegree`, `graphSupDegree`,
  `IsInfiniteExhaustionGraph`: bounded-degree condition and exhaustion class $\mathcal{G}$
  (Section 4.1, lines 1039--1047).
- `Papers.arxiv_2105_00880.intBoxSubgraph`, `intAnnulusSubgraph`,
  `intLatticeGraph_isInfiniteExhaustionGraph`: finite-box exhaustion of $\mathbb{Z}^d$
  (`SimpleGraph.intLatticeGraph d`) and proof that $\mathbb{Z}^d \in \mathcal{G}$ for all
  $d \ge 2$.
- `Papers.arxiv_2105_00880.AntInfState`, `infAntPMF`, `infAntKernel`, `infAntLaw`,
  `infAntPMF_map_toPair_eq_antPMF`, `InfiniteGraphLocTrappRemark`,
  `intLatticeGraph_section41_joint_nonvacuity`: locally finite countable-graph Ant RW transition
  kernel/law (matching `antPMF` on finite graphs), formal statement of the Section 4.1
  infinite-graph extension remark (citing `arXiv:1911.07295`), and $\mathbb{Z}^2$ joint
  non-vacuity check.

## Source correspondence

- `ER_Polynomial_Reinforcement_RW-R2.tex`, Section 4.1 (`\subsection{A remark about the result
  for an infinite graph}`, lines 1034--1053).

## Formalization Notes

None. (Section 4.1 states the infinite-graph localization extension informally without proof by
citing the unrefereed preprint `arXiv:1911.07295` (`EFR2019`); it is formalized literally as
`InfiniteGraphLocTrappRemark`, while the finite-box exhaustion `intBoxSubgraph_verts_finite`,
$\mathbb{Z}^d \in \mathcal{G}$ for $d \ge 2$, and finite-graph kernel consistency
`infAntPMF_map_toPair_eq_antPMF` are proved in full.)
-/

public section

namespace Papers.arxiv_2105_00880

open Combinatorics.Grid MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Graph Class $\mathcal{G}$ (Section 4.1, lines 1039--1047) -/

section ExhaustionClassG

variable {V : Type*}

/-- Bounded-degree condition for an undirected simple graph `G`: every vertex has a finite
neighbor set of cardinality bounded by a uniform `Δ : ℕ`. -/
def HasBoundedDegree (G : SimpleGraph V) : Prop :=
  ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).Finite ∧ Nat.card (G.neighborSet v) ≤ Δ

/-- Definitional characterization of `HasBoundedDegree`. -/
theorem hasBoundedDegree_def (G : SimpleGraph V) :
    HasBoundedDegree G ↔
      ∃ Δ : ℕ, ∀ v : V, (G.neighborSet v).Finite ∧ Nat.card (G.neighborSet v) ≤ Δ := by rfl

/-- On a locally finite graph, `HasBoundedDegree G` is equivalent to a uniform bound on
`G.degree v`. -/
theorem hasBoundedDegree_iff_forall_degree_le (G : SimpleGraph V) [G.LocallyFinite] :
    HasBoundedDegree G ↔ ∃ Δ : ℕ, ∀ v : V, G.degree v ≤ Δ := by
  rw [hasBoundedDegree_def]
  constructor
  · rintro ⟨Δ, hΔ⟩
    refine ⟨Δ, fun v ↦ ?_⟩
    have hcard : Nat.card (G.neighborSet v) = G.degree v := by
      rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact hcard ▸ (hΔ v).2
  · rintro ⟨Δ, hΔ⟩
    refine ⟨Δ, fun v ↦ ⟨Set.toFinite _, ?_⟩⟩
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact hΔ v

/-- Uniform supremum degree $\sup_{v \in V} \deg_G(v)$ of a graph `G`, extending
`SimpleGraph.maxDegree` to infinite bounded-degree graphs. -/
noncomputable def graphSupDegree (G : SimpleGraph V) : ℕ :=
  sSup (Set.range fun v : V ↦ Nat.card (G.neighborSet v))

/-- Definitional unfolding of `graphSupDegree`. -/
theorem graphSupDegree_def (G : SimpleGraph V) :
    graphSupDegree G = sSup (Set.range fun v : V ↦ Nat.card (G.neighborSet v)) := by rfl

/-- Every vertex degree is bounded above by `graphSupDegree G` when `HasBoundedDegree G`. -/
theorem natCard_neighborSet_le_graphSupDegree {G : SimpleGraph V} (hbd : HasBoundedDegree G)
    (v : V) :
    Nat.card (G.neighborSet v) ≤ graphSupDegree G := by
  obtain ⟨Δ, hΔ⟩ := hbd
  refine le_csSup ⟨Δ, ?_⟩ ⟨v, rfl⟩
  rintro _ ⟨w, rfl⟩
  exact (hΔ w).2

/-- For a locally finite graph with bounded degree, `G.degree v ≤ graphSupDegree G`. -/
theorem degree_le_graphSupDegree {G : SimpleGraph V} [G.LocallyFinite] (hbd : HasBoundedDegree G)
    (v : V) :
    G.degree v ≤ graphSupDegree G := by
  have h := natCard_neighborSet_le_graphSupDegree hbd v
  rwa [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree] at h

/-- Graph class $\mathcal{G}$ of Section 4.1 (`ER_Polynomial_Reinforcement_RW-R2.tex`,
lines 1037--1047): an infinite connected bounded-degree graph `G` admitting a monotone
exhaustion $(B_n)_{n \in \mathbb{N}}$ of subgraphs with $\bigcup_n B_n = G$ such that each
difference subgraph $B_{n+1} \setminus B_n$ is connected and contains at least one circuit. -/
def IsInfiniteExhaustionGraph (G : SimpleGraph V) : Prop :=
  Infinite V ∧ HasBoundedDegree G ∧ G.Connected ∧
    ∃ B : ℕ → G.Subgraph,
      (∀ n : ℕ, B n ≤ B (n + 1)) ∧
      (iSup B = ⊤) ∧
      ∀ n : ℕ,
        ((B (n + 1)).deleteVerts (B n).verts).Connected ∧
          ¬ ((B (n + 1)).deleteVerts (B n).verts).coe.IsAcyclic

/-- Definitional characterization of `IsInfiniteExhaustionGraph`. -/
theorem isInfiniteExhaustionGraph_def (G : SimpleGraph V) :
    IsInfiniteExhaustionGraph G ↔
      Infinite V ∧ HasBoundedDegree G ∧ G.Connected ∧
        ∃ B : ℕ → G.Subgraph,
          (∀ n : ℕ, B n ≤ B (n + 1)) ∧
          (iSup B = ⊤) ∧
          ∀ n : ℕ,
            ((B (n + 1)).deleteVerts (B n).verts).Connected ∧
              ¬ ((B (n + 1)).deleteVerts (B n).verts).coe.IsAcyclic := by rfl

/-- Every vertex of a graph in class $\mathcal{G}$ (`IsInfiniteExhaustionGraph`) has a nonempty
neighbor set. -/
theorem IsInfiniteExhaustionGraph.nonempty_neighborSet {G : SimpleGraph V}
    (hG : IsInfiniteExhaustionGraph G) (v : V) : (G.neighborSet v).Nonempty := by
  have : Infinite V := hG.1
  have : Nontrivial V := inferInstance
  exact nonempty_neighborSet_of_connected hG.2.2.1 v

end ExhaustionClassG

/-! ### Proof that $\mathbb{Z}^d \in \mathcal{G}$ for $d \ge 2$ -/

section IntLatticeInClassG

/-- Closed $\ell_\infty$ box subgraph $B_n = [-n, n]^d$ of `SimpleGraph.intLatticeGraph d`. -/
def intBoxSubgraph (d n : ℕ) : (SimpleGraph.intLatticeGraph d).Subgraph :=
  (⊤ : (SimpleGraph.intLatticeGraph d).Subgraph).induce
    ((intLInfBall (0 : Fin d → ℤ) n : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))

/-- Membership in `(intBoxSubgraph d n).verts` is `intLInfNorm x ≤ n`. -/
@[simp]
theorem mem_intBoxSubgraph_verts (d n : ℕ) (x : Fin d → ℤ) :
    x ∈ (intBoxSubgraph d n).verts ↔ intLInfNorm x ≤ n := by
  simp [intBoxSubgraph]

/-- Adjacency in `intBoxSubgraph d n` is adjacency in `intLatticeGraph d` with both endpoints in
`[-n, n]^d`. -/
@[simp]
theorem intBoxSubgraph_adj (d n : ℕ) (x y : Fin d → ℤ) :
    (intBoxSubgraph d n).Adj x y ↔
      intLInfNorm x ≤ n ∧ intLInfNorm y ≤ n ∧ (SimpleGraph.intLatticeGraph d).Adj x y := by
  simp [intBoxSubgraph]

/-- Each box `intBoxSubgraph d n` has a finite vertex set. -/
theorem intBoxSubgraph_verts_finite (d n : ℕ) : (intBoxSubgraph d n).verts.Finite := by
  simp [intBoxSubgraph]

/-- The box exhaustion `(intBoxSubgraph d n)_n` is monotone in `n`. -/
theorem intBoxSubgraph_mono (d n : ℕ) : intBoxSubgraph d n ≤ intBoxSubgraph d (n + 1) := by
  constructor
  · intro x hx
    rw [mem_intBoxSubgraph_verts] at hx ⊢
    omega
  · intro x y hxy
    rw [intBoxSubgraph_adj] at hxy ⊢
    exact ⟨by omega, by omega, hxy.2.2⟩

/-- The union of `intBoxSubgraph d n` over `n : ℕ` covers all of `SimpleGraph.intLatticeGraph d`. -/
theorem iSup_intBoxSubgraph_eq_top (d : ℕ) : iSup (intBoxSubgraph d) = ⊤ := by
  refine le_antisymm le_top ?_
  constructor
  · intro x _
    simp only [SimpleGraph.Subgraph.verts_iSup, Set.mem_iUnion, mem_intBoxSubgraph_verts]
    exact ⟨intLInfNorm x, le_rfl⟩
  · intro x y hxy
    simp only [SimpleGraph.Subgraph.iSup_adj, intBoxSubgraph_adj]
    exact ⟨max (intLInfNorm x) (intLInfNorm y), le_max_left _ _, le_max_right _ _, hxy⟩

/-- Annular shell subgraph $B_{n+1} \setminus B_n$ of `SimpleGraph.intLatticeGraph d`. -/
def intAnnulusSubgraph (d n : ℕ) : (SimpleGraph.intLatticeGraph d).Subgraph :=
  (intBoxSubgraph d (n + 1)).deleteVerts (intBoxSubgraph d n).verts

/-- Vertices of `intAnnulusSubgraph d n` are exactly points of $\ell_\infty$ norm `n + 1`. -/
@[simp]
theorem mem_intAnnulusSubgraph_verts (d n : ℕ) (x : Fin d → ℤ) :
    x ∈ (intAnnulusSubgraph d n).verts ↔ intLInfNorm x = n + 1 := by
  simp only [intAnnulusSubgraph, SimpleGraph.Subgraph.deleteVerts_verts, Set.mem_sdiff,
    mem_intBoxSubgraph_verts]
  omega

/-- Adjacency in `intAnnulusSubgraph d n` is lattice adjacency between two vertices of
$\ell_\infty$ norm `n + 1`. -/
@[simp]
theorem intAnnulusSubgraph_adj (d n : ℕ) (x y : Fin d → ℤ) :
    (intAnnulusSubgraph d n).Adj x y ↔
      intLInfNorm x = n + 1 ∧ intLInfNorm y = n + 1 ∧ (SimpleGraph.intLatticeGraph d).Adj x y := by
  simp only [intAnnulusSubgraph, SimpleGraph.Subgraph.deleteVerts_adj, mem_intBoxSubgraph_verts,
    intBoxSubgraph_adj]
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2, _, _, hadj⟩
    exact ⟨by omega, by omega, hadj⟩
  · rintro ⟨hx, hy, hadj⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hadj⟩

private theorem intLatticeGraph_adj_update {d : ℕ} (x : Fin d → ℤ) (i : Fin d) (δ : ℤ)
    (hδ : |δ| = 1) :
    (SimpleGraph.intLatticeGraph d).Adj x (Function.update x i (x i + δ)) := by
  rw [SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord]
  refine ⟨i, fun j hj ↦ by simp [hj], ?_⟩
  simp only [Function.update_self]
  simpa [abs_neg] using hδ

private theorem annulus_reachable_update_of_mem {d n : ℕ} (x : Fin d → ℤ) (i : Fin d) (t : ℤ)
    (hx : x ∈ (intAnnulusSubgraph d n).verts)
    (ht : Function.update x i t ∈ (intAnnulusSubgraph d n).verts)
    (hseg : ∀ s : ℤ, min (x i) t ≤ s → s ≤ max (x i) t →
      Function.update x i s ∈ (intAnnulusSubgraph d n).verts) :
    (intAnnulusSubgraph d n).coe.Reachable ⟨x, hx⟩ ⟨Function.update x i t, ht⟩ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (t - x i).natAbs = k := ⟨(t - x i).natAbs, rfl⟩
  induction k generalizing x hx hseg with
  | zero =>
    have hEq : x i = t := by omega
    have hx_eq : x = Function.update x i t := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [hEq]
      · simp [hj]
    have heq : (⟨x, hx⟩ : (intAnnulusSubgraph d n).verts) = ⟨Function.update x i t, ht⟩ :=
      Subtype.ext hx_eq
    exact heq ▸ SimpleGraph.Reachable.refl _
  | succ k ih =>
    let δ : ℤ := if x i < t then 1 else -1
    let x' : Fin d → ℤ := Function.update x i (x i + δ)
    have hmem_x' : x' ∈ (intAnnulusSubgraph d n).verts := by
      refine hseg (x i + δ) ?_ ?_ <;> dsimp only [δ] <;> split_ifs <;> omega
    have hadj_x' : (intAnnulusSubgraph d n).coe.Adj ⟨x, hx⟩ ⟨x', hmem_x'⟩ := by
      change (intAnnulusSubgraph d n).Adj x x'
      rw [intAnnulusSubgraph_adj]
      exact ⟨(mem_intAnnulusSubgraph_verts d n x).mp hx,
        (mem_intAnnulusSubgraph_verts d n x').mp hmem_x',
        intLatticeGraph_adj_update x i δ (by dsimp only [δ]; split_ifs <;> decide)⟩
    have hupd_eq : Function.update x' i t = Function.update x i t := by
      ext j; by_cases hj : j = i <;> simp [x', hj]
    have hseg' : ∀ s : ℤ, min (x' i) t ≤ s → s ≤ max (x' i) t →
        Function.update x' i s ∈ (intAnnulusSubgraph d n).verts := fun s hs1 hs2 ↦ by
      rw [show Function.update x' i s = Function.update x i s by
        ext j; by_cases hj : j = i <;> simp [x', hj]]
      refine hseg s ?_ ?_ <;>
        · have hxi : x' i = x i + δ := Function.update_self i (x i + δ) x
          rw [hxi] at hs1 hs2
          dsimp only [δ] at hs1 hs2
          split_ifs at hs1 hs2 <;> omega
    have hk' : (t - x' i).natAbs = k := by
      have hxi : x' i = x i + δ := Function.update_self i (x i + δ) x
      rw [hxi]
      dsimp only [δ]
      split_ifs <;> omega
    have hreach := ih x' hmem_x' (hupd_eq ▸ ht) hseg' hk'
    have hcast : (⟨Function.update x' i t, hupd_eq ▸ ht⟩ : (intAnnulusSubgraph d n).verts) =
        ⟨Function.update x i t, ht⟩ := Subtype.ext hupd_eq
    rw [hcast] at hreach
    exact hadj_x'.reachable.trans hreach

private theorem intLInfNorm_update_eq_of_other_coord {d n : ℕ} (x : Fin d → ℤ) {k j : Fin d}
    (hjk : j ≠ k) (hk : (x k).natAbs = n + 1) (hx : ∀ m : Fin d, (x m).natAbs ≤ n + 1)
    {s : ℤ} (hs : s.natAbs ≤ n + 1) :
    intLInfNorm (Function.update x j s) = n + 1 := by
  apply le_antisymm
  · rw [intLInfNorm_le_iff]
    intro m
    by_cases hm : m = j
    · subst hm; simpa using hs
    · simpa [hm] using hx m
  · have hle := natAbs_le_intLInfNorm (Function.update x j s) k
    rwa [Function.update_of_ne hjk.symm, hk] at hle

private theorem annulus_reachable_axis {d n : ℕ} (x : Fin d → ℤ)
    (hx : x ∈ (intAnnulusSubgraph d n).verts) {k : Fin d} (hk : (x k).natAbs = n + 1) :
    (intAnnulusSubgraph d n).coe.Reachable ⟨x, hx⟩
      ⟨intAxisPoint d k (x k), by
        rw [mem_intAnnulusSubgraph_verts, intLInfNorm_intAxisPoint]; exact hk⟩ := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ d),
      ∃ y : Fin d → ℤ, ∃ hy : y ∈ (intAnnulusSubgraph d n).verts,
        (intAnnulusSubgraph d n).coe.Reachable ⟨x, hx⟩ ⟨y, hy⟩ ∧
        y k = x k ∧
        (∀ j : Fin d, (j.1 < m → j ≠ k → y j = 0) ∧ (m ≤ j.1 → y j = x j)) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨x, hx, SimpleGraph.Reachable.refl _, rfl, fun j ↦ ⟨fun h ↦ by omega, fun _ ↦ rfl⟩⟩
    | succ m ih =>
      obtain ⟨y, hy, hreach, hyk, hcoord⟩ := ih (Nat.le_of_succ_le hm)
      let jm : Fin d := ⟨m, hm⟩
      by_cases hjk : jm = k
      · refine ⟨y, hy, hreach, hyk, fun j ↦ ⟨fun hj hjne ↦ ?_, fun hj ↦ ?_⟩⟩
        · have hj_ne : j ≠ jm := fun h ↦ hjne (h.trans hjk)
          have hjlt : j.1 < m :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun h ↦
              hj_ne (Fin.ext (by simpa [jm] using h))
          exact (hcoord j).1 hjlt hjne
        · exact (hcoord j).2 (by omega)
      · let y' : Fin d → ℤ := Function.update y jm 0
        have hy_norm : ∀ i : Fin d, (y i).natAbs ≤ n + 1 :=
          intLInfNorm_le_iff.mp ((mem_intAnnulusSubgraph_verts d n y).mp hy).le
        have hseg : ∀ s : ℤ, min (y jm) 0 ≤ s → s ≤ max (y jm) 0 →
            Function.update y jm s ∈ (intAnnulusSubgraph d n).verts := fun s hs1 hs2 ↦ by
          rw [mem_intAnnulusSubgraph_verts]
          have hjm_le : (y jm).natAbs ≤ n + 1 := hy_norm jm
          have hs_le : s.natAbs ≤ n + 1 := by omega
          exact intLInfNorm_update_eq_of_other_coord y hjk (by rw [hyk]; exact hk) hy_norm hs_le
        have hy' : y' ∈ (intAnnulusSubgraph d n).verts :=
          hseg 0 (min_le_right _ _) (le_max_right _ _)
        have hstep := annulus_reachable_update_of_mem y jm 0 hy hy' hseg
        refine ⟨y', hy', hreach.trans hstep, ?_, fun j ↦ ⟨fun hj hjne ↦ ?_, fun hj ↦ ?_⟩⟩
        · dsimp only [y']; rw [Function.update_of_ne (Ne.symm hjk)]; exact hyk
        · by_cases heq : j = jm
          · subst heq; dsimp only [y']; simp
          · have hjlt : j.1 < m := by
              have : j.1 ≠ m := fun h ↦ heq (Fin.ext (by simpa [jm] using h))
              exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) this
            dsimp only [y']; rw [Function.update_of_ne heq]; exact (hcoord j).1 hjlt hjne
        · have hjne : j ≠ jm := fun h ↦ by subst h; simp [jm] at hj
          dsimp only [y']; rw [Function.update_of_ne hjne]; exact (hcoord j).2 (by omega)
  obtain ⟨y, hy, hreach, hyk, hcoord⟩ := hprefix d le_rfl
  have heq_axis : y = intAxisPoint d k (x k) := by
    ext j
    by_cases hjk : j = k
    · subst hjk; simpa using hyk
    · simp [(hcoord j).1 j.2 hjk, hjk]
  subst heq_axis
  exact hreach

private theorem annulus_reachable_axis_flip_other {d n : ℕ} (k₁ k₂ : Fin d) (hne : k₁ ≠ k₂)
    (a b : ℤ) (ha : a.natAbs = n + 1) (hb : b.natAbs = n + 1) :
    let v₁ := intAxisPoint d k₁ a
    let v₂ := intAxisPoint d k₂ b
    (intAnnulusSubgraph d n).coe.Reachable
      ⟨v₁, by rw [mem_intAnnulusSubgraph_verts, intLInfNorm_intAxisPoint]; exact ha⟩
      ⟨v₂, by rw [mem_intAnnulusSubgraph_verts, intLInfNorm_intAxisPoint]; exact hb⟩ := by
  intro v₁ v₂
  let vm : Fin d → ℤ := Function.update v₁ k₂ b
  have hvm_norm : intLInfNorm vm = n + 1 := by
    apply le_antisymm
    · rw [intLInfNorm_le_iff]
      intro j
      by_cases hj₂ : j = k₂
      · subst hj₂; simp [vm, hb]
      · simp only [vm, Function.update_of_ne hj₂]
        by_cases hj₁ : j = k₁
        · subst hj₁; simp [v₁, ha]
        · simp [v₁, hj₁]
    · have hle := natAbs_le_intLInfNorm vm k₁
      rw [show vm k₁ = a by simp [vm, v₁, hne], ha] at hle
      exact hle
  have hvm : vm ∈ (intAnnulusSubgraph d n).verts :=
    (mem_intAnnulusSubgraph_verts d n vm).mpr hvm_norm
  have hseg1 : ∀ s : ℤ, min (v₁ k₂) b ≤ s → s ≤ max (v₁ k₂) b →
      Function.update v₁ k₂ s ∈ (intAnnulusSubgraph d n).verts := fun s hs1 hs2 ↦ by
    rw [mem_intAnnulusSubgraph_verts]
    have hv₁k₂ : v₁ k₂ = 0 := intAxisPoint_apply_of_ne d a hne.symm
    have hs_le : s.natAbs ≤ n + 1 := by omega
    refine intLInfNorm_update_eq_of_other_coord v₁ hne.symm (by simp [v₁, ha]) (fun m ↦ ?_) hs_le
    simp only [v₁, intAxisPoint_apply]
    split_ifs <;> omega
  have h1 := annulus_reachable_update_of_mem v₁ k₂ b
    (by rw [mem_intAnnulusSubgraph_verts, intLInfNorm_intAxisPoint]; exact ha) hvm hseg1
  have hvm_eq : Function.update vm k₁ 0 = v₂ := by
    ext j
    by_cases hj₁ : j = k₁
    · subst hj₁; simp [vm, v₂, hne]
    · by_cases hj₂ : j = k₂
      · subst hj₂; simp [vm, v₂, hne.symm]
      · simp [vm, v₁, v₂, hj₁, hj₂]
  have hseg2 : ∀ s : ℤ, min (vm k₁) 0 ≤ s → s ≤ max (vm k₁) 0 →
      Function.update vm k₁ s ∈ (intAnnulusSubgraph d n).verts := fun s hs1 hs2 ↦ by
    rw [mem_intAnnulusSubgraph_verts]
    have hvmk₁ : vm k₁ = a := by simp [vm, v₁, hne]
    have hs_le : s.natAbs ≤ n + 1 := by omega
    refine intLInfNorm_update_eq_of_other_coord vm hne (by simp [vm, hb]) (fun m ↦ ?_) hs_le
    by_cases hm₂ : m = k₂
    · subst hm₂; simp [vm, hb]
    · simp only [vm, Function.update_of_ne hm₂, v₁, intAxisPoint_apply]
      split_ifs <;> omega
  have h2 := annulus_reachable_update_of_mem vm k₁ 0 hvm
    (by rw [hvm_eq, mem_intAnnulusSubgraph_verts, intLInfNorm_intAxisPoint]; exact hb) hseg2
  have hcast : (⟨Function.update vm k₁ 0,
      by rw [hvm_eq, mem_intAnnulusSubgraph_verts, intLInfNorm_intAxisPoint]; exact hb⟩ :
      (intAnnulusSubgraph d n).verts) =
      ⟨v₂, by rw [mem_intAnnulusSubgraph_verts, intLInfNorm_intAxisPoint]; exact hb⟩ :=
    Subtype.ext hvm_eq
  rw [hcast] at h2
  exact h1.trans h2

/-- For $d \ge 2$, the annular shell `intAnnulusSubgraph d n` is connected. -/
theorem intAnnulusSubgraph_connected {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (intAnnulusSubgraph d n).Connected := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let p₀ : Fin d → ℤ := intAxisPoint d i₀ (n + 1 : ℤ)
  have hp₀ : p₀ ∈ (intAnnulusSubgraph d n).verts := by
    rw [mem_intAnnulusSubgraph_verts, intLInfNorm_intAxisPoint]
    exact Int.natAbs_natCast (n + 1)
  rw [SimpleGraph.Subgraph.connected_iff]
  refine ⟨⟨fun u v ↦ ?_⟩, ⟨p₀, hp₀⟩⟩
  have hreach_p0 : ∀ w : (intAnnulusSubgraph d n).verts,
      (intAnnulusSubgraph d n).coe.Reachable w ⟨p₀, hp₀⟩ := fun ⟨w, hw⟩ ↦ by
    obtain ⟨k, hk⟩ := exists_natAbs_eq_intLInfNorm (by omega : 0 < d) w
    rw [(mem_intAnnulusSubgraph_verts d n w).mp hw] at hk
    have hax := annulus_reachable_axis w hw hk
    by_cases hk0 : k = i₀
    · subst hk0
      by_cases hsign : w i₀ = (n + 1 : ℤ)
      · have heq : (⟨intAxisPoint d i₀ (w i₀), by
            rw [mem_intAnnulusSubgraph_verts, intLInfNorm_intAxisPoint]; exact hk⟩ :
            (intAnnulusSubgraph d n).verts) = ⟨p₀, hp₀⟩ := by
          ext j; simp [p₀, hsign]
        rwa [heq] at hax
      · have h1 := annulus_reachable_axis_flip_other (n := n) i₀ i₁ hi01 (w i₀) (n + 1 : ℤ)
          hk (by omega)
        have h2 := annulus_reachable_axis_flip_other (n := n) i₁ i₀ hi01.symm (n + 1 : ℤ)
          (n + 1 : ℤ) (by omega) (by omega)
        exact hax.trans (h1.trans h2)
    · exact hax.trans (annulus_reachable_axis_flip_other (n := n) k i₀ hk0 (w k) (n + 1 : ℤ)
        hk (by omega))
  exact (hreach_p0 u).trans (hreach_p0 v).symm

private def sqCoordPair (R k : ℕ) : ℤ × ℤ :=
  let r : ℤ := R
  if k ≤ 2 * R then (r, -r + k)
  else if k ≤ 4 * R then (r - (k - 2 * R : ℕ), r)
  else if k ≤ 6 * R then (-r, r - (k - 4 * R : ℕ))
  else (-r + (k - 6 * R : ℕ), -r)

private def sqVertex (d R : ℕ) (k : ℕ) : Fin d → ℤ :=
  fun i ↦ if i.1 = 0 then (sqCoordPair R k).1 else if i.1 = 1 then (sqCoordPair R k).2 else 0

private lemma sqCoordPair_norm {R k : ℕ} (hR : 1 ≤ R) (hk : k ≤ 8 * R) :
    max |(sqCoordPair R k).1| |(sqCoordPair R k).2| = (R : ℤ) := by
  dsimp only [sqCoordPair]
  split_ifs <;> simp only [abs, max_def] <;> split_ifs <;> omega

private lemma intLInfNorm_sqVertex {d n k : ℕ} (hd : 2 ≤ d) (hk : k ≤ 8 * (n + 1)) :
    intLInfNorm (sqVertex d (n + 1) k) = n + 1 := by
  have hmax := sqCoordPair_norm (R := n + 1) (by omega) hk
  apply le_antisymm
  · rw [intLInfNorm_le_iff]
    intro i
    dsimp only [sqVertex]
    split_ifs with h0 h1
    · have hle : (((sqCoordPair (n + 1) k).1).natAbs : ℤ) ≤ n + 1 := by
        rw [Int.natCast_natAbs]; exact (le_max_left _ _).trans hmax.le
      exact Int.ofNat_le.mp hle
    · have hle : (((sqCoordPair (n + 1) k).2).natAbs : ℤ) ≤ n + 1 := by
        rw [Int.natCast_natAbs]; exact (le_max_right _ _).trans hmax.le
      exact Int.ofNat_le.mp hle
    · simp
  · have hi0 : |(sqCoordPair (n + 1) k).1| ≤ (intLInfNorm (sqVertex d (n + 1) k) : ℤ) := by
      have h0 := natAbs_le_intLInfNorm (sqVertex d (n + 1) k) ⟨0, by omega⟩
      simp only [sqVertex] at h0
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr h0
    have hi1 : |(sqCoordPair (n + 1) k).2| ≤ (intLInfNorm (sqVertex d (n + 1) k) : ℤ) := by
      have h1 := natAbs_le_intLInfNorm (sqVertex d (n + 1) k) ⟨1, by omega⟩
      simp only [sqVertex] at h1
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr h1
    simp only [max_def] at hmax
    split_ifs at hmax <;> omega

private lemma sqCoordPair_step {R k : ℕ} (hk : k < 8 * R) :
    |(sqCoordPair R k).1 - (sqCoordPair R (k + 1)).1| +
      |(sqCoordPair R k).2 - (sqCoordPair R (k + 1)).2| = 1 := by
  dsimp only [sqCoordPair]
  split_ifs <;> simp only [abs, max_def] <;> split_ifs <;> omega

private lemma intAnnulusSubgraph_adj_sqVertex {d n k : ℕ} (hd : 2 ≤ d) (hk : k < 8 * (n + 1)) :
    (intAnnulusSubgraph d n).Adj (sqVertex d (n + 1) k) (sqVertex d (n + 1) (k + 1)) := by
  rw [intAnnulusSubgraph_adj]
  refine ⟨intLInfNorm_sqVertex hd hk.le, intLInfNorm_sqVertex hd hk, ?_⟩
  rw [SimpleGraph.intLatticeGraph_adj]
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hsum : ∑ i : Fin d, |sqVertex d (n + 1) k i - sqVertex d (n + 1) (k + 1) i| =
      |sqVertex d (n + 1) k i₀ - sqVertex d (n + 1) (k + 1) i₀| +
        |sqVertex d (n + 1) k i₁ - sqVertex d (n + 1) (k + 1) i₁| := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
        |sqVertex d (n + 1) k i - sqVertex d (n + 1) (k + 1) i| = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne0 : i.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
      have hne1 : i.1 ≠ 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [sqVertex, hne0, hne1]
    rw [hrest, add_zero]
  rw [hsum]
  simpa [sqVertex, i₀, i₁] using sqCoordPair_step hk

private lemma sqCoordPair_injOn {R : ℕ} (hR : 1 ≤ R) :
    Set.InjOn (sqCoordPair R) {k : ℕ | k < 8 * R} := by
  intro i hi j hj heq
  dsimp only [Set.mem_ofPred_eq] at hi hj
  dsimp only [sqCoordPair] at heq
  rw [Prod.ext_iff] at heq
  split_ifs at heq with hi1 hi2 hi3 hj1 hj2 hj3 <;> omega

private lemma sqVertex_injOn {d n : ℕ} (hd : 2 ≤ d) :
    Set.InjOn (sqVertex d (n + 1)) {k : ℕ | k < 8 * (n + 1)} := by
  intro i hi j hj heq
  refine sqCoordPair_injOn (R := n + 1) (by omega) hi hj (Prod.ext ?_ ?_)
  · have h0 := congrFun heq ⟨0, by omega⟩
    simpa [sqVertex] using h0
  · have h1 := congrFun heq ⟨1, by omega⟩
    simpa [sqVertex] using h1

private lemma sqVertex_end_eq_zero (d n : ℕ) :
    sqVertex d (n + 1) (8 * (n + 1)) = sqVertex d (n + 1) 0 := by
  ext i
  dsimp only [sqVertex, sqCoordPair]
  split_ifs <;> omega

private def sqWalkFrom {V : Type*} {G : SimpleGraph V} {L : ℕ} (γ : ℕ → V)
    (hadj : ∀ k < L, G.Adj (γ k) (γ (k + 1))) :
    (m : ℕ) → m ≤ L → G.Walk (γ (L - m)) (γ L)
  | 0, _ => (show L - 0 = L by omega) ▸ SimpleGraph.Walk.nil
  | m + 1, hm =>
    have hstep : G.Adj (γ (L - (m + 1))) (γ (L - m)) := by
      have hk : L - (m + 1) < L := by omega
      have hsucc : L - (m + 1) + 1 = L - m := by omega
      simpa [hsucc] using hadj (L - (m + 1)) hk
    SimpleGraph.Walk.cons hstep (sqWalkFrom γ hadj m (by omega))

private lemma sqWalkFrom_length {V : Type*} {G : SimpleGraph V} {L : ℕ} (γ : ℕ → V)
    (hadj : ∀ k < L, G.Adj (γ k) (γ (k + 1))) (m : ℕ) (hm : m ≤ L) :
    (sqWalkFrom γ hadj m hm).length = m := by
  induction m with
  | zero => simp [sqWalkFrom]
  | succ m ih => simp [sqWalkFrom, ih (by omega)]

private lemma sqWalkFrom_support {V : Type*} {G : SimpleGraph V} {L : ℕ} (γ : ℕ → V)
    (hadj : ∀ k < L, G.Adj (γ k) (γ (k + 1))) (m : ℕ) (hm : m ≤ L) :
    (sqWalkFrom γ hadj m hm).support =
      (List.range (m + 1)).map (fun j ↦ γ (L - m + j)) := by
  induction m with
  | zero => simp [sqWalkFrom]
  | succ m ih =>
    rw [sqWalkFrom, SimpleGraph.Walk.support_cons, ih (by omega)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
    refine congrArg (γ (L - (m + 1)) :: ·) (List.map_congr_left fun j _ ↦ ?_)
    exact congrArg γ (by omega)

/-- For $d \ge 2$, the annular shell `intAnnulusSubgraph d n` contains a circuit. -/
theorem intAnnulusSubgraph_not_isAcyclic {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ¬ (intAnnulusSubgraph d n).coe.IsAcyclic := by
  let L : ℕ := 8 * (n + 1)
  let γ : ℕ → (intAnnulusSubgraph d n).verts := fun k ↦
    ⟨sqVertex d (n + 1) (k % L),
      (mem_intAnnulusSubgraph_verts d n _).mpr
        (intLInfNorm_sqVertex hd (Nat.mod_lt k (by omega)).le)⟩
  have hγ_adj : ∀ k < L, (intAnnulusSubgraph d n).coe.Adj (γ k) (γ (k + 1)) := fun k hk ↦ by
    change (intAnnulusSubgraph d n).Adj _ _
    dsimp only [γ]
    have hmod_k : k % L = k := Nat.mod_eq_of_lt hk
    by_cases hlast : k + 1 = L
    · have hmod_next : (k + 1) % L = 0 := by rw [hlast, Nat.mod_self]
      rw [hmod_k, hmod_next, ← sqVertex_end_eq_zero d n, show 8 * (n + 1) = k + 1 from hlast.symm]
      exact intAnnulusSubgraph_adj_sqVertex hd hk
    · have hk1 : k + 1 < L := by omega
      rw [hmod_k, Nat.mod_eq_of_lt hk1]
      exact intAnnulusSubgraph_adj_sqVertex hd hk
  have hγL : γ L = γ 0 := Subtype.ext (by simp [γ])
  let c : (intAnnulusSubgraph d n).coe.Walk (γ 0) (γ 0) :=
    (sqWalkFrom γ hγ_adj L le_rfl).copy (by simp) hγL
  have hsup : c.support = (List.range (L + 1)).map γ := by
    have hcopy : c.support = (sqWalkFrom γ hγ_adj L le_rfl).support := by
      simp [c]
    rw [hcopy, sqWalkFrom_support γ hγ_adj L le_rfl]
    simp
  have htail_nodup : c.support.tail.Nodup := by
    rw [hsup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    refine List.nodup_range.map_on fun i hi j hj hEq ↦ ?_
    simp only [List.mem_range] at hi hj
    dsimp only [Function.comp_def, γ] at hEq
    have hval := congrArg Subtype.val hEq
    have hmod := sqVertex_injOn hd (Nat.mod_lt (i + 1) (by omega))
      (Nat.mod_lt (j + 1) (by omega)) hval
    have hlt_i : i + 1 ≤ L := by omega
    have hlt_j : j + 1 ≤ L := by omega
    rcases lt_or_eq_of_le hlt_i with hi_lt | hi_eq <;>
      rcases lt_or_eq_of_le hlt_j with hj_lt | hj_eq
    · rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod; omega
    · rw [Nat.mod_eq_of_lt hi_lt, hj_eq, Nat.mod_self] at hmod; omega
    · rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj_lt] at hmod; omega
    · omega
  have hlen : c.length = L := by
    simpa [c] using sqWalkFrom_length γ hγ_adj L le_rfl
  have hnnil : ¬ c.Nil := SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
  have hcyc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, by omega⟩
    rw [SimpleGraph.Walk.support_tail_of_not_nil c hnnil]
    exact htail_nodup
  intro hacyc
  exact hacyc c hcyc

/-- **Section 4.1 (`ER_Polynomial_Reinforcement_RW-R2.tex`, line 1047)**: for every dimension
$d \ge 2$, the integer lattice graph $\mathbb{Z}^d$ (`SimpleGraph.intLatticeGraph d`) belongs to
class $\mathcal{G}$ (`IsInfiniteExhaustionGraph`). -/
theorem intLatticeGraph_isInfiniteExhaustionGraph {d : ℕ} (hd : 2 ≤ d) :
    IsInfiniteExhaustionGraph (SimpleGraph.intLatticeGraph d) := by
  have hinf : Infinite (Fin d → ℤ) := by
    refine Infinite.of_injective (fun n : ℕ ↦ fun _ : Fin d ↦ (n : ℤ)) fun m n h ↦ ?_
    have h0 := congrFun h ⟨0, by omega⟩
    exact Int.ofNat.inj h0
  have hbd : HasBoundedDegree (SimpleGraph.intLatticeGraph d) := by
    rw [hasBoundedDegree_iff_forall_degree_le]
    exact ⟨2 * d, fun x ↦ by simp⟩
  exact ⟨hinf, hbd, SimpleGraph.connected_intLatticeGraph d, intBoxSubgraph d,
    intBoxSubgraph_mono d, iSup_intBoxSubgraph_eq_top d,
    fun n ↦ ⟨intAnnulusSubgraph_connected hd n, intAnnulusSubgraph_not_isAcyclic hd n⟩⟩

end IntLatticeInClassG

/-! ### Locally Finite Infinite-Graph Ant RW and Section 4.1 Remark Statement -/

section InfiniteAntRW

/-- State of the Ant RW on an infinite (locally finite, countable) graph, keeping finitely
supported crossing numbers `(V × V) →₀ ℤ` so the reachable state space remains countable. -/
@[ext]
structure AntInfState (V : Type*) (N : ℕ) : Type _ where
  /-- Current positions of the `N` walkers. -/
  pos : Fin N → V
  /-- Finitely supported antisymmetric crossing-number matrix. -/
  cross : (V × V) →₀ ℤ

instance instCountableAntInfState {V : Type*} [Countable V] (N : ℕ) :
    Countable (AntInfState V N) :=
  Function.Injective.countable (f := fun s : AntInfState V N ↦ (s.pos, s.cross))
    fun s₁ s₂ h ↦ by
      ext i : 2
      · exact congrFun (Prod.ext_iff.mp h).1 i
      · simp only [Prod.ext_iff] at h; rw [h.2]

instance instMeasurableSpaceAntInfState {V : Type*} (N : ℕ) :
    MeasurableSpace (AntInfState V N) := ⊤

instance instDiscreteMeasurableSpaceAntInfState {V : Type*} (N : ℕ) :
    DiscreteMeasurableSpace (AntInfState V N) :=
  ⟨fun _ ↦ trivial⟩

/-- Initial zero-crossing state for `x₀ : Fin N → V`. -/
def AntInfState.init {V : Type*} {N : ℕ} (x₀ : Fin N → V) : AntInfState V N :=
  ⟨x₀, 0⟩

@[simp]
theorem AntInfState.init_pos {V : Type*} {N : ℕ} (x₀ : Fin N → V) :
    (AntInfState.init x₀).pos = x₀ := by rfl

@[simp]
theorem AntInfState.init_cross {V : Type*} {N : ℕ} (x₀ : Fin N → V) :
    (AntInfState.init x₀).cross = 0 := by rfl

/-- Project `AntInfState V N` to the function-valued crossing pair `(Fin N → V) × (V → V → ℤ)`
used by `antMonotEvent` and `antLocTrappEvent`. -/
def AntInfState.toPair {V : Type*} {N : ℕ} (s : AntInfState V N) :
    (Fin N → V) × (V → V → ℤ) :=
  (s.pos, fun u v ↦ s.cross (u, v))

@[simp]
theorem AntInfState.toPair_fst {V : Type*} {N : ℕ} (s : AntInfState V N) :
    s.toPair.1 = s.pos := by rfl

@[simp]
theorem AntInfState.toPair_snd {V : Type*} {N : ℕ} (s : AntInfState V N) (u v : V) :
    s.toPair.2 u v = s.cross (u, v) := by rfl

@[simp]
theorem AntInfState.toPair_init {V : Type*} {N : ℕ} (x₀ : Fin N → V) :
    (AntInfState.init x₀).toPair = antInitState x₀ := by
  rw [antInitState_def]; rfl

private abbrev InfMove {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] {N : ℕ}
    (s : AntInfState V N) :=
  Σ j : Fin N, G.neighborFinset (s.pos j)

private noncomputable def infAntStepTarget {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {N : ℕ} (s : AntInfState V N) (m : InfMove G s) : AntInfState V N :=
  let u := s.pos m.1
  let v := m.2.1
  ⟨Function.update s.pos m.1 v,
    s.cross + Finsupp.single (u, v) 1 - Finsupp.single (v, u) 1⟩

private lemma infAntStepTarget_toPair {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    {N : ℕ} (s : AntInfState V N) (m : InfMove G s) :
    (infAntStepTarget G s m).toPair =
      (Function.update s.pos m.1 m.2.1,
        antCrossUpdate (fun x y ↦ s.cross (x, y)) (s.pos m.1) m.2.1) := by
  have hadj : G.Adj (s.pos m.1) m.2.1 := (G.mem_neighborFinset _ _).mp m.2.2
  have hne : s.pos m.1 ≠ m.2.1 := G.ne_of_adj hadj
  refine Prod.ext rfl (funext fun x ↦ funext fun y ↦ ?_)
  simp only [AntInfState.toPair, infAntStepTarget, Finsupp.sub_apply, Finsupp.add_apply]
  by_cases h1 : x = s.pos m.1 ∧ y = m.2.1
  · rcases h1 with ⟨rfl, rfl⟩
    rw [antCrossUpdate_self _ hne, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (fun h ↦ hne (Prod.ext_iff.mp h).1)]
    omega
  · by_cases h2 : x = m.2.1 ∧ y = s.pos m.1
    · rcases h2 with ⟨rfl, rfl⟩
      rw [antCrossUpdate_symm _ hne,
        Finsupp.single_eq_of_ne (fun h ↦ hne (Prod.ext_iff.mp h).1.symm),
        Finsupp.single_eq_same]
      omega
    · rw [antCrossUpdate_other _ h1 h2,
        Finsupp.single_eq_of_ne (fun h ↦ h1 ⟨(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2⟩),
        Finsupp.single_eq_of_ne (fun h ↦ h2 ⟨(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2⟩)]
      omega

private noncomputable def infAntMoveProb {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (N : ℕ) (W₁ W₂ : ℕ → ℝ) (s : AntInfState V N) (m : InfMove G s) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (N : ℝ)) *
    (antSignedWeight W₁ W₂ (s.cross (s.pos m.1, m.2.1)) /
      ∑ w ∈ G.neighborFinset (s.pos m.1),
        antSignedWeight W₁ W₂ (s.cross (s.pos m.1, w))))

private theorem sum_infAntMoveProb {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] {W₁ W₂ : ℕ → ℝ}
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (s : AntInfState V N) :
    ∑ m : InfMove G s, infAntMoveProb G N W₁ W₂ s m = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hnorm : ∀ j : Fin N,
      (∑ w : G.neighborFinset (s.pos j), infAntMoveProb G N W₁ W₂ s ⟨j, w⟩) =
        ENNReal.ofReal (1 / (N : ℝ)) := fun j ↦ by
    obtain ⟨w₀, hw₀⟩ := hdeg (s.pos j)
    have hmem : w₀ ∈ G.neighborFinset (s.pos j) := (G.mem_neighborFinset _ _).mpr hw₀
    have hden_pos : 0 < ∑ w ∈ G.neighborFinset (s.pos j),
        antSignedWeight W₁ W₂ (s.cross (s.pos j, w)) :=
      Finset.sum_pos (fun _ _ ↦ antSignedWeight_pos hW₁ hW₂ _) ⟨w₀, hmem⟩
    have hterm_nn : ∀ w : G.neighborFinset (s.pos j), 0 ≤ (1 / (N : ℝ)) *
        (antSignedWeight W₁ W₂ (s.cross (s.pos j, w.1)) /
          ∑ u ∈ G.neighborFinset (s.pos j),
            antSignedWeight W₁ W₂ (s.cross (s.pos j, u))) := fun _ ↦
      mul_nonneg (by positivity) (div_nonneg (antSignedWeight_pos hW₁ hW₂ _).le hden_pos.le)
    rw [show (∑ w : G.neighborFinset (s.pos j), infAntMoveProb G N W₁ W₂ s ⟨j, w⟩) =
        ∑ w : G.neighborFinset (s.pos j), ENNReal.ofReal ((1 / (N : ℝ)) *
          (antSignedWeight W₁ W₂ (s.cross (s.pos j, w.1)) /
            ∑ u ∈ G.neighborFinset (s.pos j),
              antSignedWeight W₁ W₂ (s.cross (s.pos j, u)))) from rfl]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ hterm_nn w)]
    have hsum_real : (∑ w : G.neighborFinset (s.pos j), (1 / (N : ℝ)) *
        (antSignedWeight W₁ W₂ (s.cross (s.pos j, w.1)) /
          ∑ u ∈ G.neighborFinset (s.pos j),
            antSignedWeight W₁ W₂ (s.cross (s.pos j, u)))) = 1 / (N : ℝ) := by
      rw [Finset.sum_coe_sort (G.neighborFinset (s.pos j))
        (fun w ↦ (1 / (N : ℝ)) * (antSignedWeight W₁ W₂ (s.cross (s.pos j, w)) /
          ∑ u ∈ G.neighborFinset (s.pos j), antSignedWeight W₁ W₂ (s.cross (s.pos j, u))))]
      rw [← Finset.mul_sum, ← Finset.sum_div, div_self hden_pos.ne', mul_one]
    rw [hsum_real]
  rw [Fintype.sum_sigma]
  simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    mul_one_div_cancel hNpos.ne', ENNReal.ofReal_one]

/-- One-step transition `PMF` of the Ant RW on any locally finite graph `G`. -/
noncomputable def infAntPMF {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (s : AntInfState V N) :
    PMF (AntInfState V N) := by
  classical
  exact (PMF.ofFintype (infAntMoveProb G N W₁ W₂ s) (sum_infAntMoveProb G hdeg N hW₁ hW₂ s)).map
    (infAntStepTarget G s)

/-- Markov kernel of the Ant RW on any countable locally finite graph `G`. -/
noncomputable def infAntKernel {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) :
    Kernel (AntInfState V N) (AntInfState V N) :=
  Kernel.ofPMF (infAntPMF G hdeg N W₁ W₂ hW₁ hW₂)

theorem infAntKernel_def {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) :
    infAntKernel G hdeg N W₁ W₂ hW₁ hW₂ = Kernel.ofPMF (infAntPMF G hdeg N W₁ W₂ hW₁ hW₂) := by
  rfl

instance instIsMarkovKernelInfAntKernel {V : Type*} [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) :
    IsMarkovKernel (infAntKernel G hdeg N W₁ W₂ hW₁ hW₂) := by
  rw [infAntKernel_def]; infer_instance

/-- Path law of the Ant RW on any countable locally finite graph `G` started from `s₀`. -/
noncomputable def infAntLaw {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (s₀ : AntInfState V N) :
    Measure (ℕ → AntInfState V N) :=
  markovChainLaw (Measure.dirac s₀) (infAntKernel G hdeg N W₁ W₂ hW₁ hW₂)

theorem infAntLaw_def {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (s₀ : AntInfState V N) :
    infAntLaw G hdeg N W₁ W₂ hW₁ hW₂ s₀ =
      markovChainLaw (Measure.dirac s₀) (infAntKernel G hdeg N W₁ W₂ hW₁ hW₂) := by rfl

instance instIsProbabilityMeasureInfAntLaw {V : Type*} [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (s₀ : AntInfState V N) :
    IsProbabilityMeasure (infAntLaw G hdeg N W₁ W₂ hW₁ hW₂ s₀) := by
  dsimp only [infAntLaw]; infer_instance

private lemma antPMF_apply_step_helper {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (s : (Fin N → V) × (V → V → ℤ)) {j : Fin N} {u : V} (hadj : G.Adj (s.1 j) u) :
    antPMF G hdeg N W₁ W₂ hW₁ hW₂ s (Function.update s.1 j u, antCrossUpdate s.2 (s.1 j) u) =
      ENNReal.ofReal ((1 / (N : ℝ)) *
        (antSignedWeight W₁ W₂ (s.2 (s.1 j) u) /
          ∑ w ∈ by classical exact G.neighborFinset (s.1 j),
            antSignedWeight W₁ W₂ (s.2 (s.1 j) w))) := by
  rw [← Kernel.ofPMF_apply_singleton (antPMF G hdeg N W₁ W₂ hW₁ hW₂) s _, ← antKernel_def]
  exact antKernel_apply_step G hdeg N W₁ W₂ hW₁ hW₂ s hadj

private lemma antPMF_apply_eq_zero_helper {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {s s' : (Fin N → V) × (V → V → ℤ)}
    (h : ∀ j : Fin N, ∀ u : V, G.Adj (s.1 j) u →
      s' ≠ (Function.update s.1 j u, antCrossUpdate s.2 (s.1 j) u)) :
    antPMF G hdeg N W₁ W₂ hW₁ hW₂ s s' = 0 := by
  rw [← Kernel.ofPMF_apply_singleton (antPMF G hdeg N W₁ W₂ hW₁ hW₂) s _, ← antKernel_def]
  exact antKernel_apply_eq_zero G hdeg N W₁ W₂ hW₁ hW₂ h

/-- On any finite graph, projecting `infAntPMF` via `AntInfState.toPair` agrees identically with
`antPMF`. -/
theorem infAntPMF_map_toPair_eq_antPMF {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, (G.neighborSet v).Nonempty) (N : ℕ) [NeZero N]
    (W₁ W₂ : ℕ → ℝ) (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k) (s : AntInfState V N) :
    (infAntPMF G hdeg N W₁ W₂ hW₁ hW₂ s).map AntInfState.toPair =
      antPMF G hdeg N W₁ W₂ hW₁ hW₂ s.toPair := by
  classical
  let : MeasurableSpace V := ⊤
  have : DiscreteMeasurableSpace V := ⟨fun _ ↦ trivial⟩
  ext p
  simp only [infAntPMF, PMF.map_comp, PMF.map_apply, PMF.ofFintype_apply, tsum_fintype,
    Function.comp_def]
  by_cases hex : ∃ (j : Fin N) (u : V), G.Adj (s.pos j) u ∧
      p = (Function.update s.pos j u, antCrossUpdate s.toPair.2 (s.pos j) u)
  · rcases hex with ⟨j, u, hadj, rfl⟩
    have hstep := antPMF_apply_step_helper G hdeg N W₁ W₂ hW₁ hW₂ s.toPair (j := j) (u := u) hadj
    change (antPMF G hdeg N W₁ W₂ hW₁ hW₂ s.toPair)
      (Function.update s.pos j u, antCrossUpdate s.toPair.2 (s.pos j) u) = _ at hstep
    rw [hstep]
    let m₀ : InfMove G s := ⟨j, ⟨u, (G.mem_neighborFinset _ _).mpr hadj⟩⟩
    rw [Finset.sum_eq_single m₀]
    · have ht := infAntStepTarget_toPair G s m₀
      simp only [m₀] at ht
      have hcond : (Function.update s.pos j u, antCrossUpdate s.toPair.2 (s.pos j) u) =
          (infAntStepTarget G s m₀).toPair := ht.symm
      split_ifs
      dsimp only [infAntMoveProb, m₀]
      congr 3
      refine Finset.sum_congr (Finset.ext fun w ↦ ?_) fun _ _ ↦ rfl
      rw [G.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      rfl
    · rintro ⟨j', ⟨u', hu'⟩⟩ _ hne
      have hadj' : G.Adj (s.pos j') u' := (G.mem_neighborFinset _ _).mp hu'
      have hne_pair : (Function.update s.pos j u, antCrossUpdate s.toPair.2 (s.pos j) u) ≠
          (Function.update s.pos j' u',
            antCrossUpdate (fun x y ↦ s.cross (x, y)) (s.pos j') u') := by
        intro hEq
        have hvec := (Prod.mk.inj hEq).1
        have hj : j = j' := by
          by_contra hjj'
          have hv := congrFun hvec j
          rw [Function.update_self, Function.update_of_ne hjj'] at hv
          exact G.ne_of_adj hadj hv.symm
        subst hj
        have hu_eq : u = u' := by
          have hv := congrFun hvec j
          simpa [Function.update_self] using hv
        subst hu_eq
        exact hne rfl
      simp only [infAntStepTarget_toPair, hne_pair, ↓reduceIte]
    · intro hmem; exact (hmem (Finset.mem_univ m₀)).elim
  · push Not at hex
    rw [antPMF_apply_eq_zero_helper G hdeg N W₁ W₂ hW₁ hW₂ hex]
    dsimp only [AntInfState.toPair] at hex
    refine Finset.sum_eq_zero fun ⟨j, ⟨u, hu⟩⟩ _ ↦ ?_
    have hadj : G.Adj (s.pos j) u := (G.mem_neighborFinset _ _).mp hu
    rw [infAntStepTarget_toPair G s ⟨j, ⟨u, hu⟩⟩]
    simp only [hex j u hadj, ↓reduceIte]

/-- **Section 4.1 infinite-graph extension statement** (`ER_Polynomial_Reinforcement_RW-R2.tex`,
lines 1050--1053): stated informally without proof in the source by citing the unrefereed preprint
`arXiv:1911.07295` (`EFR2019`), asserting that for $G \in \mathcal{G}$
(`IsInfiniteExhaustionGraph`), condition (4.5) (`SatisfiesA2 (graphSupDegree G)`) and
$\Sigma(W_1^{-1}) < \infty$ imply $\mathbb{P}(\mathrm{LocTrapp}) = 1$. -/
def InfiniteGraphLocTrappRemark.{u} : Prop :=
  ∀ {V : Type u} [Countable V] (G : SimpleGraph V) (hG : IsInfiniteExhaustionGraph G)
    [G.LocallyFinite] (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
    (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k),
    SatisfiesA2 (graphSupDegree G) N W₁ W₂ →
    Summable (fun k : ℕ ↦ (W₁ k)⁻¹) →
    ∀ (x₀ : Fin N → V),
      infAntLaw G hG.nonempty_neighborSet N W₁ W₂ hW₁ hW₂ (AntInfState.init x₀)
        ((fun ω n ↦ (ω n).toPair) ⁻¹' antLocTrappEvent G N) = 1

/-- Definitional characterization of `InfiniteGraphLocTrappRemark`. -/
theorem infiniteGraphLocTrappRemark_iff.{u} :
    InfiniteGraphLocTrappRemark.{u} ↔
      ∀ {V : Type u} [Countable V] (G : SimpleGraph V) (hG : IsInfiniteExhaustionGraph G)
        [G.LocallyFinite] (N : ℕ) [NeZero N] (W₁ W₂ : ℕ → ℝ)
        (hW₁ : ∀ k, 0 < W₁ k) (hW₂ : ∀ k, 0 < W₂ k),
        SatisfiesA2 (graphSupDegree G) N W₁ W₂ →
        Summable (fun k : ℕ ↦ (W₁ k)⁻¹) →
        ∀ (x₀ : Fin N → V),
          infAntLaw G hG.nonempty_neighborSet N W₁ W₂ hW₁ hW₂ (AntInfState.init x₀)
            ((fun ω n ↦ (ω n).toPair) ⁻¹' antLocTrappEvent G N) = 1 :=
  Iff.rfl

/-- Exact supremum degree $\sup_{x \in \mathbb{Z}^d} \deg(x) = 2 d$ on
`SimpleGraph.intLatticeGraph d`. -/
theorem graphSupDegree_intLatticeGraph (d : ℕ) :
    graphSupDegree (SimpleGraph.intLatticeGraph d) = 2 * d := by
  rw [graphSupDegree]
  have hrange : (Set.range fun v : Fin d → ℤ ↦
      Nat.card ((SimpleGraph.intLatticeGraph d).neighborSet v)) = {2 * d} := by
    ext k
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl⟩
      rw [Nat.card_eq_fintype_card, (SimpleGraph.intLatticeGraph d).card_neighborSet_eq_degree,
        SimpleGraph.intLatticeGraph_degree]
    · rintro rfl
      refine ⟨0, ?_⟩
      rw [Nat.card_eq_fintype_card, (SimpleGraph.intLatticeGraph d).card_neighborSet_eq_degree,
        SimpleGraph.intLatticeGraph_degree]
  rw [hrange, csSup_singleton]

/-- Joint non-vacuity sanity check for the Section 4.1 infinite-graph hypotheses on $\mathbb{Z}^2$
(`SimpleGraph.intLatticeGraph 2`) with $N = 2$ and $W_1(k) = k^3 + 1$, $W_2(k) = k + 1$. -/
theorem intLatticeGraph_section41_joint_nonvacuity :
    let G := SimpleGraph.intLatticeGraph 2
    let W₁ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (3 : ℝ) + 1
    let W₂ : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (1 : ℝ) + 1
    IsInfiniteExhaustionGraph G ∧ graphSupDegree G = 4 ∧
      SatisfiesA2 (graphSupDegree G) 2 W₁ W₂ ∧ Summable (fun k : ℕ ↦ (W₁ k)⁻¹) := by
  intro G W₁ W₂
  have hG : IsInfiniteExhaustionGraph G := intLatticeGraph_isInfiniteExhaustionGraph (by decide)
  have hdeg : graphSupDegree G = 4 := by
    simpa [G] using graphSupDegree_intLatticeGraph 2
  have hA2 : SatisfiesA2 (graphSupDegree G) 2 W₁ W₂ := by
    rw [hdeg]
    exact satisfiesA2_rpow_add_one (by norm_num) (by norm_num) (by norm_num)
  have hsum : Summable (fun k : ℕ ↦ (W₁ k)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (3 : ℝ)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num))
    refine hp.of_nonneg_of_le (fun k ↦ inv_nonneg.mpr (by positivity)) fun k ↦ ?_
    rw [one_div]
    exact inv_anti₀ (by positivity) (by dsimp only [W₁]; linarith)
  exact ⟨hG, hdeg, hA2, hsum⟩

end InfiniteAntRW

end Papers.arxiv_2105_00880
