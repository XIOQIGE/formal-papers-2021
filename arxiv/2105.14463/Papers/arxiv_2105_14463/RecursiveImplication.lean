module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Batya Kenig, "Approximate Implication with
   d-Separation", arXiv:2105.14463 (v1), https://arxiv.org/abs/2105.14463. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14463.ActiveTrailCompleteness
public import PaperLib.Probability.GraphicalModel.BayesianNetwork

import PaperLib.InformationTheory.Entropy.IMeasure
import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.Probability.GraphicalModel.DSeparation
import PaperLib.Probability.GraphicalModel.Graphoid

/-!
# Approximate Implication for Recursive CIs and d-Separation

Sections 2.3, 4.1, and 6 of Batya Kenig, *"Approximate Implication with d-Separation"*
(`arXiv:2105.14463v1`), formalizing recursive sets of conditional independencies, DAG recursive
bases along topological orderings, the 3-way equivalence among `d`-separation, exact implication
over `gammaSet`, and `1`-approximate implication over `gammaSet` (`AdmitsRelaxation
IsRecursiveSet (gammaSet I) 1`), the positive-polymatroid equivalence for marginal consequents,
the tightness family (``) with a positive entropic witness, and an
intended-domain collider-DAG witness.

## Main declarations

- `Papers.arxiv_2105_14463.prefixFinset`, `Papers.arxiv_2105_14463.recursiveTriple`,
  `Papers.arxiv_2105_14463.recursiveSet`, `Papers.arxiv_2105_14463.IsRecursiveSet`:
  recursive sets of conditional independence triples along `e : Fin n ≃ I`.
- `Papers.arxiv_2105_14463.recursiveDigraph`,
  `Papers.arxiv_2105_14463.isAcyclic_recursiveDigraph`,
  `Papers.arxiv_2105_14463.isTopologicalOrdering_recursiveDigraph`,
  `Papers.arxiv_2105_14463.dagRecursiveBasis`,
  `Papers.arxiv_2105_14463.isRecursiveSet_dagRecursiveBasis`: correspondence between recursive
  sets and acyclic digraphs with topological orderings.
- `Papers.arxiv_2105_14463.dSeparated_imp_modelsApprox_one_recursiveSet`,
  `Papers.arxiv_2105_14463.dSeparated_of_modelsEI_gammaSet_recursiveSet`,
  `Papers.arxiv_2105_14463.dSeparated_iff_modelsApprox_one_recursiveSet`,
  `Papers.arxiv_2105_14463.dSeparated_iff_modelsEI_gammaSet_recursiveSet`: full 3-way
  equivalence among `d`-separation, exact implication over `gammaSet`, and `1`-approximation over
  `gammaSet`.
- `Papers.arxiv_2105_14463.modelsEI_gammaSet_iff_modelsApprox_one_recursiveSet`,
  `Papers.arxiv_2105_14463.admitsRelaxation_one_isRecursiveSet`,
  `Papers.arxiv_2105_14463.modelsEI_deltaSet_iff_modelsApprox_one_recursiveSet_of_isMarginal`:
  repaired Theorem 4.1 (``) over `gammaSet` and positive-polymatroid
  equivalence for marginal consequents.
- `Papers.arxiv_2105_14463.dSeparated_iff_modelsApprox_one_dagRecursiveBasis`,
  `Papers.arxiv_2105_14463.dSeparated_iff_modelsEI_gammaSet_dagRecursiveBasis`:
  soundness and completeness of `d`-separation for `1`-approximate implication in Bayesian
  networks.
- `Papers.arxiv_2105_14463.tightBoundAntecedents`,
  `Papers.arxiv_2105_14463.tightBoundRecursiveSet`,
  `Papers.arxiv_2105_14463.tightBoundConsequent`,
  `Papers.arxiv_2105_14463.isRecursiveSet_tightBoundRecursiveSet`,
  `Papers.arxiv_2105_14463.tightBound_eval_eq`,
  `Papers.arxiv_2105_14463.tightBound_recursiveSet_eval_eq`,
  `Papers.arxiv_2105_14463.exists_tightBound_pos_entropic_witness`:
  tightness of the `1`-approximation bound (``) with a positive entropic
  probability distribution witness.
- `Papers.arxiv_2105_14463.colliderDigraph_dagRecursiveBasis_witness`: intended-domain witness
  on `Digraph.colliderDigraph`.

## Source correspondence

In `mainNoFDs.tex` (`arXiv:2105.14463v1`):
- Section 2.3 (``), Section 4.1 (``):
  `prefixFinset`, `recursiveTriple`, `recursiveSet`, `IsRecursiveSet`, `recursiveDigraph`,
  `dagRecursiveBasis`, `isRecursiveSet_dagRecursiveBasis`.
- Section 4.1 & Section 6 (``, Theorem 4.1, ``):
  `dSeparated_iff_modelsApprox_one_recursiveSet`,
  `modelsEI_gammaSet_iff_modelsApprox_one_recursiveSet`, `admitsRelaxation_one_isRecursiveSet`,
  `modelsEI_deltaSet_iff_modelsApprox_one_recursiveSet_of_isMarginal`,
  `dSeparated_iff_modelsApprox_one_dagRecursiveBasis`,
  `dSeparated_iff_modelsEI_gammaSet_dagRecursiveBasis`.
- Section 6 (``): `tightBoundAntecedents`, `tightBoundRecursiveSet`,
  `tightBoundConsequent`, `isRecursiveSet_tightBoundRecursiveSet`, `tightBound_eval_eq`,
  `tightBound_recursiveSet_eval_eq`, `exists_tightBound_pos_entropic_witness`.

## Formalization notes

In `arXiv:2105.14463v1`, `` (Theorem 4.1) asserts
`Δ_n ⊨_{EI} Σ ⇒ τ ↔ Γ_n ⊨ h(Σ) ≥ h(τ)` for arbitrary consequents `τ`, which fails on the 3-node
collider recursive basis with `τ = ({0}; {1} | {2})` and Bernstein's 3-bit XOR distribution
(formalized in `Papers/arxiv_2105_14463/Counterexamples.lean`). Replacing `Δ_n` by `Γ_n` yields
the exact 3-way equivalence with `d`-separation and `1`-relaxation
(`admitsRelaxation_one_isRecursiveSet`), and the `Δ_n` equivalence holds for marginal consequents
(`modelsEI_deltaSet_iff_modelsApprox_one_recursiveSet_of_isMarginal`). See
`Papers/arxiv_2105_14463/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory MeasureTheory ProbabilityTheory Relation

namespace Papers.arxiv_2105_14463

/-! ### 1. Recursive Sets, Induced Acyclic Digraphs, and DAG Recursive Bases -/

section RecursiveDefs

/-- Prefix `{e j | j < i}` along an enumeration `e : Fin n ≃ I`. -/
def prefixFinset {I : Type*} {n : ℕ} [DecidableEq I] (e : Fin n ≃ I) (i : Fin n) : Finset I :=
  (Finset.univ.filter (· < i)).image e

/-- Definitional unfolding of `prefixFinset`. -/
lemma prefixFinset_def {I : Type*} {n : ℕ} [DecidableEq I] (e : Fin n ≃ I) (i : Fin n) :
    prefixFinset e i = (Finset.univ.filter (· < i)).image e := rfl

/-- Membership characterization of `prefixFinset`. -/
@[simp, grind =] lemma mem_prefixFinset_iff {I : Type*} {n : ℕ} [DecidableEq I]
    {e : Fin n ≃ I} {i : Fin n} {x : I} :
    x ∈ prefixFinset e i ↔ e.symm x < i := by
  simp only [prefixFinset_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, hjx⟩ ↦ by subst hjx; simpa using hj,
    fun h ↦ ⟨e.symm x, h, e.apply_symm_apply x⟩⟩

/-- `e i` does not belong to `prefixFinset e i`. -/
lemma self_notMem_prefixFinset {I : Type*} {n : ℕ} [DecidableEq I] (e : Fin n ≃ I) (i : Fin n) :
    e i ∉ prefixFinset e i := by
  simp

/-- The single triple `(e i; R i | B i)` in a recursive set along `e : Fin n ≃ I`. -/
def recursiveTriple {I : Type*} {n : ℕ} (e : Fin n ≃ I) (R B : Fin n → Finset I) (i : Fin n) :
    CITriple I :=
  ⟨{e i}, R i, B i⟩

/-- Definitional unfolding of `recursiveTriple`. -/
lemma recursiveTriple_def {I : Type*} {n : ℕ} (e : Fin n ≃ I) (R B : Fin n → Finset I)
    (i : Fin n) : recursiveTriple e R B i = ⟨{e i}, R i, B i⟩ := rfl

/-- Evaluation of `(recursiveTriple e R B i).lhs`. -/
@[simp, grind =] lemma recursiveTriple_lhs {I : Type*} {n : ℕ} (e : Fin n ≃ I)
    (R B : Fin n → Finset I) (i : Fin n) : (recursiveTriple e R B i).lhs = {e i} := rfl

/-- Evaluation of `(recursiveTriple e R B i).rhs`. -/
@[simp, grind =] lemma recursiveTriple_rhs {I : Type*} {n : ℕ} (e : Fin n ≃ I)
    (R B : Fin n → Finset I) (i : Fin n) : (recursiveTriple e R B i).rhs = R i := rfl

/-- Evaluation of `(recursiveTriple e R B i).cond`. -/
@[simp, grind =] lemma recursiveTriple_cond {I : Type*} {n : ℕ} (e : Fin n ≃ I)
    (R B : Fin n → Finset I) (i : Fin n) : (recursiveTriple e R B i).cond = B i := rfl

/-- The recursive set of triples `{(e i; R i | B i) | i : Fin n}` along an enumeration
`e : Fin n ≃ I`, where `R i ∪ B i = prefixFinset e i` for each `i`. -/
def recursiveSet {I : Type*} {n : ℕ} [DecidableEq I] (e : Fin n ≃ I) (R B : Fin n → Finset I) :
    Finset (CITriple I) :=
  Finset.univ.image (recursiveTriple e R B)

/-- Definitional unfolding of `recursiveSet`. -/
lemma recursiveSet_def {I : Type*} {n : ℕ} [DecidableEq I] (e : Fin n ≃ I)
    (R B : Fin n → Finset I) :
    recursiveSet e R B = Finset.univ.image (recursiveTriple e R B) := rfl

/-- Membership characterization of `recursiveSet`. -/
@[simp, grind =] lemma mem_recursiveSet_iff {I : Type*} {n : ℕ} [DecidableEq I]
    {e : Fin n ≃ I} {R B : Fin n → Finset I} {σ : CITriple I} :
    σ ∈ recursiveSet e R B ↔ ∃ i : Fin n, recursiveTriple e R B i = σ := by
  simp [recursiveSet_def]

/-- Predicate asserting that `Σ` is a recursive set of conditional independence triples over `I`:
there exist `e : Fin (Fintype.card I) ≃ I` and sets `R B` covering every strict prefix
(`R i ∪ B i = prefixFinset e i`) such that `Σ = recursiveSet e R B`. -/
def IsRecursiveSet {I : Type*} [Fintype I] [DecidableEq I] (S : Finset (CITriple I)) : Prop :=
  ∃ (e : Fin (Fintype.card I) ≃ I) (R B : Fin (Fintype.card I) → Finset I),
    (∀ i, R i ∪ B i = prefixFinset e i) ∧ S = recursiveSet e R B

/-- Definitional unfolding of `IsRecursiveSet`. -/
lemma isRecursiveSet_def {I : Type*} [Fintype I] [DecidableEq I] (S : Finset (CITriple I)) :
    IsRecursiveSet S =
      ∃ (e : Fin (Fintype.card I) ≃ I) (R B : Fin (Fintype.card I) → Finset I),
        (∀ i, R i ∪ B i = prefixFinset e i) ∧ S = recursiveSet e R B := rfl

/-- Equivalence characterization of `IsRecursiveSet`. -/
@[simp, grind =] lemma isRecursiveSet_iff {I : Type*} [Fintype I] [DecidableEq I]
    {S : Finset (CITriple I)} :
    IsRecursiveSet S ↔
      ∃ (e : Fin (Fintype.card I) ≃ I) (R B : Fin (Fintype.card I) → Finset I),
        (∀ i, R i ∪ B i = prefixFinset e i) ∧ S = recursiveSet e R B := Iff.rfl

/-- The digraph induced by an ordering `e : Fin n ≃ I` and parent sets `B : Fin n → Finset I`,
with arc `u → v` iff `u ∈ B (e.symm v)`. -/
def recursiveDigraph {I : Type*} {n : ℕ} (e : Fin n ≃ I) (B : Fin n → Finset I) : Digraph I where
  Adj u v := u ∈ B (e.symm v)

/-- Definitional unfolding of `recursiveDigraph`. -/
lemma recursiveDigraph_def {I : Type*} {n : ℕ} (e : Fin n ≃ I) (B : Fin n → Finset I) :
    recursiveDigraph e B = ⟨fun u v ↦ u ∈ B (e.symm v)⟩ := rfl

/-- Adjacency characterization of `recursiveDigraph`. -/
@[simp, grind =] lemma recursiveDigraph_adj {I : Type*} {n : ℕ} {e : Fin n ≃ I}
    {B : Fin n → Finset I} {u v : I} :
    (recursiveDigraph e B).Adj u v ↔ u ∈ B (e.symm v) := Iff.rfl

private lemma recursiveDigraph_symm_lt {I : Type*} {n : ℕ} [DecidableEq I]
    {e : Fin n ≃ I} {B : Fin n → Finset I} (hB : ∀ i, B i ⊆ prefixFinset e i)
    {u v : I} (huv : (recursiveDigraph e B).Adj u v) : e.symm u < e.symm v := by
  exact mem_prefixFinset_iff.mp (hB (e.symm v) huv)

/-- When every parent set `B i` lies in `prefixFinset e i`, `recursiveDigraph e B` is acyclic. -/
theorem isAcyclic_recursiveDigraph {I : Type*} {n : ℕ} [DecidableEq I]
    {e : Fin n ≃ I} {B : Fin n → Finset I} (hB : ∀ i, B i ⊆ prefixFinset e i) :
    (recursiveDigraph e B).IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_linearOrder]
  refine ⟨LinearOrder.lift' e.symm e.symm.injective, fun u v huv ↦ ?_⟩
  exact recursiveDigraph_symm_lt hB huv

/-- When `n = Fintype.card I` and `∀ i, B i ⊆ prefixFinset e i`, `e` is a topological ordering of
`recursiveDigraph e B`. -/
theorem isTopologicalOrdering_recursiveDigraph {I : Type*} [Fintype I] [DecidableEq I]
    {e : Fin (Fintype.card I) ≃ I} {B : Fin (Fintype.card I) → Finset I}
    (hB : ∀ i, B i ⊆ prefixFinset e i) :
    (recursiveDigraph e B).IsTopologicalOrdering e := by
  rw [(isAcyclic_recursiveDigraph hB).isTopologicalOrdering_iff_adj_imp_lt]
  exact fun _ _ huv ↦ recursiveDigraph_symm_lt hB huv

/-- Canonical recursive basis of a finite digraph `D` along an ordering
`σ : Fin (Fintype.card V) ≃ V`, sending each `i` to `(σ i; prefix \ parents | parents)`. -/
def dagRecursiveBasis {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) : Finset (CITriple V) :=
  let B : Fin (Fintype.card V) → Finset V := fun i ↦
    @Finset.filter V (fun w ↦ w ∈ D.inNeighborSet (σ i)) (Classical.decPred _) Finset.univ
  let R : Fin (Fintype.card V) → Finset V := fun i ↦ prefixFinset σ i \ B i
  recursiveSet σ R B

/-- Definitional unfolding of `dagRecursiveBasis`. -/
lemma dagRecursiveBasis_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) :
    dagRecursiveBasis D σ =
      let B : Fin (Fintype.card V) → Finset V := fun i ↦
        @Finset.filter V (fun w ↦ w ∈ D.inNeighborSet (σ i)) (Classical.decPred _) Finset.univ
      let R : Fin (Fintype.card V) → Finset V := fun i ↦ prefixFinset σ i \ B i
      recursiveSet σ R B := rfl

/-- Along a topological ordering `σ` of a loopless digraph `D`, `dagRecursiveBasis D σ` satisfies
`IsRecursiveSet`. -/
theorem isRecursiveSet_dagRecursiveBasis {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsLoopless) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) :
    IsRecursiveSet (dagRecursiveBasis D σ) := by
  let B : Fin (Fintype.card V) → Finset V := fun i ↦
    @Finset.filter V (fun w ↦ w ∈ D.inNeighborSet (σ i)) (Classical.decPred _) Finset.univ
  let R : Fin (Fintype.card V) → Finset V := fun i ↦ prefixFinset σ i \ B i
  refine ⟨σ, R, B, fun i ↦ ?_, dagRecursiveBasis_def D σ⟩
  rw [Finset.sdiff_union_self_eq_union, Finset.union_eq_left]
  intro w hw
  have hmem : w ∈ D.inNeighborSet (σ i) := by
    simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using hw
  have hpref := hσ.inNeighborSet_subset_prefix hD i hmem
  rcases hpref with ⟨j, hj, rfl⟩
  simp [hj]

private lemma recursiveTriple_injective {I : Type*} {n : ℕ} (e : Fin n ≃ I)
    (R B : Fin n → Finset I) : Function.Injective (recursiveTriple e R B) := by
  intro i j hij
  have hl : ({e i} : Finset I) = {e j} := congrArg CITriple.lhs hij
  exact e.injective (Finset.singleton_injective hl)

private lemma ciSetEval_recursiveSet {I : Type*} {n : ℕ} [DecidableEq I]
    (h : Finset I → ℝ) (e : Fin n ≃ I) (R B : Fin n → Finset I) :
    ciSetEval h (recursiveSet e R B) = ∑ i : Fin n, (recursiveTriple e R B i).eval h := by
  rw [ciSetEval_def, recursiveSet_def, Finset.sum_image]
  intro i _ j _ hij
  exact recursiveTriple_injective e R B hij

end RecursiveDefs

/-! ### 2. Soundness of `d`-Separation for `1`-Approximate Implication -/

section DSepSoundness

private lemma dSeparated_sdiff_iff {V : Type*} {D : Digraph V} {A B C : Set V} :
    D.DSeparated (A \ C) (B \ C) C ↔ D.DSeparated A B C := by
  refine ⟨fun h a ha b hb p hp ↦ h ⟨ha, hp.1.1⟩ ⟨hb, hp.1.2.1⟩ p hp,
    fun h ↦ (h.mono_left Set.sdiff_subset).mono_right Set.sdiff_subset⟩

private lemma dSeparated_disjoint_of_disjoint_cond {V : Type*} {D : Digraph V}
    {A B C : Set V} (hsep : D.DSeparated A B C) (hAC : Disjoint A C) : Disjoint A B := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have hxC : x ∉ C := Set.disjoint_left.mp hAC hxA
  exact hsep hxA hxB .nil ⟨⟨hxC, hxC, fun _ hk ↦ by simp at hk⟩, SimpleGraph.Walk.IsPath.nil⟩

private def dropLastFinEquiv {I : Type*} {m : ℕ} [Fintype I] [DecidableEq I]
    (e : Fin (m + 1) ≃ I) :
    Fin m ≃ ↥(Finset.univ.erase (e (Fin.last m))) where
  toFun j := ⟨e j.castSucc, Finset.mem_erase.mpr
    ⟨e.injective.ne (Fin.castSucc_lt_last j).ne, Finset.mem_univ _⟩⟩
  invFun v := by
    let k : Fin (m + 1) := e.symm v.1
    have hne : k ≠ Fin.last m := fun heq ↦ by
      have hv := (Finset.mem_erase.mp v.2).1
      apply hv
      have h' := congrArg e heq
      simpa [k] using h'
    exact k.castPred hne
  left_inv j := by
    ext1
    change (e.symm (e j.castSucc)).val = j.val
    simp
  right_inv v := by
    ext1
    change e ((e.symm v.1).castPred _).castSucc = v.1
    rw [Fin.castSucc_castPred, e.apply_symm_apply]

private lemma prefixFinset_last {I : Type*} {m : ℕ} [Fintype I] [DecidableEq I]
    (e : Fin (m + 1) ≃ I) :
    prefixFinset e (Fin.last m) = Finset.univ.erase (e (Fin.last m)) := by
  ext x
  rw [mem_prefixFinset_iff, Finset.mem_erase]
  refine ⟨fun hlt ↦ ⟨fun heq ↦ ?_, Finset.mem_univ _⟩, fun ⟨hne, _⟩ ↦ ?_⟩
  · subst heq
    simp at hlt
  · exact lt_of_le_of_ne (Fin.le_last _) fun heq ↦ hne (by
      have := congrArg e heq
      simpa using this)

private lemma mem_dropLastFinEquiv_prefix_iff {I : Type*} {m : ℕ} [Fintype I] [DecidableEq I]
    (e : Fin (m + 1) ≃ I) (j : Fin m) (x : I) (hx : x ∈ Finset.univ.erase (e (Fin.last m))) :
    ⟨x, hx⟩ ∈ prefixFinset (dropLastFinEquiv e) j ↔ x ∈ prefixFinset e j.castSucc := by
  rw [mem_prefixFinset_iff, mem_prefixFinset_iff, ← Fin.val_fin_lt, ← Fin.val_fin_lt]
  rfl

private lemma notMem_vars_prefixTriple {I : Type*} {m : ℕ} [DecidableEq I]
    (e : Fin (m + 1) ≃ I) (R B : Fin (m + 1) → Finset I)
    (hcov : ∀ i, R i ∪ B i = prefixFinset e i) (j : Fin m) :
    e (Fin.last m) ∉ (recursiveTriple e R B j.castSucc).vars := by
  intro hv
  have hcov_j := hcov j.castSucc
  simp only [recursiveTriple_def, CITriple.vars_mk, Finset.mem_union] at hv
  rcases hv with (hl | hr) | hb
  · rw [Finset.mem_singleton] at hl
    exact (Fin.castSucc_lt_last j).ne (e.injective hl.symm)
  · have hmem : e (Fin.last m) ∈ prefixFinset e j.castSucc :=
      hcov_j ▸ Finset.mem_union_left _ hr
    rw [mem_prefixFinset_iff, e.symm_apply_apply] at hmem
    exact (Fin.not_lt.mpr (Fin.le_last j.castSucc)) hmem
  · have hmem : e (Fin.last m) ∈ prefixFinset e j.castSucc :=
      hcov_j ▸ Finset.mem_union_right _ hb
    rw [mem_prefixFinset_iff, e.symm_apply_apply] at hmem
    exact (Fin.not_lt.mpr (Fin.le_last j.castSucc)) hmem

private lemma recursiveSet_erase_last {I : Type*} {m : ℕ} [Fintype I] [DecidableEq I]
    (e : Fin (m + 1) ≃ I) (R B : Fin (m + 1) → Finset I)
    (hcov : ∀ i, R i ∪ B i = prefixFinset e i) :
    let vLast := e (Fin.last m)
    let U := Finset.univ.erase vLast
    let σLast := recursiveTriple e R B (Fin.last m)
    let e' := dropLastFinEquiv e
    let R' : Fin m → Finset ↥U := fun j ↦ (R j.castSucc).subtype (· ∈ U)
    let B' : Fin m → Finset ↥U := fun j ↦ (B j.castSucc).subtype (· ∈ U)
    (∀ j, R' j ∪ B' j = prefixFinset e' j) ∧
      ((recursiveSet e R B).erase σLast).image (CITriple.restrictSubtype U) =
        recursiveSet e' R' B' := by
  intro vLast U σLast e' R' B'
  have hnot_last : ∀ j : Fin m, vLast ∉ (recursiveTriple e R B j.castSucc).vars :=
    notMem_vars_prefixTriple e R B hcov
  have hne_last : ∀ j : Fin m, recursiveTriple e R B j.castSucc ≠ σLast := by
    intro j heq
    have hmem : vLast ∈ σLast.vars := by
      simp [σLast, recursiveTriple_def, CITriple.vars_mk, vLast]
    rw [← heq] at hmem
    exact hnot_last j hmem
  have hcov' : ∀ j : Fin m, R' j ∪ B' j = prefixFinset e' j := by
    intro j
    ext ⟨x, hx⟩
    simp only [R', B', Finset.mem_union, Finset.mem_subtype]
    rw [mem_dropLastFinEquiv_prefix_iff e j x hx, ← Finset.mem_union, hcov j.castSucc]
  refine ⟨hcov', ?_⟩
  ext σ'
  simp only [Finset.mem_image, Finset.mem_erase, mem_recursiveSet_iff]
  constructor
  · rintro ⟨σ, ⟨hne, j, rfl⟩, rfl⟩
    have hjne : j ≠ Fin.last m := fun hj ↦ hne (hj ▸ rfl)
    let j' : Fin m := j.castPred hjne
    have hj_eq : j'.castSucc = j := Fin.castSucc_castPred j hjne
    refine ⟨j', ?_⟩
    ext1
    · ext ⟨x, hx⟩
      simp only [recursiveTriple_def, CITriple.restrictSubtype_mk, Finset.mem_subtype,
        Finset.mem_singleton, ← hj_eq]
      exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    · simp only [recursiveTriple_def, CITriple.restrictSubtype_mk, R', hj_eq]
    · simp only [recursiveTriple_def, CITriple.restrictSubtype_mk, B', hj_eq]
  · rintro ⟨j, rfl⟩
    refine ⟨recursiveTriple e R B j.castSucc, ⟨hne_last j, j.castSucc, rfl⟩, ?_⟩
    ext1
    · ext ⟨x, hx⟩
      simp only [recursiveTriple_def, CITriple.restrictSubtype_mk, Finset.mem_subtype,
        Finset.mem_singleton]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    · rfl
    · rfl

private def liftSkeletonHom {I : Type*} {U : Finset I} {D' : Digraph ↥U} {D : Digraph I}
    (hadj : ∀ x y : ↥U, D'.Adj x y ↔ D.Adj x.1 y.1) :
    D'.toSimpleGraphInclusive →g D.toSimpleGraphInclusive where
  toFun x := x.1
  map_rel' {x y} hxy := by
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hxy ⊢
    exact ⟨fun heq ↦ hxy.1 (Subtype.ext heq),
      hxy.2.elim (fun h ↦ Or.inl ((hadj x y).mp h)) (fun h ↦ Or.inr ((hadj y x).mp h))⟩

private lemma liftWalk_isActive {I : Type*} {U : Finset I} {D' : Digraph ↥U} {D : Digraph I}
    (hadj : ∀ x y : ↥U, D'.Adj x y ↔ D.Adj x.1 y.1)
    {C' : Set ↥U} {C : Set I}
    (hC_sub : ∀ x : ↥U, x ∈ C' → x.1 ∈ C)
    (hC_inv : ∀ x : ↥U, x.1 ∈ C → x ∈ C')
    {a b : ↥U} {p : D'.toSimpleGraphInclusive.Walk a b}
    (hp : D'.IsActiveWalk C' p) :
    D.IsActiveWalk C (p.map (liftSkeletonHom hadj)) := by
  have hreach_lift : ∀ x s : ↥U, ReflTransGen D'.Adj x s → ReflTransGen D.Adj x.1 s.1 := by
    intro x s hxs
    induction hxs with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.tail ((hadj _ _).mp hxy)
  have hanc : ∀ x : ↥U, x ∈ D'.ancestralClosure C' → x.1 ∈ D.ancestralClosure C := by
    rintro x ⟨s, hsC', hxs⟩
    exact ⟨s.1, hC_sub s hsC', hreach_lift x s hxs⟩
  refine ⟨fun haC ↦ hp.1 (hC_inv a haC), fun hbC ↦ hp.2.1 (hC_inv b hbC), fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.length_map] at hk
  simp only [SimpleGraph.Walk.getVert_map]
  change (D.Adj (p.getVert k).1 (p.getVert (k + 1)).1 ∧
        D.Adj (p.getVert (k + 2)).1 (p.getVert (k + 1)).1 →
      (p.getVert (k + 1)).1 ∈ D.ancestralClosure C) ∧
    (¬ (D.Adj (p.getVert k).1 (p.getVert (k + 1)).1 ∧
        D.Adj (p.getVert (k + 2)).1 (p.getVert (k + 1)).1) →
      (p.getVert (k + 1)).1 ∉ C)
  obtain ⟨hcol, hnon⟩ := hp.2.2 k hk
  refine ⟨fun ⟨h1, h2⟩ ↦ hanc _ (hcol ⟨(hadj _ _).mpr h1, (hadj _ _).mpr h2⟩),
    fun hnc hC ↦ hnon (fun ⟨h1, h2⟩ ↦ hnc ⟨(hadj _ _).mp h1, (hadj _ _).mp h2⟩) (hC_inv _ hC)⟩

private lemma isActiveWalk_append_of_active {V : Type*} {D : Digraph V} {C : Set V}
    {a x b : V} {p : D.toSimpleGraphInclusive.Walk a x} {q : D.toSimpleGraphInclusive.Walk x b}
    (hp : D.IsActiveWalk C p) (hq : D.IsActiveWalk C q)
    (hmid : 0 < p.length → 0 < q.length →
      (D.Adj (p.getVert (p.length - 1)) x ∧ D.Adj (q.getVert 1) x →
          x ∈ D.ancestralClosure C) ∧
        (¬ (D.Adj (p.getVert (p.length - 1)) x ∧ D.Adj (q.getVert 1) x) → x ∉ C)) :
    D.IsActiveWalk C (p.append q) := by
  refine ⟨hp.1, hq.2.1, fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.length_append] at hk
  rcases lt_trichotomy (k + 1) p.length with hlt | heq | hgt
  · have h0 : (p.append q).getVert k = p.getVert k :=
      by simp [SimpleGraph.Walk.getVert_append', show k ≤ p.length by omega]
    have h1 : (p.append q).getVert (k + 1) = p.getVert (k + 1) :=
      by simp [SimpleGraph.Walk.getVert_append', show k + 1 ≤ p.length by omega]
    have h2 : (p.append q).getVert (k + 2) = p.getVert (k + 2) :=
      by simp [SimpleGraph.Walk.getVert_append', show k + 2 ≤ p.length by omega]
    rw [h0, h1, h2]
    exact hp.2.2 k hlt
  · have h0 : (p.append q).getVert k = p.getVert (p.length - 1) := by
      rw [show k = p.length - 1 by omega]
      simp [SimpleGraph.Walk.getVert_append']
    have h1 : (p.append q).getVert (k + 1) = x := by
      rw [heq]
      simp [SimpleGraph.Walk.getVert_append']
    have h2 : (p.append q).getVert (k + 2) = q.getVert 1 := by
      rw [show k + 2 = p.length + 1 by omega]
      simp [SimpleGraph.Walk.getVert_append]
    rw [h0, h1, h2]
    exact hmid (by omega) (by omega)
  · let j := k - p.length
    have h0 : (p.append q).getVert k = q.getVert j := by
      have hnot : ¬ k < p.length := by omega
      simp [SimpleGraph.Walk.getVert_append, hnot, j]
    have h1 : (p.append q).getVert (k + 1) = q.getVert (j + 1) := by
      have hnot : ¬ k + 1 < p.length := by omega
      simp only [SimpleGraph.Walk.getVert_append, hnot, ↓reduceIte]
      congr 1; omega
    have h2 : (p.append q).getVert (k + 2) = q.getVert (j + 2) := by
      have hnot : ¬ k + 2 < p.length := by omega
      simp only [SimpleGraph.Walk.getVert_append, hnot, ↓reduceIte]
      congr 1; omega
    rw [h0, h1, h2]
    exact hq.2.2 j (by omega)

private lemma isActiveWalk_cons_bwd {V : Type*} {D : Digraph V} (hD : D.IsAcyclic) {C : Set V}
    {v u b : V} (huv : D.Adj u v) (hvC : v ∉ C)
    {p : D.toSimpleGraphInclusive.Walk u b} (hp : D.IsActiveWalk C p) :
    D.IsActiveWalk C (.cons (show D.toSimpleGraphInclusive.Adj v u from
      ⟨(hD.isLoopless.ne_of_adj huv).symm, Or.inr huv⟩) p) := by
  refine ⟨hvC, hp.2.1, fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.length_cons] at hk
  cases k with
  | zero =>
    simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ]
    exact ⟨fun ⟨hvu, _⟩ ↦ (hD.isOriented.not_adj_symm huv hvu).elim, fun _ ↦ hp.1⟩
  | succ k' =>
    simpa only [SimpleGraph.Walk.getVert_cons_succ] using hp.2.2 k' (by omega)

private lemma dSeparated_imp_modelsApprox_one_aux :
    ∀ n : ℕ, ∀ {I : Type*} [DecidableEq I] (e : Fin n ≃ I) (R B : Fin n → Finset I),
      (∀ i, R i ∪ B i = prefixFinset e i) →
      ∀ τ : CITriple I,
        (recursiveDigraph e B).DSeparated (τ.lhs : Set I) (τ.rhs : Set I) (τ.cond : Set I) →
        ∀ h ∈ gammaSet I, τ.eval h ≤ ciSetEval h (recursiveSet e R B) := by
  intro n
  induction n with
  | zero =>
    intro I _ e R B _ τ _ h hh
    have hL : τ.lhs = ∅ := by
      ext x
      exact (Fin.elim0 (e.symm x))
    rw [CITriple.eval_def, hL, condMutualInfo_empty_left]
    exact ciSetEval_nonneg hh _
  | succ m ih =>
    intro I _ e R B hcov τ hsep h hh
    let _ : Fintype I := Fintype.ofEquiv (Fin (m + 1)) e
    let D : Digraph I := recursiveDigraph e B
    have hB_sub : ∀ i, B i ⊆ prefixFinset e i := fun i ↦
      hcov i ▸ Finset.subset_union_right
    have hD : D.IsAcyclic := isAcyclic_recursiveDigraph hB_sub
    let X₀ : Finset I := τ.lhs \ τ.cond
    let Y₀ : Finset I := τ.rhs \ τ.cond
    let Z : Finset I := τ.cond
    have hsep₀ : D.DSeparated (X₀ : Set I) (Y₀ : Set I) (Z : Set I) := by
      have h1 : D.DSeparated ((τ.lhs : Set I) \ (τ.cond : Set I))
          ((τ.rhs : Set I) \ (τ.cond : Set I)) (τ.cond : Set I) :=
        dSeparated_sdiff_iff.mpr hsep
      simpa only [X₀, Y₀, Z, Finset.coe_sdiff] using h1
    have hdisj_XZ : Disjoint X₀ Z := Finset.sdiff_disjoint
    have hdisj_YZ : Disjoint Y₀ Z := Finset.sdiff_disjoint
    have hdisj_XY : Disjoint X₀ Y₀ := by
      rw [← Finset.disjoint_coe]
      exact dSeparated_disjoint_of_disjoint_cond hsep₀ (Finset.disjoint_coe.mpr hdisj_XZ)
    have hτ_eq : τ.eval h = condMutualInfo h X₀ Y₀ Z := by
      rw [CITriple.eval_def, ← condMutualInfo_sdiff_left, ← condMutualInfo_sdiff_right]
    rw [hτ_eq]
    let vLast : I := e (Fin.last m)
    let U : Finset I := Finset.univ.erase vLast
    let σLast : CITriple I := recursiveTriple e R B (Fin.last m)
    let S : Finset (CITriple I) := recursiveSet e R B
    let S' : Finset (CITriple I) := S.erase σLast
    let e' : Fin m ≃ ↥U := dropLastFinEquiv e
    let R' : Fin m → Finset ↥U := fun j ↦ (R j.castSucc).subtype (· ∈ U)
    let B' : Fin m → Finset ↥U := fun j ↦ (B j.castSucc).subtype (· ∈ U)
    let D' : Digraph ↥U := recursiveDigraph e' B'
    have hσLast_mem : σLast ∈ S := mem_recursiveSet_iff.mpr ⟨Fin.last m, rfl⟩
    obtain ⟨hcov', hS'_img⟩ := recursiveSet_erase_last e R B hcov
    have hB'_sub : ∀ j, B' j ⊆ prefixFinset e' j := fun j ↦
      hcov' j ▸ Finset.subset_union_right
    have hD' : D'.IsAcyclic := isAcyclic_recursiveDigraph hB'_sub
    have hS_split : ciSetEval h S = σLast.eval h + ciSetEval h S' :=
      ciSetEval_eq_add_erase h hσLast_mem
    have hvS' : ∀ σ ∈ S', vLast ∉ σ.vars := by
      intro σ hσ hv
      obtain ⟨hne, i, rfl⟩ := by
        simpa [S', S, mem_recursiveSet_iff, Finset.mem_erase] using hσ
      have hine : i ≠ Fin.last m := fun hi ↦ hne (hi ▸ rfl)
      have hi_eq : (i.castPred hine).castSucc = i := Fin.castSucc_castPred i hine
      rw [← hi_eq] at hv
      exact notMem_vars_prefixTriple e R B hcov (i.castPred hine) hv
    have hS'_eval_eq : ciSetEval (fun A : Finset ↥U ↦ h (A.image Subtype.val))
        (recursiveSet e' R' B') = ciSetEval h S' := by
      rw [← hS'_img]
      have hS'_vars : ∀ σ ∈ S', σ.vars ⊆ U := fun σ hσ ↦
        Finset.subset_erase.mpr ⟨Finset.subset_univ _, hvS' σ hσ⟩
      have hSeq :
          (S'.image (CITriple.restrictSubtype U)).image (CITriple.map Subtype.val) = S' := by
        rw [Finset.image_image]
        ext σ
        simp only [Finset.mem_image, Function.comp_apply]
        exact ⟨fun ⟨σ', hσ', heq⟩ ↦ (CITriple.map_restrictSubtype (hS'_vars σ' hσ') ▸ heq) ▸ hσ',
          fun hσ ↦ ⟨σ, hσ, CITriple.map_restrictSubtype (hS'_vars σ hσ)⟩⟩
      rw [← ciSetEval_image_map_subtype U h (S'.image (CITriple.restrictSubtype U)), hSeq]
    have hD'_adj : ∀ x y : ↥U, D'.Adj x y ↔ D.Adj x.1 y.1 := by
      intro x y
      rw [recursiveDigraph_adj, recursiveDigraph_adj]
      have hy_eq : (e'.symm y).castSucc = e.symm y.1 := by
        have h1 := e'.apply_symm_apply y
        have h2 : e (e'.symm y).castSucc = y.1 := congrArg Subtype.val h1
        exact e.injective (by simpa using h2)
      simp only [B', Finset.mem_subtype, hy_eq]
    have hIH_U : ∀ (A₁ B₁ C₁ : Finset I), vLast ∉ A₁ → vLast ∉ B₁ → vLast ∉ C₁ →
        D'.DSeparated ((A₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
          ((B₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
          ((C₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U) →
        condMutualInfo h A₁ B₁ C₁ ≤ ciSetEval h S' := by
      intro A₁ B₁ C₁ hvA hvB hvC hsep'
      let τ₁ : CITriple I := ⟨A₁, B₁, C₁⟩
      have hτ₁_vars : τ₁.vars ⊆ U := by
        refine Finset.subset_erase.mpr ⟨Finset.subset_univ _, ?_⟩
        simp [τ₁, CITriple.vars_mk, hvA, hvB, hvC]
      have hle := ih e' R' B' hcov' (τ₁.restrictSubtype U) hsep'
        (fun A : Finset ↥U ↦ h (A.image Subtype.val)) (hh.subtype U)
      rw [hS'_eval_eq, ← (τ₁.restrictSubtype U).eval_map_subtype U h,
        CITriple.map_restrictSubtype hτ₁_vars] at hle
      exact hle
    have hsink : ∀ w : I, ¬ D.Adj vLast w := by
      intro w hvw
      have hlt := recursiveDigraph_symm_lt hB_sub hvw
      rw [show e.symm vLast = Fin.last m by simp [vLast]] at hlt
      exact (Fin.not_lt.mpr (Fin.le_last (e.symm w))) hlt
    let Blast : Finset I := B (Fin.last m)
    let Rlast : Finset I := R (Fin.last m)
    have hRB_eq : Rlast ∪ Blast = U := by
      change R (Fin.last m) ∪ B (Fin.last m) = Finset.univ.erase (e (Fin.last m))
      rw [← prefixFinset_last e]
      exact hcov (Fin.last m)
    have hBlast_sub_U : Blast ⊆ U := hRB_eq ▸ Finset.subset_union_right
    have hvBlast : vLast ∉ Blast := fun hv ↦ (Finset.mem_erase.mp (hBlast_sub_U hv)).1 rfl
    have hpa_last : ∀ u : I, D.Adj u vLast ↔ u ∈ Blast := by
      intro u
      rw [recursiveDigraph_adj]
      simp [vLast, Blast]
    have hlift_sep : ∀ (A₁ B₁ C₁ : Finset I) (C_big : Finset I),
        vLast ∉ A₁ → vLast ∉ B₁ → C₁ = C_big.erase vLast →
        D.DSeparated (A₁ : Set I) (B₁ : Set I) (C_big : Set I) →
        D'.DSeparated ((A₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
          ((B₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
          ((C₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U) := by
      intro A₁ B₁ C₁ C_big _ _ hC₁eq hsep_big a ha b hb p hp
      have ha' : a.1 ∈ (A₁ : Set I) := by simpa [Finset.mem_subtype] using ha
      have hb' : b.1 ∈ (B₁ : Set I) := by simpa [Finset.mem_subtype] using hb
      have hC_sub : ∀ x : ↥U, x ∈ ((C₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U) →
          x.1 ∈ (C_big : Set I) := by
        intro x hx
        have hx' : x.1 ∈ C₁ := by simpa [Finset.mem_subtype] using hx
        exact Finset.mem_of_mem_erase (hC₁eq ▸ hx')
      have hC_inv : ∀ x : ↥U, x.1 ∈ (C_big : Set I) →
          x ∈ ((C₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U) := by
        intro x hx
        have hne : x.1 ≠ vLast := (Finset.mem_erase.mp x.2).1
        have hx' : x.1 ∈ C₁ := hC₁eq.symm ▸ Finset.mem_erase.mpr ⟨hne, hx⟩
        simpa [Finset.mem_subtype] using hx'
      exact hD.dSeparated_iff_forall_not_isActiveWalk.mp hsep_big ha' hb'
        (p.map (liftSkeletonHom hD'_adj)) (liftWalk_isActive hD'_adj hC_sub hC_inv hp.1)
    by_cases hvZ : vLast ∈ Z
    · -- Case 2: vLast ∈ Z
      let Z₀ : Finset I := Z.erase vLast
      have hvZ₀ : vLast ∉ Z₀ := Finset.notMem_erase vLast Z
      have hZ_eq : Z = insert vLast Z₀ := (Finset.insert_erase hvZ).symm
      have hvX₀ : vLast ∉ X₀ := Finset.disjoint_right.mp hdisj_XZ hvZ
      have hvY₀ : vLast ∉ Y₀ := Finset.disjoint_right.mp hdisj_YZ hvZ
      have hsep_XY_Z₀ : D'.DSeparated ((X₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
          ((Y₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
          ((Z₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U) :=
        hlift_sep X₀ Y₀ Z₀ Z hvX₀ hvY₀ rfl hsep₀
      have hsep_or :
          D'.DSeparated ((X₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            (((Blast \ Z₀).subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((Z₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U) ∨
          D'.DSeparated ((Y₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            (((Blast \ Z₀).subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((Z₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U) := by
        by_contra hboth
        push Not at hboth
        rcases hboth with ⟨hnot1, hnot2⟩
        rw [Digraph.dSeparated_iff] at hnot1 hnot2
        push Not at hnot1 hnot2
        rcases hnot1 with ⟨x, hxX, b₁, hb₁, p₁, hp₁⟩
        rcases hnot2 with ⟨y, hyY, b₂, hb₂, p₂, hp₂⟩
        have hC_sub : ∀ w : ↥U, w ∈ ((Z₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U) →
            w.1 ∈ (Z : Set I) := fun w hw ↦ by
          have hw' : w.1 ∈ Z.erase vLast := by simpa [Finset.mem_subtype, Z₀] using hw
          exact Finset.mem_of_mem_erase hw'
        have hC_inv : ∀ w : ↥U, w.1 ∈ (Z : Set I) →
            w ∈ ((Z₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U) := fun w hw ↦ by
          have hne : w.1 ≠ vLast := (Finset.mem_erase.mp w.2).1
          simpa [Finset.mem_subtype, Z₀] using Finset.mem_erase.mpr ⟨hne, hw⟩
        let lp₁ : D.toSimpleGraphInclusive.Walk x.1 b₁.1 := p₁.map (liftSkeletonHom hD'_adj)
        let lp₂ : D.toSimpleGraphInclusive.Walk b₂.1 y.1 := p₂.reverse.map (liftSkeletonHom hD'_adj)
        have hlp₁ : D.IsActiveWalk (Z : Set I) lp₁ :=
          liftWalk_isActive hD'_adj hC_sub hC_inv hp₁.1
        have hlp₂ : D.IsActiveWalk (Z : Set I) lp₂ :=
          liftWalk_isActive hD'_adj hC_sub hC_inv hp₂.1.reverse
        have hb₁_adj : D.Adj b₁.1 vLast := (hpa_last b₁.1).mpr
          (Finset.mem_sdiff.mp (by simpa [Finset.mem_subtype] using hb₁)).1
        have hb₂_adj : D.Adj b₂.1 vLast := (hpa_last b₂.1).mpr
          (Finset.mem_sdiff.mp (by simpa [Finset.mem_subtype] using hb₂)).1
        let e₁ : D.toSimpleGraphInclusive.Walk b₁.1 vLast :=
          .cons ⟨hD.isLoopless.ne_of_adj hb₁_adj, Or.inl hb₁_adj⟩ .nil
        let e₂ : D.toSimpleGraphInclusive.Walk vLast b₂.1 :=
          .cons ⟨(hD.isLoopless.ne_of_adj hb₂_adj).symm, Or.inr hb₂_adj⟩ .nil
        have hmid_v : D.IsActiveWalk (Z : Set I) (e₁.append e₂) := by
          refine ⟨hlp₁.2.1, hlp₂.1, fun k hk ↦ ?_⟩
          have hlen : (e₁.append e₂).length = 2 := rfl
          rw [hlen] at hk
          obtain rfl : k = 0 := by omega
          exact ⟨fun _ ↦ D.subset_ancestralClosure (Z : Set I) hvZ,
            fun hnc ↦ (hnc ⟨hb₁_adj, hb₂_adj⟩).elim⟩
        have hstep1 : D.IsActiveWalk (Z : Set I) (lp₁.append (e₁.append e₂)) := by
          refine isActiveWalk_append_of_active hlp₁ hmid_v fun _ _ ↦ ?_
          exact ⟨fun ⟨_, h2⟩ ↦ (hsink b₁.1 h2).elim, fun _ ↦ hlp₁.2.1⟩
        have hfull : D.IsActiveWalk (Z : Set I) ((lp₁.append (e₁.append e₂)).append lp₂) := by
          refine isActiveWalk_append_of_active hstep1 hlp₂ fun _ _ ↦ ?_
          have hlast_vert :
              (lp₁.append (e₁.append e₂)).getVert ((lp₁.append (e₁.append e₂)).length - 1) =
              vLast := by
            rw [SimpleGraph.Walk.length_append, show (e₁.append e₂).length = 2 by rfl]
            have hnot : ¬ lp₁.length + 2 - 1 < lp₁.length := by omega
            simp only [SimpleGraph.Walk.getVert_append, hnot, ↓reduceIte]
            have heq1 : lp₁.length + 2 - 1 - lp₁.length = 1 := by omega
            rw [heq1]
            rfl
          rw [hlast_vert]
          exact ⟨fun ⟨h1, _⟩ ↦ (hsink b₂.1 h1).elim, fun _ ↦ hlp₂.1⟩
        exact hD.dSeparated_iff_forall_not_isActiveWalk.mp hsep₀
          (by simpa [Finset.mem_subtype] using hxX)
          (by simpa [Finset.mem_subtype] using hyY) _ hfull
      have hcase2_wlog : ∀ (A₁ B₁ : Finset I),
          vLast ∉ A₁ → vLast ∉ B₁ → Disjoint A₁ Z →
          D'.DSeparated ((A₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((B₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((Z₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U) →
          D'.DSeparated ((A₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            (((Blast \ Z₀).subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((Z₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U) →
          condMutualInfo h A₁ B₁ (insert vLast Z₀) ≤ ciSetEval h S := by
        intro A₁ B₁ hvA₁ hvB₁ hA₁Z hsep_AB hsep_ABl
        let Bp : Finset I := Blast \ (Z₀ ∪ B₁)
        have hBp_sub : Bp ⊆ Blast \ Z₀ :=
          Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left
        have hvBp : vLast ∉ Bp := fun hv ↦ hvBlast (Finset.mem_sdiff.mp hv).1
        have hsep_ABp : D'.DSeparated ((A₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((Bp.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((Z₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U) :=
          hsep_ABl.mono_right (by
            intro x hx
            simpa [Finset.mem_subtype] using hBp_sub (by simpa [Finset.mem_subtype] using hx))
        have hsep_comp : D'.DSeparated ((A₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            (((B₁ ∪ Bp).subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((Z₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U) := by
          have hun : (((B₁ ∪ Bp).subtype (· ∈ U) : Finset ↥U) : Set ↥U) =
              ((B₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U) ∪
                ((Bp.subtype (· ∈ U) : Finset ↥U) : Set ↥U) := by
            ext x; simp [Finset.mem_subtype]
          rw [hun]
          exact hD'.isCompositionalGraphoid_dSeparated.composition hsep_AB hsep_ABp
        have hle_S' : condMutualInfo h A₁ (B₁ ∪ Bp) Z₀ ≤ ciSetEval h S' :=
          hIH_U A₁ (B₁ ∪ Bp) Z₀ hvA₁ (by simp [hvB₁, hvBp]) hvZ₀ hsep_comp
        have hA₁_sub_Rlast : A₁ ⊆ Rlast := by
          intro x hxA
          have hxU : x ∈ U := Finset.mem_erase.mpr ⟨fun heq ↦ hvA₁ (heq ▸ hxA), Finset.mem_univ x⟩
          rcases Finset.mem_union.mp (hRB_eq.symm ▸ hxU) with hxR | hxB
          · exact hxR
          · exfalso
            have hxZ₀ : x ∉ Z₀ := fun hx ↦
              Finset.disjoint_left.mp hA₁Z hxA (Finset.mem_of_mem_erase hx)
            have hxBlZ : (⟨x, hxU⟩ : ↥U) ∈ ((Blast \ Z₀).subtype (· ∈ U) : Finset ↥U) :=
              Finset.mem_subtype.mpr (Finset.mem_sdiff.mpr ⟨hxB, hxZ₀⟩)
            have hxA' : (⟨x, hxU⟩ : ↥U) ∈ (A₁.subtype (· ∈ U) : Finset ↥U) :=
              Finset.mem_subtype.mpr hxA
            have hxZ' : (⟨x, hxU⟩ : ↥U) ∉ ((Z₀.subtype (· ∈ U) : Finset ↥U) : Set ↥U) := by
              simpa [Finset.mem_subtype] using hxZ₀
            exact hsep_ABl hxA' hxBlZ .nil
              ⟨⟨hxZ', hxZ', fun _ hk ↦ by simp at hk⟩, SimpleGraph.Walk.IsPath.nil⟩
        have hBlast_sub_cond : Blast ⊆ Z₀ ∪ (B₁ ∪ Bp) := by
          intro x hxB
          by_cases hxZ₀ : x ∈ Z₀
          · exact Finset.mem_union_left _ hxZ₀
          · by_cases hxB₁ : x ∈ B₁
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ hxB₁)
            · exact Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxB, by simp [hxZ₀, hxB₁]⟩))
        have hcond_sub_vars : Z₀ ∪ (B₁ ∪ Bp) ⊆ σLast.vars := by
          intro x hx
          have hxne : x ≠ vLast := by
            rintro rfl
            simp [hvZ₀, hvB₁, hvBp] at hx
          have hxRB : x ∈ Rlast ∪ Blast :=
            hRB_eq.symm ▸ Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ _⟩
          rcases Finset.mem_union.mp hxRB with hxR | hxB
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxR)
          · exact Finset.mem_union_right _ hxB
        have hle_last : condMutualInfo h A₁ {vLast} (Z₀ ∪ (B₁ ∪ Bp)) ≤ σLast.eval h := by
          rw [condMutualInfo_comm]
          exact eval_le_of_subset (τ := ⟨{vLast}, A₁, Z₀ ∪ (B₁ ∪ Bp)⟩) (σ := σLast)
            Subset.rfl hA₁_sub_Rlast hBlast_sub_cond hcond_sub_vars hh
        have h1 : condMutualInfo h A₁ B₁ (insert vLast Z₀) ≤
            condMutualInfo h A₁ (B₁ ∪ Bp) (insert vLast Z₀) := by
          rw [condMutualInfo_union_right]
          linarith [condMutualInfo_nonneg hh A₁ Bp (B₁ ∪ insert vLast Z₀)]
        have h2 : condMutualInfo h A₁ (B₁ ∪ Bp) (insert vLast Z₀) ≤
            condMutualInfo h A₁ (B₁ ∪ Bp) Z₀ +
              condMutualInfo h A₁ {vLast} (Z₀ ∪ (B₁ ∪ Bp)) := by
          have hc1 := condMutualInfo_union_right h A₁ {vLast} (B₁ ∪ Bp) Z₀
          have hc2 := condMutualInfo_union_right h A₁ (B₁ ∪ Bp) {vLast} Z₀
          rw [Finset.union_comm {vLast} (B₁ ∪ Bp),
            show {vLast} ∪ Z₀ = insert vLast Z₀ by ext x; simp] at hc1
          rw [Finset.union_comm (B₁ ∪ Bp) Z₀] at hc2
          linarith [condMutualInfo_nonneg hh A₁ {vLast} Z₀]
        rw [hS_split]
        linarith
      rw [hZ_eq]
      rcases hsep_or with h1 | h2
      · exact hcase2_wlog X₀ Y₀ hvX₀ hvY₀ hdisj_XZ hsep_XY_Z₀ h1
      · rw [condMutualInfo_comm]
        exact hcase2_wlog Y₀ X₀ hvY₀ hvX₀ hdisj_YZ hsep_XY_Z₀.symm h2
    · -- vLast ∉ Z
      have hcase3_wlog : ∀ (A₁ B₁ : Finset I),
          vLast ∈ A₁ → vLast ∉ B₁ → Disjoint A₁ Z → Disjoint B₁ Z → Disjoint A₁ B₁ →
          D.DSeparated (A₁ : Set I) (B₁ : Set I) (Z : Set I) →
          condMutualInfo h A₁ B₁ Z ≤ ciSetEval h S := by
        intro A₁ B₁ hvA₁ hvB₁ hA₁Z hB₁Z hA₁B₁ hsepAB
        let W : Finset I := A₁.erase vLast
        have hvW : vLast ∉ W := Finset.notMem_erase vLast A₁
        have hA₁_eq : A₁ = insert vLast W := (Finset.insert_erase hvA₁).symm
        have hA₁_set : (A₁ : Set I) = ({vLast} : Set I) ∪ (W : Set I) := by
          ext x; simp [hA₁_eq]
        have hsep_W : D.DSeparated (W : Set I) (B₁ : Set I) (Z : Set I) :=
          hsepAB.mono_left (Finset.coe_subset.mpr (Finset.erase_subset vLast A₁))
        have hsep_v : D.DSeparated ({vLast} : Set I) (B₁ : Set I) ((Z ∪ W : Finset I) : Set I) := by
          rw [Finset.coe_union]
          have hwu := hD.isSemiGraphoid_dSeparated.weak_union
            (hD.isSemiGraphoid_dSeparated.symm (hA₁_set ▸ hsepAB))
          exact hD.isSemiGraphoid_dSeparated.symm hwu
        have hsep_W' : D'.DSeparated ((W.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((B₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((Z.subtype (· ∈ U) : Finset ↥U) : Set ↥U) :=
          hlift_sep W B₁ Z Z hvW hvB₁ (Finset.erase_eq_of_notMem hvZ).symm hsep_W
        have hB₁_sub_Rlast : B₁ ⊆ Rlast := by
          intro y hyB₁
          have hyU : y ∈ U := Finset.mem_erase.mpr ⟨fun heq ↦ hvB₁ (heq ▸ hyB₁), Finset.mem_univ y⟩
          rcases Finset.mem_union.mp (hRB_eq.symm ▸ hyU) with hyR | hyBl
          · exact hyR
          · exfalso
            have hadj : D.Adj y vLast := (hpa_last y).mpr hyBl
            have hvZW : vLast ∉ ((Z ∪ W : Finset I) : Set I) := by
              simp [hvZ, hvW]
            have hyZW : y ∉ ((Z ∪ W : Finset I) : Set I) := by
              simp only [Finset.mem_coe, Finset.mem_union, not_or]
              exact ⟨Finset.disjoint_left.mp hB₁Z hyB₁,
                fun hyW ↦ Finset.disjoint_right.mp hA₁B₁ hyB₁ (Finset.mem_of_mem_erase hyW)⟩
            have hwalk : D.IsActiveWalk ((Z ∪ W : Finset I) : Set I)
                (.cons (show D.toSimpleGraphInclusive.Adj vLast y from
                  ⟨(hD.isLoopless.ne_of_adj hadj).symm, Or.inr hadj⟩) .nil) :=
              isActiveWalk_cons_bwd hD hadj hvZW ⟨hyZW, hyZW, fun _ hk ↦ by simp at hk⟩
            exact hD.dSeparated_iff_forall_not_isActiveWalk.mp hsep_v
              (Set.mem_singleton vLast) hyB₁ _ hwalk
        let Bp : Finset I := Blast \ (Z ∪ W)
        have hvBp : vLast ∉ Bp := fun hv ↦ hvBlast (Finset.mem_sdiff.mp hv).1
        have hsep_Bp' : D'.DSeparated ((Bp.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((B₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            (((Z ∪ W).subtype (· ∈ U) : Finset ↥U) : Set ↥U) := by
          intro b hb y hy p hp
          have hb_sdiff : b.1 ∈ Blast \ (Z ∪ W) := by simpa [Finset.mem_subtype, Bp] using hb
          have hb_adj : D.Adj b.1 vLast := (hpa_last b.1).mpr (Finset.mem_sdiff.mp hb_sdiff).1
          have hC_sub : ∀ x : ↥U, x ∈ (((Z ∪ W).subtype (· ∈ U) : Finset ↥U) : Set ↥U) →
              x.1 ∈ ((Z ∪ W : Finset I) : Set I) := fun x hx ↦ by
            simpa [Finset.mem_subtype] using hx
          have hC_inv : ∀ x : ↥U, x.1 ∈ ((Z ∪ W : Finset I) : Set I) →
              x ∈ (((Z ∪ W).subtype (· ∈ U) : Finset ↥U) : Set ↥U) := fun x hx ↦ by
            simpa [Finset.mem_subtype] using hx
          let lp : D.toSimpleGraphInclusive.Walk b.1 y.1 := p.map (liftSkeletonHom hD'_adj)
          have hlp : D.IsActiveWalk ((Z ∪ W : Finset I) : Set I) lp :=
            liftWalk_isActive hD'_adj hC_sub hC_inv hp.1
          have hvZW : vLast ∉ ((Z ∪ W : Finset I) : Set I) := by simp [hvZ, hvW]
          exact hD.dSeparated_iff_forall_not_isActiveWalk.mp hsep_v
            (Set.mem_singleton vLast) (by simpa [Finset.mem_subtype] using hy) _
            (isActiveWalk_cons_bwd hD hb_adj hvZW hlp)
        have hsep_WBp' : D'.DSeparated (((W ∪ Bp).subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((B₁.subtype (· ∈ U) : Finset ↥U) : Set ↥U)
            ((Z.subtype (· ∈ U) : Finset ↥U) : Set ↥U) := by
          have hun1 : (((W ∪ Bp).subtype (· ∈ U) : Finset ↥U) : Set ↥U) =
              ((W.subtype (· ∈ U) : Finset ↥U) : Set ↥U) ∪
                ((Bp.subtype (· ∈ U) : Finset ↥U) : Set ↥U) := by
            ext x; simp [Finset.mem_subtype]
          have hun2 : (((Z ∪ W).subtype (· ∈ U) : Finset ↥U) : Set ↥U) =
              ((Z.subtype (· ∈ U) : Finset ↥U) : Set ↥U) ∪
                ((W.subtype (· ∈ U) : Finset ↥U) : Set ↥U) := by
            ext x; simp [Finset.mem_subtype]
          rw [hun1]
          rw [hun2] at hsep_Bp'
          exact hD'.isSemiGraphoid_dSeparated.symm
            (hD'.isSemiGraphoid_dSeparated.contraction' hsep_W'.symm hsep_Bp'.symm)
        have hle_S' : condMutualInfo h (W ∪ Bp) B₁ Z ≤ ciSetEval h S' :=
          hIH_U (W ∪ Bp) B₁ Z (by simp [hvW, hvBp]) hvB₁ hvZ hsep_WBp'
        have hBlast_sub : Blast ⊆ Z ∪ W ∪ Bp := by
          intro x hxB
          by_cases hxZW : x ∈ Z ∪ W
          · exact Finset.mem_union_left _ hxZW
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxB, hxZW⟩)
        have hcond_sub : Z ∪ W ∪ Bp ⊆ σLast.vars := by
          intro x hx
          have hxne : x ≠ vLast := by
            rintro rfl
            simp [hvZ, hvW, hvBp] at hx
          have hxRB : x ∈ Rlast ∪ Blast :=
            hRB_eq.symm ▸ Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ _⟩
          rcases Finset.mem_union.mp hxRB with hxR | hxB
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxR)
          · exact Finset.mem_union_right _ hxB
        have hle_last : condMutualInfo h {vLast} B₁ (Z ∪ W ∪ Bp) ≤ σLast.eval h :=
          eval_le_of_subset (τ := ⟨{vLast}, B₁, Z ∪ W ∪ Bp⟩) (σ := σLast)
            Subset.rfl hB₁_sub_Rlast hBlast_sub hcond_sub hh
        have hsplit1 : condMutualInfo h A₁ B₁ Z =
            condMutualInfo h W B₁ Z + condMutualInfo h {vLast} B₁ (Z ∪ W) := by
          rw [hA₁_eq, show insert vLast W = W ∪ {vLast} by ext x; simp,
            condMutualInfo_union_left, Finset.union_comm W Z]
        have hsplit2 : condMutualInfo h (W ∪ Bp) B₁ Z =
            condMutualInfo h W B₁ Z + condMutualInfo h Bp B₁ (Z ∪ W) := by
          rw [condMutualInfo_union_left, Finset.union_comm W Z]
        have hstep3 : condMutualInfo h {vLast} B₁ (Z ∪ W) ≤
            condMutualInfo h Bp B₁ (Z ∪ W) + condMutualInfo h {vLast} B₁ (Z ∪ W ∪ Bp) := by
          have hc1 := condMutualInfo_union_left h {vLast} Bp B₁ (Z ∪ W)
          have hc2 := condMutualInfo_union_left h Bp {vLast} B₁ (Z ∪ W)
          rw [Finset.union_comm {vLast} Bp] at hc1
          rw [Finset.union_comm Bp (Z ∪ W)] at hc2
          linarith [condMutualInfo_nonneg hh Bp B₁ ({vLast} ∪ (Z ∪ W))]
        rw [hS_split]
        linarith
      by_cases hvX₀ : vLast ∈ X₀
      · have hvY₀ : vLast ∉ Y₀ := Finset.disjoint_left.mp hdisj_XY hvX₀
        exact hcase3_wlog X₀ Y₀ hvX₀ hvY₀ hdisj_XZ hdisj_YZ hdisj_XY hsep₀
      · by_cases hvY₀ : vLast ∈ Y₀
        · rw [condMutualInfo_comm]
          exact hcase3_wlog Y₀ X₀ hvY₀ hvX₀ hdisj_YZ hdisj_XZ hdisj_XY.symm hsep₀.symm
        · -- Case 1: vLast ∉ X₀ ∪ Y₀ ∪ Z
          have hsep' := hlift_sep X₀ Y₀ Z Z hvX₀ hvY₀ (Finset.erase_eq_of_notMem hvZ).symm hsep₀
          have hle_S' := hIH_U X₀ Y₀ Z hvX₀ hvY₀ hvZ hsep'
          rw [hS_split]
          linarith [σLast.eval_nonneg hh]

/-- **Soundness of `d`-separation for `1`-approximate implication**: if `τ` is `d`-separated in
`recursiveDigraph e B`, then `recursiveSet e R B` `1`-approximately implies `τ` over
`gammaSet I`. -/
theorem dSeparated_imp_modelsApprox_one_recursiveSet {I : Type*} {n : ℕ} [DecidableEq I]
    {e : Fin n ≃ I} {R B : Fin n → Finset I} (hcov : ∀ i, R i ∪ B i = prefixFinset e i)
    {τ : CITriple I}
    (hsep : (recursiveDigraph e B).DSeparated (τ.lhs : Set I) (τ.rhs : Set I) (τ.cond : Set I)) :
    ModelsApprox (gammaSet I) 1 (recursiveSet e R B) τ :=
  ⟨zero_le_one, fun h hh ↦ by
    rw [one_mul]
    exact dSeparated_imp_modelsApprox_one_aux n e R B hcov τ hsep h hh⟩

end DSepSoundness

/-! ### 3. 3-Way Equivalence, `1`-Relaxation, and DAG `d`-Separation -/

section MainRecursiveTheorems

/-- **Completeness of `d`-separation for exact implication over `gammaSet`**: if
`gammaSet I ⊨_{EI} recursiveSet e R B ⇒ τ`, then `τ` is `d`-separated in `recursiveDigraph e B`. -/
theorem dSeparated_of_modelsEI_gammaSet_recursiveSet {I : Type*} {n : ℕ} [DecidableEq I]
    {e : Fin n ≃ I} {R B : Fin n → Finset I} (hcov : ∀ i, R i ∪ B i = prefixFinset e i)
    {τ : CITriple I} (hEI : ModelsEI (gammaSet I) (recursiveSet e R B) τ) :
    (recursiveDigraph e B).DSeparated (τ.lhs : Set I) (τ.rhs : Set I) (τ.cond : Set I) := by
  by_contra hnot
  have hB_sub : ∀ i, B i ⊆ prefixFinset e i := fun i ↦ hcov i ▸ Finset.subset_union_right
  have hD : (recursiveDigraph e B).IsAcyclic := isAcyclic_recursiveDigraph hB_sub
  have hord : ∀ ⦃u v : I⦄, (recursiveDigraph e B).Adj u v → e.symm u < e.symm v :=
    fun _ _ huv ↦ recursiveDigraph_symm_lt hB_sub huv
  have hpa : ∀ i u, (recursiveDigraph e B).Adj u (e i) ↔ u ∈ B i := by
    intro i u
    simp [recursiveDigraph_adj]
  obtain ⟨h, hh, hMarkov, hpos⟩ :=
    exists_polymatroid_witness_of_not_dSeparated hD hord hcov hpa hnot
  have hS0 : ciSetEval h (recursiveSet e R B) = 0 := by
    rw [ciSetEval_recursiveSet]
    exact Finset.sum_eq_zero fun i _ ↦ hMarkov i
  have hτ0 := hEI h hh hS0
  rw [CITriple.eval_def] at hτ0
  exact hpos.ne' hτ0

/-- **3-way equivalence (d-separation ↔ `1`-approximation)** for any recursive set
`recursiveSet e R B`. -/
theorem dSeparated_iff_modelsApprox_one_recursiveSet {I : Type*} {n : ℕ} [DecidableEq I]
    {e : Fin n ≃ I} {R B : Fin n → Finset I} (hcov : ∀ i, R i ∪ B i = prefixFinset e i)
    (τ : CITriple I) :
    (recursiveDigraph e B).DSeparated (τ.lhs : Set I) (τ.rhs : Set I) (τ.cond : Set I) ↔
      ModelsApprox (gammaSet I) 1 (recursiveSet e R B) τ :=
  ⟨dSeparated_imp_modelsApprox_one_recursiveSet hcov,
    fun hApp ↦ dSeparated_of_modelsEI_gammaSet_recursiveSet hcov
      (modelsApprox_imp_modelsEI (fun _ hh ↦ hh) hApp)⟩

/-- **3-way equivalence (d-separation ↔ exact implication over `gammaSet`)** for any recursive set
`recursiveSet e R B`. -/
theorem dSeparated_iff_modelsEI_gammaSet_recursiveSet {I : Type*} {n : ℕ} [DecidableEq I]
    {e : Fin n ≃ I} {R B : Fin n → Finset I} (hcov : ∀ i, R i ∪ B i = prefixFinset e i)
    (τ : CITriple I) :
    (recursiveDigraph e B).DSeparated (τ.lhs : Set I) (τ.rhs : Set I) (τ.cond : Set I) ↔
      ModelsEI (gammaSet I) (recursiveSet e R B) τ :=
  ⟨fun hsep ↦ modelsApprox_imp_modelsEI (fun _ hh ↦ hh)
      (dSeparated_imp_modelsApprox_one_recursiveSet hcov hsep),
    dSeparated_of_modelsEI_gammaSet_recursiveSet hcov⟩

/-- **Repaired recursive conditional-independence `1`-approximation theorem**:
for any recursive set `S` and any triple `τ`, exact implication over `gammaSet I` holds if and
only if `1`-approximate implication over `gammaSet I` holds. -/
theorem modelsEI_gammaSet_iff_modelsApprox_one_recursiveSet {I : Type*} [Fintype I]
    [DecidableEq I] {S : Finset (CITriple I)} (hS : IsRecursiveSet S) (τ : CITriple I) :
    ModelsEI (gammaSet I) S τ ↔ ModelsApprox (gammaSet I) 1 S τ := by
  rcases hS with ⟨e, R, B, hcov, rfl⟩
  rw [← dSeparated_iff_modelsEI_gammaSet_recursiveSet hcov τ,
    ← dSeparated_iff_modelsApprox_one_recursiveSet hcov τ]

/-- The class of recursive sets admits a `1`-relaxation in `gammaSet I`. -/
theorem admitsRelaxation_one_isRecursiveSet (I : Type*) [Fintype I] [DecidableEq I] :
    AdmitsRelaxation (fun (S : Finset (CITriple I)) (_ : CITriple I) ↦ IsRecursiveSet S)
      (gammaSet I) 1 :=
  ⟨zero_le_one, fun _ τ hS ↦ modelsEI_gammaSet_iff_modelsApprox_one_recursiveSet hS τ⟩

/-- **Positive-polymatroid equivalence for marginal consequents**: when `τ` is marginal
(`τ.isMarginal`), exact implication over `deltaSet I` from any recursive set `S` is equivalent to
`1`-approximate implication over `gammaSet I`. -/
theorem modelsEI_deltaSet_iff_modelsApprox_one_recursiveSet_of_isMarginal {I : Type*} [Fintype I]
    [DecidableEq I] {S : Finset (CITriple I)} (hS : IsRecursiveSet S) {τ : CITriple I}
    (hτ : τ.isMarginal) :
    ModelsEI (deltaSet I) S τ ↔ ModelsApprox (gammaSet I) 1 S τ := by
  refine ⟨fun hEI_delta ↦ ?_, fun hApp ↦
    modelsEI_antitone (deltaSet_subset_gammaSet I)
      (modelsApprox_imp_modelsEI (fun _ hh ↦ hh) hApp)⟩
  rcases hS with ⟨e, R, B, hcov, rfl⟩
  refine dSeparated_imp_modelsApprox_one_recursiveSet hcov ?_
  by_contra hnot
  have hB_sub : ∀ i, B i ⊆ prefixFinset e i := fun i ↦ hcov i ▸ Finset.subset_union_right
  have hord : ∀ ⦃u v : I⦄, (recursiveDigraph e B).Adj u v → e.symm u < e.symm v :=
    fun _ _ huv ↦ recursiveDigraph_symm_lt hB_sub huv
  have hpa : ∀ i u, (recursiveDigraph e B).Adj u (e i) ↔ u ∈ B i := fun i u ↦ by
    simp [recursiveDigraph_adj]
  have hτ_eq : τ.cond = ∅ := hτ
  have hnot_empty : ¬ (recursiveDigraph e B).DSeparated (τ.lhs : Set I) (τ.rhs : Set I)
      (∅ : Set I) := by
    rw [← Finset.coe_empty, ← hτ_eq]
    exact hnot
  obtain ⟨h, hh, hMarkov, hpos⟩ :=
    exists_positive_polymatroid_witness_of_not_dSeparated_empty hord hcov hpa hnot_empty
  have hS0 : ciSetEval h (recursiveSet e R B) = 0 := by
    rw [ciSetEval_recursiveSet]
    exact Finset.sum_eq_zero fun i _ ↦ hMarkov i
  have hτ0 := hEI_delta h hh hS0
  rw [CITriple.eval_def, hτ_eq] at hτ0
  exact hpos.ne' hτ0

private lemma recursiveDigraph_dagRecursiveBasis_eq {V : Type*} [Fintype V]
    {D : Digraph V} (σ : Fin (Fintype.card V) ≃ V) :
    let B : Fin (Fintype.card V) → Finset V := fun i ↦
      @Finset.filter V (fun w ↦ w ∈ D.inNeighborSet (σ i)) (Classical.decPred _) Finset.univ
    recursiveDigraph σ B = D := by
  intro B
  ext u v
  simp only [recursiveDigraph_adj, B, Finset.mem_filter, Finset.mem_univ, true_and,
    σ.apply_symm_apply, Digraph.mem_inNeighborSet_iff]

/-- **Soundness and completeness of `d`-separation for `1`-approximate implication in a DAG**:
for any acyclic digraph `D` and topological ordering `σ`, a triple `τ` is `d`-separated in `D` if
and only if `dagRecursiveBasis D σ` `1`-approximately implies `τ` over `gammaSet V`. -/
theorem dSeparated_iff_modelsApprox_one_dagRecursiveBasis {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) (τ : CITriple V) :
    D.DSeparated (τ.lhs : Set V) (τ.rhs : Set V) (τ.cond : Set V) ↔
      ModelsApprox (gammaSet V) 1 (dagRecursiveBasis D σ) τ := by
  let B : Fin (Fintype.card V) → Finset V := fun i ↦
    @Finset.filter V (fun w ↦ w ∈ D.inNeighborSet (σ i)) (Classical.decPred _) Finset.univ
  let R : Fin (Fintype.card V) → Finset V := fun i ↦ prefixFinset σ i \ B i
  have hcov : ∀ i, R i ∪ B i = prefixFinset σ i := by
    intro i
    rw [Finset.sdiff_union_self_eq_union, Finset.union_eq_left]
    intro w hw
    have hmem : w ∈ D.inNeighborSet (σ i) := by
      simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using hw
    rcases hσ.inNeighborSet_subset_prefix hD.isLoopless i hmem with ⟨j, hj, rfl⟩
    simp [hj]
  have hDeq : recursiveDigraph σ B = D := recursiveDigraph_dagRecursiveBasis_eq σ
  have hBasis : dagRecursiveBasis D σ = recursiveSet σ R B := dagRecursiveBasis_def D σ
  rw [hBasis, ← hDeq]
  exact dSeparated_iff_modelsApprox_one_recursiveSet hcov τ

/-- **Soundness and completeness of `d`-separation for exact implication over `gammaSet` in a DAG**:
for any acyclic digraph `D` and topological ordering `σ`, `τ` is `d`-separated in `D` iff
`gammaSet V ⊨_{EI} dagRecursiveBasis D σ ⇒ τ`. -/
theorem dSeparated_iff_modelsEI_gammaSet_dagRecursiveBasis {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) (τ : CITriple V) :
    D.DSeparated (τ.lhs : Set V) (τ.rhs : Set V) (τ.cond : Set V) ↔
      ModelsEI (gammaSet V) (dagRecursiveBasis D σ) τ := by
  rw [dSeparated_iff_modelsApprox_one_dagRecursiveBasis hD hσ τ,
    ← modelsEI_gammaSet_iff_modelsApprox_one_recursiveSet
      (isRecursiveSet_dagRecursiveBasis hD.isLoopless hσ) τ]

end MainRecursiveTheorems

/-! ### 4. Tightness of the `1`-Approximation Bound and Witnesses -/

section TightnessAndWitnesses

/-- The antecedent set `Σ = {({0}; {i} | {1, ..., i - 1}) : 1 ≤ i ≤ m + 1}` on `Fin (m + 2)`
realizing exact equality in the `1`-approximation bound. -/
def tightBoundAntecedents (m : ℕ) : Finset (CITriple (Fin (m + 2))) :=
  (Finset.univ.filter fun i : Fin (m + 2) ↦ 0 < i.val).image fun i ↦
    ⟨{0}, {i}, Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val < i.val⟩

/-- Definitional unfolding of `tightBoundAntecedents`. -/
lemma tightBoundAntecedents_def (m : ℕ) :
    tightBoundAntecedents m =
      (Finset.univ.filter fun i : Fin (m + 2) ↦ 0 < i.val).image fun i ↦
        ⟨{0}, {i}, Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val < i.val⟩ := rfl

/-- The recursive-set completion of `tightBoundAntecedents m` along `finCongr`, with
`({i}; {0} | {1, ..., i - 1})` for `i > 0` and `({0}; ∅ | ∅)` for `i = 0`. -/
def tightBoundRecursiveSet (m : ℕ) : Finset (CITriple (Fin (m + 2))) :=
  let e : Fin (Fintype.card (Fin (m + 2))) ≃ Fin (m + 2) := finCongr (Fintype.card_fin (m + 2))
  let R : Fin (Fintype.card (Fin (m + 2))) → Finset (Fin (m + 2)) :=
    fun i ↦ if 0 < (e i).val then {0} else ∅
  let B : Fin (Fintype.card (Fin (m + 2))) → Finset (Fin (m + 2)) :=
    fun i ↦ Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val < (e i).val
  recursiveSet e R B

/-- Definitional unfolding of `tightBoundRecursiveSet`. -/
lemma tightBoundRecursiveSet_def (m : ℕ) :
    tightBoundRecursiveSet m =
      let e : Fin (Fintype.card (Fin (m + 2))) ≃ Fin (m + 2) := finCongr (Fintype.card_fin (m + 2))
      let R : Fin (Fintype.card (Fin (m + 2))) → Finset (Fin (m + 2)) :=
        fun i ↦ if 0 < (e i).val then {0} else ∅
      let B : Fin (Fintype.card (Fin (m + 2))) → Finset (Fin (m + 2)) :=
        fun i ↦ Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val < (e i).val
      recursiveSet e R B := rfl

/-- The consequent triple `τ = ({0}; {1, ..., m + 1} | ∅)` paired with `tightBoundAntecedents m`. -/
def tightBoundConsequent (m : ℕ) : CITriple (Fin (m + 2)) :=
  ⟨{0}, Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val, ∅⟩

/-- Definitional unfolding of `tightBoundConsequent`. -/
lemma tightBoundConsequent_def (m : ℕ) :
    tightBoundConsequent m = ⟨{0}, Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val, ∅⟩ := rfl

/-- `tightBoundRecursiveSet m` is a genuine recursive set (`IsRecursiveSet`). -/
theorem isRecursiveSet_tightBoundRecursiveSet (m : ℕ) :
    IsRecursiveSet (tightBoundRecursiveSet m) := by
  let e : Fin (Fintype.card (Fin (m + 2))) ≃ Fin (m + 2) := finCongr (Fintype.card_fin (m + 2))
  let R : Fin (Fintype.card (Fin (m + 2))) → Finset (Fin (m + 2)) :=
    fun i ↦ if 0 < (e i).val then {0} else ∅
  let B : Fin (Fintype.card (Fin (m + 2))) → Finset (Fin (m + 2)) :=
    fun i ↦ Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val < (e i).val
  refine ⟨e, R, B, fun i ↦ ?_, rfl⟩
  ext x
  simp only [R, B, Finset.mem_union, mem_prefixFinset_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  have hlt_iff : e.symm x < i ↔ x.val < (e i).val := by
    rw [← Fin.val_fin_lt]
    rfl
  rw [hlt_iff]
  by_cases hi : 0 < (e i).val
  · simp only [hi, ↓reduceIte, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
    omega
  · simp only [hi, ↓reduceIte, Finset.notMem_empty, false_or]
    omega

/-- **Tightness chain-rule identity**: for every real set function
`h : Finset (Fin (m + 2)) → ℝ`, `(tightBoundConsequent m).eval h` equals
`ciSetEval h (tightBoundAntecedents m)`. -/
theorem tightBound_eval_eq (m : ℕ) (h : Finset (Fin (m + 2)) → ℝ) :
    (tightBoundConsequent m).eval h = ciSetEval h (tightBoundAntecedents m) := by
  let f : Fin (m + 2) → CITriple (Fin (m + 2)) := fun i ↦
    ⟨{0}, {i}, Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val < i.val⟩
  have hfinj : Function.Injective f := fun i j hij ↦
    Finset.singleton_injective (congrArg CITriple.rhs hij)
  rw [ciSetEval_def, tightBoundAntecedents_def, Finset.sum_image (fun _ _ _ _ heq ↦ hfinj heq)]
  have hrec : ∀ k : ℕ, k ≤ m + 1 →
      condMutualInfo h {0} (Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val ≤ k)
          ∅ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) ↦ 0 < i.val ∧ i.val ≤ k), (f i).eval h := by
    intro k
    induction k with
    | zero =>
      intro _
      have h1 : (Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val ≤ 0) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [h1, condMutualInfo_empty_right, Finset.sum_empty]
    | succ k ih =>
      intro hk
      let ik : Fin (m + 2) := ⟨k + 1, by omega⟩
      have hfilt_eq : (Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val ≤ k + 1) =
          (Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val ≤ k) ∪ {ik} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, Fin.ext_iff, ik]
        omega
      have hnot : ik ∉ Finset.univ.filter (fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val ≤ k) := by
        simp [ik]
      have hsum_eq :
          ∑ i ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val ≤ k + 1),
            (f i).eval h =
          (∑ i ∈ Finset.univ.filter (fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val ≤ k), (f i).eval h) +
            (f ik).eval h := by
        rw [hfilt_eq, show (Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val ≤ k) ∪
            {ik} = insert ik (Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val ≤ k) by
              ext x; simp [or_comm], Finset.sum_insert hnot, add_comm]
      have hcond_eq : (Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val < ik.val) =
          Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val ≤ k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ik]; omega
      rw [hsum_eq, hfilt_eq, condMutualInfo_union_right, Finset.union_empty, ih (by omega)]
      simp only [f, CITriple.eval_mk, hcond_eq]
  have hall1 : (Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val ≤ m + 1) =
      Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [tightBoundConsequent_def, CITriple.eval_mk, ← hall1]
  exact hrec (m + 1) le_rfl

/-- `tightBoundRecursiveSet m` has the same total conditional mutual information as
`tightBoundAntecedents m`, hence equals `(tightBoundConsequent m).eval h` for every `h`. -/
theorem tightBound_recursiveSet_eval_eq (m : ℕ) (h : Finset (Fin (m + 2)) → ℝ) :
    (tightBoundConsequent m).eval h = ciSetEval h (tightBoundRecursiveSet m) := by
  rw [tightBound_eval_eq m h, tightBoundRecursiveSet_def, ciSetEval_recursiveSet]
  let e : Fin (Fintype.card (Fin (m + 2))) ≃ Fin (m + 2) := finCongr (Fintype.card_fin (m + 2))
  let f : Fin (m + 2) → CITriple (Fin (m + 2)) := fun i ↦
    ⟨{0}, {i}, Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val < i.val⟩
  have hfinj : Function.Injective f := fun i j hij ↦
    Finset.singleton_injective (congrArg CITriple.rhs hij)
  rw [ciSetEval_def, tightBoundAntecedents_def, Finset.sum_image (fun _ _ _ _ heq ↦ hfinj heq)]
  rw [← Equiv.sum_comp e.symm]
  let g : Fin (m + 2) → ℝ := fun i ↦
    (recursiveTriple e (fun k ↦ if 0 < (e k).val then {0} else ∅)
      (fun k ↦ Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val ∧ j.val < (e k).val)
      (e.symm i)).eval h
  have hsplit : ∑ i : Fin (m + 2), g i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) ↦ 0 < i.val), (f i).eval h := by
    have huniv : (Finset.univ : Finset (Fin (m + 2))) =
        insert 0 (Finset.univ.filter fun i : Fin (m + 2) ↦ 0 < i.val) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, Fin.val_zero, true_iff]; omega
    have h0not : (0 : Fin (m + 2)) ∉ Finset.univ.filter (fun i : Fin (m + 2) ↦ 0 < i.val) := by
      simp
    have hsum_ins : ∑ i : Fin (m + 2), g i =
        g 0 + ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 2) ↦ 0 < i.val), g i := by
      conv_lhs => rw [huniv]
      exact Finset.sum_insert h0not
    have h0term : g 0 = 0 := by
      simp [g, recursiveTriple_def]
    rw [hsum_ins, h0term, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hipos : 0 < i.val := (Finset.mem_filter.mp hi).2
    simp only [g, recursiveTriple_def, e.apply_symm_apply, hipos, ↓reduceIte, CITriple.eval_mk, f]
    exact condMutualInfo_comm h {i} {0} _
  exact hsplit.symm

/-- **Entropic positive witness for tightness**: for every `m : ℕ`, there exists
a discrete probability measure `P` on `Fin (m + 2) → Bool` (all coordinates equal to one uniform
random bit) whose entropy `h = subsetEntropyReal P` belongs to `gammaSet (Fin (m + 2))` and
achieves
`(tightBoundConsequent m).eval h = ciSetEval h (tightBoundRecursiveSet m) = Real.log 2 > 0`. -/
theorem exists_tightBound_pos_entropic_witness (m : ℕ) :
    ∃ (P : Measure (Fin (m + 2) → Bool)), IsProbabilityMeasure P ∧
      let h := subsetEntropyReal P
      h ∈ gammaSet (Fin (m + 2)) ∧
      (tightBoundConsequent m).eval h = ciSetEval h (tightBoundAntecedents m) ∧
      (tightBoundConsequent m).eval h = ciSetEval h (tightBoundRecursiveSet m) ∧
      0 < (tightBoundConsequent m).eval h := by
  let diag : Bool → (Fin (m + 2) → Bool) := fun b _ ↦ b
  let pmf : PMF (Fin (m + 2) → Bool) := (PMF.uniformFintype Bool).map diag
  let P : Measure (Fin (m + 2) → Bool) := pmf.toMeasure
  have hP : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure pmf
  have hmeas_diag : Measurable diag := by fun_prop
  have hval : ∀ S : Finset (Fin (m + 2)),
      subsetEntropyReal P S = if S.Nonempty then Real.log 2 else 0 := by
    intro S
    by_cases hSne : S.Nonempty
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hSne).elim), subsetEntropyReal_eq_shannonEntropyReal]
      have hmap : P.map S.restrict =
          ((PMF.uniformFintype Bool).map (S.restrict ∘ diag)).toMeasure := by
        dsimp only [P, pmf]
        rw [← PMF.toMeasure_map _ _ hmeas_diag, Measure.map_map (by fun_prop) hmeas_diag,
          PMF.toMeasure_map _ _ (by fun_prop)]
      have hinj : Function.Injective (S.restrict ∘ diag) := by
        rcases hSne with ⟨i₀, hi₀⟩
        intro b₁ b₂ heq
        exact congrFun heq ⟨i₀, hi₀⟩
      rw [hmap, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective _ hinj]
      have hunif := (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
      simpa using hunif
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
      rw [ite_eq_right_iff.mpr (fun h ↦ (hSne h).elim), hSe, subsetEntropyReal_empty]
  refine ⟨P, hP, isPolymatroidRank_subsetEntropyReal P,
    tightBound_eval_eq m (subsetEntropyReal P),
    tightBound_recursiveSet_eval_eq m (subsetEntropyReal P), ?_⟩
  rw [tightBoundConsequent_def, CITriple.eval_mk, condMutualInfo_def]
  simp only [Finset.union_empty]
  rw [hval, hval, hval, hval]
  have hne0 : ({0} : Finset (Fin (m + 2))).Nonempty := Finset.singleton_nonempty 0
  have hne1 : (Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val).Nonempty :=
    ⟨⟨1, by omega⟩, by simp⟩
  have hne01 : ({0} ∪ Finset.univ.filter fun j : Fin (m + 2) ↦ 0 < j.val).Nonempty :=
    hne0.mono Finset.subset_union_left
  have hne_emp : ¬ (∅ : Finset (Fin (m + 2))).Nonempty := by simp
  simp only [hne0, hne1, hne01, hne_emp, ↓reduceIte]
  linarith [Real.log_pos one_lt_two]

/-- Intended-domain witness on `Digraph.colliderDigraph` (`0 → 2 ← 1`): along the canonical
topological ordering `finCongr`, `dagRecursiveBasis` is a recursive set, `({0}; {1} | ∅)` is
`d`-separated and `1`-approximately implied over `gammaSet (Fin 3)`, and `({0}; {1} | {2})` is
neither `d`-separated nor implied over `gammaSet (Fin 3)`. -/
theorem colliderDigraph_dagRecursiveBasis_witness :
    let σ₀ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := finCongr (Fintype.card_fin 3)
    let S := dagRecursiveBasis Digraph.colliderDigraph σ₀
    IsRecursiveSet S ∧
      ModelsApprox (gammaSet (Fin 3)) 1 S ⟨{0}, {1}, ∅⟩ ∧
      ¬ ModelsEI (gammaSet (Fin 3)) S ⟨{0}, {1}, {2}⟩ := by
  intro σ₀ S
  have hσ : Digraph.colliderDigraph.IsTopologicalOrdering σ₀ := by
    rw [Digraph.isAcyclic_colliderDigraph.isTopologicalOrdering_iff_adj_imp_lt]
    rintro u v ⟨rfl | rfl, rfl⟩ <;> decide
  have hRec : IsRecursiveSet S :=
    isRecursiveSet_dagRecursiveBasis Digraph.isAcyclic_colliderDigraph.isLoopless hσ
  have hApp : ModelsApprox (gammaSet (Fin 3)) 1 S ⟨{0}, {1}, ∅⟩ := by
    rw [← dSeparated_iff_modelsApprox_one_dagRecursiveBasis Digraph.isAcyclic_colliderDigraph hσ]
    simpa using Digraph.dSeparated_colliderDigraph_empty
  have hNot : ¬ ModelsEI (gammaSet (Fin 3)) S ⟨{0}, {1}, {2}⟩ := by
    rw [← dSeparated_iff_modelsEI_gammaSet_dagRecursiveBasis Digraph.isAcyclic_colliderDigraph hσ]
    simpa using Digraph.not_dSeparated_colliderDigraph_singleton
  exact ⟨hRec, hApp, hNot⟩

end TightnessAndWitnesses

end Papers.arxiv_2105_14463

end
