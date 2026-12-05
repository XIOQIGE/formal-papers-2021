module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Martínez-Pérez, José M. Rodríguez,
   "Upper and lower bounds for topological indices on unicyclic graphs", arXiv:2103.07705,
   https://arxiv.org/abs/2103.07705. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.Density
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Analysis.Convex.StrictMajorization

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases

/-!
# Topological Indices, Sorted Degree Sequences, and Extremal Unicyclic Graphs

Foundational definitions and structural lemmas (under standard Lean axioms) for the formalization
of *Upper and lower bounds for topological indices on unicyclic graphs* (`arXiv:2103.07705v1`):

1. **Vertex-degree topological indices and bridges**: `addVertexIndex` ($I_f$), `mulVertexIndex`
   ($II_f$), `inverseDegree` ($ID$), and `narumiKatayama` ($NK$), together with isomorphism
   invariance, logarithmic bridges, and exact bridges to `SimpleGraph.firstZagrebIndex` ($M_1$),
   `SimpleGraph.forgottenIndex` ($F$), `SimpleGraph.genZerothOrderRandicIndex` ($M_1^\alpha$),
   `SimpleGraph.variableSumExdegIndex` ($SEI_a$), and `SimpleGraph.mulSecondZagrebIndex` ($NK^*$).
2. **Sorted degree sequences and `S_{2n}`**: `sortedDegSeq`, `sortedDegSeqNat`, antitonicity,
   equivariance under vertex reindexing and graph isomorphism, sum/product evaluation formulas,
   and the unicyclic degree-sequence class `IsInS2n` ($S_{2n}$).
3. **Unicyclic graph structure**: vertex lower bound ($n \ge 3$), positive minimum degree,
   degree sum $2n$, membership of sorted unicyclic degree sequences in $S_{2n}$, at least three
   vertices of degree $\ge 2$, max-degree bounds, and the $n = 3$ reduction to $C_3$.

## Main declarations

* `Papers.arxiv_2103_07705.addVertexIndex`, `Papers.arxiv_2103_07705.mulVertexIndex`,
  `Papers.arxiv_2103_07705.inverseDegree`, `Papers.arxiv_2103_07705.narumiKatayama`
* `Papers.arxiv_2103_07705.genZerothOrderRandicIndex_zero`,
  `Papers.arxiv_2103_07705.genZerothOrderRandicIndex_one`,
  `Papers.arxiv_2103_07705.firstZagrebIndex_eq_genZerothOrderRandicIndex`,
  `Papers.arxiv_2103_07705.forgottenIndex_eq_genZerothOrderRandicIndex`,
  `Papers.arxiv_2103_07705.variableSumExdegIndex_eq_edgeDegreeSum`,
  `Papers.arxiv_2103_07705.variableSumExdegIndex_eq_addVertexIndex`,
  `Papers.arxiv_2103_07705.mulSecondZagrebIndex_real_eq_mulVertexIndex`
* `Papers.arxiv_2103_07705.sortedDegSeqNat`, `Papers.arxiv_2103_07705.sortedDegSeq`,
  `Papers.arxiv_2103_07705.IsInS2n`, `Papers.arxiv_2103_07705.IsUnicyclic.sortedDegSeq_mem_S2n`,
  `Papers.arxiv_2103_07705.IsUnicyclic.iso_cycleGraph_of_card_eq_three`

## Source correspondence

* Section 1 & Section 3 definitions (`M_1^\alpha`, `M_1`, `F`, `ID`, `SEI_a`, `NK`, `NK^*`,
  `I_f`, `II_f`): Section 1 of this module.
* Section 3 degree-sequence set $S_{2n}$ and ``: Section 2 and
  `IsUnicyclic.sortedDegSeq_mem_S2n` in Section 3.
* `` ($n = 3$ reduction to $C_3$): `IsUnicyclic.iso_cycleGraph_of_card_eq_three`,
  `IsUnicyclic.addVertexIndex_of_card_eq_three`, `IsUnicyclic.mulVertexIndex_of_card_eq_three`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2103_07705

/-! ### 1. Topological Index Definitions and Bridges -/

section TopologicalIndices

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The general additive vertex-degree topological index
`I_f(G) = ∑ u ∈ V(G), f (d_u)`. -/
def addVertexIndex (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → ℝ) : ℝ :=
  G.vertexDegreeFunctionIndex (fun d ↦ f (d : ℝ))

/-- Definitional unfolding of `addVertexIndex`. -/
theorem addVertexIndex_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → ℝ) :
    addVertexIndex G f = G.vertexDegreeFunctionIndex (fun d ↦ f (d : ℝ)) := rfl

/-- Sum evaluation formula for `addVertexIndex`. -/
theorem addVertexIndex_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → ℝ) :
    addVertexIndex G f = ∑ u : V, f (G.degree u : ℝ) := rfl

/-- Additivity of `addVertexIndex` in the weight function. -/
theorem addVertexIndex_add (G : SimpleGraph V) [DecidableRel G.Adj] (f g : ℝ → ℝ) :
    addVertexIndex G (fun t ↦ f t + g t) = addVertexIndex G f + addVertexIndex G g :=
  G.vertexDegreeFunctionIndex_add _ _

/-- Scalar homogeneity of `addVertexIndex`. -/
theorem addVertexIndex_smul (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) (f : ℝ → ℝ) :
    addVertexIndex G (fun t ↦ c * f t) = c * addVertexIndex G f :=
  G.vertexDegreeFunctionIndex_smul c _

/-- Graph isomorphisms preserve `addVertexIndex`. -/
theorem Iso.addVertexIndex_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (f : ℝ → ℝ) :
    addVertexIndex G₁ f = addVertexIndex G₂ f :=
  e.vertexDegreeFunctionIndex_eq _

/-- The general multiplicative vertex-degree topological index
`II_f(G) = ∏ u ∈ V(G), f (d_u)`. -/
def mulVertexIndex (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → ℝ) : ℝ :=
  ∏ u : V, f (G.degree u : ℝ)

/-- Definitional unfolding of `mulVertexIndex`. -/
theorem mulVertexIndex_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → ℝ) :
    mulVertexIndex G f = ∏ u : V, f (G.degree u : ℝ) := rfl

/-- Graph isomorphisms preserve `mulVertexIndex`. -/
theorem Iso.mulVertexIndex_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) (f : ℝ → ℝ) :
    mulVertexIndex G₁ f = mulVertexIndex G₂ f := by
  rw [mulVertexIndex_def, mulVertexIndex_def]
  refine Fintype.prod_equiv e.toEquiv _ _ fun v ↦ ?_
  change f (G₁.degree v : ℝ) = f (G₂.degree (e v) : ℝ)
  rw [e.degree_eq]

/-- Positivity of `mulVertexIndex` when `f (d_u) > 0` for every vertex `u`. -/
theorem mulVertexIndex_pos {G : SimpleGraph V} [DecidableRel G.Adj] {f : ℝ → ℝ}
    (hf : ∀ u : V, 0 < f (G.degree u : ℝ)) : 0 < mulVertexIndex G f :=
  Finset.prod_pos fun u _ ↦ hf u

/-- Logarithmic bridge `log (II_f(G)) = I_{log ∘ f}(G)` when `f (d_u) > 0` for all `u`. -/
theorem log_mulVertexIndex {G : SimpleGraph V} [DecidableRel G.Adj] {f : ℝ → ℝ}
    (hf : ∀ u : V, 0 < f (G.degree u : ℝ)) :
    Real.log (mulVertexIndex G f) = addVertexIndex G (Real.log ∘ f) := by
  rw [mulVertexIndex_def, Real.log_prod fun u _ ↦ (hf u).ne', addVertexIndex_eq_sum]
  simp only [Function.comp_apply]

/-- The **inverse degree index** `ID(G) = ∑ u ∈ V(G), d_u⁻¹` (defined as `M_1^{-1}(G)`). -/
noncomputable def inverseDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.genZerothOrderRandicIndex (-1)

/-- Definitional bridge from `inverseDegree` to `SimpleGraph.genZerothOrderRandicIndex (-1)`. -/
theorem inverseDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    inverseDegree G = G.genZerothOrderRandicIndex (-1) := rfl

/-- Sum evaluation formula for `inverseDegree`. -/
theorem inverseDegree_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    inverseDegree G = ∑ u : V, (G.degree u : ℝ)⁻¹ := by
  rw [inverseDegree_def, SimpleGraph.genZerothOrderRandicIndex_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact Real.rpow_neg_one (G.degree u : ℝ)

/-- Power-sum evaluation formula `ID(G) = ∑ u ∈ V(G), d_u ^ (-1 : ℝ)`. -/
theorem inverseDegree_eq_sum_rpow (G : SimpleGraph V) [DecidableRel G.Adj] :
    inverseDegree G = ∑ u : V, (G.degree u : ℝ) ^ (-1 : ℝ) := rfl

/-- Bridge from `inverseDegree` to `addVertexIndex`. -/
theorem inverseDegree_eq_addVertexIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    inverseDegree G = addVertexIndex G (fun t ↦ t ^ (-1 : ℝ)) := rfl

/-- Graph isomorphisms preserve `inverseDegree`. -/
theorem Iso.inverseDegree_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    inverseDegree G₁ = inverseDegree G₂ :=
  e.genZerothOrderRandicIndex_eq (-1)

/-- The **Narumi–Katayama index** `NK(G) = ∏ u ∈ V(G), d_u`. -/
def narumiKatayama (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∏ u : V, (G.degree u : ℝ)

/-- Definitional unfolding of `narumiKatayama`. -/
theorem narumiKatayama_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    narumiKatayama G = ∏ u : V, (G.degree u : ℝ) := rfl

/-- Bridge from `narumiKatayama` to `mulVertexIndex`. -/
theorem narumiKatayama_eq_mulVertexIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    narumiKatayama G = mulVertexIndex G id := rfl

/-- Bridge from `narumiKatayama` to `SimpleGraph.genMulFirstZagrebIndex 1`. -/
theorem narumiKatayama_eq_genMulFirstZagrebIndex_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    narumiKatayama G = G.genMulFirstZagrebIndex 1 := by
  rw [narumiKatayama_def, SimpleGraph.genMulFirstZagrebIndex_def]
  simp only [Real.rpow_one]

/-- Graph isomorphisms preserve `narumiKatayama`. -/
theorem Iso.narumiKatayama_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    narumiKatayama G₁ = narumiKatayama G₂ :=
  Iso.mulVertexIndex_eq e id

/-- Bridge from `SimpleGraph.genZerothOrderRandicIndex` to `addVertexIndex`. -/
theorem genZerothOrderRandicIndex_eq_addVertexIndex (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) :
    G.genZerothOrderRandicIndex α = addVertexIndex G (fun t ↦ t ^ α) := rfl

/-- Bridge from `SimpleGraph.firstZagrebIndex` to `SimpleGraph.genZerothOrderRandicIndex 2`. -/
theorem firstZagrebIndex_eq_genZerothOrderRandicIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.firstZagrebIndex = G.genZerothOrderRandicIndex 2 := by
  rw [G.firstZagrebIndex_eq_sum_degree_sq, G.genZerothOrderRandicIndex_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Bridge from `SimpleGraph.firstZagrebIndex` to `addVertexIndex`. -/
theorem firstZagrebIndex_eq_addVertexIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.firstZagrebIndex = addVertexIndex G (fun t ↦ t ^ 2) := by
  rw [G.firstZagrebIndex_eq_sum_degree_sq, addVertexIndex_eq_sum]

/-- Combined bridge from `SimpleGraph.firstZagrebIndex` to `genZerothOrderRandicIndex 2` and
`addVertexIndex`. -/
theorem firstZagrebIndex_real_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.firstZagrebIndex = G.genZerothOrderRandicIndex 2 ∧
      G.firstZagrebIndex = addVertexIndex G (fun t ↦ t ^ 2) :=
  ⟨firstZagrebIndex_eq_genZerothOrderRandicIndex G, firstZagrebIndex_eq_addVertexIndex G⟩

/-- Bridge from `SimpleGraph.forgottenIndex` to `SimpleGraph.genZerothOrderRandicIndex 3`. -/
theorem forgottenIndex_eq_genZerothOrderRandicIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.forgottenIndex = G.genZerothOrderRandicIndex 3 := by
  rw [G.forgottenIndex_eq_sum_degree_cube, G.genZerothOrderRandicIndex_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Bridge from `SimpleGraph.forgottenIndex` to `addVertexIndex`. -/
theorem forgottenIndex_eq_addVertexIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.forgottenIndex = addVertexIndex G (fun t ↦ t ^ 3) := by
  rw [G.forgottenIndex_eq_sum_degree_cube, addVertexIndex_eq_sum]

/-- Combined bridge from `SimpleGraph.forgottenIndex` to `genZerothOrderRandicIndex 3` and
`addVertexIndex`. -/
theorem forgottenIndex_real_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.forgottenIndex = G.genZerothOrderRandicIndex 3 ∧
      G.forgottenIndex = addVertexIndex G (fun t ↦ t ^ 3) :=
  ⟨forgottenIndex_eq_genZerothOrderRandicIndex G, forgottenIndex_eq_addVertexIndex G⟩

/-- At exponent `0`, `M_1^0(G)` equals the number of vertices `|V(G)|`. -/
theorem genZerothOrderRandicIndex_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.genZerothOrderRandicIndex 0 = (Fintype.card V : ℝ) := by
  rw [G.genZerothOrderRandicIndex_eq_sum]
  simp

/-- At exponent `1`, `M_1^1(G)` equals `2 |E(G)|` by the handshaking lemma. -/
theorem genZerothOrderRandicIndex_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.genZerothOrderRandicIndex 1 = 2 * (G.edgeFinset.card : ℝ) := by
  rw [G.genZerothOrderRandicIndex_eq_sum]
  simp only [Real.rpow_one]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Edge-sum representation `SEI_a(G) = ∑_{uv ∈ E(G)} (a^{d_u} + a^{d_v})`. -/
theorem variableSumExdegIndex_eq_edgeDegreeSum (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    G.variableSumExdegIndex a =
      G.edgeDegreeSum (fun x y ↦ a ^ x + a ^ y) (fun _ _ ↦ add_comm _ _) := by
  rw [G.edgeDegreeSum_add_eq_sum_degree_mul (fun d ↦ a ^ d),
    SimpleGraph.variableSumExdegIndex_def, SimpleGraph.vertexDegreeFunctionIndex_def]

/-- Bridge from `SimpleGraph.variableSumExdegIndex` to `addVertexIndex`. -/
theorem variableSumExdegIndex_eq_addVertexIndex (G : SimpleGraph V) [DecidableRel G.Adj] (a : ℝ) :
    G.variableSumExdegIndex a = addVertexIndex G (fun t ↦ t * a ^ t) := by
  rw [SimpleGraph.variableSumExdegIndex_def, SimpleGraph.vertexDegreeFunctionIndex_def,
    addVertexIndex_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Real.rpow_natCast]

/-- Bridge from `SimpleGraph.mulSecondZagrebIndex` to `mulVertexIndex`. -/
theorem mulSecondZagrebIndex_real_eq_mulVertexIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.mulSecondZagrebIndex = mulVertexIndex G (fun t ↦ t ^ t) := by
  rw [G.mulSecondZagrebIndex_eq_prod_degree_pow_degree, mulVertexIndex_def]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  rw [Real.rpow_natCast]

end TopologicalIndices

/-! ### 2. Sorted Degree Sequence and `S_{2n}` -/

section DegreeSequence

variable {V W : Type*} [Fintype V] [Fintype W]

private lemma decSort_comp_finCast {n m : ℕ} (h : n = m) (x : Fin m → ℝ) :
    TauCeti.decSort (x ∘ Fin.cast h) = TauCeti.decSort x ∘ Fin.cast h := by
  subst h
  rfl

/-- The `ℕ`-valued nonincreasing degree sequence of a finite simple graph `G`. -/
noncomputable def sortedDegSeqNat (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℕ :=
  TauCeti.decSort (fun i : Fin (Fintype.card V) ↦ G.degree ((Fintype.equivFin V).symm i))

/-- Definitional unfolding of `sortedDegSeqNat`. -/
theorem sortedDegSeqNat_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    sortedDegSeqNat G =
      TauCeti.decSort (fun i : Fin (Fintype.card V) ↦ G.degree ((Fintype.equivFin V).symm i)) :=
  rfl

/-- The real-valued nonincreasing degree sequence `x_G` of a finite simple graph `G`. -/
noncomputable def sortedDegSeq (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  TauCeti.decSort (fun i : Fin (Fintype.card V) ↦ (G.degree ((Fintype.equivFin V).symm i) : ℝ))

/-- Definitional unfolding of `sortedDegSeq`. -/
theorem sortedDegSeq_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    sortedDegSeq G =
      TauCeti.decSort
        (fun i : Fin (Fintype.card V) ↦ (G.degree ((Fintype.equivFin V).symm i) : ℝ)) :=
  rfl

/-- `sortedDegSeq` is the `ℕ → ℝ` cast of `sortedDegSeqNat`. -/
theorem sortedDegSeq_eq_natCast (G : SimpleGraph V) [DecidableRel G.Adj] :
    sortedDegSeq G = fun i ↦ (sortedDegSeqNat G i : ℝ) := by
  rw [sortedDegSeq_def, sortedDegSeqNat_def]
  exact TauCeti.decSort_comp_monotone (fun _ _ h ↦ Nat.cast_le.mpr h) _

/-- `sortedDegSeqNat G` is nonincreasing (`Antitone`). -/
theorem sortedDegSeqNat_antitone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (sortedDegSeqNat G) :=
  TauCeti.decSort_antitone _

/-- `sortedDegSeq G` is nonincreasing (`Antitone`). -/
theorem sortedDegSeq_antitone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (sortedDegSeq G) :=
  TauCeti.decSort_antitone _

private lemma congr_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (h : u = v) : G.degree u = G.degree v := by
  subst h; rfl

/-- Invariance of `sortedDegSeq` under choice of enumeration `e : V ≃ Fin (Fintype.card V)`. -/
theorem sortedDegSeq_eq_decSort_of_equiv (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin (Fintype.card V)) :
    TauCeti.decSort (fun i ↦ (G.degree (e.symm i) : ℝ)) = sortedDegSeq G := by
  let σ : Equiv.Perm (Fin (Fintype.card V)) := e.symm.trans (Fintype.equivFin V)
  have hfun : (fun i : Fin (Fintype.card V) ↦ (G.degree (e.symm i) : ℝ)) =
      (fun j : Fin (Fintype.card V) ↦ (G.degree ((Fintype.equivFin V).symm j) : ℝ)) ∘ σ := by
    ext i
    dsimp only [σ, Function.comp_apply, Equiv.trans_apply]
    exact congrArg Nat.cast (congr_degree G (Equiv.symm_apply_apply _ _).symm)
  rw [hfun, TauCeti.decSort_comp_perm, sortedDegSeq_def]

/-- Invariance of `sortedDegSeqNat` under choice of enumeration `e : V ≃ Fin (Fintype.card V)`. -/
theorem sortedDegSeqNat_eq_decSort_of_equiv (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : V ≃ Fin (Fintype.card V)) :
    TauCeti.decSort (fun i ↦ G.degree (e.symm i)) = sortedDegSeqNat G := by
  let σ : Equiv.Perm (Fin (Fintype.card V)) := e.symm.trans (Fintype.equivFin V)
  have hfun : (fun i : Fin (Fintype.card V) ↦ G.degree (e.symm i)) =
      (fun j : Fin (Fintype.card V) ↦ G.degree ((Fintype.equivFin V).symm j)) ∘ σ := by
    ext i
    dsimp only [σ, Function.comp_apply, Equiv.trans_apply]
    exact congr_degree G (Equiv.symm_apply_apply _ _).symm
  rw [hfun, TauCeti.decSort_comp_perm, sortedDegSeqNat_def]

/-- Graph isomorphisms preserve `sortedDegSeq` up to `Fin.cast`. -/
theorem Iso.sortedDegSeq_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    sortedDegSeq G₁ = sortedDegSeq G₂ ∘ Fin.cast (Fintype.card_congr e.toEquiv) := by
  let eV : V ≃ Fin (Fintype.card V) :=
    e.toEquiv.trans ((Fintype.equivFin W).trans (finCongr (Fintype.card_congr e.toEquiv)).symm)
  rw [← sortedDegSeq_eq_decSort_of_equiv G₁ eV]
  have hfun : (fun i : Fin (Fintype.card V) ↦ (G₁.degree (eV.symm i) : ℝ)) =
      (fun j : Fin (Fintype.card W) ↦ (G₂.degree ((Fintype.equivFin W).symm j) : ℝ)) ∘
        Fin.cast (Fintype.card_congr e.toEquiv) := by
    ext i
    dsimp only [Function.comp_apply]
    exact congrArg Nat.cast ((e.degree_eq (eV.symm i)).symm.trans
      (congr_degree G₂ (e.apply_symm_apply _)))
  rw [hfun, decSort_comp_finCast, sortedDegSeq_def]

/-- Graph isomorphisms on the same vertex type preserve `sortedDegSeq`. -/
theorem Iso.sortedDegSeq_eq_same {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    sortedDegSeq G₁ = sortedDegSeq G₂ := by
  simpa using Iso.sortedDegSeq_eq e

/-- Pointwise isomorphism invariance of `sortedDegSeq` at matching indices. -/
theorem Iso.sortedDegSeq_apply {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂)
    {i : Fin (Fintype.card V)} {j : Fin (Fintype.card W)} (hij : i.val = j.val) :
    sortedDegSeq G₁ i = sortedDegSeq G₂ j := by
  rw [Iso.sortedDegSeq_eq e, Function.comp_apply]
  congr 1
  exact Fin.ext hij

/-- Evaluating `addVertexIndex G f` via `sortedDegSeq G`. -/
theorem addVertexIndex_eq_sum_sortedDegSeq (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → ℝ) :
    addVertexIndex G f = ∑ i : Fin (Fintype.card V), f (sortedDegSeq G i) := by
  let x : Fin (Fintype.card V) → ℝ := fun i ↦ (G.degree ((Fintype.equivFin V).symm i) : ℝ)
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
  have hperm : (∑ i : Fin (Fintype.card V), f (sortedDegSeq G i)) =
      ∑ i : Fin (Fintype.card V), f (x i) := by
    rw [sortedDegSeq_def]
    change (∑ i, f (TauCeti.decSort x i)) = ∑ i, f (x i)
    rw [hσ]
    exact Equiv.sum_comp σ (f ∘ x)
  rw [hperm, addVertexIndex_eq_sum]
  exact (Fintype.sum_equiv (Fintype.equivFin V).symm _ _ fun _ ↦ rfl).symm

/-- Evaluating `mulVertexIndex G f` via `sortedDegSeq G`. -/
theorem mulVertexIndex_eq_prod_sortedDegSeq (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℝ → ℝ) :
    mulVertexIndex G f = ∏ i : Fin (Fintype.card V), f (sortedDegSeq G i) := by
  let x : Fin (Fintype.card V) → ℝ := fun i ↦ (G.degree ((Fintype.equivFin V).symm i) : ℝ)
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
  have hperm : (∏ i : Fin (Fintype.card V), f (sortedDegSeq G i)) =
      ∏ i : Fin (Fintype.card V), f (x i) := by
    rw [sortedDegSeq_def]
    change (∏ i, f (TauCeti.decSort x i)) = ∏ i, f (x i)
    rw [hσ]
    exact Equiv.prod_comp σ (f ∘ x)
  rw [hperm, mulVertexIndex_def]
  exact (Fintype.prod_equiv (Fintype.equivFin V).symm _ _ fun _ ↦ rfl).symm

/-- The first coordinate of `sortedDegSeqNat G` equals `G.maxDegree` on nonempty graphs. -/
theorem sortedDegSeqNat_zero_eq_maxDegree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    sortedDegSeqNat G ⟨0, Fintype.card_pos⟩ = G.maxDegree := by
  let x : Fin (Fintype.card V) → ℕ := fun i ↦ G.degree ((Fintype.equivFin V).symm i)
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
  have hle : sortedDegSeqNat G ⟨0, Fintype.card_pos⟩ ≤ G.maxDegree := by
    rw [sortedDegSeqNat_def]
    change TauCeti.decSort x ⟨0, Fintype.card_pos⟩ ≤ G.maxDegree
    rw [hσ]
    exact G.degree_le_maxDegree _
  have hge : G.maxDegree ≤ sortedDegSeqNat G ⟨0, Fintype.card_pos⟩ := by
    obtain ⟨v, _, hv⟩ :=
      Finset.univ.exists_max_image (fun w ↦ G.degree w) ⟨Classical.arbitrary V, Finset.mem_univ _⟩
    have hvmax : G.maxDegree = G.degree v := by
      refine le_antisymm ?_ (G.degree_le_maxDegree v)
      exact G.maxDegree_le_of_forall_degree_le _ fun w ↦ hv w (Finset.mem_univ w)
    rw [hvmax]
    have h0 : x (Fintype.equivFin V v) ≤ TauCeti.decSort x ⟨0, Fintype.card_pos⟩ :=
      TauCeti.le_decSort_zero x Fintype.card_pos (Fintype.equivFin V v)
    have hxv : x (Fintype.equivFin V v) = G.degree v :=
      congr_degree G (Equiv.symm_apply_apply (Fintype.equivFin V) v)
    rwa [hxv] at h0
  exact le_antisymm hle hge

/-- The first coordinate of `sortedDegSeq G` equals `(G.maxDegree : ℝ)` on nonempty graphs. -/
theorem sortedDegSeq_zero_eq_maxDegree [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    sortedDegSeq G ⟨0, Fintype.card_pos⟩ = (G.maxDegree : ℝ) := by
  rw [sortedDegSeq_eq_natCast]
  dsimp only
  rw [sortedDegSeqNat_zero_eq_maxDegree]

/-- The class `S_{2n}` of nonincreasing positive integer `n`-tuples summing to `2n`, with
`3 ≤ n`. -/
def IsInS2n {n : ℕ} (x : Fin n → ℕ) : Prop :=
  3 ≤ n ∧ Antitone x ∧ (∀ i, 1 ≤ x i) ∧ ∑ i, x i = 2 * n

/-- Definitional unfolding of `IsInS2n`. -/
theorem isInS2n_def {n : ℕ} (x : Fin n → ℕ) :
    IsInS2n x ↔ 3 ≤ n ∧ Antitone x ∧ (∀ i, 1 ≤ x i) ∧ ∑ i, x i = 2 * n := Iff.rfl

/-- Equivalence characterization of `IsInS2n`. -/
@[simp, grind =]
theorem isInS2n_iff {n : ℕ} {x : Fin n → ℕ} :
    IsInS2n x ↔ 3 ≤ n ∧ Antitone x ∧ (∀ i, 1 ≤ x i) ∧ ∑ i, x i = 2 * n := Iff.rfl

end DegreeSequence

/-! ### 3. Unicyclic Graph Structure -/

section UnicyclicStructure

variable {V : Type*} [Fintype V]

/-- Every finite simple graph has maximum degree at most `n - 1`. -/
theorem maxDegree_le_card_sub_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree ≤ Fintype.card V - 1 :=
  G.maxDegree_le_of_forall_degree_le _ fun v ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every unicyclic graph has at least `3` vertices. -/
theorem IsUnicyclic.three_le_card (hG : G.IsUnicyclic) : 3 ≤ Fintype.card V :=
  SimpleGraph.three_le_card_of_not_isAcyclic hG.not_isAcyclic

/-- Every vertex of a unicyclic graph has degree at least `1`. -/
theorem IsUnicyclic.one_le_degree (hG : G.IsUnicyclic) (v : V) : 1 ≤ G.degree v := by
  have : Nontrivial V :=
    Fintype.one_lt_card_iff_nontrivial.mp (by have := IsUnicyclic.three_le_card hG; omega)
  exact hG.1.one_le_degree_of_nontrivial v

/-- The sum of vertex degrees of a unicyclic graph on `n` vertices equals `2n`. -/
theorem IsUnicyclic.sum_degree_eq (hG : G.IsUnicyclic) :
    ∑ v : V, G.degree v = 2 * Fintype.card V := by
  rw [G.sum_degrees_eq_twice_card_edges, hG.2]

/-- The `ℕ`-valued sorted degree sequence of a unicyclic graph belongs to `S_{2n}`. -/
theorem IsUnicyclic.sortedDegSeq_mem_S2n (hG : G.IsUnicyclic) :
    IsInS2n (sortedDegSeqNat G) := by
  let x : Fin (Fintype.card V) → ℕ := fun i ↦ G.degree ((Fintype.equivFin V).symm i)
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
  refine ⟨IsUnicyclic.three_le_card hG, sortedDegSeqNat_antitone G, fun i ↦ ?_, ?_⟩
  · rw [sortedDegSeqNat_def]
    change 1 ≤ TauCeti.decSort x i
    rw [hσ]
    exact IsUnicyclic.one_le_degree hG _
  · rw [sortedDegSeqNat_def]
    change ∑ i, TauCeti.decSort x i = 2 * Fintype.card V
    rw [TauCeti.sum_decSort]
    exact (Fintype.sum_equiv (Fintype.equivFin V).symm _ _ fun _ ↦ rfl).trans
      (IsUnicyclic.sum_degree_eq hG)

/-- Every coordinate of `sortedDegSeq G` for a unicyclic graph `G` is a positive integer. -/
theorem IsUnicyclic.exists_nat_sortedDegSeq (hG : G.IsUnicyclic) (i : Fin (Fintype.card V)) :
    ∃ k : ℕ, 1 ≤ k ∧ sortedDegSeq G i = (k : ℝ) :=
  ⟨sortedDegSeqNat G i, (IsUnicyclic.sortedDegSeq_mem_S2n hG).2.2.1 i,
    congrFun (sortedDegSeq_eq_natCast G) i⟩

/-- Every coordinate of `sortedDegSeq G` for a unicyclic graph `G` is at least `1`. -/
theorem IsUnicyclic.one_le_sortedDegSeq (hG : G.IsUnicyclic) (i : Fin (Fintype.card V)) :
    1 ≤ sortedDegSeq G i := by
  obtain ⟨k, hk, h⟩ := IsUnicyclic.exists_nat_sortedDegSeq hG i
  rw [h]
  exact_mod_cast hk

/-- The sum of coordinates of `sortedDegSeq G` for a unicyclic graph `G` equals `2n`. -/
theorem IsUnicyclic.sum_sortedDegSeq_eq (hG : G.IsUnicyclic) :
    ∑ i : Fin (Fintype.card V), sortedDegSeq G i = 2 * (Fintype.card V : ℝ) := by
  simp_rw [sortedDegSeq_eq_natCast]
  exact_mod_cast (IsUnicyclic.sortedDegSeq_mem_S2n hG).2.2.2

/-- Every unicyclic graph has at least `3` vertices of degree at least `2`. -/
theorem IsUnicyclic.three_le_card_two_le_degree (hG : G.IsUnicyclic) :
    3 ≤ (Finset.univ.filter fun v : V ↦ 2 ≤ G.degree v).card := by
  classical
  have hCyc := hG.not_isAcyclic
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle] at hCyc
  push Not at hCyc
  obtain ⟨v, c, hc⟩ := hCyc
  have h3 := hc.three_le_length
  have hsub : c.support.tail.toFinset ⊆ Finset.univ.filter fun u : V ↦ 2 ≤ G.degree u := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
    exact SimpleGraph.two_le_degree_of_mem_cycle_support hc
      (List.mem_of_mem_tail (List.mem_toFinset.mp hu))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
    SimpleGraph.Walk.length_support, add_tsub_cancel_right] at hcard
  omega

/-- The first three coordinates of `sortedDegSeqNat G` of a unicyclic graph are at least `2`. -/
theorem IsUnicyclic.two_le_sortedDegSeqNat_of_lt_three (hG : G.IsUnicyclic)
    (i : Fin (Fintype.card V)) (hi : i.val < 3) : 2 ≤ sortedDegSeqNat G i := by
  classical
  let x : Fin (Fintype.card V) → ℕ := fun j ↦ G.degree ((Fintype.equivFin V).symm j)
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
  have hcount :
      3 ≤ (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ 2 ≤ sortedDegSeqNat G j).card := by
    have hbij :
        (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ 2 ≤ sortedDegSeqNat G j).card =
          (Finset.univ.filter fun u : V ↦ 2 ≤ G.degree u).card := by
      refine Finset.card_bij (fun j _ ↦ (Fintype.equivFin V).symm (σ j))
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) ?_ ?_
      · have hj' := (Finset.mem_filter.mp hj).2
        rw [sortedDegSeqNat_def] at hj'
        change 2 ≤ TauCeti.decSort x j at hj'
        rwa [hσ] at hj'
      · intro j₁ _ j₂ _ heq
        exact σ.injective ((Fintype.equivFin V).symm.injective heq)
      · intro u hu
        refine ⟨σ.symm (Fintype.equivFin V u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [sortedDegSeqNat_def]
          change 2 ≤ TauCeti.decSort x (σ.symm (Fintype.equivFin V u))
          rw [hσ]
          dsimp only [x, Function.comp_apply]
          rw [Equiv.apply_symm_apply]
          rw [congr_degree G (Equiv.symm_apply_apply (Fintype.equivFin V) u)]
          exact (Finset.mem_filter.mp hu).2
        · simp
    rw [hbij]
    exact IsUnicyclic.three_le_card_two_le_degree hG
  by_contra hlt
  have hsub : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ 2 ≤ sortedDegSeqNat G j).card ≤
      (Finset.range i.val).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h)
    refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
    have hj2 : 2 ≤ sortedDegSeqNat G j := (Finset.mem_filter.mp hj).2
    by_contra hge
    have hij : i ≤ j := Fin.le_def.mpr (by omega)
    have hanti := sortedDegSeqNat_antitone G hij
    omega
  rw [Finset.card_range] at hsub
  omega

/-- The first three coordinates of `sortedDegSeq G` of a unicyclic graph are at least `2`. -/
theorem IsUnicyclic.two_le_sortedDegSeq_of_lt_three (hG : G.IsUnicyclic)
    (i : Fin (Fintype.card V)) (hi : i.val < 3) : 2 ≤ sortedDegSeq G i := by
  rw [sortedDegSeq_eq_natCast]
  dsimp only
  exact_mod_cast IsUnicyclic.two_le_sortedDegSeqNat_of_lt_three hG i hi

/-- Every unicyclic graph has maximum degree at least `2`. -/
theorem IsUnicyclic.two_le_maxDegree (hG : G.IsUnicyclic) : 2 ≤ G.maxDegree := by
  have hpos : 0 < (Finset.univ.filter fun v : V ↦ 2 ≤ G.degree v).card := by
    have := IsUnicyclic.three_le_card_two_le_degree hG
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact (Finset.mem_filter.mp hv).2.trans (G.degree_le_maxDegree v)

/-- Every unicyclic graph has maximum degree strictly less than `Fintype.card V`. -/
theorem IsUnicyclic.maxDegree_lt_card (hG : G.IsUnicyclic) :
    G.maxDegree < Fintype.card V := by
  have h3 := IsUnicyclic.three_le_card hG
  have hle := maxDegree_le_card_sub_one G
  omega

/-- Every unicyclic graph satisfies `2 ≤ G.maxDegree ≤ Fintype.card V - 1`. -/
theorem IsUnicyclic.two_le_maxDegree_and_le_card_sub_one (hG : G.IsUnicyclic) :
    2 ≤ G.maxDegree ∧ G.maxDegree ≤ Fintype.card V - 1 :=
  ⟨IsUnicyclic.two_le_maxDegree hG, maxDegree_le_card_sub_one G⟩

/-- A unicyclic graph on `3` vertices is isomorphic to `SimpleGraph.cycleGraph 3`. -/
theorem IsUnicyclic.iso_cycleGraph_of_card_eq_three (hG : G.IsUnicyclic)
    (h3 : Fintype.card V = 3) : Nonempty (G ≃g SimpleGraph.cycleGraph 3) := by
  classical
  have hdeg : ∀ v : V, 2 ≤ G.degree v := by
    intro v
    by_contra hlt
    have hsub : (Finset.univ.filter fun u : V ↦ 2 ≤ G.degree u) ⊆ Finset.univ.erase v := by
      intro u hu
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩
      rintro rfl
      exact hlt (Finset.mem_filter.mp hu).2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, h3] at hc
    have h3' := IsUnicyclic.three_le_card_two_le_degree hG
    omega
  have hedges : G.edgeSet.ncard ≤ Fintype.card V := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hG.2]
  have hiso :=
    (SimpleGraph.nonempty_iso_cycleGraph_of_connected_of_two_le_degree_of_ncard_edgeSet_le
      hG.1 hdeg hedges).2
  rwa [h3] at hiso

/-- For any unicyclic graph `G` on `3` vertices, `I_f(G) = 3 f(2)`. -/
theorem IsUnicyclic.addVertexIndex_of_card_eq_three (hG : G.IsUnicyclic)
    (h3 : Fintype.card V = 3) (f : ℝ → ℝ) : addVertexIndex G f = 3 * f 2 := by
  obtain ⟨e⟩ := IsUnicyclic.iso_cycleGraph_of_card_eq_three hG h3
  rw [Iso.addVertexIndex_eq e f, addVertexIndex_eq_sum]
  have hdeg : ∀ v : Fin 3, (SimpleGraph.cycleGraph 3).degree v = 2 := fun v ↦
    SimpleGraph.cycleGraph_degree_three_le
  simp [hdeg]

/-- For any unicyclic graph `G` on `3` vertices, `II_f(G) = f(2)^3`. -/
theorem IsUnicyclic.mulVertexIndex_of_card_eq_three (hG : G.IsUnicyclic)
    (h3 : Fintype.card V = 3) (f : ℝ → ℝ) : mulVertexIndex G f = f 2 ^ 3 := by
  obtain ⟨e⟩ := IsUnicyclic.iso_cycleGraph_of_card_eq_three hG h3
  rw [Iso.mulVertexIndex_eq e f, mulVertexIndex_def]
  have hdeg : ∀ v : Fin 3, (SimpleGraph.cycleGraph 3).degree v = 2 := fun v ↦
    SimpleGraph.cycleGraph_degree_three_le
  simp [hdeg]

end UnicyclicStructure

end Papers.arxiv_2103_07705
