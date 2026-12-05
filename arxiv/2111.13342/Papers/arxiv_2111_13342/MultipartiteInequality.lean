module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, "On Connected Components with
   Many Edges", arXiv:2111.13342, https://arxiv.org/abs/2111.13342, DOI:
   https://doi.org/10.1137/22m1471365. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Weighted Cauchy–Schwarz and the Multipartite Component-Edge Inequality

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of Section 2 (the weighted
Cauchy–Schwarz inequality, the complete multipartite component-edge inequality, its sharpness
construction, and the `1 / k ^ 2` complete-graph Ramsey component corollary) of Sammy Luo's paper
*On connected components with many edges* (`main.tex`).

## Main declarations

- **Weighted Cauchy–Schwarz inequality and signed sharpness**:
  - `weighted_cauchy_schwarz_finset`: weighted Cauchy–Schwarz inequality for nonnegative
    real weights over an arbitrary `Finset ι`.
  - `weighted_cauchy_schwarz`: specialization of `weighted_cauchy_schwarz_finset` to
    `Fin r`.
  - `weighted_cauchy_schwarz_counterexample_signed`: explicit `Fin 3 → ℝ` signed witness
    (`![1, -2, 0]`, `![1, 1, -1]`) showing nonnegativity is necessary for `r ≥ 3`.
- **Multipartite edge-cut and connected-component inequalities**:
  - `instFintypeConnectedComponentEdgeSet`,
    `card_edgeFinset_toSimpleGraph_eq_ncard`,
    `card_edgeFinset_congr_fintype`: finite edge-set instance and cardinality
    compatibility for induced connected-component graphs on finite vertex types.
  - `card_interedges_sq_ge_of_isCompleteMultipartite`: for a complete multipartite
    graph `G` and vertex finsets `S, T`, `e(S, T) ^ 2 ≥ 4 * e(S) * e(T)`.
  - `exists_connectedComponent_edgeFinset_card_mul_ge`: exact `ℕ` multiplicative form
    of the main component-edge inequality, `(#H.edgeFinset) ^ 2 ≤ #c.toSimpleGraph.edgeFinset *
    #G.edgeFinset`.
  - `exists_connectedComponent_edgeFinset_card_ge_div`: real division form guarded by
    `G ≠ ⊥`.
  - `exists_connectedComponent_edgeFinset_completeMultipartiteGraph`: explicit
    `r ≥ 2` `completeMultipartiteGraph W` specialization.
  - `exists_connectedComponent_edgeFinset_delta`: `δ`-fraction restatement.
- **Tightness construction, Ramsey corollary, and sharpness witnesses**:
  - `completeEquipartiteKSplitGraph` (with `_def`, `_adj`, `DecidableRel`),
    `completeEquipartiteGraph_kSplit_equality`: `k`-component balanced subgraph of
    `completeEquipartiteGraph r (k * t)` achieving exact equality on every component.
  - `exists_monochromatic_component_mul_card_sq_ge`,
    `exists_monochromatic_component_edgeFinset_ge_div_sq`: `1 / k ^ 2` monochromatic
    component edge lower bound in any `K`-edge-coloring of `⊤`.
  - `maxCompEdges`, `maxMonoCompEdges` (with `_def`,
    `le_maxCompEdges_iff`, `maxCompEdges_le_iff`, `le_maxMonoCompEdges_iff`,
    `maxMonoCompEdges_le_iff`, `maxMonoCompEdges_eq_iff`, `div_sq_le_maxMonoCompEdges`): exact
    formalization of $M(n, k)$ and its extremal characterization.
  - `not_card_interedges_sq_ge_of_not_isCompleteMultipartite`,
    `not_exists_connectedComponent_edgeFinset_of_not_isCompleteMultipartite`: explicit
    connected `pathGraph 4` witnesses showing `IsCompleteMultipartite` is sharp.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.13342`, Section 2, lines
108–251):
- Lines 117–118 ($M(n, k)$ definition): `maxCompEdges`,
  `maxMonoCompEdges`, `le_maxMonoCompEdges_iff_exists`.
- `` (lines 181–202): `weighted_cauchy_schwarz_finset`,
  `weighted_cauchy_schwarz`, `weighted_cauchy_schwarz_counterexample_signed`.
- `` (lines 209–226):
  `card_interedges_sq_ge_of_isCompleteMultipartite`,
  `not_card_interedges_sq_ge_of_not_isCompleteMultipartite`.
- `` (lines 108–143):
  `exists_connectedComponent_edgeFinset_card_mul_ge`,
  `exists_connectedComponent_edgeFinset_card_ge_div`,
  `exists_connectedComponent_edgeFinset_completeMultipartiteGraph`,
  `not_exists_connectedComponent_edgeFinset_of_not_isCompleteMultipartite`.
- Lines 144–149 (`δ`-fraction restatement and `k`-split tightness construction):
  `exists_connectedComponent_edgeFinset_delta`,
  `completeEquipartiteKSplitGraph`,
  `completeEquipartiteGraph_kSplit_equality`.
- `` (lines 151–157):
  `exists_monochromatic_component_mul_card_sq_ge`,
  `exists_monochromatic_component_edgeFinset_ge_div_sq`,
  `div_sq_le_maxMonoCompEdges`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_13342

open Finset SimpleGraph

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    simp only [sum_cons]
    have hax : 0 ≤ a x := ha x (mem_cons_self x s)
    have hs : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi ↦ ha i (mem_cons_of_mem hi)
    have ih' := ih fun i hi ↦ ha i (mem_cons_of_mem hi)
    have hprod : 0 ≤ 2 * a x * ∑ i ∈ s, a i := by positivity
    linarith [add_sq (a x) (∑ i ∈ s, a i)]

/-- Weighted Cauchy–Schwarz inequality for nonnegative real sequences indexed by a `Finset`:
`((∑ a_i)^2 - ∑ a_i^2) * ((∑ b_i)^2 - ∑ b_i^2) ≤ ((∑ a_i) * (∑ b_i) - ∑ a_i b_i)^2`. -/
theorem weighted_cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) * ((∑ i ∈ s, b i) ^ 2 - ∑ i ∈ s, b i ^ 2) ≤
      ((∑ i ∈ s, a i) * (∑ i ∈ s, b i) - ∑ i ∈ s, a i * b i) ^ 2 := by
  let A : ℝ := ∑ i ∈ s, a i
  let B : ℝ := ∑ i ∈ s, b i
  let A₂ : ℝ := ∑ i ∈ s, a i ^ 2
  let B₂ : ℝ := ∑ i ∈ s, b i ^ 2
  let C : ℝ := ∑ i ∈ s, a i * b i
  have hA : 0 ≤ A := sum_nonneg ha
  have hB : 0 ≤ B := sum_nonneg hb
  have hA₂_nonneg : 0 ≤ A₂ := sum_nonneg fun i _ ↦ sq_nonneg (a i)
  have hB₂_nonneg : 0 ≤ B₂ := sum_nonneg fun i _ ↦ sq_nonneg (b i)
  have hA₂ : A₂ ≤ A ^ 2 := sum_sq_le_sq_sum_of_nonneg s ha
  have hB₂ : B₂ ≤ B ^ 2 := sum_sq_le_sq_sum_of_nonneg s hb
  have hCS : C ^ 2 ≤ A₂ * B₂ := sum_mul_sq_le_sq_mul_sq s a b
  let u : ℝ := Real.sqrt (A₂ * B₂)
  have hu_sq : u ^ 2 = A₂ * B₂ := Real.sq_sqrt (mul_nonneg hA₂_nonneg hB₂_nonneg)
  have hC_le_u : C ≤ u := Real.le_sqrt_of_sq_le hCS
  have hu_le_AB : u ≤ A * B := by
    rw [← Real.sqrt_mul_self (mul_nonneg hA hB)]
    refine Real.sqrt_le_sqrt ?_
    calc A₂ * B₂ ≤ A ^ 2 * B ^ 2 := mul_le_mul hA₂ hB₂ hB₂_nonneg (sq_nonneg A)
      _ = (A * B) * (A * B) := by ring
  have hAB_sub_sq : (A * B - u) ^ 2 ≤ (A * B - C) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hu_le_AB) (sub_le_sub_left hC_le_u (A * B)) 2
  have h_amgm : 2 * (A * B * u) ≤ A ^ 2 * B₂ + B ^ 2 * A₂ :=
    two_mul_le_add_of_sq_le_mul (mul_nonneg (sq_nonneg A) hB₂_nonneg)
      (mul_nonneg (sq_nonneg B) hA₂_nonneg) (le_of_eq (by
        rw [mul_pow, mul_pow, hu_sq]
        ring))
  have hexp : (A ^ 2 - A₂) * (B ^ 2 - B₂) ≤ (A * B - u) ^ 2 := by
    have h1 : (A ^ 2 - A₂) * (B ^ 2 - B₂) =
        A ^ 2 * B ^ 2 - (A ^ 2 * B₂ + B ^ 2 * A₂) + A₂ * B₂ := by ring
    have h2 : (A * B - u) ^ 2 = A ^ 2 * B ^ 2 - 2 * (A * B * u) + A₂ * B₂ := by
      rw [sub_sq, hu_sq]
      ring
    linarith
  exact hexp.trans hAB_sub_sq

/-- Weighted Cauchy–Schwarz inequality for nonnegative `Fin r`-indexed real sequences. -/
theorem weighted_cauchy_schwarz {r : ℕ} (a b : Fin r → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ((∑ i, a i) ^ 2 - ∑ i, a i ^ 2) * ((∑ i, b i) ^ 2 - ∑ i, b i ^ 2) ≤
      ((∑ i, a i) * (∑ i, b i) - ∑ i, a i * b i) ^ 2 :=
  weighted_cauchy_schwarz_finset Finset.univ a b (fun i _ ↦ ha i) (fun i _ ↦ hb i)

/-- Explicit `Fin 3 → ℝ` witness showing that nonnegativity is essential in the weighted
Cauchy–Schwarz inequality for `r ≥ 3`: for `a = ![1, -2, 0]` and `b = ![1, 1, -1]`, the LHS is
`0 < 8`. -/
theorem weighted_cauchy_schwarz_counterexample_signed :
    let a : Fin 3 → ℝ := ![1, -2, 0]
    let b : Fin 3 → ℝ := ![1, 1, -1]
    ((∑ i, a i) * (∑ i, b i) - ∑ i, a i * b i) ^ 2 <
      ((∑ i, a i) ^ 2 - ∑ i, a i ^ 2) * ((∑ i, b i) ^ 2 - ∑ i, b i ^ 2) := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

variable {V : Type*}

/-- Every connected component of a simple graph on a finite vertex type has a finite edge set. -/
noncomputable scoped instance instFintypeConnectedComponentEdgeSet [Finite V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) : Fintype c.toSimpleGraph.edgeSet :=
  Fintype.ofFinite _

/-- The cardinality of the edge finset of a connected component's induced graph equals the `ncard`
of its edge set, independently of the `Fintype` instance chosen. -/
theorem card_edgeFinset_toSimpleGraph_eq_ncard {G : SimpleGraph V}
    (c : G.ConnectedComponent) [Fintype c.toSimpleGraph.edgeSet] :
    #c.toSimpleGraph.edgeFinset = c.toSimpleGraph.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard]

/-- The cardinality of `G.edgeFinset` is invariant under changing the `Fintype G.edgeSet`
instance. -/
theorem card_edgeFinset_congr_fintype (G : SimpleGraph V) (h₁ h₂ : Fintype G.edgeSet) :
    #(@edgeFinset _ G h₁) = #(@edgeFinset _ G h₂) := by
  simp only [edgeFinset_card]
  exact @Fintype.card_congr _ _ h₁ h₂ (Equiv.refl _)

private lemma two_mul_card_edgeFinset_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    2 * #(G.induce (S : Set V)).edgeFinset = #(G.interedges S S) := by
  rw [two_mul_card_edgeFinset]
  refine Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1)) (fun p hp ↦ ?_) (fun p q _ _ hpq ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and, induce_adj] at hp
    exact Rel.mk_mem_interedges_iff.mpr ⟨p.1.2, p.2.2, hp⟩
  · ext <;> [exact congrArg Prod.fst hpq; exact congrArg Prod.snd hpq]
  · rw [SimpleGraph.interedges, Rel.mem_interedges_iff] at hp
    refine ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2.1⟩), mem_filter.mpr ⟨mem_univ _, hp.2.2⟩, rfl⟩

private lemma card_interedges_add_sum_fiber_of_isCompleteMultipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCompleteMultipartite)
    [DecidableEq (Quotient hG.setoid)] (U : Finset (Quotient hG.setoid))
    (S T : Finset V) (hSU : ∀ v ∈ S, Quotient.mk hG.setoid v ∈ U) :
    #(G.interedges S T) +
        ∑ c ∈ U,
          #{v ∈ S | Quotient.mk hG.setoid v = c} * #{w ∈ T | Quotient.mk hG.setoid w = c} =
      #S * #T := by
  classical
  let f : V → Quotient hG.setoid := Quotient.mk hG.setoid
  have hrel : ∀ u v : V, ¬ G.Adj u v ↔ f u = f v := fun u v ↦ (Quotient.eq (r := hG.setoid)).symm
  have hcompl := Rel.card_interedges_add_card_interedges_compl G.Adj S T
  suffices hsum : #(Rel.interedges (fun x y ↦ ¬ G.Adj x y) S T) =
      ∑ c ∈ U, #{v ∈ S | f v = c} * #{w ∈ T | f w = c} by
    change #(Rel.interedges G.Adj S T) + _ = _
    rw [← hsum]
    exact hcompl
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V ↦ f p.1) (t := U)
    (fun p hp ↦ hSU p.1 (Rel.mem_interedges_iff.mp hp).1)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.card_product]
  congr 1
  ext ⟨u, v⟩
  simp only [Finset.mem_filter, Rel.mem_interedges_iff, Finset.mem_product, hrel]
  exact ⟨fun ⟨⟨hu, hv, huv⟩, huc⟩ ↦ ⟨⟨hu, huc⟩, hv, huv.symm.trans huc⟩,
    fun ⟨⟨hu, huc⟩, hv, hvc⟩ ↦ ⟨⟨hu, hv, huc.trans hvc.symm⟩, huc⟩⟩

/-- For a complete multipartite graph `G` and any two vertex finsets `S, T`, the squared
directed inter-edge count `e(S, T) ^ 2` is at least `4 * e(S) * e(T)`. -/
theorem card_interedges_sq_ge_of_isCompleteMultipartite
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCompleteMultipartite)
    (S T : Finset V) :
    #(G.interedges S T) ^ 2 ≥
      4 * #(G.induce (S : Set V)).edgeFinset * #(G.induce (T : Set V)).edgeFinset := by
  classical
  let f : V → Quotient hG.setoid := Quotient.mk hG.setoid
  let U : Finset (Quotient hG.setoid) := (S ∪ T).image f
  have hSU : ∀ v ∈ S, f v ∈ U := fun v hv ↦ Finset.mem_image_of_mem f (Finset.mem_union_left T hv)
  have hTU : ∀ w ∈ T, f w ∈ U := fun w hw ↦ Finset.mem_image_of_mem f (Finset.mem_union_right S hw)
  let a : Quotient hG.setoid → ℝ := fun c ↦ (#{v ∈ S | f v = c} : ℝ)
  let b : Quotient hG.setoid → ℝ := fun c ↦ (#{w ∈ T | f w = c} : ℝ)
  have ha_sum : ∑ c ∈ U, a c = (#S : ℝ) := by
    have ha_nat : ∑ c ∈ U, #{v ∈ S | f v = c} = #S :=
      (Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := U) hSU).symm
    dsimp only [a]
    exact_mod_cast ha_nat
  have hb_sum : ∑ c ∈ U, b c = (#T : ℝ) := by
    have hb_nat : ∑ c ∈ U, #{w ∈ T | f w = c} = #T :=
      (Finset.card_eq_sum_card_fiberwise (f := f) (s := T) (t := U) hTU).symm
    dsimp only [b]
    exact_mod_cast hb_nat
  have hST : (#(G.interedges S T) : ℝ) =
      (∑ c ∈ U, a c) * (∑ c ∈ U, b c) - ∑ c ∈ U, a c * b c := by
    have h := card_interedges_add_sum_fiber_of_isCompleteMultipartite hG U S T hSU
    have h' : (#(G.interedges S T) : ℝ) + ∑ c ∈ U, a c * b c = (#S : ℝ) * (#T : ℝ) := by
      dsimp only [a, b]
      exact_mod_cast h
    rw [ha_sum, hb_sum]
    linarith
  have hSS : 2 * (#(G.induce (S : Set V)).edgeFinset : ℝ) =
      (∑ c ∈ U, a c) ^ 2 - ∑ c ∈ U, a c ^ 2 := by
    have h1 := two_mul_card_edgeFinset_induce G S
    have h2 := card_interedges_add_sum_fiber_of_isCompleteMultipartite hG U S S hSU
    have h3 : 2 * (#(G.induce (S : Set V)).edgeFinset : ℝ) + ∑ c ∈ U, a c ^ 2 = (#S : ℝ) ^ 2 := by
      have h2' : #(G.interedges S S) + ∑ c ∈ U, #{v ∈ S | f v = c} ^ 2 = #S ^ 2 := by
        simpa only [sq] using h2
      rw [← h1] at h2'
      dsimp only [a]
      exact_mod_cast h2'
    rw [ha_sum]
    linarith
  have hTT : 2 * (#(G.induce (T : Set V)).edgeFinset : ℝ) =
      (∑ c ∈ U, b c) ^ 2 - ∑ c ∈ U, b c ^ 2 := by
    have h1 := two_mul_card_edgeFinset_induce G T
    have h2 := card_interedges_add_sum_fiber_of_isCompleteMultipartite hG U T T hTU
    have h3 : 2 * (#(G.induce (T : Set V)).edgeFinset : ℝ) + ∑ c ∈ U, b c ^ 2 = (#T : ℝ) ^ 2 := by
      have h2' : #(G.interedges T T) + ∑ c ∈ U, #{w ∈ T | f w = c} ^ 2 = #T ^ 2 := by
        simpa only [sq] using h2
      rw [← h1] at h2'
      dsimp only [b]
      exact_mod_cast h2'
    rw [hb_sum]
    linarith
  have hcs := weighted_cauchy_schwarz_finset U a b
    (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _)
  rw [← hST, ← hSS, ← hTT] at hcs
  have hcs' : (4 * #(G.induce (S : Set V)).edgeFinset *
      #(G.induce (T : Set V)).edgeFinset : ℝ) ≤ (#(G.interedges S T) : ℝ) ^ 2 := by
    linarith
  exact_mod_cast hcs'

/-- Exact natural-number multiplicative form of the multipartite component-edge inequality: any
subgraph `H ≤ G` of a finite nonempty complete multipartite graph `G` has a connected component
`c` satisfying `(#H.edgeFinset) ^ 2 ≤ #c.toSimpleGraph.edgeFinset * #G.edgeFinset`. -/
theorem exists_connectedComponent_edgeFinset_card_mul_ge [Fintype V] [Nonempty V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsCompleteMultipartite) (hle : H ≤ G) :
    ∃ c : H.ConnectedComponent,
      (#H.edgeFinset) ^ 2 ≤ #c.toSimpleGraph.edgeFinset * #G.edgeFinset := by
  classical
  let S : H.ConnectedComponent → Finset V := fun c ↦ Finset.univ.filter (· ∈ c.supp)
  have hS_coe : ∀ c : H.ConnectedComponent, (S c : Set V) = c.supp := by
    intro c
    ext v
    simp [S]
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset H.ConnectedComponent) S := by
    intro c₁ _ c₂ _ hne
    change Disjoint (S c₁) (S c₂)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [S, mem_filter, mem_univ, true_and, ConnectedComponent.mem_supp_iff] at hv₁ hv₂
    exact hne (hv₁.symm.trans hv₂)
  have hS_biUnion : Finset.univ.biUnion S = Finset.univ := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, S, mem_filter, ConnectedComponent.mem_supp_iff]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨H.connectedComponentMk v, rfl⟩⟩
  have hG_two_mul : 2 * #G.edgeFinset =
      ∑ c₁ : H.ConnectedComponent, ∑ c₂ : H.ConnectedComponent, #(G.interedges (S c₁) (S c₂)) := by
    rw [two_mul_card_edgeFinset]
    have h_univ : (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2) =
        G.interedges Finset.univ Finset.univ := by
      ext ⟨u, v⟩
      simp [SimpleGraph.interedges, Rel.mk_mem_interedges_iff]
    rw [h_univ, ← hS_biUnion, card_interedges_biUnion_left G _ _ S hS_disj]
    refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
    rw [card_interedges_biUnion_right G _ _ S hS_disj]
  let n : H.ConnectedComponent → ℕ := fun c ↦ #(G.induce (S c : Set V)).edgeFinset
  have h_inter_sqrt : ∀ c₁ c₂ : H.ConnectedComponent,
      2 * Real.sqrt (n c₁) * Real.sqrt (n c₂) ≤ (#(G.interedges (S c₁) (S c₂)) : ℝ) := by
    intro c₁ c₂
    have hsq := card_interedges_sq_ge_of_isCompleteMultipartite hG (S c₁) (S c₂)
    have hsq_real : (2 * Real.sqrt (n c₁) * Real.sqrt (n c₂)) ^ 2 ≤
        (#(G.interedges (S c₁) (S c₂)) : ℝ) ^ 2 := by
      have hn₁ : 0 ≤ (n c₁ : ℝ) := Nat.cast_nonneg _
      have hn₂ : 0 ≤ (n c₂ : ℝ) := Nat.cast_nonneg _
      calc (2 * Real.sqrt (n c₁) * Real.sqrt (n c₂)) ^ 2
          = 4 * (Real.sqrt (n c₁)) ^ 2 * (Real.sqrt (n c₂)) ^ 2 := by ring
        _ = 4 * (n c₁ : ℝ) * (n c₂ : ℝ) := by
          rw [Real.sq_sqrt hn₁, Real.sq_sqrt hn₂]
        _ ≤ (#(G.interedges (S c₁) (S c₂)) : ℝ) ^ 2 := by
          exact_mod_cast hsq
    exact le_of_sq_le_sq hsq_real (Nat.cast_nonneg _)
  have hsum_sqrt_n : (∑ c : H.ConnectedComponent, Real.sqrt (n c)) ^ 2 ≤ (#G.edgeFinset : ℝ) := by
    have h_le : 2 * (∑ c : H.ConnectedComponent, Real.sqrt (n c)) ^ 2 ≤
        2 * (#G.edgeFinset : ℝ) := by
      calc 2 * (∑ c : H.ConnectedComponent, Real.sqrt (n c)) ^ 2
          = ∑ c₁ : H.ConnectedComponent, ∑ c₂ : H.ConnectedComponent,
              2 * Real.sqrt (n c₁) * Real.sqrt (n c₂) := by
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
            ring
        _ ≤ ∑ c₁ : H.ConnectedComponent, ∑ c₂ : H.ConnectedComponent,
              (#(G.interedges (S c₁) (S c₂)) : ℝ) :=
            Finset.sum_le_sum fun c₁ _ ↦ Finset.sum_le_sum fun c₂ _ ↦ h_inter_sqrt c₁ c₂
        _ = 2 * (#G.edgeFinset : ℝ) := by exact_mod_cast hG_two_mul.symm
    linarith
  let m : H.ConnectedComponent → ℕ := fun c ↦ #c.toSimpleGraph.edgeFinset
  have hm_le_n : ∀ c : H.ConnectedComponent, m c ≤ n c := by
    intro c
    have hiso : G.induce c.supp ≃g G.induce (S c : Set V) :=
      { toEquiv := Equiv.subtypeEquivRight (fun v ↦ by rw [hS_coe c])
        map_rel_iff' := Iff.rfl }
    have hcard_eq : #(G.induce c.supp).edgeFinset = n c := hiso.card_edgeFinset_eq
    have hle_c : c.toSimpleGraph ≤ G.induce c.supp := fun _ _ h ↦ hle h
    calc m c = c.toSimpleGraph.edgeSet.ncard := card_edgeFinset_toSimpleGraph_eq_ncard c
      _ ≤ (G.induce c.supp).edgeSet.ncard :=
          Set.ncard_le_ncard (edgeSet_mono hle_c) (Set.toFinite _)
      _ = #(G.induce c.supp).edgeFinset := by
          rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
      _ = n c := hcard_eq
  have hm_sum : ∑ c : H.ConnectedComponent, m c = #H.edgeFinset := by
    have hsum := H.sum_connectedComponent_ncard_edgeSet
    simp_rw [← card_edgeFinset_toSimpleGraph_eq_ncard] at hsum
    rw [hsum, edgeFinset_card, Set.fintypeCard_eq_ncard]
  have hsum_sqrt_m : ∑ c : H.ConnectedComponent, Real.sqrt (m c) ≤ Real.sqrt (#G.edgeFinset) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hle_sum : ∑ c : H.ConnectedComponent, Real.sqrt (m c) ≤
        ∑ c : H.ConnectedComponent, Real.sqrt (n c) :=
      Finset.sum_le_sum fun c _ ↦ Real.sqrt_le_sqrt (Nat.cast_le.mpr (hm_le_n c))
    have hsq_m : (∑ c : H.ConnectedComponent, Real.sqrt (m c)) ^ 2 ≤
        (∑ c : H.ConnectedComponent, Real.sqrt (n c)) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hle_sum 2
    exact hsq_m.trans hsum_sqrt_n
  have hcomp_ne : (Finset.univ : Finset H.ConnectedComponent).Nonempty :=
    ⟨H.connectedComponentMk (Classical.arbitrary V), Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀⟩ := Finset.univ.exists_max_image m hcomp_ne
  refine ⟨c₀, ?_⟩
  have hH_le_real : (#H.edgeFinset : ℝ) ≤ Real.sqrt (m c₀) * Real.sqrt (#G.edgeFinset) := by
    calc (#H.edgeFinset : ℝ) = ∑ c : H.ConnectedComponent, (m c : ℝ) := by
          exact_mod_cast hm_sum.symm
      _ = ∑ c : H.ConnectedComponent, Real.sqrt (m c) * Real.sqrt (m c) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ ≤ ∑ c : H.ConnectedComponent, Real.sqrt (m c₀) * Real.sqrt (m c) := by
          refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (hc₀ c (Finset.mem_univ c)))
      _ = Real.sqrt (m c₀) * ∑ c : H.ConnectedComponent, Real.sqrt (m c) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt (m c₀) * Real.sqrt (#G.edgeFinset) :=
          mul_le_mul_of_nonneg_left hsum_sqrt_m (Real.sqrt_nonneg _)
  have hsq_real : (#H.edgeFinset : ℝ) ^ 2 ≤ (m c₀ : ℝ) * (#G.edgeFinset : ℝ) := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le_real 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at hpow
    exact hpow
  exact_mod_cast hsq_real

/-- Real division form of the multipartite component-edge inequality, guarded by `G ≠ ⊥`. -/
theorem exists_connectedComponent_edgeFinset_card_ge_div [Fintype V] [Nonempty V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsCompleteMultipartite) (hG_ne : G ≠ ⊥) (hle : H ≤ G) :
    ∃ c : H.ConnectedComponent,
      (#H.edgeFinset : ℝ) ^ 2 / #G.edgeFinset ≤ #c.toSimpleGraph.edgeFinset := by
  obtain ⟨c, hc⟩ := exists_connectedComponent_edgeFinset_card_mul_ge hG hle
  have hG_pos : (0 : ℝ) < #G.edgeFinset :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (edgeFinset_nonempty.mpr hG_ne))
  refine ⟨c, (div_le_iff₀ hG_pos).mpr ?_⟩
  exact_mod_cast hc

/-- Connected-component edge lower bound for subgraphs of a complete `r`-partite graph
`completeMultipartiteGraph W` with `r ≥ 2` and nonempty parts. -/
theorem exists_connectedComponent_edgeFinset_completeMultipartiteGraph {r : ℕ} (hr : 2 ≤ r)
    {W : Fin r → Type*} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    {H : SimpleGraph (Σ i, W i)} [DecidableRel H.Adj]
    (hle : H ≤ completeMultipartiteGraph W) :
    ∃ c : H.ConnectedComponent,
      (#H.edgeFinset : ℝ) ^ 2 / #(completeMultipartiteGraph W).edgeFinset ≤
        #c.toSimpleGraph.edgeFinset := by
  have hne_vert : Nonempty (Σ i, W i) := ⟨⟨⟨0, by omega⟩, Classical.arbitrary _⟩⟩
  have hG_ne : completeMultipartiteGraph W ≠ ⊥ := by
    intro hbot
    have hadj : (completeMultipartiteGraph W).Adj
        ⟨⟨0, by omega⟩, Classical.arbitrary _⟩ ⟨⟨1, by omega⟩, Classical.arbitrary _⟩ := by
      simp [Fin.ext_iff]
    rw [hbot] at hadj
    exact hadj
  exact exists_connectedComponent_edgeFinset_card_ge_div
    (completeMultipartiteGraph.isCompleteMultipartite W) hG_ne hle

/-- Fractional restatement of the multipartite component-edge inequality: if `H ≤ G` has
`δ * |E(G)|` edges, then some connected component of `H` has at least `δ ^ 2 * |E(G)|` edges. -/
theorem exists_connectedComponent_edgeFinset_delta [Fintype V] [Nonempty V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsCompleteMultipartite) (hle : H ≤ G) {δ : ℝ}
    (hδ : (#H.edgeFinset : ℝ) = δ * #G.edgeFinset) :
    ∃ c : H.ConnectedComponent,
      δ ^ 2 * #G.edgeFinset ≤ #c.toSimpleGraph.edgeFinset := by
  by_cases hG0 : #G.edgeFinset = 0
  · obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨H.connectedComponentMk v, by simp [hG0]⟩
  · have hG_pos : (0 : ℝ) < #G.edgeFinset := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hG0)
    obtain ⟨c, hc⟩ := exists_connectedComponent_edgeFinset_card_mul_ge hG hle
    have hc_real : (#H.edgeFinset : ℝ) ^ 2 ≤ (#c.toSimpleGraph.edgeFinset : ℝ) * #G.edgeFinset := by
      exact_mod_cast hc
    rw [hδ] at hc_real
    refine ⟨c, le_of_mul_le_mul_right ?_ hG_pos⟩
    calc (δ ^ 2 * #G.edgeFinset) * #G.edgeFinset
        = (δ * #G.edgeFinset) ^ 2 := by ring
      _ ≤ (#c.toSimpleGraph.edgeFinset : ℝ) * #G.edgeFinset := hc_real

/-- The `k`-component balanced subgraph of `completeEquipartiteGraph r (k * t)` obtained by
partitioning each vertex part of size `k * t` into `k` blocks of size `t` (`m.1 / t`) and
retaining only the edges between distinct parts within the same block. -/
@[expose] def completeEquipartiteKSplitGraph (r k t : ℕ) : SimpleGraph (Fin r × Fin (k * t)) where
  Adj u v := u.1 ≠ v.1 ∧ u.2.1 / t = v.2.1 / t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `completeEquipartiteKSplitGraph`. -/
theorem completeEquipartiteKSplitGraph_def (r k t : ℕ) :
    completeEquipartiteKSplitGraph r k t =
      { Adj := fun u v ↦ u.1 ≠ v.1 ∧ u.2.1 / t = v.2.1 / t
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } :=
  rfl

/-- Adjacency characterization of `completeEquipartiteKSplitGraph`. -/
@[simp]
theorem completeEquipartiteKSplitGraph_adj {r k t : ℕ} {u v : Fin r × Fin (k * t)} :
    (completeEquipartiteKSplitGraph r k t).Adj u v ↔ u.1 ≠ v.1 ∧ u.2.1 / t = v.2.1 / t :=
  Iff.rfl

/-- Decidable adjacency instance for `completeEquipartiteKSplitGraph`. -/
instance instDecidableRelCompleteEquipartiteKSplitGraphAdj (r k t : ℕ) :
    DecidableRel (completeEquipartiteKSplitGraph r k t).Adj :=
  fun _ _ ↦ decidable_of_iff' _ completeEquipartiteKSplitGraph_adj

private lemma completeEquipartiteKSplitGraph_reachable_iff {r k t : ℕ} (hr : 2 ≤ r)
    {u v : Fin r × Fin (k * t)} :
    (completeEquipartiteKSplitGraph r k t).Reachable u v ↔ u.2.1 / t = v.2.1 / t := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact hadj.2.trans ih
  · intro hdiv
    by_cases huv : u.1 = v.1
    · let i' : Fin r := if u.1.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hi' : i' ≠ u.1 := by
        intro heq
        by_cases h0 : u.1.1 = 0
        · simp [i', h0, Fin.ext_iff] at heq
        · simp [i', h0, Fin.ext_iff] at heq
          exact h0 heq.symm
      have hadj₁ : (completeEquipartiteKSplitGraph r k t).Adj u (i', u.2) :=
        ⟨hi'.symm, rfl⟩
      have hadj₂ : (completeEquipartiteKSplitGraph r k t).Adj (i', u.2) v :=
        ⟨huv ▸ hi', hdiv⟩
      exact hadj₁.reachable.trans hadj₂.reachable
    · exact Adj.reachable ⟨huv, hdiv⟩

/-- Tightness construction for the multipartite component-edge inequality: partitioning each class
of `G = completeEquipartiteGraph r (k * t)` (`2 ≤ r`, `2 ≤ k`, `1 ≤ t`) into `k` blocks of size
`t` yields a strict subgraph `H < G` with `|E(H)| = k * C(r, 2) * t ^ 2`,
`|E(G)| = C(r, 2) * (k * t) ^ 2`, and every connected component of `H` non-edgeless and achieving
exact equality `#c.toSimpleGraph.edgeFinset * #G.edgeFinset = #H.edgeFinset ^ 2`. -/
theorem completeEquipartiteGraph_kSplit_equality {r k t : ℕ}
    (hr : 2 ≤ r) (hk : 2 ≤ k) (ht : 1 ≤ t) :
    let G := completeEquipartiteGraph r (k * t)
    let H := completeEquipartiteKSplitGraph r k t
    H < G ∧
      #H.edgeFinset = k * (Nat.choose r 2 * t ^ 2) ∧
      #G.edgeFinset = Nat.choose r 2 * (k * t) ^ 2 ∧
      ∀ c : H.ConnectedComponent,
        c.toSimpleGraph ≠ ⊥ ∧ #c.toSimpleGraph.edgeFinset * #G.edgeFinset = #H.edgeFinset ^ 2 := by
  classical
  let G := completeEquipartiteGraph r (k * t)
  let H := completeEquipartiteKSplitGraph r k t
  have hle : H ≤ G := fun _ _ h ↦ h.1
  have ht_pos : 0 < t := by omega
  have hlt : H < G := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    have ht_lt : t < k * t := by
      calc t = 1 * t := (one_mul t).symm
        _ < k * t := Nat.mul_lt_mul_of_pos_right (by omega) ht_pos
    let u : Fin r × Fin (k * t) := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let v : Fin r × Fin (k * t) := (⟨1, by omega⟩, ⟨t, ht_lt⟩)
    have hGuv : G.Adj u v := by simp [G, u, v, Fin.ext_iff]
    have hHuv : H.Adj u v := heq ▸ hGuv
    have hdiv : (0 : ℕ) / t = t / t := hHuv.2
    rw [Nat.zero_div, Nat.div_self ht_pos] at hdiv
    exact Nat.zero_ne_one hdiv
  have hG_card : #G.edgeFinset = Nat.choose r 2 * (k * t) ^ 2 :=
    card_edgeFinset_completeEquipartiteGraph
  let blockOf : H.ConnectedComponent → Fin k :=
    ConnectedComponent.lift
      (fun u ↦ ⟨u.2.1 / t, Nat.div_lt_of_lt_mul (mul_comm k t ▸ u.2.2)⟩)
      fun u v h _ ↦ Fin.ext ((completeEquipartiteKSplitGraph_reachable_iff hr).mp h.reachable)
  have hblockOf_inj : Function.Injective blockOf := by
    intro c₁ c₂ h
    obtain ⟨u, rfl⟩ := c₁.exists_rep
    obtain ⟨v, rfl⟩ := c₂.exists_rep
    exact ConnectedComponent.sound
      ((completeEquipartiteKSplitGraph_reachable_iff hr).mpr (congrArg Fin.val h))
  have hblockOf_surj : Function.Surjective blockOf := by
    intro j
    have hj_lt : j.1 * t < k * t := by nlinarith [j.2]
    refine ⟨H.connectedComponentMk (⟨0, by omega⟩, ⟨j.1 * t, hj_lt⟩), Fin.ext ?_⟩
    exact Nat.mul_div_left j.1 ht_pos
  have hcomp_equiv : H.ConnectedComponent ≃ Fin k :=
    Equiv.ofBijective blockOf ⟨hblockOf_inj, hblockOf_surj⟩
  have hc_card : ∀ c : H.ConnectedComponent,
      #c.toSimpleGraph.edgeFinset = Nat.choose r 2 * t ^ 2 := by
    intro c
    obtain ⟨u₀, hu₀⟩ := c.exists_rep
    change H.connectedComponentMk u₀ = c at hu₀
    let j : Fin k := ⟨u₀.2.1 / t, Nat.div_lt_of_lt_mul (mul_comm k t ▸ u₀.2.2)⟩
    have hmem_iff : ∀ w : Fin r × Fin (k * t), w ∈ c.supp ↔ w.2.1 / t = j.1 := by
      intro w
      rw [← hu₀, ConnectedComponent.mem_supp_iff, eq_comm, ConnectedComponent.eq,
        completeEquipartiteKSplitGraph_reachable_iff hr]
      exact eq_comm
    have hiso : completeEquipartiteGraph r t ≃g c.toSimpleGraph :=
      { toFun := fun ⟨i, a⟩ ↦
          ⟨(i, ⟨j.1 * t + a.1, by nlinarith [j.2, a.2]⟩), (hmem_iff _).mpr (by
            dsimp
            rw [mul_comm, Nat.mul_add_div ht_pos, Nat.div_eq_of_lt a.2, add_zero])⟩
        invFun := fun ⟨w, _⟩ ↦ (w.1, ⟨w.2.1 % t, Nat.mod_lt _ ht_pos⟩)
        left_inv := fun ⟨i, a⟩ ↦ Prod.ext rfl (Fin.ext (by
          dsimp
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]))
        right_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (Prod.ext rfl (Fin.ext (by
          have hdiv : w.2.1 / t = j.1 := (hmem_iff w).mp hw
          dsimp
          rw [← hdiv, mul_comm, Nat.div_add_mod])))
        map_rel_iff' := by
          intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
          have h1 : (j.1 * t + a₁.1) / t = j.1 := by
            rw [mul_comm, Nat.mul_add_div ht_pos, Nat.div_eq_of_lt a₁.2, add_zero]
          have h2 : (j.1 * t + a₂.1) / t = j.1 := by
            rw [mul_comm, Nat.mul_add_div ht_pos, Nat.div_eq_of_lt a₂.2, add_zero]
          dsimp only [H]
          simp only [Equiv.coe_fn_mk, ConnectedComponent.toSimpleGraph_adj,
            completeEquipartiteKSplitGraph_adj, completeEquipartiteGraph_adj, h1, h2, and_true] }
    rw [hiso.symm.card_edgeFinset_eq, card_edgeFinset_completeEquipartiteGraph]
  have hH_card : #H.edgeFinset = k * (Nat.choose r 2 * t ^ 2) := by
    have hsum := H.sum_connectedComponent_ncard_edgeSet
    simp_rw [← card_edgeFinset_toSimpleGraph_eq_ncard, hc_card] at hsum
    rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← hsum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Fintype.card_congr hcomp_equiv, Fintype.card_fin]
  refine ⟨hlt, hH_card, hG_card, fun c ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · intro hbot
    have hzero : #c.toSimpleGraph.edgeFinset = 0 := by
      have hc0 := card_edgeFinset_congr_fintype c.toSimpleGraph inferInstance (by
        rw [hbot]; exact fintypeEdgeSetBot)
      rw [hc0]
      simp [hbot]
    rw [hc_card c] at hzero
    have hchoose : 0 < Nat.choose r 2 := Nat.choose_pos hr
    have hpos : 0 < Nat.choose r 2 * t ^ 2 := mul_pos hchoose (pow_pos ht_pos 2)
    omega
  · rw [hc_card c, hG_card, hH_card]
    ring

/-- Natural-number form of the `1 / k ^ 2` monochromatic component bound: in any `K`-edge-coloring
of the complete graph on a finite nonempty vertex type `V` (with `[Nonempty K]`), some
monochromatic connected component `c` has `C(|V|, 2) ≤ |K| ^ 2 * #c.toSimpleGraph.edgeFinset`. -/
theorem exists_monochromatic_component_mul_card_sq_ge [Fintype V] [Nonempty V] {K : Type*}
    [Fintype K] [Nonempty K] (C : TopEdgeLabeling V K) :
    ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      Nat.choose (Fintype.card V) 2 ≤ Fintype.card K ^ 2 * #c.toSimpleGraph.edgeFinset := by
  classical
  have hsum : ∑ k : K, #(C.labelGraph k).edgeFinset = #(⊤ : SimpleGraph V).edgeFinset := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset K)
        (fun k ↦ (C.labelGraph k).edgeFinset) :=
      fun k₁ _ k₂ _ hne ↦ disjoint_edgeFinset.mpr (C.pairwise_disjoint_labelGraph hne)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext e
    simp only [mem_biUnion, mem_univ, true_and, mem_edgeFinset]
    refine ⟨fun ⟨k, hk⟩ ↦ edgeSet_mono (C.labelGraph_le (k := k)) hk, fun he ↦ ?_⟩
    refine ⟨C ⟨e, he⟩, ?_⟩
    induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet, EdgeLabeling.labelGraph_adj]
    exact ⟨he, rfl⟩
  have hsum' : ∑ k : K, #(C.labelGraph k).edgeFinset = (Fintype.card V).choose 2 :=
    hsum.trans card_edgeFinset_top_eq_card_choose_two
  obtain ⟨k₀, _, hk₀⟩ := Finset.univ.exists_max_image (fun k ↦ #(C.labelGraph k).edgeFinset)
    Finset.univ_nonempty
  have hpigeon : (Fintype.card V).choose 2 ≤ Fintype.card K * #(C.labelGraph k₀).edgeFinset := by
    calc (Fintype.card V).choose 2
        = ∑ k : K, #(C.labelGraph k).edgeFinset := hsum'.symm
      _ ≤ ∑ _ : K, #(C.labelGraph k₀).edgeFinset :=
          Finset.sum_le_sum fun k _ ↦ hk₀ k (Finset.mem_univ k)
      _ = Fintype.card K * #(C.labelGraph k₀).edgeFinset := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  obtain ⟨c, hc⟩ := exists_connectedComponent_edgeFinset_card_mul_ge
    (IsCompleteMultipartite.top (α := V)) (C.labelGraph_le (k := k₀))
  refine ⟨k₀, c, ?_⟩
  by_cases hchoose : (Fintype.card V).choose 2 = 0
  · simp [hchoose]
  · have hpos : 0 < (Fintype.card V).choose 2 := Nat.pos_of_ne_zero hchoose
    have hmul : (Fintype.card V).choose 2 * (Fintype.card V).choose 2 ≤
        (Fintype.card V).choose 2 * (Fintype.card K ^ 2 * #c.toSimpleGraph.edgeFinset) := by
      calc (Fintype.card V).choose 2 * (Fintype.card V).choose 2
          = (Fintype.card V).choose 2 ^ 2 := (sq _).symm
        _ ≤ (Fintype.card K * #(C.labelGraph k₀).edgeFinset) ^ 2 := Nat.pow_le_pow_left hpigeon 2
        _ = Fintype.card K ^ 2 * #(C.labelGraph k₀).edgeFinset ^ 2 := by ring
        _ ≤ Fintype.card K ^ 2 * (#c.toSimpleGraph.edgeFinset * #(⊤ : SimpleGraph V).edgeFinset) :=
            Nat.mul_le_mul_left _ hc
        _ = (Fintype.card V).choose 2 * (Fintype.card K ^ 2 * #c.toSimpleGraph.edgeFinset) := by
            rw [card_edgeFinset_top_eq_card_choose_two]
            ring
    exact Nat.le_of_mul_le_mul_left hmul hpos

/-- Real-valued form of the `1 / k ^ 2` monochromatic component bound: in any `K`-edge-coloring
of the complete graph on a finite nonempty vertex type `V` (with `[Nonempty K]`), some
monochromatic connected component `c` has at least `C(|V|, 2) / |K| ^ 2` edges. -/
theorem exists_monochromatic_component_edgeFinset_ge_div_sq [Fintype V] [Nonempty V] {K : Type*}
    [Fintype K] [Nonempty K] (C : TopEdgeLabeling V K) :
    ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      (Nat.choose (Fintype.card V) 2 : ℝ) / (Fintype.card K : ℝ) ^ 2 ≤
        #c.toSimpleGraph.edgeFinset := by
  obtain ⟨k, c, h⟩ := exists_monochromatic_component_mul_card_sq_ge C
  have hK_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
  refine ⟨k, c, (div_le_iff₀ hK_pos).mpr ?_⟩
  rw [mul_comm]
  exact_mod_cast h

/-- Supremum of `ncard` edge counts over monochromatic connected components of an edge-labeling
`C` of the complete graph on `V` (the maximum component edge count when `V` is finite). -/
@[expose] noncomputable def maxCompEdges {V K : Type*} (C : TopEdgeLabeling V K) : ℕ :=
  sSup {m : ℕ | ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
    c.toSimpleGraph.edgeSet.ncard = m}

/-- Definitional unfolding of `maxCompEdges`. -/
theorem maxCompEdges_def {V K : Type*} (C : TopEdgeLabeling V K) :
    maxCompEdges C =
      sSup {m : ℕ | ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
        c.toSimpleGraph.edgeSet.ncard = m} :=
  rfl

private lemma maxCompEdges_bddAbove {V K : Type*} [Finite V] (C : TopEdgeLabeling V K) :
    BddAbove {m : ℕ | ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      c.toSimpleGraph.edgeSet.ncard = m} := by
  refine ⟨(⊤ : SimpleGraph V).edgeSet.ncard, ?_⟩
  rintro m ⟨k, c, rfl⟩
  have himg : c.toSimpleGraph.edgeSet.ncard =
      (Sym2.map Subtype.val '' c.toSimpleGraph.edgeSet).ncard :=
    (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
  rw [himg]
  refine Set.ncard_le_ncard (fun e he ↦ ?_) (Set.toFinite _)
  rcases he with ⟨e', he', rfl⟩
  induction e' using Sym2.ind with | _ u v =>
    have hadj : (C.labelGraph k).Adj u.1 v.1 := he'
    change s(u.1, v.1) ∈ (⊤ : SimpleGraph V).edgeSet
    simpa [mem_edgeSet] using hadj.ne

/-- Every monochromatic connected component of `C : TopEdgeLabeling V K` has at most
`maxCompEdges C` edges (in `ncard`). -/
theorem ncard_connectedComponent_le_maxCompEdges {V K : Type*} [Finite V]
    (C : TopEdgeLabeling V K) (k : K) (c : (C.labelGraph k).ConnectedComponent) :
    c.toSimpleGraph.edgeSet.ncard ≤ maxCompEdges C :=
  le_csSup (maxCompEdges_bddAbove C) ⟨k, c, rfl⟩

/-- Every monochromatic connected component of `C : TopEdgeLabeling V K` has at most
`maxCompEdges C` edges (in `Finset.card`). -/
theorem card_connectedComponent_edgeFinset_le_maxCompEdges {V K : Type*} [Finite V]
    (C : TopEdgeLabeling V K) (k : K) (c : (C.labelGraph k).ConnectedComponent)
    [Fintype c.toSimpleGraph.edgeSet] :
    #c.toSimpleGraph.edgeFinset ≤ maxCompEdges C := by
  rw [card_edgeFinset_toSimpleGraph_eq_ncard]
  exact ncard_connectedComponent_le_maxCompEdges C k c

/-- For nonempty finite `V` and nonempty `K`, `maxCompEdges C` is attained by some monochromatic
connected component of `C`. -/
theorem exists_maxCompEdges_eq {V K : Type*} [Finite V] [Nonempty V] [Nonempty K]
    (C : TopEdgeLabeling V K) :
    ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      c.toSimpleGraph.edgeSet.ncard = maxCompEdges C := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : {m : ℕ | ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      c.toSimpleGraph.edgeSet.ncard = m}.Nonempty :=
    ⟨_, k₀, (C.labelGraph k₀).connectedComponentMk v₀, rfl⟩
  exact Nat.sSup_mem hne (maxCompEdges_bddAbove C)

/-- Lower-bound characterization of `maxCompEdges`. -/
theorem le_maxCompEdges_iff {V K : Type*} [Finite V] [Nonempty V] [Nonempty K]
    {C : TopEdgeLabeling V K} {m : ℕ} :
    m ≤ maxCompEdges C ↔
      ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
        m ≤ c.toSimpleGraph.edgeSet.ncard := by
  constructor
  · intro hm
    obtain ⟨k, c, hc⟩ := exists_maxCompEdges_eq C
    exact ⟨k, c, hc ▸ hm⟩
  · rintro ⟨k, c, hc⟩
    exact hc.trans (ncard_connectedComponent_le_maxCompEdges C k c)

/-- Upper-bound characterization of `maxCompEdges`. -/
theorem maxCompEdges_le_iff {V K : Type*} [Finite V] [Nonempty V] [Nonempty K]
    {C : TopEdgeLabeling V K} {m : ℕ} :
    maxCompEdges C ≤ m ↔
      ∀ (k : K) (c : (C.labelGraph k).ConnectedComponent),
        c.toSimpleGraph.edgeSet.ncard ≤ m := by
  constructor
  · intro hm k c
    exact (ncard_connectedComponent_le_maxCompEdges C k c).trans hm
  · intro h
    obtain ⟨k, c, hc⟩ := exists_maxCompEdges_eq C
    exact hc ▸ h k c

/-- Invariance of `maxCompEdges` under relabeling vertices and colors along
equivalences `eV : V ≃ V'` and `eK : K ≃ K'`. -/
theorem maxCompEdges_congr_equiv {V V' K K' : Type*} [Finite V] [Finite V']
    (eV : V ≃ V') (eK : K ≃ K') (C : TopEdgeLabeling V K) :
    maxCompEdges ((C.pullback eV.symm.toEmbedding).compRight eK) = maxCompEdges C := by
  let C' : TopEdgeLabeling V' K' := (C.pullback eV.symm.toEmbedding).compRight eK
  have isoLabel : ∀ k : K, C.labelGraph k ≃g C'.labelGraph (eK k) := fun k ↦
    { toEquiv := eV
      map_rel_iff' := fun {u v} ↦ by
        have hget : ∀ H : eV u ≠ eV v,
            (C.pullback eV.symm.toEmbedding).get (eV u) (eV v) H =
              C.get u v (fun h ↦ H (congrArg eV h)) := fun H ↦ by
          change C ⟨Sym2.map eV.symm s(eV u, eV v), _⟩ = C ⟨s(u, v), _⟩
          congr 1
          ext1
          simp [Sym2.map_mk]
        rw [TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj]
        constructor
        · rintro ⟨H, hk⟩
          have hk' : eK ((C.pullback eV.symm.toEmbedding).get (eV u) (eV v) H) = eK k := hk
          have huv : u ≠ v := fun h ↦ H (congrArg eV h)
          rw [hget H] at hk'
          exact ⟨huv, eK.injective hk'⟩
        · rintro ⟨H, hk⟩
          refine ⟨eV.injective.ne H, ?_⟩
          have hk' : eK ((C.pullback eV.symm.toEmbedding).get (eV u) (eV v)
              (eV.injective.ne H)) = eK k := by
            rw [hget, hk]
          exact hk' }
  have comp_ncard_eq : ∀ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      ((isoLabel k).connectedComponentEquiv c).toSimpleGraph.edgeSet.ncard =
        c.toSimpleGraph.edgeSet.ncard := fun k c ↦ by
    let ψ : c.toSimpleGraph ≃g ((isoLabel k).connectedComponentEquiv c).toSimpleGraph :=
      { toEquiv := ConnectedComponent.isoEquivSupp (isoLabel k) c
        map_rel_iff' := (isoLabel k).map_rel_iff' }
    let _ : Fintype V := Fintype.ofFinite V
    let _ : Fintype V' := Fintype.ofFinite V'
    classical
    rw [← card_edgeFinset_toSimpleGraph_eq_ncard, ← card_edgeFinset_toSimpleGraph_eq_ncard,
      ψ.card_edgeFinset_eq]
  have hset :
      {m : ℕ | ∃ (k' : K') (c' : (C'.labelGraph k').ConnectedComponent),
        c'.toSimpleGraph.edgeSet.ncard = m} =
      {m : ℕ | ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
        c.toSimpleGraph.edgeSet.ncard = m} := by
    ext m
    constructor
    · rintro ⟨k', c', rfl⟩
      obtain ⟨k, rfl⟩ := eK.surjective k'
      let c := (isoLabel k).connectedComponentEquiv.symm c'
      refine ⟨k, c, ?_⟩
      have hψ := (comp_ncard_eq k c).symm
      rwa [(isoLabel k).connectedComponentEquiv.apply_symm_apply c'] at hψ
    · rintro ⟨k, c, rfl⟩
      exact ⟨eK k, (isoLabel k).connectedComponentEquiv c, comp_ncard_eq k c⟩
  change maxCompEdges C' = maxCompEdges C
  rw [maxCompEdges_def, maxCompEdges_def, hset]

/-- The extremal Ramsey component-edge number $M(n, k)$: the largest $M$ such that every
$k$-edge-coloring of $K_n$ contains a monochromatic connected component with at least $M$ edges
(defined when `1 ≤ k` as the minimum of `maxCompEdges C` over `C : TopEdgeLabeling (Fin n)
(Fin k)`). -/
@[expose] noncomputable def maxMonoCompEdges (n k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ C : TopEdgeLabeling (Fin n) (Fin k), maxCompEdges C = m}

/-- Definitional unfolding of `maxMonoCompEdges`. -/
theorem maxMonoCompEdges_def (n k : ℕ) :
    maxMonoCompEdges n k =
      sInf {m : ℕ | ∃ C : TopEdgeLabeling (Fin n) (Fin k), maxCompEdges C = m} :=
  rfl

/-- `maxMonoCompEdges n k` lower-bounds `maxCompEdges C` for every coloring `C` of `K_n` with `k`
colors. -/
theorem maxMonoCompEdges_le_maxCompEdges (n k : ℕ) (C : TopEdgeLabeling (Fin n) (Fin k)) :
    maxMonoCompEdges n k ≤ maxCompEdges C :=
  Nat.sInf_le ⟨C, rfl⟩

/-- Arbitrary-type variant of `maxMonoCompEdges_le_maxCompEdges`. -/
theorem maxMonoCompEdges_le_maxCompEdges_of_card {V K : Type*} [Fintype V] [Fintype K]
    (C : TopEdgeLabeling V K) :
    maxMonoCompEdges (Fintype.card V) (Fintype.card K) ≤ maxCompEdges C := by
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let C' : TopEdgeLabeling (Fin (Fintype.card V)) (Fin (Fintype.card K)) :=
    (C.pullback eV.symm.toEmbedding).compRight eK
  have hle : maxMonoCompEdges (Fintype.card V) (Fintype.card K) ≤ maxCompEdges C' :=
    Nat.sInf_le ⟨C', rfl⟩
  rwa [maxCompEdges_congr_equiv eV eK C] at hle

/-- Every `K`-edge-coloring of `K_V` (`V, K` finite nonempty) has a monochromatic connected
component with at least `maxMonoCompEdges (Fintype.card V) (Fintype.card K)` edges. -/
theorem exists_monochromatic_component_ge_maxMonoCompEdges [Fintype V] [Nonempty V]
    {K : Type*} [Fintype K] [Nonempty K] (C : TopEdgeLabeling V K) :
    ∃ (k : K) (c : (C.labelGraph k).ConnectedComponent),
      maxMonoCompEdges (Fintype.card V) (Fintype.card K) ≤ c.toSimpleGraph.edgeSet.ncard := by
  obtain ⟨k, c, hc⟩ := exists_maxCompEdges_eq C
  exact ⟨k, c, hc ▸ maxMonoCompEdges_le_maxCompEdges_of_card C⟩

/-- Lower-bound characterization of `maxMonoCompEdges` when `1 ≤ k`. -/
theorem le_maxMonoCompEdges_iff {n k m : ℕ} (hk : 1 ≤ k) :
    m ≤ maxMonoCompEdges n k ↔
      ∀ C : TopEdgeLabeling (Fin n) (Fin k), m ≤ maxCompEdges C := by
  let C₀ : TopEdgeLabeling (Fin n) (Fin k) := fun _ ↦ ⟨0, hk⟩
  have hne : {m' : ℕ | ∃ C : TopEdgeLabeling (Fin n) (Fin k), maxCompEdges C = m'}.Nonempty :=
    ⟨_, C₀, rfl⟩
  constructor
  · intro hm C
    exact hm.trans (maxMonoCompEdges_le_maxCompEdges n k C)
  · intro h
    rw [maxMonoCompEdges_def]
    refine le_csInf hne ?_
    rintro m' ⟨C, rfl⟩
    exact h C

/-- Upper-bound characterization of `maxMonoCompEdges` when `1 ≤ k`. -/
theorem maxMonoCompEdges_le_iff {n k m : ℕ} (hk : 1 ≤ k) :
    maxMonoCompEdges n k ≤ m ↔
      ∃ C : TopEdgeLabeling (Fin n) (Fin k), maxCompEdges C ≤ m := by
  let C₀ : TopEdgeLabeling (Fin n) (Fin k) := fun _ ↦ ⟨0, hk⟩
  have hne : {m' : ℕ | ∃ C : TopEdgeLabeling (Fin n) (Fin k), maxCompEdges C = m'}.Nonempty :=
    ⟨_, C₀, rfl⟩
  constructor
  · intro hm
    obtain ⟨C, hC⟩ := Nat.sInf_mem hne
    exact ⟨C, hC.symm ▸ hm⟩
  · rintro ⟨C, hC⟩
    exact (maxMonoCompEdges_le_maxCompEdges n k C).trans hC

/-- Exact equality characterization of `maxMonoCompEdges` when `1 ≤ k`. -/
theorem maxMonoCompEdges_eq_iff {n k m : ℕ} (hk : 1 ≤ k) :
    maxMonoCompEdges n k = m ↔
      (∀ C : TopEdgeLabeling (Fin n) (Fin k), m ≤ maxCompEdges C) ∧
        ∃ C : TopEdgeLabeling (Fin n) (Fin k), maxCompEdges C ≤ m := by
  constructor
  · rintro rfl
    exact ⟨(le_maxMonoCompEdges_iff hk).mp le_rfl, (maxMonoCompEdges_le_iff hk).mp le_rfl⟩
  · rintro ⟨hlb, hub⟩
    exact le_antisymm ((maxMonoCompEdges_le_iff hk).mpr hub)
      ((le_maxMonoCompEdges_iff hk).mpr hlb)

/-- Direct component-wise formulation of `m ≤ maxMonoCompEdges n k`: `m ≤ M(n, k)` iff every
`k`-edge-coloring of `K_n` contains a monochromatic connected component with at least `m`
edges. -/
theorem le_maxMonoCompEdges_iff_exists {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    m ≤ maxMonoCompEdges n k ↔
      ∀ C : TopEdgeLabeling (Fin n) (Fin k),
        ∃ (c₀ : Fin k) (comp : (C.labelGraph c₀).ConnectedComponent),
          m ≤ comp.toSimpleGraph.edgeSet.ncard := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [le_maxMonoCompEdges_iff hk]
  refine forall_congr' fun C ↦ ?_
  exact le_maxCompEdges_iff

/-- `M(n, k)` form of the `1 / k ^ 2` monochromatic component bound for `1 ≤ n` and `1 ≤ k`. -/
theorem div_sq_le_maxMonoCompEdges {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Nat.choose n 2 : ℝ) / (k : ℝ) ^ 2 ≤ maxMonoCompEdges n k := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨C, hC⟩ :=
    (maxMonoCompEdges_le_iff (n := n) (m := maxMonoCompEdges n k) hk).mp le_rfl
  obtain ⟨c₀, comp, hcomp⟩ := exists_monochromatic_component_edgeFinset_ge_div_sq C
  rw [Fintype.card_fin, Fintype.card_fin] at hcomp
  have hcomp_ncard : #comp.toSimpleGraph.edgeFinset ≤ maxCompEdges C :=
    card_connectedComponent_edgeFinset_le_maxCompEdges C c₀ comp
  have hle_nat : #comp.toSimpleGraph.edgeFinset ≤ maxMonoCompEdges n k := hcomp_ncard.trans hC
  have hle_real : (#comp.toSimpleGraph.edgeFinset : ℝ) ≤ maxMonoCompEdges n k := by
    exact_mod_cast hle_nat
  exact hcomp.trans hle_real

/-- Sharpness witness showing `IsCompleteMultipartite` is necessary in
`card_interedges_sq_ge_of_isCompleteMultipartite`: for the connected graph
`pathGraph 4` and `S = {0, 1}`, `T = {2, 3}`, we have `e(S, T) ^ 2 = 1 < 4 = 4 * e(S) * e(T)`. -/
theorem not_card_interedges_sq_ge_of_not_isCompleteMultipartite :
    let G := pathGraph 4
    let S : Finset (Fin 4) := {0, 1}
    let T : Finset (Fin 4) := {2, 3}
    ¬ G.IsCompleteMultipartite ∧
      #(G.interedges S T) ^ 2 <
        4 * #(G.induce (S : Set (Fin 4))).edgeFinset *
          #(G.induce (T : Set (Fin 4))).edgeFinset := by
  refine ⟨?_, ?_⟩
  · intro h
    have h02 : ¬ (pathGraph 4).Adj 0 2 := by simp [pathGraph_adj]
    have h03 : ¬ (pathGraph 4).Adj 0 3 := by simp [pathGraph_adj]
    have h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
    exact (h.trans 2 0 3 (fun hadj ↦ h02 hadj.symm) h03) h23
  · have h_inter : #((pathGraph 4).interedges ({0, 1} : Finset (Fin 4)) {2, 3}) = 1 := by
      have heq : (pathGraph 4).interedges ({0, 1} : Finset (Fin 4)) {2, 3} = {(1, 2)} := by
        ext ⟨u, v⟩
        rw [SimpleGraph.interedges, Rel.mk_mem_interedges_iff, pathGraph_adj]
        fin_cases u <;> fin_cases v <;> decide
      rw [heq, Finset.card_singleton]
    have hS : #((pathGraph 4).induce (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset = 1 := by
      have h2 := two_mul_card_edgeFinset_induce (pathGraph 4) {0, 1}
      have heq : (pathGraph 4).interedges ({0, 1} : Finset (Fin 4)) {0, 1} = {(0, 1), (1, 0)} := by
        ext ⟨u, v⟩
        rw [SimpleGraph.interedges, Rel.mk_mem_interedges_iff, pathGraph_adj]
        fin_cases u <;> fin_cases v <;> decide
      rw [heq, Finset.card_pair (by decide)] at h2
      omega
    have hT : #((pathGraph 4).induce (({2, 3} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset = 1 := by
      have h2 := two_mul_card_edgeFinset_induce (pathGraph 4) {2, 3}
      have heq : (pathGraph 4).interedges ({2, 3} : Finset (Fin 4)) {2, 3} = {(2, 3), (3, 2)} := by
        ext ⟨u, v⟩
        rw [SimpleGraph.interedges, Rel.mk_mem_interedges_iff, pathGraph_adj]
        fin_cases u <;> fin_cases v <;> decide
      rw [heq, Finset.card_pair (by decide)] at h2
      omega
    rw [h_inter, hS, hT]
    norm_num

/-- Sharpness witness showing `IsCompleteMultipartite` is necessary in
`exists_connectedComponent_edgeFinset_card_mul_ge`: for the connected graph
`G = pathGraph 4` and its 2-edge matching subgraph `H = edge 0 1 ⊔ edge 2 3`, every connected
component `c` of `H` satisfies `#c.toSimpleGraph.edgeFinset * #G.edgeFinset = 3 < 4 =
#H.edgeFinset ^ 2`. -/
theorem not_exists_connectedComponent_edgeFinset_of_not_isCompleteMultipartite :
    let G := pathGraph 4
    let H : SimpleGraph (Fin 4) := SimpleGraph.edge (0 : Fin 4) 1 ⊔ SimpleGraph.edge 2 3
    G.Connected ∧ ¬ G.IsCompleteMultipartite ∧ H ≤ G ∧
      ∀ c : H.ConnectedComponent,
        #c.toSimpleGraph.edgeFinset * #G.edgeFinset < (#H.edgeFinset) ^ 2 := by
  classical
  dsimp only
  let G := pathGraph 4
  let H : SimpleGraph (Fin 4) := SimpleGraph.edge (0 : Fin 4) 1 ⊔ SimpleGraph.edge 2 3
  have hG_conn : G.Connected := connected_pathGraph.mpr (by decide)
  have hG_not_mp : ¬ G.IsCompleteMultipartite :=
    not_card_interedges_sq_ge_of_not_isCompleteMultipartite.1
  have hle : H ≤ G := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp [H, G, SimpleGraph.edge_adj, pathGraph_adj] at huv ⊢
  have hG_edges : #G.edgeFinset = 3 := by
    have h2 := G.two_mul_card_edgeFinset
    have heq : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ G.Adj p.1 p.2) =
        {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)} := by
      ext ⟨u, v⟩
      fin_cases u <;> fin_cases v <;> simp [G, pathGraph_adj]
    rw [heq] at h2
    have hcard6 : #({(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)} :
        Finset (Fin 4 × Fin 4)) = 6 := by decide
    rw [hcard6] at h2
    omega
  have hH_edges : ∀ [Fintype H.edgeSet], #H.edgeFinset = 2 := by
    intro instH
    rw [card_edgeFinset_congr_fintype H instH H.fintypeEdgeSet]
    have h2 := H.two_mul_card_edgeFinset
    have heq : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ H.Adj p.1 p.2) =
        {(0, 1), (1, 0), (2, 3), (3, 2)} := by
      ext ⟨u, v⟩
      fin_cases u <;> fin_cases v <;> simp [H, SimpleGraph.edge_adj]
    rw [heq] at h2
    have hcard4 : #({(0, 1), (1, 0), (2, 3), (3, 2)} : Finset (Fin 4 × Fin 4)) = 4 := by decide
    rw [hcard4] at h2
    omega
  refine ⟨hG_conn, hG_not_mp, hle, fun c ↦ ?_⟩
  obtain ⟨u, hu⟩ := c.exists_rep
  have hc_le : #c.toSimpleGraph.edgeFinset ≤ 1 := by
    rw [← hu]
    have hreach : ∀ a b : Fin 4, H.Reachable a b → a.1 / 2 = b.1 / 2 := by
      intro a b ⟨w⟩
      induction w with
      | nil => rfl
      | @cons x y z hxy _ ih =>
        have hxy_div : x.1 / 2 = y.1 / 2 := by
          fin_cases x <;> fin_cases y <;> simp [H, SimpleGraph.edge_adj] at hxy ⊢
        exact hxy_div.trans ih
    let S_c : Finset (Fin 4) := Finset.univ.filter (· ∈ (H.connectedComponentMk u).supp)
    have hsub : S_c ⊆ Finset.univ.filter (fun v : Fin 4 ↦ v.1 / 2 = u.1 / 2) := by
      intro v hv
      simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and,
        ConnectedComponent.mem_supp_iff] at hv ⊢
      exact (hreach u v (ConnectedComponent.exact hv.symm)).symm
    have hcard_target : #{v : Fin 4 | v.1 / 2 = u.1 / 2} = 2 := by
      fin_cases u <;> decide
    have hS_le : #S_c ≤ 2 := (Finset.card_le_card hsub).trans hcard_target.le
    let _ : Fintype (H.connectedComponentMk u) := Fintype.ofFinite _
    have hcard_c : Fintype.card (H.connectedComponentMk u) ≤ 2 := by
      have hcard_eq : Fintype.card (H.connectedComponentMk u) = #S_c := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun x _ ↦ x.1) (fun x _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun v hv ↦ ?_)
        · simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and,
            ConnectedComponent.mem_supp_iff]
          exact x.2
        · simp only [S_c, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
      omega
    have htop_le : (H.connectedComponentMk u).toSimpleGraph ≤ ⊤ := le_top
    calc #(H.connectedComponentMk u).toSimpleGraph.edgeFinset
        = (H.connectedComponentMk u).toSimpleGraph.edgeSet.ncard :=
          card_edgeFinset_toSimpleGraph_eq_ncard _
      _ ≤ (⊤ : SimpleGraph (H.connectedComponentMk u)).edgeSet.ncard :=
          Set.ncard_le_ncard (edgeSet_mono htop_le) (Set.toFinite _)
      _ = #(⊤ : SimpleGraph (H.connectedComponentMk u)).edgeFinset := by
          rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
      _ = (Fintype.card (H.connectedComponentMk u)).choose 2 :=
          card_edgeFinset_top_eq_card_choose_two
      _ ≤ 1 := by
          have := Nat.choose_le_choose 2 hcard_c
          norm_num at this
          omega
  rw [hG_edges, hH_edges]
  omega

private lemma walk_coe_of_spanningCoe {V : Type*} {G : SimpleGraph V} {H : G.Subgraph}
    {u v : V} (hu : u ∈ H.verts) (w : H.spanningCoe.Walk u v) :
    ∃ hv : v ∈ H.verts, H.coe.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction w with
  | nil => exact ⟨hu, Reachable.rfl⟩
  | @cons a b d hab _ ih =>
    have ha : a ∈ H.verts := H.edge_vert hab
    have hb : b ∈ H.verts := H.edge_vert hab.symm
    obtain ⟨hd, hreach⟩ := ih hb
    exact ⟨hd, Reachable.trans
      (Adj.reachable (show H.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)) hreach⟩

/-- Non-spanning `Subgraph` form of the multipartite component-edge inequality: for any
`H : G.Subgraph` with `H.verts.Nonempty`, some connected component `c` of `H.coe` satisfies
`H.edgeSet.ncard ^ 2 ≤ c.toSimpleGraph.edgeSet.ncard * #G.edgeFinset`. -/
theorem exists_connectedComponent_subgraph_ncard_mul_ge [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCompleteMultipartite)
    (H : G.Subgraph) (hH : H.verts.Nonempty) :
    ∃ c : H.coe.ConnectedComponent,
      H.edgeSet.ncard ^ 2 ≤ c.toSimpleGraph.edgeSet.ncard * #G.edgeFinset := by
  classical
  by_cases hH0 : H.edgeSet.ncard = 0
  · obtain ⟨v, hv⟩ := hH
    exact ⟨H.coe.connectedComponentMk ⟨v, hv⟩, by simp [hH0]⟩
  · have hpos_edge : 0 < H.edgeSet.ncard := Nat.pos_of_ne_zero hH0
    obtain ⟨c', hc'⟩ := exists_connectedComponent_edgeFinset_card_mul_ge hG H.spanningCoe_le
    have hH_card : #H.spanningCoe.edgeFinset = H.edgeSet.ncard := by
      rw [edgeFinset_card, Set.fintypeCard_eq_ncard, H.edgeSet_spanningCoe]
    have hc'_ncard : H.edgeSet.ncard ^ 2 ≤ c'.toSimpleGraph.edgeSet.ncard * #G.edgeFinset := by
      rwa [← hH_card, ← card_edgeFinset_toSimpleGraph_eq_ncard]
    have hc'_pos : 0 < c'.toSimpleGraph.edgeSet.ncard := by
      by_contra! h0
      have hz : c'.toSimpleGraph.edgeSet.ncard = 0 := by omega
      rw [hz, zero_mul] at hc'_ncard
      have : H.edgeSet.ncard = 0 := Nat.eq_zero_of_le_zero (by nlinarith)
      exact hH0 this
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hc'_pos.ne'
    induction e using Sym2.ind with | _ x y =>
      have hadj : H.Adj x.1 y.1 := he
      have hx_verts : x.1 ∈ H.verts := H.edge_vert hadj
      let c : H.coe.ConnectedComponent := H.coe.connectedComponentMk ⟨x.1, hx_verts⟩
      have hx_c' : c' = H.spanningCoe.connectedComponentMk x.1 :=
        ((ConnectedComponent.mem_supp_iff c' x.1).mp x.2).symm
      have hz_coe : ∀ z ∈ c'.supp, ∃ hz : z ∈ H.verts,
          H.coe.connectedComponentMk ⟨z, hz⟩ = c := fun z hz ↦ by
        have hz_c' : c' = H.spanningCoe.connectedComponentMk z :=
          ((ConnectedComponent.mem_supp_iff c' z).mp hz).symm
        obtain ⟨w⟩ := ConnectedComponent.exact (hx_c'.symm.trans hz_c')
        obtain ⟨hzv, hreach⟩ := walk_coe_of_spanningCoe hx_verts w
        exact ⟨hzv, ConnectedComponent.sound hreach.symm⟩
      let f : c'.toSimpleGraph →g c.toSimpleGraph :=
        { toFun := fun ⟨z, hz⟩ ↦ ⟨⟨z, (hz_coe z hz).1⟩, (hz_coe z hz).2⟩
          map_rel' := by rintro ⟨a, ha⟩ ⟨b, hb⟩ hab; exact hab }
      have hinj : Function.Injective f := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
        Subtype.ext (congrArg (fun p ↦ p.1.1) h)
      have hmap_inj : Function.Injective (Sym2.map f) := Sym2.map.injective hinj
      have himg : Sym2.map f '' c'.toSimpleGraph.edgeSet ⊆ c.toSimpleGraph.edgeSet := by
        rintro e' ⟨e'', he'', rfl⟩
        induction e'' using Sym2.ind with | _ a b => exact f.map_adj he''
      have hc_eq : c'.toSimpleGraph.edgeSet.ncard ≤ c.toSimpleGraph.edgeSet.ncard := by
        rw [← Set.ncard_image_of_injective c'.toSimpleGraph.edgeSet hmap_inj]
        exact Set.ncard_le_ncard himg (Set.toFinite _)
      exact ⟨c, hc'_ncard.trans (Nat.mul_le_mul_right _ hc_eq)⟩

end Papers.arxiv_2111_13342
