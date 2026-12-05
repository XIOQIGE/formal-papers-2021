module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shinya Fujita, Sergey Kitaev, Shizuka Sato,
   Li-Da Tong, "On properly ordered coloring of vertices in a vertex-weighted graph",
   arXiv:2102.08432, https://arxiv.org/abs/2102.08432, DOI:
   https://doi.org/10.1007/s11083-021-09554-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08432.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases

/-!
# Longest Path Characterization of the Maximum POC Chromatic Number

This module formalizes Section 2 of Fujita–Kitaev–Sato–Tong (`arXiv:2102.08432`), together with
the introductory four-cycle and chemical-processing examples.

## Main declarations

- `algFColorVal`, `algFColoring`, `algF_theorem`: Algorithm F greedy coloring along a
  nondecreasing weight ordering, proving $\chi_{POC}(G, w) \le \ell(G)$.
- `pathWeight`, `maxPOCColors_eq_longestPathOrder`: the lower bound $\ell(G) \le f(G)$ and
  main equality $f(G) = \ell(G)$.
- `exists_chiPOC_eq_card_iff_exists_isHamiltonian`: a graph admits a weighting with
  $\chi_{POC}(G, w) = |V(G)|$ if and only if $G$ has a Hamiltonian path.
- `c4ExampleGraph`, `chiPOC_c4Example`, `chemExampleGraph`, `chiPOC_chemExample_le`: the
  weighted $C_4$ example (unique 3-color POC) and the 6-stage chemical-processing example.

## Source correspondence

- `main.tex`:
  - Section 1 (Four-cycle example, lines 61–102; Theorem `\ref{better-bound-f}`;
    Hamiltonian-path corollary, line 111; chemical-processing example, line 143).
  - Section 2 (Algorithm F and Theorem `\ref{alg-F-prime-theorem}`, lines 145–180).

## Formalization Notes

In the chemical-processing example (Section 1, line 143), the paper exhibits a valid 5-color POC
`c(A)=1, c(B₁)=2, c(B₂)=c(C₁)=3, c(C₂)=4, c(T)=5` and remarks that it gives the minimum number of
steps; swapping the roles of `B₁, B₂` and `C₁, C₂` (`![0, 2, 1, 3, 2, 3]`) yields a 4-color POC, so
the exact POC chromatic number is `chiPOC chemExampleGraph chemExampleWeight = 4` (both the
validity of the paper's 5-coloring and the exact minimum `4` are proved below).
-/

public section

open Finset Function

namespace Papers.arxiv_2102_08432

section AlgorithmF

variable {V α : Type*}

/-- The 1-indexed greedy color value computed by Algorithm F for the `i`-th vertex `σ i` under a
vertex ordering `σ : Fin (Fintype.card V) ≃ V`. -/
noncomputable def algFColorVal [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) : ℕ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  1 + (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j < i ∧ G.Adj (σ j) (σ i)).sup
    (fun j ↦ if _ : j < i then algFColorVal G σ j else 0)
termination_by i.val

private lemma algFColorVal_eq_one_add_sup [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    algFColorVal G σ i =
      1 + (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j < i ∧ G.Adj (σ j) (σ i)).sup
        (fun j ↦ algFColorVal G σ j) := by
  conv_lhs => rw [algFColorVal]
  congr 1
  refine Finset.sup_congr ?_ fun j hj ↦ ?_
  · ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact dite_eq_left_iff.mpr fun h ↦ absurd hj.1 h

/-- Every vertex receives color value at least `1` in Algorithm F. -/
theorem one_le_algFColorVal [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    1 ≤ algFColorVal G σ i := by
  classical
  rw [algFColorVal_eq_one_add_sup (G := G) σ i]
  exact Nat.le_add_right 1 _

/-- Along an edge `(σ j, σ i)` with `j < i`, Algorithm F assigns a strictly larger color value to
`σ i` than to `σ j`. -/
theorem algFColorVal_lt_of_adj [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {j i : Fin (Fintype.card V)}
    (hji : j < i) (hadj : G.Adj (σ j) (σ i)) :
    algFColorVal G σ j < algFColorVal G σ i := by
  classical
  rw [algFColorVal_eq_one_add_sup (G := G) σ i]
  have hj : j ∈ Finset.univ.filter (fun k : Fin (Fintype.card V) ↦ k < i ∧ G.Adj (σ k) (σ i)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hadj⟩
  have hle : algFColorVal G σ j ≤
      (Finset.univ.filter fun k : Fin (Fintype.card V) ↦ k < i ∧ G.Adj (σ k) (σ i)).sup
        (fun k ↦ algFColorVal G σ k) :=
    Finset.le_sup (f := fun k ↦ algFColorVal G σ k) hj
  omega

/-- Adjacent vertices in distinct positions receive distinct Algorithm F color values. -/
theorem algFColorVal_ne_of_adj [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {j i : Fin (Fintype.card V)}
    (hne : j ≠ i) (hadj : G.Adj (σ j) (σ i)) :
    algFColorVal G σ j ≠ algFColorVal G σ i := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (algFColorVal_lt_of_adj hlt hadj).ne
  · exact (algFColorVal_lt_of_adj hgt hadj.symm).ne'

/-- For every `i`, Algorithm F realizes `algFColorVal G σ i` as the number of vertices of a simple
path ending at `σ i` whose vertices all precede or equal `i` in the ordering `σ`. -/
theorem exists_path_algFColorVal [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    ∃ (u : V) (p : G.Walk u (σ i)),
      p.IsPath ∧ p.support.length = algFColorVal G σ i ∧ ∀ x ∈ p.support, σ.symm x ≤ i := by
  classical
  induction hval : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    subst hval
    let S : Finset (Fin (Fintype.card V)) :=
      Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j < i ∧ G.Adj (σ j) (σ i)
    by_cases hS : S.Nonempty
    · obtain ⟨j, hjS, hmax⟩ := Finset.exists_max_image S (fun k ↦ algFColorVal G σ k) hS
      have hj_mem := (Finset.mem_filter.mp hjS).2
      have hji : j < i := hj_mem.1
      have hadj : G.Adj (σ j) (σ i) := hj_mem.2
      have hsup : S.sup (fun k ↦ algFColorVal G σ k) = algFColorVal G σ j := by
        refine le_antisymm ?_ (Finset.le_sup (f := fun k ↦ algFColorVal G σ k) hjS)
        exact Finset.sup_le fun k hk ↦ hmax k hk
      have hcol : algFColorVal G σ i = algFColorVal G σ j + 1 := by
        rw [algFColorVal_eq_one_add_sup (G := G) σ i]
        change 1 + S.sup (fun k ↦ algFColorVal G σ k) = algFColorVal G σ j + 1
        rw [hsup, Nat.add_comm]
      obtain ⟨u, q, hq, hqlen, hqord⟩ := ih j.val hji j rfl
      have hnotmem : σ i ∉ q.support := by
        intro hmem
        have hle := hqord (σ i) hmem
        rw [σ.symm_apply_apply] at hle
        exact not_lt_of_ge hle hji
      refine ⟨u, q.concat hadj, hq.concat hnotmem hadj, ?_, fun x hx ↦ ?_⟩
      · simp [hqlen, hcol]
      · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact (hqord x hx).trans hji.le
        · rw [σ.symm_apply_apply]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hcol : algFColorVal G σ i = 1 := by
        rw [algFColorVal_eq_one_add_sup (G := G) σ i]
        change 1 + S.sup (fun k ↦ algFColorVal G σ k) = 1
        simp [hS]
      refine ⟨σ i, .nil, .nil, ?_, fun x hx ↦ ?_⟩
      · simp [hcol]
      · simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst hx
        rw [σ.symm_apply_apply]

/-- Every Algorithm F color value is bounded above by `longestPathOrder G`. -/
theorem algFColorVal_le_longestPathOrder [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    algFColorVal G σ i ≤ longestPathOrder G := by
  obtain ⟨u, p, hp, hlen, -⟩ := exists_path_algFColorVal G σ i
  exact hlen ▸ walk_support_length_le_longestPathOrder hp

/-- The `Fin (longestPathOrder G)`-valued coloring produced by Algorithm F along the vertex
ordering `σ`. -/
noncomputable def algFColoring [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) : Fin (longestPathOrder G) :=
  ⟨algFColorVal G σ (σ.symm v) - 1, by
    have h1 : 1 ≤ algFColorVal G σ (σ.symm v) := one_le_algFColorVal G σ (σ.symm v)
    have h2 : algFColorVal G σ (σ.symm v) ≤ longestPathOrder G :=
      algFColorVal_le_longestPathOrder G σ (σ.symm v)
    omega⟩

@[simp]
theorem algFColoring_val [Fintype V] (G : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) :
    (algFColoring G σ v).val = algFColorVal G σ (σ.symm v) - 1 := by rfl

/-- When `σ` orders the vertices in nondecreasing order of weights, `algFColoring G σ` is a
properly ordered coloring of `(G, w)`. -/
theorem isPOC_algFColoring [Fintype V] [LinearOrder α] (G : SimpleGraph V) (w : V → α)
    (σ : Fin (Fintype.card V) ≃ V) (hσ : Monotone (w ∘ σ)) :
    IsPOC G w (algFColoring G σ) := by
  rw [isPOC_iff_proper_and_lt]
  refine ⟨fun u v huv heq ↦ ?_, fun u v huv hlt ↦ ?_⟩
  · have hne : σ.symm u ≠ σ.symm v := fun h ↦ huv.ne (σ.symm.injective h)
    have hadj : G.Adj (σ (σ.symm u)) (σ (σ.symm v)) := by simpa using huv
    have hval_ne := algFColorVal_ne_of_adj hne hadj
    have h1 := one_le_algFColorVal G σ (σ.symm u)
    have h2 := one_le_algFColorVal G σ (σ.symm v)
    have heq' := congrArg Fin.val heq
    simp only [algFColoring_val] at heq'
    omega
  · have hord : σ.symm u < σ.symm v := by
      by_contra hnot
      have hle : σ.symm v ≤ σ.symm u := not_lt.mp hnot
      have hw := hσ hle
      simp only [Function.comp_apply, σ.apply_symm_apply] at hw
      exact not_lt_of_ge hw hlt
    have hadj : G.Adj (σ (σ.symm u)) (σ (σ.symm v)) := by simpa using huv
    have hval_lt := algFColorVal_lt_of_adj hord hadj
    have h1 := one_le_algFColorVal G σ (σ.symm u)
    have h2 := one_le_algFColorVal G σ (σ.symm v)
    change (algFColoring G σ u).val < (algFColoring G σ v).val
    simp only [algFColoring_val]
    omega

private lemma exists_monotone_equiv [Fintype V] [LinearOrder α] (w : V → α) :
    ∃ σ : Fin (Fintype.card V) ≃ V, Monotone (w ∘ σ) := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let p : Equiv.Perm (Fin (Fintype.card V)) := Tuple.sort (fun i ↦ w (e.symm i))
  refine ⟨p.trans e.symm, ?_⟩
  simpa [Function.comp_def] using Tuple.monotone_sort (fun i ↦ w (e.symm i))

/-- Algorithm F yields a `longestPathOrder G`-POC for every finite weighted graph `(G, w)`. -/
theorem algF_pocColorable [Finite V] [LinearOrder α] (G : SimpleGraph V) (w : V → α) :
    POCColorable G w (longestPathOrder G) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := exists_monotone_equiv w
  exact pocColorable_iff.mpr ⟨algFColoring G σ, isPOC_algFColoring G w σ hσ⟩

/-- Theorem (Algorithm F correctness): for every finite weighted graph `(G, w)`,
$\chi_{POC}(G, w) \le \ell(G)$. -/
theorem algF_theorem [Finite V] [LinearOrder α] (G : SimpleGraph V) (w : V → α) :
    chiPOC G w ≤ longestPathOrder G :=
  chiPOC_le (algF_pocColorable G w)

/-- Every finite graph satisfies $f(G) \le \ell(G)$. -/
theorem maxPOCColors_le_longestPathOrder [Finite V] (G : SimpleGraph V) :
    maxPOCColors G ≤ longestPathOrder G := by
  obtain ⟨w, hw⟩ := exists_weight_eq_maxPOCColors G
  exact hw ▸ algF_theorem G w

end AlgorithmF

section LongestPathBound

variable {V : Type*}

/-- Weight function induced by a walk `p`, assigning `r + 1` to the `r`-th vertex of `p.support`
and `0` to vertices outside `p.support`. -/
def pathWeight [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (x : V) : ℕ :=
  if x ∈ p.support then p.support.idxOf x + 1 else 0

/-- Definitional unfolding of `pathWeight`. -/
lemma pathWeight_def [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    pathWeight p = fun x ↦ if x ∈ p.support then p.support.idxOf x + 1 else 0 := by rfl

private lemma pathWeight_apply [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (x : V) :
    pathWeight p x = if x ∈ p.support then p.support.idxOf x + 1 else 0 := by rfl

@[simp]
theorem pathWeight_of_notMem [DecidableEq V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    {x : V} (hx : x ∉ p.support) : pathWeight p x = 0 := by
  rw [pathWeight_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Along a simple path `p`, the `r`-th vertex `p.getVert r` receives weight `r + 1`. -/
theorem pathWeight_getVert [DecidableEq V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {r : ℕ} (hr : r ≤ p.length) :
    pathWeight p (p.getVert r) = r + 1 := by
  have hr' : r < p.support.length := by
    rw [SimpleGraph.Walk.length_support]
    exact Nat.lt_succ_of_le hr
  have hget : p.getVert r = p.support[r] := SimpleGraph.Walk.getVert_eq_support_getElem p hr
  have hmem : p.getVert r ∈ p.support := hget ▸ List.getElem_mem hr'
  rw [pathWeight_apply, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, hget,
    hp.support_nodup.idxOf_getElem]

/-- Any POC of `(G, pathWeight p)` for a simple path `p` requires at least `p.support.length`
colors. -/
theorem length_support_le_of_isPOC_pathWeight [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {θ : ℕ} {c : V → Fin θ}
    (hc : IsPOC G (pathWeight p) c) : p.support.length ≤ θ := by
  have hmono : ∀ r ≤ p.length, r ≤ (c (p.getVert r)).val := by
    intro r
    induction r with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk_lt : k < p.length := Nat.lt_of_succ_le hk
      have hk_le : k ≤ p.length := hk_lt.le
      have hadj : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hk_lt
      have hw : pathWeight p (p.getVert k) < pathWeight p (p.getVert (k + 1)) := by
        rw [pathWeight_getVert hp hk_le, pathWeight_getVert hp hk]
        exact Nat.lt_succ_self _
      have hclt : c (p.getVert k) < c (p.getVert (k + 1)) := hc.lt_of_adj hadj hw
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk_le) hclt)
  have hlen : p.length ≤ (c (p.getVert p.length)).val := hmono p.length le_rfl
  rw [SimpleGraph.Walk.length_support]
  exact Nat.succ_le_of_lt (lt_of_le_of_lt hlen (c (p.getVert p.length)).isLt)

/-- Every simple path `p` in `G` satisfies `p.support.length ≤ chiPOC G (pathWeight p)`. -/
theorem length_support_le_chiPOC_pathWeight [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.support.length ≤ chiPOC G (pathWeight p) := by
  obtain ⟨c, hc⟩ := pocColorable_iff.mp (pocColorable_chiPOC G (pathWeight p))
  exact length_support_le_of_isPOC_pathWeight hp hc

/-- Every finite graph satisfies $\ell(G) \le f(G)$. -/
theorem longestPathOrder_le_maxPOCColors [Finite V] (G : SimpleGraph V) :
    longestPathOrder G ≤ maxPOCColors G := by
  classical
  by_cases hem : IsEmpty V
  · simp
  · have _ : Nonempty V := not_isEmpty_iff.mp hem
    obtain ⟨u, v, p, hp, hlen⟩ := exists_path_eq_longestPathOrder G
    rw [← hlen]
    exact (length_support_le_chiPOC_pathWeight hp).trans (chiPOC_le_maxPOCColors G (pathWeight p))

/-- Main theorem ($f(G) = \ell(G)$): for every finite graph `G`, the maximum POC chromatic number
over all weightings equals the number of vertices of a longest simple path in `G`. -/
theorem maxPOCColors_eq_longestPathOrder [Finite V] (G : SimpleGraph V) :
    maxPOCColors G = longestPathOrder G :=
  le_antisymm (maxPOCColors_le_longestPathOrder G) (longestPathOrder_le_maxPOCColors G)

end LongestPathBound

section HamiltonianPath

/-- A nonempty finite graph admits a weighting `w` with $\chi_{POC}(G, w) = |V(G)|$ if and only
if `G` contains a Hamiltonian path. -/
theorem exists_chiPOC_eq_card_iff_exists_isHamiltonian {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] (G : SimpleGraph V) :
    (∃ w : V → ℕ, chiPOC G w = Fintype.card V) ↔
      ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  constructor
  · rintro ⟨w, hw⟩
    have hcard_le : Fintype.card V ≤ longestPathOrder G := by
      rw [← maxPOCColors_eq_longestPathOrder G, ← hw]
      exact chiPOC_le_maxPOCColors G w
    have hlong_eq : longestPathOrder G = Fintype.card V :=
      le_antisymm (longestPathOrder_le_card G) hcard_le
    obtain ⟨u, v, p, hp, hlen⟩ := exists_path_eq_longestPathOrder G
    refine ⟨u, v, p, SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp, ?_⟩⟩
    have hsup : p.length + 1 = Fintype.card V := by
      rw [← SimpleGraph.Walk.length_support, hlen, hlong_eq]
    omega
  · rintro ⟨u, v, p, hp⟩
    have hlong_eq : longestPathOrder G = Fintype.card V := by
      refine le_antisymm (longestPathOrder_le_card G) ?_
      rw [← hp.length_support]
      exact walk_support_length_le_longestPathOrder hp.isPath
    obtain ⟨w, hw⟩ := exists_weight_eq_maxPOCColors G
    exact ⟨w, hw.trans ((maxPOCColors_eq_longestPathOrder G).trans hlong_eq)⟩

end HamiltonianPath

section ConcreteExamples

/-- The four-cycle $C_4$ on `Fin 4` (`0 - 1 - 2 - 3 - 0`) from the introductory example. -/
def c4ExampleGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.cycleGraph 4

/-- Definitional unfolding of `c4ExampleGraph`. -/
lemma c4ExampleGraph_def : c4ExampleGraph = SimpleGraph.cycleGraph 4 := by rfl

@[simp]
theorem c4ExampleGraph_adj {u v : Fin 4} :
    c4ExampleGraph.Adj u v ↔ u - v = 1 ∨ v - u = 1 := by
  rw [c4ExampleGraph_def, SimpleGraph.cycleGraph_adj]

/-- Vertex weights on `c4ExampleGraph`: `w(0) = 1`, `w(1) = 1`, `w(2) = 3`, `w(3) = 2`. -/
def c4ExampleWeight : Fin 4 → ℕ := ![1, 1, 3, 2]

/-- Definitional unfolding of `c4ExampleWeight`. -/
lemma c4ExampleWeight_def : c4ExampleWeight = ![1, 1, 3, 2] := by rfl

/-- The unique 3-color POC on `(c4ExampleGraph, c4ExampleWeight)` (`0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 1`,
representing colors `1, 2, 3, 2`). -/
def c4ExampleColor : Fin 4 → Fin 3 := ![0, 1, 2, 1]

/-- Definitional unfolding of `c4ExampleColor`. -/
lemma c4ExampleColor_def : c4ExampleColor = ![0, 1, 2, 1] := by rfl

/-- A 3-coloring `c : Fin 4 → Fin 3` is a POC of `(c4ExampleGraph, c4ExampleWeight)` if and only
if `c = ![0, 1, 2, 1]`. -/
theorem isPOC_c4ExampleColor_iff {c : Fin 4 → Fin 3} :
    IsPOC c4ExampleGraph c4ExampleWeight c ↔ c = c4ExampleColor := by
  constructor
  · intro hc
    rw [isPOC_iff_proper_and_lt] at hc
    have h01 : c 0 ≠ c 1 := hc.1 (c4ExampleGraph_adj.mpr (by decide))
    have h03 : c 0 < c 3 := hc.2 (c4ExampleGraph_adj.mpr (by decide)) (by decide)
    have h32 : c 3 < c 2 := hc.2 (c4ExampleGraph_adj.mpr (by decide)) (by decide)
    have h12 : c 1 < c 2 := hc.2 (c4ExampleGraph_adj.mpr (by decide)) (by decide)
    have hc0 : c 0 = 0 := by omega
    have hc3 : c 3 = 1 := by omega
    have hc2 : c 2 = 2 := by omega
    have hc1 : c 1 = 1 := by omega
    ext i
    fin_cases i <;> simp [c4ExampleColor_def, hc0, hc1, hc2, hc3]
  · rintro rfl
    rw [isPOC_iff_proper_and_lt]
    refine ⟨fun u v huv ↦ ?_, fun u v huv hlt ↦ ?_⟩ <;>
      fin_cases u <;> fin_cases v <;> simp_all [c4ExampleWeight_def, c4ExampleColor_def]

/-- The weighted four-cycle example satisfies $\chi_{POC}(C_4, w) = 3$. -/
theorem chiPOC_c4Example : chiPOC c4ExampleGraph c4ExampleWeight = 3 := by
  refine le_antisymm ?_ ?_
  · exact chiPOC_le (pocColorable_iff.mpr
      ⟨c4ExampleColor, isPOC_c4ExampleColor_iff.mpr rfl⟩)
  · rw [le_chiPOC_iff]
    intro l hl hcol
    obtain ⟨c, hc⟩ := pocColorable_iff.mp hcol
    rw [isPOC_iff_proper_and_lt] at hc
    have h03 : c 0 < c 3 := hc.2 (c4ExampleGraph_adj.mpr (by decide)) (by decide)
    have h32 : c 3 < c 2 := hc.2 (c4ExampleGraph_adj.mpr (by decide)) (by decide)
    have h2 : (c 2).val < l := (c 2).isLt
    omega

/-- The 6-stage chemical-processing graph on `Fin 6` (`A=0, B₁=1, B₂=2, C₁=3, C₂=4, T=5`) with
relations `0-1, 0-2, 1-2, 1-3, 2-4, 3-4, 4-5`. -/
def chemExampleGraph : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v : Fin 6 ↦
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
    (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)

/-- Definitional unfolding of `chemExampleGraph`. -/
lemma chemExampleGraph_def :
    chemExampleGraph = SimpleGraph.fromRel fun u v : Fin 6 ↦
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨
      (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) := by rfl

/-- Stage priority weights for the chemical-processing example: `![1, 2, 2, 3, 3, 4]`. -/
def chemExampleWeight : Fin 6 → ℕ := ![1, 2, 2, 3, 3, 4]

/-- Definitional unfolding of `chemExampleWeight`. -/
lemma chemExampleWeight_def : chemExampleWeight = ![1, 2, 2, 3, 3, 4] := by rfl

/-- The 5-color POC `![0, 1, 2, 2, 3, 4]` (colors `1, 2, 3, 3, 4, 5`) for the chemical-processing
example. -/
def chemExampleColor : Fin 6 → Fin 5 := ![0, 1, 2, 2, 3, 4]

/-- Definitional unfolding of `chemExampleColor`. -/
lemma chemExampleColor_def : chemExampleColor = ![0, 1, 2, 2, 3, 4] := by rfl

/-- The 5-coloring `chemExampleColor` is a valid POC of `(chemExampleGraph, chemExampleWeight)`. -/
theorem isPOC_chemExampleColor :
    IsPOC chemExampleGraph chemExampleWeight chemExampleColor := by
  rw [isPOC_iff_proper_and_lt]
  refine ⟨fun u v huv ↦ ?_, fun u v huv hlt ↦ ?_⟩ <;>
    fin_cases u <;> fin_cases v <;>
    simp_all [chemExampleGraph_def, chemExampleWeight_def, chemExampleColor_def]

/-- The chemical-processing example admits a 5-color POC, so $\chi_{POC} \le 5$. -/
theorem chiPOC_chemExample_le : chiPOC chemExampleGraph chemExampleWeight ≤ 5 :=
  chiPOC_le (pocColorable_iff.mpr ⟨chemExampleColor, isPOC_chemExampleColor⟩)

/-- An optimal 4-color POC `![0, 2, 1, 3, 2, 3]` (colors `1, 3, 2, 4, 3, 4`) on the
chemical-processing example. -/
def chemExampleOptColor : Fin 6 → Fin 4 := ![0, 2, 1, 3, 2, 3]

/-- Definitional unfolding of `chemExampleOptColor`. -/
lemma chemExampleOptColor_def : chemExampleOptColor = ![0, 2, 1, 3, 2, 3] := by rfl

/-- `chemExampleOptColor` is a valid 4-color POC of `(chemExampleGraph, chemExampleWeight)`. -/
theorem isPOC_chemExampleOptColor :
    IsPOC chemExampleGraph chemExampleWeight chemExampleOptColor := by
  rw [isPOC_iff_proper_and_lt]
  refine ⟨fun u v huv ↦ ?_, fun u v huv hlt ↦ ?_⟩ <;>
    fin_cases u <;> fin_cases v <;>
    simp_all [chemExampleGraph_def, chemExampleWeight_def, chemExampleOptColor_def]

/-- The exact POC chromatic number of the chemical-processing example is `4`. -/
theorem chiPOC_chemExample : chiPOC chemExampleGraph chemExampleWeight = 4 := by
  refine le_antisymm
    (chiPOC_le (pocColorable_iff.mpr ⟨chemExampleOptColor, isPOC_chemExampleOptColor⟩)) ?_
  rw [le_chiPOC_iff]
  intro l hl hcol
  obtain ⟨c, hc⟩ := pocColorable_iff.mp hcol
  rw [isPOC_iff_proper_and_lt] at hc
  have h01 : c 0 < c 1 := hc.2 (by simp [chemExampleGraph_def]) (by decide)
  have h02 : c 0 < c 2 := hc.2 (by simp [chemExampleGraph_def]) (by decide)
  have h12 : c 1 ≠ c 2 := hc.1 (by simp [chemExampleGraph_def])
  have h13 : c 1 < c 3 := hc.2 (by simp [chemExampleGraph_def]) (by decide)
  have h24 : c 2 < c 4 := hc.2 (by simp [chemExampleGraph_def]) (by decide)
  have h34 : c 3 ≠ c 4 := hc.1 (by simp [chemExampleGraph_def])
  have h45 : c 4 < c 5 := hc.2 (by simp [chemExampleGraph_def]) (by decide)
  have h3lt : (c 3).val < l := (c 3).isLt
  have h5lt : (c 5).val < l := (c 5).isLt
  omega

end ConcreteExamples

end Papers.arxiv_2102_08432
