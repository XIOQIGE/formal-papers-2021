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

import PaperLib.Combinatorics.Digraph.Acyclic

/-!
# Directed Path Characterization of the POC Chromatic Number

This module formalizes the weighted Gallai–Hasse–Roy–Vitaver characterization of the properly
ordered coloring chromatic number $\chi_{POC}(G, w)$ in terms of longest directed paths in good
acyclic orientations from Fujita–Kitaev–Sato–Tong (`arXiv:2102.08432`).

## Main declarations

- `algFPrimeColorVal`, `algFPrimeColoring`: the greedy digraph coloring procedure of Algorithm F'
  along a vertex ordering `σ : Fin (Fintype.card V) ≃ V`.
- `exists_monotone_and_rev_topological_equiv`: every good acyclic orientation `D` of `(G, w)`
  admits a vertex ordering `σ` that is simultaneously weight-nondecreasing (`Monotone (w ∘ σ)`)
  and reverse-topological for `D` (`D.Adj (σ i) (σ j) → j < i`).
- `isPOC_algFPrimeColoring`, `goodAcyclicOrientation_and_chiPOC_le`: repaired Algorithm F'
  correctness and existence/upper-bound duality $\chi_{POC}(G, w) \le \ell'(G, w)$.
- `pocOrientation`, `IsPOC.isGoodAcyclicOrientation_pocOrientation`,
  `exists_goodAcyclicOrientation_longestDirectedPathOrder_le`,
  `minGoodDirectedPathOrder_le_chiPOC`: orientation of a POC from larger to smaller color and the
  converse bound $\ell'(G, w) \le \chi_{POC}(G, w)$.
- `chiPOC_eq_minGoodDirectedPathOrder`: the identity $\chi_{POC}(G, w) = \ell'(G, w)$ for every
  finite weighted graph `(G, w)`.
- `chromaticNumber_le_longestDirectedPathOrder`,
  `exists_isAcyclic_isOrientationOf_chromaticNumber_eq`,
  `chromaticNumber_eq_sInf_longestDirectedPathOrder`: specialization to constant weights recovering
  the classical Gallai–Hasse–Roy–Vitaver theorem.

## Source correspondence

- `main.tex`:
  - Section 1 (Theorem `\ref{main3}` and classical Gallai–Hasse–Roy–Vitaver discussion,
    lines 132–139).
  - Section 4 (Proposition `\ref{p3}`, Algorithm F', Proposition `\ref{new}`, and proof of
    Theorem `\ref{main3}`, lines 311–364).

## Formalization Notes

In Section 4 (`main.tex`, lines 329–349), literal Algorithm F' takes an arbitrary vertex ordering
$V(G) = \{v_1, \ldots, v_n\}$ satisfying $w(v_1) \le \cdots \le w(v_n)$ and sets $c(v_j) = 1$
whenever $N^+(v_j) \cap \{v_1, \ldots, v_{j-1}\} = \emptyset$. When $D$ contains an arc between two
equal-weight vertices $(v_1, v_2)$ ordered with the tail $v_1$ preceding the head $v_2$, literal
Algorithm F' (`algFPrimeColorVal`) assigns color `1` to both endpoints. Selecting a
weight-nondecreasing ordering that also breaks equal-weight ties in reverse-topological order of
$D$ (`exists_monotone_and_rev_topological_equiv`) ensures every arc $(u, v)$ of $D$ has $v$
preceding $u$, so `algFPrimeColoring` yields a valid $\ell'(D)$-POC and both Proposition `\ref{p3}`
and Theorem `\ref{main3}` hold without change to their statements.
-/

public section

namespace Papers.arxiv_2102_08432

open Finset Function Relation

/-! ### Algorithm F' and Proposition `\ref{p3}` -/

section AlgorithmFPrime

variable {V α : Type*}

/-- The 1-indexed greedy color value computed by literal Algorithm F' for the `i`-th vertex `σ i`
of a digraph `D` under a vertex ordering `σ : Fin (Fintype.card V) ≃ V`. -/
noncomputable def algFPrimeColorVal [Fintype V] (D : Digraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) : ℕ :=
  let _ : DecidableRel D.Adj := Classical.decRel D.Adj
  1 + (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j < i ∧ D.Adj (σ i) (σ j)).sup
    (fun j ↦ if _ : j < i then algFPrimeColorVal D σ j else 0)
termination_by i.val

/-- Unfolding equation for `algFPrimeColorVal` in terms of the supremum over earlier out-neighbors
of `σ i` in `D`. -/
theorem algFPrimeColorVal_eq_one_add_sup [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    algFPrimeColorVal D σ i =
      1 + (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j < i ∧ D.Adj (σ i) (σ j)).sup
        (fun j ↦ algFPrimeColorVal D σ j) := by
  conv_lhs => rw [algFPrimeColorVal]
  congr 1
  refine Finset.sup_congr ?_ fun j hj ↦ ?_
  · ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact dite_eq_left_iff.mpr fun h ↦ absurd hj.1 h

/-- When `σ i` has no out-neighbor in `D` appearing earlier in `σ`, Algorithm F' assigns color
value `1` to `σ i`. -/
theorem algFPrimeColorVal_eq_one_of_forall_not_adj [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} {i : Fin (Fintype.card V)}
    (h : ∀ j < i, ¬ D.Adj (σ i) (σ j)) :
    algFPrimeColorVal D σ i = 1 := by
  classical
  rw [algFPrimeColorVal_eq_one_add_sup D σ i]
  have hempty :
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j < i ∧ D.Adj (σ i) (σ j)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun j _ hj ↦ h j hj.1 hj.2
  simp [hempty]

/-- Step 1 of Algorithm F': the initial vertex in `σ` receives color value `1`. -/
theorem algFPrimeColorVal_eq_one_of_val_eq_zero [Fintype V] (D : Digraph V)
    (σ : Fin (Fintype.card V) ≃ V) {i : Fin (Fintype.card V)} (hi : i.val = 0) :
    algFPrimeColorVal D σ i = 1 :=
  algFPrimeColorVal_eq_one_of_forall_not_adj fun j hj ↦ by change j.val < i.val at hj; omega

/-- Every vertex receives color value at least `1` in Algorithm F'. -/
theorem one_le_algFPrimeColorVal [Fintype V] (D : Digraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) : 1 ≤ algFPrimeColorVal D σ i := by
  classical
  rw [algFPrimeColorVal_eq_one_add_sup D σ i]
  exact Nat.le_add_right 1 _

/-- Whenever `j < i` and `(σ i, σ j)` is an arc of `D`, Algorithm F' assigns a strictly larger
color value to `σ i` than to `σ j`. -/
theorem algFPrimeColorVal_lt_of_adj [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} {j i : Fin (Fintype.card V)}
    (hji : j < i) (hadj : D.Adj (σ i) (σ j)) :
    algFPrimeColorVal D σ j < algFPrimeColorVal D σ i := by
  classical
  rw [algFPrimeColorVal_eq_one_add_sup D σ i]
  have hle : algFPrimeColorVal D σ j ≤
      (Finset.univ.filter fun k : Fin (Fintype.card V) ↦ k < i ∧ D.Adj (σ i) (σ k)).sup
        (fun k ↦ algFPrimeColorVal D σ k) :=
    Finset.le_sup (f := fun k ↦ algFPrimeColorVal D σ k)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hadj⟩)
  omega

/-- For every `i`, Algorithm F' realizes `algFPrimeColorVal D σ i` as the number of vertices of a
directed path in `D` starting at `σ i` whose vertices all have `σ`-index at most `i`. -/
theorem exists_directedPath_algFPrimeColorVal [Fintype V] (D : Digraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    ∃ P : List V,
      D.IsDirectedPath P ∧ P.head? = some (σ i) ∧ P.length = algFPrimeColorVal D σ i ∧
        ∀ x ∈ P, σ.symm x ≤ i := by
  classical
  induction hval : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    subst hval
    let S : Finset (Fin (Fintype.card V)) :=
      Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j < i ∧ D.Adj (σ i) (σ j)
    by_cases hS : S.Nonempty
    · obtain ⟨j, hjS, hmax⟩ := Finset.exists_max_image S (fun k ↦ algFPrimeColorVal D σ k) hS
      have hj_mem := (Finset.mem_filter.mp hjS).2
      have hji : j < i := hj_mem.1
      have hadj : D.Adj (σ i) (σ j) := hj_mem.2
      have hsup : S.sup (fun k ↦ algFPrimeColorVal D σ k) = algFPrimeColorVal D σ j := by
        refine le_antisymm ?_ (Finset.le_sup (f := fun k ↦ algFPrimeColorVal D σ k) hjS)
        exact Finset.sup_le fun k hk ↦ hmax k hk
      have hcol : algFPrimeColorVal D σ i = algFPrimeColorVal D σ j + 1 := by
        rw [algFPrimeColorVal_eq_one_add_sup D σ i]
        change 1 + S.sup (fun k ↦ algFPrimeColorVal D σ k) = algFPrimeColorVal D σ j + 1
        rw [hsup, Nat.add_comm]
      obtain ⟨Q, hQ, hQhead, hQlen, hQord⟩ := ih j.val hji j rfl
      cases Q with
      | nil => simp at hQhead
      | cons q₀ qs =>
        have hq₀ : q₀ = σ j := by simpa using hQhead
        subst hq₀
        have hnotmem : σ i ∉ σ j :: qs := by
          intro hmem
          have hle := hQord (σ i) hmem
          rw [σ.symm_apply_apply] at hle
          exact not_lt_of_ge hle hji
        refine ⟨σ i :: σ j :: qs, ?_, rfl, ?_, fun x hx ↦ ?_⟩
        · rw [Digraph.isDirectedPath_iff]
          exact ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hnotmem, hQ.nodup⟩,
            List.isChain_cons_cons.mpr ⟨hadj, hQ.isChain⟩⟩
        · simp only [List.length_cons] at hQlen ⊢
          omega
        · rcases List.mem_cons.mp hx with rfl | hx'
          · rw [σ.symm_apply_apply]
          · exact (hQord x hx').trans hji.le
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hcol : algFPrimeColorVal D σ i = 1 := by
        rw [algFPrimeColorVal_eq_one_add_sup D σ i]
        change 1 + S.sup (fun k ↦ algFPrimeColorVal D σ k) = 1
        simp [hS]
      refine ⟨[σ i], D.isDirectedPath_singleton (σ i), rfl, by simp [hcol], fun x hx ↦ ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx
      rw [σ.symm_apply_apply]

/-- Every Algorithm F' color value is bounded above by `longestDirectedPathOrder D`. -/
theorem algFPrimeColorVal_le_longestDirectedPathOrder [Fintype V] (D : Digraph V)
    (σ : Fin (Fintype.card V) ≃ V) (i : Fin (Fintype.card V)) :
    algFPrimeColorVal D σ i ≤ longestDirectedPathOrder D := by
  obtain ⟨P, hP, -, hlen, -⟩ := exists_directedPath_algFPrimeColorVal D σ i
  exact hlen ▸ directedPath_length_le_longestDirectedPathOrder hP

/-- The `Fin (longestDirectedPathOrder D)`-valued coloring produced by Algorithm F' along the
vertex ordering `σ`. -/
noncomputable def algFPrimeColoring [Fintype V] (D : Digraph V)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) : Fin (longestDirectedPathOrder D) :=
  ⟨algFPrimeColorVal D σ (σ.symm v) - 1, by
    have h1 : 1 ≤ algFPrimeColorVal D σ (σ.symm v) := one_le_algFPrimeColorVal D σ (σ.symm v)
    have h2 : algFPrimeColorVal D σ (σ.symm v) ≤ longestDirectedPathOrder D :=
      algFPrimeColorVal_le_longestDirectedPathOrder D σ (σ.symm v)
    omega⟩

/-- Definitional unfolding of `algFPrimeColoring`. -/
lemma algFPrimeColoring_def [Fintype V] (D : Digraph V)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) :
    algFPrimeColoring D σ v =
      ⟨algFPrimeColorVal D σ (σ.symm v) - 1, by
        have h1 := one_le_algFPrimeColorVal D σ (σ.symm v)
        have h2 := algFPrimeColorVal_le_longestDirectedPathOrder D σ (σ.symm v)
        omega⟩ := by rfl

/-- The underlying `ℕ` value of `algFPrimeColoring D σ v` is
`algFPrimeColorVal D σ (σ.symm v) - 1`. -/
@[simp]
theorem algFPrimeColoring_val [Fintype V] (D : Digraph V)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) :
    (algFPrimeColoring D σ v).val = algFPrimeColorVal D σ (σ.symm v) - 1 := by rfl

/-- When `σ` is a reverse-topological ordering of `D`, every arc `(u, v)` of `D` strictly decreases
`algFPrimeColorVal` from `u` to `v`. -/
theorem algFPrimeColorVal_lt_of_rev_topological [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ ⦃j i : Fin (Fintype.card V)⦄, D.Adj (σ i) (σ j) → j < i)
    {u v : V} (hadj : D.Adj u v) :
    algFPrimeColorVal D σ (σ.symm v) < algFPrimeColorVal D σ (σ.symm u) := by
  have hadj' : D.Adj (σ (σ.symm u)) (σ (σ.symm v)) := by simpa using hadj
  exact algFPrimeColorVal_lt_of_adj (hσ hadj') hadj'

/-- When `σ` is a reverse-topological ordering of `D`, every arc `(u, v)` of `D` strictly decreases
`algFPrimeColoring D σ` from `u` to `v`. -/
theorem algFPrimeColoring_lt_of_rev_topological [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V}
    (hσ : ∀ ⦃j i : Fin (Fintype.card V)⦄, D.Adj (σ i) (σ j) → j < i)
    {u v : V} (hadj : D.Adj u v) :
    algFPrimeColoring D σ v < algFPrimeColoring D σ u := by
  have hlt := algFPrimeColorVal_lt_of_rev_topological hσ hadj
  have h1 := one_le_algFPrimeColorVal D σ (σ.symm v)
  have h2 := one_le_algFPrimeColorVal D σ (σ.symm u)
  change (algFPrimeColoring D σ v).val < (algFPrimeColoring D σ u).val
  simp only [algFPrimeColoring_val]
  omega

/-- Every good acyclic orientation `D` of `(G, w)` admits a vertex ordering
`σ : Fin (Fintype.card V) ≃ V` that is simultaneously nondecreasing with respect to `w` and
reverse-topological with respect to `D`. -/
theorem exists_monotone_and_rev_topological_equiv [Fintype V] [LinearOrder α]
    {G : SimpleGraph V} {w : V → α} {D : Digraph V}
    (hD : IsGoodAcyclicOrientation G w D) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      Monotone (w ∘ σ) ∧ ∀ ⦃j i : Fin (Fintype.card V)⦄, D.Adj (σ i) (σ j) → j < i := by
  obtain ⟨-, hacyc, hgood⟩ := isGoodAcyclicOrientation_iff.mp hD
  let D' : Digraph V := ⟨fun x y ↦ w x < w y ∨ (w x = w y ∧ D.Adj y x)⟩
  have hreach : ∀ {x y : V}, TransGen D'.Adj x y →
      w x < w y ∨ (w x = w y ∧ TransGen D.reverse.Adj x y) := by
    intro x y hxy
    induction hxy with
    | single h =>
      rcases h with hlt | ⟨heq, hadj⟩
      · exact .inl hlt
      · exact .inr ⟨heq, .single ((D.reverse_adj _ _).mpr hadj)⟩
    | tail _ h ih =>
      rcases ih with hlt1 | ⟨heq1, htr1⟩ <;> rcases h with hlt2 | ⟨heq2, hadj2⟩
      · exact .inl (hlt1.trans hlt2)
      · exact .inl (heq2 ▸ hlt1)
      · exact .inl (heq1.symm ▸ hlt2)
      · exact .inr ⟨heq1.trans heq2, htr1.tail ((D.reverse_adj _ _).mpr hadj2)⟩
  have hD'_acyc : D'.IsAcyclic := by
    rw [Digraph.isAcyclic_iff]
    intro v hvv
    rcases hreach hvv with hlt | ⟨-, htr⟩
    · exact lt_irrefl (w v) hlt
    · exact hacyc.reverse.not_transGen_self v htr
  obtain ⟨τ, hτ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD'_acyc
  refine ⟨τ.symm, ?_, ?_⟩
  · intro j i hji
    simp only [Function.comp_apply]
    by_contra hnot
    have hlt : w (τ.symm i) < w (τ.symm j) := not_le.mp hnot
    have hτ_lt : τ (τ.symm i) < τ (τ.symm j) := hτ (.inl hlt)
    simp only [τ.apply_symm_apply] at hτ_lt
    exact not_lt_of_ge hji hτ_lt
  · intro j i hadj
    have hw : w (τ.symm j) ≤ w (τ.symm i) := hgood hadj
    have hD'_adj : D'.Adj (τ.symm j) (τ.symm i) := by
      rcases lt_or_eq_of_le hw with hlt | heq
      · exact .inl hlt
      · exact .inr ⟨heq, hadj⟩
    simpa only [τ.apply_symm_apply] using hτ hD'_adj

/-- When `D` is a good acyclic orientation of `(G, w)` and `σ` is a reverse-topological ordering of
`D`, `algFPrimeColoring D σ` is a properly ordered coloring of `(G, w)`. -/
theorem isPOC_algFPrimeColoring [Fintype V] [LinearOrder α]
    {G : SimpleGraph V} {w : V → α} {D : Digraph V}
    (hD : IsGoodAcyclicOrientation G w D) (σ : Fin (Fintype.card V) ≃ V)
    (hσ : ∀ ⦃j i : Fin (Fintype.card V)⦄, D.Adj (σ i) (σ j) → j < i) :
    IsPOC G w (algFPrimeColoring D σ) := by
  obtain ⟨horient, -, hgood⟩ := isGoodAcyclicOrientation_iff.mp hD
  rw [isPOC_iff]
  intro u v huv
  rcases horient.adj_or_adj_of_adj huv with hadj | hadj
  · exact ⟨fun _ ↦ algFPrimeColoring_lt_of_rev_topological hσ hadj,
      fun _ ↦ (algFPrimeColoring_lt_of_rev_topological hσ hadj).ne'⟩
  · exact ⟨fun hw ↦ absurd (hgood hadj) (not_le_of_gt hw),
      fun _ ↦ (algFPrimeColoring_lt_of_rev_topological hσ hadj).ne⟩

/-- Every good acyclic orientation `D` of a finite weighted graph `(G, w)` yields a
`longestDirectedPathOrder D`-POC of `(G, w)` via Algorithm F'. -/
theorem pocColorable_longestDirectedPathOrder [Finite V] [LinearOrder α]
    {G : SimpleGraph V} {w : V → α} {D : Digraph V}
    (hD : IsGoodAcyclicOrientation G w D) :
    POCColorable G w (longestDirectedPathOrder D) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, -, hσ⟩ := exists_monotone_and_rev_topological_equiv hD
  exact pocColorable_iff.mpr ⟨algFPrimeColoring D σ, isPOC_algFPrimeColoring hD σ hσ⟩

/-- For every good acyclic orientation `D` of a finite weighted graph `(G, w)`,
$\chi_{POC}(G, w) \le \ell'(D)$. -/
theorem chiPOC_le_longestDirectedPathOrder [Finite V] [LinearOrder α]
    {G : SimpleGraph V} {w : V → α} {D : Digraph V}
    (hD : IsGoodAcyclicOrientation G w D) :
    chiPOC G w ≤ longestDirectedPathOrder D :=
  chiPOC_le (pocColorable_longestDirectedPathOrder hD)

/-- Every finite weighted graph `(G, w)` satisfies $\chi_{POC}(G, w) \le \ell'(G, w)$. -/
theorem chiPOC_le_minGoodDirectedPathOrder [Finite V] [LinearOrder α]
    (G : SimpleGraph V) (w : V → α) :
    chiPOC G w ≤ minGoodDirectedPathOrder G w := by
  obtain ⟨D, hD, heq⟩ := exists_goodAcyclicOrientation_eq_minGoodDirectedPathOrder G w
  exact heq ▸ chiPOC_le_longestDirectedPathOrder hD

/-- Every finite weighted graph `(G, w)` admits a good acyclic orientation and satisfies
$\chi_{POC}(G, w) \le \ell'(G, w)$. -/
theorem goodAcyclicOrientation_and_chiPOC_le [Finite V] [LinearOrder α]
    (G : SimpleGraph V) (w : V → α) :
    (∃ D : Digraph V, IsGoodAcyclicOrientation G w D) ∧
      chiPOC G w ≤ minGoodDirectedPathOrder G w :=
  ⟨exists_isGoodAcyclicOrientation G w, chiPOC_le_minGoodDirectedPathOrder G w⟩

end AlgorithmFPrime

/-! ### Coloring-Induced Orientations and Proposition `\ref{new}` -/

section PocOrientation

variable {V α β : Type*}

/-- The digraph obtained from `G` and a vertex coloring `c` by directing each edge `{u, v}` of `G`
from the vertex of larger color to the vertex of smaller color (`c v < c u`). -/
def pocOrientation [LT β] (G : SimpleGraph V) (c : V → β) : Digraph V :=
  ⟨fun u v ↦ G.Adj u v ∧ c v < c u⟩

/-- Definitional unfolding of `pocOrientation`. -/
lemma pocOrientation_def [LT β] (G : SimpleGraph V) (c : V → β) :
    pocOrientation G c = ⟨fun u v ↦ G.Adj u v ∧ c v < c u⟩ := by rfl

/-- Adjacency characterization for `pocOrientation G c`. -/
@[simp, grind =]
theorem pocOrientation_adj [LT β] (G : SimpleGraph V) (c : V → β) (u v : V) :
    (pocOrientation G c).Adj u v ↔ G.Adj u v ∧ c v < c u := by rfl

/-- For any coloring `c` into a preorder, `pocOrientation G c` is acyclic because colors strictly
decrease along every directed arc. -/
theorem isAcyclic_pocOrientation [Preorder β] (G : SimpleGraph V) (c : V → β) :
    (pocOrientation G c).IsAcyclic := by
  have hdesc : ∀ {x y : V}, TransGen (pocOrientation G c).Adj x y → c y < c x := by
    intro x y hxy
    induction hxy with
    | single h => exact (pocOrientation_adj G c _ _).mp h |>.2
    | tail _ h ih => exact ((pocOrientation_adj G c _ _).mp h).2.trans ih
  rw [Digraph.isAcyclic_iff]
  exact fun v hvv ↦ lt_irrefl (c v) (hdesc hvv)

/-- When `c` is a POC on `(G, w)` with linearly ordered weights and colors, `pocOrientation G c` is
an orientation of `G`. -/
theorem IsPOC.isOrientationOf_pocOrientation [LinearOrder α] [LinearOrder β]
    {G : SimpleGraph V} {w : V → α} {c : V → β} (hc : IsPOC G w c) :
    (pocOrientation G c).IsOrientationOf G := by
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [Digraph.inf_adj, Digraph.reverse_adj, pocOrientation_adj, Digraph.bot_adj,
      iff_false, not_and]
    exact fun h1 _ h2 ↦ lt_asymm h1.2 h2
  · ext u v
    simp only [Digraph.sup_adj, Digraph.reverse_adj, pocOrientation_adj, SimpleGraph.toDigraph_adj]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun huv ↦ ?_⟩
    rcases lt_or_gt_of_ne (hc.ne_of_adj huv) with hlt | hgt
    · exact .inr ⟨huv.symm, hlt⟩
    · exact .inl ⟨huv, hgt⟩

/-- Orienting edges of `G` from larger to smaller color under a POC `c` produces a good acyclic
orientation of `(G, w)`. -/
theorem IsPOC.isGoodAcyclicOrientation_pocOrientation [LinearOrder α] [LinearOrder β]
    {G : SimpleGraph V} {w : V → α} {c : V → β} (hc : IsPOC G w c) :
    IsGoodAcyclicOrientation G w (pocOrientation G c) := by
  rw [isGoodAcyclicOrientation_iff]
  refine ⟨hc.isOrientationOf_pocOrientation, isAcyclic_pocOrientation G c, fun u v hadj ↦ ?_⟩
  obtain ⟨huv, hcol⟩ := (pocOrientation_adj G c u v).mp hadj
  by_contra hnot
  exact lt_asymm hcol (hc.lt_of_adj huv (not_le.mp hnot))

private lemma nodup_map_of_isChain_gt {θ : ℕ} {c : V → Fin θ} :
    ∀ {L : List V}, L.IsChain (fun u v ↦ c v < c u) →
      (∀ u xs, L = u :: xs → ∀ z ∈ xs, c z < c u) ∧ (L.map c).Nodup
  | [], _ => ⟨by simp, List.nodup_nil⟩
  | [_], _ => ⟨by simp, List.nodup_singleton _⟩
  | u :: v :: ys, hch => by
    obtain ⟨hvu, hch'⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨hhead, hnd⟩ := nodup_map_of_isChain_gt hch'
    have hlt : ∀ z ∈ v :: ys, c z < c u := fun z hz ↦
      (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hvu) fun hzy ↦ (hhead v ys rfl z hzy).trans hvu
    refine ⟨fun u' xs' heq z hz ↦ ?_, List.nodup_cons.mpr ⟨fun hm ↦ ?_, hnd⟩⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj heq
      exact hlt z hz
    · obtain ⟨z, hz, hcz⟩ := List.mem_map.mp hm
      exact (hlt z hz).ne hcz

/-- Every directed path in `pocOrientation G c` for `c : V → Fin θ` has at most `θ` vertices. -/
theorem directedPath_length_pocOrientation_le {G : SimpleGraph V} {θ : ℕ} {c : V → Fin θ}
    {P : List V} (hP : (pocOrientation G c).IsDirectedPath P) :
    P.length ≤ θ := by
  have hch : P.IsChain (fun u v ↦ c v < c u) :=
    hP.isChain.imp fun _ _ h ↦ ((pocOrientation_adj G c _ _).mp h).2
  have hnd : (P.map c).Nodup := (nodup_map_of_isChain_gt hch).2
  have hlen : (P.map c).length ≤ Fintype.card (Fin θ) := hnd.length_le_card
  simpa only [List.length_map, Fintype.card_fin] using hlen

/-- For any `θ`-coloring `c : V → Fin θ` on a finite vertex type,
`longestDirectedPathOrder (pocOrientation G c) ≤ θ`. -/
theorem longestDirectedPathOrder_pocOrientation_le [Finite V] (G : SimpleGraph V) {θ : ℕ}
    (c : V → Fin θ) :
    longestDirectedPathOrder (pocOrientation G c) ≤ θ := by
  rcases isEmpty_or_nonempty V with hem | hne
  · simp [longestDirectedPathOrder_of_isEmpty]
  · obtain ⟨P, hP, hlen⟩ := exists_directedPath_eq_longestDirectedPathOrder (pocOrientation G c)
    exact hlen ▸ directedPath_length_pocOrientation_le hP

/-- Given a POC `c : V → Fin θ` on a finite weighted graph `(G, w)`, there exists a good acyclic
orientation `D` of `(G, w)` satisfying $\ell'(D) \le \theta$. -/
theorem exists_goodAcyclicOrientation_longestDirectedPathOrder_le [Finite V] [LinearOrder α]
    {G : SimpleGraph V} {w : V → α} {θ : ℕ} {c : V → Fin θ} (hc : IsPOC G w c) :
    ∃ D : Digraph V, IsGoodAcyclicOrientation G w D ∧ longestDirectedPathOrder D ≤ θ :=
  ⟨pocOrientation G c, hc.isGoodAcyclicOrientation_pocOrientation,
    longestDirectedPathOrder_pocOrientation_le G c⟩

/-- Any `θ`-color POC on a finite weighted graph `(G, w)` witnesses
`minGoodDirectedPathOrder G w ≤ θ`. -/
theorem minGoodDirectedPathOrder_le_of_isPOC [Finite V] [LinearOrder α]
    {G : SimpleGraph V} {w : V → α} {θ : ℕ} {c : V → Fin θ} (hc : IsPOC G w c) :
    minGoodDirectedPathOrder G w ≤ θ := by
  obtain ⟨D, hD, hle⟩ := exists_goodAcyclicOrientation_longestDirectedPathOrder_le hc
  exact (minGoodDirectedPathOrder_le hD).trans hle

/-- Every finite weighted graph `(G, w)` satisfies $\ell'(G, w) \le \chi_{POC}(G, w)$. -/
theorem minGoodDirectedPathOrder_le_chiPOC [Finite V] [LinearOrder α]
    (G : SimpleGraph V) (w : V → α) :
    minGoodDirectedPathOrder G w ≤ chiPOC G w := by
  obtain ⟨c, hc⟩ := pocColorable_iff.mp (pocColorable_chiPOC G w)
  exact minGoodDirectedPathOrder_le_of_isPOC hc

end PocOrientation

/-! ### Theorem `\ref{main3}` and Classical Gallai–Hasse–Roy–Vitaver Specialization -/

section MainTheorem3

variable {V α : Type*}

/-- For every finite vertex-weighted simple graph `(G, w)`, the POC chromatic number equals the
minimum longest directed path order over all good acyclic orientations:
$\chi_{POC}(G, w) = \ell'(G, w)$. -/
theorem chiPOC_eq_minGoodDirectedPathOrder [Finite V] [LinearOrder α]
    (G : SimpleGraph V) (w : V → α) :
    chiPOC G w = minGoodDirectedPathOrder G w :=
  le_antisymm (chiPOC_le_minGoodDirectedPathOrder G w) (minGoodDirectedPathOrder_le_chiPOC G w)

/-- Every finite weighted graph `(G, w)` admits a good acyclic orientation `D` attaining
`longestDirectedPathOrder D = chiPOC G w`. -/
theorem exists_goodAcyclicOrientation_longestDirectedPathOrder_eq_chiPOC [Finite V] [LinearOrder α]
    (G : SimpleGraph V) (w : V → α) :
    ∃ D : Digraph V, IsGoodAcyclicOrientation G w D ∧
      longestDirectedPathOrder D = chiPOC G w := by
  obtain ⟨D, hD, heq⟩ := exists_goodAcyclicOrientation_eq_minGoodDirectedPathOrder G w
  exact ⟨D, hD, heq.trans (chiPOC_eq_minGoodDirectedPathOrder G w).symm⟩

/-- Under a constant weight function, a digraph `D` is a good acyclic orientation of `(G, w)` if
and only if `D` is an acyclic orientation of `G`. -/
theorem isGoodAcyclicOrientation_const_iff [Preorder α] {G : SimpleGraph V} (a : α)
    {D : Digraph V} :
    IsGoodAcyclicOrientation G (fun _ ↦ a) D ↔ D.IsOrientationOf G ∧ D.IsAcyclic := by
  simp [isGoodAcyclicOrientation_iff]

/-- Under a constant weight function, `minGoodDirectedPathOrder` equals the minimum of
`longestDirectedPathOrder` over all acyclic orientations of `G`. -/
theorem minGoodDirectedPathOrder_const [Preorder α] (G : SimpleGraph V) (a : α) :
    minGoodDirectedPathOrder G (fun _ ↦ a) =
      sInf {n : ℕ | ∃ D : Digraph V,
        D.IsOrientationOf G ∧ D.IsAcyclic ∧ longestDirectedPathOrder D = n} := by
  simp only [minGoodDirectedPathOrder_def, isGoodAcyclicOrientation_const_iff, and_assoc]

/-- Classical Gallai–Hasse–Roy–Vitaver upper bound: for any orientation `D` of a finite simple
graph `G`, the chromatic number of `G` is at most `longestDirectedPathOrder D`. -/
theorem chromaticNumber_le_longestDirectedPathOrder [Finite V] {G : SimpleGraph V}
    {D : Digraph V} (hD : D.IsOrientationOf G) :
    G.chromaticNumber ≤ (longestDirectedPathOrder D : ℕ∞) := by
  have hcol : G.Colorable (longestDirectedPathOrder D) := by
    rw [SimpleGraph.colorable_iff_exists_isOrientationOf_forall_isPath_length_lt]
    refine ⟨D, hD, fun u v p hp ↦ ?_⟩
    have hdir : D.IsDirectedPath p.vertices :=
      isDirectedPath_iff_exists_arrowWalk.mpr ⟨u, v, p, hp, rfl⟩
    have hle : p.vertices.length ≤ longestDirectedPathOrder D :=
      directedPath_length_le_longestDirectedPathOrder hdir
    have hvlen : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p
    omega
  exact hcol.chromaticNumber_le

/-- Classical Gallai–Hasse–Roy–Vitaver attainment: every finite simple graph `G` admits an acyclic
orientation `D` whose longest directed path order equals `G.chromaticNumber`. -/
theorem exists_isAcyclic_isOrientationOf_chromaticNumber_eq [Finite V] (G : SimpleGraph V) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsAcyclic ∧
      G.chromaticNumber = (longestDirectedPathOrder D : ℕ∞) := by
  obtain ⟨D, hD, heq⟩ :=
    exists_goodAcyclicOrientation_longestDirectedPathOrder_eq_chiPOC G (fun _ ↦ (0 : ℕ))
  obtain ⟨horient, hacyc⟩ := (isGoodAcyclicOrientation_const_iff (0 : ℕ)).mp hD
  exact ⟨D, horient, hacyc, by rw [← chiPOC_eq_chromaticNumber_of_const G (0 : ℕ), heq]⟩

/-- Classical Gallai–Hasse–Roy–Vitaver characterization deduced from the constant-weight
specialization of `chiPOC_eq_minGoodDirectedPathOrder`. -/
theorem chromaticNumber_eq_sInf_longestDirectedPathOrder [Finite V] (G : SimpleGraph V) :
    G.chromaticNumber =
      ((sInf {n : ℕ | ∃ D : Digraph V,
        D.IsOrientationOf G ∧ D.IsAcyclic ∧ longestDirectedPathOrder D = n} : ℕ) : ℕ∞) := by
  rw [← chiPOC_eq_chromaticNumber_of_const G (0 : ℕ),
    chiPOC_eq_minGoodDirectedPathOrder G (fun _ ↦ (0 : ℕ)),
    minGoodDirectedPathOrder_const G (0 : ℕ)]

end MainTheorem3

end Papers.arxiv_2102_08432
