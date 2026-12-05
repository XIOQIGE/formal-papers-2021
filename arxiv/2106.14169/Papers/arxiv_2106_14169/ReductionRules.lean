module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Manne, Geevarghese Philip, Saket
   Saurabh, Prafullkumar Tale, "$\alpha$-approximate Reductions: a Novel Source of Heuristics
   for Better Approximation Algorithms", arXiv:2106.14169, https://arxiv.org/abs/2106.14169.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14169.Preliminaries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# $\alpha$-Approximate Reduction Rules for Generalized Dominating Set

This module formalizes the combinatorial reduction rules, solution-lifting algorithms, and
approximation-safety lemmas of Section 3 (`sec:lossy`, `main.tex:656-820`) of Manne, Philip,
Saurabh, and Tale (`arXiv:2106.14169`), together with the three-stage approximation guarantees of
`Exp-AA` and `Exp-LA` (`main.tex:1002-1023`):

* Objective functions `dsValueCapped` (`DS(G(V_b, V_r), k, S)`, `main.tex:666`) and `dsValue`
  (`DS(G(V_b, V_r), S)`, `main.tex:676-684`), plus minimum solution sizes `dsOpt` and
  `dsOptCapped`.
* **Reduction Rule 3.1** (`rr:isolated`, `main.tex:692-696`), **Solution Lifting Algorithm 3.1**
  (`sl:isolated`, `main.tex:698-700`), and **Lemma 3.1** (`main.tex:702-721`): moving isolated
  blue vertices to red is a strict `1`-approximate reduction rule.
* **Reduction Rule 3.2** (`rr:pendant`, `main.tex:724-729`), **Solution Lifting Algorithm 3.2**
  (`sl:pendant`, `main.tex:731-735`), and **Lemma 3.2** (`main.tex:737-757`): moving the closed
  neighborhood of the unique neighbor of a blue pendant vertex to red is a strict `1`-approximate
  reduction rule, and chaining Reduction Rules 3.1 and 3.2 preserves strict `1`-approximateness.
* **Reduction Rule 3.3** (`rr:d-deg`, `main.tex:773-786`), **Solution Lifting Algorithm 3.3**
  (`sl:d-deg`, `main.tex:788-790`), and **Lemma 3.4** (`lemma:d-deg-safe`, `main.tex:792-820`):
  given `X ⊆ V_b` and an injective witness `ψ : X → V_b \ X` satisfying Properties 1–3, moving
  `N[X] ∩ V_b` to `V_r` with lifting `S' ↦ S' ∪ X` is a `2`-approximate reduction rule.
* Second-neighborhood degree sum `secondNeighborhoodSum` (`scd_nbr(v)`, `main.tex:841-844`) and
  exact 2-walk / closed 2-neighborhood cardinality bounds.

## Main definitions

* `Papers.arxiv_2106_14169.dsValueCapped`, `Papers.arxiv_2106_14169.dsValue`,
  `Papers.arxiv_2106_14169.dsOpt`, `Papers.arxiv_2106_14169.dsOptCapped`.
* `Papers.arxiv_2106_14169.isolatedBlue`, `Papers.arxiv_2106_14169.reduceIsolated`,
  `Papers.arxiv_2106_14169.liftIsolated`.
* `Papers.arxiv_2106_14169.reducePendant`, `Papers.arxiv_2106_14169.liftPendant`,
  `Papers.arxiv_2106_14169.IsPendantChain`.
* `Papers.arxiv_2106_14169.IsValidDDegWitness`, `Papers.arxiv_2106_14169.reduceDDeg`,
  `Papers.arxiv_2106_14169.liftDDeg`.
* `Papers.arxiv_2106_14169.secondNeighborhoodSum`.

## Main results

* `Papers.arxiv_2106_14169.lemma_isolated_strict_one_approx`,
  `Papers.arxiv_2106_14169.lemma_isolated_strict_one_approx_real`,
  `Papers.arxiv_2106_14169.lemma_isolated_strict_one_approx_capped`: Lemma 3.1.
* `Papers.arxiv_2106_14169.lemma_pendant_strict_one_approx`,
  `Papers.arxiv_2106_14169.lemma_pendant_strict_one_approx_real`,
  `Papers.arxiv_2106_14169.lemma_pendant_strict_one_approx_capped`,
  `Papers.arxiv_2106_14169.IsPendantChain.strict_one_approx`: Lemma 3.2 and chaining.
* `Papers.arxiv_2106_14169.lemma_dDeg_two_approx`,
  `Papers.arxiv_2106_14169.lemma_dDeg_two_approx_real`,
  `Papers.arxiv_2106_14169.lemma_dDeg_two_approx_capped`: Lemma 3.4 (`lemma:d-deg-safe`).
* `Papers.arxiv_2106_14169.expAA_approx`, `Papers.arxiv_2106_14169.expLA_approx`:
  end-to-end approximation guarantees for `Exp-AA` and `Exp-LA`.
-/

public section

namespace Papers.arxiv_2106_14169

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Generalized Dominating Set Optimization Objective (`main.tex:666-687`) -/

section Objective

/-- Capped generalized Dominating Set objective `DS(G(V_b, V_r), k, S)` (`main.tex:666`):
`∞` if `V_b ⊄ N[S]`, and `min(|S|, k + 1)` otherwise. -/
@[expose] noncomputable def dsValueCapped (B : BlueRedGraph V) (k : ℕ) (S : Finset V) : ENNReal :=
  by
    classical
    exact if B.IsSolution S then ((min S.card (k + 1) : ℕ) : ENNReal) else ⊤

/-- Uncapped generalized Dominating Set objective `DS(G(V_b, V_r), S)` (`main.tex:676-678`):
`∞` if `V_b ⊄ N[S]`, and `|S|` otherwise. -/
@[expose] noncomputable def dsValue (B : BlueRedGraph V) (S : Finset V) : ENNReal :=
  by
    classical
    exact if B.IsSolution S then (S.card : ENNReal) else ⊤

theorem dsValueCapped_of_isSolution {B : BlueRedGraph V} {k : ℕ} {S : Finset V}
    (hS : B.IsSolution S) :
    dsValueCapped B k S = ((min S.card (k + 1) : ℕ) : ENNReal) := by
  classical
  simp [dsValueCapped, hS]

theorem dsValueCapped_of_not_isSolution {B : BlueRedGraph V} {k : ℕ} {S : Finset V}
    (hS : ¬ B.IsSolution S) :
    dsValueCapped B k S = ⊤ := by
  classical
  simp [dsValueCapped, hS]

theorem dsValue_of_isSolution {B : BlueRedGraph V} {S : Finset V} (hS : B.IsSolution S) :
    dsValue B S = (S.card : ENNReal) := by
  classical
  simp [dsValue, hS]

theorem dsValue_of_not_isSolution {B : BlueRedGraph V} {S : Finset V} (hS : ¬ B.IsSolution S) :
    dsValue B S = ⊤ := by
  classical
  simp [dsValue, hS]

/-- Setting `k ≥ |V(G)|` (in particular `k = |V(G)|`, `main.tex:682-684`) makes the capped
objective coincide with the uncapped objective `DS(G(V_b, V_r), S)`. -/
theorem dsValueCapped_eq_dsValue_of_le (B : BlueRedGraph V) {k : ℕ} (hk : Fintype.card V ≤ k)
    (S : Finset V) :
    dsValueCapped B k S = dsValue B S := by
  by_cases hS : B.IsSolution S
  · rw [dsValueCapped_of_isSolution hS, dsValue_of_isSolution hS]
    have hcard : S.card ≤ k + 1 := (Finset.card_le_univ S).trans (Nat.le_succ_of_le hk)
    rw [min_eq_left hcard]
  · rw [dsValueCapped_of_not_isSolution hS, dsValue_of_not_isSolution hS]

/-- Minimum cardinality `OPT(G(V_b, V_r))` of a vertex subset dominating `V_b` (`main.tex:686`). -/
@[expose] noncomputable def dsOpt (B : BlueRedGraph V) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset V, B.IsSolution S ∧ S.card = m}

/-- Capped optimum `OPT_k(G(V_b, V_r)) = min(OPT(G(V_b, V_r)), k + 1)`. -/
@[expose] noncomputable def dsOptCapped (B : BlueRedGraph V) (k : ℕ) : ℕ :=
  min (dsOpt B) (k + 1)

private theorem dsOpt_set_nonempty (B : BlueRedGraph V) :
    ({m : ℕ | ∃ S : Finset V, B.IsSolution S ∧ S.card = m}).Nonempty :=
  ⟨Fintype.card V, Finset.univ, B.isSolution_univ, Finset.card_univ⟩

/-- There exists an optimal solution achieving cardinality `dsOpt B`. -/
theorem exists_dsOpt (B : BlueRedGraph V) :
    ∃ S : Finset V, B.IsSolution S ∧ S.card = dsOpt B :=
  Nat.sInf_mem (dsOpt_set_nonempty B)

/-- Every valid solution has cardinality at least `dsOpt B`. -/
theorem dsOpt_le_card {B : BlueRedGraph V} {S : Finset V} (hS : B.IsSolution S) :
    dsOpt B ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

/-- `dsOpt B ≤ |V(G)|`. -/
theorem dsOpt_le_card_univ (B : BlueRedGraph V) : dsOpt B ≤ Fintype.card V :=
  (dsOpt_le_card B.isSolution_univ).trans (by simp)

/-- `OPT(G(V_b, V_r)) = 0` iff `V_b = ∅`. -/
theorem dsOpt_eq_zero_iff (B : BlueRedGraph V) : dsOpt B = 0 ↔ B.blue = ∅ := by
  constructor
  · intro h
    obtain ⟨S, hS, hcard⟩ := exists_dsOpt B
    rw [h] at hcard
    have hSe : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hSe
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rcases hS v hv with hm | ⟨s, hs, _⟩
    · exact Finset.notMem_empty v hm
    · exact Finset.notMem_empty s hs
  · intro hblue
    apply Nat.eq_zero_of_le_zero
    have hsol : B.IsSolution ∅ := fun v hv => by simp [hblue] at hv
    simpa using dsOpt_le_card hsol

/-- `0 < OPT(G(V_b, V_r))` iff `V_b` is nonempty. -/
theorem dsOpt_pos_iff (B : BlueRedGraph V) : 0 < dsOpt B ↔ B.blue.Nonempty := by
  rw [Nat.pos_iff_ne_zero, ne_eq, dsOpt_eq_zero_iff, Finset.nonempty_iff_ne_empty]

/-- `(dsOpt B : ENNReal)` equals `sInf { dsValue B S | S : Finset V }`. -/
theorem dsOpt_eq_sInf (B : BlueRedGraph V) :
    (dsOpt B : ENNReal) = sInf {v : ENNReal | ∃ S : Finset V, dsValue B S = v} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro v ⟨S, rfl⟩
    by_cases hS : B.IsSolution S
    · rw [dsValue_of_isSolution hS]
      exact Nat.cast_le.mpr (dsOpt_le_card hS)
    · rw [dsValue_of_not_isSolution hS]
      exact le_top
  · obtain ⟨S, hS, hcard⟩ := exists_dsOpt B
    have hval : dsValue B S = (dsOpt B : ENNReal) := by
      rw [dsValue_of_isSolution hS, hcard]
    exact sInf_le ⟨S, hval⟩

/-- `(dsOptCapped B k : ENNReal)` equals `sInf { dsValueCapped B k S | S : Finset V }`. -/
theorem dsOptCapped_eq_sInf (B : BlueRedGraph V) (k : ℕ) :
    (dsOptCapped B k : ENNReal) =
      sInf {v : ENNReal | ∃ S : Finset V, dsValueCapped B k S = v} := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro v ⟨S, rfl⟩
    by_cases hS : B.IsSolution S
    · rw [dsValueCapped_of_isSolution hS]
      exact Nat.cast_le.mpr (min_le_min_right (k + 1) (dsOpt_le_card hS))
    · rw [dsValueCapped_of_not_isSolution hS]
      exact le_top
  · obtain ⟨S, hS, hcard⟩ := exists_dsOpt B
    have hval : dsValueCapped B k S = (dsOptCapped B k : ENNReal) := by
      rw [dsValueCapped_of_isSolution hS, hcard, dsOptCapped]
    exact sInf_le ⟨S, hval⟩

/-- Capped additive-offset strict `1`-approximation inequality: if `opt = opt' + d` and
`card S ≤ card S' + d`, then the capped ratio of `S` against `opt` is at most
`max (capped ratio of S' against opt') 1`. -/
private theorem approxRatio_min_add_le_max_one {s s' o o' d k : ℕ}
    (hs : s ≤ s' + d) (ho : o = o' + d) :
    approxRatio ((min s (k + 1) : ℕ) : ENNReal) ((min o (k + 1) : ℕ) : ENNReal) ≤
      max (approxRatio ((min s' (k + 1) : ℕ) : ENNReal)
        ((min o' (k + 1) : ℕ) : ENNReal)) 1 := by
  by_cases hcap : k + 1 ≤ o
  · have hminO : min o (k + 1) = k + 1 := min_eq_right hcap
    have hminS : min s (k + 1) ≤ k + 1 := min_le_right _ _
    rw [hminO]
    have hle1 : approxRatio ((min s (k + 1) : ℕ) : ENNReal) (((k + 1 : ℕ) : ENNReal)) ≤ 1 := by
      rw [approxRatio_of_pos (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
      rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
        (Or.inl (ENNReal.natCast_ne_top _))]
      simpa using Nat.cast_le (α := ENNReal).mpr hminS
    exact hle1.trans (le_max_right _ _)
  · have ho_lt : o < k + 1 := Nat.lt_of_not_le hcap
    have ho'_lt : o' < k + 1 := by omega
    have hminO : min o (k + 1) = o := min_eq_left (Nat.le_of_lt ho_lt)
    have hminO' : min o' (k + 1) = o' := min_eq_left (Nat.le_of_lt ho'_lt)
    have hminS : min s (k + 1) ≤ min s' (k + 1) + d := by omega
    rw [hminO, hminO', ho]
    calc approxRatio ((min s (k + 1) : ℕ) : ENNReal) (((o' + d : ℕ) : ENNReal))
        ≤ approxRatio (((min s' (k + 1) + d : ℕ) : ENNReal)) (((o' + d : ℕ) : ENNReal)) :=
          approxRatio_mono_left (Nat.cast_le.mpr hminS)
      _ = approxRatio (((min s' (k + 1) : ℕ) : ENNReal) + (d : ENNReal))
            ((o' : ENNReal) + (d : ENNReal)) := by push_cast; rfl
      _ ≤ max (approxRatio ((min s' (k + 1) : ℕ) : ENNReal) (o' : ENNReal)) 1 :=
          approxRatio_add_le_max_one (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)

end Objective

/-! ### Reduction Rule 3.1: Isolated Blue Vertices (`rr:isolated`, `sl:isolated`, Lemma 3.1) -/

section IsolatedRule

/-- Set `X` of isolated vertices in `V_b` (`main.tex:692-693`). -/
@[expose] def isolatedBlue (B : BlueRedGraph V) [DecidableRel B.graph.Adj] : Finset V :=
  B.blue.filter fun v => B.graph.degree v = 0

theorem mem_isolatedBlue_iff (B : BlueRedGraph V) [DecidableRel B.graph.Adj] {v : V} :
    v ∈ isolatedBlue B ↔ v ∈ B.blue ∧ B.graph.IsIsolated v := by
  simp only [isolatedBlue, Finset.mem_filter, ← SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, SimpleGraph.mem_neighborFinset]
  rfl

/-- **Reduction Rule 3.1 (`rr:isolated`, `main.tex:692-696`)**: move all isolated blue vertices
from `V_b` to `V_r`. -/
@[expose] def reduceIsolated (B : BlueRedGraph V) [DecidableRel B.graph.Adj] : BlueRedGraph V :=
  B.moveToRed (isolatedBlue B)

@[simp]
theorem reduceIsolated_graph (B : BlueRedGraph V) [DecidableRel B.graph.Adj] :
    (reduceIsolated B).graph = B.graph := rfl

@[simp]
theorem reduceIsolated_blue (B : BlueRedGraph V) [DecidableRel B.graph.Adj] :
    (reduceIsolated B).blue = B.blue \ isolatedBlue B := rfl

@[simp]
theorem reduceIsolated_red (B : BlueRedGraph V) [DecidableRel B.graph.Adj] :
    (reduceIsolated B).red = B.red ∪ isolatedBlue B := rfl

/-- **Solution Lifting Algorithm 3.1 (`sl:isolated`, `main.tex:698-700`)**: return `S' ∪ X`. -/
@[expose] def liftIsolated (B : BlueRedGraph V) [DecidableRel B.graph.Adj]
    (S' : Finset V) : Finset V :=
  S' ∪ isolatedBlue B

/-- Every valid dominating set of `G(V_b, V_r)` must contain all isolated blue vertices. -/
theorem isolatedBlue_subset_of_isSolution {B : BlueRedGraph V} [DecidableRel B.graph.Adj]
    {S : Finset V} (hS : B.IsSolution S) :
    isolatedBlue B ⊆ S := by
  intro v hv
  rw [mem_isolatedBlue_iff] at hv
  rcases hS v hv.1 with hmem | ⟨s, _, hadj⟩
  · exact hmem
  · exact absurd hadj.symm (hv.2 s)

/-- Lifting a valid solution of `reduceIsolated B` yields a valid solution of `B`. -/
theorem isSolution_liftIsolated {B : BlueRedGraph V} [DecidableRel B.graph.Adj]
    {S' : Finset V} (hS' : (reduceIsolated B).IsSolution S') :
    B.IsSolution (liftIsolated B S') := by
  intro v hv
  by_cases hvX : v ∈ isolatedBlue B
  · exact Or.inl (Finset.mem_union_right S' hvX)
  · have hv' : v ∈ (reduceIsolated B).blue := Finset.mem_sdiff.mpr ⟨hv, hvX⟩
    rcases hS' v hv' with hm | ⟨s, hs, hadj⟩
    · exact Or.inl (Finset.mem_union_left _ hm)
    · exact Or.inr ⟨s, Finset.mem_union_left _ hs, hadj⟩

/-- Exact optimum identity for Reduction Rule 3.1 (`main.tex:709-711`):
`OPT(G(V_b', V_r')) + |X| = OPT(G(V_b, V_r))`. -/
theorem dsOpt_reduceIsolated_add_card (B : BlueRedGraph V) [DecidableRel B.graph.Adj] :
    dsOpt (reduceIsolated B) + (isolatedBlue B).card = dsOpt B := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_dsOpt B
    have hXsub : isolatedBlue B ⊆ S := isolatedBlue_subset_of_isSolution hS
    have hS' : (reduceIsolated B).IsSolution (S \ isolatedBlue B) := by
      intro v hv
      obtain ⟨hvB, hvNotX⟩ := Finset.mem_sdiff.mp hv
      rcases hS v hvB with hm | ⟨s, hs, hadj⟩
      · exact Or.inl (Finset.mem_sdiff.mpr ⟨hm, hvNotX⟩)
      · refine Or.inr ⟨s, Finset.mem_sdiff.mpr ⟨hs, ?_⟩, hadj⟩
        intro hsX
        rw [mem_isolatedBlue_iff] at hsX
        exact hsX.2 v hadj
    have hopt' : dsOpt (reduceIsolated B) ≤ (S \ isolatedBlue B).card := dsOpt_le_card hS'
    have hcard_sdiff : (S \ isolatedBlue B).card + (isolatedBlue B).card = S.card :=
      Finset.card_sdiff_add_card_eq_card hXsub
    omega
  · obtain ⟨S', hS', hcard'⟩ := exists_dsOpt (reduceIsolated B)
    have hS : B.IsSolution (liftIsolated B S') := isSolution_liftIsolated hS'
    have hle : dsOpt B ≤ (S' ∪ isolatedBlue B).card := dsOpt_le_card hS
    have hunion : (S' ∪ isolatedBlue B).card ≤ S'.card + (isolatedBlue B).card :=
      Finset.card_union_le S' (isolatedBlue B)
    omega

/-- **Lemma 3.1 (`main.tex:702-721`)**: Reduction Rule 3.1 and Solution Lifting Algorithm 3.1
together constitute a strict `1`-approximate reduction rule for uncapped `DS`. -/
theorem lemma_isolated_strict_one_approx (B : BlueRedGraph V) [DecidableRel B.graph.Adj]
    (S' : Finset V) :
    approxRatio (dsValue B (liftIsolated B S')) (dsOpt B : ENNReal) ≤
      max (approxRatio (dsValue (reduceIsolated B) S') (dsOpt (reduceIsolated B) : ENNReal)) 1 := by
  by_cases hS' : (reduceIsolated B).IsSolution S'
  · have hS : B.IsSolution (liftIsolated B S') := isSolution_liftIsolated hS'
    rw [dsValue_of_isSolution hS, dsValue_of_isSolution hS']
    have hcard : (liftIsolated B S').card ≤ S'.card + (isolatedBlue B).card :=
      Finset.card_union_le S' (isolatedBlue B)
    have hopt := dsOpt_reduceIsolated_add_card B
    calc approxRatio ((liftIsolated B S').card : ENNReal) (dsOpt B : ENNReal)
        ≤ approxRatio (((S'.card + (isolatedBlue B).card : ℕ) : ENNReal))
            (((dsOpt (reduceIsolated B) + (isolatedBlue B).card : ℕ) : ENNReal)) := by
          rw [hopt]
          exact approxRatio_mono_left (Nat.cast_le.mpr hcard)
      _ = approxRatio ((S'.card : ENNReal) + ((isolatedBlue B).card : ENNReal))
            ((dsOpt (reduceIsolated B) : ENNReal) + ((isolatedBlue B).card : ENNReal)) := by
          push_cast; rfl
      _ ≤ max (approxRatio (S'.card : ENNReal) (dsOpt (reduceIsolated B) : ENNReal)) 1 :=
          approxRatio_add_le_max_one (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  · rw [dsValue_of_not_isSolution hS']
    simp

/-- **Lemma 3.1 (real-valued ratio form, `main.tex:720`)**: for any valid solution `S'` to
`reduceIsolated B` when `OPT(reduceIsolated B) > 0`,
`|S' ∪ X| / OPT(B) ≤ max (|S'| / OPT(reduceIsolated B)) 1`. -/
theorem lemma_isolated_strict_one_approx_real (B : BlueRedGraph V) [DecidableRel B.graph.Adj]
    (S' : Finset V) (hopt' : 0 < dsOpt (reduceIsolated B)) :
    ((liftIsolated B S').card : ℝ) / (dsOpt B : ℝ) ≤
      max ((S'.card : ℝ) / (dsOpt (reduceIsolated B) : ℝ)) 1 := by
  have hopt := dsOpt_reduceIsolated_add_card B
  have hcard : ((liftIsolated B S').card : ℝ) ≤ (S'.card : ℝ) + ((isolatedBlue B).card : ℝ) := by
    exact_mod_cast Finset.card_union_le S' (isolatedBlue B)
  have hposB : (0 : ℝ) < (dsOpt B : ℝ) := by
    exact_mod_cast (show 0 < dsOpt B by omega)
  have hpos' : (0 : ℝ) < (dsOpt (reduceIsolated B) : ℝ) := by exact_mod_cast hopt'
  by_cases hX : (isolatedBlue B).card = 0
  · have hopt_eq : dsOpt B = dsOpt (reduceIsolated B) := by omega
    rw [hopt_eq]
    have hcard' : ((liftIsolated B S').card : ℝ) ≤ (S'.card : ℝ) := by
      simpa [hX] using hcard
    exact (div_le_div_of_nonneg_right hcard' (le_of_lt hpos')).trans (le_max_left _ _)
  · have hposX : (0 : ℝ) < ((isolatedBlue B).card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hX
    calc ((liftIsolated B S').card : ℝ) / (dsOpt B : ℝ)
        ≤ ((S'.card : ℝ) + ((isolatedBlue B).card : ℝ)) /
            ((dsOpt (reduceIsolated B) : ℝ) + ((isolatedBlue B).card : ℝ)) := by
          have : (dsOpt B : ℝ) = (dsOpt (reduceIsolated B) : ℝ) + ((isolatedBlue B).card : ℝ) := by
            exact_mod_cast hopt.symm
          rw [this]
          exact div_le_div_of_nonneg_right hcard (by positivity)
      _ ≤ max ((S'.card : ℝ) / (dsOpt (reduceIsolated B) : ℝ))
            (((isolatedBlue B).card : ℝ) / ((isolatedBlue B).card : ℝ)) :=
          add_div_add_le_max_div hpos' hposX
      _ = max ((S'.card : ℝ) / (dsOpt (reduceIsolated B) : ℝ)) 1 := by
          rw [div_self (ne_of_gt hposX)]

/-- **Lemma 3.1 (capped `k`-parameterized version, `main.tex:666, 702-721`)**: Reduction Rule 3.1
and Solution Lifting Algorithm 3.1 are strict `1`-approximate for every parameter `k : ℕ`. -/
theorem lemma_isolated_strict_one_approx_capped (B : BlueRedGraph V) [DecidableRel B.graph.Adj]
    (k : ℕ) (S' : Finset V) :
    approxRatio (dsValueCapped B k (liftIsolated B S')) (dsOptCapped B k : ENNReal) ≤
      max (approxRatio (dsValueCapped (reduceIsolated B) k S')
        (dsOptCapped (reduceIsolated B) k : ENNReal)) 1 := by
  by_cases hS' : (reduceIsolated B).IsSolution S'
  · have hS : B.IsSolution (liftIsolated B S') := isSolution_liftIsolated hS'
    rw [dsValueCapped_of_isSolution hS, dsValueCapped_of_isSolution hS', dsOptCapped, dsOptCapped]
    exact approxRatio_min_add_le_max_one (Finset.card_union_le S' (isolatedBlue B))
      (dsOpt_reduceIsolated_add_card B).symm
  · rw [dsValueCapped_of_not_isSolution hS']
    simp

end IsolatedRule

/-! ### Reduction Rule 3.2: Pendant Blue Vertices (`rr:pendant`, `sl:pendant`, Lemma 3.2) -/

section PendantRule

/-- **Reduction Rule 3.2 (`rr:pendant`, `main.tex:724-729`)**: given a blue pendant vertex `v`
with unique neighbor `u`, move `N[u]` from `V_b` to `V_r`. -/
@[expose] def reducePendant (B : BlueRedGraph V) [DecidableRel B.graph.Adj] (u : V) :
    BlueRedGraph V :=
  B.moveToRed (closedNeighborFinset B.graph u)

/-- **Solution Lifting Algorithm 3.2 (`sl:pendant`, `main.tex:731-735`)**: return `S' ∪ {u}`. -/
@[expose] def liftPendant (u : V) (S' : Finset V) : Finset V :=
  insert u S'

/-- Lifting a valid solution of `reducePendant B u` yields a valid solution of `B`. -/
theorem isSolution_liftPendant {B : BlueRedGraph V} [DecidableRel B.graph.Adj] {u : V}
    {S' : Finset V} (hS' : (reducePendant B u).IsSolution S') :
    B.IsSolution (liftPendant u S') := by
  intro w hw
  by_cases hwu : w ∈ closedNeighborFinset B.graph u
  · rw [mem_closedNeighborFinset] at hwu
    rcases hwu with rfl | hadj
    · exact Or.inl (Finset.mem_insert_self w S')
    · exact Or.inr ⟨u, Finset.mem_insert_self u S', hadj⟩
  · have hw' : w ∈ (reducePendant B u).blue := Finset.mem_sdiff.mpr ⟨hw, hwu⟩
    rcases hS' w hw' with hm | ⟨s, hs, hadj⟩
    · exact Or.inl (Finset.mem_insert_of_mem hm)
    · exact Or.inr ⟨s, Finset.mem_insert_of_mem hs, hadj⟩

/-- Exact optimum identity for Reduction Rule 3.2 (`main.tex:741-746`):
when `v ∈ V_b` is a pendant vertex with unique neighbor `u`,
`OPT(G(V_b', V_r')) + 1 = OPT(G(V_b, V_r))`. -/
theorem dsOpt_reducePendant_add_one {B : BlueRedGraph V} [DecidableRel B.graph.Adj]
    {v u : V} (hv : v ∈ B.blue) (hp : IsPendant B.graph v) (hvu : B.graph.Adj v u) :
    dsOpt (reducePendant B u) + 1 = dsOpt B := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_dsOpt B
    have hne_vu : v ≠ u := hvu.ne
    have huniq : ∀ w, B.graph.Adj v w → w = u := by
      intro w hvw
      have hnb := hp.neighborFinset_eq_singleton hvu
      have hw : w ∈ B.graph.neighborFinset v := (SimpleGraph.mem_neighborFinset B.graph v w).mpr hvw
      rw [hnb, Finset.mem_singleton] at hw
      exact hw
    by_cases huS : u ∈ S
    · have hS' : (reducePendant B u).IsSolution (S.erase u) := by
        intro w hw
        obtain ⟨hwB, hwNotNu⟩ := Finset.mem_sdiff.mp hw
        rcases hS w hwB with hm | ⟨s, hs, hadj⟩
        · have hwu : w ≠ u := fun h => hwNotNu (h ▸ self_mem_closedNeighborFinset B.graph u)
          exact Or.inl (Finset.mem_erase.mpr ⟨hwu, hm⟩)
        · have hsu : s ≠ u := fun h =>
            hwNotNu (mem_closedNeighborFinset.mpr (Or.inr (h ▸ hadj)))
          exact Or.inr ⟨s, Finset.mem_erase.mpr ⟨hsu, hs⟩, hadj⟩
      have hopt' := dsOpt_le_card hS'
      have hcard_erase : (S.erase u).card + 1 = S.card := Finset.card_erase_add_one huS
      omega
    · have hvS : v ∈ S := by
        rcases hS v hv with hm | ⟨s, hs, hadj⟩
        · exact hm
        · have hsu : s = u := huniq s hadj.symm
          exact absurd (hsu ▸ hs) huS
      have hS' : (reducePendant B u).IsSolution (S.erase v) := by
        intro w hw
        obtain ⟨hwB, hwNotNu⟩ := Finset.mem_sdiff.mp hw
        rcases hS w hwB with hm | ⟨s, hs, hadj⟩
        · have hwv : w ≠ v := fun h =>
            hwNotNu (mem_closedNeighborFinset.mpr (Or.inr (h ▸ hvu.symm)))
          exact Or.inl (Finset.mem_erase.mpr ⟨hwv, hm⟩)
        · have hsv : s ≠ v := fun h => by
            have hvw : B.graph.Adj v w := h ▸ hadj
            have hwu : w = u := huniq w hvw
            exact hwNotNu (hwu ▸ self_mem_closedNeighborFinset B.graph u)
          exact Or.inr ⟨s, Finset.mem_erase.mpr ⟨hsv, hs⟩, hadj⟩
      have hopt' := dsOpt_le_card hS'
      have hcard_erase : (S.erase v).card + 1 = S.card := Finset.card_erase_add_one hvS
      omega
  · obtain ⟨S', hS', hcard'⟩ := exists_dsOpt (reducePendant B u)
    have hS : B.IsSolution (liftPendant u S') := isSolution_liftPendant hS'
    have hle : dsOpt B ≤ (insert u S').card := dsOpt_le_card hS
    have hins : (insert u S').card ≤ S'.card + 1 := Finset.card_insert_le u S'
    omega

/-- **Lemma 3.2 (`main.tex:737-757`)**: Reduction Rule 3.2 and Solution Lifting Algorithm 3.2
together constitute a strict `1`-approximate reduction rule for uncapped `DS`. -/
theorem lemma_pendant_strict_one_approx {B : BlueRedGraph V} [DecidableRel B.graph.Adj]
    {v u : V} (hv : v ∈ B.blue) (hp : IsPendant B.graph v) (hvu : B.graph.Adj v u)
    (S' : Finset V) :
    approxRatio (dsValue B (liftPendant u S')) (dsOpt B : ENNReal) ≤
      max (approxRatio (dsValue (reducePendant B u) S')
        (dsOpt (reducePendant B u) : ENNReal)) 1 := by
  by_cases hS' : (reducePendant B u).IsSolution S'
  · have hS : B.IsSolution (liftPendant u S') := isSolution_liftPendant hS'
    rw [dsValue_of_isSolution hS, dsValue_of_isSolution hS']
    have hcard : (liftPendant u S').card ≤ S'.card + 1 := Finset.card_insert_le u S'
    have hopt := dsOpt_reducePendant_add_one hv hp hvu
    calc approxRatio ((liftPendant u S').card : ENNReal) (dsOpt B : ENNReal)
        ≤ approxRatio (((S'.card + 1 : ℕ) : ENNReal))
            (((dsOpt (reducePendant B u) + 1 : ℕ) : ENNReal)) := by
          rw [hopt]
          exact approxRatio_mono_left (Nat.cast_le.mpr hcard)
      _ = approxRatio ((S'.card : ENNReal) + 1) ((dsOpt (reducePendant B u) : ENNReal) + 1) := by
          push_cast; rfl
      _ ≤ max (approxRatio (S'.card : ENNReal) (dsOpt (reducePendant B u) : ENNReal)) 1 :=
          approxRatio_add_le_max_one (ENNReal.natCast_ne_top _) (by simp)
  · rw [dsValue_of_not_isSolution hS']
    simp

/-- **Lemma 3.2 (real-valued ratio form, `main.tex:756`)**: for any valid solution `S'` to
`reducePendant B u` when `OPT(reducePendant B u) > 0`,
`|S' ∪ {u}| / OPT(B) ≤ max (|S'| / OPT(reducePendant B u)) 1`. -/
theorem lemma_pendant_strict_one_approx_real {B : BlueRedGraph V} [DecidableRel B.graph.Adj]
    {v u : V} (hv : v ∈ B.blue) (hp : IsPendant B.graph v) (hvu : B.graph.Adj v u)
    (S' : Finset V) (hopt' : 0 < dsOpt (reducePendant B u)) :
    ((liftPendant u S').card : ℝ) / (dsOpt B : ℝ) ≤
      max ((S'.card : ℝ) / (dsOpt (reducePendant B u) : ℝ)) 1 := by
  have hopt := dsOpt_reducePendant_add_one hv hp hvu
  have hcard : ((liftPendant u S').card : ℝ) ≤ (S'.card : ℝ) + 1 := by
    exact_mod_cast Finset.card_insert_le u S'
  have hpos' : (0 : ℝ) < (dsOpt (reducePendant B u) : ℝ) := by exact_mod_cast hopt'
  calc ((liftPendant u S').card : ℝ) / (dsOpt B : ℝ)
      ≤ ((S'.card : ℝ) + 1) / ((dsOpt (reducePendant B u) : ℝ) + 1) := by
        have : (dsOpt B : ℝ) = (dsOpt (reducePendant B u) : ℝ) + 1 := by
          exact_mod_cast hopt.symm
        rw [this]
        exact div_le_div_of_nonneg_right hcard (by positivity)
    _ ≤ max ((S'.card : ℝ) / (dsOpt (reducePendant B u) : ℝ)) ((1 : ℝ) / 1) :=
        add_div_add_le_max_div hpos' zero_lt_one
    _ = max ((S'.card : ℝ) / (dsOpt (reducePendant B u) : ℝ)) 1 := by rw [div_one]

/-- **Lemma 3.2 (capped `k`-parameterized version, `main.tex:666, 737-757`)**. -/
theorem lemma_pendant_strict_one_approx_capped {B : BlueRedGraph V} [DecidableRel B.graph.Adj]
    {v u : V} (hv : v ∈ B.blue) (hp : IsPendant B.graph v) (hvu : B.graph.Adj v u)
    (k : ℕ) (S' : Finset V) :
    approxRatio (dsValueCapped B k (liftPendant u S')) (dsOptCapped B k : ENNReal) ≤
      max (approxRatio (dsValueCapped (reducePendant B u) k S')
        (dsOptCapped (reducePendant B u) k : ENNReal)) 1 := by
  by_cases hS' : (reducePendant B u).IsSolution S'
  · have hS : B.IsSolution (liftPendant u S') := isSolution_liftPendant hS'
    rw [dsValueCapped_of_isSolution hS, dsValueCapped_of_isSolution hS', dsOptCapped, dsOptCapped]
    exact approxRatio_min_add_le_max_one (Finset.card_insert_le u S')
      (dsOpt_reducePendant_add_one hv hp hvu).symm
  · rw [dsValueCapped_of_not_isSolution hS']
    simp

/-- A finite sequence of zero or more valid applications of Reduction Rule 3.2 (`rr:pendant`),
accumulating the set `U` of lifted neighbors. -/
inductive IsPendantChain (G : SimpleGraph V) [DecidableRel G.Adj] :
    BlueRedGraph V → BlueRedGraph V → Finset V → Prop
  | refl (B : BlueRedGraph V) (hG : B.graph = G) : IsPendantChain G B B ∅
  | step {B B₁ B₂ : BlueRedGraph V} {v u : V} {U : Finset V}
      (hG : B.graph = G) (hv : v ∈ B.blue) (hp : IsPendant G v) (hvu : G.Adj v u)
      (hB₁ : B₁ = B.moveToRed (closedNeighborFinset G u))
      (hrest : IsPendantChain G B₁ B₂ U) :
      IsPendantChain G B B₂ (insert u U)

theorem IsPendantChain.graph_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {B B' : BlueRedGraph V} {U : Finset V} (h : IsPendantChain G B B' U) :
    B.graph = G ∧ B'.graph = G := by
  induction h with
  | refl B hG => exact ⟨hG, hG⟩
  | step hG _ _ _ _ _ ih => exact ⟨hG, ih.2⟩

/-- Lifting along any finite chain of Reduction Rule 3.2 steps preserves solution validity. -/
theorem IsPendantChain.isSolution_union {G : SimpleGraph V} [DecidableRel G.Adj]
    {B B' : BlueRedGraph V} {U S' : Finset V} (h : IsPendantChain G B B' U)
    (hS' : B'.IsSolution S') :
    B.IsSolution (S' ∪ U) := by
  induction h with
  | refl B _ => simpa using hS'
  | @step B B₁ B₂ v u U' hG _ _ _ hB₁ _ ih =>
    have h1 : B₁.IsSolution (S' ∪ U') := ih hS'
    rcases B with ⟨gB, bB, rB, hdisj, hunion⟩
    dsimp only at hG
    subst hG
    subst hB₁
    have h2 : (BlueRedGraph.mk gB bB rB hdisj hunion).IsSolution (liftPendant u (S' ∪ U')) :=
      isSolution_liftPendant h1
    simpa [liftPendant, Finset.union_insert] using h2

/-- Chaining any finite number of Reduction Rule 3.2 applications remains a strict `1`-approximate
reduction rule (`main.tex:759-769`). -/
theorem IsPendantChain.strict_one_approx {G : SimpleGraph V} [DecidableRel G.Adj]
    {B B' : BlueRedGraph V} {U : Finset V} (h : IsPendantChain G B B' U) (S' : Finset V) :
    approxRatio (dsValue B (S' ∪ U)) (dsOpt B : ENNReal) ≤
      max (approxRatio (dsValue B' S') (dsOpt B' : ENNReal)) 1 := by
  induction h with
  | refl B _ => simp
  | @step B B₁ B₂ v u U' hG hv hp hvu hB₁ _ ih =>
    rcases B with ⟨gB, bB, rB, hdisj, hunion⟩
    dsimp only at hG hv
    subst hG
    subst hB₁
    have hstep := lemma_pendant_strict_one_approx
      (B := BlueRedGraph.mk gB bB rB hdisj hunion) hv hp hvu (S' ∪ U')
    have hEq : S' ∪ insert u U' = liftPendant u (S' ∪ U') := by
      simp [liftPendant, Finset.union_insert]
    rw [hEq]
    calc approxRatio (dsValue _ (liftPendant u (S' ∪ U'))) (dsOpt _ : ENNReal)
        ≤ max (approxRatio (dsValue (reducePendant _ u) (S' ∪ U'))
            (dsOpt (reducePendant _ u) : ENNReal)) 1 := hstep
      _ ≤ max (max (approxRatio (dsValue B₂ S') (dsOpt B₂ : ENNReal)) 1) 1 :=
          max_le_max_right 1 ih
      _ = max (approxRatio (dsValue B₂ S') (dsOpt B₂ : ENNReal)) 1 := by
          rw [max_assoc, max_self]

/-- Chaining Reduction Rule 3.1 once followed by any finite sequence of Reduction Rule 3.2
applications remains a strict `1`-approximate reduction rule. -/
theorem isolated_then_pendant_strict_one_approx {B B' : BlueRedGraph V}
    [DecidableRel B.graph.Adj] {U : Finset V}
    (hchain : IsPendantChain B.graph (reduceIsolated B) B' U) (S' : Finset V) :
    approxRatio (dsValue B (S' ∪ (isolatedBlue B ∪ U))) (dsOpt B : ENNReal) ≤
      max (approxRatio (dsValue B' S') (dsOpt B' : ENNReal)) 1 := by
  have h1 := lemma_isolated_strict_one_approx B (S' ∪ U)
  have h2 := hchain.strict_one_approx S'
  have hEq : S' ∪ (isolatedBlue B ∪ U) = liftIsolated B (S' ∪ U) := by
    ext x; simp [liftIsolated]; tauto
  rw [hEq]
  calc approxRatio (dsValue B (liftIsolated B (S' ∪ U))) (dsOpt B : ENNReal)
      ≤ max (approxRatio (dsValue (reduceIsolated B) (S' ∪ U))
          (dsOpt (reduceIsolated B) : ENNReal)) 1 := h1
    _ ≤ max (max (approxRatio (dsValue B' S') (dsOpt B' : ENNReal)) 1) 1 :=
        max_le_max_right 1 h2
    _ = max (approxRatio (dsValue B' S') (dsOpt B' : ENNReal)) 1 := by
        rw [max_assoc, max_self]

end PendantRule

/-! ### Reduction Rule 3.3: The 2-Approximate Rule (`rr:d-deg`, `sl:d-deg`, Lemma 3.4) -/

section TwoApproxRule

/-- Witness conditions for **Reduction Rule 3.3 (`rr:d-deg`, `main.tex:773-786`)**:
a subset `X ⊆ V_b` and an injective map `ψ : X → V_b \ X` satisfying:
1. (`prop:outside-nbr`) `ψ(x) ∉ N[x]` for every `x ∈ X`,
2. (`prop:no-edges`) `ψ(x₂) ∉ N(x₁)` for all `x₁, x₂ ∈ X`,
3. (`prop:no-intersect`) `N[ψ(x₁)] ∩ N[ψ(x₂)] = ∅` for all distinct `x₁, x₂ ∈ X`. -/
structure IsValidDDegWitness (B : BlueRedGraph V) [DecidableRel B.graph.Adj]
    (X : Finset V) (ψ : V → V) : Prop where
  /-- `X` is a subset of `V_b`. -/
  subset_blue : X ⊆ B.blue
  /-- `ψ` maps `X` into `V_b \ X`. -/
  mapsTo_blue_sdiff : ∀ x ∈ X, ψ x ∈ B.blue \ X
  /-- `ψ` is one-to-one on `X`. -/
  injOn : Set.InjOn ψ (X : Set V)
  /-- Property 1 (`prop:outside-nbr`): for every `x ∈ X`, `ψ(x) ∉ N[x]`. -/
  outside_nbr : ∀ x ∈ X, ψ x ∉ closedNeighborFinset B.graph x
  /-- Property 2 (`prop:no-edges`): for all `x₁, x₂ ∈ X`, `ψ(x₂) ∉ N(x₁)`. -/
  no_edges : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ψ x₂ ∉ B.graph.neighborFinset x₁
  /-- Property 3 (`prop:no-intersect`): for distinct `x₁, x₂ ∈ X`,
  `N[ψ(x₁)] ∩ N[ψ(x₂)] = ∅`. -/
  no_intersect : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ →
    Disjoint (closedNeighborFinset B.graph (ψ x₁)) (closedNeighborFinset B.graph (ψ x₂))

/-- **Reduction Rule 3.3 (`rr:d-deg`, `main.tex:783-785`)**: move `N[X] ∩ V_b` from `V_b` to `V_r`.
Formally `V_b' = V_b \ N[X]` and `V_r' = V_r ∪ N[X]`. -/
@[expose] def reduceDDeg (B : BlueRedGraph V) [DecidableRel B.graph.Adj]
    (X : Finset V) : BlueRedGraph V :=
  B.moveToRed (setClosedNeighborFinset B.graph X)

@[simp]
theorem reduceDDeg_graph (B : BlueRedGraph V) [DecidableRel B.graph.Adj] (X : Finset V) :
    (reduceDDeg B X).graph = B.graph := rfl

@[simp]
theorem reduceDDeg_blue (B : BlueRedGraph V) [DecidableRel B.graph.Adj] (X : Finset V) :
    (reduceDDeg B X).blue = B.blue \ setClosedNeighborFinset B.graph X := rfl

@[simp]
theorem reduceDDeg_red (B : BlueRedGraph V) [DecidableRel B.graph.Adj] (X : Finset V) :
    (reduceDDeg B X).red = B.red ∪ setClosedNeighborFinset B.graph X := rfl

/-- **Solution Lifting Algorithm 3.3 (`sl:d-deg`, `main.tex:788-790`)**: return `S' ∪ X`. -/
@[expose] def liftDDeg (X S' : Finset V) : Finset V :=
  S' ∪ X

omit [Fintype V] in
theorem mem_liftDDeg {X S' : Finset V} {v : V} :
    v ∈ liftDDeg X S' ↔ v ∈ S' ∨ v ∈ X :=
  Finset.mem_union

/-- Lifting a valid solution of `reduceDDeg B X` yields a valid solution of `B`. -/
theorem isSolution_liftDDeg {B : BlueRedGraph V} [DecidableRel B.graph.Adj]
    {X S' : Finset V} (hS' : (reduceDDeg B X).IsSolution S') :
    B.IsSolution (liftDDeg X S') := by
  intro w hw
  by_cases hwNX : w ∈ setClosedNeighborFinset B.graph X
  · rw [mem_setClosedNeighborFinset] at hwNX
    rcases hwNX with hm | ⟨x, hx, hadj⟩
    · exact Or.inl (Finset.mem_union_right S' hm)
    · exact Or.inr ⟨x, Finset.mem_union_right S' hx, hadj⟩
  · have hw' : w ∈ (reduceDDeg B X).blue := Finset.mem_sdiff.mpr ⟨hw, hwNX⟩
    rcases hS' w hw' with hm | ⟨s, hs, hadj⟩
    · exact Or.inl (Finset.mem_union_left X hm)
    · exact Or.inr ⟨s, Finset.mem_union_left X hs, hadj⟩

/-- Optimum monotonicity (`main.tex:798-800`): `OPT(G(V_b', V_r')) ≤ OPT(G(V_b, V_r))`. -/
theorem dsOpt_reduceDDeg_le (B : BlueRedGraph V) [DecidableRel B.graph.Adj] (X : Finset V) :
    dsOpt (reduceDDeg B X) ≤ dsOpt B := by
  obtain ⟨S, hS, hcard⟩ := exists_dsOpt B
  have hS' : (reduceDDeg B X).IsSolution S := fun v hv => hS v (Finset.mem_sdiff.mp hv).1
  exact (dsOpt_le_card hS').trans (le_of_eq hcard)

/-- Image `Z = ψ(X)` stays disjoint from `N[X]`, hence `Z ⊆ V_b'` (`main.tex:802-808`). -/
theorem IsValidDDegWitness.image_subset_reduced_blue {B : BlueRedGraph V}
    [DecidableRel B.graph.Adj] {X : Finset V} {ψ : V → V}
    (hW : IsValidDDegWitness B X ψ) :
    X.image ψ ⊆ (reduceDDeg B X).blue := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have hmem := Finset.mem_sdiff.mp (hW.mapsTo_blue_sdiff x hx)
  refine Finset.mem_sdiff.mpr ⟨hmem.1, ?_⟩
  rw [mem_setClosedNeighborFinset]
  rintro (hInX | ⟨x₁, hx₁, hadj⟩)
  · exact hmem.2 hInX
  · exact hW.no_edges x₁ hx₁ x hx ((SimpleGraph.mem_neighborFinset B.graph x₁ _).mpr hadj)

/-- Core cardinality bound (`main.tex:808-813`): for any valid witness `(X, ψ)` and any valid
solution `S'` of `reduceDDeg B X`, `|X| ≤ |S'|`. -/
theorem IsValidDDegWitness.card_le_card_of_isSolution {B : BlueRedGraph V}
    [DecidableRel B.graph.Adj] {X : Finset V} {ψ : V → V}
    (hW : IsValidDDegWitness B X ψ) {S' : Finset V}
    (hS' : (reduceDDeg B X).IsSolution S') :
    X.card ≤ S'.card := by
  have hdom : ∀ x ∈ X, (S' ∩ closedNeighborFinset B.graph (ψ x)).Nonempty := by
    intro x hx
    have hz : ψ x ∈ (reduceDDeg B X).blue :=
      hW.image_subset_reduced_blue (Finset.mem_image_of_mem ψ hx)
    rcases hS' (ψ x) hz with hm | ⟨s, hs, hadj⟩
    · exact ⟨ψ x, Finset.mem_inter.mpr ⟨hm, self_mem_closedNeighborFinset B.graph (ψ x)⟩⟩
    · exact ⟨s, Finset.mem_inter.mpr ⟨hs, mem_closedNeighborFinset.mpr (Or.inr hadj.symm)⟩⟩
  have hdisj : Set.PairwiseDisjoint (X : Set V)
      (fun x => S' ∩ closedNeighborFinset B.graph (ψ x)) := by
    intro x₁ hx₁ x₂ hx₂ hne
    exact (hW.no_intersect x₁ hx₁ x₂ hx₂ hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hsub : X.biUnion (fun x => S' ∩ closedNeighborFinset B.graph (ψ x)) ⊆ S' := by
    intro s hs
    obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_inter.mp hmem).1
  calc X.card
      = ∑ _x ∈ X, 1 := by simp
    _ ≤ ∑ x ∈ X, (S' ∩ closedNeighborFinset B.graph (ψ x)).card :=
        Finset.sum_le_sum fun x hx => Finset.card_pos.mpr (hdom x hx)
    _ = (X.biUnion (fun x => S' ∩ closedNeighborFinset B.graph (ψ x))).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ S'.card := Finset.card_le_card hsub

/-- Lifted solution cardinality bound (`main.tex:813-814`): `|S' ∪ X| ≤ 2 * |S'|`. -/
theorem IsValidDDegWitness.card_liftDDeg_le_two_mul {B : BlueRedGraph V}
    [DecidableRel B.graph.Adj] {X : Finset V} {ψ : V → V}
    (hW : IsValidDDegWitness B X ψ) {S' : Finset V}
    (hS' : (reduceDDeg B X).IsSolution S') :
    (liftDDeg X S').card ≤ 2 * S'.card := by
  have h1 : (liftDDeg X S').card ≤ S'.card + X.card := Finset.card_union_le S' X
  have h2 : X.card ≤ S'.card := hW.card_le_card_of_isSolution hS'
  omega

/-- **Lemma 3.4 (`lemma:d-deg-safe`, `main.tex:792-820`)**: Reduction Rule 3.3 and Solution Lifting
Algorithm 3.3 together constitute a `2`-approximate reduction rule for uncapped `DS`. -/
theorem lemma_dDeg_two_approx {B : BlueRedGraph V} [DecidableRel B.graph.Adj]
    {X : Finset V} {ψ : V → V} (hW : IsValidDDegWitness B X ψ) (S' : Finset V) :
    approxRatio (dsValue B (liftDDeg X S')) (dsOpt B : ENNReal) ≤
      2 * approxRatio (dsValue (reduceDDeg B X) S') (dsOpt (reduceDDeg B X) : ENNReal) := by
  by_cases hS' : (reduceDDeg B X).IsSolution S'
  · have hS : B.IsSolution (liftDDeg X S') := isSolution_liftDDeg hS'
    rw [dsValue_of_isSolution hS, dsValue_of_isSolution hS']
    have hcard : ((liftDDeg X S').card : ENNReal) ≤ 2 * (S'.card : ENNReal) := by
      exact_mod_cast hW.card_liftDDeg_le_two_mul hS'
    have hopt : (dsOpt (reduceDDeg B X) : ENNReal) ≤ (dsOpt B : ENNReal) :=
      Nat.cast_le.mpr (dsOpt_reduceDDeg_le B X)
    exact approxRatio_two_mul_le hcard hopt
  · rw [dsValue_of_not_isSolution hS']
    simp

/-- **Lemma 3.4 (real-valued ratio form, `main.tex:818`)**: for any valid witness `(X, ψ)` and
valid solution `S'` to `reduceDDeg B X` with `OPT(reduceDDeg B X) > 0`,
`|S' ∪ X| / OPT(B) ≤ 2 * (|S'| / OPT(reduceDDeg B X))`. -/
theorem lemma_dDeg_two_approx_real {B : BlueRedGraph V} [DecidableRel B.graph.Adj]
    {X : Finset V} {ψ : V → V} (hW : IsValidDDegWitness B X ψ)
    {S' : Finset V} (hS' : (reduceDDeg B X).IsSolution S')
    (hopt' : 0 < dsOpt (reduceDDeg B X)) :
    ((liftDDeg X S').card : ℝ) / (dsOpt B : ℝ) ≤
      2 * ((S'.card : ℝ) / (dsOpt (reduceDDeg B X) : ℝ)) := by
  have hopt_le : dsOpt (reduceDDeg B X) ≤ dsOpt B := dsOpt_reduceDDeg_le B X
  have hpos' : (0 : ℝ) < (dsOpt (reduceDDeg B X) : ℝ) := by exact_mod_cast hopt'
  have hposB : (0 : ℝ) < (dsOpt B : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le hopt' hopt_le)
  have hcard : ((liftDDeg X S').card : ℝ) ≤ 2 * (S'.card : ℝ) := by
    exact_mod_cast hW.card_liftDDeg_le_two_mul hS'
  have hoptR : (dsOpt (reduceDDeg B X) : ℝ) ≤ (dsOpt B : ℝ) := by exact_mod_cast hopt_le
  calc ((liftDDeg X S').card : ℝ) / (dsOpt B : ℝ)
      ≤ (2 * (S'.card : ℝ)) / (dsOpt B : ℝ) :=
        div_le_div_of_nonneg_right hcard (le_of_lt hposB)
    _ ≤ (2 * (S'.card : ℝ)) / (dsOpt (reduceDDeg B X) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hpos' hoptR
    _ = 2 * ((S'.card : ℝ) / (dsOpt (reduceDDeg B X) : ℝ)) := by ring

/-- **Lemma 3.4 (capped `k`-parameterized version, `main.tex:666, 792-820`)**: Reduction Rule 3.3
and Solution Lifting Algorithm 3.3 are `2`-approximate for every parameter `k : ℕ`. -/
theorem lemma_dDeg_two_approx_capped {B : BlueRedGraph V} [DecidableRel B.graph.Adj]
    {X : Finset V} {ψ : V → V} (hW : IsValidDDegWitness B X ψ)
    (k : ℕ) (S' : Finset V) :
    approxRatio (dsValueCapped B k (liftDDeg X S')) (dsOptCapped B k : ENNReal) ≤
      2 * approxRatio (dsValueCapped (reduceDDeg B X) k S')
        (dsOptCapped (reduceDDeg B X) k : ENNReal) := by
  by_cases hS' : (reduceDDeg B X).IsSolution S'
  · have hS : B.IsSolution (liftDDeg X S') := isSolution_liftDDeg hS'
    rw [dsValueCapped_of_isSolution hS, dsValueCapped_of_isSolution hS', dsOptCapped, dsOptCapped]
    have hopt_le : dsOpt (reduceDDeg B X) ≤ dsOpt B := dsOpt_reduceDDeg_le B X
    have hcard : (liftDDeg X S').card ≤ 2 * S'.card := hW.card_liftDDeg_le_two_mul hS'
    have hminS : min (liftDDeg X S').card (k + 1) ≤ 2 * min S'.card (k + 1) := by omega
    have hminO : min (dsOpt (reduceDDeg B X)) (k + 1) ≤ min (dsOpt B) (k + 1) :=
      min_le_min_right (k + 1) hopt_le
    exact approxRatio_two_mul_le (by exact_mod_cast hminS) (Nat.cast_le.mpr hminO)
  · rw [dsValueCapped_of_not_isSolution hS']
    simp

/-- Second-neighborhood degree sum `scd_nbr(v) = ∑_{u ∈ N(v)} |N(u)|` (`main.tex:842-843`). -/
@[expose] def secondNeighborhoodSum (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, G.degree u

omit [DecidableEq V] in
theorem secondNeighborhoodSum_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    secondNeighborhoodSum G v = ∑ u ∈ G.neighborFinset v, G.degree u := rfl

/-- The number of vertices reachable by a 2-step walk from `v` is bounded by
`secondNeighborhoodSum G v`. -/
theorem card_twoStepReachable_le_secondNeighborhoodSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    ((G.neighborFinset v).biUnion fun u => G.neighborFinset u).card ≤
      secondNeighborhoodSum G v := by
  calc ((G.neighborFinset v).biUnion fun u => G.neighborFinset u).card
      ≤ ∑ u ∈ G.neighborFinset v, (G.neighborFinset u).card := Finset.card_biUnion_le
    _ = secondNeighborhoodSum G v := by
        simp [secondNeighborhoodSum, SimpleGraph.card_neighborFinset_eq_degree]

/-- The closed 2-neighborhood `{w | w = v ∨ Adj v w ∨ ∃ u, Adj v u ∧ Adj u w}` has size at most
`1 + deg(v) + scd_nbr(v)`. -/
theorem card_closedTwoNeighborhood_le (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (setClosedNeighborFinset G (closedNeighborFinset G v)).card ≤
      1 + G.degree v + secondNeighborhoodSum G v := by
  have hsub : setClosedNeighborFinset G (closedNeighborFinset G v) ⊆
      closedNeighborFinset G v ∪ (G.neighborFinset v).biUnion fun u => G.neighborFinset u := by
    intro w hw
    rw [mem_setClosedNeighborFinset] at hw
    rcases hw with hm | ⟨u, hu, hadj⟩
    · exact Finset.mem_union_left _ hm
    · rw [mem_closedNeighborFinset] at hu
      rcases hu with rfl | hvu
      · exact Finset.mem_union_left _ (mem_closedNeighborFinset.mpr (Or.inr hadj))
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr hvu,
            (SimpleGraph.mem_neighborFinset G u w).mpr hadj⟩)
  calc (setClosedNeighborFinset G (closedNeighborFinset G v)).card
      ≤ (closedNeighborFinset G v ∪
          (G.neighborFinset v).biUnion fun u => G.neighborFinset u).card :=
        Finset.card_le_card hsub
    _ ≤ (closedNeighborFinset G v).card +
          ((G.neighborFinset v).biUnion fun u => G.neighborFinset u).card :=
        Finset.card_union_le _ _
    _ ≤ (G.degree v + 1) + secondNeighborhoodSum G v := by
        rw [card_closedNeighborFinset]
        exact Nat.add_le_add_left (card_twoStepReachable_le_secondNeighborhoodSum G v) _
    _ = 1 + G.degree v + secondNeighborhoodSum G v := by omega

end TwoApproxRule

/-! ### Three-Stage Approximation Guarantees (`Exp-AA` and `Exp-LA`, `main.tex:1002-1023`) -/

section ThreeStage

/-- **`Exp-AA` approximation guarantee (`main.tex:1002-1010`)**: applying Reduction Rule 3.1 once,
Reduction Rule 3.2 exhaustively, a `c`-approximate drop-in algorithm (`c ≥ 1`), and lifting via
Solution Lifting Algorithms 3.1 and 3.2 yields a `c`-approximate solution to the original graph. -/
theorem expAA_approx {B B₁ : BlueRedGraph V} [DecidableRel B.graph.Adj]
    {U S₁ : Finset V} {c : ENNReal} (hc : 1 ≤ c)
    (hchain : IsPendantChain B.graph (reduceIsolated B) B₁ U)
    (happrox : approxRatio (dsValue B₁ S₁) (dsOpt B₁ : ENNReal) ≤ c) :
    approxRatio (dsValue B (S₁ ∪ (isolatedBlue B ∪ U))) (dsOpt B : ENNReal) ≤ c :=
  (isolated_then_pendant_strict_one_approx hchain S₁).trans (max_le happrox hc)

/-- **`Exp-LA` approximation guarantee (`main.tex:1013-1023`)**: applying Reduction Rule 3.1 once,
Reduction Rule 3.2 exhaustively, Reduction Rule 3.3 once, a `c`-approximate drop-in algorithm
(`c ≥ 1`), and lifting via Solution Lifting Algorithms 3.1, 3.2, and 3.3 yields a
`(2 * c)`-approximate solution to the original graph. -/
theorem expLA_approx {B B₁ : BlueRedGraph V} [DecidableRel B.graph.Adj]
    [DecidableRel B₁.graph.Adj] {U X S₂ : Finset V} {ψ : V → V} {c : ENNReal} (hc : 1 ≤ c)
    (hchain : IsPendantChain B.graph (reduceIsolated B) B₁ U)
    (hW : IsValidDDegWitness B₁ X ψ)
    (happrox : approxRatio (dsValue (reduceDDeg B₁ X) S₂) (dsOpt (reduceDDeg B₁ X) : ENNReal) ≤ c) :
    approxRatio (dsValue B (liftDDeg X S₂ ∪ (isolatedBlue B ∪ U))) (dsOpt B : ENNReal) ≤ 2 * c := by
  have hstep3 : approxRatio (dsValue B₁ (liftDDeg X S₂)) (dsOpt B₁ : ENNReal) ≤ 2 * c :=
    (lemma_dDeg_two_approx hW S₂).trans (mul_le_mul_right happrox 2)
  have h1le2c : (1 : ENNReal) ≤ 2 * c := by
    calc (1 : ENNReal) = 1 * 1 := by simp
      _ ≤ 2 * c := mul_le_mul' (by norm_num) hc
  exact (isolated_then_pendant_strict_one_approx hchain (liftDDeg X S₂)).trans
    (max_le hstep3 h1le2c)

end ThreeStage

end Papers.arxiv_2106_14169
