module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import Papers.arxiv_2111_07643.MomentElimination
public import Papers.arxiv_2111_07643.SISMasterODEs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SIS Third-Order Moment Equations, Block Hierarchy, and Display-Equation Counterexamples

Formalization of Appendix `\ref{sec:MFSIS3}` (`\eqref{eq:xdotblock3sis}`, `Q₁..Q₃`, `Q₃₄`, and
`\eqref{eq:mf2}`–`\eqref{eq:mf15}`) of Bert Wuyts and Jan Sieber, *"Mean-field models of dynamics
on networks via moment closure: an automated procedure"* (`arXiv:2111.07643`).

## Main declarations

* `Papers.arxiv_2111_07643.pawGraph`, `clockwiseDiamondGraph`,
  `clockwiseDiamondGraph_iso_diamondGraph`, `path4Motif`, `cycle4Motif`, `pawMotif`,
  `diamondMotif`, `complete4Motif`, `sisOrder4Motifs`, `expectedMotifCount_eq_zero_of_hasTriangle`
* `Papers.arxiv_2111_07643.hasDerivAt_sis_SSS`, `hasDerivAt_sis_SIS`, `hasDerivAt_sis_SSI`,
  `hasDerivAt_sis_SII`, `hasDerivAt_sis_ISI`, `hasDerivAt_sis_III`, `hasDerivAt_sis_SSStr`,
  `hasDerivAt_sis_SSItr`, `hasDerivAt_sis_SIItr`, `hasDerivAt_sis_IIItr`
* `Papers.arxiv_2111_07643.sisOrder3Hierarchy`, `hasDerivAt_sisOrder3Hierarchy`
* `Papers.arxiv_2111_07643.counterexample_literal_mf8_diamond`,
  `counterexample_literal_mf14_diamond`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Appendix `\ref{sec:MFSIS3}` (`\eqref{eq:xdotblock3sis}`, lines 2185–2278): all order-3 SIS
    moment ODEs (`Q₃₄` rows 1–10 at lines 2227–2236 and display equations `\eqref{eq:mf7}`–
    `\eqref{eq:mf11}`, `\eqref{eq:mf13}`–`\eqref{eq:mf15}`), block matrices, and diamond-subscript
    discrepancy counterexamples.

## Formalization Notes

- Compiled `\eqref{eq:mf8}` (lines 2261–2262, `d/dt [SSI]`) prints `-2 β [IISIsqi]` instead of
  `-2 β [IISSsqi]` (`counterexample_literal_mf8_diamond`).
- Compiled `\eqref{eq:mf14}` (lines 2272–2273, `d/dt [SIItr]`) prints
  `-2 β [IIISsqi] + 2 β [ISISsqi] + 2 β [IIISsqi]` (canceling `IIISsqi`) instead of
  `-2 β [IIISsqi] + 2 β [ISISsqi] + 2 β [IISSsqi]` (`counterexample_literal_mf14_diamond`).
- Note that compiled `\eqref{eq:mf9}` (`d/dt [SII]`) matches `Q₃₄` exactly once `IISIsqi`
  (susceptible node of degree 2) and `IIISsqi` (susceptible node of degree 3) are distinguished
  according to `Q₃₄`.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

open Matrix

section OrderFourMotifs

/-- Boolean adjacency predicate for the paw graph (`K₃` on `{0, 1, 2}` plus tail `{2, 3}`). -/
def pawAdjBool (u v : Fin 4) : Bool :=
  (u == 0 && (v == 1 || v == 2)) || (u == 1 && (v == 0 || v == 2)) ||
  (u == 2 && (v == 0 || v == 1 || v == 3)) || (u == 3 && v == 2)

/-- 4-vertex paw graph (`\motstr`): triangle `{0, 1, 2}` with tail edge `{2, 3}`. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj u v := pawAdjBool u v = true
  symm := ⟨fun {u v} h ↦ by revert u v h; decide⟩
  loopless := ⟨by decide⟩

/-- Definitional expansion of `pawGraph.Adj`. -/
theorem pawGraph_def (u v : Fin 4) : pawGraph.Adj u v = (pawAdjBool u v = true) := rfl

/-- Characterization of `pawGraph.Adj`. -/
@[simp, grind =]
theorem pawGraph_adj {u v : Fin 4} : pawGraph.Adj u v ↔ pawAdjBool u v = true := Iff.rfl

instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj := fun u v ↦
  decidable_of_iff (pawAdjBool u v = true) pawGraph_adj.symm

/-- Clockwise-indexed 4-vertex diamond motif graph (`\motsqi`: `4`-cycle `0-1-2-3-0` with chord
`{0, 2}`), defined directly from canonical upstream `SimpleGraph.diamondGraph` by swapping vertices
`0` and `1` so that vertices `0, 2` have degree `3` and vertices `1, 3` have degree `2`. -/
def clockwiseDiamondGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.diamondGraph.comap (Equiv.swap (0 : Fin 4) 1).toEmbedding

/-- Definitional expansion of `clockwiseDiamondGraph`. -/
theorem clockwiseDiamondGraph_def :
    clockwiseDiamondGraph =
      SimpleGraph.diamondGraph.comap (Equiv.swap (0 : Fin 4) 1).toEmbedding := rfl

/-- Graph isomorphism `clockwiseDiamondGraph ≃g SimpleGraph.diamondGraph`. -/
def clockwiseDiamondGraph_iso_diamondGraph :
    clockwiseDiamondGraph ≃g SimpleGraph.diamondGraph where
  toEquiv := Equiv.swap 0 1
  map_rel_iff' := Iff.rfl

instance instDecidableRelClockwiseDiamondGraphAdj : DecidableRel clockwiseDiamondGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (SimpleGraph.diamondGraph.Adj (Equiv.swap 0 1 u) (Equiv.swap 0 1 v)))

/-- Boolean adjacency predicate for `clockwiseDiamondGraph` (`0-1-2-3-0` with chord `{0, 2}`). -/
def clockwiseDiamondAdjBool (u v : Fin 4) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 3)) || (u == 1 && (v == 0 || v == 2)) ||
  (u == 2 && (v == 0 || v == 1 || v == 3)) || (u == 3 && (v == 0 || v == 2))

/-- Boolean adjacency characterization of `clockwiseDiamondGraph.Adj`. -/
theorem clockwiseDiamondGraph_adj_bool {u v : Fin 4} :
    clockwiseDiamondGraph.Adj u v ↔ clockwiseDiamondAdjBool u v = true := by
  change SimpleGraph.diamondGraph.Adj (Equiv.swap 0 1 u) (Equiv.swap 0 1 v) ↔ _
  fin_cases u <;> fin_cases v <;> decide

/-- `P₄` path motif on `Fin 4`. -/
def path4Motif {n : ℕ} (a b c d : Fin n) : Motif 4 n where
  a := SimpleGraph.pathGraph 4
  x := ![a, b, c, d]

@[simp] theorem path4Motif_a {n : ℕ} (a b c d : Fin n) :
    (path4Motif a b c d).a = SimpleGraph.pathGraph 4 := rfl
@[simp] theorem path4Motif_x {n : ℕ} (a b c d : Fin n) :
    (path4Motif a b c d).x = ![a, b, c, d] := rfl

/-- `C₄` cycle motif on `Fin 4`. -/
def cycle4Motif {n : ℕ} (a b c d : Fin n) : Motif 4 n where
  a := SimpleGraph.cycleGraph 4
  x := ![a, b, c, d]

@[simp] theorem cycle4Motif_a {n : ℕ} (a b c d : Fin n) :
    (cycle4Motif a b c d).a = SimpleGraph.cycleGraph 4 := rfl
@[simp] theorem cycle4Motif_x {n : ℕ} (a b c d : Fin n) :
    (cycle4Motif a b c d).x = ![a, b, c, d] := rfl

/-- Paw motif on `pawGraph` (`Fin 4`). -/
def pawMotif {n : ℕ} (a b c d : Fin n) : Motif 4 n where
  a := pawGraph
  x := ![a, b, c, d]

@[simp] theorem pawMotif_a {n : ℕ} (a b c d : Fin n) :
    (pawMotif a b c d).a = pawGraph := rfl
@[simp] theorem pawMotif_x {n : ℕ} (a b c d : Fin n) :
    (pawMotif a b c d).x = ![a, b, c, d] := rfl

/-- Diamond motif on `clockwiseDiamondGraph` (`Fin 4`, chord `{0, 2}`). -/
def diamondMotif {n : ℕ} (a b c d : Fin n) : Motif 4 n where
  a := clockwiseDiamondGraph
  x := ![a, b, c, d]

@[simp] theorem diamondMotif_a {n : ℕ} (a b c d : Fin n) :
    (diamondMotif a b c d).a = clockwiseDiamondGraph := rfl
@[simp] theorem diamondMotif_x {n : ℕ} (a b c d : Fin n) :
    (diamondMotif a b c d).x = ![a, b, c, d] := rfl

/-- Complete `K₄` motif on `Fin 4`. -/
def complete4Motif {n : ℕ} (a b c d : Fin n) : Motif 4 n where
  a := ⊤
  x := ![a, b, c, d]

@[simp] theorem complete4Motif_a {n : ℕ} (a b c d : Fin n) :
    (complete4Motif a b c d).a = ⊤ := rfl
@[simp] theorem complete4Motif_x {n : ℕ} (a b c d : Fin n) :
    (complete4Motif a b c d).x = ![a, b, c, d] := rfl

/-- Canonical 28 order-4 SIS motifs indexing the columns of `Q₃₄` (`article2col.tex`, line 2225).
-/
def sisOrder4Motifs (i : Fin 28) : Motif 4 2 :=
  match i.1 with
  | 0  => path4Motif 0 0 0 1       -- SSSI
  | 1  => starThreeMotif 0 0 0 1  -- SSSItre
  | 2  => cycle4Motif 0 0 0 1     -- SSSIsqo
  | 3  => pawMotif 0 1 0 0        -- SSSIstr
  | 4  => diamondMotif 0 0 1 0    -- SISSsqi
  | 5  => path4Motif 0 1 0 1      -- SISI
  | 6  => cycle4Motif 0 1 0 1     -- SISIsqo
  | 7  => pawMotif 0 1 1 0        -- SISIstr
  | 8  => diamondMotif 1 0 1 0    -- SISIsqi
  | 9  => path4Motif 1 0 0 1      -- ISSI
  | 10 => starThreeMotif 0 0 1 1  -- SSIItre
  | 11 => cycle4Motif 0 0 1 1     -- SSIIsqo
  | 12 => pawMotif 0 1 0 1        -- ISSIstr
  | 13 => pawMotif 1 1 0 0        -- SSIIstr
  | 14 => diamondMotif 0 0 1 1    -- IISSsqi
  | 15 => path4Motif 1 0 1 1      -- IISI
  | 16 => cycle4Motif 0 1 1 1     -- SIIIsqo
  | 17 => pawMotif 0 1 1 1        -- IISIstr
  | 18 => diamondMotif 1 0 1 1    -- IISIsqi (S at deg-2 vertex)
  | 19 => starThreeMotif 1 0 1 1  -- ISIItre
  | 20 => pawMotif 1 1 0 1        -- ISIIstr
  | 21 => diamondMotif 0 1 1 1    -- IIISsqi (S at deg-3 vertex)
  | 22 => pawMotif 0 0 0 1        -- ISSSstr
  | 23 => diamondMotif 0 0 0 1    -- ISSSsqi
  | 24 => complete4Motif 0 0 0 1  -- SSSIsqii
  | 25 => diamondMotif 0 1 0 1    -- ISISsqi
  | 26 => complete4Motif 0 0 1 1  -- SSIIsqii
  | _  => complete4Motif 0 1 1 1  -- SIIIsqii

/-- Vanishing on triangle-free graphs: if `G.CliqueFree 3` and `M.a` contains a triangle, then
`expectedMotifCount G r P₀ t M = 0`. -/
theorem expectedMotifCount_eq_zero_of_hasTriangle {V : Type*} [Fintype V] [DecidableEq V]
    {m n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (htf : G.CliqueFree 3)
    (r : ReactionRates n) (P₀ : (V → Fin n) → ℝ) (t : ℝ) (M : Motif m n)
    (h3 : ∃ u v w : Fin m, M.a.Adj u v ∧ M.a.Adj v w ∧ M.a.Adj u w) :
    expectedMotifCount G r P₀ t M = 0 := by
  classical
  simp only [expectedMotifCount_def, expectedObs_def]
  refine Finset.sum_eq_zero fun X _ ↦ ?_
  have hc : motifCount G X M = 0 := by
    rw [motifCount_eq_sum]
    refine Finset.sum_eq_zero fun ι _ ↦ ite_eq_right_iff.mpr fun hocc ↦ False.elim ?_
    rcases h3 with ⟨u, v, w, huv, hvw, huw⟩
    have ha := ((motifOccursAt_iff G X M ι).mp hocc).1
    have hguv : G.Adj (ι u) (ι v) := (ha u v).mpr huv
    have hgvw : G.Adj (ι v) (ι w) := (ha v w).mpr hvw
    have hguw : G.Adj (ι u) (ι w) := (ha u w).mpr huw
    have huv_ne : ι u ≠ ι v := hguv.ne
    have hvw_ne : ι v ≠ ι w := hgvw.ne
    have huw_ne : ι u ≠ ι w := hguw.ne
    refine htf ({ι u, ι v, ι w} : Finset V) ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      exacts [(hab rfl).elim, hguv, hguw, hguv.symm, (hab rfl).elim, hgvw,
        hguw.symm, hgvw.symm, (hab rfl).elim]
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hvw_ne]
      · simp [huv_ne, huw_ne]
  simp [hc]

/-- Triangle witness in `pawGraph`. -/
theorem pawGraph_hasTriangle : ∃ u v w : Fin 4,
    pawGraph.Adj u v ∧ pawGraph.Adj v w ∧ pawGraph.Adj u w := ⟨0, 1, 2, by decide⟩

/-- Triangle witness in `clockwiseDiamondGraph`. -/
theorem clockwiseDiamondGraph_hasTriangle : ∃ u v w : Fin 4,
    clockwiseDiamondGraph.Adj u v ∧ clockwiseDiamondGraph.Adj v w ∧
      clockwiseDiamondGraph.Adj u w := ⟨0, 1, 2, by decide⟩

/-- Triangle witness in `(⊤ : SimpleGraph (Fin 4))`. -/
theorem complete4_hasTriangle : ∃ u v w : Fin 4,
    (⊤ : SimpleGraph (Fin 4)).Adj u v ∧ (⊤ : SimpleGraph (Fin 4)).Adj v w ∧
      (⊤ : SimpleGraph (Fin 4)).Adj u w := ⟨0, 1, 2, by decide⟩

/-- Triangle witness in `(⊤ : SimpleGraph (Fin 3))`. -/
theorem triangle_hasTriangle : ∃ u v w : Fin 3,
    (⊤ : SimpleGraph (Fin 3)).Adj u v ∧ (⊤ : SimpleGraph (Fin 3)).Adj v w ∧
      (⊤ : SimpleGraph (Fin 3)).Adj u w := ⟨0, 1, 2, by decide⟩

end OrderFourMotifs

section OrderThreeDerivations

private lemma filter_fin3_0 :
    (Finset.univ.filter fun S : Finset (Fin 3) ↦ (0 : Fin 3) ∈ S) =
      {{0}, {0, 1}, {0, 2}, {0, 1, 2}} := by decide

private lemma filter_fin3_1 :
    (Finset.univ.filter fun S : Finset (Fin 3) ↦ (1 : Fin 3) ∈ S) =
      {{1}, {0, 1}, {1, 2}, {0, 1, 2}} := by decide

private def adjExtBool (adj3 : Fin 3 → Fin 3 → Bool) (S : Finset (Fin 3))
    (u v : Fin 4) : Bool :=
  Fin.lastCases (Fin.lastCases false (fun j ↦ decide (j ∈ S)))
    (fun i ↦ Fin.lastCases (decide (i ∈ S)) (fun j ↦ adj3 i j)) u v

private lemma extendGraphLast_path3_adj_iff (S : Finset (Fin 3)) (u v : Fin 4) :
    (extendGraphLast (SimpleGraph.pathGraph 3) S).Adj u v ↔
      adjExtBool (fun a b : Fin 3 ↦ (a.1 + 1 == b.1 || b.1 + 1 == a.1)) S u v = true := by
  induction u using Fin.lastCases <;> induction v using Fin.lastCases
  · simp only [adjExtBool, Fin.lastCases_last, extendGraphLast_adj_last_last, Bool.false_eq_true]
  · rename_i j
    simp only [adjExtBool, Fin.lastCases_last, Fin.lastCases_castSucc,
      extendGraphLast_adj_last_castSucc, decide_eq_true_eq]
  · rename_i i
    simp only [adjExtBool, Fin.lastCases_last, Fin.lastCases_castSucc,
      extendGraphLast_adj_castSucc_last, decide_eq_true_eq]
  · rename_i i j
    simp only [adjExtBool, Fin.lastCases_castSucc, extendGraphLast_adj_castSucc,
      SimpleGraph.pathGraph_adj]
    fin_cases i <;> fin_cases j <;> decide

private lemma extendGraphLast_top3_adj_iff (S : Finset (Fin 3)) (u v : Fin 4) :
    (extendGraphLast (⊤ : SimpleGraph (Fin 3)) S).Adj u v ↔
      adjExtBool (fun a b : Fin 3 ↦ a != b) S u v = true := by
  induction u using Fin.lastCases <;> induction v using Fin.lastCases
  · simp only [adjExtBool, Fin.lastCases_last, extendGraphLast_adj_last_last, Bool.false_eq_true]
  · rename_i j
    simp only [adjExtBool, Fin.lastCases_last, Fin.lastCases_castSucc,
      extendGraphLast_adj_last_castSucc, decide_eq_true_eq]
  · rename_i i
    simp only [adjExtBool, Fin.lastCases_last, Fin.lastCases_castSucc,
      extendGraphLast_adj_castSucc_last, decide_eq_true_eq]
  · rename_i i j
    simp only [adjExtBool, Fin.lastCases_castSucc, extendGraphLast_adj_castSucc,
      SimpleGraph.top_adj]
    fin_cases i <;> fin_cases j <;> decide

private lemma path4_adj_iff (u v : Fin 4) :
    (SimpleGraph.pathGraph 4).Adj u v ↔ (u.1 + 1 == v.1 || v.1 + 1 == u.1) = true := by
  rw [SimpleGraph.pathGraph_adj]; fin_cases u <;> fin_cases v <;> decide

private lemma cycle4_adj_iff (u v : Fin 4) :
    (SimpleGraph.cycleGraph 4).Adj u v ↔
      ((u == 0 && (v == 1 || v == 3)) || (u == 1 && (v == 0 || v == 2)) ||
       (u == 2 && (v == 1 || v == 3)) || (u == 3 && (v == 2 || v == 0))) = true := by
  fin_cases u <;> fin_cases v <;> decide

private lemma star3_adj_iff (u v : Fin 4) :
    starThreeGraph.Adj u v ↔ ((u == 1 && v != 1) || (v == 1 && u != 1)) = true := by
  fin_cases u <;> fin_cases v <;> decide

private lemma top4_adj_iff (u v : Fin 4) :
    (⊤ : SimpleGraph (Fin 4)).Adj u v ↔ (u != v) = true := by
  fin_cases u <;> fin_cases v <;> decide

private lemma exp_iso_ext_path3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) (M₃ : Motif 3 2) (hMa : M₃.a = SimpleGraph.pathGraph 3) (S : Finset (Fin 3))
    (M₂ : Motif 4 2) (f g : Fin 4 → Fin 4)
    (hl : ∀ x : Fin 4, g (f x) = x) (hr : ∀ x : Fin 4, f (g x) = x)
    (b2 : Fin 4 → Fin 4 → Bool) (hb2 : ∀ u v : Fin 4, M₂.a.Adj u v ↔ b2 u v = true)
    (ha : ∀ i j : Fin 4,
      adjExtBool (fun a b : Fin 3 ↦ (a.1 + 1 == b.1 || b.1 + 1 == a.1)) S i j = b2 (f i) (f j))
    (hx : ∀ i : Fin 4, (extendMotifLast M₃ 1 S).x i = M₂.x (f i)) :
    expectedMotifCount G r P₀ t (extendMotifLast M₃ 1 S) = expectedMotifCount G r P₀ t M₂ := by
  refine expectedMotifCount_congr G r P₀ t ⟨{
    toEquiv := ⟨f, g, hl, hr⟩
    map_rel_iff' := @fun i j ↦ by
      change M₂.a.Adj (f i) (f j) ↔ (extendMotifLast M₃ 1 S).a.Adj i j
      rw [extendMotifLast_a, hMa, extendGraphLast_path3_adj_iff, hb2, ha i j] },
    fun q ↦ (hx q).symm⟩

private lemma exp_iso_ext_top3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) (M₃ : Motif 3 2) (hMa : M₃.a = ⊤) (S : Finset (Fin 3))
    (M₂ : Motif 4 2) (f g : Fin 4 → Fin 4)
    (hl : ∀ x : Fin 4, g (f x) = x) (hr : ∀ x : Fin 4, f (g x) = x)
    (b2 : Fin 4 → Fin 4 → Bool) (hb2 : ∀ u v : Fin 4, M₂.a.Adj u v ↔ b2 u v = true)
    (ha : ∀ i j : Fin 4,
      adjExtBool (fun a b : Fin 3 ↦ a != b) S i j = b2 (f i) (f j))
    (hx : ∀ i : Fin 4, (extendMotifLast M₃ 1 S).x i = M₂.x (f i)) :
    expectedMotifCount G r P₀ t (extendMotifLast M₃ 1 S) = expectedMotifCount G r P₀ t M₂ := by
  refine expectedMotifCount_congr G r P₀ t ⟨{
    toEquiv := ⟨f, g, hl, hr⟩
    map_rel_iff' := @fun i j ↦ by
      change M₂.a.Adj (f i) (f j) ↔ (extendMotifLast M₃ 1 S).a.Adj i j
      rw [extendMotifLast_a, hMa, extendGraphLast_top3_adj_iff, hb2, ha i j] },
    fun q ↦ (hx q).symm⟩

private lemma extSum_SSS_0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) :
    ∑ M' ∈ motifExtSet (chainThreeMotif 0 0 0) 0 1, expectedMotifCount G r P₀ t M' =
      expectedMotifCount G r P₀ t (path4Motif 0 0 0 1) +
        expectedMotifCount G r P₀ t (pawMotif 0 1 0 0) +
        expectedMotifCount G r P₀ t (cycle4Motif 0 0 0 1) +
        expectedMotifCount G r P₀ t (diamondMotif 0 0 1 0) := by
  rw [sum_motifExtSet_eq_sum_filter, filter_fin3_0,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    exp_iso_ext_path3 G r P₀ t _ rfl {0} (path4Motif 0 0 0 1) ![2, 1, 0, 3] ![2, 1, 0, 3]
      (by decide) (by decide) _ path4_adj_iff (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1} (pawMotif 0 1 0 0) ![0, 2, 3, 1] ![0, 3, 1, 2]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 2} (cycle4Motif 0 0 0 1) ![0, 1, 2, 3] ![0, 1, 2, 3]
      (by decide) (by decide) _ cycle4_adj_iff (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1, 2} (diamondMotif 0 0 1 0) ![1, 0, 3, 2] ![1, 0, 3, 2]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide)]
  ring

private lemma extSum_SSS_1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) :
    ∑ M' ∈ motifExtSet (chainThreeMotif 0 0 0) 1 1, expectedMotifCount G r P₀ t M' =
      expectedMotifCount G r P₀ t (starThreeMotif 0 0 0 1) +
        2 * expectedMotifCount G r P₀ t (pawMotif 0 1 0 0) +
        expectedMotifCount G r P₀ t (diamondMotif 0 0 1 0) := by
  rw [sum_motifExtSet_eq_sum_filter, filter_fin3_1,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    exp_iso_ext_path3 G r P₀ t _ rfl {1} (starThreeMotif 0 0 0 1) ![0, 1, 2, 3] ![0, 1, 2, 3]
      (by decide) (by decide) _ star3_adj_iff (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1} (pawMotif 0 1 0 0) ![0, 2, 3, 1] ![0, 3, 1, 2]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {1, 2} (pawMotif 0 1 0 0) ![3, 2, 0, 1] ![2, 3, 1, 0]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1, 2} (diamondMotif 0 0 1 0) ![1, 0, 3, 2] ![1, 0, 3, 2]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide)]
  ring

private lemma extSum_SIS_0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) :
    ∑ M' ∈ motifExtSet (chainThreeMotif 0 1 0) 0 1, expectedMotifCount G r P₀ t M' =
      expectedMotifCount G r P₀ t (path4Motif 0 1 0 1) +
        expectedMotifCount G r P₀ t (pawMotif 0 1 1 0) +
        expectedMotifCount G r P₀ t (cycle4Motif 0 1 0 1) +
        expectedMotifCount G r P₀ t (diamondMotif 1 0 1 0) := by
  rw [sum_motifExtSet_eq_sum_filter, filter_fin3_0,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    exp_iso_ext_path3 G r P₀ t _ rfl {0} (path4Motif 0 1 0 1) ![2, 1, 0, 3] ![2, 1, 0, 3]
      (by decide) (by decide) _ path4_adj_iff (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1} (pawMotif 0 1 1 0) ![0, 2, 3, 1] ![0, 3, 1, 2]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 2} (cycle4Motif 0 1 0 1) ![0, 1, 2, 3] ![0, 1, 2, 3]
      (by decide) (by decide) _ cycle4_adj_iff (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1, 2} (diamondMotif 1 0 1 0) ![1, 0, 3, 2] ![1, 0, 3, 2]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide)]
  ring

private lemma extSum_SSI_0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) :
    ∑ M' ∈ motifExtSet (chainThreeMotif 0 0 1) 0 1, expectedMotifCount G r P₀ t M' =
      expectedMotifCount G r P₀ t (path4Motif 1 0 0 1) +
        expectedMotifCount G r P₀ t (pawMotif 0 1 0 1) +
        expectedMotifCount G r P₀ t (cycle4Motif 0 0 1 1) +
        expectedMotifCount G r P₀ t (diamondMotif 0 0 1 1) := by
  rw [sum_motifExtSet_eq_sum_filter, filter_fin3_0,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    exp_iso_ext_path3 G r P₀ t _ rfl {0} (path4Motif 1 0 0 1) ![1, 2, 3, 0] ![3, 0, 1, 2]
      (by decide) (by decide) _ path4_adj_iff (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1} (pawMotif 0 1 0 1) ![0, 2, 3, 1] ![0, 3, 1, 2]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 2} (cycle4Motif 0 0 1 1) ![0, 1, 2, 3] ![0, 1, 2, 3]
      (by decide) (by decide) _ cycle4_adj_iff (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1, 2} (diamondMotif 0 0 1 1) ![1, 0, 3, 2] ![1, 0, 3, 2]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide)]
  ring

private lemma extSum_SSI_1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) :
    ∑ M' ∈ motifExtSet (chainThreeMotif 0 0 1) 1 1, expectedMotifCount G r P₀ t M' =
      expectedMotifCount G r P₀ t (starThreeMotif 0 0 1 1) +
        expectedMotifCount G r P₀ t (pawMotif 0 1 0 1) +
        expectedMotifCount G r P₀ t (pawMotif 1 1 0 0) +
        expectedMotifCount G r P₀ t (diamondMotif 0 0 1 1) := by
  rw [sum_motifExtSet_eq_sum_filter, filter_fin3_1,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    exp_iso_ext_path3 G r P₀ t _ rfl {1} (starThreeMotif 0 0 1 1) ![0, 1, 2, 3] ![0, 1, 2, 3]
      (by decide) (by decide) _ star3_adj_iff (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1} (pawMotif 0 1 0 1) ![0, 2, 3, 1] ![0, 3, 1, 2]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {1, 2} (pawMotif 1 1 0 0) ![3, 2, 0, 1] ![2, 3, 1, 0]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1, 2} (diamondMotif 0 0 1 1) ![1, 0, 3, 2] ![1, 0, 3, 2]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide)]
  ring

private lemma extSum_SII_0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) :
    ∑ M' ∈ motifExtSet (chainThreeMotif 0 1 1) 0 1, expectedMotifCount G r P₀ t M' =
      expectedMotifCount G r P₀ t (path4Motif 1 0 1 1) +
        expectedMotifCount G r P₀ t (pawMotif 0 1 1 1) +
        expectedMotifCount G r P₀ t (cycle4Motif 0 1 1 1) +
        expectedMotifCount G r P₀ t (diamondMotif 1 0 1 1) := by
  rw [sum_motifExtSet_eq_sum_filter, filter_fin3_0,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    exp_iso_ext_path3 G r P₀ t _ rfl {0} (path4Motif 1 0 1 1) ![1, 2, 3, 0] ![3, 0, 1, 2]
      (by decide) (by decide) _ path4_adj_iff (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1} (pawMotif 0 1 1 1) ![0, 2, 3, 1] ![0, 3, 1, 2]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 2} (cycle4Motif 0 1 1 1) ![0, 1, 2, 3] ![0, 1, 2, 3]
      (by decide) (by decide) _ cycle4_adj_iff (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1, 2} (diamondMotif 1 0 1 1) ![1, 0, 3, 2] ![1, 0, 3, 2]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide)]
  ring

private lemma extSum_ISI_1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) :
    ∑ M' ∈ motifExtSet (chainThreeMotif 1 0 1) 1 1, expectedMotifCount G r P₀ t M' =
      expectedMotifCount G r P₀ t (starThreeMotif 1 0 1 1) +
        2 * expectedMotifCount G r P₀ t (pawMotif 1 1 0 1) +
        expectedMotifCount G r P₀ t (diamondMotif 0 1 1 1) := by
  rw [sum_motifExtSet_eq_sum_filter, filter_fin3_1,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    exp_iso_ext_path3 G r P₀ t _ rfl {1} (starThreeMotif 1 0 1 1) ![0, 1, 2, 3] ![0, 1, 2, 3]
      (by decide) (by decide) _ star3_adj_iff (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1} (pawMotif 1 1 0 1) ![0, 2, 3, 1] ![0, 3, 1, 2]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {1, 2} (pawMotif 1 1 0 1) ![3, 2, 0, 1] ![2, 3, 1, 0]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_path3 G r P₀ t _ rfl {0, 1, 2} (diamondMotif 0 1 1 1) ![1, 0, 3, 2] ![1, 0, 3, 2]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide)]
  ring

private lemma extSum_SSStr_0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) :
    ∑ M' ∈ motifExtSet (triangleMotif 0 0 0) 0 1, expectedMotifCount G r P₀ t M' =
      expectedMotifCount G r P₀ t (pawMotif 0 0 0 1) +
        2 * expectedMotifCount G r P₀ t (diamondMotif 0 0 0 1) +
        expectedMotifCount G r P₀ t (complete4Motif 0 0 0 1) := by
  rw [sum_motifExtSet_eq_sum_filter, filter_fin3_0,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    exp_iso_ext_top3 G r P₀ t _ rfl {0} (pawMotif 0 0 0 1) ![2, 0, 1, 3] ![1, 2, 0, 3]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_top3 G r P₀ t _ rfl {0, 1} (diamondMotif 0 0 0 1) ![0, 2, 1, 3] ![0, 2, 1, 3]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide),
    exp_iso_ext_top3 G r P₀ t _ rfl {0, 2} (diamondMotif 0 0 0 1) ![0, 1, 2, 3] ![0, 1, 2, 3]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide),
    exp_iso_ext_top3 G r P₀ t _ rfl {0, 1, 2} (complete4Motif 0 0 0 1) ![0, 1, 2, 3]
      ![0, 1, 2, 3] (by decide) (by decide) _ top4_adj_iff (by decide) (by decide)]
  ring

private lemma extSum_SSItr_0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) :
    ∑ M' ∈ motifExtSet (triangleMotif 0 0 1) 0 1, expectedMotifCount G r P₀ t M' =
      expectedMotifCount G r P₀ t (pawMotif 0 1 0 1) +
        expectedMotifCount G r P₀ t (diamondMotif 0 1 0 1) +
        expectedMotifCount G r P₀ t (diamondMotif 0 0 1 1) +
        expectedMotifCount G r P₀ t (complete4Motif 0 0 1 1) := by
  rw [sum_motifExtSet_eq_sum_filter, filter_fin3_0,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    exp_iso_ext_top3 G r P₀ t _ rfl {0} (pawMotif 0 1 0 1) ![2, 0, 1, 3] ![1, 2, 0, 3]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_top3 G r P₀ t _ rfl {0, 1} (diamondMotif 0 1 0 1) ![0, 2, 1, 3] ![0, 2, 1, 3]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide),
    exp_iso_ext_top3 G r P₀ t _ rfl {0, 2} (diamondMotif 0 0 1 1) ![0, 1, 2, 3] ![0, 1, 2, 3]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide),
    exp_iso_ext_top3 G r P₀ t _ rfl {0, 1, 2} (complete4Motif 0 0 1 1) ![0, 1, 2, 3]
      ![0, 1, 2, 3] (by decide) (by decide) _ top4_adj_iff (by decide) (by decide)]
  ring

private lemma extSum_SIItr_0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) :
    ∑ M' ∈ motifExtSet (triangleMotif 0 1 1) 0 1, expectedMotifCount G r P₀ t M' =
      expectedMotifCount G r P₀ t (pawMotif 1 1 0 1) +
        2 * expectedMotifCount G r P₀ t (diamondMotif 0 1 1 1) +
        expectedMotifCount G r P₀ t (complete4Motif 0 1 1 1) := by
  rw [sum_motifExtSet_eq_sum_filter, filter_fin3_0,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    exp_iso_ext_top3 G r P₀ t _ rfl {0} (pawMotif 1 1 0 1) ![2, 0, 1, 3] ![1, 2, 0, 3]
      (by decide) (by decide) _ (fun u v ↦ pawGraph_adj) (by decide) (by decide),
    exp_iso_ext_top3 G r P₀ t _ rfl {0, 1} (diamondMotif 0 1 1 1) ![0, 2, 1, 3] ![0, 2, 1, 3]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide),
    exp_iso_ext_top3 G r P₀ t _ rfl {0, 2} (diamondMotif 0 1 1 1) ![0, 1, 2, 3] ![0, 1, 2, 3]
      (by decide) (by decide) _ (fun u v ↦ clockwiseDiamondGraph_adj_bool) (by decide) (by decide),
    exp_iso_ext_top3 G r P₀ t _ rfl {0, 1, 2} (complete4Motif 0 1 1 1) ![0, 1, 2, 3]
      ![0, 1, 2, 3] (by decide) (by decide) _ top4_adj_iff (by decide) (by decide)]
  ring

private lemma extSum_congr_rev {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) {a b c : Fin 2} (p : Fin 3) :
    ∑ M' ∈ motifExtSet (chainThreeMotif a b c) p 1, expectedMotifCount G r P₀ t M' =
      ∑ M' ∈ motifExtSet (chainThreeMotif c b a) (Fin.revPerm p) 1,
        expectedMotifCount G r P₀ t M' :=
  motifExtSet_sum_congr (chainThreeMotif_rev_iso a b c) p 1 _
    fun ⟨e⟩ ↦ expectedMotifCount_congr G r P₀ t e

private def triPermIso (a b c a' b' c' : Fin 2) (e : Fin 3 ≃ Fin 3)
    (hx : ∀ q : Fin 3, ![a, b, c] q = ![a', b', c'] (e q)) :
    triangleMotif a b c ≃ₘ triangleMotif a' b' c' where
  graphIso :=
    { toEquiv := e
      map_rel_iff' := @fun p q ↦ by simp [triangleMotif_a, e.injective.eq_iff] }
  map_x q := (hx q).symm

private lemma extSum_congr_tri {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ReactionRates 2) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) (a b c a' b' c' : Fin 2) (e : Fin 3 ≃ Fin 3)
    (hx : ∀ q : Fin 3, ![a, b, c] q = ![a', b', c'] (e q)) (p : Fin 3) :
    ∑ M' ∈ motifExtSet (triangleMotif a b c) p 1, expectedMotifCount G r P₀ t M' =
      ∑ M' ∈ motifExtSet (triangleMotif a' b' c') (e p) 1,
        expectedMotifCount G r P₀ t M' :=
  motifExtSet_sum_congr (triPermIso a b c a' b' c' e hx) p 1 _
    fun ⟨iso⟩ ↦ expectedMotifCount_congr G r P₀ t iso

private lemma cdeg_chain_0 (a b c : Fin 2) :
    (chainThreeMotif a b c).cDegree 0 1 = if b = 1 then 1 else 0 := by
  classical rw [Motif.cDegree_def, Fin.sum_univ_three]
  simp [chainThreeMotif_a, SimpleGraph.pathGraph_adj, Fin.isValue]

private lemma cdeg_chain_1 (a b c : Fin 2) :
    (chainThreeMotif a b c).cDegree 1 1 =
      (if a = 1 then 1 else 0) + (if c = 1 then 1 else 0) := by
  classical rw [Motif.cDegree_def, Fin.sum_univ_three]
  simp [chainThreeMotif_a, SimpleGraph.pathGraph_adj, Fin.isValue]

private lemma cdeg_chain_2 (a b c : Fin 2) :
    (chainThreeMotif a b c).cDegree 2 1 = if b = 1 then 1 else 0 := by
  classical rw [Motif.cDegree_def, Fin.sum_univ_three]
  simp [chainThreeMotif_a, SimpleGraph.pathGraph_adj, Fin.isValue]

private lemma cdeg_tri_0 (a b c : Fin 2) :
    (triangleMotif a b c).cDegree 0 1 =
      (if b = 1 then 1 else 0) + (if c = 1 then 1 else 0) := by
  classical rw [Motif.cDegree_def, Fin.sum_univ_three]
  simp [triangleMotif_a, Fin.isValue]

private lemma cdeg_tri_1 (a b c : Fin 2) :
    (triangleMotif a b c).cDegree 1 1 =
      (if a = 1 then 1 else 0) + (if c = 1 then 1 else 0) := by
  classical rw [Motif.cDegree_def, Fin.sum_univ_three]
  simp [triangleMotif_a, Fin.isValue]

private lemma cdeg_tri_2 (a b c : Fin 2) :
    (triangleMotif a b c).cDegree 2 1 =
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) := by
  classical rw [Motif.cDegree_def, Fin.sum_univ_three]
  simp [triangleMotif_a, Fin.isValue]

section OrderThreeODEs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ)

private lemma path3_rep_0 {a b c k : Fin 2} :
    (chainThreeMotif a b c).replaceLabel 0 k = chainThreeMotif k b c := by
  ext u v <;> [rfl; fin_cases u <;> rfl]

private lemma path3_rep_1 {a b c k : Fin 2} :
    (chainThreeMotif a b c).replaceLabel 1 k = chainThreeMotif a k c := by
  ext u v <;> [rfl; fin_cases u <;> rfl]

private lemma path3_rep_2 {a b c k : Fin 2} :
    (chainThreeMotif a b c).replaceLabel 2 k = chainThreeMotif a b k := by
  ext u v <;> [rfl; fin_cases u <;> rfl]

private lemma tri3_rep_0 {a b c k : Fin 2} :
    (triangleMotif a b c).replaceLabel 0 k = triangleMotif k b c := by
  ext u v <;> [rfl; fin_cases u <;> rfl]

private lemma tri3_rep_1 {a b c k : Fin 2} :
    (triangleMotif a b c).replaceLabel 1 k = triangleMotif a k c := by
  ext u v <;> [rfl; fin_cases u <;> rfl]

private lemma tri3_rep_2 {a b c k : Fin 2} :
    (triangleMotif a b c).replaceLabel 2 k = triangleMotif a b k := by
  ext u v <;> [rfl; fin_cases u <;> rfl]

private lemma exp_chain_rev (a b c : Fin 2) :
    expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif a b c) =
      expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif c b a) :=
  expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (chainThreeMotif_rev_iso a b c)

private lemma exp_tri_perm (a b c a' b' c' : Fin 2) (e : Fin 3 ≃ Fin 3)
    (hx : ∀ q : Fin 3, ![a, b, c] q = ![a', b', c'] (e q)) :
    expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif a b c) =
      expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif a' b' c') :=
  expectedMotifCount_congr G (sisRates β γ) P₀ t₀ (triPermIso a b c a' b' c' e hx)

private lemma hasDerivAt_chainThree_sis_intro (a b c : Fin 2) {rhs : ℝ}
    (h :
      ((if a = 1 then
          -γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif a b c) +
            β * ((if b = 1 then (1 : ℝ) else 0) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 b c) +
              ∑ M' ∈ motifExtSet (chainThreeMotif 0 b c) 0 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M')
        else
          γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 b c) -
            β * ((if b = 1 then (1 : ℝ) else 0) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif a b c) +
              ∑ M' ∈ motifExtSet (chainThreeMotif a b c) 0 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M')) +
       (if b = 1 then
          -γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif a b c) +
            β * (((if a = 1 then (1 : ℝ) else 0) + (if c = 1 then 1 else 0)) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif a 0 c) +
              ∑ M' ∈ motifExtSet (chainThreeMotif a 0 c) 1 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M')
        else
          γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif a 1 c) -
            β * (((if a = 1 then (1 : ℝ) else 0) + (if c = 1 then 1 else 0)) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif a b c) +
              ∑ M' ∈ motifExtSet (chainThreeMotif a b c) 1 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M')) +
       (if c = 1 then
          -γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif a b c) +
            β * ((if b = 1 then (1 : ℝ) else 0) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif a b 0) +
              ∑ M' ∈ motifExtSet (chainThreeMotif 0 b a) 0 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M')
        else
          γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif a b 1) -
            β * ((if b = 1 then (1 : ℝ) else 0) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif a b c) +
              ∑ M' ∈ motifExtSet (chainThreeMotif c b a) 0 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M'))) = rhs) :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif a b c))
      rhs t₀ := by
  refine (hasDerivAt_expectedMotifCount_sisRates G β γ P₀ t₀ _).congr_deriv ?_
  rw [Fin.sum_univ_three]
  rw [show (chainThreeMotif a b c).x 0 = a from rfl,
    show (chainThreeMotif a b c).x 1 = b from rfl,
    show (chainThreeMotif a b c).x 2 = c from rfl]
  simp only [path3_rep_0, path3_rep_1, path3_rep_2, cdeg_chain_0, cdeg_chain_1, cdeg_chain_2,
    Nat.cast_ite, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
  · have hr0 := extSum_congr_rev G (sisRates β γ) P₀ t₀ (a := a) (b := b) (c := 0) 2
    rw [show Fin.revPerm (2 : Fin 3) = 0 from rfl] at hr0
    rw [hr0]; exact h
  · have hr0 := extSum_congr_rev G (sisRates β γ) P₀ t₀ (a := a) (b := b) (c := 0) 2
    have hr1 := extSum_congr_rev G (sisRates β γ) P₀ t₀ (a := a) (b := b) (c := 1) 2
    rw [show Fin.revPerm (2 : Fin 3) = 0 from rfl] at hr0 hr1
    rw [hr0, hr1]; exact h

/-- **SIS `[SSS]` order-3 ODE** (`Q₃₄` row 1, `article2col.tex` line 2227). -/
theorem hasDerivAt_sis_SSS :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 0 0))
      (γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 1 0) +
        2 * γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (path4Motif 0 0 0 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (starThreeMotif 0 0 0 1) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (cycle4Motif 0 0 0 1) -
        4 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 1 0 0) -
        3 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 0 1 0)) t₀ := by
  refine hasDerivAt_chainThree_sis_intro G β γ P₀ t₀ 0 0 0 ?_
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
  rw [extSum_SSS_0, extSum_SSS_1, exp_chain_rev G β γ P₀ t₀ 1 0 0]; ring

/-- **SIS `[SIS]` order-3 ODE (`\eqref{eq:mf7}`)**. -/
theorem hasDerivAt_sis_SIS :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 1 0))
      (2 * γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 1 1) -
        (2 * β + γ) * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 1 0) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (path4Motif 0 1 0 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (starThreeMotif 0 0 0 1) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (cycle4Motif 0 1 0 1) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 1 1 0) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 1 0 0) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 1 0 1 0) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 0 1 0)) t₀ := by
  refine hasDerivAt_chainThree_sis_intro G β γ P₀ t₀ 0 1 0 ?_
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
  rw [extSum_SIS_0, extSum_SSS_1, exp_chain_rev G β γ P₀ t₀ 1 1 0]; ring

/-- **SIS `[SSI]` order-3 ODE (repaired `\eqref{eq:mf8}` matching `Q₃₄` row 3)**. -/
theorem hasDerivAt_sis_SSI :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 0 1))
      (γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 1 1) +
        γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 1) -
        (β + γ) * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (path4Motif 1 0 0 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (path4Motif 0 0 0 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (starThreeMotif 0 0 1 1) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 1 0 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (cycle4Motif 0 0 1 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (cycle4Motif 0 0 0 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 1 0 0) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 1 1 0 0) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 0 1 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 0 1 0)) t₀ := by
  refine hasDerivAt_chainThree_sis_intro G β γ P₀ t₀ 0 0 1 ?_
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
  rw [extSum_SSI_0, extSum_SSI_1, extSum_SSS_0]; ring

/-- **SIS `[SII]` order-3 ODE (`\eqref{eq:mf9}`)**: matches `Q₃₄` row 4 (`IISIsqi` has `S` at
degree `2`, `diamondMotif 1 0 1 1`). -/
theorem hasDerivAt_sis_SII :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 0 1 1))
      (γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 1 1) -
        (β + 2 * γ) * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 1 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 1 0) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 0 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (path4Motif 1 0 1 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (path4Motif 0 1 0 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (starThreeMotif 0 0 1 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 1 0 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (cycle4Motif 0 1 1 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (cycle4Motif 0 1 0 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 1 1 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 1 1 0) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 1 1 0 0) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 0 1 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 1 0 1 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 1 0 1 0)) t₀ := by
  refine hasDerivAt_chainThree_sis_intro G β γ P₀ t₀ 0 1 1 ?_
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
  rw [extSum_SII_0, extSum_SSI_1, extSum_SIS_0]; ring

/-- **SIS `[ISI]` order-3 ODE (`\eqref{eq:mf10}`)**: matches `Q₃₄` row 5 (`IIISsqi` has `S` at
degree `3`, `diamondMotif 0 1 1 1`). -/
theorem hasDerivAt_sis_ISI :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 0 1))
      (γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 1 1) -
        2 * (β + γ) * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (path4Motif 1 0 0 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (starThreeMotif 1 0 1 1) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 1 1 0 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 1 0 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (cycle4Motif 0 0 1 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 1 1 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 0 1 1)) t₀ := by
  refine hasDerivAt_chainThree_sis_intro G β γ P₀ t₀ 1 0 1 ?_
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
  rw [extSum_SSI_0, extSum_ISI_1, exp_chain_rev G β γ P₀ t₀ 1 0 0]; ring

/-- **SIS `[III]` order-3 ODE (`\eqref{eq:mf11}`)**. -/
theorem hasDerivAt_sis_III :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (chainThreeMotif 1 1 1))
      (-3 * γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 1 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 0 1 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (chainThreeMotif 1 0 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (path4Motif 1 0 1 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (starThreeMotif 1 0 1 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 1 1 0 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (cycle4Motif 0 1 1 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 1 1 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 1 1 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 1 0 1 1)) t₀ := by
  refine hasDerivAt_chainThree_sis_intro G β γ P₀ t₀ 1 1 1 ?_
  simp only [Fin.isValue, ↓reduceIte]
  rw [extSum_SII_0, extSum_ISI_1, exp_chain_rev G β γ P₀ t₀ 1 1 0]; ring

private lemma hasDerivAt_triangle_sis_intro (a b c : Fin 2) {rhs : ℝ}
    (h :
      (if a = 1 then
          -γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif a b c) +
            β * (((if b = 1 then (1 : ℝ) else 0) + (if c = 1 then 1 else 0)) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 b c) +
              ∑ M' ∈ motifExtSet (triangleMotif 0 b c) 0 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M')
        else
          γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 1 b c) -
            β * (((if b = 1 then (1 : ℝ) else 0) + (if c = 1 then 1 else 0)) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif a b c) +
              ∑ M' ∈ motifExtSet (triangleMotif a b c) 0 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M')) +
       (if b = 1 then
          -γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif a b c) +
            β * (((if a = 1 then (1 : ℝ) else 0) + (if c = 1 then 1 else 0)) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif a 0 c) +
              ∑ M' ∈ motifExtSet (triangleMotif a 0 c) 1 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M')
        else
          γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif a 1 c) -
            β * (((if a = 1 then (1 : ℝ) else 0) + (if c = 1 then 1 else 0)) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif a b c) +
              ∑ M' ∈ motifExtSet (triangleMotif a b c) 1 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M')) +
       (if c = 1 then
          -γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif a b c) +
            β * (((if a = 1 then (1 : ℝ) else 0) + (if b = 1 then 1 else 0)) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif a b 0) +
              ∑ M' ∈ motifExtSet (triangleMotif a b 0) 2 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M')
        else
          γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif a b 1) -
            β * (((if a = 1 then (1 : ℝ) else 0) + (if b = 1 then 1 else 0)) *
              expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif a b c) +
              ∑ M' ∈ motifExtSet (triangleMotif a b c) 2 1,
                expectedMotifCount G (sisRates β γ) P₀ t₀ M')) = rhs) :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (triangleMotif a b c))
      rhs t₀ := by
  refine (hasDerivAt_expectedMotifCount_sisRates G β γ P₀ t₀ _).congr_deriv ?_
  rw [Fin.sum_univ_three]
  rw [show (triangleMotif a b c).x 0 = a from rfl,
    show (triangleMotif a b c).x 1 = b from rfl,
    show (triangleMotif a b c).x 2 = c from rfl]
  simp only [tri3_rep_0, tri3_rep_1, tri3_rep_2, cdeg_tri_0, cdeg_tri_1, cdeg_tri_2,
    Nat.cast_ite, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
  exact h

/-- **SIS `[SSStr]` order-3 ODE** (`Q₃₄` row 7, `article2col.tex` line 2233). -/
theorem hasDerivAt_sis_SSStr :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (triangleMotif 0 0 0))
      (3 * γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 0 1) -
        3 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 0 0 1) -
        6 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 0 0 1) -
        3 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (complete4Motif 0 0 0 1)) t₀ := by
  refine hasDerivAt_triangle_sis_intro G β γ P₀ t₀ 0 0 0 ?_
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
  have h1 := extSum_congr_tri G (sisRates β γ) P₀ t₀ 0 0 0 0 0 0
    (Equiv.swap (0 : Fin 3) 1) (fun q ↦ by fin_cases q <;> rfl) 1
  have h2 := extSum_congr_tri G (sisRates β γ) P₀ t₀ 0 0 0 0 0 0
    (Equiv.swap (0 : Fin 3) 2) (fun q ↦ by fin_cases q <;> rfl) 2
  simp only [Equiv.swap_apply_right] at h1 h2
  rw [h1, h2, extSum_SSStr_0,
    exp_tri_perm G β γ P₀ t₀ 1 0 0 0 0 1 (Equiv.swap (0 : Fin 3) 2)
      (fun q ↦ by fin_cases q <;> rfl),
    exp_tri_perm G β γ P₀ t₀ 0 1 0 0 0 1 (Equiv.swap (1 : Fin 3) 2)
      (fun q ↦ by fin_cases q <;> rfl)]
  ring

/-- **SIS `[SSItr]` order-3 ODE (`\eqref{eq:mf13}`)**. -/
theorem hasDerivAt_sis_SSItr :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (triangleMotif 0 0 1))
      (2 * γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 1 1) -
        (2 * β + γ) * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 0 1) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 1 0 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 0 0 1) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 1 0 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 0 0 1) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 0 1 1) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (complete4Motif 0 0 1 1) +
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (complete4Motif 0 0 0 1)) t₀ := by
  refine hasDerivAt_triangle_sis_intro G β γ P₀ t₀ 0 0 1 ?_
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
  have h1 := extSum_congr_tri G (sisRates β γ) P₀ t₀ 0 0 1 0 0 1
    (Equiv.swap (0 : Fin 3) 1) (fun q ↦ by fin_cases q <;> rfl) 1
  have h2 := extSum_congr_tri G (sisRates β γ) P₀ t₀ 0 0 0 0 0 0
    (Equiv.swap (0 : Fin 3) 2) (fun q ↦ by fin_cases q <;> rfl) 2
  simp only [Equiv.swap_apply_right] at h1 h2
  rw [h1, h2, extSum_SSItr_0, extSum_SSStr_0,
    exp_tri_perm G β γ P₀ t₀ 1 0 1 0 1 1 (Equiv.swap (0 : Fin 3) 1)
      (fun q ↦ by fin_cases q <;> rfl)]
  ring

/-- **SIS `[SIItr]` order-3 ODE (repaired `\eqref{eq:mf14}` matching `Q₃₄` row 9)**. -/
theorem hasDerivAt_sis_SIItr :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (triangleMotif 0 1 1))
      (γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 1 1 1) -
        2 * (β + γ) * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 1 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 0 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 1 1 0 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 0 1 0 1) -
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 1 1 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 1 0 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 0 1 1) -
        β * expectedMotifCount G (sisRates β γ) P₀ t₀ (complete4Motif 0 1 1 1) +
        2 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (complete4Motif 0 0 1 1)) t₀ := by
  refine hasDerivAt_triangle_sis_intro G β γ P₀ t₀ 0 1 1 ?_
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
  have h1 := extSum_congr_tri G (sisRates β γ) P₀ t₀ 0 0 1 0 0 1
    (Equiv.swap (0 : Fin 3) 1) (fun q ↦ by fin_cases q <;> rfl) 1
  let e2 : Fin 3 ≃ Fin 3 :=
    ⟨![1, 2, 0], ![2, 0, 1], fun q ↦ by fin_cases q <;> rfl, fun q ↦ by fin_cases q <;> rfl⟩
  have h2 := extSum_congr_tri G (sisRates β γ) P₀ t₀ 0 1 0 0 0 1
    e2 (fun q ↦ by fin_cases q <;> rfl) 2
  rw [Equiv.swap_apply_right] at h1
  rw [show e2 2 = 0 from rfl] at h2
  rw [h1, h2, extSum_SIItr_0, extSum_SSItr_0,
    exp_tri_perm G β γ P₀ t₀ 0 1 0 0 0 1 (Equiv.swap (1 : Fin 3) 2)
      (fun q ↦ by fin_cases q <;> rfl)]
  ring

/-- **SIS `[IIItr]` order-3 ODE (`\eqref{eq:mf15}`)**. -/
theorem hasDerivAt_sis_IIItr :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (triangleMotif 1 1 1))
      (-3 * γ * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 1 1 1) +
        6 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (triangleMotif 0 1 1) +
        3 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (pawMotif 1 1 0 1) +
        6 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (diamondMotif 0 1 1 1) +
        3 * β * expectedMotifCount G (sisRates β γ) P₀ t₀ (complete4Motif 0 1 1 1)) t₀ := by
  refine hasDerivAt_triangle_sis_intro G β γ P₀ t₀ 1 1 1 ?_
  simp only [Fin.isValue, ↓reduceIte]
  have h1 := extSum_congr_tri G (sisRates β γ) P₀ t₀ 1 0 1 0 1 1
    (Equiv.swap (0 : Fin 3) 1) (fun q ↦ by fin_cases q <;> rfl) 1
  have h2 := extSum_congr_tri G (sisRates β γ) P₀ t₀ 1 1 0 0 1 1
    (Equiv.swap (0 : Fin 3) 2) (fun q ↦ by fin_cases q <;> rfl) 2
  simp only [Equiv.swap_apply_right] at h1 h2
  rw [h1, h2, extSum_SIItr_0,
    exp_tri_perm G β γ P₀ t₀ 1 0 1 0 1 1 (Equiv.swap (0 : Fin 3) 1)
      (fun q ↦ by fin_cases q <;> rfl),
    exp_tri_perm G β γ P₀ t₀ 1 1 0 0 1 1 (Equiv.swap (0 : Fin 3) 2)
      (fun q ↦ by fin_cases q <;> rfl)]
  ring

end OrderThreeODEs

end OrderThreeDerivations

section BlockHierarchyOrder3

/-- Block dimensions `(1, 2, 8, 28)` for dynamically relevant SIS moments up to order 3
(`\eqref{eq:xdotblock3sis}`). -/
def sisOrder3Dim : Fin 4 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 8
  | 3 => 28

/-- Dynamically relevant order-3 SIS motifs `x₃` (`[SIS], [SSI], [SII], [ISI], [III], [SSItr],
[SIItr], [IIItr]`). -/
def sisOrder3Motifs : Fin 8 → Motif 3 2
  | 0 => chainThreeMotif 0 1 0
  | 1 => chainThreeMotif 0 0 1
  | 2 => chainThreeMotif 0 1 1
  | 3 => chainThreeMotif 1 0 1
  | 4 => chainThreeMotif 1 1 1
  | 5 => triangleMotif 0 0 1
  | 6 => triangleMotif 0 1 1
  | 7 => triangleMotif 1 1 1

/-- Full `10 × 28` coupling matrix `Q₃₄` (`article2col.tex`, lines 2227–2236) including rows
`[SSS]` (`0`) and `[SSStr]` (`6`). -/
def sisOrder3Q34Matrix (β : ℝ) : Matrix (Fin 10) (Fin 28) ℝ :=
  ![![-2*β, -β, -2*β, -4*β, -3*β, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, β, 0, 2*β, β, -2*β, -2*β, -2*β, -2*β, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![β, 0, β, β, β, 0, 0, 0, 0, -β, -β, -β, -2*β, -β,
        -2*β, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, β, β, β, β, 0, β, 0, β, β,
        β, -β, -β, -β, -β, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2*β, 0, 2*β, 2*β, 0,
        2*β, 0, 0, 0, 0, -β, -2*β, -β, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 2*β, 2*β, 2*β, 2*β, β, 2*β, β, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, -3*β, -6*β, -3*β, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2*β, 0,
        -2*β, 0, 0, 0, 0, 0, 0, 0, β, 2*β, β, -2*β, -2*β, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2*β, 0,
        2*β, 0, 0, 0, 0, 0, -β, -2*β, 0, 0, 0, 2*β, 2*β, -β],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 3*β, 6*β, 0, 0, 0, 0, 0, 3*β]]

/-- Row index selection extracting the `8` dynamic order-3 rows of `sisOrder3Q34Matrix`
(omitting the constant-order `[SSS]` and `[SSStr]` rows). -/
def q34DynamicRow : Fin 8 → Fin 10
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | 5 => 7 | 6 => 8 | 7 => 9

/-- Exact order-3 SIS `BlockHierarchy 3` (`\eqref{eq:xdotblock3sis}`). -/
def sisOrder3Hierarchy (β γ : ℝ) : BlockHierarchy 3 where
  dim := sisOrder3Dim
  Qdiag
    | 0 => ![![-γ]]
    | 1 => ![![-β - γ, γ], ![2 * β, -2 * γ]]
    | 2 => ![![-2*β - γ, 0, 2*γ, 0, 0, 0, 0, 0],
             ![0, -β - γ, γ, γ, 0, 0, 0, 0],
             ![β, β, -β - 2*γ, 0, γ, 0, 0, 0],
             ![0, 0, 0, -2*β - 2*γ, γ, 0, 0, 0],
             ![0, 0, 2*β, 2*β, -3*γ, 0, 0, 0],
             ![0, 0, 0, 0, 0, -2*β - γ, 2*γ, 0],
             ![0, 0, 0, 0, 0, 2*β, -2*β - 2*γ, γ],
             ![0, 0, 0, 0, 0, 0, 6*β, -3*γ]]
  Qupper
    | 0 => ![![β, 0]]
    | 1 => ![![0, β, 0, -β, 0, β, -β, 0], ![0, 0, 0, 2 * β, 0, 0, 2 * β, 0]]
    | 2 => Matrix.of fun i j ↦ sisOrder3Q34Matrix β (q34DynamicRow i) j

/-- Dependent block vector of expected SIS motif counts up to order 4 matching `sisOrder3Dim`. -/
noncomputable def sisOrder3BlockVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ)
    (t : ℝ) : ∀ m : Fin 4, Fin (sisOrder3Dim m) → ℝ
  | 0 => fun _ ↦ expectedMotifCount G (sisRates β γ) P₀ t (nodeMotif 1)
  | 1 => ![expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 0),
           expectedMotifCount G (sisRates β γ) P₀ t (edgeMotif 1 1)]
  | 2 => fun i ↦ expectedMotifCount G (sisRates β γ) P₀ t (sisOrder3Motifs i)
  | 3 => fun j ↦ expectedMotifCount G (sisRates β γ) P₀ t (sisOrder4Motifs j)

private lemma sum_fin28 (f : Fin 28 → ℝ) :
    (∑ j : Fin 28, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 +
      f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 +
    (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 +
    (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + (f 24 + (f 25 + (f 26 + f 27)
    ))))))))))))))))))))))))) = _
  ring

private lemma sisOrder3_q0_row {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ)
    (i : Fin 1) :
    ((sisOrder3Hierarchy β γ).Qdiag 0 *ᵥ sisOrder3BlockVec G β γ P₀ t₀ 0 +
        (sisOrder3Hierarchy β γ).Qupper 0 *ᵥ sisOrder3BlockVec G β γ P₀ t₀ 1) i =
      (∑ j : Fin 1, (sisOrder3Hierarchy β γ).Qdiag 0 i j *
        sisOrder3BlockVec G β γ P₀ t₀ 0 j) +
      ∑ k : Fin 2, (sisOrder3Hierarchy β γ).Qupper 0 i k *
        sisOrder3BlockVec G β γ P₀ t₀ 1 k := rfl

private lemma sisOrder3_q1_row {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ)
    (i : Fin 2) :
    ((sisOrder3Hierarchy β γ).Qdiag 1 *ᵥ sisOrder3BlockVec G β γ P₀ t₀ 1 +
        (sisOrder3Hierarchy β γ).Qupper 1 *ᵥ sisOrder3BlockVec G β γ P₀ t₀ 2) i =
      (∑ j : Fin 2, (sisOrder3Hierarchy β γ).Qdiag 1 i j *
        sisOrder3BlockVec G β γ P₀ t₀ 1 j) +
      ∑ k : Fin 8, (sisOrder3Hierarchy β γ).Qupper 1 i k *
        sisOrder3BlockVec G β γ P₀ t₀ 2 k := rfl

private lemma sisOrder3_q34_row {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ)
    (i : Fin 8) :
    ((sisOrder3Hierarchy β γ).Qdiag 2 *ᵥ sisOrder3BlockVec G β γ P₀ t₀ 2 +
        (sisOrder3Hierarchy β γ).Qupper 2 *ᵥ sisOrder3BlockVec G β γ P₀ t₀ 3) i =
      (∑ j : Fin 8, (sisOrder3Hierarchy β γ).Qdiag 2 i j *
        expectedMotifCount G (sisRates β γ) P₀ t₀ (sisOrder3Motifs j)) +
      ∑ k : Fin 28, sisOrder3Q34Matrix β (q34DynamicRow i) k *
        expectedMotifCount G (sisRates β γ) P₀ t₀ (sisOrder4Motifs k) := rfl

private lemma sisOrder3_block0_deriv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ)
    (i : Fin 1) :
    HasDerivAt (fun t ↦ sisOrder3BlockVec G β γ P₀ t 0 i)
      (((sisOrder3Hierarchy β γ).Qdiag 0 *ᵥ sisOrder3BlockVec G β γ P₀ t₀ 0 +
        (sisOrder3Hierarchy β γ).Qupper 0 *ᵥ sisOrder3BlockVec G β γ P₀ t₀ 1) i) t₀ := by
  fin_cases i
  refine (hasDerivAt_sis_I G β γ P₀ t₀).congr_deriv ?_
  dsimp only
  rw [sisOrder3_q0_row, Fin.sum_univ_one, Fin.sum_univ_two]
  simp [sisOrder3Hierarchy, sisOrder3BlockVec]

private lemma sisOrder3_block1_deriv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ)
    (i : Fin 2) :
    HasDerivAt (fun t ↦ sisOrder3BlockVec G β γ P₀ t 1 i)
      (((sisOrder3Hierarchy β γ).Qdiag 1 *ᵥ sisOrder3BlockVec G β γ P₀ t₀ 1 +
        (sisOrder3Hierarchy β γ).Qupper 1 *ᵥ sisOrder3BlockVec G β γ P₀ t₀ 2) i) t₀ := by
  fin_cases i <;>
    [refine (hasDerivAt_sis_IS G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_II G β γ P₀ t₀).congr_deriv ?_] <;>
    (dsimp only; rw [sisOrder3_q1_row, Fin.sum_univ_two, Fin.sum_univ_eight];
     simp [sisOrder3Hierarchy, sisOrder3BlockVec, sisOrder3Motifs];
     ring)

private lemma sisOrder3_block2_deriv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ)
    (i : Fin 8) :
    HasDerivAt (fun t ↦ expectedMotifCount G (sisRates β γ) P₀ t (sisOrder3Motifs i))
      (((sisOrder3Hierarchy β γ).Qdiag 2 *ᵥ sisOrder3BlockVec G β γ P₀ t₀ 2 +
        (sisOrder3Hierarchy β γ).Qupper 2 *ᵥ sisOrder3BlockVec G β γ P₀ t₀ 3) i) t₀ := by
  fin_cases i <;>
    [refine (hasDerivAt_sis_SIS G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_SSI G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_SII G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_ISI G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_III G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_SSItr G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_SIItr G β γ P₀ t₀).congr_deriv ?_;
     refine (hasDerivAt_sis_IIItr G β γ P₀ t₀).congr_deriv ?_] <;>
    (dsimp only; rw [sisOrder3_q34_row, Fin.sum_univ_eight, sum_fin28];
     simp [sisOrder3Hierarchy, q34DynamicRow, sisOrder3Q34Matrix, sisOrder3Motifs,
       sisOrder4Motifs];
     ring)

/-- **Verification of `\eqref{eq:xdotblock3sis}` (`Q₁..Q₃` and `Q₃₄`)**: stacking the exact
master-equation ODEs up to order 3 satisfies `hasDerivAt_blockHierarchy (sisOrder3Hierarchy β γ)`.
-/
theorem hasDerivAt_sisOrder3Hierarchy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) (P₀ : (V → Fin 2) → ℝ) (t₀ : ℝ) :
    let h := sisOrder3Hierarchy β γ
    let v := sisOrder3BlockVec G β γ P₀
    ∀ p : Σ m : Fin 3, Fin (h.dim m.castSucc),
      HasDerivAt (fun t ↦ v t p.1.castSucc p.2)
        ((h.fullMatrix *ᵥ Sum.elim (fun q ↦ v t₀ q.1.castSucc q.2) (v t₀ (Fin.last 3))) p) t₀ := by
  dsimp only
  refine hasDerivAt_blockHierarchy _ _ t₀ fun m i ↦ ?_
  fin_cases m
  · exact sisOrder3_block0_deriv G β γ P₀ t₀ i
  · exact sisOrder3_block1_deriv G β γ P₀ t₀ i
  · exact sisOrder3_block2_deriv G β γ P₀ t₀ i

end BlockHierarchyOrder3

section DiamondSubscriptErrata

open ProbabilityTheory

private lemma motifCount_diamond_IISSsqi_zero_one :
    motifCount SimpleGraph.diamondGraph (![0, 1, 0, 1] : Fin 4 → Fin 2)
      (diamondMotif 0 0 1 1) = 1 := by
  classical
  let ι₀ : Fin 4 ↪ Fin 4 :=
    ⟨![2, 0, 1, 3], fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  rw [motifCount_eq_sum, Finset.sum_eq_single ι₀]
  · rw [ite_eq_left_iff]; intro hnot; exfalso; apply hnot
    rw [motifOccursAt_iff]
    refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
    · rw [diamondMotif_a, clockwiseDiamondGraph_adj_bool]
      fin_cases p <;> fin_cases q <;> decide
    · fin_cases p <;> rfl
  · intro ι _ hne
    refine ite_eq_right_iff.mpr fun hocc ↦ False.elim (hne ?_)
    rcases (motifOccursAt_iff SimpleGraph.diamondGraph (![0, 1, 0, 1] : Fin 4 → Fin 2)
      (diamondMotif 0 0 1 1) ι).mp hocc with ⟨hadj, hx⟩
    have h0_cases : ι 0 = 0 ∨ ι 0 = 2 := by
      have h := hx 0; generalize ι 0 = v at h ⊢; fin_cases v <;> simp_all
    have h1_cases : ι 1 = 0 ∨ ι 1 = 2 := by
      have h := hx 1; generalize ι 1 = v at h ⊢; fin_cases v <;> simp_all
    have h2_cases : ι 2 = 1 ∨ ι 2 = 3 := by
      have h := hx 2; generalize ι 2 = v at h ⊢; fin_cases v <;> simp_all
    have h3_cases : ι 3 = 1 ∨ ι 3 = 3 := by
      have h := hx 3; generalize ι 3 = v at h ⊢; fin_cases v <;> simp_all
    have hnot13 : ¬ SimpleGraph.diamondGraph.Adj (ι 1) (ι 3) := by
      rw [hadj 1 3, diamondMotif_a, clockwiseDiamondGraph_adj_bool]; decide
    have h1_eq : ι 1 = 0 := by
      refine h1_cases.resolve_right fun h12 ↦ hnot13 ?_
      rcases h3_cases with h3 | h3 <;> rw [h12, h3] <;> decide
    have h0_eq : ι 0 = 2 :=
      h0_cases.resolve_left fun h00 ↦
        absurd (h00.trans h1_eq.symm) (ι.injective.ne (by decide))
    have h3_eq : ι 3 = 3 := by
      refine h3_cases.resolve_left fun h31 ↦ hnot13 ?_
      rw [h1_eq, h31]; decide
    have h2_eq : ι 2 = 1 :=
      h2_cases.resolve_right fun h23 ↦
        absurd (h23.trans h3_eq.symm) (ι.injective.ne (by decide))
    ext q
    refine congrArg Fin.val ?_
    fin_cases q <;> [exact h0_eq; exact h1_eq; exact h2_eq; exact h3_eq]
  · simp

private lemma motifCount_diamond_three_ones_zero_one {M : Motif 4 2}
    (hsum : (M.x 0).1 + (M.x 1).1 + (M.x 2).1 + (M.x 3).1 = 3) :
    motifCount SimpleGraph.diamondGraph (![0, 1, 0, 1] : Fin 4 → Fin 2) M = 0 := by
  classical
  rw [motifCount_eq_sum]
  refine Finset.sum_eq_zero fun ι _ ↦ ite_eq_right_iff.mpr fun hocc ↦ False.elim ?_
  have hx := ((motifOccursAt_iff SimpleGraph.diamondGraph
    (![0, 1, 0, 1] : Fin 4 → Fin 2) M ι).mp hocc).2
  have hbij : Function.Bijective ι :=
    (Fintype.bijective_iff_injective_and_card ι).mpr ⟨ι.injective, rfl⟩
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective ι hbij
  have hs := Equiv.sum_comp e (fun v : Fin 4 ↦ ((![0, 1, 0, 1] : Fin 4 → Fin 2) v).1)
  have heq : (∑ q : Fin 4, ((![0, 1, 0, 1] : Fin 4 → Fin 2) (e q)).1) =
      ∑ q : Fin 4, (M.x q).1 :=
    Finset.sum_congr rfl fun q _ ↦ by
      have heq' : e q = ι q := rfl
      rw [heq', hx q]
  rw [heq, Fin.sum_univ_four, Fin.sum_univ_four] at hs
  dsimp at hs; omega

private lemma expectedMotifCount_zero_ite {k : ℕ} {M : Motif 4 2}
    (h : motifCount SimpleGraph.diamondGraph (![0, 1, 0, 1] : Fin 4 → Fin 2) M = k) :
    expectedMotifCount SimpleGraph.diamondGraph (sisRates 1 1)
      (fun X ↦ if X = ![0, 1, 0, 1] then (1 : ℝ) else 0) 0 M = (k : ℝ) := by
  rw [expectedMotifCount_def, expectedObs_def,
    Finset.sum_eq_single (![0, 1, 0, 1] : Fin 4 → Fin 2)]
  · rw [probDistAt_zero, h]; simp
  · intro X _ hne; rw [probDistAt_zero]; simp [hne]
  · simp

/-- **Erratum witness for literal `\eqref{eq:mf8}` (`article2col.tex`, lines 2261–2262)**:
printing `-2 β [IISIsqi]` (`diamondMotif 1 0 1 1`) instead of `-2 β [IISSsqi]` (`diamondMotif
0 0 1 1`) differs from the exact derivative `d/dt ⟨[SSI]⟩` by `-2` on canonical
`SimpleGraph.diamondGraph` at `X₀ = ![0, 1, 0, 1]`, `t₀ = 0`, `β = γ = 1`. -/
theorem counterexample_literal_mf8_diamond :
    let P₀ : (Fin 4 → Fin 2) → ℝ := fun X ↦ if X = ![0, 1, 0, 1] then 1 else 0
    let E : ∀ {m : ℕ}, Motif m 2 → ℝ :=
      fun M ↦ expectedMotifCount SimpleGraph.diamondGraph (sisRates 1 1) P₀ 0 M
    let printedRHS : ℝ :=
      1 * E (chainThreeMotif 0 1 1) + 1 * E (chainThreeMotif 1 0 1) -
        (1 + 1) * E (chainThreeMotif 0 0 1) - 1 * E (path4Motif 1 0 0 1) +
        1 * E (path4Motif 0 0 0 1) - 1 * E (starThreeMotif 0 0 1 1) -
        2 * 1 * E (pawMotif 0 1 0 1) - 1 * E (cycle4Motif 0 0 1 1) +
        1 * E (cycle4Motif 0 0 0 1) + 1 * E (pawMotif 0 1 0 0) -
        1 * E (pawMotif 1 1 0 0) - 2 * 1 * E (diamondMotif 1 0 1 1) +
        1 * E (diamondMotif 0 0 1 0)
    IsProbDist P₀ ∧
      ∃ deriv : ℝ,
        HasDerivAt (fun t ↦ expectedMotifCount SimpleGraph.diamondGraph (sisRates 1 1) P₀ t
          (chainThreeMotif 0 0 1)) deriv 0 ∧
        deriv - printedRHS = -2 ∧ deriv ≠ printedRHS := by
  refine ⟨isProbDist_ite_eq _, _, hasDerivAt_sis_SSI SimpleGraph.diamondGraph 1 1 _ 0, ?_, ?_⟩
  all_goals
    have h1 := expectedMotifCount_zero_ite motifCount_diamond_IISSsqi_zero_one
    have h2 := expectedMotifCount_zero_ite
      (motifCount_diamond_three_ones_zero_one (M := diamondMotif 1 0 1 1) rfl)
    simp only [Nat.cast_one, Nat.cast_zero] at h1 h2
    dsimp only; linarith

/-- **Erratum witness for literal `\eqref{eq:mf14}` (`article2col.tex`, lines 2272–2273)**:
printing `+2 β [IIISsqi]` (canceling `-2 β [IIISsqi]`) instead of `+2 β [IISSsqi]` differs from the
exact derivative `d/dt ⟨[SIItr]⟩` by `+2` on canonical `SimpleGraph.diamondGraph` at
`X₀ = ![0, 1, 0, 1]`, `t₀ = 0`, `β = γ = 1`. -/
theorem counterexample_literal_mf14_diamond :
    let P₀ : (Fin 4 → Fin 2) → ℝ := fun X ↦ if X = ![0, 1, 0, 1] then 1 else 0
    let E : ∀ {m : ℕ}, Motif m 2 → ℝ :=
      fun M ↦ expectedMotifCount SimpleGraph.diamondGraph (sisRates 1 1) P₀ 0 M
    let printedRHS : ℝ :=
      1 * E (triangleMotif 1 1 1) - 2 * (1 + 1) * E (triangleMotif 0 1 1) +
        2 * 1 * E (triangleMotif 0 0 1) - 1 * E (pawMotif 1 1 0 1) +
        2 * 1 * E (pawMotif 0 1 0 1) - 2 * 1 * E (diamondMotif 0 1 1 1) +
        2 * 1 * E (diamondMotif 0 1 0 1) + 2 * 1 * E (diamondMotif 0 1 1 1) -
        1 * E (complete4Motif 0 1 1 1) + 2 * 1 * E (complete4Motif 0 0 1 1)
    IsProbDist P₀ ∧
      ∃ deriv : ℝ,
        HasDerivAt (fun t ↦ expectedMotifCount SimpleGraph.diamondGraph (sisRates 1 1) P₀ t
          (triangleMotif 0 1 1)) deriv 0 ∧
        deriv - printedRHS = 2 ∧ deriv ≠ printedRHS := by
  refine ⟨isProbDist_ite_eq _, _, hasDerivAt_sis_SIItr SimpleGraph.diamondGraph 1 1 _ 0, ?_, ?_⟩
  all_goals
    have h1 := expectedMotifCount_zero_ite motifCount_diamond_IISSsqi_zero_one
    have h3 := expectedMotifCount_zero_ite
      (motifCount_diamond_three_ones_zero_one (M := diamondMotif 0 1 1 1) rfl)
    simp only [Nat.cast_one, Nat.cast_zero] at h1 h3
    dsimp only; linarith

end DiamondSubscriptErrata

end Papers.arxiv_2111_07643
