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

public import Papers.arxiv_2111_07643.ClosureExamples

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Neighbor and Distance-`D` Correlations on Networks

Formalization of Section `\ref{sec:MFSIS}` (`\eqref{eq:corrs0}`, `\eqref{eq:corrs}`) and Appendix
`\ref{sec:dcorrs}` (`\eqref{eq:CabD}`–`\eqref{eq:CabDmots}`) of Bert Wuyts and Jan Sieber,
*"Mean-field models of dynamics on networks via moment closure: an automated procedure"*
(`arXiv:2111.07643`).

## Main declarations

* `Papers.arxiv_2111_07643.neighborCorr`, `neighborCorrNorm`, `neighborCorr_eq_neighborCorrNorm`
* `Papers.arxiv_2111_07643.distPairCount`, `distLabeledPairCount`, `distCorr`, `distCorrNorm`,
  `distCorr_eq_distCorrNorm`, `distCorr_one_eq_neighborCorr`
* `Papers.arxiv_2111_07643.distCorr_eq_chainSum_of_isAcyclic`,
  `counterexample_CabDmots_latSixGraph`, `isDistChordal_one_pathGraph`,
  `pathGraph_normMotif_chain_factorization`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:MFSIS}` (`\eqref{eq:corrs0}`, `\eqref{eq:corrs}`), Appendix
    `\ref{sec:dcorrs}` (`\eqref{eq:CabD}`, `\eqref{eq:CabDn}`, `\eqref{eq:CabDmots}`): all
    definitions and theorems in this file.

## Formalization Notes

- Appendix `\ref{sec:dcorrs}`, `\eqref{eq:CabDmots}` (lines 2421–2430) states unconditionally that
  the distance-`D` correlation `\eqref{eq:CabDn}` equals the normalized `(D + 1)`-chain sum
  `(\sum_{c_1,\dots,c_{D-1}} \llbracket a c_1 \dots c_{D-1} b \rrbracket) / (\llbracket a \rrbracket
  \llbracket b \rrbracket)`. On cyclic graphs such as the `2 × 3` square-lattice patch
  `latSixGraph`, this identity fails (`counterexample_CabDmots_latSixGraph`), both because pairs at
  shortest-path distance `D = 2` have unequal numbers of `P₃` paths (`1` along a grid row vs. `2`
  across a `4`-cycle diagonal) and because induced `P₄` motifs (`D = 3`) can connect endpoints at
  shortest-path distance `1 < 3`. Adding `(hG : G.IsAcyclic)` in `distCorr_eq_chainSum_of_isAcyclic`
  makes the identity exact.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

open ProbabilityTheory

section Correlations

variable {V : Type*} [Fintype V] {n : ℕ}

/-- Unnormalized nearest-neighbor uncentered correlation `C_{ab}` (`\eqref{eq:corrs0}`). -/
noncomputable def neighborCorr (G : SimpleGraph V) (X : V → Fin n) (κ : ℝ) (a b : Fin n) : ℝ :=
  (Fintype.card V : ℝ) / κ * ((motifCount G X (edgeMotif a b) : ℝ) /
    ((motifCount G X (nodeMotif a) : ℝ) * (motifCount G X (nodeMotif b) : ℝ)))

/-- Normalized nearest-neighbor uncentered correlation `C_{ab}` (`\eqref{eq:corrs}`). -/
noncomputable def neighborCorrNorm (G : SimpleGraph V) (X : V → Fin n) (a b : Fin n) : ℝ :=
  normMotifCount G X (edgeMotif a b) /
    (normMotifCount G X (nodeMotif a) * normMotifCount G X (nodeMotif b))

/-- Equivalence between `\eqref{eq:corrs0}` and `\eqref{eq:corrs}` when `[K₂] = κ N`. -/
theorem neighborCorr_eq_neighborCorrNorm (G : SimpleGraph V) [Nonempty V] (X : V → Fin n)
    {κ : ℝ} (hκ : κ ≠ 0) (hK2 : (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) =
      κ * (Fintype.card V : ℝ)) (a b : Fin n) :
    neighborCorr G X κ a b = neighborCorrNorm G X a b := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [neighborCorr, neighborCorrNorm, normMotifCount_def, edgeMotif_a, nodeMotif_a,
    unlabeledCount_complete_one, hK2]
  by_cases ha : (motifCount G X (nodeMotif a) : ℝ) = 0
  · simp [ha]
  · by_cases hb : (motifCount G X (nodeMotif b) : ℝ) = 0
    · simp [hb]
    · field_simp [hκ, hN, ha, hb]

/-- Number of ordered vertex pairs `(i, j)` at shortest-path distance `D` (`edist = D`). -/
noncomputable def distPairCount (G : SimpleGraph V) (D : ℕ) : ℕ :=
  let _ := Classical.decPred fun p : V × V ↦ G.edist p.1 p.2 = D
  (Finset.univ.filter fun p : V × V ↦ G.edist p.1 p.2 = D).card

/-- Definitional characterization of `distPairCount`. -/
theorem distPairCount_def (G : SimpleGraph V) (D : ℕ)
    [DecidablePred fun p : V × V ↦ G.edist p.1 p.2 = D] :
    distPairCount G D = (Finset.univ.filter fun p : V × V ↦ G.edist p.1 p.2 = D).card := by
  unfold distPairCount
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Number of ordered labeled pairs `(i, j)` at distance `D` with `X i = a` and `X j = b`. -/
noncomputable def distLabeledPairCount (G : SimpleGraph V) (X : V → Fin n) (D : ℕ)
    (a b : Fin n) : ℕ :=
  let _ := Classical.decPred fun p : V × V ↦ G.edist p.1 p.2 = D ∧ X p.1 = a ∧ X p.2 = b
  (Finset.univ.filter fun p : V × V ↦ G.edist p.1 p.2 = D ∧ X p.1 = a ∧ X p.2 = b).card

/-- Definitional characterization of `distLabeledPairCount`. -/
theorem distLabeledPairCount_def (G : SimpleGraph V) (X : V → Fin n) (D : ℕ) (a b : Fin n)
    [DecidablePred fun p : V × V ↦ G.edist p.1 p.2 = D ∧ X p.1 = a ∧ X p.2 = b] :
    distLabeledPairCount G X D a b =
      (Finset.univ.filter fun p : V × V ↦ G.edist p.1 p.2 = D ∧ X p.1 = a ∧ X p.2 = b).card := by
  unfold distLabeledPairCount
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Unnormalized correlation at distance `D` (`\eqref{eq:CabD}`). -/
noncomputable def distCorr (G : SimpleGraph V) (X : V → Fin n) (D : ℕ) (a b : Fin n) : ℝ :=
  (Fintype.card V : ℝ) ^ 2 / (distPairCount G D : ℝ) * ((distLabeledPairCount G X D a b : ℝ) /
    ((motifCount G X (nodeMotif a) : ℝ) * (motifCount G X (nodeMotif b) : ℝ)))

/-- Normalized correlation at distance `D` (`\eqref{eq:CabDn}`). -/
noncomputable def distCorrNorm (G : SimpleGraph V) (X : V → Fin n) (D : ℕ) (a b : Fin n) : ℝ :=
  ((distLabeledPairCount G X D a b : ℝ) / (distPairCount G D : ℝ)) /
    (normMotifCount G X (nodeMotif a) * normMotifCount G X (nodeMotif b))

/-- Exact equivalence `\eqref{eq:CabD} = \eqref{eq:CabDn}`. -/
theorem distCorr_eq_distCorrNorm (G : SimpleGraph V) [Nonempty V] (X : V → Fin n) (D : ℕ)
    (a b : Fin n) : distCorr G X D a b = distCorrNorm G X D a b := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [distCorr, distCorrNorm, normMotifCount_def, nodeMotif_a, unlabeledCount_complete_one]
  by_cases hD : (distPairCount G D : ℝ) = 0
  · simp [hD]
  · by_cases ha : (motifCount G X (nodeMotif a) : ℝ) = 0
    · simp [ha]
    · by_cases hb : (motifCount G X (nodeMotif b) : ℝ) = 0
      · simp [hb]
      · field_simp [hN, hD, ha, hb]

private def pairToEmb2 {V : Type*} (u v : V) (h : u ≠ v) : Fin 2 ↪ V :=
  ⟨![u, v], fun p q hpq ↦ by
    fin_cases p <;> fin_cases q <;> dsimp at hpq <;>
      first | rfl | exact absurd hpq h | exact absurd hpq h.symm⟩

private lemma pairToEmb2_zero {V : Type*} (u v : V) (h : u ≠ v) : pairToEmb2 u v h 0 = u := rfl
private lemma pairToEmb2_one {V : Type*} (u v : V) (h : u ≠ v) : pairToEmb2 u v h 1 = v := rfl

/-- At `D = 1`, `distCorr` reduces to `neighborCorr` (`C_{ab}^1 = C_{ab}`). -/
theorem distCorr_one_eq_neighborCorr (G : SimpleGraph V) [Nonempty V] (X : V → Fin n) {κ : ℝ}
    (hκ : κ ≠ 0) (hK2 : (unlabeledCount G (⊤ : SimpleGraph (Fin 2)) : ℝ) =
      κ * (Fintype.card V : ℝ)) (a b : Fin n) :
    distCorr G X 1 a b = neighborCorr G X κ a b := by
  classical
  have hP1 : distPairCount G 1 = unlabeledCount G (⊤ : SimpleGraph (Fin 2)) := by
    rw [distPairCount_def, unlabeledCount_def]
    refine Finset.card_bij (fun p hp ↦ pairToEmb2 p.1 p.2
      (SimpleGraph.edist_eq_one_iff_adj.mp (by simpa using (Finset.mem_filter.mp hp).2)).ne)
      ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      have hadj : G.Adj u v := SimpleGraph.edist_eq_one_iff_adj.mp
        (by simpa using (Finset.mem_filter.mp hp).2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (graphOccursAt_iff _ _ _).mpr fun i j ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        simp [pairToEmb2_zero, pairToEmb2_one, hadj, hadj.symm]
    · intro p₁ _ p₂ _ h
      exact Prod.ext (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
    · intro ι hι
      have hadj : G.Adj (ι 0) (ι 1) :=
        ((graphOccursAt_iff _ _ _).mp (Finset.mem_filter.mp hι).2 0 1).mpr (by simp)
      refine ⟨(ι 0, ι 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using SimpleGraph.edist_eq_one_iff_adj.mpr hadj⟩, ?_⟩
      ext q; fin_cases q <;> rfl
  have hL1 : distLabeledPairCount G X 1 a b = motifCount G X (edgeMotif a b) := by
    rw [distLabeledPairCount_def, motifCount_def]
    refine Finset.card_bij (fun p hp ↦ pairToEmb2 p.1 p.2
      (SimpleGraph.edist_eq_one_iff_adj.mp (by simpa using (Finset.mem_filter.mp hp).2.1)).ne)
      ?_ ?_ ?_
    · intro ⟨u, v⟩ hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hd, ha, hb⟩
      have hadj : G.Adj u v := SimpleGraph.edist_eq_one_iff_adj.mp (by simpa using hd)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (motifOccursAt_iff _ _ _ _).mpr
        ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
      · fin_cases i <;> fin_cases j <;>
          simp [pairToEmb2_zero, pairToEmb2_one, edgeMotif_a, hadj, hadj.symm]
      · fin_cases i <;> simp [pairToEmb2_zero, pairToEmb2_one, ha, hb]
    · intro p₁ _ p₂ _ h
      exact Prod.ext (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
    · intro ι hι
      rcases (motifOccursAt_iff _ _ _ _).mp (Finset.mem_filter.mp hι).2 with ⟨hadj, hx⟩
      have hadj01 : G.Adj (ι 0) (ι 1) := (hadj 0 1).mpr (by simp [edgeMotif_a])
      refine ⟨(ι 0, ι 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using SimpleGraph.edist_eq_one_iff_adj.mpr hadj01,
        by simpa using hx 0, by simpa using hx 1⟩, ?_⟩
      ext q; fin_cases q <;> rfl
  rw [distCorr_eq_distCorrNorm, neighborCorr_eq_neighborCorrNorm G X hκ hK2, distCorrNorm,
    neighborCorrNorm, hP1, hL1]
  simp only [normMotifCount_def, edgeMotif_a]

private def walkSlice {W : Type*} {G : SimpleGraph W} {u v : W} (p : G.Walk u v) (a : ℕ) :
    ∀ k : ℕ, a + k ≤ p.length → G.Walk (p.getVert a) (p.getVert (a + k))
  | 0, _ => .nil
  | k + 1, hk =>
    have hstep := walkSlice p (a + 1) k (by omega)
    .cons (p.adj_getVert_succ (by omega)) (hstep.copy rfl (by congr 1; omega))

private lemma walkSlice_length {W : Type*} {G : SimpleGraph W} {u v : W} (p : G.Walk u v)
    (a k : ℕ) (hk : a + k ≤ p.length) : (walkSlice p a k hk).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [walkSlice, ih (a + 1) (by omega)]

private lemma walkSlice_getVert {W : Type*} {G : SimpleGraph W} {u v : W} (p : G.Walk u v)
    (a k : ℕ) (hk : a + k ≤ p.length) (i : ℕ) (hi : i ≤ k) :
    (walkSlice p a k hk).getVert i = p.getVert (a + i) := by
  induction k generalizing a i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [walkSlice]
  | succ k ih =>
    cases i with
    | zero => simp [walkSlice]
    | succ i' =>
      change ((walkSlice p (a + 1) k (by omega)).copy rfl (by congr 1; omega)).getVert i' = _
      rw [SimpleGraph.Walk.getVert_copy, ih (a + 1) (by omega) i' (by omega)]
      congr 1; omega

private lemma walkSlice_isPath {W : Type*} {G : SimpleGraph W} {u v : W} {p : G.Walk u v}
    (hp : p.IsPath) (a k : ℕ) (hk : a + k ≤ p.length) : (walkSlice p a k hk).IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  have hlen := walkSlice_length p a k hk
  have hsup : (walkSlice p a k hk).support =
      List.ofFn fun i : Fin (k + 1) ↦ p.getVert (a + i.1) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ ?_
    have hi0 : i ≤ k := by rw [(walkSlice p a k hk).length_support, hlen] at hi; omega
    rw [← (walkSlice p a k hk).getVert_eq_support_getElem (by rw [hlen]; exact hi0),
      List.getElem_ofFn, walkSlice_getVert p a k hk i hi0]
  rw [hsup, List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi_lt : i < k + 1 := by simpa using hi
  have hj_lt : j < k + 1 := by simpa using hj
  simp only [List.get_eq_getElem, List.getElem_ofFn] at hij
  have hi' : a + i < p.support.length := by rw [p.length_support]; omega
  have hj' : a + j < p.support.length := by rw [p.length_support]; omega
  have heq_s : p.support[a + i]'hi' = p.support[a + j]'hj' := by
    rw [← p.getVert_eq_support_getElem (by omega), ← p.getVert_eq_support_getElem (by omega)]
    exact hij
  have ha := (List.Nodup.getElem_inj_iff hp.support_nodup).mp heq_s
  exact Fin.ext (Nat.add_left_cancel ha)

private lemma isPath_induced_pathGraph {W : Type*} {G : SimpleGraph W} (hG : G.IsAcyclic)
    {u v : W} {p : G.Walk u v} (hp : p.IsPath) :
    ∀ (i j : Fin (p.length + 1)),
      G.Adj (p.getVert i.1) (p.getVert j.1) ↔ (SimpleGraph.pathGraph (p.length + 1)).Adj i j := by
  intro i j; refine ⟨fun hadj ↦ ?_, fun hadj ↦ ?_⟩
  · rw [SimpleGraph.pathGraph_adj]
    by_contra! hfar
    have hij : i.1 ≠ j.1 := fun heq ↦ G.loopless.irrefl _ (heq ▸ hadj)
    wlog hlt : i.1 < j.1 generalizing i j hadj
    · exact this j i hadj.symm hfar.symm hij.symm (by omega)
    let k := j.1 - i.1
    have hk2 : 2 ≤ k := by omega
    have hik : i.1 + k ≤ p.length := by omega
    let sub : G.Walk (p.getVert i.1) (p.getVert j.1) :=
      (walkSlice p i.1 k hik).copy rfl (by congr 1; omega)
    have hsub_path : sub.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
      exact (walkSlice_isPath hp i.1 k hik).support_nodup
    have heq := congrArg (fun x : G.Path (p.getVert i.1) (p.getVert j.1) ↦ x.1.length)
      (@Subsingleton.elim _ (hG.subsingleton_path (p.getVert i.1) (p.getVert j.1))
        ⟨sub, hsub_path⟩ ⟨.cons hadj .nil, SimpleGraph.Walk.IsPath.of_adj hadj⟩)
    simp only [sub, SimpleGraph.Walk.length_copy, walkSlice_length,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at heq
    omega
  · rw [SimpleGraph.pathGraph_adj] at hadj
    rcases hadj with h1 | h1
    · rw [← h1]; exact p.adj_getVert_succ (by omega)
    · rw [← h1]; exact (p.adj_getVert_succ (by omega)).symm

private lemma isAcyclic_edist_eq_pathLength {W : Type*} {G : SimpleGraph W} (hG : G.IsAcyclic)
    {u v : W} {p : G.Walk u v} (hp : p.IsPath) : G.edist u v = p.length := by
  classical
  refine le_antisymm (SimpleGraph.edist_le p) ?_
  by_contra! hlt
  obtain ⟨q, hqlen⟩ := SimpleGraph.exists_walk_of_edist_ne_top hlt.ne_top
  let q' := q.toPath
  have hle : (q' : G.Walk u v).length ≤ q.length := by
    have hs := q.support_bypass_sublist_support.length_le
    change q.bypass.support.length ≤ q.support.length at hs
    rw [SimpleGraph.Walk.length_support, SimpleGraph.Walk.length_support] at hs
    exact Nat.succ_le_succ_iff.mp hs
  have heq := congrArg (fun x : G.Path u v ↦ x.1.length)
    (@Subsingleton.elim _ (hG.subsingleton_path u v) q' ⟨p, hp⟩)
  have hqn : q.length < p.length := by
    have : (q.length : ℕ∞) < p.length := hqlen ▸ hlt
    exact_mod_cast this
  dsimp at heq
  omega

private def pathWalkFromEmb {W : Type*} {G : SimpleGraph W} {D : ℕ} (ι : Fin (D + 1) ↪ W)
    (hadj : ∀ k : ℕ, (hk : k < D) → G.Adj (ι ⟨k, by omega⟩) (ι ⟨k + 1, by omega⟩)) :
    ∀ k : ℕ, k ≤ D → G.Walk (ι ⟨D - k, by omega⟩) (ι (Fin.last D))
  | 0, _ => SimpleGraph.Walk.copy (.nil : G.Walk (ι (Fin.last D)) (ι (Fin.last D)))
      (congrArg ι (Fin.ext (by simp))) rfl
  | k + 1, hk =>
    have h0 : G.Adj (ι ⟨D - (k + 1), by omega⟩) (ι ⟨D - k, by omega⟩) := by
      have := hadj (D - (k + 1)) (by omega)
      have heq : D - (k + 1) + 1 = D - k := by omega
      simpa [heq] using this
    .cons h0 (pathWalkFromEmb ι hadj k (by omega))

private lemma pathWalkFromEmb_length {W : Type*} {G : SimpleGraph W} {D : ℕ} (ι : Fin (D + 1) ↪ W)
    (hadj : ∀ k : ℕ, (hk : k < D) → G.Adj (ι ⟨k, by omega⟩) (ι ⟨k + 1, by omega⟩))
    (k : ℕ) (hk : k ≤ D) : (pathWalkFromEmb ι hadj k hk).length = k := by
  induction k with
  | zero => simp [pathWalkFromEmb]
  | succ k ih => simp [pathWalkFromEmb, ih (by omega)]

private lemma pathWalkFromEmb_getVert {W : Type*} {G : SimpleGraph W} {D : ℕ} (ι : Fin (D + 1) ↪ W)
    (hadj : ∀ k : ℕ, (hk : k < D) → G.Adj (ι ⟨k, by omega⟩) (ι ⟨k + 1, by omega⟩))
    (k : ℕ) (hk : k ≤ D) (i : ℕ) (hi : i ≤ k) :
    (pathWalkFromEmb ι hadj k hk).getVert i = ι ⟨D - k + i, by omega⟩ := by
  induction k generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [SimpleGraph.Walk.getVert_zero]; rfl
  | succ k ih =>
    cases i with
    | zero =>
      simp [pathWalkFromEmb]
    | succ i' =>
      change (pathWalkFromEmb ι hadj k (by omega)).getVert i' =
        ι ⟨D - (k + 1) + (i' + 1), by omega⟩
      rw [ih (by omega) i' (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)

/-- **Chain-motif formula for distance-`D` correlations (`\eqref{eq:CabDmots}`)** on acyclic graphs
(`D ≥ 1`): `[[a c₁ ... c_{D-1} b]]` summed over intermediate labelings equals the distance-`D` pair
count normalized by `[P_{D+1}]`. -/
theorem distCorr_eq_chainSum_of_isAcyclic [Nonempty V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) (X : V → Fin n) {D : ℕ} (hD : 1 ≤ D)
    (a b : Fin n) :
    let chainMotif : (Fin (D - 1) → Fin n) → Motif (D + 1) n := fun mid ↦
      ⟨SimpleGraph.pathGraph (D + 1), fun k ↦
        if h0 : k.1 = 0 then a
        else if hlast : k.1 = D then b
        else mid ⟨k.1 - 1, by omega⟩⟩
    (distPairCount G D = unlabeledCount G (SimpleGraph.pathGraph (D + 1))) ∧
      (distLabeledPairCount G X D a b =
        ∑ mid : Fin (D - 1) → Fin n, motifCount G X (chainMotif mid)) ∧
      (distCorr G X D a b =
        (∑ mid : Fin (D - 1) → Fin n, normMotifCount G X (chainMotif mid)) /
          (normMotifCount G X (nodeMotif a) * normMotifCount G X (nodeMotif b))) := by
  classical
  intro chainMotif
  let toWalkEmb : ∀ p : V × V, G.edist p.1 p.2 = D →
      { ι : Fin (D + 1) ↪ V // graphOccursAt G (SimpleGraph.pathGraph (D + 1)) ι ∧
        ι 0 = p.1 ∧ ι (Fin.last D) = p.2 } := fun p hp ↦
    let hex := SimpleGraph.exists_walk_of_edist_eq_coe hp
    let q := hex.choose
    let r := q.toPath
    have hrlen : (r : G.Walk p.1 p.2).length = D := by
      have h1 : ((r : G.Walk p.1 p.2).length : ℕ∞) = G.edist p.1 p.2 :=
        (isAcyclic_edist_eq_pathLength hG r.isPath).symm
      rw [hp] at h1; exact_mod_cast h1
    let f : Fin (D + 1) → V := fun i ↦ (r : G.Walk p.1 p.2).getVert i.1
    have hfinj : Function.Injective f := fun i j hij ↦ by
      have hnd := r.isPath.support_nodup
      have hi : i.1 < (r : G.Walk p.1 p.2).support.length := by
        rw [SimpleGraph.Walk.length_support, hrlen]; exact i.2
      have hj : j.1 < (r : G.Walk p.1 p.2).support.length := by
        rw [SimpleGraph.Walk.length_support, hrlen]; exact j.2
      have heq_s : (r : G.Walk p.1 p.2).support[i.1]'hi =
          (r : G.Walk p.1 p.2).support[j.1]'hj := by
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega),
          ← SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega)]
        exact hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq_s)
    ⟨⟨f, hfinj⟩,
      (graphOccursAt_iff _ _ _).mpr fun i j ↦ by
        have hi := isPath_induced_pathGraph hG r.isPath ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
        simpa [f, SimpleGraph.pathGraph_adj, hrlen] using hi,
      by simp [f],
      by
        change (r : G.Walk p.1 p.2).getVert D = p.2
        rw [← hrlen, SimpleGraph.Walk.getVert_length]⟩
  have hembToWalk : ∀ (ι : Fin (D + 1) ↪ V), graphOccursAt G (SimpleGraph.pathGraph (D + 1)) ι →
      ∃ w : G.Walk (ι 0) (ι (Fin.last D)), w.IsPath ∧ w.length = D ∧
        ∀ k : Fin (D + 1), w.getVert k.1 = ι k := by
    intro ι hι
    have hadj_step : ∀ k : ℕ, (hk : k < D) → G.Adj (ι ⟨k, by omega⟩) (ι ⟨k + 1, by omega⟩) :=
      fun k hk ↦ ((graphOccursAt_iff _ _ _).mp hι ⟨k, by omega⟩ ⟨k + 1, by omega⟩).mpr
        (by rw [SimpleGraph.pathGraph_adj]; left; rfl)
    let w₀ : G.Walk (ι 0) (ι (Fin.last D)) :=
      (pathWalkFromEmb ι hadj_step D le_rfl).copy (by congr 1; exact Fin.ext (by simp)) rfl
    have hw₀_len : w₀.length = D := by
      simpa [w₀] using pathWalkFromEmb_length ι hadj_step D le_rfl
    have hw₀_gv : ∀ k : Fin (D + 1), w₀.getVert k.1 = ι k := fun k ↦ by
      have hk := pathWalkFromEmb_getVert ι hadj_step D le_rfl k.1 (Nat.le_of_lt_succ k.2)
      have heq : w₀.getVert k.1 = (pathWalkFromEmb ι hadj_step D le_rfl).getVert k.1 := by
        simp only [w₀, SimpleGraph.Walk.getVert_copy]
      rw [heq, hk]; congr 1; exact Fin.ext (by dsimp; omega)
    have hw₀_path : w₀.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hsup : w₀.support = List.ofFn ι := by
        refine List.ext_getElem (by rw [w₀.length_support, List.length_ofFn, hw₀_len]) fun i hi _ ↦
          ?_
        have hi' : i < D + 1 := by rw [w₀.length_support, hw₀_len] at hi; exact hi
        have hi0 : i ≤ w₀.length := by rw [hw₀_len]; exact Nat.lt_succ_iff.mp hi'
        rw [← w₀.getVert_eq_support_getElem hi0, List.getElem_ofFn, hw₀_gv ⟨i, hi'⟩]
      rw [hsup, List.nodup_iff_injective_get]
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hi' : i < D + 1 := by simpa using hi
      have hj' : j < D + 1 := by simpa using hj
      simp only [List.get_eq_getElem, List.getElem_ofFn] at hij
      have heq' : (⟨i, hi'⟩ : Fin (D + 1)) = ⟨j, hj'⟩ := ι.injective hij
      exact Fin.ext (congrArg (Fin.val : Fin (D + 1) → ℕ) heq')
    exact ⟨w₀, hw₀_path, hw₀_len, hw₀_gv⟩
  have hbij_graph : ∀ p₁ p₂ : V × V, (h1 : G.edist p₁.1 p₁.2 = D) → (h2 : G.edist p₂.1 p₂.2 = D) →
      (toWalkEmb p₁ h1).1 = (toWalkEmb p₂ h2).1 → p₁ = p₂ := by
    intro p₁ p₂ h1 h2 heq
    have e1 := (toWalkEmb p₁ h1).2.2; have e2 := (toWalkEmb p₂ h2).2.2
    exact Prod.ext (e1.1.symm.trans ((congrArg (fun ι : Fin (D + 1) ↪ V ↦ ι 0) heq).trans e2.1))
      (e1.2.symm.trans ((congrArg (fun ι : Fin (D + 1) ↪ V ↦ ι (Fin.last D)) heq).trans e2.2))
  have hP : distPairCount G D = unlabeledCount G (SimpleGraph.pathGraph (D + 1)) := by
    rw [distPairCount_def, unlabeledCount_def]
    refine Finset.card_bij (fun p hp ↦ (toWalkEmb p (Finset.mem_filter.mp hp).2).1)
      (fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (toWalkEmb p (Finset.mem_filter.mp hp).2).2.1⟩)
      (fun p₁ h1 p₂ h2 heq ↦ hbij_graph p₁ p₂ (Finset.mem_filter.mp h1).2
        (Finset.mem_filter.mp h2).2 heq) ?_
    intro ι hι
    obtain ⟨w, hw_path, hw_len, hw_gv⟩ := hembToWalk ι (Finset.mem_filter.mp hι).2
    have hdist : G.edist (ι 0) (ι (Fin.last D)) = D := by
      rw [isAcyclic_edist_eq_pathLength hG hw_path, hw_len]
    refine ⟨(ι 0, ι (Fin.last D)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩, ?_⟩
    obtain ⟨w', hw'_path, hw'_len, hw'_gv⟩ :=
      hembToWalk _ (toWalkEmb (ι 0, ι (Fin.last D)) hdist).2.1
    let e' := (toWalkEmb (ι 0, ι (Fin.last D)) hdist).2.2
    have hw'_copy_path : (w'.copy e'.1 e'.2).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
      exact hw'_path.support_nodup
    have huniq : w'.copy e'.1 e'.2 = w := congrArg Subtype.val
      (@Subsingleton.elim _ (hG.subsingleton_path _ _) ⟨w'.copy e'.1 e'.2, hw'_copy_path⟩
        ⟨w, hw_path⟩)
    ext k
    have hk_eq : (toWalkEmb (ι 0, ι (Fin.last D)) hdist).1 k =
        (w'.copy e'.1 e'.2).getVert k.1 := by
      rw [SimpleGraph.Walk.getVert_copy]; exact (hw'_gv k).symm
    rw [hk_eq, huniq, hw_gv k]
  have hL : distLabeledPairCount G X D a b =
      ∑ mid : Fin (D - 1) → Fin n, motifCount G X (chainMotif mid) := by
    rw [distLabeledPairCount_def]
    simp_rw [motifCount_eq_sum]
    rw [Finset.sum_comm]
    have hrhs : (∑ ι : Fin (D + 1) ↪ V, ∑ mid : Fin (D - 1) → Fin n,
        if motifOccursAt G X (chainMotif mid) ι then 1 else 0) =
        (Finset.univ.filter fun ι : Fin (D + 1) ↪ V ↦
          graphOccursAt G (SimpleGraph.pathGraph (D + 1)) ι ∧
            X (ι 0) = a ∧ X (ι (Fin.last D)) = b).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      by_cases hg : graphOccursAt G (SimpleGraph.pathGraph (D + 1)) ι ∧
          X (ι 0) = a ∧ X (ι (Fin.last D)) = b
      · rw [ite_eq_left hg]
        let mid₀ : Fin (D - 1) → Fin n := fun j ↦ X (ι ⟨j.1 + 1, by omega⟩)
        rw [Finset.sum_eq_single mid₀]
        · refine ite_eq_left_iff.mpr fun hneg ↦ False.elim (hneg ⟨hg.1, funext fun k ↦ ?_⟩)
          dsimp only [chainMotif]; split_ifs with h0 hlast
          · have hk0 : k = 0 := Fin.ext h0; rw [hk0]; exact hg.2.1
          · have hkl : k = Fin.last D := Fin.ext hlast; rw [hkl]; exact hg.2.2
          · simp only [mid₀]; congr 1; exact Fin.ext (by dsimp; omega)
        · intro mid _ hne; refine ite_eq_right_iff.mpr fun hocc ↦ False.elim (hne ?_)
          funext j; have hval := congrFun hocc.2 ⟨j.1 + 1, by omega⟩
          dsimp only [chainMotif] at hval
          rw [dite_eq_right (by omega), dite_eq_right (by have := j.isLt; omega)] at hval
          rw [show (⟨j.1 + 1 - 1, by have := j.isLt; omega⟩ : Fin (D - 1)) = j from
            Fin.ext (by dsimp)] at hval
          exact hval.symm
        · simp
      · rw [ite_eq_right hg]
        refine Finset.sum_eq_zero fun mid _ ↦ ite_eq_right_iff.mpr fun hocc ↦ False.elim (hg ?_)
        refine ⟨hocc.1, ?_, ?_⟩
        · have h0 := congrFun hocc.2 0; simpa [chainMotif] using h0
        · have hlast := congrFun hocc.2 (Fin.last D)
          dsimp [chainMotif] at hlast
          rw [dite_eq_right (by omega), dite_eq_left rfl] at hlast; exact hlast
    rw [hrhs]
    refine Finset.card_bij (fun p hp ↦ (toWalkEmb p (Finset.mem_filter.mp hp).2.1).1) ?_ ?_ ?_
    · intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨hd, ha, hb⟩
      have ep := (toWalkEmb p hd).2.2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (toWalkEmb p hd).2.1, ep.1.symm ▸ ha, ep.2.symm ▸ hb⟩
    · intro p₁ h1 p₂ h2 heq
      exact hbij_graph p₁ p₂ (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1 heq
    · intro ι hι
      rcases (Finset.mem_filter.mp hι).2 with ⟨hg, ha, hb⟩
      obtain ⟨w, hw_path, hw_len, hw_gv⟩ := hembToWalk ι hg
      have hdist : G.edist (ι 0) (ι (Fin.last D)) = D := by
        rw [isAcyclic_edist_eq_pathLength hG hw_path, hw_len]
      refine ⟨(ι 0, ι (Fin.last D)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist, ha, hb⟩, ?_⟩
      obtain ⟨w', hw'_path, hw'_len, hw'_gv⟩ :=
        hembToWalk _ (toWalkEmb (ι 0, ι (Fin.last D)) hdist).2.1
      let e' := (toWalkEmb (ι 0, ι (Fin.last D)) hdist).2.2
      have hw'_copy_path : (w'.copy e'.1 e'.2).IsPath := by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_copy]
        exact hw'_path.support_nodup
      have huniq : w'.copy e'.1 e'.2 = w := congrArg Subtype.val
        (@Subsingleton.elim _ (hG.subsingleton_path _ _) ⟨w'.copy e'.1 e'.2, hw'_copy_path⟩
          ⟨w, hw_path⟩)
      ext k
      have hk_eq : (toWalkEmb (ι 0, ι (Fin.last D)) hdist).1 k =
          (w'.copy e'.1 e'.2).getVert k.1 := by
        rw [SimpleGraph.Walk.getVert_copy]; exact (hw'_gv k).symm
      rw [hk_eq, huniq, hw_gv k]
  refine ⟨hP, hL, ?_⟩
  rw [distCorr_eq_distCorrNorm, distCorrNorm, hL, hP, Nat.cast_sum, Finset.sum_div]
  rfl

/-- Every path graph `SimpleGraph.pathGraph m` is acyclic and hence `1`-chordal. -/
theorem isDistChordal_one_pathGraph (m : ℕ) : (SimpleGraph.pathGraph m).IsDistChordal 1 := by
  rw [SimpleGraph.isDistChordal_one_iff]
  exact (SimpleGraph.isAcyclic_pathGraph m).isChordal

private lemma pathGraph_mem_mid {D k' : ℕ} (hkD : k' + 1 ≤ D) :
    ∀ {a b : Fin (D + 1)} (p : (SimpleGraph.pathGraph (D + 1)).Walk a b),
      a.1 ≤ k' → k' + 1 ≤ b.1 → (⟨k', by omega⟩ : Fin (D + 1)) ∈ p.support
  | _, _, .nil, ha, hb => False.elim (by omega)
  | a, _, .cons hadj q, ha, hb => by
    have hstep := SimpleGraph.pathGraph_adj.mp hadj
    rcases eq_or_lt_of_le ha with haeq | halt
    · rw [← show a = ⟨k', by omega⟩ from Fin.ext haeq]
      exact SimpleGraph.Walk.start_mem_support _
    · exact List.mem_cons_of_mem _
        (pathGraph_mem_mid hkD q (by rcases hstep with h | h <;> omega) hb)

/-- **MF2 distance-`D` chain factorization** on `pathGraph (D + 1)` (`D ≥ 1`) under `d = 1` Markov +
spatial homogeneity: `(∏ k, ⟨[[x_k x_{k+1}]]⟩) / (∏ middle k, ⟨[[x_{k+1}]]⟩) = ⟨[[x]]⟩`. -/
theorem pathGraph_normMotif_chain_factorization [DecidableEq V] {D : ℕ}
    (hD : 1 ≤ D) (G : SimpleGraph V) {P : (V → Fin n) → ℝ} (hP : IsProbDist P)
    (hHom : IsSpatiallyHomogeneous G P (D + 1))
    (hocc : 0 < unlabeledCount G (SimpleGraph.pathGraph (D + 1)))
    (hGM : ∀ ι : Fin (D + 1) ↪ V, graphOccursAt G (SimpleGraph.pathGraph (D + 1)) ι →
      IsGlobalMarkov (SimpleGraph.pathGraph (D + 1))
        (configCondIndep (isProbDist_motifMarginalLaw hP ι)))
    (x : Fin (D + 1) → Fin n) (hnonz : ∀ k : Fin D, 1 ≤ k.1 →
      (∑ X : V → Fin n, P X * normMotifCount G X (nodeMotif (x ⟨k.1, by omega⟩))) ≠ 0) :
    let exp := fun {m : ℕ} (M : Motif m n) ↦ ∑ X : V → Fin n, P X * normMotifCount G X M
    exp ⟨SimpleGraph.pathGraph (D + 1), x⟩ =
      (∏ k : Fin D, exp (edgeMotif (x k.castSucc) (x k.succ))) /
        ∏ k ∈ (Finset.univ.filter fun j : Fin (D + 1) ↦ 1 ≤ j.1 ∧ j.1 < D),
          exp (nodeMotif (x k)) := by
  classical
  intro exp
  let M₀ : Motif (D + 1) n := ⟨SimpleGraph.pathGraph (D + 1), x⟩
  obtain ⟨ι₀, hι₀⟩ := exists_graphOccursAt_of_pos hocc
  have hPι : IsProbDist (motifMarginalLaw P ι₀) := isProbDist_motifMarginalLaw hP ι₀
  have hGMι := hGM ι₀ hι₀
  have hexp_node : ∀ j : Fin (D + 1),
      cylinderMarginal (motifMarginalLaw P ι₀) ({j} : Set (Fin (D + 1))) x =
        exp (nodeMotif (x j)) := fun j ↦ by
    let e : Fin 1 ↪ Fin (D + 1) := ⟨![j], fun a b _ ↦ Subsingleton.elim a b⟩
    have hr : Set.range e = {j} := by
      ext q; exact ⟨fun ⟨p, hp⟩ ↦ by rw [Subsingleton.elim p 0] at hp; exact hp.symm,
        fun hq ↦ ⟨0, hq.symm⟩⟩
    have hM : M₀.restrict e = nodeMotif (x j) := by
      apply Motif.ext
      · ext p q; simp [Subsingleton.elim p q]
      · ext p; rw [Subsingleton.elim p 0]; rfl
    change cylinderMarginal (motifMarginalLaw P ι₀) ({j} : Set (Fin (D + 1))) M₀.x = _
    rw [← hr, cylinderMarginal_motifMarginalLaw_range_eq_motifProb, hM]
    exact motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom
      (by omega) (by rw [← hM]; exact unlabeledCount_restrict_pos G hocc _)
      (by rw [← hM]; exact graphOccursAt_restrict G hι₀ _)
  have hexp_edge : ∀ k : Fin D,
      cylinderMarginal (motifMarginalLaw P ι₀)
        ({k.castSucc, k.succ} : Set (Fin (D + 1))) x =
        exp (edgeMotif (x k.castSucc) (x k.succ)) := fun k ↦ by
    have hne : k.castSucc ≠ k.succ := Fin.ne_of_val_ne (by simp)
    let e : Fin 2 ↪ Fin (D + 1) := ⟨![k.castSucc, k.succ], fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> dsimp at h <;>
        first | rfl | exact absurd h hne | exact absurd h hne.symm⟩
    have he0 : e 0 = k.castSucc := rfl
    have he1 : e 1 = k.succ := rfl
    have hr : Set.range e = {k.castSucc, k.succ} := by
      ext q; refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ ⟨0, h1.symm⟩) (fun h2 ↦ ⟨1, h2.symm⟩)⟩
      rintro ⟨p, rfl⟩; fin_cases p <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hM : M₀.restrict e = edgeMotif (x k.castSucc) (x k.succ) := by
      apply Motif.ext
      · ext p q; fin_cases p <;> fin_cases q <;>
          simp [he0, he1, M₀, SimpleGraph.pathGraph_adj]
      · ext p; fin_cases p <;> rfl
    change cylinderMarginal (motifMarginalLaw P ι₀)
      ({k.castSucc, k.succ} : Set (Fin (D + 1))) M₀.x = _
    rw [← hr, cylinderMarginal_motifMarginalLaw_range_eq_motifProb, hM]
    exact motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom
      (by omega) (by rw [← hM]; exact unlabeledCount_restrict_pos G hocc _)
      (by rw [← hM]; exact graphOccursAt_restrict G hι₀ _)
  have hprefix : ∀ (k : ℕ) (hk : 1 ≤ k) (hkD : k ≤ D),
      cylinderMarginal (motifMarginalLaw P ι₀)
          {j : Fin (D + 1) | j.1 ≤ k} x *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (D + 1) ↦ 1 ≤ j.1 ∧ j.1 < k),
          exp (nodeMotif (x j))) =
        ∏ r ∈ Finset.univ.filter (fun r : Fin D ↦ r.1 < k),
          exp (edgeMotif (x r.castSucc) (x r.succ)) := by
    intro k hk hkD; induction k with
    | zero => omega
    | succ k' ih =>
      rcases eq_or_lt_of_le hk with hk1 | hk'
      · obtain rfl : k' = 0 := by omega
        have hfe : (Finset.univ.filter fun j : Fin (D + 1) ↦ 1 ≤ j.1 ∧ j.1 < 0 + 1) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j _ ↦ by omega
        rw [hfe, Finset.prod_empty, mul_one]
        have hset : {j : Fin (D + 1) | j.1 ≤ 0 + 1} =
            {(⟨0, hD⟩ : Fin D).castSucc, (⟨0, hD⟩ : Fin D).succ} := by
          ext j; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
            Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
        have hf : (Finset.univ.filter fun r : Fin D ↦ r.1 < 0 + 1) = {⟨0, hD⟩} := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hset, hf, Finset.prod_singleton, hexp_edge ⟨0, hD⟩]
      · have hk1 : 1 ≤ k' := by omega
        have hkD' : k' ≤ D := by omega
        have hk'D : k' < D := by omega
        have ih' := ih hk1 hkD'
        let A : Set (Fin (D + 1)) := {j : Fin (D + 1) | j.1 < k'}
        let B : Set (Fin (D + 1)) := {⟨k' + 1, by omega⟩}
        let C : Set (Fin (D + 1)) := {⟨k', by omega⟩}
        have hAB : Disjoint A B := by
          rw [Set.disjoint_left]; intro j hjA hjB
          simp only [A, Set.mem_ofPred_eq] at hjA
          simp only [B, Set.mem_singleton_iff, Fin.ext_iff] at hjB
          omega
        have hAC : Disjoint A C := by
          rw [Set.disjoint_left]; intro j hjA hjC
          simp only [A, Set.mem_ofPred_eq] at hjA
          simp only [C, Set.mem_singleton_iff, Fin.ext_iff] at hjC
          omega
        have hBC : Disjoint B C := by
          rw [Set.disjoint_singleton]; simp [Fin.ext_iff]
        have hsep : (SimpleGraph.pathGraph (D + 1)).Separates A B C := by
          rw [SimpleGraph.separates_iff]; intro u hu v hv w
          simp only [A, Set.mem_ofPred_eq] at hu
          simp only [B, Set.mem_singleton_iff] at hv
          exact ⟨⟨k', by omega⟩, pathGraph_mem_mid hkD w (by omega) (by rw [hv]), rfl⟩
        have hgm := (configCondIndep_iff_cylinderMarginal_of_disjoint hPι hAB).mp
          (hGMι hAB hAC hBC hsep) x
        have hAuBuC : A ∪ B ∪ C = {j : Fin (D + 1) | j.1 ≤ k' + 1} := by
          ext j; simp only [A, B, C, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
            Fin.ext_iff]; omega
        have hAuC : A ∪ C = {j : Fin (D + 1) | j.1 ≤ k'} := by
          ext j; simp only [A, C, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
            Fin.ext_iff]; omega
        have hBuC : B ∪ C = {(⟨k', hk'D⟩ : Fin D).castSucc, (⟨k', hk'D⟩ : Fin D).succ} := by
          ext j
          simp only [B, C, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff,
            Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
          omega
        rw [hAuBuC, hAuC, hBuC, hexp_node ⟨k', by omega⟩,
          hexp_edge ⟨k', hk'D⟩] at hgm
        have hfilt_node : (Finset.univ.filter fun j : Fin (D + 1) ↦ 1 ≤ j.1 ∧ j.1 < k' + 1) =
            insert ⟨k', by omega⟩
              (Finset.univ.filter fun j : Fin (D + 1) ↦ 1 ≤ j.1 ∧ j.1 < k') := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot_node : (⟨k', by omega⟩ : Fin (D + 1)) ∉
            Finset.univ.filter fun j : Fin (D + 1) ↦ 1 ≤ j.1 ∧ j.1 < k' := by
          simp
        have hfilt_edge : (Finset.univ.filter fun r : Fin D ↦ r.1 < k' + 1) =
            insert ⟨k', hk'D⟩ (Finset.univ.filter fun r : Fin D ↦ r.1 < k') := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot_edge : (⟨k', hk'D⟩ : Fin D) ∉
            Finset.univ.filter fun r : Fin D ↦ r.1 < k' := by
          simp
        rw [hfilt_node, Finset.prod_insert hnot_node, hfilt_edge, Finset.prod_insert hnot_edge]
        calc cylinderMarginal (motifMarginalLaw P ι₀) {j : Fin (D + 1) | j.1 ≤ k' + 1} x *
              (exp (nodeMotif (x ⟨k', by omega⟩)) *
                ∏ j ∈ Finset.univ.filter (fun j : Fin (D + 1) ↦ 1 ≤ j.1 ∧ j.1 < k'),
                  exp (nodeMotif (x j)))
            = (cylinderMarginal (motifMarginalLaw P ι₀) {j : Fin (D + 1) | j.1 ≤ k' + 1} x *
                exp (nodeMotif (x ⟨k', by omega⟩))) *
                ∏ j ∈ Finset.univ.filter (fun j : Fin (D + 1) ↦ 1 ≤ j.1 ∧ j.1 < k'),
                  exp (nodeMotif (x j)) := by ring
          _ = (cylinderMarginal (motifMarginalLaw P ι₀) {j : Fin (D + 1) | j.1 ≤ k'} x *
                exp (edgeMotif (x (⟨k', hk'D⟩ : Fin D).castSucc)
                  (x (⟨k', hk'D⟩ : Fin D).succ))) *
                ∏ j ∈ Finset.univ.filter (fun j : Fin (D + 1) ↦ 1 ≤ j.1 ∧ j.1 < k'),
                  exp (nodeMotif (x j)) := by rw [hgm]
          _ = exp (edgeMotif (x (⟨k', hk'D⟩ : Fin D).castSucc) (x (⟨k', hk'D⟩ : Fin D).succ)) *
                (cylinderMarginal (motifMarginalLaw P ι₀) {j : Fin (D + 1) | j.1 ≤ k'} x *
                ∏ j ∈ Finset.univ.filter (fun j : Fin (D + 1) ↦ 1 ≤ j.1 ∧ j.1 < k'),
                  exp (nodeMotif (x j))) := by ring
          _ = _ := by rw [ih']
  cases D with
  | zero => omega
  | succ D' =>
    have hD_full := hprefix (D' + 1) (by omega) le_rfl
    have hset_u : {j : Fin (D' + 2) | j.1 ≤ D' + 1} = Set.univ := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact Nat.le_of_lt_succ j.2
    have hfilt_u : (Finset.univ.filter fun r : Fin (D' + 1) ↦ r.1 < D' + 1) = Finset.univ :=
      Finset.filter_eq_self.mpr fun r _ ↦ r.2
    rw [hset_u, hfilt_u, cylinderMarginal_univ] at hD_full
    have hlhs : motifMarginalLaw P ι₀ x = exp ⟨SimpleGraph.pathGraph (D' + 2), x⟩ := by
      change motifMarginalLaw P ι₀ M₀.x = _
      rw [motifMarginalLaw_motif_x,
        motifProb_eq_expectedNormMotifCount_of_spatiallyHomogeneous G P hHom le_rfl hocc hι₀]
    rw [hlhs] at hD_full
    have hden_ne : (∏ j ∈ Finset.univ.filter (fun j : Fin (D' + 2) ↦ 1 ≤ j.1 ∧ j.1 < D' + 1),
        exp (nodeMotif (x j))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      rcases (Finset.mem_filter.mp hj).2 with ⟨hj1, hjD⟩
      exact hnonz ⟨j.1, hjD⟩ hj1
    exact (eq_div_of_mul_eq hden_ne hD_full).symm |>.symm

private lemma latSixGraph_connected : latSixGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h0 : ∀ w : Fin 6, latSixGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact .refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : latSixGraph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : latSixGraph.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact ((SimpleGraph.Adj.reachable (by decide : latSixGraph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : latSixGraph.Adj 1 3))).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact (h0 u).symm.trans (h0 v)

private lemma latSix_edist_le_two_of_mid {u m v : Fin 6}
    (h1 : latSixGraph.Adj u m) (h2 : latSixGraph.Adj m v) :
    latSixGraph.edist u v ≤ 2 :=
  SimpleGraph.edist_le (.cons h1 (.cons h2 .nil))

private lemma latSix_edist_eq_two {u m v : Fin 6}
    (hne : u ≠ v) (hnadj : ¬ latSixGraph.Adj u v)
    (h1 : latSixGraph.Adj u m) (h2 : latSixGraph.Adj m v) :
    latSixGraph.edist u v = 2 := by
  refine le_antisymm (latSix_edist_le_two_of_mid h1 h2) ?_
  by_contra! hlt
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hlt.ne_top
  have hlen : p.length < 2 := by exact_mod_cast hp ▸ hlt
  cases p with
  | nil => exact hne rfl
  | cons hadj q => cases q with | nil => exact hnadj hadj | cons _ _ => simp at hlen

private lemma latSix_edist_0_5 : latSixGraph.edist 0 5 = 3 := by
  let walk05 : latSixGraph.Walk 0 5 :=
    .cons (by decide : latSixGraph.Adj 0 1)
      (.cons (by decide : latSixGraph.Adj 1 3)
        (.cons (by decide : latSixGraph.Adj 3 5) .nil))
  have hle : latSixGraph.edist 0 5 ≤ 3 := by simpa [walk05] using SimpleGraph.edist_le walk05
  refine le_antisymm hle ?_
  by_contra! hlt
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hlt.ne_top
  have hlen : p.length < 3 := by exact_mod_cast hp ▸ hlt
  cases p with
  | @cons _ w _ h1 q =>
    cases q with
    | nil => exact absurd h1 (by decide)
    | @cons _ z _ h2 r =>
      cases r with
      | nil => revert w h1 h2; decide
      | cons _ _ => dsimp [SimpleGraph.Walk.length] at hlen; omega

private lemma latSix_edist_1_4 : latSixGraph.edist 1 4 = 3 := by
  let walk14 : latSixGraph.Walk 1 4 :=
    .cons (by decide : latSixGraph.Adj 1 0)
      (.cons (by decide : latSixGraph.Adj 0 2)
        (.cons (by decide : latSixGraph.Adj 2 4) .nil))
  have hle : latSixGraph.edist 1 4 ≤ 3 := by simpa [walk14] using SimpleGraph.edist_le walk14
  refine le_antisymm hle ?_
  by_contra! hlt
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hlt.ne_top
  have hlen : p.length < 3 := by exact_mod_cast hp ▸ hlt
  cases p with
  | @cons _ w _ h1 q =>
    cases q with
    | nil => exact absurd h1 (by decide)
    | @cons _ z _ h2 r =>
      cases r with
      | nil => revert w h1 h2; decide
      | cons _ _ => dsimp [SimpleGraph.Walk.length] at hlen; omega

private lemma latSix_edist_two_iff (u v : Fin 6) :
    latSixGraph.edist u v = 2 ↔
      (u = 0 ∧ (v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 2 ∨ v = 5)) ∨
        (u = 2 ∧ (v = 1 ∨ v = 5)) ∨ (u = 3 ∧ (v = 0 ∨ v = 4)) ∨
        (u = 4 ∧ (v = 0 ∨ v = 3)) ∨ (u = 5 ∧ (v = 1 ∨ v = 2)) := by
  have d03 := latSix_edist_eq_two (u := 0) (m := 1) (v := 3)
    (by decide) (by decide) (by decide) (by decide)
  have d04 := latSix_edist_eq_two (u := 0) (m := 2) (v := 4)
    (by decide) (by decide) (by decide) (by decide)
  have d12 := latSix_edist_eq_two (u := 1) (m := 0) (v := 2)
    (by decide) (by decide) (by decide) (by decide)
  have d15 := latSix_edist_eq_two (u := 1) (m := 3) (v := 5)
    (by decide) (by decide) (by decide) (by decide)
  have d25 := latSix_edist_eq_two (u := 2) (m := 4) (v := 5)
    (by decide) (by decide) (by decide) (by decide)
  have d34 := latSix_edist_eq_two (u := 3) (m := 2) (v := 4)
    (by decide) (by decide) (by decide) (by decide)
  have hadj1 : ∀ x y : Fin 6, latSixGraph.Adj x y → latSixGraph.edist x y = 1 :=
    fun _ _ h ↦ SimpleGraph.edist_eq_one_iff_adj.mpr h
  fin_cases u <;> fin_cases v <;> dsimp
  all_goals
    first
    | (simp; done)
    | (rw [hadj1 _ _ (by decide)]; decide)
    | (rw [d03]; decide) | (rw [SimpleGraph.edist_comm, d03]; decide)
    | (rw [d04]; decide) | (rw [SimpleGraph.edist_comm, d04]; decide)
    | (rw [d12]; decide) | (rw [SimpleGraph.edist_comm, d12]; decide)
    | (rw [d15]; decide) | (rw [SimpleGraph.edist_comm, d15]; decide)
    | (rw [d25]; decide) | (rw [SimpleGraph.edist_comm, d25]; decide)
    | (rw [d34]; decide) | (rw [SimpleGraph.edist_comm, d34]; decide)
    | (rw [latSix_edist_0_5]; decide) | (rw [SimpleGraph.edist_comm, latSix_edist_0_5]; decide)
    | (rw [latSix_edist_1_4]; decide) | (rw [SimpleGraph.edist_comm, latSix_edist_1_4]; decide)

private lemma latSixGraph_sum3 (p : Fin 6 → Fin 6 → Fin 6 → Bool) :
    (∑ ι : Fin 3 ↪ Fin 6, if p (ι 0) (ι 1) (ι 2) = true then 1 else 0) =
      ∑ u : Fin 6, ∑ v : Fin 6, ∑ w : Fin 6,
        if (u != v && u != w && v != w && p u v w) = true then 1 else 0 := by
  classical
  let f : (Fin 3 ↪ Fin 6) → Fin 6 × Fin 6 × Fin 6 := fun ι ↦ (ι 0, ι 1, ι 2)
  have hf_inj : Function.Injective f := fun ι₁ ι₂ heq ↦ by
    ext q; fin_cases q
    · exact congrArg Fin.val (congrArg Prod.fst heq)
    · exact congrArg Fin.val (congrArg (fun t : Fin 6 × Fin 6 × Fin 6 ↦ t.2.1) heq)
    · exact congrArg Fin.val (congrArg (fun t : Fin 6 × Fin 6 × Fin 6 ↦ t.2.2) heq)
  let S : Finset (Fin 6 × Fin 6 × Fin 6) := Finset.univ.filter fun t ↦
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have himg : (∑ t ∈ S, if p t.1 t.2.1 t.2.2 = true then 1 else 0) =
      ∑ u : Fin 6, ∑ v : Fin 6, ∑ w : Fin 6,
        if (u != v && u != w && v != w && p u v w) = true then 1 else 0 := by
    simp_rw [← Finset.sum_product']
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h01 : t.1 = t.2.1 <;> by_cases h02 : t.1 = t.2.2 <;>
      by_cases h12 : t.2.1 = t.2.2 <;> simp [h01, h02, h12]
  rw [← himg]
  refine Finset.sum_bij (fun ι _ ↦ f ι) (fun ι _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ι.injective.ne (by decide), ι.injective.ne (by decide), ι.injective.ne (by decide)⟩)
    (fun _ _ _ _ heq ↦ hf_inj heq) ?_ (fun _ _ ↦ rfl)
  rintro ⟨u, v, w⟩ ht
  rcases (Finset.mem_filter.mp ht).2 with ⟨h01, h02, h12⟩
  refine ⟨⟨fun | 0 => u | 1 => v | 2 => w, fun a b h ↦ by
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq] at h ⊢
    · exact absurd h h01
    · exact absurd h h02
    · exact absurd h h01.symm
    · exact absurd h h12
    · exact absurd h h02.symm
    · exact absurd h h12.symm⟩, Finset.mem_univ _, rfl⟩

private lemma path3_occursAt_latSix_iff (ι : Fin 3 ↪ Fin 6) :
    graphOccursAt latSixGraph (SimpleGraph.pathGraph 3) ι ↔
      (latSixAdj (ι 0) (ι 1) && latSixAdj (ι 1) (ι 2) &&
        !latSixAdj (ι 0) (ι 2)) = true := by
  rw [graphOccursAt_iff]
  refine ⟨fun h ↦ ?_, fun h p q ↦ ?_⟩
  · have h01 : latSixAdj (ι 0) (ι 1) = true :=
      latSixGraph_adj.mp ((h 0 1).mpr (by simp [SimpleGraph.pathGraph_adj]))
    have h12 : latSixAdj (ι 1) (ι 2) = true :=
      latSixGraph_adj.mp ((h 1 2).mpr (by simp [SimpleGraph.pathGraph_adj]))
    have h02 : latSixAdj (ι 0) (ι 2) = false := by
      rw [Bool.eq_false_iff]; intro hbad
      have := (h 0 2).mp (latSixGraph_adj.mpr hbad)
      simp [SimpleGraph.pathGraph_adj] at this
    simp [h01, h12, h02]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at h
    rcases h with ⟨⟨h01_b, h12_b⟩, h02_b⟩
    have h01 : latSixGraph.Adj (ι 0) (ι 1) := latSixGraph_adj.mpr h01_b
    have h12 : latSixGraph.Adj (ι 1) (ι 2) := latSixGraph_adj.mpr h12_b
    have h02 : ¬ latSixGraph.Adj (ι 0) (ι 2) := fun ha ↦ h02_b (latSixGraph_adj.mp ha)
    have h10 : latSixGraph.Adj (ι 1) (ι 0) := h01.symm
    have h21 : latSixGraph.Adj (ι 2) (ι 1) := h12.symm
    have h20 : ¬ latSixGraph.Adj (ι 2) (ι 0) := fun ha ↦ h02 ha.symm
    fin_cases p <;> fin_cases q <;> dsimp
    · simp
    · exact ⟨fun _ ↦ by simp [SimpleGraph.pathGraph_adj], fun _ ↦ h01⟩
    · exact ⟨fun ha ↦ absurd ha h02, fun hp ↦ by simp [SimpleGraph.pathGraph_adj] at hp⟩
    · exact ⟨fun _ ↦ by simp [SimpleGraph.pathGraph_adj], fun _ ↦ h10⟩
    · simp
    · exact ⟨fun _ ↦ by simp [SimpleGraph.pathGraph_adj], fun _ ↦ h12⟩
    · exact ⟨fun ha ↦ absurd ha h20, fun hp ↦ by simp [SimpleGraph.pathGraph_adj] at hp⟩
    · exact ⟨fun _ ↦ by simp [SimpleGraph.pathGraph_adj], fun _ ↦ h21⟩
    · simp

private lemma latSix_path3_unlabeledCount :
    unlabeledCount latSixGraph (SimpleGraph.pathGraph 3) = 20 := by
  classical
  rw [unlabeledCount_eq_sum]
  have hcongr : (∑ ι : Fin 3 ↪ Fin 6,
      if graphOccursAt latSixGraph (SimpleGraph.pathGraph 3) ι then 1 else 0) =
      ∑ ι : Fin 3 ↪ Fin 6,
        if (latSixAdj (ι 0) (ι 1) && latSixAdj (ι 1) (ι 2) &&
            !latSixAdj (ι 0) (ι 2)) = true then 1 else 0 :=
    Finset.sum_congr rfl fun ι _ ↦ by simp only [path3_occursAt_latSix_iff ι]
  rw [hcongr,
    latSixGraph_sum3 (fun u v w ↦ latSixAdj u v && latSixAdj v w && !latSixAdj u w)]
  decide

private lemma latSix_path3_end11_sum :
    (∑ c : Fin 2,
      motifCount latSixGraph (![1, 0, 0, 0, 1, 0] : Fin 6 → Fin 2)
        (chainThreeMotif 1 c 1)) = 2 := by
  classical
  let X : Fin 6 → Fin 2 := ![1, 0, 0, 0, 1, 0]
  have hiff : ∀ (c : Fin 2) (ι : Fin 3 ↪ Fin 6),
      motifOccursAt latSixGraph X (chainThreeMotif 1 c 1) ι ↔
        (latSixAdj (ι 0) (ι 1) && latSixAdj (ι 1) (ι 2) && !latSixAdj (ι 0) (ι 2) &&
          (X (ι 0) == 1) && (X (ι 1) == c) && (X (ι 2) == 1)) = true := by
    intro c ι
    rw [motifOccursAt_def, chainThreeMotif_a, path3_occursAt_latSix_iff]
    refine ⟨fun ⟨hg, hx⟩ ↦ ?_, fun hb ↦ ?_⟩
    · have hx0 : X (ι 0) = 1 := congrFun hx 0
      have hx1 : X (ι 1) = c := congrFun hx 1
      have hx2 : X (ι 2) = 1 := congrFun hx 2
      simp [hg, hx0, hx1, hx2]
    · simp only [Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with ⟨⟨⟨hg, hx0⟩, hx1⟩, hx2⟩
      refine ⟨by simp [hg], funext fun p ↦ ?_⟩
      fin_cases p <;> [exact hx0; exact hx1; exact hx2]
  have hc : ∀ c : Fin 2, motifCount latSixGraph X (chainThreeMotif 1 c 1) =
      ∑ u : Fin 6, ∑ v : Fin 6, ∑ w : Fin 6,
        if (u != v && u != w && v != w &&
            (latSixAdj u v && latSixAdj v w && !latSixAdj u w &&
              (X u == 1) && (X v == c) && (X w == 1))) = true then 1 else 0 := fun c ↦ by
    rw [motifCount_eq_sum]
    have hcongr : (∑ ι : Fin 3 ↪ Fin 6,
        if motifOccursAt latSixGraph X (chainThreeMotif 1 c 1) ι then 1 else 0) =
        ∑ ι : Fin 3 ↪ Fin 6,
          if (latSixAdj (ι 0) (ι 1) && latSixAdj (ι 1) (ι 2) && !latSixAdj (ι 0) (ι 2) &&
              (X (ι 0) == 1) && (X (ι 1) == c) && (X (ι 2) == 1)) = true then 1 else 0 :=
      Finset.sum_congr rfl fun ι _ ↦ by simp only [hiff c ι]
    rw [hcongr, latSixGraph_sum3 (fun u v w ↦
      latSixAdj u v && latSixAdj v w && !latSixAdj u w &&
        (X u == 1) && (X v == c) && (X w == 1))]
  change (∑ c : Fin 2, motifCount latSixGraph X (chainThreeMotif 1 c 1)) = 2
  rw [Fin.sum_univ_two, hc 0, hc 1]
  decide

/-- **Counterexample to unconditional `\eqref{eq:CabDmots}` (`article2col.tex`, lines 2421–2430)**:
on the connected cyclic `2 × 3` square-lattice patch `latSixGraph` at distance `D = 2` with
configuration `X = ![1, 0, 0, 0, 1, 0]` (`2` infected nodes at the axial distance-`2` pair
`(0, 4)`, `4` susceptible nodes, so all denominators `distPairCount latSixGraph 2 = 12`,
`[P₃] = 20`, and `⟦I⟧ = 1/3 > 0` are strictly positive), the true distance-`2` correlation
`\eqref{eq:CabDn}` equals `distCorrNorm latSixGraph X 2 1 1 = 3 / 2`, whereas the `(D + 1)`-chain
formula `\eqref{eq:CabDmots}` evaluates to `9 / 10 ≠ 3 / 2` because axial distance-`2` pairs are
connected by `1` induced `P₃` while `4`-cycle diagonal pairs are connected by `2` induced `P₃`s. -/
theorem counterexample_CabDmots_latSixGraph :
    let G := latSixGraph
    let X : Fin 6 → Fin 2 := ![1, 0, 0, 0, 1, 0]
    let chainFormula : ℝ :=
      (∑ c : Fin 2, normMotifCount G X (chainThreeMotif 1 c 1)) /
        (normMotifCount G X (nodeMotif 1) * normMotifCount G X (nodeMotif 1))
    G.Connected ∧
      distPairCount G 2 = 12 ∧
      unlabeledCount G (SimpleGraph.pathGraph 3) = 20 ∧
      normMotifCount G X (nodeMotif 1) = 1 / 3 ∧
      distCorr G X 2 1 1 = 3 / 2 ∧
      distCorrNorm G X 2 1 1 = 3 / 2 ∧
      chainFormula = 9 / 10 ∧
      distCorrNorm G X 2 1 1 ≠ chainFormula := by
  classical
  intro G X chainFormula
  have hdp : distPairCount G 2 = 12 := by
    rw [distPairCount_def]
    have hfilt : (Finset.univ.filter fun p : Fin 6 × Fin 6 ↦ G.edist p.1 p.2 = (2 : ℕ)) =
        Finset.univ.filter fun p : Fin 6 × Fin 6 ↦
          (p.1 = 0 ∧ (p.2 = 3 ∨ p.2 = 4)) ∨ (p.1 = 1 ∧ (p.2 = 2 ∨ p.2 = 5)) ∨
          (p.1 = 2 ∧ (p.2 = 1 ∨ p.2 = 5)) ∨ (p.1 = 3 ∧ (p.2 = 0 ∨ p.2 = 4)) ∨
          (p.1 = 4 ∧ (p.2 = 0 ∨ p.2 = 3)) ∨ (p.1 = 5 ∧ (p.2 = 1 ∨ p.2 = 2)) := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact latSix_edist_two_iff u v
    rw [hfilt]; decide
  have hdlp : distLabeledPairCount G X 2 1 1 = 2 := by
    rw [distLabeledPairCount_def]
    have hfilt : (Finset.univ.filter fun p : Fin 6 × Fin 6 ↦
          G.edist p.1 p.2 = (2 : ℕ) ∧ X p.1 = 1 ∧ X p.2 = 1) =
        Finset.univ.filter fun p : Fin 6 × Fin 6 ↦
          ((p.1 = 0 ∧ (p.2 = 3 ∨ p.2 = 4)) ∨ (p.1 = 1 ∧ (p.2 = 2 ∨ p.2 = 5)) ∨
           (p.1 = 2 ∧ (p.2 = 1 ∨ p.2 = 5)) ∨ (p.1 = 3 ∧ (p.2 = 0 ∨ p.2 = 4)) ∨
           (p.1 = 4 ∧ (p.2 = 0 ∨ p.2 = 3)) ∨ (p.1 = 5 ∧ (p.2 = 1 ∨ p.2 = 2))) ∧
          X p.1 = 1 ∧ X p.2 = 1 := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (latSixGraph.edist u v = 2 ∧ X u = 1 ∧ X v = 1) ↔ _
      rw [latSix_edist_two_iff u v]
    rw [hfilt]; decide
  have hmc1 : motifCount G X (nodeMotif 1) = 2 := by
    rw [motifCount_eq_sum]
    let eq1 : (Fin 1 ↪ Fin 6) ≃ Fin 6 :=
      ⟨fun ι ↦ ι 0, fun v ↦ ⟨fun _ ↦ v, fun a b _ ↦ Subsingleton.elim a b⟩,
        fun ι ↦ by ext i; exact congrArg Fin.val (congrArg ι (Subsingleton.elim 0 i)),
        fun _ ↦ rfl⟩
    have hocc : ∀ ι : Fin 1 ↪ Fin 6,
        motifOccursAt G X (nodeMotif 1) ι ↔ X (ι 0) = 1 := by
      intro ι; rw [motifOccursAt_iff]
      exact ⟨fun h ↦ h.2 0, fun hx ↦ ⟨fun i j ↦ by simp [Subsingleton.elim i j],
        fun i ↦ by rw [Subsingleton.elim i 0]; exact hx⟩⟩
    have hsum1 : (∑ ι : Fin 1 ↪ Fin 6, if motifOccursAt G X (nodeMotif 1) ι then 1 else 0) =
        ∑ v : Fin 6, if X v = 1 then 1 else 0 := by
      rw [← eq1.sum_comp]
      refine Finset.sum_congr rfl fun ι _ ↦ ?_
      simp only [hocc ι]; rfl
    rw [hsum1]; decide
  have hnorm1 : normMotifCount G X (nodeMotif 1) = 1 / 3 := by
    rw [normMotifCount_def, nodeMotif_a, unlabeledCount_complete_one, hmc1]
    norm_num
  have hp3 : unlabeledCount G (SimpleGraph.pathGraph 3) = 20 := latSix_path3_unlabeledCount
  have hcsum : chainFormula = 9 / 10 := by
    dsimp only [chainFormula]
    rw [Fin.sum_univ_two, normMotifCount_def, normMotifCount_def, chainThreeMotif_a,
      chainThreeMotif_a, hp3, hnorm1]
    have hc2 := latSix_path3_end11_sum
    rw [Fin.sum_univ_two] at hc2
    have hc2r : ((motifCount G X (chainThreeMotif 1 0 1) : ℝ) +
        (motifCount G X (chainThreeMotif 1 1 1) : ℝ)) = 2 := by exact_mod_cast hc2
    push_cast
    norm_num
    linarith
  have hdcn : distCorrNorm G X 2 1 1 = 3 / 2 := by
    rw [distCorrNorm, hdlp, hdp, hnorm1]; norm_num
  have hdc : distCorr G X 2 1 1 = 3 / 2 := by
    rw [distCorr_eq_distCorrNorm, hdcn]
  exact ⟨latSixGraph_connected, hdp, hp3, hnorm1, hdc, hdcn, hcsum, by rw [hdcn, hcsum]; norm_num⟩

end Correlations

end Papers.arxiv_2111_07643
