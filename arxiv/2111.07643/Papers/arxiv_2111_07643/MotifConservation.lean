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

public import Papers.arxiv_2111_07643.Motifs
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Conservation Laws and Triple-Count Identities for Network Motifs

Formalization of Section `\ref{sec:alg:iv}`, Appendix `\ref{sec:Conservation-equations}`, and
Section `\ref{sec:clex}` (`\eqref{eq:munl123}`, `\eqref{eq:triples}`, `\eqref{eq:motUNL3hom}`)
from Bert Wuyts and Jan Sieber, *"Mean-field models of dynamics on networks via moment closure: an
automated procedure"* (`arXiv:2111.07643`):

1. **Label-sum conservation (`\eqref{eq:cons}`, `\eqref{eq:cons:norm}`, `\eqref{eq:alginv1}`)**:
   `sum_motifCount_eq_unlabeledCount` (`∑ x, [x^a] = [a]`) and `sum_normMotifCount_eq_one`.
2. **Stub conservation (`\eqref{eq:cons2}`, `\eqref{eq:alginv2}`)**: exact extension-fiber
   identities, general uniform-extension conservation
   `sum_motifCount_replaceLabel_of_uniform_extensions` and
   `sum_normMotifCount_replaceLabel_of_uniform_extensions`, specializations to 2-motifs on
   `κ`-regular graphs (`sum_motifCount_edge_stub_regular`) and 3-chains on `κ`-regular
   triangle-free graphs (`sum_motifCount_path3_stub_regular_triangleFree`), and spatial-homogeneity
   stub conservation (`sum_normMotifCount_replaceLabel_of_spatialHom`).
3. **Triple-count identities (`\eqref{eq:munl123}`, `\eqref{eq:triples}`,
   `\eqref{eq:motUNL3hom}`)**: `unlabeledCount_complete_one`,
   `unlabeledCount_complete_two_eq_sum_degree`, `path3_add_triangle_eq_sum_degree_mul_pred`, and
   `path3_eq_regular_triangleFree`.

## Main declarations

* `Papers.arxiv_2111_07643.sum_motifCount_eq_unlabeledCount`, `sum_normMotifCount_eq_one`,
  `sum_motifCount_replaceLabel_eq_sum_extensions`, `unlabeledCount_eq_sum_extensions`,
  `sum_motifCount_replaceLabel_of_uniform_extensions`,
  `sum_normMotifCount_replaceLabel_of_uniform_extensions`,
  `sum_motifCount_edge_stub_regular`, `sum_motifCount_path3_stub_regular_triangleFree`,
  `sum_normMotifCount_replaceLabel_of_spatialHom`
* `Papers.arxiv_2111_07643.unlabeledCount_complete_one`,
  `unlabeledCount_complete_two_eq_sum_degree`, `path3_add_triangle_eq_sum_degree_mul_pred`,
  `path3_eq_regular_triangleFree`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:alg:iv}` (`\eqref{eq:cons}`, `\eqref{eq:cons:norm}`, `\eqref{eq:cons2}`),
    Appendix `\ref{sec:Conservation-equations}` (`\eqref{eq:alginv1}`, `\eqref{eq:alginv2}`):
    `sum_motifCount_eq_unlabeledCount`, `sum_normMotifCount_eq_one`,
    `sum_motifCount_replaceLabel_of_uniform_extensions`,
    `sum_normMotifCount_replaceLabel_of_uniform_extensions`, `sum_motifCount_edge_stub_regular`,
    `sum_motifCount_path3_stub_regular_triangleFree`,
    `sum_normMotifCount_replaceLabel_of_spatialHom`.
  - Section `\ref{sec:clex}` (`\eqref{eq:munl123}`, `\eqref{eq:triples}`, `\eqref{eq:motUNL3hom}`):
    `unlabeledCount_complete_one`, `unlabeledCount_complete_two_eq_sum_degree`,
    `path3_add_triangle_eq_sum_degree_mul_pred`, `path3_eq_regular_triangleFree`.

## Formalization Notes

See `MotifCounterexamples.lean` for the degree-homogeneous non-triangle-free counterexample to
unconditional `\eqref{eq:cons2}` / `\eqref{eq:alginv2}`.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

section ConservationLaws

variable {V : Type*} [Fintype V] {m n : ℕ}

/-- **Label-sum conservation law** (`\eqref{eq:cons}`, `\eqref{eq:alginv1}`): summing `[x^a]` over
all state labelings `x : Fin m → Fin n` yields `[a]`. -/
theorem sum_motifCount_eq_unlabeledCount (G : SimpleGraph V) (X : V → Fin n)
    (a : SimpleGraph (Fin m)) :
    ∑ x : Fin m → Fin n, motifCount G X ⟨a, x⟩ = unlabeledCount G a := by
  classical
  simp_rw [motifCount_eq_sum]
  rw [Finset.sum_comm, unlabeledCount_eq_sum]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  by_cases ha : graphOccursAt G a ι
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha)), Finset.sum_eq_single (X ∘ ι)]
    · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨ha, rfl⟩)
    · intro x _ hx
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hx
    · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha h))]
    exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (ha h.1)

/-- **Normalized label-sum conservation law** (`\eqref{eq:cons:norm}`, `\eqref{eq:alginv1}`):
whenever `unlabeledCount G a ≠ 0`, `∑ x, [[x^a]] = 1`. -/
theorem sum_normMotifCount_eq_one (G : SimpleGraph V) (X : V → Fin n)
    (a : SimpleGraph (Fin m)) (ha : 0 < unlabeledCount G a) :
    ∑ x : Fin m → Fin n, normMotifCount G X ⟨a, x⟩ = 1 := by
  simp_rw [normMotifCount_def, ← Finset.sum_div]
  have hsum : (∑ x : Fin m → Fin n, (motifCount G X ⟨a, x⟩ : ℝ)) =
      (unlabeledCount G a : ℝ) := by
    exact_mod_cast sum_motifCount_eq_unlabeledCount G X a
  rw [hsum, div_self (Nat.cast_pos.mpr ha).ne']

/-- **Exact 1-node deletion relation by extension fibers**: summing `[M_{ℓ ↦ k}]` over species
`k : Fin n` expresses the sum over embeddings `ι' : Fin m ↪ V` matching `M.deleteNode ℓ` weighted
by `graphExtCount G M.a ℓ ι'`. -/
theorem sum_motifCount_replaceLabel_eq_sum_extensions (G : SimpleGraph V) (X : V → Fin n)
    (M : Motif (m + 1) n) (ℓ : Fin (m + 1)) :
    let _ := Classical.decPred (motifOccursAt G X (M.deleteNode ℓ))
    ∑ k : Fin n, motifCount G X (M.replaceLabel ℓ k) =
      ∑ ι' : Fin m ↪ V,
        if motifOccursAt G X (M.deleteNode ℓ) ι' then graphExtCount G M.a ℓ ι' else 0 := by
  classical
  simp_rw [motifCount_eq_sum]
  rw [Finset.sum_comm]
  trans ∑ ι : Fin (m + 1) ↪ V, if graphOccursAt G M.a ι ∧
      X ∘ (ℓ.succAboveEmb.trans ι) = (M.deleteNode ℓ).x then 1 else 0
  · refine Finset.sum_congr rfl fun ι _ ↦ ?_
    by_cases ha : graphOccursAt G M.a ι
    · by_cases hdel : X ∘ (ℓ.succAboveEmb.trans ι) = (M.deleteNode ℓ).x
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨ha, hdel⟩)),
          Finset.sum_eq_single (X (ι ℓ))]
        · refine ite_eq_left_iff.mpr fun hneg ↦ False.elim (hneg ⟨ha, funext fun q ↦ ?_⟩)
          by_cases hq : q = ℓ
          · subst hq; simp
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
            have h1 := congrFun hdel r
            rw [Motif.deleteNode_x] at h1
            simpa [Function.update_of_ne (ℓ.succAbove_ne r)] using h1
        · intro k _ hk
          refine ite_eq_right_iff.mpr fun h ↦ False.elim (hk ?_)
          have hq := congrFun h.2 ℓ
          simpa using hq.symm
        · simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hdel h.2))]
        refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hdel ?_)
        ext r
        have hq := congrFun h.2 (ℓ.succAbove r)
        simp only [Motif.replaceLabel_x, Function.update_of_ne (ℓ.succAbove_ne r)] at hq
        exact congrArg Fin.val hq
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha h.1))]
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (ha h.1)
  · have hfib :
        (∑ ι : Fin (m + 1) ↪ V,
            if graphOccursAt G M.a ι ∧ X ∘ (ℓ.succAboveEmb.trans ι) = (M.deleteNode ℓ).x
            then 1 else 0) =
          ∑ ι' : Fin m ↪ V, ∑ ι ∈ Finset.univ.filter (fun ι ↦ ι' = ℓ.succAboveEmb.trans ι),
            if graphOccursAt G M.a ι ∧ X ∘ (ℓ.succAboveEmb.trans ι) = (M.deleteNode ℓ).x
            then 1 else 0 := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (m + 1) ↪ V))
        (fun ι ↦ ℓ.succAboveEmb.trans ι)]
      refine Finset.sum_congr rfl fun ι' _ ↦
        Finset.sum_congr (by ext ι; simp [eq_comm]) fun _ _ ↦ rfl
    rw [hfib]
    refine Finset.sum_congr rfl fun ι' _ ↦ ?_
    by_cases hocc' : motifOccursAt G X (M.deleteNode ℓ) ι'
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hocc')), graphExtCount_def, Finset.card_filter,
        ← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ι
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨heq, ha, _⟩; exact ⟨ha, heq⟩
      · rintro ⟨ha, heq⟩
        exact ⟨heq, ha, heq ▸ hocc'.2⟩
    · simp only [hocc', ↓reduceIte]
      refine Finset.sum_eq_zero fun ι hι ↦ ?_
      have heq : ι' = ℓ.succAboveEmb.trans ι := (Finset.mem_filter.mp hι).2
      refine ite_eq_right_iff.mpr fun h ↦ False.elim (hocc' ⟨?_, heq ▸ h.2⟩)
      rw [graphOccursAt_iff]
      intro p q
      have h1 := ((graphOccursAt_iff G M.a ι).mp h.1) (ℓ.succAbove p) (ℓ.succAbove q)
      have h0p : ι' p = ι (ℓ.succAbove p) := DFunLike.congr_fun heq p
      have h0q : ι' q = ι (ℓ.succAbove q) := DFunLike.congr_fun heq q
      rw [h0p, h0q]
      exact h1

/-- Unlabeled extension fiber identity for `unlabeledCount G a`. -/
theorem unlabeledCount_eq_sum_extensions (G : SimpleGraph V) (a : SimpleGraph (Fin (m + 1)))
    (ℓ : Fin (m + 1)) :
    let _ := Classical.decPred (graphOccursAt G (a.comap ℓ.succAbove))
    unlabeledCount G a =
      ∑ ι' : Fin m ↪ V,
        if graphOccursAt G (a.comap ℓ.succAbove) ι' then graphExtCount G a ℓ ι' else 0 := by
  classical
  rw [unlabeledCount_eq_sum]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (m + 1) ↪ V))
    (fun ι ↦ ℓ.succAboveEmb.trans ι)]
  refine Finset.sum_congr rfl fun ι' _ ↦ ?_
  have hfilt :
      (Finset.univ.filter fun ι : Fin (m + 1) ↪ V ↦ ℓ.succAboveEmb.trans ι = ι') =
        (Finset.univ.filter fun ι : Fin (m + 1) ↪ V ↦ ι' = ℓ.succAboveEmb.trans ι) := by
    ext ι; simp [eq_comm]
  rw [hfilt]
  by_cases ha' : graphOccursAt G (a.comap ℓ.succAbove) ι'
  · simp only [ha', ↓reduceIte, graphExtCount_def, Finset.card_filter,
      ← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ι
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  · simp only [ha', ↓reduceIte]
    refine Finset.sum_eq_zero fun ι hι ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (ha' ?_)
    have heq : ι' = ℓ.succAboveEmb.trans ι := (Finset.mem_filter.mp hι).2
    rw [graphOccursAt_iff] at h ⊢
    intro p q
    have h1 := h (ℓ.succAbove p) (ℓ.succAbove q)
    have h0p : ι' p = ι (ℓ.succAbove p) := DFunLike.congr_fun heq p
    have h0q : ι' q = ι (ℓ.succAbove q) := DFunLike.congr_fun heq q
    rw [h0p, h0q]
    exact h1

/-- **Uniform-extension stub conservation law** (`\eqref{eq:cons2}` / `\eqref{eq:alginv2}`):
whenever every induced occurrence `ι'` of `(M.deleteNode ℓ).a` in `G` has the same number `r` of
induced extensions to `M.a` at position `ℓ`, `∑ k, [M_{ℓ ↦ k}] = r * [M_{ℓ ↦ ∅}]` and
`[M.a] = r * [(M.deleteNode ℓ).a]`. -/
theorem sum_motifCount_replaceLabel_of_uniform_extensions (G : SimpleGraph V) (X : V → Fin n)
    (M : Motif (m + 1) n) (ℓ : Fin (m + 1)) (r : ℕ)
    (hunif : ∀ ι' : Fin m ↪ V, graphOccursAt G (M.deleteNode ℓ).a ι' →
      graphExtCount G M.a ℓ ι' = r) :
    (∑ k : Fin n, motifCount G X (M.replaceLabel ℓ k) = r * motifCount G X (M.deleteNode ℓ)) ∧
      (unlabeledCount G M.a = r * unlabeledCount G (M.deleteNode ℓ).a) := by
  classical
  have hmain :
      ∑ k : Fin n, motifCount G X (M.replaceLabel ℓ k) = r * motifCount G X (M.deleteNode ℓ) := by
    rw [sum_motifCount_replaceLabel_eq_sum_extensions, motifCount_eq_sum]
    have hcongr :
        (∑ ι' : Fin m ↪ V,
            if motifOccursAt G X (M.deleteNode ℓ) ι' then graphExtCount G M.a ℓ ι' else 0) =
          ∑ ι' : Fin m ↪ V, if motifOccursAt G X (M.deleteNode ℓ) ι' then r else 0 := by
      refine Finset.sum_congr rfl fun ι' _ ↦ ?_
      split_ifs with h
      · exact hunif ι' h.1
      · rfl
    rw [hcongr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ι' _ ↦ ?_
    split_ifs <;> omega
  refine ⟨hmain, ?_⟩
  rw [unlabeledCount_eq_sum_extensions G M.a ℓ, unlabeledCount_eq_sum]
  have hcongr' :
      (∑ ι' : Fin m ↪ V,
          if graphOccursAt G (M.a.comap ℓ.succAbove) ι' then
            graphExtCount G M.a ℓ ι' else 0) =
        ∑ ι' : Fin m ↪ V, if graphOccursAt G (M.deleteNode ℓ).a ι' then r else 0 := by
    refine Finset.sum_congr rfl fun ι' _ ↦ ?_
    change (if graphOccursAt G (M.deleteNode ℓ).a ι' then graphExtCount G M.a ℓ ι' else 0) =
      if graphOccursAt G (M.deleteNode ℓ).a ι' then r else 0
    split_ifs with h
    · exact hunif ι' h
    · rfl
  rw [hcongr', Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι' _ ↦ ?_
  split_ifs <;> omega

/-- Normalized form of uniform-extension stub conservation (`\eqref{eq:cons2}` /
`\eqref{eq:alginv2}`): when `[M.a] > 0`, `∑ k, [[M_{ℓ ↦ k}]] = [[M_{ℓ ↦ ∅}]]`. -/
theorem sum_normMotifCount_replaceLabel_of_uniform_extensions (G : SimpleGraph V) (X : V → Fin n)
    (M : Motif (m + 1) n) (ℓ : Fin (m + 1)) (r : ℕ)
    (hunif : ∀ ι' : Fin m ↪ V, graphOccursAt G (M.deleteNode ℓ).a ι' →
      graphExtCount G M.a ℓ ι' = r)
    (ha : 0 < unlabeledCount G M.a) :
    ∑ k : Fin n, normMotifCount G X (M.replaceLabel ℓ k) = normMotifCount G X (M.deleteNode ℓ) := by
  have ⟨hnum, hden⟩ := sum_motifCount_replaceLabel_of_uniform_extensions G X M ℓ r hunif
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, zero_mul] at hden
    omega
  simp_rw [normMotifCount_def, Motif.replaceLabel_a, ← Finset.sum_div]
  have hnum_r : (∑ k : Fin n, (motifCount G X (M.replaceLabel ℓ k) : ℝ)) =
      (r : ℝ) * (motifCount G X (M.deleteNode ℓ) : ℝ) := by exact_mod_cast hnum
  have hden_r : (unlabeledCount G M.a : ℝ) =
      (r : ℝ) * (unlabeledCount G (M.deleteNode ℓ).a : ℝ) := by exact_mod_cast hden
  rw [hnum_r, hden_r]
  have hr_ne : (r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr_pos).ne'
  exact mul_div_mul_left _ _ hr_ne

/-- **2-motif stub conservation on `κ`-regular graphs** (`\eqref{eq:siscons2}`,
`\eqref{eq:siscons3}`): for the complete edge graph `⊤ : SimpleGraph (Fin 2)` and any `κ`-regular
graph `G`, deleting either endpoint `ℓ : Fin 2` yields `r = κ` extensions per vertex, so
`∑ k, [M_{ℓ ↦ k}] = κ * [M_{ℓ ↦ ∅}]` and `[K₂] = κ * N`. -/
theorem sum_motifCount_edge_stub_regular (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : V → Fin n) (κ : ℕ)
    (hreg : G.IsRegularOfDegree κ) (M : Motif 2 n) (hMa : M.a = ⊤) (ℓ : Fin 2) :
    (∑ k : Fin n, motifCount G X (M.replaceLabel ℓ k) = κ * motifCount G X (M.deleteNode ℓ)) ∧
      (unlabeledCount G M.a = κ * unlabeledCount G (M.deleteNode ℓ).a) := by
  classical
  refine sum_motifCount_replaceLabel_of_uniform_extensions G X M ℓ κ fun ι' _ ↦ ?_
  rw [graphExtCount_def]
  have hbij : (Finset.univ.filter fun ι : Fin 2 ↪ V ↦
      graphOccursAt G M.a ι ∧ ι' = ℓ.succAboveEmb.trans ι).card =
      (G.neighborFinset (ι' 0)).card := by
    refine Finset.card_bij (fun ι _ ↦ ι ℓ) ?_ ?_ ?_
    · intro ι hι
      rcases Finset.mem_filter.mp hι with ⟨-, ha, heq⟩
      rw [G.mem_neighborFinset]
      have h0 : ℓ.succAbove 0 ≠ ℓ := ℓ.succAbove_ne 0
      have hadj : M.a.Adj (ℓ.succAbove 0) ℓ := by rw [hMa]; exact h0
      have hres := ((graphOccursAt_iff G M.a ι).mp ha (ℓ.succAbove 0) ℓ).mpr hadj
      have hι0 : ι (ℓ.succAbove 0) = ι' 0 := (DFunLike.congr_fun heq 0).symm
      rwa [hι0] at hres
    · intro ι₁ h₁ ι₂ h₂ heq
      have h₁' := (Finset.mem_filter.mp h₁).2.2
      have h₂' := (Finset.mem_filter.mp h₂).2.2
      ext q
      by_cases hq : q = ℓ
      · subst hq; exact heq
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
        have hr : r = 0 := Subsingleton.elim r 0
        subst hr
        exact (DFunLike.congr_fun h₁' 0).symm.trans (DFunLike.congr_fun h₂' 0)
    · intro w hw
      rw [G.mem_neighborFinset] at hw
      let f : Fin 2 → V := fun q ↦ if q = ℓ then w else ι' 0
      have hf_inj : Function.Injective f := by
        intro p q hpq
        fin_cases ℓ <;> fin_cases p <;> fin_cases q <;> simp only [f, Fin.isValue, ↓reduceIte,
          Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero] at hpq ⊢
        · exact absurd hpq hw.ne'
        · exact absurd hpq hw.ne
        · exact absurd hpq hw.ne
        · exact absurd hpq hw.ne'
      refine ⟨⟨f, hf_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [graphOccursAt_iff, hMa]
        intro p q
        fin_cases ℓ <;> fin_cases p <;> fin_cases q <;>
          simp [f, hw, hw.symm]
      · ext r
        have hr : r = 0 := Subsingleton.elim r 0
        subst hr
        simp [f, (ℓ.succAbove_ne 0)]
      · simp [f]
  rw [hbij, SimpleGraph.card_neighborFinset_eq_degree, hreg (ι' 0)]

/-- **3-chain stub conservation on `κ`-regular triangle-free graphs**: for the path graph
`pathGraph 3` and any `κ`-regular triangle-free graph `G`, deleting leaf `ℓ = 2` (or `ℓ = 0`)
yields `κ - 1` induced 3-chain extensions per ordered edge. -/
theorem sum_motifCount_path3_stub_regular_triangleFree (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : V → Fin n) (κ : ℕ)
    (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3)
    (M : Motif 3 n) (hMa : M.a = SimpleGraph.pathGraph 3) :
    (∑ k : Fin n, motifCount G X (M.replaceLabel 2 k) =
        (κ - 1) * motifCount G X (M.deleteNode 2)) ∧
      (unlabeledCount G M.a = (κ - 1) * unlabeledCount G (M.deleteNode 2).a) := by
  classical
  refine sum_motifCount_replaceLabel_of_uniform_extensions G X M 2 (κ - 1) fun ι' hι' ↦ ?_
  rw [graphExtCount_def]
  have hs0 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have hs1 : (2 : Fin 3).succAbove 1 = 1 := by decide
  have hadj01 : G.Adj (ι' 0) (ι' 1) := by
    have hcom := ((graphOccursAt_iff G (M.deleteNode 2).a ι').mp hι') 0 1
    refine hcom.mpr ?_
    rw [Motif.deleteNode_a]
    simp [hMa, hs0, hs1, SimpleGraph.pathGraph_adj]
  have hmem0 : ι' 0 ∈ G.neighborFinset (ι' 1) := (G.mem_neighborFinset _ _).mpr hadj01.symm
  have hbij : (Finset.univ.filter fun ι : Fin 3 ↪ V ↦
      graphOccursAt G M.a ι ∧ ι' = (2 : Fin 3).succAboveEmb.trans ι).card =
      ((G.neighborFinset (ι' 1)).erase (ι' 0)).card := by
    refine Finset.card_bij (fun ι _ ↦ ι 2) ?_ ?_ ?_
    · intro ι hι
      rcases Finset.mem_filter.mp hι with ⟨-, ha, heq⟩
      have hadj12 : G.Adj (ι' 1) (ι 2) := by
        have h12 : M.a.Adj 1 2 := by rw [hMa, SimpleGraph.pathGraph_adj]; decide
        have hres := ((graphOccursAt_iff G M.a ι).mp ha 1 2).mpr h12
        have h1 : ι 1 = ι' 1 := (DFunLike.congr_fun heq 1).symm
        rwa [h1] at hres
      have hne02 : ι 2 ≠ ι' 0 := by
        have h0 : ι 0 = ι' 0 := (DFunLike.congr_fun heq 0).symm
        rw [← h0]
        exact fun h ↦ by have := ι.injective h; omega
      exact Finset.mem_erase.mpr ⟨hne02, (G.mem_neighborFinset _ _).mpr hadj12⟩
    · intro ι₁ h₁ ι₂ h₂ heq
      have h₁' := (Finset.mem_filter.mp h₁).2.2
      have h₂' := (Finset.mem_filter.mp h₂).2.2
      ext q
      fin_cases q
      · exact (DFunLike.congr_fun h₁' 0).symm.trans (DFunLike.congr_fun h₂' 0)
      · exact (DFunLike.congr_fun h₁' 1).symm.trans (DFunLike.congr_fun h₂' 1)
      · exact heq
    · intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hw_ne0, hw_nbr⟩
      rw [G.mem_neighborFinset] at hw_nbr
      have hnot02 : ¬ G.Adj (ι' 0) w := by
        intro h0w
        have htri : G.IsNClique 3 ({ι' 0, ι' 1, w} : Finset V) := by
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact (hxy rfl).elim
            · exact hadj01
            · exact h0w
            · exact hadj01.symm
            · exact (hxy rfl).elim
            · exact hw_nbr
            · exact h0w.symm
            · exact hw_nbr.symm
            · exact (hxy rfl).elim
          · have h01 : ι' 0 ≠ ι' 1 := hadj01.ne
            have h1w : ι' 1 ≠ w := hw_nbr.ne
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [h1w]
            · simp [h01, hw_ne0.symm]
        exact htf _ htri
      let f : Fin 3 → V := fun | 0 => ι' 0 | 1 => ι' 1 | 2 => w
      have hf_inj : Function.Injective f := by
        intro p q hpq
        fin_cases p <;> fin_cases q <;> simp only [f, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Fin.reduceEq] at hpq ⊢
        · exact absurd hpq hadj01.ne
        · exact absurd hpq hw_ne0.symm
        · exact absurd hpq hadj01.ne'
        · exact absurd hpq hw_nbr.ne
        · exact absurd hpq hw_ne0
        · exact absurd hpq hw_nbr.ne'
      have h20 : ¬ G.Adj w (ι' 0) := fun h ↦ hnot02 h.symm
      refine ⟨⟨f, hf_inj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · rw [graphOccursAt_iff, hMa]
        intro p q
        fin_cases p <;> fin_cases q <;>
          simp [f, SimpleGraph.pathGraph_adj, hadj01, hadj01.symm, hw_nbr,
            hw_nbr.symm, hnot02, h20]
      · ext r; fin_cases r <;> rfl
      · rfl
  rw [hbij, Finset.card_erase_of_mem hmem0, SimpleGraph.card_neighborFinset_eq_degree, hreg (ι' 1)]

/-- **Spatial-homogeneity stub conservation law** (`\eqref{eq:cons2}` under
`\eqref{eq:spatialhom}`): if every occurrence `ι` of `M.a` and every occurrence `ι'` of
`(M.deleteNode ℓ).a` have identical expected indicator probabilities (equal to the normalized
expected counts), and `[M.a] > 0`, then `∑ k, ⟨[[M_{ℓ ↦ k}]]⟩ = ⟨[[M_{ℓ ↦ ∅}]]⟩` unconditionally
for **any** motif `M` and position `ℓ`. -/
theorem sum_normMotifCount_replaceLabel_of_spatialHom [DecidableEq V] (G : SimpleGraph V)
    (P : (V → Fin n) → ℝ) (M : Motif (m + 1) n) (ℓ : Fin (m + 1))
    (hMa_pos : 0 < unlabeledCount G M.a)
    (h_hom_M : ∀ (k : Fin n) (ι : Fin (m + 1) ↪ V), graphOccursAt G M.a ι →
      (∑ X : V → Fin n,
          (if ∀ q : Fin (m + 1), X (ι q) = (M.replaceLabel ℓ k).x q then P X else 0)) =
        ∑ X : V → Fin n, P X * normMotifCount G X (M.replaceLabel ℓ k))
    (h_hom_del : ∀ ι' : Fin m ↪ V, graphOccursAt G (M.deleteNode ℓ).a ι' →
      (∑ X : V → Fin n,
          (if ∀ q : Fin m, X (ι' q) = (M.deleteNode ℓ).x q then P X else 0)) =
        ∑ X : V → Fin n, P X * normMotifCount G X (M.deleteNode ℓ)) :
    ∑ k : Fin n, (∑ X : V → Fin n, P X * normMotifCount G X (M.replaceLabel ℓ k)) =
      ∑ X : V → Fin n, P X * normMotifCount G X (M.deleteNode ℓ) := by
  classical
  have hex : ∃ ι₀ : Fin (m + 1) ↪ V, graphOccursAt G M.a ι₀ := by
    rw [unlabeledCount_def, Finset.card_pos] at hMa_pos
    obtain ⟨ι₀, hι₀⟩ := hMa_pos
    exact ⟨ι₀, (Finset.mem_filter.mp hι₀).2⟩
  obtain ⟨ι₀, hι₀⟩ := hex
  let ι₀' : Fin m ↪ V := ℓ.succAboveEmb.trans ι₀
  have hι₀' : graphOccursAt G (M.deleteNode ℓ).a ι₀' := by
    rw [graphOccursAt_iff] at hι₀ ⊢
    intro p q
    exact hι₀ (ℓ.succAbove p) (ℓ.succAbove q)
  calc ∑ k : Fin n, (∑ X : V → Fin n, P X * normMotifCount G X (M.replaceLabel ℓ k))
      = ∑ k : Fin n, ∑ X : V → Fin n,
          (if ∀ q : Fin (m + 1), X (ι₀ q) = (M.replaceLabel ℓ k).x q then P X else 0) :=
        Finset.sum_congr rfl fun k _ ↦ (h_hom_M k ι₀ hι₀).symm
    _ = ∑ X : V → Fin n, ∑ k : Fin n,
          (if ∀ q : Fin (m + 1), X (ι₀ q) = (M.replaceLabel ℓ k).x q then P X else 0) :=
        Finset.sum_comm
    _ = ∑ X : V → Fin n,
          (if ∀ q : Fin m, X (ι₀' q) = (M.deleteNode ℓ).x q then P X else 0) := by
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        by_cases hdel : ∀ q : Fin m, X (ι₀' q) = (M.deleteNode ℓ).x q
        · have hocc : ∀ q : Fin (m + 1), X (ι₀ q) = (M.replaceLabel ℓ (X (ι₀ ℓ))).x q := by
            intro q
            by_cases hq : q = ℓ
            · subst hq; simp
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hq
              have h1 := hdel r
              rw [Motif.deleteNode_x] at h1
              simpa [ι₀', Function.update_of_ne (ℓ.succAbove_ne r)] using h1
          rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdel)), Finset.sum_eq_single (X (ι₀ ℓ))]
          · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hocc)
          · intro k _ hk
            refine ite_eq_right_iff.mpr fun h ↦ False.elim (hk ?_)
            have hℓ := (h ℓ).symm
            rw [Motif.replaceLabel_x] at hℓ
            simpa using hℓ
          · simp
        · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hdel h))]
          refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
          exact False.elim (hdel fun r ↦ by
            have hq := h (ℓ.succAbove r)
            rw [Motif.deleteNode_x]
            simpa [ι₀', Function.update_of_ne (ℓ.succAbove_ne r)] using hq)
    _ = ∑ X : V → Fin n, P X * normMotifCount G X (M.deleteNode ℓ) := h_hom_del ι₀' hι₀'

end ConservationLaws

section TripleCountIdentities

variable {V : Type*} [Fintype V]

/-- **Node unlabeled count (`\eqref{eq:munl123}`)**: `[K₁] = N`. -/
theorem unlabeledCount_complete_one (G : SimpleGraph V) :
    unlabeledCount G (⊤ : SimpleGraph (Fin 1)) = Fintype.card V := by
  classical
  rw [unlabeledCount_eq_sum]
  have h1 : ∀ ι : Fin 1 ↪ V, graphOccursAt G (⊤ : SimpleGraph (Fin 1)) ι := by
    intro ι; rw [graphOccursAt_iff]; intro p q
    have : p = q := Subsingleton.elim p q
    subst this; simp
  simp only [h1, ite_true, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_one]

/-- Total ordered link count `[K₂]` equals `∑ v, G.degree v` (`\eqref{eq:munl123}`). -/
theorem unlabeledCount_complete_two_eq_sum_degree (G : SimpleGraph V) [DecidableRel G.Adj] :
    unlabeledCount G (⊤ : SimpleGraph (Fin 2)) = ∑ v : V, G.degree v := by
  classical
  rw [unlabeledCount_def]
  have hcard : (Finset.univ.filter (graphOccursAt G (⊤ : SimpleGraph (Fin 2)))).card =
      ∑ v : V, (G.neighborFinset v).card := by
    trans (Finset.univ.sigma fun v : V ↦ G.neighborFinset v).card
    · refine Finset.card_bij (fun ι _ ↦ ⟨ι 0, ι 1⟩) ?_ ?_ ?_
      · intro ι hι
        rw [Finset.mem_filter, graphOccursAt_iff] at hι
        have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset _ _).mpr
          ((hι.2 0 1).mpr h01)⟩
      · intro ι₁ _ ι₂ _ heq
        have h0 : ι₁ 0 = ι₂ 0 := congrArg Sigma.fst heq
        have h1 : ι₁ 1 = ι₂ 1 := by
          simpa using congrArg Sigma.snd heq
        ext q; fin_cases q <;> assumption
      · rintro ⟨u, w⟩ hmem
        have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_sigma.mp hmem).2
        let f : Fin 2 → V := fun | 0 => u | 1 => w
        have hf : Function.Injective f := fun p q hpq ↦ by
          fin_cases p <;> fin_cases q <;>
            simp only [f, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] at hpq ⊢
          · exact absurd hpq hadj.ne
          · exact absurd hpq hadj.ne'
        refine ⟨⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [graphOccursAt_iff]
        intro p q
        fin_cases p <;> fin_cases q <;> simp [f, hadj, hadj.symm]
    · rw [Finset.card_sigma]
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using hcard

/-- **Triple-count identity (`\eqref{eq:triples}`)**: `[P₃] + [K₃] = ∑ i, κ_i (κ_i - 1)`. -/
theorem path3_add_triangle_eq_sum_degree_mul_pred (G : SimpleGraph V) [DecidableRel G.Adj] :
    unlabeledCount G (SimpleGraph.pathGraph 3) + unlabeledCount G (⊤ : SimpleGraph (Fin 3)) =
      ∑ v : V, G.degree v * (G.degree v - 1) := by
  classical
  let triples : Finset (Fin 3 ↪ V) := Finset.univ.filter fun ι : Fin 3 ↪ V ↦
    G.Adj (ι 0) (ι 1) ∧ G.Adj (ι 1) (ι 2)
  have hpart :
      unlabeledCount G (SimpleGraph.pathGraph 3) + unlabeledCount G (⊤ : SimpleGraph (Fin 3)) =
        triples.card := by
    rw [unlabeledCount_def, unlabeledCount_def]
    have hdisj : Disjoint
        (Finset.univ.filter (graphOccursAt G (SimpleGraph.pathGraph 3)))
        (Finset.univ.filter (graphOccursAt G (⊤ : SimpleGraph (Fin 3)))) := by
      rw [Finset.disjoint_left]
      intro ι h1 h2
      rw [Finset.mem_filter, graphOccursAt_iff] at h1 h2
      have h02_p : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by
        rw [SimpleGraph.pathGraph_adj]; decide
      have h02_t : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
      exact h02_p ((h1.2 0 2).mp ((h2.2 0 2).mpr h02_t))
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext ι
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, graphOccursAt_iff,
      triples]
    constructor
    · rintro (h | h)
      · exact ⟨(h 0 1).mpr (by rw [SimpleGraph.pathGraph_adj]; decide),
          (h 1 2).mpr (by rw [SimpleGraph.pathGraph_adj]; decide)⟩
      · exact ⟨(h 0 1).mpr (by decide), (h 1 2).mpr (by decide)⟩
    · rintro ⟨h01, h12⟩
      by_cases h02 : G.Adj (ι 0) (ι 2)
      · right; intro p q
        have h20 : G.Adj (ι 2) (ι 0) := h02.symm
        fin_cases p <;> fin_cases q <;>
          simp [h01, h01.symm, h12, h12.symm, h02, h20]
      · left; intro p q
        have h20 : ¬ G.Adj (ι 2) (ι 0) := fun h ↦ h02 h.symm
        fin_cases p <;> fin_cases q <;>
          simp [SimpleGraph.pathGraph_adj, h01, h01.symm, h12, h12.symm, h02, h20]
  rw [hpart]
  let pairsAt : V → Finset (V × V) := fun v ↦
    (G.neighborFinset v).offDiag
  have hsigma : triples.card = (Finset.univ.sigma pairsAt).card := by
    refine Finset.card_bij (fun ι _ ↦ ⟨ι 1, (ι 0, ι 2)⟩) ?_ ?_ ?_
    · intro ι hι
      rcases (Finset.mem_filter.mp hι).2 with ⟨h01, h12⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_offDiag.mpr ⟨?_, ?_, ?_⟩⟩
      · exact (G.mem_neighborFinset _ _).mpr h01.symm
      · exact (G.mem_neighborFinset _ _).mpr h12
      · exact fun h ↦ by have := ι.injective h; omega
    · intro ι₁ _ ι₂ _ heq
      have hv : ι₁ 1 = ι₂ 1 := congrArg Sigma.fst heq
      have hp : (ι₁ 0, ι₁ 2) = (ι₂ 0, ι₂ 2) := by
        simpa using congrArg Sigma.snd heq
      ext q; fin_cases q
      · exact congrArg Prod.fst hp
      · exact hv
      · exact congrArg Prod.snd hp
    · rintro ⟨v, ⟨u, w⟩⟩ hmem
      rcases Finset.mem_offDiag.mp (Finset.mem_sigma.mp hmem).2 with ⟨hu, hw, huw⟩
      have huv : G.Adj u v := ((G.mem_neighborFinset _ _).mp hu).symm
      have hvw : G.Adj v w := (G.mem_neighborFinset _ _).mp hw
      let f : Fin 3 → V := fun | 0 => u | 1 => v | 2 => w
      have hf : Function.Injective f := by
        intro p q hpq
        fin_cases p <;> fin_cases q <;>
          simp only [f, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            Fin.reduceEq] at hpq ⊢
        · exact absurd hpq huv.ne
        · exact absurd hpq huw
        · exact absurd hpq huv.ne'
        · exact absurd hpq hvw.ne
        · exact absurd hpq huw.symm
        · exact absurd hpq hvw.ne'
      refine ⟨⟨f, hf⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hvw⟩, rfl⟩
  rw [hsigma, Finset.card_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree, Nat.mul_sub_left_distrib,
    mul_one]

/-- **Regular triangle-free 3-chain count (`\eqref{eq:motUNL3hom}`)**: if `G` is `κ`-regular and
triangle-free, then `[P₃] = κ (κ - 1) N`. -/
theorem path3_eq_regular_triangleFree (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℕ)
    (hreg : G.IsRegularOfDegree κ) (htf : G.CliqueFree 3) :
    unlabeledCount G (SimpleGraph.pathGraph 3) = κ * (κ - 1) * Fintype.card V := by
  classical
  have htri : unlabeledCount G (⊤ : SimpleGraph (Fin 3)) = 0 := by
    rw [unlabeledCount_eq_sum]
    refine Finset.sum_eq_zero fun ι _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim <| ?_
    have hcl : G.IsNClique 3 (Finset.univ.map ι) := by
      refine ⟨?_, by simp⟩
      intro x hx y hy hxy
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨p, -, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨q, -, rfl⟩
      exact ((graphOccursAt_iff G (⊤ : SimpleGraph (Fin 3)) ι).mp h p q).mpr
        (fun h' ↦ hxy (congrArg ι h'))
    exact htf _ hcl
  have hsum := path3_add_triangle_eq_sum_degree_mul_pred G
  rw [htri, add_zero] at hsum
  rw [hsum]
  simp_rw [hreg _, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

end TripleCountIdentities

end Papers.arxiv_2111_07643
