module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruiling Zheng and Xian'an Jin,
   "Arithmetic-Geometric Spectral Radius of Trees and Unicyclic Graphs", arXiv:2105.03884 (v1),
   https://arxiv.org/abs/2105.03884. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03884.Defs

import PaperLib.Combinatorics.SimpleGraph.PendantPruning
import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
import PaperLib.Combinatorics.SpectralGraph.Hofmeister
import PaperLib.Combinatorics.WeightedSpectrum.Graphs
import Papers.arxiv_2105_03884.Lemmas

/-!
# Arithmetic-Geometric Spectral Radius of Unicyclic Graphs

This module formalizes Section 4 and Appendix 1 (Theorem 4.1) of Ruiling Zheng and Xian'an Jin,
*Arithmetic-Geometric Spectral Radius of Trees and Unicyclic Graphs* (`arXiv:2105.03884v1`).

For any unicyclic graph $G$ of order $n \ge 3$, we establish:
1. **Sharp lower bound**: $2 = \rho_{ag}(C_n) \le \rho_{ag}(G)$, with equality if and only if
   $G \cong C_n$.
2. **Sharp upper bound**: $\rho_{ag}(G) \le \rho_{ag}(S_n + e)$, with equality if and only if
   $G \cong S_n + e$ (`SimpleGraph.starPlusEdgeGraph n`).
3. **Strict star-comparison bound for $n \ge 7$**:
   $\rho_{ag}(S_n + e) < \frac{n}{2} = \rho_{ag}(S_n)$ for all $n \ge 7$, together with a
   concrete non-cycle, non-$S_n + e$ unicyclic witness on `Fin 7` demonstrating strict interior
   inhabitation $2 < \rho_{ag}(G) < \rho_{ag}(S_7 + e) < 7 / 2$.

## Main declarations

- **Lower bound (`Papers.arxiv_2105_03884`)**:
  `two_le_agSpectralRadius_of_isUnicyclic`,
  `agSpectralRadius_cycleGraph_le_of_isUnicyclic`,
  `agSpectralRadius_eq_two_iff_iso_cycleGraph_of_isUnicyclic`.
- **Upper bound & $n / 2$ bound**:
  `agSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic`,
  `agSpectralRadius_eq_starPlusEdgeGraph_iff_iso_of_isUnicyclic`,
  `agSpectralRadius_starPlusEdgeGraph_lt_half_of_seven_le`,
  `agSpectralRadius_bounds_of_isUnicyclic`.
- **Intended-domain non-vacuity witness**:
  `exists_isUnicyclic_strict_agSpectralRadius_bounds_fin_seven`.

## Source correspondence

Corresponds to Section 4 and Appendix 1 of
`Arithmetic-Geometric_Spectral_Radius_of_Trees_and_Unicyclic_Graphs.tex` (lines 611–824 and
840–1361) of `arXiv:2105.03884v1`:
- Theorem 4.1: `two_le_agSpectralRadius_of_isUnicyclic`,
  `agSpectralRadius_eq_two_iff_iso_cycleGraph_of_isUnicyclic`,
  `agSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic`,
  `agSpectralRadius_eq_starPlusEdgeGraph_iff_iso_of_isUnicyclic`,
  `agSpectralRadius_starPlusEdgeGraph_lt_half_of_seven_le`,
  `agSpectralRadius_bounds_of_isUnicyclic`.

## Formalization Notes

None in Section 4 (note only a minor typographical `T` for `G` in the prose equality clauses of
Abstract line 94, Section 1 line 195, and Theorem 4.1 line 620).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2105_03884

open SimpleGraph Matrix

section LowerBound

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every unicyclic graph `G` satisfies `2 ≤ agSpectralRadius G`. -/
theorem two_le_agSpectralRadius_of_isUnicyclic (hG : G.IsUnicyclic) :
    2 ≤ agSpectralRadius G :=
  (two_le_adjSpectralRadius_of_isUnicyclic hG).trans (adjSpectralRadius_le_agSpectralRadius G)

/-- Every unicyclic graph `G` of order `n` satisfies
`agSpectralRadius (cycleGraph n) ≤ agSpectralRadius G`. -/
theorem agSpectralRadius_cycleGraph_le_of_isUnicyclic (hG : G.IsUnicyclic) :
    agSpectralRadius (cycleGraph (Fintype.card V)) ≤ agSpectralRadius G := by
  have hn3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  rw [agSpectralRadius_cycleGraph hn3]
  exact two_le_agSpectralRadius_of_isUnicyclic hG

/-- For a unicyclic graph `G` of order `n`, `agSpectralRadius G = 2` holds if and only if `G` is
isomorphic to `cycleGraph n`. -/
theorem agSpectralRadius_eq_two_iff_iso_cycleGraph_of_isUnicyclic (hG : G.IsUnicyclic) :
    agSpectralRadius G = 2 ↔ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have hn3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  refine ⟨fun heq ↦ ?_,
    fun ⟨e⟩ ↦ (iso_agSpectralRadius_eq e).trans (agSpectralRadius_cycleGraph hn3)⟩
  have hadj_ge : 2 ≤ G.adjSpectralRadius := two_le_adjSpectralRadius_of_isUnicyclic hG
  have hadj_le : G.adjSpectralRadius ≤ agSpectralRadius G :=
    adjSpectralRadius_le_agSpectralRadius G
  have hadj_eq : G.adjSpectralRadius = 2 := by linarith
  exact (adjSpectralRadius_eq_two_iff_iso_cycleGraph_of_isUnicyclic hG).mp hadj_eq

end LowerBound

section UpperBoundAndStarComparison

/-- The cubic secular polynomial
$t_1(\rho, n) = \rho^3 - \rho^2 - \frac{n^3 - 2n^2 + 2n + 1}{4(n - 1)} \rho
+ \frac{(n - 3)n^2}{4(n - 1)}$
governing the arithmetic-geometric spectral radius of $S_n + e$ (`starPlusEdgeGraph n`). -/
private noncomputable def starPlusEdgeCubic (n : ℕ) (ρ : ℝ) : ℝ :=
  ρ ^ 3 - ρ ^ 2 -
    (((n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / (4 * ((n : ℝ) - 1))) * ρ +
    (((n : ℝ) - 3) * (n : ℝ) ^ 2) / (4 * ((n : ℝ) - 1))

/-- Parameterized positive test vector on `starPlusEdgeGraph n` for `1 < ρ`:
`1` at the center `0`, `agWeight (n - 1) 2 / (ρ - 1)` at the triangle vertices `1, 2`, and
`agWeight (n - 1) 1 / ρ` at all pendant leaves `k ≥ 3`. -/
private noncomputable def starPlusEdgeTestVec (n : ℕ) (ρ : ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then 1
  else if i.val = 1 ∨ i.val = 2 then agWeight ((n : ℝ) - 1) 2 / (ρ - 1)
  else agWeight ((n : ℝ) - 1) 1 / ρ

private lemma starPlusEdgeTestVec_pos {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ} (hρ : 1 < ρ) (i : Fin n) :
    0 < starPlusEdgeTestVec n ρ i := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  dsimp only [starPlusEdgeTestVec]
  split_ifs
  · exact zero_lt_one
  · exact div_pos (agWeight_pos hn1 (by norm_num)) (by linarith)
  · exact div_pos (agWeight_pos hn1 (by norm_num)) (by linarith)

/-- Exact action of `agMatrix (starPlusEdgeGraph n)` on `starPlusEdgeTestVec n ρ`: it equals
`ρ • starPlusEdgeTestVec n ρ` on every non-center vertex `i.val ≠ 0`, and differs from `ρ` at
vertex `0` by `-starPlusEdgeCubic n ρ / (ρ * (ρ - 1))`. -/
private lemma agMatrix_starPlusEdgeGraph_mulVec_testVec {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ}
    (hρ : 1 < ρ) :
    (∀ i : Fin n, i.val ≠ 0 →
      (agMatrix (starPlusEdgeGraph n) *ᵥ starPlusEdgeTestVec n ρ) i =
        ρ * starPlusEdgeTestVec n ρ i) ∧
    (agMatrix (starPlusEdgeGraph n) *ᵥ starPlusEdgeTestVec n ρ) ⟨0, by omega⟩ -
      ρ * starPlusEdgeTestVec n ρ ⟨0, by omega⟩ =
        -starPlusEdgeCubic n ρ / (ρ * (ρ - 1)) := by
  have hn3 : 3 ≤ n := by omega
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have hdeg0 : ((starPlusEdgeGraph n).degree v0 : ℝ) = (n : ℝ) - 1 := by
    rw [degree_starPlusEdgeGraph_zero (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hdeg1 : ((starPlusEdgeGraph n).degree v1 : ℝ) = 2 := by
    rw [degree_starPlusEdgeGraph_one hn3]; norm_num
  have hdeg2 : ((starPlusEdgeGraph n).degree v2 : ℝ) = 2 := by
    rw [degree_starPlusEdgeGraph_two hn3]; norm_num
  have hdeg_leaf : ∀ k : Fin n, 3 ≤ k.val → ((starPlusEdgeGraph n).degree k : ℝ) = 1 :=
    fun k hk ↦ by rw [degree_starPlusEdgeGraph_of_three_le hk]; norm_num
  have hρ_pos : 0 < ρ := by linarith
  have hρ1_pos : 0 < ρ - 1 := by linarith
  refine ⟨fun i hi0 ↦ ?_, ?_⟩
  · by_cases hi12 : i.val = 1 ∨ i.val = 2
    · rcases hi12 with hi1 | hi2
      · have hi_eq : i = v1 := Fin.ext hi1
        subst hi_eq
        have hnbr : ∀ j : Fin n,
            agMatrix (starPlusEdgeGraph n) v1 j * starPlusEdgeTestVec n ρ j =
              if j = v0 then agWeight 2 ((n : ℝ) - 1)
              else if j = v2 then agWeight ((n : ℝ) - 1) 2 / (ρ - 1)
              else 0 := fun j ↦ by
          by_cases hj0 : j = v0
          · subst hj0
            have hadj : (starPlusEdgeGraph n).Adj v1 v0 := by simp [v1, v0, Fin.ext_iff]
            rw [agMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hadj h, hdeg1, hdeg0]
            simp [starPlusEdgeTestVec, v0]
          · by_cases hj2 : j = v2
            · subst hj2
              have hadj : (starPlusEdgeGraph n).Adj v1 v2 := by simp [v1, v2, Fin.ext_iff]
              have hag22 : agWeight (2 : ℝ) 2 = 1 := agWeight_self (by norm_num)
              rw [agMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hadj h, hdeg1, hdeg2,
                hag22, one_mul]
              simp [hj0, starPlusEdgeTestVec, v2]
            · have hnadj : ¬ (starPlusEdgeGraph n).Adj v1 j := by
                simp only [starPlusEdgeGraph_adj, v1]
                intro ⟨_, hor⟩
                rcases hor with h | h | ⟨_, h⟩ | ⟨h, _⟩
                · omega
                · exact hj0 (Fin.ext h)
                · exact hj2 (Fin.ext h)
                · omega
              rw [agMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnadj, zero_mul]
              simp [hj0, hj2]
        rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun j _ ↦ hnbr j]
        have h02 : v0 ≠ v2 := by simp [v0, v2, Fin.ext_iff]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ v2⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase v0).erase v2,
            (if x = v0 then agWeight 2 ((n : ℝ) - 1)
             else if x = v2 then agWeight ((n : ℝ) - 1) 2 / (ρ - 1) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx2 : x ≠ v2 := (Finset.mem_erase.mp hx).1
            have hx0 : x ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [hx0, hx2]
        rw [hrest, add_zero]
        simp only [↓reduceIte, h02.symm, starPlusEdgeTestVec, v1]
        norm_num
        rw [agWeight_comm 2 ((n : ℝ) - 1)]
        field_simp [hρ1_pos.ne']
        ring
      · have hi_eq : i = v2 := Fin.ext hi2
        subst hi_eq
        have hnbr : ∀ j : Fin n,
            agMatrix (starPlusEdgeGraph n) v2 j * starPlusEdgeTestVec n ρ j =
              if j = v0 then agWeight 2 ((n : ℝ) - 1)
              else if j = v1 then agWeight ((n : ℝ) - 1) 2 / (ρ - 1)
              else 0 := fun j ↦ by
          by_cases hj0 : j = v0
          · subst hj0
            have hadj : (starPlusEdgeGraph n).Adj v2 v0 := by simp [v2, v0, Fin.ext_iff]
            rw [agMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hadj h, hdeg2, hdeg0]
            simp [starPlusEdgeTestVec, v0]
          · by_cases hj1 : j = v1
            · subst hj1
              have hadj : (starPlusEdgeGraph n).Adj v2 v1 := by simp [v2, v1, Fin.ext_iff]
              have hag22 : agWeight (2 : ℝ) 2 = 1 := agWeight_self (by norm_num)
              rw [agMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hadj h, hdeg2, hdeg1,
                hag22, one_mul]
              simp [hj0, starPlusEdgeTestVec, v1]
            · have hnadj : ¬ (starPlusEdgeGraph n).Adj v2 j := by
                simp only [starPlusEdgeGraph_adj, v2]
                intro ⟨_, hor⟩
                rcases hor with h | h | ⟨h, _⟩ | ⟨_, h⟩
                · omega
                · exact hj0 (Fin.ext h)
                · omega
                · exact hj1 (Fin.ext h)
              rw [agMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnadj, zero_mul]
              simp [hj0, hj1]
        rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun j _ ↦ hnbr j]
        have h01 : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ v1⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase v0).erase v1,
            (if x = v0 then agWeight 2 ((n : ℝ) - 1)
             else if x = v1 then agWeight ((n : ℝ) - 1) 2 / (ρ - 1) else 0) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            have hx1 : x ≠ v1 := (Finset.mem_erase.mp hx).1
            have hx0 : x ≠ v0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [hx0, hx1]
        rw [hrest, add_zero]
        simp only [↓reduceIte, h01.symm, starPlusEdgeTestVec, v2]
        norm_num
        rw [agWeight_comm 2 ((n : ℝ) - 1)]
        field_simp [hρ1_pos.ne']
        ring
    · have hi3 : 3 ≤ i.val := by omega
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single v0]
      · have hadj : (starPlusEdgeGraph n).Adj i v0 := by
          rw [starPlusEdgeGraph_adj]
          refine ⟨Fin.ne_of_val_ne (by dsimp [v0]; omega), Or.inr (Or.inl rfl)⟩
        rw [agMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd hadj h, hdeg_leaf i hi3, hdeg0]
        simp only [starPlusEdgeTestVec, v0, ↓reduceIte, hi0, hi12, mul_one]
        rw [agWeight_comm 1 ((n : ℝ) - 1)]
        field_simp [hρ_pos.ne']
      · intro j _ hj0
        have hnadj : ¬ (starPlusEdgeGraph n).Adj i j := by
          simp only [starPlusEdgeGraph_adj]
          intro ⟨_, hor⟩
          rcases hor with h | h | ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · exact hj0 (Fin.ext h)
          · omega
          · omega
        rw [agMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnadj, zero_mul]
      · intro h; exact absurd (Finset.mem_univ v0) h
  · -- Row `0`: split `Finset.univ` into `{v0, v1, v2}` and `{v0, v1, v2}ᶜ`
    let S3 : Finset (Fin n) := {v0, v1, v2}
    have h01 : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
    have h02 : v0 ≠ v2 := by simp [v0, v2, Fin.ext_iff]
    have h12 : v1 ≠ v2 := by simp [v1, v2, Fin.ext_iff]
    rw [show (⟨0, by omega⟩ : Fin n) = v0 from rfl, Matrix.mulVec, dotProduct,
      ← Finset.sum_add_sum_compl S3]
    have hS3_sum :
        ∑ j ∈ S3, agMatrix (starPlusEdgeGraph n) v0 j * starPlusEdgeTestVec n ρ j =
          2 * (agWeight ((n : ℝ) - 1) 2) ^ 2 / (ρ - 1) := by
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      have hadj01 : (starPlusEdgeGraph n).Adj v0 v1 := by simp [v0, v1, Fin.ext_iff]
      have hadj02 : (starPlusEdgeGraph n).Adj v0 v2 := by simp [v0, v2, Fin.ext_iff]
      simp only [agMatrix_apply_self, zero_mul, zero_add, agMatrix_apply, hadj01, hadj02,
        ↓reduceIte, hdeg0, hdeg1, hdeg2, starPlusEdgeTestVec, v1, v2]
      norm_num
      ring
    have hcompl_sum :
        ∑ j ∈ S3ᶜ, agMatrix (starPlusEdgeGraph n) v0 j * starPlusEdgeTestVec n ρ j =
          ((n : ℝ) - 3) * (agWeight ((n : ℝ) - 1) 1) ^ 2 / ρ := by
      have hterm : ∀ j ∈ S3ᶜ,
          agMatrix (starPlusEdgeGraph n) v0 j * starPlusEdgeTestVec n ρ j =
            (agWeight ((n : ℝ) - 1) 1) ^ 2 / ρ := fun j hj ↦ by
        simp only [S3, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj3 : 3 ≤ j.val := by
          have : j.val ≠ 0 ∧ j.val ≠ 1 ∧ j.val ≠ 2 :=
            ⟨fun h ↦ hj.1 (Fin.ext h), fun h ↦ hj.2.1 (Fin.ext h), fun h ↦ hj.2.2 (Fin.ext h)⟩
          omega
        have hadj : (starPlusEdgeGraph n).Adj v0 j := by
          rw [starPlusEdgeGraph_adj]
          refine ⟨Fin.ne_of_val_ne (by dsimp [v0]; omega), Or.inl rfl⟩
        have hj0 : j.val ≠ 0 := by omega
        have hj12 : ¬ (j.val = 1 ∨ j.val = 2) := by omega
        simp only [agMatrix_apply, hadj, ↓reduceIte, hdeg0, hdeg_leaf j hj3,
          starPlusEdgeTestVec, hj0, hj12]
        ring
      have hcard_S3 : S3.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_compl, Fintype.card_fin,
        hcard_S3, nsmul_eq_mul, Nat.cast_sub hn3]
      norm_num
      ring
    have hag_sq2 : (agWeight ((n : ℝ) - 1) 2) ^ 2 = ((n : ℝ) + 1) ^ 2 / (8 * ((n : ℝ) - 1)) := by
      rw [agWeight_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hag_sq1 : (agWeight ((n : ℝ) - 1) 1) ^ 2 = (n : ℝ) ^ 2 / (4 * ((n : ℝ) - 1)) := by
      rw [agWeight_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hv0_val : starPlusEdgeTestVec n ρ v0 = 1 := by simp [starPlusEdgeTestVec, v0]
    rw [hS3_sum, hcompl_sum, hv0_val, mul_one, hag_sq2, hag_sq1, starPlusEdgeCubic]
    have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn1.ne'
    field_simp [hρ_pos.ne', hρ1_pos.ne', hn1_ne]
    ring

/-- If `1 < ρ` and `starPlusEdgeCubic n ρ < 0` (`n ≥ 4`), then
`ρ < agSpectralRadius (starPlusEdgeGraph n)`. -/
private lemma lt_agSpectralRadius_starPlusEdgeGraph_of_cubic_neg {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ}
    (hρ : 1 < ρ) (hneg : starPlusEdgeCubic n ρ < 0) :
    ρ < agSpectralRadius (starPlusEdgeGraph n) := by
  obtain ⟨hrows, hrow0⟩ := agMatrix_starPlusEdgeGraph_mulVec_testVec hn hρ
  let v := starPlusEdgeTestVec n ρ
  have hv_pos : ∀ i : Fin n, 0 < v i := starPlusEdgeTestVec_pos hn hρ
  obtain ⟨u, hu_pos, -, hu_eig⟩ :=
    connected_exists_pos_unit_eigenvector_agSpectralRadius
      (connected_starPlusEdgeGraph (by omega : 1 ≤ n))
  have hsym : u ⬝ᵥ (agMatrix (starPlusEdgeGraph n) *ᵥ v) =
      agSpectralRadius (starPlusEdgeGraph n) * (u ⬝ᵥ v) := by
    rw [(isSymm_agMatrix (starPlusEdgeGraph n)).dotProduct_mulVec_comm, hu_eig, dotProduct_smul,
      smul_eq_mul, dotProduct_comm]
  have hgt0 : ρ * v ⟨0, by omega⟩ < (agMatrix (starPlusEdgeGraph n) *ᵥ v) ⟨0, by omega⟩ := by
    have hpos_div : 0 < -starPlusEdgeCubic n ρ / (ρ * (ρ - 1)) :=
      div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    linarith [hrow0]
  have hge_all : ∀ i : Fin n, ρ * v i ≤ (agMatrix (starPlusEdgeGraph n) *ᵥ v) i := fun i ↦ by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      exact hgt0.le
    · exact (hrows i hi0).symm.le
  have hdot_lt : ρ * (u ⬝ᵥ v) < u ⬝ᵥ (agMatrix (starPlusEdgeGraph n) *ᵥ v) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    · have := mul_le_mul_of_nonneg_left (hge_all i) (hu_pos i).le
      linarith
    · have := mul_lt_mul_of_pos_left hgt0 (hu_pos ⟨0, by omega⟩)
      linarith
  have huv_pos : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu_pos i) (hv_pos i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [hsym] at hdot_lt
  exact lt_of_mul_lt_mul_right hdot_lt huv_pos.le

/-- If `1 < ρ` and `0 < starPlusEdgeCubic n ρ` (`n ≥ 4`), then
`agSpectralRadius (starPlusEdgeGraph n) < ρ`. -/
private lemma agSpectralRadius_starPlusEdgeGraph_lt_of_cubic_pos {n : ℕ} (hn : 4 ≤ n) {ρ : ℝ}
    (hρ : 1 < ρ) (hpos : 0 < starPlusEdgeCubic n ρ) :
    agSpectralRadius (starPlusEdgeGraph n) < ρ := by
  obtain ⟨hrows, hrow0⟩ := agMatrix_starPlusEdgeGraph_mulVec_testVec hn hρ
  let v := starPlusEdgeTestVec n ρ
  have hv_pos : ∀ i : Fin n, 0 < v i := starPlusEdgeTestVec_pos hn hρ
  obtain ⟨u, hu_pos, -, hu_eig⟩ :=
    connected_exists_pos_unit_eigenvector_agSpectralRadius
      (connected_starPlusEdgeGraph (by omega : 1 ≤ n))
  have hsym : u ⬝ᵥ (agMatrix (starPlusEdgeGraph n) *ᵥ v) =
      agSpectralRadius (starPlusEdgeGraph n) * (u ⬝ᵥ v) := by
    rw [(isSymm_agMatrix (starPlusEdgeGraph n)).dotProduct_mulVec_comm, hu_eig, dotProduct_smul,
      smul_eq_mul, dotProduct_comm]
  have hlt0 : (agMatrix (starPlusEdgeGraph n) *ᵥ v) ⟨0, by omega⟩ < ρ * v ⟨0, by omega⟩ := by
    have hneg_div : -starPlusEdgeCubic n ρ / (ρ * (ρ - 1)) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (mul_pos (by linarith) (by linarith))
    linarith [hrow0]
  have hle_all : ∀ i : Fin n, (agMatrix (starPlusEdgeGraph n) *ᵥ v) i ≤ ρ * v i := fun i ↦ by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      exact hlt0.le
    · exact (hrows i hi0).le
  have hdot_lt : u ⬝ᵥ (agMatrix (starPlusEdgeGraph n) *ᵥ v) < ρ * (u ⬝ᵥ v) := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
    · have := mul_le_mul_of_nonneg_left (hle_all i) (hu_pos i).le
      linarith
    · have := mul_lt_mul_of_pos_left hlt0 (hu_pos ⟨0, by omega⟩)
      linarith
  have huv_pos : 0 < u ⬝ᵥ v :=
    Finset.sum_pos (fun i _ ↦ mul_pos (hu_pos i) (hv_pos i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [hsym] at hdot_lt
  exact lt_of_mul_lt_mul_right hdot_lt huv_pos.le

/-- Any unicyclic graph `G` of order `n ≥ 4` with maximum degree at most `n - 2` satisfies
$$\rho_{ag}(G) \le \frac{n^2 - 3n + 5}{2(n - 2)}.$$ -/
private lemma agSpectralRadius_le_of_isUnicyclic_of_degree_le_sub_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) (hdeg_ub : ∀ u : V, G.degree u ≤ Fintype.card V - 2) :
    agSpectralRadius G ≤
      ((Fintype.card V : ℝ) ^ 2 - 3 * (Fintype.card V : ℝ) + 5) /
        (2 * ((Fintype.card V : ℝ) - 2)) := by
  classical
  set n := Fintype.card V
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  set B : ℝ := ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 5) / (2 * ((n : ℝ) - 2))
  have hB_pos : 0 < B := by
    dsimp only [B]
    exact div_pos (by nlinarith) (by positivity)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg_pos : ∀ u : V, 1 ≤ G.degree u :=
    fun u ↦ hG.1.preconnected.degree_pos_of_nontrivial u
  let x : V → ℝ := fun u ↦ Real.sqrt (G.degree u : ℝ)
  have hx_pos : ∀ u : V, 0 < x u := fun u ↦
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg_pos u))
  refine realSpectralRadius_le_of_pos_mulVec_le_smul (agMatrix_nonneg G) hx_pos hB_pos.le
    fun i ↦ ?_
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hdi_pos : (0 : ℝ) < (G.degree i : ℝ) := Nat.cast_pos.mpr (hdeg_pos i)
  have hsdi_pos : 0 < Real.sqrt (G.degree i : ℝ) := hx_pos i
  -- Evaluate `(A_ag(G) x)_i = ((G.degree i)^2 + ∑_{j ∈ N(i)} G.degree j) / (2 * √(G.degree i))`
  have hrow_eq :
      ∑ j : V, agMatrix G i j * x j =
        ((G.degree i : ℝ) ^ 2 + ∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)) /
          (2 * Real.sqrt (G.degree i : ℝ)) := by
    have hterm : ∀ j : V,
        agMatrix G i j * x j =
          if j ∈ G.neighborFinset i then
            ((G.degree i : ℝ) + (G.degree j : ℝ)) / (2 * Real.sqrt (G.degree i : ℝ))
          else 0 := fun j ↦ by
      by_cases hij : G.Adj i j
      · have hj_mem : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr hij
        have hdj_pos : (0 : ℝ) < (G.degree j : ℝ) := Nat.cast_pos.mpr (hdeg_pos j)
        have hsdj_pos : 0 < Real.sqrt (G.degree j : ℝ) := hx_pos j
        simp only [agMatrix_apply, hij, hj_mem, ↓reduceIte, x, agWeight_def]
        rw [Real.sqrt_mul hdi_pos.le]
        field_simp [hsdi_pos.ne', hsdj_pos.ne']
      · have hj_nmem : j ∉ G.neighborFinset i := fun hm ↦ hij ((G.mem_neighborFinset i j).mp hm)
        simp [agMatrix_apply, hij, hj_nmem]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_filter,
      show Finset.univ.filter (fun j ↦ j ∈ G.neighborFinset i) = G.neighborFinset i by
        ext j; simp]
    have hsum_div :
        ∑ j ∈ G.neighborFinset i,
            ((G.degree i : ℝ) + (G.degree j : ℝ)) / (2 * Real.sqrt (G.degree i : ℝ)) =
          (∑ j ∈ G.neighborFinset i, ((G.degree i : ℝ) + (G.degree j : ℝ))) /
            (2 * Real.sqrt (G.degree i : ℝ)) := (Finset.sum_div _ _ _).symm
    rw [hsum_div, Finset.sum_add_distrib, Finset.sum_const, card_neighborFinset_eq_degree,
      nsmul_eq_mul, sq]
  rw [hrow_eq]
  -- Distinguish `G.degree i = 1` vs `2 ≤ G.degree i ≤ n - 2`
  by_cases hdi1 : G.degree i = 1
  · obtain ⟨j₀, hij₀, hj₀_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdi1
    have hnbr_eq : G.neighborFinset i = {j₀} := by
      ext w
      rw [mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun hiw ↦ hj₀_uniq w hiw, fun hw ↦ hw ▸ hij₀⟩
    have hdj_ub : (G.degree j₀ : ℝ) ≤ (n : ℝ) - 2 := by
      have := hdeg_ub j₀
      have hcast : (G.degree j₀ : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hcast
    rw [hnbr_eq, Finset.sum_singleton]
    have hx_i : x i = 1 := by simp [x, hdi1]
    have hs_i : Real.sqrt (G.degree i : ℝ) = 1 := hx_i
    rw [hx_i, hs_i, hdi1, Nat.cast_one]
    dsimp only [B]
    rw [mul_one, mul_one, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · have := hdeg_pos i
    have hdi2 : 2 ≤ G.degree i := by omega
    have hdiR_lb : (2 : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast hdi2
    have hdiR_ub : (G.degree i : ℝ) ≤ (n : ℝ) - 2 := by
      have hcast : (G.degree i : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hdeg_ub i
      rwa [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hcast
    -- Neighbor degree sum bound: `∑_{j ∈ N(i)} d_j ≤ n + 1`
    have hnbr_sum_le : ∑ j ∈ G.neighborFinset i, (G.degree j : ℝ) ≤ (n : ℝ) + 1 := by
      let closed : Finset V := insert i (G.neighborFinset i)
      let rest : Finset V := Finset.univ \ closed
      have hnotMem : i ∉ G.neighborFinset i := G.notMem_neighborFinset_self i
      have hcard_closed : closed.card = G.degree i + 1 := by
        rw [Finset.card_insert_of_notMem hnotMem, card_neighborFinset_eq_degree]
      have hcard_rest : (rest.card : ℝ) = (n : ℝ) - 1 - (G.degree i : ℝ) := by
        have h1 : rest.card + closed.card = n := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ closed), Finset.card_univ]
          exact Nat.sub_add_cancel (Finset.card_le_univ closed)
        have h2 : (rest.card : ℝ) + ((G.degree i : ℝ) + 1) = (n : ℝ) := by
          exact_mod_cast (hcard_closed ▸ h1)
        linarith
      have hsum_all : (∑ v : V, (G.degree v : ℝ)) = 2 * (n : ℝ) := by
        have := G.sum_degrees_eq_twice_card_edges
        rw [hG.2] at this
        exact_mod_cast this
      have hsplit := (Finset.sum_sdiff (s₁ := closed) (s₂ := Finset.univ)
        (Finset.subset_univ _) (f := fun v ↦ (G.degree v : ℝ))).symm
      rw [Finset.sum_insert hnotMem] at hsplit
      have hrest_ge : (rest.card : ℝ) ≤ ∑ v ∈ rest, (G.degree v : ℝ) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum (s := rest) fun v _ ↦ (by exact_mod_cast hdeg_pos v : (1 : ℝ) ≤ _)
      linarith
    -- Exact algebraic inequality `((d_i^2 + n + 1) / (2 * √d_i)) ≤ B * √d_i`
    have hnum_le :
        ((n : ℝ) - 2) * ((G.degree i : ℝ) ^ 2 + ∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)) ≤
          (G.degree i : ℝ) * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 5) := by
      have hid :
          (G.degree i : ℝ) * ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 5) -
              ((n : ℝ) - 2) * ((G.degree i : ℝ) ^ 2 + ((n : ℝ) + 1)) =
            ((n : ℝ) - 2 - (G.degree i : ℝ)) *
              (((n : ℝ) - 2) * (G.degree i : ℝ) - ((n : ℝ) + 1)) := by
        ring
      have hprod : 0 ≤ ((n : ℝ) - 2 - (G.degree i : ℝ)) *
          (((n : ℝ) - 2) * (G.degree i : ℝ) - ((n : ℝ) + 1)) := by
        by_cases hn4 : n = 4
        · have hdi_eq : G.degree i = 2 := by have := hdeg_ub i; omega
          have hnR4 : (n : ℝ) = 4 := by exact_mod_cast hn4
          have hdiR2 : (G.degree i : ℝ) = 2 := by exact_mod_cast hdi_eq
          rw [hnR4, hdiR2]
          norm_num
        · have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
          have hfac1 : 0 ≤ (n : ℝ) - 2 - (G.degree i : ℝ) := by linarith
          have hfac2 : 0 ≤ ((n : ℝ) - 2) * (G.degree i : ℝ) - ((n : ℝ) + 1) := by
            have : 2 * ((n : ℝ) - 2) ≤ (G.degree i : ℝ) * ((n : ℝ) - 2) :=
              mul_le_mul_of_nonneg_right hdiR_lb hn2_pos.le
            linarith
          exact mul_nonneg hfac1 hfac2
      have hstep : ((n : ℝ) - 2) *
            ((G.degree i : ℝ) ^ 2 + ∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)) ≤
          ((n : ℝ) - 2) * ((G.degree i : ℝ) ^ 2 + ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hn2_pos.le
      linarith
    dsimp only [B, x]
    have hsq_di : Real.sqrt (G.degree i : ℝ) * Real.sqrt (G.degree i : ℝ) = (G.degree i : ℝ) :=
      Real.mul_self_sqrt hdi_pos.le
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hsq_di, hnum_le]

/-- For every `n ≥ 4`, every unicyclic graph `G` of order `n` not isomorphic to
`starPlusEdgeGraph n` satisfies `agSpectralRadius G < agSpectralRadius (starPlusEdgeGraph n)`. -/
private lemma agSpectralRadius_lt_starPlusEdgeGraph_of_not_iso {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V)
    (hniso : ¬ Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V))) :
    agSpectralRadius G < agSpectralRadius (starPlusEdgeGraph (Fintype.card V)) := by
  set n := Fintype.card V
  have hdeg_ub : ∀ u : V, G.degree u ≤ n - 2 := fun u ↦ by
    have hlt_card : G.degree u < n := G.degree_lt_card_verts u
    have hne : G.degree u ≠ n - 1 := fun heq ↦ hniso
      ((isUnicyclic_iso_starPlusEdgeGraph_iff_exists_degree_eq_card_sub_one hG).mpr ⟨u, heq⟩)
    omega
  have hG_le := agSpectralRadius_le_of_isUnicyclic_of_degree_le_sub_two hG hn hdeg_ub
  set B : ℝ := ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 5) / (2 * ((n : ℝ) - 2))
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hB_gt_1 : 1 < B := by
    dsimp only [B]
    rw [one_lt_div (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) - 4)]
  have hcubic_neg : starPlusEdgeCubic n B < 0 := by
    dsimp only [starPlusEdgeCubic, B]
    set m : ℝ := (n : ℝ) - 4
    have hm_nn : 0 ≤ m := by dsimp [m]; linarith
    have hid :
        8 * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 3 *
          ((((n : ℝ) ^ 2 - 3 * (n : ℝ) + 5) / (2 * ((n : ℝ) - 2))) ^ 3 -
            (((n : ℝ) ^ 2 - 3 * (n : ℝ) + 5) / (2 * ((n : ℝ) - 2))) ^ 2 -
            (((n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / (4 * ((n : ℝ) - 1))) *
              (((n : ℝ) ^ 2 - 3 * (n : ℝ) + 5) / (2 * ((n : ℝ) - 2))) +
            (((n : ℝ) - 3) * (n : ℝ) ^ 2) / (4 * ((n : ℝ) - 1))) =
          -(m ^ 6 + 10 * m ^ 5 + 50 * m ^ 4 + 162 * m ^ 3 + 314 * m ^ 2 + 268 * m + 5) := by
      dsimp only [m]
      field_simp [hn2_pos.ne', hn1_pos.ne']
      ring
    have hpoly_pos :
        0 < m ^ 6 + 10 * m ^ 5 + 50 * m ^ 4 + 162 * m ^ 3 + 314 * m ^ 2 + 268 * m + 5 := by
      positivity
    have hden_pos : 0 < 8 * ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ 3 := by positivity
    by_contra hge
    have hnn := mul_nonneg hden_pos.le (not_lt.mp hge)
    linarith [hid, hpoly_pos]
  exact hG_le.trans_lt (lt_agSpectralRadius_starPlusEdgeGraph_of_cubic_neg hn hB_gt_1 hcubic_neg)

private lemma nonempty_iso_starPlusEdgeGraph_of_card_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (hcard3 : Fintype.card V = 3) :
    Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)) := by
  have hreg : G.IsRegularOfDegree 2 := by
    intro v
    have hv_lt : G.degree v < 3 := hcard3 ▸ G.degree_lt_card_verts v
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hv_pos : 1 ≤ G.degree v := hG.1.preconnected.degree_pos_of_nontrivial v
    by_contra hne2
    have hv1 : G.degree v = 1 := by omega
    have hsum : ∑ u : V, G.degree u = 6 := by
      rw [G.sum_degrees_eq_twice_card_edges, hG.2, hcard3]
    classical
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hsum
    have herase_le : ∑ u ∈ Finset.univ.erase v, G.degree u ≤ 4 := by
      calc ∑ u ∈ Finset.univ.erase v, G.degree u
          ≤ ∑ _u ∈ Finset.univ.erase v, 2 := Finset.sum_le_sum fun u _ ↦ by
              have := hcard3 ▸ G.degree_lt_card_verts u; omega
        _ = 4 := by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
            Finset.card_univ, hcard3]; rfl
    omega
  obtain ⟨_, ⟨eCyc⟩⟩ := exists_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hG.1 hreg
  have htop : cycleGraph (Fintype.card V) ≃g starPlusEdgeGraph (Fintype.card V) := by
    rw [hcard3]
    exact
      { toEquiv := Equiv.refl (Fin 3)
        map_rel_iff' := fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide }
  exact ⟨eCyc.trans htop⟩

/-- **Sharp upper bound on $\rho_{ag}(G)$ for unicyclic graphs**: every unicyclic graph `G` of
order `n ≥ 3` satisfies `agSpectralRadius G ≤ agSpectralRadius (starPlusEdgeGraph n)`. -/
theorem agSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    agSpectralRadius G ≤ agSpectralRadius (starPlusEdgeGraph (Fintype.card V)) := by
  have hn3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  by_cases hn4 : 4 ≤ Fintype.card V
  · by_cases hiso : Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V))
    · obtain ⟨e⟩ := hiso
      exact (iso_agSpectralRadius_eq e).le
    · exact (agSpectralRadius_lt_starPlusEdgeGraph_of_not_iso hG hn4 hiso).le
  · obtain ⟨e⟩ := nonempty_iso_starPlusEdgeGraph_of_card_three hG (by omega)
    exact (iso_agSpectralRadius_eq e).le

/-- **Upper-bound equality characterization for unicyclic graphs**: for a unicyclic graph `G` of
order `n ≥ 3`, `agSpectralRadius G = agSpectralRadius (starPlusEdgeGraph n)` holds if and only if
`G` is isomorphic to `starPlusEdgeGraph n` ($S_n + e$). -/
theorem agSpectralRadius_eq_starPlusEdgeGraph_iff_iso_of_isUnicyclic {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    agSpectralRadius G = agSpectralRadius (starPlusEdgeGraph (Fintype.card V)) ↔
      Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)) := by
  have hn3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ iso_agSpectralRadius_eq e⟩
  by_cases hn4 : 4 ≤ Fintype.card V
  · by_contra hniso
    exact (agSpectralRadius_lt_starPlusEdgeGraph_of_not_iso hG hn4 hniso).ne heq
  · exact nonempty_iso_starPlusEdgeGraph_of_card_three hG (by omega)

/-- **Strict star comparison for $n \ge 7$**: for every `n ≥ 7`,
`agSpectralRadius (starPlusEdgeGraph n) < n / 2`. -/
theorem agSpectralRadius_starPlusEdgeGraph_lt_half_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    agSpectralRadius (starPlusEdgeGraph n) < (n : ℝ) / 2 := by
  have hn4 : 4 ≤ n := by omega
  have hnR : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hgt1 : 1 < (n : ℝ) / 2 := by linarith
  have hcubic_pos : 0 < starPlusEdgeCubic n ((n : ℝ) / 2) := by
    dsimp only [starPlusEdgeCubic]
    have hid :
        8 * ((n : ℝ) - 1) *
          (((n : ℝ) / 2) ^ 3 - ((n : ℝ) / 2) ^ 2 -
            (((n : ℝ) ^ 3 - 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / (4 * ((n : ℝ) - 1))) *
              ((n : ℝ) / 2) +
            (((n : ℝ) - 3) * (n : ℝ) ^ 2) / (4 * ((n : ℝ) - 1))) =
          (n : ℝ) * (((n : ℝ) - 3) ^ 2 - 10) := by
      field_simp [hn1_pos.ne']
      ring
    have hfac : 0 < (n : ℝ) * (((n : ℝ) - 3) ^ 2 - 10) :=
      mul_pos (by linarith) (by nlinarith)
    by_contra hle
    have hnp := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 8 * ((n : ℝ) - 1))
      (not_lt.mp hle)
    linarith [hid, hfac]
  exact agSpectralRadius_starPlusEdgeGraph_lt_of_cubic_pos hn4 hgt1 hcubic_pos

/-- **Combined extremal characterization of $\rho_{ag}(G)$ on unicyclic graphs**: for any unicyclic
graph `G` of order `n ≥ 3`,
$$2 = \rho_{ag}(C_n) \le \rho_{ag}(G) \le \rho_{ag}(S_n + e),$$
with lower equality iff $G \cong C_n$, upper equality iff $G \cong S_n + e$, and
$\rho_{ag}(S_n + e) < n / 2$ when $n \ge 7$. -/
theorem agSpectralRadius_bounds_of_isUnicyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    agSpectralRadius (cycleGraph (Fintype.card V)) = 2 ∧
      2 ≤ agSpectralRadius G ∧
      agSpectralRadius G ≤ agSpectralRadius (starPlusEdgeGraph (Fintype.card V)) ∧
      (agSpectralRadius G = 2 ↔ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∧
      (agSpectralRadius G = agSpectralRadius (starPlusEdgeGraph (Fintype.card V)) ↔
        Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V))) ∧
      (7 ≤ Fintype.card V → agSpectralRadius (starPlusEdgeGraph (Fintype.card V)) <
        (Fintype.card V : ℝ) / 2) := by
  have hn3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  exact ⟨agSpectralRadius_cycleGraph hn3,
    two_le_agSpectralRadius_of_isUnicyclic hG,
    agSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic hG,
    agSpectralRadius_eq_two_iff_iso_cycleGraph_of_isUnicyclic hG,
    agSpectralRadius_eq_starPlusEdgeGraph_iff_iso_of_isUnicyclic hG,
    fun hn7 ↦ agSpectralRadius_starPlusEdgeGraph_lt_half_of_seven_le hn7⟩

/-- **Intended-domain non-vacuity witness on `Fin 7`**: the sunlet/tadpole unicyclic graph on `7`
vertices obtained from the 6-cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` by attaching leaf `6` to `0` is a
genuine non-cycle, non-$S_7 + e$ unicyclic graph satisfying strict interior inequalities
$$2 < \rho_{ag}(G) < \rho_{ag}(S_7 + e) < \frac{7}{2}.$$ -/
theorem exists_isUnicyclic_strict_agSpectralRadius_bounds_fin_seven :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj),
      G.IsUnicyclic ∧
        2 < agSpectralRadius G ∧
        agSpectralRadius G < agSpectralRadius (starPlusEdgeGraph 7) ∧
        agSpectralRadius (starPlusEdgeGraph 7) < 7 / 2 := by
  let edges7 : List (Sym2 (Fin 7)) :=
    [s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0), s(0, 6)]
  let G : SimpleGraph (Fin 7) :=
    { Adj := fun u v ↦ s(u, v) ∈ edges7 ∧ u ≠ v
      symm := ⟨fun _ _ ⟨hmem, hne⟩ ↦ ⟨by rwa [Sym2.eq_swap], hne.symm⟩⟩
      loopless := ⟨fun _ ⟨_, hne⟩ ↦ hne rfl⟩ }
  let _ : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable (s(u, v) ∈ edges7 ∧ u ≠ v))
  have hcard_e : G.edgeFinset.card = 7 := by decide
  have hconn : G.Connected := by
    have hr : ∀ v : Fin 7, G.Reachable 0 v := fun v ↦ by
      fin_cases v
      · exact .refl 0
      · exact Adj.reachable (by decide : G.Adj 0 1)
      · exact (Adj.reachable (by decide : G.Adj 0 1)).trans
          (Adj.reachable (by decide : G.Adj 1 2))
      · exact ((Adj.reachable (by decide : G.Adj 0 1)).trans
          (Adj.reachable (by decide : G.Adj 1 2))).trans (Adj.reachable (by decide : G.Adj 2 3))
      · exact ((Adj.reachable (by decide : G.Adj 0 5)).trans
          (Adj.reachable (by decide : G.Adj 5 4)))
      · exact Adj.reachable (by decide : G.Adj 0 5)
      · exact Adj.reachable (by decide : G.Adj 0 6)
    exact ⟨fun u v ↦ (hr u).symm.trans (hr v)⟩
  have huni : G.IsUnicyclic := isUnicyclic_iff.mpr ⟨hconn, hcard_e⟩
  have hniso_cyc : ¬ Nonempty (G ≃g cycleGraph (Fintype.card (Fin 7))) := by
    rintro ⟨e⟩
    have hdeg6 : G.degree 6 = 1 := by decide
    have hreg := isRegularOfDegree_cycleGraph (by decide : 3 ≤ Fintype.card (Fin 7)) (e 6)
    have heq := (e.degree_eq 6).symm.trans hreg
    omega
  have hniso_star : ¬ Nonempty (G ≃g starPlusEdgeGraph (Fintype.card (Fin 7))) := by
    rw [isUnicyclic_iso_starPlusEdgeGraph_iff_exists_degree_eq_card_sub_one huni]
    rintro ⟨u, hu⟩
    rw [Fintype.card_fin] at hu
    revert hu
    fin_cases u <;> decide
  refine ⟨G, inferInstance, huni, ?_, ?_,
    agSpectralRadius_starPlusEdgeGraph_lt_half_of_seven_le (by norm_num)⟩
  · exact lt_of_le_of_ne (two_le_agSpectralRadius_of_isUnicyclic huni) fun heq ↦
      hniso_cyc ((agSpectralRadius_eq_two_iff_iso_cycleGraph_of_isUnicyclic huni).mp heq.symm)
  · have hiso7 : starPlusEdgeGraph (Fintype.card (Fin 7)) ≃g starPlusEdgeGraph 7 := by
      rw [Fintype.card_fin]
    have hle : agSpectralRadius G ≤ agSpectralRadius (starPlusEdgeGraph 7) :=
      (agSpectralRadius_le_starPlusEdgeGraph_of_isUnicyclic huni).trans_eq
        (iso_agSpectralRadius_eq hiso7)
    have hne : agSpectralRadius G ≠ agSpectralRadius (starPlusEdgeGraph 7) := fun heq ↦
      hniso_star ((agSpectralRadius_eq_starPlusEdgeGraph_iff_iso_of_isUnicyclic huni).mp
        (heq.trans (iso_agSpectralRadius_eq hiso7).symm))
    exact lt_of_le_of_ne hle hne

end UpperBoundAndStarComparison

end Papers.arxiv_2105_03884
