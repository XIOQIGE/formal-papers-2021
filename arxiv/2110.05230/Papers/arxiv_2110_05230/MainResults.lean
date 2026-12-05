module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Wouter Cames van Batenburg,
   Ewan Davies, Ross J. Kang, "Packing list‐colorings", arXiv:2110.05230v2,
   https://arxiv.org/abs/2110.05230, DOI: https://doi.org/10.1002/rsa.21181. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05230.Defs
public import Papers.arxiv_2110_05230.Order
public import Papers.arxiv_2110_05230.FractionalAndHall
public import PaperLib.Combinatorics.FractionalColoring.TriangleFree
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import Papers.arxiv_2110_05230.Degeneracy
import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
import PaperLib.Topology.JordanCurve.PlanarGraph.Models

/-!
# Main Corollaries for Packing List-Colourings

This module collects the headline consequences combining the fractional chromatic number, order,
and degeneracy bounds from Cambie, Cames van Batenburg, Davies, and Kang, "Packing
list-colourings" (`arXiv:2110.05230v2`), proved under standard Lean axioms:

- `cor_triangleFree_ramsey`: Ramsey-type list-packing bound for finite triangle-free graphs on
  `n ≥ 2` vertices with minimum degree `d ≥ 1`,
  `χ_ℓ⋆(G) ≤ C * min (√(n * log n)) (n * log n / d)`;
- `planar_packing_le_ten`: every finite topologically planar graph `G` is `5`-degenerate (via
  Euler's formula) and hence satisfies `χ_ℓ⋆(G) ≤ 10` and `χ_c⋆(G) ≤ 10`;
- `planar_fiveDegenerate_packing_le_ten`: general `5`-degenerate version (`G.IsDegenerate 5`);
- `cycleGraph_five_satisfies_cor_triangleFree_ramsey` and
  `completeGraph_fin4_satisfies_planar_packing_le_ten`: concrete non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2110_05230

open SimpleGraph

universe u

section TriangleFreeRamsey

private lemma exists_adj_of_one_le_minDegree {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hd : 1 ≤ G.minDegree) :
    ∃ u v : V, G.Adj u v := by
  let u : V := Classical.arbitrary V
  have hdeg : 0 < (G.neighborFinset u).card := by
    rw [G.card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le Nat.zero_lt_one (hd.trans (G.minDegree_le_degree u))
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hdeg
  exact ⟨u, v, (SimpleGraph.mem_neighborFinset G u v).mp hv⟩

private lemma minDegree_le_card {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minDegree ≤ Fintype.card V := by
  let u : V := Classical.arbitrary V
  calc G.minDegree ≤ G.degree u := G.minDegree_le_degree u
    _ = (G.neighborFinset u).card := (G.card_neighborFinset_eq_degree u).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card V := Finset.card_univ

-- Corollary 32 (Section 6).
/-- Ramsey-type list-packing bound for triangle-free graphs: there exists a constant `C > 0` such
that every finite triangle-free graph `G` on `n ≥ 2` vertices with minimum degree `d ≥ 1`
satisfies `χ_ℓ⋆(G) ≤ C * min (√(n * log n)) (n * log n / d)`. -/
theorem cor_triangleFree_ramsey :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.CliqueFree 3 → 2 ≤ Fintype.card V → 1 ≤ G.minDegree →
      (listPackingNumber G : ℝ) ≤
        C * min (Real.sqrt ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)))
          ((Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / (G.minDegree : ℝ)) := by
  obtain ⟨N₀, hN₀⟩ := thm_fractional_linear.{u} 1 zero_lt_one
  set M : ℕ := max N₀ 2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (le_max_right N₀ 2))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set m₀ : ℝ := min (Real.sqrt (2 * Real.log 2)) (2 * Real.log 2 / (M : ℝ))
  have hm₀_pos : 0 < m₀ :=
    lt_min (Real.sqrt_pos.mpr (by positivity)) (div_pos (by positivity) hM_pos)
  set C : ℝ := max 1200 ((M : ℝ) / m₀)
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun {V} _ G _ htf hn hd ↦ ?_⟩
  set n : ℕ := Fintype.card V
  set d : ℕ := G.minDegree
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h2_le_n
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  by_cases hbig : N₀ ≤ n
  · have hedge : ∃ u v : V, G.Adj u v := exists_adj_of_one_le_minDegree G hd
    have h1 := hN₀ G hedge hbig
    have h2 := htf.fractionalChromaticNumber_le_min_sqrt_div_log_div_minDegree hn hd
    have hsqrt_mul :
        Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      calc Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ)
          = Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.sqrt ((Real.log (n : ℝ)) ^ 2) := by
            rw [Real.sqrt_sq hlogn_pos.le]
        _ = Real.sqrt (((n : ℝ) / Real.log (n : ℝ)) * (Real.log (n : ℝ)) ^ 2) :=
            (Real.sqrt_mul (div_nonneg hn_pos.le hlogn_pos.le) _).symm
        _ = Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
            congr 1
            field_simp [hlogn_pos.ne']
    have hmin_nn :
        0 ≤ min (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
          ((n : ℝ) * Real.log (n : ℝ) / (d : ℝ)) :=
      le_min (Real.sqrt_nonneg _) (by positivity)
    calc (listPackingNumber G : ℝ)
        ≤ (5 + 1) * G.fractionalChromaticNumber * Real.log (n : ℝ) := h1
      _ ≤ (5 + 1) * (200 * min (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))
            ((n : ℝ) / (d : ℝ))) * Real.log (n : ℝ) := by gcongr
      _ = 1200 * (min (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)))
            ((n : ℝ) / (d : ℝ)) * Real.log (n : ℝ)) := by ring
      _ = 1200 * min (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ))
            (((n : ℝ) / (d : ℝ)) * Real.log (n : ℝ)) := by
          rw [min_mul_of_nonneg _ _ hlogn_pos.le]
      _ = 1200 * min (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
            ((n : ℝ) * Real.log (n : ℝ) / (d : ℝ)) := by
          rw [hsqrt_mul, div_mul_eq_mul_div]
      _ ≤ C * min (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
            ((n : ℝ) * Real.log (n : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hmin_nn
  · have hn_le_M : n ≤ M := le_trans (by omega : n ≤ N₀) (le_max_left N₀ 2)
    have hd_le_M : (d : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (minDegree_le_card G).trans hn_le_M
    have hprod_ge : 2 * Real.log 2 ≤ (n : ℝ) * Real.log (n : ℝ) := by gcongr
    have hm₀_le :
        m₀ ≤ min (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
          ((n : ℝ) * Real.log (n : ℝ) / (d : ℝ)) :=
      min_le_min (Real.sqrt_le_sqrt hprod_ge) (by gcongr)
    calc (listPackingNumber G : ℝ)
        ≤ (n : ℝ) := by exact_mod_cast thm_n_le G
      _ ≤ (M : ℝ) := by exact_mod_cast hn_le_M
      _ = ((M : ℝ) / m₀) * m₀ := by field_simp [hm₀_pos.ne']
      _ ≤ C * min (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
            ((n : ℝ) * Real.log (n : ℝ) / (d : ℝ)) := by
          gcongr
          exact le_max_right _ _

/-- Non-vacuity witness for `cor_triangleFree_ramsey`: the `5`-cycle `cycleGraph 5` satisfies all
joint hypotheses (`CliqueFree 3`, `2 ≤ Fintype.card (Fin 5)`, and
`1 ≤ (cycleGraph 5).minDegree`). -/
theorem cycleGraph_five_satisfies_cor_triangleFree_ramsey :
    (cycleGraph 5).CliqueFree 3 ∧ 2 ≤ Fintype.card (Fin 5) ∧
      1 ≤ (cycleGraph 5).minDegree := by
  have h := SimpleGraph.cycleGraph_five_cliqueFree_and_fractionalChromaticNumber_eq
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end TriangleFreeRamsey

section PlanarRemark

-- Planar / 5-degenerate remark (`listpack.tex:184, 322`).
/-- Every `5`-degenerate graph satisfies `χ_ℓ⋆(G) ≤ 10` and `χ_c⋆(G) ≤ 10`. -/
theorem planar_fiveDegenerate_packing_le_ten {V : Type*} {G : SimpleGraph V}
    (hdeg : G.IsDegenerate 5) :
    listPackingNumber G ≤ 10 ∧ dpPackingNumber G ≤ 10 := by
  have hdp : IsDPPackable G 10 := isDPPackable_two_mul_of_isDegenerate hdeg
  exact ⟨listPackingNumber_le_of_isListPackable (by omega)
      (isListPackable_of_isDPPackable hdp),
    dpPackingNumber_le_of_isDPPackable (by omega) hdp⟩

/-- Planar graph packing bound (`listpack.tex:184, 322`): every finite topologically planar graph
`G` is `5`-degenerate by Euler's formula (`IsTopologicallyPlanar.isDegenerate_five`) and hence
satisfies `χ_ℓ⋆(G) ≤ 10` and `χ_c⋆(G) ≤ 10`. -/
theorem planar_packing_le_ten {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) :
    listPackingNumber G ≤ 10 ∧ dpPackingNumber G ≤ 10 :=
  planar_fiveDegenerate_packing_le_ten hG.isDegenerate_five

/-- Non-vacuity witness for `planar_packing_le_ten`: `K_4` on `Fin 4` is finite and
topologically planar. -/
theorem completeGraph_fin4_satisfies_planar_packing_le_ten :
    (completeGraph (Fin 4)).IsTopologicallyPlanar :=
  isTopologicallyPlanar_completeGraph_fin4

end PlanarRemark

end Papers.arxiv_2110_05230
