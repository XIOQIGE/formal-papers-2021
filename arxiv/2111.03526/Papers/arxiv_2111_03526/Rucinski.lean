module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03526.RucinskiDenseP
public import Papers.arxiv_2111_03526.RucinskiSparseP

import PaperLib.Probability.StochasticGeometry.InhomogeneousRandomGraph

/-!
# Ruciński's Subgraph-Count Central Limit Theorem

Combines the dense/constant regimes (`RucinskiDenseP`), the sparse regime (`RucinskiSparseP`),
the isolated-vertex `SimpleGraph.copyCount` factorization (`RucinskiGraph`), and the Portmanteau
necessity theorems (`RucinskiGraph`) to prove the full `iff` characterization of Ruciński's
theorem (`\label{thm:rucinski}`), together with a joint non-vacuity witness on a graph with an
isolated vertex, all under standard Lean axioms.

## Main declarations

* `stdRV_const_mul`: invariance of `stdRV` under positive constant scaling.
* `rucinski_sufficiency`: sufficiency half of `\label{thm:rucinski}` for any finite graph `G`
  with `G.edgeSet.Nonempty`, reducing via `nonIsoGraph G` and
  `copyCount_eq_choose_mul_copyCount_nonIsoGraph`.
* `rucinski_iff`, `rucinski_binomialRandom_iff`: full characterization (`\label{thm:rucinski}`)
  for finite graphs `G` with `G.edgeSet.Nonempty`, on both complete-graph bond percolation and
  `SimpleGraph.binomialRandom`.
* `singleEdgeWithIsolated_tendstoInDistribution_stdRV`, `singleEdgeWithIsolated_binomialRandom`:
  joint non-vacuity witnesses on a 3-vertex graph with one edge and one isolated vertex at
  `p n = (n + 2) ^ (-1 / 2)`.

## Source correspondence

* `solutions-systems-draft_06.tex`, `\label{thm:rucinski}`
  (Ruciński 1988, *Probab. Theory Related Fields* 78, 1–10).

## Source notes

* See `RucinskiGraph.lean` (`erratum_rucinski_edgeless_counterexample`) for the necessity of
  `G.edgeSet.Nonempty` (`e(G) > 0`).
-/

public section

namespace Papers.arxiv_2111_03526

open SimpleGraph Filter MeasureTheory ProbabilityTheory
open scoped Topology

section RucinskiTheorem

/-- Positive constant scaling preserves `stdRV`, including the degenerate zero-variance case. -/
theorem stdRV_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c : ℝ} (hc : 0 < c) :
    stdRV (fun ω ↦ c * X ω) μ = stdRV X μ := by
  ext ω
  rw [stdRV_def, stdRV_def, integral_const_mul, variance_const_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hnum : c * X ω - c * ∫ x, X x ∂μ = c * (X ω - ∫ x, X x ∂μ) := by ring
  rw [hnum, mul_div_mul_left _ _ hc.ne']

/-- **Sufficiency half of Ruciński's theorem (`\label{thm:rucinski}`):** for any finite simple
graph `G` with `G.edgeSet.Nonempty`, if `n ^ 2 * (1 - p n) → ∞` and
`n * (p n) ^ subgraphDensity G → ∞`, then the standardized copy count of `G` in
`((⊤ : SimpleGraph (Fin n)).bondMeasure (p n))` converges in distribution to `gaussianReal 0 1`. -/
theorem rucinski_sufficiency
    {W : Type*} [Finite W] (G : SimpleGraph W) (hG : G.edgeSet.Nonempty)
    (p : ℕ → unitInterval)
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop)
    (hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G) atTop atTop) :
    TendstoInDistribution
      (fun n ↦ stdRV
        (fun ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ))
        ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)))
      atTop id (fun n ↦ (⊤ : SimpleGraph (Fin n)).bondMeasure (p n)) (gaussianReal 0 1) := by
  let _ : Fintype W := Fintype.ofFinite W
  have hG₀_ne : (nonIsoGraph G).edgeSet.Nonempty := (edgeSet_nonIsoGraph_nonempty_iff G).mpr hG
  have hne_noniso : Nonempty (nonIsoVerts G) := by
    obtain ⟨e, _⟩ := hG₀_ne
    induction e using Sym2.ind with | _ u _ =>
    exact ⟨u⟩
  have hno : ∀ w : nonIsoVerts G, ∃ u : nonIsoVerts G, (nonIsoGraph G).Adj w u :=
    nonIsoGraph_no_isolated G
  have hdens₀ :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity (nonIsoGraph G)) atTop atTop := by
    simpa only [subgraphDensity_nonIsoGraph] using hdens
  have hsub : TendstoInDistribution
      (fun n ↦ stdRV (graphSubCount n (nonIsoGraph G)) (randIntSet (edgeCard n) (p n)))
      atTop id (fun n ↦ randIntSet (edgeCard n) (p n)) (gaussianReal 0 1) :=
    tendstoInDistribution_stdRV_graphSubCount_of_cases_Icc (nonIsoGraph G) p
      (fun _ hψ _ ha0 ha1 hp ↦
        tendstoInDistribution_stdRV_graphSubCount_of_tendsto_Ioo
          (nonIsoGraph G) hno p hψ ha0 ha1 hp)
      (fun _ hψ hp ↦
        tendstoInDistribution_stdRV_graphSubCount_of_tendsto_one (nonIsoGraph G) hno p hψ hp hnq)
      (fun _ hψ hp ↦
        tendstoInDistribution_stdRV_graphSubCount_of_tendsto_zero
          (nonIsoGraph G) hno hψ p hp hdens₀)
  have hcopy₀ := tendstoInDistribution_stdRV_copyCount_of_graphSubCount (nonIsoGraph G) id p hsub
  let s : ℕ := Fintype.card (nonIsoVerts G)
  let k : ℕ := Fintype.card W - s
  have hs_le : s ≤ Fintype.card W := Fintype.card_subtype_le _
  have hev_std : ∀ᶠ n in atTop,
      stdRV (fun ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount (nonIsoGraph G) : ℝ))
          ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)) =
        stdRV (fun ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ))
          ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)) := by
    filter_upwards [eventually_ge_atTop (Fintype.card W)] with n hn
    have hpos_ch : 0 < (n - s).choose k := Nat.choose_pos (by omega)
    have hc_pos : (0 : ℝ) < (((n - s).choose k : ℕ) : ℝ) := Nat.cast_pos.mpr hpos_ch
    have hcopy_eq :
        (fun ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ)) =
          fun ω ↦ (((n - s).choose k : ℕ) : ℝ) *
            (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount (nonIsoGraph G) : ℝ) := by
      ext ω
      have hc := copyCount_eq_choose_mul_copyCount_nonIsoGraph
        ((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω) G
      rw [Fintype.card_fin] at hc
      exact_mod_cast hc
    rw [hcopy_eq, stdRV_const_mul hc_pos]
  refine ⟨fun n ↦ (measurable_stdRV (measurable_of_finite _) _).aemeasurable, aemeasurable_id,
    hcopy₀.tendsto.congr' ?_⟩
  filter_upwards [hev_std] with n hn
  refine Subtype.ext ?_
  change Measure.map
      (stdRV (fun ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount (nonIsoGraph G) : ℝ))
        ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)))
      ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)) =
    Measure.map
      (stdRV (fun ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ))
        ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)))
      ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n))
  rw [hn]

/-- **Ruciński's theorem (`\label{thm:rucinski}`):** for any finite simple graph `G` with at
least one edge (`G.edgeSet.Nonempty`), the standardized subgraph copy count of `G` in `G(n, p n)`
converges in distribution to `gaussianReal 0 1` if and only if
`n ^ 2 * (1 - p n) → ∞` and `n * (p n) ^ subgraphDensity G → ∞`. -/
theorem rucinski_iff
    {W : Type*} [Finite W] (G : SimpleGraph W) (hG : G.edgeSet.Nonempty)
    (p : ℕ → unitInterval) :
    TendstoInDistribution
      (fun n ↦ stdRV
        (fun ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ))
        ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)))
      atTop id (fun n ↦ (⊤ : SimpleGraph (Fin n)).bondMeasure (p n)) (gaussianReal 0 1) ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G) atTop atTop :=
  ⟨fun hconv ↦ rucinski_necessity G hG p
      (fun n ↦ ∫ ω, (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ)
        ∂((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)))
      (fun n ↦ Real.sqrt Var[fun ω ↦
        (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ);
        ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n))])
      hconv,
    fun ⟨hnq, hdens⟩ ↦ rucinski_sufficiency G hG p hnq hdens⟩

/-- **Joint non-vacuity witness with an isolated vertex:** for the 3-vertex graph `G` consisting
of a single edge `{0, 1}` and isolated vertex `2`, we have `subgraphDensity G = 1 / 2`, and for
`p n = (n + 2) ^ (-1 / 2)`, all hypotheses of `rucinski_iff` hold simultaneously. -/
theorem singleEdgeWithIsolated_tendstoInDistribution_stdRV :
    let G : SimpleGraph (Fin 3) :=
      { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
        symm := ⟨by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
        loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h⟩ }
    let p : ℕ → unitInterval := fun n ↦
      ⟨((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)),
        Real.rpow_nonneg (Nat.cast_nonneg _) _,
        Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast (by omega : 1 ≤ n + 2)) (by norm_num)⟩
    G.edgeSet.Nonempty ∧ (∀ u : Fin 3, ¬ G.Adj 2 u) ∧ subgraphDensity G = 1 / 2 ∧
      TendstoInDistribution
        (fun n ↦ stdRV
          (fun ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ))
          ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)))
        atTop id (fun n ↦ (⊤ : SimpleGraph (Fin n)).bondMeasure (p n)) (gaussianReal 0 1) := by
  intro G p
  have he_eq : G.edgeSet = {s((0 : Fin 3), (1 : Fin 3))} := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, Set.mem_singleton_iff, Sym2.eq_iff, G]
  have hG_ne : G.edgeSet.Nonempty := by rw [he_eq]; exact ⟨s(0, 1), rfl⟩
  have hiso : ∀ u : Fin 3, ¬ G.Adj 2 u := by
    intro u hu
    rcases hu with ⟨h2, _⟩ | ⟨h2, _⟩ <;> exact absurd h2 (by decide)
  have hdens_eq : subgraphDensity G = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine subgraphDensity_le_iff.mpr fun H hH ↦ ?_
      by_cases hHe : H.edgeSet.Nonempty
      · obtain ⟨e, he⟩ := hHe
        have he_mem : e ∈ G.edgeSet := H.edgeSet_subset he
        rw [he_eq, Set.mem_singleton_iff] at he_mem
        subst he_mem
        have hH_sub : H.edgeSet = {s((0 : Fin 3), (1 : Fin 3))} :=
          Set.Subset.antisymm (H.edgeSet_subset.trans_eq he_eq) (Set.singleton_subset_iff.mpr he)
        have hcard_e : Nat.card H.edgeSet = 1 := by
          rw [hH_sub]
          exact Nat.card_unique
        have h0 : (0 : Fin 3) ∈ H.verts := H.edge_vert he
        have h1 : (1 : Fin 3) ∈ H.verts := H.edge_vert (Sym2.eq_swap ▸ he)
        have hcard_v : 2 ≤ Nat.card H.verts := by
          let _ : Fintype H.verts := Fintype.ofFinite H.verts
          have : Nontrivial H.verts := ⟨⟨0, h0⟩, ⟨1, h1⟩, by simp⟩
          rw [Nat.card_eq_fintype_card]
          exact Fintype.one_lt_card
        rw [hcard_e, Nat.cast_one]
        exact div_le_div_of_nonneg_left zero_le_one zero_lt_two (by exact_mod_cast hcard_v)
      · rw [Set.not_nonempty_iff_eq_empty] at hHe
        rw [hHe]
        simp
    · let H₀ : G.Subgraph :=
        { verts := (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
          Adj := G.Adj
          adj_sub := fun h ↦ h
          edge_vert := fun h ↦ by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp
            · simp
          symm := G.symm }
      have hH₀_v : Nat.card H₀.verts = 2 := by
        let _ : Fintype H₀.verts := Fintype.ofFinite H₀.verts
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card,
          show H₀.verts.toFinset = ({0, 1} : Finset (Fin 3)) from by ext x; simp [H₀]]
        decide
      have hH₀_e_eq : H₀.edgeSet = {s((0 : Fin 3), (1 : Fin 3))} := by
        ext e
        induction e using Sym2.ind with | _ u v =>
        simp only [Subgraph.mem_edgeSet, Set.mem_singleton_iff, Sym2.eq_iff, H₀, G]
      have hH₀_e : Nat.card H₀.edgeSet = 1 := by
        rw [hH₀_e_eq]
        exact Nat.card_unique
      have hle := div_le_subgraphDensity H₀ ⟨0, by simp [H₀]⟩
      rw [hH₀_e, hH₀_v] at hle
      norm_num at hle
      exact hle
  have hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop := by
    have hsq : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono' atTop ?_ hsq
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h4 : (4 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 2)
    have hrem : ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      have hhalf4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      calc ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) h4 (by norm_num)
        _ = 1 / 2 := hhalf4
    have h12 : (1 / 2 : ℝ) ≤ 1 - (p n : ℝ) := by
      change (1 / 2 : ℝ) ≤ 1 - ((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
      linarith
    calc (1 / 2 : ℝ) * (n : ℝ) ^ 2
        = (n : ℝ) ^ 2 * (1 / 2 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ 2 * (1 - (p n : ℝ)) := mul_le_mul_of_nonneg_left h12 (sq_nonneg _)
  have hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G) atTop atTop := by
    rw [hdens_eq]
    have htop : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    refine tendsto_atTop_mono' atTop ?_ htop
    filter_upwards [eventually_ge_atTop 2] with n hn
    have h1_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_half : (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
    have hrpow_eq : ((n + 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) =
        ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul h1_pos.le, ← Real.rpow_one_add' h1_pos.le (by norm_num)]; norm_num
    change (1 / 2 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤
      (n : ℝ) * (((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ)
    rw [hrpow_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn_half (Real.rpow_nonneg (Real.rpow_nonneg h1_pos.le _) _)
  exact ⟨hG_ne, hiso, hdens_eq, (rucinski_iff G hG_ne p).mpr ⟨hnq, hdens⟩⟩

private lemma copyCount_bondOpenGraph_eq_comp {W : Type*} (G : SimpleGraph W) (n : ℕ) :
    (fun ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ)) =
      (fun H : SimpleGraph (Fin n) ↦ (H.copyCount G : ℝ)) ∘
        (⊤ : SimpleGraph (Fin n)).bondOpenGraph := rfl

private lemma measurable_copyCount_real {W : Type*} (G : SimpleGraph W) (n : ℕ) :
    Measurable (fun H : SimpleGraph (Fin n) ↦ (H.copyCount G : ℝ)) := by
  let _ : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
    ⟨fun H ↦ SimpleGraph.measurableSet_singleton H⟩
  exact measurable_of_finite _

private lemma stdRV_copyCount_bondOpenGraph_eq_comp {W : Type*} (G : SimpleGraph W)
    (p : ℕ → unitInterval) (n : ℕ) :
    stdRV (fun ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ))
        ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)) =
      stdRV (fun H : SimpleGraph (Fin n) ↦ (H.copyCount G : ℝ))
          (SimpleGraph.binomialRandom (Fin n) (p n)) ∘
        (⊤ : SimpleGraph (Fin n)).bondOpenGraph := by
  have hmφ : Measurable (⊤ : SimpleGraph (Fin n)).bondOpenGraph :=
    SimpleGraph.measurable_bondOpenGraph ⊤
  have hmg : Measurable (fun H : SimpleGraph (Fin n) ↦ (H.copyCount G : ℝ)) :=
    measurable_copyCount_real G n
  have hmap := SimpleGraph.map_bondOpenGraph_top (Fin n) (p n)
  have hint_eq :
      (∫ ω, (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ)
        ∂((⊤ : SimpleGraph (Fin n)).bondMeasure (p n))) =
        ∫ H : SimpleGraph (Fin n), (H.copyCount G : ℝ)
          ∂SimpleGraph.binomialRandom (Fin n) (p n) := by
    rw [copyCount_bondOpenGraph_eq_comp, ← hmap]
    exact (integral_map hmφ.aemeasurable hmg.aestronglyMeasurable).symm
  have hvar_eq :
      Var[fun ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ);
        (⊤ : SimpleGraph (Fin n)).bondMeasure (p n)] =
        Var[fun H : SimpleGraph (Fin n) ↦ (H.copyCount G : ℝ);
          SimpleGraph.binomialRandom (Fin n) (p n)] := by
    rw [copyCount_bondOpenGraph_eq_comp, ← hmap, variance_map hmg.aemeasurable hmφ.aemeasurable]
  ext ω
  rw [stdRV_def, Function.comp_apply, stdRV_def, hint_eq, hvar_eq,
    congrFun (copyCount_bondOpenGraph_eq_comp G n) ω, Function.comp_apply]

/-- **Necessity half of Ruciński's theorem on `SimpleGraph.binomialRandom` (`G(n, p n)`):**
for any finite simple graph `G` with `G.edgeSet.Nonempty`, if any affine rescaling of
`H ↦ (H.copyCount G : ℝ)` under `SimpleGraph.binomialRandom (Fin n) (p n)` converges in
distribution to `gaussianReal 0 1`, then `n ^ 2 * (1 - p n) → ∞` and
`n * (p n) ^ subgraphDensity G → ∞`. -/
theorem rucinski_binomialRandom_necessity
    {W : Type*} [Finite W] (G : SimpleGraph W) (hG : G.edgeSet.Nonempty)
    (p : ℕ → unitInterval) (m_seq s_seq : ℕ → ℝ)
    (hconv : TendstoInDistribution
      (fun n (H : SimpleGraph (Fin n)) ↦ ((H.copyCount G : ℝ) - m_seq n) / s_seq n)
      atTop id (fun n ↦ SimpleGraph.binomialRandom (Fin n) (p n)) (gaussianReal 0 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G) atTop atTop := by
  refine rucinski_necessity G hG p m_seq s_seq ?_
  have hmφ : ∀ n, Measurable (⊤ : SimpleGraph (Fin n)).bondOpenGraph :=
    fun n ↦ SimpleGraph.measurable_bondOpenGraph ⊤
  have hmeas : ∀ n, Measurable (fun ω ↦
      ((((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ) - m_seq n) / s_seq n) :=
    fun n ↦ (((measurable_copyCount_real G n).comp (hmφ n)).sub measurable_const).div_const _
  refine ⟨fun n ↦ (hmeas n).aemeasurable, aemeasurable_id,
    hconv.tendsto.congr fun n ↦ Subtype.ext ?_⟩
  change Measure.map
      (fun H : SimpleGraph (Fin n) ↦ ((H.copyCount G : ℝ) - m_seq n) / s_seq n)
      (SimpleGraph.binomialRandom (Fin n) (p n)) =
    Measure.map
      (fun ω ↦ ((((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ) - m_seq n) /
        s_seq n)
      ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n))
  have hmap_eq :
      Measure.map (fun H : SimpleGraph (Fin n) ↦ ((H.copyCount G : ℝ) - m_seq n) / s_seq n)
          (SimpleGraph.binomialRandom (Fin n) (p n)) =
        Measure.map
          ((fun H : SimpleGraph (Fin n) ↦ ((H.copyCount G : ℝ) - m_seq n) / s_seq n) ∘
            (⊤ : SimpleGraph (Fin n)).bondOpenGraph)
          ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)) := by
    rw [← SimpleGraph.map_bondOpenGraph_top (Fin n) (p n)]
    exact Measure.map_map
      (((measurable_copyCount_real G n).sub measurable_const).div_const _) (hmφ n)
  exact hmap_eq

/-- **Sufficiency half of Ruciński's theorem on `SimpleGraph.binomialRandom` (`G(n, p n)`):**
for any finite simple graph `G` with `G.edgeSet.Nonempty`, if `n ^ 2 * (1 - p n) → ∞` and
`n * (p n) ^ subgraphDensity G → ∞`, then the standardized copy count of `G` under
`SimpleGraph.binomialRandom (Fin n) (p n)` converges in distribution to `gaussianReal 0 1`. -/
theorem rucinski_binomialRandom_sufficiency
    {W : Type*} [Finite W] (G : SimpleGraph W) (hG : G.edgeSet.Nonempty)
    (p : ℕ → unitInterval)
    (hnq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop)
    (hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G) atTop atTop) :
    TendstoInDistribution
      (fun n ↦ stdRV (fun H : SimpleGraph (Fin n) ↦ (H.copyCount G : ℝ))
        (SimpleGraph.binomialRandom (Fin n) (p n)))
      atTop id (fun n ↦ SimpleGraph.binomialRandom (Fin n) (p n)) (gaussianReal 0 1) := by
  have hsuff := rucinski_sufficiency G hG p hnq hdens
  refine ⟨fun n ↦ (measurable_stdRV (measurable_copyCount_real G n) _).aemeasurable,
    aemeasurable_id, hsuff.tendsto.congr fun n ↦ Subtype.ext ?_⟩
  change Measure.map
      (stdRV (fun ω ↦ (((⊤ : SimpleGraph (Fin n)).bondOpenGraph ω).copyCount G : ℝ))
        ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)))
      ((⊤ : SimpleGraph (Fin n)).bondMeasure (p n)) =
    Measure.map
      (stdRV (fun H : SimpleGraph (Fin n) ↦ (H.copyCount G : ℝ))
        (SimpleGraph.binomialRandom (Fin n) (p n)))
      (SimpleGraph.binomialRandom (Fin n) (p n))
  rw [stdRV_copyCount_bondOpenGraph_eq_comp G p n,
    ← Measure.map_map (measurable_stdRV (measurable_copyCount_real G n) _)
      (SimpleGraph.measurable_bondOpenGraph ⊤),
    SimpleGraph.map_bondOpenGraph_top]

/-- **Ruciński's theorem (`\label{thm:rucinski}`) on `SimpleGraph.binomialRandom` (`G(n, p n)`):**
for any finite simple graph `G` with `G.edgeSet.Nonempty`, the standardized copy count of `G` in
`SimpleGraph.binomialRandom (Fin n) (p n)` converges in distribution to `gaussianReal 0 1` if and
only if `n ^ 2 * (1 - p n) → ∞` and `n * (p n) ^ subgraphDensity G → ∞`. -/
theorem rucinski_binomialRandom_iff
    {W : Type*} [Finite W] (G : SimpleGraph W) (hG : G.edgeSet.Nonempty)
    (p : ℕ → unitInterval) :
    TendstoInDistribution
      (fun n ↦ stdRV (fun H : SimpleGraph (Fin n) ↦ (H.copyCount G : ℝ))
        (SimpleGraph.binomialRandom (Fin n) (p n)))
      atTop id (fun n ↦ SimpleGraph.binomialRandom (Fin n) (p n)) (gaussianReal 0 1) ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop ∧
        Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ subgraphDensity G) atTop atTop :=
  ⟨fun hconv ↦ rucinski_binomialRandom_necessity G hG p
      (fun n ↦ ∫ H : SimpleGraph (Fin n), (H.copyCount G : ℝ)
        ∂SimpleGraph.binomialRandom (Fin n) (p n))
      (fun n ↦ Real.sqrt Var[fun H : SimpleGraph (Fin n) ↦ (H.copyCount G : ℝ);
        SimpleGraph.binomialRandom (Fin n) (p n)])
      hconv,
    fun ⟨hnq, hdens⟩ ↦ rucinski_binomialRandom_sufficiency G hG p hnq hdens⟩

/-- **Joint non-vacuity witness on `SimpleGraph.binomialRandom` (`G(n, p n)`):** for the 3-vertex
graph `G` with edge `{0, 1}` and isolated vertex `2`, `subgraphDensity G = 1 / 2` and the
standardized copy count under `SimpleGraph.binomialRandom (Fin n) (p n)` converges in
distribution to `gaussianReal 0 1` at `p n = (n + 2) ^ (-1 / 2)`. -/
theorem singleEdgeWithIsolated_binomialRandom :
    let G : SimpleGraph (Fin 3) :=
      { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
        symm := ⟨by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
        loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> cases h⟩ }
    let p : ℕ → unitInterval := fun n ↦
      ⟨((n + 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)),
        Real.rpow_nonneg (Nat.cast_nonneg _) _,
        Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast (by omega : 1 ≤ n + 2)) (by norm_num)⟩
    G.edgeSet.Nonempty ∧ (∀ u : Fin 3, ¬ G.Adj 2 u) ∧ subgraphDensity G = 1 / 2 ∧
      TendstoInDistribution
        (fun n ↦ stdRV (fun H : SimpleGraph (Fin n) ↦ (H.copyCount G : ℝ))
          (SimpleGraph.binomialRandom (Fin n) (p n)))
        atTop id (fun n ↦ SimpleGraph.binomialRandom (Fin n) (p n)) (gaussianReal 0 1) := by
  intro G p
  obtain ⟨hG_ne, hiso, hdens_eq, hconv⟩ := singleEdgeWithIsolated_tendstoInDistribution_stdRV
  exact ⟨hG_ne, hiso, hdens_eq, (rucinski_binomialRandom_iff G hG_ne p).mpr
    ((rucinski_iff G hG_ne p).mp hconv)⟩

end RucinskiTheorem

end Papers.arxiv_2111_03526
