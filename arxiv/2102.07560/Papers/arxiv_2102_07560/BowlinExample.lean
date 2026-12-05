module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Rajesh Kannan, Navish Kumar,
   Shivaramakrishna Pragada, "Bounds for the extremal eigenvalues of gain Laplacian matrices",
   arXiv:2102.07560, https://arxiv.org/abs/2102.07560, DOI:
   https://doi.org/10.1016/j.laa.2021.05.009. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07560.LeastEigenvalueBipartite

/-!
# Bowlin `K_{5,15}` Signed Graph Benchmark

Formalizes the deterministic `K_{5,15}` signed complete bipartite graph example and its exact
bound evaluations from Section 6 (`\label{sec:comparison}`, `\label{eq: bipartite-adj}`,
`lines 859–878`, and Table 1 `\label{tab:bipartite-lambda-bounds}`, `lines 909–924`) of
M. Rajesh Kannan, Navish Kumar, and Shivaramakrishna Pragada, *Bounds for the extremal eigenvalues
of gain Laplacian matrices* (`Extremal-eig-lap-03-05.tex`,
`arXiv:2102.07560`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2102.07560»`.

- **Sign matrix, underlying graph, and unit gain**: `bowlinSignMatrix`, `bowlinSignMatrix_def`,
  `bowlinSignMatrix_entry`, `bowlinSignMatrix_neg_count`, `bowlinSignMatrix_pos_count`,
  `bowlinAdj`, `bowlinAdj_def`, `bowlinGraph`, `bowlinGraph_def`,
  `instDecidableRelBowlinGraphAdj`, `bowlinGain`, `bowlinGain_ofAdj`.
- **Bipartition structure and counts**: `bowlinLeft`, `bowlinRight`, `bowlinLeft_card`,
  `bowlinRight_card`, `bowlinLeft_union_bowlinRight`, `bowlinGraph_isBipartiteWith`,
  `bowlinGraph_card_edges`, `bowlinGraph_card_verts`.
- **Exact Table 1 gain and spectral bound evaluations**:
  `bowlinGain_aThetaBip_zero`, `bowlinGain_aThetaBip_neg_pi_div_two`,
  `bowlinGain_chromatic_lin_bound`, `bowlinGain_chromatic_imag_lin_bound`,
  `bowlinGain_bipartiteOptBound_zero`, `bowlinGain_bipartiteOptBound_zero_lt_four`,
  `bowlinGain_bipartiteOptBound_neg_pi_div_two`, `bowlinGain_minLapEigenvalue_le`.

## Source correspondence

Corresponds to `Extremal-eig-lap-03-05.tex`, Section 6
(`\label{sec:comparison}`, `\label{eq: bipartite-adj}`, `lines 859–878`, and Table 1
`\label{tab:bipartite-lambda-bounds}`, `lines 909–924`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_07560

open SimpleGraph SimpleGraph.UnitGain

/-- Exact `5 × 15` integer sign matrix `A` defining the Bowlin `K_{5,15}` signed graph. -/
def bowlinSignMatrix : Fin 5 → Fin 15 → ℤ :=
  ![![1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1],
    ![1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1],
    ![1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1],
    ![1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1],
    ![1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1]]

/-- Definitional expansion of `bowlinSignMatrix`. -/
theorem bowlinSignMatrix_def :
    bowlinSignMatrix =
      ![![1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1],
        ![1, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1],
        ![1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, -1],
        ![1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1],
        ![1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1]] := by rfl

/-- Every entry of `bowlinSignMatrix` is `1` or `-1`. -/
theorem bowlinSignMatrix_entry (i : Fin 5) (j : Fin 15) :
    bowlinSignMatrix i j = 1 ∨ bowlinSignMatrix i j = -1 := by
  revert i j; decide

/-- `bowlinSignMatrix` has exactly `23` entries equal to `-1`. -/
theorem bowlinSignMatrix_neg_count :
    (Finset.univ.filter fun p : Fin 5 × Fin 15 ↦ bowlinSignMatrix p.1 p.2 = -1).card = 23 := by
  decide

/-- `bowlinSignMatrix` has exactly `52` entries equal to `+1`. -/
theorem bowlinSignMatrix_pos_count :
    (Finset.univ.filter fun p : Fin 5 × Fin 15 ↦ bowlinSignMatrix p.1 p.2 = 1).card = 52 := by
  decide

/-- Circle-valued adjacency sign function `Fin 5 → Fin 15 → Circle` of the Bowlin `K_{5,15}`
signed graph. -/
noncomputable def bowlinAdj (i : Fin 5) (j : Fin 15) : Circle :=
  if bowlinSignMatrix i j = -1 then -1 else 1

/-- Definitional expansion of `bowlinAdj`. -/
theorem bowlinAdj_def (i : Fin 5) (j : Fin 15) :
    bowlinAdj i j = if bowlinSignMatrix i j = -1 then -1 else 1 := by rfl

private lemma bowlinAdj_re (i : Fin 5) (j : Fin 15) :
    (bowlinAdj i j : ℂ).re = (bowlinSignMatrix i j : ℝ) := by
  rw [bowlinAdj_def]
  split_ifs with h
  · rw [h]; norm_num
  · rw [(bowlinSignMatrix_entry i j).resolve_right h]; norm_num

private lemma bowlinAdj_im (i : Fin 5) (j : Fin 15) :
    (bowlinAdj i j : ℂ).im = 0 := by
  rw [bowlinAdj_def]
  split_ifs <;> norm_num

/-- Underlying complete bipartite graph `K_{5,15}` on `Fin 5 ⊕ Fin 15` for the Bowlin signed
graph. -/
def bowlinGraph : SimpleGraph (Fin 5 ⊕ Fin 15) :=
  completeBipartiteGraph (Fin 5) (Fin 15)

/-- Definitional expansion of `bowlinGraph`. -/
theorem bowlinGraph_def : bowlinGraph = completeBipartiteGraph (Fin 5) (Fin 15) := by rfl

/-- Decidable adjacency on `bowlinGraph`. -/
instance instDecidableRelBowlinGraphAdj : DecidableRel bowlinGraph.Adj := fun u v ↦
  match u, v with
  | .inl _, .inl _ => isFalse (by simp [bowlinGraph])
  | .inl _, .inr _ => isTrue (by simp [bowlinGraph])
  | .inr _, .inl _ => isTrue (by simp [bowlinGraph])
  | .inr _, .inr _ => isFalse (by simp [bowlinGraph])

/-- The Bowlin `K_{5,15}` signed graph realized as a `UnitGain` on `bowlinGraph`. -/
noncomputable def bowlinGain : bowlinGraph.UnitGain where
  toFun u v _ := match u, v with
    | .inl i, .inr j => bowlinAdj i j
    | .inr j, .inl i => (bowlinAdj i j)⁻¹
    | _, _ => 1
  symm' u v _ := by
    rcases u with i | j <;> rcases v with i' | j'
    · exact inv_one.symm
    · rfl
    · exact (inv_inv (bowlinAdj i' j)).symm
    · exact inv_one.symm

/-- Edge evaluation of `bowlinGain` from `Fin 5` to `Fin 15`. -/
theorem bowlinGain_ofAdj (i : Fin 5) (j : Fin 15) (h : bowlinGraph.Adj (.inl i) (.inr j)) :
    bowlinGain.ofAdj h = bowlinAdj i j := by rfl

/-- Left vertex part (`Fin 5`, size `5`) of `bowlinGraph`. -/
def bowlinLeft : Finset (Fin 5 ⊕ Fin 15) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Right vertex part (`Fin 15`, size `15`) of `bowlinGraph`. -/
def bowlinRight : Finset (Fin 5 ⊕ Fin 15) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

/-- Cardinality `|V₁| = 5` of `bowlinLeft`. -/
theorem bowlinLeft_card : bowlinLeft.card = 5 := by
  simp [bowlinLeft]

/-- Cardinality `|V₂| = 15` of `bowlinRight`. -/
theorem bowlinRight_card : bowlinRight.card = 15 := by
  simp [bowlinRight]

/-- Covering property `bowlinLeft ∪ bowlinRight = Finset.univ`. -/
theorem bowlinLeft_union_bowlinRight : bowlinLeft ∪ bowlinRight = Finset.univ := by
  ext v
  rcases v with i | j <;> simp [bowlinLeft, bowlinRight]

/-- Bipartiteness of `bowlinGraph` on `(bowlinLeft, bowlinRight)`. -/
theorem bowlinGraph_isBipartiteWith :
    bowlinGraph.IsBipartiteWith
      (bowlinLeft : Set (Fin 5 ⊕ Fin 15)) (bowlinRight : Set (Fin 5 ⊕ Fin 15)) := by
  have hl : (bowlinLeft : Set (Fin 5 ⊕ Fin 15)) = Set.range Sum.inl := by
    ext v; simp [bowlinLeft]
  have hr : (bowlinRight : Set (Fin 5 ⊕ Fin 15)) = Set.range Sum.inr := by
    ext v; simp [bowlinRight]
  rw [hl, hr, bowlinGraph_def]
  exact IsBipartiteWith.completeBipartiteGraph (Fin 5) (Fin 15)

/-- Edge count `m = 75` of `bowlinGraph`. -/
theorem bowlinGraph_card_edges : bowlinGraph.edgeFinset.card = 75 := by
  rw [card_edgeFinset_eq_sum_bipartite bowlinGraph_isBipartiteWith]
  decide

/-- Vertex count `n = 20` of `bowlinGraph`. -/
theorem bowlinGraph_card_verts : Fintype.card (Fin 5 ⊕ Fin 15) = 20 := by
  decide

private lemma bowlin_aThetaBip_eq_sum (θ : ℝ) :
    aThetaBip bowlinGain bowlinLeft bowlinRight θ =
      (∑ i : Fin 5, ∑ j : Fin 15,
        (1 - ((bowlinAdj i j : ℂ) * Complex.exp (θ * Complex.I)).re)) / 75 := by
  rw [aThetaBip_def, bowlinGraph_card_edges, Nat.cast_ofNat]
  congr 1

/-- At `θ = 0`, `aThetaBip bowlinGain bowlinLeft bowlinRight 0 = 46 / 75`. -/
theorem bowlinGain_aThetaBip_zero :
    aThetaBip bowlinGain bowlinLeft bowlinRight 0 = 46 / 75 := by
  rw [bowlin_aThetaBip_eq_sum]
  have hsum :
      (∑ i : Fin 5, ∑ j : Fin 15,
        (1 - ((bowlinAdj i j : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)).re)) = 46 := by
    have hre :
        (∑ i : Fin 5, ∑ j : Fin 15,
          (1 - ((bowlinAdj i j : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)).re)) =
        ∑ i : Fin 5, ∑ j : Fin 15, (1 - (bowlinSignMatrix i j : ℝ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [bowlinAdj_re]
    rw [hre]
    exact_mod_cast (by decide : (∑ i : Fin 5, ∑ j : Fin 15, (1 - bowlinSignMatrix i j)) = 46)
  rw [hsum]

/-- At `θ = -π / 2`, `aThetaBip bowlinGain bowlinLeft bowlinRight (-Real.pi / 2) = 1`. -/
theorem bowlinGain_aThetaBip_neg_pi_div_two :
    aThetaBip bowlinGain bowlinLeft bowlinRight (-Real.pi / 2) = 1 := by
  rw [bowlin_aThetaBip_eq_sum]
  have hsum :
      (∑ i : Fin 5, ∑ j : Fin 15,
        (1 - ((bowlinAdj i j : ℂ) * Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I)).re)) = 75 := by
    have h1 : ∀ i j,
        (1 - ((bowlinAdj i j : ℂ) * Complex.exp ((-Real.pi / 2 : ℝ) * Complex.I)).re) = 1 :=
      fun i j ↦ by
        rw [Complex.exp_ofReal_mul_I, Complex.mul_re]
        simp [bowlinAdj_im, neg_div, Real.cos_neg, Real.cos_pi_div_two]
    simp_rw [h1, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  rw [hsum, div_self (by norm_num)]

/-- Linear real-gain chromatic bound `(2m / n) * a(Φ) = 23 / 5` (`4.600`) for the Bowlin graph. -/
theorem bowlinGain_chromatic_lin_bound :
    (2 * (bowlinGraph.edgeFinset.card : ℝ) / (Fintype.card (Fin 5 ⊕ Fin 15) : ℝ)) *
      aThetaBip bowlinGain bowlinLeft bowlinRight 0 = 23 / 5 := by
  rw [bowlinGraph_card_edges, bowlinGraph_card_verts, bowlinGain_aThetaBip_zero]
  norm_num

/-- Linear imaginary-gain bound `(2m / n) * b(Φ) = 15 / 2` (`7.500`) for the Bowlin graph. -/
theorem bowlinGain_chromatic_imag_lin_bound :
    (2 * (bowlinGraph.edgeFinset.card : ℝ) / (Fintype.card (Fin 5 ⊕ Fin 15) : ℝ)) *
      aThetaBip bowlinGain bowlinLeft bowlinRight (-Real.pi / 2) = 15 / 2 := by
  rw [bowlinGraph_card_edges, bowlinGraph_card_verts, bowlinGain_aThetaBip_neg_pi_div_two]
  norm_num

/-- Exact evaluation of `bipartiteOptBound` at `θ = 0` for the Bowlin graph:
`10 - √(2716 / 75)`. -/
theorem bowlinGain_bipartiteOptBound_zero :
    bipartiteOptBound (bowlinGraph.edgeFinset.card : ℝ)
        (Fintype.card (Fin 5 ⊕ Fin 15) : ℝ) (bowlinLeft.card : ℝ) (bowlinRight.card : ℝ)
        (aThetaBip bowlinGain bowlinLeft bowlinRight 0) =
      10 - Real.sqrt (2716 / 75) := by
  rw [bowlinGraph_card_edges, bowlinGraph_card_verts, bowlinLeft_card, bowlinRight_card,
    bowlinGain_aThetaBip_zero, bipartiteOptBound_def]
  push_cast
  have hsqrt :
      Real.sqrt ((20 : ℝ) ^ 2 - 4 * (46 / 75) * (2 - 46 / 75) * 5 * 15) =
        2 * Real.sqrt (2716 / 75) := by
    have harg : (20 : ℝ) ^ 2 - 4 * (46 / 75) * (2 - 46 / 75) * 5 * 15 =
        2 ^ 2 * (2716 / 75) := by norm_num
    rw [harg, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num
  ring

/-- Strict inequality `10 - √(2716 / 75) < 4` (strictly improving on `23 / 5 = 4.6`). -/
theorem bowlinGain_bipartiteOptBound_zero_lt_four :
    (10 : ℝ) - Real.sqrt (2716 / 75) < 4 := by
  have h6 : (6 : ℝ) < Real.sqrt (2716 / 75) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Exact evaluation of `bipartiteOptBound` at `θ = -π / 2` for the Bowlin graph: `5`. -/
theorem bowlinGain_bipartiteOptBound_neg_pi_div_two :
    bipartiteOptBound (bowlinGraph.edgeFinset.card : ℝ)
        (Fintype.card (Fin 5 ⊕ Fin 15) : ℝ) (bowlinLeft.card : ℝ) (bowlinRight.card : ℝ)
        (aThetaBip bowlinGain bowlinLeft bowlinRight (-Real.pi / 2)) = 5 := by
  rw [bowlinGraph_card_edges, bowlinGraph_card_verts, bowlinLeft_card, bowlinRight_card,
    bowlinGain_aThetaBip_neg_pi_div_two]
  push_cast
  rw [show (20 : ℝ) = 5 + 15 by norm_num,
    bipartiteOptBound_a_one_of_le _ (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Certified spectral upper bound `λ₁(bowlinGain) ≤ 10 - √(2716 / 75)` on the Bowlin `K_{5,15}`
signed graph. -/
theorem bowlinGain_minLapEigenvalue_le :
    bowlinGain.minLapEigenvalue ≤ 10 - Real.sqrt (2716 / 75) := by
  have he : bowlinGraph.edgeFinset.Nonempty := by
    rw [← Finset.card_pos, bowlinGraph_card_edges]
    norm_num
  have h := minLapEigenvalue_le_bipartite_opt bowlinGain bowlinGraph_isBipartiteWith
    bowlinLeft_union_bowlinRight he 0
  rwa [bowlinGain_bipartiteOptBound_zero] at h

end Papers.arxiv_2102_07560
