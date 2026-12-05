module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, Renata Del-Vecchio, Lucas
   Portugal, Vilmar Trevisan, "Adjacency energy of hypergraphs", arXiv:2106.07042v1,
   https://arxiv.org/abs/2106.07042, DOI: https://doi.org/10.1016/j.laa.2022.04.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07042.Energy

import Papers.arxiv_2106_07042.CompleteBipartite
import Papers.arxiv_2106_07042.NeverOdd
import Papers.arxiv_2106_07042.UpperBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Determinant-Based Adjacency Energy Lower Bounds for Hypergraphs

Formalization of Section 7 Part 2B (determinant-augmented lower bounds and spectral comparison
remarks) of Cardoso, Del-Vecchio, Portugal, and Trevisan, *Adjacency energy of hypergraphs*
(`arXiv:2106.07042v1`), under standard Lean axioms, establishing the AM-GM determinant lower bound
for squared hypergraph energy together with its exact spectral equality characterization and
isolated-edge matching counterexample to `K_2` uniqueness, the three determinant-augmented lower
bounds in terms of average degree, Zagreb index, and largest adjacency eigenvalue together with the
degree-regularity comparison trichotomy, and the four-part comparison between determinant-free and
determinant-augmented lower bounds including an `8`-vertex, `9`-edge hypergraph counterexample
verified via exact triangular factorization.

## Main declarations

- **Determinant AM-GM lower bound, equality characterization & `2 K_2` counterexample**:
  `Hypergraph.sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_le_energy_sq`,
  `Hypergraph.energy_sq_eq_sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_iff`,
  `Hypergraph.completeUniform_two_two_energy_sq_eq_adjDet_bound`,
  `Hypergraph.HasIsolatedEdges.abs_adjDet_eq_one`,
  `Hypergraph.HasIsolatedEdges.energy_sq_eq_adjDet_bound`,
  `Hypergraph.twoDisjointEdgesFour`, `Hypergraph.twoDisjointEdgesFour_energy_sq_eq_adjDet_bound`,
  `Hypergraph.not_forall_order_eq_two_of_energy_sq_eq_adjDet_bound`.
- **Determinant-augmented energy lower bounds & degree comparison**:
  `Hypergraph.sqrt_order_mul_coRank_sub_one_mul_avgDegree_add_adjDet_le_energy`,
  `Hypergraph.sqrt_coRank_sub_one_sq_div_order_mul_zagrebIndex_add_adjDet_le_energy`,
  `Hypergraph.sqrt_order_div_sub_one_mul_maxEigenvalue_sq_add_adjDet_le_energy`,
  `Hypergraph.avgDegreeDetLowerBound`, `Hypergraph.zagrebDetLowerBound`,
  `Hypergraph.avgDegreeDetLowerBound_le_zagrebDetLowerBound`,
  `Hypergraph.zagrebDetLowerBound_le_avgDegreeDetLowerBound`,
  `Hypergraph.IsRegularOfDegree.avgDegreeDetLowerBound_eq_zagrebDetLowerBound_iff`,
  `Hypergraph.IsRegularOfDegree.avgDegreeDetLowerBound_lt_zagrebDetLowerBound_iff`,
  `Hypergraph.IsRegularOfDegree.zagrebDetLowerBound_lt_avgDegreeDetLowerBound_iff`.
- **Four-part comparison between determinant-free and determinant-augmented bounds**:
  `Hypergraph.adjDet_eq_zero_iff_exists_adjEigenvalues_eq_zero`,
  `Hypergraph.adjDet_eq_zero_iff_eval_charpoly_zero_eq_zero`,
  `Hypergraph.adjDet_bound_le_two_mul_sum_sq_of_exists_zero_eigenvalue`,
  `Hypergraph.adjDet_bound_lt_two_mul_sum_sq_of_exists_zero_eigenvalue`,
  `Hypergraph.avgDegreeDetLowerBound_le_of_exists_zero_eigenvalue`,
  `Hypergraph.avgDegreeDetLowerBound_lt_of_exists_zero_eigenvalue`,
  `Hypergraph.zagrebDetLowerBound_le_of_exists_zero_eigenvalue`,
  `Hypergraph.zagrebDetLowerBound_lt_of_exists_zero_eigenvalue`,
  `Hypergraph.maxEigenvalue_adjDet_bound_le_of_exists_zero_eigenvalue`,
  `Hypergraph.maxEigenvalue_adjDet_bound_lt_of_exists_zero_eigenvalue`,
  `Hypergraph.two_mul_sum_sq_le_adjDet_bound_of_isUniform_two`,
  `Hypergraph.detCounterexampleEight`, `Hypergraph.abs_adjDet_detCounterexampleEight`,
  `Hypergraph.sum_adjEigenvalues_sq_detCounterexampleEight`,
  `Hypergraph.detCounterexampleEight_adjDet_bound_chain`,
  `Hypergraph.not_forall_two_mul_sum_sq_le_adjDet_bound`,
  `Hypergraph.two_mul_sum_sq_le_adjDet_bound_of_maxRank_maxDegree_le`,
  `Hypergraph.two_mul_sum_sq_le_adjDet_bound_of_maxRank_maxDegree_nat_le`,
  `Hypergraph.completeUniform_three_three_adjDet_bound_benchmark`.

## Source correspondence

`Energia_hipergrafos.tex`, `\label{bounds}` (lines 905–995):
- `\label{lema-cota2}` (lines 905–920): AM-GM lower bound
  `E(H)^2 ≥ ∑ λ_i^2 + n(n - 1) |det A|^{2/n}`, exact spectral equality characterization
  `∀ i j, |λ_i| = |λ_j|`, isolated-edge `2`-graph sufficiency, and `twoDisjointEdgesFour` (`2 K_2`)
  counterexample to `n = 2` necessity.
- `\label{cota-inf4}` (lines 925–932), `\label{cota-inf5}` (lines 934–941), `\label{cota-inf6}`
  (lines 943–950), and line 952 comparison (`avgDegreeDetLowerBound` vs `zagrebDetLowerBound` under
  degree ratio conditions and `d`-regularity).
- Comparison Remark (lines 957–991): Part (1) zero-eigenvalue case (lines 960–962), Part (2)
  `2`-uniform graphs with `|det A| ≥ 1` (lines 964–974), Part (3) `8`-vertex, `9`-edge hypergraph
  counterexample `detCounterexampleEight` with `|det A| = 252` and `∑ λ_i^2 = 254` (lines 978–980),
  and Part (4) rank-degree threshold `n ≥ (r - 1) Δ^2 + 1` with `|det A| ≥ 1` (lines 983–989).

## Formalization Notes

- **`\label{lema-cota2}` prose gloss ("that is, if `H` is the graph with one edge and two
  vertices", line 908)**: While `∀ i j, |λ_i| = |λ_j|` is the exact spectral condition for equality
  (`energy_sq_eq_sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_iff`) and holds for `K_2`
  (`completeUniform_two_two_energy_sq_eq_adjDet_bound`), equality also holds for every finite
  `2`-uniform hypergraph with isolated edges and no isolated vertices
  (`HasIsolatedEdges.energy_sq_eq_adjDet_bound`, where every eigenvalue satisfies `|λ_i| = 1`), as
  well as edgeless hypergraphs. We exhibit the `4`-vertex, `2`-edge matching `twoDisjointEdgesFour`
  (`E = {{0, 1}, {2, 3}}`) in `not_forall_order_eq_two_of_energy_sq_eq_adjDet_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial _root_.Matrix

namespace Hypergraph

open _root_.Hypergraph

/-! ### 1. Determinant AM-GM Lower Bound, Equality Characterization & `2 K_2` Witness -/

section DeterminantAMGM

private lemma nat_mul_sub_one_cast_eq_zero {n : ℕ} (hn : n ≤ 1) :
    (n : ℝ) * ((n : ℝ) - 1) = 0 := by
  interval_cases n <;> norm_num

private lemma offDiag_univ_fin_eq_empty {n : ℕ} (hn : n ≤ 1) :
    (Finset.univ : Finset (Fin n)).offDiag = ∅ := by
  rw [← Finset.card_eq_zero, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  interval_cases n <;> rfl

private lemma sq_sum_eq_sum_sq_add_sum_offDiag {n : ℕ} (f : Fin n → ℝ) :
    (∑ i : Fin n, |f i|) ^ 2 = (∑ i : Fin n, f i ^ 2) +
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, |f p.1 * f p.2| := by
  let u : Finset (Fin n) := Finset.univ
  have hprod : (∑ i : Fin n, |f i|) ^ 2 = ∑ p ∈ u ×ˢ u, |f p.1| * |f p.2| := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hprod, ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag u)]
  congr 1
  · have hdiag : ∑ p ∈ u.diag, |f p.1| * |f p.2| = ∑ i : Fin n, |f i| * |f i| :=
      Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ Prod.ext h ((Finset.mem_diag.mp ha).2.symm.trans
          (h.trans (Finset.mem_diag.mp hb).2)))
        (fun i _ ↦ ⟨(i, i), Finset.mem_diag.mpr ⟨Finset.mem_univ i, rfl⟩, rfl⟩)
        (fun p hp ↦ by rw [← (Finset.mem_diag.mp hp).2])
    rw [hdiag]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← sq, sq_abs]
  · exact Finset.sum_congr rfl fun p _ ↦ (abs_mul (f p.1) (f p.2)).symm

private lemma prod_offDiag_fst {n : ℕ} (g : Fin n → ℝ) :
    ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, g p.1 = ∏ i : Fin n, g i ^ (n - 1) := by
  let F : Fin n → Finset (Fin n × Fin n) := fun i ↦ (Finset.univ.erase i).image (Prod.mk i)
  have hoff : (Finset.univ : Finset (Fin n)).offDiag = Finset.univ.biUnion F := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_biUnion, F,
      Finset.mem_image, Finset.mem_erase, Prod.mk.injEq, and_true]
    exact ⟨fun hab ↦ ⟨a, b, hab.symm, rfl, rfl⟩,
      fun ⟨i, j, hji, ha, hb⟩ ↦ ha ▸ hb ▸ Ne.symm hji⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) F :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hij (Prod.mk.inj heq).1.symm
  rw [hoff, Finset.prod_biUnion hdisj]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
  simp

private lemma prod_offDiag_abs_mul {n : ℕ} (f : Fin n → ℝ) :
    ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, |f p.1 * f p.2| =
      |∏ i : Fin n, f i| ^ (2 * (n - 1)) := by
  have hfst := prod_offDiag_fst (fun i ↦ |f i|)
  have hsnd : ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, |f p.2| =
      ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, |f p.1| :=
    Finset.prod_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ let ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp
        Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, let ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp
        Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, p.swap_swap⟩) (fun _ _ ↦ rfl)
  rw [Finset.prod_congr rfl (fun p _ ↦ abs_mul (f p.1) (f p.2)), Finset.prod_mul_distrib, hsnd,
    hfst, Finset.prod_pow, ← pow_add, ← two_mul, Finset.abs_prod]

private lemma card_offDiag_fin_cast {n : ℕ} (hn : 1 ≤ n) :
    (#((Finset.univ : Finset (Fin n)).offDiag) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one,
    Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]

private lemma geom_mean_offDiag_adjEigenvalues {V : Type*} {H : Hypergraph V} (hn : 2 ≤ H.order) :
    ∏ p ∈ (Finset.univ : Finset (Fin H.order)).offDiag,
        |adjEigenvalues H p.1 * adjEigenvalues H p.2| ^
          (((H.order : ℝ) * ((H.order : ℝ) - 1))⁻¹) =
      |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) := by
  have hn_pos : (0 : ℝ) < (H.order : ℝ) := by exact_mod_cast (by omega : 0 < H.order)
  have hn1_pos : (0 : ℝ) < (H.order : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hn
    linarith
  rw [Real.finsetProd_rpow _ _ (fun _ _ ↦ abs_nonneg _), prod_offDiag_abs_mul, ← adjDet_def,
    ← Real.rpow_natCast |adjDet H|, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ H.order), Nat.cast_one]
  field_simp [hn_pos.ne', hn1_pos.ne']

variable {V : Type*}

/-- Determinant AM-GM lower bound on squared hypergraph energy: for every hypergraph `H`,
`∑ i : Fin H.order, adjEigenvalues H i ^ 2 + n (n - 1) |det A(H)|^{2 / n} ≤ E(H)^2`, where
`n = H.order`. -/
theorem sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_le_energy_sq (H : Hypergraph V) :
    ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
      (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) ≤
      energy H ^ 2 := by
  rw [energy_def, sq_sum_eq_sum_sq_add_sum_offDiag]
  rcases le_or_gt H.order 1 with hn1 | hn2
  · rw [nat_mul_sub_one_cast_eq_zero hn1, zero_mul, add_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · let s := (Finset.univ : Finset (Fin H.order)).offDiag
    let N : ℝ := (H.order : ℝ) * ((H.order : ℝ) - 1)
    have hN_pos : 0 < N := by
      have h2 : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hn2
      dsimp only [N]; nlinarith
    have hw_sum : ∑ _p ∈ s, N⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, card_offDiag_fin_cast (by omega)]
      exact mul_inv_cancel₀ hN_pos.ne'
    have hamgm := Real.geom_mean_le_arith_mean_weighted s (fun _ ↦ N⁻¹)
      (fun p ↦ |adjEigenvalues H p.1 * adjEigenvalues H p.2|)
      (fun _ _ ↦ inv_nonneg.mpr hN_pos.le) hw_sum (fun _ _ ↦ abs_nonneg _)
    rw [geom_mean_offDiag_adjEigenvalues hn2, ← Finset.mul_sum] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm hN_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at hmul
    exact add_le_add_right hmul _

/-- Exact spectral characterization of equality in the determinant AM-GM bound:
`E(H)^2 = ∑ i, λ_i(H)^2 + n (n - 1) |det A(H)|^{2 / n}` holds if and only if all adjacency
eigenvalues of `H` have the same absolute value (`∀ i j, |λ_i(H)| = |λ_j(H)|`). -/
theorem energy_sq_eq_sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_iff {H : Hypergraph V} :
    energy H ^ 2 =
      ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
        (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) ↔
      ∀ i j : Fin H.order, |adjEigenvalues H i| = |adjEigenvalues H j| := by
  rw [energy_def, sq_sum_eq_sum_sq_add_sum_offDiag]
  rcases le_or_gt H.order 1 with hn1 | hn2
  · refine ⟨fun _ i j ↦ congrArg (|adjEigenvalues H ·|) (Fin.ext (by omega)), fun _ ↦ ?_⟩
    rw [nat_mul_sub_one_cast_eq_zero hn1, zero_mul, add_zero, offDiag_univ_fin_eq_empty hn1,
      Finset.sum_empty, add_zero]
  · let s := (Finset.univ : Finset (Fin H.order)).offDiag
    let N : ℝ := (H.order : ℝ) * ((H.order : ℝ) - 1)
    let z : Fin H.order × Fin H.order → ℝ := fun p ↦ |adjEigenvalues H p.1 * adjEigenvalues H p.2|
    have hN_pos : 0 < N := by
      have h2 : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hn2
      dsimp only [N]; nlinarith
    have hw_sum : ∑ _p ∈ s, N⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, card_offDiag_fin_cast (by omega)]
      exact mul_inv_cancel₀ hN_pos.ne'
    have hamgm_iff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos s (fun _ ↦ N⁻¹) z
      (fun _ _ ↦ inv_pos.mpr hN_pos) hw_sum (fun _ _ ↦ abs_nonneg _)
    rw [geom_mean_offDiag_adjEigenvalues hn2, ← Finset.mul_sum] at hamgm_iff
    have hlin_iff : (∑ i : Fin H.order, adjEigenvalues H i ^ 2 + ∑ p ∈ s, z p =
        ∑ i : Fin H.order, adjEigenvalues H i ^ 2 + N * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ))) ↔
        |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) = N⁻¹ * ∑ p ∈ s, z p := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [show ∑ p ∈ s, z p = N * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) by linarith,
          ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
      · have h1 : N * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) = N * (N⁻¹ * ∑ p ∈ s, z p) :=
          congrArg (N * ·) h
        rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at h1
        linarith
    rw [hlin_iff, hamgm_iff]
    refine ⟨fun hconst i j ↦ ?_, fun hall p _ q _ ↦ by
      dsimp only [z]; rw [abs_mul, abs_mul, hall p.1 q.1, hall p.2 q.2]⟩
    by_cases hij : i = j
    · subst hij; rfl
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with hn_eq2 | hn3
      · let e0 : Fin H.order := ⟨0, by omega⟩; let e1 : Fin H.order := ⟨1, by omega⟩
        have huniv : (Finset.univ : Finset (Fin H.order)) = {e0, e1} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact (by omega : x.1 = 0 ∨ x.1 = 1).imp Fin.ext Fin.ext
        have h01 : e0 ≠ e1 := fun h ↦ by simpa [e0, e1] using congrArg Fin.val h
        have htr := sum_adjEigenvalues_eq_zero H
        rw [huniv, Finset.sum_pair h01] at htr
        have habs01 : |adjEigenvalues H e0| = |adjEigenvalues H e1| := by
          rw [show adjEigenvalues H e0 = -adjEigenvalues H e1 by linarith, abs_neg]
        rcases (by omega : i.1 = 0 ∨ i.1 = 1) with hi0 | hi1 <;>
          rcases (by omega : j.1 = 0 ∨ j.1 = 1) with hj0 | hj1
        · exact False.elim (hij (Fin.ext (hi0.trans hj0.symm)))
        · rw [show i = e0 from Fin.ext hi0, show j = e1 from Fin.ext hj1, habs01]
        · rw [show i = e1 from Fin.ext hi1, show j = e0 from Fin.ext hj0, habs01]
        · exact False.elim (hij (Fin.ext (hi1.trans hj1.symm)))
      · have hcard : #((Finset.univ.erase i).erase j) = H.order - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < #((Finset.univ.erase i).erase j))
        have hki := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
        have hkj := (Finset.mem_erase.mp hk).1
        have hik : (i, k) ∈ s :=
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ k, hki.symm⟩
        have hjk : (j, k) ∈ s :=
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ k, hkj.symm⟩
        by_cases hk0 : adjEigenvalues H k = 0
        · have hall0 : ∀ m : Fin H.order, adjEigenvalues H m = 0 := fun m ↦ by
            by_contra hm
            have hother : ∀ r ∈ Finset.univ.erase m, adjEigenvalues H r = 0 := fun r hr ↦ by
              have hmr : (m, r) ∈ s := Finset.mem_offDiag.mpr
                ⟨Finset.mem_univ m, Finset.mem_univ r, (Finset.mem_erase.mp hr).1.symm⟩
              have hp0 : |adjEigenvalues H m * adjEigenvalues H r| = 0 := by
                simpa [z, hk0] using hconst (m, r) hmr (i, k) hik
              exact (mul_eq_zero.mp (abs_eq_zero.mp hp0)).resolve_left hm
            have hsum := Finset.add_sum_erase Finset.univ (adjEigenvalues H) (Finset.mem_univ m)
            rw [Finset.sum_eq_zero hother, add_zero, sum_adjEigenvalues_eq_zero H] at hsum
            exact hm hsum
          rw [hall0 i, hall0 j]
        · have heq := hconst (i, k) hik (j, k) hjk
          dsimp only [z] at heq; rw [abs_mul, abs_mul] at heq
          exact mul_right_cancel₀ (abs_ne_zero.mpr hk0) heq

private lemma abs_adjEigenvalues_eq_one_of_hasIsolatedEdges {H : Hypergraph V}
    (hV : V(H).Finite) (hu : H.IsUniform 2) (hiso : HasIsolatedEdges H)
    (hnoiso : ∀ v ∈ V(H), ¬ H.IsIsolated v) (i : Fin H.order) :
    |adjEigenvalues H i| = 1 := by
  classical
  let _ : Fintype V(H) := hV.fintype
  have horth := HasIsolatedEdges.transpose_mul_adjMatrix_eq_one H hu hiso hnoiso
  rw [(isSymm_adjMatrix H).eq] at horth
  let j : Fin (Fintype.card V(H)) := finCongr (card_vertexSet_eq_order hV).symm i
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(H)))
  let v := (isHermitian_adjMatrix H).eigenvectorBasis (e j)
  have hmul : adjMatrix H *ᵥ v.ofLp = adjEigenvalues H i • v.ofLp := by
    have h := (isHermitian_adjMatrix H).mulVec_eigenvectorBasis (e j)
    rw [(isHermitian_adjMatrix H).eigenvalues_apply_equivOfCardEq] at h
    rwa [adjEigenvalues_eq_eigenvalues₀ H]
  have hmul2 : v.ofLp = (adjEigenvalues H i ^ 2) • v.ofLp := by
    calc v.ofLp = (1 : Matrix V(H) V(H) ℝ) *ᵥ v.ofLp := (Matrix.one_mulVec v.ofLp).symm
      _ = (adjMatrix H * adjMatrix H) *ᵥ v.ofLp := by rw [horth]
      _ = adjMatrix H *ᵥ (adjMatrix H *ᵥ v.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (adjEigenvalues H i ^ 2) • v.ofLp := by
        rw [hmul, Matrix.mulVec_smul, hmul, smul_smul, sq]
  have hv_ne : v.ofLp ≠ 0 := fun h0 ↦ by
    have hnorm : ‖v‖ = 1 := (isHermitian_adjMatrix H).eigenvectorBasis.norm_eq_one (e j)
    have hv0 : v = 0 := WithLp.ofLp_injective 2 h0
    rw [hv0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨u, hu_ne⟩ := Function.ne_iff.mp hv_ne
  have hsq : adjEigenvalues H i ^ 2 = 1 := by
    have hu_eq := congrFun hmul2 u
    simp only [Pi.smul_apply, smul_eq_mul] at hu_eq
    exact mul_right_cancel₀ hu_ne (by linarith)
  rwa [← sq_abs, sq_eq_one_iff, or_iff_left (by linarith [abs_nonneg (adjEigenvalues H i)])]
    at hsq

/-- For any finite `2`-uniform hypergraph `H` with isolated edges and no isolated vertices, the
adjacency matrix has determinant of absolute value `1` (`|adjDet H| = 1`). -/
theorem HasIsolatedEdges.abs_adjDet_eq_one {H : Hypergraph V} (hV : V(H).Finite)
    (hu : H.IsUniform 2) (hiso : HasIsolatedEdges H) (hnoiso : ∀ v ∈ V(H), ¬ H.IsIsolated v) :
    |adjDet H| = 1 := by
  rw [adjDet_def, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ ↦
    abs_adjEigenvalues_eq_one_of_hasIsolatedEdges hV hu hiso hnoiso i

/-- Every finite `2`-uniform hypergraph `H` with isolated edges and no isolated vertices attains
equality in the determinant AM-GM lower bound. -/
theorem HasIsolatedEdges.energy_sq_eq_adjDet_bound {H : Hypergraph V} (hV : V(H).Finite)
    (hu : H.IsUniform 2) (hiso : HasIsolatedEdges H) (hnoiso : ∀ v ∈ V(H), ¬ H.IsIsolated v) :
    energy H ^ 2 =
      ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
        (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) := by
  rw [energy_sq_eq_sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_iff]
  intro i j
  rw [abs_adjEigenvalues_eq_one_of_hasIsolatedEdges hV hu hiso hnoiso i,
    abs_adjEigenvalues_eq_one_of_hasIsolatedEdges hV hu hiso hnoiso j]

/-- The single-edge `2`-uniform graph `completeUniform 2 2` (`K_2`, with two vertices and one edge)
attains equality in the determinant AM-GM lower bound. -/
theorem completeUniform_two_two_energy_sq_eq_adjDet_bound :
    energy (completeUniform 2 2) ^ 2 =
      ∑ i : Fin (completeUniform 2 2).order, adjEigenvalues (completeUniform 2 2) i ^ 2 +
        ((completeUniform 2 2).order : ℝ) * (((completeUniform 2 2).order : ℝ) - 1) *
          |adjDet (completeUniform 2 2)| ^ ((2 : ℝ) / ((completeUniform 2 2).order : ℝ)) := by
  have hiso : HasIsolatedEdges (completeUniform 2 2) := fun e₁ he₁ e₂ he₂ hne ↦ by
    have h1 : e₁ = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by rw [mem_completeUniform_edgeSet_iff.mp he₁]; simp)
    have h2 : e₂ = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by rw [mem_completeUniform_edgeSet_iff.mp he₂]; simp)
    exact False.elim (hne (h1.trans h2.symm))
  have hnoiso : ∀ v ∈ V(completeUniform 2 2), ¬ (completeUniform 2 2).IsIsolated v :=
    fun v _ hiso_v ↦ by
      have hdeg0 := ((completeUniform 2 2).degree_eq_zero_iff_isIsolated
        ((completeUniform 2 2).finite_incEdges (Set.toFinite _) v)).mpr hiso_v
      have hv_mem : v ∈ (Set.univ : Set (Fin 2)) := trivial
      have hpos := (completeUniform 2 2).degree_pos_of_mem_edge (Set.toFinite _)
        (by simp) hv_mem
      omega
  exact hiso.energy_sq_eq_adjDet_bound (Set.toFinite _) (isUniform_completeUniform 2 2) hnoiso

/-- The `4`-vertex, `2`-edge matching `2 K_2` on `Fin 4` with edge set `{{0, 1}, {2, 3}}`. -/
def twoDisjointEdgesFour : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {2, 3}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma twoDisjointEdgesFour_def :
    twoDisjointEdgesFour = ⟨Set.univ, {{0, 1}, {2, 3}}, fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp] theorem twoDisjointEdgesFour_vertexSet : V(twoDisjointEdgesFour) = Set.univ := rfl

@[simp] theorem twoDisjointEdgesFour_edgeSet : E(twoDisjointEdgesFour) = {{0, 1}, {2, 3}} := rfl

@[simp] theorem twoDisjointEdgesFour_order : twoDisjointEdgesFour.order = 4 := by simp [order_def]

/-- `twoDisjointEdgesFour` has `2` hyperedges. -/
theorem twoDisjointEdgesFour_size : twoDisjointEdgesFour.size = 2 := by
  have hne : ({0, 1} : Set (Fin 4)) ≠ {2, 3} := fun h ↦ by
    have h0 : (0 : Fin 4) ∈ ({2, 3} : Set (Fin 4)) := h ▸ by simp
    simp at h0
  rw [size_def, twoDisjointEdgesFour_edgeSet, Set.ncard_pair hne]

/-- `twoDisjointEdgesFour` is `2`-uniform. -/
theorem isUniform_twoDisjointEdgesFour : twoDisjointEdgesFour.IsUniform 2 := by
  rintro e (rfl | rfl) <;> exact ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩

/-- `twoDisjointEdgesFour` has isolated (pairwise disjoint) edges. -/
theorem hasIsolatedEdges_twoDisjointEdgesFour : HasIsolatedEdges twoDisjointEdgesFour := by
  rintro e₁ (rfl | rfl) e₂ (rfl | rfl) hne
  · exact False.elim (hne rfl)
  · rw [Set.disjoint_left]; rintro x (rfl | rfl) <;> decide
  · rw [Set.disjoint_left]; rintro x (rfl | rfl) <;> decide
  · exact False.elim (hne rfl)

/-- Every vertex of `twoDisjointEdgesFour` is non-isolated. -/
theorem not_isIsolated_twoDisjointEdgesFour :
    ∀ v ∈ V(twoDisjointEdgesFour), ¬ twoDisjointEdgesFour.IsIsolated v := by
  intro v _ hiso_v
  have hdeg0 := (twoDisjointEdgesFour.degree_eq_zero_iff_isIsolated
    (twoDisjointEdgesFour.finite_incEdges (Set.toFinite _) v)).mpr hiso_v
  fin_cases v <;> [
    exact absurd hdeg0 (twoDisjointEdgesFour.degree_pos_of_mem_edge (Set.toFinite _)
      (e := {0, 1}) (by simp) (by simp)).ne';
    exact absurd hdeg0 (twoDisjointEdgesFour.degree_pos_of_mem_edge (Set.toFinite _)
      (e := {0, 1}) (by simp) (by simp)).ne';
    exact absurd hdeg0 (twoDisjointEdgesFour.degree_pos_of_mem_edge (Set.toFinite _)
      (e := {2, 3}) (by simp) (by simp)).ne';
    exact absurd hdeg0 (twoDisjointEdgesFour.degree_pos_of_mem_edge (Set.toFinite _)
      (e := {2, 3}) (by simp) (by simp)).ne']

/-- `twoDisjointEdgesFour` has adjacency energy `4`. -/
theorem twoDisjointEdgesFour_energy : energy twoDisjointEdgesFour = 4 := by
  rw [hasIsolatedEdges_twoDisjointEdgesFour.energy_eq_order (Set.toFinite _)
    isUniform_twoDisjointEdgesFour not_isIsolated_twoDisjointEdgesFour, twoDisjointEdgesFour_order]
  norm_num

/-- `twoDisjointEdgesFour` has `|adjDet| = 1`. -/
theorem abs_adjDet_twoDisjointEdgesFour : |adjDet twoDisjointEdgesFour| = 1 :=
  hasIsolatedEdges_twoDisjointEdgesFour.abs_adjDet_eq_one (Set.toFinite _)
    isUniform_twoDisjointEdgesFour not_isIsolated_twoDisjointEdgesFour

/-- `twoDisjointEdgesFour` (`order = 4`, `size = 2`) attains equality in the determinant AM-GM lower
bound (`4^2 = 4 + 4 * 3 * 1`). -/
theorem twoDisjointEdgesFour_energy_sq_eq_adjDet_bound :
    energy twoDisjointEdgesFour ^ 2 =
      ∑ i : Fin twoDisjointEdgesFour.order, adjEigenvalues twoDisjointEdgesFour i ^ 2 +
        (twoDisjointEdgesFour.order : ℝ) * ((twoDisjointEdgesFour.order : ℝ) - 1) *
          |adjDet twoDisjointEdgesFour| ^ ((2 : ℝ) / (twoDisjointEdgesFour.order : ℝ)) :=
  hasIsolatedEdges_twoDisjointEdgesFour.energy_sq_eq_adjDet_bound (Set.toFinite _)
    isUniform_twoDisjointEdgesFour not_isIsolated_twoDisjointEdgesFour

/-- Disproof that equality in the determinant AM-GM lower bound on nonempty `2`-uniform hypergraphs
without isolated vertices forces `H.order = 2` (witnessed on `twoDisjointEdgesFour`). -/
theorem not_forall_order_eq_two_of_energy_sq_eq_adjDet_bound :
    ¬ ∀ (n : ℕ) (H : Hypergraph (Fin n)),
      E(H).Nonempty → H.IsUniform 2 → (∀ v ∈ V(H), ¬ H.IsIsolated v) →
      energy H ^ 2 =
        ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
          (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) →
      H.order = 2 := by
  intro hall
  have h4 := hall 4 twoDisjointEdgesFour ⟨{0, 1}, by simp⟩ isUniform_twoDisjointEdgesFour
    not_isIsolated_twoDisjointEdgesFour twoDisjointEdgesFour_energy_sq_eq_adjDet_bound
  rw [twoDisjointEdgesFour_order] at h4; omega

end DeterminantAMGM

/-! ### 2. Determinant-Augmented Energy Lower Bounds & Degree-Regularity Comparison -/

section DeterminantLowerBounds

variable {V : Type*}

/-- Determinant-augmented lower bound on hypergraph energy in terms of order, co-rank, and average
degree: for any hypergraph `H` with finite `V(H)`,
`√(n (s - 1) d(H) + n (n - 1) |det A(H)|^{2 / n}) ≤ E(H)`. -/
theorem sqrt_order_mul_coRank_sub_one_mul_avgDegree_add_adjDet_le_energy {H : Hypergraph V}
    (hV : V(H).Finite) :
    Real.sqrt ((H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H +
      (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ))) ≤
      energy H := by
  rw [← Real.sqrt_sq (energy_nonneg H)]
  exact Real.sqrt_le_sqrt ((add_le_add_left
    (order_mul_coRank_sub_one_mul_avgDegree_le_sum_adjEigenvalues_sq hV) _).trans
    (sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_le_energy_sq H))

/-- Determinant-augmented lower bound on hypergraph energy in terms of co-rank, order, and Zagreb
index: for any hypergraph `H` with finite `V(H)` and nonempty hyperedges (`H.HasNonemptyEdges`),
`√(((s - 1)^2 / n) Z(H) + n (n - 1) |det A(H)|^{2 / n}) ≤ E(H)`. -/
theorem sqrt_coRank_sub_one_sq_div_order_mul_zagrebIndex_add_adjDet_le_energy {H : Hypergraph V}
    (hV : V(H).Finite) (hne : H.HasNonemptyEdges) :
    Real.sqrt (((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) +
      (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ))) ≤
      energy H := by
  rw [← Real.sqrt_sq (energy_nonneg H)]
  exact Real.sqrt_le_sqrt ((add_le_add_left
    (coRank_sub_one_sq_div_order_mul_zagrebIndex_le_sum_adjEigenvalues_sq hV hne) _).trans
    (sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_le_energy_sq H))

/-- Determinant-augmented lower bound on hypergraph energy in terms of order and largest adjacency
eigenvalue: for any hypergraph `H`,
`√((n / (n - 1)) λ_1(H)^2 + n (n - 1) |det A(H)|^{2 / n}) ≤ E(H)`. -/
theorem sqrt_order_div_sub_one_mul_maxEigenvalue_sq_add_adjDet_le_energy (H : Hypergraph V) :
    Real.sqrt ((H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 +
      (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ))) ≤
      energy H := by
  rw [← Real.sqrt_sq (energy_nonneg H)]
  exact Real.sqrt_le_sqrt ((add_le_add_left
    (order_div_order_sub_one_mul_maxEigenvalue_sq_le_sum_adjEigenvalues_sq H) _).trans
    (sum_adjEigenvalues_sq_add_mul_abs_adjDet_rpow_le_energy_sq H))

/-- The determinant-augmented average-degree lower bound
`√(n (s - 1) d(H) + n (n - 1) |det A(H)|^{2 / n})` on hypergraph energy. -/
noncomputable def avgDegreeDetLowerBound (H : Hypergraph V) : ℝ :=
  Real.sqrt ((H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H +
    (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)))

lemma avgDegreeDetLowerBound_def (H : Hypergraph V) :
    avgDegreeDetLowerBound H =
      Real.sqrt ((H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H +
        (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ))) := rfl

/-- `avgDegreeDetLowerBound H` is nonnegative. -/
theorem avgDegreeDetLowerBound_nonneg (H : Hypergraph V) : 0 ≤ avgDegreeDetLowerBound H :=
  Real.sqrt_nonneg _

/-- On any hypergraph `H` with finite `V(H)`, `avgDegreeDetLowerBound H ≤ energy H`. -/
theorem avgDegreeDetLowerBound_le_energy {H : Hypergraph V} (hV : V(H).Finite) :
    avgDegreeDetLowerBound H ≤ energy H :=
  sqrt_order_mul_coRank_sub_one_mul_avgDegree_add_adjDet_le_energy hV

/-- The determinant-augmented Zagreb-index lower bound
`√(((s - 1)^2 / n) Z(H) + n (n - 1) |det A(H)|^{2 / n})` on hypergraph energy. -/
noncomputable def zagrebDetLowerBound (H : Hypergraph V) : ℝ :=
  Real.sqrt (((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) +
    (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)))

lemma zagrebDetLowerBound_def (H : Hypergraph V) :
    zagrebDetLowerBound H =
      Real.sqrt (((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) +
        (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ))) := rfl

/-- `zagrebDetLowerBound H` is nonnegative. -/
theorem zagrebDetLowerBound_nonneg (H : Hypergraph V) : 0 ≤ zagrebDetLowerBound H :=
  Real.sqrt_nonneg _

/-- On any hypergraph `H` with finite `V(H)` and nonempty hyperedges,
`zagrebDetLowerBound H ≤ energy H`. -/
theorem zagrebDetLowerBound_le_energy {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) :
    zagrebDetLowerBound H ≤ energy H :=
  sqrt_coRank_sub_one_sq_div_order_mul_zagrebIndex_add_adjDet_le_energy hV hne

private lemma avgDegree_mem_Icc_minDegree_maxDegree {H : Hypergraph V} (hV : V(H).Finite)
    (hVne : V(H).Nonempty) :
    (H.minDegree : ℝ) ≤ avgDegree H ∧ avgDegree H ≤ (H.maxDegree : ℝ) := by
  have hn_pos : (0 : ℝ) < (H.order : ℝ) := by exact_mod_cast (Set.ncard_pos hV).mpr hVne
  have hcard : (#hV.toFinset : ℝ) = (H.order : ℝ) := by
    rw [order_def, Set.ncard_eq_toFinset_card V(H) hV]
  rw [avgDegree_eq_sum_div hV]
  refine ⟨(le_div_iff₀ hn_pos).mpr ?_, (div_le_iff₀ hn_pos).mpr ?_⟩
  · rw [mul_comm, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv ↦ by
      exact_mod_cast H.minDegree_le_degree (hV.mem_toFinset.mp hv)
  · rw [mul_comm, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv ↦ by
      exact_mod_cast H.degree_le_maxDegree hV (hV.mem_toFinset.mp hv)

private lemma zagrebIndex_mem_Icc_minDegree_maxDegree {H : Hypergraph V} (hV : V(H).Finite) :
    H.order * H.minDegree ^ 2 ≤ zagrebIndex H ∧ zagrebIndex H ≤ H.order * H.maxDegree ^ 2 := by
  rw [zagrebIndex_eq_sum hV]
  have hcard : #hV.toFinset = H.order := by rw [order_def, Set.ncard_eq_toFinset_card V(H) hV]
  refine ⟨?_, ?_⟩ <;> rw [← hcard, ← smul_eq_mul, ← Finset.sum_const]
  · exact Finset.sum_le_sum fun v hv ↦
      Nat.pow_le_pow_left (H.minDegree_le_degree (hV.mem_toFinset.mp hv)) 2
  · exact Finset.sum_le_sum fun v hv ↦
      Nat.pow_le_pow_left (H.degree_le_maxDegree hV (hV.mem_toFinset.mp hv)) 2

/-- Comparison between `avgDegreeDetLowerBound` and `zagrebDetLowerBound`: when `V(H)` is finite,
`2 ≤ coRank H`, `0 < H.maxDegree`, and `n / (s - 1) ≤ δ^2 / Δ`, the Zagreb-index determinant bound
dominates (`avgDegreeDetLowerBound H ≤ zagrebDetLowerBound H`). -/
theorem avgDegreeDetLowerBound_le_zagrebDetLowerBound {H : Hypergraph V} (hV : V(H).Finite)
    (hs : 2 ≤ coRank H) (hΔ : 0 < H.maxDegree)
    (hcond : (H.order : ℝ) / ((coRank H : ℝ) - 1) ≤ (H.minDegree : ℝ) ^ 2 / (H.maxDegree : ℝ)) :
    avgDegreeDetLowerBound H ≤ zagrebDetLowerBound H := by
  have hVne : V(H).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [maxDegree_def, hemp] at hΔ
  have hn_pos : (0 : ℝ) < (H.order : ℝ) := by exact_mod_cast (Set.ncard_pos hV).mpr hVne
  have hs_pos : (0 : ℝ) < (coRank H : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (coRank H : ℝ) := by exact_mod_cast hs
    linarith
  have hΔ_pos : (0 : ℝ) < (H.maxDegree : ℝ) := Nat.cast_pos.mpr hΔ
  have havg := (avgDegree_mem_Icc_minDegree_maxDegree hV hVne).2
  have hzag : (H.order : ℝ) * (H.minDegree : ℝ) ^ 2 ≤ (zagrebIndex H : ℝ) := by
    exact_mod_cast (zagrebIndex_mem_Icc_minDegree_maxDegree hV).1
  have hcross := (div_le_div_iff₀ hs_pos hΔ_pos).mp hcond
  rw [avgDegreeDetLowerBound_def, zagrebDetLowerBound_def]
  refine Real.sqrt_le_sqrt (add_le_add_left ?_ _)
  have h1 := mul_le_mul_of_nonneg_left havg (mul_nonneg hn_pos.le hs_pos.le)
  have h2 : (H.order : ℝ) * ((coRank H : ℝ) - 1) * (H.maxDegree : ℝ) ≤
      ((coRank H : ℝ) - 1) ^ 2 * (H.minDegree : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hcross hs_pos.le]
  have h3 := mul_le_mul_of_nonneg_left hzag (div_nonneg (sq_nonneg ((coRank H : ℝ) - 1)) hn_pos.le)
  rw [show ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * ((H.order : ℝ) * (H.minDegree : ℝ) ^ 2) =
    ((coRank H : ℝ) - 1) ^ 2 * (H.minDegree : ℝ) ^ 2 by field_simp [hn_pos.ne']] at h3
  exact h1.trans (h2.trans h3)

/-- Reverse comparison between `zagrebDetLowerBound` and `avgDegreeDetLowerBound`: when `V(H)` is
finite, `2 ≤ coRank H`, `0 < H.minDegree`, and `Δ^2 / δ ≤ n / (s - 1)`, the average-degree
determinant bound dominates (`zagrebDetLowerBound H ≤ avgDegreeDetLowerBound H`). -/
theorem zagrebDetLowerBound_le_avgDegreeDetLowerBound {H : Hypergraph V} (hV : V(H).Finite)
    (hs : 2 ≤ coRank H) (hδ : 0 < H.minDegree)
    (hcond : (H.maxDegree : ℝ) ^ 2 / (H.minDegree : ℝ) ≤ (H.order : ℝ) / ((coRank H : ℝ) - 1)) :
    zagrebDetLowerBound H ≤ avgDegreeDetLowerBound H := by
  have hVne : V(H).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [minDegree_def, hemp] at hδ
  have hn_pos : (0 : ℝ) < (H.order : ℝ) := by exact_mod_cast (Set.ncard_pos hV).mpr hVne
  have hs_pos : (0 : ℝ) < (coRank H : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (coRank H : ℝ) := by exact_mod_cast hs
    linarith
  have hδ_pos : (0 : ℝ) < (H.minDegree : ℝ) := Nat.cast_pos.mpr hδ
  have havg := (avgDegree_mem_Icc_minDegree_maxDegree hV hVne).1
  have hzag : (zagrebIndex H : ℝ) ≤ (H.order : ℝ) * (H.maxDegree : ℝ) ^ 2 := by
    exact_mod_cast (zagrebIndex_mem_Icc_minDegree_maxDegree hV).2
  have hcross := (div_le_div_iff₀ hδ_pos hs_pos).mp hcond
  rw [zagrebDetLowerBound_def, avgDegreeDetLowerBound_def]
  refine Real.sqrt_le_sqrt (add_le_add_left ?_ _)
  have h1 := mul_le_mul_of_nonneg_left hzag (div_nonneg (sq_nonneg ((coRank H : ℝ) - 1)) hn_pos.le)
  rw [show ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * ((H.order : ℝ) * (H.maxDegree : ℝ) ^ 2) =
    ((coRank H : ℝ) - 1) ^ 2 * (H.maxDegree : ℝ) ^ 2 by field_simp [hn_pos.ne']] at h1
  have h2 : ((coRank H : ℝ) - 1) ^ 2 * (H.maxDegree : ℝ) ^ 2 ≤
      (H.order : ℝ) * ((coRank H : ℝ) - 1) * (H.minDegree : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hcross hs_pos.le]
  have h3 := mul_le_mul_of_nonneg_left havg (mul_nonneg hn_pos.le hs_pos.le)
  exact h1.trans (h2.trans h3)

private lemma mul_abs_adjDet_rpow_nonneg (H : Hypergraph V) :
    0 ≤ (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) := by
  rcases le_or_gt H.order 1 with hn1 | hn2
  · rw [nat_mul_sub_one_cast_eq_zero hn1, zero_mul]
  · have h2 : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hn2
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg (abs_nonneg _) _)

private lemma regular_det_radicands {H : Hypergraph V} {d : ℕ} (hV : V(H).Finite)
    (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) (hreg : H.IsRegularOfDegree d) :
    let D := (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ))
    0 < (coRank H : ℝ) - 1 ∧ 0 < ((coRank H : ℝ) - 1) * (d : ℝ) ∧
      0 ≤ (H.order : ℝ) * ((coRank H : ℝ) - 1) * (d : ℝ) + D ∧
      0 ≤ ((coRank H : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 + D ∧
      avgDegreeDetLowerBound H = Real.sqrt ((H.order : ℝ) * ((coRank H : ℝ) - 1) * (d : ℝ) + D) ∧
      zagrebDetLowerBound H = Real.sqrt (((coRank H : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 + D) := by
  intro D
  obtain ⟨e₀, he₀⟩ := hne
  have he2 := hE e₀ he₀
  obtain ⟨v₀, hv₀⟩ := (Set.ncard_pos (H.finite_of_mem_edgeSet hV he₀)).mp (by omega)
  have hv₀V := H.mem_vertexSet_of_mem_edgeSet he₀ hv₀
  have hd_pos : (0 : ℝ) < (d : ℝ) :=
    Nat.cast_pos.mpr (hreg v₀ hv₀V ▸ H.degree_pos_of_mem_edge hV he₀ hv₀)
  have hn_pos : (0 : ℝ) < (H.order : ℝ) := by
    exact_mod_cast (Set.ncard_pos hV).mpr ⟨v₀, hv₀V⟩
  have hs_pos : (0 : ℝ) < (coRank H : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (coRank H : ℝ) := by exact_mod_cast le_coRank_of_forall ⟨e₀, he₀⟩ hE
    linarith
  have hD : 0 ≤ D := mul_abs_adjDet_rpow_nonneg H
  refine ⟨hs_pos, mul_pos hs_pos hd_pos, by positivity, by positivity, ?_, ?_⟩
  · rw [avgDegreeDetLowerBound_def, IsRegularOfDegree.avgDegree_eq hV ⟨v₀, hv₀V⟩ hreg]
  · rw [zagrebDetLowerBound_def, IsRegularOfDegree.zagrebIndex_eq hV hreg, Nat.cast_mul,
      Nat.cast_pow,
      show ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * ((H.order : ℝ) * (d : ℝ) ^ 2) =
        ((coRank H : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 by field_simp [hn_pos.ne']]

/-- Regular-hypergraph equality criterion between `avgDegreeDetLowerBound` and
`zagrebDetLowerBound`: on a finite nonempty `d`-regular hypergraph with `∀ e ∈ E(H), 2 ≤ e.ncard`,
the two determinant-augmented bounds coincide if and only if `d = n / (s - 1)`. -/
theorem IsRegularOfDegree.avgDegreeDetLowerBound_eq_zagrebDetLowerBound_iff {H : Hypergraph V}
    {d : ℕ} (hV : V(H).Finite) (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (hreg : H.IsRegularOfDegree d) :
    avgDegreeDetLowerBound H = zagrebDetLowerBound H ↔
      (d : ℝ) = (H.order : ℝ) / ((coRank H : ℝ) - 1) := by
  obtain ⟨hs_pos, hfac, hR1, hR2, havg_eq, hzag_eq⟩ := regular_det_radicands hV hne hE hreg
  rw [havg_eq, hzag_eq, Real.sqrt_inj hR1 hR2, eq_div_iff hs_pos.ne']
  refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith⟩
  have hsub : ((coRank H : ℝ) - 1) * (d : ℝ) *
      ((d : ℝ) * ((coRank H : ℝ) - 1) - (H.order : ℝ)) = 0 := by linarith
  exact (mul_eq_zero.mp hsub).elim (fun h0 ↦ False.elim (hfac.ne' h0)) fun hdiff ↦ by linarith

/-- Regular-hypergraph strict comparison `avgDegreeDetLowerBound < zagrebDetLowerBound`: on a
finite nonempty `d`-regular hypergraph with `∀ e ∈ E(H), 2 ≤ e.ncard`, the Zagreb-index determinant
bound is strictly sharper if and only if `n / (s - 1) < d`. -/
theorem IsRegularOfDegree.avgDegreeDetLowerBound_lt_zagrebDetLowerBound_iff {H : Hypergraph V}
    {d : ℕ} (hV : V(H).Finite) (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (hreg : H.IsRegularOfDegree d) :
    avgDegreeDetLowerBound H < zagrebDetLowerBound H ↔
      (H.order : ℝ) / ((coRank H : ℝ) - 1) < (d : ℝ) := by
  obtain ⟨hs_pos, hfac, hR1, -, havg_eq, hzag_eq⟩ := regular_det_radicands hV hne hE hreg
  rw [havg_eq, hzag_eq, Real.sqrt_lt_sqrt_iff hR1, div_lt_iff₀ hs_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith [mul_pos hfac (sub_pos.mpr h)]⟩
  have hpos : 0 < ((coRank H : ℝ) - 1) * (d : ℝ) *
      ((d : ℝ) * ((coRank H : ℝ) - 1) - (H.order : ℝ)) := by linarith
  nlinarith

/-- Regular-hypergraph strict comparison `zagrebDetLowerBound < avgDegreeDetLowerBound`: on a
finite nonempty `d`-regular hypergraph with `∀ e ∈ E(H), 2 ≤ e.ncard`, the average-degree
determinant bound is strictly sharper if and only if `d < n / (s - 1)`. -/
theorem IsRegularOfDegree.zagrebDetLowerBound_lt_avgDegreeDetLowerBound_iff {H : Hypergraph V}
    {d : ℕ} (hV : V(H).Finite) (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (hreg : H.IsRegularOfDegree d) :
    zagrebDetLowerBound H < avgDegreeDetLowerBound H ↔
      (d : ℝ) < (H.order : ℝ) / ((coRank H : ℝ) - 1) := by
  obtain ⟨hs_pos, hfac, -, hR2, havg_eq, hzag_eq⟩ := regular_det_radicands hV hne hE hreg
  rw [havg_eq, hzag_eq, Real.sqrt_lt_sqrt_iff hR2, lt_div_iff₀ hs_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ by nlinarith [mul_pos hfac (sub_pos.mpr h)]⟩
  have hpos : 0 < ((coRank H : ℝ) - 1) * (d : ℝ) *
      ((H.order : ℝ) - (d : ℝ) * ((coRank H : ℝ) - 1)) := by linarith
  nlinarith

end DeterminantLowerBounds

/-! ### 3. Comparison Remark Parts (1), (2), and (4) -/

section ComparisonPartsOneTwoFour

variable {V : Type*}

/-- `adjDet H = 0` if and only if `0` occurs among the adjacency eigenvalues `adjEigenvalues H`. -/
theorem adjDet_eq_zero_iff_exists_adjEigenvalues_eq_zero (H : Hypergraph V) :
    adjDet H = 0 ↔ ∃ i : Fin H.order, adjEigenvalues H i = 0 := by
  rw [adjDet_def, Finset.prod_eq_zero_iff]; simp

/-- `adjDet H = 0` if and only if `0` is a root of the characteristic polynomial `charpoly H`. -/
theorem adjDet_eq_zero_iff_eval_charpoly_zero_eq_zero (H : Hypergraph V) :
    adjDet H = 0 ↔ (charpoly H).eval 0 = 0 := by
  rw [adjDet_eq_zero_iff_exists_adjEigenvalues_eq_zero H, charpoly_eq_prod_adjEigenvalues H,
    Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp

private lemma mul_abs_adjDet_rpow_eq_zero_of_exists_zero_eigenvalue {H : Hypergraph V}
    (h0 : ∃ i : Fin H.order, adjEigenvalues H i = 0) :
    (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) = 0 := by
  have hdet0 : adjDet H = 0 := (adjDet_eq_zero_iff_exists_adjEigenvalues_eq_zero H).mpr h0
  rcases le_or_gt H.order 1 with hn1 | hn2
  · rw [nat_mul_sub_one_cast_eq_zero hn1, zero_mul]
  · have hn_pos : (0 : ℝ) < (H.order : ℝ) := by exact_mod_cast (by omega : 0 < H.order)
    rw [hdet0, abs_zero, Real.zero_rpow (div_ne_zero two_ne_zero hn_pos.ne'), mul_zero]

private lemma sum_adjEigenvalues_sq_pos_of_nonempty {H : Hypergraph V} (hV : V(H).Finite)
    (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    0 < ∑ i : Fin H.order, adjEigenvalues H i ^ 2 := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦ hne.ne_empty ?_
  have hall0 : ∀ i : Fin H.order, adjEigenvalues H i = 0 := fun i ↦
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sq_nonneg (adjEigenvalues H j)).mp h0.symm i (Finset.mem_univ i))
  exact (energy_eq_zero_iff_edgeSet_eq_empty hV hE).mp (by simp [energy_def, hall0])

/-- Comparison Part (1): if `H` has `0` as an adjacency eigenvalue, the determinant AM-GM lower
bound is at most `2 * ∑ i, λ_i(H)^2`. -/
theorem adjDet_bound_le_two_mul_sum_sq_of_exists_zero_eigenvalue {H : Hypergraph V}
    (h0 : ∃ i : Fin H.order, adjEigenvalues H i = 0) :
    ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
      (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) ≤
      2 * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 := by
  rw [mul_abs_adjDet_rpow_eq_zero_of_exists_zero_eigenvalue h0, add_zero]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (adjEigenvalues H i)]

/-- Characteristic-polynomial formulation of Comparison Part (1): if `(charpoly H).eval 0 = 0`, the
determinant AM-GM lower bound is at most `2 * ∑ i, λ_i(H)^2`. -/
theorem adjDet_bound_le_two_mul_sum_sq_of_eval_charpoly_zero {H : Hypergraph V}
    (h0 : (charpoly H).eval 0 = 0) :
    ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
      (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) ≤
      2 * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 :=
  adjDet_bound_le_two_mul_sum_sq_of_exists_zero_eigenvalue
    ((adjDet_eq_zero_iff_exists_adjEigenvalues_eq_zero H).mp
      ((adjDet_eq_zero_iff_eval_charpoly_zero_eq_zero H).mpr h0))

/-- Strict Comparison Part (1): on a finite hypergraph with at least one hyperedge (`∀ e ∈ E(H),
2 ≤ e.ncard`) and `0` as an adjacency eigenvalue, the determinant AM-GM bound is strictly smaller
than `2 * ∑ i, λ_i(H)^2`. -/
theorem adjDet_bound_lt_two_mul_sum_sq_of_exists_zero_eigenvalue {H : Hypergraph V}
    (hV : V(H).Finite) (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (h0 : ∃ i : Fin H.order, adjEigenvalues H i = 0) :
    ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
      (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) <
      2 * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 := by
  rw [mul_abs_adjDet_rpow_eq_zero_of_exists_zero_eigenvalue h0, add_zero]
  linarith [sum_adjEigenvalues_sq_pos_of_nonempty hV hne hE]

/-- Strict characteristic-polynomial formulation of Comparison Part (1): when `V(H)` is finite,
`E(H)` is nonempty (`∀ e ∈ E(H), 2 ≤ e.ncard`), and `(charpoly H).eval 0 = 0`, the determinant
AM-GM bound is strictly smaller than `2 * ∑ i, λ_i(H)^2`. -/
theorem adjDet_bound_lt_two_mul_sum_sq_of_eval_charpoly_zero {H : Hypergraph V}
    (hV : V(H).Finite) (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (h0 : (charpoly H).eval 0 = 0) :
    ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
      (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) <
      2 * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 :=
  adjDet_bound_lt_two_mul_sum_sq_of_exists_zero_eigenvalue hV hne hE
    ((adjDet_eq_zero_iff_exists_adjEigenvalues_eq_zero H).mp
      ((adjDet_eq_zero_iff_eval_charpoly_zero_eq_zero H).mpr h0))

private lemma sqrt_le_sqrt_two_mul (x : ℝ) : Real.sqrt x ≤ Real.sqrt (2 * x) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [Real.sqrt_eq_zero_of_nonpos hx, Real.sqrt_eq_zero_of_nonpos (by linarith)]
  · exact Real.sqrt_le_sqrt (by linarith)

/-- Consequence of Comparison Part (1) for average-degree lower bounds: when `0` is an adjacency
eigenvalue of `H`, `avgDegreeDetLowerBound H ≤ √(2 n (s - 1) d(H))`. -/
theorem avgDegreeDetLowerBound_le_of_exists_zero_eigenvalue {H : Hypergraph V}
    (h0 : ∃ i : Fin H.order, adjEigenvalues H i = 0) :
    avgDegreeDetLowerBound H ≤
      Real.sqrt (2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H) := by
  rw [avgDegreeDetLowerBound_def, mul_abs_adjDet_rpow_eq_zero_of_exists_zero_eigenvalue h0,
    add_zero, show 2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H =
      2 * ((H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H) by ring]
  exact sqrt_le_sqrt_two_mul _

/-- Strict consequence of Comparison Part (1) for average-degree lower bounds on finite nonempty
hypergraphs (`∀ e ∈ E(H), 2 ≤ e.ncard`) with a zero eigenvalue:
`avgDegreeDetLowerBound H < √(2 n (s - 1) d(H))`. -/
theorem avgDegreeDetLowerBound_lt_of_exists_zero_eigenvalue {H : Hypergraph V}
    (hV : V(H).Finite) (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (h0 : ∃ i : Fin H.order, adjEigenvalues H i = 0) :
    avgDegreeDetLowerBound H <
      Real.sqrt (2 * (H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H) := by
  obtain ⟨e, he⟩ := hne; have he2 := hE e he
  obtain ⟨v, hv⟩ := (Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mp (by omega)
  have hvV := H.mem_vertexSet_of_mem_edgeSet he hv
  have hs_pos : (0 : ℝ) < (coRank H : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (coRank H : ℝ) := by exact_mod_cast le_coRank_of_forall ⟨e, he⟩ hE
    linarith
  have hnd_pos : 0 < (H.order : ℝ) * avgDegree H := by
    rw [order_mul_avgDegree hV ⟨v, hvV⟩]
    have hdeg : (1 : ℝ) ≤ (H.degree v : ℝ) := by
      exact_mod_cast H.degree_pos_of_mem_edge hV he hv
    have hle := Finset.single_le_sum (f := fun u ↦ (H.degree u : ℝ))
      (fun u _ ↦ Nat.cast_nonneg (H.degree u)) (hV.mem_toFinset.mpr hvV)
    linarith
  have hx_pos : 0 < (H.order : ℝ) * ((coRank H : ℝ) - 1) * avgDegree H := by
    nlinarith [mul_pos hs_pos hnd_pos]
  rw [avgDegreeDetLowerBound_def, mul_abs_adjDet_rpow_eq_zero_of_exists_zero_eigenvalue h0,
    add_zero]
  exact Real.sqrt_lt_sqrt hx_pos.le (by linarith)

/-- Consequence of Comparison Part (1) for Zagreb-index lower bounds: when `0` is an adjacency
eigenvalue of `H`, `zagrebDetLowerBound H ≤ √((2 (s - 1)^2 / n) Z(H))`. -/
theorem zagrebDetLowerBound_le_of_exists_zero_eigenvalue {H : Hypergraph V}
    (h0 : ∃ i : Fin H.order, adjEigenvalues H i = 0) :
    zagrebDetLowerBound H ≤
      Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ)) := by
  rw [zagrebDetLowerBound_def, mul_abs_adjDet_rpow_eq_zero_of_exists_zero_eigenvalue h0, add_zero,
    show 2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) =
      2 * (((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ)) by ring]
  exact sqrt_le_sqrt_two_mul _

/-- Strict consequence of Comparison Part (1) for Zagreb-index lower bounds on finite nonempty
hypergraphs (`∀ e ∈ E(H), 2 ≤ e.ncard`) with a zero eigenvalue:
`zagrebDetLowerBound H < √((2 (s - 1)^2 / n) Z(H))`. -/
theorem zagrebDetLowerBound_lt_of_exists_zero_eigenvalue {H : Hypergraph V}
    (hV : V(H).Finite) (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (h0 : ∃ i : Fin H.order, adjEigenvalues H i = 0) :
    zagrebDetLowerBound H <
      Real.sqrt (2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ)) := by
  obtain ⟨e, he⟩ := hne; have he2 := hE e he
  obtain ⟨v, hv⟩ := (Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mp (by omega)
  have hvV := H.mem_vertexSet_of_mem_edgeSet he hv
  have hn_pos : (0 : ℝ) < (H.order : ℝ) := by exact_mod_cast (Set.ncard_pos hV).mpr ⟨v, hvV⟩
  have hs_pos : (0 : ℝ) < (coRank H : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (coRank H : ℝ) := by exact_mod_cast le_coRank_of_forall ⟨e, he⟩ hE
    linarith
  have hzag_pos : (0 : ℝ) < (zagrebIndex H : ℝ) := by
    rw [zagrebIndex_eq_sum hV]
    have hd : 1 ≤ H.degree v ^ 2 := by have := H.degree_pos_of_mem_edge hV he hv; nlinarith
    have hle := hd.trans (Finset.single_le_sum
      (fun u _ ↦ Nat.zero_le (H.degree u ^ 2)) (hV.mem_toFinset.mpr hvV))
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 1) hle
  have hx_pos : 0 < ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) := by
    positivity
  rw [zagrebDetLowerBound_def, mul_abs_adjDet_rpow_eq_zero_of_exists_zero_eigenvalue h0, add_zero,
    show 2 * ((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ) =
      2 * (((coRank H : ℝ) - 1) ^ 2 / (H.order : ℝ) * (zagrebIndex H : ℝ)) by ring]
  exact Real.sqrt_lt_sqrt hx_pos.le (by linarith)

/-- Consequence of Comparison Part (1) for spectral-radius lower bounds: when `0` is an adjacency
eigenvalue of `H`,
`√((n / (n - 1)) λ_1(H)^2 + n (n - 1) |det A(H)|^{2 / n}) ≤ √((2 n / (n - 1)) λ_1(H)^2)`. -/
theorem maxEigenvalue_adjDet_bound_le_of_exists_zero_eigenvalue {H : Hypergraph V}
    (h0 : ∃ i : Fin H.order, adjEigenvalues H i = 0) :
    Real.sqrt ((H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 +
      (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ))) ≤
      Real.sqrt (2 * (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2) := by
  rw [mul_abs_adjDet_rpow_eq_zero_of_exists_zero_eigenvalue h0, add_zero,
    show 2 * (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 =
      2 * ((H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2) by ring]
  exact sqrt_le_sqrt_two_mul _

/-- Strict consequence of Comparison Part (1) for spectral-radius lower bounds on finite nonempty
hypergraphs (`∀ e ∈ E(H), 2 ≤ e.ncard`) with a zero eigenvalue:
`√((n / (n - 1)) λ_1(H)^2 + n (n - 1) |det A(H)|^{2 / n}) < √((2 n / (n - 1)) λ_1(H)^2)`. -/
theorem maxEigenvalue_adjDet_bound_lt_of_exists_zero_eigenvalue {H : Hypergraph V}
    (hV : V(H).Finite) (hne : E(H).Nonempty) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (h0 : ∃ i : Fin H.order, adjEigenvalues H i = 0) :
    Real.sqrt ((H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 +
      (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ))) <
      Real.sqrt (2 * (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2) := by
  obtain ⟨e, he⟩ := hne
  have hn2 : 2 ≤ H.order :=
    order_def H ▸ (hE e he).trans (Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he) hV)
  have hn_pos : (0 : ℝ) < (H.order : ℝ) := by exact_mod_cast (by omega : 0 < H.order)
  have hn1_pos : (0 : ℝ) < (H.order : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hn2
    linarith
  have hmax_pos : 0 < maxEigenvalue H := by
    refine lt_of_le_of_ne (maxEigenvalue_nonneg H) fun hmax0 ↦ ?_
    have hall0 : ∀ i : Fin H.order, adjEigenvalues H i = 0 := fun i ↦ by
      have hneg := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (fun j _ ↦ neg_nonneg.mpr (hmax0 ▸ adjEigenvalues_le_maxEigenvalue j))
      rw [Finset.sum_neg_distrib, sum_adjEigenvalues_eq_zero H, neg_zero] at hneg
      exact neg_eq_zero.mp (hneg.mp rfl i (Finset.mem_univ i))
    have hemp := (energy_eq_zero_iff_edgeSet_eq_empty hV hE).mp (by simp [energy_def, hall0])
    exact Set.notMem_empty e (hemp ▸ he)
  have hx_pos : 0 < (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 := by positivity
  rw [mul_abs_adjDet_rpow_eq_zero_of_exists_zero_eigenvalue h0, add_zero,
    show 2 * (H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2 =
      2 * ((H.order : ℝ) / ((H.order : ℝ) - 1) * maxEigenvalue H ^ 2) by ring]
  exact Real.sqrt_lt_sqrt hx_pos.le (by linarith)

private lemma adjDet_eq_zero_of_order_eq_one {H : Hypergraph V} (hn : H.order = 1) :
    adjDet H = 0 := by
  have huniv : (Finset.univ : Finset (Fin H.order)) = {⟨0, by omega⟩} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by omega)
  have h0 : adjEigenvalues H ⟨0, by omega⟩ = 0 := by
    simpa [huniv] using sum_adjEigenvalues_eq_zero H
  exact (adjDet_eq_zero_iff_exists_adjEigenvalues_eq_zero H).mpr ⟨⟨0, by omega⟩, h0⟩

/-- Comparison Part (2): for any finite `2`-uniform hypergraph (simple graph) `G` with
`1 ≤ |adjDet G|`, the determinant AM-GM bound dominates `2 * ∑ i, λ_i(G)^2`. -/
theorem two_mul_sum_sq_le_adjDet_bound_of_isUniform_two {G : Hypergraph V}
    (hV : V(G).Finite) (hu : G.IsUniform 2) (hdet : 1 ≤ |adjDet G|) :
    2 * ∑ i : Fin G.order, adjEigenvalues G i ^ 2 ≤
      ∑ i : Fin G.order, adjEigenvalues G i ^ 2 +
        (G.order : ℝ) * ((G.order : ℝ) - 1) * |adjDet G| ^ ((2 : ℝ) / (G.order : ℝ)) := by
  rcases le_or_gt G.order 1 with hn1 | hn2
  · rcases Nat.eq_zero_or_pos G.order with hn0 | hn_pos
    · have hemp : IsEmpty (Fin G.order) := by rw [hn0]; infer_instance
      rw [Finset.sum_eq_zero fun i _ ↦ hemp.elim i, nat_mul_sub_one_cast_eq_zero hn1]
      norm_num
    · rw [adjDet_eq_zero_of_order_eq_one (by omega), abs_zero] at hdet; linarith
  · classical
    have hset_le : ∀ u w : V, w ≠ u → setDegree G {u, w} ≤ 1 := fun u w hwu ↦ by
      have hsub : {e ∈ E(G) | {u, w} ⊆ e} ⊆ {{u, w}} := fun e he ↦
        Set.mem_singleton_iff.mpr (Set.eq_of_subset_of_ncard_le he.2
          (by rw [hu.ncard_eq he.1, Set.ncard_pair hwu.symm]) (hu.finite_of_mem he.1)).symm
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
    have hsq_le : ∑ i : Fin G.order, adjEigenvalues G i ^ 2 ≤
        (G.order : ℝ) * ((G.order : ℝ) - 1) := by
      rw [sum_adjEigenvalues_sq_eq hV]
      have hcard : #hV.toFinset = G.order := by rw [order_def, Set.ncard_eq_toFinset_card V(G) hV]
      have hnat : ∑ u ∈ hV.toFinset, ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree G {u, w} ^ 2 ≤
          G.order * (G.order - 1) := by
        rw [← hcard, ← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun u hu_mem ↦ ?_
        have hce : #(hV.toFinset.filter (· ≠ u)) = #hV.toFinset - 1 := by
          rw [show hV.toFinset.filter (· ≠ u) = hV.toFinset.erase u by ext w; simp [and_comm],
            Finset.card_erase_of_mem hu_mem]
        rw [← hce, ← Nat.mul_one #(hV.toFinset.filter (· ≠ u)), ← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun w hw ↦ by
          have hd := hset_le u w (Finset.mem_filter.mp hw).2
          interval_cases setDegree G {u, w} <;> simp
      simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ G.order),
        Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hnat
    have hnn : 0 ≤ (G.order : ℝ) * ((G.order : ℝ) - 1) := by
      have h2 : (2 : ℝ) ≤ (G.order : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hdet_ge := mul_le_mul_of_nonneg_left
      (Real.one_le_rpow hdet (by positivity : (0 : ℝ) ≤ 2 / (G.order : ℝ))) hnn
    linarith

/-- Comparison Part (4): for any hypergraph `H` with finite `V(H)`, `1 ≤ |adjDet H|`, and
`((H.maxRank : ℝ) - 1) * (H.maxDegree : ℝ) ^ 2 + 1 ≤ (H.order : ℝ)`, the determinant AM-GM lower
bound dominates `2 * ∑ i, λ_i(H)^2`. -/
theorem two_mul_sum_sq_le_adjDet_bound_of_maxRank_maxDegree_le {H : Hypergraph V}
    (hV : V(H).Finite) (hdet : 1 ≤ |adjDet H|)
    (hord : ((H.maxRank : ℝ) - 1) * (H.maxDegree : ℝ) ^ 2 + 1 ≤ (H.order : ℝ)) :
    2 * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 ≤
      ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
        (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) := by
  have hn2 : 2 ≤ H.order := by
    by_contra hlt; push Not at hlt
    rcases Nat.eq_zero_or_pos H.order with hn0 | hn_pos
    · have hVemp : V(H) = ∅ := (Set.ncard_eq_zero hV).mp hn0
      have hΔ0 : H.maxDegree = 0 := by simp [maxDegree_def, hVemp]
      rw [hn0, hΔ0] at hord
      norm_num at hord
    · rw [adjDet_eq_zero_of_order_eq_one (by omega), abs_zero] at hdet; linarith
  have hrpos : 0 < H.maxRank := by
    by_contra hr0; rw [Nat.not_lt, Nat.le_zero] at hr0
    have hsq0 : ∑ i : Fin H.order, adjEigenvalues H i ^ 2 = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h := sum_adjEigenvalues_sq_le_maxRank_sub_one_mul_zagrebIndex hV
      rw [hr0, Nat.cast_zero] at h
      exact h.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
    have h0 := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sq_nonneg (adjEigenvalues H j)).mp hsq0 ⟨0, by omega⟩ (Finset.mem_univ _))
    rw [(adjDet_eq_zero_iff_exists_adjEigenvalues_eq_zero H).mpr ⟨⟨0, by omega⟩, h0⟩,
      abs_zero] at hdet
    linarith
  have hr_nn : 0 ≤ (H.maxRank : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (H.maxRank : ℝ) := by exact_mod_cast hrpos
    linarith
  have hzag_ub : (zagrebIndex H : ℝ) ≤ (H.order : ℝ) * (H.maxDegree : ℝ) ^ 2 := by
    exact_mod_cast (zagrebIndex_mem_Icc_minDegree_maxDegree hV).2
  have hmom := (sum_adjEigenvalues_sq_le_maxRank_sub_one_mul_zagrebIndex hV).trans
    (mul_le_mul_of_nonneg_left hzag_ub hr_nn)
  have hord_mul : (H.order : ℝ) * (((H.maxRank : ℝ) - 1) * (H.maxDegree : ℝ) ^ 2) ≤
      (H.order : ℝ) * ((H.order : ℝ) - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hnn : 0 ≤ (H.order : ℝ) * ((H.order : ℝ) - 1) := by
    have h2 : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hn2
    nlinarith
  have hdet_ge := mul_le_mul_of_nonneg_left
    (Real.one_le_rpow hdet (by positivity : (0 : ℝ) ≤ 2 / (H.order : ℝ))) hnn
  linarith

/-- Natural-number rank-degree formulation of Comparison Part (4): when `V(H)` is finite,
`1 ≤ |adjDet H|`, and `(H.maxRank - 1) * H.maxDegree ^ 2 + 1 ≤ H.order`, the determinant AM-GM
lower bound dominates `2 * ∑ i, λ_i(H)^2`. -/
theorem two_mul_sum_sq_le_adjDet_bound_of_maxRank_maxDegree_nat_le {H : Hypergraph V}
    (hV : V(H).Finite) (hdet : 1 ≤ |adjDet H|)
    (hord : (H.maxRank - 1) * H.maxDegree ^ 2 + 1 ≤ H.order) :
    2 * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 ≤
      ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
        (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) := by
  refine two_mul_sum_sq_le_adjDet_bound_of_maxRank_maxDegree_le hV hdet ?_
  have hcast : (((H.maxRank - 1) * H.maxDegree ^ 2 + 1 : ℕ) : ℝ) ≤ (H.order : ℝ) := by
    exact_mod_cast hord
  rcases Nat.eq_zero_or_pos H.maxRank with hr0 | hrpos
  · have h1 : 1 ≤ H.order := by omega
    have h1r : (1 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast h1
    have hsq : 0 ≤ (H.maxDegree : ℝ) ^ 2 := sq_nonneg _
    rw [hr0, Nat.cast_zero]
    linarith
  · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hrpos, Nat.cast_pow, Nat.cast_one]
      using hcast

/-- Non-vacuity witness on the `3`-uniform hypergraph `completeUniform 3 3` for Comparison Part (4):
`order = 3`, `maxRank = 3`, `maxDegree = 1`, `adjDet = 2`, `(3 - 1) * 1^2 + 1 = 3 ≤ 3`, and strict
dominance `12 < 6 + 6 * 2^{2 / 3}` of the determinant AM-GM lower bound over `2 * ∑ i, λ_i^2`. -/
theorem completeUniform_three_three_adjDet_bound_benchmark :
    let H := completeUniform 3 3
    H.IsUniform 3 ∧ H.order = 3 ∧ H.maxRank = 3 ∧ H.maxDegree = 1 ∧ adjDet H = 2 ∧
      (H.maxRank - 1) * H.maxDegree ^ 2 + 1 ≤ H.order ∧
      2 * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 <
        ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
          (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) := by
  dsimp only
  obtain ⟨hu, hreg, hord, hrk, hzag, -, -, hmom_eq, -, -⟩ :=
    completeUniform_three_three_upper_bounds_benchmark
  have hmaxD : (completeUniform 3 3).maxDegree = 1 := by
    have himg : (completeUniform 3 3).degree '' V(completeUniform 3 3) = {1} := Set.ext fun k ↦
      ⟨fun ⟨v, hv, hk⟩ ↦ hk.symm.trans (hreg v hv),
       fun hk ↦ ⟨0, trivial, (hreg 0 trivial).trans hk.symm⟩⟩
    rw [maxDegree_def, himg, csSup_singleton]
  have hdet : adjDet (completeUniform 3 3) = 2 := by
    have hprod : adjDet (completeUniform 3 3) = (charpoly (completeUniform 3 3)).roots.prod := by
      rw [roots_charpoly_eq_adjEigenvalues (completeUniform 3 3), adjDet_def,
        Finset.prod_eq_multiset_prod]
    rw [hprod, roots_charpoly_completeUniform_self (by omega)]
    norm_num
  have hsum_sq : ∑ i : Fin (completeUniform 3 3).order,
      adjEigenvalues (completeUniform 3 3) i ^ 2 = 6 := by
    rw [hmom_eq, hrk, hzag]; norm_num
  have hrpow_gt : (1 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.one_lt_rpow (by norm_num) (by norm_num)
  refine ⟨hu, hord, hrk, hmaxD, hdet, by rw [hrk, hmaxD, hord]; omega, ?_⟩
  rw [hsum_sq, hord, hdet]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith

end ComparisonPartsOneTwoFour

/-! ### 4. Comparison Remark Part (3): `8`-Vertex, `9`-Edge Hypergraph Counterexample -/

section CounterexampleEight

/-- The `8`-vertex, `9`-edge hypergraph on `Fin 8` (corresponding to `1`-indexed edges
`{1234, 1237, 1238, 1256, 126, 1278, 3456, 3478, 5678}`) showing that `1 ≤ |H.adjDet|` does not
imply dominance of the determinant AM-GM lower bound for non-`2`-uniform hypergraphs. -/
def detCounterexampleEight : Hypergraph (Fin 8) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2, 3}, {0, 1, 2, 6}, {0, 1, 2, 7}, {0, 1, 4, 5}, {0, 1, 5},
    {0, 1, 6, 7}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma detCounterexampleEight_def :
    detCounterexampleEight = ⟨Set.univ,
      {{0, 1, 2, 3}, {0, 1, 2, 6}, {0, 1, 2, 7}, {0, 1, 4, 5}, {0, 1, 5},
        {0, 1, 6, 7}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}},
      fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp] theorem detCounterexampleEight_vertexSet : V(detCounterexampleEight) = Set.univ := rfl

@[simp]
theorem detCounterexampleEight_edgeSet :
    E(detCounterexampleEight) = {{0, 1, 2, 3}, {0, 1, 2, 6}, {0, 1, 2, 7}, {0, 1, 4, 5},
      {0, 1, 5}, {0, 1, 6, 7}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}} := rfl

@[simp]
theorem detCounterexampleEight_order : detCounterexampleEight.order = 8 := by simp [order_def]

private def detCounterexampleEdgeFinsets : Finset (Finset (Fin 8)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 6}, {0, 1, 2, 7}, {0, 1, 4, 5}, {0, 1, 5},
    {0, 1, 6, 7}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}}

private lemma detCounterexampleEight_edgeSet_eq_image :
    E(detCounterexampleEight) =
      ((↑) : Finset (Fin 8) → Set (Fin 8)) '' (detCounterexampleEdgeFinsets : Set _) := by
  ext e; simp [detCounterexampleEdgeFinsets]

/-- `detCounterexampleEight` has `9` hyperedges. -/
theorem detCounterexampleEight_size : detCounterexampleEight.size = 9 := by
  rw [size_def, detCounterexampleEight_edgeSet_eq_image,
    Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  decide

/-- Every hyperedge of `detCounterexampleEight` has cardinality at least `2` (`3` or `4`). -/
theorem forall_two_le_ncard_detCounterexampleEight :
    ∀ e ∈ E(detCounterexampleEight), 2 ≤ e.ncard := by
  have hsub : ∀ {a b : Fin 8} {e : Set (Fin 8)}, a ≠ b → a ∈ e → b ∈ e → 2 ≤ e.ncard :=
    fun hab ha hb ↦ Set.ncard_pair hab ▸
      Set.ncard_le_ncard (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)) (Set.toFinite _)
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact hsub (a := 0) (b := 1) (by decide) (by simp) (by simp)
  · exact hsub (a := 0) (b := 1) (by decide) (by simp) (by simp)
  · exact hsub (a := 0) (b := 1) (by decide) (by simp) (by simp)
  · exact hsub (a := 0) (b := 1) (by decide) (by simp) (by simp)
  · exact hsub (a := 0) (b := 1) (by decide) (by simp) (by simp)
  · exact hsub (a := 0) (b := 1) (by decide) (by simp) (by simp)
  · exact hsub (a := 2) (b := 3) (by decide) (by simp) (by simp)
  · exact hsub (a := 2) (b := 3) (by decide) (by simp) (by simp)
  · exact hsub (a := 4) (b := 5) (by decide) (by simp) (by simp)

private def detCounterexampleAdjNat : Matrix (Fin 8) (Fin 8) ℕ :=
  Matrix.of ![
    ![0, 6, 3, 1, 1, 2, 2, 2],
    ![6, 0, 3, 1, 1, 2, 2, 2],
    ![3, 3, 0, 3, 1, 1, 2, 2],
    ![1, 1, 3, 0, 1, 1, 1, 1],
    ![1, 1, 1, 1, 0, 3, 1, 1],
    ![2, 2, 1, 1, 3, 0, 1, 1],
    ![2, 2, 2, 1, 1, 1, 0, 3],
    ![2, 2, 2, 1, 1, 1, 3, 0]]

private lemma detCounterexampleEight_adj_entry_nat (i j : Fin 8) :
    (if i = j then 0 else setDegree detCounterexampleEight {i, j}) =
      detCounterexampleAdjNat i j := by
  have hset : ∀ a b : Fin 8, setDegree detCounterexampleEight {a, b} =
      #(detCounterexampleEdgeFinsets.filter fun s ↦ a ∈ s ∧ b ∈ s) := fun a b ↦ by
    have heq : {e ∈ E(detCounterexampleEight) | {a, b} ⊆ e} =
        ((↑) : Finset (Fin 8) → Set (Fin 8)) ''
          ↑(detCounterexampleEdgeFinsets.filter fun s ↦ a ∈ s ∧ b ∈ s) := by
      ext e
      simp only [Set.mem_ofPred_eq, detCounterexampleEight_edgeSet_eq_image, Set.mem_image,
        Finset.mem_coe, Finset.mem_filter, Set.insert_subset_iff, Set.singleton_subset_iff]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, ha, hb⟩
        exact ⟨s, ⟨hs, Finset.mem_coe.mp ha, Finset.mem_coe.mp hb⟩, rfl⟩
      · rintro ⟨s, ⟨hs, ha, hb⟩, rfl⟩
        exact ⟨⟨s, hs, rfl⟩, Finset.mem_coe.mpr ha, Finset.mem_coe.mpr hb⟩
    rw [setDegree_def, heq, Set.ncard_image_of_injective _ Finset.coe_injective,
      Set.ncard_coe_finset]
  by_cases hij : i = j
  · subst hij; revert i; decide
  · rw [ite_eq_right hij, hset i j]
    revert hij; fin_cases i <;> fin_cases j <;> decide

private def detCounterexampleAdjInt : Matrix (Fin 8) (Fin 8) ℤ :=
  detCounterexampleAdjNat.map (Nat.castRingHom ℤ)

private def detCounterexampleScaleDiag : Fin 8 → ℤ :=
  ![1, 1, 2, 6, 18, 63, 1071, 78183]

private def detCounterexampleLowerInt : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0],
    ![1, 1, 2, 0, 0, 0, 0, 0],
    ![1, 1, -4, 2, 0, 0, 0, 0],
    ![3, 3, 0, 4, 2, 0, 0, 0],
    ![21, 21, 21, -7, -23, 9, 0, 0],
    ![357, 357, 0, 119, -17, 3, 21, 0],
    ![26061, 26061, 0, 8687, -1241, 219, -1680, 1071]]

private def detCounterexampleUpperInt : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![
    ![6, 0, 3, 1, 1, 2, 2, 2],
    ![0, 6, 3, 1, 1, 2, 2, 2],
    ![0, 0, -3, 2, 0, -1, 0, 0],
    ![0, 0, 0, 3, 2, -1, 1, 1],
    ![0, 0, 0, 0, -7, 23, 1, 1],
    ![0, 0, 0, 0, 0, 51, 1, 1],
    ![0, 0, 0, 0, 0, 0, -73, 80],
    ![0, 0, 0, 0, 0, 0, 0, 21]]

private lemma detCounterexampleAdjInt_det : detCounterexampleAdjInt.det = 252 := by
  have hLU : Matrix.diagonal detCounterexampleScaleDiag *
      detCounterexampleAdjInt.submatrix (Equiv.swap (0 : Fin 8) 1) id =
      detCounterexampleLowerInt * detCounterexampleUpperInt := by
    ext i j; revert i j; decide
  have hL_tri : detCounterexampleLowerInt.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    revert hij'; fin_cases i <;> fin_cases j <;> decide
  have hU_tri : detCounterexampleUpperInt.IsUpperTriangular := fun i j hij ↦ by
    have hij' : j < i := hij
    revert hij'; fin_cases i <;> fin_cases j <;> decide
  have hdet := congrArg Matrix.det hLU
  rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute,
    Equiv.Perm.sign_swap (by decide), Matrix.det_mul,
    Matrix.det_of_isLowerTriangular _ hL_tri, Matrix.det_of_isUpperTriangular hU_tri] at hdet
  have hprodD : (∏ i : Fin 8, detCounterexampleScaleDiag i) = 1139452176744 := by decide
  have hprodLU : (∏ i : Fin 8, detCounterexampleLowerInt i i) *
      (∏ i : Fin 8, detCounterexampleUpperInt i i) = -287141948539488 := by decide
  rw [hprodD, hprodLU] at hdet
  push_cast at hdet
  omega

/-- Exact determinant of the adjacency matrix of `detCounterexampleEight`:
`adjDet detCounterexampleEight = 252`. -/
theorem adjDet_detCounterexampleEight : adjDet detCounterexampleEight = 252 := by
  classical
  let _ : Fintype V(detCounterexampleEight) := (Set.toFinite V(detCounterexampleEight)).fintype
  let e8 : V(detCounterexampleEight) ≃ Fin 8 :=
    ⟨Subtype.val, fun i ↦ ⟨i, trivial⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hre : Matrix.reindex e8 e8 (adjMatrix detCounterexampleEight) =
      detCounterexampleAdjInt.map (Int.castRingHom ℝ) := by
    ext i j
    change adjMatrix detCounterexampleEight (e8.symm i) (e8.symm j) =
      (detCounterexampleAdjInt i j : ℝ)
    have hent := detCounterexampleEight_adj_entry_nat i j
    by_cases hij : i = j
    · subst hij
      rw [adjMatrix_apply_self detCounterexampleEight]
      have h0 : detCounterexampleAdjNat i i = 0 := by simpa using hent.symm
      simp [detCounterexampleAdjInt, h0]
    · rw [adjMatrix_apply_of_ne detCounterexampleEight (fun h ↦ hij (e8.symm.injective h))]
      have hne : setDegree detCounterexampleEight {i, j} = detCounterexampleAdjNat i j := by
        simpa [hij] using hent
      change (setDegree detCounterexampleEight {i, j} : ℝ) = _
      rw [hne]; simp [detCounterexampleAdjInt]
  rw [adjDet_eq_det_adjMatrix detCounterexampleEight,
    ← Matrix.det_reindex_self e8 (adjMatrix detCounterexampleEight), hre,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det (Int.castRingHom ℝ), detCounterexampleAdjInt_det]
  norm_num

/-- Absolute determinant of `detCounterexampleEight`: `|adjDet detCounterexampleEight| = 252`. -/
theorem abs_adjDet_detCounterexampleEight : |adjDet detCounterexampleEight| = 252 := by
  rw [adjDet_detCounterexampleEight]; norm_num

/-- Exact second spectral moment of `detCounterexampleEight`:
`∑ i : Fin detCounterexampleEight.order, adjEigenvalues detCounterexampleEight i ^ 2 = 254`. -/
theorem sum_adjEigenvalues_sq_detCounterexampleEight :
    ∑ i : Fin detCounterexampleEight.order, adjEigenvalues detCounterexampleEight i ^ 2 = 254 := by
  have hV : V(detCounterexampleEight).Finite := Set.toFinite _
  have hto : hV.toFinset = Finset.univ := by ext x; simp
  refine (sum_adjEigenvalues_sq_eq hV).trans ?_
  refine (Finset.sum_congr hto (g := fun u : Fin 8 ↦
    ∑ w : Fin 8, ((detCounterexampleAdjNat u w : ℕ) : ℝ) ^ 2) fun u _ ↦ ?_).trans ?_
  · refine (Finset.sum_congr (by rw [hto]) (g := fun w : Fin 8 ↦
      (setDegree detCounterexampleEight {u, w} : ℝ) ^ 2) fun _ _ ↦ rfl).trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hent := detCounterexampleEight_adj_entry_nat u w
    by_cases hwu : w = u
    · subst hwu; have h0 : detCounterexampleAdjNat w w = 0 := by simpa using hent.symm
      simp [h0]
    · have hd : setDegree detCounterexampleEight {u, w} = detCounterexampleAdjNat u w := by
        simpa [Ne.symm hwu] using hent
      simp [hwu, hd]
  · have hnat : (∑ u : Fin 8, ∑ w : Fin 8, detCounterexampleAdjNat u w ^ 2) = 254 := by decide
    exact_mod_cast hnat

/-- Upper estimate on the determinant term of `detCounterexampleEight`:
`8 * 7 * |det A|^{2 / 8} = 56 * 252^{1 / 4} < 56 * 256^{1 / 4} = 224`. -/
theorem mul_abs_adjDet_rpow_detCounterexampleEight_lt :
    (detCounterexampleEight.order : ℝ) * ((detCounterexampleEight.order : ℝ) - 1) *
      |adjDet detCounterexampleEight| ^ ((2 : ℝ) / (detCounterexampleEight.order : ℝ)) < 224 := by
  rw [detCounterexampleEight_order, abs_adjDet_detCounterexampleEight]
  have hlt : (252 : ℝ) ^ ((1 : ℝ) / 4) < 4 :=
    calc (252 : ℝ) ^ ((1 : ℝ) / 4)
      _ < (256 : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = ((4 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by norm_num
      _ = 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [show (2 : ℝ) / ((8 : ℕ) : ℝ) = (1 : ℝ) / 4 by norm_num,
    show ((8 : ℕ) : ℝ) * (((8 : ℕ) : ℝ) - 1) = 56 by norm_num]
  linarith

/-- Full comparison chain on `detCounterexampleEight`: `1 ≤ |adjDet|`, yet
`n (n - 1) |adjDet|^{2 / n} < 224 < 253 < ∑ i, λ_i^2`, so the determinant AM-GM lower bound is
strictly weaker than `2 * ∑ i, λ_i^2`. -/
theorem detCounterexampleEight_adjDet_bound_chain :
    let H := detCounterexampleEight
    1 ≤ |adjDet H| ∧
      (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) < 224 ∧
      (224 : ℝ) < 253 ∧
      (253 : ℝ) < ∑ i : Fin H.order, adjEigenvalues H i ^ 2 ∧
      ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
        (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) <
        2 * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 := by
  dsimp only
  have hdet := abs_adjDet_detCounterexampleEight
  have hlt224 := mul_abs_adjDet_rpow_detCounterexampleEight_lt
  have hsq := sum_adjEigenvalues_sq_detCounterexampleEight
  exact ⟨by linarith, hlt224, by norm_num, by linarith, by linarith⟩

/-- Disproof that `1 ≤ |adjDet H|` implies dominance of the determinant AM-GM bound over
`2 * ∑ i, λ_i^2` on general finite hypergraphs (`∀ e ∈ E(H), 2 ≤ e.ncard`), witnessed by
`detCounterexampleEight`. -/
theorem not_forall_two_mul_sum_sq_le_adjDet_bound :
    ¬ ∀ (n : ℕ) (H : Hypergraph (Fin n)), (∀ e ∈ E(H), 2 ≤ e.ncard) → 1 ≤ |adjDet H| →
      2 * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 ≤
        ∑ i : Fin H.order, adjEigenvalues H i ^ 2 +
          (H.order : ℝ) * ((H.order : ℝ) - 1) * |adjDet H| ^ ((2 : ℝ) / (H.order : ℝ)) := by
  intro hall
  obtain ⟨hdet, -, -, -, hstrict⟩ := detCounterexampleEight_adjDet_bound_chain
  linarith [hall 8 detCounterexampleEight forall_two_le_ncard_detCounterexampleEight hdet]

end CounterexampleEight

end Hypergraph

end Papers.arxiv_2106_07042
