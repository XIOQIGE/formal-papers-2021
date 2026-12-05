module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, James M. Murphy, Thomas
   Weighill, "Measuring Segregation via Analysis on Graphs", arXiv:2112.10708,
   https://arxiv.org/abs/2112.10708, DOI: https://doi.org/10.1137/21m1466773. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.Steklov
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2112_10708.GeneralizedSpectrum

/-!
# Regular-Graph Weights, Double-Star Unboundedness, Laplacian Moran's $I$, and Dirichlet Energy

Comparison of spatial weight matrices ($A, P, L, M$), unboundedness of Moran's $\mathcal{I}$ on
double-star graphs, spectral theory of Laplacian Moran's $\mathcal{I}$, and graph versus 1D torus
Dirichlet energy functionals, formalizing Sections 5 and 6 of Moon Duchin, James M. Murphy, and
Thomas Weighill, *Measuring Segregation via Analysis on Graphs* (`arXiv:2112.10708`,
`arXiv.tex`) under standard Lean axioms.

## Main declarations

- **Regular-graph comparison**:
  `lapMatrix_eq_smul_one_sub_adjMatrix_of_isRegularOfDegree`,
  `ascLapEigenvalue_eq_sub_adjEigenvalues_of_isRegularOfDegree`,
  `moranI_walkMatrix_eq_adjMatrix_of_isRegularOfDegree`,
  `moranI_metropolisMatrix_eq_adjMatrix_of_isRegularOfDegree`,
  `moranRange_walkMatrix_eq_adjMatrix_of_isRegularOfDegree`,
  `moranRange_metropolisMatrix_eq_adjMatrix_of_isRegularOfDegree`,
  `moranI_adjMatrix_eq_one_sub_two_mul_lapMatrix_of_isRegularOfDegree`,
  `moranRange_adjMatrix_eq_image_lapMatrix_of_isRegularOfDegree`,
  `exists_regular_const_moranI_adjMatrix_ne_one_sub_two_mul_lapMatrix`.
- **Double-star family & unboundedness**: `doubleStarGraph`, `doubleStarVec`,
  `doubleStarHubVec`, all 8 closed-form formulas and limits,
  `not_tendsto_moranI_adjMatrix_doubleStarHubVec_neg_quarter`,
  `moranI_walkMatrix_doubleStarGraph_four_gt_one`,
  `moranI_walkMatrix_doubleStarGraph_four_lt_neg_one`,
  `forall_real_exists_doubleStarGraph_mem_moranRange_adjMatrix`,
  `forall_real_exists_doubleStarGraph_mem_moranRange_walkMatrix`,
  `forall_pos_exists_doubleStarGraph_mem_moranRange_lapMatrix`,
  `zero_mem_moranRange_lapMatrix_disconnected_bool_fin_two`,
  `forall_nonneg_exists_graph_mem_moranRange_lapMatrix`.
- **Laplacian Moran's $\mathcal{I}$ & extremizers**: `moranI_lapMatrix_nonneg`,
  `exists_orthonormal_lapMatrix_eigenbasis`, `exists_orthonormal_lapMatrix_eigenbasis_moranI`,
  `moranRange_lapMatrix_eq_Icc`, `isLeast_moranRange_lapMatrix`, `isGreatest_moranRange_lapMatrix`,
  `algebraicConnectivity_moranI_pos_iff_connected`, `sInf_moranRange_lapMatrix_pos_iff_connected`,
  `cycleAlternatingVec`, `lapMatrix_mulVec_cycleGraph_even_alternating`,
  `moranI_lapMatrix_cycleGraph_even_alternating`, `moranI_adjMatrix_cycleGraph_even_alternating`.
- **Graph Dirichlet energy & 1D torus Parseval**:
  `graphDirichletEnergy`, `graphDirichletEnergy_eq_sqrt_edgeDirichletEnergy`,
  `graphDirichletEnergy_eq_sqrt_sum_edgeFinset`, `sq_graphDirichletEnergy`,
  `graphDirichletEnergy_eq_zero_iff_forall_reachable`,
  `graphDirichletEnergy_eq_sqrt_sum_eigenbasis`, `graphDirichletEnergy_smul`,
  `graphDirichletEnergy_smul_of_nonneg`, `graphDirichletEnergy_top_fin_two_smul_ne`,
  `graphDirichletEnergy_add_const`, `graphDirichletEnergy_centerVec`,
  `moranI_lapMatrix_eq_graphDirichletEnergy_sq_div`,
  `moranI_lapMatrix_eq_card_div_four_mul_card_edgeFinset`,
  `moranI_lapMatrix_pos_denom_and_eq_graphDirichletEnergy`,
  `summable_norm_fourierCoeffOn_two_pi_sq`, `integral_norm_sq_eq_tsum_fourierCoeffOn`,
  `fourierCoeffOn_two_pi_deriv`, `summable_sq_mul_norm_fourierCoeffOn_two_pi_sq`,
  `integral_norm_deriv_sq_eq_tsum_fourierCoeffOn`,
  `exists_real_periodic_tsum_fourierCoeffOn_sq_neg`.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2112.10708`):
- Section 5 & Remark 5.2 (`\label{sec:Empirical}`, `\label{rem:AvL}`, lines 571–603).
- Section 3.1 (line 402) & Section 5.1 (`\label{fig:TwinStarGraph}`, lines 722–765).
- Section 6.1 (`\label{sec:GraphFourierAnalysis}`, `\label{fig:LowAndHighFrequency}`, lines
  855–895).
- Section 6.2 (`\label{defn:E}`, lines 900–922).
-/

@[expose] public section

namespace Papers.arxiv_2112_10708

open Matrix SimpleGraph AddCircle
open scoped Matrix InnerProductSpace Topology

/-! ### 1. Regular-Graph Weight Comparison -/

section RegularComparisonNoDecEq
variable {V : Type*} [Fintype V]
/-- On a `d`-regular graph (`0 < d`), `moranI` for `walkMatrix` equals `moranI` for `adjMatrix`. -/
theorem moranI_walkMatrix_eq_adjMatrix_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (v : V → ℝ) :
    moranI G.walkMatrix v = moranI (G.adjMatrix ℝ) v := by
  rw [hreg.walkMatrix_eq, moranI_smul_left_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hd))]
/-- On a `d`-regular graph (`0 < d`), `moranRange G.walkMatrix = moranRange (G.adjMatrix ℝ)`. -/
theorem moranRange_walkMatrix_eq_adjMatrix_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    moranRange G.walkMatrix = moranRange (G.adjMatrix ℝ) := by
  rw [hreg.walkMatrix_eq, moranRange_smul_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hd))]
end RegularComparisonNoDecEq

section RegularComparison
variable {V : Type*} [Fintype V] [DecidableEq V]
private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone_local {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) : hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e; let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
      (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j; simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := PiLp.ext fun x ↦ by
      simpa [B', T, Matrix.toLpLin_apply] using congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]; exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]; simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hlam.sortedGE_ofFn)
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)
/-- On any `d`-regular graph, `G.lapMatrix ℝ = (d : ℝ) • 1 - G.adjMatrix ℝ`. -/
theorem lapMatrix_eq_smul_one_sub_adjMatrix_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.lapMatrix ℝ = (d : ℝ) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [lapMatrix, degMatrix, hreg.degree_eq]
  · simp [lapMatrix, degMatrix, hij]
/-- On any `d`-regular graph, `G.ascLapEigenvalue i = (d : ℝ) - G.adjEigenvalues i` for all `i`. -/
theorem ascLapEigenvalue_eq_sub_adjEigenvalues_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (i : Fin (Fintype.card V)) :
    G.ascLapEigenvalue i = (d : ℝ) - G.adjEigenvalues i := by
  let hA := G.isHermitian_adjMatrix_real
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B := hA.eigenvectorBasis.reindex (e.symm.trans Fin.revPerm)
  let lam : Fin (Fintype.card V) → ℝ := fun k ↦ (d : ℝ) - G.adjEigenvalues k.rev
  have hlam : Antitone lam := fun _ _ hjk ↦
    sub_le_sub_left (G.adjEigenvalues_antitone (Fin.rev_le_rev.mpr hjk)) (d : ℝ)
  have hBeig : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    have hadj : G.adjMatrix ℝ *ᵥ ⇑(B k) = G.adjEigenvalues k.rev • ⇑(B k) := by
      simpa [B, adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, e] using
        hA.mulVec_eigenvectorBasis (e k.rev)
    rw [lapMatrix_eq_smul_one_sub_adjMatrix_of_isRegularOfDegree hreg, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, hadj, sub_smul]
  rw [ascLapEigenvalue_apply,
    eigenvalues₀_eq_of_orthonormalBasis_antitone_local (G.isHermitian_lapMatrix ℝ) B lam hlam hBeig]
  simp [lam]
/-- On a `d`-regular graph (`0 < d`), `moranI` for `metropolisMatrix` and `adjMatrix` agree. -/
theorem moranI_metropolisMatrix_eq_adjMatrix_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (v : V → ℝ) :
    moranI G.metropolisMatrix v = moranI (G.adjMatrix ℝ) v := by
  rw [hreg.metropolisMatrix_eq hd,
    moranI_smul_left_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hd))]
/-- On a `d`-regular graph (`0 < d`), `moranRange` for `metropolisMatrix` and `adjMatrix` agree. -/
theorem moranRange_metropolisMatrix_eq_adjMatrix_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    moranRange G.metropolisMatrix = moranRange (G.adjMatrix ℝ) := by
  rw [hreg.metropolisMatrix_eq hd,
    moranRange_smul_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hd))]
/-- On a `d`-regular graph (`0 < d`) with `centerVec v ≠ 0`,
`moranI (G.adjMatrix ℝ) v = 1 - 2 * moranI (G.lapMatrix ℝ) v`. -/
theorem moranI_adjMatrix_eq_one_sub_two_mul_lapMatrix_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) {v : V → ℝ}
    (hv : ProbabilityTheory.centerVec v ≠ 0) :
    moranI (G.adjMatrix ℝ) v = 1 - 2 * moranI (G.lapMatrix ℝ) v := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hv; have : Nonempty V := ⟨v₀⟩
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let x := ProbabilityTheory.centerVec v
  have hxx_ne : x ⬝ᵥ x ≠ 0 := (show 0 < x ⬝ᵥ x by
    simpa [dotProduct, sq, x] using Finset.sum_pos' (fun u _ ↦ sq_nonneg (x u))
      ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩).ne'
  have hedges : 2 * (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    exact_mod_cast (G.sum_degrees_eq_twice_card_edges.symm.trans (by simp [hreg.degree_eq]))
  have hwA : moranTotalWeight (G.adjMatrix ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
    rw [moranTotalWeight_adjMatrix G, hedges]
  have hwL : moranTotalWeight (G.lapMatrix ℝ) = 2 * (Fintype.card V : ℝ) * (d : ℝ) := by
    rw [moranTotalWeight_lapMatrix G]; linarith
  have hquad : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = (d : ℝ) * (x ⬝ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
    rw [lapMatrix_eq_smul_one_sub_adjMatrix_of_isRegularOfDegree hreg, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [moranI_def, moranI_def, hwA, hwL]
  change ((Fintype.card V : ℝ) * (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x))) /
      (((Fintype.card V : ℝ) * (d : ℝ)) * (x ⬝ᵥ x)) =
    1 - 2 * (((Fintype.card V : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x))) /
      ((2 * (Fintype.card V : ℝ) * (d : ℝ)) * (x ⬝ᵥ x)))
  rw [hquad]; field_simp [hn_ne, hd_ne, hxx_ne]; ring
/-- On a `d`-regular graph (`0 < d`), `moranRange A = (fun t ↦ 1 - 2 * t) '' moranRange L`. -/
theorem moranRange_adjMatrix_eq_image_lapMatrix_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    moranRange (G.adjMatrix ℝ) =
      (fun t ↦ 1 - 2 * t) '' moranRange (G.lapMatrix ℝ) := by
  ext r; simp only [Set.mem_image, mem_moranRange_iff_exists_centerVec_ne_zero]
  refine ⟨fun ⟨v, hv, hr⟩ ↦ ⟨moranI (G.lapMatrix ℝ) v, ⟨v, hv, rfl⟩, ?_⟩,
    fun ⟨t, ⟨v, hv, ht⟩, hr⟩ ↦ ⟨v, hv, ?_⟩⟩
  · rw [← hr, moranI_adjMatrix_eq_one_sub_two_mul_lapMatrix_of_isRegularOfDegree hreg hd hv]
  · rw [← hr, ← ht, moranI_adjMatrix_eq_one_sub_two_mul_lapMatrix_of_isRegularOfDegree hreg hd hv]
/-- Constant-vector sharpness witness on `K₂`: `moranI A 1 ≠ 1 - 2 * moranI L 1`. -/
theorem exists_regular_const_moranI_adjMatrix_ne_one_sub_two_mul_lapMatrix :
    ∃ v : Fin 2 → ℝ, (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 ∧
      moranI ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) v ≠
        1 - 2 * moranI ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ) v := by
  refine ⟨1, fun u ↦ by fin_cases u <;> decide, ?_⟩
  rw [show (1 : Fin 2 → ℝ) = fun _ ↦ 1 from rfl, moranI_const, moranI_const]; norm_num
end RegularComparison

/-! ### 2. Double-Star Family and Unboundedness -/

section DoubleStarGraph
/-- Double-star graph on `Bool × Fin (n + 1)` with adjacent hubs `(false, 0)` and `(true, 0)` and
leaves `(b, k.succ)` adjacent only to `(b, 0)`. -/
def doubleStarGraph (n : ℕ) : SimpleGraph (Bool × Fin (n + 1)) where
  Adj u w := (u.1 ≠ w.1 ∧ u.2 = 0 ∧ w.2 = 0) ∨
    (u.1 = w.1 ∧ ((u.2 = 0 ∧ w.2 ≠ 0) ∨ (u.2 ≠ 0 ∧ w.2 = 0)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hb, hu, hw⟩ | ⟨hb, (⟨hu, hw⟩ | ⟨hu, hw⟩)⟩
    · exact Or.inl ⟨hb.symm, hw, hu⟩
    · exact Or.inr ⟨hb.symm, Or.inr ⟨hw, hu⟩⟩
    · exact Or.inr ⟨hb.symm, Or.inl ⟨hw, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hb, -, -⟩ | ⟨-, (⟨hu, hnu⟩ | ⟨hnu, hu⟩)⟩ <;>
      [exact hb rfl; exact hnu hu; exact hnu hu]⟩
lemma doubleStarGraph_def (n : ℕ) : (doubleStarGraph n).Adj = fun u w ↦
    (u.1 ≠ w.1 ∧ u.2 = 0 ∧ w.2 = 0) ∨
      (u.1 = w.1 ∧ ((u.2 = 0 ∧ w.2 ≠ 0) ∨ (u.2 ≠ 0 ∧ w.2 = 0))) := rfl
@[simp, grind =] theorem doubleStarGraph_adj (n : ℕ) (u w : Bool × Fin (n + 1)) :
    (doubleStarGraph n).Adj u w ↔ (u.1 ≠ w.1 ∧ u.2 = 0 ∧ w.2 = 0) ∨
      (u.1 = w.1 ∧ ((u.2 = 0 ∧ w.2 ≠ 0) ∨ (u.2 ≠ 0 ∧ w.2 = 0))) := Iff.rfl
/-- Decidable adjacency instance for `doubleStarGraph`. -/
instance instDecidableRelDoubleStarGraphAdj (n : ℕ) : DecidableRel (doubleStarGraph n).Adj :=
  fun u w ↦ inferInstanceAs (Decidable ((u.1 ≠ w.1 ∧ u.2 = 0 ∧ w.2 = 0) ∨
    (u.1 = w.1 ∧ ((u.2 = 0 ∧ w.2 ≠ 0) ∨ (u.2 ≠ 0 ∧ w.2 = 0)))))
private lemma sum_doubleStar {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Bool × Fin (n + 1) → M) :
    (∑ u : Bool × Fin (n + 1), f u) = f (false, 0) + (∑ k : Fin n, f (false, k.succ)) +
      (f (true, 0) + ∑ k : Fin n, f (true, k.succ)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm (∑ y, f (true, y)),
    Fin.sum_univ_succ, Fin.sum_univ_succ]
/-- Every double-star graph `doubleStarGraph n` is connected. -/
theorem connected_doubleStarGraph (n : ℕ) : (doubleStarGraph n).Connected := by
  have hown : ∀ u : Bool × Fin (n + 1), (doubleStarGraph n).Reachable u (u.1, 0) := by
    rintro ⟨b, j⟩; by_cases hj : j = 0
    · subst hj; exact Reachable.refl _
    · exact Adj.reachable (by simp [hj])
  have hto_f : ∀ u : Bool × Fin (n + 1), (doubleStarGraph n).Reachable u (false, 0) := by
    rintro ⟨b, j⟩; cases b
    · exact hown (false, j)
    · exact (hown (true, j)).trans (Adj.reachable (by simp))
  exact ⟨fun u w ↦ (hto_f u).trans (hto_f w).symm⟩
/-- Each hub `(b, 0)` of `doubleStarGraph n` has degree `n + 1`. -/
theorem degree_doubleStarGraph_hub (n : ℕ) (b : Bool) :
    (doubleStarGraph n).degree (b, 0) = n + 1 := by
  have h := (doubleStarGraph n).degree_eq_sum_if_adj (R := ℤ) (b, 0)
  rw [sum_doubleStar] at h; cases b <;> simp [Fin.succ_ne_zero] at h <;> omega
/-- Each leaf `(b, k.succ)` of `doubleStarGraph n` has degree `1`. -/
theorem degree_doubleStarGraph_leaf (n : ℕ) (b : Bool) (k : Fin n) :
    (doubleStarGraph n).degree (b, k.succ) = 1 := by
  have h := (doubleStarGraph n).degree_eq_sum_if_adj (R := ℤ) (b, k.succ)
  rw [sum_doubleStar] at h; cases b <;> simp [Fin.succ_ne_zero] at h <;> omega
/-- Every vertex of `doubleStarGraph n` has strictly positive degree. -/
theorem degree_doubleStarGraph_pos (n : ℕ) (u : Bool × Fin (n + 1)) :
    0 < (doubleStarGraph n).degree u := by
  rcases u with ⟨b, j⟩; refine Fin.cases ?_ ?_ j
  · rw [degree_doubleStarGraph_hub]; omega
  · intro _; rw [degree_doubleStarGraph_leaf]; omega
/-- The double-star graph `doubleStarGraph n` has `2 * n + 1` undirected edges. -/
theorem card_edgeFinset_doubleStarGraph (n : ℕ) :
    (doubleStarGraph n).edgeFinset.card = 2 * n + 1 := by
  have h2 := (doubleStarGraph n).sum_degrees_eq_twice_card_edges
  rw [sum_doubleStar, degree_doubleStarGraph_hub, degree_doubleStarGraph_hub] at h2
  simp only [degree_doubleStarGraph_leaf, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at h2; omega
/-- Zero-mean parameterized test vector on `doubleStarGraph n`: `±1` on hubs and `±1 / a` on leaves.
-/
noncomputable def doubleStarVec (n : ℕ) (a : ℝ) (u : Bool × Fin (n + 1)) : ℝ :=
  (if u.1 then (1 : ℝ) else -1) * (if u.2 = 0 then 1 else 1 / a)
lemma doubleStarVec_def (n : ℕ) (a : ℝ) (u : Bool × Fin (n + 1)) :
    doubleStarVec n a u = (if u.1 then (1 : ℝ) else -1) * (if u.2 = 0 then 1 else 1 / a) := rfl
@[simp, grind =] lemma doubleStarVec_true_zero (n : ℕ) (a : ℝ) :
    doubleStarVec n a (true, 0) = 1 := by simp [doubleStarVec_def]
@[simp, grind =] lemma doubleStarVec_false_zero (n : ℕ) (a : ℝ) :
    doubleStarVec n a (false, 0) = -1 := by simp [doubleStarVec_def]
@[simp, grind =] lemma doubleStarVec_true_succ (n : ℕ) (a : ℝ) (k : Fin n) :
    doubleStarVec n a (true, k.succ) = 1 / a := by simp [doubleStarVec_def, Fin.succ_ne_zero]
@[simp, grind =] lemma doubleStarVec_false_succ (n : ℕ) (a : ℝ) (k : Fin n) :
    doubleStarVec n a (false, k.succ) = -1 / a := by
  simp [doubleStarVec_def, Fin.succ_ne_zero]; ring
/-- For all `n : ℕ` and `a : ℝ`, `doubleStarVec n a` belongs to `meanZeroSubspace`. -/
theorem doubleStarVec_mem_meanZeroSubspace (n : ℕ) (a : ℝ) :
    doubleStarVec n a ∈ meanZeroSubspace (Bool × Fin (n + 1)) := by
  rw [mem_meanZeroSubspace_iff, sum_doubleStar]; simp; ring
/-- For all `n : ℕ` and `a : ℝ`, `doubleStarVec n a` is nonzero. -/
theorem doubleStarVec_ne_zero (n : ℕ) (a : ℝ) : doubleStarVec n a ≠ 0 :=
  fun h0 ↦ by have h := congr_fun h0 (true, 0); simp at h
/-- Zero-mean hub-supported test vector on `doubleStarGraph n`: `±1` on hubs and `0` on leaves. -/
def doubleStarHubVec (n : ℕ) (u : Bool × Fin (n + 1)) : ℝ :=
  if u.2 = 0 then (if u.1 then 1 else -1) else 0
lemma doubleStarHubVec_def (n : ℕ) (u : Bool × Fin (n + 1)) :
    doubleStarHubVec n u = if u.2 = 0 then (if u.1 then 1 else -1) else 0 := rfl
@[simp, grind =] lemma doubleStarHubVec_true_zero (n : ℕ) : doubleStarHubVec n (true, 0) = 1 := rfl
@[simp, grind =] lemma doubleStarHubVec_false_zero (n : ℕ) :
    doubleStarHubVec n (false, 0) = -1 := rfl
@[simp, grind =] lemma doubleStarHubVec_succ (n : ℕ) (b : Bool) (k : Fin n) :
    doubleStarHubVec n (b, k.succ) = 0 := by simp [doubleStarHubVec_def, Fin.succ_ne_zero]
/-- For every `n : ℕ`, `doubleStarHubVec n` belongs to `meanZeroSubspace`. -/
theorem doubleStarHubVec_mem_meanZeroSubspace (n : ℕ) :
    doubleStarHubVec n ∈ meanZeroSubspace (Bool × Fin (n + 1)) := by
  rw [mem_meanZeroSubspace_iff, sum_doubleStar]; simp
/-- For every `n : ℕ`, `doubleStarHubVec n` is nonzero. -/
theorem doubleStarHubVec_ne_zero (n : ℕ) : doubleStarHubVec n ≠ 0 :=
  fun h0 ↦ by have h := congr_fun h0 (true, 0); simp at h

private lemma doubleStarHubVec_eq_doubleStarVec_zero (n : ℕ) :
    doubleStarHubVec n = doubleStarVec n 0 := by
  ext ⟨b, j⟩; cases b <;> refine Fin.cases ?_ ?_ j <;> simp
private lemma dotProduct_doubleStarVec_self (n : ℕ) (a : ℝ) :
    doubleStarVec n a ⬝ᵥ doubleStarVec n a = 2 * (1 + (n : ℝ) * (1 / a) ^ 2) := by
  rw [dotProduct, sum_doubleStar]
  simp only [doubleStarVec_false_zero, doubleStarVec_false_succ, doubleStarVec_true_zero,
    doubleStarVec_true_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
private lemma adjMatrix_mulVec_doubleStarVec (n : ℕ) (a : ℝ) :
    let v := (doubleStarGraph n).adjMatrix ℝ *ᵥ doubleStarVec n a
    v (false, 0) = 1 - (n : ℝ) * (1 / a) ∧ v (true, 0) = -1 + (n : ℝ) * (1 / a) ∧
      (∀ k : Fin n, v (false, k.succ) = -1) ∧ (∀ k : Fin n, v (true, k.succ) = 1) := by
  refine ⟨?_, ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    (rw [Matrix.mulVec, dotProduct, sum_doubleStar]; simp [Fin.succ_ne_zero])
  ring
private lemma dotProduct_adjMatrix_doubleStarVec (n : ℕ) (a : ℝ) :
    doubleStarVec n a ⬝ᵥ ((doubleStarGraph n).adjMatrix ℝ *ᵥ doubleStarVec n a) =
      4 * (n : ℝ) * (1 / a) - 2 := by
  obtain ⟨hf0, ht0, hfs, hts⟩ := adjMatrix_mulVec_doubleStarVec n a
  rw [dotProduct, sum_doubleStar, hf0, ht0]
  simp only [hfs, hts, doubleStarVec_false_zero, doubleStarVec_false_succ, doubleStarVec_true_zero,
    doubleStarVec_true_succ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
private lemma moranI_adjMatrix_doubleStarVec_raw (n : ℕ) (a : ℝ) :
    moranI ((doubleStarGraph n).adjMatrix ℝ) (doubleStarVec n a) =
      (((n : ℝ) + 1) * (2 * (n : ℝ) * (1 / a) - 1)) /
        ((2 * (n : ℝ) + 1) * (1 + (n : ℝ) * (1 / a) ^ 2)) := by
  rw [moranI_of_mem_meanZeroSubspace _ (doubleStarVec_mem_meanZeroSubspace n a),
    moranTotalWeight_adjMatrix (doubleStarGraph n), card_edgeFinset_doubleStarGraph,
    dotProduct_adjMatrix_doubleStarVec, dotProduct_doubleStarVec_self]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; push_cast
  field_simp [show 1 + (n : ℝ) * (1 / a) ^ 2 ≠ 0 by positivity,
    show (2 * (n : ℝ) + 1) ≠ 0 by positivity]; ring
private lemma moranI_walkMatrix_doubleStarVec_raw (n : ℕ) (a : ℝ) :
    moranI (doubleStarGraph n).walkMatrix (doubleStarVec n a) =
      ((n : ℝ) * (1 / a) * ((n : ℝ) + 2) - 1) /
        (((n : ℝ) + 1) * (1 + (n : ℝ) * (1 / a) ^ 2)) := by
  obtain ⟨hf0, ht0, hfs, hts⟩ := adjMatrix_mulVec_doubleStarVec n a
  have hrow := (doubleStarGraph n).walkMatrix_mem_rowStochastic (degree_doubleStarGraph_pos n)
  have hwalk_eq : ∀ u, ((doubleStarGraph n).walkMatrix *ᵥ doubleStarVec n a) u =
      ((doubleStarGraph n).adjMatrix ℝ *ᵥ doubleStarVec n a) u /
        ((doubleStarGraph n).degree u : ℝ) := fun _ ↦ by
    simp only [Matrix.mulVec, dotProduct, walkMatrix_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hquad : doubleStarVec n a ⬝ᵥ ((doubleStarGraph n).walkMatrix *ᵥ doubleStarVec n a) =
      (2 * (n : ℝ) * (1 / a) * ((n : ℝ) + 2) - 2) / ((n : ℝ) + 1) := by
    rw [dotProduct, sum_doubleStar]; simp_rw [hwalk_eq]
    rw [hf0, ht0, degree_doubleStarGraph_hub, degree_doubleStarGraph_hub]
    simp only [hfs, hts, degree_doubleStarGraph_leaf, doubleStarVec_false_zero,
      doubleStarVec_false_succ, doubleStarVec_true_zero, doubleStarVec_true_succ, Nat.cast_add,
      Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn1]; ring
  rw [moranI_of_mem_rowStochastic hrow,
    centerVec_eq_self_of_mem_meanZeroSubspace (doubleStarVec_mem_meanZeroSubspace n a),
    hquad, dotProduct_doubleStarVec_self]
  field_simp [hn1, show 1 + (n : ℝ) * (1 / a) ^ 2 ≠ 0 by positivity]
private lemma moranI_lapMatrix_doubleStarVec_raw (n : ℕ) (a : ℝ) :
    moranI ((doubleStarGraph n).lapMatrix ℝ) (doubleStarVec n a) =
      (((n : ℝ) + 1) * (2 + (n : ℝ) * (1 - 1 / a) ^ 2)) /
        (2 * (2 * (n : ℝ) + 1) * (1 + (n : ℝ) * (1 / a) ^ 2)) := by
  have hdeg_q : doubleStarVec n a ⬝ᵥ ((doubleStarGraph n).degMatrix ℝ *ᵥ doubleStarVec n a) =
      2 * ((n : ℝ) + 1) + 2 * (n : ℝ) * (1 / a) ^ 2 := by
    rw [dotProduct, sum_doubleStar]
    simp only [degMatrix, Matrix.mulVec_diagonal, degree_doubleStarGraph_hub,
      degree_doubleStarGraph_leaf, doubleStarVec_false_zero, doubleStarVec_false_succ,
      doubleStarVec_true_zero, doubleStarVec_true_succ, Nat.cast_add, Nat.cast_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hquad : doubleStarVec n a ⬝ᵥ ((doubleStarGraph n).lapMatrix ℝ *ᵥ doubleStarVec n a) =
      4 + 2 * (n : ℝ) * (1 - 1 / a) ^ 2 := by
    rw [lapMatrix, Matrix.sub_mulVec, dotProduct_sub, hdeg_q, dotProduct_adjMatrix_doubleStarVec]
    ring
  rw [moranI_of_mem_meanZeroSubspace _ (doubleStarVec_mem_meanZeroSubspace n a),
    moranTotalWeight_lapMatrix (doubleStarGraph n), card_edgeFinset_doubleStarGraph, hquad,
    dotProduct_doubleStarVec_self]
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; push_cast
  field_simp [show 1 + (n : ℝ) * (1 / a) ^ 2 ≠ 0 by positivity,
    show (2 * (n : ℝ) + 1) ≠ 0 by positivity]; ring
private lemma metropolisMatrix_doubleStarGraph_offDiag (n : ℕ) {u w : Bool × Fin (n + 1)}
    (hne : u ≠ w) : (doubleStarGraph n).metropolisMatrix u w =
      (doubleStarGraph n).adjMatrix ℝ u w / ((n : ℝ) + 1) := by
  rw [metropolisMatrix_apply_of_ne _ hne, adjMatrix_apply]
  by_cases hadj : (doubleStarGraph n).Adj u w
  · simp only [hadj, ↓reduceIte]
    have hmax : max ((doubleStarGraph n).degree u) ((doubleStarGraph n).degree w) = n + 1 := by
      rcases u with ⟨bu, ju⟩; rcases w with ⟨bw, jw⟩; revert hadj
      refine Fin.cases ?_ ?_ ju <;> refine Fin.cases ?_ ?_ jw <;>
        [intro _; intro _ _; intro _ _; intro _ _ hadj] <;>
        simp [degree_doubleStarGraph_hub, degree_doubleStarGraph_leaf] at *
    rw [← Nat.cast_max, hmax]; push_cast; rfl
  · simp only [hadj, ↓reduceIte, zero_div]
private lemma metropolisMatrix_doubleStarGraph_apply (n : ℕ) (u w : Bool × Fin (n + 1)) :
    (doubleStarGraph n).metropolisMatrix u w =
      ((doubleStarGraph n).adjMatrix ℝ u w + if u = w ∧ u.2 ≠ 0 then (n : ℝ) else 0) /
        ((n : ℝ) + 1) := by
  by_cases hne : u ≠ w
  · rw [metropolisMatrix_doubleStarGraph_offDiag n hne]; simp [hne]
  · push Not at hne; subst hne; rw [metropolisMatrix_apply_self, adjMatrix_apply]
    simp only [(doubleStarGraph n).loopless.irrefl, ↓reduceIte, zero_add, true_and]
    have h1 : ∑ k ∈ Finset.univ.erase u, (doubleStarGraph n).adjMatrix ℝ u k /
        (max ((doubleStarGraph n).degree u) ((doubleStarGraph n).degree k) : ℝ) =
        ∑ k ∈ Finset.univ.erase u, (doubleStarGraph n).adjMatrix ℝ u k / ((n : ℝ) + 1) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have ho := metropolisMatrix_doubleStarGraph_offDiag n (Finset.ne_of_mem_erase hk).symm
        rwa [metropolisMatrix_apply_of_ne _ (Finset.ne_of_mem_erase hk).symm] at ho
    have hdeg := ((doubleStarGraph n).degree_eq_sum_if_adj (R := ℝ) u).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hdeg
    simp only [(doubleStarGraph n).loopless.irrefl, ↓reduceIte, zero_add] at hdeg
    rw [h1, ← Finset.sum_div, show ∑ k ∈ Finset.univ.erase u, (doubleStarGraph n).adjMatrix ℝ u k =
      ((doubleStarGraph n).degree u : ℝ) by simpa only [adjMatrix_apply] using hdeg]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rcases u with ⟨b, j⟩; refine Fin.cases ?_ ?_ j
    · simp [degree_doubleStarGraph_hub, div_self hn1]
    · intro _; simp only [ne_eq, Fin.succ_ne_zero, not_false_eq_true, ↓reduceIte,
        degree_doubleStarGraph_leaf, Nat.cast_one]; field_simp [hn1]; ring
private lemma moranI_metropolisMatrix_doubleStarVec_raw (n : ℕ) (a : ℝ) :
    moranI (doubleStarGraph n).metropolisMatrix (doubleStarVec n a) =
      ((n : ℝ) ^ 2 * (1 / a) ^ 2 + 2 * (n : ℝ) * (1 / a) - 1) /
        (((n : ℝ) + 1) * (1 + (n : ℝ) * (1 / a) ^ 2)) := by
  obtain ⟨hf0, ht0, hfs, hts⟩ := adjMatrix_mulVec_doubleStarVec n a
  have hrow := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
    (doubleStarGraph n).metropolisMatrix_mem_doublyStochastic).1
  have hm_eq : ∀ u, ((doubleStarGraph n).metropolisMatrix *ᵥ doubleStarVec n a) u =
      (((doubleStarGraph n).adjMatrix ℝ *ᵥ doubleStarVec n a) u +
        if u.2 = 0 then 0 else (n : ℝ) * doubleStarVec n a u) / ((n : ℝ) + 1) := fun u ↦ by
    simp only [Matrix.mulVec, dotProduct, metropolisMatrix_doubleStarGraph_apply,
      div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1; simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
    by_cases hu : u.2 = 0
    · simp [hu]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), Finset.sum_eq_zero fun w hw ↦ by
        simp [(Finset.ne_of_mem_erase hw).symm], add_zero]; simp [hu]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hquad : doubleStarVec n a ⬝ᵥ ((doubleStarGraph n).metropolisMatrix *ᵥ doubleStarVec n a) =
      2 * ((n : ℝ) ^ 2 * (1 / a) ^ 2 + 2 * (n : ℝ) * (1 / a) - 1) / ((n : ℝ) + 1) := by
    rw [dotProduct, sum_doubleStar]; simp_rw [hm_eq]; rw [hf0, ht0]
    simp only [hfs, hts, Fin.succ_ne_zero, ↓reduceIte, doubleStarVec_false_zero,
      doubleStarVec_false_succ, doubleStarVec_true_zero, doubleStarVec_true_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc', ← add_div]
    congr 1; ring
  rw [moranI_of_mem_rowStochastic hrow,
    centerVec_eq_self_of_mem_meanZeroSubspace (doubleStarVec_mem_meanZeroSubspace n a),
    hquad, dotProduct_doubleStarVec_self]
  field_simp [hn1, show 1 + (n : ℝ) * (1 / a) ^ 2 ≠ 0 by positivity]

/-- Closed-form adjacency Moran's $\mathcal{I}$ of `doubleStarVec n a` when `a ≠ 0`. -/
theorem moranI_adjMatrix_doubleStarVec (n : ℕ) {a : ℝ} (ha : a ≠ 0) :
    moranI ((doubleStarGraph n).adjMatrix ℝ) (doubleStarVec n a) =
      (((n : ℝ) + 1) * (2 * (n : ℝ) * a - a ^ 2)) / ((2 * (n : ℝ) + 1) * ((n : ℝ) + a ^ 2)) := by
  rw [moranI_adjMatrix_doubleStarVec_raw]
  field_simp [ha, show (2 * (n : ℝ) + 1) ≠ 0 by positivity,
    show (n : ℝ) + a ^ 2 ≠ 0 by positivity]; ring
/-- Closed-form walk-matrix Moran's $\mathcal{I}$ of `doubleStarVec n a` when `a ≠ 0`. -/
theorem moranI_walkMatrix_doubleStarVec (n : ℕ) {a : ℝ} (ha : a ≠ 0) :
    moranI (doubleStarGraph n).walkMatrix (doubleStarVec n a) =
      ((n : ℝ) * ((n : ℝ) + 2) * a - a ^ 2) / (((n : ℝ) + 1) * ((n : ℝ) + a ^ 2)) := by
  rw [moranI_walkMatrix_doubleStarVec_raw]
  field_simp [ha, show ((n : ℝ) + 1) ≠ 0 by positivity,
    show (n : ℝ) + a ^ 2 ≠ 0 by positivity]; ring
/-- Closed-form Laplacian Moran's $\mathcal{I}$ of `doubleStarVec n a` when `a ≠ 0`. -/
theorem moranI_lapMatrix_doubleStarVec (n : ℕ) {a : ℝ} (ha : a ≠ 0) :
    moranI ((doubleStarGraph n).lapMatrix ℝ) (doubleStarVec n a) =
      (((n : ℝ) + 1) * (2 * a ^ 2 + (n : ℝ) * (a - 1) ^ 2)) /
        (2 * (2 * (n : ℝ) + 1) * ((n : ℝ) + a ^ 2)) := by
  rw [moranI_lapMatrix_doubleStarVec_raw]
  field_simp [ha, show (2 * (n : ℝ) + 1) ≠ 0 by positivity,
    show (n : ℝ) + a ^ 2 ≠ 0 by positivity]; ring
/-- Closed-form Metropolis Moran's $\mathcal{I}$ of `doubleStarVec n a` when `a ≠ 0`. -/
theorem moranI_metropolisMatrix_doubleStarVec (n : ℕ) {a : ℝ} (ha : a ≠ 0) :
    moranI (doubleStarGraph n).metropolisMatrix (doubleStarVec n a) =
      ((n : ℝ) ^ 2 + 2 * (n : ℝ) * a - a ^ 2) / (((n : ℝ) + 1) * ((n : ℝ) + a ^ 2)) := by
  rw [moranI_metropolisMatrix_doubleStarVec_raw]
  field_simp [ha, show ((n : ℝ) + 1) ≠ 0 by positivity,
    show (n : ℝ) + a ^ 2 ≠ 0 by positivity]; ring

private lemma tendsto_quadratic_rat (p₂ p₁ p₀ q₂ q₁ q₀ : ℝ) (hq₂ : q₂ ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ (p₂ * (n : ℝ) ^ 2 + p₁ * (n : ℝ) + p₀) /
        (q₂ * (n : ℝ) ^ 2 + q₁ * (n : ℝ) + q₀)) Filter.atTop (𝓝 (p₂ / q₂)) := by
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Filter.Tendsto (fun n : ℕ ↦ p₂ + p₁ * (n : ℝ)⁻¹ + p₀ * ((n : ℝ)⁻¹) ^ 2)
      Filter.atTop (𝓝 p₂) := by
    simpa using (tendsto_const_nhds.add (hinv.const_mul p₁)).add ((hinv.pow 2).const_mul p₀)
  have hden : Filter.Tendsto (fun n : ℕ ↦ q₂ + q₁ * (n : ℝ)⁻¹ + q₀ * ((n : ℝ)⁻¹) ^ 2)
      Filter.atTop (𝓝 q₂) := by
    simpa using (tendsto_const_nhds.add (hinv.const_mul q₁)).add ((hinv.pow 2).const_mul q₀)
  refine (hnum.div hden hq₂).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Pi.div_apply]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
/-- For `a ≠ 0`, `moranI ((doubleStarGraph n).adjMatrix ℝ) (doubleStarVec n a)` tends to `a`. -/
theorem tendsto_moranI_adjMatrix_doubleStarVec {a : ℝ} (ha : a ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ moranI ((doubleStarGraph n).adjMatrix ℝ) (doubleStarVec n a))
      Filter.atTop (𝓝 a) := by
  have hlim := tendsto_quadratic_rat (2 * a) (2 * a - a ^ 2) (-a ^ 2) 2 (2 * a ^ 2 + 1) (a ^ 2)
    (by norm_num)
  rw [show 2 * a / 2 = a by ring] at hlim
  exact hlim.congr fun n ↦ by rw [moranI_adjMatrix_doubleStarVec n ha]; congr 1 <;> ring
/-- For `a ≠ 0`, `moranI (doubleStarGraph n).walkMatrix (doubleStarVec n a)` tends to `a`. -/
theorem tendsto_moranI_walkMatrix_doubleStarVec {a : ℝ} (ha : a ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ moranI (doubleStarGraph n).walkMatrix (doubleStarVec n a))
      Filter.atTop (𝓝 a) := by
  have hlim := tendsto_quadratic_rat a (2 * a) (-a ^ 2) 1 (a ^ 2 + 1) (a ^ 2) (by norm_num)
  rw [div_one] at hlim
  exact hlim.congr fun n ↦ by rw [moranI_walkMatrix_doubleStarVec n ha]; congr 1 <;> ring
/-- For `a ≠ 0`, `moranI ((doubleStarGraph n).lapMatrix ℝ) (doubleStarVec n a)` tends to
`(1 / 4) * (a - 1) ^ 2`. -/
theorem tendsto_moranI_lapMatrix_doubleStarVec {a : ℝ} (ha : a ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ moranI ((doubleStarGraph n).lapMatrix ℝ) (doubleStarVec n a))
      Filter.atTop (𝓝 ((1 / 4 : ℝ) * (a - 1) ^ 2)) := by
  have hlim := tendsto_quadratic_rat ((a - 1) ^ 2) ((a - 1) ^ 2 + 2 * a ^ 2) (2 * a ^ 2) 4
    (4 * a ^ 2 + 2) (2 * a ^ 2) (by norm_num)
  rw [show (a - 1) ^ 2 / 4 = (1 / 4 : ℝ) * (a - 1) ^ 2 by ring] at hlim
  exact hlim.congr fun n ↦ by rw [moranI_lapMatrix_doubleStarVec n ha]; congr 1 <;> ring
/-- For `a ≠ 0`, `moranI (doubleStarGraph n).metropolisMatrix (doubleStarVec n a)` tends to `1`. -/
theorem tendsto_moranI_metropolisMatrix_doubleStarVec {a : ℝ} (ha : a ≠ 0) :
    Filter.Tendsto
      (fun n : ℕ ↦ moranI (doubleStarGraph n).metropolisMatrix (doubleStarVec n a))
      Filter.atTop (𝓝 1) := by
  have hlim := tendsto_quadratic_rat 1 (2 * a) (-a ^ 2) 1 (a ^ 2 + 1) (a ^ 2) (by norm_num)
  rw [div_one] at hlim
  exact hlim.congr fun n ↦ by rw [moranI_metropolisMatrix_doubleStarVec n ha]; congr 1 <;> ring
/-- Closed-form adjacency Moran's $\mathcal{I}$ of `doubleStarHubVec n`. -/
theorem moranI_adjMatrix_doubleStarHubVec (n : ℕ) :
    moranI ((doubleStarGraph n).adjMatrix ℝ) (doubleStarHubVec n) =
      -((n : ℝ) + 1) / (2 * (n : ℝ) + 1) := by
  rw [doubleStarHubVec_eq_doubleStarVec_zero, moranI_adjMatrix_doubleStarVec_raw]
  simp only [div_zero, mul_zero, zero_sub, mul_neg, mul_one, zero_pow two_ne_zero, add_zero]
/-- As `n → ∞`, `moranI ((doubleStarGraph n).adjMatrix ℝ) (doubleStarHubVec n)` tends to `-1 / 2`.
-/
theorem tendsto_moranI_adjMatrix_doubleStarHubVec :
    Filter.Tendsto
      (fun n : ℕ ↦ moranI ((doubleStarGraph n).adjMatrix ℝ) (doubleStarHubVec n))
      Filter.atTop (𝓝 (-1 / 2 : ℝ)) := by
  refine (tendsto_quadratic_rat (-1) (-1) 0 2 1 0 (by norm_num)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [moranI_adjMatrix_doubleStarHubVec]
  field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), show (2 * (n : ℝ) + 1) ≠ 0 by positivity]
  ring
/-- `moranI ((doubleStarGraph n).adjMatrix ℝ) (doubleStarHubVec n)` does not tend to `-1 / 4`. -/
theorem not_tendsto_moranI_adjMatrix_doubleStarHubVec_neg_quarter :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ moranI ((doubleStarGraph n).adjMatrix ℝ) (doubleStarHubVec n))
      Filter.atTop (𝓝 (-1 / 4 : ℝ)) := fun hbad ↦ by
  have heq := tendsto_nhds_unique tendsto_moranI_adjMatrix_doubleStarHubVec hbad; norm_num at heq
/-- Closed-form walk-matrix Moran's $\mathcal{I}$ of `doubleStarHubVec n`. -/
theorem moranI_walkMatrix_doubleStarHubVec (n : ℕ) :
    moranI (doubleStarGraph n).walkMatrix (doubleStarHubVec n) = -1 / ((n : ℝ) + 1) := by
  rw [doubleStarHubVec_eq_doubleStarVec_zero, moranI_walkMatrix_doubleStarVec_raw]; simp
/-- As `n → ∞`, `moranI (doubleStarGraph n).walkMatrix (doubleStarHubVec n)` tends to `0`. -/
theorem tendsto_moranI_walkMatrix_doubleStarHubVec :
    Filter.Tendsto (fun n : ℕ ↦ moranI (doubleStarGraph n).walkMatrix (doubleStarHubVec n))
      Filter.atTop (𝓝 0) := by
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hinv : Filter.Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹ : ℝ)) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  exact hinv.congr fun n ↦ by rw [moranI_walkMatrix_doubleStarHubVec, neg_div, one_div]
/-- Closed-form Laplacian Moran's $\mathcal{I}$ of `doubleStarHubVec n`. -/
theorem moranI_lapMatrix_doubleStarHubVec (n : ℕ) :
    moranI ((doubleStarGraph n).lapMatrix ℝ) (doubleStarHubVec n) =
      ((n : ℝ) + 1) * ((n : ℝ) + 2) / (4 * (n : ℝ) + 2) := by
  rw [doubleStarHubVec_eq_doubleStarVec_zero, moranI_lapMatrix_doubleStarVec_raw]
  simp only [div_zero, sub_zero, one_pow, mul_one, zero_pow two_ne_zero, mul_zero, add_zero]
  field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity,
    show (4 * (n : ℝ) + 2) ≠ 0 by positivity]; ring
/-- As `n → ∞`, `moranI ((doubleStarGraph n).lapMatrix ℝ) (doubleStarHubVec n)` diverges to `+∞`. -/
theorem tendsto_moranI_lapMatrix_doubleStarHubVec :
    Filter.Tendsto
      (fun n : ℕ ↦ moranI ((doubleStarGraph n).lapMatrix ℝ) (doubleStarHubVec n))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_natCast_atTop_atTop.atTop_div_const (by positivity : (0 : ℝ) < 4))
  rw [moranI_lapMatrix_doubleStarHubVec, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]
/-- Closed-form Metropolis Moran's $\mathcal{I}$ of `doubleStarHubVec n`. -/
theorem moranI_metropolisMatrix_doubleStarHubVec (n : ℕ) :
    moranI (doubleStarGraph n).metropolisMatrix (doubleStarHubVec n) =
      -1 / ((n : ℝ) + 1) := by
  rw [doubleStarHubVec_eq_doubleStarVec_zero, moranI_metropolisMatrix_doubleStarVec_raw]; simp
/-- As `n → ∞`, `moranI (doubleStarGraph n).metropolisMatrix (doubleStarHubVec n)` tends to `0`. -/
theorem tendsto_moranI_metropolisMatrix_doubleStarHubVec :
    Filter.Tendsto
      (fun n : ℕ ↦ moranI (doubleStarGraph n).metropolisMatrix (doubleStarHubVec n))
      Filter.atTop (𝓝 0) :=
  tendsto_moranI_walkMatrix_doubleStarHubVec.congr fun n ↦ by
    rw [moranI_walkMatrix_doubleStarHubVec, moranI_metropolisMatrix_doubleStarHubVec]
/-- On `doubleStarGraph 4`, `moranI walkMatrix (doubleStarVec 4 2) = 11 / 10`. -/
theorem moranI_walkMatrix_doubleStarGraph_four_two :
    moranI (doubleStarGraph 4).walkMatrix (doubleStarVec 4 2) = 11 / 10 := by
  rw [moranI_walkMatrix_doubleStarVec 4 (by norm_num)]; norm_num
/-- On `doubleStarGraph 4`, `1 < moranI walkMatrix (doubleStarVec 4 2)`. -/
theorem moranI_walkMatrix_doubleStarGraph_four_gt_one :
    1 < moranI (doubleStarGraph 4).walkMatrix (doubleStarVec 4 2) := by
  rw [moranI_walkMatrix_doubleStarGraph_four_two]; norm_num
/-- On `doubleStarGraph 4`, `moranI walkMatrix (doubleStarVec 4 (-2)) = -13 / 10`. -/
theorem moranI_walkMatrix_doubleStarGraph_four_neg_two :
    moranI (doubleStarGraph 4).walkMatrix (doubleStarVec 4 (-2)) = -13 / 10 := by
  rw [moranI_walkMatrix_doubleStarVec 4 (by norm_num)]; norm_num
/-- On `doubleStarGraph 4`, `moranI walkMatrix (doubleStarVec 4 (-2)) < -1`. -/
theorem moranI_walkMatrix_doubleStarGraph_four_lt_neg_one :
    moranI (doubleStarGraph 4).walkMatrix (doubleStarVec 4 (-2)) < -1 := by
  rw [moranI_walkMatrix_doubleStarGraph_four_neg_two]; norm_num

private lemma exists_mem_of_tendsto_all_real (S : ℕ → Set ℝ) (F : ℕ → ℝ → ℝ)
    (hlim : ∀ {a : ℝ}, a ≠ 0 → Filter.Tendsto (fun n ↦ F n a) Filter.atTop (𝓝 a))
    (hIcc : ∀ n, ∃ l u, S n = Set.Icc l u) (hmem : ∀ n a, F n a ∈ S n) (r : ℝ) :
    ∃ n : ℕ, r ∈ S n := by
  let a_lo : ℝ := min r 0 - 1; let a_hi : ℝ := max r 0 + 1
  have hlo_ev := (hlim (a := a_lo) (by dsimp [a_lo]; linarith [min_le_right r 0])).eventually
    (gt_mem_nhds (by dsimp [a_lo]; linarith [min_le_left r 0] : a_lo < r))
  have hhi_ev := (hlim (a := a_hi) (by dsimp [a_hi]; linarith [le_max_right r 0])).eventually
    (lt_mem_nhds (by dsimp [a_hi]; linarith [le_max_left r 0] : r < a_hi))
  obtain ⟨n, hn_lo, hn_hi⟩ := (hlo_ev.and hhi_ev).exists; obtain ⟨l, u, hSn⟩ := hIcc n
  have h1 := hmem n a_lo; have h2 := hmem n a_hi
  rw [hSn] at h1 h2; exact ⟨n, hSn ▸ ⟨h1.1.trans hn_lo.le, hn_hi.le.trans h2.2⟩⟩
/-- Every `r : ℝ` belongs to `moranRange ((doubleStarGraph n).adjMatrix ℝ)` for some `n : ℕ`. -/
theorem forall_real_exists_doubleStarGraph_mem_moranRange_adjMatrix (r : ℝ) :
    ∃ n : ℕ, r ∈ moranRange ((doubleStarGraph n).adjMatrix ℝ) :=
  exists_mem_of_tendsto_all_real (fun n ↦ moranRange ((doubleStarGraph n).adjMatrix ℝ))
    (fun n a ↦ moranI ((doubleStarGraph n).adjMatrix ℝ) (doubleStarVec n a))
    (fun ha ↦ tendsto_moranI_adjMatrix_doubleStarVec ha)
    (fun n ↦ by
      obtain ⟨_, _, hB, -⟩ :=
        exists_isPiOrthonormalGenBasis_of_isSymm (doubleStarGraph n).isSymm_adjMatrix
      exact ⟨_, _, hB.moranRange_eq_Icc (by simp)⟩)
    (fun n a ↦ ⟨doubleStarVec n a, doubleStarVec_mem_meanZeroSubspace n a,
      doubleStarVec_ne_zero n a, rfl⟩) r
/-- Every `r : ℝ` belongs to `moranRange (doubleStarGraph n).walkMatrix` for some `n : ℕ`. -/
theorem forall_real_exists_doubleStarGraph_mem_moranRange_walkMatrix (r : ℝ) :
    ∃ n : ℕ, r ∈ moranRange (doubleStarGraph n).walkMatrix :=
  exists_mem_of_tendsto_all_real (fun n ↦ moranRange (doubleStarGraph n).walkMatrix)
    (fun n a ↦ moranI (doubleStarGraph n).walkMatrix (doubleStarVec n a))
    (fun ha ↦ tendsto_moranI_walkMatrix_doubleStarVec ha)
    (fun n ↦ by
      obtain ⟨_, _, hB, -⟩ :=
        exists_isPiOrthonormalGenBasis_of_isSymm (isSymm_symmPart (doubleStarGraph n).walkMatrix)
      exact ⟨_, _, moranRange_walkMatrix_eq_Icc_of_pos_degree (doubleStarGraph n) (by simp)
        (degree_doubleStarGraph_pos n) hB⟩)
    (fun n a ↦ ⟨doubleStarVec n a, doubleStarVec_mem_meanZeroSubspace n a,
      doubleStarVec_ne_zero n a, rfl⟩) r
/-- Every `r > 0` belongs to `moranRange ((doubleStarGraph n).lapMatrix ℝ)` for some `n : ℕ`. -/
theorem forall_pos_exists_doubleStarGraph_mem_moranRange_lapMatrix {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, r ∈ moranRange ((doubleStarGraph n).lapMatrix ℝ) := by
  have hlim0 : Filter.Tendsto
      (fun n : ℕ ↦ moranI ((doubleStarGraph n).lapMatrix ℝ) (doubleStarVec n 1))
      Filter.atTop (𝓝 0) := by simpa using tendsto_moranI_lapMatrix_doubleStarVec one_ne_zero
  obtain ⟨n, hn_lo, hn_hi⟩ := ((hlim0.eventually (gt_mem_nhds hr)).and
    (tendsto_moranI_lapMatrix_doubleStarHubVec.eventually_ge_atTop r)).exists
  obtain ⟨_, _, hB, -⟩ :=
    exists_isPiOrthonormalGenBasis_of_isSymm ((doubleStarGraph n).isSymm_lapMatrix ℝ)
  have hmem_lo : moranI ((doubleStarGraph n).lapMatrix ℝ) (doubleStarVec n 1) ∈
      moranRange ((doubleStarGraph n).lapMatrix ℝ) :=
    ⟨doubleStarVec n 1, doubleStarVec_mem_meanZeroSubspace n 1, doubleStarVec_ne_zero n 1, rfl⟩
  have hmem_hi : moranI ((doubleStarGraph n).lapMatrix ℝ) (doubleStarHubVec n) ∈
      moranRange ((doubleStarGraph n).lapMatrix ℝ) :=
    ⟨doubleStarHubVec n, doubleStarHubVec_mem_meanZeroSubspace n, doubleStarHubVec_ne_zero n, rfl⟩
  refine ⟨n, ?_⟩; rw [hB.moranRange_eq_Icc (by simp)] at hmem_lo hmem_hi ⊢
  exact ⟨hmem_lo.1.trans hn_lo.le, hn_hi.trans hmem_hi.2⟩
/-- On `Bool × Fin 2`, `(⊥ : SimpleGraph Bool) □ K₂` has nonempty edge set and `0 ∈ moranRange L`.
-/
theorem zero_mem_moranRange_lapMatrix_disconnected_bool_fin_two :
    let G : SimpleGraph (Bool × Fin 2) := (⊥ : SimpleGraph Bool) □ (⊤ : SimpleGraph (Fin 2))
    G.edgeFinset.Nonempty ∧ 0 ∈ moranRange (G.lapMatrix ℝ) := by
  intro G; refine ⟨⟨s((false, 0), (false, 1)), by rw [mem_edgeFinset, mem_edgeSet]; simp [G,
    boxProd_adj]⟩, ?_⟩
  let x : Bool × Fin 2 → ℝ := fun u ↦ if u.1 then 1 else -1
  have hx_mem : x ∈ meanZeroSubspace (Bool × Fin 2) := by
    rw [mem_meanZeroSubspace_iff, sum_doubleStar 1]; simp [x]
  have hx_ne : x ≠ 0 := fun h0 ↦ by have h := congr_fun h0 (true, 0); simp [x] at h
  have hlap0 : G.lapMatrix ℝ *ᵥ x = 0 := G.lapMatrix_mulVec_eq_zero_iff_forall_adj.mpr
    fun _ _ hadj ↦ by rcases boxProd_adj.mp hadj with ⟨hb, -⟩ | ⟨_, hb⟩ <;>
      [exact hb.elim; simp [x, hb]]
  exact ⟨x, hx_mem, hx_ne, by rw [moranI_of_mem_meanZeroSubspace _ hx_mem, hlap0,
    dotProduct_zero, mul_zero, zero_div]⟩
/-- Every `r ≥ 0` belongs to `moranRange (G.lapMatrix ℝ)` for some finite graph with nonempty edge
set on `Bool × Fin (n + 1)`. -/
theorem forall_nonneg_exists_graph_mem_moranRange_lapMatrix {r : ℝ} (hr : 0 ≤ r) :
    ∃ (n : ℕ) (G : SimpleGraph (Bool × Fin (n + 1))) (_ : DecidableRel G.Adj),
      G.edgeFinset.Nonempty ∧ r ∈ moranRange (G.lapMatrix ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · obtain ⟨hne, h0⟩ := zero_mem_moranRange_lapMatrix_disconnected_bool_fin_two
    exact ⟨1, (⊥ : SimpleGraph Bool) □ (⊤ : SimpleGraph (Fin 2)), inferInstance, hne, h0⟩
  · obtain ⟨n, hn⟩ := forall_pos_exists_doubleStarGraph_mem_moranRange_lapMatrix hpos
    exact ⟨n, doubleStarGraph n, inferInstance,
      Finset.card_pos.mp (by rw [card_edgeFinset_doubleStarGraph]; omega), hn⟩
end DoubleStarGraph

/-! ### 3. Laplacian Moran's $\mathcal{I}$ and Extremizers -/

section LaplacianMoranI
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- For every finite simple graph `G` and `v : V → ℝ`, `0 ≤ moranI (G.lapMatrix ℝ) v`. -/
theorem moranI_lapMatrix_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) :
    0 ≤ moranI (G.lapMatrix ℝ) v := by
  rw [moranI_def]
  have hquad : 0 ≤ ProbabilityTheory.centerVec v ⬝ᵥ
      (G.lapMatrix ℝ *ᵥ ProbabilityTheory.centerVec v) := by
    rw [← G.edgeDirichletEnergy_eq_dotProduct_lapMatrix]; exact G.edgeDirichletEnergy_nonneg _
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hquad)
    (mul_nonneg (moranTotalWeight_nonneg _) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))
private lemma exists_lapMatrix_piBasis_and_ascending [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ (μ : Fin (Fintype.card V - 1) → ℝ) (Φ : Fin (Fintype.card V - 1) → V → ℝ)
      (Ψ : Fin (Fintype.card V) → V → ℝ),
      IsPiOrthonormalGenBasis (G.lapMatrix ℝ) μ Φ ∧
        (∀ i, μ i = G.ascLapEigenvalue ⟨Fintype.card V - 1 - i.val, by omega⟩) ∧
        Orthonormal ℝ (WithLp.toLp 2 ∘ Ψ) ∧
        (∀ k, G.lapMatrix ℝ *ᵥ Ψ k = G.ascLapEigenvalue k • Ψ k) ∧
        Ψ ⟨0, Fintype.card_pos⟩ = (Real.sqrt (Fintype.card V : ℝ))⁻¹ • (1 : V → ℝ) ∧
        ∀ k : Fin (Fintype.card V), 0 < k.val → Ψ k ∈ meanZeroSubspace V ∧ Ψ k ≠ 0 := by
  obtain ⟨μ, Φ, hB, hΦ_mem⟩ := exists_isPiOrthonormalGenBasis_of_isSymm (G.isSymm_lapMatrix ℝ)
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
  have hL1 : G.lapMatrix ℝ *ᵥ (1 : V → ℝ) = (0 : ℝ) • (1 : V → ℝ) := by
    rw [zero_smul]; exact G.lapMatrix_mulVec_one_eq_zero ℝ
  have hΦ_eig : ∀ i, G.lapMatrix ℝ *ᵥ Φ i = μ i • Φ i := fun i ↦
    (mulVec_eq_smul_iff_isCenteredGenEigenpair (G.isSymm_lapMatrix ℝ) hL1
      (hΦ_mem i)).mpr (hB.eigenpair i)
  have hΦ_dot : ∀ i j, Φ i ⬝ᵥ Φ j = if i = j then 1 else 0 := fun i j ↦ by
    simpa [centeringProj_mulVec_eq_self_of_sum_eq_zero V
      (mem_meanZeroSubspace_iff.mp (hΦ_mem j))] using hB.dotProduct_centeringProj i j
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ by
    have hq : 0 ≤ Φ i ⬝ᵥ (G.lapMatrix ℝ *ᵥ Φ i) := by
      rw [← G.edgeDirichletEnergy_eq_dotProduct_lapMatrix]; exact G.edgeDirichletEnergy_nonneg _
    simpa [hΦ_eig i, dotProduct_smul, hΦ_dot i i] using hq
  let c : ℝ := (Real.sqrt (Fintype.card V : ℝ))⁻¹
  let Bvec : Fin (Fintype.card V) → EuclideanSpace ℝ V := fun k ↦
    if hk : k.val < Fintype.card V - 1 then WithLp.toLp 2 (Φ ⟨k.val, hk⟩)
    else WithLp.toLp 2 (c • (1 : V → ℝ))
  let lam : Fin (Fintype.card V) → ℝ := fun k ↦
    if hk : k.val < Fintype.card V - 1 then μ ⟨k.val, hk⟩ else 0
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    by_cases hi : i.val < Fintype.card V - 1 <;> by_cases hj : j.val < Fintype.card V - 1
    · simp only [Bvec, hi, hj, ↓reduceDIte, WithLp.ofLp_toLp, hΦ_dot, Fin.ext_iff]
    · simp [Bvec, hi, hj, dotProduct_smul,
        mem_meanZeroSubspace_iff_dotProduct_one.mp (hΦ_mem ⟨i.val, hi⟩),
        show i ≠ j from fun h ↦ hj (h ▸ hi)]
    · rw [dotProduct_comm]; simp [Bvec, hi, hj, dotProduct_smul,
        mem_meanZeroSubspace_iff_dotProduct_one.mp (hΦ_mem ⟨j.val, hj⟩),
        show i ≠ j from fun h ↦ hi (h.symm ▸ hj)]
    · simp only [Bvec, hj, ↓reduceDIte, WithLp.ofLp_toLp, show i = j from Fin.ext (by omega),
        ↓reduceIte, smul_dotProduct, dotProduct_smul, smul_eq_mul, c]
      rw [show (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) by simp [dotProduct]]
      field_simp [hnR.ne']; rw [Real.sq_sqrt hnR.le]
  let B := OrthonormalBasis.mk hB_orth
    (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hBk : ∀ k, B k = Bvec k := fun k ↦ by dsimp [B]; rw [OrthonormalBasis.coe_mk]
  have hBeig : ∀ k, G.lapMatrix ℝ *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    rw [hBk k]; by_cases hk : k.val < Fintype.card V - 1
    · simp only [Bvec, lam, hk, ↓reduceDIte, WithLp.ofLp_toLp]; exact hΦ_eig ⟨k.val, hk⟩
    · simp [Bvec, lam, hk, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ]
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hj : j.val < Fintype.card V - 1
    · have hi : i.val < Fintype.card V - 1 := lt_of_le_of_lt hij hj
      simp only [lam, hi, hj, ↓reduceDIte]; exact hB.antitone hij
    · by_cases hi : i.val < Fintype.card V - 1 <;> simp [lam, hi, hj, hμ_nn]
  have heig0 := eigenvalues₀_eq_of_orthonormalBasis_antitone_local (G.isHermitian_lapMatrix ℝ) B
    lam hlam_anti hBeig
  let Ψ : Fin (Fintype.card V) → V → ℝ := fun k ↦ WithLp.ofLp (Bvec k.rev)
  have horth_Ψ : Orthonormal ℝ (WithLp.toLp 2 ∘ Ψ) := hB_orth.comp _ Fin.revPerm.injective
  refine ⟨μ, Φ, Ψ, hB, fun i ↦ ?_, horth_Ψ, fun k ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · rw [ascLapEigenvalue_apply, heig0]
    have hi : (⟨Fintype.card V - 1 - i.val, by omega⟩ : Fin (Fintype.card V)).rev.val = i.val := by
      simp only [Fin.val_rev]; omega
    have hlt : (⟨Fintype.card V - 1 - i.val, by omega⟩ : Fin (Fintype.card V)).rev.val <
        Fintype.card V - 1 := by rw [hi]; exact i.isLt
    simp only [lam, hlt, ↓reduceDIte]; congr 1; ext; exact hi.symm
  · rw [ascLapEigenvalue_apply, heig0]; simpa [Ψ, hBk k.rev] using hBeig k.rev
  · have hnot : ¬ (⟨0, hn_pos⟩ : Fin (Fintype.card V)).rev.val < Fintype.card V - 1 := by
      simp [Fin.val_rev]
    simp only [Ψ, Bvec, hnot, ↓reduceDIte, WithLp.ofLp_toLp, c]
  · have hk_rev : k.rev.val < Fintype.card V - 1 := by simp only [Fin.val_rev]; omega
    have hΨk : Ψ k = Φ ⟨k.rev.val, hk_rev⟩ := by simp only [Ψ, Bvec, hk_rev, ↓reduceDIte]
    exact ⟨hΨk ▸ hΦ_mem _, fun h0 ↦ by have h1 := horth_Ψ.1 k; simp [h0] at h1⟩
/-- Every nonempty finite simple graph `G` admits an ascending orthonormal Laplacian eigenbasis `Ψ`
with `Ψ 0 = (√|V|)⁻¹ • 1` and mean-zero nonzero modes `Ψ k` for `0 < k.val`. -/
theorem exists_orthonormal_lapMatrix_eigenbasis [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ Ψ : Fin (Fintype.card V) → V → ℝ, Orthonormal ℝ (WithLp.toLp 2 ∘ Ψ) ∧
      (∀ k, G.lapMatrix ℝ *ᵥ Ψ k = G.ascLapEigenvalue k • Ψ k) ∧
      Ψ ⟨0, Fintype.card_pos⟩ = (Real.sqrt (Fintype.card V : ℝ))⁻¹ • (1 : V → ℝ) ∧
      ∀ k : Fin (Fintype.card V), 0 < k.val → Ψ k ∈ meanZeroSubspace V ∧ Ψ k ≠ 0 := by
  obtain ⟨_, _, Ψ, -, -, horth, heig, h0, hpos⟩ := exists_lapMatrix_piBasis_and_ascending G
  exact ⟨Ψ, horth, heig, h0, hpos⟩
/-- On `[Nontrivial V]`, `G` admits an ascending orthonormal Laplacian eigenbasis `Ψ` whose
non-constant modes satisfy `moranI L (Ψ k) = (|V| / (4 * |E(G)|)) * G.ascLapEigenvalue k`. -/
theorem exists_orthonormal_lapMatrix_eigenbasis_moranI [Nontrivial V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ Ψ : Fin (Fintype.card V) → V → ℝ, Orthonormal ℝ (WithLp.toLp 2 ∘ Ψ) ∧
      (∀ k, G.lapMatrix ℝ *ᵥ Ψ k = G.ascLapEigenvalue k • Ψ k) ∧
      Ψ ⟨0, Fintype.card_pos⟩ = (Real.sqrt (Fintype.card V : ℝ))⁻¹ • (1 : V → ℝ) ∧
      ∀ k : Fin (Fintype.card V), 0 < k.val → Ψ k ∈ meanZeroSubspace V ∧ Ψ k ≠ 0 ∧
        moranI (G.lapMatrix ℝ) (Ψ k) =
          ((Fintype.card V : ℝ) / (4 * (G.edgeFinset.card : ℝ))) * G.ascLapEigenvalue k := by
  obtain ⟨Ψ, horth, heig, h0, hpos⟩ := exists_orthonormal_lapMatrix_eigenbasis G
  refine ⟨Ψ, horth, heig, h0, fun k hk ↦ ?_⟩; obtain ⟨hmem, hne⟩ := hpos k hk
  have hunit : Ψ k ⬝ᵥ Ψ k = 1 := by
    have h1 := orthonormal_iff_ite.mp horth k k
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1; simpa using h1
  refine ⟨hmem, hne, ?_⟩
  rw [moranI_of_mem_meanZeroSubspace _ hmem, moranTotalWeight_lapMatrix G, heig k,
    dotProduct_smul, smul_eq_mul, hunit, mul_one, mul_one, mul_div_right_comm]
/-- On `[Nontrivial V]`, `moranRange (G.lapMatrix ℝ)` is the closed interval from
`(|V| / (4 * |E(G)|)) * G.algebraicConnectivity` to `(|V| / (4 * |E(G)|)) * G.maxLapEigenvalue`. -/
theorem moranRange_lapMatrix_eq_Icc [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    moranRange (G.lapMatrix ℝ) =
      Set.Icc (((Fintype.card V : ℝ) / (4 * (G.edgeFinset.card : ℝ))) * G.algebraicConnectivity)
        (((Fintype.card V : ℝ) / (4 * (G.edgeFinset.card : ℝ))) * G.maxLapEigenvalue) := by
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  obtain ⟨μ, Φ, _, hB, hμ_eq, -⟩ := exists_lapMatrix_piBasis_and_ascending G
  have hmin : μ ⟨Fintype.card V - 2, by omega⟩ = G.algebraicConnectivity := by
    rw [hμ_eq, ← G.ascLapEigenvalue_one_eq_algebraicConnectivity]; congr 1; ext; dsimp; omega
  have hmax : μ ⟨0, by omega⟩ = G.maxLapEigenvalue := by
    rw [hμ_eq, ← G.ascLapEigenvalue_last_eq_maxLapEigenvalue]; congr 1
  rw [hB.moranRange_eq_Icc hcard, moranTotalWeight_lapMatrix G, hmin, hmax]
/-- Minimum of `moranRange (G.lapMatrix ℝ)` on `[Nontrivial V]`. -/
theorem isLeast_moranRange_lapMatrix [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast (moranRange (G.lapMatrix ℝ))
      (((Fintype.card V : ℝ) / (4 * (G.edgeFinset.card : ℝ))) * G.algebraicConnectivity) := by
  rw [moranRange_lapMatrix_eq_Icc G]
  exact isLeast_Icc (mul_le_mul_of_nonneg_left G.algebraicConnectivity_le_maxLapEigenvalue
    (by positivity))
/-- Maximum of `moranRange (G.lapMatrix ℝ)` on `[Nontrivial V]`. -/
theorem isGreatest_moranRange_lapMatrix [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsGreatest (moranRange (G.lapMatrix ℝ))
      (((Fintype.card V : ℝ) / (4 * (G.edgeFinset.card : ℝ))) * G.maxLapEigenvalue) := by
  rw [moranRange_lapMatrix_eq_Icc G]
  exact isGreatest_Icc (mul_le_mul_of_nonneg_left G.algebraicConnectivity_le_maxLapEigenvalue
    (by positivity))
end LaplacianMoranI

section LaplacianConnectivityIff
/-- On `[Nontrivial V]`, `(|V| / (4 * |E(G)|)) * G.algebraicConnectivity > 0 ↔ G.Connected`. -/
theorem algebraicConnectivity_moranI_pos_iff_connected {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < ((Fintype.card V : ℝ) / (4 * (G.edgeFinset.card : ℝ))) * G.algebraicConnectivity ↔
      G.Connected := by
  classical
  refine ⟨fun hpos ↦ ?_, fun hconn ↦ ?_⟩
  · have hs_nn : 0 ≤ (Fintype.card V : ℝ) / (4 * (G.edgeFinset.card : ℝ)) := by positivity
    exact (algebraicConnectivity_pos_iff_connected G).mp (by
      by_contra hle; linarith [mul_nonpos_of_nonneg_of_nonpos hs_nn (not_lt.mp hle)])
  · obtain ⟨u, w, huw⟩ := exists_pair_ne V; obtain ⟨p⟩ := hconn.preconnected u w
    have hedge : 0 < G.edgeFinset.card := by
      cases p with
      | nil => exact False.elim (huw rfl)
      | @cons _ z _ hadj _ =>
        exact Finset.card_pos.mpr ⟨s(u, z), G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)⟩
    exact mul_pos (div_pos (Nat.cast_pos.mpr Fintype.card_pos)
      (mul_pos (by positivity) (Nat.cast_pos.mpr hedge)))
      ((algebraicConnectivity_pos_iff_connected G).mpr hconn)
/-- On `[Nontrivial V]`, `0 < sInf (moranRange (G.lapMatrix ℝ)) ↔ G.Connected`. -/
theorem sInf_moranRange_lapMatrix_pos_iff_connected {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < sInf (moranRange (G.lapMatrix ℝ)) ↔ G.Connected := by
  rw [moranRange_lapMatrix_eq_Icc G, csInf_Icc (mul_le_mul_of_nonneg_left
    G.algebraicConnectivity_le_maxLapEigenvalue (by positivity)),
    algebraicConnectivity_moranI_pos_iff_connected G]
end LaplacianConnectivityIff

section EvenCycleAlternating
/-- Alternating vector `i ↦ (-1) ^ i.val` on `Fin m`. -/
def cycleAlternatingVec (m : ℕ) (i : Fin m) : ℝ := (-1 : ℝ) ^ i.val
lemma cycleAlternatingVec_def (m : ℕ) (i : Fin m) : cycleAlternatingVec m i = (-1 : ℝ) ^ i.val :=
  rfl
@[simp, grind =] lemma cycleAlternatingVec_apply (m : ℕ) (i : Fin m) :
    cycleAlternatingVec m i = (-1 : ℝ) ^ i.val := rfl
/-- On `Fin (2 * k)`, `cycleAlternatingVec (2 * k)` belongs to `meanZeroSubspace`. -/
theorem cycleAlternatingVec_mem_meanZeroSubspace (k : ℕ) :
    cycleAlternatingVec (2 * k) ∈ meanZeroSubspace (Fin (2 * k)) := by
  rw [mem_meanZeroSubspace_iff]; simp only [cycleAlternatingVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ (-1 : ℝ) ^ x)]
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add, pow_succ]; ring
private lemma isRegularOfDegree_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).IsRegularOfDegree 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩; exact fun _ ↦ cycleGraph_degree_three_le
private lemma lapMatrix_mulVec_cycleAlternatingVec_of_even {m : ℕ} (hm : 3 ≤ m) (heven : Even m) :
    (cycleGraph m).lapMatrix ℝ *ᵥ cycleAlternatingVec m = (4 : ℝ) • cycleAlternatingVec m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩; obtain ⟨t, ht⟩ := heven
  ext x; rw [lapMatrix_mulVec_apply, cycleGraph_degree_three_le, cycleGraph_neighborFinset,
    Pi.smul_apply, smul_eq_mul]
  have hne : x - 1 ≠ x + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc x, left_eq_add]; exact ne_of_beq_false rfl
  rw [Finset.sum_pair hne]; have h1 : (1 : Fin (n + 3)).val = 1 := by simp
  have hsub : cycleAlternatingVec (n + 3) (x - 1) = -cycleAlternatingVec (n + 3) x := by
    simp only [cycleAlternatingVec_apply, Fin.val_sub, h1]
    by_cases hx0 : x.val = 0
    · rw [hx0, show (n + 3 - 1 + 0) % (n + 3) = n + 2 from Nat.mod_eq_of_lt (by omega)]
      simp [Odd.neg_one_pow (⟨t - 1, by omega⟩ : Odd (n + 2))]
    · have hxlt := x.isLt; rw [show n + 3 - 1 + x.val = (x.val - 1) + (n + 3) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      conv_rhs => rw [show x.val = (x.val - 1) + 1 by omega, pow_succ]
      ring
  have hadd : cycleAlternatingVec (n + 3) (x + 1) = -cycleAlternatingVec (n + 3) x := by
    simp only [cycleAlternatingVec_apply, Fin.val_add, h1]
    by_cases hxl : x.val = n + 2
    · rw [hxl, show (n + 2 + 1) % (n + 3) = 0 by simp]
      simp [Odd.neg_one_pow (⟨t - 1, by omega⟩ : Odd (n + 2))]
    · have hxlt := x.isLt; rw [Nat.mod_eq_of_lt (by omega), pow_succ]; ring
  rw [hsub, hadd]; push_cast; ring
/-- On `cycleGraph (2 * k)` (`2 ≤ k`), `cycleAlternatingVec (2 * k)` is a Laplacian eigenvector with
eigenvalue `4 = maxLapEigenvalue`. -/
theorem lapMatrix_mulVec_cycleGraph_even_alternating {k : ℕ} (hk : 2 ≤ k) :
    (cycleGraph (2 * k)).lapMatrix ℝ *ᵥ cycleAlternatingVec (2 * k) =
      (4 : ℝ) • cycleAlternatingVec (2 * k) ∧ (cycleGraph (2 * k)).maxLapEigenvalue = 4 :=
  ⟨lapMatrix_mulVec_cycleAlternatingVec_of_even (by omega) ⟨k, by ring⟩,
    maxLapEigenvalue_cycleGraph_of_even (by omega) ⟨k, by ring⟩⟩
/-- On `cycleGraph (2 * k)` (`2 ≤ k`), `cycleAlternatingVec` achieves `moranI L = 1`. -/
theorem moranI_lapMatrix_cycleGraph_even_alternating {k : ℕ} (hk : 2 ≤ k) :
    moranI ((cycleGraph (2 * k)).lapMatrix ℝ) (cycleAlternatingVec (2 * k)) = 1 := by
  have hreg := isRegularOfDegree_cycleGraph (m := 2 * k) (by omega)
  have hedges : 2 * (cycleGraph (2 * k)).edgeFinset.card = (2 * k) * 2 := by
    rw [← (cycleGraph (2 * k)).sum_degrees_eq_twice_card_edges]; simp [hreg.degree_eq]
  have hsq : cycleAlternatingVec (2 * k) ⬝ᵥ cycleAlternatingVec (2 * k) = 2 * (k : ℝ) := by
    rw [dotProduct]
    have hterm : ∀ i : Fin (2 * k),
        cycleAlternatingVec (2 * k) i * cycleAlternatingVec (2 * k) i = 1 := fun i ↦ by
      rw [cycleAlternatingVec_apply, ← pow_add, ← two_mul, pow_mul]; norm_num
    simp_rw [hterm]; simp
  rw [moranI_of_mem_meanZeroSubspace _ (cycleAlternatingVec_mem_meanZeroSubspace k),
    (lapMatrix_mulVec_cycleGraph_even_alternating hk).1, dotProduct_smul, smul_eq_mul,
    moranTotalWeight_lapMatrix (cycleGraph (2 * k)), show (cycleGraph (2 * k)).edgeFinset.card =
      2 * k by omega, hsq]
  simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [show (k : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
/-- On `cycleGraph (2 * k)` (`2 ≤ k`), `cycleAlternatingVec` achieves `moranI A = -1`. -/
theorem moranI_adjMatrix_cycleGraph_even_alternating {k : ℕ} (hk : 2 ≤ k) :
    moranI ((cycleGraph (2 * k)).adjMatrix ℝ) (cycleAlternatingVec (2 * k)) = -1 := by
  have hreg := isRegularOfDegree_cycleGraph (m := 2 * k) (by omega)
  have hc_ne : ProbabilityTheory.centerVec (cycleAlternatingVec (2 * k)) ≠ 0 := by
    rw [centerVec_eq_self_of_mem_meanZeroSubspace
      (cycleAlternatingVec_mem_meanZeroSubspace k)]
    exact fun h0 ↦ by have h := congr_fun h0 ⟨0, by omega⟩; simp at h
  rw [moranI_adjMatrix_eq_one_sub_two_mul_lapMatrix_of_isRegularOfDegree hreg (by omega) hc_ne,
    moranI_lapMatrix_cycleGraph_even_alternating hk]; norm_num
end EvenCycleAlternating

/-! ### 4. Graph Dirichlet Energy and Continuum Torus Fourier–Parseval -/

section GraphDirichletEnergy
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Square-root graph Dirichlet energy $\mathcal{E}(v) = \sqrt{v^\top L v}$ of `G.lapMatrix ℝ`. -/
noncomputable def graphDirichletEnergy (v : V → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v))
lemma graphDirichletEnergy_def (v : V → ℝ) :
    graphDirichletEnergy G v = Real.sqrt (v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v)) := rfl
/-- `graphDirichletEnergy` equals `Real.sqrt (G.edgeDirichletEnergy v)`. -/
theorem graphDirichletEnergy_eq_sqrt_edgeDirichletEnergy (v : V → ℝ) :
    graphDirichletEnergy G v = Real.sqrt (G.edgeDirichletEnergy v) := by
  rw [graphDirichletEnergy_def, G.edgeDirichletEnergy_eq_dotProduct_lapMatrix]
/-- Edge-sum representation $\mathcal{E}(v) = \sqrt{\sum_{\{u, w\} \in E(G)} (v_u - v_w)^2}$. -/
theorem graphDirichletEnergy_eq_sqrt_sum_edgeFinset (v : V → ℝ) :
    graphDirichletEnergy G v = Real.sqrt
      (∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u w ↦ (v u - v w) ^ 2, fun _ _ ↦ by ring⟩ e) := by
  rw [graphDirichletEnergy_def, G.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset]
@[simp, grind =] theorem graphDirichletEnergy_zero : graphDirichletEnergy G 0 = 0 := by
  simp [graphDirichletEnergy_eq_sqrt_edgeDirichletEnergy]
@[simp] theorem graphDirichletEnergy_const (c : ℝ) : graphDirichletEnergy G (fun _ ↦ c) = 0 := by
  simp [graphDirichletEnergy_eq_sqrt_edgeDirichletEnergy]
@[simp, grind =] theorem graphDirichletEnergy_one : graphDirichletEnergy G 1 = 0 :=
  graphDirichletEnergy_const G 1
/-- Nonnegativity of `graphDirichletEnergy`. -/
theorem graphDirichletEnergy_nonneg (v : V → ℝ) : 0 ≤ graphDirichletEnergy G v :=
  Real.sqrt_nonneg _
/-- `graphDirichletEnergy G v ^ 2` recovers `v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v)`. -/
theorem sq_graphDirichletEnergy (v : V → ℝ) :
    graphDirichletEnergy G v ^ 2 = v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) := by
  rw [graphDirichletEnergy_def, Real.sq_sqrt (by
    rw [← G.edgeDirichletEnergy_eq_dotProduct_lapMatrix]; exact G.edgeDirichletEnergy_nonneg v)]
/-- `graphDirichletEnergy G v = 0` iff `v` is constant on connected components of `G`. -/
theorem graphDirichletEnergy_eq_zero_iff_forall_reachable (v : V → ℝ) :
    graphDirichletEnergy G v = 0 ↔ ∀ x y : V, G.Reachable x y → v x = v y := by
  rw [graphDirichletEnergy_eq_sqrt_edgeDirichletEnergy,
    Real.sqrt_eq_zero (G.edgeDirichletEnergy_nonneg v),
    G.edgeDirichletEnergy_eq_zero_iff_forall_reachable]
/-- Modal formula `graphDirichletEnergy G v = Real.sqrt (∑ i, (Ψ i ⬝ᵥ v) ^ 2 * G.ascLapEigenvalue
i)` in any orthonormal Laplacian eigenbasis `Ψ`. -/
theorem graphDirichletEnergy_eq_sqrt_sum_eigenbasis {Ψ : Fin (Fintype.card V) → V → ℝ}
    (horth : Orthonormal ℝ (WithLp.toLp 2 ∘ Ψ))
    (heig : ∀ i, G.lapMatrix ℝ *ᵥ Ψ i = G.ascLapEigenvalue i • Ψ i) (v : V → ℝ) :
    graphDirichletEnergy G v = Real.sqrt (∑ i, (Ψ i ⬝ᵥ v) ^ 2 * G.ascLapEigenvalue i) := by
  let B := OrthonormalBasis.mk horth
    (horth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hBi : ∀ i, ⇑(B i) = Ψ i := fun i ↦ by dsimp [B]; rw [OrthonormalBasis.coe_mk]; rfl
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 v
  have hrepr_x : ∀ i, B.repr x i = Ψ i ⬝ᵥ v := fun i ↦ by
    rw [B.repr_apply_apply]; change ⟪B i, WithLp.toLp 2 v⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hBi i, dotProduct_comm]
  have hrepr_L : ∀ i, B.repr (WithLp.toLp 2 (G.lapMatrix ℝ *ᵥ v)) i =
      (Ψ i ⬝ᵥ v) * G.ascLapEigenvalue i := fun i ↦ by
    rw [B.repr_apply_apply]; change ⟪B i, WithLp.toLp 2 (G.lapMatrix ℝ *ᵥ v)⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hBi i, dotProduct_comm,
      ← (G.isSymm_lapMatrix ℝ).dotProduct_mulVec_comm, heig i, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v (Ψ i), mul_comm]
  have hquad : v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) = ∑ i, (Ψ i ⬝ᵥ v) ^ 2 * G.ascLapEigenvalue i := by
    calc v ⬝ᵥ (G.lapMatrix ℝ *ᵥ v)
        = ⟪x, WithLp.toLp 2 (G.lapMatrix ℝ *ᵥ v)⟫_ℝ := by
          rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      _ = ⟪B.repr x, B.repr (WithLp.toLp 2 (G.lapMatrix ℝ *ᵥ v))⟫_ℝ :=
          (B.repr.inner_map_map _ _).symm
      _ = ∑ i, (Ψ i ⬝ᵥ v) ^ 2 * G.ascLapEigenvalue i := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
          simp only [dotProduct, hrepr_x, hrepr_L]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [graphDirichletEnergy_def, hquad]
/-- Absolute-homogeneity `graphDirichletEnergy G (α • v) = |α| * graphDirichletEnergy G v`. -/
theorem graphDirichletEnergy_smul (α : ℝ) (v : V → ℝ) :
    graphDirichletEnergy G (α • v) = |α| * graphDirichletEnergy G v := by
  rw [graphDirichletEnergy_eq_sqrt_edgeDirichletEnergy,
    graphDirichletEnergy_eq_sqrt_edgeDirichletEnergy, edgeDirichletEnergy_smul,
    Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs]
/-- Positive-homogeneity: for `0 ≤ α`,
`graphDirichletEnergy G (α • v) = α * graphDirichletEnergy G v`. -/
theorem graphDirichletEnergy_smul_of_nonneg {α : ℝ} (hα : 0 ≤ α) (v : V → ℝ) :
    graphDirichletEnergy G (α • v) = α * graphDirichletEnergy G v := by
  rw [graphDirichletEnergy_smul G, abs_of_nonneg hα]
/-- Translation invariance of `graphDirichletEnergy` under adding a constant. -/
theorem graphDirichletEnergy_add_const (v : V → ℝ) (c : ℝ) :
    graphDirichletEnergy G (fun x ↦ v x + c) = graphDirichletEnergy G v := by
  rw [graphDirichletEnergy_eq_sqrt_edgeDirichletEnergy, edgeDirichletEnergy_add_const,
    ← graphDirichletEnergy_eq_sqrt_edgeDirichletEnergy]
/-- Translation invariance of `graphDirichletEnergy` under subtracting a constant. -/
theorem graphDirichletEnergy_sub_const (v : V → ℝ) (c : ℝ) :
    graphDirichletEnergy G (fun x ↦ v x - c) = graphDirichletEnergy G v := by
  rw [graphDirichletEnergy_eq_sqrt_edgeDirichletEnergy, edgeDirichletEnergy_sub_const,
    ← graphDirichletEnergy_eq_sqrt_edgeDirichletEnergy]
/-- Zero-centering `v` via `ProbabilityTheory.centerVec` preserves `graphDirichletEnergy`. -/
theorem graphDirichletEnergy_centerVec (v : V → ℝ) :
    graphDirichletEnergy G (ProbabilityTheory.centerVec v) = graphDirichletEnergy G v :=
  graphDirichletEnergy_sub_const G v (ProbabilityTheory.sampleMean v)
/-- Exact bridge `moranI L v = (|V| / moranTotalWeight L) * (ℰ(v)^2 / (centerVec v ⬝ᵥ centerVec
v))`. -/
theorem moranI_lapMatrix_eq_graphDirichletEnergy_sq_div (v : V → ℝ) :
    moranI (G.lapMatrix ℝ) v =
      ((Fintype.card V : ℝ) / moranTotalWeight (G.lapMatrix ℝ)) *
        (graphDirichletEnergy G v ^ 2 /
          (ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v)) := by
  rw [moranI_def, div_mul_div_comm,
    ← sq_graphDirichletEnergy G (ProbabilityTheory.centerVec v), graphDirichletEnergy_centerVec G]
/-- Edge-count bridge `moranI L v = (|V| / (4 * |E(G)|)) * (ℰ(v)^2 / (centerVec v ⬝ᵥ centerVec v))`.
-/
theorem moranI_lapMatrix_eq_card_div_four_mul_card_edgeFinset (v : V → ℝ) :
    moranI (G.lapMatrix ℝ) v =
      ((Fintype.card V : ℝ) / (4 * (G.edgeFinset.card : ℝ))) *
        (graphDirichletEnergy G v ^ 2 /
          (ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v)) := by
  rw [moranI_lapMatrix_eq_graphDirichletEnergy_sq_div G, moranTotalWeight_lapMatrix G]
/-- Guarded bridge with positive denominators when `G.edgeFinset.Nonempty` and `centerVec v ≠ 0`. -/
theorem moranI_lapMatrix_pos_denom_and_eq_graphDirichletEnergy
    (hedge : G.edgeFinset.Nonempty) {v : V → ℝ} (hv : ProbabilityTheory.centerVec v ≠ 0) :
    0 < 4 * (G.edgeFinset.card : ℝ) ∧
      0 < ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v ∧
      moranI (G.lapMatrix ℝ) v =
        ((Fintype.card V : ℝ) / (4 * (G.edgeFinset.card : ℝ))) *
          (graphDirichletEnergy G v ^ 2 /
            (ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v)) := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hv
  have hxx : 0 < ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v := by
    simpa [dotProduct, sq] using Finset.sum_pos'
      (fun u _ ↦ sq_nonneg (ProbabilityTheory.centerVec v u))
      ⟨v₀, Finset.mem_univ v₀, sq_pos_of_ne_zero hv₀⟩
  exact ⟨mul_pos (by positivity) (Nat.cast_pos.mpr hedge.card_pos), hxx,
    moranI_lapMatrix_eq_card_div_four_mul_card_edgeFinset G v⟩
end GraphDirichletEnergy

/-- Non-scale-invariance witness on `K₂`: `ℰ(2 • ![-1, 1]) ≠ ℰ(![-1, 1])`. -/
theorem graphDirichletEnergy_top_fin_two_smul_ne :
    graphDirichletEnergy (⊤ : SimpleGraph (Fin 2)) ((2 : ℝ) • ![(-1 : ℝ), 1]) ≠
      graphDirichletEnergy (⊤ : SimpleGraph (Fin 2)) ![(-1 : ℝ), 1] := by
  have he1 : (⊤ : SimpleGraph (Fin 2)).edgeDirichletEnergy ![(-1 : ℝ), 1] = 4 := by
    rw [edgeDirichletEnergy_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  have hg1 : graphDirichletEnergy (⊤ : SimpleGraph (Fin 2)) ![(-1 : ℝ), 1] = 2 := by
    rw [graphDirichletEnergy_eq_sqrt_edgeDirichletEnergy, he1,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [graphDirichletEnergy_smul, hg1]; norm_num

section ContinuumTorusParseval
private lemma hasSum_sq_fourierCoeffOn_two_pi_of_continuous {f : ℝ → ℂ} (hf : Continuous f) :
    HasSum (fun k : ℤ ↦ ‖fourierCoeffOn Real.two_pi_pos f k‖ ^ 2)
      ((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 2) := by
  have hL2 : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
      (hf.norm.pow 2).integrableOn_Ioc
  simpa [sub_zero, one_div, smul_eq_mul] using hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2
/-- For `ContDiff ℝ 1 f`, `k ↦ ‖fourierCoeffOn Real.two_pi_pos f k‖ ^ 2` is summable over `ℤ`. -/
theorem summable_norm_fourierCoeffOn_two_pi_sq {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    Summable (fun k : ℤ ↦ ‖fourierCoeffOn Real.two_pi_pos f k‖ ^ 2) :=
  (hasSum_sq_fourierCoeffOn_two_pi_of_continuous hf.continuous).summable
/-- Continuum 1D torus $L^2$ Parseval identity for `ContDiff ℝ 1 f` on `[0, 2π]`. -/
theorem integral_norm_sq_eq_tsum_fourierCoeffOn {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f x‖ ^ 2 =
      ∑' k : ℤ, ‖fourierCoeffOn Real.two_pi_pos f k‖ ^ 2 :=
  (hasSum_sq_fourierCoeffOn_two_pi_of_continuous hf.continuous).tsum_eq.symm
/-- Fourier differentiation law on the $2\pi$-periodic 1D torus: `c_k(f') = I * k * c_k(f)`. -/
theorem fourierCoeffOn_two_pi_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) (k : ℤ) :
    fourierCoeffOn Real.two_pi_pos (deriv f) k =
      Complex.I * (k : ℂ) * fourierCoeffOn Real.two_pi_pos f k := by
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf'_int : IntervalIntegrable (deriv f) MeasureTheory.volume 0 (2 * Real.pi) :=
    (hf.continuous_deriv le_rfl).intervalIntegrable 0 (2 * Real.pi)
  have hsub0 : f (2 * Real.pi) - f 0 = 0 := sub_eq_zero.mpr (by simpa using hper 0)
  by_cases hk : k = 0
  · subst hk; rw [Int.cast_zero, mul_zero, zero_mul, fourierCoeffOn_eq_integral]
    have h1 : ∀ x : ℝ,
        fourier (-0 : ℤ) (x : AddCircle (2 * Real.pi - 0)) • deriv f x = deriv f x :=
      fun _ ↦ by simp
    simp_rw [h1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hf_diff x).hasDerivAt) hf'_int,
      hsub0, smul_zero]
  · have hibp := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hk
      (fun x _ ↦ (hf_diff x).hasDerivAt) hf'_int
    simp only [hsub0, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at hibp
    rw [hibp]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Int.cast_ne_zero.mpr hk,
      Complex.I_ne_zero]
/-- For $2\pi$-periodic $C^1$ `f`, `k ↦ k ^ 2 * ‖c_k‖ ^ 2` is summable over `ℤ`. -/
theorem summable_sq_mul_norm_fourierCoeffOn_two_pi_sq {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    Summable (fun k : ℤ ↦ (k : ℝ) ^ 2 * ‖fourierCoeffOn Real.two_pi_pos f k‖ ^ 2) := by
  refine (hasSum_sq_fourierCoeffOn_two_pi_of_continuous
    (hf.continuous_deriv le_rfl)).summable.congr fun k ↦ ?_
  rw [fourierCoeffOn_two_pi_deriv hf hper k, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast, mul_pow, sq_abs]
/-- Continuum 1D torus Dirichlet-energy Parseval identity for $2\pi$-periodic $C^1$ `f`. -/
theorem integral_norm_deriv_sq_eq_tsum_fourierCoeffOn {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : Function.Periodic f (2 * Real.pi)) :
    (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖deriv f x‖ ^ 2 =
      ∑' k : ℤ, (k : ℝ) ^ 2 * ‖fourierCoeffOn Real.two_pi_pos f k‖ ^ 2 := by
  rw [← (hasSum_sq_fourierCoeffOn_two_pi_of_continuous (hf.continuous_deriv le_rfl)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [fourierCoeffOn_two_pi_deriv hf hper k, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_intCast, mul_pow, sq_abs]
/-- For real-valued $2\pi$-periodic $f(x) = \sin x$, $\sum_{k \in \mathbb{Z}} c_k^2 = -1 / 2$
differs from `(1 / (2 * π)) * ∫ x in 0..2π, (sin x) ^ 2`. -/
theorem exists_real_periodic_tsum_fourierCoeffOn_sq_neg :
    let f : ℝ → ℂ := fun x ↦ Complex.ofReal (Real.sin x)
    (∀ x, (f x).im = 0) ∧ ContDiff ℝ 1 f ∧ Function.Periodic f (2 * Real.pi) ∧
      Summable (fun k : ℤ ↦ (fourierCoeffOn Real.two_pi_pos f k) ^ 2) ∧
      (∑' k : ℤ, (fourierCoeffOn Real.two_pi_pos f k) ^ 2) = -(1 / 2 : ℂ) ∧
      (∑' k : ℤ, (fourierCoeffOn Real.two_pi_pos f k) ^ 2) ≠
        (((1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (Real.sin x) ^ 2 : ℝ) : ℂ) := by
  intro f; have hT : Fact (0 < 2 * Real.pi - 0) := ⟨by simpa using Real.two_pi_pos⟩
  have hf_cd : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp Real.contDiff_sin
  let g : AddCircle (2 * Real.pi - 0) → ℂ :=
    (-Complex.I / 2) • ⇑(fourier 1) + (Complex.I / 2) • ⇑(fourier (-1))
  have hg_coe : ∀ x : ℝ, g (x : AddCircle (2 * Real.pi - 0)) = f x := fun x ↦ by
    simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul, fourier_coe_apply, Int.cast_one,
      Int.cast_neg, sub_zero, f, Complex.ofReal_sin, Complex.sin]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show 2 * ↑Real.pi * Complex.I * 1 * ↑x / ↑(2 * Real.pi) = ↑x * Complex.I by
        push_cast; field_simp [hpi],
      show 2 * ↑Real.pi * Complex.I * (-1) * ↑x / ↑(2 * Real.pi) = -(↑x * Complex.I) by
        push_cast; field_simp [hpi]]
    field_simp [mul_ne_zero two_ne_zero Complex.I_ne_zero]; ring
  have hcoeff : ∀ k : ℤ, fourierCoeffOn Real.two_pi_pos f k =
      if k = 1 then -Complex.I / 2 else if k = -1 then Complex.I / 2 else 0 := fun k ↦ by
    have heq : fourierCoeffOn Real.two_pi_pos f k = fourierCoeff g k := by
      rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral g k 0, zero_add]
      congr 1; simp_rw [hg_coe]
      exact congrArg (fun b : ℝ ↦
        ∫ x in (0 : ℝ)..b, fourier (-k) (x : AddCircle (2 * Real.pi - 0)) • f x) (sub_zero _).symm
    have hadd := congr_fun (fourierCoeff.add
      (((fourier (T := 2 * Real.pi - 0) 1).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)).smul (-Complex.I / 2))
      (((fourier (T := 2 * Real.pi - 0) (-1)).continuous.integrable_of_hasCompactSupport
        (.of_compactSpace _)).smul (Complex.I / 2))) k
    simp only [Pi.add_apply, fourierCoeff.const_smul, smul_eq_mul] at hadd
    rw [heq, hadd, fourierCoeff_fourier, fourierCoeff_fourier]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · by_cases hkm1 : k = -1
      · subst hkm1; simp
      · simp [hk1, hkm1]
  have hsq : ∀ k : ℤ, (fourierCoeffOn Real.two_pi_pos f k) ^ 2 =
      if k ∈ ({(1 : ℤ), -1} : Finset ℤ) then -(1 / 4 : ℂ) else 0 := fun k ↦ by
    rw [hcoeff k]
    by_cases hk1 : k = 1
    · subst hk1; simp; ring_nf; simp [Complex.I_sq]; norm_num
    · by_cases hkm1 : k = -1
      · subst hkm1; simp; ring_nf; simp [Complex.I_sq]; norm_num
      · simp [hk1, hkm1]
  have htsum : (∑' k : ℤ, (fourierCoeffOn Real.two_pi_pos f k) ^ 2) = -(1 / 2 : ℂ) := by
    rw [tsum_eq_sum (s := {(1 : ℤ), -1}) fun k hk ↦ by simp [hsq k, hk],
      Finset.sum_pair (by decide), hsq 1, hsq (-1)]; norm_num
  have hnorm_sq : ∀ x : ℝ, ‖f x‖ ^ 2 = (Real.sin x) ^ 2 := fun x ↦ by
    dsimp [f]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hint_pos : 0 ≤ (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (Real.sin x) ^ 2 := by
    simp_rw [← hnorm_sq]; rw [integral_norm_sq_eq_tsum_fourierCoeffOn hf_cd]
    exact tsum_nonneg fun _ ↦ sq_nonneg _
  refine ⟨fun x ↦ Complex.ofReal_im (Real.sin x), hf_cd,
    fun x ↦ congrArg Complex.ofReal (Real.sin_periodic x),
    summable_of_ne_finset_zero (s := {(1 : ℤ), -1}) fun k hk ↦ by simp [hsq k, hk], htsum, ?_⟩
  rw [htsum]; intro hbad; have hre := congrArg Complex.re hbad
  simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re, Complex.ofReal_re] at hre
  linarith
end ContinuumTorusParseval

end Papers.arxiv_2112_10708
