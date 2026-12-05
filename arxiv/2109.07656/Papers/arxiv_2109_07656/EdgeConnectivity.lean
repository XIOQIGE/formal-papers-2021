module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Lihua Feng, Weijun Liu,
   Xiao-Dong Zhang, "The Q-index and connectivity of graphs", arXiv:2109.07656 (v1),
   https://arxiv.org/abs/2109.07656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Collatz–Wielandt Bounds and Adjacency Edge-Connectivity Criterion for `arXiv:2109.07656`

This module formalizes reusable strict Collatz–Wielandt and equitable-quotient upper bounds on
`SimpleGraph.adjSpectralRadius`, together with Cioabă's sufficient condition on the second largest
adjacency eigenvalue of a $d$-regular graph for $k$-edge-connectedness (`theorem_1_1` and
`theorem_1_1_isEdgeConnected`, `main.tex:143-149`) cited in Section 1 of Zhang, Feng, Liu, and
Zhang ("The $Q$-index and connectivity of graphs", `arXiv:2109.07656v1`).

All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph
open scoped Matrix

/-! ### Reusable Collatz–Wielandt and equitable-quotient upper bounds -/

section CollatzWielandt

/-- Strict Collatz–Wielandt upper bound: if a strictly positive vector `w` satisfies
`(H.adjMatrix ℝ *ᵥ w) i < t * w i` at every vertex `i`, then `H.adjSpectralRadius < t`. -/
theorem adjSpectralRadius_lt_of_mulVec_lt {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {w : W → ℝ} {t : ℝ}
    (hw : ∀ i, 0 < w i) (hrow : ∀ i, (H.adjMatrix ℝ *ᵥ w) i < t * w i) :
    H.adjSpectralRadius < t := by
  classical
  obtain ⟨v, hv_nn, hv_unit, heig⟩ := H.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hv_exists_pos : ∃ i₀ : W, 0 < v i₀ := by
    by_contra hno
    push Not at hno
    have hv_zero : v = 0 := funext fun i ↦ le_antisymm (hno i) (hv_nn i)
    rw [hv_zero, dotProduct_zero] at hv_unit
    exact zero_ne_one hv_unit
  obtain ⟨i₀, hvi₀⟩ := hv_exists_pos
  have hvw_pos : 0 < v ⬝ᵥ w := by
    calc 0 < v i₀ * w i₀ := mul_pos hvi₀ (hw i₀)
      _ ≤ ∑ i : W, v i * w i :=
          Finset.single_le_sum (fun i _ ↦ mul_nonneg (hv_nn i) (hw i).le) (Finset.mem_univ i₀)
      _ = v ⬝ᵥ w := rfl
  have hlt : v ⬝ᵥ (H.adjMatrix ℝ *ᵥ w) < t * (v ⬝ᵥ w) := by
    calc v ⬝ᵥ (H.adjMatrix ℝ *ᵥ w)
        = ∑ i : W, v i * (H.adjMatrix ℝ *ᵥ w) i := rfl
      _ < ∑ i : W, v i * (t * w i) :=
          Finset.sum_lt_sum
            (fun i _ ↦ mul_le_mul_of_nonneg_left (hrow i).le (hv_nn i))
            ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hrow i₀) hvi₀⟩
      _ = t * (v ⬝ᵥ w) := by
          simp only [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  have heq : v ⬝ᵥ (H.adjMatrix ℝ *ᵥ w) = H.adjSpectralRadius * (v ⬝ᵥ w) := by
    rw [← (H.isSymm_adjMatrix (α := ℝ)).dotProduct_mulVec_comm, heig, dotProduct_smul,
      smul_eq_mul, dotProduct_comm]
  rw [heq] at hlt
  exact lt_of_mul_lt_mul_right hlt hvw_pos.le

/-- Strict quotient-vector upper bound on `H.adjSpectralRadius`: if `p : W → Fin m` partitions the
vertices so that every vertex `i` has at most `B (p i) j` neighbors in fiber `j`, and `w₀ > 0`
satisfies `(B *ᵥ w₀) r < t * w₀ r` for all `r`, then `H.adjSpectralRadius < t`. -/
theorem adjSpectralRadius_lt_of_quotient_vec {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {m : ℕ} (p : W → Fin m)
    (B : Matrix (Fin m) (Fin m) ℝ) {w₀ : Fin m → ℝ} {t : ℝ}
    (hB : ∀ i : W, ∀ j : Fin m,
      (((H.neighborFinset i).filter fun u ↦ p u = j).card : ℝ) ≤ B (p i) j)
    (hw₀ : ∀ r : Fin m, 0 < w₀ r)
    (hBw₀ : ∀ r : Fin m, (B *ᵥ w₀) r < t * w₀ r) :
    H.adjSpectralRadius < t := by
  classical
  refine adjSpectralRadius_lt_of_mulVec_lt H (w := w₀ ∘ p) (fun i ↦ hw₀ (p i)) fun i ↦ ?_
  have hrow_eq : (H.adjMatrix ℝ *ᵥ (w₀ ∘ p)) i = ∑ u ∈ H.neighborFinset i, w₀ (p u) := by
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Function.comp_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp
  have hfiber : ∑ u ∈ H.neighborFinset i, w₀ (p u) =
      ∑ j : Fin m, (((H.neighborFinset i).filter fun u ↦ p u = j).card : ℝ) * w₀ j := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := p)
      (fun u _ ↦ Finset.mem_univ (p u))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hconst : ∑ u ∈ (H.neighborFinset i).filter (fun u ↦ p u = j), w₀ (p u) =
        ∑ _u ∈ (H.neighborFinset i).filter (fun u ↦ p u = j), w₀ j :=
      Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hle : (H.adjMatrix ℝ *ᵥ (w₀ ∘ p)) i ≤ (B *ᵥ w₀) (p i) := by
    rw [hrow_eq, hfiber, Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hB i j) (hw₀ j).le
  exact hle.trans_lt (hBw₀ (p i))

/-- Equitable-adjugate criterion for `H.adjSpectralRadius < t`: if `M = t • 1 - B` has positive
determinant and `M.adjugate *ᵥ 1` has strictly positive entries, then any graph `H` admitting `B`
as an equitable upper-bound matrix satisfies `H.adjSpectralRadius < t`. -/
theorem adjSpectralRadius_lt_of_quotient_adjugate {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {m : ℕ} (p : W → Fin m)
    (B : Matrix (Fin m) (Fin m) ℝ) {t : ℝ}
    (hB : ∀ i : W, ∀ j : Fin m,
      (((H.neighborFinset i).filter fun u ↦ p u = j).card : ℝ) ≤ B (p i) j)
    (hdet : 0 < (t • (1 : Matrix (Fin m) (Fin m) ℝ) - B).det)
    (hw₀ : ∀ r : Fin m,
      0 < ((t • (1 : Matrix (Fin m) (Fin m) ℝ) - B).adjugate *ᵥ fun _ ↦ (1 : ℝ)) r) :
    H.adjSpectralRadius < t := by
  let M : Matrix (Fin m) (Fin m) ℝ := t • (1 : Matrix (Fin m) (Fin m) ℝ) - B
  let w₀ : Fin m → ℝ := M.adjugate *ᵥ fun _ ↦ (1 : ℝ)
  refine adjSpectralRadius_lt_of_quotient_vec H p B hB hw₀ fun r ↦ ?_
  have hMw : (M *ᵥ w₀) r = M.det := by
    have hmul : M *ᵥ w₀ = (M * M.adjugate) *ᵥ fun _ ↦ (1 : ℝ) :=
      Matrix.mulVec_mulVec (fun _ ↦ (1 : ℝ)) M M.adjugate
    rw [hmul, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, mul_one]
  have hexp : (M *ᵥ w₀) r = t * w₀ r - (B *ᵥ w₀) r := by
    simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec]
  linarith

end CollatzWielandt

/-! ### Cioabă's second-eigenvalue criterion for `k`-edge-connectivity -/

section EdgeConnectivityBound

private theorem connected_of_regular_second_adjEigenvalue_lt {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h2 : 2 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d)
    (hlam : G.adjEigenvalues ⟨1, h2⟩ < (d : ℝ)) : G.Connected := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_contra hnot_conn
  rw [connected_iff] at hnot_conn
  have hnot_pre : ¬ G.Preconnected := fun hpre ↦ hnot_conn ⟨hpre, hne⟩
  simp only [Preconnected, not_forall] at hnot_pre
  obtain ⟨u₀, v₀, hunreach⟩ := hnot_pre
  let C : Finset V := Finset.univ.filter fun w ↦ G.Reachable u₀ w
  have hu₀ : u₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, Reachable.rfl⟩
  have hv₀ : v₀ ∉ C := fun h ↦ hunreach (Finset.mem_filter.mp h).2
  have hclosed : ∀ {x y : V}, x ∈ C → G.Adj x y → y ∈ C := fun hx hxy ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hxy.reachable⟩
  let x₁ : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ if v ∈ C then (1 : ℝ) else 0
  let x₂ : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ if v ∉ C then (1 : ℝ) else 0
  have hdeg_sum : ∀ v : V,
      (∑ w : V, if w ∈ G.neighborFinset v then (1 : ℝ) else 0) = (d : ℝ) := fun v ↦ by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      card_neighborFinset_eq_degree, hreg.degree_eq v]
  have hx₁ : x₁ ∈ G.adjEuclideanEigenspace (d : ℝ) := by
    rw [G.mem_adjEuclideanEigenspace_iff]
    ext v
    simp only [x₁, Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hv : v ∈ C
    · have hterm : ∀ w : V, (if G.Adj v w then (1 : ℝ) else 0) * (if w ∈ C then 1 else 0) =
          if w ∈ G.neighborFinset v then 1 else 0 := fun w ↦ by
        by_cases hvw : G.Adj v w
        · simp [hvw, hclosed hv hvw]
        · simp [hvw]
      simp_rw [hterm]
      rw [hdeg_sum v]
      simp [hv]
    · have hterm : ∀ w : V,
          (if G.Adj v w then (1 : ℝ) else 0) * (if w ∈ C then 1 else 0) = 0 := fun w ↦ by
        by_cases hvw : G.Adj v w
        · have hw : w ∉ C := fun hwC ↦ hv (hclosed hwC hvw.symm)
          simp [hvw, hw]
        · simp [hvw]
      simp_rw [hterm]
      simp [hv]
  have hx₂ : x₂ ∈ G.adjEuclideanEigenspace (d : ℝ) := by
    rw [G.mem_adjEuclideanEigenspace_iff]
    ext v
    simp only [x₂, Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hv : v ∈ C
    · have hterm : ∀ w : V,
          (if G.Adj v w then (1 : ℝ) else 0) * (if w ∉ C then 1 else 0) = 0 := fun w ↦ by
        by_cases hvw : G.Adj v w
        · simp [hvw, hclosed hv hvw]
        · simp [hvw]
      simp_rw [hterm]
      simp [hv]
    · have hterm : ∀ w : V, (if G.Adj v w then (1 : ℝ) else 0) * (if w ∉ C then 1 else 0) =
          if w ∈ G.neighborFinset v then 1 else 0 := fun w ↦ by
        by_cases hvw : G.Adj v w
        · have hw : w ∉ C := fun hwC ↦ hv (hclosed hwC hvw.symm)
          simp [hvw, hw]
        · simp [hvw]
      simp_rw [hterm]
      rw [hdeg_sum v]
      simp [hv]
  let b : Fin 2 → G.adjEuclideanEigenspace (d : ℝ) := ![⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩]
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_two] at hg
    have hg_val : g 0 • x₁ + g 1 • x₂ = 0 := congrArg Subtype.val hg
    fin_cases i
    · have hu := congrArg (fun z : EuclideanSpace ℝ V ↦ z u₀) hg_val
      simpa [x₁, x₂, hu₀] using hu
    · have hv := congrArg (fun z : EuclideanSpace ℝ V ↦ z v₀) hg_val
      simpa [x₁, x₂, hv₀] using hv
  have hfinrank : 2 ≤ Module.finrank ℝ (G.adjEuclideanEigenspace (d : ℝ)) := by
    simpa using hli.fintype_card_le_finrank
  rw [G.finrank_adjEuclideanEigenspace_eq_count_roots,
    G.roots_charpoly_adjMatrix_real] at hfinrank
  let S := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = (d : ℝ)
  have hcount : (Multiset.map G.adjEigenvalues Finset.univ.val).count (d : ℝ) = S.card := by
    rw [Multiset.count_map]
    simp only [S, Finset.card_def, Finset.filter_val]
    exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  rw [hcount] at hfinrank
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  have hnot_sub : ¬ S ⊆ {i₀} := fun hsub ↦ by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  obtain ⟨i, hiS, hi_ne⟩ := Finset.not_subset.mp hnot_sub
  rw [Finset.mem_singleton] at hi_ne
  have hi_ge : (⟨1, h2⟩ : Fin (Fintype.card V)) ≤ i := by
    change 1 ≤ i.val
    have h0 : i.val ≠ 0 := fun h ↦ hi_ne (Fin.ext h)
    omega
  have hd_le : (d : ℝ) ≤ G.adjEigenvalues ⟨1, h2⟩ := by
    rw [← (Finset.mem_filter.mp hiS).2]
    exact G.adjEigenvalues_antitone hi_ge
  linarith

private theorem degree_mul_card_le_add_edgeCutCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (U : Finset V) :
    d * U.card ≤ U.card * (U.card - 1) + G.edgeCutCount U := by
  have hsum_deg : ∑ x ∈ U, (G.neighborFinset x).card = d * U.card := by
    have hcongr : ∀ x ∈ U, (G.neighborFinset x).card = d := fun x _ ↦ by
      rw [card_neighborFinset_eq_degree, hreg.degree_eq x]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsplit : ∀ x ∈ U, (G.neighborFinset x).card =
      ((G.neighborFinset x).filter (· ∈ U)).card +
        ((G.neighborFinset x).filter (· ∉ U)).card := fun x _ ↦ by
    have hdisj : Disjoint ((G.neighborFinset x).filter (· ∈ U))
        ((G.neighborFinset x).filter (· ∉ U)) :=
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
    rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq]
  have hin : ∑ x ∈ U, ((G.neighborFinset x).filter (· ∈ U)).card ≤ U.card * (U.card - 1) := by
    calc ∑ x ∈ U, ((G.neighborFinset x).filter (· ∈ U)).card
        ≤ ∑ _x ∈ U, (U.card - 1) := Finset.sum_le_sum fun x hx ↦ by
          have hsub : (G.neighborFinset x).filter (· ∈ U) ⊆ U.erase x := fun y hy ↦ by
            obtain ⟨hyN, hyU⟩ := Finset.mem_filter.mp hy
            rw [mem_neighborFinset] at hyN
            exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hyN).symm, hyU⟩
          simpa [Finset.card_erase_of_mem hx] using Finset.card_le_card hsub
      _ = U.card * (U.card - 1) := by simp
  have hout : ∑ x ∈ U, ((G.neighborFinset x).filter (· ∉ U)).card = G.edgeCutCount U := by
    rw [G.edgeCutCount_eq_card_filter, Finset.card_filter]
    have hprod : (∑ p : V × V, if p.1 ∈ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2 then 1 else 0) =
        ∑ x : V, ∑ y : V, if x ∈ U ∧ y ∉ U ∧ G.Adj x y then 1 else 0 :=
      Fintype.sum_prod_type fun p : V × V ↦ if p.1 ∈ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2 then 1 else 0
    rw [hprod]
    have hrow : ∀ x : V,
        (∑ y : V, if x ∈ U ∧ y ∉ U ∧ G.Adj x y then 1 else 0) =
          if x ∈ U then ((G.neighborFinset x).filter (· ∉ U)).card else 0 := fun x ↦ by
      by_cases hx : x ∈ U
      · simp only [hx, true_and]
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext y
        simp [and_comm]
      · simp [hx]
    simp_rw [hrow]
    simp
  have htot : d * U.card = (∑ x ∈ U, ((G.neighborFinset x).filter (· ∈ U)).card) +
      (∑ x ∈ U, ((G.neighborFinset x).filter (· ∉ U)).card) := by
    rw [← hsum_deg, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  omega

private theorem degree_add_one_le_card_of_edgeCutCount_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d)
    (hreg : G.IsRegularOfDegree d) {U : Finset V} (hU : U.Nonempty)
    (hcut : G.edgeCutCount U ≤ k - 1) : d + 1 ≤ U.card := by
  by_contra hlt
  have hle_d : U.card ≤ d := by omega
  have hpos : 1 ≤ U.card := hU.card_pos
  have hdeg := degree_mul_card_le_add_edgeCutCount hreg U
  have hineq_int : (d : ℤ) * (U.card : ℤ) ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) + ((k : ℤ) - 1) := by
    have h1 : ((U.card - 1 : ℕ) : ℤ) = (U.card : ℤ) - 1 := by omega
    have h2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hdeg_z : ((d * U.card : ℕ) : ℤ) ≤
        ((U.card * (U.card - 1) + G.edgeCutCount U : ℕ) : ℤ) := by exact_mod_cast hdeg
    have hcut_z : (G.edgeCutCount U : ℤ) ≤ ((k - 1 : ℕ) : ℤ) := by exact_mod_cast hcut
    push_cast at hdeg_z
    rw [h1] at hdeg_z
    rw [h2] at hcut_z
    linarith
  have hu1 : 0 ≤ (U.card : ℤ) - 1 := by omega
  have hud : 0 ≤ (d : ℤ) - (U.card : ℤ) := by omega
  have hkd_z : (k : ℤ) ≤ (d : ℤ) := by exact_mod_cast hkd
  nlinarith [mul_nonneg hu1 hud]

/-- Sufficient condition on the second largest adjacency eigenvalue of a `d`-regular graph of
order `n` (`d ≥ k ≥ 2`, `d + 1 < n`) for edge-connectivity at least `k`. -/
theorem theorem_1_1 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d k : ℕ} (hcard : Fintype.card V = n) (hk : 2 ≤ k) (hkd : k ≤ d)
    (hn : d + 1 < n) (hreg : G.IsRegularOfDegree d)
    (hlam : G.adjEigenvalues ⟨1, by omega⟩ <
      (d : ℝ) - ((k - 1 : ℕ) : ℝ) * (n : ℝ) /
        (((d + 1 : ℕ) : ℝ) * ((n : ℝ) - (d : ℝ) - 1))) :
    (k : ℕ∞) ≤ G.edgeConnectivity := by
  have h2 : 2 ≤ Fintype.card V := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd1_pos : (0 : ℝ) < (n : ℝ) - (d : ℝ) - 1 := by
    have : (d : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden_pos : 0 < ((d + 1 : ℕ) : ℝ) * ((n : ℝ) - (d : ℝ) - 1) := mul_pos hd1_pos hnd1_pos
  have hfrac_pos : 0 < ((k - 1 : ℕ) : ℝ) * (n : ℝ) /
      (((d + 1 : ℕ) : ℝ) * ((n : ℝ) - (d : ℝ) - 1)) :=
    div_pos (mul_pos hk1_pos hn_pos) hden_pos
  have hlam_lt_d : G.adjEigenvalues ⟨1, h2⟩ < (d : ℝ) := by linarith
  have hconn : G.Connected := connected_of_regular_second_adjEigenvalue_lt h2 hreg hlam_lt_d
  rw [← G.isEdgeConnected_iff_le_edgeConnectivity]
  by_contra hnot_ec
  rw [isEdgeConnected_iff] at hnot_ec
  push Not at hnot_ec
  obtain ⟨s, hs_lt, hnot_pre⟩ := hnot_ec
  classical
  let E₀ : Finset (Sym2 V) := G.edgeFinset.filter (· ∈ s)
  have hE₀_sub : (E₀ : Set (Sym2 V)) ⊆ s := fun e he ↦ (Finset.mem_filter.mp he).2
  have hE₀_card_lt : E₀.card < k := by
    have henc : (E₀.card : ℕ∞) < (k : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_le_encard hE₀_sub).trans_lt hs_lt
    exact_mod_cast henc
  have hE₀_le : E₀.card ≤ k - 1 := by omega
  have hdel_eq : G.deleteEdges (E₀ : Set (Sym2 V)) = G.deleteEdges s := by
    ext x y
    simp only [deleteEdges_adj, Finset.mem_coe, E₀, Finset.mem_filter, mem_edgeFinset,
      mem_edgeSet]
    exact ⟨fun ⟨hxy, hn⟩ ↦ ⟨hxy, fun hsx ↦ hn ⟨hxy, hsx⟩⟩,
      fun ⟨hxy, hn⟩ ↦ ⟨hxy, fun ⟨_, hsx⟩ ↦ hn hsx⟩⟩
  rw [← hdel_eq] at hnot_pre
  simp only [Preconnected, not_forall] at hnot_pre
  obtain ⟨u, v, hunreach⟩ := hnot_pre
  let W : Finset V :=
    Finset.univ.filter fun w ↦ (G.deleteEdges (E₀ : Set (Sym2 V))).Reachable u w
  have huW : u ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.rfl⟩
  have hvW : v ∈ Wᶜ := Finset.mem_compl.mpr fun hv ↦ hunreach (Finset.mem_filter.mp hv).2
  have hcut_le : G.edgeCutCount W ≤ E₀.card := by
    rw [G.edgeCutCount_eq_card_filter]
    refine Finset.card_le_card_of_injOn (fun p : V × V ↦ s(p.1, p.2)) ?_ ?_
    · intro ⟨x, y⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨hxW, hyW, hxy⟩ := hp
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hxy, ?_⟩)
      by_contra hns
      have hadj_del : (G.deleteEdges (E₀ : Set (Sym2 V))).Adj x y :=
        deleteEdges_adj.mpr ⟨hxy, fun hm ↦ hns (Finset.mem_filter.mp hm).2⟩
      exact hyW (Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        (Finset.mem_filter.mp hxW).2.trans hadj_del.reachable⟩)
    · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (hp₂.2.1 hp₁.1)
  have hcut_k : G.edgeCutCount W ≤ k - 1 := hcut_le.trans hE₀_le
  have hW_ge : d + 1 ≤ W.card :=
    degree_add_one_le_card_of_edgeCutCount_le (by omega) hkd hreg ⟨u, huW⟩ hcut_k
  have hWc_ge : d + 1 ≤ Wᶜ.card := by
    have hcut_c : G.edgeCutCount Wᶜ ≤ k - 1 := by rwa [G.edgeCutCount_compl]
    exact degree_add_one_le_card_of_edgeCutCount_le (by omega) hkd hreg ⟨v, hvW⟩ hcut_c
  have hsum_W : W.card + Wᶜ.card = n := by
    have hcc := Finset.card_add_card_compl W
    omega
  have hW_le : W.card ≤ n - d - 1 := by omega
  have hprod_ge : (((d + 1 : ℕ) : ℝ) * ((n : ℝ) - (d : ℝ) - 1)) ≤
      (W.card : ℝ) * ((n : ℝ) - (W.card : ℝ)) := by
    have hw_lo : ((d + 1 : ℕ) : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hW_ge
    have hw_hi : (W.card : ℝ) ≤ (n : ℝ) - (d : ℝ) - 1 := by
      have hle_n : (W.card : ℝ) + (d : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (by omega : W.card + d + 1 ≤ n)
      linarith
    have hd1_cast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    rw [hd1_cast] at hw_lo ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr hw_lo) (sub_nonneg.mpr hw_hi)]
  have hcheeger := G.one_sub_second_eig_mul_le_edgeCutCount hconn hreg (by omega) h2 W
  dsimp only at hcheeger
  have hθ₁ : (G.isHermitian_normAdjMatrix d).eigenvalues₀ ⟨1, h2⟩ =
      G.adjEigenvalues ⟨1, h2⟩ / (d : ℝ) := by
    simpa [adjEigenvalues_def] using G.eigenvalues₀_normAdjMatrix_eq hd_pos ⟨1, h2⟩
  have hcard_r : (Fintype.card V : ℝ) = (n : ℝ) := by exact_mod_cast hcard
  rw [hθ₁, hcard_r] at hcheeger
  have hsimp_lhs : (1 - G.adjEigenvalues ⟨1, h2⟩ / (d : ℝ)) *
      ((d : ℝ) * (W.card : ℝ) * ((n : ℝ) - (W.card : ℝ))) =
      ((d : ℝ) - G.adjEigenvalues ⟨1, h2⟩) * ((W.card : ℝ) * ((n : ℝ) - (W.card : ℝ))) := by
    field_simp [hd_pos.ne']
  rw [hsimp_lhs] at hcheeger
  have hgap_pos : 0 < (d : ℝ) - G.adjEigenvalues ⟨1, h2⟩ := sub_pos.mpr hlam_lt_d
  have hcut_real : (G.edgeCutCount W : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hcut_k
  have hupper : ((d : ℝ) - G.adjEigenvalues ⟨1, h2⟩) *
      (((d + 1 : ℕ) : ℝ) * ((n : ℝ) - (d : ℝ) - 1)) ≤ ((k - 1 : ℕ) : ℝ) * (n : ℝ) := by
    calc ((d : ℝ) - G.adjEigenvalues ⟨1, h2⟩) *
            (((d + 1 : ℕ) : ℝ) * ((n : ℝ) - (d : ℝ) - 1))
        ≤ ((d : ℝ) - G.adjEigenvalues ⟨1, h2⟩) * ((W.card : ℝ) * ((n : ℝ) - (W.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_ge hgap_pos.le
      _ ≤ (n : ℝ) * (G.edgeCutCount W : ℝ) := hcheeger
      _ ≤ (n : ℝ) * ((k - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hcut_real hn_pos.le
      _ = ((k - 1 : ℕ) : ℝ) * (n : ℝ) := mul_comm _ _
  have hstrict : ((k - 1 : ℕ) : ℝ) * (n : ℝ) <
      ((d : ℝ) - G.adjEigenvalues ⟨1, h2⟩) *
        (((d + 1 : ℕ) : ℝ) * ((n : ℝ) - (d : ℝ) - 1)) := by
    have hlam' : ((k - 1 : ℕ) : ℝ) * (n : ℝ) /
        (((d + 1 : ℕ) : ℝ) * ((n : ℝ) - (d : ℝ) - 1)) <
        (d : ℝ) - G.adjEigenvalues ⟨1, h2⟩ := by linarith
    exact (div_lt_iff₀ hden_pos).mp hlam'
  linarith

/-- Predicate-form (`SimpleGraph.IsEdgeConnected`) corollary of the second-eigenvalue
edge-connectivity criterion. -/
theorem theorem_1_1_isEdgeConnected {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n d k : ℕ} (hcard : Fintype.card V = n) (hk : 2 ≤ k) (hkd : k ≤ d)
    (hn : d + 1 < n) (hreg : G.IsRegularOfDegree d)
    (hlam : G.adjEigenvalues ⟨1, by omega⟩ <
      (d : ℝ) - ((k - 1 : ℕ) : ℝ) * (n : ℝ) /
        (((d + 1 : ℕ) : ℝ) * ((n : ℝ) - (d : ℝ) - 1))) :
    G.IsEdgeConnected k :=
  G.isEdgeConnected_iff_le_edgeConnectivity.mpr (theorem_1_1 hcard hk hkd hn hreg hlam)

end EdgeConnectivityBound

end Papers.arxiv_2109_07656
