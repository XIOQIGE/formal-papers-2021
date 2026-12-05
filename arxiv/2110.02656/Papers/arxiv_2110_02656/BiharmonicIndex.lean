module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulong Wei, Rong-hua Li, Weihua Yang,
   "Biharmonic distance of graphs", arXiv:2110.02656, https://arxiv.org/abs/2110.02656. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2110_02656.Preliminaries

import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# The Biharmonic Index of a Graph

Spectral, resistance-distance, and monotonicity theory for the biharmonic index $B(G)$ of finite
simple graphs, proved under standard Lean axioms:

1. **Spectral characterization of the biharmonic index**: trace identity
   $B(G) = |V| \mathrm{trace}(L^{2+})$ (valid for every finite simple graph) and the spectral
   formula $B(G) = n \sum_{i=2}^n \lambda_i^{-2}$ for connected graphs.
2. **Kirchhoff index and Cauchy–Schwarz relationship**: variational definition `kirchhoffIndex` on
   `SimpleGraph.effectiveResistance 1`, unordered-pair sum characterizations
   (`kirchhoffIndex_eq_sum_lt`, `kirchhoffIndex_eq_sum_sym2`, and
   `kirchhoffIndex_eq_sum_offDiag_sym2`), spectral identity $Kf(G) = n \sum_{i=2}^n \lambda_i^{-1}$,
   and the sharp lower bound $B(G) \ge Kf(G)^2 / (n(n - 1))$ for $n \ge 2$ with equality if and
   only if $G \cong K_n$.
3. **Edge-addition monotonicity and extremal complete-graph theorem**: Laplacian eigenvalue
   interlacing under single-edge deletion via positive-semidefinite rank-one Weyl bounds, strict
   edge-addition monotonicity $B(G + e) < B(G)$ for $e \in E(G^c)$, the sharp lower bound
   $B(G) \ge (n - 1) / n$ on connected graphs with equality if and only if $G \cong K_n$, and a
   concrete separation witness on the path graph $P_3$ (`SimpleGraph.pathGraph 3`).

## Main declarations

- `biharmonicIndex_eq_mul_trace_lapPseudoInvSq`, `biharmonicIndex_eq_card_mul_sum_inv_sq`.
- `kirchhoffIndex`, `kirchhoffIndex_def`, `kirchhoffIndex_nonneg`, `Iso.kirchhoffIndex_eq`,
  `kirchhoffIndex_eq_sum_sym2`, `kirchhoffIndex_eq_sum_offDiag_sym2`, `kirchhoffIndex_eq_sum_lt`,
  `kirchhoffIndex_eq_card_mul_sum_inv`.
- `kirchhoffIndex_sq_div_le_biharmonicIndex`, `biharmonicIndex_eq_kirchhoffIndex_sq_div_iff`.
- `ascLapEigenvalue_deleteEdges_zero`, `ascLapEigenvalue_deleteEdges_le`,
  `ascLapEigenvalue_le_deleteEdges_succ`, `ascLapEigenvalue_deleteEdges_interlace`.
- `biharmonicIndex_sup_fromEdgeSet_lt`, `biharmonicIndex_top`,
  `biharmonicIndex_of_iso_completeGraph`, `card_sub_one_div_card_le_biharmonicIndex`,
  `biharmonicIndex_eq_card_sub_one_div_card_iff`.
- `pathGraph_three_biharmonicIndex_witness`.

## Source correspondence

Corresponds to Section 4 (``, lines 363–446) of
`Biharmonic-Distance.tex`:
- Theorem 4.1 (``, lines 366–384): `biharmonicIndex_eq_mul_trace_lapPseudoInvSq`,
  `biharmonicIndex_eq_card_mul_sum_inv_sq`.
- Subsection 4.2 & Lemma 4.2 (``, lines 387–393): `kirchhoffIndex`,
  `kirchhoffIndex_eq_sum_lt`, `kirchhoffIndex_eq_sum_sym2`,
  `kirchhoffIndex_eq_sum_offDiag_sym2`, `kirchhoffIndex_eq_card_mul_sum_inv`.
- Theorem 4.3 (``, lines 396–410): `kirchhoffIndex_sq_div_le_biharmonicIndex`,
  `biharmonicIndex_eq_kirchhoffIndex_sq_div_iff`.
- Lemma 4.4 (``, lines 413–417): `ascLapEigenvalue_deleteEdges_zero`,
  `ascLapEigenvalue_deleteEdges_le`, `ascLapEigenvalue_le_deleteEdges_succ`,
  `ascLapEigenvalue_deleteEdges_interlace`.
- Theorem 4.5 (``, lines 419–429): `biharmonicIndex_sup_fromEdgeSet_lt`.
- Theorem 4.6 (``, lines 431–440): `biharmonicIndex_top`,
  `biharmonicIndex_of_iso_completeGraph`, `card_sub_one_div_card_le_biharmonicIndex`,
  `biharmonicIndex_eq_card_sub_one_div_card_iff`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2110_02656

/-! ### 1. Spectral Characterization of the Biharmonic Index -/

section SpectralCharacterization

private lemma half_sum_entry_diff_eq_card_mul_trace {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (hrow : ∀ u : V, ∑ v : V, M u v = 0) :
    (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, (M u u + M v v - 2 * M u v) =
      (Fintype.card V : ℝ) * M.trace := by
  have h1 : ∑ u : V, ∑ _v : V, M u u = (Fintype.card V : ℝ) * M.trace := by
    calc ∑ u : V, ∑ _v : V, M u u
        = ∑ u : V, (Fintype.card V : ℝ) * M u u :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card V : ℝ) * M.trace := by rw [← Finset.mul_sum]; rfl
  have h2 : ∑ _u : V, ∑ v : V, M v v = (Fintype.card V : ℝ) * M.trace := by
    rw [Finset.sum_comm]
    calc ∑ v : V, ∑ _u : V, M v v
        = ∑ v : V, (Fintype.card V : ℝ) * M v v :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card V : ℝ) * M.trace := by rw [← Finset.mul_sum]; rfl
  have h3 : ∑ u : V, ∑ v : V, 2 * M u v = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by rw [← Finset.mul_sum, hrow u, mul_zero]
  have hsplit : ∑ u : V, ∑ v : V, (M u u + M v v - 2 * M u v) =
      (∑ u : V, ∑ _v : V, M u u) + (∑ _u : V, ∑ v : V, M v v) -
        ∑ u : V, ∑ v : V, 2 * M u v := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsplit, h1, h2, h3]; ring

/-- Trace identity for the biharmonic index: $B(G) = |V| \mathrm{trace}(L^{2+})$ for every finite
simple graph `G`. -/
theorem biharmonicIndex_eq_mul_trace_lapPseudoInvSq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    biharmonicIndex G = (Fintype.card V : ℝ) * (lapPseudoInvSq G).trace := by
  rw [biharmonicIndex_eq_sum_biharmonicDistSq]
  simp_rw [biharmonicDistSq_def]
  exact half_sum_entry_diff_eq_card_mul_trace (lapPseudoInvSq G)
    (sum_lapPseudoInvSq_row_eq_zero G)

/-- Spectral characterization of the biharmonic index on a connected finite simple graph `G`:
$B(G) = |V| \sum_{i \ge 1} \lambda_i(G)^{-2}$. -/
theorem biharmonicIndex_eq_card_mul_sum_inv_sq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    biharmonicIndex G =
      (Fintype.card V : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val),
          1 / (G.ascLapEigenvalue i) ^ 2 := by
  rw [biharmonicIndex_eq_mul_trace_lapPseudoInvSq, trace_lapPseudoInvSq hconn]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inv_pow, one_div]

end SpectralCharacterization

/-! ### 2. Kirchhoff Index and Relationship to the Biharmonic Index -/

section KirchhoffRelationship

/-- The Kirchhoff index $Kf(G) = \frac{1}{2} \sum_{u, v \in V} r_G(u, v)$ of a finite simple
graph `G`, defined via the variational effective resistance `SimpleGraph.effectiveResistance 1`. -/
noncomputable def kirchhoffIndex {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.effectiveResistance 1 u v

/-- Definitional unfolding of `kirchhoffIndex`. -/
theorem kirchhoffIndex_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    kirchhoffIndex G = (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.effectiveResistance 1 u v := by
  unfold kirchhoffIndex; rfl

/-- The Kirchhoff index of every finite simple graph is nonnegative. -/
theorem kirchhoffIndex_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ kirchhoffIndex G := by
  rw [kirchhoffIndex_def]
  exact mul_nonneg (by positivity) <| Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    (G.resistorNetwork 1).effectiveResistance_nonneg u v

/-- Graph isomorphism invariance of the Kirchhoff index. -/
theorem Iso.kirchhoffIndex_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : kirchhoffIndex G = kirchhoffIndex H := by
  rw [kirchhoffIndex_def, kirchhoffIndex_def]; congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦
    Fintype.sum_equiv e.toEquiv _ _ fun v ↦
      (SimpleGraph.effectiveResistance_map_iso e 1 u v).symm

/-- Unordered-pair (`Sym2 V`) sum representation of `kirchhoffIndex`. -/
theorem kirchhoffIndex_eq_sum_sym2 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    kirchhoffIndex G =
      ∑ e : Sym2 V,
        Sym2.lift ⟨G.effectiveResistance 1,
          fun u v ↦ (G.resistorNetwork 1).effectiveResistance_symm u v⟩ e := by
  classical
  let f : Sym2 V → ℝ := Sym2.lift ⟨G.effectiveResistance 1,
    fun u v ↦ (G.resistorNetwork 1).effectiveResistance_symm u v⟩
  let g : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (V × V)))
    (t := (Finset.univ : Finset (Sym2 V))) (g := g) (f := fun p ↦ G.effectiveResistance 1 p.1 p.2)
    (fun _ _ ↦ Finset.mem_univ _)
  have hfull : ∑ u : V, ∑ v : V, G.effectiveResistance 1 u v = 2 * ∑ e : Sym2 V, f e := by
    rw [← Fintype.sum_prod_type', ← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      by_cases huv : u = v
      · subst huv
        have hzero : ∀ p ∈ Finset.univ.filter (fun p : V × V ↦ g p = s(u, u)),
            G.effectiveResistance 1 p.1 p.2 = 0 := fun ⟨a, b⟩ hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Sym2.eq_iff] at hp
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact (G.resistorNetwork 1).effectiveResistance_self _
        rw [Finset.sum_eq_zero hzero]
        have hdiag : f s(u, u) = 0 := (G.resistorNetwork 1).effectiveResistance_self u
        rw [hdiag, mul_zero]
      · have hfilt : Finset.univ.filter (fun p : V × V ↦ g p = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        have hne : (u, v) ≠ (v, u) := fun h ↦ huv (congrArg Prod.fst h)
        rw [hfilt, Finset.sum_pair hne]
        change G.effectiveResistance 1 u v + G.effectiveResistance 1 v u = 2 * f s(u, v)
        have hsymm : G.effectiveResistance 1 v u = G.effectiveResistance 1 u v :=
          (G.resistorNetwork 1).effectiveResistance_symm v u
        rw [hsymm]
        change G.effectiveResistance 1 u v + G.effectiveResistance 1 u v =
          2 * G.effectiveResistance 1 u v
        ring
  rw [kirchhoffIndex_def, hfull]; ring

/-- Unordered-pair (`Sym2 V`) off-diagonal sum representation of `kirchhoffIndex`. -/
theorem kirchhoffIndex_eq_sum_offDiag_sym2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    kirchhoffIndex G =
      ∑ e ∈ Finset.univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
        Sym2.lift ⟨G.effectiveResistance 1,
          fun u v ↦ (G.resistorNetwork 1).effectiveResistance_symm u v⟩ e := by
  rw [kirchhoffIndex_eq_sum_sym2]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at he
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u = v := Sym2.mk_isDiag_iff.mp he
    subst huv
    exact (G.resistorNetwork 1).effectiveResistance_self u

/-- Ordered-pair sum representation $Kf(G) = \sum_{u < v} r_G(u, v)$ on a linearly ordered vertex
type. -/
theorem kirchhoffIndex_eq_sum_lt {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) :
    kirchhoffIndex G =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 < p.2), G.effectiveResistance 1 p.1 p.2 := by
  have hsplit : ∑ p : V × V, G.effectiveResistance 1 p.1 p.2 =
      (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 < p.2),
          G.effectiveResistance 1 p.1 p.2) +
        (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 = p.2),
          G.effectiveResistance 1 p.1 p.2) +
        (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.2 < p.1),
          G.effectiveResistance 1 p.1 p.2) := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun p : V × V ↦ p.1 < p.2))
        (Finset.univ.filter (fun p : V × V ↦ p.1 = p.2)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (ne_of_lt h1) h2
    have hdisj2 : Disjoint
        (Finset.univ.filter (fun p : V × V ↦ p.1 < p.2) ∪
          Finset.univ.filter (fun p : V × V ↦ p.1 = p.2))
        (Finset.univ.filter (fun p : V × V ↦ p.2 < p.1)) :=
      Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        rcases hp1 with hlt | heq
        · exact lt_asymm hlt hp2
        · exact lt_irrefl p.2 (heq ▸ hp2)
    have hunion :
        (Finset.univ.filter (fun p : V × V ↦ p.1 < p.2) ∪
          Finset.univ.filter (fun p : V × V ↦ p.1 = p.2)) ∪
          Finset.univ.filter (fun p : V × V ↦ p.2 < p.1) = (Finset.univ : Finset (V × V)) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, hunion]
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 = p.2),
      G.effectiveResistance 1 p.1 p.2 = 0 :=
    Finset.sum_eq_zero fun p hp ↦ by
      have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
      rw [heq]; exact (G.resistorNetwork 1).effectiveResistance_self p.2
  have hgt : ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.2 < p.1),
      G.effectiveResistance 1 p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 < p.2), G.effectiveResistance 1 p.1 p.2 := by
    refine Finset.sum_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun p _ ↦
        (G.resistorNetwork 1).effectiveResistance_symm p.1 p.2
  rw [kirchhoffIndex_def, ← Fintype.sum_prod_type', hsplit, hdiag, add_zero, hgt]; ring

private lemma resistorNetwork_one_laplacianMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.resistorNetwork 1).laplacianMatrix = G.lapMatrix ℝ := by
  apply Matrix.mulVec_injective; funext x; funext i
  rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_mulVec_eq_netCurrent,
    ElectricalNetwork.ResistorNetwork.netCurrent_apply, SimpleGraph.lapMatrix_mulVec_apply']
  have hterm : ∀ j : V, (G.resistorNetwork 1).conductance i j * (x i - x j) =
      if j ∈ G.neighborFinset i then x i - x j else 0 := fun j ↦ by
    by_cases hadj : G.Adj i j
    · have hj : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr hadj
      simp [hadj, hj]
    · have hj : j ∉ G.neighborFinset i := fun h ↦ hadj ((G.mem_neighborFinset i j).mp h)
      simp [hadj, hj]
  simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- Spectral characterization of the Kirchhoff index on a connected finite simple graph `G`:
$Kf(G) = |V| \sum_{i \ge 1} \lambda_i(G)^{-1}$. -/
theorem kirchhoffIndex_eq_card_mul_sum_inv {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    kirchhoffIndex G =
      (Fintype.card V : ℝ) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val),
          1 / G.ascLapEigenvalue i := by
  classical
  have hNconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hconn
  have hL : (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse = lapPseudoInv G := by
    rw [resistorNetwork_one_laplacianMatrix_eq G, lapPseudoInv_eq_hermitianPseudoInverse]
  have hR : ∀ u v : V, G.effectiveResistance 1 u v =
      lapPseudoInv G u u + lapPseudoInv G v v - 2 * lapPseudoInv G u v := fun u v ↦ by
    rw [SimpleGraph.effectiveResistance_def,
      ← (G.resistorNetwork 1).mpEffectiveResistance_eq_effectiveResistance_of_connected hNconn u v,
      (G.resistorNetwork 1).mpEffectiveResistance_eq_entry u v, hL]
  have hrow : ∀ u : V, ∑ v : V, lapPseudoInv G u v = 0 := fun u ↦ by
    simpa [Matrix.mulVec, dotProduct] using congr_fun (lapPseudoInv_mulVec_one G) u
  rw [kirchhoffIndex_def]
  simp_rw [hR]
  rw [half_sum_entry_diff_eq_card_mul_trace (lapPseudoInv G) hrow, trace_lapPseudoInv hconn]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (one_div _).symm

private lemma card_mul_sum_sq_sub_sum_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (s.card : ℝ) * ∑ i ∈ s, x i ^ 2 - (∑ i ∈ s, x i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 := by
  have hexp : ∀ i j : ι, (x i - x j) ^ 2 = x i ^ 2 - 2 * x i * x j + x j ^ 2 :=
    fun _ _ ↦ by ring
  have hsum : ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, x i ^ 2) - 2 * (∑ i ∈ s, x i) ^ 2 := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hsum]; ring

private lemma filter_one_le_card_sub_one {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val)).card = n - 1 := by
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val) = Finset.univ.erase ⟨0, hn⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    exact ⟨fun hi ↦ ⟨fun h0 ↦ by rw [h0] at hi; simp at hi, trivial⟩,
      fun ⟨hne, _⟩ ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne (Fin.ext h0)⟩
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Cauchy–Schwarz lower bound relating the Kirchhoff index and the biharmonic index on a
connected graph with at least two vertices: $Kf(G)^2 / (n (n - 1)) \le B(G)$. -/
theorem kirchhoffIndex_sq_div_le_biharmonicIndex {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (kirchhoffIndex G) ^ 2 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≤
      biharmonicIndex G := by
  let S := Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val)
  let x : Fin (Fintype.card V) → ℝ := fun i ↦ 1 / G.ascLapEigenvalue i
  have hpos : 0 < Fintype.card V := by omega
  have hScard : (S.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [filter_one_le_card_sub_one hpos, Nat.cast_sub (by omega), Nat.cast_one]
  have hlag := card_mul_sum_sq_sub_sum_sq S x
  rw [hScard] at hlag
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, (x i - x j) ^ 2 :=
    mul_nonneg (by positivity) <|
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : (∑ i ∈ S, x i) ^ 2 ≤ ((Fintype.card V : ℝ) - 1) * ∑ i ∈ S, x i ^ 2 := by
    linarith [hlag, hnonneg]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hpos
  have hm_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hmul : (kirchhoffIndex G) ^ 2 ≤
      biharmonicIndex G * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
    rw [kirchhoffIndex_eq_card_mul_sum_inv hconn, biharmonicIndex_eq_card_mul_sum_inv_sq hconn]
    have hsq : ∀ i ∈ S, 1 / G.ascLapEigenvalue i ^ 2 = x i ^ 2 := fun i _ ↦ by simp [x]
    rw [Finset.sum_congr rfl hsq]
    calc ((Fintype.card V : ℝ) * ∑ i ∈ S, x i) ^ 2
        = (Fintype.card V : ℝ) ^ 2 * (∑ i ∈ S, x i) ^ 2 := by ring
      _ ≤ (Fintype.card V : ℝ) ^ 2 * (((Fintype.card V : ℝ) - 1) * ∑ i ∈ S, x i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = ((Fintype.card V : ℝ) * ∑ i ∈ S, x i ^ 2) *
            ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by ring
  exact (div_le_iff₀ (mul_pos hn_pos hm_pos)).mpr hmul

/-- Equality characterization in the Kirchhoff–biharmonic inequality on a connected graph with at
least two vertices: $B(G) = Kf(G)^2 / (n (n - 1))$ if and only if $G \cong K_n$. -/
theorem biharmonicIndex_eq_kirchhoffIndex_sq_div_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    biharmonicIndex G =
        (kirchhoffIndex G) ^ 2 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ↔
      Nonempty (G ≃g SimpleGraph.completeGraph (Fin (Fintype.card V))) := by
  let S := Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val)
  let x : Fin (Fintype.card V) → ℝ := fun i ↦ 1 / G.ascLapEigenvalue i
  have hpos : 0 < Fintype.card V := by omega
  have hScard : (S.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [filter_one_le_card_sub_one hpos, Nat.cast_sub (by omega), Nat.cast_one]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hpos
  have hm_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
    linarith
  have hden_ne : ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) ≠ 0 :=
    (mul_pos hn_pos hm_pos).ne'
  have hE : G.edgeSet.Nonempty := by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj _ => exact ⟨_, G.mem_edgeSet.mpr hadj⟩
  rw [← forall_ascLapEigenvalue_eq_iff_iso_completeGraph G hE, eq_div_iff hden_ne]
  have hlhs : biharmonicIndex G * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) -
      (kirchhoffIndex G) ^ 2 =
      (Fintype.card V : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, (x i - x j) ^ 2) := by
    rw [biharmonicIndex_eq_card_mul_sum_inv_sq hconn, kirchhoffIndex_eq_card_mul_sum_inv hconn]
    have hsq : ∀ i ∈ S, 1 / G.ascLapEigenvalue i ^ 2 = x i ^ 2 := fun i _ ↦ by simp [x]
    rw [Finset.sum_congr rfl hsq, ← card_mul_sum_sq_sub_sum_sq S x, hScard]
    change ((Fintype.card V : ℝ) * ∑ i ∈ S, x i ^ 2) *
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) -
        ((Fintype.card V : ℝ) * ∑ i ∈ S, x i) ^ 2 =
      (Fintype.card V : ℝ) ^ 2 *
        (((Fintype.card V : ℝ) - 1) * ∑ i ∈ S, x i ^ 2 - (∑ i ∈ S, x i) ^ 2)
    ring
  constructor
  · intro heq i j hi hj
    have hzero : (Fintype.card V : ℝ) ^ 2 *
        ((1 / 2 : ℝ) * ∑ a ∈ S, ∑ b ∈ S, (x a - x b) ^ 2) = 0 := by
      rw [← hlhs, heq, sub_self]
    have hsum0 : ∑ a ∈ S, ∑ b ∈ S, (x a - x b) ^ 2 = 0 := by
      have h1 := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 2 hn_pos.ne')
      exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
    have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    have hab := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ha j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    have hxij : x i = x j := sub_eq_zero.mp (sq_eq_zero_iff.mp hab)
    simpa [x, one_div] using congrArg Inv.inv hxij
  · intro hall
    have hsum0 : ∑ a ∈ S, ∑ b ∈ S, (x a - x b) ^ 2 = 0 :=
      Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ by
        have ha' : 1 ≤ a.val := (Finset.mem_filter.mp ha).2
        have hb' : 1 ≤ b.val := (Finset.mem_filter.mp hb).2
        simp [x, hall a b ha' hb']
    have hdiff0 : biharmonicIndex G * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) -
        (kirchhoffIndex G) ^ 2 = 0 := by
      rw [hlhs, hsum0, mul_zero, mul_zero]
    exact sub_eq_zero.mp hdiff0

end KirchhoffRelationship

/-! ### 3. Edge Addition Monotonicity and Extremal Complete Graph -/

section EdgeMonotonicity

/-- Any graph with an edge in `G.edgeSet` has at least two vertices. -/
theorem two_le_card_of_mem_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) : 2 ≤ Fintype.card V := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := (G.mem_edgeSet.mp he).ne
    have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
    exact Fintype.one_lt_card

/-- Any graph with an edge in `G.edgeSet` has strictly positive vertex cardinality. -/
theorem card_pos_of_mem_edgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ G.edgeSet) : 0 < Fintype.card V :=
  Nat.lt_of_lt_of_le (by decide) (two_le_card_of_mem_edgeSet he)

private lemma lapMatrix_sub_deleteEdges_eq_vecMulVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v)
    [DecidableRel (G.deleteEdges {s(u, v)}).Adj] :
    G.lapMatrix ℝ - (G.deleteEdges {s(u, v)}).lapMatrix ℝ =
      Matrix.vecMulVec (deltaVec u v) (deltaVec u v) := by
  have huv : u ≠ v := hadj.ne
  let G' := G.deleteEdges {s(u, v)}
  apply Matrix.mulVec_injective; funext x; funext w
  rw [Matrix.sub_mulVec, Pi.sub_apply, G.lapMatrix_mulVec_apply', G'.lapMatrix_mulVec_apply']
  have hvec : (Matrix.vecMulVec (deltaVec u v) (deltaVec u v) *ᵥ x) w =
      deltaVec u v w * (x u - x v) := by
    rw [← dotProduct_deltaVec_left u v x]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]
  rw [hvec]
  have hadj_iff : ∀ a b : V, G'.Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ s(u, v) := fun a b ↦ by
    simp [G', SimpleGraph.deleteEdges_adj]
  have hsym : ∀ a b : V, s(a, b) = s(u, v) ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) :=
    fun _ _ ↦ Sym2.eq_iff
  by_cases hwu : w = u
  · subst hwu
    have hnb : G.neighborFinset w = insert v (G'.neighborFinset w) := by
      ext z
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hadj_iff, ne_eq, hsym]
      constructor
      · intro hwz
        by_cases hzv : z = v
        · exact Or.inl hzv
        · refine Or.inr ⟨hwz, ?_⟩
          rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact hzv h
          · exact huv h
      · rintro (rfl | ⟨hwz, _⟩) <;> assumption
    have hv_notMem : v ∉ G'.neighborFinset w := by
      simp [SimpleGraph.mem_neighborFinset, hadj_iff]
    rw [hnb, Finset.sum_insert hv_notMem, deltaVec_apply_left_of_ne huv]
    ring
  · by_cases hwv : w = v
    · subst hwv
      have hnb : G.neighborFinset w = insert u (G'.neighborFinset w) := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hadj_iff, ne_eq, hsym]
        constructor
        · intro hwz
          by_cases hzu : z = u
          · exact Or.inl hzu
          · refine Or.inr ⟨hwz, ?_⟩
            rintro (⟨h, _⟩ | ⟨_, h⟩)
            · exact huv h.symm
            · exact hzu h
        · rintro (rfl | ⟨hwz, _⟩)
          · exact hadj.symm
          · exact hwz
      have hu_notMem : u ∉ G'.neighborFinset w := by
        simp [SimpleGraph.mem_neighborFinset, hadj_iff]
      rw [hnb, Finset.sum_insert hu_notMem, deltaVec_apply_right_of_ne huv]
      ring
    · have hnb : G'.neighborFinset w = G.neighborFinset w := by
        ext z
        simp only [SimpleGraph.mem_neighborFinset, hadj_iff, ne_eq, hsym]
        constructor
        · exact fun h ↦ h.1
        · refine fun hwz ↦ ⟨hwz, ?_⟩
          rintro (⟨h, _⟩ | ⟨h, _⟩)
          · exact hwu h
          · exact hwv h
      rw [hnb, sub_self, deltaVec_apply_of_ne hwu hwv, zero_mul]

private lemma eigenvalues₀_congr {V : Type*} [Fintype V] [DecidableEq V]
    {M N : Matrix V V ℝ} (hM : M.IsHermitian) (hN : N.IsHermitian) (hMN : M = N) :
    hM.eigenvalues₀ = hN.eigenvalues₀ := by
  subst hMN; rfl

private lemma lapMatrix_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) [r₁ : DecidableRel G₁.Adj]
    [r₂ : DecidableRel G₂.Adj] :
    @SimpleGraph.lapMatrix V ℝ _ G₁ r₁ _ _ = @SimpleGraph.lapMatrix V ℝ _ G₂ r₂ _ _ := by
  subst h; rw [Subsingleton.elim r₁ r₂]

/-- In single-edge deletion $G' = G - e$, both graphs have smallest Laplacian eigenvalue $0$. -/
theorem ascLapEigenvalue_deleteEdges_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).ascLapEigenvalue ⟨0, card_pos_of_mem_edgeSet he⟩ = 0 ∧
      G.ascLapEigenvalue ⟨0, card_pos_of_mem_edgeSet he⟩ = 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (card_pos_of_mem_edgeSet he)
  exact ⟨(G.deleteEdges {e}).ascLapEigenvalue_zero, G.ascLapEigenvalue_zero⟩

/-- Single-edge deletion does not increase any ascending Laplacian eigenvalue:
$\lambda_i(G - e) \le \lambda_i(G)$. -/
theorem ascLapEigenvalue_deleteEdges_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∀ i : Fin (Fintype.card V), (G.deleteEdges {e}).ascLapEigenvalue i ≤ G.ascLapEigenvalue i := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    let G' := G.deleteEdges {s(u, v)}
    let C : Matrix V V ℝ := Matrix.vecMulVec (deltaVec u v) (deltaVec u v)
    have hsub : G.lapMatrix ℝ - G'.lapMatrix ℝ = C :=
      lapMatrix_sub_deleteEdges_eq_vecMulVec G hadj
    have hadd : G.lapMatrix ℝ = G'.lapMatrix ℝ + C := eq_add_of_sub_eq' hsub
    have hC_psd : C.PosSemidef := by
      simpa [C] using Matrix.posSemidef_vecMulVec_self_star (deltaVec u v)
    have hC_herm : C.IsHermitian := hC_psd.isHermitian
    have hA := G.isHermitian_lapMatrix ℝ
    have hB := G'.isHermitian_lapMatrix ℝ
    intro i
    have hpos : 0 < Fintype.card V := Nat.zero_lt_of_lt i.isLt
    let j_last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt hpos Nat.one_pos⟩
    have hweyl := hB.le_eigenvalues₀_add hC_herm (i := i.rev) (j := j_last) (k := i.rev)
      (by simp [j_last]; omega)
    have hC_nn : 0 ≤ hC_herm.eigenvalues₀ j_last := hC_psd.eigenvalues₀_nonneg j_last
    have hcongr := congrFun (eigenvalues₀_congr hA (hB.add hC_herm) hadd) i.rev
    rw [G'.ascLapEigenvalue_apply, G.ascLapEigenvalue_apply, hcongr]
    linarith

/-- Single-edge deletion satisfies the upper interlacing bound:
$\lambda_i(G) \le \lambda_{i+1}(G - e)$. -/
theorem ascLapEigenvalue_le_deleteEdges_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∀ (i : Fin (Fintype.card V)) (hi : i.val + 1 < Fintype.card V),
      G.ascLapEigenvalue i ≤ (G.deleteEdges {e}).ascLapEigenvalue ⟨i.val + 1, hi⟩ := by
  classical
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp he
    let G' := G.deleteEdges {s(u, v)}
    let C : Matrix V V ℝ := Matrix.vecMulVec (deltaVec u v) (deltaVec u v)
    have hsub : G.lapMatrix ℝ - G'.lapMatrix ℝ = C :=
      lapMatrix_sub_deleteEdges_eq_vecMulVec G hadj
    have hC_rank : C.rank ≤ 1 := by
      let L : Matrix V (Fin 1) ℝ := Matrix.of fun a _ ↦ deltaVec u v a
      let R : Matrix (Fin 1) V ℝ := Matrix.of fun _ b ↦ deltaVec u v b
      have hLR : C = L * R := by
        ext a b; simp [C, L, R, Matrix.mul_apply, Matrix.vecMulVec_apply]
      rw [hLR]
      exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
    have hA := G.isHermitian_lapMatrix ℝ
    have hB := G'.isHermitian_lapMatrix ℝ
    intro i hi
    rw [G.ascLapEigenvalue_apply, G'.ascLapEigenvalue_apply]
    exact hA.eigenvalues₀_le_of_rank_sub_le hB (r := 1) (hsub ▸ hC_rank)
      (by simp only [Fin.val_rev]; omega)

/-- Full Laplacian eigenvalue interlacing under single-edge deletion $G' = G - e$:
$0 = \lambda_1(G') = \lambda_1(G) \le \lambda_2(G') \le \lambda_2(G) \le \dots$
$\le \lambda_n(G') \le \lambda_n(G)$. -/
theorem ascLapEigenvalue_deleteEdges_interlace {V : Type*} [Fintype V] (G : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).ascLapEigenvalue ⟨0, card_pos_of_mem_edgeSet he⟩ = 0 ∧
      G.ascLapEigenvalue ⟨0, card_pos_of_mem_edgeSet he⟩ = 0 ∧
      (∀ i : Fin (Fintype.card V),
        (G.deleteEdges {e}).ascLapEigenvalue i ≤ G.ascLapEigenvalue i) ∧
      (∀ (i : Fin (Fintype.card V)) (hi : i.val + 1 < Fintype.card V),
        G.ascLapEigenvalue i ≤ (G.deleteEdges {e}).ascLapEigenvalue ⟨i.val + 1, hi⟩) :=
  ⟨(ascLapEigenvalue_deleteEdges_zero G he).1,
   (ascLapEigenvalue_deleteEdges_zero G he).2,
   ascLapEigenvalue_deleteEdges_le G he,
   ascLapEigenvalue_le_deleteEdges_succ G he⟩

private lemma sum_ascLapEigenvalue_eq_trace {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.ascLapEigenvalue i = (G.lapMatrix ℝ).trace := by
  let z := lapEigenbasis G
  have hdecomp := lapMatrix_eq_sum_vecMulVec G z (lapMatrix_mulVec_lapEigenbasis G)
  have htr : ∀ k : Fin (Fintype.card V),
      (Matrix.vecMulVec ⇑(z k) ⇑(z k)).trace = 1 := fun k ↦ by
    have hnorm : ‖z k‖ ^ 2 = 1 := by rw [z.orthonormal.1 k, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, sq, Real.norm_eq_abs] using
      hnorm
  conv_rhs => rw [hdecomp, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.trace_smul, htr k, smul_eq_mul, mul_one]

private lemma trace_vecMulVec_deltaVec {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v) :
    (Matrix.vecMulVec (deltaVec u v) (deltaVec u v)).trace = 2 := by
  classical
  have htr : (Matrix.vecMulVec (deltaVec u v) (deltaVec u v)).trace =
      ∑ x : V, (deltaVec u v x) ^ 2 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, sq]
  rw [htr, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    deltaVec_apply_left_of_ne huv, deltaVec_apply_right_of_ne huv]
  have hrest : ∑ x ∈ (Finset.univ.erase u).erase v, (deltaVec u v x) ^ 2 = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [deltaVec_apply_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        (Finset.mem_erase.mp hx).1, zero_pow two_ne_zero]
  rw [hrest]; norm_num

/-- Strict edge-addition monotonicity of the biharmonic index: if $G$ is connected and
$e \in E(G^c)$, then $B(G + e) < B(G)$. -/
theorem biharmonicIndex_sup_fromEdgeSet_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {e : Sym2 V} (he : e ∈ Gᶜ.edgeSet) :
    biharmonicIndex (G ⊔ SimpleGraph.fromEdgeSet {e}) < biharmonicIndex G := by
  classical
  have : Nonempty V := hconn.nonempty
  induction e using Sym2.ind with
  | _ u v =>
    have hcadj : Gᶜ.Adj u v := Gᶜ.mem_edgeSet.mp he
    have huv : u ≠ v := hcadj.ne
    have hnadj : ¬ G.Adj u v := hcadj.2
    let G' := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
    have hadj' : G'.Adj u v := Or.inr ⟨by simp, huv⟩
    have he' : s(u, v) ∈ G'.edgeSet := G'.mem_edgeSet.mpr hadj'
    have hdel : G'.deleteEdges {s(u, v)} = G := by
      ext a b
      simp only [G', SimpleGraph.deleteEdges_adj, SimpleGraph.sup_adj,
        SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨h1 | ⟨h2, _⟩, h3⟩
        · exact h1
        · exact absurd h2 h3
      · intro hab
        refine ⟨Or.inl hab, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnadj hab
        · exact hnadj hab.symm
    have hconn' : G'.Connected := SimpleGraph.Connected.mk fun a b ↦ (hconn a b).mono le_sup_left
    have hle : ∀ i : Fin (Fintype.card V), G.ascLapEigenvalue i ≤ G'.ascLapEigenvalue i := by
      simpa [hdel] using ascLapEigenvalue_deleteEdges_le G' he'
    have hL : G'.lapMatrix ℝ - G.lapMatrix ℝ =
        Matrix.vecMulVec (deltaVec u v) (deltaVec u v) := by
      have h := lapMatrix_sub_deleteEdges_eq_vecMulVec G' hadj'
      rwa [lapMatrix_eq_of_eq hdel] at h
    have htr : ∑ i : Fin (Fintype.card V), G'.ascLapEigenvalue i =
        (∑ i : Fin (Fintype.card V), G.ascLapEigenvalue i) + 2 := by
      rw [sum_ascLapEigenvalue_eq_trace G', sum_ascLapEigenvalue_eq_trace G,
        show G'.lapMatrix ℝ = G.lapMatrix ℝ + Matrix.vecMulVec (deltaVec u v) (deltaVec u v) from
          eq_add_of_sub_eq' hL,
        Matrix.trace_add, trace_vecMulVec_deltaVec huv]
    let S := Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val)
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hS_eq : S = Finset.univ.erase ⟨0, hpos⟩ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      exact ⟨fun hi ↦ ⟨fun h0 ↦ by rw [h0] at hi; simp at hi, trivial⟩,
        fun ⟨hne, _⟩ ↦ Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hne (Fin.ext h0)⟩
    have htrS : ∑ i ∈ S, G'.ascLapEigenvalue i = (∑ i ∈ S, G.ascLapEigenvalue i) + 2 := by
      rw [hS_eq]
      have h1 := Finset.add_sum_erase Finset.univ G'.ascLapEigenvalue (Finset.mem_univ ⟨0, hpos⟩)
      have h2 := Finset.add_sum_erase Finset.univ G.ascLapEigenvalue (Finset.mem_univ ⟨0, hpos⟩)
      rw [G'.ascLapEigenvalue_zero, zero_add] at h1
      rw [G.ascLapEigenvalue_zero, zero_add] at h2
      linarith
    have hsum_lt : ∑ i ∈ S, G.ascLapEigenvalue i < ∑ i ∈ S, G'.ascLapEigenvalue i := by linarith
    obtain ⟨j, hjS, hj_lt⟩ : ∃ j ∈ S, G.ascLapEigenvalue j < G'.ascLapEigenvalue j := by
      by_contra hnone
      push Not at hnone
      exact (not_le_of_gt hsum_lt) (Finset.sum_le_sum hnone)
    have hterm_le : ∀ i ∈ S,
        1 / (G'.ascLapEigenvalue i) ^ 2 ≤ 1 / (G.ascLapEigenvalue i) ^ 2 := fun i hi ↦ by
      have hi1 : 1 ≤ i.val := (Finset.mem_filter.mp hi).2
      have hpos_i : 0 < G.ascLapEigenvalue i := ascLapEigenvalue_pos_of_connected hconn hi1
      exact one_div_le_one_div_of_le (sq_pos_of_pos hpos_i)
        (pow_le_pow_left₀ hpos_i.le (hle i) 2)
    have hterm_lt : 1 / (G'.ascLapEigenvalue j) ^ 2 < 1 / (G.ascLapEigenvalue j) ^ 2 := by
      have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hjS).2
      have hpos_j : 0 < G.ascLapEigenvalue j := ascLapEigenvalue_pos_of_connected hconn hj1
      have hsq_lt : (G.ascLapEigenvalue j) ^ 2 < (G'.ascLapEigenvalue j) ^ 2 :=
        sq_lt_sq' (by linarith) hj_lt
      exact one_div_lt_one_div_of_lt (sq_pos_of_pos hpos_j) hsq_lt
    rw [biharmonicIndex_eq_card_mul_sum_inv_sq hconn',
      biharmonicIndex_eq_card_mul_sum_inv_sq hconn]
    exact mul_lt_mul_of_pos_left (Finset.sum_lt_sum hterm_le ⟨j, hjS, hterm_lt⟩)
      (Nat.cast_pos.mpr hpos)

/-- Biharmonic index of the complete graph `⊤ : SimpleGraph V` on any nonempty finite vertex set:
$B(K_n) = (n - 1) / n$. -/
theorem biharmonicIndex_top {V : Type*} [Fintype V] [Nonempty V] :
    biharmonicIndex (⊤ : SimpleGraph V) = ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  have hconn : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  rw [biharmonicIndex_eq_card_mul_sum_inv_sq hconn]
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hpos
  let S := Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ 1 ≤ i.val)
  have hterm : ∀ i ∈ S,
      1 / ((⊤ : SimpleGraph V).ascLapEigenvalue i) ^ 2 = 1 / (Fintype.card V : ℝ) ^ 2 :=
    fun i hi ↦ by rw [ascLapEigenvalue_top_of_one_le (Finset.mem_filter.mp hi).2]
  have hScard : (S.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [filter_one_le_card_sub_one hpos, Nat.cast_sub hpos, Nat.cast_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hScard]
  field_simp [hn_pos.ne']

/-- Biharmonic index of any graph isomorphic to `SimpleGraph.completeGraph (Fin (Fintype.card V))`
on a nonempty finite vertex set: $B(G) = (n - 1) / n$. -/
theorem biharmonicIndex_of_iso_completeGraph {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V}
    (hiso : Nonempty (G ≃g SimpleGraph.completeGraph (Fin (Fintype.card V)))) :
    biharmonicIndex G = ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  rw [(eq_top_iff_nonempty_iso_completeGraph G).mpr hiso]
  exact biharmonicIndex_top

/-- Sharp lower bound for the biharmonic index of any connected finite simple graph:
$B(G) \ge (n - 1) / n$. -/
theorem card_sub_one_div_card_le_biharmonicIndex {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ≤ biharmonicIndex G := by
  classical
  have : Nonempty V := hconn.nonempty
  have haux : ∀ (k : ℕ) (H : SimpleGraph V),
      H.Connected → Hᶜ.edgeFinset.card = k →
        ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ≤ biharmonicIndex H := by
    intro k
    induction k with
    | zero =>
      intro H _ hk
      have hbot : Hᶜ = ⊥ := by
        rw [← SimpleGraph.edgeFinset_eq_empty]
        exact Finset.card_eq_zero.mp hk
      have htop : H = ⊤ := by rw [← compl_compl H, hbot, compl_bot]
      rw [htop, biharmonicIndex_top]
    | succ m ih =>
      intro H hHconn hk
      have hne : Hᶜ.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he_fin⟩ := hne
      have he : e ∈ Hᶜ.edgeSet := Hᶜ.mem_edgeFinset.mp he_fin
      let H' := H ⊔ SimpleGraph.fromEdgeSet {e}
      have hH'conn : H'.Connected :=
        SimpleGraph.Connected.mk fun a b ↦ (hHconn a b).mono le_sup_left
      have hcompl : H'ᶜ = Hᶜ.deleteEdges {e} := by
        ext a b
        simp only [H', SimpleGraph.compl_adj, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj,
          Set.mem_singleton_iff, SimpleGraph.deleteEdges_adj]
        constructor
        · rintro ⟨hab, hnot⟩
          exact ⟨⟨hab, fun h ↦ hnot (Or.inl h)⟩, fun heq ↦ hnot (Or.inr ⟨heq, hab⟩)⟩
        · rintro ⟨⟨hab, hnotH⟩, hne_e⟩
          exact ⟨hab, fun h ↦ h.elim hnotH (fun ⟨heq, _⟩ ↦ hne_e heq)⟩
      have hcard' : H'ᶜ.edgeFinset.card = m := by
        have hfin : H'ᶜ.edgeFinset = Hᶜ.edgeFinset \ {e} := by
          ext x; simp [hcompl, SimpleGraph.edgeSet_deleteEdges]
        rw [hfin, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he_fin),
          Finset.card_singleton, hk]
        omega
      have hle := ih H' hH'conn (by convert hcard')
      have hlt := biharmonicIndex_sup_fromEdgeSet_lt hHconn he
      linarith
  exact haux Gᶜ.edgeFinset.card G hconn rfl

/-- Equality characterization for the lower bound on the biharmonic index of a connected graph:
$B(G) = (n - 1) / n$ if and only if $G \cong K_n$. -/
theorem biharmonicIndex_eq_card_sub_one_div_card_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    biharmonicIndex G = ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) ↔
      Nonempty (G ≃g SimpleGraph.completeGraph (Fin (Fintype.card V))) := by
  classical
  have : Nonempty V := hconn.nonempty
  rw [← eq_top_iff_nonempty_iso_completeGraph G]
  refine ⟨fun heq ↦ ?_, fun htop ↦ htop ▸ biharmonicIndex_top⟩
  by_contra hntop
  have hc_nbot : Gᶜ ≠ ⊥ := fun hbot ↦ hntop (by rw [← compl_compl G, hbot, compl_bot])
  have hne : Gᶜ.edgeSet.Nonempty := by
    rwa [Set.nonempty_iff_ne_empty, ne_eq, SimpleGraph.edgeSet_eq_empty]
  obtain ⟨e, he⟩ := hne
  let G' := G ⊔ SimpleGraph.fromEdgeSet {e}
  have hconn' : G'.Connected := SimpleGraph.Connected.mk fun a b ↦ (hconn a b).mono le_sup_left
  have hle := card_sub_one_div_card_le_biharmonicIndex hconn'
  have hlt := biharmonicIndex_sup_fromEdgeSet_lt hconn he
  linarith

end EdgeMonotonicity

/-! ### 4. Concrete Separation Witness on `SimpleGraph.pathGraph 3` -/

section Witness

private lemma lapMatrix_pathGraph_three :
    (SimpleGraph.pathGraph 3).lapMatrix ℝ =
      !![(1 : ℝ), -1, 0; -1, 2, -1; 0, -1, 1] := by
  ext i j
  have hm : ((SimpleGraph.pathGraph 3).lapMatrix ℝ *ᵥ Pi.single j (1 : ℝ)) i =
      (SimpleGraph.pathGraph 3).lapMatrix ℝ i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hm, (SimpleGraph.pathGraph 3).lapMatrix_mulVec_apply']
  have h0 : (SimpleGraph.pathGraph 3).neighborFinset 0 = {1} := by decide
  have h1 : (SimpleGraph.pathGraph 3).neighborFinset 1 = {0, 2} := by decide
  have h2 : (SimpleGraph.pathGraph 3).neighborFinset 2 = {1} := by decide
  fin_cases i <;> dsimp
  · rw [h0, Finset.sum_singleton]
    fin_cases j <;> dsimp <;>
      simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      norm_num
  · rw [h1, Finset.sum_pair (by decide)]
    fin_cases j <;> dsimp <;>
      simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      norm_num
  · rw [h2, Finset.sum_singleton]
    fin_cases j <;> dsimp <;>
      simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      norm_num

private lemma lapPseudoInv_pathGraph_three :
    lapPseudoInv (SimpleGraph.pathGraph 3) =
      (1 / 9 : ℝ) • !![(5 : ℝ), -1, -4; -1, 2, -1; -4, -1, 5] := by
  rw [lapPseudoInv_eq_hermitianPseudoInverse]
  symm
  let P : Matrix (Fin 3) (Fin 3) ℝ := (1 / 9 : ℝ) • !![(5 : ℝ), -1, -4; -1, 2, -1; -4, -1, 5]
  refine Matrix.eq_hermitianPseudoInverse_of_penrose
    ((SimpleGraph.pathGraph 3).isHermitian_lapMatrix ℝ) ?_ ?_ ?_ ?_
  · ext i j
    rw [lapMatrix_pathGraph_three]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j
    rw [lapMatrix_pathGraph_three]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, lapMatrix_pathGraph_three]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial, lapMatrix_pathGraph_three]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Concrete non-complete connected witness on `SimpleGraph.pathGraph 3` (`Fin 3`):
- $P_3$ is connected and not isomorphic to $K_3$;
- $Kf(P_3) = 4$ and $B(P_3) = 10/3$;
- strict Cauchy–Schwarz inequality $Kf(P_3)^2 / (3 \cdot 2) = 8/3 < 10/3 = B(P_3)$;
- strict edge-addition monotonicity $B(P_3 + s(0, 2)) = 2/3 < 10/3 = B(P_3)$;
- strict extremal complete-graph gap $(3 - 1) / 3 = 2/3 < 10/3 = B(P_3)$. -/
theorem pathGraph_three_biharmonicIndex_witness :
    let P3 := SimpleGraph.pathGraph 3
    let e : Sym2 (Fin 3) := s((0 : Fin 3), 2)
    P3.Connected ∧
      ¬ Nonempty (P3 ≃g SimpleGraph.completeGraph (Fin 3)) ∧
      e ∈ P3ᶜ.edgeSet ∧
      kirchhoffIndex P3 = 4 ∧
      biharmonicIndex P3 = 10 / 3 ∧
      (kirchhoffIndex P3) ^ 2 / ((3 : ℝ) * ((3 : ℝ) - 1)) < biharmonicIndex P3 ∧
      biharmonicIndex (P3 ⊔ SimpleGraph.fromEdgeSet {e}) < biharmonicIndex P3 ∧
      ((3 : ℝ) - 1) / (3 : ℝ) < biharmonicIndex P3 := by
  intro P3 e
  have hconn : P3.Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hniso : ¬ Nonempty (P3 ≃g SimpleGraph.completeGraph (Fin 3)) := fun ⟨φ⟩ ↦
    absurd (φ.map_rel_iff.mp (φ.injective.ne (by decide : (0 : Fin 3) ≠ 2)))
      (by decide : ¬ P3.Adj 0 2)
  have he : e ∈ P3ᶜ.edgeSet := by
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
    exact ⟨by decide, by decide⟩
  have hP3_sq : lapPseudoInvSq P3 =
      (1 / 81 : ℝ) • !![(42 : ℝ), -3, -39; -3, 6, -3; -39, -3, 42] := by
    rw [lapPseudoInvSq_def, lapPseudoInv_pathGraph_three]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hB : biharmonicIndex P3 = 10 / 3 := by
    rw [biharmonicIndex_eq_mul_trace_lapPseudoInvSq, hP3_sq, Matrix.trace_smul, smul_eq_mul]
    simp [Matrix.trace, Fin.sum_univ_three]
    norm_num
  have hK : kirchhoffIndex P3 = 4 := by
    rw [kirchhoffIndex_eq_sum_lt]
    have hfilt : Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) =
        {(0, 1), (0, 2), (1, 2)} := by decide
    rw [hfilt]
    have hr01 : P3.effectiveResistance 1 0 1 = 1 := by
      let φ : Fin 3 → ℝ := fun | 0 => 1 | 1 => 0 | 2 => 0
      have hφ : (P3.resistorNetwork 1).IsUnitPotential 0 1 φ := by
        rw [ElectricalNetwork.ResistorNetwork.isUnitPotential_iff_of_ne _ (by decide)]
        have h01 : P3.Adj 0 1 := by decide
        have h02 : ¬ P3.Adj 0 2 := by decide
        have h10 : P3.Adj 1 0 := by decide
        have h12 : P3.Adj 1 2 := by decide
        have h20 : ¬ P3.Adj 2 0 := by decide
        have h21 : P3.Adj 2 1 := by decide
        refine ⟨?_, ?_, fun x hx0 hx1 ↦ ?_⟩
        · simp [ElectricalNetwork.ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, φ,
            SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01,
            SimpleGraph.resistorNetwork_conductance_of_not_adj 1 h02]
        · simp [ElectricalNetwork.ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, φ,
            SimpleGraph.resistorNetwork_conductance_of_adj one_pos h10,
            SimpleGraph.resistorNetwork_conductance_of_adj one_pos h12]
        · have hx2 : x = 2 := by fin_cases x <;> simp_all
          subst hx2
          simp [ElectricalNetwork.ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, φ,
            SimpleGraph.resistorNetwork_conductance_of_not_adj 1 h20,
            SimpleGraph.resistorNetwork_conductance_of_adj one_pos h21]
      rw [SimpleGraph.effectiveResistance_def,
        ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]
      simp [φ]
    have hr12 : P3.effectiveResistance 1 1 2 = 1 := by
      let φ : Fin 3 → ℝ := fun | 0 => 1 | 1 => 1 | 2 => 0
      have hφ : (P3.resistorNetwork 1).IsUnitPotential 1 2 φ := by
        rw [ElectricalNetwork.ResistorNetwork.isUnitPotential_iff_of_ne _ (by decide)]
        have h01 : P3.Adj 0 1 := by decide
        have h02 : ¬ P3.Adj 0 2 := by decide
        have h10 : P3.Adj 1 0 := by decide
        have h12 : P3.Adj 1 2 := by decide
        have h20 : ¬ P3.Adj 2 0 := by decide
        have h21 : P3.Adj 2 1 := by decide
        refine ⟨?_, ?_, fun x hx1 hx2 ↦ ?_⟩
        · simp [ElectricalNetwork.ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, φ,
            SimpleGraph.resistorNetwork_conductance_of_adj one_pos h10,
            SimpleGraph.resistorNetwork_conductance_of_adj one_pos h12]
        · simp [ElectricalNetwork.ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, φ,
            SimpleGraph.resistorNetwork_conductance_of_not_adj 1 h20,
            SimpleGraph.resistorNetwork_conductance_of_adj one_pos h21]
        · have hx0 : x = 0 := by fin_cases x <;> simp_all
          subst hx0
          simp [ElectricalNetwork.ResistorNetwork.netCurrent_apply, Fin.sum_univ_three, φ,
            SimpleGraph.resistorNetwork_conductance_of_adj one_pos h01,
            SimpleGraph.resistorNetwork_conductance_of_not_adj 1 h02]
      rw [SimpleGraph.effectiveResistance_def,
        ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]
      simp [φ]
    have hr02 : P3.effectiveResistance 1 0 2 = 2 := by
      simpa using SimpleGraph.effectiveResistance_pathGraph_three one_pos
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hr01, hr02, hr12]
    norm_num
  refine ⟨hconn, hniso, he, hK, hB, ?_, biharmonicIndex_sup_fromEdgeSet_lt hconn he, ?_⟩
  · rw [hK, hB]; norm_num
  · rw [hB]; norm_num

end Witness

end Papers.arxiv_2110_02656

end
