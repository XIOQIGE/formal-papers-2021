module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Markowsky, José Palacios, "Several
   consequences of adding or removing an edge from an electric network", arXiv:2104.09706,
   https://arxiv.org/abs/2104.09706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Papers.arxiv_2104_09706.EdgeDeletionResistance
public import Papers.arxiv_2104_09706.WalkRegularSymmetry

import PaperLib.Combinatorics.ElectricalNetwork.ConductanceBridge
import PaperLib.Combinatorics.ElectricalNetwork.Kemeny
import PaperLib.Probability.CoveringHittingTimes.TailBounds
import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime
import Mathlib.Data.Nat.Totient

/-!
# Edge-Deletion Hitting Times on Walk-Regular Graphs and Symmetric Families

Formalizes Theorem 4 (``) and all worked network families in Section 3 of
Markowsky–Palacios (`arXiv:2104.09706`):
- rank-one Sherman–Morrison formula for the Laplacian Moore–Penrose pseudoinverse `L_{G'}^+` of
  a graph `G' = G \ {ab}` obtained by deleting a non-bridge edge `ab`;
- persistence of pairwise hitting-time symmetry `E_a T_b^{G'} = E_b T_a^{G'}` when `G` is a
  connected walk-regular finite simple graph and `ab` is a non-bridge edge;
- Theorem 4 (``, `main.tex:394--399`):
  `E_a T_b^{G'} = ((|E| - 1) R_{ab}) / (1 - R_{ab}) = (E_a T_b - R_{ab}) / (1 - R_{ab})`;
- explicit pre- and post-deletion hitting-time formulas for connected regular edge-transitive
  graphs (`(|E| - 1)(|V| - 1) / (|E| - |V| + 1)`), the `n`-cycle `C_n` (`(n - 1)^2`), the
  complete graph `K_n` (`(n(n - 1) - 2) / (n - 2)`), the `3`-dimensional hypercube `Q_3`
  (`7` to `77 / 5 = 15.4`), and the unitary Cayley graph `Cay(ℤ_n, U_n)`.

## Main declarations

- `laplacianMatrix_deleteEdges_eq_sub_rankOnePair`,
  `laplacianMatrix_deleteEdges_hermitianPseudoInverse_eq`: rank-one update for `L_{G'}^+`.
- `IsWalkRegular.toReal_meanHittingTime_deleteEdges_comm`: `E_a T_b^{G'} = E_b T_a^{G'}`.
- `IsWalkRegular.toReal_meanHittingTime_deleteEdges_eq` (``):
  `E_a T_b^{G'} = ((|E| - 1) R_{ab}) / (1 - R_{ab}) = (E_a T_b - R_{ab}) / (1 - R_{ab})`.
- `toReal_meanHittingTime_of_isRegularOfDegree_of_isEdgeTransitive`,
  `toReal_meanHittingTime_deleteEdges_of_isRegularOfDegree_of_isEdgeTransitive`: regular
  edge-transitive graphs before and after edge deletion.
- `toReal_meanHittingTime_cycleGraph`, `toReal_meanHittingTime_top`,
  `toReal_meanHittingTime_hypercubeGraph_three`, `toReal_meanHittingTime_unitaryCayleyGraph`:
  worked families in Section 3.
- `isWalkRegular_deleteEdges_nonvacuity_witness`: concrete non-vacuity witness for Theorem 4 on
  `cycleGraph 4`.

## Source correspondence

- `main.tex`:
  - Section 3, `` (L394--L399):
    `IsWalkRegular.toReal_meanHittingTime_deleteEdges_eq`.
  - Section 3, regular edge-transitive example (L403--L404):
    `toReal_meanHittingTime_of_isRegularOfDegree_of_isEdgeTransitive`,
    `toReal_meanHittingTime_deleteEdges_of_isRegularOfDegree_of_isEdgeTransitive`.
  - Section 3, `C_n`, `K_n`, `Q_3`, and `Cay(ℤ_n, U_n)` examples (L407--L408):
    `toReal_meanHittingTime_cycleGraph`, `toReal_meanHittingTime_top`,
    `toReal_meanHittingTime_hypercubeGraph_three`, `toReal_meanHittingTime_unitaryCayleyGraph`.

## Formalization notes

- In `main.tex:400--401`, the proof of Theorem 4 asserts that non-deleted paths retain identical
  transition probabilities in `G'` and `G`; deleting `ab` actually rescales transition
  probabilities at visits to `a` and `b` from `1 / d` to `1 / (d - 1)` (witnessed on `C_4` in
  `exists_cycleGraph_four_step_prob_change`). The statement of Theorem 4 remains valid and is
  proved via the rank-one Laplacian pseudoinverse formula.
-/

public section

namespace Papers.arxiv_2104_09706

open ElectricalNetwork Matrix MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Rank-One Laplacian Pseudoinverse Update under Edge Deletion -/

section LaplacianRankOneUpdate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting an edge `s(a, b)` of a simple graph `G` subtracts `rankOnePair a b` from the unit
combinatorial Laplacian matrix `(G.resistorNetwork 1).laplacianMatrix`. -/
theorem laplacianMatrix_deleteEdges_eq_sub_rankOnePair {G : SimpleGraph V} {a b : V}
    (hab : G.Adj a b) :
    ((G.deleteEdges {s(a, b)}).resistorNetwork 1).laplacianMatrix =
      (G.resistorNetwork 1).laplacianMatrix - rankOnePair a b := by
  classical
  have hne : a ≠ b := hab.ne
  rw [← resistorNetworkDeleteEdge_resistorNetwork_one]
  ext i j
  rw [Matrix.sub_apply, ResistorNetwork.laplacianMatrix_apply,
    ResistorNetwork.laplacianMatrix_apply, rankOnePair_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hterm : ∀ k : V,
        ((resistorNetworkDeleteEdge (G.resistorNetwork 1) a b).conductance i k -
          (G.resistorNetwork 1).conductance i k) =
        if k = (if i = a then b else a) then
          (if i = a ∨ i = b then (-1 : ℝ) else 0)
        else 0 := fun k ↦ by
      by_cases hia : i = a
      · subst hia
        by_cases hkb : k = b
        · subst hkb
          simp [resistorNetwork_conductance_of_adj one_pos hab]
        · have hpair : s(i, k) ≠ s(i, b) := by
            intro hEq
            rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact hkb rfl
            · exact hne rfl
          simp [resistorNetworkDeleteEdge_conductance_of_ne _ hpair, hkb]
      · by_cases hib : i = b
        · subst hib
          by_cases hka : k = a
          · subst hka
            simp [resistorNetwork_conductance_of_adj one_pos hab.symm, hne.symm]
          · have hpair : s(i, k) ≠ s(a, i) := by
              intro hEq
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
              · exact hne rfl
              · exact hka rfl
            simp [resistorNetworkDeleteEdge_conductance_of_ne _ hpair, hka, hne.symm]
        · have hpair : s(i, k) ≠ s(a, b) := by
            intro hEq
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hia rfl
            · exact hib rfl
          simp [resistorNetworkDeleteEdge_conductance_of_ne _ hpair, hia, hib]
    have hsum_diff :
        ∑ k : V, (resistorNetworkDeleteEdge (G.resistorNetwork 1) a b).conductance i k -
          ∑ k : V, (G.resistorNetwork 1).conductance i k =
        if i = a ∨ i = b then (-1 : ℝ) else 0 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hterm]
      simp
    have hdiag_quad :
        (((if i = a then (1 : ℝ) else 0) - if i = b then 1 else 0) *
          ((if i = a then (1 : ℝ) else 0) - if i = b then 1 else 0)) =
        if i = a ∨ i = b then 1 else 0 := by
      by_cases hia : i = a <;> by_cases hib : i = b
      · exfalso; exact hne (hia.symm.trans hib)
      · simp [hia, hne]
      · simp [hib, hne.symm]
      · simp [hia, hib]
    by_cases hor : i = a ∨ i = b
    · simp only [hor, ↓reduceIte] at hsum_diff hdiag_quad
      linarith
    · simp only [hor, ↓reduceIte] at hsum_diff hdiag_quad
      linarith
  · simp only [hij, ↓reduceIte]
    by_cases hpair : s(i, j) = s(a, b)
    · rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [resistorNetwork_conductance_of_adj one_pos hab, hne, hne.symm]
      · simp [resistorNetwork_conductance_of_adj one_pos hab.symm, hne, hne.symm]
    · have hquad : (((if i = a then (1 : ℝ) else 0) - if i = b then 1 else 0) *
          ((if j = a then (1 : ℝ) else 0) - if j = b then 1 else 0)) = 0 := by
        by_cases hia : i = a <;> by_cases hib : i = b <;>
          by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all
      simp [resistorNetworkDeleteEdge_conductance_of_ne _ hpair, hquad]

/-- **Sherman–Morrison formula for the Laplacian pseudoinverse under single-edge deletion:**
if `G` is connected and `ab` is a non-bridge edge of `G`, then for `G' = G.deleteEdges {s(a, b)}`,
`L_{G'}^+ = L_G^+ + (1 - R_{ab})⁻¹ • vecMulVec (L_G^+ *ᵥ δ_{a,b}) (L_G^+ *ᵥ δ_{a,b})`. -/
theorem laplacianMatrix_deleteEdges_hermitianPseudoInverse_eq {G : SimpleGraph V}
    (hconn : G.Connected) {a b : V} (hab : G.Adj a b) (hnb : ¬ G.IsBridge s(a, b)) :
    ((G.deleteEdges {s(a, b)}).resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse =
      (G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse +
        (1 - G.effectiveResistance 1 a b)⁻¹ •
          Matrix.vecMulVec
            ((G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse *ᵥ unitDemand a b)
            ((G.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse *ᵥ unitDemand a b) := by
  let N := G.resistorNetwork 1
  let G' := G.deleteEdges {s(a, b)}
  let N' := G'.resistorNetwork 1
  have hconn' : G'.Connected := hconn.preconnected.connected_deleteEdges_of_not_isBridge hnb
  have hN_conn : N.Connected := (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hconn
  have hN'_conn : N'.Connected := (G'.resistorNetwork_connected_iff_of_pos one_pos).mpr hconn'
  have : Nonempty V := hconn.nonempty
  let S : Matrix V V ℝ := N.shiftedLaplacian 1
  let S' : Matrix V V ℝ := N'.shiftedLaplacian 1
  have hS_pd : S.PosDef := (N.posDef_shiftedLaplacian_iff one_pos).mpr hN_conn
  have hS'_pd : S'.PosDef := (N'.posDef_shiftedLaplacian_iff one_pos).mpr hN'_conn
  have hS_inv : S⁻¹ =
      N.laplacianMatrix.hermitianPseudoInverse +
        ((1 : ℝ) * (Fintype.card V : ℝ) ^ 2)⁻¹ • allOnesMatrix V :=
    N.shiftedLaplacian_inv_eq_hermitianPseudoInverse_add hN_conn one_ne_zero
  have hS'_inv : S'⁻¹ =
      N'.laplacianMatrix.hermitianPseudoInverse +
        ((1 : ℝ) * (Fintype.card V : ℝ) ^ 2)⁻¹ • allOnesMatrix V :=
    N'.shiftedLaplacian_inv_eq_hermitianPseudoInverse_add hN'_conn one_ne_zero
  let u : V → ℝ := unitDemand a b
  let w : V → ℝ := N.laplacianMatrix.hermitianPseudoInverse *ᵥ u
  let R : ℝ := G.effectiveResistance 1 a b
  have hR_lt1 : R < 1 := (effectiveResistance_lt_one_of_adj_of_not_isBridge hab hnb).2
  have h1mR : 1 - R ≠ 0 := by linarith
  let α : ℝ := (1 - R)⁻¹
  have hR_eq : u ⬝ᵥ w = R := by
    have hreach : N.supportGraph.Reachable a b := by
      rw [resistorNetwork_supportGraph_of_pos G one_pos]
      exact hab.reachable
    change N.mpEffectiveResistance a b = G.effectiveResistance 1 a b
    rw [N.mpEffectiveResistance_eq_effectiveResistance hreach, SimpleGraph.effectiveResistance_def]
  have hSw : S *ᵥ w = u := by
    dsimp only [S, w, u]
    rw [ResistorNetwork.shiftedLaplacian_def, Matrix.add_mulVec, Matrix.smul_mulVec, one_smul]
    have hLw : N.laplacianMatrix *ᵥ (N.laplacianMatrix.hermitianPseudoInverse *ᵥ unitDemand a b) =
        unitDemand a b := by
      have hpot := N.isUnitPotential_hermitianPseudoInverse_mulVec
        (by rw [resistorNetwork_supportGraph_of_pos G one_pos]; exact hab.reachable :
          N.supportGraph.Reachable a b)
      rw [N.laplacianMatrix_mulVec_eq_netCurrent]
      exact funext hpot
    have hJw : allOnesMatrix V *ᵥ (N.laplacianMatrix.hermitianPseudoInverse *ᵥ unitDemand a b) =
        0 := by
      rw [Matrix.mulVec_mulVec, N.allOnes_mul_hermitianPseudoInverse_laplacianMatrix,
        Matrix.zero_mulVec]
    rw [hLw, hJw, add_zero]
  have hSinv_u : S⁻¹ *ᵥ u = w :=
    N.shiftedLaplacian_inv_mulVec_of_sum_eq_zero hN_conn one_ne_zero (sum_unitDemand a b)
  have hS'_eq : S' = S - Matrix.vecMulVec u u := by
    dsimp only [S', S, N', N, G', u]
    rw [ResistorNetwork.shiftedLaplacian_def, ResistorNetwork.shiftedLaplacian_def,
      laplacianMatrix_deleteEdges_eq_sub_rankOnePair hab, rankOnePair_eq_vecMulVec_unitDemand]
    abel
  have hSinv_symm : S⁻¹ᵀ = S⁻¹ := by
    have hSherm : S⁻¹.IsHermitian := hS_pd.inv.isHermitian
    simpa [Matrix.conjTranspose_apply] using hSherm.eq
  have hu_Sinv : u ᵥ* S⁻¹ = w := by
    rw [← Matrix.mulVec_transpose, hSinv_symm]
    exact hSinv_u
  have hS_unit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_pd.isUnit
  have hSM : S' * (S⁻¹ + α • Matrix.vecMulVec w w) = 1 := by
    rw [hS'_eq, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_nonsing_inv S hS_unit,
      Matrix.mul_smul, Matrix.mul_vecMulVec, hSw,
      Matrix.vecMulVec_mul, hu_Sinv,
      Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, hR_eq, Matrix.vecMulVec_smul, smul_smul]
    have hcoeff : α - 1 - α * R = 0 := by
      dsimp only [α]
      field_simp [h1mR]
      ring
    have hcomb : α • Matrix.vecMulVec u w -
        (Matrix.vecMulVec u w + (α * R) • Matrix.vecMulVec u w) =
        (α - 1 - α * R) • Matrix.vecMulVec u w := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [add_sub_assoc, hcomb, hcoeff, zero_smul, add_zero]
  have hinv_eq : S'⁻¹ = S⁻¹ + α • Matrix.vecMulVec w w :=
    Matrix.inv_eq_right_inv hSM
  rw [hS'_inv, hS_inv] at hinv_eq
  let Jterm : Matrix V V ℝ := ((1 : ℝ) * (Fintype.card V : ℝ) ^ 2)⁻¹ • allOnesMatrix V
  have hcancel : N'.laplacianMatrix.hermitianPseudoInverse + Jterm =
      (N.laplacianMatrix.hermitianPseudoInverse + α • Matrix.vecMulVec w w) + Jterm := by
    calc N'.laplacianMatrix.hermitianPseudoInverse + Jterm
        = N.laplacianMatrix.hermitianPseudoInverse + Jterm + α • Matrix.vecMulVec w w := hinv_eq
      _ = (N.laplacianMatrix.hermitianPseudoInverse + α • Matrix.vecMulVec w w) + Jterm := by
          abel
  exact add_right_cancel hcancel

end LaplacianRankOneUpdate

/-! ### 2. Hitting-Time Symmetry and Theorem 4 (``) -/

section EdgeDeletionHitting

/-- Deleting an edge `s(a, b)` from a finite simple graph `G` reduces `G.edgeSet.ncard` by `1`. -/
theorem card_edgeSet_deleteEdges_singleton_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) :
    ((G.deleteEdges {s(a, b)}).edgeSet.ncard : ℝ) = (G.edgeSet.ncard : ℝ) - 1 := by
  classical
  let _ := Fintype.ofFinite V
  have hmem : s(a, b) ∈ G.edgeFinset := mem_edgeFinset.mpr hab
  have hfin_del : (G.deleteEdges {s(a, b)}).edgeFinset = G.edgeFinset.erase s(a, b) := by
    ext e
    simp [mem_edgeFinset, edgeSet_deleteEdges, and_comm]
  have hcard1 : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← G.card_edgeSet, Set.fintypeCard_eq_ncard]
  have hcard2 : (G.deleteEdges {s(a, b)}).edgeFinset.card =
      (G.deleteEdges {s(a, b)}).edgeSet.ncard := by
    rw [← (G.deleteEdges {s(a, b)}).card_edgeSet, Set.fintypeCard_eq_ncard]
  have herase := Finset.card_erase_add_one hmem
  rw [hfin_del] at hcard2
  have hnat : (G.deleteEdges {s(a, b)}).edgeSet.ncard + 1 = G.edgeSet.ncard := by omega
  have hreal : ((G.deleteEdges {s(a, b)}).edgeSet.ncard : ℝ) + 1 = (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast hnat
  linarith

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Hitting-time symmetry across a deleted non-bridge edge in a walk-regular graph:**
if `G` is connected and walk-regular and `ab` is a non-bridge edge, then in
`G' = G.deleteEdges {s(a, b)}` we still have `E_a T_b^{G'} = E_b T_a^{G'}`. -/
theorem IsWalkRegular.toReal_meanHittingTime_deleteEdges_comm {G : SimpleGraph V}
    (hconn : G.Connected) (hwr : G.IsWalkRegular) {a b : V}
    (hab : G.Adj a b) (hnb : ¬ G.IsBridge s(a, b)) :
    ((G.deleteEdges {s(a, b)}).randomWalkKernel.meanHittingTime a b).toReal =
      ((G.deleteEdges {s(a, b)}).randomWalkKernel.meanHittingTime b a).toReal := by
  classical
  have : Nonempty V := hconn.nonempty
  have : Nontrivial V := ⟨⟨a, b, hab.ne⟩⟩
  obtain ⟨d, hreg⟩ := hwr.exists_isRegularOfDegree
  let G' := G.deleteEdges {s(a, b)}
  have hconn' : G'.Connected := hconn.preconnected.connected_deleteEdges_of_not_isBridge hnb
  let L := (G.resistorNetwork 1).laplacianMatrix
  let L' := (G'.resistorNetwork 1).laplacianMatrix
  let P := L.hermitianPseudoInverse
  let P' := L'.hermitianPseudoInverse
  let u := unitDemand a b
  let w := P *ᵥ u
  let α := (1 - G.effectiveResistance 1 a b)⁻¹
  have hP'_eq : P' = P + α • Matrix.vecMulVec w w :=
    laplacianMatrix_deleteEdges_hermitianPseudoInverse_eq hconn hab hnb
  have hP_symm : P b a = P a b := by
    have hh := Matrix.isHermitian_hermitianPseudoInverse L
    exact Eq.symm (by
      simpa [Matrix.conjTranspose_apply] using congrArg (fun M : Matrix V V ℝ ↦ M b a) hh.eq)
  have hP_diag : P a a = P b b :=
    IsWalkRegular.laplacianMatrix_hermitianPseudoInverse_diag_eq hwr a b
  have hw_apply : ∀ x : V, w x = P x a - P x b := fun x ↦ by
    dsimp only [w, u]
    rw [unitDemand_eq_single_sub_single, Matrix.mulVec_sub]
    simp
  have hw_sum : w a + w b = 0 := by
    rw [hw_apply a, hw_apply b, hP_diag, hP_symm]
    ring
  have hP'_diag : P' b b - P' a a = 0 := by
    rw [hP'_eq, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, hP_diag]
    linear_combination α * (w b - w a) * hw_sum
  let d' : V → ℝ := fun x ↦ ((G'.neighborSet x).ncard : ℝ)
  have hd'_eq : d' = (fun _ : V ↦ (d : ℝ)) - (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ)) := by
    ext x
    dsimp only [d']
    rw [G'.ncard_neighborSet, ← G'.card_neighborFinset_eq_degree, Pi.sub_apply, Pi.add_apply,
      Pi.single_apply, Pi.single_apply]
    have hfin : G'.neighborFinset x =
        if x = a then (G.neighborFinset a).erase b
        else if x = b then (G.neighborFinset b).erase a
        else G.neighborFinset x := by
      ext y
      by_cases hxa : x = a
      · subst hxa
        simp only [↓reduceIte, mem_neighborFinset, Finset.mem_erase, G', deleteEdges_adj,
          Set.mem_singleton_iff, Sym2.eq_iff, hab.ne, false_and, or_false]
        tauto
      · by_cases hxb : x = b
        · subst hxb
          simp only [hxa, ↓reduceIte, mem_neighborFinset, Finset.mem_erase, G', deleteEdges_adj,
            Set.mem_singleton_iff, Sym2.eq_iff, false_and, false_or]
          tauto
        · simp only [hxa, hxb, ↓reduceIte, mem_neighborFinset, G', deleteEdges_adj,
            Set.mem_singleton_iff, Sym2.eq_iff]
          tauto
    rw [hfin]
    by_cases hxa : x = a
    · subst hxa
      have hb_mem : b ∈ G.neighborFinset x := (G.mem_neighborFinset x b).mpr hab
      have hcard := Finset.card_erase_add_one hb_mem
      rw [G.card_neighborFinset_eq_degree, hreg x] at hcard
      have hcast : (((G.neighborFinset x).erase b).card : ℝ) + 1 = (d : ℝ) := by
        exact_mod_cast hcard
      simp [hab.ne]
      linarith
    · by_cases hxb : x = b
      · subst hxb
        have ha_mem : a ∈ G.neighborFinset x := (G.mem_neighborFinset x a).mpr hab.symm
        have hcard := Finset.card_erase_add_one ha_mem
        rw [G.card_neighborFinset_eq_degree, hreg x] at hcard
        have hcast : (((G.neighborFinset x).erase a).card : ℝ) + 1 = (d : ℝ) := by
          exact_mod_cast hcard
        simp [hxa]
        linarith
      · simp [hxa, hxb, G.card_neighborFinset_eq_degree, hreg x]
  have hP'_const : P' *ᵥ (fun _ : V ↦ (d : ℝ)) = 0 := by
    ext x
    have hmulJ := congrArg (fun M : Matrix V V ℝ ↦ M x a)
      (G'.resistorNetwork 1).hermitianPseudoInverse_laplacianMatrix_mul_allOnes
    have hcol : P' *ᵥ (fun _ : V ↦ (d : ℝ)) =
        (d : ℝ) • (P' *ᵥ fun _ : V ↦ (1 : ℝ)) := by
      rw [← Matrix.mulVec_smul]; congr 1; ext; simp
    rw [hcol, Pi.smul_apply, smul_eq_mul]
    have hrow : (P' *ᵥ fun _ : V ↦ (1 : ℝ)) x = (P' * allOnesMatrix V) x a := by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, allOnesMatrix_apply]
    rw [hrow]
    change (d : ℝ) * ((G'.resistorNetwork 1).laplacianMatrix.hermitianPseudoInverse *
      allOnesMatrix V) x a = 0
    rw [hmulJ]
    simp
  have hP'_pair : ∀ x : V,
      (P' *ᵥ (Pi.single a (1 : ℝ) + Pi.single b (1 : ℝ))) x = P x a + P x b := fun x ↦ by
    rw [Matrix.mulVec_add, Pi.add_apply]
    have hcol_a : (P' *ᵥ Pi.single a (1 : ℝ)) x = P' x a := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hcol_b : (P' *ᵥ Pi.single b (1 : ℝ)) x = P' x b := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol_a, hcol_b, hP'_eq, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.vecMulVec_apply,
      Matrix.vecMulVec_apply]
    linear_combination α * w x * hw_sum
  have hd'_diff : (P' *ᵥ d') a - (P' *ᵥ d') b = 0 := by
    rw [hd'_eq, Matrix.mulVec_sub, hP'_const, zero_sub, Pi.neg_apply, Pi.neg_apply,
      hP'_pair a, hP'_pair b, hP_diag, hP_symm]
    ring
  have hsub := toReal_meanHittingTime_sub_symm hconn' a b
  change (G'.randomWalkKernel.meanHittingTime a b).toReal -
      (G'.randomWalkKernel.meanHittingTime b a).toReal =
    2 * ((P' *ᵥ d') a - (P' *ᵥ d') b) + 2 * (G'.edgeSet.ncard : ℝ) * (P' b b - P' a a) at hsub
  rw [hd'_diff, hP'_diag] at hsub
  linarith

/-- **Theorem 4 (``, `main.tex:394--399`):**
If `G` is a connected walk-regular finite simple graph and `G' = G.deleteEdges {s(a, b)}` is
obtained by deleting a non-bridge edge `ab`, then the expected hitting time from `a` to `b`
satisfies
`E_a T_b^{G'} = ((|E| - 1) * R_{ab}) / (1 - R_{ab}) = (E_a T_b - R_{ab}) / (1 - R_{ab})`. -/
theorem IsWalkRegular.toReal_meanHittingTime_deleteEdges_eq {G : SimpleGraph V}
    (hconn : G.Connected) (hwr : G.IsWalkRegular) {a b : V}
    (hab : G.Adj a b) (hnb : ¬ G.IsBridge s(a, b)) :
    ((G.deleteEdges {s(a, b)}).randomWalkKernel.meanHittingTime a b).toReal =
        (((G.edgeSet.ncard : ℝ) - 1) * G.effectiveResistance 1 a b) /
          (1 - G.effectiveResistance 1 a b) ∧
      ((G.deleteEdges {s(a, b)}).randomWalkKernel.meanHittingTime a b).toReal =
        ((G.randomWalkKernel.meanHittingTime a b).toReal - G.effectiveResistance 1 a b) /
          (1 - G.effectiveResistance 1 a b) := by
  let G' := G.deleteEdges {s(a, b)}
  have hconn' : G'.Connected := hconn.preconnected.connected_deleteEdges_of_not_isBridge hnb
  have hcomm := commuteTime_eq_two_mul_card_edges_mul_effectiveResistance hconn' a b
  rw [← IsWalkRegular.toReal_meanHittingTime_deleteEdges_comm hconn hwr hab hnb] at hcomm
  have hhit' : ((G.deleteEdges {s(a, b)}).randomWalkKernel.meanHittingTime a b).toReal =
      ((G.deleteEdges {s(a, b)}).edgeSet.ncard : ℝ) *
        (G.deleteEdges {s(a, b)}).effectiveResistance 1 a b := by
    linarith
  have h1 : ((G.deleteEdges {s(a, b)}).randomWalkKernel.meanHittingTime a b).toReal =
      (((G.edgeSet.ncard : ℝ) - 1) * G.effectiveResistance 1 a b) /
        (1 - G.effectiveResistance 1 a b) := by
    rw [hhit', card_edgeSet_deleteEdges_singleton_of_adj hab,
      effectiveResistance_deleteEdges_eq hab hnb]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, IsWalkRegular.meanHittingTime_eq_card_edges_mul_effectiveResistance hconn hwr a b]
  ring

/-- **Strict hitting-time increase in Theorem 4 (``, `main.tex:395--398`):**
Under the hypotheses of Theorem 4, deleting a non-bridge edge `ab` strictly increases the
expected hitting time: `E_a T_b < E_a T_b^{G'}`. -/
theorem IsWalkRegular.toReal_meanHittingTime_lt_deleteEdges {G : SimpleGraph V}
    (hconn : G.Connected) (hwr : G.IsWalkRegular) {a b : V}
    (hab : G.Adj a b) (hnb : ¬ G.IsBridge s(a, b)) :
    (G.randomWalkKernel.meanHittingTime a b).toReal <
      ((G.deleteEdges {s(a, b)}).randomWalkKernel.meanHittingTime a b).toReal := by
  classical
  have hn3 : 3 ≤ Fintype.card V := three_le_card_of_adj_of_not_isBridge hab hnb
  obtain ⟨d, hreg⟩ := @SimpleGraph.IsWalkRegular.exists_isRegularOfDegree V _ ⟨a⟩ G _ hwr
  have hd2 : 2 ≤ d := by
    by_contra hd_lt
    have hd_le1 : d ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd_le1 with rfl | rfl
    · have ha_pos : 0 < G.degree a := by
        rw [← G.card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨b, (G.mem_neighborFinset a b).mpr hab⟩
      rw [hreg a] at ha_pos
      omega
    · have hnb_sub : G.neighborFinset a ⊆ {b} := by
        have hcard1 : (G.neighborFinset a).card = 1 := by
          rw [G.card_neighborFinset_eq_degree, hreg a]
        have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
        rw [Finset.card_eq_one] at hcard1
        obtain ⟨w, hw⟩ := hcard1
        rw [hw] at hb_mem ⊢
        simp [Finset.mem_singleton.mp hb_mem]
      have hconn' : (G.deleteEdges {s(a, b)}).Connected :=
        hconn.preconnected.connected_deleteEdges_of_not_isBridge hnb
      have hex_c : ∃ c : V, c ≠ a ∧ c ≠ b := by
        by_contra hnot
        push Not at hnot
        have hsub : (Finset.univ : Finset V) ⊆ {a, b} := fun c _ ↦ by
          by_cases hca : c = a
          · simp [hca]
          · simp [hnot c hca]
        have hcard := Finset.card_le_card hsub
        have hle : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
        rw [Finset.card_univ] at hcard
        omega
      obtain ⟨c, hca, _⟩ := hex_c
      obtain ⟨w⟩ := hconn' a c
      cases w with
      | nil => exact hca rfl
      | @cons _ v _ hadj' _ =>
        rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj'
        have hv_mem : v ∈ G.neighborFinset a := (G.mem_neighborFinset a v).mpr hadj'.1
        have hvb : v = b := Finset.mem_singleton.mp (hnb_sub hv_mem)
        subst hvb
        exact hadj'.2 rfl
  have hcard_le : (Fintype.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : V, G.degree v = d := fun v ↦ hreg v
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [← G.card_edgeSet, Set.fintypeCard_eq_ncard]
    rw [hcard] at hsum
    have hnat : Fintype.card V ≤ G.edgeSet.ncard := by nlinarith
    exact_mod_cast hnat
  obtain ⟨hR_pos, hR_lt1⟩ := effectiveResistance_lt_one_of_adj_of_not_isBridge hab hnb
  have hR_lo : (2 : ℝ) / (Fintype.card V : ℝ) ≤ G.effectiveResistance 1 a b :=
    two_div_card_le_effectiveResistance hab
  have hn_pos : (0 : ℝ) < Fintype.card V := by
    have : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn3
    linarith
  have hhit_gt1 : 1 < (G.randomWalkKernel.meanHittingTime a b).toReal := by
    rw [IsWalkRegular.meanHittingTime_eq_card_edges_mul_effectiveResistance hconn hwr a b]
    have hprod1 : (Fintype.card V : ℝ) * ((2 : ℝ) / (Fintype.card V : ℝ)) = 2 := by
      field_simp [hn_pos.ne']
    have hprod2 : (Fintype.card V : ℝ) * ((2 : ℝ) / (Fintype.card V : ℝ)) ≤
        (G.edgeSet.ncard : ℝ) * G.effectiveResistance 1 a b :=
      mul_le_mul hcard_le hR_lo (by positivity) (by positivity)
    linarith
  rw [(IsWalkRegular.toReal_meanHittingTime_deleteEdges_eq hconn hwr hab hnb).2]
  have h1mR : 0 < 1 - G.effectiveResistance 1 a b := by linarith
  rw [lt_div_iff₀ h1mR]
  nlinarith

end EdgeDeletionHitting

/-! ### 3. Section 3 Worked Graph Families (`main.tex:403--408`) -/

section SymmetricExamples

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **Palacios–Renom (`\cite{palrenom}`, `main.tex:403`):**
For any connected regular edge-transitive finite simple graph `G` and any edge `ab` of `G`,
`E_a T_b = |V| - 1` and `R_{ab} = (|V| - 1) / |E|`. -/
theorem toReal_meanHittingTime_of_isRegularOfDegree_of_isEdgeTransitive {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (het : G.IsEdgeTransitive) {a b : V} (hab : G.Adj a b) :
    (G.randomWalkKernel.meanHittingTime a b).toReal = (Fintype.card V : ℝ) - 1 ∧
      G.effectiveResistance 1 a b = ((Fintype.card V : ℝ) - 1) / (G.edgeSet.ncard : ℝ) := by
  classical
  have hwr := isWalkRegular_of_isRegularOfDegree_of_isEdgeTransitive hreg het
  have hR : G.effectiveResistance 1 a b = ((Fintype.card V : ℝ) - 1) / (G.edgeSet.ncard : ℝ) := by
    simpa only [mul_one] using het.effectiveResistance_eq hconn one_pos hab
  have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← G.card_edgeSet, Set.fintypeCard_eq_ncard]
  have hE_ne : (G.edgeSet.ncard : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (hcard ▸ Finset.card_pos.mpr ⟨s(a, b), mem_edgeFinset.mpr hab⟩)).ne'
  refine ⟨?_, hR⟩
  rw [IsWalkRegular.meanHittingTime_eq_card_edges_mul_effectiveResistance hconn hwr a b, hR]
  field_simp [hE_ne]

/-- **Regular edge-transitive edge deletion (`main.tex:403--404`):**
If `G` is connected, regular, and edge-transitive and `ab` is a non-bridge edge, then in
`G' = G.deleteEdges {s(a, b)}`,
`E_a T_b^{G'} = ((|E| - 1)(|V| - 1)) / (|E| - |V| + 1)`. -/
theorem toReal_meanHittingTime_deleteEdges_of_isRegularOfDegree_of_isEdgeTransitive
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (het : G.IsEdgeTransitive) {a b : V}
    (hab : G.Adj a b) (hnb : ¬ G.IsBridge s(a, b)) :
    ((G.deleteEdges {s(a, b)}).randomWalkKernel.meanHittingTime a b).toReal =
      (((G.edgeSet.ncard : ℝ) - 1) * ((Fintype.card V : ℝ) - 1)) /
        ((G.edgeSet.ncard : ℝ) - (Fintype.card V : ℝ) + 1) := by
  classical
  have hwr := isWalkRegular_of_isRegularOfDegree_of_isEdgeTransitive hreg het
  have hR := (toReal_meanHittingTime_of_isRegularOfDegree_of_isEdgeTransitive hconn hreg het hab).2
  have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← G.card_edgeSet, Set.fintypeCard_eq_ncard]
  have hE_ne : (G.edgeSet.ncard : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (hcard ▸ Finset.card_pos.mpr ⟨s(a, b), mem_edgeFinset.mpr hab⟩)).ne'
  have hR_lt1 : G.effectiveResistance 1 a b < 1 :=
    (effectiveResistance_lt_one_of_adj_of_not_isBridge hab hnb).2
  have h1mR : 1 - G.effectiveResistance 1 a b ≠ 0 := by linarith
  have hdenom : (G.edgeSet.ncard : ℝ) - (Fintype.card V : ℝ) + 1 ≠ 0 := by
    intro h0
    rw [hR] at h1mR
    field_simp [hE_ne] at h1mR
    rw [show (G.edgeSet.ncard : ℝ) - ((Fintype.card V : ℝ) - 1) =
        (G.edgeSet.ncard : ℝ) - (Fintype.card V : ℝ) + 1 by ring, h0, zero_div] at h1mR
    exact h1mR rfl
  rw [(IsWalkRegular.toReal_meanHittingTime_deleteEdges_eq hconn hwr hab hnb).1, hR]
  have hsub1 : (G.edgeSet.ncard : ℝ) - ((Fintype.card V : ℝ) - 1) =
      (G.edgeSet.ncard : ℝ) - (Fintype.card V : ℝ) + 1 := by ring
  field_simp [hE_ne]
  rw [hsub1]
  field_simp [hdenom]

/-- **`n`-cycle `C_n` (`main.tex:407`, `3 ≤ n`):**
For any edge `ab` of `cycleGraph n`, `E_a T_b^{C_n} = n - 1` and `E_a T_b^{C_n'} = (n - 1)^2`. -/
theorem toReal_meanHittingTime_cycleGraph {n : ℕ} (hn : 3 ≤ n) {a b : Fin n}
    (hab : (cycleGraph n).Adj a b) :
    ((cycleGraph n).randomWalkKernel.meanHittingTime a b).toReal = (n : ℝ) - 1 ∧
      (((cycleGraph n).deleteEdges {s(a, b)}).randomWalkKernel.meanHittingTime a b).toReal =
        ((n : ℝ) - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hconn : (cycleGraph (m + 3)).Connected := connected_cycleGraph_add_one
  have hreg : (cycleGraph (m + 3)).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have het := isEdgeTransitive_cycleGraph (m + 3)
  have hnb := not_isBridge_cycleGraph_of_adj (by omega : 3 ≤ m + 3) hab
  have h1 := (toReal_meanHittingTime_of_isRegularOfDegree_of_isEdgeTransitive hconn hreg het hab).1
  have h2 := toReal_meanHittingTime_deleteEdges_of_isRegularOfDegree_of_isEdgeTransitive
    hconn hreg het hab hnb
  rw [Fintype.card_fin] at h1 h2
  rw [card_edgeSet_cycleGraph (by omega : 3 ≤ m + 3)] at h2
  refine ⟨h1, ?_⟩
  rw [h2]
  have hden : ((m + 3 : ℕ) : ℝ) - ((m + 3 : ℕ) : ℝ) + 1 = 1 := by ring
  rw [hden, div_one]
  ring

/-- **Complete graph `K_n` (`main.tex:407`, `3 ≤ n`):**
For any distinct vertices `a ≠ b` in `⊤ : SimpleGraph (Fin n)`,
`E_a T_b^{K_n} = n - 1` and `E_a T_b^{K_n'} = (n(n - 1) - 2) / (n - 2)`. -/
theorem toReal_meanHittingTime_top {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    ((⊤ : SimpleGraph (Fin n)).randomWalkKernel.meanHittingTime a b).toReal = (n : ℝ) - 1 ∧
      (((⊤ : SimpleGraph (Fin n)).deleteEdges {s(a, b)}).randomWalkKernel.meanHittingTime a
        b).toReal = ((n : ℝ) * ((n : ℝ) - 1) - 2) / ((n : ℝ) - 2) := by
  classical
  have : Nonempty (Fin n) := ⟨a⟩
  have hconn : (⊤ : SimpleGraph (Fin n)).Connected :=
    SimpleGraph.Connected.mk fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable huv
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := fun v ↦ by
    simp
  have het : (⊤ : SimpleGraph (Fin n)).IsEdgeTransitive := fun u₁ v₁ u₂ v₂ h₁ h₂ ↦ by
    have hne1 : u₁ ≠ v₁ := h₁
    have hne2 : u₂ ≠ v₂ := h₂
    let σ₁ : Equiv.Perm (Fin n) := Equiv.swap u₁ u₂
    let σ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ v₁) v₂ * σ₁
    have hσu : σ u₁ = u₂ := by
      change Equiv.swap (σ₁ v₁) v₂ (σ₁ u₁) = u₂
      have h1 : σ₁ u₁ = u₂ := Equiv.swap_apply_left u₁ u₂
      rw [h1, Equiv.swap_apply_of_ne_of_ne (by rw [← h1]; exact σ₁.injective.ne hne1) hne2]
    refine ⟨{ toEquiv := σ, map_rel_iff' := fun {_ _} ↦ σ.injective.ne_iff }, ?_⟩
    change s(σ u₁, σ v₁) = s(u₂, v₂)
    rw [hσu, show σ v₁ = v₂ from Equiv.swap_apply_left _ _]
  have hnb := not_isBridge_top_of_ne hn hab
  have h1 := (toReal_meanHittingTime_of_isRegularOfDegree_of_isEdgeTransitive hconn hreg het hab).1
  have h2 := toReal_meanHittingTime_deleteEdges_of_isRegularOfDegree_of_isEdgeTransitive
    hconn hreg het hab hnb
  have hcardE : ((⊤ : SimpleGraph (Fin n)).edgeSet.ncard : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hsum := (⊤ : SimpleGraph (Fin n)).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun _ ↦ by simp
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hcard : (⊤ : SimpleGraph (Fin n)).edgeFinset.card =
        (⊤ : SimpleGraph (Fin n)).edgeSet.ncard := by
      rw [← (⊤ : SimpleGraph (Fin n)).card_edgeSet, Set.fintypeCard_eq_ncard]
    rw [hcard] at hsum
    have hreal : (n : ℝ) * ((n - 1 : ℕ) : ℝ) =
        2 * ((⊤ : SimpleGraph (Fin n)).edgeSet.ncard : ℝ) := by exact_mod_cast hsum
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hreal
    linarith
  rw [Fintype.card_fin] at h1 h2
  rw [hcardE] at h2
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hfac : (n : ℝ) * ((n : ℝ) - 1) / 2 - (n : ℝ) + 1 =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by ring
  refine ⟨h1, ?_⟩
  rw [h2, hfac]
  field_simp [hn1, hn2]

/-! #### 3-Dimensional Hypercube `Q_3` -/

private def hypercubeBitFlip {n : ℕ} (x : Fin n → Bool) :
    (hypercubeGraph n) ≃g (hypercubeGraph n) where
  toFun y := fun i ↦ Bool.xor (x i) (y i)
  invFun y := fun i ↦ Bool.xor (x i) (y i)
  left_inv y := funext fun i ↦ by dsimp only; cases x i <;> cases y i <;> rfl
  right_inv y := funext fun i ↦ by dsimp only; cases x i <;> cases y i <;> rfl
  map_rel_iff' {y z} := by
    simp only [hypercubeGraph_adj]
    refine ⟨fun ⟨i, hne, heq⟩ ↦ ⟨i, fun hyz ↦ hne (by simp [hyz]), fun j hj ↦ ?_⟩,
      fun ⟨i, hne, heq⟩ ↦ ⟨i, ?_, fun j hj ↦ by simp [heq j hj]⟩⟩
    · have := heq j hj
      cases hx : x j <;> cases hy : y j <;> cases hz : z j <;> simp_all
    · cases hx : x i <;> cases hy : y i <;> cases hz : z i <;> simp_all

private def hypercubeCoordPerm {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (hypercubeGraph n) ≃g (hypercubeGraph n) where
  toFun y := y ∘ τ.symm
  invFun y := y ∘ τ
  left_inv y := funext fun i ↦ by simp
  right_inv y := funext fun i ↦ by simp
  map_rel_iff' {y z} := by
    simp only [hypercubeGraph_adj]
    refine ⟨fun ⟨i, hne, heq⟩ ↦ ⟨τ.symm i, hne, fun j hj ↦ ?_⟩,
      fun ⟨i, hne, heq⟩ ↦ ⟨τ i, by simpa using hne, fun j hj ↦ ?_⟩⟩
    · simpa using heq (τ j) fun h ↦ hj (by simp [← h])
    · simpa using heq (τ.symm j) fun h ↦ hj (by simp [← h])

/-- Every `n`-dimensional hypercube graph `hypercubeGraph n` is edge-transitive. -/
theorem isEdgeTransitive_hypercubeGraph (n : ℕ) : (hypercubeGraph n).IsEdgeTransitive := by
  match n with
  | 0 =>
    intro u₁ v₁ _ _ h₁ _
    rw [Subsingleton.elim u₁ v₁] at h₁
    exact False.elim ((hypercubeGraph 0).loopless.irrefl v₁ h₁)
  | m + 1 =>
    let e₀ : Fin (m + 1) → Bool := fun _ ↦ false
    let e₁ : Fin (m + 1) → Bool := Function.update e₀ 0 true
    have hshift : ∀ a b : Fin (m + 1) → Bool, (hypercubeGraph (m + 1)).Adj a b →
        ∃ σ : hypercubeGraph (m + 1) ≃g hypercubeGraph (m + 1),
          s(σ a, σ b) = s(e₀, e₁) := by
      intro a b hab
      obtain ⟨i, hb⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hab
      let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i 0
      let σ : hypercubeGraph (m + 1) ≃g hypercubeGraph (m + 1) :=
        (hypercubeBitFlip a).trans (hypercubeCoordPerm τ)
      refine ⟨σ, ?_⟩
      have hσa : σ a = e₀ := by
        ext j
        change Bool.xor (a (τ.symm j)) (a (τ.symm j)) = e₀ j
        dsimp only [e₀]
        cases a (τ.symm j) <;> rfl
      have hσb : σ b = e₁ := by
        ext j
        change Bool.xor (a (τ.symm j)) (b (τ.symm j)) = e₁ j
        by_cases hj0 : j = 0
        · subst hj0
          have hτ0 : τ.symm 0 = i := Equiv.swap_apply_right i 0
          rw [hτ0, hb, Function.update_self]
          simp only [e₁, Function.update_self]
          cases a i <;> rfl
        · have hτj : τ.symm j ≠ i := by
            intro hEq
            have hτ' : τ (τ.symm j) = τ i := congrArg τ hEq
            rw [Equiv.apply_symm_apply] at hτ'
            dsimp only [τ] at hτ'
            rw [Equiv.swap_apply_left] at hτ'
            exact hj0 hτ'
          rw [hb, Function.update_of_ne hτj]
          simp only [e₁, Function.update_of_ne hj0, e₀]
          cases a (τ.symm j) <;> rfl
      rw [hσa, hσb]
    intro u₁ v₁ u₂ v₂ h₁ h₂
    obtain ⟨σ₁, hσ₁⟩ := hshift u₁ v₁ h₁
    obtain ⟨σ₂, hσ₂⟩ := hshift u₂ v₂ h₂
    refine ⟨σ₁.trans σ₂.symm, ?_⟩
    have heq : s(σ₁ u₁, σ₁ v₁) = s(σ₂ u₂, σ₂ v₂) := hσ₁.trans hσ₂.symm
    have hmap : Sym2.map σ₂.symm s(σ₁ u₁, σ₁ v₁) = Sym2.map σ₂.symm s(σ₂ u₂, σ₂ v₂) :=
      congrArg (Sym2.map σ₂.symm) heq
    simpa [Sym2.map_mk] using hmap

/-- For `2 ≤ n`, every edge of `hypercubeGraph n` is a non-bridge. -/
theorem not_isBridge_hypercubeGraph_of_adj {n : ℕ} (hn : 2 ≤ n) {a b : Fin n → Bool}
    (hab : (hypercubeGraph n).Adj a b) : ¬ (hypercubeGraph n).IsBridge s(a, b) := by
  obtain ⟨i, hb⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hab
  have hex_j : ∃ j : Fin n, j ≠ i := by
    by_contra hnot
    push Not at hnot
    have hle : Fintype.card (Fin n) ≤ 1 := Fintype.card_le_one_iff.mpr fun x y ↦
      (hnot x).trans (hnot y).symm
    rw [Fintype.card_fin] at hle
    omega
  obtain ⟨j, hji⟩ := hex_j
  let u := Function.update a j (!a j)
  let v := Function.update u i (!u i)
  let w := Function.update v j (!v j)
  have hb_j : b j = a j := by
    rw [hb, Function.update_of_ne hji]
  have hu_j : u j = !a j := by
    simp [u]
  have hv_j : v j = !a j := by
    simp [v, u, Function.update_of_ne hji]
  have hne_aj : ((!a j) = a j) → False := by
    cases a j <;> decide
  have hau : ((hypercubeGraph n).deleteEdges {s(a, b)}).Adj a u := by
    refine deleteEdges_adj.mpr
      ⟨hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩, fun hmem ↦ ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩
    · have := congrFun h j
      rw [hu_j, hb_j] at this
      exact hne_aj this
    · have := congrFun h j
      rw [hu_j] at this
      exact hne_aj this
  have huv : ((hypercubeGraph n).deleteEdges {s(a, b)}).Adj u v := by
    refine deleteEdges_adj.mpr
      ⟨hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩, fun hmem ↦ ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h, _⟩ | ⟨h, _⟩
    · have := congrFun h j
      rw [hu_j] at this
      exact hne_aj this
    · have := congrFun h j
      rw [hu_j, hb_j] at this
      exact hne_aj this
  have hvw : ((hypercubeGraph n).deleteEdges {s(a, b)}).Adj v w := by
    refine deleteEdges_adj.mpr
      ⟨hypercubeGraph_adj_iff_exists_update_not.mpr ⟨j, rfl⟩, fun hmem ↦ ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h, _⟩ | ⟨h, _⟩
    · have := congrFun h j
      rw [hv_j] at this
      exact hne_aj this
    · have := congrFun h j
      rw [hv_j, hb_j] at this
      exact hne_aj this
  have hwb_eq : w = b := by
    ext k
    dsimp only [w, v, u]
    rw [hb]
    by_cases hki : k = i
    · subst hki
      simp [Function.update_of_ne hji.symm]
    · by_cases hkj : k = j
      · subst hkj
        simp [Function.update_of_ne hki]
      · simp [Function.update_of_ne hki, Function.update_of_ne hkj]
  rw [isBridge_iff, not_not]
  exact hwb_eq ▸ (Walk.cons hau (Walk.cons huv (Walk.cons hvw Walk.nil))).reachable

/-- **3-dimensional hypercube `Q_3` (`main.tex:407`):**
For any edge `ab` of `hypercubeGraph 3`, `E_a T_b^{Q_3} = 7` and
`E_a T_b^{Q_3'} = 77 / 5` (`= 15.4`). -/
theorem toReal_meanHittingTime_hypercubeGraph_three {a b : Fin 3 → Bool}
    (hab : (hypercubeGraph 3).Adj a b) :
    ((hypercubeGraph 3).randomWalkKernel.meanHittingTime a b).toReal = 7 ∧
      (((hypercubeGraph 3).deleteEdges {s(a, b)}).randomWalkKernel.meanHittingTime a b).toReal =
        77 / 5 := by
  have hconn := connected_hypercubeGraph 3
  have hreg := isRegularOfDegree_hypercubeGraph 3
  have het := isEdgeTransitive_hypercubeGraph 3
  have hnb := not_isBridge_hypercubeGraph_of_adj (by decide : 2 ≤ 3) hab
  have h1 := (toReal_meanHittingTime_of_isRegularOfDegree_of_isEdgeTransitive hconn hreg het hab).1
  have h2 := toReal_meanHittingTime_deleteEdges_of_isRegularOfDegree_of_isEdgeTransitive
    hconn hreg het hab hnb
  have hcardV : Fintype.card (Fin 3 → Bool) = 8 := by decide
  have hcardE : (hypercubeGraph 3).edgeSet.ncard = 12 := by
    have hc := card_edgeFinset_hypercubeGraph 3
    rw [← (hypercubeGraph 3).card_edgeSet, Set.fintypeCard_eq_ncard] at hc
    omega
  rw [hcardV] at h1 h2
  rw [hcardE] at h2
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-! #### Unitary Cayley Graph `Cay(ℤ_n, U_n)` -/

/-- For `2 ≤ n`, `unitaryCayleyGraph n` is `n.totient`-regular. -/
theorem isRegularOfDegree_unitaryCayleyGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (unitaryCayleyGraph n).IsRegularOfDegree n.totient := by
  classical
  intro x
  rw [← (unitaryCayleyGraph n).card_neighborFinset_eq_degree]
  let e : (ZMod n)ˣ ≃ (unitaryCayleyGraph n).neighborFinset x :=
    { toFun := fun u ↦ ⟨x - (u : ZMod n), by
        rw [mem_neighborFinset, unitaryCayleyGraph_adj_of_ne_one (by omega)]
        simp⟩
      invFun := fun y ↦
        ((unitaryCayleyGraph_adj_of_ne_one (by omega)).mp
          ((mem_neighborFinset _ _ _).mp y.2)).unit
      left_inv := fun u ↦ by
        ext
        simp
      right_inv := fun y ↦ by
        ext
        simp }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, ZMod.card_units_eq_totient]

/-- For every `n : ℕ`, `unitaryCayleyGraph n` is edge-transitive. -/
theorem isEdgeTransitive_unitaryCayleyGraph (n : ℕ) :
    (unitaryCayleyGraph n).IsEdgeTransitive := by
  rcases eq_or_ne n 1 with rfl | hn1
  · intro u₁ _ _ _ h₁ _
    rw [unitaryCayleyGraph_one] at h₁
    exact h₁.elim
  · have hshift : ∀ a b : ZMod n, (unitaryCayleyGraph n).Adj a b →
        ∃ σ : unitaryCayleyGraph n ≃g unitaryCayleyGraph n,
          s(σ a, σ b) = s((0 : ZMod n), (1 : ZMod n)) := by
      intro a b hab
      obtain ⟨u, hu⟩ := (unitaryCayleyGraph_adj_of_ne_one hn1).mp hab
      let w : (ZMod n)ˣ := -u⁻¹
      refine ⟨{
        toFun := fun x ↦ (w : ZMod n) * (x - a)
        invFun := fun y ↦ ((w⁻¹ : (ZMod n)ˣ) : ZMod n) * y + a
        left_inv := fun x ↦ by
          dsimp only
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
            sub_add_cancel]
        right_inv := fun y ↦ by
          dsimp only
          rw [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            one_mul]
        map_rel_iff' := fun {x y} ↦ by
          rw [unitaryCayleyGraph_adj_of_ne_one hn1, unitaryCayleyGraph_adj_of_ne_one hn1]
          change IsUnit ((w : ZMod n) * (x - a) - (w : ZMod n) * (y - a)) ↔ IsUnit (x - y)
          have hdiff : (w : ZMod n) * (x - a) - (w : ZMod n) * (y - a) =
              (w : ZMod n) * (x - y) := by ring
          rw [hdiff]
          exact ⟨fun hprod ↦ by
            have := w⁻¹.isUnit.mul hprod
            rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at this,
            fun hxy ↦ w.isUnit.mul hxy⟩ }, ?_⟩
      change s((w : ZMod n) * (a - a), (w : ZMod n) * (b - a)) = s(0, 1)
      have ha0 : (w : ZMod n) * (a - a) = 0 := by ring
      have hb1 : (w : ZMod n) * (b - a) = 1 := by
        have hba : b - a = -(u : ZMod n) := by
          have : -(a - b) = b - a := by ring
          rw [← this, hu]
        rw [hba, mul_neg]
        dsimp only [w]
        rw [Units.val_neg, neg_mul, neg_neg, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [ha0, hb1]
    intro u₁ v₁ u₂ v₂ h₁ h₂
    obtain ⟨σ₁, hσ₁⟩ := hshift u₁ v₁ h₁
    obtain ⟨σ₂, hσ₂⟩ := hshift u₂ v₂ h₂
    refine ⟨σ₁.trans σ₂.symm, ?_⟩
    have heq : s(σ₁ u₁, σ₁ v₁) = s(σ₂ u₂, σ₂ v₂) := hσ₁.trans hσ₂.symm
    have hmap : Sym2.map σ₂.symm s(σ₁ u₁, σ₁ v₁) = Sym2.map σ₂.symm s(σ₂ u₂, σ₂ v₂) :=
      congrArg (Sym2.map σ₂.symm) heq
    simpa [Sym2.map_mk] using hmap

/-- For `2 ≤ n`, `unitaryCayleyGraph n` is connected. -/
theorem connected_unitaryCayleyGraph {n : ℕ} (hn : 2 ≤ n) :
    (unitaryCayleyGraph n).Connected := by
  have : NeZero n := ⟨by omega⟩
  have hwalk : ∀ k : ℕ, (unitaryCayleyGraph n).Walk 0 (k : ZMod n) := by
    intro k
    induction k with
    | zero => simpa using (Walk.nil : (unitaryCayleyGraph n).Walk 0 0)
    | succ k ih =>
      have hadj : (unitaryCayleyGraph n).Adj (k : ZMod n) ((k + 1 : ℕ) : ZMod n) := by
        rw [unitaryCayleyGraph_adj_of_ne_one (by omega)]
        push_cast
        have hsub : (k : ZMod n) - ((k : ZMod n) + 1) = -1 := by ring
        rw [hsub]
        exact isUnit_one.neg
      exact ih.concat hadj
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have hx : (unitaryCayleyGraph n).Reachable 0 x := by
    rw [← ZMod.natCast_zmod_val x]
    exact (hwalk x.val).reachable
  have hy : (unitaryCayleyGraph n).Reachable 0 y := by
    rw [← ZMod.natCast_zmod_val y]
    exact (hwalk y.val).reachable
  exact hx.symm.trans hy

/-- For `3 ≤ n`, every edge of `unitaryCayleyGraph n` is a non-bridge. -/
theorem not_isBridge_unitaryCayleyGraph_of_adj {n : ℕ} (hn : 3 ≤ n) {a b : ZMod n}
    (hab : (unitaryCayleyGraph n).Adj a b) : ¬ (unitaryCayleyGraph n).IsBridge s(a, b) := by
  have : NeZero n := ⟨by omega⟩
  let G := unitaryCayleyGraph n
  let G01 := G.deleteEdges {s((0 : ZMod n), (1 : ZMod n))}
  have hwalk_k : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → G01.Walk (0 : ZMod n) (-(k : ZMod n)) := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hadj : G.Adj (0 : ZMod n) (-((1 : ℕ) : ZMod n)) := by
          rw [unitaryCayleyGraph_adj_of_ne_one (by omega)]
          simp
        have hne : s((0 : ZMod n), -((1 : ℕ) : ZMod n)) ≠ s((0 : ZMod n), (1 : ZMod n)) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, h1⟩ | ⟨h0, _⟩
          · push_cast at h1
            have h20 : (2 : ZMod n) = 0 := by linear_combination -h1
            have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h20
            have hle := Nat.le_of_dvd (by decide) hdvd
            omega
          · have h10 : ((1 : ℕ) : ZMod n) = 0 := by simpa using h0.symm
            have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp h10
            have hle := Nat.le_of_dvd (by decide) hdvd
            omega
        exact Walk.cons (deleteEdges_adj.mpr ⟨hadj, hne⟩) Walk.nil
      · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hkn' : k ≤ n - 1 := by omega
        have hadj : G.Adj (-(k : ZMod n)) (-((k + 1 : ℕ) : ZMod n)) := by
          rw [unitaryCayleyGraph_adj_of_ne_one (by omega)]
          push_cast
          have hsub : -(k : ZMod n) - (-((k : ZMod n) + 1)) = 1 := by ring
          rw [hsub]
          exact isUnit_one
        have hne : s(-(k : ZMod n), -((k + 1 : ℕ) : ZMod n)) ≠
            s((0 : ZMod n), (1 : ZMod n)) := by
          intro hEq
          rcases Sym2.eq_iff.mp hEq with ⟨hk_eq, _⟩ | ⟨_, hk_eq⟩
          · have hk_val : ((k : ℕ) : ZMod n) = 0 := by linear_combination -hk_eq
            have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp hk_val
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega
          · have hk_val : ((k + 1 : ℕ) : ZMod n) = 0 := by linear_combination -hk_eq
            have hdvd : n ∣ k + 1 := (ZMod.natCast_eq_zero_iff (k + 1) n).mp hk_val
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega
        exact (ih hk1' hkn').concat (deleteEdges_adj.mpr ⟨hadj, hne⟩)
  have h1_eq : -(((n - 1 : ℕ) : ZMod n)) = (1 : ZMod n) := by
    have hnat : ((n - 1 + 1 : ℕ) : ZMod n) = 0 := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact ZMod.natCast_self n
    push_cast at hnat
    linear_combination -hnat
  have w01 : G01.Walk (0 : ZMod n) (1 : ZMod n) :=
    h1_eq ▸ hwalk_k (n - 1) (by omega) le_rfl
  have h01 : G.Adj (0 : ZMod n) (1 : ZMod n) :=
    unitaryCayleyGraph_adj_zero_one_of_ne_one (by omega)
  obtain ⟨σ, hσ⟩ := isEdgeTransitive_unitaryCayleyGraph n h01 hab
  let f : G01 →g G.deleteEdges {s(a, b)} :=
    { toFun := σ
      map_rel' := fun {x y} hxy ↦ by
        rw [deleteEdges_adj] at hxy ⊢
        refine ⟨(σ.map_rel_iff).mpr hxy.1, fun hmem ↦ ?_⟩
        rw [Set.mem_singleton_iff, ← hσ] at hmem
        apply hxy.2
        rw [Set.mem_singleton_iff]
        have hmap : Sym2.map σ s(x, y) = Sym2.map σ s((0 : ZMod n), (1 : ZMod n)) := by
          simpa [Sym2.map_mk] using hmem
        exact Sym2.map.injective σ.injective hmap }
  have hreach_σ : (G.deleteEdges {s(a, b)}).Reachable (σ 0) (σ 1) :=
    (w01.map f).reachable
  rw [isBridge_iff, not_not]
  rcases Sym2.eq_iff.mp hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hreach_σ
  · exact hreach_σ.symm

/-- **Unitary Cayley graph `Cay(ℤ_n, U_n)` (`main.tex:407--408`, `3 ≤ n`):**
For any edge `ab` of `unitaryCayleyGraph n`, `E_a T_b = n - 1` and
`E_a T_b^{G'} = ((n - 1)(n φ(n) / 2 - 1)) / (n φ(n) / 2 - n + 1)`. -/
theorem toReal_meanHittingTime_unitaryCayleyGraph {n : ℕ} [NeZero n] (hn : 3 ≤ n) {a b : ZMod n}
    (hab : (unitaryCayleyGraph n).Adj a b) :
    ((unitaryCayleyGraph n).randomWalkKernel.meanHittingTime a b).toReal = (n : ℝ) - 1 ∧
      (((unitaryCayleyGraph n).deleteEdges {s(a, b)}).randomWalkKernel.meanHittingTime a b).toReal =
        (((n : ℝ) - 1) * ((n : ℝ) * (n.totient : ℝ) / 2 - 1)) /
          ((n : ℝ) * (n.totient : ℝ) / 2 - (n : ℝ) + 1) := by
  have hconn := connected_unitaryCayleyGraph (by omega : 2 ≤ n)
  have hreg := isRegularOfDegree_unitaryCayleyGraph (by omega : 2 ≤ n)
  have het := isEdgeTransitive_unitaryCayleyGraph n
  have hnb := not_isBridge_unitaryCayleyGraph_of_adj hn hab
  have h1 := (toReal_meanHittingTime_of_isRegularOfDegree_of_isEdgeTransitive hconn hreg het hab).1
  have h2 := toReal_meanHittingTime_deleteEdges_of_isRegularOfDegree_of_isEdgeTransitive
    hconn hreg het hab hnb
  have hcardE : ((unitaryCayleyGraph n).edgeSet.ncard : ℝ) =
      (n : ℝ) * (n.totient : ℝ) / 2 := by
    have hsum := (unitaryCayleyGraph n).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : ZMod n, (unitaryCayleyGraph n).degree v = n.totient := fun v ↦ hreg v
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
    have hcard : (unitaryCayleyGraph n).edgeFinset.card =
        (unitaryCayleyGraph n).edgeSet.ncard := by
      rw [← (unitaryCayleyGraph n).card_edgeSet, Set.fintypeCard_eq_ncard]
    rw [hcard] at hsum
    have hreal : (n : ℝ) * (n.totient : ℝ) =
        2 * ((unitaryCayleyGraph n).edgeSet.ncard : ℝ) := by exact_mod_cast hsum
    linarith
  rw [ZMod.card] at h1 h2
  rw [hcardE] at h2
  refine ⟨h1, ?_⟩
  rw [h2]
  ring

/-- **Non-vacuity witness for Theorem 4 (``):**
The `4`-cycle `cycleGraph 4` is connected and walk-regular, `s(0, 1)` is a non-bridge edge, and
deleting `s(0, 1)` yields expected hitting time `9` from `0` to `1`. -/
theorem isWalkRegular_deleteEdges_nonvacuity_witness :
    (cycleGraph 4).Connected ∧
      (cycleGraph 4).IsWalkRegular ∧
      (cycleGraph 4).Adj 0 1 ∧
      ¬ (cycleGraph 4).IsBridge s((0 : Fin 4), 1) ∧
      (((cycleGraph 4).deleteEdges {s((0 : Fin 4), 1)}).randomWalkKernel.meanHittingTime
        0 1).toReal = 9 := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
  have het : (cycleGraph 4).IsEdgeTransitive := isEdgeTransitive_cycleGraph 4
  have hwr : (cycleGraph 4).IsWalkRegular :=
    isWalkRegular_of_isRegularOfDegree_of_isEdgeTransitive hreg het
  have hadj : (cycleGraph 4).Adj 0 1 := by decide
  have hnb : ¬ (cycleGraph 4).IsBridge s((0 : Fin 4), 1) :=
    not_isBridge_cycleGraph_of_adj (by decide : 3 ≤ 4) hadj
  have hhit : (((cycleGraph 4).deleteEdges {s((0 : Fin 4), 1)}).randomWalkKernel.meanHittingTime
      0 1).toReal = 9 := by
    rw [(toReal_meanHittingTime_cycleGraph (by decide : 3 ≤ 4) hadj).2]
    norm_num
  exact ⟨hconn, hwr, hadj, hnb, hhit⟩

end SymmetricExamples

/-! ### 4. Section 3 Proof-Discrepancy and Edge-Case Witnesses -/

section ProofNoteWitnesses

/-- **Shortest-cycle monotonicity direction witness (`main.tex:388`)**:
In `K_4 = ⊤ : SimpleGraph (Fin 4)`, edge `(0, 1)` lies in a shortest cycle of length `3 < 4`,
yet `R_{01}(K_4) = 1 / 2 < 2 / 3 = (3 - 1) / 3` (upper bound rather than lower bound). -/
theorem exists_completeGraph_four_cycle_resistance_bound_witness :
    (⊤ : SimpleGraph (Fin 4)).effectiveResistance 1 0 1 = 1 / 2 ∧
      (⊤ : SimpleGraph (Fin 4)).effectiveResistance 1 0 1 < ((3 : ℝ) - 1) / 3 := by
  have hR : (⊤ : SimpleGraph (Fin 4)).effectiveResistance 1 0 1 = 1 / 2 := by
    rw [SimpleGraph.effectiveResistance_top (by decide : (0 : Fin 4) ≠ 1)]
    norm_num
  exact ⟨hR, by linarith⟩

/-- **Intermediate transition-probability rescaling witness (`main.tex:400`)**:
In the `4`-cycle `cycleGraph 4`, deleting edge `s(0, 1)` changes the random-walk step probability
from `0` to `3` from `1 / 2` to `1`. -/
theorem exists_cycleGraph_four_step_prob_change :
    ((cycleGraph 4).randomWalkKernel 0).real {3} = 1 / 2 ∧
      (((cycleGraph 4).deleteEdges {s((0 : Fin 4), 1)}).randomWalkKernel 0).real {3} = 1 := by
  have h03 : (cycleGraph 4).Adj 0 3 := by decide
  have h03' : ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 1)}).Adj 0 3 := by
    refine deleteEdges_adj.mpr ⟨h03, fun hmem ↦ ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨_, h⟩ | ⟨h, _⟩ <;> revert h <;> decide
  have hdeg1 : (cycleGraph 4).degree 0 = 2 := by decide
  have hdeg2 : ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 1)}).degree 0 = 1 := by decide
  refine ⟨?_, ?_⟩
  · have hvc : vertexConductance (cycleGraph 4).unitConductance (0 : Fin 4) = 2 := by
      rw [vertexConductance_unitConductance, (cycleGraph 4).ncard_neighborSet, hdeg1]
      norm_num
    rw [SimpleGraph.randomWalkKernel_def,
      conductanceKernel_real_singleton_of_pos
        (by linarith : (0 : ℝ) < vertexConductance (cycleGraph 4).unitConductance (0 : Fin 4)),
      hvc, unitConductance_of_adj h03]
    norm_num
  · have hvc : vertexConductance
        ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 1)}).unitConductance (0 : Fin 4) = 1 := by
      rw [vertexConductance_unitConductance,
        ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 1)}).ncard_neighborSet, hdeg2]
      norm_num
    rw [SimpleGraph.randomWalkKernel_def,
      conductanceKernel_real_singleton_of_pos
        (by linarith :
          (0 : ℝ) < vertexConductance
            ((cycleGraph 4).deleteEdges {s((0 : Fin 4), 1)}).unitConductance (0 : Fin 4)),
      hvc, unitConductance_of_adj h03']
    norm_num

/-- **Boundary-case witness (`main.tex:382--389, 403--409`)**:
`K_2 = ⊤ : SimpleGraph (Fin 2)` has only bridge edges (`IsBridge s(0, 1)`), and
`Cay(ℤ_1, U_1) = unitaryCayleyGraph 1 = ⊥` is `0`-regular rather than `φ(1) = 1`-regular. -/
theorem boundary_two_vertex_and_unitary_one_witness :
    (⊤ : SimpleGraph (Fin 2)).IsBridge s(0, 1) ∧
      (unitaryCayleyGraph 1).degree 0 = 0 ∧
      Nat.totient 1 = 1 := by
  refine ⟨?_, by simp, Nat.totient_one⟩
  rw [isBridge_iff]
  rintro ⟨w⟩
  cases w with
  | @cons _ v _ hadj _ =>
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj
    fin_cases v <;> simp_all

/-- **Unitary Cayley graph non-vacuity witness (`main.tex:407--408`):**
On `Cay(ℤ_4, U_4)`, `(0, 1)` is an edge (`1 ∈ U_4`), `E_0 T_1 = 3`, and `E_0 T_1^{G'} = 9`. -/
theorem unitaryCayleyGraph_four_witness :
    (unitaryCayleyGraph 4).Adj 0 1 ∧
      ((unitaryCayleyGraph 4).randomWalkKernel.meanHittingTime 0 1).toReal = 3 ∧
      (((unitaryCayleyGraph 4).deleteEdges {s((0 : ZMod 4), 1)}).randomWalkKernel.meanHittingTime
        0 1).toReal = 9 := by
  have hadj : (unitaryCayleyGraph 4).Adj 0 1 :=
    unitaryCayleyGraph_adj_zero_one_of_ne_one (by decide)
  obtain ⟨h1, h2⟩ := toReal_meanHittingTime_unitaryCayleyGraph (by decide : 3 ≤ 4) hadj
  have htot : (Nat.totient 4 : ℝ) = 2 := by exact_mod_cast (by decide : Nat.totient 4 = 2)
  rw [htot] at h2
  norm_num at h1 h2
  exact ⟨hadj, h1, h2⟩

end ProofNoteWitnesses

end Papers.arxiv_2104_09706

end
