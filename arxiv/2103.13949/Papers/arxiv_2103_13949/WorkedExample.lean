module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leili Rafiee Sevyeri, Robert M. Corless,
   "Approximate GCD in Lagrange bases", arXiv:2103.13949, https://arxiv.org/abs/2103.13949.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_13949.ApproximateGcd
import Mathlib.FieldTheory.Separable

/-!
# Section 7 Worked Numerical Example in a Lagrange Basis

This module formalizes the complete degree-$(7, 6)$ numerical experiment from Section 7
(`Numerical Results`, lines 1344–1465, including `` and ``) of
Leili Rafiee Sevyeri and Robert M. Corless, *Approximate GCD in Lagrange bases*
(`arXiv:2103.13949`), under standard Lean axioms.

Specifically, we formalise:
1. The exact Lagrange interpolation nodes $P_x, Q_x$ and values $P_y, Q_y$ (lines 1350–1360),
   distinctness of the nodes, and the generalized companion pencil determinant identities.
2. The polynomials $P, Q$ of degrees $7$ and $6$ with the Section 7 root sets
   $[1, 1.7, 1.75, 1.85, 1.9, 2.6, 2.8]$ and $[1.31, 1.33, 1.45, 1.50, 2.8, 3.0]$
   (lines 1397–1414), together with the end-to-end pipeline through `clusterRootsDC (1 / 2)`
   (`clusterRootsDC_section7_P` and `clusterRootsDC_section7_Q`), the root-marriage bipartite
   graph $G^{0.5}_{PQ}$, and membership of the resulting approximate GCD in `realPseudoGcdSet`.
3. The Section 7 cluster table (`[1, 1], [1.825, 4], [2.700, 2]` and `[1.4425, 4], [2.900, 2]`,
   lines 1415–1416), exact characterization of the three edges of $G^{0.5}_{PQ}$, the contrast
   between the two maximum cardinality matchings `sec7MatchingMWM1` (``, weight $3$,
   not an MWM) and `sec7MatchingMWM2` (``, unique MWM of weight $6$, also selected
   by `greedyMWM`), and the exact formulas $G(x) = (x - 1.63)^4 (x - 2.8)^2$,
   $\tilde{P}(x) = G(x)(x - 1)$, and $\tilde{Q}(x) = G(x)$ from the two-decimal rounded centers
   $(1.82, 1.44)$ (lines 1441–1465).

## Main declarations

- `Papers.arxiv_2103_13949.sec7NodesP`, `Papers.arxiv_2103_13949.sec7ValuesP`,
  `Papers.arxiv_2103_13949.sec7NodesQ`, `Papers.arxiv_2103_13949.sec7ValuesQ`: exact Lagrange
  nodes and values for $P$ and $Q$, with `sec7NodesP_companion_det` and `sec7NodesQ_companion_det`.
- `Papers.arxiv_2103_13949.sec7PolyP`, `Papers.arxiv_2103_13949.sec7PolyQ`: degree-$7$ and
  degree-$6$ real polynomials with the Section 7 roots.
- `Papers.arxiv_2103_13949.sec7DCClusterVP`, `Papers.arxiv_2103_13949.sec7DCClusterVQ`,
  `Papers.arxiv_2103_13949.sec7DCApproxGcd_mem_realPseudoGcdSet`,
  `Papers.arxiv_2103_13949.sec7DC_ne_sec7Displayed`: end-to-end execution of
  `clusterRootsDC (1 / 2)` through MWM, membership in `realPseudoGcdSet` at exact tolerance `1 / 2`
  for all `1 ≤ p, q ≤ ∞`, and comparison with the Section 7 displayed cluster centers.
- `Papers.arxiv_2103_13949.sec7DisplayedVP`, `Papers.arxiv_2103_13949.sec7DisplayedVQ`,
  `Papers.arxiv_2103_13949.sec7MatchingMWM1`, `Papers.arxiv_2103_13949.sec7MatchingMWM2`,
  `Papers.arxiv_2103_13949.sec7MatchingMWM1_isMaxCardMatching`,
  `Papers.arxiv_2103_13949.sec7MatchingMWM1_not_isMaxWeightMatching`,
  `Papers.arxiv_2103_13949.sec7MatchingMWM2_unique_isMaxWeightMatching`,
  `Papers.arxiv_2103_13949.sec7MatchingMWM2_eq_greedyMWM`,
  `Papers.arxiv_2103_13949.sec7DisplayedApproxGcd_mem_realPseudoGcdSet`,
  `Papers.arxiv_2103_13949.sec7Displayed_monicGcd_eq_approxGcdPoly_of_mwm`,
  `Papers.arxiv_2103_13949.sec7Displayed_monicGcd_eq_approxGcdPoly_greedyMWM`,
  `Papers.arxiv_2103_13949.exists_realApproxGcdPoly_mem_realPseudoGcdSet_witness`,
  `Papers.arxiv_2103_13949.exists_approxGcdPoly_mem_complexPseudoGcdSet_witness`: full
  verification of Figures `` and ``, exact GCD recovery, and
  unconditional joint-hypothesis membership witnesses in `realPseudoGcdSet` and
  `complexPseudoGcdSet` for all `1 ≤ p, q ≤ ∞`.
- `Papers.arxiv_2103_13949.sec7RoundedApproxGcd_eq`,
  `Papers.arxiv_2103_13949.sec7RoundedPerturbedLeft_eq`,
  `Papers.arxiv_2103_13949.sec7RoundedPerturbedRight_eq`,
  `Papers.arxiv_2103_13949.sec7RoundedApproxGcd_eval_zero`,
  `Papers.arxiv_2103_13949.sec7RoundedPerturbedLeft_eval_zero`: exact polynomial identities for
  $G(x) = (x - 1.63)^4 (x - 2.8)^2$, $\tilde{P}(x) = G(x)(x - 1)$, and $\tilde{Q}(x) = G(x)$, and
  their exact constant terms at $x = 0$.

## Source correspondence

- Section 7 (`Numerical Results`, lines 1350–1360): `sec7NodesP`, `sec7ValuesP`, `sec7NodesQ`,
  `sec7ValuesQ`, `sec7NodesP_companion_det`, `sec7NodesQ_companion_det`.
- Section 7 (lines 1397–1416): `sec7RootsP`, `sec7RootsQ`, `sec7PolyP`, `sec7PolyQ`,
  `sec7DCClusterVP`, `sec7DCClusterVQ`, `sec7DC_ne_sec7Displayed`, `sec7DisplayedVP`,
  `sec7DisplayedVQ`.
- Section 7, Figures `` and `` (lines 1418–1438):
  `sec7DisplayedGraph_edgeSet`, `sec7MatchingMWM1`, `sec7MatchingMWM2`,
  `sec7MatchingMWM1_isMaxCardMatching`, `sec7MatchingMWM1_not_isMaxWeightMatching`,
  `sec7MatchingMWM2_isMaxCardMatching`, `sec7MatchingMWM2_unique_isMaxWeightMatching`,
  `sec7MatchingMWM2_eq_greedyMWM`.
- Section 7 (lines 1440–1465): `sec7DisplayedApproxGcd_mem_realPseudoGcdSet`,
  `sec7RoundedApproxGcd_eq`, `sec7RoundedPerturbedLeft_eq`, `sec7RoundedPerturbedRight_eq`,
  `sec7RoundedApproxGcd_eval_zero`, `sec7RoundedPerturbedLeft_eval_zero`.

## Formalization Notes

- Under Step 3's multiplicity-weighted merging rule (`mergeClusters`, line 1072), the exact
  `clusterRootsDC (1 / 2)` outputs are `9 / 5 = 1.8` and `559 / 400 = 1.3975` (the true arithmetic
  means of the four-point clusters), whereas Section 7 displays `1.825 = 73 / 40` and
  `1.4425 = 577 / 400` at lines 1415–1416 (which arise from unweighted pairwise averaging
  `(u + v) / 2`), formalized in `sec7DC_ne_sec7Displayed`. Both the exact `clusterRootsDC` outputs
  and the Section 7 displayed/rounded families are formalized below.
- Section 7 prints `38.98397700` for $G(0)$ and $\tilde{P}(0)$ at lines 1446 and 1464 rather than
  exact $G(0) = 55.3434820624$ and $\tilde{P}(0) = -55.3434820624$, formalized in
  `sec7RoundedApproxGcd_eval_zero` and `sec7RoundedPerturbedLeft_eval_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2103_13949

open Polynomial
open scoped BigOperators ENNReal

section WorkedExample

/-! ### Lagrange Interpolation Data and Companion Pencils (Lines 1350–1360) -/

/-- Eight interpolation nodes `P_x` for the degree-`7` polynomial `P` in Section 7. -/
noncomputable def sec7NodesP : Fin 8 → ℝ :=
  ![4586334585 / 10 ^ 9, 5161255391 / 10 ^ 9, 2323567403 / 10 ^ 9, 1809094426 / 10 ^ 9,
    1471852626 / 10 ^ 9, 4427838553 / 10 ^ 9, 2275731771 / 10 ^ 9, 1020544909 / 10 ^ 9]

/-- Eight node values `P_y` for the degree-`7` polynomial `P` in Section 7. -/
noncomputable def sec7ValuesP : Fin 8 → ℝ :=
  ![7871243900 / 10 ^ 7, 3285933680 / 10 ^ 6, 1345240 / 10 ^ 8, 1680 / 10 ^ 8,
    880350 / 10 ^ 8, 4996500860 / 10 ^ 7, 1132600 / 10 ^ 8, 12249270 / 10 ^ 8]

/-- Seven interpolation nodes `Q_x` for the degree-`6` polynomial `Q` in Section 7. -/
noncomputable def sec7NodesQ : Fin 7 → ℝ :=
  ![2812852786 / 10 ^ 9, 1746745227 / 10 ^ 9, 2296707006 / 10 ^ 9, 2359573808 / 10 ^ 9,
    4747053250 / 10 ^ 9, 1640439652 / 10 ^ 9, 5832623175 / 10 ^ 9]

/-- Seven node values `Q_y` for the degree-`6` polynomial `Q` in Section 7. -/
noncomputable def sec7ValuesQ : Fin 7 → ℝ :=
  ![-95256 / 10 ^ 7, 171306 / 10 ^ 7, 2253058 / 10 ^ 7, 2359018 / 10 ^ 7,
    4264319036 / 10 ^ 7, 41690 / 10 ^ 7, 3314165173 / 10 ^ 6]

/-- The eight interpolation nodes `sec7NodesP` are pairwise distinct. -/
theorem sec7NodesP_injective : Function.Injective sec7NodesP := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [sec7NodesP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq] at hij ⊢ <;>
    norm_num at hij

/-- The seven interpolation nodes `sec7NodesQ` are pairwise distinct. -/
theorem sec7NodesQ_injective : Function.Injective sec7NodesQ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp only [sec7NodesQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq] at hij ⊢ <;>
    norm_num at hij

/-- Generalized companion pencil determinant identity for `(sec7NodesP, sec7ValuesP)`. -/
theorem sec7NodesP_companion_det (z : ℝ) :
    Matrix.det (z • lagrangeCompanionC1 ℝ 7 - lagrangeCompanionC0 sec7NodesP sec7ValuesP) =
      (Lagrange.interpolate Finset.univ sec7NodesP sec7ValuesP).eval z :=
  det_lagrangeCompanionPencil_eq_eval_interpolate sec7NodesP_injective sec7ValuesP z

/-- Generalized companion pencil determinant identity for `(sec7NodesQ, sec7ValuesQ)`. -/
theorem sec7NodesQ_companion_det (z : ℝ) :
    Matrix.det (z • lagrangeCompanionC1 ℝ 6 - lagrangeCompanionC0 sec7NodesQ sec7ValuesQ) =
      (Lagrange.interpolate Finset.univ sec7NodesQ sec7ValuesQ).eval z :=
  det_lagrangeCompanionPencil_eq_eval_interpolate sec7NodesQ_injective sec7ValuesQ z

/-! ### Polynomials `P` and `Q` from the Section 7 Computed Roots (Lines 1397–1414) -/

/-- Seven real roots of `P` listed in Section 7: `1, 1.7, 1.75, 1.85, 1.9, 2.6, 2.8`. -/
noncomputable def sec7RootsP : Fin 7 → ℝ :=
  ![1, 17 / 10, 7 / 4, 37 / 20, 19 / 10, 13 / 5, 14 / 5]

/-- Six real roots of `Q` listed in Section 7: `1.31, 1.33, 1.45, 1.50, 2.8, 3.0`. -/
noncomputable def sec7RootsQ : Fin 6 → ℝ :=
  ![131 / 100, 133 / 100, 29 / 20, 3 / 2, 14 / 5, 3]

/-- Monic degree-`7` real polynomial `sec7PolyP` with root tuple `sec7RootsP`. -/
noncomputable def sec7PolyP : DegreeNPoly ℝ 7 := DegreeNPoly.ofProdLinear sec7RootsP

/-- Monic degree-`6` real polynomial `sec7PolyQ` with root tuple `sec7RootsQ`. -/
noncomputable def sec7PolyQ : DegreeNPoly ℝ 6 := DegreeNPoly.ofProdLinear sec7RootsQ

/-- Companion pencil determinant representation of `sec7PolyP` on `sec7NodesP`. -/
theorem sec7PolyP_lagrange_pencil (z : ℝ) :
    Matrix.det (z • lagrangeCompanionC1 ℝ 7 -
      lagrangeCompanionC0 sec7NodesP (fun k ↦ sec7PolyP.1.eval (sec7NodesP k))) =
      sec7PolyP.1.eval z :=
  det_lagrangeCompanionPencil_eq_eval_of_natDegree_le sec7NodesP_injective
    (Polynomial.natDegree_le_of_degree_le (by rw [sec7PolyP.2])) z

/-- Companion pencil determinant representation of `sec7PolyQ` on `sec7NodesQ`. -/
theorem sec7PolyQ_lagrange_pencil (z : ℝ) :
    Matrix.det (z • lagrangeCompanionC1 ℝ 6 -
      lagrangeCompanionC0 sec7NodesQ (fun k ↦ sec7PolyQ.1.eval (sec7NodesQ k))) =
      sec7PolyQ.1.eval z :=
  det_lagrangeCompanionPencil_eq_eval_of_natDegree_le sec7NodesQ_injective
    (Polynomial.natDegree_le_of_degree_le (by rw [sec7PolyQ.2])) z

/-! ### Helper Lemmas for Root-Pseudometric Distances and Bipartite Pair Matchings -/

private lemma rootPseudometric_ofProdLinear_le {n : ℕ} (hn : 0 < n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (r s : Fin n → ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i : Fin n, |r i - s i| ≤ B) :
    rootPseudometric (piLpComplexMetric n p)
      (DegreeNPoly.ofProdLinear r) (DegreeNPoly.ofProdLinear s) ≤ B := by
  rw [rootPseudometric_def]
  let R₁ : Fin n → ℂ := fun i ↦ (r i : ℂ)
  let R₂ : Fin n → ℂ := fun i ↦ (s i : ℂ)
  have hR₁ : IsComplexRootTuple (DegreeNPoly.ofProdLinear r).toComplex.1 R₁ := by
    rw [isComplexRootTuple_def, DegreeNPoly.coe_toComplex, DegreeNPoly.coe_ofProdLinear,
      Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact isComplexRootTuple_prod_X_sub_C R₁
  have hR₂ : IsComplexRootTuple (DegreeNPoly.ofProdLinear s).toComplex.1 R₂ := by
    rw [isComplexRootTuple_def, DegreeNPoly.coe_toComplex, DegreeNPoly.coe_ofProdLinear,
      Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact isComplexRootTuple_prod_X_sub_C R₂
  have hle := complexRootPseudometric_le_of_isComplexRootTuple
    (isPermInvariantMetric_piLpComplexMetric n p) hR₁ hR₂ 1
  rw [permAct_one] at hle
  refine hle.trans (one_div_mul_piLpComplexMetric_le_of_norm_le hn p hB fun i ↦ ?_)
  simp only [R₁, R₂]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h i

private lemma isMatchingFinset_bipartite_pair {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V_P : α → RootCluster) (V_Q : β → RootCluster) (σ : ℝ) (a₁ a₂ : α) (b₁ b₂ : β)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (h1 : ‖(V_P a₁).center - (V_Q b₁).center‖ ≤ σ)
    (h2 : ‖(V_P a₂).center - (V_Q b₂).center‖ ≤ σ) :
    (rootMarriageGraph V_P V_Q σ).IsMatchingFinset
      ({s(Sum.inl a₁, Sum.inr b₁), s(Sum.inl a₂, Sum.inr b₂)} : Finset (Sym2 (α ⊕ β))) := by
  rw [((rootMarriageGraph V_P V_Q σ).isMatchingFinset_def _).trans
    ((rootMarriageGraph V_P V_Q σ).isMatchingSet_iff _)]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he'
    · rw [SimpleGraph.mem_edgeSet, rootMarriageGraph_adj_inl_inr]; exact h1
    · rw [Finset.mem_singleton.mp he', SimpleGraph.mem_edgeSet, rootMarriageGraph_adj_inl_inr]
      exact h2
  · rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₁) with rfl | he₁' <;>
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he₂) with rfl | he₂'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp he₂', Set.disjoint_left]
      intro x hx₁ hx₂
      change x ∈ s(Sum.inl a₁, Sum.inr b₁) at hx₁
      change x ∈ s(Sum.inl a₂, Sum.inr b₂) at hx₂
      rw [Sym2.mem_iff] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> simp [ha, hb] at h
    · rw [Finset.mem_singleton.mp he₁', Set.disjoint_left]
      intro x hx₁ hx₂
      change x ∈ s(Sum.inl a₂, Sum.inr b₂) at hx₁
      change x ∈ s(Sum.inl a₁, Sum.inr b₁) at hx₂
      rw [Sym2.mem_iff] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> simp [ha.symm, hb.symm] at h
    · rw [Finset.mem_singleton.mp he₁', Finset.mem_singleton.mp he₂'] at hne
      exact absurd rfl hne

private lemma pairsOfEdges_bipartite_pair {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V_P : α → RootCluster) (V_Q : β → RootCluster) (σ : ℝ) (a₁ a₂ : α) (b₁ b₂ : β)
    {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M)
    (hMeq : M = {s(Sum.inl a₁, Sum.inr b₁), s(Sum.inl a₂, Sum.inr b₂)}) :
    pairsOfEdges hM = ({(a₁, b₁), (a₂, b₂)} : Finset (α × β)) := by
  ext p
  rw [mem_pairsOfEdges, hMeq]
  simp [Prod.ext_iff]

private lemma sec7_mem_realPseudoGcdSet_of_centers {V_P : Fin 3 → RootCluster}
    {V_Q : Fin 2 → RootCluster}
    (himP : ∀ a : Fin 3, (V_P a).center.im = 0) (himQ : ∀ b : Fin 2, (V_Q b).center.im = 0)
    (hsepP : IsSigmaSeparated V_P (1 / 2)) (hsepQ : IsSigmaSeparated V_Q (1 / 2))
    (hM : (rootMarriageGraph V_P V_Q (1 / 2)).IsMaximalMatchingSet
      (↑({s(.inl 1, .inr 0), s(.inl 2, .inr 1)} : Finset (Sym2 (Fin 3 ⊕ Fin 2))) :
        Set (Sym2 (Fin 3 ⊕ Fin 2))))
    (hP0 : V_P 0 = ⟨1, 1⟩) (hPm1 : (V_P 1).mult = 4) (hPm2 : (V_P 2).mult = 2)
    (hQm0 : (V_Q 0).mult = 4) (hQm1 : (V_Q 1).mult = 2) {c₁ c₂ : ℝ}
    (hc1 : (mergeClusters (V_P 1) (V_Q 0)).center.re = c₁)
    (hc2 : (mergeClusters (V_P 2) (V_Q 1)).center.re = c₂)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hdistP : ∀ i : Fin 7, |sec7RootsP i - (![1, c₁, c₁, c₁, c₁, c₂, c₂] : Fin 7 → ℝ) i| ≤ 1 / 2)
    (hdistQ : ∀ j : Fin 6, |sec7RootsQ j - (![c₁, c₁, c₁, c₁, c₂, c₂] : Fin 6 → ℝ) j| ≤ 1 / 2) :
    realApproxGcdPoly V_P V_Q
        (((rootMarriageGraph V_P V_Q (1 / 2)).isMatchingFinset_def _).mpr hM.1) ∈
      realPseudoGcdSet (piLpComplexMetric 7 p) (piLpComplexMetric 6 q)
        sec7PolyP sec7PolyQ (1 / 2) := by
  let sP : Fin 7 → ℝ := ![1, c₁, c₁, c₁, c₁, c₂, c₂]
  let sQ : Fin 6 → ℝ := ![c₁, c₁, c₁, c₁, c₂, c₂]
  let pTilde : DegreeNPoly ℝ 7 := DegreeNPoly.ofProdLinear sP
  let qTilde : DegreeNPoly ℝ 6 := DegreeNPoly.ofProdLinear sQ
  have hMf : (rootMarriageGraph V_P V_Q (1 / 2)).IsMatchingFinset
      ({s(.inl 1, .inr 0), s(.inl 2, .inr 1)} : Finset (Sym2 (Fin 3 ⊕ Fin 2))) :=
    ((rootMarriageGraph V_P V_Q (1 / 2)).isMatchingFinset_def _).mpr hM.1
  have hpairs := pairsOfEdges_bipartite_pair V_P V_Q (1 / 2) 1 2 0 1 hMf rfl
  have hgcd_eq : realApproxGcdPoly V_P V_Q hMf =
      (X - C c₁) ^ 4 * (X - C c₂) ^ 2 := by
    rw [realApproxGcdPoly_def, hpairs,
      Finset.prod_pair (by decide : ((1 : Fin 3), (0 : Fin 2)) ≠ (2, 1)), hc1, hc2, hPm1, hPm2,
      hQm0, hQm1]
    simp
  have hwL0 : matchedWeightLeft V_P V_Q hMf 0 = 0 := by
    apply matchedWeightLeft_eq_zero_of_unmatched; intro b hb; rw [hpairs] at hb; simp at hb
  have hwL1 : matchedWeightLeft V_P V_Q hMf 1 = 4 := by
    rw [matchedWeightLeft_eq_min_of_mem_pairsOfEdges _ _ hMf (b := 0)
      (by rw [hpairs]; simp), hPm1, hQm0]
    simp
  have hwL2 : matchedWeightLeft V_P V_Q hMf 2 = 2 := by
    rw [matchedWeightLeft_eq_min_of_mem_pairsOfEdges _ _ hMf (b := 1)
      (by rw [hpairs]; simp), hPm2, hQm1]
    simp
  have hwR0 : matchedWeightRight V_P V_Q hMf 0 = 4 := by
    rw [matchedWeightRight_eq_min_of_mem_pairsOfEdges _ _ hMf (a := 1)
      (by rw [hpairs]; simp), hPm1, hQm0]
    simp
  have hwR1 : matchedWeightRight V_P V_Q hMf 1 = 2 := by
    rw [matchedWeightRight_eq_min_of_mem_pairsOfEdges _ _ hMf (a := 2)
      (by rw [hpairs]; simp), hPm2, hQm1]
    simp
  have hLeft : realPerturbedPolyLeft V_P V_Q hMf = pTilde.1 := by
    rw [realPerturbedPolyLeft_def, hgcd_eq, Fin.prod_univ_three, hwL0, hwL1, hwL2, hP0, hPm1, hPm2]
    simp only [DegreeNPoly.coe_ofProdLinear, pTilde, sP, Fin.prod_univ_succ, Finset.univ_eq_empty,
      Finset.prod_empty, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
      Complex.one_re, tsub_zero, pow_one, tsub_self, pow_zero, mul_one]
    ring
  have hRight : realPerturbedPolyRight V_P V_Q hMf = qTilde.1 := by
    rw [realPerturbedPolyRight_def, hgcd_eq, Fin.prod_univ_two, hwR0, hwR1, hQm0, hQm1]
    simp only [DegreeNPoly.coe_ofProdLinear, qTilde, sQ, Fin.prod_univ_succ, Finset.univ_eq_empty,
      Finset.prod_empty, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
      tsub_self, pow_zero, mul_one]
    ring
  have hgcd : monicGcd pTilde.1 qTilde.1 = realApproxGcdPoly V_P V_Q hMf := by
    rw [← hLeft, ← hRight]
    exact monicGcd_realPerturbedPoly_eq_realApproxGcdPoly himP himQ (by norm_num) hsepP hsepQ hM
  have hP : rootPseudometric (piLpComplexMetric 7 p) sec7PolyP pTilde ≤ 1 / 2 :=
    rootPseudometric_ofProdLinear_le (by decide) p sec7RootsP sP (by norm_num) hdistP
  have hQ : rootPseudometric (piLpComplexMetric 6 q) sec7PolyQ qTilde ≤ 1 / 2 :=
    rootPseudometric_ofProdLinear_le (by decide) q sec7RootsQ sQ (by norm_num) hdistQ
  exact (mem_realPseudoGcdSet_iff _ _ _ _ _ _).mpr ⟨pTilde, qTilde, hP, hQ, hgcd.symm⟩

/-! ### Pipeline Part A: Exact `clusterRootsDC (1 / 2)` Outputs -/

/-- Left cluster family produced by `clusterRootsDC (1 / 2)` (`clusterRootsDC_section7_P`):
`[(1, 1), (9/5, 4), (27/10, 2)]`. -/
noncomputable def sec7DCClusterVP : Fin 3 → RootCluster :=
  ![⟨1, 1⟩, ⟨9 / 5, 4⟩, ⟨27 / 10, 2⟩]

/-- Right cluster family produced by `clusterRootsDC (1 / 2)` (`clusterRootsDC_section7_Q`):
`[(559/400, 4), (29/10, 2)]`. -/
noncomputable def sec7DCClusterVQ : Fin 2 → RootCluster :=
  ![⟨559 / 400, 4⟩, ⟨29 / 10, 2⟩]

/-- `sec7DCClusterVP` is `(1 / 2)`-separated. -/
theorem sec7DCClusterVP_isSigmaSeparated : IsSigmaSeparated sec7DCClusterVP (1 / 2) := by
  rw [isSigmaSeparated_iff]
  intro a₁ a₂ hne
  fin_cases a₁ <;> fin_cases a₂ <;>
    simp only [sec7DCClusterVP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at hne ⊢ <;>
    first | exact absurd rfl hne | norm_num [Complex.norm_real, ← Complex.ofReal_sub]

/-- `sec7DCClusterVQ` is `(1 / 2)`-separated. -/
theorem sec7DCClusterVQ_isSigmaSeparated : IsSigmaSeparated sec7DCClusterVQ (1 / 2) := by
  rw [isSigmaSeparated_iff]
  intro b₁ b₂ hne
  fin_cases b₁ <;> fin_cases b₂ <;>
    simp only [sec7DCClusterVQ, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue] at hne ⊢ <;>
    first | exact absurd rfl hne | norm_num [Complex.norm_real, ← Complex.ofReal_sub]

/-- Two-edge matching `{s(.inl 1, .inr 0), s(.inl 2, .inr 1)}` pairing the degree-`4` and
degree-`2` clusters of `P` and `Q`. -/
def sec7MatchingMWM2 : Finset (Sym2 (Fin 3 ⊕ Fin 2)) :=
  {s(.inl 1, .inr 0), s(.inl 2, .inr 1)}

/-- `sec7MatchingMWM2` is a finset matching in `rootMarriageGraph sec7DCClusterVP sec7DCClusterVQ
(1 / 2)`. -/
theorem sec7MatchingMWM2_isMatchingFinset_dc :
    (rootMarriageGraph sec7DCClusterVP sec7DCClusterVQ (1 / 2)).IsMatchingFinset
      sec7MatchingMWM2 :=
  isMatchingFinset_bipartite_pair sec7DCClusterVP sec7DCClusterVQ (1 / 2) 1 2 0 1
    (by decide) (by decide)
    (by simp [sec7DCClusterVP, sec7DCClusterVQ]; norm_num [Complex.norm_real, ← Complex.ofReal_sub])
    (by simp [sec7DCClusterVP, sec7DCClusterVQ]; norm_num [Complex.norm_real, ← Complex.ofReal_sub])

/-- The approximate GCD computed from the exact `clusterRootsDC (1 / 2)` outputs belongs to
`realPseudoGcdSet (piLpComplexMetric 7 p) (piLpComplexMetric 6 q) sec7PolyP sec7PolyQ (1 / 2)`
for all `1 ≤ p, q ≤ ∞`. -/
theorem sec7DCApproxGcd_mem_realPseudoGcdSet (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    realApproxGcdPoly sec7DCClusterVP sec7DCClusterVQ sec7MatchingMWM2_isMatchingFinset_dc ∈
      realPseudoGcdSet (piLpComplexMetric 7 p) (piLpComplexMetric 6 q)
        sec7PolyP sec7PolyQ (1 / 2) := by
  have hmax : (rootMarriageGraph sec7DCClusterVP sec7DCClusterVQ (1 / 2)).IsMaximalMatchingSet
      (↑sec7MatchingMWM2 : Set (Sym2 (Fin 3 ⊕ Fin 2))) := by
    rw [isMaximalMatchingSet_coe_iff_forall_not_disjoint]
    refine ⟨sec7MatchingMWM2_isMatchingFinset_dc, fun e heG heM ↦ ?_⟩
    rcases e with ⟨u, v⟩
    rw [SimpleGraph.mem_edgeSet] at heG
    rcases u with a | b <;> rcases v with a' | b'
    · exact absurd heG (rootMarriageGraph_not_adj_inl_inl _ _ _ a a')
    · rw [rootMarriageGraph_adj_inl_inr] at heG
      fin_cases a <;> fin_cases b' <;>
        simp only [sec7DCClusterVP, sec7DCClusterVQ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at heG
      · refine ⟨s(.inl 1, .inr 0), by simp [sec7MatchingMWM2],
          Set.not_disjoint_iff.mpr ⟨.inr 0, by simp, by simp⟩⟩
      · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
      · exact absurd (by simp [sec7MatchingMWM2]) heM
      · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
      · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
      · exact absurd (by simp [sec7MatchingMWM2]) heM
    · rw [rootMarriageGraph_adj_inr_inl] at heG
      fin_cases a' <;> fin_cases b <;>
        simp only [sec7DCClusterVP, sec7DCClusterVQ, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at heG
      · refine ⟨s(.inl 1, .inr 0), by simp [sec7MatchingMWM2],
          Set.not_disjoint_iff.mpr ⟨.inr 0, by simp, by simp⟩⟩
      · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
      · exact absurd (by simp [sec7MatchingMWM2, Sym2.eq_swap]) heM
      · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
      · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
      · exact absurd (by simp [sec7MatchingMWM2, Sym2.eq_swap]) heM
    · exact absurd heG (rootMarriageGraph_not_adj_inr_inr _ _ _ b b')
  have hc1 : (mergeClusters (sec7DCClusterVP 1) (sec7DCClusterVQ 0)).center.re = 1279 / 800 := by
    simp only [mergeClusters_center, sec7DCClusterVP, sec7DCClusterVQ, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    norm_num [Complex.add_re, Complex.mul_re, Complex.div_re,
      Complex.natCast_re, Complex.natCast_im]
  have hc2 : (mergeClusters (sec7DCClusterVP 2) (sec7DCClusterVQ 1)).center.re = 14 / 5 := by
    simp only [mergeClusters_center, sec7DCClusterVP, sec7DCClusterVQ, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num [Complex.add_re, Complex.mul_re, Complex.div_re,
      Complex.natCast_re, Complex.natCast_im]
  refine sec7_mem_realPseudoGcdSet_of_centers
    (by intro a; fin_cases a <;> simp [sec7DCClusterVP])
    (by intro b; fin_cases b <;> simp [sec7DCClusterVQ])
    sec7DCClusterVP_isSigmaSeparated sec7DCClusterVQ_isSigmaSeparated hmax
    rfl rfl rfl rfl rfl hc1 hc2 p q ?_ ?_
  · intro i
    fin_cases i <;>
      simp only [sec7RootsP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      norm_num
  · intro j
    fin_cases j <;>
      simp only [sec7RootsQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      norm_num

/-- Under Step 3's multiplicity-weighted merging formula (`clusterRootsDC (1 / 2)`), the
clustered roots of `P` and `Q` have centers `9 / 5 = 1.8` and `559 / 400 = 1.3975`, differing
from the Section 7 displayed values `73 / 40 = 1.825` and `577 / 400 = 1.4425` (lines
1415–1416), which arise from unweighted pairwise midpoint averaging. -/
theorem sec7DC_ne_sec7Displayed :
    clusterRootsDC (1 / 2 : ℝ)
        [⟨1, 1⟩, ⟨17 / 10, 1⟩, ⟨7 / 4, 1⟩, ⟨37 / 20, 1⟩, ⟨19 / 10, 1⟩, ⟨13 / 5, 1⟩,
         ⟨14 / 5, 1⟩] ≠
      [⟨1, 1⟩, ⟨73 / 40, 4⟩, ⟨27 / 10, 2⟩] ∧
    clusterRootsDC (1 / 2 : ℝ)
        [⟨131 / 100, 1⟩, ⟨133 / 100, 1⟩, ⟨29 / 20, 1⟩, ⟨3 / 2, 1⟩, ⟨14 / 5, 1⟩, ⟨3, 1⟩] ≠
      [⟨577 / 400, 4⟩, ⟨29 / 10, 2⟩] := by
  rw [clusterRootsDC_section7_P, clusterRootsDC_section7_Q]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (fun l ↦ (l[1]?.map (fun c ↦ c.center.re))) h
    norm_num at h1
  · have h0 := congrArg (fun l ↦ (l[0]?.map (fun c ↦ c.center.re))) h
    norm_num at h0

/-! ### Pipeline Part B: Section 7 Displayed Clusters, `MWM1` vs `MWM2`, and Rounded Polynomials -/

/-- Left cluster family displayed in Section 7 (line 1415): `[[1, 1], [1.825, 4], [2.700, 2]]`. -/
noncomputable def sec7DisplayedVP : Fin 3 → RootCluster :=
  ![⟨1, 1⟩, ⟨73 / 40, 4⟩, ⟨27 / 10, 2⟩]

/-- Right cluster family displayed in Section 7 (line 1416): `[[1.4425, 4], [2.900, 2]]`. -/
noncomputable def sec7DisplayedVQ : Fin 2 → RootCluster :=
  ![⟨577 / 400, 4⟩, ⟨29 / 10, 2⟩]

/-- `sec7DisplayedVP` is `(1 / 2)`-separated. -/
theorem sec7DisplayedVP_isSigmaSeparated : IsSigmaSeparated sec7DisplayedVP (1 / 2) := by
  rw [isSigmaSeparated_iff]
  intro a₁ a₂ hne
  fin_cases a₁ <;> fin_cases a₂ <;>
    simp only [sec7DisplayedVP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at hne ⊢ <;>
    first | exact absurd rfl hne | norm_num [Complex.norm_real, ← Complex.ofReal_sub]

/-- `sec7DisplayedVQ` is `(1 / 2)`-separated. -/
theorem sec7DisplayedVQ_isSigmaSeparated : IsSigmaSeparated sec7DisplayedVQ (1 / 2) := by
  rw [isSigmaSeparated_iff]
  intro b₁ b₂ hne
  fin_cases b₁ <;> fin_cases b₂ <;>
    simp only [sec7DisplayedVQ, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue] at hne ⊢ <;>
    first | exact absurd rfl hne | norm_num [Complex.norm_real, ← Complex.ofReal_sub]

/-- Exact characterization of the three edges of `rootMarriageGraph sec7DisplayedVP
sec7DisplayedVQ (1 / 2)` (Figure 3, line 1420): `{s(.inl 0, .inr 0), s(.inl 1, .inr 0),
s(.inl 2, .inr 1)}`. -/
theorem sec7DisplayedGraph_edgeSet :
    (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2)).edgeSet =
      {s(.inl 0, .inr 0), s(.inl 1, .inr 0), s(.inl 2, .inr 1)} := by
  ext e; rcases e with ⟨u, v⟩
  rw [SimpleGraph.mem_edgeSet]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases u with a | b <;> rcases v with a' | b'
  · simp
  · rw [rootMarriageGraph_adj_inl_inr]
    fin_cases a <;> fin_cases b' <;>
      simp only [sec7DisplayedVP, sec7DisplayedVQ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false] <;>
      norm_num [Complex.norm_real, ← Complex.ofReal_sub]
  · rw [rootMarriageGraph_adj_inr_inl]
    fin_cases a' <;> fin_cases b <;>
      simp only [sec7DisplayedVP, sec7DisplayedVQ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false] <;>
      norm_num [Complex.norm_real, ← Complex.ofReal_sub]
  · simp

/-- Every finset matching in `rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2)` has at
most `2` edges and weight at most `6`. -/
private lemma sec7Displayed_matching_card_and_weight {M : Finset (Sym2 (Fin 3 ⊕ Fin 2))}
    (hM : (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2)).IsMatchingFinset M) :
    M.card ≤ 2 ∧
      edgeMatchingWeight (rootMarriageWeight sec7DisplayedVP sec7DisplayedVQ) M ≤ 6 := by
  have hsub : M ⊆ {s(.inl 0, .inr 0), s(.inl 1, .inr 0), s(.inl 2, .inr 1)} := by
    intro e he
    have heG := isMatchingFinset_subset_edgeSet hM he
    rw [sec7DisplayedGraph_edgeSet] at heG
    simpa using heG
  have hdisj : ¬ (s(.inl 0, .inr 0) ∈ M ∧ s(.inl 1, .inr 0) ∈ M) := by
    rintro ⟨h0, h1⟩
    have hne : (s(.inl 0, .inr 0) : Sym2 (Fin 3 ⊕ Fin 2)) ≠ s(.inl 1, .inr 0) := by simp
    have hnd := isMatchingFinset_pairwiseDisjoint hM h0 h1 hne
    exact Set.disjoint_left.mp hnd (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
  have hcases : M ⊆ {s(.inl 0, .inr 0), s(.inl 2, .inr 1)} ∨
      M ⊆ {s(.inl 1, .inr 0), s(.inl 2, .inr 1)} := by
    by_cases h0 : s(.inl 0, .inr 0) ∈ M
    · left; intro e he
      rcases Finset.mem_insert.mp (hsub he) with rfl | he'
      · simp
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · exact absurd ⟨h0, he⟩ hdisj
        · simp [Finset.mem_singleton.mp he'']
    · right; intro e he
      rcases Finset.mem_insert.mp (hsub he) with rfl | he'
      · exact absurd he h0
      · exact he'
  rcases hcases with h1 | h2
  · refine ⟨(Finset.card_le_card h1).trans (by decide), ?_⟩
    rw [edgeMatchingWeight_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h1
      (fun e _ _ ↦ rootMarriageWeight_nonneg sec7DisplayedVP sec7DisplayedVQ e)).trans ?_
    rw [Finset.sum_pair (by simp)]
    norm_num [rootMarriageWeight_def, sec7DisplayedVP, sec7DisplayedVQ]
  · refine ⟨(Finset.card_le_card h2).trans (by decide), ?_⟩
    rw [edgeMatchingWeight_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg h2
      (fun e _ _ ↦ rootMarriageWeight_nonneg sec7DisplayedVP sec7DisplayedVQ e)).trans ?_
    rw [Finset.sum_pair (by simp)]
    norm_num [rootMarriageWeight_def, sec7DisplayedVP, sec7DisplayedVQ]

/-- Figure `` (line 1428): the matching `{s(.inl 0, .inr 0), s(.inl 2, .inr 1)}`
of cardinality `2` and weight `3`. -/
def sec7MatchingMWM1 : Finset (Sym2 (Fin 3 ⊕ Fin 2)) :=
  {s(.inl 0, .inr 0), s(.inl 2, .inr 1)}

/-- `sec7MatchingMWM1` is a finset matching in `rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ
(1 / 2)`. -/
theorem sec7MatchingMWM1_isMatchingFinset :
    (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2)).IsMatchingFinset
      sec7MatchingMWM1 :=
  isMatchingFinset_bipartite_pair sec7DisplayedVP sec7DisplayedVQ (1 / 2) 0 2 0 1
    (by decide) (by decide)
    (by simp [sec7DisplayedVP, sec7DisplayedVQ]; norm_num [Complex.norm_real, ← Complex.ofReal_sub])
    (by simp [sec7DisplayedVP, sec7DisplayedVQ]; norm_num [Complex.norm_real, ← Complex.ofReal_sub])

/-- `sec7MatchingMWM2` is a finset matching in `rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ
(1 / 2)`. -/
theorem sec7MatchingMWM2_isMatchingFinset_displayed :
    (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2)).IsMatchingFinset
      sec7MatchingMWM2 :=
  isMatchingFinset_bipartite_pair sec7DisplayedVP sec7DisplayedVQ (1 / 2) 1 2 0 1
    (by decide) (by decide)
    (by simp [sec7DisplayedVP, sec7DisplayedVQ]; norm_num [Complex.norm_real, ← Complex.ofReal_sub])
    (by simp [sec7DisplayedVP, sec7DisplayedVQ]; norm_num [Complex.norm_real, ← Complex.ofReal_sub])

/-- `sec7MatchingMWM1` is a maximum cardinality matching (`IsMaxCardMatching`, cardinality `2`). -/
theorem sec7MatchingMWM1_isMaxCardMatching :
    (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2)).IsMaxCardMatching
      sec7MatchingMWM1 := by
  rw [(rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2)).isMaxCardMatching_def]
  refine ⟨sec7MatchingMWM1_isMatchingFinset, fun M' hM' ↦ ?_⟩
  have hcard : sec7MatchingMWM1.card = 2 := Finset.card_pair (by simp)
  rw [hcard]; exact (sec7Displayed_matching_card_and_weight hM').1

/-- `sec7MatchingMWM1` has weight `3` and is NOT a maximum weight matching (``). -/
theorem sec7MatchingMWM1_not_isMaxWeightMatching :
    edgeMatchingWeight (rootMarriageWeight sec7DisplayedVP sec7DisplayedVQ) sec7MatchingMWM1 = 3 ∧
      ¬ IsMaxWeightMatching (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2))
        (rootMarriageWeight sec7DisplayedVP sec7DisplayedVQ) sec7MatchingMWM1 := by
  have hw1 : edgeMatchingWeight (rootMarriageWeight sec7DisplayedVP sec7DisplayedVQ)
      sec7MatchingMWM1 = 3 := by
    rw [edgeMatchingWeight_def, sec7MatchingMWM1, Finset.sum_pair (by simp)]
    norm_num [rootMarriageWeight_def, sec7DisplayedVP, sec7DisplayedVQ]
  have hw2 : edgeMatchingWeight (rootMarriageWeight sec7DisplayedVP sec7DisplayedVQ)
      sec7MatchingMWM2 = 6 := by
    rw [edgeMatchingWeight_def, sec7MatchingMWM2, Finset.sum_pair (by simp)]
    norm_num [rootMarriageWeight_def, sec7DisplayedVP, sec7DisplayedVQ]
  refine ⟨hw1, fun hmax ↦ ?_⟩
  have hge := ((isMaxWeightMatching_def _ _ _).mp hmax).2 sec7MatchingMWM2
    sec7MatchingMWM2_isMatchingFinset_displayed
  linarith

/-- Figure `` (line 1434): `sec7MatchingMWM2` is a maximum cardinality matching,
is the unique maximum weight matching (weight `6`), and coincides with `greedyMWM` on the
weight-sorted edge list. -/
theorem sec7MatchingMWM2_unique_isMaxWeightMatching :
    (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2)).IsMaxCardMatching
      sec7MatchingMWM2 ∧
    IsMaxWeightMatching (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2))
      (rootMarriageWeight sec7DisplayedVP sec7DisplayedVQ) sec7MatchingMWM2 ∧
    ∀ M, IsMaxWeightMatching (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2))
      (rootMarriageWeight sec7DisplayedVP sec7DisplayedVQ) M → M = sec7MatchingMWM2 := by
  have hM2 := sec7MatchingMWM2_isMatchingFinset_displayed
  have hw2 : edgeMatchingWeight (rootMarriageWeight sec7DisplayedVP sec7DisplayedVQ)
      sec7MatchingMWM2 = 6 := by
    rw [edgeMatchingWeight_def, sec7MatchingMWM2, Finset.sum_pair (by simp)]
    norm_num [rootMarriageWeight_def, sec7DisplayedVP, sec7DisplayedVQ]
  have hmcm : (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2)).IsMaxCardMatching
      sec7MatchingMWM2 := by
    rw [(rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2)).isMaxCardMatching_def]
    refine ⟨hM2, fun M' hM' ↦ ?_⟩
    have hcard : sec7MatchingMWM2.card = 2 := Finset.card_pair (by simp)
    rw [hcard]; exact (sec7Displayed_matching_card_and_weight hM').1
  have hmwm : IsMaxWeightMatching (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2))
      (rootMarriageWeight sec7DisplayedVP sec7DisplayedVQ) sec7MatchingMWM2 := by
    rw [isMaxWeightMatching_def]
    refine ⟨hM2, fun M' hM' ↦ ?_⟩
    rw [hw2]; exact (sec7Displayed_matching_card_and_weight hM').2
  refine ⟨hmcm, hmwm, fun M hM ↦ ?_⟩
  have hMf := ((isMaxWeightMatching_def _ _ _).mp hM).1
  have hsub : M ⊆ {s(.inl 0, .inr 0), s(.inl 1, .inr 0), s(.inl 2, .inr 1)} := by
    intro e he
    have heG := isMatchingFinset_subset_edgeSet hMf he
    rw [sec7DisplayedGraph_edgeSet] at heG; simpa using heG
  have hwM : edgeMatchingWeight (rootMarriageWeight sec7DisplayedVP sec7DisplayedVQ) M = 6 := by
    have hle := (sec7Displayed_matching_card_and_weight hMf).2
    have hge := ((isMaxWeightMatching_def _ _ _).mp hM).2 sec7MatchingMWM2 hM2
    linarith
  have hmem1 : s(.inl 1, .inr 0) ∈ M := by
    by_contra hnot
    have hsub' : M ⊆ {s(.inl 0, .inr 0), s(.inl 2, .inr 1)} := by
      intro e he
      rcases Finset.mem_insert.mp (hsub he) with rfl | he'
      · simp
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · exact absurd he hnot
        · simp [Finset.mem_singleton.mp he'']
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub'
      (fun e _ _ ↦ rootMarriageWeight_nonneg sec7DisplayedVP sec7DisplayedVQ e)).trans_eq
      (Finset.sum_pair (by simp))
    have hle' : edgeMatchingWeight (rootMarriageWeight sec7DisplayedVP sec7DisplayedVQ) M ≤ 3 := by
      rw [edgeMatchingWeight_def]
      simp only [rootMarriageWeight_inl_inr, sec7DisplayedVP, sec7DisplayedVQ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at hle
      norm_num at hle
      exact hle
    linarith
  have hmem2 : s(.inl 2, .inr 1) ∈ M := by
    by_contra hnot
    have hsub' : M ⊆ {s(.inl 0, .inr 0), s(.inl 1, .inr 0)} := by
      intro e he
      rcases Finset.mem_insert.mp (hsub he) with rfl | he'
      · simp
      · rcases Finset.mem_insert.mp he' with rfl | he''
        · simp
        · exact absurd (Finset.mem_singleton.mp he'') (fun h ↦ hnot (h ▸ he))
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hsub'
      (fun e _ _ ↦ rootMarriageWeight_nonneg sec7DisplayedVP sec7DisplayedVQ e)).trans_eq
      (Finset.sum_pair (by simp))
    have hle' : edgeMatchingWeight (rootMarriageWeight sec7DisplayedVP sec7DisplayedVQ) M ≤ 5 := by
      rw [edgeMatchingWeight_def]
      simp only [rootMarriageWeight_inl_inr, sec7DisplayedVP, sec7DisplayedVQ,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hle
      norm_num at hle
      exact hle
    linarith
  ext e; simp only [sec7MatchingMWM2, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun he ↦ ?_, fun he ↦ by rcases he with rfl | rfl <;> assumption⟩
  rcases Finset.mem_insert.mp (hsub he) with rfl | he'
  · have hne : (s(.inl 0, .inr 0) : Sym2 (Fin 3 ⊕ Fin 2)) ≠ s(.inl 1, .inr 0) := by simp
    have hnd := isMatchingFinset_pairwiseDisjoint hMf he hmem1 hne
    exact absurd (Set.disjoint_left.mp hnd (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)) id
  · exact (Finset.mem_insert.mp he').imp_right Finset.mem_singleton.mp

/-- `greedyMWM` on the weight-sorted edge list `[s(.inl 1, .inr 0), s(.inl 2, .inr 1),
s(.inl 0, .inr 0)]` returns `sec7MatchingMWM2`. -/
theorem sec7MatchingMWM2_eq_greedyMWM :
    greedyMWM [s(.inl 1, .inr 0), s(.inl 2, .inr 1), s(.inl 0, .inr 0)] = sec7MatchingMWM2 := by
  have hs1 : greedyMWMStep (∅ : Finset (Sym2 (Fin 3 ⊕ Fin 2))) s(.inl 1, .inr 0) =
      {s(.inl 1, .inr 0)} := by
    rw [greedyMWMStep_of_forall_disjoint (fun f hf ↦ by simp at hf), insert_empty_eq]
  have hs2 : greedyMWMStep ({s(.inl 1, .inr 0)} : Finset (Sym2 (Fin 3 ⊕ Fin 2)))
      s(.inl 2, .inr 1) = sec7MatchingMWM2 := by
    rw [greedyMWMStep_of_forall_disjoint (fun f hf ↦ by
      rw [Finset.mem_singleton.mp hf]; simp)]
    ext e; simp [sec7MatchingMWM2, or_comm]
  have hs3 : greedyMWMStep sec7MatchingMWM2 s(.inl 0, .inr 0) = sec7MatchingMWM2 := by
    refine greedyMWMStep_of_not_forall_disjoint fun hall ↦ ?_
    have hnd := hall s(.inl 1, .inr 0) (by simp [sec7MatchingMWM2])
    exact Set.disjoint_left.mp hnd (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _)
  rw [greedyMWM_def, List.foldl_cons, hs1, List.foldl_cons, hs2, List.foldl_cons, hs3,
    List.foldl_nil]

/-- Membership of the Section 7 displayed-cluster approximate GCD in `realPseudoGcdSet` at exact
tolerance `σ = 1 / 2` for all `1 ≤ p, q ≤ ∞`. -/
theorem sec7DisplayedApproxGcd_mem_realPseudoGcdSet (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    realApproxGcdPoly sec7DisplayedVP sec7DisplayedVQ
        sec7MatchingMWM2_isMatchingFinset_displayed ∈
      realPseudoGcdSet (piLpComplexMetric 7 p) (piLpComplexMetric 6 q)
        sec7PolyP sec7PolyQ (1 / 2) := by
  have hmax : (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2)).IsMaximalMatchingSet
      (↑sec7MatchingMWM2 : Set (Sym2 (Fin 3 ⊕ Fin 2))) :=
    sec7MatchingMWM2_unique_isMaxWeightMatching.2.1.isMaximalMatchingSet_rootMarriageGraph
      (by intro a; fin_cases a <;> simp [sec7DisplayedVP])
      (by intro b; fin_cases b <;> simp [sec7DisplayedVQ])
  have hc1 :
      (mergeClusters (sec7DisplayedVP 1) (sec7DisplayedVQ 0)).center.re = 1307 / 800 := by
    simp only [mergeClusters_center, sec7DisplayedVP, sec7DisplayedVQ, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    norm_num [Complex.add_re, Complex.mul_re, Complex.div_re,
      Complex.natCast_re, Complex.natCast_im]
  have hc2 :
      (mergeClusters (sec7DisplayedVP 2) (sec7DisplayedVQ 1)).center.re = 14 / 5 := by
    simp only [mergeClusters_center, sec7DisplayedVP, sec7DisplayedVQ, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num [Complex.add_re, Complex.mul_re, Complex.div_re,
      Complex.natCast_re, Complex.natCast_im]
  refine sec7_mem_realPseudoGcdSet_of_centers
    (by intro a; fin_cases a <;> simp [sec7DisplayedVP])
    (by intro b; fin_cases b <;> simp [sec7DisplayedVQ])
    sec7DisplayedVP_isSigmaSeparated sec7DisplayedVQ_isSigmaSeparated hmax
    rfl rfl rfl rfl rfl hc1 hc2 p q ?_ ?_
  · intro i
    fin_cases i <;>
      simp only [sec7RootsP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      norm_num
  · intro j
    fin_cases j <;>
      simp only [sec7RootsQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      norm_num

/-- Two-decimal rounded left cluster family from Section 7 (lines 1450–1451):
`r_1 = 1, r_2 = 1.82, r_3 = 2.7`. -/
noncomputable def sec7RoundedVP : Fin 3 → RootCluster :=
  ![⟨1, 1⟩, ⟨91 / 50, 4⟩, ⟨27 / 10, 2⟩]

/-- Two-decimal rounded right cluster family from Section 7 (lines 1452–1453):
`s_1 = 1.44, s_2 = 2.9`. -/
noncomputable def sec7RoundedVQ : Fin 2 → RootCluster :=
  ![⟨36 / 25, 4⟩, ⟨29 / 10, 2⟩]

/-- `sec7MatchingMWM2` is a finset matching in `rootMarriageGraph sec7RoundedVP sec7RoundedVQ
(1 / 2)`. -/
theorem sec7MatchingMWM2_isMatchingFinset_rounded :
    (rootMarriageGraph sec7RoundedVP sec7RoundedVQ (1 / 2)).IsMatchingFinset sec7MatchingMWM2 :=
  isMatchingFinset_bipartite_pair sec7RoundedVP sec7RoundedVQ (1 / 2) 1 2 0 1
    (by decide) (by decide)
    (by simp [sec7RoundedVP, sec7RoundedVQ]; norm_num [Complex.norm_real, ← Complex.ofReal_sub])
    (by simp [sec7RoundedVP, sec7RoundedVQ]; norm_num [Complex.norm_real, ← Complex.ofReal_sub])

/-- Exact formula `G(x) = (x - 1.63)^4 * (x - 2.8)^2` from Section 7 (line 1444). -/
theorem sec7RoundedApproxGcd_eq :
    realApproxGcdPoly sec7RoundedVP sec7RoundedVQ sec7MatchingMWM2_isMatchingFinset_rounded =
      (Polynomial.X - Polynomial.C (163 / 100 : ℝ)) ^ 4 *
        (Polynomial.X - Polynomial.C (14 / 5 : ℝ)) ^ 2 := by
  have hpairs := pairsOfEdges_bipartite_pair sec7RoundedVP sec7RoundedVQ (1 / 2) 1 2 0 1
    sec7MatchingMWM2_isMatchingFinset_rounded rfl
  have hmc1 : (mergeClusters (sec7RoundedVP 1) (sec7RoundedVQ 0)).center.re = 163 / 100 := by
    simp only [mergeClusters_center, sec7RoundedVP, sec7RoundedVQ, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    norm_num [Complex.add_re, Complex.mul_re, Complex.div_re,
      Complex.natCast_re, Complex.natCast_im]
  have hmc2 : (mergeClusters (sec7RoundedVP 2) (sec7RoundedVQ 1)).center.re = 14 / 5 := by
    simp only [mergeClusters_center, sec7RoundedVP, sec7RoundedVQ, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num [Complex.add_re, Complex.mul_re, Complex.div_re,
      Complex.natCast_re, Complex.natCast_im]
  rw [realApproxGcdPoly_def, hpairs, Finset.prod_pair (by decide : ((1 : Fin 3), (0 : Fin 2)) ≠
    (2, 1)), hmc1, hmc2]
  simp [sec7RoundedVP, sec7RoundedVQ]

/-- Exact formula `\tilde{P}(x) = G(x) * (x - 1)` from Section 7 (line 1458), together with
its Lagrange interpolation identity on `sec7NodesP`. -/
theorem sec7RoundedPerturbedLeft_eq :
    realPerturbedPolyLeft sec7RoundedVP sec7RoundedVQ
        sec7MatchingMWM2_isMatchingFinset_rounded =
      ((Polynomial.X - Polynomial.C (163 / 100 : ℝ)) ^ 4 *
        (Polynomial.X - Polynomial.C (14 / 5 : ℝ)) ^ 2) * (Polynomial.X - 1) ∧
    Lagrange.interpolate Finset.univ sec7NodesP
        (fun k ↦ (realPerturbedPolyLeft sec7RoundedVP sec7RoundedVQ
          sec7MatchingMWM2_isMatchingFinset_rounded).eval (sec7NodesP k)) =
      realPerturbedPolyLeft sec7RoundedVP sec7RoundedVQ
        sec7MatchingMWM2_isMatchingFinset_rounded := by
  have hM := sec7MatchingMWM2_isMatchingFinset_rounded
  have hpairs := pairsOfEdges_bipartite_pair sec7RoundedVP sec7RoundedVQ (1 / 2) 1 2 0 1 hM rfl
  have hw0 : matchedWeightLeft sec7RoundedVP sec7RoundedVQ hM 0 = 0 := by
    apply matchedWeightLeft_eq_zero_of_unmatched; intro b hb; rw [hpairs] at hb; simp at hb
  have hw1 : matchedWeightLeft sec7RoundedVP sec7RoundedVQ hM 1 = 4 := by
    rw [matchedWeightLeft_eq_min_of_mem_pairsOfEdges _ _ hM (b := 0) (by rw [hpairs]; simp)]
    simp [sec7RoundedVP, sec7RoundedVQ]
  have hw2 : matchedWeightLeft sec7RoundedVP sec7RoundedVQ hM 2 = 2 := by
    rw [matchedWeightLeft_eq_min_of_mem_pairsOfEdges _ _ hM (b := 1) (by rw [hpairs]; simp)]
    simp [sec7RoundedVP, sec7RoundedVQ]
  have hpoly : realPerturbedPolyLeft sec7RoundedVP sec7RoundedVQ hM =
      ((Polynomial.X - Polynomial.C (163 / 100 : ℝ)) ^ 4 *
        (Polynomial.X - Polynomial.C (14 / 5 : ℝ)) ^ 2) * (Polynomial.X - 1) := by
    rw [realPerturbedPolyLeft_def, sec7RoundedApproxGcd_eq, Fin.prod_univ_three, hw0, hw1, hw2]
    simp [sec7RoundedVP]
  refine ⟨hpoly, ?_⟩
  have hlt : (realPerturbedPolyLeft sec7RoundedVP sec7RoundedVQ hM).degree <
      (((Finset.univ : Finset (Fin 8)).card : ℕ) : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine (Polynomial.degree_le_of_natDegree_le (n := 7) ?_).trans_lt
      (WithBot.coe_lt_coe.mpr (by decide))
    rw [natDegree_realPerturbedPolyLeft]; simp [Fin.sum_univ_three, sec7RoundedVP]
  classical
  exact (Lagrange.eq_interpolate sec7NodesP_injective.injOn hlt).symm

/-- Exact formula `\tilde{Q}(x) = G(x)` from Section 7 (line 1459), together with its Lagrange
interpolation identity on `sec7NodesQ`. -/
theorem sec7RoundedPerturbedRight_eq :
    realPerturbedPolyRight sec7RoundedVP sec7RoundedVQ
        sec7MatchingMWM2_isMatchingFinset_rounded =
      (Polynomial.X - Polynomial.C (163 / 100 : ℝ)) ^ 4 *
        (Polynomial.X - Polynomial.C (14 / 5 : ℝ)) ^ 2 ∧
    Lagrange.interpolate Finset.univ sec7NodesQ
        (fun k ↦ (realPerturbedPolyRight sec7RoundedVP sec7RoundedVQ
          sec7MatchingMWM2_isMatchingFinset_rounded).eval (sec7NodesQ k)) =
      realPerturbedPolyRight sec7RoundedVP sec7RoundedVQ
        sec7MatchingMWM2_isMatchingFinset_rounded := by
  have hM := sec7MatchingMWM2_isMatchingFinset_rounded
  have hpairs := pairsOfEdges_bipartite_pair sec7RoundedVP sec7RoundedVQ (1 / 2) 1 2 0 1 hM rfl
  have hw0 : matchedWeightRight sec7RoundedVP sec7RoundedVQ hM 0 = 4 := by
    rw [matchedWeightRight_eq_min_of_mem_pairsOfEdges _ _ hM (a := 1) (by rw [hpairs]; simp)]
    simp [sec7RoundedVP, sec7RoundedVQ]
  have hw1 : matchedWeightRight sec7RoundedVP sec7RoundedVQ hM 1 = 2 := by
    rw [matchedWeightRight_eq_min_of_mem_pairsOfEdges _ _ hM (a := 2) (by rw [hpairs]; simp)]
    simp [sec7RoundedVP, sec7RoundedVQ]
  have hpoly : realPerturbedPolyRight sec7RoundedVP sec7RoundedVQ hM =
      (Polynomial.X - Polynomial.C (163 / 100 : ℝ)) ^ 4 *
        (Polynomial.X - Polynomial.C (14 / 5 : ℝ)) ^ 2 := by
    rw [realPerturbedPolyRight_def, sec7RoundedApproxGcd_eq, Fin.prod_univ_two, hw0, hw1]
    simp [sec7RoundedVQ]
  refine ⟨hpoly, ?_⟩
  have hlt : (realPerturbedPolyRight sec7RoundedVP sec7RoundedVQ hM).degree <
      (((Finset.univ : Finset (Fin 7)).card : ℕ) : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine (Polynomial.degree_le_of_natDegree_le (n := 6) ?_).trans_lt
      (WithBot.coe_lt_coe.mpr (by decide))
    rw [natDegree_realPerturbedPolyRight]; simp [Fin.sum_univ_two, sec7RoundedVQ]
  classical
  exact (Lagrange.eq_interpolate sec7NodesQ_injective.injOn hlt).symm

/-- Exact evaluation of `G(x) = (x - 1.63)^4 (x - 2.8)^2` at `x = 0` yields `55.3434820624`,
differing from the value `38.98397700` printed in Section 7 (line 1446). -/
theorem sec7RoundedApproxGcd_eval_zero :
    (realApproxGcdPoly sec7RoundedVP sec7RoundedVQ
        sec7MatchingMWM2_isMatchingFinset_rounded).eval 0 = 553434820624 / 10 ^ 10 ∧
      (realApproxGcdPoly sec7RoundedVP sec7RoundedVQ
        sec7MatchingMWM2_isMatchingFinset_rounded).eval 0 ≠ 3898397700 / 10 ^ 8 := by
  rw [sec7RoundedApproxGcd_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  constructor <;> norm_num

/-- Exact evaluation of `\tilde{P}(x) = G(x) (x - 1)` at `x = 0` yields `-55.3434820624`,
differing from the value `38.98397700` printed in Section 7 (line 1464). -/
theorem sec7RoundedPerturbedLeft_eval_zero :
    (realPerturbedPolyLeft sec7RoundedVP sec7RoundedVQ
        sec7MatchingMWM2_isMatchingFinset_rounded).eval 0 = -553434820624 / 10 ^ 10 ∧
      (realPerturbedPolyLeft sec7RoundedVP sec7RoundedVQ
        sec7MatchingMWM2_isMatchingFinset_rounded).eval 0 ≠ 3898397700 / 10 ^ 8 := by
  rw [sec7RoundedPerturbedLeft_eq.1]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one]
  constructor <;> norm_num

/-! ### Exact GCD Recovery and Unconditional Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Exact GCD recovery (`monicGcd_perturbedPoly_eq_approxGcdPoly_of_isMaxWeightMatching`)
specialized to the Section 7 displayed cluster families `sec7DisplayedVP`, `sec7DisplayedVQ`
and unique maximum weight matching `sec7MatchingMWM2` at `σ = 1 / 2`. -/
theorem sec7Displayed_monicGcd_eq_approxGcdPoly_of_mwm :
    monicGcd
        (perturbedPolyLeft sec7DisplayedVP sec7DisplayedVQ
          sec7MatchingMWM2_isMatchingFinset_displayed)
        (perturbedPolyRight sec7DisplayedVP sec7DisplayedVQ
          sec7MatchingMWM2_isMatchingFinset_displayed) =
      approxGcdPoly sec7DisplayedVP sec7DisplayedVQ
        sec7MatchingMWM2_isMatchingFinset_displayed :=
  monicGcd_perturbedPoly_eq_approxGcdPoly_of_isMaxWeightMatching
    (by norm_num)
    sec7DisplayedVP_isSigmaSeparated
    sec7DisplayedVQ_isSigmaSeparated
    (by intro a; fin_cases a <;> simp [sec7DisplayedVP])
    (by intro b; fin_cases b <;> simp [sec7DisplayedVQ])
    sec7MatchingMWM2_unique_isMaxWeightMatching.2.1

/-- Membership equivalence between the Section 7 greedy edge list and the edge set of the
root-marriage graph at `σ = 1 / 2`. -/
lemma sec7Displayed_greedyList_mem_iff (e : Sym2 (Fin 3 ⊕ Fin 2)) :
    e ∈ ([s(.inl 1, .inr 0), s(.inl 2, .inr 1), s(.inl 0, .inr 0)] :
      List (Sym2 (Fin 3 ⊕ Fin 2))) ↔
      e ∈ (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (1 / 2)).edgeSet := by
  rw [sec7DisplayedGraph_edgeSet]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  tauto

/-- Exact GCD recovery (`monicGcd_perturbedPoly_eq_approxGcdPoly_greedyMWM`) specialized to the
Section 7 displayed cluster families `sec7DisplayedVP`, `sec7DisplayedVQ` and the greedy MWM
edge list `[s(.inl 1, .inr 0), s(.inl 2, .inr 1), s(.inl 0, .inr 0)]` at `σ = 1 / 2`. -/
theorem sec7Displayed_monicGcd_eq_approxGcdPoly_greedyMWM :
    monicGcd
        (perturbedPolyLeft sec7DisplayedVP sec7DisplayedVQ
          (greedyMWM_isMatchingFinset fun e he ↦
            (sec7Displayed_greedyList_mem_iff e).mp he))
        (perturbedPolyRight sec7DisplayedVP sec7DisplayedVQ
          (greedyMWM_isMatchingFinset fun e he ↦
            (sec7Displayed_greedyList_mem_iff e).mp he)) =
      approxGcdPoly sec7DisplayedVP sec7DisplayedVQ
        (greedyMWM_isMatchingFinset fun e he ↦
          (sec7Displayed_greedyList_mem_iff e).mp he) :=
  monicGcd_perturbedPoly_eq_approxGcdPoly_greedyMWM
    (by norm_num)
    sec7DisplayedVP_isSigmaSeparated
    sec7DisplayedVQ_isSigmaSeparated
    sec7Displayed_greedyList_mem_iff

private lemma sec7DisplayedVP_isSigmaSeparated_153_400 :
    IsSigmaSeparated sec7DisplayedVP (153 / 400) := by
  rw [isSigmaSeparated_iff]
  intro a₁ a₂ hne
  fin_cases a₁ <;> fin_cases a₂ <;>
    simp only [sec7DisplayedVP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at hne ⊢ <;>
    first | exact absurd rfl hne | norm_num [Complex.norm_real, ← Complex.ofReal_sub]

private lemma sec7DisplayedVQ_isSigmaSeparated_153_400 :
    IsSigmaSeparated sec7DisplayedVQ (153 / 400) := by
  rw [isSigmaSeparated_iff]
  intro b₁ b₂ hne
  fin_cases b₁ <;> fin_cases b₂ <;>
    simp only [sec7DisplayedVQ, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta,
      Fin.mk_one, Fin.isValue] at hne ⊢ <;>
    first | exact absurd rfl hne | norm_num [Complex.norm_real, ← Complex.ofReal_sub]

private lemma sec7MatchingMWM2_isMaximalMatchingSet_153_400 :
    (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (153 / 400)).IsMaximalMatchingSet
      (↑sec7MatchingMWM2 : Set (Sym2 (Fin 3 ⊕ Fin 2))) := by
  rw [isMaximalMatchingSet_coe_iff_forall_not_disjoint]
  refine ⟨isMatchingFinset_bipartite_pair sec7DisplayedVP sec7DisplayedVQ (153 / 400) 1 2 0 1
    (by decide) (by decide)
    (by simp [sec7DisplayedVP, sec7DisplayedVQ]; norm_num [Complex.norm_real, ← Complex.ofReal_sub])
    (by simp [sec7DisplayedVP, sec7DisplayedVQ]; norm_num [Complex.norm_real,
      ← Complex.ofReal_sub]),
    fun e heG heM ↦ ?_⟩
  rcases e with ⟨u, v⟩
  rw [SimpleGraph.mem_edgeSet] at heG
  rcases u with a | b <;> rcases v with a' | b'
  · exact absurd heG (rootMarriageGraph_not_adj_inl_inl _ _ _ a a')
  · rw [rootMarriageGraph_adj_inl_inr] at heG
    fin_cases a <;> fin_cases b' <;>
      simp only [sec7DisplayedVP, sec7DisplayedVQ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at heG
    · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
    · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
    · exact absurd (by simp [sec7MatchingMWM2]) heM
    · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
    · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
    · exact absurd (by simp [sec7MatchingMWM2]) heM
  · rw [rootMarriageGraph_adj_inr_inl] at heG
    fin_cases a' <;> fin_cases b <;>
      simp only [sec7DisplayedVP, sec7DisplayedVQ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at heG
    · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
    · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
    · exact absurd (by simp [sec7MatchingMWM2, Sym2.eq_swap]) heM
    · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
    · norm_num [Complex.norm_real, ← Complex.ofReal_sub] at heG
    · exact absurd (by simp [sec7MatchingMWM2, Sym2.eq_swap]) heM
  · exact absurd heG (rootMarriageGraph_not_adj_inr_inr _ _ _ b b')

private lemma ofProdLinear_sec7DisplayedVP_toComplex :
    (DegreeNPoly.ofProdLinear
      (![1, 73 / 40, 73 / 40, 73 / 40, 73 / 40, 27 / 10, 27 / 10] : Fin 7 → ℝ)).toComplex =
      clusteredFamilyDegreeNPoly sec7DisplayedVP := by
  apply DegreeNPoly.ext
  rw [DegreeNPoly.coe_toComplex, DegreeNPoly.coe_ofProdLinear, Polynomial.map_prod,
    coe_clusteredFamilyDegreeNPoly, clusteredFamilyPoly_def, Fin.prod_univ_three]
  simp only [RootCluster.polyFactor_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    sec7DisplayedVP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  push_cast
  ring

private lemma ofProdLinear_sec7DisplayedVQ_toComplex :
    (DegreeNPoly.ofProdLinear
      (![577 / 400, 577 / 400, 577 / 400, 577 / 400, 29 / 10, 29 / 10] :
        Fin 6 → ℝ)).toComplex =
      clusteredFamilyDegreeNPoly sec7DisplayedVQ := by
  apply DegreeNPoly.ext
  rw [DegreeNPoly.coe_toComplex, DegreeNPoly.coe_ofProdLinear, Polynomial.map_prod,
    coe_clusteredFamilyDegreeNPoly, clusteredFamilyPoly_def, Fin.prod_univ_two]
  simp only [RootCluster.polyFactor_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    sec7DisplayedVQ, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, Matrix.cons_val_fin_one,
    mul_one]
  push_cast
  ring

private lemma sec7PolyP_complexRootPseudometric_clustered_le (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    complexRootPseudometric (piLpComplexMetric 7 p) sec7PolyP.toComplex
      (clusteredFamilyDegreeNPoly sec7DisplayedVP) ≤ 1 / 8 := by
  rw [← ofProdLinear_sec7DisplayedVP_toComplex, ← rootPseudometric_def]
  refine rootPseudometric_ofProdLinear_le (by decide) p sec7RootsP _ (by norm_num) fun i ↦ ?_
  fin_cases i <;>
    simp only [sec7RootsP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    norm_num

private lemma sec7PolyQ_complexRootPseudometric_clustered_le (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    complexRootPseudometric (piLpComplexMetric 6 q) sec7PolyQ.toComplex
      (clusteredFamilyDegreeNPoly sec7DisplayedVQ) ≤ 53 / 400 := by
  rw [← ofProdLinear_sec7DisplayedVQ_toComplex, ← rootPseudometric_def]
  refine rootPseudometric_ofProdLinear_le (by decide) q sec7RootsQ _ (by norm_num) fun j ↦ ?_
  fin_cases j <;>
    simp only [sec7RootsQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    norm_num

private lemma natDegree_sec7Displayed_approxGcdPoly {σ : ℝ}
    (hM : (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ σ).IsMatchingFinset
      sec7MatchingMWM2) :
    (approxGcdPoly sec7DisplayedVP sec7DisplayedVQ hM).natDegree = 6 := by
  have hpairs := pairsOfEdges_bipartite_pair sec7DisplayedVP sec7DisplayedVQ σ 1 2 0 1 hM rfl
  rw [approxGcdPoly_def, hpairs,
    Finset.prod_pair (by decide : ((1 : Fin 3), (0 : Fin 2)) ≠ (2, 1))]
  have hm1 : ((X - C (mergeClusters (sec7DisplayedVP 1) (sec7DisplayedVQ 0)).center) ^
      min (sec7DisplayedVP 1).mult (sec7DisplayedVQ 0).mult).Monic :=
    (monic_X_sub_C _).pow _
  have hm2 : ((X - C (mergeClusters (sec7DisplayedVP 2) (sec7DisplayedVQ 1)).center) ^
      min (sec7DisplayedVP 2).mult (sec7DisplayedVQ 1).mult).Monic :=
    (monic_X_sub_C _).pow _
  rw [hm1.natDegree_mul hm2, natDegree_pow, natDegree_X_sub_C, natDegree_pow, natDegree_X_sub_C]
  simp [sec7DisplayedVP, sec7DisplayedVQ]

private lemma natDegree_sec7Displayed_realApproxGcdPoly {σ : ℝ}
    (hM : (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ σ).IsMatchingFinset
      sec7MatchingMWM2) :
    (realApproxGcdPoly sec7DisplayedVP sec7DisplayedVQ hM).natDegree = 6 := by
  have himP : ∀ a : Fin 3, (sec7DisplayedVP a).center.im = 0 := by
    intro a; fin_cases a <;> simp [sec7DisplayedVP]
  have himQ : ∀ b : Fin 2, (sec7DisplayedVQ b).center.im = 0 := by
    intro b; fin_cases b <;> simp [sec7DisplayedVQ]
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    map_realApproxGcdPoly sec7DisplayedVP sec7DisplayedVQ himP himQ hM,
    natDegree_sec7Displayed_approxGcdPoly hM]

private lemma separable_ofProdLinear_of_injective {F : Type*} [Field F] {n : ℕ}
    {r : Fin n → F} (hr : Function.Injective r) :
    Separable (DegreeNPoly.ofProdLinear r).1 := by
  induction n with
  | zero =>
    rw [DegreeNPoly.coe_ofProdLinear, Fin.prod_univ_zero]
    exact separable_one
  | succ n ih =>
    rw [DegreeNPoly.coe_ofProdLinear, Fin.prod_univ_succ]
    refine (separable_X_sub_C (x := r 0)).mul
      (ih (hr.comp (Fin.succ_injective n))) ?_
    refine IsCoprime.prod_right fun i _ ↦ ?_
    exact isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (hr.ne (Fin.succ_ne_zero i).symm)).isUnit

private lemma sec7PolyP_squarefree : Squarefree sec7PolyP.1 := by
  refine (separable_ofProdLinear_of_injective fun i j hij ↦ ?_).squarefree
  fin_cases i <;> fin_cases j <;>
    simp only [sec7RootsP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq] at hij ⊢ <;>
    norm_num at hij

private lemma sec7PolyQ_squarefree : Squarefree sec7PolyQ.1 := by
  refine (separable_ofProdLinear_of_injective fun i j hij ↦ ?_).squarefree
  fin_cases i <;> fin_cases j <;>
    simp only [sec7RootsQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq] at hij ⊢ <;>
    norm_num at hij

/-- Unconditional non-degenerate joint-hypothesis witness for
`realApproxGcdPoly_mem_realPseudoGcdSet` on the Section 7 degree-`(7, 6)` squarefree real
polynomials `sec7PolyP`, `sec7PolyQ`, displayed cluster families `sec7DisplayedVP`,
`sec7DisplayedVQ`, and unique maximum weight matching `sec7MatchingMWM2` with
`σ₁ = 153 / 400`, `τ_P = 1 / 8`, `τ_Q = 53 / 400`, and `σ = 11 / 20`, for all
`1 ≤ p, q ≤ ∞`. -/
theorem exists_realApproxGcdPoly_mem_realPseudoGcdSet_witness
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ (σ₁ σ τ_P τ_Q : ℝ)
      (hM : (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ σ₁).IsMaximalMatchingSet
        (↑sec7MatchingMWM2 : Set (Sym2 (Fin 3 ⊕ Fin 2)))),
      0 < σ₁ ∧ σ₁ < σ ∧ 0 < τ_P ∧ 0 < τ_Q ∧
      sec7PolyP.1.Monic ∧ Squarefree sec7PolyP.1 ∧
      sec7PolyQ.1.Monic ∧ Squarefree sec7PolyQ.1 ∧
      IsSigmaSeparated sec7DisplayedVP σ₁ ∧ IsSigmaSeparated sec7DisplayedVQ σ₁ ∧
      complexRootPseudometric (piLpComplexMetric 7 p) sec7PolyP.toComplex
        (clusteredFamilyDegreeNPoly sec7DisplayedVP) ≤ τ_P ∧
      complexRootPseudometric (piLpComplexMetric 6 q) sec7PolyQ.toComplex
        (clusteredFamilyDegreeNPoly sec7DisplayedVQ) ≤ τ_Q ∧
      τ_P + σ₁ ≤ σ ∧ τ_Q + σ₁ ≤ σ ∧
      sec7MatchingMWM2.Nonempty ∧
      1 ≤ (realApproxGcdPoly sec7DisplayedVP sec7DisplayedVQ
        (((rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ σ₁).isMatchingFinset_def _).mpr
          hM.1)).natDegree ∧
      realApproxGcdPoly sec7DisplayedVP sec7DisplayedVQ
          (((rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ σ₁).isMatchingFinset_def _).mpr
            hM.1) ∈
        realPseudoGcdSet (piLpComplexMetric 7 p) (piLpComplexMetric 6 q)
          sec7PolyP sec7PolyQ σ := by
  have himP : ∀ a : Fin 3, (sec7DisplayedVP a).center.im = 0 := by
    intro a; fin_cases a <;> simp [sec7DisplayedVP]
  have himQ : ∀ b : Fin 2, (sec7DisplayedVQ b).center.im = 0 := by
    intro b; fin_cases b <;> simp [sec7DisplayedVQ]
  have hP := sec7PolyP_complexRootPseudometric_clustered_le p
  have hQ := sec7PolyQ_complexRootPseudometric_clustered_le q
  have hdeg := natDegree_sec7Displayed_realApproxGcdPoly
    (((rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (153 / 400)).isMatchingFinset_def _).mpr
      sec7MatchingMWM2_isMaximalMatchingSet_153_400.1)
  exact ⟨153 / 400, 11 / 20, 1 / 8, 53 / 400,
    sec7MatchingMWM2_isMaximalMatchingSet_153_400,
    by norm_num, by norm_num, by norm_num, by norm_num,
    DegreeNPoly.monic_ofProdLinear sec7RootsP, sec7PolyP_squarefree,
    DegreeNPoly.monic_ofProdLinear sec7RootsQ, sec7PolyQ_squarefree,
    sec7DisplayedVP_isSigmaSeparated_153_400, sec7DisplayedVQ_isSigmaSeparated_153_400,
    hP, hQ, by norm_num, by norm_num,
    ⟨s(.inl 1, .inr 0), by simp [sec7MatchingMWM2]⟩,
    by omega,
    realApproxGcdPoly_mem_realPseudoGcdSet sec7DisplayedVP sec7DisplayedVQ
      himP himQ (by norm_num)
      sec7DisplayedVP_isSigmaSeparated_153_400 sec7DisplayedVQ_isSigmaSeparated_153_400
      sec7MatchingMWM2_isMaximalMatchingSet_153_400 p q hP hQ (by norm_num) (by norm_num)⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`approxGcdPoly_mem_complexPseudoGcdSet` on the complexified Section 7 degree-`(7, 6)` squarefree
polynomials `sec7PolyP.toComplex`, `sec7PolyQ.toComplex`, displayed cluster families
`sec7DisplayedVP`, `sec7DisplayedVQ`, and unique maximum weight matching `sec7MatchingMWM2`
with `σ₁ = 153 / 400`, `τ_P = 1 / 8`, `τ_Q = 53 / 400`, and `σ = 11 / 20`, for all
`1 ≤ p, q ≤ ∞`. -/
theorem exists_approxGcdPoly_mem_complexPseudoGcdSet_witness
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ∃ (σ₁ σ τ_P τ_Q : ℝ)
      (hM : (rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ σ₁).IsMaximalMatchingSet
        (↑sec7MatchingMWM2 : Set (Sym2 (Fin 3 ⊕ Fin 2)))),
      0 < σ₁ ∧ σ₁ < σ ∧ 0 < τ_P ∧ 0 < τ_Q ∧
      sec7PolyP.toComplex.1.Monic ∧ Squarefree sec7PolyP.toComplex.1 ∧
      sec7PolyQ.toComplex.1.Monic ∧ Squarefree sec7PolyQ.toComplex.1 ∧
      IsSigmaSeparated sec7DisplayedVP σ₁ ∧ IsSigmaSeparated sec7DisplayedVQ σ₁ ∧
      complexRootPseudometric (piLpComplexMetric 7 p) sec7PolyP.toComplex
        (clusteredFamilyDegreeNPoly sec7DisplayedVP) ≤ τ_P ∧
      complexRootPseudometric (piLpComplexMetric 6 q) sec7PolyQ.toComplex
        (clusteredFamilyDegreeNPoly sec7DisplayedVQ) ≤ τ_Q ∧
      τ_P + σ₁ ≤ σ ∧ τ_Q + σ₁ ≤ σ ∧
      sec7MatchingMWM2.Nonempty ∧
      1 ≤ (approxGcdPoly sec7DisplayedVP sec7DisplayedVQ
        (((rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ σ₁).isMatchingFinset_def _).mpr
          hM.1)).natDegree ∧
      approxGcdPoly sec7DisplayedVP sec7DisplayedVQ
          (((rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ σ₁).isMatchingFinset_def _).mpr
            hM.1) ∈
        complexPseudoGcdSet (piLpComplexMetric 7 p) (piLpComplexMetric 6 q)
          sec7PolyP.toComplex sec7PolyQ.toComplex σ := by
  have hP := sec7PolyP_complexRootPseudometric_clustered_le p
  have hQ := sec7PolyQ_complexRootPseudometric_clustered_le q
  have hdeg := natDegree_sec7Displayed_approxGcdPoly
    (((rootMarriageGraph sec7DisplayedVP sec7DisplayedVQ (153 / 400)).isMatchingFinset_def _).mpr
      sec7MatchingMWM2_isMaximalMatchingSet_153_400.1)
  have hsfP : Squarefree sec7PolyP.toComplex.1 := by
    rw [DegreeNPoly.coe_toComplex]
    exact (Polynomial.separable_map (algebraMap ℝ ℂ)).mpr
      (separable_ofProdLinear_of_injective fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          simp only [sec7RootsP, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq] at hij ⊢ <;>
          norm_num at hij) |>.squarefree
  have hsfQ : Squarefree sec7PolyQ.toComplex.1 := by
    rw [DegreeNPoly.coe_toComplex]
    exact (Polynomial.separable_map (algebraMap ℝ ℂ)).mpr
      (separable_ofProdLinear_of_injective fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;>
          simp only [sec7RootsQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq] at hij ⊢ <;>
          norm_num at hij) |>.squarefree
  exact ⟨153 / 400, 11 / 20, 1 / 8, 53 / 400,
    sec7MatchingMWM2_isMaximalMatchingSet_153_400,
    by norm_num, by norm_num, by norm_num, by norm_num,
    (DegreeNPoly.monic_ofProdLinear sec7RootsP).map (algebraMap ℝ ℂ), hsfP,
    (DegreeNPoly.monic_ofProdLinear sec7RootsQ).map (algebraMap ℝ ℂ), hsfQ,
    sec7DisplayedVP_isSigmaSeparated_153_400, sec7DisplayedVQ_isSigmaSeparated_153_400,
    hP, hQ, by norm_num, by norm_num,
    ⟨s(.inl 1, .inr 0), by simp [sec7MatchingMWM2]⟩,
    by omega,
    approxGcdPoly_mem_complexPseudoGcdSet sec7DisplayedVP sec7DisplayedVQ (by norm_num)
      sec7DisplayedVP_isSigmaSeparated_153_400 sec7DisplayedVQ_isSigmaSeparated_153_400
      sec7MatchingMWM2_isMaximalMatchingSet_153_400 p q hP hQ (by norm_num) (by norm_num)⟩

end WorkedExample

end Papers.arxiv_2103_13949
