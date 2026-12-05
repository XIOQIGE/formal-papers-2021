module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander van der Grinten, Eugenio
   Angriman, Maria Predari, Henning Meyerhenke, "New Approximation Algorithms for Forest
   Closeness Centrality -- for Individual Vertices and Vertex Groups", arXiv:2101.06192,
   https://arxiv.org/abs/2101.06192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2101_06192.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness Threshold for Group Forest Closeness on 3-Regular Graphs (Section 5.1)

This module proves **Lemma 1** (`lemma:a-vc`, `main.tex:800-805`), the exact block-inversion /
Sherman–Morrison threshold for group forest farness and closeness on 3-regular graphs
(`main.tex:1328-1405`, used to establish **Theorem 2**, `thm:GFC-NP-hard`), and an explicit
counterexample on the connected 3-regular graph `K₃,₃` disproving the intermediate identity
Eq. (`eq:rowcol-relation`) (`main.tex:1347`) while proving Theorem 2 unconditionally via M-matrix
monotonicity (`shiftedLaplacianSub_mulVec_nonneg_imp`).

## Main definitions

- `shiftedSub`: the `(n - k) × (n - k)` matrix `A = L_{-S} + I` for an unweighted simple graph
  `H` and subset `S ⊆ V`.
- `cubicFarnessThreshold`: the exact vertex-cover farness threshold
  `t(n, k) = 4 / (3n + k) + (1 / 4 + 1 / (4(3n + k))) * (n - k)` (`main.tex:1329`).

## Main results

- `lemma1_trace_shiftedSub_inv`: **Lemma 1** (`lemma:a-vc`, `main.tex:800-805`): on any
  unweighted 3-regular graph `H`, `tr((L_{-S} + I)⁻¹) ≥ (n - k) / 4`, with equality iff `S` is a
  vertex cover of `H`.
- `counterexample_eq_rowcol_relation_k33`: explicit counterexample on connected 3-regular `K₃,₃`
  with `S = {0, 3, 4}` (`|S| = 3`) showing `(∑_ℓ A_{iℓ}) * (∑_ℓ A⁻¹_{ℓi}) = 15 / 14 ≠ 1`,
  refuting Eq. (`eq:rowcol-relation`) at `main.tex:1347`.
- `groupForestFarness_eq_block_trace`: exact block-inverse + Sherman–Morrison formula
  `ρ(S) = tr(A⁻¹) + (1 + ∑ r_i²) / (n - ∑ r_i)` where `r = A⁻¹ 1`.
- `cubic_groupForestFarness_ge_threshold`, `cubic_groupForestCloseness_le_threshold`,
  `cubic_exists_groupForestCloseness_ge_iff_vertexCover`: exact equivalence between existence of a
  vertex cover of size `k` in a 3-regular graph and attaining the closeness threshold `1 / t(n, k)`
  (`main.tex:794-796, 1329-1330`).
-/

public section

open Finset Matrix

namespace Papers.arxiv_2101_06192

section CubicThreshold

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `(n - k) × (n - k)` shifted Laplacian submatrix `A = L_{-S} + I` of an unweighted simple
graph `H` (`main.tex:803, 1332`). -/
noncomputable def shiftedSub (H : SimpleGraph V) (S : Finset V) :
    Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ :=
  (WeightedGraph.ofSimpleGraph H).laplacianSub S + (1 : Matrix _ _ ℝ)

/-- Entrywise formula for `shiftedSub H S`. -/
theorem shiftedSub_apply (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V)
    (x y : {v : V // v ∉ S}) :
    shiftedSub H S x y =
      if x = y then (H.degree x.1 : ℝ) + 1 else if H.Adj x.1 y.1 then -1 else 0 := by
  unfold shiftedSub
  rw [Matrix.add_apply, WeightedGraph.laplacianSub_apply, WeightedGraph.laplacian_apply,
    WeightedGraph.weightedDegree_ofSimpleGraph, WeightedGraph.ofSimpleGraph_weight,
    Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    simp only [hxy, hxy', ite_false, zero_sub, add_zero]
    split_ifs <;> ring

/-- `shiftedSub H S` is symmetric. -/
theorem isSymm_shiftedSub (H : SimpleGraph V) (S : Finset V) :
    (shiftedSub H S).IsSymm := by
  unfold shiftedSub
  exact ((WeightedGraph.ofSimpleGraph H).isSymm_laplacianSub S).add Matrix.isSymm_one

/-- `shiftedSub H S` is strictly positive definite. -/
theorem posDef_shiftedSub (H : SimpleGraph V) (S : Finset V) :
    (shiftedSub H S).PosDef := by
  unfold shiftedSub
  exact Matrix.PosDef.posSemidef_add
    ((WeightedGraph.ofSimpleGraph H).posSemidef_laplacianSub S) Matrix.PosDef.one

/-- `shiftedSub H S` is invertible. -/
theorem isUnit_shiftedSub (H : SimpleGraph V) (S : Finset V) :
    IsUnit (shiftedSub H S) :=
  (posDef_shiftedSub H S).isUnit

/-- M-matrix monotonicity for `shiftedSub H S`: `A u ≥ 0` implies `u ≥ 0`. -/
theorem shiftedSub_mulVec_nonneg_imp (H : SimpleGraph V) (S : Finset V)
    {u : {v : V // v ∉ S} → ℝ} (hu : ∀ x, 0 ≤ (shiftedSub H S *ᵥ u) x) :
    ∀ x, 0 ≤ u x := by
  have heq : shiftedSub H S =
      (1 : ℝ) • (WeightedGraph.ofSimpleGraph H).laplacianSub S +
        (1 : ℝ) • (1 : Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ) := by
    unfold shiftedSub; simp
  rw [heq] at hu
  exact (WeightedGraph.ofSimpleGraph H).shiftedLaplacianSub_mulVec_nonneg_imp S zero_le_one
    zero_lt_one hu

/-- Every entry of `(shiftedSub H S)⁻¹` is nonnegative. -/
theorem shiftedSub_inv_entry_nonneg (H : SimpleGraph V) (S : Finset V)
    (x y : {v : V // v ∉ S}) :
    0 ≤ (shiftedSub H S)⁻¹ x y := by
  let u : {v : V // v ∉ S} → ℝ := fun z ↦ (shiftedSub H S)⁻¹ z y
  have hu : ∀ z, 0 ≤ (shiftedSub H S *ᵥ u) z := by
    intro z
    have hmul : (shiftedSub H S *ᵥ u) z = (shiftedSub H S * (shiftedSub H S)⁻¹) z y := by
      rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [hmul,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (isUnit_shiftedSub H S)),
      Matrix.one_apply]
    split_ifs <;> norm_num
  exact shiftedSub_mulVec_nonneg_imp H S hu x

/-- `(shiftedSub H S)⁻¹` is symmetric. -/
theorem isSymm_shiftedSub_inv (H : SimpleGraph V) (S : Finset V) :
    ((shiftedSub H S)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_shiftedSub H S).eq]

private theorem card_subtype_notMem (S : Finset V) :
    Fintype.card {v : V // v ∉ S} = Fintype.card V - S.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- Diagonal entry of `(shiftedSub H S)⁻¹` on a 3-regular graph is at least `1 / 4`, with equality
iff `i` has no neighbors outside `S`. -/
theorem shiftedSub_inv_diag_ge_quarter {H : SimpleGraph V} [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 3) (S : Finset V) (i : {v : V // v ∉ S}) :
    (1 / 4 : ℝ) ≤ (shiftedSub H S)⁻¹ i i ∧
      ((shiftedSub H S)⁻¹ i i = 1 / 4 ↔ ∀ j : {v : V // v ∉ S}, ¬H.Adj i.1 j.1) := by
  set A := shiftedSub H S
  have hA_pd : A.PosDef := posDef_shiftedSub H S
  have hA_symm : A.IsSymm := isSymm_shiftedSub H S
  have hA_unit : IsUnit A := isUnit_shiftedSub H S
  have hAA : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (Matrix.isUnit_iff_isUnit_det A |>.mp hA_unit)
  have hAinv_symm : A⁻¹.IsSymm := isSymm_shiftedSub_inv H S
  have hAii : A i i = 4 := by
    dsimp only [A]
    rw [shiftedSub_apply]
    simp [hreg i.1]
    norm_num
  let e : {v : V // v ∉ S} → ℝ := Pi.single i 1
  let w : {v : V // v ∉ S} → ℝ := A⁻¹ *ᵥ e - (1 / 4 : ℝ) • e
  have hAw : A *ᵥ w = e - (1 / 4 : ℝ) • (A *ᵥ e) := by
    dsimp only [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  have hquad : w ⬝ᵥ (A *ᵥ w) = A⁻¹ i i - 1 / 4 := by
    rw [hAw]
    dsimp only [w]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have h1 : (A⁻¹ *ᵥ e) ⬝ᵥ e = A⁻¹ i i := by
      dsimp only [e]
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, dotProduct_single, mul_one,
        Matrix.col_apply]
    have h2 : (A⁻¹ *ᵥ e) ⬝ᵥ (A *ᵥ e) = 1 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_symm.eq, Matrix.mulVec_mulVec,
        hAA, Matrix.one_mulVec]
      dsimp only [e]
      simp [dotProduct_single]
    have h3 : e ⬝ᵥ e = 1 := by
      dsimp only [e]
      simp [dotProduct_single]
    have h4 : e ⬝ᵥ (A *ᵥ e) = 4 := by
      dsimp only [e]
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, single_dotProduct, one_mul,
        Matrix.col_apply, hAii]
    rw [h1, h2, h3, h4]
    ring
  have hnn : 0 ≤ w ⬝ᵥ (A *ᵥ w) := by
    simpa [star_trivial] using hA_pd.posSemidef.dotProduct_mulVec_nonneg w
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq j hadj
    have hw0 : w = 0 := by
      by_contra hwne
      have hpos : 0 < w ⬝ᵥ (A *ᵥ w) := by
        simpa [star_trivial] using hA_pd.dotProduct_mulVec_pos hwne
      linarith
    have hAw0 : A *ᵥ w = 0 := by rw [hw0, Matrix.mulVec_zero]
    rw [hAw] at hAw0
    have hj := congr_fun hAw0 j
    have hji : j ≠ i := fun h ↦ H.ne_of_adj hadj (congrArg Subtype.val h.symm)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul, Matrix.col_apply, Pi.single_apply, hji, ite_false] at hj
    have hAji : A j i = -1 := by
      dsimp only [A]
      rw [shiftedSub_apply]
      simp [hji, hadj.symm]
    rw [hAji] at hj
    norm_num at hj
  · intro hnadj
    have hAe : A *ᵥ e = (4 : ℝ) • e := by
      ext j
      simp only [e, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hji : j = i
      · subst hji; simp [hAii]
      · simp only [hji, ite_false, mul_zero]
        dsimp only [A]
        rw [shiftedSub_apply]
        have hnot : ¬H.Adj j.1 i.1 := fun h ↦ hnadj j h.symm
        simp [hji, hnot]
    have hAw0 : A *ᵥ w = 0 := by
      rw [hAw, hAe, smul_smul]
      norm_num
    rw [hAw0, dotProduct_zero] at hquad
    linarith

/-- **Lemma 1** (`lemma:a-vc`, `main.tex:800-805`): on any unweighted 3-regular simple graph `H`
and any vertex subset `S ⊆ V`, `tr((L_{-S} + I)⁻¹) ≥ (n - k) / 4`, with equality if and only if
`S` is a vertex cover of `H`. -/
theorem lemma1_trace_shiftedSub_inv {H : SimpleGraph V} [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 3) (S : Finset V) :
    ((Fintype.card V - S.card : ℕ) : ℝ) / 4 ≤ ((shiftedSub H S)⁻¹).trace ∧
      (((shiftedSub H S)⁻¹).trace = ((Fintype.card V - S.card : ℕ) : ℝ) / 4 ↔
        H.IsVertexCover (S : Set V)) := by
  have hcard : ((Fintype.card V - S.card : ℕ) : ℝ) / 4 =
      ∑ _i : {v : V // v ∉ S}, (1 / 4 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, card_subtype_notMem, nsmul_eq_mul]
    ring
  have hge : ∀ i : {v : V // v ∉ S}, (1 / 4 : ℝ) ≤ (shiftedSub H S)⁻¹ i i :=
    fun i ↦ (shiftedSub_inv_diag_ge_quarter hreg S i).1
  have htr_ge : ((Fintype.card V - S.card : ℕ) : ℝ) / 4 ≤ ((shiftedSub H S)⁻¹).trace := by
    rw [hcard]
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_le_sum fun i _ ↦ hge i
  refine ⟨htr_ge, ?_⟩
  rw [hcard]
  simp only [Matrix.trace, Matrix.diag_apply]
  have heq_iff : (∑ i : {v : V // v ∉ S}, (shiftedSub H S)⁻¹ i i =
      ∑ _i : {v : V // v ∉ S}, (1 / 4 : ℝ)) ↔
      ∀ i : {v : V // v ∉ S}, (shiftedSub H S)⁻¹ i i = 1 / 4 := by
    constructor
    · intro hsum i
      have h0 : ∑ j : {v : V // v ∉ S}, ((shiftedSub H S)⁻¹ j j - 1 / 4) = 0 := by
        rw [Finset.sum_sub_distrib, hsum, sub_self]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sub_nonneg.mpr (hge j))).mp h0
        i (Finset.mem_univ i)
      linarith
    · intro hall
      exact Finset.sum_congr rfl fun i _ ↦ hall i
  rw [heq_iff]
  constructor
  · intro hall u v huv
    by_contra hnot
    push Not at hnot
    exact ((shiftedSub_inv_diag_ge_quarter hreg S ⟨u, hnot.1⟩).2.mp (hall ⟨u, hnot.1⟩))
      ⟨v, hnot.2⟩ huv
  · intro hvc i
    exact (shiftedSub_inv_diag_ge_quarter hreg S i).2.mpr fun j hij ↦
      (hvc hij).elim i.2 j.2

/-- Row-sum bounds for `r = A⁻¹ *ᵥ 1` on any 3-regular graph: `1 / 4 ≤ r i ≤ 1` for every
`i ∈ V \ S`. Proved via M-matrix monotonicity (`shiftedSub_mulVec_nonneg_imp`), without the
flawed identity Eq. (`eq:rowcol-relation`) at `main.tex:1347`. -/
theorem shiftedSub_inv_mulVec_one_bounds {H : SimpleGraph V} [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 3) (S : Finset V) (i : {v : V // v ∉ S}) :
    (1 / 4 : ℝ) ≤ ((shiftedSub H S)⁻¹ *ᵥ (1 : {v : V // v ∉ S} → ℝ)) i ∧
      ((shiftedSub H S)⁻¹ *ᵥ (1 : {v : V // v ∉ S} → ℝ)) i ≤ 1 := by
  set A := shiftedSub H S
  have hAA : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (Matrix.isUnit_iff_isUnit_det A |>.mp (isUnit_shiftedSub H S))
  have hA1 : ∀ x : {v : V // v ∉ S},
      1 ≤ (A *ᵥ (1 : {v : V // v ∉ S} → ℝ)) x ∧ (A *ᵥ (1 : {v : V // v ∉ S} → ℝ)) x ≤ 4 := by
    intro x
    have hrow : (A *ᵥ (1 : {v : V // v ∉ S} → ℝ)) x =
        4 - ((Finset.univ.filter fun y : {v : V // v ∉ S} ↦ H.Adj x.1 y.1).card : ℝ) := by
      rw [Matrix.mulVec, dotProduct]
      simp only [Pi.one_apply, mul_one]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
      have hdiag : A x x = 4 := by
        dsimp only [A]
        rw [shiftedSub_apply]
        simp [hreg x.1]
        norm_num
      rw [hdiag]
      have hoff : ∑ y ∈ Finset.univ.erase x, A x y =
          -((Finset.univ.filter fun y : {v : V // v ∉ S} ↦ H.Adj x.1 y.1).card : ℝ) := by
        have h1 : ∑ y ∈ Finset.univ.erase x, A x y =
            ∑ y : {v : V // v ∉ S}, if H.Adj x.1 y.1 then (-1 : ℝ) else 0 := by
          rw [← Finset.add_sum_erase Finset.univ (fun y : {v : V // v ∉ S} ↦
            if H.Adj x.1 y.1 then (-1 : ℝ) else 0) (Finset.mem_univ x)]
          have hloop : ¬H.Adj x.1 x.1 := H.loopless.irrefl x.1
          simp only [hloop, ite_false, zero_add]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          dsimp only [A]
          rw [shiftedSub_apply]
          have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
          simp [hne]
        rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hoff]; ring
    have hcard_le : (Finset.univ.filter fun y : {v : V // v ∉ S} ↦ H.Adj x.1 y.1).card ≤ 3 := by
      have hinj : ((Finset.univ.filter fun y : {v : V // v ∉ S} ↦ H.Adj x.1 y.1).image
          Subtype.val).card ≤ (H.neighborFinset x.1).card := by
        refine Finset.card_le_card fun z hz ↦ ?_
        rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        exact (SimpleGraph.mem_neighborFinset H x.1 y.1).mpr (Finset.mem_filter.mp hy).2
      rw [Finset.card_image_of_injective _ Subtype.val_injective, ← SimpleGraph.degree,
        hreg x.1] at hinj
      exact hinj
    have hcard_le_R :
        ((Finset.univ.filter fun y : {v : V // v ∉ S} ↦ H.Adj x.1 y.1).card : ℝ) ≤ 3 := by
      exact_mod_cast hcard_le
    have hcard_nn :
        (0 : ℝ) ≤ ((Finset.univ.filter fun y : {v : V // v ∉ S} ↦ H.Adj x.1 y.1).card : ℝ) :=
      Nat.cast_nonneg _
    rw [hrow]
    exact ⟨by linarith, by linarith⟩
  constructor
  · have hmul : ∀ x,
        0 ≤ (A *ᵥ (A⁻¹ *ᵥ (1 : {v : V // v ∉ S} → ℝ) -
          (1 / 4 : ℝ) • (1 : {v : V // v ∉ S} → ℝ))) x := by
      intro x
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec,
        Pi.sub_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
      linarith [(hA1 x).2]
    have hres := shiftedSub_mulVec_nonneg_imp H S hmul i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hres
    linarith
  · have hmul : ∀ x,
        0 ≤ (A *ᵥ ((1 : {v : V // v ∉ S} → ℝ) - A⁻¹ *ᵥ (1 : {v : V // v ∉ S} → ℝ))) x := by
      intro x
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec, Pi.sub_apply,
        Pi.one_apply]
      linarith [(hA1 x).1]
    have hres := shiftedSub_mulVec_nonneg_imp H S hmul i
    simp only [Pi.sub_apply, Pi.one_apply] at hres
    linarith

/-- Equivalence splitting `{x : Option V // x ∉ S.image some}` into `Option {v : V // v ∉ S}`:
`none` is the universal pivot `u⋆` and `some i` is an original vertex outside `S`. -/
def optionNotMemEquiv (S : Finset V) :
    {x : Option V // x ∉ S.image some} ≃ Option {v : V // v ∉ S} where
  toFun x :=
    match hx : x.1 with
    | none => none
    | some v => some ⟨v, fun hv ↦ x.2 (hx ▸ Finset.mem_image_of_mem some hv)⟩
  invFun y :=
    match y with
    | none => ⟨none, by simp⟩
    | some v => ⟨some v.1, by simpa using v.2⟩
  left_inv x := by
    cases x with
    | mk x hx =>
      cases x with
      | none => rfl
      | some v => rfl
  right_inv y := by
    cases y with
    | none => rfl
    | some v => rfl

/-- **Exact block-inversion / Sherman–Morrison trace formula** (`main.tex:1351-1388`):
for any unweighted simple graph `H` and nonempty `S ⊆ V`, letting `A = shiftedSub H S` and
`r = A⁻¹ *ᵥ 1`, whenever `∑ i, r i < n` (in particular on every 3-regular graph),
`groupForestFarness (ofSimpleGraph H) 1 S = tr(A⁻¹) + (1 + ∑ i, (r i)²) / (n - ∑ i, r i)`. -/
theorem groupForestFarness_eq_block_trace {H : SimpleGraph V}
    {S : Finset V} (hS : S.Nonempty)
    (hd_pos : 0 < (Fintype.card V : ℝ) -
      ∑ i : {v : V // v ∉ S}, ((shiftedSub H S)⁻¹ *ᵥ (1 : {v : V // v ∉ S} → ℝ)) i) :
    let A := shiftedSub H S
    let r : {v : V // v ∉ S} → ℝ := A⁻¹ *ᵥ 1
    (WeightedGraph.ofSimpleGraph H).groupForestFarness 1 zero_le_one S =
      (A⁻¹).trace + (1 + ∑ i : {v : V // v ∉ S}, (r i) ^ 2) /
        ((Fintype.card V : ℝ) - ∑ i : {v : V // v ∉ S}, r i) := by
  intro A r
  set G := WeightedGraph.ofSimpleGraph H
  set n : ℝ := (Fintype.card V : ℝ)
  set d : ℝ := n - ∑ i : {v : V // v ∉ S}, r i
  have hA_unit : IsUnit A := isUnit_shiftedSub H S
  have hAA : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (Matrix.isUnit_iff_isUnit_det A |>.mp hA_unit)
  have hAr : A *ᵥ r = 1 := by
    dsimp only [r]
    rw [Matrix.mulVec_mulVec, hAA, Matrix.one_mulVec]
  have hsum_Ainv_row : ∀ i, ∑ j : {v : V // v ∉ S}, A⁻¹ i j = r i := fun i ↦ by
    simp [r, Matrix.mulVec, dotProduct]
  have hsum_Ainv_col : ∀ j, ∑ i : {v : V // v ∉ S}, A⁻¹ i j = r j := fun j ↦ by
    have hsym : ∀ i, A⁻¹ i j = A⁻¹ j i := fun i ↦ (isSymm_shiftedSub_inv H S).apply j i
    simp_rw [hsym]
    exact hsum_Ainv_row j
  let e := optionNotMemEquiv S
  let Qopt : Matrix (Option {v : V // v ∉ S}) (Option {v : V // v ∉ S}) ℝ :=
    Matrix.of fun x y ↦
      match x, y with
      | none, none => 1 / d
      | none, some j => r j / d
      | some i, none => r i / d
      | some i, some j => A⁻¹ i j + r i * r j / d
  let Q : Matrix {x : Option V // x ∉ S.image some} {x : Option V // x ∉ S.image some} ℝ :=
    Qopt.submatrix e e
  have hL_entry : ∀ a b : Option {v : V // v ∉ S},
      G.groupLaplacianSub 1 zero_le_one S (e.symm a) (e.symm b) =
        match a, b with
        | none, none => n
        | none, some _ => -1
        | some _, none => -1
        | some i, some j => A i j := by
    intro a b
    rw [WeightedGraph.groupLaplacianSub_eq, WeightedGraph.laplacianSub_apply]
    cases a <;> cases b
    · exact G.augmentedGraph_laplacian_none_none 1 zero_le_one
    · exact G.augmentedGraph_laplacian_none_some 1 zero_le_one _
    · exact G.augmentedGraph_laplacian_some_none 1 zero_le_one _
    · rename_i i j
      change (G.augmentedGraph 1 zero_le_one).laplacian (some i.1) (some j.1) = A i j
      rw [G.augmentedGraph_laplacian_some_some 1 zero_le_one i.1 j.1,
        WeightedGraph.shiftedLaplacian_eq]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.one_apply,
        A, shiftedSub, WeightedGraph.laplacianSub_apply, Subtype.ext_iff]
      rfl
  have hmul : G.groupLaplacianSub 1 zero_le_one S * Q = 1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum_eq : ∑ z : {x : Option V // x ∉ S.image some},
          G.groupLaplacianSub 1 zero_le_one S x z * Q z y =
        ∑ z : Option {v : V // v ∉ S},
          G.groupLaplacianSub 1 zero_le_one S (e.symm (e x)) (e.symm z) * Qopt z (e y) := by
      refine Fintype.sum_equiv e _ _ fun z ↦ ?_
      simp [Q]
    rw [hsum_eq, Fintype.sum_option]
    have hxy_iff : (x = y) ↔ (e x = e y) := e.injective.eq_iff.symm
    simp only [hxy_iff]
    cases hx : e x <;> cases hy : e y
    · simp only [hL_entry, Qopt, Matrix.of_apply, neg_one_mul, Finset.sum_neg_distrib,
        ← Finset.sum_div, ite_true]
      field_simp [hd_pos.ne']
      dsimp only [d]
      ring
    · rename_i j
      simp only [hL_entry, Qopt, Matrix.of_apply, neg_one_mul, Finset.sum_neg_distrib,
        Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hsum_Ainv_col j,
        reduceCtorEq, ite_false]
      field_simp [hd_pos.ne']
      dsimp only [d]
      ring
    · rename_i i
      have hAri : ∑ z : {v : V // v ∉ S}, A i z * r z = 1 := by
        simpa [Matrix.mulVec, dotProduct] using congr_fun hAr i
      simp only [hL_entry, Qopt, Matrix.of_apply, neg_one_mul, mul_div_assoc', ← Finset.sum_div,
        hAri, reduceCtorEq, ite_false]
      field_simp [hd_pos.ne']
      ring
    · rename_i i j
      have hAri : ∑ z : {v : V // v ∉ S}, A i z * r z = 1 := by
        simpa [Matrix.mulVec, dotProduct] using congr_fun hAr i
      have hAAij : ∑ z : {v : V // v ∉ S}, A i z * A⁻¹ z j = if i = j then 1 else 0 := by
        have h := congr_fun (congr_fun hAA i) j
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
      simp only [hL_entry, Qopt, Matrix.of_apply, neg_one_mul, mul_add, Finset.sum_add_distrib,
        hAAij, Option.some.injEq]
      have h2 : ∑ z : {v : V // v ∉ S}, A i z * (r z * r j / d) = r j / d := by
        have hfactor : ∀ z : {v : V // v ∉ S},
            A i z * (r z * r j / d) = (A i z * r z) * (r j / d) := fun z ↦ by ring
        simp_rw [hfactor, ← Finset.sum_mul, hAri, one_mul]
      rw [h2]
      ring
  have hunit := G.isUnit_groupLaplacianSub 1 zero_le_one hS
  have hQeq : (G.groupLaplacianSub 1 zero_le_one S)⁻¹ = Q := by
    calc
      (G.groupLaplacianSub 1 zero_le_one S)⁻¹
          = (G.groupLaplacianSub 1 zero_le_one S)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (G.groupLaplacianSub 1 zero_le_one S)⁻¹ *
            (G.groupLaplacianSub 1 zero_le_one S * Q) := by rw [hmul]
      _ = ((G.groupLaplacianSub 1 zero_le_one S)⁻¹ *
            G.groupLaplacianSub 1 zero_le_one S) * Q := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Q := by
            rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)]
      _ = Q := Matrix.one_mul _
  rw [WeightedGraph.groupForestFarness_eq_trace, hQeq]
  simp only [Matrix.trace, Matrix.diag_apply, Q, Matrix.submatrix_apply]
  rw [Fintype.sum_equiv e _ (fun y ↦ Qopt y y) (fun _ ↦ rfl), Fintype.sum_option]
  simp only [Qopt, Matrix.of_apply, Finset.sum_add_distrib, ← Finset.sum_div, sq]
  ring

/-- The exact 3-regular vertex-cover farness threshold (`main.tex:1329`):
`t(n, k) = 4 / (3n + k) + (1 / 4 + 1 / (4 (3n + k))) * (n - k)`. -/
noncomputable def cubicFarnessThreshold (n k : ℕ) : ℝ :=
  4 / (3 * (n : ℝ) + (k : ℝ)) +
    (1 / 4 + 1 / (4 * (3 * (n : ℝ) + (k : ℝ)))) * ((n : ℝ) - (k : ℝ))

/-- Exact rational form of `cubicFarnessThreshold n k`:
`t(n, k) = (16 + (3n + k + 1) * (n - k)) / (4 * (3n + k))`. -/
theorem cubicFarnessThreshold_eq_rat {n k : ℕ} (hkn : k ≤ n) (hpos : 0 < 3 * n + k) :
    cubicFarnessThreshold n k =
      ((16 + (3 * n + k + 1) * (n - k) : ℕ) : ℝ) / ((4 * (3 * n + k) : ℕ) : ℝ) := by
  have hden : (3 * (n : ℝ) + (k : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (3 * n + k : ℕ) := Nat.cast_pos.mpr hpos
    push_cast at this
    linarith
  have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
  unfold cubicFarnessThreshold
  push_cast
  rw [hsub]
  field_simp [hden]
  ring

/-- **Exact 3-regular farness threshold theorem** (`main.tex:1328-1330`):
for every unweighted 3-regular simple graph `H` on `n = |V|` vertices and every nonempty
`S ⊆ V` with `|S| = k ≥ 1`, `ρ(S) ≥ t(n, k)`, with equality if and only if `S` is a vertex cover
of `H`. -/
theorem cubic_groupForestFarness_ge_threshold {H : SimpleGraph V} [DecidableRel H.Adj]
    (hreg : ∀ v : V, H.degree v = 3) {S : Finset V} (hS : S.Nonempty) :
    cubicFarnessThreshold (Fintype.card V) S.card ≤
        (WeightedGraph.ofSimpleGraph H).groupForestFarness 1 zero_le_one S ∧
      ((WeightedGraph.ofSimpleGraph H).groupForestFarness 1 zero_le_one S =
          cubicFarnessThreshold (Fintype.card V) S.card ↔
        H.IsVertexCover (S : Set V)) := by
  set A := shiftedSub H S
  set r : {v : V // v ∉ S} → ℝ := A⁻¹ *ᵥ 1
  have hk_pos : 0 < S.card := Finset.card_pos.mpr hS
  have hk_le_n : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hcard_sub : ((Fintype.card V - S.card : ℕ) : ℝ) = (Fintype.card V : ℝ) - (S.card : ℝ) :=
    Nat.cast_sub hk_le_n
  have hr_bounds : ∀ i, (1 / 4 : ℝ) ≤ r i ∧ r i ≤ 1 := shiftedSub_inv_mulVec_one_bounds hreg S
  have hsum_r_le : ∑ i : {v : V // v ∉ S}, r i ≤ (Fintype.card V : ℝ) - (S.card : ℝ) := by
    calc
      ∑ i : {v : V // v ∉ S}, r i ≤ ∑ _i : {v : V // v ∉ S}, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (hr_bounds i).2
      _ = (Fintype.card V : ℝ) - (S.card : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, card_subtype_notMem, nsmul_eq_mul, mul_one,
          hcard_sub]
  have hd_pos : 0 < (Fintype.card V : ℝ) - ∑ i : {v : V // v ∉ S}, r i := by
    have : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hk_pos
    linarith
  have hsum_r_ge : ((Fintype.card V : ℝ) - (S.card : ℝ)) / 4 ≤ ∑ i : {v : V // v ∉ S}, r i := by
    calc
      ((Fintype.card V : ℝ) - (S.card : ℝ)) / 4 = ∑ _i : {v : V // v ∉ S}, (1 / 4 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, card_subtype_notMem, nsmul_eq_mul, hcard_sub]; ring
      _ ≤ ∑ i : {v : V // v ∉ S}, r i := Finset.sum_le_sum fun i _ ↦ (hr_bounds i).1
  have hsum_r2_ge :
      ((Fintype.card V : ℝ) - (S.card : ℝ)) / 16 ≤ ∑ i : {v : V // v ∉ S}, (r i) ^ 2 := by
    calc
      ((Fintype.card V : ℝ) - (S.card : ℝ)) / 16 = ∑ _i : {v : V // v ∉ S}, (1 / 16 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, card_subtype_notMem, nsmul_eq_mul, hcard_sub]; ring
      _ ≤ ∑ i : {v : V // v ∉ S}, (r i) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have := (hr_bounds i).1
        nlinarith
  have hd_le : (Fintype.card V : ℝ) - ∑ i : {v : V // v ∉ S}, r i ≤
      (3 * (Fintype.card V : ℝ) + (S.card : ℝ)) / 4 := by linarith
  have h3nk_pos : 0 < 3 * (Fintype.card V : ℝ) + (S.card : ℝ) := by
    have : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hk_pos
    have : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    linarith
  have hfrac_ge :
      4 / (3 * (Fintype.card V : ℝ) + (S.card : ℝ)) +
          (1 / (4 * (3 * (Fintype.card V : ℝ) + (S.card : ℝ)))) *
            ((Fintype.card V : ℝ) - (S.card : ℝ)) ≤
        (1 + ∑ i : {v : V // v ∉ S}, (r i) ^ 2) /
          ((Fintype.card V : ℝ) - ∑ i : {v : V // v ∉ S}, r i) := by
    have hnum_nn : 0 ≤ 1 + ((Fintype.card V : ℝ) - (S.card : ℝ)) / 16 := by
      have : (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hk_le_n
      linarith
    have h1 : (1 + ((Fintype.card V : ℝ) - (S.card : ℝ)) / 16) /
          ((3 * (Fintype.card V : ℝ) + (S.card : ℝ)) / 4) ≤
        (1 + ∑ i : {v : V // v ∉ S}, (r i) ^ 2) /
          ((Fintype.card V : ℝ) - ∑ i : {v : V // v ∉ S}, r i) := by
      calc
        (1 + ((Fintype.card V : ℝ) - (S.card : ℝ)) / 16) /
            ((3 * (Fintype.card V : ℝ) + (S.card : ℝ)) / 4)
            ≤ (1 + ((Fintype.card V : ℝ) - (S.card : ℝ)) / 16) /
                ((Fintype.card V : ℝ) - ∑ i : {v : V // v ∉ S}, r i) :=
              div_le_div_of_nonneg_left hnum_nn hd_pos hd_le
        _ ≤ (1 + ∑ i : {v : V // v ∉ S}, (r i) ^ 2) /
                ((Fintype.card V : ℝ) - ∑ i : {v : V // v ∉ S}, r i) :=
              div_le_div_of_nonneg_right (by linarith) hd_pos.le
    have hid : 4 / (3 * (Fintype.card V : ℝ) + (S.card : ℝ)) +
        (1 / (4 * (3 * (Fintype.card V : ℝ) + (S.card : ℝ)))) *
          ((Fintype.card V : ℝ) - (S.card : ℝ)) =
        (1 + ((Fintype.card V : ℝ) - (S.card : ℝ)) / 16) /
          ((3 * (Fintype.card V : ℝ) + (S.card : ℝ)) / 4) := by
      field_simp [h3nk_pos.ne']
      ring
    linarith
  have hblock : (WeightedGraph.ofSimpleGraph H).groupForestFarness 1 zero_le_one S =
      (A⁻¹).trace + (1 + ∑ i : {v : V // v ∉ S}, (r i) ^ 2) /
        ((Fintype.card V : ℝ) - ∑ i : {v : V // v ∉ S}, r i) :=
    groupForestFarness_eq_block_trace hS hd_pos
  have hlem1 := lemma1_trace_shiftedSub_inv hreg S
  have htr_ge : ((Fintype.card V : ℝ) - (S.card : ℝ)) / 4 ≤ (A⁻¹).trace := by
    rw [← hcard_sub]; exact hlem1.1
  have hthresh_split : cubicFarnessThreshold (Fintype.card V) S.card =
      ((Fintype.card V : ℝ) - (S.card : ℝ)) / 4 +
        (4 / (3 * (Fintype.card V : ℝ) + (S.card : ℝ)) +
          (1 / (4 * (3 * (Fintype.card V : ℝ) + (S.card : ℝ)))) *
            ((Fintype.card V : ℝ) - (S.card : ℝ))) := by
    unfold cubicFarnessThreshold; ring
  have hge_main : cubicFarnessThreshold (Fintype.card V) S.card ≤
      (WeightedGraph.ofSimpleGraph H).groupForestFarness 1 zero_le_one S := by
    rw [hblock, hthresh_split]
    exact add_le_add htr_ge hfrac_ge
  refine ⟨hge_main, ?_⟩
  constructor
  · intro heq
    rw [hblock, hthresh_split] at heq
    have htr_eq : (A⁻¹).trace = ((Fintype.card V - S.card : ℕ) : ℝ) / 4 := by
      rw [hcard_sub]; linarith
    exact hlem1.2.mp htr_eq
  · intro hvc
    have hA_eq : A = (4 : ℝ) • (1 : Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ) := by
      ext i j
      dsimp only [A]
      rw [shiftedSub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [hreg i.1]; norm_num
      · have hnadj : ¬H.Adj i.1 j.1 := fun hadj ↦ (hvc hadj).elim i.2 j.2
        simp [hij, hnadj]
    have hAinv_eq : A⁻¹ = (1 / 4 : ℝ) • (1 : Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ) := by
      have hmul : A * ((1 / 4 : ℝ) • (1 : Matrix _ _ ℝ)) = 1 := by
        rw [hA_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
        norm_num
      calc
        A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = A⁻¹ * (A * ((1 / 4 : ℝ) • 1)) := by rw [hmul]
        _ = (A⁻¹ * A) * ((1 / 4 : ℝ) • 1) := (Matrix.mul_assoc _ _ _).symm
        _ = (1 / 4 : ℝ) • 1 := by
              rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
                (isUnit_shiftedSub H S)), Matrix.one_mul]
    have hr_eq : ∀ i, r i = 1 / 4 := fun i ↦ by
      simp [r, hAinv_eq, Matrix.smul_mulVec, Matrix.one_mulVec]
    have htr_eq : (A⁻¹).trace = ((Fintype.card V : ℝ) - (S.card : ℝ)) / 4 := by
      rw [← hcard_sub]
      exact hlem1.2.mpr hvc
    have hsum_r_eq : ∑ i : {v : V // v ∉ S}, r i = ((Fintype.card V : ℝ) - (S.card : ℝ)) / 4 := by
      simp_rw [hr_eq]
      rw [Finset.sum_const, Finset.card_univ, card_subtype_notMem, nsmul_eq_mul, hcard_sub]
      ring
    have hsum_r2_eq : ∑ i : {v : V // v ∉ S}, (r i) ^ 2 =
        ((Fintype.card V : ℝ) - (S.card : ℝ)) / 16 := by
      simp_rw [hr_eq]
      rw [Finset.sum_const, Finset.card_univ, card_subtype_notMem, nsmul_eq_mul, hcard_sub]
      ring
    rw [hblock, htr_eq, hsum_r_eq, hsum_r2_eq, hthresh_split]
    have hden_eq : (Fintype.card V : ℝ) - ((Fintype.card V : ℝ) - (S.card : ℝ)) / 4 =
        (3 * (Fintype.card V : ℝ) + (S.card : ℝ)) / 4 := by ring
    rw [hden_eq]
    field_simp [h3nk_pos.ne']
    ring

/-- **Exact 3-regular closeness threshold equivalence** (`main.tex:794-796`):
for any 3-regular simple graph `H` on `n = |V|` vertices and `1 ≤ k ≤ n`, `H` has a vertex cover
of cardinality `k` if and only if there exists `S ⊆ V` of cardinality `k` whose group forest
closeness `f_1(S)` is at least the rational threshold
`(4 * (3n + k)) / (16 + (3n + k + 1) * (n - k))`. -/
theorem cubic_exists_groupForestCloseness_ge_iff_vertexCover {H : SimpleGraph V}
    [DecidableRel H.Adj] (hreg : ∀ v : V, H.degree v = 3) {k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card V) :
    (∃ S : Finset V, S.card = k ∧
      ((4 * (3 * Fintype.card V + k) : ℕ) : ℝ) /
        ((16 + (3 * Fintype.card V + k + 1) * (Fintype.card V - k) : ℕ) : ℝ) ≤
        (WeightedGraph.ofSimpleGraph H).groupForestCloseness 1 zero_le_one S) ↔
      ∃ S : Finset V, H.IsVertexCover (S : Set V) ∧ S.card = k := by
  have h3nk : 0 < 3 * Fintype.card V + k := by omega
  have hrat : cubicFarnessThreshold (Fintype.card V) k =
      ((16 + (3 * Fintype.card V + k + 1) * (Fintype.card V - k) : ℕ) : ℝ) /
        ((4 * (3 * Fintype.card V + k) : ℕ) : ℝ) :=
    cubicFarnessThreshold_eq_rat hkn h3nk
  have hnum_pos : (0 : ℝ) < ((16 + (3 * Fintype.card V + k + 1) * (Fintype.card V - k) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((4 * (3 * Fintype.card V + k) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < cubicFarnessThreshold (Fintype.card V) k := by
    rw [hrat]; exact div_pos hnum_pos hden_pos
  have hinv_t : 1 / cubicFarnessThreshold (Fintype.card V) k =
      ((4 * (3 * Fintype.card V + k) : ℕ) : ℝ) /
        ((16 + (3 * Fintype.card V + k + 1) * (Fintype.card V - k) : ℕ) : ℝ) := by
    rw [hrat, one_div_div]
  constructor
  · rintro ⟨S, hScard, hcl⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hfar_pos := (WeightedGraph.ofSimpleGraph H).groupForestFarness_pos 1 zero_le_one hSne
    rw [WeightedGraph.groupForestCloseness_eq, ← hinv_t, one_div_le_one_div ht_pos hfar_pos] at hcl
    have hth := cubic_groupForestFarness_ge_threshold hreg hSne
    rw [hScard] at hth
    have heq : (WeightedGraph.ofSimpleGraph H).groupForestFarness 1 zero_le_one S =
        cubicFarnessThreshold (Fintype.card V) k := le_antisymm hcl hth.1
    exact ⟨S, hth.2.mp heq, hScard⟩
  · rintro ⟨S, hvc, hScard⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hth := cubic_groupForestFarness_ge_threshold hreg hSne
    have heq : (WeightedGraph.ofSimpleGraph H).groupForestFarness 1 zero_le_one S =
        cubicFarnessThreshold (Fintype.card V) k := by
      rw [← hScard]; exact hth.2.mpr hvc
    refine ⟨S, hScard, ?_⟩
    rw [WeightedGraph.groupForestCloseness_eq, heq, hinv_t]

end CubicThreshold

/-! ### Explicit Counterexample on `K₃,₃` for Formalization Note 3 (`eq:rowcol-relation`) -/

/-- The complete bipartite graph `K₃,₃` on `Fin 6` (parts `{0, 1, 2}` and `{3, 4, 5}`): connected
and 3-regular. -/
def k33Graph : SimpleGraph (Fin 6) where
  Adj i j := (i.val < 3 ∧ 3 ≤ j.val) ∨ (3 ≤ i.val ∧ j.val < 3)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩
  loopless := ⟨fun i h ↦ by omega⟩

instance instDecidableRelK33 : DecidableRel k33Graph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i.val < 3 ∧ 3 ≤ j.val) ∨ (3 ≤ i.val ∧ j.val < 3)))

/-- `k33Graph` is 3-regular. -/
theorem k33Graph_regular (v : Fin 6) : k33Graph.degree v = 3 := by
  have h1 : ∀ u : Fin 6, u.val < 3 → k33Graph.neighborFinset u = {3, 4, 5} := by
    intro u hu
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [k33Graph, Finset.mem_insert, Finset.mem_singleton]
    fin_cases w <;> simp <;> omega
  have h2 : ∀ u : Fin 6, 3 ≤ u.val → k33Graph.neighborFinset u = {0, 1, 2} := by
    intro u hu
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [k33Graph, Finset.mem_insert, Finset.mem_singleton]
    fin_cases w <;> simp <;> omega
  rw [SimpleGraph.degree]
  by_cases hv : v.val < 3
  · rw [h1 v hv]; decide
  · rw [h2 v (by omega)]; decide

/-- `k33Graph` is connected. -/
theorem k33Graph_connected : k33Graph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hadj03 : k33Graph.Adj 0 3 := by simp [k33Graph]
  have h0 : ∀ w : Fin 6, k33Graph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact hadj03.reachable.trans (SimpleGraph.Adj.reachable (by simp [k33Graph]))
    · exact hadj03.reachable.trans (SimpleGraph.Adj.reachable (by simp [k33Graph]))
    · exact hadj03.reachable
    · exact SimpleGraph.Adj.reachable (by simp [k33Graph])
    · exact SimpleGraph.Adj.reachable (by simp [k33Graph])
  exact (h0 u).symm.trans (h0 v)

/-- **Counterexample for Eq. (`eq:rowcol-relation`) (`main.tex:1347`)**:
on the connected 3-regular graph `K₃,₃` with `S = {0, 3, 4}` (`|S| = 3 ≥ 1`), the induced subgraph
on `V \ S = {1, 2, 5}` is the path `P₃` (`1 - 5 - 2`), so `A = L_{-S} + I` has entries
`[[4, 0, -1], [0, 4, -1], [-1, -1, 4]]` (up to index order). At `i = 1 ∈ V \ S`:
- row sum `∑_ℓ A_{iℓ} = 3`,
- column sum `∑_ℓ A⁻¹_{ℓi} = 5 / 14`,
- product `(∑_ℓ A_{iℓ}) * (∑_ℓ A⁻¹_{ℓi}) = 15 / 14 ≠ 1`.
This refutes Eq. (`eq:rowcol-relation`), while Theorem 2 remains completely true via
`shiftedSub_inv_mulVec_one_bounds`. -/
theorem counterexample_eq_rowcol_relation_k33 :
    let S : Finset (Fin 6) := {0, 3, 4}
    let A := shiftedSub k33Graph S
    let i : {v : Fin 6 // v ∉ S} := ⟨1, by decide⟩
    (∀ v : Fin 6, k33Graph.degree v = 3) ∧
      k33Graph.Connected ∧
      S.card = 3 ∧
      (∑ j : {v : Fin 6 // v ∉ S}, A i j) = 3 ∧
      (∑ j : {v : Fin 6 // v ∉ S}, A⁻¹ j i) = 5 / 14 ∧
      (∑ j : {v : Fin 6 // v ∉ S}, A i j) * (∑ j : {v : Fin 6 // v ∉ S}, A⁻¹ j i) ≠ 1 := by
  intro S A i
  let v1 : {v : Fin 6 // v ∉ S} := ⟨1, by decide⟩
  let v2 : {v : Fin 6 // v ∉ S} := ⟨2, by decide⟩
  let v5 : {v : Fin 6 // v ∉ S} := ⟨5, by decide⟩
  have hcases : ∀ x : {v : Fin 6 // v ∉ S}, x = v1 ∨ x = v2 ∨ x = v5 := by
    rintro ⟨xv, hx⟩
    fin_cases xv <;> first | exact absurd hx (by decide) | simp [v1, v2, v5]
  have huniv : (Finset.univ : Finset {v : Fin 6 // v ∉ S}) = {v1, v2, v5} := by
    ext x; simp [hcases x]
  have hsum3 : ∀ f : {v : Fin 6 // v ∉ S} → ℝ,
      (∑ c : {v : Fin 6 // v ∉ S}, f c) = f v1 + f v2 + f v5 := by
    intro f
    have h12 : v1 ∉ ({v2, v5} : Finset _) := by decide
    have h25 : v2 ∉ ({v5} : Finset _) := by decide
    rw [huniv, Finset.sum_insert h12, Finset.sum_insert h25, Finset.sum_singleton]
    ring
  have hA_val :
      A v1 v1 = 4 ∧ A v1 v2 = 0 ∧ A v1 v5 = -1 ∧
      A v2 v1 = 0 ∧ A v2 v2 = 4 ∧ A v2 v5 = -1 ∧
      A v5 v1 = -1 ∧ A v5 v2 = -1 ∧ A v5 v5 = 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [A]; rw [shiftedSub_apply, k33Graph_regular]; simp [v1, v2, v5, k33Graph]) <;>
      norm_num
  let B : Matrix {v : Fin 6 // v ∉ S} {v : Fin 6 // v ∉ S} ℝ :=
    Matrix.of fun a b ↦
      if a.1 = 5 ∧ b.1 = 5 then 16 / 56
      else if a.1 = 5 ∨ b.1 = 5 then 4 / 56
      else if a = b then 15 / 56
      else 1 / 56
  have hB_val :
      B v1 v1 = 15 / 56 ∧ B v1 v2 = 1 / 56 ∧ B v1 v5 = 4 / 56 ∧
      B v2 v1 = 1 / 56 ∧ B v2 v2 = 15 / 56 ∧ B v2 v5 = 4 / 56 ∧
      B v5 v1 = 4 / 56 ∧ B v5 v2 = 4 / 56 ∧ B v5 v5 = 16 / 56 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [B, v1, v2, v5]
  have hAB : A * B = 1 := by
    ext a b
    rw [Matrix.mul_apply, hsum3, Matrix.one_apply]
    rcases hcases a with rfl | rfl | rfl <;> rcases hcases b with rfl | rfl | rfl <;>
      simp [v1, v2, v5, hA_val, hB_val] <;> norm_num
  have hAinv : A⁻¹ = B := by
    have hunit := isUnit_shiftedSub k33Graph S
    calc
      A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * B) := by rw [hAB]
      _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
      _ = B := by
            rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit),
              Matrix.one_mul]
  have hrow : (∑ j : {v : Fin 6 // v ∉ S}, A i j) = 3 := by
    rw [hsum3]
    change A v1 v1 + A v1 v2 + A v1 v5 = 3
    rw [hA_val.1, hA_val.2.1, hA_val.2.2.1]
    norm_num
  have hcol : (∑ j : {v : Fin 6 // v ∉ S}, A⁻¹ j i) = 5 / 14 := by
    rw [hAinv, hsum3]
    change B v1 v1 + B v2 v1 + B v5 v1 = 5 / 14
    rw [hB_val.1, hB_val.2.2.2.1, hB_val.2.2.2.2.2.2.1]
    norm_num
  refine ⟨k33Graph_regular, k33Graph_connected, by decide, hrow, hcol, ?_⟩
  rw [hrow, hcol]
  norm_num

end Papers.arxiv_2101_06192
