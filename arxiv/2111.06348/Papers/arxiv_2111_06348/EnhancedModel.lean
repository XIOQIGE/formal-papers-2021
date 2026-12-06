module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henrique Becker, Olinto Araujo, Luciana S.
   Buriol, "Enhanced Formulation for Guillotine 2D Cutting Problems", arXiv:2111.06348,
   https://arxiv.org/abs/2111.06348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06348.EnhancedCorrectness

import Papers.arxiv_2111_06348.PlateNormalization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Enhanced MILP Formulation for Guillotine 2D Cutting (`arXiv:2111.06348`, Section 4.1–4.2)

Formalization of Sections 4.1 (*The enhanced formulation*) and 4.2 (*The revised variable
enumeration*) of Henrique Becker, Olinto Araujo, and Luciana S. Buriol, *Enhanced Formulation for
Guillotine 2D Cutting Problems* (`arXiv:2111.06348`):

1. **Cut-child multiplicity `a^o_{qkj}` and source discrepancy (`revised_PPG2KP.tex:462`)**:
   - `childCount k j o q ∈ {0, 1, 2}` counts how many child plates of cutting plate `k` with
     orientation `o` at position `q` have dimensions `j`.
   - `erratum_binary_child_coeff_suboptimal`: `revised_PPG2KP.tex:462` defines `a^o_{qkj} ∈ {0, 1}`
     as a binary indicator, which undercounts symmetric midpoint cuts `q = d_o(k) / 2` that
     produce two identical copies of `j`; on a `10 × 4` plate with piece `(5, 4)` of profit `10`
     and demand `2`, the true optimal G2KP profit is `20` whereas the binary coefficient caps the
     MILP objective at `10`.
   - `childCount_eq_binaryChildCoeff_of_lt_half`: for strict first-half cuts `2 * q < k.dim o`,
     the two children have distinct dimensions, so `childCount k j o q = binaryChildCoeff k j o q`.
2. **Enhanced MILP formulation (`revised_PPG2KP.tex:471-480`, Eqs. (2)–(7))**:
   - `EnhancedMILPSolution`, `EnhancedMILPFeasible` (conservation eq. (3), original plate bound
     eq. (4), demand limits eq. (5), non-negative integer domains eqs. (6)–(7)), and
     `enhancedMILPObjective` (eq. (2)).
3. **Soundness, Completeness, and Optimality Equivalence**:
   - `enhancedMILP_sound`: every feasible MILP solution decodes into a valid, demand-valid
     `GuillotineTree` for `p₀` with matching total profit.
   - `enhancedMILP_complete_of_enhancedTree`, `enhancedMILP_complete`, and
     `enhancedMILP_complete_normalized`: every valid guillotine packing (both raw and on
     normalized plates) corresponds to a feasible enhanced MILP solution with the same profit.
   - `enhancedMILP_optimal_eq_optimalProfit`: the supremum of `enhancedMILPObjective` over all
     feasible enhanced MILP solutions equals `inst.optimalProfit`.

## Main declarations

- `Papers.arxiv_2111_06348.childCount`, `Papers.arxiv_2111_06348.binaryChildCoeff`
- `Papers.arxiv_2111_06348.erratum_binary_child_coeff_suboptimal`
- `Papers.arxiv_2111_06348.EnhancedMILPSolution`,
  `Papers.arxiv_2111_06348.EnhancedMILPFeasible`,
  `Papers.arxiv_2111_06348.enhancedMILPObjective`
- `Papers.arxiv_2111_06348.enhancedMILP_sound`
- `Papers.arxiv_2111_06348.enhancedReachablePlates`,
  `Papers.arxiv_2111_06348.enhancedMILP_complete_of_enhancedTree`,
  `Papers.arxiv_2111_06348.enhancedMILP_complete`,
  `Papers.arxiv_2111_06348.enhancedMILP_complete_normalized`
- `Papers.arxiv_2111_06348.enhancedMILP_optimal_eq_optimalProfit`

## Source correspondence

Corresponds to `revised_PPG2KP.tex` Sections 4.1–4.2:

- Parameter `a^o_{qkj}` (line 462): `childCount`, `binaryChildCoeff`,
  `erratum_binary_child_coeff_suboptimal`, `childCount_eq_binaryChildCoeff_of_lt_half`.
- Enhanced MILP model (lines 471–480, eqs. (2)–(7)): `EnhancedMILPSolution`,
  `EnhancedMILPFeasible`, `enhancedMILPObjective`.
- Variable enumeration & correctness (lines 488–530): `enhancedReachablePlates`,
  `enhancedMILP_sound`, `enhancedMILP_complete_of_enhancedTree`, `enhancedMILP_complete`,
  `enhancedMILP_complete_normalized`, `enhancedMILP_optimal_eq_optimalProfit`.

## Formalization Notes

- **Parameter `a^o_{qkj}` definition (`revised_PPG2KP.tex:462`)**: States `a^o_{qkj} = 1` if
  cutting plate `k` with orientation `o` at position `q` adds a plate `j` to the stock, and `0`
  otherwise (and writes `q ∈ Q_{jo}` instead of `q ∈ Q_{ko}`). When `q = d_o(k) / 2`, a single
  cut produces *two* identical child plates `j`, so `a^o_{qkj}` must be the multiplicity
  `childCount k j o q ∈ {0, 1, 2}` rather than a `{0, 1}` indicator. Formalized in
  `erratum_binary_child_coeff_suboptimal`.
-/

public section

namespace Papers.arxiv_2111_06348

open Optimization

/-! ### 1. Cut-Child Multiplicity `a^o_{qkj}` and Binary-Coefficient Erratum (`line 462`) -/

/-- Exact multiplicity `a^o_{qkj} ∈ {0, 1, 2}` of child plate `j` produced when cutting plate `k`
with orientation `o` at position `q` (`0` when `q` is not a strict interior cut of `k`). -/
def childCount (k j : Plate) (o : CutOrientation) (q : ℕ) : ℕ :=
  if h : 0 < q ∧ q < k.dim o then
    (if k.cutChild₁ o q h.1 = j then 1 else 0) +
      (if k.cutChild₂ o q h.2 = j then 1 else 0)
  else 0

/-- The `{0, 1}` binary indicator stated verbatim in `revised_PPG2KP.tex:462`. -/
def binaryChildCoeff (k j : Plate) (o : CutOrientation) (q : ℕ) : ℕ :=
  min 1 (childCount k j o q)

lemma childCount_def (k j : Plate) (o : CutOrientation) (q : ℕ) :
    childCount k j o q =
      if h : 0 < q ∧ q < k.dim o then
        (if k.cutChild₁ o q h.1 = j then 1 else 0) +
          (if k.cutChild₂ o q h.2 = j then 1 else 0)
      else 0 := by
  unfold childCount; rfl

lemma binaryChildCoeff_def (k j : Plate) (o : CutOrientation) (q : ℕ) :
    binaryChildCoeff k j o q = min 1 (childCount k j o q) := by
  unfold binaryChildCoeff; rfl

lemma childCount_le_two (k j : Plate) (o : CutOrientation) (q : ℕ) :
    childCount k j o q ≤ 2 := by
  rw [childCount_def]
  split_ifs <;> omega

lemma childCount_eq_zero_of_self (j : Plate) (o : CutOrientation) (q : ℕ) :
    childCount j j o q = 0 := by
  rw [childCount_def]
  split_ifs with h h1 h2 h2
  · exfalso
    have hlt := j.semiPerimeter_cutChild₁_lt o q h.1 h.2
    rw [h1] at hlt
    exact Nat.lt_irrefl _ hlt
  · exfalso
    have hlt := j.semiPerimeter_cutChild₁_lt o q h.1 h.2
    rw [h1] at hlt
    exact Nat.lt_irrefl _ hlt
  · exfalso
    have hlt := j.semiPerimeter_cutChild₂_lt o q h.1 h.2
    rw [h2] at hlt
    exact Nat.lt_irrefl _ hlt
  · rfl
  · rfl

/-- Away from exact midpoint cuts (`2 * q < k.dim o`), the two children have distinct dimensions
so `childCount` and `binaryChildCoeff` coincide. -/
theorem childCount_eq_binaryChildCoeff_of_lt_half {k j : Plate} {o : CutOrientation} {q : ℕ}
    (hhalf : 2 * q < k.dim o) :
    childCount k j o q = binaryChildCoeff k j o q := by
  rw [binaryChildCoeff_def, childCount_def]
  split_ifs with h h1 h2 h2
  · exfalso
    have hd1 : (k.cutChild₁ o q h.1).dim o = q := Plate.dim_cutChild₁_same k o q h.1
    have hd2 : (k.cutChild₂ o q h.2).dim o = k.dim o - q := Plate.dim_cutChild₂_same k o q h.2
    rw [h1] at hd1
    rw [h2] at hd2
    omega
  · simp
  · simp
  · simp
  · simp

/-- **Erratum (`revised_PPG2KP.tex:462`)**: With `a^o_{qkj} ∈ {0, 1}` (`binaryChildCoeff`), any
solution satisfying flow conservation (3)–(5) over sub-plates of a `10 × 4` original plate with a
single piece type `(5, 4)` of profit `10` and demand `2` has objective at most `10`, whereas the
true optimal G2KP profit is `20` (attained by a vertical midpoint cut at `q = 5`). -/
theorem erratum_binary_child_coeff_suboptimal :
    ∃ (inst : GuillotineProblem Unit),
      inst.originalPlate = ⟨10, 4, by decide, by decide⟩ ∧
      inst.optimalProfit = 20 ∧
      ∀ (plates : Finset Plate) (cutSet : Plate → CutOrientation → Finset ℕ)
        (x : Plate → CutOrientation → ℕ → ℕ) (e : Unit → Plate → ℕ),
        inst.originalPlate ∈ plates →
        (∀ j ∈ plates, j ≤ inst.originalPlate) →
        (∀ j o q, q ∈ cutSet j o → q ∈ inst.normalCuts j o) →
        (∀ j ∈ plates, j ≠ inst.originalPlate →
          ∑ o : CutOrientation, ∑ q ∈ cutSet j o, x j o q +
            ∑ i ∈ extractionPiecesForPlate inst j, e i j ≤
          ∑ k ∈ plates, ∑ o : CutOrientation, ∑ q ∈ cutSet k o,
            binaryChildCoeff k j o q * x k o q) →
        (∑ o : CutOrientation, ∑ q ∈ cutSet inst.originalPlate o, x inst.originalPlate o q +
          ∑ i ∈ extractionPiecesForPlate inst inst.originalPlate, e i inst.originalPlate ≤ 1) →
        (∀ i : Unit, ∑ j ∈ extractionPlatesForPiece inst plates i, e i j ≤
          (inst.pieces i).demand) →
        ∑ j ∈ plates, ∑ i ∈ extractionPiecesForPlate inst j, (inst.pieces i).profit * e i j ≤
          10 := by
  let pOrig : Plate := ⟨10, 4, by decide, by decide⟩
  let inst : GuillotineProblem Unit := {
    originalPlate := pOrig
    pieces := fun _ ↦ ⟨5, 4, 10, 2, by decide, by decide, by decide, by decide⟩
  }
  refine ⟨inst, rfl, ?_, ?_⟩
  · apply le_antisymm
    · rw [GuillotineProblem.optimalProfit_def]
      rcases inst.exists_optimal_packing inst.originalPlate with ⟨t, hpack, hprof⟩
      rw [← hprof]
      have hdem := (GuillotineTree.isPackingOf_iff.mp hpack).2
      have hc : t.extractedPieces.count () ≤ 2 :=
        GuillotineTree.isDemandValid_iff_count.mp hdem ()
      calc t.totalProfit inst
          = t.extractedPieces.count () * 10 := by
            rw [GuillotineTree.totalProfit_eq_sum_count]
            simp [inst]
        _ ≤ 2 * 10 := Nat.mul_le_mul_right 10 hc
        _ = 20 := rfl
    · let tOpt : GuillotineTree Unit := .cut .vertical 5 (.extract ()) (.extract ())
      have hval : tOpt.ValidFor inst pOrig := by
        rw [GuillotineTree.validFor_cut_iff]
        have hlt5 : 5 < pOrig.dim .vertical := by
          simp only [pOrig, Plate.dim_vertical]; decide
        refine ⟨by decide, hlt5, ?_, ?_⟩
        · refine (GuillotineTree.validFor_extract inst _ ()).mpr
            (GuillotineProblem.fitsPlate_iff.mpr ⟨?_, ?_⟩) <;>
          · simp only [inst, pOrig, Plate.cutChild₁_def, Plate.length_withDim_vertical,
              Plate.width_withDim_vertical]; decide
        · refine (GuillotineTree.validFor_extract inst _ ()).mpr
            (GuillotineProblem.fitsPlate_iff.mpr ⟨?_, ?_⟩) <;>
          · simp only [inst, pOrig, Plate.cutChild₂_def, Plate.dim_vertical,
              Plate.length_withDim_vertical, Plate.width_withDim_vertical]; decide
      have hdem : tOpt.IsDemandValid inst := by
        rw [GuillotineTree.isDemandValid_iff_count]
        intro u; cases u
        simp [tOpt, inst]
      have hprof : tOpt.totalProfit inst = 20 := by
        simp [tOpt, GuillotineTree.totalProfit_cut, GuillotineTree.totalProfit_extract, inst]
      rw [← hprof, GuillotineProblem.optimalProfit_def]
      exact inst.totalProfit_le_optimalPlateProfit
        (GuillotineTree.isPackingOf_iff.mpr ⟨hval, hdem⟩)
  · intro plates cutSet x e horig hsub_plates hcut hcons h0 _hdem
    have hnot_ext_orig : () ∉ extractionPiecesForPlate inst pOrig := by
      rw [mem_extractionPiecesForPlate_iff, isExtractionPair_iff]
      rintro ⟨_, hno⟩
      exact hno (canFitExtraPiece_iff.mpr ⟨(), Or.inl ⟨by decide, by decide⟩⟩)
    have hsum_orig : ∑ o : CutOrientation, ∑ q ∈ cutSet pOrig o, x pOrig o q ≤ 1 := by
      have h0' : ∑ o : CutOrientation, ∑ q ∈ cutSet pOrig o, x pOrig o q +
          ∑ i ∈ extractionPiecesForPlate inst pOrig, e i pOrig ≤ 1 := h0
      have he0 : ∑ i ∈ extractionPiecesForPlate inst pOrig, e i pOrig = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        cases i
        exact absurd hi hnot_ext_orig
      omega
    have hnormal_spec : ∀ m ∈ plates, ∀ o q, q ∈ cutSet m o →
        o = .vertical ∧ q = 5 ∧ 6 ≤ m.length := by
      intro m hm o q hq
      have hmle := (Plate.le_def _ _).mp (hsub_plates m hm)
      have hnorm := GuillotineProblem.mem_normalCuts_iff.mp (hcut m o q hq)
      rcases GuillotineProblem.isNormalSum_iff.mp hnorm.2.2 with ⟨c, hzero, _, hsum⟩
      have hpos : 0 < c () := by
        by_contra hc0
        have hc0' : c () = 0 := by omega
        simp [hc0'] at hsum
        omega
      have hmem0 : () ∈ inst.fittingPieces m := by
        by_contra hnot
        have := hzero () hnot
        omega
      have hfp_eq : inst.fittingPieces m = {()} := by
        ext x; cases x; simp [hmem0]
      rw [hfp_eq, Finset.sum_singleton] at hsum
      cases o with
      | vertical =>
        simp only [PieceSpec.dim_vertical, inst] at hsum
        have hlt : q < m.length := by simpa using hnorm.2.1
        have hml : m.length ≤ 10 := hmle.1
        refine ⟨rfl, ?_, ?_⟩ <;> omega
      | horizontal =>
        simp only [PieceSpec.dim_horizontal, inst] at hsum
        have hlt : q < m.width := by simpa using hnorm.2.1
        have hmw : m.width ≤ 4 := hmle.2
        omega
    have hx_other_zero : ∀ k ∈ plates, k ≠ pOrig →
        ∑ o : CutOrientation, ∑ q ∈ cutSet k o, x k o q = 0 := by
      intro k hk hne
      by_cases hlen5 : k.length ≤ 5
      · refine Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun q hq ↦ ?_
        have hspec := hnormal_spec k hk o q hq
        omega
      · have hzero_in : ∀ m ∈ plates, ∀ o q, q ∈ cutSet m o →
            binaryChildCoeff m k o q = 0 := by
          intro m hm o q hq
          rcases hnormal_spec m hm o q hq with ⟨rfl, rfl, _⟩
          have hml : m.length ≤ 10 := ((Plate.le_def _ _).mp (hsub_plates m hm)).1
          rw [binaryChildCoeff_def, childCount_def]
          split_ifs with h h1 h2 h2
          · exfalso
            have hl1 : (m.cutChild₁ .vertical 5 h.1).length = 5 := by
              simpa using Plate.dim_cutChild₁_same m .vertical 5 h.1
            rw [h1] at hl1
            omega
          · exfalso
            have hl1 : (m.cutChild₁ .vertical 5 h.1).length = 5 := by
              simpa using Plate.dim_cutChild₁_same m .vertical 5 h.1
            rw [h1] at hl1
            omega
          · exfalso
            have hl2 : (m.cutChild₂ .vertical 5 h.2).length = m.length - 5 := by
              simpa using Plate.dim_cutChild₂_same m .vertical 5 h.2
            rw [h2] at hl2
            omega
          · rfl
          · rfl
        have hc := hcons k hk hne
        have hrhs : ∑ m ∈ plates, ∑ o : CutOrientation, ∑ q ∈ cutSet m o,
            binaryChildCoeff m k o q * x m o q = 0 := by
          refine Finset.sum_eq_zero fun m hm ↦ Finset.sum_eq_zero fun o _ ↦
            Finset.sum_eq_zero fun q hq ↦ ?_
          simp [hzero_in m hm o q hq]
        omega
    have hterm_le : ∀ j ∈ plates,
        ∑ i ∈ extractionPiecesForPlate inst j, (inst.pieces i).profit * e i j ≤
          10 * ∑ o : CutOrientation, ∑ q ∈ cutSet pOrig o,
            binaryChildCoeff pOrig j o q * x pOrig o q := by
      intro j hj
      by_cases hjp : j = pOrig
      · subst hjp
        have he0 : ∑ i ∈ extractionPiecesForPlate inst pOrig, (inst.pieces i).profit * e i pOrig =
            0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          cases i
          exact absurd hi hnot_ext_orig
        omega
      · have h1 := hcons j hj hjp
        have hinner : ∀ i ∈ extractionPiecesForPlate inst j,
            (inst.pieces i).profit * e i j = 10 * e i j := by
          intro i _; cases i; rfl
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
        have hrhs : ∑ k ∈ plates, ∑ o : CutOrientation, ∑ q ∈ cutSet k o,
            binaryChildCoeff k j o q * x k o q =
            ∑ o : CutOrientation, ∑ q ∈ cutSet pOrig o,
              binaryChildCoeff pOrig j o q * x pOrig o q := by
          refine Finset.sum_eq_single pOrig ?_ (fun h ↦ absurd horig h)
          intro k hk hne
          have hkx := hx_other_zero k hk hne
          refine Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun q hq ↦ ?_
          have h0_inner := (Finset.sum_eq_zero_iff.mp hkx) o (Finset.mem_univ o)
          have h0_val := (Finset.sum_eq_zero_iff.mp h0_inner) q hq
          simp [h0_val]
        rw [hrhs] at h1
        omega
    have hbin_sum_le : ∀ o, ∀ q ∈ cutSet pOrig o,
        ∑ j ∈ plates, binaryChildCoeff pOrig j o q ≤ 1 := by
      intro o q hq
      rcases hnormal_spec pOrig horig o q hq with ⟨rfl, rfl, _⟩
      let pHalf : Plate := ⟨5, 4, by decide, by decide⟩
      have hother_zero : ∀ j ∈ plates, j ≠ pHalf → binaryChildCoeff pOrig j .vertical 5 = 0 := by
        intro j _ hjne
        rw [binaryChildCoeff_def, childCount_def]
        split_ifs with h h1 h2 h2
        · exfalso
          apply hjne
          rw [← h1]
          ext <;> simp [Plate.cutChild₁_def, pOrig, pHalf]
        · exfalso
          apply hjne
          rw [← h1]
          ext <;> simp [Plate.cutChild₁_def, pOrig, pHalf]
        · exfalso
          apply hjne
          rw [← h2]
          ext <;> simp [Plate.cutChild₂_def, pOrig, pHalf]
        · rfl
        · rfl
      by_cases hmem : pHalf ∈ plates
      · rw [Finset.sum_eq_single pHalf hother_zero (fun h ↦ absurd hmem h)]
        exact Nat.min_le_left _ _
      · rw [Finset.sum_eq_zero (fun j hj ↦ hother_zero j hj (fun h ↦ hmem (h ▸ hj)))]
        exact Nat.zero_le 1
    calc ∑ j ∈ plates, ∑ i ∈ extractionPiecesForPlate inst j, (inst.pieces i).profit * e i j
        ≤ ∑ j ∈ plates, 10 * ∑ o : CutOrientation, ∑ q ∈ cutSet pOrig o,
            binaryChildCoeff pOrig j o q * x pOrig o q :=
          Finset.sum_le_sum hterm_le
      _ = 10 * ∑ o : CutOrientation, ∑ q ∈ cutSet pOrig o,
            (∑ j ∈ plates, binaryChildCoeff pOrig j o q) * x pOrig o q := by
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun o _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_mul]
      _ ≤ 10 * ∑ o : CutOrientation, ∑ q ∈ cutSet pOrig o, 1 * x pOrig o q := by
          refine Nat.mul_le_mul_left 10 ?_
          refine Finset.sum_le_sum fun o _ ↦ Finset.sum_le_sum fun q hq ↦ ?_
          exact Nat.mul_le_mul_right _ (hbin_sum_le o q hq)
      _ ≤ 10 * 1 := by
          simpa using Nat.mul_le_mul_left 10 hsum_orig
      _ = 10 := rfl

/-! ### 2. Enhanced MILP Formulation (`revised_PPG2KP.tex:471-480`, Eqs. (2)–(7)) -/

/-- Integer decision-variable assignment `(x^o_{qj}, e_{ij}) ∈ ℕ⁰` for the enhanced formulation
(`revised_PPG2KP.tex:467`, Eqs. (6)–(7)). -/
structure EnhancedMILPSolution (ι : Type*) where
  /-- `x j o q`: number of times plate `j` is cut with orientation `o` at position `q`. -/
  x : Plate → CutOrientation → ℕ → ℕ
  /-- `e i j`: number of pieces of type `i` extracted from plates of type `j`. -/
  e : ι → Plate → ℕ

/-- Total outflow (cuts + extractions) from plate `j` (left-hand side of Eqs. (3)–(4)). -/
noncomputable def milpOutflow {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (cutSet : Plate → CutOrientation → Finset ℕ) (sol : EnhancedMILPSolution ι)
    (j : Plate) : ℕ :=
  ∑ o : CutOrientation, ∑ q ∈ cutSet j o, sol.x j o q +
    ∑ i ∈ extractionPiecesForPlate inst j, sol.e i j

lemma milpOutflow_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (cutSet : Plate → CutOrientation → Finset ℕ) (sol : EnhancedMILPSolution ι)
    (j : Plate) :
    milpOutflow inst cutSet sol j =
      ∑ o : CutOrientation, ∑ q ∈ cutSet j o, sol.x j o q +
        ∑ i ∈ extractionPiecesForPlate inst j, sol.e i j := by
  unfold milpOutflow; cases sol; rfl

/-- Total inflow of plate `j` generated by cuts across `plates` (right-hand side of Eq. (3)). -/
def milpInflow {ι : Type*} (plates : Finset Plate)
    (cutSet : Plate → CutOrientation → Finset ℕ) (sol : EnhancedMILPSolution ι)
    (j : Plate) : ℕ :=
  ∑ k ∈ plates, ∑ o : CutOrientation, ∑ q ∈ cutSet k o,
    childCount k j o q * sol.x k o q

lemma milpInflow_def {ι : Type*} (plates : Finset Plate)
    (cutSet : Plate → CutOrientation → Finset ℕ) (sol : EnhancedMILPSolution ι)
    (j : Plate) :
    milpInflow plates cutSet sol j =
      ∑ k ∈ plates, ∑ o : CutOrientation, ∑ q ∈ cutSet k o,
        childCount k j o q * sol.x k o q := by
  unfold milpInflow; cases sol; rfl

/-- Objective function `∑_{(i, j) ∈ E} p_i e_{ij}` of the enhanced formulation (Eq. (2)). -/
noncomputable def enhancedMILPObjective {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (plates : Finset Plate) (sol : EnhancedMILPSolution ι) : ℕ :=
  ∑ j ∈ plates, ∑ i ∈ extractionPiecesForPlate inst j, (inst.pieces i).profit * sol.e i j

lemma enhancedMILPObjective_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (plates : Finset Plate) (sol : EnhancedMILPSolution ι) :
    enhancedMILPObjective inst plates sol =
      ∑ j ∈ plates, ∑ i ∈ extractionPiecesForPlate inst j, (inst.pieces i).profit * sol.e i j := by
  unfold enhancedMILPObjective; rfl

/-- Feasibility of `sol` for the enhanced MILP formulation over enumerated plate set `plates`,
root plate `p₀`, and cut sets `cutSet` (Eqs. (3)–(7), supported on the enumerated variables). -/
def EnhancedMILPFeasible {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (plates : Finset Plate) (p₀ : Plate) (cutSet : Plate → CutOrientation → Finset ℕ)
    (sol : EnhancedMILPSolution ι) : Prop :=
  (∀ j o q, (j ∉ plates ∨ q ∉ cutSet j o) → sol.x j o q = 0) ∧
  (∀ i j, (j ∉ plates ∨ ¬ IsExtractionPair inst i j) → sol.e i j = 0) ∧
  (∀ j ∈ plates, j ≠ p₀ →
    milpOutflow inst cutSet sol j ≤ milpInflow plates cutSet sol j) ∧
  milpOutflow inst cutSet sol p₀ ≤ 1 ∧
  ∀ i : ι, ∑ j ∈ extractionPlatesForPiece inst plates i, sol.e i j ≤ (inst.pieces i).demand

lemma enhancedMILPFeasible_def {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (plates : Finset Plate) (p₀ : Plate) (cutSet : Plate → CutOrientation → Finset ℕ)
    (sol : EnhancedMILPSolution ι) :
    EnhancedMILPFeasible inst plates p₀ cutSet sol =
      ((∀ j o q, (j ∉ plates ∨ q ∉ cutSet j o) → sol.x j o q = 0) ∧
        (∀ i j, (j ∉ plates ∨ ¬ IsExtractionPair inst i j) → sol.e i j = 0) ∧
        (∀ j ∈ plates, j ≠ p₀ →
          milpOutflow inst cutSet sol j ≤ milpInflow plates cutSet sol j) ∧
        milpOutflow inst cutSet sol p₀ ≤ 1 ∧
        ∀ i : ι, ∑ j ∈ extractionPlatesForPiece inst plates i, sol.e i j ≤
          (inst.pieces i).demand) := by
  unfold EnhancedMILPFeasible; rfl

lemma enhancedMILPFeasible_iff {ι : Type*} [Fintype ι] {inst : GuillotineProblem ι}
    {plates : Finset Plate} {p₀ : Plate} {cutSet : Plate → CutOrientation → Finset ℕ}
    {sol : EnhancedMILPSolution ι} :
    EnhancedMILPFeasible inst plates p₀ cutSet sol ↔
      (∀ j o q, (j ∉ plates ∨ q ∉ cutSet j o) → sol.x j o q = 0) ∧
      (∀ i j, (j ∉ plates ∨ ¬ IsExtractionPair inst i j) → sol.e i j = 0) ∧
      (∀ j ∈ plates, j ≠ p₀ →
        milpOutflow inst cutSet sol j ≤ milpInflow plates cutSet sol j) ∧
      milpOutflow inst cutSet sol p₀ ≤ 1 ∧
      ∀ i : ι, ∑ j ∈ extractionPlatesForPiece inst plates i, sol.e i j ≤
        (inst.pieces i).demand := by
  rw [enhancedMILPFeasible_def]

/-! ### 3. Soundness of the Enhanced MILP (`enhancedMILP_sound`) -/

/-- Total number of cut operations across `plates` and `cutSet`. -/
private def totalCutVars {ι : Type*} (plates : Finset Plate)
    (cutSet : Plate → CutOrientation → Finset ℕ) (sol : EnhancedMILPSolution ι) : ℕ :=
  ∑ k ∈ plates, ∑ o : CutOrientation, ∑ q ∈ cutSet k o, sol.x k o q

private lemma totalCutVars_dec {ι : Type*}
    (plates : Finset Plate) (cutSet : Plate → CutOrientation → Finset ℕ)
    (sol : EnhancedMILPSolution ι) {j : Plate} {o : CutOrientation} {q : ℕ}
    (hj : j ∈ plates) (hq : q ∈ cutSet j o) (hpos : 1 ≤ sol.x j o q) :
    let sol₁ : EnhancedMILPSolution ι := {
      x := fun k o' q' ↦ if k = j ∧ o' = o ∧ q' = q then sol.x j o q - 1 else sol.x k o' q'
      e := sol.e
    }
    totalCutVars plates cutSet sol₁ + 1 = totalCutVars plates cutSet sol := by
  intro sol₁
  unfold totalCutVars
  have h1 : ∀ k ∈ plates,
      (∑ o' : CutOrientation, ∑ q' ∈ cutSet k o', sol₁.x k o' q') +
        (if k = j then 1 else 0) =
      ∑ o' : CutOrientation, ∑ q' ∈ cutSet k o', sol.x k o' q' := by
    intro k _
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte]
      have h2 : ∀ o' : CutOrientation,
          (∑ q' ∈ cutSet k o', sol₁.x k o' q') + (if o' = o then 1 else 0) =
            ∑ q' ∈ cutSet k o', sol.x k o' q' := by
        intro o'
        by_cases hoo : o' = o
        · subst hoo
          simp only [↓reduceIte]
          have h3 : ∀ q' ∈ cutSet k o',
              sol₁.x k o' q' + (if q' = q then 1 else 0) = sol.x k o' q' := by
            intro q' _
            by_cases hqq : q' = q
            · subst hqq
              dsimp [sol₁]
              simp only [and_self, ↓reduceIte]
              omega
            · dsimp [sol₁]
              simp only [hqq, and_false, ↓reduceIte, add_zero]
          rw [← Finset.sum_congr rfl h3, Finset.sum_add_distrib]
          simp [hq]
        · simp [sol₁, hoo]
      rw [← Finset.sum_congr rfl (fun o' _ ↦ h2 o'), Finset.sum_add_distrib]
      simp
    · simp [sol₁, hkj]
  rw [← Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  simp [hj]

private lemma peel_waste_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : GuillotineProblem ι) (plates : Finset Plate)
    (cutSet : Plate → CutOrientation → Finset ℕ)
    (sol : EnhancedMILPSolution ι) (avail : Plate → ℕ) (j : Plate)
    (hbal : ∀ m ∈ plates, milpOutflow inst cutSet sol m ≤ milpInflow plates cutSet sol m + avail m)
    (hav : 1 ≤ avail j)
    (hstep : j ∈ plates → milpOutflow inst cutSet sol j ≤ milpInflow plates cutSet sol j) :
    ∃ (t : GuillotineTree ι) (sol' : EnhancedMILPSolution ι) (avail' : Plate → ℕ),
      t.ValidFor inst j ∧
      totalCutVars plates cutSet sol' ≤ totalCutVars plates cutSet sol ∧
      (∀ i m, sol'.e i m ≤ sol.e i m) ∧
      (∀ m ∈ plates,
        milpOutflow inst cutSet sol' m ≤ milpInflow plates cutSet sol' m + avail' m) ∧
      (∀ m, avail' m = avail m - (if m = j then 1 else 0)) ∧
      (∀ i : ι,
        t.extractedPieces.count i + ∑ m ∈ plates, sol'.e i m = ∑ m ∈ plates, sol.e i m) := by
  let avail' : Plate → ℕ := fun m ↦ if m = j then avail j - 1 else avail m
  refine ⟨.waste, sol, avail', (GuillotineTree.validFor_waste inst j).mpr trivial,
    le_rfl, fun _ _ ↦ le_rfl, ?_, ?_, ?_⟩
  · intro m hm
    by_cases hmj : m = j
    · subst hmj
      have hs := hstep hm
      dsimp [avail']; simp only [↓reduceIte]; omega
    · dsimp [avail']; simp only [hmj, ↓reduceIte]; exact hbal m hm
  · intro m
    dsimp [avail']
    split_ifs with hmj
    · subst hmj; omega
    · omega
  · intro i'; simp

private lemma peel_extract_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : GuillotineProblem ι) (plates : Finset Plate)
    (cutSet : Plate → CutOrientation → Finset ℕ)
    (sol : EnhancedMILPSolution ι) (avail : Plate → ℕ) (j : Plate)
    (hj : j ∈ plates) {i : ι}
    (hi_mem : i ∈ extractionPiecesForPlate inst j) (hi_pos : 1 ≤ sol.e i j)
    (hbal : ∀ m ∈ plates, milpOutflow inst cutSet sol m ≤ milpInflow plates cutSet sol m + avail m)
    (hav : 1 ≤ avail j) :
    ∃ (t : GuillotineTree ι) (sol' : EnhancedMILPSolution ι) (avail' : Plate → ℕ),
      t.ValidFor inst j ∧
      totalCutVars plates cutSet sol' ≤ totalCutVars plates cutSet sol ∧
      (∀ i' m, sol'.e i' m ≤ sol.e i' m) ∧
      (∀ m ∈ plates,
        milpOutflow inst cutSet sol' m ≤ milpInflow plates cutSet sol' m + avail' m) ∧
      (∀ m, avail' m = avail m - (if m = j then 1 else 0)) ∧
      (∀ i' : ι,
        t.extractedPieces.count i' + ∑ m ∈ plates, sol'.e i' m = ∑ m ∈ plates, sol.e i' m) := by
  let sol' : EnhancedMILPSolution ι := {
    x := sol.x
    e := fun i' m ↦ if i' = i ∧ m = j then sol.e i j - 1 else sol.e i' m
  }
  let avail' : Plate → ℕ := fun m ↦ if m = j then avail j - 1 else avail m
  have hpair := mem_extractionPiecesForPlate_iff.mp hi_mem
  refine ⟨.extract i, sol', avail',
    (GuillotineTree.validFor_extract inst j i).mpr (isExtractionPair_iff.mp hpair).1, le_rfl,
    ?_, ?_, ?_, ?_⟩
  · intro i' m
    dsimp [sol']
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; omega
    · exact le_rfl
  · intro m hm
    have hin_eq : milpInflow plates cutSet sol' m = milpInflow plates cutSet sol m := rfl
    by_cases hmj : m = j
    · subst hmj
      have hbm := hbal m hm
      have hout_eq : milpOutflow inst cutSet sol' m + 1 = milpOutflow inst cutSet sol m := by
        unfold milpOutflow
        have hsum_e : (∑ i' ∈ extractionPiecesForPlate inst m, sol'.e i' m) + 1 =
            ∑ i' ∈ extractionPiecesForPlate inst m, sol.e i' m := by
          have hpt : ∀ i' ∈ extractionPiecesForPlate inst m,
              sol'.e i' m + (if i' = i then 1 else 0) = sol.e i' m := by
            intro i' _
            by_cases hii : i' = i
            · subst hii
              dsimp [sol']
              simp only [and_self, ↓reduceIte]
              omega
            · dsimp [sol']
              simp only [hii, false_and, ↓reduceIte, add_zero]
          rw [← Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
          simp [hi_mem]
        dsimp [sol'] at hsum_e ⊢
        omega
      dsimp [avail']; simp only [↓reduceIte]; omega
    · have hbm := hbal m hm
      have hout_eq : milpOutflow inst cutSet sol' m = milpOutflow inst cutSet sol m := by
        unfold milpOutflow; congr 1
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        dsimp [sol']
        simp only [hmj, and_false, ↓reduceIte]
      dsimp [avail']; simp only [hmj, ↓reduceIte]; omega
  · intro m
    dsimp [avail']
    split_ifs with hmj
    · subst hmj; omega
    · omega
  · intro i'
    simp only [GuillotineTree.extractedPieces_extract, Multiset.count_singleton]
    by_cases hii : i' = i
    · subst hii
      simp only [↓reduceIte]
      have hsum_e : (∑ m ∈ plates, sol'.e i' m) + 1 = ∑ m ∈ plates, sol.e i' m := by
        have hpt : ∀ m ∈ plates, sol'.e i' m + (if m = j then 1 else 0) = sol.e i' m := by
          intro m _
          by_cases hmj : m = j
          · subst hmj
            dsimp [sol']
            simp only [and_self, ↓reduceIte]
            omega
          · dsimp [sol']
            simp only [hmj, and_false, ↓reduceIte, add_zero]
        rw [← Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
        simp [hj]
      omega
    · simp only [hii, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [sol']
      simp only [hii, false_and, ↓reduceIte]

private lemma peel_tree_from_avail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : GuillotineProblem ι) (plates : Finset Plate)
    (cutSet : Plate → CutOrientation → Finset ℕ)
    (hsub : ∀ j o q, q ∈ cutSet j o → q ∈ inst.normalCuts j o) :
    ∀ (fuel : ℕ) (sol : EnhancedMILPSolution ι) (avail : Plate → ℕ) (j : Plate),
      totalCutVars plates cutSet sol ≤ fuel →
      (∀ m ∈ plates, milpOutflow inst cutSet sol m ≤ milpInflow plates cutSet sol m + avail m) →
      1 ≤ avail j →
      ∃ (t : GuillotineTree ι) (sol' : EnhancedMILPSolution ι) (avail' : Plate → ℕ),
        t.ValidFor inst j ∧
        totalCutVars plates cutSet sol' ≤ totalCutVars plates cutSet sol ∧
        (∀ i m, sol'.e i m ≤ sol.e i m) ∧
        (∀ m ∈ plates,
          milpOutflow inst cutSet sol' m ≤ milpInflow plates cutSet sol' m + avail' m) ∧
        (∀ m, avail' m = avail m - (if m = j then 1 else 0)) ∧
        (∀ i : ι,
          t.extractedPieces.count i + ∑ m ∈ plates, sol'.e i m = ∑ m ∈ plates, sol.e i m) := by
  intro fuel
  induction fuel with
  | zero =>
    intro sol avail j hfuel hbal hav
    have hx0 : ∀ k ∈ plates, ∀ o, ∀ q ∈ cutSet k o, sol.x k o q = 0 := by
      intro k hk o q hq
      have htot0 : totalCutVars plates cutSet sol = 0 := Nat.eq_zero_of_le_zero hfuel
      have h1 := (Finset.sum_eq_zero_iff.mp htot0) k hk
      have h2 := (Finset.sum_eq_zero_iff.mp h1) o (Finset.mem_univ o)
      exact (Finset.sum_eq_zero_iff.mp h2) q hq
    by_cases hj : j ∈ plates
    · by_cases he : ∃ i ∈ extractionPiecesForPlate inst j, 1 ≤ sol.e i j
      · rcases he with ⟨i, hi_mem, hi_pos⟩
        exact peel_extract_step inst plates cutSet sol avail j hj hi_mem hi_pos hbal hav
      · push Not at he
        refine peel_waste_step inst plates cutSet sol avail j hbal hav fun hm ↦ ?_
        have hout0 : milpOutflow inst cutSet sol j = 0 := by
          unfold milpOutflow
          have hs1 : ∑ o : CutOrientation, ∑ q ∈ cutSet j o, sol.x j o q = 0 :=
            Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun q hq ↦ hx0 j hm o q hq
          have hs2 : ∑ i ∈ extractionPiecesForPlate inst j, sol.e i j = 0 :=
            Finset.sum_eq_zero fun i hi ↦ Nat.lt_one_iff.mp (he i hi)
          omega
        omega
    · exact peel_waste_step inst plates cutSet sol avail j hbal hav (fun hm ↦ absurd hm hj)
  | succ n ih =>
    intro sol avail j hfuel hbal hav
    by_cases hj : j ∈ plates
    · by_cases hle : milpOutflow inst cutSet sol j ≤ milpInflow plates cutSet sol j
      · exact peel_waste_step inst plates cutSet sol avail j hbal hav (fun _ ↦ hle)
      · by_cases he : ∃ i ∈ extractionPiecesForPlate inst j, 1 ≤ sol.e i j
        · rcases he with ⟨i, hi_mem, hi_pos⟩
          exact peel_extract_step inst plates cutSet sol avail j hj hi_mem hi_pos hbal hav
        · push Not at he
          have he_zero : ∑ i ∈ extractionPiecesForPlate inst j, sol.e i j = 0 :=
            Finset.sum_eq_zero fun i hi ↦ Nat.lt_one_iff.mp (he i hi)
          have hx_ne : ∑ o : CutOrientation, ∑ q ∈ cutSet j o, sol.x j o q ≠ 0 := by
            unfold milpOutflow at hle
            omega
          rcases Finset.exists_ne_zero_of_sum_ne_zero hx_ne with ⟨o, _, ho_ne⟩
          rcases Finset.exists_ne_zero_of_sum_ne_zero ho_ne with ⟨q, hq_mem, hq_ne⟩
          have hq_pos : 1 ≤ sol.x j o q := Nat.pos_of_ne_zero hq_ne
          have hq := GuillotineProblem.mem_normalCuts_iff.mp (hsub j o q hq_mem)
          let c₁ := j.cutChild₁ o q hq.1
          let c₂ := j.cutChild₂ o q hq.2.1
          let sol₁ : EnhancedMILPSolution ι := {
            x := fun k o' q' ↦ if k = j ∧ o' = o ∧ q' = q then sol.x j o q - 1 else sol.x k o' q'
            e := sol.e
          }
          let avail₁ : Plate → ℕ := fun m ↦
            (if m = j then avail j - 1 else avail m) +
              (if m = c₁ then 1 else 0) + (if m = c₂ then 1 else 0)
          have hdec : totalCutVars plates cutSet sol₁ + 1 = totalCutVars plates cutSet sol :=
            totalCutVars_dec plates cutSet sol hj hq_mem hq_pos
          have hfuel₁ : totalCutVars plates cutSet sol₁ ≤ n := by omega
          have hbal₁ : ∀ m ∈ plates,
              milpOutflow inst cutSet sol₁ m ≤ milpInflow plates cutSet sol₁ m + avail₁ m := by
            intro m hm
            have hin_rel : milpInflow plates cutSet sol₁ m + childCount j m o q =
                milpInflow plates cutSet sol m := by
              unfold milpInflow
              have h1 : ∀ k ∈ plates,
                  (∑ o' : CutOrientation, ∑ q' ∈ cutSet k o',
                    childCount k m o' q' * sol₁.x k o' q') +
                    (if k = j then childCount j m o q else 0) =
                  ∑ o' : CutOrientation, ∑ q' ∈ cutSet k o',
                    childCount k m o' q' * sol.x k o' q' := by
                intro k _
                by_cases hkj : k = j
                · subst hkj
                  simp only [↓reduceIte]
                  have h2 : ∀ o' : CutOrientation,
                      (∑ q' ∈ cutSet k o', childCount k m o' q' * sol₁.x k o' q') +
                        (if o' = o then childCount k m o q else 0) =
                      ∑ q' ∈ cutSet k o', childCount k m o' q' * sol.x k o' q' := by
                    intro o'
                    by_cases hoo : o' = o
                    · subst hoo
                      simp only [↓reduceIte]
                      have h3 : ∀ q' ∈ cutSet k o',
                          childCount k m o' q' * sol₁.x k o' q' +
                            (if q' = q then childCount k m o' q else 0) =
                          childCount k m o' q' * sol.x k o' q' := by
                        intro q' _
                        by_cases hqq : q' = q
                        · subst hqq
                          dsimp [sol₁]
                          simp only [and_self, ↓reduceIte]
                          calc childCount k m o' q' * (sol.x k o' q' - 1) + childCount k m o' q'
                              = childCount k m o' q' * ((sol.x k o' q' - 1) + 1) := by ring
                            _ = childCount k m o' q' * sol.x k o' q' := by
                              congr 1; omega
                        · dsimp [sol₁]
                          simp only [hqq, and_false, ↓reduceIte, add_zero]
                      rw [← Finset.sum_congr rfl h3, Finset.sum_add_distrib]
                      simp [hq_mem]
                    · simp [sol₁, hoo]
                  rw [← Finset.sum_congr rfl (fun o' _ ↦ h2 o'), Finset.sum_add_distrib]
                  simp
                · simp [sol₁, hkj]
              rw [← Finset.sum_congr rfl h1, Finset.sum_add_distrib]
              simp [hj]
            have hcc : childCount j m o q =
                (if m = c₁ then 1 else 0) + (if m = c₂ then 1 else 0) := by
              simp [childCount_def, hq.1, hq.2.1, c₁, c₂, eq_comm]
            have hbm := hbal m hm
            by_cases hmj : m = j
            · subst hmj
              have hout_rel :
                  milpOutflow inst cutSet sol₁ m + 1 = milpOutflow inst cutSet sol m := by
                unfold milpOutflow
                have h2 : ∀ o' : CutOrientation,
                    (∑ q' ∈ cutSet m o', sol₁.x m o' q') + (if o' = o then 1 else 0) =
                      ∑ q' ∈ cutSet m o', sol.x m o' q' := by
                  intro o'
                  by_cases hoo : o' = o
                  · subst hoo
                    simp only [↓reduceIte]
                    have h3 : ∀ q' ∈ cutSet m o',
                        sol₁.x m o' q' + (if q' = q then 1 else 0) = sol.x m o' q' := by
                      intro q' _
                      by_cases hqq : q' = q
                      · subst hqq
                        dsimp [sol₁]
                        simp only [and_self, ↓reduceIte]
                        omega
                      · dsimp [sol₁]
                        simp only [hqq, and_false, ↓reduceIte, add_zero]
                    rw [← Finset.sum_congr rfl h3, Finset.sum_add_distrib]
                    simp [hq_mem]
                  · simp [sol₁, hoo]
                have hsum_x : (∑ o' : CutOrientation, ∑ q' ∈ cutSet m o', sol₁.x m o' q') + 1 =
                    ∑ o' : CutOrientation, ∑ q' ∈ cutSet m o', sol.x m o' q' := by
                  rw [← Finset.sum_congr rfl (fun o' _ ↦ h2 o'), Finset.sum_add_distrib]
                  simp
                have hse_eq : sol₁.e = sol.e := rfl
                rw [hse_eq]
                omega
              dsimp [avail₁]
              simp only [↓reduceIte]
              omega
            · have hout_rel : milpOutflow inst cutSet sol₁ m = milpOutflow inst cutSet sol m := by
                unfold milpOutflow; congr 1
                refine Finset.sum_congr rfl fun o' _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
                dsimp [sol₁]
                simp only [hmj, false_and, ↓reduceIte]
              dsimp [avail₁]
              simp only [hmj, ↓reduceIte]
              omega
          have hav₁_c1 : 1 ≤ avail₁ c₁ := by
            dsimp [avail₁]; simp only [↓reduceIte]; omega
          rcases ih sol₁ avail₁ c₁ hfuel₁ hbal₁ hav₁_c1 with
            ⟨t₁, sol₂, avail₂, ht₁, hfuel₂, he_le₂, hbal₂, hav₂_rel, hext₁⟩
          have hav₂_c2 : 1 ≤ avail₂ c₂ := by
            rw [hav₂_rel c₂]
            dsimp [avail₁]
            by_cases hc21 : c₂ = c₁ <;> by_cases hc2j : c₂ = j <;>
              simp only [hc21, hc2j, ↓reduceIte] <;> omega
          rcases ih sol₂ avail₂ c₂ (le_trans hfuel₂ hfuel₁) hbal₂ hav₂_c2 with
            ⟨t₂, sol₃, avail₃, ht₂, hfuel₃, he_le₃, hbal₃, hav₃_rel, hext₂⟩
          refine ⟨.cut o q t₁ t₂, sol₃, avail₃,
            GuillotineTree.validFor_cut_iff.mpr ⟨hq.1, hq.2.1, ht₁, ht₂⟩,
            by omega,
            fun i' m ↦ le_trans (he_le₃ i' m) (he_le₂ i' m),
            hbal₃, ?_, ?_⟩
          · intro m
            have hc1_ne : c₁ ≠ j := by
              intro h
              have hlt : c₁.semiPerimeter < j.semiPerimeter :=
                j.semiPerimeter_cutChild₁_lt o q hq.1 hq.2.1
              rw [h] at hlt
              exact Nat.lt_irrefl _ hlt
            have hc2_ne : c₂ ≠ j := by
              intro h
              have hlt : c₂.semiPerimeter < j.semiPerimeter :=
                j.semiPerimeter_cutChild₂_lt o q hq.1 hq.2.1
              rw [h] at hlt
              exact Nat.lt_irrefl _ hlt
            rw [hav₃_rel m, hav₂_rel m]
            dsimp [avail₁]
            by_cases hmj : m = j
            · subst hmj
              by_cases hmc1 : m = c₁ <;> by_cases hmc2 : m = c₂ <;>
                simp only [hmc1, hmc2, ↓reduceIte] <;> omega
            · by_cases hmc1 : m = c₁ <;> by_cases hmc2 : m = c₂ <;>
                simp only [hmj, hmc1, hmc2, hc1_ne, hc2_ne, ↓reduceIte] <;> omega
          · intro i
            simp only [GuillotineTree.extractedPieces_cut, Multiset.count_add]
            have e1 := hext₁ i
            have e2 := hext₂ i
            dsimp [sol₁] at e1
            omega
    · exact peel_waste_step inst plates cutSet sol avail j hbal hav (fun hm ↦ absurd hm hj)

private lemma enhancedMILPObjective_eq_sum_pieces {ι : Type*} [Fintype ι]
    (inst : GuillotineProblem ι) (plates : Finset Plate) (sol : EnhancedMILPSolution ι)
    (hse : ∀ i j, (j ∉ plates ∨ ¬ IsExtractionPair inst i j) → sol.e i j = 0) :
    enhancedMILPObjective inst plates sol =
      ∑ i : ι, (∑ j ∈ plates, sol.e i j) * (inst.pieces i).profit := by
  unfold enhancedMILPObjective
  have h1 : ∀ j ∈ plates,
      (∑ i ∈ extractionPiecesForPlate inst j, (inst.pieces i).profit * sol.e i j) =
        ∑ i : ι, sol.e i j * (inst.pieces i).profit := by
    intro j _
    have hsub : (∑ i ∈ extractionPiecesForPlate inst j, (inst.pieces i).profit * sol.e i j) =
        ∑ i : ι, (inst.pieces i).profit * sol.e i j := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
      rw [mem_extractionPiecesForPlate_iff] at hnot
      simp [hse i j (Or.inr hnot)]
    rw [hsub]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_comm _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

/-- **Soundness of the enhanced MILP**: for any feasible solution `sol` of Eqs. (3)–(7) with
cut sets `cutSet j o ⊆ inst.normalCuts j o`, there exists a valid, demand-valid guillotine
cutting tree `t` on `p₀` whose total profit equals `enhancedMILPObjective inst plates sol`. -/
theorem enhancedMILP_sound {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    {plates : Finset Plate} {p₀ : Plate} {cutSet : Plate → CutOrientation → Finset ℕ}
    (hsub : ∀ j o q, q ∈ cutSet j o → q ∈ inst.normalCuts j o)
    {sol : EnhancedMILPSolution ι} (hfeas : EnhancedMILPFeasible inst plates p₀ cutSet sol) :
    ∃ t : GuillotineTree ι,
      t.ValidFor inst p₀ ∧
      t.IsDemandValid inst ∧
      t.totalProfit inst = enhancedMILPObjective inst plates sol := by
  classical
  rcases hfeas with ⟨_, hse, hcons, h0, hdem⟩
  let avail₀ : Plate → ℕ := fun m ↦ if m = p₀ then 1 else 0
  have hbal₀ : ∀ m ∈ plates,
      milpOutflow inst cutSet sol m ≤ milpInflow plates cutSet sol m + avail₀ m := by
    intro m hm
    by_cases hmp : m = p₀
    · subst hmp
      dsimp [avail₀]
      simp only [↓reduceIte]
      omega
    · dsimp [avail₀]
      simp only [hmp, ↓reduceIte, add_zero]
      exact hcons m hm hmp
  rcases peel_tree_from_avail inst plates cutSet hsub (totalCutVars plates cutSet sol)
    sol avail₀ p₀ le_rfl hbal₀ (by simp [avail₀]) with
    ⟨t, sol', avail', hval, _, he_le, hbal', hav_rel', hext⟩
  have hdem_t : t.IsDemandValid inst := by
    rw [GuillotineTree.isDemandValid_iff_count]
    intro i
    have hcount := hext i
    have hsum_le : ∑ m ∈ plates, sol.e i m ≤ (inst.pieces i).demand := by
      have hrewrite : ∑ m ∈ plates, sol.e i m =
          ∑ m ∈ extractionPlatesForPiece inst plates i, sol.e i m := by
        symm
        refine Finset.sum_subset (fun m hm ↦ (mem_extractionPlatesForPiece_iff.mp hm).1)
          fun m hm hnot ↦ ?_
        rw [mem_extractionPlatesForPiece_iff] at hnot
        exact hse i m (Or.inr fun hp ↦ hnot ⟨hm, hp⟩)
      rw [hrewrite]
      exact hdem i
    omega
  have hav'_zero : ∀ m, avail' m = 0 := by
    intro m
    have hr := hav_rel' m
    dsimp [avail₀] at hr
    split_ifs at hr <;> omega
  let bound : ℕ := plates.sup Plate.semiPerimeter + 1
  have hno_flow : ∀ d : ℕ, ∀ k ∈ plates, bound - k.semiPerimeter = d →
      milpOutflow inst cutSet sol' k = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro k hk hkd
      have hin0 : milpInflow plates cutSet sol' k = 0 := by
        unfold milpInflow
        refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun o _ ↦
          Finset.sum_eq_zero fun q hq ↦ ?_
        by_cases hcc : childCount p k o q = 0
        · simp [hcc]
        · have hp_lt : k.semiPerimeter < p.semiPerimeter := by
            rw [childCount_def] at hcc
            split_ifs at hcc with h h1 h2 h2
            · rw [← h1]; exact p.semiPerimeter_cutChild₁_lt o q h.1 h.2
            · rw [← h1]; exact p.semiPerimeter_cutChild₁_lt o q h.1 h.2
            · rw [← h2]; exact p.semiPerimeter_cutChild₂_lt o q h.1 h.2
            · contradiction
            · contradiction
          have hp_le : p.semiPerimeter ≤ plates.sup Plate.semiPerimeter :=
            Finset.le_sup hp
          have hd_lt : bound - p.semiPerimeter < d := by
            dsimp [bound] at hkd ⊢; omega
          have hout_p := ihd (bound - p.semiPerimeter) hd_lt p hp rfl
          unfold milpOutflow at hout_p
          have hsum_x0 : ∑ o' : CutOrientation, ∑ q' ∈ cutSet p o', sol'.x p o' q' = 0 := by omega
          have hsum_o0 := (Finset.sum_eq_zero_iff.mp hsum_x0) o (Finset.mem_univ o)
          have hxp0 := (Finset.sum_eq_zero_iff.mp hsum_o0) q hq
          simp [hxp0]
      have hb := hbal' k hk
      rw [hin0, hav'_zero k] at hb
      omega
  have hsol'_e_zero : ∀ i : ι, ∑ m ∈ plates, sol'.e i m = 0 := by
    intro i
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    by_cases hi_mem : i ∈ extractionPiecesForPlate inst m
    · have hout0 := hno_flow (bound - m.semiPerimeter) m hm rfl
      unfold milpOutflow at hout0
      have hsum_e0 : ∑ i' ∈ extractionPiecesForPlate inst m, sol'.e i' m = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hsum_e0) i hi_mem
    · rw [mem_extractionPiecesForPlate_iff] at hi_mem
      have h0_sol := hse i m (Or.inr hi_mem)
      have hle_sol := he_le i m
      omega
  have hprof_t : t.totalProfit inst = enhancedMILPObjective inst plates sol := by
    rw [GuillotineTree.totalProfit_eq_sum_count,
      enhancedMILPObjective_eq_sum_pieces inst plates sol hse]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcount := hext i
    rw [hsol'_e_zero i, add_zero] at hcount
    rw [hcount]
  exact ⟨t, hval, hdem_t, hprof_t⟩

/-! ### 4. Variable Enumeration & Completeness (`enhancedMILP_complete`) -/

/-- Bounded-depth recursive enumeration of all plates reachable from `j` via first-half/mid
normal cuts `midOrBeforeNormalCuts inst` (`revised_PPG2KP.tex:494-495`). -/
noncomputable def enhancedReachablePlatesAux {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι) :
    ℕ → Plate → Finset Plate
  | 0, j => {j}
  | n + 1, j =>
    insert j <| Finset.univ.biUnion fun o : CutOrientation ↦
      (midOrBeforeNormalCuts inst j o).biUnion fun q ↦
        if h : 0 < q ∧ q < j.dim o then
          enhancedReachablePlatesAux inst n (j.cutChild₁ o q h.1) ∪
            enhancedReachablePlatesAux inst n (j.cutChild₂ o q h.2)
        else ∅

/-- Finite set `J` of plates reachable from root plate `p₀` under the enhanced cut enumeration
`Q_{jo} = midOrBeforeNormalCuts inst j o`. -/
noncomputable def enhancedReachablePlates {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (p₀ : Plate) : Finset Plate :=
  enhancedReachablePlatesAux inst p₀.semiPerimeter p₀

lemma mem_enhancedReachablePlatesAux_self {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (n : ℕ) (j : Plate) : j ∈ enhancedReachablePlatesAux inst n j := by
  cases n <;> simp [enhancedReachablePlatesAux]

lemma mem_enhancedReachablePlates_self {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (p₀ : Plate) : p₀ ∈ enhancedReachablePlates inst p₀ :=
  mem_enhancedReachablePlatesAux_self inst p₀.semiPerimeter p₀

private lemma semiPerimeter_le_of_mem_enhancedReachablePlatesAux {ι : Type*} [Fintype ι]
    (inst : GuillotineProblem ι) :
    ∀ (n : ℕ) {j x : Plate},
      x ∈ enhancedReachablePlatesAux inst n j → x.semiPerimeter ≤ j.semiPerimeter
  | 0, j, x, hx => by
    simp only [enhancedReachablePlatesAux, Finset.mem_singleton] at hx
    subst hx
    exact le_rfl
  | n + 1, j, x, hx => by
    simp only [enhancedReachablePlatesAux, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨o, q, _, hchild⟩
    · exact le_rfl
    · split_ifs at hchild with h
      · rcases Finset.mem_union.mp hchild with h1 | h2
        · exact le_trans (semiPerimeter_le_of_mem_enhancedReachablePlatesAux inst n h1)
            (le_of_lt (j.semiPerimeter_cutChild₁_lt o q h.1 h.2))
        · exact le_trans (semiPerimeter_le_of_mem_enhancedReachablePlatesAux inst n h2)
            (le_of_lt (j.semiPerimeter_cutChild₂_lt o q h.1 h.2))
      · simp at hchild

private lemma enhancedReachablePlatesAux_closed {ι : Type*} [Fintype ι]
    (inst : GuillotineProblem ι) :
    ∀ (n : ℕ) {p₀ j : Plate},
      p₀.semiPerimeter ≤ n →
      j ∈ enhancedReachablePlatesAux inst n p₀ →
      ∀ {o : CutOrientation} {q : ℕ},
        q ∈ midOrBeforeNormalCuts inst j o →
        ∀ (hq : 0 < q ∧ q < j.dim o),
          j.cutChild₁ o q hq.1 ∈ enhancedReachablePlatesAux inst n p₀ ∧
          j.cutChild₂ o q hq.2 ∈ enhancedReachablePlatesAux inst n p₀
  | 0, p₀, j, hsp, hj, o, q, _, hq => by
    have hj_sp := semiPerimeter_le_of_mem_enhancedReachablePlatesAux inst 0 hj
    have hlt := j.semiPerimeter_cutChild₁_lt o q hq.1 hq.2
    omega
  | n + 1, p₀, j, hsp, hj, o, q, hq_mem, hq => by
    simp only [enhancedReachablePlatesAux, Finset.mem_insert, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hj
    rcases hj with rfl | ⟨o', q', hq'_mem, hchild⟩
    · refine ⟨?_, ?_⟩
      · simp only [enhancedReachablePlatesAux, Finset.mem_insert, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        right
        refine ⟨o, q, hq_mem, ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true hq)]
        exact Finset.mem_union_left _ (mem_enhancedReachablePlatesAux_self inst n _)
      · simp only [enhancedReachablePlatesAux, Finset.mem_insert, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        right
        refine ⟨o, q, hq_mem, ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true hq)]
        exact Finset.mem_union_right _ (mem_enhancedReachablePlatesAux_self inst n _)
    · by_cases h' : 0 < q' ∧ q' < p₀.dim o'
      · rw [dite_eq_left_of_eq_true (eq_true h')] at hchild
        rcases Finset.mem_union.mp hchild with h1 | h2
        · have hsp1 : (p₀.cutChild₁ o' q' h'.1).semiPerimeter ≤ n :=
            Nat.lt_succ_iff.mp
              (lt_of_lt_of_le (p₀.semiPerimeter_cutChild₁_lt o' q' h'.1 h'.2) hsp)
          rcases enhancedReachablePlatesAux_closed inst n hsp1 h1 hq_mem hq with ⟨hc1, hc2⟩
          refine ⟨?_, ?_⟩ <;>
          · simp only [enhancedReachablePlatesAux, Finset.mem_insert, Finset.mem_biUnion,
              Finset.mem_univ, true_and]
            right
            refine ⟨o', q', hq'_mem, ?_⟩
            rw [dite_eq_left_of_eq_true (eq_true h')]
            first | exact Finset.mem_union_left _ hc1 | exact Finset.mem_union_left _ hc2
        · have hsp2 : (p₀.cutChild₂ o' q' h'.2).semiPerimeter ≤ n :=
            Nat.lt_succ_iff.mp
              (lt_of_lt_of_le (p₀.semiPerimeter_cutChild₂_lt o' q' h'.1 h'.2) hsp)
          rcases enhancedReachablePlatesAux_closed inst n hsp2 h2 hq_mem hq with ⟨hc1, hc2⟩
          refine ⟨?_, ?_⟩ <;>
          · simp only [enhancedReachablePlatesAux, Finset.mem_insert, Finset.mem_biUnion,
              Finset.mem_univ, true_and]
            right
            refine ⟨o', q', hq'_mem, ?_⟩
            rw [dite_eq_left_of_eq_true (eq_true h')]
            first | exact Finset.mem_union_right _ hc1 | exact Finset.mem_union_right _ hc2
      · rw [dite_eq_right_of_eq_false (eq_false h')] at hchild
        simp at hchild

lemma enhancedReachablePlates_closed {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    {p₀ j : Plate} (hj : j ∈ enhancedReachablePlates inst p₀)
    {o : CutOrientation} {q : ℕ} (hq_mem : q ∈ midOrBeforeNormalCuts inst j o)
    (hq : 0 < q ∧ q < j.dim o) :
    j.cutChild₁ o q hq.1 ∈ enhancedReachablePlates inst p₀ ∧
    j.cutChild₂ o q hq.2 ∈ enhancedReachablePlates inst p₀ :=
  enhancedReachablePlatesAux_closed inst p₀.semiPerimeter le_rfl hj hq_mem hq

/-- Convert an enhanced guillotine tree `t` on plate `j` into a point-wise integer variable
assignment `(x^o_{qk}, e_{ik})`. -/
noncomputable def treeToEnhancedMILPSolution {ι : Type*} :
    GuillotineTree ι → Plate → EnhancedMILPSolution ι
  | .waste, _ => { x := fun _ _ _ ↦ 0, e := fun _ _ ↦ 0 }
  | .extract i, j => {
      x := fun _ _ _ ↦ 0
      e := fun i' k ↦ @ite _ (i' = i ∧ k = j) (Classical.propDecidable _) 1 0
    }
  | .cut o q l r, j =>
    if h : 0 < q ∧ q < j.dim o then
      let sl := treeToEnhancedMILPSolution l (j.cutChild₁ o q h.1)
      let sr := treeToEnhancedMILPSolution r (j.cutChild₂ o q h.2)
      {
        x := fun k o' q' ↦
          (if k = j ∧ o' = o ∧ q' = q then 1 else 0) + sl.x k o' q' + sr.x k o' q'
        e := fun i' k ↦ sl.e i' k + sr.e i' k
      }
    else { x := fun _ _ _ ↦ 0, e := fun _ _ ↦ 0 }

private lemma treeToEnhancedMILPSolution_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    (inst : GuillotineProblem ι) (plates : Finset Plate)
    (hclosed : ∀ j ∈ plates, ∀ o, ∀ q ∈ midOrBeforeNormalCuts inst j o,
      ∀ (hq : 0 < q ∧ q < j.dim o),
        j.cutChild₁ o q hq.1 ∈ plates ∧ j.cutChild₂ o q hq.2 ∈ plates) :
    ∀ (t : GuillotineTree ι) (j : Plate),
      j ∈ plates →
      IsEnhancedTree inst j t →
      let sol := treeToEnhancedMILPSolution t j
      (∀ k o q, (k ∉ plates ∨ q ∉ midOrBeforeNormalCuts inst k o) → sol.x k o q = 0) ∧
      (∀ i k, (k ∉ plates ∨ ¬ IsExtractionPair inst i k) → sol.e i k = 0) ∧
      (∀ m ∈ plates,
        milpOutflow inst (midOrBeforeNormalCuts inst) sol m ≤
          milpInflow plates (midOrBeforeNormalCuts inst) sol m + (if m = j then 1 else 0)) ∧
      (∀ i : ι, ∑ m ∈ plates, sol.e i m = t.extractedPieces.count i)
  | .waste, j, _, _ => by
    refine ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun m _ ↦ ?_, fun i ↦ ?_⟩
    · simp [treeToEnhancedMILPSolution, milpOutflow]
    · simp [treeToEnhancedMILPSolution]
  | .extract i, j, hj, htree => by
    rw [isEnhancedTree_extract] at htree
    refine ⟨fun _ _ _ _ ↦ rfl, ?_, ?_, ?_⟩
    · intro i' k hk
      dsimp [treeToEnhancedMILPSolution]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        rcases hk with hnp | hnp
        · exact absurd hj hnp
        · exact absurd htree hnp
      · rfl
    · intro m _
      unfold milpOutflow milpInflow treeToEnhancedMILPSolution
      simp only [Finset.sum_const_zero, zero_add, mul_zero]
      by_cases hmj : m = j
      · subst hmj
        have hmem : i ∈ extractionPiecesForPlate inst m :=
          mem_extractionPiecesForPlate_iff.mpr htree
        have hsum : ∑ i' ∈ extractionPiecesForPlate inst m,
            @ite _ (i' = i ∧ m = m) (Classical.propDecidable _) 1 0 = 1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro i' _ hne; simp [hne]
          · intro hnot; exact absurd hmem hnot
        rw [hsum]
        simp
      · simp [hmj]
    · intro i'
      dsimp [treeToEnhancedMILPSolution]
      simp only [GuillotineTree.extractedPieces_extract, Multiset.count_singleton]
      by_cases hii : i' = i
      · subst hii
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hne; simp [hne]
        · intro hnot; exact absurd hj hnot
      · simp [hii]
  | .cut o q l r, j, hj, htree => by
    rw [isEnhancedTree_cut_iff] at htree
    rcases htree with ⟨hq_mid, hl, hr⟩
    have hq_norm := GuillotineProblem.mem_normalCuts_iff.mp
      (mem_midOrBeforeNormalCuts_iff.mp hq_mid).1
    have hq : 0 < q ∧ q < j.dim o := ⟨hq_norm.1, hq_norm.2.1⟩
    rcases hclosed j hj o q hq_mid hq with ⟨hc1_mem, hc2_mem⟩
    let c₁ := j.cutChild₁ o q hq.1
    let c₂ := j.cutChild₂ o q hq.2
    rcases treeToEnhancedMILPSolution_props inst plates hclosed l c₁ hc1_mem hl with
      ⟨hlx, hle, hlbal, hlext⟩
    rcases treeToEnhancedMILPSolution_props inst plates hclosed r c₂ hc2_mem hr with
      ⟨hrx, hre, hrbal, hrext⟩
    let sl := treeToEnhancedMILPSolution l c₁
    let sr := treeToEnhancedMILPSolution r c₂
    have hcut_eq : treeToEnhancedMILPSolution (.cut o q l r) j = {
        x := fun k o' q' ↦
          (if k = j ∧ o' = o ∧ q' = q then 1 else 0) + sl.x k o' q' + sr.x k o' q'
        e := fun i' k ↦ sl.e i' k + sr.e i' k
      } := by
      unfold treeToEnhancedMILPSolution
      rw [dite_eq_left_of_eq_true (eq_true hq)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k o' q' hk
      rw [hcut_eq]
      dsimp
      have h0 : (if k = j ∧ o' = o ∧ q' = q then 1 else 0) = 0 := by
        split_ifs with h
        · rcases h with ⟨rfl, rfl, rfl⟩
          rcases hk with hnp | hnp
          · exact absurd hj hnp
          · exact absurd hq_mid hnp
        · rfl
      rw [h0, hlx k o' q' hk, hrx k o' q' hk]
    · intro i' k hk
      rw [hcut_eq]
      dsimp
      rw [hle i' k hk, hre i' k hk]
    · intro m hm
      have hout : milpOutflow inst (midOrBeforeNormalCuts inst)
          (treeToEnhancedMILPSolution (.cut o q l r) j) m =
          (if m = j then 1 else 0) +
            milpOutflow inst (midOrBeforeNormalCuts inst) sl m +
            milpOutflow inst (midOrBeforeNormalCuts inst) sr m := by
        rw [hcut_eq]
        unfold milpOutflow
        dsimp
        have hsum_x :
            (∑ o' : CutOrientation, ∑ q' ∈ midOrBeforeNormalCuts inst m o',
              ((if m = j ∧ o' = o ∧ q' = q then 1 else 0) + sl.x m o' q' + sr.x m o' q')) =
            (if m = j then 1 else 0) +
              (∑ o' : CutOrientation, ∑ q' ∈ midOrBeforeNormalCuts inst m o', sl.x m o' q') +
              (∑ o' : CutOrientation, ∑ q' ∈ midOrBeforeNormalCuts inst m o', sr.x m o' q') := by
          simp only [Finset.sum_add_distrib]
          have hroot : (∑ o' : CutOrientation, ∑ q' ∈ midOrBeforeNormalCuts inst m o',
              if m = j ∧ o' = o ∧ q' = q then 1 else 0) = if m = j then 1 else 0 := by
            by_cases hmj : m = j
            · subst hmj
              simp only [true_and]
              rw [Finset.sum_eq_single o]
              · simp only [true_and]
                rw [Finset.sum_eq_single q]
                · simp
                · intro q' _ hne; simp [hne]
                · intro hnot; exact absurd hq_mid hnot
              · intro o' _ hne; simp [hne]
              · intro hnot; exact absurd (Finset.mem_univ o) hnot
            · simp [hmj]
          omega
        have hsum_e :
            (∑ i' ∈ extractionPiecesForPlate inst m, (sl.e i' m + sr.e i' m)) =
            (∑ i' ∈ extractionPiecesForPlate inst m, sl.e i' m) +
              (∑ i' ∈ extractionPiecesForPlate inst m, sr.e i' m) :=
          Finset.sum_add_distrib
        omega
      have hin : milpInflow plates (midOrBeforeNormalCuts inst)
          (treeToEnhancedMILPSolution (.cut o q l r) j) m =
          childCount j m o q +
            milpInflow plates (midOrBeforeNormalCuts inst) sl m +
            milpInflow plates (midOrBeforeNormalCuts inst) sr m := by
        rw [hcut_eq]
        unfold milpInflow
        dsimp
        have hpt : ∀ k ∈ plates, ∀ o' : CutOrientation,
            ∀ q' ∈ midOrBeforeNormalCuts inst k o',
              childCount k m o' q' *
                ((if k = j ∧ o' = o ∧ q' = q then 1 else 0) + sl.x k o' q' + sr.x k o' q') =
              (if k = j ∧ o' = o ∧ q' = q then childCount j m o q else 0) +
                childCount k m o' q' * sl.x k o' q' +
                childCount k m o' q' * sr.x k o' q' := by
          intro k _ o' q' _
          split_ifs with h
          · rcases h with ⟨rfl, rfl, rfl⟩; ring
          · ring
        have hrew :
            (∑ k ∈ plates, ∑ o' : CutOrientation, ∑ q' ∈ midOrBeforeNormalCuts inst k o',
              childCount k m o' q' *
                ((if k = j ∧ o' = o ∧ q' = q then 1 else 0) + sl.x k o' q' + sr.x k o' q')) =
            ∑ k ∈ plates, ∑ o' : CutOrientation, ∑ q' ∈ midOrBeforeNormalCuts inst k o',
              ((if k = j ∧ o' = o ∧ q' = q then childCount j m o q else 0) +
                childCount k m o' q' * sl.x k o' q' +
                childCount k m o' q' * sr.x k o' q') :=
          Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun o' _ ↦
            Finset.sum_congr rfl (hpt k hk o')
        rw [hrew]
        simp only [Finset.sum_add_distrib]
        have hroot : (∑ k ∈ plates, ∑ o' : CutOrientation,
            ∑ q' ∈ midOrBeforeNormalCuts inst k o',
              if k = j ∧ o' = o ∧ q' = q then childCount j m o q else 0) =
            childCount j m o q := by
          rw [Finset.sum_eq_single j]
          · simp only [true_and]
            rw [Finset.sum_eq_single o]
            · simp only [true_and]
              rw [Finset.sum_eq_single q]
              · simp
              · intro q' _ hne; simp [hne]
              · intro hnot; exact absurd hq_mid hnot
            · intro o' _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ o) hnot
          · intro k _ hne; simp [hne]
          · intro hnot; exact absurd hj hnot
        omega
      have hcc : childCount j m o q = (if m = c₁ then 1 else 0) + (if m = c₂ then 1 else 0) := by
        rw [childCount_def, dite_eq_left_of_eq_true (eq_true hq)]
        simp [c₁, c₂, eq_comm]
      have b1 : milpOutflow inst (midOrBeforeNormalCuts inst) sl m ≤
          milpInflow plates (midOrBeforeNormalCuts inst) sl m + (if m = c₁ then 1 else 0) :=
        hlbal m hm
      have b2 : milpOutflow inst (midOrBeforeNormalCuts inst) sr m ≤
          milpInflow plates (midOrBeforeNormalCuts inst) sr m + (if m = c₂ then 1 else 0) :=
        hrbal m hm
      omega
    · intro i'
      rw [hcut_eq]
      dsimp
      rw [Finset.sum_add_distrib, GuillotineTree.extractedPieces_cut, Multiset.count_add,
        hlext i', hrext i']

/-- Every enhanced guillotine tree `t` on `p₀` with valid demand yields a feasible solution to
the enhanced MILP over `enhancedReachablePlates inst p₀` with identical total profit. -/
theorem enhancedMILP_complete_of_enhancedTree {ι : Type*} [Fintype ι]
    (inst : GuillotineProblem ι) {p₀ : Plate} {t : GuillotineTree ι}
    (htree : IsEnhancedTree inst p₀ t) (hdem : t.IsDemandValid inst) :
    let plates := enhancedReachablePlates inst p₀
    let sol := treeToEnhancedMILPSolution t p₀
    EnhancedMILPFeasible inst plates p₀ (midOrBeforeNormalCuts inst) sol ∧
    enhancedMILPObjective inst plates sol = t.totalProfit inst := by
  classical
  intro plates sol
  rcases treeToEnhancedMILPSolution_props inst plates
    (fun _ hj _ _ hq_mid hq ↦ enhancedReachablePlates_closed inst hj hq_mid hq)
    t p₀ (mem_enhancedReachablePlates_self inst p₀) htree with
    ⟨hx_supp, he_supp, hbal, hext⟩
  refine ⟨⟨hx_supp, he_supp, ?_, ?_, ?_⟩, ?_⟩
  · intro j hj hne
    have hb := hbal j hj
    simp only [hne, ↓reduceIte, add_zero] at hb
    exact hb
  · have hb := hbal p₀ (mem_enhancedReachablePlates_self inst p₀)
    have hself : milpInflow plates (midOrBeforeNormalCuts inst) sol p₀ = 0 := by
      unfold milpInflow
      refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun o _ ↦
        Finset.sum_eq_zero fun q _ ↦ ?_
      have hsp := semiPerimeter_le_of_mem_enhancedReachablePlatesAux inst p₀.semiPerimeter hk
      rw [childCount_def]
      split_ifs with h h1 h2 h2
      · exfalso
        have hlt := k.semiPerimeter_cutChild₁_lt o q h.1 h.2
        rw [h1] at hlt
        omega
      · exfalso
        have hlt := k.semiPerimeter_cutChild₁_lt o q h.1 h.2
        rw [h1] at hlt
        omega
      · exfalso
        have hlt := k.semiPerimeter_cutChild₂_lt o q h.1 h.2
        rw [h2] at hlt
        omega
      · simp
      · simp
    rw [hself] at hb
    simpa using hb
  · intro i
    have hsub_sum : ∑ j ∈ extractionPlatesForPiece inst plates i, sol.e i j ≤
        ∑ j ∈ plates, sol.e i j :=
      Finset.sum_le_sum_of_subset fun m hm ↦ (mem_extractionPlatesForPiece_iff.mp hm).1
    rw [hext i] at hsub_sum
    exact le_trans hsub_sum (GuillotineTree.isDemandValid_iff_count.mp hdem i)
  · rw [GuillotineTree.totalProfit_eq_sum_count,
      enhancedMILPObjective_eq_sum_pieces inst plates sol he_supp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hext i]

/-- **Completeness of the enhanced MILP (unnormalized)**: every valid guillotine packing of
`inst.originalPlate` admits a feasible enhanced MILP solution with equal profit. -/
theorem enhancedMILP_complete {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    {t : GuillotineTree ι} (hpack : t.IsPackingOf inst inst.originalPlate) :
    ∃ sol : EnhancedMILPSolution ι,
      EnhancedMILPFeasible inst (enhancedReachablePlates inst inst.originalPlate)
        inst.originalPlate (midOrBeforeNormalCuts inst) sol ∧
      enhancedMILPObjective inst (enhancedReachablePlates inst inst.originalPlate) sol =
        t.totalProfit inst := by
  classical
  rcases GuillotineTree.isPackingOf_iff.mp hpack with ⟨hval, hdem⟩
  rcases exists_normalCutTree_eq_extracted hval hdem with ⟨t₁, hnt₁, hext₁⟩
  have hdem₁ : t₁.IsDemandValid inst := GuillotineTree.isDemandValid_iff_count.mpr fun i ↦ by
    simpa [hext₁] using GuillotineTree.isDemandValid_iff_count.mp hdem i
  rcases theorem_enhanced_correctness inst inst.originalPlate t₁ hnt₁ hdem₁ with
    ⟨t', ht', hext₂⟩
  have hdem' : t'.IsDemandValid inst := GuillotineTree.isDemandValid_iff_count.mpr fun i ↦ by
    simpa [hext₂] using GuillotineTree.isDemandValid_iff_count.mp hdem₁ i
  rcases enhancedMILP_complete_of_enhancedTree inst ht' hdem' with ⟨hfeas, hobj⟩
  refine ⟨treeToEnhancedMILPSolution t' inst.originalPlate, hfeas, ?_⟩
  rw [hobj]
  simp [GuillotineTree.totalProfit_def, hext₂, hext₁]

/-- **Completeness of the enhanced MILP with plate-size normalization**: when at least one piece
fits `inst.originalPlate`, every valid guillotine packing admits a feasible enhanced MILP solution
rooted at `p₀ = inst.normalizePlate inst.originalPlate hfit` with equal profit. -/
theorem enhancedMILP_complete_normalized {ι : Type*} [Fintype ι] (inst : GuillotineProblem ι)
    (hfit : (inst.fittingPieces inst.originalPlate).Nonempty)
    {t : GuillotineTree ι} (hpack : t.IsPackingOf inst inst.originalPlate) :
    let p₀ := inst.normalizePlate inst.originalPlate hfit
    ∃ sol : EnhancedMILPSolution ι,
      EnhancedMILPFeasible inst (enhancedReachablePlates inst p₀) p₀
        (midOrBeforeNormalCuts inst) sol ∧
      enhancedMILPObjective inst (enhancedReachablePlates inst p₀) sol = t.totalProfit inst := by
  classical
  intro p₀
  rcases GuillotineTree.isPackingOf_iff.mp hpack with ⟨hval, hdem⟩
  rcases exists_normalCutTree_normalizePlate hfit hval hdem with ⟨t₁, hnt₁, hext₁⟩
  have hdem₁ : t₁.IsDemandValid inst := GuillotineTree.isDemandValid_iff_count.mpr fun i ↦ by
    simpa [hext₁] using GuillotineTree.isDemandValid_iff_count.mp hdem i
  rcases theorem_enhanced_correctness inst p₀ t₁ hnt₁ hdem₁ with ⟨t₂, ht₂, hext₂⟩
  have hdem₂ : t₂.IsDemandValid inst := GuillotineTree.isDemandValid_iff_count.mpr fun i ↦ by
    simpa [hext₂] using GuillotineTree.isDemandValid_iff_count.mp hdem₁ i
  rcases enhancedMILP_complete_of_enhancedTree inst ht₂ hdem₂ with ⟨hfeas, hobj⟩
  refine ⟨treeToEnhancedMILPSolution t₂ p₀, hfeas, ?_⟩
  rw [hobj]
  simp [GuillotineTree.totalProfit_def, hext₂, hext₁]

/-- **Optimality equivalence**: the optimal objective value of the enhanced MILP formulation
coincides with the exact optimal guillotine 2D knapsack profit `inst.optimalProfit`. -/
theorem enhancedMILP_optimal_eq_optimalProfit {ι : Type*} [Fintype ι]
    (inst : GuillotineProblem ι) :
    let plates := enhancedReachablePlates inst inst.originalPlate
    sSup {z : ℕ | ∃ sol,
      EnhancedMILPFeasible inst plates inst.originalPlate (midOrBeforeNormalCuts inst) sol ∧
      z = enhancedMILPObjective inst plates sol} = inst.optimalProfit := by
  intro plates
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · refine ⟨0, { x := fun _ _ _ ↦ 0, e := fun _ _ ↦ 0 }, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro _ _ _ _; rfl
      · intro _ _ _; rfl
      · intro j _ _; simp [milpOutflow]
      · simp [milpOutflow]
      · intro i; simp
      · simp [enhancedMILPObjective]
    · rintro _ ⟨sol, hfeas, rfl⟩
      rcases enhancedMILP_sound inst
        (fun _ _ _ hq ↦ (mem_midOrBeforeNormalCuts_iff.mp hq).1) hfeas with
        ⟨t, hval, hdem, hprof⟩
      rw [← hprof, GuillotineProblem.optimalProfit_def]
      exact inst.totalProfit_le_optimalPlateProfit
        (GuillotineTree.isPackingOf_iff.mpr ⟨hval, hdem⟩)
  · rw [GuillotineProblem.optimalProfit_def]
    rcases inst.exists_optimal_packing inst.originalPlate with ⟨t, hpack, hprof⟩
    rw [← hprof]
    rcases enhancedMILP_complete inst hpack with ⟨sol, hfeas, hobj⟩
    refine le_csSup ?_ ⟨sol, hfeas, hobj.symm⟩
    refine ⟨∑ i : ι, (inst.pieces i).demand * (inst.pieces i).profit, ?_⟩
    rintro _ ⟨sol', hfeas', rfl⟩
    rcases hfeas' with ⟨_, he_supp, _, _, hdem'⟩
    rw [enhancedMILPObjective_eq_sum_pieces inst plates sol' he_supp]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdem_i : ∑ j ∈ plates, sol'.e i j ≤ (inst.pieces i).demand := by
      have hrew : ∑ j ∈ plates, sol'.e i j =
          ∑ j ∈ extractionPlatesForPiece inst plates i, sol'.e i j := by
        symm
        refine Finset.sum_subset (fun j hj ↦ (mem_extractionPlatesForPiece_iff.mp hj).1)
          fun j hj hnot ↦ ?_
        rw [mem_extractionPlatesForPiece_iff] at hnot
        exact he_supp i j (Or.inr fun hp ↦ hnot ⟨hj, hp⟩)
      rw [hrew]
      exact hdem' i
    exact Nat.mul_le_mul_right _ hdem_i

end Papers.arxiv_2111_06348
