module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kozik, "Improving Gebauer's
   construction of 3-chromatic hypergraphs with few edges", arXiv:2102.11674 (v1),
   https://arxiv.org/abs/2102.11674. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Papers.arxiv_2102_11674.Defs
public import Papers.arxiv_2102_11674.ShiftTree
public import Papers.arxiv_2102_11674.ShiftVolume
public import TauCeti.Combinatorics.Hypergraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2102_11674.Gebauer
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified Shift-Tree Hypergraph Construction and `2 ^ (k + Θ(√(k log₂ k)))` Bound

Formalizes Section 3.5 (`constructivePropB.arXiv.tex`, lines 686–727) and the main result in the
Introduction (line 209) of Jakub Kozik, *"Improving Gebauer's construction of 3-chromatic
hypergraphs with few edges"* (`arXiv:2102.11674v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source correspondence

* Section 3.5 (lines 686–707): `modifiedRowLen`, `modifiedSubmatrixHypergraph`,
  `modifiedHypergraph`, `isUniform_modifiedHypergraph`, `modifiedHypergraph_not_isTwoColorable`,
  `modifiedHypergraph_not_hasPropertyB`, `modifiedHypergraph_isThreeColorable`, and
  `modifiedHypergraph_witness_eight`.
* Section 3.5.1 (lines 709–727): `card_modifiedHypergraph_lt`, `modifiedExcessExponent`,
  `modifiedExcessUpperConst`, `modifiedExcessExponent_le_sqrt_log`,
  `modifiedExcessExponent_ge_sqrt_log`, and `modifiedHypergraph_sqrt_log_regime`.
* Introduction & Section 3.5 (lines 209, 294, 543, 686–727): `trimSubmatrixEdge`,
  `trimmedModifiedSubmatrixHypergraph`, `trimmedModifiedHypergraph`, and
  `exists_threeChromatic_hypergraph_sqrt_log_bound`.

## Formalization notes

See `Papers/arxiv-2102.11674/README.md` (Formalization Notes). Lines 682, 716, 720, and 725 omit
the Corollary 3 constant `C` in `4 * t * log t` (refuted in
`ShiftTree.lean`, `corollary3_productBound_gt_four_t_log_t`); accordingly
`card_modifiedHypergraph_lt` takes an explicit exponent `c` and the main bounds use
`SimpleGraph.rectangleHittingConst`. Lines 686–727 also assume divisibility between `t` and `k`
(as noted for `k / t` on line 294 and `2`-power `t` on line 543); `trimmedModifiedHypergraph`
trims `r = 2 ^ h * q - k < 2 ^ h` middle-row vertices per edge to handle arbitrary `k`.
-/

public section

namespace Papers.arxiv_2102_11674

open scoped Finset

section ModifiedHypergraph

/-- Row length `⌈e * q * 2 ^ t⌉` used in the modified construction. -/
noncomputable def modifiedRowLen (t q : ℕ) : ℕ :=
  Nat.ceil (Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ t)

/-- Definitional unfolding of `modifiedRowLen`. -/
theorem modifiedRowLen_def (t q : ℕ) :
    modifiedRowLen t q = Nat.ceil (Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ t) := by rfl

/-- `modifiedRowLen t q` is strictly positive whenever `1 ≤ q`. -/
theorem modifiedRowLen_pos (t : ℕ) {q : ℕ} (hq : 1 ≤ q) : 0 < modifiedRowLen t q := by
  rw [modifiedRowLen_def]; exact Nat.ceil_pos.mpr (by positivity)

/-- `NeZero` witness for `modifiedRowLen t q` when `1 ≤ q`. -/
theorem neZero_modifiedRowLen (t : ℕ) {q : ℕ} (hq : 1 ≤ q) : NeZero (modifiedRowLen t q) :=
  ⟨(modifiedRowLen_pos t hq).ne'⟩

/-- `NeZero` instance for `modifiedRowLen t q` when `[NeZero q]`. -/
instance instNeZeroModifiedRowLen (t q : ℕ) [NeZero q] : NeZero (modifiedRowLen t q) :=
  neZero_modifiedRowLen t (Nat.pos_of_ne_zero (NeZero.ne q))

/-- Lower bound `e * q * 2 ^ t ≤ modifiedRowLen t q`. -/
theorem le_modifiedRowLen (t q : ℕ) :
    Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ t ≤ (modifiedRowLen t q : ℝ) := by
  rw [modifiedRowLen_def]; exact Nat.le_ceil _

/-- Upper bound `modifiedRowLen t q < e * q * 2 ^ t + 1`. -/
theorem modifiedRowLen_lt (t q : ℕ) :
    (modifiedRowLen t q : ℝ) < Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ t + 1 := by
  rw [modifiedRowLen_def]; exact Nat.ceil_lt_add_one (by positivity)

/-- Doubling upper bound `modifiedRowLen t q < 2 * e * q * 2 ^ t` for `1 ≤ q`. -/
theorem modifiedRowLen_lt_two_mul (t : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (modifiedRowLen t q : ℝ) < 2 * Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ t := by
  have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast Nat.one_le_two_pow (n := t)
  have h1 : (1 : ℝ) ≤ Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ t :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le he hq1) h2
  linarith [modifiedRowLen_lt t q]

/-- Modified `(2 ^ h * q)`-uniform submatrix hypergraph built from `treeShiftHittingSet`. -/
noncomputable def modifiedSubmatrixHypergraph (h q s : ℕ) [NeZero s] :
    TauCeti.UniformHypergraph (2 ^ h * q) (SubmatrixVertex (2 ^ h) s) :=
  shiftSetSubmatrixHypergraph (2 ^ h) q s (treeShiftHittingSet s h (1 / (2 ^ h : ℝ)))

/-- Definitional unfolding of `modifiedSubmatrixHypergraph`. -/
theorem modifiedSubmatrixHypergraph_def (h q s : ℕ) [NeZero s] :
    modifiedSubmatrixHypergraph h q s =
      shiftSetSubmatrixHypergraph (2 ^ h) q s
        (treeShiftHittingSet s h (1 / (2 ^ h : ℝ))) := by rfl

/-- Hyperedge membership characterization for `modifiedSubmatrixHypergraph`. -/
@[simp, grind =] theorem mem_edges_modifiedSubmatrixHypergraph_iff {h q s : ℕ} [NeZero s]
    {e : Finset (SubmatrixVertex (2 ^ h) s)} :
    e ∈ (modifiedSubmatrixHypergraph h q s).edges ↔
      ∃ σ ∈ treeShiftHittingSet s h (1 / (2 ^ h : ℝ)),
        ∃ I : Finset (ZMod s), #I = q ∧ submatrixEdge σ I = e := by
  simp [modifiedSubmatrixHypergraph_def]

/-- Modified `(2 ^ h * q)`-uniform global hypergraph on `MatrixVertex (2 ^ h) s`. -/
noncomputable def modifiedHypergraph (h q s : ℕ) [NeZero s] :
    TauCeti.UniformHypergraph (2 ^ h * q) (MatrixVertex (2 ^ h) s) :=
  shiftSetGlobalHypergraph (2 ^ h) q s (treeShiftHittingSet s h (1 / (2 ^ h : ℝ)))

/-- Definitional unfolding of `modifiedHypergraph`. -/
theorem modifiedHypergraph_def (h q s : ℕ) [NeZero s] :
    modifiedHypergraph h q s =
      shiftSetGlobalHypergraph (2 ^ h) q s
        (treeShiftHittingSet s h (1 / (2 ^ h : ℝ))) := by rfl

/-- Hyperedge membership characterization for `modifiedHypergraph`. -/
@[simp, grind =] theorem mem_edges_modifiedHypergraph_iff {h q s : ℕ} [NeZero s]
    {e : Finset (MatrixVertex (2 ^ h) s)} :
    e ∈ (modifiedHypergraph h q s).edges ↔
      ∃ M : RowSubmatrix (2 ^ h), ∃ f ∈ (modifiedSubmatrixHypergraph h q s).edges,
        liftSubmatrixEdge M f = e := by
  simp [modifiedHypergraph_def, modifiedSubmatrixHypergraph_def]

/-- `(modifiedHypergraph h q s).toHypergraph` is `(2 ^ h * q)`-uniform. -/
theorem isUniform_modifiedHypergraph (h q s : ℕ) [NeZero s] :
    (modifiedHypergraph h q s).toHypergraph.IsUniform (2 ^ h * q) := by
  rw [modifiedHypergraph_def]; exact isUniform_toHypergraph_shiftSetGlobalHypergraph (2 ^ h) q s _

private theorem exists_shift_mem_treeShiftHittingSet_monoCols_ge {h q s : ℕ} [NeZero s]
    (hs : Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ (2 ^ h) ≤ (s : ℝ))
    {C : SubmatrixVertex (2 ^ h) s → Bool} (hC : IsRedDominated C) :
    ∃ σ ∈ treeShiftHittingSet s h (1 / (2 ^ h : ℝ)), q ≤ #(monoCols C true σ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · let τ₀ : TreeLabeling 0 s := fun k ↦ Fin.elim0 k
    refine ⟨treeToShift τ₀, mem_treeShiftHittingSet_iff.mpr
      ⟨τ₀, mem_treeHittingSet_iff.mpr fun k ↦ Fin.elim0 k, rfl⟩, ?_⟩
    have hmono : monoCols C true (treeToShift τ₀) =
        cyclicShift (rowColorCols C true 0) (treeToShift τ₀ 0) := by
      ext y; simp [Fin.forall_fin_one]
    have hdom := isRowDominating_iff.mp
      ((isConsistentlyDominatedBy_iff.mp (isRedDominated_iff.mp hC)) 0)
    have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h1 : Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ (2 ^ 0) = 2 * Real.exp 1 * (q : ℝ) := by
      simp; ring
    have h4q : 4 * q ≤ s := by
      exact_mod_cast (by nlinarith [Nat.cast_nonneg (α := ℝ) q] : 4 * (q : ℝ) ≤ (s : ℝ))
    rw [hmono, card_cyclicShift]; omega
  · have h2h : 2 ≤ 2 ^ h := (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by decide) hh
    have hε1 : 1 / (2 ^ h : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < 2 ^ h)
    rcases Set.isHittingSet_iff.mp (isHittingSet_treeShiftHittingSet (s := s) (by positivity) hε1)
      (epsGoodShifts C (1 / (2 ^ h : ℝ)) : Set (Fin (2 ^ h) → ZMod s))
      (mem_epsGoodShiftFamily_iff.mpr ⟨C, hC, rfl⟩) with ⟨σ, hσ_good, hσ_hit⟩
    exact ⟨σ, Finset.mem_coe.mp hσ_hit,
      card_monoCols_ge_of_isEpsGoodShift Nat.one_le_two_pow (by simpa using hs)
        (by simpa using mem_epsGoodShifts_iff.mp (Finset.mem_coe.mp hσ_good))⟩

/-- **Non-2-colorability of `modifiedHypergraph`.** Whenever `e * q * 2 ^ (2 ^ h) ≤ s`,
`(modifiedHypergraph h q s).toHypergraph` is not 2-colorable. -/
theorem modifiedHypergraph_not_isTwoColorable {h q s : ℕ} [NeZero s]
    (hs : Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ (2 ^ h) ≤ (s : ℝ)) :
    ¬ (modifiedHypergraph h q s).toHypergraph.IsTwoColorable := by
  rw [modifiedHypergraph_def]
  exact not_isTwoColorable_shiftSetGlobalHypergraph Nat.one_le_two_pow
    fun _ hC ↦ exists_shift_mem_treeShiftHittingSet_monoCols_ge hs hC

/-- **Failure of Property B for `modifiedHypergraph`.** Whenever `e * q * 2 ^ (2 ^ h) ≤ s`,
`(modifiedHypergraph h q s).toHypergraph` lacks Property B. -/
theorem modifiedHypergraph_not_hasPropertyB {h q s : ℕ} [NeZero s]
    (hs : Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ (2 ^ h) ≤ (s : ℝ)) :
    ¬ (modifiedHypergraph h q s).toHypergraph.HasPropertyB := by
  rw [← isTwoColorable_toHypergraph_iff_hasPropertyB]
  exact modifiedHypergraph_not_isTwoColorable hs

/-- **3-colorability of `modifiedHypergraph`.** Whenever `1 ≤ h` and `1 ≤ q`,
`(modifiedHypergraph h q s).toHypergraph` admits a proper 3-coloring. -/
theorem modifiedHypergraph_isThreeColorable {h q s : ℕ} [NeZero s] (hh : 1 ≤ h) (hq : 1 ≤ q) :
    ∃ c : MatrixVertex (2 ^ h) s → Fin 3,
      (modifiedHypergraph h q s).toHypergraph.IsProperColoring c := by
  rw [modifiedHypergraph_def]
  exact isThreeColorable_shiftSetGlobalHypergraph
    ((show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by decide) hh) hq _

/-- Concrete 8-uniform non-vacuity witness at `h = 2`, `q = 2`, `s = modifiedRowLen 4 2`. -/
theorem modifiedHypergraph_witness_eight :
    (modifiedHypergraph 2 2 (modifiedRowLen 4 2)).toHypergraph.IsUniform 8 ∧
      ¬ (modifiedHypergraph 2 2 (modifiedRowLen 4 2)).toHypergraph.IsTwoColorable ∧
      ¬ (modifiedHypergraph 2 2 (modifiedRowLen 4 2)).toHypergraph.HasPropertyB ∧
      ∃ c : MatrixVertex (2 ^ 2) (modifiedRowLen 4 2) → Fin 3,
        (modifiedHypergraph 2 2 (modifiedRowLen 4 2)).toHypergraph.IsProperColoring c := by
  have hs := le_modifiedRowLen (2 ^ 2) 2
  exact ⟨isUniform_modifiedHypergraph 2 2 (modifiedRowLen 4 2),
    modifiedHypergraph_not_isTwoColorable hs, modifiedHypergraph_not_hasPropertyB hs,
    modifiedHypergraph_isThreeColorable (by decide) (by decide)⟩

end ModifiedHypergraph

section CountingAndMainTheorem

private theorem choose_modifiedRowLen_lt {t q s : ℕ} (ht : 2 ≤ t) (hq : 1 ≤ q)
    (hs : s = modifiedRowLen t q) :
    (s.choose q : ℝ) <
      (2 : ℝ) ^ (1 + 2 * (q : ℝ) * Real.logb 2 (Real.exp 1) + ((t * q : ℕ) : ℝ)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne : (2 : ℝ) ≠ 1 := by norm_num
  have he_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have h2t : (4 : ℝ) ≤ (2 : ℝ) ^ t := by
    exact_mod_cast (show 2 ^ 2 ≤ 2 ^ t from Nat.pow_le_pow_right (by decide) ht)
  let x : ℝ := 1 / (Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ t)
  have hq_pos : (0 : ℝ) < q := by positivity
  have hfrac_lt : Real.exp 1 * (s : ℝ) / (q : ℝ) < Real.exp 1 ^ 2 * (2 : ℝ) ^ t * (1 + x) := by
    have hs_lt : (s : ℝ) < Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ t + 1 := hs ▸ modifiedRowLen_lt t q
    calc Real.exp 1 * (s : ℝ) / (q : ℝ)
        < Real.exp 1 * (Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ t + 1) / (q : ℝ) := by gcongr
      _ = Real.exp 1 ^ 2 * (2 : ℝ) ^ t * (1 + x) := by dsimp [x]; field_simp
  have hqx_le : (q : ℝ) * x ≤ 1 / 2 := by
    rw [show (q : ℝ) * x = 1 / (Real.exp 1 * (2 : ℝ) ^ t) by dsimp [x]; field_simp,
      div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h1x_pow : (1 + x) ^ q < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; exact he_lt
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hbase : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    exact (pow_le_pow_left₀ (by positivity) hbase q).trans_lt <|
      by rw [← Real.exp_nat_mul]; exact (Real.exp_le_exp.mpr hqx_le).trans_lt hexp
  have hmain : (Real.exp 1 * (s : ℝ) / (q : ℝ)) ^ q <
      (2 : ℝ) * (Real.exp 1 ^ 2 * (2 : ℝ) ^ t) ^ q := by
    have hpow := pow_lt_pow_left₀ hfrac_lt (by positivity) (by omega : q ≠ 0)
    rw [mul_pow] at hpow
    have hpos : 0 < (Real.exp 1 ^ 2 * (2 : ℝ) ^ t) ^ q := by positivity
    linarith [mul_lt_mul_of_pos_left h1x_pow hpos]
  have he_eq : ((Real.exp 1) ^ 2) ^ q = (2 : ℝ) ^ (2 * (q : ℝ) * Real.logb 2 (Real.exp 1)) := by
    rw [← pow_mul]; conv_lhs => rw [← Real.rpow_logb h2pos h2ne (Real.exp_pos 1)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]; push_cast; ring_nf
  calc (s.choose q : ℝ)
      ≤ (Real.exp 1 * (s : ℝ) / (q : ℝ)) ^ q := choose_le_exp_mul_div_pow s hq
    _ < (2 : ℝ) * (Real.exp 1 ^ 2 * (2 : ℝ) ^ t) ^ q := hmain
    _ = (2 : ℝ) ^ (1 : ℝ) * (((Real.exp 1) ^ 2) ^ q * ((2 : ℝ) ^ t) ^ q) := by
        rw [Real.rpow_one, mul_pow]
    _ = (2 : ℝ) ^ (1 + 2 * (q : ℝ) * Real.logb 2 (Real.exp 1) + ((t * q : ℕ) : ℝ)) := by
        rw [he_eq, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) (t * q),
          ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]; ring_nf

private theorem shiftGlobal_count_lt_two_rpow {h q s N : ℕ} (hh : 1 ≤ h) (hq : 1 ≤ q)
    (hs : s = modifiedRowLen (2 ^ h) q) {S : Finset (Fin (2 ^ h) → ZMod s)} {c : ℝ}
    (hc : (#S : ℝ) ≤ (2 : ℝ) ^ (c * (2 ^ h : ℝ) * (h : ℝ)))
    (hN : N ≤ (2 * 2 ^ h - 1).choose (2 ^ h) * (#S * s.choose q)) :
    (N : ℝ) < (2 : ℝ) ^ (2 * (2 ^ h : ℝ) + 1 + c * (2 ^ h : ℝ) * (h : ℝ) +
      2 * (q : ℝ) * Real.logb 2 (Real.exp 1) + ((2 ^ h * q : ℕ) : ℝ)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hNR : (N : ℝ) ≤ ((2 * 2 ^ h - 1).choose (2 ^ h) : ℝ) * ((#S : ℝ) * (s.choose q : ℝ)) := by
    exact_mod_cast hN
  by_cases hS0 : #S = 0
  · simp only [hS0, Nat.cast_zero, zero_mul, mul_zero] at hNR; exact hNR.trans_lt (by positivity)
  · have h2h : 2 ≤ 2 ^ h := (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by decide) hh
    have hrow_lt : ((2 * 2 ^ h - 1).choose (2 ^ h) : ℝ) < (2 : ℝ) ^ (2 * (2 ^ h : ℝ)) := by
      have hr := card_rowSubmatrix_lt_two_pow (Nat.one_le_two_pow (n := h))
      rw [← Real.rpow_natCast] at hr; push_cast at hr; exact hr
    have hqs : q ≤ s := by
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ h) := by exact_mod_cast Nat.one_le_two_pow (n := 2 ^ h)
      have hqr : (q : ℝ) ≤ Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ (2 ^ h) :=
        calc (q : ℝ) = 1 * (q : ℝ) * 1 := by ring
          _ ≤ Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ (2 ^ h) := by gcongr
      exact_mod_cast hqr.trans (hs ▸ le_modifiedRowLen (2 ^ h) q)
    have hprod_pos : 0 < (#S : ℝ) * (s.choose q : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS0)) (Nat.cast_pos.mpr (Nat.choose_pos hqs))
    have hlt := calc
      (N : ℝ) ≤ ((2 * 2 ^ h - 1).choose (2 ^ h) : ℝ) * ((#S : ℝ) * (s.choose q : ℝ)) := hNR
      _ < (2 : ℝ) ^ (2 * (2 ^ h : ℝ)) * ((#S : ℝ) * (s.choose q : ℝ)) :=
          mul_lt_mul_of_pos_right hrow_lt hprod_pos
      _ ≤ (2 : ℝ) ^ (2 * (2 ^ h : ℝ)) *
            ((2 : ℝ) ^ (c * (2 ^ h : ℝ) * (h : ℝ)) * (s.choose q : ℝ)) := by gcongr
      _ < (2 : ℝ) ^ (2 * (2 ^ h : ℝ)) * ((2 : ℝ) ^ (c * (2 ^ h : ℝ) * (h : ℝ)) *
            (2 : ℝ) ^ (1 + 2 * (q : ℝ) * Real.logb 2 (Real.exp 1) +
              ((2 ^ h * q : ℕ) : ℝ))) := by gcongr; exact choose_modifiedRowLen_lt h2h hq hs
    rwa [← Real.rpow_add h2pos, ← Real.rpow_add h2pos,
      show 2 * (2 ^ h : ℝ) + (c * (2 ^ h : ℝ) * (h : ℝ) +
        (1 + 2 * (q : ℝ) * Real.logb 2 (Real.exp 1) + ((2 ^ h * q : ℕ) : ℝ))) =
        2 * (2 ^ h : ℝ) + 1 + c * (2 ^ h : ℝ) * (h : ℝ) +
        2 * (q : ℝ) * Real.logb 2 (Real.exp 1) + ((2 ^ h * q : ℕ) : ℝ) by ring] at hlt

/-- Strict global edge-count upper bound for `modifiedHypergraph h q s` when `1 ≤ h`, `1 ≤ q`,
`s = modifiedRowLen (2 ^ h) q`, and `#(treeShiftHittingSet ...) ≤ 2 ^ (c * 2 ^ h * h)`. -/
theorem card_modifiedHypergraph_lt {h q s : ℕ} [NeZero s] (hh : 1 ≤ h) (hq : 1 ≤ q)
    (hs : s = modifiedRowLen (2 ^ h) q) {c : ℝ}
    (hc : (#(treeShiftHittingSet s h (1 / (2 ^ h : ℝ))) : ℝ) ≤
      (2 : ℝ) ^ (c * (2 ^ h : ℝ) * (h : ℝ))) :
    (#(modifiedHypergraph h q s).edges : ℝ) <
      (2 : ℝ) ^ (2 * (2 ^ h : ℝ) + 1 + c * (2 ^ h : ℝ) * (h : ℝ) +
        2 * (q : ℝ) * Real.logb 2 (Real.exp 1) + ((2 ^ h * q : ℕ) : ℝ)) :=
  shiftGlobal_count_lt_two_rpow hh hq hs hc
    (modifiedHypergraph_def h q s ▸ card_edges_shiftSetGlobalHypergraph_le (2 ^ h) q s _)

private theorem card_treeShiftHittingSet_le_rpow_logb {h s : ℕ} [NeZero s] (hh : 2 ≤ h) :
    (#(treeShiftHittingSet s h (1 / (2 ^ h : ℝ))) : ℝ) ≤
      (2 : ℝ) ^ ((h : ℝ) * Real.logb 2 (s : ℝ) +
        4 * SimpleGraph.rectangleHittingConst * (2 ^ h : ℝ) * (h : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne : (2 : ℝ) ≠ 1 := by norm_num
  let ε : ℝ := 1 / (2 ^ h : ℝ)
  set L : ℝ := ∑ k : Fin h, Real.logb 2 (1 / prop4Nu ε h (k.1 + 1))
  have hge4 : (4 : ℝ) ≤ (2 ^ h : ℝ) := by
    exact_mod_cast (show 2 ^ 2 ≤ 2 ^ h from Nat.pow_le_pow_right (by decide) hh)
  have hε_half : ε < 1 / 2 := by
    dsimp [ε]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsum_log : L < 3 * (2 ^ h : ℝ) * (h : ℝ) := by
    have hlog : Real.logb 2 (1 / ε) = (h : ℝ) := by
      dsimp [ε]; rw [one_div_one_div, ← Real.rpow_natCast, Real.logb_rpow h2pos h2ne]
    have hlt := sum_log_inv_prop4Nu_lt (by omega : 1 ≤ h) (by positivity) hε_half
    rw [hlog] at hlt; linarith
  have hC_pos := SimpleGraph.rectangleHittingConst_pos
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 1 ≤ h by omega)
  have hexp_le : SimpleGraph.rectangleHittingConst * (2 ^ h : ℝ) +
      SimpleGraph.rectangleHittingConst * L ≤
      4 * SimpleGraph.rectangleHittingConst * (2 ^ h : ℝ) * (h : ℝ) := by
    have h1 : (2 ^ h : ℝ) ≤ (2 ^ h : ℝ) * (h : ℝ) := le_mul_of_one_le_right (by positivity) hh1
    nlinarith
  have hs_pow : (s : ℝ) ^ h = (2 : ℝ) ^ ((h : ℝ) * Real.logb 2 (s : ℝ)) := by
    conv_lhs => rw [← Real.rpow_logb h2pos h2ne hs_pos]
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le, mul_comm]
  calc (#(treeShiftHittingSet s h ε) : ℝ)
      ≤ (#(treeHittingSet s h ε) : ℝ) :=
        Nat.cast_le.mpr (card_treeShiftHittingSet_le_card_treeHittingSet s h ε)
    _ ≤ (s : ℝ) ^ h * (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst * (2 ^ h : ℝ)) *
          (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst * L) :=
        card_treeHittingSet_le_prod (by positivity) (by linarith)
    _ = (2 : ℝ) ^ ((h : ℝ) * Real.logb 2 (s : ℝ) +
          (SimpleGraph.rectangleHittingConst * (2 ^ h : ℝ) +
            SimpleGraph.rectangleHittingConst * L)) := by
        rw [hs_pow, ← Real.rpow_add h2pos, ← Real.rpow_add h2pos, add_assoc]
    _ ≤ _ := by gcongr; norm_num

private theorem logb2_modifiedRowLen_le {t q s k : ℝ} (ht1 : 1 ≤ t) (hq : 1 ≤ q)
    (htk : t * q ≤ k) (hk4 : 4 ≤ k) (hs : s < 2 * Real.exp 1 * q * (2 : ℝ) ^ t)
    (hs_pos : 0 < s) : Real.logb 2 s ≤ t + (5 / 2 : ℝ) * Real.logb 2 k := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne : (2 : ℝ) ≠ 1 := by norm_num
  have hq_pos : 0 < q := by linarith
  have hlog2e : Real.logb 2 (2 * Real.exp 1) ≤ 3 :=
    (Real.logb_le_logb (b := 2) (by norm_num) (by positivity) (by positivity)).mpr
      (by norm_num; linarith [Real.exp_one_lt_d9]) |>.trans_eq (Real.logb_rpow h2pos h2ne)
  have hlogq : Real.logb 2 q ≤ Real.logb 2 k :=
    (Real.logb_le_logb (b := 2) (by norm_num) hq_pos (by linarith)).mpr (by nlinarith)
  have hlogk2 : 2 ≤ Real.logb 2 k := (Real.logb_rpow h2pos h2ne).symm.trans_le
    ((Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) (by linarith)).mpr
      (by norm_num; exact hk4))
  have hlogs := (Real.logb_le_logb (b := 2) (by norm_num) hs_pos (by positivity)).mpr hs.le
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) hq_pos.ne', Real.logb_rpow h2pos h2ne] at hlogs
  linarith

private theorem logb2_sq_le_sqrt_mul_logb2 {k : ℝ} (hk : 2 ≤ k) :
    (Real.logb 2 k) ^ 2 ≤ (8 / (Real.log 2) ^ 2) * Real.sqrt (k * Real.logb 2 k) := by
  have hk_pos : 0 < k := by linarith
  have hlog_nn : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log k) ^ 2 ≤ 8 * Real.sqrt k := by
    have hterm : (Real.log k / 2) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤
        ∑ i ∈ Finset.range 3, (Real.log k / 2) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ (Real.log k / 2) ^ i / (i.factorial : ℝ))
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
    have hexp : Real.exp (Real.log k / 2) = Real.sqrt k := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hk_pos]; ring_nf
    have h2 : (Real.log k / 2) ^ 2 / 2 ≤ Real.sqrt k := by
      simpa [Nat.factorial, hexp] using hterm.trans
        (Real.sum_le_exp_of_nonneg (div_nonneg hlog_nn (by norm_num)) 3)
    linarith
  have hlogk_ge1 : 1 ≤ Real.logb 2 k :=
    (Real.logb_self_eq_one (b := 2) (by norm_num)).symm ▸
      (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) hk_pos).mpr hk
  have hsqrt_le := Real.sqrt_le_sqrt (le_mul_of_one_le_right hk_pos.le hlogk_ge1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (Real.logb 2 k) ^ 2 = (Real.log k) ^ 2 / (Real.log 2) ^ 2 := by rw [Real.logb, div_pow]
    _ ≤ (8 * Real.sqrt k) / (Real.log 2) ^ 2 := div_le_div_of_nonneg_right hlog_sq (by positivity)
    _ ≤ (8 * Real.sqrt (k * Real.logb 2 k)) / (Real.log 2) ^ 2 := by gcongr
    _ = (8 / (Real.log 2) ^ 2) * Real.sqrt (k * Real.logb 2 k) := by ring

/-- Excess exponent above `k` in the modified construction when `t = 2 ^ h` and `k = t * q`. -/
noncomputable def modifiedExcessExponent (k t : ℝ) : ℝ :=
  2 * t + 1 + (1 + 4 * SimpleGraph.rectangleHittingConst) * t * Real.logb 2 t +
    (5 / 2) * Real.logb 2 t * Real.logb 2 k + 2 * (k / t) * Real.logb 2 (Real.exp 1)

/-- Definitional unfolding of `modifiedExcessExponent`. -/
theorem modifiedExcessExponent_def (k t : ℝ) :
    modifiedExcessExponent k t =
      2 * t + 1 + (1 + 4 * SimpleGraph.rectangleHittingConst) * t * Real.logb 2 t +
        (5 / 2) * Real.logb 2 t * Real.logb 2 k + 2 * (k / t) * Real.logb 2 (Real.exp 1) := by rfl

/-- Explicit constant for the `O(√(k log₂ k))` excess exponent when
`c₁ * √(k / log₂ k) ≤ t ≤ c₂ * √(k / log₂ k)`. -/
noncomputable def modifiedExcessUpperConst (c₁ c₂ : ℝ) : ℝ :=
  2 * c₂ + 1 +
    (1 + 4 * SimpleGraph.rectangleHittingConst) * c₂ * (|Real.logb 2 c₂| + 1 / 2) +
    (5 / 2) * (|Real.logb 2 c₂| + 1 / 2) * (8 / (Real.log 2) ^ 2) +
    2 * Real.logb 2 (Real.exp 1) / c₁

/-- Definitional unfolding of `modifiedExcessUpperConst`. -/
theorem modifiedExcessUpperConst_def (c₁ c₂ : ℝ) :
    modifiedExcessUpperConst c₁ c₂ =
      2 * c₂ + 1 +
        (1 + 4 * SimpleGraph.rectangleHittingConst) * c₂ * (|Real.logb 2 c₂| + 1 / 2) +
        (5 / 2) * (|Real.logb 2 c₂| + 1 / 2) * (8 / (Real.log 2) ^ 2) +
        2 * Real.logb 2 (Real.exp 1) / c₁ := by rfl

/-- `modifiedExcessUpperConst c₁ c₂` is strictly positive whenever `0 < c₁` and `0 < c₂`. -/
theorem modifiedExcessUpperConst_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < modifiedExcessUpperConst c₁ c₂ := by
  have hC := SimpleGraph.rectangleHittingConst_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogbe : 0 < Real.logb 2 (Real.exp 1) := by rw [Real.logb, Real.log_exp]; positivity
  rw [modifiedExcessUpperConst_def]; positivity

/-- `O(√(k log₂ k))` upper bound on `modifiedExcessExponent k t` in the optimal `t` window. -/
theorem modifiedExcessExponent_le_sqrt_log {k t c₁ c₂ : ℝ} (hk : 4 ≤ k) (hc₁ : 0 < c₁)
    (ht_lo : c₁ * Real.sqrt (k / Real.logb 2 k) ≤ t)
    (ht_hi : t ≤ c₂ * Real.sqrt (k / Real.logb 2 k)) :
    modifiedExcessExponent k t ≤
      modifiedExcessUpperConst c₁ c₂ * Real.sqrt (k * Real.logb 2 k) := by
  set L : ℝ := Real.logb 2 k
  set R : ℝ := Real.sqrt (k * L)
  have hk0 : 0 < k := by linarith
  have hL2 : 2 ≤ L := (Real.logb_rpow (by norm_num) (by norm_num)).symm.trans_le
    ((Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) hk0).mpr (by norm_num; exact hk))
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hR1 : 1 ≤ R := by simpa [R] using Real.sqrt_le_sqrt (show 1 ≤ k * L by nlinarith)
  have hsqrt_div_pos : 0 < Real.sqrt (k / L) := Real.sqrt_pos.mpr (div_pos hk0 hL_pos)
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hc₁ hsqrt_div_pos) ht_lo
  have hc₂_pos : 0 < c₂ :=
    (mul_pos_iff_of_pos_right hsqrt_div_pos).mp (lt_of_lt_of_le ht_pos ht_hi)
  have hterm1 : 2 * t ≤ 2 * c₂ * R := by
    have hle : Real.sqrt (k / L) ≤ R :=
      Real.sqrt_le_sqrt ((div_le_self hk0.le hL1).trans (le_mul_of_one_le_right hk0.le hL1))
    linarith [ht_hi.trans (mul_le_mul_of_nonneg_left hle hc₂_pos.le)]
  have hlogt_le : Real.logb 2 t ≤ (|Real.logb 2 c₂| + 1 / 2) * L := by
    have ht_le : t ≤ c₂ * Real.sqrt k := ht_hi.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self hk0.le hL1)) hc₂_pos.le)
    have hlog_le := (Real.logb_le_logb (b := 2) (by norm_num) ht_pos (by positivity)).mpr ht_le
    have hlog_sqrt : Real.logb 2 (Real.sqrt k) = (1 / 2 : ℝ) * L := by
      rw [Real.sqrt_eq_rpow, Real.logb, Real.log_rpow hk0]; dsimp [L]; rw [Real.logb]; ring
    rw [Real.logb_mul hc₂_pos.ne' (Real.sqrt_pos.mpr hk0).ne', hlog_sqrt] at hlog_le
    linarith [(le_abs_self (Real.logb 2 c₂)).trans (le_mul_of_one_le_right (abs_nonneg _) hL1)]
  have hRHC := SimpleGraph.rectangleHittingConst_pos
  have hterm3 : (1 + 4 * SimpleGraph.rectangleHittingConst) * t * Real.logb 2 t ≤
      (1 + 4 * SimpleGraph.rectangleHittingConst) * c₂ * (|Real.logb 2 c₂| + 1 / 2) * R := by
    by_cases hlt0 : 0 ≤ Real.logb 2 t
    · have hmul : Real.sqrt (k / L) * L = R := by
        conv_lhs => arg 2; rw [← Real.sqrt_sq hL_pos.le]
        rw [← Real.sqrt_mul (div_nonneg hk0.le hL_pos.le)]; congr 1; field_simp
      have hprod : t * Real.logb 2 t ≤ c₂ * (|Real.logb 2 c₂| + 1 / 2) * R :=
        (mul_le_mul ht_hi hlogt_le hlt0 (by positivity)).trans_eq (by rw [← hmul]; ring)
      nlinarith
    · push Not at hlt0
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlt0.le).trans (by positivity)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm4 : (5 / 2 : ℝ) * Real.logb 2 t * Real.logb 2 k ≤
      (5 / 2 : ℝ) * (|Real.logb 2 c₂| + 1 / 2) * (8 / (Real.log 2) ^ 2) * R := by
    by_cases hlt0 : 0 ≤ Real.logb 2 t
    · have hsq : Real.logb 2 t * L ≤
          (|Real.logb 2 c₂| + 1 / 2) * ((8 / (Real.log 2) ^ 2) * R) :=
        calc Real.logb 2 t * L ≤ (|Real.logb 2 c₂| + 1 / 2) * L * L :=
              mul_le_mul_of_nonneg_right hlogt_le hL_pos.le
          _ = (|Real.logb 2 c₂| + 1 / 2) * L ^ 2 := by ring
          _ ≤ (|Real.logb 2 c₂| + 1 / 2) * ((8 / (Real.log 2) ^ 2) * R) := by
              gcongr; exact logb2_sq_le_sqrt_mul_logb2 (by linarith)
      have h52 := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 5 / 2)
      dsimp only [L, R] at h52; linarith
    · push Not at hlt0
      exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hL_pos.le).trans (by positivity)
  have hlogbe_pos : 0 < Real.logb 2 (Real.exp 1) := by rw [Real.logb, Real.log_exp]; positivity
  have hterm5 : 2 * (k / t) * Real.logb 2 (Real.exp 1) ≤
      (2 * Real.logb 2 (Real.exp 1) / c₁) * R := by
    have hdiv : k / Real.sqrt (k / L) = R := by
      rw [div_eq_iff hsqrt_div_pos.ne', ← Real.sqrt_mul (mul_nonneg hk0.le hL_pos.le),
        show k * L * (k / L) = k ^ 2 by field_simp, Real.sqrt_sq hk0.le]
    have hkt : k / t ≤ (1 / c₁) * R :=
      (div_le_div_of_nonneg_left hk0.le (mul_pos hc₁ hsqrt_div_pos) ht_lo).trans_eq
        (by rw [← hdiv]; ring)
    have h1 := mul_le_mul_of_nonneg_right hkt (by positivity : 0 ≤ 2 * Real.logb 2 (Real.exp 1))
    linarith [show (1 / c₁) * R * (2 * Real.logb 2 (Real.exp 1)) =
        (2 * Real.logb 2 (Real.exp 1) / c₁) * R by ring,
      show (k / t) * (2 * Real.logb 2 (Real.exp 1)) =
        2 * (k / t) * Real.logb 2 (Real.exp 1) by ring]
  rw [modifiedExcessExponent_def, modifiedExcessUpperConst_def]
  dsimp only [L, R] at hterm1 hterm3 hterm4 hterm5 hR1
  linarith

/-- Universal `Ω(√(k log₂ k))` lower bound: for every `16 ≤ k` and `2 ≤ t`, the excess exponent
`modifiedExcessExponent k t` is at least `(1 / 4) * √(k log₂ k)`. -/
theorem modifiedExcessExponent_ge_sqrt_log {k t : ℝ} (hk : 16 ≤ k) (ht : 2 ≤ t) :
    (1 / 4 : ℝ) * Real.sqrt (k * Real.logb 2 k) ≤ modifiedExcessExponent k t := by
  set L : ℝ := Real.logb 2 k
  set R : ℝ := Real.sqrt (k * L)
  have hk0 : 0 < k := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogbe : 1 ≤ Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp, le_div_iff₀ hlog2_pos]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hL4 : 4 ≤ L := (Real.logb_rpow (by norm_num) (by norm_num)).symm.trans_le
    ((Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) hk0).mpr (by norm_num; exact hk))
  have hL_pos : 0 < L := by linarith
  have hlogt1 : 1 ≤ Real.logb 2 t := (Real.logb_self_eq_one (b := 2) (by norm_num)).symm ▸
    (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) (by linarith)).mpr ht
  have hRHC := SimpleGraph.rectangleHittingConst_pos
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  rw [modifiedExcessExponent_def]
  by_cases hcase : t ≤ Real.sqrt (k / L)
  · have hmul : Real.sqrt (k / L) * R = k := by
      rw [← Real.sqrt_mul (div_nonneg hk0.le hL_pos.le),
        show (k / L) * (k * L) = k ^ 2 by field_simp, Real.sqrt_sq hk0.le]
    have hR_le : R ≤ k / t := (le_div_iff₀ (by linarith)).mpr
      ((mul_le_mul_of_nonneg_left hcase (Real.sqrt_nonneg _)).trans_eq (by rw [mul_comm, hmul]))
    have hterm5 : R ≤ 2 * (k / t) * Real.logb 2 (Real.exp 1) := by
      nlinarith [le_mul_of_one_le_right (by positivity : 0 ≤ k / t) hlogbe]
    have hnn : 0 ≤ 2 * t + 1 + (1 + 4 * SimpleGraph.rectangleHittingConst) * t * Real.logb 2 t +
        (5 / 2 : ℝ) * Real.logb 2 t * L := by positivity
    dsimp only [L] at hnn; linarith
  · push Not at hcase
    set x : ℝ := Real.sqrt (Real.sqrt k)
    have hsqrt4 : 4 ≤ Real.sqrt k :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm ▸ Real.sqrt_le_sqrt (by linarith)
    have hx2 : 2 ≤ x :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm ▸ Real.sqrt_le_sqrt (by linarith)
    have hsqrt_k : x ^ 2 = Real.sqrt k := Real.sq_sqrt (Real.sqrt_nonneg k)
    have hx4 : x ^ 4 = k := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsqrt_k, Real.sq_sqrt hk0.le]
    have hL_eq : L = 4 * Real.logb 2 x := by
      dsimp [L]; rw [← hx4, Real.logb, Real.logb, Real.log_pow]; push_cast; ring
    have hL_le_sqrt : L ≤ Real.sqrt k := by
      have hlog_x : Real.log x ≤ Real.log 2 + (x / 2 - 1) := by
        have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < x / 2)
        rw [Real.log_div (by linarith) (by norm_num)] at h1; linarith
      have hsq : (4 + 4 * (x - 2)) * Real.log 2 ≤ x ^ 2 * Real.log 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (x - 2)]) hlog2_pos.le
      have h4log : 4 * Real.log x ≤ x ^ 2 * Real.log 2 := by nlinarith [Real.log_two_gt_d9]
      rw [hL_eq, Real.logb, mul_div_assoc', div_le_iff₀ hlog2_pos, ← hsqrt_k]
      exact h4log
    have hx_le_t : x ≤ t := by
      have hkl : Real.sqrt k ≤ k / L := (le_div_iff₀ hL_pos).mpr
        ((mul_le_mul_of_nonneg_left hL_le_sqrt (Real.sqrt_nonneg k)).trans_eq
          (Real.mul_self_sqrt hk0.le))
      exact (Real.sqrt_le_sqrt hkl).trans hcase.le
    have hlogx_le : (1 / 4 : ℝ) * L ≤ Real.logb 2 t := by
      have h1 : Real.logb 2 x ≤ Real.logb 2 t :=
        (Real.logb_le_logb (b := 2) (by norm_num) (by linarith) (by linarith)).mpr hx_le_t
      linarith
    have hmul : Real.sqrt (k / L) * L = R := by
      conv_lhs => arg 2; rw [← Real.sqrt_sq hL_pos.le]
      rw [← Real.sqrt_mul (div_nonneg hk0.le hL_pos.le)]; congr 1; field_simp
    have hprod : (1 / 4 : ℝ) * R ≤ t * Real.logb 2 t :=
      le_of_eq_of_le (by rw [← hmul]; ring)
        (mul_le_mul hcase.le hlogx_le (by positivity) (by positivity))
    have hterm3 : (1 / 4 : ℝ) * R ≤
        (1 + 4 * SimpleGraph.rectangleHittingConst) * t * Real.logb 2 t := by
      nlinarith [show 0 ≤ t * Real.logb 2 t by positivity]
    have hnn : 0 ≤ 2 * t + 1 + (5 / 2 : ℝ) * Real.logb 2 t * L +
        2 * (k / t) * Real.logb 2 (Real.exp 1) := by positivity
    dsimp only [L] at hnn; linarith

private theorem shiftGlobal_modified_count_lt {h q s N : ℕ} [NeZero s] (hh : 2 ≤ h) (hq : 1 ≤ q)
    (hs : s = modifiedRowLen (2 ^ h) q)
    (hN : N ≤ (2 * 2 ^ h - 1).choose (2 ^ h) *
      (#(treeShiftHittingSet s h (1 / (2 ^ h : ℝ))) * s.choose q)) :
    (N : ℝ) < (2 : ℝ) ^ (((2 ^ h * q : ℕ) : ℝ) +
      modifiedExcessExponent ((2 ^ h * q : ℕ) : ℝ) (2 ^ h : ℝ)) := by
  have h2h : 4 ≤ 2 ^ h := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by decide) hh
  have hk4 : (4 : ℝ) ≤ ((2 ^ h * q : ℕ) : ℝ) := by
    exact_mod_cast (show 4 ≤ 2 ^ h * q by nlinarith)
  have ht1 : (1 : ℝ) ≤ (2 : ℝ) ^ h := by exact_mod_cast (show 1 ≤ 2 ^ h by omega)
  have hs_lt : (s : ℝ) < 2 * Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ ((2 : ℝ) ^ h) := by
    have h0 := modifiedRowLen_lt_two_mul (2 ^ h) hq
    rw [← hs, ← Real.rpow_natCast (2 : ℝ) (2 ^ h), Nat.cast_pow, Nat.cast_ofNat] at h0; exact h0
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  have hlog_s :=
    logb2_modifiedRowLen_le ht1 (by exact_mod_cast hq) (by push_cast; rfl) hk4 hs_lt hs_pos
  set c : ℝ := 1 + 4 * SimpleGraph.rectangleHittingConst +
    (5 / 2 : ℝ) * Real.logb 2 ((2 ^ h * q : ℕ) : ℝ) / (2 : ℝ) ^ h
  have hc_hit : (#(treeShiftHittingSet s h (1 / (2 ^ h : ℝ))) : ℝ) ≤
      (2 : ℝ) ^ (c * (2 ^ h : ℝ) * (h : ℝ)) := by
    refine (card_treeShiftHittingSet_le_rpow_logb hh).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have ht_ne : (2 : ℝ) ^ h ≠ 0 := by positivity
    have hexp_eq : c * (2 ^ h : ℝ) * (h : ℝ) =
        (h : ℝ) * ((2 ^ h : ℝ) + (5 / 2 : ℝ) * Real.logb 2 ((2 ^ h * q : ℕ) : ℝ)) +
          4 * SimpleGraph.rectangleHittingConst * (2 ^ h : ℝ) * (h : ℝ) := by
      dsimp [c]; field_simp; ring
    rw [hexp_eq]; linarith [mul_le_mul_of_nonneg_left hlog_s (Nat.cast_nonneg h)]
  have hlt := shiftGlobal_count_lt_two_rpow (by omega : 1 ≤ h) hq hs hc_hit hN
  have hlogt : Real.logb 2 (2 ^ h : ℝ) = (h : ℝ) := by
    rw [← Real.rpow_natCast (2 : ℝ) h, Real.logb_rpow (by norm_num) (by norm_num)]
  have hq_eq : (q : ℝ) = ((2 ^ h * q : ℕ) : ℝ) / (2 : ℝ) ^ h := by push_cast; field_simp
  have hexp_eq : 2 * (2 ^ h : ℝ) + 1 + c * (2 ^ h : ℝ) * (h : ℝ) +
      2 * (q : ℝ) * Real.logb 2 (Real.exp 1) + ((2 ^ h * q : ℕ) : ℝ) =
      ((2 ^ h * q : ℕ) : ℝ) + modifiedExcessExponent ((2 ^ h * q : ℕ) : ℝ) (2 ^ h : ℝ) := by
    rw [modifiedExcessExponent_def, hlogt, ← hq_eq]
    have ht_ne : (2 : ℝ) ^ h ≠ 0 := by positivity
    dsimp [c]; field_simp; ring
  rwa [hexp_eq] at hlt

/-- **Complete modified `2 ^ (k + Θ(√(k log₂ k)))` hypergraph theorem** (Section 3.5, lines
686–727). In the `k = 2 ^ h * q` regime with `2 ≤ h`, `1 ≤ q`, `s = modifiedRowLen (2 ^ h) q`,
and `2 ^ h ∈ [c₁ * √(k / log₂ k), c₂ * √(k / log₂ k)]`, `modifiedHypergraph h q s` is `k`-uniform,
3-chromatic, and satisfies `2 ^ (k - 1) ≤ #edges < 2 ^ (k + C * √(k log₂ k))`. -/
theorem modifiedHypergraph_sqrt_log_regime {h q s : ℕ} [NeZero s] (hh : 2 ≤ h) (hq : 1 ≤ q)
    (hs : s = modifiedRowLen (2 ^ h) q) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (ht_lo : c₁ * Real.sqrt (((2 ^ h * q : ℕ) : ℝ) / Real.logb 2 ((2 ^ h * q : ℕ) : ℝ)) ≤
      (2 ^ h : ℝ))
    (ht_hi : (2 ^ h : ℝ) ≤
      c₂ * Real.sqrt (((2 ^ h * q : ℕ) : ℝ) / Real.logb 2 ((2 ^ h * q : ℕ) : ℝ))) :
    (modifiedHypergraph h q s).toHypergraph.IsUniform (2 ^ h * q) ∧
      ¬ (modifiedHypergraph h q s).toHypergraph.IsTwoColorable ∧
      (∃ c : MatrixVertex (2 ^ h) s → Fin 3,
        (modifiedHypergraph h q s).toHypergraph.IsProperColoring c) ∧
      (2 : ℝ) ^ (((2 ^ h * q : ℕ) : ℝ) - 1) ≤ (#(modifiedHypergraph h q s).edges : ℝ) ∧
      (#(modifiedHypergraph h q s).edges : ℝ) <
        (2 : ℝ) ^ (((2 ^ h * q : ℕ) : ℝ) +
          modifiedExcessUpperConst c₁ c₂ *
            Real.sqrt (((2 ^ h * q : ℕ) : ℝ) * Real.logb 2 ((2 ^ h * q : ℕ) : ℝ))) := by
  have hh1 : 1 ≤ h := by omega
  have h2h : 4 ≤ 2 ^ h := (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by decide) hh
  have hs_ge : Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ (2 ^ h) ≤ (s : ℝ) :=
    hs ▸ le_modifiedRowLen (2 ^ h) q
  have hnotB := modifiedHypergraph_not_hasPropertyB hs_ge
  refine ⟨isUniform_modifiedHypergraph h q s, modifiedHypergraph_not_isTwoColorable hs_ge,
    modifiedHypergraph_isThreeColorable hh1 hq, ?_, ?_⟩
  · have hk2 : 2 ≤ 2 ^ h * q := by nlinarith
    have herd : 2 ^ (2 ^ h * q - 1) ≤ #(modifiedHypergraph h q s).edges := by
      by_contra! hlt
      exact hnotB (TauCeti.UniformHypergraph.hasPropertyB_of_card_edges_lt _ hk2 hlt)
    rw [show (((2 ^ h * q : ℕ) : ℝ) - 1) = ((2 ^ h * q - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega), Nat.cast_one], Real.rpow_natCast]
    exact_mod_cast herd
  · have hle : #(modifiedHypergraph h q s).edges ≤
        (2 * 2 ^ h - 1).choose (2 ^ h) *
          (#(treeShiftHittingSet s h (1 / (2 ^ h : ℝ))) * s.choose q) := by
      rw [modifiedHypergraph_def]; exact card_edges_shiftSetGlobalHypergraph_le (2 ^ h) q s _
    have hk4 : (4 : ℝ) ≤ ((2 ^ h * q : ℕ) : ℝ) := by
      exact_mod_cast (show 4 ≤ 2 ^ h * q by nlinarith)
    exact (shiftGlobal_modified_count_lt hh hq hs hle).trans_le
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (add_le_add_right (modifiedExcessExponent_le_sqrt_log hk4 hc₁ ht_lo ht_hi) _))

end CountingAndMainTheorem

section TrimmedModifiedHypergraph

private theorem submatrixKey_injective (t s : ℕ) [NeZero s] :
    Function.Injective (fun p : SubmatrixVertex t s ↦ p.1.1 * s + p.2.val) := by
  rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ h
  have h' : i₁.1 * s + y₁.val = i₂.1 * s + y₂.val := h
  have h1 := ZMod.val_lt y₁
  have h2 := ZMod.val_lt y₂
  have hi : i₁.1 = i₂.1 := by
    rcases lt_trichotomy i₁.1 i₂.1 with hlt | heq | hgt
    · have := Nat.mul_le_mul_right s hlt; rw [Nat.succ_mul] at this; omega
    · exact heq
    · have := Nat.mul_le_mul_right s hgt; rw [Nat.succ_mul] at this; omega
  exact Prod.ext (Fin.ext hi) (ZMod.val_injective s (Nat.add_left_cancel (hi ▸ h')))

/-- Trimmed submatrix edge obtained from `submatrixEdge σ I` by dropping the first `r`
middle-row vertices (`1 ≤ p.1.1 ≤ t - 2`) in row-major order while retaining rows `0` and
`t - 1`. -/
def trimSubmatrixEdge (t s r : ℕ) (σ : Fin t → ZMod s)
    (I : Finset (ZMod s)) : Finset (SubmatrixVertex t s) :=
  let key : SubmatrixVertex t s → ℕ := fun p ↦ p.1.1 * s + p.2.val
  let e := submatrixEdge σ I
  let mid := e.filter (fun p ↦ 1 ≤ p.1.1 ∧ p.1.1 ≤ t - 2)
  let keepKeys : Finset ℕ := (((mid.image key).sort (· ≤ ·)).drop r).toFinset
  e.filter (fun p : SubmatrixVertex t s ↦ ¬ (1 ≤ p.1.1 ∧ p.1.1 ≤ t - 2) ∨ key p ∈ keepKeys)

/-- Membership characterization for `trimSubmatrixEdge`. -/
@[simp, grind =] theorem mem_trimSubmatrixEdge_iff {t s r : ℕ} {σ : Fin t → ZMod s}
    {I : Finset (ZMod s)} {p : SubmatrixVertex t s} :
    p ∈ trimSubmatrixEdge t s r σ I ↔
      p ∈ submatrixEdge σ I ∧ (¬ (1 ≤ p.1.1 ∧ p.1.1 ≤ t - 2) ∨
        p.1.1 * s + p.2.val ∈
          ((((submatrixEdge σ I).filter (fun q ↦ 1 ≤ q.1.1 ∧ q.1.1 ≤ t - 2)).image
            (fun q ↦ q.1.1 * s + q.2.val)).sort (· ≤ ·)).drop r) := by
  simp [trimSubmatrixEdge]

/-- Every vertex of `trimSubmatrixEdge t s r σ I` belongs to `submatrixEdge σ I`. -/
theorem trimSubmatrixEdge_subset (t s r : ℕ) (σ : Fin t → ZMod s)
    (I : Finset (ZMod s)) : trimSubmatrixEdge t s r σ I ⊆ submatrixEdge σ I :=
  fun _ hp ↦ (mem_trimSubmatrixEdge_iff.mp hp).1

/-- Trimming preserves every vertex of `submatrixEdge σ I` in row `0`. -/
theorem mem_trimSubmatrixEdge_of_row_zero {t s r : ℕ} {σ : Fin t → ZMod s}
    {I : Finset (ZMod s)} {p : SubmatrixVertex t s} (hp : p ∈ submatrixEdge σ I)
    (h0 : p.1.1 = 0) : p ∈ trimSubmatrixEdge t s r σ I :=
  mem_trimSubmatrixEdge_iff.mpr ⟨hp, Or.inl (by omega)⟩

/-- Trimming preserves every vertex of `submatrixEdge σ I` in row `t - 1` when `2 ≤ t`. -/
theorem mem_trimSubmatrixEdge_of_row_last {t s r : ℕ} (ht : 2 ≤ t)
    {σ : Fin t → ZMod s} {I : Finset (ZMod s)} {p : SubmatrixVertex t s}
    (hp : p ∈ submatrixEdge σ I) (hlast : p.1.1 = t - 1) :
    p ∈ trimSubmatrixEdge t s r σ I :=
  mem_trimSubmatrixEdge_iff.mpr ⟨hp, Or.inl (by omega)⟩

private def trimShiftEmb {t s : ℕ} (σ : Fin t → ZMod s) :
    (Fin t × ZMod s) ↪ SubmatrixVertex t s where
  toFun p := (p.1, p.2 - σ p.1)
  inj' p q h := by
    rcases p with ⟨i, y₁⟩; rcases q with ⟨j, y₂⟩
    injection h with hij hy; subst hij; exact Prod.ext rfl (sub_left_inj.mp hy)

@[simp] private theorem trimShiftEmb_apply {t s : ℕ} (σ : Fin t → ZMod s) (p : Fin t × ZMod s) :
    trimShiftEmb σ p = (p.1, p.2 - σ p.1) := by rfl

/-- Exact cardinality `#(trimSubmatrixEdge t s r σ I) = t * q - r` whenever `2 ≤ t`,
`r ≤ (t - 2) * q`, and `#I = q`. -/
theorem card_trimSubmatrixEdge {t q s r : ℕ} [NeZero s] (ht : 2 ≤ t) (hr : r ≤ (t - 2) * q)
    {σ : Fin t → ZMod s} {I : Finset (ZMod s)} (hI : #I = q) :
    #(trimSubmatrixEdge t s r σ I) = t * q - r := by
  let key : SubmatrixVertex t s → ℕ := fun p ↦ p.1.1 * s + p.2.val
  let isMid : SubmatrixVertex t s → Prop := fun p ↦ 1 ≤ p.1.1 ∧ p.1.1 ≤ t - 2
  let e := submatrixEdge σ I
  let mid := e.filter isMid
  let outer := e.filter (fun p ↦ ¬ isMid p)
  let keys := mid.image key
  let keepKeys := ((keys.sort (· ≤ ·)).drop r).toFinset
  let midKeep := mid.filter (fun p ↦ key p ∈ keepKeys)
  have hsplit : trimSubmatrixEdge t s r σ I = outer ∪ midKeep := by
    ext p; simp only [mem_trimSubmatrixEdge_iff, outer, midKeep, mid, e, Finset.mem_union,
      Finset.mem_filter, isMid, key, keepKeys, keys, List.mem_toFinset]; tauto
  have hdisj : Disjoint outer midKeep := Finset.disjoint_left.mpr fun p hpo hpm ↦
    (Finset.mem_filter.mp hpo).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hpm).1).2
  have hsum : #outer + #mid = t * q := by
    simpa [outer, mid, e, card_submatrixEdge, hI, add_comm] using
      Finset.card_filter_add_card_filter_not (s := e) (p := isMid)
  let midRows : Finset (Fin t) := Finset.univ.filter (fun i ↦ 1 ≤ i.1 ∧ i.1 ≤ t - 2)
  have houterRows : Finset.univ.filter (fun i : Fin t ↦ ¬ (1 ≤ i.1 ∧ i.1 ≤ t - 2)) =
      {⟨0, by omega⟩, ⟨t - 1, by omega⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  have hmidRows_card : #midRows = t - 2 := by
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin t))) (p := fun i ↦ 1 ≤ i.1 ∧ i.1 ≤ t - 2)
    rw [houterRows, Finset.card_pair (by simp [Fin.ext_iff]; omega),
      Finset.card_univ, Fintype.card_fin] at hcard
    change #midRows + 2 = t at hcard; omega
  have hmid_eq : mid = (midRows ×ˢ I).map (trimShiftEmb σ) := by
    ext p; simp only [mid, e, isMid, midRows, Finset.mem_filter, mem_submatrixEdge_iff,
      Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and, trimShiftEmb_apply,
      Prod.exists]
    exact ⟨fun ⟨hpI, hp1, hp2⟩ ↦ ⟨p.1, p.2 + σ p.1, ⟨⟨hp1, hp2⟩, hpI⟩, Prod.ext rfl (by simp)⟩,
      fun ⟨i, y, ⟨⟨hi1, hi2⟩, hyI⟩, heq⟩ ↦ by subst heq; exact ⟨by simpa using hyI, hi1, hi2⟩⟩
  have hmid_card : #mid = (t - 2) * q := by
    rw [hmid_eq, Finset.card_map, Finset.card_product, hmidRows_card, hI]
  have hkeys_card : #keys = #mid :=
    Finset.card_image_of_injective mid (submatrixKey_injective t s)
  have hkeepKeys_card : #keepKeys = #mid - r := by
    dsimp [keepKeys]
    rw [List.toFinset_card_of_nodup ((keys.sort_nodup (· ≤ ·)).sublist (List.drop_sublist r _)),
      List.length_drop, Finset.length_sort, hkeys_card]
  have himg_eq : midKeep.image key = keepKeys := by
    ext x; simp only [Finset.mem_image, midKeep, Finset.mem_filter]
    refine ⟨fun ⟨p, ⟨_, hp⟩, heq⟩ ↦ heq ▸ hp, fun hx ↦ ?_⟩
    rcases Finset.mem_image.mp ((keys.mem_sort (· ≤ ·)).mp
      (List.mem_of_mem_drop (List.mem_toFinset.mp hx))) with ⟨p, hpm, rfl⟩
    exact ⟨p, ⟨hpm, hx⟩, rfl⟩
  have hmidKeep_card : #midKeep = #mid - r := by
    rw [← Finset.card_image_of_injective midKeep (submatrixKey_injective t s), himg_eq,
      hkeepKeys_card]
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hmidKeep_card]; omega

/-- Trimmed `(2 ^ h * q - r)`-uniform submatrix hypergraph on `SubmatrixVertex (2 ^ h) s`. -/
noncomputable def trimmedModifiedSubmatrixHypergraph (h q s r : ℕ) [NeZero s]
    (hh : 2 ≤ h) (hr : r ≤ (2 ^ h - 2) * q) :
    TauCeti.UniformHypergraph (2 ^ h * q - r) (SubmatrixVertex (2 ^ h) s) where
  edges := (treeShiftHittingSet s h (1 / (2 ^ h : ℝ)) ×ˢ
      (Finset.univ : Finset (ZMod s)).powersetCard q).image
    (fun p ↦ trimSubmatrixEdge (2 ^ h) s r p.1 p.2)
  edge_card e he := by
    rcases Finset.mem_image.mp he with ⟨⟨σ, I⟩, hmem, rfl⟩
    exact card_trimSubmatrixEdge
      ((show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ h))
      hr (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).2).2

/-- Trimmed `(2 ^ h * q - r)`-uniform global hypergraph on `MatrixVertex (2 ^ h) s`. -/
noncomputable def trimmedModifiedHypergraph (h q s r : ℕ) [NeZero s]
    (hh : 2 ≤ h) (hr : r ≤ (2 ^ h - 2) * q) :
    TauCeti.UniformHypergraph (2 ^ h * q - r) (MatrixVertex (2 ^ h) s) where
  edges := Finset.univ.biUnion (fun M : RowSubmatrix (2 ^ h) ↦
    (trimmedModifiedSubmatrixHypergraph h q s r hh hr).edges.image (liftSubmatrixEdge M))
  edge_card e he := by
    rcases Finset.mem_biUnion.mp he with ⟨M, -, heM⟩
    rcases Finset.mem_image.mp heM with ⟨f, hf, rfl⟩
    rw [card_liftSubmatrixEdge, (trimmedModifiedSubmatrixHypergraph h q s r hh hr).edge_card f hf]

/-- `(trimmedModifiedHypergraph h q s r hh hr).toHypergraph` is `(2 ^ h * q - r)`-uniform. -/
theorem isUniform_trimmedModifiedHypergraph {h q s r : ℕ} [NeZero s]
    (hh : 2 ≤ h) (hr : r ≤ (2 ^ h - 2) * q) :
    (trimmedModifiedHypergraph h q s r hh hr).toHypergraph.IsUniform (2 ^ h * q - r) :=
  (trimmedModifiedHypergraph h q s r hh hr).isUniform_toHypergraph

/-- Non-2-colorability of `trimmedModifiedHypergraph` whenever `e * q * 2 ^ (2 ^ h) ≤ s`. -/
theorem trimmedModifiedHypergraph_not_isTwoColorable {h q s r : ℕ} [NeZero s]
    (hh : 2 ≤ h) (hr : r ≤ (2 ^ h - 2) * q)
    (hs : Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ (2 ^ h) ≤ (s : ℝ)) :
    ¬ (trimmedModifiedHypergraph h q s r hh hr).toHypergraph.IsTwoColorable := by
  rw [Hypergraph.isTwoColorable_iff]; rintro ⟨c, hc⟩
  rcases exists_isConsistentlyDominatedBy_submatrix (Nat.one_le_two_pow (n := h)) c with
    ⟨M, b, hMb⟩
  let C : SubmatrixVertex (2 ^ h) s → Bool :=
    if b then restrictColoring M c else fun p ↦ !restrictColoring M c p
  have hC : IsRedDominated C := by
    cases b
    · exact isRedDominated_flip_iff.mpr hMb
    · exact isRedDominated_iff.mpr hMb
  rcases exists_shift_mem_treeShiftHittingSet_monoCols_ge hs hC with ⟨σ, hσ, hq⟩
  have hq' : q ≤ #(monoCols (restrictColoring M c) b σ) := by
    cases b <;> simpa [C, monoCols_flip_false] using hq
  rcases Finset.exists_subset_card_eq hq' with ⟨I, hIsub, hIcard⟩
  let f := trimSubmatrixEdge (2 ^ h) s r σ I
  have hf_sub : f ∈ (trimmedModifiedSubmatrixHypergraph h q s r hh hr).edges :=
    Finset.mem_image.mpr ⟨(σ, I), Finset.mem_product.mpr ⟨hσ,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩⟩, rfl⟩
  have he : liftSubmatrixEdge M f ∈ (trimmedModifiedHypergraph h q s r hh hr).edges :=
    Finset.mem_biUnion.mpr ⟨M, Finset.mem_univ M, Finset.mem_image.mpr ⟨f, hf_sub, rfl⟩⟩
  rcases hc _ (TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr he) with
    ⟨u, hu, v, hv, huv⟩
  rcases mem_liftSubmatrixEdge_iff.mp (Finset.mem_coe.mp hu) with ⟨pu, hpu, rfl⟩
  rcases mem_liftSubmatrixEdge_iff.mp (Finset.mem_coe.mp hv) with ⟨pv, hpv, rfl⟩
  have hcu : c (M pu.1, pu.2) = b := by
    simpa [restrictColoring_apply] using
      color_eq_of_mem_submatrixEdge hIsub (trimSubmatrixEdge_subset (2 ^ h) s r σ I hpu)
  have hcv : c (M pv.1, pv.2) = b := by
    simpa [restrictColoring_apply] using
      color_eq_of_mem_submatrixEdge hIsub (trimSubmatrixEdge_subset (2 ^ h) s r σ I hpv)
  exact huv (hcu.trans hcv.symm)

/-- Failure of Property B for `trimmedModifiedHypergraph`. -/
theorem trimmedModifiedHypergraph_not_hasPropertyB {h q s r : ℕ} [NeZero s]
    (hh : 2 ≤ h) (hr : r ≤ (2 ^ h - 2) * q)
    (hs : Real.exp 1 * (q : ℝ) * (2 : ℝ) ^ (2 ^ h) ≤ (s : ℝ)) :
    ¬ (trimmedModifiedHypergraph h q s r hh hr).toHypergraph.HasPropertyB := by
  rw [← isTwoColorable_toHypergraph_iff_hasPropertyB]
  exact trimmedModifiedHypergraph_not_isTwoColorable hh hr hs

/-- 3-colorability of `trimmedModifiedHypergraph` whenever `1 ≤ q`. -/
theorem trimmedModifiedHypergraph_isThreeColorable {h q s r : ℕ} [NeZero s]
    (hh : 2 ≤ h) (hq : 1 ≤ q) (hr : r ≤ (2 ^ h - 2) * q) :
    ∃ c : MatrixVertex (2 ^ h) s → Fin 3,
      (trimmedModifiedHypergraph h q s r hh hr).toHypergraph.IsProperColoring c := by
  refine ⟨rowThreeColoring, ?_⟩
  rw [Hypergraph.isProperColoring_def,
    (trimmedModifiedHypergraph h q s r hh hr).toHypergraph_edgeSet]
  rintro _ ⟨e, he, rfl⟩
  rcases Finset.mem_biUnion.mp he with ⟨M, -, heM⟩
  rcases Finset.mem_image.mp heM with ⟨f, hf, rfl⟩
  rcases Finset.mem_image.mp hf with ⟨⟨σ, I⟩, hmem, rfl⟩
  have hIcard : #I = q := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).2).2
  rcases Finset.card_pos.mp (by omega : 0 < #I) with ⟨y, hy⟩
  have h2h : 2 ≤ 2 ^ h :=
    (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ h)
  let i₀ : Fin (2 ^ h) := ⟨0, by positivity⟩
  let i₁ : Fin (2 ^ h) := ⟨2 ^ h - 1, by omega⟩
  have hp₀_mem : (i₀, y - σ i₀) ∈ submatrixEdge σ I :=
    mem_submatrixEdge_iff.mpr (by simpa [i₀] using hy)
  have hp₁_mem : (i₁, y - σ i₁) ∈ submatrixEdge σ I :=
    mem_submatrixEdge_iff.mpr (by simpa [i₁] using hy)
  have hp₀ := mem_trimSubmatrixEdge_of_row_zero (r := r) hp₀_mem rfl
  have hp₁ := mem_trimSubmatrixEdge_of_row_last (r := r) h2h hp₁_mem rfl
  exact ⟨(M i₀, y - σ i₀),
    Finset.mem_coe.mpr (mem_liftSubmatrixEdge_iff.mpr ⟨(i₀, y - σ i₀), hp₀, rfl⟩),
    (M i₁, y - σ i₁),
    Finset.mem_coe.mpr (mem_liftSubmatrixEdge_iff.mpr ⟨(i₁, y - σ i₁), hp₁, rfl⟩),
    rowThreeColoring_first_ne_last h2h M (y - σ i₀) (y - σ i₁)⟩

private theorem card_trimmedModifiedHypergraph_le {h q s r : ℕ} [NeZero s]
    (hh : 2 ≤ h) (hr : r ≤ (2 ^ h - 2) * q) :
    #(trimmedModifiedHypergraph h q s r hh hr).edges ≤
      (2 * 2 ^ h - 1).choose (2 ^ h) *
        (#(treeShiftHittingSet s h (1 / (2 ^ h : ℝ))) * s.choose q) := by
  have hsub : #(trimmedModifiedSubmatrixHypergraph h q s r hh hr).edges ≤
      #(treeShiftHittingSet s h (1 / (2 ^ h : ℝ))) * s.choose q :=
    Finset.card_image_le.trans_eq (by simp [Finset.card_product])
  calc #(trimmedModifiedHypergraph h q s r hh hr).edges
      ≤ ∑ M : RowSubmatrix (2 ^ h),
          #((trimmedModifiedSubmatrixHypergraph h q s r hh hr).edges.image
            (liftSubmatrixEdge M)) := Finset.card_biUnion_le
    _ ≤ ∑ _M : RowSubmatrix (2 ^ h),
          (#(treeShiftHittingSet s h (1 / (2 ^ h : ℝ))) * s.choose q) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans hsub
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_rowSubmatrix, smul_eq_mul]

private theorem two_mul_add_two_le_two_pow {n : ℕ} (hn : 4 ≤ n) : 2 * n + 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h4 | hlt
    · have hn3 : n = 3 := by omega
      rw [hn3]; norm_num
    · have ih' := ih (by omega); rw [pow_succ']; omega

private theorem trimmed_sqrt_log_excess_le {k t q : ℕ} (hk : 4 ≤ k)
    (htq_le : t * q ≤ k + t) (hq_ge : k ≤ t * q) (ht_lt : t < k)
    (ht_lo : (1 / 2 : ℝ) * Real.sqrt ((k : ℝ) / Real.logb 2 (k : ℝ)) ≤ (t : ℝ))
    (ht_hi : (t : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) / Real.logb 2 (k : ℝ))) :
    ((t * q : ℕ) : ℝ) + modifiedExcessExponent ((t * q : ℕ) : ℝ) (t : ℝ) ≤
      (k : ℝ) + (2 + 2 * modifiedExcessUpperConst (1 / 4) 4) *
        Real.sqrt ((k : ℝ) * Real.logb 2 (k : ℝ)) := by
  set k' : ℝ := ((t * q : ℕ) : ℝ)
  set L : ℝ := Real.logb 2 (k : ℝ)
  set L' : ℝ := Real.logb 2 k'
  set R : ℝ := Real.sqrt ((k : ℝ) * L)
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne : (2 : ℝ) ≠ 1 := by norm_num
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_le_k' : (k : ℝ) ≤ k' := by dsimp [k']; exact_mod_cast hq_ge
  have hk'_le_2k : k' ≤ 2 * (k : ℝ) := by dsimp [k']; exact_mod_cast (by omega : t * q ≤ 2 * k)
  have hL2 : 2 ≤ L := (Real.logb_rpow h2pos h2ne).symm.trans_le
    ((Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) (by linarith)).mpr
      (by norm_num; exact hk))
  have hL_le_L' : L ≤ L' :=
    (Real.logb_le_logb (b := 2) (by norm_num) (by linarith) (by linarith)).mpr hk_le_k'
  have hL'_le : L' ≤ (3 / 2 : ℝ) * L := by
    have h1 :=
      (Real.logb_le_logb (b := 2) (by norm_num) (by linarith) (by linarith)).mpr hk'_le_2k
    rw [Real.logb_mul (by norm_num) (by linarith),
      Real.logb_self_eq_one (b := 2) (by norm_num)] at h1
    linarith
  have hL_pos : 0 < L := by linarith
  have hL'_pos : 0 < L' := by linarith
  have hsqrt4 (x : ℝ) : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht_lo' : (1 / 4 : ℝ) * Real.sqrt (k' / L') ≤ (t : ℝ) := by
    have hdiv : k' / L' ≤ 4 * ((k : ℝ) / L) := by
      rw [show 4 * ((k : ℝ) / L) = (4 * (k : ℝ)) / L by ring, div_le_div_iff₀ hL'_pos hL_pos]
      exact (mul_le_mul hk'_le_2k hL_le_L' hL_pos.le (by positivity)).trans
        (by nlinarith [mul_pos (by linarith : (0 : ℝ) < k) hL'_pos])
    have hs1 : Real.sqrt (k' / L') ≤ 2 * Real.sqrt ((k : ℝ) / L) :=
      (Real.sqrt_le_sqrt hdiv).trans_eq (hsqrt4 _)
    linarith
  have ht_hi' : (t : ℝ) ≤ 4 * Real.sqrt (k' / L') := by
    have hdiv : (k : ℝ) / L ≤ 4 * (k' / L') := by
      rw [show 4 * (k' / L') = (4 * k') / L' by ring, div_le_div_iff₀ hL_pos hL'_pos]
      exact (mul_le_mul hk_le_k' hL'_le hL'_pos.le (by positivity)).trans
        (by nlinarith [mul_pos (by linarith : (0 : ℝ) < k') hL_pos])
    have hs2 : Real.sqrt ((k : ℝ) / L) ≤ 2 * Real.sqrt (k' / L') :=
      (Real.sqrt_le_sqrt hdiv).trans_eq (hsqrt4 _)
    linarith
  have hR'_le : Real.sqrt (k' * L') ≤ 2 * R := by
    have hm : k' * L' ≤ 4 * ((k : ℝ) * L) :=
      (mul_le_mul hk'_le_2k hL'_le hL'_pos.le (by positivity)).trans
        (by nlinarith [mul_pos (by linarith : (0 : ℝ) < k) hL_pos])
    exact (Real.sqrt_le_sqrt hm).trans_eq (hsqrt4 _)
  have hex :=
    modifiedExcessExponent_le_sqrt_log (by linarith : 4 ≤ k') (by norm_num) ht_lo' ht_hi'
  have hCpos :=
    modifiedExcessUpperConst_pos (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 4)
  have hex2 : modifiedExcessExponent k' (t : ℝ) ≤ 2 * modifiedExcessUpperConst (1 / 4) 4 * R :=
    calc modifiedExcessExponent k' (t : ℝ)
        ≤ modifiedExcessUpperConst (1 / 4) 4 * Real.sqrt (k' * L') := hex
      _ ≤ modifiedExcessUpperConst (1 / 4) 4 * (2 * R) :=
          mul_le_mul_of_nonneg_left hR'_le hCpos.le
      _ = 2 * modifiedExcessUpperConst (1 / 4) 4 * R := by ring
  have hk'_add : k' ≤ (k : ℝ) + 2 * R := by
    have hsqrt_le : Real.sqrt ((k : ℝ) / L) ≤ R :=
      Real.sqrt_le_sqrt ((div_le_self (by linarith) (by linarith)).trans
        (le_mul_of_one_le_right (by linarith) (by linarith)))
    have hktR : k' ≤ (k : ℝ) + (t : ℝ) := by dsimp [k']; exact_mod_cast htq_le
    linarith
  dsimp only [k', R] at hex2 hk'_add
  linarith

/-- **Unconditional general-`k` theorem** (Introduction, line 209 & Section 3.5, line 727).
There exist `K₀ : ℕ` and `C > 0` such that for every `k ≥ K₀`, there exists a finite `k`-uniform
hypergraph which is 3-chromatic and has between `2 ^ (k - 1)` and `2 ^ (k + C * √(k log₂ k))`
hyperedges. -/
theorem exists_threeChromatic_hypergraph_sqrt_log_bound :
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ k : ℕ, K₀ ≤ k →
        ∃ (V : Type) (_ : Fintype V) (H : TauCeti.UniformHypergraph k V),
          ¬ H.toHypergraph.IsTwoColorable ∧
            (∃ c : V → Fin 3, H.toHypergraph.IsProperColoring c) ∧
            (2 : ℝ) ^ ((k : ℝ) - 1) ≤ (#H.edges : ℝ) ∧
            (#H.edges : ℝ) <
              (2 : ℝ) ^ ((k : ℝ) + C * Real.sqrt ((k : ℝ) * Real.logb 2 (k : ℝ))) := by
  refine ⟨2 ^ 20, 2 + 2 * modifiedExcessUpperConst (1 / 4) 4, ?_, fun k hk ↦ ?_⟩
  · have hCpos := modifiedExcessUpperConst_pos
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 4)
    positivity
  · set m : ℕ := Nat.log 2 k
    set lm : ℕ := Nat.log 2 m
    set h : ℕ := (m - lm) / 2
    set t : ℕ := 2 ^ h
    set q : ℕ := (k + t - 1) / t
    set r : ℕ := t * q - k
    set s : ℕ := modifiedRowLen t q
    have hm20 : 20 ≤ m := Nat.le_log_of_pow_le (by decide) hk
    have hlm4 : 4 ≤ lm := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 4 ≤ m)
    have h2lm_le_m : 2 ^ lm ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hm_lt_2lm1 : m < 2 ^ (lm + 1) := Nat.lt_pow_succ_log_self (by decide) m
    have h2m_le_k : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hk_lt_2m1 : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
    have hlm_bound : 2 * lm + 2 ≤ m := (two_mul_add_two_le_two_pow hlm4).trans h2lm_le_m
    have hh5 : 5 ≤ h := by omega
    have hh2 : 2 ≤ h := by omega
    have ht32 : 32 ≤ t := (show 32 = 2 ^ 5 by norm_num) ▸ Nat.pow_le_pow_right (by decide) hh5
    have ht2m_lt_2k : t ^ 2 * m < 2 * k :=
      calc t ^ 2 * m = 2 ^ (2 * h) * m := by rw [sq, ← pow_add, two_mul]
        _ < 2 ^ (2 * h) * 2 ^ (lm + 1) := Nat.mul_lt_mul_of_pos_left hm_lt_2lm1 (by positivity)
        _ = 2 ^ (2 * h + (lm + 1)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 2 * 2 ^ m := pow_succ' 2 m
        _ ≤ 2 * k := Nat.mul_le_mul_left 2 h2m_le_k
    have hk_lt_4t2m : k < 4 * t ^ 2 * m :=
      calc k < 2 ^ (m + 1) := hk_lt_2m1
        _ ≤ 2 ^ (2 * h + 2 + lm) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 4 * t ^ 2 * 2 ^ lm := by
            rw [pow_add, pow_add, show 2 ^ (2 * h) = t ^ 2 by rw [sq, ← pow_add, two_mul]]; ring
        _ ≤ 4 * t ^ 2 * m := Nat.mul_le_mul_left (4 * t ^ 2) h2lm_le_m
    have htq_bounds : k ≤ t * q ∧ t * q < k + t := by
      have h1 : t * q ≤ k + t - 1 := Nat.mul_div_le (k + t - 1) t
      have h2 : k + t - 1 < t * q + t := by
        rw [← mul_add_one]; exact Nat.lt_mul_div_succ (k + t - 1) (by omega)
      constructor <;> omega
    have hq_ge_2 : 2 ≤ q := by
      have h10t : 10 * t ^ 2 < k := by nlinarith
      have h320t : 320 * t < k := by nlinarith
      nlinarith [htq_bounds.1]
    have hq1 : 1 ≤ q := by omega
    have hr_le : r ≤ (t - 2) * q := by
      have : t ≤ (t - 2) * 2 := by omega
      have : (t - 2) * 2 ≤ (t - 2) * q := Nat.mul_le_mul_left (t - 2) hq_ge_2
      omega
    have hk_eq : 2 ^ h * q - r = k := by change t * q - r = k; dsimp [r]; omega
    have hs_nz : NeZero s := neZero_modifiedRowLen t hq1
    let H0 := trimmedModifiedHypergraph h q s r hh2 hr_le
    let H : TauCeti.UniformHypergraph k (MatrixVertex t s) :=
      ⟨H0.edges, fun e he ↦ (H0.edge_card e he).trans hk_eq⟩
    have hH_to : H.toHypergraph = H0.toHypergraph :=
      Hypergraph.ext (by simp) (by simp [TauCeti.UniformHypergraph.toHypergraph_edgeSet, H])
    refine ⟨MatrixVertex t s, inferInstance, H, ?_, ?_, ?_, ?_⟩
    · rw [hH_to]
      exact trimmedModifiedHypergraph_not_isTwoColorable hh2 hr_le (le_modifiedRowLen t q)
    · rw [hH_to]; exact trimmedModifiedHypergraph_isThreeColorable hh2 hq1 hr_le
    · have hk2 : 2 ≤ k := by omega
      have hnotB := trimmedModifiedHypergraph_not_hasPropertyB hh2 hr_le (le_modifiedRowLen t q)
      have herd : 2 ^ (k - 1) ≤ #H.edges := by
        by_contra! hlt
        have hlt0 : #H0.edges < 2 ^ (2 ^ h * q - r - 1) := by simpa [H, H0, hk_eq] using hlt
        exact hnotB (TauCeti.UniformHypergraph.hasPropertyB_of_card_edges_lt H0
          (hk_eq ▸ hk2) hlt0)
      rw [show ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
        Real.rpow_natCast]
      exact_mod_cast herd
    · set L : ℝ := Real.logb 2 (k : ℝ)
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have h2ne : (2 : ℝ) ≠ 1 := by norm_num
      have hm_le_L : (m : ℝ) ≤ L := by
        have hk2m : (2 : ℝ) ^ (m : ℝ) ≤ (k : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast h2m_le_k
        exact (Real.logb_rpow h2pos h2ne).symm.trans_le
          ((Real.logb_le_logb (b := 2) (by norm_num) (by positivity)
            (by exact_mod_cast (by omega : 0 < k))).mpr hk2m)
      have hL_lt_2m : L < 2 * (m : ℝ) := by
        have hk2m2 : k < 2 ^ (2 * m) :=
          hk_lt_2m1.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m + 1 ≤ 2 * m))
        have hk2m2R : (k : ℝ) < (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; exact_mod_cast hk2m2
        have hlt := Real.logb_lt_logb (b := 2) (by norm_num)
          (by exact_mod_cast (by omega : 0 < k)) hk2m2R
        rw [Real.logb_rpow h2pos h2ne] at hlt; push_cast at hlt; exact hlt
      have hm_ge20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm20
      have hL_pos : 0 < L := by linarith
      have ht_lo : (1 / 2 : ℝ) * Real.sqrt ((k : ℝ) / L) ≤ (t : ℝ) := by
        have h1 : (k : ℝ) < 4 * (t : ℝ) ^ 2 * L := by
          have hnat : (k : ℝ) < 4 * (t : ℝ) ^ 2 * (m : ℝ) := by exact_mod_cast hk_lt_4t2m
          linarith [mul_le_mul_of_nonneg_left hm_le_L (by positivity : 0 ≤ 4 * (t : ℝ) ^ 2)]
        have h2 : Real.sqrt ((k : ℝ) / L) ≤ 2 * (t : ℝ) :=
          (Real.sqrt_le_sqrt ((div_lt_iff₀ hL_pos).mpr (by linarith)).le).trans_eq
            (Real.sqrt_sq (by positivity))
        linarith
      have ht_hi : (t : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) / L) := by
        have h1 : (t : ℝ) ^ 2 * L < 4 * (k : ℝ) := by
          have hnat : (t : ℝ) ^ 2 * (m : ℝ) < 2 * (k : ℝ) := by exact_mod_cast ht2m_lt_2k
          linarith [mul_lt_mul_of_pos_left hL_lt_2m (by positivity : 0 < (t : ℝ) ^ 2)]
        have h2 : (t : ℝ) ^ 2 < 4 * ((k : ℝ) / L) := by
          rw [← mul_div_assoc]; exact (lt_div_iff₀ hL_pos).mpr (by linarith)
        have h3 : (t : ℝ) ≤ Real.sqrt (4 * ((k : ℝ) / L)) :=
          (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ t)).symm ▸ Real.sqrt_le_sqrt h2.le
        rwa [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)] at h3
      have htk_lt : t < k := by
        have h10 : 10 * t ^ 2 < k := by nlinarith
        nlinarith
      have hlt : (#H.edges : ℝ) < (2 : ℝ) ^ (((2 ^ h * q : ℕ) : ℝ) +
          modifiedExcessExponent ((2 ^ h * q : ℕ) : ℝ) (2 ^ h : ℝ)) := by
        simpa [H, H0] using shiftGlobal_modified_count_lt hh2 hq1 rfl
          (card_trimmedModifiedHypergraph_le hh2 hr_le)
      have hex_le := trimmed_sqrt_log_excess_le (by omega) htq_bounds.2.le htq_bounds.1 htk_lt
        ht_lo ht_hi
      have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
      dsimp only [t] at hex_le; rw [hcast] at hex_le; dsimp only [L]
      exact hlt.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hex_le)

end TrimmedModifiedHypergraph

end Papers.arxiv_2102_11674
