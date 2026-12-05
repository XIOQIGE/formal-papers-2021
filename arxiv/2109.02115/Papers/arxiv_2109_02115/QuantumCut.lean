module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arinta Auza, Troy Lee, "On the query
   complexity of connectivity with global queries", arXiv:2109.02115,
   https://arxiv.org/abs/2109.02115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02115.MasterModel
public import Papers.arxiv_2109_02115.QuantumFourier
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Cut Queries (Section 5.2 of Auza–Lee)

Unconditional proofs (under standard Lean axioms) of the cross-query / cut-query identity,
Corollary 11 (`cor:qcut_recover`), and Theorem 12 (`thm:qcut`) from Section 5.2 of Arinta Auza
and Troy Lee, *On the query complexity of connectivity with global queries* (`arXiv:2109.02115`),
directly on `Cslib.Quantum.runValue` with `Cslib.Quantum.addStep`.

## Main definitions

* `Papers.arxiv_2109_02115.cutValReal`, `cutValNat`, `cutOracle`: cut-query answers
  $(1 - z)^T A z$ as real numbers, natural numbers, and modular `ZMod Q` values.
* `Papers.arxiv_2109_02115.qcutSpanningForestAlg`, `qcutConQueries`: quantum spanning-forest
  algorithm using $O(\log^4(n)\log(M n))$ cut queries.

## Main results

* `Papers.arxiv_2109_02115.cross_query_eq_three_cuts`: cross-query identity
  $2 y^T A z = (1 - y)^T A y + (1 - z)^T A z - (1 - (y + z))^T A (y + z)$ for symmetric $A$ and
  disjoint $y, z$.
* `Papers.arxiv_2109_02115.cor_qcut_recover`: Corollary 11 (`cor:qcut_recover`), exact
  computation of $A z \circ (1 - z)$ in $O(\log(M n))$ quantum cut queries.
* `Papers.arxiv_2109_02115.thm_qcut`: Theorem 12 (`thm:qcut`), quantum algorithm finding a
  spanning forest with probability at least $49 / 50$ in $O(\log^4(n)\log(M n))$ cut queries.

## References

* Arinta Auza, Troy Lee, *On the query complexity of connectivity with global queries*,
  `arXiv:2109.02115` (2021), Section 5.2.
* T. Lee, M. Santha, S. Zhang, *Quantum algorithms for graph problems with cut queries*,
  SODA 2021, Lemma 11.
-/

public section

namespace Papers.arxiv_2109_02115

open Finset Cslib.Quantum Matrix
open scoped ENNReal

/-- Real-valued cut weight $(1 - z)^T A z$. -/
noncomputable def cutValReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → Bool) : ℝ :=
  boolToReal (boolComplement z) ⬝ᵥ (A.mulVec (boolToReal z))

theorem cutValReal_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → Bool) :
    cutValReal A z = ∑ u : Fin n, ∑ v : Fin n, if z u = false ∧ z v = true then A u v else 0 := by
  simp only [cutValReal, dotProduct, Matrix.mulVec, boolToReal_apply, boolComplement_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases hzu : z u = true <;> by_cases hzv : z v = true <;> simp [hzu, hzv]

/-- **Cross-query identity (`main.tex:566-569`)**: for any symmetric matrix
$A \in \mathbb{R}^{n \times n}$ and disjoint Boolean vectors $y, z \in \{0, 1\}^n$,
$2 y^T A z = (1 - y)^T A y + (1 - z)^T A z - (1 - (y + z))^T A (y + z)$. -/
theorem cross_query_eq_three_cuts {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ u v, A u v = A v u) {y z : Fin n → Bool}
    (hdisj : ∀ i : Fin n, ¬ (y i = true ∧ z i = true)) :
    2 * (boolToReal y ⬝ᵥ (A.mulVec (boolToReal z))) =
      cutValReal A y + cutValReal A z - cutValReal A (fun i => y i || z i) := by
  rw [cutValReal_eq_sum, cutValReal_eq_sum, cutValReal_eq_sum]
  have hlhs : boolToReal y ⬝ᵥ (A.mulVec (boolToReal z)) =
      ∑ u : Fin n, ∑ v : Fin n, if y u = true ∧ z v = true then A u v else 0 := by
    simp only [dotProduct, Matrix.mulVec, boolToReal_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    cases yu : y u <;> cases zv : z v <;> simp
  have hsym : (∑ u : Fin n, ∑ v : Fin n, if y u = true ∧ z v = true then A u v else 0) =
      ∑ u : Fin n, ∑ v : Fin n, if z u = true ∧ y v = true then A u v else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : y v = true <;> by_cases h2 : z u = true <;> simp [h1, h2, hA u v]
  rw [hlhs, two_mul]
  conv_lhs => arg 2; rw [hsym]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hu := hdisj u
  have hv := hdisj v
  cases hyu : y u <;> cases hzu : z u <;> cases hyv : y v <;> cases hzv : z v <;>
    simp_all

/-- Natural-number adjacency matrix obtained by taking `Nat.floor` entrywise. -/
noncomputable def natAdj {n : ℕ} (G : WeightedGraph (Fin n)) : Matrix (Fin n) (Fin n) ℕ :=
  fun u v => Nat.floor (G.adjMatrix u v)

theorem natAdj_cast_eq {n M : ℕ} {G : WeightedGraph (Fin n)}
    (hM : G.HasBoundedNatWeights M) (u v : Fin n) :
    (natAdj G u v : ℝ) = G.adjMatrix u v := by
  unfold natAdj
  by_cases huv : u = v
  · subst huv; simp [WeightedGraph.adjMatrix_diag]
  · rw [WeightedGraph.adjMatrix_of_ne G huv]
    obtain ⟨k, _, hk⟩ := (WeightedGraph.hasBoundedNatWeights_iff G M).mp hM (mkEdgeSlot huv)
    rw [hk, Nat.floor_natCast]

theorem natAdj_lt {n M : ℕ} {G : WeightedGraph (Fin n)}
    (hM : G.HasBoundedNatWeights M) (hMpos : 0 < M) (u v : Fin n) :
    natAdj G u v < M := by
  unfold natAdj
  by_cases huv : u = v
  · subst huv; simpa [WeightedGraph.adjMatrix_diag] using hMpos
  · rw [WeightedGraph.adjMatrix_of_ne G huv]
    obtain ⟨k, hklt, hk⟩ := (WeightedGraph.hasBoundedNatWeights_iff G M).mp hM (mkEdgeSlot huv)
    rwa [hk, Nat.floor_natCast]

theorem natAdj_symm {n : ℕ} (G : WeightedGraph (Fin n)) (u v : Fin n) :
    natAdj G u v = natAdj G v u := by
  simp [natAdj, WeightedGraph.adjMatrix_symm G u v]

/-- Natural-number cut value $(1 - z)^T A_{\mathbb{N}} z$. -/
noncomputable def cutValNat {n : ℕ} (G : WeightedGraph (Fin n)) (z : Fin n → Bool) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, if z u = false ∧ z v = true then natAdj G u v else 0

theorem cutValNat_cast_eq {n M : ℕ} {G : WeightedGraph (Fin n)}
    (hM : G.HasBoundedNatWeights M) (z : Fin n → Bool) :
    (cutValNat G z : ℝ) = cutValReal G.adjMatrix z := by
  rw [cutValReal_eq_sum, cutValNat]
  push_cast
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · exact natAdj_cast_eq hM u v
  · rfl

/-- Integer cross-query identity modulo $Q$: for disjoint $y, z$,
$\mathrm{cut}(y) + \mathrm{cut}(z) - \mathrm{cut}(y \vee z) \equiv 2 y^T A z \pmod Q$. -/
theorem cutValNat_zmod_cross {n Q : ℕ} (G : WeightedGraph (Fin n)) {y z : Fin n → Bool}
    (hdisj : ∀ i : Fin n, ¬ (y i = true ∧ z i = true)) :
    ((cutValNat G y : ZMod Q) + (cutValNat G z : ZMod Q) -
      (cutValNat G (fun i => y i || z i) : ZMod Q)) =
      (2 : ZMod Q) * ((∑ u : Fin n, ∑ v : Fin n,
        if y u = true ∧ z v = true then natAdj G u v else 0 : ℕ) : ZMod Q) := by
  suffices hZ : (cutValNat G y : ℤ) + (cutValNat G z : ℤ) -
      (cutValNat G (fun i => y i || z i) : ℤ) =
      2 * (∑ u : Fin n, ∑ v : Fin n,
        if y u = true ∧ z v = true then (natAdj G u v : ℤ) else 0) by
    have hZmod := congrArg (Int.cast (R := ZMod Q)) hZ
    simpa [Nat.cast_sum] using hZmod
  unfold cutValNat
  push_cast
  have hsym : (∑ u : Fin n, ∑ v : Fin n,
        if y u = true ∧ z v = true then (natAdj G u v : ℤ) else 0) =
      ∑ u : Fin n, ∑ v : Fin n,
        if z u = true ∧ y v = true then (natAdj G u v : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h1 : y v = true <;> by_cases h2 : z u = true <;> simp [h1, h2, natAdj_symm G u v]
  rw [two_mul]
  conv_rhs => arg 2; rw [hsym]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hu := hdisj u
  have hv := hdisj v
  cases hyu : y u <;> cases hzu : z u <;> cases hyv : y v <;> cases hzv : z v <;>
    simp_all

/-- Cut-query oracle modulo $Q$: maps $z \in \{0, 1\}^n$ to
$(1 - z)^T A z \bmod Q \in \mathbb{Z}_Q$. -/
noncomputable def cutOracle {n : ℕ} (G : WeightedGraph (Fin n)) (Q : ℕ) :
    (Fin n → Bool) → ZMod Q :=
  fun z => (cutValNat G z : ZMod Q)


/-! ### Corollary 11 (`cor:qcut_recover`) and Theorem 12 (`thm:qcut`) -/

/-- Modulus $K(n, M) = n M + 1$ strictly exceeding every entry of $A z \circ (1 - z)$. -/
abbrev qcutEntryMod (n M : ℕ) : ℕ :=
  n * M + 1

/-- Cut-oracle modulus $Q(n, M) = 2 (n M + 1)$. -/
abbrev qcutOracleMod (n M : ℕ) : ℕ :=
  2 * (n * M) + 2

/-- Number of cut queries made by Corollary 11 (`cor:qcut_recover`) per master-model query:
$3 \lceil \log_2(n M + 1) \rceil$. -/
def qcutRecoverQueries (n M : ℕ) : ℕ :=
  3 * Nat.clog 2 (qcutEntryMod n M)

/-- Disjoint bit-plane query set $y'_r(a) = S_r(a) \circ (1 - z)$. -/
private def cutBitSet {n K : ℕ} (z : Fin n → Bool) (r : ℕ) (a : Fin n → ZMod K) :
    Fin n → Bool :=
  fun i => bitSet r a i && !z i

/-- Union query set $y'_r(a) \vee z$ for the third cut query of the cross-query identity. -/
private def cutUnionBitSet {n K : ℕ} (z : Fin n → Bool) (r : ℕ) (a : Fin n → ZMod K) :
    Fin n → Bool :=
  fun i => cutBitSet z r a i || z i

private theorem cutBitSet_disjoint {n K : ℕ} (z : Fin n → Bool) (r : ℕ) (a : Fin n → ZMod K) :
    ∀ i : Fin n, ¬ (cutBitSet z r a i = true ∧ z i = true) := by
  intro i ⟨h1, h2⟩
  simp [cutBitSet, h2] at h1

private def qcutStepSet {n M : ℕ} (z : Fin n → Bool) (t : ℕ) :
    (Fin n → ZMod (qcutEntryMod n M)) → (Fin n → Bool) :=
  if t % 3 = 0 then cutBitSet z (t / 3)
  else if t % 3 = 1 then fun _ => z
  else cutUnionBitSet z (t / 3)

private def qcutStepMode (n M : ℕ) (t : ℕ) : ZMod (qcutOracleMod n M) :=
  if t % 3 = 2 then -((2 ^ (t / 3) : ℕ) : ZMod (qcutOracleMod n M))
  else ((2 ^ (t / 3) : ℕ) : ZMod (qcutOracleMod n M))

/-- Circuit unitaries for Corollary 11 (`cor:qcut_recover`) making `3 * Nat.clog 2 (n * M + 1)`
forward cut queries on `Cslib.Quantum.runValue Cslib.Quantum.addStep`. -/
private noncomputable def qcutRecoverU (n M : ℕ) (z : Fin n → Bool) :
    ℕ → ValueState (Fin n → Bool) (ZMod (qcutOracleMod n M))
          (Fin n → ZMod (qcutEntryMod n M)) →ₗᵢ[ℂ]
      ValueState (Fin n → Bool) (ZMod (qcutOracleMod n M))
        (Fin n → ZMod (qcutEntryMod n M)) :=
  let K := qcutEntryMod n M
  let Q := qcutOracleMod n M
  let m := Nat.clog 2 K
  let setOfStep := qcutStepSet (M := M) z
  let modeOfStep := qcutStepMode n M
  fun t =>
    if m = 0 then LinearIsometry.id
    else if t = 0 then
      ((liftShiftFourier Q (modeOfStep 0)).trans (ctrlXorQuery (setOfStep 0))).toLinearIsometry
    else if t < 3 * m then
      (((ctrlXorQuery (setOfStep (t - 1))).trans
        (ctrlXorQuery (setOfStep t))).trans
        (liftShiftFourier Q (modeOfStep t - modeOfStep (t - 1)))).toLinearIsometry
    else if t = 3 * m then
      (((ctrlXorQuery (setOfStep (3 * m - 1))).trans
        (liftShiftFourier Q (-modeOfStep (3 * m - 1)))).trans
        (liftInvQft K n)).toLinearIsometry
    else LinearIsometry.id

/-- Exact natural-number masked matrix-vector product $(A_{\mathbb{N}} z) \circ (1 - z)$. -/
noncomputable def maskedMatVecNat {n : ℕ} (G : WeightedGraph (Fin n)) (z : Fin n → Bool) :
    Fin n → ℕ :=
  fun i => if z i = true then 0 else ∑ j : Fin n, if z j = true then natAdj G i j else 0

theorem maskedMatVecNat_lt {n M : ℕ} {G : WeightedGraph (Fin n)}
    (hM : G.HasBoundedNatWeights M) (z : Fin n → Bool) (i : Fin n) :
    maskedMatVecNat G z i < qcutEntryMod n M := by
  unfold maskedMatVecNat
  by_cases hzi : z i = true
  · simp [hzi]
  · have hzf : z i = false := Bool.eq_false_iff.mpr hzi
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    by_cases hM0 : M = 0
    · have hzero : ∀ j : Fin n, natAdj G i j = 0 := by
        intro j
        by_cases hij : i = j
        · subst hij; simp [natAdj, WeightedGraph.adjMatrix_diag]
        · obtain ⟨k, hklt, _⟩ := (WeightedGraph.hasBoundedNatWeights_iff G M).mp hM (mkEdgeSlot hij)
          omega
      simp [hzero]
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
      calc ∑ j : Fin n, (if z j = true then natAdj G i j else 0)
          ≤ ∑ _j : Fin n, M := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · exact le_of_lt (natAdj_lt hM hMpos i j)
            · exact Nat.zero_le M
        _ = n * M := by simp
        _ < n * M + 1 := Nat.lt_succ_self _

theorem maskedMatVecNat_cast_eq {n M : ℕ} {G : WeightedGraph (Fin n)}
    (hM : G.HasBoundedNatWeights M) (z : Fin n → Bool) (i : Fin n) :
    (maskedMatVecNat G z i : ℝ) =
      G.adjMatrix.mulVec (boolToReal z) i * boolToReal (boolComplement z) i := by
  unfold maskedMatVecNat Matrix.mulVec dotProduct
  simp only [boolToReal_apply, boolComplement_apply]
  cases hzi : z i
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, mul_one, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hzj : z j <;> simp [natAdj_cast_eq hM]
  · simp

theorem maskedMatVecNat_pos_iff_masterQuery {n M : ℕ} {G : WeightedGraph (Fin n)}
    (hM : G.HasBoundedNatWeights M) (z : Fin n → Bool) (i : Fin n) :
    decide (0 < maskedMatVecNat G z i) = masterQuery G.adjMatrix z i := by
  rw [masterQuery_apply]
  have hcast := maskedMatVecNat_cast_eq hM z i
  cases hzi : z i
  · have hcast' : (maskedMatVecNat G z i : ℝ) = G.adjMatrix.mulVec (boolToReal z) i := by
      simpa [boolToReal_apply, boolComplement_apply, hzi] using hcast
    apply Bool.eq_iff_iff.mpr
    rw [boolHadamard_apply, boolComplement_apply, hzi, Bool.not_false, Bool.and_true,
      posIndicator_eq_true_iff, ← hcast']
    simp
  · simp [boolHadamard_apply, boolComplement_apply, maskedMatVecNat, hzi]

private theorem qcutRecover_invariant {n M : ℕ} (hm : 0 < Nat.clog 2 (qcutEntryMod n M))
    (G : WeightedGraph (Fin n)) (z : Fin n → Bool) :
    let K := qcutEntryMod n M
    let Q := qcutOracleMod n M
    ∀ t < 3 * Nat.clog 2 K,
      runValue Cslib.Quantum.addStep (qcutRecoverU n M z) (bvInitState n K Q) (cutOracle G Q) t =
        WithLp.toLp 2 fun ⟨S, b, a⟩ =>
          if S = qcutStepSet (M := M) z t a then
            (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
              charQ Q (∑ s ∈ Finset.range t,
                qcutStepMode n M s * cutOracle G Q (qcutStepSet (M := M) z s a)) *
              (fourierKet Q (qcutStepMode n M t)).ofLp b
          else 0 := by
  intro K Q t
  let setOfStep := qcutStepSet (M := M) z
  let modeOfStep := qcutStepMode n M
  change t < 3 * Nat.clog 2 K →
    runValue Cslib.Quantum.addStep (qcutRecoverU n M z) (bvInitState n K Q) (cutOracle G Q) t =
      WithLp.toLp 2 fun ⟨S, b, a⟩ =>
        if S = setOfStep t a then
          (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
            charQ Q (∑ s ∈ Finset.range t, modeOfStep s * cutOracle G Q (setOfStep s a)) *
            (fourierKet Q (modeOfStep t)).ofLp b
        else 0
  induction t with
  | zero =>
    intro _
    have hm0 : Nat.clog 2 (qcutEntryMod n M) ≠ 0 := Nat.ne_of_gt hm
    ext ⟨S, b, a⟩
    simp only [runValue, qcutRecoverU, hm0, ↓reduceIte, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.trans_apply, ctrlXorQuery_apply, liftShiftFourier_apply,
      bvInitState_apply, Finset.range_zero, Finset.sum_empty, charQ_zero, mul_one]
    have hxor : (fun i => xor (S i) (setOfStep 0 a i)) = (fun _ => false) ↔ S = setOfStep 0 a := by
      constructor
      · intro h; funext i
        have hi := congrFun h i
        cases hSi : S i <;> cases hbi : setOfStep 0 a i <;> simp_all
      · intro h; subst h; funext i; cases setOfStep 0 a i <;> rfl
    change charQ Q (-(modeOfStep 0 * b)) *
        (if (fun i => xor (S i) (setOfStep 0 a i)) = (fun _ => false) then
          (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) * (fourierKet Q 0).ofLp b
        else 0) = _
    by_cases hS : S = setOfStep 0 a
    · have h1 : (fun i => xor (S i) (setOfStep 0 a i)) = (fun _ => false) := hxor.mpr hS
      rw [h1]
      simp only [hS, ↓reduceIte]
      have hfk : charQ Q (-(modeOfStep 0 * b)) * (fourierKet Q 0).ofLp b =
          (fourierKet Q (modeOfStep 0)).ofLp b := by
        have := congrArg (fun φ : EuclideanSpace ℂ (ZMod Q) => φ.ofLp b)
          (shiftFourier_fourierKet Q (modeOfStep 0) 0)
        simpa [shiftFourier_apply] using this
      rw [← hfk]; ring
    · have h1 : (fun i => xor (S i) (setOfStep 0 a i)) ≠ (fun _ => false) :=
        fun h => hS (hxor.mp h)
      simp only [hS, h1, ↓reduceIte, mul_zero]
  | succ t ih =>
    intro hlt
    have hm0 : Nat.clog 2 (qcutEntryMod n M) ≠ 0 := Nat.ne_of_gt hm
    have hlt' : t + 1 < 3 * Nat.clog 2 (qcutEntryMod n M) := hlt
    have ht_lt : t < 3 * Nat.clog 2 K := Nat.lt_of_succ_lt hlt
    rw [runValue, ih ht_lt]
    ext ⟨S, b, a⟩
    have hts : t + 1 ≠ 0 := Nat.succ_ne_zero t
    simp only [qcutRecoverU, hm0, hts, hlt', ↓reduceIte, Nat.add_sub_cancel,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply,
      liftShiftFourier_apply, ctrlXorQuery_apply, valueOracle_apply, addStep_apply]
    have hxor : (fun i => xor (xor (S i) (setOfStep (t + 1) a i)) (setOfStep t a i)) =
        setOfStep t a ↔ S = setOfStep (t + 1) a := by
      constructor
      · intro h; funext i
        have hi := congrFun h i
        cases hSi : S i <;> cases hb1 : setOfStep (t + 1) a i <;>
          cases hb0 : setOfStep t a i <;> simp_all
      · intro h; subst h; funext i
        cases setOfStep (t + 1) a i <;> cases setOfStep t a i <;> rfl
    change charQ Q (-((modeOfStep (t + 1) - modeOfStep t) * b)) *
        (if (fun i => xor (xor (S i) (setOfStep (t + 1) a i)) (setOfStep t a i)) =
            setOfStep t a then
          (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
            charQ Q (∑ s ∈ Finset.range t, modeOfStep s * cutOracle G Q (setOfStep s a)) *
            (fourierKet Q (modeOfStep t)).ofLp
              (b - cutOracle G Q (fun i => xor (xor (S i) (setOfStep (t + 1) a i))
                (setOfStep t a i)))
        else 0) = _
    by_cases hS : S = setOfStep (t + 1) a
    · have harg : (fun i => xor (xor (S i) (setOfStep (t + 1) a i)) (setOfStep t a i)) =
          setOfStep t a := hxor.mpr hS
      rw [harg]
      simp only [hS, ↓reduceIte]
      have hadd : (fourierKet Q (modeOfStep t)).ofLp (b - cutOracle G Q (setOfStep t a)) =
          charQ Q (modeOfStep t * cutOracle G Q (setOfStep t a)) *
            (fourierKet Q (modeOfStep t)).ofLp b := by
        have := congrArg (fun φ : EuclideanSpace ℂ (ZMod Q) => φ.ofLp b)
          (addStep_fourierKet Q (cutOracle G Q (setOfStep t a)) (modeOfStep t))
        simpa using this
      have hshift : charQ Q (-((modeOfStep (t + 1) - modeOfStep t) * b)) *
            (fourierKet Q (modeOfStep t)).ofLp b =
          (fourierKet Q (modeOfStep (t + 1))).ofLp b := by
        have := congrArg (fun φ : EuclideanSpace ℂ (ZMod Q) => φ.ofLp b)
          (shiftFourier_fourierKet Q (modeOfStep (t + 1) - modeOfStep t) (modeOfStep t))
        simpa [shiftFourier_apply, add_sub_cancel] using this
      rw [hadd, Finset.sum_range_succ, charQ_add, ← hshift]
      ring
    · have harg : (fun i => xor (xor (S i) (setOfStep (t + 1) a i)) (setOfStep t a i)) ≠
          setOfStep t a := fun h => hS (hxor.mp h)
      simp only [hS, harg, ↓reduceIte, mul_zero]

/-- Exact phase collapse of the $3 m$ cut queries into $\langle a, x \rangle \pmod K$. -/
private theorem qcutRecover_phase_eq {n M : ℕ} (G : WeightedGraph (Fin n)) (z : Fin n → Bool)
    (a : Fin n → ZMod (qcutEntryMod n M)) :
    let K := qcutEntryMod n M
    let Q := qcutOracleMod n M
    charQ Q (∑ s ∈ Finset.range (3 * Nat.clog 2 K),
        qcutStepMode n M s * cutOracle G Q (qcutStepSet (M := M) z s a)) =
      charQ K (∑ i : Fin n, a i * (maskedMatVecNat G z i : ZMod K)) := by
  intro K Q
  let setOfStep := qcutStepSet (M := M) z
  let modeOfStep := qcutStepMode n M
  set m := Nat.clog 2 K
  have hgroup : ∀ r : ℕ,
      charQ Q (modeOfStep (3 * r) * cutOracle G Q (setOfStep (3 * r) a) +
        modeOfStep (3 * r + 1) * cutOracle G Q (setOfStep (3 * r + 1) a) +
        modeOfStep (3 * r + 2) * cutOracle G Q (setOfStep (3 * r + 2) a)) =
      charQ K (((2 ^ r : ℕ) : ZMod K) *
        subsetSumOracle (fun i => (maskedMatVecNat G z i : ZMod K)) (bitSet r a)) := by
    intro r
    have hmod0 : (3 * r) % 3 = 0 := by omega
    have hmod1 : (3 * r + 1) % 3 = 1 := by omega
    have hmod2 : (3 * r + 2) % 3 = 2 := by omega
    have hdiv0 : (3 * r) / 3 = r := by omega
    have hdiv1 : (3 * r + 1) / 3 = r := by omega
    have hdiv2 : (3 * r + 2) / 3 = r := by omega
    have hsum3 : modeOfStep (3 * r) * cutOracle G Q (setOfStep (3 * r) a) +
          modeOfStep (3 * r + 1) * cutOracle G Q (setOfStep (3 * r + 1) a) +
          modeOfStep (3 * r + 2) * cutOracle G Q (setOfStep (3 * r + 2) a) =
        ((2 ^ r : ℕ) : ZMod Q) *
          ((cutValNat G (cutBitSet z r a) : ZMod Q) + (cutValNat G z : ZMod Q) -
            (cutValNat G (cutUnionBitSet z r a) : ZMod Q)) := by
      simp [modeOfStep, setOfStep, qcutStepMode, qcutStepSet, cutOracle, hmod0, hmod1, hmod2,
        hdiv0, hdiv1, hdiv2]
      ring
    rw [hsum3]
    have hcross := cutValNat_zmod_cross (Q := Q) G (cutBitSet_disjoint z r a)
    change charQ Q (((2 ^ r : ℕ) : ZMod Q) *
      ((cutValNat G (cutBitSet z r a) : ZMod Q) + (cutValNat G z : ZMod Q) -
        (cutValNat G (fun i => cutBitSet z r a i || z i) : ZMod Q))) = _
    rw [hcross]
    have hinner_nat : (∑ u : Fin n, ∑ v : Fin n,
          if cutBitSet z r a u = true ∧ z v = true then natAdj G u v else 0) =
        ∑ u : Fin n, if bitSet r a u = true then maskedMatVecNat G z u else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold cutBitSet maskedMatVecNat
      cases hbu : bitSet r a u <;> cases hzu : z u <;> simp
    rw [hinner_nat]
    set S := ∑ u : Fin n, if bitSet r a u = true then maskedMatVecNat G z u else 0
    have hlhs_nat : ((2 ^ r : ℕ) : ZMod Q) * ((2 : ZMod Q) * (S : ZMod Q)) =
        ((2 * (2 ^ r * S) : ℕ) : ZMod Q) := by
      push_cast; ring
    have hrhs_nat : ((2 ^ r : ℕ) : ZMod K) *
          subsetSumOracle (fun i => (maskedMatVecNat G z i : ZMod K)) (bitSet r a) =
        ((2 ^ r * S : ℕ) : ZMod K) := by
      simp only [subsetSumOracle_apply, S, Nat.cast_mul, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    rw [hlhs_nat, hrhs_nat]
    have hdbl : ∀ Q' : ℕ, [NeZero Q'] → Q' = 2 * K →
        charQ Q' ((2 * (2 ^ r * S) : ℕ) : ZMod Q') = charQ K ((2 ^ r * S : ℕ) : ZMod K) := by
      rintro Q' _ rfl
      exact charQ_double K (2 ^ r * S)
    exact hdbl Q (show qcutOracleMod n M = 2 * qcutEntryMod n M by
      unfold qcutOracleMod qcutEntryMod; omega)
  have hblocks : charQ Q (∑ s ∈ Finset.range (3 * m),
        modeOfStep s * cutOracle G Q (setOfStep s a)) =
      ∏ r ∈ Finset.range m,
        charQ K (((2 ^ r : ℕ) : ZMod K) *
          subsetSumOracle (fun i => (maskedMatVecNat G z i : ZMod K)) (bitSet r a)) := by
    induction m with
    | zero => simp [charQ_zero]
    | succ m' ih =>
      have h3 : 3 * (m' + 1) = (3 * m' + 2) + 1 := by omega
      rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        add_assoc, add_assoc, charQ_add, ← add_assoc, ih, hgroup m', Finset.prod_range_succ]
  rw [hblocks, ← charQ_sum, binary_dot_decomp]

private theorem qcutRecover_measureProb_eq_one (n M : ℕ) (z : Fin n → Bool)
    (G : WeightedGraph (Fin n)) :
    let K := qcutEntryMod n M
    let Q := qcutOracleMod n M
    measureProb (runValue Cslib.Quantum.addStep (qcutRecoverU n M z) (bvInitState n K Q)
        (cutOracle G Q) (qcutRecoverQueries n M))
      (Finset.univ.filter fun p => p.2.2 = fun i => (maskedMatVecNat G z i : ZMod K)) = 1 := by
  intro K Q
  set m := Nat.clog 2 (qcutEntryMod n M) with hm_def
  set xZ : Fin n → ZMod K := fun i => (maskedMatVecNat G z i : ZMod K)
  by_cases hm0 : m = 0
  · have hK1 : K = 1 := by
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) K
      have hpos : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
      change K ≤ 2 ^ m at hle
      rw [hm0, pow_zero] at hle
      omega
    have hfilt : (Finset.univ.filter fun p : (Fin n → Bool) × ZMod Q × (Fin n → ZMod K) =>
        p.2.2 = xZ) = Finset.univ := by
      ext ⟨S, b, a⟩
      simp only [mem_filter, mem_univ, true_and, iff_true]
      funext i
      exact ZMod.val_injective K
        (by have := ZMod.val_lt (a i); have := ZMod.val_lt (xZ i); omega)
    rw [hfilt, measureProb_univ, norm_runValue, norm_bvInitState, one_pow]
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    let setOfStep := qcutStepSet (M := M) z
    let modeOfStep := qcutStepMode n M
    have hfinal : runValue Cslib.Quantum.addStep (qcutRecoverU n M z) (bvInitState n K Q)
          (cutOracle G Q) (3 * m) =
        WithLp.toLp 2 fun ⟨S, b, y⟩ =>
          if S = (fun _ => false) ∧ y = xZ then (fourierKet Q 0).ofLp b else 0 := by
      have h3m_eq : 3 * m = (3 * m - 1) + 1 := by omega
      conv_lhs => rw [h3m_eq, runValue]
      rw [qcutRecover_invariant hm G z (3 * m - 1) (by dsimp only [m]; omega)]
      ext ⟨S, b, y⟩
      have h3mne : ¬ 3 * m < 3 * m := Nat.lt_irrefl _
      have h3m0 : 3 * m ≠ 0 := by omega
      rw [← h3m_eq]
      simp only [qcutRecoverU, ← hm_def, hm0, h3m0, h3mne, ↓reduceIte,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply,
        liftInvQft_apply, liftShiftFourier_apply, ctrlXorQuery_apply,
        valueOracle_apply, addStep_apply]
      by_cases hS : S = (fun _ => false)
      · subst hS
        have hxor_id : ∀ a : Fin n → ZMod K,
            (fun i => xor false (setOfStep (3 * m - 1) a i)) = setOfStep (3 * m - 1) a :=
          fun a => by funext i; cases setOfStep (3 * m - 1) a i <;> rfl
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
        have hKnpos : (0 : ℝ) < (K : ℝ) ^ n := by positivity
        have hsq_c : (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) = ((K : ℂ) ^ n)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hKnpos.le]
          push_cast; rfl
        have hKne : ((K : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne K))
        have hterm : ∀ a : Fin n → ZMod K,
            charQ K (-(∑ j, a j * y j)) *
              (charQ Q (-(-modeOfStep (3 * m - 1) * b)) *
                (if (fun i => xor false (setOfStep (3 * m - 1) a i)) =
                    setOfStep (3 * m - 1) a then
                  (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                    charQ Q (∑ s ∈ Finset.range (3 * m - 1),
                      modeOfStep s * cutOracle G Q (setOfStep s a)) *
                    (fourierKet Q (modeOfStep (3 * m - 1))).ofLp
                      (b - cutOracle G Q (fun i => xor false (setOfStep (3 * m - 1) a i)))
                else 0)) =
            (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
              charQ K (∑ j, a j * (xZ j - y j)) * (fourierKet Q 0).ofLp b := by
          intro a
          simp only [hxor_id a, ↓reduceIte]
          have hadd : (fourierKet Q (modeOfStep (3 * m - 1))).ofLp
                (b - cutOracle G Q (setOfStep (3 * m - 1) a)) =
              charQ Q (modeOfStep (3 * m - 1) * cutOracle G Q (setOfStep (3 * m - 1) a)) *
                (fourierKet Q (modeOfStep (3 * m - 1))).ofLp b := by
            have := congrArg (fun φ : EuclideanSpace ℂ (ZMod Q) => φ.ofLp b)
              (addStep_fourierKet Q (cutOracle G Q (setOfStep (3 * m - 1) a))
                (modeOfStep (3 * m - 1)))
            simpa using this
          have hshift : charQ Q (-(-modeOfStep (3 * m - 1) * b)) *
                (fourierKet Q (modeOfStep (3 * m - 1))).ofLp b =
              (fourierKet Q 0).ofLp b := by
            have := congrArg (fun φ : EuclideanSpace ℂ (ZMod Q) => φ.ofLp b)
              (shiftFourier_fourierKet Q (-modeOfStep (3 * m - 1)) (modeOfStep (3 * m - 1)))
            simpa [shiftFourier_apply] using this
          have htot : charQ Q (∑ s ∈ Finset.range (3 * m - 1),
                modeOfStep s * cutOracle G Q (setOfStep s a)) *
              charQ Q (modeOfStep (3 * m - 1) * cutOracle G Q (setOfStep (3 * m - 1) a)) =
              charQ K (∑ j : Fin n, a j * xZ j) := by
            rw [← charQ_add, ← Finset.sum_range_succ, ← h3m_eq]
            exact qcutRecover_phase_eq G z a
          have hphase : charQ K (-(∑ j, a j * y j)) *
              (charQ Q (∑ s ∈ Finset.range (3 * m - 1),
                modeOfStep s * cutOracle G Q (setOfStep s a)) *
              charQ Q (modeOfStep (3 * m - 1) * cutOracle G Q (setOfStep (3 * m - 1) a))) =
              charQ K (∑ j, a j * (xZ j - y j)) := by
            rw [htot, ← charQ_add]
            congr 1
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hadd]
          calc charQ K (-(∑ j, a j * y j)) *
                (charQ Q (-(-modeOfStep (3 * m - 1) * b)) *
                  ((((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                    charQ Q (∑ s ∈ Finset.range (3 * m - 1),
                      modeOfStep s * cutOracle G Q (setOfStep s a)) *
                    (charQ Q (modeOfStep (3 * m - 1) *
                      cutOracle G Q (setOfStep (3 * m - 1) a)) *
                      (fourierKet Q (modeOfStep (3 * m - 1))).ofLp b)))
              = (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                  (charQ K (-(∑ j, a j * y j)) *
                    (charQ Q (∑ s ∈ Finset.range (3 * m - 1),
                      modeOfStep s * cutOracle G Q (setOfStep s a)) *
                    charQ Q (modeOfStep (3 * m - 1) *
                      cutOracle G Q (setOfStep (3 * m - 1) a)))) *
                  (charQ Q (-(-modeOfStep (3 * m - 1) * b)) *
                    (fourierKet Q (modeOfStep (3 * m - 1))).ofLp b) := by ring
            _ = (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                  charQ K (∑ j, a j * (xZ j - y j)) * (fourierKet Q 0).ofLp b := by
                rw [hphase, hshift]
        have hsum_term := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ => hterm a
        rw [hsum_term]
        calc (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
              ∑ a : Fin n → ZMod K,
                (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                  charQ K (∑ j, a j * (xZ j - y j)) * (fourierKet Q 0).ofLp b
            = ((K : ℂ) ^ n)⁻¹ *
                (∑ a : Fin n → ZMod K, charQ K (∑ j, a j * (xZ j - y j))) *
                (fourierKet Q 0).ofLp b := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, ← mul_assoc, ← mul_assoc, hsq_c]
          _ = ((K : ℂ) ^ n)⁻¹ * (if xZ - y = 0 then (K : ℂ) ^ n else 0) *
                (fourierKet Q 0).ofLp b := by
              rw [sum_charQ_dot (fun j => xZ j - y j)]; rfl
          _ = if ((fun _ : Fin n => false) = fun _ => false) ∧ y = xZ then
                (fourierKet Q 0).ofLp b else 0 := by
              by_cases hyx : y = xZ
              · subst hyx; simp
              · have hnz : xZ - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
                simp [hyx, hnz]
      · simp only [hS, false_and, ↓reduceIte]
        have hzero : ∀ a : Fin n → ZMod K,
            (fun i => xor (S i) (setOfStep (3 * m - 1) a i)) ≠ setOfStep (3 * m - 1) a := by
          intro a heq
          apply hS
          funext i
          have hi := congrFun heq i
          cases hSi : S i <;> cases hbi : setOfStep (3 * m - 1) a i <;> simp [hSi, hbi] at hi ⊢
        have hsum0 : ∑ a : Fin n → ZMod K, charQ K (-(∑ j, a j * y j)) *
            (charQ Q (-(-modeOfStep (3 * m - 1) * b)) *
              (if (fun i => xor (S i) (setOfStep (3 * m - 1) a i)) =
                  setOfStep (3 * m - 1) a then
                (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                  charQ Q (∑ s ∈ Finset.range (3 * m - 1),
                    modeOfStep s * cutOracle G Q (setOfStep s a)) *
                  (fourierKet Q (modeOfStep (3 * m - 1))).ofLp
                    (b - cutOracle G Q (fun i => xor (S i) (setOfStep (3 * m - 1) a i)))
              else 0)) = 0 := by
          refine Finset.sum_eq_zero fun a _ => by simp [hzero a]
        rw [hsum0, mul_zero]
    change measureProb (runValue Cslib.Quantum.addStep (qcutRecoverU n M z) (bvInitState n K Q)
        (cutOracle G Q) (3 * m)) _ = 1
    rw [hfinal, measureProb]
    have hsum_eq : ∑ p ∈ Finset.univ.filter
          (fun p : (Fin n → Bool) × ZMod Q × (Fin n → ZMod K) => p.2.2 = xZ),
          ‖if p.1 = (fun _ => false) ∧ p.2.2 = xZ then (fourierKet Q 0).ofLp p.2.1 else 0‖ ^ 2 =
        ∑ b : ZMod Q, ‖(fourierKet Q 0).ofLp b‖ ^ 2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (fun _ : Fin n => false)]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single xZ]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact False.elim (h (Finset.mem_univ xZ))
      · intro S _ hS
        refine Finset.sum_eq_zero fun p _ => by simp [hS]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum_eq, ← EuclideanSpace.norm_sq_eq, norm_fourierKet, one_pow]

/-- **Corollary 11 (`cor:qcut_recover`, `main.tex:581-591`, cf. [LSZ21, Lemma 11])**:
For any $n$-vertex weighted graph $G$ with natural-number edge weights in $\{0, \dots, M - 1\}$
and any $z \in \{0, 1\}^n$, there exists a quantum cut-query algorithm on
`Cslib.Quantum.runValue Cslib.Quantum.addStep` making
$3 \lceil \log_2(n M + 1) \rceil = O(\log(M n))$ forward cut queries that computes
$x = A z \circ (1 - z)$ with probability $1$ (zero error). -/
theorem cor_qcut_recover (n M : ℕ) (z : Fin n → Bool) :
    let K := qcutEntryMod n M
    let Q := qcutOracleMod n M
    (qcutRecoverQueries n M = 3 * Nat.clog 2 (n * M + 1)) ∧
    ((qcutRecoverQueries n M : ℝ) ≤ 3 * Real.logb 2 (n * M + 1 : ℕ) + 3) ∧
    ∃ (U : ℕ → ValueState (Fin n → Bool) (ZMod Q) (Fin n → ZMod K) →ₗᵢ[ℂ]
        ValueState (Fin n → Bool) (ZMod Q) (Fin n → ZMod K))
      (ψ₀ : ValueState (Fin n → Bool) (ZMod Q) (Fin n → ZMod K))
      (_ : ‖ψ₀‖ = 1),
      ∀ G : WeightedGraph (Fin n), G.HasBoundedNatWeights M →
        measureProb (runValue Cslib.Quantum.addStep U ψ₀ (cutOracle G Q) (qcutRecoverQueries n M))
          (Finset.univ.filter fun p =>
            ∀ i : Fin n, ((p.2.2 i).val : ℝ) =
              G.adjMatrix.mulVec (boolToReal z) i * boolToReal (boolComplement z) i) = 1 := by
  intro K Q
  refine ⟨rfl, ?_, qcutRecoverU n M z, bvInitState n K Q, norm_bvInitState n K Q, fun G hM => ?_⟩
  · have hclog : (Nat.clog 2 (n * M + 1) : ℝ) ≤ Real.logb 2 (n * M + 1 : ℕ) + 1 := by
      by_cases h0 : Nat.clog 2 (n * M + 1) = 0
      · rw [h0, Nat.cast_zero]
        have : 0 ≤ Real.logb 2 (n * M + 1 : ℕ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_pos _)
        linarith
      · have hpos : 0 < Nat.clog 2 (n * M + 1) := Nat.pos_of_ne_zero h0
        have hlt : 2 ^ (Nat.clog 2 (n * M + 1) - 1) < n * M + 1 :=
          (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
        have hlt_r : ((2 : ℝ) ^ (Nat.clog 2 (n * M + 1) - 1)) < ((n * M + 1 : ℕ) : ℝ) := by
          exact_mod_cast hlt
        have hlog : ((Nat.clog 2 (n * M + 1) - 1 : ℕ) : ℝ) < Real.logb 2 (n * M + 1 : ℕ) := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast Nat.succ_pos _),
            Real.rpow_natCast]
          exact hlt_r
        have hsub : ((Nat.clog 2 (n * M + 1) - 1 : ℕ) : ℝ) =
            (Nat.clog 2 (n * M + 1) : ℝ) - 1 := by
          rw [Nat.cast_sub hpos, Nat.cast_one]
        linarith
    simp only [qcutRecoverQueries, qcutEntryMod, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · have hmono : (Finset.univ.filter fun p : (Fin n → Bool) × ZMod Q × (Fin n → ZMod K) =>
        p.2.2 = fun i => (maskedMatVecNat G z i : ZMod K)) ⊆
        Finset.univ.filter fun p =>
          ∀ i : Fin n, ((p.2.2 i).val : ℝ) =
            G.adjMatrix.mulVec (boolToReal z) i * boolToReal (boolComplement z) i := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      intro i
      rw [hp, ZMod.val_natCast_of_lt (maskedMatVecNat_lt hM z i)]
      exact maskedMatVecNat_cast_eq hM z i
    have hle1 : measureProb (runValue Cslib.Quantum.addStep (qcutRecoverU n M z)
          (bvInitState n K Q) (cutOracle G Q) (qcutRecoverQueries n M))
        (Finset.univ.filter fun p =>
          ∀ i : Fin n, ((p.2.2 i).val : ℝ) =
            G.adjMatrix.mulVec (boolToReal z) i * boolToReal (boolComplement z) i) ≤ 1 := by
      calc _ ≤ measureProb _ Finset.univ := measureProb_le_measureProb_univ _ _
        _ = ‖runValue Cslib.Quantum.addStep (qcutRecoverU n M z)
              (bvInitState n K Q) (cutOracle G Q) (qcutRecoverQueries n M)‖ ^ 2 :=
            measureProb_univ _
        _ = 1 := by rw [norm_runValue, norm_bvInitState, one_pow]
    have hge1 : 1 ≤ measureProb _ _ :=
      (qcutRecover_measureProb_eq_one n M z G) ▸ measureProb_mono _ hmono
    linarith

/-- Quantum cut-query subroutine implementing a single master-model query
$[A z]_{>0} \circ (1 - z)$ with zero error (using Corollary 11). -/
noncomputable def qcutMasterSub (n M : ℕ) (z : Fin n → Bool) :
    QuantumQueryTree (Fin n → Bool) (ZMod (qcutOracleMod n M)) (ZMod (qcutOracleMod n M))
      Cslib.Quantum.addStep (Fin n → Bool) :=
  .runStep (Fin n → ZMod (qcutEntryMod n M)) (qcutRecoverQueries n M)
    (qcutRecoverU n M z) (bvInitState n (qcutEntryMod n M) (qcutOracleMod n M))
    (norm_bvInitState n (qcutEntryMod n M) (qcutOracleMod n M))
    (fun outcome => .leaf (fun i => decide (0 < (outcome.2.2 i).val)))

private theorem qcutMasterSub_queryBound (n M : ℕ) (z : Fin n → Bool) :
    (qcutMasterSub n M z).QueryBound (qcutRecoverQueries n M) := by
  rw [qcutMasterSub, QuantumQueryTree.queryBound_runStep_iff]
  exact ⟨le_rfl, fun _ => QuantumQueryTree.queryBound_leaf _ _⟩

private theorem qcutMasterSub_eval_eq_pure {n M : ℕ} {G : WeightedGraph (Fin n)}
    (hM : G.HasBoundedNatWeights M) (z : Fin n → Bool) :
    (qcutMasterSub n M z).eval (cutOracle G (qcutOracleMod n M)) =
      PMF.pure (masterQuery G.adjMatrix z) := by
  classical
  set K := qcutEntryMod n M
  set Q := qcutOracleMod n M
  set ψ := runValue Cslib.Quantum.addStep (qcutRecoverU n M z) (bvInitState n K Q)
    (cutOracle G Q) (qcutRecoverQueries n M)
  have hnorm : ‖ψ‖ = 1 := by rw [norm_runValue, norm_bvInitState]
  have hprob1 := qcutRecover_measureProb_eq_one n M z G
  set Sgood : Finset ((Fin n → Bool) × ZMod Q × (Fin n → ZMod K)) :=
    Finset.univ.filter fun p => p.2.2 = fun i => (maskedMatVecNat G z i : ZMod K)
  have hdec : ∀ p ∈ Sgood, (fun i => decide (0 < (p.2.2 i).val)) = masterQuery G.adjMatrix z := by
    intro p hp
    simp only [Sgood, mem_filter, mem_univ, true_and] at hp
    funext i
    rw [hp, ZMod.val_natCast_of_lt (maskedMatVecNat_lt hM z i)]
    exact maskedMatVecNat_pos_iff_masterQuery hM z i
  rw [qcutMasterSub, QuantumQueryTree.eval_runStep]
  simp only [QuantumQueryTree.eval_leaf]
  ext v
  rw [PMF.bind_apply, tsum_fintype, PMF.pure_apply]
  by_cases hv : v = masterQuery G.adjMatrix z
  · subst hv
    simp only [↓reduceIte]
    have hsum : (∑ a : (Fin n → Bool) × ZMod Q × (Fin n → ZMod K),
          Cslib.Quantum.measure ψ hnorm a *
            PMF.pure (fun i => decide (0 < (a.2.2 i).val)) (masterQuery G.adjMatrix z)) =
        ∑ a ∈ Sgood, Cslib.Quantum.measure ψ hnorm a := by
      rw [← Finset.sum_subset (Finset.subset_univ Sgood)]
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [hdec a ha, PMF.pure_apply]
        simp
      · intro a _ ha
        have hzero : ψ.ofLp a = 0 := ofLp_eq_zero_of_measureProb_eq_one hnorm hprob1 ha
        rw [Cslib.Quantum.measure_apply, hzero, norm_zero, zero_pow two_ne_zero,
          ENNReal.ofReal_zero, zero_mul]
    rw [hsum]
    simp only [Cslib.Quantum.measure_apply]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    change ENNReal.ofReal (measureProb ψ Sgood) = 1
    rw [hprob1, ENNReal.ofReal_one]
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a ∈ Sgood
    · rw [hdec a ha, PMF.pure_apply]
      simp [hv]
    · have hzero : ψ.ofLp a = 0 := ofLp_eq_zero_of_measureProb_eq_one hnorm hprob1 ha
      rw [Cslib.Quantum.measure_apply, hzero, norm_zero, zero_pow two_ne_zero,
        ENNReal.ofReal_zero, zero_mul]

/-- Worst-case quantum cut-query count for Theorem 12 (`thm:qcut`). -/
noncomputable def qcutConQueries (n M : ℕ) : ℕ :=
  masterConQueries n * qcutRecoverQueries n M

/-- Quantum spanning-forest algorithm with cut queries (Theorem 12): compiles
`masterSpanningForestAlg n` (Theorem 8) with the exact cut-query subroutine `qcutMasterSub n M`
(Corollary 11). -/
noncomputable def qcutSpanningForestAlg (n M : ℕ) :
    RandQuantumQueryAlg (Fin n → Bool) (ZMod (qcutOracleMod n M)) (ZMod (qcutOracleMod n M))
      Cslib.Quantum.addStep (SimpleGraph (Fin n)) :=
  RandQuantumQueryAlg.compile (qcutMasterSub n M) (masterSpanningForestAlg n)

/-- **Theorem 12 (`thm:qcut`, `main.tex:596-604`)**:
Given quantum cut-query access (`Cslib.Quantum.runValue Cslib.Quantum.addStep` on `cutOracle G Q`)
to an $n$-vertex weighted graph $G$ with integer edge weights in $\{0, 1, \dots, M - 1\}$,
`qcutSpanningForestAlg n M` makes at most `qcutConQueries n M` $= O(\log^4(n) \log(M n))$ cut
queries and outputs a spanning forest of $G$ with probability at least $49 / 50$. -/
theorem thm_qcut (n M : ℕ) :
    (qcutSpanningForestAlg n M).UsesAtMost (qcutConQueries n M) ∧
    (2 ≤ n → 1 ≤ M →
      (qcutConQueries n M : ℝ) ≤
        600000000 * (Real.logb 2 (n : ℝ)) ^ 4 * (3 * Real.logb 2 (n * M + 1 : ℕ) + 3)) ∧
    ∀ G : WeightedGraph (Fin n), G.HasBoundedNatWeights M →
      (49 / 50 : ℝ) ≤
        (((qcutSpanningForestAlg n M).run (cutOracle G (qcutOracleMod n M))).toOuterMeasure
          {F | G.IsSpanningForest F}).toReal := by
  have hmaster := thm_con_master n
  have hsubQ := (cor_qcut_recover n M (fun _ => false)).2.1
  refine ⟨RandQuantumQueryAlg.usesAtMost_compile (qcutMasterSub n M)
      (qcutMasterSub_queryBound n M) hmaster.1, ?_, fun G hM => ?_⟩
  · intro hn _
    have hcast : (qcutConQueries n M : ℝ) =
        (masterConQueries n : ℝ) * (qcutRecoverQueries n M : ℝ) := by
      simp [qcutConQueries]
    rw [hcast]
    exact mul_le_mul (hmaster.2.1 hn) hsubQ (Nat.cast_nonneg _) (by positivity)
  · have hrun : (qcutSpanningForestAlg n M).run (cutOracle G (qcutOracleMod n M)) =
        (masterSpanningForestAlg n).run (masterQuery G.adjMatrix) := by
      rw [qcutSpanningForestAlg, RandQuantumQueryAlg.run_compile]
      have hsub_eq : (fun z : Fin n → Bool =>
          (qcutMasterSub n M z).eval (cutOracle G (qcutOracleMod n M))) =
          fun z => PMF.pure (masterQuery G.adjMatrix z) :=
        funext fun z => qcutMasterSub_eval_eq_pure hM z
      rw [hsub_eq, RandQueryAlg.runPMF_eq_bind, RandQueryAlg.run_eq_map]
      simp_rw [QueryTree.evalPMF_pure]
      rfl
    rw [hrun]
    exact (hmaster.2.2 G).2.1

end Papers.arxiv_2109_02115
