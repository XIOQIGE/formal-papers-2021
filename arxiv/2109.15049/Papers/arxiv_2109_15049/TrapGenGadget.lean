module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhua Gao, Li Yang, DaoDe Zhang, Xia Liu,
   "Quantum Identity-Based Encryption from the Learning with Errors Problem", arXiv:2109.15049,
   https://arxiv.org/abs/2109.15049. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2109_15049.SampleD
import CslibFrontier.Probability.Product
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Gadget Matrix, Gadget Lattice Basis, and Ternary Sampler

This module provides the deterministic Micciancio–Peikert binary gadget constructions and the
symmetric ternary distribution used by `Papers.arxiv_2109_15049.TrapGen` to prove Lemma 1,
Bullet 1 (`TrapGen`, `main.tex:225`) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2109_15049.gadgetWidth`: bit-width `k = Nat.clog 2 q = ⌈log₂ q⌉`.
* `Papers.arxiv_2109_15049.gadgetBasis1D`: 1D gadget lattice basis `S_k ∈ ℤ^{k × k}`.
* `Papers.arxiv_2109_15049.gadgetMatrix`: block-diagonal gadget matrix `G ∈ ZMod q^{n × (n*k)}`.
* `Papers.arxiv_2109_15049.gadgetBasis`: block-diagonal integer basis `S ∈ ℤ^{(n*k) × (n*k)}`.
* `Papers.arxiv_2109_15049.gadgetNegLift`: integer right-inverse lift `G * W = -M (mod q)`.
* `Papers.arxiv_2109_15049.pmfTernary`: symmetric ternary distribution on `{-1, 0, 1}`.
* `Papers.arxiv_2109_15049.sampleTernaryMatrix`: i.i.d. ternary matrix sampler.

## Main results

* `Papers.arxiv_2109_15049.isLatticeBasis_gadget`: `gadgetBasis n k q` is a `ℤ`-basis of
  `Λ_q^⊥(gadgetMatrix n k q)`.
* `Papers.arxiv_2109_15049.gadgetMatrix_mul_gadgetNegLift`: `G * W ≡ -M (mod q)`.
* `Papers.arxiv_2109_15049.norm_gramSchmidt_le_sub_sum`: orthogonal projection minimality of
  Gram–Schmidt vectors.
* `Papers.arxiv_2109_15049.pmfTernary_mod_le`: modular point-mass bound `≤ 1 / 2` for every
  prime `q ≥ 2`.
-/

public section

namespace Papers.arxiv_2109_15049

open Cslib.Probability InnerProductSpace Real
open scoped BigOperators ENNReal Matrix RealInnerProductSpace

/-! ### Gadget Vector and 1D Gadget Basis `S_k` -/

/-- Binary gadget width `k = ⌈log₂ q⌉ = Nat.clog 2 q`. -/
def gadgetWidth (q : ℕ) : ℕ :=
  Nat.clog 2 q

/-- For `q ≥ 2`, `gadgetWidth q ≥ 1`. -/
theorem gadgetWidth_pos {q : ℕ} (hq : 2 ≤ q) : 0 < gadgetWidth q :=
  Nat.clog_pos (by norm_num) (by omega)

/-- For any `q`, `q ≤ 2 ^ gadgetWidth q`. -/
theorem le_two_pow_gadgetWidth (q : ℕ) : q ≤ 2 ^ gadgetWidth q :=
  Nat.le_pow_clog (by norm_num) q

/-- Upper bound `gadgetWidth q ≤ 2 * Real.logb 2 q` for `q ≥ 2`. -/
theorem gadgetWidth_le_two_logb {q : ℕ} (hq : 2 ≤ q) :
    (gadgetWidth q : ℝ) ≤ 2 * Real.logb 2 q := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    simpa using hqR
  have hk_pos : 0 < gadgetWidth q := gadgetWidth_pos hq
  have hpred : 2 ^ (gadgetWidth q - 1) < q :=
    (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (Nat.sub_lt hk_pos Nat.one_pos)
  have hpredR : (2 : ℝ) ^ (gadgetWidth q - 1 : ℕ) < q := by exact_mod_cast hpred
  have hle_log : ((gadgetWidth q - 1 : ℕ) : ℝ) < Real.logb 2 q := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
    simpa using hpredR
  have hcast : ((gadgetWidth q - 1 : ℕ) : ℝ) = (gadgetWidth q : ℝ) - 1 := by
    rw [Nat.cast_sub hk_pos, Nat.cast_one]
  linarith

/-- Binary expansion sum over `Fin k` for `q < 2 ^ k`. -/
private theorem sum_testBit_pow_two_int (k : ℕ) :
    ∀ q : ℕ, q < 2 ^ k →
      (∑ r : Fin k, (2 : ℤ) ^ r.val * (if q.testBit r.val then 1 else 0)) = (q : ℤ) := by
  induction k with
  | zero =>
    intro q hq
    have hq0 : q = 0 := by omega
    subst hq0
    simp
  | succ k ih =>
    intro q hq
    rw [Fin.sum_univ_castSucc]
    have hmod_lt : q % 2 ^ k < 2 ^ k := Nat.mod_lt q (Nat.two_pow_pos k)
    have hlow : (∑ r : Fin k, (2 : ℤ) ^ r.castSucc.val *
        (if q.testBit r.castSucc.val then 1 else 0)) = ((q % 2 ^ k : ℕ) : ℤ) := by
      have hcongr : (∑ r : Fin k, (2 : ℤ) ^ r.castSucc.val *
            (if q.testBit r.castSucc.val then 1 else 0)) =
          ∑ r : Fin k, (2 : ℤ) ^ r.val * (if (q % 2 ^ k).testBit r.val then 1 else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Fin.val_castSucc, Nat.testBit_mod_two_pow, r.isLt, decide_true, Bool.true_and]
      rw [hcongr, ih (q % 2 ^ k) hmod_lt]
    rw [hlow]
    simp only [Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv := Nat.div_add_mod q (2 ^ k)
    have hquot : q / 2 ^ k < 2 := by
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      exact Nat.div_lt_of_lt_mul (by omega)
    have hcases : q / 2 ^ k = 0 ∨ q / 2 ^ k = 1 := by
      rcases Nat.eq_zero_or_pos (q / 2 ^ k) with h0 | hpos
      · exact Or.inl h0
      · exact Or.inr (le_antisymm (Nat.lt_succ_iff.mp hquot) hpos)
    rcases hcases with h0 | h1
    · have hqeq : q % 2 ^ k = q := by
        rw [h0, mul_zero, zero_add] at hdiv
        exact hdiv
      simp [h0, hqeq]
    · have hqeq : q = 2 ^ k + q % 2 ^ k := by
        rw [h1, mul_one] at hdiv
        exact hdiv.symm
      simp only [h1, Nat.one_mod, decide_true, ↓reduceIte, mul_one]
      have hcast : (q : ℤ) = (2 : ℤ) ^ k + ((q % 2 ^ k : ℕ) : ℤ) := by
        exact_mod_cast hqeq
      linarith

/-- Sum of powers of two `∑_{i < k} 2^i = 2^k - 1` over `ℝ`. -/
theorem sum_pow_two_real (k : ℕ) :
    (∑ i : Fin k, (2 : ℝ) ^ i.val) = (2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- Sum of powers of four `∑_{i < k} 4^i = (4^k - 1) / 3` over `ℝ`. -/
theorem sum_pow_four_real (k : ℕ) :
    (∑ i : Fin k, ((2 : ℝ) ^ i.val) ^ 2) = ((4 : ℝ) ^ k - 1) / 3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h4]
    ring

/-- The 1D Micciancio–Peikert gadget basis matrix `S_k ∈ ℤ^{k × k}` for modulus `q ≤ 2 ^ k`:
columns `0..k-2` are `2 e_c - e_{c+1}` and column `k - 1` is the binary expansion of `q`
(or `2 e_{k-1}` when `q = 2 ^ k`). -/
def gadgetBasis1D (k q : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  fun r c =>
    if c.val + 1 < k then
      if r.val = c.val then 2 else if r.val = c.val + 1 then -1 else 0
    else if q = 2 ^ k then
      if r.val + 1 = k then 2 else 0
    else
      if q.testBit r.val then 1 else 0

/-- Evaluation equation for `gadgetBasis1D`. -/
theorem gadgetBasis1D_apply (k q : ℕ) (r c : Fin k) :
    gadgetBasis1D k q r c =
      if c.val + 1 < k then
        if r.val = c.val then 2 else if r.val = c.val + 1 then -1 else 0
      else if q = 2 ^ k then
        if r.val + 1 = k then 2 else 0
      else
        if q.testBit r.val then 1 else 0 := by
  rfl

/-- Dot product of `(1, 2, ..., 2^{k-1})` with column `c` of `gadgetBasis1D k q` is `0` for
`c < k - 1` and `q` for `c = k - 1`. -/
theorem gadgetVec_dot_gadgetBasis1D {k q : ℕ} (hk : 0 < k) (hqk : q ≤ 2 ^ k) (c : Fin k) :
    (∑ r : Fin k, (2 : ℤ) ^ r.val * gadgetBasis1D k q r c) =
      if c.val + 1 < k then 0 else (q : ℤ) := by
  by_cases hc : c.val + 1 < k
  · simp only [hc, ↓reduceIte, gadgetBasis1D]
    let c1 : Fin k := ⟨c.val + 1, hc⟩
    have hne : c1 ≠ c := by
      intro h
      have := congrArg Fin.val h
      dsimp [c1] at this
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c1⟩)]
    have hrest : ∑ r ∈ (Finset.univ.erase c).erase c1,
        (2 : ℤ) ^ r.val * (if r.val = c.val then (2 : ℤ) else if r.val = c.val + 1 then -1 else 0) =
        0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr1 : r ≠ c1 := Finset.ne_of_mem_erase hr
      have hr0 : r ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
      have hv0 : r.val ≠ c.val := fun h => hr0 (Fin.ext h)
      have hv1 : r.val ≠ c.val + 1 := fun h => hr1 (Fin.ext h)
      simp [hv0, hv1]
    rw [hrest, add_zero]
    have hc1ne : c1.val ≠ c.val := by dsimp [c1]; omega
    simp only [↓reduceIte, hc1ne, c1]
    ring
  · simp only [hc, ↓reduceIte, gadgetBasis1D]
    by_cases hpow : q = 2 ^ k
    · simp only [hpow, ↓reduceIte]
      let last : Fin k := ⟨k - 1, by omega⟩
      rw [Finset.sum_eq_single last]
      · have hlast : last.val + 1 = k := by dsimp [last]; omega
        simp only [hlast, ↓reduceIte, last]
        have heq : (2 : ℤ) ^ (k - 1) * 2 = (2 : ℤ) ^ k := by
          rw [← pow_succ, Nat.sub_add_cancel hk]
        exact_mod_cast heq
      · intro r _ hne
        have hne' : r.val + 1 ≠ k := fun h => hne (Fin.ext (by dsimp [last]; omega))
        simp [hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hpow, ↓reduceIte]
      exact sum_testBit_pow_two_int k q (lt_of_le_of_ne hqk hpow)

/-- Explicit closed-form coordinate vector in `R` (valid for both `ℤ` and `ℝ`) writing any vector
`w : Fin k → R` orthogonal to `(1, 2, ..., 2^{k-1})` as a linear combination of the first `k - 1`
columns of `gadgetBasis1D k q`. -/
def gadgetKernelCoords {R : Type*} [Ring R] (k : ℕ) (w : Fin k → R) (c : Fin k) : R :=
  if c.val + 1 < k then
    - ∑ j : Fin k, if c.val < j.val then w j * (2 : R) ^ (j.val - (c.val + 1)) else 0
  else 0

/-- The last entry `c.val + 1 ≥ k` of `gadgetKernelCoords` vanishes. -/
theorem gadgetKernelCoords_eq_zero_of_not_lt {R : Type*} [Ring R] {k : ℕ} (w : Fin k → R)
    {c : Fin k} (hc : ¬ (c.val + 1 < k)) :
    gadgetKernelCoords k w c = 0 := by
  simp [gadgetKernelCoords, hc]

/-- Key algebraic identity: if `∑ r, 2^r * w r = 0` in any commutative ring `R`, then
`(gadgetBasis1D k q).map Int.cast *ᵥ gadgetKernelCoords k w = w`. -/
theorem gadgetBasis1D_mulVec_kernel {R : Type*} [CommRing R] {k q : ℕ}
    (w : Fin k → R) (hw : (∑ r : Fin k, (2 : R) ^ r.val * w r) = 0) (r : Fin k) :
    (∑ c : Fin k, (gadgetBasis1D k q r c : R) * gadgetKernelCoords k w c) = w r := by
  have hterm : ∀ c : Fin k,
      (gadgetBasis1D k q r c : R) * gadgetKernelCoords k w c =
        (if c.val + 1 < k ∧ r.val = c.val then 2 * gadgetKernelCoords k w c else 0) +
        (if c.val + 1 < k ∧ r.val = c.val + 1 then -gadgetKernelCoords k w c else 0) := by
    intro c
    by_cases hc : c.val + 1 < k
    · by_cases hrc : r.val = c.val
      · have hne : r.val ≠ c.val + 1 := by omega
        simp [gadgetBasis1D, hc, hrc]
      · by_cases hrc1 : r.val = c.val + 1
        · simp [gadgetBasis1D, hc, hrc1]
        · simp [gadgetBasis1D, hc, hrc, hrc1]
    · simp [gadgetKernelCoords, hc]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum1 : (∑ c : Fin k, if c.val + 1 < k ∧ r.val = c.val then
        2 * gadgetKernelCoords k w c else 0) =
      if r.val + 1 < k then 2 * gadgetKernelCoords k w r else 0 := by
    rw [Finset.sum_eq_single r]
    · by_cases hr : r.val + 1 < k <;> simp [hr]
    · intro c _ hcr
      have hne : r.val ≠ c.val := fun h => hcr (Fin.ext h.symm)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum2 : (∑ c : Fin k, if c.val + 1 < k ∧ r.val = c.val + 1 then
        -gadgetKernelCoords k w c else 0) =
      if h : 0 < r.val then -gadgetKernelCoords k w ⟨r.val - 1, by omega⟩ else 0 := by
    by_cases hr0 : 0 < r.val
    · let r1 : Fin k := ⟨r.val - 1, by omega⟩
      rw [Finset.sum_eq_single r1]
      · have hlt : r1.val + 1 < k := by dsimp [r1]; omega
        have heq : r.val = r1.val + 1 := by dsimp [r1]; omega
        simp only [hr0, ↓reduceDIte]
        simp only [hlt, heq, and_self, ↓reduceIte]
        rfl
      · intro c _ hne
        have hne' : r.val ≠ c.val + 1 := fun h => hne (Fin.ext (by dsimp [r1]; omega))
        simp [hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hr0, ↓reduceDIte]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hne : r.val ≠ c.val + 1 := by omega
      simp [hne]
  rw [hsum1, hsum2]
  by_cases hr0 : r.val = 0
  · have hnot0 : ¬ (0 < r.val) := by omega
    simp only [hnot0, ↓reduceDIte, add_zero]
    by_cases hrk : r.val + 1 < k
    · simp only [hrk, ↓reduceIte, gadgetKernelCoords, mul_neg, Finset.mul_sum]
      have hrewrite : (∑ j : Fin k, 2 * if r.val < j.val then
            w j * (2 : R) ^ (j.val - (r.val + 1)) else 0) =
          ∑ j : Fin k, if j ≠ r then (2 : R) ^ j.val * w j else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : r.val < j.val
        · have hjne : j ≠ r := fun h => by subst h; omega
          simp only [hj, hjne, ne_eq, not_false_eq_true, ↓reduceIte]
          have hsub : j.val - (r.val + 1) + 1 = j.val := by omega
          have hexp : (2 : R) * (2 : R) ^ (j.val - (r.val + 1)) = (2 : R) ^ j.val := by
            rw [← pow_succ', hsub]
          calc 2 * (w j * (2 : R) ^ (j.val - (r.val + 1)))
              = ((2 : R) * (2 : R) ^ (j.val - (r.val + 1))) * w j := by ring
            _ = (2 : R) ^ j.val * w j := by rw [hexp]
        · have hjeq : j = r := Fin.ext (by omega)
          simp [hjeq]
      rw [hrewrite]
      have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin k => (2 : R) ^ j.val * w j)
        (Finset.mem_univ r)
      have hsum_er : (∑ j : Fin k, if j ≠ r then (2 : R) ^ j.val * w j else 0) =
          ∑ j ∈ Finset.univ.erase r, (2 : R) ^ j.val * w j := by
        rw [← Finset.sum_filter, Finset.filter_ne']
      rw [hsum_er]
      have hr_term : (2 : R) ^ r.val * w r = w r := by simp [hr0]
      rw [hr_term] at hsplit
      rw [hw] at hsplit
      linear_combination -hsplit
    · have hk1 : k = 1 := by omega
      have huniv : (∑ j : Fin k, (2 : R) ^ j.val * w j) = w r := by
        rw [Finset.sum_eq_single r]
        · simp [hr0]
        · intro j _ hj; exfalso; apply hj; exact Fin.ext (by omega)
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp only [hrk, ↓reduceIte]
      rw [← huniv, hw]
  · have hrpos : 0 < r.val := Nat.pos_of_ne_zero hr0
    simp only [hrpos, ↓reduceDIte]
    have hr1_lt : (r.val - 1) + 1 < k := by omega
    by_cases hrk : r.val + 1 < k
    · simp only [hrk, ↓reduceIte, gadgetKernelCoords, hr1_lt, neg_neg, mul_neg, Finset.mul_sum]
      rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single r]
      · have h1 : r.val - 1 < r.val := by omega
        have h3 : r.val - (r.val - 1 + 1) = 0 := by omega
        simp [h1, h3]
      · intro j _ hjr
        by_cases hjgt : r.val < j.val
        · have hjgt1 : r.val - 1 < j.val := by omega
          simp only [hjgt, hjgt1, ↓reduceIte]
          have hsub : j.val - (r.val + 1) + 1 = j.val - (r.val - 1 + 1) := by omega
          have hexp : (2 : R) * (2 : R) ^ (j.val - (r.val + 1)) =
              (2 : R) ^ (j.val - (r.val - 1 + 1)) := by
            rw [← pow_succ', hsub]
          calc w j * (2 : R) ^ (j.val - (r.val - 1 + 1)) -
                2 * (w j * (2 : R) ^ (j.val - (r.val + 1)))
              = w j * ((2 : R) ^ (j.val - (r.val - 1 + 1)) -
                  (2 : R) * (2 : R) ^ (j.val - (r.val + 1))) := by ring
            _ = 0 := by rw [hexp, sub_self, mul_zero]
        · have hjle1 : ¬ (r.val - 1 < j.val) := by
            have : j.val ≠ r.val := fun h => hjr (Fin.ext h)
            omega
          simp [hjgt, hjle1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hrk, ↓reduceIte, zero_add, gadgetKernelCoords, hr1_lt, neg_neg]
      rw [Finset.sum_eq_single r]
      · have h1 : r.val - 1 < r.val := by omega
        have h3 : r.val - (r.val - 1 + 1) = 0 := by omega
        simp [h1, h3]
      · intro j _ hjr
        have hjle1 : ¬ (r.val - 1 < j.val) := by
          have : j.val ≠ r.val := fun h => hjr (Fin.ext h)
          omega
        simp [hjle1]
      · intro h; exact (h (Finset.mem_univ _)).elim

/-- Uniqueness of coordinates for `gadgetBasis1D k q`: `gadgetBasis1D k q *ᵥ z = 0 → z = 0`. -/
private theorem gadgetBasis1D_mulVec_injective {k q : ℕ} (hk : 0 < k) (hq : 0 < q) (hqk : q ≤ 2 ^ k)
    {z : Fin k → ℤ} (hz : gadgetBasis1D k q *ᵥ z = 0) : z = 0 := by
  have hlast : z ⟨k - 1, by omega⟩ = 0 := by
    have hdot : (∑ r : Fin k, (2 : ℤ) ^ r.val * (gadgetBasis1D k q *ᵥ z) r) = 0 := by
      simp [hz]
    have hswap : (∑ r : Fin k, (2 : ℤ) ^ r.val * (gadgetBasis1D k q *ᵥ z) r) =
        ∑ c : Fin k, z c * (∑ r : Fin k, (2 : ℤ) ^ r.val * gadgetBasis1D k q r c) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by ring
    rw [hswap] at hdot
    simp_rw [gadgetVec_dot_gadgetBasis1D hk hqk] at hdot
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩] at hdot
    · have hnot : ¬ ((k - 1) + 1 < k) := by omega
      simp only [hnot, ↓reduceIte] at hdot
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
      exact (mul_eq_zero.mp hdot).resolve_right hq0
    · intro c _ hne
      have hlt : c.val + 1 < k := by
        have hv : c.val ≠ k - 1 := fun h => hne (Fin.ext h)
        have hc := c.isLt
        omega
      simp [hlt]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hstrong : ∀ j : ℕ, (hj : j < k) → z ⟨j, hj⟩ = 0 := by
    intro j
    induction j with
    | zero =>
      intro hj
      by_cases h1 : 1 < k
      · have hrow := congrFun hz ⟨0, hj⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        rw [Finset.sum_eq_single ⟨0, hj⟩] at hrow
        · have h0lt : 0 + 1 < k := h1
          simp only [gadgetBasis1D, h0lt, ↓reduceIte] at hrow
          omega
        · intro c _ hne
          have hcl := c.isLt
          by_cases hclt : c.val + 1 < k
          · have hc0 : (0 : ℕ) ≠ c.val := fun h => hne (Fin.ext h.symm)
            simp [gadgetBasis1D, hclt, hc0]
          · have hceq : c = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hceq, hlast, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have heq : (⟨0, hj⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hlast
    | succ j ih =>
      intro hj
      by_cases hlt : j + 1 + 1 < k
      · have hprev : z ⟨j, by omega⟩ = 0 := ih (by omega)
        have hrow := congrFun hz ⟨j + 1, hj⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        rw [Finset.sum_eq_single ⟨j + 1, hj⟩] at hrow
        · simp only [gadgetBasis1D, hlt, ↓reduceIte] at hrow
          omega
        · intro c _ hne
          have hcl := c.isLt
          by_cases hclt : c.val + 1 < k
          · by_cases hc1 : j + 1 = c.val + 1
            · have hceq : c = ⟨j, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hceq, hprev, mul_zero]
            · have hc0 : j + 1 ≠ c.val := fun h => hne (Fin.ext h.symm)
              simp only [gadgetBasis1D, hclt, ↓reduceIte, hc0, hc1, zero_mul]
          · have hceq : c = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hceq, hlast, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have heq : (⟨j + 1, hj⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact hlast
  funext c
  exact hstrong c.val c.isLt

/-- Existence and uniqueness of integer coordinates in `gadgetBasis1D k q` for any vector `y` with
`∑ r, 2^r * y r ≡ 0 (mod q)`. -/
private theorem gadgetBasis1D_existsUnique {k q : ℕ} (hk : 0 < k) (hq : 0 < q) (hqk : q ≤ 2 ^ k)
    (y : Fin k → ℤ) (hy : (∑ r : Fin k, ((2 ^ r.val : ℕ) : ZMod q) * (y r : ZMod q)) = 0) :
    ∃! z : Fin k → ℤ, gadgetBasis1D k q *ᵥ z = y := by
  have hdvd : (q : ℤ) ∣ ∑ r : Fin k, (2 : ℤ) ^ r.val * y r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa using hy
  obtain ⟨t, ht⟩ := hdvd
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  let w : Fin k → ℤ := fun r => y r - t * gadgetBasis1D k q r lastIdx
  have hw : (∑ r : Fin k, (2 : ℤ) ^ r.val * w r) = 0 := by
    have h1 : (∑ r : Fin k, (2 : ℤ) ^ r.val * (y r - t * gadgetBasis1D k q r lastIdx)) =
        (∑ r : Fin k, (2 : ℤ) ^ r.val * y r) -
          t * (∑ r : Fin k, (2 : ℤ) ^ r.val * gadgetBasis1D k q r lastIdx) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [h1, ht, gadgetVec_dot_gadgetBasis1D hk hqk lastIdx]
    have hnot : ¬ (lastIdx.val + 1 < k) := by dsimp [lastIdx]; omega
    simp [hnot, mul_comm]
  let z0 := gadgetKernelCoords (R := ℤ) k w
  let z : Fin k → ℤ := fun c => z0 c + if c = lastIdx then t else 0
  have hz_eq : gadgetBasis1D k q *ᵥ z = y := by
    funext r
    simp only [Matrix.mulVec, dotProduct, z, mul_add, Finset.sum_add_distrib]
    have hfirst := gadgetBasis1D_mulVec_kernel (R := ℤ) (q := q) w hw r
    have hsecond : (∑ c : Fin k, gadgetBasis1D k q r c * if c = lastIdx then t else 0) =
        t * gadgetBasis1D k q r lastIdx := by
      rw [Finset.sum_eq_single lastIdx]
      · simp [mul_comm]
      · intro c _ hc; simp [hc]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [show (∑ c : Fin k, gadgetBasis1D k q r c * z0 c) = w r from by simpa [z0] using hfirst,
      hsecond]
    dsimp [w]
    ring
  refine ⟨z, hz_eq, fun z' hz' => ?_⟩
  have hdiff : gadgetBasis1D k q *ᵥ (z' - z) = 0 := by
    rw [Matrix.mulVec_sub, hz', hz_eq, sub_self]
  exact sub_eq_zero.mp (gadgetBasis1D_mulVec_injective hk hq hqk hdiff)

/-! ### Block-Diagonal Gadget Matrix `G`, Basis `S`, and Right-Inverse Lift `W` -/

/-- Block-diagonal gadget matrix `G ∈ ZMod q ^ (n × (n * k))`: row `i` has `(1, 2, ..., 2^{k-1})`
in block `i` and `0` elsewhere. -/
def gadgetMatrix (n k q : ℕ) : Matrix (Fin n) (Fin (n * k)) (ZMod q) :=
  fun i j =>
    let p := finProdFinEquiv.symm j
    if i = p.1 then ((2 ^ p.2.val : ℕ) : ZMod q) else 0

/-- Evaluation equation for `gadgetMatrix` on `finProdFinEquiv (i', r)`. -/
theorem gadgetMatrix_apply_equiv (n k q : ℕ) (i i' : Fin n) (r : Fin k) :
    gadgetMatrix n k q i (finProdFinEquiv (i', r)) =
      if i = i' then ((2 ^ r.val : ℕ) : ZMod q) else 0 := by
  simp [gadgetMatrix]

/-- Block-diagonal gadget basis `S ∈ ℤ ^ ((n * k) × (n * k))`: `n` diagonal copies of
`gadgetBasis1D k q`. -/
def gadgetBasis (n k q : ℕ) : Matrix (Fin (n * k)) (Fin (n * k)) ℤ :=
  fun r c =>
    let pr := finProdFinEquiv.symm r
    let pc := finProdFinEquiv.symm c
    if pr.1 = pc.1 then gadgetBasis1D k q pr.2 pc.2 else 0

/-- Evaluation equation for `gadgetBasis` on product-indexed entries. -/
theorem gadgetBasis_apply_equiv (n k q : ℕ) (i j : Fin n) (r c : Fin k) :
    gadgetBasis n k q (finProdFinEquiv (i, r)) (finProdFinEquiv (j, c)) =
      if i = j then gadgetBasis1D k q r c else 0 := by
  simp [gadgetBasis]

/-- `gadgetBasis n k q` is a `ℤ`-basis of `Λ_q^⊥(gadgetMatrix n k q)`. -/
theorem isLatticeBasis_gadget {n k q : ℕ} (hk : 0 < k) (hq : 0 < q) (hqk : q ≤ 2 ^ k) :
    IsLatticeBasis (gadgetMatrix n k q) (gadgetBasis n k q) := by
  refine isLatticeBasis_mk (fun c => ?_) (fun y hy => ?_)
  · rw [mem_qAryPerpLattice_iff]
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rcases hc : finProdFinEquiv.symm c with ⟨ic, jc⟩
    have hc_eq : c = finProdFinEquiv (ic, jc) := by
      rw [← hc, finProdFinEquiv.apply_symm_apply]
    rw [hc_eq, ← Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl, Fintype.sum_prod_type]
    by_cases hic : i = ic
    · subst hic
      rw [Finset.sum_eq_single i]
      · have hsum : (∑ r : Fin k, gadgetMatrix n k q i (finProdFinEquiv (i, r)) *
            (gadgetBasis n k q (finProdFinEquiv (i, r)) (finProdFinEquiv (i, jc)) : ZMod q)) =
            (((∑ r : Fin k, (2 : ℤ) ^ r.val * gadgetBasis1D k q r jc : ℤ)) : ZMod q) := by
          push_cast
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [gadgetMatrix_apply_equiv, gadgetBasis_apply_equiv]
        rw [hsum, gadgetVec_dot_gadgetBasis1D hk hqk jc]
        split_ifs <;> simp
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [gadgetBasis_apply_equiv, hi']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun r _ => ?_
      by_cases hii' : i = i'
      · have hne : i' ≠ ic := fun h => hic (hii'.trans h)
        simp [gadgetBasis_apply_equiv, hne]
      · simp [gadgetMatrix_apply_equiv, hii']
  · rw [mem_qAryPerpLattice_iff] at hy
    have hblock : ∀ i : Fin n,
        (∑ r : Fin k, ((2 ^ r.val : ℕ) : ZMod q) * (y (finProdFinEquiv (i, r)) : ZMod q)) = 0 := by
      intro i
      have hi := congrFun hy i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl, Fintype.sum_prod_type] at hi
      rw [Finset.sum_eq_single i] at hi
      · refine (Finset.sum_congr rfl fun r _ => ?_).trans hi
        simp [gadgetMatrix_apply_equiv]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun r _ => ?_
        have hne : i ≠ i' := hi'.symm
        simp [gadgetMatrix_apply_equiv, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    choose zblk hzblk_eq hzblk_uniq using fun i =>
      gadgetBasis1D_existsUnique hk hq hqk (fun r => y (finProdFinEquiv (i, r))) (hblock i)
    let z : Fin (n * k) → ℤ := fun c =>
      let pc := finProdFinEquiv.symm c
      zblk pc.1 pc.2
    refine ⟨z, ?_, ?_⟩
    · funext r
      rcases hr : finProdFinEquiv.symm r with ⟨ir, jr⟩
      have hr_eq : r = finProdFinEquiv (ir, jr) := by
        rw [← hr, finProdFinEquiv.apply_symm_apply]
      rw [hr_eq]
      simp only [Matrix.mulVec, dotProduct]
      rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single ir]
      · have hinner := congrFun (hzblk_eq ir) jr
        simp only [Matrix.mulVec, dotProduct] at hinner
        refine (Finset.sum_congr rfl fun c _ => ?_).trans hinner
        simp only [gadgetBasis_apply_equiv, ↓reduceIte, z, Equiv.symm_apply_apply]
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun c _ => ?_
        have hne : ir ≠ i' := hi'.symm
        simp [gadgetBasis_apply_equiv, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro z' hz'
      funext c
      rcases hc : finProdFinEquiv.symm c with ⟨ic, jc⟩
      have hc_eq : c = finProdFinEquiv (ic, jc) := by
        rw [← hc, finProdFinEquiv.apply_symm_apply]
      have hblk_eq : gadgetBasis1D k q *ᵥ (fun c' => z' (finProdFinEquiv (ic, c'))) =
          fun r' => y (finProdFinEquiv (ic, r')) := by
        funext r'
        have hr' := congrFun hz' (finProdFinEquiv (ic, r'))
        simp only [Matrix.mulVec, dotProduct] at hr' ⊢
        rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl, Fintype.sum_prod_type] at hr'
        rw [Finset.sum_eq_single ic] at hr'
        · refine (Finset.sum_congr rfl fun c' _ => ?_).trans hr'
          simp [gadgetBasis_apply_equiv]
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun c' _ => ?_
          have hne : ic ≠ i' := hi'.symm
          simp [gadgetBasis_apply_equiv, hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have huniq := hzblk_uniq ic _ hblk_eq
      have hval := congrFun huniq jc
      rw [hc_eq]
      simpa only [z, Equiv.symm_apply_apply] using hval

/-- Explicit right-inverse integer lift `G * W = -M` (mod `q`), putting `-(M i c).val` in entry
`(i, 0)` of each block (`g_0 = 1`). -/
def gadgetNegLift {n k q p : ℕ} (M : Matrix (Fin n) (Fin p) (ZMod q)) :
    Matrix (Fin (n * k)) (Fin p) ℤ :=
  fun r c =>
    let pr := finProdFinEquiv.symm r
    if pr.2.val = 0 then -((M pr.1 c).val : ℤ) else 0

/-- `gadgetMatrix n k q * (gadgetNegLift M).map Int.cast = -M` over `ZMod q`. -/
theorem gadgetMatrix_mul_gadgetNegLift {n k q p : ℕ} (hk : 0 < k) [NeZero q]
    (M : Matrix (Fin n) (Fin p) (ZMod q)) :
    gadgetMatrix n k q * (gadgetNegLift (k := k) M).map (Int.cast : ℤ → ZMod q) = -M := by
  ext i c
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.neg_apply]
  rw [← Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp [gadgetMatrix_apply_equiv, gadgetNegLift]
    · intro r _ hr
      have hr0 : r.val ≠ 0 := fun h => hr (Fin.ext h)
      simp [gadgetNegLift, hr0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun r _ => ?_
    have hne : i ≠ i' := hi'.symm
    simp [gadgetMatrix_apply_equiv, hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Orthogonal Projection Bound for Gram–Schmidt Columns -/

/-- Orthogonal projection minimality: for any `b : Fin m → EuclideanSpace ℝ (Fin m)`, any index
`j : Fin m`, and any coefficients `c : Fin m → ℝ`,
`‖gramSchmidt ℝ b j‖ ≤ ‖b j - ∑ l < j, c l • b l‖`. -/
theorem norm_gramSchmidt_le_sub_sum {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m))
    (j : Fin m) (c : Fin m → ℝ) :
    ‖gramSchmidt ℝ b j‖ ≤ ‖b j - ∑ l ∈ Finset.Iio j, c l • b l‖ := by
  let g := gramSchmidt ℝ b j
  let v := (b j - g) - ∑ l ∈ Finset.Iio j, c l • b l
  have hdecomp : b j - ∑ l ∈ Finset.Iio j, c l • b l = g + v := by
    dsimp [g, v]; abel
  have horth : ⟪g, v⟫ = 0 := by
    dsimp [v]
    rw [inner_sub_right, inner_sub_right, real_inner_comm, inner_self_gramSchmidt,
      real_inner_self_eq_norm_sq, sub_self, zero_sub, inner_sum]
    rw [Finset.sum_eq_zero, neg_zero]
    intro l hl
    rw [inner_smul_right, gramSchmidt_inv_triangular ℝ b (Finset.mem_Iio.mp hl), mul_zero]
  have hsq : ‖g‖ ^ 2 ≤ ‖g + v‖ ^ 2 := by
    rw [norm_add_sq_real, horth]
    nlinarith [sq_nonneg ‖v‖]
  rw [hdecomp]
  nlinarith [norm_nonneg g, norm_nonneg (g + v)]

/-! ### Symmetric Ternary Distribution and Matrix Sampler -/

/-- Helper coin map sending `Fin 4` to `{-1, 1, 0, 0}` with probabilities `(1/4, 1/4, 1/2)`. -/
def ternaryCoin (i : Fin 4) : ℤ :=
  if i = 0 then -1 else if i = 1 then 1 else 0

/-- Symmetric ternary distribution on `{-1, 0, 1}` with probabilities `(1/4, 1/2, 1/4)`. -/
noncomputable def pmfTernary : PMF ℤ :=
  (PMF.uniformOfFintype (Fin 4)).map ternaryCoin

/-- Every integer in the support of `pmfTernary` has absolute value at most `1`. -/
theorem abs_le_one_of_mem_support_pmfTernary {x : ℤ} (hx : x ∈ pmfTernary.support) :
    |x| ≤ 1 := by
  dsimp [pmfTernary] at hx
  rw [PMF.mem_support_map_iff] at hx
  obtain ⟨i, _, rfl⟩ := hx
  fin_cases i <;> norm_num [ternaryCoin]

/-- For every prime `q ≥ 2` (including `q = 2`), every residue class in `ZMod q` has mass at most
`1 / 2` under `pmfTernary` reduced modulo `q`. -/
theorem pmfTernary_mod_le {q : ℕ} [Fact (Nat.Prime q)] (a : ZMod q) :
    ((pmfTernary.map (Int.cast : ℤ → ZMod q)) a).toReal ≤ 1 / 2 := by
  classical
  have h1ne0 : (1 : ZMod q) ≠ 0 := one_ne_zero
  have hm1ne0 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have heq : (pmfTernary.map (Int.cast : ℤ → ZMod q)) a =
      ∑ i : Fin 4, if a = (ternaryCoin i : ZMod q) then PMF.uniformOfFintype (Fin 4) i else 0 := by
    rw [pmfTernary, PMF.map_comp, PMF.map_apply, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => by simp [Function.comp_apply]
  rw [heq]
  have hsum : (∑ i : Fin 4,
      if a = (ternaryCoin i : ZMod q) then PMF.uniformOfFintype (Fin 4) i else 0) ≤
      (2 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ := by
    rw [Fin.sum_univ_four]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
    have ht0 : ternaryCoin 0 = -1 := by decide
    have ht1 : ternaryCoin 1 = 1 := by decide
    have ht2 : ternaryCoin 2 = 0 := by decide
    have ht3 : ternaryCoin 3 = 0 := by decide
    rw [ht0, ht1, ht2, ht3]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero]
    by_cases ha : a = 0
    · subst ha
      have h0 : ¬ ((0 : ZMod q) = -1) := fun h => hm1ne0 h.symm
      have h1 : ¬ ((0 : ZMod q) = 1) := fun h => h1ne0 h.symm
      simp only [h0, h1, ↓reduceIte, zero_add]
      rw [two_mul]
    · simp only [ha, ↓reduceIte, add_zero]
      have hle : ∀ p : Prop, [Decidable p] → (if p then (4 : ℝ≥0∞)⁻¹ else 0) ≤ (4 : ℝ≥0∞)⁻¹ :=
        fun p _ => by split_ifs <;> simp
      rw [two_mul]
      exact add_le_add (hle _) (hle _)
  have hreal := ENNReal.toReal_mono (by finiteness) hsum
  refine hreal.trans (le_of_eq ?_)
  norm_num

/-- Sampler for an i.i.d. ternary matrix `R : Matrix (Fin mbar) (Fin l) ℤ`. -/
noncomputable def sampleTernaryMatrix (mbar l : ℕ) : PMF (Matrix (Fin mbar) (Fin l) ℤ) :=
  (PMF.uniformOfFintype (Matrix (Fin mbar) (Fin l) (Fin 4))).map
    fun C => Matrix.of fun r c => ternaryCoin (C r c)

/-- Defining equation for `sampleTernaryMatrix`. -/
theorem sampleTernaryMatrix_eq (mbar l : ℕ) :
    sampleTernaryMatrix mbar l =
      (PMF.uniformOfFintype (Matrix (Fin mbar) (Fin l) (Fin 4))).map
        fun C => Matrix.of fun r c => ternaryCoin (C r c) := by
  rfl

/-- Every entry of a matrix in the support of `sampleTernaryMatrix` has absolute value
at most `1`. -/
theorem abs_entry_le_one_of_mem_support_sampleTernaryMatrix {mbar l : ℕ}
    {R : Matrix (Fin mbar) (Fin l) ℤ} (hR : R ∈ (sampleTernaryMatrix mbar l).support)
    (r : Fin mbar) (c : Fin l) : |R r c| ≤ 1 := by
  obtain ⟨C, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hR
  dsimp [Matrix.of_apply, ternaryCoin]
  generalize C r c = i
  fin_cases i <;> norm_num

/-- One column of `sampleTernaryMatrix` reduced modulo `q` has max point mass at most
`(1 / 2) ^ mbar`. -/
theorem ternaryCol_mod_mass_le {mbar q : ℕ} [Fact (Nat.Prime q)]
    (x : Fin mbar → ZMod q) :
    (((PMF.uniformOfFintype (Fin mbar → Fin 4)).map fun c i =>
      (ternaryCoin (c i) : ZMod q)) x).toReal ≤ (1 / 2 : ℝ) ^ mbar := by
  classical
  have hpi : (PMF.uniformOfFintype (Fin mbar → Fin 4)).map (fun c i =>
      (ternaryCoin (c i) : ZMod q)) =
      Cslib.Probability.PMF.pi (fun _ : Fin mbar => pmfTernary.map (Int.cast : ℤ → ZMod q)) := by
    have hunif : PMF.uniformOfFintype (Fin mbar → Fin 4) =
        Cslib.Probability.PMF.pi (fun _ : Fin mbar => PMF.uniformOfFintype (Fin 4)) := by
      ext c
      simp [PMF.uniformOfFintype_apply, Cslib.Probability.PMF.pi_apply, Fintype.card_pi,
        ENNReal.inv_pow]
    rw [hunif]
    ext y
    rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply, tsum_fintype]
    have hfactor : (∑ c : Fin mbar → Fin 4,
        if y = (fun i => (ternaryCoin (c i) : ZMod q)) then
          ∏ i : Fin mbar, PMF.uniformOfFintype (Fin 4) (c i)
        else 0) =
        ∏ i : Fin mbar, ∑ a : Fin 4,
          if y i = (ternaryCoin a : ZMod q) then PMF.uniformOfFintype (Fin 4) a else 0 := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hy : y = fun i => (ternaryCoin (c i) : ZMod q)
      · subst hy
        simp
      · simp only [hy, ↓reduceIte]
        have hex : ∃ i : Fin mbar, y i ≠ (ternaryCoin (c i) : ZMod q) := by
          by_contra hall
          push Not at hall
          exact hy (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    trans (∑ c : Fin mbar → Fin 4,
      if y = (fun i => (ternaryCoin (c i) : ZMod q)) then
        ∏ i : Fin mbar, PMF.uniformOfFintype (Fin 4) (c i)
      else 0)
    · exact Finset.sum_congr rfl fun c _ => by simp [Cslib.Probability.PMF.pi_apply]
    · rw [hfactor]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [pmfTernary, PMF.map_comp, PMF.map_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun a _ => by simp [Function.comp_apply]
  rw [hpi, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  calc ∏ i : Fin mbar, (((pmfTernary.map (Int.cast : ℤ → ZMod q)) (x i)).toReal)
      ≤ ∏ _i : Fin mbar, (1 / 2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i _ => pmfTernary_mod_le (x i)
    _ = (1 / 2 : ℝ) ^ mbar := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Three-Block Index Splitting -/

/-- Equivalence splitting `Fin m` into `Fin a ⊕ Fin b ⊕ Fin (m - (a + b))` when `a + b ≤ m`. -/
def splitFin3 {a b m : ℕ} (h : a + b ≤ m) :
    Fin a ⊕ Fin b ⊕ Fin (m - (a + b)) ≃ Fin m where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr (Sum.inl j) => ⟨a + j.val, by omega⟩
    | Sum.inr (Sum.inr l) => ⟨a + b + l.val, by omega⟩
  invFun x :=
    if h1 : x.val < a then Sum.inl ⟨x.val, h1⟩
    else if h2 : x.val < a + b then Sum.inr (Sum.inl ⟨x.val - a, by omega⟩)
    else Sum.inr (Sum.inr ⟨x.val - (a + b), by omega⟩)
  left_inv x := by
    rcases x with i | j | l
    · simp [i.isLt]
    · have h1 : ¬ (a + j.val < a) := by omega
      have h2 : a + j.val < a + b := by omega
      simp [h1, h2]
    · have h1 : ¬ (a + b + l.val < a) := by omega
      have h2 : ¬ (a + b + l.val < a + b) := by omega
      simp [h1, h2]
  right_inv x := by
    by_cases h1 : x.val < a
    · simp [h1]
    · by_cases h2 : x.val < a + b
      · simp only [h1, ↓reduceDIte, h2]
        apply Fin.ext; dsimp; omega
      · simp only [h1, ↓reduceDIte, h2]
        apply Fin.ext; dsimp; omega

/-- Helper arithmetic inequality `n * k + 5 * n * k ≤ m` from `6 * n * k ≤ m`. -/
theorem nk_add_five_nk_le {n k m : ℕ} (hm : 6 * n * k ≤ m) : n * k + 5 * n * k ≤ m := by
  have heq : n * k + 5 * n * k = 6 * n * k := by ring
  omega

/-- Evaluation of `splitFin3` on the first block. -/
theorem splitFin3_inl_val {a b m : ℕ} (h : a + b ≤ m) (i : Fin a) :
    (splitFin3 h (Sum.inl i)).val = i.val := by
  rfl

/-- Evaluation of `splitFin3` on the second block. -/
theorem splitFin3_inr_inl_val {a b m : ℕ} (h : a + b ≤ m) (j : Fin b) :
    (splitFin3 h (Sum.inr (Sum.inl j))).val = a + j.val := by
  rfl

/-- Evaluation of `splitFin3` on the third block. -/
theorem splitFin3_inr_inr_val {a b m : ℕ} (h : a + b ≤ m) (l : Fin (m - (a + b))) :
    (splitFin3 h (Sum.inr (Sum.inr l))).val = a + b + l.val := by
  rfl

end Papers.arxiv_2109_15049
