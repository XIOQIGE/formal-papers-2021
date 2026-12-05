module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, "On the derivative of the
   Minkowski question-mark function", arXiv:2107.00461, https://arxiv.org/abs/2107.00461, DOI:
   https://doi.org/10.1070/im9039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2107_00461.ContinuantBounds
public import Papers.arxiv_2107_00461.Defs
public import Papers.arxiv_2107_00461.DigitElimination

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Rat.Cast.Order

/-!
# Block Decomposition and Lower Deviation Estimates (Section 4)

This module formalizes Section 4 (*Blocks structure*) of Dmitry Gayfulin, *On the derivative of
the Minkowski question-mark function* (`arXiv:2107.00461`), decomposing the prefix `[0; A_{t₀}]`
into geometric blocks `B₁, …, B_{N+1}` with endpoints `t_k = λ^k t_0` (`0 ≤ k ≤ N`) and
`t_{N+1} = 0`:

- Block slices `cfBlock`, exact rational endpoints `blockTime`, rightmost block maxima
  `blockMaxDigit` and `blockMaxIdx`, short prefix blocks `shortBlock`, normalized block maxima
  `blockCoeff`, and continuant excess parameters `blockF` and `shortBlockF`.
- Lemma 4.1 (`\label{fklogtkneg}`): `lemma_fklogtkneg` (for all `1 ≤ i ≤ N` short-prefix
  prefixes) and `lemma_fklogtkneg_full` (for the full prefix `[0; A_{t₀}]`).
- Lemma 4.2 (`\label{uniformlem}`): `lemma_uniformlem`, handling all `1 ≤ k ≤ N + 1` and ruling
  out the negative deviation branch at `k = N + 1` via `0 < φ⁽¹⁾_x(t_N)`.
- Unconditional exact block estimates `cfBlock_phi1_exact_lower` and `block_phi1_exact_lower`, plus
  `phi1List_shortBlock_ge_neg_two_sub_shortBlockF`.
- Guarded Lemma 4.3 (`\label{philowest}`): `lemma_philowest_guarded` assuming the lower bound
  `(t₀ : ℝ) ^ (-ε ^ 5) ≤ c_k`, and Guarded Lemma 4.4 (`\label{mainlowest}`):
  `lemma_mainlowest_guarded` assuming `∀ k ∈ Icc 1 N, (t₀ : ℝ) ^ (-ε ^ 5) ≤ c_k`.
- Complementary Case B (`blocks_small_coeff_dichotomy`): if `∃ k ∈ Icc 1 N, c_k < t₀ ^ (-ε ^ 5)`
  under uniformity, then `10 * κ₄ * √(t₀ * log t₀) ≤ φ⁽¹⁾_x(t₀)` directly.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.00461».cfBlock`, `Papers.«arxiv-2107.00461».blockTime`
- `Papers.«arxiv-2107.00461».blockMaxDigit`, `Papers.«arxiv-2107.00461».blockMaxIdx`,
  `Papers.«arxiv-2107.00461».shortBlock`
- `Papers.«arxiv-2107.00461».blockCoeff`, `Papers.«arxiv-2107.00461».blockF`,
  `Papers.«arxiv-2107.00461».shortBlockF`
- `Papers.«arxiv-2107.00461».lemma_fklogtkneg`,
  `Papers.«arxiv-2107.00461».lemma_fklogtkneg_full`
- `Papers.«arxiv-2107.00461».lemma_uniformlem`
- `Papers.«arxiv-2107.00461».cfBlock_phi1_exact_lower`,
  `Papers.«arxiv-2107.00461».block_phi1_exact_lower`
- `Papers.«arxiv-2107.00461».lemma_philowest_guarded`,
  `Papers.«arxiv-2107.00461».lemma_mainlowest_guarded`
- `Papers.«arxiv-2107.00461».blocks_small_coeff_dichotomy`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.00461`), Section 4
(Lemmas 4.1 `\label{fklogtkneg}`, 4.2 `\label{uniformlem}`, 4.3 `\label{philowest}`, and
4.4 `\label{mainlowest}`). See `README.md#formalization-notes` regarding the lower-bound guard
`(t₀ : ℝ) ^ (-ε ^ 5) ≤ c_k` in Lemmas 4.3 (`\label{philowest}`) and 4.4 (`\label{mainlowest}`).
-/

public section

namespace Papers.arxiv_2107_00461

open Real GenContFract Finset Filter Topology

private theorem Icc_succ_right {a n : ℕ} (h : a ≤ n + 1) :
    Icc a (n + 1) = insert (n + 1) (Icc a n) := by
  ext x; simp only [mem_Icc, mem_insert]; omega

private theorem one_le_log_of_three_le {t₀ : ℕ} (ht₀ : 3 ≤ t₀) : 1 ≤ Real.log (t₀ : ℝ) := by
  have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have : (3 : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast ht₀
  simpa using Real.log_le_log (Real.exp_pos 1) (by linarith)

private theorem sqrt_pow_nat {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    Real.sqrt (a ^ n) = (Real.sqrt a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha _), ih]

/-! ### Continued-Fraction Blocks `cfBlock` -/

/-- The contiguous block `(a_{u+1}, a_{u+2}, …, a_v)` of partial quotients of `x`. -/
noncomputable def cfBlock (x : ℝ) (u v : ℕ) : List ℕ :=
  (List.range (v - u)).map fun j ↦ GenContFract.cfDigit x (u + j + 1)

/-- Defining equation for `cfBlock`. -/
theorem cfBlock_def (x : ℝ) (u v : ℕ) :
    cfBlock x u v = (List.range (v - u)).map fun j ↦ GenContFract.cfDigit x (u + j + 1) := by rfl

/-- `cfBlock x 0 t = cfPrefix x t`. -/
@[simp]
theorem cfBlock_zero (x : ℝ) (t : ℕ) : cfBlock x 0 t = cfPrefix x t := by
  simp [cfBlock_def, cfPrefix_def]

/-- Length of `cfBlock x u v` is `v - u`. -/
@[simp]
theorem cfBlock_length (x : ℝ) (u v : ℕ) : (cfBlock x u v).length = v - u := by simp [cfBlock_def]

/-- `cfBlock x u u = []`. -/
@[simp]
theorem cfBlock_self (x : ℝ) (u : ℕ) : cfBlock x u u = [] := by simp [cfBlock_def]

/-- Concatenation of adjacent blocks: `cfBlock x u v ++ cfBlock x v w = cfBlock x u w` for
`u ≤ v ≤ w`. -/
theorem cfBlock_append (x : ℝ) {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    cfBlock x u v ++ cfBlock x v w = cfBlock x u w := by
  refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
  simp only [cfBlock_def, List.getElem_append, List.length_map, List.length_range] at hi ⊢
  split_ifs with h
  · simp
  · simp only [List.getElem_map, List.getElem_range]; congr 1; omega

/-- Right-extension `cfBlock x u (v + 1) = cfBlock x u v ++ [cfDigit x (v + 1)]` for `u ≤ v`. -/
theorem cfBlock_succ_right (x : ℝ) {u v : ℕ} (huv : u ≤ v) :
    cfBlock x u (v + 1) = cfBlock x u v ++ [GenContFract.cfDigit x (v + 1)] := by
  rw [← cfBlock_append x huv (Nat.le_succ v)]; simp [cfBlock_def]

/-- Every entry of `cfBlock x u v` is at least `1` when `x ∈ [0, 1)` is irrational. -/
theorem one_le_of_mem_cfBlock {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hirr : Irrational x)
    {u v a : ℕ} (ha : a ∈ cfBlock x u v) : 1 ≤ a := by
  rw [cfBlock_def, List.mem_map] at ha; obtain ⟨j, _, rfl⟩ := ha
  exact (GenContFract.irrational_iff_forall_one_le_cfDigit ⟨hx0, hx1⟩).mp hirr (u + j + 1)
    (by omega)

/-- Sum decomposition `partialQuotSum x u + (cfBlock x u v).sum = partialQuotSum x v` for
`u ≤ v`. -/
theorem sum_cfBlock_add (x : ℝ) {u v : ℕ} (huv : u ≤ v) :
    partialQuotSum x u + (cfBlock x u v).sum = partialQuotSum x v := by
  have hp : cfPrefix x u ++ cfBlock x u v = cfPrefix x v := by
    simpa [cfBlock_zero] using cfBlock_append x (Nat.zero_le u) huv
  have hs := congrArg List.sum hp
  rwa [List.sum_append, ← partialQuotSum_eq_sum_cfPrefix, ← partialQuotSum_eq_sum_cfPrefix] at hs

/-- Increment formula `phi1 x v - phi1 x u = phi1List (cfBlock x u v)` for `u ≤ v`. -/
theorem phi1_sub_eq_phi1List_cfBlock (x : ℝ) {u v : ℕ} (huv : u ≤ v) :
    phi1 x v - phi1 x u = phi1List (cfBlock x u v) := by
  have hp : cfPrefix x u ++ cfBlock x u v = cfPrefix x v := by
    simpa [cfBlock_zero] using cfBlock_append x (Nat.zero_le u) huv
  rw [phi1_eq_phi1List, phi1_eq_phi1List, ← hp, phi1List_append]; ring

private theorem seq_step_le_of_step {t : ℕ → ℕ} {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b)
    (ht : ∀ k ∈ Icc (a + 1) b, t k ≤ t (k - 1)) : t m ≤ t a := by
  induction m with
  | zero => rw [show a = 0 by omega]
  | succ m ih =>
    by_cases heq : a = m + 1
    · rw [heq]
    · exact (ht (m + 1) (mem_Icc.mpr ⟨by omega, hmb⟩)).trans (ih (by omega) (by omega))

private theorem sum_cfBlock_eq {α : Type*} [AddCommMonoid α] (f : List ℕ → α)
    (hf0 : f [] = 0) (hfa : ∀ A B, f (A ++ B) = f A + f B)
    {x : ℝ} {t : ℕ → ℕ} {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1)
    (ht : ∀ k ∈ Icc a b, t k ≤ t (k - 1)) :
    ∑ k ∈ Icc a b, f (cfBlock x (t k) (t (k - 1))) = f (cfBlock x (t b) (t (a - 1))) := by
  induction b with
  | zero => simp [show a = 1 by omega, hf0]
  | succ b ih =>
    by_cases hba : a ≤ b + 1
    · have ht' : ∀ k ∈ Icc a b, t k ≤ t (k - 1) :=
        fun k hk ↦ ht k (Icc_subset_Icc_right (Nat.le_succ b) hk)
      have htb1 : t (b + 1) ≤ t b := ht (b + 1) (mem_Icc.mpr ⟨hba, le_rfl⟩)
      have htb_le := seq_step_le_of_step (by omega : a - 1 ≤ b) (by omega)
        fun j hj ↦ ht j (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩)
      rw [Icc_succ_right hba, sum_insert (by simp only [mem_Icc]; omega), ih hba ht',
        Nat.add_sub_cancel, ← hfa, cfBlock_append x htb1 htb_le]
    · simp [show a = b + 2 by omega, hf0]

private theorem sum_cfBlock_telescope {x : ℝ} {t : ℕ → ℕ} {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b + 1) (ht : ∀ k ∈ Icc a b, t k ≤ t (k - 1)) :
    (∑ k ∈ Icc a b, (cfBlock x (t k) (t (k - 1))).sum) = (cfBlock x (t b) (t (a - 1))).sum :=
  sum_cfBlock_eq List.sum List.sum_nil (fun _ _ ↦ List.sum_append) ha hab ht

private theorem continuant_prod_le_cfBlock {x : ℝ} {t : ℕ → ℕ} {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b + 1) (ht : ∀ k ∈ Icc a b, t k ≤ t (k - 1)) :
    ∏ k ∈ Icc a b, GenContFract.continuant (cfBlock x (t k) (t (k - 1))) ≤
      GenContFract.continuant (cfBlock x (t b) (t (a - 1))) := by
  induction b with
  | zero => simp [show a = 1 by omega, continuant_nil]
  | succ b ih =>
    by_cases hba : a ≤ b + 1
    · have ht' : ∀ k ∈ Icc a b, t k ≤ t (k - 1) :=
        fun k hk ↦ ht k (Icc_subset_Icc_right (Nat.le_succ b) hk)
      have htb1 : t (b + 1) ≤ t b := ht (b + 1) (mem_Icc.mpr ⟨hba, le_rfl⟩)
      have htb_le := seq_step_le_of_step (by omega : a - 1 ≤ b) (by omega)
        fun j hj ↦ ht j (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩)
      rw [Icc_succ_right hba, prod_insert (by simp only [mem_Icc]; omega), Nat.add_sub_cancel]
      refine (Nat.mul_le_mul_left _ (ih hba ht')).trans ?_
      rw [← cfBlock_append x htb1 htb_le]; exact continuant_append_ge_mul _ _
    · simp [show a = b + 2 by omega, continuant_nil]

private theorem phi1_sub_eq_sum_cfBlock {x : ℝ} {t : ℕ → ℕ} {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b + 1) (ht : ∀ k ∈ Icc a b, t k ≤ t (k - 1)) :
    phi1 x (t (a - 1)) - phi1 x (t b) = ∑ k ∈ Icc a b, phi1List (cfBlock x (t k) (t (k - 1))) := by
  have htb_le : t b ≤ t (a - 1) := by
    by_cases hba : a ≤ b
    · exact seq_step_le_of_step (by omega) le_rfl
        fun j hj ↦ ht j (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩)
    · rw [show a = b + 1 by omega, Nat.add_sub_cancel]
  rw [phi1_sub_eq_phi1List_cfBlock x htb_le,
    sum_cfBlock_eq phi1List phi1List_nil phi1List_append ha hab ht]

/-! ### Block Endpoints `blockTime` -/

/-- Exact integer block endpoints `t_k = λ^k t₀` for `0 ≤ k ≤ N` and `t_{N+1} = 0`, defined
using the reduced numerator and denominator of `lam : ℚ`. -/
def blockTime (lam : ℚ) (N t₀ k : ℕ) : ℕ :=
  if N < k then 0 else (t₀ / lam.den ^ k) * lam.num.toNat ^ k

/-- Defining equation for `blockTime`. -/
theorem blockTime_def (lam : ℚ) (N t₀ k : ℕ) :
    blockTime lam N t₀ k =
      if N < k then 0 else (t₀ / lam.den ^ k) * lam.num.toNat ^ k := by rfl

/-- `blockTime lam N t₀ 0 = t₀`. -/
@[simp]
theorem blockTime_zero (lam : ℚ) (N t₀ : ℕ) : blockTime lam N t₀ 0 = t₀ := by simp [blockTime_def]

/-- `blockTime lam N t₀ (N + 1) = 0`. -/
@[simp]
theorem blockTime_succ_N (lam : ℚ) (N t₀ : ℕ) : blockTime lam N t₀ (N + 1) = 0 := by
  simp [blockTime_def]

private theorem rat_num_pos_of_pos {lam : ℚ} (hlam0 : 0 < lam) : 0 < lam.num := by
  have hr : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
  have hd : (0 : ℝ) < lam.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero lam.den_nz)
  rw [Rat.cast_def, div_pos_iff_of_pos_right hd] at hr; exact_mod_cast hr

/-- Exact real value `(blockTime lam N t₀ k : ℝ) = (lam : ℝ) ^ k * (t₀ : ℝ)` whenever `0 < lam`,
`lam.den ^ N ∣ t₀`, and `k ≤ N`. -/
theorem blockTime_cast_real {lam : ℚ} (hlam0 : 0 < lam) {N t₀ k : ℕ}
    (hdvd : lam.den ^ N ∣ t₀) (hk : k ≤ N) :
    (blockTime lam N t₀ k : ℝ) = (lam : ℝ) ^ k * (t₀ : ℝ) := by
  simp only [blockTime_def, show ¬ N < k by omega, ↓reduceIte]
  have hnum_r : (lam.num.toNat : ℝ) = (lam.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (rat_num_pos_of_pos hlam0).le
  have hden_pos : (0 : ℝ) < lam.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero lam.den_nz)
  have hlam_eq : (lam : ℝ) = (lam.num.toNat : ℝ) / (lam.den : ℝ) := by rw [Rat.cast_def, hnum_r]
  have hcast : ((t₀ / lam.den ^ k : ℕ) : ℝ) * (lam.den : ℝ) ^ k = (t₀ : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel ((Nat.pow_dvd_pow lam.den hk).trans hdvd)
  have hdiv_r : ((t₀ / lam.den ^ k : ℕ) : ℝ) = (t₀ : ℝ) / (lam.den : ℝ) ^ k :=
    eq_div_of_mul_eq (pow_ne_zero k hden_pos.ne') hcast
  push_cast; rw [hdiv_r, hlam_eq, div_pow]; ring

/-- Positivity `0 < blockTime lam N t₀ k` for `0 < lam`, `0 < t₀`, `lam.den ^ N ∣ t₀`, and
`k ≤ N`. -/
theorem blockTime_pos {lam : ℚ} (hlam0 : 0 < lam) {N t₀ k : ℕ} (ht₀ : 0 < t₀)
    (hdvd : lam.den ^ N ∣ t₀) (hk : k ≤ N) : 0 < blockTime lam N t₀ k := by
  have hc : (0 : ℝ) < (blockTime lam N t₀ k : ℝ) := by
    rw [blockTime_cast_real hlam0 hdvd hk]
    have : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
    have : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr ht₀; positivity
  exact_mod_cast hc

/-- Monotonicity `blockTime lam N t₀ N ≤ blockTime lam N t₀ k` for `0 < lam < 1`,
`lam.den ^ N ∣ t₀`, and `k ≤ N`. -/
theorem blockTime_N_le {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N t₀ k : ℕ}
    (hdvd : lam.den ^ N ∣ t₀) (hk : k ≤ N) : blockTime lam N t₀ N ≤ blockTime lam N t₀ k := by
  have hc : (blockTime lam N t₀ N : ℝ) ≤ (blockTime lam N t₀ k : ℝ) := by
    rw [blockTime_cast_real hlam0 hdvd le_rfl, blockTime_cast_real hlam0 hdvd hk]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (Rat.cast_pos.mpr hlam0).le (by exact_mod_cast hlam1.le) hk)
      (Nat.cast_nonneg _)
  exact_mod_cast hc

/-- Strict step decrease `blockTime lam N t₀ k < blockTime lam N t₀ (k - 1)` for all
`k ∈ Icc 1 (N + 1)` when `0 < lam < 1`, `0 < t₀`, and `lam.den ^ N ∣ t₀`. -/
theorem blockTime_strictAnti {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N t₀ k : ℕ}
    (ht₀ : 0 < t₀) (hdvd : lam.den ^ N ∣ t₀) (hk : k ∈ Icc 1 (N + 1)) :
    blockTime lam N t₀ k < blockTime lam N t₀ (k - 1) := by
  simp only [mem_Icc] at hk
  by_cases hkN : k = N + 1
  · subst hkN; rw [blockTime_succ_N, Nat.add_sub_cancel]; exact blockTime_pos hlam0 ht₀ hdvd le_rfl
  · have hc : (blockTime lam N t₀ k : ℝ) < (blockTime lam N t₀ (k - 1) : ℝ) := by
      rw [blockTime_cast_real hlam0 hdvd (by omega), blockTime_cast_real hlam0 hdvd (by omega)]
      have hlam_r0 : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
      have hlam_r1 : (lam : ℝ) < 1 := by exact_mod_cast hlam1
      have ht0_r : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr ht₀
      have hpow : (lam : ℝ) ^ k < (lam : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        nlinarith [pow_pos hlam_r0 (k - 1)]
      exact mul_lt_mul_of_pos_right hpow ht0_r
    exact_mod_cast hc

/-- Non-strict step inequality `blockTime lam N t₀ k ≤ blockTime lam N t₀ (k - 1)` for all
`k ∈ Icc 1 (N + 1)` when `0 < lam < 1` and `lam.den ^ N ∣ t₀`. -/
theorem blockTime_le_pred {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N t₀ k : ℕ}
    (hdvd : lam.den ^ N ∣ t₀) (hk : k ∈ Icc 1 (N + 1)) :
    blockTime lam N t₀ k ≤ blockTime lam N t₀ (k - 1) := by
  by_cases ht0 : t₀ = 0
  · subst ht0; simp [blockTime_def]
  · exact (blockTime_strictAnti hlam0 hlam1 (Nat.pos_of_ne_zero ht0) hdvd hk).le

/-- Upper bound `blockTime lam N t₀ k ≤ t₀` for all `k : ℕ` when `0 < lam < 1` and
`lam.den ^ N ∣ t₀`. -/
theorem blockTime_le_top {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N t₀ : ℕ}
    (hdvd : lam.den ^ N ∣ t₀) (k : ℕ) : blockTime lam N t₀ k ≤ t₀ := by
  by_cases hk : k ≤ N
  · have hc : (blockTime lam N t₀ k : ℝ) ≤ (t₀ : ℝ) := by
      rw [blockTime_cast_real hlam0 hdvd hk]
      have hpow : (lam : ℝ) ^ k ≤ 1 :=
        pow_le_one₀ (Rat.cast_pos.mpr hlam0).le (by exact_mod_cast hlam1.le)
      nlinarith [Nat.cast_nonneg (α := ℝ) t₀]
    exact_mod_cast hc
  · simp only [blockTime_def, show N < k by omega, ↓reduceIte]; exact Nat.zero_le _

/-- Exact block length in `ℝ`: for `k ∈ Icc 1 N`,
`((blockTime lam N t₀ (k - 1) - blockTime lam N t₀ k : ℕ) : ℝ) =`
`(1 - (lam : ℝ)) * (lam : ℝ) ^ (k - 1) * (t₀ : ℝ)`. -/
theorem blockTime_sub_cast_real {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N t₀ k : ℕ}
    (hdvd : lam.den ^ N ∣ t₀) (hk : k ∈ Icc 1 N) :
    ((blockTime lam N t₀ (k - 1) - blockTime lam N t₀ k : ℕ) : ℝ) =
      (1 - (lam : ℝ)) * (lam : ℝ) ^ (k - 1) * (t₀ : ℝ) := by
  simp only [mem_Icc] at hk
  have hle := blockTime_le_pred hlam0 hlam1 hdvd (mem_Icc.mpr ⟨hk.1, by omega⟩)
  have hpow : (lam : ℝ) ^ k = (lam : ℝ) ^ (k - 1) * (lam : ℝ) := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  rw [Nat.cast_sub hle, blockTime_cast_real hlam0 hdvd (by omega),
    blockTime_cast_real hlam0 hdvd hk.2, hpow]; ring

/-- Universal block-length lower bound for all `k ∈ Icc 1 (N + 1)`:
`(1 - (lam : ℝ)) * (lam : ℝ) ^ N * (t₀ : ℝ) ≤`
`((blockTime lam N t₀ (k - 1) - blockTime lam N t₀ k : ℕ) : ℝ)`. -/
theorem blockTime_sub_ge {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N t₀ k : ℕ}
    (hdvd : lam.den ^ N ∣ t₀) (hk : k ∈ Icc 1 (N + 1)) :
    (1 - (lam : ℝ)) * (lam : ℝ) ^ N * (t₀ : ℝ) ≤
      ((blockTime lam N t₀ (k - 1) - blockTime lam N t₀ k : ℕ) : ℝ) := by
  simp only [mem_Icc] at hk
  have hlam_r0 : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
  have hlam_r1 : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  by_cases hkN : k = N + 1
  · subst hkN; rw [Nat.add_sub_cancel, blockTime_succ_N, Nat.sub_zero,
      blockTime_cast_real hlam0 hdvd le_rfl]
    have : (0 : ℝ) ≤ (lam : ℝ) ^ N * (t₀ : ℝ) := by positivity
    nlinarith
  · rw [blockTime_sub_cast_real hlam0 hlam1 hdvd (mem_Icc.mpr ⟨hk.1, by omega⟩)]
    have hpow := pow_le_pow_of_le_one hlam_r0.le hlam_r1.le (by omega : k - 1 ≤ N)
    have : 0 ≤ (1 - (lam : ℝ)) * (t₀ : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) t₀]
    nlinarith

/-! ### Block Maxima `blockMaxDigit`, Rightmost Index `blockMaxIdx`, and `shortBlock` -/

/-- The maximum partial quotient in the block `(a_{u+1}, …, a_v)`. -/
noncomputable def blockMaxDigit (x : ℝ) (u v : ℕ) : ℕ :=
  (Finset.Ico u v).sup fun j ↦ GenContFract.cfDigit x (j + 1)

/-- Defining equation for `blockMaxDigit`. -/
theorem blockMaxDigit_def (x : ℝ) (u v : ℕ) :
    blockMaxDigit x u v = (Finset.Ico u v).sup fun j ↦ GenContFract.cfDigit x (j + 1) := by rfl

/-- The rightmost index `m ∈ (u, v]` attaining `cfDigit x m = blockMaxDigit x u v`. -/
noncomputable def blockMaxIdx (x : ℝ) (u v : ℕ) : ℕ :=
  if h : u < v then
    ((Finset.Ico u v).filter fun j ↦
      GenContFract.cfDigit x (j + 1) = blockMaxDigit x u v).max' (by
        obtain ⟨j, hj, hs⟩ := Finset.exists_mem_eq_sup (Finset.Ico u v)
          (Finset.nonempty_Ico.mpr h) (fun j ↦ GenContFract.cfDigit x (j + 1))
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hs.symm⟩⟩) + 1
  else u

/-- Defining equation for `blockMaxIdx`. -/
theorem blockMaxIdx_def (x : ℝ) (u v : ℕ) :
    blockMaxIdx x u v =
      if h : u < v then
        ((Finset.Ico u v).filter fun j ↦
          GenContFract.cfDigit x (j + 1) = blockMaxDigit x u v).max' (by
            obtain ⟨j, hj, hs⟩ := Finset.exists_mem_eq_sup (Finset.Ico u v)
              (Finset.nonempty_Ico.mpr h) (fun j ↦ GenContFract.cfDigit x (j + 1))
            exact ⟨j, Finset.mem_filter.mpr ⟨hj, hs.symm⟩⟩) + 1
      else u := by rfl

/-- The short block `B' = (a_{u+1}, …, a_{m-1})` preceding the rightmost maximum index `m`. -/
noncomputable def shortBlock (x : ℝ) (u v : ℕ) : List ℕ := cfBlock x u (blockMaxIdx x u v - 1)

/-- Defining equation for `shortBlock`. -/
theorem shortBlock_def (x : ℝ) (u v : ℕ) :
    shortBlock x u v = cfBlock x u (blockMaxIdx x u v - 1) := by rfl

private theorem blockMaxIdx_pred_mem_filter (x : ℝ) {u v : ℕ} (h : u < v) :
    blockMaxIdx x u v - 1 ∈
      (Finset.Ico u v).filter fun j ↦ GenContFract.cfDigit x (j + 1) = blockMaxDigit x u v := by
  simp only [blockMaxIdx_def, h, ↓reduceDIte, Nat.add_sub_cancel]; exact Finset.max'_mem _ _

/-- Strict lower bound `u < blockMaxIdx x u v` when `u < v`. -/
theorem blockMaxIdx_gt {x : ℝ} {u v : ℕ} (h : u < v) : u < blockMaxIdx x u v := by
  have hm := Finset.mem_Ico.mp (Finset.mem_filter.mp (blockMaxIdx_pred_mem_filter x h)).1
  have hp : 0 < blockMaxIdx x u v := by simp only [blockMaxIdx_def, h, ↓reduceDIte]; omega
  omega

/-- Upper bound `blockMaxIdx x u v ≤ v` when `u < v`. -/
theorem blockMaxIdx_le {x : ℝ} {u v : ℕ} (h : u < v) : blockMaxIdx x u v ≤ v := by
  have hm := Finset.mem_Ico.mp (Finset.mem_filter.mp (blockMaxIdx_pred_mem_filter x h)).1
  have hp : 0 < blockMaxIdx x u v := by simp only [blockMaxIdx_def, h, ↓reduceDIte]; omega
  omega

/-- The partial quotient at `blockMaxIdx x u v` equals `blockMaxDigit x u v` when `u < v`. -/
theorem cfDigit_blockMaxIdx {x : ℝ} {u v : ℕ} (h : u < v) :
    GenContFract.cfDigit x (blockMaxIdx x u v) = blockMaxDigit x u v := by
  have heq := (Finset.mem_filter.mp (blockMaxIdx_pred_mem_filter x h)).2
  have := blockMaxIdx_gt (x := x) h
  rwa [show blockMaxIdx x u v - 1 + 1 = blockMaxIdx x u v by omega] at heq

/-- Maximality: `cfDigit x (j + 1) ≤ blockMaxDigit x u v` for all `j ∈ Finset.Ico u v`. -/
theorem cfDigit_le_blockMaxDigit {x : ℝ} {u v j : ℕ} (hj : j ∈ Finset.Ico u v) :
    GenContFract.cfDigit x (j + 1) ≤ blockMaxDigit x u v :=
  Finset.le_sup (f := fun i ↦ GenContFract.cfDigit x (i + 1)) hj

/-- Every member of `cfBlock x u v` is at most `blockMaxDigit x u v`. -/
theorem le_blockMaxDigit_of_mem_cfBlock {x : ℝ} {u v d : ℕ} (hd : d ∈ cfBlock x u v) :
    d ≤ blockMaxDigit x u v := by
  rw [cfBlock_def, List.mem_map] at hd; obtain ⟨j, hj, rfl⟩ := hd; rw [List.mem_range] at hj
  exact cfDigit_le_blockMaxDigit (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

/-- `blockMaxDigit x u v ∈ cfBlock x u v` when `u < v`. -/
theorem blockMaxDigit_mem_cfBlock {x : ℝ} {u v : ℕ} (h : u < v) :
    blockMaxDigit x u v ∈ cfBlock x u v := by
  have hm := Finset.mem_filter.mp (blockMaxIdx_pred_mem_filter x h)
  have hi := Finset.mem_Ico.mp hm.1
  rw [cfBlock_def, List.mem_map]
  refine ⟨blockMaxIdx x u v - 1 - u, List.mem_range.mpr (by omega), ?_⟩
  rw [show u + (blockMaxIdx x u v - 1 - u) + 1 = blockMaxIdx x u v - 1 + 1 by omega]; exact hm.2

/-- When `x ∈ [0, 1)` is irrational and `u < v`, `1 ≤ blockMaxDigit x u v`. -/
theorem one_le_blockMaxDigit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hirr : Irrational x)
    {u v : ℕ} (h : u < v) : 1 ≤ blockMaxDigit x u v :=
  one_le_of_mem_cfBlock hx0 hx1 hirr (blockMaxDigit_mem_cfBlock h)

/-- Rightmost property: every `j` with `blockMaxIdx x u v < j ≤ v` has
`cfDigit x j < blockMaxDigit x u v`. -/
theorem blockMaxIdx_rightmost {x : ℝ} {u v j : ℕ} (h : u < v)
    (hj1 : blockMaxIdx x u v < j) (hj2 : j ≤ v) :
    GenContFract.cfDigit x j < blockMaxDigit x u v := by
  have := blockMaxIdx_gt (x := x) h
  have hle : GenContFract.cfDigit x j ≤ blockMaxDigit x u v := by
    have hm1 : j - 1 ∈ Finset.Ico u v := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have h1 := cfDigit_le_blockMaxDigit (x := x) (j := j - 1) hm1
    rwa [show j - 1 + 1 = j by omega] at h1
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hj_mem : j - 1 ∈
      (Finset.Ico u v).filter fun i ↦ GenContFract.cfDigit x (i + 1) = blockMaxDigit x u v :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
      by rwa [show j - 1 + 1 = j by omega]⟩
  have hmax : j - 1 ≤ blockMaxIdx x u v - 1 := by
    simp only [blockMaxIdx_def, h, ↓reduceDIte, Nat.add_sub_cancel]; exact Finset.le_max' _ _ hj_mem
  omega

/-- Every entry of `shortBlock x u v` is at least `1` when `x ∈ [0, 1)` is irrational. -/
theorem one_le_of_mem_shortBlock {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hirr : Irrational x)
    {u v a : ℕ} (ha : a ∈ shortBlock x u v) : 1 ≤ a := one_le_of_mem_cfBlock hx0 hx1 hirr ha

/-- Concatenating `shortBlock x u v` with `[blockMaxDigit x u v]` yields
`cfBlock x u (blockMaxIdx x u v)` when `u < v`. -/
theorem shortBlock_append_max {x : ℝ} {u v : ℕ} (h : u < v) :
    shortBlock x u v ++ [blockMaxDigit x u v] = cfBlock x u (blockMaxIdx x u v) := by
  have := blockMaxIdx_gt (x := x) h
  rw [shortBlock_def, ← cfDigit_blockMaxIdx h]
  conv_rhs => rw [show blockMaxIdx x u v = (blockMaxIdx x u v - 1) + 1 by omega,
    cfBlock_succ_right x (by omega)]
  rw [show blockMaxIdx x u v - 1 + 1 = blockMaxIdx x u v by omega]

/-- Decomposition `phi1 x (blockMaxIdx x t_i t_{i-1})` into blocks `B_{i+1}, …, B_{N+1}`,
`shortBlock`, and `(M_i - κ₁)` (`\label{phimisum}`). -/
theorem phi1_blockMaxIdx_eq (x : ℝ) {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {N t₀ i : ℕ} (ht₀ : 0 < t₀) (hdvd : lam.den ^ N ∣ t₀) (hi : i ∈ Icc 1 N) :
    let t := blockTime lam N t₀
    let m := blockMaxIdx x (t i) (t (i - 1))
    phi1 x m =
      (∑ k ∈ Icc (i + 1) (N + 1), phi1List (cfBlock x (t k) (t (k - 1)))) +
        phi1List (shortBlock x (t i) (t (i - 1))) +
        ((blockMaxDigit x (t i) (t (i - 1)) : ℝ) - kappa1) := by
  intro t m; simp only [mem_Icc] at hi
  have hlt := blockTime_strictAnti hlam0 hlam1 ht₀ hdvd (mem_Icc.mpr ⟨hi.1, by omega⟩)
  have hm_gt : t i < m := blockMaxIdx_gt hlt
  have hsub : phi1 x (t i) = ∑ k ∈ Icc (i + 1) (N + 1), phi1List (cfBlock x (t k) (t (k - 1))) := by
    have ht := phi1_sub_eq_sum_cfBlock (x := x) (t := t) (a := i + 1) (b := N + 1)
      (by omega) (by omega) fun k hk ↦
        blockTime_le_pred hlam0 hlam1 hdvd (Icc_subset_Icc_left (by omega) hk)
    rwa [Nat.add_sub_cancel, show t (N + 1) = 0 from blockTime_succ_N lam N t₀, phi1_zero,
      sub_zero] at ht
  have hp : cfPrefix x m = cfPrefix x (t i) ++ (shortBlock x (t i) (t (i - 1)) ++
      [blockMaxDigit x (t i) (t (i - 1))]) := by
    rw [shortBlock_append_max hlt, ← cfBlock_zero, ← cfBlock_zero]
    exact (cfBlock_append x (Nat.zero_le (t i)) hm_gt.le).symm
  rw [phi1_eq_phi1List, hp, phi1List_append, phi1List_append, phi1List_singleton,
    ← phi1_eq_phi1List, hsub]; ring

/-! ### Block Coefficients `blockCoeff` and Continuant Excess `blockF`, `shortBlockF` -/

/-- Normalized block maximum `c_k = M_k / √(t_{k-1} * log t₀)`. -/
noncomputable def blockCoeff (x : ℝ) (lam : ℚ) (N t₀ k : ℕ) : ℝ :=
  (blockMaxDigit x (blockTime lam N t₀ k) (blockTime lam N t₀ (k - 1)) : ℝ) /
    Real.sqrt ((blockTime lam N t₀ (k - 1) : ℝ) * Real.log (t₀ : ℝ))

/-- Defining equation for `blockCoeff`. -/
theorem blockCoeff_def (x : ℝ) (lam : ℚ) (N t₀ k : ℕ) :
    blockCoeff x lam N t₀ k =
      (blockMaxDigit x (blockTime lam N t₀ k) (blockTime lam N t₀ (k - 1)) : ℝ) /
        Real.sqrt ((blockTime lam N t₀ (k - 1) : ℝ) * Real.log (t₀ : ℝ)) := by rfl

/-- Continuant excess `f` defined by `⟨cfBlock x u v⟩ = √2 ^ (S(cfBlock x u v) + f * L)`. -/
noncomputable def blockF (x : ℝ) (u v : ℕ) (L : ℝ) : ℝ :=
  (Real.log ((GenContFract.continuant (cfBlock x u v) : ℕ) : ℝ) / Real.log (Real.sqrt 2) -
    ((cfBlock x u v).sum : ℝ)) / L

/-- Defining equation for `blockF`. -/
theorem blockF_def (x : ℝ) (u v : ℕ) (L : ℝ) :
    blockF x u v L =
      (Real.log ((GenContFract.continuant (cfBlock x u v) : ℕ) : ℝ) / Real.log (Real.sqrt 2) -
        ((cfBlock x u v).sum : ℝ)) / L := by rfl

/-- Continuant excess `f'` for the short block `shortBlock x u v`. -/
noncomputable def shortBlockF (x : ℝ) (u v : ℕ) (L : ℝ) : ℝ :=
  (Real.log ((GenContFract.continuant (shortBlock x u v) : ℕ) : ℝ) / Real.log (Real.sqrt 2) -
    ((shortBlock x u v).sum : ℝ)) / L

/-- Defining equation for `shortBlockF`. -/
theorem shortBlockF_def (x : ℝ) (u v : ℕ) (L : ℝ) :
    shortBlockF x u v L =
      (Real.log ((GenContFract.continuant (shortBlock x u v) : ℕ) : ℝ) / Real.log (Real.sqrt 2) -
        ((shortBlock x u v).sum : ℝ)) / L := by rfl

private theorem log_sqrt_two_pos : 0 < Real.log (Real.sqrt 2) :=
  Real.log_pos ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

private theorem log_goldenRatio_eq :
    Real.log Real.goldenRatio = kappa1 * Real.log (Real.sqrt 2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [kappa1_def, Real.log_sqrt (by norm_num)]; field_simp [hlog2]

private theorem blockScale_pos {lam : ℚ} (hlam0 : 0 < lam) {N t₀ k : ℕ} (ht₀ : 1 < t₀)
    (hdvd : lam.den ^ N ∣ t₀) (hk : k ∈ Icc 1 (N + 1)) :
    0 < Real.sqrt ((blockTime lam N t₀ (k - 1) : ℝ) * Real.log (t₀ : ℝ)) := by
  simp only [mem_Icc] at hk
  have ht_r : (0 : ℝ) < blockTime lam N t₀ (k - 1) :=
    Nat.cast_pos.mpr (blockTime_pos hlam0 (by omega) hdvd (by omega))
  exact Real.sqrt_pos.mpr (mul_pos ht_r (Real.log_pos (by exact_mod_cast ht₀)))

/-- Positivity `0 < blockCoeff x lam N t₀ k` for `1 ≤ k ≤ N + 1` when `x ∈ [0, 1)` is irrational,
`0 < lam < 1`, `1 < t₀`, and `lam.den ^ N ∣ t₀`. -/
theorem blockCoeff_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hirr : Irrational x)
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) {N t₀ k : ℕ} (ht₀ : 1 < t₀)
    (hdvd : lam.den ^ N ∣ t₀) (hk : k ∈ Icc 1 (N + 1)) :
    0 < blockCoeff x lam N t₀ k := by
  rw [blockCoeff_def]
  have hdig : (1 : ℝ) ≤
      (blockMaxDigit x (blockTime lam N t₀ k) (blockTime lam N t₀ (k - 1)) : ℝ) := by
    exact_mod_cast one_le_blockMaxDigit hx0 hx1 hirr
      (blockTime_strictAnti hlam0 hlam1 (by omega) hdvd hk)
  exact div_pos (by linarith) (blockScale_pos hlam0 ht₀ hdvd hk)

/-- Identity `blockCoeff x lam N t₀ k * √(t_{k-1} * log t₀) = M_k` when `1 < t₀` and
`lam.den ^ N ∣ t₀`. -/
theorem blockCoeff_mul_sqrt (x : ℝ) {lam : ℚ} (hlam0 : 0 < lam) {N t₀ k : ℕ} (ht₀ : 1 < t₀)
    (hdvd : lam.den ^ N ∣ t₀) (hk : k ∈ Icc 1 (N + 1)) :
    blockCoeff x lam N t₀ k * Real.sqrt ((blockTime lam N t₀ (k - 1) : ℝ) * Real.log (t₀ : ℝ)) =
      (blockMaxDigit x (blockTime lam N t₀ k) (blockTime lam N t₀ (k - 1)) : ℝ) := by
  rw [blockCoeff_def, div_mul_cancel₀ _ (blockScale_pos hlam0 ht₀ hdvd hk).ne']

/-- Multiplication cancellation for `blockF`: `blockF x u v L * L = log ⟨B⟩ / log √2 - S(B)`
when `L ≠ 0`. -/
theorem blockF_mul (x : ℝ) (u v : ℕ) {L : ℝ} (hL : L ≠ 0) :
    blockF x u v L * L = Real.log ((GenContFract.continuant (cfBlock x u v) : ℕ) : ℝ) /
      Real.log (Real.sqrt 2) - ((cfBlock x u v).sum : ℝ) := by rw [blockF_def, div_mul_cancel₀ _ hL]

/-- Multiplication cancellation for `shortBlockF`:
`shortBlockF x u v L * L = log ⟨B'⟩ / log √2 - S(B')` when `L ≠ 0`. -/
theorem shortBlockF_mul (x : ℝ) (u v : ℕ) {L : ℝ} (hL : L ≠ 0) :
    shortBlockF x u v L * L = Real.log ((GenContFract.continuant (shortBlock x u v) : ℕ) : ℝ) /
      Real.log (Real.sqrt 2) - ((shortBlock x u v).sum : ℝ) := by
  rw [shortBlockF_def, div_mul_cancel₀ _ hL]

/-- Exact exponential identity `\langle cfBlock x u v \rangle = √2 ^ (S + f * L)` when `L ≠ 0` and
all entries of `cfBlock x u v` are at least `1`. -/
theorem continuant_cfBlock_eq_rpow_blockF {x : ℝ} {u v : ℕ}
    (hpos : ∀ a ∈ cfBlock x u v, 1 ≤ a) {L : ℝ} (hL : L ≠ 0) :
    ((GenContFract.continuant (cfBlock x u v) : ℕ) : ℝ) =
      (Real.sqrt 2) ^ (((cfBlock x u v).sum : ℝ) + blockF x u v L * L) := by
  have hcont_pos : (0 : ℝ) < ((GenContFract.continuant (cfBlock x u v) : ℕ) : ℝ) := by
    exact_mod_cast GenContFract.continuant_pos hpos
  rw [blockF_mul x u v hL, add_sub_cancel, Real.rpow_def_of_pos (Real.sqrt_pos.mpr (by norm_num)),
    mul_div_cancel₀ _ log_sqrt_two_pos.ne', Real.exp_log hcont_pos]

/-- Unconditional lower bound `-2 - blockF x u v L * L ≤ phi1List (cfBlock x u v)` for any block
of positive integers and `L ≠ 0`. -/
theorem phi1List_ge_neg_two_sub_blockF {x : ℝ} {u v : ℕ}
    (hpos : ∀ a ∈ cfBlock x u v, 1 ≤ a) {L : ℝ} (hL : L ≠ 0) :
    -2 - blockF x u v L * L ≤ phi1List (cfBlock x u v) := by
  have hlog_cont :
      Real.log ((1 / 2 : ℝ) * Real.goldenRatio ^ (cfBlock x u v).length) <
        Real.log ((GenContFract.continuant (cfBlock x u v) : ℕ) : ℝ) :=
    Real.log_lt_log (by positivity) (half_goldenRatio_pow_lt_continuant hpos)
  have hlhs :
      Real.log ((1 / 2 : ℝ) * Real.goldenRatio ^ (cfBlock x u v).length) =
        (-2 + kappa1 * ((cfBlock x u v).length : ℝ)) * Real.log (Real.sqrt 2) := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ Real.goldenRatio_pos.ne'), Real.log_pow,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, log_goldenRatio_eq,
      Real.log_sqrt (by norm_num)]; ring
  have hrhs :
      Real.log ((GenContFract.continuant (cfBlock x u v) : ℕ) : ℝ) =
        (((cfBlock x u v).sum : ℝ) + blockF x u v L * L) * Real.log (Real.sqrt 2) := by
    rw [blockF_mul x u v hL, add_sub_cancel, div_mul_cancel₀ _ log_sqrt_two_pos.ne']
  rw [hlhs, hrhs] at hlog_cont
  have hlt := lt_of_mul_lt_mul_right hlog_cont log_sqrt_two_pos.le
  rw [phi1List_def]; linarith

/-- Unconditional short-block lower bound
`-2 - shortBlockF x u v L * L ≤ phi1List (shortBlock x u v)` when all entries of
`shortBlock x u v` are at least `1` and `L ≠ 0`. -/
theorem phi1List_shortBlock_ge_neg_two_sub_shortBlockF {x : ℝ} {u v : ℕ}
    (hpos : ∀ a ∈ shortBlock x u v, 1 ≤ a) {L : ℝ} (hL : L ≠ 0) :
    -2 - shortBlockF x u v L * L ≤ phi1List (shortBlock x u v) := by
  simpa [shortBlock_def, shortBlockF_def, blockF_def] using
    phi1List_ge_neg_two_sub_blockF (x := x) (u := u) (v := blockMaxIdx x u v - 1) hpos hL

/-! ### Lemma 4.1 (`\label{fklogtkneg}`): Negativity of Weighted `f_k` Sums -/

private theorem eventually_ratio_lt_one {x : ℝ}
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (nhds 0)) :
    ∃ T : ℕ, ∀ t ≥ T,
      ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t) < 1 := by
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  refine ⟨T, fun t ht ↦ ?_⟩
  have hdist := hT t ht
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist

private theorem blockTime_N_ge_of_dvd {lam : ℚ} (hlam0 : 0 < lam) {N t₀ T : ℕ}
    (ht0 : lam.den ^ N * T ≤ t₀) :
    T ≤ blockTime lam N t₀ N := by
  simp only [blockTime_def, Nat.lt_irrefl, ↓reduceIte]
  have hdiv : T ≤ t₀ / lam.den ^ N :=
    (Nat.le_div_iff_mul_le (pow_pos (Nat.pos_of_ne_zero lam.den_nz) N)).mpr (by linarith)
  have hnum_pos : 0 < lam.num.toNat := by have := rat_num_pos_of_pos hlam0; omega
  exact hdiv.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow N _ hnum_pos))

private theorem fk_weighted_sum_neg_extra {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    {lam : ℚ} (hlam0 : 0 < lam) {N t₀ a m : ℕ} (ht₀ : 1 < t₀) (hdvd : lam.den ^ N ∣ t₀)
    (ha1 : 1 ≤ a) {E : List ℕ} (hE : ∀ z ∈ E, 1 ≤ z)
    (hprod_nat :
      GenContFract.continuant E * ∏ k ∈ Icc a (N + 1),
          GenContFract.continuant (cfBlock x (blockTime lam N t₀ k) (blockTime lam N t₀ (k - 1))) ≤
        GenContFract.continuant (cfPrefix x m))
    (hsum_nat :
      E.sum + ∑ k ∈ Icc a (N + 1),
          (cfBlock x (blockTime lam N t₀ k) (blockTime lam N t₀ (k - 1))).sum =
        partialQuotSum x m)
    (hratio :
      ((GenContFract.continuant (cfPrefix x m) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x m) < 1) :
    (Real.log ((GenContFract.continuant E : ℕ) : ℝ) / Real.log (Real.sqrt 2) - (E.sum : ℝ)) +
      ∑ k ∈ Icc a (N + 1),
        blockF x (blockTime lam N t₀ k) (blockTime lam N t₀ (k - 1))
            (Real.sqrt ((blockTime lam N t₀ (k - 1) : ℝ) * Real.log (t₀ : ℝ))) *
          Real.sqrt ((blockTime lam N t₀ (k - 1) : ℝ) * Real.log (t₀ : ℝ)) < 0 := by
  set t := blockTime lam N t₀
  have hsq_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hE_pos : (0 : ℝ) < ((GenContFract.continuant E : ℕ) : ℝ) := by
    exact_mod_cast GenContFract.continuant_pos hE
  have hblk_pos : ∀ k ∈ Icc a (N + 1),
      (0 : ℝ) < ((GenContFract.continuant (cfBlock x (t k) (t (k - 1))) : ℕ) : ℝ) := fun k _ ↦ by
    exact_mod_cast GenContFract.continuant_pos fun z hz ↦ one_le_of_mem_cfBlock hx0.le hx1 hirr hz
  have hprod_r :
      ((GenContFract.continuant E : ℕ) : ℝ) *
          ∏ k ∈ Icc a (N + 1), ((GenContFract.continuant (cfBlock x (t k) (t (k - 1))) : ℕ) : ℝ) <
        (Real.sqrt 2) ^ (partialQuotSum x m) :=
    lt_of_le_of_lt (by exact_mod_cast hprod_nat) ((div_lt_one (pow_pos hsq_pos _)).mp hratio)
  have hlog_lt := Real.log_lt_log (mul_pos hE_pos (Finset.prod_pos hblk_pos)) hprod_r
  rw [Real.log_mul hE_pos.ne' (Finset.prod_pos hblk_pos).ne',
    Real.log_prod (fun k hk ↦ (hblk_pos k hk).ne'), ← Real.rpow_natCast,
    Real.log_rpow hsq_pos, ← div_lt_iff₀ log_sqrt_two_pos, add_div, Finset.sum_div] at hlog_lt
  have hsum_r : (E.sum : ℝ) + ∑ k ∈ Icc a (N + 1), ((cfBlock x (t k) (t (k - 1))).sum : ℝ) =
      (partialQuotSum x m : ℝ) := by exact_mod_cast hsum_nat
  have hsum_eq :
      ∑ k ∈ Icc a (N + 1),
        blockF x (t k) (t (k - 1)) (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) *
          Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) =
        ∑ k ∈ Icc a (N + 1),
          (Real.log ((GenContFract.continuant (cfBlock x (t k) (t (k - 1))) : ℕ) : ℝ) /
              Real.log (Real.sqrt 2) - ((cfBlock x (t k) (t (k - 1))).sum : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := mem_Icc.mp hk
    exact blockF_mul x (t k) (t (k - 1))
      (blockScale_pos hlam0 ht₀ hdvd (mem_Icc.mpr ⟨ha1.trans hk'.1, hk'.2⟩)).ne'
  rw [hsum_eq, Finset.sum_sub_distrib]; linarith

/-- Lemma 4.1 (`\label{fklogtkneg}`), short-prefix form: for all sufficiently large `t₀`
(divisible by `lam.den ^ N`) and every `1 ≤ i ≤ N`,
`f'_i * √(t_{i-1} * log t₀) + ∑ k ∈ Icc (i + 1) (N + 1), f_k * √(t_{k-1} * log t₀) < 0`. -/
theorem lemma_fklogtkneg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (nhds 0))
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (N : ℕ) :
    ∃ T₀ : ℕ, ∀ t₀ ≥ T₀, lam.den ^ N ∣ t₀ → ∀ i ∈ Icc 1 N,
      let t := blockTime lam N t₀
      shortBlockF x (t i) (t (i - 1)) (Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ))) *
          Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) +
        ∑ k ∈ Icc (i + 1) (N + 1),
          blockF x (t k) (t (k - 1)) (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) *
            Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) < 0 := by
  obtain ⟨T, hT⟩ := eventually_ratio_lt_one hlim
  refine ⟨max 2 (lam.den ^ N * T), fun t₀ ht₀ hdvd i hi ↦ ?_⟩
  simp only [mem_Icc] at hi
  set t := blockTime lam N t₀
  have hT_le_tN : T ≤ t N := blockTime_N_ge_of_dvd hlam0 (by omega)
  have htN_le_ti : t N ≤ t i := blockTime_N_le hlam0 hlam1 hdvd hi.2
  have hm_gt : t i < blockMaxIdx x (t i) (t (i - 1)) :=
    blockMaxIdx_gt (blockTime_strictAnti hlam0 hlam1 (by omega) hdvd (mem_Icc.mpr ⟨hi.1, by omega⟩))
  set m := blockMaxIdx x (t i) (t (i - 1))
  have hpref_split :
      cfPrefix x (m - 1) = cfBlock x (t (N + 1)) (t i) ++ shortBlock x (t i) (t (i - 1)) := by
    rw [show t (N + 1) = 0 from blockTime_succ_N lam N t₀, cfBlock_zero, shortBlock_def,
      ← cfBlock_zero, ← cfBlock_zero]
    exact (cfBlock_append x (Nat.zero_le (t i)) (Nat.le_sub_one_of_lt hm_gt)).symm
  have hprod_blocks :
      ∏ k ∈ Icc (i + 1) (N + 1), GenContFract.continuant (cfBlock x (t k) (t (k - 1))) ≤
        GenContFract.continuant (cfBlock x (t (N + 1)) (t i)) := by
    simpa using continuant_prod_le_cfBlock (x := x) (t := t) (a := i + 1) (b := N + 1)
      (by omega) (by omega) fun k hk ↦
        blockTime_le_pred hlam0 hlam1 hdvd (Icc_subset_Icc_left (by omega) hk)
  have hsum_blk :
      ∑ k ∈ Icc (i + 1) (N + 1), (cfBlock x (t k) (t (k - 1))).sum =
        (cfBlock x (t (N + 1)) (t i)).sum := by
    simpa using sum_cfBlock_telescope (x := x) (t := t) (a := i + 1) (b := N + 1)
      (by omega) (by omega) fun k hk ↦
        blockTime_le_pred hlam0 hlam1 hdvd (Icc_subset_Icc_left (by omega) hk)
  have hprod_nat :
      GenContFract.continuant (shortBlock x (t i) (t (i - 1))) *
          ∏ k ∈ Icc (i + 1) (N + 1), GenContFract.continuant (cfBlock x (t k) (t (k - 1))) ≤
        GenContFract.continuant (cfPrefix x (m - 1)) := by
    rw [hpref_split]
    exact (Nat.mul_le_mul_left _ hprod_blocks).trans_eq (mul_comm _ _) |>.trans
      (continuant_append_ge_mul _ _)
  have hsum_nat :
      (shortBlock x (t i) (t (i - 1))).sum +
          ∑ k ∈ Icc (i + 1) (N + 1), (cfBlock x (t k) (t (k - 1))).sum =
        partialQuotSum x (m - 1) := by
    rw [hsum_blk, add_comm, ← List.sum_append, ← hpref_split, partialQuotSum_eq_sum_cfPrefix]
  have hneg := fk_weighted_sum_neg_extra hx0 hx1 hirr hlam0 (by omega) hdvd (by omega)
    (fun a ha ↦ one_le_of_mem_shortBlock hx0.le hx1 hirr ha)
    hprod_nat hsum_nat (hT (m - 1) (by omega))
  have hmul_s := shortBlockF_mul x (t i) (t (i - 1))
    (L := Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)))
    (blockScale_pos hlam0 (by omega) hdvd (mem_Icc.mpr ⟨hi.1, by omega⟩)).ne'
  dsimp only at hneg ⊢; rwa [← hmul_s] at hneg

/-- Lemma 4.1 (`\label{fklogtkneg}`), full-prefix form: for all sufficiently large `t₀`
(divisible by `lam.den ^ N`),
`∑ k ∈ Icc 1 (N + 1), f_k * √(t_{k-1} * log t₀) < 0`. -/
theorem lemma_fklogtkneg_full {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (nhds 0))
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (N : ℕ) :
    ∃ T₀ : ℕ, ∀ t₀ ≥ T₀, lam.den ^ N ∣ t₀ →
      let t := blockTime lam N t₀
      ∑ k ∈ Icc 1 (N + 1),
        blockF x (t k) (t (k - 1)) (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) *
          Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) < 0 := by
  obtain ⟨T, hT⟩ := eventually_ratio_lt_one hlim
  refine ⟨max 2 (lam.den ^ N * T), fun t₀ ht₀ hdvd ↦ ?_⟩
  set t := blockTime lam N t₀
  have hT_le_tN : T ≤ t N := blockTime_N_ge_of_dvd hlam0 (by omega)
  have htN_le_t0 : t N ≤ t₀ := blockTime_le_top hlam0 hlam1 hdvd N
  have hprod_nat :
      GenContFract.continuant ([] : List ℕ) *
          ∏ k ∈ Icc 1 (N + 1), GenContFract.continuant (cfBlock x (t k) (t (k - 1))) ≤
        GenContFract.continuant (cfPrefix x t₀) := by
    have h := continuant_prod_le_cfBlock (x := x) (t := t) (a := 1) (b := N + 1)
      le_rfl (by omega) fun k hk ↦ blockTime_le_pred hlam0 hlam1 hdvd hk
    rw [Nat.sub_self, show t 0 = t₀ from blockTime_zero lam N t₀,
      show t (N + 1) = 0 from blockTime_succ_N lam N t₀, cfBlock_zero] at h
    simpa [continuant_nil] using h
  have hsum_nat :
      ([] : List ℕ).sum + ∑ k ∈ Icc 1 (N + 1), (cfBlock x (t k) (t (k - 1))).sum =
        partialQuotSum x t₀ := by
    have h := sum_cfBlock_telescope (x := x) (t := t) (a := 1) (b := N + 1)
      le_rfl (by omega) fun k hk ↦ blockTime_le_pred hlam0 hlam1 hdvd hk
    rw [Nat.sub_self, show t 0 = t₀ from blockTime_zero lam N t₀,
      show t (N + 1) = 0 from blockTime_succ_N lam N t₀, cfBlock_zero,
      ← partialQuotSum_eq_sum_cfPrefix] at h
    simpa using h
  have hneg := fk_weighted_sum_neg_extra hx0 hx1 hirr hlam0 (by omega) hdvd le_rfl
    (fun _ h ↦ absurd h (List.not_mem_nil)) hprod_nat hsum_nat
    (hT t₀ (hT_le_tN.trans htN_le_t0))
  simpa [continuant_nil] using hneg

/-! ### Lemma 4.2 (`\label{uniformlem}`): Reduction to Uniform Block Sums -/

private theorem eventually_nat_rpow_nine_tenths_le_const_mul {C : ℝ} (hC : 0 < C) :
    ∃ T : ℕ, ∀ t₀ ≥ T, (t₀ : ℝ) ^ ((9 : ℝ) / 10) ≤ C * (t₀ : ℝ) := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hC).eventually_ge_atTop 1)
  refine ⟨max 1 T, fun t₀ ht₀ ↦ ?_⟩
  have ht0_pos : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul :
      (t₀ : ℝ) ^ ((9 : ℝ) / 10) ≤ C * (t₀ : ℝ) ^ ((1 : ℝ) / 10) * (t₀ : ℝ) ^ ((9 : ℝ) / 10) := by
    simpa [Function.comp_apply] using mul_le_mul_of_nonneg_right (hT t₀ (by omega))
      (Real.rpow_nonneg ht0_pos.le ((9 : ℝ) / 10))
  have hadd : (t₀ : ℝ) ^ ((1 : ℝ) / 10) * (t₀ : ℝ) ^ ((9 : ℝ) / 10) = (t₀ : ℝ) := by
    rw [← Real.rpow_add ht0_pos]; norm_num
  linarith [show C * (t₀ : ℝ) ^ ((1 : ℝ) / 10) * (t₀ : ℝ) ^ ((9 : ℝ) / 10) = C * (t₀ : ℝ) by
    rw [mul_assoc, hadd]]

/-- Lemma 4.2 (`\label{uniformlem}`): if `x ∈ (0, 1)` is irrational with
`⟨A_t⟩ / (√2)^{S_x(t)} → 0`, `0 < ε`, `0 < λ < 1` rational, and `N : ℕ`, then for all
sufficiently large `t₀` divisible by `lam.den ^ N`, whenever some block `1 ≤ k ≤ N + 1` violates
uniformity `|φ⁽¹⁾(B_k)| ≥ κ₁ (t_{k-1} - t_k) ε^5`, there exists `u ∈ [t_N, t₀]` with
`t₀ ^ (9/10) ≤ φ⁽¹⁾_x(u)`. -/
theorem lemma_uniformlem {x eps : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (nhds 0))
    (heps : 0 < eps) {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (N : ℕ) :
    ∃ T₀ : ℕ, ∀ t₀ ≥ T₀, lam.den ^ N ∣ t₀ →
      let t := blockTime lam N t₀
      (∃ k ∈ Icc 1 (N + 1),
        kappa1 * ((t (k - 1) - t k : ℕ) : ℝ) * eps ^ 5 ≤
          |phi1List (cfBlock x (t k) (t (k - 1)))|) →
      ∃ u ∈ Icc (t N) t₀, (t₀ : ℝ) ^ ((9 : ℝ) / 10) ≤ phi1 x u := by
  obtain ⟨T₁, hT₁⟩ := lemma_greaterzero_of_tendsto hx0 hx1 hirr hlim
  have hlam_r0 : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
  have hlam_r1 : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have hC : 0 < kappa1 * (1 - (lam : ℝ)) * (lam : ℝ) ^ N * eps ^ 5 := by
    have := kappa1_pos; have : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam_r1; positivity
  obtain ⟨T₂, hT₂⟩ := eventually_nat_rpow_nine_tenths_le_const_mul hC
  refine ⟨max 1 (max T₂ (lam.den ^ N * T₁)), fun t₀ ht₀ hdvd ↦ ?_⟩
  intro t ⟨k, hk, hbig⟩
  have hT₁_le_tN : T₁ ≤ t N := blockTime_N_ge_of_dvd hlam0 (by omega)
  have hlower : (t₀ : ℝ) ^ ((9 : ℝ) / 10) ≤ kappa1 * ((t (k - 1) - t k : ℕ) : ℝ) * eps ^ 5 := by
    have hsub_ge := blockTime_sub_ge hlam0 hlam1 hdvd hk
    have hk_eps : 0 ≤ kappa1 * eps ^ 5 := mul_nonneg kappa1_pos.le (pow_nonneg heps.le 5)
    nlinarith [hT₂ t₀ (by omega)]
  have hdiff : phi1 x (t (k - 1)) - phi1 x (t k) = phi1List (cfBlock x (t k) (t (k - 1))) :=
    phi1_sub_eq_phi1List_cfBlock x (blockTime_le_pred hlam0 hlam1 hdvd hk)
  simp only [mem_Icc] at hk
  by_cases hkN : k = N + 1
  · subst hkN
    rw [Nat.add_sub_cancel] at hbig hdiff hlower
    rw [show t (N + 1) = 0 from blockTime_succ_N lam N t₀, phi1_zero, sub_zero] at hdiff
    rw [show t (N + 1) = 0 from blockTime_succ_N lam N t₀] at hbig hlower
    rw [← hdiff, abs_of_pos (hT₁ (t N) hT₁_le_tN)] at hbig
    exact ⟨t N, mem_Icc.mpr ⟨le_rfl, blockTime_le_top hlam0 hlam1 hdvd N⟩, hlower.trans hbig⟩
  · have htk_ge : t N ≤ t k := blockTime_N_le hlam0 hlam1 hdvd (by omega)
    have htk1_ge : t N ≤ t (k - 1) := blockTime_N_le hlam0 hlam1 hdvd (by omega)
    have hphi_k : 0 < phi1 x (t k) := hT₁ (t k) (hT₁_le_tN.trans htk_ge)
    have hphi_k1 : 0 < phi1 x (t (k - 1)) := hT₁ (t (k - 1)) (hT₁_le_tN.trans htk1_ge)
    rcases le_or_gt 0 (phi1List (cfBlock x (t k) (t (k - 1)))) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg, ← hdiff] at hbig
      exact ⟨t (k - 1), mem_Icc.mpr ⟨htk1_ge, blockTime_le_top hlam0 hlam1 hdvd (k - 1)⟩,
        by linarith⟩
    · rw [abs_of_neg hneg, ← hdiff] at hbig
      exact ⟨t k, mem_Icc.mpr ⟨htk_ge, blockTime_le_top hlam0 hlam1 hdvd k⟩, by linarith⟩

/-! ### Exact Unconditional Block Lower Estimate (`block_phi1_exact_lower`) -/

/-- Exact unconditional block lower estimate for any block `cfBlock x u v` whose entries lie in
`{1} ∪ [12, ∞)` and whose maximum entry `M` satisfies `12 ≤ M`:
`(2 / log 2) * (S_{>1}(B) / M) * log (M / 4) - 2 - blockF x u v L * L ≤`
`phi1List (cfBlock x u v)`. -/
theorem cfBlock_phi1_exact_lower (x : ℝ) (u v : ℕ) {L : ℝ} (hL : L ≠ 0)
    (h12 : ∀ d ∈ cfBlock x u v, d = 1 ∨ 12 ≤ d) (hM : 12 ≤ blockMaxDigit x u v) :
    (2 / Real.log 2) * (((gtOneList (cfBlock x u v)).sum : ℝ) / (blockMaxDigit x u v : ℝ)) *
        Real.log ((blockMaxDigit x u v : ℝ) / 4) -
      2 - blockF x u v L * L ≤
      phi1List (cfBlock x u v) := by
  set B := cfBlock x u v; set M := blockMaxDigit x u v
  have hpos : ∀ d ∈ B, 1 ≤ d := fun d hd ↦ by rcases h12 d hd with rfl | _ <;> omega
  have hR : ∀ r ∈ (gtOneList B).map fun d : ℕ ↦ (d : ℝ) / 4, (3 : ℝ) ≤ r ∧ r ≤ (M : ℝ) / 4 := by
    intro r hr; rw [List.mem_map] at hr; obtain ⟨d, hd_mem, rfl⟩ := hr
    obtain ⟨hdB, hd1⟩ := mem_gtOneList.mp hd_mem
    have hd12 : (12 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (by rcases h12 d hdB with rfl | hge <;> [omega; exact hge] : 12 ≤ d)
    have hdM_r : (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_blockMaxDigit_of_mem_cfBlock hdB
    exact ⟨by linarith, by linarith⟩
  have hM_r : (12 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hprod_ge := prod_ge_rpow_sum_div (α := 3) (β := (M : ℝ) / 4) le_rfl (by linarith) hR
  have hsum_gtOne :
      ((gtOneList B).map fun d : ℕ ↦ (d : ℝ) / 4).sum = ((gtOneList B).sum : ℝ) / 4 := by
    induction gtOneList B with
    | nil => simp
    | cons a rest ih => simp [ih]; ring
  rw [hsum_gtOne, show ((gtOneList B).sum : ℝ) / 4 / ((M : ℝ) / 4) =
    ((gtOneList B).sum : ℝ) / (M : ℝ) by field_simp [(by linarith : (M : ℝ) ≠ 0)]] at hprod_ge
  have hlow : (1 / 2 : ℝ) * Real.goldenRatio ^ B.length *
      ((M : ℝ) / 4) ^ (((gtOneList B).sum : ℝ) / (M : ℝ)) ≤ ((GenContFract.continuant B : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hprod_ge (by positivity)).trans (continuant_ge_prod_gtOne hpos)
  have hlow_pos : 0 < (1 / 2 : ℝ) * Real.goldenRatio ^ B.length *
      ((M : ℝ) / 4) ^ (((gtOneList B).sum : ℝ) / (M : ℝ)) := by
    have := pow_pos Real.goldenRatio_pos B.length; have : 0 < (M : ℝ) / 4 := by linarith
    positivity
  have hlog_le := Real.log_le_log hlow_pos hlow
  have hlhs_log :
      Real.log ((1 / 2 : ℝ) * Real.goldenRatio ^ B.length *
          ((M : ℝ) / 4) ^ (((gtOneList B).sum : ℝ) / (M : ℝ))) =
        (-2 + kappa1 * (B.length : ℝ)) * Real.log (Real.sqrt 2) +
          (((gtOneList B).sum : ℝ) / (M : ℝ)) * Real.log ((M : ℝ) / 4) := by
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_mul (by norm_num) (pow_ne_zero _ Real.goldenRatio_pos.ne'),
      Real.log_pow, Real.log_rpow (by linarith), show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      Real.log_inv, log_goldenRatio_eq, Real.log_sqrt (by norm_num)]; ring
  have hrhs_log : Real.log ((GenContFract.continuant B : ℕ) : ℝ) =
      ((B.sum : ℝ) + blockF x u v L * L) * Real.log (Real.sqrt 2) := by
    rw [blockF_mul x u v hL, add_sub_cancel, div_mul_cancel₀ _ log_sqrt_two_pos.ne']
  rw [hlhs_log, hrhs_log] at hlog_le
  have hdiv := div_le_div_of_nonneg_right hlog_le log_sqrt_two_pos.le
  rw [mul_div_cancel_right₀ _ log_sqrt_two_pos.ne', add_div,
    mul_div_cancel_right₀ _ log_sqrt_two_pos.ne', Real.log_sqrt (by norm_num)] at hdiv
  have hring : (((gtOneList B).sum : ℝ) / (M : ℝ)) * Real.log ((M : ℝ) / 4) / (Real.log 2 / 2) =
      (2 / Real.log 2) * (((gtOneList B).sum : ℝ) / (M : ℝ)) * Real.log ((M : ℝ) / 4) := by ring
  rw [phi1List_def]; linarith

/-- Unconditional block lower estimate specialized to the `k`-th geometric block `B_k` with
normalization scale `L_k = √(t_{k-1} * log t₀)`. -/
theorem block_phi1_exact_lower (x : ℝ) {lam : ℚ} (hlam0 : 0 < lam) {N t₀ k : ℕ}
    (ht₀ : 1 < t₀) (hdvd : lam.den ^ N ∣ t₀) (hk : k ∈ Icc 1 (N + 1))
    (h12 : ∀ d ∈ cfBlock x (blockTime lam N t₀ k) (blockTime lam N t₀ (k - 1)),
      d = 1 ∨ 12 ≤ d)
    (hM : 12 ≤ blockMaxDigit x (blockTime lam N t₀ k) (blockTime lam N t₀ (k - 1))) :
    let t := blockTime lam N t₀
    let B := cfBlock x (t k) (t (k - 1))
    let M := blockMaxDigit x (t k) (t (k - 1))
    let L := Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))
    (2 / Real.log 2) * (((gtOneList B).sum : ℝ) / (M : ℝ)) * Real.log ((M : ℝ) / 4) -
      2 - blockF x (t k) (t (k - 1)) L * L ≤ phi1List B :=
  cfBlock_phi1_exact_lower x (blockTime lam N t₀ k) (blockTime lam N t₀ (k - 1))
    (blockScale_pos hlam0 ht₀ hdvd hk).ne' h12 hM

/-! ### Guarded Lemmas 4.3 & 4.4 and Complementary Case B Dichotomy -/

private theorem four_thirds_lt_kappa1 : (4 / 3 : ℝ) < kappa1 := by
  rw [kappa1_def, lt_div_iff₀ (Real.log_pos (by norm_num))]
  have hsqrt5 : (11 / 5 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hphi_gt : (8 / 5 : ℝ) < Real.goldenRatio := by rw [Real.goldenRatio]; linarith
  have hpow3 : (4 : ℝ) < Real.goldenRatio ^ 3 := by
    have h1 := pow_lt_pow_left₀ hphi_gt (by norm_num) (by norm_num : 3 ≠ 0)
    norm_num at h1 ⊢; linarith
  have hlog := Real.log_lt_log (by norm_num) hpow3
  rw [Real.log_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog
  push_cast at hlog; linarith

private theorem gtOneList_sum_ge_of_uniform {x eps : ℝ} {u v : ℕ}
    (h12 : ∀ d ∈ cfBlock x u v, d = 1 ∨ 12 ≤ d)
    (hunif : |phi1List (cfBlock x u v)| < kappa1 * ((cfBlock x u v).length : ℝ) * eps ^ 5) :
    ((kappa1 - 1) - kappa1 * eps ^ 5) * ((cfBlock x u v).length : ℝ) ≤
      ((gtOneList (cfBlock x u v)).sum : ℝ) := by
  set B := cfBlock x u v
  have hpos : ∀ a ∈ B, 1 ≤ a := fun a ha ↦ by rcases h12 a ha with rfl | _ <;> omega
  have hsum_id : (B.sum : ℝ) + (countGtOne B : ℝ) = ((gtOneList B).sum : ℝ) + (B.length : ℝ) := by
    exact_mod_cast sum_add_countGtOne hpos
  have hphi_ge : -(kappa1 * (B.length : ℝ) * eps ^ 5) ≤ phi1List B := by
    linarith [neg_abs_le (phi1List B)]
  have hw_nonneg : (0 : ℝ) ≤ (countGtOne B : ℝ) := Nat.cast_nonneg _
  rw [phi1List_def] at hphi_ge; linarith

private theorem blockMaxDigit_ge_twelve_of_uniform {x eps : ℝ} {u v : ℕ}
    (huv : u < v) (h12 : ∀ d ∈ cfBlock x u v, d = 1 ∨ 12 ≤ d)
    (hsmall : kappa1 * eps ^ 5 < kappa1 - 1)
    (hunif : |phi1List (cfBlock x u v)| < kappa1 * ((cfBlock x u v).length : ℝ) * eps ^ 5) :
    12 ≤ blockMaxDigit x u v := by
  by_contra hlt; push Not at hlt
  set B := cfBlock x u v
  have hall1 : ∀ a ∈ B, a = 1 := fun a ha ↦ by
    have := le_blockMaxDigit_of_mem_cfBlock ha; rcases h12 a ha with rfl | _ <;> [rfl; omega]
  have hphi : phi1List B = (1 - kappa1) * (B.length : ℝ) := by
    conv_lhs => rw [List.eq_replicate_iff.mpr ⟨rfl, hall1⟩]; exact phi1List_replicate_one B.length
  have hlen_pos : (0 : ℝ) < (B.length : ℝ) := by
    rw [cfBlock_length]; exact_mod_cast Nat.sub_pos_of_lt huv
  have habs : |phi1List B| = (kappa1 - 1) * (B.length : ℝ) := by
    rw [hphi, abs_of_nonpos (by nlinarith [kappa1_sub_one_pos])]; ring
  rw [habs] at hunif; nlinarith [mul_lt_mul_of_pos_right hsmall hlen_pos]

private theorem blockMaxDigit_lt_of_uniform {x eps : ℝ} {u v : ℕ} (huv : u < v)
    (hunif : |phi1List (cfBlock x u v)| < kappa1 * ((cfBlock x u v).length : ℝ) * eps ^ 5) :
    (blockMaxDigit x u v : ℝ) < kappa1 * (1 + eps ^ 5) * ((cfBlock x u v).length : ℝ) := by
  have hM_r : (blockMaxDigit x u v : ℝ) ≤ ((cfBlock x u v).sum : ℝ) := by
    exact_mod_cast List.le_sum_of_mem (blockMaxDigit_mem_cfBlock huv)
  have hphi_lt := lt_of_le_of_lt (le_abs_self _) hunif
  rw [phi1List_def] at hphi_lt; linarith

private theorem sqrt_blockTime_log_ge {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {N t₀ k : ℕ} (ht₀ : 3 ≤ t₀) (hdvd : lam.den ^ N ∣ t₀) (hk : k ≤ N + 1) :
    (lam : ℝ) ^ ((N : ℝ) / 2) * (t₀ : ℝ) ^ ((1 : ℝ) / 2) ≤
      Real.sqrt ((blockTime lam N t₀ (k - 1) : ℝ) * Real.log (t₀ : ℝ)) := by
  have ht0_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast (by omega : 0 < t₀)
  have hlam_r0 : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
  have hlam_r1 : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have htk1_ge : (lam : ℝ) ^ N * (t₀ : ℝ) ≤ (blockTime lam N t₀ (k - 1) : ℝ) := by
    rw [blockTime_cast_real hlam0 hdvd (by omega)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hlam_r0.le hlam_r1.le (by omega))
      ht0_pos.le
  have h1 := htk1_ge.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_log_of_three_le ht₀))
  have hpow_lam : Real.sqrt ((lam : ℝ) ^ N) = (lam : ℝ) ^ ((N : ℝ) / 2) := by
    rw [← Real.rpow_natCast (lam : ℝ) N, Real.sqrt_eq_rpow, ← Real.rpow_mul hlam_r0.le]; ring_nf
  have hsq1 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_mul (pow_nonneg hlam_r0.le N), hpow_lam, Real.sqrt_eq_rpow] at hsq1

private theorem eps_pow_five_bounds {delta eps : ℝ} (hd0 : 0 < delta) (hd1 : delta < 1)
    (heps0 : 0 < eps) (heps : 15 * eps ^ 5 < delta) :
    6 * eps ^ 5 < delta ∧ 3 * kappa1 * eps ^ 5 ≤ (kappa1 - 1) * delta ∧
      kappa1 * eps ^ 5 < kappa1 - 1 ∧ eps ^ 5 < 1 := by
  have h43 := four_thirds_lt_kappa1; have h32 := kappa1_lt_three_halves
  have he5 : 0 < eps ^ 5 := pow_pos heps0 5
  refine ⟨by linarith, ?_, ?_, by linarith [hd1]⟩
  · have : delta / 3 ≤ (kappa1 - 1) * delta := by nlinarith
    nlinarith
  · have hkd : (kappa1 - 1) * delta < 3 * (kappa1 - 1) := by nlinarith [kappa1_sub_one_pos]
    nlinarith

/-- Guarded Lemma 4.3 (`\label{philowest}`): for `x : ℝ` whose partial quotients (`n ≥ 1`) lie in
`{1} ∪ [12, ∞)`, `0 < δ < 1`, `0 < ε` with `15 * ε^5 < δ`, rational `0 < λ < 1`, and `N : ℕ`,
there exists `T₀` (independent of `k`) such that whenever `t₀ ≥ T₀`, `lam.den ^ N ∣ t₀`, and
block `k ∈ Icc 1 (N + 1)` satisfies uniformity `|φ⁽¹⁾(B_k)| < κ₁ |B_k| ε^5` and the lower
coefficient guard `t₀ ^ (-ε^5) ≤ c_k`, we have
`((κ₁ - 1) * (t_{k-1} - t_k) * √(log t₀) * (1 - δ)) / (c_k * √(t_{k-1}) * log 2) -`
`f_k * √(t_{k-1} * log t₀) ≤ φ⁽¹⁾(B_k)`. -/
theorem lemma_philowest_guarded {x delta eps : ℝ}
    (h12 : ∀ n, 1 ≤ n → GenContFract.cfDigit x n = 1 ∨ 12 ≤ GenContFract.cfDigit x n)
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1) (heps0 : 0 < eps) (heps : 15 * eps ^ 5 < delta)
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (N : ℕ) :
    ∃ T₀ : ℕ, ∀ t₀ ≥ T₀, lam.den ^ N ∣ t₀ → ∀ k ∈ Icc 1 (N + 1),
      let t := blockTime lam N t₀
      let B := cfBlock x (t k) (t (k - 1))
      let c := blockCoeff x lam N t₀ k
      let f := blockF x (t k) (t (k - 1)) (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)))
      |phi1List B| < kappa1 * (B.length : ℝ) * eps ^ 5 →
      (t₀ : ℝ) ^ (-eps ^ 5) ≤ c →
      ((kappa1 - 1) * ((t (k - 1) - t k : ℕ) : ℝ) * Real.sqrt (Real.log (t₀ : ℝ)) * (1 - delta)) /
          (c * Real.sqrt (t (k - 1) : ℝ) * Real.log 2) -
          f * Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) ≤
        phi1List B := by
  obtain ⟨_, _, hkeps1, _⟩ := eps_pow_five_bounds hdelta0 hdelta1 heps0 heps
  have hlam_r : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
    ((((tendsto_rpow_atTop (by linarith : 0 < delta / 6 - eps ^ 5)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop
      (Real.rpow_pos_of_pos hlam_r ((N : ℝ) / 2))).eventually_ge_atTop 4)
  have hC_pos : 0 < (delta / 3) * ((kappa1 - 1) * (1 - delta / 3) ^ 2 /
      (kappa1 * (1 + eps ^ 5) * Real.log 2)) := by
    have := kappa1_sub_one_pos; have := kappa1_pos; have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have : 0 < 1 - delta / 3 := by linarith
    positivity
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp
    (((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      hC_pos).eventually_ge_atTop 2)
  refine ⟨max 3 (max T₁ T₂), fun t₀ ht₀ hdvd k hk hunif hc_guard ↦ ?_⟩
  simp only [mem_Icc] at hk
  set t := blockTime lam N t₀; set B := cfBlock x (t k) (t (k - 1))
  set c := blockCoeff x lam N t₀ k
  set f := blockF x (t k) (t (k - 1)) (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)))
  have ht0_ge3 : 3 ≤ t₀ := by omega
  have ht0_pos_r : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogt0_ge1 : 1 ≤ Real.log (t₀ : ℝ) := one_le_log_of_three_le ht0_ge3
  have hB12 : ∀ d ∈ B, d = 1 ∨ 12 ≤ d := fun d hd ↦ by
    rw [show B = cfBlock x (t k) (t (k - 1)) by rfl, cfBlock_def, List.mem_map] at hd
    obtain ⟨j, _, rfl⟩ := hd; exact h12 (t k + j + 1) (by omega)
  have ht_lt : t k < t (k - 1) := blockTime_strictAnti hlam0 hlam1 (by omega) hdvd (mem_Icc.mpr hk)
  have hM12 : 12 ≤ blockMaxDigit x (t k) (t (k - 1)) :=
    blockMaxDigit_ge_twelve_of_uniform ht_lt hB12 hkeps1 hunif
  have hexact := block_phi1_exact_lower x hlam0 (by omega) hdvd (mem_Icc.mpr hk) hB12 hM12
  dsimp only at hexact
  have hgt_sum : (kappa1 - 1) * (1 - delta / 3) * (B.length : ℝ) ≤ ((gtOneList B).sum : ℝ) := by
    have := four_thirds_lt_kappa1; have := kappa1_lt_three_halves
    exact (mul_le_mul_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)).trans
      (gtOneList_sum_ge_of_uniform hB12 hunif)
  have hM_eq : (blockMaxDigit x (t k) (t (k - 1)) : ℝ) =
      c * Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) :=
    (blockCoeff_mul_sqrt x hlam0 (by omega) hdvd (mem_Icc.mpr hk)).symm
  have hM4_ge : (t₀ : ℝ) ^ ((1 - delta / 3) / 2) ≤ (blockMaxDigit x (t k) (t (k - 1)) : ℝ) / 4 := by
    rw [hM_eq]
    have hrpow_id : (t₀ : ℝ) ^ ((1 - delta / 3) / 2) * 4 ≤
        (t₀ : ℝ) ^ (-eps ^ 5) * ((lam : ℝ) ^ ((N : ℝ) / 2) * (t₀ : ℝ) ^ ((1 : ℝ) / 2)) := by
      calc (t₀ : ℝ) ^ ((1 - delta / 3) / 2) * 4
          ≤ (t₀ : ℝ) ^ ((1 - delta / 3) / 2) *
              ((lam : ℝ) ^ ((N : ℝ) / 2) * (t₀ : ℝ) ^ (delta / 6 - eps ^ 5)) :=
            mul_le_mul_of_nonneg_left (hT₁ t₀ (by omega)) (Real.rpow_nonneg ht0_pos_r.le _)
        _ = (t₀ : ℝ) ^ (-eps ^ 5) * ((lam : ℝ) ^ ((N : ℝ) / 2) * (t₀ : ℝ) ^ ((1 : ℝ) / 2)) := by
            rw [mul_left_comm, ← Real.rpow_add ht0_pos_r]
            rw [show (1 - delta / 3) / 2 + (delta / 6 - eps ^ 5) = (-eps ^ 5) + (1 : ℝ) / 2 by ring,
              Real.rpow_add ht0_pos_r]; ring
    have hmul := mul_le_mul hc_guard (sqrt_blockTime_log_ge hlam0 hlam1 ht0_ge3 hdvd hk.2)
      (by positivity) ((Real.rpow_nonneg ht0_pos_r.le _).trans hc_guard)
    linarith
  have hlogM4 : (1 - delta / 3) * Real.log (t₀ : ℝ) ≤
      2 * Real.log ((blockMaxDigit x (t k) (t (k - 1)) : ℝ) / 4) := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos ht0_pos_r _) hM4_ge
    rw [Real.log_rpow ht0_pos_r] at hlog; linarith
  set M := blockMaxDigit x (t k) (t (k - 1))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A : ℝ := ((kappa1 - 1) * (B.length : ℝ) * Real.log (t₀ : ℝ) * (1 - delta / 3) ^ 2) /
    ((M : ℝ) * Real.log 2)
  have hmain_ge_A :
      A ≤ (2 / Real.log 2) * (((gtOneList B).sum : ℝ) / (M : ℝ)) * Real.log ((M : ℝ) / 4) := by
    have := kappa1_sub_one_pos; have : 0 ≤ 1 - delta / 3 := by linarith
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul (div_le_div_of_nonneg_right hgt_sum hM_pos.le) hlogM4
        (by positivity) (by positivity)) hlog2_pos.le
    have h1 : ((kappa1 - 1) * (1 - delta / 3) * (B.length : ℝ) / (M : ℝ)) *
        ((1 - delta / 3) * Real.log (t₀ : ℝ)) / Real.log 2 = A := by dsimp [A]; ring
    have h2 : ((gtOneList B).sum : ℝ) / (M : ℝ) * (2 * Real.log ((M : ℝ) / 4)) / Real.log 2 =
        (2 / Real.log 2) * (((gtOneList B).sum : ℝ) / (M : ℝ)) * Real.log ((M : ℝ) / 4) := by ring
    rwa [h1, h2] at hdiv
  have hA_low : ((kappa1 - 1) * (1 - delta / 3) ^ 2 / (kappa1 * (1 + eps ^ 5) * Real.log 2)) *
      Real.log (t₀ : ℝ) ≤ A := by
    have := kappa1_pos; have := kappa1_sub_one_pos; have he5 : 0 < 1 + eps ^ 5 := by positivity
    have hM_ub := blockMaxDigit_lt_of_uniform ht_lt hunif
    have hratio : (1 : ℝ) / (kappa1 * (1 + eps ^ 5)) ≤ (B.length : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hM_pos, one_mul]; linarith
    have hmul := mul_le_mul_of_nonneg_right hratio
      (by positivity : 0 ≤ (kappa1 - 1) * (1 - delta / 3) ^ 2 * Real.log (t₀ : ℝ) / Real.log 2)
    have hlhs : (1 : ℝ) / (kappa1 * (1 + eps ^ 5)) *
          ((kappa1 - 1) * (1 - delta / 3) ^ 2 * Real.log (t₀ : ℝ) / Real.log 2) =
        ((kappa1 - 1) * (1 - delta / 3) ^ 2 / (kappa1 * (1 + eps ^ 5) * Real.log 2)) *
          Real.log (t₀ : ℝ) := by field_simp [hlog2_pos.ne']
    have hrhs : (B.length : ℝ) / (M : ℝ) *
        ((kappa1 - 1) * (1 - delta / 3) ^ 2 * Real.log (t₀ : ℝ) / Real.log 2) = A := by
      dsimp [A]; ring
    rwa [hlhs, hrhs] at hmul
  have h2_le : 2 ≤ (delta / 3) * A := by
    have hT2 : 2 ≤ (delta / 3) * (((kappa1 - 1) * (1 - delta / 3) ^ 2 /
        (kappa1 * (1 + eps ^ 5) * Real.log 2)) * Real.log (t₀ : ℝ)) := by
      simpa only [Function.comp_apply, mul_assoc] using hT₂ t₀ (by omega)
    exact hT2.trans (mul_le_mul_of_nonneg_left hA_low (by positivity))
  have hc_pos : 0 < c := lt_of_lt_of_le (Real.rpow_pos_of_pos ht0_pos_r _) hc_guard
  have htk1_pos : (0 : ℝ) < Real.sqrt (t (k - 1) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (blockTime_pos hlam0 (by omega) hdvd (by omega)))
  have hlogt0_sq_pos : 0 < Real.sqrt (Real.log (t₀ : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hA_rewrite :
      (1 - delta / 3) ^ 3 *
          (((kappa1 - 1) * ((t (k - 1) - t k : ℕ) : ℝ) * Real.sqrt (Real.log (t₀ : ℝ))) /
            (c * Real.sqrt (t (k - 1) : ℝ) * Real.log 2)) = (1 - delta / 3) * A := by
    have hnum_eq : ((kappa1 - 1) * ((t (k - 1) - t k : ℕ) : ℝ) * Real.sqrt (Real.log (t₀ : ℝ))) /
            (c * Real.sqrt (t (k - 1) : ℝ) * Real.log 2) =
          ((kappa1 - 1) * (B.length : ℝ) * Real.log (t₀ : ℝ)) / ((M : ℝ) * Real.log 2) := by
      rw [show B.length = t (k - 1) - t k from cfBlock_length x _ _, hM_eq,
        ← (Real.sqrt_mul (Nat.cast_nonneg _) _).symm]
      field_simp [hc_pos.ne', htk1_pos.ne', hlogt0_sq_pos.ne', hlog2_pos.ne']
      rw [Real.sq_sqrt (by linarith)]
    rw [hnum_eq]; dsimp [A]; ring
  have hcube : 1 - delta ≤ (1 - delta / 3) ^ 3 := by
    nlinarith [sq_nonneg delta, show (1 - delta / 3) ^ 3 - (1 - delta) =
      delta ^ 2 * (1 / 3 - delta / 27) by ring]
  have hfinal_ge :
      ((kappa1 - 1) * ((t (k - 1) - t k : ℕ) : ℝ) * Real.sqrt (Real.log (t₀ : ℝ)) * (1 - delta)) /
          (c * Real.sqrt (t (k - 1) : ℝ) * Real.log 2) ≤ (1 - delta / 3) * A := by
    have hterm_nonneg : 0 ≤ ((kappa1 - 1) * ((t (k - 1) - t k : ℕ) : ℝ) *
        Real.sqrt (Real.log (t₀ : ℝ))) / (c * Real.sqrt (t (k - 1) : ℝ) * Real.log 2) := by
      have := kappa1_sub_one_pos; positivity
    calc _ = (1 - delta) * (((kappa1 - 1) * ((t (k - 1) - t k : ℕ) : ℝ) *
          Real.sqrt (Real.log (t₀ : ℝ))) / (c * Real.sqrt (t (k - 1) : ℝ) * Real.log 2)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcube hterm_nonneg).trans_eq hA_rewrite
  linarith

/-- Guarded Lemma 4.4 (`\label{mainlowest}`): under uniformity for all `k ∈ Icc 1 (N + 1)` and the
lower coefficient guard `∀ k ∈ Icc 1 N, (t₀ : ℝ) ^ (-ε ^ 5) ≤ c_k`, for all sufficiently large
`t₀` divisible by `lam.den ^ N` and all `i ∈ Icc 1 N`,
`(((κ₁ - 1) * (1 - λ) / log 2) * ∑_{k=i+1}^N (√λ)^{k-i} / c_k + c_i) *`
`√(t_{i-1} log t₀) * (1 - δ) ≤ φ⁽¹⁾_x(m_i)`. -/
theorem lemma_mainlowest_guarded {x delta eps : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (nhds 0))
    (h12 : ∀ n, 1 ≤ n → GenContFract.cfDigit x n = 1 ∨ 12 ≤ GenContFract.cfDigit x n)
    (hdelta0 : 0 < delta) (hdelta1 : delta < 1) (heps0 : 0 < eps) (heps : 15 * eps ^ 5 < delta)
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (N : ℕ) :
    ∃ T₀ : ℕ, ∀ t₀ ≥ T₀, lam.den ^ N ∣ t₀ →
      let t := blockTime lam N t₀
      (∀ k ∈ Icc 1 (N + 1),
        |phi1List (cfBlock x (t k) (t (k - 1)))| <
          kappa1 * ((cfBlock x (t k) (t (k - 1))).length : ℝ) * eps ^ 5) →
      (∀ k ∈ Icc 1 N, (t₀ : ℝ) ^ (-eps ^ 5) ≤ blockCoeff x lam N t₀ k) →
      ∀ i ∈ Icc 1 N,
        (((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
            (∑ k ∈ Icc (i + 1) N, (Real.sqrt (lam : ℝ)) ^ (k - i) / blockCoeff x lam N t₀ k) +
            blockCoeff x lam N t₀ i) *
          Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) * (1 - delta) ≤
          phi1 x (blockMaxIdx x (t i) (t (i - 1))) := by
  obtain ⟨T_neg, hT_neg⟩ := lemma_fklogtkneg hx0 hx1 hirr hlim hlam0 hlam1 N
  obtain ⟨T_low, hT_low⟩ := lemma_philowest_guarded h12 hdelta0 hdelta1 heps0 heps hlam0 hlam1 N
  obtain ⟨_, _, _, heps1⟩ := eps_pow_five_bounds hdelta0 hdelta1 heps0 heps
  have hlam_r0 : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
  have hlam_r1 : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  obtain ⟨T_M, hT_M⟩ := Filter.eventually_atTop.mp
    ((((tendsto_rpow_atTop (by linarith : 0 < 1 / 2 - eps ^ 5)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity : 0 < delta * (lam : ℝ) ^ ((N : ℝ) / 2))).eventually_ge_atTop (4 + kappa1))
  refine ⟨max 3 (max T_neg (max T_low T_M)), fun t₀ ht₀ hdvd hunif hc_guard i hi ↦ ?_⟩
  set t := blockTime lam N t₀
  have hi' := mem_Icc.mp hi
  have ht0_pos_r : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit := phi1_blockMaxIdx_eq x hlam0 hlam1 (by omega) hdvd hi
  dsimp only at hsplit
  have hsum_split :
      ∑ k ∈ Icc (i + 1) (N + 1), phi1List (cfBlock x (t k) (t (k - 1))) =
        (∑ k ∈ Icc (i + 1) N, phi1List (cfBlock x (t k) (t (k - 1)))) +
          phi1List (cfBlock x (t (N + 1)) (t N)) := by
    rw [Icc_succ_right (by omega : i + 1 ≤ N + 1), sum_insert (by simp only [mem_Icc]; omega),
      Nat.add_sub_cancel, add_comm]
  have hL_N1 : Real.sqrt ((t N : ℝ) * Real.log (t₀ : ℝ)) ≠ 0 := by
    simpa [Nat.add_sub_cancel] using
      (blockScale_pos hlam0 (by omega) hdvd (mem_Icc.mpr ⟨by omega, le_rfl⟩)).ne'
  have hN1_ge := phi1List_ge_neg_two_sub_blockF (x := x) (u := t (N + 1)) (v := t N)
    (fun a ha ↦ one_le_of_mem_cfBlock hx0.le hx1 hirr ha) hL_N1
  have hshort_ge := phi1List_shortBlock_ge_neg_two_sub_shortBlockF
    (x := x) (u := t i) (v := t (i - 1))
    (fun a ha ↦ one_le_of_mem_shortBlock hx0.le hx1 hirr ha)
    (blockScale_pos hlam0 (by omega) hdvd (mem_Icc.mpr ⟨hi'.1, by omega⟩)).ne'
  have hk_ge :
      ∀ k ∈ Icc (i + 1) N,
        ((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
            ((Real.sqrt (lam : ℝ)) ^ (k - i) / blockCoeff x lam N t₀ k) *
            Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) * (1 - delta) -
          blockF x (t k) (t (k - 1)) (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) *
            Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) ≤
        phi1List (cfBlock x (t k) (t (k - 1))) := by
    intro k hk
    have hk' := mem_Icc.mp hk
    have hk1 : k ∈ Icc 1 (N + 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hkN : k ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, hk'.2⟩
    have hlow := hT_low t₀ (by omega) hdvd k hk1 (hunif k hk1) (hc_guard k hkN)
    have hnum_eq :
        ((t (k - 1) - t k : ℕ) : ℝ) * Real.sqrt (Real.log (t₀ : ℝ)) /
            Real.sqrt (t (k - 1) : ℝ) =
          (1 - (lam : ℝ)) * (Real.sqrt (lam : ℝ)) ^ (k - i) *
            Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) := by
      rw [blockTime_sub_cast_real hlam0 hlam1 hdvd hkN, blockTime_cast_real hlam0 hdvd (by omega),
        blockTime_cast_real hlam0 hdvd (by omega), Real.sqrt_mul (pow_nonneg hlam_r0.le _),
        sqrt_pow_nat hlam_r0.le, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (pow_nonneg hlam_r0.le _), sqrt_pow_nat hlam_r0.le,
        show (lam : ℝ) ^ (k - 1) = (Real.sqrt (lam : ℝ)) ^ (k - 1) * (Real.sqrt (lam : ℝ)) ^ (k - 1)
          from by rw [← mul_pow, Real.mul_self_sqrt hlam_r0.le]]
      field_simp [(Real.sqrt_pos.mpr ht0_pos_r).ne', (pow_pos (Real.sqrt_pos.mpr hlam_r0) _).ne']
      rw [show (Real.sqrt (lam : ℝ)) ^ (k - 1) = (Real.sqrt (lam : ℝ)) ^ (k - i) *
            (Real.sqrt (lam : ℝ)) ^ (i - 1) from by
          rw [← pow_add, show (k - i) + (i - 1) = k - 1 by omega],
        Real.sq_sqrt ht0_pos_r.le]; ring
    have heq_main :
        ((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
            ((Real.sqrt (lam : ℝ)) ^ (k - i) / blockCoeff x lam N t₀ k) *
            Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) * (1 - delta) =
          ((kappa1 - 1) * ((t (k - 1) - t k : ℕ) : ℝ) * Real.sqrt (Real.log (t₀ : ℝ)) *
              (1 - delta)) /
            (blockCoeff x lam N t₀ k * Real.sqrt (t (k - 1) : ℝ) * Real.log 2) := by
      have hsub_eq : (1 - (lam : ℝ)) * (Real.sqrt (lam : ℝ)) ^ (k - i) *
            Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) =
          ((t (k - 1) - t k : ℕ) : ℝ) * Real.sqrt (Real.log (t₀ : ℝ)) /
            Real.sqrt (t (k - 1) : ℝ) := hnum_eq.symm
      calc _ = (kappa1 - 1) * ((1 - (lam : ℝ)) * (Real.sqrt (lam : ℝ)) ^ (k - i) *
              Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ))) * (1 - delta) /
              (blockCoeff x lam N t₀ k * Real.log 2) := by ring
        _ = _ := by rw [hsub_eq]; ring
    linarith
  have hsum_ge := Finset.sum_le_sum hk_ge
  rw [Finset.sum_sub_distrib] at hsum_ge
  have hfk_neg := hT_neg t₀ (by omega) hdvd i hi
  have hfk_sum_split :
      ∑ k ∈ Icc (i + 1) (N + 1),
        blockF x (t k) (t (k - 1)) (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) *
          Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) =
        (∑ k ∈ Icc (i + 1) N,
          blockF x (t k) (t (k - 1)) (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) *
            Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) +
          blockF x (t (N + 1)) (t N) (Real.sqrt ((t N : ℝ) * Real.log (t₀ : ℝ))) *
            Real.sqrt ((t N : ℝ) * Real.log (t₀ : ℝ)) := by
    rw [Icc_succ_right (by omega : i + 1 ≤ N + 1), sum_insert (by simp only [mem_Icc]; omega),
      Nat.add_sub_cancel, add_comm]
  have hM_i : (blockMaxDigit x (t i) (t (i - 1)) : ℝ) =
      blockCoeff x lam N t₀ i * Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) :=
    (blockCoeff_mul_sqrt x hlam0 (by omega) hdvd (mem_Icc.mpr ⟨hi'.1, by omega⟩)).symm
  have h4k_le : 4 + kappa1 ≤
      delta * (blockCoeff x lam N t₀ i * Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ))) := by
    have hsqrt_ti1 :=
      sqrt_blockTime_log_ge hlam0 hlam1 (by omega : 3 ≤ t₀) hdvd (by omega : i ≤ N + 1)
    have hmul := mul_le_mul (hc_guard i hi) hsqrt_ti1 (by positivity)
      ((Real.rpow_nonneg ht0_pos_r.le _).trans (hc_guard i hi))
    have hpow_id : (lam : ℝ) ^ ((N : ℝ) / 2) * (t₀ : ℝ) ^ (1 / 2 - eps ^ 5) =
        (t₀ : ℝ) ^ (-eps ^ 5) * ((lam : ℝ) ^ ((N : ℝ) / 2) * (t₀ : ℝ) ^ ((1 : ℝ) / 2)) := by
      rw [show (1 : ℝ) / 2 - eps ^ 5 = (-eps ^ 5) + (1 : ℝ) / 2 by ring,
        Real.rpow_add ht0_pos_r]; ring
    have hprod_ge : (lam : ℝ) ^ ((N : ℝ) / 2) * (t₀ : ℝ) ^ (1 / 2 - eps ^ 5) ≤
        blockCoeff x lam N t₀ i * Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) :=
      hpow_id ▸ hmul
    have hTM : 4 + kappa1 ≤ delta * (lam : ℝ) ^ ((N : ℝ) / 2) * (t₀ : ℝ) ^ (1 / 2 - eps ^ 5) := by
      simpa only [Function.comp_apply] using hT_M t₀ (by omega)
    nlinarith [mul_le_mul_of_nonneg_left hprod_ge hdelta0.le]
  have hsum_factor :
      ∑ k ∈ Icc (i + 1) N,
        ((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
          ((Real.sqrt (lam : ℝ)) ^ (k - i) / blockCoeff x lam N t₀ k) *
          Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) * (1 - delta) =
        ((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
          (∑ k ∈ Icc (i + 1) N, (Real.sqrt (lam : ℝ)) ^ (k - i) / blockCoeff x lam N t₀ k) *
          Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) * (1 - delta) := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hrhs_expand :
      (((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
          (∑ k ∈ Icc (i + 1) N, (Real.sqrt (lam : ℝ)) ^ (k - i) / blockCoeff x lam N t₀ k) +
          blockCoeff x lam N t₀ i) *
        Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) * (1 - delta) =
      ((kappa1 - 1) * (1 - (lam : ℝ)) / Real.log 2) *
          (∑ k ∈ Icc (i + 1) N, (Real.sqrt (lam : ℝ)) ^ (k - i) / blockCoeff x lam N t₀ k) *
          Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) * (1 - delta) +
        (blockCoeff x lam N t₀ i * Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)) -
          delta * (blockCoeff x lam N t₀ i * Real.sqrt ((t (i - 1) : ℝ) * Real.log (t₀ : ℝ)))) := by
    ring
  linarith

/-- Complementary Case B (`blocks_small_coeff_dichotomy`): if all partial quotients of `x` lie in
`{1} ∪ [12, ∞)` and uniformity holds across all `k ∈ Icc 1 (N + 1)` with `κ₁ ε^5 < κ₁ - 1`, then
the existence of any `k ∈ Icc 1 N` with `c_k < t₀ ^ (-ε^5)` implies
`10 * κ₄ * √(t₀ * log t₀) ≤ φ⁽¹⁾_x(t₀)` directly for all sufficiently large `t₀`. -/
theorem blocks_small_coeff_dichotomy {x eps : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (nhds 0))
    (h12 : ∀ n, 1 ≤ n → GenContFract.cfDigit x n = 1 ∨ 12 ≤ GenContFract.cfDigit x n)
    (heps0 : 0 < eps) (heps : kappa1 * eps ^ 5 < kappa1 - 1)
    {lam : ℚ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (N : ℕ) :
    ∃ T₀ : ℕ, ∀ t₀ ≥ T₀, lam.den ^ N ∣ t₀ →
      let t := blockTime lam N t₀
      (∀ k ∈ Icc 1 (N + 1),
        |phi1List (cfBlock x (t k) (t (k - 1)))| <
          kappa1 * ((cfBlock x (t k) (t (k - 1))).length : ℝ) * eps ^ 5) →
      (∃ k ∈ Icc 1 N, blockCoeff x lam N t₀ k < (t₀ : ℝ) ^ (-eps ^ 5)) →
      10 * kappa4 * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) ≤ phi1 x t₀ := by
  obtain ⟨T_full, hT_full⟩ := lemma_fklogtkneg_full hx0 hx1 hirr hlim hlam0 hlam1 N
  have hlam_r0 : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
  have hlam_r1 : (lam : ℝ) < 1 := by exact_mod_cast hlam1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hdiff_pos : 0 < (kappa1 - 1) - kappa1 * eps ^ 5 := sub_pos.mpr heps
  set C : ℝ := (2 * Real.log 3 / Real.log 2) * ((kappa1 - 1) - kappa1 * eps ^ 5) *
    (1 - (lam : ℝ)) * (lam : ℝ) ^ N
  have hC_pos : 0 < C := by have : 0 < 1 - (lam : ℝ) := sub_pos.mpr hlam_r1; positivity
  have hk4 : 0 < 10 * kappa4 + 1 := by linarith [kappa4_pos]
  have hev_log :
      ∀ᶠ y : ℝ in Filter.atTop, Real.log y ≤ (C / (10 * kappa4 + 1)) * y ^ (eps ^ 5) := by
    filter_upwards [(isLittleO_log_rpow_atTop (pow_pos heps0 5)).def (div_pos hC_pos hk4),
      Filter.eventually_gt_atTop (0 : ℝ)] with y hy hy0
    exact (le_abs_self _).trans (hy.trans (by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]))
  obtain ⟨T_as, hT_as⟩ :=
    Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev_log)
  have htend_sqrt :
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
        Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).congr
      fun n ↦ (Real.sqrt_eq_rpow _).symm
  obtain ⟨T_sq, hT_sq⟩ := Filter.eventually_atTop.mp
    (htend_sqrt.eventually_ge_atTop (2 * ((N : ℝ) + 1)))
  refine ⟨max 3 (max T_full (max T_as T_sq)), fun t₀ ht₀ hdvd hunif ⟨k₀, hk₀, hc_lt⟩ ↦ ?_⟩
  set t := blockTime lam N t₀
  have hk₀_N1 : k₀ ∈ Icc 1 (N + 1) :=
    mem_Icc.mpr ⟨(mem_Icc.mp hk₀).1, by have := (mem_Icc.mp hk₀).2; omega⟩
  have ht0_pos_r : (0 : ℝ) < (t₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogt0_pos : 0 < Real.log (t₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t₀))
  have hphi_sum : phi1 x t₀ = ∑ k ∈ Icc 1 (N + 1), phi1List (cfBlock x (t k) (t (k - 1))) := by
    have h := phi1_sub_eq_sum_cfBlock (x := x) (t := t) (a := 1) (b := N + 1)
      le_rfl (by omega) fun k hk ↦ blockTime_le_pred hlam0 hlam1 hdvd hk
    rwa [Nat.sub_self, show t 0 = t₀ from blockTime_zero lam N t₀,
      show t (N + 1) = 0 from blockTime_succ_N lam N t₀, phi1_zero, sub_zero] at h
  have hB12 : ∀ k ∈ Icc 1 (N + 1), ∀ d ∈ cfBlock x (t k) (t (k - 1)), d = 1 ∨ 12 ≤ d := by
    intro k _ d hd; rw [cfBlock_def, List.mem_map] at hd
    obtain ⟨j, _, rfl⟩ := hd; exact h12 (t k + j + 1) (by omega)
  have hM12_k0 : 12 ≤ blockMaxDigit x (t k₀) (t (k₀ - 1)) :=
    blockMaxDigit_ge_twelve_of_uniform (blockTime_strictAnti hlam0 hlam1 (by omega) hdvd hk₀_N1)
      (hB12 k₀ hk₀_N1) heps (hunif k₀ hk₀_N1)
  have hk0_exact := block_phi1_exact_lower x hlam0 (by omega) hdvd hk₀_N1 (hB12 k₀ hk₀_N1) hM12_k0
  dsimp only at hk0_exact
  have hM_pos_k0 : (0 : ℝ) < (blockMaxDigit x (t k₀) (t (k₀ - 1)) : ℝ) := by
    exact_mod_cast (by omega : 0 < blockMaxDigit x (t k₀) (t (k₀ - 1)))
  have hM_ub_k0 : (blockMaxDigit x (t k₀) (t (k₀ - 1)) : ℝ) <
      (t₀ : ℝ) ^ (-eps ^ 5) * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) := by
    rw [← blockCoeff_mul_sqrt x hlam0 (by omega) hdvd hk₀_N1]
    have hsqrt_le := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (by exact_mod_cast blockTime_le_top hlam0 hlam1 hdvd (k₀ - 1) : (t (k₀ - 1) : ℝ) ≤ t₀)
      hlogt0_pos.le)
    exact (mul_le_mul_of_nonneg_left hsqrt_le
      (blockCoeff_pos hx0.le hx1 hirr hlam0 hlam1 (by omega) hdvd hk₀_N1).le).trans_lt
      (mul_lt_mul_of_pos_right hc_lt (Real.sqrt_pos.mpr (mul_pos ht0_pos_r hlogt0_pos)))
  have hmain_k0 :
      C * (t₀ : ℝ) / ((t₀ : ℝ) ^ (-eps ^ 5) * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ))) ≤
        (2 / Real.log 2) * (((gtOneList (cfBlock x (t k₀) (t (k₀ - 1)))).sum : ℝ) /
            (blockMaxDigit x (t k₀) (t (k₀ - 1)) : ℝ)) *
          Real.log ((blockMaxDigit x (t k₀) (t (k₀ - 1)) : ℝ) / 4) := by
    have hlen_k0 : (1 - (lam : ℝ)) * (lam : ℝ) ^ N * (t₀ : ℝ) ≤
        ((cfBlock x (t k₀) (t (k₀ - 1))).length : ℝ) := by
      rw [cfBlock_length]; exact blockTime_sub_ge hlam0 hlam1 hdvd hk₀_N1
    have hnum_le := (mul_le_mul_of_nonneg_left hlen_k0 hdiff_pos.le).trans
      (gtOneList_sum_ge_of_uniform (hB12 k₀ hk₀_N1) (hunif k₀ hk₀_N1))
    have hdiv_le := (div_le_div_of_nonneg_left (by have := sub_pos.mpr hlam_r1; positivity)
      hM_pos_k0 hM_ub_k0.le).trans (div_le_div_of_nonneg_right hnum_le hM_pos_k0.le)
    have hlogM4_k0 : Real.log 3 ≤ Real.log ((blockMaxDigit x (t k₀) (t (k₀ - 1)) : ℝ) / 4) :=
      Real.log_le_log (by norm_num)
        (by have : (12 : ℝ) ≤ (blockMaxDigit x (t k₀) (t (k₀ - 1)) : ℝ) := by
              exact_mod_cast hM12_k0
            linarith)
    have hmul2 := mul_le_mul_of_nonneg_left
      (mul_le_mul hdiv_le hlogM4_k0 hlog3_pos.le (by positivity))
      (by positivity : 0 ≤ 2 / Real.log 2)
    have hC_lhs : (2 / Real.log 2) * ((((kappa1 - 1) - kappa1 * eps ^ 5) *
          ((1 - (lam : ℝ)) * (lam : ℝ) ^ N * (t₀ : ℝ)) /
            ((t₀ : ℝ) ^ (-eps ^ 5) * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)))) * Real.log 3) =
        C * (t₀ : ℝ) / ((t₀ : ℝ) ^ (-eps ^ 5) * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ))) := by
      dsimp [C]; ring
    linarith
  have hsum_erased :
      (N : ℝ) * -2 - ∑ k ∈ (Icc 1 (N + 1)).erase k₀,
          blockF x (t k) (t (k - 1)) (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) *
            Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) ≤
        ∑ k ∈ (Icc 1 (N + 1)).erase k₀, phi1List (cfBlock x (t k) (t (k - 1))) := by
    have hall : ∀ k ∈ (Icc 1 (N + 1)).erase k₀,
        -2 - blockF x (t k) (t (k - 1)) (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) *
            Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ)) ≤
          phi1List (cfBlock x (t k) (t (k - 1))) := fun k hk ↦
      phi1List_ge_neg_two_sub_blockF (fun a ha ↦ one_le_of_mem_cfBlock hx0.le hx1 hirr ha)
        (blockScale_pos hlam0 (by omega) hdvd (Finset.mem_of_mem_erase hk)).ne'
    have h := Finset.sum_le_sum hall
    rwa [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem hk₀_N1,
      Nat.card_Icc, show N + 1 + 1 - 1 - 1 = N by omega, nsmul_eq_mul] at h
  have hadd_erase_phi := hphi_sum.trans (Finset.add_sum_erase _ _ hk₀_N1).symm
  have hadd_erase_f := (Finset.add_sum_erase (Icc 1 (N + 1)) (fun k ↦
    blockF x (t k) (t (k - 1)) (Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) *
      Real.sqrt ((t (k - 1) : ℝ) * Real.log (t₀ : ℝ))) hk₀_N1).symm
  have hfk_full := hT_full t₀ (by omega) hdvd
  have hphi_lower : C * (t₀ : ℝ) / ((t₀ : ℝ) ^ (-eps ^ 5) *
      Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ))) - 2 * ((N : ℝ) + 1) ≤ phi1 x t₀ := by linarith
  have hC_rewrite :
      C * (t₀ : ℝ) / ((t₀ : ℝ) ^ (-eps ^ 5) * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ))) =
        (C * (t₀ : ℝ) ^ (eps ^ 5) / Real.log (t₀ : ℝ)) *
          Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) := by
    have hrpow_inv : (t₀ : ℝ) ^ (eps ^ 5) * (t₀ : ℝ) ^ (-eps ^ 5) = 1 := by
      rw [← Real.rpow_add ht0_pos_r, add_neg_cancel, Real.rpow_zero]
    rw [eq_comm, eq_div_iff (mul_ne_zero (Real.rpow_pos_of_pos ht0_pos_r _).ne'
      (Real.sqrt_pos.mpr (mul_pos ht0_pos_r hlogt0_pos)).ne')]
    calc _ = (C / Real.log (t₀ : ℝ)) * ((t₀ : ℝ) ^ (eps ^ 5) * (t₀ : ℝ) ^ (-eps ^ 5)) *
            (Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) *
              Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ))) := by ring
      _ = C * (t₀ : ℝ) := by
          rw [hrpow_inv, Real.mul_self_sqrt (mul_pos ht0_pos_r hlogt0_pos).le]
          field_simp [hlogt0_pos.ne']
  have hratio_ge : 10 * kappa4 + 1 ≤ C * (t₀ : ℝ) ^ (eps ^ 5) / Real.log (t₀ : ℝ) := by
    rw [le_div_iff₀ hlogt0_pos]
    exact (mul_le_mul_of_nonneg_left (hT_as t₀ (by omega)) hk4.le).trans_eq
      (by field_simp [hk4.ne'])
  have hmul_sq : (10 * kappa4 + 1) * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) ≤
      C * (t₀ : ℝ) / ((t₀ : ℝ) ^ (-eps ^ 5) * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ))) := by
    rw [hC_rewrite]; exact mul_le_mul_of_nonneg_right hratio_ge (Real.sqrt_nonneg _)
  linarith [hT_sq t₀ (by omega)]

end Papers.arxiv_2107_00461
