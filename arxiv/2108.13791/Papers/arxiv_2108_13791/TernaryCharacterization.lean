module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihang Liu, Wilfredo O. Urbina, "On the
   Cantor set and the Cantor-Lebesgue functions", arXiv:2108.13791 (v1),
   https://arxiv.org/abs/2108.13791. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13791.CantorSetProperties
public import Mathlib.Topology.Instances.CantorSet
public import TauCeti.Analysis.Real.OfDigits
public import PaperLib.MeasureTheory.Constructions.CantorMeasure

/-!
# Binary and Ternary Expansions, Removed Intervals, and Ternary Characterization

Positional base-2 and base-3 representations on $[0, 1]$, non-uniqueness at dyadic and triadic
rationals, uniqueness elsewhere, the `{0, 2}`-ternary expansion characterization of the
middle-thirds Cantor set `cantorSet`, and the decomposition of $[0, 1] \setminus \mathcal{C}$
into pairwise disjoint removed middle-third open intervals indexed by finite binary words
`w : Fin n → Bool`.

## Main declarations

- `exists_binaryDigits_Icc`, `existsUnique_real_of_binaryDigits`,
  `dyadicRational_two_binary_expansions`, `binaryDigits_unique_of_not_dyadic`
- `exists_ternaryDigits_Icc`, `existsUnique_real_of_ternaryDigits`,
  `triadicRational_two_ternary_expansions`, `ternaryDigits_unique_of_not_triadic`
- `mem_cantorSet_iff_exists_zero_two_ternary`, `zero_two_ternary_unique`,
  `cantorTernarySeq`, `cantorTernarySeq_zero_or_two`, `ofDigits_cantorTernarySeq`,
  `cantorTernarySeq_eq_of_ofDigits`
- `removedLeftEndpoint`, `removedRightEndpoint`, `removedInterval`,
  `removedLeftEndpoint_mem_cantorSet`, `removedRightEndpoint_mem_cantorSet`,
  `removedInterval_disjoint_cantorSet`, `pairwise_disjoint_removedInterval`,
  `Icc_sdiff_cantorSet_eq_iUnion_removedInterval`,
  `mem_Icc_sdiff_cantorSet_iff_forall_ternary_has_one`

## Source correspondence

- `CantorSet_CantorLebesgueFunction2.tex` (arXiv:2108.13791v1,
  Section 1, lines 111–218).
-/

@[expose] public section

open Filter Metric Real Set
open scoped Topology

namespace Papers.arxiv_2108_13791

/-! ### Binary and Ternary Representations on `[0, 1]` -/

section PositionalRepresentations

private lemma exists_digits_Icc {b : ℕ} (hb : 1 < b) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∃ d : ℕ → Fin b, Real.ofDigits d = x ∧
      ∀ n : ℕ, ∑ k ∈ Finset.range n, Real.ofDigitsTerm d k ≤ x ∧
        x ≤ (∑ k ∈ Finset.range n, Real.ofDigitsTerm d k) + ((b : ℝ) ^ n)⁻¹ := by
  obtain ⟨d, -, rfl⟩ := Real.ofDigits_SurjOn hb hx
  exact ⟨d, rfl, fun n ↦
    ⟨Real.sum_ofDigitsTerm_le_ofDigits d n, Real.ofDigits_le_sum_ofDigitsTerm_add d n⟩⟩

private lemma existsUnique_real_of_digits {b : ℕ} (hb : 1 < b) (d : ℕ → Fin b) :
    ∃! x : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, Real.ofDigitsTerm d k ≤ x ∧
      x ≤ (∑ k ∈ Finset.range n, Real.ofDigitsTerm d k) + ((b : ℝ) ^ n)⁻¹ := by
  refine ⟨Real.ofDigits d, fun n ↦
    ⟨Real.sum_ofDigitsTerm_le_ofDigits d n, Real.ofDigits_le_sum_ofDigitsTerm_add d n⟩,
    fun y hy ↦ ?_⟩
  have hle : ∀ n : ℕ, |y - Real.ofDigits d| ≤ ((b : ℝ) ^ n)⁻¹ := fun n ↦ by
    have h1 := (hy n).1
    have h2 := (hy n).2
    have h3 := Real.sum_ofDigitsTerm_le_ofDigits d n
    have h4 := Real.ofDigits_le_sum_ofDigitsTerm_add d n
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have htend : Tendsto (fun n : ℕ ↦ ((b : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
    have hb0 : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
    have hb1 : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hb)
    simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1
  have habs : |y - Real.ofDigits d| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

private lemma sum_nat_div_pow_eq (b : ℕ) (hb : 0 < b) (f : ℕ → ℕ) (k : ℕ) :
    ∃ M : ℕ, ∑ i ∈ Finset.range k, (f i : ℝ) / (b : ℝ) ^ (i + 1) = (M : ℝ) / (b : ℝ) ^ k := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M * b + f k, ?_⟩
    rw [Finset.sum_range_succ, hM]
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    push_cast
    field_simp
    ring

private lemma digits_unique_lt {b : ℕ} (hb : 1 < b) {x : ℝ}
    (hnb : ∀ n m : ℕ, x ≠ (m : ℝ) / (b : ℝ) ^ n)
    {d₁ d₂ : ℕ → Fin b} (h1 : Real.ofDigits d₁ = x) (h2 : Real.ofDigits d₂ = x)
    (k : ℕ) (hk_min : ∀ i < k, d₁ i = d₂ i) (hlt : d₁ k < d₂ k) : False := by
  obtain ⟨M, hM⟩ := sum_nat_div_pow_eq b (by omega) (fun i ↦ (d₁ i : ℕ)) k
  have hsum1 : ∑ i ∈ Finset.range k, Real.ofDigitsTerm d₁ i = (M : ℝ) / (b : ℝ) ^ k := by
    simpa [Real.ofDigitsTerm, div_eq_mul_inv] using hM
  have hsum2 : ∑ i ∈ Finset.range k, Real.ofDigitsTerm d₂ i = (M : ℝ) / (b : ℝ) ^ k := by
    rw [← hsum1]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [Real.ofDigitsTerm, hk_min i (Finset.mem_range.mp hi)]
  set N : ℕ := M * b + (d₂ k : ℕ)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_eq : (M : ℝ) / (b : ℝ) ^ k + ((d₂ k : ℕ) : ℝ) / (b : ℝ) ^ (k + 1) =
      (N : ℝ) / (b : ℝ) ^ (k + 1) := by
    simp only [N]
    push_cast
    field_simp
    ring
  have hlow : (N : ℝ) / (b : ℝ) ^ (k + 1) ≤ x := by
    have hs := Real.sum_ofDigitsTerm_le_ofDigits d₂ (k + 1)
    rw [Finset.sum_range_succ, hsum2, h2] at hs
    simp only [Real.ofDigitsTerm, ← div_eq_mul_inv] at hs
    linarith
  have hhigh : x ≤ (N : ℝ) / (b : ℝ) ^ (k + 1) := by
    have hs := Real.ofDigits_le_sum_ofDigitsTerm_add d₁ (k + 1)
    rw [Finset.sum_range_succ, hsum1, h1] at hs
    have hkd : ((d₁ k : ℕ) : ℝ) + 1 ≤ ((d₂ k : ℕ) : ℝ) := by
      exact_mod_cast Fin.lt_def.mp hlt
    have hstep : (M : ℝ) / (b : ℝ) ^ k + Real.ofDigitsTerm d₁ k + ((b : ℝ) ^ (k + 1))⁻¹ ≤
        (N : ℝ) / (b : ℝ) ^ (k + 1) := by
      rw [← hN_eq]
      simp only [Real.ofDigitsTerm, div_eq_mul_inv]
      have hpos : (0 : ℝ) ≤ ((b : ℝ) ^ (k + 1))⁻¹ := by positivity
      nlinarith
    exact hs.trans hstep
  exact hnb (k + 1) N (le_antisymm hhigh hlow)

private lemma digits_unique_aux {b : ℕ} (hb : 1 < b) {x : ℝ}
    (hnb : ∀ n m : ℕ, x ≠ (m : ℝ) / (b : ℝ) ^ n)
    {d₁ d₂ : ℕ → Fin b} (h1 : Real.ofDigits d₁ = x) (h2 : Real.ofDigits d₂ = x) : d₁ = d₂ := by
  classical
  by_contra hne
  have hex : ∃ k : ℕ, d₁ k ≠ d₂ k := Function.ne_iff.mp hne
  set k := Nat.find hex
  have hk_ne : d₁ k ≠ d₂ k := Nat.find_spec hex
  have hk_min : ∀ i < k, d₁ i = d₂ i := fun i hi ↦ not_not.mp (Nat.find_min hex hi)
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · exact digits_unique_lt hb hnb h1 h2 k hk_min hlt
  · exact digits_unique_lt hb hnb h2 h1 k (fun i hi ↦ (hk_min i hi).symm) hgt

private lemma tsum_digit_div_pow_add {b : ℕ} (hb : 1 < b) (n : ℕ) (c : ℝ) :
    ∑' k : ℕ, c / (b : ℝ) ^ (n + k + 1) = c / (b : ℝ) ^ n / ((b : ℝ) - 1) := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hrew : (fun k : ℕ ↦ c / (b : ℝ) ^ (n + k + 1)) =
      fun k : ℕ ↦ (c / (b : ℝ) ^ (n + 1)) * ((b : ℝ)⁻¹) ^ k := by
    ext k
    rw [pow_add, pow_add, pow_one, inv_pow]
    ring
  rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb1)]
  have hsub : (b : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hb1.ne'
  field_simp
  ring

private lemma sum_natPrefixDigits_aux (b : ℕ) [NeZero b] :
    ∀ n M : ℕ, M < b ^ n →
      ∑ j ∈ Finset.range n, ((M / b ^ j) % b) * b ^ j = M := by
  intro n
  induction n with
  | zero =>
    intro M hM
    simp at hM
    simp [hM]
  | succ n ih =>
    intro M hM
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have hb0 : 0 < b := NeZero.pos b
    have hdiv : M / b < b ^ n := by
      rw [Nat.div_lt_iff_lt_mul hb0, mul_comm, ← pow_succ']
      exact hM
    have hcong : ∑ k ∈ Finset.range n, ((M / b ^ (k + 1)) % b) * b ^ (k + 1) =
        (∑ k ∈ Finset.range n, (((M / b) / b ^ k) % b) * b ^ k) * b := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.div_div_eq_div_mul, ← pow_succ', mul_assoc, pow_succ]
    rw [hcong, ih (M / b) hdiv, mul_comm (M / b) b, Nat.div_add_mod]

private lemma sum_ofDigitsTerm_prefix {b : ℕ} [NeZero b] (n M : ℕ) (hM : M < b ^ n)
    (d : ℕ → Fin b) (hd : ∀ k < n, d k = Fin.ofNat b (M / b ^ (n - 1 - k))) :
    ∑ k ∈ Finset.range n, Real.ofDigitsTerm d k = (M : ℝ) / (b : ℝ) ^ n := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  have hterm : ∑ k ∈ Finset.range n, Real.ofDigitsTerm d k =
      ((∑ k ∈ Finset.range n, ((M / b ^ (n - 1 - k)) % b) * b ^ (n - 1 - k) : ℕ) : ℝ) /
        (b : ℝ) ^ n := by
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    simp only [Real.ofDigitsTerm, hd k hk_lt, Fin.val_ofNat, Nat.cast_mul, Nat.cast_pow]
    have hexp : k + 1 + (n - 1 - k) = n := by omega
    have hpow : (b : ℝ) ^ n = (b : ℝ) ^ (k + 1) * (b : ℝ) ^ (n - 1 - k) := by
      rw [← pow_add, hexp]
    rw [hpow]
    field_simp
  rw [hterm]
  have hreflect : ∑ k ∈ Finset.range n, ((M / b ^ (n - 1 - k)) % b) * b ^ (n - 1 - k) =
      ∑ j ∈ Finset.range n, ((M / b ^ j) % b) * b ^ j := by
    refine Finset.sum_bij (fun k _ ↦ n - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := Finset.mem_range.mp hk₁
      have h2 := Finset.mem_range.mp hk₂
      omega
    · intro j hj
      refine ⟨n - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), ?_⟩
      have := Finset.mem_range.mp hj
      omega
    · intro _ _
      rfl
  rw [hreflect, sum_natPrefixDigits_aux b n M hM]

private lemma ofDigits_prefix_tail {b : ℕ} [NeZero b] (n M : ℕ) (hM : M < b ^ n)
    (d : ℕ → Fin b) (hd1 : ∀ k < n, d k = Fin.ofNat b (M / b ^ (n - 1 - k)))
    (tail : Fin b) (hd2 : ∀ k ≥ n, d k = tail) :
    Real.ofDigits d = (M : ℝ) / (b : ℝ) ^ n +
      ((b : ℝ) ^ n)⁻¹ * Real.ofDigits (fun _ ↦ tail) := by
  have htail : (fun i : ℕ ↦ d (i + n)) = fun _ ↦ tail :=
    funext fun i ↦ hd2 (i + n) (Nat.le_add_left n i)
  rw [Real.ofDigits_eq_sum_add_ofDigits d n, sum_ofDigitsTerm_prefix n M hM d hd1, htail]

/-- Existence of a binary representation for every $x \in [0, 1]$ with nested dyadic bounds. -/
theorem exists_binaryDigits_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∃ η : ℕ → Fin 2, Real.ofDigits η = x ∧
      ∀ n : ℕ, ∑ k ∈ Finset.range n, Real.ofDigitsTerm η k ≤ x ∧
        x ≤ (∑ k ∈ Finset.range n, Real.ofDigitsTerm η k) + ((2 : ℝ) ^ n)⁻¹ := by
  simpa using exists_digits_Icc one_lt_two hx

/-- Every binary digit sequence determines a unique real number satisfying the nested dyadic
bounds. -/
theorem existsUnique_real_of_binaryDigits (η : ℕ → Fin 2) :
    ∃! x : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, Real.ofDigitsTerm η k ≤ x ∧
      x ≤ (∑ k ∈ Finset.range n, Real.ofDigitsTerm η k) + ((2 : ℝ) ^ n)⁻¹ := by
  simpa using existsUnique_real_of_digits one_lt_two η

/-- Terminating binary expansion of $m / 2^n$ (ending in `0`s from index $n$ onwards). -/
def binaryTerminating (n m : ℕ) : ℕ → Fin 2 :=
  fun k ↦ if k < n then Fin.ofNat 2 (m / 2 ^ (n - 1 - k)) else 0

/-- Definitional unfolding of `binaryTerminating`. -/
theorem binaryTerminating_def (n m : ℕ) :
    binaryTerminating n m = fun k ↦ if k < n then Fin.ofNat 2 (m / 2 ^ (n - 1 - k)) else 0 := rfl

@[simp, grind =]
theorem binaryTerminating_lt {n m k : ℕ} (hk : k < n) :
    binaryTerminating n m k = Fin.ofNat 2 (m / 2 ^ (n - 1 - k)) := by
  simp [binaryTerminating_def, hk]

@[simp, grind =]
theorem binaryTerminating_ge {n m k : ℕ} (hk : n ≤ k) :
    binaryTerminating n m k = 0 := by
  simp [binaryTerminating_def, not_lt.mpr hk]

/-- Trailing-`1` binary expansion of $m / 2^n$ (ending in `1`s from index $n$ onwards). -/
def binaryTrailingOnes (n m : ℕ) : ℕ → Fin 2 :=
  fun k ↦ if k < n then Fin.ofNat 2 ((m - 1) / 2 ^ (n - 1 - k)) else 1

/-- Definitional unfolding of `binaryTrailingOnes`. -/
theorem binaryTrailingOnes_def (n m : ℕ) :
    binaryTrailingOnes n m =
      fun k ↦ if k < n then Fin.ofNat 2 ((m - 1) / 2 ^ (n - 1 - k)) else 1 := rfl

@[simp, grind =]
theorem binaryTrailingOnes_lt {n m k : ℕ} (hk : k < n) :
    binaryTrailingOnes n m k = Fin.ofNat 2 ((m - 1) / 2 ^ (n - 1 - k)) := by
  simp [binaryTrailingOnes_def, hk]

@[simp, grind =]
theorem binaryTrailingOnes_ge {n m k : ℕ} (hk : n ≤ k) :
    binaryTrailingOnes n m k = 1 := by
  simp [binaryTrailingOnes_def, not_lt.mpr hk]

/-- Series identity for the two binary expansions of a dyadic rational $m / 2^n \in (0, 1]$:
$\frac{m}{2^n} = \frac{m-1}{2^n} + \sum_{k=0}^\infty \frac{1}{2^{n+k+1}}$. -/
theorem dyadicRational_two_binary_expansions {n : ℕ} (hn : 1 ≤ n) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ n) :
    ((m : ℝ) / 2 ^ n) =
      ((m - 1 : ℕ) : ℝ) / 2 ^ n + ∑' k : ℕ, (1 : ℝ) / 2 ^ (n + k + 1) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have htsum : ∑' k : ℕ, (1 : ℝ) / 2 ^ (n' + 1 + k + 1) =
      1 / (2 : ℝ) ^ (n' + 1) / ((2 : ℝ) - 1) := by
    simpa using tsum_digit_div_pow_add one_lt_two (n' + 1) 1
  rw [htsum]
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hm_cast]
  ring

/-- The terminating binary sequence `binaryTerminating n m` evaluates to $m / 2^n$ for
$1 \le m < 2^n$. -/
theorem ofDigits_binaryTerminating_eq {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ n) :
    Real.ofDigits (binaryTerminating n m) = (m : ℝ) / 2 ^ n := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm1).symm⟩
  have h := ofDigits_prefix_tail n (m' + 1) hm2 (binaryTerminating n (m' + 1))
    (fun _ hk ↦ binaryTerminating_lt hk) 0 (fun _ hk ↦ binaryTerminating_ge hk)
  rw [Real.ofDigits_const_zero, mul_zero, add_zero] at h
  simpa using h

/-- The trailing-`1` binary sequence `binaryTrailingOnes n m` evaluates to $m / 2^n$ for
$1 \le m \le 2^n$. -/
theorem ofDigits_binaryTrailingOnes_eq {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ n) :
    Real.ofDigits (binaryTrailingOnes n m) = (m : ℝ) / 2 ^ n := by
  have hm_sub : m - 1 < 2 ^ n := by omega
  have h := ofDigits_prefix_tail n (m - 1) hm_sub (binaryTrailingOnes n m)
    (fun _ hk ↦ binaryTrailingOnes_lt hk) 1 (fun _ hk ↦ binaryTrailingOnes_ge hk)
  have hlast : Real.ofDigits (fun _ ↦ (1 : Fin 2)) = 1 := Real.ofDigits_const_last_eq_one 1
  rw [hlast, mul_one] at h
  simp only [Nat.cast_ofNat] at h
  rw [h]
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hm_cast]
  ring

/-- Explicit equality of the terminating and trailing-`1` binary expansions of $m / 2^n$ for
$1 \le m < 2^n$. -/
theorem ofDigits_binaryTerminating_eq_binaryTrailingOnes {n m : ℕ} (hm1 : 1 ≤ m)
    (hm2 : m < 2 ^ n) :
    Real.ofDigits (binaryTerminating n m) = Real.ofDigits (binaryTrailingOnes n m) := by
  rw [ofDigits_binaryTerminating_eq hm1 hm2, ofDigits_binaryTrailingOnes_eq hm1 hm2.le]

/-- The terminating and trailing-`1` binary sequences at $m / 2^n$ are distinct. -/
theorem binaryTerminating_ne_binaryTrailingOnes (n m : ℕ) :
    binaryTerminating n m ≠ binaryTrailingOnes n m := by
  intro h
  have hn := congrFun h n
  simp at hn

/-- For $n \ge 1$ and odd $m$, `binaryTerminating n m` and `binaryTrailingOnes n m` agree on all
indices $k < n - 1$, and take values $1$ and $0$ respectively at index $n - 1$. -/
theorem binaryTerminating_eq_binaryTrailingOnes_of_odd {n m : ℕ} (hn : 1 ≤ n) (hm : Odd m) :
    (∀ k < n - 1, binaryTerminating n m k = binaryTrailingOnes n m k) ∧
      binaryTerminating n m (n - 1) = 1 ∧ binaryTrailingOnes n m (n - 1) = 0 := by
  obtain ⟨q, rfl⟩ := hm
  refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
  · have hkn : k < n := by omega
    rw [binaryTerminating_lt hkn, binaryTrailingOnes_lt hkn]
    obtain ⟨d, hd⟩ : ∃ d, n - 1 - k = d + 1 := ⟨n - 2 - k, by omega⟩
    rw [hd, pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    have hq1 : (2 * q + 1) / 2 = q := by omega
    have hq0 : (2 * q + 1 - 1) / 2 = q := by omega
    rw [hq1, hq0]
  · have hkn : n - 1 < n := by omega
    rw [binaryTerminating_lt hkn, Nat.sub_self, pow_zero, Nat.div_one]
    ext
    simp
  · have hkn : n - 1 < n := by omega
    rw [binaryTrailingOnes_lt hkn, Nat.sub_self, pow_zero, Nat.div_one]
    ext
    simp

/-- Uniqueness of binary expansions away from dyadic rationals $m / 2^n$. -/
theorem binaryDigits_unique_of_not_dyadic {x : ℝ}
    (hnd : ∀ n m : ℕ, x ≠ (m : ℝ) / 2 ^ n) {η₁ η₂ : ℕ → Fin 2}
    (h1 : Real.ofDigits η₁ = x) (h2 : Real.ofDigits η₂ = x) : η₁ = η₂ :=
  digits_unique_aux one_lt_two (by simpa using hnd) h1 h2

/-- Existence of a ternary representation for every $x \in [0, 1]$ with nested triadic bounds. -/
theorem exists_ternaryDigits_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ∃ ε : ℕ → Fin 3, Real.ofDigits ε = x ∧
      ∀ n : ℕ, ∑ k ∈ Finset.range n, Real.ofDigitsTerm ε k ≤ x ∧
        x ≤ (∑ k ∈ Finset.range n, Real.ofDigitsTerm ε k) + ((3 : ℝ) ^ n)⁻¹ := by
  simpa using exists_digits_Icc (by norm_num : 1 < 3) hx

/-- Every ternary digit sequence determines a unique real number satisfying the nested triadic
bounds. -/
theorem existsUnique_real_of_ternaryDigits (ε : ℕ → Fin 3) :
    ∃! x : ℝ, ∀ n : ℕ, ∑ k ∈ Finset.range n, Real.ofDigitsTerm ε k ≤ x ∧
      x ≤ (∑ k ∈ Finset.range n, Real.ofDigitsTerm ε k) + ((3 : ℝ) ^ n)⁻¹ := by
  simpa using existsUnique_real_of_digits (by norm_num : 1 < 3) ε

/-- Terminating ternary expansion of $m / 3^n$ (ending in `0`s from index $n$ onwards). -/
def ternaryTerminating (n m : ℕ) : ℕ → Fin 3 :=
  fun k ↦ if k < n then Fin.ofNat 3 (m / 3 ^ (n - 1 - k)) else 0

/-- Definitional unfolding of `ternaryTerminating`. -/
theorem ternaryTerminating_def (n m : ℕ) :
    ternaryTerminating n m = fun k ↦ if k < n then Fin.ofNat 3 (m / 3 ^ (n - 1 - k)) else 0 := rfl

@[simp, grind =]
theorem ternaryTerminating_lt {n m k : ℕ} (hk : k < n) :
    ternaryTerminating n m k = Fin.ofNat 3 (m / 3 ^ (n - 1 - k)) := by
  simp [ternaryTerminating_def, hk]

@[simp, grind =]
theorem ternaryTerminating_ge {n m k : ℕ} (hk : n ≤ k) :
    ternaryTerminating n m k = 0 := by
  simp [ternaryTerminating_def, not_lt.mpr hk]

/-- Trailing-`2` ternary expansion of $m / 3^n$ (ending in `2`s from index $n$ onwards). -/
def ternaryTrailingTwos (n m : ℕ) : ℕ → Fin 3 :=
  fun k ↦ if k < n then Fin.ofNat 3 ((m - 1) / 3 ^ (n - 1 - k)) else 2

/-- Definitional unfolding of `ternaryTrailingTwos`. -/
theorem ternaryTrailingTwos_def (n m : ℕ) :
    ternaryTrailingTwos n m =
      fun k ↦ if k < n then Fin.ofNat 3 ((m - 1) / 3 ^ (n - 1 - k)) else 2 := rfl

@[simp, grind =]
theorem ternaryTrailingTwos_lt {n m k : ℕ} (hk : k < n) :
    ternaryTrailingTwos n m k = Fin.ofNat 3 ((m - 1) / 3 ^ (n - 1 - k)) := by
  simp [ternaryTrailingTwos_def, hk]

@[simp, grind =]
theorem ternaryTrailingTwos_ge {n m k : ℕ} (hk : n ≤ k) :
    ternaryTrailingTwos n m k = 2 := by
  simp [ternaryTrailingTwos_def, not_lt.mpr hk]

/-- Series identity for the two ternary expansions of a triadic rational $m / 3^n \in (0, 1]$:
$\frac{m}{3^n} = \frac{m-1}{3^n} + \sum_{k=0}^\infty \frac{2}{3^{n+k+1}}$. -/
theorem triadicRational_two_ternary_expansions {n : ℕ} (hn : 1 ≤ n) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ 3 ^ n) :
    ((m : ℝ) / 3 ^ n) =
      ((m - 1 : ℕ) : ℝ) / 3 ^ n + ∑' k : ℕ, (2 : ℝ) / 3 ^ (n + k + 1) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have htsum : ∑' k : ℕ, (2 : ℝ) / 3 ^ (n' + 1 + k + 1) =
      2 / (3 : ℝ) ^ (n' + 1) / ((3 : ℝ) - 1) := by
    simpa using tsum_digit_div_pow_add (by norm_num : 1 < 3) (n' + 1) 2
  rw [htsum]
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hm_cast]
  ring

/-- The terminating ternary sequence `ternaryTerminating n m` evaluates to $m / 3^n$ for
$1 \le m < 3^n$. -/
theorem ofDigits_ternaryTerminating_eq {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 3 ^ n) :
    Real.ofDigits (ternaryTerminating n m) = (m : ℝ) / 3 ^ n := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel hm1).symm⟩
  have h := ofDigits_prefix_tail n (m' + 1) hm2 (ternaryTerminating n (m' + 1))
    (fun _ hk ↦ ternaryTerminating_lt hk) 0 (fun _ hk ↦ ternaryTerminating_ge hk)
  rw [Real.ofDigits_const_zero, mul_zero, add_zero] at h
  simpa using h

/-- The trailing-`2` ternary sequence `ternaryTrailingTwos n m` evaluates to $m / 3^n$ for
$1 \le m \le 3^n$. -/
theorem ofDigits_ternaryTrailingTwos_eq {n m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 3 ^ n) :
    Real.ofDigits (ternaryTrailingTwos n m) = (m : ℝ) / 3 ^ n := by
  have hm_sub : m - 1 < 3 ^ n := by omega
  have h := ofDigits_prefix_tail n (m - 1) hm_sub (ternaryTrailingTwos n m)
    (fun _ hk ↦ ternaryTrailingTwos_lt hk) 2 (fun _ hk ↦ ternaryTrailingTwos_ge hk)
  have hlast : Real.ofDigits (fun _ ↦ (2 : Fin 3)) = 1 := Real.ofDigits_const_last_eq_one 2
  rw [hlast, mul_one] at h
  simp only [Nat.cast_ofNat] at h
  rw [h]
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hm_cast]
  ring

/-- Explicit equality of the terminating and trailing-`2` ternary expansions of $m / 3^n$ for
$1 \le m < 3^n$. -/
theorem ofDigits_ternaryTerminating_eq_ternaryTrailingTwos {n m : ℕ} (hm1 : 1 ≤ m)
    (hm2 : m < 3 ^ n) :
    Real.ofDigits (ternaryTerminating n m) = Real.ofDigits (ternaryTrailingTwos n m) := by
  rw [ofDigits_ternaryTerminating_eq hm1 hm2, ofDigits_ternaryTrailingTwos_eq hm1 hm2.le]

/-- The terminating and trailing-`2` ternary sequences at $m / 3^n$ are distinct. -/
theorem ternaryTerminating_ne_ternaryTrailingTwos (n m : ℕ) :
    ternaryTerminating n m ≠ ternaryTrailingTwos n m := by
  intro h
  have hn := congrFun h n
  simp at hn

/-- Uniqueness of ternary expansions away from triadic rationals $m / 3^n$. -/
theorem ternaryDigits_unique_of_not_triadic {x : ℝ}
    (hnt : ∀ n m : ℕ, x ≠ (m : ℝ) / 3 ^ n) {ε₁ ε₂ : ℕ → Fin 3}
    (h1 : Real.ofDigits ε₁ = x) (h2 : Real.ofDigits ε₂ = x) : ε₁ = ε₂ :=
  digits_unique_aux (by norm_num : 1 < 3) (by simpa using hnt) h1 h2

end PositionalRepresentations

/-! ### Ternary Expansion Characterization of `cantorSet` -/

section TernaryCharacterization

private lemma fin3_ne_one_iff (d : Fin 3) : d ≠ 1 ↔ d = 0 ∨ d = 2 := by
  fin_cases d <;> simp

/-- A real number $x$ belongs to the middle-thirds Cantor set `cantorSet` if and only if
$x \in [0, 1]$ and $x$ admits a ternary expansion using only the digits $0$ and $2$. -/
theorem mem_cantorSet_iff_exists_zero_two_ternary {x : ℝ} :
    x ∈ cantorSet ↔
      x ∈ Set.Icc 0 1 ∧
        ∃ ε : ℕ → Fin 3, (∀ k : ℕ, ε k = 0 ∨ ε k = 2) ∧ Real.ofDigits ε = x := by
  constructor
  · intro hx
    refine ⟨cantorSet_subset_unitInterval hx, ?_⟩
    have hx' : x ∈ {y | ∃ a : ℕ → Fin 3, (∀ i, a i ≠ 1) ∧ Real.ofDigits a = y} :=
      cantorSet_eq_zero_two_ofDigits ▸ hx
    obtain ⟨ε, hne, hof⟩ := hx'
    exact ⟨ε, fun k ↦ (fin3_ne_one_iff (ε k)).mp (hne k), hof⟩
  · rintro ⟨_, ε, h02, rfl⟩
    exact ofDigits_zero_two_sequence_mem_cantorSet fun k ↦ (fin3_ne_one_iff (ε k)).mpr (h02 k)

/-- Uniqueness of `{0, 2}`-ternary representations: if two ternary digit sequences take values
only in `{0, 2}` and have the same `Real.ofDigits` value, then they are equal. -/
theorem zero_two_ternary_unique {ε₁ ε₂ : ℕ → Fin 3}
    (h1 : ∀ k, ε₁ k = 0 ∨ ε₁ k = 2) (h2 : ∀ k, ε₂ k = 0 ∨ ε₂ k = 2)
    (heq : Real.ofDigits ε₁ = Real.ofDigits ε₂) : ε₁ = ε₂ :=
  ofDigits_zero_two_sequence_unique
    (fun k ↦ (fin3_ne_one_iff (ε₁ k)).mpr (h1 k))
    (fun k ↦ (fin3_ne_one_iff (ε₂ k)).mpr (h2 k)) heq

/-- Canonical `{0, 2}`-ternary digit sequence associated with $x \in \mathbb{R}$. -/
noncomputable def cantorTernarySeq (x : ℝ) : ℕ → Fin 3 :=
  (cantorToTernary x).get

/-- Definitional unfolding of `cantorTernarySeq`. -/
theorem cantorTernarySeq_def (x : ℝ) :
    cantorTernarySeq x = (cantorToTernary x).get := rfl

@[simp, grind =]
theorem cantorTernarySeq_apply (x : ℝ) (k : ℕ) :
    cantorTernarySeq x k = (cantorToTernary x).get k := rfl

/-- Every digit of `cantorTernarySeq x` is either $0$ or $2$. -/
theorem cantorTernarySeq_zero_or_two (x : ℝ) (k : ℕ) :
    cantorTernarySeq x k = 0 ∨ cantorTernarySeq x k = 2 :=
  (fin3_ne_one_iff (cantorTernarySeq x k)).mp cantorToTernary_ne_one

/-- For every $x \in \mathrm{cantorSet}$, `Real.ofDigits (cantorTernarySeq x) = x`. -/
@[simp, grind =]
theorem ofDigits_cantorTernarySeq {x : ℝ} (hx : x ∈ cantorSet) :
    Real.ofDigits (cantorTernarySeq x) = x :=
  ofDigits_cantorToTernary hx

/-- If $\varepsilon : \mathbb{N} \to \mathrm{Fin}\ 3$ takes values in $\{0, 2\}$ and evaluates to
$x$, then $\varepsilon$ coincides with `cantorTernarySeq x`. -/
theorem cantorTernarySeq_eq_of_ofDigits {x : ℝ} {ε : ℕ → Fin 3}
    (h02 : ∀ k, ε k = 0 ∨ ε k = 2) (heq : Real.ofDigits ε = x) :
    cantorTernarySeq x = ε := by
  have hx : x ∈ cantorSet :=
    mem_cantorSet_iff_exists_zero_two_ternary.mpr
      ⟨heq ▸ ⟨Real.ofDigits_nonneg ε, Real.ofDigits_le_one ε⟩, ε, h02, heq⟩
  exact zero_two_ternary_unique (cantorTernarySeq_zero_or_two x) h02
    ((ofDigits_cantorTernarySeq hx).trans heq.symm)

end TernaryCharacterization

/-! ### Removed Open Intervals and Complement Characterization -/

section RemovedIntervals

/-- Left endpoint $a_w = \mathrm{val}(w) + 3^{-(n+1)}$ of the middle-third open interval removed
at step $n$ inside the cylinder indexed by $w : \mathrm{Fin}\ n \to \mathrm{Bool}$. -/
noncomputable def removedLeftEndpoint {n : ℕ} (w : Fin n → Bool) : ℝ :=
  MeasureTheory.cantorWordVal w + ((3 : ℝ) ^ (n + 1))⁻¹

/-- Definitional unfolding of `removedLeftEndpoint`. -/
theorem removedLeftEndpoint_def {n : ℕ} (w : Fin n → Bool) :
    removedLeftEndpoint w = MeasureTheory.cantorWordVal w + ((3 : ℝ) ^ (n + 1))⁻¹ := rfl

/-- Right endpoint $b_w = \mathrm{val}(w) + 2 \cdot 3^{-(n+1)}$ of the middle-third open interval
removed at step $n$ inside the cylinder indexed by $w : \mathrm{Fin}\ n \to \mathrm{Bool}$. -/
noncomputable def removedRightEndpoint {n : ℕ} (w : Fin n → Bool) : ℝ :=
  MeasureTheory.cantorWordVal w + 2 * ((3 : ℝ) ^ (n + 1))⁻¹

/-- Definitional unfolding of `removedRightEndpoint`. -/
theorem removedRightEndpoint_def {n : ℕ} (w : Fin n → Bool) :
    removedRightEndpoint w = MeasureTheory.cantorWordVal w + 2 * ((3 : ℝ) ^ (n + 1))⁻¹ := rfl

/-- Open middle-third interval $(a_w, b_w)$ removed inside the level-$n$ cylinder indexed by
$w : \mathrm{Fin}\ n \to \mathrm{Bool}$. -/
noncomputable def removedInterval {n : ℕ} (w : Fin n → Bool) : Set ℝ :=
  Set.Ioo (removedLeftEndpoint w) (removedRightEndpoint w)

/-- Definitional unfolding of `removedInterval`. -/
theorem removedInterval_def {n : ℕ} (w : Fin n → Bool) :
    removedInterval w = Set.Ioo (removedLeftEndpoint w) (removedRightEndpoint w) := rfl

/-- For every finite binary word $w$, $a_w < b_w$. -/
theorem removedLeftEndpoint_lt_removedRightEndpoint {n : ℕ} (w : Fin n → Bool) :
    removedLeftEndpoint w < removedRightEndpoint w := by
  rw [removedLeftEndpoint_def, removedRightEndpoint_def]
  have hpos : (0 : ℝ) < ((3 : ℝ) ^ (n + 1))⁻¹ := by positivity
  linarith

/-- The length $b_w - a_w$ of the removed middle-third interval at level $n$ is $3^{-(n+1)}$. -/
@[simp, grind =]
theorem removedRightEndpoint_sub_removedLeftEndpoint {n : ℕ} (w : Fin n → Bool) :
    removedRightEndpoint w - removedLeftEndpoint w = ((3 : ℝ) ^ (n + 1))⁻¹ := by
  rw [removedLeftEndpoint_def, removedRightEndpoint_def]
  ring

/-- Ternary sequence matching a finite word $w : \mathrm{Fin}\ n \to \mathrm{Bool}$ on indices
$< n$ (with $0$ for `false` and $2$ for `true`), digit $d$ at index $n$, and tail sequence
`tail` from index $n + 1$ onwards. -/
def wordTernarySeq {n : ℕ} (w : Fin n → Bool) (d : Fin 3) (tail : ℕ → Fin 3) : ℕ → Fin 3 :=
  fun k ↦ if h : k < n then cond (w ⟨k, h⟩) 2 0 else if k = n then d else tail (k - (n + 1))

/-- Definitional unfolding of `wordTernarySeq`. -/
theorem wordTernarySeq_def {n : ℕ} (w : Fin n → Bool) (d : Fin 3) (tail : ℕ → Fin 3) :
    wordTernarySeq w d tail = fun k ↦
      if h : k < n then cond (w ⟨k, h⟩) 2 0 else if k = n then d else tail (k - (n + 1)) :=
  rfl

@[simp, grind =]
theorem wordTernarySeq_lt {n : ℕ} (w : Fin n → Bool) (d : Fin 3) (tail : ℕ → Fin 3)
    {k : ℕ} (hk : k < n) :
    wordTernarySeq w d tail k = cond (w ⟨k, hk⟩) 2 0 := by
  simp [wordTernarySeq_def, hk]

@[simp, grind =]
theorem wordTernarySeq_eq {n : ℕ} (w : Fin n → Bool) (d : Fin 3) (tail : ℕ → Fin 3) :
    wordTernarySeq w d tail n = d := by
  simp [wordTernarySeq_def]

@[simp, grind =]
theorem wordTernarySeq_gt {n : ℕ} (w : Fin n → Bool) (d : Fin 3) (tail : ℕ → Fin 3) (j : ℕ) :
    wordTernarySeq w d tail (j + (n + 1)) = tail j := by
  have h1 : ¬ (j + (n + 1) < n) := by omega
  have h2 : j + (n + 1) ≠ n := by omega
  simp [wordTernarySeq_def, h1, h2]

private lemma sum_ofDigitsTerm_wordTernarySeq {n : ℕ} (w : Fin n → Bool) (d : Fin 3)
    (tail : ℕ → Fin 3) :
    ∑ k ∈ Finset.range n, Real.ofDigitsTerm (wordTernarySeq w d tail) k =
      MeasureTheory.cantorWordVal w := by
  rw [MeasureTheory.cantorWordVal_def, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  simp only [Real.ofDigitsTerm, wordTernarySeq_lt w d tail hk_lt, hk_lt, ↓reduceDIte,
    Nat.cast_ofNat, div_eq_mul_inv]
  cases w ⟨k, hk_lt⟩ <;> simp

/-- Positional value of `wordTernarySeq w d tail` in base $3$:
$\mathrm{ofDigits}(\mathrm{wordTernarySeq}\ w\ d\ \mathrm{tail}) =
\mathrm{val}(w) + d \cdot 3^{-(n+1)} + 3^{-(n+1)} \cdot \mathrm{ofDigits}(\mathrm{tail})$. -/
theorem ofDigits_wordTernarySeq {n : ℕ} (w : Fin n → Bool) (d : Fin 3) (tail : ℕ → Fin 3) :
    Real.ofDigits (wordTernarySeq w d tail) =
      MeasureTheory.cantorWordVal w + (d : ℝ) * ((3 : ℝ) ^ (n + 1))⁻¹ +
        ((3 : ℝ) ^ (n + 1))⁻¹ * Real.ofDigits tail := by
  rw [Real.ofDigits_eq_sum_add_ofDigits (wordTernarySeq w d tail) (n + 1),
    Finset.sum_range_succ, sum_ofDigitsTerm_wordTernarySeq]
  have hn :
      Real.ofDigitsTerm (wordTernarySeq w d tail) n =
      (d : ℝ) * ((3 : ℝ) ^ (n + 1))⁻¹ := by
    simp [Real.ofDigitsTerm]
  have htail : (fun j : ℕ ↦ wordTernarySeq w d tail (j + (n + 1))) = tail :=
    funext fun j ↦ wordTernarySeq_gt w d tail j
  rw [hn, htail]
  simp only [Nat.cast_ofNat]

/-- Terminating ternary expansion `...1000...` of the removed left endpoint $a_w$. -/
theorem ofDigits_wordTernarySeq_one_zero {n : ℕ} (w : Fin n → Bool) :
    Real.ofDigits (wordTernarySeq w 1 (fun _ ↦ 0)) = removedLeftEndpoint w := by
  rw [ofDigits_wordTernarySeq, Real.ofDigits_const_zero, mul_zero, add_zero,
    removedLeftEndpoint_def]
  simp

/-- Trailing-`2` ternary expansion `...0222...` of the removed left endpoint $a_w$. -/
theorem ofDigits_wordTernarySeq_zero_two {n : ℕ} (w : Fin n → Bool) :
    Real.ofDigits (wordTernarySeq w 0 (fun _ ↦ 2)) = removedLeftEndpoint w := by
  have hlast : Real.ofDigits (fun _ : ℕ ↦ (2 : Fin 3)) = 1 := Real.ofDigits_const_last_eq_one 2
  rw [ofDigits_wordTernarySeq, hlast, mul_one, removedLeftEndpoint_def]
  simp

/-- Terminating ternary expansion `...2000...` of the removed right endpoint $b_w$. -/
theorem ofDigits_wordTernarySeq_two_zero {n : ℕ} (w : Fin n → Bool) :
    Real.ofDigits (wordTernarySeq w 2 (fun _ ↦ 0)) = removedRightEndpoint w := by
  rw [ofDigits_wordTernarySeq, Real.ofDigits_const_zero, mul_zero, add_zero,
    removedRightEndpoint_def]
  simp

/-- Terminating ternary expansion `...0000...` of the cylinder left endpoint $\mathrm{val}(w)$. -/
theorem ofDigits_cantorWordVal_zero {n : ℕ} (w : Fin n → Bool) :
    Real.ofDigits (wordTernarySeq w 0 (fun _ ↦ 0)) = MeasureTheory.cantorWordVal w := by
  rw [ofDigits_wordTernarySeq, Real.ofDigits_const_zero, mul_zero, add_zero]
  simp

/-- Trailing-`2` ternary expansion `...2222...` of the cylinder right endpoint
$\mathrm{val}(w) + 3^{-n}$. -/
theorem ofDigits_cantorCylinder_rightEndpoint_two {n : ℕ} (w : Fin n → Bool) :
    Real.ofDigits (wordTernarySeq w 2 (fun _ ↦ 2)) =
      MeasureTheory.cantorWordVal w + ((3 : ℝ) ^ n)⁻¹ := by
  have hlast : Real.ofDigits (fun _ : ℕ ↦ (2 : Fin 3)) = 1 := Real.ofDigits_const_last_eq_one 2
  rw [ofDigits_wordTernarySeq, hlast, mul_one]
  simp only [Fin.val_two, Nat.cast_ofNat]
  rw [pow_succ', mul_inv]
  ring

private lemma wordTernarySeq_zero_or_two {n : ℕ} (w : Fin n → Bool) {d : Fin 3}
    (hd : d = 0 ∨ d = 2) {tail : ℕ → Fin 3} (htail : ∀ j, tail j = 0 ∨ tail j = 2)
    (k : ℕ) : wordTernarySeq w d tail k = 0 ∨ wordTernarySeq w d tail k = 2 := by
  by_cases hk1 : k < n
  · rw [wordTernarySeq_lt w d tail hk1]
    cases w ⟨k, hk1⟩ <;> simp
  · by_cases hk2 : k = n
    · subst hk2
      rw [wordTernarySeq_eq]
      exact hd
    · have hk3 : k = (k - (n + 1)) + (n + 1) := by omega
      rw [hk3, wordTernarySeq_gt]
      exact htail _

/-- Every removed left endpoint $a_w$ belongs to `cantorSet`. -/
theorem removedLeftEndpoint_mem_cantorSet {n : ℕ} (w : Fin n → Bool) :
    removedLeftEndpoint w ∈ cantorSet :=
  mem_cantorSet_iff_exists_zero_two_ternary.mpr
    ⟨(ofDigits_wordTernarySeq_zero_two w) ▸
        ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩,
      wordTernarySeq w 0 (fun _ ↦ 2),
      wordTernarySeq_zero_or_two w (Or.inl rfl) (fun _ ↦ Or.inr rfl),
      ofDigits_wordTernarySeq_zero_two w⟩

/-- Every removed right endpoint $b_w$ belongs to `cantorSet`. -/
theorem removedRightEndpoint_mem_cantorSet {n : ℕ} (w : Fin n → Bool) :
    removedRightEndpoint w ∈ cantorSet :=
  mem_cantorSet_iff_exists_zero_two_ternary.mpr
    ⟨(ofDigits_wordTernarySeq_two_zero w) ▸
        ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩,
      wordTernarySeq w 2 (fun _ ↦ 0),
      wordTernarySeq_zero_or_two w (Or.inr rfl) (fun _ ↦ Or.inl rfl),
      ofDigits_wordTernarySeq_two_zero w⟩

/-- Canonical `{0, 2}`-ternary sequence of $a_w$ is `wordTernarySeq w 0 (fun _ ↦ 2)`. -/
theorem cantorTernarySeq_removedLeftEndpoint {n : ℕ} (w : Fin n → Bool) :
    cantorTernarySeq (removedLeftEndpoint w) = wordTernarySeq w 0 (fun _ ↦ 2) :=
  cantorTernarySeq_eq_of_ofDigits
    (wordTernarySeq_zero_or_two w (Or.inl rfl) (fun _ ↦ Or.inr rfl))
    (ofDigits_wordTernarySeq_zero_two w)

/-- Canonical `{0, 2}`-ternary sequence of $b_w$ is `wordTernarySeq w 2 (fun _ ↦ 0)`. -/
theorem cantorTernarySeq_removedRightEndpoint {n : ℕ} (w : Fin n → Bool) :
    cantorTernarySeq (removedRightEndpoint w) = wordTernarySeq w 2 (fun _ ↦ 0) :=
  cantorTernarySeq_eq_of_ofDigits
    (wordTernarySeq_zero_or_two w (Or.inr rfl) (fun _ ↦ Or.inl rfl))
    (ofDigits_wordTernarySeq_two_zero w)

/-- Every removed left endpoint $a_w$ lies in $[0, 1]$. -/
theorem removedLeftEndpoint_mem_Icc {n : ℕ} (w : Fin n → Bool) :
    removedLeftEndpoint w ∈ Set.Icc (0 : ℝ) 1 :=
  cantorSet_subset_unitInterval (removedLeftEndpoint_mem_cantorSet w)

/-- Every removed right endpoint $b_w$ lies in $[0, 1]$. -/
theorem removedRightEndpoint_mem_Icc {n : ℕ} (w : Fin n → Bool) :
    removedRightEndpoint w ∈ Set.Icc (0 : ℝ) 1 :=
  cantorSet_subset_unitInterval (removedRightEndpoint_mem_cantorSet w)

/-- Every removed open interval $(a_w, b_w)$ is contained in $[0, 1]$. -/
theorem removedInterval_subset_Icc {n : ℕ} (w : Fin n → Bool) :
    removedInterval w ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self.trans
    (Set.Icc_subset_Icc (removedLeftEndpoint_mem_Icc w).1 (removedRightEndpoint_mem_Icc w).2)

/-- Cylinder left endpoint of `Fin.snoc w b`:
$\mathrm{val}(\mathrm{snoc}\ w\ b) = \mathrm{val}(w) +
(\mathrm{if}\ b\ \mathrm{then}\ 2\ \mathrm{else}\ 0) / 3^{n+1}$. -/
theorem cantorWordVal_snoc {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    MeasureTheory.cantorWordVal (Fin.snoc w b) =
      MeasureTheory.cantorWordVal w + (if b then (2 : ℝ) else 0) / (3 : ℝ) ^ (n + 1) := by
  rw [MeasureTheory.cantorWordVal_def, MeasureTheory.cantorWordVal_def, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]

/-- Right child cylinder left endpoint:
$\mathrm{val}(\mathrm{snoc}\ w\ \mathrm{true}) = b_w$. -/
@[simp, grind =]
theorem cantorWordVal_snoc_true {n : ℕ} (w : Fin n → Bool) :
    MeasureTheory.cantorWordVal (Fin.snoc w true) = removedRightEndpoint w := by
  rw [cantorWordVal_snoc, removedRightEndpoint_def]
  simp [div_eq_mul_inv]

/-- Right child left endpoint identity: $b_w + 3^{-(n+2)} = a_{\mathrm{snoc}\ w\ \mathrm{true}}$. -/
theorem removedLeftEndpoint_snoc_true {n : ℕ} (w : Fin n → Bool) :
    removedRightEndpoint w + ((3 : ℝ) ^ (n + 2))⁻¹ = removedLeftEndpoint (Fin.snoc w true) := by
  rw [removedLeftEndpoint_def, cantorWordVal_snoc_true]

/-- Right child right endpoint identity:
$b_w + 2 \cdot 3^{-(n+2)} = b_{\mathrm{snoc}\ w\ \mathrm{true}}$. -/
theorem removedRightEndpoint_snoc_true {n : ℕ} (w : Fin n → Bool) :
    removedRightEndpoint w + 2 * ((3 : ℝ) ^ (n + 2))⁻¹ =
      removedRightEndpoint (Fin.snoc w true) := by
  nth_rw 2 [removedRightEndpoint_def]
  rw [cantorWordVal_snoc_true]

/-- Left child left endpoint identity:
$a_w - 2 \cdot 3^{-(n+2)} = a_{\mathrm{snoc}\ w\ \mathrm{false}}$. -/
theorem removedLeftEndpoint_snoc_false {n : ℕ} (w : Fin n → Bool) :
    removedLeftEndpoint w - 2 * ((3 : ℝ) ^ (n + 2))⁻¹ =
      removedLeftEndpoint (Fin.snoc w false) := by
  rw [removedLeftEndpoint_def, removedLeftEndpoint_def, cantorWordVal_snoc_false,
    show n + 1 + 1 = n + 2 from rfl, pow_succ', mul_inv]
  ring

/-- Left child right endpoint identity:
$a_w - 3^{-(n+2)} = b_{\mathrm{snoc}\ w\ \mathrm{false}}$. -/
theorem removedRightEndpoint_snoc_false {n : ℕ} (w : Fin n → Bool) :
    removedLeftEndpoint w - ((3 : ℝ) ^ (n + 2))⁻¹ =
      removedRightEndpoint (Fin.snoc w false) := by
  rw [removedLeftEndpoint_def, removedRightEndpoint_def, cantorWordVal_snoc_false,
    show n + 1 + 1 = n + 2 from rfl, pow_succ', mul_inv]
  ring

/-- Splitting of a level-$n$ cylinder into its left child cylinder, its removed open middle-third
interval, and its right child cylinder. -/
theorem cantorCylinder_eq_union_removedInterval {n : ℕ} (w : Fin n → Bool) :
    MeasureTheory.cantorCylinder w =
      MeasureTheory.cantorCylinder (Fin.snoc w false) ∪ removedInterval w ∪
        MeasureTheory.cantorCylinder (Fin.snoc w true) := by
  rw [MeasureTheory.cantorCylinder_def, MeasureTheory.cantorCylinder_def,
    MeasureTheory.cantorCylinder_def, removedInterval_def, removedLeftEndpoint_def,
    removedRightEndpoint_def, cantorWordVal_snoc_false, cantorWordVal_snoc_true,
    removedRightEndpoint_def]
  set c := MeasureTheory.cantorWordVal w
  set δ := ((3 : ℝ) ^ (n + 1))⁻¹
  have h3δ : ((3 : ℝ) ^ n)⁻¹ = 3 * δ := by
    simp only [δ, pow_succ', mul_inv]
    ring
  rw [h3δ]
  ext x
  simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioo]
  constructor
  · rintro ⟨hx1, hx2⟩
    rcases le_or_gt x (c + δ) with h1 | h1
    · exact Or.inl (Or.inl ⟨hx1, h1⟩)
    · rcases lt_or_ge x (c + 2 * δ) with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩

private lemma removedInterval_subset_cantorCylinder {n : ℕ} (w : Fin n → Bool) :
    removedInterval w ⊆ MeasureTheory.cantorCylinder w := by
  rw [cantorCylinder_eq_union_removedInterval w]
  exact Set.subset_union_right.trans Set.subset_union_left

private lemma removedInterval_disjoint_snoc {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    Disjoint (removedInterval w) (MeasureTheory.cantorCylinder (Fin.snoc w b)) := by
  rw [Set.disjoint_left]
  intro x hx hxb
  rw [removedInterval_def, Set.mem_Ioo] at hx
  rw [MeasureTheory.cantorCylinder_def, Set.mem_Icc] at hxb
  cases b
  · rw [cantorWordVal_snoc_false] at hxb
    rw [removedLeftEndpoint_def] at hx
    linarith [hx.1, hxb.2]
  · rw [cantorWordVal_snoc_true] at hxb
    linarith [hx.2, hxb.1]

/-- At stage $n$, the set difference $\mathcal{C}_n \setminus \mathcal{C}_{n+1}$ equals the union
of the $2^n$ removed open intervals $(a_w, b_w)$ for $w : \mathrm{Fin}\ n \to \mathrm{Bool}$. -/
theorem preCantorSet_sdiff_succ_eq_iUnion_removedInterval (n : ℕ) :
    preCantorSet n \ preCantorSet (n + 1) =
      ⋃ w : Fin n → Bool, removedInterval w := by
  rw [preCantorSet_eq_iUnion_cantorCylinder n, preCantorSet_eq_iUnion_cantorCylinder (n + 1)]
  ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists]
  constructor
  · rintro ⟨⟨w, hxw⟩, hnot⟩
    refine ⟨w, ?_⟩
    have hsplit := cantorCylinder_eq_union_removedInterval w
    rw [hsplit] at hxw
    rcases hxw with (hx0 | hxr) | hx1
    · exact absurd hx0 (hnot (Fin.snoc w false))
    · exact hxr
    · exact absurd hx1 (hnot (Fin.snoc w true))
  · rintro ⟨w, hxw⟩
    refine ⟨⟨w, removedInterval_subset_cantorCylinder w hxw⟩, fun u hxu ↦ ?_⟩
    rw [← Fin.snoc_init_self u] at hxu
    set u0 : Fin n → Bool := Fin.init u
    by_cases heq : u0 = w
    · rw [heq] at hxu
      exact Set.disjoint_left.mp (removedInterval_disjoint_snoc w (u (Fin.last n))) hxw hxu
    · have hpre : ∀ i : Fin n,
          u0 i = Fin.snoc (α := fun _ ↦ Bool) u0 (u (Fin.last n))
            (Fin.castLE (Nat.le_succ n) i) := fun i ↦ by
        have hcast : Fin.castLE (Nat.le_succ n) i = i.castSucc := rfl
        rw [hcast, Fin.snoc_castSucc]
      have hsub : MeasureTheory.cantorCylinder (Fin.snoc u0 (u (Fin.last n))) ⊆
          MeasureTheory.cantorCylinder u0 :=
        MeasureTheory.cantorCylinder_subset_of_prefix (Nat.le_succ n) hpre
      exact Set.disjoint_left.mp (MeasureTheory.disjoint_cantorCylinder_of_ne heq)
        (hsub hxu) (removedInterval_subset_cantorCylinder w hxw)

/-- Every removed open interval $(a_w, b_w)$ is disjoint from `preCantorSet (n + 1)`. -/
theorem removedInterval_disjoint_preCantorSet_succ {n : ℕ} (w : Fin n → Bool) :
    Disjoint (removedInterval w) (preCantorSet (n + 1)) := by
  rw [Set.disjoint_left]
  intro x hxw hxsucc
  have hmem : x ∈ preCantorSet n \ preCantorSet (n + 1) := by
    rw [preCantorSet_sdiff_succ_eq_iUnion_removedInterval]
    exact Set.mem_iUnion.mpr ⟨w, hxw⟩
  exact hmem.2 hxsucc

/-- Every removed open interval $(a_w, b_w)$ is disjoint from the Cantor set `cantorSet`. -/
theorem removedInterval_disjoint_cantorSet {n : ℕ} (w : Fin n → Bool) :
    Disjoint (removedInterval w) cantorSet :=
  (removedInterval_disjoint_preCantorSet_succ w).mono_right (Set.iInter_subset preCantorSet (n + 1))

/-- Distinct removed middle-third open intervals $(a_w, b_w)$ (across all levels $n$ and words
$w : \mathrm{Fin}\ n \to \mathrm{Bool}$) are pairwise disjoint. -/
theorem pairwise_disjoint_removedInterval :
    Pairwise (fun p q : Σ n : ℕ, Fin n → Bool ↦
      Disjoint (removedInterval p.2) (removedInterval q.2)) := by
  have hlt : ∀ {m n : ℕ} (hmn : m < n) (u : Fin m → Bool) (v : Fin n → Bool),
      Disjoint (removedInterval u) (removedInterval v) := by
    intro m n hmn u v
    have hv_sub : removedInterval v ⊆ preCantorSet n :=
      (removedInterval_subset_cantorCylinder v).trans
        (preCantorSet_eq_iUnion_cantorCylinder n ▸ Set.subset_iUnion _ v)
    have hn_sub : preCantorSet n ⊆ preCantorSet (m + 1) :=
      preCantorSet_antitone (Nat.succ_le_of_lt hmn)
    exact (removedInterval_disjoint_preCantorSet_succ u).mono_right (hv_sub.trans hn_sub)
  rintro ⟨m, u⟩ ⟨n, v⟩ hpq
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact hlt hmn u v
  · have huv : u ≠ v := fun h ↦ hpq (by subst h; rfl)
    exact (MeasureTheory.disjoint_cantorCylinder_of_ne huv).mono
      (removedInterval_subset_cantorCylinder u) (removedInterval_subset_cantorCylinder v)
  · exact (hlt hnm v u).symm

/-- Complement decomposition of $[0, 1] \setminus \mathcal{C}$ as the countable union of all
removed middle-third open intervals $(a_w, b_w)$. -/
theorem Icc_sdiff_cantorSet_eq_iUnion_removedInterval :
    Set.Icc (0 : ℝ) 1 \ cantorSet = ⋃ n : ℕ, ⋃ w : Fin n → Bool, removedInterval w := by
  classical
  ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion, ← preCantorSet_sdiff_succ_eq_iUnion_removedInterval]
  constructor
  · rintro ⟨hx0, hxC⟩
    have hex : ∃ m : ℕ, x ∉ preCantorSet m := by
      by_contra! hall
      exact hxC (Set.mem_iInter.mpr hall)
    set k := Nat.find hex
    have hk : x ∉ preCantorSet k := Nat.find_spec hex
    have hk0 : k ≠ 0 := fun h0 ↦ hk (h0 ▸ hx0)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [hn] at hk
    have hlt_k : n < Nat.find hex := by
      change n < k
      rw [hn]
      exact Nat.lt_succ_self n
    exact ⟨n, not_not.mp (Nat.find_min hex hlt_k), hk⟩
  · rintro ⟨n, hxn, hxsucc⟩
    refine ⟨preCantorSet_subset_unitInterval hxn, fun hxC ↦ hxsucc ?_⟩
    exact Set.mem_iInter.mp hxC (n + 1)

private lemma prefix_digits_eq_of_mem_removedInterval {n : ℕ} {w : Fin n → Bool} {x : ℝ}
    (hx : x ∈ removedInterval w) {ε : ℕ → Fin 3} (hε : Real.ofDigits ε = x) :
    ∀ i : Fin n, ε i.1 = cond (w i) 2 0 := by
  classical
  by_contra! hex
  have hex' : ∃ k : ℕ, ∃ hk : k < n, ε k ≠ cond (w ⟨k, hk⟩) 2 0 :=
    let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩
  set k := Nat.find hex'
  obtain ⟨hk_raw, hkne_raw⟩ := Nat.find_spec hex'
  have hk : k < n := hk_raw
  have hkne : ε k ≠ cond (w ⟨k, hk⟩) 2 0 := hkne_raw
  have hkmin : ∀ j < k, ∀ hj : j < n, ε j = cond (w ⟨j, hj⟩) 2 0 := fun j hjk hj ↦ by
    by_contra hne'
    exact Nat.find_min hex' hjk ⟨hj, hne'⟩
  let u : Fin k → Bool := fun j ↦ w ⟨j.1, j.2.trans hk⟩
  let wk : Fin (k + 1) → Bool := Fin.snoc u (w ⟨k, hk⟩)
  have hwk_eq : ∀ i : Fin (k + 1), wk i = w (Fin.castLE hk i) := fun i ↦ by
    induction i using Fin.lastCases with
    | last => simp [wk]; rfl
    | cast j => simp [wk, u]; rfl
  have hsub : MeasureTheory.cantorCylinder w ⊆ MeasureTheory.cantorCylinder wk :=
    MeasureTheory.cantorCylinder_subset_of_prefix hk hwk_eq
  have hxwk : x ∈ MeasureTheory.cantorCylinder wk :=
    hsub (removedInterval_subset_cantorCylinder w hx)
  have hx_not_C : x ∉ cantorSet :=
    Set.disjoint_left.mp (removedInterval_disjoint_cantorSet w) hx
  have hsum_u : ∑ j ∈ Finset.range k, Real.ofDigitsTerm ε j = MeasureTheory.cantorWordVal u := by
    rw [MeasureTheory.cantorWordVal_def, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hj_n : j < n := hjk.trans hk
    simp only [Real.ofDigitsTerm, hkmin j hjk hj_n, hjk, ↓reduceDIte, Nat.cast_ofNat,
      div_eq_mul_inv]
    congr 1
    have hbit : w ⟨j, hj_n⟩ = u ⟨j, hjk⟩ := rfl
    rw [hbit]
    cases u ⟨j, hjk⟩ <;> norm_num
  rw [MeasureTheory.cantorCylinder_def, Set.mem_Icc] at hxwk
  cases hwk_bit : w ⟨k, hk⟩
  · have hwk_s : wk = Fin.snoc u false := by simp [wk, hwk_bit]
    rw [hwk_s, cantorWordVal_snoc_false] at hxwk
    have hend : MeasureTheory.cantorWordVal u + ((3 : ℝ) ^ (k + 1))⁻¹ ∈ cantorSet := by
      have h := MeasureTheory.cantorWordVal_add_inv_pow_mem_cantorSet (Fin.snoc u false)
      rwa [cantorWordVal_snoc_false] at h
    have hx_lt : x < MeasureTheory.cantorWordVal u + ((3 : ℝ) ^ (k + 1))⁻¹ :=
      lt_of_le_of_ne hxwk.2 (fun h ↦ hx_not_C (h ▸ hend))
    have hε_k1 : (1 : ℝ) ≤ (ε k : ℝ) := by
      have hne0 : ε k ≠ 0 := by simpa [hwk_bit] using hkne
      have hpos : 0 < (ε k : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne0)
      exact_mod_cast hpos
    have hlow : MeasureTheory.cantorWordVal u + ((3 : ℝ) ^ (k + 1))⁻¹ ≤ x := by
      have hs := Real.sum_ofDigitsTerm_le_ofDigits ε (k + 1)
      rw [Finset.sum_range_succ, hsum_u, hε] at hs
      simp only [Real.ofDigitsTerm, Nat.cast_ofNat] at hs
      have hpos : (0 : ℝ) ≤ ((3 : ℝ) ^ (k + 1))⁻¹ := by positivity
      nlinarith
    linarith
  · have hwk_s : wk = Fin.snoc u true := by simp [wk, hwk_bit]
    rw [hwk_s, cantorWordVal_snoc_true, removedRightEndpoint_def] at hxwk
    have hend : MeasureTheory.cantorWordVal u + 2 * ((3 : ℝ) ^ (k + 1))⁻¹ ∈ cantorSet := by
      have h := MeasureTheory.cantorWordVal_mem_cantorSet (Fin.snoc u true)
      rwa [cantorWordVal_snoc_true, removedRightEndpoint_def] at h
    have hx_gt : MeasureTheory.cantorWordVal u + 2 * ((3 : ℝ) ^ (k + 1))⁻¹ < x :=
      lt_of_le_of_ne hxwk.1 (fun h ↦ hx_not_C (h ▸ hend))
    have hε_k1 : (ε k : ℝ) ≤ 1 := by
      have hne2 : ε k ≠ 2 := by simpa [hwk_bit] using hkne
      have hlt2 : (ε k : ℕ) < 2 := by omega
      exact_mod_cast Nat.le_of_lt_succ hlt2
    have hhigh : x ≤ MeasureTheory.cantorWordVal u + 2 * ((3 : ℝ) ^ (k + 1))⁻¹ := by
      have hs := Real.ofDigits_le_sum_ofDigitsTerm_add ε (k + 1)
      rw [Finset.sum_range_succ, hsum_u, hε] at hs
      simp only [Real.ofDigitsTerm, Nat.cast_ofNat] at hs
      have hpos : (0 : ℝ) ≤ ((3 : ℝ) ^ (k + 1))⁻¹ := by positivity
      nlinarith
    linarith

private lemma eq_wordTernarySeq_of_prefix {n : ℕ} {w : Fin n → Bool} {ε : ℕ → Fin 3}
    (hpre : ∀ i : Fin n, ε i.1 = cond (w i) 2 0) :
    ε = wordTernarySeq w (ε n) (fun j ↦ ε (j + (n + 1))) := by
  funext k
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [wordTernarySeq_lt w (ε n) _ hk]
    exact hpre ⟨k, hk⟩
  · rw [wordTernarySeq_eq]
  · have hk' : k = (k - (n + 1)) + (n + 1) := by omega
    rw [hk', wordTernarySeq_gt]

/-- Every ternary expansion of a point $x \in (a_w, b_w)$ agrees with $w$ on the first $n$ digits,
has digit $1$ at position $n$, and has a tail after $n$ that is neither identically $0$ nor
identically $2$. -/
theorem ternary_props_of_mem_removedInterval {n : ℕ} {w : Fin n → Bool} {x : ℝ}
    (hx : x ∈ removedInterval w) {ε : ℕ → Fin 3} (hε : Real.ofDigits ε = x) :
    (∀ i : Fin n, ε i.1 = cond (w i) 2 0) ∧ ε n = 1 ∧
      (∃ j : ℕ, ε (j + (n + 1)) ≠ 0) ∧ (∃ j : ℕ, ε (j + (n + 1)) ≠ 2) := by
  have hpre := prefix_digits_eq_of_mem_removedInterval hx hε
  refine ⟨hpre, ?_⟩
  set tail : ℕ → Fin 3 := fun j ↦ ε (j + (n + 1))
  have heq : ε = wordTernarySeq w (ε n) tail := eq_wordTernarySeq_of_prefix hpre
  have hx_eq : x = MeasureTheory.cantorWordVal w +
      ((ε n : ℝ) + Real.ofDigits tail) * ((3 : ℝ) ^ (n + 1))⁻¹ := by
    rw [← hε, heq, ofDigits_wordTernarySeq, wordTernarySeq_eq]
    ring
  rw [removedInterval_def, removedLeftEndpoint_def, removedRightEndpoint_def, Set.mem_Ioo] at hx
  have hpos : (0 : ℝ) < ((3 : ℝ) ^ (n + 1))⁻¹ := by positivity
  have ht0 : 0 ≤ Real.ofDigits tail := Real.ofDigits_nonneg tail
  have ht1 : Real.ofDigits tail ≤ 1 := Real.ofDigits_le_one tail
  have h1 : 1 < (ε n : ℝ) + Real.ofDigits tail := by
    nlinarith
  have h2 : (ε n : ℝ) + Real.ofDigits tail < 2 := by
    nlinarith
  have hen : ε n = 1 := by
    match h : ε n with
    | 0 => simp only [h, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
        zero_add] at h1; linarith
    | 1 => rfl
    | 2 => simp only [h, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ,
        Nat.cast_ofNat] at h2; linarith
  rw [hen] at h1 h2
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.cast_one] at h1 h2
  refine ⟨hen, ?_, ?_⟩
  · by_contra! hall0
    have htz : Real.ofDigits tail = 0 := by
      have hfun : tail = fun _ ↦ 0 := funext hall0
      rw [hfun, Real.ofDigits_const_zero]
    linarith
  · by_contra! hall2
    have hto : Real.ofDigits tail = 1 := by
      have hfun : tail = fun _ ↦ (2 : Fin 3) := funext hall2
      have hlast : Real.ofDigits (fun _ : ℕ ↦ (2 : Fin 3)) = 1 := Real.ofDigits_const_last_eq_one 2
      rw [hfun, hlast]
    linarith

private lemma ofDigits_pos_of_exists_ne_zero {tail : ℕ → Fin 3} (h : ∃ j : ℕ, tail j ≠ 0) :
    0 < Real.ofDigits tail := by
  obtain ⟨j, hj⟩ := h
  have hterm : 0 < Real.ofDigitsTerm tail j := by
    have hj_pos : 0 < (tail j : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
    have hj_real : (0 : ℝ) < (tail j : ℝ) := Nat.cast_pos.mpr hj_pos
    simp only [Real.ofDigitsTerm]
    positivity
  have hle : Real.ofDigitsTerm tail j ≤ Real.ofDigits tail :=
    Real.summable_ofDigitsTerm.le_tsum j (fun _ _ ↦ Real.ofDigitsTerm_nonneg)
  linarith

private lemma ofDigits_lt_one_of_exists_ne_two {tail : ℕ → Fin 3} (h : ∃ j : ℕ, tail j ≠ 2) :
    Real.ofDigits tail < 1 := by
  obtain ⟨j, hj⟩ := h
  have hlast : Real.ofDigits (fun _ : ℕ ↦ (2 : Fin 3)) = 1 := Real.ofDigits_const_last_eq_one 2
  rw [← hlast, Real.ofDigits_eq_sum_add_ofDigits tail (j + 1),
    Real.ofDigits_eq_sum_add_ofDigits (fun _ : ℕ ↦ (2 : Fin 3)) (j + 1),
    Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum : ∑ k ∈ Finset.range j, Real.ofDigitsTerm tail k ≤
      ∑ k ∈ Finset.range j, Real.ofDigitsTerm (fun _ : ℕ ↦ (2 : Fin 3)) k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [Real.ofDigitsTerm, Fin.val_two, Nat.cast_ofNat]
    have hk2 : (tail k : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (tail k).isLt
    gcongr
  have hj_lt : Real.ofDigitsTerm tail j <
      Real.ofDigitsTerm (fun _ : ℕ ↦ (2 : Fin 3)) j := by
    simp only [Real.ofDigitsTerm, Fin.val_two, Nat.cast_ofNat]
    have hj2 : (tail j : ℝ) < 2 := by
      have hlt2 : (tail j : ℕ) < 2 := by omega
      exact_mod_cast hlt2
    have hpos : (0 : ℝ) < ((3 : ℝ) ^ (j + 1))⁻¹ := by positivity
    nlinarith
  have htail : ((3 : ℝ) ^ (j + 1))⁻¹ * Real.ofDigits (fun i ↦ tail (i + (j + 1))) ≤
      ((3 : ℝ) ^ (j + 1))⁻¹ * Real.ofDigits (fun _ : ℕ ↦ (2 : Fin 3)) := by
    rw [hlast, mul_one]
    exact mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)
  linarith

/-- Sufficient ternary expansion condition for membership in the removed open interval
$(a_w, b_w)$. -/
theorem mem_removedInterval_of_ternary_props {n : ℕ} {w : Fin n → Bool} {ε : ℕ → Fin 3}
    (hpre : ∀ i : Fin n, ε i.1 = cond (w i) 2 0) (hn : ε n = 1)
    (h0 : ∃ j : ℕ, ε (j + (n + 1)) ≠ 0) (h2 : ∃ j : ℕ, ε (j + (n + 1)) ≠ 2) :
    Real.ofDigits ε ∈ removedInterval w := by
  set tail : ℕ → Fin 3 := fun j ↦ ε (j + (n + 1))
  have heq : ε = wordTernarySeq w 1 tail := hn ▸ eq_wordTernarySeq_of_prefix hpre
  rw [heq, ofDigits_wordTernarySeq, removedInterval_def, removedLeftEndpoint_def,
    removedRightEndpoint_def, Set.mem_Ioo]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.cast_one, one_mul]
  have ht0 : 0 < Real.ofDigits tail := ofDigits_pos_of_exists_ne_zero h0
  have ht1 : Real.ofDigits tail < 1 := ofDigits_lt_one_of_exists_ne_two h2
  have hpos : (0 : ℝ) < ((3 : ℝ) ^ (n + 1))⁻¹ := by positivity
  constructor <;> nlinarith

/-- Every point $x \in (a_w, b_w)$ admits a ternary expansion matching $w$ on $< n$, having $1$ at
$n$, and having a non-constant tail after $n$. -/
theorem exists_ternary_of_mem_removedInterval {n : ℕ} {w : Fin n → Bool} {x : ℝ}
    (hx : x ∈ removedInterval w) :
    ∃ ε : ℕ → Fin 3, Real.ofDigits ε = x ∧
      (∀ i : Fin n, ε i.1 = cond (w i) 2 0) ∧ ε n = 1 ∧
        (∃ j : ℕ, ε (j + (n + 1)) ≠ 0) ∧ (∃ j : ℕ, ε (j + (n + 1)) ≠ 2) := by
  obtain ⟨ε, hε, _⟩ := exists_ternaryDigits_Icc (removedInterval_subset_Icc w hx)
  exact ⟨ε, hε, ternary_props_of_mem_removedInterval hx hε⟩

/-- Complete ternary characterization of the removed open interval $(a_w, b_w)$. -/
theorem mem_removedInterval_iff_ternary {n : ℕ} (w : Fin n → Bool) (x : ℝ) :
    x ∈ removedInterval w ↔
      ∃ ε : ℕ → Fin 3, Real.ofDigits ε = x ∧
        (∀ i : Fin n, ε i.1 = cond (w i) 2 0) ∧ ε n = 1 ∧
          (∃ j : ℕ, ε (j + (n + 1)) ≠ 0) ∧ (∃ j : ℕ, ε (j + (n + 1)) ≠ 2) :=
  ⟨exists_ternary_of_mem_removedInterval,
    fun ⟨_, hε, hpre, hn, h0, h2⟩ ↦ hε ▸ mem_removedInterval_of_ternary_props hpre hn h0 h2⟩

/-- A point $x \in [0, 1]$ lies in the complement $[0, 1] \setminus \mathcal{C}$ if and only if
every ternary representation of $x$ contains at least one digit $1$. -/
theorem mem_Icc_sdiff_cantorSet_iff_forall_ternary_has_one {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    x ∈ Set.Icc 0 1 \ cantorSet ↔
      ∀ ε : ℕ → Fin 3, Real.ofDigits ε = x → ∃ k : ℕ, ε k = 1 := by
  constructor
  · rintro ⟨_, hxC⟩ ε hε
    by_contra! hne1
    exact hxC (ofDigits_zero_two_sequence_mem_cantorSet (fun k ↦ hne1 k) |> (hε ▸ ·))
  · intro hall
    refine ⟨hx, fun hxC ↦ ?_⟩
    obtain ⟨_, ε, h02, hε⟩ := mem_cantorSet_iff_exists_zero_two_ternary.mp hxC
    obtain ⟨k, hk1⟩ := hall ε hε
    rcases h02 k with hk | hk <;> simp [hk1] at hk

end RemovedIntervals

end Papers.arxiv_2108_13791
