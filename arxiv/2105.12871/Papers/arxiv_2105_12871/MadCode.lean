module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos A. Astudillo, Ekram Hossain, Nelson
   L. S. da Fonseca, "Random Access Based on Maximum Average Distance Code for Massive MTC in
   Cellular IoT Networks", arXiv:2105.12871 (v1), https://arxiv.org/abs/2105.12871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Coding.AverageDistance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum Average Distance (MAD) Codes and the OptCeRA Construction

This module formalizes Section II-A through Section II-C of Astudillo, Hossain, and da Fonseca,
*"Random Access Based on Maximum Average Distance Code for Massive MTC in Cellular IoT Networks"*
(`arXiv:2105.12871v1`):

1. **Preliminaries and codeword empirical probability model** (`codewordProb`, `coordProb`,
   `sum_coordProb_eq_one`, `expectedHammingDist`, `expectedHammingDist_eq_avgHammingDist`,
   `expectedHammingDist_eq_sum_one_sub_sum_sq`): the uniform distribution $P_C$ on a code
   $C \subseteq \mathcal{A}_q^n$, single-coordinate symbol distributions $\pi_i(j)$ summing to
   $1$, and the expectation identity $d_H(C) = \mathbb{E}[H(X_C, Y_C)] = \sum_{i=1}^n (1 -
   \sum_{j=0}^{q-1} \pi_i(j)^2)$.
2. **Optimization problems $\mathcal{P}1$ and $\mathcal{P}2$ and MAD characterization**
   (`IsMADCode`, `probP2Objective`, `probP2Objective_le`, `probP2Objective_eq_iff`,
   `theorem_one_madCode_iff`): equivalence between $(n, M)_q$-MAD codes of cardinality divisible
   by $q$ and uniform single-coordinate symbol distributions $\pi_i(j) = 1/q$.
3. **The $(n, q, k)$-OptCeRA code construction and Table I** (`baseQDigit`,
   `eq_sum_baseQDigit_mul_pow`, `optCeRAWord`, `optCeRACode`, `card_optCeRACode`,
   `coordProb_optCeRACode`, `avgHammingDist_optCeRACode`, `isMADCode_optCeRACode`,
   `table_one_optCeRA_two_eight`): cumulative prefix-sum modulo-$q$ encoding from base-$q$
   digits, proof that `(n, q, k)`-OptCeRA is an $(n, q \cdot k)_q$-MAD code, explicit verification
   of all 16 entries of Table I, and comparison against sub-alphabet CeRA product codes
   (`ceraCode`).

## Main declarations

- `Papers.arxiv_2105_12871.codewordProb`, `Papers.arxiv_2105_12871.coordProb`,
  `Papers.arxiv_2105_12871.coordProb_eq_coordSymbolFreq`,
  `Papers.arxiv_2105_12871.sum_coordProb_eq_one`.
- `Papers.arxiv_2105_12871.expectedHammingDist`,
  `Papers.arxiv_2105_12871.expectedHammingDist_eq_avgHammingDist`,
  `Papers.arxiv_2105_12871.expectedHammingDist_eq_sum_one_sub_sum_sq`.
- `Papers.arxiv_2105_12871.IsMADCode`, `Papers.arxiv_2105_12871.probP2Objective`,
  `Papers.arxiv_2105_12871.probP2Objective_le`,
  `Papers.arxiv_2105_12871.probP2Objective_eq_iff`,
  `Papers.arxiv_2105_12871.theorem_one_madCode_iff`,
  `Papers.arxiv_2105_12871.exists_isMADCode_card_eq`.
- `Papers.arxiv_2105_12871.baseQDigit`, `Papers.arxiv_2105_12871.eq_sum_baseQDigit_mul_pow`,
  `Papers.arxiv_2105_12871.optCeRAWord`, `Papers.arxiv_2105_12871.optCeRAWord_injective_of_lt`,
  `Papers.arxiv_2105_12871.optCeRACode`, `Papers.arxiv_2105_12871.card_optCeRACode`,
  `Papers.arxiv_2105_12871.coordProb_optCeRACode`,
  `Papers.arxiv_2105_12871.avgHammingDist_optCeRACode`,
  `Papers.arxiv_2105_12871.isMADCode_optCeRACode`,
  `Papers.arxiv_2105_12871.table_one_optCeRA_two_eight`,
  `Papers.arxiv_2105_12871.ceraWord`, `Papers.arxiv_2105_12871.ceraCode`,
  `Papers.arxiv_2105_12871.card_ceraCode`,
  `Papers.arxiv_2105_12871.avgHammingDist_ceraCode`,
  `Papers.arxiv_2105_12871.not_isMADCode_ceraCode`.
-/

@[expose] public section

namespace Papers.arxiv_2105_12871

open Finset

/-! ### Preliminaries and empirical coordinate distribution -/

section Preliminaries

variable {n q : ℕ}

/-- The uniform codeword probability mass function `P_C` on `Fin n → Fin q` supported on `C`
(taking value `|C|⁻¹` on `C` and `0` outside `C`, with totalized value `0` when `C = ∅`). -/
noncomputable def codewordProb (C : Finset (Fin n → Fin q)) (x : Fin n → Fin q) : ℝ :=
  if x ∈ C then (C.card : ℝ)⁻¹ else 0

/-- Definitional unfolding of `codewordProb`. -/
lemma codewordProb_def (C : Finset (Fin n → Fin q)) (x : Fin n → Fin q) :
    codewordProb C x = if x ∈ C then (C.card : ℝ)⁻¹ else 0 := rfl

/-- On codewords `x ∈ C`, `codewordProb C x` equals `(C.card : ℝ)⁻¹`. -/
@[simp, grind =]
theorem codewordProb_of_mem {C : Finset (Fin n → Fin q)} {x : Fin n → Fin q} (hx : x ∈ C) :
    codewordProb C x = (C.card : ℝ)⁻¹ := by
  simp [codewordProb_def, hx]

/-- Outside `C`, `codewordProb C x` equals `0`. -/
@[simp, grind =]
theorem codewordProb_of_notMem {C : Finset (Fin n → Fin q)} {x : Fin n → Fin q} (hx : x ∉ C) :
    codewordProb C x = 0 := by
  simp [codewordProb_def, hx]

/-- `codewordProb C x` is nonnegative for every word `x`. -/
theorem codewordProb_nonneg (C : Finset (Fin n → Fin q)) (x : Fin n → Fin q) :
    0 ≤ codewordProb C x := by
  rw [codewordProb_def]
  split_ifs <;> positivity

/-- Across any nonempty code `C`, `codewordProb C` sums to `1`. -/
theorem sum_codewordProb_eq_one {C : Finset (Fin n → Fin q)} (hC : C.Nonempty) :
    ∑ x : Fin n → Fin q, codewordProb C x = 1 := by
  simp_rw [codewordProb_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hC.card_pos.ne')]

/-- The single-coordinate symbol probability distribution `π_i(j) = ∑_{x : x_i = j} P_C(x)`. -/
noncomputable def coordProb (C : Finset (Fin n → Fin q)) (i : Fin n) (j : Fin q) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin q ↦ x i = j), codewordProb C x

/-- Definitional unfolding of `coordProb`. -/
lemma coordProb_def (C : Finset (Fin n → Fin q)) (i : Fin n) (j : Fin q) :
    coordProb C i j =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Fin q ↦ x i = j), codewordProb C x := rfl

/-- `coordProb C i j` coincides with the empirical symbol frequency
`PaperLib.InformationTheory.coordSymbolFreq C i j`. -/
theorem coordProb_eq_coordSymbolFreq (C : Finset (Fin n → Fin q)) (i : Fin n) (j : Fin q) :
    coordProb C i j = PaperLib.InformationTheory.coordSymbolFreq C i j := by
  rw [coordProb_def, PaperLib.InformationTheory.coordSymbolFreq_def, TauCeti.coordSymbolCount_def]
  simp_rw [codewordProb_def, Finset.sum_filter]
  have hite : ∀ x : Fin n → Fin q,
      (if x i = j then (if x ∈ C then (C.card : ℝ)⁻¹ else 0) else 0) =
        if x ∈ C then (if x i = j then (C.card : ℝ)⁻¹ else 0) else 0 :=
    fun x ↦ by split_ifs <;> rfl
  simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, div_eq_mul_inv]

/-- Across any nonempty code `C`, the single-coordinate symbol distribution sums to `1`. -/
theorem sum_coordProb_eq_one {C : Finset (Fin n → Fin q)} (hC : C.Nonempty) (i : Fin n) :
    ∑ j : Fin q, coordProb C i j = 1 := by
  simp_rw [coordProb_eq_coordSymbolFreq]
  exact PaperLib.InformationTheory.sum_coordSymbolFreq_eq_one hC i

/-- Expected Hamming distance `𝔼[H(X_C, Y_C)]` between two independent random codewords
`X_C, Y_C` drawn from `P_C`. -/
noncomputable def expectedHammingDist (C : Finset (Fin n → Fin q)) : ℝ :=
  ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
    codewordProb C x * codewordProb C y * (hammingDist x y : ℝ)

/-- Definitional unfolding of `expectedHammingDist`. -/
lemma expectedHammingDist_def (C : Finset (Fin n → Fin q)) :
    expectedHammingDist C = ∑ x : Fin n → Fin q, ∑ y : Fin n → Fin q,
      codewordProb C x * codewordProb C y * (hammingDist x y : ℝ) := rfl

/-- The expected Hamming distance `𝔼[H(X_C, Y_C)]` equals
`PaperLib.InformationTheory.avgHammingDist C`. -/
theorem expectedHammingDist_eq_avgHammingDist (C : Finset (Fin n → Fin q)) :
    expectedHammingDist C = PaperLib.InformationTheory.avgHammingDist C := by
  rw [expectedHammingDist_def, PaperLib.InformationTheory.avgHammingDist_def]
  have hinner (x : Fin n → Fin q) :
      (∑ y : Fin n → Fin q, codewordProb C x * codewordProb C y * (hammingDist x y : ℝ)) =
        if x ∈ C then
          ∑ y ∈ C, (C.card : ℝ)⁻¹ * (C.card : ℝ)⁻¹ * (hammingDist x y : ℝ)
        else 0 := by
    by_cases hx : x ∈ C
    · simp only [hx, ↓reduceIte]
      simp [codewordProb_of_mem hx, codewordProb_def, Finset.sum_ite_mem]
    · simp only [hx, ↓reduceIte, codewordProb_of_notMem hx]
      simp
  simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, div_eq_mul_inv, ← Finset.mul_sum]
  ring

/-- **Fu–Klove–Shen representation** for nonempty codes `C`:
`𝔼[H(X_C, Y_C)] = ∑ i : Fin n, (1 - ∑ j : Fin q, coordProb C i j ^ 2)`. -/
theorem expectedHammingDist_eq_sum_one_sub_sum_sq {C : Finset (Fin n → Fin q)} (hC : C.Nonempty) :
    expectedHammingDist C = ∑ i : Fin n, (1 - ∑ j : Fin q, coordProb C i j ^ 2) := by
  rw [expectedHammingDist_eq_avgHammingDist,
    PaperLib.InformationTheory.avgHammingDist_eq_sum_one_sub_sum_sq hC]
  simp_rw [coordProb_eq_coordSymbolFreq]

end Preliminaries

/-! ### Problem formulation and characterization of MAD codes -/

section MADCharacterization

/-- Problem `𝒫1`: `C` is an `(n, M)_q`-Maximum Average Distance (MAD) code if no code `C'` of
the same cardinality has strictly larger average Hamming distance. -/
def IsMADCode {n q : ℕ} (C : Finset (Fin n → Fin q)) : Prop :=
  ∀ C' : Finset (Fin n → Fin q), C'.card = C.card →
    PaperLib.InformationTheory.avgHammingDist C' ≤ PaperLib.InformationTheory.avgHammingDist C

/-- Definitional unfolding of `IsMADCode`. -/
lemma isMADCode_def {n q : ℕ} (C : Finset (Fin n → Fin q)) :
    IsMADCode C = (∀ C' : Finset (Fin n → Fin q), C'.card = C.card →
      PaperLib.InformationTheory.avgHammingDist C' ≤
        PaperLib.InformationTheory.avgHammingDist C) := rfl

/-- `IsMADCode C` agrees with `PaperLib.InformationTheory.IsMaxAvgDistCode C`. -/
@[simp, grind =]
theorem isMADCode_iff_isMaxAvgDistCode {n q : ℕ} (C : Finset (Fin n → Fin q)) :
    IsMADCode C ↔ PaperLib.InformationTheory.IsMaxAvgDistCode C := Iff.rfl

/-- Objective function of the reformulated problem `𝒫2` over coordinate symbol distributions
`π : Fin n → Fin q → ℝ`. -/
noncomputable def probP2Objective {n q : ℕ} (π : Fin n → Fin q → ℝ) : ℝ :=
  ∑ i : Fin n, (1 - ∑ j : Fin q, π i j ^ 2)

/-- Definitional unfolding of `probP2Objective`. -/
lemma probP2Objective_def {n q : ℕ} (π : Fin n → Fin q → ℝ) :
    probP2Objective π = ∑ i : Fin n, (1 - ∑ j : Fin q, π i j ^ 2) := rfl

private lemma coord_simplex_identity {q : ℕ} (hq : 0 < q) (π : Fin q → ℝ)
    (hsum : ∑ j : Fin q, π j = 1) :
    1 - ∑ j : Fin q, π j ^ 2 = (1 - (q : ℝ)⁻¹) - ∑ j : Fin q, (π j - (q : ℝ)⁻¹) ^ 2 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hexp : ∑ j : Fin q, (π j - (q : ℝ)⁻¹) ^ 2 =
      (∑ j : Fin q, π j ^ 2) - 2 * (q : ℝ)⁻¹ * (∑ j : Fin q, π j) +
        ∑ _j : Fin q, ((q : ℝ)⁻¹) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) rfl
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexp, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Upper bound on the objective of `𝒫2` over all coordinate probability distributions summing to
`1`. -/
theorem probP2Objective_le {n q : ℕ} (hq : 0 < q) (π : Fin n → Fin q → ℝ)
    (hsum : ∀ i : Fin n, ∑ j : Fin q, π i j = 1) :
    probP2Objective π ≤ (n : ℝ) * (1 - (q : ℝ)⁻¹) := by
  rw [probP2Objective_def]
  have hcoord : ∀ i : Fin n,
      1 - ∑ j : Fin q, π i j ^ 2 =
        (1 - (q : ℝ)⁻¹) - ∑ j : Fin q, (π i j - (q : ℝ)⁻¹) ^ 2 :=
    fun i ↦ coord_simplex_identity hq (π i) (hsum i)
  simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin q, (π i j - (q : ℝ)⁻¹) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Optimality characterization of `𝒫2`: a coordinate probability distribution attains the upper
bound `n * (1 - q⁻¹)` if and only if every coordinate has uniform symbol distribution `q⁻¹`. -/
theorem probP2Objective_eq_iff {n q : ℕ} (hq : 0 < q) (π : Fin n → Fin q → ℝ)
    (hsum : ∀ i : Fin n, ∑ j : Fin q, π i j = 1) :
    probP2Objective π = (n : ℝ) * (1 - (q : ℝ)⁻¹) ↔
      ∀ (i : Fin n) (j : Fin q), π i j = (q : ℝ)⁻¹ := by
  rw [probP2Objective_def]
  have hcoord : ∀ i : Fin n,
      1 - ∑ j : Fin q, π i j ^ 2 =
        (1 - (q : ℝ)⁻¹) - ∑ j : Fin q, (π i j - (q : ℝ)⁻¹) ^ 2 :=
    fun i ↦ coord_simplex_identity hq (π i) (hsum i)
  simp_rw [hcoord, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_sub (n : ℝ) 1 (q : ℝ)⁻¹, sub_eq_self, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, sq_eq_zero_iff, sub_eq_zero, forall_true_left]

/-- **Characterization of MAD codes**: a nonempty code `C ⊆ Fin n → Fin q` (`0 < n`, `0 < q`)
whose cardinality is a multiple of `q` is an `(n, M)_q`-MAD code if and only if
`coordProb C i j = q⁻¹` for all `i : Fin n` and `j : Fin q`. -/
theorem theorem_one_madCode_iff_of_pos {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    {C : Finset (Fin n → Fin q)} (hC : C.Nonempty) (hdvd : q ∣ C.card) :
    IsMADCode C ↔ ∀ (i : Fin n) (j : Fin q), coordProb C i j = (q : ℝ)⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [isMADCode_iff_isMaxAvgDistCode]
  have hdvd' : Fintype.card (Fin q) ∣ C.card := by simpa using hdvd
  rw [PaperLib.InformationTheory.isMaxAvgDistCode_iff_forall_coordSymbolFreq_eq hC hdvd']
  simp_rw [coordProb_eq_coordSymbolFreq, Fintype.card_fin]

/-- **Characterization of MAD codes (`q ≥ 2` form)**: a nonempty code `C ⊆ Fin n → Fin q`
(`0 < n`, `2 ≤ q`) whose cardinality `M` is a multiple of `q` is an `(n, M)_q`-MAD code if and
only if `coordProb C i j = q⁻¹` for all `i` and `j`. -/
theorem theorem_one_madCode_iff {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    {C : Finset (Fin n → Fin q)} (hC : C.Nonempty) (hdvd : q ∣ C.card) :
    IsMADCode C ↔ ∀ (i : Fin n) (j : Fin q), coordProb C i j = (q : ℝ)⁻¹ :=
  theorem_one_madCode_iff_of_pos hn (by omega) hC hdvd

/-- Existence of an `(n, M)_q`-MAD code for any `0 < M ≤ q ^ n` divisible by `q` (`0 < n`,
`0 < q`). -/
theorem exists_isMADCode_card_eq {n q M : ℕ} (hn : 0 < n) (hq : 0 < q)
    (hMpos : 0 < M) (hMle : M ≤ q ^ n) (hdvd : q ∣ M) :
    ∃ C : Finset (Fin n → Fin q), C.card = M ∧ IsMADCode C := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  simpa using PaperLib.InformationTheory.exists_isMaxAvgDistCode_card_eq (ι := Fin n) (α := Fin q)
    hMpos (by simpa using hMle) (by simpa using hdvd)

end MADCharacterization

/-! ### The OptCeRA MAD code construction -/

section OptCeRAConstruction

/-- The `l`-th least significant base-`q` digit (`l = 0, ..., n - 1`, corresponding to `a_{l+1}`
in `t = a_n q^{n-1} + ... + a_1 q^0`) of a natural number `t`. -/
def baseQDigit (q t l : ℕ) : ℕ :=
  (t / q ^ l) % q

/-- Definitional unfolding of `baseQDigit`. -/
lemma baseQDigit_def (q t l : ℕ) : baseQDigit q t l = (t / q ^ l) % q := rfl

/-- Base-`q` expansion identity: every integer `t < q ^ n` equals
`∑ l ∈ Finset.range n, baseQDigit q t l * q ^ l`. -/
theorem eq_sum_baseQDigit_mul_pow {n q t : ℕ} (ht : t < q ^ n) :
    t = ∑ l ∈ Finset.range n, baseQDigit q t l * q ^ l := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero] at ht
    simp [show t = 0 by omega]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hdiv : t / q < q ^ n := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at ht)
    have hrec := ih hdiv
    have htail : ∑ l ∈ Finset.range n, baseQDigit q t (l + 1) * q ^ (l + 1) =
        (∑ l ∈ Finset.range n, baseQDigit q (t / q) l * q ^ l) * q := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [baseQDigit_def, pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    rw [htail, ← hrec]
    simp only [baseQDigit_def, pow_zero, Nat.div_one, mul_one]
    exact (Nat.div_add_mod' t q).symm

/-- The `t`-th codeword of the `(n, q, k)`-OptCeRA code (`0 < q`), whose `i`-th coordinate is
the modular prefix sum `(∑_{l=0}^{i} a_{l+1}) mod q` of the base-`q` digits of `t`. -/
def optCeRAWord (n q : ℕ) (hq : 0 < q) (t : ℕ) : Fin n → Fin q :=
  PaperLib.InformationTheory.prefixSumModWord n q hq t

/-- Definitional unfolding of `optCeRAWord`. -/
lemma optCeRAWord_def (n q : ℕ) (hq : 0 < q) (t : ℕ) :
    optCeRAWord n q hq t = PaperLib.InformationTheory.prefixSumModWord n q hq t := rfl

/-- Coordinatewise modular cumulative-sum formula for `optCeRAWord`. -/
theorem optCeRAWord_apply_eq (n q : ℕ) (hq : 0 < q) (t : ℕ) (i : Fin n) :
    (optCeRAWord n q hq t i).val =
      (∑ l ∈ Finset.range (i.val + 1), baseQDigit q t l) % q := rfl

/-- On message indices `t < q ^ n`, the OptCeRA encoding `optCeRAWord n q hq` is injective. -/
theorem optCeRAWord_injective_of_lt {n q : ℕ} (hq : 0 < q) :
    Set.InjOn (optCeRAWord n q hq) {t : ℕ | t < q ^ n} :=
  PaperLib.InformationTheory.prefixSumModWord_injective_of_lt hq

/-- The `(n, q, k)`-OptCeRA code of size `M = q * k` (`1 ≤ k ≤ q ^ (n - 1)`), obtained as the
image of `{0, 1, ..., q * k - 1}` under `optCeRAWord n q hq`. -/
def optCeRACode (n q k : ℕ) (hq : 0 < q) : Finset (Fin n → Fin q) :=
  PaperLib.InformationTheory.prefixSumModCode n q k hq

/-- Definitional unfolding of `optCeRACode`. -/
lemma optCeRACode_def (n q k : ℕ) (hq : 0 < q) :
    optCeRACode n q k hq = PaperLib.InformationTheory.prefixSumModCode n q k hq := rfl

/-- The `(n, q, k)`-OptCeRA code has exact cardinality `q * k` whenever `0 < n` and
`k ≤ q ^ (n - 1)`. -/
theorem card_optCeRACode {n q k : ℕ} (hn : 0 < n) (hq : 0 < q) (hk : k ≤ q ^ (n - 1)) :
    (optCeRACode n q k hq).card = q * k := by
  have hqk : q * k ≤ q ^ n := by
    calc
      q * k ≤ q * q ^ (n - 1) := Nat.mul_le_mul_left q hk
      _ = q ^ (n - 1 + 1) := (pow_succ' q (n - 1)).symm
      _ = q ^ n := by rw [Nat.sub_add_cancel hn]
  exact PaperLib.InformationTheory.card_prefixSumModCode hq hqk

/-- Every coordinate symbol probability `coordProb (optCeRACode n q k hq) i j` equals `q⁻¹`
whenever `1 ≤ k` and `k ≤ q ^ (n - 1)`. -/
theorem coordProb_optCeRACode {n q k : ℕ} (hq : 0 < q) (hk1 : 1 ≤ k) (hk2 : k ≤ q ^ (n - 1))
    (i : Fin n) (j : Fin q) :
    coordProb (optCeRACode n q k hq) i j = (q : ℝ)⁻¹ := by
  rw [coordProb_eq_coordSymbolFreq, optCeRACode_def]
  exact PaperLib.InformationTheory.coordSymbolFreq_prefixSumModCode hq hk1 hk2 i j

/-- For `0 < n`, `0 < q`, and `1 ≤ k ≤ q ^ (n - 1)`, the `(n, q, k)`-OptCeRA code has exact
average Hamming distance `n * (1 - q⁻¹)`. -/
theorem avgHammingDist_optCeRACode {n q k : ℕ} (hn : 0 < n) (hq : 0 < q) (hk1 : 1 ≤ k)
    (hk2 : k ≤ q ^ (n - 1)) :
    PaperLib.InformationTheory.avgHammingDist (optCeRACode n q k hq) = (n : ℝ) * (1 - (q : ℝ)⁻¹) :=
  PaperLib.InformationTheory.avgHammingDist_prefixSumModCode hn hq hk1 hk2

/-- For `0 < n`, `0 < q`, and `1 ≤ k ≤ q ^ (n - 1)`, the `(n, q, k)`-OptCeRA code is an
`(n, q * k)_q`-MAD code. -/
theorem isMADCode_optCeRACode {n q k : ℕ} (hn : 0 < n) (hq : 0 < q) (hk1 : 1 ≤ k)
    (hk2 : k ≤ q ^ (n - 1)) :
    IsMADCode (optCeRACode n q k hq) :=
  PaperLib.InformationTheory.isMaxAvgDistCode_prefixSumModCode hn hq hk1 hk2

/-- Explicit verification of all 16 codeword pairs `(c_2, c_1)` (`(w 1, w 0)`) of the
`(2, 8, k)`-OptCeRA code (`k = 1, 2`), and its MAD optimality. -/
theorem table_one_optCeRA_two_eight :
    let hq : 0 < 8 := by decide
    let pairs := fun t ↦ ((optCeRAWord 2 8 hq t 1).val, (optCeRAWord 2 8 hq t 0).val)
    (List.range 16).map pairs =
      [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7),
       (1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6), (0, 7)] ∧
      IsMADCode (optCeRACode 2 8 1 hq) ∧ IsMADCode (optCeRACode 2 8 2 hq) := by
  refine ⟨?_, isMADCode_optCeRACode (by decide) (by decide) (by decide) (by decide),
    isMADCode_optCeRACode (by decide) (by decide) (by decide) (by decide)⟩
  decide

/-- Embedding of an `a`-ary word (`a ≤ q`) into the `q`-ary ambient word space `Fin n → Fin q`. -/
def ceraWord {n a q : ℕ} (haq : a ≤ q) (x : Fin n → Fin a) : Fin n → Fin q :=
  fun i ↦ ⟨(x i).val, lt_of_lt_of_le (x i).isLt haq⟩

/-- Definitional unfolding of `ceraWord`. -/
lemma ceraWord_def {n a q : ℕ} (haq : a ≤ q) (x : Fin n → Fin a) :
    ceraWord haq x = fun i ↦ ⟨(x i).val, lt_of_lt_of_le (x i).isLt haq⟩ := rfl

/-- The coordinatewise sub-alphabet embedding `ceraWord haq` is injective. -/
theorem ceraWord_injective {n a q : ℕ} (haq : a ≤ q) :
    Function.Injective (ceraWord (n := n) haq) := by
  intro x y h
  funext i
  have hi : (ceraWord haq x i).val = (ceraWord haq y i).val := congrArg Fin.val (congrFun h i)
  exact Fin.ext hi

/-- The sub-alphabet CeRA (Multipreamble RA) code of size `a ^ n` inside `Fin n → Fin q`
formed by all `n`-tuples over the first `a` allowed preambles (`a ≤ q`). -/
def ceraCode (n a q : ℕ) (haq : a ≤ q) : Finset (Fin n → Fin q) :=
  Finset.univ.image (ceraWord haq)

/-- Definitional unfolding of `ceraCode`. -/
lemma ceraCode_def (n a q : ℕ) (haq : a ≤ q) :
    ceraCode n a q haq = Finset.univ.image (ceraWord haq) := rfl

/-- The sub-alphabet CeRA code `ceraCode n a q haq` has exact cardinality `a ^ n`. -/
theorem card_ceraCode (n a q : ℕ) (haq : a ≤ q) :
    (ceraCode n a q haq).card = a ^ n := by
  rw [ceraCode_def, Finset.card_image_of_injective _ (ceraWord_injective haq), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- For `0 < a` and `a ≤ q`, the sub-alphabet CeRA code `ceraCode n a q haq` has average Hamming
distance `n * (1 - a⁻¹)`. -/
theorem avgHammingDist_ceraCode {n a q : ℕ} (ha : 0 < a) (haq : a ≤ q) :
    PaperLib.InformationTheory.avgHammingDist (ceraCode n a q haq) = (n : ℝ) * (1 - (a : ℝ)⁻¹) := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  have himg : ceraCode n a q haq =
      (Finset.univ : Finset (Fin n → Fin a)).image (ceraWord haq) := rfl
  have havg_univ :
      PaperLib.InformationTheory.avgHammingDist (Finset.univ : Finset (Fin n → Fin a)) =
        (n : ℝ) * (1 - (a : ℝ)⁻¹) := by
    have hne : (Finset.univ : Finset (Fin n → Fin a)).Nonempty := Finset.univ_nonempty
    have hcard_eq :
        (Fintype.card (Fin n) : ℝ) * (1 - (Fintype.card (Fin a) : ℝ)⁻¹) =
          (n : ℝ) * (1 - (a : ℝ)⁻¹) := by
      simp
    rw [← hcard_eq, PaperLib.InformationTheory.avgHammingDist_eq_iff_forall_coordSymbolFreq_eq hne]
    intro i j
    rw [PaperLib.InformationTheory.coordSymbolFreq_def, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    have hcount : TauCeti.coordSymbolCount (Finset.univ : Finset (Fin n → Fin a)) i j =
        a ^ (n - 1) := by
      rw [TauCeti.coordSymbolCount_def]
      let equivRest : {x : Fin n → Fin a // x i = j} ≃ ({k : Fin n // k ≠ i} → Fin a) :=
        { toFun := fun x k ↦ x.1 k.1
          invFun := fun y ↦ ⟨fun k ↦ if hk : k = i then j else y ⟨k, hk⟩, by simp⟩
          left_inv := fun x ↦ Subtype.ext (funext fun k ↦ by
            by_cases hk : k = i
            · subst hk; simp [x.2]
            · simp [hk])
          right_inv := fun y ↦ funext fun k ↦ by simp [k.2] }
      calc
        (Finset.univ.filter fun x : Fin n → Fin a ↦ x i = j).card =
            Fintype.card {x : Fin n → Fin a // x i = j} :=
          (Fintype.card_subtype _).symm
        _ = Fintype.card ({k : Fin n // k ≠ i} → Fin a) := Fintype.card_congr equivRest
        _ = a ^ (n - 1) := by
          rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin,
            Fintype.card_unique]
    rw [hcount]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact i.elim0
    · have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      have hpow : a ^ n = a * a ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [hpow, Nat.cast_mul, Nat.cast_pow]
      field_simp
  rw [← havg_univ, himg, PaperLib.InformationTheory.avgHammingDist_def,
    PaperLib.InformationTheory.avgHammingDist_def]
  have hinj := ceraWord_injective (n := n) haq
  rw [Finset.card_image_of_injective _ hinj]
  congr 1
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1

/-- Whenever `0 < n`, `0 < a < q`, and `q ∣ a ^ n`, the sub-alphabet CeRA code
`ceraCode n a q haq` fails to be an `(n, a^n)_q`-MAD code because its average Hamming distance
`n * (1 - a⁻¹)` is strictly less than the `(n, q, a^n / q)`-OptCeRA bound `n * (1 - q⁻¹)`. -/
theorem not_isMADCode_ceraCode {n a q : ℕ} (hn : 0 < n) (ha : 0 < a) (haq_lt : a < q)
    (hdvd : q ∣ a ^ n) :
    ¬ IsMADCode (ceraCode n a q haq_lt.le) := by
  intro hMAD
  have hq : 0 < q := lt_trans ha haq_lt
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < a ^ n := Nat.pow_pos ha
  have hk1 : 1 ≤ k := Nat.pos_of_mul_pos_left (hk ▸ hkpos)
  have hk2 : k ≤ q ^ (n - 1) := by
    have hle : q * k ≤ q * q ^ (n - 1) := by
      rw [← hk, ← pow_succ', Nat.sub_add_cancel hn]
      exact Nat.pow_le_pow_left haq_lt.le n
    exact Nat.le_of_mul_le_mul_left hle hq
  have hcard : (optCeRACode n q k hq).card = (ceraCode n a q haq_lt.le).card := by
    rw [card_optCeRACode hn hq hk2, card_ceraCode, hk]
  have hle := hMAD (optCeRACode n q k hq) hcard
  rw [avgHammingDist_optCeRACode hn hq hk1 hk2, avgHammingDist_ceraCode ha haq_lt.le] at hle
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have haqR : (a : ℝ) < q := Nat.cast_lt.mpr haq_lt
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinv : (q : ℝ)⁻¹ < (a : ℝ)⁻¹ := inv_strictAnti₀ haR haqR
  nlinarith

end OptCeRAConstruction

end Papers.arxiv_2105_12871
